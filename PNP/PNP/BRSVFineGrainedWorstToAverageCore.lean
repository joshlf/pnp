/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.GraphOrderingPrincipleCore
import PNP.IPZSERFReductionsAndETHSETH
import PNP.Lipton91PermRandomSelfRedCore
import PNP.Lipton91AvgToWorstPermCore
import PNP.Lipton91PermAverageCaseHardTheorem
import PNP.ImpagliazzoFiveWorldsCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.BogdanovTrevisanBlackBoxBarrier
import PNP.BFVPNC1Completeness

/-!
# Fine-Grained Worst-to-Average-Case Reductions Inside `P`/`NC¹` Evading `Bogdanov–Trevisan` (`BRSV '17/'18`)

This module formalizes the fine-grained worst-to-average-case reductions of Ball, Rosen, Sabin,
and Vasudevan (*STOC '17*, `doi:10.1145/3055399.3055466`; *CRYPTO '18*,
`doi:10.1007/978-3-319-96884-1_26`), their fine-grained proof-of-work (`NC¹`/`P`) context from
Degwekar–Vaikuntanathan–Vasudevan (*CRYPTO '16*, `doi:10.1007/978-3-662-53015-3_19`) and
Williams (*TCS '05*, `doi:10.1016/j.tcs.2005.09.023`), and why worst-to-average-case reductions for
problems inside `P` and `NC¹` evade `PNP.BogdanovTrevisanBlackBoxBarrier`:

1. **Low-Degree Polynomial Arithmetizations (`ovMvPoly`, `threeSumMvPoly`, `kCliqueMvPoly`):**
   - `ovMvPoly N d F` (`totalDegree ≤ 2 * d`) counts orthogonal pairs `(i, j)` over `{0, 1}` vectors.
   - `threeSumMvPoly N t Q m F` (`totalDegree ≤ 3 * t * Q`) checks simultaneous zero-sum modulo
     CRT primes `m r ≤ Q` via Lagrange interpolation on `[0, 3 * Q)` whenever `3 * Q ≤ p`.
   - `kCliqueMvPoly n k F` (`totalDegree ≤ k * (k - 1) / 2`) counts strictly increasing `k`-cliques
     in any `SimpleGraphSpec n`.
2. **`BRSV` Line & Noisy Worst-to-Average-Case Reductions with `p > N²` Non-Wrapping Guard:**
   - Bridges `Lipton91PermAverageCaseHardTheorem.lipton91_mvpoly_random_self_reducible` and
     `adleman_majority_fixed_advice` to lift `1 - 1 / (3 * (deg + 1))` line oracles (and `3/4 + δ`
     quadratic-curve Berlekamp–Welch oracles) to exact worst-case evaluation and decision whenever
     `deg + 1 < p` and **`p > N²`** (or `n.choose k < p` for `k`-Clique).
3. **Mandatory Small-Field `p = 2` Falsifier vs. `p = 101` Separation (`decide` Witnesses):**
   - Exhibits concrete `N = 2` `OV` and distinct-target `3SUM` instances (and `K₄` triangle counting)
     with exact solution count `= 2` (`= 4` for `K₄` triangles), showing via `decide` that
     `ZMod 2` (`p = 2 ≤ N²`) wraps counts to `0` (destroying soundness), whereas `ZMod 101`
     (`101 > 2²`) recovers exact non-zero counts (`2 ≠ 0`, `4 ≠ 0`).
4. **Evasion of `BogdanovTrevisanBlackBoxBarrier` Inside `P`/`NC¹`:**
   - Proves `brsv_inP_evades_bogdanov_trevisan`: every `L ∈ InP` already satisfies
     `InNPPoly L ∧ InCoNPPoly L` (`BogdanovTrevisanAMDerandCore`), so Bogdanov–Trevisan's
     `coNP/poly ∩ NP/poly` barrier produces NO collapse for `BRSV`'s worst-to-average-case
     reductions inside `P`/`NC¹`, in sharp contrast to `satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly`
     for `NP`-complete `satWord`.
-/

namespace PNP.BRSVFineGrainedWorstToAverageCore

open scoped BigOperators
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.IPZSERFReductionsAndETHSETH (HasClique)
open PNP.Lipton91PermRandomSelfRedCore
open PNP.Lipton91AvgToWorstPermCore
open PNP.Lipton91PermAverageCaseHardTheorem
open PNP.ImpagliazzoFiveWorldsCore (Word InP InNP PTimeSampler)
open PNP.BogdanovTrevisanAMDerandCore
  (InNPPoly InCoNPPoly inP_implies_inNPPoly inP_implies_inCoNPPoly)
open PNP.BogdanovTrevisanBlackBoxBarrier
  (SmoothNonAdaptiveBBReduction bogdanov_trevisan_bb_implies_coNP_poly
   satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly)
open PNP.AlogtimeAndBFVP
  (bfvpWord cvpWord bfvpWord_in_nc1 cvp_is_p_complete cvp_reduces_to_bfvp_iff_p_eq_nc1
   krw_implies_cvp_not_reduces_to_bfvp ProjReduces)
open PNP.SecondOrderBoundedArith (InNC1 InBM_P)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture)

/-! ## Section 1: Low-Degree Polynomial Representations (`OV`, `3SUM`, `k`-Clique) -/

/-- Orthogonal pairs predicate on two `N`-lists of `d`-bit Boolean vectors. -/
def HasOrthPair {N d : ℕ} (U V : Fin N → Fin d → Bool) : Prop :=
  ∃ i j : Fin N, ∀ c : Fin d, !(U i c && V j c) = true

instance {N d : ℕ} (U V : Fin N → Fin d → Bool) : Decidable (HasOrthPair U V) :=
  inferInstanceAs (Decidable (∃ i j : Fin N, ∀ c : Fin d, !(U i c && V j c) = true))

/-- Exact integer count of orthogonal pairs `(i, j) ∈ Fin N × Fin N`. -/
def orthPairCount {N d : ℕ} (U V : Fin N → Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin N => ∀ c : Fin d, !(U p.1 c && V p.2 c) = true).card

/-- Total number of orthogonal pairs is at most `N * N`. -/
theorem orthPairCount_le_sq {N d : ℕ} (U V : Fin N → Fin d → Bool) :
    orthPairCount U V ≤ N * N := by
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- An orthogonal pair exists iff `0 < orthPairCount U V`. -/
theorem hasOrthPair_iff_pos {N d : ℕ} (U V : Fin N → Fin d → Bool) :
    HasOrthPair U V ↔ 0 < orthPairCount U V := by
  dsimp only [orthPairCount, HasOrthPair]
  rw [Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- Pack two `Fin N → Fin d → F` tables into `Fin (2 * N * d) → F`. -/
def packOVVecs {N d : ℕ} (F : Type*) (U V : Fin N → Fin d → F) : Fin (2 * N * d) → F :=
  fun idx =>
    if h1 : idx.val < N * d then
      have hd : 0 < d := by by_contra h0; simp [show d = 0 by omega] at h1
      U ⟨idx.val / d, Nat.div_lt_of_lt_mul (calc idx.val < N * d := h1
          _ = d * N := Nat.mul_comm _ _)⟩ ⟨idx.val % d, Nat.mod_lt _ hd⟩
    else
      have hd : 0 < d := by by_contra h0; have := idx.isLt; simp [show d = 0 by omega] at this
      have hlt2 : idx.val < N * d + N * d := lt_of_lt_of_eq idx.isLt (by ring)
      let r := idx.val - N * d
      have hr : r < N * d := by dsimp [r]; omega
      V ⟨r / d, Nat.div_lt_of_lt_mul (calc r < N * d := hr
          _ = d * N := Nat.mul_comm _ _)⟩ ⟨r % d, Nat.mod_lt _ hd⟩

private theorem packOVVecs_left {N d : ℕ} {F : Type*} (U V : Fin N → Fin d → F)
    (i : Fin N) (c : Fin d) (h : i.val * d + c.val < 2 * N * d) :
    packOVVecs F U V ⟨i.val * d + c.val, h⟩ = U i c := by
  have hc := c.isLt; have hi := i.isLt
  have h1 : i.val * d + c.val < N * d := by
    calc i.val * d + c.val < i.val * d + d := by omega
      _ = (i.val + 1) * d := by ring
      _ ≤ N * d := Nat.mul_le_mul_right d hi
  simp only [packOVVecs, h1, ↓reduceDIte]; congr 1
  · exact Fin.ext (by dsimp; rw [Nat.add_comm (i.val * d), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hc]; ring)
  · exact Fin.ext (by dsimp; rw [Nat.add_comm (i.val * d), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc])

private theorem packOVVecs_right {N d : ℕ} {F : Type*} (U V : Fin N → Fin d → F)
    (j : Fin N) (c : Fin d) (h : N * d + j.val * d + c.val < 2 * N * d) :
    packOVVecs F U V ⟨N * d + j.val * d + c.val, h⟩ = V j c := by
  have hc := c.isLt
  have h1 : ¬ (N * d + j.val * d + c.val < N * d) := by omega
  simp only [packOVVecs, h1, ↓reduceDIte]
  have hsub : N * d + j.val * d + c.val - N * d = j.val * d + c.val := by omega
  congr 1
  · exact Fin.ext (by dsimp; rw [hsub, Nat.add_comm (j.val * d), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hc]; ring)
  · exact Fin.ext (by dsimp; rw [hsub, Nat.add_comm (j.val * d), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc])

/-- Embed a Boolean vector into `{0, 1} ⊆ F`. -/
def boolToField (F : Type*) [Zero F] [One F] (b : Bool) : F :=
  if b then 1 else 0

/-- Low-degree `BRSV` polynomial `ovMvPoly N d F : MvPolynomial (Fin (2 * N * d)) F` computing
`∑_{i, j} ∏_{c < d} (1 - U_{i,c} · V_{j,c})` (`totalDegree ≤ 2 * d`). -/
noncomputable def ovMvPoly (N d : ℕ) (F : Type*) [CommRing F] :
    MvPolynomial (Fin (2 * N * d)) F :=
  ∑ p : Fin N × Fin N,
    ∏ c : Fin d,
      (1 - MvPolynomial.X ⟨p.1.val * d + c.val, by
            have := p.1.isLt; have := c.isLt
            calc p.1.val * d + c.val < p.1.val * d + d := by omega
              _ = (p.1.val + 1) * d := by ring
              _ ≤ N * d := Nat.mul_le_mul_right d (p.1.isLt)
              _ ≤ 2 * N * d := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)⟩ *
           MvPolynomial.X ⟨N * d + p.2.val * d + c.val, by
            have := p.2.isLt; have := c.isLt
            calc N * d + p.2.val * d + c.val < N * d + (p.2.val * d + d) := by omega
              _ = N * d + (p.2.val + 1) * d := by ring
              _ ≤ N * d + N * d := Nat.add_le_add_left (Nat.mul_le_mul_right d (p.2.isLt)) _
              _ = 2 * N * d := by ring⟩)

private theorem totalDegree_X_le_one {σ R : Type*} [CommRing R] (x : σ) :
    (MvPolynomial.X (R := R) x).totalDegree ≤ 1 := by
  by_cases hnt : Nontrivial R
  · rw [MvPolynomial.totalDegree_X]
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have h0 : (MvPolynomial.X (R := R) x) = 0 := Subsingleton.elim _ _
    rw [h0, MvPolynomial.totalDegree_zero]; exact Nat.zero_le 1

/-- Total degree of `ovMvPoly N d F` is at most `2 * d`. -/
theorem totalDegree_ovMvPoly_le (N d : ℕ) (F : Type*) [CommRing F] :
    (ovMvPoly N d F).totalDegree ≤ 2 * d := by
  unfold ovMvPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine (Finset.sup_le_iff.mpr fun p _ => (MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
  refine (Finset.sum_le_sum (g := fun _ : Fin d => 2) fun c _ => ?_).trans_eq (by simp [Nat.mul_comm])
  rw [sub_eq_add_neg, neg_eq_neg_one_mul]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_C (1 : F)).le.trans (by omega)) ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [show (-1 : MvPolynomial (Fin (2 * N * d)) F) = MvPolynomial.C (-1) by simp, MvPolynomial.totalDegree_C,
    Nat.zero_add]
  exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (totalDegree_X_le_one _) (totalDegree_X_le_one _))

/-- Exact evaluation of `ovMvPoly` on Boolean-encoded `{0, 1}` vectors equals `orthPairCount`. -/
theorem eval_ovMvPoly_boolean {N d : ℕ} {F : Type*} [CommRing F]
    (U V : Fin N → Fin d → Bool) :
    MvPolynomial.eval (packOVVecs F (fun i c => boolToField F (U i c))
      (fun j c => boolToField F (V j c))) (ovMvPoly N d F) =
      (orthPairCount U V : F) := by
  unfold ovMvPoly orthPairCount
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_prod]
  have hterm : ∀ c : Fin d,
      (1 - (packOVVecs F (fun i c => boolToField F (U i c)) (fun j c => boolToField F (V j c)))
          ⟨p.1.val * d + c.val, by
            have := p.1.isLt; have := c.isLt
            calc p.1.val * d + c.val < p.1.val * d + d := by omega
              _ = (p.1.val + 1) * d := by ring
              _ ≤ N * d := Nat.mul_le_mul_right d p.1.isLt
              _ ≤ 2 * N * d := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)⟩ *
        (packOVVecs F (fun i c => boolToField F (U i c)) (fun j c => boolToField F (V j c)))
          ⟨N * d + p.2.val * d + c.val, by
            have := p.2.isLt; have := c.isLt
            calc N * d + p.2.val * d + c.val < N * d + (p.2.val * d + d) := by omega
              _ = N * d + (p.2.val + 1) * d := by ring
              _ ≤ N * d + N * d := Nat.add_le_add_left (Nat.mul_le_mul_right d p.2.isLt) _
              _ = 2 * N * d := by ring⟩) =
      if !(U p.1 c && V p.2 c) = true then (1 : F) else 0 := fun c => by
    rw [packOVVecs_left, packOVVecs_right]
    cases U p.1 c <;> cases V p.2 c <;> simp [boolToField]
  simp only [map_sub, map_one, map_mul, MvPolynomial.eval_X, hterm]
  by_cases hp : ∀ c : Fin d, !(U p.1 c && V p.2 c) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), Nat.cast_one]
    exact Finset.prod_eq_one fun c _ => by rw [ite_eq_left_of_eq_true _ _ (eq_true (hp c))]
  · obtain ⟨c₀, hc₀⟩ := not_forall.mp hp
    rw [ite_eq_right_of_eq_false _ _ (eq_false hp), Nat.cast_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ c₀) (by rw [ite_eq_right_of_eq_false _ _ (eq_false hc₀)])

/-- `3SUM` predicate and exact solution counter on `A, B, C : Fin N → ℤ`. -/
def HasThreeSum {N : ℕ} (A B C : Fin N → ℤ) : Prop :=
  ∃ i j k : Fin N, A i + B j + C k = 0

instance {N : ℕ} (A B C : Fin N → ℤ) : Decidable (HasThreeSum A B C) :=
  inferInstanceAs (Decidable (∃ i j k : Fin N, A i + B j + C k = 0))

/-- Exact integer count of zero-sum triples `(i, j, k)` for `A, B, C : Fin N → ℤ`. -/
def threeSumCount {N : ℕ} (A B C : Fin N → ℤ) : ℕ :=
  (Finset.univ.filter fun t : Fin N × Fin N × Fin N => A t.1 + B t.2.1 + C t.2.2 = 0).card

/-- A `3SUM` triple exists iff `0 < threeSumCount A B C`. -/
theorem hasThreeSum_iff_pos {N : ℕ} (A B C : Fin N → ℤ) :
    HasThreeSum A B C ↔ 0 < threeSumCount A B C := by
  dsimp only [threeSumCount, HasThreeSum]
  rw [Finset.card_pos, Finset.Nonempty]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists]

/-- When target list `C` has distinct elements, at most one `k` cancels `A i + B j`, so
`threeSumCount A B C ≤ N * N`. -/
theorem threeSumCount_le_sq_of_injective {N : ℕ} {A B C : Fin N → ℤ}
    (hC : Function.Injective C) : threeSumCount A B C ≤ N * N := by
  dsimp only [threeSumCount]
  have hinj : ∀ t₁ ∈ Finset.univ.filter (fun t : Fin N × Fin N × Fin N =>
      A t.1 + B t.2.1 + C t.2.2 = 0),
      ∀ t₂ ∈ Finset.univ.filter (fun t : Fin N × Fin N × Fin N =>
      A t.1 + B t.2.1 + C t.2.2 = 0),
      (t₁.1, t₁.2.1) = (t₂.1, t₂.2.1) → t₁ = t₂ := by
    intro ⟨i1, j1, k1⟩ h1 ⟨i2, j2, k2⟩ h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hCk : C k1 = C k2 := by omega
    rw [hC hCk]
  have hle := Finset.card_le_card_of_injOn (fun t : Fin N × Fin N × Fin N => (t.1, t.2.1))
    (fun _ _ => Finset.mem_univ _) hinj
  simpa [Fintype.card_prod, Fintype.card_fin] using hle

/-- Univariate multivariate-argument Lagrange zero-modulo-`q` indicator for sums in `[0, 3 * Q)`. -/
noncomputable def mvLagrangeZeroMod {m : ℕ} (Q q : ℕ) {F : Type*} [Field F]
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  ∑ k ∈ (Finset.range (3 * Q)).filter (fun k => k % q = 0),
    ∏ u ∈ (Finset.range (3 * Q)).erase k,
      (P - MvPolynomial.C (u : F)) * MvPolynomial.C ((k : F) - (u : F))⁻¹

/-- Total degree bound `9 * Q` for `mvLagrangeZeroMod Q q P` when `P.totalDegree ≤ 3`. -/
theorem totalDegree_mvLagrangeZeroMod_le {m : ℕ} (Q q : ℕ) {F : Type*} [Field F]
    (P : MvPolynomial (Fin m) F) (hP : P.totalDegree ≤ 3) :
    (mvLagrangeZeroMod Q q P).totalDegree ≤ 9 * Q := by
  unfold mvLagrangeZeroMod
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro k hk
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ u ∈ (Finset.range (3 * Q)).erase k,
      ((P - MvPolynomial.C (u : F)) * MvPolynomial.C ((k : F) - (u : F))⁻¹).totalDegree ≤ 3 := fun u _ => by
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, Nat.add_zero, sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le hP (by rw [← map_neg, MvPolynomial.totalDegree_C]; exact Nat.zero_le _))
  have hsum : (∑ u ∈ (Finset.range (3 * Q)).erase k,
      ((P - MvPolynomial.C (u : F)) * MvPolynomial.C ((k : F) - (u : F))⁻¹).totalDegree) ≤
      ((Finset.range (3 * Q)).erase k).card * 3 :=
    (Finset.sum_le_sum hterm).trans_eq (by simp)
  exact hsum.trans (le_trans (Nat.mul_le_mul_right 3 Finset.card_erase_le) (by rw [Finset.card_range]; ring_nf; rfl))

/-- Exact evaluation of `mvLagrangeZeroMod` at integer sum `s < 3 * Q` checks `s % q = 0`. -/
theorem eval_mvLagrangeZeroMod {m : ℕ} (Q q : ℕ) {F : Type*} [Field F]
    (hchar : ∀ a b : ℕ, a < 3 * Q → b < 3 * Q → a ≠ b → (a : F) ≠ (b : F))
    (P : MvPolynomial (Fin m) F) (x : Fin m → F) {s : ℕ} (hs : s < 3 * Q)
    (hval : MvPolynomial.eval x P = (s : F)) :
    MvPolynomial.eval x (mvLagrangeZeroMod Q q P) = if s % q = 0 then (1 : F) else 0 := by
  unfold mvLagrangeZeroMod
  rw [map_sum]
  have hterm : ∀ k ∈ (Finset.range (3 * Q)).filter (fun k => k % q = 0),
      MvPolynomial.eval x (∏ u ∈ (Finset.range (3 * Q)).erase k,
        (P - MvPolynomial.C (u : F)) * MvPolynomial.C ((k : F) - (u : F))⁻¹) =
      if k = s then (1 : F) else 0 := fun k hk => by
    have hk_lt : k < 3 * Q := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    rw [map_prod]
    by_cases hks : k = s
    · subst hks; simp only [↓reduceIte]
      refine Finset.prod_eq_one fun u hu => ?_
      have hu_lt : u < 3 * Q := Finset.mem_range.mp (Finset.mem_of_mem_erase hu)
      have hne : u ≠ k := Finset.ne_of_mem_erase hu
      have hnz : (k : F) - (u : F) ≠ 0 := sub_ne_zero.mpr (hchar k u hk_lt hu_lt hne.symm)
      simp [hval, mul_inv_cancel₀ hnz]
    · simp only [hks, ↓reduceIte]
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hks, Finset.mem_range.mpr hs⟩) ?_
      simp [hval]
  rw [Finset.sum_congr rfl hterm]
  by_cases hsq : s % q = 0
  · simp only [hsq, ↓reduceIte]
    rw [Finset.sum_eq_single s (fun _ _ h => by simp [h])
      (fun hm => absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hsq⟩) hm)]; simp
  · simp only [hsq, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk0 : k % q = 0 := (Finset.mem_filter.mp hk).2
    have hne : k ≠ s := fun heq => hsq (heq ▸ hk0)
    simp [hne]

/-- Pack three `Fin N → Fin t → F` residue arrays into `Fin (3 * N * t) → F`. -/
def packThreeSumResidues {N t : ℕ} (F : Type*) (X Y Z : Fin N → Fin t → F) :
    Fin (3 * N * t) → F :=
  fun idx =>
    if h1 : idx.val < N * t then
      have ht : 0 < t := by by_contra h0; simp [show t = 0 by omega] at h1
      X ⟨idx.val / t, Nat.div_lt_of_lt_mul (calc idx.val < N * t := h1
          _ = t * N := Nat.mul_comm _ _)⟩ ⟨idx.val % t, Nat.mod_lt _ ht⟩
    else if h2 : idx.val < 2 * N * t then
      have ht : 0 < t := by by_contra h0; simp [show t = 0 by omega] at h2
      have h2' : idx.val < N * t + N * t := lt_of_lt_of_eq h2 (by ring)
      let r := idx.val - N * t
      have hr : r < N * t := by dsimp [r]; omega
      Y ⟨r / t, Nat.div_lt_of_lt_mul (calc r < N * t := hr
          _ = t * N := Nat.mul_comm _ _)⟩ ⟨r % t, Nat.mod_lt _ ht⟩
    else
      have ht : 0 < t := by by_contra h0; have := idx.isLt; simp [show t = 0 by omega] at this
      have h3' : idx.val < 2 * N * t + N * t := lt_of_lt_of_eq idx.isLt (by ring)
      let r := idx.val - 2 * N * t
      have hr : r < N * t := by dsimp [r]; omega
      Z ⟨r / t, Nat.div_lt_of_lt_mul (calc r < N * t := hr
          _ = t * N := Nat.mul_comm _ _)⟩ ⟨r % t, Nat.mod_lt _ ht⟩

private theorem packThreeSumResidues_1 {N t : ℕ} {F : Type*} (X Y Z : Fin N → Fin t → F)
    (i : Fin N) (r : Fin t) (h : i.val * t + r.val < 3 * N * t) :
    packThreeSumResidues F X Y Z ⟨i.val * t + r.val, h⟩ = X i r := by
  have hr := r.isLt; have hi := i.isLt
  have h1 : i.val * t + r.val < N * t := by
    calc i.val * t + r.val < i.val * t + t := by omega
      _ = (i.val + 1) * t := by ring
      _ ≤ N * t := Nat.mul_le_mul_right t hi
  simp only [packThreeSumResidues, h1, ↓reduceDIte]; congr 1
  · exact Fin.ext (by dsimp; rw [Nat.add_comm (i.val * t), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hr]; ring)
  · exact Fin.ext (by dsimp; rw [Nat.add_comm (i.val * t), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])

private theorem packThreeSumResidues_2 {N t : ℕ} {F : Type*} (X Y Z : Fin N → Fin t → F)
    (j : Fin N) (r : Fin t) (h : N * t + j.val * t + r.val < 3 * N * t) :
    packThreeSumResidues F X Y Z ⟨N * t + j.val * t + r.val, h⟩ = Y j r := by
  have hr := r.isLt; have hj := j.isLt
  have h1 : ¬ (N * t + j.val * t + r.val < N * t) := by omega
  have h2 : N * t + j.val * t + r.val < 2 * N * t := by
    calc N * t + j.val * t + r.val < N * t + (j.val * t + t) := by omega
      _ = N * t + (j.val + 1) * t := by ring
      _ ≤ N * t + N * t := Nat.add_le_add_left (Nat.mul_le_mul_right t hj) _
      _ = 2 * N * t := by ring
  simp only [packThreeSumResidues, h1, h2, ↓reduceDIte]
  have hsub : N * t + j.val * t + r.val - N * t = j.val * t + r.val := by omega
  congr 1
  · exact Fin.ext (by dsimp; rw [hsub, Nat.add_comm (j.val * t), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hr]; ring)
  · exact Fin.ext (by dsimp; rw [hsub, Nat.add_comm (j.val * t), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])

private theorem packThreeSumResidues_3 {N t : ℕ} {F : Type*} (X Y Z : Fin N → Fin t → F)
    (k : Fin N) (r : Fin t) (h : 2 * N * t + k.val * t + r.val < 3 * N * t) :
    packThreeSumResidues F X Y Z ⟨2 * N * t + k.val * t + r.val, h⟩ = Z k r := by
  have hr := r.isLt
  have h2Nt : 2 * N * t = N * t + N * t := by ring
  have h1 : ¬ (2 * N * t + k.val * t + r.val < N * t) := by omega
  have h2 : ¬ (2 * N * t + k.val * t + r.val < 2 * N * t) := by omega
  simp only [packThreeSumResidues, h1, h2, ↓reduceDIte]
  have hsub : 2 * N * t + k.val * t + r.val - 2 * N * t = k.val * t + r.val := by omega
  congr 1
  · exact Fin.ext (by dsimp; rw [hsub, Nat.add_comm (k.val * t), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hr]; ring)
  · exact Fin.ext (by dsimp; rw [hsub, Nat.add_comm (k.val * t), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr])

private theorem threeSum_ix_lt {N t : ℕ} (i : Fin N) (r : Fin t) : i.val * t + r.val < 3 * N * t := by
  have := i.isLt; have := r.isLt
  calc i.val * t + r.val < i.val * t + t := by omega
    _ = (i.val + 1) * t := by ring
    _ ≤ N * t := Nat.mul_le_mul_right t i.isLt
    _ ≤ 3 * N * t := by rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

private theorem threeSum_iy_lt {N t : ℕ} (j : Fin N) (r : Fin t) : N * t + j.val * t + r.val < 3 * N * t := by
  have := j.isLt; have := r.isLt
  calc N * t + j.val * t + r.val < N * t + (j.val * t + t) := by omega
    _ = N * t + (j.val + 1) * t := by ring
    _ ≤ N * t + N * t := Nat.add_le_add_left (Nat.mul_le_mul_right t j.isLt) _
    _ = 2 * N * t := by ring
    _ ≤ 3 * N * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right N (by omega))

private theorem threeSum_iz_lt {N t : ℕ} (k : Fin N) (r : Fin t) : 2 * N * t + k.val * t + r.val < 3 * N * t := by
  have := k.isLt; have := r.isLt
  calc 2 * N * t + k.val * t + r.val < 2 * N * t + (k.val * t + t) := by omega
    _ = 2 * N * t + (k.val + 1) * t := by ring
    _ ≤ 2 * N * t + N * t := Nat.add_le_add_left (Nat.mul_le_mul_right t k.isLt) _
    _ = 3 * N * t := by ring

/-- Low-degree `BRSV` CRT `3SUM` polynomial (`totalDegree ≤ 9 * t * Q`). -/
noncomputable def threeSumMvPoly (N t Q : ℕ) (m : Fin t → ℕ) (F : Type*) [Field F] :
    MvPolynomial (Fin (3 * N * t)) F :=
  ∑ trip : Fin N × Fin N × Fin N,
    ∏ r : Fin t,
      mvLagrangeZeroMod Q (m r)
        (MvPolynomial.X ⟨trip.1.val * t + r.val, threeSum_ix_lt trip.1 r⟩ +
          MvPolynomial.X ⟨N * t + trip.2.1.val * t + r.val, threeSum_iy_lt trip.2.1 r⟩ +
          MvPolynomial.X ⟨2 * N * t + trip.2.2.val * t + r.val, threeSum_iz_lt trip.2.2 r⟩)

/-- Total degree of `threeSumMvPoly N t Q m F` is at most `9 * t * Q`. -/
theorem totalDegree_threeSumMvPoly_le (N t Q : ℕ) (m : Fin t → ℕ) (F : Type*) [Field F] :
    (threeSumMvPoly N t Q m F).totalDegree ≤ 9 * t * Q := by
  unfold threeSumMvPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro trip _
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ r : Fin t, (mvLagrangeZeroMod Q (m r) _).totalDegree
      ≤ ∑ _r : Fin t, (9 * Q) := Finset.sum_le_sum fun r _ => by
          refine totalDegree_mvLagrangeZeroMod_le Q (m r) _ ?_
          refine (MvPolynomial.totalDegree_add _ _).trans (max_le
            ((MvPolynomial.totalDegree_add _ _).trans (max_le
              ((totalDegree_X_le_one _).trans (by omega)) ((totalDegree_X_le_one _).trans (by omega))))
            ((totalDegree_X_le_one _).trans (by omega)))
    _ = 9 * t * Q := by simp [Finset.card_univ]; ring

/-- Strictly increasing `k`-tuples inside `Fin n` (canonical `k`-subset representatives). -/
def orderedKTuples (n k : ℕ) : Finset (Fin k → Fin n) :=
  Finset.univ.filter fun f => ∀ i j : Fin k, i < j → f i < f j

/-- Edge-pair set `{ (i, j) : Fin k × Fin k | i < j }` of cardinality `≤ k * (k - 1) / 2`. -/
def orderedPairs (k : ℕ) : Finset (Fin k × Fin k) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- The number of strictly increasing index pairs in `Fin k` is at most `k * (k - 1) / 2`. -/
theorem card_orderedPairs_le (k : ℕ) : (orderedPairs k).card ≤ k * (k - 1) / 2 := by
  let opp := (orderedPairs k).image fun p : Fin k × Fin k => (p.2, p.1)
  have hdisj : Disjoint (orderedPairs k) opp := by
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [opp, Finset.mem_image, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp2 with ⟨q, hq, rfl⟩
    exact absurd (lt_trans hp1 hq) (lt_irrefl _)
  have hsub : orderedPairs k ∪ opp ⊆ Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2) := by
    intro p hp
    simp only [Finset.mem_union, orderedPairs, opp, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp ⊢
    rcases hp with h | ⟨q, hq, rfl⟩
    · exact ne_of_lt h
    · exact ne_of_gt hq
  have hinj : Function.Injective (fun p : Fin k × Fin k => (p.2, p.1)) :=
    fun _ _ h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
  have hcard_opp : opp.card = (orderedPairs k).card := Finset.card_image_of_injective _ hinj
  have hdiag : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).card = k * k - k := by
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k × Fin k)))
      (p := fun p : Fin k × Fin k => p.1 = p.2)
    have heq : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card = k := by
      have hbi : Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2) =
          Finset.univ.image (fun i : Fin k => (i, i)) := by
        ext ⟨a, b⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Prod.mk.injEq]; constructor
        · intro h; subst h; exact ⟨a, rfl, rfl⟩
        · rintro ⟨i, rfl, rfl⟩; rfl
      rw [hbi, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.injEq .. |>.mp h).1)]
      simp
    have huniv : (Finset.univ : Finset (Fin k × Fin k)).card = k * k := by
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    have hp' : (Finset.univ.filter (fun p : Fin k × Fin k => p.1 = p.2)).card +
        (Finset.univ.filter (fun p : Fin k × Fin k => p.1 ≠ p.2)).card = k * k := by
      simpa only [huniv, ne_eq] using hp
    have hk2 : k ≤ k * k := Nat.le_mul_self k
    omega
  have h2le : 2 * (orderedPairs k).card ≤ k * (k - 1) := by
    have hu := (Finset.card_le_card hsub).trans_eq hdiag
    rw [Finset.card_union_of_disjoint hdisj, hcard_opp] at hu
    have hmul : k * (k - 1) = k * k - k := by
      cases k with | zero => simp | succ k => rw [show k + 1 - 1 = k by omega]; exact Nat.eq_sub_of_add_eq (by ring)
    omega
  omega

/-- Exact count of canonical `k`-cliques inside `G : SimpleGraphSpec n`. -/
def kCliqueCount {n : ℕ} (G : SimpleGraphSpec n) (k : ℕ) : ℕ :=
  ((orderedKTuples n k).filter fun f => ∀ p ∈ orderedPairs k, G.adj (f p.1) (f p.2) = true).card

/-- Number of canonical `k`-cliques is at most `n ^ k`. -/
theorem kCliqueCount_le_pow {n k : ℕ} (G : SimpleGraphSpec n) : kCliqueCount G k ≤ n ^ k := by
  refine ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans_eq ?_
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- Exact binomial upper bound `kCliqueCount G k ≤ Nat.choose n k`. -/
theorem kCliqueCount_le_choose {n k : ℕ} (G : SimpleGraphSpec n) :
    kCliqueCount G k ≤ Nat.choose n k := by
  let toSet : (Fin k → Fin n) → Finset (Fin n) := fun f => Finset.univ.image f
  have hmap : ∀ f ∈ (orderedKTuples n k).filter (fun f => ∀ p ∈ orderedPairs k, G.adj (f p.1) (f p.2) = true),
      toSet f ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)) := by
    intro f hf
    have hsm : StrictMono f := fun i j hij => (Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2 i j hij
    rw [Finset.mem_powersetCard]; refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
  have strictMono_eq_of_image_eq : ∀ {f1 f2 : Fin k → Fin n}, StrictMono f1 → StrictMono f2 →
      Finset.univ.image f1 = Finset.univ.image f2 → ∀ m : ℕ, ∀ hm : m < k, f1 ⟨m, hm⟩ = f2 ⟨m, hm⟩ := by
    intro f1 f2 hsm1 hsm2 himg m
    induction m using Nat.strong_induction_on with
    | h m ih =>
        intro hm
        have hmem2 : f1 ⟨m, hm⟩ ∈ Finset.univ.image f2 := by
          rw [← himg]; exact Finset.mem_image_of_mem f1 (Finset.mem_univ _)
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem2
        have hmem1 : f2 ⟨m, hm⟩ ∈ Finset.univ.image f1 := by
          rw [himg]; exact Finset.mem_image_of_mem f2 (Finset.mem_univ _)
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem1
        have hj_ge : m ≤ j.val := by
          by_contra hlt
          have hlt' : j.val < m := by omega
          have heq := ih j.val hlt' j.isLt
          have hfin : (⟨j.val, j.isLt⟩ : Fin k) = j := Fin.ext rfl
          rw [hfin] at heq
          exact absurd (heq.trans hj) (ne_of_lt (hsm1 (Fin.mk_lt_mk.mpr hlt')))
        have hi_ge : m ≤ i.val := by
          by_contra hlt
          have hlt' : i.val < m := by omega
          have heq := ih i.val hlt' i.isLt
          have hfin : (⟨i.val, i.isLt⟩ : Fin k) = i := Fin.ext rfl
          rw [hfin] at heq
          exact absurd (heq.symm.trans hi) (ne_of_lt (hsm2 (Fin.mk_lt_mk.mpr hlt')))
        exact le_antisymm (by rw [← hi]; exact hsm1.monotone (by simpa [Fin.le_iff_val_le_val] using hi_ge))
          (by rw [← hj]; exact hsm2.monotone (by simpa [Fin.le_iff_val_le_val] using hj_ge))
  have hinj : Set.InjOn toSet ↑((orderedKTuples n k).filter
      fun f => ∀ p ∈ orderedPairs k, G.adj (f p.1) (f p.2) = true) := by
    intro f1 hf1 f2 hf2 heq
    have hsm1 : StrictMono f1 := fun i j hij => (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).2 i j hij
    have hsm2 : StrictMono f2 := fun i j hij => (Finset.mem_filter.mp (Finset.mem_filter.mp hf2).1).2 i j hij
    ext i
    exact congrArg Fin.val (strictMono_eq_of_image_eq hsm1 hsm2 heq i.val i.isLt)
  have hle := Finset.card_le_card_of_injOn toSet hmap hinj
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, kCliqueCount] using hle

/-- A `k`-clique exists in `G` iff `0 < kCliqueCount G k`. -/
theorem hasClique_iff_kCliqueCount_pos {n k : ℕ} (G : SimpleGraphSpec n) :
    HasClique G k ↔ 0 < kCliqueCount G k := by
  dsimp only [HasClique, kCliqueCount]
  rw [Finset.card_pos, Finset.Nonempty]
  constructor
  · rintro ⟨S, hcard, hadj⟩
    let emb := S.orderEmbOfFin hcard
    refine ⟨fun i => emb i, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩⟩
    · intro i j hij; exact emb.strictMono hij
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hmem1 : emb p.1 ∈ S := S.orderEmbOfFin_mem hcard p.1
      have hmem2 : emb p.2 ∈ S := S.orderEmbOfFin_mem hcard p.2
      exact hadj _ hmem1 _ hmem2 (ne_of_lt (emb.strictMono hp))
  · rintro ⟨f, hf⟩
    simp only [Finset.mem_filter, orderedKTuples, Finset.mem_univ, true_and, orderedPairs] at hf
    have hsm : StrictMono f := fun i j hij => hf.1 i j hij
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hsm.injective, Finset.card_fin]
    · intro u hu v hv huv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact hf.2 (i, j) hij
      · exact False.elim (huv rfl)
      · rw [G.symm]; exact hf.2 (j, i) hji

/-- Pack adjacency matrix of `G : SimpleGraphSpec n` into `Fin (n * n) → F`. -/
def packGraphAdj {n : ℕ} (F : Type*) [Zero F] [One F] (G : SimpleGraphSpec n) : Fin (n * n) → F :=
  fun idx =>
    have hn : 0 < n := by by_contra h0; have := idx.isLt; simp [show n = 0 by omega] at this
    boolToField F (G.adj ⟨idx.val / n, Nat.div_lt_of_lt_mul (calc idx.val < n * n := idx.isLt
        _ = n * n := rfl)⟩ ⟨idx.val % n, Nat.mod_lt _ hn⟩)

private theorem packGraphAdj_apply {n : ℕ} {F : Type*} [Zero F] [One F] (G : SimpleGraphSpec n)
    (u v : Fin n) (h : u.val * n + v.val < n * n) :
    packGraphAdj F G ⟨u.val * n + v.val, h⟩ = boolToField F (G.adj u v) := by
  have hv := v.isLt
  dsimp only [packGraphAdj]; congr 1; congr 1
  · exact Fin.ext (by dsimp; rw [Nat.add_comm (u.val * n), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hv]; ring)
  · exact Fin.ext (by dsimp; rw [Nat.add_comm (u.val * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv])

/-- Low-degree `BRSV` `k`-Clique counting polynomial (`totalDegree ≤ k * (k - 1) / 2`). -/
noncomputable def kCliqueMvPoly (n k : ℕ) (F : Type*) [CommRing F] :
    MvPolynomial (Fin (n * n)) F :=
  ∑ f ∈ orderedKTuples n k,
    ∏ p ∈ orderedPairs k,
      MvPolynomial.X ⟨(f p.1).val * n + (f p.2).val, by
        have h1 := (f p.1).isLt; have h2 := (f p.2).isLt
        calc (f p.1).val * n + (f p.2).val < (f p.1).val * n + n := by omega
          _ = ((f p.1).val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n h1⟩

/-- Total degree of `kCliqueMvPoly n k F` is at most `k * (k - 1) / 2`. -/
theorem totalDegree_kCliqueMvPoly_le (n k : ℕ) (F : Type*) [CommRing F] :
    (kCliqueMvPoly n k F).totalDegree ≤ k * (k - 1) / 2 := by
  unfold kCliqueMvPoly
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro f _
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ p ∈ orderedPairs k, (MvPolynomial.X (R := F) _).totalDegree
      ≤ ∑ _p ∈ orderedPairs k, 1 := Finset.sum_le_sum fun _ _ => totalDegree_X_le_one _
    _ = (orderedPairs k).card := by simp
    _ ≤ k * (k - 1) / 2 := card_orderedPairs_le k

/-- Evaluating `kCliqueMvPoly` on the `{0, 1}` adjacency encoding yields `kCliqueCount G k`. -/
theorem eval_kCliqueMvPoly_graph {n k : ℕ} {F : Type*} [CommRing F] (G : SimpleGraphSpec n) :
    MvPolynomial.eval (packGraphAdj F G) (kCliqueMvPoly n k F) = (kCliqueCount G k : F) := by
  unfold kCliqueMvPoly kCliqueCount
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_prod]
  have hterm : ∀ p ∈ orderedPairs k,
      (MvPolynomial.eval (packGraphAdj F G) (MvPolynomial.X (R := F) ⟨(f p.1).val * n + (f p.2).val, by
        have h1 := (f p.1).isLt; have h2 := (f p.2).isLt
        calc (f p.1).val * n + (f p.2).val < (f p.1).val * n + n := by omega
          _ = ((f p.1).val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n h1⟩)) =
      if G.adj (f p.1) (f p.2) = true then (1 : F) else 0 := fun p _ => by
    rw [MvPolynomial.eval_X, packGraphAdj_apply]
    cases G.adj (f p.1) (f p.2) <;> simp [boolToField]
  rw [Finset.prod_congr rfl hterm]
  by_cases hf : ∀ p ∈ orderedPairs k, G.adj (f p.1) (f p.2) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hf), Nat.cast_one]
    exact Finset.prod_eq_one fun p hp => by rw [ite_eq_left_of_eq_true _ _ (eq_true (hf p hp))]
  · have hnot : ¬ ∀ p ∈ orderedPairs k, G.adj (f p.1) (f p.2) = true := hf
    push Not at hf; obtain ⟨p₀, hp₀, hbad⟩ := hf
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), Nat.cast_zero]
    exact Finset.prod_eq_zero hp₀ (by rw [ite_eq_right_of_eq_false _ _ (eq_false hbad)])

/-- Canonical CRT residue matrix for `3SUM`: maps `X i` to `(X i % m r).toNat : F`. -/
def threeSumResidueTable {N t : ℕ} (F : Type*) [NatCast F] (X : Fin N → ℤ)
    (m : Fin t → ℕ) : Fin N → Fin t → F :=
  fun i r => (((X i % (m r : ℤ)).toNat : ℕ) : F)

/-- Evaluating `threeSumMvPoly` on CRT residue tables yields `threeSumCount A B C`. -/
theorem eval_threeSumMvPoly_crt {N t Q : ℕ} (m : Fin t → ℕ) {F : Type*} [Field F]
    (hm_pos : ∀ r : Fin t, 1 ≤ m r ∧ m r ≤ Q)
    (hchar : ∀ a b : ℕ, a < 3 * Q → b < 3 * Q → a ≠ b → (a : F) ≠ (b : F))
    (A B C : Fin N → ℤ)
    (hcrt : ∀ i j k : Fin N, A i + B j + C k = 0 ↔ ∀ r : Fin t, (A i + B j + C k) % (m r : ℤ) = 0) :
    MvPolynomial.eval (packThreeSumResidues F (threeSumResidueTable F A m)
      (threeSumResidueTable F B m) (threeSumResidueTable F C m)) (threeSumMvPoly N t Q m F) =
      (threeSumCount A B C : F) := by
  unfold threeSumMvPoly threeSumCount
  rw [map_sum, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun trip _ => ?_
  rw [map_prod]
  have hterm : ∀ r : Fin t,
      MvPolynomial.eval (packThreeSumResidues F (threeSumResidueTable F A m)
        (threeSumResidueTable F B m) (threeSumResidueTable F C m))
        (mvLagrangeZeroMod Q (m r)
          (MvPolynomial.X ⟨trip.1.val * t + r.val, threeSum_ix_lt trip.1 r⟩ +
            MvPolynomial.X ⟨N * t + trip.2.1.val * t + r.val, threeSum_iy_lt trip.2.1 r⟩ +
            MvPolynomial.X ⟨2 * N * t + trip.2.2.val * t + r.val, threeSum_iz_lt trip.2.2 r⟩)) =
      if (A trip.1 + B trip.2.1 + C trip.2.2) % (m r : ℤ) = 0 then (1 : F) else 0 := fun r => by
    let s : ℕ := (A trip.1 % (m r : ℤ)).toNat + (B trip.2.1 % (m r : ℤ)).toNat + (C trip.2.2 % (m r : ℤ)).toNat
    have hm_pos_r : 0 < (m r : ℤ) := Int.natCast_pos.mpr (hm_pos r).1
    have ha_nn : 0 ≤ A trip.1 % (m r : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_pos_r)
    have hb_nn : 0 ≤ B trip.2.1 % (m r : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_pos_r)
    have hc_nn : 0 ≤ C trip.2.2 % (m r : ℤ) := Int.emod_nonneg _ (ne_of_gt hm_pos_r)
    have ha_lt : (A trip.1 % (m r : ℤ)).toNat < Q :=
      lt_of_lt_of_le (Int.toNat_lt ha_nn |>.mpr (Int.emod_lt_of_pos _ hm_pos_r)) (hm_pos r).2
    have hb_lt : (B trip.2.1 % (m r : ℤ)).toNat < Q :=
      lt_of_lt_of_le (Int.toNat_lt hb_nn |>.mpr (Int.emod_lt_of_pos _ hm_pos_r)) (hm_pos r).2
    have hc_lt : (C trip.2.2 % (m r : ℤ)).toNat < Q :=
      lt_of_lt_of_le (Int.toNat_lt hc_nn |>.mpr (Int.emod_lt_of_pos _ hm_pos_r)) (hm_pos r).2
    have hs_lt : s < 3 * Q := by dsimp [s]; omega
    have hval : MvPolynomial.eval (packThreeSumResidues F (threeSumResidueTable F A m)
        (threeSumResidueTable F B m) (threeSumResidueTable F C m))
        (MvPolynomial.X ⟨trip.1.val * t + r.val, threeSum_ix_lt trip.1 r⟩ +
          MvPolynomial.X ⟨N * t + trip.2.1.val * t + r.val, threeSum_iy_lt trip.2.1 r⟩ +
          MvPolynomial.X ⟨2 * N * t + trip.2.2.val * t + r.val, threeSum_iz_lt trip.2.2 r⟩) = (s : F) := by
      simp only [map_add, MvPolynomial.eval_X, packThreeSumResidues_1, packThreeSumResidues_2,
        packThreeSumResidues_3, threeSumResidueTable, s, Nat.cast_add]
    rw [eval_mvLagrangeZeroMod Q (m r) hchar _ _ hs_lt hval]
    have hmod_iff : s % m r = 0 ↔ (A trip.1 + B trip.2.1 + C trip.2.2) % (m r : ℤ) = 0 := by
      have hsZ : (s : ℤ) = A trip.1 % (m r : ℤ) + B trip.2.1 % (m r : ℤ) + C trip.2.2 % (m r : ℤ) := by
        dsimp only [s]; push_cast
        rw [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn, Int.toNat_of_nonneg hc_nn]
      have hmodZ : (s : ℤ) % (m r : ℤ) = (A trip.1 + B trip.2.1 + C trip.2.2) % (m r : ℤ) := by
        rw [hsZ]; simp only [Int.add_emod, Int.emod_emod]
      rw [← Int.natCast_emod] at hmodZ
      constructor
      · intro hs0; rw [← hmodZ, hs0]; rfl
      · intro hz; exact Int.ofNat.inj (hmodZ.trans hz)
    by_cases hs0 : s % m r = 0
    · simp only [hs0, hmod_iff.mp hs0, ↓reduceIte]
    · have hm0 : ¬ (A trip.1 + B trip.2.1 + C trip.2.2) % (m r : ℤ) = 0 := fun h => hs0 (hmod_iff.mpr h)
      simp only [hs0, hm0, ↓reduceIte]
  rw [Finset.prod_congr rfl (fun r _ => hterm r)]
  by_cases hsum0 : A trip.1 + B trip.2.1 + C trip.2.2 = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hsum0), Nat.cast_one]
    exact Finset.prod_eq_one fun r _ => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true ((hcrt trip.1 trip.2.1 trip.2.2).mp hsum0 r))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hsum0), Nat.cast_zero]
    have hnot : ¬ ∀ r : Fin t, (A trip.1 + B trip.2.1 + C trip.2.2) % (m r : ℤ) = 0 :=
      fun h => hsum0 ((hcrt trip.1 trip.2.1 trip.2.2).mpr h)
    obtain ⟨r₀, hr₀⟩ := not_forall.mp hnot
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by rw [ite_eq_right_of_eq_false _ _ (eq_false hr₀)])

/-! ## Section 2: `BRSV '17/'18` Line & Noisy Worst-to-Average-Case Reductions (`p > N²`) -/

private theorem natCast_ne_zero_of_pos_lt {p c : ℕ} [Fact (Nat.Prime p)] (hc0 : 0 < c) (hcp : c < p) :
    (c : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ c := (ZMod.natCast_eq_zero_iff c p).mp hz
  have hle : p ≤ c := Nat.le_of_dvd hc0 hdvd
  omega

private theorem natCast_injOn_lt {p M : ℕ} [Fact (Nat.Prime p)] (hMp : M ≤ p) :
    ∀ a b : ℕ, a < M → b < M → a ≠ b → (a : ZMod p) ≠ (b : ZMod p) := by
  intro a b ha hb hab heq
  rcases Nat.lt_trichotomy a b with hlt | rfl | hgt
  · have hsub : ((b - a : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hlt.le, heq, sub_self]
    exact natCast_ne_zero_of_pos_lt (by omega : 0 < b - a) (by omega) hsub
  · exact hab rfl
  · have hsub : ((a - b : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub hgt.le, heq, sub_self]
    exact natCast_ne_zero_of_pos_lt (by omega : 0 < a - b) (by omega) hsub

/-- **General `BRSV` Line & Noisy `3/4 + δ` Worst-to-Average-Case Reduction Schema (`brsv_poly_worst_to_avg`):** -/
theorem brsv_poly_worst_to_avg {X : Type*} {m d p : ℕ} [Fact (Nat.Prime p)]
    (P : MvPolynomial (Fin m) (ZMod p)) (hdeg : P.totalDegree ≤ d)
    (enc : X → Fin m → ZMod p) (cnt : X → ℕ)
    (heval : ∀ x : X, MvPolynomial.eval (enc x) P = (cnt x : ZMod p))
    (hlt : ∀ x : X, cnt x < p) :
    (∀ (_hq : d + 1 < p) (O : (Fin m → ZMod p) → ZMod p),
      ((Finset.univ.filter fun y : Fin m → ZMod p => O y ≠ MvPolynomial.eval y P).card : ℚ) /
          (Fintype.card (Fin m → ZMod p) : ℚ) ≤ (1 : ℚ) / (3 * ((d + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (d + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        (∀ x : X, (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun r : Fin m → ZMod p =>
              lineSelfCorrect O α (enc x) r = (cnt x : ZMod p)).card : ℚ) /
            (Fintype.card (Fin m → ZMod p) : ℚ)) ∧
        (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin m → ZMod p) : ℕ) : ℚ) < 1 →
          ∃ C : OracleSelfCorrector (X := Fin m → ZMod p) (Ω := Fin m → ZMod p) (F := ZMod p) k (d + 1),
            C.trial = lineSelfCorrect O α ∧
            (∀ x : X, C.eval (enc x) = (cnt x : ZMod p)) ∧
            (∀ x : X, 0 < cnt x ↔ C.eval (enc x) ≠ 0))) ∧
    (∀ (k_pts : ℕ) (_hk : k_pts < p) (δ : ℚ) (_hδ : 0 < δ) (O : (Fin m → ZMod p) → ZMod p),
      ((Finset.univ.filter fun y : Fin m → ZMod p => O y ≠ MvPolynomial.eval y P).card : ℚ) /
          (Fintype.card (Fin m → ZMod p) : ℚ) ≤ (1 : ℚ) / 4 - δ →
      ((2 * d + 1 : ℕ) : ℚ) ≤ (k_pts : ℚ) * δ →
      (3 : ℚ) ≤ (k_pts : ℚ) * δ ^ 2 →
      ∃ α : Fin k_pts → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        let e := (k_pts - 2 * d - 1) / 2
        (∀ x : X, (2 : ℚ) / 3 ≤
          ((Finset.univ.filter fun q : (Fin m → ZMod p) × (Fin m → ZMod p) =>
              quadBWSelfCorrect O α (2 * d) e (enc x) q.1 q.2 = (cnt x : ZMod p)).card : ℚ) /
            (Fintype.card ((Fin m → ZMod p) × (Fin m → ZMod p)) : ℚ)) ∧
        (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin m → ZMod p) : ℕ) : ℚ) < 1 →
          ∃ C : OracleSelfCorrector (X := Fin m → ZMod p)
              (Ω := (Fin m → ZMod p) × (Fin m → ZMod p)) (F := ZMod p) k k_pts,
            C.trial = (fun y q => quadBWSelfCorrect O α (2 * d) e y q.1 q.2) ∧
            (∀ x : X, C.eval (enc x) = (cnt x : ZMod p)) ∧
            (∀ x : X, 0 < cnt x ↔ C.eval (enc x) ≠ 0))) := by
  have hdec : ∀ x : X, ∀ v : ZMod p, v = (cnt x : ZMod p) → (0 < cnt x ↔ v ≠ 0) := by
    intro x v hv; subst hv
    constructor
    · intro hx; exact natCast_ne_zero_of_pos_lt hx (hlt x)
    · intro hne; by_contra h0; exact hne (by simp [show cnt x = 0 by omega])
  have hrsr := lipton91_mvpoly_random_self_reducible P hdeg
  constructor
  · intro hq O herr
    have hq' : d + 1 < Fintype.card (ZMod p) := by simpa [ZMod.card] using hq
    obtain ⟨α, hα, hα_ne, hrand⟩ := hrsr.1 hq' O herr
    refine ⟨α, hα, hα_ne, fun x => by simpa only [heval x] using hrand (enc x), fun k hk => ?_⟩
    obtain ⟨ω, hω⟩ := adleman_majority_fixed_advice (fun y => MvPolynomial.eval y P) (lineSelfCorrect O α) hrand hk
    refine ⟨⟨lineSelfCorrect O α, ω, (2 * k + 1) * (d + 1)⟩, rfl,
      fun x => by dsimp only [OracleSelfCorrector.eval]; simpa only [heval x] using hω (enc x),
      fun x => hdec x _ (by dsimp only [OracleSelfCorrector.eval]; simpa only [heval x] using hω (enc x))⟩
  · intro k_pts hk δ hδ O herr hdeg_m hvar_m
    have hk' : k_pts < Fintype.card (ZMod p) := by simpa [ZMod.card] using hk
    obtain ⟨α, hα, hα_ne, hrand⟩ := hrsr.2 k_pts hk' δ hδ O herr hdeg_m hvar_m
    refine ⟨α, hα, hα_ne, fun x => by simpa only [heval x] using hrand (enc x), fun k hk_ad => ?_⟩
    let trialFn : (Fin m → ZMod p) → (Fin m → ZMod p) × (Fin m → ZMod p) → ZMod p :=
      fun y q => quadBWSelfCorrect O α (2 * d) ((k_pts - 2 * d - 1) / 2) y q.1 q.2
    obtain ⟨ω, hω⟩ := adleman_majority_fixed_advice (fun y => MvPolynomial.eval y P) trialFn hrand hk_ad
    refine ⟨⟨trialFn, ω, (2 * k + 1) * k_pts⟩, rfl,
      fun x => by dsimp only [OracleSelfCorrector.eval]; simpa only [heval x] using hω (enc x),
      fun x => hdec x _ (by dsimp only [OracleSelfCorrector.eval]; simpa only [heval x] using hω (enc x))⟩

/-- **`BRSV '17/'18` `OV` Worst-to-Average-Case Reduction (`p > N²`, `2 * d + 1 < p`):** -/
theorem brsv_ov_worst_to_avg (N d p : ℕ) [Fact (Nat.Prime p)] (hpN2 : N * N < p) (hpd : 2 * d + 1 < p) :
    ∀ O : (Fin (2 * N * d) → ZMod p) → ZMod p,
      ((Finset.univ.filter fun y => O y ≠ MvPolynomial.eval y (ovMvPoly N d (ZMod p))).card : ℚ) /
          (Fintype.card (Fin (2 * N * d) → ZMod p) : ℚ) ≤ (1 : ℚ) / (3 * ((2 * d + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (2 * d + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin (2 * N * d) → ZMod p) : ℕ) : ℚ) < 1 →
          ∃ C : OracleSelfCorrector (X := Fin (2 * N * d) → ZMod p)
              (Ω := Fin (2 * N * d) → ZMod p) (F := ZMod p) k (2 * d + 1),
            C.trial = lineSelfCorrect O α ∧
            ∀ U V : Fin N → Fin d → Bool,
              let x := packOVVecs (ZMod p) (fun i c => boolToField (ZMod p) (U i c))
                (fun j c => boolToField (ZMod p) (V j c))
              C.eval x = (orthPairCount U V : ZMod p) ∧ (HasOrthPair U V ↔ C.eval x ≠ 0)) := by
  intro O herr
  have hmain := (brsv_poly_worst_to_avg (X := (Fin N → Fin d → Bool) × (Fin N → Fin d → Bool))
    (ovMvPoly N d (ZMod p)) (totalDegree_ovMvPoly_le N d (ZMod p))
    (fun uv => packOVVecs (ZMod p) (fun i c => boolToField (ZMod p) (uv.1 i c))
      (fun j c => boolToField (ZMod p) (uv.2 j c)))
    (fun uv => orthPairCount uv.1 uv.2)
    (fun uv => eval_ovMvPoly_boolean uv.1 uv.2)
    (fun uv => lt_of_le_of_lt (orthPairCount_le_sq uv.1 uv.2) hpN2)).1 hpd O herr
  obtain ⟨α, hα, hα_ne, _, had⟩ := hmain
  refine ⟨α, hα, hα_ne, fun k hk => ?_⟩
  obtain ⟨C, htr, hval, hdec⟩ := had k hk
  exact ⟨C, htr, fun U V => ⟨hval (U, V), (hasOrthPair_iff_pos U V).trans (hdec (U, V))⟩⟩

/-- **`BRSV '17/'18` Distinct-Target `3SUM` Worst-to-Average-Case Reduction (`p > N²`, `9 * t * Q + 1 < p`):** -/
theorem brsv_threeSum_worst_to_avg (N t Q p : ℕ) (m : Fin t → ℕ) [Fact (Nat.Prime p)]
    (hpN2 : N * N < p) (hpDeg : 9 * t * Q + 1 < p) (hpQ : 3 * Q ≤ p)
    (hm_pos : ∀ r : Fin t, 1 ≤ m r ∧ m r ≤ Q)
    (C_tgt : Fin N → ℤ) (hC_inj : Function.Injective C_tgt)
    (hcrt : ∀ (A B : Fin N → ℤ) (i j k : Fin N),
      A i + B j + C_tgt k = 0 ↔ ∀ r : Fin t, (A i + B j + C_tgt k) % (m r : ℤ) = 0) :
    ∀ O : (Fin (3 * N * t) → ZMod p) → ZMod p,
      ((Finset.univ.filter fun y => O y ≠ MvPolynomial.eval y (threeSumMvPoly N t Q m (ZMod p))).card : ℚ) /
          (Fintype.card (Fin (3 * N * t) → ZMod p) : ℚ) ≤
          (1 : ℚ) / (3 * ((9 * t * Q + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (9 * t * Q + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin (3 * N * t) → ZMod p) : ℕ) : ℚ) < 1 →
          ∃ C : OracleSelfCorrector (X := Fin (3 * N * t) → ZMod p)
              (Ω := Fin (3 * N * t) → ZMod p) (F := ZMod p) k (9 * t * Q + 1),
            C.trial = lineSelfCorrect O α ∧
            ∀ A B : Fin N → ℤ,
              let x := packThreeSumResidues (ZMod p) (threeSumResidueTable (ZMod p) A m)
                (threeSumResidueTable (ZMod p) B m) (threeSumResidueTable (ZMod p) C_tgt m)
              C.eval x = (threeSumCount A B C_tgt : ZMod p) ∧ (HasThreeSum A B C_tgt ↔ C.eval x ≠ 0)) := by
  intro O herr
  have hmain := (brsv_poly_worst_to_avg (X := (Fin N → ℤ) × (Fin N → ℤ))
    (threeSumMvPoly N t Q m (ZMod p)) (totalDegree_threeSumMvPoly_le N t Q m (ZMod p))
    (fun ab => packThreeSumResidues (ZMod p) (threeSumResidueTable (ZMod p) ab.1 m)
      (threeSumResidueTable (ZMod p) ab.2 m) (threeSumResidueTable (ZMod p) C_tgt m))
    (fun ab => threeSumCount ab.1 ab.2 C_tgt)
    (fun ab => eval_threeSumMvPoly_crt m hm_pos (natCast_injOn_lt hpQ) ab.1 ab.2 C_tgt (hcrt ab.1 ab.2))
    (fun ab => lt_of_le_of_lt (threeSumCount_le_sq_of_injective hC_inj) hpN2)).1 hpDeg O herr
  obtain ⟨α, hα, hα_ne, _, had⟩ := hmain
  refine ⟨α, hα, hα_ne, fun k hk => ?_⟩
  obtain ⟨C, htr, hval, hdec⟩ := had k hk
  exact ⟨C, htr, fun A B => ⟨hval (A, B), (hasThreeSum_iff_pos A B C_tgt).trans (hdec (A, B))⟩⟩

/-- **`BRSV '17/'18` `k`-Clique Counting Worst-to-Average-Case Reduction (`n.choose k < p`):** -/
theorem brsv_kClique_worst_to_avg (n k p : ℕ) [Fact (Nat.Prime p)]
    (hpCh : Nat.choose n k < p) (hpDeg : k * (k - 1) / 2 + 1 < p) :
    ∀ O : (Fin (n * n) → ZMod p) → ZMod p,
      ((Finset.univ.filter fun y => O y ≠ MvPolynomial.eval y (kCliqueMvPoly n k (ZMod p))).card : ℚ) /
          (Fintype.card (Fin (n * n) → ZMod p) : ℚ) ≤
          (1 : ℚ) / (3 * ((k * (k - 1) / 2 + 1 : ℕ) : ℚ)) →
      ∃ α : Fin (k * (k - 1) / 2 + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
        (∀ r : ℕ, ((8 : ℚ) / 9) ^ r * ((Fintype.card (Fin (n * n) → ZMod p) : ℕ) : ℚ) < 1 →
          ∃ C : OracleSelfCorrector (X := Fin (n * n) → ZMod p)
              (Ω := Fin (n * n) → ZMod p) (F := ZMod p) r (k * (k - 1) / 2 + 1),
            C.trial = lineSelfCorrect O α ∧
            ∀ G : SimpleGraphSpec n,
              C.eval (packGraphAdj (ZMod p) G) = (kCliqueCount G k : ZMod p) ∧
              (HasClique G k ↔ C.eval (packGraphAdj (ZMod p) G) ≠ 0)) := by
  intro O herr
  have hmain := (brsv_poly_worst_to_avg (X := SimpleGraphSpec n)
    (kCliqueMvPoly n k (ZMod p)) (totalDegree_kCliqueMvPoly_le n k (ZMod p))
    (fun G => packGraphAdj (ZMod p) G) (fun G => kCliqueCount G k)
    (fun G => eval_kCliqueMvPoly_graph G)
    (fun G => lt_of_le_of_lt (kCliqueCount_le_choose G) hpCh)).1 hpDeg O herr
  obtain ⟨α, hα, hα_ne, _, had⟩ := hmain
  refine ⟨α, hα, hα_ne, fun r hr => ?_⟩
  obtain ⟨C, htr, hval, hdec⟩ := had r hr
  exact ⟨C, htr, fun G => ⟨hval G, (hasClique_iff_kCliqueCount_pos G).trans (hdec G)⟩⟩

/-! ## Section 3: Mandatory Small-Field `p = 2` Falsifier vs. `p = 101` Separation (`decide`) -/

private def falsifierOV_U : Fin 2 → Fin 2 → Bool := fun i c => decide (i = c)
private def falsifierOV_V : Fin 2 → Fin 2 → Bool := fun j c => decide (j ≠ c)
private def falsifier3S_A : Fin 2 → ℤ := fun i => (i.val : ℤ)
private def falsifier3S_B : Fin 2 → ℤ := fun j => (j.val : ℤ)
private def falsifier3S_C : Fin 2 → ℤ := fun k => -2 * (k.val : ℤ)
private def falsifierK4 : SimpleGraphSpec 4 where
  adj u v := decide (u ≠ v)
  symm u v := by simp only [ne_comm]
  irrefl u := by simp

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩

/-- **Mandatory `p > N²` Guard Falsifier Witness (`brsv_small_field_p2_falsifier`):** -/
theorem brsv_small_field_p2_falsifier :
    HasOrthPair falsifierOV_U falsifierOV_V ∧
    orthPairCount falsifierOV_U falsifierOV_V = 2 ∧
    (orthPairCount falsifierOV_U falsifierOV_V : ZMod 2) = 0 ∧
    (orthPairCount falsifierOV_U falsifierOV_V : ZMod 101) ≠ 0 ∧
    Function.Injective falsifier3S_C ∧
    HasThreeSum falsifier3S_A falsifier3S_B falsifier3S_C ∧
    threeSumCount falsifier3S_A falsifier3S_B falsifier3S_C = 2 ∧
    (threeSumCount falsifier3S_A falsifier3S_B falsifier3S_C : ZMod 2) = 0 ∧
    (threeSumCount falsifier3S_A falsifier3S_B falsifier3S_C : ZMod 101) ≠ 0 ∧
    HasClique falsifierK4 3 ∧
    kCliqueCount falsifierK4 3 = 4 ∧
    (kCliqueCount falsifierK4 3 : ZMod 2) = 0 ∧
    (kCliqueCount falsifierK4 3 : ZMod 101) ≠ 0 := by
  have hov_has : HasOrthPair falsifierOV_U falsifierOV_V := ⟨0, 0, by decide⟩
  have hov_cnt : orthPairCount falsifierOV_U falsifierOV_V = 2 := by decide
  have hov_z2 : (orthPairCount falsifierOV_U falsifierOV_V : ZMod 2) = 0 := by rw [hov_cnt]; decide
  have hov_z101 : (orthPairCount falsifierOV_U falsifierOV_V : ZMod 101) ≠ 0 := by rw [hov_cnt]; decide
  have hC_inj : Function.Injective falsifier3S_C := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | (simp [falsifier3S_C] at hab)
  have h3_has : HasThreeSum falsifier3S_A falsifier3S_B falsifier3S_C := ⟨0, 0, 0, by decide⟩
  have h3_cnt : threeSumCount falsifier3S_A falsifier3S_B falsifier3S_C = 2 := by decide
  have h3_z2 : (threeSumCount falsifier3S_A falsifier3S_B falsifier3S_C : ZMod 2) = 0 := by rw [h3_cnt]; decide
  have h3_z101 : (threeSumCount falsifier3S_A falsifier3S_B falsifier3S_C : ZMod 101) ≠ 0 := by rw [h3_cnt]; decide
  have hk4_cnt : kCliqueCount falsifierK4 3 = 4 := by decide
  have hk4_has : HasClique falsifierK4 3 := (hasClique_iff_kCliqueCount_pos falsifierK4).mpr (by rw [hk4_cnt]; decide)
  have hk4_z2 : (kCliqueCount falsifierK4 3 : ZMod 2) = 0 := by rw [hk4_cnt]; decide
  have hk4_z101 : (kCliqueCount falsifierK4 3 : ZMod 101) ≠ 0 := by rw [hk4_cnt]; decide
  exact ⟨hov_has, hov_cnt, hov_z2, hov_z101, hC_inj, h3_has, h3_cnt, h3_z2, h3_z101,
    hk4_has, hk4_cnt, hk4_z2, hk4_z101⟩

/-- **Shared Lipton '91 Permanent & `BRSV` Low-Degree Polynomial Random Self-Reduction Bridge:** -/
theorem brsv_perm_and_poly_worst_to_avg_bridge :
    (∀ {n : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
      (_hq : n + 1 < Fintype.card F) (O : Matrix (Fin n) (Fin n) F → F),
      ((Finset.univ.filter fun M : Matrix (Fin n) (Fin n) F => O M ≠ permMat M).card : ℚ) /
          (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ) ≤ (1 : ℚ) / (3 * ((n + 1 : ℕ) : ℚ)) →
        ∃ α : Fin (n + 1) → F, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
          (∀ A : Matrix (Fin n) (Fin n) F,
            (2 : ℚ) / 3 ≤
              ((Finset.univ.filter fun R : Matrix (Fin n) (Fin n) F =>
                  lineSelfCorrect O α A R = permMat A).card : ℚ) /
                (Fintype.card (Matrix (Fin n) (Fin n) F) : ℚ)) ∧
          (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card F ^ (n * n) : ℕ) : ℚ) < 1 →
            ∃ C : OracleSelfCorrector
                (X := Matrix (Fin n) (Fin n) F) (Ω := Matrix (Fin n) (Fin n) F) (F := F) k (n + 1),
              C.trial = lineSelfCorrect O α ∧
              C.totalQueries = (2 * k + 1) * (n + 1) ∧
              ∀ A : Matrix (Fin n) (Fin n) F, C.eval A = permMat A)) ∧
    (∀ (N d p : ℕ) [Fact (Nat.Prime p)], N * N < p → 2 * d + 1 < p →
      ∀ O : (Fin (2 * N * d) → ZMod p) → ZMod p,
        ((Finset.univ.filter fun y => O y ≠ MvPolynomial.eval y (ovMvPoly N d (ZMod p))).card : ℚ) /
            (Fintype.card (Fin (2 * N * d) → ZMod p) : ℚ) ≤ (1 : ℚ) / (3 * ((2 * d + 1 : ℕ) : ℚ)) →
        ∃ α : Fin (2 * d + 1) → ZMod p, Function.Injective α ∧ (∀ j, α j ≠ 0) ∧
          (∀ k : ℕ, ((8 : ℚ) / 9) ^ k * ((Fintype.card (Fin (2 * N * d) → ZMod p) : ℕ) : ℚ) < 1 →
            ∃ C : OracleSelfCorrector (X := Fin (2 * N * d) → ZMod p)
                (Ω := Fin (2 * N * d) → ZMod p) (F := ZMod p) k (2 * d + 1),
              C.trial = lineSelfCorrect O α ∧
              ∀ U V : Fin N → Fin d → Bool,
                let x := packOVVecs (ZMod p) (fun i c => boolToField (ZMod p) (U i c))
                  (fun j c => boolToField (ZMod p) (V j c))
                C.eval x = (orthPairCount U V : ZMod p) ∧ (HasOrthPair U V ↔ C.eval x ≠ 0))) :=
  ⟨fun hq O herr => lipton91_perm_worst_to_avg_line hq O herr,
   fun N d p _ hpN2 hpd O herr => brsv_ov_worst_to_avg N d p hpN2 hpd O herr⟩

/-! ## Section 4: `NC¹` / `P` Proof-of-Work Context & Evasion of `BogdanovTrevisanBlackBoxBarrier` -/

/-- **Evasion of `BogdanovTrevisanBlackBoxBarrier` Inside `P` & `NC¹` (`brsv_inP_evades_bogdanov_trevisan`):** -/
theorem brsv_inP_evades_bogdanov_trevisan :
    ((∃ (L' : Word → Bool) (D : PTimeSampler),
      InNP L' ∧ SmoothNonAdaptiveBBReduction SATCertificate.satWord L' D) →
      InCoNPPoly SATCertificate.satWord ∧ InNPPoly SATCertificate.satWord) ∧
    (∀ L : Word → Bool, InP L →
      InCoNPPoly L ∧ InNPPoly L ∧
      (∀ (L' : Word → Bool) (D : PTimeSampler), InNP L' → SmoothNonAdaptiveBBReduction L L' D →
        InCoNPPoly L ∧ InNPPoly L)) ∧
    (InNC1 bfvpWord ∧
      (InBM_P cvpWord ∧ (∀ L : Word → Bool, InBM_P L → ProjReduces L cvpWord)) ∧
      (ProjReduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L) ∧
      (KRWConjecture → ¬ ProjReduces cvpWord bfvpWord)) := by
  refine ⟨satWord_no_bb_worst_to_avg_unless_np_in_coNP_poly, fun L hP => ?_,
    ⟨bfvpWord_in_nc1, ⟨cvp_is_p_complete.1, cvp_is_p_complete.2.1⟩,
     cvp_reduces_to_bfvp_iff_p_eq_nc1.1.trans cvp_reduces_to_bfvp_iff_p_eq_nc1.2.1,
     fun hKRW => (krw_implies_cvp_not_reduces_to_bfvp hKRW).2⟩⟩
  exact ⟨inP_implies_inCoNPPoly hP, inP_implies_inNPPoly hP,
    fun L' D hNP hRed => bogdanov_trevisan_bb_implies_coNP_poly hRed hNP⟩

end PNP.BRSVFineGrainedWorstToAverageCore
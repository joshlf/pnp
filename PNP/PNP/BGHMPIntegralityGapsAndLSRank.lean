/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BGHMPTseitinAndKCnfRankLB
import PNP.TreeLikeLSAndProtectionMatrixCore

/-!
# Lovász–Schrijver Rank from the Prover–Adversary Game, and Integrality Gaps

Buresh-Oppenheim, Galesi, Hoory, Magen, and Pitassi (Theory of Computing 2 (2006), 65–90)
prove rank lower bounds for Cutting Planes and for the Lovász–Schrijver lift-and-project
systems with one method. This module carries out the Lovász–Schrijver half of that method for
the half-integral Prover–Adversary game `ProverWin` of `PNP.ChvatalGomoryRankBounds`, and
records the integrality gaps that the surviving points certify.

1. **Convexity of the semidefinite Lovász–Schrijver polytopes (`lsPlusMatPolytope_convex`).**
   Every round `N_+^r(P)` (the matrix-protected polytope `LSPlusMatPolytope r P`) is closed
   under rational convex combinations. The proof goes by induction on `r`. A convex combination
   of two protection matrices is a protection matrix: the cone conditions are preserved
   because the cone over a convex set is closed under addition and nonnegative scaling, and
   positive semidefiniteness is preserved by nonnegative combinations. Iterating gives
   closure under the uniform averages that the Prover uses (`convexPred_avg`).
2. **One game, three hierarchies (`proverWin_implies_lsPlusMatPolytope`).**
   A Prover win of length `m` puts its starting point in `N_+^m(P)`, and hence in `N^m(P)`.
   Prover moves are handled by convexity. Adversary moves on a half-integral point are
   handled by the product moment matrix `prodMomentMat x`, whose protection property is
   `halfIntegral_prodMomentMat_psdProtected`. Combined with the soundness theorems for the
   proof systems, a single certificate bounds the Chvátal–Gomory rank, the rounds of every
   `LS₊` refutation, the rounds of every linear `LS` refutation, and the rounds of every
   tree-like `LS₊` refutation (`proverWin_rank_bounds`).
3. **Applications.**
   - Expander Tseitin formulas (`tseitin_lsPlus_rounds_lb`): on any `(r, 2 + p/q)`-edge-expander,
     every `LS₊` or `LS` refutation needs more than `m` rounds whenever `q · m < p · r`. This
     holds for every graph with an `EdgeExpander` proof. The existing explicit-expander
     `LS₊` bound in `PNP.LSPlusProtectionAndPHPLowerBound` instead goes through Sum-of-Squares
     degree. For `K_n` this gives at least `(n/2 - 2)(n/2)` rounds.
   - Wide CNFs (`minWidth_lsPlus_rounds_lb`): minimum clause width `W ≥ 2` forces at least
     `W - 1` rounds.
4. **Integrality gaps.**
   - Satisfiability gap (`proverWin_maxSat_gap`): for an unsatisfiable CNF with `M` clauses,
     a Prover win of length `m` gives a point of `P^{(m)}` and of `N_+^m(P)` that satisfies
     all `M` clause inequalities, while every Boolean assignment satisfies at most `M - 1`
     clauses.
   - Independent sets in `K_n` (`cliquePolytope_integrality_gaps`): the integral optimum of
     `∑ x_i` over `IS(K_n)` is `1`. After `r` rounds, the Chvátal–Gomory closure still has a
     point of value `n / 2^{r+1}`, and the linear Lovász–Schrijver relaxation has a point of
     value `n / (r + 2)`. So the gap stays above `1` for `Θ(log n)` Chvátal–Gomory rounds
     and for `n - 2` linear `LS` rounds.

## Scope

- The `LS₊` statements use the matrix-protected polytope `LSPlusMatPolytope`, together with
  its soundness for `LSPlusCNFProof` and `TreeLSPlusProof`. The linear `LS` statements use
  the simulation `lsToLSPlus` of `LSProof` refutations.
- The satisfiability gap is the ratio `M / (M - 1)`. It records that the relaxation still
  satisfies every clause, which is weaker than the constant-factor `MAX-k-SAT` gaps that
  random formulas give.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BGHMPIntegralityGapsAndLSRank

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.TreeLikeLSAndProtectionMatrixCore
open PNP.BGHMPChvatalGomoryProtectionCore
open PNP.BGHMPTseitinAndKCnfRankLB

/-! ## Section 1: Convex Predicates and Cones -/

/-- A predicate on points of `ℚ^n` is convex: it is closed under binary convex combinations. -/
def ConvexPred {n : Nat} (K : (Fin n → ℚ) → Prop) : Prop :=
  ∀ y z : Fin n → ℚ, K y → K z → ∀ t : ℚ, 0 ≤ t → t ≤ 1 →
    K (fun i => t * y i + (1 - t) * z i)

/-- Cone membership is invariant under pointwise equal data. -/
theorem inConePoly_congr {n : Nat} {K : (Fin n → ℚ) → Prop} {c₀ d₀ : ℚ} {c d : Fin n → ℚ}
    (h : InConePoly K c₀ c) (h0 : c₀ = d₀) (h1 : ∀ i, c i = d i) : InConePoly K d₀ d := by
  have hcd : c = d := funext h1
  subst hcd
  subst h0
  exact h

/-- The cone over any set is closed under nonnegative scaling. -/
theorem inConePoly_smul {n : Nat} {K : (Fin n → ℚ) → Prop} {t c₀ : ℚ} {c : Fin n → ℚ}
    (ht : 0 ≤ t) (h : InConePoly K c₀ c) : InConePoly K (t * c₀) (fun i => t * c i) := by
  obtain ⟨h0, hc, hK⟩ := h
  refine ⟨mul_nonneg ht h0, fun i => ⟨mul_nonneg ht (hc i).1,
    mul_le_mul_of_nonneg_left (hc i).2 ht⟩, fun hpos => ?_⟩
  have ht0 : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hpos
      exact absurd hpos (lt_irrefl 0)
  have hc0 : 0 < c₀ := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hpos
      exact absurd hpos (lt_irrefl 0)
  have heq : (fun i => t * c i / (t * c₀)) = (fun i => c i / c₀) :=
    funext fun i => mul_div_mul_left (c i) c₀ ht0.ne'
  rw [heq]
  exact hK hc0

/-- The cone over a convex set is closed under addition. -/
theorem inConePoly_add {n : Nat} {K : (Fin n → ℚ) → Prop} (hK : ConvexPred K)
    {c₀ d₀ : ℚ} {c d : Fin n → ℚ} (hc : InConePoly K c₀ c) (hd : InConePoly K d₀ d) :
    InConePoly K (c₀ + d₀) (fun i => c i + d i) := by
  obtain ⟨hc0, hcb, hcK⟩ := hc
  obtain ⟨hd0, hdb, hdK⟩ := hd
  refine ⟨add_nonneg hc0 hd0, fun i => ⟨add_nonneg (hcb i).1 (hdb i).1,
    add_le_add (hcb i).2 (hdb i).2⟩, fun hpos => ?_⟩
  rcases hc0.lt_or_eq with hcpos | hczero
  · rcases hd0.lt_or_eq with hdpos | hdzero
    · have ht0 : 0 ≤ c₀ / (c₀ + d₀) := div_nonneg hc0 hpos.le
      have ht1 : c₀ / (c₀ + d₀) ≤ 1 := by
        rw [div_le_one hpos]
        linarith
      have hcomb := hK _ _ (hcK hcpos) (hdK hdpos) (c₀ / (c₀ + d₀)) ht0 ht1
      have heq : (fun i => (c i + d i) / (c₀ + d₀)) =
          (fun i => c₀ / (c₀ + d₀) * (c i / c₀) + (1 - c₀ / (c₀ + d₀)) * (d i / d₀)) := by
        funext i
        have hc' := hcpos.ne'
        have hd' := hdpos.ne'
        have hs' := hpos.ne'
        field_simp
        ring
      rw [heq]
      exact hcomb
    · have hdz : ∀ i, d i = 0 := fun i => by
        have h2 := (hdb i).2
        rw [← hdzero] at h2
        exact le_antisymm h2 (hdb i).1
      have heq : (fun i => (c i + d i) / (c₀ + d₀)) = (fun i => c i / c₀) := by
        funext i
        rw [hdz i, ← hdzero, add_zero, add_zero]
      rw [heq]
      exact hcK hcpos
  · have hcz : ∀ i, c i = 0 := fun i => by
      have h2 := (hcb i).2
      rw [← hczero] at h2
      exact le_antisymm h2 (hcb i).1
    have hdpos : 0 < d₀ := by
      rw [← hczero, zero_add] at hpos
      exact hpos
    have heq : (fun i => (c i + d i) / (c₀ + d₀)) = (fun i => d i / d₀) := by
      funext i
      rw [hcz i, ← hczero, zero_add, zero_add]
    rw [heq]
    exact hdK hdpos

/-- The left-hand side of a linear inequality is affine along convex combinations. -/
theorem cpLhsQ_convex {n : Nat} (l : CPLineq n) (y z : Fin n → ℚ) (t : ℚ) :
    cpLhsQ l (fun i => t * y i + (1 - t) * z i) = t * cpLhsQ l y + (1 - t) * cpLhsQ l z := by
  simp only [cpLhsQ, ratSum_finRange_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The LP relaxation `FracSol P` is convex. -/
theorem fracSol_convex {n : Nat} (P : PolySystem n) : ConvexPred (FracSol P) := by
  intro y z hy hz t ht0 ht1
  have ht1' : 0 ≤ 1 - t := by linarith
  refine ⟨fun i => ⟨?_, ?_⟩, fun l hl => ?_⟩
  · show 0 ≤ t * y i + (1 - t) * z i
    have := (hy.1 i).1
    have := (hz.1 i).1
    positivity
  · show t * y i + (1 - t) * z i ≤ 1
    nlinarith [(hy.1 i).2, (hz.1 i).2]
  · have h1 : (l.rhs : ℚ) ≤ cpLhsQ l y := hy.2 l hl
    have h2 : (l.rhs : ℚ) ≤ cpLhsQ l z := hz.2 l hl
    show (l.rhs : ℚ) ≤ cpLhsQ l (fun i => t * y i + (1 - t) * z i)
    rw [cpLhsQ_convex]
    nlinarith

/-! ## Section 2: Convexity of `N_+^r(P)` -/

/-- Nonnegative scaling of a quadratic form's matrix scales the form. -/
theorem quadForm_smul {m : Nat} (t : ℚ) (Y : Fin m → Fin m → ℚ) (v : Fin m → ℚ) :
    quadForm (fun i j => t * Y i j) v = t * quadForm Y v := by
  unfold quadForm bilinForm
  simp only [mul_assoc, PNP.SheraliAdamsCore.ratSum_mul_left]
  have hout : (fun i => v i * (t * PNP.SheraliAdamsCore.ratSum (List.finRange m)
      (fun j => Y i j * v j))) = (fun i => t * (v i * PNP.SheraliAdamsCore.ratSum
      (List.finRange m) (fun j => Y i j * v j))) := funext fun i => by ring
  rw [hout, PNP.SheraliAdamsCore.ratSum_mul_left]

/-- Positive semidefiniteness is preserved by nonnegative scaling. -/
theorem isRatSOSPSD_smul {m : Nat} {Y : Fin m → Fin m → ℚ} (h : IsRatSOSPSD Y) {t : ℚ}
    (ht : 0 ≤ t) : IsRatSOSPSD (fun i j => t * Y i j) := fun v => by
  rw [quadForm_smul]
  exact mul_nonneg ht (h v)

/-- **Convexity of the semidefinite Lovász–Schrijver polytopes.** Every round
`LSPlusMatPolytope r P` is closed under binary convex combinations. -/
theorem lsPlusMatPolytope_convex {n : Nat} (P : PolySystem n) :
    ∀ r : Nat, ConvexPred (LSPlusMatPolytope r P)
  | 0 => fracSol_convex P
  | r + 1 => by
      have hK := lsPlusMatPolytope_convex P r
      intro y z hy hz t ht0 ht1
      obtain ⟨Y₁, h₁⟩ := hy
      obtain ⟨Y₂, h₂⟩ := hz
      have ht1' : 0 ≤ 1 - t := by linarith
      refine ⟨fun a b => t * Y₁ a b + (1 - t) * Y₂ a b, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
      · intro a b
        show t * Y₁ a b + (1 - t) * Y₂ a b = t * Y₁ b a + (1 - t) * Y₂ b a
        rw [h₁.symm a b, h₂.symm a b]
      · show t * Y₁ 0 0 + (1 - t) * Y₂ 0 0 = 1
        rw [h₁.norm_zero, h₂.norm_zero]
        ring
      · intro i
        refine ⟨?_, ?_, ?_⟩
        · show t * Y₁ 0 i.succ + (1 - t) * Y₂ 0 i.succ = t * y i + (1 - t) * z i
          rw [(h₁.diag_eq i).1, (h₂.diag_eq i).1]
        · show t * Y₁ i.succ 0 + (1 - t) * Y₂ i.succ 0 = t * y i + (1 - t) * z i
          rw [(h₁.diag_eq i).2.1, (h₂.diag_eq i).2.1]
        · show t * Y₁ i.succ i.succ + (1 - t) * Y₂ i.succ i.succ = t * y i + (1 - t) * z i
          rw [(h₁.diag_eq i).2.2, (h₂.diag_eq i).2.2]
      · exact inConePoly_add hK (inConePoly_smul ht0 h₁.col_zero)
          (inConePoly_smul ht1' h₂.col_zero)
      · intro j
        exact inConePoly_add hK (inConePoly_smul ht0 (h₁.col_pos j))
          (inConePoly_smul ht1' (h₂.col_pos j))
      · intro j
        refine inConePoly_congr (inConePoly_add hK (inConePoly_smul ht0 (h₁.col_neg j))
          (inConePoly_smul ht1' (h₂.col_neg j))) ?_ (fun i => ?_)
        · show t * (1 - Y₁ 0 j.succ) + (1 - t) * (1 - Y₂ 0 j.succ) =
            1 - (t * Y₁ 0 j.succ + (1 - t) * Y₂ 0 j.succ)
          ring
        · show t * (Y₁ i.succ 0 - Y₁ i.succ j.succ) + (1 - t) * (Y₂ i.succ 0 - Y₂ i.succ j.succ) =
            (t * Y₁ i.succ 0 + (1 - t) * Y₂ i.succ 0) -
              (t * Y₁ i.succ j.succ + (1 - t) * Y₂ i.succ j.succ)
          ring
      · exact isRatSOSPSD_add (isRatSOSPSD_smul h₁.psd ht0) (isRatSOSPSD_smul h₂.psd ht1')

/-- A convex predicate contains every uniform average of a nonempty list of its points. -/
theorem convexPred_avg {n : Nat} {K : (Fin n → ℚ) → Prop} (hK : ConvexPred K) :
    ∀ (Y : List (Fin n → ℚ)), Y ≠ [] → (∀ y ∈ Y, K y) → ∀ x : Fin n → ℚ,
      (∀ i : Fin n, ratSum Y (fun y => y i) = (Y.length : ℚ) * x i) → K x
  | [], hY, _, _, _ => absurd rfl hY
  | [y], _, hmem, x, havg => by
      have hxy : x = y := funext fun i => by
        have h := havg i
        simp only [ratSum_cons, ratSum_nil, add_zero, List.length_singleton, Nat.cast_one,
          one_mul] at h
        exact h.symm
      subst hxy
      exact hmem _ (List.mem_singleton_self _)
  | y :: y' :: Ys, _, hmem, x, havg => by
      have hLpos : (0 : ℚ) < ((y' :: Ys).length : ℚ) := by
        rw [List.length_cons]
        positivity
      let x' : Fin n → ℚ := fun i => ratSum (y' :: Ys) (fun w => w i) / ((y' :: Ys).length : ℚ)
      have hx' : K x' := convexPred_avg hK (y' :: Ys) (List.cons_ne_nil _ _)
        (fun w hw => hmem w (List.mem_cons_of_mem _ hw)) x' (fun i => by
          show _ = _ * (ratSum (y' :: Ys) (fun w => w i) / _)
          field_simp)
      set L : ℚ := ((y' :: Ys).length : ℚ) with hL
      have ht0 : (0 : ℚ) ≤ 1 / (L + 1) := by positivity
      have ht1 : 1 / (L + 1) ≤ (1 : ℚ) := by
        rw [div_le_one (by positivity)]
        linarith
      have hcomb := hK y x' (hmem y List.mem_cons_self) hx' (1 / (L + 1)) ht0 ht1
      have heq : x = (fun i => 1 / (L + 1) * y i + (1 - 1 / (L + 1)) * x' i) := by
        funext i
        have h := havg i
        rw [ratSum_cons] at h
        have hlen : ((y :: y' :: Ys).length : ℚ) = L + 1 := by
          rw [hL, List.length_cons (a := y), Nat.cast_add, Nat.cast_one]
        rw [hlen] at h
        show x i = 1 / (L + 1) * y i + (1 - 1 / (L + 1)) *
          (ratSum (y' :: Ys) (fun w => w i) / L)
        have hL0 : L ≠ 0 := hLpos.ne'
        have hL1 : L + 1 ≠ 0 := by positivity
        have h' : L * (y i + ratSum (y' :: Ys) (fun w => w i)) = L * ((L + 1) * x i) := by
          rw [h]
        field_simp
        linarith [h']
      rw [heq]
      exact hcomb

/-! ## Section 3: From Prover Wins to Lovász–Schrijver Rank -/

/-- **Game transfer to `LS₊`.** A half-integral Prover win of length `m` puts its starting point
in the `m`-th semidefinite Lovász–Schrijver polytope `N_+^m(P)`. -/
theorem proverWin_implies_lsPlusMatPolytope {n : Nat} {P : PolySystem n} {x : Fin n → ℚ}
    {m : Nat} (h : ProverWin P x m) : LSPlusMatPolytope m P x := by
  induction h with
  | base hfrac => exact hfrac
  | proverMove Y hY havg _ ih => exact convexPred_avg (lsPlusMatPolytope_convex P _) Y hY ih _ havg
  | advMove hx_half _ _ _ ih_stay ih0 ih1 =>
      exact ⟨prodMomentMat _, halfIntegral_prodMomentMat_psdProtected hx_half ih_stay
        (fun j hj => ⟨ih0 j hj, ih1 j hj⟩)⟩

/-- **Game transfer to linear `LS`.** A half-integral Prover win of length `m` puts its starting
point in the `m`-th linear Lovász–Schrijver polytope `N^m(P)`. -/
theorem proverWin_implies_lsPolytope {n : Nat} {P : PolySystem n} {x : Fin n → ℚ}
    {m : Nat} (h : ProverWin P x m) : LSPolytope m P x :=
  lsPlusMatPolytope_subset_lsPolytope m P x (proverWin_implies_lsPlusMatPolytope h)

/-- A Prover win of length `m` forces every `LS₊` refutation to use more than `m` rounds. -/
theorem proverWin_lsPlusCNF_rounds_gt {n : Nat} {cnf : CNF n} {x : Fin n → ℚ} {m : Nat}
    (h : ProverWin (cnfToPolySystem cnf) x m) (π : LSPlusCNFProof cnf) : m < π.rounds := by
  have hns := lsPlusCNFProof_sound_lsPlusMatPolytope π (proverWin_implies_lsPlusMatPolytope h)
  omega

/-- A Prover win of length `m` forces every linear `LS` refutation to use more than `m`
rounds. -/
theorem proverWin_lsProof_rounds_gt {n : Nat} {cnf : CNF n} {x : Fin n → ℚ} {m : Nat}
    (h : ProverWin (cnfToPolySystem cnf) x m) (π : PNP.SheraliAdamsCore.LSProof cnf) :
    m < π.rounds := by
  have hlt := proverWin_lsPlusCNF_rounds_gt h (lsToLSPlus π)
  rwa [(ls_simulates_in_lsPlus π).1] at hlt

/-- A Prover win of length `m` forces every tree-like `LS₊` refutation to use more than `m`
rounds. -/
theorem proverWin_treeLSPlus_rounds_gt {n : Nat} {cnf : CNF n} {x : Fin n → ℚ} {m : Nat}
    (h : ProverWin (cnfToPolySystem cnf) x m) (π : TreeLSPlusProof cnf) :
    m < π.tree.rounds :=
  treeLSPlusProof_rounds_gt_of_lsPlusMatPolytope π (proverWin_implies_lsPlusMatPolytope h)

/-- **One certificate, all hierarchies.** For an unsatisfiable CNF, a half-integral Prover win
of length `m` bounds the exact Chvátal–Gomory rank, the division depth of every Cutting Planes
refutation, and the rounds of every `LS₊`, linear `LS`, and tree-like `LS₊` refutation. -/
theorem proverWin_rank_bounds {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    {x : Fin n → ℚ} {m : Nat} (h : ProverWin (cnfToPolySystem cnf) x m) :
    m < cnfCGRank cnf hunsat ∧
      (∀ π : CPProof cnf, m < cpDivisionDepth π) ∧
      (∀ π : LSPlusCNFProof cnf, m < π.rounds) ∧
      (∀ π : PNP.SheraliAdamsCore.LSProof cnf, m < π.rounds) ∧
      (∀ π : TreeLSPlusProof cnf, m < π.tree.rounds) := by
  have hcg := lt_cgRank_of_proverWin (emptyIntHull_of_unsat hunsat) h
  refine ⟨hcg, fun π => ?_, proverWin_lsPlusCNF_rounds_gt h, proverWin_lsProof_rounds_gt h,
    proverWin_treeLSPlus_rounds_gt h⟩
  have hle := cnfCGRank_le_cpDivisionDepth hunsat π
  exact Nat.lt_of_lt_of_le hcg hle

/-! ## Section 4: Applications -/

/-- **Expander Tseitin `LS₊` and `LS` round lower bound.** On an `(r, 2 + p/q)`-edge-expander
with `r ≥ 1`, the all-`1/2` point lies in `N_+^m` of the Tseitin polytope, and every `LS₊` or
linear `LS` refutation of the Tseitin CNF needs more than `m` rounds, whenever `q · m < p · r`. -/
theorem tseitin_lsPlus_rounds_lb (G : TseitinGraph) (charge : Fin G.numV → Bool)
    {r p q : Nat} (hr : 1 ≤ r) (hexp : EdgeExpander G r p q) {m : Nat} (hm : q * m < p * r) :
    LSPlusMatPolytope m (cnfToPolySystem (tseitinCNF G charge)) (fun _ => (1 : ℚ) / 2) ∧
      (∀ π : LSPlusCNFProof (tseitinCNF G charge), m < π.rounds) ∧
      (∀ π : PNP.SheraliAdamsCore.LSProof (tseitinCNF G charge), m < π.rounds) := by
  have hwin := tseitin_halfPoint_proverWin G charge hr hexp hm
  exact ⟨proverWin_implies_lsPlusMatPolytope hwin, proverWin_lsPlusCNF_rounds_gt hwin,
    proverWin_lsProof_rounds_gt hwin⟩

/-- **Complete-graph Tseitin `LS₊` lower bound.** For `n ≥ 6`, every `LS₊` refutation of the
odd-charge Tseitin CNF of `K_n` uses at least `(n/2 - 2)(n/2)` rounds. -/
theorem completeGraphTseitin_lsPlus_rounds_lb {n : Nat} (hn : 6 ≤ n)
    (π : LSPlusCNFProof (tseitinCNF (completeGraph n) (completeOddCharge n))) :
    (n / 2 - 2) * (n / 2) ≤ π.rounds := by
  have hpos : 1 ≤ (n / 2 - 2) * (n / 2) := Nat.mul_pos (by omega) (by omega)
  have hlt := proverWin_lsPlusCNF_rounds_gt (completeGraphTseitin_halfPoint_proverWin hn) π
  omega

/-- **Wide-CNF `LS₊` lower bound.** If every clause of a CNF mentions at least `W ≥ 2` distinct
variables, every `LS₊` refutation uses at least `W - 1` rounds. -/
theorem minWidth_lsPlus_rounds_lb {n W : Nat} {cnf : CNF n} (hW2 : 2 ≤ W)
    (hW : MinClauseWidth W cnf) (π : LSPlusCNFProof cnf) : W - 1 ≤ π.rounds := by
  have hlt := proverWin_lsPlusCNF_rounds_gt (minWidth_halfPoint_proverWin hW hW2) π
  omega

/-! ## Section 5: Integrality Gaps -/

/-- Number of clauses of `cnf` whose clause inequality holds at the rational point `x`. -/
noncomputable def fracSatCount {n : Nat} (cnf : CNF n) (x : Fin n → ℚ) : Nat := by
  classical
  exact (cnf.filter (fun c => decide (cpHoldsQ (clauseToCPLineq c) x))).length

/-- Number of clauses of `cnf` satisfied by the Boolean assignment `a`. -/
def boolSatCount {n : Nat} (cnf : CNF n) (a : Assignment n) : Nat :=
  (cnf.filter (fun c => c.eval a)).length

/-- Every point of the LP relaxation satisfies all clause inequalities. -/
theorem fracSatCount_of_fracSol {n : Nat} {cnf : CNF n} {x : Fin n → ℚ}
    (hx : FracSol (cnfToPolySystem cnf) x) : fracSatCount cnf x = cnf.length := by
  classical
  unfold fracSatCount
  rw [List.filter_eq_self.mpr]
  intro c hc
  exact decide_eq_true (hx.2 _ (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- An unsatisfiable CNF has, under every Boolean assignment, at least one falsified clause. -/
theorem boolSatCount_lt_of_unsat {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    (a : Assignment n) : boolSatCount cnf a + 1 ≤ cnf.length := by
  have hfalse := hunsat a
  unfold CNF.eval at hfalse
  obtain ⟨c, hc, hcf⟩ := List.all_eq_false.mp hfalse
  unfold boolSatCount
  have hlt : (cnf.filter (fun c => c.eval a)).length < cnf.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨c, hc, hcf⟩
  omega

/-- **Satisfiability integrality gap.** For an unsatisfiable CNF with a half-integral Prover win
of length `m` from `x`: the point `x` lies in both the `m`-th Chvátal–Gomory closure and
`N_+^m`, it satisfies every one of the `M` clause inequalities, and every Boolean assignment
satisfies at most `M - 1` clauses. -/
theorem proverWin_maxSat_gap {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable)
    {x : Fin n → ℚ} {m : Nat} (h : ProverWin (cnfToPolySystem cnf) x m) :
    CGPolytope m (cnfToPolySystem cnf) x ∧
      LSPlusMatPolytope m (cnfToPolySystem cnf) x ∧
      fracSatCount cnf x = cnf.length ∧
      ∀ a : Assignment n, boolSatCount cnf a + 1 ≤ cnf.length := by
  have hcg := proverWin_implies_cgPolytope h
  have hfrac : FracSol (cnfToPolySystem cnf) x :=
    (cgPolytope_zero_iff_fracSol _ x).mp (cgPolytope_anti (Nat.zero_le m) hcg)
  exact ⟨hcg, proverWin_implies_lsPlusMatPolytope h, fracSatCount_of_fracSol hfrac,
    boolSatCount_lt_of_unsat hunsat⟩

/-- The rational left-hand side of the edge constraint `x_i + x_j ≤ 1` is `-x_i - x_j`. -/
theorem cpLhsQ_pairExclusion {n : Nat} {i j : Fin n} (x : Fin n → ℚ) :
    cpLhsQ (pairExclusion i j) x = -x i - x j := by
  classical
  simp only [cpLhsQ, pairExclusion, ratSum_finRange_eq_sum]
  have hterm : ∀ v : Fin n, (((if v == i then (-1 : Int) else 0) +
      (if v == j then (-1 : Int) else 0) : Int) : ℚ) * x v =
      (if v = i then -x v else 0) + (if v = j then -x v else 0) := by
    intro v
    simp only [beq_iff_eq]
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun v _ => hterm v, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  ring

/-- Every edge constraint `x_i + x_j ≤ 1` with `i < j` belongs to `cliquePolytope n`. -/
theorem pairExclusion_mem_cliquePolytope {n : Nat} {i j : Fin n} (hij : i.val < j.val) :
    pairExclusion i j ∈ cliquePolytope n := by
  unfold cliquePolytope
  rw [List.mem_flatMap]
  refine ⟨i, List.mem_finRange i, ?_⟩
  rw [List.mem_map]
  exact ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, rfl⟩

/-- An integral point of `IS(K_n)` has at most one coordinate equal to `1`. -/
theorem intSol_cliquePolytope_sum_le_one {n : Nat} {a : Assignment n}
    (ha : IntSol (cliquePolytope n) a) : ∑ i, assignToRat a i ≤ 1 := by
  classical
  have hpair : ∀ i j : Fin n, i ≠ j → a i = true → a j = true → False := by
    intro i j hne hi hj
    have key : ∀ u v : Fin n, u.val < v.val → a u = true → a v = true → False := by
      intro u v huv hu hv
      have hl := (cpHoldsQ_assignToRat_iff _ a).mpr (ha _ (pairExclusion_mem_cliquePolytope huv))
      unfold cpHoldsQ at hl
      rw [cpLhsQ_pairExclusion] at hl
      simp only [assignToRat, hu, hv, ↓reduceIte, pairExclusion] at hl
      norm_num at hl
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact key i j h hi hj
    · exact key j i h hj hi
  have hsum : ∑ i, assignToRat a i = ((Finset.univ.filter (fun i => a i = true)).card : ℚ) := by
    simp only [assignToRat]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum]
  have hcard : (Finset.univ.filter (fun i => a i = true)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hne
    exact hpair i j hne hi hj
  exact_mod_cast hcard

/-- **Independent-set integrality gaps on `K_n`.** The integral optimum of `∑ x_i` over
`IS(K_n)` is at most `1`. After `r` rounds the Chvátal–Gomory closure still contains a point of
value `n / 2^{r+1}`, and the linear Lovász–Schrijver relaxation still contains a point of
value `n / (r + 2)`. -/
theorem cliquePolytope_integrality_gaps (n r : Nat) :
    (∀ a : Assignment n, IntSol (cliquePolytope n) a → ∑ i, assignToRat a i ≤ 1) ∧
      (∃ x : Fin n → ℚ, CGPolytope r (cliquePolytope n) x ∧
        ∑ i, x i = (n : ℚ) / ((2 ^ (r + 1) : Nat) : ℚ)) ∧
      (∃ x : Fin n → ℚ, LSPolytope r (cliquePolytope n) x ∧
        ∑ i, x i = (n : ℚ) / ((r + 2 : Nat) : ℚ)) := by
  refine ⟨fun a ha => intSol_cliquePolytope_sum_le_one ha,
    ⟨_, cliquePolytope_cgPolytope_survives n r, ?_⟩, ⟨_, clique_lsPolytope_survives n r, ?_⟩⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end PNP.BGHMPIntegralityGapsAndLSRank

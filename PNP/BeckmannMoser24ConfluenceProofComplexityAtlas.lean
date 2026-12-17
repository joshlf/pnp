/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BeckmannMoser24DisjointParAndGACore
import PNP.BeckmannMoser24ConfluenceUpperTheorem
import PNP.BeckmannMoser24CRAndLambdaLBTheorem

/-!
# Beckmann–Moser (2024): Proof Complexity of Confluence and Church–Rosser Atlas

Zero-Mathlib top-level atlas unifying the complete formalization of Arnold Beckmann and Georg
Moser, *"On Complexity of Confluence and Church-Rosser Proofs"*, *MFCS 2024*, LIPIcs Vol. 306,
Art. 21, pp. 21:1–21:16 (`doi:10.4230/LIPIcs.MFCS.2024.21`), across four modules:

1. `PNP.BeckmannMoser24DisjointParAndGACore`: disjoint parallel rewriting `DisjointParStep` over
   `Huet80.{Term, Pos, TRS}`, explicit bridge into `Huet80.ParStep` (note: importing
   `Huet80KnuthBendixConfluenceTheorem` transitively pulls one repository-local finite-combinatorics
   Mathlib dependency via `Huet80TermUnificationCriticalPairCore`; this atlas adds zero Mathlib
   imports), Lemma 5 (diamond property), Proposition 6 (residual `T / S` uniqueness), total
   generalised-ancestor map `stepGA` across function and variable positions, and single-square
   Proposition 11 with collision preservation.
2. `PNP.BeckmannMoser24ConfluenceUpperTheorem`: full orthogonal tiling grid, full-rectangle
   Proposition 11, Lemma 13 (ancestral pair injectivity across all positions including variables
   and vertically-created symbols), Lemma 14 (residual redex bounds), Corollary 15
   (`|t''| ≤ |t| · |t'|`), subtraction-free Corollary 16 (`4 · L ≤ ‖P‖²` and `2 · L ≤ ‖P‖²`),
   shrinking-first sequentialization with growing-first overshoot witness (`9 → 12 → 7`),
   Theorem 17 (`(J.steps + 1) · J.maxTermSize ≤ ‖P‖⁴` and `‖J‖ ≤ ‖P‖⁴`), Corollary 18
   (`Conf_R(n) ≤ n⁴`), and Theorem 22 (`|b| ≤ ∏ |aᵢ|`).
3. `PNP.BeckmannMoser24CRAndLambdaLBTheorem`: pure-`Nat` Lemma 8 transfer lemmas, Proposition 9
   (`R₁`, `‖Pₙ‖ ≤ 13 · L_join`), Proposition 10 (fixed 2-rule `R₂*`, `|Uₙ| · |Vₙ| ≤ 3 · |d|`),
   Theorem 19 & Corollary 20 (fixed 2-rule `R₃*`, `2 · ‖Dₖ‖ + 2 = 5k² + 3k ≤ 8k²`,
   `|Uᵏ| + 1 = 2^(k+1)`), repaired Proposition 21 on the indexed `4k`-rule family `R^{(k)}`
   (`∏ |aᵢ| = 4 · 72^(k-1) ≤ |b|⁷`, `|b| = 2^(k+1)`) paired with the fixed-`R₃*` negative control
   (`|Uᵏ|ᵐ < ∏ |aᵢ|` at `k = 4ᵐ`), and Proposition 23 over `CR36ChurchRosserAndNormalFormTheorem`
   (zero Mathlib imports; `termSize d + 7 = 8 · 2ᵏ`, peak size `22k² + 12k + 1`, endpoint product
   `99k² + 20k + 1`).
4. This module (`PNP.BeckmannMoser24ConfluenceProofComplexityAtlas`): unified master theorem and
   executable ground witnesses (`k = 2, 3` and the sequentialization-order separation).
-/

namespace PNP.BeckmannMoser24ConfluenceProofComplexityAtlas

open PNP.Huet80AbstractRewritingCore
open PNP.Huet80TermUnificationCriticalPairCore
open PNP.Huet80KnuthBendixConfluenceTheorem
open PNP.BeckmannMoser24DisjointParAndGACore
open PNP.BeckmannMoser24ConfluenceUpperTheorem
open PNP.BeckmannMoser24CRAndLambdaLBTheorem

/-- **Unified Master Theorem (Beckmann–Moser 2024 — Proof Complexity of Confluence & Church–Rosser):**
Packages the disjoint-parallel diamond & generalised-ancestor core (Lemma 5, Prop. 6, Prop. 11),
the orthogonal polynomial confluence & product Church–Rosser upper bounds (Lemmas 13–14,
Corollaries 15–16, shrinking-first sequentialization with growing-first overshoot witness,
Theorem 17, Corollary 18, Theorem 22), and the matching TRS & untyped `λ`-calculus lower bounds
(Lemma 8, Propositions 9–10, Theorem 19 / Corollary 20, repaired indexed Proposition 21 with
fixed-`R₃*` falsification, and Proposition 23 over `CR36`). -/
theorem beckmannMoser24_confluence_complexity_atlas :
    -- Part I: Disjoint parallel core, bridge, Lemma 5, Proposition 6, single-square Proposition 11
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} {s t : Term F V},
      DisjointParStep R s t → ParStep R s t) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (_ : IsOrthogonal R) {s t₁ t₂ : Term F V}
      (_ : DisjointParStep R s t₁) (_ : DisjointParStep R s t₂),
      ∃ w, Nonempty (DisjointParStep R t₁ w) ∧ Nonempty (DisjointParStep R t₂ w)) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (horth : IsOrthogonal R)
      {s t₁ t₁' t₂ t₂' : Term F V} (dH₁ : DisjointParStep R s t₁) (dH₂ : DisjointParStep R s t₁')
      (dV₁ : DisjointParStep R s t₂) (dV₂ : DisjointParStep R s t₂'),
      (∀ p, p ∈ dH₁.redexes ↔ p ∈ dH₂.redexes) → (∀ p, p ∈ dV₁.redexes ↔ p ∈ dV₂.redexes) →
      (diamondSquare horth dH₁ dV₁).vertRes.redexes.Pairwise PosDisjoint ∧
      (diamondSquare horth dH₁ dV₁).join = (diamondSquare horth dH₂ dV₂).join ∧
      ∀ q, q ∈ (diamondSquare horth dH₁ dV₁).vertRes.redexes ↔
           q ∈ (diamondSquare horth dH₂ dV₂).vertRes.redexes) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (horth : IsOrthogonal R) {s t₁ t₂ : Term F V}
      (dH : DisjointParStep R s t₁) (dV : DisjointParStep R s t₂) (p : Pos),
      ((diamondSquare horth dH dV).join.atPos p).isSome →
      stepGA dH (stepGA (diamondSquare horth dH dV).vertRes p) =
      stepGA dV (stepGA (diamondSquare horth dH dV).horizRes p)) ∧
    -- Part II: Full-rectangle Prop. 11, Lemmas 13–14, Cor. 15–16, sequentialization, Thm. 17, Cor. 18, Thm. 22
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (horth : IsOrthogonal R) {t t' : Term F V}
      (P : Peak R t t') (μ : Nat) (hμ : μ ≤ P.right.steps) (ν : Nat) (hν : ν ≤ P.left.steps)
      {p₁ p₂ : Pos},
      ((gridTerm horth P μ hμ ν hν).atPos p₁).isSome →
      ((gridTerm horth P μ hμ ν hν).atPos p₂).isSome →
      vertGA horth P 0 μ hμ ν hν p₁ = vertGA horth P 0 μ hμ ν hν p₂ →
      horizGA horth P μ hμ 0 ν hν p₁ = horizGA horth P μ hμ 0 ν hν p₂ → p₁ = p₂) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (horth : IsOrthogonal R) {t t' : Term F V}
      (P : Peak R t t'),
      4 * (joinOfPeak horth P).steps ≤ P.size * P.size ∧
      2 * (joinOfPeak horth P).steps ≤ P.size * P.size) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} {s t : Term F V} (d : DisjointParStep R s t),
      (toSeqDerivBounded d).steps = d.redexes.length ∧
      (toSeqDerivBounded d).maxTermSize ≤ max s.size t.size) ∧
    (seqOrderSrc.size = 9 ∧ seqOrderTgt.size = 7 ∧
      (∃ dGrow : SeqDeriv seqOrderTRS seqOrderSrc seqOrderTgt,
        dGrow.steps = 2 ∧ dGrow.maxTermSize = 12 ∧ max seqOrderSrc.size seqOrderTgt.size < dGrow.maxTermSize) ∧
      (∃ dShrink : SeqDeriv seqOrderTRS seqOrderSrc seqOrderTgt,
        dShrink.steps = 2 ∧ dShrink.maxTermSize = 9 ∧
        dShrink.maxTermSize ≤ max seqOrderSrc.size seqOrderTgt.size)) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (horth : IsOrthogonal R) {t t' : Term F V}
      (P : Peak R t t'),
      let J := joinOfPeak horth P
      J.join.size ≤ t.size * t'.size ∧ 2 * J.steps ≤ P.size * P.size ∧
      J.maxTermSize ≤ P.size * P.size ∧ (J.steps + 1) * J.maxTermSize ≤ P.size ^ 4 ∧
      J.size ≤ P.size ^ 4) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (_ : IsOrthogonal R) (n : Nat) {t t' : Term F V}
      (P : Peak R t t'), P.size ≤ n → ∃ J : JoinDeriv R t t', J.size ≤ n ^ 4) ∧
    (∀ {F V : Type} [DecidableEq V] {R : TRS F V} (_ : IsOrthogonal R) {a b : Term F V}
      (D : EqDeriv R a b), ∃ J : JoinDeriv R a b, J.join.size ≤ D.prodSize) ∧
    -- Part III: Lower bounds (Lem. 8, Prop. 9, Prop. 10, Thm. 19/Cor. 20, Prop. 21 + neg. control, Prop. 23)
    (∀ {e e₁ e₂ : Nat → Nat} {c₁ c₂ : Nat},
      (∀ n, e₁ n ≤ c₁ * e n) → (∀ n, e n ≤ c₂ * e₂ n) → ∀ n, e₁ n ≤ (c₁ * c₂) * e₂ n) ∧
    (∀ {e e₁ e₂ : Nat → Nat} {c₁ c₂ : Nat},
      (∀ n, e₁ n ≤ (e n) ^ c₁) → (∀ n, e n ≤ (e₂ n) ^ c₂) → ∀ n, e₁ n ≤ (e₂ n) ^ (c₁ * c₂)) ∧
    (∀ n, 1 ≤ n → IsOrthogonal trsR1 ∧
      ∃ P : Peak trsR1 (prop9U n) (prop9V n), P.size ≤ 13 * (n * 2 ^ n) ∧
        ∀ J : JoinDeriv trsR1 (prop9U n) (prop9V n), n * 2 ^ n ≤ J.steps ∧ P.size ≤ 13 * J.steps) ∧
    (∀ n, IsOrthogonal trsR2 ∧ Nonempty (Peak trsR2 (prop10U n) (prop10V n)) ∧
      ∀ d, RedStar (TRSStep trsR2) (prop10U n) d → RedStar (TRSStep trsR2) (prop10V n) d →
        2 ^ n * (2 ^ (n + 1) - 1) ≤ d.size ∧ (prop10U n).size * (prop10V n).size ≤ 3 * d.size) ∧
    (∀ k (hk : 1 ≤ k), IsOrthogonal trsR3 ∧
      2 * (thm19EqDeriv k hk).size + 2 = 5 * k * k + 3 * k ∧ (thm19EqDeriv k hk).size ≤ 4 * k * k ∧
      ∀ c, RedStar (TRSStep trsR3) (thm19T k 1) c → RedStar (TRSStep trsR3) (thm19T k k) c →
        c = thm19U k ∧ c.size + 1 = 2 ^ (k + 1)) ∧
    (∀ m, ∃ (k : Nat) (hk : 1 ≤ k), (thm19U k).size ^ m < (thm19EqDeriv k hk).prodSize) ∧
    (∀ k (hk : 1 ≤ k), (trsR4 k).length = 4 * k ∧ IsOrthogonal (trsR4 k) ∧
      (prop21EqDeriv k hk).prodSize = 4 * 72 ^ (k - 1) ∧
      ∀ b, RedStar (TRSStep (trsR4 k)) (prop21TBar 1) b →
        RedStar (TRSStep (trsR4 k)) (prop21TBar k) b →
        b = prop21NF k ∧ b.size = 2 ^ (k + 1) ∧ (prop21EqDeriv k hk).prodSize ≤ b.size ^ 7) ∧
    (∀ k, (lamDerivTU k).size + (lamDerivTV k).tailSize = 22 * k * k + 12 * k + 1 ∧
      PNP.CR36UntypedLambdaCore.termSize (lamU k) * PNP.CR36UntypedLambdaCore.termSize (lamV k) =
        99 * k * k + 20 * k + 1 ∧
      PNP.CR36UntypedLambdaCore.BetaStar (lamT k) (lamU k) ∧
      PNP.CR36UntypedLambdaCore.BetaStar (lamT k) (lamV k) ∧
      ∀ d, PNP.CR36UntypedLambdaCore.BetaStar (lamU k) d →
        PNP.CR36UntypedLambdaCore.BetaStar (lamV k) d →
        d = lamW k ∧ PNP.CR36UntypedLambdaCore.termSize d + 7 = 8 * 2 ^ k) :=
  ⟨DisjointParStep.toParStep,
   lemma5_disjointParStep_diamond,
   prop6_residual_unique,
   prop11_single_square_ga_unique,
   lemma13_ga_pair_injective,
   corollary16_join_steps_le,
   fun d => ⟨toSeqDerivBounded_steps d, toSeqDerivBounded_maxTermSize d⟩,
   seqOrder_growing_first_overshoot_vs_shrinking_first,
   theorem17_confluence_poly_bound,
   corollary18_conf_biquadratic,
   theorem22_cr_prod_upper_bound,
   lemma8_linear_transfer,
   lemma8_poly_transfer,
   prop9_linear_join_steps_lb,
   prop10_linear_join_size_lb,
   thm19_cor20_cr_exp_lb,
   prop21_fixed_r3_falsification,
   prop21_indexed_r4_sharp_product_lb,
   prop23_lambda_exp_confluence_lb⟩

/-! ## Concrete Executable Ground Witnesses (`decide` / `rfl`) -/

/-- Ground witness for the sequentialization-order separation: growing-first overshoots
`max 9 7 = 9` to `12`, while shrinking-first drops to `4 ≤ 9`. -/
theorem witness_seqOrder_sizes :
    seqOrderSrc.size = 9 ∧ seqOrderGrowMid.size = 12 ∧ seqOrderShrinkMid.size = 4 ∧
    seqOrderTgt.size = 7 ∧ max seqOrderSrc.size seqOrderTgt.size < seqOrderGrowMid.size ∧
    seqOrderShrinkMid.size ≤ max seqOrderSrc.size seqOrderTgt.size := by
  decide

/-- Ground witness for Proposition 9 (`R₁`) at `n = 2, 3`. -/
theorem witness_prop9_k2_k3 :
    countA (prop9V 2) = 8 ∧ countA (prop9V 3) = 24 ∧
    (prop9U 2).size = 9 ∧ (prop9V 2).size = 15 := by
  decide

/-- Ground witness for Proposition 10 (`R₂*`) at `n = 2, 3`. -/
theorem witness_prop10_k2_k3 :
    fgLeaves (prop10V 2) = 4 ∧ minNonFG (prop10U 2) = 7 ∧
    fgLeaves (prop10V 3) = 8 ∧ minNonFG (prop10U 3) = 15 := by
  decide

/-- Ground witness for Theorem 19 / Corollary 20 (`R₃*`) at `k = 2, 3`. -/
theorem witness_thm19_k2_k3 :
    (thm19EqDeriv 2 (by omega)).size = 12 ∧ (thm19U 2).size = 7 ∧
    (thm19EqDeriv 3 (by omega)).size = 26 ∧ (thm19U 3).size = 15 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Ground witness for repaired Proposition 21 (`R^{(k)}`) at `k = 2, 3`. -/
theorem witness_prop21_k2_k3 :
    (trsR4 2).length = 8 ∧ (prop21EqDeriv 2 (by omega)).prodSize = 288 ∧ (prop21NF 2).size = 8 ∧
    (trsR4 3).length = 12 ∧ (prop21EqDeriv 3 (by omega)).prodSize = 20736 ∧
    (prop21NF 3).size = 16 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Ground witness for Proposition 23 (untyped `λ`-calculus over `CR36`) at `k = 2, 3`. -/
theorem witness_prop23_k2_k3 :
    PNP.CR36UntypedLambdaCore.termSize (lamU 2) = 23 ∧
    PNP.CR36UntypedLambdaCore.termSize (lamV 2) = 19 ∧
    PNP.CR36UntypedLambdaCore.termSize (lamW 2) = 25 ∧
    PNP.CR36UntypedLambdaCore.isBetaNF (lamW 2) = true ∧
    PNP.CR36UntypedLambdaCore.termSize (lamU 3) = 34 ∧
    PNP.CR36UntypedLambdaCore.termSize (lamV 3) = 28 ∧
    PNP.CR36UntypedLambdaCore.termSize (lamW 3) = 57 ∧
    PNP.CR36UntypedLambdaCore.isBetaNF (lamW 3) = true ∧
    (lamDerivTU 2).size + (lamDerivTV 2).tailSize = 113 ∧
    (lamDerivTU 3).size + (lamDerivTV 3).tailSize = 235 ∧
    lamBodyB ≠ lamBodyC :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

end PNP.BeckmannMoser24ConfluenceProofComplexityAtlas

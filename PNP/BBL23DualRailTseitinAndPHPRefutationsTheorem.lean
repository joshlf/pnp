/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BBL23WeightedPCMaxSATCompletenessCore
import PNP.BBL23DualRailCircResAndTseitinCore
import PNP.CircularProofsAtseriasLauriaAtlas
import PNP.PolynomialCalculusPHPCore

/-!
# Bonacina–Bonet–Levy (2023/2024) `PHP` Refutations & `Figure 1` Incomparability Diamond

This module formalizes the Pigeonhole Principle minimal-unsatisfiability refutation and the full
proof-complexity separation and incomparability diamond of Ilario Bonacina, Maria Luisa Bonet, and
Jordi Levy, *Polynomial Calculus for MaxSAT* (Proc. SAT 2023, LIPIcs vol. 271, pp. 5:1–5:17,
`doi:10.4230/LIPIcs.SAT.2023.5`; *Artificial Intelligence* 337 (2024), 104208,
`doi:10.1016/j.artint.2024.104208`):

1. **Direct Pure-`IsSplitOnly` `O(n^3)` Twin-Variable `PHP_{n+1 -> n}` `[1, 1]` Refutation in
   `wPC_{F_q, Z}` & Exact Minimal Unsatisfiability (`Section 1`):**
   - Over **every** finite field `Fq` (and specialized to `ZMod 2`), constructs a self-contained,
     pure-`IsSplitOnly` (`0` `sum` steps, `0` `CircRes` detour) `WPCZProofOf` deriving `⟨1, 1⟩`
     from `twinEncodeCNF Fq (phpCNF n)` (`= twinEncodeCNF Fq (phpCNFM (n + 1) n)`) in
     `≤ 25 * (n + 1) ^ 3 + 10` steps (`wpcZ_phpCNF_pure_splitOnly_refutation`,
     `wpcZ_f2_phpCNF_pure_splitOnly_refutation`), paired with `phpAlmostSatAssign n` certifying
     exact minimal-unsatisfiability cost `costH = 1` (`costH_phpCNF_eq_one`).

2. **Syntactic `PC`/`PCR` Simulation of `wPC_{F_q, N}`, `PHP` Lower-Bound Transfers, & Complete
   `Figure 1` Separation / Incomparability Diamond (`Section 2`):**
   - Proves positive-weight ideal containment (`wpcN_preserves_ideal_span`), twin-variable `PCR`
     linear degree lower bounds on `phpCNF n` (`pcr_phpCNF_degree_ge_n`), and simulation of
     `PC`-backed `wPC_{F_q, N}` refutations by `PolynomialCalculusPHP.PCProof`
     (`PCBackedWPCNProof`, `pcBackedWPCN_to_pcProof`, `pcBackedWPCN_phpCNF_exp_monomial_lb`).
   - Proves the master BBL `Figure 1` separation and incomparability diamond
     (`bbl23_figure1_separation_and_incomparability_diamond`) uniting upward polynomial
     simulations (`MaxRes`/`MaxResW → wPC_{F_q, N} → wPC_{F_q, Z}`,
     `DAGRes → CircRes → wPC_{F_q, Z}`) with exponential separations on `Tseitin(G, σ)`,
     expander `𝔽₂`-linear systems, and `phpCNF n`.

## References

- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2023), *Polynomial Calculus for MaxSAT*,
  Proc. 26th International Conference on Theory and Applications of Satisfiability Testing
  (SAT 2023), LIPIcs vol. 271, pp. 5:1–5:17, `doi:10.4230/LIPIcs.SAT.2023.5`.
- Ilario Bonacina, Maria Luisa Bonet, and Jordi Levy (2024), *Polynomial calculus for MaxSAT*,
  Artificial Intelligence 337, 104208, `doi:10.1016/j.artint.2024.104208`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BBL23DualRailTseitinAndPHPRefutationsTheorem

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution
  (Lit Clause CNF phpVar phpVar_inj decodePhpVar phpVar_decodePhpVar phpTotalityClause
    phpInjectivityClause phpCNF)
open PNP.DAGResolutionWidthSize (DAGResProof)
open PNP.Urquhart87ResolutionClauseWidthCore (ResProof)
open PNP.Urquhart87ExpanderTseitinCore (UrqGraph VertexCharge tseitinCNF)
open PNP.MaxSATResolutionCore
open PNP.MaxResWeakeningAndCompleteness
open PNP.CircularResolutionFlowCore (CircResProof circRes_sound dagRes_to_circRes)
open PNP.CircularResolutionToSheraliAdams (expander_circRes_exp_size_lb)
open PNP.SheraliAdamsToCircularResolution (phpCircResProof circRes_exp_beats_resolution)
open PNP.IdealProofSystem (cnfToPolySystem boolAxiomCircuit)
open PNP.PolynomialCalculusPHP
  (phpCNFM phpVarIdx sparsePolyToMvPoly mvPolyToSparsePoly sparsePolyToMvPoly_mvPolyToSparsePoly
    PCProof PCRProof PCLine PCRule PCValid pcValid_append toMvPoly_boolAxiomCircuit
    pc_phpCNF_degree_ge_n pc_phpCNF_monomialCount_ge_exp)
open PNP.BBL23WeightedPolynomialCalculusCore
open PNP.BBL23WeightedPCMaxSATCompletenessCore
open PNP.BBL23DualRailCircResAndTseitinCore


/-! ## Section 1: Pure-`IsSplitOnly` `O(n^3)` Twin-Variable `PHP_{n+1 -> n}` Refutation -/

noncomputable section

private theorem perm_by_count {α : Type} {l₁ l₂ : List α}
    (h : ∀ [DecidableEq α] (x : α), l₁.count x = l₂.count x) : l₁.Perm l₂ := by
  classical
  exact List.perm_iff_count.mpr h

/-- `PolynomialCalculusPHP.phpCNFM (n + 1) n` coincides definitionally with `phpCNF n`. -/
theorem phpCNFM_succ_eq_phpCNF (n : Nat) : phpCNFM (n + 1) n = phpCNF n := rfl

/-- Positive twin variable `x_v = X (v, true)` over `TwinVar N`. -/
def twinPosPoly (Fq : Type) [CommSemiring Fq] {N : Nat} (v : Fin N) :
    MvPolynomial (TwinVar N) Fq :=
  MvPolynomial.X (v, true)

/-- Complementary twin variable `x̄_v = X (v, false)` over `TwinVar N`. -/
def twinNegPoly (Fq : Type) [CommSemiring Fq] {N : Nat} (v : Fin N) :
    MvPolynomial (TwinVar N) Fq :=
  MvPolynomial.X (v, false)

/-- Predicate stating that `B` evaluates into `{0, 1}` on every `H`-compatible assignment. -/
def IsHBoolValued {Fq σ : Type} [CommRing Fq]
    (H : Set (MvPolynomial σ Fq)) (B : MvPolynomial σ Fq) : Prop :=
  ∀ α : σ → Fq, HCompat H α → MvPolynomial.eval α B = 0 ∨ MvPolynomial.eval α B = 1

/-- Constant `1` is `{0, 1}`-valued on every `HCompat H`. -/
theorem isHBoolValued_one {Fq σ : Type} [CommRing Fq] (H : Set (MvPolynomial σ Fq)) :
    IsHBoolValued H (1 : MvPolynomial σ Fq) :=
  fun _ _ => Or.inr (map_one _)

/-- The product of two `{0, 1}`-valued polynomials is `{0, 1}`-valued. -/
theorem isHBoolValued_mul {Fq σ : Type} [CommRing Fq] {H : Set (MvPolynomial σ Fq)}
    {A B : MvPolynomial σ Fq} (hA : IsHBoolValued H A) (hB : IsHBoolValued H B) :
    IsHBoolValued H (A * B) := by
  intro α hα
  rw [map_mul]
  rcases hA α hα with h0 | h1
  · exact Or.inl (by rw [h0, zero_mul])
  · rcases hB α hα with g0 | g1
    · exact Or.inl (by rw [g0, mul_zero])
    · exact Or.inr (by rw [h1, g1, mul_one])

/-- Every twin coordinate `X tv` is `{0, 1}`-valued on `HCompat (H_twin Fq N)`. -/
theorem isHBoolValued_twinX (Fq : Type) [Field Fq] {N : Nat} (tv : TwinVar N) :
    IsHBoolValued (H_twin Fq N) (MvPolynomial.X tv) := by
  intro α hα
  obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
  rcases tv with ⟨v, (_ | _)⟩ <;> cases a v <;> simp [MvPolynomial.eval_X, twinAssign]

/-- **Signed Twin-Variable Split Macro (`wpcZ_split_twinVar`):**
Splits `⟨f, w⟩` (`w ∈ ℤ` of arbitrary sign!) along twin variable `v : Fin N` into
`⟨f * x̄_v, w⟩ :: ⟨f * x_v, w⟩` in `6` `IsSplitOnly` steps over **every** finite field `Fq`. -/
def wpcZ_split_twinVar {Fq : Type} [Field Fq] [Fintype Fq] {N : Nat}
    (f : MvPolynomial (TwinVar N) Fq) (v : Fin N) (w : Int)
    (rest : List (WPoly Fq (TwinVar N))) :
    WPCZDeriv (H_twin Fq N)
      (⟨f, w⟩ :: rest)
      (⟨f * twinNegPoly Fq v, w⟩ :: ⟨f * twinPosPoly Fq v, w⟩ :: rest) :=
  let H := H_twin Fq N; let xv := twinPosPoly Fq v; let xbv := twinNegPoly Fq v
  let q1 := Fintype.card Fq - 1
  have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hq1_ne : q1 ≠ 0 := by dsimp only [q1]; omega
  have hm1_ne : (-1 : Fq) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have heq_branch : HEquiv H (f * (xv ^ q1 - 1)) (MvPolynomial.C (-1 : Fq) * (f * xbv)) := by
    intro α hα
    obtain ⟨a, rfl⟩ := (hCompat_hTwin_iff α).mp hα
    dsimp only [xv, xbv, twinPosPoly, twinNegPoly]
    cases ha : a v
    · simp [MvPolynomial.eval_X, twinAssign, ha, zero_pow hq1_ne]
    · simp [MvPolynomial.eval_X, twinAssign, ha]
  have hp_swap :
      ([(⟨f * xv, w⟩ : WPoly Fq (TwinVar N)), ⟨f * (xv ^ q1 - 1), w⟩] ++ rest).Perm
      (⟨f * (xv ^ q1 - 1), w⟩ :: ⟨f * xv, w⟩ :: rest) :=
    List.Perm.swap _ _ rest
  .step (.split f xv w rest)
    (.step (.foldUnfold (.perm hp_swap))
      (.step (.hEquiv _ _ w _ heq_branch)
        (wpcZ_unscale_nonzero H hm1_ne (f * xbv) w (⟨f * xv, w⟩ :: rest))))

/-- `wpcZ_split_twinVar` uses `6` steps and satisfies `IsSplitOnly`. -/
theorem wpcZ_split_twinVar_spec {Fq : Type} [Field Fq] [Fintype Fq] {N : Nat}
    (f : MvPolynomial (TwinVar N) Fq) (v : Fin N) (w : Int)
    (rest : List (WPoly Fq (TwinVar N))) :
    (wpcZ_split_twinVar f v w rest).size = 6 ∧
      (wpcZ_split_twinVar f v w rest).IsSplitOnly :=
  ⟨by dsimp only [wpcZ_split_twinVar]; simp only [WPCZDeriv.size,
        (wpcZ_unscale_nonzero_spec _ _ _ _ _).1],
   ⟨trivial, trivial, trivial, (wpcZ_unscale_nonzero_spec _ _ _ _ _).2⟩⟩

/-- **`{0, 1}`-Monomial Negative-Branch Absorption Macro (`wpcZ_absorb_neg_boolMul`):**
Consumes `⟨A, 1⟩ :: ⟨B * A, -1⟩` (where `IsHBoolValued H B`) in `6` `IsSplitOnly` steps,
annihilating the `-1` branch and leaving the single degree-bounded, `≤ 2`-monomial positive
slack item `⟨A * B - A, 1⟩`. -/
def wpcZ_absorb_neg_boolMul {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} (A B : MvPolynomial σ Fq)
    (hB : IsHBoolValued H B) (rest : List (WPoly Fq σ)) :
    WPCZDeriv H (⟨A, 1⟩ :: ⟨B * A, -1⟩ :: rest) (⟨A * B - A, 1⟩ :: rest) :=
  let q1 := Fintype.card Fq - 1
  have hcard : 1 < Fintype.card Fq := Fintype.one_lt_card
  have hq1_ne : q1 ≠ 0 := by dsimp only [q1]; omega
  have heq_comm : HEquiv H (A * B) (B * A) := fun _ _ => by simp [mul_comm]
  have hp_bring :
      ((⟨B * A, 1⟩ : WPoly Fq σ) :: ⟨A * (B ^ q1 - 1), 1⟩ :: ⟨B * A, -1⟩ :: rest).Perm
      (⟨B * A, 1⟩ :: ⟨B * A, -1⟩ :: ⟨A * (B ^ q1 - 1), 1⟩ :: rest) :=
    List.Perm.cons _ (List.Perm.swap _ _ rest)
  have heq_deg : HEquiv H (A * (B ^ q1 - 1)) (A * B - A) := by
    intro α hα; simp only [map_mul, map_sub, map_pow, map_one]
    rcases hB α hα with h0 | h1
    · rw [h0, zero_pow hq1_ne]; ring
    · rw [h1, one_pow]; ring
  .step (.split A B 1 (⟨B * A, -1⟩ :: rest))
    (.step (.hEquiv _ _ 1 _ heq_comm)
      (.step (.foldUnfold (.perm hp_bring))
        ((wpcZ_elim_cancel_pair H (B * A) 1 (⟨A * (B ^ q1 - 1), 1⟩ :: rest)).append
          (.step (.hEquiv _ _ 1 rest heq_deg) (.refl _)))))

/-- `wpcZ_absorb_neg_boolMul` uses `6` steps and satisfies `IsSplitOnly`. -/
theorem wpcZ_absorb_neg_boolMul_spec {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} (A B : MvPolynomial σ Fq)
    (hB : IsHBoolValued H B) (rest : List (WPoly Fq σ)) :
    (wpcZ_absorb_neg_boolMul A B hB rest).size = 6 ∧
      (wpcZ_absorb_neg_boolMul A B hB rest).IsSplitOnly :=
  ⟨by simp [wpcZ_absorb_neg_boolMul, wpcZ_elim_cancel_pair, WPCZDeriv.size],
   ⟨trivial, trivial, trivial,
     WPCZDeriv.isSplitOnly_append ⟨trivial, trivial, trivial⟩ ⟨trivial, trivial⟩⟩⟩

/-- Single-monomial negative-literal prefix `∏_{j ∈ js} x̄_{i, j}` for pigeon `i`. -/
def pigeonNegProd (Fq : Type) [CommSemiring Fq] (n : Nat) (i : Fin (n + 1)) :
    List (Fin n) → MvPolynomial (TwinVar ((n + 1) * n)) Fq
  | [] => 1
  | j :: js => twinNegPoly Fq (phpVar n i j) * pigeonNegProd Fq n i js

/-- `pigeonNegProd Fq n i js` is `{0, 1}`-valued on `HCompat (H_twin Fq ((n + 1) * n))`. -/
theorem isHBoolValued_pigeonNegProd (Fq : Type) [Field Fq] (n : Nat) (i : Fin (n + 1))
    (js : List (Fin n)) :
    IsHBoolValued (H_twin Fq ((n + 1) * n)) (pigeonNegProd Fq n i js) := by
  induction js with
  | nil => exact isHBoolValued_one _
  | cons j rest ih =>
      exact isHBoolValued_mul (isHBoolValued_twinX Fq (phpVar n i j, false)) ih

/-- `pigeonNegProd Fq n i (List.finRange n)` is `H_twin`-equivalent to
`twinClausePoly (phpTotalityClause n i)`. -/
theorem hEquiv_twinClausePoly_phpTotality (Fq : Type) [Field Fq] (n : Nat) (i : Fin (n + 1)) :
    HEquiv (H_twin Fq ((n + 1) * n))
      (twinClausePoly (phpTotalityClause n i))
      (pigeonNegProd Fq n i (List.finRange n)) := by
  have hgen : ∀ js : List (Fin n),
      twinClausePoly (Fq := Fq) (js.map fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n))) =
        pigeonNegProd Fq n i js := by
    intro js; induction js with
    | nil => simp [twinClausePoly, pigeonNegProd]
    | cons j rest ih =>
        simp only [twinClausePoly, List.map_cons, List.prod_cons, pigeonNegProd,
          twinLitPoly, twinNegPoly] at ih ⊢
        rw [ih]; rfl
  intro α _; dsimp only [phpTotalityClause]; rw [hgen]

/-- Result bundle for Stage 1 peeling of a pigeon's negative-literal product `pigeonNegProd`. -/
structure PigeonPeelResult (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat) (i : Fin (n + 1))
    (js : List (Fin n)) where
  -- Accumulated `+1`-weighted slack items emitted during peeling.
  slack : List (WPoly Fq (TwinVar ((n + 1) * n)))
  -- All slack items have non-negative weight.
  slack_nonneg : AllNonnegWeights slack
  -- Pure-`IsSplitOnly` derivation peeling `⟨pigeonNegProd Fq n i js, 1⟩` into `⟨1, 1⟩`,
  -- the negative literal list `js.map (fun j => ⟨x_{i, j}, -1⟩)`, and `slack`.
  deriv : WPCZDeriv (H_twin Fq ((n + 1) * n))
    [⟨pigeonNegProd Fq n i js, 1⟩]
    (⟨1, 1⟩ :: (js.map fun j => ⟨twinPosPoly Fq (phpVar n i j), -1⟩) ++ slack)
  -- `deriv` uses zero `sum` steps.
  isSplitOnly : deriv.IsSplitOnly
  -- Step count bound `≤ 24 * js.length`.
  size_le : deriv.size ≤ 24 * js.length

/-- **Stage 1 Single-Pigeon Peeling (`wpcZ_php_peel_pigeonList`):**
Peels `⟨∏_{j ∈ js} x̄_{i, j}, 1⟩` into `⟨1, 1⟩` plus `[⟨x_{i, j}, -1⟩ | j ∈ js]` and non-negative
slack in `≤ 24 * js.length` `IsSplitOnly` steps over every finite field `Fq`. -/
def wpcZ_php_peel_pigeonList {Fq : Type} [Field Fq] [Fintype Fq] (n : Nat) (i : Fin (n + 1))
    (js : List (Fin n)) : PigeonPeelResult Fq n i js := by
  let H := H_twin Fq ((n + 1) * n)
  have h1_nn : (0 : Int) ≤ 1 := by decide
  induction js with
  | nil =>
      exact
        { slack := []
          slack_nonneg := allNonnegWeights_nil
          deriv := .refl [⟨1, 1⟩]
          isSplitOnly := trivial
          size_le := by simp [WPCZDeriv.size] }
  | cons j rest ih =>
      let B := pigeonNegProd Fq n i rest
      let v := phpVar n i j
      let xv := twinPosPoly Fq v
      let xbv := twinNegPoly Fq v
      have hB_bool : IsHBoolValued H B := isHBoolValued_pigeonNegProd Fq n i rest
      -- Peel one factor: ⟨xbv * B, 1⟩ -> ⟨B, 1⟩ :: ⟨xv, -1⟩ :: [⟨xv * B - xv, 1⟩]
      have heq_xbvB : HEquiv H (xbv * B) (B * xbv) := fun _ _ => by simp [mul_comm]
      let d0 : WPCZDeriv H [⟨xbv * B, 1⟩] [⟨B * xbv, 1⟩] :=
        .step (.hEquiv _ _ 1 [] heq_xbvB) (.refl _)
      let d1 := wpcZ_intro_cancel_pair H B 1 [⟨B * xbv, 1⟩]
      have hp1 : ([⟨B, 1⟩, ⟨B, -1⟩, ⟨B * xbv, 1⟩] : List (WPoly Fq (TwinVar ((n + 1) * n)))).Perm
          (⟨B, -1⟩ :: ⟨B * xbv, 1⟩ :: [⟨B, 1⟩]) :=
        perm_by_count fun _ => by simp only [List.count_cons, List.count_nil]; omega
      let d2 := wpcZ_split_twinVar B v (-1) (⟨B * xbv, 1⟩ :: [⟨B, 1⟩])
      have hp2 :
          ((⟨B * xbv, -1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
            ⟨B * xv, -1⟩ :: ⟨B * xbv, 1⟩ :: [⟨B, 1⟩]).Perm
          (⟨B * xbv, 1⟩ :: ⟨B * xbv, -1⟩ :: ⟨B * xv, -1⟩ :: [⟨B, 1⟩]) :=
        perm_by_count fun _ => by simp only [List.count_cons, List.count_nil]; omega
      let d3 := wpcZ_elim_cancel_pair H (B * xbv) 1 (⟨B * xv, -1⟩ :: [⟨B, 1⟩])
      let d4 := wpcZ_intro_cancel_pair H xv 1 (⟨B * xv, -1⟩ :: [⟨B, 1⟩])
      have hp3 :
          ((⟨xv, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
            ⟨xv, -1⟩ :: ⟨B * xv, -1⟩ :: [⟨B, 1⟩]).Perm
          (⟨xv, 1⟩ :: ⟨B * xv, -1⟩ :: ⟨xv, -1⟩ :: [⟨B, 1⟩]) :=
        List.Perm.cons _ (List.Perm.swap _ _ _)
      let d5 := wpcZ_absorb_neg_boolMul xv B hB_bool (⟨xv, -1⟩ :: [⟨B, 1⟩])
      let slItem : WPoly Fq (TwinVar ((n + 1) * n)) := ⟨xv * B - xv, 1⟩
      have hp4 : (slItem :: ⟨xv, -1⟩ :: [⟨B, 1⟩]).Perm ([⟨B, 1⟩] ++ [⟨xv, -1⟩, slItem]) :=
        perm_by_count fun _ => by simp only [List.count_append, List.count_cons, List.count_nil]; omega
      let d_one : WPCZDeriv H [⟨xbv * B, 1⟩] ([⟨B, 1⟩] ++ [⟨xv, -1⟩, slItem]) :=
        d0.append
          (d1.append
            ((WPCZDeriv.step (.foldUnfold (.perm hp1)) d2).append
              ((WPCZDeriv.step (.foldUnfold (.perm hp2)) d3).append
                (d4.append
                  ((WPCZDeriv.step (.foldUnfold (.perm hp3)) d5).append
                    (.step (.foldUnfold (.perm hp4)) (.refl _)))))))
      let d_rec := ih.deriv.addContext [⟨xv, -1⟩, slItem]
      let newSlack := slItem :: ih.slack
      have hnewSlack_nn : AllNonnegWeights newSlack :=
        (allNonnegWeights_cons _ _).mpr ⟨h1_nn, ih.slack_nonneg⟩
      have hp_end :
          (((⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
            (rest.map fun u => ⟨twinPosPoly Fq (phpVar n i u), -1⟩) ++ ih.slack) ++
            [⟨xv, -1⟩, slItem]).Perm
          (⟨1, 1⟩ :: ((j :: rest).map fun u => ⟨twinPosPoly Fq (phpVar n i u), -1⟩) ++ newSlack) :=
        perm_by_count fun _ => by
          simp only [newSlack, xv, v, List.map_cons, List.cons_append, List.append_assoc,
            List.count_append, List.count_cons, List.count_nil]
          omega
      let d_tot : WPCZDeriv H [⟨pigeonNegProd Fq n i (j :: rest), 1⟩]
          (⟨1, 1⟩ :: ((j :: rest).map fun u => ⟨twinPosPoly Fq (phpVar n i u), -1⟩) ++ newSlack) :=
        (d_one.append d_rec).append (.step (.foldUnfold (.perm hp_end)) (.refl _))
      have hsz_one : d_one.size = 23 := by
        dsimp only [d_one, d0, d1, d2, d3, d4, d5]
        simp only [WPCZDeriv.size_append, wpcZ_intro_cancel_pair_size,
          (wpcZ_split_twinVar_spec B v (-1) _).1,
          (wpcZ_absorb_neg_boolMul_spec xv B hB_bool _).1,
          wpcZ_elim_cancel_pair, WPCZDeriv.size]
      have hsp_one : d_one.IsSplitOnly :=
        WPCZDeriv.isSplitOnly_append ⟨trivial, trivial⟩
          (WPCZDeriv.isSplitOnly_append ⟨trivial, trivial, trivial⟩
            (WPCZDeriv.isSplitOnly_append ⟨trivial, (wpcZ_split_twinVar_spec B v (-1) _).2⟩
              (WPCZDeriv.isSplitOnly_append ⟨trivial, trivial, trivial, trivial⟩
                (WPCZDeriv.isSplitOnly_append ⟨trivial, trivial, trivial⟩
                  (WPCZDeriv.isSplitOnly_append
                    ⟨trivial, (wpcZ_absorb_neg_boolMul_spec xv B hB_bool _).2⟩
                    ⟨trivial, trivial⟩)))))
      refine
        { slack := newSlack
          slack_nonneg := hnewSlack_nn
          deriv := d_tot
          isSplitOnly :=
            WPCZDeriv.isSplitOnly_append
              (WPCZDeriv.isSplitOnly_append hsp_one
                (WPCZDeriv.isSplitOnly_addContext _ ih.isSplitOnly))
              ⟨trivial, trivial⟩
          size_le := ?_ }
      change ((d_one.append d_rec).append
        (.step (.foldUnfold (.perm hp_end)) (.refl _))).size ≤ 24 * (j :: rest).length
      rw [WPCZDeriv.size_append, WPCZDeriv.size_append, WPCZDeriv.size_addContext, hsz_one,
        WPCZDeriv.size, WPCZDeriv.size, List.length_cons]
      have hrec := ih.size_le
      omega

/-- Result bundle for Stage 1 peeling across a list of pigeons `is : List (Fin (n + 1))`. -/
structure AllPigeonsPeelResult (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat)
    (is : List (Fin (n + 1))) where
  -- Accumulated `+1`-weighted slack items across all peeled pigeons.
  slack : List (WPoly Fq (TwinVar ((n + 1) * n)))
  -- All slack items carry non-negative weights.
  slack_nonneg : AllNonnegWeights slack
  -- Pure-`IsSplitOnly` derivation transforming the pigeon totality clauses for `is` into
  -- `is.length` copies of `⟨1, 1⟩`, all negative literals `(i, j)` for `i ∈ is, j < n`, and `slack`.
  deriv : WPCZDeriv (H_twin Fq ((n + 1) * n))
    (twinEncodeCNF Fq (is.map (phpTotalityClause n)))
    (List.replicate is.length ⟨1, 1⟩ ++
      (is.flatMap fun i =>
        (List.finRange n).map fun j => ⟨twinPosPoly Fq (phpVar n i j), -1⟩) ++
      slack)
  -- `deriv` uses zero `sum` steps.
  isSplitOnly : deriv.IsSplitOnly
  -- Step count bound `≤ is.length * (24 * n + 3)`.
  size_le : deriv.size ≤ is.length * (24 * n + 3)

/-- **Stage 1 All-Pigeons Peeling (`wpcZ_php_peel_pigeons`):**
Peels all pigeon totality clauses in `is` in `≤ is.length * (24 * n + 3)` `IsSplitOnly` steps. -/
def wpcZ_php_peel_pigeons {Fq : Type} [Field Fq] [Fintype Fq] (n : Nat)
    (is : List (Fin (n + 1))) : AllPigeonsPeelResult Fq n is := by
  let H := H_twin Fq ((n + 1) * n)
  induction is with
  | nil =>
      exact
        { slack := []
          slack_nonneg := allNonnegWeights_nil
          deriv := .refl []
          isSplitOnly := trivial
          size_le := by simp [WPCZDeriv.size] }
  | cons i rest ih =>
      let res_i := wpcZ_php_peel_pigeonList (Fq := Fq) n i (List.finRange n)
      have heq_tot := hEquiv_twinClausePoly_phpTotality Fq n i
      let d_i : WPCZDeriv H [⟨twinClausePoly (phpTotalityClause n i), 1⟩]
          (⟨1, 1⟩ :: ((List.finRange n).map fun j => ⟨twinPosPoly Fq (phpVar n i j), -1⟩) ++
            res_i.slack) :=
        .step (.hEquiv _ _ 1 [] heq_tot) res_i.deriv
      let tailEnc := twinEncodeCNF Fq (rest.map (phpTotalityClause n))
      let out_i :=
        (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
          ((List.finRange n).map fun j => ⟨twinPosPoly Fq (phpVar n i j), -1⟩) ++ res_i.slack
      let d_head := d_i.addContext tailEnc
      have hp_mid : (out_i ++ tailEnc).Perm (tailEnc ++ out_i) :=
        perm_by_count fun _ => by simp only [List.count_append]; omega
      let d_tail := ih.deriv.addContext out_i
      let newSlack := res_i.slack ++ ih.slack
      have hnewSlack_nn : AllNonnegWeights newSlack :=
        (allNonnegWeights_append _ _).mpr ⟨res_i.slack_nonneg, ih.slack_nonneg⟩
      have hp_end :
          ((List.replicate rest.length (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
              (rest.flatMap fun u =>
                (List.finRange n).map fun j =>
                  (⟨twinPosPoly Fq (phpVar n u j), -1⟩ : WPoly Fq (TwinVar ((n + 1) * n)))) ++
              ih.slack) ++ out_i).Perm
          (List.replicate (i :: rest).length (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
            ((i :: rest).flatMap fun u =>
              (List.finRange n).map fun j =>
                (⟨twinPosPoly Fq (phpVar n u j), -1⟩ : WPoly Fq (TwinVar ((n + 1) * n)))) ++
            newSlack) :=
        perm_by_count fun _ => by
          simp only [out_i, newSlack, List.length_cons, List.replicate_succ, List.flatMap_cons,
            List.cons_append, List.append_assoc, List.count_append, List.count_cons]
          omega
      have hcons_eq : twinEncodeCNF Fq ((i :: rest).map (phpTotalityClause n)) =
          [⟨twinClausePoly (phpTotalityClause n i), 1⟩] ++ tailEnc := by
        simp [twinEncodeCNF, tailEnc]
      let d_tot : WPCZDeriv H
          (twinEncodeCNF Fq ((i :: rest).map (phpTotalityClause n)))
          (List.replicate (i :: rest).length ⟨1, 1⟩ ++
            ((i :: rest).flatMap fun u =>
              (List.finRange n).map fun j => ⟨twinPosPoly Fq (phpVar n u j), -1⟩) ++
            newSlack) :=
        wpczCastLeft hcons_eq
          (d_head.append
            ((WPCZDeriv.step (.foldUnfold (.perm hp_mid)) d_tail).append
              (.step (.foldUnfold (.perm hp_end)) (.refl _))))
      refine
        { slack := newSlack
          slack_nonneg := hnewSlack_nn
          deriv := d_tot
          isSplitOnly :=
            wpczCastLeft_isSplitOnly _
              (WPCZDeriv.isSplitOnly_append
                (WPCZDeriv.isSplitOnly_addContext _ ⟨trivial, res_i.isSplitOnly⟩)
                (WPCZDeriv.isSplitOnly_append
                  ⟨trivial, WPCZDeriv.isSplitOnly_addContext _ ih.isSplitOnly⟩
                  ⟨trivial, trivial⟩))
          size_le := ?_ }
      have hsz_tot : d_tot.size = 1 + res_i.deriv.size + (1 + ih.deriv.size + 1) := by
        dsimp only [d_tot]
        rw [wpczCastLeft_size, WPCZDeriv.size_append, WPCZDeriv.size_append]
        dsimp only [d_head, d_tail, d_i]
        rw [WPCZDeriv.size_addContext, WPCZDeriv.size, WPCZDeriv.size, WPCZDeriv.size_addContext,
          WPCZDeriv.size, WPCZDeriv.size]
      rw [hsz_tot]
      have hi_sz := res_i.size_le
      simp only [List.length_finRange] at hi_sz
      have hrec_sz := ih.size_le
      have hmul : (i :: rest).length * (24 * n + 3) = rest.length * (24 * n + 3) + (24 * n + 3) := by
        simp only [List.length_cons]; ring
      omega

/-- Single-monomial hole-`j` negative prefix `Z_m = ∏_{t < m} x̄_{t, j}` (`m ≤ n + 1`). -/
def holeNegPrefix (Fq : Type) [CommSemiring Fq] (n : Nat) (j : Fin n) :
    (m : Nat) → (hm : m ≤ n + 1) → MvPolynomial (TwinVar ((n + 1) * n)) Fq
  | 0, _ => 1
  | m + 1, hm =>
      holeNegPrefix Fq n j m (Nat.le_of_succ_le hm) *
        twinNegPoly Fq (phpVar n ⟨m, hm⟩ j)

/-- `holeNegPrefix Fq n j m hm` is `{0, 1}`-valued on `HCompat (H_twin Fq ((n + 1) * n))`. -/
theorem isHBoolValued_holeNegPrefix (Fq : Type) [Field Fq] (n : Nat) (j : Fin n)
    (m : Nat) (hm : m ≤ n + 1) :
    IsHBoolValued (H_twin Fq ((n + 1) * n)) (holeNegPrefix Fq n j m hm) := by
  induction m with
  | zero => exact isHBoolValued_one _
  | succ k ih =>
      exact isHBoolValued_mul (ih (Nat.le_of_succ_le hm))
        (isHBoolValued_twinX Fq (phpVar n ⟨k, hm⟩ j, false))

/-- Hole-`j` exclusion axioms for a fixed upper pigeon `m : Fin (n + 1)` across the first `k`
lower pigeons `0 ≤ t < k` (`k ≤ m.val`). -/
def holeExclPrefix (Fq : Type) [CommRing Fq] (n : Nat) (j : Fin n) (m : Fin (n + 1)) :
    (k : Nat) → (hk : k ≤ m.val) → List (WPoly Fq (TwinVar ((n + 1) * n)))
  | 0, _ => []
  | k + 1, hk =>
      holeExclPrefix Fq n j m k (Nat.le_of_succ_le hk) ++
        [⟨twinClausePoly (phpInjectivityClause n ⟨k, lt_of_lt_of_le hk (Nat.le_of_lt m.isLt)⟩ m j), 1⟩]

/-- Result bundle for the inner Stage 2 loop advancing `⟨Z_0 * x_{m, j}, -1⟩` to
`⟨Z_k * x_{m, j}, -1⟩` by consuming `holeExclPrefix Fq n j m k hk`. -/
structure HoleInnerResult (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat) (j : Fin n)
    (m : Fin (n + 1)) (k : Nat) (hk : k ≤ m.val) where
  -- Accumulated `+1`-weighted slack items.
  slack : List (WPoly Fq (TwinVar ((n + 1) * n)))
  -- Non-negativity of all slack weights.
  slack_nonneg : AllNonnegWeights slack
  -- Pure-`IsSplitOnly` derivation advancing `⟨x_{m, j}, -1⟩` + `holeExclPrefix k` to
  -- `⟨Z_k * x_{m, j}, -1⟩` + `slack`.
  deriv : WPCZDeriv (H_twin Fq ((n + 1) * n))
    (⟨twinPosPoly Fq (phpVar n m j), -1⟩ :: holeExclPrefix Fq n j m k hk)
    (⟨holeNegPrefix Fq n j k (le_trans hk (Nat.le_of_lt m.isLt)) *
        twinPosPoly Fq (phpVar n m j), -1⟩ :: slack)
  -- `deriv` uses zero `sum` steps.
  isSplitOnly : deriv.IsSplitOnly
  -- Step count bound `≤ 19 * k + 1`.
  size_le : deriv.size ≤ 19 * k + 1

/-- **Stage 2 Inner Collision Sweep (`wpcZ_php_hole_inner`):**
Advances `⟨x_{m, j}, -1⟩` across `t = 0, ..., k - 1` to `⟨Z_k * x_{m, j}, -1⟩` by absorbing each
negative collision branch `⟨Z_t * (x_{t, j} * x_{m, j}), -1⟩` against the unit-weight hole
exclusion axiom `⟨twinClausePoly (phpInjectivityClause n t m j), 1⟩` in `≤ 19 * k + 1`
`IsSplitOnly` steps. -/
def wpcZ_php_hole_inner {Fq : Type} [Field Fq] [Fintype Fq] (n : Nat) (j : Fin n)
    (m : Fin (n + 1)) (k : Nat) (hk : k ≤ m.val) :
    HoleInnerResult Fq n j m k hk := by
  let H := H_twin Fq ((n + 1) * n)
  let xmj := twinPosPoly Fq (phpVar n m j)
  have h1_nn : (0 : Int) ≤ 1 := by decide
  induction k with
  | zero =>
      have heq0 : HEquiv H xmj (1 * xmj) := fun _ _ => by simp
      exact
        { slack := []
          slack_nonneg := allNonnegWeights_nil
          deriv := .step (.hEquiv _ _ (-1) [] heq0) (.refl _)
          isSplitOnly := ⟨trivial, trivial⟩
          size_le := by show (1 : Nat) ≤ 19 * 0 + 1; omega }
  | succ t ih =>
      let prev := ih (Nat.le_of_succ_le hk)
      let ht_lt : t < n + 1 := lt_of_lt_of_le hk (Nat.le_of_lt m.isLt)
      let tFin : Fin (n + 1) := ⟨t, ht_lt⟩
      let Zt := holeNegPrefix Fq n j t (Nat.le_of_lt ht_lt)
      let xtj := twinPosPoly Fq (phpVar n tFin j)
      let xbtj := twinNegPoly Fq (phpVar n tFin j)
      let axItem : WPoly Fq (TwinVar ((n + 1) * n)) :=
        ⟨twinClausePoly (phpInjectivityClause n tFin m j), 1⟩
      have hZt_bool : IsHBoolValued H Zt :=
        isHBoolValued_holeNegPrefix Fq n j t (Nat.le_of_lt ht_lt)
      have hinput_eq :
          (⟨xmj, -1⟩ :: holeExclPrefix Fq n j m (t + 1) hk) =
          (⟨xmj, -1⟩ :: holeExclPrefix Fq n j m t (Nat.le_of_succ_le hk)) ++ [axItem] := by
        simp [holeExclPrefix, axItem, tFin]
      let d_pref := prev.deriv.addContext [axItem]
      -- Current head is ⟨Zt * xmj, -1⟩ :: prev.slack ++ [axItem]
      -- Split ⟨Zt * xmj, -1⟩ along (tFin, j) -> ⟨(Zt * xmj) * xbtj, -1⟩ :: ⟨(Zt * xmj) * xtj, -1⟩ :: ...
      let tail0 := prev.slack ++ [axItem]
      let d_sp := wpcZ_split_twinVar (Zt * xmj) (phpVar n tFin j) (-1) tail0
      have heq_nextZ : HEquiv H ((Zt * xmj) * xbtj)
          (holeNegPrefix Fq n j (t + 1) (le_trans hk (Nat.le_of_lt m.isLt)) * xmj) := by
        intro α _
        dsimp only [holeNegPrefix, Zt, xbtj, tFin]
        simp only [map_mul]
        ring
      have heq_coll : HEquiv H ((Zt * xmj) * xtj) (Zt * (xtj * xmj)) := by
        intro α _
        simp only [map_mul]
        ring
      have heq_ax : HEquiv H (twinClausePoly (phpInjectivityClause n tFin m j)) (xtj * xmj) := by
        intro α _
        simp [phpInjectivityClause, twinClausePoly, twinLitPoly, twinPosPoly, xtj, xmj]
      let Zt1 := holeNegPrefix Fq n j (t + 1) (le_trans hk (Nat.le_of_lt m.isLt))
      have hp_bring_ax :
          ((⟨Zt1 * xmj, -1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
            ⟨(Zt * xmj) * xtj, -1⟩ :: (prev.slack ++ [axItem])).Perm
          (axItem :: ⟨(Zt * xmj) * xtj, -1⟩ :: ⟨Zt1 * xmj, -1⟩ :: prev.slack) :=
        perm_by_count fun _ => by
          simp only [List.count_cons, List.count_append, List.count_nil]; omega
      let d_abs := wpcZ_absorb_neg_boolMul (xtj * xmj) Zt hZt_bool
        (⟨Zt1 * xmj, -1⟩ :: prev.slack)
      let slNew : WPoly Fq (TwinVar ((n + 1) * n)) := ⟨(xtj * xmj) * Zt - (xtj * xmj), 1⟩
      let newSlack := slNew :: prev.slack
      have hnewSlack_nn : AllNonnegWeights newSlack :=
        (allNonnegWeights_cons _ _).mpr ⟨h1_nn, prev.slack_nonneg⟩
      have hp_end : (slNew :: ⟨Zt1 * xmj, -1⟩ :: prev.slack).Perm
          (⟨Zt1 * xmj, -1⟩ :: newSlack) :=
        List.Perm.swap _ _ _
      let d_step : WPCZDeriv H
          (⟨Zt * xmj, -1⟩ :: tail0)
          (⟨Zt1 * xmj, -1⟩ :: newSlack) :=
        d_sp.append
          (.step (.hEquiv _ _ (-1) _ heq_nextZ)
            (.step (.foldUnfold (.perm hp_bring_ax))
              (.step (.hEquiv _ _ 1 _ heq_ax)
                (.step (.foldUnfold (.perm (List.Perm.swap _ _ _)))
                  (.step (.hEquiv _ _ (-1) _ heq_coll)
                    (.step (.foldUnfold (.perm (List.Perm.swap _ _ _)))
                      (d_abs.append
                        (.step (.foldUnfold (.perm hp_end)) (.refl _)))))))))
      let d_tot : WPCZDeriv H
          (⟨xmj, -1⟩ :: holeExclPrefix Fq n j m (t + 1) hk)
          (⟨Zt1 * xmj, -1⟩ :: newSlack) :=
        wpczCastLeft hinput_eq (d_pref.append d_step)
      have hstep_sz : d_step.size = 19 := by
        dsimp only [d_step, d_sp, d_abs]
        simp only [WPCZDeriv.size_append,
          (wpcZ_split_twinVar_spec (Zt * xmj) (phpVar n tFin j) (-1) tail0).1,
          (wpcZ_absorb_neg_boolMul_spec (xtj * xmj) Zt hZt_bool _).1,
          WPCZDeriv.size]
      have hstep_sp : d_step.IsSplitOnly :=
        WPCZDeriv.isSplitOnly_append
          (wpcZ_split_twinVar_spec (Zt * xmj) (phpVar n tFin j) (-1) tail0).2
          ⟨trivial, trivial, trivial, trivial, trivial, trivial,
            WPCZDeriv.isSplitOnly_append
              (wpcZ_absorb_neg_boolMul_spec (xtj * xmj) Zt hZt_bool _).2
              ⟨trivial, trivial⟩⟩
      refine
        { slack := newSlack
          slack_nonneg := hnewSlack_nn
          deriv := d_tot
          isSplitOnly :=
            wpczCastLeft_isSplitOnly _
              (WPCZDeriv.isSplitOnly_append
                (WPCZDeriv.isSplitOnly_addContext _ prev.isSplitOnly) hstep_sp)
          size_le := ?_ }
      change (wpczCastLeft hinput_eq (d_pref.append d_step)).size ≤ 19 * (t + 1) + 1
      rw [wpczCastLeft_size, WPCZDeriv.size_append]
      dsimp only [d_pref]
      rw [WPCZDeriv.size_addContext, hstep_sz]
      have hprev_sz := prev.size_le
      omega

/-- All hole-`j` negative literal items `[⟨x_{r, j}, -1⟩ | r < M]` (`M ≤ n + 1`). -/
def holeNegLitsPrefix (Fq : Type) [CommRing Fq] (n : Nat) (j : Fin n) :
    (M : Nat) → (hM : M ≤ n + 1) → List (WPoly Fq (TwinVar ((n + 1) * n)))
  | 0, _ => []
  | m + 1, hm =>
      holeNegLitsPrefix Fq n j m (Nat.le_of_succ_le hm) ++
        [⟨twinPosPoly Fq (phpVar n ⟨m, hm⟩ j), -1⟩]

/-- All hole-`j` exclusion axioms for pairs `0 ≤ t < m < M` (`M ≤ n + 1`). -/
def holeAllExclPrefix (Fq : Type) [CommRing Fq] (n : Nat) (j : Fin n) :
    (M : Nat) → (hM : M ≤ n + 1) → List (WPoly Fq (TwinVar ((n + 1) * n)))
  | 0, _ => []
  | m + 1, hm =>
      holeAllExclPrefix Fq n j m (Nat.le_of_succ_le hm) ++
        holeExclPrefix Fq n j ⟨m, hm⟩ m (le_refl m)

/-- Result bundle for Stage 2 outer sweep on hole `j` across pigeons `0, ..., M - 1`. -/
structure HoleOuterResult (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat) (j : Fin n)
    (M : Nat) (hM : M ≤ n + 1) where
  -- Accumulated `+1`-weighted slack items.
  slack : List (WPoly Fq (TwinVar ((n + 1) * n)))
  -- Non-negativity of all slack weights.
  slack_nonneg : AllNonnegWeights slack
  -- Pure-`IsSplitOnly` derivation consuming `⟨1, 1⟩`, `holeNegLitsPrefix M`, and
  -- `holeAllExclPrefix M` to produce `⟨Z_M, 1⟩ :: slack`.
  deriv : WPCZDeriv (H_twin Fq ((n + 1) * n))
    (⟨1, 1⟩ :: holeNegLitsPrefix Fq n j M hM ++ holeAllExclPrefix Fq n j M hM)
    (⟨holeNegPrefix Fq n j M hM, 1⟩ :: slack)
  -- `deriv` uses zero `sum` steps.
  isSplitOnly : deriv.IsSplitOnly
  -- Step count bound `≤ 20 * M ^ 2`.
  size_le : deriv.size ≤ 20 * M ^ 2

/-- **Stage 2 Single-Hole Outer Sweep (`wpcZ_php_sweep_hole_outer`):**
Sweeps hole `j` across pigeons `0, ..., M - 1` (`M ≤ n + 1`), consuming `1` copy of `⟨1, 1⟩`,
the `M` negative literal items `⟨x_{m, j}, -1⟩`, and all `M * (M - 1) / 2` hole-`j` exclusion
clauses in `≤ 20 * M ^ 2` `IsSplitOnly` steps, ending in `⟨Z_M, 1⟩ :: slack` (all weights `≥ 0`). -/
def wpcZ_php_sweep_hole_outer {Fq : Type} [Field Fq] [Fintype Fq] (n : Nat) (j : Fin n)
    (M : Nat) (hM : M ≤ n + 1) : HoleOuterResult Fq n j M hM := by
  let H := H_twin Fq ((n + 1) * n)
  induction M with
  | zero =>
      exact
        { slack := []
          slack_nonneg := allNonnegWeights_nil
          deriv := .refl [⟨1, 1⟩]
          isSplitOnly := trivial
          size_le := by simp [WPCZDeriv.size] }
  | succ m ih =>
      let prev := ih (Nat.le_of_succ_le hM)
      let mFin : Fin (n + 1) := ⟨m, hM⟩
      let Zm := holeNegPrefix Fq n j m (Nat.le_of_succ_le hM)
      let Zm1 := holeNegPrefix Fq n j (m + 1) hM
      let xmj := twinPosPoly Fq (phpVar n mFin j)
      let newBlock := (⟨xmj, -1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
        holeExclPrefix Fq n j mFin m (le_refl m)
      have hp_in :
          ((⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
            holeNegLitsPrefix Fq n j (m + 1) hM ++
            holeAllExclPrefix Fq n j (m + 1) hM).Perm
          ((⟨1, 1⟩ :: holeNegLitsPrefix Fq n j m (Nat.le_of_succ_le hM) ++
              holeAllExclPrefix Fq n j m (Nat.le_of_succ_le hM)) ++ newBlock) :=
        perm_by_count fun _ => by
          simp only [holeNegLitsPrefix, holeAllExclPrefix, newBlock, mFin, xmj,
            List.cons_append, List.append_assoc, List.count_append, List.count_cons,
            List.count_nil]
          omega
      let d_prev := prev.deriv.addContext newBlock
      -- Split ⟨Zm, 1⟩ along (mFin, j) -> ⟨Zm1, 1⟩ :: ⟨Zm * xmj, 1⟩ :: (prev.slack ++ newBlock)
      let d_sp := wpcZ_split_twinVar Zm (phpVar n mFin j) 1 (prev.slack ++ newBlock)
      let inner := wpcZ_php_hole_inner (Fq := Fq) n j mFin m (le_refl m)
      have hp_to_inner :
          ((⟨Zm1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
            ⟨Zm * xmj, 1⟩ :: (prev.slack ++ newBlock)).Perm
          (newBlock ++ (⟨Zm * xmj, 1⟩ :: ⟨Zm1, 1⟩ :: prev.slack)) :=
        perm_by_count fun _ => by
          simp only [List.count_append, List.count_cons]; omega
      let d_in := inner.deriv.addContext (⟨Zm * xmj, 1⟩ :: ⟨Zm1, 1⟩ :: prev.slack)
      have hp_cancel :
          (((⟨Zm * xmj, -1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) :: inner.slack) ++
            (⟨Zm * xmj, 1⟩ :: ⟨Zm1, 1⟩ :: prev.slack)).Perm
          (⟨Zm * xmj, 1⟩ :: ⟨Zm * xmj, -1⟩ :: ⟨Zm1, 1⟩ :: (inner.slack ++ prev.slack)) :=
        perm_by_count fun _ => by
          simp only [List.cons_append, List.count_append, List.count_cons]; omega
      let newSlack := inner.slack ++ prev.slack
      have hnewSlack_nn : AllNonnegWeights newSlack :=
        (allNonnegWeights_append _ _).mpr ⟨inner.slack_nonneg, prev.slack_nonneg⟩
      let d_el := wpcZ_elim_cancel_pair H (Zm * xmj) 1 (⟨Zm1, 1⟩ :: newSlack)
      let d_tot : WPCZDeriv H
          (⟨1, 1⟩ :: holeNegLitsPrefix Fq n j (m + 1) hM ++
            holeAllExclPrefix Fq n j (m + 1) hM)
          (⟨Zm1, 1⟩ :: newSlack) :=
        (WPCZDeriv.step (.foldUnfold (.perm hp_in)) d_prev).append
          (d_sp.append
            ((WPCZDeriv.step (.foldUnfold (.perm hp_to_inner)) d_in).append
              (WPCZDeriv.step (.foldUnfold (.perm hp_cancel)) d_el)))
      refine
        { slack := newSlack
          slack_nonneg := hnewSlack_nn
          deriv := d_tot
          isSplitOnly :=
            WPCZDeriv.isSplitOnly_append
              ⟨trivial, WPCZDeriv.isSplitOnly_addContext _ prev.isSplitOnly⟩
              (WPCZDeriv.isSplitOnly_append
                (wpcZ_split_twinVar_spec Zm (phpVar n mFin j) 1 _).2
                (WPCZDeriv.isSplitOnly_append
                  ⟨trivial, WPCZDeriv.isSplitOnly_addContext _ inner.isSplitOnly⟩
                  ⟨trivial, trivial, trivial, trivial⟩))
          size_le := ?_ }
      have h1 := WPCZDeriv.size_append (WPCZDeriv.step (.foldUnfold (.perm hp_in)) d_prev)
        (d_sp.append ((WPCZDeriv.step (.foldUnfold (.perm hp_to_inner)) d_in).append
          (WPCZDeriv.step (.foldUnfold (.perm hp_cancel)) d_el)))
      have h2 := WPCZDeriv.size_append d_sp
        ((WPCZDeriv.step (.foldUnfold (.perm hp_to_inner)) d_in).append
          (WPCZDeriv.step (.foldUnfold (.perm hp_cancel)) d_el))
      have h3 := WPCZDeriv.size_append (H := H_twin Fq ((n + 1) * n))
        (WPCZDeriv.step (.foldUnfold (.perm hp_to_inner)) d_in)
        (WPCZDeriv.step (.foldUnfold (.perm hp_cancel)) d_el)
      have hsp := (wpcZ_split_twinVar_spec Zm (phpVar n mFin j) 1 (prev.slack ++ newBlock)).1
      have hprev_c : d_prev.size = prev.deriv.size := WPCZDeriv.size_addContext _ _
      have hin_c : d_in.size = inner.deriv.size := WPCZDeriv.size_addContext _ _
      have hel : d_el.size = 2 := rfl
      have hsz_tot : d_tot.size = 1 + prev.deriv.size + (6 + (1 + inner.deriv.size + (1 + 2))) := by
        dsimp only [d_tot]
        rw [h1, h2]
        have hstep1 : (WPCZDeriv.step (.foldUnfold (.perm hp_in)) d_prev).size = 1 + prev.deriv.size := by
          rw [WPCZDeriv.size, hprev_c]
        have htail : ((WPCZDeriv.step (H := H_twin Fq ((n + 1) * n))
            (.foldUnfold (.perm hp_to_inner)) d_in).append
            (WPCZDeriv.step (.foldUnfold (.perm hp_cancel)) d_el)).size =
            1 + inner.deriv.size + (1 + 2) := by
          rw [h3, WPCZDeriv.size, WPCZDeriv.size, hin_c, hel]
        rw [hstep1, hsp]
        exact congrArg (1 + prev.deriv.size + ·) (congrArg (6 + ·) htail)
      rw [hsz_tot]
      have hprev_sz := prev.size_le
      have hin_sz := inner.size_le
      have hsq : 20 * (m + 1) ^ 2 = 20 * m ^ 2 + 40 * m + 20 := by ring
      omega

/-- Result bundle for sweeping a list of holes `js : List (Fin n)` to strictly non-negative slack. -/
structure AllHolesSweepResult (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat)
    (js : List (Fin n)) where
  -- Accumulated `+1`-weighted slack items across all swept holes.
  slack : List (WPoly Fq (TwinVar ((n + 1) * n)))
  -- Non-negativity of all slack weights.
  slack_nonneg : AllNonnegWeights slack
  -- Pure-`IsSplitOnly` derivation consuming `js.length` copies of `⟨1, 1⟩` plus each hole's
  -- negative literals and exclusion clauses into `slack`.
  deriv : WPCZDeriv (H_twin Fq ((n + 1) * n))
    (List.replicate js.length (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
      (js.flatMap fun j =>
        holeNegLitsPrefix Fq n j (n + 1) (le_refl _) ++
          holeAllExclPrefix Fq n j (n + 1) (le_refl _)))
    slack
  -- `deriv` uses zero `sum` steps.
  isSplitOnly : deriv.IsSplitOnly
  -- Step count bound `≤ js.length * (20 * (n + 1) ^ 2 + 2)`.
  size_le : deriv.size ≤ js.length * (20 * (n + 1) ^ 2 + 2)

/-- **Stage 2 Multi-Hole Sweep (`wpcZ_php_sweep_holes`):**
Sweeps all holes in `js` in `≤ js.length * (20 * (n + 1) ^ 2 + 2)` `IsSplitOnly` steps,
eliminating every negative literal weight and producing strictly non-negative `+1` slack. -/
def wpcZ_php_sweep_holes {Fq : Type} [Field Fq] [Fintype Fq] (n : Nat)
    (js : List (Fin n)) : AllHolesSweepResult Fq n js := by
  let H := H_twin Fq ((n + 1) * n)
  have h1_nn : (0 : Int) ≤ 1 := by decide
  induction js with
  | nil =>
      exact
        { slack := []
          slack_nonneg := allNonnegWeights_nil
          deriv := .refl []
          isSplitOnly := trivial
          size_le := by simp [WPCZDeriv.size] }
  | cons j rest ih =>
      let hj := wpcZ_php_sweep_hole_outer (Fq := Fq) n j (n + 1) (le_refl _)
      let block_j :=
        (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
          holeNegLitsPrefix Fq n j (n + 1) (le_refl _) ++
            holeAllExclPrefix Fq n j (n + 1) (le_refl _)
      let tailIn :=
        List.replicate rest.length (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
          (rest.flatMap fun u =>
            holeNegLitsPrefix Fq n u (n + 1) (le_refl _) ++
              holeAllExclPrefix Fq n u (n + 1) (le_refl _))
      have hp_in :
          (List.replicate (j :: rest).length (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
            ((j :: rest).flatMap fun u =>
              holeNegLitsPrefix Fq n u (n + 1) (le_refl _) ++
                holeAllExclPrefix Fq n u (n + 1) (le_refl _))).Perm
          (block_j ++ tailIn) :=
        perm_by_count fun _ => by
          simp only [block_j, tailIn, List.length_cons, List.replicate_succ, List.flatMap_cons,
            List.cons_append, List.append_assoc, List.count_append, List.count_cons]
          omega
      let out_j :=
        (⟨holeNegPrefix Fq n j (n + 1) (le_refl _), 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ::
          hj.slack
      have hout_j_nn : AllNonnegWeights out_j :=
        (allNonnegWeights_cons _ _).mpr ⟨h1_nn, hj.slack_nonneg⟩
      let d_head := hj.deriv.addContext tailIn
      have hp_mid : (out_j ++ tailIn).Perm (tailIn ++ out_j) :=
        perm_by_count fun _ => by simp only [List.count_append]; omega
      let d_tail := ih.deriv.addContext out_j
      let newSlack := ih.slack ++ out_j
      have hnewSlack_nn : AllNonnegWeights newSlack :=
        (allNonnegWeights_append _ _).mpr ⟨ih.slack_nonneg, hout_j_nn⟩
      let d_tot : WPCZDeriv H
          (List.replicate (j :: rest).length ⟨1, 1⟩ ++
            ((j :: rest).flatMap fun u =>
              holeNegLitsPrefix Fq n u (n + 1) (le_refl _) ++
                holeAllExclPrefix Fq n u (n + 1) (le_refl _)))
          newSlack :=
        (WPCZDeriv.step (.foldUnfold (.perm hp_in)) d_head).append
          (WPCZDeriv.step (.foldUnfold (.perm hp_mid)) d_tail)
      refine
        { slack := newSlack
          slack_nonneg := hnewSlack_nn
          deriv := d_tot
          isSplitOnly :=
            WPCZDeriv.isSplitOnly_append
              ⟨trivial, WPCZDeriv.isSplitOnly_addContext _ hj.isSplitOnly⟩
              ⟨trivial, WPCZDeriv.isSplitOnly_addContext _ ih.isSplitOnly⟩
          size_le := ?_ }
      have hsz_tot : d_tot.size = 1 + hj.deriv.size + (1 + ih.deriv.size) := by
        dsimp only [d_tot]
        rw [WPCZDeriv.size_append, WPCZDeriv.size, WPCZDeriv.size]
        dsimp only [d_head, d_tail]
        rw [WPCZDeriv.size_addContext, WPCZDeriv.size_addContext]
      rw [hsz_tot]
      have hj_sz := hj.size_le
      have hrec_sz := ih.size_le
      have hmul : (j :: rest).length * (20 * (n + 1) ^ 2 + 2) =
          rest.length * (20 * (n + 1) ^ 2 + 2) + (20 * (n + 1) ^ 2 + 2) := by
        simp only [List.length_cons]; ring
      omega

private theorem list_finRange_succ_snoc (k : Nat) :
    List.finRange (k + 1) = (List.finRange k).map Fin.castSucc ++ [Fin.last k] := by
  apply List.ext_getElem
  · simp
  · intro idx h1 _
    simp only [List.length_finRange] at h1
    by_cases hlt : idx < k
    · have hl : idx < ((List.finRange k).map Fin.castSucc).length := by simp [hlt]
      rw [List.getElem_append_left hl]; simp
    · have heq : idx = k := by omega
      have hge : ((List.finRange k).map Fin.castSucc).length ≤ idx := by simp [heq]
      rw [List.getElem_append_right hge, List.getElem_singleton]
      exact Fin.ext (by simp [heq])

private theorem holeNegLitsPrefix_eq_map (Fq : Type) [CommRing Fq] (n : Nat) (j : Fin n) :
    ∀ (M : Nat) (hM : M ≤ n + 1),
      holeNegLitsPrefix Fq n j M hM =
        (List.finRange M).map fun r =>
          (⟨twinPosPoly Fq (phpVar n ⟨r.val, lt_of_lt_of_le r.isLt hM⟩ j), -1⟩ :
            WPoly Fq (TwinVar ((n + 1) * n))) := by
  intro M hM
  induction M with
  | zero => simp [holeNegLitsPrefix]
  | succ m ih =>
      rw [holeNegLitsPrefix, ih (Nat.le_of_succ_le hM), list_finRange_succ_snoc, List.map_append]
      simp [List.map_map, Function.comp_def]

private theorem holeExclPrefix_eq_map (Fq : Type) [CommRing Fq] (n : Nat) (j : Fin n)
    (m : Fin (n + 1)) :
    ∀ (k : Nat) (hk : k ≤ m.val),
      holeExclPrefix Fq n j m k hk =
        (List.finRange k).map fun t =>
          (⟨twinClausePoly
              (phpInjectivityClause n ⟨t.val, lt_of_lt_of_le t.isLt (le_trans hk (Nat.le_of_lt m.isLt))⟩ m j),
            1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) := by
  intro k hk
  induction k with
  | zero => simp [holeExclPrefix]
  | succ r ih =>
      rw [holeExclPrefix, ih (Nat.le_of_succ_le hk), list_finRange_succ_snoc, List.map_append]
      simp [List.map_map, Function.comp_def]

private theorem holeAllExclPrefix_perm_injectivityBlock
    (Fq : Type) [Field Fq] (n : Nat) :
    ((List.finRange n).flatMap fun j => holeAllExclPrefix Fq n j (n + 1) (le_refl _)).Perm
      (twinEncodeCNF Fq
        ((List.finRange (n + 1)).flatMap fun i₁ =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j)) := by
  -- Step 1: rewrite `holeAllExclPrefix` as `(finRange (n+1)).flatMap (fun m => (finRange m.val).map ...)`
  have hall_eq : ∀ j : Fin n, ∀ (M : Nat) (hM : M ≤ n + 1),
      holeAllExclPrefix Fq n j M hM =
        (List.finRange M).flatMap fun m =>
          (List.finRange m.val).map fun t =>
            (⟨twinClausePoly
                (phpInjectivityClause n ⟨t.val, lt_trans t.isLt (lt_of_lt_of_le m.isLt hM)⟩
                  ⟨m.val, lt_of_lt_of_le m.isLt hM⟩ j),
              1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) := by
    intro j M hM
    induction M with
    | zero => simp [holeAllExclPrefix]
    | succ m ih =>
        rw [holeAllExclPrefix, ih (Nat.le_of_succ_le hM),
          holeExclPrefix_eq_map Fq n j ⟨m, hM⟩ m (le_refl m),
          list_finRange_succ_snoc, List.flatMap_append]
        simp [List.flatMap_map, List.map_map, Function.comp_def]
  -- Bijection between `(j, m, t < m)` and `(i₁, i₂ > i₁, j)`: both are Nodup lists of triples `(i₁, i₂, j)`
  -- mapped through `fun (i₁, i₂, j) => ⟨twinClausePoly (phpInjectivityClause n i₁ i₂ j), 1⟩`!
  let triplesL : List (Fin (n + 1) × Fin (n + 1) × Fin n) :=
    (List.finRange n).flatMap fun j =>
      (List.finRange (n + 1)).flatMap fun m =>
        (List.finRange m.val).map fun t =>
          (⟨t.val, lt_trans t.isLt m.isLt⟩, m, j)
  let triplesR : List (Fin (n + 1) × Fin (n + 1) × Fin n) :=
    (List.finRange (n + 1)).flatMap fun i₁ =>
      ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => (i₁, i₂, j)
  let mkItem : Fin (n + 1) × Fin (n + 1) × Fin n → WPoly Fq (TwinVar ((n + 1) * n)) :=
    fun p => ⟨twinClausePoly (phpInjectivityClause n p.1 p.2.1 p.2.2), 1⟩
  have hL_map : ((List.finRange n).flatMap fun j =>
      holeAllExclPrefix Fq n j (n + 1) (le_refl _)) = triplesL.map mkItem := by
    dsimp only [triplesL, mkItem]
    rw [List.map_flatMap]
    congr 1; funext j
    rw [hall_eq j (n + 1) (le_refl _), List.map_flatMap]
    congr 1; funext m
    rw [List.map_map]; rfl
  have hR_map : twinEncodeCNF Fq
      ((List.finRange (n + 1)).flatMap fun i₁ =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
          (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j) =
      triplesR.map mkItem := by
    dsimp only [triplesR, mkItem, twinEncodeCNF]
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  have hndL : triplesL.Nodup := by
    dsimp only [triplesL]
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun m _ => (List.nodup_finRange m.val).map fun t₁ t₂ h => ?_, ?_⟩
      · injection h with ht _
        exact Fin.ext (congrArg (Fin.val (n := n + 1)) ht)
      · refine (List.nodup_finRange (n + 1)).pairwise_of_forall_ne fun m₁ _ m₂ _ hne x hx₁ hx₂ => ?_
        obtain ⟨t₁, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨t₂, _, heq⟩ := List.mem_map.mp hx₂
        injection heq with _ h2
        injection h2 with hm _
        exact hne hm.symm
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun j₁ _ j₂ _ hne x hx₁ hx₂ => ?_
      obtain ⟨m₁, _, ht₁⟩ := List.mem_flatMap.mp hx₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp ht₁
      obtain ⟨m₂, _, ht₂⟩ := List.mem_flatMap.mp hx₂
      obtain ⟨_, _, heq⟩ := List.mem_map.mp ht₂
      injection heq with _ h2
      injection h2 with _ hj
      exact hne hj.symm
  have hndR : triplesR.Nodup := by
    dsimp only [triplesR]
    rw [List.nodup_flatMap]
    refine ⟨fun i₁ _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun i₂ _ => (List.nodup_finRange n).map fun j₁ j₂ h => ?_, ?_⟩
      · injection h with _ h2
        injection h2 with _ hj
      · refine ((List.nodup_finRange (n + 1)).filter _).pairwise_of_forall_ne
          fun a _ b _ hne x hx₁ hx₂ => ?_
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
        obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂
        injection heq with _ h2
        injection h2 with hi₂ _
        exact hne hi₂.symm
    · refine (List.nodup_finRange (n + 1)).pairwise_of_forall_ne fun a _ b _ hne x hx₁ hx₂ => ?_
      obtain ⟨_, _, hm₁⟩ := List.mem_flatMap.mp hx₁
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm₁
      obtain ⟨_, _, hm₂⟩ := List.mem_flatMap.mp hx₂
      obtain ⟨_, _, heq⟩ := List.mem_map.mp hm₂
      injection heq with hi₁ _
      exact hne hi₁.symm
  have hmem : ∀ p : Fin (n + 1) × Fin (n + 1) × Fin n, p ∈ triplesL ↔ p ∈ triplesR := by
    rintro ⟨i₁, i₂, j⟩
    dsimp only [triplesL, triplesR]
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨j', ⟨m', ⟨t', rfl, rfl, rfl⟩⟩⟩
      exact ⟨_, ⟨_, t'.isLt, ⟨_, rfl, rfl, rfl⟩⟩⟩
    · rintro ⟨a, ⟨b, hab, ⟨c, rfl, rfl, rfl⟩⟩⟩
      exact ⟨c, ⟨b, ⟨⟨a.val, hab⟩, Fin.ext rfl, rfl, rfl⟩⟩⟩
  have hp_triples : triplesL.Perm triplesR :=
    (List.perm_ext_iff_of_nodup hndL hndR).mpr hmem
  rw [hL_map, hR_map]
  exact hp_triples.map mkItem

private theorem allNegLits_perm_by_hole
    (Fq : Type) [CommRing Fq] (n : Nat) :
    (((List.finRange (n + 1)).flatMap fun i =>
        (List.finRange n).map fun j =>
          (⟨twinPosPoly Fq (phpVar n i j), -1⟩ : WPoly Fq (TwinVar ((n + 1) * n))))).Perm
    ((List.finRange n).flatMap fun j =>
        holeNegLitsPrefix Fq n j (n + 1) (le_refl _)) := by
  let pairsL : List (Fin (n + 1) × Fin n) :=
    (List.finRange (n + 1)).flatMap fun i => (List.finRange n).map fun j => (i, j)
  let pairsR : List (Fin (n + 1) × Fin n) :=
    (List.finRange n).flatMap fun j => (List.finRange (n + 1)).map fun i => (i, j)
  let mkLit : Fin (n + 1) × Fin n → WPoly Fq (TwinVar ((n + 1) * n)) :=
    fun p => ⟨twinPosPoly Fq (phpVar n p.1 p.2), -1⟩
  have hL : ((List.finRange (n + 1)).flatMap fun i =>
      (List.finRange n).map fun j =>
        (⟨twinPosPoly Fq (phpVar n i j), -1⟩ : WPoly Fq (TwinVar ((n + 1) * n)))) =
      pairsL.map mkLit := by
    simp [pairsL, mkLit, List.map_flatMap, List.map_map, Function.comp_def]
  have hR : ((List.finRange n).flatMap fun j =>
      holeNegLitsPrefix Fq n j (n + 1) (le_refl _)) = pairsR.map mkLit := by
    dsimp only [pairsR, mkLit]
    rw [List.map_flatMap]
    congr 1; funext j
    rw [holeNegLitsPrefix_eq_map Fq n j (n + 1) (le_refl _), List.map_map]
    rfl
  have hndL : pairsL.Nodup := by
    dsimp only [pairsL]
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => (List.nodup_finRange n).map fun j₁ j₂ h => (Prod.mk.inj h).2, ?_⟩
    refine (List.nodup_finRange (n + 1)).pairwise_of_forall_ne fun i₁ _ i₂ _ hne x hx₁ hx₂ => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂
    exact hne (Prod.mk.inj heq).1.symm
  have hndR : pairsR.Nodup := by
    dsimp only [pairsR]
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => (List.nodup_finRange (n + 1)).map fun i₁ i₂ h => (Prod.mk.inj h).1, ?_⟩
    refine (List.nodup_finRange n).pairwise_of_forall_ne fun j₁ _ j₂ _ hne x hx₁ hx₂ => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx₁
    obtain ⟨_, _, heq⟩ := List.mem_map.mp hx₂
    exact hne (Prod.mk.inj heq).2.symm
  have hp : pairsL.Perm pairsR :=
    (List.perm_ext_iff_of_nodup hndL hndR).mpr fun ⟨i, j⟩ => by
      simp [pairsL, pairsR, List.mem_flatMap, List.mem_map, List.mem_finRange]
  rw [hL, hR]
  exact hp.map mkLit

/-- **Cold-P2 `[P2-BBL23-PHP]` Direct Pure-`IsSplitOnly` `O(n^3)` Twin-Variable `PHP_{n+1 -> n}`
`[1, 1]` Refutation in `wPC_{F_q, Z}` (`wpcZ_phpCNF_pure_splitOnly_refutation`):**
Over **every** finite field `Fq`, constructs a pure-`IsSplitOnly` (`0` `sum` steps, `0` `CircRes`
detour) `WPCZProofOf` deriving `⟨1, 1⟩` from `twinEncodeCNF Fq (phpCNF n)` (definitionally equal to
`twinEncodeCNF Fq (phpCNFM (n + 1) n)`) in `≤ 25 * (n + 1) ^ 3 + 10` steps. -/
def wpcZ_phpCNF_pure_splitOnly_refutation (Fq : Type) [Field Fq] [Fintype Fq] (n : Nat) :
    { π : WPCZProofOf (H_twin Fq ((n + 1) * n)) (twinEncodeCNF Fq (phpCNF n)) ⟨1, 1⟩ //
      π.deriv.IsSplitOnly ∧ π.size ≤ 25 * (n + 1) ^ 3 + 10 } := by
  let H := H_twin Fq ((n + 1) * n)
  let totCNF := (List.finRange (n + 1)).map (phpTotalityClause n)
  let injCNF :=
    (List.finRange (n + 1)).flatMap fun i₁ =>
      ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j
  have hphp_split : twinEncodeCNF Fq (phpCNF n) =
      twinEncodeCNF Fq totCNF ++ twinEncodeCNF Fq injCNF := by
    simp [phpCNF, totCNF, injCNF, twinEncodeCNF, List.map_append]
  let stg1 := wpcZ_php_peel_pigeons (Fq := Fq) n (List.finRange (n + 1))
  let stg2 := wpcZ_php_sweep_holes (Fq := Fq) n (List.finRange n)
  let d1 := stg1.deriv.addContext (twinEncodeCNF Fq injCNF)
  -- Permute Stage 1 output + injCNF into: Stage 2 input ++ (⟨1, 1⟩ :: stg1.slack)
  have hp_lits := allNegLits_perm_by_hole Fq n
  have hp_excl := (holeAllExclPrefix_perm_injectivityBlock Fq n).symm
  let stg2In :=
    List.replicate (List.finRange n).length (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
      ((List.finRange n).flatMap fun j =>
        holeNegLitsPrefix Fq n j (n + 1) (le_refl _) ++
          holeAllExclPrefix Fq n j (n + 1) (le_refl _))
  have hflat_split : ∀ [DecidableEq (WPoly Fq (TwinVar ((n + 1) * n)))]
      (x : WPoly Fq (TwinVar ((n + 1) * n))),
      (((List.finRange n).flatMap fun j =>
          holeNegLitsPrefix Fq n j (n + 1) (le_refl _) ++
            holeAllExclPrefix Fq n j (n + 1) (le_refl _))).count x =
      (((List.finRange n).flatMap fun j =>
          holeNegLitsPrefix Fq n j (n + 1) (le_refl _))).count x +
      (((List.finRange n).flatMap fun j =>
          holeAllExclPrefix Fq n j (n + 1) (le_refl _))).count x := by
    intro _ x
    induction (List.finRange n) with
    | nil => simp
    | cons j js ih =>
        simp only [List.flatMap_cons, List.count_append] at ih ⊢
        omega
  have hp_bridge :
      ((List.replicate (List.finRange (n + 1)).length
          (⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) ++
          ((List.finRange (n + 1)).flatMap fun i =>
            (List.finRange n).map fun j =>
              (⟨twinPosPoly Fq (phpVar n i j), -1⟩ : WPoly Fq (TwinVar ((n + 1) * n)))) ++
          stg1.slack) ++ twinEncodeCNF Fq injCNF).Perm
      (stg2In ++ ((⟨1, 1⟩ : WPoly Fq (TwinVar ((n + 1) * n))) :: stg1.slack)) :=
    perm_by_count fun x => by
      have hc1 := hp_lits.count_eq x
      have hc2 := hp_excl.count_eq x
      have hc3 := hflat_split x
      dsimp only [injCNF]
      simp only [stg2In, List.length_finRange, List.replicate_succ, List.cons_append,
        List.append_assoc, List.count_append, List.count_cons] at hc1 hc2 hc3 ⊢
      omega
  let d2 := stg2.deriv.addContext (⟨1, 1⟩ :: stg1.slack)
  let finalRest := stg2.slack ++ stg1.slack
  have hfinal_nn : AllNonnegWeights finalRest :=
    (allNonnegWeights_append _ _).mpr ⟨stg2.slack_nonneg, stg1.slack_nonneg⟩
  have hp_end : (stg2.slack ++ (⟨1, 1⟩ :: stg1.slack)).Perm (⟨1, 1⟩ :: finalRest) :=
    perm_by_count fun _ => by
      simp only [finalRest, List.count_append, List.count_cons]; omega
  let d_tot : WPCZDeriv H (twinEncodeCNF Fq (phpCNF n)) (⟨1, 1⟩ :: finalRest) :=
    wpczCastLeft hphp_split
      (d1.append
        ((WPCZDeriv.step (.foldUnfold (.perm hp_bridge)) d2).append
          (.step (.foldUnfold (.perm hp_end)) (.refl _))))
  refine ⟨⟨finalRest, d_tot, hfinal_nn⟩, ?_, ?_⟩
  · exact wpczCastLeft_isSplitOnly hphp_split
      (WPCZDeriv.isSplitOnly_append
        (WPCZDeriv.isSplitOnly_addContext _ stg1.isSplitOnly)
        (WPCZDeriv.isSplitOnly_append
          ⟨trivial, WPCZDeriv.isSplitOnly_addContext _ stg2.isSplitOnly⟩
          ⟨trivial, trivial⟩))
  · dsimp only [WPCZProofOf.size, d_tot, d1, d2]
    simp only [wpczCastLeft_size, WPCZDeriv.size_append, WPCZDeriv.size_addContext,
      WPCZDeriv.size]
    have hs1 := stg1.size_le
    have hs2 := stg2.size_le
    simp only [List.length_finRange] at hs1 hs2
    have hpoly :
        (n + 1) * (24 * n + 3) + n * (20 * (n + 1) ^ 2 + 2) + 2 ≤
          25 * (n + 1) ^ 3 + 10 := by
      nlinarith
    omega

/-- Specialization of `wpcZ_phpCNF_pure_splitOnly_refutation` to `Fq = ZMod 2` on both `phpCNF n`
and `phpCNFM (n + 1) n`. -/
def wpcZ_f2_phpCNF_pure_splitOnly_refutation (n : Nat) :
    { π : WPCZProofOf (H_twin (ZMod 2) ((n + 1) * n))
        (twinEncodeCNF (ZMod 2) (phpCNFM (n + 1) n)) ⟨1, 1⟩ //
      π.deriv.IsSplitOnly ∧ π.size ≤ 25 * (n + 1) ^ 3 + 10 } :=
  wpcZ_phpCNF_pure_splitOnly_refutation (ZMod 2) n

/-- Canonical almost-satisfying assignment for `phpCNF n`: assigns pigeon `i < n` to hole `i`
(`p_{i, j} = (i == j)`) and assigns pigeon `n` to no hole (`p_{n, j} = false` for all `j < n`). -/
def phpAlmostSatAssign (n : Nat) : Assignment ((n + 1) * n) :=
  fun v => decide ((decodePhpVar n v).1.val = (decodePhpVar n v).2.val)

/-- Exact evaluation of `phpAlmostSatAssign n` at `phpVar n i j`. -/
@[simp] theorem phpAlmostSatAssign_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    phpAlmostSatAssign n (phpVar n i j) = decide (i.val = j.val) := by
  dsimp only [phpAlmostSatAssign]
  have hdec := phpVar_inj (phpVar_decodePhpVar n (phpVar n i j))
  rw [hdec.1, hdec.2]

/-- `phpAlmostSatAssign n` falsifies **exactly `1` clause** of `phpCNF n` for every `n : Nat`
(namely pigeon `n`'s totality clause `phpTotalityClause n ⟨n, _⟩`). -/
theorem violCount_phpCNF_almostSat (n : Nat) :
    violCount (phpCNF n) (phpAlmostSatAssign n) = 1 := by
  have hinj_sat : ∀ (i₁ i₂ : Fin (n + 1)) (j : Fin n),
      i₁.val < i₂.val →
      Clause.eval (phpInjectivityClause n i₁ i₂ j) (phpAlmostSatAssign n) = true := by
    intro i₁ i₂ j hlt
    simp only [phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Lit.eval, phpAlmostSatAssign_phpVar]
    by_cases h1 : i₁.val = j.val
    · have h2 : i₂.val ≠ j.val := by omega
      simp [h1, h2]
    · simp [h1]
  have htot_lt : ∀ (i : Fin (n + 1)), i.val < n →
      Clause.eval (phpTotalityClause n i) (phpAlmostSatAssign n) = true := by
    intro i hi
    refine (Clause.eval_eq_true_iff _ _).mpr ?_
    refine ⟨⟨phpVar n i ⟨i.val, hi⟩, true⟩, ?_, ?_⟩
    · dsimp only [phpTotalityClause]
      exact List.mem_map.mpr ⟨⟨i.val, hi⟩, List.mem_finRange _, rfl⟩
    · simp [Lit.eval, phpAlmostSatAssign_phpVar]
  have htot_last : Clause.eval (phpTotalityClause n (Fin.last n)) (phpAlmostSatAssign n) = false := by
    rw [Bool.eq_false_iff]
    intro htrue
    obtain ⟨l, hl_mem, hl_ev⟩ := (Clause.eval_eq_true_iff _ _).mp htrue
    dsimp only [phpTotalityClause] at hl_mem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl_mem
    simp only [Lit.eval, phpAlmostSatAssign_phpVar, Fin.val_last, beq_iff_eq,
      decide_eq_true_eq] at hl_ev
    exact absurd hl_ev (Nat.ne_of_gt j.isLt)
  have hviol_zero : ∀ cs : CNF ((n + 1) * n),
      (∀ c ∈ cs, Clause.eval c (phpAlmostSatAssign n) = true) →
      violCount cs (phpAlmostSatAssign n) = 0 := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
        have hc := hcs c List.mem_cons_self
        simp only [violCount_cons, violClause, hc, ↓reduceIte, zero_add]
        exact ih fun d hd => hcs d (List.mem_cons_of_mem c hd)
  dsimp only [phpCNF]
  rw [violCount_append]
  have hinj_zero : violCount
      ((List.finRange (n + 1)).flatMap fun i₁ =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
          (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j)
      (phpAlmostSatAssign n) = 0 := by
    refine hviol_zero _ fun c hc => ?_
    obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hc
    obtain ⟨i₂, hi₂_f, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    exact hinj_sat i₁ i₂ j (of_decide_eq_true (List.mem_filter.mp hi₂_f).2)
  rw [hinj_zero, Nat.add_zero, list_finRange_succ_snoc, List.map_append, violCount_append]
  have htot_prefix_zero : violCount
      (((List.finRange n).map Fin.castSucc).map (phpTotalityClause n))
      (phpAlmostSatAssign n) = 0 := by
    refine hviol_zero _ fun c hc => ?_
    obtain ⟨i, hi_mem, rfl⟩ := List.mem_map.mp hc
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi_mem
    exact htot_lt j.castSucc j.isLt
  rw [htot_prefix_zero, Nat.zero_add]
  simp [violCount_cons, violCount_nil, violClause, htot_last]

/-- **Exact Minimal-Unsatisfiability MaxSAT Cost of `phpCNF n` (`costH_phpCNF_eq_one`):**
For every finite field `Fq` and every `n : Nat`,
`costH (H_twin Fq ((n + 1) * n)) (twinEncodeCNF Fq (phpCNF n)) = 1`. -/
theorem costH_phpCNF_eq_one (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] (n : Nat) :
    costH (H_twin Fq ((n + 1) * n)) (twinEncodeCNF Fq (phpCNF n)) = (1 : WithTop Nat) := by
  apply le_antisymm
  · have hcompat : HCompat (H_twin Fq ((n + 1) * n))
        (twinAssign (Fq := Fq) (phpAlmostSatAssign n)) :=
      hCompat_twinAssign (Fq := Fq) (phpAlmostSatAssign n)
    have hle := costH_le_costAssignNat (twinEncodeCNF Fq (phpCNF n)) hcompat
    rw [costAssignNat_twinEncodeCNF, violCount_phpCNF_almostSat] at hle
    exact hle
  · obtain ⟨π, _, _⟩ := wpcZ_phpCNF_pure_splitOnly_refutation Fq n
    have hnn : AllNonnegWeights (twinEncodeCNF Fq (phpCNF n)) := by
      intro wp hwp
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hwp
      change (0 : Int) ≤ 1; decide
    simpa using wpcZ_sound_costH hnn π

/-! ## Section 2: `PC`/`PCR` Simulation of Syntactic `wPC_{F_2, N}` & `Figure 1` Diamond -/

/-- Size-preserving embedding of any `WPCNProofOf` (`ℕ`-weights) into `WPCZProofOf` (`ℤ`-weights). -/
def wpcNProof_to_wpcZProof {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {target : WPoly Fq σ}
    (π : WPCNProofOf H F target) : WPCZProofOf H F target where
  rest := π.rest
  deriv := π.deriv.toWPCZDeriv
  rest_nonneg := ((allNonnegWeights_cons target π.rest).mp π.deriv.rhs_nonneg).2

/-- `wpcNProof_to_wpcZProof` preserves step count identically. -/
@[simp] theorem wpcNProof_to_wpcZProof_size {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)} {F : List (WPoly Fq σ)} {target : WPoly Fq σ}
    (π : WPCNProofOf H F target) :
    (wpcNProof_to_wpcZProof π).size = π.size :=
  π.deriv.size_toWPCZDeriv

/-- Positive-weight active polynomial set `{ p | ∃ u > 0, ⟨p, u⟩ ∈ L }` of a weighted multiset. -/
def activePolySet {Fq σ : Type} [CommRing Fq] (L : List (WPoly Fq σ)) : Set (MvPolynomial σ Fq) :=
  { p | ∃ u : Int, 0 < u ∧ (⟨p, u⟩ : WPoly Fq σ) ∈ L }

/-- **Positive-Weight Ideal Preservation of `wPC_{F_q, N}` (`wpcN_preserves_ideal_span`):**
Because `wPC_{F_q, N}` forbids negative weights (`AllNonnegWeights`), `(fold)` and `(unfold)` can
never cancel or fabricate positive-weight polynomials outside the ideal; hence whenever every
`hEquiv f g` step satisfies `f - g ∈ Ideal.span H`, every positive-weight polynomial derived by
`WPCNDeriv H L₀ L₁` lies in `Ideal.span (H ∪ activePolySet L₀)`. -/
theorem wpcN_preserves_ideal_span {Fq σ : Type} [Field Fq] [Fintype Fq]
    {H : Set (MvPolynomial σ Fq)}
    (hEquiv_ideal : ∀ {f g : MvPolynomial σ Fq}, HEquiv H f g → f - g ∈ Ideal.span H)
    {L₀ L₁ : List (WPoly Fq σ)} (d : WPCNDeriv H L₀ L₁) :
    activePolySet L₁ ⊆ (Ideal.span (H ∪ activePolySet L₀) : Set (MvPolynomial σ Fq)) := by
  have hstep : ∀ {A B : List (WPoly Fq σ)} (st : WPCNStep H A B),
      activePolySet B ⊆ (Ideal.span (H ∪ activePolySet A) : Set (MvPolynomial σ Fq)) := by
    intro A B st p ⟨u, hu_pos, hmem⟩
    change p ∈ Ideal.span (H ∪ activePolySet A)
    rcases st with ⟨st_inner, hA_nn, hB_nn⟩
    cases st_inner with
    | foldUnfold fu =>
        have hfu : ∀ {X Y : List (WPoly Fq σ)} (fu : FoldUnfoldStep X Y),
            AllNonnegWeights X → AllNonnegWeights Y →
            ∀ {q : MvPolynomial σ Fq} {v : Int}, 0 < v → (⟨q, v⟩ : WPoly Fq σ) ∈ Y →
            q ∈ Ideal.span (H ∪ activePolySet X) := by
          intro X Y fu
          induction fu with
          | fold f u1 w1 rest =>
              intro hX_nn _ q v hv hq
              rcases List.mem_cons.mp hq with hhd | htl
              · injection hhd with hqf hv_eq
                subst hqf; subst hv_eq
                have hu1_nn : 0 ≤ u1 := hX_nn ⟨q, u1⟩ List.mem_cons_self
                have hw1_nn : 0 ≤ w1 := hX_nn ⟨q, w1⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
                by_cases hu1 : 0 < u1
                · exact Ideal.subset_span (Or.inr ⟨u1, hu1, List.mem_cons_self⟩)
                · have hw1 : 0 < w1 := by omega
                  exact Ideal.subset_span (Or.inr ⟨w1, hw1, List.mem_cons_of_mem _ List.mem_cons_self⟩)
              · exact Ideal.subset_span
                  (Or.inr ⟨v, hv, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)⟩)
          | unfold f u1 w1 rest =>
              intro _ hY_nn q v hv hq
              have hu1_nn : 0 ≤ u1 := hY_nn ⟨f, u1⟩ List.mem_cons_self
              have hw1_nn : 0 ≤ w1 := hY_nn ⟨f, w1⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
              rcases List.mem_cons.mp hq with h1 | h2
              · injection h1 with hqf hvu; subst hqf; subst hvu
                exact Ideal.subset_span (Or.inr ⟨v + w1, by omega, List.mem_cons_self⟩)
              · rcases List.mem_cons.mp h2 with h3 | htl
                · injection h3 with hqf hvw; subst hqf; subst hvw
                  exact Ideal.subset_span (Or.inr ⟨u1 + v, by omega, List.mem_cons_self⟩)
                · exact Ideal.subset_span (Or.inr ⟨v, hv, List.mem_cons_of_mem _ htl⟩)
          | zeroWeightFold f rest =>
              intro _ _ q v hv hq
              exact Ideal.subset_span (Or.inr ⟨v, hv, List.mem_cons_of_mem _ hq⟩)
          | zeroWeightUnfold f rest =>
              intro _ _ q v hv hq
              rcases List.mem_cons.mp hq with hhd | htl
              · injection hhd with _ hw0; omega
              · exact Ideal.subset_span (Or.inr ⟨v, hv, htl⟩)
          | zeroPolyFold w1 rest =>
              intro _ _ q v hv hq
              exact Ideal.subset_span (Or.inr ⟨v, hv, List.mem_cons_of_mem _ hq⟩)
          | zeroPolyUnfold w1 rest =>
              intro _ _ q v hv hq
              rcases List.mem_cons.mp hq with hhd | htl
              · injection hhd with hq0 _; subst hq0; exact Ideal.zero_mem _
              · exact Ideal.subset_span (Or.inr ⟨v, hv, htl⟩)
          | perm hp =>
              intro _ _ q v hv hq
              exact Ideal.subset_span (Or.inr ⟨v, hv, hp.symm.subset hq⟩)
        exact hfu fu hA_nn hB_nn hu_pos hmem
    | hEquiv f g w rest heq =>
        rcases List.mem_cons.mp hmem with hhd | htl
        · injection hhd with hpg huw; subst hpg; subst huw
          have hf : f ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: rest)) :=
            Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_self⟩)
          have hdiff : f - p ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: rest)) :=
            Ideal.span_mono Set.subset_union_left (hEquiv_ideal heq)
          have heq_p : p = f - (f - p) := by ring
          rw [heq_p]
          exact Ideal.sub_mem _ hf hdiff
        · exact Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_of_mem _ htl⟩)
    | split f g w rest =>
        rcases List.mem_cons.mp hmem with h1 | h2
        · injection h1 with hp huw; subst hp; subst huw
          have hf : f ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: rest)) :=
            Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_self⟩)
          exact Ideal.mul_mem_right g _ hf
        · rcases List.mem_cons.mp h2 with h3 | htl
          · injection h3 with hp huw; subst hp; subst huw
            have hf : f ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: rest)) :=
              Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_self⟩)
            exact Ideal.mul_mem_right _ _ hf
          · exact Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_of_mem _ htl⟩)
    | sum f g w rest =>
        rcases List.mem_cons.mp hmem with h1 | h2
        · injection h1 with hp huw; subst hp; subst huw
          have hf : f ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: ⟨g, u⟩ :: rest)) :=
            Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_self⟩)
          have hg : g ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: ⟨g, u⟩ :: rest)) :=
            Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_of_mem _ List.mem_cons_self⟩)
          exact Ideal.add_mem _ hf hg
        · rcases List.mem_cons.mp h2 with h3 | h4
          · injection h3 with hp huw; subst hp; subst huw
            have hf : f ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: ⟨g, u⟩ :: rest)) :=
              Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_self⟩)
            exact Ideal.mul_mem_right g _ hf
          · rcases List.mem_cons.mp h4 with h5 | htl
            · injection h5 with hp huw; subst hp; subst huw
              have hf : f ∈ Ideal.span (H ∪ activePolySet (⟨f, u⟩ :: ⟨g, u⟩ :: rest)) :=
                Ideal.subset_span (Or.inr ⟨u, hu_pos, List.mem_cons_self⟩)
              exact Ideal.mul_mem_right _ _ hf
            · exact Ideal.subset_span
                (Or.inr ⟨u, hu_pos, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)⟩)
  induction d with
  | refl L _ =>
      intro p hp
      exact Ideal.subset_span (Or.inr hp)
  | step st rest ih =>
      intro p hp
      have h1 := ih hp
      refine Ideal.span_le.mpr (fun x hx => ?_) h1
      rcases hx with hxH | hxB
      · exact Ideal.subset_span (Or.inl hxH)
      · exact hstep st hxB

/-- Every twin-variable `PolynomialCalculusPHP.PCRProof` of `phpCNF n` over a nontrivial ring `R`
has formal degree `≥ n` (`pcr_phpCNF_degree_ge_n`), contrasting with `O(n^3)`-step `wPC_{F_q, Z}`. -/
theorem pcr_phpCNF_degree_ge_n {R : Type} [CommRing R] [Nontrivial R] (n : Nat)
    (π : PolynomialCalculusPHP.PCRProof R (cnfToPolySystem R (phpCNF n))) :
    n ≤ π.degree :=
  le_trans
    (pc_phpCNF_degree_ge_n (m := n + 1) (n := n) (PolynomialCalculusPHP.pcr_to_pc π))
    (PolynomialCalculusPHP.pcr_to_pc_same_degree π)

/-- A `PC`-backed `wPC_{F_q, N}` refutation of `cnf` over `Fq`: a valid `WPCNProofOf` deriving
`⟨1, w⟩` (`1 ≤ w`) from the Boolean polynomial encoding `[⟨c.toMvPoly, 1⟩ | c ∈ cnfToPolySystem Fq cnf]`
accompanied by explicit `PolynomialCalculusPHP.PCLine` justifications for every derived
positive-weight polynomial line. -/
structure PCBackedWPCNProof (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat} (cnf : CNF n) where
  -- Target positive weight `w ≥ 1` certified for `1`.
  weight : Int
  -- Strict positivity `1 ≤ weight`.
  weight_ge_one : 1 ≤ weight
  -- Underlying `wPC_{F_q, N}` proof of `⟨1, weight⟩`.
  wpcProof : WPCNProofOf (H_bool Fq (Fin n))
    ((cnfToPolySystem Fq cnf).map fun C => ⟨C.toMvPoly, 1⟩) ⟨1, weight⟩
  -- Explicit `PCLine` trace computing the positive-weight polynomials derived along `wpcProof`.
  pcLines : List (PCLine Fq n)
  -- Sequential `PCValid` correctness of `pcLines`.
  pcValid : PCValid (cnfToPolySystem Fq cnf) [] pcLines
  -- Every positive-weight polynomial in the terminal multiset `⟨1, weight⟩ :: wpcProof.rest`
  -- appears semantically among `pcLines`.
  covers_terminal : ∀ p ∈ activePolySet (⟨1, weight⟩ :: wpcProof.rest),
    ∃ l ∈ pcLines, sparsePolyToMvPoly l.poly = p

/-- Total distinct-monomial count of a `PCBackedWPCNProof`. -/
def PCBackedWPCNProof.monomialCount {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {cnf : CNF n} (π : PCBackedWPCNProof Fq cnf) : Nat :=
  (π.pcLines.map fun l => (sparsePolyToMvPoly l.poly).support.card).sum

/-- Maximum polynomial degree of a `PCBackedWPCNProof`. -/
def PCBackedWPCNProof.degree {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat}
    {cnf : CNF n} (π : PCBackedWPCNProof Fq cnf) : Nat :=
  (π.pcLines.map fun l => (sparsePolyToMvPoly l.poly).totalDegree).foldr max 0

/-- **Degree- and Monomial-Preserving Simulation of `PCBackedWPCNProof` by `PCProof`
(`pcBackedWPCN_to_pcProof`):**
Every `π : PCBackedWPCNProof Fq cnf` compiles to a `PCProof Fq (cnfToPolySystem Fq cnf)` of degree
`≤ π.degree` and monomial count `≤ π.monomialCount + 1`. -/
def pcBackedWPCN_to_pcProof {Fq : Type} [Field Fq] [Fintype Fq] {n : Nat} {cnf : CNF n}
    (π : PCBackedWPCNProof Fq cnf) :
    { π' : PCProof Fq (cnfToPolySystem Fq cnf) //
      π'.degree ≤ π.degree ∧ π'.monomialCount ≤ π.monomialCount + 1 } := by
  have hw_pos : (0 : Int) < π.weight := lt_of_lt_of_le (by decide) π.weight_ge_one
  have h1_act : (1 : MvPolynomial (Fin n) Fq) ∈ activePolySet (⟨1, π.weight⟩ :: π.wpcProof.rest) :=
    ⟨π.weight, hw_pos, List.mem_cons_self⟩
  have h1_ex := π.covers_terminal 1 h1_act
  let l1 := h1_ex.choose
  have hl1_mem : l1 ∈ π.pcLines := h1_ex.choose_spec.1
  have hl1_eq : sparsePolyToMvPoly l1.poly = 1 := h1_ex.choose_spec.2
  -- Locate index of `l1` inside `π.pcLines` and emit one final `linCombStep 1 0 idx idx` deriving `1`
  have hidx_ex : ∃ idx : Nat, ∃ hlt : idx < π.pcLines.length, π.pcLines[idx]'hlt = l1 :=
    List.mem_iff_getElem.mp hl1_mem
  let idx := hidx_ex.choose
  have hlt : idx < π.pcLines.length := hidx_ex.choose_spec.choose
  have hget_eq : π.pcLines[idx]'hlt = l1 := hidx_ex.choose_spec.choose_spec
  let oneSp := mvPolyToSparsePoly (1 : MvPolynomial (Fin n) Fq)
  let tailLine : PCLine Fq n := { rule := .linCombStep 1 0 idx idx, poly := oneSp }
  let prevPolys := π.pcLines.map PCLine.poly
  have hlt_prev : idx < prevPolys.length := by simpa [prevPolys] using hlt
  have htail_valid : PCValid (cnfToPolySystem Fq cnf) prevPolys [tailLine] := by
    refine ⟨⟨hlt_prev, hlt_prev, ?_⟩, trivial⟩
    simp only [tailLine, oneSp, sparsePolyToMvPoly_mvPolyToSparsePoly, prevPolys,
      List.getElem_map, hget_eq, hl1_eq, map_one, map_zero, one_mul, zero_mul, add_zero]
  let allLines := π.pcLines ++ [tailLine]
  have hall_ne : allLines ≠ [] := by simp [allLines]
  have hlast : sparsePolyToMvPoly (allLines.getLast hall_ne).poly = 1 := by
    simp [allLines, tailLine, oneSp, sparsePolyToMvPoly_mvPolyToSparsePoly]
  let out : PCProof Fq (cnfToPolySystem Fq cnf) :=
    { lines := allLines
      valid := pcValid_append (cnfToPolySystem Fq cnf) [] π.pcLines [tailLine] π.pcValid htail_valid
      nonempty := hall_ne
      derives_one := hlast }
  refine ⟨out, ?_, ?_⟩
  · dsimp only [PCProof.degree, PCBackedWPCNProof.degree, out, allLines]
    rw [List.map_append, List.foldr_append]
    simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, tailLine, oneSp,
      sparsePolyToMvPoly_mvPolyToSparsePoly, MvPolynomial.totalDegree_one, Nat.max_zero]
    exact Nat.le_refl _
  · dsimp only [PCProof.monomialCount, PCBackedWPCNProof.monomialCount, out, allLines]
    rw [List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tailLine,
      oneSp, sparsePolyToMvPoly_mvPolyToSparsePoly, MvPolynomial.support_one,
      Finset.card_singleton]
    exact Nat.le_refl _

/-- **Exponential `2 ^ n` Monomial Lower Bound for `PCBackedWPCNProof` on `phpCNF n`
(`pcBackedWPCN_phpCNF_exp_monomial_lb`):**
Over every finite field `Fq`, any `π : PCBackedWPCNProof Fq (phpCNF n)` requires degree `≥ n`
and `2 ^ n ≤ π.monomialCount + 1` distinct monomials. -/
theorem pcBackedWPCN_phpCNF_exp_monomial_lb {Fq : Type} [Field Fq] [Fintype Fq] (n : Nat)
    (π : PCBackedWPCNProof Fq (phpCNF n)) :
    n ≤ π.degree ∧ 2 ^ n ≤ π.monomialCount + 1 := by
  obtain ⟨π_pc, hdeg, hmono⟩ := pcBackedWPCN_to_pcProof π
  exact ⟨le_trans (pc_phpCNF_degree_ge_n (m := n + 1) (n := n) π_pc) hdeg,
    le_trans (pc_phpCNF_monomialCount_ge_exp (m := n + 1) (n := n) π_pc) hmono⟩

/-- **Master BBL `Figure 1` Proof-Complexity Separation & Incomparability Diamond
(`bbl23_figure1_separation_and_incomparability_diamond`):**
Unites all four simulation edges and all exponential separation / incomparability witnesses of
Bonacina–Bonet–Levy (2023/2024) Figure 1:
1. **Upward Polynomial Simulations (`4` Edges of the Diamond):**
   - `MaxRes` & `MaxResW ≤_p wPC_{F_q, N}` (`≤ (32 * n + 32) * S + 1` steps over every `Fq`);
   - `DAGRes ≤_p CircRes` (`≤ (2 * w + 3) * S` steps);
   - `wPC_{F_q, N} ≤_p wPC_{F_q, Z}` (`size`-preserving);
   - `CircRes ≤_p wPC_{F_q, Z}` (`≤ 27 * S ^ 2 + (6 * |F| + 36) * S + 4` `IsSplitOnly` steps).
2. **`Tseitin(G, σ)` & Expander `𝔽₂`-Parity Separations (`wPC_{F_2, N}` Beats `Res`, `MaxRes`,
   `MaxResW`; `CircRes` `2 ^ Ω(n)` Parity Lower Bound):**
   - Infinite bounded-width `Tseitin` family with `≤ 1035 * n + 2`-step `IsSumOnly` `wPC_{ZMod 2, N}`
     `[1, 1]` refutations (`costH = 1`) vs `2 ^ Ω(n)` lower bounds for `ResProof`,
     `MaxResRefutation`, and `MaxResWRefutation`;
   - Unconditional `2 ^ (n / C) ≤ 4 * π.size` exponential lower bound on `CircResProof` for
     explicit expander `𝔽₂`-linear systems.
3. **`PHP_{n+1 -> n}` Exponential Separation (`wPC_{F_q, Z}` & `CircRes` Beat `PC`,
   `PC`-Backed `wPC_{F_q, N}`, `PCR` Degree, & `DAGRes`):**
   - `phpCNF n` (`= phpCNFM (n + 1) n`, `costH = 1`) admits `≤ 25 * (n + 1) ^ 3 + 10`-step
     pure-`IsSplitOnly` `[1, 1]` refutations in `wPC_{F_q, Z}` and `≤ 3 * (n + 1) ^ 4 + 2`-step
     cyclic `CircResProof` refutations, while requiring `2 ^ n` monomials (`degree ≥ n`) in
     `PCProof` and `PCBackedWPCNProof`, `degree ≥ n` in `PCRProof`, and superpolynomial size
     in `DAGResProof`. -/
theorem bbl23_figure1_separation_and_incomparability_diamond :
    -- (1) Upward simulations
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat} {F : CNF n} (π : MaxResWRefutation F),
      ∃ π' : WPCNProofOf (H_twin Fq n) (twinEncodeCNF Fq F) ⟨1, 1⟩,
        π'.size ≤ (32 * n + 32) * π.size + 1 ∧
        (wpcNProof_to_wpcZProof π').size = π'.size) ∧
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] {n : Nat} {cnf : CNF n} (π : CircResProof cnf),
      ∃ π' : WPCZProofOf (H_twin Fq n)
        (scaledTwinEncodeCNF Fq π.totalFlow cnf) ⟨1, 1⟩,
        π'.deriv.IsSplitOnly ∧
        π'.size ≤ 27 * π.size ^ 2 + (6 * cnf.length + 36) * π.size + 4) ∧
    -- (2) Left wing beats bottom & right wing hits 2^Ω(n) on expander F_2 parity
    (∀ m : Nat, 7372800 ≤ m →
      ∃ (G : UrqGraph) (σ : VertexCharge G.numV),
        G.numV = 2 * m ∧
        G.numE = 8 * m ∧
        G.IsRegular 8 ∧
        (tseitinPerVertexCNF G σ).length ≤ 128 * G.numV ∧
        (∀ c ∈ tseitinPerVertexCNF G σ, c.length ≤ 8 ∧ IsTautClause c = false) ∧
        costH (H_twin (ZMod 2) G.numE)
          (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) = (1 : WithTop Nat) ∧
        (∃ prf_cnf : WPCNProofOf (H_twin (ZMod 2) G.numE)
            (twinEncodeCNF (ZMod 2) (tseitinPerVertexCNF G σ)) ⟨1, 1⟩,
          prf_cnf.size ≤ 1035 * G.numV + 2 ∧ prf_cnf.deriv.IsSumOnly) ∧
        (∀ π_res : ResProof (tseitinCNF G σ),
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π_res.size : ℝ)) ∧
        (∀ π_mr : MaxResRefutation (tseitinPerVertexCNF G σ),
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π_mr.size : ℝ) + 128 * (G.numV : ℝ)) ∧
        (∀ π_mrw : MaxResWRefutation (tseitinPerVertexCNF G σ),
          (2 : ℝ) ^ ((G.numV : ℝ) / 14745600) ≤ (π_mrw.size : ℝ) + 128 * (G.numV : ℝ))) ∧
    (∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat), C ≤ n → ∀ (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool,
        PNP.ExtendedFregeTFNPWitnessing.f2MatVec (PNP.ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      ∀ π : CircResProof
          (PNP.AC02FregeWRPBarrier.f2LinearSystemCNF
            (PNP.ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ 4 * π.size) ∧
    -- (3) Right/top wing beats PC, PC-backed wPC_{F_q, N}, PCR degree, and DAGRes on PHP_{n+1 -> n}
    (∀ (Fq : Type) [Field Fq] [Fintype Fq] [DecidableEq Fq] (n : Nat),
      costH (H_twin Fq ((n + 1) * n)) (twinEncodeCNF Fq (phpCNF n)) = (1 : WithTop Nat) ∧
      (∃ π : WPCZProofOf (H_twin Fq ((n + 1) * n)) (twinEncodeCNF Fq (phpCNF n)) ⟨1, 1⟩,
        π.deriv.IsSplitOnly ∧ π.size ≤ 25 * (n + 1) ^ 3 + 10) ∧
      (∀ π : PCProof Fq (cnfToPolySystem Fq (phpCNF n)),
        n ≤ π.degree ∧ 2 ^ n ≤ π.monomialCount) ∧
      (∀ π : PCBackedWPCNProof Fq (phpCNF n),
        n ≤ π.degree ∧ 2 ^ n ≤ π.monomialCount + 1) ∧
      (∀ π : PCRProof Fq (cnfToPolySystem Fq (phpCNF n)), n ≤ π.degree)) ∧
    (∀ (K C : Nat), ∃ n : Nat, 2 ≤ n ∧
      (phpCircResProof n).size ≤ 3 * (n + 1) ^ 4 + 2 ∧
      ∀ π : DAGResProof (phpCNF n), C * (n + 2) ^ K < π.size) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, circRes_exp_beats_resolution.2.2.1⟩
  · intro Fq _ _ n F π
    obtain ⟨π', hsz⟩ := wpcN_simulates_maxResWRefutation (Fq := Fq) π
    exact ⟨π', hsz, wpcNProof_to_wpcZProof_size π'⟩
  · intro Fq _ _ n cnf π
    obtain ⟨π', hsz, hsp⟩ := wpcZ_simulates_circResProof_scaled (Fq := Fq) π
    exact ⟨π', hsp, hsz⟩
  · intro m hm
    obtain ⟨G, σ, hV, hE, hreg, hlen, hw, hcost, _, hcnf, hres, hmr, hmrw⟩ :=
      bbl23_tseitin_exp_separation_wpcN_vs_res_and_maxRes m hm
    exact ⟨G, σ, hV, hE, hreg, hlen, hw, hcost, hcnf, hres, hmr, hmrw⟩
  · obtain ⟨C, hC, hexp⟩ := expander_circRes_exp_size_lb
    exact ⟨C, hC, fun n hn b hu π => ((hexp n hn b hu).2 π).1⟩
  · intro Fq _ _ _ n
    obtain ⟨π_php, hsp, hsz⟩ := wpcZ_phpCNF_pure_splitOnly_refutation Fq n
    exact ⟨costH_phpCNF_eq_one Fq n, ⟨π_php, hsp, hsz⟩,
      fun π => ⟨pc_phpCNF_degree_ge_n (m := n + 1) (n := n) π,
        pc_phpCNF_monomialCount_ge_exp (m := n + 1) (n := n) π⟩,
      pcBackedWPCN_phpCNF_exp_monomial_lb n,
      pcr_phpCNF_degree_ge_n n⟩

end

end PNP.BBL23DualRailTseitinAndPHPRefutationsTheorem

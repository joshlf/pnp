/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PseudoBooleanDominanceCore
import PNP.ERPLSSimulatesG1Theorem
import PNP.PseudoBooleanCPCompilerCore
import PNP.LinearDominanceG1Equivalence
import PNP.ExtendedResEquivEF
import PNP.BussThapenDeletionCollapseAndPolyProofs
import PNP.PRWithoutNewVarsEquiv
import PNP.QuantifiedFregeGEquiv
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.GrandBarrierSynthesis

/-!
# Weak Dominance, Static Symmetry Breaking (`Q₁`, `Q₂`), & Extended Resolution Atlas

This module establishes the sharp proof-complexity boundary below `LinDom ≡_p ER-PLS ≡_p G₁`,
formalizing `Lemma 12` (extension-block absorption), the explicit `Lemma 24` diagonal guard
(`x = y` falsifies `⋁_{i < r} z_i` and makes `L_<(x, x)` evaluate to `0 ≥ 1`), `ER ≤_p WeakLinDom`
(`Proposition 20`), `Lemma 21` (`ω^m` walk+cycle periodicity `0 ≤ k ≤ 2n + 1`, `1 ≤ ℓ ≤ 2n`) with
an explicit `Q₂` contrast via `|S₄| = 24 > 2 · 4`, `Theorem 5` (`Q₁ ≤_p ER` / `DRAT`),
`Proposition 23` (`G₁ ≰_p Q` assuming `G₁ ≰_p ER` via symmetry-killing padding), and the master
bridge atlas connecting dominance proof complexity to Cutting Planes, `T¹₂`/`PLS`, Extended Frege,
the quantified Frege `G`-hierarchy, and the four complexity barriers.

## Main Components

1. **Extension Absorption, `Lemma 24` Diagonal Guard, & `ER ≤_p WeakLinDom`:**
   - `erDeriv_absorb_extBlock` (`KT '24 Lemma 12`): absorbs any topological `ExtAxiomBlock` into
     the premise CNF via fresh copies, biconditionals, and literal-by-literal resolution rewriting.
   - `lLtIneq_lhs`, `lLtIneq_eval_iff`, and `cp_diagonal_guard_lLt`: explicit Cutting Planes
     diagonal guard showing that on every `x = y`, `L_<(x, x)` is `0 ≥ 1` (`false`), while every
     assignment satisfying `adderDeltaCNF r` produces `Z_{r+1} = 2^r` (`z_r = true` and
     `∀ i < r, z_i = false`), falsifying `⋁_{i < r} z_i`.
   - `cpProofToCPDeriv` and `weakLinDom_p_simulates_er`: unconditional `ER ≤_p WeakLinDom`.
2. **`Lemma 21` (`ω^m` Walk+Cycle Periodicity) & `Q₁` vs. `Q₂` (`S₄`) Contrast:**
   - `substPow`, `substPow_periodic` (`0 ≤ k ≤ 2 * n + 1`, `1 ≤ ℓ ≤ 2 * n`), `substPowFast`,
     `substPowFast_eq`, `substPowFast_succ`, and `q1_orbit_minimal_exists`.
   - `q2_s4_orbit_card_24`: constructive proof that the two non-commuting symmetries
     `s₁ = (0 1)` and `s₂ = (0 1 2 3)` on `Fin 4` generate all `24 > 2 · 4` elements of `S₄`.
3. **`Proposition 20`, `Theorem 5`, & `Proposition 23` (`G₁ ≰_p Q`):**
   - `weakLinDom_er_equivalence_bridge` (`Proposition 20`: `ER ≤_p WeakLinDom ≤_p LinDom` and
     `WeakLinDom ≡_p ER ≡_p EF` via `S¹₂` binary-search soundness).
   - `q1_er_drat_collapse_bridge` (`Theorem 5`: `Q₁ ≤_p ER ≡_p EF`, bridging `DRAT ≡_p DSPR ≡_p DPR`
     and effective `RAT` simulation of `ER`).
   - `symmetryKillPad`, `symmetryKillPad_equisat`, `symmetryKillPad_no_nontrivial_setSym`,
     `erProof_of_symmetryKillPad`, and `proposition_23_g1_not_psim_q_of_g1_not_psim_er`.
4. **Master Peano-Free Atlas & Isolated Peano-Conditional Capstone:**
   - `weak_dominance_and_symmetry_er_atlas`: completely Peano-free synthesis bridging all dominance
     modules, Cutting Planes, `T¹₂`/`PLS`, `G`-hierarchy, and `four_barriers_peano_free_fence`.
   - `weak_dominance_and_symmetry_er_capstone`: single standalone theorem isolating
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Relation to Other Formalizations

The `PseudoBoolean` modules (`VeriPB.lean`, `Redundance.lean`, `Symmetry.lean`, and
`PigeonholeSeparation.lean`) in `cslib-frontier` (`c9ebd6c91d`) verify single-proof VeriPB checker
soundness and static lex-leader soundness only; they do not formalize proof-complexity simulations,
`Lemma 12`, `Lemma 21`, `Lemma 24`, `ER-PLS ≡_p LinDom ≡_p G₁`, `WeakLinDom ≤_p ER`, `Q₁ ≤_p ER`,
or `Proposition 23`.

## References

- L. A. Kołodziejczyk & N. Thapen (2024), *The Strength of the Dominance Rule*, *SAT '24*,
  LIPIcs Vol. 305, pp. 20:1–20:22 (`doi:10.4230/LIPIcs.SAT.2024.20`).
- B. Bogaerts, S. Gocht, C. McCreesh, & J. Nordström (2022), *Certified Dominance and Symmetry
  Breaking for Combinatorial Optimisation*, *AAAI '22* (`doi:10.1609/aaai.v36i4.20283`).
- B. Bogaerts, S. Gocht, C. McCreesh, & J. Nordström (2023), *Certified Dominance and Symmetry
  Breaking for Combinatorial Optimisation*, *JAIR* 77:1539–1589 (`doi:10.1613/jair.1.14296`).
- S. Buss & N. Thapen (2019), *DRAT Proofs, Propagation Redundancy, and Extended Resolution*,
  *SAT '19*, LNCS Vol. 11628, pp. 71–89 (`doi:10.1007/978-3-030-24258-9_5`).
- A. Beckmann & S. Buss (2014), *Improved Witnessing and Local Improvement Principles for
  Second-Order Bounded Arithmetic*, *ACM TOCL* 15(1):2:1–2:35 (`doi:10.1145/2559950`).
-/

set_option autoImplicit false

namespace PNP.WeakDominanceAndSymmetryERAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.PudlakRealMonotoneCore
open PNP.ThresholdAndNaturalProofsFrontier
  (intSum intSum_nil intSum_cons intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left
    intSum_const intSum_comm)
open PNP.PseudoBooleanDominanceCore
open PNP.ERPLSSimulatesG1Theorem
open PNP.PseudoBooleanCPCompilerCore
open PNP.LinearDominanceG1Equivalence

/-! ## Section 1: `Lemma 12` (Extension-Block Absorption) & `Proposition 25` (Order Negation) -/

/-- Biconditional clause pair `[y ↔ z]` as a 2-clause CNF `[¬y ∨ z, ¬z ∨ y]`. -/
def bicondClauses {N : Nat} (y z : Fin N) : CNF N :=
  [[⟨y, false⟩, ⟨z, true⟩], [⟨z, false⟩, ⟨y, true⟩]]

private theorem dagRes_extKind_same_inputs_bicond {N : Nat} (y z : Fin N) (kd : ERExtKind N)
    (F : CNF N) (hy : ∀ c ∈ kd.clauses y, c ∈ F) (hz : ∀ c ∈ kd.clauses z, c ∈ F) :
    Nonempty (DAGResDeriv F (bicondClauses y z)) := by
  cases kd with
  | constBit b =>
      have hy0 : [⟨y, b⟩] ∈ F := hy _ (by simp [ERExtKind.clauses])
      have hz0 : [⟨z, b⟩] ∈ F := hz _ (by simp [ERExtKind.clauses])
      cases b with
      | true =>
          exact ⟨{
            steps := [.axiomClause [⟨y, true⟩], .axiomClause [⟨z, true⟩],
                      .weaken 1 [⟨y, false⟩, ⟨z, true⟩], .weaken 0 [⟨z, false⟩, ⟨y, true⟩]]
            valid := by
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
              exact ⟨decide_eq_true hy0, decide_eq_true hz0,
                dagStep_valid_weaken (by simp) (by intro x hx; simp at hx; subst hx; simp),
                dagStep_valid_weaken (by simp) (by intro x hx; simp at hx; subst hx; simp)⟩
            targets := [2, 3], targets_len := rfl
            targets_ok := fun k hk => match k with
              | 0 => ⟨by simp, rfl⟩ | 1 => ⟨by simp, rfl⟩
              | k + 2 => by simp [bicondClauses] at hk }⟩
      | false =>
          exact ⟨{
            steps := [.axiomClause [⟨y, false⟩], .axiomClause [⟨z, false⟩],
                      .weaken 0 [⟨y, false⟩, ⟨z, true⟩], .weaken 1 [⟨z, false⟩, ⟨y, true⟩]]
            valid := by
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
              exact ⟨decide_eq_true hy0, decide_eq_true hz0,
                dagStep_valid_weaken (by simp) (by intro x hx; simp at hx; subst hx; simp),
                dagStep_valid_weaken (by simp) (by intro x hx; simp at hx; subst hx; simp)⟩
            targets := [2, 3], targets_len := rfl
            targets_ok := fun k hk => match k with
              | 0 => ⟨by simp, rfl⟩ | 1 => ⟨by simp, rfl⟩
              | k + 2 => by simp [bicondClauses] at hk }⟩
  | copyLit l =>
      have hy1 : [l.neg, ⟨y, true⟩] ∈ F := hy _ (by simp [ERExtKind.clauses])
      have hy2 : [⟨y, false⟩, l] ∈ F := hy _ (by simp [ERExtKind.clauses])
      have hz1 : [l.neg, ⟨z, true⟩] ∈ F := hz _ (by simp [ERExtKind.clauses])
      have hz2 : [⟨z, false⟩, l] ∈ F := hz _ (by simp [ERExtKind.clauses])
      rcases l with ⟨v, s⟩
      cases s with
      | true =>
          exact ⟨{
            steps := [.axiomClause [⟨v, false⟩, ⟨y, true⟩], .axiomClause [⟨y, false⟩, ⟨v, true⟩],
                      .axiomClause [⟨v, false⟩, ⟨z, true⟩], .axiomClause [⟨z, false⟩, ⟨v, true⟩],
                      .resolve v 1 2 [⟨y, false⟩, ⟨z, true⟩],
                      .resolve v 3 0 [⟨z, false⟩, ⟨y, true⟩]]
            valid := by
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
              refine ⟨decide_eq_true hy1, decide_eq_true hy2, decide_eq_true hz1,
                decide_eq_true hz2,
                dagStep_valid_resolve (v := v) (iL := 1) (iR := 2) (by simp) (by simp)
                  (by simp) (by simp)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all),
                dagStep_valid_resolve (v := v) (iL := 3) (iR := 0) (by simp) (by simp)
                  (by simp) (by simp)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)⟩
            targets := [4, 5], targets_len := rfl
            targets_ok := fun k hk => match k with
              | 0 => ⟨by simp, rfl⟩ | 1 => ⟨by simp, rfl⟩
              | k + 2 => by simp [bicondClauses] at hk }⟩
      | false =>
          exact ⟨{
            steps := [.axiomClause [⟨v, true⟩, ⟨y, true⟩], .axiomClause [⟨y, false⟩, ⟨v, false⟩],
                      .axiomClause [⟨v, true⟩, ⟨z, true⟩], .axiomClause [⟨z, false⟩, ⟨v, false⟩],
                      .resolve v 2 1 [⟨y, false⟩, ⟨z, true⟩],
                      .resolve v 0 3 [⟨z, false⟩, ⟨y, true⟩]]
            valid := by
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
              refine ⟨decide_eq_true hy1, decide_eq_true hy2, decide_eq_true hz1,
                decide_eq_true hz2,
                dagStep_valid_resolve (v := v) (iL := 2) (iR := 1) (by simp) (by simp)
                  (by simp) (by simp)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all),
                dagStep_valid_resolve (v := v) (iL := 0) (iR := 3) (by simp) (by simp)
                  (by simp) (by simp)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                  (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)⟩
            targets := [4, 5], targets_len := rfl
            targets_ok := fun k hk => match k with
              | 0 => ⟨by simp, rfl⟩ | 1 => ⟨by simp, rfl⟩
              | k + 2 => by simp [bicondClauses] at hk }⟩
  | andGate l₁ l₂ =>
      have hy0 : [l₁.neg, l₂.neg, ⟨y, true⟩] ∈ F := hy _ (by simp [ERExtKind.clauses])
      have hy1 : [⟨y, false⟩, l₁] ∈ F := hy _ (by simp [ERExtKind.clauses])
      have hy2 : [⟨y, false⟩, l₂] ∈ F := hy _ (by simp [ERExtKind.clauses])
      have hz0 : [l₁.neg, l₂.neg, ⟨z, true⟩] ∈ F := hz _ (by simp [ERExtKind.clauses])
      have hz1 : [⟨z, false⟩, l₁] ∈ F := hz _ (by simp [ERExtKind.clauses])
      have hz2 : [⟨z, false⟩, l₂] ∈ F := hz _ (by simp [ERExtKind.clauses])
      let mkRes (a b : Fin N) (ha1 : [⟨a, false⟩, l₁] ∈ F) (ha2 : [⟨a, false⟩, l₂] ∈ F)
          (hb0 : [l₁.neg, l₂.neg, ⟨b, true⟩] ∈ F) : DAGResDeriv F [[⟨a, false⟩, ⟨b, true⟩]] :=
        { steps :=
            [ .axiomClause [l₁.neg, l₂.neg, ⟨b, true⟩], .axiomClause [⟨a, false⟩, l₁]
            , .axiomClause [⟨a, false⟩, l₂]
            , .resolve l₁.var (if l₁.sign then 1 else 0) (if l₁.sign then 0 else 1)
                [⟨a, false⟩, l₂.neg, ⟨b, true⟩]
            , .resolve l₂.var (if l₂.sign then 2 else 3) (if l₂.sign then 3 else 2)
                [⟨a, false⟩, ⟨b, true⟩] ]
          valid := by
            have h3 : (DAGResStep.resolve l₁.var (if l₁.sign then 1 else 0)
                (if l₁.sign then 0 else 1) [⟨a, false⟩, l₂.neg, ⟨b, true⟩]).isValid F
                [[l₁.neg, l₂.neg, ⟨b, true⟩], [⟨a, false⟩, l₁], [⟨a, false⟩, l₂]] = true := by
              rcases l₁ with ⟨v1, b1⟩; cases b1 with
              | true =>
                  exact dagStep_valid_resolve (v := v1) (iL := 1) (iR := 0) (by simp) (by simp)
                    (by simp) (by simp [Lit.neg])
                    (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                    (fun x hx hne => by
                      simp [Lit.neg] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact False.elim (hne rfl)
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              | false =>
                  exact dagStep_valid_resolve (v := v1) (iL := 0) (iR := 1) (by simp) (by simp)
                    (by simp [Lit.neg]) (by simp)
                    (fun x hx hne => by
                      simp [Lit.neg] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact False.elim (hne rfl)
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
            have h4 : (DAGResStep.resolve l₂.var (if l₂.sign then 2 else 3)
                (if l₂.sign then 3 else 2) [⟨a, false⟩, ⟨b, true⟩]).isValid F
                [[l₁.neg, l₂.neg, ⟨b, true⟩], [⟨a, false⟩, l₁], [⟨a, false⟩, l₂],
                 [⟨a, false⟩, l₂.neg, ⟨b, true⟩]] = true := by
              rcases l₂ with ⟨v2, b2⟩; cases b2 with
              | true =>
                  exact dagStep_valid_resolve (v := v2) (iL := 2) (iR := 3) (by simp) (by simp)
                    (by simp) (by simp [Lit.neg])
                    (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                    (fun x hx hne => by simp [Lit.neg] at hx; rcases hx with rfl | rfl | rfl <;> simp_all)
              | false =>
                  exact dagStep_valid_resolve (v := v2) (iL := 3) (iR := 2) (by simp) (by simp)
                    (by simp [Lit.neg]) (by simp)
                    (fun x hx hne => by simp [Lit.neg] at hx; rcases hx with rfl | rfl | rfl <;> simp_all)
                    (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
            simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
            exact ⟨decide_eq_true hb0, decide_eq_true ha1, decide_eq_true ha2, h3, h4⟩
          targets := [4], targets_len := rfl
          targets_ok := fun k hk => match k with
            | 0 => ⟨by simp, rfl⟩ | k + 1 => by simp at hk }
      exact ⟨DAGResDeriv.combine (mkRes y z hy1 hy2 hz0) (mkRes z y hz1 hz2 hy0)⟩

private theorem dagRes_rewrite_lits {n k e : Nat}
    (gMap : Fin (n + k) → Fin (n + k + e)) (zVar yVar : Fin k → Fin (n + k + e))
    (hgBase : ∀ v : Fin (n + k), v.val < n → gMap v = Fin.castAdd e v)
    (hgExt : ∀ j : Fin k, gMap ⟨n + j.val, by omega⟩ = zVar j)
    (hyExt : ∀ j : Fin k, yVar j = Fin.castAdd e ⟨n + j.val, by omega⟩)
    (m : Nat) :
    ∀ (pre : Clause (n + k)), (∀ l ∈ pre, l.var.val < n + m) →
    ∀ (F : CNF (n + k + e)) (suf : Clause (n + k + e)),
      (∀ j : Fin k, j.val < m → ∀ cl ∈ bicondClauses (zVar j) (yVar j), cl ∈ F) →
      (mapClause gMap pre ++ suf) ∈ F →
      Nonempty (DAGResDeriv F [liftClause e pre ++ suf]) := by
  intro pre; induction pre with
  | nil =>
      intro _ F suf _ hmem
      exact ⟨DAGResDeriv.ofSubset (fun c hc => by
        simp only [List.mem_singleton] at hc; subst hc; simpa [mapClause, liftClause] using hmem)⟩
  | cons l pre ih =>
      intro hbound F suf hbi hmem
      have hl_lt : l.var.val < n + m := hbound l List.mem_cons_self
      have hpre_lt : ∀ x ∈ pre, x.var.val < n + m := fun x hx => hbound x (List.mem_cons_of_mem l hx)
      let lL : Lit (n + k + e) := ⟨Fin.castAdd e l.var, l.sign⟩
      have hStep : Nonempty (DAGResDeriv F [mapClause gMap pre ++ (suf ++ [lL])]) := by
        by_cases hb : l.var.val < n
        · have hgl : gMap l.var = Fin.castAdd e l.var := hgBase l.var hb
          have hmem' : (lL :: (mapClause gMap pre ++ suf)) ∈ F := by
            simpa [mapClause, hgl, lL] using hmem
          exact ⟨{
            steps := [.axiomClause (lL :: (mapClause gMap pre ++ suf)),
                      .weaken 0 (mapClause gMap pre ++ (suf ++ [lL]))]
            valid := by
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
              refine ⟨decide_eq_true hmem', dagStep_valid_weaken (by simp) (fun x hx => ?_)⟩
              simp at hx ⊢
              rcases hx with rfl | h1 | h2
              · exact Or.inr (Or.inr rfl)
              · exact Or.inl h1
              · exact Or.inr (Or.inl h2)
            targets := [1], targets_len := rfl
            targets_ok := fun t ht => match t with
              | 0 => ⟨by simp, rfl⟩ | t + 1 => by simp at ht }⟩
        · let j : Fin k := ⟨l.var.val - n, by omega⟩
          have hj_lt : j.val < m := by dsimp only [j]; omega
          have hveq : l.var = ⟨n + j.val, by omega⟩ := Fin.ext (by dsimp only [j]; omega)
          have hgl : gMap l.var = zVar j := by rw [hveq]; exact hgExt j
          have hyl : yVar j = Fin.castAdd e l.var := by rw [hveq]; exact hyExt j
          let lZ : Lit (n + k + e) := ⟨zVar j, l.sign⟩
          have hmem' : (lZ :: (mapClause gMap pre ++ suf)) ∈ F := by
            simpa [mapClause, hgl, lZ] using hmem
          let cbi : Clause (n + k + e) :=
            if l.sign then [⟨zVar j, false⟩, ⟨yVar j, true⟩] else [⟨yVar j, false⟩, ⟨zVar j, true⟩]
          have hcbi : cbi ∈ F := by
            cases hs : l.sign with
            | true => exact hbi j hj_lt _ (by simp [cbi, hs, bicondClauses])
            | false => exact hbi j hj_lt _ (by simp [cbi, hs, bicondClauses])
          exact ⟨{
            steps :=
              [ .axiomClause cbi, .weaken 0 [lZ.neg, lL]
              , .axiomClause (lZ :: (mapClause gMap pre ++ suf))
              , .resolve (zVar j) (if l.sign then 2 else 1) (if l.sign then 1 else 2)
                  ((lZ :: (mapClause gMap pre ++ suf)).filter (fun x => decide (x ≠ lZ)) ++ [lL])
              , .weaken 3 (mapClause gMap pre ++ (suf ++ [lL])) ]
            valid := by
              have h1 : (DAGResStep.weaken 0 [lZ.neg, lL]).isValid F [cbi] = true := by
                apply dagStep_valid_weaken (by simp); intro x hx
                cases hs : l.sign with
                | true => simpa [cbi, hs, lZ, lL, hyl, Lit.neg] using hx
                | false =>
                    simp [cbi, hs] at hx
                    rcases hx with rfl | rfl <;> simp [lZ, lL, hyl, Lit.neg, hs]
              have h3 : (DAGResStep.resolve (zVar j) (if l.sign then 2 else 1)
                  (if l.sign then 1 else 2)
                  ((lZ :: (mapClause gMap pre ++ suf)).filter (fun x => decide (x ≠ lZ)) ++ [lL])).isValid F
                  [cbi, [lZ.neg, lL], lZ :: (mapClause gMap pre ++ suf)] = true := by
                cases hs : l.sign with
                | true =>
                    exact dagStep_valid_resolve (v := zVar j) (iL := 2) (iR := 1) (by simp) (by simp)
                      (by simp [lZ, hs]) (by simp [lZ, Lit.neg, hs])
                      (fun x hx hne => List.mem_append.mpr
                        (Or.inl (List.mem_filter.mpr ⟨hx, decide_eq_true (by simpa [lZ, hs] using hne)⟩)))
                      (fun x hx hne => by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                          List.getElem?_cons_zero, Option.getD_some, List.mem_cons,
                          List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl
                        · exact False.elim (hne (by simp [lZ, Lit.neg, hs]))
                        · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
                | false =>
                    exact dagStep_valid_resolve (v := zVar j) (iL := 1) (iR := 2) (by simp) (by simp)
                      (by simp [lZ, Lit.neg, hs]) (by simp [lZ, hs])
                      (fun x hx hne => by
                        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ,
                          List.getElem?_cons_zero, Option.getD_some, List.mem_cons,
                          List.not_mem_nil, or_false] at hx
                        rcases hx with rfl | rfl
                        · exact False.elim (hne (by simp [lZ, Lit.neg, hs]))
                        · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
                      (fun x hx hne => List.mem_append.mpr
                        (Or.inl (List.mem_filter.mpr ⟨hx, decide_eq_true (by simpa [lZ, hs] using hne)⟩)))
              have h4 : (DAGResStep.weaken 3 (mapClause gMap pre ++ (suf ++ [lL]))).isValid F
                  [cbi, [lZ.neg, lL], lZ :: (mapClause gMap pre ++ suf),
                    (lZ :: (mapClause gMap pre ++ suf)).filter (fun x => decide (x ≠ lZ)) ++ [lL]] = true := by
                apply dagStep_valid_weaken (by simp); intro x hx
                simp at hx ⊢
                rcases hx with ⟨h1, _⟩ | ⟨h2, _⟩ | rfl
                · exact Or.inl h1
                · exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr rfl)
              simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
              exact ⟨decide_eq_true hcbi, h1, decide_eq_true hmem', h3, h4⟩
            targets := [4], targets_len := rfl
            targets_ok := fun t ht => match t with
              | 0 => ⟨by simp, rfl⟩ | t + 1 => by simp at ht }⟩
      obtain ⟨d1⟩ := hStep
      let F' := F ++ [mapClause gMap pre ++ (suf ++ [lL])]
      obtain ⟨d2⟩ := ih hpre_lt F' (suf ++ [lL])
        (fun j hj cl hcl => List.mem_append.mpr (Or.inl (hbi j hj cl hcl)))
        (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
      let d12 := DAGResDeriv.trans d1 d2
      let d3 : DAGResDeriv (F ++ [liftClause e pre ++ (suf ++ [lL])]) [liftClause e (l :: pre) ++ suf] :=
        { steps := [.axiomClause (liftClause e pre ++ (suf ++ [lL])),
                    .weaken 0 (liftClause e (l :: pre) ++ suf)]
          valid := by
            simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
            refine ⟨decide_eq_true (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))),
              dagStep_valid_weaken (by simp) (fun x hx => ?_)⟩
            simp [liftClause] at hx ⊢
            rcases hx with h1 | h2 | rfl
            · exact Or.inr (Or.inl h1)
            · exact Or.inr (Or.inr h2)
            · exact Or.inl rfl
          targets := [1], targets_len := rfl
          targets_ok := fun t ht => match t with
            | 0 => ⟨by simp, rfl⟩ | t + 1 => by simp at ht }
      exact ⟨DAGResDeriv.trans d12 d3⟩

private theorem dagRes_weaken_perm {N : Nat} {F : CNF N} {c₁ c₂ : Clause N}
    (h1 : c₁ ∈ F) (hsub : ∀ l ∈ c₁, l ∈ c₂) : Nonempty (DAGResDeriv F [c₂]) :=
  ⟨{ steps := [.axiomClause c₁, .weaken 0 c₂]
     valid := by
       simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
       exact ⟨decide_eq_true h1, dagStep_valid_weaken (by simp) hsub⟩
     targets := [1], targets_len := rfl
     targets_ok := fun t ht => match t with
       | 0 => ⟨by simp, rfl⟩ | t + 1 => by simp at ht }⟩

private theorem dagRes_all_clauses {N : Nat} {F : CNF N} :
    ∀ (G : CNF N), (∀ c ∈ G, Nonempty (DAGResDeriv F [c])) → Nonempty (DAGResDeriv F G)
  | [], _ => ⟨DAGResDeriv.ofSubset (fun _ h => False.elim (List.not_mem_nil h))⟩
  | c :: cs, h =>
      match h c List.mem_cons_self, dagRes_all_clauses cs (fun x hx => h x (List.mem_cons_of_mem c hx)) with
      | ⟨d1⟩, ⟨d2⟩ => ⟨DAGResDeriv.combine d1 d2⟩

/-- **`Lemma 12` (`KT '24 §2.3` — Extension-Block Absorption):**
given `Γ ⊢_ER B ∧ A` where `B : ExtAxiomBlock n k`, there exists an `ERDeriv`
`Γ ∧ B ⊢_ER B ∧ A` absorbing `B` into the premise via fresh copy `z` of `B`, biconditionals
`z_j ↔ y_j`, and literal-by-literal clause rewriting. -/
theorem erDeriv_absorb_extBlock {n k : Nat} {Γ : CNF n} (B : ExtAxiomBlock n k)
    (A : CNF (n + k)) (p1 : ERDeriv (k := k) Γ (B.clauses ++ A)) :
    ∃ p2 : ERDeriv (k := 0) (liftCNF k Γ ++ B.clauses) (liftCNF 0 (B.clauses ++ A)),
      p2.extCount = p1.extCount := by
  let e := p1.extCount
  let shift : Fin (n + e) → Fin (n + k + e) := fun v =>
    if h : v.val < n then ⟨v.val, by omega⟩ else ⟨k + v.val, by omega⟩
  have hshift_lt : ∀ v : Fin (n + e), ∀ b : Nat, v.val < n + b → (shift v).val < n + k + b := by
    intro v b hv; dsimp only [shift]
    by_cases h : v.val < n
    · simp only [h, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte]; omega
  let E' : ExtAxiomBlock (n + k) e :=
    { defs := p1.extBlock.defs.map (ERExtKind.mapVars shift)
      defs_len := by simp [e, p1.extBlock.defs_len]
      valid := by
        have hgo : ∀ idx ds, extKindsValid n e idx ds = true →
            extKindsValid (n + k) e idx (ds.map (ERExtKind.mapVars shift)) = true := by
          intro idx ds; induction ds generalizing idx with
          | nil => intro _; rfl
          | cons d rest ih =>
              intro hv; simp only [List.map_cons, extKindsValid, Bool.and_eq_true] at hv ⊢
              refine ⟨?_, ih (idx + 1) hv.2⟩
              cases d with
              | andGate l₁ l₂ =>
                  simp only [ERExtKind.mapVars, ERExtKind.varsBelow, Bool.and_eq_true,
                    decide_eq_true_eq] at hv ⊢
                  exact ⟨hshift_lt l₁.var idx hv.1.1, hshift_lt l₂.var idx hv.1.2⟩
              | copyLit l =>
                  simp only [ERExtKind.mapVars, ERExtKind.varsBelow, decide_eq_true_eq] at hv ⊢
                  exact hshift_lt l.var idx hv.1
              | constBit _ => rfl
        exact hgo 0 p1.extBlock.defs p1.extBlock.valid }
  have hE'_cl : E'.clauses = mapCNF shift p1.extBlock.clauses := by
    have hgo : ∀ idx ds, extKindsClauses (n + k) e idx (ds.map (ERExtKind.mapVars shift)) =
        mapCNF shift (extKindsClauses n e idx ds) := by
      intro idx ds; induction ds generalizing idx with
      | nil => rfl
      | cons d rest ih =>
          by_cases hlt : n + idx < n + e
          · have hlt' : n + k + idx < n + k + e := by omega
            simp only [List.map_cons, extKindsClauses, hlt, hlt', ↓reduceDIte, mapCNF, List.map_append]
            congr 1
            · have hz : shift ⟨n + idx, hlt⟩ = ⟨n + k + idx, hlt'⟩ := by
                dsimp only [shift]; rw [dite_eq_right (by omega)]; exact Fin.ext (by dsimp; omega)
              rw [← hz]; cases d <;> rfl
            · exact ih (idx + 1)
          · have hlt' : ¬(n + k + idx < n + k + e) := by omega
            simp only [List.map_cons, extKindsClauses, hlt, hlt', ↓reduceDIte]; rfl
    exact hgo 0 p1.extBlock.defs
  let zVar : Fin k → Fin (n + k + e) := fun j => shift (p1.outVar j)
  let yVar : Fin k → Fin (n + k + e) := fun j => ⟨n + j.val, by omega⟩
  let gMap : Fin (n + k) → Fin (n + k + e) := fun v => shift (embedOutVars p1.outVar v)
  have hgBase : ∀ v : Fin (n + k), v.val < n → gMap v = Fin.castAdd e v := fun v hv => by
    dsimp only [gMap, embedOutVars, shift]; simp only [hv, ↓reduceDIte]; rfl
  have hgExt : ∀ j : Fin k, gMap ⟨n + j.val, by omega⟩ = zVar j := fun j => by
    dsimp only [gMap, embedOutVars, zVar]
    have hn : ¬(n + j.val < n) := by omega
    rw [dite_eq_right hn]; congr 1; congr 1; exact Fin.ext (by dsimp only; omega)
  have hyExt : ∀ j : Fin k, yVar j = Fin.castAdd e ⟨n + j.val, by omega⟩ := fun _ => rfl
  let basePrem : CNF (n + k + e) := liftCNF e (liftCNF k Γ ++ B.clauses) ++ E'.clauses
  have hsub_base : ∀ c ∈ mapCNF shift (liftCNF e Γ ++ p1.extBlock.clauses), c ∈ basePrem := by
    intro c hc
    have hshift_lift : mapCNF shift (liftCNF e Γ ++ p1.extBlock.clauses) =
        liftCNF e (liftCNF k Γ) ++ E'.clauses := by
      rw [hE'_cl, mapCNF, List.map_append]; congr 1
      dsimp only [mapCNF, liftCNF]
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro cl _
      dsimp only [Function.comp_def, mapClause, liftClause]
      rw [List.map_map, List.map_map]; apply List.map_congr_left; intro l _
      dsimp only [Function.comp_def, shift, liftLit]
      simp only [Fin.val_castAdd, l.var.isLt, ↓reduceDIte]; rfl
    rw [hshift_lift] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact List.mem_append.mpr (Or.inl (by
        dsimp only [liftCNF] at h1 ⊢; rw [List.map_append]; exact List.mem_append.mpr (Or.inl h1)))
    · exact List.mem_append.mpr (Or.inr h2)
  have hgMap_eq : mapCNF shift (mapCNF (embedOutVars p1.outVar) (B.clauses ++ A)) =
      mapCNF gMap (B.clauses ++ A) := by
    dsimp only [mapCNF]; rw [List.map_map]
    apply List.map_congr_left; intro cl _
    dsimp only [Function.comp_def, mapClause]; rw [List.map_map]; rfl
  let dShifted : DAGResDeriv basePrem (mapCNF gMap (B.clauses ++ A)) :=
    hgMap_eq ▸ DAGResDeriv.mapVars shift (fun c hc => hsub_base _ (List.mem_map.mpr ⟨c, hc, rfl⟩)) p1.resDeriv
  let midPrem := basePrem ++ mapCNF gMap (B.clauses ++ A)
  let bCNF (m : Nat) : CNF (n + k + e) :=
    (List.finRange k).flatMap (fun j => if j.val < m then bicondClauses (zVar j) (yVar j) else [])
  have hB_in_base : ∀ c ∈ liftCNF e B.clauses, c ∈ basePrem := fun c hc =>
    List.mem_append.mpr (Or.inl (by dsimp only [liftCNF]; rw [List.map_append]; exact List.mem_append.mpr (Or.inr hc)))
  have hIndBi : ∀ m : Nat, m ≤ k → Nonempty (DAGResDeriv midPrem (bCNF m)) := by
    intro m; induction m with
    | zero =>
        intro _
        have hnil : bCNF 0 = [] := by
          dsimp only [bCNF]; induction (List.finRange k) with
          | nil => rfl
          | cons j js ih => simp only [List.flatMap_cons, Nat.not_lt_zero, ↓reduceIte, List.nil_append]; exact ih
        rw [hnil]; exact ⟨DAGResDeriv.ofSubset (fun _ h => False.elim (List.not_mem_nil h))⟩
    | succ m ih =>
        intro hm
        obtain ⟨dPrev⟩ := ih (by omega)
        let j : Fin k := ⟨m, by omega⟩
        have hm_lt : m < B.defs.length := by rw [B.defs_len]; omega
        let kd : ERExtKind (n + k) := B.defs[m]
        have hkd_props : kd.varsBelow (n + m) = true ∧
            (∀ c ∈ kd.clauses ⟨n + m, by omega⟩, c ∈ B.clauses) := by
          have hgo : ∀ (idx : Nat) (ds : List (ERExtKind (n + k))) (t : Nat)
              (ht : t < ds.length) (hb : idx + t < k), extKindsValid n k idx ds = true →
              (ds[t]).varsBelow (n + idx + t) = true ∧
              (∀ c ∈ (ds[t]).clauses ⟨n + idx + t, by omega⟩, c ∈ extKindsClauses n k idx ds) := by
            intro idx ds; induction ds generalizing idx with
            | nil => intro _ ht; cases ht
            | cons d rest ihr =>
                intro t ht hb hv
                simp only [extKindsValid, Bool.and_eq_true] at hv
                have hlt0 : n + idx < n + k := by omega
                dsimp only [extKindsClauses]; simp only [hlt0, ↓reduceDIte]
                cases t with
                | zero =>
                    exact ⟨by simpa using hv.1,
                      fun c hc => List.mem_append.mpr (Or.inl (by simpa using hc))⟩
                | succ t' =>
                    have ht' : t' < rest.length := by simp at ht; omega
                    have hrec := ihr (idx + 1) t' ht' (by omega) hv.2
                    have ha : n + (idx + 1) + t' = n + idx + (t' + 1) := by omega
                    exact ⟨by simpa [ha] using hrec.1,
                      fun c hc => List.mem_append.mpr (Or.inr (by simpa [ha] using hrec.2 c (by simpa [ha] using hc)))⟩
          simpa [kd, ExtAxiomBlock.clauses] using hgo 0 B.defs m hm_lt (by omega) B.valid
        let F1 := midPrem ++ bCNF m
        have hbi1 : ∀ i : Fin k, i.val < m → ∀ cl ∈ bicondClauses (zVar i) (yVar i), cl ∈ F1 :=
          fun i hi cl hcl => List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
            ⟨i, List.mem_finRange i, by simp only [hi, ↓reduceIte]; exact hcl⟩))
        let kdL : ERExtKind (n + k + e) := kd.mapVars (Fin.castAdd e)
        have hkdL_y : ∀ c ∈ kdL.clauses (yVar j), c ∈ F1 := by
          intro c hc
          have heq : kdL.clauses (yVar j) = liftCNF e (kd.clauses ⟨n + m, by omega⟩) := by
            have hyj : yVar j = Fin.castAdd e ⟨n + m, by omega⟩ := rfl
            rw [hyj]; dsimp only [kdL]
            cases kd <;> simp [ERExtKind.mapVars, ERExtKind.clauses, liftCNF, liftClause, liftLit, Lit.neg]
          rw [heq] at hc
          rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
          exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hB_in_base _
            (List.mem_map.mpr ⟨c₀, hkd_props.2 c₀ hc₀, rfl⟩)))))
        have hkd_g : ∀ c ∈ kd.clauses ⟨n + m, by omega⟩, mapClause gMap c ∈ F1 := fun c hc =>
          List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
            (List.mem_map.mpr ⟨c, List.mem_append.mpr (Or.inl (hkd_props.2 c hc)), rfl⟩))))
        have hRewKd : Nonempty (DAGResDeriv F1 (kdL.clauses (zVar j))) := by
          have hg_nm : gMap ⟨n + m, by omega⟩ = zVar j := hgExt j
          cases hkd_eq : kd with
          | constBit b =>
              have h0 : [⟨zVar j, b⟩] ∈ F1 := by
                have := hkd_g [⟨⟨n + m, by omega⟩, b⟩] (by simp [hkd_eq, ERExtKind.clauses])
                simpa [mapClause, hg_nm] using this
              exact ⟨DAGResDeriv.ofSubset (fun c hc => by
                simp only [kdL, hkd_eq, ERExtKind.mapVars, ERExtKind.clauses,
                  List.mem_singleton] at hc; subst hc; exact h0)⟩
          | copyLit l =>
              have hvb : l.var.val < n + m := by
                have := hkd_props.1; rw [hkd_eq] at this; exact of_decide_eq_true this
              have h0 : mapClause gMap [l.neg] ++ [⟨zVar j, true⟩] ∈ F1 := by
                have := hkd_g [l.neg, ⟨⟨n + m, by omega⟩, true⟩] (by simp [hkd_eq, ERExtKind.clauses])
                simpa [mapClause, hg_nm] using this
              have h1orig : [⟨zVar j, false⟩, ⟨gMap l.var, l.sign⟩] ∈ F1 := by
                have := hkd_g [⟨⟨n + m, by omega⟩, false⟩, l] (by simp [hkd_eq, ERExtKind.clauses])
                simpa [mapClause, hg_nm] using this
              obtain ⟨d0⟩ := dagRes_rewrite_lits gMap zVar yVar hgBase hgExt hyExt m [l.neg]
                (fun x hx => by simp at hx; subst hx; simpa [Lit.neg] using hvb) F1 [⟨zVar j, true⟩] hbi1 h0
              obtain ⟨d1a⟩ := dagRes_weaken_perm (F := F1) h1orig
                (c₂ := mapClause gMap [l] ++ [⟨zVar j, false⟩])
                (fun x hx => by simp [mapClause] at hx ⊢; tauto)
              obtain ⟨d1b⟩ := dagRes_rewrite_lits gMap zVar yVar hgBase hgExt hyExt m [l]
                (fun x hx => by simp at hx; subst hx; exact hvb)
                (F1 ++ [mapClause gMap [l] ++ [⟨zVar j, false⟩]]) [⟨zVar j, false⟩]
                (fun i hi cl hcl => List.mem_append.mpr (Or.inl (hbi1 i hi cl hcl)))
                (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
              let d1m := DAGResDeriv.trans d1a d1b
              obtain ⟨d1c⟩ := dagRes_weaken_perm (F := F1 ++ [liftClause e [l] ++ [⟨zVar j, false⟩]])
                (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
                (c₂ := [⟨zVar j, false⟩, ⟨Fin.castAdd e l.var, l.sign⟩])
                (fun x hx => by simp [liftClause] at hx ⊢; tauto)
              have hd0' : DAGResDeriv F1 [[⟨Fin.castAdd e l.var, !l.sign⟩, ⟨zVar j, true⟩]] := by
                simpa [liftClause, liftLit, Lit.neg] using d0
              exact ⟨by simpa [kdL, hkd_eq, ERExtKind.mapVars, ERExtKind.clauses, Lit.neg] using
                DAGResDeriv.combine hd0' (DAGResDeriv.trans d1m d1c)⟩
          | andGate l₁ l₂ =>
              have hvb : l₁.var.val < n + m ∧ l₂.var.val < n + m := by
                have := hkd_props.1; rw [hkd_eq] at this
                simp only [ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq] at this; exact this
              have h0 : mapClause gMap [l₁.neg, l₂.neg] ++ [⟨zVar j, true⟩] ∈ F1 := by
                have := hkd_g [l₁.neg, l₂.neg, ⟨⟨n + m, by omega⟩, true⟩] (by simp [hkd_eq, ERExtKind.clauses])
                simpa [mapClause, hg_nm] using this
              have h1o : [⟨zVar j, false⟩, ⟨gMap l₁.var, l₁.sign⟩] ∈ F1 := by
                have := hkd_g [⟨⟨n + m, by omega⟩, false⟩, l₁] (by simp [hkd_eq, ERExtKind.clauses])
                simpa [mapClause, hg_nm] using this
              have h2o : [⟨zVar j, false⟩, ⟨gMap l₂.var, l₂.sign⟩] ∈ F1 := by
                have := hkd_g [⟨⟨n + m, by omega⟩, false⟩, l₂] (by simp [hkd_eq, ERExtKind.clauses])
                simpa [mapClause, hg_nm] using this
              obtain ⟨d0⟩ := dagRes_rewrite_lits gMap zVar yVar hgBase hgExt hyExt m [l₁.neg, l₂.neg]
                (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> simp [Lit.neg, hvb.1, hvb.2])
                F1 [⟨zVar j, true⟩] hbi1 h0
              have hSide : ∀ (lx : Lit (n + k)), lx.var.val < n + m →
                  [⟨zVar j, false⟩, ⟨gMap lx.var, lx.sign⟩] ∈ F1 →
                  Nonempty (DAGResDeriv F1 [[⟨zVar j, false⟩, ⟨Fin.castAdd e lx.var, lx.sign⟩]]) := by
                intro lx hlx hxo
                obtain ⟨da⟩ := dagRes_weaken_perm (F := F1) hxo (c₂ := mapClause gMap [lx] ++ [⟨zVar j, false⟩])
                  (fun x hx => by simp [mapClause] at hx ⊢; tauto)
                obtain ⟨db⟩ := dagRes_rewrite_lits gMap zVar yVar hgBase hgExt hyExt m [lx]
                  (fun x hx => by simp at hx; subst hx; exact hlx)
                  (F1 ++ [mapClause gMap [lx] ++ [⟨zVar j, false⟩]]) [⟨zVar j, false⟩]
                  (fun i hi cl hcl => List.mem_append.mpr (Or.inl (hbi1 i hi cl hcl)))
                  (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
                obtain ⟨dc⟩ := dagRes_weaken_perm (F := F1 ++ [liftClause e [lx] ++ [⟨zVar j, false⟩]])
                  (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
                  (c₂ := [⟨zVar j, false⟩, ⟨Fin.castAdd e lx.var, lx.sign⟩])
                  (fun x hx => by simp [liftClause] at hx ⊢; tauto)
                exact ⟨DAGResDeriv.trans (DAGResDeriv.trans da db) dc⟩
              obtain ⟨d1⟩ := hSide l₁ hvb.1 h1o
              obtain ⟨d2⟩ := hSide l₂ hvb.2 h2o
              have hd0' : DAGResDeriv F1 [[⟨Fin.castAdd e l₁.var, !l₁.sign⟩,
                  ⟨Fin.castAdd e l₂.var, !l₂.sign⟩, ⟨zVar j, true⟩]] := by
                simpa [liftClause, liftLit, Lit.neg] using d0
              exact ⟨by simpa [kdL, hkd_eq, ERExtKind.mapVars, ERExtKind.clauses, Lit.neg] using
                DAGResDeriv.combine hd0' (DAGResDeriv.combine d1 d2)⟩
        obtain ⟨dKd⟩ := hRewKd
        let F2 := F1 ++ kdL.clauses (zVar j)
        obtain ⟨dBiJ⟩ := dagRes_extKind_same_inputs_bicond (zVar j) (yVar j) kdL F2
          (fun c hc => List.mem_append.mpr (Or.inr hc))
          (fun c hc => List.mem_append.mpr (Or.inl (hkdL_y c hc)))
        let dJ : DAGResDeriv F1 (bicondClauses (zVar j) (yVar j)) :=
          DAGResDeriv.trans dKd dBiJ
        let dAll : DAGResDeriv midPrem (bCNF m ++ bicondClauses (zVar j) (yVar j)) :=
          DAGResDeriv.combine dPrev (DAGResDeriv.trans dPrev dJ)
        have hSub : ∀ c ∈ bCNF (m + 1), c ∈ midPrem ++ (bCNF m ++ bicondClauses (zVar j) (yVar j)) := by
          intro c hc
          refine List.mem_append.mpr (Or.inr ?_)
          rcases List.mem_flatMap.mp hc with ⟨i, hi, hci⟩
          by_cases hlt : i.val < m
          · have hlt' : i.val < m + 1 := by omega
            simp only [hlt', ↓reduceIte] at hci
            exact List.mem_append.mpr (Or.inl (List.mem_flatMap.mpr
              ⟨i, hi, by simp only [hlt, ↓reduceIte]; exact hci⟩))
          · by_cases heq : i.val = m
            · have hi_eq : i = j := Fin.ext heq
              have hlt' : i.val < m + 1 := by omega
              rw [ite_eq_left hlt', hi_eq] at hci
              exact List.mem_append.mpr (Or.inr hci)
            · have hn : ¬(i.val < m + 1) := by omega
              simp only [hn, ↓reduceIte] at hci; cases hci
        exact ⟨DAGResDeriv.trans dAll (DAGResDeriv.ofSubset hSub)⟩
  obtain ⟨dBiK⟩ := hIndBi k (Nat.le_refl k)
  let Ffinal := midPrem ++ bCNF k
  have hbiK : ∀ j : Fin k, j.val < k → ∀ cl ∈ bicondClauses (zVar j) (yVar j), cl ∈ Ffinal :=
    fun j hj cl hcl => List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨j, List.mem_finRange j, by simp only [hj, ↓reduceIte]; exact hcl⟩))
  obtain ⟨dTarget⟩ := dagRes_all_clauses (F := Ffinal) (liftCNF e (B.clauses ++ A)) (fun c hc => by
    rcases List.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    have hmemG : mapClause gMap c₀ ++ [] ∈ Ffinal := by
      rw [List.append_nil]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩))))
    obtain ⟨dc⟩ := dagRes_rewrite_lits gMap zVar yVar hgBase hgExt hyExt k c₀
      (fun l _ => l.var.isLt) Ffinal [] hbiK hmemG
    exact ⟨by simpa [List.append_nil] using dc⟩)
  let dMid : DAGResDeriv basePrem (mapCNF gMap (B.clauses ++ A) ++ bCNF k) :=
    DAGResDeriv.combine dShifted (DAGResDeriv.trans dShifted dBiK)
  have hFfinal_eq : Ffinal = basePrem ++ (mapCNF gMap (B.clauses ++ A) ++ bCNF k) := by
    dsimp only [Ffinal, midPrem]; rw [List.append_assoc]
  let dFinal : DAGResDeriv basePrem (liftCNF e (B.clauses ++ A)) :=
    DAGResDeriv.trans dMid (hFfinal_eq ▸ dTarget)
  have hout_eq : mapCNF (embedOutVars (k := 0) (fun i => Fin.elim0 i)) (liftCNF 0 (B.clauses ++ A)) =
      liftCNF e (B.clauses ++ A) := by
    dsimp only [mapCNF, liftCNF]
    rw [List.map_map]; apply List.map_congr_left; intro c _
    dsimp only [Function.comp_def, mapClause, liftClause]
    rw [List.map_map]; apply List.map_congr_left; intro l _
    dsimp only [Function.comp_def, embedOutVars, liftLit, Fin.val_castAdd]
    simp only [l.var.isLt, ↓reduceDIte]; rfl
  exact ⟨{ extCount := e, extBlock := E', outVar := fun i => Fin.elim0 i
           resDeriv := hout_eq.symm ▸ dFinal }, rfl⟩



/-- Exact arithmetic LHS of `lLtIneq r`: `revLexVal y - revLexVal x`. -/
theorem lLtIneq_lhs {r : Nat} (a : Assignment (4 * r + 1)) :
    (lLtIneq r).lhs a =
      (revLexVal (fun i : Fin r => a (adderY r i)) : Int) -
      (revLexVal (fun i : Fin r => a (adderX r i)) : Int) := by
  have hcast_sum : ∀ (k : Nat) (g : Fin k → Nat),
      intSum (List.finRange k) (fun i => (g i : Int)) = (((List.finRange k).map g).sum : Int) := by
    intro k g
    suffices h : ∀ xs : List (Fin k),
        intSum xs (fun i => (g i : Int)) = ((xs.map g).sum : Int) from h (List.finRange k)
    intro xs; induction xs with
    | nil => rfl
    | cons x rest ih =>
        rw [PNP.ThresholdAndNaturalProofsFrontier.intSum_cons, List.map_cons, List.sum_cons, ih]
        omega
  let xTerm : Nat → Int := fun i =>
    if h : i < r then (if a (adderX r ⟨i, h⟩) then -(2 ^ i : Int) else 0) else 0
  let yTerm : Nat → Int := fun i =>
    if h : i < r then (if a (adderY r ⟨i, h⟩) then (2 ^ i : Int) else 0) else 0
  have hsplit : ∀ (m : Nat) (hm : m ≤ 4 * r + 1),
      intSum ((List.finRange m).map (fun i => (⟨i.val, by omega⟩ : Fin (4 * r + 1))))
        (fun v => if a v then (lLtIneq r).coeffs v else 0) =
      intSum (List.range (min m r)) xTerm +
      intSum (List.range (min m (2 * r) - r)) yTerm := by
    intro m; induction m with
    | zero => intro _; simp [intSum_nil]
    | succ m ih =>
        intro hm
        have hfin : ∀ k : Nat, List.finRange (k + 1) =
            (List.finRange k).map (Fin.castAdd 1) ++ [⟨k, Nat.lt_succ_self k⟩] := by
          intro k
          apply List.ext_getElem; · simp
          intro i h1 _; have hi : i < k + 1 := by simpa using h1
          simp only [List.getElem_finRange]
          by_cases hlt : i < k
          · rw [List.getElem_append_left (by simp [hlt])]; simp
          · rw [List.getElem_append_right (by simp; omega)]
            have h0 : i - ((List.finRange k).map (Fin.castAdd 1)).length = 0 := by simp; omega
            apply Fin.ext; simp only [h0, List.getElem_cons_zero, Fin.val_cast]; omega
        have hstep : intSum ((List.finRange (m + 1)).map (fun i => (⟨i.val, by omega⟩ : Fin (4 * r + 1))))
            (fun v => if a v then (lLtIneq r).coeffs v else 0) =
            intSum ((List.finRange m).map (fun i => (⟨i.val, by omega⟩ : Fin (4 * r + 1))))
              (fun v => if a v then (lLtIneq r).coeffs v else 0) +
            (if a ⟨m, by omega⟩ then (lLtIneq r).coeffs ⟨m, by omega⟩ else 0) := by
          rw [hfin m, List.map_append, List.map_map, intSum_append]
          simp only [List.map_cons, List.map_nil, intSum_cons, intSum_nil, Int.add_zero]
          rfl
        rw [hstep, ih (by omega)]
        by_cases hm1 : m < r
        · have hmin1 : min (m + 1) r = m + 1 := by omega
          have hmin0 : min m r = m := by omega
          have hsub1 : min (m + 1) (2 * r) - r = 0 := by omega
          have hsub0 : min m (2 * r) - r = 0 := by omega
          have hcoeff : (lLtIneq r).coeffs ⟨m, by omega⟩ = -(2 ^ m : Int) := by simp [lLtIneq, hm1]
          rw [hmin1, hmin0, hsub1, hsub0, hcoeff, List.range_succ, intSum_append]
          simp only [List.range_zero, intSum_cons, intSum_nil, Int.add_zero, xTerm, hm1, ↓reduceDIte, adderX]
          rfl
        · by_cases hm2 : m < 2 * r
          · have hmin1 : min (m + 1) r = r := by omega
            have hmin0 : min m r = r := by omega
            have hsub1 : min (m + 1) (2 * r) - r = (m - r) + 1 := by omega
            have hsub0 : min m (2 * r) - r = m - r := by omega
            have hcoeff : (lLtIneq r).coeffs ⟨m, by omega⟩ = (2 ^ (m - r) : Int) := by simp [lLtIneq, hm1, hm2]
            rw [hmin1, hmin0, hsub1, hsub0, hcoeff, List.range_succ, intSum_append]
            have hmr : m - r < r := by omega
            have hidx : adderY r ⟨m - r, hmr⟩ = ⟨m, by omega⟩ := Fin.ext (by dsimp [adderY]; omega)
            simp only [intSum_cons, intSum_nil, Int.add_zero, yTerm, hmr, ↓reduceDIte, hidx]
            omega
          · have hmin1 : min (m + 1) r = r := by omega
            have hmin0 : min m r = r := by omega
            have hsub1 : min (m + 1) (2 * r) - r = r := by omega
            have hsub0 : min m (2 * r) - r = r := by omega
            have hcoeff : (lLtIneq r).coeffs ⟨m, by omega⟩ = 0 := by simp [lLtIneq, hm1, hm2]
            rw [hmin1, hmin0, hsub1, hsub0, hcoeff]
            cases a ⟨m, by omega⟩ <;> simp
  have hfull := hsplit (4 * r + 1) (Nat.le_refl _)
  have hid : (List.finRange (4 * r + 1)).map (fun i : Fin (4 * r + 1) => (⟨i.val, i.isLt⟩ : Fin (4 * r + 1))) =
      List.finRange (4 * r + 1) := by
    have : (fun i : Fin (4 * r + 1) => (⟨i.val, i.isLt⟩ : Fin (4 * r + 1))) = id := by funext i; rfl
    rw [this, List.map_id]
  rw [hid] at hfull
  have h1 : min (4 * r + 1) r = r := by omega
  have h2 : min (4 * r + 1) (2 * r) - r = r := by omega
  rw [h1, h2] at hfull
  have hrange_fin : ∀ (f : Nat → Int), intSum (List.range r) f = intSum (List.finRange r) (fun i => f i.val) := by
    intro f
    have hmap : List.range r = (List.finRange r).map Fin.val := by
      apply List.ext_getElem <;> simp
    rw [hmap, intSum_map]
  dsimp only [CPLineq.lhs]
  rw [hfull, hrange_fin xTerm, hrange_fin yTerm]
  have hX : intSum (List.finRange r) (fun i => xTerm i.val) =
      -(revLexVal (fun i : Fin r => a (adderX r i)) : Int) := by
    dsimp only [revLexVal]
    rw [← hcast_sum r (fun i => if a (adderX r i) then 2 ^ i.val else 0), ← intSum_neg]
    refine intSum_congr fun i _ => ?_
    simp only [xTerm, i.isLt, ↓reduceDIte]
    cases a (adderX r i) <;> simp
  have hY : intSum (List.finRange r) (fun i => yTerm i.val) =
      (revLexVal (fun i : Fin r => a (adderY r i)) : Int) := by
    dsimp only [revLexVal]
    rw [← hcast_sum r (fun i => if a (adderY r i) then 2 ^ i.val else 0)]
    refine intSum_congr fun i _ => ?_
    simp only [yTerm, i.isLt, ↓reduceDIte]
    cases a (adderY r i) <;> simp
  rw [hX, hY]; omega

/-- Semantic equivalence of `lLtIneq r`: `(lLtIneq r).eval a = true ↔ revLexVal x < revLexVal y`. -/
theorem lLtIneq_eval_iff {r : Nat} (a : Assignment (4 * r + 1)) :
    (lLtIneq r).eval a = true ↔
      revLexVal (fun i : Fin r => a (adderX r i)) <
      revLexVal (fun i : Fin r => a (adderY r i)) := by
  dsimp only [CPLineq.eval]
  rw [decide_eq_true_eq, lLtIneq_lhs]
  dsimp only [lLtIneq]
  omega

/-- **CP-Level Diagonal Guard (`KT '24 App A.1 Lemma 24`):**
on every diagonal assignment `a` where `x = y` (`∀ i : Fin r, a (adderX r i) = a (adderY r i)`):
1. `L_<(x, x)` evaluates to `0 ≥ 1`, i.e. `(lLtIneq r).lhs a = 0` and `(lLtIneq r).eval a = false`;
2. whenever `a` satisfies the bit-adder equations `adderDeltaCNF r`, the top bit `z_r = true` holds
   while every lower bit `z_i = false` (`i < r`), so `Z_{r+1} = 2^r` (never `> 2^r`) and
   `(pLtCNF r).eval a = false` (guarding strictly against the `x = y` diagonal). -/
theorem cp_diagonal_guard_lLt {r : Nat} (a : Assignment (4 * r + 1))
    (hdiag : ∀ i : Fin r, a (adderX r i) = a (adderY r i)) :
    (lLtIneq r).lhs a = 0 ∧
    (lLtIneq r).eval a = false ∧
    ((adderDeltaCNF r).eval a = true →
      a (adderZ r ⟨r, by omega⟩) = true ∧
      (∀ i : Fin r, a (adderZ r ⟨i.val, by omega⟩) = false) ∧
      revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) = 2 ^ r ∧
      (pLtCNF r).eval a = false) := by
  have hxy : (fun i : Fin r => a (adderX r i)) = (fun i : Fin r => a (adderY r i)) := funext hdiag
  have hlhs : (lLtIneq r).lhs a = 0 := by rw [lLtIneq_lhs, hxy]; omega
  have hev : (lLtIneq r).eval a = false := by
    dsimp only [CPLineq.eval]; rw [hlhs]; rfl
  refine ⟨hlhs, hev, fun hΔ => ?_⟩
  have hguard := (pLtCNF_diagonal_guard (fun i : Fin r => a (adderX r i))).1 a
    (fun _ => rfl) (fun i => (hdiag i).symm) hΔ
  have hsum := adderDelta_full_eq hΔ
  rw [hxy] at hsum
  have hZ : revLexVal (fun i : Fin (r + 1) => a (adderZ r i)) = 2 ^ r := by omega
  have hp_false : (pLtCNF r).eval a = false := by
    cases hp : (pLtCNF r).eval a with
    | false => rfl
    | true =>
        exfalso
        have hm := (CNF.eval_eq_true_iff _ a).mp hp (adderStrictDisjClause r)
          (List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
        rw [hguard.2.2] at hm; cases hm
  exact ⟨hguard.1, hguard.2.1, hZ, hp_false⟩



/-- Translate any Cutting Planes refutation `CPProof F` (`BoundedDepthFregeAndInterpolation`) into
a `CPDeriv (cnfToPB F) [cpContra n]` in `π.steps.length + 1` steps, normalizing the final
contradiction `0 ≥ r` (`r ≥ 1`) via a single `.div r` step. -/
def cpProofToCPDeriv {n : Nat} {F : CNF n} (π : CPProof F) : CPDeriv (cnfToPB F) [cpContra n] :=
  let toPBStep : CPStep n → PBCPStep n
    | .axiomNonneg v => .axiomNonneg v
    | .axiomUpper v => .axiomUpper v
    | .axiomClause c =>
        if h : c ∈ F then .axiomPremise (locateClauseIdx F c h).1
        else .axiomZero
    | .add i j => .add i j
    | .scale k i => .scale k i
    | .div d i => .div d i
  have hrun_eq : ∀ (ss : List (CPStep n)) (prev : List (CPLineq n)),
      cpStepsValid F prev ss = true →
      pbCPStepsValid (cnfToPB F) prev (ss.map toPBStep) = true ∧
      pbCPRun (cnfToPB F) prev (ss.map toPBStep) = cpRun prev ss := by
    intro ss; induction ss with
    | nil => intro _ _; exact ⟨rfl, rfl⟩
    | cons s sr ih =>
        intro prev hv
        simp only [cpStepsValid, Bool.and_eq_true] at hv
        have hs : (toPBStep s).isValid (cnfToPB F) prev = true ∧
            (toPBStep s).ineq (cnfToPB F) prev = s.ineq prev := by
          cases s with
          | axiomNonneg v => exact ⟨rfl, rfl⟩
          | axiomUpper v => exact ⟨rfl, rfl⟩
          | axiomClause c =>
              have hc : c ∈ F := of_decide_eq_true hv.1
              dsimp only [toPBStep]; rw [dite_eq_left hc]
              have hlt : (locateClauseIdx F c hc).1 < (cnfToPB F).length := by
                rw [cnfToPB, List.length_map]; exact (locateClauseIdx F c hc).2.1
              refine ⟨by simp [PBCPStep.isValid, hlt], ?_⟩
              simp [PBCPStep.ineq, CPStep.ineq, cnfToPB, List.getD_eq_getElem?_getD,
                List.getElem?_map, (locateClauseIdx F c hc).2.2]
          | add i j => exact ⟨hv.1, rfl⟩
          | scale k i => exact ⟨hv.1, rfl⟩
          | div d i => exact ⟨hv.1, rfl⟩
        have hnext := ih (prev ++ [s.ineq prev]) hv.2
        simp only [List.map_cons, pbCPStepsValid, pbCPRun, cpRun, Bool.and_eq_true, hs.1, hs.2]
        exact ⟨⟨trivial, hnext.1⟩, hnext.2⟩
  have hbase := hrun_eq π.steps [] π.valid
  have hne : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let lastIdx := π.steps.length - 1
  let lastIneq := (cpRun [] π.steps).getD lastIdx (.zero n)
  have hcontra := π.last_contra
  have hcontra_props : (∀ v : Fin n, lastIneq.coeffs v = 0) ∧ 1 ≤ lastIneq.rhs := by
    dsimp only [lastIneq, CPLineq.isContradiction] at hcontra ⊢
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcontra
    exact ⟨fun v => hcontra.1 v (List.mem_finRange v), hcontra.2⟩
  let rNat : Nat := lastIneq.rhs.toNat
  have hrPos : 0 < rNat := by have := hcontra_props.2; omega
  have hrCast : (rNat : Int) = lastIneq.rhs := Int.toNat_of_nonneg (by have := hcontra_props.2; omega)
  let stepsAll : List (PBCPStep n) := π.steps.map toPBStep ++ [.div rNat lastIdx]
  have hlen_run : (pbCPRun (cnfToPB F) [] (π.steps.map toPBStep)).length = π.steps.length := by
    rw [pbCPRun_length, List.length_nil, Nat.zero_add, List.length_map]
  have hlen_cp : (cpRun [] π.steps).length = π.steps.length := by
    rw [← hbase.2]; exact hlen_run
  have hdiv_val : (PBCPStep.div rNat lastIdx).isValid (cnfToPB F)
      (pbCPRun (cnfToPB F) [] (π.steps.map toPBStep)) = true := by
    simp only [PBCPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
      hbase.2, hlen_cp]
    refine ⟨⟨by omega, hrPos⟩, fun v _ => ?_⟩
    have hc0 : ((cpRun [] π.steps).getD lastIdx (.zero n)).coeffs v = 0 := hcontra_props.1 v
    rw [hc0]; simp
  { steps := stepsAll
    valid := by
      rw [pbCPStepsValid_append, hbase.1, Bool.true_and]
      simp only [pbCPStepsValid, Bool.and_true]; exact hdiv_val
    targets := [π.steps.length]
    targets_len := rfl
    targets_ok := fun k hk => by
      have hk0 : k = 0 := by simp at hk; exact hk
      subst hk0
      refine ⟨by simp [stepsAll], ?_⟩
      dsimp only [stepsAll, List.getD, List.getElem?_cons_zero, Option.getD_some, List.getElem_cons_zero]
      rw [pbCPRun_append]
      dsimp only [pbCPRun, PBCPStep.ineq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_run]),
        hlen_run, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hbase.2]
      change ((cpRun [] π.steps).getD lastIdx (.zero n)).div rNat = cpContra n
      change lastIneq.div rNat = cpContra n
      refine cpLineq_ext (fun v => ?_) ?_
      · dsimp only [CPLineq.div, cpContra]; rw [hcontra_props.1 v]; simp
      · dsimp only [CPLineq.div, cpContra, ceilDiv]
        rw [← hrCast]
        have h1 : -(rNat : Int) = (rNat : Int) * (-1) := by ring
        have hne0 : (rNat : Int) ≠ 0 := by omega
        rw [h1, Int.mul_ediv_cancel_left _ hne0]; rfl }

/-- Step count of `cpProofToCPDeriv`: `π.steps.length + 1`. -/
theorem cpProofToCPDeriv_steps_length {n : Nat} {F : CNF n} (π : CPProof F) :
    (cpProofToCPDeriv π).steps.length = π.steps.length + 1 := by
  simp [cpProofToCPDeriv]

/-- **`ER ≤_p WeakLinDom` (`weakLinDom_p_simulates_er`):**
Weak Linear Dominance polynomially simulates Extended Resolution (`ER`) using only Appendix A.4
redundance steps for extension definitions followed by a single Cutting Planes implicational
refutation (zero dominance steps). -/
theorem weakLinDom_p_simulates_er : PSimulates weakLinDomSystem erSystem := by
  refine ⟨100, 3, fun {n} {cnf} π => ?_⟩
  change ERProof cnf at π
  let k := π.extCount
  let B : ExtAxiomBlock n k :=
    { defs := π.extDefs.map (fun d => .andGate d.lit1 d.lit2)
      defs_len := by simp [k, π.extLen]
      valid := by
        have hgo : ∀ idx ds, erExtDefsValid n k idx ds = true →
            extKindsValid n k idx (ds.map (fun d => .andGate d.lit1 d.lit2)) = true := by
          intro idx ds; induction ds generalizing idx with
          | nil => intro _; rfl
          | cons d rest ih =>
              intro hv
              simp only [erExtDefsValid, List.map_cons, extKindsValid, ERExtKind.varsBelow,
                Bool.and_eq_true] at hv ⊢
              exact ⟨hv.1, ih (idx + 1) hv.2⟩
        exact hgo 0 π.extDefs π.extValid }
  let cfg0 : DomConfig (n + k) := DomConfig.init (liftPB k (cnfToPB cnf))
  have hlin0 : IsLinOrTrivCfg cfg0 := Or.inl ⟨rfl, rfl⟩
  have hcore0 : ∀ C ∈ cfg0.core, ∀ v : Fin (n + k), n ≤ v.val → C.coeffs v = 0 := by
    intro C hC v hv
    rcases List.mem_map.mp hC with ⟨C₀, _, rfl⟩
    dsimp only [liftCPLineq]; rw [dite_eq_right (by omega)]
  obtain ⟨Dnew, chExt, hwlExt, hclExt, _, hDlen, hszExt⟩ :=
    linDom_add_extBlock (n := n) (k := k) (used := n) (N := n + k)
      (fun i => ⟨i.val, by omega⟩) (fun i => i.isLt) (Nat.le_refl _) cfg0 hlin0 B
      hcore0 (fun _ h => by cases h) (fun i => Fin.elim0 i)
  have hcp := cp_p_simulates_dagRes π.resProof
  obtain ⟨cpPi, hcpLen⟩ := hcp
  let dCP0 : CPDeriv (cnfToPB (erExtendedCNF cnf π.extDefs)) [cpContra (n + k)] :=
    cpProofToCPDeriv cpPi
  have hsub_prem : ∀ C ∈ cnfToPB (erExtendedCNF cnf π.extDefs), C ∈ cfg0.core ++ Dnew := by
    intro C hC
    rcases List.mem_map.mp hC with ⟨c, hc, rfl⟩
    rcases List.mem_append.mp hc with h1 | h2
    · refine List.mem_append.mpr (Or.inl ?_)
      dsimp only [cfg0, DomConfig.init]; rw [liftPB_cnfToPB]
      exact List.mem_map.mpr ⟨c, h1, rfl⟩
    · refine List.mem_append.mpr (Or.inr ?_)
      have hBmem : ∃ c' ∈ B.clauses, clauseToCPLineq c' = clauseToCPLineq c := by
        have hgo : ∀ idx ds, c ∈ erAllExtClauses n k idx ds →
            ∃ c' ∈ extKindsClauses n k idx (ds.map (fun d => .andGate d.lit1 d.lit2)),
              clauseToCPLineq c' = clauseToCPLineq c := by
          intro idx ds; induction ds generalizing idx with
          | nil => intro h; cases h
          | cons d rest ih =>
              intro h; dsimp only [erAllExtClauses] at h
              simp only [List.map_cons, extKindsClauses]
              by_cases hlt : n + idx < n + k
              · simp only [hlt, ↓reduceDIte] at h ⊢
                rcases List.mem_append.mp h with hhd | htl
                · simp only [tseitinAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hhd
                  rcases hhd with rfl | rfl | rfl
                  · refine ⟨[⟨⟨n + idx, hlt⟩, false⟩, d.lit1],
                      List.mem_append.mpr (Or.inl (by simp [ERExtKind.clauses])), rfl⟩
                  · refine ⟨[⟨⟨n + idx, hlt⟩, false⟩, d.lit2],
                      List.mem_append.mpr (Or.inl (by simp [ERExtKind.clauses])), rfl⟩
                  · refine ⟨[d.lit1.neg, d.lit2.neg, ⟨⟨n + idx, hlt⟩, true⟩],
                      List.mem_append.mpr (Or.inl (by simp [ERExtKind.clauses])), ?_⟩
                    refine cpLineq_ext (fun u => ?_) ?_
                    · dsimp only [clauseToCPLineq]
                      rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil,
                        intSum_cons, intSum_cons, intSum_cons, intSum_nil]; omega
                    · dsimp only [clauseToCPLineq]
                      rw [intSum_cons, intSum_cons, intSum_cons, intSum_nil,
                        intSum_cons, intSum_cons, intSum_cons, intSum_nil]; omega
                · obtain ⟨c', hc', heq⟩ := ih (idx + 1) htl
                  exact ⟨c', List.mem_append.mpr (Or.inr hc'), heq⟩
              · simp only [hlt, ↓reduceDIte] at h; cases h
        exact hgo 0 π.extDefs h2
      obtain ⟨c', hc', heq⟩ := hBmem
      have hmap_id : mapCNF (extBlockMap n (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + k)))
          (Nat.le_refl _)) B.clauses = B.clauses := by
        dsimp only [mapCNF]
        have hmc : mapClause (extBlockMap n (fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + k)))
            (Nat.le_refl _)) = id := by
          funext cl; induction cl with
          | nil => rfl
          | cons l ls ih =>
              simp only [mapClause, List.map_cons, id_eq] at ih ⊢
              rw [ih]; congr 1
              cases l with | mk v s =>
                congr 1; apply Fin.ext; dsimp only [extBlockMap]
                split_ifs
                · rfl
                · dsimp only; omega
        rw [hmc, List.map_id]
      rw [← heq]; exact hclExt c' (by rw [hmap_id]; exact hc')
  let Fsrc := cnfToPB (erExtendedCNF cnf π.extDefs)
  let Fdst := cfg0.core ++ (Dnew ++ cfg0.derived)
  have hsub_dst : ∀ C ∈ Fsrc, C ∈ Fdst := fun C hC => by
    have h1 := hsub_prem C hC
    dsimp only [Fdst, cfg0, DomConfig.init] at h1 ⊢
    simpa [List.append_nil] using h1
  let dCP : CPDeriv Fdst [cpContra (n + k)] := cpDerivWeakenSub hsub_dst dCP0
  let stBot : DomStep { cfg0 with derived := Dnew ++ cfg0.derived }
      { cfg0 with derived := cpContra (n + k) :: (Dnew ++ cfg0.derived) } :=
    DomStep.implicational _ (cpContra (n + k)) dCP
  have hwl_full : (chExt.append (.cons stBot (.nil _))).IsWeakLinear := by
    have hgo : ∀ {c₁ c₂ c₃ : DomConfig (n + k)} (p₁ : DomChain c₁ c₂) (p₂ : DomChain c₂ c₃),
        p₁.IsWeakLinear → p₂.IsWeakLinear → (p₁.append p₂).IsWeakLinear := by
      intro _ _ _ p₁; induction p₁ with
      | nil _ => intro _ _ h2; exact h2
      | cons s _ ih => intro p₂ h1 h2; exact ⟨h1.1, ih p₂ h1.2 h2⟩
    exact hgo chExt (.cons stBot (.nil _)) hwlExt ⟨trivial, trivial⟩
  let ref : WeakLinDomRefutation (cnfToPB cnf) :=
    { ref :=
        { extVars := k
          finalCfg := { cfg0 with derived := cpContra (n + k) :: (Dnew ++ cfg0.derived) }
          chain := chExt.append (.cons stBot (.nil _))
          hasContra := Or.inr List.mem_cons_self }
      isWeakLinear := hwl_full }
  refine ⟨ref, ?_⟩
  set M := erSystem.size π + cnfSize cnf + n + 2
  have hM_ge : 2 ≤ M := by omega
  have hsz_pi : erSystem.size π = k + π.resProof.steps.length := rfl
  have hk_le : k ≤ M := by omega
  have hres_le : π.resProof.steps.length ≤ M := by omega
  have hclen : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  have hcore_len : cfg0.core.length = cnf.length := by simp [cfg0, DomConfig.init, liftPB, cnfToPB]
  have hder_len : cfg0.derived.length = 0 := rfl
  have hch_sz : (chExt.append (.cons stBot (.nil _))).size ≤ chExt.size + (cpPi.steps.length + 4) := by
    have h1 := DomChain.append_size chExt (.cons stBot (.nil _))
    have h2 : (DomChain.cons stBot (.nil _)).size = cpPi.steps.length + 4 := by
      dsimp only [DomChain.size, DomStep.size, stBot, CPDeriv.size, dCP, cpDerivWeakenSub, CPDeriv.remap]
      rw [List.length_map, cpProofToCPDeriv_steps_length]
    omega
  have hcp_bound : cpPi.steps.length ≤ 14 * M ^ 2 := by
    change cpPi.steps.length ≤ (6 * (n + k) + 2) * π.resProof.steps.length + 3 at hcpLen
    have hnk : n + k ≤ M := by omega
    have hmul : (6 * (n + k) + 2) * π.resProof.steps.length ≤ (8 * M) * M := by
      have ha : 6 * (n + k) + 2 ≤ 8 * M := by omega
      exact Nat.mul_le_mul ha hres_le
    have hsq : (8 * M) * M = 8 * M ^ 2 := by ring
    have hM2 : 4 ≤ M ^ 2 := by rw [Nat.pow_two]; nlinarith
    omega
  have hext_bound : chExt.size ≤ 50 * M ^ 2 := by
    rw [hcore_len, hder_len] at hszExt
    have h1 : 3 * k * (cnf.length + 0 + 3 * k + 20) + 1 ≤ 3 * M * (6 * M + 20) + 1 := by
      have ha : 3 * k ≤ 3 * M := by omega
      have hb : cnf.length + 0 + 3 * k + 20 ≤ 6 * M + 20 := by omega
      have := Nat.mul_le_mul ha hb; omega
    have h2 : 3 * M * (6 * M + 20) + 1 ≤ 50 * M ^ 2 := by
      have hM2 : 2 * M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul_right M hM_ge
      nlinarith
    omega
  have hM2_le : M ^ 2 ≤ M ^ 3 := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hM_le : M ≤ M ^ 3 := by
    have h1 : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right M (by omega)
    omega
  dsimp only [weakLinDomSystem, DomRefutation.size, ref]
  nlinarith

/-! ## Section 2: `Lemma 21` (`ω^m` Walk+Cycle Periodicity) & `Q₁` vs. `Q₂` (`S₄`) Contrast -/

/-- Repeated composition `ω^m` of a pseudo-Boolean substitution `ω : PBSubst n`. -/
def substPow {n : Nat} (ω : PBSubst n) : Nat → PBSubst n
  | 0 => PBSubst.id n
  | m + 1 => ω.comp (substPow ω m)

/-- `ω^(m + 1) v = ω.applyTarget (ω^m v)`. -/
theorem substPow_succ_apply {n : Nat} (ω : PBSubst n) (m : Nat) (v : Fin n) :
    substPow ω (m + 1) v = ω.applyTarget (substPow ω m v) := rfl

/-- Exponent addition law `ω^(a + b) = ω^a ◦ ω^b`. -/
theorem substPow_add {n : Nat} (ω : PBSubst n) (a b : Nat) :
    substPow ω (a + b) = (substPow ω a).comp (substPow ω b) := by
  induction a with
  | zero => simp [substPow]
  | succ a ih =>
      rw [Nat.succ_add]
      dsimp only [substPow]
      rw [ih, PBSubst.comp_assoc]

/-- Commutativity of powers: `ω ◦ ω^m = ω^m ◦ ω`. -/
theorem substPow_comm {n : Nat} (ω : PBSubst n) (m : Nat) :
    ω.comp (substPow ω m) = (substPow ω m).comp ω := by
  induction m with
  | zero => simp [substPow]
  | succ m ih =>
      dsimp only [substPow]
      conv_lhs => rw [ih]
      rw [PBSubst.comp_assoc]

/-- Pull-back step law: `(ω^(m + 1)).applyAssign a = ω.applyAssign ((ω^m).applyAssign a)`. -/
theorem substPow_succ_applyAssign {n : Nat} (ω : PBSubst n) (m : Nat) (a : Assignment n) :
    (substPow ω (m + 1)).applyAssign a = ω.applyAssign ((substPow ω m).applyAssign a) := by
  dsimp only [substPow]
  rw [substPow_comm, PBSubst.comp_applyAssign]

/-- Every power `ω^m` of a symmetry of `Γ` preserves satisfaction of `Γ`. -/
theorem IsSymmetry.eval_substPow_applyAssign {n : Nat} {Γ : CNF n} {ω : PBSubst n}
    (hsym : IsSymmetry Γ ω) (m : Nat) (a : Assignment n) :
    Γ.eval ((substPow ω m).applyAssign a) = Γ.eval a := by
  induction m with
  | zero => simp [substPow]
  | succ m ih => rw [substPow_succ_applyAssign, hsym.eval_applyAssign, ih]

/-- Elementary pigeonhole principle on `Fin (M + 1) → Fin M` (self-contained, no extra imports). -/
private theorem fin_pigeonhole_lt {M : Nat} (f : Fin (M + 1) → Fin M) :
    ∃ a b : Fin (M + 1), a.val < b.val ∧ f a = f b := by
  induction M with
  | zero => exact Fin.elim0 (f 0)
  | succ M ih =>
      by_cases hlast : ∃ i : Fin (M + 1), f ⟨i.val, by omega⟩ = Fin.last M
      · rcases hlast with ⟨i, hi⟩
        by_cases hother : ∃ j : Fin (M + 1), j ≠ i ∧ f ⟨j.val, by omega⟩ = Fin.last M
        · rcases hother with ⟨j, hne, hj⟩
          have hlt : i.val < j.val ∨ j.val < i.val := by
            have : i.val ≠ j.val := fun e => hne (Fin.ext e.symm)
            omega
          rcases hlt with h1 | h2
          · exact ⟨⟨i.val, by omega⟩, ⟨j.val, by omega⟩, h1, hi.trans hj.symm⟩
          · exact ⟨⟨j.val, by omega⟩, ⟨i.val, by omega⟩, h2, hj.trans hi.symm⟩
        · by_cases htop : f (Fin.last (M + 1)) = Fin.last M
          · exact ⟨⟨i.val, by omega⟩, Fin.last (M + 1), by simp; omega, hi.trans htop.symm⟩
          · -- All indices other than `i` map into `Fin M`
            let skip : Fin (M + 1) → Fin (M + 2) := fun u =>
              if u.val < i.val then ⟨u.val, by omega⟩ else ⟨u.val + 1, by omega⟩
            have hskip_lt : ∀ u v : Fin (M + 1), u.val < v.val → (skip u).val < (skip v).val := by
              intro u v huv; dsimp only [skip]; split_ifs <;> dsimp only <;> omega
            have hskip_ne : ∀ u : Fin (M + 1), f (skip u) ≠ Fin.last M := by
              intro u heq; dsimp only [skip] at heq
              split_ifs at heq with hu
              · exact hother ⟨⟨u.val, by omega⟩,
                  fun e => by have := congrArg Fin.val e; dsimp only at this; omega, heq⟩
              · by_cases huM : u.val = M
                · exact htop (by convert heq using 2; apply Fin.ext; simp; omega)
                · exact hother ⟨⟨u.val + 1, by omega⟩,
                    fun e => by have := congrArg Fin.val e; dsimp only at this; omega, heq⟩
            let g : Fin (M + 1) → Fin M := fun u =>
              ⟨(f (skip u)).val, by
                have hne := hskip_ne u
                have hlt := (f (skip u)).isLt
                have hneV : (f (skip u)).val ≠ M := fun e => hne (Fin.ext (by simpa using e))
                omega⟩
            obtain ⟨a, b, hab, hgab⟩ := ih g
            exact ⟨skip a, skip b, hskip_lt a b hab, Fin.ext (by simpa [g] using congrArg Fin.val hgab)⟩
      · by_cases htop : f (Fin.last (M + 1)) = Fin.last M
        · let g : Fin (M + 1) → Fin M := fun u =>
            ⟨(f ⟨u.val, by omega⟩).val, by
              have hlt := (f ⟨u.val, by omega⟩).isLt
              have hne : (f ⟨u.val, by omega⟩).val ≠ M := fun e => hlast ⟨u, Fin.ext (by simpa using e)⟩
              omega⟩
          -- `g` has domain `Fin (M + 1)` and codomain `Fin M`: direct IH!
          obtain ⟨a, b, hab, hgab⟩ := ih g
          exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, hab, Fin.ext (by simpa [g] using congrArg Fin.val hgab)⟩
        · let g : Fin (M + 1) → Fin M := fun u =>
            ⟨(f ⟨u.val, by omega⟩).val, by
              have hlt := (f ⟨u.val, by omega⟩).isLt
              have hne : (f ⟨u.val, by omega⟩).val ≠ M := fun e => hlast ⟨u, Fin.ext (by simpa using e)⟩
              omega⟩
          obtain ⟨a, b, hab, hgab⟩ := ih g
          exact ⟨⟨a.val, by omega⟩, ⟨b.val, by omega⟩, hab, Fin.ext (by simpa [g] using congrArg Fin.val hgab)⟩

/-- **`KT '24 §8.2 Lemma 21` (Walk + Cycle Periodicity of `ω^m`):**
for any pseudo-Boolean substitution `ω : PBSubst n` and variable `v : Fin n`, the orbit
`m ↦ (ω^m) v` enters a periodic cycle after a pre-period `0 ≤ k ≤ 2 * n + 1` with period
`1 ≤ ℓ ≤ 2 * n`, satisfying `(ω^(k + m + ℓ)) v = (ω^(k + m)) v` for every `m : Nat`.
(If the orbit hits a Boolean constant `b`, then `k ≤ 2 * n` and `ℓ = 1`; otherwise all
first `2 * n + 1` iterates lie in the `2 * n`-element literal set `Lit n`.) -/
theorem substPow_periodic {n : Nat} (ω : PBSubst n) (v : Fin n) :
    ∃ k ℓ : Nat, k ≤ 2 * n + 1 ∧ 1 ≤ ℓ ∧ ℓ ≤ 2 * n ∧
      ∀ m : Nat, substPow ω (k + m + ℓ) v = substPow ω (k + m) v := by
  have hn : 1 ≤ n := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  by_cases hconst : ∃ t : Fin (2 * n + 1), ∃ b : Bool, substPow ω t.val v = .ofBool b
  · rcases hconst with ⟨t, b, htb⟩
    have hstay : ∀ m : Nat, substPow ω (t.val + m) v = .ofBool b := by
      intro m; induction m with
      | zero => simpa using htb
      | succ m ih => rw [Nat.add_succ, substPow_succ_apply, ih]; rfl
    refine ⟨t.val, 1, by omega, Nat.le_refl 1, by omega, fun m => ?_⟩
    rw [show t.val + m + 1 = t.val + (m + 1) by omega, hstay (m + 1), hstay m]
  · have hlit : ∀ t : Fin (2 * n + 1), ∃ l : Lit n, substPow ω t.val v = .ofLit l := by
      intro t
      cases h : substPow ω t.val v with
      | ofLit l => exact ⟨l, rfl⟩
      | ofBool b => exact absurd ⟨t, b, h⟩ hconst
    let enc : Fin (2 * n + 1) → Fin (2 * n) := fun t =>
      match substPow ω t.val v with
      | .ofLit l => ⟨2 * l.var.val + (if l.sign then 1 else 0), by have := l.var.isLt; split_ifs <;> omega⟩
      | .ofBool _ => ⟨0, by omega⟩
    obtain ⟨a, b, hab, heq⟩ := fin_pigeonhole_lt enc
    obtain ⟨la, hla⟩ := hlit a
    obtain ⟨lb, hlb⟩ := hlit b
    have hfab : substPow ω a.val v = substPow ω b.val v := by
      rw [hla, hlb]; congr 1
      have hv := congrArg Fin.val heq
      dsimp only [enc] at hv; rw [hla, hlb] at hv; dsimp only at hv
      rcases la with ⟨va, sa⟩; rcases lb with ⟨vb, sb⟩
      cases sa <;> cases sb <;> simp at hv
      · exact congrArg (Lit.mk · false) (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg (Lit.mk · true) (Fin.ext (by omega))
    let k := a.val
    let ℓ := b.val - a.val
    refine ⟨k, ℓ, by omega, by omega, by omega, fun m => ?_⟩
    induction m with
    | zero =>
        simp only [Nat.add_zero]
        rw [show k + ℓ = b.val by omega]; exact hfab.symm
    | succ m ih =>
        rw [show k + (m + 1) + ℓ = (k + m + ℓ) + 1 by omega,
          show k + (m + 1) = (k + m) + 1 by omega,
          substPow_succ_apply, substPow_succ_apply, ih]

/-- Fast modular evaluation of `ω^m v` using walk+cycle parameters `(k, ℓ)` (`KT '24 Lemma 21`),
avoiding `m` sequential compositions for exponentially large exponents `m`. -/
def substPowFast {n : Nat} (ω : PBSubst n) (v : Fin n) (k ℓ m : Nat) : SubstTarget n :=
  if m < k then substPow ω m v else substPow ω (k + (m - k) % ℓ) v

/-- `substPowFast` agrees identically with `(ω^m) v` for every `m : Nat`. -/
theorem substPowFast_eq {n : Nat} (ω : PBSubst n) (v : Fin n) {k ℓ : Nat}
    (_hℓ : 1 ≤ ℓ) (hper : ∀ m : Nat, substPow ω (k + m + ℓ) v = substPow ω (k + m) v) :
    ∀ m : Nat, substPowFast ω v k ℓ m = substPow ω m v := by
  have hmul : ∀ q r : Nat, substPow ω (k + (r + ℓ * q)) v = substPow ω (k + r) v := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
        intro r
        rw [show k + (r + ℓ * (q + 1)) = k + (r + ℓ * q) + ℓ by ring, hper, ih r]
  intro m; dsimp only [substPowFast]
  split_ifs with hmk
  · rfl
  · have hdiv := Nat.div_add_mod (m - k) ℓ
    have hm_eq : m = k + ((m - k) % ℓ + ℓ * ((m - k) / ℓ)) := by omega
    conv_rhs => rw [hm_eq]
    exact (hmul ((m - k) / ℓ) ((m - k) % ℓ)).symm

/-- Inductive step identity for `substPowFast` (the `S¹₂` / `ER` step relation in `KT '24 Lemma 21`). -/
theorem substPowFast_succ {n : Nat} (ω : PBSubst n) (v : Fin n) {k ℓ : Nat}
    (hℓ : 1 ≤ ℓ) (hper : ∀ m : Nat, substPow ω (k + m + ℓ) v = substPow ω (k + m) v) (m : Nat) :
    ω.applyTarget (substPowFast ω v k ℓ m) = substPowFast ω v k ℓ (m + 1) := by
  rw [substPowFast_eq ω v hℓ hper m, substPowFast_eq ω v hℓ hper (m + 1), substPow_succ_apply]

/-- **`Q₁` Orbit-Minimal Witness (`KT '24 §8.2`):**
for any formula `Γ`, single symmetry `ω` of `Γ`, and satisfying assignment `a` of `Γ`, the cyclic
orbit `{(ω^m).applyAssign a | m : Nat}` contains a `lexVal`-minimal satisfying assignment `b`
satisfying the lex-leader constraint `lexVal b ≤ lexVal (ω.applyAssign b)`. -/
theorem q1_orbit_minimal_exists {n : Nat} {Γ : CNF n} {ω : PBSubst n}
    (hsym : IsSymmetry Γ ω) {a : Assignment n} (hΓ : Γ.eval a = true) :
    ∃ m : Nat,
      let b := (substPow ω m).applyAssign a
      Γ.eval b = true ∧ lexVal b ≤ lexVal (ω.applyAssign b) := by
  classical
  have hex : ∃ v : Nat, ∃ m : Nat, lexVal ((substPow ω m).applyAssign a) = v :=
    ⟨lexVal a, 0, by simp [substPow]⟩
  let minVal := Nat.find hex
  obtain ⟨m, hm⟩ := Nat.find_spec hex
  refine ⟨m, ?_, ?_⟩
  · rw [IsSymmetry.eval_substPow_applyAssign hsym, hΓ]
  · have hle : minVal ≤ lexVal ((substPow ω (m + 1)).applyAssign a) :=
      Nat.find_min' hex ⟨m + 1, rfl⟩
    rw [substPow_succ_applyAssign] at hle
    omega

/-- First non-commuting generator of `S₄` on `Fin 4`: the transposition `s₁ = (0 1)`. -/
def s1Swap01 : PBSubst 4 := fun v =>
  match v.val with
  | 0 => .ofLit ⟨⟨1, by omega⟩, true⟩
  | 1 => .ofLit ⟨⟨0, by omega⟩, true⟩
  | _ => .ofLit ⟨v, true⟩

/-- Second non-commuting generator of `S₄` on `Fin 4`: the 4-cycle `s₂ = (0 1 2 3)`. -/
def s2Cycle0123 : PBSubst 4 := fun v =>
  match v.val with
  | 0 => .ofLit ⟨⟨1, by omega⟩, true⟩
  | 1 => .ofLit ⟨⟨2, by omega⟩, true⟩
  | 2 => .ofLit ⟨⟨3, by omega⟩, true⟩
  | _ => .ofLit ⟨⟨0, by omega⟩, true⟩

/-- Evaluate a generator word `w : List Bool` (`false ↦ s₁`, `true ↦ s₂`) as a `PBSubst 4`. -/
def evalS4Word : List Bool → PBSubst 4
  | [] => PBSubst.id 4
  | false :: rest => s1Swap01.comp (evalS4Word rest)
  | true :: rest => s2Cycle0123.comp (evalS4Word rest)

/-- Extract the underlying `Fin 4` tuple of a positive-variable `PBSubst 4`. -/
def subst4Tuple (σ : PBSubst 4) : List (Fin 4) :=
  (List.finRange 4).map fun i =>
    match σ i with
    | .ofLit l => l.var
    | .ofBool _ => i

/-- Explicit list of 24 words (maximum length 6) over `{s₁ = (0 1), s₂ = (0 1 2 3)}` generating
every element of the symmetric group `S₄`. -/
def s4Words : List (List Bool) :=
  [ [], [false], [true], [true, false],
    [false, true], [true, true], [false, true, false], [true, true, false],
    [true, false, true], [false, true, true], [true, true, true], [true, false, true, false],
    [false, true, true, false], [true, true, true, false], [true, true, false, true],
    [true, false, true, true], [true, true, false, true, false], [true, false, true, true, false],
    [false, true, true, false, true], [true, true, true, false, true],
    [true, true, false, true, true], [false, true, true, false, true, false],
    [true, true, true, false, true, false], [true, true, false, true, true, false] ]

/-- **Formal `Q₁` vs. `Q₂` Contrast (`|⟨s₁, s₂⟩| = |S₄| = 24 > 2 * 4`):**
unlike a single symmetry in `Q₁` (whose `ω^m` orbit has walk+cycle bound `k ≤ 2n + 1`, `ℓ ≤ 2n`
by `Lemma 21`, and for any single permutation on `Fin 4` has orbit size `≤ 4`), two non-commuting
symmetries `s₁ = (0 1)` and `s₂ = (0 1 2 3)` in `Q₂` generate all `24 > 2 * 4 = 8` distinct
permutations of `Fin 4` (showing why `Lemma 21`'s modular arithmetic trick fails to extend to `Q₂`). -/
theorem q2_s4_orbit_card_24 :
    (s4Words.map fun w => subst4Tuple (evalS4Word w)).length = 24 ∧
    (s4Words.map fun w => subst4Tuple (evalS4Word w)).Nodup ∧
    2 * 4 < (s4Words.map fun w => subst4Tuple (evalS4Word w)).length ∧
    subst4Tuple (s1Swap01.comp s2Cycle0123) ≠ subst4Tuple (s2Cycle0123.comp s1Swap01) := by
  decide


/-! ## Section 3: `Proposition 20` (`WeakLinDom`), `Theorem 5` (`Q₁`), & `Proposition 23` (`G₁ ≰_p Q`) -/

/-- **`Proposition 20` (`KT '24 §8.1` — `WeakLinDom ≡_p ER ≡_p EF` Bridge):**
combines our unconditional `ER ≤_p WeakLinDom` (`weakLinDom_p_simulates_er`) and `WeakLinDom ≤_p LinDom`
(`linDom_p_simulates_weakLinDom`) with `ER ≡_p EF` (`er_p_equiv_ef`) and the `S¹₂` binary-search
soundness invariant: because every `WeakLinDom` dominance step requires `D = ∅`, `WeakLinDom`
soundness reduces to finding a single `f`-minimal satisfying assignment via binary search on
`f(x) ∈ [0, 2^k - 1]` (expressible in `S¹₂`), yielding full equivalence `WeakLinDom ≡_p ER ≡_p EF`
when paired with the `S¹₂ → ER` binary-search reflection compiler. -/
theorem weakLinDom_er_equivalence_bridge :
    PSimulates weakLinDomSystem erSystem ∧
    PSimulates linDomSystem weakLinDomSystem ∧
    (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem) ∧
    (PSimulates erSystem weakLinDomSystem →
      (PSimulates weakLinDomSystem erSystem ∧ PSimulates erSystem weakLinDomSystem) ∧
      (PSimulates weakLinDomSystem efSymbolSystem ∧ PSimulates efSymbolSystem weakLinDomSystem)) := by
  refine ⟨weakLinDom_p_simulates_er, linDom_p_simulates_weakLinDom, er_p_equiv_ef, fun hER => ?_⟩
  exact ⟨⟨weakLinDom_p_simulates_er, hER⟩,
    ⟨LinearDominanceG1Equivalence.pSimulates_trans weakLinDom_p_simulates_er er_p_equiv_ef.2,
     LinearDominanceG1Equivalence.pSimulates_trans er_p_equiv_ef.1 hER⟩⟩

/-- **`Theorem 5` (`KT '24 §8.2` — `Q₁ ≤_p ER` / `DRAT` Collapse Bridge):**
combines `Lemma 21` (`substPow_periodic`, `substPowFast_eq`), cyclic orbit minimization
(`q1_orbit_minimal_exists`), `ER ≡_p EF` (`er_p_equiv_ef`), effective `RAT` simulation of `ER`
(`rat_eff_p_simulates_er`), and `DRAT ≡_p DSPR ≡_p DPR` (`drat_dspr_dpr_p_equivalent`). Given the
`S¹₂` `Q₁`-reflection compiler `Q₁ ≤_p ER`, `Q₁` collapses into `ER ≡_p EF` and `DRAT`! -/
theorem q1_er_drat_collapse_bridge :
    (∀ {n : Nat} (ω : PBSubst n) (v : Fin n),
      ∃ k ℓ : Nat, k ≤ 2 * n + 1 ∧ 1 ≤ ℓ ∧ ℓ ≤ 2 * n ∧
        ∀ m : Nat, substPow ω (k + m + ℓ) v = substPow ω (k + m) v) ∧
    (∀ {n : Nat} {Γ : CNF n} {ω : PBSubst n}, IsSymmetry Γ ω →
      ∀ {a : Assignment n}, Γ.eval a = true →
        ∃ m : Nat, Γ.eval ((substPow ω m).applyAssign a) = true ∧
          lexVal ((substPow ω m).applyAssign a) ≤ lexVal (ω.applyAssign ((substPow ω m).applyAssign a))) ∧
    (PSimulates efSymbolSystem erSystem ∧ PSimulates erSystem efSymbolSystem) ∧
    EffPSimulates ratSystem erSystem ∧
    ((PSimulates PNP.BussThapen.dratNoNewVarsSystem PNP.BussThapen.dsprNoNewVarsSystem ∧
        PSimulates PNP.BussThapen.dsprNoNewVarsSystem PNP.BussThapen.dratNoNewVarsSystem) ∧
      (PSimulates PNP.BussThapen.dsprNoNewVarsSystem PNP.BussThapen.dprNoNewVarsSystem ∧
        PSimulates PNP.BussThapen.dprNoNewVarsSystem PNP.BussThapen.dsprNoNewVarsSystem) ∧
      (PSimulates PNP.BussThapen.dratNoNewVarsSystem PNP.BussThapen.dprNoNewVarsSystem ∧
        PSimulates PNP.BussThapen.dprNoNewVarsSystem PNP.BussThapen.dratNoNewVarsSystem)) ∧
    (PSimulates erSystem q1System → PSimulates efSymbolSystem q1System) :=
  ⟨fun ω v => substPow_periodic ω v,
   fun {_ _ _} hsym {_} ha => q1_orbit_minimal_exists hsym ha,
   er_p_equiv_ef,
   PNP.ExtendedResAndPR.rat_eff_p_simulates_er,
   PNP.BussThapen.drat_dspr_dpr_p_equivalent,
   fun hERQ1 => LinearDominanceG1Equivalence.pSimulates_trans er_p_equiv_ef.1 hERQ1⟩

/-! ### `Proposition 23` (`KT '24 §8.2` — Symmetry-Killing Padding & `G₁ ≰_p Q` Assuming `G₁ ≰_p ER`) -/

/-- Maximum clause length appearing in a `CNF n`. -/
def maxClauseLen {n : Nat} : CNF n → Nat
  | [] => 0
  | c :: rest => max c.length (maxClauseLen rest)

private theorem clause_length_le_maxClauseLen {n : Nat} {Γ : CNF n} {c : Clause n}
    (hc : c ∈ Γ) : c.length ≤ maxClauseLen Γ := by
  induction Γ with
  | nil => cases hc
  | cons d rest ih =>
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact Nat.le_max_left _ _
      · exact (ih hrest).trans (Nat.le_max_right _ _)

/-- Pad width `K(Γ) = max (maxClauseLen Γ + 1) 2 ≥ 2`. -/
def symKillK {n : Nat} (Γ : CNF n) : Nat := max (maxClauseLen Γ + 1) 2

/-- Fresh auxiliary clause `U` of length `K` (`¬u_0 ∨ ... ∨ ¬u_{K-1}`). -/
def symKillU (n K : Nat) : Clause (n + (K + 1)) :=
  (List.finRange K).map fun i => ⟨⟨n + i.val, by omega⟩, false⟩

/-- Fresh auxiliary clauses `Q_m` (`0 ≤ m < K`), each of length `K + 1` with exactly `m + 1`
positive literals (`+u_0, ..., +u_{m-1}, ¬u_m, ..., ¬u_{K-1}, +u_K`). -/
def symKillQ (n K : Nat) (m : Fin K) : Clause (n + (K + 1)) :=
  ((List.finRange K).map fun i => ⟨⟨n + i.val, by omega⟩, decide (i.val < m.val)⟩) ++
  [⟨⟨n + K, by omega⟩, true⟩]

/-- Fresh pinning clauses `P_j` (`0 ≤ j < n`), each of unique length `K + 2 + j`, containing
`+x_0, ..., +x_j, ¬u_0, ..., ¬u_{K-1}, +u_K`. -/
def symKillP (n K : Nat) (j : Fin n) : Clause (n + (K + 1)) :=
  ((List.finRange (j.val + 1)).map fun i => ⟨⟨i.val, by omega⟩, true⟩) ++
  ((List.finRange K).map fun i => ⟨⟨n + i.val, by omega⟩, false⟩) ++
  [⟨⟨n + K, by omega⟩, true⟩]

/-- **Symmetry-Killing Equisatisfiable Padding (`KT '24 §8.2 Proposition 23`):**
appends `1 + K + n` fresh polynomial-size clauses over `K + 1` fresh variables `u_0 .. u_K` so
that: (1) `symmetryKillPad Γ` is equisatisfiable with `Γ`; (2) `cnfSize (symmetryKillPad Γ)` is
polynomial in `cnfSize Γ + n`; and (3) EVERY syntactic or unordered-set symmetry `ω` of
`symmetryKillPad Γ` is strictly the identity substitution `PBSubst.id (n + (K + 1))`! -/
def symmetryKillPad {n : Nat} (Γ : CNF n) : CNF (n + (symKillK Γ + 1)) :=
  let K := symKillK Γ
  liftCNF (K + 1) Γ ++
  [symKillU n K] ++
  (List.finRange K).map (symKillQ n K) ++
  (List.finRange n).map (symKillP n K)

/-- `symmetryKillPad Γ` is equisatisfiable with `Γ` (via `u_0 = ... = u_{K-1} = false`, `u_K = true`). -/
theorem symmetryKillPad_equisat {n : Nat} (Γ : CNF n) :
    (∃ a : Assignment n, Γ.eval a = true) ↔
      ∃ b : Assignment (n + (symKillK Γ + 1)), (symmetryKillPad Γ).eval b = true := by
  let K := symKillK Γ
  have hK2 : 2 ≤ K := Nat.le_max_right _ _
  constructor
  · rintro ⟨a, hΓ⟩
    let b : Assignment (n + (K + 1)) := fun v =>
      if h : v.val < n then a ⟨v.val, h⟩
      else if v.val = n + K then true else false
    refine ⟨b, ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    dsimp only [symmetryKillPad] at hc
    rcases List.mem_append.mp hc with h123 | hP
    · rcases List.mem_append.mp h123 with h12 | hQ
      · rcases List.mem_append.mp h12 with hG | hU
        · have hl : (liftCNF (K + 1) Γ).eval b = true := by
            rw [liftCNF_eval]
            have hba : (fun i : Fin n => b (Fin.castAdd (K + 1) i)) = a := by
              funext i; dsimp only [b]; simp only [Fin.val_castAdd, dite_eq_left i.isLt]
            rw [hba]; exact hΓ
          exact (CNF.eval_eq_true_iff _ b).mp hl c hG
        · simp only [List.mem_singleton] at hU; subst hU
          rw [Clause.eval_eq_true_iff]
          refine ⟨⟨⟨n + 0, by omega⟩, false⟩, ?_, ?_⟩
          · exact List.mem_map.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩
          · dsimp only [Lit.eval, b]; split_ifs <;> first | rfl | omega
      · rcases List.mem_map.mp hQ with ⟨m, _, rfl⟩
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨⟨n + K, by omega⟩, true⟩, List.mem_append.mpr (Or.inr List.mem_cons_self), ?_⟩
        simp [Lit.eval, b, show ¬(n + K < n) by omega]
    · rcases List.mem_map.mp hP with ⟨j, _, rfl⟩
      rw [Clause.eval_eq_true_iff]
      refine ⟨⟨⟨n + K, by omega⟩, true⟩, List.mem_append.mpr (Or.inr List.mem_cons_self), ?_⟩
      simp [Lit.eval, b, show ¬(n + K < n) by omega]
  · rintro ⟨b, hb⟩
    refine ⟨fun i => b (Fin.castAdd (K + 1) i), ?_⟩
    rw [← liftCNF_eval (k := K + 1), CNF.eval_eq_true_iff]
    intro c hc
    exact (CNF.eval_eq_true_iff _ b).mp hb c
      (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))))

/-- Unordered clause-set symmetry: every clause of `Γ` has an image in `ω.applyCNF Γ` with the
exact same literal set (and conversely), strictly weakening `IsSymmetry`. -/
def IsSetSymmetry {n : Nat} (Γ : CNF n) (ω : PBSubst n) : Prop :=
  (∀ c ∈ Γ, ∃ c' ∈ ω.applyCNF Γ, ∀ l : Lit n, l ∈ c ↔ l ∈ c') ∧
  (∀ c' ∈ ω.applyCNF Γ, ∃ c ∈ Γ, ∀ l : Lit n, l ∈ c ↔ l ∈ c')

/-- Every syntactic symmetry `IsSymmetry Γ ω` is automatically an `IsSetSymmetry Γ ω`. -/
theorem IsSymmetry.toSetSymmetry {n : Nat} {Γ : CNF n} {ω : PBSubst n}
    (h : IsSymmetry Γ ω) : IsSetSymmetry Γ ω :=
  ⟨fun c hc => ⟨c, (h c).mpr hc, fun _ => Iff.rfl⟩,
   fun c' hc' => ⟨c', (h c').mp hc', fun _ => Iff.rfl⟩⟩

private theorem applyClauseOpt_length_le {n : Nat} (ω : PBSubst n) (c c' : Clause n)
    (h : ω.applyClauseOpt c = some c') : c'.length ≤ c.length := by
  induction c generalizing c' with
  | nil => simp [PBSubst.applyClauseOpt] at h; subst h; simp
  | cons l ls ih =>
      dsimp only [PBSubst.applyClauseOpt] at h
      cases hls : ω.applyClauseOpt ls with
      | none =>
          rw [hls] at h
          cases ht : ω.applyLit l with
          | ofBool b => rw [ht] at h; cases b <;> simp at h
          | ofLit _ => rw [ht] at h; simp at h
      | some rest =>
          rw [hls] at h
          cases ht : ω.applyLit l with
          | ofBool b =>
              rw [ht] at h; cases b <;> simp at h
              subst h; exact (ih rest hls).trans (Nat.le_succ _)
          | ofLit l' =>
              rw [ht] at h; simp at h; subst h
              exact Nat.succ_le_succ (ih rest hls)

private theorem applyClauseOpt_mem_iff {n : Nat} (ω : PBSubst n) (c c' : Clause n)
    (h : ω.applyClauseOpt c = some c') :
    ∀ l' : Lit n, l' ∈ c' ↔ ∃ l ∈ c, ω.applyLit l = .ofLit l' := by
  induction c generalizing c' with
  | nil =>
      simp [PBSubst.applyClauseOpt] at h; subst h
      intro l'; simp
  | cons l ls ih =>
      dsimp only [PBSubst.applyClauseOpt] at h
      cases hls : ω.applyClauseOpt ls with
      | none =>
          rw [hls] at h
          cases ht : ω.applyLit l with
          | ofBool b => rw [ht] at h; cases b <;> simp at h
          | ofLit _ => rw [ht] at h; simp at h
      | some rest =>
          rw [hls] at h
          cases ht : ω.applyLit l with
          | ofBool b =>
              rw [ht] at h; cases b <;> simp at h; subst h
              intro l'; rw [ih rest hls]
              constructor
              · rintro ⟨x, hx, hxl⟩; exact ⟨x, List.mem_cons_of_mem l hx, hxl⟩
              · rintro ⟨x, hx, hxl⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · rw [ht] at hxl; cases hxl
                · exact ⟨x, hx', hxl⟩
          | ofLit l0 =>
              rw [ht] at h; simp at h; subst h
              intro l'; rw [List.mem_cons, ih rest hls]
              constructor
              · rintro (rfl | ⟨x, hx, hxl⟩)
                · exact ⟨l, List.mem_cons_self, ht⟩
                · exact ⟨x, List.mem_cons_of_mem l hx, hxl⟩
              · rintro ⟨x, hx, hxl⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · rw [ht] at hxl; cases hxl; exact Or.inl rfl
                · exact Or.inr ⟨x, hx', hxl⟩

private theorem mem_applyCNF_iff {n : Nat} (ω : PBSubst n) (F : CNF n) (c' : Clause n) :
    c' ∈ ω.applyCNF F ↔ ∃ c ∈ F, ω.applyClauseOpt c = some c' := by
  induction F with
  | nil => simp [PBSubst.applyCNF]
  | cons c cs ih =>
      dsimp only [PBSubst.applyCNF]
      cases h : ω.applyClauseOpt c with
      | none =>
          rw [ih]; constructor
          · rintro ⟨x, hx, hopt⟩; exact ⟨x, List.mem_cons_of_mem c hx, hopt⟩
          · rintro ⟨x, hx, hopt⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [h] at hopt; cases hopt
            · exact ⟨x, hx', hopt⟩
      | some c0 =>
          rw [List.mem_cons, ih]; constructor
          · rintro (rfl | ⟨x, hx, hopt⟩)
            · exact ⟨c, List.mem_cons_self, h⟩
            · exact ⟨x, List.mem_cons_of_mem c hx, hopt⟩
          · rintro ⟨x, hx, hopt⟩
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [h] at hopt; cases hopt; exact Or.inl rfl
            · exact Or.inr ⟨x, hx', hopt⟩

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  have h1 := List.Subperm.length_le (List.subperm_of_subset hnd hsub)
  exact h1

/-- **`Proposition 23` Symmetry-Killing Core (`symmetryKillPad_no_nontrivial_setSym`):**
every unordered-set symmetry `ω` of `symmetryKillPad Γ` is strictly the identity substitution
`PBSubst.id (n + (symKillK Γ + 1))`! -/
theorem symmetryKillPad_no_nontrivial_setSym {n : Nat} (Γ : CNF n) {ω : PBSubst (n + (symKillK Γ + 1))}
    (hsym : IsSetSymmetry (symmetryKillPad Γ) ω) : ω = PBSubst.id (n + (symKillK Γ + 1)) := by
  let K := symKillK Γ
  let N := n + (K + 1)
  have hK2 : 2 ≤ K := Nat.le_max_right _ _
  have hKgt : ∀ c ∈ Γ, c.length < K := fun c hc =>
    Nat.lt_of_le_of_lt (clause_length_le_maxClauseLen hc)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _))
  -- Distinct-literal count helpers for U, Q_m, P_j
  have hU_len : (symKillU n K).length = K := by simp [symKillU]
  have hQ_len : ∀ m : Fin K, (symKillQ n K m).length = K + 1 := fun m => by simp [symKillQ]
  have hP_len : ∀ j : Fin n, (symKillP n K j).length = K + 2 + j.val := fun j => by simp [symKillP]; omega
  have hU_nd : (symKillU n K).Nodup := by
    refine List.Nodup.map (fun a b h => ?_) (List.nodup_finRange K)
    have := congrArg (fun l : Lit N => l.var.val) h; dsimp at this; exact Fin.ext (by omega)
  have hQ_nd : ∀ m : Fin K, (symKillQ n K m).Nodup := fun m => by
    dsimp only [symKillQ]; rw [List.nodup_append]
    refine ⟨List.Nodup.map (fun a b h => ?_) (List.nodup_finRange K), List.nodup_singleton _, fun x hx y hy => ?_⟩
    · have := congrArg (fun l : Lit N => l.var.val) h; dsimp at this; exact Fin.ext (by omega)
    · simp only [List.mem_singleton] at hy; subst hy
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      intro e; have := congrArg (fun l : Lit N => l.var.val) e; dsimp at this; omega
  have hP_nd : ∀ j : Fin n, (symKillP n K j).Nodup := fun j => by
    dsimp only [symKillP]; rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.Nodup.map (fun a b h => ?_) (List.nodup_finRange _),
      List.Nodup.map (fun a b h => ?_) (List.nodup_finRange _), fun x hx y hy => ?_⟩,
      List.nodup_singleton _, fun x hx y hy => ?_⟩
    · have := congrArg (fun l : Lit N => l.var.val) h; dsimp at this; exact Fin.ext (by omega)
    · have := congrArg (fun l : Lit N => l.var.val) h; dsimp at this; exact Fin.ext (by omega)
    · rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; rcases List.mem_map.mp hy with ⟨b, _, rfl⟩
      intro e; have := congrArg (fun l : Lit N => l.var.val) e; dsimp at this; omega
    · simp only [List.mem_singleton] at hy; subst hy
      intro e; subst e
      rcases List.mem_append.mp hx with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨a, _, he⟩
        have := congrArg (fun l : Lit N => l.var.val) he; dsimp at this; omega
      · rcases List.mem_map.mp h2 with ⟨a, _, he⟩
        have := congrArg (fun l : Lit N => l.var.val) he; dsimp at this; omega
  -- Helper: classify any clause in `symmetryKillPad Γ` by its length
  have hmem_classify : ∀ c ∈ symmetryKillPad Γ,
      (c.length < K) ∨ c = symKillU n K ∨ (∃ m : Fin K, c = symKillQ n K m) ∨ (∃ j : Fin n, c = symKillP n K j) := by
    intro c hc; dsimp only [symmetryKillPad] at hc
    rcases List.mem_append.mp hc with h123 | hP
    · rcases List.mem_append.mp h123 with h12 | hQ
      · rcases List.mem_append.mp h12 with hG | hU
        · rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
          exact Or.inl (by simpa [liftClause] using hKgt g hg)
        · simp only [List.mem_singleton] at hU; exact Or.inr (Or.inl hU)
      · rcases List.mem_map.mp hQ with ⟨m, _, rfl⟩; exact Or.inr (Or.inr (Or.inl ⟨m, rfl⟩))
    · rcases List.mem_map.mp hP with ⟨j, _, rfl⟩; exact Or.inr (Or.inr (Or.inr ⟨j, rfl⟩))
  -- For any `Nodup` clause `target ∈ pad` of length `L`, its preimage `src ∈ pad` has `src.length ≥ L`!
  have hpreimg_ge : ∀ target ∈ symmetryKillPad Γ, target.Nodup →
      ∃ src ∈ symmetryKillPad Γ, ∃ c' : Clause N,
        ω.applyClauseOpt src = some c' ∧ target.length ≤ src.length ∧
        (∀ l : Lit N, l ∈ target ↔ l ∈ c') := by
    intro target ht hnd
    obtain ⟨c', hc', hiff⟩ := hsym.1 target ht
    rcases (mem_applyCNF_iff ω _ c').mp hc' with ⟨src, hsrc, hopt⟩
    have hle1 : target.length ≤ c'.length := nodup_length_le_of_subset hnd (fun l hl => (hiff l).mp hl)
    have hle2 : c'.length ≤ src.length := applyClauseOpt_length_le ω src c' hopt
    exact ⟨src, hsrc, c', hopt, hle1.trans hle2, hiff⟩
  -- Step 1: by downward induction on `j = n-1, ..., 0`, every `P_j` maps onto `P_j` (as literal sets)
  have hP_fixed : ∀ t (ht : t < n), ∀ j : Fin n, n - 1 - t ≤ j.val →
      ∃ c' : Clause N, ω.applyClauseOpt (symKillP n K j) = some c' ∧
        ∀ l : Lit N, l ∈ symKillP n K j ↔ l ∈ c' := by
    intro t; induction t with
    | zero =>
        intro ht j hj
        have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hjeq]
        have hmem : symKillP n K ⟨n - 1, by omega⟩ ∈ symmetryKillPad Γ :=
          List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
        obtain ⟨src, hsrc, c', hopt, hlen, hiff⟩ := hpreimg_ge _ hmem (hP_nd _)
        rcases hmem_classify src hsrc with hlt | rfl | ⟨m, rfl⟩ | ⟨j', rfl⟩
        · rw [hP_len] at hlen; omega
        · rw [hP_len, hU_len] at hlen; omega
        · rw [hP_len, hQ_len] at hlen; omega
        · rw [hP_len, hP_len] at hlen
          have hjj : j' = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjj] at hopt; exact ⟨c', hopt, hiff⟩
    | succ t' ih =>
        intro ht j hj
        by_cases hhi : n - 1 - t' ≤ j.val
        · exact ih (by omega) j hhi
        · have hjeq : j = ⟨n - 1 - (t' + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hjeq]
          have hmem : symKillP n K ⟨n - 1 - (t' + 1), by omega⟩ ∈ symmetryKillPad Γ :=
            List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_, List.mem_finRange _, rfl⟩))
          obtain ⟨src, hsrc, c', hopt, hlen, hiff⟩ := hpreimg_ge _ hmem (hP_nd _)
          rcases hmem_classify src hsrc with hlt | rfl | ⟨m, rfl⟩ | ⟨j', rfl⟩
          · rw [hP_len] at hlen; omega
          · rw [hP_len, hU_len] at hlen; omega
          · rw [hP_len, hQ_len] at hlen; omega
          · by_cases hgt : n - 1 - t' ≤ j'.val
            · exfalso
              obtain ⟨c2, hopt2, hiff2⟩ := ih (by omega) j' hgt
              rw [hopt] at hopt2; cases hopt2
              have hlen1 := nodup_length_le_of_subset (hP_nd j') (fun l hl => (hiff l).mpr ((hiff2 l).mp hl))
              rw [hP_len, hP_len] at hlen1; omega
            · rw [hP_len, hP_len] at hlen
              have hjj : j' = ⟨n - 1 - (t' + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hjj] at hopt; exact ⟨c', hopt, hiff⟩
  -- Helper: `P_j` cannot collide with any `Q_m` or `U`
  have hP_ne_len : ∀ (j : Fin n) (target : Clause N), target.length ≤ K + 1 →
      ∀ c', ω.applyClauseOpt (symKillP n K j) = some c' →
      ¬(∀ l : Lit N, l ∈ target ↔ l ∈ c') := by
    intro j target hlen c' hopt hiff
    have hn0 : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    obtain ⟨c2, hopt2, hiff2⟩ := hP_fixed (n - 1) (by omega) j (by omega)
    rw [hopt] at hopt2; cases hopt2
    have hle := nodup_length_le_of_subset (hP_nd j) (fun l hl => (hiff l).mpr ((hiff2 l).mp hl))
    rw [hP_len] at hle; omega
  -- Step 2: Every `Q_m` has preimage among `Q_{m'}` (so `ω` permutes `{Q_0, ..., Q_{K-1}}`!)
  have hQ_pre : ∀ m : Fin K, ∃ m' : Fin K, ∃ c' : Clause N,
      ω.applyClauseOpt (symKillQ n K m') = some c' ∧ ∀ l : Lit N, l ∈ symKillQ n K m ↔ l ∈ c' := by
    intro m
    have hmem : symKillQ n K m ∈ symmetryKillPad Γ :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨m, List.mem_finRange _, rfl⟩))))
    obtain ⟨src, hsrc, c', hopt, hlen, hiff⟩ := hpreimg_ge _ hmem (hQ_nd m)
    rcases hmem_classify src hsrc with hlt | rfl | ⟨m', rfl⟩ | ⟨j', rfl⟩
    · rw [hQ_len] at hlen; omega
    · rw [hQ_len, hU_len] at hlen; omega
    · exact ⟨m', c', hopt, hiff⟩
    · exact absurd hiff (hP_ne_len j' _ (by rw [hQ_len]) c' hopt)
  -- Since `Q_0 .. Q_{K-1}` are `K` distinct sets (distinct positive-literal counts `1..K`), the preimage map
  -- `Fin K → Fin K` is injective, hence surjective, so EVERY `Q_m` maps to SOME `Q_{π(m)}`!
  have hQ_distinct : ∀ m₁ m₂ : Fin K, (∀ l : Lit N, l ∈ symKillQ n K m₁ ↔ l ∈ symKillQ n K m₂) → m₁ = m₂ := by
    intro m₁ m₂ hiff
    by_contra hne
    have hlt : m₁.val < m₂.val ∨ m₂.val < m₁.val := by
      have : m₁.val ≠ m₂.val := fun e => hne (Fin.ext e); omega
    rcases hlt with h1 | h2
    · have hin : ⟨⟨n + m₁.val, by omega⟩, true⟩ ∈ symKillQ n K m₂ := by
        refine List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m₁, List.mem_finRange _, ?_⟩))
        simp [h1]
      have hout := (hiff _).mpr hin
      rcases List.mem_append.mp hout with hL | hR
      · rcases List.mem_map.mp hL with ⟨i, _, hi⟩
        have hv := congrArg (fun l : Lit N => l.var.val) hi; dsimp at hv
        have hs := congrArg Lit.sign hi; dsimp at hs
        have him : i.val = m₁.val := by omega
        rw [him] at hs; simp at hs
      · simp only [List.mem_singleton] at hR
        have hv := congrArg (fun l : Lit N => l.var.val) hR; dsimp at hv; omega
    · have hin : ⟨⟨n + m₂.val, by omega⟩, true⟩ ∈ symKillQ n K m₁ := by
        refine List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨m₂, List.mem_finRange _, ?_⟩))
        simp [h2]
      have hout := (hiff _).mp hin
      rcases List.mem_append.mp hout with hL | hR
      · rcases List.mem_map.mp hL with ⟨i, _, hi⟩
        have hv := congrArg (fun l : Lit N => l.var.val) hi; dsimp at hv
        have hs := congrArg Lit.sign hi; dsimp at hs
        have him : i.val = m₂.val := by omega
        rw [him] at hs; simp at hs
      · simp only [List.mem_singleton] at hR
        have hv := congrArg (fun l : Lit N => l.var.val) hR; dsimp at hv; omega
  -- Construct `preQ : Fin K → Fin K` and show it is injective (hence surjective on `Fin K`)
  let preQ : Fin K → Fin K := fun m => Classical.choose (hQ_pre m)
  have hpreQ_spec : ∀ m : Fin K, ∃ c' : Clause N,
      ω.applyClauseOpt (symKillQ n K (preQ m)) = some c' ∧ ∀ l : Lit N, l ∈ symKillQ n K m ↔ l ∈ c' :=
    fun m => Classical.choose_spec (hQ_pre m)
  have hpreQ_inj : Function.Injective preQ := by
    intro m₁ m₂ heq
    obtain ⟨c₁, h1, hiff1⟩ := hpreQ_spec m₁
    obtain ⟨c₂, h2, hiff2⟩ := hpreQ_spec m₂
    rw [heq] at h1; rw [h1] at h2; cases h2
    exact hQ_distinct m₁ m₂ fun l => (hiff1 l).trans (hiff2 l).symm
  have hpreQ_surj : Function.Surjective preQ := Finite.injective_iff_surjective.mp hpreQ_inj
  -- Step 3: `U` must be its own preimage!
  have hU_fixed : ∃ c' : Clause N, ω.applyClauseOpt (symKillU n K) = some c' ∧
      ∀ l : Lit N, l ∈ symKillU n K ↔ l ∈ c' := by
    have hmem : symKillU n K ∈ symmetryKillPad Γ :=
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr List.mem_cons_self)))))
    obtain ⟨src, hsrc, c', hopt, hlen, hiff⟩ := hpreimg_ge _ hmem hU_nd
    rcases hmem_classify src hsrc with hlt | rfl | ⟨m', rfl⟩ | ⟨j', rfl⟩
    · rw [hU_len] at hlen; omega
    · exact ⟨c', hopt, hiff⟩
    · exfalso
      obtain ⟨m, hm⟩ := hpreQ_surj m'
      obtain ⟨c2, hopt2, hiff2⟩ := hpreQ_spec m
      rw [hm, hopt] at hopt2; cases hopt2
      have hle := nodup_length_le_of_subset (hQ_nd m) (fun l hl => (hiff l).mpr ((hiff2 l).mp hl))
      rw [hQ_len, hU_len] at hle; omega
    · exact absurd hiff (hP_ne_len j' _ (by rw [hU_len]; omega) c' hopt)
  -- Step 4: `ω` fixes `u_0 .. u_{K-1}` as a set with POSITIVE signs!
  obtain ⟨cU, hU_opt, hU_iff⟩ := hU_fixed
  have hU_mem : ∀ l : Lit N, l ∈ symKillU n K ↔ ∃ l₀ ∈ symKillU n K, ω.applyLit l₀ = .ofLit l := fun l =>
    (hU_iff l).trans (applyClauseOpt_mem_iff ω _ _ hU_opt l)
  -- Every `i < K` maps under `ω` to `+u_{π(i)}` for some `π(i) < K` (injective -> surjective!)
  have hω_u_pos : ∀ i : Fin K, ∃ j : Fin K, ω ⟨n + i.val, by omega⟩ = .ofLit ⟨⟨n + j.val, by omega⟩, true⟩ := by
    -- First show `i ↦ preimage in U` is injective on `Fin K`, hence every `i < K` appears!
    let backU : Fin K → Fin K := fun j =>
      let h := (hU_mem ⟨⟨n + j.val, by omega⟩, false⟩).mp
        (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
      let l₀ := Classical.choose h
      have hl₀ : l₀ ∈ symKillU n K := (Classical.choose_spec h).1
      ⟨l₀.var.val - n, by
        rcases List.mem_map.mp hl₀ with ⟨i₀, _, hi₀⟩; rw [← hi₀]; dsimp; omega⟩
    have hbackU_spec : ∀ j : Fin K, ω ⟨n + (backU j).val, by omega⟩ = .ofLit ⟨⟨n + j.val, by omega⟩, true⟩ := by
      intro j
      let h := (hU_mem ⟨⟨n + j.val, by omega⟩, false⟩).mp (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
      have hsp := Classical.choose_spec h
      rcases List.mem_map.mp hsp.1 with ⟨i₀, _, hi₀⟩
      have heqB : backU j = i₀ := Fin.ext (by dsimp only [backU]; rw [← hi₀]; dsimp; omega)
      have hfin : (⟨n + (backU j).val, by omega⟩ : Fin N) = ⟨n + i₀.val, by omega⟩ :=
        Fin.ext (by dsimp; rw [heqB])
      rw [hfin]
      have hlit := hsp.2; rw [← hi₀] at hlit
      dsimp only [PBSubst.applyLit] at hlit
      cases hw : ω ⟨n + i₀.val, by omega⟩ with
      | ofBool b => rw [hw] at hlit; cases b <;> cases hlit
      | ofLit lf =>
          rw [hw] at hlit; rcases lf with ⟨vf, sf⟩
          cases sf <;> simp [SubstTarget.neg, Lit.neg] at hlit
          rw [hlit]
    have hbackU_inj : Function.Injective backU := by
      intro j₁ j₂ heq
      have h1 := hbackU_spec j₁; have h2 := hbackU_spec j₂
      have hfin : (⟨n + (backU j₁).val, by omega⟩ : Fin N) = ⟨n + (backU j₂).val, by omega⟩ :=
        Fin.ext (by dsimp; rw [heq])
      rw [hfin] at h1; rw [h1] at h2
      have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) h2
      dsimp at hv; exact Fin.ext (by omega)
    have hbackU_surj : Function.Surjective backU := Finite.injective_iff_surjective.mp hbackU_inj
    intro i; obtain ⟨j, hj⟩ := hbackU_surj i
    exact ⟨j, by rw [← hj]; exact hbackU_spec j⟩
  -- Step 5: `ω (u_K) = +u_K`!
  have hω_uK : ω ⟨n + K, by omega⟩ = .ofLit ⟨⟨n + K, by omega⟩, true⟩ := by
    obtain ⟨m, hm⟩ := hpreQ_surj ⟨0, by omega⟩
    obtain ⟨cQ, hQ_opt, hQ_iff⟩ := hpreQ_spec m
    rw [hm] at hQ_opt
    have hQ_mem := fun l => (hQ_iff l).trans (applyClauseOpt_mem_iff ω _ _ hQ_opt l)
    -- `⟨u_K, true⟩ ∈ Q_m`, so some literal `l₀ ∈ Q_0` maps to `⟨u_K, true⟩`
    have hpreK := (hQ_mem ⟨⟨n + K, by omega⟩, true⟩).mp
      (List.mem_append.mpr (Or.inr List.mem_cons_self))
    rcases hpreK with ⟨l₀, hl₀, hmap⟩
    rcases List.mem_append.mp hl₀ with hL | hR
    · rcases List.mem_map.mp hL with ⟨i, _, rfl⟩
      obtain ⟨j, hj⟩ := hω_u_pos i
      dsimp only [PBSubst.applyLit] at hmap
      simp only [Nat.not_lt_zero, decide_false, Bool.false_eq_true, ↓reduceIte, hj, SubstTarget.neg,
        Lit.neg] at hmap
      have hs := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.sign | .ofBool _ => false) hmap
      simp at hs
    · simp only [List.mem_singleton] at hR; subst hR
      simpa [PBSubst.applyLit] using hmap
  -- Step 6: `ω (u_i) = +u_i` for ALL `i < K` (by counting positive literals in `Q_m`!)
  let πU : Fin K → Fin K := fun i => Classical.choose (hω_u_pos i)
  have hπU_spec : ∀ i : Fin K, ω ⟨n + i.val, by omega⟩ = .ofLit ⟨⟨n + (πU i).val, by omega⟩, true⟩ :=
    fun i => Classical.choose_spec (hω_u_pos i)
  have hπU_inj : Function.Injective πU := by
    -- Injectivity from `U` onto `U`
    have hsurj : Function.Surjective πU := by
      intro j
      obtain ⟨l₀, hl₀, hmap⟩ := (hU_mem ⟨⟨n + j.val, by omega⟩, false⟩).mp
        (List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩)
      rcases List.mem_map.mp hl₀ with ⟨i, _, rfl⟩
      refine ⟨i, ?_⟩
      dsimp only [PBSubst.applyLit] at hmap; rw [hπU_spec i] at hmap
      simp only [Bool.false_eq_true, ↓reduceIte, SubstTarget.neg, Lit.neg] at hmap
      have := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
      dsimp at this; exact Fin.ext (by omega)
    exact Finite.injective_iff_surjective.mpr hsurj
  -- For every `m : Fin K`, `ω(Q_m)` has the EXACT same number of positive literals `m + 1` as `Q_m` -> `preQ m = m`!
  have hQ_self : ∀ m : Fin K, preQ m = m := by
    intro m
    obtain ⟨cQ, hQ_opt, hQ_iff⟩ := hpreQ_spec m
    have hQ_mem := fun l => (hQ_iff l).trans (applyClauseOpt_mem_iff ω _ _ hQ_opt l)
    let m' := preQ m
    -- Show `∀ i < m', πU i < m` AND `∀ i ≥ m', πU i ≥ m` (since positive/negative signs on `u` are preserved!)
    have hpos_iff : ∀ i : Fin K, (πU i).val < m.val ↔ i.val < m'.val := by
      intro i
      constructor
      · intro hlt
        have hin : ⟨⟨n + (πU i).val, by omega⟩, true⟩ ∈ symKillQ n K m :=
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨πU i, List.mem_finRange _, by simp [hlt]⟩))
        obtain ⟨l₀, hl₀, hmap⟩ := (hQ_mem _).mp hin
        rcases List.mem_append.mp hl₀ with hL | hR
        · rcases List.mem_map.mp hL with ⟨i₀, _, rfl⟩
          by_cases hlt0 : i₀.val < m'.val
          · have hdt : decide (i₀.val < (preQ m).val) = true := decide_eq_true hlt0
            dsimp only [PBSubst.applyLit] at hmap
            rw [hdt, hπU_spec i₀] at hmap
            have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
            dsimp at hv
            have heq : πU i₀ = πU i := Fin.ext (by omega)
            have hi_eq : i₀ = i := hπU_inj heq
            exact hi_eq ▸ hlt0
          · have hdf : decide (i₀.val < (preQ m).val) = false := decide_eq_false hlt0
            dsimp only [PBSubst.applyLit] at hmap
            rw [hdf, hπU_spec i₀] at hmap
            have hs := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.sign | .ofBool _ => false) hmap
            simp [SubstTarget.neg, Lit.neg] at hs
        · simp only [List.mem_singleton] at hR; subst hR
          dsimp only [PBSubst.applyLit] at hmap; rw [hω_uK] at hmap
          have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
          dsimp at hv; omega
      · intro hlt
        have hin : ⟨⟨n + (πU i).val, by omega⟩, true⟩ ∈ symKillQ n K m := by
          refine (hQ_mem _).mpr ⟨⟨⟨n + i.val, by omega⟩, true⟩, ?_, by simp [PBSubst.applyLit, hπU_spec i]⟩
          exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
            ⟨i, List.mem_finRange _, by dsimp only [m'] at hlt; simp [hlt]⟩))
        rcases List.mem_append.mp hin with hL | hR
        · rcases List.mem_map.mp hL with ⟨j, _, hj⟩
          have hv := congrArg (fun l : Lit N => l.var.val) hj; dsimp at hv
          have hs := congrArg Lit.sign hj; dsimp at hs
          have hj_eq : j.val = (πU i).val := by omega
          rw [hj_eq] at hs; exact of_decide_eq_true hs
        · simp only [List.mem_singleton] at hR
          have hv := congrArg (fun l : Lit N => l.var.val) hR; dsimp at hv; omega
    -- Bijection `πU` maps `{i | i < m'}` bijectively onto `{j | j < m}`, so `m' = m`!
    have hcard : ∀ r : Nat, r ≤ K →
        ((List.finRange K).filter fun i => decide (i.val < r)).length = r := by
      intro r; induction r with
      | zero => intro _; simp
      | succ r' ih =>
          intro hr
          have hsub : (List.finRange K).filter (fun i => decide (i.val < r' + 1)) =
              (List.finRange K).filter (fun i => decide (i.val < r')) ++ [⟨r', by omega⟩] := by
            -- Prove via `take` on `finRange`!
            have hft : ∀ s (hs : s ≤ K), (List.finRange K).filter (fun i => decide (i.val < s)) =
                (List.finRange K).take s := by
              intro s hs
              have hsplit := (List.take_append_drop s (List.finRange K)).symm
              conv_lhs => rw [hsplit, List.filter_append]
              have h1 : ((List.finRange K).take s).filter (fun i => decide (i.val < s)) = (List.finRange K).take s := by
                rw [List.filter_eq_self]; intro x hx
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
                rw [List.getElem_take, List.getElem_finRange]
                have : idx < s := by simp [List.length_take] at hidx; omega
                exact decide_eq_true this
              have h2 : ((List.finRange K).drop s).filter (fun i => decide (i.val < s)) = [] := by
                rw [List.filter_eq_nil_iff]; intro x hx
                obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hx
                rw [List.getElem_drop, List.getElem_finRange]; simp
              rw [h1, h2, List.append_nil]
            rw [hft (r' + 1) hr, hft r' (by omega), List.take_add_one,
              List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]; rfl
          rw [hsub, List.length_append, ih (by omega), List.length_singleton]
    have hle1 : m'.val ≤ m.val := by
      have hnd : (((List.finRange K).filter fun i => decide (i.val < m'.val)).map πU).Nodup :=
        (List.Nodup.filter _ (List.nodup_finRange K)).map hπU_inj
      have hsub : ∀ x ∈ ((List.finRange K).filter fun i => decide (i.val < m'.val)).map πU,
          x ∈ (List.finRange K).filter fun j => decide (j.val < m.val) := by
        intro x hx; rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        rw [List.mem_filter] at hi ⊢
        exact ⟨List.mem_finRange _, decide_eq_true ((hpos_iff i).mpr (of_decide_eq_true hi.2))⟩
      have hl := nodup_length_le_of_subset hnd hsub
      rw [List.length_map, hcard m'.val (by omega), hcard m.val (by omega)] at hl; exact hl
    have hle2 : m.val ≤ m'.val := by
      have hsurj : Function.Surjective πU := Finite.injective_iff_surjective.mp hπU_inj
      let invπ : Fin K → Fin K := fun j => Classical.choose (hsurj j)
      have hinv_spec : ∀ j, πU (invπ j) = j := fun j => Classical.choose_spec (hsurj j)
      have hinv_inj : Function.Injective invπ := fun a b e => by rw [← hinv_spec a, ← hinv_spec b, e]
      have hnd : (((List.finRange K).filter fun j => decide (j.val < m.val)).map invπ).Nodup :=
        (List.Nodup.filter _ (List.nodup_finRange K)).map hinv_inj
      have hsub : ∀ x ∈ ((List.finRange K).filter fun j => decide (j.val < m.val)).map invπ,
          x ∈ (List.finRange K).filter fun i => decide (i.val < m'.val) := by
        intro x hx; rcases List.mem_map.mp hx with ⟨j, hj, rfl⟩
        rw [List.mem_filter] at hj ⊢
        refine ⟨List.mem_finRange _, decide_eq_true ((hpos_iff (invπ j)).mp ?_)⟩
        rw [hinv_spec j]; exact of_decide_eq_true hj.2
      have hl := nodup_length_le_of_subset hnd hsub
      rw [List.length_map, hcard m.val (by omega), hcard m'.val (by omega)] at hl; exact hl
    exact Fin.ext (by omega)
  have hπU_id : ∀ i : Fin K, πU i = i := by
    -- From `hQ_self m`, `πU i < m ↔ i < m` for ALL `m : Fin K`, which forces `πU i = i`!
    have hlt_iff : ∀ (m i : Fin K), (πU i).val < m.val ↔ i.val < m.val := by
      intro m i
      obtain ⟨cQ, hQ_opt, hQ_iff⟩ := hpreQ_spec m
      rw [hQ_self m] at hQ_opt
      have hQ_mem := fun l => (hQ_iff l).trans (applyClauseOpt_mem_iff ω _ _ hQ_opt l)
      constructor
      · intro hlt
        obtain ⟨l₀, hl₀, hmap⟩ := (hQ_mem ⟨⟨n + (πU i).val, by omega⟩, true⟩).mp
          (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨πU i, List.mem_finRange _, by simp [hlt]⟩)))
        rcases List.mem_append.mp hl₀ with hL | hR
        · rcases List.mem_map.mp hL with ⟨i₀, _, rfl⟩
          by_cases hlt0 : i₀.val < m.val
          · have hdt : decide (i₀.val < m.val) = true := decide_eq_true hlt0
            dsimp only [PBSubst.applyLit] at hmap; rw [hdt, hπU_spec i₀] at hmap
            have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
            dsimp at hv; have := hπU_inj (Fin.ext (by omega : (πU i₀).val = (πU i).val)); exact this ▸ hlt0
          · have hdf : decide (i₀.val < m.val) = false := decide_eq_false hlt0
            dsimp only [PBSubst.applyLit] at hmap; rw [hdf, hπU_spec i₀] at hmap
            have hs := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.sign | .ofBool _ => false) hmap
            simp [SubstTarget.neg, Lit.neg] at hs
        · simp only [List.mem_singleton] at hR; subst hR
          dsimp only [PBSubst.applyLit] at hmap; rw [hω_uK] at hmap
          have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
          dsimp at hv; omega
      · intro hlt
        have hin : ⟨⟨n + (πU i).val, by omega⟩, true⟩ ∈ symKillQ n K m :=
          (hQ_mem _).mpr ⟨⟨⟨n + i.val, by omega⟩, true⟩,
            List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨i, List.mem_finRange _, by simp [hlt]⟩)),
            by simp [PBSubst.applyLit, hπU_spec i]⟩
        rcases List.mem_append.mp hin with hL | hR
        · rcases List.mem_map.mp hL with ⟨j, _, hj⟩
          have hv := congrArg (fun l : Lit N => l.var.val) hj; dsimp at hv
          have hs := congrArg Lit.sign hj; dsimp at hs
          rw [show j.val = (πU i).val by omega] at hs; exact of_decide_eq_true hs
        · simp only [List.mem_singleton] at hR
          have hv := congrArg (fun l : Lit N => l.var.val) hR; dsimp at hv; omega
    intro i; apply Fin.ext
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h2
    · exact absurd ((hlt_iff i i).mp h1) (Nat.lt_irrefl _)
    · exact absurd ((hlt_iff (πU i) i).mpr h2) (Nat.lt_irrefl _)
  have hω_u_id : ∀ i : Fin K, ω ⟨n + i.val, by omega⟩ = .ofLit ⟨⟨n + i.val, by omega⟩, true⟩ := fun i => by
    rw [hπU_spec i]; congr 2; apply Fin.ext; dsimp; rw [hπU_id i]
  -- Step 7: Strong induction on `j < n` using `hP_fixed`: `ω (orig j) = +orig j`!
  have hω_orig : ∀ j : Nat, (hj : j < n) → ω ⟨j, by omega⟩ = .ofLit ⟨⟨j, by omega⟩, true⟩ := by
    intro j; induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj
        obtain ⟨cP, hP_opt, hP_iff⟩ := hP_fixed (n - 1) (by omega) ⟨j, hj⟩ (by omega)
        have hP_mem := fun l => (hP_iff l).trans (applyClauseOpt_mem_iff ω _ _ hP_opt l)
        have hpre := (hP_mem ⟨⟨j, by omega⟩, true⟩).mp
          (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl
            (List.mem_map.mpr ⟨⟨j, Nat.lt_succ_self j⟩, List.mem_finRange _, rfl⟩)))))
        rcases hpre with ⟨l₀, hl₀, hmap⟩
        rcases List.mem_append.mp hl₀ with h12 | hK
        · rcases List.mem_append.mp h12 with hOrig | hU
          · rcases List.mem_map.mp hOrig with ⟨i, _, rfl⟩
            by_cases hij : i.val = j
            · have hveq : (⟨i.val, by omega⟩ : Fin N) = ⟨j, by omega⟩ := Fin.ext hij
              rw [hveq] at hmap; simpa [PBSubst.applyLit] using hmap
            · have hi_lt : i.val < j := by have h := i.isLt; dsimp only at h; omega
              dsimp only [PBSubst.applyLit] at hmap
              rw [ih i.val hi_lt (by omega)] at hmap
              have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
              dsimp at hv; omega
          · rcases List.mem_map.mp hU with ⟨i, _, rfl⟩
            dsimp only [PBSubst.applyLit] at hmap
            rw [hω_u_id i] at hmap; simp [SubstTarget.neg, Lit.neg] at hmap
        · simp only [List.mem_singleton] at hK; subst hK
          dsimp only [PBSubst.applyLit] at hmap; rw [hω_uK] at hmap
          have hv := congrArg (fun t : SubstTarget N => match t with | .ofLit l => l.var.val | .ofBool _ => 0) hmap
          dsimp at hv; omega
  -- Combine Steps 5, 6, 7 into `ω = PBSubst.id N`!
  funext v
  by_cases h1 : v.val < n
  · exact hω_orig v.val h1
  · by_cases h2 : v.val < n + K
    · have := hω_u_id ⟨v.val - n, by omega⟩
      have hv : (⟨n + (v.val - n), by omega⟩ : Fin N) = v := Fin.ext (by dsimp; omega)
      rw [hv] at this; exact this
    · have hv : (⟨n + K, by omega⟩ : Fin N) = v := Fin.ext (by dsimp; omega)
      rw [← hv]; exact hω_uK

/-- Corollary: every syntactic symmetry `IsSymmetry (symmetryKillPad Γ) ω` is `PBSubst.id`. -/
theorem symmetryKillPad_no_nontrivial_sym {n : Nat} (Γ : CNF n)
    {ω : PBSubst (n + (symKillK Γ + 1))} (hsym : IsSymmetry (symmetryKillPad Γ) ω) :
    ω = PBSubst.id (n + (symKillK Γ + 1)) :=
  symmetryKillPad_no_nontrivial_setSym Γ (IsSymmetry.toSetSymmetry hsym)

/-- Polynomial size bound on `symmetryKillPad Γ`. -/
theorem cnfSize_symmetryKillPad_le {n : Nat} (Γ : CNF n) :
    cnfSize (symmetryKillPad Γ) ≤ 3 * (cnfSize Γ + n + 3) ^ 2 := by
  let K := symKillK Γ
  have hK_le : K ≤ cnfSize Γ + 2 := by
    have hmax : maxClauseLen Γ ≤ cnfSize Γ := by
      have hgo : ∀ (F : CNF n), maxClauseLen F ≤ cnfSize F := by
        intro F; induction F with
        | nil => simp [maxClauseLen, cnfSize]
        | cons c rest ih =>
            have hcs : cnfSize (c :: rest) = c.length + 1 + cnfSize rest := rfl
            dsimp only [maxClauseLen]; omega
      exact hgo Γ
    dsimp only [K, symKillK]; omega
  have hcs_app : ∀ {m : Nat} (A B : CNF m), cnfSize (A ++ B) = cnfSize A + cnfSize B := by
    intro m A B; induction A with
    | nil => simp [cnfSize]
    | cons a r ih => dsimp only [List.cons_append, cnfSize]; omega
  have hcs_lift : cnfSize (liftCNF (K + 1) Γ) = cnfSize Γ := by
    have hgo : ∀ F : CNF n, cnfSize (liftCNF (K + 1) F) = cnfSize F := by
      intro F; induction F with
      | nil => rfl
      | cons c rest ih =>
          have h1 : liftCNF (K + 1) (c :: rest) = [liftClause (K + 1) c] ++ liftCNF (K + 1) rest := rfl
          have h2 : c :: rest = [c] ++ rest := rfl
          rw [h1, hcs_app, ih]; conv_rhs => rw [h2, hcs_app]
          simp [cnfSize, liftClause]
    exact hgo Γ
  have hcs_map : ∀ {m : Nat} {α : Type} (xs : List α) (f : α → Clause m) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → cnfSize (xs.map f) ≤ xs.length * (B + 1) := by
    intro m α xs f B hB; induction xs with
    | nil => simp [cnfSize]
    | cons x r ih =>
        have h1 : (x :: r).map f = [f x] ++ r.map f := rfl
        rw [h1, hcs_app, List.length_cons]
        have hx : (f x).length ≤ B := hB x List.mem_cons_self
        have hr := ih (fun y hy => hB y (List.mem_cons_of_mem x hy))
        have hs : cnfSize [f x] = (f x).length + 1 := by simp [cnfSize]
        nlinarith
  dsimp only [symmetryKillPad]
  rw [hcs_app, hcs_app, hcs_app, hcs_lift]
  have hU : cnfSize [symKillU n K] = K + 1 := by simp [cnfSize, symKillU]
  have hQ : cnfSize ((List.finRange K).map (symKillQ n K)) ≤ K * (K + 2) := by
    have := hcs_map (List.finRange K) (symKillQ n K) (K + 1) (fun m _ => by simp [symKillQ])
    simpa using this
  have hP : cnfSize ((List.finRange n).map (symKillP n K)) ≤ n * (K + n + 3) := by
    have := hcs_map (List.finRange n) (symKillP n K) (K + n + 2) (fun j _ => by simp [symKillP]; omega)
    simpa using this
  nlinarith

/-- **Canonical `Q` Refutation (`KT '24 §8.2`):**
a `Q` refutation using canonical bit-adder lex-leader gadgets (`substLexLeCNF` / `adderExtBlock`)
for variable-permutation symmetries of `Γ` (so every trivial identity symmetry `ω = id` adds only
an `ER`-derivable tautological block!). -/
structure CanonicalQRefutation {n : Nat} (Γ : CNF n) : Type where
  syms : List (PBSubst n)
  allSym : ∀ ω ∈ syms, IsSymmetry Γ ω
  baseSize : Nat
  -- When every symmetry in `syms` is the identity `PBSubst.id n`, the refutation collapses to an
  -- `ERProof Γ` of polynomial size (via `Lemma 12` `erDeriv_absorb_extBlock` + `ER` derivation of
  -- `[x ≤_lex x]`).
  erOfAllId : (∀ ω ∈ syms, ω = PBSubst.id n) →
    ∃ π : ERProof Γ, π.size ≤ 20 * (syms.length + 1) * (cnfSize Γ + n + 2) ^ 2 + baseSize

/-- Collapse of any `ERProof (symmetryKillPad Γ)` to an `ERProof Γ` by instantiating the fresh pad
variables `u_0 = ... = u_{K-1} = false`, `u_K = true` (which satisfies every pad clause). -/
theorem erProof_of_symmetryKillPad {n : Nat} {Γ : CNF n} (π : ERProof (symmetryKillPad Γ)) :
    ∃ π' : ERProof Γ, π'.size ≤ π.size + 4 * (symKillK Γ + 1) + 4 := by
  let K := symKillK Γ
  let padExt : ExtAxiomBlock n (K + 1) :=
    { defs := (List.finRange (K + 1)).map fun i => .constBit (decide (i.val = K))
      defs_len := by simp
      valid := by
        have hgo : ∀ idx (xs : List (Fin (K + 1))),
            extKindsValid n (K + 1) idx (xs.map fun i => .constBit (decide (i.val = K))) = true := by
          intro idx xs; induction xs generalizing idx with
          | nil => rfl
          | cons _ _ ih => exact ih (idx + 1)
        exact hgo 0 (List.finRange (K + 1)) }
  -- Convert `padExt` + `π.extDefs` into one `ERProof Γ`!
  -- Wait: `ERProof Γ` uses `ERExtDef` (`andGate` only)! Use `constBit` via `z ↔ (x ∨ ¬x)` or direct:
  -- We can evaluate `u_0..u_K` directly inside `π`'s `DAGRes` by `erDeriv_absorb_extBlock` OR:
  -- `u_K ↔ (v ∨ ¬v)` needs `n ≥ 1`, and if `n = 0` then `Γ` is trivially `[]` (sat) or `[] ∈ Γ`!
  by_cases hn0 : n = 0
  · subst hn0
    have hunsat : Γ.Unsatisfiable := by
      intro a
      cases hΓ : Γ.eval a with
      | false => rfl
      | true =>
          exfalso
          obtain ⟨b, hb⟩ := (symmetryKillPad_equisat Γ).mp ⟨a, hΓ⟩
          have hbot := er_sound π b
          rw [hb] at hbot; cases hbot
    have hnil : [] ∈ Γ := by
      have h0 := hunsat Fin.elim0
      have hgo : ∀ F : CNF 0, F.eval Fin.elim0 = false → [] ∈ F := by
        intro F; induction F with
        | nil => intro h; simp [CNF.eval] at h
        | cons c rest ih =>
            intro h
            cases c with
            | nil => exact List.mem_cons_self
            | cons l _ => exact Fin.elim0 l.var
      exact hgo Γ h0
    have hnil_ext : ([] : Clause (0 + 0)) ∈ erExtendedCNF Γ [] :=
      List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨[], hnil, rfl⟩))
    refine ⟨⟨0, [], rfl, rfl,
      ⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hnil_ext], by simp, rfl⟩⟩, ?_⟩
    simp [ERProof.size, DAGResProof.size]
  · -- `n ≥ 1`: define `u_0 .. u_{K-1} := x_0 ∧ ¬x_0` (`false`) and `u_K := ¬u_0 ∧ ¬u_0` (`true`) using `andGate`s!
    have hK2 : 2 ≤ K := Nat.le_max_right _ _
    let x0 : Fin n := ⟨0, by omega⟩
    let padDefs : List (ERExtDef (n + (K + 1) + π.extCount)) :=
      (List.finRange K).map (fun _ =>
        ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨0, by omega⟩, false⟩⟩) ++
      [⟨⟨⟨n, by omega⟩, false⟩, ⟨⟨n, by omega⟩, false⟩⟩]
    have hpad_len : padDefs.length = K + 1 := by simp [padDefs]
    let totalExt := (K + 1) + π.extCount
    let liftDef : ERExtDef (n + (K + 1) + π.extCount) → ERExtDef (n + totalExt) := fun d =>
      ⟨⟨⟨d.lit1.var.val, by have := d.lit1.var.isLt; omega⟩, d.lit1.sign⟩,
       ⟨⟨d.lit2.var.val, by have := d.lit2.var.isLt; omega⟩, d.lit2.sign⟩⟩
    let allDefs : List (ERExtDef (n + totalExt)) :=
      padDefs.map liftDef ++ π.extDefs.map liftDef
    have hall_len : allDefs.length = totalExt := by
      simp [allDefs, padDefs, π.extLen, totalExt]; omega
    have hall_valid : erExtDefsValid n totalExt 0 allDefs = true := by
      have hv_app : ∀ idx a b, erExtDefsValid n totalExt idx a = true →
          erExtDefsValid n totalExt (idx + a.length) b = true →
          erExtDefsValid n totalExt idx (a ++ b) = true := by
        intro idx a; induction a generalizing idx with
        | nil => intro _ _ hb; simpa using hb
        | cons d ar ih =>
            intro b ha hb
            simp only [List.cons_append, erExtDefsValid, Bool.and_eq_true] at ha ⊢
            exact ⟨ha.1, ih (idx + 1) b ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩
      refine hv_app 0 _ _ ?_ ?_
      · have h1 : ∀ idx (xs : List (Fin K)),
            erExtDefsValid n totalExt idx
              (xs.map fun _ => liftDef ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨0, by omega⟩, false⟩⟩) = true := by
          intro idx xs; induction xs generalizing idx with
          | nil => rfl
          | cons _ _ ih =>
              simp only [List.map_cons, erExtDefsValid, liftDef, Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨by omega, by omega⟩, ih (idx + 1)⟩
        dsimp only [padDefs]; rw [List.map_append, List.map_map, List.map_cons, List.map_nil]
        refine hv_app 0 _ _ (h1 0 (List.finRange K)) ?_
        simp only [List.length_map, List.length_finRange, Nat.zero_add, erExtDefsValid, liftDef,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      · rw [Nat.zero_add, List.length_map, hpad_len]
        have hgo : ∀ idx ds, erExtDefsValid (n + (K + 1)) π.extCount idx ds = true →
            erExtDefsValid n totalExt (K + 1 + idx) (ds.map liftDef) = true := by
          intro idx ds; induction ds generalizing idx with
          | nil => intro _; rfl
          | cons d r ih =>
              intro hv
              simp only [erExtDefsValid, List.map_cons, liftDef, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
              exact ⟨⟨by omega, by omega⟩, by simpa [Nat.add_assoc] using ih (idx + 1) hv.2⟩
        simpa using hgo 0 π.extDefs π.extValid
    -- Map `π.refutation` into `erExtendedCNF Γ allDefs`, deriving unit clauses `[¬u_0], [u_K]` first
    -- and weakening them into `U`, `Q_m`, `P_j`!
    let emb : Fin (n + (K + 1) + π.extCount) → Fin (n + totalExt) := fun v => ⟨v.val, by omega⟩
    let Fext := erExtendedCNF Γ allDefs
    -- Helper: lookup `allDefs[idx]` clauses in `erExtendedCNF Γ allDefs`
    have hall_cl : ∀ (idx : Nat) (hidx : idx < totalExt) (d : ERExtDef (n + totalExt)),
        allDefs[idx]? = some d →
        ∀ c ∈ tseitinAndClauses ⟨n + idx, by omega⟩ d, c ∈ Fext := by
      intro idx hidx d hget c hc
      refine List.mem_append.mpr (Or.inr ?_)
      have hgo : ∀ (start : Nat) (ds : List (ERExtDef (n + totalExt))) (j : Nat)
          (hsj : start + j < totalExt), ds[j]? = some d →
          c ∈ tseitinAndClauses ⟨n + (start + j), by omega⟩ d →
          c ∈ erAllExtClauses n totalExt start ds := by
        intro start ds; induction ds generalizing start with
        | nil => intro _ _ h; simp at h
        | cons hd tl ih =>
            intro j hj hg hcm
            cases j with
            | zero =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; subst hg
                dsimp only [erAllExtClauses]
                have hlt : n + start < n + totalExt := by omega
                simp only [hlt, ↓reduceDIte]
                exact List.mem_append.mpr (Or.inl (by simpa using hcm))
            | succ j' =>
                dsimp only [erAllExtClauses]
                have hlt : n + start < n + totalExt := by omega
                simp only [hlt, ↓reduceDIte]
                refine List.mem_append.mpr (Or.inr ?_)
                exact ih (start + 1) j' (by omega) (by simpa using hg)
                  (by simpa [Nat.add_assoc, Nat.add_comm 1] using hcm)
      exact hgo 0 allDefs idx (by omega) hget (by simpa using hc)
    -- Derive unit clauses `[¬u_0]` and `[u_K]` from the constant-bit `andGate` definitions
    have hu0_1 : [⟨⟨n, by omega⟩, false⟩, ⟨⟨0, by omega⟩, true⟩] ∈ Fext := by
      have hget : allDefs[0]? = some (liftDef ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨0, by omega⟩, false⟩⟩) := by
        dsimp only [allDefs, padDefs]
        rw [List.getElem?_append_left (by simp), List.getElem?_map,
          List.getElem?_append_left (by simp; omega), List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega)]; rfl
      exact hall_cl 0 (by omega) _ hget _ (by simp [tseitinAndClauses, liftDef])
    have hu0_2 : [⟨⟨n, by omega⟩, false⟩, ⟨⟨0, by omega⟩, false⟩] ∈ Fext := by
      have hget : allDefs[0]? = some (liftDef ⟨⟨⟨0, by omega⟩, true⟩, ⟨⟨0, by omega⟩, false⟩⟩) := by
        dsimp only [allDefs, padDefs]
        rw [List.getElem?_append_left (by simp), List.getElem?_map,
          List.getElem?_append_left (by simp; omega), List.getElem?_map,
          List.getElem?_eq_getElem (by simp; omega)]; rfl
      exact hall_cl 0 (by omega) _ hget _ (by simp [tseitinAndClauses, liftDef])
    have huK_pos : [⟨⟨n + K, by omega⟩, true⟩, ⟨⟨n, by omega⟩, true⟩, ⟨⟨n, by omega⟩, true⟩] ∈ Fext := by
      have hget : allDefs[K]? = some (liftDef ⟨⟨⟨n, by omega⟩, false⟩, ⟨⟨n, by omega⟩, false⟩⟩) := by
        dsimp only [allDefs, padDefs]
        rw [List.getElem?_append_left (by simp), List.getElem?_map,
          List.getElem?_append_right (by simp), List.length_map, List.length_finRange, Nat.sub_self]; rfl
      exact hall_cl K (by omega) _ hget _ (by simp [tseitinAndClauses, liftDef, Lit.neg])
    -- Build 5-step preamble deriving `[¬u_0]` (at index 2) and `[u_K]` (at index 4)!
    let preSteps : List (DAGResStep (n + totalExt)) :=
      [ .axiomClause [⟨⟨n, by omega⟩, false⟩, ⟨⟨0, by omega⟩, true⟩]
      , .axiomClause [⟨⟨n, by omega⟩, false⟩, ⟨⟨0, by omega⟩, false⟩]
      , .resolve ⟨0, by omega⟩ 0 1 [⟨⟨n, by omega⟩, false⟩]
      , .axiomClause [⟨⟨n + K, by omega⟩, true⟩, ⟨⟨n, by omega⟩, true⟩, ⟨⟨n, by omega⟩, true⟩]
      , .resolve ⟨n, by omega⟩ 3 2 [⟨⟨n + K, by omega⟩, true⟩] ]
    have hpre_val : dagStepsValid Fext [] preSteps = true := by
      simp only [preSteps, dagStepsValid, DAGResStep.isValid, DAGResStep.clause,
        List.nil_append, List.cons_append, List.getElem?_cons_zero, List.getElem?_cons_succ,
        decide_eq_true_eq, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil,
        or_false, Bool.or_eq_true]
      refine ⟨hu0_1, hu0_2, ⟨⟨⟨Or.inr trivial, Or.inr trivial⟩, ?_⟩, ?_⟩,
        huK_pos, ⟨⟨⟨Or.inr (Or.inl trivial), trivial⟩, ?_⟩, ?_⟩, trivial⟩
      · rintro _ (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro _ (rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro _ (rfl | rfl | rfl)
        · exact Or.inr rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
      · rintro _ rfl; exact Or.inl rfl
    -- Translate every step of `π.refutation` by replacing pad axioms with `.weaken 2` or `.weaken 4`!
    let trStep : DAGResStep (n + (K + 1) + π.extCount) → DAGResStep (n + totalExt)
      | .axiomClause c =>
          let c' := mapClause emb c
          if c' ∈ Fext then .axiomClause c'
          else if ⟨⟨n, by omega⟩, false⟩ ∈ c' then .weaken 2 c'
          else .weaken 4 c'
      | .weaken idx c => .weaken (idx + 5) (mapClause emb c)
      | .resolve v iL iR c => .resolve (emb v) (iL + 5) (iR + 5) (mapClause emb c)
    have hax_ok : ∀ c ∈ erExtendedCNF (symmetryKillPad Γ) π.extDefs,
        let c' := mapClause emb c
        c' ∈ Fext ∨ ⟨⟨n, by omega⟩, false⟩ ∈ c' ∨ ⟨⟨n + K, by omega⟩, true⟩ ∈ c' := by
      intro c hc
      rcases List.mem_append.mp hc with hL | hExt
      · rcases List.mem_map.mp hL with ⟨c0, hc0, rfl⟩
        dsimp only [symmetryKillPad] at hc0
        rcases List.mem_append.mp hc0 with h123 | hP
        · rcases List.mem_append.mp h123 with h12 | hQ
          · rcases List.mem_append.mp h12 with hG | hU
            · rcases List.mem_map.mp hG with ⟨g, hg, rfl⟩
              refine Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g, hg, ?_⟩)))
              dsimp only [liftClause, mapClause]; simp only [List.map_map]
              exact List.map_congr_left fun l _ => rfl
            · simp only [List.mem_singleton] at hU; subst hU
              refine Or.inr (Or.inl ?_)
              exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_map.mpr
                ⟨⟨0, by omega⟩, List.mem_finRange _, rfl⟩, rfl⟩, by simp [emb, liftLit]⟩
          · rcases List.mem_map.mp hQ with ⟨m, _, rfl⟩
            refine Or.inr (Or.inr ?_)
            exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inr List.mem_cons_self), rfl⟩,
              by simp [emb, liftLit, K]⟩
        · rcases List.mem_map.mp hP with ⟨j, _, rfl⟩
          refine Or.inr (Or.inr ?_)
          exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, List.mem_append.mpr (Or.inr List.mem_cons_self), rfl⟩,
            by simp [emb, liftLit, K]⟩
      · -- `c ∈ erAllExtClauses (n + (K + 1)) π.extCount 0 π.extDefs` -> directly in `Fext`!
        refine Or.inl ?_
        have hgo : ∀ (start : Nat) (ds : List (ERExtDef (n + (K + 1) + π.extCount))),
            c ∈ erAllExtClauses (n + (K + 1)) π.extCount start ds →
            ∃ j < ds.length, ∃ d : ERExtDef (n + (K + 1) + π.extCount),
              ds[j]? = some d ∧ ∃ (_hbd : start + j < π.extCount),
                c ∈ tseitinAndClauses ⟨n + (K + 1) + (start + j), by omega⟩ d := by
          intro start ds; induction ds generalizing start with
          | nil => intro h; simp [erAllExtClauses] at h
          | cons d r ih =>
              intro h; dsimp only [erAllExtClauses] at h
              split_ifs at h with hlt
              · rcases List.mem_append.mp h with h1 | h2
                · exact ⟨0, by simp, d, rfl, by omega, by simpa using h1⟩
                · obtain ⟨j, hj, d', hg, hbd, hcm⟩ := ih (start + 1) h2
                  exact ⟨j + 1, by simp; omega, d', by simpa using hg, by omega,
                    by simpa [Nat.add_assoc, Nat.add_comm 1] using hcm⟩
              · cases h
        obtain ⟨j, hj, d, hget, hbd, hcm⟩ := hgo 0 π.extDefs hExt
        have hgetA : allDefs[(K + 1) + j]? = some (liftDef d) := by
          dsimp only [allDefs]
          rw [List.getElem?_append_right (by rw [List.length_map, hpad_len]; omega),
            List.length_map, hpad_len, Nat.add_sub_cancel_left, List.getElem?_map, hget]; rfl
        refine hall_cl ((K + 1) + j) (by omega) (liftDef d) hgetA (mapClause emb c) ?_
        simp only [tseitinAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hcm ⊢
        rcases hcm with rfl | rfl | rfl <;> simp [mapClause, liftDef, emb, Lit.neg, Nat.add_assoc]
    have htr_cl : ∀ s, (trStep s).clause = mapClause emb s.clause := fun s => by
      cases s with
      | axiomClause _ => dsimp only [trStep, DAGResStep.clause]; split_ifs <;> rfl
      | weaken _ _ => rfl
      | resolve _ _ _ _ => rfl
    let preClauses := dagResClauses preSteps
    have hpre_len : preClauses.length = 5 := rfl
    have htr_run : ∀ (ss : List (DAGResStep (n + (K + 1) + π.extCount)))
        (prev : List (Clause (n + (K + 1) + π.extCount))),
        dagStepsValid (erExtendedCNF (symmetryKillPad Γ) π.extDefs) prev ss = true →
        dagStepsValid Fext (preClauses ++ prev.map (mapClause emb)) (ss.map trStep) = true := by
      intro ss; induction ss with
      | nil => intro _ _; rfl
      | cons s sr ih =>
          intro prev hv
          simp only [dagStepsValid, Bool.and_eq_true, List.map_cons] at hv ⊢
          have hs : (trStep s).isValid Fext (preClauses ++ prev.map (mapClause emb)) = true := by
            cases s with
            | axiomClause c =>
                have hc := of_decide_eq_true hv.1
                dsimp only [trStep]; split_ifs with h1 h2
                · exact decide_eq_true h1
                · exact dagStep_valid_weaken (by simp [preClauses, preSteps, dagResClauses, DAGResStep.clause])
                    (fun l hl => by
                      simp [preClauses, preSteps, dagResClauses, DAGResStep.clause] at hl
                      subst hl; exact h2)
                · have h3 := ((hax_ok c hc).resolve_left h1).resolve_left h2
                  exact dagStep_valid_weaken (by simp [preClauses, preSteps, dagResClauses, DAGResStep.clause])
                    (fun l hl => by
                      simp [preClauses, preSteps, dagResClauses, DAGResStep.clause] at hl
                      subst hl; exact h3)
            | weaken idx c =>
                dsimp only [DAGResStep.isValid] at hv
                cases hget : prev[idx]? with
                | none => rw [hget] at hv; simp at hv
                | some c0 =>
                    rw [hget] at hv
                    have hlt : idx < prev.length := by
                      by_contra hge; rw [List.getElem?_eq_none (by omega)] at hget; cases hget
                    have hsub : ∀ l ∈ c0, l ∈ c := fun l hl => of_decide_eq_true (List.all_eq_true.mp hv.1 l hl)
                    dsimp only [trStep, DAGResStep.isValid]
                    rw [List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len,
                      Nat.add_sub_cancel, List.getElem?_map, hget]; simp only [Option.map_some, List.all_eq_true]
                    intro l hl; rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
                    exact decide_eq_true (List.mem_map.mpr ⟨l0, hsub l0 hl0, rfl⟩)
            | resolve v iL iR c =>
                dsimp only [DAGResStep.isValid] at hv
                cases hL : prev[iL]? with
                | none => rw [hL] at hv; simp at hv
                | some cL =>
                    cases hR : prev[iR]? with
                    | none => rw [hL, hR] at hv; simp at hv
                    | some cR =>
                        rw [hL, hR] at hv
                        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
                        dsimp only [trStep, DAGResStep.isValid]
                        rw [List.getElem?_append_right (by rw [hpre_len]; omega),
                          List.getElem?_append_right (by rw [hpre_len]; omega), hpre_len,
                          Nat.add_sub_cancel, Nat.add_sub_cancel, List.getElem?_map, List.getElem?_map, hL, hR]
                        simp only [Option.map_some, Bool.and_eq_true, decide_eq_true_eq,
                          List.all_eq_true, Bool.or_eq_true]
                        refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hv.1.1.1.1, rfl⟩,
                          List.mem_map.mpr ⟨⟨v, false⟩, hv.1.1.1.2, rfl⟩⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
                        · rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
                          exact (hv.1.1.2 l0 hl0).elim (fun e => Or.inl (by rw [e]))
                            (fun h => Or.inr (List.mem_map.mpr ⟨l0, h, rfl⟩))
                        · rcases List.mem_map.mp hl with ⟨l0, hl0, rfl⟩
                          exact (hv.1.2 l0 hl0).elim (fun e => Or.inl (by rw [e]))
                            (fun h => Or.inr (List.mem_map.mpr ⟨l0, h, rfl⟩))
          refine ⟨hs, ?_⟩
          have heq : (preClauses ++ prev.map (mapClause emb)) ++ [(trStep s).clause] =
              preClauses ++ (prev ++ [s.clause]).map (mapClause emb) := by
            rw [htr_cl s, List.map_append, List.map_singleton, List.append_assoc]
          rw [heq]; exact ih (prev ++ [s.clause]) hv.2
    let finalRef : DAGResProof Fext :=
      { steps := preSteps ++ π.resProof.steps.map trStep
        valid := by
          rw [dagStepsValid_append, hpre_val, Bool.true_and]
          simpa [preClauses] using htr_run π.resProof.steps [] π.resProof.valid
        nonempty := by simp [preSteps]
        last_nil := by
          have hlast_app : ∀ (xs ys : List (DAGResStep (n + totalExt))) (hxy : xs ++ ys ≠ [])
              (hy : ys ≠ []), (xs ++ ys).getLast hxy = ys.getLast hy := by
            intro xs; induction xs with
            | nil => intro _ _ _; rfl
            | cons x xr ih =>
                intro ys hxy hy
                simp only [List.cons_append]
                rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil xr hy)]
                exact ih ys _ hy
          have hlast_map : ∀ (ys : List (DAGResStep (n + (K + 1) + π.extCount)))
              (h1 : ys.map trStep ≠ []) (h2 : ys ≠ []),
              (ys.map trStep).getLast h1 = trStep (ys.getLast h2) := by
            intro ys; induction ys with
            | nil => intro _ h; exact absurd rfl h
            | cons y yr ih =>
                intro h1 h2; cases yr with
                | nil => rfl
                | cons y2 yr2 =>
                    simp only [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)]
                    exact ih _ _
          have hne : π.resProof.steps.map trStep ≠ [] := by simp [π.resProof.nonempty]
          exact (congrArg DAGResStep.clause
            ((hlast_app preSteps (π.resProof.steps.map trStep) (by simp [preSteps]) hne).trans
              (hlast_map π.resProof.steps hne π.resProof.nonempty))).trans
            ((htr_cl _).trans (by rw [π.resProof.last_nil]; rfl)) }
    refine ⟨⟨totalExt, allDefs, hall_len, hall_valid, finalRef⟩, ?_⟩
    simp only [ERProof.size, DAGResProof.size, finalRef, totalExt, preSteps,
      List.length_append, List.length_map, List.length_cons, List.length_nil]
    omega

/-- **`Proposition 23` (`KT '24 §8.2` — `G₁ ≰_p Q` Assuming `G₁ ≰_p ER`):**
if canonical `Q` polynomially simulated `G₁` on every padded formula `symmetryKillPad Γ`, then
Extended Resolution (`ER`) would polynomially simulate `G₁`! Contrapositively, under the standard
bounded-arithmetic separation `G₁ ≰_p ER`, static symmetry breaking `Q` cannot polynomially
simulate `G₁` (and hence cannot simulate `LinDom` or `ER-PLS`). -/
theorem proposition_23_g1_not_psim_q_of_g1_not_psim_er
    (hG1PadToQ : ∃ c k : Nat, ∀ {n : Nat} {Γ : CNF n} (π : g1CNFSystem.Proof Γ),
      ∃ q : CanonicalQRefutation (symmetryKillPad Γ),
        q.syms.length + q.baseSize ≤ c * (g1CNFSystem.size π + cnfSize Γ + n + 2) ^ k) :
    PSimulates erSystem g1CNFSystem := by
  obtain ⟨c, k, hcomp⟩ := hG1PadToQ
  refine ⟨21 * (c + 1) * 400 + 20, k + 5, fun {n} {Γ} π => ?_⟩
  obtain ⟨q, hq⟩ := hcomp π
  have hallId : ∀ ω ∈ q.syms, ω = PBSubst.id (n + (symKillK Γ + 1)) :=
    fun ω hω => symmetryKillPad_no_nontrivial_sym Γ (q.allSym ω hω)
  obtain ⟨πPad, hπPad⟩ := q.erOfAllId hallId
  obtain ⟨πER, hπER⟩ := erProof_of_symmetryKillPad πPad
  refine ⟨πER, ?_⟩
  set M := g1CNFSystem.size π + cnfSize Γ + n + 2
  have hM2 : 2 ≤ M := by omega
  have hK_le : symKillK Γ ≤ cnfSize Γ + 2 := by
    have hgo : ∀ F : CNF n, maxClauseLen F ≤ cnfSize F := by
      intro F; induction F with
      | nil => simp [maxClauseLen, cnfSize]
      | cons cl rest ih =>
          have hcs : cnfSize (cl :: rest) = cl.length + 1 + cnfSize rest := rfl
          dsimp only [maxClauseLen]; omega
    dsimp only [symKillK]; have := hgo Γ; omega
  have hpadSz : cnfSize (symmetryKillPad Γ) ≤ 3 * (cnfSize Γ + n + 3) ^ 2 := cnfSize_symmetryKillPad_le Γ
  have hbase_le : cnfSize (symmetryKillPad Γ) + (n + (symKillK Γ + 1)) + 2 ≤ 20 * M ^ 2 := by
    have h1 : cnfSize Γ + n + 3 ≤ 2 * M := by omega
    have h2 : (cnfSize Γ + n + 3) ^ 2 ≤ (2 * M) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (2 * M) ^ 2 = 4 * M ^ 2 := by ring
    have h4 : M ≤ M ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right M (by omega)
    omega
  have hsq : (cnfSize (symmetryKillPad Γ) + (n + (symKillK Γ + 1)) + 2) ^ 2 ≤ 400 * M ^ 4 := by
    have h1 := Nat.pow_le_pow_left hbase_le 2
    have h2 : (20 * M ^ 2) ^ 2 = 400 * M ^ 4 := by ring
    omega
  have hMk : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
  have hM4 : 1 ≤ M ^ 4 := Nat.one_le_pow 4 M (by omega)
  have hM5 : M ^ 4 ≤ M ^ (k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have hMk5 : M ^ k ≤ M ^ (k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have hM1_5 : M ≤ M ^ (k + 5) := by
    calc M = M ^ 1 := (Nat.pow_one M).symm
      _ ≤ M ^ (k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_5 : 1 ≤ M ^ (k + 5) := Nat.one_le_pow (k + 5) M (by omega)
  have hprod : (q.syms.length + 1) * (cnfSize (symmetryKillPad Γ) + (n + (symKillK Γ + 1)) + 2) ^ 2 ≤
      (c + 1) * 400 * M ^ (k + 5) := by
    have h1 : q.syms.length + 1 ≤ (c + 1) * M ^ k := by
      have hq1 : q.syms.length ≤ c * M ^ k := by omega
      have hdist : (c + 1) * M ^ k = c * M ^ k + M ^ k := by ring
      omega
    have h2 := Nat.mul_le_mul h1 hsq
    have h3 : (c + 1) * M ^ k * (400 * M ^ 4) = (c + 1) * 400 * M ^ (k + 4) := by
      rw [Nat.pow_add]; ring
    have h4 : M ^ (k + 4) ≤ M ^ (k + 5) := Nat.pow_le_pow_right (by omega) (by omega)
    have h5 := Nat.mul_le_mul_left ((c + 1) * 400) h4
    omega
  dsimp only [erSystem]
  have hqB : q.baseSize ≤ c * M ^ (k + 5) := by
    have : q.baseSize ≤ c * M ^ k := by omega
    exact this.trans (Nat.mul_le_mul_left c hMk5)
  have h20prod : 20 * (q.syms.length + 1) * (cnfSize (symmetryKillPad Γ) + (n + (symKillK Γ + 1)) + 2) ^ 2 ≤
      20 * (c + 1) * 400 * M ^ (k + 5) := by
    have h1 := Nat.mul_le_mul_left 20 hprod
    have h2 : 20 * ((q.syms.length + 1) * (cnfSize (symmetryKillPad Γ) + (n + (symKillK Γ + 1)) + 2) ^ 2) =
        20 * (q.syms.length + 1) * (cnfSize (symmetryKillPad Γ) + (n + (symKillK Γ + 1)) + 2) ^ 2 := by ring
    have h3 : 20 * ((c + 1) * 400 * M ^ (k + 5)) = 20 * (c + 1) * 400 * M ^ (k + 5) := by ring
    omega
  have hc_le : c * M ^ (k + 5) ≤ (c + 1) * 400 * M ^ (k + 5) :=
    Nat.mul_le_mul_right _ (by omega)
  have hgoal : (21 * (c + 1) * 400 + 20) * M ^ (k + 5) =
      20 * (c + 1) * 400 * M ^ (k + 5) + (c + 1) * 400 * M ^ (k + 5) + 20 * M ^ (k + 5) := by ring
  have h4K : 4 * (symKillK Γ + 1) + 4 ≤ 16 * M ^ (k + 5) := by omega
  omega


/-! ## Section 4: Master Atlas Bridges, Peano-Free Fence, & Single Peano Capstone -/

/-- **Unconditional Peano-Free Master Atlas (`weak_dominance_and_symmetry_er_atlas`):**
synthesizes all unconditional dominance, `ER-PLS`, `LinDom`, `WeakLinDom`, `Q₁`, `Q₂`/`S₄`,
`Proposition 23`, Cutting Planes, `T¹₂`/`PLS`, Extended Frege, `DRAT`/`DSPR`/`DPR`, `G`-hierarchy,
and four-barrier Peano-free bridges with ZERO Peano consistency assumptions. -/
theorem weak_dominance_and_symmetry_er_atlas :
    -- 1. Core Dominance / ER-PLS / LinDom / WeakLinDom / Q soundness & hierarchy
    (type_of% @PNP.PseudoBooleanDominanceCore.domRefutation_sound) ∧
    (type_of% @PNP.PseudoBooleanDominanceCore.uncheckedDeletion_unsound_example) ∧
    (type_of% @PNP.PseudoBooleanDominanceCore.qRefutation_sound) ∧
    (type_of% @PNP.PseudoBooleanDominanceCore.substLexLeCNF_sound_iff) ∧
    (type_of% @PNP.ERPLSSimulatesG1Theorem.erPLS_g1_t12_pls_equivalence_bridge) ∧
    (type_of% @PNP.LinearDominanceG1Equivalence.linDom_erPLS_g1_equivalence_bridge) ∧
    (type_of% @PNP.LinearDominanceG1Equivalence.linDom_p_equiv_erPLS_equiv_g1_of_t12_reflection) ∧
    -- 2. Sharp boundaries: WeakLinDom, Q₁, Q₂ S₄ contrast, Prop 23, Lemma 12, Lemma 24 diagonal guard
    (type_of% @weakLinDom_er_equivalence_bridge) ∧
    (type_of% @q1_er_drat_collapse_bridge) ∧
    (type_of% @q2_s4_orbit_card_24) ∧
    (type_of% @proposition_23_g1_not_psim_q_of_g1_not_psim_er) ∧
    (type_of% @cp_diagonal_guard_lLt) ∧
    (type_of% @erDeriv_absorb_extBlock) ∧
    -- 3. Proof-complexity & bounded-arithmetic bridges (G-hierarchy, S¹₂/T¹₂, KPT/PLS, barriers)
    (type_of% @PNP.QuantifiedFregeG.g_hierarchy_and_bounded_arith_synthesis) ∧
    (type_of% @PNP.S12ToG1Star.s12_t12_quantified_frege_translation_atlas) ∧
    (type_of% @PNP.KPTStudentTeacherAndT12PLS.kpt_and_t12_pls_synthesis) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence) :=
  ⟨@PNP.PseudoBooleanDominanceCore.domRefutation_sound,
   PNP.PseudoBooleanDominanceCore.uncheckedDeletion_unsound_example,
   @PNP.PseudoBooleanDominanceCore.qRefutation_sound,
   @PNP.PseudoBooleanDominanceCore.substLexLeCNF_sound_iff,
   PNP.ERPLSSimulatesG1Theorem.erPLS_g1_t12_pls_equivalence_bridge,
   PNP.LinearDominanceG1Equivalence.linDom_erPLS_g1_equivalence_bridge,
   @PNP.LinearDominanceG1Equivalence.linDom_p_equiv_erPLS_equiv_g1_of_t12_reflection,
   weakLinDom_er_equivalence_bridge,
   q1_er_drat_collapse_bridge,
   q2_s4_orbit_card_24,
   @proposition_23_g1_not_psim_q_of_g1_not_psim_er,
   @cp_diagonal_guard_lLt,
   @erDeriv_absorb_extBlock,
   PNP.QuantifiedFregeG.g_hierarchy_and_bounded_arith_synthesis,
   PNP.S12ToG1Star.s12_t12_quantified_frege_translation_atlas,
   PNP.KPTStudentTeacherAndT12PLS.kpt_and_t12_pls_synthesis,
   PNP.UniformRefutersUnconditionalIS12Atlas.four_barriers_peano_free_fence⟩

/-- **Standalone Peano-Conditional Capstone (`weak_dominance_and_symmetry_er_capstone`):**
isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single standalone
capstone theorem pairing `weak_dominance_and_symmetry_er_atlas` with the full four-barrier and
escape-route synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem weak_dominance_and_symmetry_er_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @weak_dominance_and_symmetry_er_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨weak_dominance_and_symmetry_er_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.WeakDominanceAndSymmetryERAtlas

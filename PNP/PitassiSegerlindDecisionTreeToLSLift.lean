/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic
import PNP.TreeLikeLSAndProtectionMatrixCore
import PNP.AtseriasHakoniemiSizeDegree
import PNP.TreeCPCommunicationCore
import PNP.AsymmetricProverDelayerCore
import PNP.IndependentSetAndVertexCoverCNFCore
import PNP.ExpanderSoSLowerBounds

/-!
# Pitassi–Segerlind Decision-Tree-to-`LS`/`LS₊` Lifts, Centroid Extraction, & FGLSS Reduction

This module builds the four general lifting and reduction engines underlying Pitassi and
Segerlind's exponential lower bounds and integrality gaps for tree-like Lovász–Schrijver
procedures (*SIAM J. Comput.* 41(1):128–159, 2012):

1. **Protection-Matrix Prover–Delayer Adversary Games (`Section 1`):**
   - `ProtectionDelayer r linearOnly cnf` and `AsymProtectionDelayer r linearOnly cnf`:
     symmetric and additive-mass prover–delayer games whose leaf obstruction is witnessed
     directly by `LSPolytope r` or `LSPlusMatPolytope r` protection matrices, yielding
     unconditional `2 ^ pot` and mass lower bounds on `TreeLSBranchProof r` and
     `TreeLSPlusBranchProof r` without invoking communication complexity.
2. **Universal `SoS` & `SA` Pseudo-Expectation to Branch-and-Project Lifts (`Section 2`):**
   - `sosPseudo_to_treeLSPlusBranch_exp_lb`: any degree-`D` `SoSPseudoExpectation D cnf`
     forces every `TreeLSPlusBranchProof r cnf` to have at least `2 ^ ((D - (2 * r + 2)) / 2)`
     leaves.
   - `saPseudo_to_lsPolytope` and `saPseudo_to_treeLSBranch_exp_lb`: any degree-`d`
     `SAPseudoExpectation d cnf` projects into `LSPolytope r (cnfToPolySystem cnf)` for
     `r + 1 ≤ d` and forces every `TreeLSBranchProof r cnf` to have at least
     `2 ^ (d - (r + 1))` leaves.
   - `conditionIdem`: higher-degree idempotent conditioning on `SoSPseudoExpectation D cnf`
     (for degree-`≤ W` idempotents `y`, losing `2 * W` degrees), used for Vertex Cover
     pushforward invariance.
3. **Syntactic `TreeLS0` & Single-Variable-Lift `TreeLS₊` Centroid Compilation (`Section 3`):**
   - `qLineqToCPLineq`: exact denominator clearing from rational `QLineq n` to integer
     `CPLineq n`, preserving Boolean evaluation identically.
   - `TreeLSPlusTree.SingleVarLift`: single-variable lift discipline allowing arbitrary PSD
     square cuts (strictly subsuming `TreeLS0Proof`).
   - `singleVarLift_to_thresholdDT` and `singleVarLift_to_realProtocol`: exact ternary
     centroid compilation (`3/4` leaf contraction) from any `SingleVarLift` `TreeLSPlusProof`
     (hence any `TreeLS0Proof`) into a `ThresholdDT n` and two-party `RealProtocol` of depth
     `d` satisfying `2 ^ ((d - 3) / 3) ≤ π.tree.leaves`, with no weight restriction.
4. **Objective-Bound Branch Certificates & the FGLSS Reduction (`Section 4`):**
   - `LSBranchOptProof r linearOnly cnf obj B`: branch-and-project `LS` / `LS₊` trees
     certifying a linear objective lower bound `∑_u obj u * x_u ≥ B` over `cnf`, with
     `OptProtectionDelayer` proving exponential leaf lower bounds whenever protected fractional
     solutions stay strictly below `B`.
   - `fglssGraph M b` and `vcEdgeCNF G`: the FGLSS graph reduction from any `𝔽₂` linear
     system `M x = b` to Vertex Cover, with exact integral lower bound
     `N - maxSatF2 M b ≤ C.card` for every vertex cover `C`.
   - `fglss_pushforward_sosPseudo` and `fglss_treeLSPlusBranch_vc_gap_lb`: polynomial
     pushforward lifting any degree-`D` `SoSPseudoExpectation D (f2LinearSystemCNF M b)`
     (row weight `≤ W`) into a degree-`(D / W - 1)` `SoSPseudoExpectation` for
     `vcEdgeCNF (fglssGraph M b)` with exact fractional cover value `N - m` invariant under
     all branch conditionings, yielding exponential `2 ^ Ω(D / W)` lower bounds on any
     `LSBranchOptProof` certifying `∑ x_u ≥ N - m + δ` (`δ > 0`).

## References

- Toniann Pitassi and Nathan Segerlind (2012), *"Exponential Lower Bounds and Integrality
  Gaps for Tree-Like Lovász–Schrijver Procedures"*, *SIAM J. Comput.* 41(1):128–159
  (`doi:10.1137/100816833`).
- Russell Impagliazzo, Toniann Pitassi, and Alasdair Urquhart (1994), *"Upper and lower
  bounds for tree-like cutting planes proofs"*, *LICS 1994*, pp. 220–228.
- Uriel Feige, Shafi Goldwasser, László Lovász, Shmuel Safra, and Mario Szegedy (1996),
  *"Interactive proofs and the hardness of approximating cliques"*, *J. ACM* 43(2):268–292.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PitassiSegerlindDecisionTreeToLSLift

open PNP.FiniteSearch (Assignment)
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize (parityClausesAux parityClausesAux_eval xorList)
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.BoundedDepthFregeAndInterpolation (CPLineq)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval)
open PNP.AtseriasHakoniemiSizeDegree hiding assignSet
open PNP.ChvatalGomoryRankCore (PolySystem assignToRat cnfToPolySystem)
open PNP.LovaszSchrijverPSDCore
open PNP.CliqueCardinalityLSPlusSeparation (LSPolytope)
open PNP.LSAndLSPlusDAGProofCore (QLineq qSum)
open PNP.LSPlusSemidefiniteCore
open PNP.LSPlusProtectionAndPHPLowerBound
open PNP.TreeLikeLSAndProtectionMatrixCore
open PNP.TreeCPCommunicationCore
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec)
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.AC02FregeWRPBarrier (f2LinearSystemCNF)
open PNP.ExpanderSoSLowerBounds

/-! ## Section 1: Protection-Matrix Prover–Delayer Adversary Games -/

/-- Every `LSBranchTree n` has at least `1` leaf. -/
theorem lsBranchTree_leaves_pos {n : Nat} (t : LSBranchTree n) : 1 ≤ t.leaves := by
  induction t with
  | leaf _ _ _ => simp [LSBranchTree.leaves]
  | branch _ _ _ ihL _ =>
      dsimp only [LSBranchTree.leaves]
      omega

/-- Every `LSBranchTree n` has `t.leaves ≤ t.size`. -/
theorem lsBranchTree_leaves_le_size {n : Nat} (t : LSBranchTree n) : t.leaves ≤ t.size := by
  induction t with
  | leaf _ _ _ =>
      dsimp only [LSBranchTree.leaves, LSBranchTree.size]
      omega
  | branch _ _ _ ihL ihR =>
      dsimp only [LSBranchTree.leaves, LSBranchTree.size]
      omega

/-- Symmetric protection-matrix Prover–Delayer adversary for branch-and-project `LS`
(`linearOnly = true`) or `LS₊` (`linearOnly = false`) trees with `≤ r`-round leaves.
Whenever `0 < pot s`, the delayer either forces one branch without losing potential or
survives both branches losing at most `1` unit of potential on each. -/
structure ProtectionDelayer (r : Nat) (linearOnly : Bool) {n : Nat} (cnf : CNF n) where
  -- Internal adversary state space.
  State : Type
  -- Initial state at the empty partial assignment.
  init : State
  -- Compatibility invariant linking adversary state and branch path `ρ`.
  inv : State → PartialAssign n → Prop
  -- Potential measuring guaranteed remaining binary branching depth.
  pot : State → Nat
  -- Initial state satisfies the invariant at `emptyAssign n`.
  init_inv : inv init (emptyAssign n)
  -- Every invariant state yields a protected point in `N^r` or `N_+^r` agreeing with `ρ`.
  protect : ∀ s ρ, inv s ρ →
    ∃ x : Fin n → ℚ, AgreeOn x ρ ∧
      (if linearOnly then LSPolytope r (cnfToPolySystem cnf) x
       else LSPlusMatPolytope r (cnfToPolySystem cnf) x)
  -- Transition on any unassigned variable `v` when `0 < pot s`.
  step : ∀ s ρ, inv s ρ → 0 < pot s → ∀ v : Fin n, ρ v = none →
    (∃ sF, inv sF (assignSet ρ v false) ∧ pot s ≤ pot sF) ∨
    (∃ sT, inv sT (assignSet ρ v true) ∧ pot s ≤ pot sT) ∨
    (∃ sF sT, inv sF (assignSet ρ v false) ∧ inv sT (assignSet ρ v true) ∧
      pot s ≤ pot sF + 1 ∧ pot s ≤ pot sT + 1)

/-- Core inductive exponential leaf lower bound from a `ProtectionDelayer`. -/
theorem protectionDelayer_branch_exp_lb {r n : Nat} {linearOnly : Bool} {cnf : CNF n}
    (D : ProtectionDelayer r linearOnly cnf) :
    ∀ (t : LSBranchTree n) (ρ : PartialAssign n) (s : D.State),
      t.Valid cnf r linearOnly ρ → D.inv s ρ → 2 ^ (D.pot s) ≤ t.leaves
  | .leaf δ pen deriv, ρ, s, hv, hinv => by
      exfalso
      obtain ⟨x, hag, hprot⟩ := D.protect s ρ hinv
      cases linearOnly with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hprot
          exact treeLSPlusBranch_leaf_obstructed hv hag hprot
      | true =>
          simp only [↓reduceIte] at hprot
          exact treeLSBranch_leaf_obstructed hv hag hprot
  | .branch v l rt, ρ, s, ⟨hnone, hvL, hvR⟩, hinv => by
      by_cases hp0 : D.pot s = 0
      · rw [hp0, Nat.pow_zero]
        exact lsBranchTree_leaves_pos (.branch v l rt)
      · have hpos : 0 < D.pot s := Nat.pos_of_ne_zero hp0
        rcases D.step s ρ hinv hpos v hnone with
          ⟨sF, hinvF, hleF⟩ | ⟨sT, hinvT, hleT⟩ | ⟨sF, sT, hinvF, hinvT, hleF, hleT⟩
        · have ihL := protectionDelayer_branch_exp_lb D l (assignSet ρ v false) sF hvL hinvF
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hleF
          dsimp only [LSBranchTree.leaves]
          omega
        · have ihR := protectionDelayer_branch_exp_lb D rt (assignSet ρ v true) sT hvR hinvT
          have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hleT
          dsimp only [LSBranchTree.leaves]
          omega
        · have ihL := protectionDelayer_branch_exp_lb D l (assignSet ρ v false) sF hvL hinvF
          have ihR := protectionDelayer_branch_exp_lb D rt (assignSet ρ v true) sT hvR hinvT
          obtain ⟨k, hk⟩ : ∃ k, D.pot s = k + 1 := ⟨D.pot s - 1, by omega⟩
          have hpowF : 2 ^ k ≤ 2 ^ D.pot sF :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          have hpowT : 2 ^ k ≤ 2 ^ D.pot sT :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
          rw [hk, Nat.pow_succ]
          dsimp only [LSBranchTree.leaves]
          omega

/-- Exponential leaf and size lower bound for `TreeLSPlusBranchProof r cnf` from a
`ProtectionDelayer r false cnf`. -/
theorem protectionDelayer_treeLSPlusBranch_exp_lb {r n : Nat} {cnf : CNF n}
    (D : ProtectionDelayer r false cnf) (π : TreeLSPlusBranchProof r cnf) :
    2 ^ (D.pot D.init) ≤ π.tree.leaves ∧ 2 ^ (D.pot D.init) ≤ π.tree.size := by
  have hl := protectionDelayer_branch_exp_lb D π.tree (emptyAssign n) D.init π.valid D.init_inv
  exact ⟨hl, Nat.le_trans hl (lsBranchTree_leaves_le_size π.tree)⟩

/-- Exponential leaf and size lower bound for `TreeLSBranchProof r cnf` from a
`ProtectionDelayer r true cnf`. -/
theorem protectionDelayer_treeLSBranch_exp_lb {r n : Nat} {cnf : CNF n}
    (D : ProtectionDelayer r true cnf) (π : TreeLSBranchProof r cnf) :
    2 ^ (D.pot D.init) ≤ π.tree.leaves ∧ 2 ^ (D.pot D.init) ≤ π.tree.size := by
  have hl := protectionDelayer_branch_exp_lb D π.tree (emptyAssign n) D.init π.valid D.init_inv
  exact ⟨hl, Nat.le_trans hl (lsBranchTree_leaves_le_size π.tree)⟩

/-- Additive-mass (asymmetric) protection-matrix Prover–Delayer adversary for branch-and-project
`LS` or `LS₊` refutations, supporting super-exponential / unbalanced bounds (`mass s ≤ mass sF + mass sT`). -/
structure AsymProtectionDelayer (r : Nat) (linearOnly : Bool) {n : Nat} (cnf : CNF n) where
  -- Internal adversary state space.
  State : Type
  -- Initial state at `emptyAssign n`.
  init : State
  -- Compatibility invariant with branch path `ρ`.
  inv : State → PartialAssign n → Prop
  -- Additive leaf-count lower-bound mass.
  mass : State → Nat
  -- Initial invariant witness.
  init_inv : inv init (emptyAssign n)
  -- Protection-matrix witness obstructing leaves at every invariant state.
  protect : ∀ s ρ, inv s ρ →
    ∃ x : Fin n → ℚ, AgreeOn x ρ ∧
      (if linearOnly then LSPolytope r (cnfToPolySystem cnf) x
       else LSPlusMatPolytope r (cnfToPolySystem cnf) x)
  -- Subadditive transition on any unassigned variable `v` when `1 < mass s`.
  step : ∀ s ρ, inv s ρ → 1 < mass s → ∀ v : Fin n, ρ v = none →
    (∃ sF, inv sF (assignSet ρ v false) ∧ mass s ≤ mass sF) ∨
    (∃ sT, inv sT (assignSet ρ v true) ∧ mass s ≤ mass sT) ∨
    (∃ sF sT, inv sF (assignSet ρ v false) ∧ inv sT (assignSet ρ v true) ∧
      mass s ≤ mass sF + mass sT)

/-- Leaf lower bound from an `AsymProtectionDelayer`. -/
theorem asymProtectionDelayer_branch_lb {r n : Nat} {linearOnly : Bool} {cnf : CNF n}
    (D : AsymProtectionDelayer r linearOnly cnf) :
    ∀ (t : LSBranchTree n) (ρ : PartialAssign n) (s : D.State),
      t.Valid cnf r linearOnly ρ → D.inv s ρ → D.mass s ≤ t.leaves
  | .leaf δ pen deriv, ρ, s, hv, hinv => by
      exfalso
      obtain ⟨x, hag, hprot⟩ := D.protect s ρ hinv
      cases linearOnly with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hprot
          exact treeLSPlusBranch_leaf_obstructed hv hag hprot
      | true =>
          simp only [↓reduceIte] at hprot
          exact treeLSBranch_leaf_obstructed hv hag hprot
  | .branch v l rt, ρ, s, ⟨hnone, hvL, hvR⟩, hinv => by
      by_cases hm1 : D.mass s ≤ 1
      · exact Nat.le_trans hm1 (lsBranchTree_leaves_pos (.branch v l rt))
      · have hmgt : 1 < D.mass s := Nat.lt_of_not_ge hm1
        rcases D.step s ρ hinv hmgt v hnone with
          ⟨sF, hinvF, hleF⟩ | ⟨sT, hinvT, hleT⟩ | ⟨sF, sT, hinvF, hinvT, hsum⟩
        · have ihL := asymProtectionDelayer_branch_lb D l (assignSet ρ v false) sF hvL hinvF
          dsimp only [LSBranchTree.leaves]
          omega
        · have ihR := asymProtectionDelayer_branch_lb D rt (assignSet ρ v true) sT hvR hinvT
          dsimp only [LSBranchTree.leaves]
          omega
        · have ihL := asymProtectionDelayer_branch_lb D l (assignSet ρ v false) sF hvL hinvF
          have ihR := asymProtectionDelayer_branch_lb D rt (assignSet ρ v true) sT hvR hinvT
          dsimp only [LSBranchTree.leaves]
          omega

/-! ## Section 2: Universal `SoS` & `SA` Pseudo-Expectation to Branch-and-Project Lifts -/

/-- Helper: Boolean evaluation of `QMLPoly.var v`. -/
private theorem qmlPoly_evalQ_var {n : Nat} (v : Fin n) (a : Assignment n) :
    (QMLPoly.var v).evalQ a = if a v then 1 else 0 := by
  dsimp only [QMLPoly.var, QMLPoly.evalQ, monoEvalQ, Monomial.var, Monomial.eval]
  simp [ratSum]

/-- Helper: Boolean evaluation of `p.sub q`. -/
private theorem qmlPoly_evalQ_sub {n : Nat} (p q : QMLPoly n) (a : Assignment n) :
    (p.sub q).evalQ a = p.evalQ a - q.evalQ a := by
  dsimp only [QMLPoly.sub, QMLPoly.neg]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
  ring

/-- Helper: degree bound on `p.sub q`. -/
private theorem qmlPoly_maxDeg_sub_le {n : Nat} (p q : QMLPoly n) :
    (p.sub q).maxDeg ≤ max p.maxDeg q.maxDeg := by
  dsimp only [QMLPoly.sub, QMLPoly.neg]
  exact Nat.le_trans (QMLPoly.maxDeg_add_le _ _)
    (max_le_max (le_refl _) (QMLPoly.maxDeg_scale_le (-1) q))

/-- Helper: `QMLPoly.ofLit ⟨v, true⟩` is equivalent to `QMLPoly.var v`. -/
private theorem ofLit_true_equiv_var {n : Nat} (v : Fin n) :
    (QMLPoly.ofLit ⟨v, true⟩).Equiv (QMLPoly.var v) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, qmlPoly_evalQ_var]
  simp [Lit.eval]

/-- Helper: `QMLPoly.ofLit ⟨v, false⟩` is equivalent to `(QMLPoly.one n).sub (QMLPoly.var v)`. -/
private theorem ofLit_false_equiv_one_sub_var {n : Nat} (v : Fin n) :
    (QMLPoly.ofLit ⟨v, false⟩).Equiv ((QMLPoly.one n).sub (QMLPoly.var v)) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, qmlPoly_evalQ_sub, QMLPoly.evalQ_one,
    qmlPoly_evalQ_var]
  cases h : a v <;> simp [Lit.eval, h]

/-- Helper: `E.eval (QMLPoly.ofLit ⟨u, !b⟩) = 0` forces `E.eval (QMLPoly.var u)` to equal
`if b then 1 else 0`. -/
private theorem sosPseudo_var_eq_of_negLit_zero {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (u : Fin n) (b : Bool)
    (hz : E.eval (QMLPoly.ofLit ⟨u, !b⟩) = 0) :
    E.eval (QMLPoly.var u) = (if b then 1 else 0) := by
  cases b with
  | false =>
      simp only [Bool.not_false] at hz
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← E.eval_eq_of_equiv (ofLit_true_equiv_var u)]
      exact hz
  | true =>
      simp only [Bool.not_true] at hz
      simp only [↓reduceIte]
      have hsum := E.eval_pos_add_neg u
      rw [hz, add_zero, E.eval_eq_of_equiv (ofLit_true_equiv_var u)] at hsum
      exact hsum

/-- Conditioning `E : SoSPseudoExpectation D cnf` on a positive literal `⟨v, true⟩` (`x_v`)
preserves partial-assignment compatibility and sets `v ↦ true`. -/
private theorem sosPseudo_respectsPartial_restrictTrue {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (hD : 2 ≤ D) (v : Fin n)
    (hpos : 0 < E.eval (QMLPoly.ofLit ⟨v, true⟩))
    {ρ : PartialAssign n}
    (hρ : ∀ u b, ρ u = some b → E.eval (QMLPoly.ofLit ⟨u, !b⟩) = 0) :
    ∀ u b, assignSet ρ v true u = some b →
      (E.restrictTrue hD v hpos).eval (QMLPoly.ofLit ⟨u, !b⟩) = 0 := by
  intro u b hub
  by_cases huv : u = v
  · subst huv
    simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
    subst hub
    unfold SoSPseudoExpectation.restrictTrue
    rw [SoSPseudoExpectation.condition_eval]
    simp only [Bool.not_true]
    have hmul : ((QMLPoly.ofLit ⟨u, true⟩).mul (QMLPoly.ofLit ⟨u, false⟩)).Equiv
        (QMLPoly.zero n) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [QMLPoly.evalQ_mul, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval,
        QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, QMLPoly.evalQ_zero]
      cases a u <;> simp [Lit.eval]
    rw [E.eval_eq_of_equiv hmul]
    simp [SoSPseudoExpectation.eval, evalLinearQ_zero]
  · simp only [assignSet, huv, ↓reduceIte] at hub
    unfold SoSPseudoExpectation.restrictTrue
    rw [SoSPseudoExpectation.condition_eval]
    have h1 : E.eval ((QMLPoly.ofLit ⟨u, !b⟩).mul (QMLPoly.ofLit ⟨v, true⟩)) = 0 :=
      sosPseudo_zero_idem_annihilates E (QMLPoly.ofLit ⟨u, !b⟩)
        (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) (hρ u b hub)
        (QMLPoly.ofLit ⟨v, true⟩) (by have := QMLPoly.maxDeg_ofLit_le ⟨v, true⟩; omega)
    rw [E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv _ _), h1, zero_div]

/-- Conditioning `E : SoSPseudoExpectation D cnf` on a negative literal `⟨v, false⟩` (`1 - x_v`)
preserves partial-assignment compatibility and sets `v ↦ false`. -/
private theorem sosPseudo_respectsPartial_restrictFalse {n D : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (hD : 2 ≤ D) (v : Fin n)
    (hpos : 0 < E.eval (QMLPoly.ofLit ⟨v, false⟩))
    {ρ : PartialAssign n}
    (hρ : ∀ u b, ρ u = some b → E.eval (QMLPoly.ofLit ⟨u, !b⟩) = 0) :
    ∀ u b, assignSet ρ v false u = some b →
      (E.restrictFalse hD v hpos).eval (QMLPoly.ofLit ⟨u, !b⟩) = 0 := by
  intro u b hub
  by_cases huv : u = v
  · subst huv
    simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
    subst hub
    unfold SoSPseudoExpectation.restrictFalse
    rw [SoSPseudoExpectation.condition_eval]
    simp only [Bool.not_false]
    have hmul : ((QMLPoly.ofLit ⟨u, false⟩).mul (QMLPoly.ofLit ⟨u, true⟩)).Equiv
        (QMLPoly.zero n) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [QMLPoly.evalQ_mul, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval,
        QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval, QMLPoly.evalQ_zero]
      cases a u <;> simp [Lit.eval]
    rw [E.eval_eq_of_equiv hmul]
    simp [SoSPseudoExpectation.eval, evalLinearQ_zero]
  · simp only [assignSet, huv, ↓reduceIte] at hub
    unfold SoSPseudoExpectation.restrictFalse
    rw [SoSPseudoExpectation.condition_eval]
    have h1 : E.eval ((QMLPoly.ofLit ⟨u, !b⟩).mul (QMLPoly.ofLit ⟨v, false⟩)) = 0 :=
      sosPseudo_zero_idem_annihilates E (QMLPoly.ofLit ⟨u, !b⟩)
        (QMLPoly.maxDeg_ofLit_le _) (QMLPoly.ofLit_mul_self_equiv _) (hρ u b hub)
        (QMLPoly.ofLit ⟨v, false⟩) (by have := QMLPoly.maxDeg_ofLit_le ⟨v, false⟩; omega)
    rw [E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv _ _), h1, zero_div]

/-- Construct a `ProtectionDelayer r false cnf` directly from any `SoSPseudoExpectation D cnf`
with `2 * r + 2 ≤ D`. Potential is `(D - (2 * r + 2)) / 2`. -/
def sosPseudoToProtectionDelayer {n D : Nat} {cnf : CNF n} (r : Nat)
    (E : SoSPseudoExpectation D cnf) (hD : 2 * r + 2 ≤ D) :
    ProtectionDelayer r false cnf where
  State := Σ d : Nat, SoSPseudoExpectation d cnf
  init := ⟨D, E⟩
  inv := fun ⟨d, E'⟩ ρ =>
    2 * r + 2 ≤ d ∧ ∀ u b, ρ u = some b → E'.eval (QMLPoly.ofLit ⟨u, !b⟩) = 0
  pot := fun ⟨d, _⟩ => (d - (2 * r + 2)) / 2
  init_inv := ⟨hD, fun _ _ h => by simp [emptyAssign] at h⟩
  protect := fun ⟨d, E'⟩ ρ ⟨hd, hρ⟩ => by
    refine ⟨fun i => E'.eval (QMLPoly.var i), ?_, ?_⟩
    · intro u b hub
      exact sosPseudo_var_eq_of_negLit_zero E' u b (hρ u b hub)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact sosPseudo_to_lsPlusMatPolytope E' hd
  step := fun ⟨d, E'⟩ ρ ⟨hd, hρ⟩ hpot v _ => by
    have hd2 : 2 ≤ d := by omega
    have hnnT : 0 ≤ E'.eval (QMLPoly.ofLit ⟨v, true⟩) := E'.eval_ofLit_nonneg hd2 ⟨v, true⟩
    have hnnF : 0 ≤ E'.eval (QMLPoly.ofLit ⟨v, false⟩) := E'.eval_ofLit_nonneg hd2 ⟨v, false⟩
    by_cases hT0 : E'.eval (QMLPoly.ofLit ⟨v, true⟩) = 0
    · left
      refine ⟨⟨d, E'⟩, ⟨hd, fun u b hub => ?_⟩, le_refl _⟩
      by_cases huv : u = v
      · subst huv
        simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
        subst hub; exact hT0
      · simp only [assignSet, huv, ↓reduceIte] at hub
        exact hρ u b hub
    · by_cases hF0 : E'.eval (QMLPoly.ofLit ⟨v, false⟩) = 0
      · right; left
        refine ⟨⟨d, E'⟩, ⟨hd, fun u b hub => ?_⟩, le_refl _⟩
        by_cases huv : u = v
        · subst huv
          simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
          subst hub; exact hF0
        · simp only [assignSet, huv, ↓reduceIte] at hub
          exact hρ u b hub
      · right; right
        have hposT : 0 < E'.eval (QMLPoly.ofLit ⟨v, true⟩) := lt_of_le_of_ne hnnT (Ne.symm hT0)
        have hposF : 0 < E'.eval (QMLPoly.ofLit ⟨v, false⟩) := lt_of_le_of_ne hnnF (Ne.symm hF0)
        dsimp only at hpot
        have hd4 : 2 * r + 4 ≤ d := by omega
        refine ⟨⟨d - 2, E'.restrictFalse hd2 v hposF⟩, ⟨d - 2, E'.restrictTrue hd2 v hposT⟩,
          ⟨by omega, sosPseudo_respectsPartial_restrictFalse E' hd2 v hposF hρ⟩,
          ⟨by omega, sosPseudo_respectsPartial_restrictTrue E' hd2 v hposT hρ⟩,
          by dsimp only; omega, by dsimp only; omega⟩

/-- **Universal `SoS`-Degree to Branch-and-Project `LS₊` Exponential Lower Bound
(`sosPseudo_to_treeLSPlusBranch_exp_lb`):**
Every degree-`D` `SoSPseudoExpectation D cnf` forces every `TreeLSPlusBranchProof r cnf` to
have at least `2 ^ ((D - (2 * r + 2)) / 2)` leaves (and nodes). -/
theorem sosPseudo_to_treeLSPlusBranch_exp_lb {n D r : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (π : TreeLSPlusBranchProof r cnf) :
    2 ^ ((D - (2 * r + 2)) / 2) ≤ π.tree.leaves ∧
    2 ^ ((D - (2 * r + 2)) / 2) ≤ π.tree.size := by
  by_cases hD : 2 * r + 2 ≤ D
  · exact protectionDelayer_treeLSPlusBranch_exp_lb (sosPseudoToProtectionDelayer r E hD) π
  · have hz : (D - (2 * r + 2)) / 2 = 0 := by omega
    rw [hz, Nat.pow_zero]
    exact ⟨lsBranchTree_leaves_pos π.tree,
      Nat.le_trans (lsBranchTree_leaves_pos π.tree) (lsBranchTree_leaves_le_size π.tree)⟩

/-- Helper: `evalPointQ` of `q : QMLPoly n` (`qmlSemDeg q ≤ 1`) at
`fun i => E.eval (MLPoly.var i)` agrees with `evalLinearQ E.mono q`. -/
private theorem evalPointQ_eq_saPseudo_evalQ {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) {q : QMLPoly n} (hq : qmlSemDeg q ≤ 1) :
    evalPointQ (fun i => E.eval (MLPoly.var i)) q = evalLinearQ E.mono q := by
  have hexp := qmlPoly_semDeg_le_one_equiv_affineForm hq
  rw [evalLinearQ_eq_of_equiv E.mono hexp]
  dsimp only [AffineForm.toQMLPoly, AffineForm.ofQMLPoly]
  rw [evalLinearQ_add]
  have hconst : evalLinearQ E.mono (QMLPoly.const n (q.coeff (Monomial.one n))) =
      q.coeff (Monomial.one n) := by
    rw [evalLinearQ_const, E.mono_one, mul_one]
  rw [hconst]
  dsimp only [evalPointQ]
  congr 1
  have hfold : ∀ xs : List (Fin n),
      ratSum xs (fun i => q.coeff (Monomial.var i) * E.eval (MLPoly.var i)) =
      evalLinearQ E.mono (xs.foldr (fun i acc => ((QMLPoly.var i).scale (q.coeff (Monomial.var i))).add acc)
        (QMLPoly.zero n)) := by
    intro xs
    induction xs with
    | nil => simp [ratSum, evalLinearQ_zero]
    | cons i rest ih =>
        simp only [ratSum_cons, List.foldr_cons, evalLinearQ_add, evalLinearQ_scale, ih]
        congr 2
  exact hfold (List.finRange n)

/-- Helper: `MLPoly.var v` is equivalent to `litPoly ⟨v, true⟩`. -/
private theorem mlVar_equiv_litPoly_true {n : Nat} (v : Fin n) :
    (MLPoly.var v).Equiv (litPoly ⟨v, true⟩) := by
  intro m
  simp [MLPoly.var, litPoly]

/-- Helper: `litPoly ⟨v, false⟩` is equivalent to `(MLPoly.one n).add ((MLPoly.var v).scale (-1))`. -/
private theorem litPoly_false_equiv_one_sub_var {n : Nat} (v : Fin n) :
    (litPoly ⟨v, false⟩).Equiv ((MLPoly.one n).add ((MLPoly.var v).scale (-1))) := by
  intro m
  rw [MLPoly.coeff_add, MLPoly.coeff_scale]
  dsimp only [litPoly, MLPoly.one, MLPoly.var, MLPoly.const, MLPoly.ofMono, MLPoly.coeff]
  change intSum [(Monomial.one n, 1), (Monomial.var v, -1)] (fun mc => if mc.1 = m then mc.2 else 0) =
    intSum [(Monomial.one n, 1)] (fun mc => if mc.1 = m then mc.2 else 0) +
    (-1) * intSum [(Monomial.var v, 1)] (fun mc => if mc.1 = m then mc.2 else 0)
  simp only [intSum_cons, intSum_nil]
  split_ifs <;> omega

/-- Helper: `p.mul (q.scale c)` is equivalent to `(p.mul q).scale c`. -/
private theorem mlPoly_mul_scale_equiv {n : Nat} (c : Int) (p q : MLPoly n) :
    (p.mul (q.scale c)).Equiv ((p.mul q).scale c) :=
  (MLPoly.mul_comm_equiv p (q.scale c)).trans
    ((MLPoly.scale_mul_equiv c q p).trans (MLPoly.equiv_scale c (MLPoly.mul_comm_equiv q p)))

/-- **Sherali–Adams Pseudo-Expectation to `N^r` Linear `LS` Polytope (`saPseudo_to_lsPolytope`):**
Every degree-`d` `SAPseudoExpectation d cnf` with `r + 1 ≤ d` projects directly to a
surviving point `fun i => E.eval (MLPoly.var i)` in `LSPolytope r (cnfToPolySystem cnf)`. -/
theorem saPseudo_to_lsPolytope : ∀ {n r d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf), r + 1 ≤ d →
    LSPolytope r (cnfToPolySystem cnf) (fun i => E.eval (MLPoly.var i))
  | n, 0, d, cnf, E, hd => by
      refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
      · have hnn := saPseudo_eval_litPoly_nonneg E (by omega) ⟨i, true⟩
        dsimp only [SAPseudoExpectation.eval] at hnn ⊢
        rw [← evalLinear_eq_of_equiv E.mono (mlVar_equiv_litPoly_true i)] at hnn
        exact hnn
      · have hnn := saPseudo_eval_litPoly_nonneg E (by omega) ⟨i, false⟩
        have hsum := saPseudo_eval_pos_add_neg E i
        dsimp only [SAPseudoExpectation.eval] at hnn hsum ⊢
        rw [← evalLinear_eq_of_equiv E.mono (mlVar_equiv_litPoly_true i)] at hsum
        linarith
      · intro l hl
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
        rw [← evalPointQ_cpLineqToQMLPoly_nonneg_iff]
        rw [← evalPointQ_eq_of_equiv _ (ofClause_equiv_cpLineqToQMLPoly c)]
        have hsd : qmlSemDeg (QMLPoly.ofClause c) ≤ 1 := by
          refine le_trans (qmlSemDeg_le_maxDeg _) (le_trans (QMLPoly.maxDeg_ofClause_le c) ?_)
          dsimp only [clauseAxDeg]; split_ifs <;> omega
        rw [evalPointQ_eq_saPseudo_evalQ E hsd]
        dsimp only [QMLPoly.ofClause]
        rw [evalLinearQ_ofMLPoly]
        have hax := E.axiom_nonneg c hc (JuntaTerm.one n) (by
          have h1 : clauseAxDeg c ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
          simp [JuntaTerm.deg_one]; omega)
        have hmul : ((JuntaTerm.one n).toMLPoly.mul (clausePoly c)).Equiv (clausePoly c) := by
          rw [JuntaTerm.toMLPoly_one]
          exact MLPoly.one_mul_equiv _
        rw [evalLinear_eq_of_equiv E.mono hmul] at hax
        exact hax
  | n, r' + 1, d, cnf, E, hd => by
      let Y : Fin (n + 1) → Fin (n + 1) → ℚ :=
        Fin.cases (Fin.cases 1 (fun j => E.eval (MLPoly.var j)))
          (fun i => Fin.cases (E.eval (MLPoly.var i))
            (fun j => E.eval ((MLPoly.var i).mul (MLPoly.var j))))
      refine ⟨Y, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro a b
        cases a using Fin.cases with
        | zero =>
            cases b using Fin.cases with
            | zero => rfl
            | succ j => rfl
        | succ i =>
            cases b using Fin.cases with
            | zero => rfl
            | succ j =>
                dsimp only [Y]
                simp only [Fin.cases_succ]
                exact evalLinear_eq_of_equiv E.mono (MLPoly.mul_comm_equiv _ _)
      · rfl
      · intro i
        refine ⟨rfl, rfl, ?_⟩
        dsimp only [Y]
        simp only [Fin.cases_succ]
        have hsq : ((MLPoly.var i).mul (MLPoly.var i)).Equiv (MLPoly.var i) := by
          refine (MLPoly.equiv_mul (mlVar_equiv_litPoly_true i)
            (mlVar_equiv_litPoly_true i)).trans ?_
          refine (litPoly_mul_self_equiv ⟨i, true⟩).trans (mlVar_equiv_litPoly_true i).symm
        exact evalLinear_eq_of_equiv E.mono hsq
      · refine ⟨zero_le_one, fun i => ?_, fun _ => ?_⟩
        · dsimp only [Y]; simp only [Fin.cases_succ, Fin.cases_zero]
          have hnnT := saPseudo_eval_litPoly_nonneg E (by omega) ⟨i, true⟩
          have hnnF := saPseudo_eval_litPoly_nonneg E (by omega) ⟨i, false⟩
          have hsum := saPseudo_eval_pos_add_neg E i
          dsimp only [SAPseudoExpectation.eval] at hnnT hnnF hsum ⊢
          rw [← evalLinear_eq_of_equiv E.mono (mlVar_equiv_litPoly_true i)] at hnnT hsum
          exact ⟨hnnT, by linarith⟩
        · have hfun : (fun j : Fin n => Y j.succ 0 / Y 0 0) = (fun j => E.eval (MLPoly.var j)) := by
            funext j; dsimp only [Y]; simp
          rw [hfun]
          exact saPseudo_to_lsPolytope E (by omega)
      · intro j
        have hnn : 0 ≤ E.eval (litPoly ⟨j, true⟩) :=
          saPseudo_eval_litPoly_nonneg E (by omega) ⟨j, true⟩
        have heqj : Y 0 j.succ = E.eval (litPoly ⟨j, true⟩) := by
          dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ]
          exact evalLinear_eq_of_equiv E.mono (mlVar_equiv_litPoly_true j)
        have heqj' : Y j.succ 0 = E.eval (litPoly ⟨j, true⟩) := by
          dsimp only [Y]; simp only [Fin.cases_succ, Fin.cases_zero]
          exact evalLinear_eq_of_equiv E.mono (mlVar_equiv_litPoly_true j)
        refine ⟨by rw [heqj]; exact hnn, fun i => ?_, fun hpos => ?_⟩
        · dsimp only [Y]; simp only [Fin.cases_succ, Fin.cases_zero]
          have hnn1 : 0 ≤ E.eval ((JuntaTerm.ofLit ⟨i, true⟩).mul (JuntaTerm.ofLit ⟨j, true⟩)).toMLPoly :=
            E.junta_nonneg _ (by
              have := JuntaTerm.deg_mul_le (JuntaTerm.ofLit ⟨i, true⟩) (JuntaTerm.ofLit ⟨j, true⟩)
              simp [JuntaTerm.deg_ofLit] at this; omega)
          have hnn2 : 0 ≤ E.eval ((JuntaTerm.ofLit ⟨i, false⟩).mul (JuntaTerm.ofLit ⟨j, true⟩)).toMLPoly :=
            E.junta_nonneg _ (by
              have := JuntaTerm.deg_mul_le (JuntaTerm.ofLit ⟨i, false⟩) (JuntaTerm.ofLit ⟨j, true⟩)
              simp [JuntaTerm.deg_ofLit] at this; omega)
          have hm1 : (((JuntaTerm.ofLit ⟨i, true⟩).mul (JuntaTerm.ofLit ⟨j, true⟩)).toMLPoly).Equiv
              ((MLPoly.var i).mul (MLPoly.var j)) :=
            (JuntaTerm.toMLPoly_mul_equiv _ _).trans
              (MLPoly.equiv_mul ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (mlVar_equiv_litPoly_true i).symm)
                ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (mlVar_equiv_litPoly_true j).symm))
          have hm2 : (((JuntaTerm.ofLit ⟨i, false⟩).mul (JuntaTerm.ofLit ⟨j, true⟩)).toMLPoly).Equiv
              ((MLPoly.var j).add (((MLPoly.var i).mul (MLPoly.var j)).scale (-1))) := by
            refine (JuntaTerm.toMLPoly_mul_equiv _ _).trans ?_
            refine (MLPoly.equiv_mul
              ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (litPoly_false_equiv_one_sub_var i))
              ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (mlVar_equiv_litPoly_true j).symm)).trans ?_
            refine (MLPoly.add_mul_equiv _ _ _).trans ?_
            exact MLPoly.equiv_add (MLPoly.one_mul_equiv _) (MLPoly.scale_mul_equiv _ _ _)
          dsimp only [SAPseudoExpectation.eval] at hnn1 hnn2 ⊢
          rw [evalLinear_eq_of_equiv E.mono hm1] at hnn1
          rw [evalLinear_eq_of_equiv E.mono hm2, evalLinear_add, evalLinear_scale] at hnn2
          push_cast at hnn2
          exact ⟨hnn1, by linarith⟩
        · have hpos' : 0 < E.eval (litPoly ⟨j, true⟩) := by rw [← heqj]; exact hpos
          have hE' := saPseudo_to_lsPolytope (r := r')
            (saPseudo_condition E (by omega) ⟨j, true⟩ hpos') (by omega)
          have hfun : (fun i : Fin n => Y i.succ j.succ / Y 0 j.succ) =
              (fun i : Fin n => (saPseudo_condition E (by omega) ⟨j, true⟩ hpos').eval
                (MLPoly.var i)) := by
            funext i
            rw [saPseudo_condition_eval, heqj]
            dsimp only [Y]; simp only [Fin.cases_succ]
            congr 1
            have hm : ((MLPoly.var i).mul (MLPoly.var j)).Equiv
                ((litPoly ⟨j, true⟩).mul (MLPoly.var i)) :=
              (MLPoly.mul_comm_equiv _ _).trans
                (MLPoly.equiv_mul (mlVar_equiv_litPoly_true j) (MLPoly.Equiv.refl _))
            exact evalLinear_eq_of_equiv E.mono hm
          rw [hfun]
          exact hE'
      · intro j
        have hnn : 0 ≤ E.eval (litPoly ⟨j, false⟩) :=
          saPseudo_eval_litPoly_nonneg E (by omega) ⟨j, false⟩
        have hsum := saPseudo_eval_pos_add_neg E j
        have heqj : 1 - Y 0 j.succ = E.eval (litPoly ⟨j, false⟩) := by
          dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ, SAPseudoExpectation.eval] at hsum ⊢
          rw [evalLinear_eq_of_equiv E.mono (mlVar_equiv_litPoly_true j)]
          linarith
        refine ⟨by rw [heqj]; exact hnn, fun i => ?_, fun hpos => ?_⟩
        · dsimp only [Y]; simp only [Fin.cases_zero, Fin.cases_succ]
          have hnn1 : 0 ≤ E.eval ((JuntaTerm.ofLit ⟨i, true⟩).mul (JuntaTerm.ofLit ⟨j, false⟩)).toMLPoly :=
            E.junta_nonneg _ (by
              have := JuntaTerm.deg_mul_le (JuntaTerm.ofLit ⟨i, true⟩) (JuntaTerm.ofLit ⟨j, false⟩)
              simp [JuntaTerm.deg_ofLit] at this; omega)
          have hnn2 : 0 ≤ E.eval ((JuntaTerm.ofLit ⟨i, false⟩).mul (JuntaTerm.ofLit ⟨j, false⟩)).toMLPoly :=
            E.junta_nonneg _ (by
              have := JuntaTerm.deg_mul_le (JuntaTerm.ofLit ⟨i, false⟩) (JuntaTerm.ofLit ⟨j, false⟩)
              simp [JuntaTerm.deg_ofLit] at this; omega)
          have hm1 : (((JuntaTerm.ofLit ⟨i, true⟩).mul (JuntaTerm.ofLit ⟨j, false⟩)).toMLPoly).Equiv
              ((MLPoly.var i).add (((MLPoly.var i).mul (MLPoly.var j)).scale (-1))) := by
            refine (JuntaTerm.toMLPoly_mul_equiv _ _).trans ?_
            refine (MLPoly.equiv_mul
              ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (mlVar_equiv_litPoly_true i).symm)
              ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (litPoly_false_equiv_one_sub_var j))).trans ?_
            refine (MLPoly.mul_add_equiv _ _ _).trans ?_
            exact MLPoly.equiv_add (MLPoly.mul_one_equiv _) (mlPoly_mul_scale_equiv _ _ _)
          have hm2 : (((JuntaTerm.ofLit ⟨i, false⟩).mul (JuntaTerm.ofLit ⟨j, false⟩)).toMLPoly).Equiv
              (((MLPoly.one n).add ((MLPoly.var j).scale (-1))).add
                (((MLPoly.var i).add (((MLPoly.var i).mul (MLPoly.var j)).scale (-1))).scale (-1))) := by
            refine (JuntaTerm.toMLPoly_mul_equiv _ _).trans ?_
            refine (MLPoly.equiv_mul
              ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (litPoly_false_equiv_one_sub_var i))
              ((JuntaTerm.toMLPoly_ofLit_equiv _).trans (litPoly_false_equiv_one_sub_var j))).trans ?_
            refine (MLPoly.add_mul_equiv _ _ _).trans ?_
            refine MLPoly.equiv_add (MLPoly.one_mul_equiv _) ?_
            refine (MLPoly.scale_mul_equiv _ _ _).trans (MLPoly.equiv_scale (-1) ?_)
            refine (MLPoly.mul_add_equiv _ _ _).trans ?_
            exact MLPoly.equiv_add (MLPoly.mul_one_equiv _) (mlPoly_mul_scale_equiv _ _ _)
          dsimp only [SAPseudoExpectation.eval] at hnn1 hnn2 ⊢
          rw [evalLinear_eq_of_equiv E.mono hm1, evalLinear_add, evalLinear_scale] at hnn1
          rw [evalLinear_eq_of_equiv E.mono hm2, evalLinear_add, evalLinear_add, evalLinear_scale,
            evalLinear_scale, evalLinear_add, evalLinear_scale, E.norm_one] at hnn2
          push_cast at hnn1 hnn2
          exact ⟨by linarith, by linarith⟩
        · have hpos' : 0 < E.eval (litPoly ⟨j, false⟩) := by rw [← heqj]; exact hpos
          have hE' := saPseudo_to_lsPolytope (r := r')
            (saPseudo_condition E (by omega) ⟨j, false⟩ hpos') (by omega)
          have hfun : (fun i : Fin n => (Y i.succ 0 - Y i.succ j.succ) /
              (1 - Y 0 j.succ)) =
              (fun i : Fin n => (saPseudo_condition E (by omega) ⟨j, false⟩ hpos').eval
                (MLPoly.var i)) := by
            funext i
            rw [saPseudo_condition_eval, heqj]
            dsimp only [Y]; simp only [Fin.cases_succ, Fin.cases_zero]
            congr 1
            have hsub : ((litPoly ⟨j, false⟩).mul (MLPoly.var i)).Equiv
                ((MLPoly.var i).add (((MLPoly.var i).mul (MLPoly.var j)).scale (-1))) := by
              have h2 := MLPoly.equiv_mul (litPoly_false_equiv_one_sub_var j)
                (MLPoly.Equiv.refl (MLPoly.var i))
              have h3 := MLPoly.add_mul_equiv (MLPoly.one n) ((MLPoly.var j).scale (-1)) (MLPoly.var i)
              have h4 := MLPoly.equiv_add (MLPoly.one_mul_equiv (MLPoly.var i))
                ((MLPoly.scale_mul_equiv (-1) (MLPoly.var j) (MLPoly.var i)).trans
                  (MLPoly.equiv_scale (-1) (MLPoly.mul_comm_equiv (MLPoly.var j) (MLPoly.var i))))
              exact h2.trans (h3.trans h4)
            have heval := evalLinear_eq_of_equiv E.mono hsub
            dsimp only [SAPseudoExpectation.eval]
            rw [heval, evalLinear_add, evalLinear_scale]
            simp; ring
          rw [hfun]
          exact hE'

/-- Conditioning a `SAPseudoExpectation d cnf` preserves `PartialAssign` compatibility. -/
private theorem saPseudo_respectsPartial_condition {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (hd : 2 ≤ d) (v : Fin n) (bv : Bool)
    (hpos : 0 < E.eval (litPoly ⟨v, bv⟩))
    {ρ : PartialAssign n}
    (hρ : ∀ u b, ρ u = some b → E.eval (litPoly ⟨u, !b⟩) = 0) :
    ∀ u b, assignSet ρ v bv u = some b →
      (saPseudo_condition E (by omega) ⟨v, bv⟩ hpos).eval (litPoly ⟨u, !b⟩) = 0 := by
  intro u b hub
  rw [saPseudo_condition_eval]
  by_cases huv : u = v
  · subst huv
    simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
    subst hub
    have hmul : ((litPoly ⟨u, bv⟩).mul (litPoly ⟨u, !bv⟩)).Equiv (MLPoly.zero n) :=
      litPoly_mul_negLit_equiv ⟨u, bv⟩
    dsimp only [SAPseudoExpectation.eval]
    rw [evalLinear_eq_of_equiv E.mono hmul]
    have hz0 : evalLinear E.mono (MLPoly.zero n) = 0 := rfl
    rw [hz0, zero_div]
  · simp only [assignSet, huv, ↓reduceIte] at hub
    have hmul : ((litPoly ⟨v, bv⟩).mul (litPoly ⟨u, !b⟩)).Equiv
        ((litPoly ⟨u, !b⟩).mul (JuntaTerm.ofLit ⟨v, bv⟩).toMLPoly) :=
      (MLPoly.mul_comm_equiv _ _).trans
        (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv ⟨v, bv⟩).symm)
    have h0 := evalLinear_eq_of_equiv E.mono hmul
    have hz := saPseudo_zero_annihilates E ⟨u, !b⟩ (hρ u b hub)
      (JuntaTerm.ofLit ⟨v, bv⟩) (by have hdl := JuntaTerm.deg_ofLit ⟨v, bv⟩; omega)
    dsimp only [SAPseudoExpectation.eval] at hz ⊢
    rw [h0, hz, zero_div]

/-- Construct a `ProtectionDelayer r true cnf` (linear `LS`) directly from any
`SAPseudoExpectation d cnf` with `r + 1 ≤ d`. Potential is `d - (r + 1)`. -/
def saPseudoToProtectionDelayer {n d : Nat} {cnf : CNF n} (r : Nat)
    (E : SAPseudoExpectation d cnf) (hd : r + 1 ≤ d) :
    ProtectionDelayer r true cnf where
  State := Σ k : Nat, SAPseudoExpectation k cnf
  init := ⟨d, E⟩
  inv := fun ⟨k, E'⟩ ρ =>
    r + 1 ≤ k ∧ ∀ u b, ρ u = some b → E'.eval (litPoly ⟨u, !b⟩) = 0
  pot := fun ⟨k, _⟩ => k - (r + 1)
  init_inv := ⟨hd, fun _ _ h => by simp [emptyAssign] at h⟩
  protect := fun ⟨k, E'⟩ ρ ⟨hk, hρ⟩ => by
    refine ⟨fun i => E'.eval (MLPoly.var i), ?_, ?_⟩
    · intro u b hub
      have hz := hρ u b hub
      cases b with
      | false =>
          simp only [Bool.not_false] at hz
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [SAPseudoExpectation.eval] at hz ⊢
          rw [evalLinear_eq_of_equiv E'.mono (mlVar_equiv_litPoly_true u)]
          exact hz
      | true =>
          simp only [Bool.not_true] at hz
          simp only [↓reduceIte]
          have hsum := saPseudo_eval_pos_add_neg E' u
          rw [hz, add_zero] at hsum
          dsimp only [SAPseudoExpectation.eval] at hsum ⊢
          rw [evalLinear_eq_of_equiv E'.mono (mlVar_equiv_litPoly_true u)]
          exact hsum
    · simp only [↓reduceIte]
      exact saPseudo_to_lsPolytope E' hk
  step := fun ⟨k, E'⟩ ρ ⟨hk, hρ⟩ hpot v _ => by
    dsimp only at hpot
    have hk2 : 2 ≤ k := by omega
    have hnnT : 0 ≤ E'.eval (litPoly ⟨v, true⟩) :=
      saPseudo_eval_litPoly_nonneg E' (by omega) ⟨v, true⟩
    have hnnF : 0 ≤ E'.eval (litPoly ⟨v, false⟩) :=
      saPseudo_eval_litPoly_nonneg E' (by omega) ⟨v, false⟩
    by_cases hT0 : E'.eval (litPoly ⟨v, true⟩) = 0
    · left
      refine ⟨⟨k, E'⟩, ⟨hk, fun u b hub => ?_⟩, le_refl _⟩
      by_cases huv : u = v
      · subst huv
        simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
        subst hub; exact hT0
      · simp only [assignSet, huv, ↓reduceIte] at hub
        exact hρ u b hub
    · by_cases hF0 : E'.eval (litPoly ⟨v, false⟩) = 0
      · right; left
        refine ⟨⟨k, E'⟩, ⟨hk, fun u b hub => ?_⟩, le_refl _⟩
        by_cases huv : u = v
        · subst huv
          simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
          subst hub; exact hF0
        · simp only [assignSet, huv, ↓reduceIte] at hub
          exact hρ u b hub
      · right; right
        have hposT : 0 < E'.eval (litPoly ⟨v, true⟩) := lt_of_le_of_ne hnnT (Ne.symm hT0)
        have hposF : 0 < E'.eval (litPoly ⟨v, false⟩) := lt_of_le_of_ne hnnF (Ne.symm hF0)
        refine ⟨⟨k - 1, saPseudo_condition E' (by omega) ⟨v, false⟩ hposF⟩,
          ⟨k - 1, saPseudo_condition E' (by omega) ⟨v, true⟩ hposT⟩,
          ⟨by omega, saPseudo_respectsPartial_condition E' hk2 v false hposF hρ⟩,
          ⟨by omega, saPseudo_respectsPartial_condition E' hk2 v true hposT hρ⟩,
          by dsimp only; omega, by dsimp only; omega⟩

/-- **Universal `SA`-Degree to Branch-and-Project Linear `LS` Exponential Lower Bound
(`saPseudo_to_treeLSBranch_exp_lb`):**
Every degree-`d` `SAPseudoExpectation d cnf` forces every `TreeLSBranchProof r cnf` to have
at least `2 ^ (d - (r + 1))` leaves (and nodes). -/
theorem saPseudo_to_treeLSBranch_exp_lb {n d r : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (π : TreeLSBranchProof r cnf) :
    2 ^ (d - (r + 1)) ≤ π.tree.leaves ∧ 2 ^ (d - (r + 1)) ≤ π.tree.size := by
  by_cases hd : r + 1 ≤ d
  · exact protectionDelayer_treeLSBranch_exp_lb (saPseudoToProtectionDelayer r E hd) π
  · have hz : d - (r + 1) = 0 := by omega
    rw [hz, Nat.pow_zero]
    exact ⟨lsBranchTree_leaves_pos π.tree,
      Nat.le_trans (lsBranchTree_leaves_pos π.tree) (lsBranchTree_leaves_le_size π.tree)⟩

/-- Helper: general linear evaluation formula for conditioning on an arbitrary polynomial `y`. -/
private theorem conditionIdem_eval_aux {n D : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (y p : QMLPoly n) :
    evalLinearQ (fun m => E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y) p =
      E.eval (y.mul p) / E.eval y := by
  unfold evalLinearQ
  have hstep :
      ratSum p.terms (fun mc => mc.2 * (E.eval (y.mul (QMLPoly.ofMono mc.1 1)) / E.eval y)) =
        ratSum p.terms (fun mc => (mc.2 * E.eval (y.mul (QMLPoly.ofMono mc.1 1))) * (E.eval y)⁻¹) :=
    ratSum_congr (fun mc _ => by rw [div_eq_mul_inv]; ring)
  rw [hstep, ratSum_mul_right, div_eq_mul_inv]
  congr 1
  exact (evalLinearQ_mul_ofMono_expand E.mono y p).symm

/-- Condition a degree-`D` `SoSPseudoExpectation` on any idempotent polynomial `y` of degree
`≤ W` (`2 * W ≤ D`, `y * y ≡ y`, `0 < E[y]`), yielding a `SoSPseudoExpectation (D - 2 * W) cnf`. -/
def conditionIdem {n D W : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 * W ≤ D) (y : QMLPoly n) (hy_deg : y.maxDeg ≤ W) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) : SoSPseudoExpectation (D - 2 * W) cnf where
  mono m := E.eval (y.mul (QMLPoly.ofMono m 1)) / E.eval y
  norm_one := by
    rw [evalLinearQ_one]
    have heq : (y.mul (QMLPoly.ofMono (Monomial.one n) 1)).Equiv y := by
      refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl y) ?_).trans (QMLPoly.mul_one_equiv y)
      intro m; simp [QMLPoly.ofMono, QMLPoly.one]
    rw [E.eval_eq_of_equiv heq]
    exact div_self (ne_of_gt hy_pos)
  sq_nonneg q hq := by
    rw [conditionIdem_eval_aux E y (q.mul q)]
    have hsw : (y.mul (q.mul q)).Equiv ((y.mul q).mul (y.mul q)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have hid := QMLPoly.evalQ_eq_of_equiv hy_idem a
      rw [QMLPoly.evalQ_mul] at hid
      simp only [QMLPoly.evalQ_mul]
      calc y.evalQ a * (q.evalQ a * q.evalQ a)
          = (y.evalQ a * y.evalQ a) * (q.evalQ a * q.evalQ a) := by rw [hid]
        _ = (y.evalQ a * q.evalQ a) * (y.evalQ a * q.evalQ a) := by ring
    rw [E.eval_eq_of_equiv hsw]
    have hdeg : 2 * (y.mul q).maxDeg ≤ D := by
      have hm := QMLPoly.maxDeg_mul_le y q
      omega
    exact div_nonneg (E.sq_nonneg (y.mul q) hdeg) (le_of_lt hy_pos)
  axiom_nonneg c hc r hr := by
    rw [conditionIdem_eval_aux E y ((r.mul r).mul (QMLPoly.ofClause c))]
    have hsw : (y.mul ((r.mul r).mul (QMLPoly.ofClause c))).Equiv
        (((y.mul r).mul (y.mul r)).mul (QMLPoly.ofClause c)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      have hid := QMLPoly.evalQ_eq_of_equiv hy_idem a
      rw [QMLPoly.evalQ_mul] at hid
      simp only [QMLPoly.evalQ_mul]
      calc y.evalQ a * (r.evalQ a * r.evalQ a * (QMLPoly.ofClause c).evalQ a)
          = (y.evalQ a * y.evalQ a) * (r.evalQ a * r.evalQ a * (QMLPoly.ofClause c).evalQ a) := by
              rw [hid]
        _ = (y.evalQ a * r.evalQ a) * (y.evalQ a * r.evalQ a) * (QMLPoly.ofClause c).evalQ a := by
              ring
    rw [E.eval_eq_of_equiv hsw]
    have hdeg : 2 * (y.mul r).maxDeg + clauseAxDeg c ≤ D := by
      have hm := QMLPoly.maxDeg_mul_le y r
      omega
    exact div_nonneg (E.axiom_nonneg c hc (y.mul r) hdeg) (le_of_lt hy_pos)

/-- Explicit evaluation formula for `conditionIdem`. -/
theorem conditionIdem_eval {n D W : Nat} {cnf : CNF n} (E : SoSPseudoExpectation D cnf)
    (hD : 2 * W ≤ D) (y : QMLPoly n) (hy_deg : y.maxDeg ≤ W) (hy_idem : (y.mul y).Equiv y)
    (hy_pos : 0 < E.eval y) (p : QMLPoly n) :
    (conditionIdem E hD y hy_deg hy_idem hy_pos).eval p = E.eval (y.mul p) / E.eval y :=
  conditionIdem_eval_aux E y p

/-- Cauchy–Schwarz zero annihilation for degree-`≤ W` idempotents: if `z * z ≡ z`, `E[z] = 0`,
and `2 * W ≤ D`, then `E[y * z] = 0` for every `y` of degree `≤ W`. -/
theorem sosPseudo_zero_idem_mul_zero {n D W : Nat} {cnf : CNF n}
    (E : SoSPseudoExpectation D cnf) (hD : 2 * W ≤ D)
    (z y : QMLPoly n) (hz_deg : z.maxDeg ≤ W) (hy_deg : y.maxDeg ≤ W)
    (hz_idem : (z.mul z).Equiv z) (hz0 : E.eval z = 0) :
    E.eval (y.mul z) = 0 := by
  have hcs := sosPseudo_cauchy_schwarz E z y (by omega) (by omega)
  rw [E.eval_eq_of_equiv hz_idem, hz0, zero_mul] at hcs
  have hzy : E.eval (z.mul y) = 0 := by
    nlinarith [mul_self_nonneg (E.eval (z.mul y))]
  rw [E.eval_eq_of_equiv (QMLPoly.mul_comm_equiv y z)]
  exact hzy

/-! ## Section 3: Syntactic `TreeLS0` & Single-Variable-Lift `TreeLS₊` Centroid Compilation -/

/-- Common positive denominator of a rational linear inequality `l : QLineq n`. -/
def qLineqCommonDen {n : Nat} (l : QLineq n) : Nat :=
  l.rhs.den * (List.finRange n).foldr (fun v acc => (l.coeffs v).den * acc) 1

private theorem foldr_den_pos {n : Nat} (f : Fin n → ℚ) (xs : List (Fin n)) :
    0 < xs.foldr (fun v acc => (f v).den * acc) 1 := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldr_cons]
      exact Nat.mul_pos (f v).den_pos ih

private theorem den_dvd_foldr {n : Nat} (f : Fin n → ℚ) :
    ∀ (xs : List (Fin n)) (v : Fin n), v ∈ xs →
      (f v).den ∣ xs.foldr (fun u acc => (f u).den * acc) 1
  | [], _, h => by cases h
  | u :: us, v, h => by
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp h with rfl | hmem
      · exact Nat.dvd_mul_right _ _
      · exact dvd_mul_of_dvd_right (den_dvd_foldr f us v hmem) _

/-- `qLineqCommonDen l` is strictly positive. -/
theorem qLineqCommonDen_pos {n : Nat} (l : QLineq n) : 0 < qLineqCommonDen l :=
  Nat.mul_pos l.rhs.den_pos (foldr_den_pos l.coeffs (List.finRange n))

/-- Clear denominators of `q : ℚ` by an exact integer multiple `D` of `q.den`. -/
def scaleRatToInt (D : Nat) (q : ℚ) : Int :=
  q.num * ((D / q.den : Nat) : Int)

private theorem scaleRatToInt_cast {D : Nat} {q : ℚ} (hdvd : q.den ∣ D) :
    ((scaleRatToInt D q : Int) : ℚ) = (D : ℚ) * q := by
  dsimp only [scaleRatToInt]
  rw [Int.cast_mul, Int.cast_natCast]
  have hden0 : (q.den : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt q.den_pos
  have hdiv : ((D / q.den : Nat) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_rhs => rw [hq]
  field_simp [hden0]
  have h1 : (q.num : ℚ) * ((D / q.den : Nat) : ℚ) * (q.den : ℚ) =
      (q.num : ℚ) * (((D / q.den : Nat) : ℚ) * (q.den : ℚ)) := by ring
  rw [h1, hdiv]

/-- Exact denominator-cleared integer linear inequality `CPLineq n` equivalent to `l : QLineq n`
on all Boolean assignments `Assignment n`. -/
def qLineqToCPLineq {n : Nat} (l : QLineq n) : CPLineq n where
  coeffs v := scaleRatToInt (qLineqCommonDen l) (l.coeffs v)
  rhs := scaleRatToInt (qLineqCommonDen l) l.rhs

/-- Exact semantic agreement between `qLineqToCPLineq l` and `l.HoldsBool` on every Boolean
assignment `a : Assignment n`. -/
theorem qLineqToCPLineq_eval_iff {n : Nat} (l : QLineq n) (a : Assignment n) :
    (qLineqToCPLineq l).eval a = true ↔ l.HoldsBool a := by
  have hDpos : (0 : ℚ) < (qLineqCommonDen l : ℚ) := by
    exact_mod_cast qLineqCommonDen_pos l
  have hrhs_dvd : l.rhs.den ∣ qLineqCommonDen l := Nat.dvd_mul_right _ _
  have hcoeff_dvd : ∀ v : Fin n, (l.coeffs v).den ∣ qLineqCommonDen l := fun v =>
    dvd_mul_of_dvd_right (den_dvd_foldr l.coeffs (List.finRange n) v (List.mem_finRange v)) _
  have hlhs_cast : (((qLineqToCPLineq l).lhs a : Int) : ℚ) =
      (qLineqCommonDen l : ℚ) * l.evalLHS (fun v => if a v then 1 else 0) := by
    dsimp only [CPLineq.lhs, qLineqToCPLineq, QLineq.evalLHS]
    have haux : ∀ xs : List (Fin n),
        ((intSum xs (fun v => if a v then scaleRatToInt (qLineqCommonDen l) (l.coeffs v) else 0) :
          Int) : ℚ) =
        (qLineqCommonDen l : ℚ) *
          qSum xs (fun v => l.coeffs v * (if a v then (1 : ℚ) else 0)) := by
      intro xs
      induction xs with
      | nil => rw [intSum_nil]; simp [qSum]
      | cons v vs ih =>
          rw [intSum_cons]
          change (((if a v then scaleRatToInt (qLineqCommonDen l) (l.coeffs v) else 0) +
            intSum vs _) : Int) = (qLineqCommonDen l : ℚ) *
              (l.coeffs v * (if a v then 1 else 0) + qSum vs _)
          push_cast
          rw [ih]
          cases a v with
          | false => simp
          | true =>
              simp only [↓reduceIte, mul_one, mul_add]
              rw [scaleRatToInt_cast (hcoeff_dvd v)]
    exact haux (List.finRange n)
  have hrhs_cast : (((qLineqToCPLineq l).rhs : Int) : ℚ) = (qLineqCommonDen l : ℚ) * l.rhs :=
    scaleRatToInt_cast hrhs_dvd
  dsimp only [CPLineq.eval, QLineq.HoldsBool]
  rw [decide_eq_true_eq]
  have hq_iff : (qLineqToCPLineq l).rhs ≤ (qLineqToCPLineq l).lhs a ↔
      (((qLineqToCPLineq l).rhs : Int) : ℚ) ≤ (((qLineqToCPLineq l).lhs a : Int) : ℚ) := by
    exact_mod_cast Iff.rfl
  rw [hq_iff, hrhs_cast, hlhs_cast, QLineq.evalBool_eq_evalLHS]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- Single-variable lift discipline on `TreeLSPlusTree n` allowing arbitrary PSD square cuts
`sq` at every `.combine` node while lifting by at most one variable `v` per step. Strictly
subsumes `TreeLSPlusTree.IsPureLS0`. -/
def treeSingleVarLift {n : Nat} : TreeLSPlusTree n → Prop
  | .axiomClause _ => True
  | .axiomNonneg _ => True
  | .axiomUpper _ => True
  | .axiomOne => True
  | .combine lin lp ln _ _ =>
      ((lp = [] ∧ ln = []) ∨ (∃ v : Fin n, (∀ t ∈ lp, t.2.1 = v) ∧ (∀ t ∈ ln, t.2.1 = v))) ∧
      (∀ t ∈ lin, treeSingleVarLift t.2) ∧
      (∀ t ∈ lp, treeSingleVarLift t.2.2) ∧
      (∀ t ∈ ln, treeSingleVarLift t.2.2)
termination_by t => t.size
decreasing_by
  all_goals
    simp only [TreeLSPlusTree.size]
    first
    | (have hlt : t.2.size ≤ TreeLSPlusTree.size.sumLin lin := by
        have hm := ‹t ∈ lin›
        clear * - hm
        induction lin with
        | nil => cases hm
        | cons x xs ih =>
            simp only [TreeLSPlusTree.size.sumLin]
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := ih hm'; omega
       omega)
    | (have hlt : t.2.2.size ≤ TreeLSPlusTree.size.sumLift lp := by
        have hm := ‹t ∈ lp›
        clear * - hm
        induction lp with
        | nil => cases hm
        | cons x xs ih =>
            simp only [TreeLSPlusTree.size.sumLift]
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := ih hm'; omega
       omega)
    | (have hlt : t.2.2.size ≤ TreeLSPlusTree.size.sumLift ln := by
        have hm := ‹t ∈ ln›
        clear * - hm
        induction ln with
        | nil => cases hm
        | cons x xs ih =>
            simp only [TreeLSPlusTree.size.sumLift]
            rcases List.mem_cons.mp hm with rfl | hm'
            · omega
            · have := ih hm'; omega
       omega)

/-- Every `IsPureLS0` tree satisfies `treeSingleVarLift`. -/
theorem isPureLS0_implies_treeSingleVarLift {n : Nat} (t : TreeLSPlusTree n) :
    t.IsPureLS0 → treeSingleVarLift t := by
  induction ht : t.size using Nat.strong_induction_on generalizing t with
  | h sz ih =>
      cases t with
      | axiomClause _ => intro _; rw [treeSingleVarLift]; trivial
      | axiomNonneg _ => intro _; rw [treeSingleVarLift]; trivial
      | axiomUpper _ => intro _; rw [treeSingleVarLift]; trivial
      | axiomOne => intro _; rw [treeSingleVarLift]; trivial
      | combine lin lp ln sq target =>
          intro hpure
          rw [TreeLSPlusTree.IsPureLS0] at hpure
          rw [treeSingleVarLift]
          obtain ⟨_, hvar, hlin, hlp, hln⟩ := hpure
          have hlin_sz : ∀ x ∈ lin, x.2.size < sz := by
            intro x hx
            have hle : x.2.size ≤ TreeLSPlusTree.size.sumLin lin := by
              clear * - hx
              induction lin with
              | nil => cases hx
              | cons y ys ihy =>
                  simp only [TreeLSPlusTree.size.sumLin]
                  rcases List.mem_cons.mp hx with rfl | hm
                  · omega
                  · have := ihy hm; omega
            rw [← ht]; simp only [TreeLSPlusTree.size]; omega
          have hlp_sz : ∀ x ∈ lp, x.2.2.size < sz := by
            intro x hx
            have hle : x.2.2.size ≤ TreeLSPlusTree.size.sumLift lp := by
              clear * - hx
              induction lp with
              | nil => cases hx
              | cons y ys ihy =>
                  simp only [TreeLSPlusTree.size.sumLift]
                  rcases List.mem_cons.mp hx with rfl | hm
                  · omega
                  · have := ihy hm; omega
            rw [← ht]; simp only [TreeLSPlusTree.size]; omega
          have hln_sz : ∀ x ∈ ln, x.2.2.size < sz := by
            intro x hx
            have hle : x.2.2.size ≤ TreeLSPlusTree.size.sumLift ln := by
              clear * - hx
              induction ln with
              | nil => cases hx
              | cons y ys ihy =>
                  simp only [TreeLSPlusTree.size.sumLift]
                  rcases List.mem_cons.mp hx with rfl | hm
                  · omega
                  · have := ihy hm; omega
            rw [← ht]; simp only [TreeLSPlusTree.size]; omega
          exact ⟨hvar, fun x hx => ih x.2.size (hlin_sz x hx) x.2 rfl (hlin x hx),
            fun x hx => ih x.2.2.size (hlp_sz x hx) x.2.2 rfl (hlp x hx),
            fun x hx => ih x.2.2.size (hln_sz x hx) x.2.2 rfl (hln x hx)⟩

/-- Bundled single-variable-lift `TreeLSPlusProof` (allows arbitrary PSD square cuts). -/
structure TreeLSPlusSingleVarProof {n : Nat} (cnf : CNF n) extends TreeLSPlusProof cnf where
  -- Single-variable lift discipline at every node.
  single_var_lift : treeSingleVarLift tree

/-- Every `TreeLS0Proof cnf` embeds directly into `TreeLSPlusSingleVarProof cnf`. -/
def TreeLS0Proof.toSingleVar {n : Nat} {cnf : CNF n} (π : TreeLS0Proof cnf) :
    TreeLSPlusSingleVarProof cnf :=
  ⟨π.toTreeLSPlusProof, isPureLS0_implies_treeSingleVarLift π.tree π.ls0_only⟩

/-- Semantic bounded-fan-in (`≤ 3`) threshold derivation tree over integer linear inequalities
`CPLineq n`, supporting hypotheses `H : List (CPLineq n)` for Impagliazzo–Pitassi–Urquhart
ternary centroid splitting. -/
inductive SemThreshTree {n : Nat} (cnf : CNF n) (H : List (CPLineq n)) : CPLineq n → Type where
  -- CNF clause axiom `c ∈ cnf`.
  | axiomClause (c : Clause n) (hc : c ∈ cnf) : SemThreshTree cnf H (qLineqToCPLineq (QLineq.ofClause c))
  -- Boolean tautology leaf (`∀ a, l.eval a = true`).
  | axiomTrue (l : CPLineq n) (ht : ∀ a : Assignment n, l.eval a = true) : SemThreshTree cnf H l
  -- Hypothesis leaf `l ∈ H`.
  | hyp (l : CPLineq n) (hl : l ∈ H) : SemThreshTree cnf H l
  -- Unary semantic implication.
  | unary {l₁ l : CPLineq n} (himp : ∀ a : Assignment n, l₁.eval a = true → l.eval a = true)
      (t₁ : SemThreshTree cnf H l₁) : SemThreshTree cnf H l
  -- Binary semantic implication.
  | binary {l₁ l₂ l : CPLineq n}
      (himp : ∀ a : Assignment n, l₁.eval a = true → l₂.eval a = true → l.eval a = true)
      (t₁ : SemThreshTree cnf H l₁) (t₂ : SemThreshTree cnf H l₂) : SemThreshTree cnf H l
  -- Ternary semantic implication.
  | ternary {l₁ l₂ l₃ l : CPLineq n}
      (himp : ∀ a : Assignment n, l₁.eval a = true → l₂.eval a = true → l₃.eval a = true →
        l.eval a = true)
      (t₁ : SemThreshTree cnf H l₁) (t₂ : SemThreshTree cnf H l₂)
      (t₃ : SemThreshTree cnf H l₃) : SemThreshTree cnf H l

/-- Leaf count of a `SemThreshTree`. -/
def SemThreshTree.leaves {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    SemThreshTree cnf H l → Nat
  | .axiomClause _ _ => 1
  | .axiomTrue _ _ => 1
  | .hyp _ _ => 1
  | .unary _ t₁ => t₁.leaves
  | .binary _ t₁ t₂ => t₁.leaves + t₂.leaves
  | .ternary _ t₁ t₂ t₃ => t₁.leaves + t₂.leaves + t₃.leaves

/-- Every `SemThreshTree` has at least `1` leaf. -/
theorem SemThreshTree.leaves_pos {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    ∀ t : SemThreshTree cnf H l, 1 ≤ t.leaves
  | .axiomClause _ _ => le_refl 1
  | .axiomTrue _ _ => le_refl 1
  | .hyp _ _ => le_refl 1
  | .unary _ t₁ => t₁.leaves_pos
  | .binary _ t₁ _ => Nat.le_trans t₁.leaves_pos (Nat.le_add_right _ _)
  | .ternary _ t₁ _ _ =>
      Nat.le_trans t₁.leaves_pos (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- Monotone hypothesis weakening of a `SemThreshTree`, preserving leaf count identically. -/
def SemThreshTree.weaken {n : Nat} {cnf : CNF n} {H₁ H₂ : List (CPLineq n)}
    (hsub : ∀ q ∈ H₁, q ∈ H₂) {l : CPLineq n} :
    (t : SemThreshTree cnf H₁ l) → { t' : SemThreshTree cnf H₂ l // t'.leaves = t.leaves }
  | .axiomClause c hc => ⟨.axiomClause c hc, rfl⟩
  | .axiomTrue l ht => ⟨.axiomTrue l ht, rfl⟩
  | .hyp l hl => ⟨.hyp l (hsub l hl), rfl⟩
  | .unary himp t₁ =>
      let ⟨t₁', h₁⟩ := t₁.weaken hsub
      ⟨.unary himp t₁', h₁⟩
  | .binary himp t₁ t₂ =>
      let ⟨t₁', h₁⟩ := t₁.weaken hsub
      let ⟨t₂', h₂⟩ := t₂.weaken hsub
      ⟨.binary himp t₁' t₂', by dsimp only [SemThreshTree.leaves]; omega⟩
  | .ternary himp t₁ t₂ t₃ =>
      let ⟨t₁', h₁⟩ := t₁.weaken hsub
      let ⟨t₂', h₂⟩ := t₂.weaken hsub
      let ⟨t₃', h₃⟩ := t₃.weaken hsub
      ⟨.ternary himp t₁' t₂' t₃', by dsimp only [SemThreshTree.leaves]; omega⟩

/-- Cast the conclusion of a `SemThreshTree` along an equality, preserving leaf count identically. -/
def SemThreshTree.cast {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l₁ l₂ : CPLineq n}
    (h : l₁ = l₂) (t : SemThreshTree cnf H l₁) :
    { t' : SemThreshTree cnf H l₂ // t'.leaves = t.leaves } := by
  subst h; exact ⟨t, rfl⟩

/-- Extract a `ThresholdDT n` directly from any `SemThreshTree` by top-down evaluation of
children, with depth at most `t.leaves - 1`. Used as the base case `t.leaves ≤ 4`. -/
def SemThreshTree.toDirectDT {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    (t : SemThreshTree cnf H l) →
    { T : ThresholdDT n //
      T.depth ≤ t.leaves - 1 ∧
      ∀ a : Assignment n, (∀ q ∈ H, q.eval a = true) → l.eval a = false →
        T.eval a ∈ cnf ∧ (T.eval a).eval a = false }
  | .axiomClause c hc =>
      ⟨.leaf c, by simp [ThresholdDT.depth, SemThreshTree.leaves], fun a _ hlf => by
        refine ⟨hc, ?_⟩
        cases hce : c.eval a with
        | false => exact hce
        | true =>
            exfalso
            have ht : (qLineqToCPLineq (QLineq.ofClause c)).eval a = true :=
              (qLineqToCPLineq_eval_iff _ a).mpr (QLineq.ofClause_holdsBool c a hce)
            rw [ht] at hlf
            cases hlf⟩
  | .axiomTrue _ ht =>
      ⟨.leaf [], by simp [ThresholdDT.depth, SemThreshTree.leaves], fun a _ hlf => by
        rw [ht a] at hlf; cases hlf⟩
  | .hyp q hq =>
      ⟨.leaf [], by simp [ThresholdDT.depth, SemThreshTree.leaves], fun a hH hlf => by
        rw [hH q hq] at hlf; cases hlf⟩
  | .unary (l₁ := l₁) himp t₁ =>
      let ⟨T₁, hd₁, hok₁⟩ := t₁.toDirectDT
      ⟨T₁, hd₁, fun a hH hlf => by
        apply hok₁ a hH
        cases h1 : l₁.eval a with
        | false => rfl
        | true =>
            have := himp a h1
            rw [this] at hlf; cases hlf⟩
  | .binary (l₁ := l₁) (l₂ := l₂) himp t₁ t₂ =>
      let ⟨T₁, hd₁, hok₁⟩ := t₁.toDirectDT
      let ⟨T₂, hd₂, hok₂⟩ := t₂.toDirectDT
      ⟨.branch l₁ T₁ T₂, by
        have hp1 := t₁.leaves_pos
        have hp2 := t₂.leaves_pos
        dsimp only [ThresholdDT.depth, SemThreshTree.leaves]
        omega, fun a hH hlf => by
        dsimp only [ThresholdDT.eval]
        cases h1 : l₁.eval a with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hok₁ a hH h1
        | true =>
            simp only [↓reduceIte]
            apply hok₂ a hH
            cases h2 : l₂.eval a with
            | false => rfl
            | true =>
                have := himp a h1 h2
                rw [this] at hlf; cases hlf⟩
  | .ternary (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) himp t₁ t₂ t₃ =>
      let ⟨T₁, hd₁, hok₁⟩ := t₁.toDirectDT
      let ⟨T₂, hd₂, hok₂⟩ := t₂.toDirectDT
      let ⟨T₃, hd₃, hok₃⟩ := t₃.toDirectDT
      ⟨.branch l₁ T₁ (.branch l₂ T₂ T₃), by
        have hp1 := t₁.leaves_pos
        have hp2 := t₂.leaves_pos
        have hp3 := t₃.leaves_pos
        dsimp only [ThresholdDT.depth, SemThreshTree.leaves]
        omega, fun a hH hlf => by
        dsimp only [ThresholdDT.eval]
        cases h1 : l₁.eval a with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact hok₁ a hH h1
        | true =>
            simp only [↓reduceIte]
            cases h2 : l₂.eval a with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hok₂ a hH h2
            | true =>
                simp only [↓reduceIte]
                apply hok₃ a hH
                cases h3 : l₃.eval a with
                | false => rfl
                | true =>
                    have := himp a h1 h2 h3
                    rw [this] at hlf; cases hlf⟩

/-- Recursive ternary centroid search locating a subtree `tSub` with `4 * tSub.leaves ≤ 3 * L`
and `L + 1 ≤ 4 * tSub.leaves` whenever `5 ≤ L` and `4 * t.leaves > 3 * L`. -/
private def ternaryCentroidSearch {n : Nat} {cnf : CNF n} {H : List (CPLineq n)}
    (L : Nat) (hL5 : 5 ≤ L) :
    ∀ {l : CPLineq n} (t : SemThreshTree cnf H l),
      4 * t.leaves > 3 * L →
      Σ q : CPLineq n,
        { p : SemThreshTree cnf H q × SemThreshTree cnf (q :: H) l //
          p.1.leaves + p.2.leaves = t.leaves + 1 ∧
          4 * p.1.leaves ≤ 3 * L ∧
          L + 1 ≤ 4 * p.1.leaves }
  | _, .axiomClause _ _, h => by dsimp only [SemThreshTree.leaves] at h; omega
  | _, .axiomTrue _ _, h => by dsimp only [SemThreshTree.leaves] at h; omega
  | _, .hyp _ _, h => by dsimp only [SemThreshTree.leaves] at h; omega
  | _, .unary himp t₁, h =>
      let ⟨q, ⟨tSub, tTop⟩, hsum, hup, hlo⟩ := ternaryCentroidSearch L hL5 t₁ h
      ⟨q, ⟨tSub, .unary himp tTop⟩, hsum, hup, hlo⟩
  | _, .binary (l₁ := l₁) (l₂ := l₂) himp t₁ t₂, h =>
      if h1 : 4 * t₁.leaves > 3 * L then
        let ⟨q, ⟨tSub, tTop1⟩, hsum, hup, hlo⟩ := ternaryCentroidSearch L hL5 t₁ h1
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .binary himp tTop1 w₂⟩, by
          dsimp only [SemThreshTree.leaves] at hsum ⊢; rw [ew₂]; omega, hup, hlo⟩
      else if h2 : 4 * t₂.leaves > 3 * L then
        let ⟨q, ⟨tSub, tTop2⟩, hsum, hup, hlo⟩ := ternaryCentroidSearch L hL5 t₂ h2
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .binary himp w₁ tTop2⟩, by
          dsimp only [SemThreshTree.leaves] at hsum ⊢; rw [ew₁]; omega, hup, hlo⟩
      else if hge : t₁.leaves ≥ t₂.leaves then
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := l₁ :: H) (fun _ hm => List.mem_cons_of_mem l₁ hm)
        ⟨l₁, ⟨t₁, .binary himp (.hyp l₁ List.mem_cons_self) w₂⟩,
          by dsimp only [SemThreshTree.leaves]; rw [ew₂]; omega,
          by dsimp only; omega,
          by dsimp only [SemThreshTree.leaves] at h ⊢; omega⟩
      else
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := l₂ :: H) (fun _ hm => List.mem_cons_of_mem l₂ hm)
        ⟨l₂, ⟨t₂, .binary himp w₁ (.hyp l₂ List.mem_cons_self)⟩,
          by dsimp only [SemThreshTree.leaves]; rw [ew₁]; omega,
          by dsimp only; omega,
          by dsimp only [SemThreshTree.leaves] at h ⊢; omega⟩
  | _, .ternary (l₁ := l₁) (l₂ := l₂) (l₃ := l₃) himp t₁ t₂ t₃, h =>
      if h1 : 4 * t₁.leaves > 3 * L then
        let ⟨q, ⟨tSub, tTop1⟩, hsum, hup, hlo⟩ := ternaryCentroidSearch L hL5 t₁ h1
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        let ⟨w₃, ew₃⟩ := t₃.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .ternary himp tTop1 w₂ w₃⟩, by
          dsimp only [SemThreshTree.leaves] at hsum ⊢; rw [ew₂, ew₃]; omega, hup, hlo⟩
      else if h2 : 4 * t₂.leaves > 3 * L then
        let ⟨q, ⟨tSub, tTop2⟩, hsum, hup, hlo⟩ := ternaryCentroidSearch L hL5 t₂ h2
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        let ⟨w₃, ew₃⟩ := t₃.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .ternary himp w₁ tTop2 w₃⟩, by
          dsimp only [SemThreshTree.leaves] at hsum ⊢; rw [ew₁, ew₃]; omega, hup, hlo⟩
      else if h3 : 4 * t₃.leaves > 3 * L then
        let ⟨q, ⟨tSub, tTop3⟩, hsum, hup, hlo⟩ := ternaryCentroidSearch L hL5 t₃ h3
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .ternary himp w₁ w₂ tTop3⟩, by
          dsimp only [SemThreshTree.leaves] at hsum ⊢; rw [ew₁, ew₂]; omega, hup, hlo⟩
      else if h12 : t₁.leaves ≥ t₂.leaves ∧ t₁.leaves ≥ t₃.leaves then
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := l₁ :: H) (fun _ hm => List.mem_cons_of_mem l₁ hm)
        let ⟨w₃, ew₃⟩ := t₃.weaken (H₂ := l₁ :: H) (fun _ hm => List.mem_cons_of_mem l₁ hm)
        ⟨l₁, ⟨t₁, .ternary himp (.hyp l₁ List.mem_cons_self) w₂ w₃⟩,
          by dsimp only [SemThreshTree.leaves]; rw [ew₂, ew₃]; omega,
          by dsimp only; omega,
          by dsimp only [SemThreshTree.leaves] at h ⊢; omega⟩
      else if h23 : t₂.leaves ≥ t₃.leaves then
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := l₂ :: H) (fun _ hm => List.mem_cons_of_mem l₂ hm)
        let ⟨w₃, ew₃⟩ := t₃.weaken (H₂ := l₂ :: H) (fun _ hm => List.mem_cons_of_mem l₂ hm)
        ⟨l₂, ⟨t₂, .ternary himp w₁ (.hyp l₂ List.mem_cons_self) w₃⟩,
          by dsimp only [SemThreshTree.leaves]; rw [ew₁, ew₃]; omega,
          by dsimp only; omega,
          by dsimp only [SemThreshTree.leaves] at h ⊢; omega⟩
      else
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := l₃ :: H) (fun _ hm => List.mem_cons_of_mem l₃ hm)
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := l₃ :: H) (fun _ hm => List.mem_cons_of_mem l₃ hm)
        ⟨l₃, ⟨t₃, .ternary himp w₁ w₂ (.hyp l₃ List.mem_cons_self)⟩,
          by dsimp only [SemThreshTree.leaves]; rw [ew₁, ew₂]; omega,
          by dsimp only; omega,
          by dsimp only [SemThreshTree.leaves] at h ⊢; omega⟩

/-- Compile any `SemThreshTree cnf H l` into a `ThresholdDT n` with exact `3/4` geometric
depth bound `4 ^ (T.depth - 3) ≤ 3 ^ (T.depth - 3) * max 1 (t.leaves - 3)`. -/
def semThreshTree_to_thresholdDT {n : Nat} {cnf : CNF n} :
    ∀ (B : Nat) {H : List (CPLineq n)} {l : CPLineq n} (t : SemThreshTree cnf H l),
      t.leaves ≤ B →
      { T : ThresholdDT n //
        4 ^ (T.depth - 3) ≤ 3 ^ (T.depth - 3) * max 1 (t.leaves - 3) ∧
        ∀ a : Assignment n, (∀ q ∈ H, q.eval a = true) → l.eval a = false →
          T.eval a ∈ cnf ∧ (T.eval a).eval a = false }
  | 0, _, _, t, hle => by
      have := t.leaves_pos; omega
  | B + 1, H, l, t, hle =>
      if h5 : 5 ≤ t.leaves then
        let ⟨q, ⟨tSub, tTop⟩, hsum, hup, hlo⟩ :=
          ternaryCentroidSearch t.leaves h5 t (by omega)
        let ⟨TSub, hdSub, hokSub⟩ := semThreshTree_to_thresholdDT B tSub (by dsimp only at hup; omega)
        let ⟨TTop, hdTop, hokTop⟩ := semThreshTree_to_thresholdDT B tTop (by dsimp only at hsum hlo; omega)
        ⟨.branch q TSub TTop, by
          dsimp only at hsum hup hlo
          constructor
          · dsimp only [ThresholdDT.depth]
            by_cases hsmall : max TSub.depth TTop.depth + 1 ≤ 3
            · have hz : max TSub.depth TTop.depth + 1 - 3 = 0 := by omega
              rw [hz, Nat.pow_zero, Nat.pow_zero, one_mul]
              omega
            · have hge3 : 3 ≤ max TSub.depth TTop.depth := by omega
              have hsub_contr : 4 * max 1 (tSub.leaves - 3) ≤ 3 * (t.leaves - 3) := by omega
              have htop_contr : 4 * max 1 (tTop.leaves - 3) ≤ 3 * (t.leaves - 3) := by omega
              have hmax_eq : max 1 (t.leaves - 3) = t.leaves - 3 := by omega
              rw [hmax_eq]
              by_cases hcmp : TSub.depth ≥ TTop.depth
              · have hm : max TSub.depth TTop.depth + 1 - 3 = (TSub.depth - 3) + 1 := by omega
                rw [hm, Nat.pow_succ, Nat.pow_succ]
                calc 4 ^ (TSub.depth - 3) * 4
                    ≤ (3 ^ (TSub.depth - 3) * max 1 (tSub.leaves - 3)) * 4 :=
                      Nat.mul_le_mul_right 4 hdSub
                  _ = 3 ^ (TSub.depth - 3) * (4 * max 1 (tSub.leaves - 3)) := by ring
                  _ ≤ 3 ^ (TSub.depth - 3) * (3 * (t.leaves - 3)) :=
                      Nat.mul_le_mul_left _ hsub_contr
                  _ = 3 ^ (TSub.depth - 3) * 3 * (t.leaves - 3) := by ring
              · have hm : max TSub.depth TTop.depth + 1 - 3 = (TTop.depth - 3) + 1 := by omega
                rw [hm, Nat.pow_succ, Nat.pow_succ]
                calc 4 ^ (TTop.depth - 3) * 4
                    ≤ (3 ^ (TTop.depth - 3) * max 1 (tTop.leaves - 3)) * 4 :=
                      Nat.mul_le_mul_right 4 hdTop
                  _ = 3 ^ (TTop.depth - 3) * (4 * max 1 (tTop.leaves - 3)) := by ring
                  _ ≤ 3 ^ (TTop.depth - 3) * (3 * (t.leaves - 3)) :=
                      Nat.mul_le_mul_left _ htop_contr
                  _ = 3 ^ (TTop.depth - 3) * 3 * (t.leaves - 3) := by ring
          · intro a hH hlf
            dsimp only [ThresholdDT.eval]
            cases hq : q.eval a with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact hokSub a hH hq
            | true =>
                simp only [↓reduceIte]
                apply hokTop a
                · intro r hr
                  rcases List.mem_cons.mp hr with rfl | hrm
                  · exact hq
                  · exact hH r hrm
                · exact hlf⟩
      else
        let ⟨T, hd, hok⟩ := t.toDirectDT
        ⟨T, by
          have hz : T.depth - 3 = 0 := by omega
          rw [hz, Nat.pow_zero, Nat.pow_zero, one_mul]
          omega, hok⟩

/-- Arithmetic helper: `2 ^ (d / 3) ≤ M` whenever `4 ^ d ≤ 3 ^ d * M`. -/
theorem pow2_div3_le_of_four_three_pow {d M : Nat} (h : 4 ^ d ≤ 3 ^ d * M) :
    2 ^ (d / 3) ≤ M := by
  have hstep : ∀ k : Nat, 2 ^ k * 3 ^ (3 * k) ≤ 4 ^ (3 * k) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        have h1 : 3 * (k + 1) = 3 * k + 3 := by omega
        rw [h1, Nat.pow_add, Nat.pow_add, Nat.pow_succ]
        have h64 : 2 * 3 ^ 3 ≤ 4 ^ 3 := by decide
        calc 2 ^ k * 2 * (3 ^ (3 * k) * 3 ^ 3)
            = (2 ^ k * 3 ^ (3 * k)) * (2 * 3 ^ 3) := by ring
          _ ≤ 4 ^ (3 * k) * 4 ^ 3 := Nat.mul_le_mul ih h64
          _ = 4 ^ (3 * k + 3) := (Nat.pow_add 4 (3 * k) 3).symm
  have hrem : ∀ a b : Nat, a ≤ b → 3 ^ (b - a) * 4 ^ a ≤ 4 ^ b := by
    intro a b hab
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hsub : a + r - a = r := by omega
    rw [hsub, Nat.pow_add]
    calc 3 ^ r * 4 ^ a = 4 ^ a * 3 ^ r := by ring
      _ ≤ 4 ^ a * 4 ^ r := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) r)
  have h3k : 3 * (d / 3) ≤ d := Nat.mul_div_le d 3
  have hcomb : 2 ^ (d / 3) * 3 ^ d ≤ 4 ^ d := by
    have hsplit : 3 ^ d = 3 ^ (3 * (d / 3)) * 3 ^ (d - 3 * (d / 3)) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hsplit]
    calc 2 ^ (d / 3) * (3 ^ (3 * (d / 3)) * 3 ^ (d - 3 * (d / 3)))
        = 3 ^ (d - 3 * (d / 3)) * (2 ^ (d / 3) * 3 ^ (3 * (d / 3))) := by ring
      _ ≤ 3 ^ (d - 3 * (d / 3)) * 4 ^ (3 * (d / 3)) :=
          Nat.mul_le_mul_left _ (hstep (d / 3))
      _ ≤ 4 ^ d := hrem (3 * (d / 3)) d h3k
  have hmul : 2 ^ (d / 3) * 3 ^ d ≤ M * 3 ^ d := by
    calc 2 ^ (d / 3) * 3 ^ d ≤ 4 ^ d := hcomb
      _ ≤ 3 ^ d * M := h
      _ = M * 3 ^ d := by ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 3))

/-- Weighted linear sum of `QLineq n`s from a list `(c_i, t_i)`. -/
def linCombQLineq {n : Nat} (xs : List (ℚ × QLineq n)) : QLineq n where
  coeffs v := xs.foldr (fun ct acc => ct.1 * ct.2.coeffs v + acc) 0
  rhs := xs.foldr (fun ct acc => ct.1 * ct.2.rhs + acc) 0

private theorem linCombQLineq_evalLHS {n : Nat} (xs : List (ℚ × QLineq n)) (x : Fin n → ℚ) :
    (linCombQLineq xs).evalLHS x - (linCombQLineq xs).rhs =
      xs.foldr (fun ct acc => ct.1 * (ct.2.evalLHS x - ct.2.rhs) + acc) 0 := by
  induction xs with
  | nil =>
      dsimp only [linCombQLineq, QLineq.evalLHS, List.foldr_nil]
      have hz : ∀ us : List (Fin n), qSum us (fun u => (0 : ℚ) * x u) = 0 := by
        intro us; induction us with | nil => rfl | cons _ _ ih => simp [qSum, ih]
      rw [hz, sub_zero]
  | cons ct rest ih =>
      dsimp only [linCombQLineq, QLineq.evalLHS, List.foldr_cons] at ih ⊢
      have hadd : ∀ us : List (Fin n),
          qSum us (fun v => (ct.1 * ct.2.coeffs v +
            rest.foldr (fun ct' acc => ct'.1 * ct'.2.coeffs v + acc) 0) * x v) =
          ct.1 * qSum us (fun v => ct.2.coeffs v * x v) +
          qSum us (fun v => rest.foldr (fun ct' acc => ct'.1 * ct'.2.coeffs v + acc) 0 * x v) := by
        intro us
        induction us with
        | nil => simp [qSum]
        | cons u us' ihu =>
            change (ct.1 * ct.2.coeffs u + _) * x u + qSum us' _ =
              ct.1 * (ct.2.coeffs u * x u + qSum us' _) + (_ * x u + qSum us' _)
            rw [ihu]
            ring
      rw [hadd]
      linarith

/-- Helper: nonnegative linear combination of `QLineq`s is semantically sound on Boolean inputs. -/
private theorem linCombQLineq_cons_sound {n : Nat} (c : ℚ) (hc : 0 ≤ c) (l₁ : QLineq n)
    (rest : List (ℚ × QLineq n)) (a : Assignment n)
    (h1 : (qLineqToCPLineq l₁).eval a = true)
    (h2 : (qLineqToCPLineq (linCombQLineq rest)).eval a = true) :
    (qLineqToCPLineq (linCombQLineq ((c, l₁) :: rest))).eval a = true := by
  rw [qLineqToCPLineq_eval_iff] at h1 h2 ⊢
  dsimp only [QLineq.HoldsBool] at h1 h2 ⊢
  rw [QLineq.evalBool_eq_evalLHS] at h1 h2 ⊢
  have h1' : 0 ≤ l₁.evalLHS (fun v => if a v = true then 1 else 0) - l₁.rhs := by linarith
  have h2' : 0 ≤ (linCombQLineq rest).evalLHS (fun v => if a v = true then 1 else 0) -
      (linCombQLineq rest).rhs := by linarith
  have hcomb := linCombQLineq_evalLHS ((c, l₁) :: rest) (fun v => if a v = true then 1 else 0)
  have hrest := linCombQLineq_evalLHS rest (fun v => if a v = true then 1 else 0)
  simp only [List.foldr_cons] at hcomb
  have hnn : 0 ≤ c * (l₁.evalLHS (fun v => if a v = true then 1 else 0) - l₁.rhs) :=
    mul_nonneg hc h1'
  linarith

/-- Helper: scaling a single `QLineq` by `c ≥ 0` preserves Boolean validity. -/
private theorem linCombQLineq_singleton_sound {n : Nat} (c : ℚ) (hc : 0 ≤ c) (l₁ : QLineq n)
    (a : Assignment n) (h1 : (qLineqToCPLineq l₁).eval a = true) :
    (qLineqToCPLineq (linCombQLineq [(c, l₁)])).eval a = true := by
  have hnil : (qLineqToCPLineq (linCombQLineq ([] : List (ℚ × QLineq n)))).eval a = true := by
    rw [qLineqToCPLineq_eval_iff]
    dsimp only [QLineq.HoldsBool, QLineq.evalBool, linCombQLineq]
    have hz : ∀ us : List (Fin n), qSum us (fun u => if a u = true then (0 : ℚ) else 0) = 0 := by
      intro us
      induction us with
      | nil => rfl
      | cons _ _ ih =>
          change (if _ then (0 : ℚ) else 0) + qSum _ _ = 0
          rw [ih]; split_ifs <;> norm_num
    simp only [List.foldr_nil]
    rw [hz]
  exact linCombQLineq_cons_sound c hc l₁ [] a h1 hnil

/-- Helper: compile a non-empty list of `(c, l, tree)` into a single `SemThreshTree` deriving
`qLineqToCPLineq (linCombQLineq ...)`, with exact sum of leaves. -/
private def compileNonEmptyLin {n : Nat} {cnf : CNF n} :
    (xs : List (ℚ × Σ l : QLineq n, SemThreshTree cnf [] (qLineqToCPLineq l))) →
    xs ≠ [] →
    (∀ x ∈ xs, 0 ≤ x.1) →
    { t : SemThreshTree cnf [] (qLineqToCPLineq (linCombQLineq (xs.map fun x => (x.1, x.2.1)))) //
      t.leaves = xs.foldr (fun x acc => x.2.2.leaves + acc) 0 }
  | [], hne, _ => absurd rfl hne
  | [(c, ⟨l, t⟩)], _, hnn =>
      ⟨.unary (linCombQLineq_singleton_sound c (hnn _ List.mem_cons_self) l) t, by
        simp [SemThreshTree.leaves]⟩
  | (c, ⟨l, t⟩) :: y :: ys, _, hnn =>
      let ⟨tRest, hRest⟩ := compileNonEmptyLin (y :: ys) (by simp)
        (fun z hz => hnn z (List.mem_cons_of_mem _ hz))
      ⟨.binary (linCombQLineq_cons_sound c (hnn _ List.mem_cons_self) l _) t tRest, by
        simp only [SemThreshTree.leaves, List.foldr_cons, hRest]⟩

/-- Helper: `evalQ` of `treeLinPoly` equals `evalLHS - rhs` of `linCombQLineq`. -/
private theorem treeLinPoly_evalQ_eq_linComb {n : Nat} (lin : List (ℚ × TreeLSPlusTree n))
    (a : Assignment n) :
    (treeLinPoly lin).evalQ a =
      (linCombQLineq (lin.map fun ct => (ct.1, ct.2.conclusion))).evalLHS
        (fun v => if a v = true then 1 else 0) -
      (linCombQLineq (lin.map fun ct => (ct.1, ct.2.conclusion))).rhs := by
  rw [linCombQLineq_evalLHS]
  induction lin with
  | nil => simp [treeLinPoly]
  | cons ct rest ih =>
      simp only [treeLinPoly, List.map_cons, List.foldr_cons, QMLPoly.evalQ_add,
        QMLPoly.evalQ_scale, QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS] at ih ⊢
      linarith

/-- Helper: `evalQ` of `treeLiftPoly true lp` when all entries share lift variable `v`. -/
private theorem treeLiftPoly_evalQ_singleVar {n : Nat} (pos : Bool) (v : Fin n)
    (ls : List (ℚ × Fin n × TreeLSPlusTree n)) (hv : ∀ x ∈ ls, x.2.1 = v) (a : Assignment n) :
    (treeLiftPoly pos ls).evalQ a =
      (if a v = pos then (1 : ℚ) else 0) *
        ((linCombQLineq (ls.map fun x => (x.1, x.2.2.conclusion))).evalLHS
          (fun w => if a w = true then 1 else 0) -
        (linCombQLineq (ls.map fun x => (x.1, x.2.2.conclusion))).rhs) := by
  rw [linCombQLineq_evalLHS]
  induction ls with
  | nil => simp [treeLiftPoly]
  | cons x rest ih =>
      have hxv : x.2.1 = v := hv x List.mem_cons_self
      have hrest := ih (fun y hy => hv y (List.mem_cons_of_mem _ hy))
      simp only [treeLiftPoly, List.map_cons, List.foldr_cons, QMLPoly.evalQ_add,
        QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly,
        litPoly_eval, QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS, hxv]
      have hlit : (Lit.eval ⟨v, pos⟩ a) = (a v == pos) := by
        cases h : a v <;> cases pos <;> simp [Lit.eval, h]
      rw [hlit]
      have hbeq : (Int.cast (if (a v == pos) = true then (1 : Int) else 0) : ℚ) =
          (if a v = pos then (1 : ℚ) else 0) := by
        cases h : a v <;> cases pos <;> simp [h]
      have htree : (List.foldr (fun t acc =>
            (QMLPoly.scale t.1 ((QMLPoly.ofMLPoly (litPoly ⟨t.2.1, pos⟩)).mul
              t.2.2.conclusion.toQMLPoly)).add acc) (QMLPoly.zero n) rest).evalQ a =
          (treeLiftPoly pos rest).evalQ a := rfl
      rw [htree, hbeq, hrest]
      ring

/-- Helper: `evalQ` of `sqTermsPoly sq` is nonnegative on every Boolean assignment `a`. -/
private theorem sqTermsPoly_evalQ_nonneg {n : Nat} (sq : List (ℚ × AffineForm n))
    (hsq : ∀ s ∈ sq, 0 ≤ s.1) (a : Assignment n) :
    0 ≤ (sqTermsPoly sq).evalQ a := by
  induction sq with
  | nil => simp [sqTermsPoly]
  | cons s rest ih =>
      simp only [sqTermsPoly, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale]
      have hsq_ev : (sqCutMod01 s.2).evalQ a = s.2.evalQ a * s.2.evalQ a :=
        eval_sqCutMod01 s.2 a
      rw [hsq_ev]
      exact add_nonneg
        (mul_nonneg (hsq s List.mem_cons_self) (mul_self_nonneg _))
        (ih (fun y hy => hsq y (List.mem_cons_of_mem _ hy)))

/-- Helper: if `l.toQMLPoly.evalQ a ≥ 0`, then `(qLineqToCPLineq l).eval a = true`. -/
private theorem evalBool_of_toQMLPoly_evalQ_nonneg {n : Nat} (l : QLineq n) (a : Assignment n)
    (h : 0 ≤ l.toQMLPoly.evalQ a) : (qLineqToCPLineq l).eval a = true := by
  rw [qLineqToCPLineq_eval_iff]
  rw [QLineq.toQMLPoly_evalQ] at h
  dsimp only [QLineq.HoldsBool]
  linarith

private theorem toQMLPoly_evalQ_nonneg_of_cpEval {n : Nat} (l : QLineq n) (a : Assignment n)
    (h : (qLineqToCPLineq l).eval a = true) :
    0 ≤ l.evalLHS (fun v => if a v = true then 1 else 0) - l.rhs := by
  rw [qLineqToCPLineq_eval_iff] at h
  dsimp only [QLineq.HoldsBool] at h
  rw [QLineq.evalBool_eq_evalLHS] at h
  linarith

/-- Compile any valid `treeSingleVarLift` `TreeLSPlusTree n` into a `SemThreshTree` with leaf count
at most `t.leaves`. -/
def compileSingleVarTree {n : Nat} {cnf : CNF n} :
    ∀ (sz : Nat) (t : TreeLSPlusTree n), t.size ≤ sz → t.Valid cnf → treeSingleVarLift t →
      { s : SemThreshTree cnf [] (qLineqToCPLineq t.conclusion) // s.leaves ≤ t.leaves }
  | 0, t, hsz, _, _ => by
      have : 1 ≤ t.size := by
        cases t with
        | combine => simp [TreeLSPlusTree.size]; omega
        | _ => simp [TreeLSPlusTree.size]
      omega
  | sz + 1, .axiomClause c, _, hv, _ => by
      rw [TreeLSPlusTree.Valid] at hv
      exact ⟨.axiomClause c hv, le_refl 1⟩
  | sz + 1, .axiomNonneg v, _, _, _ =>
      ⟨.axiomTrue _ (fun a => by
        rw [qLineqToCPLineq_eval_iff]
        dsimp only [TreeLSPlusTree.conclusion, QLineq.HoldsBool, QLineq.varNonneg, QLineq.evalBool]
        have hnn : ∀ us : List (Fin n),
            0 ≤ qSum us (fun u => if a u = true then (if u = v then (1 : ℚ) else 0) else 0) := by
          intro us; induction us with
          | nil => simp [qSum]
          | cons u us' ih =>
              change (0 : ℚ) ≤ (if a u = true then (if u = v then 1 else 0) else 0) + qSum us' _
              have h1 : (0 : ℚ) ≤ (if a u = true then (if u = v then 1 else 0) else 0) := by
                split_ifs <;> norm_num
              linarith
        exact hnn (List.finRange n)), le_refl 1⟩
  | sz + 1, .axiomUpper v, _, _, _ =>
      ⟨.axiomTrue _ (fun a => by
        rw [qLineqToCPLineq_eval_iff]
        dsimp only [TreeLSPlusTree.conclusion, QLineq.HoldsBool, QLineq.varUpper, QLineq.evalBool]
        have hge : ∀ us : List (Fin n), us.Nodup →
            (-1 : ℚ) ≤ qSum us (fun u => if a u = true then (if u = v then (-1 : ℚ) else 0) else 0) := by
          intro us hnd
          induction us with
          | nil => simp [qSum]
          | cons u us' ih =>
              rw [List.nodup_cons] at hnd
              change (-1 : ℚ) ≤ (if a u = true then (if u = v then (-1 : ℚ) else 0) else 0) + qSum us' _
              by_cases huv : u = v
              · subst huv
                have hz : ∀ ws : List (Fin n), u ∉ ws →
                    qSum ws (fun w => if a w = true then (if w = u then (-1 : ℚ) else 0) else 0) = 0 := by
                  intro ws hnw
                  induction ws with
                  | nil => rfl
                  | cons w ws' ihw =>
                      change (if a w = true then (if w = u then (-1 : ℚ) else 0) else 0) + qSum ws' _ = 0
                      have hwu : w ≠ u := fun e => hnw (e ▸ List.mem_cons_self)
                      have hnw' : u ∉ ws' := fun hm => hnw (List.mem_cons_of_mem _ hm)
                      rw [ihw hnw']
                      simp [hwu]
                rw [hz us' hnd.1]
                split_ifs <;> norm_num
              · have := ih hnd.2
                simp [huv]; linarith
        exact hge (List.finRange n) (List.nodup_finRange n)), le_refl 1⟩
  | sz + 1, .axiomOne, _, _, _ =>
      ⟨.axiomTrue _ (fun a => by
        rw [qLineqToCPLineq_eval_iff]
        dsimp only [TreeLSPlusTree.conclusion, QLineq.HoldsBool, QLineq.one, QLineq.evalBool]
        have hz : ∀ us : List (Fin n), qSum us (fun u => if a u = true then (0 : ℚ) else 0) = 0 := by
          intro us; induction us with | nil => rfl | cons _ _ ih => simp [qSum, ih]
        rw [hz]; norm_num), le_refl 1⟩
  | sz + 1, .combine lin lp ln sq target, hsz, hv, hsv => by
      rw [TreeLSPlusTree.Valid] at hv
      rw [treeSingleVarLift] at hsv
      obtain ⟨hlin_v, hlp_v, hln_v, hsq_v, hequiv⟩ := hv
      obtain ⟨hvar, hlin_sv, hlp_sv, hln_sv⟩ := hsv
      -- Compile each list of children via `compileSingleVarTree sz`.
      have compLinList : ∀ (xs : List (ℚ × TreeLSPlusTree n)),
          TreeLSPlusTree.size.sumLin xs ≤ sz →
          (∀ x ∈ xs, 0 ≤ x.1 ∧ x.2.Valid cnf) →
          (∀ x ∈ xs, treeSingleVarLift x.2) →
          { ys : List (ℚ × Σ l : QLineq n, SemThreshTree cnf [] (qLineqToCPLineq l)) //
            (ys.map fun y => (y.1, y.2.1)) = (xs.map fun x => (x.1, x.2.conclusion)) ∧
            (∀ y ∈ ys, 0 ≤ y.1) ∧
            ys.foldr (fun y acc => y.2.2.leaves + acc) 0 ≤
              TreeLSPlusTree.leaves.sumLin xs } := by
        intro xs
        induction xs with
        | nil =>
            intro _ _ _
            exact ⟨[], rfl, (fun _ h => by cases h), le_refl 0⟩
        | cons x rest ihr =>
            intro hxs hxv hxsv
            simp only [TreeLSPlusTree.size.sumLin] at hxs
            let ⟨t1, ht1⟩ := compileSingleVarTree sz x.2 (by omega)
              (hxv x List.mem_cons_self).2 (hxsv x List.mem_cons_self)
            let ⟨ys, hmap, hnn, hlf⟩ := ihr (by omega)
              (fun z hz => hxv z (List.mem_cons_of_mem _ hz))
              (fun z hz => hxsv z (List.mem_cons_of_mem _ hz))
            refine ⟨(x.1, ⟨x.2.conclusion, t1⟩) :: ys, ?_, ?_, ?_⟩
            · simp only [List.map_cons, hmap]
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hym
              · exact (hxv x List.mem_cons_self).1
              · exact hnn y hym
            · simp only [List.foldr_cons, TreeLSPlusTree.leaves.sumLin]
              omega
      have compLiftList : ∀ (xs : List (ℚ × Fin n × TreeLSPlusTree n)),
          TreeLSPlusTree.size.sumLift xs ≤ sz →
          (∀ x ∈ xs, 0 ≤ x.1 ∧ x.2.2.Valid cnf) →
          (∀ x ∈ xs, treeSingleVarLift x.2.2) →
          { ys : List (ℚ × Σ l : QLineq n, SemThreshTree cnf [] (qLineqToCPLineq l)) //
            (ys.map fun y => (y.1, y.2.1)) = (xs.map fun x => (x.1, x.2.2.conclusion)) ∧
            (∀ y ∈ ys, 0 ≤ y.1) ∧
            ys.foldr (fun y acc => y.2.2.leaves + acc) 0 ≤
              TreeLSPlusTree.leaves.sumLift xs } := by
        intro xs
        induction xs with
        | nil =>
            intro _ _ _
            exact ⟨[], rfl, (fun _ h => by cases h), le_refl 0⟩
        | cons x rest ihr =>
            intro hxs hxv hxsv
            simp only [TreeLSPlusTree.size.sumLift] at hxs
            let ⟨t1, ht1⟩ := compileSingleVarTree sz x.2.2 (by omega)
              (hxv x List.mem_cons_self).2 (hxsv x List.mem_cons_self)
            let ⟨ys, hmap, hnn, hlf⟩ := ihr (by omega)
              (fun z hz => hxv z (List.mem_cons_of_mem _ hz))
              (fun z hz => hxsv z (List.mem_cons_of_mem _ hz))
            refine ⟨(x.1, ⟨x.2.2.conclusion, t1⟩) :: ys, ?_, ?_, ?_⟩
            · simp only [List.map_cons, hmap]
            · intro y hy
              rcases List.mem_cons.mp hy with rfl | hym
              · exact (hxv x List.mem_cons_self).1
              · exact hnn y hym
            · simp only [List.foldr_cons, TreeLSPlusTree.leaves.sumLift]
              omega
      simp only [TreeLSPlusTree.size] at hsz
      let ⟨ysLin, hmapLin, hnnLin, hlfLin⟩ := compLinList lin (by omega) hlin_v hlin_sv
      let ⟨ysPos, hmapPos, hnnPos, hlfPos⟩ := compLiftList lp (by omega) hlp_v hlp_sv
      let ⟨ysNeg, hmapNeg, hnnNeg, hlfNeg⟩ := compLiftList ln (by omega) hln_v hln_sv
      -- Semantic implication from the three linear-combination summaries to `target`.
      have himp_all : ∀ a : Assignment n,
          (lin ≠ [] → (qLineqToCPLineq (linCombQLineq (lin.map fun ct => (ct.1, ct.2.conclusion)))).eval a = true) →
          (lp ≠ [] → (qLineqToCPLineq (linCombQLineq (lp.map fun x => (x.1, x.2.2.conclusion)))).eval a = true) →
          (ln ≠ [] → (qLineqToCPLineq (linCombQLineq (ln.map fun x => (x.1, x.2.2.conclusion)))).eval a = true) →
          (qLineqToCPLineq target).eval a = true := by
        intro a hA hB hC
        apply evalBool_of_toQMLPoly_evalQ_nonneg
        rw [← QMLPoly.evalQ_eq_of_equiv hequiv a]
        dsimp only [treeCombinePoly]
        rw [QMLPoly.evalQ_add, QMLPoly.evalQ_add, QMLPoly.evalQ_add]
        have h1 : 0 ≤ (treeLinPoly lin).evalQ a := by
          by_cases hne : lin = []
          · subst hne; simp [treeLinPoly]
          · rw [treeLinPoly_evalQ_eq_linComb]
            exact toQMLPoly_evalQ_nonneg_of_cpEval _ a (hA hne)
        have h2 : 0 ≤ (treeLiftPoly true lp).evalQ a := by
          by_cases hne : lp = []
          · subst hne; simp [treeLiftPoly]
          · rcases hvar with ⟨hlp0, _⟩ | ⟨v, hvP, _⟩
            · exact absurd hlp0 hne
            · rw [treeLiftPoly_evalQ_singleVar true v lp hvP a]
              exact mul_nonneg (by split_ifs <;> norm_num)
                (toQMLPoly_evalQ_nonneg_of_cpEval _ a (hB hne))
        have h3 : 0 ≤ (treeLiftPoly false ln).evalQ a := by
          by_cases hne : ln = []
          · subst hne; simp [treeLiftPoly]
          · rcases hvar with ⟨_, hln0⟩ | ⟨v, _, hvN⟩
            · exact absurd hln0 hne
            · rw [treeLiftPoly_evalQ_singleVar false v ln hvN a]
              exact mul_nonneg (by split_ifs <;> norm_num)
                (toQMLPoly_evalQ_nonneg_of_cpEval _ a (hC hne))
        have h4 : 0 ≤ (sqTermsPoly sq).evalQ a := sqTermsPoly_evalQ_nonneg sq hsq_v a
        linarith
      -- Dispatch on which of `ysLin`, `ysPos`, `ysNeg` are non-empty (exact leaf budget `≤ t.leaves`).
      have hlenLin : ysLin = [] ↔ lin = [] := by
        constructor
        · intro h; rw [h] at hmapLin; exact List.map_eq_nil_iff.mp hmapLin.symm
        · intro h; rw [h] at hmapLin; exact List.map_eq_nil_iff.mp hmapLin
      have hlenPos : ysPos = [] ↔ lp = [] := by
        constructor
        · intro h; rw [h] at hmapPos; exact List.map_eq_nil_iff.mp hmapPos.symm
        · intro h; rw [h] at hmapPos; exact List.map_eq_nil_iff.mp hmapPos
      have hlenNeg : ysNeg = [] ↔ ln = [] := by
        constructor
        · intro h; rw [h] at hmapNeg; exact List.map_eq_nil_iff.mp hmapNeg.symm
        · intro h; rw [h] at hmapNeg; exact List.map_eq_nil_iff.mp hmapNeg
      have hleaves_comb : max 1 (TreeLSPlusTree.leaves.sumLin lin +
          TreeLSPlusTree.leaves.sumLift lp + TreeLSPlusTree.leaves.sumLift ln) =
          (TreeLSPlusTree.combine lin lp ln sq target).leaves := rfl
      have hEqLin := congrArg (fun z => qLineqToCPLineq (linCombQLineq z)) hmapLin
      have hEqPos := congrArg (fun z => qLineqToCPLineq (linCombQLineq z)) hmapPos
      have hEqNeg := congrArg (fun z => qLineqToCPLineq (linCombQLineq z)) hmapNeg
      by_cases hE1 : ysLin = []
      · by_cases hE2 : ysPos = []
        · by_cases hE3 : ysNeg = []
          · refine ⟨.axiomTrue _ (fun a => himp_all a (fun h => absurd (hlenLin.mp hE1) h)
              (fun h => absurd (hlenPos.mp hE2) h) (fun h => absurd (hlenNeg.mp hE3) h)), ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [← hleaves_comb]; omega
          · let ⟨t3, ht3⟩ := compileNonEmptyLin ysNeg hE3 hnnNeg
            let ⟨t3', hlf3⟩ := t3.cast hEqNeg
            refine ⟨.unary (fun a h3 => himp_all a (fun h => absurd (hlenLin.mp hE1) h)
              (fun h => absurd (hlenPos.mp hE2) h) (fun _ => h3)) t3', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf3, ht3, ← hleaves_comb]; omega
        · by_cases hE3 : ysNeg = []
          · let ⟨t2, ht2⟩ := compileNonEmptyLin ysPos hE2 hnnPos
            let ⟨t2', hlf2⟩ := t2.cast hEqPos
            refine ⟨.unary (fun a h2 => himp_all a (fun h => absurd (hlenLin.mp hE1) h)
              (fun _ => h2) (fun h => absurd (hlenNeg.mp hE3) h)) t2', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf2, ht2, ← hleaves_comb]; omega
          · let ⟨t2, ht2⟩ := compileNonEmptyLin ysPos hE2 hnnPos
            let ⟨t3, ht3⟩ := compileNonEmptyLin ysNeg hE3 hnnNeg
            let ⟨t2', hlf2⟩ := t2.cast hEqPos
            let ⟨t3', hlf3⟩ := t3.cast hEqNeg
            refine ⟨.binary (fun a h2 h3 => himp_all a (fun h => absurd (hlenLin.mp hE1) h)
              (fun _ => h2) (fun _ => h3)) t2' t3', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf2, hlf3, ht2, ht3, ← hleaves_comb]; omega
      · by_cases hE2 : ysPos = []
        · by_cases hE3 : ysNeg = []
          · let ⟨t1, ht1⟩ := compileNonEmptyLin ysLin hE1 hnnLin
            let ⟨t1', hlf1⟩ := t1.cast hEqLin
            refine ⟨.unary (fun a h1 => himp_all a (fun _ => h1)
              (fun h => absurd (hlenPos.mp hE2) h) (fun h => absurd (hlenNeg.mp hE3) h)) t1', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf1, ht1, ← hleaves_comb]; omega
          · let ⟨t1, ht1⟩ := compileNonEmptyLin ysLin hE1 hnnLin
            let ⟨t3, ht3⟩ := compileNonEmptyLin ysNeg hE3 hnnNeg
            let ⟨t1', hlf1⟩ := t1.cast hEqLin
            let ⟨t3', hlf3⟩ := t3.cast hEqNeg
            refine ⟨.binary (fun a h1 h3 => himp_all a (fun _ => h1)
              (fun h => absurd (hlenPos.mp hE2) h) (fun _ => h3)) t1' t3', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf1, hlf3, ht1, ht3, ← hleaves_comb]; omega
        · by_cases hE3 : ysNeg = []
          · let ⟨t1, ht1⟩ := compileNonEmptyLin ysLin hE1 hnnLin
            let ⟨t2, ht2⟩ := compileNonEmptyLin ysPos hE2 hnnPos
            let ⟨t1', hlf1⟩ := t1.cast hEqLin
            let ⟨t2', hlf2⟩ := t2.cast hEqPos
            refine ⟨.binary (fun a h1 h2 => himp_all a (fun _ => h1)
              (fun _ => h2) (fun h => absurd (hlenNeg.mp hE3) h)) t1' t2', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf1, hlf2, ht1, ht2, ← hleaves_comb]; omega
          · let ⟨t1, ht1⟩ := compileNonEmptyLin ysLin hE1 hnnLin
            let ⟨t2, ht2⟩ := compileNonEmptyLin ysPos hE2 hnnPos
            let ⟨t3, ht3⟩ := compileNonEmptyLin ysNeg hE3 hnnNeg
            let ⟨t1', hlf1⟩ := t1.cast hEqLin
            let ⟨t2', hlf2⟩ := t2.cast hEqPos
            let ⟨t3', hlf3⟩ := t3.cast hEqNeg
            refine ⟨.ternary (fun a h1 h2 h3 => himp_all a (fun _ => h1)
              (fun _ => h2) (fun _ => h3)) t1' t2' t3', ?_⟩
            dsimp only [SemThreshTree.leaves]; rw [hlf1, hlf2, hlf3, ht1, ht2, ht3, ← hleaves_comb]
            omega

/-- **Syntactic Single-Variable-Lift `TreeLS₊` (and `TreeLS0`) to `ThresholdDT` Compilation
(`singleVarLift_to_thresholdDT`):**
Every `TreeLSPlusSingleVarProof cnf` (arbitrary PSD cuts, arbitrary rational weights,
single-variable lift per node) compiles into a `ThresholdDT n` solving `Search(cnf)` with
`2 ^ ((T.depth - 3) / 3) ≤ π.tree.leaves`. -/
def singleVarLift_to_thresholdDT {n : Nat} {cnf : CNF n}
    (π : TreeLSPlusSingleVarProof cnf) :
    { T : ThresholdDT n // T.Solves cnf ∧ 2 ^ ((T.depth - 3) / 3) ≤ π.tree.leaves } :=
  let ⟨s, hsl⟩ := compileSingleVarTree π.tree.size π.tree (le_refl _) π.valid π.single_var_lift
  let ⟨T, h43, hok⟩ := semThreshTree_to_thresholdDT s.leaves s (le_refl _)
  ⟨T, by
    refine ⟨fun a => hok a (fun _ h => by cases h) ?_, ?_⟩
    · rw [Bool.eq_false_iff]
      intro ht
      have hhb := (qLineqToCPLineq_eval_iff _ a).mp ht
      have hc := π.contra
      dsimp only [QLineq.isContradiction] at hc
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq] at hc
      dsimp only [QLineq.HoldsBool, QLineq.evalBool] at hhb
      have hz : ∀ us : List (Fin n),
          qSum us (fun v => if a v = true then π.tree.conclusion.coeffs v else 0) = 0 := by
        intro us; induction us with
        | nil => rfl
        | cons u us' ih =>
            change (if a u = true then π.tree.conclusion.coeffs u else 0) + qSum us' _ = 0
            rw [ih, hc.1 u]
            split_ifs <;> simp
      rw [hz] at hhb
      linarith [hc.2]
    · have h2 := pow2_div3_le_of_four_three_pow h43
      have hmax_le : max 1 (s.leaves - 3) ≤ π.tree.leaves := by
        have hp := s.leaves_pos; omega
      exact Nat.le_trans h2 hmax_le⟩

/-- **Syntactic Single-Variable-Lift `TreeLS₊` (and `TreeLS0`) to Two-Party `RealProtocol`
(`singleVarLift_to_realProtocol`):**
Given any Alice/Bob variable split `isAlice : Fin n → Bool` and encodings `encA : X → Assignment n`,
`encB : Y → Assignment n`, every `TreeLSPlusSingleVarProof cnf` compiles to a `RealProtocol`
solving `Search(cnf)` on combined assignments with `2 ^ ((P.depth - 3) / 3) ≤ π.tree.leaves`. -/
def singleVarLift_to_realProtocol {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (π : TreeLSPlusSingleVarProof cnf) :
    { P : RealProtocol X Y (Clause n) //
      (∀ x y, let a := fun v => if isAlice v then encA x v else encB y v
              P.eval x y ∈ cnf ∧ (P.eval x y).eval a = false) ∧
      2 ^ ((P.depth - 3) / 3) ≤ π.tree.leaves } :=
  let ⟨T, hsol, hlb⟩ := singleVarLift_to_thresholdDT π
  ⟨thresholdDT_to_realProtocol isAlice encA encB T,
    fun x y => by
      rw [thresholdDT_to_realProtocol_eval]
      exact hsol _,
    by rw [thresholdDT_to_realProtocol_depth]; exact hlb⟩

/-- Every `TreeLSPlusTree n` satisfies `t.leaves ≤ t.size`. -/
theorem treeLSPlusTree_leaves_le_size {n : Nat} (t : TreeLSPlusTree n) :
    t.leaves ≤ t.size := by
  induction ht : t.size using Nat.strong_induction_on generalizing t with
  | h sz ih =>
      cases t with
      | axiomClause _ => simp [TreeLSPlusTree.leaves, TreeLSPlusTree.size] at ht ⊢; omega
      | axiomNonneg _ => simp [TreeLSPlusTree.leaves, TreeLSPlusTree.size] at ht ⊢; omega
      | axiomUpper _ => simp [TreeLSPlusTree.leaves, TreeLSPlusTree.size] at ht ⊢; omega
      | axiomOne => simp [TreeLSPlusTree.leaves, TreeLSPlusTree.size] at ht ⊢; omega
      | combine lin lp ln _ _ =>
          have hlin : ∀ xs : List (ℚ × TreeLSPlusTree n),
              TreeLSPlusTree.size.sumLin xs < sz →
              TreeLSPlusTree.leaves.sumLin xs ≤ TreeLSPlusTree.size.sumLin xs := by
            intro xs
            induction xs with
            | nil => intro _; exact le_refl 0
            | cons x rest ihx =>
                intro hlt
                simp only [TreeLSPlusTree.size.sumLin, TreeLSPlusTree.leaves.sumLin] at hlt ⊢
                have h1 := ih x.2.size (by omega) x.2 rfl
                have h2 := ihx (by omega)
                omega
          have hlift : ∀ xs : List (ℚ × Fin n × TreeLSPlusTree n),
              TreeLSPlusTree.size.sumLift xs < sz →
              TreeLSPlusTree.leaves.sumLift xs ≤ TreeLSPlusTree.size.sumLift xs := by
            intro xs
            induction xs with
            | nil => intro _; exact le_refl 0
            | cons x rest ihx =>
                intro hlt
                simp only [TreeLSPlusTree.size.sumLift, TreeLSPlusTree.leaves.sumLift] at hlt ⊢
                have h1 := ih x.2.2.size (by omega) x.2.2 rfl
                have h2 := ihx (by omega)
                omega
          simp only [TreeLSPlusTree.size] at ht
          have h1 := hlin lin (by omega)
          have h2 := hlift lp (by omega)
          have h3 := hlift ln (by omega)
          simp only [TreeLSPlusTree.leaves, TreeLSPlusTree.size]
          omega

/-- Corollary for `TreeLS0Proof`: any `RealProtocol` depth lower bound `d` yields a
`2 ^ ((d - 3) / 3)` leaf and size lower bound on every `TreeLS0Proof cnf`. -/
theorem treeLS0_exp_lb_of_realProtocol_depth {n : Nat} {X Y : Type} {cnf : CNF n}
    (isAlice : Fin n → Bool) (encA : X → Assignment n) (encB : Y → Assignment n)
    (d : Nat)
    (hlb : ∀ P : RealProtocol X Y (Clause n),
      (∀ x y, let a := fun v => if isAlice v then encA x v else encB y v
              P.eval x y ∈ cnf ∧ (P.eval x y).eval a = false) → d ≤ P.depth)
    (π : TreeLS0Proof cnf) :
    2 ^ ((d - 3) / 3) ≤ π.tree.leaves ∧ 2 ^ ((d - 3) / 3) ≤ π.tree.size := by
  obtain ⟨P, hok, hpow⟩ := singleVarLift_to_realProtocol isAlice encA encB (TreeLS0Proof.toSingleVar π)
  have hd : d ≤ P.depth := hlb P hok
  have hmono : (d - 3) / 3 ≤ (P.depth - 3) / 3 := Nat.div_le_div_right (Nat.sub_le_sub_right hd 3)
  have h1 : 2 ^ ((d - 3) / 3) ≤ π.tree.leaves :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hmono) hpow
  exact ⟨h1, Nat.le_trans h1 (treeLSPlusTree_leaves_le_size π.tree)⟩

/-! ## Section 4: Objective-Bound Branch Certificates & the FGLSS Reduction -/

/-- Branch-and-project objective penalty inequality asserting
`∑_u obj u * x_u - B + ∑_{ρ(u)=false} pen u * x_u + ∑_{ρ(u)=true} pen u * (1 - x_u) ≥ 0`. -/
def objBoundPenaltyIneq {n : Nat} (obj : Fin n → ℚ) (B : ℚ) (ρ : PartialAssign n)
    (pen : Fin n → ℚ) : QLineq n where
  coeffs u := obj u + match ρ u with
    | none => 0
    | some false => pen u
    | some true => -pen u
  rhs := B - qSum (List.finRange n) (fun u => match ρ u with
    | some true => pen u
    | _ => 0)

/-- On any fractional point `x` agreeing with `ρ`, `objBoundPenaltyIneq obj B ρ pen` evaluates
to `∑_u obj u * x u - B`. -/
theorem objBoundPenaltyIneq_evalPointQ_agree {n : Nat} {obj : Fin n → ℚ} {B : ℚ}
    {ρ : PartialAssign n} {pen : Fin n → ℚ} {x : Fin n → ℚ} (hag : AgreeOn x ρ) :
    evalPointQ x (objBoundPenaltyIneq obj B ρ pen).toQMLPoly =
      qSum (List.finRange n) (fun u => obj u * x u) - B := by
  rw [qLineq_toQMLPoly_evalPointQ]
  dsimp only [QLineq.evalLHS, objBoundPenaltyIneq]
  have haux : ∀ xs : List (Fin n),
      qSum xs (fun u => (obj u + match ρ u with
        | none => 0 | some false => pen u | some true => -pen u) * x u) +
      qSum xs (fun u => match ρ u with | some true => pen u | _ => 0) =
      qSum xs (fun u => obj u * x u) := by
    intro xs
    induction xs with
    | nil => simp [qSum]
    | cons u us ih =>
        have hstep : (obj u + match ρ u with
            | none => 0 | some false => pen u | some true => -pen u) * x u +
            (match ρ u with | some true => pen u | _ => 0) = obj u * x u := by
          cases hρu : ρ u with
          | none => ring
          | some b =>
              have hxu := hag u b hρu
              cases b with
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at hxu; rw [hxu]; ring
              | true => simp only [↓reduceIte] at hxu; rw [hxu]; ring
        change _ + qSum us _ + (_ + qSum us _) = _ + qSum us _
        linarith
  have := haux (List.finRange n)
  linarith

/-- Validity of a branch-and-project tree `LSBranchTree n` as a certificate of the linear
objective lower bound `∑_u obj u * x_u ≥ B` over `cnf` with `≤ r`-round `LS`/`LS₊` leaves. -/
def lsBranchValidObj {n : Nat} (cnf : CNF n) (r : Nat) (linearOnly : Bool)
    (obj : Fin n → ℚ) (B : ℚ) : LSBranchTree n → PartialAssign n → Prop
  | .leaf _ pen deriv, ρ =>
      (∀ u, 0 ≤ pen u) ∧
      deriv.Valid cnf ∧
      deriv.rounds ≤ r ∧
      (linearOnly = true → deriv.IsLinearLS) ∧
      deriv.conclusion = objBoundPenaltyIneq obj B ρ pen
  | .branch v l rTree, ρ =>
      ρ v = none ∧
      lsBranchValidObj cnf r linearOnly obj B l (assignSet ρ v false) ∧
      lsBranchValidObj cnf r linearOnly obj B rTree (assignSet ρ v true)

/-- Bundled branch-and-project `LS` (`linearOnly = true`) or `LS₊` (`linearOnly = false`)
certificate of `∑_u obj u * x_u ≥ B` over `cnf` with `≤ r`-round leaves. -/
structure LSBranchOptProof (r : Nat) (linearOnly : Bool) {n : Nat} (cnf : CNF n)
    (obj : Fin n → ℚ) (B : ℚ) where
  -- Underlying branch-and-project tree.
  tree : LSBranchTree n
  -- Validity starting from `emptyAssign n`.
  valid : lsBranchValidObj cnf r linearOnly obj B tree (emptyAssign n)

/-- Soundness of `LSBranchOptProof`: every Boolean assignment satisfying `cnf` satisfies
`∑_u obj u * (if a u then 1 else 0) ≥ B`. -/
theorem lsBranchOptProof_sound {r n : Nat} {linearOnly : Bool} {cnf : CNF n}
    {obj : Fin n → ℚ} {B : ℚ} (π : LSBranchOptProof r linearOnly cnf obj B)
    (a : Assignment n) (hsat : CNF.eval cnf a = true) :
    B ≤ qSum (List.finRange n) (fun u => obj u * assignToRat a u) := by
  have hgen : ∀ (t : LSBranchTree n) (ρ : PartialAssign n),
      lsBranchValidObj cnf r linearOnly obj B t ρ → AgreeOn (assignToRat a) ρ →
      B ≤ qSum (List.finRange n) (fun u => obj u * assignToRat a u) := by
    intro t
    induction t with
    | leaf _ pen deriv =>
        intro ρ ⟨_, hdv, _, _, hconc⟩ hag
        have hge := treeLSPlusTree_sound_bool deriv hdv a hsat
        rw [hconc, QLineq.toQMLPoly_evalQ, QLineq.evalBool_eq_evalLHS] at hge
        have heq := objBoundPenaltyIneq_evalPointQ_agree (obj := obj) (B := B) (ρ := ρ)
          (pen := pen) hag
        rw [qLineq_toQMLPoly_evalPointQ] at heq
        have hfun : (fun w => if a w = true then (1 : ℚ) else 0) = assignToRat a :=
          funext fun w => by cases h : a w <;> simp [assignToRat, h]
        rw [hfun] at hge
        linarith
    | branch v l rt ihL ihR =>
        intro ρ ⟨_, hl, hr⟩ hag
        cases hav : a v with
        | false =>
            refine ihL (assignSet ρ v false) hl fun u b hub => ?_
            by_cases huv : u = v
            · subst huv; simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
              subst hub; simp [assignToRat, hav]
            · simp only [assignSet, huv, ↓reduceIte] at hub; exact hag u b hub
        | true =>
            refine ihR (assignSet ρ v true) hr fun u b hub => ?_
            by_cases huv : u = v
            · subst huv; simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
              subst hub; simp [assignToRat, hav]
            · simp only [assignSet, huv, ↓reduceIte] at hub; exact hag u b hub
  exact hgen π.tree (emptyAssign n) π.valid (fun _ _ h => by simp [emptyAssign] at h)

/-- Objective-bounded protection-matrix Prover–Delayer adversary: every invariant state
exhibits a protected point `x` agreeing with `ρ` whose objective value is strictly below `B`. -/
structure OptProtectionDelayer (r : Nat) (linearOnly : Bool) {n : Nat} (cnf : CNF n)
    (obj : Fin n → ℚ) (B : ℚ) where
  -- Adversary state space.
  State : Type
  -- Initial state.
  init : State
  -- Compatibility invariant with branch path `ρ`.
  inv : State → PartialAssign n → Prop
  -- Guaranteed binary branching depth potential.
  pot : State → Nat
  -- Initial invariant witness.
  init_inv : inv init (emptyAssign n)
  -- Protected fractional witness with objective strictly below `B`.
  protect : ∀ s ρ, inv s ρ →
    ∃ x : Fin n → ℚ, AgreeOn x ρ ∧
      (if linearOnly then LSPolytope r (cnfToPolySystem cnf) x
       else LSPlusMatPolytope r (cnfToPolySystem cnf) x) ∧
      qSum (List.finRange n) (fun u => obj u * x u) < B
  -- Branch transition when `0 < pot s`.
  step : ∀ s ρ, inv s ρ → 0 < pot s → ∀ v : Fin n, ρ v = none →
    (∃ sF, inv sF (assignSet ρ v false) ∧ pot s ≤ pot sF) ∨
    (∃ sT, inv sT (assignSet ρ v true) ∧ pot s ≤ pot sT) ∨
    (∃ sF sT, inv sF (assignSet ρ v false) ∧ inv sT (assignSet ρ v true) ∧
      pot s ≤ pot sF + 1 ∧ pot s ≤ pot sT + 1)

/-- Exponential leaf and size lower bound for `LSBranchOptProof` from an `OptProtectionDelayer`. -/
theorem optProtectionDelayer_exp_lb {r n : Nat} {linearOnly : Bool} {cnf : CNF n}
    {obj : Fin n → ℚ} {B : ℚ}
    (D : OptProtectionDelayer r linearOnly cnf obj B)
    (π : LSBranchOptProof r linearOnly cnf obj B) :
    2 ^ (D.pot D.init) ≤ π.tree.leaves ∧ 2 ^ (D.pot D.init) ≤ π.tree.size := by
  have hgen : ∀ (t : LSBranchTree n) (ρ : PartialAssign n) (s : D.State),
      lsBranchValidObj cnf r linearOnly obj B t ρ → D.inv s ρ → 2 ^ (D.pot s) ≤ t.leaves := by
    intro t
    induction t with
    | leaf _ pen deriv =>
        intro ρ s ⟨_, hdv, hdr, hlin, hconc⟩ hinv
        exfalso
        obtain ⟨x, hag, hprot, hlt⟩ := D.protect s ρ hinv
        have hge : 0 ≤ evalPointQ x deriv.conclusion.toQMLPoly := by
          cases linearOnly with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hprot
              exact treeLSPlusTree_sound_lsPlusMatPolytope deriv hdv hdr hprot
          | true =>
              simp only [↓reduceIte] at hprot
              exact treeLSTree_sound_lsPolytope deriv hdv (hlin rfl) hdr hprot
        rw [hconc, objBoundPenaltyIneq_evalPointQ_agree hag] at hge
        linarith
    | branch v l rt ihL ihR =>
        intro ρ s ⟨hnone, hvL, hvR⟩ hinv
        by_cases hp0 : D.pot s = 0
        · rw [hp0, Nat.pow_zero]; exact lsBranchTree_leaves_pos (.branch v l rt)
        · have hpos : 0 < D.pot s := Nat.pos_of_ne_zero hp0
          rcases D.step s ρ hinv hpos v hnone with
            ⟨sF, hinvF, hleF⟩ | ⟨sT, hinvT, hleT⟩ | ⟨sF, sT, hinvF, hinvT, hleF, hleT⟩
          · have h1 := ihL (assignSet ρ v false) sF hvL hinvF
            have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hleF
            dsimp only [LSBranchTree.leaves]; omega
          · have h1 := ihR (assignSet ρ v true) sT hvR hinvT
            have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hleT
            dsimp only [LSBranchTree.leaves]; omega
          · have h1 := ihL (assignSet ρ v false) sF hvL hinvF
            have h2 := ihR (assignSet ρ v true) sT hvR hinvT
            obtain ⟨k, hk⟩ : ∃ k, D.pot s = k + 1 := ⟨D.pot s - 1, by omega⟩
            have hpF : 2 ^ k ≤ 2 ^ D.pot sF :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            have hpT : 2 ^ k ≤ 2 ^ D.pot sT :=
              Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega)
            rw [hk, Nat.pow_succ]; dsimp only [LSBranchTree.leaves]; omega
  have hl := hgen π.tree (emptyAssign n) D.init π.valid D.init_inv
  exact ⟨hl, Nat.le_trans hl (lsBranchTree_leaves_le_size π.tree)⟩

/-! ### The FGLSS Reduction from `𝔽₂` Linear Systems to Vertex Cover -/

/-- Support variables of row `i` of `M : F2Matrix m n`. -/
def f2RowSupp {m n : Nat} (M : F2Matrix m n) (i : Fin m) : List (Fin n) :=
  (List.finRange n).filter (fun j => M i j)

/-- Enumerate all `2 ^ |vs|` Boolean partial assignments on `vs : List (Fin n)`. -/
def allLocalAssigns {n : Nat} : List (Fin n) → List (List (Fin n × Bool))
  | [] => [[]]
  | v :: vs =>
      let rest := allLocalAssigns vs
      rest.map (fun α => (v, false) :: α) ++ rest.map (fun α => (v, true) :: α)

/-- XOR parity of the Boolean values in a local assignment `α : List (Fin n × Bool)`. -/
def localAssignXor {n : Nat} : List (Fin n × Bool) → Bool
  | [] => false
  | (_, b) :: rest => xor b (localAssignXor rest)

/-- Satisfying local assignments to row `i` of `M x = b` (exact parity `b i`). -/
def rowSatLocalAssigns {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (i : Fin m) :
    List (List (Fin n × Bool)) :=
  (allLocalAssigns (f2RowSupp M i)).filter (fun α => localAssignXor α == b i)

/-- Vertex list of the FGLSS graph `fglssGraph M b`: pairs `(i, α)` of a row `i : Fin m` and a
satisfying local assignment `α ∈ rowSatLocalAssigns M b i`. -/
def fglssVerts {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) :
    List (Fin m × List (Fin n × Bool)) :=
  (List.finRange m).flatMap fun i => (rowSatLocalAssigns M b i).map (fun α => (i, α))

/-- Lookup the `(row, localAssign)` pair for vertex `u : Fin (fglssVerts M b).length`. -/
def fglssVertAt {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (u : Fin (fglssVerts M b).length) : Fin m × List (Fin n × Bool) :=
  (fglssVerts M b).get u

/-- Two local assignments conflict when they assign opposite Booleans to some variable `w`. -/
def localAssignsConflict {n : Nat} (α β : List (Fin n × Bool)) : Bool :=
  α.any fun p => β.any fun q => (p.1 == q.1) && (p.2 != q.2)

/-- The **FGLSS Graph** `fglssGraph M b` over `N := (fglssVerts M b).length` vertices:
distinct vertices `(i, α)` and `(j, β)` are adjacent iff `i = j` (same-row clique) or
`localAssignsConflict α β = true` (inconsistent variable assignments). -/
def fglssGraph {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) :
    SimpleGraphSpec (fglssVerts M b).length where
  adj u v :=
    if u = v then false
    else
      let pu := fglssVertAt M b u
      let pv := fglssVertAt M b v
      (pu.1 == pv.1) || localAssignsConflict pu.2 pv.2
  symm u v := by
    by_cases huv : u = v
    · subst huv; simp
    · have hvu : v ≠ u := fun h => huv h.symm
      simp only [huv, hvu, ↓reduceIte]
      have heq1 : ((fglssVertAt M b u).1 == (fglssVertAt M b v).1) =
          ((fglssVertAt M b v).1 == (fglssVertAt M b u).1) := by
        cases h : ((fglssVertAt M b u).1 == (fglssVertAt M b v).1) with
        | true => rw [beq_iff_eq] at h; simp [h]
        | false =>
            have hne : (fglssVertAt M b u).1 ≠ (fglssVertAt M b v).1 :=
              beq_eq_false_iff_ne.mp h
            symm; exact beq_false_of_ne (Ne.symm hne)
      have heq2 : localAssignsConflict (fglssVertAt M b u).2 (fglssVertAt M b v).2 =
          localAssignsConflict (fglssVertAt M b v).2 (fglssVertAt M b u).2 := by
        dsimp only [localAssignsConflict]
        cases h : List.any _ _ with
        | true =>
            symm
            rw [List.any_eq_true] at h ⊢
            rcases h with ⟨p, hp, hq⟩
            rw [List.any_eq_true] at hq
            rcases hq with ⟨q, hqmem, hcond⟩
            refine ⟨q, hqmem, List.any_eq_true.mpr ⟨p, hp, ?_⟩⟩
            simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond ⊢
            exact ⟨hcond.1.symm, hcond.2.symm⟩
        | false =>
            symm
            rw [Bool.eq_false_iff]
            intro hcontra
            rw [List.any_eq_true] at hcontra
            rcases hcontra with ⟨q, hqmem, hp⟩
            rw [List.any_eq_true] at hp
            rcases hp with ⟨p, hpmem, hcond⟩
            have ht : (fglssVertAt M b u).2.any (fun p' =>
                (fglssVertAt M b v).2.any (fun q' => (p'.1 == q'.1) && (p'.2 != q'.2))) = true := by
              rw [List.any_eq_true]
              refine ⟨p, hpmem, List.any_eq_true.mpr ⟨q, hqmem, ?_⟩⟩
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond ⊢
              exact ⟨hcond.1.symm, hcond.2.symm⟩
            rw [ht] at h; cases h
      rw [heq1, heq2]
  irrefl u := by simp

/-- Canonical `N`-variable Vertex Cover edge CNF `vcEdgeCNF G`: contains `[⟨u, true⟩, ⟨v, true⟩]`
(`x_u + x_v ≥ 1`) for every ordered adjacent pair `(u, v)` in `G`. -/
def vcEdgeCNF {N : Nat} (G : SimpleGraphSpec N) : CNF N :=
  (List.finRange N).flatMap fun u =>
    ((List.finRange N).filter (fun v => G.adj u v)).map fun v => [⟨u, true⟩, ⟨v, true⟩]

/-- A subset `C : Finset (Fin N)` is a vertex cover of `G` when every edge has an endpoint in `C`. -/
def IsVertexCoverSet {N : Nat} (G : SimpleGraphSpec N) (C : Finset (Fin N)) : Prop :=
  ∀ u v : Fin N, G.adj u v = true → u ∈ C ∨ v ∈ C

/-- Complement duality: `C` is a vertex cover of `G` iff `Cᶜ` is an independent set of `G`. -/
theorem isVertexCoverSet_iff_compl_isIndSet {N : Nat} (G : SimpleGraphSpec N)
    (C : Finset (Fin N)) :
    IsVertexCoverSet G C ↔ IsIndSet G Cᶜ := by
  constructor
  · intro hvc u hu v hv
    rw [Finset.mem_compl] at hu hv
    cases hadj : G.adj u v with
    | false => rfl
    | true =>
        rcases hvc u v hadj with h | h
        · exact absurd h hu
        · exact absurd h hv
  · intro hind u v hadj
    by_contra h
    push Not at h
    have hu : u ∈ Cᶜ := Finset.mem_compl.mpr h.1
    have hv : v ∈ Cᶜ := Finset.mem_compl.mpr h.2
    have hf := hind u hu v hv
    rw [hadj] at hf; cases hf

/-- Number of equations of `M x = b` satisfied by a Boolean assignment `a : Fin n → Bool`. -/
def satCountF2 {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (a : Fin n → Bool) : Nat :=
  ((List.finRange m).filter (fun i => f2MatVec M a i == b i)).length

/-- Number of equations of `M x = b` violated by `a : Fin n → Bool`. -/
def unsatCountF2 {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (a : Fin n → Bool) : Nat :=
  ((List.finRange m).filter (fun i => f2MatVec M a i != b i)).length

/-- Exact partition `satCountF2 M b a + unsatCountF2 M b a = m`. -/
theorem satCountF2_add_unsatCountF2 {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (a : Fin n → Bool) : satCountF2 M b a + unsatCountF2 M b a = m := by
  dsimp only [satCountF2, unsatCountF2]
  have haux : ∀ xs : List (Fin m),
      (xs.filter (fun i => f2MatVec M a i == b i)).length +
      (xs.filter (fun i => f2MatVec M a i != b i)).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons i rest ih =>
        simp only [List.filter_cons, List.length_cons]
        cases f2MatVec M a i <;> cases b i <;> simp <;> omega
  rw [haux (List.finRange m), List.length_finRange]

/-- Helper: every `α ∈ allLocalAssigns vs` has domain `vs` (`α.map Prod.fst = vs`). -/
private theorem allLocalAssigns_dom {n : Nat} :
    ∀ (vs : List (Fin n)) (α : List (Fin n × Bool)),
      α ∈ allLocalAssigns vs → α.map Prod.fst = vs
  | [], _, h => by simp [allLocalAssigns] at h; subst h; rfl
  | v :: vs, α, h => by
      simp only [allLocalAssigns, List.mem_append, List.mem_map] at h
      rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
      · simp [allLocalAssigns_dom vs β hβ]
      · simp [allLocalAssigns_dom vs β hβ]

/-- Helper: if `a : Fin n → Bool` agrees with `α ∈ allLocalAssigns vs`, then `xorList a vs = localAssignXor α`. -/
private theorem xorList_eq_localAssignXor {n : Nat} (a : Fin n → Bool) :
    ∀ (vs : List (Fin n)) (α : List (Fin n × Bool)),
      α ∈ allLocalAssigns vs → (∀ p ∈ α, a p.1 = p.2) →
      xorList a vs = localAssignXor α
  | [], _, h, _ => by simp [allLocalAssigns] at h; subst h; rfl
  | v :: vs, α, h, hag => by
      simp only [allLocalAssigns, List.mem_append, List.mem_map] at h
      rcases h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, rfl⟩
      · simp only [xorList, localAssignXor]
        rw [hag (v, false) List.mem_cons_self,
          xorList_eq_localAssignXor a vs β hβ (fun p hp => hag p (List.mem_cons_of_mem _ hp))]
      · simp only [xorList, localAssignXor]
        rw [hag (v, true) List.mem_cons_self,
          xorList_eq_localAssignXor a vs β hβ (fun p hp => hag p (List.mem_cons_of_mem _ hp))]

/-- Helper: `f2MatVec M a i = xorList a (f2RowSupp M i)`. -/
private theorem f2MatVec_eq_xorList_rowSupp {m n : Nat} (M : F2Matrix m n) (a : Fin n → Bool)
    (i : Fin m) : f2MatVec M a i = xorList a (f2RowSupp M i) := by
  dsimp only [f2MatVec, f2Dot, f2RowSupp]
  have haux : ∀ xs : List (Fin n),
      xs.foldl (fun acc j => xor acc (M i j && a j)) false =
      xorList a (xs.filter (fun j => M i j)) := by
    have hgen : ∀ (xs : List (Fin n)) (init : Bool),
        xs.foldl (fun acc j => xor acc (M i j && a j)) init =
        xor init (xorList a (xs.filter (fun j => M i j))) := by
      intro xs
      induction xs with
      | nil => intro init; simp [xorList]
      | cons j rest ih =>
          intro init
          simp only [List.foldl_cons, List.filter_cons]
          cases hM : M i j with
          | false =>
              simp only [Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte]
              exact ih init
          | true =>
              simp only [Bool.true_and, ↓reduceIte, xorList]
              rw [ih (xor init (a j)), Bool.xor_assoc]
    intro xs; rw [hgen xs false, Bool.false_xor]
  exact haux (List.finRange n)

/-- **FGLSS Independent-Set Soundness (`fglss_indSet_le_satCount`):**
Every independent set `I` of `fglssGraph M b` induces a global assignment `a : Fin n → Bool`
satisfying at least `I.card` equations of `M x = b`. -/
theorem fglss_indSet_le_satCount {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (I : Finset (Fin (fglssVerts M b).length)) (hI : IsIndSet (fglssGraph M b) I) :
    ∃ a : Fin n → Bool, I.card ≤ satCountF2 M b a := by
  let a : Fin n → Bool := fun w =>
    decide (∃ u ∈ I, (w, true) ∈ (fglssVertAt M b u).2)
  refine ⟨a, ?_⟩
  let rowOf : Fin (fglssVerts M b).length → Fin m :=
    fun u => (fglssVertAt M b u).1
  -- Distinct vertices in `I` map to distinct rows.
  have hinj : Set.InjOn rowOf (I : Set (Fin (fglssVerts M b).length)) := by
    intro u hu v hv heq
    by_contra huv
    have hnf := hI u hu v hv
    dsimp only [fglssGraph] at hnf
    simp only [huv, ↓reduceIte] at hnf
    have hbeq : (fglssVertAt M b u).1 == (fglssVertAt M b v).1 :=
      beq_iff_eq.mpr heq
    rw [hbeq] at hnf
    simp at hnf
  -- Every vertex `u ∈ I` has its local assignment matched by `a`, so its row is satisfied.
  have hmem_sat : ∀ u ∈ I, rowOf u ∈ (List.finRange m).filter (fun i => f2MatVec M a i == b i) := by
    intro u hu
    rw [List.mem_filter]
    refine ⟨List.mem_finRange _, beq_iff_eq.mpr ?_⟩
    have hget : fglssVertAt M b u ∈ fglssVerts M b := List.get_mem _ _
    dsimp only [fglssVerts] at hget
    rw [List.mem_flatMap] at hget
    obtain ⟨i, _, hi⟩ := hget
    rw [List.mem_map] at hi
    obtain ⟨α, hα, heq⟩ := hi
    have hrow : rowOf u = i := by
      dsimp only [rowOf]; rw [← heq]
    have hα_eq : (fglssVertAt M b u).2 = α := by rw [← heq]
    rw [hrow, f2MatVec_eq_xorList_rowSupp]
    dsimp only [rowSatLocalAssigns] at hα
    rw [List.mem_filter, beq_iff_eq] at hα
    rw [xorList_eq_localAssignXor a (f2RowSupp M i) α hα.1]
    · exact hα.2
    · intro p hp
      cases hp2 : p.2 with
      | true =>
          dsimp only [a]
          rw [decide_eq_true_eq]
          exact ⟨u, hu, by rw [hα_eq]; exact hp2 ▸ hp⟩
      | false =>
          dsimp only [a]
          rw [decide_eq_false_iff_not]
          rintro ⟨v, hv, hvt⟩
          by_cases huv : u = v
          · subst huv
            rw [hα_eq] at hvt
            -- `α` comes from `allLocalAssigns (f2RowSupp M i)`, where `f2RowSupp M i` is `Nodup`,
            -- so `α` cannot contain both `(p.1, false)` and `(p.1, true)`.
            have hnd : (f2RowSupp M i).Nodup := (List.nodup_finRange n).filter _
            have hnd_α : (α.map Prod.fst).Nodup := by
              rw [allLocalAssigns_dom (f2RowSupp M i) α hα.1]; exact hnd
            have huniq : ∀ (xs : List (Fin n × Bool)), (xs.map Prod.fst).Nodup →
                ∀ (w : Fin n) (b₁ b₂ : Bool), (w, b₁) ∈ xs → (w, b₂) ∈ xs → b₁ = b₂ := by
              intro xs
              induction xs with
              | nil => intro _ _ _ _ h; cases h
              | cons x rest ihx =>
                  intro hnd' w b₁ b₂ hm1 hm2
                  simp only [List.map_cons, List.nodup_cons] at hnd'
                  rcases List.mem_cons.mp hm1 with h1 | hm1'
                  · rcases List.mem_cons.mp hm2 with h2 | hm2'
                    · rw [← h1] at h2; exact congrArg Prod.snd h2.symm
                    · exfalso
                      have hxw : x.1 = w := (congrArg Prod.fst h1).symm
                      rw [hxw] at hnd'
                      exact hnd'.1 (List.mem_map.mpr ⟨(w, b₂), hm2', rfl⟩)
                  · rcases List.mem_cons.mp hm2 with h2 | hm2'
                    · exfalso
                      have hxw : x.1 = w := (congrArg Prod.fst h2).symm
                      rw [hxw] at hnd'
                      exact hnd'.1 (List.mem_map.mpr ⟨(w, b₁), hm1', rfl⟩)
                    · exact ihx hnd'.2 w b₁ b₂ hm1' hm2'
            have hbf := huniq α hnd_α p.1 false true (hp2 ▸ hp) hvt
            cases hbf
          · have hnf := hI u hu v hv
            dsimp only [fglssGraph] at hnf
            simp only [huv, ↓reduceIte] at hnf
            have hconf : localAssignsConflict (fglssVertAt M b u).2
                (fglssVertAt M b v).2 = true := by
              dsimp only [localAssignsConflict]
              rw [List.any_eq_true]
              refine ⟨p, hα_eq.symm ▸ hp, List.any_eq_true.mpr ⟨(p.1, true), hvt, ?_⟩⟩
              simp [hp2]
            rw [hconf] at hnf
            simp at hnf
  have hsub : I.image rowOf ⊆ ((List.finRange m).filter (fun i => f2MatVec M a i == b i)).toFinset := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨u, hu, rfl⟩
    exact List.mem_toFinset.mpr (hmem_sat u hu)
  have hcard1 : I.card = (I.image rowOf).card := (Finset.card_image_of_injOn hinj).symm
  have hcard2 := Finset.card_le_card hsub
  have hcard3 : (((List.finRange m).filter (fun i => f2MatVec M a i == b i)).toFinset).card ≤
      satCountF2 M b a := List.toFinset_card_le _
  omega

/-- **FGLSS Vertex-Cover Integral Lower Bound (`fglss_vertexCover_lb`):**
If every Boolean assignment `a : Fin n → Bool` satisfies at most `K` equations of `M x = b`,
then every vertex cover `C` of `fglssGraph M b` has size at least `(fglssVerts M b).length - K`. -/
theorem fglss_vertexCover_lb {m n K : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hmax : ∀ a : Fin n → Bool, satCountF2 M b a ≤ K)
    (C : Finset (Fin (fglssVerts M b).length)) (hC : IsVertexCoverSet (fglssGraph M b) C) :
    (fglssVerts M b).length - K ≤ C.card := by
  have hind : IsIndSet (fglssGraph M b) Cᶜ := (isVertexCoverSet_iff_compl_isIndSet _ C).mp hC
  obtain ⟨a, ha⟩ := fglss_indSet_le_satCount M b Cᶜ hind
  have haK : Cᶜ.card ≤ K := Nat.le_trans ha (hmax a)
  have htot : C.card + Cᶜ.card = (fglssVerts M b).length := by
    rw [Finset.card_compl]
    have hle : C.card ≤ Fintype.card (Fin (fglssVerts M b).length) := Finset.card_le_univ C
    simp only [Fintype.card_fin] at hle ⊢
    omega
  omega

/-- Exact count of `rowSatLocalAssigns M b i`: `2 ^ ((f2RowSupp M i).length - 1)` whenever
`1 ≤ (f2RowSupp M i).length`. -/
theorem rowSatLocalAssigns_length {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (i : Fin m)
    (hne : 1 ≤ (f2RowSupp M i).length) :
    (rowSatLocalAssigns M b i).length = 2 ^ ((f2RowSupp M i).length - 1) := by
  have hgen : ∀ (vs : List (Fin n)) (target : Bool), 1 ≤ vs.length →
      ((allLocalAssigns vs).filter (fun α => localAssignXor α == target)).length =
      2 ^ (vs.length - 1) := by
    intro vs
    induction vs with
    | nil => intro _ h; simp at h
    | cons v rest ih =>
        intro target _
        cases rest with
        | nil =>
            dsimp only [allLocalAssigns, localAssignXor]
            cases target <;> simp [localAssignXor]
        | cons u rest' =>
            have h1 : 1 ≤ (u :: rest').length := by simp
            have hstep : allLocalAssigns (v :: u :: rest') =
                (allLocalAssigns (u :: rest')).map (fun α => (v, false) :: α) ++
                (allLocalAssigns (u :: rest')).map (fun α => (v, true) :: α) := rfl
            rw [hstep, List.filter_append, List.length_append, List.filter_map, List.filter_map,
              List.length_map, List.length_map]
            have hL : ((allLocalAssigns (u :: rest')).filter
                ((fun α => localAssignXor α == target) ∘ (fun α => (v, false) :: α))).length =
                2 ^ ((u :: rest').length - 1) := by
              have heq : ((fun α => localAssignXor α == target) ∘ (fun α => (v, false) :: α)) =
                  (fun α => localAssignXor α == target) := by
                funext α; simp [localAssignXor]
              rw [heq]; exact ih target h1
            have hR : ((allLocalAssigns (u :: rest')).filter
                ((fun α => localAssignXor α == target) ∘ (fun α => (v, true) :: α))).length =
                2 ^ ((u :: rest').length - 1) := by
              have heq : ((fun α => localAssignXor α == target) ∘ (fun α => (v, true) :: α)) =
                  (fun α => localAssignXor α == !target) := by
                funext α
                simp only [Function.comp_apply, localAssignXor, Bool.true_xor]
                cases localAssignXor α <;> cases target <;> rfl
              rw [heq]; exact ih (!target) h1
            rw [hL, hR]
            simp only [List.length_cons]
            have hsub : rest'.length + 1 - 1 = rest'.length := by omega
            have hsub2 : rest'.length + 1 + 1 - 1 = rest'.length + 1 := by omega
            rw [hsub, hsub2, Nat.pow_succ]
            omega
  exact hgen (f2RowSupp M i) (b i) hne

/-- Total vertex count bounds for `fglssVerts M b` when every row has weight in `[1, W]`. -/
theorem fglssVerts_length_bounds {m n W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hge1 : ∀ i : Fin m, 1 ≤ (f2RowSupp M i).length)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W) :
    m ≤ (fglssVerts M b).length ∧ (fglssVerts M b).length ≤ m * 2 ^ (W - 1) := by
  dsimp only [fglssVerts]
  have haux : ∀ xs : List (Fin m),
      xs.length ≤ (xs.flatMap fun i => (rowSatLocalAssigns M b i).map (fun α => (i, α))).length ∧
      (xs.flatMap fun i => (rowSatLocalAssigns M b i).map (fun α => (i, α))).length ≤
        xs.length * 2 ^ (W - 1) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [rowSatLocalAssigns_length M b i (hge1 i)]
        have hlo : 1 ≤ 2 ^ ((f2RowSupp M i).length - 1) := Nat.one_le_pow _ _ (by decide)
        have hhi : 2 ^ ((f2RowSupp M i).length - 1) ≤ 2 ^ (W - 1) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le_sub_right (hleW i) 1)
        have hmul : (rest.length + 1) * 2 ^ (W - 1) =
            rest.length * 2 ^ (W - 1) + 2 ^ (W - 1) := by ring
        omega
  have h := haux (List.finRange m)
  rw [List.length_finRange] at h
  exact h

/-- Exact vertex count `(fglssVerts M b).length = m * 2 ^ (W - 1)` for `W`-uniform systems. -/
theorem fglssVerts_length_uniform {m n W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hW : 1 ≤ W) (hunif : ∀ i : Fin m, (f2RowSupp M i).length = W) :
    (fglssVerts M b).length = m * 2 ^ (W - 1) := by
  dsimp only [fglssVerts]
  have haux : ∀ xs : List (Fin m),
      (xs.flatMap fun i => (rowSatLocalAssigns M b i).map (fun α => (i, α))).length =
      xs.length * 2 ^ (W - 1) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        rw [rowSatLocalAssigns_length M b i (by rw [hunif i]; exact hW), hunif i, ih]
        ring
  rw [haux (List.finRange m), List.length_finRange]

/-! ### Polynomial Pushforward of `SoSPseudoExpectation` Through the FGLSS Reduction -/

/-- Indicator polynomial `∏_{(w, val) ∈ α} QMLPoly.ofLit ⟨w, val⟩` of a local assignment `α`. -/
def localIndPoly {n : Nat} : List (Fin n × Bool) → QMLPoly n
  | [] => QMLPoly.one n
  | (w, val) :: rest => (QMLPoly.ofLit ⟨w, val⟩).mul (localIndPoly rest)

/-- Boolean indicator of a local assignment `α` on `a : Assignment n`. -/
def localIndBool {n : Nat} (α : List (Fin n × Bool)) (a : Assignment n) : Bool :=
  α.all fun p => a p.1 == p.2

/-- Exact Boolean evaluation of `localIndPoly α` on `a : Assignment n`. -/
theorem localIndPoly_evalQ {n : Nat} (α : List (Fin n × Bool)) (a : Assignment n) :
    (localIndPoly α).evalQ a = if localIndBool α a then 1 else 0 := by
  induction α with
  | nil => simp [localIndPoly, localIndBool]
  | cons p rest ih =>
      simp only [localIndPoly, localIndBool, List.all_cons, QMLPoly.evalQ_mul, ih,
        QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      have hl : Lit.eval ⟨p.1, p.2⟩ a = (a p.1 == p.2) := by
        cases h : a p.1 <;> cases p.2 <;> simp [Lit.eval, h]
      rw [hl]
      by_cases h1 : (a p.1 == p.2) = true <;>
        by_cases h2 : rest.all (fun q => a q.1 == q.2) = true <;> simp [h1, h2]

/-- Degree bound `(localIndPoly α).maxDeg ≤ α.length`. -/
theorem localIndPoly_maxDeg_le {n : Nat} (α : List (Fin n × Bool)) :
    (localIndPoly α).maxDeg ≤ α.length := by
  induction α with
  | nil => simp [localIndPoly, QMLPoly.one, QMLPoly.maxDeg, Monomial.one, Monomial.deg]
  | cons p rest ih =>
      simp only [localIndPoly, List.length_cons]
      have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit ⟨p.1, p.2⟩) (localIndPoly rest)
      have h2 := QMLPoly.maxDeg_ofLit_le ⟨p.1, p.2⟩
      omega

/-- Idempotency of `localIndPoly α`. -/
theorem localIndPoly_idem {n : Nat} (α : List (Fin n × Bool)) :
    ((localIndPoly α).mul (localIndPoly α)).Equiv (localIndPoly α) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_mul, localIndPoly_evalQ]
  cases localIndBool α a <;> simp

/-- Indicator polynomial `I_u` of vertex `u` in `fglssGraph M b`. -/
def fglssIndPoly {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (u : Fin (fglssVerts M b).length) : QMLPoly n :=
  localIndPoly (fglssVertAt M b u).2

/-- Vertex-cover variable polynomial `1 - I_u` of vertex `u` in `fglssGraph M b`. -/
def fglssVCVarPoly {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (u : Fin (fglssVerts M b).length) : QMLPoly n :=
  (QMLPoly.one n).sub (fglssIndPoly M b u)

/-- Degree bound `(fglssIndPoly M b u).maxDeg ≤ W` and `(fglssVCVarPoly M b u).maxDeg ≤ W`
whenever every row of `M` has weight `≤ W`. -/
theorem fglssPoly_maxDeg_le {m n W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (u : Fin (fglssVerts M b).length) :
    (fglssIndPoly M b u).maxDeg ≤ W ∧ (fglssVCVarPoly M b u).maxDeg ≤ W := by
  have hget : fglssVertAt M b u ∈ fglssVerts M b := List.get_mem _ _
  dsimp only [fglssVerts] at hget
  rw [List.mem_flatMap] at hget
  obtain ⟨i, _, hi⟩ := hget
  rw [List.mem_map] at hi
  obtain ⟨α, hα, heq⟩ := hi
  dsimp only [rowSatLocalAssigns] at hα
  rw [List.mem_filter] at hα
  have hlen : α.length = (f2RowSupp M i).length := by
    have hd := allLocalAssigns_dom (f2RowSupp M i) α hα.1
    simpa [List.length_map] using congrArg List.length hd
  have hdegI : (fglssIndPoly M b u).maxDeg ≤ W := by
    dsimp only [fglssIndPoly]
    rw [← heq]
    exact Nat.le_trans (localIndPoly_maxDeg_le α) (by rw [hlen]; exact hleW i)
  refine ⟨hdegI, ?_⟩
  dsimp only [fglssVCVarPoly]
  have h1 := qmlPoly_maxDeg_sub_le (QMLPoly.one n) (fglssIndPoly M b u)
  have h0 : (QMLPoly.one n).maxDeg = 0 := by
    simp [QMLPoly.one, QMLPoly.maxDeg, Monomial.one, Monomial.deg]
  omega

/-- Induced Vertex Cover Boolean assignment `a ↦ (u ↦ !localIndBool α_u a)`. -/
def fglssLiftAssign {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool) (a : Assignment n) :
    Assignment (fglssVerts M b).length :=
  fun u => !(localIndBool (fglssVertAt M b u).2 a)

/-- Exact Boolean evaluation of `fglssVCVarPoly M b u`. -/
theorem fglssVCVarPoly_evalQ {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (u : Fin (fglssVerts M b).length) (a : Assignment n) :
    (fglssVCVarPoly M b u).evalQ a = if fglssLiftAssign M b a u then 1 else 0 := by
  dsimp only [fglssVCVarPoly, fglssIndPoly, fglssLiftAssign]
  rw [qmlPoly_evalQ_sub, QMLPoly.evalQ_one, localIndPoly_evalQ]
  by_cases h : localIndBool (fglssVertAt M b u).2 a = true <;> simp [h]

/-- Orthogonality of adjacent FGLSS vertices: if `(fglssGraph M b).adj u v = true`, then
`I_u * I_v ≡ 0` (on every Boolean assignment `a`). -/
theorem fglssIndPoly_mul_adj_zero {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    {u v : Fin (fglssVerts M b).length} (hadj : (fglssGraph M b).adj u v = true) :
    ((fglssIndPoly M b u).mul (fglssIndPoly M b v)).Equiv (QMLPoly.zero n) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero]
  dsimp only [fglssIndPoly]
  rw [localIndPoly_evalQ, localIndPoly_evalQ]
  dsimp only [fglssGraph] at hadj
  by_cases huv : u = v
  · simp only [huv, ↓reduceIte] at hadj; cases hadj
  · simp only [huv, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hadj
    cases h1 : localIndBool (fglssVertAt M b u).2 a with
    | false => simp
    | true =>
        cases h2 : localIndBool (fglssVertAt M b v).2 a with
        | false => simp
        | true =>
            exfalso
            have hag1 : ∀ p ∈ (fglssVertAt M b u).2, a p.1 = p.2 := by
              intro p hp
              exact beq_iff_eq.mp (List.all_eq_true.mp h1 p hp)
            have hag2 : ∀ q ∈ (fglssVertAt M b v).2, a q.1 = q.2 := by
              intro q hq
              exact beq_iff_eq.mp (List.all_eq_true.mp h2 q hq)
            rcases hadj with hsame | hconf
            · -- Same row `i` and both `α_u, α_v` match `a` on `f2RowSupp M i`: hence `α_u = α_v`,
              -- contradicting `u ≠ v` because `fglssVerts M b` is `Nodup`!
              have hnodup_all : ∀ vs : List (Fin n), (allLocalAssigns vs).Nodup := by
                intro vs
                induction vs with
                | nil => simp [allLocalAssigns]
                | cons w rest ih =>
                    simp only [allLocalAssigns, List.nodup_append]
                    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
                      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
                    intro x hx y hy hxy
                    rw [List.mem_map] at hx hy
                    rcases hx with ⟨_, _, rfl⟩
                    rcases hy with ⟨_, _, rfl⟩
                    simp at hxy
              have hnodup_verts : (fglssVerts M b).Nodup := by
                dsimp only [fglssVerts]
                rw [List.nodup_flatMap]
                refine ⟨fun i _ => ?_, ?_⟩
                · exact ((hnodup_all (f2RowSupp M i)).filter _).map
                    (fun _ _ h => (Prod.mk.inj h).2)
                · exact (List.nodup_finRange m).imp (fun {i j} hij => by
                    intro x hx hy
                    rw [List.mem_map] at hx hy
                    rcases hx with ⟨_, _, rfl⟩
                    rcases hy with ⟨_, _, hEq⟩
                    exact hij (Prod.mk.inj hEq).1.symm)
              have huniq_assign : ∀ (vs : List (Fin n)) (α β : List (Fin n × Bool)),
                  α ∈ allLocalAssigns vs → β ∈ allLocalAssigns vs →
                  (∀ p ∈ α, a p.1 = p.2) → (∀ q ∈ β, a q.1 = q.2) → α = β := by
                intro vs
                induction vs with
                | nil =>
                    intro α β hα hβ _ _
                    simp [allLocalAssigns] at hα hβ; rw [hα, hβ]
                | cons w rest ih =>
                    intro α β hα hβ hfa hfb
                    simp only [allLocalAssigns, List.mem_append, List.mem_map] at hα hβ
                    rcases hα with ⟨α', hα', rfl⟩ | ⟨α', hα', rfl⟩ <;>
                    rcases hβ with ⟨β', hβ', rfl⟩ | ⟨β', hβ', rfl⟩
                    · congr 1
                      exact ih α' β' hα' hβ'
                        (fun p hp => hfa p (List.mem_cons_of_mem _ hp))
                        (fun q hq => hfb q (List.mem_cons_of_mem _ hq))
                    · have h1w := hfa (w, false) List.mem_cons_self
                      have h2w := hfb (w, true) List.mem_cons_self
                      rw [h1w] at h2w; cases h2w
                    · have h1w := hfa (w, true) List.mem_cons_self
                      have h2w := hfb (w, false) List.mem_cons_self
                      rw [h1w] at h2w; cases h2w
                    · congr 1
                      exact ih α' β' hα' hβ'
                        (fun p hp => hfa p (List.mem_cons_of_mem _ hp))
                        (fun q hq => hfb q (List.mem_cons_of_mem _ hq))
              have hget_u : fglssVertAt M b u ∈ fglssVerts M b := List.get_mem _ _
              have hget_v : fglssVertAt M b v ∈ fglssVerts M b := List.get_mem _ _
              dsimp only [fglssVerts] at hget_u hget_v
              rw [List.mem_flatMap] at hget_u hget_v
              obtain ⟨iu, _, hiu⟩ := hget_u
              obtain ⟨iv, _, hiv⟩ := hget_v
              rw [List.mem_map] at hiu hiv
              obtain ⟨αu, hαu, hequ⟩ := hiu
              obtain ⟨αv, hαv, heqv⟩ := hiv
              have hiuv : iu = iv := by
                have h1' : (fglssVertAt M b u).1 = iu := by rw [← hequ]
                have h2' : (fglssVertAt M b v).1 = iv := by rw [← heqv]
                omega
              subst hiuv
              dsimp only [rowSatLocalAssigns] at hαu hαv
              rw [List.mem_filter] at hαu hαv
              have hαeq : αu = αv := huniq_assign (f2RowSupp M iu) αu αv hαu.1 hαv.1
                (fun p hp => hag1 p (hequ ▸ hp)) (fun q hq => hag2 q (heqv ▸ hq))
              have hpair_eq : (fglssVerts M b).get u = (fglssVerts M b).get v := by
                change fglssVertAt M b u = fglssVertAt M b v
                rw [← hequ, ← heqv, hαeq]
              have hval_eq := (List.Nodup.get_inj_iff hnodup_verts).mp hpair_eq
              exact huv hval_eq
            · dsimp only [localAssignsConflict] at hconf
              rw [List.any_eq_true] at hconf
              rcases hconf with ⟨p, hp, hq⟩
              rw [List.any_eq_true] at hq
              rcases hq with ⟨q, hqmem, hcond⟩
              simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
              have hpa := hag1 p hp
              have hqa := hag2 q hqmem
              rw [hcond.1] at hpa
              exact hcond.2 (hpa.symm.trans hqa)

/-- Pullback of a monomial `m : Monomial N` along `x_u ↦ fglssVCVarPoly M b u`. -/
def fglssPullbackMono {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (mon : Monomial (fglssVerts M b).length) : QMLPoly n :=
  mon.vars.foldr (fun u acc => (fglssVCVarPoly M b u).mul acc) (QMLPoly.one n)

/-- Pullback of any `p : QMLPoly N` along `x_u ↦ fglssVCVarPoly M b u`. -/
def fglssPullback {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (p : QMLPoly (fglssVerts M b).length) : QMLPoly n :=
  p.terms.foldr (fun mc acc => ((fglssPullbackMono M b mc.1).scale mc.2).add acc) (QMLPoly.zero n)

/-- Exact semantic agreement: `(fglssPullback M b p).evalQ a = p.evalQ (fglssLiftAssign M b a)`. -/
theorem fglssPullback_evalQ {m n : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (p : QMLPoly (fglssVerts M b).length) (a : Assignment n) :
    (fglssPullback M b p).evalQ a = p.evalQ (fglssLiftAssign M b a) := by
  have hmono : ∀ mon : Monomial (fglssVerts M b).length,
      (fglssPullbackMono M b mon).evalQ a = monoEvalQ mon (fglssLiftAssign M b a) := by
    intro mon
    dsimp only [fglssPullbackMono, monoEvalQ, Monomial.eval]
    have hvars : ∀ vs : List (Fin (fglssVerts M b).length),
        (vs.foldr (fun u acc => (fglssVCVarPoly M b u).mul acc) (QMLPoly.one n)).evalQ a =
        if vs.all (fglssLiftAssign M b a) = true then 1 else 0 := by
      intro vs
      induction vs with
      | nil => simp
      | cons u rest ih =>
          simp only [List.foldr_cons, List.all_cons, QMLPoly.evalQ_mul, fglssVCVarPoly_evalQ, ih]
          by_cases h1 : fglssLiftAssign M b a u = true <;>
            by_cases h2 : rest.all (fglssLiftAssign M b a) = true <;> simp [h1, h2]
    exact hvars mon.vars
  have hterms : ∀ ts : List (Monomial (fglssVerts M b).length × ℚ),
      (ts.foldr (fun mc acc => ((fglssPullbackMono M b mc.1).scale mc.2).add acc)
        (QMLPoly.zero n)).evalQ a =
      ratSum ts (fun mc => mc.2 * monoEvalQ mc.1 (fglssLiftAssign M b a)) := by
    intro ts
    induction ts with
    | nil => simp [ratSum]
    | cons mc rest ih =>
        simp only [List.foldr_cons, ratSum_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, hmono, ih]
  exact hterms p.terms

/-- Degree bound `(fglssPullback M b p).maxDeg ≤ W * p.maxDeg` when every row has weight `≤ W`. -/
theorem fglssPullback_maxDeg_le {m n W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (p : QMLPoly (fglssVerts M b).length) :
    (fglssPullback M b p).maxDeg ≤ W * p.maxDeg := by
  have hmono : ∀ mon : Monomial (fglssVerts M b).length,
      (fglssPullbackMono M b mon).maxDeg ≤ W * mon.deg := by
    intro mon
    dsimp only [fglssPullbackMono, Monomial.deg]
    induction mon.vars with
    | nil => simp [QMLPoly.one, QMLPoly.maxDeg, Monomial.one, Monomial.deg]
    | cons u rest ih =>
        simp only [List.foldr_cons, List.length_cons]
        have h1 := QMLPoly.maxDeg_mul_le (fglssVCVarPoly M b u)
          (rest.foldr (fun v acc => (fglssVCVarPoly M b v).mul acc) (QMLPoly.one n))
        have h2 := (fglssPoly_maxDeg_le M b hleW u).2
        have hmul : W * (rest.length + 1) = W + W * rest.length := by ring
        omega
  dsimp only [fglssPullback]
  have haux : ∀ ts : List (Monomial (fglssVerts M b).length × ℚ),
      (∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg ≤ p.maxDeg) →
      (ts.foldr (fun mc acc => ((fglssPullbackMono M b mc.1).scale mc.2).add acc)
        (QMLPoly.zero n)).maxDeg ≤ W * p.maxDeg := by
    intro ts hts
    induction ts with
    | nil => simp [QMLPoly.zero, QMLPoly.maxDeg]
    | cons mc rest ih =>
        simp only [List.foldr_cons]
        have hrest := ih (fun x hx hnz => hts x (List.mem_cons_of_mem _ hx) hnz)
        refine Nat.le_trans (QMLPoly.maxDeg_add_le _ _) (max_le ?_ hrest)
        by_cases h0 : mc.2 = 0
        · rw [h0]
          have hzs : ∀ q : QMLPoly n, (q.scale 0).maxDeg = 0 := fun q => by
            simp [QMLPoly.scale, QMLPoly.maxDeg]
          rw [hzs]; exact Nat.zero_le _
        · have hdeg := hts mc List.mem_cons_self h0
          have hs := QMLPoly.maxDeg_scale_le mc.2 (fglssPullbackMono M b mc.1)
          have hm := hmono mc.1
          have hmul : W * mc.1.deg ≤ W * p.maxDeg := Nat.mul_le_mul_left W hdeg
          omega
  exact haux p.terms (fun mc hm hnz => QMLPoly.deg_le_maxDeg_of_mem hm hnz)

/-- **FGLSS `SoS` Pushforward (`fglss_pushforward_sosPseudo`):**
Given any degree-`D` `SoSPseudoExpectation D (f2LinearSystemCNF M b)` on a matrix `M` with row
weight `≤ W`, pushing forward along `x_u ↦ 1 - I_u` yields a valid
`SoSPseudoExpectation D' (vcEdgeCNF (fglssGraph M b))` whenever `W * (D' + 2) ≤ D`. -/
def fglss_pushforward_sosPseudo {m n D D' W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (E : SoSPseudoExpectation D (f2LinearSystemCNF M b)) (hdeg : W * (D' + 2) ≤ D) :
    SoSPseudoExpectation D' (vcEdgeCNF (fglssGraph M b)) where
  mono mon := E.eval (fglssPullbackMono M b mon)
  norm_one := by
    rw [evalLinearQ_one]
    have h1 : fglssPullbackMono M b (Monomial.one _) = QMLPoly.one n := rfl
    rw [h1]
    exact E.norm_one
  sq_nonneg q hq := by
    have heval : evalLinearQ (fun mon => E.eval (fglssPullbackMono M b mon)) (q.mul q) =
        E.eval (fglssPullback M b (q.mul q)) := by
      dsimp only [evalLinearQ, fglssPullback]
      induction (q.mul q).terms with
      | nil => simp [ratSum, SoSPseudoExpectation.eval, evalLinearQ_zero]
      | cons mc rest ih =>
          simp only [ratSum_cons, List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add,
            evalLinearQ_scale] at ih ⊢
          rw [ih]
    rw [heval]
    have hsq : (fglssPullback M b (q.mul q)).Equiv
        ((fglssPullback M b q).mul (fglssPullback M b q)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      rw [fglssPullback_evalQ, QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, fglssPullback_evalQ]
    rw [E.eval_eq_of_equiv hsq]
    have hdq := fglssPullback_maxDeg_le M b hleW q
    have hd2 : 2 * (fglssPullback M b q).maxDeg ≤ D := by
      calc 2 * (fglssPullback M b q).maxDeg ≤ 2 * (W * q.maxDeg) := Nat.mul_le_mul_left 2 hdq
        _ = W * (2 * q.maxDeg) := by ring
        _ ≤ W * D' := Nat.mul_le_mul_left W hq
        _ ≤ D := by
            have : D' ≤ D' + 2 := by omega
            exact Nat.le_trans (Nat.mul_le_mul_left W this) hdeg
    exact E.sq_nonneg (fglssPullback M b q) hd2
  axiom_nonneg c hc r hr := by
    dsimp only [vcEdgeCNF] at hc
    rw [List.mem_flatMap] at hc
    obtain ⟨u, _, hu⟩ := hc
    rw [List.mem_map] at hu
    obtain ⟨v, hv, rfl⟩ := hu
    rw [List.mem_filter] at hv
    have hadj : (fglssGraph M b).adj u v = true := hv.2
    have heval : evalLinearQ (fun mon => E.eval (fglssPullbackMono M b mon))
        ((r.mul r).mul (QMLPoly.ofClause [⟨u, true⟩, ⟨v, true⟩])) =
        E.eval (fglssPullback M b ((r.mul r).mul (QMLPoly.ofClause [⟨u, true⟩, ⟨v, true⟩]))) := by
      dsimp only [evalLinearQ, fglssPullback]
      induction ((r.mul r).mul (QMLPoly.ofClause [⟨u, true⟩, ⟨v, true⟩])).terms with
      | nil => simp [ratSum, SoSPseudoExpectation.eval, evalLinearQ_zero]
      | cons mc rest ih =>
          simp only [ratSum_cons, List.foldr_cons, SoSPseudoExpectation.eval, evalLinearQ_add,
            evalLinearQ_scale] at ih ⊢
          rw [ih]
    rw [heval]
    let ePoly : QMLPoly n := ((QMLPoly.one n).sub (fglssIndPoly M b u)).sub (fglssIndPoly M b v)
    have hsq : (fglssPullback M b ((r.mul r).mul (QMLPoly.ofClause [⟨u, true⟩, ⟨v, true⟩]))).Equiv
        (((fglssPullback M b r).mul ePoly).mul ((fglssPullback M b r).mul ePoly)) := by
      refine qmlPoly_equiv_of_forall_eval fun a => ?_
      simp only [fglssPullback_evalQ, QMLPoly.evalQ_mul]
      have horth := QMLPoly.evalQ_eq_of_equiv (fglssIndPoly_mul_adj_zero M b hadj) a
      rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero] at horth
      have hidU := QMLPoly.evalQ_eq_of_equiv (localIndPoly_idem (fglssVertAt M b u).2) a
      have hidV := QMLPoly.evalQ_eq_of_equiv (localIndPoly_idem (fglssVertAt M b v).2) a
      rw [QMLPoly.evalQ_mul] at hidU hidV
      have hcl : (QMLPoly.ofClause [⟨u, true⟩, ⟨v, true⟩]).evalQ (fglssLiftAssign M b a) =
          ePoly.evalQ a := by
        dsimp only [QMLPoly.ofClause, ePoly]
        rw [QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq, qmlPoly_evalQ_sub, qmlPoly_evalQ_sub,
          QMLPoly.evalQ_one]
        simp only [intSum_cons, intSum_nil, Int.cast_sub, Int.cast_add, Int.cast_zero, Int.cast_one]
        have hu1 : (Lit.eval ⟨u, true⟩ (fglssLiftAssign M b a)) = fglssLiftAssign M b a u := by
          simp [Lit.eval]
        have hv1 : (Lit.eval ⟨v, true⟩ (fglssLiftAssign M b a)) = fglssLiftAssign M b a v := by
          simp [Lit.eval]
        rw [hu1, hv1]
        dsimp only [fglssIndPoly, fglssLiftAssign]
        rw [localIndPoly_evalQ, localIndPoly_evalQ]
        by_cases h1 : localIndBool (fglssVertAt M b u).2 a = true <;>
        by_cases h2 : localIndBool (fglssVertAt M b v).2 a = true <;> simp [h1, h2]
      rw [hcl]
      have hesq : ePoly.evalQ a * ePoly.evalQ a = ePoly.evalQ a := by
        dsimp only [ePoly, fglssIndPoly] at horth ⊢
        simp only [qmlPoly_evalQ_sub, QMLPoly.evalQ_one]
        nlinarith [horth, hidU, hidV]
      calc r.evalQ (fglssLiftAssign M b a) * r.evalQ (fglssLiftAssign M b a) * ePoly.evalQ a
          = r.evalQ (fglssLiftAssign M b a) * r.evalQ (fglssLiftAssign M b a) *
              (ePoly.evalQ a * ePoly.evalQ a) := by rw [hesq]
        _ = (r.evalQ (fglssLiftAssign M b a) * ePoly.evalQ a) *
              (r.evalQ (fglssLiftAssign M b a) * ePoly.evalQ a) := by ring
    rw [E.eval_eq_of_equiv hsq]
    have he_deg : ePoly.maxDeg ≤ W := by
      dsimp only [ePoly]
      have h1 := qmlPoly_maxDeg_sub_le ((QMLPoly.one n).sub (fglssIndPoly M b u)) (fglssIndPoly M b v)
      have h2 := qmlPoly_maxDeg_sub_le (QMLPoly.one n) (fglssIndPoly M b u)
      have h0 : (QMLPoly.one n).maxDeg = 0 := by
        simp [QMLPoly.one, QMLPoly.maxDeg, Monomial.one, Monomial.deg]
      have huW := (fglssPoly_maxDeg_le M b hleW u).1
      have hvW := (fglssPoly_maxDeg_le M b hleW v).1
      omega
    have hdr := fglssPullback_maxDeg_le M b hleW r
    have hmul_deg := QMLPoly.maxDeg_mul_le (fglssPullback M b r) ePoly
    have hax1 : clauseAxDeg [⟨u, true⟩, ⟨v, true⟩] = 1 := rfl
    rw [hax1] at hr
    have htot : 2 * ((fglssPullback M b r).mul ePoly).maxDeg ≤ D := by
      calc 2 * ((fglssPullback M b r).mul ePoly).maxDeg
          ≤ 2 * (W * r.maxDeg + W) := by omega
        _ = W * (2 * r.maxDeg + 2) := by ring
        _ ≤ W * (D' + 2) := Nat.mul_le_mul_left W (by omega)
        _ ≤ D := hdeg
    exact E.sq_nonneg ((fglssPullback M b r).mul ePoly) htot

/-- Helper: every falsifying local assignment `β` to row `i` of `M x = b` has `E[localIndPoly β] = 0`
whenever `2 * W + 1 ≤ D`. -/
private theorem fglss_falsifying_localInd_zero {m n D W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (E : SoSPseudoExpectation D (f2LinearSystemCNF M b)) (hD : 2 * W + 1 ≤ D)
    (i : Fin m) (β : List (Fin n × Bool)) (hβ : β ∈ allLocalAssigns (f2RowSupp M i))
    (hbad : localAssignXor β ≠ b i) :
    E.eval (localIndPoly β) = 0 := by
  have hlenβ : β.length = (f2RowSupp M i).length := by
    have hd := allLocalAssigns_dom (f2RowSupp M i) β hβ
    simpa [List.length_map] using congrArg List.length hd
  -- Build the specific falsifying clause `c_β` of `parityClausesAux (f2RowSupp M i) (b i)`
  -- that is falsified on every assignment matching `β`.
  let cβ : Clause n := β.map (fun p => ⟨p.1, !p.2⟩)
  have hcβ_mem : cβ ∈ parityClausesAux (f2RowSupp M i) (b i) := by
    have hgen : ∀ (vs : List (Fin n)) (target : Bool) (γ : List (Fin n × Bool)),
        γ ∈ allLocalAssigns vs → localAssignXor γ ≠ target →
        γ.map (fun p => (⟨p.1, !p.2⟩ : Lit n)) ∈ parityClausesAux vs target := by
      intro vs
      induction vs with
      | nil =>
          intro target γ hγ hne
          simp [allLocalAssigns] at hγ; subst hγ
          simp only [localAssignXor] at hne
          have ht : target = true := by cases target <;> simp_all
          subst ht
          simp [parityClausesAux]
      | cons v rest ih =>
          intro target γ hγ hne
          simp only [allLocalAssigns, List.mem_append, List.mem_map] at hγ
          rcases hγ with ⟨γ', hγ', rfl⟩ | ⟨γ', hγ', rfl⟩
          · simp only [List.map_cons, Bool.not_false, parityClausesAux, List.mem_append, List.mem_map]
            right
            refine ⟨γ'.map (fun p => ⟨p.1, !p.2⟩), ih target γ' hγ' ?_, rfl⟩
            simpa [localAssignXor] using hne
          · simp only [List.map_cons, Bool.not_true, parityClausesAux, List.mem_append, List.mem_map]
            left
            refine ⟨γ'.map (fun p => ⟨p.1, !p.2⟩), ih (!target) γ' hγ' ?_, rfl⟩
            simp only [localAssignXor, Bool.true_xor] at hne
            intro heq; apply hne
            rw [heq]; cases target <;> rfl
    exact hgen (f2RowSupp M i) (b i) β hβ hbad
  have hcβ_cnf : cβ ∈ f2LinearSystemCNF M b := by
    dsimp only [f2LinearSystemCNF]
    rw [List.mem_flatMap]
    exact ⟨i, List.mem_finRange i, hcβ_mem⟩
  -- Key polynomial identity: `(localIndPoly β)^2 * (QMLPoly.ofClause cβ) ≡ -(localIndPoly β)`.
  have hident : (((localIndPoly β).mul (localIndPoly β)).mul (QMLPoly.ofClause cβ)).Equiv
      ((localIndPoly β).scale (-1)) := by
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_mul, QMLPoly.evalQ_scale, localIndPoly_evalQ]
    cases hb : localIndBool β a with
    | false => simp
    | true =>
        simp only [↓reduceIte, mul_one, one_mul]
        have hc_eval : (QMLPoly.ofClause cβ).evalQ a = -1 := by
          dsimp only [QMLPoly.ofClause]
          rw [QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq]
          have hz : ∀ xs : List (Fin n × Bool), xs.all (fun p => a p.1 == p.2) = true →
              intSum (xs.map fun p => (⟨p.1, !p.2⟩ : Lit n))
                (fun l => if l.eval a then (1 : Int) else 0) = 0 := by
            intro xs
            induction xs with
            | nil => intro _; exact intSum_nil _
            | cons p rest ih =>
                intro hall
                simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
                simp only [List.map_cons]
                rw [intSum_cons, ih hall.2]
                have hl : (Lit.eval ⟨p.1, !p.2⟩ a) = false := by
                  rw [Lit.eval, hall.1]; cases p.2 <;> rfl
                simp [hl]
          rw [hz β hb]
          norm_num
        rw [hc_eval]
  have hax_nn : 0 ≤ E.eval (((localIndPoly β).mul (localIndPoly β)).mul (QMLPoly.ofClause cβ)) := by
    refine E.axiom_nonneg cβ hcβ_cnf (localIndPoly β) ?_
    have h1 := localIndPoly_maxDeg_le β
    have h2 : clauseAxDeg cβ ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
    have h3 := hleW i
    omega
  rw [E.eval_eq_of_equiv hident] at hax_nn
  dsimp only [SoSPseudoExpectation.eval] at hax_nn
  rw [evalLinearQ_scale] at hax_nn
  have hsq_nn : 0 ≤ E.eval (localIndPoly β) := by
    rw [← E.eval_eq_of_equiv (localIndPoly_idem β)]
    refine E.sq_nonneg (localIndPoly β) ?_
    have h1 := localIndPoly_maxDeg_le β
    have h3 := hleW i
    omega
  dsimp only [SoSPseudoExpectation.eval] at hsq_nn ⊢
  linarith

/-- Exact row partition of unity: for every row `i : Fin m`, the sum of `E[localIndPoly α]`
over `α ∈ rowSatLocalAssigns M b i` equals `1` whenever `2 * W + 1 ≤ D`. -/
theorem fglss_row_ind_sum_eq_one {m n D W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (E : SoSPseudoExpectation D (f2LinearSystemCNF M b)) (hD : 2 * W + 1 ≤ D)
    (i : Fin m) :
    ratSum (rowSatLocalAssigns M b i) (fun α => E.eval (localIndPoly α)) = 1 := by
  -- First, sum over ALL `α ∈ allLocalAssigns vs` equals `1`.
  have hall_one : ∀ vs : List (Fin n),
      ((allLocalAssigns vs).foldr (fun α acc => (localIndPoly α).add acc)
        (QMLPoly.zero n)).Equiv (QMLPoly.one n) := by
    intro vs
    refine qmlPoly_equiv_of_forall_eval fun a => ?_
    rw [QMLPoly.evalQ_one]
    induction vs with
    | nil => simp [allLocalAssigns, localIndPoly]
    | cons v rest ih =>
        have hfold_app : ∀ xs ys : List (List (Fin n × Bool)),
            ((xs ++ ys).foldr (fun α acc => (localIndPoly α).add acc) (QMLPoly.zero n)).evalQ a =
            (xs.foldr (fun α acc => (localIndPoly α).add acc) (QMLPoly.zero n)).evalQ a +
            (ys.foldr (fun α acc => (localIndPoly α).add acc) (QMLPoly.zero n)).evalQ a := by
          intro xs ys
          induction xs with
          | nil => simp
          | cons _ _ ihx =>
              simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ihx]
              ring
        have hfold_map : ∀ (bv : Bool) (xs : List (List (Fin n × Bool))),
            ((xs.map fun α => (v, bv) :: α).foldr (fun α acc => (localIndPoly α).add acc)
              (QMLPoly.zero n)).evalQ a =
            (QMLPoly.ofLit ⟨v, bv⟩).evalQ a *
              (xs.foldr (fun α acc => (localIndPoly α).add acc) (QMLPoly.zero n)).evalQ a := by
          intro bv xs
          induction xs with
          | nil => simp
          | cons α' rest' ihx =>
              simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, localIndPoly,
                QMLPoly.evalQ_mul, ihx]
              ring
        simp only [allLocalAssigns]
        rw [hfold_app, hfold_map false, hfold_map true, ih]
        simp only [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
        cases h : a v <;> simp [Lit.eval, h]
  have hsum_all : ratSum (allLocalAssigns (f2RowSupp M i)) (fun α => E.eval (localIndPoly α)) = 1 := by
    have hfold_eval : ∀ xs : List (List (Fin n × Bool)),
        E.eval (xs.foldr (fun α acc => (localIndPoly α).add acc) (QMLPoly.zero n)) =
        ratSum xs (fun α => E.eval (localIndPoly α)) := by
      intro xs
      induction xs with
      | nil => simp [ratSum, SoSPseudoExpectation.eval, evalLinearQ_zero]
      | cons α rest ih =>
          simp only [List.foldr_cons, ratSum_cons, SoSPseudoExpectation.eval, evalLinearQ_add] at ih ⊢
          rw [ih]
    rw [← hfold_eval, E.eval_eq_of_equiv (hall_one (f2RowSupp M i))]
    exact E.norm_one
  -- Split `allLocalAssigns` into satisfying (`rowSatLocalAssigns`) and falsifying (`E = 0`).
  have hsplit : ∀ xs : List (List (Fin n × Bool)),
      (∀ β ∈ xs, localAssignXor β ≠ b i → E.eval (localIndPoly β) = 0) →
      ratSum (xs.filter (fun α => localAssignXor α == b i)) (fun α => E.eval (localIndPoly α)) =
      ratSum xs (fun α => E.eval (localIndPoly α)) := by
    intro xs hzero
    induction xs with
    | nil => rfl
    | cons α rest ih =>
        simp only [List.filter_cons]
        have hrest := ih (fun β hβ => hzero β (List.mem_cons_of_mem _ hβ))
        by_cases hgood : localAssignXor α = b i
        · simp only [beq_iff_eq.mpr hgood, ↓reduceIte, ratSum_cons, hrest]
        · have hbf : (localAssignXor α == b i) = false := beq_false_of_ne hgood
          rw [hbf]
          simp only [Bool.false_eq_true, ↓reduceIte, ratSum_cons]
          rw [hzero α List.mem_cons_self hgood, zero_add, hrest]
  rw [rowSatLocalAssigns, hsplit (allLocalAssigns (f2RowSupp M i))
    (fun β hβ hbad => fglss_falsifying_localInd_zero M b hleW E hD i β hβ hbad), hsum_all]

/-- **Exact Fractional Vertex Cover Objective Value (`fglss_pushforward_vc_objective`):**
For ANY degree-`D` `SoSPseudoExpectation D (f2LinearSystemCNF M b)` with `2 * W + 1 ≤ D`,
the sum of pushed-forward Vertex Cover variables `∑_u E[1 - I_u]` equals EXACTLY
`(fglssVerts M b).length - m`. -/
theorem fglss_pushforward_vc_objective {m n D W : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (E : SoSPseudoExpectation D (f2LinearSystemCNF M b)) (hD : 2 * W + 1 ≤ D) :
    qSum (List.finRange (fglssVerts M b).length)
      (fun u => (1 : ℚ) * E.eval (fglssVCVarPoly M b u)) =
    ((fglssVerts M b).length : ℚ) - (m : ℚ) := by
  have hsum_ind : qSum (List.finRange (fglssVerts M b).length)
      (fun u => E.eval (fglssIndPoly M b u)) = (m : ℚ) := by
    have hidx : ∀ (xs : List (Fin m × List (Fin n × Bool))) (f : (Fin m × List (Fin n × Bool)) → ℚ),
        qSum (List.finRange xs.length) (fun u => f (xs.get u)) = ratSum xs f := by
      intro xs f
      induction xs with
      | nil => simp [qSum, ratSum]
      | cons x rest ih =>
          change qSum (List.finRange (rest.length + 1)) (fun u => f ((x :: rest).get u)) =
            ratSum (x :: rest) f
          rw [List.finRange_succ]
          simp only [qSum, List.foldr_cons, ratSum_cons]
          congr 1
          have hmap : ∀ (us : List (Fin rest.length)),
              (us.map Fin.succ).foldr (fun u acc => f ((x :: rest).get u) + acc) 0 =
              us.foldr (fun u acc => f (rest.get u) + acc) 0 := by
            intro us
            induction us with
            | nil => rfl
            | cons u us' ihu =>
                simp only [List.map_cons, List.foldr_cons, ihu]
                rfl
          have hstep := hmap (List.finRange rest.length)
          change ((List.finRange rest.length).map Fin.succ).foldr
            (fun u acc => f ((x :: rest).get u) + acc) 0 = ratSum rest f
          rw [hstep]
          exact ih
    have h1 := hidx (fglssVerts M b) (fun p => E.eval (localIndPoly p.2))
    change qSum (List.finRange (fglssVerts M b).length)
      (fun u => E.eval (localIndPoly ((fglssVerts M b).get u).2)) = (m : ℚ)
    rw [h1]
    dsimp only [fglssVerts]
    rw [ratSum_flatMap]
    have hrows : ∀ xs : List (Fin m),
        ratSum xs (fun i => ratSum ((rowSatLocalAssigns M b i).map (fun α => (i, α)))
          (fun p => E.eval (localIndPoly p.2))) = (xs.length : ℚ) := by
      intro xs
      induction xs with
      | nil => simp [ratSum]
      | cons i rest ih =>
          simp only [ratSum_cons, ratSum_map, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
          rw [fglss_row_ind_sum_eq_one M b hleW E hD i, ih]
          ring
    rw [hrows (List.finRange m), List.length_finRange]
  have hvc_eq : ∀ u : Fin (fglssVerts M b).length,
      (1 : ℚ) * E.eval (fglssVCVarPoly M b u) = 1 - E.eval (fglssIndPoly M b u) := by
    intro u
    rw [one_mul]
    dsimp only [fglssVCVarPoly, SoSPseudoExpectation.eval]
    rw [evalLinearQ_sub, E.norm_one]
  have hq : ∀ xs : List (Fin (fglssVerts M b).length),
      qSum xs (fun u => (1 : ℚ) * E.eval (fglssVCVarPoly M b u)) =
      (xs.length : ℚ) - qSum xs (fun u => E.eval (fglssIndPoly M b u)) := by
    intro xs
    induction xs with
    | nil => simp [qSum]
    | cons u rest ih =>
        simp only [qSum, List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
        rw [hvc_eq u, ih]
        ring
  rw [hq (List.finRange _), List.length_finRange, hsum_ind]

/-- **Main FGLSS Tree-Like `LS₊` Vertex Cover Integrality-Gap Lower Bound
(`fglss_treeLSPlusBranch_vc_gap_lb`):**
Given any degree-`D` `SoSPseudoExpectation D (f2LinearSystemCNF M b)` on a matrix `M` with row
weight `≤ W` (`1 ≤ W`), any `LS₊` leaf round budget `r`, and ANY claimed Vertex Cover lower
bound `B > (fglssVerts M b).length - m`, EVERY `LSBranchOptProof r false (vcEdgeCNF (fglssGraph M b)) (fun _ => 1) B`
requires at least `2 ^ ((D - W * (2 * r + 4)) / (2 * W))` leaves (and nodes). -/
theorem fglss_treeLSPlusBranch_vc_gap_lb {m n D W r : Nat} (M : F2Matrix m n) (b : Fin m → Bool)
    (hW1 : 1 ≤ W) (hleW : ∀ i : Fin m, (f2RowSupp M i).length ≤ W)
    (E : SoSPseudoExpectation D (f2LinearSystemCNF M b))
    (B : ℚ) (hB : ((fglssVerts M b).length : ℚ) - (m : ℚ) < B)
    (π : LSBranchOptProof r false (vcEdgeCNF (fglssGraph M b)) (fun _ => 1) B) :
    2 ^ ((D - W * (2 * r + 4)) / (2 * W)) ≤ π.tree.leaves ∧
    2 ^ ((D - W * (2 * r + 4)) / (2 * W)) ≤ π.tree.size := by
  by_cases hD : W * (2 * r + 4) ≤ D
  · let D_adv : OptProtectionDelayer r false (vcEdgeCNF (fglssGraph M b)) (fun _ => 1) B :=
    { State := Σ d : Nat, SoSPseudoExpectation d (f2LinearSystemCNF M b)
      init := ⟨D, E⟩
      inv := fun ⟨d, E'⟩ ρ =>
        W * (2 * r + 4) ≤ d ∧
        ∀ u bv, ρ u = some bv →
          E'.eval (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u) = 0
      pot := fun ⟨d, _⟩ => (d - W * (2 * r + 4)) / (2 * W)
      init_inv := ⟨hD, fun _ _ h => by simp [emptyAssign] at h⟩
      protect := fun ⟨d, E'⟩ ρ ⟨hd, hρ⟩ => by
        let Epush := fglss_pushforward_sosPseudo (D' := 2 * r + 2) M b hleW E' (by omega)
        refine ⟨fun u => Epush.eval (QMLPoly.var u), ?_, ?_, ?_⟩
        · intro u bv hub
          have hz := hρ u bv hub
          have hvar_eq : Epush.eval (QMLPoly.var u) = E'.eval (fglssVCVarPoly M b u) := by
            dsimp only [Epush, fglss_pushforward_sosPseudo, SoSPseudoExpectation.eval,
              evalLinearQ, QMLPoly.var, QMLPoly.ofMono, fglssPullbackMono, Monomial.var]
            simp only [ratSum_cons, ratSum_nil, one_mul, add_zero, List.foldr_cons, List.foldr_nil]
            exact evalLinearQ_eq_of_equiv E'.mono (QMLPoly.mul_one_equiv _)
          dsimp only
          rw [hvar_eq]
          cases bv with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hz ⊢
              exact hz
          | true =>
              simp only [↓reduceIte] at hz ⊢
              dsimp only [fglssVCVarPoly, SoSPseudoExpectation.eval]
              rw [evalLinearQ_sub, E'.norm_one]
              dsimp only [SoSPseudoExpectation.eval] at hz
              linarith
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact sosPseudo_to_lsPlusMatPolytope Epush (le_refl _)
        · have hfun : ∀ u, Epush.eval (QMLPoly.var u) = E'.eval (fglssVCVarPoly M b u) := by
            intro u
            dsimp only [Epush, fglss_pushforward_sosPseudo, SoSPseudoExpectation.eval,
              evalLinearQ, QMLPoly.var, QMLPoly.ofMono, fglssPullbackMono, Monomial.var]
            simp only [ratSum_cons, ratSum_nil, one_mul, add_zero, List.foldr_cons, List.foldr_nil]
            exact evalLinearQ_eq_of_equiv E'.mono (QMLPoly.mul_one_equiv _)
          have hsum_eq : qSum (List.finRange (fglssVerts M b).length)
              (fun u => (1 : ℚ) * Epush.eval (QMLPoly.var u)) =
              qSum (List.finRange (fglssVerts M b).length)
              (fun u => (1 : ℚ) * E'.eval (fglssVCVarPoly M b u)) := by
            have hcongr : ∀ us : List (Fin (fglssVerts M b).length),
                qSum us (fun u => (1 : ℚ) * Epush.eval (QMLPoly.var u)) =
                qSum us (fun u => (1 : ℚ) * E'.eval (fglssVCVarPoly M b u)) := by
              intro us
              induction us with
              | nil => rfl
              | cons u rest ih =>
                  change (1 : ℚ) * Epush.eval (QMLPoly.var u) + qSum rest _ =
                    (1 : ℚ) * E'.eval (fglssVCVarPoly M b u) + qSum rest _
                  rw [hfun u, ih]
            exact hcongr (List.finRange _)
          rw [hsum_eq, fglss_pushforward_vc_objective M b hleW E' (by
            have : 4 * W ≤ W * (2 * r + 4) := by nlinarith
            omega)]
          exact hB
      step := fun ⟨d, E'⟩ ρ ⟨hd, hρ⟩ hpot v _ => by
        dsimp only at hpot
        have hW2 : 2 * W ≤ d := by
          have : 2 * W ≤ W * (2 * r + 4) := by nlinarith
          omega
        have hIdeg : (fglssIndPoly M b v).maxDeg ≤ W := (fglssPoly_maxDeg_le M b hleW v).1
        have hVdeg : (fglssVCVarPoly M b v).maxDeg ≤ W := (fglssPoly_maxDeg_le M b hleW v).2
        have hIidem : ((fglssIndPoly M b v).mul (fglssIndPoly M b v)).Equiv (fglssIndPoly M b v) :=
          localIndPoly_idem _
        have hVidem : ((fglssVCVarPoly M b v).mul (fglssVCVarPoly M b v)).Equiv
            (fglssVCVarPoly M b v) := by
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          rw [QMLPoly.evalQ_mul, fglssVCVarPoly_evalQ]
          cases fglssLiftAssign M b a v <;> simp
        have hnnI : 0 ≤ E'.eval (fglssIndPoly M b v) := by
          rw [← E'.eval_eq_of_equiv hIidem]
          exact E'.sq_nonneg _ (by omega)
        have hnnV : 0 ≤ E'.eval (fglssVCVarPoly M b v) := by
          rw [← E'.eval_eq_of_equiv hVidem]
          exact E'.sq_nonneg _ (by omega)
        by_cases hV0 : E'.eval (fglssVCVarPoly M b v) = 0
        · -- `x_v = 0` already holds (`fglssVCVarPoly = 0`), go left with zero degree loss.
          left
          refine ⟨⟨d, E'⟩, ⟨hd, fun u bv hub => ?_⟩, le_refl _⟩
          by_cases huv : u = v
          · subst huv
            simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
            subst hub; exact hV0
          · simp only [assignSet, huv, ↓reduceIte] at hub; exact hρ u bv hub
        · by_cases hI0 : E'.eval (fglssIndPoly M b v) = 0
          · -- `x_v = 1` already holds (`fglssIndPoly = 0`), go right with zero degree loss.
            right; left
            refine ⟨⟨d, E'⟩, ⟨hd, fun u bv hub => ?_⟩, le_refl _⟩
            by_cases huv : u = v
            · subst huv
              simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
              subst hub; exact hI0
            · simp only [assignSet, huv, ↓reduceIte] at hub; exact hρ u bv hub
          · -- Both `0 < E'[I_v]` and `0 < E'[1 - I_v]`: condition on both branches (`-2 * W` deg).
            right; right
            have hposI : 0 < E'.eval (fglssIndPoly M b v) := lt_of_le_of_ne hnnI (Ne.symm hI0)
            have hposV : 0 < E'.eval (fglssVCVarPoly M b v) := lt_of_le_of_ne hnnV (Ne.symm hV0)
            have hstep_d : W * (2 * r + 4) + 2 * W ≤ d := by
              have h1 : 1 ≤ (d - W * (2 * r + 4)) / (2 * W) := hpot
              have h2 := Nat.mul_le_mul_left (2 * W) h1
              have h3 := Nat.mul_div_le (d - W * (2 * r + 4)) (2 * W)
              omega
            have hpot_drop : (d - W * (2 * r + 4)) / (2 * W) ≤
                (d - 2 * W - W * (2 * r + 4)) / (2 * W) + 1 := by
              have hsub : d - W * (2 * r + 4) = (d - 2 * W - W * (2 * r + 4)) + 2 * W := by omega
              rw [hsub, Nat.add_div_right _ (by omega)]
            have hIV0 : ((fglssIndPoly M b v).mul (fglssVCVarPoly M b v)).Equiv (QMLPoly.zero n) := by
              refine qmlPoly_equiv_of_forall_eval fun a => ?_
              rw [QMLPoly.evalQ_mul, QMLPoly.evalQ_zero, fglssVCVarPoly_evalQ]
              dsimp only [fglssIndPoly, fglssLiftAssign]
              rw [localIndPoly_evalQ]
              by_cases h : localIndBool (fglssVertAt M b v).2 a = true <;> simp [h]
            refine ⟨⟨d - 2 * W, conditionIdem E' hW2 (fglssIndPoly M b v) hIdeg hIidem hposI⟩,
              ⟨d - 2 * W, conditionIdem E' hW2 (fglssVCVarPoly M b v) hVdeg hVidem hposV⟩,
              ⟨by omega, fun u bv hub => ?_⟩,
              ⟨by omega, fun u bv hub => ?_⟩,
              by dsimp only; exact hpot_drop, by dsimp only; exact hpot_drop⟩
            · rw [conditionIdem_eval]
              by_cases huv : u = v
              · subst huv
                simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
                subst hub
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [E'.eval_eq_of_equiv hIV0]
                simp [SoSPseudoExpectation.eval, evalLinearQ_zero]
              · simp only [assignSet, huv, ↓reduceIte] at hub
                have hz := hρ u bv hub
                have hz_deg : (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u).maxDeg ≤ W := by
                  cases bv <;> [exact (fglssPoly_maxDeg_le M b hleW u).2;
                    exact (fglssPoly_maxDeg_le M b hleW u).1]
                have hz_idem : ((if bv then fglssIndPoly M b u else fglssVCVarPoly M b u).mul
                    (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u)).Equiv
                    (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u) := by
                  cases bv with
                  | true => exact localIndPoly_idem _
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine qmlPoly_equiv_of_forall_eval fun a => ?_
                      rw [QMLPoly.evalQ_mul, fglssVCVarPoly_evalQ]
                      cases fglssLiftAssign M b a u <;> simp
                rw [sosPseudo_zero_idem_mul_zero E' hW2 _ _ hz_deg hIdeg hz_idem hz, zero_div]
            · rw [conditionIdem_eval]
              by_cases huv : u = v
              · subst huv
                simp only [assignSet, ↓reduceIte, Option.some.injEq] at hub
                subst hub
                simp only [↓reduceIte]
                rw [E'.eval_eq_of_equiv (QMLPoly.mul_comm_equiv _ _), E'.eval_eq_of_equiv hIV0]
                simp [SoSPseudoExpectation.eval, evalLinearQ_zero]
              · simp only [assignSet, huv, ↓reduceIte] at hub
                have hz := hρ u bv hub
                have hz_deg : (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u).maxDeg ≤ W := by
                  cases bv <;> [exact (fglssPoly_maxDeg_le M b hleW u).2;
                    exact (fglssPoly_maxDeg_le M b hleW u).1]
                have hz_idem : ((if bv then fglssIndPoly M b u else fglssVCVarPoly M b u).mul
                    (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u)).Equiv
                    (if bv then fglssIndPoly M b u else fglssVCVarPoly M b u) := by
                  cases bv with
                  | true => exact localIndPoly_idem _
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine qmlPoly_equiv_of_forall_eval fun a => ?_
                      rw [QMLPoly.evalQ_mul, fglssVCVarPoly_evalQ]
                      cases fglssLiftAssign M b a u <;> simp
                rw [sosPseudo_zero_idem_mul_zero E' hW2 _ _ hz_deg hVdeg hz_idem hz, zero_div] }
    exact optProtectionDelayer_exp_lb D_adv π
  · have hz : (D - W * (2 * r + 4)) / (2 * W) = 0 := by
      have : D - W * (2 * r + 4) = 0 := by omega
      rw [this]; exact Nat.zero_div _
    rw [hz, Nat.pow_zero]
    exact ⟨lsBranchTree_leaves_pos π.tree,
      Nat.le_trans (lsBranchTree_leaves_pos π.tree) (lsBranchTree_leaves_le_size π.tree)⟩

end PNP.PitassiSegerlindDecisionTreeToLSLift

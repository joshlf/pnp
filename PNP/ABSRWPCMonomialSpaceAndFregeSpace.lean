/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ABSRWUnifiedProofSpaceCore
import PNP.ABSRWResolutionClauseSpaceLowerBounds
import PNP.PCRShadowLocalityAndMatching
import PNP.BonacinaGalesiPHPAndGraphSpaceLB
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
import PNP.TotalSymbolSpaceLowerBoundsAndAtlas
import PNP.FregeTreeAndDepthCore
import PNP.FregeTreeAndLogDepthEquiv
import PNP.BlackboardFregeSpaceCore
import PNP.EstebanToranStrahlerTreeSpace
import PNP.ConstantFormulaSpaceFregeAndAC0

/-!
# Polynomial Calculus (`PC_F` / `PCR_F`) Monomial-Space Lower Bounds & Frege Space Upper Bounds

This module completes the algebraic and Frege pillars of Alekhnovich, Ben-Sasson, Razborov, and
Wigderson (2002), *Space Complexity in Propositional Calculus* (*SIAM J. Comput.* **31**(4):
1184–1211, `doi:10.1137/S0097539700366735`):

## Main Results

1. **Standard `PC_F` (No Twin Variables) vs. `PCR_F` (Twin Variables) Monomial Space (`Section 1`):**
   - `pc_essential_clause_downloaded` & `pc_minUnsat_clause_monomial_space_lb`: if a clean clause
     `c ∈ cnf` is essential (deleting `c` leaves a satisfying assignment), every `PCSpaceProof F cnf`
     over any field `[Field F]` must download `c`, forcing `2 ^ clausePosCount c ≤ pcMonomialSpace π`.
   - `pc_vs_pcr_ctCNF_exp_separation`: on `CT_n = ctCNF n`, every `PC_F` refutation requires
     `2 ^ n ≤ pcMonomialSpace π`, whereas `PCR_F` refutes `CT_n` in `pcrMonomialSpace ≤ n + 8`
     (exponential `PC_F` vs. `PCR_F` monomial-space separation over every field `F`).
   - `pc_vs_pcr_phpCNF_separation`: on `phpCNF n`, `PC_F` requires `2 ^ n ≤ pcMonomialSpace π`,
     whereas `PCR_F` has tight `Θ(n)` monomial space: `(n + 2) / 4 < pcrMonomialSpace π` and
     `∃ π, pcrMonomialSpace π ≤ n + 9`.
   - `PCPolySpaceProof` & `pc_poly_php_monomial_space_lb`: direct blackboard `PC_F` model for
     general polynomial axiom systems (`phpPolySystem F n`: totality `1 - ∑_j x_{i, j}`,
     injectivity `x_{i₁, j} x_{i₂, j}`, functionality `x_{i, j₁} x_{i, j₂}`), proving
     `n + 1 ≤ pcPolyMonomialSpace π` over every field `[Field F]`.
   - Constant-width expander `PC_F` & `PCR_F` lower bounds over every field `[Field F]`:
     - `absrw_bipartite_expander_pc_pcr_monomial_space_lb` on `(2 * s, 2 + δ)`-expanders;
     - `absrw_explicit_expander_graphPHP_pc_pcr_lb` (`Ω(n)` in both `PCR_F` and `PC_F` on explicit
       `10`-CNF expander `graphPHPCNF` where every `PC_F` axiom has `O(1)` monomials);
     - `absrw_explicit_expander_tseitin_pc_pcr_lb` (`Ω(√m)` in both `PCR_F` and `PC_F` on explicit
       `3`-CNF expander `expanderTseitin3CNF`, contrasting with degree `≤ 3` and linear size over
       `ZMod 2`);
     - `absrw_explicit_expander_graphBijectivePHP_pc_pcr_lb` (`Ω(√n)` in both `PCR_F` and `PC_F`).
2. **Frege & `AC⁰`-Frege Space Upper Bounds & Cross-System Separations (`Section 2`):**
   - Choice-free Hilbert Frege balanced-disjunction combinators (`tfBalOrMem`, `tfBalOrElim`,
     `tfClauseWeaken`, `tfClauseResolve`) and `DAGFregeDeriv` compilers `dagRes_to_dagFregeDeriv`
     and `absrwRes_to_dagFregeDeriv`.
   - `dagRes_to_const_space_frege`, `absrwRes_to_const_space_frege`, and
     `every_unsat_cnf_const_space_frege`: every unsatisfiable `cnf : CNF n` admits a
     `FregeCNFRefutation cnf` with `fregeLineSpace b ≤ 5` (`O(1)` line space!), alongside
     `treeFrege_log_space_ub` (`O(log S)` tree-like Frege space) and
     `ac0Frege_depth_bump_const_space_ub` (`≤ 5` in `AC⁰_{d+1}`-Frege).
   - Master cross-system space separations (`frege_vs_res_and_pc_pcr_php_separation`,
     `frege_vs_res_and_pc_pcr_expander_graphPHP_separation`,
     `frege_vs_res_and_pc_pcr_expander_tseitin_separation`) contrasting `O(1)` (`≤ 5`) Frege line
     space against `Ω(n)` Resolution clause space and `Ω(n)` / `Ω(√m)` / `2 ^ n` `PCR_F` and `PC_F`
     monomial space over every field `F`.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2002),
  *Space complexity in propositional calculus*, SIAM J. Comput. 31(4), 1184–1211.
- Ilario Bonacina and Nicola Galesi (2015), *A framework for space complexity in algebraic proof
  systems*, J. ACM 62(3), Art. 23.
- Yuval Filmus, Massimo Lauria, Jakob Nordström, Noga Ron-Zewi, and Neil Thapen (2015),
  *Space complexity in polynomial calculus*, SIAM J. Comput. 44(4), 1119–1153.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

namespace PNP.ABSRWPCMonomialSpaceAndFregeSpace

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.ABSRWResolutionClauseSpaceLowerBounds
open PNP.PCRShadowLocalityAndMatching
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BonacinaGalesiPHPAndGraphSpaceLB
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.TotalSymbolSpaceLowerBoundsAndAtlas
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BlackboardFregeSpaceCore
open PNP.EstebanToranStrahlerTreeSpace
open PNP.ConstantFormulaSpaceFregeAndAC0

/-! ## Section 1: Standard `PC_F` & `PCR_F` Monomial-Space Lower Bounds -/

private theorem mem_pcSpaceTrace_step {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) (ss : List (PCSpaceStep F n)) :
    ∀ s ∈ ss, ∃ pre : List (MvPolynomial (Fin n) F),
      s.next pre ∈ pcSpaceTrace cfg ss := by
  induction ss generalizing cfg with
  | nil => intro _ h; exact absurd h List.not_mem_nil
  | cons s₀ ss ih =>
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hmem
      · refine ⟨cfg, List.mem_cons_of_mem _ ?_⟩
        cases ss <;> exact List.mem_cons_self
      · obtain ⟨pre, hpre⟩ := ih (s₀.next cfg) s hmem
        exact ⟨pre, List.mem_cons_of_mem _ hpre⟩

/-- If `a : Assignment n` satisfies every clause `c' ∈ cnf` other than `c`, then every
`PCSpaceProof F cnf` must execute `.axiomClause c` at least once. -/
theorem pc_essential_clause_downloaded {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (c : Clause n) (a : Assignment n)
    (hsat : ∀ c' ∈ cnf, c' ≠ c → Clause.eval c' a = true)
    (π : PCSpaceProof F cnf) :
    PCSpaceStep.axiomClause c ∈ π.steps := by
  by_contra hnot
  have hrun : ∀ (cfg : List (MvPolynomial (Fin n) F)) (ss : List (PCSpaceStep F n)),
      pcSpaceValid cnf cfg ss →
      (PCSpaceStep.axiomClause c ∉ ss) →
      (∀ p ∈ cfg, MvPolynomial.eval (pcBoolAssign F a) p = 0) →
      ∀ p ∈ pcSpaceRun cfg ss, MvPolynomial.eval (pcBoolAssign F a) p = 0 := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _ _ h0 p hp; exact h0 p hp
    | cons s ss ih =>
        intro ⟨hs, hss⟩ hnot' h0
        have hns : s ≠ PCSpaceStep.axiomClause c :=
          fun heq => hnot' (heq ▸ List.mem_cons_self)
        have hnss : PCSpaceStep.axiomClause c ∉ ss :=
          fun hmem => hnot' (List.mem_cons_of_mem _ hmem)
        apply ih (s.next cfg) hss hnss
        intro p hp
        cases s with
        | axiomClause c' =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              have hne : c' ≠ c := fun heq => hns (congrArg PCSpaceStep.axiomClause heq)
              rw [eval_pcClausePoly, hsat c' hs hne]; rfl
        | boolAxiom v =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              simp only [map_sub, map_pow, MvPolynomial.eval_X, pcBoolAssign]
              cases a v <;> simp
        | linComb α β i j =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              have hi := h0 (cfg.getD i 0) (by
                rw [bbGetD_eq_getElem cfg hs.1 0]; exact List.getElem_mem hs.1)
              have hj := h0 (cfg.getD j 0) (by
                rw [bbGetD_eq_getElem cfg hs.2 0]; exact List.getElem_mem hs.2)
              simp only [map_add, map_mul, MvPolynomial.eval_C, hi, hj, mul_zero, add_zero]
        | mulVar v i =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              have hi := h0 (cfg.getD i 0) (by
                rw [bbGetD_eq_getElem cfg hs 0]; exact List.getElem_mem hs)
              simp only [map_mul, hi, mul_zero]
        | erase keep =>
            obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hp
            rw [bbGetD_eq_getElem cfg (hs.2 k hkm) 0]
            exact h0 _ (List.getElem_mem _)
  have h1 := hrun [] π.steps π.valid hnot (fun _ h => absurd h List.not_mem_nil) 1 π.derives_one
  rw [map_one] at h1
  exact one_ne_zero h1

/-- **Essential Clean Clause Monomial-Space Lower Bound for `PC_F`
(`pc_minUnsat_clause_monomial_space_lb`):**
if `c ∈ cnf` is clean (`clauseIsClean c`) and deleting `c` leaves a satisfying assignment `a`,
then every `PCSpaceProof F cnf` requires **`2 ^ clausePosCount c ≤ pcMonomialSpace π`**. -/
theorem pc_minUnsat_clause_monomial_space_lb {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (c : Clause n) (hclean : clauseIsClean c) (a : Assignment n)
    (hsat : ∀ c' ∈ cnf, c' ≠ c → Clause.eval c' a = true)
    (π : PCSpaceProof F cnf) :
    2 ^ clausePosCount c ≤ pcMonomialSpace π := by
  have hdl := pc_essential_clause_downloaded c a hsat π
  obtain ⟨pre, htr⟩ := mem_pcSpaceTrace_step [] π.steps (.axiomClause c) hdl
  have hmem : pcClausePoly F c ∈ (PCSpaceStep.axiomClause c).next pre := by
    dsimp only [PCSpaceStep.next]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  calc 2 ^ clausePosCount c = (pcClausePoly F c).support.card :=
        (card_support_pcClausePoly_of_clean (F := F) hclean).symm
    _ ≤ cfgPCMonomialSpace ((PCSpaceStep.axiomClause c).next pre) :=
        nat_le_sum_of_mem (List.mem_map.mpr ⟨pcClausePoly F c, hmem, rfl⟩)
    _ ≤ pcMonomialSpace π :=
        cfgPCMonomialSpace_le_pcMonomialSpace π htr

/-- **Exponential `2 ^ n` Monomial-Space Lower Bound for `PC_F` on `CT_n`
(`pc_ctCNF_exp_monomial_space_lb`):**
over every field `[Field F]`, every `PCSpaceProof F (ctCNF n)` requires `2 ^ n` distinct
monomials on the blackboard simultaneously. -/
theorem pc_ctCNF_exp_monomial_space_lb (F : Type) [Field F] (n : Nat)
    (π : PCSpaceProof F (ctCNF n)) :
    2 ^ n ≤ pcMonomialSpace π := by
  let a0 : Assignment n := fun _ => false
  have hpos : clausePosCount (ctClause a0) = n := by
    dsimp only [clausePosCount, ctClause, a0]
    have hfilt : ((List.finRange n).map (fun v => (⟨v, !false⟩ : Lit n))).filter
        (fun l => l.sign) = (List.finRange n).map (fun v => (⟨v, true⟩ : Lit n)) := by
      induction (List.finRange n) with
      | nil => rfl
      | cons v vs ih => simp [ih]
    rw [hfilt, List.length_map, List.length_finRange]
  have hlb := pc_minUnsat_clause_monomial_space_lb (ctClause a0) (ctClause_clean a0) a0
    (ctCNF_delete_sat a0) π
  rwa [hpos] at hlb

/-- **Unconditional Exponential `PC_F` vs. `PCR_F` Monomial-Space Separation on `CT_n`
(`pc_vs_pcr_ctCNF_exp_separation`):**
for every `n` and every field `[Field F]`, `CT_n` requires `≥ 2 ^ n` monomial space in `PC_F`
(without twin variables) while admitting a `PCR_F` (with twin variables) refutation in
`pcrMonomialSpace ≤ n + 8`. -/
theorem pc_vs_pcr_ctCNF_exp_separation (F : Type) [Field F] (n : Nat) :
    (∀ π : PCSpaceProof F (ctCNF n), 2 ^ n ≤ pcMonomialSpace π) ∧
    (∃ π : PCRSpaceProof F (ctCNF n), pcrMonomialSpace π ≤ n + 8) := by
  refine ⟨pc_ctCNF_exp_monomial_space_lb F n, ?_⟩
  let ub := absrwRes_universal_clauseSpace_ub (ctCNF_unsat n)
  let rs := absrwRes_to_resSpace ub.1
  obtain ⟨pcr, hpcr, _⟩ := pcr_simulates_res_preserving_space (F := F) rs.1
  refine ⟨pcr, ?_⟩
  have h1 := ub.2
  have h2 := rs.2
  omega

/-- Deleting pigeon `0`'s totality clause from `phpCNF n` leaves a satisfying assignment
(assigning pigeon `i + 1` to hole `i`). -/
private theorem phpCNF_delete_tot0_sat (n : Nat) :
    ∃ a : Assignment ((n + 1) * n),
      ∀ c ∈ phpCNF n, c ≠ phpTotalityClause n ⟨0, Nat.zero_lt_succ n⟩ →
        Clause.eval c a = true := by
  by_cases hn : 1 ≤ n
  · let a : Assignment ((n + 1) * n) := fun v =>
      decide ((phpVarPigeon hn v).val = (phpVarHole hn v).val + 1)
    refine ⟨a, fun c hc hne => ?_⟩
    rcases mem_phpCNF_iff.mp hc with ⟨i, rfl⟩ | ⟨i₁, i₂, j, hlt, rfl⟩
    · have hi0 : i.val ≠ 0 := by
        intro h0
        apply hne
        have : i = ⟨0, Nat.zero_lt_succ n⟩ := Fin.ext h0
        rw [this]
      let j0 : Fin n := ⟨i.val - 1, by omega⟩
      refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨phpVar n i j0, true⟩,
        List.mem_map.mpr ⟨j0, List.mem_finRange j0, rfl⟩, ?_⟩
      dsimp only [Lit.eval, a]
      simp only [phpVarPigeon_phpVar, phpVarHole_phpVar, j0, beq_true, decide_eq_true_eq]
      omega
    · by_cases h1 : i₁.val = j.val + 1
      · refine (Clause.eval_eq_true_iff _ a).mpr
          ⟨⟨phpVar n i₂ j, false⟩, by simp [phpInjectivityClause], ?_⟩
        dsimp only [Lit.eval, a]
        simp only [phpVarPigeon_phpVar, phpVarHole_phpVar, beq_false, Bool.not_eq_true',
          decide_eq_false_iff_not]
        omega
      · refine (Clause.eval_eq_true_iff _ a).mpr
          ⟨⟨phpVar n i₁ j, false⟩, by simp [phpInjectivityClause], ?_⟩
        dsimp only [Lit.eval, a]
        simp only [phpVarPigeon_phpVar, phpVarHole_phpVar, beq_false, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact h1
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨fun v => Fin.elim0 v, fun c hc hne => ?_⟩
    rcases mem_phpCNF_iff.mp hc with ⟨i, rfl⟩ | ⟨_, _, j, _, _⟩
    · exfalso; apply hne
      have : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [this]
    · exact Fin.elim0 j

/-- Every totality clause `phpTotalityClause n i` is clean and has `n` positive literals. -/
theorem phpTotalityClause_clean_and_posCount (n : Nat) (i : Fin (n + 1)) :
    clauseIsClean (phpTotalityClause n i) ∧
    clausePosCount (phpTotalityClause n i) = n := by
  constructor
  · dsimp only [clauseIsClean, phpTotalityClause]
    rw [List.map_map]
    refine (List.nodup_finRange n).map ?_
    intro j₁ j₂ heq
    dsimp only [Function.comp_def] at heq
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 j₁)
    have hh := congrArg (phpVarHole hn) heq
    simpa only [phpVarHole_phpVar] using hh
  · dsimp only [clausePosCount, phpTotalityClause]
    have hfilt : ((List.finRange n).map (fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n)))).filter
        (fun l => l.sign) =
        (List.finRange n).map (fun j => (⟨phpVar n i j, true⟩ : Lit ((n + 1) * n))) := by
      induction (List.finRange n) with
      | nil => rfl
      | cons j js ih => simp [ih]
    rw [hfilt, List.length_map, List.length_finRange]

/-- **Exponential `PC_F` vs. Tight `Θ(n)` `PCR_F` Monomial-Space Separation on `phpCNF n`
(`pc_vs_pcr_phpCNF_separation`):**
over every field `[Field F]`:
1. Every `PCSpaceProof F (phpCNF n)` requires `2 ^ n ≤ pcMonomialSpace π` (due to the `n`-literal
   all-positive totality clauses without twin variables).
2. Every `PCRSpaceProof F (phpCNF n)` requires `(n + 2) / 4 < pcrMonomialSpace π` (Bonacina–Galesi
   / FLMNV), and `phpCNF n` admits a `PCRSpaceProof F (phpCNF n)` with
   `pcrMonomialSpace π ≤ n + 9` (`Θ(n)` tight!). -/
theorem pc_vs_pcr_phpCNF_separation (F : Type) [Field F] (n : Nat) :
    (∀ π : PCSpaceProof F (phpCNF n), 2 ^ n ≤ pcMonomialSpace π) ∧
    (∀ π : PCRSpaceProof F (phpCNF n), (n + 2) / 4 < pcrMonomialSpace π) ∧
    (∃ π : PCRSpaceProof F (phpCNF n), pcrMonomialSpace π ≤ n + 9) := by
  refine ⟨fun π => ?_, bg_pcr_php_monomial_space_lb n, ?_⟩
  · obtain ⟨a, ha⟩ := phpCNF_delete_tot0_sat n
    have hcp := phpTotalityClause_clean_and_posCount n ⟨0, Nat.zero_lt_succ n⟩
    have hlb := pc_minUnsat_clause_monomial_space_lb _ hcp.1 a ha π
    rwa [hcp.2] at hlb
  · obtain ⟨πr, hπr⟩ := absrw_php_clauseSpace_ub n
    let rs := absrwRes_to_resSpace πr
    obtain ⟨pcr, hpcr, _⟩ := pcr_simulates_res_preserving_space (F := F) rs.1
    refine ⟨pcr, ?_⟩
    have h2 := rs.2
    omega

/-! ### Direct Algebraic `PHP^{n+1}_n` Polynomial System in Blackboard `PC_F` -/

/-- Blackboard Polynomial Calculus step over an arbitrary polynomial axiom set `axioms`. -/
inductive PCPolySpaceStep (F : Type) [CommRing F] (n : Nat) where
  | axiomPoly (p : MvPolynomial (Fin n) F)
  | boolAxiom (v : Fin n)
  | linComb (a b : F) (i j : Nat)
  | mulVar (v : Fin n) (i : Nat)
  | erase (keep : List Nat)

/-- Next blackboard configuration for `PCPolySpaceStep`. -/
noncomputable def PCPolySpaceStep.next {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    PCPolySpaceStep F n → List (MvPolynomial (Fin n) F)
  | .axiomPoly p => cfg ++ [p]
  | .boolAxiom v => cfg ++ [MvPolynomial.X v ^ 2 - MvPolynomial.X v]
  | .linComb a b i j =>
      cfg ++ [MvPolynomial.C a * cfg.getD i 0 + MvPolynomial.C b * cfg.getD j 0]
  | .mulVar v i => cfg ++ [MvPolynomial.X v * cfg.getD i 0]
  | .erase keep => keep.map (fun k => cfg.getD k 0)

/-- Local validity of `PCPolySpaceStep` relative to `axioms` and `cfg`. -/
def PCPolySpaceStep.Valid {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F))
    (cfg : List (MvPolynomial (Fin n) F)) : PCPolySpaceStep F n → Prop
  | .axiomPoly p => p ∈ axioms
  | .boolAxiom _ => True
  | .linComb _ _ i j => i < cfg.length ∧ j < cfg.length
  | .mulVar _ i => i < cfg.length
  | .erase keep => keep.Nodup ∧ ∀ k ∈ keep, k < cfg.length

/-- Execute a list of `PCPolySpaceStep` transitions. -/
noncomputable def pcPolySpaceRun {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    List (PCPolySpaceStep F n) → List (MvPolynomial (Fin n) F)
  | [] => cfg
  | s :: ss => pcPolySpaceRun (s.next cfg) ss

/-- Configuration trace of `PCPolySpaceStep` transitions. -/
noncomputable def pcPolySpaceTrace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (MvPolynomial (Fin n) F)) :
    List (PCPolySpaceStep F n) → List (List (MvPolynomial (Fin n) F))
  | [] => [cfg]
  | s :: ss => cfg :: pcPolySpaceTrace (s.next cfg) ss

/-- Step-by-step validity for `PCPolySpaceStep` sequences. -/
def pcPolySpaceValid {F : Type} [CommRing F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) :
    List (MvPolynomial (Fin n) F) → List (PCPolySpaceStep F n) → Prop
  | _, [] => True
  | cfg, s :: ss => s.Valid axioms cfg ∧ pcPolySpaceValid axioms (s.next cfg) ss

/-- Blackboard `PC_F` refutation deriving `1` from an arbitrary polynomial axiom system `axioms`. -/
structure PCPolySpaceProof (F : Type) [Field F] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) F)) where
  steps : List (PCPolySpaceStep F n)
  valid : pcPolySpaceValid axioms [] steps
  derives_one : (1 : MvPolynomial (Fin n) F) ∈ pcPolySpaceRun [] steps

/-- Peak distinct monomial space of a `PCPolySpaceProof`. -/
noncomputable def pcPolyMonomialSpace {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} (π : PCPolySpaceProof F axioms) : Nat :=
  (pcPolySpaceTrace [] π.steps).foldl (fun acc cfg => max acc (cfgPCMonomialSpace cfg)) 0

/-- Soundness of `PCPolySpaceProof`: no Boolean point `x : Fin n → F` (`x v ∈ {0, 1}`) can
simultaneously annihilate every polynomial in `axioms`. -/
theorem pcPolySpace_sound {F : Type} [Field F] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) F)} (π : PCPolySpaceProof F axioms)
    (x : Fin n → F) (hbool : ∀ v : Fin n, x v ^ 2 - x v = 0)
    (hax : ∀ p ∈ axioms, MvPolynomial.eval x p = 0) : False := by
  have hrun : ∀ (cfg : List (MvPolynomial (Fin n) F)) (ss : List (PCPolySpaceStep F n)),
      pcPolySpaceValid axioms cfg ss →
      (∀ p ∈ cfg, MvPolynomial.eval x p = 0) →
      ∀ p ∈ pcPolySpaceRun cfg ss, MvPolynomial.eval x p = 0 := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _ h0 p hp; exact h0 p hp
    | cons s ss ih =>
        intro ⟨hs, hss⟩ h0
        apply ih (s.next cfg) hss
        intro p hp
        cases s with
        | axiomPoly q =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2; exact hax p hs
        | boolAxiom v =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              simp [hbool v]
        | linComb α β i j =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              have hi := h0 (cfg.getD i 0) (by
                rw [bbGetD_eq_getElem cfg hs.1 0]; exact List.getElem_mem hs.1)
              have hj := h0 (cfg.getD j 0) (by
                rw [bbGetD_eq_getElem cfg hs.2 0]; exact List.getElem_mem hs.2)
              simp only [map_add, map_mul, MvPolynomial.eval_C, hi, hj, mul_zero, add_zero]
        | mulVar v i =>
            rcases List.mem_append.mp hp with h1 | h2
            · exact h0 p h1
            · obtain rfl := List.mem_singleton.mp h2
              have hi := h0 (cfg.getD i 0) (by
                rw [bbGetD_eq_getElem cfg hs 0]; exact List.getElem_mem hs)
              simp only [map_mul, hi, mul_zero]
        | erase keep =>
            obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hp
            rw [bbGetD_eq_getElem cfg (hs.2 k hkm) 0]
            exact h0 _ (List.getElem_mem _)
  have h1 := hrun [] π.steps π.valid (fun _ h => absurd h List.not_mem_nil) 1 π.derives_one
  rw [map_one] at h1
  exact one_ne_zero h1

/-- Algebraic pigeon totality polynomial `1 - ∑_{j : Fin n} x_{i, j}` (`n + 1` monomials). -/
noncomputable def phpTotPoly (F : Type) [CommRing F] (n : Nat) (i : Fin (n + 1)) :
    MvPolynomial (Fin ((n + 1) * n)) F :=
  1 - ∑ j : Fin n, MvPolynomial.X (phpVar n i j)

/-- Standard ABSRW algebraic functional `PHP^{n+1}_n` polynomial system over field `F`:
totality `1 - ∑_j x_{i, j}` (`n + 1` monomials), hole injectivity `x_{i₁, j} x_{i₂, j}`,
and pigeon functionality `x_{i, j₁} x_{i, j₂}`. -/
noncomputable def phpPolySystem (F : Type) [CommRing F] (n : Nat) :
    List (MvPolynomial (Fin ((n + 1) * n)) F) :=
  let tot := (List.finRange (n + 1)).map (phpTotPoly F n)
  let inj := (List.finRange (n + 1)).flatMap fun i₁ =>
    (List.finRange (n + 1)).flatMap fun i₂ =>
      if i₁.val < i₂.val then
        (List.finRange n).map fun j =>
          MvPolynomial.X (phpVar n i₁ j) * MvPolynomial.X (phpVar n i₂ j)
      else []
  let func := (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange n).flatMap fun j₁ =>
      (List.finRange n).flatMap fun j₂ =>
        if j₁.val < j₂.val then
          [MvPolynomial.X (phpVar n i j₁) * MvPolynomial.X (phpVar n i j₂)]
        else []
  tot ++ inj ++ func

/-- Exact support cardinality of the algebraic totality polynomial `phpTotPoly F n i`:
exactly `n + 1` distinct monomials (`1` plus each `X (phpVar n i j)`). -/
theorem card_support_phpTotPoly (F : Type) [Field F] (n : Nat) (i : Fin (n + 1)) :
    (phpTotPoly F n i).support.card = n + 1 := by
  classical
  let s : Finset (Fin ((n + 1) * n) →₀ Nat) :=
    insert (0 : Fin ((n + 1) * n) →₀ Nat)
      (Finset.univ.image (fun j : Fin n => Finsupp.single (phpVar n i j) 1))
  have hcoeff_sub : ∀ (p q : MvPolynomial (Fin ((n + 1) * n)) F) (e : Fin ((n + 1) * n) →₀ Nat),
      (p - q).coeff e = p.coeff e - q.coeff e := by
    intro p q e
    have h := congrArg (fun r : MvPolynomial (Fin ((n + 1) * n)) F => r.coeff e) (sub_add_cancel p q)
    rw [AddMonoidAlgebra.coeff_add] at h
    exact eq_sub_of_add_eq h
  have hsup_eq : (phpTotPoly F n i).support = s := by
    ext e
    rw [MvPolynomial.mem_support_iff]
    dsimp only [phpTotPoly]
    rw [hcoeff_sub, MvPolynomial.coeff_one, MvPolynomial.coeff_sum]
    by_cases he0 : e = 0
    · subst he0
      have hsum0 : ∑ j : Fin n, (MvPolynomial.X (phpVar n i j) : MvPolynomial _ F).coeff 0 = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [MvPolynomial.coeff_X]
        have hne : Finsupp.single (phpVar n i j) 1 ≠ (0 : Fin ((n + 1) * n) →₀ Nat) :=
          Finsupp.single_ne_zero.mpr one_ne_zero
        simp [hne]
      simp only [↓reduceIte, hsum0, sub_zero]
      simp [s]
    · simp only [Ne.symm he0, ↓reduceIte, zero_sub]
      by_cases hex : ∃ j : Fin n, e = Finsupp.single (phpVar n i j) 1
      · obtain ⟨j0, rfl⟩ := hex
        have hsum1 : ∑ j : Fin n,
            (MvPolynomial.X (phpVar n i j) : MvPolynomial _ F).coeff
              (Finsupp.single (phpVar n i j0) 1) = 1 := by
          rw [Finset.sum_eq_single j0]
          · simp [MvPolynomial.coeff_X]
          · intro j _ hne
            rw [MvPolynomial.coeff_X]
            have hneq : Finsupp.single (phpVar n i j) 1 ≠ Finsupp.single (phpVar n i j0) 1 := by
              intro hEq
              have hv : phpVar n i j = phpVar n i j0 := by
                have h1 := congrArg (fun f : Fin ((n + 1) * n) →₀ Nat => f (phpVar n i j)) hEq
                simp only [Finsupp.single_eq_same] at h1
                by_contra hnv
                rw [Finsupp.single_eq_of_ne hnv] at h1
                exact one_ne_zero h1
              have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 j)
              have hh := congrArg (phpVarHole hn) hv
              simp only [phpVarHole_phpVar] at hh
              exact hne hh
            simp [hneq]
          · intro hnot; exact absurd (Finset.mem_univ j0) hnot
        rw [hsum1]
        have hmem : Finsupp.single (phpVar n i j0) 1 ∈ s :=
          Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j0, Finset.mem_univ _, rfl⟩)
        simp [hmem]
      · have hsum0 : ∑ j : Fin n, (MvPolynomial.X (phpVar n i j) : MvPolynomial _ F).coeff e = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [MvPolynomial.coeff_X]
          have hneq : Finsupp.single (phpVar n i j) 1 ≠ e := fun h => hex ⟨j, h.symm⟩
          simp [hneq]
        rw [hsum0, neg_zero]
        have hnotmem : e ∉ s := by
          intro hmem
          rcases Finset.mem_insert.mp hmem with rfl | himg
          · exact he0 rfl
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp himg
            exact hex ⟨j, rfl⟩
        simp [hnotmem]
  rw [hsup_eq]
  have hnot0 : (0 : Fin ((n + 1) * n) →₀ Nat) ∉
      Finset.univ.image (fun j : Fin n => Finsupp.single (phpVar n i j) 1) := by
    intro hm
    obtain ⟨j, _, hEq⟩ := Finset.mem_image.mp hm
    exact Finsupp.single_ne_zero.mpr one_ne_zero hEq
  rw [Finset.card_insert_of_notMem hnot0, Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ hEq
    have hv : phpVar n i j₁ = phpVar n i j₂ := by
      have h1 := congrArg (fun f : Fin ((n + 1) * n) →₀ Nat => f (phpVar n i j₁)) hEq
      simp only [Finsupp.single_eq_same] at h1
      by_contra hnv
      rw [Finsupp.single_eq_of_ne hnv] at h1
      exact one_ne_zero h1
    have hn : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 j₁)
    have hh := congrArg (phpVarHole hn) hv
    simpa only [phpVarHole_phpVar] using hh

/-- **Direct Algebraic `PHP^{n+1}_n` Monomial-Space Lower Bound in `PC_F`
(`pc_poly_php_monomial_space_lb`, ABSRW 2002):**
every blackboard `PC_F` refutation of `phpPolySystem F n` over any field `[Field F]` must
download at least one totality polynomial `1 - ∑_j x_{i, j}` (since all injectivity, functionality,
and Boolean axioms vanish at `0`), requiring **`n + 1 ≤ pcPolyMonomialSpace π`**. -/
theorem pc_poly_php_monomial_space_lb (F : Type) [Field F] (n : Nat)
    (π : PCPolySpaceProof F (phpPolySystem F n)) :
    n + 1 ≤ pcPolyMonomialSpace π := by
  have htot : ∃ i : Fin (n + 1), PCPolySpaceStep.axiomPoly (phpTotPoly F n i) ∈ π.steps := by
    by_contra hnone
    have hrun : ∀ (cfg : List (MvPolynomial (Fin ((n + 1) * n)) F))
        (ss : List (PCPolySpaceStep F ((n + 1) * n))),
        pcPolySpaceValid (phpPolySystem F n) cfg ss →
        (∀ i : Fin (n + 1), PCPolySpaceStep.axiomPoly (phpTotPoly F n i) ∉ ss) →
        (∀ p ∈ cfg, MvPolynomial.eval (fun _ => (0 : F)) p = 0) →
        ∀ p ∈ pcPolySpaceRun cfg ss, MvPolynomial.eval (fun _ => (0 : F)) p = 0 := by
      intro cfg ss
      induction ss generalizing cfg with
      | nil => intro _ _ h0 p hp; exact h0 p hp
      | cons s ss ih =>
          intro ⟨hs, hss⟩ hnone' h0
          apply ih (s.next cfg) hss (fun i hm => hnone' i (List.mem_cons_of_mem _ hm))
          intro p hp
          cases s with
          | axiomPoly q =>
              rcases List.mem_append.mp hp with h1 | h2
              · exact h0 p h1
              · obtain rfl := List.mem_singleton.mp h2
                dsimp only [phpPolySystem] at hs
                rcases List.mem_append.mp hs with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
                    exact absurd List.mem_cons_self (hnone' i)
                  · obtain ⟨i₁, _, h2'⟩ := List.mem_flatMap.mp h2
                    obtain ⟨i₂, _, h2''⟩ := List.mem_flatMap.mp h2'
                    split_ifs at h2''
                    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2''
                      simp
                    · exact absurd h2'' List.not_mem_nil
                · obtain ⟨i, _, h3'⟩ := List.mem_flatMap.mp h3
                  obtain ⟨j₁, _, h3''⟩ := List.mem_flatMap.mp h3'
                  obtain ⟨j₂, _, h3'''⟩ := List.mem_flatMap.mp h3''
                  split_ifs at h3'''
                  · obtain rfl := List.mem_singleton.mp h3'''
                    simp
                  · exact absurd h3''' List.not_mem_nil
          | boolAxiom v =>
              rcases List.mem_append.mp hp with h1 | h2
              · exact h0 p h1
              · obtain rfl := List.mem_singleton.mp h2; simp
          | linComb α β i j =>
              rcases List.mem_append.mp hp with h1 | h2
              · exact h0 p h1
              · obtain rfl := List.mem_singleton.mp h2
                have hi := h0 (cfg.getD i 0) (by
                  rw [bbGetD_eq_getElem cfg hs.1 0]; exact List.getElem_mem hs.1)
                have hj := h0 (cfg.getD j 0) (by
                  rw [bbGetD_eq_getElem cfg hs.2 0]; exact List.getElem_mem hs.2)
                simp only [map_add, map_mul, MvPolynomial.eval_C, hi, hj, mul_zero, add_zero]
          | mulVar v i =>
              rcases List.mem_append.mp hp with h1 | h2
              · exact h0 p h1
              · obtain rfl := List.mem_singleton.mp h2
                have hi := h0 (cfg.getD i 0) (by
                  rw [bbGetD_eq_getElem cfg hs 0]; exact List.getElem_mem hs)
                simp only [map_mul, hi, mul_zero]
          | erase keep =>
              obtain ⟨k, hkm, rfl⟩ := List.mem_map.mp hp
              rw [bbGetD_eq_getElem cfg (hs.2 k hkm) 0]
              exact h0 _ (List.getElem_mem _)
    have h1 := hrun [] π.steps π.valid (fun i hm => hnone ⟨i, hm⟩)
      (fun _ h => absurd h List.not_mem_nil) 1 π.derives_one
    rw [map_one] at h1
    exact one_ne_zero h1
  obtain ⟨i, hi⟩ := htot
  have htr : ∀ (cfg : List (MvPolynomial (Fin ((n + 1) * n)) F))
      (ss : List (PCPolySpaceStep F ((n + 1) * n))) (s : PCPolySpaceStep F ((n + 1) * n)),
      s ∈ ss → ∃ pre, s.next pre ∈ pcPolySpaceTrace cfg ss := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro _ h; exact absurd h List.not_mem_nil
    | cons s₀ ss ih =>
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hm
        · exact ⟨cfg, List.mem_cons_of_mem _ (by cases ss <;> exact List.mem_cons_self)⟩
        · obtain ⟨pre, hpre⟩ := ih (s₀.next cfg) s hm
          exact ⟨pre, List.mem_cons_of_mem _ hpre⟩
  obtain ⟨pre, hpre⟩ := htr [] π.steps (.axiomPoly (phpTotPoly F n i)) hi
  have hmem : phpTotPoly F n i ∈ (PCPolySpaceStep.axiomPoly (phpTotPoly F n i)).next pre := by
    dsimp only [PCPolySpaceStep.next]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hfold : ∀ (tr : List (List (MvPolynomial (Fin ((n + 1) * n)) F))) (init : Nat),
      (∀ m ∈ tr, cfgPCMonomialSpace m ≤ tr.foldl (fun acc cfg => max acc (cfgPCMonomialSpace cfg)) init) ∧
      init ≤ tr.foldl (fun acc cfg => max acc (cfgPCMonomialSpace cfg)) init := by
    intro tr
    induction tr with
    | nil => intro init; exact ⟨fun _ h => absurd h List.not_mem_nil, le_refl _⟩
    | cons m ms ih =>
        intro init
        obtain ⟨ih1, ih2⟩ := ih (max init (cfgPCMonomialSpace m))
        refine ⟨fun x hx => ?_, le_trans (le_max_left _ _) ih2⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_trans (le_max_right _ _) ih2
        · exact ih1 x hx'
  calc n + 1 = (phpTotPoly F n i).support.card := (card_support_phpTotPoly F n i).symm
    _ ≤ cfgPCMonomialSpace ((PCPolySpaceStep.axiomPoly (phpTotPoly F n i)).next pre) :=
        nat_le_sum_of_mem (List.mem_map.mpr ⟨phpTotPoly F n i, hmem, rfl⟩)
    _ ≤ pcPolyMonomialSpace π := (hfold _ 0).1 _ hpre

/-! ### Constant-Width Expander `PC_F` & `PCR_F` Monomial-Space Lower Bounds over Every Field -/

private theorem clausePosCount_le_length {n : Nat} (c : Clause n) :
    clausePosCount c ≤ c.length :=
  List.length_filter_le _ c

private theorem parityClausesAux_len_le_m3 {N : Nat} :
    ∀ (vs : List (Fin N)) (t : Bool) (c : Clause N), c ∈ parityClausesAux vs t → c.length ≤ vs.length
  | [], false, _, hc => by simp [parityClausesAux] at hc
  | [], true, c, hc => by
      simp only [parityClausesAux, ite_true, List.mem_singleton] at hc
      subst hc; exact Nat.le_refl 0
  | v :: vs, t, c, hc => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have h := parityClausesAux_len_le_m3 vs (!t) c₀ hc₀
        simp only [List.length_cons]; omega
      · have h := parityClausesAux_len_le_m3 vs t c₀ hc₀
        simp only [List.length_cons]; omega

private theorem expanderTseitin3CNF_clause_len_le_3 {R C : Nat}
    (A : PNP.ExtendedFregeTFNPWitnessing.F2Matrix R C)
    (hwt : PNP.ABSRWGenerator.HasExactRowWeight A 8) (b : Fin R → Bool) :
    ∀ c ∈ expanderTseitin3CNF A hwt b, c.length ≤ 3 := by
  intro c hc
  rw [expanderTseitin3CNF, List.mem_flatMap] at hc
  obtain ⟨i, _, hcRow⟩ := hc
  rw [tsRowCNF, List.mem_flatMap] at hcRow
  obtain ⟨blk, _, hcBlk⟩ := hcRow
  have hlen3 : (tsRowTriple A hwt b i blk).1.length = 3 := by
    rcases blk with ⟨k, hk⟩
    rcases k with _ | _ | _ | _ | _ | _ <;> simp [tsRowTriple]
  exact le_trans (parityClausesAux_len_le_m3 _ _ c hcBlk) (le_of_eq hlen3)

/-- **General Bipartite Expander `PC_F` & `PCR_F` Monomial-Space Lower Bounds
(`absrw_bipartite_expander_pc_pcr_monomial_space_lb`, ABSRW 2002 / FLMNV 2015):**
over every field `[Field F]`, every `(2 * s, 2 + δ)`-bipartite expander CNF (`1 ≤ δ`) satisfies:
1. `(δ * s) / 8 < pcrMonomialSpace π` for every `PCRSpaceProof F cnf`;
2. if every clause is clean, `(δ * s) / 8 < 9 * pcMonomialSpace π + 12` for every `PCSpaceProof F cnf`;
3. if every clause has length `≤ k`, `(δ * s) / 8 < pcMonomialSpace π + 8 * 2 ^ k + 12` for every
   `PCSpaceProof F cnf`. -/
theorem absrw_bipartite_expander_pc_pcr_monomial_space_lb (F : Type) [Field F] {n s delta : Nat}
    {cnf : CNF n} (hdelta : 1 ≤ delta) (hexp : IsBipartiteExpander cnf (2 * s) (2 + delta)) :
    (∀ π : PCRSpaceProof F cnf, (delta * s) / 8 < pcrMonomialSpace π) ∧
    ((∀ c ∈ cnf, clauseIsClean c) →
      ∀ π : PCSpaceProof F cnf, (delta * s) / 8 < 9 * pcMonomialSpace π + 12) ∧
    (∀ k : Nat, (∀ c ∈ cnf, c.length ≤ k) →
      ∀ π : PCSpaceProof F cnf, (delta * s) / 8 < pcMonomialSpace π + 8 * 2 ^ k + 12) := by
  refine ⟨pcr_bipartite_expander_monomial_space_lb hdelta hexp, ?_, ?_⟩
  · intro hclean π
    obtain ⟨pcr, hpcr⟩ := pcSpace_to_pcrSpace_of_clean hclean π
    exact lt_of_lt_of_le (pcr_bipartite_expander_monomial_space_lb hdelta hexp pcr) hpcr
  · intro k hk π
    obtain ⟨pcr, hpcr⟩ := pcSpace_to_pcrSpace_of_width
      (fun c hc => le_trans (clausePosCount_le_length c) (hk c hc)) π
    exact lt_of_lt_of_le (pcr_bipartite_expander_monomial_space_lb hdelta hexp pcr) hpcr

/-- **Explicit `10`-CNF Expander `GraphPHP` Linear `Ω(n)` Monomial-Space Lower Bound in BOTH `PCR_F`
and `PC_F` over Every Field (`absrw_explicit_expander_graphPHP_pc_pcr_lb`):**
every axiom of `graphPHPCNF (explicitExpanderBipartiteGraph n)` has length `≤ 10` (hence `≤ 1024 =
O(1)` monomials even in `PC_F` without twin variables), yet BOTH `PCRSpaceProof F` and
`PCSpaceProof F` require linear `Ω(n)` monomial space over **every** field `[Field F]`. -/
theorem absrw_explicit_expander_graphPHP_pc_pcr_lb {n : Nat} (hn : 320000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    (graphPHPCNF G).Unsatisfiable ∧
    cnfWidth (graphPHPCNF G) ≤ 10 ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
      (n / 320000) / 2 < pcrMonomialSpace π) ∧
    (∀ (F : Type) [Field F] (π : PCSpaceProof F (graphPHPCNF G)),
      (n / 320000) / 2 < pcMonomialSpace π + 8204) := by
  intro G
  have hbg := bg_pcr_explicit_expander_graphPHP_linear_space_lb hn
  have hlen : ∀ c ∈ graphPHPCNF G, c.length ≤ 10 := by
    intro c hc
    have hbij := graphBijectivePHPCNF_width_le (explicitExpanderBipartiteGraph_maxDegree n) c
      (graphOntoPHPCNF_subset_graphBijectivePHPCNF G c (graphPHPCNF_subset_graphOntoPHPCNF G c hc))
    have hmax : max 10 2 = 10 := by decide
    rwa [hmax] at hbij
  refine ⟨hbg.1, hbg.2.2.1, hbg.2.2.2.2.1, fun F _ π => ?_⟩
  obtain ⟨pcr, hpcr⟩ := pcSpace_to_pcrSpace_of_width
    (fun c hc => le_trans (clausePosCount_le_length c) (hlen c hc)) π
  have hlb := hbg.2.2.2.2.1 F pcr
  omega

/-- **Explicit `3`-CNF Expander Tseitin `Ω(√m)` Monomial-Space Lower Bound in BOTH `PCR_F` and `PC_F`
over Every Field (`absrw_explicit_expander_tseitin_pc_pcr_lb`):**
for `m ≥ 1208`, `expanderTseitin3CNF` has clause length `≤ 3` (hence `≤ 8` monomials per axiom even
in `PC_F` without twin variables) and admits a degree-`≤ 3`, linear-size `PCR` refutation over
`ZMod 2`, yet requires `Ω(√m)` monomial space in **both** `PCRSpaceProof F` and `PCSpaceProof F`
over **every** field `[Field F]`. -/
theorem absrw_explicit_expander_tseitin_pc_pcr_lb (m : Nat) (hm : 1208 ≤ m) :
    let A := PNP.ABSRWGenerator.explicitExpanderMat m
    let hwt := PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (by omega)
    ∃ b : Fin (2 * m) → Bool,
      (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
      cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
      (∃ π_pcr : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
        π_pcr.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_pcr ≤ 3) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
        m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
      (∀ (F : Type) [Field F] (π : PCSpaceProof F (expanderTseitin3CNF A hwt b)),
        m / 4832 < 2 * (pcMonomialSpace π + 76) * (pcMonomialSpace π + 77) + 4) := by
  intro A hwt
  obtain ⟨b, huns, hw, hlin, _, hpcr_lb, _⟩ := tseitin_pcr_f2_poly_size_yet_superconst_space m hm
  have hlen : ∀ c ∈ expanderTseitin3CNF A hwt b, c.length ≤ 3 :=
    expanderTseitin3CNF_clause_len_le_3 A hwt b
  refine ⟨b, huns, hw, ?_, fun F _ π => (hpcr_lb F π).1, fun F _ π => ?_⟩
  · obtain ⟨π0, hlen0, hdeg0, _⟩ := hlin
    exact ⟨π0, hlen0, hdeg0⟩
  · obtain ⟨pcr, hpcr⟩ := pcSpace_to_pcrSpace_of_width
      (fun c hc => le_trans (clausePosCount_le_length c) (hlen c hc)) π
    have hlb := (hpcr_lb F pcr).1
    have hmono : 2 * pcrMonomialSpace pcr * (pcrMonomialSpace pcr + 1) + 4 ≤
        2 * (pcMonomialSpace π + 76) * (pcMonomialSpace π + 77) + 4 := by
      have h1 : pcrMonomialSpace pcr ≤ pcMonomialSpace π + 76 := by omega
      have h2 : pcrMonomialSpace pcr + 1 ≤ pcMonomialSpace π + 77 := by omega
      have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
      omega
    exact lt_of_lt_of_le hlb hmono

/-- **Explicit `10`-CNF Expander `graphBijectivePHPCNF` `Ω(√n)` Monomial-Space Lower Bound in BOTH
`PCR_F` and `PC_F` over Every Field (`absrw_explicit_expander_graphBijectivePHP_pc_pcr_lb`):**
despite admitting linear-size constant-degree (`≤ 10`) algebraic refutations, both `PCR_F` and
`PC_F` require `Ω(√n)` monomial space over every field `[Field F]`. -/
theorem absrw_explicit_expander_graphBijectivePHP_pc_pcr_lb {n : Nat} (hn : 6400000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    cnfWidth (graphBijectivePHPCNF G) ≤ 10 ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphBijectivePHPCNF G)),
      2 * ((n / 160000) / 2 + 1) ≤ 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 10) ∧
    (∀ (F : Type) [Field F] (π : PCSpaceProof F (graphBijectivePHPCNF G)),
      2 * ((n / 160000) / 2 + 1) ≤
        2 * (pcMonomialSpace π + 8204) * (pcMonomialSpace π + 8205) + 10) := by
  intro G
  have hbg := bg_pcr_explicit_expander_graphBijectivePHP_sqrt_space_lb hn
  have hlen : ∀ c ∈ graphBijectivePHPCNF G, c.length ≤ 10 := by
    have hw := graphBijectivePHPCNF_width_le (explicitExpanderBipartiteGraph_maxDegree n)
    have hmax : max 10 2 = 10 := by decide
    rw [hmax] at hw
    exact hw
  refine ⟨hbg.1, hbg.2.1, fun F _ π => ?_⟩
  obtain ⟨pcr, hpcr⟩ := pcSpace_to_pcrSpace_of_width
    (fun c hc => le_trans (clausePosCount_le_length c) (hlen c hc)) π
  have hlb := hbg.2.1 F pcr
  have h1 : pcrMonomialSpace pcr ≤ pcMonomialSpace π + 8204 := by omega
  have h2 : pcrMonomialSpace pcr + 1 ≤ pcMonomialSpace π + 8205 := by omega
  have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
  omega

/-! ## Section 2: Frege & `AC⁰`-Frege Space Upper Bounds & Cross-System Separations -/

/-- Choice-free Hilbert Frege derivation `φ → balOr l` whenever `φ ∈ l`. -/
def tfBalOrMem : (l : List BForm) → (φ : BForm) → φ ∈ l → TreeFregeProof (.imp φ (balOr l))
  | [], _, h => False.elim (List.not_mem_nil h)
  | [ψ], φ, h => by
      have heq : φ = ψ := List.mem_singleton.mp h
      subst heq
      rw [balOr.eq_def]
      exact tfId φ
  | a :: b :: rest, φ, h => by
      let l := a :: b :: rest
      let half := l.length / 2
      have hlen1 : (l.take half).length < l.length := by
        rw [List.length_take]; dsimp only [l, half]; simp; omega
      have hlen2 : (l.drop half).length < l.length := by
        rw [List.length_drop]; dsimp only [l, half]; simp; omega
      have hsplit : l = l.take half ++ l.drop half := (List.take_append_drop half l).symm
      rw [balOr.eq_def]
      change TreeFregeProof (.imp φ (.or (balOr (l.take half)) (balOr (l.drop half))))
      if hL : φ ∈ l.take half then
        exact tfSyl (tfBalOrMem (l.take half) φ hL) (.ax (.axOrIL _ _))
      else
        have hR : φ ∈ l.drop half := by
          have hm : φ ∈ l.take half ++ l.drop half := hsplit ▸ h
          exact (List.mem_append.mp hm).resolve_left hL
        exact tfSyl (tfBalOrMem (l.drop half) φ hR) (.ax (.axOrIR _ _))
termination_by l => l.length

/-- Choice-free Hilbert Frege disjunction elimination `balOr l → χ` from derivations `φ → χ`
for every `φ ∈ l`. -/
def tfBalOrElim : (l : List BForm) → (χ : BForm) →
    (∀ φ ∈ l, TreeFregeProof (.imp φ χ)) → TreeFregeProof (.imp (balOr l) χ)
  | [], χ, _ => by rw [balOr.eq_def]; exact .ax (.axBotE χ)
  | [ψ], χ, h => by rw [balOr.eq_def]; exact h ψ List.mem_cons_self
  | a :: b :: rest, χ, h => by
      let l := a :: b :: rest
      let half := l.length / 2
      have hlen1 : (l.take half).length < l.length := by
        rw [List.length_take]; dsimp only [l, half]; simp; omega
      have hlen2 : (l.drop half).length < l.length := by
        rw [List.length_drop]; dsimp only [l, half]; simp; omega
      rw [balOr.eq_def]
      change TreeFregeProof (.imp (.or (balOr (l.take half)) (balOr (l.drop half))) χ)
      exact tfOrE
        (tfBalOrElim (l.take half) χ (fun φ hφ => h φ (List.mem_of_mem_take hφ)))
        (tfBalOrElim (l.drop half) χ (fun φ hφ => h φ (List.mem_of_mem_drop hφ)))
termination_by l => l.length

/-- Choice-free Hilbert Frege derivation of clause weakening
`clauseToBalBForm c₁ → clauseToBalBForm c₂` whenever `c₁ ⊆ c₂`. -/
def tfClauseWeaken {n : Nat} (c₁ c₂ : Clause n) (hsub : ∀ l ∈ c₁, l ∈ c₂) :
    TreeFregeProof (.imp (clauseToBalBForm c₁) (clauseToBalBForm c₂)) := by
  dsimp only [clauseToBalBForm]
  refine tfBalOrElim (c₁.map litToBForm) (balOr (c₂.map litToBForm)) fun φ hφ => ?_
  have hex : ∃ l ∈ c₁, litToBForm l = φ := List.mem_map.mp hφ
  have hmem : φ ∈ c₂.map litToBForm := by
    obtain ⟨l, hl, rfl⟩ := hex
    exact List.mem_map.mpr ⟨l, hsub l hl, rfl⟩
  exact tfBalOrMem (c₂.map litToBForm) φ hmem

/-- Choice-free Hilbert Frege derivation of a resolution inference
`clauseToBalBForm cL → clauseToBalBForm cR → clauseToBalBForm c`. -/
def tfClauseResolve {n : Nat} (v : Fin n) (cL cR c : Clause n)
    (hL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c)
    (hR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c) :
    TreeFregeProof (.imp (clauseToBalBForm cL) (.imp (clauseToBalBForm cR) (clauseToBalBForm c))) := by
  dsimp only [clauseToBalBForm]
  refine tfBalOrElim (cL.map litToBForm)
    (.imp (balOr (cR.map litToBForm)) (balOr (c.map litToBForm))) fun φ hφ => ?_
  if hφc : φ ∈ c.map litToBForm then
    exact tfSyl (tfBalOrMem (c.map litToBForm) φ hφc) (.ax (.axK _ _))
  else
    have hφeq : φ = .var v.val := by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hφ
      rcases hL l hl with rfl | hlc
      · rfl
      · exact absurd (List.mem_map.mpr ⟨l, hlc, rfl⟩) hφc
    rw [hφeq]
    refine tfFlip (tfBalOrElim (cR.map litToBForm)
      (.imp (.var v.val) (balOr (c.map litToBForm))) fun ψ hψ => ?_)
    if hψc : ψ ∈ c.map litToBForm then
      exact tfSyl (tfBalOrMem (c.map litToBForm) ψ hψc) (.ax (.axK _ _))
    else
      have hψeq : ψ = .neg (.var v.val) := by
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hψ
        rcases hR l hl with rfl | hlc
        · rfl
        · exact absurd (List.mem_map.mpr ⟨l, hlc, rfl⟩) hψc
      rw [hψeq]
      exact tfNegExFalso (.var v.val) (balOr (c.map litToBForm))

-- Incremental builder for valid `DAGFregeDeriv` step lists (`100%` choice-free).
private structure FregeDerivBuilder (hyps : List BForm) where
  steps : List DAGFregeDerivStep
  valid : dagFregeDerivStepsValid hyps steps

private def FregeDerivBuilder.empty (hyps : List BForm) : FregeDerivBuilder hyps where
  steps := []
  valid := fun _ hk => absurd hk (Nat.not_lt_zero _)

private def FregeDerivBuilder.snoc {hyps : List BForm} (b : FregeDerivBuilder hyps)
    (s : DAGFregeDerivStep) (hs : s.isValid hyps (b.steps.map DAGFregeDerivStep.formula) = true) :
    FregeDerivBuilder hyps where
  steps := b.steps ++ [s]
  valid := fun k hk => by
    rw [List.length_append, List.length_singleton] at hk
    by_cases hlt : k < b.steps.length
    · have htake : (b.steps ++ [s]).take k = b.steps.take k := by
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
      rw [htake, List.getElem_append_left hlt]
      exact b.valid k hlt
    · have hkeq : k = b.steps.length := by omega
      subst hkeq
      have htake : (b.steps ++ [s]).take b.steps.length = b.steps := by
        rw [List.take_left]
      rw [htake, List.getElem_append_right (le_refl _)]
      simpa using hs

-- Output of appending steps to a `FregeDerivBuilder` to derive a formula `φ`.
private structure BuilderOut {hyps : List BForm} (b : FregeDerivBuilder hyps) (φ : BForm) where
  builder : FregeDerivBuilder hyps
  idx : Nat
  len_ge : b.steps.length ≤ builder.steps.length
  pres : ∀ (k : Nat) (hk : k < b.steps.length),
    (builder.steps[k]'(Nat.lt_of_lt_of_le hk len_ge)).formula = (b.steps[k]'hk).formula
  idx_lt : idx < builder.steps.length
  idx_eq : (builder.steps[idx]'idx_lt).formula = φ

private def FregeDerivBuilder.pushHyp {hyps : List BForm} (b : FregeDerivBuilder hyps)
    (φ : BForm) (hφ : φ ∈ hyps) : BuilderOut b φ := by
  let b' := b.snoc (.hyp φ) (by simp [DAGFregeDerivStep.isValid, hφ])
  refine ⟨b', b.steps.length, by simp [b', FregeDerivBuilder.snoc],
    fun k hk => congrArg DAGFregeDerivStep.formula (List.getElem_append_left hk),
    by simp [b', FregeDerivBuilder.snoc], ?_⟩
  simp [b', FregeDerivBuilder.snoc, DAGFregeDerivStep.formula]

private def FregeDerivBuilder.pushMP {hyps : List BForm} (b : FregeDerivBuilder hyps)
    (i j : Nat) (φ ψ : BForm)
    (hi : i < b.steps.length) (hj : j < b.steps.length)
    (hfi : (b.steps[i]'hi).formula = .imp φ ψ) (hfj : (b.steps[j]'hj).formula = φ) :
    BuilderOut b ψ := by
  have hval : (DAGFregeDerivStep.mp i j ψ).isValid hyps
      (b.steps.map DAGFregeDerivStep.formula) = true := by
    dsimp only [DAGFregeDerivStep.isValid]
    let fs := b.steps.map DAGFregeDerivStep.formula
    have hgi : fs[i]? = some (.imp φ ψ) := by
      rw [List.getElem?_eq_getElem (by dsimp only [fs]; rw [List.length_map]; exact hi)]
      simp [fs, hfi]
    have hgj : fs[j]? = some φ := by
      rw [List.getElem?_eq_getElem (by dsimp only [fs]; rw [List.length_map]; exact hj)]
      simp [fs, hfj]
    change (match fs[i]?, fs[j]? with
      | some (.imp ant c), some ant' => decide (ant = ant' ∧ c = ψ)
      | _, _ => false) = true
    rw [hgi, hgj]
    simp
  let b' := b.snoc (.mp i j ψ) hval
  refine ⟨b', b.steps.length, by simp [b', FregeDerivBuilder.snoc],
    fun k hk => congrArg DAGFregeDerivStep.formula (List.getElem_append_left hk),
    by simp [b', FregeDerivBuilder.snoc], ?_⟩
  simp [b', FregeDerivBuilder.snoc, DAGFregeDerivStep.formula]

private def FregeDerivBuilder.pushTree {hyps : List BForm} {φ : BForm}
    (t : TreeFregeProof φ) (b : FregeDerivBuilder hyps) : BuilderOut b φ :=
  match t with
  | .ax a => by
      let b' := b.snoc (.ax a) rfl
      refine ⟨b', b.steps.length, by simp [b', FregeDerivBuilder.snoc],
        fun k hk => congrArg DAGFregeDerivStep.formula (List.getElem_append_left hk),
        by simp [b', FregeDerivBuilder.snoc], ?_⟩
      simp [b', FregeDerivBuilder.snoc, DAGFregeDerivStep.formula]
  | .mp p₁ p₂ => by
      let r1 := FregeDerivBuilder.pushTree p₁ b
      let r2 := FregeDerivBuilder.pushTree p₂ r1.builder
      have hi1 : r1.idx < r2.builder.steps.length := Nat.lt_of_lt_of_le r1.idx_lt r2.len_ge
      have hfi1 : (r2.builder.steps[r1.idx]'hi1).formula = .imp _ _ :=
        (r2.pres r1.idx r1.idx_lt).trans r1.idx_eq
      let r3 := r2.builder.pushMP r1.idx r2.idx _ _ hi1 r2.idx_lt hfi1 r2.idx_eq
      refine ⟨r3.builder, r3.idx, le_trans r1.len_ge (le_trans r2.len_ge r3.len_ge),
        fun k hk => ?_, r3.idx_lt, r3.idx_eq⟩
      have hk1 : k < r1.builder.steps.length := Nat.lt_of_lt_of_le hk r1.len_ge
      have hk2 : k < r2.builder.steps.length := Nat.lt_of_lt_of_le hk1 r2.len_ge
      exact (r3.pres k hk2).trans ((r2.pres k hk1).trans (r1.pres k hk))

-- State tracking compiled clauses `cs` inside a `FregeDerivBuilder`.
private structure ClauseCompileState {n : Nat} (hyps : List BForm) (cs : List (Clause n)) where
  builder : FregeDerivBuilder hyps
  idxs : List Nat
  len_eq : idxs.length = cs.length
  idx_lt : ∀ (j : Nat) (hj : j < cs.length), idxs[j]'(len_eq ▸ hj) < builder.steps.length
  idx_eq : ∀ (j : Nat) (hj : j < cs.length),
    (builder.steps[idxs[j]'(len_eq ▸ hj)]'(idx_lt j hj)).formula = clauseToBalBForm (cs[j]'hj)

/-- **Choice-Free Compiler from General `DAGResProof` to `DAGFregeDeriv`
(`dagRes_to_dagFregeDeriv`):**
compiles every DAG Resolution refutation of `cnf` into a valid `DAGFregeDeriv` deriving `.bot`
from `cnf.map clauseToBalBForm`. -/
def dagRes_to_dagFregeDeriv {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    DAGFregeDeriv (cnf.map clauseToBalBForm) .bot := by
  let hyps := cnf.map clauseToBalBForm
  have hbuild : ∀ (prev : List (Clause n)) (ss : List (DAGResStep n))
      (st : ClauseCompileState hyps prev),
      dagStepsValid cnf prev ss = true →
      ClauseCompileState hyps (prev ++ ss.map DAGResStep.clause) := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        intro st _
        simpa only [List.map_nil, List.append_nil] using st
    | cons step ss ih =>
        intro st hval
        simp only [dagStepsValid, Bool.and_eq_true] at hval
        obtain ⟨hst, hss⟩ := hval
        let b := st.builder
        let out : BuilderOut b (clauseToBalBForm step.clause) := by
          cases step with
          | axiomClause c =>
              dsimp only [DAGResStep.isValid] at hst
              exact b.pushHyp (clauseToBalBForm c) (List.mem_map.mpr ⟨c, of_decide_eq_true hst, rfl⟩)
          | weaken i c =>
              dsimp only [DAGResStep.isValid] at hst
              cases hi : prev[i]? with
              | none => rw [hi] at hst; cases hst
              | some c₀ =>
                  rw [hi] at hst
                  have hilt : i < prev.length := by
                    by_contra hge
                    rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi; cases hi
                  have hc₀eq : prev[i]'hilt = c₀ := by
                    rw [List.getElem?_eq_getElem hilt] at hi; exact Option.some.inj hi
                  have hsub : ∀ l ∈ c₀, l ∈ c := fun l hl =>
                    of_decide_eq_true (List.all_eq_true.mp hst l hl)
                  have hbi := st.idx_lt i hilt
                  have hfi := st.idx_eq i hilt
                  rw [hc₀eq] at hfi
                  let r1 := FregeDerivBuilder.pushTree (tfClauseWeaken c₀ c hsub) b
                  have hbi1 : st.idxs[i]'(st.len_eq ▸ hilt) < r1.builder.steps.length :=
                    Nat.lt_of_lt_of_le hbi r1.len_ge
                  have hfi1 : (r1.builder.steps[st.idxs[i]'(st.len_eq ▸ hilt)]'hbi1).formula =
                      clauseToBalBForm c₀ := (r1.pres _ hbi).trans hfi
                  let r2 := r1.builder.pushMP r1.idx (st.idxs[i]'(st.len_eq ▸ hilt)) _ _
                    r1.idx_lt hbi1 r1.idx_eq hfi1
                  refine ⟨r2.builder, r2.idx, le_trans r1.len_ge r2.len_ge, fun k hk => ?_,
                    r2.idx_lt, r2.idx_eq⟩
                  exact (r2.pres k (Nat.lt_of_lt_of_le hk r1.len_ge)).trans (r1.pres k hk)
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hst
              cases hL? : prev[iL]? with
              | none => rw [hL?] at hst; cases hst
              | some cL =>
                  cases hR? : prev[iR]? with
                  | none => rw [hL?, hR?] at hst; cases hst
                  | some cR =>
                      rw [hL?, hR?] at hst
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                        Bool.or_eq_true] at hst
                      have hiL : iL < prev.length := by
                        by_contra hge
                        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hL?; cases hL?
                      have hiR : iR < prev.length := by
                        by_contra hge
                        rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hR?; cases hR?
                      have hcLeq : prev[iL]'hiL = cL := by
                        rw [List.getElem?_eq_getElem hiL] at hL?; exact Option.some.inj hL?
                      have hcReq : prev[iR]'hiR = cR := by
                        rw [List.getElem?_eq_getElem hiR] at hR?; exact Option.some.inj hR?
                      have hbL := st.idx_lt iL hiL
                      have hfL := st.idx_eq iL hiL
                      have hbR := st.idx_lt iR hiR
                      have hfR := st.idx_eq iR hiR
                      rw [hcLeq] at hfL; rw [hcReq] at hfR
                      let r1 := FregeDerivBuilder.pushTree
                        (tfClauseResolve v cL cR c hst.1.2 hst.2) b
                      have hbL1 : st.idxs[iL]'(st.len_eq ▸ hiL) < r1.builder.steps.length :=
                        Nat.lt_of_lt_of_le hbL r1.len_ge
                      have hfL1 : (r1.builder.steps[st.idxs[iL]'(st.len_eq ▸ hiL)]'hbL1).formula =
                          clauseToBalBForm cL := (r1.pres _ hbL).trans hfL
                      let r2 := r1.builder.pushMP r1.idx (st.idxs[iL]'(st.len_eq ▸ hiL)) _ _
                        r1.idx_lt hbL1 r1.idx_eq hfL1
                      have hbR1 : st.idxs[iR]'(st.len_eq ▸ hiR) < r1.builder.steps.length :=
                        Nat.lt_of_lt_of_le hbR r1.len_ge
                      have hbR2 : st.idxs[iR]'(st.len_eq ▸ hiR) < r2.builder.steps.length :=
                        Nat.lt_of_lt_of_le hbR1 r2.len_ge
                      have hfR2 : (r2.builder.steps[st.idxs[iR]'(st.len_eq ▸ hiR)]'hbR2).formula =
                          clauseToBalBForm cR :=
                        (r2.pres _ hbR1).trans ((r1.pres _ hbR).trans hfR)
                      let r3 := r2.builder.pushMP r2.idx (st.idxs[iR]'(st.len_eq ▸ hiR)) _ _
                        r2.idx_lt hbR2 r2.idx_eq hfR2
                      refine ⟨r3.builder, r3.idx, le_trans r1.len_ge (le_trans r2.len_ge r3.len_ge),
                        fun k hk => ?_, r3.idx_lt, r3.idx_eq⟩
                      have hk1 : k < r1.builder.steps.length := Nat.lt_of_lt_of_le hk r1.len_ge
                      have hk2 : k < r2.builder.steps.length := Nat.lt_of_lt_of_le hk1 r2.len_ge
                      exact (r3.pres k hk2).trans ((r2.pres k hk1).trans (r1.pres k hk))
        let newIdxs := st.idxs ++ [out.idx]
        let newClauses := prev ++ [step.clause]
        have hnewLen : newIdxs.length = newClauses.length := by
          simp [newIdxs, newClauses, st.len_eq]
        have hnewLt : ∀ (j : Nat) (hj : j < newClauses.length),
            newIdxs[j]'(hnewLen ▸ hj) < out.builder.steps.length := by
          intro j hj
          have hj' : j < prev.length + 1 := by simpa [newClauses] using hj
          by_cases hlt : j < prev.length
          · have hidx_eq : newIdxs[j]'(hnewLen ▸ hj) = st.idxs[j]'(st.len_eq ▸ hlt) :=
              List.getElem_append_left (st.len_eq ▸ hlt)
            rw [hidx_eq]
            exact Nat.lt_of_lt_of_le (st.idx_lt j hlt) out.len_ge
          · have hjeq : j = prev.length := by omega
            subst hjeq
            have hidx_eq : newIdxs[prev.length]'(hnewLen ▸ hj) = out.idx := by
              simp [newIdxs, st.len_eq]
            rw [hidx_eq]; exact out.idx_lt
        have hnewEq : ∀ (j : Nat) (hj : j < newClauses.length),
            (out.builder.steps[newIdxs[j]'(hnewLen ▸ hj)]'(hnewLt j hj)).formula =
              clauseToBalBForm (newClauses[j]'hj) := by
          intro j hj
          have hj' : j < prev.length + 1 := by simpa [newClauses] using hj
          by_cases hlt : j < prev.length
          · have hidx_eq : newIdxs[j]'(hnewLen ▸ hj) = st.idxs[j]'(st.len_eq ▸ hlt) :=
              List.getElem_append_left (st.len_eq ▸ hlt)
            have hcl_eq : newClauses[j]'hj = prev[j]'hlt := List.getElem_append_left hlt
            simp only [hidx_eq, hcl_eq]
            exact (out.pres _ (st.idx_lt j hlt)).trans (st.idx_eq j hlt)
          · have hjeq : j = prev.length := by omega
            subst hjeq
            have hidx_eq : newIdxs[prev.length]'(hnewLen ▸ hj) = out.idx := by
              simp [newIdxs, st.len_eq]
            have hcl_eq : newClauses[prev.length]'hj = step.clause := by
              simp [newClauses]
            simp only [hidx_eq, hcl_eq]
            exact out.idx_eq
        let st' : ClauseCompileState hyps (prev ++ [step.clause]) :=
          ⟨out.builder, newIdxs, hnewLen, hnewLt, hnewEq⟩
        have hlist_eq : (prev ++ [step.clause]) ++ ss.map DAGResStep.clause =
            prev ++ (step :: ss).map DAGResStep.clause := by simp
        exact hlist_eq ▸ ih (prev ++ [step.clause]) st' hss
  let initState : ClauseCompileState (n := n) hyps [] :=
    ⟨FregeDerivBuilder.empty hyps, [], rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  let built := hbuild [] π.steps initState π.valid
  have hpos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  let outClauses := [] ++ π.steps.map DAGResStep.clause
  have hlast_idx : π.steps.length - 1 < outClauses.length := by
    dsimp only [outClauses]; simp; omega
  have hbot_lt := built.idx_lt (π.steps.length - 1) hlast_idx
  have hbot_eq := built.idx_eq (π.steps.length - 1) hlast_idx
  have hlast_clause : outClauses[π.steps.length - 1]'hlast_idx = [] := by
    dsimp only [outClauses]
    simp only [List.nil_append, List.getElem_map]
    rw [← List.getLast_eq_getElem π.nonempty, π.last_nil]
  rw [hlast_clause] at hbot_eq
  let botIdx := built.idxs[π.steps.length - 1]'(built.len_eq ▸ hlast_idx)
  have hbot_eq' : (built.builder.steps[botIdx]'hbot_lt).formula = .bot := by
    dsimp only [clauseToBalBForm] at hbot_eq
    simpa only [List.map_nil, balOr.eq_def] using hbot_eq
  let rId := FregeDerivBuilder.pushTree (tfId .bot) built.builder
  have hbot_lt1 : botIdx < rId.builder.steps.length := Nat.lt_of_lt_of_le hbot_lt rId.len_ge
  have hbot_eq1 : (rId.builder.steps[botIdx]'hbot_lt1).formula = .bot :=
    (rId.pres botIdx hbot_lt).trans hbot_eq'
  let rFin := rId.builder.pushMP rId.idx botIdx .bot .bot rId.idx_lt hbot_lt1 rId.idx_eq hbot_eq1
  have hne : rFin.builder.steps ≠ [] := by
    intro h0
    have hlt := rFin.idx_lt
    rw [h0] at hlt
    exact Nat.not_lt_zero _ hlt
  have hlast_eq : (rFin.builder.steps.getLast hne).formula = .bot := by
    have hstep : rFin.builder.steps = rId.builder.steps ++ [.mp rId.idx botIdx .bot] := rfl
    simp only [hstep, List.getLast_append_singleton, DAGFregeDerivStep.formula]
  exact ⟨rFin.builder.steps, hne, rFin.builder.valid, hlast_eq⟩

/-- **Choice-Free Compiler from Simultaneous-Erasure `ABSRWResProof` to `DAGFregeDeriv`
(`absrwRes_to_dagFregeDeriv`):**
compiles any `ABSRWResProof cnf` directly into a `DAGFregeDeriv (cnf.map clauseToBalBForm) .bot`. -/
def absrwRes_to_dagFregeDeriv {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    DAGFregeDeriv (cnf.map clauseToBalBForm) .bot := by
  let hyps := cnf.map clauseToBalBForm
  have hbuild : ∀ (cfg : List (Clause n)) (ss : List (ABSRWResStep n))
      (st : ClauseCompileState hyps cfg),
      absrwResValid cnf cfg ss →
      ClauseCompileState hyps (absrwResRun cfg ss) := by
    intro cfg ss
    induction ss generalizing cfg with
    | nil => intro st _; exact st
    | cons step ss ih =>
        intro st ⟨hst, hss⟩
        let b := st.builder
        let hkeep_state : ∀ (keep : List Nat) (hk : ∀ k ∈ keep, k < cfg.length)
            (b' : FregeDerivBuilder hyps) (hle : b.steps.length ≤ b'.steps.length)
            (hpres : ∀ k (hk' : k < b.steps.length),
              (b'.steps[k]'(Nat.lt_of_lt_of_le hk' hle)).formula = (b.steps[k]'hk').formula),
            ClauseCompileState hyps (keep.map (fun k => cfg.getD k [])) := by
          intro keep hk b' hle hpres
          let ki := keep.map (fun k => st.idxs.getD k 0)
          let kc := keep.map (fun k => cfg.getD k [])
          have hklen : ki.length = kc.length := by simp [ki, kc]
          have hklt : ∀ (j : Nat) (hj : j < kc.length),
              ki[j]'(hklen ▸ hj) < b'.steps.length := by
            intro j hj
            have hj' : j < keep.length := by simpa [kc] using hj
            have hkj : keep[j]'hj' < cfg.length := hk (keep[j]'hj') (List.getElem_mem hj')
            have hgi : ki[j]'(hklen ▸ hj) = st.idxs[keep[j]'hj']'(st.len_eq ▸ hkj) := by
              dsimp only [ki]; rw [List.getElem_map]
              exact bbGetD_eq_getElem st.idxs (st.len_eq ▸ hkj) 0
            rw [hgi]
            exact Nat.lt_of_lt_of_le (st.idx_lt (keep[j]'hj') hkj) hle
          have hkeq : ∀ (j : Nat) (hj : j < kc.length),
              (b'.steps[ki[j]'(hklen ▸ hj)]'(hklt j hj)).formula = clauseToBalBForm (kc[j]'hj) := by
            intro j hj
            have hj' : j < keep.length := by simpa [kc] using hj
            have hkj : keep[j]'hj' < cfg.length := hk (keep[j]'hj') (List.getElem_mem hj')
            have hgi : ki[j]'(hklen ▸ hj) = st.idxs[keep[j]'hj']'(st.len_eq ▸ hkj) := by
              dsimp only [ki]; rw [List.getElem_map]
              exact bbGetD_eq_getElem st.idxs (st.len_eq ▸ hkj) 0
            have hgc : kc[j]'hj = cfg[keep[j]'hj']'hkj := by
              dsimp only [kc]; rw [List.getElem_map]
              exact bbGetD_eq_getElem cfg hkj []
            simp only [hgi, hgc]
            exact (hpres _ (st.idx_lt (keep[j]'hj') hkj)).trans (st.idx_eq (keep[j]'hj') hkj)
          exact ⟨b', ki, hklen, hklt, hkeq⟩
        have happend_out : ∀ (keep : List Nat) (c : Clause n)
            (hk : ∀ k ∈ keep, k < cfg.length) (out : BuilderOut b (clauseToBalBForm c)),
            ClauseCompileState hyps (keep.map (fun k => cfg.getD k []) ++ [c]) := by
          intro keep c hk out
          let ks := hkeep_state keep hk out.builder out.len_ge out.pres
          let kc := keep.map (fun k => cfg.getD k [])
          let newIdxs := ks.idxs ++ [out.idx]
          let newClauses := kc ++ [c]
          have hlen : newIdxs.length = newClauses.length := by
            simp [newIdxs, newClauses, ks.len_eq, kc]
          have hkslen : ks.idxs.length = kc.length := ks.len_eq
          have hltF : ∀ (j : Nat) (hj : j < newClauses.length),
              newIdxs[j]'(hlen ▸ hj) < out.builder.steps.length := by
            intro j hj
            have hj' : j < kc.length + 1 := by simpa [newClauses] using hj
            by_cases hlt : j < kc.length
            · have h1 : newIdxs[j]'(hlen ▸ hj) = ks.idxs[j]'(hkslen ▸ hlt) :=
                List.getElem_append_left (hkslen ▸ hlt)
              rw [h1]; exact ks.idx_lt j hlt
            · have hjeq : j = kc.length := by omega
              subst hjeq
              have h1 : newIdxs[kc.length]'(hlen ▸ hj) = out.idx := by
                dsimp only [newIdxs]
                simp [hkslen.symm]
              rw [h1]; exact out.idx_lt
          have heqF : ∀ (j : Nat) (hj : j < newClauses.length),
              (out.builder.steps[newIdxs[j]'(hlen ▸ hj)]'(hltF j hj)).formula =
                clauseToBalBForm (newClauses[j]'hj) := by
            intro j hj
            have hj' : j < kc.length + 1 := by simpa [newClauses] using hj
            by_cases hlt : j < kc.length
            · have h1 : newIdxs[j]'(hlen ▸ hj) = ks.idxs[j]'(hkslen ▸ hlt) :=
                List.getElem_append_left (hkslen ▸ hlt)
              have h2 : newClauses[j]'hj = kc[j]'hlt := List.getElem_append_left hlt
              simp only [h1, h2]; exact ks.idx_eq j hlt
            · have hjeq : j = kc.length := by omega
              subst hjeq
              have h1 : newIdxs[kc.length]'(hlen ▸ hj) = out.idx := by
                dsimp only [newIdxs]
                simp [hkslen.symm]
              have h2 : newClauses[kc.length]'hj = c := by
                simp [newClauses]
              simp only [h1, h2]; exact out.idx_eq
          exact ⟨out.builder, newIdxs, hlen, hltF, heqF⟩
        cases step with
        | erase keep =>
            exact ih _ (hkeep_state keep hst.2 b (le_refl _) (fun _ _ => rfl)) hss
        | download c keep =>
            let out := b.pushHyp (clauseToBalBForm c) (List.mem_map.mpr ⟨c, hst.1, rfl⟩)
            exact ih _ (happend_out keep c hst.2.2 out) hss
        | weaken i c keep =>
            have hi : i < cfg.length := by obtain ⟨hi, _⟩ := hst; exact hi
            have hsub : ∀ l ∈ cfg[i]'hi, l ∈ c := by obtain ⟨_, hsub, _⟩ := hst; exact hsub
            have hk : ∀ k ∈ keep, k < cfg.length := by obtain ⟨_, _, _, hk⟩ := hst; exact hk
            have hbi := st.idx_lt i hi
            have hfi := st.idx_eq i hi
            let r1 := FregeDerivBuilder.pushTree (tfClauseWeaken (cfg[i]'hi) c hsub) b
            have hbi1 : st.idxs[i]'(st.len_eq ▸ hi) < r1.builder.steps.length :=
              Nat.lt_of_lt_of_le hbi r1.len_ge
            have hfi1 : (r1.builder.steps[st.idxs[i]'(st.len_eq ▸ hi)]'hbi1).formula =
                clauseToBalBForm (cfg[i]'hi) := (r1.pres _ hbi).trans hfi
            let r2 := r1.builder.pushMP r1.idx (st.idxs[i]'(st.len_eq ▸ hi)) _ _
              r1.idx_lt hbi1 r1.idx_eq hfi1
            let out : BuilderOut b (clauseToBalBForm c) :=
              ⟨r2.builder, r2.idx, le_trans r1.len_ge r2.len_ge,
                fun k hk' => (r2.pres k (Nat.lt_of_lt_of_le hk' r1.len_ge)).trans (r1.pres k hk'),
                r2.idx_lt, r2.idx_eq⟩
            exact ih _ (happend_out keep c hk out) hss
        | resolve v iL iR keep =>
            have hL : iL < cfg.length := by obtain ⟨hL, _⟩ := hst; exact hL
            have hR : iR < cfg.length := by obtain ⟨_, hR, _⟩ := hst; exact hR
            have hk : ∀ k ∈ keep, k < cfg.length := by
              obtain ⟨_, _, _, _, _, hk⟩ := hst; exact hk
            have hbL := st.idx_lt iL hL
            have hfL := st.idx_eq iL hL
            have hbR := st.idx_lt iR hR
            have hfR := st.idx_eq iR hR
            let cL := cfg[iL]'hL
            let cR := cfg[iR]'hR
            let resC := exactResolvent (cfg.getD iL []) (cfg.getD iR []) v
            have hres_eq : resC = exactResolvent cL cR v := by
              dsimp only [resC, cL, cR]
              rw [bbGetD_eq_getElem cfg hL [], bbGetD_eq_getElem cfg hR []]
            have hLsub : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ resC := fun l hl => by
              rw [hres_eq]
              by_cases heq : l = ⟨v, true⟩
              · exact Or.inl heq
              · exact Or.inr ((mem_exactResolvent cL cR v l).mpr (Or.inl ⟨hl, heq⟩))
            have hRsub : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ resC := fun l hl => by
              rw [hres_eq]
              by_cases heq : l = ⟨v, false⟩
              · exact Or.inl heq
              · exact Or.inr ((mem_exactResolvent cL cR v l).mpr (Or.inr ⟨hl, heq⟩))
            let r1 := FregeDerivBuilder.pushTree (tfClauseResolve v cL cR resC hLsub hRsub) b
            have hbL1 : st.idxs[iL]'(st.len_eq ▸ hL) < r1.builder.steps.length :=
              Nat.lt_of_lt_of_le hbL r1.len_ge
            have hfL1 : (r1.builder.steps[st.idxs[iL]'(st.len_eq ▸ hL)]'hbL1).formula =
                clauseToBalBForm cL := (r1.pres _ hbL).trans hfL
            let r2 := r1.builder.pushMP r1.idx (st.idxs[iL]'(st.len_eq ▸ hL)) _ _
              r1.idx_lt hbL1 r1.idx_eq hfL1
            have hbR1 : st.idxs[iR]'(st.len_eq ▸ hR) < r1.builder.steps.length :=
              Nat.lt_of_lt_of_le hbR r1.len_ge
            have hbR2 : st.idxs[iR]'(st.len_eq ▸ hR) < r2.builder.steps.length :=
              Nat.lt_of_lt_of_le hbR1 r2.len_ge
            have hfR2 : (r2.builder.steps[st.idxs[iR]'(st.len_eq ▸ hR)]'hbR2).formula =
                clauseToBalBForm cR := (r2.pres _ hbR1).trans ((r1.pres _ hbR).trans hfR)
            let r3 := r2.builder.pushMP r2.idx (st.idxs[iR]'(st.len_eq ▸ hR)) _ _
              r2.idx_lt hbR2 r2.idx_eq hfR2
            let out : BuilderOut b (clauseToBalBForm resC) :=
              ⟨r3.builder, r3.idx, le_trans r1.len_ge (le_trans r2.len_ge r3.len_ge),
                fun k hk' =>
                  (r3.pres k (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hk' r1.len_ge) r2.len_ge)).trans
                    ((r2.pres k (Nat.lt_of_lt_of_le hk' r1.len_ge)).trans (r1.pres k hk')),
                r3.idx_lt, r3.idx_eq⟩
            exact ih _ (happend_out keep resC hk out) hss
  let initState : ClauseCompileState (n := n) hyps [] :=
    ⟨FregeDerivBuilder.empty hyps, [], rfl, fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  let built := hbuild [] π.steps initState π.valid
  let finCfg := absrwResRun [] π.steps
  let idxNil := finCfg.findIdx (fun c => decide (c = []))
  have hnil_lt : idxNil < finCfg.length :=
    List.findIdx_lt_length.mpr ⟨[], π.derives_nil, decide_eq_true rfl⟩
  have hnil_eq : finCfg[idxNil]'hnil_lt = [] :=
    of_decide_eq_true (List.findIdx_getElem (w := hnil_lt))
  have hbot_lt := built.idx_lt idxNil hnil_lt
  have hbot_eq := built.idx_eq idxNil hnil_lt
  rw [hnil_eq] at hbot_eq
  let botIdx := built.idxs[idxNil]'(built.len_eq ▸ hnil_lt)
  have hbot_eq' : (built.builder.steps[botIdx]'hbot_lt).formula = .bot := by
    dsimp only [clauseToBalBForm] at hbot_eq
    simpa only [List.map_nil, balOr.eq_def] using hbot_eq
  let rId := FregeDerivBuilder.pushTree (tfId .bot) built.builder
  have hbot_lt1 : botIdx < rId.builder.steps.length := Nat.lt_of_lt_of_le hbot_lt rId.len_ge
  have hbot_eq1 : (rId.builder.steps[botIdx]'hbot_lt1).formula = .bot :=
    (rId.pres botIdx hbot_lt).trans hbot_eq'
  let rFin := rId.builder.pushMP rId.idx botIdx .bot .bot rId.idx_lt hbot_lt1 rId.idx_eq hbot_eq1
  have hne : rFin.builder.steps ≠ [] := by
    intro h0
    have hlt := rFin.idx_lt
    rw [h0] at hlt
    exact Nat.not_lt_zero _ hlt
  have hlast_eq : (rFin.builder.steps.getLast hne).formula = .bot := by
    have hstep : rFin.builder.steps = rId.builder.steps ++ [.mp rId.idx botIdx .bot] := rfl
    simp only [hstep, List.getLast_append_singleton, DAGFregeDerivStep.formula]
  exact ⟨rFin.builder.steps, hne, rFin.builder.valid, hlast_eq⟩

/-- **Constant (`≤ 5`) Frege Line-Space Simulation of General `DAGResProof`
(`dagRes_to_const_space_frege`, ABSRW 2002):**
every `DAGResProof cnf` compiles (`100%` choice-free) to a `FregeCNFRefutation cnf` with
`fregeLineSpace b ≤ 5` (and `slotFormulaSpace ≤ 5`). -/
def dagRes_to_const_space_frege {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    { b : FregeCNFRefutation cnf // fregeLineSpace b ≤ 5 ∧ b.slotFormulaSpace ≤ 5 } :=
  let sim := frege_constant_formula_space_simulation (dagRes_to_dagFregeDeriv π)
  ⟨sim.1, sim.2.1, sim.2.2.1⟩

/-- **Constant (`≤ 5`) Frege Line-Space Simulation of `ABSRWResProof`
(`absrwRes_to_const_space_frege`, ABSRW 2002):**
every simultaneous-erasure `ABSRWResProof cnf` compiles (`100%` choice-free) to a
`FregeCNFRefutation cnf` with `fregeLineSpace b ≤ 5`. -/
def absrwRes_to_const_space_frege {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf) :
    { b : FregeCNFRefutation cnf // fregeLineSpace b ≤ 5 ∧ b.slotFormulaSpace ≤ 5 } :=
  let sim := frege_constant_formula_space_simulation (absrwRes_to_dagFregeDeriv π)
  ⟨sim.1, sim.2.1, sim.2.2.1⟩

/-- **Universal Constant (`≤ 5`) Frege Line-Space Refutability of Every Unsatisfiable CNF
(`every_unsat_cnf_const_space_frege`, ABSRW 2002 Theorem 5.1):**
every unsatisfiable `cnf : CNF n` admits a `FregeCNFRefutation cnf` with `fregeLineSpace b ≤ 5`
(choice-free!). -/
def every_unsat_cnf_const_space_frege {n : Nat} {cnf : CNF n} (huns : cnf.Unsatisfiable) :
    { b : FregeCNFRefutation cnf // fregeLineSpace b ≤ 5 ∧ b.slotFormulaSpace ≤ 5 } :=
  absrwRes_to_const_space_frege (absrwRes_universal_clauseSpace_ub huns).1

/-- **Tree-Like Frege Logarithmic Line-Space Upper Bound (`treeFrege_log_space_ub`,
Esteban–Torán 2003 / ABSRW 2002):**
every size-`S` `TreeFregeProof φ` compiles (`100%` choice-free) to a `FregeBlackboardDeriv [] φ`
with `formulaSpace ≤ slotFormulaSpace ≤ Nat.log2 π.treeSize + 2`. -/
def treeFrege_log_space_ub {φ : BForm} (π : TreeFregeProof φ) :
    { b : FregeBlackboardDeriv [] φ //
      b.formulaSpace ≤ Nat.log2 π.treeSize + 2 ∧
      b.slotFormulaSpace ≤ Nat.log2 π.treeSize + 2 ∧
      b.stepTime ≤ 2 * π.treeSize } :=
  let s := treeFrege_space_le_log_size π
  ⟨s.1, le_trans s.2.1 s.2.2.2.1, s.2.2.2.1, s.2.2.2.2⟩

/-- **Bounded-Depth `AC⁰_d → AC⁰_{d+1}` Constant (`≤ 5`) Formula-Space Collapse
(`ac0Frege_depth_bump_const_space_ub`):**
every depth-`d` `AC0FregeBlackboardDeriv d cnf` collapses (`100%` choice-free) to a depth-`(d + 1)`
`AC0FregeBlackboardDeriv (d + 1) cnf` with `formulaSpace ≤ slotFormulaSpace ≤ 5`. -/
def ac0Frege_depth_bump_const_space_ub {n d : Nat} {cnf : CNF n}
    (π : AC0FregeBlackboardDeriv d cnf) :
    { b : AC0FregeBlackboardDeriv (d + 1) cnf //
      b.formulaSpace ≤ 5 ∧ b.slotFormulaSpace ≤ 5 } :=
  let s := ac0Frege_depth_bump_constant_formula_space π
  ⟨s.1, s.2.1, s.2.2.1⟩

/-! ### Master Cross-System Space Separations (`O(1)` Frege vs. `Ω(n)` / `Ω(√m)` / `2 ^ n` Res, `PCR`, `PC`) -/

/-- **Cross-System Space Separation on `PHP^{n+1}_n`
(`frege_vs_res_and_pc_pcr_php_separation`, ABSRW 2002):**
on `phpCNF n`:
- **Frege:** `∃ b : FregeCNFRefutation (phpCNF n), fregeLineSpace b ≤ 5` (`O(1)`).
- **Resolution:** `n + 1 ≤ π.clauseSpace` (matching `≤ n + 2` upper bound).
- **`PCR_F` (all fields `F`):** `(n + 2) / 4 < pcrMonomialSpace π` (matching `≤ n + 9` upper bound).
- **`PC_F` (all fields `F`, no twin variables):** `2 ^ n ≤ pcMonomialSpace π` on `phpCNF n`, and
  `n + 1 ≤ pcPolyMonomialSpace π` on algebraic `phpPolySystem F n`. -/
theorem frege_vs_res_and_pc_pcr_php_separation (n : Nat) :
    (∃ b : FregeCNFRefutation (phpCNF n), fregeLineSpace b ≤ 5) ∧
    (∀ π : ABSRWResProof (phpCNF n), n + 1 ≤ π.clauseSpace) ∧
    (∃ π : ABSRWResProof (phpCNF n), π.clauseSpace ≤ n + 2) ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (phpCNF n)),
      (n + 2) / 4 < pcrMonomialSpace π) ∧
    (∀ (F : Type) [Field F], ∃ π : PCRSpaceProof F (phpCNF n), pcrMonomialSpace π ≤ n + 9) ∧
    (∀ (F : Type) [Field F] (π : PCSpaceProof F (phpCNF n)), 2 ^ n ≤ pcMonomialSpace π) ∧
    (∀ (F : Type) [Field F] (π : PCPolySpaceProof F (phpPolySystem F n)),
      n + 1 ≤ pcPolyMonomialSpace π) := by
  obtain ⟨πr, hπr⟩ := absrw_php_clauseSpace_ub n
  let bf := absrwRes_to_const_space_frege πr
  refine ⟨⟨bf.1, bf.2.1⟩, (absrw_php_clauseSpace_lb n).1, ⟨πr, hπr⟩,
    fun F _ => bg_pcr_php_monomial_space_lb n,
    fun F _ => (pc_vs_pcr_phpCNF_separation F n).2.2,
    fun F _ => (pc_vs_pcr_phpCNF_separation F n).1,
    fun F _ => pc_poly_php_monomial_space_lb F n⟩

/-- **Cross-System Space Separation on Explicit `10`-CNF Expander `GraphPHP`
(`frege_vs_res_and_pc_pcr_expander_graphPHP_separation`, ABSRW 2002):**
for `n ≥ 320000`, `graphPHPCNF (explicitExpanderBipartiteGraph n)` has width `≤ 10` (so every
clause has `O(1)` monomials even in `PC_F`), yet:
- **Frege:** `fregeLineSpace ≤ 5` (`O(1)`).
- **Resolution:** `(n / 320000) / 2 < π.clauseSpace + 7` (`Ω(n)`).
- **`PCR_F` (all fields `F`):** `(n / 320000) / 2 < pcrMonomialSpace π` (`Ω(n)`).
- **`PC_F` (all fields `F`):** `(n / 320000) / 2 < pcMonomialSpace π + 8204` (`Ω(n)`). -/
theorem frege_vs_res_and_pc_pcr_expander_graphPHP_separation {n : Nat} (hn : 320000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    (graphPHPCNF G).Unsatisfiable ∧
    cnfWidth (graphPHPCNF G) ≤ 10 ∧
    (∃ b : FregeCNFRefutation (graphPHPCNF G), fregeLineSpace b ≤ 5) ∧
    (∀ π : ABSRWResProof (graphPHPCNF G), (n / 320000) / 2 < π.clauseSpace + 7) ∧
    (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
      (n / 320000) / 2 < pcrMonomialSpace π) ∧
    (∀ (F : Type) [Field F] (π : PCSpaceProof F (graphPHPCNF G)),
      (n / 320000) / 2 < pcMonomialSpace π + 8204) := by
  intro G
  have hres := absrw_explicit_expander_graphPHP_clauseSpace_lb hn
  have hpc := absrw_explicit_expander_graphPHP_pc_pcr_lb hn
  let bf := every_unsat_cnf_const_space_frege hres.1
  exact ⟨hres.1, hres.2.1, ⟨bf.1, bf.2.1⟩, hres.2.2.1, hpc.2.2.1, hpc.2.2.2⟩

/-- **Cross-System Space Separation on Explicit `3`-CNF Expander Tseitin
(`frege_vs_res_and_pc_pcr_expander_tseitin_separation`, ABSRW 2002):**
for `m ≥ 1208`, `expanderTseitin3CNF` has width `≤ 3`, admits `O(1)` (`≤ 5`) Frege line space and
degree-`≤ 3` linear-size `PCR` refutations over `ZMod 2`, while requiring `Ω(m)` Resolution clause
space and `Ω(√m)` monomial space in both `PCR_F` and `PC_F` over every field `[Field F]`. -/
theorem frege_vs_res_and_pc_pcr_expander_tseitin_separation (m : Nat) (hm : 1208 ≤ m) :
    let A := PNP.ABSRWGenerator.explicitExpanderMat m
    let hwt := PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (by omega)
    ∃ b : Fin (2 * m) → Bool,
      (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
      cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
      (∃ bf : FregeCNFRefutation (expanderTseitin3CNF A hwt b), fregeLineSpace bf ≤ 5) ∧
      (∀ π : ABSRWResProof (expanderTseitin3CNF A hwt b), m / 4832 - 4 ≤ π.clauseSpace) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
        m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
      (∀ (F : Type) [Field F] (π : PCSpaceProof F (expanderTseitin3CNF A hwt b)),
        m / 4832 < 2 * (pcMonomialSpace π + 76) * (pcMonomialSpace π + 77) + 4) := by
  intro A hwt
  obtain ⟨b', huns', hw', _, _, hpcr_lb', hres'⟩ :=
    tseitin_pcr_f2_poly_size_yet_superconst_space m hm
  have hlen' : ∀ c ∈ expanderTseitin3CNF A hwt b', c.length ≤ 3 :=
    expanderTseitin3CNF_clause_len_le_3 A hwt b'
  let bf' := every_unsat_cnf_const_space_frege huns'
  refine ⟨b', huns', hw', ⟨bf'.1, bf'.2.1⟩, fun π => ?_, fun F _ π => (hpcr_lb' F π).1,
    fun F _ π => ?_⟩
  · let rs := absrwRes_to_resSpace π
    have h1 := (hres'.1 rs.1).1
    have h2 := rs.2
    omega
  · obtain ⟨pcr, hpcr⟩ := pcSpace_to_pcrSpace_of_width
      (fun c hc => le_trans (clausePosCount_le_length c) (hlen' c hc)) π
    have hlb := (hpcr_lb' F pcr).1
    have h1 : pcrMonomialSpace pcr ≤ pcMonomialSpace π + 76 := by omega
    have h2 : pcrMonomialSpace pcr + 1 ≤ pcMonomialSpace π + 77 := by omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h1) h2
    omega

end PNP.ABSRWPCMonomialSpaceAndFregeSpace

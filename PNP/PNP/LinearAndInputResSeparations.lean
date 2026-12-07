/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SubResolutionHierarchyCore
import PNP.OrderedResVsTreeResIncomparability
import PNP.PebblingDAGAndBWCore
import PNP.AsymmetricProverDelayerCore

/-!
# Linear Resolution and Input Resolution Separations

This module develops Linear Resolution (`LinearResProof`, `linearResSystem`), establishes its
simulation relationships with Input, Unit, Tree-like, and General DAG Resolution, proves the
exponential separation between Tree-like and Linear Resolution, and characterizes the Horn
completeness versus 2-SAT incompleteness dichotomy of Unit and Input Resolution:

1. **Linear Resolution Calculus (`LinearResStep`, `LinearResProof`, `linearResSystem`):**
   Every step resolves the immediately preceding clause (`prev.getLast?`) either against an input
   clause (`inputResolve`) or against an earlier derived clause (`ancestorResolve`). Proves
   choice-free soundness (`linearRes_sound`, `linearRes_sound_unSatWord`) and polynomial embedding
   into general DAG Resolution (`linearRes_to_dagRes`, `dagRes_p_simulates_linearRes`).
2. **DFS Linearization (`TreeRes ≤_p LinearRes`):**
   Compiles every `TreeResProof cnf` via its `DPLLTree` refutation into a `LinearResProof cnf`
   of size `≤ 2 * t.tree.leaves ≤ 2 * t.tree.size` (`treeRes_to_linearRes`,
   `linearRes_p_simulates_treeRes`), yielding `linearRes_complete`,
   `linearRes_p_simulates_inputRes`, and `linearRes_p_simulates_unitRes`.
3. **Exponential Separation `TreeRes ⊊_p LinearRes` (Buresh-Oppenheim–Pitassi, *JSL* 2007):**
   Formalizes the 2-OR pyramid pebbling contradiction augmented with source-reset clauses
   (`linSepCNF h`), proving an explicit `O(h ^ 2)` `LinearResProof` and an unconditional
   `2 ^ (h - 1)` `TreeRes` lower bound via `FracAsymDelayer` and Cook's ray-intersection bound.
4. **Horn Completeness vs. 2-SAT Incompleteness (Chang, *J. ACM* 1970; Goerdt, *SIAM J. Comput.* 1993):**
   Proves polynomial refutational completeness of `UnitRes` and `InputRes` on unsatisfiable Horn
   CNFs (`horn_unsat_iff_unitRes`, `horn_unsat_iff_inputRes`), exhibits `fourClause2CNF` as an
   unsatisfiable 2-CNF lacking unit/input refutations (`unitRes_incomplete_2sat`,
   `inputRes_incomplete_2sat`), and establishes strict dominance `InputRes ⊊_p TreeRes`,
   `InputRes ⊊_p OrderedRes`, and `InputRes ⊊_p LinearRes`.
-/

namespace PNP.LinearAndInputResSeparations

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize hiding negLit
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem exp_dominates_poly cnfSize_le
  cnfSize_append)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.SubResolutionHierarchyCore
open PNP.OrderedResVsTreeResIncomparability
open PNP.AsymmetricProverDelayerCore (PosFrac FracAsymDelayer fracAsymDelayer_treeRes_lower_bound)

/-! ## Section 1: Linear Resolution (`LinearRes`) Calculus, Soundness, and `LinearRes ≤_p DAGRes` -/

/-- A step in a Linear Resolution derivation over `n` variables. -/
inductive LinearResStep (n : Nat) where
  -- Initial input axiom clause (permitted only as step `0`).
  | axiomClause (c : Clause n) : LinearResStep n
  -- Resolve the immediately preceding clause against an input clause `cIn ∈ cnf`.
  | inputResolve (v : Fin n) (cIn : Clause n) (leftIsPrev : Bool) (c : Clause n) :
      LinearResStep n
  -- Resolve the immediately preceding clause against an ancestor clause `prev[jAnc]`.
  | ancestorResolve (v : Fin n) (jAnc : Nat) (leftIsPrev : Bool) (c : Clause n) :
      LinearResStep n
  deriving DecidableEq, Repr

/-- The clause produced by a `LinearResStep`. -/
def LinearResStep.clause {n : Nat} : LinearResStep n → Clause n
  | .axiomClause c => c
  | .inputResolve _ _ _ c => c
  | .ancestorResolve _ _ _ c => c

/-- Local validity of a `LinearResStep` given history `prev` (for `prev = []`, only
`.axiomClause c` with `c ∈ cnf` is valid). -/
def LinearResStep.isValid {n : Nat} (cnf : CNF n) (prev : List (Clause n)) :
    LinearResStep n → Bool
  | .axiomClause c => prev.isEmpty && decide (c ∈ cnf)
  | .inputResolve v cIn leftIsPrev c =>
      match prev.getLast? with
      | none => false
      | some cPrev =>
          decide (cIn ∈ cnf) &&
          if leftIsPrev then exactResValid cPrev cIn v c else exactResValid cIn cPrev v c
  | .ancestorResolve v jAnc leftIsPrev c =>
      match prev.getLast?, prev[jAnc]? with
      | some cPrev, some cAnc =>
          if leftIsPrev then exactResValid cPrev cAnc v c else exactResValid cAnc cPrev v c
      | _, _ => false

/-- Check validity of a sequence of `LinearResStep`s. -/
def linearStepsValid {n : Nat} (cnf : CNF n) : List (Clause n) → List (LinearResStep n) → Bool
  | _, [] => true
  | prev, s :: ss => s.isValid cnf prev && linearStepsValid cnf (prev ++ [s.clause]) ss

/-- Concatenation law for `linearStepsValid`. -/
theorem linearStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s1 s2 : List (LinearResStep n)) :
    linearStepsValid cnf prev (s1 ++ s2) =
      (linearStepsValid cnf prev s1 &&
        linearStepsValid cnf (prev ++ s1.map LinearResStep.clause) s2) := by
  induction s1 generalizing prev with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, linearStepsValid, Bool.true_and]
  | cons s ss ih =>
      simp only [List.cons_append, linearStepsValid, List.map_cons, ih, Bool.and_assoc]
      congr 2
      simp only [List.append_assoc, List.singleton_append]

/-- Bundled Linear Resolution refutation of `cnf` deriving `[]` at its final step. -/
structure LinearResProof {n : Nat} (cnf : CNF n) where
  -- Sequence of linear resolution steps starting with an axiom clause and ending at `[]`.
  steps : List (LinearResStep n)
  -- Verification that every step in `steps` is locally valid relative to preceding clauses.
  valid : linearStepsValid cnf [] steps = true
  -- Non-emptiness so the final step is well-defined.
  nonempty : steps ≠ []
  -- Final derived clause is the empty contradiction `[]`.
  last_nil : (steps.getLast nonempty).clause = []

/-- Proof size (`π.steps.length`) of a `LinearResProof`. -/
def LinearResProof.size {n : Nat} {cnf : CNF n} (π : LinearResProof cnf) : Nat :=
  π.steps.length

private theorem linearStepsValid_eval_true {n : Nat} (cnf : CNF n) (a : Assignment n)
    (ha : CNF.eval cnf a = true) :
    ∀ (prev : List (Clause n)) (ss : List (LinearResStep n)),
      (∀ c ∈ prev, Clause.eval c a = true) →
      linearStepsValid cnf prev ss = true →
      ∀ c ∈ prev ++ ss.map LinearResStep.clause, Clause.eval c a = true
  | prev, [], hp, _, c, hc => by
      simp only [List.map_nil, List.append_nil] at hc
      exact hp c hc
  | prev, s :: ss, hp, hv, c, hc => by
      simp only [linearStepsValid, Bool.and_eq_true] at hv
      have hs : Clause.eval s.clause a = true := by
        cases s with
        | axiomClause cl =>
            simp only [LinearResStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact (CNF.eval_eq_true_iff cnf a).mp ha cl hv.1.2
        | inputResolve v cIn leftIsPrev cl =>
            dsimp only [LinearResStep.isValid] at hv
            rcases hlast : prev.getLast? with _ | cPrev
            · simp [hlast] at hv
            · simp only [hlast, Bool.and_eq_true, decide_eq_true_eq] at hv
              have hP : Clause.eval cPrev a = true := hp cPrev (List.mem_of_getLast? hlast)
              have hI : Clause.eval cIn a = true := (CNF.eval_eq_true_iff cnf a).mp ha cIn hv.1.1
              cases leftIsPrev
              · simp only [Bool.false_eq_true, ↓reduceIte] at hv
                exact exactResValid_eval_true hv.1.2 hI hP
              · simp only [↓reduceIte] at hv
                exact exactResValid_eval_true hv.1.2 hP hI
        | ancestorResolve v jAnc leftIsPrev cl =>
            dsimp only [LinearResStep.isValid] at hv
            rcases hlast : prev.getLast? with _ | cPrev <;>
              rcases hanc : prev[jAnc]? with _ | cAnc
            · simp [hlast] at hv
            · simp [hlast] at hv
            · simp [hlast, hanc] at hv
            · simp only [hlast, hanc] at hv
              have hP : Clause.eval cPrev a = true := hp cPrev (List.mem_of_getLast? hlast)
              have hA : Clause.eval cAnc a = true := hp cAnc (List.mem_of_getElem? hanc)
              cases leftIsPrev
              · simp only [Bool.false_eq_true, ↓reduceIte] at hv
                exact exactResValid_eval_true hv.1 hA hP
              · simp only [↓reduceIte] at hv
                exact exactResValid_eval_true hv.1 hP hA
      have hp1 : ∀ cl ∈ prev ++ [s.clause], Clause.eval cl a = true := fun cl hcl => by
        rcases List.mem_append.mp hcl with h | h
        · exact hp cl h
        · simp only [List.mem_singleton] at h; exact h ▸ hs
      have ih := linearStepsValid_eval_true cnf a ha (prev ++ [s.clause]) ss hp1 hv.2 c
      have hc' : c ∈ (prev ++ [s.clause]) ++ ss.map LinearResStep.clause := by
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using hc
      exact ih hc'

/-- Choice-free soundness of `LinearResProof`. -/
theorem linearRes_sound {n : Nat} {cnf : CNF n} (π : LinearResProof cnf) : cnf.Unsatisfiable := by
  intro a
  by_contra htrue
  have ha : CNF.eval cnf a = true := Bool.eq_true_of_not_eq_false htrue
  have hall := linearStepsValid_eval_true cnf a ha [] π.steps (fun _ h => nomatch h) π.valid
  have hmem : (π.steps.getLast π.nonempty).clause ∈ [] ++ π.steps.map LinearResStep.clause := by
    rw [List.nil_append]
    exact List.mem_map_of_mem (List.getLast_mem π.nonempty)
  have hev := hall _ hmem
  rw [π.last_nil, Clause.eval_nil] at hev
  cases hev

/-- Word-level soundness of `LinearResProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem linearRes_sound_unSatWord {n : Nat} {cnf : CNF n} (π : LinearResProof cnf) :
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (CNF.toFormula cnf)) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (linearRes_sound π)

/-- Linear Resolution packaged as a `CNFProofSystem`. -/
def linearResSystem : CNFProofSystem where
  Proof cnf := LinearResProof cnf
  size π := π.size
  sound π := linearRes_sound π

private def linearStepsToDAGWithMap {n : Nat} (idxMap : List Nat) (dagLen : Nat) :
    List (LinearResStep n) → List (DAGResStep n)
  | [] => []
  | .axiomClause c :: ss =>
      .axiomClause c :: linearStepsToDAGWithMap (idxMap ++ [dagLen]) (dagLen + 1) ss
  | .inputResolve v cIn lp c :: ss =>
      let jPrev := idxMap.getD (idxMap.length - 1) 0
      let jIn := dagLen
      let s1 := DAGResStep.axiomClause cIn
      let s2 := if lp then DAGResStep.resolve v jPrev jIn c
                else DAGResStep.resolve v jIn jPrev c
      s1 :: s2 :: linearStepsToDAGWithMap (idxMap ++ [dagLen + 1]) (dagLen + 2) ss
  | .ancestorResolve v jAnc lp c :: ss =>
      let jPrev := idxMap.getD (idxMap.length - 1) 0
      let jA := idxMap.getD jAnc 0
      let s := if lp then DAGResStep.resolve v jPrev jA c
               else DAGResStep.resolve v jA jPrev c
      s :: linearStepsToDAGWithMap (idxMap ++ [dagLen]) (dagLen + 1) ss

private theorem linearStepsToDAGWithMap_spec {n : Nat} (cnf : CNF n) :
    ∀ (ss : List (LinearResStep n)) (prev : List (Clause n)) (prevD : List (Clause n))
      (idxMap : List Nat),
      idxMap.length = prev.length →
      (∀ i < prev.length, idxMap.getD i 0 < prevD.length ∧
        prevD.getD (idxMap.getD i 0) [] = prev.getD i []) →
      linearStepsValid cnf prev ss = true →
      let ds := linearStepsToDAGWithMap idxMap prevD.length ss
      dagStepsValid cnf prevD ds = true ∧
      ds.length ≤ 2 * ss.length ∧
      (∀ hne : ss ≠ [], ∃ hneD : ds ≠ [],
        (ds.getLast hneD).clause = (ss.getLast hne).clause) := by
  intro ss
  induction ss with
  | nil =>
      intro prev prevD idxMap _ _ _
      exact ⟨rfl, Nat.zero_le _, fun h => absurd rfl h⟩
  | cons s ss ih =>
      intro prev prevD idxMap hlen hinv hv
      simp only [linearStepsValid, Bool.and_eq_true] at hv
      obtain ⟨hsVal, hrest⟩ := hv
      cases s with
      | axiomClause c =>
          dsimp only [LinearResStep.isValid] at hsVal
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hsVal
          dsimp only [linearStepsToDAGWithMap]
          have hd0 : (DAGResStep.axiomClause c).isValid cnf prevD = true := decide_eq_true hsVal.2
          have hlen1 : (idxMap ++ [prevD.length]).length = (prev ++ [c]).length := by simp [hlen]
          have hinv1 : ∀ i < (prev ++ [c]).length,
              (idxMap ++ [prevD.length]).getD i 0 < (prevD ++ [c]).length ∧
              (prevD ++ [c]).getD ((idxMap ++ [prevD.length]).getD i 0) [] =
                (prev ++ [c]).getD i [] := by
            intro i hi
            simp only [List.length_append, List.length_singleton] at hi ⊢
            by_cases hlt : i < prev.length
            · rw [getD_append_left' idxMap [prevD.length] 0 (hlen ▸ hlt),
                getD_append_left' prev [c] [] hlt]
              obtain ⟨hltD, heqD⟩ := hinv i hlt
              exact ⟨by omega, by rw [getD_append_left' prevD [c] [] hltD]; exact heqD⟩
            · have heq : i = prev.length := by omega
              subst heq
              rw [← hlen, getD_append_self idxMap [prevD.length], hlen, getD_append_self prev [c]]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
              have hgd : (prevD ++ [c]).getD prevD.length [] = c :=
                getD_append_self prevD [c] []
              exact ⟨by omega, hgd⟩
          have ih_rest :=
            ih (prev ++ [c]) (prevD ++ [c]) (idxMap ++ [prevD.length]) hlen1 hinv1 hrest
          simp only [List.length_append, List.length_singleton] at ih_rest
          refine ⟨?_, ?_, ?_⟩
          · simp only [dagStepsValid, hd0, DAGResStep.clause, Bool.true_and]
            exact ih_rest.1
          · simp only [List.length_cons] at *; omega
          · intro hne
            refine ⟨by simp, ?_⟩
            cases ss with
            | nil =>
                simp only [linearStepsToDAGWithMap, List.getLast_singleton, DAGResStep.clause,
                  LinearResStep.clause]
            | cons s2 ss2 =>
                obtain ⟨hneD, hlast⟩ := ih_rest.2.2 (by simp)
                rw [List.getLast_cons (by simp [hneD]), List.getLast_cons (by simp)]
                exact hlast
      | inputResolve v cIn lp c =>
          dsimp only [LinearResStep.isValid] at hsVal
          rcases hprev_last : prev.getLast? with _ | cPrev
          · simp [hprev_last] at hsVal
          · simp only [hprev_last, Bool.and_eq_true, decide_eq_true_eq] at hsVal
            obtain ⟨hprev_ne, hcPrev_last⟩ := getLast?_eq_some_iff_getLast hprev_last
            have hpos : 0 < prev.length := List.length_pos_of_ne_nil hprev_ne
            have hcPrev_idx : prev.getD (prev.length - 1) [] = cPrev := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some, ← List.getLast_eq_getElem hprev_ne]
              exact hcPrev_last
            let jPrev := idxMap.getD (idxMap.length - 1) 0
            obtain ⟨hjPrev_lt, hjPrev_eq⟩ := hinv (prev.length - 1) (by omega)
            have hjPrev_lt' : jPrev < prevD.length := by dsimp only [jPrev]; rw [hlen]; exact hjPrev_lt
            have hjPrev_eq' : prevD.getD jPrev [] = cPrev := by
              dsimp only [jPrev]
              rw [hlen]
              exact hjPrev_eq.trans hcPrev_idx
            let s1 := DAGResStep.axiomClause cIn
            let s2 := if lp then DAGResStep.resolve v jPrev prevD.length c
                      else DAGResStep.resolve v prevD.length jPrev c
            have hd1 : s1.isValid cnf prevD = true := decide_eq_true hsVal.1
            have hd2 : s2.isValid cnf (prevD ++ [cIn]) = true := by
              have hsub : (prevD ++ [cIn]).getD jPrev [] = cPrev := by
                rw [getD_append_left' prevD [cIn] [] hjPrev_lt']; exact hjPrev_eq'
              have hsubIn : (prevD ++ [cIn]).getD prevD.length [] = cIn :=
                getD_append_self prevD [cIn] []
              cases lp
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsVal ⊢
                exact exactResValid_to_dagStep cnf (prevD ++ [cIn]) v prevD.length jPrev c
                  (by simp) (by simp; omega) (by rw [hsubIn, hsub]; exact hsVal.2)
              · simp only [↓reduceIte] at hsVal ⊢
                exact exactResValid_to_dagStep cnf (prevD ++ [cIn]) v jPrev prevD.length c
                  (by simp; omega) (by simp) (by rw [hsubIn, hsub]; exact hsVal.2)
            have hlen1 : (idxMap ++ [prevD.length + 1]).length = (prev ++ [c]).length := by
              simp [hlen]
            have hinv1 : ∀ i < (prev ++ [c]).length,
                (idxMap ++ [prevD.length + 1]).getD i 0 < (prevD ++ [cIn, c]).length ∧
                (prevD ++ [cIn, c]).getD ((idxMap ++ [prevD.length + 1]).getD i 0) [] =
                  (prev ++ [c]).getD i [] := by
              intro i hi
              simp only [List.length_append, List.length_cons, List.length_nil] at hi ⊢
              by_cases hlt : i < prev.length
              · rw [getD_append_left' idxMap [prevD.length + 1] 0 (hlen ▸ hlt),
                  getD_append_left' prev [c] [] hlt]
                obtain ⟨hltD, heqD⟩ := hinv i hlt
                exact ⟨by omega, by rw [getD_append_left' prevD [cIn, c] [] hltD]; exact heqD⟩
              · have heq : i = prev.length := by omega
                subst heq
                rw [← hlen, getD_append_self idxMap [prevD.length + 1], hlen,
                  getD_append_self prev [c]]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
                refine ⟨by omega, ?_⟩
                rw [List.getElem?_append_right (by omega)]
                have : prevD.length + 1 - prevD.length = 1 := by omega
                rw [this]
                rfl
            have ih_rest := ih (prev ++ [c]) (prevD ++ [cIn, c])
              (idxMap ++ [prevD.length + 1]) hlen1 hinv1 hrest
            have hs1_cl : s1.clause = cIn := rfl
            have hs2_cl : s2.clause = c := by cases lp <;> rfl
            have hlen_d : (prevD ++ [cIn, c]).length = prevD.length + 2 := by simp
            dsimp only [linearStepsToDAGWithMap]
            change dagStepsValid cnf prevD
              (s1 :: s2 :: linearStepsToDAGWithMap
                (idxMap ++ [prevD.length + 1]) (prevD.length + 2) ss) = true ∧ _
            refine ⟨?_, ?_, ?_⟩
            · simp only [dagStepsValid, hd1, hs1_cl, hd2, hs2_cl, Bool.true_and]
              have hval' := ih_rest.1
              rw [hlen_d] at hval'
              have h_assoc : prevD ++ [cIn] ++ [c] = prevD ++ [cIn, c] := by simp
              rwa [h_assoc]
            · simp only [List.length_cons]
              have := ih_rest.2.1
              rw [hlen_d] at this
              omega
            · intro _
              refine ⟨by simp, ?_⟩
              cases ss with
              | nil =>
                  cases lp <;> simp [linearStepsToDAGWithMap, DAGResStep.clause, LinearResStep.clause]
              | cons s' ss' =>
                  have hne_d' := ih_rest.2.2 (by simp)
                  rw [hlen_d] at hne_d'
                  obtain ⟨hneD, hlast⟩ := hne_d'
                  rw [List.getLast_cons (List.cons_ne_nil _ _),
                    List.getLast_cons (List.cons_ne_nil _ _),
                    List.getLast_cons hneD]
                  exact hlast
      | ancestorResolve v jAnc lp c =>
          dsimp only [LinearResStep.isValid] at hsVal
          rcases hprev_last : prev.getLast? with _ | cPrev <;>
            rcases hanc : prev[jAnc]? with _ | cAnc
          · simp [hprev_last] at hsVal
          · simp [hprev_last] at hsVal
          · simp [hprev_last, hanc] at hsVal
          · simp only [hprev_last, hanc] at hsVal
            obtain ⟨hprev_ne, hcPrev_last⟩ := getLast?_eq_some_iff_getLast hprev_last
            have hpos : 0 < prev.length := List.length_pos_of_ne_nil hprev_ne
            have hcPrev_idx : prev.getD (prev.length - 1) [] = cPrev := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
                Option.getD_some, ← List.getLast_eq_getElem hprev_ne]
              exact hcPrev_last
            have hjAnc_lt : jAnc < prev.length := (List.getElem?_eq_some_iff.mp hanc).1
            have hcAnc_idx : prev.getD jAnc [] = cAnc := by
              rw [List.getD_eq_getElem?_getD, hanc, Option.getD_some]
            let jPrev := idxMap.getD (idxMap.length - 1) 0
            let jA := idxMap.getD jAnc 0
            obtain ⟨hjPrev_lt, hjPrev_eq⟩ := hinv (prev.length - 1) (by omega)
            have hjPrev_lt' : jPrev < prevD.length := by dsimp only [jPrev]; rw [hlen]; exact hjPrev_lt
            obtain ⟨hjA_lt, hjA_eq⟩ := hinv jAnc hjAnc_lt
            have hjPrev_eq' : prevD.getD jPrev [] = cPrev := by
              dsimp only [jPrev]; rw [hlen]; exact hjPrev_eq.trans hcPrev_idx
            have hjA_eq' : prevD.getD jA [] = cAnc := by
              dsimp only [jA]; exact hjA_eq.trans hcAnc_idx
            let sD := if lp then DAGResStep.resolve v jPrev jA c
                      else DAGResStep.resolve v jA jPrev c
            have hd : sD.isValid cnf prevD = true := by
              cases lp
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsVal ⊢
                exact exactResValid_to_dagStep cnf prevD v jA jPrev c hjA_lt hjPrev_lt'
                  (by rw [hjA_eq', hjPrev_eq']; exact hsVal)
              · simp only [↓reduceIte] at hsVal ⊢
                exact exactResValid_to_dagStep cnf prevD v jPrev jA c hjPrev_lt' hjA_lt
                  (by rw [hjPrev_eq', hjA_eq']; exact hsVal)
            have hlen1 : (idxMap ++ [prevD.length]).length = (prev ++ [c]).length := by simp [hlen]
            have hinv1 : ∀ i < (prev ++ [c]).length,
                (idxMap ++ [prevD.length]).getD i 0 < (prevD ++ [c]).length ∧
                (prevD ++ [c]).getD ((idxMap ++ [prevD.length]).getD i 0) [] =
                  (prev ++ [c]).getD i [] := by
              intro i hi
              simp only [List.length_append, List.length_singleton] at hi ⊢
              by_cases hlt : i < prev.length
              · rw [getD_append_left' idxMap [prevD.length] 0 (hlen ▸ hlt),
                  getD_append_left' prev [c] [] hlt]
                obtain ⟨hltD, heqD⟩ := hinv i hlt
                exact ⟨by omega, by rw [getD_append_left' prevD [c] [] hltD]; exact heqD⟩
              · have heq : i = prev.length := by omega
                subst heq
                rw [← hlen, getD_append_self idxMap [prevD.length], hlen, getD_append_self prev [c]]
                simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some]
                have hgd : (prevD ++ [c]).getD prevD.length [] = c :=
                  getD_append_self prevD [c] []
                exact ⟨by omega, hgd⟩
            have ih_rest :=
              ih (prev ++ [c]) (prevD ++ [c]) (idxMap ++ [prevD.length]) hlen1 hinv1 hrest
            have hsD_cl : sD.clause = c := by cases lp <;> rfl
            have hlen_d : (prevD ++ [c]).length = prevD.length + 1 := by simp
            dsimp only [linearStepsToDAGWithMap]
            change dagStepsValid cnf prevD
              (sD :: linearStepsToDAGWithMap
                (idxMap ++ [prevD.length]) (prevD.length + 1) ss) = true ∧ _
            refine ⟨?_, ?_, ?_⟩
            · simp only [dagStepsValid, hd, hsD_cl, Bool.true_and]
              have hval' := ih_rest.1
              rw [hlen_d] at hval'
              exact hval'
            · simp only [List.length_cons]
              have := ih_rest.2.1
              rw [hlen_d] at this
              omega
            · intro _
              refine ⟨by simp, ?_⟩
              cases ss with
              | nil =>
                  cases lp <;> simp [linearStepsToDAGWithMap, DAGResStep.clause, LinearResStep.clause]
              | cons s' ss' =>
                  have hne_d' := ih_rest.2.2 (by simp)
                  rw [hlen_d] at hne_d'
                  obtain ⟨hneD, hlast⟩ := hne_d'
                  rw [List.getLast_cons (List.cons_ne_nil _ _),
                    List.getLast_cons hneD]
                  exact hlast

/-- Embed any `LinearResProof cnf` into `DAGResProof cnf` of size at most `2 * π.size`. -/
theorem linearRes_to_dagRes {n : Nat} {cnf : CNF n} (π : LinearResProof cnf) :
    ∃ δ : DAGResProof cnf, δ.size ≤ 2 * π.size := by
  have hspec := linearStepsToDAGWithMap_spec cnf π.steps [] [] [] rfl
    (fun _ h => by simp at h) π.valid
  dsimp only [List.length_nil] at hspec
  obtain ⟨hvD, hlenD, hlastFn⟩ := hspec
  obtain ⟨hneD, hlastD⟩ := hlastFn π.nonempty
  refine ⟨⟨linearStepsToDAGWithMap [] 0 π.steps, hvD, hneD, by rw [hlastD, π.last_nil]⟩, hlenD⟩

/-- General DAG Resolution polynomially simulates Linear Resolution (`≤ 2 * S`). -/
theorem dagRes_p_simulates_linearRes : PSimulates dagResSystem linearResSystem := by
  refine ⟨2, 1, fun {n cnf} π => ?_⟩
  obtain ⟨δ, hsz⟩ := linearRes_to_dagRes π
  refine ⟨δ, ?_⟩
  show δ.size ≤ 2 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  omega

/-! ## Section 2: `TreeRes ≤_p LinearRes` (`≤ 2 * t.tree.leaves`) via DFS Linearization -/

private def linearizeDPLLWith {n : Nat} (baseLen : Nat) (D : Clause n) (p : Lit n) :
    DPLLTree n → PartialAssign n → List (LinearResStep n) × Clause n
  | .falsified c, _ =>
      let out := if p.sign then exactResolvent D c p.var else exactResolvent c D p.var
      ([.inputResolve p.var c p.sign out], out)
  | .branch v l r, ρ =>
      let t0 := dpllToTreeRes l (assignSet ρ v false)
      let t1 := dpllToTreeRes r (assignSet ρ v true)
      if !decide (⟨v, true⟩ ∈ t0.rootClause) then
        linearizeDPLLWith baseLen D p l (assignSet ρ v false)
      else if !decide (⟨v, false⟩ ∈ t1.rootClause) then
        linearizeDPLLWith baseLen D p r (assignSet ρ v true)
      else if decide (negLit p ∈ t1.rootClause) then
        let res1 := linearizeDPLLWith baseLen D p r (assignSet ρ v true)
        if !decide (⟨v, false⟩ ∈ res1.2) then
          res1
        else
          let base1 := baseLen + res1.1.length
          let res2 := linearizeDPLLWith base1 res1.2 ⟨v, false⟩ l (assignSet ρ v false)
          if decide (negLit p ∈ res2.2) then
            let E3 :=
              if p.sign then exactResolvent D res2.2 p.var else exactResolvent res2.2 D p.var
            let stepAnc := LinearResStep.ancestorResolve p.var (baseLen - 1) (!p.sign) E3
            (res1.1 ++ res2.1 ++ [stepAnc], E3)
          else
            (res1.1 ++ res2.1, res2.2)
      else
        let res0 := linearizeDPLLWith baseLen D p l (assignSet ρ v false)
        if !decide (⟨v, true⟩ ∈ res0.2) then
          res0
        else
          let base0 := baseLen + res0.1.length
          let res2 := linearizeDPLLWith base0 res0.2 ⟨v, true⟩ r (assignSet ρ v true)
          (res0.1 ++ res2.1, res2.2)

private def linearizeDPLLPure {n : Nat} :
    DPLLTree n → PartialAssign n → List (LinearResStep n) × Clause n
  | .falsified c, _ => ([.axiomClause c], c)
  | .branch v l r, ρ =>
      let t0 := dpllToTreeRes l (assignSet ρ v false)
      let t1 := dpllToTreeRes r (assignSet ρ v true)
      if !decide (⟨v, true⟩ ∈ t0.rootClause) then
        linearizeDPLLPure l (assignSet ρ v false)
      else if !decide (⟨v, false⟩ ∈ t1.rootClause) then
        linearizeDPLLPure r (assignSet ρ v true)
      else
        let res1 := linearizeDPLLPure r (assignSet ρ v true)
        if !decide (⟨v, false⟩ ∈ res1.2) then
          res1
        else
          let res0 := linearizeDPLLWith res1.1.length res1.2 ⟨v, false⟩ l (assignSet ρ v false)
          (res1.1 ++ res0.1, res0.2)

private theorem lit_falsified_of_clause_falsifiedBy {n : Nat} {ρ : PartialAssign n}
    {c : Clause n} {lt : Lit n} (hf : Clause.falsifiedBy ρ c = true) (hmem : lt ∈ c) :
    ρ lt.var = some (!lt.sign) := by
  simp only [Clause.falsifiedBy, List.all_eq_true] at hf
  have := hf lt hmem
  cases h : ρ lt.var with
  | none => simp [Lit.falsifiedBy, h] at this
  | some b =>
      simp only [Lit.falsifiedBy, h, beq_iff_eq] at this
      rw [this]

private theorem linearizeDPLLWith_spec {n : Nat} (cnf : CNF n) :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n) (prev : List (Clause n)) (D : Clause n) (p : Lit n),
      d.isValid cnf ρ = true →
      prev ≠ [] →
      prev.getLast? = some D →
      p ∈ D →
      negLit p ∉ D →
      ρ p.var = some p.sign →
      (∀ q ∈ D, q ≠ p → ρ q.var = some (!q.sign)) →
      negLit p ∈ (dpllToTreeRes d ρ).rootClause →
      let res := linearizeDPLLWith prev.length D p d ρ
      res.1 ≠ [] ∧
      linearStepsValid cnf prev res.1 = true ∧
      (prev ++ res.1.map LinearResStep.clause).getLast? = some res.2 ∧
      res.1.length ≤ 2 * (dpllToTreeRes d ρ).leaves - 1 ∧
      (∀ lt ∈ res.2, ρ lt.var = some (!lt.sign)) ∧
      (∀ lt ∈ res.2, (lt ≠ p ∧ lt ∈ D) ∨ (lt ≠ negLit p ∧ lt ∈ (dpllToTreeRes d ρ).rootClause)) := by
  intro d
  induction d with
  | falsified c =>
      intro ρ prev D p hd hne hlast hpD hnpD hpsign hDq hneg
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [dpllToTreeRes, TreeResTree.rootClause, TreeResTree.leaves] at hneg ⊢
      dsimp only [linearizeDPLLWith]
      let out := if p.sign then exactResolvent D c p.var else exactResolvent c D p.var
      have hex :
          (if p.sign then exactResValid D c p.var out else exactResValid c D p.var out) = true := by
        cases hps : p.sign
        · have hp' : p = ⟨p.var, false⟩ := by cases p; simp_all
          have hnp : negLit p = ⟨p.var, true⟩ := by simp [negLit, hps]
          simp only [hps, Bool.false_eq_true, ↓reduceIte, out]
          exact exactResValid_exactResolvent (hnp ▸ hneg) (hp' ▸ hpD)
        · have hp' : p = ⟨p.var, true⟩ := by cases p; simp_all
          have hnp : negLit p = ⟨p.var, false⟩ := by simp [negLit, hps]
          simp only [hps, ↓reduceIte, out]
          exact exactResValid_exactResolvent (hp' ▸ hpD) (hnp ▸ hneg)
      have hstep : (LinearResStep.inputResolve p.var c p.sign out).isValid cnf prev = true := by
        dsimp only [LinearResStep.isValid]
        rw [hlast]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hd.1, hex⟩
      have hmem_out : ∀ lt, lt ∈ out ↔ (lt ≠ p ∧ lt ∈ D) ∨ (lt ≠ negLit p ∧ lt ∈ c) := by
        intro lt
        cases hps : p.sign
        · have hp' : p = ⟨p.var, false⟩ := by cases p; simp only at hps; subst hps; rfl
          have hnp : negLit p = ⟨p.var, true⟩ := by simp [negLit, hps]
          simp only [out, hps, Bool.false_eq_true, ↓reduceIte, mem_exactResolvent]
          rw [hnp, hp']; tauto
        · have hp' : p = ⟨p.var, true⟩ := by cases p; simp only at hps; subst hps; rfl
          have hnp : negLit p = ⟨p.var, false⟩ := by simp [negLit, hps]
          simp only [out, hps, ↓reduceIte, mem_exactResolvent]
          rw [hnp, hp']
      refine ⟨by simp, ?_, ?_, by simp, ?_, fun lt hlt => (hmem_out lt).mp hlt⟩
      · simpa only [linearStepsValid, Bool.and_true] using hstep
      · have hne1 : prev ++ [out] ≠ [] := by simp
        simp only [List.map_singleton, LinearResStep.clause]
        rw [List.getLast?_eq_some_getLast hne1, getLast_append_singleton]
      · intro lt hlt
        rcases (hmem_out lt).mp hlt with ⟨hne, hmD⟩ | ⟨_, hmc⟩
        · exact hDq lt hmD hne
        · exact lit_falsified_of_clause_falsifiedBy hd.2 hmc
  | branch v l r ihL ihR =>
      intro ρ prev D p hd hne hlast hpD hnpD hpsign hDq hneg
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hd
      have hvne_p : p.var ≠ v := fun he => by rw [he, hnone] at hpsign; cases hpsign
      have hvne_D : ∀ q ∈ D, q.var ≠ v := fun q hq => by
        by_cases hqp : q = p
        · exact hqp ▸ hvne_p
        · have := hDq q hq hqp
          intro he; rw [he, hnone] at this; cases this
      have hp_f : (assignSet ρ v false) p.var = some p.sign := by rwa [assignSet_ne ρ hvne_p]
      have hp_t : (assignSet ρ v true) p.var = some p.sign := by rwa [assignSet_ne ρ hvne_p]
      have hDq_f : ∀ q ∈ D, q ≠ p → (assignSet ρ v false) q.var = some (!q.sign) := fun q hq hqp => by
        rw [assignSet_ne ρ (hvne_D q hq)]; exact hDq q hq hqp
      have hDq_t : ∀ q ∈ D, q ≠ p → (assignSet ρ v true) q.var = some (!q.sign) := fun q hq hqp => by
        rw [assignSet_ne ρ (hvne_D q hq)]; exact hDq q hq hqp
      let t0 := dpllToTreeRes l (assignSet ρ v false)
      let t1 := dpllToTreeRes r (assignSet ρ v true)
      have ht0_val := dpllToTreeRes_valid l (assignSet ρ v false) hlv
      have ht1_val := dpllToTreeRes_valid r (assignSet ρ v true) hrv
      have ht0_le : 1 ≤ t0.leaves := t0.one_le_leaves
      have ht1_le : 1 ≤ t1.leaves := t1.one_le_leaves
      have drop_assign : ∀ {lt : Lit n} {b : Bool},
          (assignSet ρ v b) lt.var = some (!lt.sign) → lt.var ≠ v → ρ lt.var = some (!lt.sign) :=
        fun h hf => by rwa [assignSet_ne ρ hf] at h
      by_cases hL : ⟨v, true⟩ ∈ t0.rootClause
      · have hL' : ⟨v, true⟩ ∈ (dpllToTreeRes l (assignSet ρ v false)).rootClause := hL
        by_cases hR : ⟨v, false⟩ ∈ t1.rootClause
        · have hR' : ⟨v, false⟩ ∈ (dpllToTreeRes r (assignSet ρ v true)).rootClause := hR
          have htr_eq : dpllToTreeRes (.branch v l r) ρ =
              .resolve v (t0.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                t1.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))) t0 t1 := by
            dsimp only [dpllToTreeRes]
            simp only [decide_eq_true hL', decide_eq_true hR', Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
            rfl
          have hneg' : negLit p ∈ (t0.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
              t1.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))) := by
            rw [htr_eq] at hneg; exact hneg
          have hleaves_eq : (dpllToTreeRes (.branch v l r) ρ).leaves = t0.leaves + t1.leaves := by
            rw [htr_eq]; rfl
          have hroot_mem : ∀ {lt}, lt ∈ t0.rootClause → lt ≠ ⟨v, true⟩ →
              lt ∈ (dpllToTreeRes (.branch v l r) ρ).rootClause := fun h1 h2 => by
            rw [htr_eq]; simp only [TreeResTree.rootClause, List.mem_append, List.mem_filter,
              decide_eq_true_eq]
            exact Or.inl ⟨h1, h2⟩
          have hroot_mem1 : ∀ {lt}, lt ∈ t1.rootClause → lt ≠ ⟨v, false⟩ →
              lt ∈ (dpllToTreeRes (.branch v l r) ρ).rootClause := fun h1 h2 => by
            rw [htr_eq]; simp only [TreeResTree.rootClause, List.mem_append, List.mem_filter,
              decide_eq_true_eq]
            exact Or.inr ⟨h1, h2⟩
          have hneg_cases : negLit p ∈ t1.rootClause ∨ negLit p ∈ t0.rootClause := by
            simp only [List.mem_append, List.mem_filter] at hneg'
            rcases hneg' with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact Or.inr h1
            · exact Or.inl h2
          by_cases hneg1 : negLit p ∈ t1.rootClause
          · have hneg1' : negLit p ∈ (dpllToTreeRes r (assignSet ρ v true)).rootClause := hneg1
            have ih1 := ihR (assignSet ρ v true) prev D p hrv hne hlast hpD hnpD hp_t hDq_t hneg1
            dsimp only [linearizeDPLLWith]
            simp only [decide_eq_true hL', decide_eq_true hR', Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, decide_eq_true hneg1']
            rcases hres1 : linearizeDPLLWith prev.length D p r (assignSet ρ v true) with ⟨s1, E1⟩
            rw [hres1] at ih1
            dsimp only at ih1 ⊢
            obtain ⟨hne1, hv1, hlast1, hlen1, hf1, hsub1⟩ := ih1
            have hnt1 : ⟨v, true⟩ ∉ E1 := fun hm => by
              have := hf1 ⟨v, true⟩ hm
              rw [assignSet_self] at this
              cases this
            by_cases hvf : ⟨v, false⟩ ∈ E1
            · simp only [decide_eq_true hvf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let prev1 := prev ++ s1.map LinearResStep.clause
              have hprev1_ne : prev1 ≠ [] := by simp [prev1, hne]
              have hprev1_len : prev1.length = prev.length + s1.length := by simp [prev1]
              have hv_f : (assignSet ρ v false) v = some false := assignSet_self ρ v false
              have hDq1 :
                  ∀ q ∈ E1, q ≠ ⟨v, false⟩ → (assignSet ρ v false) q.var = some (!q.sign) := by
                intro q hq hqne
                by_cases hqv : q.var = v
                · exfalso
                  have hq1 := hf1 q hq
                  rw [hqv, assignSet_self] at hq1
                  cases q with | mk qv qs =>
                    simp only at hqv hq1; subst qv
                    cases qs
                    · exact absurd rfl hqne
                    · simp at hq1
                · rw [assignSet_ne ρ hqv]; have h1 := hf1 q hq; rwa [assignSet_ne ρ hqv] at h1
              have hnp1 : negLit (⟨v, false⟩ : Lit n) ∉ E1 := by simpa [negLit] using hnt1
              have ih2 := ihL (assignSet ρ v false) prev1 E1 ⟨v, false⟩ hlv hprev1_ne hlast1 hvf
                hnp1 hv_f hDq1 hL
              rw [← hprev1_len]
              rcases hres2 :
                  linearizeDPLLWith prev1.length E1 ⟨v, false⟩ l (assignSet ρ v false) with
                ⟨s2, E2⟩
              rw [hres2] at ih2
              dsimp only at ih2 ⊢
              obtain ⟨hne2, hv2, hlast2, hlen2, hf2, hsub2⟩ := ih2
              have hne_vt : ∀ lt ∈ E2, lt.var ≠ v := fun lt hlt heqv => by
                have h2f := hf2 lt hlt
                rw [heqv, assignSet_self] at h2f
                cases lt with | mk lv ls =>
                  simp only at heqv h2f; subst lv
                  cases ls
                  · simp at h2f
                  · rcases hsub2 ⟨v, true⟩ hlt with ⟨_, hm1⟩ | ⟨hne_t, _⟩
                    · exact hnt1 hm1
                    · exact absurd rfl hne_t
              have hE2_sub : ∀ lt ∈ E2, (lt ≠ p ∧ lt ∈ D) ∨
                  (lt ≠ negLit p ∧ lt ∈ (dpllToTreeRes (.branch v l r) ρ).rootClause) ∨
                  lt = negLit p := by
                intro lt hlt
                rcases hsub2 lt hlt with ⟨hne_f, hm1⟩ | ⟨hne_t, hm0⟩
                · rcases hsub1 lt hm1 with ⟨hneP, hmD⟩ | ⟨hneNP, hm1'⟩
                  · exact Or.inl ⟨hneP, hmD⟩
                  · exact Or.inr (Or.inl ⟨hneNP, hroot_mem1 hm1' hne_f⟩)
                · by_cases he_np : lt = negLit p
                  · exact Or.inr (Or.inr he_np)
                  · exact Or.inr (Or.inl ⟨he_np, hroot_mem hm0 hne_t⟩)
              have hlen1' : s1.length ≤ 2 * t1.leaves - 1 := hlen1
              have hlen2' : s2.length ≤ 2 * t0.leaves - 1 := hlen2
              by_cases hnp2 : negLit p ∈ E2
              · simp only [decide_eq_true hnp2, ↓reduceIte]
                let E3 :=
                  if p.sign then exactResolvent D E2 p.var else exactResolvent E2 D p.var
                let stepAnc := LinearResStep.ancestorResolve p.var (prev.length - 1) (!p.sign) E3
                have hex3 : (if p.sign then exactResValid D E2 p.var E3
                    else exactResValid E2 D p.var E3) = true := by
                  cases hps : p.sign
                  · have hp' : p = ⟨p.var, false⟩ := by cases p; simp only at hps; subst hps; rfl
                    have hnp : negLit p = ⟨p.var, true⟩ := by simp [negLit, hps]
                    simp only [hps, Bool.false_eq_true, ↓reduceIte, E3]
                    exact exactResValid_exactResolvent (hnp ▸ hnp2) (hp' ▸ hpD)
                  · have hp' : p = ⟨p.var, true⟩ := by cases p; simp only at hps; subst hps; rfl
                    have hnp : negLit p = ⟨p.var, false⟩ := by simp [negLit, hps]
                    simp only [hps, ↓reduceIte, E3]
                    exact exactResValid_exactResolvent (hp' ▸ hpD) (hnp ▸ hnp2)
                let prev2 := prev1 ++ s2.map LinearResStep.clause
                have hprev_pos : 0 < prev.length := List.length_pos_of_ne_nil hne
                have hanc_idx : prev2[prev.length - 1]? = some D := by
                  have hlt_p : prev.length - 1 < prev.length := by omega
                  have hlt_1 : prev.length - 1 < prev1.length := by simp [prev1]; omega
                  dsimp only [prev2, prev1]
                  rw [List.getElem?_append_left hlt_1, List.getElem?_append_left hlt_p,
                    List.getElem?_eq_getElem hlt_p, ← List.getLast_eq_getElem hne]
                  exact getLast?_eq_some_iff_getLast hlast |>.2 |> congrArg some
                have hlast2' : prev2.getLast? = some E2 := by
                  simpa only [prev2, prev1, List.append_assoc, ← List.map_append] using hlast2
                have hs3_val : stepAnc.isValid cnf prev2 = true := by
                  dsimp only [stepAnc, LinearResStep.isValid]
                  rw [hlast2', hanc_idx]
                  cases hps : p.sign
                  · simp only [Bool.not_false, ↓reduceIte]
                    simp only [hps, Bool.false_eq_true, ↓reduceIte] at hex3
                    exact hex3
                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    simp only [hps, ↓reduceIte] at hex3
                    exact hex3
                have hv_all : linearStepsValid cnf prev (s1 ++ s2 ++ [stepAnc]) = true := by
                  rw [linearStepsValid_append, linearStepsValid_append, hv1, Bool.true_and,
                    show prev ++ s1.map LinearResStep.clause = prev1 by rfl, hv2, Bool.true_and]
                  have hprev2 : prev ++ (s1 ++ s2).map LinearResStep.clause = prev2 := by
                    simp [prev2, prev1]
                  rw [hprev2]
                  simp only [linearStepsValid, Bool.and_true]
                  exact hs3_val
                have hE3_mem : ∀ lt, lt ∈ E3 ↔ (lt ≠ p ∧ lt ∈ D) ∨ (lt ≠ negLit p ∧ lt ∈ E2) := by
                  intro lt
                  cases hps : p.sign
                  · have hp' : p = ⟨p.var, false⟩ := by cases p; simp only at hps; subst hps; rfl
                    have hnp : negLit p = ⟨p.var, true⟩ := by simp [negLit, hps]
                    simp only [E3, hps, Bool.false_eq_true, ↓reduceIte, mem_exactResolvent]
                    rw [hnp, hp']; tauto
                  · have hp' : p = ⟨p.var, true⟩ := by cases p; simp only at hps; subst hps; rfl
                    have hnp : negLit p = ⟨p.var, false⟩ := by simp [negLit, hps]
                    simp only [E3, hps, ↓reduceIte, mem_exactResolvent]
                    rw [hnp, hp']
                refine ⟨by simp, hv_all, ?_, ?_, ?_, ?_⟩
                · have hcongr : prev ++ (s1 ++ s2 ++ [stepAnc]).map LinearResStep.clause =
                      prev2 ++ [E3] := by
                    simp [prev2, prev1, stepAnc, LinearResStep.clause]
                  rw [hcongr, List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
                · simp only [List.length_append, List.length_singleton, hleaves_eq]
                  omega
                · intro lt hlt
                  rcases (hE3_mem lt).mp hlt with ⟨hne_p, hmD⟩ | ⟨hne_np, hm2⟩
                  · exact hDq lt hmD hne_p
                  · exact drop_assign (hf2 lt hm2) (hne_vt lt hm2)
                · intro lt hlt
                  rcases (hE3_mem lt).mp hlt with ⟨hne_p, hmD⟩ | ⟨hne_np, hm2⟩
                  · exact Or.inl ⟨hne_p, hmD⟩
                  · rcases hE2_sub lt hm2 with h | h | h
                    · exact Or.inl h
                    · exact Or.inr h
                    · exact absurd h hne_np
              · simp only [decide_eq_false hnp2, Bool.false_eq_true, ↓reduceIte]
                refine ⟨by simp [hne1], ?_, ?_, ?_, ?_, ?_⟩
                · rw [linearStepsValid_append, hv1, Bool.true_and]; exact hv2
                · simpa only [prev1, List.map_append, List.append_assoc] using hlast2
                · simp only [List.length_append, hleaves_eq]; omega
                · intro lt hlt; exact drop_assign (hf2 lt hlt) (hne_vt lt hlt)
                · intro lt hlt
                  rcases hE2_sub lt hlt with h | h | h
                  · exact Or.inl h
                  · exact Or.inr h
                  · exact absurd (h ▸ hlt) hnp2
            · simp only [decide_eq_false hvf, Bool.not_false, ↓reduceIte]
              have hne_v : ∀ lt ∈ E1, lt.var ≠ v := fun lt hlt heqv => by
                cases lt with | mk lv ls =>
                  simp only at heqv; subst lv
                  cases ls
                  · exact hvf hlt
                  · exact hnt1 hlt
              have hlen1' : s1.length ≤ 2 * t1.leaves - 1 := hlen1
              refine ⟨hne1, hv1, hlast1, ?_, ?_, ?_⟩
              · rw [hleaves_eq]; omega
              · intro lt hlt; exact drop_assign (hf1 lt hlt) (hne_v lt hlt)
              · intro lt hlt
                rcases hsub1 lt hlt with h | ⟨hne_np, hm1⟩
                · exact Or.inl h
                · exact Or.inr ⟨hne_np, hroot_mem1 hm1 (fun he => hvf (he ▸ hlt))⟩
          · have hneg0 : negLit p ∈ t0.rootClause :=
              hneg_cases.elim (fun h => absurd h hneg1) id
            have hneg1' : negLit p ∉ (dpllToTreeRes r (assignSet ρ v true)).rootClause := hneg1
            have ih0 := ihL (assignSet ρ v false) prev D p hlv hne hlast hpD hnpD hp_f hDq_f hneg0
            dsimp only [linearizeDPLLWith]
            simp only [decide_eq_true hL', decide_eq_true hR', Bool.not_true, Bool.false_eq_true,
              ↓reduceIte, decide_eq_false hneg1']
            rcases hres0 : linearizeDPLLWith prev.length D p l (assignSet ρ v false) with ⟨s0, E0⟩
            rw [hres0] at ih0
            dsimp only at ih0 ⊢
            obtain ⟨hne0, hv0, hlast0, hlen0, hf0, hsub0⟩ := ih0
            have hnf0 : ⟨v, false⟩ ∉ E0 := fun hm => by
              have := hf0 ⟨v, false⟩ hm
              rw [assignSet_self] at this
              cases this
            by_cases hvt : ⟨v, true⟩ ∈ E0
            · simp only [decide_eq_true hvt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              let prev0 := prev ++ s0.map LinearResStep.clause
              have hprev0_ne : prev0 ≠ [] := by simp [prev0, hne]
              have hprev0_len : prev0.length = prev.length + s0.length := by simp [prev0]
              have hv_t : (assignSet ρ v true) v = some true := assignSet_self ρ v true
              have hDq0 :
                  ∀ q ∈ E0, q ≠ ⟨v, true⟩ → (assignSet ρ v true) q.var = some (!q.sign) := by
                intro q hq hqne
                by_cases hqv : q.var = v
                · exfalso
                  have hq0 := hf0 q hq
                  rw [hqv, assignSet_self] at hq0
                  cases q with | mk qv qs =>
                    simp only at hqv hq0; subst qv
                    cases qs
                    · simp at hq0
                    · exact absurd rfl hqne
                · rw [assignSet_ne ρ hqv]; have h0 := hf0 q hq; rwa [assignSet_ne ρ hqv] at h0
              have hnp0 : negLit (⟨v, true⟩ : Lit n) ∉ E0 := by simpa [negLit] using hnf0
              have ih2 := ihR (assignSet ρ v true) prev0 E0 ⟨v, true⟩ hrv hprev0_ne hlast0 hvt
                hnp0 hv_t hDq0 hR
              rw [← hprev0_len]
              rcases hres2 :
                  linearizeDPLLWith prev0.length E0 ⟨v, true⟩ r (assignSet ρ v true) with
                ⟨s2, E2⟩
              rw [hres2] at ih2
              dsimp only at ih2 ⊢
              obtain ⟨hne2, hv2, hlast2, hlen2, hf2, hsub2⟩ := ih2
              have hne_vf : ∀ lt ∈ E2, lt.var ≠ v := fun lt hlt heqv => by
                have h2t := hf2 lt hlt
                rw [heqv, assignSet_self] at h2t
                cases lt with | mk lv ls =>
                  simp only at heqv h2t; subst lv
                  cases ls
                  · rcases hsub2 ⟨v, false⟩ hlt with ⟨_, hm0⟩ | ⟨hne_f, _⟩
                    · exact hnf0 hm0
                    · exact absurd rfl hne_f
                  · simp at h2t
              have hlen0' : s0.length ≤ 2 * t0.leaves - 1 := hlen0
              have hlen2' : s2.length ≤ 2 * t1.leaves - 1 := hlen2
              refine ⟨by simp [hne0], ?_, ?_, ?_, ?_, ?_⟩
              · rw [linearStepsValid_append, hv0, Bool.true_and]; exact hv2
              · simpa only [prev0, List.map_append, List.append_assoc] using hlast2
              · simp only [List.length_append, hleaves_eq]; omega
              · intro lt hlt; exact drop_assign (hf2 lt hlt) (hne_vf lt hlt)
              · intro lt hlt
                rcases hsub2 lt hlt with ⟨hne_t, hm0⟩ | ⟨hne_f, hm1⟩
                · rcases hsub0 lt hm0 with ⟨hneP, hmD⟩ | ⟨hneNP, hm0'⟩
                  · exact Or.inl ⟨hneP, hmD⟩
                  · exact Or.inr ⟨hneNP, hroot_mem hm0' hne_t⟩
                · have hneNP : lt ≠ negLit p := fun he => hneg1 (he ▸ hm1)
                  exact Or.inr ⟨hneNP, hroot_mem1 hm1 hne_f⟩
            · simp only [decide_eq_false hvt, Bool.not_false, ↓reduceIte]
              have hne_v : ∀ lt ∈ E0, lt.var ≠ v := fun lt hlt heqv => by
                cases lt with | mk lv ls =>
                  simp only at heqv; subst lv
                  cases ls
                  · exact hnf0 hlt
                  · exact hvt hlt
              have hlen0' : s0.length ≤ 2 * t0.leaves - 1 := hlen0
              refine ⟨hne0, hv0, hlast0, ?_, ?_, ?_⟩
              · rw [hleaves_eq]; omega
              · intro lt hlt; exact drop_assign (hf0 lt hlt) (hne_v lt hlt)
              · intro lt hlt
                rcases hsub0 lt hlt with h | ⟨hne_np, hm0⟩
                · exact Or.inl h
                · exact Or.inr ⟨hne_np, hroot_mem hm0 (fun he => hvt (he ▸ hlt))⟩
        · have hR' : ⟨v, false⟩ ∉ (dpllToTreeRes r (assignSet ρ v true)).rootClause := hR
          have htr_eq : dpllToTreeRes (.branch v l r) ρ = t1 := by
            dsimp only [dpllToTreeRes]
            simp only [decide_eq_true hL', decide_eq_false hR', Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          have hneg' : negLit p ∈ t1.rootClause := by rwa [htr_eq] at hneg
          have ih1 := ihR (assignSet ρ v true) prev D p hrv hne hlast hpD hnpD hp_t hDq_t hneg'
          dsimp only [linearizeDPLLWith]
          simp only [decide_eq_true hL', decide_eq_false hR', Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte]
          rcases hres1 : linearizeDPLLWith prev.length D p r (assignSet ρ v true) with ⟨s1, E1⟩
          rw [hres1] at ih1
          dsimp only at ih1 ⊢
          obtain ⟨hne1, hv1, hlast1, hlen1, hf1, hsub1⟩ := ih1
          have hne_v : ∀ lt ∈ E1, lt.var ≠ v := fun lt hlt heqv => by
            cases lt with | mk lv ls =>
              simp only at heqv; subst lv
              cases ls
              · rcases hsub1 ⟨v, false⟩ hlt with ⟨_, hmD⟩ | ⟨_, hm1⟩
                · exact hvne_D ⟨v, false⟩ hmD rfl
                · exact hR hm1
              · have := hf1 ⟨v, true⟩ hlt; rw [assignSet_self] at this; cases this
          have htr_leaves : (dpllToTreeRes (.branch v l r) ρ).leaves = t1.leaves :=
            congrArg TreeResTree.leaves htr_eq
          have htr_root : (dpllToTreeRes (.branch v l r) ρ).rootClause = t1.rootClause :=
            congrArg TreeResTree.rootClause htr_eq
          rw [htr_leaves]
          exact ⟨hne1, hv1, hlast1, hlen1, fun lt hlt => drop_assign (hf1 lt hlt) (hne_v lt hlt),
            fun lt hlt => by
              rcases hsub1 lt hlt with h | ⟨h1, h2⟩
              · exact Or.inl h
              · exact Or.inr ⟨h1, htr_root.symm ▸ h2⟩⟩
      · have hL' : ⟨v, true⟩ ∉ (dpllToTreeRes l (assignSet ρ v false)).rootClause := hL
        have htr_eq : dpllToTreeRes (.branch v l r) ρ = t0 := by
          dsimp only [dpllToTreeRes]
          simp only [decide_eq_false hL', Bool.not_false, ↓reduceIte]
          rfl
        have hneg' : negLit p ∈ t0.rootClause := by rwa [htr_eq] at hneg
        have ih0 := ihL (assignSet ρ v false) prev D p hlv hne hlast hpD hnpD hp_f hDq_f hneg'
        dsimp only [linearizeDPLLWith]
        simp only [decide_eq_false hL', Bool.not_false, ↓reduceIte]
        rcases hres0 : linearizeDPLLWith prev.length D p l (assignSet ρ v false) with ⟨s0, E0⟩
        rw [hres0] at ih0
        dsimp only at ih0 ⊢
        obtain ⟨hne0, hv0, hlast0, hlen0, hf0, hsub0⟩ := ih0
        have hne_v : ∀ lt ∈ E0, lt.var ≠ v := fun lt hlt heqv => by
          cases lt with | mk lv ls =>
            simp only at heqv; subst lv
            cases ls
            · have := hf0 ⟨v, false⟩ hlt; rw [assignSet_self] at this; cases this
            · rcases hsub0 ⟨v, true⟩ hlt with ⟨_, hmD⟩ | ⟨_, hm0⟩
              · exact hvne_D ⟨v, true⟩ hmD rfl
              · exact hL hm0
        have htr_leaves : (dpllToTreeRes (.branch v l r) ρ).leaves = t0.leaves :=
          congrArg TreeResTree.leaves htr_eq
        have htr_root : (dpllToTreeRes (.branch v l r) ρ).rootClause = t0.rootClause :=
          congrArg TreeResTree.rootClause htr_eq
        rw [htr_leaves]
        exact ⟨hne0, hv0, hlast0, hlen0, fun lt hlt => drop_assign (hf0 lt hlt) (hne_v lt hlt),
          fun lt hlt => by rcases hsub0 lt hlt with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, htr_root.symm ▸ h2⟩⟩

private theorem linearizeDPLLPure_spec {n : Nat} (cnf : CNF n) :
    ∀ (d : DPLLTree n) (ρ : PartialAssign n),
      d.isValid cnf ρ = true →
      let res := linearizeDPLLPure d ρ
      res.1 ≠ [] ∧
      linearStepsValid cnf [] res.1 = true ∧
      (res.1.map LinearResStep.clause).getLast? = some res.2 ∧
      res.1.length ≤ 2 * (dpllToTreeRes d ρ).leaves - 1 ∧
      (∀ lt ∈ res.2, ρ lt.var = some (!lt.sign)) ∧
      (∀ lt ∈ res.2, lt ∈ (dpllToTreeRes d ρ).rootClause) := by
  intro d
  induction d with
  | falsified c =>
      intro ρ hd
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hd
      simp only [linearizeDPLLPure, dpllToTreeRes, TreeResTree.rootClause, TreeResTree.leaves]
      refine ⟨by simp, ?_, by simp [LinearResStep.clause], by simp,
        fun lt hlt => lit_falsified_of_clause_falsifiedBy hd.2 hlt, fun _ h => h⟩
      simp [linearStepsValid, LinearResStep.isValid, hd.1]
  | branch v l r ihL ihR =>
      intro ρ hd
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hd
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hd
      let t0 := dpllToTreeRes l (assignSet ρ v false)
      let t1 := dpllToTreeRes r (assignSet ρ v true)
      have drop_assign : ∀ {lt : Lit n} {b : Bool},
          (assignSet ρ v b) lt.var = some (!lt.sign) → lt.var ≠ v → ρ lt.var = some (!lt.sign) :=
        fun h hf => by rwa [assignSet_ne ρ hf] at h
      by_cases hL : ⟨v, true⟩ ∈ t0.rootClause
      · have hL' : ⟨v, true⟩ ∈ (dpllToTreeRes l (assignSet ρ v false)).rootClause := hL
        by_cases hR : ⟨v, false⟩ ∈ t1.rootClause
        · have hR' : ⟨v, false⟩ ∈ (dpllToTreeRes r (assignSet ρ v true)).rootClause := hR
          have htr_eq : dpllToTreeRes (.branch v l r) ρ =
              .resolve v (t0.rootClause.filter (fun lt => decide (lt ≠ ⟨v, true⟩)) ++
                t1.rootClause.filter (fun lt => decide (lt ≠ ⟨v, false⟩))) t0 t1 := by
            dsimp only [dpllToTreeRes]
            simp only [decide_eq_true hL', decide_eq_true hR', Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]
            rfl
          have hleaves_eq : (dpllToTreeRes (.branch v l r) ρ).leaves = t0.leaves + t1.leaves := by
            rw [htr_eq]; rfl
          have hroot_mem : ∀ {lt}, lt ∈ t0.rootClause → lt ≠ ⟨v, true⟩ →
              lt ∈ (dpllToTreeRes (.branch v l r) ρ).rootClause := fun h1 h2 => by
            rw [htr_eq]; simp only [TreeResTree.rootClause, List.mem_append, List.mem_filter,
              decide_eq_true_eq]
            exact Or.inl ⟨h1, h2⟩
          have hroot_mem1 : ∀ {lt}, lt ∈ t1.rootClause → lt ≠ ⟨v, false⟩ →
              lt ∈ (dpllToTreeRes (.branch v l r) ρ).rootClause := fun h1 h2 => by
            rw [htr_eq]; simp only [TreeResTree.rootClause, List.mem_append, List.mem_filter,
              decide_eq_true_eq]
            exact Or.inr ⟨h1, h2⟩
          have ih1 := ihR (assignSet ρ v true) hrv
          dsimp only [linearizeDPLLPure]
          simp only [decide_eq_true hL', decide_eq_true hR', Bool.not_true, Bool.false_eq_true,
            ↓reduceIte]
          rcases hres1 : linearizeDPLLPure r (assignSet ρ v true) with ⟨s1, E1⟩
          rw [hres1] at ih1
          dsimp only at ih1 ⊢
          obtain ⟨hne1, hv1, hlast1, hlen1, hf1, hsub1⟩ := ih1
          have hnt1 : ⟨v, true⟩ ∉ E1 := fun hm => by
            have := hf1 ⟨v, true⟩ hm; rw [assignSet_self] at this; cases this
          by_cases hvf : ⟨v, false⟩ ∈ E1
          · simp only [decide_eq_true hvf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            let prev1 := s1.map LinearResStep.clause
            have hprev1_ne : prev1 ≠ [] := fun h => hne1 (List.map_eq_nil_iff.mp h)
            have hprev1_len : prev1.length = s1.length := by simp [prev1]
            have hv_f : (assignSet ρ v false) v = some false := assignSet_self ρ v false
            have hDq1 :
                ∀ q ∈ E1, q ≠ ⟨v, false⟩ → (assignSet ρ v false) q.var = some (!q.sign) := by
              intro q hq hqne
              by_cases hqv : q.var = v
              · exfalso
                have hq1 := hf1 q hq
                rw [hqv, assignSet_self] at hq1
                cases q with | mk qv qs =>
                  simp only at hqv hq1; subst qv
                  cases qs
                  · exact absurd rfl hqne
                  · simp at hq1
              · rw [assignSet_ne ρ hqv]; have h1 := hf1 q hq; rwa [assignSet_ne ρ hqv] at h1
            have hnp1 : negLit (⟨v, false⟩ : Lit n) ∉ E1 := by simpa [negLit] using hnt1
            have hspec0 := linearizeDPLLWith_spec cnf l (assignSet ρ v false) prev1 E1 ⟨v, false⟩
              hlv hprev1_ne hlast1 hvf hnp1 hv_f hDq1 hL
            rw [hprev1_len] at hspec0
            rcases hres0 :
                linearizeDPLLWith s1.length E1 ⟨v, false⟩ l (assignSet ρ v false) with
              ⟨s0, E0⟩
            rw [hres0] at hspec0
            dsimp only at hspec0
            obtain ⟨hne0, hv0, hlast0, hlen0, hf0, hsub0⟩ := hspec0
            have hne_v : ∀ lt ∈ E0, lt.var ≠ v := fun lt hlt heqv => by
              have h0f := hf0 lt hlt
              rw [heqv, assignSet_self] at h0f
              cases lt with | mk lv ls =>
                simp only at heqv h0f; subst lv
                cases ls
                · simp at h0f
                · rcases hsub0 ⟨v, true⟩ hlt with ⟨_, hm1⟩ | ⟨hne_t, _⟩
                  · exact hnt1 hm1
                  · exact absurd rfl hne_t
            have hlen1' : s1.length ≤ 2 * t1.leaves - 1 := hlen1
            have hlen0' : s0.length ≤ 2 * t0.leaves - 1 := hlen0
            refine ⟨by simp [hne1], ?_, ?_, ?_,
              fun lt hlt => drop_assign (hf0 lt hlt) (hne_v lt hlt), ?_⟩
            · rw [linearStepsValid_append, hv1, Bool.true_and]; exact hv0
            · simpa [prev1, List.map_append] using hlast0
            · simp only [List.length_append, hleaves_eq]
              have ht0_le := t0.one_le_leaves
              have ht1_le := t1.one_le_leaves
              omega
            · intro lt hlt
              rcases hsub0 lt hlt with ⟨hne_f, hm1⟩ | ⟨hne_t, hm0⟩
              · exact hroot_mem1 (hsub1 lt hm1) hne_f
              · exact hroot_mem hm0 hne_t
          · simp only [decide_eq_false hvf, Bool.not_false, ↓reduceIte]
            have hne_v : ∀ lt ∈ E1, lt.var ≠ v := fun lt hlt heqv => by
              cases lt with | mk lv ls =>
                simp only at heqv; subst lv
                cases ls
                · exact hvf hlt
                · exact hnt1 hlt
            have hlen1' : s1.length ≤ 2 * t1.leaves - 1 := hlen1
            refine ⟨hne1, hv1, hlast1, ?_, fun lt hlt => drop_assign (hf1 lt hlt) (hne_v lt hlt),
              fun lt hlt => hroot_mem1 (hsub1 lt hlt) (fun he => hvf (he ▸ hlt))⟩
            rw [hleaves_eq]
            have ht0_le := t0.one_le_leaves
            omega
        · have hR' : ⟨v, false⟩ ∉ (dpllToTreeRes r (assignSet ρ v true)).rootClause := hR
          have htr_eq : dpllToTreeRes (.branch v l r) ρ = t1 := by
            dsimp only [dpllToTreeRes]
            simp only [decide_eq_true hL', decide_eq_false hR', Bool.not_true, Bool.not_false,
              Bool.false_eq_true, ↓reduceIte]
            rfl
          have ih1 := ihR (assignSet ρ v true) hrv
          dsimp only [linearizeDPLLPure]
          simp only [decide_eq_true hL', decide_eq_false hR', Bool.not_true, Bool.not_false,
            Bool.false_eq_true, ↓reduceIte]
          rcases hres1 : linearizeDPLLPure r (assignSet ρ v true) with ⟨s1, E1⟩
          rw [hres1] at ih1
          dsimp only at ih1 ⊢
          obtain ⟨hne1, hv1, hlast1, hlen1, hf1, hsub1⟩ := ih1
          have hne_v : ∀ lt ∈ E1, lt.var ≠ v := fun lt hlt heqv => by
            cases lt with | mk lv ls =>
              simp only at heqv; subst lv
              cases ls
              · exact hR (hsub1 ⟨v, false⟩ hlt)
              · have := hf1 ⟨v, true⟩ hlt; rw [assignSet_self] at this; cases this
          have htr_leaves : (dpllToTreeRes (.branch v l r) ρ).leaves = t1.leaves :=
            congrArg TreeResTree.leaves htr_eq
          have htr_root : (dpllToTreeRes (.branch v l r) ρ).rootClause = t1.rootClause :=
            congrArg TreeResTree.rootClause htr_eq
          rw [htr_leaves]
          exact ⟨hne1, hv1, hlast1, hlen1, fun lt hlt => drop_assign (hf1 lt hlt) (hne_v lt hlt),
            fun lt hlt => htr_root.symm ▸ hsub1 lt hlt⟩
      · have hL' : ⟨v, true⟩ ∉ (dpllToTreeRes l (assignSet ρ v false)).rootClause := hL
        have htr_eq : dpllToTreeRes (.branch v l r) ρ = t0 := by
          dsimp only [dpllToTreeRes]
          simp only [decide_eq_false hL', Bool.not_false, ↓reduceIte]
          rfl
        have ih0 := ihL (assignSet ρ v false) hlv
        dsimp only [linearizeDPLLPure]
        simp only [decide_eq_false hL', Bool.not_false, ↓reduceIte]
        rcases hres0 : linearizeDPLLPure l (assignSet ρ v false) with ⟨s0, E0⟩
        rw [hres0] at ih0
        dsimp only at ih0 ⊢
        obtain ⟨hne0, hv0, hlast0, hlen0, hf0, hsub0⟩ := ih0
        have hne_v : ∀ lt ∈ E0, lt.var ≠ v := fun lt hlt heqv => by
          cases lt with | mk lv ls =>
            simp only at heqv; subst lv
            cases ls
            · have := hf0 ⟨v, false⟩ hlt; rw [assignSet_self] at this; cases this
            · exact hL (hsub0 ⟨v, true⟩ hlt)
        have htr_leaves : (dpllToTreeRes (.branch v l r) ρ).leaves = t0.leaves :=
          congrArg TreeResTree.leaves htr_eq
        have htr_root : (dpllToTreeRes (.branch v l r) ρ).rootClause = t0.rootClause :=
          congrArg TreeResTree.rootClause htr_eq
        rw [htr_leaves]
        exact ⟨hne0, hv0, hlast0, hlen0, fun lt hlt => drop_assign (hf0 lt hlt) (hne_v lt hlt),
          fun lt hlt => htr_root.symm ▸ hsub0 lt hlt⟩

/-- **Tree-Resolution to Linear Resolution (`TreeRes ≤_p LinearRes`):**
Every `TreeResProof cnf` compiles via its DPLL refutation to a `LinearResProof cnf`
of size at most `2 * t.tree.leaves ≤ 2 * t.tree.size`. -/
theorem treeRes_to_linearRes {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    ∃ π : LinearResProof cnf, π.size ≤ 2 * t.tree.leaves ∧ π.size ≤ 2 * t.tree.size := by
  let d := t.toDPLL
  have hspec := linearizeDPLLPure_spec cnf d.tree (emptyAssign n) d.valid
  rcases hres : linearizeDPLLPure d.tree (emptyAssign n) with ⟨steps, E⟩
  rw [hres] at hspec
  dsimp only at hspec
  obtain ⟨hne, hv, hlast, hlen, hE_emp, _⟩ := hspec
  have hnil : E = [] := by
    cases E with
    | nil => rfl
    | cons a _ => have := hE_emp a List.mem_cons_self; simp [emptyAssign] at this
  subst hnil
  have hmap_ne : steps.map LinearResStep.clause ≠ [] := fun h => hne (List.map_eq_nil_iff.mp h)
  have hlast_cl : (steps.getLast hne).clause = [] := by
    have h1 := List.getLast?_eq_some_getLast hmap_ne
    rw [hlast] at h1
    have h2 := Option.some.inj h1
    rw [List.getLast_map hmap_ne] at h2
    exact h2.symm
  have hdl : (dpllToTreeRes d.tree (emptyAssign n)).leaves ≤ d.tree.leaves :=
    dpllToTreeRes_leaves_le d.tree (emptyAssign n)
  have hdt : d.tree.leaves ≤ t.tree.leaves := treeResToDPLL_leaves_le t.tree (emptyAssign n)
  have hts : t.tree.leaves ≤ t.tree.size := t.tree.leaves_le_size
  refine ⟨⟨steps, hv, hne, hlast_cl⟩, ?_, ?_⟩
  · show steps.length ≤ 2 * t.tree.leaves; omega
  · show steps.length ≤ 2 * t.tree.size; omega

/-- Linear Resolution polynomially simulates Tree-like Resolution. -/
theorem linearRes_p_simulates_treeRes : PSimulates linearResSystem treeResSystem := by
  refine ⟨2, 1, fun {n cnf} t => ?_⟩
  obtain ⟨π, _, hsz⟩ := treeRes_to_linearRes t
  refine ⟨π, ?_⟩
  show π.size ≤ 2 * (t.tree.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  omega

/-- Linear Resolution polynomially simulates Input Resolution (`InputRes ≤_p TreeRes ≤_p LinearRes`). -/
theorem linearRes_p_simulates_inputRes : PSimulates linearResSystem inputResSystem :=
  PSimulates.trans linearRes_p_simulates_treeRes treeRes_p_simulates_inputRes

/-- Linear Resolution polynomially simulates Unit Resolution. -/
theorem linearRes_p_simulates_unitRes : PSimulates linearResSystem unitResSystem :=
  PSimulates.trans linearRes_p_simulates_inputRes inputRes_p_simulates_unitRes

/-- Refutational completeness of Linear Resolution (`cnf.Unsatisfiable → Nonempty (LinearResProof cnf)`). -/
theorem linearRes_complete {n : Nat} {cnf : CNF n} (hc : cnf.Unsatisfiable) :
    Nonempty (LinearResProof cnf) := by
  obtain ⟨t⟩ := treeRes_complete hc
  obtain ⟨π, _⟩ := treeRes_to_linearRes t
  exact ⟨π⟩

/-! ## Section 3: Exponential Separation `TreeRes ⊊_p LinearRes` (`linSepCNF h`) -/

private abbrev Tri (h : Nat) : Nat := PNP.TreeCPDensityCore.tri h

private def flipVert (h : Nat) (v : Fin (Tri h)) : Fin (Tri h) :=
  ⟨Tri h - 1 - v.val, by omega⟩

private theorem flipVert_flipVert (h : Nat) (v : Fin (Tri h)) :
    flipVert h (flipVert h v) = v := by
  ext; dsimp only [flipVert]; omega

private theorem flipVert_inj {h : Nat} {u v : Fin (Tri h)}
    (he : flipVert h u = flipVert h v) : u = v := by
  have h1 := congrArg (flipVert h) he
  simpa only [flipVert_flipVert] using h1

/-- Vertex of `pyrPebDAG h` at row `r < h` and column `c ≤ r`, matching `pyrPebDAG` ordering. -/
def pyrVert (h : Nat) (_hh : 1 ≤ h) (r c : Nat) (hr : r < h) (hc : c ≤ r) : Fin (Tri h) :=
  flipVert h (PNP.TreeCPDensityCore.pyrIdx h r c hr hc)

private theorem pyrVert_eq_iff {h : Nat} {hh : 1 ≤ h} {r₁ c₁ r₂ c₂ : Nat}
    {hr₁ : r₁ < h} {hc₁ : c₁ ≤ r₁} {hr₂ : r₂ < h} {hc₂ : c₂ ≤ r₂} :
    pyrVert h hh r₁ c₁ hr₁ hc₁ = pyrVert h hh r₂ c₂ hr₂ hc₂ ↔ r₁ = r₂ ∧ c₁ = c₂ := by
  constructor
  · intro he
    exact PNP.TreeCPDensityCore.pyrIdx_inj (flipVert_inj he)
  · rintro ⟨rfl, rfl⟩; rfl

private theorem pyrVert_zero (h : Nat) (hh : 1 ≤ h) :
    pyrVert h hh 0 0 hh (Nat.le_refl 0) = (PNP.pyrPebDAG h hh).sink := by
  ext
  simp [pyrVert, flipVert, PNP.TreeCPDensityCore.pyrIdx, PNP.pyrPebDAG,
    PNP.TreeCPDensityCore.tri]

private theorem pyrParents_pyrVert {h : Nat} {hh : 1 ≤ h} {r c : Nat}
    (hr : r < h) (hc : c ≤ r) :
    (PNP.pyrPebDAG h hh).parents (pyrVert h hh r c hr hc) =
      if hlt : r + 1 < h then
        some (pyrVert h hh (r + 1) c hlt (by omega),
              pyrVert h hh (r + 1) (c + 1) hlt (by omega))
      else none := by
  have hpos : 1 ≤ Tri h := PNP.TreeCPDensityCore.tri_pos hh
  have hsucc : Tri (r + 1) = Tri r + (r + 1) := PNP.TreeCPDensityCore.tri_succ r
  have hmono : Tri (r + 1) ≤ Tri h := PNP.TreeCPDensityCore.tri_mono hr
  have hp_lt : Tri r + c < Tri h := by omega
  have hp_eq : Tri h - 1 - (pyrVert h hh r c hr hc).val = Tri r + c := by
    dsimp only [pyrVert, flipVert, PNP.TreeCPDensityCore.pyrIdx, Tri] at *; omega
  dsimp only [PNP.pyrPebDAG, PNP.pyrParents]
  set p := Tri h - 1 - (pyrVert h hh r c hr hc).val
  have hplt : p < Tri h := by dsimp only [p, Tri] at *; omega
  set dec := PNP.pyrCoords h p hplt
  have hdec_eq : Tri dec.val.1 + dec.val.2 = Tri r + c := by
    rw [dec.2.2.2]; exact hp_eq
  have hdec_inj : dec.val.1 = r ∧ dec.val.2 = c := by
    have hidx : PNP.TreeCPDensityCore.pyrIdx h dec.val.1 dec.val.2 dec.2.1 dec.2.2.1 =
        PNP.TreeCPDensityCore.pyrIdx h r c hr hc :=
      Fin.ext hdec_eq
    exact PNP.TreeCPDensityCore.pyrIdx_inj hidx
  have h1 : dec.val.1 = r := hdec_inj.1
  have h2 : dec.val.2 = c := hdec_inj.2
  by_cases hlt : r + 1 < h
  · have hlt' : dec.val.1 + 1 < h := by omega
    simp (config := { zeta := false }) only [hlt, ↓reduceDIte]
    change (if h : dec.val.1 + 1 < h then _ else none) = _
    simp (config := { zeta := false }) only [hlt', ↓reduceDIte]
    congr 1
    have hcoord : ∀ {p' : Nat} (hpeq : p' = PNP.TreeCPDensityCore.tri r + c)
        (hplt' : p' < PNP.TreeCPDensityCore.tri h),
        (PNP.pyrCoords h p' hplt').val.1 = r ∧ (PNP.pyrCoords h p' hplt').val.2 = c :=
      fun hpeq hplt' =>
        PNP.TreeCPDensityCore.pyrIdx_inj
          (Fin.ext ((PNP.pyrCoords h _ hplt').2.2.2.trans hpeq) :
            PNP.TreeCPDensityCore.pyrIdx h (PNP.pyrCoords h _ hplt').val.1
              (PNP.pyrCoords h _ hplt').val.2 (PNP.pyrCoords h _ hplt').2.1
              (PNP.pyrCoords h _ hplt').2.2.1 =
            PNP.TreeCPDensityCore.pyrIdx h r c hr hc)
    have hrc := hcoord (p' := PNP.TreeCPDensityCore.tri h - 1 -
      (PNP.TreeCPDensityCore.tri h - 1 - (PNP.TreeCPDensityCore.tri r + c)))
      (by dsimp only [Tri] at hp_lt; omega) (by dsimp only [Tri] at hp_lt; omega)
    apply Prod.ext <;> apply Fin.ext <;>
      simp only [pyrVert, flipVert, PNP.TreeCPDensityCore.pyrIdx, Tri]
    · rw [hrc.1, hrc.2]
    · rw [hrc.1, hrc.2]
  · have hlt' : ¬ (dec.val.1 + 1 < h) := by omega
    simp (config := { zeta := false }) only [hlt, ↓reduceDIte]
    change (if h : dec.val.1 + 1 < h then _ else none) = none
    simp (config := { zeta := false }) only [hlt', ↓reduceDIte]

/-- 2-OR vertex disjunction `[x_v, y_v]` asserting vertex `v` evaluates to `true`. -/
def orPairClause {G : PNP.PebDAG} (v : Fin G.numVerts) : Clause (2 * G.numVerts) :=
  [⟨PNP.xorVarX v, true⟩, ⟨PNP.xorVarY v, true⟩]

/-- Polarity-indexed literal selecting `x_v` (`false`) or `y_v` (`true`) with sign `s`. -/
def xorBitLit {G : PNP.PebDAG} (v : Fin G.numVerts) (b s : Bool) : Lit (2 * G.numVerts) :=
  ⟨if b then PNP.xorVarY v else PNP.xorVarX v, s⟩

/-- Propagation 4-clause encoding `(u ∧ w) → (x_v ∨ y_v)` for bit choices `(au, aw)`. -/
def pebOrPropClause {G : PNP.PebDAG} (u w v : Fin G.numVerts) (au aw : Bool) :
    Clause (2 * G.numVerts) :=
  [xorBitLit u au false, xorBitLit w aw false, ⟨PNP.xorVarX v, true⟩, ⟨PNP.xorVarY v, true⟩]

/-- Clauses emitted at vertex `v` in the 2-OR pebbling formula. -/
def pebOrVertexClauses (G : PNP.PebDAG) (v : Fin G.numVerts) :
    List (Clause (2 * G.numVerts)) :=
  match G.parents v with
  | none => [orPairClause v]
  | some (u, w) =>
      [pebOrPropClause u w v false false, pebOrPropClause u w v false true,
       pebOrPropClause u w v true false, pebOrPropClause u w v true true]

/-- Sink falsification unit clauses `[¬x_sink]` and `[¬y_sink]`. -/
def pebOrSinkClauses (G : PNP.PebDAG) : List (Clause (2 * G.numVerts)) :=
  [[⟨PNP.xorVarX G.sink, false⟩], [⟨PNP.xorVarY G.sink, false⟩]]

/-- 2-OR substituted pebbling contradiction `Peb_G[OR_2]` over `2 * G.numVerts` variables. -/
def pebOrCNF (G : PNP.PebDAG) : CNF (2 * G.numVerts) :=
  (List.finRange G.numVerts).flatMap (pebOrVertexClauses G) ++ pebOrSinkClauses G

/-- Clause `[¬b_v, x_s, y_s]` enabling linear resolution to jump from vertex `v` to source `c`. -/
def resetToSourceClause (h : Nat) (hh : 1 ≤ h) (v : Fin (Tri h)) (c : Fin h) (b : Bool) :
    Clause (2 * Tri h) :=
  let s := pyrVert h hh (h - 1) c.val (by omega) (by omega)
  [xorBitLit (G := PNP.pyrPebDAG h hh) v b false,
   ⟨PNP.xorVarX (G := PNP.pyrPebDAG h hh) s, true⟩,
   ⟨PNP.xorVarY (G := PNP.pyrPebDAG h hh) s, true⟩]

/-- All source-reset clauses `[¬x_v, x_s, y_s]` and `[¬y_v, x_s, y_s]` for `linSepCNF h`. -/
def resetToSourceClauses (h : Nat) (hh : 1 ≤ h) : CNF (2 * Tri h) :=
  (List.finRange (Tri h)).flatMap fun v =>
    (List.finRange h).flatMap fun c =>
      [resetToSourceClause h hh v c false, resetToSourceClause h hh v c true]

/-- Buresh-Oppenheim–Pitassi (2007) separator formula: `pebOrCNF (pyrPebDAG h hh)` augmented
with `resetToSourceClauses h hh`. -/
def linSepCNF (h : Nat) (hh : 1 ≤ h) : CNF (2 * Tri h) :=
  let peb : CNF (2 * Tri h) := pebOrCNF (PNP.pyrPebDAG h hh)
  peb ++ resetToSourceClauses h hh

private theorem orPairClause_mem_linSep {h : Nat} {hh : 1 ≤ h} {c : Nat} (hc : c < h) :
    orPairClause (G := PNP.pyrPebDAG h hh)
      (pyrVert h hh (h - 1) c (by omega) (by omega)) ∈ linSepCNF h hh := by
  let s := pyrVert h hh (h - 1) c (by omega) (by omega)
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, ?_⟩))
  dsimp only [pebOrVertexClauses]
  have hpar := pyrParents_pyrVert (h := h) (hh := hh) (by omega : h - 1 < h) (by omega : c ≤ h - 1)
  have hnot : ¬ (h - 1 + 1 < h) := by omega
  simp only [hnot, ↓reduceDIte] at hpar
  dsimp only [s]; rw [hpar]; exact List.mem_cons_self

private theorem propClause_mem_linSep {h : Nat} {hh : 1 ≤ h} {u w v : Fin (Tri h)}
    (hp : (PNP.pyrPebDAG h hh).parents v = some (u, w)) (au aw : Bool) :
    pebOrPropClause (G := PNP.pyrPebDAG h hh) u w v au aw ∈ linSepCNF h hh := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩))
  dsimp only [pebOrVertexClauses]; rw [hp]
  cases au <;> cases aw <;> simp

private theorem sinkX_mem_linSep (h : Nat) (hh : 1 ≤ h) :
    [⟨PNP.xorVarX (G := PNP.pyrPebDAG h hh) (PNP.pyrPebDAG h hh).sink, false⟩] ∈
      linSepCNF h hh := by
  dsimp only [linSepCNF, pebOrCNF]
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem sinkY_mem_linSep (h : Nat) (hh : 1 ≤ h) :
    [⟨PNP.xorVarY (G := PNP.pyrPebDAG h hh) (PNP.pyrPebDAG h hh).sink, false⟩] ∈
      linSepCNF h hh := by
  dsimp only [linSepCNF, pebOrCNF]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))

private theorem resetClause_mem_linSep {h : Nat} {hh : 1 ≤ h} (v : Fin (Tri h)) (c : Fin h)
    (b : Bool) : resetToSourceClause h hh v c b ∈ linSepCNF h hh := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, ?_⟩)
  refine List.mem_flatMap.mpr ⟨c, List.mem_finRange c, ?_⟩
  cases b <;> simp

/-- Polynomial CNF size upper bound `cnfSize (linSepCNF h hh) ≤ 32 * (h + 2) ^ 3`. -/
theorem cnfSize_linSepCNF_le (h : Nat) (hh : 1 ≤ h) :
    cnfSize (linSepCNF h hh) ≤ 32 * (h + 2) ^ 3 := by
  have hflat : ∀ {α β : Type} (B : Nat) (l : List α) (f : α → List β),
      (∀ x ∈ l, (f x).length ≤ B) → (l.flatMap f).length ≤ l.length * B := by
    intro α β B l f hf
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
        have hx := hf x List.mem_cons_self
        have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
        omega
  let pebVerts := (List.finRange (PNP.pyrPebDAG h hh).numVerts).flatMap
    (pebOrVertexClauses (PNP.pyrPebDAG h hh))
  have hpebLen : pebVerts.length ≤ Tri h * 4 := by
    refine Nat.le_trans (hflat 4 (List.finRange _) _ fun v _ => ?_) (by simp [PNP.pyrPebDAG])
    dsimp only [pebOrVertexClauses]
    cases (PNP.pyrPebDAG h hh).parents v <;> simp
  have hpebAll : ∀ c ∈ pebOrCNF (PNP.pyrPebDAG h hh), c.length ≤ 4 := by
    intro c hc
    dsimp only [pebOrCNF] at hc
    rcases List.mem_append.mp hc with h1 | h2
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h1
      dsimp only [pebOrVertexClauses] at hv
      cases hpar : (PNP.pyrPebDAG h hh).parents v with
      | none => rw [hpar] at hv; simp at hv; rw [hv]; simp [orPairClause]
      | some p =>
          rw [hpar] at hv
          rcases List.mem_cons.mp hv with rfl | hv1
          · simp [pebOrPropClause]
          · rcases List.mem_cons.mp hv1 with rfl | hv2
            · simp [pebOrPropClause]
            · rcases List.mem_cons.mp hv2 with rfl | hv3
              · simp [pebOrPropClause]
              · simp at hv3; rw [hv3]; simp [pebOrPropClause]
    · simp only [pebOrSinkClauses, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> simp
  have hpebSz : cnfSize (pebOrCNF (PNP.pyrPebDAG h hh)) ≤ (Tri h * 4 + 2) * 5 := by
    have hlen : (pebOrCNF (PNP.pyrPebDAG h hh)).length ≤ Tri h * 4 + 2 := by
      dsimp only [pebOrCNF]; rw [List.length_append]
      simp only [pebOrSinkClauses, List.length_cons, List.length_nil]
      dsimp only [pebVerts] at hpebLen
      exact Nat.add_le_add_right hpebLen 2
    have hle := cnfSize_le 5 (pebOrCNF (PNP.pyrPebDAG h hh)) fun c hc => by
      have := hpebAll c hc; omega
    exact Nat.le_trans hle (Nat.mul_le_mul_right 5 hlen)
  have hresLen : (resetToSourceClauses h hh).length ≤ Tri h * (2 * h) := by
    dsimp only [resetToSourceClauses]
    refine Nat.le_trans (hflat (2 * h) (List.finRange (Tri h)) _ fun v _ => ?_) (by simp)
    refine Nat.le_trans (hflat 2 (List.finRange h) _ fun _ _ => by simp) ?_
    simp [Nat.mul_comm]
  have hresSz : cnfSize (resetToSourceClauses h hh) ≤ Tri h * (2 * h) * 4 := by
    have hle := cnfSize_le 4 (resetToSourceClauses h hh) fun c hc => by
      dsimp only [resetToSourceClauses] at hc
      obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hc
      obtain ⟨cv, _, hcv⟩ := List.mem_flatMap.mp hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcv
      rcases hcv with rfl | rfl <;> exact Nat.le_refl 4
    exact Nat.le_trans hle (Nat.mul_le_mul_right 4 hresLen)
  have htri_le : Tri h ≤ (h + 2) ^ 2 := by
    dsimp only [Tri, PNP.TreeCPDensityCore.tri]
    have hm : h * (h + 1) ≤ (h + 2) * (h + 2) := Nat.mul_le_mul (by omega) (by omega)
    have hdiv := Nat.div_le_self (h * (h + 1)) 2
    rw [Nat.pow_two]
    exact Nat.le_trans hdiv hm
  have htri_h : Tri h * h ≤ (h + 2) ^ 3 := by
    calc Tri h * h ≤ (h + 2) ^ 2 * (h + 2) := Nat.mul_le_mul htri_le (by omega)
      _ = (h + 2) ^ 3 := (Nat.pow_succ (h + 2) 2).symm
  have htri_1 : Tri h ≤ (h + 2) ^ 3 :=
    Nat.le_trans htri_le (Nat.pow_le_pow_right (by omega) (by decide))
  have h27 : 27 ≤ (h + 2) ^ 3 :=
    Nat.le_trans (by decide : 27 ≤ 3 ^ 3) (Nat.pow_le_pow_left (by omega) 3)
  let peb : CNF (2 * Tri h) := pebOrCNF (PNP.pyrPebDAG h hh)
  have happ := cnfSize_append peb (resetToSourceClauses h hh)
  have hpeb_eq : cnfSize peb = cnfSize (pebOrCNF (PNP.pyrPebDAG h hh)) := rfl
  have hpebSz' : cnfSize peb ≤ 20 * (h + 2) ^ 3 + 10 := by
    rw [hpeb_eq]; exact Nat.le_trans hpebSz (by omega)
  have hresSz' : cnfSize (resetToSourceClauses h hh) ≤ 8 * (h + 2) ^ 3 := by
    calc cnfSize (resetToSourceClauses h hh) ≤ Tri h * (2 * h) * 4 := hresSz
      _ = 8 * (Tri h * h) := by ac_rfl
      _ ≤ 8 * (h + 2) ^ 3 := Nat.mul_le_mul_left 8 htri_h
  have hlin : cnfSize (linSepCNF h hh) = cnfSize (peb ++ resetToSourceClauses h hh) := rfl
  rw [hlin]
  omega

private theorem exactResValid_of_pair6 {N : Nat} {a b c d e f : Fin N}
    (hnd : ([a, b, c, d, e, f] : List (Fin N)).Nodup) :
    exactResValid [⟨a, true⟩, ⟨b, true⟩]
      [⟨a, false⟩, ⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩] a
      [⟨b, true⟩, ⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨b, true⟩, ⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩]
      [⟨b, false⟩, ⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩] b
      [⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨c, true⟩, ⟨d, true⟩]
      [⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩] c
      [⟨d, true⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨d, true⟩, ⟨e, true⟩, ⟨f, true⟩]
      [⟨a, false⟩, ⟨d, false⟩, ⟨e, true⟩, ⟨f, true⟩] d
      [⟨a, false⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨a, true⟩, ⟨b, true⟩]
      [⟨a, false⟩, ⟨e, true⟩, ⟨f, true⟩] a
      [⟨b, true⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨b, true⟩, ⟨e, true⟩, ⟨f, true⟩]
      [⟨b, false⟩, ⟨d, false⟩, ⟨e, true⟩, ⟨f, true⟩] b
      [⟨d, false⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨c, true⟩, ⟨d, true⟩]
      [⟨d, false⟩, ⟨e, true⟩, ⟨f, true⟩] d
      [⟨c, true⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨c, true⟩, ⟨e, true⟩, ⟨f, true⟩]
      [⟨c, false⟩, ⟨e, true⟩, ⟨f, true⟩] c
      [⟨e, true⟩, ⟨f, true⟩] = true := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at hnd
  rcases hnd with ⟨⟨hab, hac, had, hae, haf⟩,
    ⟨⟨hbc, hbd, hbe, hbf⟩, ⟨⟨hcd, hce, hcf⟩, ⟨⟨hde, hdf⟩, ⟨hef, _⟩⟩⟩⟩⟩
  have hba := Ne.symm hab; have hca := Ne.symm hac; have hda := Ne.symm had
  have hea := Ne.symm hae; have hfa := Ne.symm haf; have hcb := Ne.symm hbc
  have hdb := Ne.symm hbd; have heb := Ne.symm hbe; have hfb := Ne.symm hbf
  have hdc := Ne.symm hcd; have hec := Ne.symm hce; have hfc := Ne.symm hcf
  have hed := Ne.symm hde; have hfd := Ne.symm hdf; have hfe := Ne.symm hef
  simp only [exactResValid, List.all_cons, List.all_nil, List.mem_cons, List.not_mem_nil,
    or_false, Lit.mk.injEq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_true, ne_eq]
  simp_all only [not_false_eq_true, and_true, false_and, and_false,
    or_true, or_false, and_self, or_self, Bool.false_eq_true]

private theorem exactResValid_reset2 {N : Nat} {a b e f : Fin N} (hab : a ≠ b) :
    exactResValid [⟨a, true⟩, ⟨b, true⟩] [⟨a, false⟩, ⟨e, true⟩, ⟨f, true⟩] a
      [⟨b, true⟩, ⟨e, true⟩, ⟨f, true⟩] = true ∧
    exactResValid [⟨b, true⟩, ⟨e, true⟩, ⟨f, true⟩] [⟨b, false⟩, ⟨e, true⟩, ⟨f, true⟩] b
      [⟨e, true⟩, ⟨f, true⟩] = true := by
  simp only [exactResValid, List.all_cons, List.all_nil, List.mem_cons, List.not_mem_nil,
    or_false, Lit.mk.injEq, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true,
    Bool.and_true, ne_eq, Bool.false_eq_true, and_false,
    and_self, or_self, or_true, true_or]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp [Ne.symm hab]

private def linMergeSteps {h : Nat} {hh : 1 ≤ h}
    (u w v : Fin (Tri h)) (jU jW : Nat) : List (LinearResStep (2 * Tri h)) :=
  let G := PNP.pyrPebDAG h hh
  let xu : Fin (2 * Tri h) := PNP.xorVarX (G := G) u
  let yu : Fin (2 * Tri h) := PNP.xorVarY (G := G) u
  let xw : Fin (2 * Tri h) := PNP.xorVarX (G := G) w
  let yw : Fin (2 * Tri h) := PNP.xorVarY (G := G) w
  let xv : Fin (2 * Tri h) := PNP.xorVarX (G := G) v
  let yv : Fin (2 * Tri h) := PNP.xorVarY (G := G) v
  let jD1 := jU + 2
  [ .inputResolve xu (pebOrPropClause (G := G) u w v false false) true
      [⟨yu, true⟩, ⟨xw, false⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .inputResolve yu (pebOrPropClause (G := G) u w v true false) true [⟨xw, false⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .ancestorResolve xw jW false [⟨yw, true⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .inputResolve yw (pebOrPropClause (G := G) u w v false true) true [⟨xu, false⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .ancestorResolve xu jU false [⟨yu, true⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .inputResolve yu (pebOrPropClause (G := G) u w v true true) true [⟨yw, false⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .ancestorResolve yw jW false [⟨xw, true⟩, ⟨xv, true⟩, ⟨yv, true⟩],
    .ancestorResolve xw jD1 true [⟨xv, true⟩, ⟨yv, true⟩] ]

private theorem linMergeSteps_spec {h : Nat} {hh : 1 ≤ h}
    (prev : List (Clause (2 * Tri h))) (u w v : Fin (Tri h)) (jW : Nat)
    (hp : (PNP.pyrPebDAG h hh).parents v = some (u, w))
    (hne : prev ≠ [])
    (hlast : prev.getLast? = some (orPairClause (G := PNP.pyrPebDAG h hh) u))
    (hjw : prev[jW]? = some (orPairClause (G := PNP.pyrPebDAG h hh) w)) :
    let ss := linMergeSteps (h := h) (hh := hh) u w v (prev.length - 1) jW
    ss.length = 8 ∧
    linearStepsValid (linSepCNF h hh) prev ss = true ∧
    (prev ++ ss.map LinearResStep.clause).getLast? =
      some (orPairClause (G := PNP.pyrPebDAG h hh) v) := by
  let G := PNP.pyrPebDAG h hh
  have hacy := G.acyclic v u w hp
  have hdis := G.distinct_parents v u w hp
  have huv : u ≠ v := fun he => by rw [he] at hacy; omega
  have hwv : w ≠ v := fun he => by rw [he] at hacy; omega
  have huw : u ≠ w := hdis
  have hnd : ([PNP.xorVarX (G := G) u, PNP.xorVarY (G := G) u,
      PNP.xorVarX (G := G) w, PNP.xorVarY (G := G) w,
      PNP.xorVarX (G := G) v, PNP.xorVarY (G := G) v] : List (Fin (2 * G.numVerts))).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_or, not_false_eq_true, and_true]
    refine ⟨⟨PNP.xorVarX_ne_xorVarY _ _, fun h => huw (PNP.xorVarX_inj h),
      PNP.xorVarX_ne_xorVarY _ _, fun h => huv (PNP.xorVarX_inj h), PNP.xorVarX_ne_xorVarY _ _⟩,
      ⟨PNP.xorVarY_ne_xorVarX _ _, fun h => huw (PNP.xorVarY_inj h),
        PNP.xorVarY_ne_xorVarX _ _, fun h => huv (PNP.xorVarY_inj h)⟩,
      ⟨PNP.xorVarX_ne_xorVarY _ _, fun h => hwv (PNP.xorVarX_inj h), PNP.xorVarX_ne_xorVarY _ _⟩,
      ⟨PNP.xorVarY_ne_xorVarX _ _, fun h => hwv (PNP.xorVarY_inj h)⟩,
      PNP.xorVarX_ne_xorVarY _ _⟩
  obtain ⟨hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8⟩ := exactResValid_of_pair6 (N := 2 * Tri h) hnd
  have hm00 := propClause_mem_linSep (h := h) (hh := hh) hp false false
  have hm10 := propClause_mem_linSep (h := h) (hh := hh) hp true false
  have hm01 := propClause_mem_linSep (h := h) (hh := hh) hp false true
  have hm11 := propClause_mem_linSep (h := h) (hh := hh) hp true true
  have hpos : 0 < prev.length := List.length_pos_of_ne_nil hne
  have hjU_lt : prev.length - 1 < prev.length := by omega
  have hjW_lt : jW < prev.length := (List.getElem?_eq_some_iff.mp hjw).1
  have hju : prev[prev.length - 1]? = some (orPairClause (G := G) u) := by
    rw [List.getElem?_eq_getElem hjU_lt, ← List.getLast_eq_getElem hne]
    exact getLast?_eq_some_iff_getLast hlast |>.2 |> congrArg some
  dsimp only [linMergeSteps]
  refine ⟨rfl, ?_, ?_⟩
  · have hgetLast1 : ∀ {α : Type} (xs : List α) (x : α), (xs ++ [x]).getLast? = some x :=
      fun xs x => by rw [List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
    have hcons : ∀ {p : List (Clause (2 * Tri h))} {st : LinearResStep (2 * Tri h)}
        {ss : List (LinearResStep (2 * Tri h))}, st.isValid (linSepCNF h hh) p = true →
        linearStepsValid (linSepCNF h hh) (p ++ [st.clause]) ss = true →
        linearStepsValid (linSepCNF h hh) p (st :: ss) = true :=
      fun hst hss => by simp only [linearStepsValid, hst, hss, Bool.and_self]
    have hjKeep : ∀ (ys : List (Clause (2 * Tri h))) {i : Nat} {x : Clause (2 * Tri h)},
        GetElem?.getElem? prev i = some x → GetElem?.getElem? (prev ++ ys) i = some x :=
      fun ys i x hx => by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
    refine hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ (hcons ?_ rfl)))))))
    · dsimp only [LinearResStep.isValid]; rw [hlast]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm00, hv1⟩
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm10, hv2⟩
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [List.append_assoc]; rw [hjKeep _ hjw]; exact hv3
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm01, hv4⟩
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [List.append_assoc]; rw [hjKeep _ hju]; exact hv5
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm11, hv6⟩
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [List.append_assoc]; rw [hjKeep _ hjw]; exact hv7
    · dsimp only [LinearResStep.isValid, LinearResStep.clause]; rw [hgetLast1]
      simp only [List.append_assoc]
      rw [List.getElem?_append_right (by omega), show prev.length - 1 + 2 - prev.length = 1 by omega]
      exact hv8
  · simp only [List.map_cons, List.map_nil, LinearResStep.clause]
    have happ : ∀ (xs : List (Clause (2 * Tri h))) (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : Clause (2 * Tri h)),
        xs ++ [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈] = (xs ++ [a₁, a₂, a₃, a₄, a₅, a₆, a₇]) ++ [a₈] :=
      fun _ _ _ _ _ _ _ _ _ => by simp
    rw [happ, List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]; rfl

private structure LinSepBuilder (h : Nat) (hh : 1 ≤ h) where
  steps : List (LinearResStep (2 * Tri h))
  valid : linearStepsValid (linSepCNF h hh) [] steps = true
  nonempty : steps ≠ []
  curV : Fin (Tri h)
  last_eq : (steps.map LinearResStep.clause).getLast? =
    some (orPairClause (G := PNP.pyrPebDAG h hh) curV)
  derived : Fin (Tri h) → Bool
  idxOf : Fin (Tri h) → Nat
  derived_ok : ∀ v, derived v = true →
    GetElem?.getElem? (steps.map LinearResStep.clause) (idxOf v) =
      some (orPairClause (G := PNP.pyrPebDAG h hh) v)

private def linBuilderInit (h : Nat) (hh : 1 ≤ h) : LinSepBuilder h hh :=
  let v0 := pyrVert h hh (h - 1) (h - 1) (by omega) (by omega)
  { steps := [.axiomClause (orPairClause (G := PNP.pyrPebDAG h hh) v0)]
    valid := by
      simp only [linearStepsValid, LinearResStep.isValid, List.isEmpty_nil, Bool.true_and,
        decide_eq_true_eq, Bool.and_true]
      exact orPairClause_mem_linSep (h := h) (hh := hh) (by omega)
    nonempty := by simp
    curV := v0
    last_eq := rfl
    derived := fun v => decide (v = v0)
    idxOf := fun _ => 0
    derived_ok := fun v hv => by
      have heq : v = v0 := of_decide_eq_true hv
      subst heq; rfl }

private def linBuilderReset (h : Nat) (hh : 1 ≤ h) (b : LinSepBuilder h hh) (c : Fin h) :
    { b' : LinSepBuilder h hh //
      b'.steps.length = b.steps.length + 2 ∧
      b'.curV = pyrVert h hh (h - 1) c.val (by omega) (by omega) ∧
      (∀ v, b.derived v = true → b'.derived v = true) ∧
      b'.derived (pyrVert h hh (h - 1) c.val (by omega) (by omega)) = true } := by
  let G := PNP.pyrPebDAG h hh
  let v := b.curV
  let s := pyrVert h hh (h - 1) c.val (by omega) (by omega)
  let s1 : LinearResStep (2 * Tri h) := LinearResStep.inputResolve (PNP.xorVarX (G := G) v)
    (resetToSourceClause h hh v c false) true
    [⟨PNP.xorVarY (G := G) v, true⟩, ⟨PNP.xorVarX (G := G) s, true⟩,
     ⟨PNP.xorVarY (G := G) s, true⟩]
  let s2 : LinearResStep (2 * Tri h) := LinearResStep.inputResolve (PNP.xorVarY (G := G) v)
    (resetToSourceClause h hh v c true) true
    [⟨PNP.xorVarX (G := G) s, true⟩, ⟨PNP.xorVarY (G := G) s, true⟩]
  have hxy : PNP.xorVarX (G := G) v ≠ PNP.xorVarY (G := G) v := @PNP.xorVarX_ne_xorVarY G v v
  obtain ⟨hv1, hv2⟩ := exactResValid_reset2 (e := PNP.xorVarX (G := G) s)
    (f := PNP.xorVarY (G := G) s) hxy
  have hm1 := resetClause_mem_linSep (h := h) (hh := hh) v c false
  have hm2 := resetClause_mem_linSep (h := h) (hh := hh) v c true
  have hv_all : linearStepsValid (linSepCNF h hh) [] (b.steps ++ [s1, s2]) = true := by
    rw [linearStepsValid_append, b.valid, Bool.true_and, List.nil_append]
    have hcons : ∀ {p : List (Clause (2 * Tri h))} {st : LinearResStep (2 * Tri h)}
        {ss : List (LinearResStep (2 * Tri h))},
        st.isValid (linSepCNF h hh) p = true →
        linearStepsValid (linSepCNF h hh) (p ++ [st.clause]) ss = true →
        linearStepsValid (linSepCNF h hh) p (st :: ss) = true := by
      intro p st ss hst hss
      simp only [linearStepsValid, hst, hss, Bool.and_self]
    refine hcons ?_ (hcons ?_ rfl)
    · dsimp only [s1, LinearResStep.isValid]; rw [b.last_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hm1, hv1⟩
    · dsimp only [s1, s2, LinearResStep.isValid]
      let c1 : Clause (2 * Tri h) :=
        [⟨PNP.xorVarY (G := G) v, true⟩, ⟨PNP.xorVarX (G := G) s, true⟩,
          ⟨PNP.xorVarY (G := G) s, true⟩]
      have hs1_c : s1.clause = c1 := rfl
      have hgl : ((b.steps.map LinearResStep.clause) ++ [c1]).getLast? = some c1 := by
        rw [List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
      rw [hs1_c, hgl]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
      exact ⟨hm2, hv2⟩
  let b' : LinSepBuilder h hh :=
    { steps := b.steps ++ [s1, s2]
      valid := hv_all
      nonempty := by simp
      curV := s
      last_eq := by
        simp only [List.map_append, List.map_cons, List.map_nil]
        let c1 : Clause (2 * Tri h) := s1.clause
        let c2 : Clause (2 * Tri h) := s2.clause
        change ((b.steps.map LinearResStep.clause) ++ [c1, c2]).getLast? =
          some (orPairClause (G := G) s)
        have happ : (b.steps.map LinearResStep.clause) ++ [c1, c2] =
            ((b.steps.map LinearResStep.clause) ++ [c1]) ++ [c2] := by simp
        rw [happ, List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
        rfl
      derived := fun x => b.derived x || decide (x = s)
      idxOf := fun x => if x = s then b.steps.length + 1 else b.idxOf x
      derived_ok := fun x hx => by
        by_cases hxs : x = s
        · subst hxs
          simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil,
            LinearResStep.clause]
          rw [List.getElem?_append_right (by simp), List.length_map,
            show b.steps.length + 1 - b.steps.length = 1 by omega]
          rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq, hxs, or_false] at hx
          simp only [hxs, ↓reduceIte, List.map_append]
          have hold := b.derived_ok x hx
          have hlt : b.idxOf x < (b.steps.map LinearResStep.clause).length :=
            (List.getElem?_eq_some_iff.mp hold).1
          rw [List.getElem?_append_left hlt]
          exact hold }
  refine ⟨b', by simp [b'], rfl, fun z hz => by simp [b', hz],
    by dsimp only [b']; simp only [Bool.or_eq_true]; exact Or.inr (decide_eq_true rfl)⟩

private def linBuilderStepUp (h : Nat) (hh : 1 ≤ h) (b : LinSepBuilder h hh)
    (r c : Nat) (hr : r + 1 < h) (hc : c ≤ r)
    (hcur : b.curV = pyrVert h hh (r + 1) c hr (by omega))
    (hright : b.derived (pyrVert h hh (r + 1) (c + 1) hr (by omega)) = true) :
    { b' : LinSepBuilder h hh //
      b'.steps.length = b.steps.length + 8 ∧
      b'.curV = pyrVert h hh r c (by omega) hc ∧
      (∀ v, b.derived v = true → b'.derived v = true) ∧
      b'.derived (pyrVert h hh r c (by omega) hc) = true } := by
  let G := PNP.pyrPebDAG h hh
  let u := b.curV
  let w := pyrVert h hh (r + 1) (c + 1) hr (by omega)
  let v := pyrVert h hh r c (by omega) hc
  have hp : G.parents v = some (u, w) := by
    have h0 := pyrParents_pyrVert (h := h) (hh := hh) (by omega : r < h) hc
    simp only [hr, ↓reduceDIte] at h0
    dsimp only [G, v, u, w]; rw [h0, hcur]
  let ss := linMergeSteps (h := h) (hh := hh) u w v ((b.steps.map LinearResStep.clause).length - 1)
    (b.idxOf w)
  have hne_cls : b.steps.map LinearResStep.clause ≠ [] := fun hm =>
    b.nonempty (List.map_eq_nil_iff.mp hm)
  have hspec := linMergeSteps_spec (b.steps.map LinearResStep.clause) u w v (b.idxOf w)
    hp hne_cls b.last_eq (b.derived_ok w hright)
  have hv_all : linearStepsValid (linSepCNF h hh) [] (b.steps ++ ss) = true := by
    rw [linearStepsValid_append, b.valid, Bool.true_and, List.nil_append]
    exact hspec.2.1
  let b' : LinSepBuilder h hh :=
    { steps := b.steps ++ ss
      valid := hv_all
      nonempty := by simp [b.nonempty]
      curV := v
      last_eq := by rw [List.map_append]; exact hspec.2.2
      derived := fun x => b.derived x || decide (x = v)
      idxOf := fun x => if x = v then b.steps.length + 7 else b.idxOf x
      derived_ok := fun x hx => by
        by_cases hxv : x = v
        · subst hxv
          simp only [↓reduceIte, List.map_append]
          rw [List.getElem?_append_right (by simp), List.length_map,
            show b.steps.length + 7 - b.steps.length = 7 by omega, List.getElem?_map]
          rfl
        · simp only [Bool.or_eq_true, decide_eq_true_eq, hxv, or_false] at hx
          simp only [hxv, ↓reduceIte, List.map_append]
          have hold := b.derived_ok x hx
          have hlt : b.idxOf x < (b.steps.map LinearResStep.clause).length :=
            (List.getElem?_eq_some_iff.mp hold).1
          rw [List.getElem?_append_left hlt]
          exact hold }
  refine ⟨b', ?_, rfl, fun z hz => by simp [b', hz],
    by dsimp only [b']; simp only [Bool.or_eq_true]; exact Or.inr (decide_eq_true rfl)⟩
  rw [List.length_append]
  have h8 : ss.length = 8 := hspec.1
  omega

private def buildColPrefix (h : Nat) (hh : 1 ≤ h) (b0 : LinSepBuilder h hh)
    (c : Nat) (hc : c < h)
    (hrightAll : ∀ r (hr : r < h) (hcr : c + 1 ≤ r),
      b0.derived (pyrVert h hh r (c + 1) hr (by omega)) = true) :
    (k : Nat) → (hk : k ≤ (h - 1) - c) →
      { b : LinSepBuilder h hh //
        b.steps.length ≤ b0.steps.length + 2 + 8 * k ∧
        b.curV = pyrVert h hh (h - 1 - k) c (by omega) (by omega) ∧
        (∀ v, b0.derived v = true → b.derived v = true) ∧
        ∀ j, (hj : j ≤ k) → b.derived (pyrVert h hh (h - 1 - j) c (by omega) (by omega)) = true }
  | 0, hk =>
      let res := linBuilderReset h hh b0 ⟨c, hc⟩
      ⟨res.1, by omega, res.2.2.1, res.2.2.2.1, fun j hj => by
        have hj0 : j = 0 := by omega
        subst hj0; simpa using res.2.2.2.2⟩
  | k + 1, hk =>
      let prev := buildColPrefix h hh b0 c hc hrightAll k (by omega)
      let r := h - 1 - (k + 1)
      have hr : r + 1 < h := by omega
      have hcr : c ≤ r := by omega
      have hcur : prev.1.curV = pyrVert h hh (r + 1) c hr (by omega) := by
        have h1 := prev.2.2.1
        have hidx : pyrVert h hh (h - 1 - k) c (by omega) (by omega) =
            pyrVert h hh (r + 1) c hr (by omega) :=
          pyrVert_eq_iff.mpr ⟨by omega, rfl⟩
        rw [h1, hidx]
      have hright : prev.1.derived (pyrVert h hh (r + 1) (c + 1) hr (by omega)) = true :=
        prev.2.2.2.1 _ (hrightAll (r + 1) (by omega) (by omega))
      let res := linBuilderStepUp h hh prev.1 r c hr hcr hcur hright
      ⟨res.1, by have := prev.2.1; have := res.2.1; omega, res.2.2.1,
        fun v hv => res.2.2.2.1 v (prev.2.2.2.1 v hv), fun j hj => by
          rcases Nat.lt_or_eq_of_le hj with hjlt | hjeq
          · exact res.2.2.2.1 _ (prev.2.2.2.2 j (by omega))
          · subst hjeq
            exact res.2.2.2.2⟩

private theorem linBuilderInit_steps_len (h : Nat) (hh : 1 ≤ h) :
    (linBuilderInit h hh).steps.length = 1 := rfl

private theorem linBuilderInit_curV (h : Nat) (hh : 1 ≤ h) :
    (linBuilderInit h hh).curV = pyrVert h hh (h - 1) (h - 1) (by omega) (Nat.le_refl _) := rfl

private theorem linBuilderInit_derived_v0 (h : Nat) (hh : 1 ≤ h) :
    (linBuilderInit h hh).derived
      (pyrVert h hh (h - 1) (h - 1) (by omega) (Nat.le_refl _)) = true :=
  decide_eq_true rfl

private theorem buildAllCols (h : Nat) (hh : 1 ≤ h) :
    ∀ (done : Nat) (_hd : done ≤ h - 1),
      ∃ b : LinSepBuilder h hh,
        b.steps.length ≤ 1 + done * (2 + 8 * done) ∧
        b.curV = pyrVert h hh (h - 1 - done) (h - 1 - done) (by omega) (Nat.le_refl _) ∧
        ∀ r c (hr : r < h) (hc : c ≤ r), h - 1 - done ≤ c →
          b.derived (pyrVert h hh r c hr hc) = true := by
  intro done
  induction done with
  | zero =>
      intro _
      refine ⟨linBuilderInit h hh, by rw [linBuilderInit_steps_len],
        linBuilderInit_curV h hh, fun r c hr hc hle => ?_⟩
      have hr0 : r = h - 1 := by omega
      have hc0 : c = h - 1 := by omega
      have heq : pyrVert h hh r c hr hc =
          pyrVert h hh (h - 1) (h - 1) (by omega) (Nat.le_refl _) :=
        pyrVert_eq_iff.mpr ⟨hr0, hc0⟩
      rw [heq]; exact linBuilderInit_derived_v0 h hh
  | succ k ih =>
      intro hk
      obtain ⟨prev, hpLen, hpCur, hpDer⟩ := ih (by omega)
      let c := h - 1 - (k + 1)
      have hrightAll : ∀ r (hr : r < h) (hcr : c + 1 ≤ r),
          prev.derived (pyrVert h hh r (c + 1) hr (by omega)) = true := fun r hr hcr =>
        hpDer r (c + 1) hr (by omega) (by omega)
      let res := buildColPrefix h hh prev c (by omega) hrightAll (k + 1) (by omega)
      have hstep : res.1.steps.length ≤ 1 + (k + 1) * (2 + 8 * (k + 1)) := by
        have hr1 := res.2.1
        have hkm : k * (2 + 8 * k) ≤ k * (2 + 8 * (k + 1)) :=
          Nat.mul_le_mul_left k (by omega)
        have hmul : (k + 1) * (2 + 8 * (k + 1)) = k * (2 + 8 * (k + 1)) + (2 + 8 * (k + 1)) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨res.1, hstep, ?_, ?_⟩
      · have h1 := res.2.2.1
        have h2 : pyrVert h hh (h - 1 - (k + 1)) c (by omega) (by omega) =
            pyrVert h hh (h - 1 - (k + 1)) (h - 1 - (k + 1)) (by omega) (Nat.le_refl _) :=
          pyrVert_eq_iff.mpr ⟨rfl, rfl⟩
        exact h1.trans h2
      · intro r c' hr hc' hcle
        by_cases heq : c' = c
        · subst heq
          have hj : h - 1 - (h - 1 - r) = r := by omega
          have hmem := res.2.2.2.2 (h - 1 - r) (by omega)
          have heqv : pyrVert h hh (h - 1 - (h - 1 - r)) c (by omega) (by omega) =
              pyrVert h hh r c hr hc' := pyrVert_eq_iff.mpr ⟨hj, rfl⟩
          rwa [heqv] at hmem
        · exact res.2.2.2.1 _ (hpDer r c' hr hc' (by omega))

private theorem exactResValid_sink1 {N : Nat} {x y : Fin N} (hxy : x ≠ y) :
    exactResValid [⟨x, true⟩, ⟨y, true⟩] [⟨x, false⟩] x [⟨y, true⟩] = true := by
  simp [exactResValid, hxy, hxy.symm]

private theorem exactResValid_sink2 {N : Nat} (y : Fin N) :
    exactResValid [⟨y, true⟩] [⟨y, false⟩] y [] = true := by
  simp [exactResValid]

/-- **Quadratic `LinearRes` Upper Bound for `linSepCNF h hh`:**
Every pyramid height `h ≥ 1` has a `LinearResProof (linSepCNF h hh)` of size `≤ 10 * (h + 1) ^ 2`. -/
theorem linSepCNF_poly_linearRes_refutation (h : Nat) (hh : 1 ≤ h) :
    ∃ π : LinearResProof (linSepCNF h hh), π.size ≤ 10 * (h + 1) ^ 2 := by
  let G := PNP.pyrPebDAG h hh
  obtain ⟨base, hbaseLen, hbaseCur, _⟩ := buildAllCols h hh (h - 1) (Nat.le_refl _)
  have hcurSink : base.curV = G.sink := by
    have h0 : pyrVert h hh (h - 1 - (h - 1)) (h - 1 - (h - 1)) (by omega) (Nat.le_refl _) =
        pyrVert h hh 0 0 hh (Nat.le_refl 0) :=
      pyrVert_eq_iff.mpr ⟨by omega, by omega⟩
    rw [hbaseCur, h0, pyrVert_zero]
  let sinkX : Clause (2 * Tri h) := [⟨PNP.xorVarX (G := G) G.sink, false⟩]
  let sinkY : Clause (2 * Tri h) := [⟨PNP.xorVarY (G := G) G.sink, false⟩]
  let sEnd1 : LinearResStep (2 * Tri h) :=
    LinearResStep.inputResolve (PNP.xorVarX (G := G) G.sink) sinkX true
      [⟨PNP.xorVarY (G := G) G.sink, true⟩]
  let sEnd2 : LinearResStep (2 * Tri h) :=
    LinearResStep.inputResolve (PNP.xorVarY (G := G) G.sink) sinkY true []
  have hxy : PNP.xorVarX (G := G) G.sink ≠ PNP.xorVarY (G := G) G.sink :=
    @PNP.xorVarX_ne_xorVarY G G.sink G.sink
  have hvEnd1 : exactResValid (orPairClause (G := G) G.sink) sinkX (PNP.xorVarX (G := G) G.sink)
      [⟨PNP.xorVarY (G := G) G.sink, true⟩] = true :=
    exactResValid_sink1 (N := 2 * Tri h) hxy
  have hvEnd2 : exactResValid [⟨PNP.xorVarY (G := G) G.sink, true⟩] sinkY
      (PNP.xorVarY (G := G) G.sink) [] = true :=
    exactResValid_sink2 (N := 2 * Tri h) _
  have hv_all : linearStepsValid (linSepCNF h hh) [] (base.steps ++ [sEnd1, sEnd2]) = true := by
    rw [linearStepsValid_append, base.valid, Bool.true_and, List.nil_append]
    have hcons : ∀ {p : List (Clause (2 * Tri h))} {st : LinearResStep (2 * Tri h)}
        {ss : List (LinearResStep (2 * Tri h))},
        st.isValid (linSepCNF h hh) p = true →
        linearStepsValid (linSepCNF h hh) (p ++ [st.clause]) ss = true →
        linearStepsValid (linSepCNF h hh) p (st :: ss) = true := by
      intro p st ss hst hss
      simp only [linearStepsValid, hst, hss, Bool.and_self]
    refine hcons ?_ (hcons ?_ rfl)
    · dsimp only [sEnd1, LinearResStep.isValid]; rw [base.last_eq, hcurSink]
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨sinkX_mem_linSep h hh, hvEnd1⟩
    · dsimp only [sEnd1, sEnd2, LinearResStep.isValid]
      let c1 : Clause (2 * Tri h) := [⟨PNP.xorVarY (G := G) G.sink, true⟩]
      have hs1_c : sEnd1.clause = c1 := rfl
      have hgl : ((base.steps.map LinearResStep.clause) ++ [c1]).getLast? = some c1 := by
        rw [List.getLast?_eq_some_getLast (by simp), getLast_append_singleton]
      rw [hs1_c, hgl]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ↓reduceIte]
      exact ⟨sinkY_mem_linSep h hh, hvEnd2⟩
  let π : LinearResProof (linSepCNF h hh) :=
    { steps := base.steps ++ [sEnd1, sEnd2]
      valid := hv_all
      nonempty := by simp
      last_nil := by
        have hsp : base.steps ++ [sEnd1, sEnd2] = (base.steps ++ [sEnd1]) ++ [sEnd2] := by simp
        simp only [hsp, getLast_append_singleton]; rfl }
  refine ⟨π, ?_⟩
  dsimp only [π, LinearResProof.size]
  rw [List.length_append]
  simp only [List.length_cons, List.length_nil]
  have hm1 : (h - 1) * (2 + 8 * (h - 1)) ≤ h * (2 + 8 * h) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : h * (2 + 8 * h) = 2 * h + 8 * h ^ 2 := by
    rw [Nat.mul_add, Nat.pow_two]; simp only [Nat.mul_comm h 2, Nat.mul_left_comm h 8 h]
  have hsq_exp : (h + 1) ^ 2 = h ^ 2 + 2 * h + 1 := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.pow_two]; omega
  omega

private theorem bsetCard_pullback_le {M N : Nat} (f : Fin M → Fin N)
    (hf : ∀ x y, f x = f y → x = y) (P : Fin N → Bool) :
    PNP.TreeCPDensityCore.bsetCard (fun x => P (f x)) ≤ PNP.TreeCPDensityCore.bsetCard P := by
  dsimp only [PNP.TreeCPDensityCore.bsetCard]
  let src := (List.finRange M).filter (fun x => P (f x))
  let dst := (List.finRange N).filter P
  have hnd : (src.map f).Nodup := ((List.nodup_finRange M).filter _).map hf
  have hsub : ∀ y ∈ src.map f, y ∈ dst := fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hPx : P (f x) = true := (List.mem_filter.mp hx).2
    exact List.mem_filter.mpr ⟨List.mem_finRange (f x), hPx⟩
  have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
  simpa [List.length_map] using hle

private theorem subpyr_rays_force_card {h r₀ c₀ : Nat} (hh : 1 ≤ h) (hr₀ : r₀ < h) (hc₀ : c₀ ≤ r₀)
    (P : Fin (Tri h) → Bool)
    (col : Nat → Nat)
    (hopen : PNP.TreeCPDensityCore.IsOpenPathFrom h P r₀ c₀ col)
    (hblock : ∀ col' : Nat → Nat,
      col' r₀ = c₀ →
      (∀ r, r₀ ≤ r → r + 1 < h → col' (r + 1) = col' r ∨ col' (r + 1) = col' r + 1) →
      (∀ r (hr : r < h), r₀ ≤ r →
        ∃ hc : col' r ≤ r,
          PNP.TreeCPDensityCore.insertBset P
            (PNP.TreeCPDensityCore.pyrIdx h (h - 1) (col (h - 1)) (by omega)
              (hopen.2.2 (h - 1) (by omega) (by omega)).1)
            (PNP.TreeCPDensityCore.pyrIdx h r (col' r) hr hc) = false) →
      False) :
    h - 1 - r₀ ≤ PNP.TreeCPDensityCore.bsetCard P := by
  let h' := h - r₀
  have hh' : 1 ≤ h' := by omega
  let embed : Fin (Tri h') → Fin (Tri h) := fun u =>
    let dec := PNP.pyrCoords h' u.val u.isLt
    PNP.TreeCPDensityCore.pyrIdx h (r₀ + dec.val.1) (c₀ + dec.val.2)
      (by omega) (by omega)
  have hembed_inj : ∀ x y : Fin (Tri h'), embed x = embed y → x = y := fun x y he => by
    have ⟨hrEq, hcEq⟩ := PNP.TreeCPDensityCore.pyrIdx_inj he
    have dx := (PNP.pyrCoords h' x.val x.isLt).2.2.2
    have dy := (PNP.pyrCoords h' y.val y.isLt).2.2.2
    apply Fin.ext
    rw [← dx, ← dy, show (PNP.pyrCoords h' x.val x.isLt).val.1 =
      (PNP.pyrCoords h' y.val y.isLt).val.1 by omega,
      show (PNP.pyrCoords h' x.val x.isLt).val.2 =
      (PNP.pyrCoords h' y.val y.isLt).val.2 by omega]
  have hembed_idx : ∀ r' c' (hr' : r' < h') (hc' : c' ≤ r'),
      embed (PNP.TreeCPDensityCore.pyrIdx h' r' c' hr' hc') =
        PNP.TreeCPDensityCore.pyrIdx h (r₀ + r') (c₀ + c') (by omega) (by omega) := by
    intro r' c' hr' hc'
    dsimp only [embed]
    set dec := PNP.pyrCoords h' (PNP.TreeCPDensityCore.pyrIdx h' r' c' hr' hc').val _
    have hidx : PNP.TreeCPDensityCore.pyrIdx h' dec.val.1 dec.val.2 dec.2.1 dec.2.2.1 =
        PNP.TreeCPDensityCore.pyrIdx h' r' c' hr' hc' := Fin.ext dec.2.2.2
    obtain ⟨hrd, hcd⟩ := PNP.TreeCPDensityCore.pyrIdx_inj hidx
    dsimp only [dec] at hrd hcd
    exact Fin.ext (by
      show PNP.TreeCPDensityCore.tri (r₀ + _) + (c₀ + _) =
        PNP.TreeCPDensityCore.tri (r₀ + r') + (c₀ + c')
      rw [hrd, hcd])
  let Psub : Fin (Tri h') → Bool := fun u => P (embed u)
  let colSub : Nat → Nat := fun r' => col (r₀ + r') - c₀
  have hcol_ge : ∀ r, r₀ ≤ r → r < h → c₀ ≤ col r := by
    intro r hge hr
    induction r with
    | zero =>
        have : r₀ = 0 := by omega
        subst this
        rw [hopen.1]
    | succ k ih =>
        by_cases hkr : k + 1 = r₀
        · rw [hkr, hopen.1]
        · have hk := ih (by omega) (by omega)
          rcases hopen.2.1 k (by omega) hr with hs | hs <;> omega
  have hopenSub : PNP.TreeCPDensityCore.IsOpenPathFrom h' Psub 0 0 colSub := by
    refine ⟨by dsimp only [colSub]; rw [Nat.add_zero, hopen.1, Nat.sub_self], ?_, ?_⟩
    · intro r' _ hr'
      have hge := hcol_ge (r₀ + r') (by omega) (by omega)
      rcases hopen.2.1 (r₀ + r') (by omega) (by omega) with hs | hs
      · left; dsimp only [colSub]; rw [show r₀ + (r' + 1) = r₀ + r' + 1 by omega, hs]
      · right; dsimp only [colSub]; rw [show r₀ + (r' + 1) = r₀ + r' + 1 by omega, hs]; omega
    · intro r' hr' _
      obtain ⟨hcF, hPF⟩ := hopen.2.2 (r₀ + r') (by omega) (by omega)
      have hge := hcol_ge (r₀ + r') (by omega) (by omega)
      have hle_diff : col (r₀ + r') - c₀ ≤ r' := by
        clear hPF
        induction r' with
        | zero => rw [Nat.add_zero, hopen.1, Nat.sub_self]
        | succ k ih =>
            have hgeK := hcol_ge (r₀ + k) (by omega) (by omega)
            have ihK := ih (by omega) (by omega) (hopen.2.2 (r₀ + k) (by omega) (by omega)).1
            rcases hopen.2.1 (r₀ + k) (by omega) (by omega) with hs | hs <;>
              (rw [show r₀ + (k + 1) = r₀ + k + 1 by omega, hs]; omega)
      refine ⟨hle_diff, ?_⟩
      dsimp only [Psub]
      rw [hembed_idx]
      have hcol_eq : c₀ + colSub r' = col (r₀ + r') := by dsimp only [colSub]; omega
      have hidxEq : PNP.TreeCPDensityCore.pyrIdx h (r₀ + r') (c₀ + colSub r')
          (by omega) (by omega) =
          PNP.TreeCPDensityCore.pyrIdx h (r₀ + r') (col (r₀ + r')) (by omega) hcF :=
        Fin.ext (by simp [PNP.TreeCPDensityCore.pyrIdx, hcol_eq])
      rwa [hidxEq]
  have hblockSub : ∀ cBot : Fin h', cBot.val ≠ colSub (h' - 1) →
      ¬ PNP.TreeCPDensityCore.HasOpenPathTo h' Psub cBot := by
    intro cBot hcne ⟨col', hopen', hbot'⟩
    let colFull : Nat → Nat := fun r => c₀ + col' (r - r₀)
    apply hblock colFull (by dsimp only [colFull]; rw [Nat.sub_self, hopen'.1, Nat.add_zero])
    · intro r hr_ge hr_lt
      have hsub := hopen'.2.1 (r - r₀) (Nat.zero_le _) (by omega)
      dsimp only [colFull]
      rw [show r + 1 - r₀ = (r - r₀) + 1 by omega]
      rcases hsub with hs | hs <;> [left; right] <;> omega
    · intro r hr_lt hr_ge
      obtain ⟨hc', hP'⟩ := hopen'.2.2 (r - r₀) (by omega) (Nat.zero_le _)
      refine ⟨by dsimp only [colFull]; omega, ?_⟩
      dsimp only [PNP.TreeCPDensityCore.insertBset]
      have hsub_eq : Psub (PNP.TreeCPDensityCore.pyrIdx h' (r - r₀) (col' (r - r₀))
          (by omega) hc') = false := hP'
      dsimp only [Psub] at hsub_eq
      rw [hembed_idx] at hsub_eq
      have hidxEq : PNP.TreeCPDensityCore.pyrIdx h (r₀ + (r - r₀)) (c₀ + col' (r - r₀))
          (by omega) (by omega) =
          PNP.TreeCPDensityCore.pyrIdx h r (colFull r) hr_lt (by dsimp only [colFull]; omega) :=
        Fin.ext (by simp [PNP.TreeCPDensityCore.pyrIdx, colFull, show r₀ + (r - r₀) = r by omega])
      rw [hidxEq] at hsub_eq
      split
      · rename_i heq
        obtain ⟨hr_bot, hc_bot⟩ := PNP.TreeCPDensityCore.pyrIdx_inj heq
        exfalso; apply hcne
        have heq_r' : r - r₀ = h' - 1 := by omega
        have hcol_ge_bot := hcol_ge (h - 1) (by omega) (by omega)
        dsimp only [colFull, colSub] at hc_bot
        rw [heq_r', hbot'] at hc_bot
        dsimp only [colSub]
        rw [show r₀ + (h' - 1) = h - 1 by omega]
        omega
      · exact hsub_eq
  have hcook := PNP.TreeCPDensityCore.cook_rays_force_card hh' Psub colSub hopenSub hblockSub
  have hle := bsetCard_pullback_le embed hembed_inj P
  change PNP.TreeCPDensityCore.bsetCard Psub ≤ PNP.TreeCPDensityCore.bsetCard P at hle
  have : h' - 1 = h - 1 - r₀ := by omega
  omega

private def pyrRow {h : Nat} (v : Fin (Tri h)) : Nat :=
  (PNP.pyrCoords h v.val v.isLt).val.1

private def pyrCol {h : Nat} (v : Fin (Tri h)) : Nat :=
  (PNP.pyrCoords h v.val v.isLt).val.2

private theorem pyrIdx_pyrRowCol {h : Nat} (v : Fin (Tri h)) :
    PNP.TreeCPDensityCore.pyrIdx h (pyrRow v) (pyrCol v)
      (PNP.pyrCoords h v.val v.isLt).2.1 (PNP.pyrCoords h v.val v.isLt).2.2.1 = v :=
  Fin.ext (PNP.pyrCoords h v.val v.isLt).2.2.2

private theorem pyrRow_zero {h : Nat} (v : Fin (Tri h)) :
    v.val = 0 → pyrRow v = 0 := by
  intro hv
  by_contra hne
  have htri : 1 ≤ PNP.TreeCPDensityCore.tri (pyrRow v) :=
    PNP.TreeCPDensityCore.tri_pos (Nat.pos_of_ne_zero hne)
  have hsum := (PNP.pyrCoords h v.val v.isLt).2.2.2
  change PNP.TreeCPDensityCore.tri (pyrRow v) + pyrCol v = v.val at hsum
  omega

private theorem pyrParents_flipVert {h : Nat} {hh : 1 ≤ h} {v u w : Fin (Tri h)}
    (hp : (PNP.pyrPebDAG h hh).parents v = some (u, w)) :
    let v' := flipVert h v
    ∃ (hlt : pyrRow v' + 1 < h) (hc : pyrCol v' ≤ pyrRow v'),
      flipVert h u = PNP.TreeCPDensityCore.pyrIdx h (pyrRow v' + 1) (pyrCol v') hlt (by omega) ∧
      flipVert h w = PNP.TreeCPDensityCore.pyrIdx h (pyrRow v' + 1) (pyrCol v' + 1)
        hlt (by omega) := by
  let v' := flipVert h v
  have hr_v' : pyrRow v' < h := (PNP.pyrCoords h v'.val v'.isLt).2.1
  have hc_v' : pyrCol v' ≤ pyrRow v' := (PNP.pyrCoords h v'.val v'.isLt).2.2.1
  have hveq : v = pyrVert h hh (pyrRow v') (pyrCol v') hr_v' hc_v' := by
    rw [pyrVert, pyrIdx_pyrRowCol v', flipVert_flipVert]
  have hpar := pyrParents_pyrVert (h := h) (hh := hh) hr_v' hc_v'
  rw [← hveq, hp] at hpar
  by_cases hlt : pyrRow v' + 1 < h
  · simp only [hlt, ↓reduceDIte] at hpar
    obtain ⟨hu, hw⟩ := Prod.mk.inj (Option.some.inj hpar)
    refine ⟨hlt, hc_v', ?_, ?_⟩
    · rw [hu, pyrVert, flipVert_flipVert]
    · rw [hw, pyrVert, flipVert_flipVert]
  · simp only [hlt, ↓reduceDIte] at hpar; cases hpar

private theorem pyrVert_none_iff_row_last {h : Nat} {hh : 1 ≤ h} (v' : Fin (Tri h)) :
    (PNP.pyrPebDAG h hh).parents (flipVert h v') = none ↔ pyrRow v' = h - 1 := by
  have hr_v' : pyrRow v' < h := (PNP.pyrCoords h v'.val v'.isLt).2.1
  have hc_v' : pyrCol v' ≤ pyrRow v' := (PNP.pyrCoords h v'.val v'.isLt).2.2.1
  have hveq : flipVert h v' = pyrVert h hh (pyrRow v') (pyrCol v') hr_v' hc_v' := by
    rw [pyrVert, pyrIdx_pyrRowCol v']
  have hpar := pyrParents_pyrVert (h := h) (hh := hh) hr_v' hc_v'
  rw [← hveq] at hpar
  constructor
  · intro hn; rw [hn] at hpar
    by_cases hlt : pyrRow v' + 1 < h
    · simp only [hlt, ↓reduceDIte] at hpar; cases hpar
    · omega
  · intro hr; have hnot : ¬ (pyrRow v' + 1 < h) := by omega
    simp only [hnot, ↓reduceDIte] at hpar; exact hpar

private theorem bsetCard_le_of_imp {N : Nat} {P Q : Fin N → Bool}
    (hpq : ∀ x, P x = true → Q x = true) :
    PNP.TreeCPDensityCore.bsetCard P ≤ PNP.TreeCPDensityCore.bsetCard Q :=
  PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
    ((List.nodup_finRange N).filter _) fun x hx =>
      let hx' := List.mem_filter.mp hx
      List.mem_filter.mpr ⟨hx'.1, hpq x hx'.2⟩

private def vertVar (h : Nat) (hh : 1 ≤ h) (v : Fin (Tri h)) (isY : Bool) : Fin (2 * Tri h) :=
  let G := PNP.pyrPebDAG h hh
  if isY then PNP.xorVarY (G := G) (flipVert h v) else PNP.xorVarX (G := G) (flipVert h v)

private theorem vertVar_inj {h : Nat} {hh : 1 ≤ h} {u v : Fin (Tri h)} {bu bv : Bool}
    (he : vertVar h hh u bu = vertVar h hh v bv) : u = v ∧ bu = bv := by
  dsimp only [vertVar] at he
  cases bu <;> cases bv
  · simp only [Bool.false_eq_true, ↓reduceIte] at he
    exact ⟨flipVert_inj (PNP.xorVarX_inj he), rfl⟩
  · simp only [Bool.false_eq_true, ↓reduceIte] at he
    exact False.elim (PNP.xorVarX_ne_xorVarY _ _ he)
  · simp only [Bool.false_eq_true, ↓reduceIte] at he
    exact False.elim (PNP.xorVarY_ne_xorVarX _ _ he)
  · simp only [↓reduceIte] at he
    exact ⟨flipVert_inj (PNP.xorVarY_inj he), rfl⟩

private theorem vertVar_surj {h : Nat} (hh : 1 ≤ h) (var : Fin (2 * Tri h)) :
    ∃ v : Fin (Tri h), ∃ isY : Bool, var = vertVar h hh v isY := by
  let xs := (List.finRange (Tri h)).map (fun v => vertVar h hh v false)
  let ys := (List.finRange (Tri h)).map (fun v => vertVar h hh v true)
  have hndX : xs.Nodup := (List.nodup_finRange (Tri h)).map fun _ _ he => (vertVar_inj he).1
  have hndY : ys.Nodup := (List.nodup_finRange (Tri h)).map fun _ _ he => (vertVar_inj he).1
  have hnd : (xs ++ ys).Nodup := by
    refine List.nodup_append.mpr ⟨hndX, hndY, fun a ha b hb hab => ?_⟩
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
    have hft := (vertVar_inj hab).2
    cases hft
  by_cases hm : var ∈ xs ++ ys
  · rcases List.mem_append.mp hm with hx | hy
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp hx; exact ⟨v, false, hv.symm⟩
    · obtain ⟨v, _, hv⟩ := List.mem_map.mp hy; exact ⟨v, true, hv.symm⟩
  · exfalso
    have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
      (var :: (xs ++ ys)) (List.finRange (2 * Tri h))
      (List.nodup_cons.mpr ⟨hm, hnd⟩) (fun _ _ => List.mem_finRange _)
    have hlen : (xs ++ ys).length = 2 * Tri h := by
      simp only [xs, ys, List.length_append, List.length_map, List.length_finRange]; omega
    simp only [List.length_cons, List.length_finRange] at hle
    omega

private theorem pyrCol_zero {h : Nat} (v : Fin (Tri h)) (hv : v.val = 0) : pyrCol v = 0 := by
  have hc : pyrCol v ≤ pyrRow v := (PNP.pyrCoords h v.val v.isLt).2.2.1
  rw [pyrRow_zero v hv] at hc
  omega

private structure LinSepState (h : Nat) (hh : 2 ≤ h) where
  assign : PartialAssign (2 * Tri h)
  blk : Fin (Tri h) → Bool
  paid : Fin (Tri h) → Bool
  budget : Fin (Tri h) → Bool
  wVerts : List (Fin (Tri h))
  costNum : Nat
  costDen : Nat
  costDenPos : 0 < costDen

private def linSepInv {h : Nat} (hh : 2 ≤ h) (s : LinSepState h hh) : Prop :=
  let hh1 : 1 ≤ h := by omega
  let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
  (∀ v, s.paid v = true → s.blk v = true) ∧
  (∀ v, s.paid v = true → s.budget v = true) ∧
  (∀ v, s.blk v = true → s.paid v = false →
    ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pyrRow v) (pyrCol v) col → False) ∧
  sink ∈ s.wVerts ∧
  (∀ v : Fin (Tri h), v.val = 0 → s.blk v = false ∧
    s.assign (vertVar h hh1 v false) ≠ some true ∧
    s.assign (vertVar h hh1 v true) ≠ some true) ∧
  (∀ v : Fin (Tri h), ∀ isY : Bool,
    s.assign (vertVar h hh1 v isY) = some true → s.blk v = true) ∧
  (∀ v : Fin (Tri h), s.blk v = true →
    ∃ isY : Bool, s.assign (vertVar h hh1 v isY) = some true) ∧
  (∀ v : Fin (Tri h), v.val ≠ 0 →
    s.assign (vertVar h hh1 v false) = some false →
    s.assign (vertVar h hh1 v true) = some false → v ∈ s.wVerts) ∧
  (∀ v : Fin (Tri h), v.val ≠ 0 → s.blk v = false →
    (∃ isY : Bool, s.assign (vertVar h hh1 v isY) = some false) →
    s.budget v = true ∨ ∃ w ∈ s.wVerts, ∀ col,
      PNP.TreeCPDensityCore.IsOpenPathFrom h
        (PNP.TreeCPDensityCore.insertBset s.paid v) (pyrRow w) (pyrCol w) col → False) ∧
  (∀ w ∈ s.wVerts,
    pyrRow w < h - 1 ∧
    (∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pyrRow w) (pyrCol w) col) ∧
    (∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset s.paid w) 0 0 col → False)) ∧
  s.costNum * 2 ^ (PNP.TreeCPDensityCore.bsetCard s.budget) ≤ s.costDen

private theorem openPath_shift_suffix {h r₁ : Nat} {P : Fin (Tri h) → Bool}
    {r₀ c₀ : Nat} {col : Nat → Nat}
    (hopen : PNP.TreeCPDensityCore.IsOpenPathFrom h P r₀ c₀ col)
    (_hr₁_lt : r₁ < h) (hr₁_ge : r₀ ≤ r₁) :
    PNP.TreeCPDensityCore.IsOpenPathFrom h P r₁ (col r₁) col :=
  ⟨rfl, fun r hge hlt => hopen.2.1 r (by omega) hlt,
    fun r hr hge => hopen.2.2 r hr (by omega)⟩

private theorem openPath_avoid_insert_blocks {h : Nat} {P : Fin (Tri h) → Bool}
    {w anc v : Fin (Tri h)}
    (hw_blk : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P w) (pyrRow anc) (pyrCol anc) col → False)
    (hv_blk : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P v) (pyrRow w) (pyrCol w) col → False) :
    ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P v) (pyrRow anc) (pyrCol anc) col → False := by
  intro col hcol
  by_cases hhit : ∃ r : Nat, pyrRow anc ≤ r ∧
      (if hr : r < h then if hc : col r ≤ r then
        PNP.TreeCPDensityCore.pyrIdx h r (col r) hr hc = w else False else False)
  · obtain ⟨r, hge, hite⟩ := hhit
    by_cases hr : r < h
    · simp only [hr, ↓reduceDIte] at hite
      by_cases hc : col r ≤ r
      · simp only [hc, ↓reduceDIte] at hite
        have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (hite.trans (pyrIdx_pyrRowCol w).symm)
        refine hv_blk col ⟨?_, ?_, ?_⟩
        · rw [← hrc.1]; exact hrc.2
        · intro r' hr' hlt; exact hcol.2.1 r' (by omega) hlt
        · intro r' hr' hge'; exact hcol.2.2 r' hr' (by omega)
      · simp only [hc, ↓reduceDIte] at hite
    · simp only [hr, ↓reduceDIte] at hite
  · refine hw_blk col ⟨hcol.1, hcol.2.1, fun r hr hge => ?_⟩
    obtain ⟨hc, hPv⟩ := hcol.2.2 r hr hge
    refine ⟨hc, ?_⟩
    dsimp only [PNP.TreeCPDensityCore.insertBset] at hPv ⊢
    split at hPv
    · cases hPv
    · split
      · rename_i heqw
        exfalso; apply hhit
        exact ⟨r, hge, by simp only [hr, hc, ↓reduceDIte]; exact heqw⟩
      · exact hPv

private theorem openPath_suffix_at_blocker {h : Nat} {P : Fin (Tri h) → Bool}
    {w v : Fin (Tri h)} {col : Nat → Nat}
    (hopen : PNP.TreeCPDensityCore.IsOpenPathFrom h P (pyrRow w) (pyrCol w) col)
    (hv_blk : ∀ col', PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset P v) (pyrRow w) (pyrCol w) col' → False) :
    PNP.TreeCPDensityCore.IsOpenPathFrom h P (pyrRow v) (pyrCol v) col := by
  have hhit : ∃ r : Nat, pyrRow w ≤ r ∧
      (if hr : r < h then if hc : col r ≤ r then
        PNP.TreeCPDensityCore.pyrIdx h r (col r) hr hc = v else False else False) := by
    by_contra hnone
    refine hv_blk col ⟨hopen.1, hopen.2.1, fun r hr hge => ?_⟩
    obtain ⟨hc, hP⟩ := hopen.2.2 r hr hge
    refine ⟨hc, ?_⟩
    dsimp only [PNP.TreeCPDensityCore.insertBset]
    split
    · rename_i heq
      exfalso; apply hnone
      exact ⟨r, hge, by simp only [hr, hc, ↓reduceDIte]; exact heq⟩
    · exact hP
  obtain ⟨r, hge, hite⟩ := hhit
  by_cases hr : r < h
  · simp only [hr, ↓reduceDIte] at hite
    by_cases hc : col r ≤ r
    · simp only [hc, ↓reduceDIte] at hite
      have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (hite.trans (pyrIdx_pyrRowCol v).symm)
      rw [← hrc.1, ← hrc.2]
      exact openPath_shift_suffix hopen hr hge
    · simp only [hc, ↓reduceDIte] at hite
  · simp only [hr, ↓reduceDIte] at hite

private theorem not_blocked_of_cost_lt {h : Nat} (hh : 2 ≤ h) (s : LinSepState h hh)
    (hinv : linSepInv hh s) (hgt : s.costDen < 2 ^ (h - 1) * s.costNum)
    (v : Fin (Tri h)) (hvsrc : pyrRow v = h - 1) :
    ∀ w ∈ s.wVerts, ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset s.paid v) (pyrRow w) (pyrCol w) col := by
  intro w hw
  by_contra hnone
  have hh1 : 1 ≤ h := by omega
  let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
  have hinvW := hinv.2.2.2.2.2.2.2.2.2.1
  have hsink := hinvW sink hinv.2.2.2.1
  have hw_anc := (hinvW w hw).2.2
  have hs0_r : pyrRow sink = 0 := pyrRow_zero sink rfl
  have hs0_c : pyrCol sink = 0 := pyrCol_zero sink rfl
  have hw_anc' : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
      (PNP.TreeCPDensityCore.insertBset s.paid w) (pyrRow sink) (pyrCol sink) col → False := by
    rw [hs0_r, hs0_c]; exact hw_anc
  have hblk_sink := openPath_avoid_insert_blocks hw_anc' (fun col hc => hnone ⟨col, hc⟩)
  obtain ⟨col, hopen_sink⟩ := hsink.2.1
  have hopenV := openPath_suffix_at_blocker hopen_sink hblk_sink
  have hcol_bot : col (h - 1) = pyrCol v := by rw [← hvsrc]; exact hopenV.1
  have hopen0 : PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid 0 0 col := by
    have h0 := hopen_sink
    rw [hs0_r, hs0_c] at h0
    exact h0
  have hbot_eq : PNP.TreeCPDensityCore.pyrIdx h (h - 1) (col (h - 1)) (by omega)
      (hopen0.2.2 (h - 1) (by omega) (Nat.zero_le _)).1 = v := by
    have h1 := pyrIdx_pyrRowCol v
    have hr_v : pyrRow v < h := (PNP.pyrCoords h v.val v.isLt).2.1
    have hc_v : pyrCol v ≤ pyrRow v := (PNP.pyrCoords h v.val v.isLt).2.2.1
    have heq : PNP.TreeCPDensityCore.pyrIdx h (h - 1) (col (h - 1)) (by omega)
        (hopen0.2.2 (h - 1) (by omega) (Nat.zero_le _)).1 =
        PNP.TreeCPDensityCore.pyrIdx h (pyrRow v) (pyrCol v) hr_v hc_v :=
      Fin.ext (by simp [PNP.TreeCPDensityCore.pyrIdx, hcol_bot, hvsrc])
    exact heq.trans h1
  have hcard : h - 1 ≤ PNP.TreeCPDensityCore.bsetCard s.paid := by
    have hsub := subpyr_rays_force_card hh1 (by omega : 0 < h) (Nat.le_refl 0)
      s.paid col hopen0 fun col' h0 hstep hopen' => by
        apply hblk_sink col'
        rw [hs0_r, hs0_c]
        refine ⟨h0, hstep, fun r hr hge => ?_⟩
        obtain ⟨hc', he⟩ := hopen' r hr hge
        exact ⟨hc', (congrFun (congrArg (PNP.TreeCPDensityCore.insertBset s.paid) hbot_eq) _).symm.trans he⟩
    omega
  have hcardB : h - 1 ≤ PNP.TreeCPDensityCore.bsetCard s.budget :=
    Nat.le_trans hcard (bsetCard_le_of_imp hinv.2.1)
  have hpow : 2 ^ (h - 1) ≤ 2 ^ (PNP.TreeCPDensityCore.bsetCard s.budget) :=
    Nat.pow_le_pow_right (by decide) hcardB
  have hle : s.costNum * 2 ^ (h - 1) ≤ s.costDen :=
    Nat.le_trans (Nat.mul_le_mul_left s.costNum hpow) hinv.2.2.2.2.2.2.2.2.2.2
  rw [Nat.mul_comm] at hle
  omega

private theorem openPath_insert_mono_block {h : Nat} {P Q : Fin (Tri h) → Bool}
    (hpq : ∀ u, P u = true → Q u = true) {r c : Nat}
    (hblk : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h P r c col → False) :
    ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h Q r c col → False := by
  intro col ⟨hc0, hstep, hopen⟩
  refine hblk col ⟨hc0, hstep, fun k hk hge => ?_⟩
  obtain ⟨hc, hQk⟩ := hopen k hk hge
  refine ⟨hc, ?_⟩
  cases hPk : P (PNP.TreeCPDensityCore.pyrIdx h k (col k) hk hc)
  · rfl
  · rw [hpq _ hPk] at hQk; cases hQk

private theorem openPath_no_falsified_of_inv {h : Nat} (hh : 2 ≤ h) (s : LinSepState h hh)
    (hinv : linSepInv hh s) :
    CNF.hasFalsifiedClause s.assign (linSepCNF h (by omega)) = false := by
  have hh1 : 1 ≤ h := by omega
  let G := PNP.pyrPebDAG h hh1
  by_contra hne
  have htrue : CNF.hasFalsifiedClause s.assign (linSepCNF h hh1) = true := by
    cases hb : CNF.hasFalsifiedClause s.assign (linSepCNF h hh1)
    · rw [hb] at hne; exact False.elim (hne rfl)
    · rfl
  simp only [CNF.hasFalsifiedClause, List.any_eq_true] at htrue
  obtain ⟨c, hc_mem, hc_fal⟩ := htrue
  have hfal := (PNP.PigeonholeTreeResolution.Clause.falsifiedBy_iff s.assign c).mp hc_fal
  have hwVerts_inv := hinv.2.2.2.2.2.2.2.2.2.1
  rcases List.mem_append.mp hc_mem with hpeb | hres
  · rcases List.mem_append.mp hpeb with hver | hsink
    · obtain ⟨u, _, hc_u⟩ := List.mem_flatMap.mp hver
      let u' := flipVert h u
      have hu_eq : u = flipVert h u' := (flipVert_flipVert h u).symm
      dsimp only [pebOrVertexClauses] at hc_u
      cases hp : G.parents u with
      | none =>
          rw [hp] at hc_u
          have hceq : c = orPairClause (G := G) u := List.mem_singleton.mp hc_u
          subst hceq
          have hx : s.assign (vertVar h hh1 u' false) = some false := by
            have := hfal ⟨PNP.xorVarX (G := G) u, true⟩ List.mem_cons_self
            dsimp only [vertVar, G] at this ⊢
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true] at this ⊢
            rwa [← hu_eq]
          have hy : s.assign (vertVar h hh1 u' true) = some false := by
            have := hfal ⟨PNP.xorVarY (G := G) u, true⟩
              (List.mem_cons_of_mem _ List.mem_cons_self)
            dsimp only [vertVar, G] at this ⊢
            simp only [↓reduceIte, Bool.not_true] at this ⊢
            rwa [← hu_eq]
          have hp' : (PNP.pyrPebDAG h hh1).parents (flipVert h u') = none := by
            dsimp only [G] at hp; rw [← hu_eq]; exact hp
          have hrow : pyrRow u' = h - 1 := (pyrVert_none_iff_row_last u').mp hp'
          have hne0 : u'.val ≠ 0 := fun hz => by
            have := pyrRow_zero u' hz; omega
          have hmem : u' ∈ s.wVerts := hinv.2.2.2.2.2.2.2.1 u' hne0 hx hy
          have hlt := (hwVerts_inv u' hmem).1
          omega
      | some uw =>
          obtain ⟨p₁, p₂⟩ := uw
          rw [hp] at hc_u
          obtain ⟨a₁, a₂, hceq⟩ : ∃ a₁ a₂, c = pebOrPropClause p₁ p₂ u a₁ a₂ := by
            rcases List.mem_cons.mp hc_u with h0 | hc_u
            · exact ⟨false, false, h0⟩
            · rcases List.mem_cons.mp hc_u with h1 | hc_u
              · exact ⟨false, true, h1⟩
              · rcases List.mem_cons.mp hc_u with h2 | hc_u
                · exact ⟨true, false, h2⟩
                · exact ⟨true, true, List.mem_singleton.mp hc_u⟩
          subst hceq
          have hx : s.assign (vertVar h hh1 u' false) = some false := by
            have := hfal ⟨PNP.xorVarX (G := G) u, true⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            simpa [vertVar, G, hu_eq] using this
          have hy : s.assign (vertVar h hh1 u' true) = some false := by
            have := hfal ⟨PNP.xorVarY (G := G) u, true⟩
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ List.mem_cons_self)))
            simpa [vertVar, G, hu_eq] using this
          have hmem : u' ∈ s.wVerts := by
            by_cases hz : u'.val = 0
            · have : u' = ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩ := Fin.ext hz
              rw [this]; exact hinv.2.2.2.1
            · exact hinv.2.2.2.2.2.2.2.1 u' hz hx hy
          obtain ⟨col, hopen⟩ := (hwVerts_inv u' hmem).2.1
          obtain ⟨hlt, hc_le, hp₁, hp₂⟩ := pyrParents_flipVert hp
          have hp₁_flip : flipVert h (flipVert h p₁) = p₁ := flipVert_flipVert h p₁
          have hp₂_flip : flipVert h (flipVert h p₂) = p₂ := flipVert_flipVert h p₂
          have hp₁_mem : s.assign (vertVar h hh1 (flipVert h p₁) a₁) = some true := by
            have := hfal (xorBitLit p₁ a₁ false) List.mem_cons_self
            cases a₁ <;>
              (dsimp only [vertVar, xorBitLit, G] at this ⊢;
               simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at this ⊢;
               rw [hp₁_flip]; exact this)
          have hp₂_mem : s.assign (vertVar h hh1 (flipVert h p₂) a₂) = some true := by
            have := hfal (xorBitLit p₂ a₂ false) (List.mem_cons_of_mem _ List.mem_cons_self)
            cases a₂ <;>
              (dsimp only [vertVar, xorBitLit, G] at this ⊢;
               simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at this ⊢;
               rw [hp₂_flip]; exact this)
          have hstep := hopen.2.1 (pyrRow u') (Nat.le_refl _) hlt
          rw [hopen.1] at hstep
          have hParentContra : ∀ {p : Fin (Tri h)} {a : Bool} {k : Nat} (hk : k ≤ pyrRow u' + 1),
              s.assign (vertVar h hh1 (flipVert h p) a) = some true →
              col (pyrRow u' + 1) = k →
              flipVert h p = PNP.TreeCPDensityCore.pyrIdx h (pyrRow u' + 1) k hlt hk → False := by
            intro p a k hk hp_mem hcol_k hp_eq
            let ci := flipVert h p
            have hblki : s.blk ci = true := hinv.2.2.2.2.2.1 ci a hp_mem
            have hpaidi : s.paid ci = false := by
              have hci := (hopen.2.2 (pyrRow u' + 1) hlt (by omega)).2
              have hidxi : PNP.TreeCPDensityCore.pyrIdx h (pyrRow u' + 1) (col (pyrRow u' + 1))
                  hlt (hopen.2.2 (pyrRow u' + 1) hlt (by omega)).1 = ci :=
                (Fin.ext (by dsimp only [PNP.TreeCPDensityCore.pyrIdx]; rw [hcol_k])).trans hp_eq.symm
              rwa [hidxi] at hci
            have hrc := PNP.TreeCPDensityCore.pyrIdx_inj (hp_eq.symm.trans (pyrIdx_pyrRowCol ci).symm)
            have hopeni : PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid (pyrRow ci) (pyrCol ci) col := by
              rw [← hrc.1, ← hrc.2, ← hcol_k]
              exact openPath_shift_suffix hopen hlt (Nat.le_succ (pyrRow u'))
            exact hinv.2.2.1 ci hblki hpaidi col hopeni
          rcases hstep with hcol1 | hcol2
          · exact hParentContra (Nat.le_succ_of_le hc_le) hp₁_mem hcol1 hp₁
          · exact hParentContra (Nat.add_le_add_right hc_le 1) hp₂_mem hcol2 hp₂
    · let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
      dsimp only [pebOrSinkClauses] at hsink
      rcases List.mem_cons.mp hsink with hx | hy
      · have hx' : c = [⟨PNP.xorVarX (G := G) G.sink, false⟩] := hx
        subst hx'
        have hf := hfal ⟨PNP.xorVarX (G := G) G.sink, false⟩ (List.mem_cons_self)
        have hf' : s.assign (vertVar h hh1 sink false) = some true := by
          have : G.sink = flipVert h sink := by
            rw [← pyrVert_zero h hh1]; rfl
          simpa [vertVar, G, this] using hf
        exact (hinv.2.2.2.2.1 sink rfl).2.1 hf'
      · have hy' : c = [⟨PNP.xorVarY (G := G) G.sink, false⟩] := List.mem_singleton.mp hy
        subst hy'
        have hf := hfal ⟨PNP.xorVarY (G := G) G.sink, false⟩ (List.mem_cons_self)
        have hf' : s.assign (vertVar h hh1 sink true) = some true := by
          have : G.sink = flipVert h sink := by
            rw [← pyrVert_zero h hh1]; rfl
          simpa [vertVar, G, this] using hf
        exact (hinv.2.2.2.2.1 sink rfl).2.2 hf'
  · obtain ⟨v, _, hres_v⟩ := List.mem_flatMap.mp hres
    obtain ⟨sc, _, hres_sc⟩ := List.mem_flatMap.mp hres_v
    have hceq : ∃ b, c = resetToSourceClause h hh1 v sc b := by
      rcases List.mem_cons.mp hres_sc with h0 | h1
      · exact ⟨false, h0⟩
      · exact ⟨true, List.mem_singleton.mp h1⟩
    obtain ⟨b, rfl⟩ := hceq
    let sVert := pyrVert h hh1 (h - 1) sc.val (by omega) (by omega)
    let s' := flipVert h sVert
    have hs'_eq : sVert = flipVert h s' := (flipVert_flipVert h sVert).symm
    have hx : s.assign (vertVar h hh1 s' false) = some false := by
      have := hfal ⟨PNP.xorVarX (G := G) sVert, true⟩
        (List.mem_cons_of_mem _ List.mem_cons_self)
      simpa [vertVar, G, hs'_eq] using this
    have hy : s.assign (vertVar h hh1 s' true) = some false := by
      have := hfal ⟨PNP.xorVarY (G := G) sVert, true⟩
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      simpa [vertVar, G, hs'_eq] using this
    have hrow : pyrRow s' = h - 1 := by
      have hidx : PNP.TreeCPDensityCore.pyrIdx h (h - 1) sc.val (by omega) (by omega) =
          PNP.TreeCPDensityCore.pyrIdx h (pyrRow s') (pyrCol s')
            (PNP.pyrCoords h s'.val s'.isLt).2.1
            (PNP.pyrCoords h s'.val s'.isLt).2.2.1 := by
        rw [pyrIdx_pyrRowCol s']; dsimp only [s', sVert, pyrVert]; rw [flipVert_flipVert]
      exact (PNP.TreeCPDensityCore.pyrIdx_inj hidx).1.symm
    have hne0 : s'.val ≠ 0 := fun hz => by
      have := pyrRow_zero s' hz; omega
    have hmem : s' ∈ s.wVerts := hinv.2.2.2.2.2.2.2.1 s' hne0 hx hy
    have hlt := (hwVerts_inv s' hmem).1
    omega

private def linSepInit (h : Nat) (hh : 2 ≤ h) : LinSepState h hh where
  assign := emptyAssign (2 * Tri h)
  blk := fun _ => false
  paid := fun _ => false
  budget := fun _ => false
  wVerts := [⟨0, PNP.TreeCPDensityCore.tri_pos (by omega : 1 ≤ h)⟩]
  costNum := 1
  costDen := 1
  costDenPos := Nat.zero_lt_one

private theorem linSepInit_inv (h : Nat) (hh : 2 ≤ h) : linSepInv hh (linSepInit h hh) := by
  have hh1 : 1 ≤ h := by omega
  let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
  dsimp only [linSepInv, linSepInit, emptyAssign]
  refine ⟨(fun _ hp => by cases hp), (fun _ hp => by cases hp),
    (fun _ hb => by cases hb), List.mem_cons_self,
    (fun _ _ => ⟨rfl, (fun h1 => by cases h1), (fun h1 => by cases h1)⟩),
    (fun _ _ h1 => by cases h1), (fun _ hb => by cases hb),
    (fun _ _ h1 _ => by cases h1), (fun _ _ _ ⟨_, h1⟩ => by cases h1), ?_, ?_⟩
  · intro w hw
    have hweq : w = sink := List.mem_singleton.mp hw
    subst hweq
    have hs0_r : pyrRow sink = 0 := pyrRow_zero sink rfl
    have hs0_c : pyrCol sink = 0 := pyrCol_zero sink rfl
    refine ⟨by omega, ?_, ?_⟩
    · refine ⟨fun _ => 0, ?_⟩
      rw [hs0_r, hs0_c]
      exact ⟨rfl, fun _ _ _ => Or.inl rfl, fun r _ _ => ⟨Nat.zero_le r, rfl⟩⟩
    · intro col hopen
      have hc0 : col 0 = 0 := hopen.1
      have hc_eq : PNP.TreeCPDensityCore.pyrIdx h 0 (col 0) (by omega)
          (hopen.2.2 0 (by omega) (Nat.le_refl 0)).1 = sink :=
        Fin.ext (by simp [PNP.TreeCPDensityCore.pyrIdx, hc0, sink])
      have hp0 := (hopen.2.2 0 (by omega) (Nat.le_refl 0)).2
      rw [hc_eq] at hp0
      simp only [PNP.TreeCPDensityCore.insertBset, ↓reduceIte] at hp0
      cases hp0
  · have hb0 : PNP.TreeCPDensityCore.bsetCard (fun _ : Fin (Tri h) => false) = 0 := by
      dsimp only [PNP.TreeCPDensityCore.bsetCard]
      simp
    simp only [hb0, Nat.pow_zero, Nat.mul_one, Nat.le_refl]

private noncomputable def linSepDelayer (h : Nat) (hh : 2 ≤ h) :
    PNP.AsymmetricProverDelayerCore.FracAsymDelayer (linSepCNF h (by omega)) (2 ^ (h - 1)) where
  State := LinSepState h hh
  assignOf := LinSepState.assign
  num := LinSepState.costNum
  den := LinSepState.costDen
  den_pos := LinSepState.costDenPos
  Inv := linSepInv hh
  no_falsified := fun s hs _ => openPath_no_falsified_of_inv hh s hs
  move := fun s hinv hgt var hnone => by
    have hh1 : 1 ≤ h := by omega
    obtain ⟨v, isY, rfl⟩ := vertVar_surj hh1 var
    let sink : Fin (Tri h) := ⟨0, PNP.TreeCPDensityCore.tri_pos hh1⟩
    by_cases htriv : v.val = 0 ∨ s.blk v = true
    · let s' : LinSepState h hh :=
        { s with assign := assignSet s.assign (vertVar h hh1 v isY) false }
      refine Or.inl ⟨s', ?_, rfl, Nat.le_refl _⟩
      refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hinv.2.2.2.1, ?_, ?_, ?_, ?_, ?_,
        hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2⟩
      · intro u hu; dsimp only [s']; have hu_s := hinv.2.2.2.2.1 u hu
        refine ⟨hu_s.1, ?_, ?_⟩
        · by_cases he : vertVar h hh1 u false = vertVar h hh1 v isY
          · rw [he, assignSet_self]; intro hx; cases hx
          · rw [assignSet_ne _ he]; exact hu_s.2.1
        · by_cases he : vertVar h hh1 u true = vertVar h hh1 v isY
          · rw [he, assignSet_self]; intro hx; cases hx
          · rw [assignSet_ne _ he]; exact hu_s.2.2
      · intro u bu hu; dsimp only [s'] at hu ⊢
        have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
          rw [he, assignSet_self] at hu; cases hu
        rw [assignSet_ne _ hne] at hu; exact hinv.2.2.2.2.2.1 u bu hu
      · intro u hbu; dsimp only [s'] at hbu ⊢
        obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.2.1 u hbu
        have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
          rw [he, hnone] at hsu; cases hsu
        exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
      · intro u hu hfx hfy; dsimp only [s'] at hfx hfy ⊢
        have hne : u ≠ v := by
          rcases htriv with hv0 | hblkV
          · exact fun huv => hu (huv ▸ hv0)
          · intro huv
            obtain ⟨bv, hbv⟩ := hinv.2.2.2.2.2.2.1 v hblkV
            have hbv_ne : bv ≠ isY := fun he => by rw [he, hnone] at hbv; cases hbv
            have hneV : vertVar h hh1 u bv ≠ vertVar h hh1 v isY :=
              fun he => hbv_ne (vertVar_inj he).2
            cases bv
            · rw [assignSet_ne _ hneV, huv] at hfx; rw [hfx] at hbv; cases hbv
            · rw [assignSet_ne _ hneV, huv] at hfy; rw [hfy] at hbv; cases hbv
        rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfx
        rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfy
        exact hinv.2.2.2.2.2.2.2.1 u hu hfx hfy
      · intro u hu hbu ⟨bu, hsu⟩; dsimp only [s'] at hbu hsu ⊢
        have hne : u ≠ v := by
          rcases htriv with hv0 | hblkV
          · exact fun huv => hu (huv ▸ hv0)
          · exact fun huv => by rw [huv, hblkV] at hbu; cases hbu
        rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hsu
        exact hinv.2.2.2.2.2.2.2.2.1 u hu hbu ⟨bu, hsu⟩
    · have hv0 : v.val ≠ 0 := fun h => htriv (Or.inl h)
      have hblkV : ¬ s.blk v = true := fun h => htriv (Or.inr h)
      · have hblkV_f : s.blk v = false := Bool.eq_false_iff.mpr hblkV
        have hpaidV_f : s.paid v = false := by
          cases hp : s.paid v
          · rfl
          · exfalso; exact hblkV (hinv.1 v hp)
        by_cases hopenV : ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h s.paid
            (pyrRow v) (pyrCol v) col
        · by_cases hblkW : ∃ w ∈ s.wVerts, ∀ col,
              PNP.TreeCPDensityCore.IsOpenPathFrom h (PNP.TreeCPDensityCore.insertBset s.paid v)
                (pyrRow w) (pyrCol w) col → False
          · obtain ⟨w, hw_mem, hw_blk⟩ := hblkW
            have hv_row_lt : pyrRow v < h - 1 := by
              have hr_lt : pyrRow v < h := (PNP.pyrCoords h v.val v.isLt).2.1
              by_contra hge
              have hvsrc : pyrRow v = h - 1 := by omega
              obtain ⟨col, hcol⟩ := not_blocked_of_cost_lt hh s hinv hgt v hvsrc w hw_mem
              exact hw_blk col hcol
            have hw_anc_sink : ∀ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
                (PNP.TreeCPDensityCore.insertBset s.paid v) 0 0 col → False := by
              have hwa := (hinv.2.2.2.2.2.2.2.2.2.1 w hw_mem).2.2
              have hwb := openPath_avoid_insert_blocks
                (anc := sink) (w := w) (v := v)
                (by rw [pyrRow_zero sink rfl, pyrCol_zero sink rfl]; exact hwa)
                hw_blk
              rw [pyrRow_zero sink rfl, pyrCol_zero sink rfl] at hwb
              exact hwb
            let wVerts' :=
              if s.assign (vertVar h hh1 v (!isY)) = some false then v :: s.wVerts else s.wVerts
            let s' : LinSepState h hh :=
              { s with
                assign := assignSet s.assign (vertVar h hh1 v isY) false
                wVerts := wVerts' }
            refine Or.inl ⟨s', ?_, rfl, Nat.le_refl _⟩
            have hsubW : ∀ x ∈ s.wVerts, x ∈ wVerts' := fun x hx => by
              dsimp only [wVerts']; split
              · exact List.mem_cons_of_mem v hx
              · exact hx
            refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, hsubW sink hinv.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_,
              hinv.2.2.2.2.2.2.2.2.2.2⟩
            · intro u hu
              dsimp only [s']
              have hne : u ≠ v := fun huv => hv0 (huv ▸ hu)
              have hneF : vertVar h hh1 u false ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
              have hneT : vertVar h hh1 u true ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
              have hu_s := hinv.2.2.2.2.1 u hu
              exact ⟨hu_s.1, by rw [assignSet_ne _ hneF]; exact hu_s.2.1,
                by rw [assignSet_ne _ hneT]; exact hu_s.2.2⟩
            · intro u bu hu
              dsimp only [s'] at hu ⊢
              have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                rw [he, assignSet_self] at hu; cases hu
              rw [assignSet_ne _ hne] at hu
              exact hinv.2.2.2.2.2.1 u bu hu
            · intro u hbu
              dsimp only [s'] at hbu ⊢
              obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.2.1 u hbu
              have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                rw [he, hnone] at hsu; cases hsu
              exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
            · intro u hu hfx hfy
              dsimp only [s'] at hfx hfy ⊢
              by_cases huv : u = v
              · subst huv
                have hother : s.assign (vertVar h hh1 u (!isY)) = some false := by
                  cases isY
                  · simp only [Bool.not_false] at hfy ⊢
                    rw [assignSet_ne _ (fun he => by cases (vertVar_inj he).2)] at hfy; exact hfy
                  · simp only [Bool.not_true] at hfx ⊢
                    rw [assignSet_ne _ (fun he => by cases (vertVar_inj he).2)] at hfx; exact hfx
                dsimp only [wVerts']; simp only [hother, ↓reduceIte]; exact List.mem_cons_self
              · have hneF : vertVar h hh1 u false ≠ vertVar h hh1 v isY :=
                  fun he => huv (vertVar_inj he).1
                have hneT : vertVar h hh1 u true ≠ vertVar h hh1 v isY :=
                  fun he => huv (vertVar_inj he).1
                rw [assignSet_ne _ hneF] at hfx
                rw [assignSet_ne _ hneT] at hfy
                exact hsubW u (hinv.2.2.2.2.2.2.2.1 u hu hfx hfy)
            · intro u hu hbu ⟨bu, hsu⟩
              dsimp only [s'] at hbu hsu ⊢
              by_cases huv : u = v
              · subst huv
                exact Or.inr ⟨w, hsubW w hw_mem, hw_blk⟩
              · have hneB : vertVar h hh1 u bu ≠ vertVar h hh1 v isY :=
                  fun he => huv (vertVar_inj he).1
                rw [assignSet_ne _ hneB] at hsu
                rcases hinv.2.2.2.2.2.2.2.2.1 u hu hbu ⟨bu, hsu⟩ with hb | ⟨w', hw', hbw'⟩
                · exact Or.inl hb
                · exact Or.inr ⟨w', hsubW w' hw', hbw'⟩
            · intro x hx
              dsimp only [s', wVerts'] at hx ⊢
              split at hx
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨hv_row_lt, hopenV, hw_anc_sink⟩
                · exact hinv.2.2.2.2.2.2.2.2.2.1 x hx'
              · exact hinv.2.2.2.2.2.2.2.2.2.1 x hx
          · have hnotBlkW : ∀ w ∈ s.wVerts, ∃ col, PNP.TreeCPDensityCore.IsOpenPathFrom h
                (PNP.TreeCPDensityCore.insertBset s.paid v) (pyrRow w) (pyrCol w) col := by
              intro w hw
              by_contra hnoneW
              exact hblkW ⟨w, hw, fun col hc => hnoneW ⟨col, hc⟩⟩
            by_cases hotherF : s.assign (vertVar h hh1 v (!isY)) = some false
            · have hbudV : s.budget v = true := by
                rcases hinv.2.2.2.2.2.2.2.2.1 v hv0 hblkV_f ⟨!isY, hotherF⟩ with hb | hbw
                · exact hb
                · exfalso; exact hblkW hbw
              let blk' := PNP.TreeCPDensityCore.insertBset s.blk v
              let paid' := PNP.TreeCPDensityCore.insertBset s.paid v
              let s' : LinSepState h hh :=
                { s with
                  assign := assignSet s.assign (vertVar h hh1 v isY) true
                  blk := blk'
                  paid := paid' }
              refine Or.inr (Or.inl ⟨s', ?_, rfl, Nat.le_refl _⟩)
              have hpaid_imp : ∀ x, s.paid x = true → paid' x = true := fun x hx => by
                dsimp only [paid', PNP.TreeCPDensityCore.insertBset]
                split <;> [rfl; exact hx]
              refine ⟨?_, ?_, ?_, hinv.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2.2.2⟩
              · intro u hu
                dsimp only [s', paid', blk', PNP.TreeCPDensityCore.insertBset] at hu ⊢
                split at hu
                · split; rfl; rename_i hne; exact False.elim (hne (by assumption))
                · split; rfl; exact hinv.1 u hu
              · intro u hu
                dsimp only [s', paid', PNP.TreeCPDensityCore.insertBset] at hu ⊢
                split at hu
                · rename_i hequ; subst hequ; exact hbudV
                · exact hinv.2.1 u hu
              · intro u hbu hpu col hopen
                dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset] at hbu
                dsimp only [s', paid', PNP.TreeCPDensityCore.insertBset] at hpu
                split at hbu
                · rename_i hequ; subst hequ
                  simp only [↓reduceIte] at hpu; cases hpu
                · split at hpu
                  · cases hpu
                  · exact hinv.2.2.1 u hbu hpu col
                      ⟨hopen.1, hopen.2.1, fun r hr hge =>
                        ⟨(hopen.2.2 r hr hge).1, by
                          have hp_eq := (hopen.2.2 r hr hge).2
                          dsimp only [s', paid', PNP.TreeCPDensityCore.insertBset] at hp_eq
                          split at hp_eq <;> [cases hp_eq; exact hp_eq]⟩⟩
              · intro u hu
                dsimp only [s']
                have hne : u ≠ v := fun huv => hv0 (huv ▸ hu)
                have hneF : vertVar h hh1 u false ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
                have hneT : vertVar h hh1 u true ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
                have hu_s := hinv.2.2.2.2.1 u hu
                refine ⟨?_, ?_, ?_⟩
                · dsimp only [blk', PNP.TreeCPDensityCore.insertBset]
                  simp only [hne, ↓reduceIte]; exact hu_s.1
                · rw [assignSet_ne _ hneF]; exact hu_s.2.1
                · rw [assignSet_ne _ hneT]; exact hu_s.2.2
              · intro u bu hu
                dsimp only [s'] at hu ⊢
                by_cases he : vertVar h hh1 u bu = vertVar h hh1 v isY
                · have huv := (vertVar_inj he).1
                  subst huv
                  dsimp only [blk', PNP.TreeCPDensityCore.insertBset]; simp only [↓reduceIte]
                · rw [assignSet_ne _ he] at hu
                  have hbu := hinv.2.2.2.2.2.1 u bu hu
                  dsimp only [blk', PNP.TreeCPDensityCore.insertBset]
                  split <;> [rfl; exact hbu]
              · intro u hbu
                dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset] at hbu ⊢
                split at hbu
                · rename_i hequ; subst hequ
                  exact ⟨isY, assignSet_self _ _ _⟩
                · obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.2.1 u hbu
                  have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                    rw [he, hnone] at hsu; cases hsu
                  exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
              · intro u hu hfx hfy
                dsimp only [s'] at hfx hfy ⊢
                have hne : u ≠ v := by
                  rintro rfl
                  cases isY
                  · rw [assignSet_self] at hfx; cases hfx
                  · rw [assignSet_self] at hfy; cases hfy
                have hneF : vertVar h hh1 u false ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
                have hneT : vertVar h hh1 u true ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
                rw [assignSet_ne _ hneF] at hfx
                rw [assignSet_ne _ hneT] at hfy
                exact hinv.2.2.2.2.2.2.2.1 u hu hfx hfy
              · intro u hu hbu ⟨bu, hsu⟩
                dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset] at hbu hsu ⊢
                have hne : u ≠ v := by
                  rintro rfl
                  simp only [↓reduceIte] at hbu; cases hbu
                have hne_blk : s.blk u = false := by
                  simp only [hne, ↓reduceIte] at hbu; exact hbu
                have hneB : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => hne (vertVar_inj he).1
                rw [assignSet_ne _ hneB] at hsu
                rcases hinv.2.2.2.2.2.2.2.2.1 u hu hne_blk ⟨bu, hsu⟩ with hb | ⟨w, hw, hbw⟩
                · exact Or.inl hb
                · exact Or.inr ⟨w, hw, openPath_insert_mono_block (fun x hx => by
                    dsimp only [PNP.TreeCPDensityCore.insertBset] at hx ⊢
                    split at hx
                    · rename_i hxu; dsimp only [paid', PNP.TreeCPDensityCore.insertBset]
                      rw [hxu]; simp only [↓reduceIte]
                    · dsimp only [paid', PNP.TreeCPDensityCore.insertBset]
                      split <;> [rfl; split <;> [rfl; exact hx]]) hbw⟩
              · intro w hw
                refine ⟨(hinv.2.2.2.2.2.2.2.2.2.1 w hw).1, hnotBlkW w hw, ?_⟩
                exact openPath_insert_mono_block (fun x hx => by
                  dsimp only [PNP.TreeCPDensityCore.insertBset] at hx ⊢
                  split at hx
                  · rename_i heqx; rw [heqx]; simp only [↓reduceIte]
                  · split <;> [rfl; exact hpaid_imp x hx]) (hinv.2.2.2.2.2.2.2.2.2.1 w hw).2.2
            · have hother_none : s.assign (vertVar h hh1 v (!isY)) = none := by
                cases hov : s.assign (vertVar h hh1 v (!isY)) with
                | none => rfl
                | some b =>
                    cases b
                    · exact False.elim (hotherF hov)
                    · exact False.elim (hblkV (hinv.2.2.2.2.2.1 v (!isY) hov))
              let budget' := PNP.TreeCPDensityCore.insertBset s.budget v
              let blk' := PNP.TreeCPDensityCore.insertBset s.blk v
              let paid' := PNP.TreeCPDensityCore.insertBset s.paid v
              let s₀ : LinSepState h hh :=
                { s with
                  assign := assignSet s.assign (vertVar h hh1 v isY) false
                  budget := budget'
                  costDen := 2 * s.costDen
                  costDenPos := by have := s.costDenPos; omega }
              let s₁ : LinSepState h hh :=
                { s with
                  assign := assignSet s.assign (vertVar h hh1 v isY) true
                  blk := blk'
                  paid := paid'
                  budget := budget'
                  costDen := 2 * s.costDen
                  costDenPos := by have := s.costDenPos; omega }
              let half : PNP.AsymmetricProverDelayerCore.PosFrac := ⟨1, 2, by decide⟩
              have hcost' : s.costNum * 2 ^ (PNP.TreeCPDensityCore.bsetCard budget') ≤ 2 * s.costDen := by
                have hcle := PNP.TreeCPDensityCore.bsetCard_insert_le s.budget v
                have hpow : 2 ^ (PNP.TreeCPDensityCore.bsetCard budget') ≤
                    2 ^ (PNP.TreeCPDensityCore.bsetCard s.budget + 1) :=
                  Nat.pow_le_pow_right (by decide) hcle
                rw [Nat.pow_succ] at hpow
                have hmul := Nat.mul_le_mul_left s.costNum hpow
                have hci := hinv.2.2.2.2.2.2.2.2.2.2
                nlinarith
              have hinv₀ : linSepInv hh s₀ := by
                refine ⟨hinv.1, fun u hu => by
                    dsimp only [s₀, budget', PNP.TreeCPDensityCore.insertBset] at hu ⊢
                    split <;> [rfl; exact hinv.2.1 u hu],
                  hinv.2.2.1, hinv.2.2.2.1, ?_, ?_, ?_, ?_, ?_, hinv.2.2.2.2.2.2.2.2.2.1, hcost'⟩
                · intro u hu; dsimp only [s₀]; have hu_s := hinv.2.2.2.2.1 u hu
                  have hne : u ≠ v := fun huv => hv0 (huv ▸ hu)
                  refine ⟨hu_s.1,
                    by rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)]; exact hu_s.2.1,
                    by rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)]; exact hu_s.2.2⟩
                · intro u bu hu; dsimp only [s₀] at hu ⊢
                  have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                    rw [he, assignSet_self] at hu; cases hu
                  rw [assignSet_ne _ hne] at hu; exact hinv.2.2.2.2.2.1 u bu hu
                · intro u hbu; dsimp only [s₀] at hbu ⊢
                  obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.2.1 u hbu
                  have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                    rw [he, hnone] at hsu; cases hsu
                  exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
                · intro u hu hfx hfy; dsimp only [s₀] at hfx hfy ⊢
                  have hne : u ≠ v := by
                    rintro rfl; cases isY
                    · simp only [Bool.not_false] at hother_none
                      rw [assignSet_ne _ (fun he => by cases (vertVar_inj he).2), hother_none] at hfy
                      cases hfy
                    · simp only [Bool.not_true] at hother_none
                      rw [assignSet_ne _ (fun he => by cases (vertVar_inj he).2), hother_none] at hfx
                      cases hfx
                  rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfx
                  rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfy
                  exact hinv.2.2.2.2.2.2.2.1 u hu hfx hfy
                · intro u hu hbu ⟨bu, hsu⟩; dsimp only [s₀] at hbu hsu ⊢
                  by_cases huv : u = v
                  · subst huv; exact Or.inl (by simp [budget', PNP.TreeCPDensityCore.insertBset])
                  · rw [assignSet_ne _ (fun he => huv (vertVar_inj he).1)] at hsu
                    rcases hinv.2.2.2.2.2.2.2.2.1 u hu hbu ⟨bu, hsu⟩ with hb | hbw
                    · exact Or.inl (by
                        dsimp only [budget', PNP.TreeCPDensityCore.insertBset]
                        split <;> [rfl; exact hb])
                    · exact Or.inr hbw
              have hinv₁ : linSepInv hh s₁ := by
                have hpaid_imp : ∀ x, s.paid x = true → paid' x = true := fun x hx => by
                  dsimp only [paid', PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hx]
                refine ⟨?_, ?_, ?_, hinv.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, hcost'⟩
                · intro u hu; dsimp only [s₁, paid', blk', PNP.TreeCPDensityCore.insertBset] at hu ⊢
                  split at hu
                  · split; rfl; rename_i hne; exact False.elim (hne (by assumption))
                  · split; rfl; exact hinv.1 u hu
                · intro u hu; dsimp only [s₁, paid', budget', PNP.TreeCPDensityCore.insertBset] at hu ⊢
                  split at hu
                  · split; rfl; rename_i hne; exact False.elim (hne (by assumption))
                  · split; rfl; exact hinv.2.1 u hu
                · intro u hbu hpu col hopen
                  dsimp only [s₁, blk', PNP.TreeCPDensityCore.insertBset] at hbu
                  dsimp only [s₁, paid', PNP.TreeCPDensityCore.insertBset] at hpu
                  split at hbu
                  · rename_i hequ; subst hequ; simp only [↓reduceIte] at hpu; cases hpu
                  · split at hpu
                    · cases hpu
                    · exact hinv.2.2.1 u hbu hpu col ⟨hopen.1, hopen.2.1, fun r hr hge =>
                        ⟨(hopen.2.2 r hr hge).1, by
                          have hp_eq := (hopen.2.2 r hr hge).2
                          dsimp only [s₁, paid', PNP.TreeCPDensityCore.insertBset] at hp_eq
                          split at hp_eq <;> [cases hp_eq; exact hp_eq]⟩⟩
                · intro u hu; dsimp only [s₁]; have hu_s := hinv.2.2.2.2.1 u hu
                  have hne : u ≠ v := fun huv => hv0 (huv ▸ hu)
                  refine ⟨(by
                      dsimp only [blk', PNP.TreeCPDensityCore.insertBset]
                      simp only [hne, ↓reduceIte]; exact hu_s.1),
                    (by rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)]; exact hu_s.2.1),
                    (by rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)]; exact hu_s.2.2)⟩
                · intro u bu hu; dsimp only [s₁] at hu ⊢
                  by_cases he : vertVar h hh1 u bu = vertVar h hh1 v isY
                  · have huv := (vertVar_inj he).1; subst huv
                    dsimp only [blk', PNP.TreeCPDensityCore.insertBset]; simp only [↓reduceIte]
                  · rw [assignSet_ne _ he] at hu
                    have hbu := hinv.2.2.2.2.2.1 u bu hu
                    dsimp only [blk', PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hbu]
                · intro u hbu; dsimp only [s₁, blk', PNP.TreeCPDensityCore.insertBset] at hbu ⊢
                  split at hbu
                  · rename_i hequ; subst hequ; exact ⟨isY, assignSet_self _ _ _⟩
                  · obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.2.1 u hbu
                    have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                      rw [he, hnone] at hsu; cases hsu
                    exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
                · intro u hu hfx hfy; dsimp only [s₁] at hfx hfy ⊢
                  have hne : u ≠ v := by
                    rintro rfl; cases isY
                    · rw [assignSet_self] at hfx; cases hfx
                    · rw [assignSet_self] at hfy; cases hfy
                  rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfx
                  rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfy
                  exact hinv.2.2.2.2.2.2.2.1 u hu hfx hfy
                · intro u hu hbu ⟨bu, hsu⟩
                  dsimp only [s₁, blk', PNP.TreeCPDensityCore.insertBset] at hbu hsu ⊢
                  have hne : u ≠ v := fun he => by subst he; simp only [↓reduceIte] at hbu; cases hbu
                  have hne_blk : s.blk u = false := by simp only [hne, ↓reduceIte] at hbu; exact hbu
                  rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hsu
                  rcases hinv.2.2.2.2.2.2.2.2.1 u hu hne_blk ⟨bu, hsu⟩ with hb | ⟨w, hw, hbw⟩
                  · exact Or.inl (by
                      dsimp only [budget', PNP.TreeCPDensityCore.insertBset]
                      split <;> [rfl; exact hb])
                  · exact Or.inr ⟨w, hw, openPath_insert_mono_block (fun x hx => by
                      dsimp only [PNP.TreeCPDensityCore.insertBset] at hx ⊢
                      split at hx
                      · rename_i hxu; dsimp only [paid', PNP.TreeCPDensityCore.insertBset]
                        rw [hxu]; simp only [↓reduceIte]
                      · dsimp only [paid', PNP.TreeCPDensityCore.insertBset]
                        split <;> [rfl; split <;> [rfl; exact hx]]) hbw⟩
                · intro w hw
                  refine ⟨(hinv.2.2.2.2.2.2.2.2.2.1 w hw).1, hnotBlkW w hw, ?_⟩
                  exact openPath_insert_mono_block (fun x hx => by
                    dsimp only [PNP.TreeCPDensityCore.insertBset] at hx ⊢
                    split at hx
                    · rename_i heqx; rw [heqx]; simp only [↓reduceIte]
                    · split <;> [rfl; exact hpaid_imp x hx]) (hinv.2.2.2.2.2.2.2.2.2.1 w hw).2.2
              refine Or.inr (Or.inr ⟨s₀, s₁, half, half, hinv₀, hinv₁, rfl, rfl, by decide,
                Nat.le_of_eq (by show 1 * s.costNum * (2 * s.costDen) = 2 * s.costNum * s.costDen; ac_rfl),
                Nat.le_of_eq (by show 1 * s.costNum * (2 * s.costDen) = 2 * s.costNum * s.costDen; ac_rfl)⟩)
        · let blk' := PNP.TreeCPDensityCore.insertBset s.blk v
          let s' : LinSepState h hh :=
            { s with assign := assignSet s.assign (vertVar h hh1 v isY) true, blk := blk' }
          refine Or.inr (Or.inl ⟨s', ?_, rfl, Nat.le_refl _⟩)
          refine ⟨fun u hu => by
              dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hinv.1 u hu],
            hinv.2.1, ?_, hinv.2.2.2.1, ?_, ?_, ?_, ?_, ?_,
            hinv.2.2.2.2.2.2.2.2.2.1, hinv.2.2.2.2.2.2.2.2.2.2⟩
          · intro u hbu hpu col hopen
            dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset] at hbu
            split at hbu
            · rename_i hequ; subst hequ; exact hopenV ⟨col, hopen⟩
            · exact hinv.2.2.1 u hbu hpu col hopen
          · intro u hu; dsimp only [s']; have hu_s := hinv.2.2.2.2.1 u hu
            have hne : u ≠ v := fun huv => hv0 (huv ▸ hu)
            refine ⟨(by dsimp only [blk', PNP.TreeCPDensityCore.insertBset]; simp only [hne, ↓reduceIte]; exact hu_s.1),
              (by rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)]; exact hu_s.2.1),
              (by rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)]; exact hu_s.2.2)⟩
          · intro u bu hu; dsimp only [s'] at hu ⊢
            by_cases he : vertVar h hh1 u bu = vertVar h hh1 v isY
            · have huv := (vertVar_inj he).1; subst huv
              dsimp only [blk', PNP.TreeCPDensityCore.insertBset]; simp only [↓reduceIte]
            · rw [assignSet_ne _ he] at hu
              have hbu := hinv.2.2.2.2.2.1 u bu hu
              dsimp only [blk', PNP.TreeCPDensityCore.insertBset]; split <;> [rfl; exact hbu]
          · intro u hbu; dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset] at hbu ⊢
            split at hbu
            · rename_i hequ; subst hequ; exact ⟨isY, assignSet_self _ _ _⟩
            · obtain ⟨bu, hsu⟩ := hinv.2.2.2.2.2.2.1 u hbu
              have hne : vertVar h hh1 u bu ≠ vertVar h hh1 v isY := fun he => by
                rw [he, hnone] at hsu; cases hsu
              exact ⟨bu, by rw [assignSet_ne _ hne]; exact hsu⟩
          · intro u hu hfx hfy; dsimp only [s'] at hfx hfy ⊢
            have hne : u ≠ v := by
              rintro rfl; cases isY
              · rw [assignSet_self] at hfx; cases hfx
              · rw [assignSet_self] at hfy; cases hfy
            rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfx
            rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hfy
            exact hinv.2.2.2.2.2.2.2.1 u hu hfx hfy
          · intro u hu hbu ⟨bu, hsu⟩
            dsimp only [s', blk', PNP.TreeCPDensityCore.insertBset] at hbu hsu ⊢
            have hne : u ≠ v := fun he => by subst he; simp only [↓reduceIte] at hbu; cases hbu
            have hne_blk : s.blk u = false := by simp only [hne, ↓reduceIte] at hbu; exact hbu
            rw [assignSet_ne _ (fun he => hne (vertVar_inj he).1)] at hsu
            exact hinv.2.2.2.2.2.2.2.2.1 u hu hne_blk ⟨bu, hsu⟩

/-- **Exponential Tree-Resolution Lower Bound on `linSepCNF`:**
Every tree-like resolution refutation of `linSepCNF h hh` has at least `2 ^ (h - 1)` leaves
and nodes (Buresh-Oppenheim–Pitassi, *JSL* 2007, asymmetric Prover–Delayer method). -/
theorem linSepCNF_exp_treeRes_lower_bound (h : Nat) (hh : 1 ≤ h)
    (t : TreeResProof (linSepCNF h hh)) :
    2 ^ (h - 1) ≤ t.tree.leaves ∧ 2 ^ (h - 1) ≤ t.tree.size := by
  by_cases h2 : 2 ≤ h
  · exact PNP.AsymmetricProverDelayerCore.fracAsymDelayer_treeRes_lower_bound
      (linSepDelayer h h2) t (linSepInit h h2) (linSepInit_inv h h2) rfl (Nat.le_refl 1)
  · have h1 : h = 1 := by omega
    subst h1
    have h1l := PNP.PigeonholeTreeResolution.TreeResTree.one_le_leaves t.tree
    exact ⟨h1l, Nat.le_trans h1l (PNP.PigeonholeTreeResolution.TreeResTree.leaves_le_size t.tree)⟩

/-- **Separation Theorem (`LinearRes ⊈ TreeRes`):**
Tree-Like Resolution cannot polynomially simulate Linear Resolution. -/
theorem treeRes_not_p_simulates_linearRes : ¬ PSimulates treeResSystem linearResSystem := by
  rintro ⟨c, k, hsim⟩
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (3 * k) (c * 352 ^ k + 1)
  let h := m + 1
  have hh1 : 1 ≤ h := by omega
  obtain ⟨π, hπ⟩ := linSepCNF_poly_linearRes_refutation h hh1
  obtain ⟨t, ht⟩ := hsim π
  have hlb := linSepCNF_exp_treeRes_lower_bound h hh1 t
  have hcnf := cnfSize_linSepCNF_le h hh1
  have hm3 : h + 2 ≤ 2 * (m + 2) := by dsimp only [h]; omega
  have hcube : (h + 2) ^ 3 ≤ 8 * (m + 2) ^ 3 := by
    have h1 := Nat.pow_le_pow_left hm3 3
    rw [Nat.mul_pow] at h1
    exact h1
  have hone : 1 ≤ (h + 2) ^ 3 := Nat.one_le_pow _ _ (by omega)
  have hsq : (h + 1) ^ 2 ≤ (h + 2) ^ 3 := by
    calc (h + 1) ^ 2 ≤ (h + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = (h + 2) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (h + 2) ^ 2 * (h + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (h + 2) ^ 3 := by rfl
  have htri : 2 * Tri h ≤ (h + 2) ^ 3 := by
    have hdiv : 2 * Tri h ≤ h * (h + 1) := Nat.mul_div_le (h * (h + 1)) 2
    have hhm : h * (h + 1) ≤ (h + 1) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right (h + 1) (by omega)
    exact Nat.le_trans hdiv (Nat.le_trans hhm hsq)
  have hsum : π.size + cnfSize (linSepCNF h hh1) + 2 * Tri h + 2 ≤ 352 * (m + 2) ^ 3 := by
    have hπ' : π.size ≤ 10 * (h + 2) ^ 3 := Nat.le_trans hπ (Nat.mul_le_mul_left 10 hsq)
    omega
  have hpow_k : (π.size + cnfSize (linSepCNF h hh1) + 2 * Tri h + 2) ^ k ≤
      352 ^ k * (m + 2) ^ (3 * k) := by
    have h1 := Nat.pow_le_pow_left hsum k
    rw [Nat.mul_pow, ← Nat.pow_mul] at h1
    exact h1
  have ht_ub : t.tree.size ≤ c * 352 ^ k * (m + 2) ^ (3 * k) := by
    have hmul := Nat.mul_le_mul_left c hpow_k
    rw [← Nat.mul_assoc] at hmul
    exact Nat.le_trans ht hmul
  have hdom' : c * 352 ^ k * (m + 2) ^ (3 * k) < 2 ^ m := by
    rw [Nat.add_mul, Nat.one_mul] at hdom
    omega
  have hlb' : 2 ^ m ≤ t.tree.size := by simpa [h] using hlb.2
  omega

/-- **Strict Dominance `TreeRes ⊊_p LinearRes`:**
Linear Resolution `p`-simulates Tree-Like Resolution (`linearRes_p_simulates_treeRes`),
while Tree-Like Resolution cannot `p`-simulate Linear Resolution (via `linSepCNF`). -/
theorem treeRes_strictly_p_dominated_by_linearRes :
    PSimulates linearResSystem treeResSystem ∧
    ¬ PSimulates treeResSystem linearResSystem :=
  ⟨linearRes_p_simulates_treeRes, treeRes_not_p_simulates_linearRes⟩

/-! ## Section 4: Horn Completeness & 2-SAT Incompleteness (`UnitRes ≡_p InputRes`) -/

/-- A clause is Horn iff it contains at most one positive literal (`lt.sign = true`). -/
def IsHornClause {n : Nat} (c : Clause n) : Bool := (c.filter (fun lt => lt.sign)).length ≤ 1

/-- A CNF formula is Horn iff every member clause is a Horn clause. -/
def IsHornCNF {n : Nat} (cnf : CNF n) : Bool := cnf.all IsHornClause

/-- A CNF formula is a 2-CNF iff every clause has length at most `2`. -/
def Is2CNF {n : Nat} (cnf : CNF n) : Bool := cnf.all (fun c => decide (c.length ≤ 2))

private theorem bsetCard_le_vars {N : Nat} (S : Fin N → Bool) :
    PNP.TreeCPDensityCore.bsetCard S ≤ N := by
  have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
    ((List.finRange N).filter S) (List.finRange N) ((List.nodup_finRange N).filter _)
    fun _ hx => (List.mem_filter.mp hx).1
  simpa [PNP.TreeCPDensityCore.bsetCard, List.length_finRange] using hle

private def findFalsifiedClause {n : Nat} : CNF n → Assignment n → Option (Clause n)
  | [], _ => none
  | c :: cs, a => if c.eval a then findFalsifiedClause cs a else some c

private theorem findFalsifiedClause_none {n : Nat} (cnf : CNF n) (a : Assignment n)
    (h : findFalsifiedClause cnf a = none) : cnf.eval a = true := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      dsimp only [findFalsifiedClause] at h
      cases hc : c.eval a with
      | false => simp [hc] at h
      | true =>
          simp only [hc, ↓reduceIte] at h
          simp only [CNF.eval, List.all_cons, Bool.and_eq_true]
          exact ⟨hc, by simpa [CNF.eval] using ih h⟩

private theorem findFalsifiedClause_some {n : Nat} {cnf : CNF n} {a : Assignment n} {c : Clause n}
    (h : findFalsifiedClause cnf a = some c) : c ∈ cnf ∧ c.eval a = false := by
  induction cnf with
  | nil => simp [findFalsifiedClause] at h
  | cons d ds ih =>
      dsimp only [findFalsifiedClause] at h
      cases hd : d.eval a with
      | false =>
          simp only [hd, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
          subst h; exact ⟨List.mem_cons_self, hd⟩
      | true =>
          simp only [hd, ↓reduceIte] at h
          obtain ⟨hm, hev⟩ := ih h; exact ⟨List.mem_cons_of_mem _ hm, hev⟩

private structure HornState {n : Nat} (cnf : CNF n) where
  steps : List (UnitResStep n)
  valid : unitStepsValid cnf [] steps = true
  active : Fin n → Bool
  idxOf : Fin n → Nat
  active_ok : ∀ v : Fin n, active v = true →
    ∃ cu, GetElem?.getElem? (steps.map UnitResStep.clause) (idxOf v) = some cu ∧
      isUnitClause cu ⟨v, true⟩ = true

private structure HornClauseAcc {n : Nat} (cnf : CNF n) (c : Clause n)
    (active : Fin n → Bool) (idxOf : Fin n → Nat) where
  steps : List (UnitResStep n)
  ne : steps ≠ []
  valid : unitStepsValid cnf [] steps = true
  actIdx : ∀ v : Fin n, active v = true →
    ∃ cu, GetElem?.getElem? (steps.map UnitResStep.clause) (idxOf v) = some cu ∧
      isUnitClause cu ⟨v, true⟩ = true
  sub : ∀ lt ∈ (steps.getLast ne).clause, lt ∈ c

private theorem unitStepsValid_append_singleton {n : Nat} (cnf : CNF n)
    (steps : List (UnitResStep n)) (s : UnitResStep n) (hv : unitStepsValid cnf [] steps = true)
    (hs : s.isValid cnf (steps.map UnitResStep.clause) = true) :
    unitStepsValid cnf [] (steps ++ [s]) = true := by
  rw [unitStepsValid_append, hv, Bool.true_and, List.nil_append]; simp only [unitStepsValid, hs, Bool.and_true]

private theorem getElem?_map_append_left {α β : Type} (f : α → β) (xs ys : List α) {i : Nat} {y : β}
    (h : GetElem?.getElem? (xs.map f) i = some y) : GetElem?.getElem? ((xs ++ ys).map f) i = some y := by
  rw [List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

private theorem getLast_clause_getElem? {n : Nat} (steps : List (UnitResStep n)) (hne : steps ≠ []) :
    GetElem?.getElem? (steps.map UnitResStep.clause) (steps.length - 1) =
      some (steps.getLast hne).clause := by
  have hi : steps.length - 1 < (steps.map UnitResStep.clause).length := by
    simpa [List.length_map] using Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos
  rw [List.getElem?_eq_getElem hi, List.getElem_map, List.getLast_eq_getElem]

private def resolveNegVars {n : Nat} {cnf : CNF n} {c : Clause n}
    {active : Fin n → Bool} {idxOf : Fin n → Nat} :
    ∀ (us : List (Fin n)) (acc : HornClauseAcc cnf c active idxOf),
      (∀ lt ∈ (acc.steps.getLast acc.ne).clause, lt.sign = false → lt.var ∈ us) →
      (∀ u ∈ us, active u = true) →
      { out : HornClauseAcc cnf c active idxOf // ∀ lt ∈ (out.steps.getLast out.ne).clause, lt.sign = true }
  | [], acc, hneg, _ =>
      ⟨acc, fun lt hlt => by
        cases hs : lt.sign <;> [exact absurd (hneg lt hlt hs) List.not_mem_nil; rfl]⟩
  | u :: rest, acc, hneg, hact =>
      let cCurr := (acc.steps.getLast acc.ne).clause
      if hmem : ⟨u, false⟩ ∈ cCurr then
        let cu := (acc.steps.map UnitResStep.clause).getD (idxOf u) []
        have hcu_spec : GetElem?.getElem? (acc.steps.map UnitResStep.clause) (idxOf u) = some cu ∧
            isUnitClause cu ⟨u, true⟩ = true := by
          obtain ⟨cu', h1, h2⟩ := acc.actIdx u (hact u List.mem_cons_self)
          have hget : cu = cu' := by
            dsimp only [cu]; rw [List.getD_eq_getElem?_getD, h1]; rfl
          exact ⟨hget ▸ h1, hget ▸ h2⟩
        let cNext := exactResolvent cu cCurr u
        let sNew : UnitResStep n := .unitResolve u (idxOf u) (acc.steps.length - 1) cNext
        let accNext : HornClauseAcc cnf c active idxOf :=
          { steps := acc.steps ++ [sNew], ne := by simp
            valid := unitStepsValid_append_singleton cnf acc.steps sNew acc.valid <| by
              dsimp only [sNew, UnitResStep.isValid]
              rw [hcu_spec.1, getLast_clause_getElem? acc.steps acc.ne]
              simp only [Bool.and_eq_true, Bool.or_eq_true, hcu_spec.2, true_or, and_true]
              exact exactResValid_exactResolvent (isUnitClause_mem hcu_spec.2).1 hmem
            actIdx := fun v hv =>
              let ⟨cv, h1, h2⟩ := acc.actIdx v hv; ⟨cv, getElem?_map_append_left _ _ _ h1, h2⟩
            sub := fun lt hlt => by
              rw [show ((acc.steps ++ [sNew]).getLast (by simp)).clause = cNext by
                rw [getLast_append_singleton]; rfl] at hlt
              rcases (mem_exactResolvent cu cCurr u lt).mp hlt with ⟨hne, hcuM⟩ | ⟨_, hcrM⟩
              · exact absurd ((isUnitClause_mem hcu_spec.2).2 lt hcuM) hne
              · exact acc.sub lt hcrM }
        have hnegNext : ∀ lt ∈ (accNext.steps.getLast accNext.ne).clause,
            lt.sign = false → lt.var ∈ rest := fun lt hlt hs => by
          rw [show (accNext.steps.getLast accNext.ne).clause = cNext by
            dsimp only [accNext]; rw [getLast_append_singleton]; rfl] at hlt
          rcases (mem_exactResolvent cu cCurr u lt).mp hlt with ⟨hne, hcuM⟩ | ⟨hne, hcrM⟩
          · exact absurd ((isUnitClause_mem hcu_spec.2).2 lt hcuM) hne
          · rcases List.mem_cons.mp (hneg lt hcrM hs) with hu | hrest
            · exfalso; apply hne; cases lt; simp only at hu hs; subst hu hs; rfl
            · exact hrest
        resolveNegVars rest accNext hnegNext fun w hw => hact w (List.mem_cons_of_mem _ hw)
      else
        have hneg' : ∀ lt ∈ cCurr, lt.sign = false → lt.var ∈ rest := fun lt hlt hs => by
          rcases List.mem_cons.mp (hneg lt hlt hs) with hu | hrest
          · exfalso; apply hmem
            exact (show lt = ⟨u, false⟩ by cases lt; simp only at hu hs; subst hu hs; rfl) ▸ hlt
          · exact hrest
        resolveNegVars rest acc hneg' fun w hw => hact w (List.mem_cons_of_mem _ hw)

private def hornLoop {n : Nat} {cnf : CNF n} (hh : IsHornCNF cnf = true) (hc : cnf.Unsatisfiable) :
    ∀ (fuel : Nat) (st : HornState cnf),
      n - PNP.TreeCPDensityCore.bsetCard st.active < fuel → UnitResProof cnf
  | 0, _, hf => absurd hf (Nat.not_lt_zero _)
  | fuel + 1, st, hf =>
      match hfind : findFalsifiedClause cnf st.active with
      | none =>
          False.elim <| by
            have h1 := findFalsifiedClause_none cnf st.active hfind; have h2 := hc st.active
            rw [h1] at h2; cases h2
      | some c =>
          let hcs := findFalsifiedClause_some hfind
          let hcHorn : IsHornClause c = true := List.all_eq_true.mp hh c hcs.1
          let us := (c.filter (fun lt => !lt.sign)).map Lit.var
          let acc0 : HornClauseAcc cnf c st.active st.idxOf :=
            { steps := st.steps ++ [.axiomClause c], ne := by simp
              valid := unitStepsValid_append_singleton cnf st.steps (.axiomClause c) st.valid <| by
                simp only [UnitResStep.isValid, decide_eq_true_eq]; exact hcs.1
              actIdx := fun v hv =>
                let ⟨cv, h1, h2⟩ := st.active_ok v hv; ⟨cv, getElem?_map_append_left _ _ _ h1, h2⟩
              sub := fun lt hlt => by rw [getLast_append_singleton] at hlt; exact hlt }
          have hneg0 : ∀ lt ∈ (acc0.steps.getLast acc0.ne).clause,
              lt.sign = false → lt.var ∈ us := fun lt hlt hs => by
            dsimp only [acc0] at hlt; rw [getLast_append_singleton] at hlt
            exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hlt, by simp [hs]⟩)
          have hact0 : ∀ u ∈ us, st.active u = true := fun u hu => by
            obtain ⟨lt, hflt, rfl⟩ := List.mem_map.mp hu
            obtain ⟨hlt, hns⟩ := List.mem_filter.mp hflt
            have hfls : lt.eval st.active = false := by
              by_contra ht
              have hev : c.eval st.active = true := (Clause.eval_eq_true_iff c st.active).mpr
                ⟨lt, hlt, Bool.eq_true_of_not_eq_false ht⟩
              rw [hev] at hcs; cases hcs.2
            have hs : lt.sign = false := by revert hns; cases lt.sign <;> simp
            dsimp only [Lit.eval] at hfls; rw [hs] at hfls
            by_contra hna; simp [Bool.eq_false_of_not_eq_true hna] at hfls
          let res := resolveNegVars us acc0 hneg0 hact0
          let out := res.1
          match hlast : (out.steps.getLast out.ne).clause with
          | [] => ⟨out.steps, out.valid, out.ne, hlast⟩
          | lt :: _ =>
              have hltM : lt ∈ (out.steps.getLast out.ne).clause := by rw [hlast]; exact List.mem_cons_self
              have hltSign : lt.sign = true := res.2 lt hltM
              have hltEq : lt = ⟨lt.var, true⟩ := by cases lt; simp only at hltSign; subst hltSign; rfl
              have hltC : lt ∈ c := out.sub lt hltM
              have hInact : st.active lt.var = false := by
                have hfls : lt.eval st.active = false := by
                  by_contra hnt
                  have hev : c.eval st.active = true := (Clause.eval_eq_true_iff c st.active).mpr
                    ⟨lt, hltC, Bool.eq_true_of_not_eq_false hnt⟩
                  rw [hev] at hcs; cases hcs.2
                dsimp only [Lit.eval] at hfls; rw [hltSign] at hfls
                cases ha : st.active lt.var with
                | false => rfl
                | true => simp [ha] at hfls
              have hUnit : isUnitClause (out.steps.getLast out.ne).clause ⟨lt.var, true⟩ = true := by
                refine isUnitClause_iff.mpr ⟨by rw [hlast]; simp, fun x hx => ?_⟩
                have hxSign : x.sign = true := res.2 x hx
                by_contra hne
                have hltNe : lt ≠ x := fun he => hne (by rw [← he, hltEq])
                have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset
                  [lt, x] (c.filter (fun l => l.sign)) (by simp [hltNe])
                  (fun y hy => by
                    rcases List.mem_cons.mp hy with rfl | hy2
                    · exact List.mem_filter.mpr ⟨hltC, hltSign⟩
                    · obtain rfl := List.mem_singleton.mp hy2
                      exact List.mem_filter.mpr ⟨out.sub y hx, hxSign⟩)
                have hhorn : (c.filter (fun l => l.sign)).length ≤ 1 := by
                  simpa [IsHornClause] using hcHorn
                simp only [List.length_cons, List.length_nil] at hle; omega
              let st' : HornState cnf :=
                { steps := out.steps, valid := out.valid
                  active := PNP.TreeCPDensityCore.insertBset st.active lt.var
                  idxOf := fun v => if v = lt.var then out.steps.length - 1 else st.idxOf v
                  active_ok := fun v hv => by
                    dsimp only [PNP.TreeCPDensityCore.insertBset] at hv
                    by_cases hveq : v = lt.var
                    · subst hveq; simp only [↓reduceIte]
                      exact ⟨(out.steps.getLast out.ne).clause,
                        getLast_clause_getElem? out.steps out.ne, hUnit⟩
                    · simp only [hveq, ↓reduceIte] at hv ⊢; exact out.actIdx v hv }
              have hcardInc : PNP.TreeCPDensityCore.bsetCard st'.active =
                  PNP.TreeCPDensityCore.bsetCard st.active + 1 :=
                PNP.TreeCPDensityCore.bsetCard_insert_of_false st.active lt.var hInact
              have hcardLe : PNP.TreeCPDensityCore.bsetCard st'.active ≤ n := bsetCard_le_vars st'.active
              hornLoop hh hc fuel st' (by omega)

/-- **Horn Completeness for `UnitRes`:** every unsatisfiable Horn CNF admits a
`UnitResProof`, and conversely soundness gives unsatisfiability. -/
theorem horn_unsat_iff_unitRes {n : Nat} {cnf : CNF n} (hh : IsHornCNF cnf = true) :
    cnf.Unsatisfiable ↔ Nonempty (UnitResProof cnf) := by
  constructor
  · intro hc
    exact ⟨hornLoop hh hc (n + 1)
      { steps := [], valid := rfl, active := fun _ => false, idxOf := fun _ => 0,
        active_ok := fun _ h => by simp at h } (by omega)⟩
  · rintro ⟨π⟩; exact unitRes_sound π

/-- **Horn Completeness for `InputRes` (Chang 1970):** every unsatisfiable Horn CNF admits an
`InputResProof`, and conversely soundness gives unsatisfiability. -/
theorem horn_unsat_iff_inputRes {n : Nat} {cnf : CNF n} (hh : IsHornCNF cnf = true) :
    cnf.Unsatisfiable ↔ Nonempty (InputResProof cnf) :=
  (horn_unsat_iff_unitRes hh).trans
    ⟨fun ⟨u⟩ => by obtain ⟨p, _⟩ := (chang_unitRes_iff_inputRes cnf).mp ⟨u, trivial⟩; exact ⟨p⟩,
     fun ⟨p⟩ => by obtain ⟨u, _⟩ := (chang_unitRes_iff_inputRes cnf).mpr ⟨p, trivial⟩; exact ⟨u⟩⟩

/-- Canonical unsatisfiable 2-CNF over 2 variables witnessing 2-SAT incompleteness of Unit and
Input Resolution. -/
def fourClause2CNF : CNF 2 :=
  [ [⟨0, true⟩, ⟨1, true⟩], [⟨0, true⟩, ⟨1, false⟩],
    [⟨0, false⟩, ⟨1, true⟩], [⟨0, false⟩, ⟨1, false⟩] ]

/-- `fourClause2CNF` is syntactically a 2-CNF. -/
theorem fourClause2CNF_is2CNF : Is2CNF fourClause2CNF = true := rfl

/-- `fourClause2CNF` is unsatisfiable. -/
theorem fourClause2CNF_unsat : fourClause2CNF.Unsatisfiable := by
  intro a; cases h0 : a 0 <;> cases h1 : a 1 <;>
    simp [fourClause2CNF, CNF.eval, Clause.eval, Lit.eval, h0, h1]

private theorem fourClause2CNF_unit_inv {prev : List (Clause 2)}
    (hp : ∀ c ∈ prev, ∃ l₁ l₂ : Lit 2, l₁ ≠ l₂ ∧ l₁ ∈ c ∧ l₂ ∈ c)
    (ss : List (UnitResStep 2)) (hv : unitStepsValid fourClause2CNF prev ss = true) :
    ∀ c ∈ prev ++ ss.map UnitResStep.clause, ∃ l₁ l₂ : Lit 2, l₁ ≠ l₂ ∧ l₁ ∈ c ∧ l₂ ∈ c := by
  induction ss generalizing prev with
  | nil => simpa using hp
  | cons s ss ih =>
      simp only [unitStepsValid, Bool.and_eq_true] at hv
      have hp' : ∀ c ∈ prev ++ [s.clause], ∃ l₁ l₂ : Lit 2, l₁ ≠ l₂ ∧ l₁ ∈ c ∧ l₂ ∈ c := by
        intro c hc
        rcases List.mem_append.mp hc with hOld | hNew
        · exact hp c hOld
        · obtain rfl := List.mem_singleton.mp hNew
          cases s with
          | axiomClause d =>
              simp only [UnitResStep.isValid, UnitResStep.clause, fourClause2CNF,
                List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hv ⊢
              rcases hv.1 with rfl | rfl | rfl | rfl
              · exact ⟨⟨0, true⟩, ⟨1, true⟩, by decide, by decide, by decide⟩
              · exact ⟨⟨0, true⟩, ⟨1, false⟩, by decide, by decide, by decide⟩
              · exact ⟨⟨0, false⟩, ⟨1, true⟩, by decide, by decide, by decide⟩
              · exact ⟨⟨0, false⟩, ⟨1, false⟩, by decide, by decide, by decide⟩
          | unitResolve v iL iR d =>
              have hvs := hv.1; dsimp only [UnitResStep.isValid] at hvs
              cases hL : prev[iL]? with
              | none => simp [hL] at hvs
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => simp [hL, hR] at hvs
                  | some cR =>
                      simp only [hL, hR, Bool.and_eq_true, Bool.or_eq_true] at hvs
                      have hBadUnit : ∀ (cU : Clause 2) {l : Lit 2}, cU ∈ prev →
                          isUnitClause cU l = true → False := fun cU _ hMem hUnit => by
                        obtain ⟨l₁, l₂, hne, hm1, hm2⟩ := hp cU hMem
                        exact hne ((isUnitClause_mem hUnit).2 l₁ hm1 |>.trans
                          ((isUnitClause_mem hUnit).2 l₂ hm2).symm)
                      rcases hvs.2 with huL | huR
                      · exact absurd huL (fun h => hBadUnit cL (List.mem_of_getElem? hL) h)
                      · exact absurd huR (fun h => hBadUnit cR (List.mem_of_getElem? hR) h)
      simpa [List.append_assoc] using ih hp' hv.2

/-- Unit Resolution cannot refute `fourClause2CNF`. -/
theorem fourClause2CNF_no_unitRes : ¬ Nonempty (UnitResProof fourClause2CNF) := by
  rintro ⟨π⟩
  have hall := fourClause2CNF_unit_inv (prev := []) (fun _ h => nomatch h) π.steps π.valid
  have hmem : (π.steps.getLast π.nonempty).clause ∈ [] ++ π.steps.map UnitResStep.clause :=
    List.mem_append.mpr (Or.inr (List.mem_map_of_mem (List.getLast_mem π.nonempty)))
  rw [π.last_nil] at hmem; obtain ⟨_, _, _, hm1, _⟩ := hall [] hmem; cases hm1

/-- Input Resolution cannot refute `fourClause2CNF`. -/
theorem fourClause2CNF_no_inputRes : ¬ Nonempty (InputResProof fourClause2CNF) := by
  rintro ⟨ρ⟩
  obtain ⟨u, _⟩ := (chang_unitRes_iff_inputRes fourClause2CNF).mpr ⟨ρ, trivial⟩
  exact fourClause2CNF_no_unitRes ⟨u⟩

/-- **2-SAT Incompleteness of `UnitRes`:** there exists an unsatisfiable 2-CNF with no
`UnitResProof`. -/
theorem unitRes_incomplete_2sat :
    ∃ (n : Nat) (cnf : CNF n), Is2CNF cnf = true ∧ cnf.Unsatisfiable ∧ ¬ Nonempty (UnitResProof cnf) :=
  ⟨2, fourClause2CNF, fourClause2CNF_is2CNF, fourClause2CNF_unsat, fourClause2CNF_no_unitRes⟩

/-- **2-SAT Incompleteness of `InputRes`:** there exists an unsatisfiable 2-CNF with no
`InputResProof`. -/
theorem inputRes_incomplete_2sat :
    ∃ (n : Nat) (cnf : CNF n), Is2CNF cnf = true ∧ cnf.Unsatisfiable ∧ ¬ Nonempty (InputResProof cnf) :=
  ⟨2, fourClause2CNF, fourClause2CNF_is2CNF, fourClause2CNF_unsat, fourClause2CNF_no_inputRes⟩

private theorem not_pSimulates_inputRes {S : CNFProofSystem} (π : S.Proof fourClause2CNF) :
    ¬ PSimulates inputResSystem S := by
  rintro ⟨_, _, hsim⟩; obtain ⟨ρ, _⟩ := hsim π; exact fourClause2CNF_no_inputRes ⟨ρ⟩

/-- **`InputRes ⊊_p TreeRes`:** Tree Resolution polynomially simulates Input Resolution, while
Input Resolution cannot simulate Tree Resolution (witnessed by `fourClause2CNF`). -/
theorem inputRes_strictly_p_dominated_by_treeRes :
    PSimulates treeResSystem inputResSystem ∧ ¬ PSimulates inputResSystem treeResSystem :=
  ⟨treeRes_p_simulates_inputRes,
    not_pSimulates_inputRes (treeRes_complete fourClause2CNF_unsat).choose⟩

/-- **`InputRes ⊊_p OrderedRes`:** Ordered Resolution polynomially simulates Input Resolution,
while Input Resolution cannot simulate Ordered Resolution (witnessed by `fourClause2CNF`). -/
theorem inputRes_strictly_p_dominated_by_orderedRes :
    PSimulates orderedResSystem inputResSystem ∧ ¬ PSimulates inputResSystem orderedResSystem :=
  ⟨orderedRes_p_simulates_inputRes,
    not_pSimulates_inputRes (orderedRes_complete_any fourClause2CNF_unsat).choose⟩

/-- **`InputRes ⊊_p LinearRes`:** Linear Resolution polynomially simulates Input Resolution, while
Input Resolution cannot simulate Linear Resolution (witnessed by `fourClause2CNF`). -/
theorem inputRes_strictly_p_dominated_by_linearRes :
    PSimulates linearResSystem inputResSystem ∧ ¬ PSimulates inputResSystem linearResSystem :=
  ⟨linearRes_p_simulates_inputRes,
    not_pSimulates_inputRes (linearRes_complete fourClause2CNF_unsat).some⟩

end PNP.LinearAndInputResSeparations



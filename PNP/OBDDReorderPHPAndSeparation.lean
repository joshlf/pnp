/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ReadOnceNBPProofCore
import PNP.OBDDReorderExpanderTseitinLB
import PNP.OBDDFeasibleInterpolation
import PNP.OBDDReorderingSeparations

/-!
# Pigeonhole Lower Bounds & Exponential Separations for `OBDD(∧, reorder)`

Formalizes the exponential lower bounds and strict `p`-simulation separations around projection-free
dynamic `OBDD(∧, reorder)` (Itsykson, Knop, Romashchenko, & Sokolov 2020,
`doi:10.1017/jsl.2019.53`):

1. **Exponential `2 ^ (n / 512)` `OBDD(∧, reorder)` Lower Bound on `phpCNF n` & `Clique–Coloring`:**
   - Proves minimal unsatisfiability of `phpCNF n` (`n ≥ 1`), locates the first unsatisfiable exact
     conjunction step `k*`, balances `P_L = { i | n / 2 ≤ |L_i| }` at rank cut `K`, and runs a
     Bryant cross-section + 9-cell / 3-cycle fooling-set analysis proving `2 ^ (n / 512) ≤ P.totalSize`,
     plus `Clique–Coloring` lower bounds under `XBeforeY` orders.
2. **Strict Separation `OBDD(∧) ⊊_p OBDD(∧, reorder)`:**
   - Constructs a cyclic-shift parity matching CNF family refuted in polynomial size by dynamic
     `OBDD(∧, reorder)` while every fixed-order `OBDDConjExactProof τ` requires `2 ^ Ω(m)`.
3. **Incomparability `TreeRes ≰_p OBDD(∧, reorder)`:**
   - Augments `tseitinCNF` over `explicitMixExpanderGraph n` with `ExtensionSatisfiable` prefix-cut
     parity axioms admitting polynomial-size `TreeResProof` via `DPLLRefutation.toTreeRes`, while
     extension-axiom invariance forces `2 ^ (n / 64000000)` size in `OBDD(∧, reorder)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDReorderPHPAndSeparation

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_phpCNF_le cnfSize_append exp_dominates_poly treeResSystem)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.OBDDReorderingSeparations
  (biksReorderSepCNF biksNumVars obddProj_biksReorderSep_exp_lower_bound
   obddReorder_exponentially_separates_from_fixedOrder)
open PNP.ReadOnceNBPProofCore
open PNP.OBDDReorderExpanderTseitinLB
open PNP.GraphOrderingPrincipleCore
open PNP.AlekhnovichRazborovTseitinWidthLB

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Section 2: Exponential `OBDD(∧, reorder)` Lower Bound on `phpCNF n` & `OBDD(∧, reorder) ⊊_p 1-BP(∧)` -/

private theorem phpTotalityClause_eval_iff {n : Nat} (i : Fin (n + 1)) (x : Assignment ((n + 1) * n)) :
    (phpTotalityClause n i).eval x = true ↔ ∃ j : Fin n, x (phpVar n i j) = true := by
  simp only [phpTotalityClause, Clause.eval, List.any_map, Function.comp_def, Lit.eval,
    List.any_eq_true, List.mem_finRange, true_and, beq_true]

private theorem phpInjectivityClause_eval_iff {n : Nat} (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (x : Assignment ((n + 1) * n)) :
    (phpInjectivityClause n i₁ i₂ j).eval x = true ↔
      ¬(x (phpVar n i₁ j) = true ∧ x (phpVar n i₂ j) = true) := by
  simp only [phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
    Lit.eval, Bool.or_eq_true, beq_false]
  cases x (phpVar n i₁ j) <;> cases x (phpVar n i₂ j) <;> decide

private def phpInjUnordered (n : Nat) (p q : Fin (n + 1)) (h : Fin n) : Clause ((n + 1) * n) :=
  if p.val < q.val then phpInjectivityClause n p q h else phpInjectivityClause n q p h

private theorem phpInjUnordered_mem_phpCNF {n : Nat} {p q : Fin (n + 1)} (hne : p ≠ q) (h : Fin n) :
    phpInjUnordered n p q h ∈ phpCNF n := by
  dsimp only [phpInjUnordered, phpCNF]
  split_ifs with hlt
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨p, List.mem_finRange p,
      List.mem_flatMap.mpr ⟨q, List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hlt⟩,
        List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩⟩)
  · have hgt : q.val < p.val := by have := Fin.val_ne_of_ne hne; omega
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, List.mem_finRange q,
      List.mem_flatMap.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_finRange p, decide_eq_true hgt⟩,
        List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩⟩⟩)

private theorem phpInjUnordered_eval_iff {n : Nat} {p q : Fin (n + 1)} (h : Fin n)
    (x : Assignment ((n + 1) * n)) :
    (phpInjUnordered n p q h).eval x = true ↔ ¬(x (phpVar n p h) = true ∧ x (phpVar n q h) = true) := by
  dsimp only [phpInjUnordered]
  split_ifs
  · exact phpInjectivityClause_eval_iff p q h x
  · rw [phpInjectivityClause_eval_iff q p h x, and_comm]

private theorem phpInjUnordered_comm {n : Nat} {p q : Fin (n + 1)} (hne : p ≠ q) (h : Fin n) :
    phpInjUnordered n p q h = phpInjUnordered n q p h := by
  dsimp only [phpInjUnordered]; have hv := Fin.val_ne_of_ne hne
  split_ifs <;> first | rfl | omega

/-- Deleting any single clause `c ∈ phpCNF n` (`n ≥ 1`) yields a satisfiable sub-CNF. -/
theorem php_sat_except_clause {n : Nat} (hn : 1 ≤ n) {c : Clause ((n + 1) * n)} (hc : c ∈ phpCNF n) :
    ∃ x : Assignment ((n + 1) * n), ∀ d ∈ phpCNF n, d ≠ c → d.eval x = true := by
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with htot | hinj
  · obtain ⟨p₀, _, rfl⟩ := List.mem_map.mp htot
    let x : Assignment ((n + 1) * n) := fun v =>
      let p := v.val / n; let h := v.val % n
      decide (p ≠ p₀.val) && decide (h = if p < p₀.val then p else p - 1)
    have hx_iff : ∀ (p : Fin (n + 1)) (h : Fin n),
        x (phpVar n p h) = true ↔ p ≠ p₀ ∧ h.val = if p.val < p₀.val then p.val else p.val - 1 := by
      intro p h
      have hdiv : (phpVar n p h).val / n = p.val := by
        dsimp [phpVar]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h.isLt, Nat.add_zero]
      have hmod : (phpVar n p h).val % n = h.val := by
        dsimp [phpVar]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.isLt]
      dsimp only [x]; rw [hdiv, hmod, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨fun he => h1 (congrArg Fin.val he), h2⟩,
        fun ⟨h1, h2⟩ => ⟨Fin.val_ne_of_ne h1, h2⟩⟩
    refine ⟨x, fun d hd hne => ?_⟩
    rcases List.mem_append.mp hd with ht | hi
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
      rw [phpTotalityClause_eval_iff]
      refine ⟨⟨if p.val < p₀.val then p.val else p.val - 1, by
        have := p.isLt; have := p₀.isLt; split_ifs <;> omega⟩, (hx_iff p _).mpr ⟨fun he => hne (he ▸ rfl), rfl⟩⟩
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hi
      obtain ⟨i₂, hi2, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp h2
      have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi2).2
      rw [phpInjectivityClause_eval_iff]; rintro ⟨h1t, h2t⟩
      obtain ⟨hp1, hh1⟩ := (hx_iff i₁ h).mp h1t; obtain ⟨hp2, hh2⟩ := (hx_iff i₂ h).mp h2t
      have := Fin.val_ne_of_ne hp1; have := Fin.val_ne_of_ne hp2; split_ifs at hh1 hh2 <;> omega
  · obtain ⟨p₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨p₂, hp2, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp h2
    have h12 : p₁.val < p₂.val := of_decide_eq_true (List.mem_filter.mp hp2).2
    let idxOf : Fin (n + 1) → Nat := fun p =>
      if p.val < p₁.val then p.val else if p.val < p₂.val then p.val - 1 else p.val - 2
    let holeOf : Fin (n + 1) → Nat := fun p =>
      if p = p₁ ∨ p = p₂ then h₀.val else let k := idxOf p; if k < h₀.val then k else k + 1
    have hidx_lt : ∀ p : Fin (n + 1), ¬(p = p₁ ∨ p = p₂) → idxOf p + 1 < n := by
      intro p h12p
      have hne1 : p.val ≠ p₁.val := fun h => h12p (Or.inl (Fin.ext h))
      have hne2 : p.val ≠ p₂.val := fun h => h12p (Or.inr (Fin.ext h))
      have := p.isLt; have := p₁.isLt; have := p₂.isLt
      dsimp only [idxOf]; split_ifs <;> omega
    have hhole_lt : ∀ p : Fin (n + 1), holeOf p < n := by
      intro p; dsimp only [holeOf]
      by_cases h12p : p = p₁ ∨ p = p₂
      · simp only [h12p, ↓reduceIte]; exact h₀.isLt
      · simp only [h12p, ↓reduceIte]; have := hidx_lt p h12p; have := h₀.isLt; split_ifs <;> omega
    have hhole_inj : ∀ a b : Fin (n + 1), a.val < b.val → holeOf a = holeOf b → a = p₁ ∧ b = p₂ := by
      intro a b hab heq
      by_cases ha : a = p₁ ∨ a = p₂ <;> by_cases hb : b = p₁ ∨ b = p₂
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | omega
      · exfalso; dsimp only [holeOf] at heq; simp only [ha, hb, ↓reduceIte] at heq; split_ifs at heq <;> omega
      · exfalso; dsimp only [holeOf] at heq; simp only [ha, hb, ↓reduceIte] at heq; split_ifs at heq <;> omega
      · exfalso; dsimp only [holeOf] at heq; simp only [ha, hb, ↓reduceIte] at heq
        have ha1 : a.val ≠ p₁.val := fun h => ha (Or.inl (Fin.ext h))
        have ha2 : a.val ≠ p₂.val := fun h => ha (Or.inr (Fin.ext h))
        have hb1 : b.val ≠ p₁.val := fun h => hb (Or.inl (Fin.ext h))
        have hb2 : b.val ≠ p₂.val := fun h => hb (Or.inr (Fin.ext h))
        have hik : idxOf a < idxOf b := by dsimp only [idxOf]; split_ifs <;> omega
        split_ifs at heq <;> omega
    let x : Assignment ((n + 1) * n) := fun v =>
      if hp : v.val / n < n + 1 then decide (v.val % n = holeOf ⟨v.val / n, hp⟩) else false
    have hx_iff : ∀ (p : Fin (n + 1)) (h : Fin n), x (phpVar n p h) = true ↔ h.val = holeOf p := by
      intro p h
      have hdiv : (phpVar n p h).val / n = p.val := by
        dsimp [phpVar]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h.isLt, Nat.add_zero]
      have hmod : (phpVar n p h).val % n = h.val := by
        dsimp [phpVar]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.isLt]
      dsimp only [x]; simp only [hdiv, p.isLt, ↓reduceDIte, hmod, Fin.eta, decide_eq_true_eq]
    refine ⟨x, fun d hd hne => ?_⟩
    rcases List.mem_append.mp hd with ht | hi
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
      rw [phpTotalityClause_eval_iff]; exact ⟨⟨holeOf p, hhole_lt p⟩, (hx_iff p _).mpr rfl⟩
    · obtain ⟨i₁, _, h1'⟩ := List.mem_flatMap.mp hi
      obtain ⟨i₂, hi2', h2'⟩ := List.mem_flatMap.mp h1'
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp h2'
      have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi2').2
      rw [phpInjectivityClause_eval_iff]; rintro ⟨h1t, h2t⟩
      have he1 := (hx_iff i₁ h).mp h1t; have he2 := (hx_iff i₂ h).mp h2t
      obtain ⟨rfl, rfl⟩ := hhole_inj i₁ i₂ hlt (he1.symm.trans he2)
      exact hne ((Fin.ext (by rw [he1]; simp [holeOf]) : h = h₀) ▸ rfl)

/-- **Minimal Unsatisfiability of `phpCNF n`:** every unsatisfiable subset `S ⊆ phpCNF n`
(`n ≥ 1`) must contain every clause of `phpCNF n`. -/
theorem phpCNF_min_unsat {n : Nat} (hn : 1 ≤ n) {S : CNF ((n + 1) * n)}
    (hsub : ∀ c ∈ S, c ∈ phpCNF n) (hunsat : S.Unsatisfiable) : ∀ c ∈ phpCNF n, c ∈ S := by
  intro c hc; by_contra hnin
  obtain ⟨x, hx⟩ := php_sat_except_clause hn hc
  have hS : S.eval x = true :=
    (CNF.eval_eq_true_iff S x).mpr fun d hd => hx d (hsub d hd) (fun he => hnin (he ▸ hd))
  have hf := hunsat x; rw [hS] at hf; cases hf

private theorem foldl_size_le_of_mem {n : Nat} :
    ∀ (ss : List (OBDDReorderConjStep n)) (init : Nat) (s : OBDDReorderConjStep n),
      s ∈ ss → s.obdd.size ≤ ss.foldl (fun acc st => acc + st.obdd.size) init
  | [], _, _, h => by cases h
  | a :: as, init, s, hs => by
      rw [List.foldl_cons, foldl_size_add_init (fun st : OBDDReorderConjStep n => st.obdd.size)]
      rcases List.mem_cons.mp hs with rfl | hmem
      · omega
      · exact (foldl_size_le_of_mem as 0 s hmem).trans (Nat.le_add_left _ _)

private theorem reorderConj_len_le_totalSize {n : Nat} {cnf : CNF n}
    (P : OBDDReorderConjProof cnf) : P.steps.length ≤ P.totalSize := by
  have hpos : ∀ (ss : List (OBDDReorderConjStep n)) (prevL : List (OrderedOBDD n)) (init : Nat),
      obddReorderConjStepsValid cnf prevL ss = true →
      init + ss.length ≤ ss.foldl (fun acc st => acc + st.obdd.size) init := by
    intro ss; induction ss with
    | nil => intro _ init _; simp
    | cons s ss ih =>
        intro prevL init hv
        simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
        have hord : WellOrderedOBDD s.line.ord s.line.obdd = true := by
          cases s with
          | axiomClause _ _ _ => simp only [OBDDReorderConjStep.isValid, Bool.and_eq_true] at hv; exact hv.1.1.2
          | conjEquiv _ i j _ =>
              dsimp only [OBDDReorderConjStep.isValid] at hv
              rcases hi : prevL[i]? with _ | _
              · rw [hi] at hv; cases hv.1
              · rcases hj : prevL[j]? with _ | _
                · rw [hi, hj] at hv; cases hv.1
                · rw [hi, hj] at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1.2
          | reorderAdj i _ _ _ =>
              dsimp only [OBDDReorderConjStep.isValid] at hv
              split_ifs at hv
              · rcases hi : prevL[i]? with _ | _
                · rw [hi] at hv; cases hv.1
                · rw [hi] at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1.2
              · cases hv.1
        have hsz1 : 1 ≤ s.obdd.size := by
          have hrt := (wellOrderedOBDD_iff.mp hord).1
          have hob : s.line.obdd = s.obdd := by cases s <;> rfl
          rw [hob] at hrt; dsimp [OBDD.size]; omega
        rw [List.foldl_cons, List.length_cons]
        have h2 := ih (prevL ++ [s.line]) (init + s.obdd.size) hv.2; omega
  simpa [OBDDReorderConjProof.totalSize] using hpos P.steps [] 0 P.valid

private theorem reorderConjAncClausesRun_prefix {n : Nat} :
    ∀ (ss : List (OBDDReorderConjStep n)) (prevC : List (CNF n)) (k : Nat),
      k < prevC.length → (reorderConjAncClausesRun prevC ss).getD k [] = prevC.getD k []
  | [], _, _, _ => rfl
  | s :: ss, prevC, k, hk => by
      dsimp only [reorderConjAncClausesRun]
      rw [reorderConjAncClausesRun_prefix ss _ k (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem reorderConj_step_valid_spec {n : Nat} {cnf : CNF n} :
    ∀ (ss : List (OBDDReorderConjStep n)) (prevL : List (OrderedOBDD n)) (prevC : List (CNF n)),
      prevC.length = prevL.length → obddReorderConjStepsValid cnf prevL ss = true →
      ∀ (k : Nat) (hk : k < ss.length),
        let allC := reorderConjAncClausesRun prevC ss
        let allL := prevL ++ ss.map OBDDReorderConjStep.line
        match ss[k] with
        | .axiomClause _ c _ => allC.getD (prevC.length + k) [] = [c]
        | .conjEquiv ord i j _ =>
            i < prevC.length + k ∧ j < prevC.length + k ∧
            (allL[i]?).map OrderedOBDD.ord = some ord ∧ (allL[j]?).map OrderedOBDD.ord = some ord ∧
            allC.getD (prevC.length + k) [] = allC.getD i [] ++ allC.getD j []
        | .reorderAdj i _ _ _ =>
            i < prevC.length + k ∧ allC.getD (prevC.length + k) [] = allC.getD i []
  | [], _, _, _, _, _, hk => by cases hk
  | s :: ss, prevL, prevC, hlen, hv, 0, _ => by
      simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
      have h0 : (reorderConjAncClausesRun prevC (s :: ss)).getD (prevC.length + 0) [] =
          reorderConjStepClauses prevC s := by
        dsimp only [reorderConjAncClausesRun]
        rw [reorderConjAncClausesRun_prefix ss _ (prevC.length + 0) (by simp)]
        simp [List.getD_eq_getElem?_getD]
      simp only [List.getElem_cons_zero]
      cases s with
      | axiomClause ord c D => exact h0
      | conjEquiv ord i j D =>
          have hs := hv.1; dsimp only [OBDDReorderConjStep.isValid] at hs
          rcases hi : prevL[i]? with _ | L₁
          · rw [hi] at hs; cases hs
          · rcases hj : prevL[j]? with _ | L₂
            · rw [hi, hj] at hs; cases hs
            · rw [hi, hj] at hs; simp only [Bool.and_eq_true, permEqBool_iff] at hs
              have hi_lt : i < prevL.length := (List.getElem?_eq_some_iff.mp hi).1
              have hj_lt : j < prevL.length := (List.getElem?_eq_some_iff.mp hj).1
              let allL := prevL ++ (OBDDReorderConjStep.conjEquiv ord i j D :: ss).map OBDDReorderConjStep.line
              have hgi : allL[i]? = some L₁ := by rw [List.getElem?_append_left hi_lt]; exact hi
              have hgj : allL[j]? = some L₂ := by rw [List.getElem?_append_left hj_lt]; exact hj
              refine ⟨by omega, by omega, ?_, ?_, ?_⟩
              · change (allL[i]?).map OrderedOBDD.ord = some ord; rw [hgi]; simp [hs.1.1.1]
              · change (allL[j]?).map OrderedOBDD.ord = some ord; rw [hgj]; simp [hs.1.1.2]
              · rw [h0]; dsimp only [reorderConjStepClauses, reorderConjAncClausesRun]
                rw [reorderConjAncClausesRun_prefix ss _ i (by simp; omega),
                  reorderConjAncClausesRun_prefix ss _ j (by simp; omega)]
                simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hi_lt),
                  List.getElem?_append_left (hlen.symm ▸ hj_lt)]
      | reorderAdj i pos ord D =>
          have hs := hv.1; dsimp only [OBDDReorderConjStep.isValid] at hs
          split_ifs at hs
          rcases hi : prevL[i]? with _ | L₁
          · rw [hi] at hs; cases hs
          · have hi_lt : i < prevL.length := (List.getElem?_eq_some_iff.mp hi).1
            refine ⟨by omega, ?_⟩
            rw [h0]; dsimp only [reorderConjStepClauses, reorderConjAncClausesRun]
            rw [reorderConjAncClausesRun_prefix ss _ i (by simp; omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hlen.symm ▸ hi_lt)]
  | s :: ss, prevL, prevC, hlen, hv, k + 1, hk => by
      simp only [obddReorderConjStepsValid, Bool.and_eq_true] at hv
      have hrec := reorderConj_step_valid_spec ss (prevL ++ [s.line])
        (prevC ++ [reorderConjStepClauses prevC s]) (by simp [hlen]) hv.2 k (Nat.lt_of_succ_lt_succ hk)
      have hidx : (prevC ++ [reorderConjStepClauses prevC s]).length + k = prevC.length + (k + 1) := by
        simp; omega
      have hL : (prevL ++ [s.line]) ++ ss.map OBDDReorderConjStep.line =
          prevL ++ (s :: ss).map OBDDReorderConjStep.line := by simp
      simp only [List.getElem_cons_succ, reorderConjAncClausesRun]
      rw [hidx, hL] at hrec; exact hrec

private theorem reorderConj_anc_from_axiom {n : Nat} :
    ∀ (ss : List (OBDDReorderConjStep n)) (prevC : List (CNF n)) (A : List (Clause n)),
      (∀ S ∈ prevC, ∀ c ∈ S, c ∈ A) →
      ∀ S ∈ reorderConjAncClausesRun prevC ss, ∀ c ∈ S,
        c ∈ A ∨ ∃ s ∈ ss, ∃ ord D, s = .axiomClause ord c D
  | [], prevC, A, hprev, S, hS, c, hc => Or.inl (hprev S hS c hc)
  | s :: ss, prevC, A, hprev, S, hS, c, hc => by
      let A' := match s with | .axiomClause _ c₀ _ => c₀ :: A | _ => A
      have hprev' : ∀ T ∈ prevC ++ [reorderConjStepClauses prevC s], ∀ d ∈ T, d ∈ A' := by
        intro T hT d hd
        rcases List.mem_append.mp hT with h1 | h2
        · have hdA := hprev T h1 d hd; cases s <;> simp [A', hdA]
        · obtain rfl := List.mem_singleton.mp h2
          have hgetD : ∀ idx, ∀ e ∈ prevC.getD idx [], e ∈ A := fun idx e he => by
            by_cases hlt : idx < prevC.length
            · rw [List.getD_eq_getElem _ _ hlt] at he; exact hprev _ (List.getElem_mem hlt) e he
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)] at he; cases he
          cases s with
          | axiomClause _ c₀ _ => obtain rfl := List.mem_singleton.mp hd; simp [A']
          | conjEquiv _ i j _ =>
              dsimp only [reorderConjStepClauses] at hd
              rcases List.mem_append.mp hd with h | h
              · exact hgetD i d h
              · exact hgetD j d h
          | reorderAdj i _ _ _ => exact hgetD i d hd
      rcases reorderConj_anc_from_axiom ss (prevC ++ [reorderConjStepClauses prevC s]) A' hprev' S hS c hc with
        hA' | ⟨st, hst, ord, D, hst_eq⟩
      · cases s with
        | axiomClause ord₀ c₀ D₀ =>
            rcases List.mem_cons.mp hA' with rfl | hA
            · exact Or.inr ⟨.axiomClause ord₀ c D₀, List.mem_cons_self, ord₀, D₀, rfl⟩
            · exact Or.inl hA
        | conjEquiv _ _ _ _ => exact Or.inl hA'
        | reorderAdj _ _ _ _ => exact Or.inl hA'
      · exact Or.inr ⟨st, List.mem_cons_of_mem _ hst, ord, D, hst_eq⟩

private theorem phpCNF_reorderConj_totality_lb {n : Nat} (hn : 1 ≤ n)
    (P : OBDDReorderConjProof (phpCNF n)) : n + 1 ≤ P.totalSize := by
  have hspec := obddReorderConj_ancClauses_spec P
  let lastIdx := P.steps.length - 1
  have hlast_lt : lastIdx < P.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
  have hlast := hspec.2 lastIdx hlast_lt
  have hunsat : ((reorderConjAncClausesRun [] P.steps).getD lastIdx []).Unsatisfiable := by
    intro x; rw [← hlast.2.2 x]
    have hget : P.steps[lastIdx] = P.steps.getLast P.nonempty := (List.getLast_eq_getElem P.nonempty).symm
    have hob : (P.steps[lastIdx]).line.obdd = (P.steps[lastIdx]).obdd := by cases P.steps[lastIdx] <;> rfl
    rw [hob, hget, P.last_false, evalOBDD_falseConst]
  have htot_inj : Function.Injective (phpTotalityClause n) := fun i₁ i₂ heq => by
    have hlit : (⟨phpVar n i₁ ⟨0, hn⟩, true⟩ : Lit ((n + 1) * n)) ∈ phpTotalityClause n i₂ :=
      heq ▸ List.mem_map.mpr ⟨⟨0, hn⟩, List.mem_finRange _, rfl⟩
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hlit
    exact (phpVar_inj (congrArg Lit.var hj)).1.symm
  have hlast_mem : (reorderConjAncClausesRun [] P.steps).getD lastIdx [] ∈ reorderConjAncClausesRun [] P.steps := by
    rw [List.getD_eq_getElem _ _ (hspec.1.symm ▸ hlast_lt)]; exact List.getElem_mem _
  have hstep_idx : ∀ i : Fin (n + 1), ∃ k : Fin P.steps.length,
      ∃ ord D, P.steps[k.val] = .axiomClause ord (phpTotalityClause n i) D := by
    intro i
    have hmem := phpCNF_min_unsat hn hlast.1 hunsat (phpTotalityClause n i)
      (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))
    rcases reorderConj_anc_from_axiom P.steps [] [] (fun _ h => by cases h) _ hlast_mem _ hmem with
      hnil | ⟨st, hst, ord, D, rfl⟩
    · cases hnil
    · obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.mp hst; exact ⟨⟨k, hk⟩, ord, D, hgk⟩
  choose f hf using hstep_idx
  have hfinj : Function.Injective f := fun i₁ i₂ heq => by
    obtain ⟨ord₁, D₁, h1⟩ := hf i₁; obtain ⟨ord₂, D₂, h2⟩ := hf i₂
    rw [heq] at h1; have hcl := h1.symm.trans h2; injection hcl with _ hceq _; exact htot_inj hceq
  exact (by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hfinj :
    n + 1 ≤ P.steps.length).trans (reorderConj_len_le_totalSize P)

/-- Locate the first unsatisfiable step of an `OBDDReorderConjProof cnf` (when every single clause of
`cnf` is satisfiable); it must be a same-order `conjEquiv` combining two satisfiable subsets `S₁, S₂`. -/
theorem obddReorderConj_first_unsat_conj {n : Nat} {cnf : CNF n}
    (hsat1 : ∀ c ∈ cnf, ∃ x : Assignment n, c.eval x = true) (P : OBDDReorderConjProof cnf) :
    ∃ (ord : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) (S₁ S₂ : CNF n),
      WellOrderedOBDD ord D₁ = true ∧ WellOrderedOBDD ord D₂ = true ∧
      D₁.size ≤ P.totalSize ∧ D₂.size ≤ P.totalSize ∧
      (∀ c ∈ S₁, c ∈ cnf) ∧ (∀ c ∈ S₂, c ∈ cnf) ∧
      (∀ x, evalOBDD D₁ x = S₁.eval x) ∧ (∀ x, evalOBDD D₂ x = S₂.eval x) ∧
      (∃ x₁, S₁.eval x₁ = true) ∧ (∃ x₂, S₂.eval x₂ = true) ∧ (S₁ ++ S₂).Unsatisfiable := by
  classical
  have hspec := obddReorderConj_ancClauses_spec P
  let allC := reorderConjAncClausesRun [] P.steps
  have hex : ∃ k : Nat, k < P.steps.length ∧ (allC.getD k []).Unsatisfiable := by
    let lastIdx := P.steps.length - 1
    have hlast_lt : lastIdx < P.steps.length := Nat.sub_lt (List.length_pos_of_ne_nil P.nonempty) Nat.one_pos
    refine ⟨lastIdx, hlast_lt, fun x => ?_⟩
    rw [← (hspec.2 lastIdx hlast_lt).2.2 x]
    have hget : P.steps[lastIdx] = P.steps.getLast P.nonempty := (List.getLast_eq_getElem P.nonempty).symm
    have hob : (P.steps[lastIdx]).line.obdd = (P.steps[lastIdx]).obdd := by cases P.steps[lastIdx] <;> rfl
    rw [hob, hget, P.last_false, evalOBDD_falseConst]
  let k := Nat.find hex
  obtain ⟨hk_lt, hk_unsat⟩ := Nat.find_spec hex
  have hk_min : ∀ i < k, ∃ x, (allC.getD i []).eval x = true := fun i hi => by
    have hnot := Nat.find_min hex hi
    by_contra hnone; push Not at hnone
    exact hnot ⟨Nat.lt_trans hi hk_lt, fun x => Bool.eq_false_iff.mpr (hnone x)⟩
  have hstep := reorderConj_step_valid_spec P.steps [] [] rfl P.valid k hk_lt
  simp only [List.length_nil, Nat.zero_add, List.nil_append] at hstep
  cases hsk : P.steps[k] with
  | axiomClause ord c D =>
      rw [hsk] at hstep
      have hck : allC.getD k [] = [c] := hstep
      obtain ⟨x, hx⟩ := hsat1 c ((hspec.2 k hk_lt).1 c (by rw [hck]; exact List.mem_cons_self))
      have hf := hk_unsat x; rw [hck] at hf; simp [CNF.eval, hx] at hf
  | reorderAdj i pos ord D =>
      rw [hsk] at hstep; obtain ⟨hi_lt, heq⟩ := hstep
      obtain ⟨x, hx⟩ := hk_min i hi_lt; have hf := hk_unsat x
      rw [show allC.getD k [] = allC.getD i [] from heq, hx] at hf; cases hf
  | conjEquiv ord i j D =>
      rw [hsk] at hstep; obtain ⟨hi_lt, hj_lt, hord₁, hord₂, heq⟩ := hstep
      have hi_len : i < P.steps.length := Nat.lt_trans hi_lt hk_lt
      have hj_len : j < P.steps.length := Nat.lt_trans hj_lt hk_lt
      have hsi := hspec.2 i hi_len; have hsj := hspec.2 j hj_len
      have hord1_eq : (P.steps[i]).line.ord = ord := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hi_len] at hord₁; exact Option.some.inj hord₁
      have hord2_eq : (P.steps[j]).line.ord = ord := by
        rw [List.getElem?_map, List.getElem?_eq_getElem hj_len] at hord₂; exact Option.some.inj hord₂
      have hob1 : (P.steps[i]).line.obdd = (P.steps[i]).obdd := by cases P.steps[i] <;> rfl
      have hob2 : (P.steps[j]).line.obdd = (P.steps[j]).obdd := by cases P.steps[j] <;> rfl
      refine ⟨ord, (P.steps[i]).line.obdd, (P.steps[j]).line.obdd, allC.getD i [], allC.getD j [],
        hord1_eq ▸ hsi.2.1, hord2_eq ▸ hsj.2.1,
        hob1 ▸ foldl_size_le_of_mem P.steps 0 _ (List.getElem_mem hi_len),
        hob2 ▸ foldl_size_le_of_mem P.steps 0 _ (List.getElem_mem hj_len),
        hsi.1, hsj.1, hsi.2.2, hsj.2.2, hk_min i hi_lt, hk_min j hj_lt, ?_⟩
      rw [← show allC.getD k [] = allC.getD i [] ++ allC.getD j [] from heq]; exact hk_unsat

private def phpTotSet {n : Nat} (S : CNF ((n + 1) * n)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun p => phpTotalityClause n p ∈ S

private def ValidPHPMap {n : Nat} (S : CNF ((n + 1) * n)) (f : Fin (n + 1) → Option (Fin n)) : Prop :=
  (∀ p, f p ≠ none ↔ p ∈ phpTotSet S) ∧
  (∀ p q : Fin (n + 1), p ≠ q → ∀ h : Fin n, phpInjUnordered n p q h ∈ S →
    ¬(f p = some h ∧ f q = some h))

private def mapToAssign {n : Nat} (hn : 1 ≤ n) (f : Fin (n + 1) → Option (Fin n)) :
    Assignment ((n + 1) * n) :=
  fun v => if hp : v.val / n < n + 1 then
    match f ⟨v.val / n, hp⟩ with | some h => decide (v.val % n = h.val) | none => false
  else false

private theorem mapToAssign_phpVar {n : Nat} (hn : 1 ≤ n) (f : Fin (n + 1) → Option (Fin n))
    (p : Fin (n + 1)) (h : Fin n) :
    mapToAssign hn f (phpVar n p h) = match f p with | some h' => decide (h = h') | none => false := by
  have hdiv : (phpVar n p h).val / n = p.val := by
    dsimp [phpVar]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h.isLt, Nat.add_zero]
  have hmod : (phpVar n p h).val % n = h.val := by
    dsimp [phpVar]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.isLt]
  dsimp only [mapToAssign]; simp only [hdiv, p.isLt, ↓reduceDIte, Fin.eta, hmod]
  cases f p <;> simp [Fin.ext_iff]

private theorem validPHPMap_eval_true {n : Nat} (hn : 1 ≤ n) {S : CNF ((n + 1) * n)}
    (hsub : ∀ c ∈ S, c ∈ phpCNF n) {f : Fin (n + 1) → Option (Fin n)} (hv : ValidPHPMap S f) :
    S.eval (mapToAssign hn f) = true := by
  rw [CNF.eval_eq_true_iff]; intro c hc
  rcases List.mem_append.mp (hsub c hc) with htot | hinj
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp htot
    rcases hfp : f p with _ | h
    · exact absurd hfp ((hv.1 p).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hc⟩))
    · rw [phpTotalityClause_eval_iff]; exact ⟨h, by rw [mapToAssign_phpVar, hfp]; simp⟩
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨i₂, hi2, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨h, _, rfl⟩ := List.mem_map.mp h2
    have hlt : i₁.val < i₂.val := of_decide_eq_true (List.mem_filter.mp hi2).2
    rw [phpInjectivityClause_eval_iff]; rintro ⟨h1t, h2t⟩
    rw [mapToAssign_phpVar] at h1t h2t
    rcases hf1 : f i₁ with _ | a₁
    · rw [hf1] at h1t; cases h1t
    · rcases hf2 : f i₂ with _ | a₂
      · rw [hf2] at h2t; cases h2t
      · rw [hf1] at h1t; rw [hf2] at h2t; simp only [decide_eq_true_eq] at h1t h2t
        subst h1t; subst h2t
        exact hv.2 i₁ i₂ (fun he => Nat.ne_of_lt hlt (congrArg Fin.val he)) h
          (by dsimp only [phpInjUnordered]; simp only [hlt, ↓reduceIte]; exact hc) ⟨hf1, hf2⟩

private def phpUsed {n : Nat} (f : Fin (n + 1) → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun h => ∃ p : Fin (n + 1), f p = some h

private def phpOcc {n : Nat} (f : Fin (n + 1) → Option (Fin n)) (h : Fin n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun p => f p = some h

private def phpC1 {n : Nat} (f : Fin (n + 1) → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun h => (phpOcc f h).card = 1

private def phpHMany {n : Nat} (f : Fin (n + 1) → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun h => 2 ≤ (phpOcc f h).card

private def phpFree {n : Nat} (f : Fin (n + 1) → Option (Fin n)) : Finset (Fin n) :=
  Finset.univ \ phpUsed f

private def phpP1 {n : Nat} (f : Fin (n + 1) → Option (Fin n)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun p => ∃ h ∈ phpC1 f, f p = some h

private theorem exists_maxUsed_sat_map {n : Nat} {S : CNF ((n + 1) * n)}
    (hsat : ∃ x : Assignment ((n + 1) * n), S.eval x = true) :
    ∃ (f : Fin (n + 1) → Option (Fin n)) (owner : Fin n → Fin (n + 1)),
      ValidPHPMap S f ∧ (phpHMany f).card ≤ 1 ∧
      ((phpFree f).Nonempty → phpHMany f = ∅) ∧
      (phpC1 f).card + (phpFree f).card + (phpHMany f).card = n ∧
      (phpTotSet S \ phpP1 f).card ≤ 2 ∧ (phpP1 f).card = (phpC1 f).card ∧
      (∀ h ∈ phpC1 f, owner h ∈ phpP1 f ∧ f (owner h) = some h ∧ ∀ p, f p = some h → p = owner h) ∧
      (∀ p ∈ phpP1 f, ∃ h ∈ phpC1 f, f p = some h ∧ owner h = p) := by
  classical
  obtain ⟨x, hx⟩ := hsat
  have hvalid0 : ∃ f : Fin (n + 1) → Option (Fin n), ValidPHPMap S f := by
    have hpick : ∀ p, p ∈ phpTotSet S → ∃ h : Fin n, x (phpVar n p h) = true := fun p hp =>
      (phpTotalityClause_eval_iff p x).mp ((CNF.eval_eq_true_iff S x).mp hx _ (Finset.mem_filter.mp hp).2)
    let f₀ : Fin (n + 1) → Option (Fin n) := fun p =>
      if hp : p ∈ phpTotSet S then some (Classical.choose (hpick p hp)) else none
    refine ⟨f₀, fun p => by dsimp only [f₀]; split_ifs with h <;> simp [h], fun p q _ h hinj ⟨hp, hq⟩ => ?_⟩
    have hx_of : ∀ u, f₀ u = some h → x (phpVar n u h) = true := fun u hu => by
      dsimp only [f₀] at hu; split_ifs at hu with hut
      rw [← Option.some.inj hu]; exact Classical.choose_spec (hpick u hut)
    exact (phpInjUnordered_eval_iff h x).mp ((CNF.eval_eq_true_iff S x).mp hx _ hinj)
      ⟨hx_of p hp, hx_of q hq⟩
  let validSet : Finset (Fin (n + 1) → Option (Fin n)) := Finset.univ.filter (ValidPHPMap S)
  obtain ⟨f₀, hf₀⟩ := hvalid0
  obtain ⟨f, hf_mem, hf_max⟩ := validSet.exists_max_image (fun g => (phpUsed g).card)
    ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀⟩⟩
  have hf_val : ValidPHPMap S f := (Finset.mem_filter.mp hf_mem).2
  have hfree_hmany : (phpFree f).Nonempty → phpHMany f = ∅ := by
    rintro ⟨h₀, hh₀⟩; rw [Finset.eq_empty_iff_forall_notMem]; intro h hh
    have hh2 : 2 ≤ (phpOcc f h).card := (Finset.mem_filter.mp hh).2
    obtain ⟨p₁, hp₁, p₂, hp₂, hp12⟩ := Finset.one_lt_card.mp (by omega : 1 < (phpOcc f h).card)
    have hf1 : f p₁ = some h := (Finset.mem_filter.mp hp₁).2
    have hf2 : f p₂ = some h := (Finset.mem_filter.mp hp₂).2
    have hh₀_nin : h₀ ∉ phpUsed f := (Finset.mem_sdiff.mp hh₀).2
    have hh₀_none : ∀ p, f p ≠ some h₀ := fun p hp =>
      hh₀_nin (Finset.mem_filter.mpr ⟨Finset.mem_univ h₀, p, hp⟩)
    let f' := Function.update f p₁ (some h₀)
    have hf'_val : ValidPHPMap S f' := by
      refine ⟨fun p => ?_, fun a b hab h' hinj ⟨ha, hb⟩ => ?_⟩
      · by_cases hp : p = p₁
        · subst hp; simp only [f', Function.update_self, ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
          exact (hf_val.1 p).mp (by rw [hf1]; simp)
        · simp only [f', Function.update_of_ne hp]; exact hf_val.1 p
      · by_cases ha1 : a = p₁
        · subst ha1; simp only [f', Function.update_self, Option.some.injEq] at ha; subst ha
          simp only [f', Function.update_of_ne hab.symm] at hb; exact hh₀_none b hb
        · simp only [f', Function.update_of_ne ha1] at ha
          by_cases hb1 : b = p₁
          · subst hb1; simp only [f', Function.update_self, Option.some.injEq] at hb; subst hb
            exact hh₀_none a ha
          · simp only [f', Function.update_of_ne hb1] at hb; exact hf_val.2 a b hab h' hinj ⟨ha, hb⟩
    have hsub_used : insert h₀ (phpUsed f) ⊆ phpUsed f' := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | hu'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₁, Function.update_self _ _ _⟩
      · obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu').2
        by_cases hpp : p = p₁
        · subst hpp; have := Option.some.inj (hp.symm.trans hf1); subst this
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p₂, (Function.update_of_ne hp12.symm _ _).trans hf2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, p, (Function.update_of_ne hpp _ _).trans hp⟩
    have h1 := Finset.card_le_card hsub_used
    rw [Finset.card_insert_of_notMem hh₀_nin] at h1
    have h2 := hf_max f' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'_val⟩); omega
  have hpart : (phpC1 f).card + (phpFree f).card + (phpHMany f).card = n := by
    have hd1 : Disjoint (phpC1 f) (phpFree f) := Finset.disjoint_left.mpr fun h h1 h2 => by
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by have := (Finset.mem_filter.mp h1).2; omega : 0 < (phpOcc f h).card)
      exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, p, (Finset.mem_filter.mp hp).2⟩)
    have hd2 : Disjoint (phpC1 f ∪ phpFree f) (phpHMany f) := Finset.disjoint_left.mpr fun h h1 h2 => by
      have hc2 := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h1a | h1b
      · have := (Finset.mem_filter.mp h1a).2; omega
      · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (phpOcc f h).card)
        exact (Finset.mem_sdiff.mp h1b).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, p, (Finset.mem_filter.mp hp).2⟩)
    have huniv : phpC1 f ∪ phpFree f ∪ phpHMany f = Finset.univ := by
      ext h; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      by_cases h0 : (phpOcc f h).card = 0
      · left; right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, fun hu => by
          obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
          have : 0 < (phpOcc f h).card := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
          omega⟩
      · by_cases h1 : (phpOcc f h).card = 1
        · left; left; exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, h1⟩
        · right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, by omega⟩
    have hcard := congrArg Finset.card huniv
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard
  have hp1_card : (phpP1 f).card = (phpC1 f).card := by
    have hbi : phpP1 f = (phpC1 f).biUnion (phpOcc f) := by
      ext p; simp only [phpP1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, phpOcc]
    rw [hbi, Finset.card_biUnion]
    · have h1 : ∑ h ∈ phpC1 f, (phpOcc f h).card = ∑ _ ∈ phpC1 f, 1 :=
        Finset.sum_congr rfl fun h hh => (Finset.mem_filter.mp hh).2
      rw [h1]; simp
    · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ h1 h2 =>
        hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hsum_occ : ∑ h : Fin n, (phpOcc f h).card = (phpTotSet S).card := by
    have hbi : phpTotSet S = Finset.univ.biUnion (phpOcc f) := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, phpOcc, Finset.mem_filter]
      refine ⟨fun hp => ?_, fun ⟨h, hp⟩ => (hf_val.1 p).mp (by rw [hp]; simp)⟩
      rcases hfp : f p with _ | h
      · exact absurd hfp ((hf_val.1 p).mpr hp)
      · exact ⟨h, rfl⟩
    rw [hbi, Finset.card_biUnion]
    intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ h1 h2 =>
      hne (Option.some.inj ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
  have hhmany_le : (phpHMany f).card ≤ 1 ∧ (phpTotSet S \ phpP1 f).card ≤ 2 := by
    by_cases hfe : (phpFree f).Nonempty
    · have hem := hfree_hmany hfe
      have htot_eq : phpTotSet S \ phpP1 f = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨hpt, hnp1⟩ := Finset.mem_sdiff.mp hp
        rcases hfp : f p with _ | h
        · exact (hf_val.1 p).mpr hpt hfp
        · have hpos : 0 < (phpOcc f h).card :=
            Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfp⟩⟩
          have hn2 : ¬(2 ≤ (phpOcc f h).card) := fun h2 => by
            have hm : h ∈ phpHMany f := Finset.mem_filter.mpr ⟨Finset.mem_univ h, h2⟩
            rw [hem] at hm; exact Finset.notMem_empty h hm
          exact hnp1 (Finset.mem_filter.mpr ⟨Finset.mem_univ p, h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
            omega⟩, hfp⟩)
      rw [hem, htot_eq]; simp
    · have hfree0 : (phpFree f).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hfe)
      have hocc_ge1 : ∀ h : Fin n, 1 ≤ (phpOcc f h).card := fun h => by
        have hu : h ∈ phpUsed f := by by_contra hnu; exact hfe ⟨h, Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hnu⟩⟩
        obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
        exact Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
      have h1 : ∑ h : Fin n, ((if h ∈ phpHMany f then 1 else 0) + 1) ≤ ∑ h : Fin n, (phpOcc f h).card :=
        Finset.sum_le_sum fun h _ => by split_ifs with hm; exact (Finset.mem_filter.mp hm).2; exact hocc_ge1 h
      rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, Nat.cast_id] at h1
      have hfilt : (Finset.univ.filter fun h => h ∈ phpHMany f) = phpHMany f := by ext h; simp
      rw [hfilt, hsum_occ] at h1
      have htot_le : (phpTotSet S).card ≤ n + 1 := by simpa using Finset.card_le_univ (phpTotSet S)
      have hp1_sub : phpP1 f ⊆ phpTotSet S := fun p hp => by
        obtain ⟨h, _, hfp⟩ := (Finset.mem_filter.mp hp).2; exact (hf_val.1 p).mp (by rw [hfp]; simp)
      rw [Finset.card_sdiff_of_subset hp1_sub, hp1_card]; omega
  let owner : Fin n → Fin (n + 1) := fun h =>
    if hh : h ∈ phpC1 f then Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hh).2)
    else ⟨0, Nat.succ_pos n⟩
  have hown_spec : ∀ h ∈ phpC1 f, owner h ∈ phpP1 f ∧ f (owner h) = some h ∧ ∀ p, f p = some h → p = owner h := by
    intro h hh
    have hspec := Classical.choose_spec (Finset.card_eq_one.mp (Finset.mem_filter.mp hh).2)
    let w := Classical.choose (Finset.card_eq_one.mp (Finset.mem_filter.mp hh).2)
    have hown_eq : owner h = w := by dsimp only [owner, w]; simp only [hh, ↓reduceDIte]
    have hmem' : w ∈ phpOcc f h := by rw [hspec]; exact Finset.mem_singleton_self w
    have hmem : owner h ∈ phpOcc f h := hown_eq.symm ▸ hmem'
    have hfp : f (owner h) = some h := (Finset.mem_filter.mp hmem).2
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hfp⟩, hfp, fun p hp => ?_⟩
    have hpm : p ∈ phpOcc f h := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
    rw [hspec] at hpm; exact (Finset.mem_singleton.mp hpm).trans hown_eq.symm
  refine ⟨f, owner, hf_val, hhmany_le.1, hfree_hmany, hpart, hhmany_le.2, hp1_card, hown_spec, ?_⟩
  intro p hp; obtain ⟨h, hh, hfp⟩ := (Finset.mem_filter.mp hp).2
  exact ⟨h, hh, hfp, ((hown_spec h hh).2.2 p hfp).symm⟩

private def bitVecOfFin {m : Nat} (r : Fin (2 ^ m)) : Fin m → Bool := fun i => Nat.testBit r.val i.val

private theorem bitVecOfFin_inj {m : Nat} : Function.Injective (@bitVecOfFin m) := fun r₁ r₂ heq => by
  apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < m
  · exact congrFun heq ⟨k, hk⟩
  · have h1 := lt_of_lt_of_le r₁.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    have h2 := lt_of_lt_of_le r₂.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

private theorem filter_card_add_not {α : Type} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] : (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  have hd : Disjoint (s.filter p) (s.filter fun x => ¬p x) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hu : s.filter p ∪ s.filter (fun x => ¬p x) = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hd, hu]

private theorem obdd_fooling_of_crossing_moves {n m : Nat} (hn : 1 ≤ n)
    (ord : Equiv.Perm (Fin ((n + 1) * n))) (K : Nat) (hK : K ≤ (n + 1) * n)
    {D : OBDD ((n + 1) * n)} (hord : WellOrderedOBDD ord D = true)
    {S : CNF ((n + 1) * n)} (hsub : ∀ c ∈ S, c ∈ phpCNF n) (hev : ∀ x, evalOBDD D x = S.eval x)
    (fFam : (Fin m → Bool) → Fin (n + 1) → Option (Fin n)) (hvalid : ∀ A, ValidPHPMap S (fFam A))
    (hcross : ∀ r : Fin m, ∃ (p : Fin (n + 1)) (h₀ h₁ : Fin n), p ∈ phpTotSet S ∧
      decide ((ord.symm (phpVar n p h₀)).val < K) ≠ decide ((ord.symm (phpVar n p h₁)).val < K) ∧
      ∀ A, fFam A p = if A r then some h₁ else some h₀) : 2 ^ m ≤ D.size := by
  apply obdd_size_ge_distinct_subfunctions ord K hK hord (fun idx => mapToAssign hn (fFam (bitVecOfFin idx)))
  intro r₁ r₂ hne
  obtain ⟨i, hi⟩ : ∃ i : Fin m, bitVecOfFin r₁ i ≠ bitVecOfFin r₂ i := by
    by_contra hall; push Not at hall; exact hne (bitVecOfFin_inj (funext hall))
  obtain ⟨p, h₀, h₁, hp_tot, hside, hfp⟩ := hcross i
  have hA := validPHPMap_eval_true hn hsub (hvalid (bitVecOfFin r₁))
  have hB := validPHPMap_eval_true hn hsub (hvalid (bitVecOfFin r₂))
  have hms : ∀ x, mergeByOrder ord K x x = x := fun x => funext fun v => by simp [mergeByOrder]
  have hfail : ∀ A B, A i = false → B i = true →
      S.eval (mergeByOrder ord K (mapToAssign hn (fFam A)) (mapToAssign hn (fFam B))) = false ∨
      S.eval (mergeByOrder ord K (mapToAssign hn (fFam B)) (mapToAssign hn (fFam A))) = false := by
    intro A B hAi hBi
    have hkill : ∀ w, (∀ j : Fin n, w (phpVar n p j) = false) → S.eval w = false := fun w hw => by
      by_contra htr
      obtain ⟨j, hj⟩ := (phpTotalityClause_eval_iff p w).mp
        ((CNF.eval_eq_true_iff S w).mp (Bool.eq_true_of_not_eq_false htr) _ (Finset.mem_filter.mp hp_tot).2)
      rw [hw j] at hj; cases hj
    by_cases hs0 : (ord.symm (phpVar n p h₀)).val < K
    · have hs1 : ¬((ord.symm (phpVar n p h₁)).val < K) := fun hs1 =>
        hside (by rw [decide_eq_true hs0, decide_eq_true hs1])
      right; apply hkill; intro j; dsimp only [mergeByOrder]; split_ifs with hj
      · have hne : j ≠ h₁ := fun he => hs1 (he ▸ hj)
        rw [mapToAssign_phpVar, hfp B]; simp [hBi, hne]
      · have hne : j ≠ h₀ := fun he => hj (he ▸ hs0)
        rw [mapToAssign_phpVar, hfp A]; simp [hAi, hne]
    · have hs1 : (ord.symm (phpVar n p h₁)).val < K := by
        by_contra hs1; exact hside (by rw [decide_eq_false hs0, decide_eq_false hs1])
      left; apply hkill; intro j; dsimp only [mergeByOrder]; split_ifs with hj
      · have hne : j ≠ h₀ := fun he => hs0 (he ▸ hj)
        rw [mapToAssign_phpVar, hfp A]; simp [hAi, hne]
      · have hne : j ≠ h₁ := fun he => hj (he ▸ hs1)
        rw [mapToAssign_phpVar, hfp B]; simp [hBi, hne]
  rcases Bool.dichotomy (bitVecOfFin r₁ i) with h1f | h1t
  · have h2t : bitVecOfFin r₂ i = true := by cases h : bitVecOfFin r₂ i <;> simp_all
    rcases hfail _ _ h1f h2t with hf | hf
    · exact ⟨mapToAssign hn (fFam (bitVecOfFin r₂)), by rw [hev, hev, hms, hf, hB]; decide⟩
    · exact ⟨mapToAssign hn (fFam (bitVecOfFin r₁)), by rw [hev, hev, hms, hf, hA]; decide⟩
  · have h2f : bitVecOfFin r₂ i = false := by cases h : bitVecOfFin r₂ i <;> simp_all
    rcases hfail _ _ h2f h1t with hf | hf
    · exact ⟨mapToAssign hn (fFam (bitVecOfFin r₁)), by rw [hev, hev, hms, hf, hA]; decide⟩
    · exact ⟨mapToAssign hn (fFam (bitVecOfFin r₂)), by rw [hev, hev, hms, hf, hB]; decide⟩

private theorem obdd_fooling_of_inj_attacks {n m : Nat}
    (ord : Equiv.Perm (Fin ((n + 1) * n))) (K : Nat) (hK : K ≤ (n + 1) * n)
    {D : OBDD ((n + 1) * n)} (hord : WellOrderedOBDD ord D = true)
    {S : CNF ((n + 1) * n)} (hev : ∀ x, evalOBDD D x = S.eval x)
    (xFam : (Fin m → Bool) → Assignment ((n + 1) * n)) (hsat : ∀ A, S.eval (xFam A) = true)
    (hatt : ∀ r : Fin m, ∃ (p q : Fin (n + 1)) (h : Fin n), p ≠ q ∧ phpInjUnordered n p q h ∈ S ∧
      decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n q h)).val < K) ∧
      (∀ A, A r = true → xFam A (phpVar n p h) = true) ∧
      (∀ A, A r = false → xFam A (phpVar n q h) = true)) : 2 ^ m ≤ D.size := by
  apply obdd_size_ge_distinct_subfunctions ord K hK hord (fun idx => xFam (bitVecOfFin idx))
  intro r₁ r₂ hne
  obtain ⟨i, hi⟩ : ∃ i : Fin m, bitVecOfFin r₁ i ≠ bitVecOfFin r₂ i := by
    by_contra hall; push Not at hall; exact hne (bitVecOfFin_inj (funext hall))
  obtain ⟨p, q, h, _, hinj, hside, hpt, hqf⟩ := hatt i
  have hms : ∀ x, mergeByOrder ord K x x = x := fun x => funext fun v => by simp [mergeByOrder]
  have hfail : ∀ A B, A i = true → B i = false →
      S.eval (mergeByOrder ord K (xFam A) (xFam B)) = false ∨
      S.eval (mergeByOrder ord K (xFam B) (xFam A)) = false := by
    intro A B hAi hBi
    have hkill : ∀ w, w (phpVar n p h) = true → w (phpVar n q h) = true → S.eval w = false := fun w h1 h2 => by
      by_contra htr
      exact (phpInjUnordered_eval_iff h w).mp
        ((CNF.eval_eq_true_iff S w).mp (Bool.eq_true_of_not_eq_false htr) _ hinj) ⟨h1, h2⟩
    by_cases hsp : (ord.symm (phpVar n p h)).val < K
    · have hsq : ¬((ord.symm (phpVar n q h)).val < K) := fun hsq =>
        hside (by rw [decide_eq_true hsp, decide_eq_true hsq])
      left; exact hkill _ (by dsimp only [mergeByOrder]; simp only [hsp, ↓reduceIte]; exact hpt A hAi)
        (by dsimp only [mergeByOrder]; simp only [hsq, ↓reduceIte]; exact hqf B hBi)
    · have hsq : (ord.symm (phpVar n q h)).val < K := by
        by_contra hsq; exact hside (by rw [decide_eq_false hsp, decide_eq_false hsq])
      right; exact hkill _ (by dsimp only [mergeByOrder]; simp only [hsp, ↓reduceIte]; exact hpt A hAi)
        (by dsimp only [mergeByOrder]; simp only [hsq, ↓reduceIte]; exact hqf B hBi)
  rcases Bool.dichotomy (bitVecOfFin r₁ i) with h1f | h1t
  · have h2t : bitVecOfFin r₂ i = true := by cases hh : bitVecOfFin r₂ i <;> simp_all
    rcases hfail _ _ h2t h1f with hf | hf
    · exact ⟨xFam (bitVecOfFin r₁), by rw [hev, hev, hms, hf, hsat]; decide⟩
    · exact ⟨xFam (bitVecOfFin r₂), by rw [hev, hev, hms, hf, hsat]; decide⟩
  · have h2f : bitVecOfFin r₂ i = false := by cases hh : bitVecOfFin r₂ i <;> simp_all
    rcases hfail _ _ h1t h2f with hf | hf
    · exact ⟨xFam (bitVecOfFin r₂), by rw [hev, hev, hms, hf, hsat]; decide⟩
    · exact ⟨xFam (bitVecOfFin r₁), by rw [hev, hev, hms, hf, hsat]; decide⟩

private structure PHPSide (n : Nat) (ord : Equiv.Perm (Fin ((n + 1) * n))) (K : Nat) where
  D : OBDD ((n + 1) * n)
  S : CNF ((n + 1) * n)
  f : Fin (n + 1) → Option (Fin n)
  owner : Fin n → Fin (n + 1)
  hord : WellOrderedOBDD ord D = true
  hsub : ∀ c ∈ S, c ∈ phpCNF n
  hev : ∀ x, evalOBDD D x = S.eval x
  hfv : ValidPHPMap S f
  hhmany : (phpHMany f).card ≤ 1
  hfree_hmany : (phpFree f).Nonempty → phpHMany f = ∅
  hpart : (phpC1 f).card + (phpFree f).card + (phpHMany f).card = n
  hntot1 : (phpTotSet S \ phpP1 f).card ≤ 2
  hp1_card : (phpP1 f).card = (phpC1 f).card
  hown : ∀ h ∈ phpC1 f, owner h ∈ phpP1 f ∧ f (owner h) = some h ∧ ∀ p, f p = some h → p = owner h
  hp1 : ∀ p ∈ phpP1 f, ∃ h ∈ phpC1 f, f p = some h ∧ owner h = p

private theorem PHPSide.attack_free {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n) (A : PHPSide n ord K)
    (p q : Fin m → Fin (n + 1)) (h : Fin m → Fin n)
    (hh_inj : Function.Injective h) (hh_free : ∀ r, h r ∈ phpFree A.f)
    (hpq : ∀ r, p r ≠ q r) (hinj : ∀ r, phpInjUnordered n (p r) (q r) (h r) ∈ A.S)
    (hside : ∀ r, decide ((ord.symm (phpVar n (p r) (h r))).val < K) ≠
      decide ((ord.symm (phpVar n (q r) (h r))).val < K)) : 2 ^ m ≤ A.D.size := by
  classical
  let xFam : (Fin m → Bool) → Assignment ((n + 1) * n) := fun b v =>
    if (∃ r : Fin m, v = phpVar n (if b r then p r else q r) (h r)) then true else mapToAssign hn A.f v
  apply obdd_fooling_of_inj_attacks ord K hK A.hord A.hev xFam
  · intro b
    have hbase := validPHPMap_eval_true hn A.hsub A.hfv
    rw [CNF.eval_eq_true_iff] at hbase ⊢; intro c hc
    rcases List.mem_append.mp (A.hsub c hc) with htot | hinj_c
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp htot
      obtain ⟨j, hj⟩ := (phpTotalityClause_eval_iff u _).mp (hbase _ hc)
      rw [phpTotalityClause_eval_iff]; exact ⟨j, by dsimp only [xFam]; split_ifs <;> first | rfl | exact hj⟩
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj_c
      obtain ⟨i₂, hi2, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      have h12 : i₁ ≠ i₂ := fun he => Nat.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hi2).2) (congrArg Fin.val he)
      rw [phpInjectivityClause_eval_iff]; rintro ⟨ht1, ht2⟩
      have hfr : ∀ r u, mapToAssign hn A.f (phpVar n u (h r)) = false := fun r u => by
        rw [mapToAssign_phpVar]; rcases hfu : A.f u with _ | h'
        · rfl
        · have hne : h r ≠ h' := fun he => (Finset.mem_sdiff.mp (hh_free r)).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, he ▸ hfu⟩)
          simp [hne]
      dsimp only [xFam] at ht1 ht2
      split_ifs at ht1 with h1e <;> split_ifs at ht2 with h2e
      · obtain ⟨r₁, hr1⟩ := h1e; obtain ⟨r₂, hr2⟩ := h2e
        obtain ⟨hi1, hj1⟩ := phpVar_inj hr1; obtain ⟨hi2, hj2⟩ := phpVar_inj hr2
        have hr12 := hh_inj (hj1.symm.trans hj2); subst hr12; exact h12 (hi1.trans hi2.symm)
      · obtain ⟨r₁, hr1⟩ := h1e; obtain ⟨_, hj1⟩ := phpVar_inj hr1; subst hj1; rw [hfr r₁ i₂] at ht2; cases ht2
      · obtain ⟨r₂, hr2⟩ := h2e; obtain ⟨_, hj2⟩ := phpVar_inj hr2; subst hj2; rw [hfr r₂ i₁] at ht1; cases ht1
      · exact (phpInjectivityClause_eval_iff i₁ i₂ j _).mp (hbase _ hc) ⟨ht1, ht2⟩
  · intro r
    refine ⟨p r, q r, h r, hpq r, hinj r, hside r,
      fun b hbt => by dsimp only [xFam]; simp [show ∃ r', phpVar n (p r) (h r) =
        phpVar n (if b r' then p r' else q r') (h r') from ⟨r, by simp [hbt]⟩],
      fun b hbf => by dsimp only [xFam]; simp [show ∃ r', phpVar n (q r) (h r) =
        phpVar n (if b r' then p r' else q r') (h r') from ⟨r, by simp [hbf]⟩]⟩

private theorem PHPSide.attack_vacate {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n) (A : PHPSide n ord K)
    (p : Fin m → Fin (n + 1)) (h h' : Fin m → Fin n)
    (hh_inj : Function.Injective h) (hh_c1 : ∀ r, h r ∈ phpC1 A.f)
    (hh'_inj : Function.Injective h') (hh'_free : ∀ r, h' r ∈ phpFree A.f)
    (hp_ntot : ∀ r, p r ∉ phpTotSet A.S)
    (hinj : ∀ r, phpInjUnordered n (p r) (A.owner (h r)) (h r) ∈ A.S)
    (hside : ∀ r, decide ((ord.symm (phpVar n (p r) (h r))).val < K) ≠
      decide ((ord.symm (phpVar n (A.owner (h r)) (h r))).val < K)) : 2 ^ m ≤ A.D.size := by
  classical
  let q : Fin m → Fin (n + 1) := fun r => A.owner (h r)
  have hq_inj : Function.Injective q := fun r₁ r₂ he => by
    have h1 := (A.hown (h r₁) (hh_c1 r₁)).2.1; have h2 := (A.hown (h r₂) (hh_c1 r₂)).2.1
    rw [show A.owner (h r₁) = A.owner (h r₂) from he] at h1; exact hh_inj (Option.some.inj (h1.symm.trans h2))
  have hpq : ∀ r, p r ≠ q r := fun r he =>
    hp_ntot r ((A.hfv.1 (p r)).mp (by rw [he, (A.hown (h r) (hh_c1 r)).2.1]; simp))
  let fA : (Fin m → Bool) → Fin (n + 1) → Option (Fin n) := fun b u =>
    if hu : ∃ r : Fin m, u = q r ∧ b r = true then some (h' (Classical.choose hu)) else A.f u
  have hfA_val : ∀ b, ValidPHPMap A.S (fA b) := fun b => ⟨fun u => by
    dsimp only [fA]; split_ifs with hu
    · obtain ⟨r, rfl, _⟩ := hu
      simp [(A.hfv.1 (q r)).mp (by rw [(A.hown (h r) (hh_c1 r)).2.1]; simp)]
    · exact A.hfv.1 u,
    fun a c hab j hinj_c ⟨ha, hc⟩ => by
      dsimp only [fA] at ha hc; split_ifs at ha with hae <;> split_ifs at hc with hce
      · have hr1 := Classical.choose_spec hae; have hr2 := Classical.choose_spec hce
        exact hab (hr1.1.trans ((hh'_inj (Option.some.inj (ha.trans hc.symm))) ▸ hr2.1.symm))
      · exact (Finset.mem_sdiff.mp (hh'_free _)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c,
        (Option.some.inj ha) ▸ hc⟩)
      · exact (Finset.mem_sdiff.mp (hh'_free _)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a,
        (Option.some.inj hc) ▸ ha⟩)
      · exact A.hfv.2 a c hab j hinj_c ⟨ha, hc⟩⟩
  let xFam : (Fin m → Bool) → Assignment ((n + 1) * n) := fun b v =>
    if (∃ r : Fin m, b r = true ∧ v = phpVar n (p r) (h r)) then true else mapToAssign hn (fA b) v
  apply obdd_fooling_of_inj_attacks ord K hK A.hord A.hev xFam
  · intro b
    have hbase := validPHPMap_eval_true hn A.hsub (hfA_val b)
    rw [CNF.eval_eq_true_iff] at hbase ⊢; intro c hc
    rcases List.mem_append.mp (A.hsub c hc) with htot | hinj_c
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp htot
      obtain ⟨j, hj⟩ := (phpTotalityClause_eval_iff u _).mp (hbase _ hc)
      rw [phpTotalityClause_eval_iff]; exact ⟨j, by dsimp only [xFam]; split_ifs <;> first | rfl | exact hj⟩
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj_c
      obtain ⟨i₂, hi2, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      have h12 : i₁ ≠ i₂ := fun he => Nat.ne_of_lt (of_decide_eq_true (List.mem_filter.mp hi2).2) (congrArg Fin.val he)
      rw [phpInjectivityClause_eval_iff]; rintro ⟨ht1, ht2⟩
      have hvac : ∀ r u, b r = true → mapToAssign hn (fA b) (phpVar n u (h r)) = false := fun r u hbr => by
        rw [mapToAssign_phpVar]; dsimp only [fA]; split_ifs with hu
        · have hne : h r ≠ h' (Classical.choose hu) := fun he => by
            have hfr : A.f (q r) = some (h r) := (A.hown (h r) (hh_c1 r)).2.1
            rw [he] at hfr
            exact (Finset.mem_sdiff.mp (hh'_free _)).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q r, hfr⟩)
          simp [hne]
        · rcases hfu : A.f u with _ | h₀
          · rfl
          · have hne : h r ≠ h₀ := fun he => hu ⟨r, (A.hown (h r) (hh_c1 r)).2.2 u (he ▸ hfu), hbr⟩
            simp [hne]
      dsimp only [xFam] at ht1 ht2; split_ifs at ht1 with h1e <;> split_ifs at ht2 with h2e
      · obtain ⟨r₁, _, hr1⟩ := h1e; obtain ⟨r₂, _, hr2⟩ := h2e
        obtain ⟨hi1, hj1⟩ := phpVar_inj hr1; obtain ⟨hi2, hj2⟩ := phpVar_inj hr2
        have hr12 := hh_inj (hj1.symm.trans hj2); subst hr12; exact h12 (hi1.trans hi2.symm)
      · obtain ⟨r₁, hb1, hr1⟩ := h1e; obtain ⟨_, hj1⟩ := phpVar_inj hr1; subst hj1
        rw [hvac r₁ i₂ hb1] at ht2; cases ht2
      · obtain ⟨r₂, hb2, hr2⟩ := h2e; obtain ⟨_, hj2⟩ := phpVar_inj hr2; subst hj2
        rw [hvac r₂ i₁ hb2] at ht1; cases ht1
      · exact (phpInjectivityClause_eval_iff i₁ i₂ j _).mp (hbase _ hc) ⟨ht1, ht2⟩
  · intro r
    refine ⟨p r, q r, h r, hpq r, hinj r, hside r,
      fun b hbt => by dsimp only [xFam]; simp [show ∃ r', b r' = true ∧ phpVar n (p r) (h r) =
        phpVar n (p r') (h r') from ⟨r, hbt, rfl⟩],
      fun b hbf => by
        dsimp only [xFam]; split_ifs
        · rfl
        · rw [mapToAssign_phpVar]; dsimp only [fA]
          have hnu : ¬(∃ r', q r = q r' ∧ b r' = true) := by
            rintro ⟨r', hqr, hbt'⟩; have := hq_inj hqr; subst this; rw [hbf] at hbt'; cases hbt'
          have hfr : A.f (q r) = some (h r) := (A.hown (h r) (hh_c1 r)).2.1
          simp only [hnu, ↓reduceDIte, hfr]; simp⟩

private theorem PHPSide.attack_cycle {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n) (A : PHPSide n ord K)
    (p q₁ q₂ : Fin m → Fin (n + 1)) (h : Fin m → Fin n)
    (hp_in : ∀ r, p r ∈ phpP1 A.f) (hq1_in : ∀ r, q₁ r ∈ phpP1 A.f) (hq2_in : ∀ r, q₂ r ∈ phpP1 A.f)
    (hh_eq : ∀ r, A.f (q₂ r) = some (h r)) (hpq1 : ∀ r, p r ≠ q₁ r) (hpq2 : ∀ r, p r ≠ q₂ r)
    (hdisj : ∀ r₁ r₂ : Fin m, r₁ ≠ r₂ →
      ∀ u ∈ ({p r₁, q₁ r₁, q₂ r₁} : Finset _), u ∉ ({p r₂, q₁ r₂, q₂ r₂} : Finset _))
    (hinj : ∀ r, phpInjUnordered n (p r) (q₁ r) (h r) ∈ A.S)
    (hside : ∀ r, decide ((ord.symm (phpVar n (p r) (h r))).val < K) ≠
      decide ((ord.symm (phpVar n (q₁ r) (h r))).val < K)) : 2 ^ m ≤ A.D.size := by
  classical
  have hhole : ∀ u ∈ phpP1 A.f, ∃ h₀ ∈ phpC1 A.f, A.f u = some h₀ := fun u hu =>
    let ⟨h₀, hc, hf0, _⟩ := A.hp1 u hu; ⟨h₀, hc, hf0⟩
  let holeOf : Fin (n + 1) → Fin n := fun u => if hu : u ∈ phpP1 A.f then Classical.choose (hhole u hu) else ⟨0, hn⟩
  have hhole_spec : ∀ u ∈ phpP1 A.f, holeOf u ∈ phpC1 A.f ∧ A.f u = some (holeOf u) := fun u hu => by
    dsimp only [holeOf]; simp only [hu, ↓reduceDIte]; exact Classical.choose_spec (hhole u hu)
  have hhole_inj : ∀ u v, u ∈ phpP1 A.f → v ∈ phpP1 A.f → holeOf u = holeOf v → u = v := fun u v hu hv heq => by
    have h1 := hhole_spec u hu; have h2 := hhole_spec v hv; rw [heq] at h1
    exact ((A.hown _ h2.1).2.2 u h1.2).trans ((A.hown _ h2.1).2.2 v h2.2).symm
  have hh_q2 : ∀ r, holeOf (q₂ r) = h r := fun r =>
    Option.some.inj ((hhole_spec (q₂ r) (hq2_in r)).2.symm.trans (hh_eq r))
  let blk : Fin m → Finset (Fin (n + 1)) := fun r => {p r, q₁ r, q₂ r}
  let stepP : Fin m → Bool → Fin (n + 1) → Fin n := fun r b u =>
    if b then if u = p r then h r else if u = q₁ r then holeOf (p r) else holeOf (q₁ r)
    else if q₁ r = q₂ r then holeOf u else if u = q₁ r then h r else if u = q₂ r then holeOf (p r) else holeOf (q₁ r)
  have hstep_img : ∀ r b u, u ∈ blk r → stepP r b u ∈ ({holeOf (p r), holeOf (q₁ r), h r} : Finset _) := by
    intro r b u hu; simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hu; dsimp only [stepP]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]; by_cases h12 : q₁ r = q₂ r
      · simp only [h12, ↓reduceIte]; rcases hu with rfl | rfl | rfl <;> simp [h12, hh_q2]
      · simp only [h12, ↓reduceIte]; split_ifs <;> simp
    · simp only [↓reduceIte]; split_ifs <;> simp
  have hstep_inj : ∀ r b u v, u ∈ blk r → v ∈ blk r → stepP r b u = stepP r b v → u = v := by
    intro r b u v hu hv heq
    have hp_n1 : holeOf (p r) ≠ holeOf (q₁ r) := fun e => hpq1 r (hhole_inj _ _ (hp_in r) (hq1_in r) e)
    have hp_n2 : holeOf (p r) ≠ h r := fun e => hpq2 r (hhole_inj _ _ (hp_in r) (hq2_in r) (e.trans (hh_q2 r).symm))
    simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hu hv; dsimp only [stepP] at heq
    by_cases h12 : q₁ r = q₂ r
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, h12] at heq
        have hu' : u ∈ phpP1 A.f := by rcases hu with rfl | rfl | rfl; exact hp_in r; exact hq1_in r; exact hq2_in r
        have hv' : v ∈ phpP1 A.f := by rcases hv with rfl | rfl | rfl; exact hp_in r; exact hq1_in r; exact hq2_in r
        exact hhole_inj u v hu' hv' heq
      · simp only [↓reduceIte] at heq
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          simp [hpq1 r, hpq2 r, (hpq1 r).symm, (hpq2 r).symm, h12] at heq ⊢
        all_goals (try exact absurd heq hp_n2); (try exact absurd heq hp_n2.symm)
    · have h1_n2 : holeOf (q₁ r) ≠ h r := fun e => h12 (hhole_inj _ _ (hq1_in r) (hq2_in r) (e.trans (hh_q2 r).symm))
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, h12] at heq <;>
        (rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          simp [hpq1 r, hpq2 r, (hpq1 r).symm, (hpq2 r).symm, h12, Ne.symm h12] at heq ⊢) <;>
        (try exact absurd heq hp_n1) <;> (try exact absurd heq hp_n1.symm) <;>
        (try exact absurd heq hp_n2) <;> (try exact absurd heq hp_n2.symm) <;>
        (try exact absurd heq h1_n2) <;> (try exact absurd heq h1_n2.symm)
  let fA : (Fin m → Bool) → Fin (n + 1) → Option (Fin n) := fun b u =>
    if hu : ∃ r : Fin m, u ∈ blk r then some (stepP (Classical.choose hu) (b (Classical.choose hu)) u) else A.f u
  have hfA_blk : ∀ b r u, u ∈ blk r → fA b u = some (stepP r (b r) u) := fun b r u hu => by
    have hex : ∃ r' : Fin m, u ∈ blk r' := ⟨r, hu⟩
    dsimp only [fA]; simp only [hex, ↓reduceDIte]
    have hr' : Classical.choose hex = r := by by_contra hne; exact hdisj _ _ hne u (Classical.choose_spec hex) hu
    rw [hr']
  have hfA_val : ∀ b, ValidPHPMap A.S (fA b) := fun b => ⟨fun u => by
    dsimp only [fA]; split_ifs with hu
    · obtain ⟨r, hur⟩ := hu
      have hu1 : u ∈ phpP1 A.f := by
        simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hur
        rcases hur with rfl | rfl | rfl; exact hp_in r; exact hq1_in r; exact hq2_in r
      simp [(A.hfv.1 u).mp (by rw [(hhole_spec u hu1).2]; simp)]
    · exact A.hfv.1 u,
    fun a c hab j hinj_c ⟨ha, hc⟩ => by
      have hblk_own : ∀ r h₀, h₀ ∈ ({holeOf (p r), holeOf (q₁ r), h r} : Finset _) →
          ∃ w ∈ blk r, w ∈ phpP1 A.f ∧ holeOf w = h₀ := fun r h₀ hh₀ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hh₀
        rcases hh₀ with rfl | rfl | rfl
        · exact ⟨p r, by simp [blk], hp_in r, rfl⟩
        · exact ⟨q₁ r, by simp [blk], hq1_in r, rfl⟩
        · exact ⟨q₂ r, by simp [blk], hq2_in r, hh_q2 r⟩
      dsimp only [fA] at ha hc; split_ifs at ha with hae <;> split_ifs at hc with hce
      · let r₁ := Classical.choose hae; let r₂ := Classical.choose hce
        have heqj : stepP r₁ (b r₁) a = stepP r₂ (b r₂) c := Option.some.inj (ha.trans hc.symm)
        by_cases hrr : r₁ = r₂
        · exact hab (hstep_inj r₁ (b r₁) a c (Classical.choose_spec hae)
            (hrr ▸ Classical.choose_spec hce) (by rw [hrr] at heqj ⊢; exact heqj))
        · obtain ⟨w₁, hw1b, hw1p, hw1h⟩ := hblk_own r₁ _ (hstep_img r₁ (b r₁) a (Classical.choose_spec hae))
          obtain ⟨w₂, hw2b, hw2p, hw2h⟩ := hblk_own r₂ _ (hstep_img r₂ (b r₂) c (Classical.choose_spec hce))
          exact hdisj r₁ r₂ hrr w₁ hw1b ((hhole_inj w₁ w₂ hw1p hw2p (hw1h.trans (heqj.trans hw2h.symm))) ▸ hw2b)
      · let r₁ := Classical.choose hae
        obtain ⟨w₁, hw1b, hw1p, hw1h⟩ := hblk_own r₁ _ (hstep_img r₁ (b r₁) a (Classical.choose_spec hae))
        have hj1 : j = holeOf w₁ := (Option.some.inj ha).symm.trans hw1h.symm
        have hcw := (A.hown _ (hhole_spec w₁ hw1p).1).2.2 c (hj1 ▸ hc)
        have hww := (A.hown _ (hhole_spec w₁ hw1p).1).2.2 w₁ (hhole_spec w₁ hw1p).2
        exact hce ⟨r₁, (hcw.trans hww.symm) ▸ hw1b⟩
      · let r₂ := Classical.choose hce
        obtain ⟨w₂, hw2b, hw2p, hw2h⟩ := hblk_own r₂ _ (hstep_img r₂ (b r₂) c (Classical.choose_spec hce))
        have hj2 : j = holeOf w₂ := (Option.some.inj hc).symm.trans hw2h.symm
        have haw := (A.hown _ (hhole_spec w₂ hw2p).1).2.2 a (hj2 ▸ ha)
        have hww := (A.hown _ (hhole_spec w₂ hw2p).1).2.2 w₂ (hhole_spec w₂ hw2p).2
        exact hae ⟨r₂, (haw.trans hww.symm) ▸ hw2b⟩
      · exact A.hfv.2 a c hab j hinj_c ⟨ha, hc⟩⟩
  apply obdd_fooling_of_inj_attacks ord K hK A.hord A.hev (fun b => mapToAssign hn (fA b))
    (fun b => validPHPMap_eval_true hn A.hsub (hfA_val b))
  intro r
  refine ⟨p r, q₁ r, h r, hpq1 r, hinj r, hside r, fun b hbt => ?_, fun b hbf => ?_⟩
  · rw [mapToAssign_phpVar, hfA_blk b r (p r) (by simp [blk])]; simp [stepP, hbt]
  · rw [mapToAssign_phpVar, hfA_blk b r (q₁ r) (by simp [blk])]
    dsimp only [stepP]; simp only [hbf, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h12
    · simp [h12, hh_q2 r]
    · simp

private theorem PHPSide.lb_of_crossing_set {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n) (A : PHPSide n ord K)
    (BS : Finset (Fin (n + 1))) (hBS_sub : BS ⊆ phpTotSet A.S) (hBS_card : 3 * m + 4 ≤ BS.card)
    (hBS_other : ∀ p ∈ BS, ∀ h₀ : Fin n, A.f p = some h₀ →
      4 * m ≤ (Finset.univ.filter fun h : Fin n =>
        decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)).card) :
    2 ^ m ≤ A.D.size := by
  classical
  let otherOf : Fin (n + 1) → Finset (Fin n) := fun p =>
    match A.f p with
    | some h₀ => Finset.univ.filter fun h =>
        decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)
    | none => ∅
  have hother_card : ∀ p ∈ BS, 4 * m ≤ (otherOf p).card := fun p hp => by
    rcases hfp : A.f p with _ | h₀
    · exact absurd hfp ((A.hfv.1 p).mpr (hBS_sub hp))
    · dsimp only [otherOf]; rw [hfp]; exact hBS_other p hp h₀ hfp
  let Bfree := BS.filter fun p => m ≤ (otherOf p ∩ phpFree A.f).card
  let Bocc := BS \ Bfree
  by_cases hbf : m ≤ Bfree.card
  · let ps := Bfree.toList.take m
    have hps_nd : ps.Nodup := (List.take_sublist _ _).nodup Bfree.nodup_toList
    have hps_len : ps.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hbf
    have hps_mem : ∀ p ∈ ps, p ∈ Bfree := fun p hp => Finset.mem_toList.mp (List.mem_of_mem_take hp)
    have hgreed : ∀ (k : Nat) (hk : k ≤ m), ∃ (hs : List (Fin n)) (hlen : hs.length = k), hs.Nodup ∧
        ∀ (r : Nat) (hr : r < k), hs[r]'(by omega) ∈ otherOf (ps[r]'(by omega)) ∩ phpFree A.f := by
      intro k; induction k with
      | zero => intro _; exact ⟨[], rfl, List.nodup_nil, fun _ hr => by cases hr⟩
      | succ k ih =>
          intro hk; obtain ⟨hs, hs_len, hs_nd, hs_spec⟩ := ih (by omega)
          let p := ps[k]'(by omega)
          have hcard : m ≤ (otherOf p ∩ phpFree A.f).card := (Finset.mem_filter.mp (hps_mem p (List.getElem_mem _))).2
          have hne : ((otherOf p ∩ phpFree A.f) \ hs.toFinset).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hem
            have hle := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)).trans (List.toFinset_card_le hs)
            omega
          obtain ⟨hnew, hhnew⟩ := hne; obtain ⟨hh_in, hh_nin⟩ := Finset.mem_sdiff.mp hhnew
          refine ⟨hs ++ [hnew], by simp [hs_len], List.nodup_append.mpr ⟨hs_nd, List.nodup_singleton _,
            fun a ha b hb he =>
            hh_nin (List.mem_toFinset.mpr ((List.mem_singleton.mp hb ▸ he) ▸ ha))⟩, fun r hr => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
          · rw [List.getElem_append_left (by omega)]; exact hs_spec r hlt
          · simp [hs_len, p, hh_in]
    obtain ⟨hs, hs_len, hs_nd, hs_spec⟩ := hgreed m (Nat.le_refl m)
    let pFn : Fin m → Fin (n + 1) := fun r => ps[r.val]'(by omega)
    let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
    have hp_inj : Function.Injective pFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hps_nd).mp he)
    have hh_inj : Function.Injective hFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he)
    let fFam : (Fin m → Bool) → Fin (n + 1) → Option (Fin n) := fun b u =>
      if hu : ∃ r : Fin m, u = pFn r ∧ b r = true then some (hFn (Classical.choose hu)) else A.f u
    apply obdd_fooling_of_crossing_moves hn ord K hK A.hord A.hsub A.hev fFam
    · intro b; refine ⟨fun u => by
        dsimp only [fFam]; split_ifs with hu
        · have hr := Classical.choose_spec hu
          have hp_tot := hBS_sub (Finset.mem_filter.mp (hps_mem (pFn (Classical.choose hu)) (List.getElem_mem _))).1
          simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_iff]
          exact hr.1.symm ▸ hp_tot
        · exact A.hfv.1 u,
        fun a c hab j hinj_c ⟨ha, hc⟩ => by
          dsimp only [fFam] at ha hc; split_ifs at ha with hae <;> split_ifs at hc with hce
          · have hr1 := Classical.choose_spec hae; have hr2 := Classical.choose_spec hce
            exact hab (hr1.1.trans ((hh_inj (Option.some.inj (ha.trans hc.symm))) ▸ hr2.1.symm))
          · have hj : hFn (Classical.choose hae) = j := Option.some.inj ha
            have hc' : A.f c = some (hs[(Classical.choose hae).val]'(by omega)) := hj.symm ▸ hc
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hs_spec _ (Classical.choose hae).isLt)).2).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc'⟩)
          · have hj : hFn (Classical.choose hce) = j := Option.some.inj hc
            have ha' : A.f a = some (hs[(Classical.choose hce).val]'(by omega)) := hj.symm ▸ ha
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hs_spec _ (Classical.choose hce).isLt)).2).2
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, ha'⟩)
          · exact A.hfv.2 a c hab j hinj_c ⟨ha, hc⟩⟩
    · intro r
      have hp_bs : pFn r ∈ BS := (Finset.mem_filter.mp (hps_mem (pFn r) (List.getElem_mem _))).1
      rcases hf0 : A.f (pFn r) with _ | h₀
      · exact absurd hf0 ((A.hfv.1 _).mpr (hBS_sub hp_bs))
      · refine ⟨pFn r, h₀, hFn r, hBS_sub hp_bs, ?_, fun b => ?_⟩
        · have hmem := (Finset.mem_inter.mp (hs_spec r.val r.isLt)).1
          dsimp only [otherOf] at hmem; rw [hf0] at hmem; exact (Finset.mem_filter.mp hmem).2.symm
        · dsimp only [fFam]; cases hbr : b r
          · have hnu : ¬(∃ r', pFn r = pFn r' ∧ b r' = true) := by
              rintro ⟨r', hpe, hbt⟩; have := hp_inj hpe; subst this; rw [hbr] at hbt; cases hbt
            simp only [hnu, ↓reduceDIte, hf0, Bool.false_eq_true, ↓reduceIte]
          · have hex : ∃ r', pFn r = pFn r' ∧ b r' = true := ⟨r, rfl, hbr⟩
            have hch : Classical.choose hex = r := (hp_inj (Classical.choose_spec hex).1).symm
            simp only [hex, ↓reduceDIte, hch, hbr, ↓reduceIte]
  · have hbocc_card : 2 * m + 3 ≤ (Bocc ∩ phpP1 A.f).card := by
      have hbf_lt : Bfree.card < m := Nat.lt_of_not_ge hbf
      have hsdiff : Bocc.card = BS.card - Bfree.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have hbocc_ge : 2 * m + 5 ≤ Bocc.card := by omega
      have hdiff_sub : Bocc \ (Bocc ∩ phpP1 A.f) ⊆ phpTotSet A.S \ phpP1 A.f := fun p hp =>
        Finset.mem_sdiff.mpr ⟨hBS_sub (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hp).1).1,
          fun hp1 => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hp).1, hp1⟩)⟩
      have hle := (Finset.card_le_card hdiff_sub).trans A.hntot1
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_left] at hle; omega
    have hgreed : ∀ (k : Nat), k ≤ m → ∃ (pFn qFn : Fin k → Fin (n + 1)),
        (∀ r, pFn r ∈ Bocc ∩ phpP1 A.f ∧ qFn r ∈ phpP1 A.f ∧ pFn r ≠ qFn r ∧
          ∃ g ∈ otherOf (pFn r) ∩ phpC1 A.f, A.f (qFn r) = some g) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → pFn r₁ ≠ pFn r₂ ∧ pFn r₁ ≠ qFn r₂ ∧ qFn r₁ ≠ pFn r₂ ∧ qFn r₁ ≠ qFn r₂) := by
      intro k; induction k with
      | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
      | succ k ih =>
          intro hk; obtain ⟨p₀, q₀, hsp₀, hdj₀⟩ := ih (by omega)
          let used : Finset (Fin (n + 1)) := Finset.univ.image p₀ ∪ Finset.univ.image q₀
          have hused_le : used.card ≤ 2 * k := by
            have h1 := Finset.card_union_le (Finset.univ.image p₀) (Finset.univ.image q₀)
            have h2 := Finset.card_image_le (f := p₀) (s := Finset.univ)
            have h3 := Finset.card_image_le (f := q₀) (s := Finset.univ)
            simp only [Finset.card_univ, Fintype.card_fin] at h2 h3; dsimp [used]; omega
          have hp_ne : ((Bocc ∩ phpP1 A.f) \ used).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hem
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem); omega
          obtain ⟨p, hp⟩ := hp_ne; obtain ⟨hp_in, hp_nu⟩ := Finset.mem_sdiff.mp hp
          have hp_bs := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp_in).1).1
          have hp_nbf : (otherOf p ∩ phpFree A.f).card < m := by
            by_contra hge; exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp_in).1).2
              (Finset.mem_filter.mpr ⟨hp_bs, Nat.le_of_not_lt hge⟩)
          have hc1_ge : 3 * m ≤ (otherOf p ∩ phpC1 A.f).card := by
            have hcov : otherOf p ⊆ (otherOf p ∩ phpC1 A.f) ∪ (otherOf p ∩ phpFree A.f) ∪ phpHMany A.f := fun h hh => by
              by_cases h1 : h ∈ phpC1 A.f
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hh, h1⟩))
              · by_cases h2 : h ∈ phpFree A.f
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hh, h2⟩))
                · refine Finset.mem_union_right _ ?_
                  have hu : h ∈ phpUsed A.f := by
                    by_contra hnu; exact h2 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hnu⟩)
                  obtain ⟨u, hu'⟩ := (Finset.mem_filter.mp hu).2
                  have hpos : 0 < (phpOcc A.f h).card :=
                    Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu'⟩⟩
                  have hne1 : (phpOcc A.f h).card ≠ 1 := fun e => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, e⟩)
                  exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, by omega⟩
            have hle := (Finset.card_le_card hcov).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
            have := hother_card p hp_bs; have := A.hhmany; omega
          let used' := insert p used
          let badH := (otherOf p ∩ phpC1 A.f).filter fun g => A.owner g ∈ used'
          have hbad_le : badH.card ≤ used'.card := Finset.card_le_card_of_injOn A.owner
            (fun g hg => (Finset.mem_filter.mp hg).2) fun g₁ hg₁ g₂ hg₂ he => Option.some.inj
              ((he ▸ (A.hown g₁ (Finset.mem_inter.mp (Finset.mem_filter.mp hg₁).1).2).2.1).symm.trans
                (A.hown g₂ (Finset.mem_inter.mp (Finset.mem_filter.mp hg₂).1).2).2.1)
          have hused'_le : used'.card ≤ 2 * k + 1 := (Finset.card_insert_le p used).trans (by omega)
          have hg_ne : ((otherOf p ∩ phpC1 A.f) \ badH).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hem
            have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem); omega
          obtain ⟨g, hg⟩ := hg_ne; obtain ⟨hg_in, hg_nb⟩ := Finset.mem_sdiff.mp hg
          have hg_c1 := (Finset.mem_inter.mp hg_in).2
          let q := A.owner g
          have hq_nu' : q ∉ used' := fun hm => hg_nb (Finset.mem_filter.mpr ⟨hg_in, hm⟩)
          have hqp : p ≠ q := fun he => hq_nu' (he ▸ Finset.mem_insert_self p used)
          have hq_nu : q ∉ used := fun hm => hq_nu' (Finset.mem_insert_of_mem hm)
          let p1 : Fin (k + 1) → Fin (n + 1) := Fin.snoc p₀ p
          let q1 : Fin (k + 1) → Fin (n + 1) := Fin.snoc q₀ q
          refine ⟨p1, q1, ?_, ?_⟩
          · intro r
            refine Fin.lastCases ?_ (fun i => by simpa [p1, q1] using hsp₀ i) r
            dsimp only [p1, q1]; rw [Fin.snoc_last, Fin.snoc_last]
            exact ⟨hp_in, (A.hown g hg_c1).1, hqp, g, hg_in, (A.hown g hg_c1).2.1⟩
          · intro r₁ r₂ hne
            refine Fin.lastCases (fun r₂ hne => Fin.lastCases (fun h => absurd rfl h) (fun i _ => ?_) r₂ hne)
              (fun i r₂ hne => Fin.lastCases (fun _ => ?_) (fun j hij => ?_) r₂ hne) r₁ r₂ hne
            · simp only [p1, q1, Fin.snoc_last, Fin.snoc_castSucc]
              exact ⟨fun e => hp_nu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e.symm⟩)),
                fun e => hp_nu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e.symm⟩)),
                fun e => hq_nu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e.symm⟩)),
                fun e => hq_nu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e.symm⟩))⟩
            · simp only [p1, q1, Fin.snoc_last, Fin.snoc_castSucc]
              exact ⟨fun e => hp_nu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)),
                fun e => hq_nu (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)),
                fun e => hp_nu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩)),
                fun e => hq_nu (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, e⟩))⟩
            · simp only [p1, q1, Fin.snoc_castSucc]
              exact hdj₀ i j (fun e => hij (congrArg Fin.castSucc e))
    obtain ⟨pFn, qFn, hsp, hdisj⟩ := hgreed m (Nat.le_refl m)
    let swp : (Fin m → Bool) → Fin (n + 1) → Fin (n + 1) := fun b u =>
      if h1 : ∃ r : Fin m, u = pFn r ∧ b r = true then qFn (Classical.choose h1)
      else if h2 : ∃ r : Fin m, u = qFn r ∧ b r = true then pFn (Classical.choose h2)
      else u
    have hswp_inv : ∀ b u, swp b (swp b u) = u := fun b u => by
      dsimp only [swp]; by_cases h1 : ∃ r : Fin m, u = pFn r ∧ b r = true
      · simp only [h1, ↓reduceDIte]
        have h1s := Classical.choose_spec h1
        have hnp : ¬(∃ r', qFn (Classical.choose h1) = pFn r' ∧ b r' = true) := by
          rintro ⟨r', hqp, _⟩; by_cases hrr : Classical.choose h1 = r'
          · exact (hsp r').2.2.1 (hrr ▸ hqp).symm
          · exact (hdisj _ _ hrr).2.2.1 hqp
        have hq : ∃ r', qFn (Classical.choose h1) = qFn r' ∧ b r' = true := ⟨Classical.choose h1, rfl, h1s.2⟩
        simp only [hnp, hq, ↓reduceDIte]
        have hr' : Classical.choose hq = Classical.choose h1 := by
          by_contra hne; exact (hdisj _ _ hne).2.2.2 (Classical.choose_spec hq).1.symm
        rw [hr', ← h1s.1]
      · simp only [h1, ↓reduceDIte]; by_cases h2 : ∃ r : Fin m, u = qFn r ∧ b r = true
        · simp only [h2, ↓reduceDIte]
          have h2s := Classical.choose_spec h2
          have hp : ∃ r', pFn (Classical.choose h2) = pFn r' ∧ b r' = true := ⟨Classical.choose h2, rfl, h2s.2⟩
          simp only [hp, ↓reduceDIte]
          have hr' : Classical.choose hp = Classical.choose h2 := by
            by_contra hne; exact (hdisj _ _ hne).1 (Classical.choose_spec hp).1.symm
          rw [hr', ← h2s.1]
        · simp only [h1, h2, ↓reduceDIte]
    apply obdd_fooling_of_crossing_moves hn ord K hK A.hord A.hsub A.hev (fun b u => A.f (swp b u))
    · intro b; refine ⟨fun u => by
        dsimp only [swp]; split_ifs with h1 h2
        · have hr := Classical.choose_spec h1; let r := Classical.choose h1
          have hp_tot := hBS_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hsp r).1).1).1
          obtain ⟨_, _, hfq, _⟩ := A.hp1 _ (hsp r).2.1
          exact ⟨fun _ => hr.1.symm ▸ hp_tot, fun _ => by rw [hfq]; simp⟩
        · have hr := Classical.choose_spec h2; let r := Classical.choose h2
          have hp_tot := hBS_sub (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hsp r).1).1).1
          obtain ⟨_, _, hfq, _⟩ := A.hp1 _ (hsp r).2.1
          have hfp : A.f (pFn r) ≠ none := (A.hfv.1 (pFn r)).mpr hp_tot
          have hq_tot : qFn r ∈ phpTotSet A.S := (A.hfv.1 _).mp (by rw [hfq]; simp)
          exact ⟨fun _ => hr.1.symm ▸ hq_tot, fun _ => hfp⟩
        · exact A.hfv.1 u,
        fun a c hac j hinj_c ⟨ha, hc⟩ => by
          have hne_swp : swp b a ≠ swp b c := fun he =>
            hac ((hswp_inv b a).symm.trans ((congrArg (swp b) he).trans (hswp_inv b c)))
          by_cases hca : swp b a = a ∧ swp b c = c
          · exact A.hfv.2 a c hac j hinj_c ⟨hca.1 ▸ ha, hca.2 ▸ hc⟩
          · have hswp_p1 : ∀ w, swp b w ≠ w → swp b w ∈ phpP1 A.f := fun w hne => by
              dsimp only [swp] at hne ⊢; split_ifs at hne ⊢ with h1 h2
              · exact (hsp _).2.1
              · exact (Finset.mem_inter.mp (hsp _).1).2
              · exact absurd rfl hne
            have huniq : ∀ w ∈ phpP1 A.f, A.f w = some j → ∀ z, A.f z = some j → z = w := fun w hw hfw z hfz => by
              obtain ⟨h₀, hc₀, hfw0, hown0⟩ := A.hp1 w hw
              have heqj := Option.some.inj (hfw.symm.trans hfw0); subst heqj
              exact ((A.hown j hc₀).2.2 z hfz).trans hown0
            by_cases ha_mv : swp b a ≠ a
            · exact hne_swp (huniq _ (hswp_p1 a ha_mv) ha _ hc).symm
            · exact hne_swp (huniq _ (hswp_p1 c (fun hc' => hca ⟨not_not.mp ha_mv, hc'⟩)) hc _ ha)⟩
    · intro r
      have hp_bs := (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hsp r).1).1).1
      obtain ⟨g, hg_in, hfq_g⟩ := (hsp r).2.2.2
      rcases hfp0 : A.f (pFn r) with _ | h₀
      · exact absurd hfp0 ((A.hfv.1 _).mpr (hBS_sub hp_bs))
      · refine ⟨pFn r, h₀, g, hBS_sub hp_bs, ?_, fun b => ?_⟩
        · have hg_o := (Finset.mem_inter.mp hg_in).1
          dsimp only [otherOf] at hg_o; rw [hfp0] at hg_o; exact (Finset.mem_filter.mp hg_o).2.symm
        · dsimp only [swp]; cases hbr : b r
          · have h1 : ¬(∃ r', pFn r = pFn r' ∧ b r' = true) := by
              rintro ⟨r', he, hbt⟩
              have hrr : r = r' := by by_contra hne; exact (hdisj r r' hne).1 he
              subst hrr; rw [hbr] at hbt; cases hbt
            have h2 : ¬(∃ r', pFn r = qFn r' ∧ b r' = true) := by
              rintro ⟨r', he, _⟩
              by_cases hrr : r = r'
              · exact (hsp r).2.2.1 (hrr ▸ he)
              · exact (hdisj r r' hrr).2.1 he
            simp only [h1, h2, ↓reduceDIte, hfp0, Bool.false_eq_true, ↓reduceIte]
          · have h1 : ∃ r', pFn r = pFn r' ∧ b r' = true := ⟨r, rfl, hbr⟩
            have hrr : Classical.choose h1 = r := by
              by_contra hne; exact (hdisj _ _ hne).1 (Classical.choose_spec h1).1.symm
            simp only [h1, ↓reduceDIte, hrr, hfq_g, ↓reduceIte]

private theorem PHPSide.free_ge_of_not_tot {n : Nat} {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat}
    (A : PHPSide n ord K) {U : Finset (Fin (n + 1))} (hU : ∀ p ∈ U, p ∉ phpTotSet A.S) :
    U.card - 1 ≤ (phpFree A.f).card := by
  classical
  have hdisj : Disjoint U (phpTotSet A.S) := Finset.disjoint_left.mpr hU
  have hsum : U.card + (phpTotSet A.S).card ≤ n + 1 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_univ (U ∪ phpTotSet A.S)
  have hused_le : (phpUsed A.f).card ≤ (phpTotSet A.S).card := by
    have hmap : phpUsed A.f ⊆ (phpTotSet A.S).biUnion fun p =>
        match A.f p with | some h => {h} | none => ∅ := fun h hh => by
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hh).2
      exact Finset.mem_biUnion.mpr ⟨p, (A.hfv.1 p).mp (by rw [hp]; simp), by simp [hp]⟩
    refine (Finset.card_le_card hmap).trans (Finset.card_biUnion_le.trans ?_)
    have h1 : ∑ p ∈ phpTotSet A.S, (match A.f p with | some h => ({h} : Finset (Fin n)) | none => ∅).card ≤
        ∑ _ ∈ phpTotSet A.S, 1 := Finset.sum_le_sum fun p _ => by cases A.f p <;> simp
    simpa using h1
  have hfree_eq : (phpFree A.f).card + (phpUsed A.f).card = n := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (phpUsed A.f))
    simpa [phpFree] using h1
  omega

private theorem php_win_LR_one {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n)
    (A B : PHPSide n ord K) (H : Finset (Fin n))
    (hH_card : 2 * m + 3 ≤ H.card)
    (hHA : ∀ h ∈ H, h ∈ phpC1 A.f) (hHB : ∀ h ∈ H, h ∈ phpC1 B.f)
    (hdisj : ∀ h₁ ∈ H, ∀ h₂ ∈ H, A.owner h₁ ≠ B.owner h₂)
    (hside : ∀ h ∈ H, decide ((ord.symm (phpVar n (B.owner h) h)).val < K) ≠
      decide ((ord.symm (phpVar n (A.owner h) h)).val < K))
    (hinj : ∀ h ∈ H, phpInjUnordered n (B.owner h) (A.owner h) h ∈ A.S) : 2 ^ m ≤ A.D.size := by
  classical
  have hownB_inj : Set.InjOn B.owner H := fun h₁ h₁m h₂ h₂m he =>
    Option.some.inj ((he ▸ (B.hown h₁ (hHB h₁ h₁m)).2.1).symm.trans (B.hown h₂ (hHB h₂ h₂m)).2.1)
  have hownA_inj : Set.InjOn A.owner H := fun h₁ h₁m h₂ h₂m he =>
    Option.some.inj ((he ▸ (A.hown h₁ (hHA h₁ h₁m)).2.1).symm.trans (A.hown h₂ (hHA h₂ h₂m)).2.1)
  let H_p1 := H.filter fun h => B.owner h ∈ phpP1 A.f
  let H_nt := H.filter fun h => B.owner h ∉ phpTotSet A.S
  let H_bad := H.filter fun h => B.owner h ∈ phpTotSet A.S \ phpP1 A.f
  have hbad_le : H_bad.card ≤ 2 := (Finset.card_le_card_of_injOn B.owner
    (fun h hh => (Finset.mem_filter.mp hh).2)
    (fun h₁ h₁m h₂ h₂m => hownB_inj (Finset.mem_filter.mp h₁m).1 (Finset.mem_filter.mp h₂m).1)).trans A.hntot1
  have hcov : H ⊆ H_p1 ∪ H_nt ∪ H_bad := fun h hh => by
    by_cases h1 : B.owner h ∈ phpP1 A.f
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, h1⟩))
    · by_cases h2 : B.owner h ∈ phpTotSet A.S
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, Finset.mem_sdiff.mpr ⟨h2, h1⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, h2⟩))
  have hsum : H.card ≤ H_p1.card + H_nt.card + H_bad.card :=
    (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      (Finset.card_union_le _ _) _))
  by_cases hp1_ge : m ≤ H_p1.card
  · let hs := H_p1.toList.take m
    have hs_nd : hs.Nodup := (List.take_sublist _ _).nodup H_p1.nodup_toList
    have hs_len : hs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hp1_ge
    let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
    have hh_mem : ∀ r, hFn r ∈ H_p1 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
    have hh_H : ∀ r, hFn r ∈ H := fun r => (Finset.mem_filter.mp (hh_mem r)).1
    have hh_inj : Function.Injective hFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he)
    exact A.attack_cycle hn hK (fun r => B.owner (hFn r)) (fun r => A.owner (hFn r)) (fun r => A.owner (hFn r)) hFn
      (fun r => (Finset.mem_filter.mp (hh_mem r)).2)
      (fun r => (A.hown _ (hHA _ (hh_H r))).1) (fun r => (A.hown _ (hHA _ (hh_H r))).1)
      (fun r => (A.hown _ (hHA _ (hh_H r))).2.1)
      (fun r => (hdisj _ (hh_H r) _ (hh_H r)).symm) (fun r => (hdisj _ (hh_H r) _ (hh_H r)).symm)
      (fun r₁ r₂ hne u hu1 hu2 => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
        rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with he | he | he <;>
          first | exact hne (hh_inj (hownB_inj (hh_H r₁) (hh_H r₂) he))
                | exact hne (hh_inj (hownA_inj (hh_H r₁) (hh_H r₂) he))
                | exact hdisj _ (hh_H r₂) _ (hh_H r₁) he.symm
                | exact hdisj _ (hh_H r₁) _ (hh_H r₂) he)
      (fun r => hinj _ (hh_H r)) (fun r => hside _ (hh_H r))
  · have hnt_ge : m + 1 ≤ H_nt.card := by omega
    have hfr_ge : m ≤ (phpFree A.f).card := by
      have himg_card : (H_nt.image B.owner).card = H_nt.card := Finset.card_image_of_injOn
        (fun h₁ h₁m h₂ h₂m => hownB_inj (Finset.mem_filter.mp h₁m).1 (Finset.mem_filter.mp h₂m).1)
      have hle := A.free_ge_of_not_tot (U := H_nt.image B.owner) fun p hp => by
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp; exact (Finset.mem_filter.mp hh).2
      omega
    let hs := H_nt.toList.take m; let fs := (phpFree A.f).toList.take m
    have hs_nd : hs.Nodup := (List.take_sublist _ _).nodup H_nt.nodup_toList
    have fs_nd : fs.Nodup := (List.take_sublist _ _).nodup (phpFree A.f).nodup_toList
    have hs_len : hs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left (by omega)
    have fs_len : fs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hfr_ge
    let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
    let fFn : Fin m → Fin n := fun r => fs[r.val]'(by omega)
    have hh_mem : ∀ r, hFn r ∈ H_nt := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
    have hh_H : ∀ r, hFn r ∈ H := fun r => (Finset.mem_filter.mp (hh_mem r)).1
    exact A.attack_vacate hn hK (fun r => B.owner (hFn r)) hFn fFn
      (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he)) (fun r => hHA _ (hh_H r))
      (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff fs_nd).mp he))
      (fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _)))
      (fun r => (Finset.mem_filter.mp (hh_mem r)).2)
      (fun r => hinj _ (hh_H r)) (fun r => hside _ (hh_H r))

private theorem php_win_LR_cell {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n)
    (A B : PHPSide n ord K) (hcov : ∀ c ∈ phpCNF n, c ∈ A.S ∨ c ∈ B.S) (H : Finset (Fin n))
    (hH_card : 4 * m + 6 ≤ H.card) (hHA : ∀ h ∈ H, h ∈ phpC1 A.f) (hHB : ∀ h ∈ H, h ∈ phpC1 B.f)
    (hdisj : ∀ h₁ ∈ H, ∀ h₂ ∈ H, A.owner h₁ ≠ B.owner h₂)
    (hside : ∀ h ∈ H, decide ((ord.symm (phpVar n (B.owner h) h)).val < K) ≠
      decide ((ord.symm (phpVar n (A.owner h) h)).val < K)) :
    2 ^ m ≤ A.D.size ∨ 2 ^ m ≤ B.D.size := by
  classical
  let H1 := H.filter fun h => phpInjUnordered n (B.owner h) (A.owner h) h ∈ A.S
  let H2 := H.filter fun h => phpInjUnordered n (A.owner h) (B.owner h) h ∈ B.S
  have hsub : H ⊆ H1 ∪ H2 := fun h hh => by
    have hne : B.owner h ≠ A.owner h := (hdisj h hh h hh).symm
    rcases hcov _ (phpInjUnordered_mem_phpCNF hne h) with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, phpInjUnordered_comm hne h ▸ h2⟩)
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le H1 H2)
  by_cases h1 : 2 * m + 3 ≤ H1.card
  · exact Or.inl (php_win_LR_one hn hK A B H1 h1 (fun h hm => hHA h (Finset.mem_filter.mp hm).1)
      (fun h hm => hHB h (Finset.mem_filter.mp hm).1)
      (fun h₁ h₁m h₂ h₂m => hdisj h₁ (Finset.mem_filter.mp h₁m).1 h₂ (Finset.mem_filter.mp h₂m).1)
      (fun h hm => hside h (Finset.mem_filter.mp hm).1) (fun h hm => (Finset.mem_filter.mp hm).2))
  · exact Or.inr (php_win_LR_one hn hK B A H2 (by omega) (fun h hm => hHB h (Finset.mem_filter.mp hm).1)
      (fun h hm => hHA h (Finset.mem_filter.mp hm).1)
      (fun h₁ h₁m h₂ h₂m => (hdisj h₂ (Finset.mem_filter.mp h₂m).1 h₁ (Finset.mem_filter.mp h₁m).1).symm)
      (fun h hm => (hside h (Finset.mem_filter.mp hm).1).symm) (fun h hm => (Finset.mem_filter.mp hm).2))

private theorem php_win_FR_cell {n m : Nat} (hn : 1 ≤ n)
    {ord : Equiv.Perm (Fin ((n + 1) * n))} {K : Nat} (hK : K ≤ (n + 1) * n)
    (A B : PHPSide n ord K) (hcov : ∀ c ∈ phpCNF n, c ∈ A.S ∨ c ∈ B.S)
    (H : Finset (Fin n)) (Popp : Finset (Fin (n + 1)))
    (hH_card : 6 * m ≤ H.card) (hP_card : 3 * m + 2 ≤ Popp.card)
    (hHA : ∀ h ∈ H, h ∈ phpFree A.f) (hHB : ∀ h ∈ H, h ∈ phpC1 B.f)
    (hdisj : ∀ p ∈ Popp, ∀ h ∈ H, p ≠ B.owner h)
    (hmiss : ∀ p ∈ Popp, (H.filter fun h =>
      decide ((ord.symm (phpVar n p h)).val < K) = decide ((ord.symm (phpVar n (B.owner h) h)).val < K)).card < 4 * m) :
    2 ^ m ≤ A.D.size ∨ 2 ^ m ≤ B.D.size := by
  classical
  have hownB_inj : Set.InjOn B.owner H := fun h₁ h₁m h₂ h₂m he =>
    Option.some.inj ((he ▸ (B.hown h₁ (hHB h₁ h₁m)).2.1).symm.trans (B.hown h₂ (hHB h₂ h₂m)).2.1)
  by_cases hcase : (∃ p₀ ∈ Popp, p₀ ∉ phpTotSet B.S) ∧ m ≤ (phpFree B.f).card
  · obtain ⟨⟨p₀, hp₀, hp₀_nt⟩, hfrB⟩ := hcase
    let Hgood := H.filter fun h =>
      decide ((ord.symm (phpVar n p₀ h)).val < K) ≠ decide ((ord.symm (phpVar n (B.owner h) h)).val < K)
    have hgood_ge : 2 * m ≤ Hgood.card := by
      have h1 := filter_card_add_not H
        (fun h => decide ((ord.symm (phpVar n p₀ h)).val < K) = decide ((ord.symm (phpVar n (B.owner h) h)).val < K))
      have h2 := hmiss p₀ hp₀; dsimp [Hgood]; omega
    let H1 := Hgood.filter fun h => phpInjUnordered n p₀ (B.owner h) h ∈ A.S
    let H2 := Hgood.filter fun h => phpInjUnordered n p₀ (B.owner h) h ∈ B.S
    have hsub : Hgood ⊆ H1 ∪ H2 := fun h hh => by
      rcases hcov _ (phpInjUnordered_mem_phpCNF (hdisj p₀ hp₀ h (Finset.mem_filter.mp hh).1) h) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, h2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le H1 H2)
    by_cases h1 : m ≤ H1.card
    · let hs := H1.toList.take m
      have hs_nd : hs.Nodup := (List.take_sublist _ _).nodup H1.nodup_toList
      have hs_len : hs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left h1
      let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
      have hm1 : ∀ r, hFn r ∈ H1 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
      have hmg : ∀ r, hFn r ∈ Hgood := fun r => (Finset.mem_filter.mp (hm1 r)).1
      have hmH : ∀ r, hFn r ∈ H := fun r => (Finset.mem_filter.mp (hmg r)).1
      exact Or.inl (A.attack_free hn hK (fun _ => p₀) (fun r => B.owner (hFn r)) hFn
        (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he))
        (fun r => hHA _ (hmH r)) (fun r => hdisj p₀ hp₀ _ (hmH r))
        (fun r => (Finset.mem_filter.mp (hm1 r)).2) (fun r => (Finset.mem_filter.mp (hmg r)).2))
    · let hs := H2.toList.take m; let fs := (phpFree B.f).toList.take m
      have hs_nd : hs.Nodup := (List.take_sublist _ _).nodup H2.nodup_toList
      have fs_nd : fs.Nodup := (List.take_sublist _ _).nodup (phpFree B.f).nodup_toList
      have hs_len : hs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left (by omega)
      have fs_len : fs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hfrB
      let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
      let fFn : Fin m → Fin n := fun r => fs[r.val]'(by omega)
      have hm2 : ∀ r, hFn r ∈ H2 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
      have hmg : ∀ r, hFn r ∈ Hgood := fun r => (Finset.mem_filter.mp (hm2 r)).1
      have hmH : ∀ r, hFn r ∈ H := fun r => (Finset.mem_filter.mp (hmg r)).1
      exact Or.inr (B.attack_vacate hn hK (fun _ => p₀) hFn fFn
        (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he)) (fun r => hHB _ (hmH r))
        (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff fs_nd).mp he))
        (fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _)))
        (fun _ => hp₀_nt) (fun r => (Finset.mem_filter.mp (hm2 r)).2) (fun r => (Finset.mem_filter.mp (hmg r)).2))
  · have hP1_ge : 2 * m ≤ (Popp ∩ phpP1 B.f).card := by
      have hnt_le : (Popp \ phpTotSet B.S).card ≤ m := by
        by_cases hex : ∃ p₀ ∈ Popp, p₀ ∉ phpTotSet B.S
        · have hfr_lt : (phpFree B.f).card < m := by by_contra hge; exact hcase ⟨hex, Nat.le_of_not_lt hge⟩
          have hle := B.free_ge_of_not_tot (U := Popp \ phpTotSet B.S) fun p hp => (Finset.mem_sdiff.mp hp).2
          omega
        · have hem : Popp \ phpTotSet B.S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp =>
            hex ⟨p, (Finset.mem_sdiff.mp hp).1, (Finset.mem_sdiff.mp hp).2⟩
          rw [hem]; simp
      have hcovP : Popp ⊆ (Popp ∩ phpP1 B.f) ∪ (Popp \ phpTotSet B.S) ∪ (phpTotSet B.S \ phpP1 B.f) := fun p hp => by
        by_cases h1 : p ∈ phpP1 B.f
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, h1⟩))
        · by_cases h2 : p ∈ phpTotSet B.S
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h2, h1⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hp, h2⟩))
      have hle := (Finset.card_le_card hcovP).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have := B.hntot1; omega
    let ps := (Popp ∩ phpP1 B.f).toList.take (2 * m)
    have hps_nd : ps.Nodup := (List.take_sublist _ _).nodup (Popp ∩ phpP1 B.f).nodup_toList
    have hps_len : ps.length = 2 * m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hP1_ge
    have hps_mem : ∀ p ∈ ps, p ∈ Popp ∩ phpP1 B.f := fun p hp => Finset.mem_toList.mp (List.mem_of_mem_take hp)
    have hgreed : ∀ (k : Nat) (hk : k ≤ 2 * m), ∃ (hs : List (Fin n)) (hlen : hs.length = k), hs.Nodup ∧
        ∀ (r : Nat) (hr : r < k), hs[r]'(by omega) ∈ H ∧
          decide ((ord.symm (phpVar n (ps[r]'(by omega)) (hs[r]'(by omega)))).val < K) ≠
            decide ((ord.symm (phpVar n (B.owner (hs[r]'(by omega))) (hs[r]'(by omega)))).val < K) := by
      intro k; induction k with
      | zero => intro _; exact ⟨[], rfl, List.nodup_nil, fun _ hr => by cases hr⟩
      | succ k ih =>
          intro hk; obtain ⟨hs, hs_len, hs_nd, hs_sp⟩ := ih (by omega)
          let p := ps[k]'(by omega)
          have hp_popp := (Finset.mem_inter.mp (hps_mem p (List.getElem_mem _))).1
          let Hgood := H.filter fun h =>
            decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n (B.owner h) h)).val < K)
          have hgood_ge : 2 * m < Hgood.card + 1 := by
            have h1 := filter_card_add_not H
              (fun h => decide ((ord.symm (phpVar n p h)).val < K) = decide ((ord.symm (phpVar n
                (B.owner h) h)).val < K))
            have h2 := hmiss p hp_popp; dsimp [Hgood]; omega
          have hne : (Hgood \ hs.toFinset).Nonempty := by
            rw [Finset.nonempty_iff_ne_empty]; intro hem
            have hle := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)).trans (List.toFinset_card_le hs)
            omega
          obtain ⟨hnew, hhnew⟩ := hne; obtain ⟨hh_g, hh_nu⟩ := Finset.mem_sdiff.mp hhnew
          refine ⟨hs ++ [hnew], by simp [hs_len], List.nodup_append.mpr ⟨hs_nd, List.nodup_singleton _,
            fun a ha b hb he =>
            hh_nu (List.mem_toFinset.mpr ((List.mem_singleton.mp hb ▸ he) ▸ ha))⟩, fun r hr => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
          · rw [List.getElem_append_left (by omega)]; exact hs_sp r hlt
          · have hge : hs.length ≤ r := by omega
            simp only [List.getElem_append_right hge, hs_len, Nat.sub_self, List.getElem_cons_zero]
            exact Finset.mem_filter.mp hh_g
    obtain ⟨hs, hs_len, hs_nd, hs_sp⟩ := hgreed (2 * m) (Nat.le_refl _)
    let idxs : Finset (Fin (2 * m)) := Finset.univ
    let I1 := idxs.filter fun r => phpInjUnordered n (ps[r.val]'(by omega)) (B.owner (hs[r.val]'(by omega)))
      (hs[r.val]'(by omega)) ∈ A.S
    let I2 := idxs.filter fun r => phpInjUnordered n (ps[r.val]'(by omega)) (B.owner (hs[r.val]'(by omega)))
      (hs[r.val]'(by omega)) ∈ B.S
    have hcovI : idxs ⊆ I1 ∪ I2 := fun r _ => by
      have hp_in := (Finset.mem_inter.mp (hps_mem (ps[r.val]'(by omega)) (List.getElem_mem _))).1
      rcases hcov _ (phpInjUnordered_mem_phpCNF (hdisj _ hp_in _ (hs_sp r.val r.isLt).1) _) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h2⟩)
    have hcardI : 2 * m ≤ I1.card + I2.card := by
      have h1 := (Finset.card_le_card hcovI).trans (Finset.card_union_le I1 I2)
      simpa [idxs] using h1
    by_cases h1 : m ≤ I1.card
    · let rs := I1.toList.take m
      have rs_nd : rs.Nodup := (List.take_sublist _ _).nodup I1.nodup_toList
      have rs_len : rs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left h1
      let idxFn : Fin m → Fin (2 * m) := fun r => rs[r.val]'(by omega)
      have hidx_inj : Function.Injective idxFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff rs_nd).mp he)
      have hidx_mem : ∀ r, idxFn r ∈ I1 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
      exact Or.inl (A.attack_free hn hK (fun r => ps[(idxFn r).val]'(by omega))
        (fun r => B.owner (hs[(idxFn r).val]'(by omega))) (fun r => hs[(idxFn r).val]'(by omega))
        (fun r₁ r₂ he => hidx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he)))
        (fun r => hHA _ (hs_sp _ (idxFn r).isLt).1)
        (fun r => hdisj _ (Finset.mem_inter.mp (hps_mem _ (List.getElem_mem _))).1 _ (hs_sp _ (idxFn r).isLt).1)
        (fun r => (Finset.mem_filter.mp (hidx_mem r)).2) (fun r => (hs_sp _ (idxFn r).isLt).2))
    · let rs := I2.toList.take m
      have rs_nd : rs.Nodup := (List.take_sublist _ _).nodup I2.nodup_toList
      have rs_len : rs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left (by omega)
      let idxFn : Fin m → Fin (2 * m) := fun r => rs[r.val]'(by omega)
      have hidx_inj : Function.Injective idxFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff rs_nd).mp he)
      have hidx_mem : ∀ r, idxFn r ∈ I2 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
      exact Or.inr (B.attack_cycle hn hK (fun r => ps[(idxFn r).val]'(by omega))
        (fun r => B.owner (hs[(idxFn r).val]'(by omega))) (fun r => B.owner (hs[(idxFn r).val]'(by omega)))
        (fun r => hs[(idxFn r).val]'(by omega))
        (fun r => (Finset.mem_inter.mp (hps_mem _ (List.getElem_mem _))).2)
        (fun r => (B.hown _ (hHB _ (hs_sp _ (idxFn r).isLt).1)).1)
        (fun r => (B.hown _ (hHB _ (hs_sp _ (idxFn r).isLt).1)).1)
        (fun r => (B.hown _ (hHB _ (hs_sp _ (idxFn r).isLt).1)).2.1)
        (fun r => hdisj _ (Finset.mem_inter.mp (hps_mem _ (List.getElem_mem _))).1 _ (hs_sp _ (idxFn r).isLt).1)
        (fun r => hdisj _ (Finset.mem_inter.mp (hps_mem _ (List.getElem_mem _))).1 _ (hs_sp _ (idxFn r).isLt).1)
        (fun r₁ r₂ hne u hu1 hu2 => by
          have hlt1 : (idxFn r₁).val < ps.length := by rw [hps_len]; exact (idxFn r₁).isLt
          have hlt2 : (idxFn r₂).val < ps.length := by rw [hps_len]; exact (idxFn r₂).isLt
          have hp1 := (Finset.mem_inter.mp (hps_mem (ps[(idxFn r₁).val]'hlt1) (List.getElem_mem hlt1))).1
          have hp2 := (Finset.mem_inter.mp (hps_mem (ps[(idxFn r₂).val]'hlt2) (List.getElem_mem hlt2))).1
          have hh1 := (hs_sp _ (idxFn r₁).isLt).1; have hh2 := (hs_sp _ (idxFn r₂).isLt).1
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
          rcases hu1 with rfl | rfl | rfl <;> rcases hu2 with he | he | he <;>
            first | exact hne (hidx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hps_nd).mp he)))
                  | exact hne (hidx_inj (Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp (hownB_inj hh1 hh2 he))))
                  | exact hdisj _ hp1 _ hh2 he | exact hdisj _ hp2 _ hh1 he.symm)
        (fun r => (Finset.mem_filter.mp (hidx_mem r)).2) (fun r => (hs_sp _ (idxFn r).isLt).2))

/-- **Exponential `OBDD(∧, reorder)` Lower Bound on `phpCNF n` (`obddReorderConj_php_exp_lb`,
Itsykson–Knop–Romashchenko–Sokolov 2020, `doi:10.1017/jsl.2019.53`):**
Every projection-free dynamic `OBDDReorderConjProof (phpCNF n)` requires total OBDD node count
at least `2 ^ (n / 512)`. -/
theorem obddReorderConj_php_exp_lb {n : Nat} (P : OBDDReorderConjProof (phpCNF n)) :
    2 ^ (n / 512) ≤ P.totalSize := by
  classical
  by_cases hn2048 : n < 2048
  · by_cases hn512 : n < 512
    · have h0 : n / 512 = 0 := Nat.div_eq_of_lt hn512
      rw [h0, Nat.pow_zero]
      exact (List.length_pos_of_ne_nil P.nonempty).trans_le (reorderConj_len_le_totalSize P)
    · have hle : 2 ^ (n / 512) ≤ 8 := by
        have hd : n / 512 ≤ 3 := by omega
        exact (Nat.pow_le_pow_right (by decide) hd).trans (by decide)
      exact hle.trans ((by omega : 8 ≤ n + 1).trans (phpCNF_reorderConj_totality_lb (by omega) P))
  have hn : 2048 ≤ n := Nat.le_of_not_lt hn2048
  have hn1 : 1 ≤ n := by omega
  let m : Nat := n / 512
  have hm4 : 4 ≤ m := by dsimp [m]; omega
  have h512m : 512 * m ≤ n := Nat.mul_div_le n 512
  have hsat1 : ∀ c ∈ phpCNF n, ∃ x : Assignment ((n + 1) * n), c.eval x = true := by
    intro c hc; rcases List.mem_append.mp hc with ht | hi
    · obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht
      exact ⟨fun _ => true, (phpTotalityClause_eval_iff p _).mpr ⟨⟨0, by omega⟩, rfl⟩⟩
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hi; obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨h, _, rfl⟩ := List.mem_map.mp h2
      exact ⟨fun _ => false, (phpInjectivityClause_eval_iff i₁ i₂ h _).mpr (by simp)⟩
  obtain ⟨ord, D₁, D₂, S₁, S₂, hord₁, hord₂, hsz₁, hsz₂, hsub₁, hsub₂, hev₁, hev₂, hsat₁, hsat₂, huns⟩ :=
    obddReorderConj_first_unsat_conj hsat1 P
  have hcov : ∀ c ∈ phpCNF n, c ∈ S₁ ∨ c ∈ S₂ := fun c hc =>
    List.mem_append.mp (phpCNF_min_unsat hn1 (fun d hd => (List.mem_append.mp hd).elim (hsub₁ d) (hsub₂ d)) huns c hc)
  let N := (n + 1) * n
  let Lset : Nat → Fin (n + 1) → Finset (Fin n) := fun K p =>
    Finset.univ.filter fun h : Fin n => (ord.symm (phpVar n p h)).val < K
  let PLof : Nat → Finset (Fin (n + 1)) := fun K => Finset.univ.filter fun p => n / 2 ≤ (Lset K p).card
  have hIVT : ∀ (K : Nat), K ≤ N → (PLof K).card ≤ n / 2 →
      ∃ K' : Nat, K ≤ K' ∧ K' ≤ N ∧ (PLof K').card = n / 2 := by
    have hstep : ∀ K < N, (PLof (K + 1)).card ≤ (PLof K).card + 1 := by
      intro K hKlt
      let v0 : Fin N := ord ⟨K, hKlt⟩
      let p0 : Fin (n + 1) := ⟨v0.val / n, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact v0.isLt)⟩
      have hsubP : PLof (K + 1) ⊆ insert p0 (PLof K) := fun p hp => by
        by_cases hpp : p = p0
        · exact Finset.mem_insert.mpr (Or.inl hpp)
        · refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ p, ?_⟩)
          have heqL : Lset (K + 1) p = Lset K p := by
            ext h; simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hlt; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | heq
              · exact h1
              · exfalso
                have hv_eq : phpVar n p h = v0 := ord.symm.injective (Fin.ext (by simp [v0, heq]))
                have hdiv : (phpVar n p h).val / n = p.val := by
                  dsimp [phpVar]; rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h.isLt, Nat.add_zero]
                exact hpp (Fin.ext (by dsimp [p0]; rw [← hv_eq, hdiv]))
            · intro hlt; omega
          rw [← heqL]; exact (Finset.mem_filter.mp hp).2
      exact (Finset.card_le_card hsubP).trans (Finset.card_insert_le p0 (PLof K))
    have htop : (PLof N).card = n + 1 := by
      have heq : PLof N = Finset.univ := by
        ext p; simp only [PLof, Lset, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have hlt : ∀ h : Fin n, (ord.symm (phpVar n p h)).val < N := fun h => (ord.symm _).isLt
        simp [hlt]; omega
      rw [heq]; simp
    have hdesc : ∀ d : Nat, ∀ K : Nat, K + d = N → (PLof K).card ≤ n / 2 →
        ∃ K' : Nat, K ≤ K' ∧ K' ≤ N ∧ (PLof K').card = n / 2 := by
      intro d; induction d with
      | zero => intro K hK hle; have hEq : K = N := by omega
                rw [hEq, htop] at hle; omega
      | succ d ih =>
          intro K hK hle
          by_cases h1 : (PLof (K + 1)).card ≤ n / 2
          · obtain ⟨K', h1', h2', h3'⟩ := ih (K + 1) (by omega) h1
            exact ⟨K', by omega, h2', h3'⟩
          · have hst := hstep K (by omega)
            have hlt_n2 : n / 2 < (PLof (K + 1)).card := Nat.lt_of_not_ge h1
            exact ⟨K, by omega, by omega, by omega⟩
    intro K hK hle; exact hdesc (N - K) K (by omega) hle
  have hPL0 : (PLof 0).card = 0 := by
    have : PLof 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun p hp => by
      have hcard := (Finset.mem_filter.mp hp).2
      have hem : Lset 0 p = ∅ := by ext h; simp [Lset]
      rw [hem] at hcard; simp at hcard; omega
    rw [this]; rfl
  obtain ⟨K, _, hK, hPL_card⟩ := hIVT 0 (Nat.zero_le N) (by rw [hPL0]; exact Nat.zero_le _)
  obtain ⟨f₁, own₁, hfv₁, hhm₁, hfh₁, hpt₁, hnt₁, hp1c₁, hown₁, hp1₁⟩ := exists_maxUsed_sat_map hsat₁
  obtain ⟨f₂, own₂, hfv₂, hhm₂, hfh₂, hpt₂, hnt₂, hp1c₂, hown₂, hp1₂⟩ := exists_maxUsed_sat_map hsat₂
  let A : PHPSide n ord K := ⟨D₁, S₁, f₁, own₁, hord₁, hsub₁, hev₁, hfv₁, hhm₁, hfh₁, hpt₁, hnt₁, hp1c₁, hown₁, hp1₁⟩
  let B : PHPSide n ord K := ⟨D₂, S₂, f₂, own₂, hord₂, hsub₂, hev₂, hfv₂, hhm₂, hfh₂, hpt₂, hnt₂, hp1c₂, hown₂, hp1₂⟩
  suffices hgoal : 2 ^ m ≤ A.D.size ∨ 2 ^ m ≤ B.D.size by
    exact hgoal.elim (fun h => h.trans hsz₁) (fun h => h.trans hsz₂)
  let PL := PLof K; let PR := Finset.univ \ PL
  let Rset : Fin (n + 1) → Finset (Fin n) := fun p =>
    Finset.univ.filter fun h : Fin n => K ≤ (ord.symm (phpVar n p h)).val
  have hLR_sum : ∀ p, (Lset K p).card + (Rset p).card = n := fun p => by
    have h1 := filter_card_add_not (Finset.univ : Finset (Fin n)) (fun h : Fin n => (ord.symm (phpVar n p h)).val < K)
    have heq : (Finset.univ.filter fun h : Fin n => ¬((ord.symm (phpVar n p h)).val < K)) = Rset p := by
      ext h; simp [Rset]
    rw [heq] at h1; simpa [Lset] using h1
  have hPR_card : PR.card = n + 1 - n / 2 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ PL)
    simp only [Finset.card_univ, Fintype.card_fin] at h1; dsimp [PR, PL] at h1 ⊢; omega
  let BL := PL.filter fun p => 4 * m ≤ (Rset p).card
  let BR := PR.filter fun q => 4 * m ≤ (Lset K q).card
  let Bal := BL ∪ BR
  have hBal_other : ∀ p ∈ Bal, ∀ h₀ : Fin n,
      4 * m ≤ (Finset.univ.filter fun h : Fin n =>
        decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)).card := by
    intro p hp h₀
    have hL4 : 4 * m ≤ (Lset K p).card ∧ 4 * m ≤ (Rset p).card := by
      rcases Finset.mem_union.mp hp with hL | hR
      · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).2
        have h2 := (Finset.mem_filter.mp hL).2; exact ⟨by omega, h2⟩
      · have h1 : (Lset K p).card < n / 2 := by
          by_contra hge; exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hR).1).2
            (Finset.mem_filter.mpr ⟨Finset.mem_univ p, Nat.le_of_not_lt hge⟩)
        have h2 := (Finset.mem_filter.mp hR).2; have := hLR_sum p; exact ⟨h2, by omega⟩
    by_cases hs0 : (ord.symm (phpVar n p h₀)).val < K
    · have heq : (Finset.univ.filter fun h : Fin n =>
          decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)) = Rset p := by
        ext h; simp [Rset, hs0]
      rw [heq]; exact hL4.2
    · have heq : (Finset.univ.filter fun h : Fin n =>
          decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)) = Lset K p := by
        ext h; simp [Lset, hs0]
      rw [heq]; exact hL4.1
  -- Geometry 1: `6 * m + 8 ≤ Bal.card`
  by_cases hG1 : 6 * m + 8 ≤ Bal.card
  · have hcovB : Bal ⊆ (Bal ∩ phpTotSet A.S) ∪ (Bal ∩ phpTotSet B.S) := fun p hp => by
      rcases hcov (phpTotalityClause n p) (List.mem_append_left _
        (List.mem_map.mpr ⟨p, List.mem_finRange p, rfl⟩)) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h1⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨Finset.mem_univ p, h2⟩⟩)
    have hsum := (Finset.card_le_card hcovB).trans (Finset.card_union_le _ _)
    by_cases h1 : 3 * m + 4 ≤ (Bal ∩ phpTotSet A.S).card
    · exact Or.inl (A.lb_of_crossing_set hn1 hK _ Finset.inter_subset_right h1
        fun p hp h₀ _ => hBal_other p (Finset.mem_inter.mp hp).1 h₀)
    · exact Or.inr (B.lb_of_crossing_set hn1 hK _ Finset.inter_subset_right (by omega)
        fun p hp h₀ _ => hBal_other p (Finset.mem_inter.mp hp).1 h₀)
  -- Geometry 2: `Bal.card < 6 * m + 8`
  have hBal_lt : Bal.card < 6 * m + 8 := Nat.lt_of_not_ge hG1
  let PL' := PL \ BL; let PR' := PR \ BR
  have hPL'_card : 250 * m - 7 ≤ PL'.card := by
    have hle : BL.card ≤ Bal.card := Finset.card_le_card Finset.subset_union_left
    have hpl : PL.card = n / 2 := hPL_card
    have hsdiff : PL'.card = PL.card - BL.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega
  have hPR'_card : 250 * m - 6 ≤ PR'.card := by
    have hle : BR.card ≤ Bal.card := Finset.card_le_card Finset.subset_union_right
    have hsdiff : PR'.card = PR.card - BR.card := Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega
  have hPL'_R : ∀ p ∈ PL', (Rset p).card < 4 * m := fun p hp => by
    by_contra hge; exact (Finset.mem_sdiff.mp hp).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, Nat.le_of_not_lt hge⟩)
  have hPR'_L : ∀ q ∈ PR', (Lset K q).card < 4 * m := fun q hq => by
    by_contra hge; exact (Finset.mem_sdiff.mp hq).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hq).1, Nat.le_of_not_lt hge⟩)
  have hLR_disj : ∀ p ∈ PL', ∀ q ∈ PR', p ≠ q := fun p hp q hq he =>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).2 (he ▸ (Finset.mem_sdiff.mp hp).1)
  let wrongOf : PHPSide n ord K → Finset (Fin (n + 1)) := fun X =>
    (PL' ∩ phpP1 X.f).filter (fun p => ∃ h ∈ Rset p, X.f p = some h) ∪
    (PR' ∩ phpP1 X.f).filter (fun q => ∃ h ∈ Lset K q, X.f q = some h)
  have hwrong_win : ∀ (X : PHPSide n ord K), 3 * m + 4 ≤ (wrongOf X).card → 2 ^ m ≤ X.D.size := by
    intro X hXw
    refine X.lb_of_crossing_set hn1 hK (wrongOf X) ?_ hXw ?_
    · intro p hp; rcases Finset.mem_union.mp hp with hL | hR
      · obtain ⟨h₀, _, hf0, _⟩ := X.hp1 p (Finset.mem_inter.mp (Finset.mem_filter.mp hL).1).2
        exact (X.hfv.1 p).mp (by rw [hf0]; simp)
      · obtain ⟨h₀, _, hf0, _⟩ := X.hp1 p (Finset.mem_inter.mp (Finset.mem_filter.mp hR).1).2
        exact (X.hfv.1 p).mp (by rw [hf0]; simp)
    · intro p hp h₀ hf0
      rcases Finset.mem_union.mp hp with hL | hR
      · obtain ⟨h', hh'R, hfp'⟩ := (Finset.mem_filter.mp hL).2
        have heq : h₀ = h' := Option.some.inj (hf0.symm.trans hfp')
        have hns : ¬((ord.symm (phpVar n p h₀)).val < K) := by
          have := (Finset.mem_filter.mp (heq.symm ▸ hh'R)).2; omega
        have hf_eq : (Finset.univ.filter fun h : Fin n =>
            decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)) = Lset K p := by
          ext h; simp [Lset, hns]
        rw [hf_eq]; have := hPL'_R p (Finset.mem_inter.mp (Finset.mem_filter.mp hL).1).1; have := hLR_sum p; omega
      · obtain ⟨h', hh'L, hfp'⟩ := (Finset.mem_filter.mp hR).2
        have heq : h₀ = h' := Option.some.inj (hf0.symm.trans hfp')
        have h0L : h₀ ∈ Lset K p := heq.symm ▸ hh'L
        have hs : (ord.symm (phpVar n p h₀)).val < K := (Finset.mem_filter.mp h0L).2
        have hf_eq : (Finset.univ.filter fun h : Fin n =>
            decide ((ord.symm (phpVar n p h)).val < K) ≠ decide ((ord.symm (phpVar n p h₀)).val < K)) = Rset p := by
          ext h; simp [Rset, hs]
        rw [hf_eq]; have := hPR'_L p (Finset.mem_inter.mp (Finset.mem_filter.mp hR).1).1; have := hLR_sum p; omega
  by_cases hWA : 3 * m + 4 ≤ (wrongOf A).card
  · exact Or.inl (hwrong_win A hWA)
  by_cases hWB : 3 * m + 4 ≤ (wrongOf B).card
  · exact Or.inr (hwrong_win B hWB)
  let badOf : PHPSide n ord K → Finset (Fin n) := fun X =>
    phpHMany X.f ∪ (phpC1 X.f).filter fun h => X.owner h ∈ Bal ∪ wrongOf X
  have hbad_card : ∀ (X : PHPSide n ord K), (wrongOf X).card < 3 * m + 4 → (badOf X).card ≤ 9 * m + 11 := by
    intro X hXw
    have h1 : ((phpC1 X.f).filter fun h => X.owner h ∈ Bal ∪ wrongOf X).card ≤ (Bal ∪ wrongOf X).card :=
      Finset.card_le_card_of_injOn X.owner (fun h hh => (Finset.mem_filter.mp hh).2) fun h₁ h₁m h₂ h₂m he =>
        Option.some.inj ((he ▸ (X.hown h₁ (Finset.mem_filter.mp h₁m).1).2.1).symm.trans
          (X.hown h₂ (Finset.mem_filter.mp h₂m).1).2.1)
    have h2 := Finset.card_union_le (phpHMany X.f) ((phpC1 X.f).filter fun h => X.owner h ∈ Bal ∪ wrongOf X)
    have h3 := Finset.card_union_le Bal (wrongOf X)
    have := X.hhmany; dsimp [badOf]; omega
  let goodH : Finset (Fin n) := Finset.univ \ (badOf A ∪ badOf B)
  have hgoodH_card : n - 18 * m - 22 ≤ goodH.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (badOf A ∪ badOf B))
    have h2 := Finset.card_union_le (badOf A) (badOf B)
    have hA := hbad_card A (Nat.lt_of_not_ge hWA); have hB := hbad_card B (Nat.lt_of_not_ge hWB)
    simp only [Finset.card_univ, Fintype.card_fin] at h1; dsimp [goodH]; omega
  -- 3-way status of `h ∈ goodH` in a `PHPSide`: `0 = Free`, `1 = L`, `2 = R`
  let stOf : PHPSide n ord K → Fin n → Fin 3 := fun X h =>
    if h ∈ phpFree X.f then 0 else if X.owner h ∈ PL' then 1 else 2
  have hst_spec : ∀ (X : PHPSide n ord K) (h : Fin n), h ∉ badOf X →
      (stOf X h = 0 → h ∈ phpFree X.f) ∧
      (stOf X h = 1 → h ∈ phpC1 X.f ∧ X.owner h ∈ PL' ∧ h ∈ Lset K (X.owner h)) ∧
      (stOf X h = 2 → h ∈ phpC1 X.f ∧ X.owner h ∈ PR' ∧ h ∈ Rset (X.owner h)) := by
    intro X h hnb
    have hnm : h ∉ phpHMany X.f := fun hm => hnb (Finset.mem_union_left _ hm)
    have hc1_of_nf : h ∉ phpFree X.f → h ∈ phpC1 X.f := fun hnf => by
      have hu : h ∈ phpUsed X.f := by by_contra hnu; exact hnf (Finset.mem_sdiff.mpr ⟨Finset.mem_univ h, hnu⟩)
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hu).2
      have hpos : 0 < (phpOcc X.f h).card :=
        Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
      have hn2 : ¬(2 ≤ (phpOcc X.f h).card) := fun h2 => hnm (Finset.mem_filter.mpr ⟨Finset.mem_univ h, h2⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, by omega⟩
    have hnbw : h ∈ phpC1 X.f → X.owner h ∉ Bal ∧ X.owner h ∉ wrongOf X := fun hc1 => by
      have hn : X.owner h ∉ Bal ∪ wrongOf X := fun hm =>
        hnb (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hc1, hm⟩))
      exact ⟨fun h1 => hn (Finset.mem_union_left _ h1), fun h2 => hn (Finset.mem_union_right _ h2)⟩
    refine ⟨(fun h0 => by dsimp only [stOf] at h0; split_ifs at h0 with hf <;> (first | exact hf | cases h0)),
      (fun h1 => by
        dsimp only [stOf] at h1; split_ifs at h1 with hf hpl <;> try cases h1
        have hc1 := hc1_of_nf hf; obtain ⟨_, hnw⟩ := hnbw hc1
        refine ⟨hc1, hpl, ?_⟩
        by_contra hnL
        have hR : h ∈ Rset (X.owner h) := Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
          have : ¬((ord.symm (phpVar n (X.owner h) h)).val < K) :=
            fun ht => hnL (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ht⟩)
          omega⟩
        exact hnw (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hpl, (X.hown h hc1).1⟩,
          h, hR, (X.hown h hc1).2.1⟩))),
      (fun h2 => by
        dsimp only [stOf] at h2; split_ifs at h2 with hf hpl <;> try cases h2
        have hc1 := hc1_of_nf hf; obtain ⟨hnbal, hnw⟩ := hnbw hc1
        have hpr : X.owner h ∈ PR' := by
          by_cases hinL : X.owner h ∈ PL
          · exfalso; exact hpl (Finset.mem_sdiff.mpr ⟨hinL, fun hbl => hnbal (Finset.mem_union_left _ hbl)⟩)
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hinL⟩,
              fun hbr => hnbal (Finset.mem_union_right _ hbr)⟩
        refine ⟨hc1, hpr, ?_⟩
        by_contra hnR
        have hL : h ∈ Lset K (X.owner h) := Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
          have : ¬(K ≤ (ord.symm (phpVar n (X.owner h) h)).val) :=
            fun ht => hnR (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ht⟩)
          omega⟩
        exact hnw (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hpr, (X.hown h hc1).1⟩,
          h, hL, (X.hown h hc1).2.1⟩)))⟩
  let cell : Fin 3 → Fin 3 → Finset (Fin n) := fun i j => goodH.filter fun h => stOf A h = i ∧ stOf B h = j
  -- Cell (0, 0): `(Free, Free)`
  by_cases h00 : 10 * m ≤ (cell 0 0).card
  · obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < PL'.card)
    obtain ⟨q₀, hq₀⟩ := Finset.card_pos.mp (by omega : 0 < PR'.card)
    let Hgood := (cell 0 0).filter fun h => h ∈ Lset K p₀ ∧ h ∈ Rset q₀
    have hcov00 : cell 0 0 ⊆ Hgood ∪ Rset p₀ ∪ Lset K q₀ := fun h hh => by
      by_cases h1 : h ∈ Lset K p₀
      · by_cases h2 : h ∈ Rset q₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, h1, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
            have : ¬(K ≤ (ord.symm (phpVar n q₀ h)).val) := fun ht => h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ht⟩)
            omega⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
          have : ¬((ord.symm (phpVar n p₀ h)).val < K) := fun ht => h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ h, ht⟩)
          omega⟩))
    have hgood_ge : 2 * m ≤ Hgood.card := by
      have h1 := (Finset.card_le_card hcov00).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
      have := hPL'_R p₀ hp₀; have := hPR'_L q₀ hq₀; omega
    let H1 := Hgood.filter fun h => phpInjUnordered n p₀ q₀ h ∈ A.S
    let H2 := Hgood.filter fun h => phpInjUnordered n p₀ q₀ h ∈ B.S
    have hsub : Hgood ⊆ H1 ∪ H2 := fun h hh => by
      rcases hcov _ (phpInjUnordered_mem_phpCNF (hLR_disj p₀ hp₀ q₀ hq₀) h) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh, h2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le H1 H2)
    have hside0 : ∀ h ∈ Hgood, decide ((ord.symm (phpVar n p₀ h)).val < K) ≠
        decide ((ord.symm (phpVar n q₀ h)).val < K) := fun h hh => by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2.1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hh).2.2).2
      rw [decide_eq_true h1, decide_eq_false (by omega)]; decide
    by_cases h1 : m ≤ H1.card
    · let hs := H1.toList.take m
      have hs_nd : hs.Nodup := (List.take_sublist _ _).nodup H1.nodup_toList
      have hs_len : hs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left h1
      let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
      have hm1 : ∀ r, hFn r ∈ H1 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
      have hmg : ∀ r, hFn r ∈ Hgood := fun r => (Finset.mem_filter.mp (hm1 r)).1
      have hmc : ∀ r, hFn r ∈ cell 0 0 := fun r => (Finset.mem_filter.mp (hmg r)).1
      exact Or.inl (A.attack_free hn1 hK (fun _ => p₀) (fun _ => q₀) hFn
        (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he))
        (fun r => (hst_spec A _ (fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hmc r)).1).2
          (Finset.mem_union_left _ hm))).1 (Finset.mem_filter.mp (hmc r)).2.1)
        (fun _ => hLR_disj p₀ hp₀ q₀ hq₀) (fun r => (Finset.mem_filter.mp (hm1 r)).2) (fun r => hside0 _ (hmg r)))
    · let hs := H2.toList.take m
      have hs_nd : hs.Nodup := (List.take_sublist _ _).nodup H2.nodup_toList
      have hs_len : hs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left (by omega)
      let hFn : Fin m → Fin n := fun r => hs[r.val]'(by omega)
      have hm2 : ∀ r, hFn r ∈ H2 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
      have hmg : ∀ r, hFn r ∈ Hgood := fun r => (Finset.mem_filter.mp (hm2 r)).1
      have hmc : ∀ r, hFn r ∈ cell 0 0 := fun r => (Finset.mem_filter.mp (hmg r)).1
      exact Or.inr (B.attack_free hn1 hK (fun _ => p₀) (fun _ => q₀) hFn
        (fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff hs_nd).mp he))
        (fun r => (hst_spec B _ (fun hm => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hmc r)).1).2
          (Finset.mem_union_right _ hm))).1 (Finset.mem_filter.mp (hmc r)).2.2)
        (fun _ => hLR_disj p₀ hp₀ q₀ hq₀) (fun r => (Finset.mem_filter.mp (hm2 r)).2) (fun r => hside0 _ (hmg r)))
  -- Cells (1, 2) and (2, 1)
  have hnbA : ∀ i j, ∀ h ∈ cell i j, h ∉ badOf A := fun _ _ h hh hm =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).2 (Finset.mem_union_left _ hm)
  have hnbB : ∀ i j, ∀ h ∈ cell i j, h ∉ badOf B := fun _ _ h hh hm =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hh).1).2 (Finset.mem_union_right _ hm)
  by_cases h12 : 4 * m + 6 ≤ (cell 1 2).card
  · exact php_win_LR_cell hn1 hK A B hcov (cell 1 2) h12
      (fun h hh => ((hst_spec A h (hnbA 1 2 h hh)).2.1 (Finset.mem_filter.mp hh).2.1).1)
      (fun h hh => ((hst_spec B h (hnbB 1 2 h hh)).2.2 (Finset.mem_filter.mp hh).2.2).1)
      (fun h₁ h1 h₂ h2 => hLR_disj _ ((hst_spec A h₁ (hnbA 1 2 h₁ h1)).2.1 (Finset.mem_filter.mp h1).2.1).2.1
        _ ((hst_spec B h₂ (hnbB 1 2 h₂ h2)).2.2 (Finset.mem_filter.mp h2).2.2).2.1)
      (fun h hh => by
        have hA := (Finset.mem_filter.mp ((hst_spec A h (hnbA 1 2 h hh)).2.1 (Finset.mem_filter.mp hh).2.1).2.2).2
        have hB := (Finset.mem_filter.mp ((hst_spec B h (hnbB 1 2 h hh)).2.2 (Finset.mem_filter.mp hh).2.2).2.2).2
        rw [decide_eq_false (by omega), decide_eq_true hA]; decide)
  by_cases h21 : 4 * m + 6 ≤ (cell 2 1).card
  · exact php_win_LR_cell hn1 hK A B hcov (cell 2 1) h21
      (fun h hh => ((hst_spec A h (hnbA 2 1 h hh)).2.2 (Finset.mem_filter.mp hh).2.1).1)
      (fun h hh => ((hst_spec B h (hnbB 2 1 h hh)).2.1 (Finset.mem_filter.mp hh).2.2).1)
      (fun h₁ h1 h₂ h2 => (hLR_disj _ ((hst_spec B h₂ (hnbB 2 1 h₂ h2)).2.1 (Finset.mem_filter.mp h2).2.2).2.1
        _ ((hst_spec A h₁ (hnbA 2 1 h₁ h1)).2.2 (Finset.mem_filter.mp h1).2.1).2.1).symm)
      (fun h hh => by
        have hA := (Finset.mem_filter.mp ((hst_spec A h (hnbA 2 1 h hh)).2.2 (Finset.mem_filter.mp hh).2.1).2.2).2
        have hB := (Finset.mem_filter.mp ((hst_spec B h (hnbB 2 1 h hh)).2.1 (Finset.mem_filter.mp hh).2.2).2.2).2
        rw [decide_eq_true hB, decide_eq_false (by omega)]; decide)
  -- Cells (0, 2), (0, 1), (2, 0), (1, 0)
  by_cases h02 : 6 * m ≤ (cell 0 2).card
  · exact php_win_FR_cell hn1 hK A B hcov (cell 0 2) PL' h02 (by omega)
      (fun h hh => (hst_spec A h (hnbA 0 2 h hh)).1 (Finset.mem_filter.mp hh).2.1)
      (fun h hh => ((hst_spec B h (hnbB 0 2 h hh)).2.2 (Finset.mem_filter.mp hh).2.2).1)
      (fun p hp h hh => hLR_disj p hp _ ((hst_spec B h (hnbB 0 2 h hh)).2.2 (Finset.mem_filter.mp hh).2.2).2.1)
      (fun p hp => (Finset.card_le_card fun h hh => by
        have hB := (Finset.mem_filter.mp ((hst_spec B h (hnbB 0 2 h (Finset.mem_filter.mp hh).1)).2.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.2).2.2).2
        have heq := (Finset.mem_filter.mp hh).2
        have hBn : ¬((ord.symm (phpVar n (B.owner h) h)).val < K) := by omega
        rw [decide_eq_false hBn] at heq
        have hdec := of_decide_eq_false heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, by omega⟩).trans_lt (hPL'_R p hp))
  by_cases h01 : 6 * m ≤ (cell 0 1).card
  · exact php_win_FR_cell hn1 hK A B hcov (cell 0 1) PR' h01 (by omega)
      (fun h hh => (hst_spec A h (hnbA 0 1 h hh)).1 (Finset.mem_filter.mp hh).2.1)
      (fun h hh => ((hst_spec B h (hnbB 0 1 h hh)).2.1 (Finset.mem_filter.mp hh).2.2).1)
      (fun q hq h hh => (hLR_disj _ ((hst_spec B h (hnbB 0 1 h hh)).2.1 (Finset.mem_filter.mp hh).2.2).2.1 q hq).symm)
      (fun q hq => (Finset.card_le_card fun h hh => by
        have hB := (Finset.mem_filter.mp ((hst_spec B h (hnbB 0 1 h (Finset.mem_filter.mp hh).1)).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.2).2.2).2
        have heq := (Finset.mem_filter.mp hh).2
        rw [decide_eq_true hB] at heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, of_decide_eq_true heq⟩).trans_lt (hPR'_L q hq))
  have hcov_sym : ∀ c ∈ phpCNF n, c ∈ B.S ∨ c ∈ A.S := fun c hc => (hcov c hc).symm
  by_cases h20 : 6 * m ≤ (cell 2 0).card
  · exact (php_win_FR_cell hn1 hK B A hcov_sym (cell 2 0) PL' h20 (by omega)
      (fun h hh => (hst_spec B h (hnbB 2 0 h hh)).1 (Finset.mem_filter.mp hh).2.2)
      (fun h hh => ((hst_spec A h (hnbA 2 0 h hh)).2.2 (Finset.mem_filter.mp hh).2.1).1)
      (fun p hp h hh => hLR_disj p hp _ ((hst_spec A h (hnbA 2 0 h hh)).2.2 (Finset.mem_filter.mp hh).2.1).2.1)
      (fun p hp => (Finset.card_le_card fun h hh => by
        have hA := (Finset.mem_filter.mp ((hst_spec A h (hnbA 2 0 h (Finset.mem_filter.mp hh).1)).2.2
          (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.1).2.2).2
        have heq := (Finset.mem_filter.mp hh).2
        have hAn : ¬((ord.symm (phpVar n (A.owner h) h)).val < K) := by omega
        rw [decide_eq_false hAn] at heq
        have hdec := of_decide_eq_false heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, by omega⟩).trans_lt (hPL'_R p hp))).symm
  by_cases h10 : 6 * m ≤ (cell 1 0).card
  · exact (php_win_FR_cell hn1 hK B A hcov_sym (cell 1 0) PR' h10 (by omega)
      (fun h hh => (hst_spec B h (hnbB 1 0 h hh)).1 (Finset.mem_filter.mp hh).2.2)
      (fun h hh => ((hst_spec A h (hnbA 1 0 h hh)).2.1 (Finset.mem_filter.mp hh).2.1).1)
      (fun q hq h hh => (hLR_disj _ ((hst_spec A h (hnbA 1 0 h hh)).2.1 (Finset.mem_filter.mp hh).2.1).2.1 q hq).symm)
      (fun q hq => (Finset.card_le_card fun h hh => by
        have hA := (Finset.mem_filter.mp ((hst_spec A h (hnbA 1 0 h (Finset.mem_filter.mp hh).1)).2.1
          (Finset.mem_filter.mp (Finset.mem_filter.mp hh).1).2.1).2.2).2
        have heq := (Finset.mem_filter.mp hh).2
        rw [decide_eq_true hA] at heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, of_decide_eq_true heq⟩).trans_lt (hPR'_L q hq))).symm
  -- Diagonal case: `cell 1 1` + `cell 2 2` cover at least `n - 60 * m - 32` holes -> 3-cycle!
  have hdiag_ge : n - 60 * m - 32 ≤ (cell 1 1).card + (cell 2 2).card := by
    have hcov9 : goodH ⊆ cell 1 1 ∪ cell 2 2 ∪ (cell 0 0 ∪ cell 1 2 ∪ cell 2 1 ∪ cell 0 2 ∪ cell 0 1 ∪ cell 2 0 ∪
      cell 1 0) := by
      intro h hh
      rcases hA : stOf A h with ⟨a, ha⟩; rcases hB : stOf B h with ⟨b, hb⟩
      interval_cases a <;> interval_cases b <;>
        (have hA' : stOf A h = _ := hA; have hB' : stOf B h = _ := hB; simp [cell, hh, hA', hB'])
    have hle := (Finset.card_le_card hcov9).trans (Finset.card_union_le _ _)
    have h1 := Finset.card_union_le (cell 1 1) (cell 2 2)
    have h2 : (cell 0 0 ∪ cell 1 2 ∪ cell 2 1 ∪ cell 0 2 ∪ cell 0 1 ∪ cell 2 0 ∪ cell 1 0).card ≤
        (cell 0 0).card + (cell 1 2).card + (cell 2 1).card + (cell 0 2).card + (cell 0 1).card +
          (cell 2 0).card + (cell 1 0).card := by
      repeat (first | exact le_rfl | refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _))
    omega
  have hdisj12 : Disjoint (cell 1 1) (cell 2 2) := Finset.disjoint_left.mpr fun h h1 h2 => by
    have := (Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1; cases this
  have hsubA : cell 1 1 ∪ cell 2 2 ⊆ phpC1 A.f := fun h hh => by
    rcases Finset.mem_union.mp hh with h1 | h2
    · exact ((hst_spec A h (hnbA 1 1 h h1)).2.1 (Finset.mem_filter.mp h1).2.1).1
    · exact ((hst_spec A h (hnbA 2 2 h h2)).2.2 (Finset.mem_filter.mp h2).2.1).1
  have hsubB : cell 1 1 ∪ cell 2 2 ⊆ phpC1 B.f := fun h hh => by
    rcases Finset.mem_union.mp hh with h1 | h2
    · exact ((hst_spec B h (hnbB 1 1 h h1)).2.1 (Finset.mem_filter.mp h1).2.2).1
    · exact ((hst_spec B h (hnbB 2 2 h h2)).2.2 (Finset.mem_filter.mp h2).2.2).1
  have hC1A : n - 60 * m - 32 ≤ (phpC1 A.f).card := by
    have := Finset.card_le_card hsubA; rw [Finset.card_union_of_disjoint hdisj12] at this; omega
  have hC1B : n - 60 * m - 32 ≤ (phpC1 B.f).card := by
    have := Finset.card_le_card hsubB; rw [Finset.card_union_of_disjoint hdisj12] at this; omega
  have hP1A_miss : (Finset.univ \ phpP1 A.f).card ≤ 60 * m + 33 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (phpP1 A.f))
    simp only [Finset.card_univ, Fintype.card_fin] at h1; rw [A.hp1_card] at h1; omega
  have hP1B_miss : (Finset.univ \ phpP1 B.f).card ≤ 60 * m + 33 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (phpP1 B.f))
    simp only [Finset.card_univ, Fintype.card_fin] at h1; rw [B.hp1_card] at h1; omega
  let PLboth := PL' ∩ phpP1 A.f ∩ phpP1 B.f
  have hPLboth_ge : 100 * m ≤ PLboth.card := by
    have hcovL : PL' ⊆ PLboth ∪ (Finset.univ \ phpP1 A.f) ∪ (Finset.univ \ phpP1 B.f) := fun p hp => by
      by_cases h1 : p ∈ phpP1 A.f
      · by_cases h2 : p ∈ phpP1 B.f
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hp, h1⟩, h2⟩))
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, h1⟩))
    have hle := (Finset.card_le_card hcovL).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  let Hgood := (cell 2 2).filter fun h => A.owner h ∈ phpP1 B.f
  have hHgood_ge : 60 * m ≤ Hgood.card := by
    have h11_le : (cell 1 1).card ≤ n / 2 := by
      rw [← hPL_card]
      exact Finset.card_le_card_of_injOn A.owner
        (fun h hh => (Finset.mem_sdiff.mp ((hst_spec A h (hnbA 1 1 h hh)).2.1 (Finset.mem_filter.mp hh).2.1).2.1).1)
        fun h₁ h1 h₂ h2 he => Option.some.inj
          ((he ▸ (A.hown h₁ ((hst_spec A h₁ (hnbA 1 1 h₁ h1)).2.1 (Finset.mem_filter.mp h1).2.1).1).2.1).symm.trans
            (A.hown h₂ ((hst_spec A h₂ (hnbA 1 1 h₂ h2)).2.1 (Finset.mem_filter.mp h2).2.1).1).2.1)
    have h22_ge : n - n / 2 - 60 * m - 32 ≤ (cell 2 2).card := by omega
    have hmiss_le : ((cell 2 2) \ Hgood).card ≤ 60 * m + 33 := by
      refine (Finset.card_le_card_of_injOn A.owner (fun h hh => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hp =>
          (Finset.mem_sdiff.mp hh).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hh).1, hp⟩)⟩)
        fun h₁ h1 h₂ h2 he => Option.some.inj
          ((he ▸ (A.hown h₁ ((hst_spec A h₁ (hnbA 2 2 h₁ (Finset.mem_sdiff.mp h1).1)).2.2
            (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1).1).2.1).symm.trans
            (A.hown h₂ ((hst_spec A h₂ (hnbA 2 2 h₂ (Finset.mem_sdiff.mp h2).1)).2.2
              (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1).1).2.1)).trans hP1B_miss
    have hsdiff : ((cell 2 2) \ Hgood).card = (cell 2 2).card - Hgood.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
    omega
  have hownA_inj : Set.InjOn A.owner Hgood := fun h₁ h1 h₂ h2 he => Option.some.inj
    ((he ▸ (A.hown h₁ ((hst_spec A h₁ (hnbA 2 2 h₁ (Finset.mem_filter.mp h1).1)).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.1).1).2.1).symm.trans
      (A.hown h₂ ((hst_spec A h₂ (hnbA 2 2 h₂ (Finset.mem_filter.mp h2).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.1).1).2.1)
  have hownB_inj : Set.InjOn B.owner Hgood := fun h₁ h1 h₂ h2 he => Option.some.inj
    ((he ▸ (B.hown h₁ ((hst_spec B h₁ (hnbB 2 2 h₁ (Finset.mem_filter.mp h1).1)).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2.2).1).2.1).symm.trans
      (B.hown h₂ ((hst_spec B h₂ (hnbB 2 2 h₂ (Finset.mem_filter.mp h2).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2.2).1).2.1)
  have hgreed : ∀ (k : Nat), k ≤ 2 * m →
      ∃ (pFn : Fin k → Fin (n + 1)) (hFn : Fin k → Fin n),
        (∀ r, pFn r ∈ PLboth ∧ hFn r ∈ Hgood ∧ hFn r ∈ Lset K (pFn r)) ∧
        (∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ u ∈ ({pFn r₁, A.owner (hFn r₁), B.owner (hFn r₁)} : Finset _),
          u ∉ ({pFn r₂, A.owner (hFn r₂), B.owner (hFn r₂)} : Finset _)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨Fin.elim0, Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    | succ k ih =>
        intro hk; obtain ⟨p₀, h₀, hsp₀, hdj₀⟩ := ih (by omega)
        let used : Finset (Fin (n + 1)) :=
          Finset.univ.biUnion fun i => ({p₀ i, A.owner (h₀ i), B.owner (h₀ i)} : Finset _)
        have hused_le : used.card ≤ 3 * k := by
          refine Finset.card_biUnion_le.trans ?_
          have h3 : ∑ i : Fin k, ({p₀ i, A.owner (h₀ i), B.owner (h₀ i)} : Finset (Fin (n + 1))).card ≤
              ∑ _ : Fin k, 3 := Finset.sum_le_sum fun i _ =>
            (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
          simpa [Nat.mul_comm] using h3
        obtain ⟨p, hp⟩ : (PLboth \ used).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hem
          have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem); omega
        obtain ⟨hp_in, hp_nu⟩ := Finset.mem_sdiff.mp hp
        have hp_pl' := (Finset.mem_inter.mp (Finset.mem_inter.mp hp_in).1).1
        let badA := Hgood.filter fun h => A.owner h ∈ used
        let badB := Hgood.filter fun h => B.owner h ∈ used
        have hbadA_le : badA.card ≤ used.card := Finset.card_le_card_of_injOn A.owner
          (fun h hh => (Finset.mem_filter.mp hh).2) (fun h₁ h1 h₂ h2 => hownA_inj (Finset.mem_filter.mp h1).1
            (Finset.mem_filter.mp h2).1)
        have hbadB_le : badB.card ≤ used.card := Finset.card_le_card_of_injOn B.owner
          (fun h hh => (Finset.mem_filter.mp hh).2) (fun h₁ h1 h₂ h2 => hownB_inj (Finset.mem_filter.mp h1).1
            (Finset.mem_filter.mp h2).1)
        obtain ⟨h, hh⟩ : (Hgood \ (badA ∪ badB ∪ Rset p)).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]; intro hem
          have h1 := (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hem)).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          have := hPL'_R p hp_pl'; omega
        obtain ⟨hh_in, hh_nb⟩ := Finset.mem_sdiff.mp hh
        have hh_L : h ∈ Lset K p := Finset.mem_filter.mpr ⟨Finset.mem_univ h, by
          have : h ∉ Rset p := fun hr => hh_nb (Finset.mem_union_right _ hr)
          by_contra hge; exact this (Finset.mem_filter.mpr ⟨Finset.mem_univ h, by omega⟩)⟩
        have hA_nu : A.owner h ∉ used := fun hu => hh_nb (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hh_in, hu⟩)))
        have hB_nu : B.owner h ∉ used := fun hu => hh_nb (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hh_in, hu⟩)))
        let p1 : Fin (k + 1) → Fin (n + 1) := Fin.snoc p₀ p
        let h1 : Fin (k + 1) → Fin n := Fin.snoc h₀ h
        refine ⟨p1, h1, ?_, ?_⟩
        · intro r; refine Fin.lastCases ?_ (fun i => by simpa [p1, h1] using hsp₀ i) r
          dsimp only [p1, h1]; rw [Fin.snoc_last, Fin.snoc_last]; exact ⟨hp_in, hh_in, hh_L⟩
        · intro r₁ r₂ hne u hu1 hu2
          refine Fin.lastCases
            (fun r₂ hne hu1 hu2 => Fin.lastCases (fun h _ _ => absurd rfl h) (fun i _ hu1' hu2' => ?_) r₂ hne hu1 hu2)
            (fun i r₂ hne hu1 hu2 => Fin.lastCases (fun _ hu1' hu2' => ?_) (fun j hij hu1' hu2' => ?_) r₂ hne hu1 hu2)
            r₁ r₂ hne hu1 hu2
          · simp only [p1, h1, Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert, Finset.mem_singleton] at hu1'
            have hu_used : u ∈ used := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [p1, h1] using hu2'⟩
            rcases hu1' with rfl | rfl | rfl; exact hp_nu hu_used; exact hA_nu hu_used; exact hB_nu hu_used
          · simp only [p1, h1, Fin.snoc_last, Fin.snoc_castSucc, Finset.mem_insert, Finset.mem_singleton] at hu2'
            have hu_used : u ∈ used := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simpa [p1, h1] using hu1'⟩
            rcases hu2' with rfl | rfl | rfl; exact hp_nu hu_used; exact hA_nu hu_used; exact hB_nu hu_used
          · exact hdj₀ i j (fun e => hij (congrArg Fin.castSucc e)) u (by simpa [p1, h1] using hu1')
              (by simpa [p1, h1] using hu2')
  obtain ⟨pFn, hFn, hsp, hdj⟩ := hgreed (2 * m) (Nat.le_refl _)
  have hpr_ne : ∀ r, pFn r ≠ A.owner (hFn r) ∧ pFn r ≠ B.owner (hFn r) := fun r =>
    ⟨hLR_disj _ (Finset.mem_inter.mp (Finset.mem_inter.mp (hsp r).1).1).1 _
      ((hst_spec A _ (hnbA 2 2 _ (Finset.mem_filter.mp (hsp r).2.1).1)).2.2 (Finset.mem_filter.mp
        (Finset.mem_filter.mp (hsp r).2.1).1).2.1).2.1,
     hLR_disj _ (Finset.mem_inter.mp (Finset.mem_inter.mp (hsp r).1).1).1 _
      ((hst_spec B _ (hnbB 2 2 _ (Finset.mem_filter.mp (hsp r).2.1).1)).2.2 (Finset.mem_filter.mp
        (Finset.mem_filter.mp (hsp r).2.1).1).2.2).2.1⟩
  have hside_r : ∀ r, decide ((ord.symm (phpVar n (pFn r) (hFn r))).val < K) ≠
      decide ((ord.symm (phpVar n (A.owner (hFn r)) (hFn r))).val < K) := fun r => by
    have hL := (Finset.mem_filter.mp (hsp r).2.2).2
    have hR := (Finset.mem_filter.mp ((hst_spec A _ (hnbA 2 2 _ (Finset.mem_filter.mp (hsp r).2.1).1)).2.2
      (Finset.mem_filter.mp (Finset.mem_filter.mp (hsp r).2.1).1).2.1).2.2).2
    rw [decide_eq_true hL, decide_eq_false (by omega)]; decide
  let I1 := (Finset.univ : Finset (Fin (2 * m))).filter fun r => phpInjUnordered n (pFn r) (A.owner (hFn r))
    (hFn r) ∈ A.S
  let I2 := (Finset.univ : Finset (Fin (2 * m))).filter fun r => phpInjUnordered n (pFn r) (A.owner (hFn r))
    (hFn r) ∈ B.S
  have hcardI : 2 * m ≤ I1.card + I2.card := by
    have hsub : (Finset.univ : Finset (Fin (2 * m))) ⊆ I1 ∪ I2 := fun r _ => by
      rcases hcov _ (phpInjUnordered_mem_phpCNF (hpr_ne r).1 (hFn r)) with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h2⟩)
    simpa using (Finset.card_le_card hsub).trans (Finset.card_union_le I1 I2)
  by_cases h1 : m ≤ I1.card
  · let rs := I1.toList.take m
    have rs_nd : rs.Nodup := (List.take_sublist _ _).nodup I1.nodup_toList
    have rs_len : rs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left h1
    let idxFn : Fin m → Fin (2 * m) := fun r => rs[r.val]'(by omega)
    have hidx_inj : Function.Injective idxFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff rs_nd).mp he)
    have hm1 : ∀ r, idxFn r ∈ I1 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
    exact Or.inl (A.attack_cycle hn1 hK (fun r => pFn (idxFn r)) (fun r => A.owner (hFn (idxFn r)))
      (fun r => A.owner (hFn (idxFn r))) (fun r => hFn (idxFn r))
      (fun r => (Finset.mem_inter.mp (Finset.mem_inter.mp (hsp (idxFn r)).1).1).2)
      (fun r => (A.hown _ ((hst_spec A _ (hnbA 2 2 _ (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1).2.1).1).1)
      (fun r => (A.hown _ ((hst_spec A _ (hnbA 2 2 _ (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1).2.1).1).1)
      (fun r => (A.hown _ ((hst_spec A _ (hnbA 2 2 _ (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1).2.1).1).2.1)
      (fun r => (hpr_ne (idxFn r)).1) (fun r => (hpr_ne (idxFn r)).1)
      (fun r₁ r₂ hne u hu1 hu2 => hdj _ _ (fun e => hne (hidx_inj e)) u
        (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 ⊢; rcases hu1 with rfl | rfl | rfl <;> simp)
        (by simp only [Finset.mem_insert, Finset.mem_singleton] at hu2 ⊢; rcases hu2 with rfl | rfl | rfl <;> simp))
      (fun r => (Finset.mem_filter.mp (hm1 r)).2) (fun r => hside_r (idxFn r)))
  · let rs := I2.toList.take m
    have rs_nd : rs.Nodup := (List.take_sublist _ _).nodup I2.nodup_toList
    have rs_len : rs.length = m := by rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left (by omega)
    let idxFn : Fin m → Fin (2 * m) := fun r => rs[r.val]'(by omega)
    have hidx_inj : Function.Injective idxFn := fun r₁ r₂ he => Fin.ext ((List.Nodup.getElem_inj_iff rs_nd).mp he)
    have hm2 : ∀ r, idxFn r ∈ I2 := fun r => Finset.mem_toList.mp (List.mem_of_mem_take (List.getElem_mem _))
    exact Or.inr (B.attack_cycle hn1 hK (fun r => pFn (idxFn r)) (fun r => A.owner (hFn (idxFn r)))
      (fun r => B.owner (hFn (idxFn r))) (fun r => hFn (idxFn r))
      (fun r => (Finset.mem_inter.mp (hsp (idxFn r)).1).2)
      (fun r => (Finset.mem_filter.mp (hsp (idxFn r)).2.1).2)
      (fun r => (B.hown _ ((hst_spec B _ (hnbB 2 2 _ (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1).2.2).1).1)
      (fun r => (B.hown _ ((hst_spec B _ (hnbB 2 2 _ (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1)).2.2
        (Finset.mem_filter.mp (Finset.mem_filter.mp (hsp (idxFn r)).2.1).1).2.2).1).2.1)
      (fun r => (hpr_ne (idxFn r)).1) (fun r => (hpr_ne (idxFn r)).2)
      (fun r₁ r₂ hne u hu1 hu2 => hdj _ _ (fun e => hne (hidx_inj e)) u hu1 hu2)
      (fun r => (Finset.mem_filter.mp (hm2 r)).2) (fun r => hside_r (idxFn r)))

/-- **Fixed-Order Exact `OBDD(∧)` `Clique–Coloring` Exponential Lower Bound (`obddConjExact_clique_coloring_exp_lb`):**
Specializes Krajíček's monotone feasible interpolation bound from `PNP.OBDDFeasibleInterpolation` to
weakening-free exact `OBDD(∧)` refutations under any `XBeforeY` prefix ordering. -/
theorem obddConjExact_clique_coloring_exp_lb {t n : Nat} (ht : 2 ≤ t) (hn : 256 * t ^ 8 ≤ n)
    {π : Equiv.Perm (Fin (ccTotalVars n (t ^ 2 + 1)))}
    (hXY : XBeforeY ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π)
    (P : OBDDConjExactProof π (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF) :
    2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4 := by
  have hP := obddProj_clique_coloring_exp_lower_bound ht hn hXY
    (obddConj_embeds_in_obddProj (obddConjExact_embeds_in_obddConj P))
  rw [(obddConj_embeds_in_obddProj_size _).1, (obddConjExact_embeds_in_obddConj_size P).1] at hP
  exact hP.1


/-! ## Section 2: `TreeRes ≰_p OBDD(∧, reorder)` via Expander Tseitin Extension Axioms -/

private theorem treeResTree_size_le_two_mul_leaves {n : Nat} (t : TreeResTree n) :
    t.size ≤ 2 * t.leaves := by
  have h : ∀ u : TreeResTree n, u.size + 1 ≤ 2 * u.leaves := by
    intro u; induction u with
    | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
    | resolve _ _ l r ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves]; omega
  have := h t; omega

private theorem cnfSize_le_mul_max {n : Nat} (F : CNF n) (B : Nat) (hB : ∀ c ∈ F, c.length ≤ B) :
    cnfSize F ≤ F.length * (B + 1) := by
  induction F with
  | nil => simp [cnfSize]
  | cons c cs ih =>
      simp only [cnfSize, List.length_cons, Nat.succ_mul]
      have h1 := hB c List.mem_cons_self
      have h2 := ih (fun d hd => hB d (List.mem_cons_of_mem _ hd))
      omega

private theorem parityClausesAux_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool), (parityClausesAux vs target).length ≤ 2 ^ vs.length
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux]
  | v :: vs, target => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (parityClausesAux_length_le vs (!target)) (parityClausesAux_length_le vs target)

/-- Every clause in `parityClausesAux vs target` has length at most `vs.length`. -/
theorem parityClausesAux_clause_len_bound {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool) (c : Clause n),
      c ∈ parityClausesAux vs target → c.length ≤ vs.length
  | [], false, _, hc => by cases hc
  | [], true, c, hc => by
      simp only [parityClausesAux, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc; exact Nat.le_refl 0
  | v :: vs, target, c, hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h1
        exact Nat.succ_le_succ (parityClausesAux_clause_len_bound vs (!target) c₀ hc₀)
      · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp h2
        exact Nat.succ_le_succ (parityClausesAux_clause_len_bound vs target c₀ hc₀)

private theorem parityClausesAux_falsified_of_partial {n : Nat} (ρ : PartialAssign n) :
    ∀ (vs : List (Fin n)) (target : Bool),
      (∀ v ∈ vs, (ρ v).isSome = true) →
      xorList (fun v => (ρ v).getD false) vs ≠ target →
      ∃ c ∈ parityClausesAux vs target, Clause.falsifiedBy ρ c = true
  | [], target, _, hne => by
      cases target
      · exact absurd rfl hne
      · exact ⟨[], by simp [parityClausesAux], rfl⟩
  | v :: vs, target, hall, hne => by
      have hv_some := hall v List.mem_cons_self
      rcases hrv : ρ v with _ | b
      · rw [hrv] at hv_some; cases hv_some
      · have hrest : ∀ u ∈ vs, (ρ u).isSome = true := fun u hu => hall u (List.mem_cons_of_mem _ hu)
        dsimp only [xorList] at hne; rw [hrv, Option.getD_some] at hne
        cases b with
        | false =>
            have hne' : xorList (fun w => (ρ w).getD false) vs ≠ target := by simpa using hne
            obtain ⟨c₀, hc₀, hf₀⟩ := parityClausesAux_falsified_of_partial ρ vs target hrest hne'
            refine ⟨⟨v, true⟩ :: c₀, List.mem_append_right _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩), ?_⟩
            rw [Clause.falsifiedBy_iff]; intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | hm
            · exact hrv
            · exact (Clause.falsifiedBy_iff ρ c₀).mp hf₀ lt hm
        | true =>
            have hne' : xorList (fun w => (ρ w).getD false) vs ≠ !target := by
              intro he; apply hne; rw [he]; cases target <;> rfl
            obtain ⟨c₀, hc₀, hf₀⟩ := parityClausesAux_falsified_of_partial ρ vs (!target) hrest hne'
            refine ⟨⟨v, false⟩ :: c₀, List.mem_append_left _ (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩), ?_⟩
            rw [Clause.falsifiedBy_iff]; intro lt hlt
            rcases List.mem_cons.mp hlt with rfl | hm
            · exact hrv
            · exact (Clause.falsifiedBy_iff ρ c₀).mp hf₀ lt hm

/-- Prefix-cut parity extension axioms over `H : SimpleGraphSpec n` (`n + 1` extension variables
`Y_0, ..., Y_n` encoding the XOR of edges crossing `{0, ..., k - 1}`). -/
def tseitinPrefixCutExt {n : Nat} (H : SimpleGraphSpec n) : CNF ((simpleGraphToTseitin H).numE + (n + 1)) :=
  let G := simpleGraphToTseitin H
  [ [⟨extVar G.numE (n + 1) ⟨0, Nat.succ_pos n⟩, false⟩],
    [⟨extVar G.numE (n + 1) ⟨n, Nat.lt_succ_self n⟩, false⟩] ] ++
  (List.finRange n).flatMap fun v =>
    parityClausesAux
      (extVar G.numE (n + 1) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ ::
       extVar G.numE (n + 1) ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ ::
       (incEdges G v).map (origVar G.numE (n + 1))) false

private theorem xorList_map_appendAssign {E m : Nat} (x : Assignment E) (y : Assignment m) :
    ∀ es : List (Fin E), xorList (appendAssign x y) (es.map (origVar E m)) = xorList x es
  | [] => rfl
  | e :: es => by simp only [List.map_cons, xorList, appendAssign_origVar, xorList_map_appendAssign]

private theorem xorList_filter_xor_pred {E : Nat} (x : Assignment E) (p q : Fin E → Bool) :
    ∀ es : List (Fin E),
      xor (xorList x (es.filter p)) (xorList x (es.filter q)) =
        xorList x (es.filter fun e => xor (p e) (q e))
  | [] => rfl
  | e :: es => by
      simp only [List.filter_cons]
      have ih := xorList_filter_xor_pred x p q es
      cases hp : p e <;> cases hq : q e <;> simp only [Bool.xor_false, Bool.false_xor, Bool.xor_true,
        Bool.true_xor, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, xorList] at ih ⊢ <;>
        rw [← ih] <;> cases x e <;> cases xorList x (es.filter p) <;> cases xorList x (es.filter q) <;> rfl

/-- `tseitinPrefixCutExt H` is `ExtensionSatisfiable` for every `SimpleGraphSpec H`. -/
theorem tseitinPrefixCutExt_extensionSatisfiable {n : Nat} (H : SimpleGraphSpec n) :
    ExtensionSatisfiable (simpleGraphToTseitin H).numE (n + 1) (tseitinPrefixCutExt H) := by
  let G := simpleGraphToTseitin H
  intro x
  let cutPred : Nat → Fin G.numE → Bool := fun k e =>
    xor (decide ((G.endpoints e).1.val < k)) (decide ((G.endpoints e).2.val < k))
  let y : Assignment (n + 1) := fun k => xorList x ((List.finRange G.numE).filter (cutPred k.val))
  refine ⟨y, (CNF.eval_eq_true_iff _ _).mpr fun c hc => ?_⟩
  rcases List.mem_append.mp hc with h01 | hmain
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h01
    rcases h01 with rfl | rfl
    · have hy0 : y ⟨0, Nat.succ_pos n⟩ = false := by
        dsimp only [y, cutPred]
        have hf : (List.finRange G.numE).filter (fun e => xor (decide ((G.endpoints e).1.val < 0))
            (decide ((G.endpoints e).2.val < 0))) = [] := by
          rw [List.filter_eq_nil_iff]; intro e _; simp
        rw [hf]; rfl
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval,
        appendAssign_extVar, hy0]; rfl
    · have hyn : y ⟨n, Nat.lt_succ_self n⟩ = false := by
        dsimp only [y, cutPred]
        have hf : (List.finRange G.numE).filter (fun e => xor (decide ((G.endpoints e).1.val < n))
            (decide ((G.endpoints e).2.val < n))) = [] := by
          rw [List.filter_eq_nil_iff]; intro e _
          have h1 : (G.endpoints e).1.val < n := (G.endpoints e).1.isLt
          have h2 : (G.endpoints e).2.val < n := (G.endpoints e).2.isLt
          simp [h1, h2]
        rw [hf]; rfl
      simp [Clause.eval, Lit.eval, appendAssign_extVar, hyn]
  · obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hmain
    have heval := parityClausesAux_eval
      (extVar G.numE (n + 1) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ ::
       extVar G.numE (n + 1) ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ ::
       (incEdges G v).map (origVar G.numE (n + 1))) false (appendAssign x y)
    have hxor_eq : xor (y ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) (y ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩) =
        xorList x (incEdges G v) := by
      dsimp only [y]
      rw [xorList_filter_xor_pred]
      congr 1; dsimp only [incEdges]; apply List.filter_congr; intro e _
      have hlt : (G.endpoints e).1.val < (G.endpoints e).2.val := (simpleGraphToTseitin_edge_adj H e).1
      dsimp only [cutPred]
      by_cases h1 : (G.endpoints e).1 = v
      · have h1v : (G.endpoints e).1.val = v.val := congrArg Fin.val h1
        have h2gt : v.val < (G.endpoints e).2.val := by omega
        simp [h1, h1v, show ¬(v.val < v.val) by omega, show ¬((G.endpoints e).2.val < v.val) by omega,
          show ¬((G.endpoints e).2.val < v.val + 1) by omega]
      · by_cases h2 : (G.endpoints e).2 = v
        · have h2v : (G.endpoints e).2.val = v.val := congrArg Fin.val h2
          have h1lt : (G.endpoints e).1.val < v.val := by omega
          simp [h2, h2v, h1lt, show (G.endpoints e).1.val < v.val + 1 by omega, show ¬(v.val < v.val) by omega]
        · have h1ne : (G.endpoints e).1.val ≠ v.val := Fin.val_ne_of_ne h1
          have h2ne : (G.endpoints e).2.val ≠ v.val := Fin.val_ne_of_ne h2
          have he1 : decide ((G.endpoints e).1.val < v.val) = decide ((G.endpoints e).1.val < v.val + 1) := by
            by_cases h : (G.endpoints e).1.val < v.val
            · rw [decide_eq_true h, decide_eq_true (by omega)]
            · rw [decide_eq_false h, decide_eq_false (by omega)]
          have he2 : decide ((G.endpoints e).2.val < v.val) = decide ((G.endpoints e).2.val < v.val + 1) := by
            by_cases h : (G.endpoints e).2.val < v.val
            · rw [decide_eq_true h, decide_eq_true (by omega)]
            · rw [decide_eq_false h, decide_eq_false (by omega)]
          rw [he1, he2]
          cases decide ((G.endpoints e).1.val < v.val + 1) <;>
            cases decide ((G.endpoints e).2.val < v.val + 1) <;> simp [h1, h2]
    have hsat_p : (parityClausesAux
      (extVar G.numE (n + 1) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ ::
       extVar G.numE (n + 1) ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ ::
       (incEdges G v).map (origVar G.numE (n + 1))) false).eval (appendAssign x y) = true := by
      rw [heval]; simp only [xorList, appendAssign_extVar, xorList_map_appendAssign]
      have hcomm : xor (y ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩)
          (xor (y ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩) (xorList x (incEdges G v))) =
          xor (xor (y ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩) (y ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩))
            (xorList x (incEdges G v)) := by
        cases y ⟨v.val, _⟩ <;> cases y ⟨v.val + 1, _⟩ <;> cases xorList x (incEdges G v) <;> rfl
      rw [hcomm, hxor_eq]; cases xorList x (incEdges G v) <;> rfl
    exact (CNF.eval_eq_true_iff _ _).mp hsat_p c hcv

private def dpllBranchVars {N : Nat} : List (Fin N) → (PartialAssign N → DPLLTree N) → PartialAssign N → DPLLTree N
  | [], leafFn, ρ => leafFn ρ
  | v :: vs, leafFn, ρ =>
      match ρ v with
      | some _ => dpllBranchVars vs leafFn ρ
      | none => .branch v (dpllBranchVars vs leafFn (assignSet ρ v false))
                          (dpllBranchVars vs leafFn (assignSet ρ v true))

private theorem dpllBranchVars_spec {N : Nat} (cnf : CNF N) (leafFn : PartialAssign N → DPLLTree N) :
    ∀ (vs : List (Fin N)) (ρ : PartialAssign N) (M : Nat),
      (∀ ρ', (∀ u b, ρ u = some b → ρ' u = some b) → (∀ v ∈ vs, (ρ' v).isSome = true) →
        (leafFn ρ').isValid cnf ρ' = true ∧ (leafFn ρ').leaves ≤ M) →
      (dpllBranchVars vs leafFn ρ).isValid cnf ρ = true ∧
        (dpllBranchVars vs leafFn ρ).leaves ≤ 2 ^ vs.length * M
  | [], ρ, M, hleaf => by
      simpa [dpllBranchVars] using hleaf ρ (fun _ _ h => h) (fun _ h => by cases h)
  | v :: vs, ρ, M, hleaf => by
      dsimp only [dpllBranchVars]
      cases hrv : ρ v with
      | some b =>
          have ih := dpllBranchVars_spec cnf leafFn vs ρ M fun ρ' hagg hvs =>
            hleaf ρ' hagg fun u hu => by
              rcases List.mem_cons.mp hu with rfl | hmem
              · rw [hagg u b hrv]; rfl
              · exact hvs u hmem
          refine ⟨ih.1, ih.2.trans ?_⟩
          rw [List.length_cons, Nat.pow_succ, Nat.mul_two]
          exact Nat.mul_le_mul_right M (Nat.le_add_right _ _)
      | none =>
          have hstep : ∀ b : Bool,
              (dpllBranchVars vs leafFn (assignSet ρ v b)).isValid cnf (assignSet ρ v b) = true ∧
              (dpllBranchVars vs leafFn (assignSet ρ v b)).leaves ≤ 2 ^ vs.length * M := fun b =>
            dpllBranchVars_spec cnf leafFn vs (assignSet ρ v b) M fun ρ' hagg hvs =>
              hleaf ρ' (fun u b' hub => hagg u b' (by
                have huv : u ≠ v := fun he => by subst he; rw [hrv] at hub; cases hub
                rw [assignSet_ne ρ huv]; exact hub)) fun u hu => by
                rcases List.mem_cons.mp hu with rfl | hmem
                · rw [hagg u b (assignSet_self ρ u b)]; rfl
                · exact hvs u hmem
          refine ⟨?_, ?_⟩
          · simp only [DPLLTree.isValid, hrv, Option.isNone_none, Bool.true_and, Bool.and_eq_true]
            exact ⟨(hstep false).1, (hstep true).1⟩
          · simp only [DPLLTree.leaves, List.length_cons, Nat.pow_succ, Nat.mul_two, Nat.add_mul]
            exact Nat.add_le_add (hstep false).2 (hstep true).2

/-- Polynomial-size `TreeResProof` of `liftCNFF (n + 1) (tseitinCNF G charge) ++ tseitinPrefixCutExt H`
for any `H` of max degree `≤ D` and odd total charge (`≤ 2 * (n * 2 ^ D + 2)` tree nodes). -/
theorem treeRes_poly_tseitin_prefixCutExt {n D : Nat} (H : SimpleGraphSpec n)
    (hdeg : ∀ v : Fin n, (incEdges (simpleGraphToTseitin H) v).length ≤ D)
    (charge : Fin n → Bool) (hodd : totalCharge (simpleGraphToTseitin H) charge = true) :
    ∃ P : TreeResProof (liftCNFF (n + 1) (tseitinCNF (simpleGraphToTseitin H) charge) ++
      tseitinPrefixCutExt H),
      P.tree.size ≤ 2 * (n * 2 ^ D + 2) := by
  classical
  let G := simpleGraphToTseitin H
  let F : CNF (G.numE + (n + 1)) := liftCNFF (n + 1) (tseitinCNF G charge) ++ tseitinPrefixCutExt H
  let pref : Nat → Bool := fun k => xorList charge ((List.finRange n).take k)
  have hpref0 : pref 0 = false := rfl
  have hpref_succ : ∀ k (hk : k < n), pref (k + 1) = xor (pref k) (charge ⟨k, hk⟩) := by
    intro k hk
    have htk : (List.finRange n).take (k + 1) = (List.finRange n).take k ++ [⟨k, hk⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hk]), List.getElem_finRange]; rfl
    have happ : ∀ (ls : List (Fin n)) (a : Fin n), xorList charge (ls ++ [a]) = xor (xorList charge ls) (charge a) := by
      intro ls a; induction ls with
      | nil => simp [xorList]
      | cons b bs ih =>
          simp only [List.cons_append, xorList, ih]
          cases charge b <;> cases xorList charge bs <;> cases charge a <;> rfl
    dsimp only [pref]; rw [htk, happ]
  have hpref_n : pref n = true := by
    dsimp only [pref]; rw [List.take_of_length_le (by simp)]; exact hodd
  have hstep_bad : ∀ (k : Nat) (hk : k < n) (ρ : PartialAssign (G.numE + (n + 1))),
      ρ (extVar G.numE (n + 1) ⟨k, Nat.lt_succ_of_lt hk⟩) = some (pref k) →
      ρ (extVar G.numE (n + 1) ⟨k + 1, Nat.succ_lt_succ hk⟩) = some (!(pref (k + 1))) →
      ∃ t : DPLLTree (G.numE + (n + 1)), t.isValid F ρ = true ∧ t.leaves ≤ 2 ^ D := by
    intro k hk ρ hpk hpk1
    let v : Fin n := ⟨k, hk⟩
    let vs := (incEdges G v).map (origVar G.numE (n + 1))
    let leafFn : PartialAssign (G.numE + (n + 1)) → DPLLTree (G.numE + (n + 1)) := fun ρ' =>
      if hbad : ∃ c ∈ F, Clause.falsifiedBy ρ' c = true then .falsified (Classical.choose hbad)
      else .falsified []
    have hrun := dpllBranchVars_spec F leafFn vs ρ 1 fun ρ' hagg hvs => by
      have hex : ∃ c ∈ F, Clause.falsifiedBy ρ' c = true := by
        let x' : Assignment G.numE := fun e => (ρ' (origVar G.numE (n + 1) e)).getD false
        have hxor_map : ∀ es : List (Fin G.numE),
            xorList (fun w => (ρ' w).getD false) (es.map (origVar G.numE (n + 1))) = xorList x' es := by
          intro es; induction es with
          | nil => rfl
          | cons e es ih => simp only [List.map_cons, xorList, ih, x']
        have hxor_vs : xorList (fun w => (ρ' w).getD false) vs = xorList x' (incEdges G v) := hxor_map (incEdges G v)
        by_cases hpar : xorList x' (incEdges G v) = charge v
        · let yv := extVar G.numE (n + 1) ⟨k, Nat.lt_succ_of_lt hk⟩
          let yv1 := extVar G.numE (n + 1) ⟨k + 1, Nat.succ_lt_succ hk⟩
          have hyv : ρ' yv = some (pref k) := hagg _ _ hpk
          have hyv1 : ρ' yv1 = some (!(pref (k + 1))) := hagg _ _ hpk1
          have hall' : ∀ w ∈ yv :: yv1 :: vs, (ρ' w).isSome = true := fun w hw => by
            rcases List.mem_cons.mp hw with rfl | hw1
            · rw [hyv]; rfl
            · rcases List.mem_cons.mp hw1 with rfl | hw2
              · rw [hyv1]; rfl
              · exact hvs w hw2
          have hne' : xorList (fun w => (ρ' w).getD false) (yv :: yv1 :: vs) ≠ false := by
            simp only [xorList, hyv, hyv1, Option.getD_some, hxor_vs, hpar, hpref_succ k hk]
            cases pref k <;> cases charge ⟨k, hk⟩ <;> decide
          obtain ⟨c, hc, hf⟩ := parityClausesAux_falsified_of_partial ρ' (yv :: yv1 :: vs) false hall' hne'
          exact ⟨c, List.mem_append_right _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc⟩)), hf⟩
        · let ρe : PartialAssign G.numE := fun e => ρ' (origVar G.numE (n + 1) e)
          have halle : ∀ e ∈ incEdges G v, (ρe e).isSome = true := fun e he =>
            hvs (origVar G.numE (n + 1) e) (List.mem_map.mpr ⟨e, he, rfl⟩)
          obtain ⟨c₀, hc₀, hf₀⟩ := parityClausesAux_falsified_of_partial ρe (incEdges G v) (charge v) halle hpar
          refine ⟨liftClauseF (n + 1) c₀, List.mem_append_left _ (List.mem_map.mpr ⟨c₀,
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v, hc₀⟩, rfl⟩), ?_⟩
          refine (Clause.falsifiedBy_iff ρ' _).mpr fun lt hlt => ?_
          obtain ⟨lt₀, hlt₀, rfl⟩ := List.mem_map.mp hlt
          exact (Clause.falsifiedBy_iff ρe c₀).mp hf₀ lt₀ hlt₀
      dsimp only [leafFn]; simp only [hex, ↓reduceDIte, DPLLTree.isValid, DPLLTree.leaves, Bool.and_eq_true,
        decide_eq_true_eq, le_refl, and_true]
      exact Classical.choose_spec hex
    refine ⟨dpllBranchVars vs leafFn ρ, hrun.1, hrun.2.trans ?_⟩
    rw [Nat.mul_one, show vs.length = (incEdges G v).length from List.length_map _]
    exact Nat.pow_le_pow_right (by decide) (hdeg v)
  have hspine : ∀ (rem : Nat) (k : Nat) (hk : k + rem = n),
      ∀ ρ : PartialAssign (G.numE + (n + 1)),
        ρ (extVar G.numE (n + 1) ⟨k, by omega⟩) = some (pref k) →
        (∀ j : Fin (n + 1), k < j.val → ρ (extVar G.numE (n + 1) j) = none) →
        ∃ t : DPLLTree (G.numE + (n + 1)), t.isValid F ρ = true ∧ t.leaves ≤ rem * 2 ^ D + 1 := by
    intro rem; induction rem with
    | zero =>
        intro k hk ρ hpk _
        have hkn : k = n := by omega
        have hpk' : ρ (extVar G.numE (n + 1) ⟨n, Nat.lt_succ_self n⟩) = some true := by
          have : (⟨k, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hkn
          rw [← this, hpk, hkn, hpref_n]
        refine ⟨.falsified [⟨extVar G.numE (n + 1) ⟨n, Nat.lt_succ_self n⟩, false⟩], ?_,
          by simp [DPLLTree.leaves]⟩
        simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq, Clause.falsifiedBy,
          List.all_cons, List.all_nil, Bool.and_true, Lit.falsifiedBy, hpk', Bool.not_false,
          beq_self_eq_true, and_true]
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    | succ rem ih =>
        intro k hk ρ hpk hnone
        have hklt : k < n := by omega
        let yk1 := extVar G.numE (n + 1) ⟨k + 1, Nat.succ_lt_succ hklt⟩
        have hyk1_none : ρ yk1 = none := hnone ⟨k + 1, Nat.succ_lt_succ hklt⟩ (Nat.lt_succ_self k)
        have hset_k : ∀ b, assignSet ρ yk1 b (extVar G.numE (n + 1) ⟨k, by omega⟩) = some (pref k) := fun b => by
          rw [assignSet_ne ρ (fun he => by have := congrArg Fin.val he; dsimp [extVar, yk1] at this; omega)]; exact hpk
        have hset_none : ∀ b (j : Fin (n + 1)), k + 1 < j.val → assignSet ρ yk1 b (extVar G.numE (n + 1) j) = none :=
          fun b j hj => by
            rw [assignSet_ne ρ (fun he => by have := congrArg Fin.val he; dsimp [extVar, yk1] at this; omega)]
            exact hnone j (by omega)
        obtain ⟨tGood, htgV, htgL⟩ := ih (k + 1) (by omega) (assignSet ρ yk1 (pref (k + 1)))
          (assignSet_self ρ yk1 _) (hset_none (pref (k + 1)))
        obtain ⟨tBad, htbV, htbL⟩ := hstep_bad k hklt (assignSet ρ yk1 (!(pref (k + 1))))
          (hset_k _) (assignSet_self ρ yk1 _)
        cases hp1 : pref (k + 1) with
        | false =>
            refine ⟨.branch yk1 tGood tBad, ?_, ?_⟩
            · simp only [DPLLTree.isValid, hyk1_none, Option.isNone_none, Bool.true_and, Bool.and_eq_true]
              exact ⟨hp1 ▸ htgV, by simpa [hp1] using htbV⟩
            · simp only [DPLLTree.leaves, Nat.succ_mul]; omega
        | true =>
            refine ⟨.branch yk1 tBad tGood, ?_, ?_⟩
            · simp only [DPLLTree.isValid, hyk1_none, Option.isNone_none, Bool.true_and, Bool.and_eq_true]
              exact ⟨by simpa [hp1] using htbV, hp1 ▸ htgV⟩
            · simp only [DPLLTree.leaves, Nat.succ_mul]; omega
  let y0 := extVar G.numE (n + 1) ⟨0, Nat.succ_pos n⟩
  obtain ⟨t0, ht0V, ht0L⟩ := hspine n 0 (Nat.zero_add n) (assignSet (emptyAssign _) y0 false)
    (assignSet_self _ y0 false) fun j hj => by
      rw [assignSet_ne _ (fun he => by have := congrArg Fin.val he; dsimp [extVar, y0] at this; omega)]; rfl
  let tTrue : DPLLTree (G.numE + (n + 1)) := .falsified [⟨y0, false⟩]
  have htTV : tTrue.isValid F (assignSet (emptyAssign _) y0 true) = true := by
    simp only [tTrue, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq, Clause.falsifiedBy,
      List.all_cons, List.all_nil, Bool.and_true, Lit.falsifiedBy, assignSet_self, Bool.not_false,
      beq_self_eq_true, and_true]
    exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)
  let ref : DPLLRefutation F :=
    { tree := .branch y0 t0 tTrue
      valid := by
        simp only [DPLLTree.isValid, emptyAssign, Option.isNone_none, Bool.true_and, Bool.and_eq_true]
        exact ⟨ht0V, htTV⟩ }
  refine ⟨ref.toTreeRes, (treeResTree_size_le_two_mul_leaves _).trans ?_⟩
  have hl : ref.toTreeRes.tree.leaves ≤ t0.leaves + 1 := by
    simpa [DPLLRefutation.toTreeRes, ref, DPLLTree.leaves, tTrue] using
      dpllToTreeRes_leaves_le ref.tree (emptyAssign _)
  omega

/-- **`OBDD(∧, reorder)` Does Not `p`-Simulate `TreeRes` (`not_obddReorderConj_p_simulates_treeRes`,
Itsykson–Knop–Romashchenko–Sokolov 2020, `doi:10.1017/jsl.2019.53`):**
Augmenting `tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge` with
`tseitinPrefixCutExt` yields polynomial-size `O(n)` `TreeResProof`s while extension-axiom invariance
forces `≥ 2 ^ (n / 64000000)` node count in `OBDD(∧, reorder)`. -/
theorem not_obddReorderConj_p_simulates_treeRes :
    ¬ PSimulates obddReorderConjSystem treeResSystem := by
  rintro ⟨c, d, hsim⟩
  obtain ⟨B, hB⟩ : ∃ B : Nat, B = 2 ^ 286 := ⟨2 ^ 286, rfl⟩
  have hB1 : 1 ≤ B := by
    rw [hB]
    have hpow : ∀ k : Nat, 1 ≤ 2 ^ k := fun _ => Nat.one_le_two_pow
    exact hpow 286
  have h288 : 2 ^ (286 + 2) = 4 * B := by
    rw [hB]
    have hpow : ∀ k : Nat, 2 ^ (k + 2) = 4 * 2 ^ k := fun k => by rw [Nat.pow_add, Nat.mul_comm]
    exact hpow 286
  let C : Nat := 64000000 * 64000000 + 64000000 * (1500 * B) + 1000
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (2 * d) (c * C ^ d)
  let n := 64000000 * m
  have hn144 : 144 ≤ n := by dsimp [n]; omega
  let H := explicitMixExpanderGraph n
  let G := simpleGraphToTseitin H
  let charge : Fin n → Bool := fun v => decide (v.val = 0)
  have hodd : totalCharge G charge = true := by
    have h0 : 0 < n := by omega
    have hfin : List.finRange n = ⟨0, h0⟩ :: ((List.finRange n).tail) := by
      cases hn' : List.finRange n with
      | nil => have := congrArg List.length hn'; simp at this; omega
      | cons a as =>
          have ha : a = ⟨0, h0⟩ := by
            have := congrArg (fun l => l[0]?) hn'
            simp [List.getElem?_eq_getElem (by simp [h0] : 0 < (List.finRange n).length)] at this
            exact this.symm
          rw [ha]; rfl
    have htail : ∀ u ∈ (List.finRange n).tail, charge u = false := fun u hu => by
      have hnd : (List.finRange n).Nodup := List.nodup_finRange n
      rw [hfin, List.nodup_cons] at hnd
      have hne : u ≠ ⟨0, h0⟩ := fun he => hnd.1 (he ▸ hu)
      simp [charge, Fin.val_ne_of_ne hne]
    have hfold_f : ∀ ls : List (Fin n), (∀ u ∈ ls, charge u = false) → xorList charge ls = false := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons a as ih =>
          intro hall; dsimp only [xorList]
          rw [hall a List.mem_cons_self, ih (fun u hu => hall u (List.mem_cons_of_mem _ hu))]; rfl
    change xorList charge (List.finRange n) = true; rw [hfin]; dsimp only [xorList]
    rw [hfold_f _ htail]; simp [charge]
  have hdeg : ∀ v : Fin n, (incEdges G v).length ≤ 286 := fun v => by
    rw [simpleGraphToTseitin_incEdges_length H v]
    exact explicitMixExpanderGraph_deg_le_286 n hn144 v
  obtain ⟨Ptr, hPtr⟩ := treeRes_poly_tseitin_prefixCutExt H hdeg charge hodd
  let F : CNF (G.numE + (n + 1)) := liftCNFF (n + 1) (tseitinCNF G charge) ++ tseitinPrefixCutExt H
  obtain ⟨Pob, hPob⟩ := hsim Ptr
  have hlb := obddReorderConj_expander_tseitin_ext_exp_lb charge hodd
    (tseitinPrefixCutExt_extensionSatisfiable H) Pob
  have hdiv : n / 64000000 = m := by dsimp [n]; omega
  rw [hdiv] at hlb
  have hE_le : G.numE ≤ n * n := by
    dsimp [G, simpleGraphToTseitin, simpleGraphEdges]
    exact (List.length_filter_le _ _).trans (by simp [List.length_flatMap])
  have hsz_ts : cnfSize (liftCNFF (n + 1) (tseitinCNF G charge)) ≤ (n * B) * 287 := by
    have hlen_map : ∀ cs : CNF G.numE, cnfSize (liftCNFF (n + 1) cs) = cnfSize cs := by
      intro cs; induction cs with
      | nil => rfl
      | cons c₀ cs ih =>
          dsimp only [liftCNFF] at ih ⊢
          rw [List.map_cons, cnfSize, cnfSize, liftClauseF, List.length_map, ih]
    rw [hlen_map]
    refine (cnfSize_le_mul_max _ 286 fun c hc => ?_).trans (Nat.mul_le_mul_right 287 ?_)
    · obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
      exact (parityClausesAux_clause_len_bound _ _ c hcv).trans (hdeg v)
    · dsimp only [tseitinCNF]; rw [List.length_flatMap]
      calc ((List.finRange n).map fun v => (parityClausesAux (incEdges G v) (charge v)).length).sum
          ≤ ((List.finRange n).map fun _ => B).sum :=
            mix_sum_map_le_map _ _ _ fun v _ => by
              rw [hB]
              have hpow_le : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h =>
                Nat.pow_le_pow_right (by decide) h
              exact (parityClausesAux_length_le _ _).trans (hpow_le _ 286 (hdeg v))
        _ = n * B := by simp
  have hsz_ext : cnfSize (tseitinPrefixCutExt H) ≤ 4 + (n * (4 * B)) * 289 := by
    dsimp only [tseitinPrefixCutExt]; rw [cnfSize_append]
    have h01 : cnfSize [[⟨extVar G.numE (n + 1) ⟨0, Nat.succ_pos n⟩, false⟩],
        [⟨extVar G.numE (n + 1) ⟨n, Nat.lt_succ_self n⟩, false⟩]] = 4 := rfl
    rw [h01]; apply Nat.add_le_add_left
    refine (cnfSize_le_mul_max _ 288 fun c hc => ?_).trans (Nat.mul_le_mul_right 289 ?_)
    · obtain ⟨v, _, hcv⟩ := List.mem_flatMap.mp hc
      have hl := parityClausesAux_clause_len_bound _ _ c hcv
      simp only [List.length_cons, List.length_map] at hl
      have hv := hdeg v; dsimp only [G] at hv; omega
    · let fExt : Fin n → CNF (G.numE + (n + 1)) := fun v =>
        parityClausesAux (extVar G.numE (n + 1) ⟨v.val, Nat.lt_succ_of_lt v.isLt⟩ ::
          extVar G.numE (n + 1) ⟨v.val + 1, Nat.succ_lt_succ v.isLt⟩ ::
          (incEdges G v).map (origVar G.numE (n + 1))) false
      change ((List.finRange n).flatMap fExt).length ≤ n * (4 * B)
      rw [List.length_flatMap]
      calc ((List.finRange n).map fun v => (fExt v).length).sum
          ≤ ((List.finRange n).map fun _ => 4 * B).sum :=
            mix_sum_map_le_map _ _ _ fun v _ => by
              rw [← h288]
              have hpow_le : ∀ a b : Nat, a ≤ b → 2 ^ a ≤ 2 ^ b := fun _ _ h =>
                Nat.pow_le_pow_right (by decide) h
              refine (parityClausesAux_length_le _ _).trans (hpow_le _ (286 + 2) ?_)
              simp only [List.length_cons, List.length_map]
              have hv := hdeg v; omega
        _ = n * (4 * B) := by simp
  have hsz_F : cnfSize F ≤ 4 + n * (1443 * B) := by
    dsimp only [F]; rw [cnfSize_append]
    have : (n * B) * 287 + (n * (4 * B)) * 289 = n * (1443 * B) := by ring
    omega
  have hPtr' : Ptr.tree.size ≤ 2 * (n * B + 2) := by rw [hB]; exact hPtr
  have hbase : Ptr.tree.size + cnfSize F + (G.numE + (n + 1)) + 2 ≤ C * (m + 2) ^ 2 := by
    have h1 : n * (2 * B + 1443 * B + 1) ≤ 64000000 * (1500 * B) * (m + 2) ^ 2 := by
      have hm_le : m ≤ (m + 2) ^ 2 := by nlinarith
      have hnb : 2 * B + 1443 * B + 1 ≤ 1500 * B := by omega
      calc n * (2 * B + 1443 * B + 1)
          ≤ (64000000 * (m + 2) ^ 2) * (1500 * B) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 64000000 hm_le) hnb
        _ = 64000000 * (1500 * B) * (m + 2) ^ 2 := by ring
    have h2 : n * n ≤ (64000000 * 64000000) * (m + 2) ^ 2 := by
      have : m * m ≤ (m + 2) ^ 2 := by nlinarith
      calc n * n = (64000000 * 64000000) * (m * m) := by dsimp [n]; ring
        _ ≤ (64000000 * 64000000) * (m + 2) ^ 2 := Nat.mul_le_mul_left _ this
    have h3 : 12 ≤ 1000 * (m + 2) ^ 2 := by nlinarith
    have h4 : Ptr.tree.size + cnfSize F + (G.numE + (n + 1)) + 2 ≤
        n * (2 * B + 1443 * B + 1) + n * n + 12 := by
      have : 2 * (n * B + 2) + (4 + n * (1443 * B)) + (n + 1) + 2 =
          n * (2 * B + 1443 * B + 1) + 11 := by ring
      omega
    have hC : C * (m + 2) ^ 2 =
        (64000000 * 64000000) * (m + 2) ^ 2 +
        64000000 * (1500 * B) * (m + 2) ^ 2 + 1000 * (m + 2) ^ 2 := by
      dsimp only [C]; ring
    omega
  have hPob' : Pob.totalSize ≤ c * (Ptr.tree.size + cnfSize F + (G.numE + (n + 1)) + 2) ^ d := hPob
  have hpow : c * (Ptr.tree.size + cnfSize F + (G.numE + (n + 1)) + 2) ^ d ≤
      (c * C ^ d) * (m + 2) ^ (2 * d) := by
    calc c * (Ptr.tree.size + cnfSize F + (G.numE + (n + 1)) + 2) ^ d
        ≤ c * (C * (m + 2) ^ 2) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
      _ = (c * C ^ d) * (m + 2) ^ (2 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  omega



end PNP.OBDDReorderPHPAndSeparation

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OBDDExactReorderSeparation
import PNP.BPSLovaszSchrijverLowerBounds
import PNP.OutputSensitiveHullAndSweepAtlas

/-!
# Bounded-Projection `OBDD(∧, ∃_{ε n}, reorder)`, Multi-Order `Tree-OBDD`, & Grand Synthesis

Completes the projection-free and bounded-projection dynamic OBDD proof-complexity atlas
(Itsykson, Knop, Romashchenko, & Sokolov 2020, `doi:10.1017/jsl.2019.53`; Buss, Itsykson,
Knop, Riazanov, & Sokolov 2021, `doi:10.1145/3468855`):

1. **Strict Separation `OBDD(∧, reorder) ⊊_p 1-BP(∧)` (`Section 1`):**
   - Constructs an explicit `O(n ^ 5)` deterministic `1-BP(∧)` refutation of `phpCNF n`
     (`oneBP_poly_php_refutation`), combining with `obddReorderConj_php_exp_lb` (`2 ^ (n / 512)`)
     to prove `OBDD(∧, reorder) ⊊_p 1-BP(∧)` (`obddReorderConj_strictly_weaker_than_oneBP`).
2. **Bounded-Projection `OBDD(∧, ∃_{≤ k}, reorder)` Exponential Lower Bound (`Section 2`):**
   - Formalizes `OBDDBoundedProjReorderProof k cnf` allowing arbitrary exact conjunction,
     adjacent-swap reordering, and existential projection on at most `k` distinct variables,
     proving soundness (`obddBoundedProjReorder_sound`) and an unconditional `2 ^ (n / 64000000)`
     lower bound on expander Tseitin formulas for all `k ≤ n / 20`
     (`obddBoundedProjReorder_expander_tseitin_exp_lb`).
3. **Tree-Like Multi-Order `OBDD(∧, w, r_ℓ)` NOF Lower Bounds (`Section 3`):**
   - Formalizes weakening-enabled tree-like `OBDD(∧, w, reorder)` (`TreeOBDDWeakReorderTree`,
     `TreeOBDDWeakReorderProof`), proves soundness, proves simultaneous `ℓ`-order cut separation
     (`multi_order_simultaneous_separation`), compiles cut-separable trees into `k`-party NOF
     protocols via `tcc_size_protocol`, and deduces unconditional exponential lower bounds on
     `gipForm (m + 1) n` (`treeOBDDWeakReorder_gip_exp_lb`), arbitrary-order `ℓ`-reordering `IP₂`
     (`treeOBDDWeakReorder_arbitrary_orders_ip_lb`), and general pure CNFs
     (`treeOBDDWeakReorder_cnf_exp_lb_of_nof_search_lb`).
4. **Peano-Free Grand Synthesis & Single Isolated `Peano` Capstone (`Section 4`):**
   - Synthesizes all dynamic OBDD, `1-NBP(∧)`, `1-BP(∧)`, `TreeRes`, bounded-projection, and
     multi-order bounds alongside `PNP.OBDDReorderingSeparations` and the four Peano-free
     complexity barriers (`obdd_dynamic_reorder_and_bounded_proj_synthesis`), followed by a single
     isolated `Peano`-consistency capstone (`obdd_dynamic_reorder_peano_capstone`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDLimitedProjAndMultiOrderLB

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_phpCNF_le cnfSize_append exp_dominates_poly
  treeResSystem)
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.OBDDProofSystemCore
open PNP.OBDDFeasibleInterpolation
open PNP.OBDDReorderingSeparations
open PNP.ReadOnceNBPProofCore
open PNP.OBDDReorderExpanderTseitinLB
open PNP.OBDDReorderPHPAndSeparation
open PNP.OBDDExactReorderSeparation
open PNP.GraphOrderingPrincipleCore (SimpleGraphSpec nbrs HasMaxDeg mem_nbrs_iff)
open PNP.AlekhnovichRazborovTseitinWidthLB (simpleGraphEdges simpleGraphToTseitin)
open PNP.DegreeKThresholdAndCCProofCore (CommModel NOFProtocol nofBind nofModel nofSend
  nofSend_eval nofSend_cost SemTree axLine AxFalse Refutation
  TccRefutation SolvesSearch tcc_size_protocol tcc_size_lb_of_search_lb)
open PNP.MultipartyNOFAndLSProtocolCore (NOFDomain NOFView nofViewOf nofMap nofMap_eval nofMap_cost
  two_pow_double_clog_mul_le_three_pow)
open PNP.BPSNOFDiscrepancyAndGIPBounds (gip ip_nof_comm_lb gip3_nof_comm_lb gip_nof_comm_lb)
open PNP.OBDDExactReorderSeparation
open PNP.DegreeKThresholdAndCCProofCore
open PNP.MultipartyNOFAndLSProtocolCore
open PNP.BPSNOFDiscrepancyAndGIPBounds
open PNP.BPSLovaszSchrijverLowerBounds
open PNP.OutputSensitiveHullAndSweepAtlas

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Section 1: Polynomial `1-BP(∧)` Refutation of `PHP` & `OBDD(∧, reorder) ⊊_p 1-BP(∧)` -/

private theorem oneNBPConjStepsValid_append {n : Nat} {cnf : CNF n} :
    ∀ (s₁ s₂ : List (OneNBPConjStep n)) (prev : List (OneNBP n)),
      oneNBPConjStepsValid cnf prev s₁ →
      oneNBPConjStepsValid cnf (prev ++ s₁.map OneNBPConjStep.prog) s₂ →
      oneNBPConjStepsValid cnf prev (s₁ ++ s₂)
  | [], _, _, _, h2 => by simpa using h2
  | s :: s₁, s₂, prev, ⟨h1, hrest⟩, h2 => by
      refine ⟨h1, oneNBPConjStepsValid_append s₁ s₂ (prev ++ [s.prog]) hrest ?_⟩
      simpa [List.append_assoc] using h2

private theorem list_getLast?_eq_getElem?_sub {α : Type} {xs : List α} (h : 0 < xs.length) :
    xs.getLast? = xs[xs.length - 1]? := by
  have hne : xs ≠ [] := List.ne_nil_of_length_pos h
  rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem hne,
    List.getElem?_eq_getElem (Nat.sub_lt h Nat.one_pos)]

private theorem obddConjExactStepsValid_append {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) :
    ∀ (s₁ s₂ : List (OBDDConjExactStep n)) (prev : List (OBDD n)),
      obddConjExactStepsValid π cnf prev s₁ = true →
      obddConjExactStepsValid π cnf (prev ++ s₁.map OBDDConjExactStep.obdd) s₂ = true →
      obddConjExactStepsValid π cnf prev (s₁ ++ s₂) = true
  | [], _, _, _, h2 => by simpa using h2
  | s :: s₁, s₂, prev, hv1, hv2 => by
      rw [List.cons_append]
      simp only [obddConjExactStepsValid, Bool.and_eq_true] at hv1 ⊢
      refine ⟨hv1.1, obddConjExactStepsValid_append π cnf s₁ s₂ (prev ++ [s.obdd]) hv1.2 ?_⟩
      simpa [List.append_assoc] using hv2

private def exactStepToOneNBP {n : Nat} : OBDDConjExactStep n → OneNBPConjStep n
  | .axiomClause c D => .axiomClause c (obddToOneNBP D)
  | .conjEquiv i j D => .conjEquiv i j (obddToOneNBP D)

private theorem exactStepsValid_toOneNBP {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) :
    ∀ (ss : List (OBDDConjExactStep n)) (prev : List (OBDD n)),
      (∀ D ∈ prev, WellOrderedOBDD π D = true) →
      obddConjExactStepsValid π cnf prev ss = true →
      oneNBPConjStepsValid cnf (prev.map obddToOneNBP) (ss.map exactStepToOneNBP) ∧
      ∀ s ∈ ss.map exactStepToOneNBP, s.prog.isDet = true
  | [], _, _, _ => ⟨trivial, fun _ h => by cases h⟩
  | s :: ss, prev, hprev, hv => by
      simp only [obddConjExactStepsValid, Bool.and_eq_true] at hv
      have hord_s : WellOrderedOBDD π s.obdd = true := by
        cases s with
        | axiomClause c D => exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hv.1).1).2
        | conjEquiv i j D =>
            dsimp only [OBDDConjExactStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv; exact ((Bool.and_eq_true _ _).mp hv.1).1
      have hs_v : (exactStepToOneNBP s).Valid cnf (prev.map obddToOneNBP) := by
        cases s with
        | axiomClause c D =>
            have hordD : WellOrderedOBDD π D = true := hord_s
            have hspD := obddToOneNBP_spec hordD
            simp only [OBDDConjExactStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            refine ⟨hv.1.1.1, hspD.2.2.1, fun x => ?_⟩
            rw [hspD.2.2.2 x, ← (obddEquivSameOrder_iff (wellOrdered_clauseOBDD π c) hv.1.1.2).mp hv.1.2 x,
              evalOBDD_clauseOBDD]
        | conjEquiv i j D =>
            have hordD : WellOrderedOBDD π D = true := hord_s
            have hspD := obddToOneNBP_spec hordD
            dsimp only [OBDDConjExactStep.isValid] at hv
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                simp only [Bool.and_eq_true] at hv
                have h₁ := hprev D₁ (List.mem_of_getElem? hi)
                have h₂ := hprev D₂ (List.mem_of_getElem? hj)
                have hsp₁ := obddToOneNBP_spec h₁
                have hsp₂ := obddToOneNBP_spec h₂
                obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec h₁ h₂
                refine ⟨obddToOneNBP D₁, obddToOneNBP D₂, by simp [List.getElem?_map, hi],
                  by simp [List.getElem?_map, hj], hspD.2.2.1, fun x => ?_⟩
                rw [hspD.2.2.2 x, hsp₁.2.2.2 x, hsp₂.2.2.2 x,
                  ← (obddEquivSameOrder_iff hand_ord hv.1.1).mp hv.1.2 x, hand_ev x]
      have hsp := obddToOneNBP_spec hord_s
      have hprog : (exactStepToOneNBP s).prog = obddToOneNBP s.obdd := by cases s <;> rfl
      have hprev' : ∀ D ∈ prev ++ [s.obdd], WellOrderedOBDD π D = true := fun D hD =>
        (List.mem_append.mp hD).elim (hprev D) fun h => List.mem_singleton.mp h ▸ hord_s
      obtain ⟨hr_v, hr_d⟩ := exactStepsValid_toOneNBP π cnf ss (prev ++ [s.obdd]) hprev' hv.2
      refine ⟨⟨hs_v, ?_⟩, fun s' hs' => ?_⟩
      · simpa [hprog, List.map_append] using hr_v
      · rcases List.mem_cons.mp hs' with rfl | hm
        · rw [hprog]; exact hsp.2.1
        · exact hr_d s' hm

private theorem exactStepsToOneNBP_size {n : Nat} (ss : List (OBDDConjExactStep n)) :
    (ss.map exactStepToOneNBP).foldl (fun acc s => acc + s.prog.size) 0 =
      ss.foldl (fun acc s => acc + s.obdd.size) 0 := by
  rw [foldl_size_map]; congr 1; funext acc s
  have hp : (exactStepToOneNBP s).prog = obddToOneNBP s.obdd := by cases s <;> rfl
  rw [hp]; dsimp only [OneNBP.size, obddToOneNBP, OBDD.size]; rw [List.length_map]

private theorem foldl_finRange_take_succ {N : Nat} {α : Type} (step : α → Fin N → α) (init : α)
    (m : Nat) (hm : m < N) :
    ((List.finRange N).take (m + 1)).foldl step init =
      step (((List.finRange N).take m).foldl step init) ⟨m, hm⟩ := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hm),
    List.getElem_finRange, Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private def totDFAStep (n k : Nat) (hn : 0 < n) (lvl : Fin ((n + 1) * n)) (st : Fin 3) (b : Bool) : Fin 3 :=
  let r := lvl.val / n
  let c := lvl.val % n
  if st.val == 0 then ⟨0, by decide⟩
  else if st.val == 1 then
    if r < k then
      if b then
        if c + 1 = n then (if r + 1 < k then ⟨1, by decide⟩ else ⟨2, by decide⟩) else ⟨2, by decide⟩
      else
        if c + 1 = n then ⟨0, by decide⟩ else ⟨1, by decide⟩
    else ⟨2, by decide⟩
  else
    if r < k && c + 1 == n && r + 1 < k then ⟨1, by decide⟩ else ⟨2, by decide⟩

private def totPrefixOBDD (n k : Nat) (hn : 0 < n) : OBDD ((n + 1) * n) :=
  dfaToOBDD (Equiv.refl _) 3 (by decide) (if k == 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩)
    (fun st => st.val == 2) (totDFAStep n k hn)

private theorem totPrefixOBDD_spec (n k : Nat) (hn : 0 < n) (hk : k ≤ n + 1) :
    (totPrefixOBDD n k hn).size = ((n + 1) * n + 1) * 3 ∧
    WellOrderedOBDD (Equiv.refl _) (totPrefixOBDD n k hn) = true ∧
    ∀ x : Assignment ((n + 1) * n),
      evalOBDD (totPrefixOBDD n k hn) x =
        ((List.finRange (n + 1)).take k).all fun i => (phpTotalityClause n i).eval x := by
  refine ⟨dfaToOBDD_size _ 3 (by decide) _ _ _, wellOrdered_dfaToOBDD _ 3 (by decide) _ _ _, fun x => ?_⟩
  dsimp only [totPrefixOBDD]; rw [evalOBDD_dfaToOBDD]
  let N := (n + 1) * n
  let init : Fin 3 := if k == 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩
  let rowHasOne (q lim : Nat) : Bool :=
    (List.range lim).any fun j =>
      if hq : q < n + 1 then if hj : j < n then x (phpVar n ⟨q, hq⟩ ⟨j, hj⟩) else false else false
  let prevRowsOk (qLim : Nat) : Bool :=
    (List.range (min qLim k)).all fun i => rowHasOne i n
  let totExp (m : Nat) : Fin 3 :=
    let q := m / n; let c := m % n
    if !prevRowsOk q then ⟨0, by decide⟩
    else if q < k then (if rowHasOne q c then ⟨2, by decide⟩ else ⟨1, by decide⟩)
    else ⟨2, by decide⟩
  have hrow_succ : ∀ (q c : Nat) (hq : q < n + 1) (hc : c < n),
      rowHasOne q (c + 1) = (rowHasOne q c || x (phpVar n ⟨q, hq⟩ ⟨c, hc⟩)) := by
    intro q c hq hc; dsimp only [rowHasOne]
    rw [List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
    simp [hq, hc]
  have hprev_succ : ∀ q, prevRowsOk (q + 1) =
      (prevRowsOk q && if q < k then rowHasOne q n else true) := by
    intro q; dsimp only [prevRowsOk]
    by_cases hqk : q < k
    · have hm1 : min (q + 1) k = min q k + 1 := by omega
      have hm2 : min q k = q := by omega
      rw [hm1, hm2, List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      simp only [hqk, ↓reduceIte]
    · have hm1 : min (q + 1) k = min q k := by omega
      rw [hm1]; simp only [hqk, ↓reduceIte, Bool.and_true]
  have hinv : ∀ m : Nat, m ≤ N →
      ((List.finRange N).take m).foldl (fun st lvl => totDFAStep n k hn lvl st (x lvl)) init =
        totExp m := by
    intro m; induction m with
    | zero =>
        intro _
        dsimp only [totExp, List.take_zero, List.foldl_nil, init]
        have hp0 : prevRowsOk 0 = true := rfl
        have hr0 : rowHasOne 0 0 = false := rfl
        simp only [Nat.zero_div, Nat.zero_mod, hp0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hr0]
        by_cases hk0 : k = 0
        · simp [hk0]
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          simp [hk0, hkpos]
    | succ m ih =>
        intro hmN
        have hm_lt : m < N := by omega
        have ih' := ih (Nat.le_of_lt hm_lt)
        rw [foldl_finRange_take_succ _ _ m hm_lt, ih']
        let q := m / n; let c := m % n
        have hc_lt : c < n := Nat.mod_lt m hn
        have hm_eq : q * n + c = m := by dsimp only [q, c]; rw [Nat.mul_comm, Nat.div_add_mod]
        have hq_lt : q < n + 1 := by
          by_contra hge
          have h1 : (n + 1) * n ≤ q * n := Nat.mul_le_mul_right n (Nat.le_of_not_lt hge)
          omega
        have hx_eq : x ⟨m, hm_lt⟩ = x (phpVar n ⟨q, hq_lt⟩ ⟨c, hc_lt⟩) := congrArg x (Fin.ext hm_eq.symm)
        rw [hx_eq]
        have hrow_step := hrow_succ q c hq_lt hc_lt
        have hq_def : m / n = q := rfl
        have hc_def : m % n = c := rfl
        by_cases hc_end : c + 1 = n
        · have hdiv1 : (m + 1) / n = q + 1 := by
            have h1 : m + 1 = (q + 1) * n := by rw [Nat.succ_mul]; omega
            rw [h1, Nat.mul_div_left _ hn]
          have hmod1 : (m + 1) % n = 0 := by
            have h1 : m + 1 = (q + 1) * n := by rw [Nat.succ_mul]; omega
            rw [h1, Nat.mul_mod_left]
          have hrow_n : rowHasOne q n = (rowHasOne q c || x (phpVar n ⟨q, hq_lt⟩ ⟨c, hc_lt⟩)) := by
            conv_lhs => rw [← hc_end]
            exact hrow_step
          have hr0' : rowHasOne (q + 1) 0 = false := rfl
          have hp1 := hprev_succ q
          cases hpo : prevRowsOk q <;> cases hro : rowHasOne q c <;>
            cases hxc : x (phpVar n ⟨q, hq_lt⟩ ⟨c, hc_lt⟩) <;>
            by_cases hqk : q < k <;> by_cases hq1k : q + 1 < k <;>
            first
            | omega
            | simp [totDFAStep, Equiv.refl_apply, totExp, hq_def, hc_def, hdiv1, hmod1, hp1, hr0',
                hpo, hro, hxc, hqk, hq1k, hc_end, hrow_n]
        · have hdiv1 : (m + 1) / n = q := by
            rw [← hm_eq, Nat.add_assoc, Nat.mul_comm q n, Nat.mul_add_div hn,
              Nat.div_eq_of_lt (by omega : c + 1 < n), Nat.add_zero]
          have hmod1 : (m + 1) % n = c + 1 := by
            rw [← hm_eq, Nat.add_assoc, Nat.mul_comm q n, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : c + 1 < n)]
          cases hpo : prevRowsOk q <;> cases hro : rowHasOne q c <;>
            cases hxc : x (phpVar n ⟨q, hq_lt⟩ ⟨c, hc_lt⟩) <;>
            by_cases hqk : q < k <;> by_cases hq1k : q + 1 < k <;>
            first
            | omega
            | simp [totDFAStep, Equiv.refl_apply, totExp, hq_def, hc_def, hdiv1, hmod1, hrow_step,
                hpo, hro, hxc, hqk, hq1k, hc_end]
  have hfin := hinv N (Nat.le_refl N)
  rw [show (List.finRange N).take N = List.finRange N from List.take_of_length_le (by simp)] at hfin
  simp only [Equiv.refl_apply]; rw [hfin]
  have hdivN : N / n = n + 1 := Nat.mul_div_left _ hn
  have hnot_lt : ¬ (n + 1 < k) := by omega
  dsimp only [totExp]; rw [hdivN]
  simp only [hnot_lt, ↓reduceIte]
  have heq_prev : prevRowsOk (n + 1) =
      ((List.finRange (n + 1)).take k).all (fun i => (phpTotalityClause n i).eval x) := by
    have hrow_iff : ∀ (i : Fin (n + 1)), rowHasOne i.val n = (phpTotalityClause n i).eval x := fun i => by
      dsimp only [rowHasOne, phpTotalityClause, Clause.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, List.mem_map, List.mem_finRange, true_and,
        Lit.eval, beq_true]
      constructor
      · rintro ⟨j, hj, h⟩
        simp only [i.isLt, ↓reduceDIte, hj] at h
        refine ⟨⟨phpVar n i ⟨j, hj⟩, true⟩, ⟨⟨j, hj⟩, rfl⟩, ?_⟩
        simpa using h
      · rintro ⟨_, ⟨j, rfl⟩, h⟩
        exact ⟨j.val, j.isLt, by simp [i.isLt, j.isLt]; simpa using h⟩
    dsimp only [prevRowsOk]
    rw [show min (n + 1) k = k by omega]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro hall i hi
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hi
      have hidx_k : idx < k := by rw [List.length_take, List.length_finRange] at hidx; exact (Nat.lt_min.mp hidx).1
      rw [List.getElem_take, List.getElem_finRange] at hget; subst hget
      rw [← hrow_iff]; exact hall idx hidx_k
    · intro hall i hi
      have hi_n1 : i < n + 1 := by omega
      have hmem : (⟨i, hi_n1⟩ : Fin (n + 1)) ∈ (List.finRange (n + 1)).take k := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_take, List.length_finRange]; exact Nat.lt_min.mpr ⟨hi, hi_n1⟩, by simp⟩
      rw [hrow_iff ⟨i, hi_n1⟩]; exact hall ⟨i, hi_n1⟩ hmem
  rw [← heq_prev]; cases prevRowsOk (n + 1) <;> rfl

private theorem div_lt_succ_of_lt_mul {n m : Nat} (hn : 0 < n) (hm : m < (n + 1) * n) :
    m / (n + 1) < n := by
  by_contra hge
  have h1 : (n + 1) * n ≤ (n + 1) * (m / (n + 1)) := Nat.mul_le_mul_left (n + 1) (Nat.le_of_not_lt hge)
  have hdm := Nat.div_add_mod m (n + 1)
  omega

private def piHole (n : Nat) (hn : 0 < n) : Equiv.Perm (Fin ((n + 1) * n)) where
  toFun lvl := phpVar n ⟨lvl.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
    ⟨lvl.val / (n + 1), div_lt_succ_of_lt_mul hn lvl.isLt⟩
  invFun v := let d := decodePhpVar n v
    ⟨d.2.val * (n + 1) + d.1.val, by
      have hd1 : d.1.val < n + 1 := d.1.isLt
      have hd2 : d.2.val + 1 ≤ n := d.2.isLt
      have hmul : (d.2.val + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right (n + 1) hd2
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n (n + 1)] at hmul
      omega⟩
  left_inv lvl := by
    apply Fin.ext
    have hpv := phpVar_inj (phpVar_decodePhpVar n (phpVar n ⟨lvl.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      ⟨lvl.val / (n + 1), div_lt_succ_of_lt_mul hn lvl.isLt⟩))
    have h1 := congrArg Fin.val hpv.1
    have h2 := congrArg Fin.val hpv.2
    dsimp only at h1 h2 ⊢
    have hdm := Nat.div_add_mod lvl.val (n + 1)
    rw [h1, h2]
    rw [Nat.mul_comm (n + 1)] at hdm
    exact hdm
  right_inv v := by
    dsimp only
    have hm_div : ((decodePhpVar n v).2.val * (n + 1) + (decodePhpVar n v).1.val) / (n + 1) =
        (decodePhpVar n v).2.val := by
      rw [Nat.mul_comm _ (n + 1), Nat.mul_add_div (Nat.succ_pos n),
        Nat.div_eq_of_lt (decodePhpVar n v).1.isLt, Nat.add_zero]
    have hm_mod : ((decodePhpVar n v).2.val * (n + 1) + (decodePhpVar n v).1.val) % (n + 1) =
        (decodePhpVar n v).1.val := by
      rw [Nat.mul_comm _ (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt (decodePhpVar n v).1.isLt]
    calc phpVar n ⟨_, _⟩ ⟨_, _⟩ = phpVar n (decodePhpVar n v).1 (decodePhpVar n v).2 := by
          congr 1 <;> exact Fin.ext (by first | exact hm_mod | exact hm_div)
      _ = v := phpVar_decodePhpVar n v

private theorem piHole_apply (n : Nat) (hn : 0 < n) (i : Fin (n + 1)) (j : Fin n)
    (hlt : j.val * (n + 1) + i.val < (n + 1) * n) :
    piHole n hn ⟨j.val * (n + 1) + i.val, hlt⟩ = phpVar n i j := by
  have h1 : (j.val * (n + 1) + i.val) % (n + 1) = i.val := by
    rw [Nat.mul_comm _ (n + 1), Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have h2 : (j.val * (n + 1) + i.val) / (n + 1) = j.val := by
    rw [Nat.mul_comm _ (n + 1), Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt i.isLt, Nat.add_zero]
  dsimp only [piHole, Equiv.coe_fn_mk]
  simp only [h1, h2, Fin.eta]

private def injColsDFAStep (n j : Nat) (lvl : Fin ((n + 1) * n)) (st : Fin 3) (b : Bool) : Fin 3 :=
  let col := lvl.val / (n + 1)
  let row := lvl.val % (n + 1)
  if st.val == 2 then ⟨2, by decide⟩
  else if col < j then
    if b then
      if st.val == 0 then (if row = n then ⟨0, by decide⟩ else ⟨1, by decide⟩)
      else ⟨2, by decide⟩
    else
      if row = n then ⟨0, by decide⟩ else st
  else ⟨0, by decide⟩

private def injColsOBDD (n j : Nat) (hn : 0 < n) : OBDD ((n + 1) * n) :=
  dfaToOBDD (piHole n hn) 3 (by decide) ⟨0, by decide⟩ (fun st => decide (st.val < 2))
    (injColsDFAStep n j)

private theorem injColsOBDD_spec (n j : Nat) (hn : 0 < n) (hj : j ≤ n) :
    (injColsOBDD n j hn).size = ((n + 1) * n + 1) * 3 ∧
    WellOrderedOBDD (piHole n hn) (injColsOBDD n j hn) = true ∧
    ∀ x : Assignment ((n + 1) * n),
      evalOBDD (injColsOBDD n j hn) x =
        ((List.finRange n).take j).all fun col =>
          (List.finRange (n + 1)).all fun i₁ =>
            ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
              (phpInjectivityClause n i₁ i₂ col).eval x := by
  refine ⟨dfaToOBDD_size _ 3 (by decide) _ _ _, wellOrdered_dfaToOBDD _ 3 (by decide) _ _ _, fun x => ?_⟩
  dsimp only [injColsOBDD]; rw [evalOBDD_dfaToOBDD]
  let N := (n + 1) * n
  let colStep (st : Bool × Bool) (b : Bool) : Bool × Bool :=
    (st.1 || b, st.2 || (st.1 && b))
  let colScan (col lim : Nat) : Bool × Bool :=
    (List.range lim).foldl (fun st r =>
      colStep st (if hc : col < n then if hr : r < n + 1 then
        x (phpVar n ⟨r, hr⟩ ⟨col, hc⟩) else false else false)) (false, false)
  let colsAnyBad (qLim : Nat) : Bool :=
    (List.range (min qLim j)).any fun c => (colScan c (n + 1)).2
  let injExp (m : Nat) : Fin 3 :=
    let q := m / (n + 1); let t := m % (n + 1)
    let sc := if q < j then colScan q t else (false, false)
    if colsAnyBad q || sc.2 then ⟨2, by decide⟩
    else if sc.1 then ⟨1, by decide⟩
    else ⟨0, by decide⟩
  have hscan_succ : ∀ (q t : Nat) (hq : q < n) (ht : t < n + 1),
      colScan q (t + 1) = colStep (colScan q t) (x (phpVar n ⟨t, ht⟩ ⟨q, hq⟩)) := by
    intro q t hq ht; dsimp only [colScan]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [hq, ht]
  have hbad_succ : ∀ q, colsAnyBad (q + 1) =
      (colsAnyBad q || (decide (q < j) && (colScan q (n + 1)).2)) := by
    intro q; dsimp only [colsAnyBad]
    by_cases hqj : q < j
    · have hm1 : min (q + 1) j = min q j + 1 := by omega
      have hm2 : min q j = q := by omega
      rw [hm1, hm2, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      simp [hqj]
    · have hm1 : min (q + 1) j = min q j := by omega
      rw [hm1]; simp [hqj]
  have hinv : ∀ m : Nat, m ≤ N →
      ((List.finRange N).take m).foldl (fun st lvl => injColsDFAStep n j lvl st (x (piHole n hn lvl)))
        ⟨0, by decide⟩ = injExp m := by
    intro m; induction m with
    | zero =>
        intro _
        dsimp only [injExp, colsAnyBad, colScan]
        simp
    | succ m ih =>
        intro hmN
        have hm_lt : m < N := by omega
        have ih' := ih (Nat.le_of_lt hm_lt)
        rw [foldl_finRange_take_succ _ _ m hm_lt, ih']
        let q := m / (n + 1); let t := m % (n + 1)
        have ht_lt : t < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
        have hq_lt : q < n := div_lt_succ_of_lt_mul hn hm_lt
        have hm_eq : q * (n + 1) + t = m := by dsimp only [q, t]; rw [Nat.mul_comm, Nat.div_add_mod]
        have hpi : piHole n hn ⟨m, hm_lt⟩ = phpVar n ⟨t, ht_lt⟩ ⟨q, hq_lt⟩ := by
          have := piHole_apply n hn ⟨t, ht_lt⟩ ⟨q, hq_lt⟩ (hm_eq ▸ hm_lt)
          simpa [hm_eq] using this
        rw [hpi]
        have hsc_step := hscan_succ q t hq_lt ht_lt
        have hq_def : m / (n + 1) = q := rfl
        have ht_def : m % (n + 1) = t := rfl
        by_cases hten : t = n
        · have hdiv1 : (m + 1) / (n + 1) = q + 1 := by
            have h1 : m + 1 = (q + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
            rw [h1, Nat.mul_div_left _ (Nat.succ_pos n)]
          have hmod1 : (m + 1) % (n + 1) = 0 := by
            have h1 : m + 1 = (q + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
            rw [h1, Nat.mul_mod_left]
          have hsc_n1 : colScan q (n + 1) = colStep (colScan q t) (x (phpVar n ⟨t, ht_lt⟩ ⟨q, hq_lt⟩)) := by
            conv_lhs => rw [← hten]
            exact hsc_step
          have hsc_0 : colScan (q + 1) 0 = (false, false) := rfl
          have hcb1 := hbad_succ q
          have hten_t : (t = n) ↔ True := iff_true_intro hten
          cases hcb : colsAnyBad q <;> cases h1 : (colScan q t).1 <;> cases h2 : (colScan q t).2 <;>
            cases hx : x (phpVar n ⟨t, ht_lt⟩ ⟨q, hq_lt⟩) <;>
            by_cases hqj : q < j <;> by_cases hq1j : q + 1 < j <;>
            first
            | omega
            | simp [injColsDFAStep, injExp, hq_def, ht_def, hdiv1, hmod1, hcb1, hcb, h1, h2, hx,
                hqj, hq1j, hten_t, hsc_n1, hsc_0, colStep]
        · have hdiv1 : (m + 1) / (n + 1) = q := by
            rw [← hm_eq, Nat.add_assoc, Nat.mul_comm q (n + 1), Nat.mul_add_div (Nat.succ_pos n),
              Nat.div_eq_of_lt (by omega : t + 1 < n + 1), Nat.add_zero]
          have hmod1 : (m + 1) % (n + 1) = t + 1 := by
            rw [← hm_eq, Nat.add_assoc, Nat.mul_comm q (n + 1), Nat.mul_add_mod,
              Nat.mod_eq_of_lt (by omega : t + 1 < n + 1)]
          have hten_f : (t = n) ↔ False := iff_false_intro hten
          cases hcb : colsAnyBad q <;> cases h1 : (colScan q t).1 <;> cases h2 : (colScan q t).2 <;>
            cases hx : x (phpVar n ⟨t, ht_lt⟩ ⟨q, hq_lt⟩) <;>
            by_cases hqj : q < j <;>
            simp [injColsDFAStep, injExp, hq_def, ht_def, hdiv1, hmod1, hsc_step, hcb, h1, h2, hx,
              hqj, hten_f, colStep]
  have hfin := hinv N (Nat.le_refl N)
  rw [show (List.finRange N).take N = List.finRange N from List.take_of_length_le (by simp)] at hfin
  rw [hfin]
  have hdivN : N / (n + 1) = n := by dsimp [N]; rw [Nat.mul_div_right _ (Nat.succ_pos n)]
  have hnot_lt : ¬ (n < j) := by omega
  have heval_N : injExp N = if colsAnyBad n then ⟨2, by decide⟩ else ⟨0, by decide⟩ := by
    dsimp only [injExp]; rw [hdivN]; simp only [hnot_lt, ↓reduceIte, Bool.or_false]; rfl
  rw [heval_N]
  have hscan_spec : ∀ (col : Fin n) (lim : Nat) (hlim : lim ≤ n + 1),
      ((colScan col.val lim).1 = true ↔
        ∃ r : Nat, r < lim ∧ ∃ hr : r < n + 1, x (phpVar n ⟨r, hr⟩ col) = true) ∧
      ((colScan col.val lim).2 = false ↔
        ∀ i₁ i₂ : Nat, i₁ < i₂ → i₂ < lim → ∀ (hi₁ : i₁ < n + 1) (hi₂ : i₂ < n + 1),
          !(x (phpVar n ⟨i₁, hi₁⟩ col) && x (phpVar n ⟨i₂, hi₂⟩ col)) = true) := by
    intro col lim
    induction lim with
    | zero =>
        intro _
        constructor
        · constructor
          · intro h; cases h
          · rintro ⟨_, hr, _⟩; exact absurd hr (Nat.not_lt_zero _)
        · constructor
          · intro _ _ _ _ h0; exact absurd h0 (Nat.not_lt_zero _)
          · intro _; rfl
    | succ lim ih =>
        intro hlim
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        have hstep := hscan_succ col.val lim col.isLt (by omega)
        rw [hstep]; dsimp only [colStep]
        constructor
        · constructor
          · intro h
            rcases Bool.or_eq_true_iff.mp h with h1 | hx
            · obtain ⟨r, hr, hr', hxr⟩ := ih1.mp h1
              exact ⟨r, Nat.lt_succ_of_lt hr, hr', hxr⟩
            · exact ⟨lim, Nat.lt_succ_self lim, by omega, hx⟩
          · rintro ⟨r, hr, hr', hxr⟩
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with hlt | rfl
            · exact Bool.or_eq_true_iff.mpr (Or.inl (ih1.mpr ⟨r, hlt, hr', hxr⟩))
            · rw [hxr]; exact Bool.or_true _
        · constructor
          · intro hbad i₁ i₂ h12 h2 hi₁ hi₂
            have h2b : (colScan col.val lim).2 = false := by
              cases h : (colScan col.val lim).2 <;> simp_all
            have h1x : ((colScan col.val lim).1 && x (phpVar n ⟨lim, by omega⟩ col)) = false := by
              rw [h2b, Bool.false_or] at hbad; exact hbad
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with h2' | hi2eq
            · exact ih2.mp h2b i₁ i₂ h12 h2' hi₁ hi₂
            · have hi2f : (⟨i₂, hi₂⟩ : Fin (n + 1)) = ⟨lim, by omega⟩ := Fin.ext hi2eq
              rw [hi2f]
              cases h1x' : x (phpVar n ⟨i₁, hi₁⟩ col) with
              | false => simp
              | true =>
                  have hc1 : (colScan col.val lim).1 = true := ih1.mpr ⟨i₁, by omega, hi₁, h1x'⟩
                  rw [hc1, Bool.true_and] at h1x
                  rw [h1x]; simp
          · intro hall
            have h2f : (colScan col.val lim).2 = false :=
              ih2.mpr fun i₁ i₂ h12 h2 => hall i₁ i₂ h12 (Nat.lt_succ_of_lt h2)
            rw [h2f, Bool.false_or]
            by_cases hc1 : (colScan col.val lim).1 = true
            · obtain ⟨r, hr, hr', hxr⟩ := ih1.mp hc1
              have hp := hall r lim hr (Nat.lt_succ_self lim) hr' (by omega)
              rw [hxr, Bool.true_and] at hp
              have hxf : x (phpVar n ⟨lim, by omega⟩ col) = false := by
                cases hv : x (phpVar n ⟨lim, by omega⟩ col) <;> simp_all
              rw [hc1, hxf]; rfl
            · have hc1f : (colScan col.val lim).1 = false := Bool.eq_false_iff.mpr hc1
              rw [hc1f]; rfl
  have heq_bad : (!colsAnyBad n) =
      ((List.finRange n).take j).all (fun col => (List.finRange (n + 1)).all fun i₁ =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
          (phpInjectivityClause n i₁ i₂ col).eval x) := by
    dsimp only [colsAnyBad]; simp only [Nat.min_eq_right hj]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, List.all_eq_true,
      List.mem_filter, decide_eq_true_eq, List.mem_finRange, true_and, phpInjectivityClause,
      Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, beq_false]
    constructor
    · intro hall col hcol i₁ _ i₂ h12
      have hcol_lt : col.val < j := by
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hcol
        have h1 : idx < j := by rw [List.length_take, List.length_finRange] at hidx; exact (Nat.lt_min.mp hidx).1
        rw [List.getElem_take, List.getElem_finRange] at hget; subst hget; exact h1
      have h2f := (hscan_spec col (n + 1) (le_refl _)).2.mp (Bool.eq_false_iff.mpr (hall col.val hcol_lt))
        i₁.val i₂.val h12 i₂.isLt i₁.isLt i₂.isLt
      cases h1 : x (phpVar n i₁ col) <;> cases h2 : x (phpVar n i₂ col) <;>
        simp only [h1, h2, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false] at h2f ⊢ <;>
        exact h2f
    · intro hall c hc
      have hcn : c < n := by omega
      have hmem : (⟨c, hcn⟩ : Fin n) ∈ (List.finRange n).take j := by
        rw [List.mem_iff_getElem]
        exact ⟨c, by rw [List.length_take, List.length_finRange]; exact Nat.lt_min.mpr ⟨hc, hcn⟩, by simp⟩
      intro htr
      have h2f := (hscan_spec ⟨c, hcn⟩ (n + 1) (le_refl _)).2.mpr fun i₁ i₂ h12 h2 hi₁ hi₂ => by
        have he := hall ⟨c, hcn⟩ hmem ⟨i₁, hi₁⟩ trivial ⟨i₂, hi₂⟩ h12
        cases h1 : x (phpVar n ⟨i₁, hi₁⟩ ⟨c, hcn⟩) <;> cases h2' : x (phpVar n ⟨i₂, hi₂⟩ ⟨c, hcn⟩) <;>
          simp only [h1, h2', Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false] at he ⊢ <;>
          exact he
      rw [h2f] at htr; cases htr
  rw [← heq_bad]
  cases colsAnyBad n <;> rfl

private def injPartialDFAStep (n j boundB boundA : Nat) (lvl : Fin ((n + 1) * n))
    (st : Fin 4) (b : Bool) : Fin 4 :=
  let col := lvl.val / (n + 1)
  let row := lvl.val % (n + 1)
  if st.val == 3 then ⟨3, by decide⟩
  else if col = j then
    if row < boundA then
      if b then (if st.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩) else st
    else if row < boundB then
      if b then (if st.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else st
    else if row = boundB then
      if b && (st.val == 1) then ⟨3, by decide⟩ else ⟨0, by decide⟩
    else ⟨0, by decide⟩
  else st

private def injPartialOBDD (n j boundB boundA : Nat) (hn : 0 < n) : OBDD ((n + 1) * n) :=
  dfaToOBDD (piHole n hn) 4 (by decide) ⟨0, by decide⟩ (fun st => decide (st.val < 3))
    (injPartialDFAStep n j boundB boundA)

private def partialColProp {n : Nat} (x : Assignment ((n + 1) * n)) (j : Fin n)
    (boundB boundA : Nat) : Prop :=
  (∀ a b : Nat, a < b → b < boundB → ∀ (ha : a < n + 1) (hb : b < n + 1),
    !(x (phpVar n ⟨a, ha⟩ j) && x (phpVar n ⟨b, hb⟩ j)) = true) ∧
  ∀ a : Nat, a < boundA → ∀ (ha : a < n + 1) (hb : boundB < n + 1),
    !(x (phpVar n ⟨a, ha⟩ j) && x (phpVar n ⟨boundB, hb⟩ j)) = true

private theorem injPartialOBDD_spec (n : Nat) (hn : 0 < n) (j : Fin n) (boundB boundA : Nat)
    (hAB : boundA ≤ boundB) (hB : boundB ≤ n) :
    (injPartialOBDD n j boundB boundA hn).size = ((n + 1) * n + 1) * 4 ∧
    WellOrderedOBDD (piHole n hn) (injPartialOBDD n j boundB boundA hn) = true ∧
    ∀ x : Assignment ((n + 1) * n),
      evalOBDD (injPartialOBDD n j boundB boundA hn) x = true ↔ partialColProp x j boundB boundA := by
  refine ⟨dfaToOBDD_size _ 4 (by decide) _ _ _, wellOrdered_dfaToOBDD _ 4 (by decide) _ _ _, fun x => ?_⟩
  dsimp only [injPartialOBDD]; rw [evalOBDD_dfaToOBDD]
  let N := (n + 1) * n
  let pStep (r : Nat) (st : Fin 4) (b : Bool) : Fin 4 :=
    if st.val == 3 then ⟨3, by decide⟩
    else if r < boundA then
      if b then (if st.val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩) else st
    else if r < boundB then
      if b then (if st.val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩) else st
    else if r = boundB then
      if b && (st.val == 1) then ⟨3, by decide⟩ else ⟨0, by decide⟩
    else ⟨0, by decide⟩
  let partScan (lim : Nat) : Fin 4 :=
    (List.range lim).foldl (fun st r =>
      pStep r st (if hr : r < n + 1 then x (phpVar n ⟨r, hr⟩ j) else false)) ⟨0, by decide⟩
  let partExp (m : Nat) : Fin 4 :=
    let q := m / (n + 1); let t := m % (n + 1)
    if q < j.val then ⟨0, by decide⟩
    else if q = j.val then partScan t
    else if (partScan (n + 1)).val == 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩
  have hps_succ : ∀ (t : Nat) (ht : t < n + 1),
      partScan (t + 1) = pStep t (partScan t) (x (phpVar n ⟨t, ht⟩ j)) := by
    intro t ht; dsimp only [partScan]
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp [ht]
  have hinv : ∀ m : Nat, m ≤ N →
      ((List.finRange N).take m).foldl
        (fun st lvl => injPartialDFAStep n j.val boundB boundA lvl st (x (piHole n hn lvl)))
        ⟨0, by decide⟩ = partExp m := by
    intro m; induction m with
    | zero =>
        intro _; dsimp only [partExp, partScan]
        by_cases hj0 : 0 < j.val
        · simp [hj0]
        · have hjz : j.val = 0 := by omega
          simp [hj0, hjz]
    | succ m ih =>
        intro hmN
        have hm_lt : m < N := by omega
        have ih' := ih (Nat.le_of_lt hm_lt)
        rw [foldl_finRange_take_succ _ _ m hm_lt, ih']
        let q := m / (n + 1); let t := m % (n + 1)
        have ht_lt : t < n + 1 := Nat.mod_lt m (Nat.succ_pos n)
        have hq_lt : q < n := div_lt_succ_of_lt_mul hn hm_lt
        have hm_eq : q * (n + 1) + t = m := by dsimp only [q, t]; rw [Nat.mul_comm, Nat.div_add_mod]
        have hpi : piHole n hn ⟨m, hm_lt⟩ = phpVar n ⟨t, ht_lt⟩ ⟨q, hq_lt⟩ := by
          have := piHole_apply n hn ⟨t, ht_lt⟩ ⟨q, hq_lt⟩ (hm_eq ▸ hm_lt)
          simpa [hm_eq] using this
        rw [hpi]
        let q1 := (m + 1) / (n + 1); let t1 := (m + 1) % (n + 1)
        have hstep_div : (t = n → q1 = q + 1 ∧ t1 = 0) ∧ (t ≠ n → q1 = q ∧ t1 = t + 1) := by
          constructor
          · intro htn; have h1 : m + 1 = (q + 1) * (n + 1) := by rw [Nat.succ_mul]; omega
            exact ⟨by dsimp [q1]; rw [h1, Nat.mul_div_left _ (Nat.succ_pos n)],
              by dsimp [t1]; rw [h1, Nat.mul_mod_left]⟩
          · intro htn
            exact ⟨by dsimp [q1]; rw [← hm_eq, Nat.add_assoc, Nat.mul_comm q (n + 1),
                Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt (by omega), Nat.add_zero],
              by dsimp [t1]; rw [← hm_eq, Nat.add_assoc, Nat.mul_comm q (n + 1),
                Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]⟩
        have hq_def : m / (n + 1) = q := rfl
        have ht_def : m % (n + 1) = t := rfl
        have hq1_def : (m + 1) / (n + 1) = q1 := rfl
        have ht1_def : (m + 1) % (n + 1) = t1 := rfl
        by_cases hqj : q = j.val
        · have hj_eq : (⟨q, hq_lt⟩ : Fin n) = j := Fin.ext hqj
          rw [hj_eq]
          have hnot_lt : ¬ (q < j.val) := by omega
          have hji : ¬ (j.val < j.val) := Nat.lt_irrefl _
          have hpm : partExp m = partScan t := by
            dsimp only [partExp]; simp only [hq_def, ht_def, hqj, hji, ↓reduceIte]
          rw [hpm]
          have hp_st := hps_succ t ht_lt
          have hmatch : injPartialDFAStep n j.val boundB boundA ⟨m, hm_lt⟩ (partScan t)
              (x (phpVar n ⟨t, ht_lt⟩ j)) = partScan (t + 1) := by
            dsimp only [injPartialDFAStep]
            rw [hp_st]; dsimp only [pStep]
            simp only [hq_def, ht_def, hqj, ↓reduceIte]
          rw [hmatch]
          by_cases htn : t = n
          · obtain ⟨hq1, ht1⟩ := hstep_div.1 htn
            have hq1_nlt : ¬ (q1 < j.val) := by omega
            have hq1_ne : q1 ≠ j.val := by omega
            have hfin_eq : partScan (n + 1) =
                if (partScan (n + 1)).val == 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩ := by
              have hs1 := hps_succ n (Nat.lt_succ_self n)
              rw [hs1]; dsimp only [pStep]
              have hna : ¬ (n < boundA) := by omega
              have hnb : ¬ (n < boundB) := by omega
              simp only [hna, hnb, ↓reduceIte]
              by_cases h3 : (partScan n).val == 3
              · simp only [h3, ↓reduceIte]; rfl
              · simp only [h3, Bool.false_eq_true, ↓reduceIte]
                split_ifs <;> first
                  | rfl
                  | (rename_i hbad; first | exact absurd rfl hbad | exact absurd hbad (by decide))
            have hp_next : partExp (m + 1) =
                if (partScan (n + 1)).val == 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩ := by
              dsimp only [partExp]; simp only [hq1_def, ht1_def, hq1_nlt, hq1_ne, ↓reduceIte]
            rw [hp_next]; conv_lhs => rw [htn, hfin_eq]
          · obtain ⟨hq1, ht1⟩ := hstep_div.2 htn
            have hp_next : partExp (m + 1) = partScan (t + 1) := by
              dsimp only [partExp]
              simp only [hq1_def, ht1_def, hq1, ht1, hqj, hji, ↓reduceIte]
            rw [hp_next]
        · by_cases hlt_j : q < j.val
          · have hpm : partExp m = ⟨0, by decide⟩ := by
              dsimp only [partExp]; simp only [hq_def, hlt_j, ↓reduceIte]
            rw [hpm]
            dsimp only [injPartialDFAStep]
            simp only [hq_def, hqj, ↓reduceIte]
            by_cases htn : t = n
            · obtain ⟨hq1, ht1⟩ := hstep_div.1 htn
              by_cases hq1j : q + 1 < j.val
              · have hq1' : q1 < j.val := by rw [hq1]; exact hq1j
                have hp_next : partExp (m + 1) = ⟨0, by decide⟩ := by
                  dsimp only [partExp]; simp only [hq1_def, hq1', ↓reduceIte]
                rw [hp_next]; simp [Nat.lt_irrefl]
              · have hq1_eq : q1 = j.val := by omega
                have hq1_nlt : ¬ (q1 < j.val) := by omega
                have hji : ¬ (j.val < j.val) := Nat.lt_irrefl _
                have hp0 : partScan 0 = ⟨0, by decide⟩ := rfl
                have hp_next : partExp (m + 1) = ⟨0, by decide⟩ := by
                  dsimp only [partExp]
                  simp only [hq1_def, ht1_def, hq1_eq, hji, ↓reduceIte, ht1, hp0]
                rw [hp_next]; simp [Nat.lt_irrefl]
            · obtain ⟨hq1, ht1⟩ := hstep_div.2 htn
              have hq1_lt : q1 < j.val := by rw [hq1]; exact hlt_j
              have hp_next : partExp (m + 1) = ⟨0, by decide⟩ := by
                dsimp only [partExp]; simp only [hq1_def, hq1_lt, ↓reduceIte]
              rw [hp_next]; simp [Nat.lt_irrefl]
          · have hgt_j : j.val < q := by omega
            have hpm : partExp m = if (partScan (n + 1)).val == 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩ := by
              dsimp only [partExp]; simp only [hq_def, hlt_j, hqj, ↓reduceIte]
            have hno_q1 : ¬ (q1 < j.val) ∧ q1 ≠ j.val := by
              by_cases htn : t = n
              · obtain ⟨hq1, _⟩ := hstep_div.1 htn; rw [hq1]; exact ⟨by omega, by omega⟩
              · obtain ⟨hq1, _⟩ := hstep_div.2 htn; rw [hq1]; exact ⟨by omega, by omega⟩
            have hp_next : partExp (m + 1) =
                if (partScan (n + 1)).val == 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩ := by
              dsimp only [partExp]; simp only [hq1_def, hno_q1.1, hno_q1.2, ↓reduceIte]
            rw [hpm, hp_next]; dsimp only [injPartialDFAStep]
            simp only [hq_def, hqj, ↓reduceIte]
            cases hb3 : (partScan (n + 1)).val == 3 <;> simp [hb3]
  have hfin := hinv N (Nat.le_refl N)
  rw [show (List.finRange N).take N = List.finRange N from List.take_of_length_le (by simp)] at hfin
  rw [hfin]
  have hdivN : N / (n + 1) = n := by dsimp [N]; rw [Nat.mul_div_right _ (Nat.succ_pos n)]
  have hnot_lt : ¬ (n < j.val) := by omega
  have hne_n : n ≠ j.val := by omega
  have hpart_N : partExp N = if (partScan (n + 1)).val == 3 then ⟨3, by decide⟩ else ⟨0, by decide⟩ := by
    dsimp only [partExp]; rw [hdivN]; simp only [hnot_lt, hne_n, ↓reduceIte]
  rw [hpart_N]
  let NoTwo (k : Nat) : Prop :=
    ∀ a b : Nat, a < b → b < k → ∀ (ha : a < n + 1) (hb : b < n + 1),
      !(x (phpVar n ⟨a, ha⟩ j) && x (phpVar n ⟨b, hb⟩ j)) = true
  let HitA (k : Nat) : Prop :=
    ∃ a : Nat, a < min k boundA ∧ ∃ ha : a < n + 1, x (phpVar n ⟨a, ha⟩ j) = true
  let HitB (k : Nat) : Prop :=
    ∃ a : Nat, boundA ≤ a ∧ a < k ∧ ∃ ha : a < n + 1, x (phpVar n ⟨a, ha⟩ j) = true
  have hpart_spec : ∀ lim : Nat, lim ≤ n + 1 →
      ((lim ≤ boundB →
        ((partScan lim).val == 3 ↔ ¬ NoTwo lim) ∧
        ((partScan lim).val == 1 ↔ NoTwo lim ∧ HitA lim) ∧
        ((partScan lim).val == 2 ↔ NoTwo lim ∧ ¬ HitA lim ∧ HitB lim)) ∧
       (boundB < lim → ((partScan lim).val == 3 ↔ ¬ partialColProp x j boundB boundA))) := by
    intro lim
    induction lim with
    | zero =>
        intro _
        constructor
        · intro _
          have hp0 : partScan 0 = ⟨0, by decide⟩ := rfl
          rw [hp0]
          refine ⟨⟨fun h => absurd h (by decide),
              fun hnN => absurd (fun _ _ _ h0 => absurd h0 (Nat.not_lt_zero _)) hnN⟩,
            ⟨fun h => absurd h (by decide),
              fun ⟨_, ⟨a, ha0, _⟩⟩ => absurd (Nat.lt_of_lt_of_le ha0 (Nat.zero_min _).le) (Nat.not_lt_zero a)⟩,
            ⟨fun h => absurd h (by decide),
              fun ⟨_, _, ⟨_, _, h0, _⟩⟩ => absurd h0 (Nat.not_lt_zero _)⟩⟩
        · intro h; exact absurd h (Nat.not_lt_zero _)
    | succ lim ih =>
        intro hlim
        obtain ⟨ih_le, ih_gt⟩ := ih (by omega)
        rw [hps_succ lim (by omega)]; dsimp only [pStep]
        have hNT_drop : NoTwo (lim + 1) → NoTwo lim :=
          fun h a b hab hb ha hb' => h a b hab (Nat.lt_succ_of_lt hb) ha hb'
        have hNT_ext_false : x (phpVar n ⟨lim, by omega⟩ j) = false → NoTwo lim → NoTwo (lim + 1) := by
          intro hf hN a b hab hb1 ha hb
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb1) with hlt | heq
          · exact hN a b hab hlt ha hb
          · have hb_eq : (⟨b, hb⟩ : Fin (n + 1)) = ⟨lim, by omega⟩ := Fin.ext heq
            rw [hb_eq, hf, Bool.and_false]; rfl
        have hNT_ext_none : x (phpVar n ⟨lim, by omega⟩ j) = true → NoTwo lim →
            ¬ HitA lim → ¬ HitB lim → NoTwo (lim + 1) := by
          intro _ hN hnoA hnoB a b hab hb1 ha hb
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb1) with hlt | heq
          · exact hN a b hab hlt ha hb
          · have hb_eq : (⟨b, hb⟩ : Fin (n + 1)) = ⟨lim, by omega⟩ := Fin.ext heq
            have ha_f : x (phpVar n ⟨a, ha⟩ j) = false := Bool.eq_false_iff.mpr fun htr => by
              by_cases haA : a < boundA
              · exact hnoA ⟨a, by omega, ha, htr⟩
              · exact hnoB ⟨a, by omega, by omega, ha, htr⟩
            rw [hb_eq, ha_f, Bool.false_and]; rfl
        have hNT_fail_A : x (phpVar n ⟨lim, by omega⟩ j) = true → HitA lim → ¬ NoTwo (lim + 1) := by
          rintro hxl ⟨a, ha_lt, ha, hxa⟩ hN
          have hh := hN a lim (by omega) (Nat.lt_succ_self lim) ha (by omega)
          rw [hxa, hxl] at hh; cases hh
        have hNT_fail_B : x (phpVar n ⟨lim, by omega⟩ j) = true → HitB lim → ¬ NoTwo (lim + 1) := by
          rintro hxl ⟨a, _, ha_lt, ha, hxa⟩ hN
          have hh := hN a lim ha_lt (Nat.lt_succ_self lim) ha (by omega)
          rw [hxa, hxl] at hh; cases hh
        have iff_T : ∀ {P : Prop}, P → (True ↔ P) := fun hp => ⟨fun _ => hp, fun _ => trivial⟩
        have iff_F_not : ∀ {P : Prop}, P → (False ↔ ¬ P) := fun hp => ⟨fun h => h.elim, fun hnp => hnp hp⟩
        have iff_F_elim : ∀ {P : Prop}, (¬ P) → (False ↔ P) := fun hnp => ⟨fun h => h.elim, fun hp => hnp hp⟩
        have iff_T_not : ∀ {P : Prop}, (¬ P) → (True ↔ ¬ P) := fun hnp => ⟨fun _ => hnp, fun _ => trivial⟩
        constructor
        · intro hle1
          obtain ⟨ih3, ih1, ih2⟩ := ih_le (by omega)
          rcases hscan : partScan lim with ⟨v, hv⟩
          have hv3 : ¬ NoTwo lim ↔ v = 3 := by
            rw [hscan] at ih3; simp only [beq_iff_eq] at ih3; exact ih3.symm
          have hv1 : (NoTwo lim ∧ HitA lim) ↔ v = 1 := by
            rw [hscan] at ih1; simp only [beq_iff_eq] at ih1; exact ih1.symm
          have hv2 : (NoTwo lim ∧ ¬ HitA lim ∧ HitB lim) ↔ v = 2 := by
            rw [hscan] at ih2; simp only [beq_iff_eq] at ih2; exact ih2.symm
          by_cases hlimA : lim < boundA
          · simp only [hlimA, ↓reduceIte]
            have hA_iff_f : x (phpVar n ⟨lim, by omega⟩ j) = false → (HitA (lim + 1) ↔ HitA lim) := by
              intro hxf; constructor
              · rintro ⟨a, ha1, ha, hxa⟩
                rcases Nat.lt_or_eq_of_le (by omega : a ≤ lim) with hlt | heq
                · exact ⟨a, by omega, ha, hxa⟩
                · have ha_eq : (⟨a, ha⟩ : Fin (n + 1)) = ⟨lim, by omega⟩ := Fin.ext heq
                  rw [ha_eq, hxf] at hxa; cases hxa
              · rintro ⟨a, ha0, ha, hxa⟩; exact ⟨a, by omega, ha, hxa⟩
            have hnoB0 : ¬ HitB lim := fun ⟨a, ha1, hal, _⟩ => by omega
            have hnoB1 : ¬ HitB (lim + 1) := fun ⟨a, ha1, hal, _⟩ => by omega
            cases hx : x (phpVar n ⟨lim, by omega⟩ j)
            · interval_cases v
              · have hN : NoTwo lim := Classical.byContradiction fun h => by have := hv3.mp h; omega
                have hA : ¬ HitA lim := fun h => by have := hv1.mp ⟨hN, h⟩; omega
                simp only [Fin.val_zero, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, hx, Bool.false_eq_true]
                exact ⟨iff_F_not (hNT_ext_false hx hN),
                  iff_F_elim (fun ⟨_, ha1⟩ => hA ((hA_iff_f hx).mp ha1)),
                  iff_F_elim (fun ⟨_, _, hb1⟩ => hnoB1 hb1)⟩
              · obtain ⟨hN, hA⟩ := hv1.mpr rfl
                simp only [Fin.val_one, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hx]
                exact ⟨iff_F_not (hNT_ext_false hx hN),
                  iff_T ⟨hNT_ext_false hx hN, (hA_iff_f hx).mpr hA⟩,
                  iff_F_elim (fun ⟨_, _, hb1⟩ => hnoB1 hb1)⟩
              · obtain ⟨_, _, hb0⟩ := hv2.mpr rfl; exact False.elim (hnoB0 hb0)
              · have hnN : ¬ NoTwo lim := hv3.mpr rfl
                simp only [Fin.val_mk, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact ⟨iff_T_not (fun hN => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN))⟩
            · interval_cases v
              · have hN : NoTwo lim := Classical.byContradiction fun h => by have := hv3.mp h; omega
                have hA : ¬ HitA lim := fun h => by have := hv1.mp ⟨hN, h⟩; omega
                simp only [Fin.val_zero, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
                have hA1 : HitA (lim + 1) := ⟨lim, by omega, by omega, hx⟩
                exact ⟨iff_F_not (hNT_ext_none hx hN hA hnoB0),
                  iff_T ⟨hNT_ext_none hx hN hA hnoB0, hA1⟩,
                  iff_F_elim (fun ⟨_, hnA1, _⟩ => hnA1 hA1)⟩
              · obtain ⟨_, hA⟩ := hv1.mpr rfl
                have hnf := hNT_fail_A hx hA
                simp only [Fin.val_one, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx]
                exact ⟨iff_T_not hnf,
                  iff_F_elim (fun ⟨hN, _⟩ => hnf hN),
                  iff_F_elim (fun ⟨hN, _⟩ => hnf hN)⟩
              · obtain ⟨_, _, hb0⟩ := hv2.mpr rfl; exact False.elim (hnoB0 hb0)
              · have hnN : ¬ NoTwo lim := hv3.mpr rfl
                simp only [Fin.val_mk, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact ⟨iff_T_not (fun hN => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN))⟩
          · have hlimB : lim < boundB := by omega
            have hnot_A : ¬ (lim < boundA) := hlimA
            simp only [hnot_A, hlimB, ↓reduceIte]
            have hA_eq : HitA (lim + 1) ↔ HitA lim := by
              have hm0 : min lim boundA = boundA := Nat.min_eq_right (by omega)
              have hm1 : min (lim + 1) boundA = boundA := Nat.min_eq_right (by omega)
              dsimp only [HitA]; rw [hm0, hm1]
            have hB_iff_f : x (phpVar n ⟨lim, by omega⟩ j) = false → (HitB (lim + 1) ↔ HitB lim) := by
              intro hxf; constructor
              · rintro ⟨a, hAa, hal1, ha, hxa⟩
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hal1) with hlt | heq
                · exact ⟨a, hAa, hlt, ha, hxa⟩
                · have ha_eq : (⟨a, ha⟩ : Fin (n + 1)) = ⟨lim, by omega⟩ := Fin.ext heq
                  rw [ha_eq, hxf] at hxa; cases hxa
              · rintro ⟨a, hAa, hal, ha, hxa⟩; exact ⟨a, hAa, Nat.lt_succ_of_lt hal, ha, hxa⟩
            cases hx : x (phpVar n ⟨lim, by omega⟩ j)
            · interval_cases v
              · have hN : NoTwo lim := Classical.byContradiction fun h => by have := hv3.mp h; omega
                have hA : ¬ HitA lim := fun h => by have := hv1.mp ⟨hN, h⟩; omega
                have hB : ¬ HitB lim := fun h => by have := hv2.mp ⟨hN, hA, h⟩; omega
                simp only [Fin.val_zero, beq_self_eq_true, Nat.reduceBEq, ↓reduceIte, hx, Bool.false_eq_true]
                exact ⟨iff_F_not (hNT_ext_false hx hN),
                  iff_F_elim (fun ⟨_, hA1⟩ => hA (hA_eq.mp hA1)),
                  iff_F_elim (fun ⟨_, _, hB1⟩ => hB ((hB_iff_f hx).mp hB1))⟩
              · obtain ⟨hN, hA⟩ := hv1.mpr rfl
                simp only [Fin.val_one, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hx]
                exact ⟨iff_F_not (hNT_ext_false hx hN),
                  iff_T ⟨hNT_ext_false hx hN, hA_eq.mpr hA⟩,
                  iff_F_elim (fun ⟨_, hnA1, _⟩ => hnA1 (hA_eq.mpr hA))⟩
              · obtain ⟨hN, hnA, hB⟩ := hv2.mpr rfl
                simp only [Fin.val_two, Nat.reduceBEq, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, hx]
                exact ⟨iff_F_not (hNT_ext_false hx hN),
                  iff_F_elim (fun ⟨_, hA1⟩ => hnA (hA_eq.mp hA1)),
                  iff_T ⟨hNT_ext_false hx hN, fun hA1 => hnA (hA_eq.mp hA1), (hB_iff_f hx).mpr hB⟩⟩
              · have hnN : ¬ NoTwo lim := hv3.mpr rfl
                simp only [Fin.val_mk, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact ⟨iff_T_not (fun hN => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN))⟩
            · interval_cases v
              · have hN : NoTwo lim := Classical.byContradiction fun h => by have := hv3.mp h; omega
                have hA : ¬ HitA lim := fun h => by have := hv1.mp ⟨hN, h⟩; omega
                have hB : ¬ HitB lim := fun h => by have := hv2.mp ⟨hN, hA, h⟩; omega
                simp only [Fin.val_zero, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, hx]
                exact ⟨iff_F_not (hNT_ext_none hx hN hA hB),
                  iff_F_elim (fun ⟨_, hA1⟩ => hA (hA_eq.mp hA1)),
                  iff_T ⟨hNT_ext_none hx hN hA hB, fun hA1 => hA (hA_eq.mp hA1),
                    ⟨lim, by omega, Nat.lt_succ_self lim, by omega, hx⟩⟩⟩
              · obtain ⟨_, hA⟩ := hv1.mpr rfl; have hnf := hNT_fail_A hx hA
                simp only [Fin.val_one, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx]
                exact ⟨iff_T_not hnf,
                  iff_F_elim (fun ⟨hN, _⟩ => hnf hN),
                  iff_F_elim (fun ⟨hN, _⟩ => hnf hN)⟩
              · obtain ⟨_, _, hB⟩ := hv2.mpr rfl; have hnf := hNT_fail_B hx hB
                simp only [Fin.val_two, Fin.val_mk, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true,
                  ↓reduceIte, hx]
                exact ⟨iff_T_not hnf,
                  iff_F_elim (fun ⟨hN, _⟩ => hnf hN),
                  iff_F_elim (fun ⟨hN, _⟩ => hnf hN)⟩
              · have hnN : ¬ NoTwo lim := hv3.mpr rfl
                simp only [Fin.val_mk, beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact ⟨iff_T_not (fun hN => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN)),
                  iff_F_elim (fun ⟨hN, _⟩ => hnN (hNT_drop hN))⟩
        · intro hgt1
          by_cases hltB : boundB < lim
          · have hna : ¬ (lim < boundA) := by omega
            have hnb : ¬ (lim < boundB) := by omega
            have hne : lim ≠ boundB := by omega
            simp only [hna, hnb, hne, ↓reduceIte]
            have h3 := ih_gt hltB
            rcases hscan : partScan lim with ⟨v, hv⟩; rw [hscan] at h3
            interval_cases v <;> simp_all
          · have hlim_eq : lim = boundB := by omega
            have hstepB : (if (partScan lim).val == 3 then ⟨3, by decide⟩
                else if lim < boundA then if x (phpVar n ⟨lim, by omega⟩ j) then
                  if (partScan lim).val == 0 then ⟨1, by decide⟩ else ⟨3, by decide⟩ else partScan lim
                else if lim < boundB then if x (phpVar n ⟨lim, by omega⟩ j) then
                  if (partScan lim).val == 0 then ⟨2, by decide⟩ else ⟨3, by decide⟩ else partScan lim
                else if lim = boundB then if x (phpVar n ⟨lim, by omega⟩ j) && ((partScan lim).val == 1) then
                  ⟨3, by decide⟩ else ⟨0, by decide⟩ else ⟨0, by decide⟩) =
                if (partScan boundB).val == 3 then ⟨3, by decide⟩
                else if x (phpVar n ⟨boundB, by omega⟩ j) && ((partScan boundB).val == 1) then
                  ⟨3, by decide⟩ else ⟨0, by decide⟩ := by
              have hna : ¬ (boundB < boundA) := by omega
              have hnb : ¬ (boundB < boundB) := Nat.lt_irrefl _
              have hsc : partScan lim = partScan boundB := congrArg partScan hlim_eq
              have hx_eq : x (phpVar n ⟨lim, by omega⟩ j) = x (phpVar n ⟨boundB, by omega⟩ j) :=
                congrArg x (congrArg (fun r => phpVar n r j) (Fin.ext hlim_eq))
              simp only [hlim_eq, hna, hnb, ↓reduceIte]
            rw [hstepB]
            rw [hlim_eq] at ih_le
            obtain ⟨ih3, ih1, _⟩ := ih_le (le_refl _)
            have hmB : min boundB boundA = boundA := Nat.min_eq_right hAB
            dsimp only [HitA] at ih1
            rw [hmB] at ih1
            have hpart_iff : partialColProp x j boundB boundA ↔
                NoTwo boundB ∧ ¬ (x (phpVar n ⟨boundB, by omega⟩ j) = true ∧
                  ∃ a : Nat, a < boundA ∧ ∃ ha : a < n + 1, x (phpVar n ⟨a, ha⟩ j) = true) := by
              constructor
              · rintro ⟨h1, h2⟩
                refine ⟨h1, ?_⟩
                rintro ⟨hxB, ⟨a, haA, ha, hxa⟩⟩
                have hh := h2 a haA ha (by omega)
                rw [hxa, hxB] at hh; cases hh
              · rintro ⟨h1, h2⟩
                refine ⟨h1, fun a haA ha hb => ?_⟩
                cases hxB : x (phpVar n ⟨boundB, hb⟩ j)
                · rw [Bool.and_false]; rfl
                · have hxa_f : x (phpVar n ⟨a, ha⟩ j) = false :=
                    Bool.eq_false_iff.mpr fun hxa => h2 ⟨by simpa using hxB, ⟨a, haA, ha, hxa⟩⟩
                  rw [hxa_f, Bool.false_and]; rfl
            rw [hpart_iff]
            rcases hscan : partScan boundB with ⟨v, hv⟩
            have hv3 : ¬ NoTwo boundB ↔ v = 3 := by
              rw [hscan] at ih3; simp only [beq_iff_eq] at ih3; exact ih3.symm
            have hv1 : (NoTwo boundB ∧
                ∃ a : Nat, a < boundA ∧ ∃ ha : a < n + 1, x (phpVar n ⟨a, ha⟩ j) = true) ↔ v = 1 := by
              rw [hscan] at ih1; simp only [beq_iff_eq] at ih1; exact ih1.symm
            cases hx : x (phpVar n ⟨boundB, by omega⟩ j)
            · simp only [hx, Bool.false_and, ↓reduceIte]
              interval_cases v
              · have hN : NoTwo boundB := Classical.byContradiction fun h => by have := hv3.mp h; omega
                simp only [Fin.val_zero, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact iff_F_not ⟨hN, fun ⟨hf, _⟩ => by cases hf⟩
              · obtain ⟨hN, _⟩ := hv1.mpr rfl
                simp only [Fin.val_one, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact iff_F_not ⟨hN, fun ⟨hf, _⟩ => by cases hf⟩
              · have hN : NoTwo boundB := Classical.byContradiction fun h => by have := hv3.mp h; omega
                simp only [Fin.val_two, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact iff_F_not ⟨hN, fun ⟨hf, _⟩ => by cases hf⟩
              · have hnN : ¬ NoTwo boundB := hv3.mpr rfl
                simp only [Fin.val_mk, beq_self_eq_true, ↓reduceIte]
                exact iff_T_not fun ⟨hN, _⟩ => hnN hN
            · simp only [hx, Bool.true_and, ↓reduceIte]
              interval_cases v
              · have hN : NoTwo boundB := Classical.byContradiction fun h => by have := hv3.mp h; omega
                have hA : ¬ (∃ a : Nat, a < boundA ∧ ∃ ha : a < n + 1, x (phpVar n ⟨a, ha⟩ j) = true) :=
                  fun h => by have := hv1.mp ⟨hN, h⟩; omega
                simp only [Fin.val_zero, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact iff_F_not ⟨hN, fun ⟨_, ha⟩ => hA ha⟩
              · obtain ⟨_, hA⟩ := hv1.mpr rfl
                simp only [Fin.val_one, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                exact iff_T_not fun ⟨_, hno⟩ => hno ⟨trivial, hA⟩
              · have hN : NoTwo boundB := Classical.byContradiction fun h => by have := hv3.mp h; omega
                have hA : ¬ (∃ a : Nat, a < boundA ∧ ∃ ha : a < n + 1, x (phpVar n ⟨a, ha⟩ j) = true) :=
                  fun h => by have := hv1.mp ⟨hN, h⟩; omega
                simp only [Fin.val_two, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
                exact iff_F_not ⟨hN, fun ⟨_, ha⟩ => hA ha⟩
              · have hnN : ¬ NoTwo boundB := hv3.mpr rfl
                simp only [Fin.val_mk, beq_self_eq_true, ↓reduceIte]
                exact iff_T_not fun ⟨hN, _⟩ => hnN hN
  have hfin_eq :
      (decide ((if (partScan (n + 1)).val == 3 then (⟨3, by decide⟩ : Fin 4)
        else ⟨0, by decide⟩).val < 3) = true) ↔
      ¬ ((partScan (n + 1)).val == 3) := by
    cases h3 : (partScan (n + 1)).val == 3 <;> simp
  rw [hfin_eq, (hpart_spec (n + 1) (le_refl _)).2 (by omega)]
  exact not_not

private def oneNBPShiftStep {n : Nat} (off : Nat) : OneNBPConjStep n → OneNBPConjStep n
  | .axiomClause c N => .axiomClause c N
  | .conjEquiv i j N => .conjEquiv (off + i) (off + j) N

private theorem oneNBPShiftStep_prog {n : Nat} (off : Nat) (s : OneNBPConjStep n) :
    (oneNBPShiftStep off s).prog = s.prog := by
  cases s <;> rfl

private theorem oneNBPConjStepsValid_shift {n : Nat} {cnf : CNF n} (pref : List (OneNBP n)) :
    ∀ (ss : List (OneNBPConjStep n)) (acc : List (OneNBP n)),
      oneNBPConjStepsValid cnf acc ss →
      oneNBPConjStepsValid cnf (pref ++ acc) (ss.map (oneNBPShiftStep pref.length))
  | [], _, _ => trivial
  | s :: ss, acc, ⟨h1, hrest⟩ => by
      have hs : (oneNBPShiftStep pref.length s).Valid cnf (pref ++ acc) := by
        cases s with
        | axiomClause c N => exact h1
        | conjEquiv i j N =>
            obtain ⟨N₁, N₂, hi, hj, hwf, hev⟩ := h1
            let pa := pref ++ acc
            have hgi : pa[pref.length + i]? = some N₁ := by
              dsimp only [pa]
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hi
            have hgj : pa[pref.length + j]? = some N₂ := by
              dsimp only [pa]
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact hj
            exact ⟨N₁, N₂, hgi, hgj, hwf, hev⟩
      refine ⟨hs, ?_⟩
      simpa [oneNBPShiftStep_prog, List.append_assoc] using
        oneNBPConjStepsValid_shift pref ss (acc ++ [s.prog]) hrest

private theorem oneNBPShiftSteps_size {n : Nat} (off : Nat) (ss : List (OneNBPConjStep n)) :
    (ss.map (oneNBPShiftStep off)).foldl (fun acc s => acc + s.prog.size) 0 =
      ss.foldl (fun acc s => acc + s.prog.size) 0 := by
  rw [foldl_size_map]; congr 1; funext acc s; rw [oneNBPShiftStep_prog]

private def injPartialStepPair {n : Nat} (hn : 0 < n) (j : Fin n) (a b : Nat) (ha : a < b) (hb : b ≤ n)
    (len : Nat) : List (OBDDConjExactStep ((n + 1) * n)) :=
  let ord := piHole n hn
  let cl := phpInjectivityClause n ⟨a, by omega⟩ ⟨b, by omega⟩ j
  let D := injPartialOBDD n j b (a + 1) hn
  [.axiomClause cl (clauseOBDD ord cl), .conjEquiv (len - 1) len D]

private def injBuildColB {n : Nat} (hn : 0 < n) (j : Fin n) (b : Nat) (hb : b ≤ n) :
    Nat → Nat → List (OBDDConjExactStep ((n + 1) * n))
  | 0, _ => []
  | r + 1, len =>
      let a := b - (r + 1)
      if h : a < b then
        let st := injPartialStepPair hn j a b h hb len
        st ++ injBuildColB hn j b hb r (len + 2)
      else []

private theorem partialColProp_succ {n : Nat} (x : Assignment ((n + 1) * n)) (j : Fin n) (b : Nat) :
    partialColProp x j (b + 1) 0 ↔ partialColProp x j b b := by
  dsimp only [partialColProp]
  constructor
  · rintro ⟨h1, _⟩
    refine ⟨fun u v huv hvb hu hv => h1 u v huv (Nat.lt_succ_of_lt hvb) hu hv,
      fun u hub hu hb' => h1 u b hub (Nat.lt_succ_self b) hu hb'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun u v huv hvb1 hu hv => ?_, fun _ h0 => False.elim (Nat.not_lt_zero _ h0)⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hvb1) with hlt | rfl
    · exact h1 u v huv hlt hu hv
    · exact h2 u huv hu hv

private theorem partialColProp_one_one_iff {n : Nat} (x : Assignment ((n + 1) * n)) (hn : 0 < n)
    (j : Fin n) :
    partialColProp x j 1 1 ↔
      (phpInjectivityClause n ⟨0, by omega⟩ ⟨1, by omega⟩ j).eval x = true := by
  dsimp only [partialColProp, phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
    Bool.or_false, Lit.eval, beq_false]
  constructor
  · rintro ⟨_, h2⟩
    have h0 := h2 0 Nat.zero_lt_one (by omega) (by omega)
    cases h1 : x (phpVar n ⟨0, by omega⟩ j) <;> cases h2' : x (phpVar n ⟨1, by omega⟩ j) <;>
      simp_all
  · intro he
    refine ⟨fun u v huv hv1 => False.elim (by omega), fun u hu1 hu _ => ?_⟩
    have hu0 : u = 0 := by omega
    subst hu0
    cases h1 : x (phpVar n ⟨0, hu⟩ j) <;> cases h2 : x (phpVar n ⟨1, by omega⟩ j) <;>
      simp_all

private theorem injPartialStepPair_spec (n : Nat) (hn : 0 < n) (j : Fin n) (a b : Nat)
    (ha : a < b) (hb : b ≤ n) (prev : List (OBDD ((n + 1) * n))) (hpos : 0 < prev.length)
    (hlast : prev.getLast? = some (injPartialOBDD n j b a hn)) :
    let st := injPartialStepPair hn j a b ha hb prev.length
    obddConjExactStepsValid (piHole n hn) (phpCNF n) prev st = true ∧
    st.length = 2 ∧
    (prev ++ st.map OBDDConjExactStep.obdd).getLast? = some (injPartialOBDD n j b (a + 1) hn) ∧
    st.foldl (fun acc s => acc + s.obdd.size) 0 = ((n + 1) * n + 1) * 6 := by
  let cl := phpInjectivityClause n ⟨a, by omega⟩ ⟨b, by omega⟩ j
  have hcl_mem : cl ∈ phpCNF n :=
    phpInjectivityClause_mem_phpCNF (i₁ := ⟨a, by omega⟩) (i₂ := ⟨b, by omega⟩) ha j
  have hD := injPartialOBDD_spec n hn j b (a + 1) ha (by omega)
  have hprev_ord := (injPartialOBDD_spec n hn j b a (Nat.le_of_lt ha) (by omega)).2.1
  have hprev_ev := (injPartialOBDD_spec n hn j b a (Nat.le_of_lt ha) (by omega)).2.2
  have hself : obddEquivSameOrder (piHole n hn)
      (clauseOBDD (piHole n hn) cl) (clauseOBDD (piHole n hn) cl) = true :=
    (obddEquivSameOrder_iff (wellOrdered_clauseOBDD _ _) (wellOrdered_clauseOBDD _ _)).2 fun _ => rfl
  have hlast_el : prev[prev.length - 1]? = some (injPartialOBDD n j b a hn) := by
    rw [list_getLast?_eq_getElem?_sub hpos] at hlast; exact hlast
  have hge1 : prev.length - 1 < prev.length := Nat.sub_lt hpos Nat.one_pos
  let prevC := prev ++ [clauseOBDD (piHole n hn) cl]
  have hget1 : prevC[prev.length - 1]? = some (injPartialOBDD n j b a hn) := by
    dsimp only [prevC]; rw [List.getElem?_append_left hge1]; exact hlast_el
  have hget2 : prevC[prev.length]? = some (clauseOBDD (piHole n hn) cl) := by
    dsimp only [prevC]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hprev_ord (wellOrdered_clauseOBDD (piHole n hn) cl)
  have heq_and : obddEquivSameOrder (piHole n hn)
      (obddAnd (piHole n hn) (injPartialOBDD n j b a hn) (clauseOBDD (piHole n hn) cl))
      (injPartialOBDD n j b (a + 1) hn) = true := by
    rw [obddEquivSameOrder_iff hand_ord hD.2.1]
    intro x
    rw [hand_ev x, evalOBDD_clauseOBDD]
    cases hlhs : evalOBDD (injPartialOBDD n j b (a + 1) hn) x with
    | true =>
        have hp1 := (hD.2.2 x).mp hlhs
        have hp0 : partialColProp x j b a := ⟨hp1.1, fun u hu => hp1.2 u (Nat.lt_succ_of_lt hu)⟩
        have hx0 : evalOBDD (injPartialOBDD n j b a hn) x = true := (hprev_ev x).mpr hp0
        have hcl : cl.eval x = true := by
          have ha_pair := hp1.2 a (Nat.lt_succ_self a) (by omega) (by omega)
          simp only [cl, phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
            Bool.or_false, Lit.eval, beq_false]
          cases hxa : x (phpVar n ⟨a, by omega⟩ j) <;>
            cases hxb : x (phpVar n ⟨b, by omega⟩ j) <;> simp_all
        rw [hx0, hcl]; rfl
    | false =>
        by_contra htr
        have htr' : (evalOBDD (injPartialOBDD n j b a hn) x && cl.eval x) = true := by
          simpa using htr
        rw [Bool.and_eq_true] at htr'
        have hp0 := (hprev_ev x).mp htr'.1
        have hp1 : partialColProp x j b (a + 1) := by
          refine ⟨hp0.1, fun u hu hu' hb' => ?_⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hu) with hlt | hueq
          · exact hp0.2 u hlt hu' hb'
          · have hcl := htr'.2
            simp only [cl, phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
              Bool.or_false, Lit.eval, beq_false] at hcl
            have huf : (⟨u, hu'⟩ : Fin (n + 1)) = ⟨a, by omega⟩ := Fin.ext hueq
            rw [huf]
            cases hxa : x (phpVar n ⟨a, by omega⟩ j) <;>
              cases hxb : x (phpVar n ⟨b, hb'⟩ j) <;> simp_all
        have hbad := (hD.2.2 x).mpr hp1
        rw [hbad] at hlhs; cases hlhs
  have hs1 : (OBDDConjExactStep.axiomClause cl (clauseOBDD (piHole n hn) cl)).isValid
      (piHole n hn) (phpCNF n) prev = true := by
    simp [OBDDConjExactStep.isValid, cl, hcl_mem, wellOrdered_clauseOBDD, hself]
  have hs2 : (OBDDConjExactStep.conjEquiv (prev.length - 1) prev.length
      (injPartialOBDD n j b (a + 1) hn)).isValid (piHole n hn) (phpCNF n) prevC = true := by
    dsimp only [OBDDConjExactStep.isValid]; rw [hget1, hget2]; simp [hD.2.1, heq_and]
  dsimp only [injPartialStepPair]
  refine ⟨?_, rfl, ?_, ?_⟩
  · dsimp only [obddConjExactStepsValid, OBDDConjExactStep.obdd]
    rw [hs1]; exact by simpa [prevC, Bool.and_true] using hs2
  · simp [OBDDConjExactStep.obdd, List.map_cons, List.getLast?_append]
  · simp only [OBDDConjExactStep.obdd, List.foldl_cons, List.foldl_nil, clauseOBDD_size, hD.1]; omega

private theorem injBuildColB_spec (n : Nat) (hn : 0 < n) (j : Fin n) (b : Nat) (hb : b ≤ n) :
    ∀ (r : Nat) (hr : r ≤ b) (prev : List (OBDD ((n + 1) * n))),
      0 < prev.length →
      prev.getLast? = some (injPartialOBDD n j b (b - r) hn) →
      let st := injBuildColB hn j b hb r prev.length
      obddConjExactStepsValid (piHole n hn) (phpCNF n) prev st = true ∧
      st.length = 2 * r ∧
      (prev ++ st.map OBDDConjExactStep.obdd).getLast? = some (injPartialOBDD n j b b hn) ∧
      st.foldl (fun acc s => acc + s.obdd.size) 0 = r * (((n + 1) * n + 1) * 6) := by
  intro r
  induction r with
  | zero =>
      intro _ prev _ hlast
      simp only [Nat.sub_zero] at hlast
      dsimp only [injBuildColB]
      refine ⟨rfl, rfl, ?_, by simp⟩
      simpa using hlast
  | succ r ih =>
      intro hr prev hpos hlast
      have hab : b - (r + 1) < b := by omega
      dsimp only [injBuildColB]
      simp only [hab, ↓reduceDIte]
      have hpair := injPartialStepPair_spec n hn j (b - (r + 1)) b hab hb prev hpos hlast
      let st₁ := injPartialStepPair hn j (b - (r + 1)) b hab hb prev.length
      let prev' := prev ++ st₁.map OBDDConjExactStep.obdd
      have hlen' : prev'.length = prev.length + 2 := by
        dsimp [prev']; rw [List.length_append, List.length_map, hpair.2.1]
      have hpos' : 0 < prev'.length := by omega
      have hlast' : prev'.getLast? = some (injPartialOBDD n j b (b - r) hn) := by
        rw [show b - (r + 1) + 1 = b - r by omega] at hpair
        exact hpair.2.2.1
      have hrec := ih (Nat.le_of_lt hr) prev' hpos' hlast'
      rw [hlen'] at hrec
      refine ⟨obddConjExactStepsValid_append _ _ st₁ _ prev hpair.1 hrec.1, ?_, ?_, ?_⟩
      · rw [List.length_append, hpair.2.1, hrec.2.1]; omega
      · simpa [prev', List.map_append, List.append_assoc] using hrec.2.2.1
      · rw [List.foldl_append, foldl_size_add_init, hpair.2.2.2, hrec.2.2.2]
        rw [Nat.succ_mul r]; omega

private theorem partialColProp_to_colAtMost {n : Nat} (x : Assignment ((n + 1) * n)) (j : Fin n)
    (hn : 0 < n) :
    partialColProp x j n n ↔
      (List.finRange (n + 1)).all (fun i₁ =>
        ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
          (phpInjectivityClause n i₁ i₂ j).eval x) = true := by
  simp only [partialColProp, List.all_eq_true, List.mem_filter, decide_eq_true_eq,
    List.mem_finRange, true_and, phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
    Bool.or_false, Lit.eval, beq_false]
  constructor
  · rintro ⟨h1, h2⟩ i₁ _ i₂ h12
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i₂.isLt) with hlt | heq
    · have := h1 i₁.val i₂.val h12 hlt i₁.isLt i₂.isLt
      simpa using this
    · have hi1_lt : i₁.val < n := by omega
      have := h2 i₁.val hi1_lt i₁.isLt (Nat.lt_succ_self n)
      have hi₂_eq : i₂ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      rw [hi₂_eq]
      simpa using this
  · intro hall
    refine ⟨fun a b hab hb ha hb' => ?_, fun a ha ha' hb' => ?_⟩
    · have he := hall ⟨a, ha⟩ trivial ⟨b, hb'⟩ hab
      simpa using he
    · have he := hall ⟨a, ha'⟩ trivial ⟨n, hb'⟩ ha
      simpa using he

private theorem injStepBFirst_spec (n : Nat) (hn : 0 < n) (j : Fin n) (b : Nat)
    (hb2 : 2 ≤ b) (hb : b ≤ n) (prev : List (OBDD ((n + 1) * n))) (hpos : 0 < prev.length)
    (hlast : prev.getLast? = some (injPartialOBDD n j (b - 1) (b - 1) hn)) :
    let st := injPartialStepPair hn j 0 b (by omega) hb prev.length
    obddConjExactStepsValid (piHole n hn) (phpCNF n) prev st = true ∧
    st.length = 2 ∧
    (prev ++ st.map OBDDConjExactStep.obdd).getLast? = some (injPartialOBDD n j b 1 hn) ∧
    st.foldl (fun acc s => acc + s.obdd.size) 0 = ((n + 1) * n + 1) * 6 := by
  let cl := phpInjectivityClause n 0 ⟨b, by omega⟩ j
  have hcl_mem : cl ∈ phpCNF n :=
    phpInjectivityClause_mem_phpCNF (i₁ := 0) (i₂ := ⟨b, by omega⟩) (by show 0 < b; omega) j
  have hD := injPartialOBDD_spec n hn j b 1 (by omega) (by omega)
  have hprev_ord := (injPartialOBDD_spec n hn j (b - 1) (b - 1) (le_refl _) (by omega)).2.1
  have hprev_ev := (injPartialOBDD_spec n hn j (b - 1) (b - 1) (le_refl _) (by omega)).2.2
  have hself : obddEquivSameOrder (piHole n hn)
      (clauseOBDD (piHole n hn) cl) (clauseOBDD (piHole n hn) cl) = true :=
    (obddEquivSameOrder_iff (wellOrdered_clauseOBDD _ _) (wellOrdered_clauseOBDD _ _)).2 fun _ => rfl
  have hlast_el : prev[prev.length - 1]? = some (injPartialOBDD n j (b - 1) (b - 1) hn) := by
    rw [list_getLast?_eq_getElem?_sub hpos] at hlast; exact hlast
  have hge1 : prev.length - 1 < prev.length := Nat.sub_lt hpos Nat.one_pos
  let prevC := prev ++ [clauseOBDD (piHole n hn) cl]
  have hget1 : prevC[prev.length - 1]? = some (injPartialOBDD n j (b - 1) (b - 1) hn) := by
    dsimp only [prevC]; rw [List.getElem?_append_left hge1]; exact hlast_el
  have hget2 : prevC[prev.length]? = some (clauseOBDD (piHole n hn) cl) := by
    dsimp only [prevC]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hprev_ord (wellOrdered_clauseOBDD (piHole n hn) cl)
  have heq_and : obddEquivSameOrder (piHole n hn)
      (obddAnd (piHole n hn) (injPartialOBDD n j (b - 1) (b - 1) hn) (clauseOBDD (piHole n hn) cl))
      (injPartialOBDD n j b 1 hn) = true := by
    rw [obddEquivSameOrder_iff hand_ord hD.2.1]
    intro x
    rw [hand_ev x, evalOBDD_clauseOBDD]
    have hsucc : partialColProp x j b 0 ↔ partialColProp x j (b - 1) (b - 1) := by
      have hb_eq : (b - 1) + 1 = b := by omega
      conv_lhs => rw [← hb_eq]
      exact partialColProp_succ x j (b - 1)
    cases hlhs : evalOBDD (injPartialOBDD n j b 1 hn) x with
    | true =>
        have hp1 := (hD.2.2 x).mp hlhs
        have hp0 : partialColProp x j (b - 1) (b - 1) :=
          hsucc.mp ⟨hp1.1, fun _ h0 => False.elim (Nat.not_lt_zero _ h0)⟩
        have hx0 : evalOBDD (injPartialOBDD n j (b - 1) (b - 1) hn) x = true := (hprev_ev x).mpr hp0
        have hcl : cl.eval x = true := by
          have ha_pair := hp1.2 0 Nat.zero_lt_one (by omega) (by omega)
          simp only [cl, phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
            Bool.or_false, Lit.eval, beq_false]
          cases hxa : x (phpVar n 0 j) <;>
            cases hxb : x (phpVar n ⟨b, by omega⟩ j) <;> simp_all
        rw [hx0, hcl]; rfl
    | false =>
        by_contra htr
        have htr' : (evalOBDD (injPartialOBDD n j (b - 1) (b - 1) hn) x && cl.eval x) = true := by
          simpa using htr
        rw [Bool.and_eq_true] at htr'
        have hp0 := hsucc.mpr ((hprev_ev x).mp htr'.1)
        have hp1 : partialColProp x j b 1 := by
          refine ⟨hp0.1, fun u hu hu' hb' => ?_⟩
          have hu0 : u = 0 := by omega
          subst hu0
          have hcl := htr'.2
          simp only [cl, phpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
            Bool.or_false, Lit.eval, beq_false] at hcl
          have huf : (⟨0, hu'⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
          rw [huf]
          cases hxa : x (phpVar n 0 j) <;>
            cases hxb : x (phpVar n ⟨b, hb'⟩ j) <;> simp_all
        have hbad := (hD.2.2 x).mpr hp1
        rw [hbad] at hlhs; cases hlhs
  have hs1 : (OBDDConjExactStep.axiomClause cl (clauseOBDD (piHole n hn) cl)).isValid
      (piHole n hn) (phpCNF n) prev = true := by
    simp [OBDDConjExactStep.isValid, cl, hcl_mem, wellOrdered_clauseOBDD, hself]
  have hs2 : (OBDDConjExactStep.conjEquiv (prev.length - 1) prev.length
      (injPartialOBDD n j b 1 hn)).isValid (piHole n hn) (phpCNF n) prevC = true := by
    dsimp only [OBDDConjExactStep.isValid]; rw [hget1, hget2]; simp [hD.2.1, heq_and]
  dsimp only [injPartialStepPair]
  refine ⟨?_, rfl, ?_, ?_⟩
  · dsimp only [obddConjExactStepsValid, OBDDConjExactStep.obdd]
    have h0eq : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext rfl
    rw [h0eq]
    rw [hs1]; exact by simpa [prevC, Bool.and_true] using hs2
  · simp [OBDDConjExactStep.obdd, List.map_cons, List.getLast?_append]
  · simp only [OBDDConjExactStep.obdd, List.foldl_cons, List.foldl_nil, clauseOBDD_size, hD.1]; omega

private def injBuildColFromB {n : Nat} (hn : 0 < n) (j : Fin n) :
    Nat → Nat → List (OBDDConjExactStep ((n + 1) * n))
  | 0, _ => []
  | rem + 1, len =>
      let b := n - rem
      if hb : 2 ≤ b ∧ b ≤ n then
        let stFirst := injPartialStepPair hn j 0 b (by omega) hb.2 len
        let stRest := injBuildColB hn j b hb.2 (b - 1) (len + 2)
        stFirst ++ stRest ++ injBuildColFromB hn j rem (len + 2 + 2 * (b - 1))
      else []

private theorem injBuildColFromB_spec (n : Nat) (hn : 0 < n) (j : Fin n) :
    ∀ (rem : Nat) (hrem : rem < n) (prev : List (OBDD ((n + 1) * n))),
      0 < prev.length →
      prev.getLast? = some (injPartialOBDD n j (n - rem) (n - rem) hn) →
      let st := injBuildColFromB hn j rem prev.length
      obddConjExactStepsValid (piHole n hn) (phpCNF n) prev st = true ∧
      (prev ++ st.map OBDDConjExactStep.obdd).getLast? = some (injPartialOBDD n j n n hn) ∧
      st.foldl (fun acc s => acc + s.obdd.size) 0 ≤ rem * (n * (((n + 1) * n + 1) * 6)) := by
  intro rem
  induction rem with
  | zero =>
      intro _ prev _ hlast
      simp only [Nat.sub_zero] at hlast
      refine ⟨rfl, ?_, Nat.zero_le _⟩
      dsimp only [injBuildColFromB]; simpa using hlast
  | succ rem ih =>
      intro hrem prev hpos hlast
      let b := n - rem
      have hb : 2 ≤ n - rem ∧ n - rem ≤ n := ⟨by omega, Nat.sub_le n rem⟩
      dsimp only [injBuildColFromB]
      simp only [hb, and_self, ↓reduceDIte]
      have hlast_b1 : prev.getLast? = some (injPartialOBDD n j (b - 1) (b - 1) hn) := by
        simpa [b, show n - (rem + 1) = n - rem - 1 by omega] using hlast
      have hf := injStepBFirst_spec n hn j b hb.1 hb.2 prev hpos hlast_b1
      let stFirst := injPartialStepPair hn j 0 b (by omega) hb.2 prev.length
      let prev₁ := prev ++ stFirst.map OBDDConjExactStep.obdd
      have hpos₁ : 0 < prev₁.length := by
        dsimp [prev₁]; rw [List.length_append, List.length_map, hf.2.1]; omega
      have hlen₁ : prev₁.length = prev.length + 2 := by
        dsimp [prev₁]; rw [List.length_append, List.length_map, hf.2.1]
      have hlast₁ : prev₁.getLast? = some (injPartialOBDD n j b (b - (b - 1)) hn) := by
        rw [show b - (b - 1) = 1 by omega]; exact hf.2.2.1
      have hrest := injBuildColB_spec n hn j b hb.2 (b - 1) (Nat.sub_le b 1) prev₁ hpos₁ hlast₁
      rw [hlen₁] at hrest
      let stRest := injBuildColB hn j b hb.2 (b - 1) (prev.length + 2)
      let prev₂ := prev₁ ++ stRest.map OBDDConjExactStep.obdd
      have hlen₂ : prev₂.length = prev.length + 2 + 2 * (b - 1) := by
        dsimp [prev₂]; rw [List.length_append, List.length_map, hlen₁, hrest.2.1]
      have hpos₂ : 0 < prev₂.length := by omega
      have hlast₂ : prev₂.getLast? = some (injPartialOBDD n j (n - rem) (n - rem) hn) :=
        hrest.2.2.1
      have hrec := ih (by omega) prev₂ hpos₂ hlast₂
      rw [hlen₂] at hrec
      have hv₁₂ : obddConjExactStepsValid (piHole n hn) (phpCNF n) prev (stFirst ++ stRest) = true :=
        obddConjExactStepsValid_append _ _ stFirst stRest prev hf.1 hrest.1
      have hv_all : obddConjExactStepsValid (piHole n hn) (phpCNF n) prev
          (stFirst ++ stRest ++ injBuildColFromB hn j rem (prev.length + 2 + 2 * (b - 1))) = true := by
        refine obddConjExactStepsValid_append _ _ (stFirst ++ stRest) _ prev hv₁₂ ?_
        simpa [prev₂, prev₁, List.map_append, List.append_assoc] using hrec.1
      refine ⟨hv_all, ?_, ?_⟩
      · simpa [prev₂, prev₁, List.map_append, List.append_assoc] using hrec.2.1
      · rw [List.foldl_append, foldl_size_add_init, List.foldl_append, foldl_size_add_init,
          hf.2.2.2, hrest.2.2.2]
        have hstep_b : ((n + 1) * n + 1) * 6 + (b - 1) * (((n + 1) * n + 1) * 6) ≤
            n * (((n + 1) * n + 1) * 6) := by
          have hb_le : 1 + (b - 1) ≤ n := by omega
          calc ((n + 1) * n + 1) * 6 + (b - 1) * (((n + 1) * n + 1) * 6)
              = (1 + (b - 1)) * (((n + 1) * n + 1) * 6) := by ring
            _ ≤ n * (((n + 1) * n + 1) * 6) := Nat.mul_le_mul_right _ hb_le
        calc ((n + 1) * n + 1) * 6 + (b - 1) * (((n + 1) * n + 1) * 6) +
              (injBuildColFromB hn j rem (prev.length + 2 + 2 * (b - 1))).foldl
                (fun acc s => acc + s.obdd.size) 0
            ≤ n * (((n + 1) * n + 1) * 6) + rem * (n * (((n + 1) * n + 1) * 6)) :=
              Nat.add_le_add hstep_b hrec.2.2
          _ = (rem + 1) * (n * (((n + 1) * n + 1) * 6)) := by rw [Nat.succ_mul rem]; omega

private def injBuildOneCol {n : Nat} (hn : 0 < n) (j : Fin n) (len : Nat) :
    List (OBDDConjExactStep ((n + 1) * n)) :=
  let cl₀ := phpInjectivityClause n ⟨0, by omega⟩ ⟨1, by omega⟩ j
  let s₀ := OBDDConjExactStep.axiomClause cl₀ (injPartialOBDD n j 1 1 hn)
  let stRest := injBuildColFromB hn j (n - 1) (len + 1)
  let tailLen := len + 1 + stRest.length
  let sEnd :=
    if j.val = 0 then OBDDConjExactStep.conjEquiv (tailLen - 1) (tailLen - 1) (injColsOBDD n 1 hn)
    else OBDDConjExactStep.conjEquiv (len - 1) (tailLen - 1) (injColsOBDD n (j.val + 1) hn)
  [s₀] ++ stRest ++ [sEnd]

private theorem injBuildOneCol_spec (n : Nat) (hn : 0 < n) (j : Fin n)
    (prev : List (OBDD ((n + 1) * n)))
    (hprev : j.val = 0 ∧ prev = [] ∨
      0 < j.val ∧ 0 < prev.length ∧ prev.getLast? = some (injColsOBDD n j.val hn)) :
    let st := injBuildOneCol hn j prev.length
    obddConjExactStepsValid (piHole n hn) (phpCNF n) prev st = true ∧
    (prev ++ st.map OBDDConjExactStep.obdd).getLast? = some (injColsOBDD n (j.val + 1) hn) ∧
    st.foldl (fun acc s => acc + s.obdd.size) 0 ≤
      (n * n + 1) * (((n + 1) * n + 1) * 6) := by
  let N := (n + 1) * n
  let ord := piHole n hn
  let cl₀ := phpInjectivityClause n ⟨0, by omega⟩ ⟨1, by omega⟩ j
  let s₀ := OBDDConjExactStep.axiomClause cl₀ (injPartialOBDD n j 1 1 hn)
  have hcl₀_mem : cl₀ ∈ phpCNF n :=
    phpInjectivityClause_mem_phpCNF (i₁ := ⟨0, by omega⟩) (i₂ := ⟨1, by omega⟩) Nat.zero_lt_one j
  have hD₀ := injPartialOBDD_spec n hn j 1 1 (le_refl _) (by omega)
  have hs₀_v : obddConjExactStepsValid ord (phpCNF n) prev [s₀] = true := by
    simp only [obddConjExactStepsValid, OBDDConjExactStep.isValid, s₀, Bool.and_eq_true,
      decide_eq_true_eq, and_true]
    have heq0 : obddEquivSameOrder ord (clauseOBDD ord cl₀) (injPartialOBDD n j 1 1 hn) = true := by
      rw [obddEquivSameOrder_iff (wellOrdered_clauseOBDD ord cl₀) hD₀.2.1]
      intro x
      rw [evalOBDD_clauseOBDD]
      cases hc : cl₀.eval x with
      | true => exact ((hD₀.2.2 x).mpr ((partialColProp_one_one_iff x hn j).mpr hc)).symm
      | false =>
          by_contra hne
          have ht : evalOBDD (injPartialOBDD n j 1 1 hn) x = true := by
            cases h' : evalOBDD (injPartialOBDD n j 1 1 hn) x <;> simp_all
          have := (partialColProp_one_one_iff x hn j).mp ((hD₀.2.2 x).mp ht)
          rw [this] at hc; cases hc
    exact ⟨⟨hcl₀_mem, hD₀.2.1⟩, heq0⟩
  let prev₁ := prev ++ [injPartialOBDD n j 1 1 hn]
  have hlen₁ : prev₁.length = prev.length + 1 := by simp [prev₁]
  have hpos₁ : 0 < prev₁.length := by omega
  have hlast₁ : prev₁.getLast? = some (injPartialOBDD n j (n - (n - 1)) (n - (n - 1)) hn) := by
    rw [show n - (n - 1) = 1 by omega]; simp [prev₁, List.getLast?_append]
  have hrec := injBuildColFromB_spec n hn j (n - 1) (Nat.sub_lt hn Nat.one_pos) prev₁ hpos₁ hlast₁
  rw [hlen₁] at hrec
  let stRest := injBuildColFromB hn j (n - 1) (prev.length + 1)
  let prev₂ := prev₁ ++ stRest.map OBDDConjExactStep.obdd
  have hpos₂ : 0 < prev₂.length := by
    dsimp [prev₂]; rw [List.length_append]; omega
  have hlen₂ : prev₂.length = prev.length + 1 + stRest.length := by
    dsimp [prev₂, prev₁]; rw [List.length_append, List.length_append, List.length_singleton, List.length_map]
  have hlast₂ : prev₂[prev₂.length - 1]? = some (injPartialOBDD n j n n hn) := by
    have hl := hrec.2.1
    rw [list_getLast?_eq_getElem?_sub hpos₂] at hl; exact hl
  have hP_ord := (injPartialOBDD_spec n hn j n n (le_refl _) (by omega)).2.1
  have hP_ev := (injPartialOBDD_spec n hn j n n (le_refl _) (by omega)).2.2
  have hC1 := injColsOBDD_spec n (j.val + 1) hn j.isLt
  let sEnd :=
    if j.val = 0 then OBDDConjExactStep.conjEquiv (prev.length + 1 + stRest.length - 1)
      (prev.length + 1 + stRest.length - 1) (injColsOBDD n 1 hn)
    else OBDDConjExactStep.conjEquiv (prev.length - 1)
      (prev.length + 1 + stRest.length - 1) (injColsOBDD n (j.val + 1) hn)
  have hsEnd_v : obddConjExactStepsValid ord (phpCNF n) prev₂ [sEnd] = true := by
    dsimp only [ord]
    simp only [obddConjExactStepsValid, Bool.and_eq_true, and_true]
    rcases hprev with ⟨hj0, _⟩ | ⟨hj_pos, hprev_pos, hprev_last⟩
    · dsimp only [sEnd]; simp only [hj0, ↓reduceIte]
      dsimp only [OBDDConjExactStep.isValid]
      have hC1_eq : injColsOBDD n 1 hn = injColsOBDD n (j.val + 1) hn := by rw [hj0]
      rw [← hlen₂, hlast₂]
      simp only [hC1_eq, hC1.2.1, Bool.true_and]
      obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hP_ord hP_ord
      rw [obddEquivSameOrder_iff hand_ord (hC1_eq ▸ hC1.2.1)]
      intro x; rw [hand_ev x, Bool.and_self, hC1.2.2 x]
      have htk1 : (List.finRange n).take (j.val + 1) = [⟨0, hn⟩] := by
        rw [hj0, List.take_succ_eq_append_getElem (by simp [hn] : 0 < (List.finRange n).length),
          List.take_zero, List.nil_append, List.getElem_finRange]
        rfl
      rw [htk1]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      have hj_zero : j = ⟨0, hn⟩ := Fin.ext hj0
      rw [← hj_zero]
      cases hv : evalOBDD (injPartialOBDD n j n n hn) x with
      | true => exact ((partialColProp_to_colAtMost x j hn).mp ((hP_ev x).mp hv)).symm
      | false =>
          by_contra hne
          have ht : ((List.finRange (n + 1)).all fun i₁ =>
              ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
                (phpInjectivityClause n i₁ i₂ j).eval x) = true :=
            Bool.eq_true_of_not_eq_false fun hf => hne hf.symm
          have := (hP_ev x).mpr ((partialColProp_to_colAtMost x j hn).mpr ht)
          rw [this] at hv; cases hv
    · have hjne : j.val ≠ 0 := by omega
      dsimp only [sEnd]; simp only [hjne, ↓reduceIte]
      dsimp only [OBDDConjExactStep.isValid]
      have hCj := injColsOBDD_spec n j.val hn (Nat.le_of_lt j.isLt)
      have hprev_el : prev₂[prev.length - 1]? = some (injColsOBDD n j.val hn) := by
        have hp_el : prev[prev.length - 1]? = some (injColsOBDD n j.val hn) := by
          rw [list_getLast?_eq_getElem?_sub hprev_pos] at hprev_last; exact hprev_last
        have hlt : prev.length - 1 < prev.length := Nat.sub_lt hprev_pos Nat.one_pos
        dsimp only [prev₂, prev₁]
        rw [List.append_assoc, List.getElem?_append_left hlt]; exact hp_el
      rw [hprev_el, ← hlen₂, hlast₂]
      simp only [hC1.2.1, Bool.true_and]
      obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hCj.2.1 hP_ord
      rw [obddEquivSameOrder_iff hand_ord hC1.2.1]
      intro x; rw [hand_ev x, hCj.2.2 x, hC1.2.2 x]
      have htk : (List.finRange n).take (j.val + 1) = (List.finRange n).take j.val ++ [j] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact j.isLt),
          List.getElem_finRange, Option.toList_some]; rfl
      rw [htk, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
      cases hv : evalOBDD (injPartialOBDD n j n n hn) x with
      | true =>
          have h1 := (partialColProp_to_colAtMost x j hn).mp ((hP_ev x).mp hv)
          rw [h1, Bool.and_true]
      | false =>
          have h1 : ¬ ((List.finRange (n + 1)).all (fun i₁ =>
              ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
                (phpInjectivityClause n i₁ i₂ j).eval x) = true) := fun ht => by
            have := (hP_ev x).mpr ((partialColProp_to_colAtMost x j hn).mpr ht)
            rw [this] at hv; cases hv
          have hf : ((List.finRange (n + 1)).all (fun i₁ =>
              ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
                (phpInjectivityClause n i₁ i₂ j).eval x)) = false :=
            Bool.eq_false_iff.mpr h1
          rw [hf, Bool.and_false]
  have hv₁ : obddConjExactStepsValid ord (phpCNF n) prev ([s₀] ++ stRest) = true :=
    obddConjExactStepsValid_append _ _ [s₀] stRest prev hs₀_v hrec.1
  have hv_all : obddConjExactStepsValid ord (phpCNF n) prev ([s₀] ++ stRest ++ [sEnd]) = true := by
    refine obddConjExactStepsValid_append _ _ ([s₀] ++ stRest) [sEnd] prev hv₁ ?_
    simpa [prev₂, prev₁, s₀, OBDDConjExactStep.obdd, List.map_append, List.append_assoc] using hsEnd_v
  refine ⟨hv_all, ?_, ?_⟩
  · simp only [injBuildOneCol, List.map_append, List.map_cons, List.map_nil]
    rw [← List.append_assoc, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]
    split_ifs with h0
    · simp [OBDDConjExactStep.obdd, h0]
    · rfl
  · change ([s₀] ++ stRest ++ [sEnd]).foldl (fun acc s => acc + s.obdd.size) 0 ≤ _
    rw [List.foldl_append, foldl_size_add_init, List.foldl_append, foldl_size_add_init]
    have hs0_sz : ([s₀] : List (OBDDConjExactStep N)).foldl (fun acc s => acc + s.obdd.size) 0 =
        (N + 1) * 4 := by
      simp [s₀, OBDDConjExactStep.obdd, hD₀.1, N]
    have hse_sz : ([sEnd] : List (OBDDConjExactStep N)).foldl (fun acc s => acc + s.obdd.size) 0 =
        (N + 1) * 3 := by
      dsimp only [sEnd]
      split_ifs with h0
      · simp only [List.foldl_cons, List.foldl_nil, OBDDConjExactStep.obdd, h0]
        rw [(injColsOBDD_spec n 1 hn hn).1]; ring
      · simp only [List.foldl_cons, List.foldl_nil, OBDDConjExactStep.obdd, hC1.1]; ring
    rw [hs0_sz, hse_sz]
    have hrest_le : stRest.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        (n - 1) * (n * ((N + 1) * 6)) := hrec.2.2
    have hlin6 : (n - 1) * n * 6 + 7 ≤ (n * n + 1) * 6 := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
      · rw [← h1]; decide
      · have hm : (n - 1) * n + n = n * n := by
          calc (n - 1) * n + n = (n - 1) * n + 1 * n := by omega
            _ = (n - 1 + 1) * n := (Nat.add_mul _ _ _).symm
            _ = n * n := by rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hn)]
        nlinarith
    have hmul_le : (n - 1) * (n * ((N + 1) * 6)) + (N + 1) * 7 ≤
        (n * n + 1) * ((N + 1) * 6) := by
      calc (n - 1) * (n * ((N + 1) * 6)) + (N + 1) * 7
          = ((n - 1) * n * 6 + 7) * (N + 1) := by ring
        _ ≤ ((n * n + 1) * 6) * (N + 1) := Nat.mul_le_mul_right (N + 1) hlin6
        _ = (n * n + 1) * ((N + 1) * 6) := by ring
    calc (N + 1) * 4 + stRest.foldl (fun acc s => acc + s.obdd.size) 0 + (N + 1) * 3
        = stRest.foldl (fun acc s => acc + s.obdd.size) 0 + (N + 1) * 7 := by ring
      _ ≤ (n - 1) * (n * ((N + 1) * 6)) + (N + 1) * 7 := Nat.add_le_add_right hrest_le _
      _ ≤ (n * n + 1) * ((N + 1) * 6) := hmul_le

private def injBuildCols {n : Nat} (hn : 0 < n) :
    Nat → Nat → List (OBDDConjExactStep ((n + 1) * n))
  | 0, _ => []
  | j + 1, len =>
      if hj : j < n then
        let st := injBuildCols hn j len
        st ++ injBuildOneCol hn ⟨j, hj⟩ (len + st.length)
      else []

private theorem injBuildCols_spec (n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (hk : k ≤ n),
      let st := injBuildCols hn k 0
      obddConjExactStepsValid (piHole n hn) (phpCNF n) [] st = true ∧
      (k = 0 ∧ st = [] ∨
        0 < k ∧ 0 < st.length ∧ (st.map OBDDConjExactStep.obdd).getLast? = some (injColsOBDD n k hn)) ∧
      st.foldl (fun acc s => acc + s.obdd.size) 0 ≤
        k * ((n * n + 1) * (((n + 1) * n + 1) * 6)) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, Nat.zero_le _⟩
  | succ k ih =>
      intro hk
      have hkt : k < n := hk
      dsimp only [injBuildCols]
      simp only [hkt, ↓reduceDIte]
      obtain ⟨hv_prev, hlast_prev, hsz_prev⟩ := ih (Nat.le_of_lt hkt)
      let stPrev := injBuildCols hn k 0
      let prev := stPrev.map OBDDConjExactStep.obdd
      have hlen_prev : prev.length = stPrev.length := List.length_map _
      have hcond : k = 0 ∧ prev = [] ∨
          0 < k ∧ 0 < prev.length ∧ prev.getLast? = some (injColsOBDD n k hn) := by
        rcases hlast_prev with ⟨rfl, hnil⟩ | ⟨hkpos, hlenpos, hlast⟩
        · exact Or.inl ⟨rfl, by simp [prev, stPrev, hnil]⟩
        · exact Or.inr ⟨hkpos, hlen_prev ▸ hlenpos, hlast⟩
      have hcol := injBuildOneCol_spec n hn ⟨k, hkt⟩ prev hcond
      rw [hlen_prev] at hcol
      have hlen0 : (0 + stPrev.length) = stPrev.length := Nat.zero_add _
      rw [hlen0]
      refine ⟨obddConjExactStepsValid_append _ _ stPrev _ [] hv_prev hcol.1, ?_, ?_⟩
      · refine Or.inr ⟨Nat.succ_pos k, ?_, ?_⟩
        · rw [List.length_append]; simp [injBuildOneCol]
        · simpa [prev, List.map_append] using hcol.2.1
      · rw [List.foldl_append, foldl_size_add_init, Nat.succ_mul k]
        exact Nat.add_le_add hsz_prev hcol.2.2

private def totBuildSteps {n : Nat} (hn : 0 < n) :
    Nat → Nat → List (OBDDConjExactStep ((n + 1) * n))
  | 0, _ => []
  | k + 1, len =>
      if hk : k < n + 1 then
        if k = 0 then
          [.axiomClause (phpTotalityClause n ⟨0, Nat.succ_pos n⟩) (totPrefixOBDD n 1 hn)]
        else
          let stPrev := totBuildSteps hn k len
          let l := len + stPrev.length
          let cl := phpTotalityClause n ⟨k, hk⟩
          stPrev ++ [.axiomClause cl (clauseOBDD (Equiv.refl _) cl),
            .conjEquiv (l - 1) l (totPrefixOBDD n (k + 1) hn)]
      else []

private theorem totBuildSteps_spec (n : Nat) (hn : 0 < n) :
    ∀ (k : Nat) (hk0 : 0 < k) (hk : k ≤ n + 1),
      let st := totBuildSteps hn k 0
      obddConjExactStepsValid (Equiv.refl _) (phpCNF n) [] st = true ∧
      0 < st.length ∧
      (st.map OBDDConjExactStep.obdd).getLast? = some (totPrefixOBDD n k hn) ∧
      st.foldl (fun acc s => acc + s.obdd.size) 0 ≤ k * (((n + 1) * n + 1) * 5) := by
  intro k
  induction k with
  | zero => intro h0; exact False.elim (Nat.not_lt_zero _ h0)
  | succ k ih =>
      intro _ hk
      have hkt : k < n + 1 := hk
      dsimp only [totBuildSteps]
      simp only [hkt, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [↓reduceIte]
        have hT := totPrefixOBDD_spec n 1 hn (by omega)
        have heq : obddEquivSameOrder (Equiv.refl _)
            (clauseOBDD (Equiv.refl _) (phpTotalityClause n ⟨0, Nat.succ_pos n⟩))
            (totPrefixOBDD n 1 hn) = true := by
          rw [obddEquivSameOrder_iff (wellOrdered_clauseOBDD _ _) hT.2.1]
          intro x; rw [evalOBDD_clauseOBDD, hT.2.2 x]
          have htk1 : (List.finRange (n + 1)).take 1 = [⟨0, Nat.succ_pos n⟩] := by
            rw [List.take_add_one, List.take_zero, List.nil_append,
              List.getElem?_eq_getElem (by rw [List.length_finRange]; exact Nat.succ_pos n),
              List.getElem_finRange]; rfl
          rw [htk1]; simp
        have heq0 : obddEquivSameOrder (Equiv.refl _)
            (clauseOBDD (Equiv.refl _) (phpTotalityClause n 0))
            (totPrefixOBDD n 1 hn) = true := by simpa only [Fin.mk_zero] using heq
        refine ⟨?_, Nat.zero_lt_one, rfl, ?_⟩
        · simp [obddConjExactStepsValid, OBDDConjExactStep.isValid,
            phpTotalityClause_mem_phpCNF, hT.2.1, heq0]
        · simp only [List.foldl_cons, List.foldl_nil, OBDDConjExactStep.obdd, hT.1]; omega
      · simp only [hk0, ↓reduceIte]
        have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        obtain ⟨hv_prev, hpos_prev, hlast_prev, hsz_prev⟩ := ih hk_pos (Nat.le_of_lt hk)
        let stPrev := totBuildSteps hn k 0
        let prev := stPrev.map OBDDConjExactStep.obdd
        let l := stPrev.length
        let cl := phpTotalityClause n ⟨k, hkt⟩
        let sTail : List (OBDDConjExactStep ((n + 1) * n)) :=
          [.axiomClause cl (clauseOBDD (Equiv.refl _) cl),
           .conjEquiv (l - 1) l (totPrefixOBDD n (k + 1) hn)]
        have hT0 := totPrefixOBDD_spec n k hn (Nat.le_of_lt hk)
        have hT1 := totPrefixOBDD_spec n (k + 1) hn hk
        have hlen_prev : prev.length = l := List.length_map _
        have hlast_el : prev[l - 1]? = some (totPrefixOBDD n k hn) := by
          rw [list_getLast?_eq_getElem?_sub (by rw [hlen_prev]; exact hpos_prev), hlen_prev] at hlast_prev
          exact hlast_prev
        let prevC := prev ++ [clauseOBDD (Equiv.refl _) cl]
        have hget1 : prevC[l - 1]? = some (totPrefixOBDD n k hn) := by
          dsimp only [prevC]
          rw [List.getElem?_append_left (by rw [hlen_prev]; exact Nat.sub_lt hpos_prev Nat.one_pos)]
          exact hlast_el
        have hget2 : prevC[l]? = some (clauseOBDD (Equiv.refl _) cl) := by
          dsimp only [prevC]
          rw [List.getElem?_append_right (by omega), hlen_prev, Nat.sub_self]; rfl
        have hself : obddEquivSameOrder (Equiv.refl _) (clauseOBDD (Equiv.refl _) cl)
            (clauseOBDD (Equiv.refl _) cl) = true :=
          (obddEquivSameOrder_iff (wellOrdered_clauseOBDD _ _) (wellOrdered_clauseOBDD _ _)).2 fun _ => rfl
        obtain ⟨hand_ord, _, hand_ev⟩ := obddAnd_spec hT0.2.1 (wellOrdered_clauseOBDD (Equiv.refl _) cl)
        have heq_and : obddEquivSameOrder (Equiv.refl _)
            (obddAnd (Equiv.refl _) (totPrefixOBDD n k hn) (clauseOBDD (Equiv.refl _) cl))
            (totPrefixOBDD n (k + 1) hn) = true := by
          rw [obddEquivSameOrder_iff hand_ord hT1.2.1]
          intro x; rw [hand_ev x, evalOBDD_clauseOBDD, hT0.2.2 x, hT1.2.2 x]
          have htk : (List.finRange (n + 1)).take (k + 1) =
              (List.finRange (n + 1)).take k ++ [⟨k, hkt⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_finRange]; exact hkt),
              List.getElem_finRange, Option.toList_some]; rfl
          rw [htk, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        have hstep1 : (OBDDConjExactStep.axiomClause cl (clauseOBDD (Equiv.refl _) cl)).isValid
            (Equiv.refl _) (phpCNF n) prev = true := by
          simp [OBDDConjExactStep.isValid, cl, phpTotalityClause_mem_phpCNF, wellOrdered_clauseOBDD, hself]
        have hstep2 : (OBDDConjExactStep.conjEquiv (l - 1) l (totPrefixOBDD n (k + 1) hn)).isValid
            (Equiv.refl _) (phpCNF n) prevC = true := by
          dsimp only [OBDDConjExactStep.isValid]; rw [hget1, hget2]; simp [hT1.2.1, heq_and]
        have hv_tail : obddConjExactStepsValid (Equiv.refl _) (phpCNF n) prev sTail = true := by
          simp only [sTail, obddConjExactStepsValid, OBDDConjExactStep.obdd]
          rw [hstep1]; exact by simpa [prevC] using hstep2
        rw [Nat.zero_add]
        refine ⟨obddConjExactStepsValid_append _ _ stPrev sTail [] hv_prev hv_tail, ?_, ?_, ?_⟩
        · rw [List.length_append]; omega
        · simp [sTail, OBDDConjExactStep.obdd, List.map_append, List.getLast?_append]
        · rw [List.foldl_append, foldl_size_add_init, Nat.succ_mul k]
          have hts : sTail.foldl (fun acc s => acc + s.obdd.size) 0 = ((n + 1) * n + 1) * 5 := by
            simp only [sTail, List.foldl_cons, List.foldl_nil, OBDDConjExactStep.obdd,
              clauseOBDD_size, hT1.1]; omega
          rw [hts]; exact Nat.add_le_add_right hsz_prev _

/-- **Polynomial-Size Deterministic `1-BP(∧)` Refutation of `phpCNF n` (`phpOneBPProof`):**
Every `phpCNF n` admits a valid deterministic `OneBPConjProof (phpCNF n)` of explicit polynomial
branching-program node count `≤ 40 * (n + 2) ^ 5`. -/
theorem oneBP_poly_php_refutation (n : Nat) :
    ∃ P : OneBPConjProof (phpCNF n), P.totalSize ≤ 40 * (n + 2) ^ 5 := by
  by_cases hn0 : n = 0
  · subst hn0
    let s : OneNBPConjStep ((0 + 1) * 0) :=
      .axiomClause (phpTotalityClause 0 ⟨0, Nat.zero_lt_one⟩) (OneNBP.falseConst 0)
    have hs_v : s.Valid (phpCNF 0) [] :=
      ⟨phpTotalityClause_mem_phpCNF 0 ⟨0, Nat.zero_lt_one⟩, wellFormed_oneNBP_falseConst 0, fun _ => rfl⟩
    have hP : oneNBPConjStepsValid (phpCNF 0) [] [s] := ⟨hs_v, trivial⟩
    refine ⟨{ proof := { steps := [s], valid := hP, nonempty := by simp, last_false := rfl }
              allDet := fun st hm => by obtain rfl := List.mem_singleton.mp hm; rfl }, ?_⟩
    change (OneNBP.falseConst 0).size ≤ _
    rw [OneNBP.size_falseConst]; decide
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    let N := (n + 1) * n
    let stTot := totBuildSteps hn (n + 1) 0
    obtain ⟨hvTot, hposTot, hlastTot, hszTot⟩ := totBuildSteps_spec n hn (n + 1) (Nat.succ_pos n) (le_refl _)
    let stInj := injBuildCols hn n 0
    obtain ⟨hvInj, hlastInj, hszInj⟩ := injBuildCols_spec n hn n (le_refl _)
    rcases hlastInj with ⟨h0, _⟩ | ⟨_, hposInj, hlastInj'⟩
    · exact False.elim (hn0 h0)
    · let nbTot := stTot.map exactStepToOneNBP
      let nbInj := (stInj.map exactStepToOneNBP).map (oneNBPShiftStep nbTot.length)
      obtain ⟨hnbTot_v, hnbTot_det⟩ :=
        exactStepsValid_toOneNBP (Equiv.refl _) (phpCNF n) stTot [] (fun _ h => by cases h) hvTot
      obtain ⟨hnbInj_v0, hnbInj_det0⟩ :=
        exactStepsValid_toOneNBP (piHole n hn) (phpCNF n) stInj [] (fun _ h => by cases h) hvInj
      have hnbInj_v : oneNBPConjStepsValid (phpCNF n) (nbTot.map OneNBPConjStep.prog) nbInj := by
        have h1 := oneNBPConjStepsValid_shift (nbTot.map OneNBPConjStep.prog)
          (stInj.map exactStepToOneNBP) [] hnbInj_v0
        simpa [nbInj, List.append_nil, List.length_map] using h1
      let progsTot := nbTot.map OneNBPConjStep.prog
      have hlast_t_nb : progsTot[nbTot.length - 1]? =
          some (obddToOneNBP (totPrefixOBDD n (n + 1) hn)) := by
        let obsTot := stTot.map OBDDConjExactStep.obdd
        have hmp : progsTot = obsTot.map obddToOneNBP := by
          simp only [progsTot, obsTot, nbTot, List.map_map]; congr 1; funext s; cases s <;> rfl
        have hl : obsTot[nbTot.length - 1]? =
            some (totPrefixOBDD n (n + 1) hn) := by
          dsimp only [obsTot]
          rw [list_getLast?_eq_getElem?_sub (by rw [List.length_map]; exact hposTot), List.length_map] at hlastTot
          have hlen_eq : stTot.length = nbTot.length := (List.length_map _).symm
          rw [← hlen_eq]; exact hlastTot
        rw [hmp, List.getElem?_map, hl]; rfl
      let progsAll := (nbTot ++ nbInj).map OneNBPConjStep.prog
      have hlen_tot : nbTot.length = stTot.length := List.length_map _
      have hlen_inj : nbInj.length = stInj.length := by simp [nbInj]
      have hlast_i_nb : progsAll[nbTot.length + nbInj.length - 1]? =
          some (obddToOneNBP (injColsOBDD n n hn)) := by
        let obsInj := stInj.map OBDDConjExactStep.obdd
        have hmp_inj : nbInj.map OneNBPConjStep.prog = obsInj.map obddToOneNBP := by
          simp only [nbInj, obsInj, List.map_map]; congr 1; funext s; cases s <;> rfl
        have hl : obsInj[stInj.length - 1]? =
            some (injColsOBDD n n hn) := by
          dsimp only [obsInj]
          rw [list_getLast?_eq_getElem?_sub (by rw [List.length_map]; exact hposInj), List.length_map] at hlastInj'
          exact hlastInj'
        have hlen_pt : progsTot.length = nbTot.length := List.length_map _
        have hidx_eq : nbTot.length + nbInj.length - 1 = progsTot.length + (stInj.length - 1) := by
          have hadd_sub : ∀ a b, 0 < b → a + b - 1 = a + (b - 1) := fun _ _ hb => by omega
          rw [hlen_pt, hlen_inj]
          exact hadd_sub _ _ hposInj
        have hge_tot : progsTot.length ≤ progsTot.length + (stInj.length - 1) := Nat.le_add_right _ _
        dsimp only [progsAll]
        rw [List.map_append, hidx_eq, List.getElem?_append_right hge_tot, Nat.add_sub_cancel_left,
          hmp_inj, List.getElem?_map, hl]; rfl
      let sFin : OneNBPConjStep N :=
        .conjEquiv (nbTot.length - 1) (nbTot.length + nbInj.length - 1) (OneNBP.falseConst N)
      have hsFin_v : sFin.Valid (phpCNF n) progsAll := by
        have h1 : progsAll[nbTot.length - 1]? =
            some (obddToOneNBP (totPrefixOBDD n (n + 1) hn)) := by
          dsimp only [progsAll]
          have hlt_tot : nbTot.length - 1 < (nbTot.map OneNBPConjStep.prog).length := by
            have hlen_p : (nbTot.map OneNBPConjStep.prog).length = nbTot.length := List.length_map _
            rw [hlen_p]; exact Nat.sub_lt (hlen_tot ▸ hposTot) Nat.one_pos
          rw [List.map_append, List.getElem?_append_left hlt_tot]
          exact hlast_t_nb
        have hT := totPrefixOBDD_spec n (n + 1) hn (le_refl _)
        have hI := injColsOBDD_spec n n hn (le_refl _)
        have hT_nb := obddToOneNBP_spec hT.2.1
        have hI_nb := obddToOneNBP_spec hI.2.1
        refine ⟨_, _, h1, hlast_i_nb, wellFormed_oneNBP_falseConst N, fun x => ?_⟩
        rw [evalOneNBP_falseConst, hT_nb.2.2.2 x, hI_nb.2.2.2 x, hT.2.2 x, hI.2.2 x]
        by_contra htr
        have htr' : (((List.finRange (n + 1)).take (n + 1)).all (fun i => (phpTotalityClause n i).eval x) &&
            ((List.finRange n).take n).all (fun col => (List.finRange (n + 1)).all fun i₁ =>
              ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).all fun i₂ =>
                (phpInjectivityClause n i₁ i₂ col).eval x)) = true :=
          Bool.eq_true_of_not_eq_false fun hf => htr hf.symm
        have htk1 : (List.finRange (n + 1)).take (n + 1) = List.finRange (n + 1) :=
          List.take_of_length_le (by simp)
        have htk2 : (List.finRange n).take n = List.finRange n :=
          List.take_of_length_le (by simp)
        rw [Bool.and_eq_true, htk1, htk2] at htr'
        have hall : (phpCNF n).eval x = true := by
          rw [CNF.eval_eq_true_iff]
          intro c hc
          dsimp only [phpCNF] at hc
          rcases List.mem_append.mp hc with htot | hinj
          · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
            exact (List.all_eq_true.mp htr'.1) i (List.mem_finRange i)
          · obtain ⟨i₁, _, hc1⟩ := List.mem_flatMap.mp hinj
            obtain ⟨i₂, hi2, hc2⟩ := List.mem_flatMap.mp hc1
            obtain ⟨col, _, rfl⟩ := List.mem_map.mp hc2
            have h12 : i₁.val < i₂.val := (decide_eq_true_iff.mp (List.mem_filter.mp hi2).2)
            have hcol := (List.all_eq_true.mp htr'.2) col (List.mem_finRange col)
            have hi1 := (List.all_eq_true.mp hcol) i₁ (List.mem_finRange i₁)
            exact (List.all_eq_true.mp hi1) i₂ (List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true h12⟩)
        have hf := phpCNF_unsat n x
        rw [hall] at hf; cases hf
      have hv_tot_nb : oneNBPConjStepsValid (phpCNF n) [] (nbTot ++ nbInj) :=
        oneNBPConjStepsValid_append nbTot nbInj [] hnbTot_v hnbInj_v
      have hv_all : oneNBPConjStepsValid (phpCNF n) [] ((nbTot ++ nbInj) ++ [sFin]) :=
        oneNBPConjStepsValid_append (nbTot ++ nbInj) [sFin] [] hv_tot_nb
          (by change sFin.Valid (phpCNF n) progsAll ∧ True; exact ⟨hsFin_v, trivial⟩)
      have hallDet : ∀ st ∈ ((nbTot ++ nbInj) ++ [sFin]), st.prog.isDet = true := by
        intro st hst
        rcases List.mem_append.mp hst with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · exact hnbTot_det st h1
          · obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp h2
            rw [oneNBPShiftStep_prog]; exact hnbInj_det0 s0 hs0
        · obtain rfl := List.mem_singleton.mp h3
          exact OneNBP.isDet_falseConst N
      let pf : OneNBPConjProof (phpCNF n) :=
        { steps := (nbTot ++ nbInj) ++ [sFin]
          valid := hv_all
          nonempty := by simp
          last_false := by simp [OneNBPConjStep.prog, sFin, N] }
      refine ⟨{ proof := pf, allDet := hallDet }, ?_⟩
      change ((nbTot ++ nbInj) ++ [sFin]).foldl (fun acc s => acc + s.prog.size) 0 ≤ 40 * (n + 2) ^ 5
      rw [List.foldl_append, foldl_size_add_init, List.foldl_append, foldl_size_add_init]
      have hsz_t : nbTot.foldl (fun acc s => acc + s.prog.size) 0 ≤ (n + 1) * ((N + 1) * 5) := by
        dsimp only [nbTot]; rw [exactStepsToOneNBP_size]; exact hszTot
      have hsz_i : nbInj.foldl (fun acc s => acc + s.prog.size) 0 ≤ n * ((n * n + 1) * ((N + 1) * 6)) := by
        dsimp only [nbInj]; rw [oneNBPShiftSteps_size, exactStepsToOneNBP_size]; exact hszInj
      have hsz_f : ([sFin] : List (OneNBPConjStep N)).foldl (fun acc s => acc + s.prog.size) 0 = 1 := by
        simp [OneNBPConjStep.prog, sFin]
      rw [hsz_f]
      have hN1 : N + 1 ≤ (n + 2) ^ 2 := by dsimp [N]; nlinarith
      have hnn1 : n * n + 1 ≤ (n + 2) ^ 2 := by nlinarith
      have hn2 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow 5 _ (by omega)
      have hb1 : (n + 1) * ((N + 1) * 5) ≤ 5 * (n + 2) ^ 5 := by
        have hp1 : (n + 1) * (N + 1) ≤ (n + 2) ^ 3 := by
          calc (n + 1) * (N + 1) ≤ (n + 2) * (n + 2) ^ 2 := Nat.mul_le_mul (by omega) hN1
            _ = (n + 2) ^ 3 := by ring
        have hp2 : (n + 2) ^ 3 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        nlinarith
      have hb2 : n * ((n * n + 1) * ((N + 1) * 6)) ≤ 6 * (n + 2) ^ 5 := by
        have hp : n * (n * n + 1) * (N + 1) ≤ (n + 2) ^ 5 := by
          calc n * (n * n + 1) * (N + 1) ≤ (n + 2) * (n + 2) ^ 2 * (n + 2) ^ 2 :=
                Nat.mul_le_mul (Nat.mul_le_mul (by omega) hnn1) hN1
            _ = (n + 2) ^ 5 := by ring
        calc n * ((n * n + 1) * ((N + 1) * 6)) = (n * (n * n + 1) * (N + 1)) * 6 := by ring
          _ ≤ (n + 2) ^ 5 * 6 := Nat.mul_le_mul_right 6 hp
          _ = 6 * (n + 2) ^ 5 := by ring
      calc nbTot.foldl (fun acc s => acc + s.prog.size) 0 +
            nbInj.foldl (fun acc s => acc + s.prog.size) 0 + 1
          ≤ 5 * (n + 2) ^ 5 + 6 * (n + 2) ^ 5 + (n + 2) ^ 5 :=
            Nat.add_le_add (Nat.add_le_add (hsz_t.trans hb1) (hsz_i.trans hb2)) hn2
        _ ≤ 40 * (n + 2) ^ 5 := by ring_nf; omega

/-- **`OBDD(∧, reorder)` Does Not `p`-Simulate `1-BP(∧)` (`not_obddReorderConj_p_simulates_oneBP`,
Itsykson–Knop–Romashchenko–Sokolov 2020, `doi:10.1017/jsl.2019.53`):**
`phpCNF n` admits an `O(n ^ 5)` deterministic `1-BP(∧)` refutation while every `OBDD(∧, reorder)`
refutation requires `≥ 2 ^ (n / 512)` OBDD nodes. -/
theorem not_obddReorderConj_p_simulates_oneBP :
    ¬ PSimulates obddReorderConjSystem oneBPConjSystem := by
  rintro ⟨c, d, hsim⟩
  let C : Nat := 100 * 512 ^ 5
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (5 * d) (c * C ^ d)
  let n := 512 * m
  obtain ⟨P1, hP1⟩ := oneBP_poly_php_refutation n
  obtain ⟨Pob, hPob⟩ := hsim P1
  have hlb := obddReorderConj_php_exp_lb Pob
  have hdiv : n / 512 = m := by dsimp [n]; omega
  rw [hdiv] at hlb
  have hcnf := cnfSize_phpCNF_le n
  have hn_le : n + 2 ≤ 512 * (m + 2) := by dsimp [n]; omega
  have hbase : P1.totalSize + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ C * (m + 2) ^ 5 := by
    have h1 : (n + 2) ^ 5 ≤ 512 ^ 5 * (m + 2) ^ 5 := by
      calc (n + 2) ^ 5 ≤ (512 * (m + 2)) ^ 5 := Nat.pow_le_pow_left hn_le 5
        _ = 512 ^ 5 * (m + 2) ^ 5 := Nat.mul_pow 512 (m + 2) 5
    have h2 : cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 60 * (n + 2) ^ 5 := by
      have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 5 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have hcb : (n + 2) ^ 3 ≤ (n + 2) ^ 5 :=
        Nat.pow_le_pow_right (by omega) (by decide)
      have h3 : cnfSize (phpCNF n) ≤ 4 * (n + 2) ^ 3 := by nlinarith
      have h4 : (n + 1) * n + 2 ≤ 2 * (n + 2) ^ 2 := by nlinarith
      nlinarith
    have h3 : P1.totalSize + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 100 * (n + 2) ^ 5 := by omega
    calc _ ≤ 100 * (512 ^ 5 * (m + 2) ^ 5) := h3.trans (Nat.mul_le_mul_left 100 h1)
      _ = C * (m + 2) ^ 5 := by dsimp [C]; ring
  have hPob' : Pob.totalSize ≤ c * (P1.totalSize + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ d := hPob
  have hpow : c * (P1.totalSize + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ d ≤
      (c * C ^ d) * (m + 2) ^ (5 * d) := by
    calc _ ≤ c * (C * (m + 2) ^ 5) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase d)
      _ = (c * C ^ d) * (m + 2) ^ (5 * d) := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring
  omega

/-- **Strict `p`-Simulation Separation `OBDD(∧, reorder) ⊊_p 1-BP(∧)`
(`obddReorderConj_strictly_weaker_than_oneBP`):**
Deterministic `1-BP(∧)` `p`-simulates `OBDD(∧, reorder)` with zero node-count overhead, while
`OBDD(∧, reorder)` cannot `p`-simulate `1-BP(∧)`. -/
theorem obddReorderConj_strictly_weaker_than_oneBP :
    PSimulates oneBPConjSystem obddReorderConjSystem ∧
    ¬ PSimulates obddReorderConjSystem oneBPConjSystem := by
  refine ⟨⟨1, 1, fun {n cnf} P => ⟨obddReorderConj_embeds_in_oneBPConj P, ?_⟩⟩,
    not_obddReorderConj_p_simulates_oneBP⟩
  show (obddReorderConj_embeds_in_oneBPConj P).totalSize ≤
    1 * (P.totalSize + cnfSize cnf + n + 2) ^ 1
  rw [(obddReorderConj_embeds_in_oneBPConj_size P).1, Nat.pow_one, Nat.one_mul]
  omega


/-! ## Section 2: Bounded-Projection `OBDD(∧, ∃_{≤ k}, reorder)` Exponential Lower Bound

Formalizes dynamic `OBDD(∧, ∃_{≤ k}, reorder)` refutations (Buss, Itsykson, Knop, Riazanov, &
Sokolov 2021, `doi:10.1145/3468855`) allowing exact conjunction, adjacent-swap reordering, and
existential projection on at most `k` distinct variables across the entire proof, proves soundness,
and establishes an unconditional `2 ^ (n / 64000000)` node-count lower bound on expander Tseitin
formulas for every `k ≤ n / 20`. -/

/-- A single inference step in a bounded-projection dynamic `OBDD(∧, ∃_{≤ k}, reorder)` proof:
clause axiom introduction, exact same-order conjunction, exact same-order existential projection
on a single variable `v`, or exact adjacent-swap reordering. -/
inductive OBDDBoundedProjStep (n : Nat) where
  | axiomClause (ord : Equiv.Perm (Fin n)) (c : Clause n) (D : OBDD n)
  | conjEquiv (ord : Equiv.Perm (Fin n)) (i j : Nat) (D : OBDD n)
  | projEquiv (ord : Equiv.Perm (Fin n)) (i : Nat) (v : Fin n) (D : OBDD n)
  | reorderAdj (ord : Equiv.Perm (Fin n)) (i : Nat) (k : Nat) (hk : k + 1 < n) (D : OBDD n)

/-- The ordered OBDD line produced by a bounded-projection step. -/
def OBDDBoundedProjStep.line {n : Nat} : OBDDBoundedProjStep n → OrderedOBDD n
  | .axiomClause ord _ D => ⟨ord, D⟩
  | .conjEquiv ord _ _ D => ⟨ord, D⟩
  | .projEquiv ord _ _ D => ⟨ord, D⟩
  | .reorderAdj ord _ _ _ D => ⟨ord, D⟩

/-- The underlying OBDD produced by a bounded-projection step. -/
def OBDDBoundedProjStep.obdd {n : Nat} (s : OBDDBoundedProjStep n) : OBDD n := s.line.obdd

/-- Executable Boolean validity checker for a single `OBDDBoundedProjStep` against `cnf` and the
list of previously derived ordered OBDD lines `prev`. -/
def OBDDBoundedProjStep.isValid {n : Nat} (cnf : CNF n) (prev : List (OrderedOBDD n)) :
    OBDDBoundedProjStep n → Bool
  | .axiomClause ord c D =>
      decide (c ∈ cnf) && WellOrderedOBDD ord D && obddEquivSameOrder ord (clauseOBDD ord c) D
  | .conjEquiv ord i j D =>
      match prev[i]?, prev[j]? with
      | some L₁, some L₂ =>
          permEqBool L₁.ord ord && permEqBool L₂.ord ord && WellOrderedOBDD ord D &&
            obddEquivSameOrder ord (obddAnd ord L₁.obdd L₂.obdd) D
      | _, _ => false
  | .projEquiv ord i v D =>
      match prev[i]? with
      | some L₁ =>
          permEqBool L₁.ord ord && WellOrderedOBDD ord D &&
            obddEquivSameOrder ord (obddExists ord v L₁.obdd) D
      | none => false
  | .reorderAdj ord i k hk D =>
      match prev[i]? with
      | some L₁ =>
          permEqBool (swapAdjOrder L₁.ord k hk) ord && WellOrderedOBDD ord D &&
            checkAdjSwapEquiv L₁.ord k hk L₁.obdd D
      | none => false

/-- Sequential validity checker for a list of bounded-projection dynamic OBDD proof steps. -/
def obddBoundedProjStepsValid {n : Nat} (cnf : CNF n) :
    List (OrderedOBDD n) → List (OBDDBoundedProjStep n) → Bool
  | _, [] => true
  | prev, s :: rest => s.isValid cnf prev && obddBoundedProjStepsValid cnf (prev ++ [s.line]) rest

/-- The list of variables existentially projected across a sequence of `OBDDBoundedProjStep`s. -/
def projectedVars {n : Nat} : List (OBDDBoundedProjStep n) → List (Fin n)
  | [] => []
  | .projEquiv _ _ v _ :: rest => v :: projectedVars rest
  | _ :: rest => projectedVars rest

/-- A bounded-projection dynamic `OBDD(∧, ∃_{≤ k}, reorder)` refutation of `cnf`: a valid sequence
of clause axioms, exact conjunctions, adjacent-swap reorderings, and existential projections
touching at most `k` distinct variables, ending in `OBDD.falseConst n`. -/
structure OBDDBoundedProjReorderProof {n : Nat} (k : Nat) (cnf : CNF n) where
  steps : List (OBDDBoundedProjStep n)
  valid : obddBoundedProjStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst n
  proj_bound : (projectedVars steps).toFinset.card ≤ k

/-- Total OBDD node count across all steps of an `OBDDBoundedProjReorderProof`. -/
def OBDDBoundedProjReorderProof.totalSize {n k : Nat} {cnf : CNF n}
    (P : OBDDBoundedProjReorderProof k cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0

private theorem bp_foldl_size_ge_elem {n : Nat} :
    ∀ (ls : List (OBDDBoundedProjStep n)) (acc : Nat) (s : OBDDBoundedProjStep n),
      s ∈ ls → acc + s.obdd.size ≤ ls.foldl (fun a t => a + t.obdd.size) acc
  | [], _, _, h => by cases h
  | t :: ts, acc, s, hs => by
      simp only [List.foldl_cons]
      have hmono : ∀ (l : List (OBDDBoundedProjStep n)) (a b : Nat),
          a ≤ b → a ≤ l.foldl (fun x y => x + y.obdd.size) b := by
        intro l; induction l with
        | nil => intro _ _ h; exact h
        | cons u us ih => intro a b h; exact ih a (b + u.obdd.size) (by omega)
      rcases List.mem_cons.mp hs with rfl | hmem
      · exact hmono ts _ _ (Nat.le_refl _)
      · have ih := bp_foldl_size_ge_elem ts (acc + t.obdd.size) s hmem
        omega

private theorem bp_wellOrdered_of_valid {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (OBDDBoundedProjStep n)) (prev : List (OrderedOBDD n)),
      (∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true) →
      obddBoundedProjStepsValid cnf prev steps = true →
      ∀ L ∈ prev ++ steps.map OBDDBoundedProjStep.line, WellOrderedOBDD L.ord L.obdd = true
  | [], prev, hprev, _, L, hL => by simpa using hprev L (by simpa using hL)
  | s :: rest, prev, hprev, hv, L, hL => by
      simp only [obddBoundedProjStepsValid, Bool.and_eq_true] at hv
      have hswo : WellOrderedOBDD s.line.ord s.line.obdd = true := by
        cases s with
        | axiomClause ord c D =>
            simp only [OBDDBoundedProjStep.isValid, Bool.and_eq_true] at hv
            exact hv.1.1.2
        | conjEquiv ord i j D =>
            dsimp only [OBDDBoundedProjStep.isValid] at hv
            rcases h1 : prev[i]? with _ | L₁
            · rw [h1] at hv; cases hv.1
            · rcases h2 : prev[j]? with _ | L₂
              · rw [h1, h2] at hv; cases hv.1
              · rw [h1, h2] at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1.2
        | projEquiv ord i v D =>
            dsimp only [OBDDBoundedProjStep.isValid] at hv
            rcases h1 : prev[i]? with _ | L₁
            · rw [h1] at hv; cases hv.1
            · rw [h1] at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1.2
        | reorderAdj ord i k hk D =>
            dsimp only [OBDDBoundedProjStep.isValid] at hv
            rcases h1 : prev[i]? with _ | L₁
            · rw [h1] at hv; cases hv.1
            · rw [h1] at hv; simp only [Bool.and_eq_true] at hv; exact hv.1.1.2
      have hprev' : ∀ M ∈ prev ++ [s.line], WellOrderedOBDD M.ord M.obdd = true := by
        intro M hM
        rcases List.mem_append.mp hM with h1 | h2
        · exact hprev M h1
        · obtain rfl := List.mem_singleton.mp h2; exact hswo
      have hih := bp_wellOrdered_of_valid rest (prev ++ [s.line]) hprev' hv.2 L
        (by simpa [List.append_assoc] using hL)
      exact hih

private theorem bp_step_sound {n : Nat} {cnf : CNF n} {prev : List (OrderedOBDD n)}
    {s : OBDDBoundedProjStep n} {x : Assignment n}
    (hwo : ∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true)
    (hprev : ∀ L ∈ prev, evalOBDD L.obdd x = true)
    (hcnf : cnf.eval x = true) (hv : s.isValid cnf prev = true) :
    evalOBDD s.line.obdd x = true := by
  cases s with
  | axiomClause ord c D =>
      simp only [OBDDBoundedProjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have heq := (obddEquivSameOrder_iff (wellOrdered_clauseOBDD ord c) hv.1.2).mp hv.2 x
      dsimp only [OBDDBoundedProjStep.line]
      rw [← heq, evalOBDD_clauseOBDD]
      exact (CNF.eval_eq_true_iff cnf x).mp hcnf c hv.1.1
  | conjEquiv ord i j D =>
      dsimp only [OBDDBoundedProjStep.isValid] at hv
      rcases h1 : prev[i]? with _ | L₁
      · rw [h1] at hv; cases hv
      · rcases h2 : prev[j]? with _ | L₂
        · rw [h1, h2] at hv; cases hv
        · rw [h1, h2] at hv
          simp only [Bool.and_eq_true] at hv
          have ho1 : L₁.ord = ord := (permEqBool_iff L₁.ord ord).mp hv.1.1.1
          have ho2 : L₂.ord = ord := (permEqBool_iff L₂.ord ord).mp hv.1.1.2
          have hw1 : WellOrderedOBDD ord L₁.obdd = true := ho1 ▸ hwo L₁ (List.mem_of_getElem? h1)
          have hw2 : WellOrderedOBDD ord L₂.obdd = true := ho2 ▸ hwo L₂ (List.mem_of_getElem? h2)
          obtain ⟨hwA, _, hevA⟩ := obddAnd_spec hw1 hw2
          have heq := (obddEquivSameOrder_iff hwA hv.1.2).mp hv.2 x
          dsimp only [OBDDBoundedProjStep.line]
          rw [← heq, hevA x, hprev L₁ (List.mem_of_getElem? h1),
            hprev L₂ (List.mem_of_getElem? h2)]; rfl
  | projEquiv ord i v D =>
      dsimp only [OBDDBoundedProjStep.isValid] at hv
      rcases h1 : prev[i]? with _ | L₁
      · rw [h1] at hv; cases hv
      · rw [h1] at hv
        simp only [Bool.and_eq_true] at hv
        have ho1 : L₁.ord = ord := (permEqBool_iff L₁.ord ord).mp hv.1.1
        have hw1 : WellOrderedOBDD ord L₁.obdd = true := ho1 ▸ hwo L₁ (List.mem_of_getElem? h1)
        have hwE := (obddExists_spec hw1 v).1
        have heq := (obddEquivSameOrder_iff hwE hv.1.2).mp hv.2 x
        dsimp only [OBDDBoundedProjStep.line]
        rw [← heq]
        exact evalOBDD_imp_obddExists hw1 v (hprev L₁ (List.mem_of_getElem? h1))
  | reorderAdj ord i k hk D =>
      dsimp only [OBDDBoundedProjStep.isValid] at hv
      rcases h1 : prev[i]? with _ | L₁
      · rw [h1] at hv; cases hv
      · rw [h1] at hv
        simp only [Bool.and_eq_true] at hv
        have ho : swapAdjOrder L₁.ord k hk = ord := (permEqBool_iff _ _).mp hv.1.1
        have hw1 : WellOrderedOBDD L₁.ord L₁.obdd = true := hwo L₁ (List.mem_of_getElem? h1)
        have heq := (checkAdjSwapEquiv_iff k hk hw1 (ho ▸ hv.1.2)).mp hv.2 x
        dsimp only [OBDDBoundedProjStep.line]
        rw [← heq]; exact hprev L₁ (List.mem_of_getElem? h1)

/-- **Soundness of Bounded-Projection Dynamic `OBDD(∧, ∃_{≤ k}, reorder)`:**
Every CNF admitting an `OBDDBoundedProjReorderProof k cnf` is unsatisfiable. -/
theorem obddBoundedProjReorder_sound {n k : Nat} {cnf : CNF n}
    (P : OBDDBoundedProjReorderProof k cnf) : cnf.Unsatisfiable := by
  intro x
  cases hcnf : cnf.eval x with
  | false => rfl
  | true =>
      exfalso
      have hall : ∀ (steps : List (OBDDBoundedProjStep n)) (prev : List (OrderedOBDD n)),
          (∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true) →
          (∀ L ∈ prev, evalOBDD L.obdd x = true) →
          obddBoundedProjStepsValid cnf prev steps = true →
          ∀ L ∈ prev ++ steps.map OBDDBoundedProjStep.line, evalOBDD L.obdd x = true := by
        intro steps; induction steps with
        | nil => intro prev _ hprev _ L hL; exact hprev L (by simpa using hL)
        | cons s rest ih =>
            intro prev hwo hprev hv L hL
            simp only [obddBoundedProjStepsValid, Bool.and_eq_true] at hv
            have hsat : evalOBDD s.line.obdd x = true := bp_step_sound hwo hprev hcnf hv.1
            have hwo' : ∀ M ∈ prev ++ [s.line], WellOrderedOBDD M.ord M.obdd = true :=
              fun M hM => bp_wellOrdered_of_valid (cnf := cnf) [s] prev hwo
                (by simp [obddBoundedProjStepsValid, hv.1]) M (by simpa using hM)
            have hprev' : ∀ M ∈ prev ++ [s.line], evalOBDD M.obdd x = true := fun M hM => by
              rcases List.mem_append.mp hM with h1 | h2
              · exact hprev M h1
              · obtain rfl := List.mem_singleton.mp h2; exact hsat
            exact ih (prev ++ [s.line]) hwo' hprev' hv.2 L (by simpa [List.append_assoc] using hL)
      have hlast_mem : (P.steps.getLast P.nonempty).line ∈
          [] ++ P.steps.map OBDDBoundedProjStep.line := by
        simp only [List.nil_append]
        exact List.mem_map.mpr ⟨P.steps.getLast P.nonempty, List.getLast_mem P.nonempty, rfl⟩
      have hlast_t := hall P.steps [] (fun _ h => by cases h) (fun _ h => by cases h)
        P.valid _ hlast_mem
      change evalOBDD (P.steps.getLast P.nonempty).obdd x = true at hlast_t
      rw [P.last_false, evalOBDD_falseConst] at hlast_t; cases hlast_t

private def bpCleanStepAnc {n : Nat} (isClean : Clause n → Bool) (prevAnc : List (CNF n)) :
    OBDDBoundedProjStep n → CNF n
  | .axiomClause _ c _ => if isClean c then [c] else []
  | .conjEquiv _ i j _ => prevAnc.getD i [] ++ prevAnc.getD j []
  | .projEquiv _ i _ _ => prevAnc.getD i []
  | .reorderAdj _ i _ _ _ => prevAnc.getD i []

private def bpCleanAncList {n : Nat} (isClean : Clause n → Bool) :
    List (CNF n) → List (OBDDBoundedProjStep n) → List (CNF n)
  | acc, [] => acc
  | acc, s :: rest => bpCleanAncList isClean (acc ++ [bpCleanStepAnc isClean acc s]) rest

private theorem bpCleanAncList_spec {n : Nat} (cnf : CNF n) (Vproj : Finset (Fin n)) :
    let isClean : Clause n → Bool := fun c => c.all fun l => !decide (l.var ∈ Vproj)
    let Fdirty : CNF n := cnf.filter fun c => !isClean c
    ∀ (steps : List (OBDDBoundedProjStep n)) (prev : List (OrderedOBDD n))
      (prevAnc : List (CNF n)),
      prevAnc.length = prev.length →
      (∀ v ∈ projectedVars steps, v ∈ Vproj) →
      (∀ t (ht : t < prev.length),
        WellOrderedOBDD (prev[t]).ord (prev[t]).obdd = true ∧
        (∀ c ∈ prevAnc.getD t [], c ∈ cnf ∧ isClean c = true) ∧
        (∀ x, (prevAnc.getD t [] ++ Fdirty).eval x = true → evalOBDD (prev[t]).obdd x = true) ∧
        (∀ x, evalOBDD (prev[t]).obdd x = true → (prevAnc.getD t []).eval x = true)) →
      obddBoundedProjStepsValid cnf prev steps = true →
      let allL := prev ++ steps.map OBDDBoundedProjStep.line
      let allA := bpCleanAncList isClean prevAnc steps
      allA.length = allL.length ∧
      (∀ t (ht : t < steps.length),
        allA.getD (prev.length + t) [] =
          bpCleanStepAnc isClean (allA.take (prev.length + t)) (steps[t])) ∧
      (∀ t (ht : t < allL.length),
        WellOrderedOBDD (allL[t]).ord (allL[t]).obdd = true ∧
        (∀ c ∈ allA.getD t [], c ∈ cnf ∧ isClean c = true) ∧
        (∀ x, (allA.getD t [] ++ Fdirty).eval x = true → evalOBDD (allL[t]).obdd x = true) ∧
        (∀ x, evalOBDD (allL[t]).obdd x = true → (allA.getD t []).eval x = true)) := by
  intro isClean Fdirty steps
  induction steps with
  | nil =>
      intro prev prevAnc hlen _ hinv _
      refine ⟨by simpa [bpCleanAncList] using hlen, (fun _ ht => by cases ht), ?_⟩
      simpa [bpCleanAncList] using hinv
  | cons s rest ih =>
      intro prev prevAnc hlen hproj hinv hv
      simp only [obddBoundedProjStepsValid, Bool.and_eq_true] at hv
      let Snew := bpCleanStepAnc isClean prevAnc s
      have hs_props :
          WellOrderedOBDD s.line.ord s.line.obdd = true ∧
          (∀ c ∈ Snew, c ∈ cnf ∧ isClean c = true) ∧
          (∀ x, (Snew ++ Fdirty).eval x = true → evalOBDD s.line.obdd x = true) ∧
          (∀ x, evalOBDD s.line.obdd x = true → Snew.eval x = true) := by
        cases s with
        | axiomClause ord c D =>
            simp only [OBDDBoundedProjStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have heq := (obddEquivSameOrder_iff (wellOrdered_clauseOBDD ord c) hv.1.1.2).mp hv.1.2
            dsimp only [OBDDBoundedProjStep.line]
            refine ⟨hv.1.1.2, ?_, ?_, ?_⟩
            · intro d hd; dsimp only [Snew, bpCleanStepAnc] at hd
              split_ifs at hd with hc
              · obtain rfl := List.mem_singleton.mp hd; exact ⟨hv.1.1.1, hc⟩
              · cases hd
            · intro x hx
              rw [← heq x, evalOBDD_clauseOBDD]
              have hx' := (CNF.eval_eq_true_iff _ x).mp hx
              dsimp only [Snew, bpCleanStepAnc] at hx'
              cases hc : isClean c with
              | true =>
                  simp only [hc, ↓reduceIte] at hx'
                  exact hx' c (List.mem_append_left _ List.mem_cons_self)
              | false =>
                  exact hx' c (List.mem_append_right _
                    (List.mem_filter.mpr ⟨hv.1.1.1, by simp [hc]⟩))
            · intro x hx
              rw [← heq x, evalOBDD_clauseOBDD] at hx
              dsimp only [Snew, bpCleanStepAnc]
              split_ifs
              · simp [CNF.eval, hx]
              · rfl
        | conjEquiv ord i j D =>
            dsimp only [OBDDBoundedProjStep.isValid] at hv
            rcases h1 : prev[i]? with _ | L₁
            · rw [h1] at hv; cases hv.1
            · rcases h2 : prev[j]? with _ | L₂
              · rw [h1, h2] at hv; cases hv.1
              · rw [h1, h2] at hv; simp only [Bool.and_eq_true] at hv
                have hi : i < prev.length := (List.getElem?_eq_some_iff.mp h1).1
                have hj : j < prev.length := (List.getElem?_eq_some_iff.mp h2).1
                have hL1 : prev[i] = L₁ := (List.getElem?_eq_some_iff.mp h1).2
                have hL2 : prev[j] = L₂ := (List.getElem?_eq_some_iff.mp h2).2
                have h1p := hinv i hi; rw [hL1] at h1p
                have h2p := hinv j hj; rw [hL2] at h2p
                have ho1 : L₁.ord = ord := (permEqBool_iff _ _).mp hv.1.1.1.1
                have ho2 : L₂.ord = ord := (permEqBool_iff _ _).mp hv.1.1.1.2
                obtain ⟨hwA, _, hevA⟩ := obddAnd_spec (ho1 ▸ h1p.1) (ho2 ▸ h2p.1)
                have heq := (obddEquivSameOrder_iff hwA hv.1.1.2).mp hv.1.2
                dsimp only [OBDDBoundedProjStep.line]
                refine ⟨hv.1.1.2, fun c hc => ?_, fun x hx => ?_, fun x hx => ?_⟩
                · rcases List.mem_append.mp hc with h | h
                  · exact h1p.2.1 c h
                  · exact h2p.2.1 c h
                · rw [CNF.eval_eq_true_iff] at hx
                  have hx1 : (prevAnc.getD i [] ++ Fdirty).eval x = true :=
                    (CNF.eval_eq_true_iff _ x).mpr fun c hc => hx c (by
                      rcases List.mem_append.mp hc with h | h
                      · exact List.mem_append_left _ (List.mem_append_left _ h)
                      · exact List.mem_append_right _ h)
                  have hx2 : (prevAnc.getD j [] ++ Fdirty).eval x = true :=
                    (CNF.eval_eq_true_iff _ x).mpr fun c hc => hx c (by
                      rcases List.mem_append.mp hc with h | h
                      · exact List.mem_append_left _ (List.mem_append_right _ h)
                      · exact List.mem_append_right _ h)
                  rw [← heq x, hevA x, h1p.2.2.1 x hx1, h2p.2.2.1 x hx2]; rfl
                · rw [← heq x, hevA x, Bool.and_eq_true] at hx
                  rw [CNF.eval_eq_true_iff]; intro c hc
                  rcases List.mem_append.mp hc with h | h
                  · exact (CNF.eval_eq_true_iff _ x).mp (h1p.2.2.2 x hx.1) c h
                  · exact (CNF.eval_eq_true_iff _ x).mp (h2p.2.2.2 x hx.2) c h
        | projEquiv ord i v D =>
            dsimp only [OBDDBoundedProjStep.isValid] at hv
            rcases h1 : prev[i]? with _ | L₁
            · rw [h1] at hv; cases hv.1
            · rw [h1] at hv; simp only [Bool.and_eq_true] at hv
              have hi : i < prev.length := (List.getElem?_eq_some_iff.mp h1).1
              have hL1 : prev[i] = L₁ := (List.getElem?_eq_some_iff.mp h1).2
              have h1p := hinv i hi; rw [hL1] at h1p
              have ho1 : L₁.ord = ord := (permEqBool_iff _ _).mp hv.1.1.1
              have hw1 : WellOrderedOBDD ord L₁.obdd = true := ho1 ▸ h1p.1
              obtain ⟨hwE, _, hevE⟩ := obddExists_spec hw1 v
              have heq := (obddEquivSameOrder_iff hwE hv.1.1.2).mp hv.1.2
              have hvV : v ∈ Vproj := hproj v List.mem_cons_self
              dsimp only [OBDDBoundedProjStep.line]
              refine ⟨hv.1.1.2, h1p.2.1, fun x hx => ?_, fun x hx => ?_⟩
              · rw [← heq x]
                exact evalOBDD_imp_obddExists hw1 v (h1p.2.2.1 x hx)
              · rw [← heq x, hevE x, Bool.or_eq_true] at hx
                have hupd : ∀ (b : Bool), (prevAnc.getD i []).eval (Function.update x v b) = true →
                    (prevAnc.getD i []).eval x = true := fun b hb => by
                  rw [CNF.eval_eq_true_iff] at hb ⊢; intro c hc
                  have hcl := (h1p.2.1 c hc).2
                  have hce : c.eval (Function.update x v b) = c.eval x := by
                    dsimp only [Clause.eval]
                    have hall : ∀ l ∈ c, l.eval (Function.update x v b) = l.eval x := fun l hl => by
                      have hnin : l.var ∉ Vproj := by
                        have := List.all_eq_true.mp hcl l hl
                        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
                        exact this
                      have hne : l.var ≠ v := fun e => hnin (e ▸ hvV)
                      simp [Lit.eval, Function.update, hne]
                    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
                    exact ⟨fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [← hall l hl]⟩,
                      fun ⟨l, hl, h⟩ => ⟨l, hl, by rwa [hall l hl]⟩⟩
                  rw [← hce]; exact hb c hc
                rcases hx with h0 | h1'
                · exact hupd false (h1p.2.2.2 _ h0)
                · exact hupd true (h1p.2.2.2 _ h1')
        | reorderAdj ord i k hk D =>
            dsimp only [OBDDBoundedProjStep.isValid] at hv
            rcases h1 : prev[i]? with _ | L₁
            · rw [h1] at hv; cases hv.1
            · rw [h1] at hv; simp only [Bool.and_eq_true] at hv
              have hi : i < prev.length := (List.getElem?_eq_some_iff.mp h1).1
              have hL1 : prev[i] = L₁ := (List.getElem?_eq_some_iff.mp h1).2
              have h1p := hinv i hi; rw [hL1] at h1p
              have ho : swapAdjOrder L₁.ord k hk = ord := (permEqBool_iff _ _).mp hv.1.1.1
              have heq := (checkAdjSwapEquiv_iff k hk h1p.1 (ho ▸ hv.1.1.2)).mp hv.1.2
              dsimp only [OBDDBoundedProjStep.line]
              refine ⟨hv.1.1.2, h1p.2.1, fun x hx => ?_, fun x hx => ?_⟩
              · rw [← heq x]; exact h1p.2.2.1 x hx
              · rw [← heq x] at hx; exact h1p.2.2.2 x hx
      have hproj_rest : ∀ v ∈ projectedVars rest, v ∈ Vproj := fun v hv' =>
        hproj v (by cases s <;> simp only [projectedVars] <;>
          first | exact hv' | exact List.mem_cons_of_mem _ hv')
      let curL := prev ++ [s.line]
      have hinv' : ∀ t (ht : t < curL.length),
          WellOrderedOBDD (curL[t]).ord (curL[t]).obdd = true ∧
          (∀ c ∈ (prevAnc ++ [Snew]).getD t [], c ∈ cnf ∧ isClean c = true) ∧
          (∀ x, ((prevAnc ++ [Snew]).getD t [] ++ Fdirty).eval x = true →
            evalOBDD (curL[t]).obdd x = true) ∧
          (∀ x, evalOBDD (curL[t]).obdd x = true →
            ((prevAnc ++ [Snew]).getD t []).eval x = true) := fun t ht => by
        simp only [curL, List.length_append, List.length_singleton] at ht
        by_cases hlt : t < prev.length
        · have hgetL : curL[t] = prev[t] := List.getElem_append_left hlt
          have hgetA : (prevAnc ++ [Snew]).getD t [] = prevAnc.getD t [] := by
            simp only [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by omega : t < prevAnc.length)]
          rw [hgetL, hgetA]; exact hinv t hlt
        · have heq : t = prev.length := by omega
          subst heq
          have hgetL : curL[prev.length] = s.line := by simp [curL]
          have hgetA : (prevAnc ++ [Snew]).getD prev.length [] = Snew := by
            simp [List.getD_eq_getElem?_getD, hlen]
          rw [hgetL, hgetA]; exact hs_props
      have hih := ih (prev ++ [s.line]) (prevAnc ++ [Snew])
        (by simp [hlen]) hproj_rest hinv' hv.2
      have hpref_keep : ∀ (l : List (OBDDBoundedProjStep n)) (acc : List (CNF n)),
          (bpCleanAncList isClean acc l).take acc.length = acc := by
        intro l; induction l with
        | nil => intro acc; simp [bpCleanAncList]
        | cons u us ihu =>
            intro acc
            have h1 := ihu (acc ++ [bpCleanStepAnc isClean acc u])
            have h2 := congrArg (List.take acc.length) h1
            simp only [List.take_take, List.length_append, List.length_singleton,
              Nat.min_eq_left (Nat.le_succ acc.length), List.take_left] at h2
            exact h2
      have hpref_getD : ∀ (l : List (OBDDBoundedProjStep n)) (acc : List (CNF n)) (k : Nat),
          k < acc.length → (bpCleanAncList isClean acc l).getD k [] = acc.getD k [] := by
        intro l acc k hk
        have htk := hpref_keep l acc
        simp only [List.getD_eq_getElem?_getD]
        let xs := (bpCleanAncList isClean acc l).take acc.length
        have h1 : xs[k]? = acc[k]? := congrArg (fun ys => ys[k]?) htk
        dsimp only [xs] at h1
        rw [List.getElem?_take_of_lt hk] at h1; rw [h1]
      refine ⟨by simpa [bpCleanAncList, List.append_assoc] using hih.1, ?_, ?_⟩
      · intro t ht
        cases t with
        | zero =>
            simp only [Nat.add_zero, List.getElem_cons_zero]
            have h1 := hpref_getD rest (prevAnc ++ [Snew]) prev.length (by simp [hlen])
            have h2 : (prevAnc ++ [Snew]).getD prev.length [] = Snew := by
              simp [List.getD_eq_getElem?_getD, hlen]
            have h3 : (bpCleanAncList isClean (prevAnc ++ [Snew]) rest).take prev.length =
                prevAnc := by
              have htk := hpref_keep rest (prevAnc ++ [Snew])
              have htk2 := congrArg (List.take prev.length) htk
              simp only [List.take_take, List.length_append, List.length_singleton, hlen,
                Nat.min_eq_left (Nat.le_succ _)] at htk2
              rw [← hlen, List.take_left] at htk2
              rw [hlen] at htk2
              exact htk2
            have hres : (bpCleanAncList isClean (prevAnc ++ [Snew]) rest).getD prev.length [] =
                Snew := h1.trans h2
            simpa [bpCleanAncList, h3, Snew] using hres
        | succ t' =>
            have hstep := hih.2.1 t' (Nat.lt_of_succ_lt_succ ht)
            simpa [bpCleanAncList, List.length_append, List.length_singleton, Nat.add_assoc,
              Nat.add_comm 1 t'] using hstep
      · simpa [bpCleanAncList, List.append_assoc] using hih.2.2

private theorem bp_mem_incEdges {G : TseitinGraph} {v : Fin G.numV} {e : Fin G.numE} :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
    Bool.or_eq_true]

private theorem bp_mem_simpleGraphEdges {n : Nat} (H : SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ simpleGraphEdges H ↔ p.1.val < p.2.val ∧ H.adj p.1 p.2 = true := by
  simp only [simpleGraphEdges, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩⟩

private noncomputable def bpBall2 {n : Nat} (H : SimpleGraphSpec n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w =>
    w = u ∨ H.adj u w = true ∨ ∃ z : Fin n, H.adj u z = true ∧ H.adj z w = true

private theorem bpBall2_card_le {n : Nat} {H : SimpleGraphSpec n} (hmax : HasMaxDeg H 286)
    (u : Fin n) : (bpBall2 H u).card ≤ 82083 := by
  let N1 := (nbrs H u).toFinset
  have hN1 : N1.card ≤ 286 := (List.toFinset_card_le _).trans (hmax u)
  have hsub : bpBall2 H u ⊆ insert u (N1 ∪ N1.biUnion fun z => (nbrs H z).toFinset) := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with rfl | h1 | ⟨z, h1, h2⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (List.mem_toFinset.mpr ((mem_nbrs_iff H u w).mpr h1)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
        List.mem_toFinset.mpr ((mem_nbrs_iff H u z).mpr h1),
        List.mem_toFinset.mpr ((mem_nbrs_iff H z w).mpr h2)⟩))
  have hbi : (N1.biUnion fun z => (nbrs H z).toFinset).card ≤ N1.card * 286 := calc
    _ ≤ ∑ z ∈ N1, (nbrs H z).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ N1, 286 := Finset.sum_le_sum fun z _ => (List.toFinset_card_le _).trans (hmax z)
    _ = N1.card * 286 := by simp
  have hcb := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
  omega

private noncomputable def bpGreedyTwoHopIS {n : Nat} (H : SimpleGraphSpec n) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], acc => acc
  | u :: rest, acc =>
      if ∃ w ∈ acc, w ∈ bpBall2 H u then bpGreedyTwoHopIS H rest acc
      else bpGreedyTwoHopIS H rest (insert u acc)

private theorem bpGreedyTwoHopIS_spec {n : Nat} {H : SimpleGraphSpec n} (B : Finset (Fin n)) :
    ∀ (ls : List (Fin n)) (acc : Finset (Fin n)),
      (∀ u ∈ acc, u ∈ B) → (∀ u ∈ ls, u ∈ B) → TwoHopIS H acc →
      let out := bpGreedyTwoHopIS H ls acc
      (∀ u ∈ out, u ∈ B) ∧ TwoHopIS H out ∧ acc ⊆ out ∧ ∀ u ∈ ls, u ∈ out.biUnion (bpBall2 H)
  | [], acc, hA, _, hIS => ⟨hA, hIS, Finset.Subset.rfl, fun _ h => by cases h⟩
  | u :: rest, acc, hA, hL, hIS => by
      dsimp only [bpGreedyTwoHopIS]; split_ifs with hex
      · obtain ⟨w, hw, hwb⟩ := hex
        obtain ⟨h1, h2, hsub, hcov⟩ := bpGreedyTwoHopIS_spec B rest acc hA
          (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hIS
        refine ⟨h1, h2, hsub, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · refine Finset.mem_biUnion.mpr ⟨w, hsub hw, ?_⟩
          simp only [bpBall2, Finset.mem_filter, Finset.mem_univ, true_and] at hwb ⊢
          rcases hwb with rfl | ha | ⟨x, ha, hb⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (H.symm _ _ ▸ ha))
          · exact Or.inr (Or.inr ⟨x, H.symm _ _ ▸ hb, H.symm _ _ ▸ ha⟩)
        · exact hcov z hzr
      · push Not at hex
        have hIS' : TwoHopIS H (insert u acc) := fun a ha b hb hne => by
          have hpair : ∀ w ∈ acc, u ≠ w →
              H.adj u w = false ∧ ∀ z, ¬(H.adj u z = true ∧ H.adj w z = true) :=
            fun w hw _ => ⟨Bool.eq_false_iff.mpr fun ha => hex w hw (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr (Or.inl ha)⟩), fun z ⟨h1, h2⟩ => hex w hw
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨z, h1, H.symm w z ▸ h2⟩)⟩)⟩
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hne
          · exact hpair b hb' hne
          · have hp := hpair a ha' hne.symm
            exact ⟨H.symm a b ▸ hp.1, fun z ⟨h1, h2⟩ => hp.2 z ⟨h2, h1⟩⟩
          · exact hIS a ha' b hb' hne
        obtain ⟨h1, h2, hsub, hcov⟩ := bpGreedyTwoHopIS_spec B rest (insert u acc)
          (fun z hz => (Finset.mem_insert.mp hz).elim (fun e => e ▸ hL u List.mem_cons_self) (hA z))
          (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hIS'
        refine ⟨h1, h2, fun z hz => hsub (Finset.mem_insert_of_mem hz), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact Finset.mem_biUnion.mpr ⟨z, hsub (Finset.mem_insert_self _ _),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
        · exact hcov z hzr

private theorem bp_finRange_sum_eq_finset_sum {n : Nat} (f : Fin n → Nat) :
    ((List.finRange n).map f).sum = ∑ u : Fin n, f u := by
  have hperm : (Finset.univ : Finset (Fin n)).toList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)).mpr fun u => by simp
  rw [← (hperm.map f).sum_eq]
  change ((Finset.univ.toList.map f : List Nat) : Multiset Nat).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]; rfl

private theorem bp_two_pow_pos (m : Nat) : 0 < 2 ^ m := Nat.pow_pos (by decide)

private theorem bp_two_pow_le {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide) h

private theorem bp_exp_481_512 (t : Nat) : 9 * 2 ^ t * 481 ^ (12 * t + 48) ≤ 512 ^ (12 * t + 48) := by
  have h12 : 2 * 481 ^ 12 ≤ 512 ^ 12 := by decide
  have h48 : 9 * 481 ^ 48 ≤ 512 ^ 48 := by decide
  have hpow : 2 ^ t * 481 ^ (12 * t) ≤ 512 ^ (12 * t) := by
    calc 2 ^ t * 481 ^ (12 * t) = (2 * 481 ^ 12) ^ t := by rw [Nat.mul_pow, ← Nat.pow_mul]
      _ ≤ (512 ^ 12) ^ t := Nat.pow_le_pow_left h12 t
      _ = 512 ^ (12 * t) := (Nat.pow_mul 512 12 t).symm
  calc 9 * 2 ^ t * 481 ^ (12 * t + 48)
      = (2 ^ t * 481 ^ (12 * t)) * (9 * 481 ^ 48) := by rw [Nat.pow_add]; ring
    _ ≤ 512 ^ (12 * t) * 512 ^ 48 := Nat.mul_le_mul hpow h48
    _ = 512 ^ (12 * t + 48) := (Nat.pow_add 512 (12 * t) 48).symm

private theorem bp_badScaled_le_B {n : Nat} {H : SimpleGraphSpec n} {B : Nat} (hB : B = 2 ^ 286)
    (charge : Fin n → Bool) (S : CNF (simpleGraphToTseitin H).numE) (u : Fin n)
    (h1 : 1 ≤ (incEdges (simpleGraphToTseitin H) u).length)
    (h2 : (incEdges (simpleGraphToTseitin H) u).length ≤ 286) :
    badScaled (simpleGraphToTseitin H) charge S u ≤ B := by
  rw [hB]; exact @badScaled_le (simpleGraphToTseitin H) charge S u h1 h2

private theorem bp_B_pos {B : Nat} (hB : B = 2 ^ 286) : 0 < B := by
  rw [hB]; exact bp_two_pow_pos 286

private theorem bp_single_clause_le_B {n B : Nat} {H : SimpleGraphSpec n} (hB : B = 2 ^ 286)
    (hmin_H : ∀ u : Fin n, 30 ≤ (nbrs H u).length) (charge : Fin n → Bool)
    (c : Clause (simpleGraphToTseitin H).numE) :
    phiScaled (simpleGraphToTseitin H) charge [c] ≤ B := by
  rw [hB]; exact (phiScaled_single_clause_le hmin_H charge c).trans (bp_two_pow_le (by decide))

private theorem bp_nine_mul_le_of_B {a B : Nat} (hB : B = 2 ^ 286) (h : 9 * a ≤ 8 * B) :
    9 * a ≤ 8 * 2 ^ 286 := by
  rwa [hB] at h

private theorem bp_286_le_of_B {a B : Nat} (hB : B = 2 ^ 286) (h : B ≤ a) : 2 ^ 286 ≤ a := by
  rwa [hB] at h

private theorem bp_phiScaled_unsat_eq_B {n B : Nat} (hn : 144 ≤ n) (hB : B = 2 ^ 286)
    (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (S : CNF (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE)
    (hsub : ∀ c ∈ S, c ∈ tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)
    (hunsat : S.Unsatisfiable) :
    phiScaled (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge S = n * B := by
  rw [hB]; exact phiScaled_unsat_eq n hn charge hodd S hsub hunsat

private theorem bp_K0_le_Iall_arith {n u s1 s2 bu ia : Nat} (hn : 64000000 ≤ n)
    (hu : 27 * n < 80 * (u + 1)) (hs1 : s1 ≤ u / 2 + 2) (hsum : u ≤ s1 + s2 + bu)
    (hs1b : u / 2 ≤ s1 + bu) (hno : ¬ (n / 12 ≤ s1 ∧ n / 12 ≤ s2)) (hble : bu ≤ 82083 * ia) :
    12 * (n / 64000000) + 48 ≤ ia := by
  have hbu : 41 * n - 3000 ≤ 480 * bu := by
    by_cases h1 : s1 < n / 12
    · omega
    · have h2 : s2 < n / 12 := by
        by_contra hc; exact hno ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt hc⟩
      omega
  omega

private theorem bp_final_size_bound {t K0 mP nW0 nW szD szP : Nat} (hmP : 0 < mP)
    (hfam : 512 ^ K0 * mP ≤ 481 ^ K0 * nW0) (h9W : nW0 ≤ 9 * nW) (hpig : nW ≤ szD * mP)
    (hDP : szD ≤ szP) (hexp : 9 * 2 ^ t * 481 ^ K0 ≤ 512 ^ K0) : 2 ^ t ≤ szP := by
  have h1 : 512 ^ K0 * (2 ^ t * mP) ≤ 512 ^ K0 * (szP * mP) := calc
    512 ^ K0 * (2 ^ t * mP) = 2 ^ t * (512 ^ K0 * mP) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (512 ^ K0) (2 ^ t), Nat.mul_assoc]
    _ ≤ 2 ^ t * (481 ^ K0 * nW0) := Nat.mul_le_mul_left _ hfam
    _ ≤ 2 ^ t * (481 ^ K0 * (9 * nW)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h9W)
    _ ≤ 2 ^ t * (481 ^ K0 * (9 * (szD * mP))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 hpig))
    _ ≤ 2 ^ t * (481 ^ K0 * (9 * (szP * mP))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right mP hDP)))
    _ = (9 * 2 ^ t * 481 ^ K0) * (szP * mP) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 512 ^ K0 * (szP * mP) := Nat.mul_le_mul_right (szP * mP) hexp
  have h512 : 0 < 512 ^ K0 := Nat.pow_pos (by decide : 0 < 512)
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left h1 h512) hmP

private theorem bp_mem_stepSatDefectSet {G : TseitinGraph} {charge : Fin G.numV → Bool}
    {S : CNF G.numE} {v₀ : Fin G.numV} {a : Assignment G.numE}
    (ha : a ∈ stepSatDefectSet G charge S v₀) :
    S.eval a = true ∧ parityAt G v₀ a = !charge v₀ ∧
      ∀ u : Fin G.numV, u ≠ v₀ → parityAt G u a = charge u := by
  obtain ⟨ha0, haS⟩ := Finset.mem_filter.mp ha
  obtain ⟨hp0, hp1⟩ := (Finset.mem_filter.mp ha0).2
  exact ⟨haS, hp0, hp1⟩

private theorem bp_find_balanced_step {n k B : Nat} (hn_ge : 64000000 ≤ n) (hk : k ≤ n / 20)
    (hB_pos : 0 < B) (charge : Fin n → Bool) (H : SimpleGraphSpec n)
    (hmin_H : ∀ u : Fin n, 30 ≤ (nbrs H u).length) (hmax_H : HasMaxDeg H 286)
    (hbad_le_B : ∀ (S : CNF (simpleGraphToTseitin H).numE) (u : Fin n),
      1 ≤ (incEdges (simpleGraphToTseitin H) u).length →
      (incEdges (simpleGraphToTseitin H) u).length ≤ 286 →
      badScaled (simpleGraphToTseitin H) charge S u ≤ B)
    (hsingle_le_B : ∀ c : Clause (simpleGraphToTseitin H).numE,
      phiScaled (simpleGraphToTseitin H) charge [c] ≤ B)
    (hunsat_phi : ∀ S : CNF (simpleGraphToTseitin H).numE,
      (∀ c ∈ S, c ∈ tseitinCNF (simpleGraphToTseitin H) charge) → S.Unsatisfiable →
      phiScaled (simpleGraphToTseitin H) charge S = n * B)
    (P' : OBDDBoundedProjReorderProof k (tseitinCNF (simpleGraphToTseitin H) charge)) :
    ∃ (S : CNF (simpleGraphToTseitin H).numE) (Lstar : OrderedOBDD (simpleGraphToTseitin H).numE)
        (v₀ : Fin n) (Ugood : Finset (Fin n)),
      WellOrderedOBDD Lstar.ord Lstar.obdd = true ∧
      Lstar.obdd.size ≤ P'.totalSize ∧
      (∀ c ∈ S, c ∈ tseitinCNF (simpleGraphToTseitin H) charge) ∧
      9 * badScaled (simpleGraphToTseitin H) charge S v₀ ≤ 8 * B ∧
      27 * n < 80 * Ugood.card ∧
      (∀ u ∈ Ugood, B ≤ 16 * badScaled (simpleGraphToTseitin H) charge S u) ∧
      (∀ a : Assignment (simpleGraphToTseitin H).numE,
        a ∈ stepSatDefectSet (simpleGraphToTseitin H) charge S v₀ →
        evalOBDD Lstar.obdd a = true) ∧
      (∀ a : Assignment (simpleGraphToTseitin H).numE,
        evalOBDD Lstar.obdd a = true → S.eval a = true) := by
  let G := simpleGraphToTseitin H
  let F := tseitinCNF G charge
  have hmin_G : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length := fun v => by
    rw [simpleGraphToTseitin_incEdges_length']; exact hmin_H v
  have hmax_G : ∀ v : Fin G.numV, (incEdges G v).length ≤ 286 := fun v => by
    rw [simpleGraphToTseitin_incEdges_length']; exact hmax_H v
  let Vproj : Finset (Fin G.numE) := (projectedVars P'.steps).toFinset
  have hVproj_card : Vproj.card ≤ k := P'.proj_bound
  let ep1 : Fin G.numE → Fin n := fun e => (G.endpoints e).1
  let ep2 : Fin G.numE → Fin n := fun e => (G.endpoints e).2
  let Uproj : Finset (Fin n) := Finset.univ.filter fun u => ∃ e ∈ incEdges G u, e ∈ Vproj
  have hUproj_card : Uproj.card ≤ 2 * k := by
    have hsub : Uproj ⊆ Vproj.biUnion fun e => ({ep1 e, ep2 e} : Finset (Fin n)) := by
      intro u hu
      obtain ⟨e, he, heV⟩ := (Finset.mem_filter.mp hu).2
      refine Finset.mem_biUnion.mpr ⟨e, heV, ?_⟩
      rcases bp_mem_incEdges.mp he with h1 | h2
      · change ep1 e = u at h1; rw [← h1]; exact Finset.mem_insert_self _ _
      · change ep2 e = u at h2; rw [← h2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    calc Uproj.card ≤ (Vproj.biUnion fun e => ({ep1 e, ep2 e} : Finset (Fin n))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ Vproj, ({ep1 e, ep2 e} : Finset (Fin n)).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ Vproj, 2 := Finset.sum_le_sum fun e _ =>
          (Finset.card_insert_le _ _).trans (by simp)
      _ = Vproj.card * 2 := by simp
      _ ≤ 2 * k := by omega
  let isClean : Clause G.numE → Bool := fun c => c.all fun l => !decide (l.var ∈ Vproj)
  let Fdirty : CNF G.numE := F.filter fun c => !isClean c
  have hanc_spec := bpCleanAncList_spec F Vproj P'.steps [] [] rfl
    (fun v hv => List.mem_toFinset.mpr hv) (fun _ ht => by cases ht) P'.valid
  let allL := P'.steps.map OBDDBoundedProjStep.line
  let allA := bpCleanAncList isClean [] P'.steps
  have hallL_len : allL.length = P'.steps.length := List.length_map _
  have hdirty_phi : phiScaled G charge Fdirty ≤ 2 * k * B := by
    have hbad_zero : ∀ u : Fin n, u ∉ Uproj → badScaled G charge Fdirty u = 0 := fun u hu => by
      have hvc : vertexClauses G charge Fdirty u = [] := by
        dsimp only [vertexClauses]
        refine List.filter_eq_nil_iff.mpr fun c hc => ?_
        have hnot_cl : isClean c = false := by
          have := (List.mem_filter.mp hc).2; simpa using this
        simp only [decide_eq_true_eq]
        intro hpar
        have hcl_t : isClean c = true := List.all_eq_true.mpr fun l hl => by
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro hlV
          have hle : l.var ∈ incEdges G u := parityClausesAux_vars_subset _ _ c hpar l hl
          exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.var, hle, hlV⟩)
        rw [hcl_t] at hnot_cl; cases hnot_cl
      dsimp only [badScaled, badWords]; rw [hvc]
      have hf : (mixAllWords (incEdges G u).length).filter (fun w =>
          decide (xorBoolList w = !charge u) &&
          !CNF.eval ([] : CNF G.numE) (wordToIncAux (incEdges G u) w)) = [] :=
        List.filter_eq_nil_iff.mpr fun w _ => by simp [CNF.eval]
      rw [hf]; simp
    have hsum_eq : phiScaled G charge Fdirty = ∑ u : Fin n, badScaled G charge Fdirty u :=
      bp_finRange_sum_eq_finset_sum (badScaled G charge Fdirty)
    rw [hsum_eq]
    calc ∑ u : Fin n, badScaled G charge Fdirty u
        = ∑ u ∈ Uproj, badScaled G charge Fdirty u :=
            (Finset.sum_subset (Finset.subset_univ Uproj) fun u _ hu => hbad_zero u hu).symm
      _ ≤ ∑ _ ∈ Uproj, B := Finset.sum_le_sum fun u _ =>
            hbad_le_B Fdirty u (by have := hmin_G u; dsimp only [G] at this; omega) (hmax_G u)
      _ = Uproj.card * B := by simp
      _ ≤ 2 * k * B := Nat.mul_le_mul_right B hUproj_card
  have hlast_lt : P'.steps.length - 1 < P'.steps.length :=
    Nat.sub_lt (List.length_pos_of_ne_nil P'.nonempty) Nat.one_pos
  have hlast_phi : 2 * n * B < 5 * phiScaled G charge (allA.getD (P'.steps.length - 1) []) := by
    have hsp := hanc_spec.2.2 (P'.steps.length - 1) (by simpa [allL] using hlast_lt)
    have hunsat : (allA.getD (P'.steps.length - 1) [] ++ Fdirty).Unsatisfiable := fun x => by
      cases hx : (allA.getD (P'.steps.length - 1) [] ++ Fdirty).eval x with
      | false => rfl
      | true =>
          exfalso
          have hev := hsp.2.2.1 x hx
          simp only [List.nil_append] at hev
          have hget : allL[P'.steps.length - 1]'(by simpa [allL] using hlast_lt) =
              (P'.steps.getLast P'.nonempty).line := by
            simp [allL, List.getLast_eq_getElem]
          change evalOBDD (allL[P'.steps.length - 1]'(by simpa [allL] using hlast_lt)).obdd x =
            true at hev
          rw [hget] at hev
          change evalOBDD (P'.steps.getLast P'.nonempty).obdd x = true at hev
          rw [P'.last_false, evalOBDD_falseConst] at hev; cases hev
    have hsub : ∀ c ∈ allA.getD (P'.steps.length - 1) [] ++ Fdirty, c ∈ F := fun c hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · exact (hsp.2.1 c h1).1
      · exact (List.mem_filter.mp h2).1
    have htot := hunsat_phi _ hsub hunsat
    have happ := phiScaled_append_le G charge (allA.getD (P'.steps.length - 1) []) Fdirty
    rw [htot] at happ
    have h2k : 2 * k * B ≤ (n / 10) * B := Nat.mul_le_mul_right B (by omega)
    have h10B : 10 * ((n / 10) * B) ≤ n * B := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right B (Nat.mul_div_le n 10)
    have hnB_pos : 0 < n * B := Nat.mul_pos (by omega) hB_pos
    have h2nB : 2 * n * B = 2 * (n * B) := Nat.mul_assoc 2 n B
    rw [h2nB]; omega
  have hex_cross :
      ∃ t, t < P'.steps.length ∧ 2 * n * B < 5 * phiScaled G charge (allA.getD t []) :=
    ⟨P'.steps.length - 1, hlast_lt, hlast_phi⟩
  let kStar := Nat.find hex_cross
  have hkStar := Nat.find_spec hex_cross
  have hkStar_lt : kStar < allL.length := by rw [hallL_len]; exact hkStar.1
  have hkStar_le : kStar ≤ allL.length := Nat.le_of_lt hkStar_lt
  have hkMin : ∀ t < kStar, 5 * phiScaled G charge (allA.getD t []) ≤ 2 * n * B := fun t ht => by
    by_contra hgt
    exact Nat.find_min hex_cross ht ⟨Nat.lt_trans ht hkStar.1, Nat.lt_of_not_le hgt⟩
  let S := allA.getD kStar []
  have hS_lo : 2 * n * B < 5 * phiScaled G charge S := hkStar.2
  have hS_hi : 5 * phiScaled G charge S ≤ 4 * n * B := by
    have hstep_eq := hanc_spec.2.1 kStar hkStar.1
    simp only [List.length_nil, Nat.zero_add] at hstep_eq
    have hv_k : (P'.steps[kStar]'hkStar.1).isValid F (allL.take kStar) = true := by
      have hval : ∀ (ss : List (OBDDBoundedProjStep G.numE)) (prev : List (OrderedOBDD G.numE))
          (t : Nat) (ht : t < ss.length),
          obddBoundedProjStepsValid F prev ss = true →
          (ss[t]).isValid F (prev ++ (ss.take t).map OBDDBoundedProjStep.line) = true := by
        intro ss; induction ss with
        | nil => intro _ _ ht; cases ht
        | cons s ss ih =>
            intro prev t ht hv
            simp only [obddBoundedProjStepsValid, Bool.and_eq_true] at hv
            cases t with
            | zero => simpa using hv.1
            | succ t' =>
                simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using
                  ih (prev ++ [s.line]) t' (Nat.lt_of_succ_lt_succ ht) hv.2
      simpa [allL, List.map_take] using hval P'.steps [] kStar hkStar.1 P'.valid
    cases hs : P'.steps[kStar]'hkStar.1 with
    | axiomClause ord c D =>
        exfalso
        have hS_ax : S = if isClean c then [c] else [] := by
          dsimp only [S]; rw [hstep_eq, hs]; rfl
        have hphi_le : phiScaled G charge S ≤ B := by
          rw [hS_ax]; split_ifs
          · exact hsingle_le_B c
          · rw [phiScaled_nil_eq_zero G charge]; exact Nat.zero_le B
        have h5B : 5 * B < 2 * n * B := Nat.mul_lt_mul_of_pos_right (by omega) hB_pos
        omega
    | conjEquiv ord i j D =>
        rw [hs] at hv_k
        dsimp only [OBDDBoundedProjStep.isValid] at hv_k
        let pfx := allL.take kStar
        rcases h1 : pfx[i]? with _ | L₁
        · dsimp only [pfx] at h1; rw [h1] at hv_k; cases hv_k
        · rcases h2 : pfx[j]? with _ | L₂
          · dsimp only [pfx] at h1 h2; rw [h1, h2] at hv_k; cases hv_k
          · have hi : i < kStar := by
              have := (List.getElem?_eq_some_iff.mp h1).1
              rw [List.length_take, Nat.min_eq_left hkStar_le] at this
              exact this
            have hj : j < kStar := by
              have := (List.getElem?_eq_some_iff.mp h2).1
              rw [List.length_take, Nat.min_eq_left hkStar_le] at this
              exact this
            have hS_app : S = allA.getD i [] ++ allA.getD j [] := by
              dsimp only [S]; rw [hstep_eq, hs]; dsimp only [bpCleanStepAnc, allA]
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi,
                List.getElem?_take_of_lt hj]; rfl
            rw [hS_app]
            have happ := phiScaled_append_le G charge (allA.getD i []) (allA.getD j [])
            have h1m := hkMin i hi; have h2m := hkMin j hj
            have h4nB : 2 * n * B + 2 * n * B = 4 * n * B := by ring
            omega
    | projEquiv ord i v D =>
        exfalso; rw [hs] at hv_k
        dsimp only [OBDDBoundedProjStep.isValid] at hv_k
        let pfx := allL.take kStar
        rcases h1 : pfx[i]? with _ | L₁
        · dsimp only [pfx] at h1; rw [h1] at hv_k; cases hv_k
        · have hi : i < kStar := by
            have := (List.getElem?_eq_some_iff.mp h1).1
            rw [List.length_take, Nat.min_eq_left hkStar_le] at this
            exact this
          have hS_eq : S = allA.getD i [] := by
            dsimp only [S]; rw [hstep_eq, hs]; dsimp only [bpCleanStepAnc, allA]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]; rfl
          have := hkMin i hi; rw [← hS_eq] at this; omega
    | reorderAdj ord i k_idx hk_idx D =>
        exfalso; rw [hs] at hv_k
        dsimp only [OBDDBoundedProjStep.isValid] at hv_k
        let pfx := allL.take kStar
        rcases h1 : pfx[i]? with _ | L₁
        · dsimp only [pfx] at h1; rw [h1] at hv_k; cases hv_k
        · have hi : i < kStar := by
            have := (List.getElem?_eq_some_iff.mp h1).1
            rw [List.length_take, Nat.min_eq_left hkStar_le] at this
            exact this
          have hS_eq : S = allA.getD i [] := by
            dsimp only [S]; rw [hstep_eq, hs]; dsimp only [bpCleanStepAnc, allA]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]; rfl
          have := hkMin i hi; rw [← hS_eq] at this; omega
  have hphi_sum : phiScaled G charge S = ∑ u : Fin n, badScaled G charge S u :=
    bp_finRange_sum_eq_finset_sum (badScaled G charge S)
  have hex_v0 : ∃ v₀ : Fin n, v₀ ∉ Uproj ∧ 9 * badScaled G charge S v₀ ≤ 8 * B := by
    by_contra hno; push Not at hno
    let C := (Finset.univ : Finset (Fin n)) \ Uproj
    have hC_card : n - 2 * k ≤ C.card := by
      have h1 : C.card + Uproj.card = n := by
        have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) Uproj
        simpa [C] using this
      omega
    have hsum_ge : C.card * (8 * B + 1) ≤ 9 * phiScaled G charge S := by
      calc C.card * (8 * B + 1) = ∑ _ ∈ C, (8 * B + 1) := by simp
        _ ≤ ∑ u ∈ C, 9 * badScaled G charge S u := Finset.sum_le_sum fun u hu => by
            have := hno u (Finset.mem_sdiff.mp hu).2; omega
        _ ≤ ∑ u : Fin n, 9 * badScaled G charge S u :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = 9 * ∑ u : Fin n, badScaled G charge S u :=
            (Finset.mul_sum Finset.univ (fun u : Fin n => badScaled G charge S u) 9).symm
        _ = 9 * phiScaled G charge S := by rw [hphi_sum]
    have h10 : 10 * (n / 10) ≤ n := Nat.mul_div_le n 10
    have hC10 : 9 * n ≤ 10 * C.card := by omega
    have hcontra : 9 * n * (8 * B + 1) ≤ 72 * n * B := calc
      9 * n * (8 * B + 1) ≤ (10 * C.card) * (8 * B + 1) := Nat.mul_le_mul_right _ hC10
      _ = 10 * (C.card * (8 * B + 1)) := Nat.mul_assoc 10 C.card (8 * B + 1)
      _ ≤ 10 * (9 * phiScaled G charge S) := Nat.mul_le_mul_left 10 hsum_ge
      _ = 18 * (5 * phiScaled G charge S) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ ≤ 18 * (4 * n * B) := Nat.mul_le_mul_left 18 hS_hi
      _ = 72 * n * B := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have hexp : 9 * n * (8 * B + 1) = 72 * n * B + 9 * n := by ring
    rw [hexp] at hcontra; omega
  obtain ⟨v₀, hv0_nin_Uproj, hv0_bad⟩ := hex_v0
  let Ugood : Finset (Fin n) := Finset.univ.filter fun u => B ≤ 16 * badScaled G charge S u
  have hUgood_card : 27 * n < 80 * Ugood.card := by
    have hsum_le : 16 * phiScaled G charge S ≤ Ugood.card * (16 * B) + n * B := by
      have hmul_eq : 16 * phiScaled G charge S = ∑ u : Fin n, 16 * badScaled G charge S u := by
        rw [hphi_sum]; exact Finset.mul_sum Finset.univ (fun u : Fin n => badScaled G charge S u) 16
      rw [hmul_eq]
      have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun u => B ≤ 16 * badScaled G charge S u) (fun u => 16 * badScaled G charge S u)
      rw [← hsplit]
      have h1 : ∑ u ∈ Ugood, 16 * badScaled G charge S u ≤ Ugood.card * (16 * B) := calc
        _ ≤ ∑ _ ∈ Ugood, 16 * B := Finset.sum_le_sum fun u _ =>
              Nat.mul_le_mul_left 16
                (hbad_le_B S u (by have := hmin_G u; dsimp only [G] at this; omega) (hmax_G u))
        _ = Ugood.card * (16 * B) := by simp
      have h2 : ∑ u ∈ Finset.univ.filter (fun u => ¬ B ≤ 16 * badScaled G charge S u),
          16 * badScaled G charge S u ≤ n * B := calc
        _ ≤ ∑ _ ∈ Finset.univ.filter (fun u => ¬ B ≤ 16 * badScaled G charge S u), B :=
              Finset.sum_le_sum fun u hu => by have := (Finset.mem_filter.mp hu).2; omega
        _ ≤ ∑ _ : Fin n, B := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = n * B := by simp
      exact Nat.add_le_add h1 h2
    have h32 : 32 * (n * B) < 80 * phiScaled G charge S := by
      have h1 := Nat.mul_lt_mul_of_pos_left hS_lo (by decide : 0 < 16)
      have hL : 16 * (2 * n * B) = 32 * (n * B) := by ring
      have hR : 16 * (5 * phiScaled G charge S) = 80 * phiScaled G charge S := by ring
      rw [hL, hR] at h1; exact h1
    have h80 : 80 * phiScaled G charge S ≤ 80 * Ugood.card * B + 5 * (n * B) := by
      have h1 := Nat.mul_le_mul_left 5 hsum_le
      have hL : 5 * (16 * phiScaled G charge S) = 80 * phiScaled G charge S := by ring
      have hR : 5 * (Ugood.card * (16 * B) + n * B) = 80 * Ugood.card * B + 5 * (n * B) := by ring
      rw [hL, hR] at h1; exact h1
    have hmul : 27 * n * B < 80 * Ugood.card * B := by rw [Nat.mul_assoc 27 n B]; omega
    exact Nat.lt_of_mul_lt_mul_right hmul
  let Lstar := allL[kStar]'hkStar_lt
  have hLstar_sp := hanc_spec.2.2 kStar (by simp [List.length_map]; exact hkStar.1)
  have hD_le_P : Lstar.obdd.size ≤ P'.totalSize := by
    have hmem : P'.steps[kStar]'hkStar.1 ∈ P'.steps := List.getElem_mem hkStar.1
    have hsz := bp_foldl_size_ge_elem P'.steps 0 _ hmem
    have hDeq : Lstar.obdd = (P'.steps[kStar]'hkStar.1).obdd := by
      simp [Lstar, allL, OBDDBoundedProjStep.obdd]
    dsimp only [OBDDBoundedProjReorderProof.totalSize]
    rw [hDeq]; omega
  refine ⟨S, Lstar, v₀, Ugood, hLstar_sp.1, hD_le_P,
    fun c hc => (hLstar_sp.2.1 c hc).1, hv0_bad, hUgood_card,
    fun u hu => (Finset.mem_filter.mp hu).2, ?_, hLstar_sp.2.2.2⟩
  intro a ha
  obtain ⟨haS, _, haPar⟩ := bp_mem_stepSatDefectSet (G := G) ha
  have haDirty : Fdirty.eval a = true := (CNF.eval_eq_true_iff _ a).mpr fun c hc => by
    obtain ⟨hcF, hnotCl⟩ := List.mem_filter.mp hc
    obtain ⟨u, _, hcu⟩ := List.mem_flatMap.mp hcF
    have hu_proj : u ∈ Uproj := by
      have hcl_f : isClean c = false := by simpa using hnotCl
      have hex_l : ∃ l ∈ c, l.var ∈ Vproj := by
        by_contra hno; push Not at hno
        have ht : isClean c = true := List.all_eq_true.mpr fun l hl => by simp [hno l hl]
        rw [ht] at hcl_f; cases hcl_f
      obtain ⟨l, hl, hlV⟩ := hex_l
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, l.var, parityClausesAux_vars_subset _ _ c hcu l hl, hlV⟩
    have hne : u ≠ v₀ := fun e => hv0_nin_Uproj (e ▸ hu_proj)
    have hsat_u : (parityClausesAux (incEdges G u) (charge u)).eval a = true := by
      rw [parityClausesAux_eval]; exact beq_iff_eq.mpr (haPar u hne)
    exact (CNF.eval_eq_true_iff _ a).mp hsat_u c hcu
  have hev := hLstar_sp.2.2.1 a (by
    rw [CNF.eval_eq_true_iff]; intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact (CNF.eval_eq_true_iff _ a).mp haS c h1
    · exact (CNF.eval_eq_true_iff _ a).mp haDirty c h2)
  simpa [Lstar, allL] using hev

private theorem bp_balanced_step_size_lb {n B : Nat} (hn_ge : 64000000 ≤ n)
    (charge : Fin n → Bool) (H : SimpleGraphSpec n)
    (hmin_H : ∀ u : Fin n, 30 ≤ (nbrs H u).length) (hmax_H : HasMaxDeg H 286)
    (hmix : ∀ S₁ S₂ : List (Fin n), S₁.Nodup → S₂.Nodup → (∀ u ∈ S₁, u ∉ S₂) →
      n / 12 ≤ S₁.length → n / 12 ≤ S₂.length → ∃ u ∈ S₁, ∃ v ∈ S₂, H.adj u v = true)
    (hconn : ∀ I : Finset (Fin n), TwoHopIS H I → I.card ≤ n / 4 →
      ∀ u v : Fin n, u ∉ I → v ∉ I →
        PNP.GraphOrderingPrincipleCore.GraphReachIn H (fun w => decide (w ∉ I)) u v)
    (hnine_of_B : ∀ a, 9 * a ≤ 8 * B → 9 * a ≤ 8 * 2 ^ 286)
    (h286_of_B : ∀ a, B ≤ a → 2 ^ 286 ≤ a)
    (hodd' : totalCharge (simpleGraphToTseitin H) charge = true)
    (S : CNF (simpleGraphToTseitin H).numE) (Lstar : OrderedOBDD (simpleGraphToTseitin H).numE)
    (v₀ : Fin n) (Ugood : Finset (Fin n))
    (hwoD : WellOrderedOBDD Lstar.ord Lstar.obdd = true)
    (hS_sub_F : ∀ c ∈ S, c ∈ tseitinCNF (simpleGraphToTseitin H) charge)
    (hv0_bad : 9 * badScaled (simpleGraphToTseitin H) charge S v₀ ≤ 8 * B)
    (hUgood_card : 27 * n < 80 * Ugood.card)
    (hUgood_mem : ∀ u ∈ Ugood, B ≤ 16 * badScaled (simpleGraphToTseitin H) charge S u)
    (hD_on_W : ∀ a : Assignment (simpleGraphToTseitin H).numE,
      a ∈ stepSatDefectSet (simpleGraphToTseitin H) charge S v₀ → evalOBDD Lstar.obdd a = true)
    (hD_to_S : ∀ a : Assignment (simpleGraphToTseitin H).numE,
      evalOBDD Lstar.obdd a = true → S.eval a = true) :
    2 ^ (n / 64000000) ≤ Lstar.obdd.size := by
  let G := simpleGraphToTseitin H
  let ord := Lstar.ord; let D := Lstar.obdd
  have hmin_G : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length := fun v => by
    rw [simpleGraphToTseitin_incEdges_length']; exact hmin_H v
  have hmax_G : ∀ v : Fin G.numV, (incEdges G v).length ≤ 286 := fun v => by
    rw [simpleGraphToTseitin_incEdges_length']; exact hmax_H v
  let ep1 : Fin G.numE → Fin n := fun e => (G.endpoints e).1
  let ep2 : Fin G.numE → Fin n := fun e => (G.endpoints e).2
  have hconn1 : ∀ v u₁ u₂ : Fin G.numV, u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid G {v} u₁ u₂) := by
    intro v u₁ u₂ hu₁ hu₂
    let v' : Fin n := v
    let sv : Finset (Fin n) := {v'}
    have hIS : TwoHopIS H sv := fun x hx y hy hne => by
      have hx' := Finset.mem_singleton.mp hx; have hy' := Finset.mem_singleton.mp hy
      exact False.elim (hne (hx'.trans hy'.symm))
    have hc1 : sv.card ≤ n / 4 := by
      have : sv.card = 1 := Finset.card_singleton v'
      omega
    exact exists_walkAvoid_of_reachIn sv (hconn sv hIS hc1
      u₁ u₂ (Finset.notMem_singleton.mpr hu₁) (Finset.notMem_singleton.mpr hu₂))
  obtain ⟨hW0_pos, h9W⟩ := nine_mul_stepSatDefectSet_ge G (by change 2 ≤ n; omega)
    hmin_G hmax_G hconn1 charge hodd' v₀ S hS_sub_F (hnine_of_B _ hv0_bad)
  let W0 := tseitinDefectSet G charge v₀
  let W := stepSatDefectSet G charge S v₀
  have hW_pos : 0 < W.card := by
    change 0 < W0.card at hW0_pos; change W0.card ≤ 9 * W.card at h9W; omega
  let U : Finset (Fin n) := Ugood.erase v₀
  have hU_card : 27 * n < 80 * (U.card + 1) := by
    have : Ugood.card ≤ U.card + 1 := by
      dsimp only [U]
      by_cases h : v₀ ∈ Ugood
      · rw [Finset.card_erase_of_mem h]; omega
      · rw [Finset.erase_eq_of_notMem h]; omega
    omega
  have hv0_nin_U : v₀ ∉ U := Finset.notMem_erase v₀ Ugood
  let cntL : Nat → Nat := fun K =>
    (U.filter fun u : Fin n => ∃ e ∈ incEdges G u, (ord.symm e).val < K).card
  have hcnt0 : cntL 0 = 0 := by
    have h0 : U.filter (fun u : Fin n => ∃ e ∈ incEdges G u, (ord.symm e).val < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, _, hlt⟩ => Nat.not_lt_zero _ hlt
    dsimp only [cntL]; rw [h0]; rfl
  have hcntTop : cntL G.numE = U.card := by
    have heq : U.filter (fun u : Fin n => ∃ e ∈ incEdges G u, (ord.symm e).val < G.numE) = U := by
      ext u; rw [Finset.mem_filter]; refine ⟨fun h => h.1, fun hu => ⟨hu, ?_⟩⟩
      have hpos : 0 < (incEdges G u).length := by have := hmin_G u; omega
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos)
      exact ⟨e, he, (ord.symm e).isLt⟩
    dsimp only [cntL]; rw [heq]
  have hcntStep : ∀ K, K < G.numE → cntL (K + 1) ≤ cntL K + 2 := fun K hK => by
    let eK := ord ⟨K, hK⟩
    have hsub : U.filter (fun u : Fin n => ∃ e ∈ incEdges G u, (ord.symm e).val < K + 1) ⊆
        insert (ep1 eK) (insert (ep2 eK)
          (U.filter fun u : Fin n => ∃ e ∈ incEdges G u, (ord.symm e).val < K)) := by
      intro u hu
      obtain ⟨huU, e, he, hlt⟩ := Finset.mem_filter.mp hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with h1 | h1
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨huU, e, he, h1⟩))
      · have heq : e = eK := by
          have h' : ord.symm e = ⟨K, hK⟩ := Fin.ext h1
          simpa [eK] using congrArg ord h'
        rw [heq] at he
        rcases bp_mem_incEdges.mp he with h1' | h2'
        · change ep1 eK = u at h1'; rw [← h1']; exact Finset.mem_insert_self _ _
        · change ep2 eK = u at h2'; rw [← h2']
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_insert_le _ _) 1))
  have hexK : ∃ K ≤ G.numE, U.card / 2 ≤ cntL K ∧ cntL K ≤ U.card / 2 + 2 := by
    have hex : ∃ K, K ≤ G.numE ∧ U.card / 2 ≤ cntL K :=
      ⟨G.numE, Nat.le_refl _, by rw [hcntTop]; exact Nat.div_le_self _ _⟩
    let K0 := Nat.find hex
    have hK0 := Nat.find_spec hex
    refine ⟨K0, hK0.1, hK0.2, ?_⟩
    rcases Nat.eq_zero_or_pos K0 with h0 | hpos
    · have hK0' : cntL K0 ≤ U.card / 2 + 2 := by rw [h0, hcnt0]; omega
      exact hK0'
    · have hK0_le : K0 ≤ G.numE := hK0.1
      let K1 := K0 - 1
      have hnot : ¬ (K1 ≤ G.numE ∧ U.card / 2 ≤ cntL K1) := Nat.find_min hex (by omega)
      have h1 : cntL K1 < U.card / 2 := by
        by_contra hc; exact hnot ⟨by omega, Nat.le_of_not_lt hc⟩
      have hst := hcntStep K1 (by omega)
      rw [show K1 + 1 = K0 by omega] at hst; omega
  obtain ⟨K, hK_le, hcnt_lo, hcnt_hi⟩ := hexK
  let L : Finset (Fin G.numE) := Finset.univ.filter fun e => (ord.symm e).val < K
  let fTop : Assignment G.numE → Fin D.size := fun a =>
    ⟨topTarget ord K D a, (topTarget_spec K hK_le hwoD a).1⟩
  have hD_pos : 0 < D.size := by
    obtain ⟨a0, _⟩ := Finset.card_pos.mp hW_pos
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) (topTarget_spec K hK_le hwoD a0).1
  have hpig : ∃ node : Fin D.size, W.card ≤ D.size * (W.filter fun a => fTop a = node).card := by
    by_contra hno; push Not at hno
    have hsum : W.card = ∑ node : Fin D.size, (W.filter fun a => fTop a = node).card := by
      rw [← Finset.card_biUnion (fun x _ y _ hxy => Finset.disjoint_filter.mpr
        fun _ _ h1 h2 => hxy (h1.symm.trans h2))]
      congr 1; ext a; simp
    have hlt : D.size * W.card < D.size * W.card := by
      calc D.size * W.card
          = ∑ node : Fin D.size, D.size * (W.filter fun a => fTop a = node).card := by
              rw [hsum, Finset.mul_sum]
        _ < ∑ _ : Fin D.size, W.card := Finset.sum_lt_sum_of_nonempty
              (Finset.univ_nonempty_iff.mpr ⟨⟨0, hD_pos⟩⟩) fun node _ => hno node
        _ = D.size * W.card := by simp
    omega
  obtain ⟨node, hW_pig⟩ := hpig
  let Pmid := W.filter fun a => fTop a = node
  have hP_pos : 0 < Pmid.card := by
    by_contra h0; have : Pmid.card = 0 := by omega
    rw [this, Nat.mul_zero] at hW_pig; omega
  have hrect : ∀ a₁ ∈ Pmid, ∀ a₂ ∈ Pmid,
      S.eval (fun e => if e ∈ L then a₁ e else a₂ e) = true := fun a₁ ha₁ a₂ ha₂ => by
    obtain ⟨ha₁W, hf₁⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨ha₂W, hf₂⟩ := Finset.mem_filter.mp ha₂
    have htop_eq : topTarget ord K D a₁ = topTarget ord K D a₂ :=
      congrArg Fin.val (hf₁.trans hf₂.symm)
    let w : Assignment G.numE := fun e => if e ∈ L then a₁ e else a₂ e
    have hw_L : ∀ e : Fin G.numE, (ord.symm e).val < K → w e = a₁ e := fun e he => by
      dsimp only [w, L]; simp [he]
    have hw_R : ∀ e : Fin G.numE, K ≤ (ord.symm e).val → w e = a₂ e := fun e he => by
      dsimp only [w, L]; simp [show ¬ (ord.symm e).val < K by omega]
    have hev1 := (topTarget_spec K hK_le hwoD a₁).2.2.2 w a₂ hw_L hw_R
    have hev2 := (topTarget_spec K hK_le hwoD a₂).2.2.2 a₂ a₂ (fun _ _ => rfl) (fun _ _ => rfl)
    have hDw : evalOBDD D w = true := by
      rw [hev1, htop_eq, ← hev2]; exact hD_on_W a₂ ha₂W
    exact hD_to_S w hDw
  let B_U : Finset (Fin n) :=
    U.filter fun u : Fin n => (∃ e ∈ incEdges G u, e ∈ L) ∧ (∃ e ∈ incEdges G u, e ∉ L)
  let S₁ : Finset (Fin n) := U.filter fun u : Fin n => u ∉ B_U ∧ ∃ e ∈ incEdges G u, e ∈ L
  let S₂ : Finset (Fin n) := U.filter fun u : Fin n => u ∉ B_U ∧ ∃ e ∈ incEdges G u, e ∉ L
  have hS1B_eq : (S₁ ∪ B_U).card = cntL K := by
    have hunion : S₁ ∪ B_U =
        U.filter (fun u : Fin n => ∃ e ∈ incEdges G u, (ord.symm e).val < K) :=
      Finset.Subset.antisymm
        (Finset.union_subset
          (fun u hu => by
            dsimp only [S₁] at hu; rw [Finset.mem_filter] at hu
            obtain ⟨huU, _, e, he, heL⟩ := hu
            rw [Finset.mem_filter]; exact ⟨huU, e, he, (Finset.mem_filter.mp heL).2⟩)
          (fun u hu => by
            dsimp only [B_U] at hu; rw [Finset.mem_filter] at hu
            obtain ⟨huU, ⟨e, he, heL⟩, _⟩ := hu
            rw [Finset.mem_filter]; exact ⟨huU, e, he, (Finset.mem_filter.mp heL).2⟩))
        (fun u hu => by
          rw [Finset.mem_filter] at hu
          obtain ⟨huU, e, he, hlt⟩ := hu
          have heL : e ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
          by_cases hB' : u ∈ B_U
          · exact Finset.mem_union_right _ hB'
          · exact Finset.mem_union_left _ (by
              dsimp only [S₁]; rw [Finset.mem_filter]; exact ⟨huU, hB', e, he, heL⟩))
    dsimp only [cntL]; rw [hunion]
  have hS1_le : S₁.card ≤ U.card / 2 + 2 := by
    have : S₁.card ≤ (S₁ ∪ B_U).card := Finset.card_le_card Finset.subset_union_left
    omega
  have hU_cov : U ⊆ S₁ ∪ S₂ ∪ B_U := fun u hu => by
    by_cases hB' : u ∈ B_U
    · exact Finset.mem_union_right _ hB'
    · have hpos_e : 0 < (incEdges G u).length := by have := hmin_G u; omega
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos_e)
      by_cases heL : e ∈ L
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by
          dsimp only [S₁]; rw [Finset.mem_filter]; exact ⟨hu, hB', e, he, heL⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by
          dsimp only [S₂]; rw [Finset.mem_filter]; exact ⟨hu, hB', e, he, heL⟩))
  have hS_disj : ∀ u ∈ S₁.toList, u ∉ S₂.toList := fun u h1 h2 => by
    rw [Finset.mem_toList] at h1 h2
    dsimp only [S₁] at h1; rw [Finset.mem_filter] at h1
    dsimp only [S₂] at h2; rw [Finset.mem_filter] at h2
    obtain ⟨huU, huB, e₁, he₁, he₁L⟩ := h1
    obtain ⟨_, _, e₂, he₂, he₂nL⟩ := h2
    exact huB (by dsimp only [B_U]; rw [Finset.mem_filter]; exact ⟨huU, ⟨e₁, he₁, he₁L⟩, ⟨e₂, he₂, he₂nL⟩⟩)
  have hno_edge : ¬ (n / 12 ≤ S₁.card ∧ n / 12 ≤ S₂.card) := by
    rintro ⟨h1, h2⟩
    obtain ⟨u, hu1, v, hu2, hadj⟩ := hmix S₁.toList S₂.toList S₁.nodup_toList S₂.nodup_toList
      hS_disj (by rw [S₁.length_toList]; exact h1) (by rw [S₂.length_toList]; exact h2)
    rw [Finset.mem_toList] at hu1 hu2
    dsimp only [S₁] at hu1; rw [Finset.mem_filter] at hu1
    dsimp only [S₂] at hu2; rw [Finset.mem_filter] at hu2
    obtain ⟨huU, huB, e₁, he₁, he₁L⟩ := hu1
    obtain ⟨hvU, hvB, e₂, he₂, he₂nL⟩ := hu2
    have hne : u ≠ v := fun h => by subst h; rw [H.irrefl] at hadj; cases hadj
    obtain ⟨e, hep⟩ : ∃ e : Fin G.numE, G.endpoints e = (u, v) ∨ G.endpoints e = (v, u) := by
      rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp
          ((bp_mem_simpleGraphEdges H (u, v)).mpr ⟨hlt, hadj⟩)
        exact ⟨⟨i, hi⟩, Or.inl hg⟩
      · obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp
          ((bp_mem_simpleGraphEdges H (v, u)).mpr ⟨hgt, H.symm _ _ ▸ hadj⟩)
        exact ⟨⟨i, hi⟩, Or.inr hg⟩
    have heu : e ∈ incEdges G u := bp_mem_incEdges.mpr
      (hep.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.snd h)))
    have hev : e ∈ incEdges G v := bp_mem_incEdges.mpr
      (hep.elim (fun h => Or.inr (congrArg Prod.snd h)) (fun h => Or.inl (congrArg Prod.fst h)))
    by_cases heL : e ∈ L
    · exact hvB (by dsimp only [B_U]; rw [Finset.mem_filter]; exact ⟨hvU, ⟨e, hev, heL⟩, ⟨e₂, he₂, he₂nL⟩⟩)
    · exact huB (by dsimp only [B_U]; rw [Finset.mem_filter]; exact ⟨huU, ⟨e₁, he₁, he₁L⟩, ⟨e, heu, heL⟩⟩)
  have hU_sum : U.card ≤ S₁.card + S₂.card + B_U.card :=
    (Finset.card_le_card hU_cov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hS1B_sum : U.card / 2 ≤ S₁.card + B_U.card := by
    have : (S₁ ∪ B_U).card ≤ S₁.card + B_U.card := Finset.card_union_le S₁ B_U
    omega
  let I_all := bpGreedyTwoHopIS H B_U.toList ∅
  have hI_all_spec := bpGreedyTwoHopIS_spec (H := H) B_U B_U.toList ∅ (fun _ h => by cases h)
    (fun _ h => Finset.mem_toList.mp h) (fun _ h => by cases h)
  have hB_le : B_U.card ≤ 82083 * I_all.card := by
    have hsubB : B_U ⊆ I_all.biUnion (bpBall2 H) := fun u hu =>
      hI_all_spec.2.2.2 u (Finset.mem_toList.mpr hu)
    calc B_U.card ≤ (I_all.biUnion (bpBall2 H)).card := Finset.card_le_card hsubB
      _ ≤ ∑ u ∈ I_all, (bpBall2 H u).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ I_all, 82083 := Finset.sum_le_sum fun u _ => bpBall2_card_le hmax_H u
      _ = 82083 * I_all.card := by simp [Nat.mul_comm]
  let t := n / 64000000; let K0 := 12 * t + 48
  have hK0_le_Iall : K0 ≤ I_all.card :=
    bp_K0_le_Iall_arith hn_ge hU_card hS1_le hU_sum hS1B_sum hno_edge hB_le
  have hK0_n4 : K0 ≤ n / 4 := by dsimp only [K0, t]; omega
  let J := I_all.toList.take K0; let I := J.toFinset
  have hJ_len : J.length = K0 := by
    dsimp [J]; rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hK0_le_Iall
  have hJ_nd : J.Nodup := (List.take_sublist _ _).nodup I_all.nodup_toList
  have hI_card : I.card = K0 := (List.toFinset_card_of_nodup hJ_nd).trans hJ_len
  have hJI_all : ∀ u ∈ J, u ∈ I_all := fun u hu => Finset.mem_toList.mp (List.mem_of_mem_take hu)
  have hI_sub : I ⊆ I_all := fun u hu => hJI_all u (List.mem_toFinset.mp hu)
  have hI_2hop : TwoHopIS H I := fun a ha b hb hne =>
    hI_all_spec.2.1 a (hI_sub ha) b (hI_sub hb) hne
  have hI_U : ∀ u ∈ I, u ∈ U := fun u hu => by
    have hmem := hI_all_spec.1 u (hI_sub hu)
    dsimp only [B_U] at hmem; rw [Finset.mem_filter] at hmem; exact hmem.1
  have hv0_I : v₀ ∉ I := fun h => hv0_nin_U (hI_U v₀ h)
  have hLR : ∀ u ∈ I, (∃ e ∈ incEdges G u, e ∈ L) ∧ (∃ e ∈ incEdges G u, e ∉ L) := fun u hu => by
    have hmem := hI_all_spec.1 u (hI_sub hu)
    dsimp only [B_U] at hmem; rw [Finset.mem_filter] at hmem; exact hmem.2
  have hU_cond : ∀ u ∈ I, 1 ≤ (incEdges G u).length ∧ (incEdges G u).length ≤ 286 ∧
      2 ^ 286 ≤ 16 * badScaled G charge S u := fun u hu =>
    ⟨by have := hmin_G u; omega, hmax_G u,
      h286_of_B _ (hUgood_mem u (Finset.mem_of_mem_erase (hI_U u hu)))⟩
  have hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u,
      (if (G.endpoints e).1 == u then (G.endpoints e).2 else (G.endpoints e).1) ∉ I := by
    intro u hu e he hw
    have hns : (G.endpoints e).1 ≠ (G.endpoints e).2 := fun heq =>
      Nat.ne_of_lt (simpleGraphToTseitin_edge_adj H e).1 (congrArg Fin.val heq)
    have he_adj := (simpleGraphToTseitin_edge_adj H e).2
    have hi := bp_mem_incEdges.mp he
    cases h1b : ((G.endpoints e).1 == u) with
    | true =>
        simp only [h1b, ↓reduceIte] at hw
        have h1 := beq_iff_eq.mp h1b
        have hne : (G.endpoints e).2 ≠ u := fun h => hns (h1.trans h.symm)
        have hadj : H.adj u (G.endpoints e).2 = true := by rwa [← h1]
        rw [(hI_2hop u hu (G.endpoints e).2 hw hne.symm).1] at hadj; cases hadj
    | false =>
        simp only [h1b, Bool.false_eq_true, ↓reduceIte] at hw
        have h1 : (G.endpoints e).1 ≠ u := fun h => by rw [beq_iff_eq.mpr h] at h1b; cases h1b
        have h2 := hi.resolve_left h1
        have hadj : H.adj u (G.endpoints e).1 = true := by
          rw [← h2]; exact (H.symm _ _).trans he_adj
        rw [(hI_2hop u hu (G.endpoints e).1 hw h1.symm).1] at hadj; cases hadj
  have hDisj : ∀ u ∈ I, ∀ u' ∈ I, u ≠ u' → ∀ e ∈ incEdges G u, e ∉ incEdges G u' :=
    fun u hu u' hu' hne e he => simpleGraphToTseitin_incEdges_disj hne
      (hI_2hop u hu u' hu' hne).1 e he
  have hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I v₀ w) := fun w hw =>
    exists_walkAvoid_of_reachIn I (hconn I hI_2hop (hI_card ▸ hK0_n4) v₀ w hv0_I hw)
  have hfam := fubini_rect_amgm_bound G charge v₀ S L Pmid
    (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
    hrect I v₀ hv0_I
    (fun e heq => Nat.ne_of_lt (simpleGraphToTseitin_edge_adj H e).1 (congrArg Fin.val heq))
    hNoInt hDisj hWalk hLR hU_cond J hJ_nd (fun u hu => List.mem_toFinset.mpr hu)
  have hJ_lenG : @List.length (Fin G.numV) J = K0 := hJ_len
  rw [hJ_lenG] at hfam
  exact bp_final_size_bound hP_pos hfam h9W hW_pig (Nat.le_refl D.size) (bp_exp_481_512 t)

/-- **Unconditional Exponential Lower Bound for Bounded-Projection `OBDD(∧, ∃_{≤ k}, reorder)`
(`obddBoundedProjReorder_expander_tseitin_exp_lb`, Buss–Itsykson–Knop–Riazanov–Sokolov 2021,
`doi:10.1145/3468855`):**
For every `n`, every projection budget `k ≤ n / 20`, and every odd-charge vector `charge` on
`explicitMixExpanderGraph n`, every `OBDD(∧, ∃_{≤ k}, reorder)` refutation of the resulting
expander Tseitin formula requires total OBDD node count `≥ 2 ^ (n / 64000000)`. -/
theorem obddBoundedProjReorder_expander_tseitin_exp_lb {n k : Nat}
    (hk : k ≤ n / 20) (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (P : OBDDBoundedProjReorderProof k
      (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)) :
    2 ^ (n / 64000000) ≤ P.totalSize := by
  by_cases hn : n < 64000000
  · have hdiv : n / 64000000 = 0 := Nat.div_eq_of_lt hn
    rw [hdiv, Nat.pow_zero]
    have hlast := bp_foldl_size_ge_elem P.steps 0 (P.steps.getLast P.nonempty)
      (List.getLast_mem P.nonempty)
    rw [Nat.zero_add, P.last_false] at hlast
    have hsz1 : 1 ≤ (OBDD.falseConst
        (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE).size := by
      simp [OBDD.falseConst, OBDD.size]
    exact hsz1.trans hlast
  · have hn_ge : 64000000 ≤ n := Nat.le_of_not_lt hn
    have hn144 : 144 ≤ n := by omega
    obtain ⟨B, hB⟩ : ∃ B : Nat, B = 2 ^ 286 := ⟨2 ^ 286, rfl⟩
    obtain ⟨S, Lstar, v₀, Ugood, hwo, hsz, hSsub, hv0b, hUc, hUm, hDW, hDS⟩ :=
      bp_find_balanced_step hn_ge hk (bp_B_pos hB) charge (explicitMixExpanderGraph n)
        (explicitMixExpanderGraph_minDeg_ge_30 n hn144)
        (explicitMixExpanderGraph_deg_le_286 n hn144)
        (fun S u h1 h2 => bp_badScaled_le_B hB charge S u h1 h2)
        (fun c => bp_single_clause_le_B hB (explicitMixExpanderGraph_minDeg_ge_30 n hn144) charge c)
        (fun S hsub hunsat => bp_phiScaled_unsat_eq_B hn144 hB charge hodd S hsub hunsat)
        P
    exact (bp_balanced_step_size_lb hn_ge charge (explicitMixExpanderGraph n)
      (explicitMixExpanderGraph_minDeg_ge_30 n hn144)
      (explicitMixExpanderGraph_deg_le_286 n hn144)
      (explicitMixExpanderGraph_expansion_and_mixing n hn144).2.2
      (fun I hIS hc => explicitMixExpanderGraph_subgraph_connected n hn144 I hIS hc)
      (fun _ h => bp_nine_mul_le_of_B hB h)
      (fun _ h => bp_286_le_of_B hB h)
      hodd S Lstar v₀ Ugood hwo hSsub hv0b hUc hUm hDW hDS).trans hsz

/-! ## Section 4: Peano-Free Grand Synthesis & Single Isolated `Peano` Capstone

Unifies every dynamic OBDD, `1-NBP(∧)`, `1-BP(∧)`, `TreeRes`, bounded-projection
`OBDD(∧, ∃_{ε n}, reorder)`, and multi-order `Tree-OBDD(∧, w, r_ℓ)` result with
`PNP.OBDDReorderingSeparations` and the four Peano-free complexity barriers, followed by a single
isolated `Peano`-consistency capstone. -/

/-- **Peano-Free Dynamic OBDD & Bounded-Projection Proof-Complexity Grand Synthesis
(`obdd_dynamic_reorder_and_bounded_proj_synthesis`):**
Zero `Peano`-consistency assumption. Packages:
1. **Soundness & Completeness:** `OBDD(∧)`, `OBDD(∧, reorder)`, `1-BP(∧)`, `1-NBP(∧)`,
   `OBDD(∧, ∃_{≤ k}, reorder)`, and `Tree-OBDD(∧, w, reorder)`.
2. **Projection-Free Exponential Lower Bounds (IKRS '20, `doi:10.1017/jsl.2019.53`):**
   - `2 ^ (n / 64000000)` on expander Tseitin for `1-NBP(∧)`, `1-BP(∧)`, `OBDD(∧, reorder)`,
     and `OBDD(∧)` (including arbitrary `ExtensionSatisfiable` extensions);
   - `2 ^ (n / 512)` on `phpCNF n` for `OBDD(∧, reorder)`;
   - `2 ^ (k / 16 - 2)` on `cliqueColoringCNF (k * k) (k + 1) k` for fixed-order `OBDD(∧)`.
3. **Strict `p`-Simulation Separations (IKRS '20, `doi:10.1017/jsl.2019.53`):**
   - `OBDD(∧) ⊊_p OBDD(∧, reorder) ⊊_p 1-BP(∧)` (`obddConjExact_strictly_weaker_than_obddReorderConj`
     and `obddReorderConj_strictly_weaker_than_oneBP`);
   - `TreeRes ≰_p OBDD(∧, reorder)` (`not_obddReorderConj_p_simulates_treeRes`);
   - Reordering vs. fixed-order `OBDD(∧, ∃)` separation (`obddReorder_exponentially_separates_from_fixedOrder`).
4. **Bounded-Projection & Multi-Order Tree-OBDD Lower Bounds (BIKRS '21, `doi:10.1145/3468855`):**
   - `2 ^ (n / 64000000)` for `OBDD(∧, ∃_{≤ k}, reorder)` on expander Tseitin for all `k ≤ n / 20`;
   - Simultaneous `ℓ`-order cut separation (`multi_order_simultaneous_separation`) and unconditional
     NOF lower bounds on `GIP_{n, m + 1}` and arbitrary-order `ℓ`-reordering `IP₂`.
5. **Four Peano-Free Complexity Barriers (`compgeom_unconditional_four_barriers_peano_free`).** -/
theorem obdd_dynamic_reorder_and_bounded_proj_synthesis :
    -- (1) Soundness across all six dynamic OBDD / 1-NBP / bounded-projection / tree systems:
    ((∀ {n : Nat} {cnf : CNF n} (P : OBDDReorderConjProof cnf), cnf.Unsatisfiable) ∧
     (∀ {n : Nat} {cnf : CNF n} (P : OneNBPConjProof cnf), cnf.Unsatisfiable) ∧
     (∀ {n k : Nat} {cnf : CNF n} (P : OBDDBoundedProjReorderProof k cnf), cnf.Unsatisfiable) ∧
     (∀ {n : Nat} {cnf : CNF n} (P : TreeOBDDWeakReorderProof (cnf.map Clause.eval)),
       cnf.Unsatisfiable)) ∧
    -- (2) Unconditional exponential lower bounds (IKRS '20, doi:10.1017/jsl.2019.53):
    ((∀ {n : Nat} (charge : Fin n → Bool),
        totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true →
        ∀ (P : OneNBPConjProof
          (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)),
          2 ^ (n / 64000000) ≤ P.totalSize) ∧
     (∀ {n : Nat} (P : OBDDReorderConjProof (phpCNF n)), 2 ^ (n / 512) ≤ P.totalSize) ∧
     (∀ {t n : Nat}, 2 ≤ t → 256 * t ^ 8 ≤ n →
        ∀ {π : Equiv.Perm (Fin (ccTotalVars n (t ^ 2 + 1)))},
        XBeforeY ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π →
        ∀ (P : OBDDConjExactProof π (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF),
        2 ^ t ≤ 10 * (P.totalSize + 1) ^ 4)) ∧
    -- (3) Strict p-simulation hierarchy OBDD(∧) ⊊_p OBDD(∧, reorder) ⊊_p 1-BP(∧) & TreeRes ≰_p:
    ((PSimulates obddReorderConjSystem obddConjExactSystem ∧
      ¬ PSimulates obddConjExactSystem obddReorderConjSystem) ∧
     (PSimulates oneBPConjSystem obddReorderConjSystem ∧
      ¬ PSimulates obddReorderConjSystem oneBPConjSystem) ∧
     ¬ PSimulates obddReorderConjSystem treeResSystem ∧
     (∀ {t : Nat}, 8 ≤ t →
        (∀ (τ : Equiv.Perm (Fin (biksNumVars t))) (P : OBDDProjProof τ (biksReorderSepCNF t)),
          2 ^ (t / 4 - 1) ≤ P.totalSize) ∧
        (∃ P : OBDDReorderProof (biksReorderSepCNF t),
          P.totalSize ≤ 10 ^ 12 * (biksV t + 1) ^ 17 ∧
          P.totalSize ≤ 10 ^ 97 * (t + 1) ^ 272))) ∧
    -- (4) Bounded-projection OBDD(∧, ∃_{≤ n/20}, reorder) & multi-order Tree-OBDD (BIKRS '21):
    ((∀ {n k : Nat}, k ≤ n / 20 → ∀ (charge : Fin n → Bool),
        totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true →
        ∀ (P : OBDDBoundedProjReorderProof k
          (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)),
          2 ^ (n / 64000000) ≤ P.totalSize) ∧
     (∀ {m n : Nat}, 1 ≤ m → ∀ (P : TreeOBDDWeakReorderProof (gipFormula m n)),
        (∀ ord ∈ P.tree.ordersUsed, OrderCutSeparatesEmbed (gipEmbed m n) ord) →
        n < 4 ^ m * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) *
          (2 * Nat.clog 2 P.tree.leaves + 3) + 1)) ∧
     (∀ {N : Nat} (ords : List (Equiv.Perm (Fin N))),
        ∃ (s : Nat) (xVar yVar : Fin s → Fin N),
          N / 2 ^ (ords.length + 1) ≤ s ∧
          Function.Injective xVar ∧ Function.Injective yVar ∧
          (∀ i j : Fin s, xVar i ≠ yVar j) ∧
          ∀ (P : TreeOBDDWeakReorderProof
              [fun a : Assignment N =>
                gip 2 s (fun p r => if p.val = 0 then a (xVar r) else a (yVar r)),
               fun a : Assignment N =>
                !gip 2 s (fun p r => if p.val = 0 then a (xVar r) else a (yVar r))]),
            (∀ ord ∈ P.tree.ordersUsed, ord ∈ ords) →
            N / 2 ^ (ords.length + 1) ≤
              2 * ((Nat.clog 2 (P.tree.maxNodeSize + 1) + 1) *
                (2 * Nat.clog 2 P.tree.leaves + 3)))) ∧
    -- (5) Peano-free four complexity barriers (choice-free separations, BGS/AW, natural proofs,
    --     and algebraic/geometric barriers):
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      (∀ c k n : Nat, n ≥ 2 ^ (c + k + 5) →
        ¬PNP.ConstructiveKarpLipton.HasCircuitOfBitSize
          (PNP.KannanTheorem.kannanHardLang c k) n (c * (n + 1) ^ k))) :=
  ⟨⟨fun P => obddReorderConj_sound P, fun P => oneNBPConj_sound P,
    fun P => obddBoundedProjReorder_sound P, fun P => treeOBDDWeakReorder_cnf_sound P⟩,
   ⟨fun charge hodd P => oneNBPConj_expander_tseitin_exp_lb charge hodd P,
    fun P => obddReorderConj_php_exp_lb P,
    fun ht hn _ hXY P => obddConjExact_clique_coloring_exp_lb ht hn hXY P⟩,
   ⟨obddConjExact_strictly_weaker_than_obddReorderConj,
    obddReorderConj_strictly_weaker_than_oneBP,
    not_obddReorderConj_p_simulates_treeRes,
    fun ht8 => obddReorder_exponentially_separates_from_fixedOrder ht8⟩,
   ⟨fun hk charge hodd P => obddBoundedProjReorder_expander_tseitin_exp_lb hk charge hodd P,
    fun hm P hord => (treeOBDDWeakReorder_gip_exp_lb hm P hord).1,
    fun ords => treeOBDDWeakReorder_multiOrder_ip_lb ords⟩,
   PNP.OutputSensitiveHullAndSweepAtlas.compgeom_unconditional_four_barriers_peano_free.1⟩

/-- **Single Isolated `Peano`-Consistency Capstone (`obdd_dynamic_reorder_peano_capstone`):**
Combines the Peano-free dynamic OBDD / `1-NBP(∧)` / bounded-projection / multi-order synthesis
with the `Peano`-consistency four-barrier capstone
(`PNP.OutputSensitiveHullAndSweepAtlas.compgeom_four_barrier_and_peano_capstone`). -/
theorem obdd_dynamic_reorder_peano_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((PSimulates obddReorderConjSystem obddConjExactSystem ∧
      ¬ PSimulates obddConjExactSystem obddReorderConjSystem) ∧
     (PSimulates oneBPConjSystem obddReorderConjSystem ∧
      ¬ PSimulates obddReorderConjSystem oneBPConjSystem) ∧
     ¬ PSimulates obddReorderConjSystem treeResSystem) ∧
    (∀ {n k : Nat}, k ≤ n / 20 → ∀ (charge : Fin n → Bool),
      totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true →
      ∀ (P : OBDDBoundedProjReorderProof k
        (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)),
        2 ^ (n / 64000000) ≤ P.totalSize) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬PNP.OracleCounterexample.RelativizedQ1 ∧ ¬PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬PNP.OracleCounterexample.RelativizedQ3 ∧ ¬PNP.OracleCounterexample.RelativizedQ4 ∧
      (∀ q : List Bool, PNP.OracleCounterexample.counterexampleOracle q =
        PNP.CircuitClosureOracle.bstar q) ∧
      (FFL.FirstOrder.Arithmetic.Peano ⊬
        PNP.OracleCounterexample.counterexampleWordwiseEqBstar)) :=
  ⟨⟨obddConjExact_strictly_weaker_than_obddReorderConj,
    obddReorderConj_strictly_weaker_than_oneBP,
    not_obddReorderConj_p_simulates_treeRes⟩,
   fun hk charge hodd P => obddBoundedProjReorder_expander_tseitin_exp_lb hk charge hodd P,
   PNP.OutputSensitiveHullAndSweepAtlas.compgeom_four_barrier_and_peano_capstone.1.1⟩

end PNP.OBDDLimitedProjAndMultiOrderLB

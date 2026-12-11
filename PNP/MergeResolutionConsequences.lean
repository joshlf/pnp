/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MergeResolutionCore
import PNP.MergeResolutionDAG
import PNP.MergeResolutionPrune
import PNP.MergeResolutionLowerBound
import PNP.MergeResolutionSeparation

/-!
# Unconditional `Theorem 5.1` & Structural Consequences (`[VLFK23, Sections 5.3–5.4]`)

This module completes the unconditional `O(n log n)` vs `Omega(n^2 log n)` lower bound and
structural corollaries of Vinyals, Li, Fleming, Kolokolova, and Ganesh (*SAT 2023*,
`https://doi.org/10.4230/LIPIcs.SAT.2023.27`; preprint `arXiv:2304.09422v1`,
`https://doi.org/10.48550/arXiv.2304.09422`):

1. **Unconditional `Theorem 5.1` (`O(n log n)` vs `Omega(n^2 log n)`):**
   Proves `15 * n * (n - 2) * ceilLog2Exact n <= 16 * exactDAGResolveCount` for `ExactGeneralRMADAG`
   and `RMARefutation` (`theorem_5_1_from_pruneWOnly`, reusable in Section 6), paired with the
   `O(n log n)` `DAGResProof` upper bound (`theorem_5_1_dagRes_vs_rma_separation`).
2. **`Corollary 5.12` (Non-Closure of `RML` & `RMA` Under Restrictions):**
   Constructs `FormulaFOrZAndNegZ = (FormulaF ∨ +z) ∧ ¬z`, giving an explicit `O(n log n)`
   `RMLRefutation` (`rml_formulaFOrZAndNegZ`) while setting `z := false` recovers `FormulaF`
   with an `Omega(n^2 log n)` `RMARefutation` lower bound.
3. **`Corollary 5.11` (Weakening Speedup for `RML` vs `RMA`):**
   Constructs `FormulaFAndNegZ = FormulaF ∧ ¬z`, giving an explicit `O(n log n)`
   `RMLWeakRefutation` via 1-step merge weakenings (`rmlWeak_formulaFAndNegZ`) while proving
   every `RMARefutation` still requires `Omega(n^2 log n)` steps (`corollary_5_11_weakening_speedup`).
-/

set_option autoImplicit false

namespace PNP.MergeResolutionConsequences

open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (PSimulates cnfSize cnfSize_le)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.MergeResolutionCore
open PNP.MergeResolutionDAG
open PNP.MergeResolutionPrune
open PNP.MergeResolutionLowerBound
open PNP.MergeResolutionSeparation

/-! ## Section 1: Unconditional `Theorem 5.1` (`O(n log n)` vs `Omega(n^2 log n)`) -/

private theorem conseq_exactResolve_eval {N : Nat} {c₁ c₂ c : Clause N} {v : Fin N}
    (hres : IsExactResolve c₁ c₂ v c) (a : Fin N → Bool)
    (h1 : Clause.eval c₁ a = true) (h2 : Clause.eval c₂ a = true) :
    Clause.eval c a = true := by
  rw [Clause.eval_eq_true_iff] at h1 h2 ⊢
  cases hva : a v with
  | true =>
      obtain ⟨lt, hlt, hlt_t⟩ := h2
      have hne : lt ≠ ⟨v, false⟩ := fun heq => by
        rw [heq] at hlt_t
        simp [Lit.eval, hva] at hlt_t
      exact ⟨lt, (hres.2.2 lt).mpr (Or.inr ⟨hlt, hne⟩), hlt_t⟩
  | false =>
      obtain ⟨lt, hlt, hlt_t⟩ := h1
      have hne : lt ≠ ⟨v, true⟩ := fun heq => by
        rw [heq] at hlt_t
        simp [Lit.eval, hva] at hlt_t
      exact ⟨lt, (hres.2.2 lt).mpr (Or.inl ⟨hlt, hne⟩), hlt_t⟩

private theorem conseq_wBlockCount_mono {k m n : Nat} {hasTail : Bool} (hn : 0 < n)
    {c₁ c₂ : Clause (chainNumVars k m n hasTail)} (hsub : ClauseSubset c₁ c₂) :
    wBlockCount k m n hasTail hn c₁ ≤ wBlockCount k m n hasTail hn c₂ := by
  unfold wBlockCount wBlocksOfClause
  suffices h : ∀ js : List (Fin k),
      (js.filter fun j =>
        c₁.any fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some j)).length ≤
      (js.filter fun j =>
        c₂.any fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some j)).length from
    h (List.finRange k)
  intro js
  induction js with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
      rw [List.filter_cons, List.filter_cons]
      have himp : c₁.any (fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some a)) = true →
          c₂.any (fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some a)) = true := fun h1 => by
        obtain ⟨lt, hlt, hl⟩ := List.any_eq_true.mp h1
        exact List.any_eq_true.mpr ⟨lt, hsub lt hlt, hl⟩
      cases ha1 : c₁.any (fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some a)) <;>
        cases ha2 : c₂.any (fun lt => decide (wBlockOf? k m n hasTail hn lt.var = some a))
      · exact ih
      · simp; omega
      · exact absurd (himp ha1) (by rw [ha2]; decide)
      · simp; omega

/-- Every valid `ExactGeneralRMADAG` of `ChainCNF k m n hasTail` (with `2 ≤ m * k ∨ hasTail = true`)
must depend on at least one `X`-axiom, since `chainWClauses` alone is satisfiable. -/
theorem chainCNF_last_depX {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 2 ≤ n) (hasTail : Bool)
    (hk2 : 2 ≤ m * k ∨ hasTail = true)
    (π : ExactGeneralRMADAG (ChainCNF k m n hk hm (by omega) hasTail)) :
    exactNodeDependsX isWVar π.nodes (π.nodes.length - 1) = true := by
  have hx_nonW : ∀ (i : Fin (m * k)) (b : Bool),
      isWClauseBool (isWVar (k := k) (m := m) (n := n) (hasTail := hasTail))
        (xChainClause hk (by omega) i b) = false := fun i b => by
    unfold isWClauseBool
    rw [Bool.eq_false_iff]; intro hall
    by_cases h0 : 0 < i.1
    · have hi_b : i.1 - 1 < xVarCount k m hasTail := by
        have := i.2; unfold xVarCount; cases hasTail <;> simp <;> omega
      have hm_l : (⟨xVarIdx (i.1 - 1) hi_b, false⟩ : Lit (chainNumVars k m n hasTail)) ∈
          xChainClause hk (by omega) i b :=
        List.mem_append_right _ (List.mem_append_left _ (by simp [h0]))
      have hwt := (List.all_eq_true.mp hall) _ hm_l
      dsimp [isWVar, xVarIdx] at hwt
      have := of_decide_eq_true hwt; omega
    · have hi0 : i.1 = 0 := by omega
      have hxb : i.1 < xVarCount k m hasTail := by
        unfold xVarCount
        rcases hk2 with h2 | ht
        · cases hasTail <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
        · rw [ht]; simp only [↓reduceIte]; rw [hi0]; exact Nat.mul_pos hm hk
      have hm_l : (⟨xVarIdx i.1 hxb, true⟩ : Lit (chainNumVars k m n hasTail)) ∈
          xChainClause hk (by omega) i b :=
        List.mem_append_right _ (List.mem_append_right _ (by simp [hxb]))
      have hwt := (List.all_eq_true.mp hall) _ hm_l
      dsimp [isWVar, xVarIdx] at hwt
      have := of_decide_eq_true hwt; omega
  have heval : ∀ j, (hj : j < π.nodes.length) → exactNodeDependsX isWVar π.nodes j = false →
      Clause.eval (π.nodes[j]'hj).clause (fun _ => false) = true := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj hdx
        have hs := π.valid j hj
        cases hnd : π.nodes[j]'hj with
        | axiomNode c =>
            have hq : π.nodes[j]? = some (.axiomNode c) := by
              rw [List.getElem?_eq_getElem hj, hnd]
            rw [exactNodeDependsX_axiom isWVar π.nodes hq, Bool.not_eq_false'] at hdx
            rw [hnd] at hs
            have hcW : c ∈ chainWClauses k m n hasTail := by
              unfold ChainCNF at hs
              rcases List.mem_append.mp hs.1 with hW | hX
              · exact hW
              · exfalso
                unfold chainXClauses at hX
                rcases List.mem_append.mp hX with hXi | hXt
                · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil,
                    or_false] at hXi
                  obtain ⟨i, _, hc_eq⟩ := hXi
                  rcases hc_eq with rfl | rfl
                  · rw [hx_nonW i true] at hdx; cases hdx
                  · rw [hx_nonW i false] at hdx; cases hdx
                · unfold xTailClauses at hXt
                  split_ifs at hXt with ht
                  · simp only [List.mem_singleton] at hXt; subst hXt
                    have hxb : m * k - 1 < xVarCount k m hasTail := by
                      have hmk : 0 < m * k := Nat.mul_pos hm hk
                      unfold xVarCount; rw [ht]; simp; omega
                    have hwt := (List.all_eq_true.mp hdx) ⟨xVarIdx (m * k - 1) hxb, false⟩
                      List.mem_cons_self
                    dsimp [isWVar, xVarIdx] at hwt
                    have := of_decide_eq_true hwt; omega
                  · cases hXt
            exact (CNF.eval_eq_true_iff (chainWClauses k m n hasTail) (fun _ => false)).mp
              (chainWClauses_satisfiable k m n hasTail) c hcW
        | resolveNode iL iR piv cl =>
            have hq : π.nodes[j]? = some (.resolveNode iL iR piv cl) := by
              rw [List.getElem?_eq_getElem hj, hnd]
            rw [hnd] at hs
            obtain ⟨hL, hR, nL, nR, hnL, hnR, hres, _⟩ := hs
            rw [exactNodeDependsX_resolve isWVar π.nodes hq hL hR,
              Bool.or_eq_false_iff] at hdx
            have hiL_lt : iL < π.nodes.length := Nat.lt_trans hL hj
            have hiR_lt : iR < π.nodes.length := Nat.lt_trans hR hj
            have hnL_eq : π.nodes[iL]'hiL_lt = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiL_lt, hnL])
            have hnR_eq : π.nodes[iR]'hiR_lt = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hiR_lt, hnR])
            have h1 := hnL_eq ▸ ih iL hL hiL_lt hdx.1
            have h2 := hnR_eq ▸ ih iR hR hiR_lt hdx.2
            exact conseq_exactResolve_eval hres (fun _ => false) h1 h2
  by_contra hno
  have hlen_pos : 0 < π.nodes.length := List.length_pos_of_ne_nil π.nonempty
  have hlast_lt : π.nodes.length - 1 < π.nodes.length := Nat.sub_lt hlen_pos Nat.one_pos
  have hf := heval (π.nodes.length - 1) hlast_lt (Bool.eq_false_iff.mpr hno)
  have hnil : (π.nodes[π.nodes.length - 1]'hlast_lt).clause = [] := by
    simpa [List.getLast_eq_getElem] using π.last_nil
  rw [hnil] at hf
  cases hf

/-- Core lower-bound engine after restriction & `lemma_5_6_pruneWOnly` (`[VLFK23, Thm 5.1]`):
for any pruned `ChainCNF k m n hasTail` derivation with `15 * b ≤ k` whose `W`-only nodes are not
reused and all clauses have `wBlockCount ≤ 60 * b / 8`, `15 * m * (n - 2) * b ≤ 16 * resolveCount`. -/
theorem theorem_5_1_from_pruneWOnly {b k m n : Nat} {hasTail : Bool}
    (hb : 1 ≤ b) (hk15 : 15 * b ≤ k) (hm : 0 < m) (hn : 2 ≤ n)
    {nodes : List (ExactDAGNode (chainNumVars k m n hasTail))}
    (hv : exactDAGNodesValid (ChainCNF k m n (by omega) hm (by omega) hasTail) nodes)
    (hne : nodes ≠ [])
    (hlastW : isWClauseBool isWVar (nodes.getLast hne).clause = true)
    (hlastDepX : exactNodeDependsX isWVar nodes (nodes.length - 1) = true)
    (hwout : ∀ u, (hu : u < nodes.length) →
      isWClauseBool isWVar (nodes[u]'hu).clause = true →
      (∃ iL iR v0 c0, nodes[u] = .resolveNode iL iR v0 c0) → exactDAGOutdegree nodes u ≤ 1)
    (hmu : ∀ u, (hu : u < nodes.length) →
      wBlockCount k m n hasTail (by omega) (nodes[u]'hu).clause ≤ 60 * b / 8) :
    15 * m * (n - 2) * b ≤ 16 * nodes.countP exactDAGNodeIsResolve := by
  have hk2 : 2 ≤ k := by omega
  have hn_pos : 0 < n := by omega
  let partCnt : Fin m → Nat := fun i =>
    ((List.range nodes.length).filter fun u =>
      inPart k m n hasTail hn_pos nodes i u &&
      match nodes[u]? with | some nd => exactDAGNodeIsResolve nd | none => false).length
  have hper_i : ∀ i : Fin m, (n - 2) * (15 * b) ≤ 8 * partCnt i := by
    intro i
    obtain ⟨eta, heta_v, heta_ne, heta_W, heta_dx, heta_anc, heta_res, heta_mu⟩ :=
      lemma_5_9_partETA hk2 hm hn i hv hne hlastW hlastDepX hwout hmu
    have hlow := lemma_5_10_wAx_lower_bound hk2 hn heta_v heta_ne heta_W heta_dx heta_anc
    have hdiff : 15 * b ≤
        2 * (k - wBlockCount k 1 n false (by omega) (eta.getLast heta_ne).clause) := by omega
    have hres_le : eta.countP exactDAGNodeIsResolve ≤ partCnt i := by
      dsimp only [partCnt]; exact heta_res
    calc (n - 2) * (15 * b)
        ≤ (n - 2) * (2 * (k - wBlockCount k 1 n false (by omega)
            (eta.getLast heta_ne).clause)) := Nat.mul_le_mul_left _ hdiff
      _ = 2 * ((n - 2) * (k - wBlockCount k 1 n false (by omega)
            (eta.getLast heta_ne).clause)) := by
            rw [Nat.mul_left_comm]
      _ ≤ 2 * (4 * eta.countP exactDAGNodeIsResolve) := Nat.mul_le_mul_left 2 hlow
      _ = 8 * eta.countP exactDAGNodeIsResolve := by omega
      _ ≤ 8 * partCnt i := Nat.mul_le_mul_left 8 hres_le
  have hsum_ge : m * ((n - 2) * (15 * b)) ≤ 8 * ((List.finRange m).map partCnt).sum := by
    let target := (n - 2) * (15 * b)
    have hconst : ∀ ms : List (Fin m), (ms.map (fun _ => target)).sum = ms.length * target :=
      fun ms => by
        induction ms with
        | nil => simp
        | cons _ as ih =>
            rw [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]
    have hmap_le : ∀ (ms : List (Fin m)) (f g : Fin m → Nat), (∀ i ∈ ms, f i ≤ g i) →
        (ms.map f).sum ≤ (ms.map g).sum := fun ms f g h => by
      induction ms with
      | nil => exact Nat.le_refl 0
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hmul8 : ∀ ms : List (Fin m),
        (ms.map (fun i => 8 * partCnt i)).sum = 8 * (ms.map partCnt).sum := fun ms => by
      induction ms with
      | nil => simp
      | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]
    have h1 := hmap_le (List.finRange m) (fun _ => target) (fun i => 8 * partCnt i)
      (fun i _ => hper_i i)
    rw [hconst, List.length_finRange, hmul8] at h1
    exact h1
  have hpart : ((List.finRange m).map partCnt).sum ≤ 2 * nodes.countP exactDAGNodeIsResolve := by
    dsimp only [partCnt]
    exact lemma_5_8_partCount hk2 hn_pos nodes
  have heq_lhs : 15 * m * (n - 2) * b = m * ((n - 2) * (15 * b)) := by
    simp only [Nat.mul_comm, Nat.mul_left_comm]
  rw [heq_lhs]
  calc m * ((n - 2) * (15 * b))
      ≤ 8 * ((List.finRange m).map partCnt).sum := hsum_ge
    _ ≤ 8 * (2 * nodes.countP exactDAGNodeIsResolve) := Nat.mul_le_mul_left 8 hpart
    _ = 16 * nodes.countP exactDAGNodeIsResolve := by omega

/-- Pure-`Nat` bridge: if `m, n ≤ 2 ^ b` (`1 ≤ b`), then `16 * R < 15 * m * (n - 2) * b` implies
`2 * R + 1 ≤ 8 ^ b` (ensuring `π'.nodes.length ≤ 8 ^ b` for `Lemma 5.5`). -/
theorem nat_15_16_lt_implies_2r_le_8pow {b m n R : Nat} (hm : m ≤ 2 ^ b) (hn : n ≤ 2 ^ b)
    (hlt : 16 * R < 15 * m * (n - 2) * b) : 2 * R + 1 ≤ 8 ^ b := by
  have h15b : ∀ t : Nat, 15 * t ≤ 8 * 2 ^ t := by
    intro t
    induction t with
    | zero => decide
    | succ t ih =>
        cases t with
        | zero => decide
        | succ t' =>
            have h8 : 15 ≤ 8 * 2 ^ (t' + 1) := by
              have hp : 1 ≤ 2 ^ (t' + 1) := Nat.pow_pos (by omega)
              have : 2 ≤ 2 ^ (t' + 1) := by rw [Nat.pow_succ]; omega
              omega
            rw [Nat.mul_succ, Nat.pow_succ]
            omega
  have h8eq : ∀ t : Nat, 8 ^ t = 2 ^ t * (2 ^ t * 2 ^ t) := fun t => by
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [Nat.pow_succ 8 t, ih, Nat.pow_succ 2 t]
        have h8f : (8 : Nat) = 2 * (2 * 2) := rfl
        rw [h8f]
        simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  have hprod : 15 * m * (n - 2) * b ≤ 8 * 8 ^ b := by
    have hmn : m * (n - 2) ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hm (by omega)
    calc 15 * m * (n - 2) * b
        = (15 * b) * (m * (n - 2)) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ (8 * 2 ^ b) * (2 ^ b * 2 ^ b) := Nat.mul_le_mul (h15b b) hmn
      _ = 8 * (2 ^ b * (2 ^ b * 2 ^ b)) := by simp only [Nat.mul_assoc]
      _ = 8 * 8 ^ b := by rw [h8eq b]
  omega

/-- **`[VLFK23, Theorem 5.1]` (`ExactGeneralRMADAG` Lower Bound):**
For `l = 60 * ceilLog2Exact n`, `hm_le : m ≤ 2 ^ ceilLog2Exact n` (satisfied e.g. for `m = n`),
every `ExactGeneralRMADAG` refutation of `FormulaF l m n` requires at least
`15 * m * (n - 2) * ceilLog2Exact n / 16` resolution steps. -/
theorem theorem_5_1_exactGeneralRMADAG_lower_bound {m n : Nat} (hm : 0 < m) (hn : 2 ≤ n)
    (hm_le : m ≤ 2 ^ ceilLog2Exact n)
    (π : ExactGeneralRMADAG
      (FormulaF (60 * ceilLog2Exact n) m n (by
        have := one_le_ceilLog2Exact hn; omega) hm (by omega))) :
    15 * m * (n - 2) * ceilLog2Exact n ≤ 16 * exactDAGResolveCount π := by
  let b := ceilLog2Exact n
  have hb : 1 ≤ b := one_le_ceilLog2Exact hn
  by_contra hlt
  have hlt' : 16 * exactDAGResolveCount π < 15 * m * (n - 2) * b :=
    Nat.lt_of_not_ge hlt
  obtain ⟨π', hcnt', hlen', _⟩ := exactGeneralRMADAG_prune π
  have hlt_p : 16 * exactDAGResolveCount π' < 15 * m * (n - 2) * b := by omega
  have h2r : 2 * exactDAGResolveCount π' + 1 ≤ 8 ^ b :=
    nat_15_16_lt_implies_2r_le_8pow hm_le (le_pow_ceilLog2Exact n) hlt_p
  have hlen8 : π'.nodes.length ≤ 8 ^ b := Nat.le_trans hlen' h2r
  obtain ⟨v, hv15, hwblk⟩ := lemma_5_5_formulaF_restriction hb hm hn π' hlen8
  have hk2 : 2 ≤ v.starCount := by omega
  have hwpres := choiceRho_substWPres v (by omega) hm hn hk2 π'
  have hmk2 : 2 ≤ m * (60 * b) ∨ false = true := Or.inl (by
    have h1 : 2 ≤ 60 * b := by omega
    calc 2 ≤ 60 * b := h1
    _ = 1 * (60 * b) := (Nat.one_mul _).symm
    _ ≤ m * (60 * b) := Nat.mul_le_mul_right _ hm)
  have hlastDep := chainCNF_last_depX (by omega) hm hn false hmk2 π'
  have hnw_out := (lemma_5_3_chainCNF_wOnly (by omega) hm (by omega) false hmk2 π').2
  obtain ⟨res⟩ := lemma_5_6_pruneWOnly π' (choiceRho m n v (by omega) hm (by omega))
    isWVar isWVar hwpres hlastDep hnw_out
  have hmu : ∀ u, (hu : u < res.pNodes.length) →
      wBlockCount v.starCount m n (choiceHasTail v (by omega)) (by omega)
        (res.pNodes[u]'hu).clause ≤ 60 * b / 8 := by
    intro u hu
    obtain ⟨c', hc', hsub⟩ := res.orig_clause u hu
    exact Nat.le_trans (conseq_wBlockCount_mono (by omega) hsub)
      (hwblk (res.origOf u) (res.orig_lt u hu) c' hc')
  have hlow := theorem_5_1_from_pruneWOnly hb hv15 hm hn res.valid res.nonempty
    res.last_isW res.last_depX res.w_outdegree_le hmu
  have hres_le : res.pNodes.countP exactDAGNodeIsResolve ≤ exactDAGResolveCount π' :=
    res.resLe_bound
  omega

/-- **`[VLFK23, Theorem 5.1]` (`RMARefutation` Quadratic Lower Bound):**
For every `n ≥ 2` and `l = 60 * ceilLog2Exact n`, every `RMARefutation` of `FormulaF l n n`
satisfies `15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π.deriv.size` (`Ω(n^2 log n)`). -/
theorem theorem_5_1_rma_quadratic_lower_bound {n : Nat} (hn : 2 ≤ n)
    (π : RMARefutation
      (FormulaF (60 * ceilLog2Exact n) n n (by
        have := one_le_ceilLog2Exact hn; omega) (by omega) (by omega))) :
    15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π.deriv.size := by
  obtain ⟨π', hcnt⟩ := rmaRefutation_to_exactGeneralRMADAG π
  have hlow := theorem_5_1_exactGeneralRMADAG_lower_bound (by omega) hn
    (le_pow_ceilLog2Exact n) π'
  omega

/-- Full unconditional `O(n log n)` vs `Ω(n^2 log n)` separation between General Resolution
(`DAGResProof`) and Merge Resolution (`RMARefutation`) on `FormulaF (60 * ceilLog2Exact n) n n`. -/
theorem theorem_5_1_dagRes_vs_rma_separation (n : Nat) (hn : 2 ≤ n) :
    let l := 60 * ceilLog2Exact n
    let hl : 0 < l := by have := one_le_ceilLog2Exact hn; omega
    let F := FormulaF l n n hl (by omega) (by omega)
    F.length = 2 * l * (n - 1) + 2 * n * l ∧
    chainNumVars l n n false = n * l - 1 + l * n ∧
    (∃ π_dag : DAGResProof F, π_dag.size ≤ 4 * l * n + 6 * n * l + 2) ∧
    (∀ π_rma : RMARefutation F,
      15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π_rma.deriv.size) := by
  intro l hl F
  refine ⟨?_, ?_, lemma_5_2_dagRes_upper_bound hl (by omega) hn,
    fun π_rma => theorem_5_1_rma_quadratic_lower_bound hn π_rma⟩
  · simpa [F, FormulaF] using chainCNF_length l n n hl (by omega) (by omega) false
  · simp [chainNumVars, xVarCount]

/-! ## Section 2: `Corollary 5.12` — Non-Closure Under Restrictions (`(F ∨ z) ∧ ¬z`) -/

/-- Fresh variable index `z` appended after `N` variables (`zVar = N`). -/
def zVar {N : Nat} : Fin (N + 1) :=
  ⟨N, Nat.lt_succ_self N⟩

/-- Lift a literal from `Fin N` into `Fin (N + 1)` without modifying polarity. -/
def liftLitZ {N : Nat} (lt : Lit N) : Lit (N + 1) :=
  ⟨⟨lt.var.1, Nat.lt_succ_of_lt lt.var.2⟩, lt.sign⟩

/-- Lift an entire clause from `Fin N` into `Fin (N + 1)`. -/
def liftClauseZ {N : Nat} (c : Clause N) : Clause (N + 1) :=
  c.map liftLitZ

/-- Extend clause `c` over `Fin N` by appending positive literal `+z` (`clauseAddZ c = c ∨ +z`). -/
def clauseAddZ {N : Nat} (c : Clause N) : Clause (N + 1) :=
  liftClauseZ c ++ [⟨zVar, true⟩]

/-- `(FormulaF k m n ∨ +z) ∧ ¬z` used in `Corollary 5.12` (`RML` vs `RMA` under restrictions). -/
def FormulaFOrZAndNegZ (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) :
    CNF (chainNumVars k m n false + 1) :=
  (FormulaF k m n hk hm hn).map clauseAddZ ++ [[⟨zVar, false⟩]]

/-- `FormulaF k m n ∧ ¬z` used in `Corollary 5.11` (`RML + Weakening` vs `RMA`). -/
def FormulaFAndNegZ (k m n : Nat) (hk : 0 < k) (hm : 0 < m) (hn : 0 < n) :
    CNF (chainNumVars k m n false + 1) :=
  (FormulaF k m n hk hm hn).map liftClauseZ ++ [[⟨zVar, false⟩]]

private theorem liftLitZ_inj {N : Nat} {a b : Lit N} (h : liftLitZ a = liftLitZ b) : a = b := by
  rcases a with ⟨va, sa⟩; rcases b with ⟨vb, sb⟩
  have hv : va.1 = vb.1 := congrArg (fun lt => lt.var.1) h
  have hs : sa = sb := congrArg Lit.sign h
  have hvar : va = vb := Fin.ext hv
  cases hvar; cases hs; rfl

private theorem liftLitZ_ne_zVar {N : Nat} (lt : Lit N) (sg : Bool) :
    liftLitZ lt ≠ ⟨zVar, sg⟩ := fun h => by
  have hv := congrArg Fin.val (congrArg Lit.var h)
  dsimp only [liftLitZ, zVar] at hv
  omega

private theorem liftLitZ_neg {N : Nat} (lt : Lit N) :
    litNeg (liftLitZ lt) = liftLitZ (litNeg lt) := rfl

private theorem inputStepsValid_push_single {N : Nat} {db : List (Clause N)}
    {cur side concl : Clause N} {piv : Fin N}
    (hs : side ∈ db) (hnt_s : IsNonTaut side) (hres : IsExactResolveEither cur side piv concl)
    (hnt_c : IsNonTaut concl) :
    inputStepsValid db cur [⟨side, piv, concl⟩] :=
  ⟨hs, hnt_s, hres, hnt_c, trivial⟩

private theorem conseq_lastIsMerge_append_singleton {N : Nat} (cur0 : Clause N)
    (ls : List (InputStep N)) (st : InputStep N) (hne : ls ≠ [])
    (hmg : IsMergePremises ((ls.getLast?.map InputStep.conclusion).getD cur0) st.side st.pivot) :
    inputStepsLastIsMerge cur0 (ls ++ [st]) := by
  induction ls generalizing cur0 with
  | nil => exact absurd rfl hne
  | cons a as ih =>
      cases as with
      | nil => exact hmg
      | cons a' as' => exact ih a.conclusion (List.cons_ne_nil _ _) hmg

private theorem exactResolve_liftZ_with_posZ {N : Nat} {c₁ c₂ c : Clause N} {v : Fin N}
    (hres : IsExactResolveEither c₁ c₂ v c) :
    IsExactResolveEither (clauseAddZ c₁) (clauseAddZ c₂)
      ⟨v.1, Nat.lt_succ_of_lt v.2⟩ (clauseAddZ c) ∧
    IsMergePremises (clauseAddZ c₁) (clauseAddZ c₂) ⟨v.1, Nat.lt_succ_of_lt v.2⟩ := by
  let v' : Fin (N + 1) := ⟨v.1, Nat.lt_succ_of_lt v.2⟩
  let lz : Lit (N + 1) := ⟨zVar, true⟩
  have hz_mem : ∀ d : Clause N, lz ∈ clauseAddZ d := fun d =>
    List.mem_append_right _ List.mem_cons_self
  have hv_ne : ∀ sg : Bool, lz ≠ ⟨v', sg⟩ := fun sg h => by
    have hv := congrArg Fin.val (congrArg Lit.var h)
    dsimp only [lz, zVar, v'] at hv; omega
  have hsub : ∀ (a b d : Clause N), IsExactResolve a b v d →
      IsExactResolve (clauseAddZ a) (clauseAddZ b) v' (clauseAddZ d) := fun a b d ha => by
    refine ⟨List.mem_append_left _ (List.mem_map.mpr ⟨⟨v, true⟩, ha.1, rfl⟩),
      List.mem_append_left _ (List.mem_map.mpr ⟨⟨v, false⟩, ha.2.1, rfl⟩), fun lt => ?_⟩
    simp only [clauseAddZ, liftClauseZ, List.mem_append, List.mem_map, List.mem_singleton]
    constructor
    · rintro (⟨l, hl, rfl⟩ | rfl)
      · rcases (ha.2.2 l).mp hl with ⟨h1, hne⟩ | ⟨h2, hne⟩
        · exact Or.inl ⟨Or.inl ⟨l, h1, rfl⟩, fun h => hne (liftLitZ_inj h)⟩
        · exact Or.inr ⟨Or.inl ⟨l, h2, rfl⟩, fun h => hne (liftLitZ_inj h)⟩
      · exact Or.inl ⟨Or.inr rfl, hv_ne true⟩
    · rintro (⟨⟨l, hl, rfl⟩ | rfl, hne⟩ | ⟨⟨l, hl, rfl⟩ | rfl, hne⟩)
      · exact Or.inl ⟨l, (ha.2.2 l).mpr (Or.inl ⟨hl, fun h => hne (by subst h; rfl)⟩), rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨l, (ha.2.2 l).mpr (Or.inr ⟨hl, fun h => hne (by subst h; rfl)⟩), rfl⟩
      · exact Or.inr rfl
  refine ⟨?_, ⟨lz, hz_mem c₁, hz_mem c₂, hv_ne true, hv_ne false⟩⟩
  rcases hres with ha | ha
  · exact Or.inl (hsub _ _ _ ha)
  · exact Or.inr (hsub _ _ _ ha)

private theorem wChainStep_exactResolve {k m n : Nat} (j : Fin k) (b : Bool)
    {q : Nat} (hq : q + 1 < n) (hq0 : 0 < q) :
    let cL : Clause (chainNumVars k m n false) :=
      [⟨wVarIdx j ⟨0, by omega⟩, b⟩, ⟨wVarIdx j ⟨q, by omega⟩, !b⟩]
    let cR : Clause (chainNumVars k m n false) :=
      wEqClause j q hq b
    let cO : Clause (chainNumVars k m n false) :=
      [⟨wVarIdx j ⟨0, by omega⟩, b⟩, ⟨wVarIdx j ⟨q + 1, hq⟩, !b⟩]
    IsExactResolveEither cL cR (wVarIdx j ⟨q, by omega⟩) cO := by
  intro cL cR cO
  have h0_ne_q : (⟨0, by omega⟩ : Fin n) ≠ ⟨q, by omega⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hq_ne_q1 : (⟨q, by omega⟩ : Fin n) ≠ ⟨q + 1, hq⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  have hw_inj : ∀ {a₁ a₂ : Fin n},
      @wVarIdx k m n false j a₁ = wVarIdx j a₂ → a₁ = a₂ := fun {a₁ a₂} heq => by
    have hv := congrArg Fin.val heq; dsimp only [wVarIdx] at hv
    exact Fin.ext (by omega)
  cases b with
  | false =>
      refine Or.inl ⟨List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
      simp only [cO, cL, cR, wEqClause, Bool.not_false, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inl ⟨Or.inl rfl, fun h => h0_ne_q (hw_inj (congrArg Lit.var h))⟩
        · exact Or.inr ⟨Or.inr rfl, fun h => hq_ne_q1 (hw_inj (congrArg Lit.var h)).symm⟩
      · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne
  | true =>
      refine Or.inr ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, fun lt => ?_⟩
      simp only [cO, cL, cR, wEqClause, Bool.not_true, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl)
        · exact Or.inr ⟨Or.inl rfl, fun h => h0_ne_q (hw_inj (congrArg Lit.var h))⟩
        · exact Or.inl ⟨Or.inr rfl, fun h => hq_ne_q1 (hw_inj (congrArg Lit.var h)).symm⟩
      · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
          first | exact Or.inl rfl | exact Or.inr rfl | exact absurd rfl hne

private theorem wChain_isNonTaut {k m n : Nat} (j : Fin k) (b : Bool) (q : Nat)
    (hq : q < n) (hq0 : 0 < q) :
    IsNonTaut (clauseAddZ
      ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
        ⟨wVarIdx j ⟨q, hq⟩, !b⟩] : Clause (chainNumVars k m n false))) := by
  intro ⟨lt, h1, h2⟩
  simp only [clauseAddZ, liftClauseZ, List.mem_append, List.mem_map, List.mem_cons,
    List.not_mem_nil, or_false] at h1 h2
  rcases h1 with ⟨l1, rfl | rfl, rfl⟩ | rfl
  · rcases h2 with ⟨l2, rfl | rfl, h2⟩ | h2
    · cases b <;> cases congrArg Lit.sign h2
    · have hv := congrArg Fin.val (congrArg Lit.var h2)
      dsimp only [litNeg, liftLitZ, wVarIdx] at hv; omega
    · rw [liftLitZ_neg] at h2; exact absurd h2 (liftLitZ_ne_zVar _ _)
  · rcases h2 with ⟨l2, rfl | rfl, h2⟩ | h2
    · have hv := congrArg Fin.val (congrArg Lit.var h2)
      dsimp only [litNeg, liftLitZ, wVarIdx] at hv; omega
    · cases b <;> cases congrArg Lit.sign h2
    · rw [liftLitZ_neg] at h2; exact absurd h2 (liftLitZ_ne_zVar _ _)
  · rcases h2 with ⟨l2, rfl | rfl, h2⟩ | h2
    · have hv := congrArg (fun l => l.var.1) h2
      have hlt := (wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩).2
      dsimp only [litNeg, liftLitZ, zVar] at hv; omega
    · have hv := congrArg (fun l => l.var.1) h2
      have hlt := (wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨q, hq⟩).2
      dsimp only [litNeg, liftLitZ, zVar] at hv; omega
    · cases congrArg Lit.sign h2

private theorem clauseAddZ_isNonTaut {N : Nat} {c : Clause N} (hnt : IsNonTaut c) :
    IsNonTaut (clauseAddZ c) := by
  intro ⟨lt, h1, h2⟩
  simp only [clauseAddZ, liftClauseZ, List.mem_append, List.mem_map, List.mem_singleton] at h1 h2
  rcases h1 with ⟨l1, hl1, rfl⟩ | rfl
  · rcases h2 with ⟨l2, hl2, h2⟩ | h2
    · rw [liftLitZ_neg] at h2
      obtain rfl := liftLitZ_inj h2
      exact hnt ⟨l1, hl1, hl2⟩
    · rw [liftLitZ_neg] at h2
      exact absurd h2 (liftLitZ_ne_zVar _ _)
  · rcases h2 with ⟨l2, _, h2⟩ | h2
    · have hv := congrArg (fun l => l.var.1) h2
      have hlt := l2.var.2
      dsimp only [litNeg, liftLitZ, zVar] at hv; omega
    · cases congrArg Lit.sign h2

private theorem liftClauseZ_isNonTaut {N : Nat} {c : Clause N} (hnt : IsNonTaut c) :
    IsNonTaut (liftClauseZ c) := by
  intro ⟨lt, h1, h2⟩
  obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp h1
  obtain ⟨l2, hl2, h2'⟩ := List.mem_map.mp h2
  rw [liftLitZ_neg] at h2'
  obtain rfl := liftLitZ_inj h2'
  exact hnt ⟨l1, hl1, hl2⟩

private def AllMergeValid {N : Nat} : List (Clause N) → List (InputDeriv N) → Prop
  | _, [] => True
  | db, ι :: rest => ι.ValidFrom db ∧ ι.LastIsMerge ∧ AllMergeValid (db ++ [ι.final]) rest

private theorem allMergeValid_append {N : Nat} :
    ∀ {db : List (Clause N)} (bs₁ bs₂ : List (InputDeriv N)),
      AllMergeValid db bs₁ → AllMergeValid (execBlocksDB db bs₁) bs₂ →
      AllMergeValid db (bs₁ ++ bs₂)
  | _, [], _, _, h2 => h2
  | _, _ :: bs₁, bs₂, h1, h2 => ⟨h1.1, h1.2.1, allMergeValid_append bs₁ bs₂ h1.2.2 h2⟩

private theorem allMergeValid_to_rmlBlocksValid {N : Nat} :
    ∀ {db : List (Clause N)} (bs : List (InputDeriv N)) (fin : InputDeriv N),
      AllMergeValid db bs → fin.ValidFrom (execBlocksDB db bs) →
      inputStructBlocksValid RMLAdmissible db (bs ++ [fin])
  | _, [], _, _, hf => hf
  | db, ι :: bs, fin, h, hf => by
      have ih := allMergeValid_to_rmlBlocksValid bs fin h.2.2 hf
      cases hne : bs ++ [fin] with
      | nil => exact absurd hne (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
      | cons ι' rest =>
          rw [List.cons_append, hne]
          exact ⟨h.1, h.2.1, hne ▸ ih⟩

private theorem execBlocksDB_append {N : Nat} (as bs : List (InputDeriv N)) (d : List (Clause N)) :
    execBlocksDB d (as ++ bs) = execBlocksDB (execBlocksDB d as) bs := by
  induction as generalizing d with
  | nil => rfl
  | cons a as ih => exact ih (d ++ [a.final])

private theorem wChainBlock_exists {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (j : Fin k) (b : Bool) (db : List (Clause (chainNumVars k m n false + 1)))
    (hdb : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db) :
    ∃ ι : InputDeriv (chainNumVars k m n false + 1),
      ι.ValidFrom db ∧ ι.LastIsMerge ∧ ι.len = n - 2 ∧
      ι.final = clauseAddZ
        ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
          ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (chainNumVars k m n false)) := by
  let wClause (q : Nat) (hq : q < n) : Clause (chainNumVars k m n false) :=
    [⟨wVarIdx j ⟨0, by omega⟩, b⟩, ⟨wVarIdx j ⟨q, hq⟩, !b⟩]
  have hbuild : ∀ t (ht : t + 2 < n),
      ∃ ss : List (InputStep (chainNumVars k m n false + 1)),
        inputStepsValid db (clauseAddZ (wClause 1 (by omega))) ss ∧
        inputStepsLastIsMerge (clauseAddZ (wClause 1 (by omega))) ss ∧
        ss.length = t + 1 ∧
        (ss.getLast?.map InputStep.conclusion).getD (clauseAddZ (wClause 1 (by omega))) =
          clauseAddZ (wClause (t + 2) ht) := by
    intro t
    induction t with
    | zero =>
        intro ht
        let side0_base := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j 1
          (by omega) b
        have hside0_F : side0_base ∈ FormulaF k m n hk hm (by omega) := by
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_flatMap.mpr ⟨⟨1, by omega⟩, List.mem_finRange _, ?_⟩⟩)
          cases b <;> simp [side0_base]
        have hnt_s0 : IsNonTaut (clauseAddZ side0_base) :=
          clauseAddZ_isNonTaut (chainCNF_isNonTaut hk hm (by omega) false side0_base hside0_F)
        let concl1 := clauseAddZ (wClause 2 ht)
        let pv1 : Fin (chainNumVars k m n false + 1) :=
          ⟨(wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨1, by omega⟩).1,
            Nat.lt_succ_of_lt (wVarIdx j ⟨1, by omega⟩).2⟩
        have hres1 := exactResolve_liftZ_with_posZ
          (wChainStep_exactResolve (k := k) (m := m) (n := n) j b (q := 1) ht Nat.one_pos)
        have hnt1 := wChain_isNonTaut (k := k) (m := m) (n := n) j b 2 ht (by omega)
        exact ⟨[⟨clauseAddZ side0_base, pv1, concl1⟩],
          inputStepsValid_push_single (hdb _ hside0_F) hnt_s0 hres1.1 hnt1, hres1.2, rfl, rfl⟩
    | succ t' ih =>
        intro ht
        obtain ⟨ss', hv', _, hlen', hfin'⟩ := ih (by omega)
        let q := t' + 2
        let sideQ_base := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j q
          (by omega) b
        have hsideQ_F : sideQ_base ∈ FormulaF k m n hk hm (by omega) := by
          refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_flatMap.mpr ⟨⟨q, by omega⟩, List.mem_finRange _, ?_⟩⟩)
          cases b <;> simp [sideQ_base]
        have hnt_sQ : IsNonTaut (clauseAddZ sideQ_base) :=
          clauseAddZ_isNonTaut (chainCNF_isNonTaut hk hm (by omega) false sideQ_base hsideQ_F)
        let conclQ := clauseAddZ (wClause (q + 1) ht)
        let pvQ : Fin (chainNumVars k m n false + 1) :=
          ⟨(wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨q, by omega⟩).1,
            Nat.lt_succ_of_lt (wVarIdx j ⟨q, by omega⟩).2⟩
        have hresQ := exactResolve_liftZ_with_posZ
          (wChainStep_exactResolve (k := k) (m := m) (n := n) j b (q := q) ht (by omega))
        have hntQ := wChain_isNonTaut (k := k) (m := m) (n := n) j b (q + 1) ht (by omega)
        let st : InputStep (chainNumVars k m n false + 1) := ⟨clauseAddZ sideQ_base, pvQ, conclQ⟩
        have hne' : ss' ≠ [] := fun h => by rw [h] at hlen'; cases hlen'
        have hlast_m := conseq_lastIsMerge_append_singleton (clauseAddZ (wClause 1 (by omega))) ss'
          st hne' (hfin' ▸ hresQ.2)
        have hfin_app : ((ss' ++ [st]).getLast?.map InputStep.conclusion).getD
            (clauseAddZ (wClause 1 (by omega))) = conclQ := by
          simp [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        have hv_app : inputStepsValid db (clauseAddZ (wClause 1 (by omega))) (ss' ++ [st]) := by
          refine inputStepsValid_append hv' ?_
          rw [hfin']
          exact inputStepsValid_push_single (hdb _ hsideQ_F) hnt_sQ hresQ.1 hntQ
        exact ⟨ss' ++ [st], hv_app, hlast_m, by simp [hlen'], hfin_app⟩
  have hn3 : n - 3 + 2 < n := by omega
  obtain ⟨ss, hv, hmg, hlen, hfin⟩ := hbuild (n - 3) hn3
  have htop_db : clauseAddZ (wClause 1 (by omega)) ∈ db := by
    apply hdb
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_flatMap.mpr ⟨⟨0, by omega⟩, List.mem_finRange _, ?_⟩⟩)
    cases b <;> simp [wClause, wEqClause]
  have htop_nt : IsNonTaut (clauseAddZ (wClause 1 (by omega))) :=
    wChain_isNonTaut (k := k) (m := m) (n := n) j b 1 (by omega) Nat.one_pos
  have hweq : wClause (n - 3 + 2) hn3 =
      [⟨wVarIdx j ⟨0, by omega⟩, b⟩, ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] := by
    dsimp [wClause]; simp only [show n - 3 + 2 = n - 1 by omega]
  have hlen_eq : ss.length = n - 2 := by omega
  have hfin_eq : (⟨clauseAddZ (wClause 1 (by omega)), ss⟩ :
      InputDeriv (chainNumVars k m n false + 1)).final =
      (ss.getLast?.map InputStep.conclusion).getD (clauseAddZ (wClause 1 (by omega))) := by
    dsimp only [InputDeriv.final]; cases ss.getLast? <;> rfl
  refine ⟨⟨clauseAddZ (wClause 1 (by omega)), ss⟩, ⟨htop_db, htop_nt, hv⟩, hmg, hlen_eq, ?_⟩
  rw [hfin_eq, hfin]; exact congrArg clauseAddZ hweq

private theorem xGuardElimBlocks {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (r : Fin (m * k)) (db : List (Clause (chainNumVars k m n false + 1)))
    (hF : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db)
    (hW : ∀ (j : Fin k) (b : Bool),
      clauseAddZ ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
        ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (chainNumVars k m n false)) ∈ db) :
    ∃ ι1 ι2 ι3 : InputDeriv (chainNumVars k m n false + 1),
      AllMergeValid db [ι1, ι2, ι3] ∧
      ι1.len = 1 ∧ ι2.len = 1 ∧ ι3.len = 1 ∧
      ι3.final = clauseAddZ (aXStepLits k m n false r) := by
  let j : Fin k := ⟨r.1 % k, Nat.mod_lt _ hk⟩
  let w0 : Fin (chainNumVars k m n false) := wVarIdx j ⟨0, by omega⟩
  let wn1 : Fin (chainNumVars k m n false) := wVarIdx j ⟨n - 1, by omega⟩
  let w0' : Fin (chainNumVars k m n false + 1) := ⟨w0.1, Nat.lt_succ_of_lt w0.2⟩
  let wn1' : Fin (chainNumVars k m n false + 1) := ⟨wn1.1, Nat.lt_succ_of_lt wn1.2⟩
  have hw_inj : ∀ {a₁ a₂ : Fin n},
      @wVarIdx k m n false j a₁ = wVarIdx j a₂ → a₁ = a₂ := fun {a₁ a₂} heq => by
    have hv := congrArg Fin.val heq; dsimp only [wVarIdx] at hv
    exact Fin.ext (by omega)
  have hw0_ne_wn1 : w0 ≠ wn1 := fun h => by
    have := congrArg Fin.val (hw_inj h); dsimp at this; omega
  have hw_ne_ax : ∀ (lt : Lit (chainNumVars k m n false)), lt ∈ aXStepLits k m n false r →
      lt.var ≠ w0 ∧ lt.var ≠ wn1 := fun lt hlt => by
    have hm0 : 0 ≤ (r.1 % k) * n := Nat.zero_le _
    have hx_lt : r.1 < m * k := r.2
    have hxc : xVarCount k m false = m * k - 1 := by unfold xVarCount; simp
    unfold aXStepLits at hlt
    rcases List.mem_append.mp hlt with h1 | h2
    · split_ifs at h1 with hp
      · simp only [List.mem_singleton] at h1; rw [h1]
        constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
          dsimp [xVarIdx, w0, wn1, wVarIdx] at hv <;> simp only [hxc] at hv <;> omega
      · cases h1
    · split_ifs at h2 with hnx
      · simp only [List.mem_singleton] at h2; rw [h2]
        constructor <;> intro h <;> have hv := congrArg Fin.val h <;>
          dsimp [xVarIdx, w0, wn1, wVarIdx] at hv <;> simp only [hxc] at hv <;> omega
      · cases h2
  have hax_nt : IsNonTaut (aXStepLits k m n false r) := by
    have hxc := chainCNF_isNonTaut hk hm (by omega) false
      (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r true)
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨r, List.mem_finRange r, by simp⟩)))
    exact fun ⟨lt, h1, h2⟩ => hxc ⟨lt, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  have hnt_guard : ∀ sg : Bool,
      IsNonTaut ([⟨wn1, sg⟩] ++ aXStepLits k m n false r) := fun sg ⟨lt, h1, h2⟩ => by
    simp only [List.mem_append, List.mem_singleton] at h1 h2
    rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
    · cases sg <;> cases congrArg Lit.sign h2
    · exact (hw_ne_ax _ h2).2 rfl
    · have hv := congrArg Lit.var h2; dsimp [litNeg] at hv; exact (hw_ne_ax _ h1).2 hv
    · exact hax_nt ⟨lt, h1, h2⟩
  have hnt_w01 : ∀ (a : Bool), IsNonTaut ([⟨w0, a⟩, ⟨wn1, !a⟩] : Clause (chainNumVars k m n false)) :=
    fun a ⟨lt, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
      · cases a <;> cases congrArg Lit.sign h2
      · have hv := congrArg Lit.var h2; dsimp [litNeg] at hv; exact hw0_ne_wn1 hv
      · have hv := congrArg Lit.var h2; dsimp [litNeg] at hv; exact hw0_ne_wn1 hv.symm
      · cases a <;> cases congrArg Lit.sign h2
  have hres_elim0 : ∀ b : Bool,
      IsExactResolveEither (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk
          (by omega) r b)
        [⟨w0, b⟩, ⟨wn1, !b⟩] w0 ([⟨wn1, !b⟩] ++ aXStepLits k m n false r) := fun b => by
    have hL : ∀ {A B C D : Clause (chainNumVars k m n false)} {p : Fin _},
        IsExactResolve A B p C → (∀ lt ∈ D, lt.var ≠ p) →
        IsExactResolve (A ++ D) B p (C ++ D) := fun {A B C D p} hAB hD => by
      refine ⟨List.mem_append_left _ hAB.1, hAB.2.1, fun lt => ?_⟩
      simp only [List.mem_append]
      constructor
      · rintro (hc | hd)
        · rcases (hAB.2.2 lt).mp hc with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨Or.inl h1, hne⟩
          · exact Or.inr ⟨h2, hne⟩
        · exact Or.inl ⟨Or.inr hd, fun h => hD lt hd (congrArg Lit.var h)⟩
      · rintro (⟨ha | hd, hne⟩ | ⟨hb, hne⟩)
        · exact Or.inl ((hAB.2.2 lt).mpr (Or.inl ⟨ha, hne⟩))
        · exact Or.inr hd
        · exact Or.inl ((hAB.2.2 lt).mpr (Or.inr ⟨hb, hne⟩))
    have hR : ∀ {A B C D : Clause (chainNumVars k m n false)} {p : Fin _},
        IsExactResolve B A p C → (∀ lt ∈ D, lt.var ≠ p) →
        IsExactResolve B (A ++ D) p (C ++ D) := fun {A B C D p} hBA hD => by
      refine ⟨hBA.1, List.mem_append_left _ hBA.2.1, fun lt => ?_⟩
      simp only [List.mem_append]
      constructor
      · rintro (hc | hd)
        · rcases (hBA.2.2 lt).mp hc with ⟨h1, hne⟩ | ⟨h2, hne⟩
          · exact Or.inl ⟨h1, hne⟩
          · exact Or.inr ⟨Or.inl h2, hne⟩
        · exact Or.inr ⟨Or.inr hd, fun h => hD lt hd (congrArg Lit.var h)⟩
      · rintro (⟨hb, hne⟩ | ⟨ha | hd, hne⟩)
        · exact Or.inl ((hBA.2.2 lt).mpr (Or.inl ⟨hb, hne⟩))
        · exact Or.inl ((hBA.2.2 lt).mpr (Or.inr ⟨ha, hne⟩))
        · exact Or.inr hd
    cases b with
    | false =>
        have hstepF :
            IsExactResolve [⟨w0, true⟩, ⟨wn1, true⟩] [⟨w0, false⟩, ⟨wn1, true⟩] w0 [⟨wn1, true⟩] := by
          refine ⟨List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro h; subst h; exact Or.inl ⟨Or.inr rfl, fun h2 => hw0_ne_wn1 (congrArg Lit.var h2).symm⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact rfl
        exact Or.inl (hL hstepF fun lt hlt => (hw_ne_ax lt hlt).1)
    | true =>
        have hstepT :
            IsExactResolve [⟨w0, true⟩, ⟨wn1, false⟩] [⟨w0, false⟩, ⟨wn1, false⟩] w0 [⟨wn1, false⟩] := by
          refine ⟨List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · intro h; subst h; exact Or.inl ⟨Or.inr rfl, fun h2 => hw0_ne_wn1 (congrArg Lit.var h2).symm⟩
          · rintro (⟨rfl | rfl, hne⟩ | ⟨rfl | rfl, hne⟩) <;>
              first | exact absurd rfl hne | exact rfl
        exact Or.inr (hR hstepT fun lt hlt => (hw_ne_ax lt hlt).1)
  have hres_merge :
      IsExactResolveEither ([⟨wn1, false⟩] ++ aXStepLits k m n false r)
        ([⟨wn1, true⟩] ++ aXStepLits k m n false r) wn1 (aXStepLits k m n false r) := by
    refine Or.inr ⟨List.mem_cons_self, List.mem_cons_self, fun lt => ?_⟩
    simp only [List.cons_append, List.mem_cons]
    constructor
    · intro h
      exact Or.inl ⟨Or.inr h, fun heq => (hw_ne_ax lt h).2 (congrArg Lit.var heq)⟩
    · rintro (⟨rfl | h, hne⟩ | ⟨rfl | h, hne⟩) <;> first | exact absurd rfl hne | exact h
  have hr1 := exactResolve_liftZ_with_posZ (hres_elim0 true)
  have hr2 := exactResolve_liftZ_with_posZ (hres_elim0 false)
  have hr3 := exactResolve_liftZ_with_posZ hres_merge
  let cT := clauseAddZ (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r true)
  let cF := clauseAddZ (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r false)
  let sT := clauseAddZ ([⟨w0, true⟩, ⟨wn1, false⟩] : Clause (chainNumVars k m n false))
  let sF := clauseAddZ ([⟨w0, false⟩, ⟨wn1, true⟩] : Clause (chainNumVars k m n false))
  let outT := clauseAddZ ([⟨wn1, false⟩] ++ aXStepLits k m n false r)
  let outF := clauseAddZ ([⟨wn1, true⟩] ++ aXStepLits k m n false r)
  let outFin := clauseAddZ (aXStepLits k m n false r)
  let ι1 : InputDeriv (chainNumVars k m n false + 1) := ⟨cT, [⟨sT, w0', outT⟩]⟩
  let ι2 : InputDeriv (chainNumVars k m n false + 1) := ⟨cF, [⟨sF, w0', outF⟩]⟩
  let ι3 : InputDeriv (chainNumVars k m n false + 1) := ⟨outT, [⟨outF, wn1', outFin⟩]⟩
  have hmem_cT : cT ∈ db := hF _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, by simp⟩)))
  have hmem_cF : cF ∈ db := hF _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨r, List.mem_finRange r, by simp⟩)))
  have hnt_cT : IsNonTaut cT := clauseAddZ_isNonTaut (chainCNF_isNonTaut hk hm (by omega) false _
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r, List.mem_finRange r, by simp⟩))))
  have hnt_cF : IsNonTaut cF := clauseAddZ_isNonTaut (chainCNF_isNonTaut hk hm (by omega) false _
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r, List.mem_finRange r, by simp⟩))))
  have hval1 : ι1.ValidFrom db :=
    ⟨hmem_cT, hnt_cT, inputStepsValid_push_single (hW j true)
      (clauseAddZ_isNonTaut (hnt_w01 true)) hr1.1 (clauseAddZ_isNonTaut (hnt_guard false))⟩
  have hval2 : ι2.ValidFrom (db ++ [ι1.final]) :=
    ⟨List.mem_append_left _ hmem_cF, hnt_cF,
      inputStepsValid_push_single (List.mem_append_left _ (hW j false))
        (clauseAddZ_isNonTaut (hnt_w01 false)) hr2.1 (clauseAddZ_isNonTaut (hnt_guard true))⟩
  have hval3 : ι3.ValidFrom ((db ++ [ι1.final]) ++ [ι2.final]) :=
    ⟨List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self),
      clauseAddZ_isNonTaut (hnt_guard false),
      inputStepsValid_push_single (List.mem_append_right _ List.mem_cons_self)
        (clauseAddZ_isNonTaut (hnt_guard true)) hr3.1 (clauseAddZ_isNonTaut hax_nt)⟩
  exact ⟨ι1, ι2, ι3, ⟨hval1, hr1.2, hval2, hr2.2, hval3, hr3.2, trivial⟩, rfl, rfl, rfl, rfl⟩

private theorem xChainBlock_exists {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (hk2 : 2 ≤ m * k) (db : List (Clause (chainNumVars k m n false + 1)))
    (hX : ∀ r : Fin (m * k), clauseAddZ (aXStepLits k m n false r) ∈ db) :
    ∃ ι : InputDeriv (chainNumVars k m n false + 1),
      ι.ValidFrom db ∧ ι.LastIsMerge ∧ ι.len = m * k - 1 ∧
      ι.final = [⟨zVar, true⟩] := by
  let xSuffix (t : Nat) (ht : t < m * k) : Clause (chainNumVars k m n false) :=
    if hnx : t < xVarCount k m false then [⟨xVarIdx t hnx, true⟩] else []
  have hx0_eq : aXStepLits k m n false ⟨0, by omega⟩ = xSuffix 0 (by omega) := by
    unfold aXStepLits xSuffix; simp
  have hnt_ax : ∀ r : Fin (m * k), IsNonTaut (clauseAddZ (aXStepLits k m n false r)) := fun r => by
    have hxc := chainCNF_isNonTaut hk hm (by omega) false
      (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r true)
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨r, List.mem_finRange r, by simp⟩)))
    exact clauseAddZ_isNonTaut fun ⟨lt, h1, h2⟩ =>
      hxc ⟨lt, List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  have hx_step : ∀ (t : Nat) (ht : t + 1 < m * k),
      let r1 : Fin (m * k) := ⟨t + 1, ht⟩
      IsExactResolve (xSuffix t (by omega)) (aXStepLits k m n false r1)
        (xVarIdx t (by unfold xVarCount; simp; omega)) (xSuffix (t + 1) ht) := by
    intro t ht r1
    have hxt : t < xVarCount k m false := by unfold xVarCount; simp; omega
    dsimp only [r1]
    simp only [xSuffix, hxt, ↓reduceDIte, aXStepLits, Nat.succ_pos, Nat.add_sub_cancel]
    by_cases hnx : t + 1 < xVarCount k m false
    · have hne_t : (⟨xVarIdx (t + 1) hnx, true⟩ : Lit (chainNumVars k m n false)) ≠
          ⟨xVarIdx t hxt, false⟩ := fun h => by
        have hv := congrArg Fin.val (congrArg Lit.var h); dsimp [xVarIdx] at hv; omega
      simp only [hnx, ↓reduceDIte, List.cons_append, List.nil_append]
      refine ⟨List.mem_singleton.mpr rfl, List.mem_cons_self, fun lt => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h; subst h; exact Or.inr ⟨Or.inr rfl, hne_t⟩
      · rintro (⟨h1, hne⟩ | ⟨h1 | h1, hne⟩)
        · exact absurd h1 hne
        · exact absurd h1 hne
        · exact h1
    · simp only [hnx, ↓reduceDIte, List.append_nil]
      refine ⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl, fun lt => ?_⟩
      simp only [List.mem_singleton, List.not_mem_nil, false_iff]
      rintro (⟨h1, hne⟩ | ⟨h1, hne⟩) <;> exact absurd h1 hne
  have hbuild : ∀ t (ht : t + 1 < m * k),
      ∃ ss : List (InputStep (chainNumVars k m n false + 1)),
        inputStepsValid db (clauseAddZ (xSuffix 0 (by omega))) ss ∧
        inputStepsLastIsMerge (clauseAddZ (xSuffix 0 (by omega))) ss ∧
        ss.length = t + 1 ∧
        (ss.getLast?.map InputStep.conclusion).getD (clauseAddZ (xSuffix 0 (by omega))) =
          clauseAddZ (xSuffix (t + 1) ht) := by
    intro t
    induction t with
    | zero =>
        intro ht
        let r1 : Fin (m * k) := ⟨1, ht⟩
        let side1 := clauseAddZ (aXStepLits k m n false r1)
        let pv1 : Fin (chainNumVars k m n false + 1) :=
          ⟨(xVarIdx (k := k) (m := m) (n := n) (hasTail := false) 0
            (by unfold xVarCount; simp; omega)).1,
            Nat.lt_succ_of_lt (xVarIdx 0 (by unfold xVarCount; simp; omega)).2⟩
        let concl1 := clauseAddZ (xSuffix 1 ht)
        have hres1 := exactResolve_liftZ_with_posZ (Or.inl (hx_step 0 ht))
        have hnt1 : IsNonTaut concl1 := clauseAddZ_isNonTaut (by
          dsimp [xSuffix]; split_ifs <;> intro ⟨lt, h1, h2⟩ <;>
          · simp at h1 h2; try (subst h1; cases h2))
        exact ⟨[⟨side1, pv1, concl1⟩],
          inputStepsValid_push_single (hX r1) (hnt_ax r1) hres1.1 hnt1, hres1.2, rfl, rfl⟩
    | succ t' ih =>
        intro ht
        obtain ⟨ss', hv', _, hlen', hfin'⟩ := ih (by omega)
        let rN : Fin (m * k) := ⟨t' + 2, ht⟩
        let sideN := clauseAddZ (aXStepLits k m n false rN)
        let pvN : Fin (chainNumVars k m n false + 1) :=
          ⟨(xVarIdx (k := k) (m := m) (n := n) (hasTail := false) (t' + 1)
            (by unfold xVarCount; simp; omega)).1,
            Nat.lt_succ_of_lt (xVarIdx (t' + 1) (by unfold xVarCount; simp; omega)).2⟩
        let conclN := clauseAddZ (xSuffix (t' + 2) ht)
        have hresN := exactResolve_liftZ_with_posZ (Or.inl (hx_step (t' + 1) ht))
        have hntN : IsNonTaut conclN := clauseAddZ_isNonTaut (by
          dsimp [xSuffix]; split_ifs <;> intro ⟨lt, h1, h2⟩ <;>
          · simp at h1 h2; try (subst h1; cases h2))
        let st : InputStep (chainNumVars k m n false + 1) := ⟨sideN, pvN, conclN⟩
        have hne' : ss' ≠ [] := fun h => by rw [h] at hlen'; cases hlen'
        have hlast_m := conseq_lastIsMerge_append_singleton (clauseAddZ (xSuffix 0 (by omega))) ss'
          st hne' (hfin' ▸ hresN.2)
        have hv_app : inputStepsValid db (clauseAddZ (xSuffix 0 (by omega))) (ss' ++ [st]) := by
          refine inputStepsValid_append hv' ?_
          rw [hfin']
          exact inputStepsValid_push_single (hX rN) (hnt_ax rN) hresN.1 hntN
        have hfin_app : ((ss' ++ [st]).getLast?.map InputStep.conclusion).getD
            (clauseAddZ (xSuffix 0 (by omega))) = conclN := by
          simp [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
        exact ⟨ss' ++ [st], hv_app, hlast_m, by simp [hlen'], hfin_app⟩
  have hmkt : m * k - 2 + 1 < m * k := by omega
  obtain ⟨ss, hv, hmg, hlen, hfin⟩ := hbuild (m * k - 2) hmkt
  have htop_db : clauseAddZ (xSuffix 0 (by omega)) ∈ db := by
    rw [← hx0_eq]; exact hX ⟨0, by omega⟩
  have htop_nt : IsNonTaut (clauseAddZ (xSuffix 0 (by omega))) := clauseAddZ_isNonTaut (by
    dsimp [xSuffix]; split_ifs <;> intro ⟨lt, h1, h2⟩ <;>
    · simp at h1 h2; try (subst h1; cases h2))
  have hlen_eq : m * k - 2 + 1 = m * k - 1 := by omega
  have hfin_nil : xSuffix (m * k - 2 + 1) hmkt = [] := by
    dsimp [xSuffix]; unfold xVarCount; simp [show ¬ (m * k - 2 + 1 < m * k - 1) by omega]
  have hfin_eq : (⟨clauseAddZ (xSuffix 0 (by omega)), ss⟩ :
      InputDeriv (chainNumVars k m n false + 1)).final =
      (ss.getLast?.map InputStep.conclusion).getD (clauseAddZ (xSuffix 0 (by omega))) := by
    dsimp only [InputDeriv.final]; cases ss.getLast? <;> rfl
  refine ⟨⟨clauseAddZ (xSuffix 0 (by omega)), ss⟩, ⟨htop_db, htop_nt, hv⟩, hmg,
    hlen.trans hlen_eq, ?_⟩
  rw [hfin_eq, hfin, hfin_nil]; rfl

/-- Builds the `AllMergeValid` chain `(W-chains ++ X-guard eliminations ++ [X-chain])` plus final
`[+z] + [¬z] ⊢ []` step whenever `clauseAddZ c ∈ db` (`c ∈ FormulaF`) and `[¬z] ∈ db`. -/
theorem rml_from_formulaFOrZAndNegZ_db {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (hk2 : 2 ≤ m * k) (db : List (Clause (chainNumVars k m n false + 1)))
    (hF : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db)
    (hzNeg : ([⟨zVar, false⟩] : Clause (chainNumVars k m n false + 1)) ∈ db) :
    ∃ bs : List (InputDeriv (chainNumVars k m n false + 1)),
      ∃ hne : bs ≠ [],
        inputStructBlocksValid RMLAdmissible db bs ∧
        (bs.getLast hne).final = [] ∧
        (bs.map InputDeriv.len).sum = 2 * k * (n - 2) + 4 * m * k := by
  have hW_acc : ∀ (js : List (Fin k)) (db0 : List (Clause (chainNumVars k m n false + 1))),
      (∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db0) →
      ∃ bsW : List (InputDeriv (chainNumVars k m n false + 1)),
        AllMergeValid db0 bsW ∧
        (bsW.map InputDeriv.len).sum = 2 * js.length * (n - 2) ∧
        ∀ j ∈ js, ∀ b : Bool,
          clauseAddZ ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
            ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (chainNumVars k m n false)) ∈
            execBlocksDB db0 bsW := by
    intro js
    induction js with
    | nil =>
        intro db0 _
        exact ⟨[], trivial, by simp, fun j hj => by cases hj⟩
    | cons j js ih =>
        intro db0 hF0
        obtain ⟨ιT, hvT, hmT, hlT, hfT⟩ := wChainBlock_exists hk hm hn j true db0 hF0
        have hF1 : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db0 ++ [ιT.final] :=
          fun c hc => List.mem_append_left _ (hF0 c hc)
        obtain ⟨ιF, hvF, hmF, hlF, hfF⟩ := wChainBlock_exists hk hm hn j false (db0 ++ [ιT.final]) hF1
        let db2 := (db0 ++ [ιT.final]) ++ [ιF.final]
        have hF2 : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db2 :=
          fun c hc => List.mem_append_left _ (hF1 c hc)
        obtain ⟨bs, hbs_v, hbs_len, hbs_mem⟩ := ih db2 hF2
        refine ⟨ιT :: ιF :: bs, ⟨hvT, hmT, hvF, hmF, hbs_v⟩, ?_, fun j' hj' b => ?_⟩
        · simp only [List.map_cons, List.sum_cons, List.length_cons, hlT, hlF, hbs_len]
          have h1 : 2 * (js.length + 1) * (n - 2) = 2 * js.length * (n - 2) + (n - 2) + (n - 2) := by
            rw [Nat.mul_add 2 js.length 1, Nat.mul_one, Nat.add_mul]; omega
          omega
        · rcases List.mem_cons.mp hj' with rfl | hj''
          · cases b
            · exact mem_execBlocksDB_of_mem bs (by
                have hmemF : ιF.final ∈ db2 := List.mem_append_right _ List.mem_cons_self
                rwa [hfF] at hmemF)
            · exact mem_execBlocksDB_of_mem bs (by
                have hmemT : ιT.final ∈ db2 := List.mem_append_left _
                  (List.mem_append_right _ List.mem_cons_self)
                rwa [hfT] at hmemT)
          · exact hbs_mem j' hj'' b
  obtain ⟨bsW, hbsW_v, hbsW_len, hbsW_mem⟩ := hW_acc (List.finRange k) db hF
  let dbW := execBlocksDB db bsW
  have hF_W : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ dbW :=
    fun c hc => mem_execBlocksDB_of_mem bsW (hF c hc)
  have hW_all : ∀ (j : Fin k) (b : Bool),
      clauseAddZ ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
        ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (chainNumVars k m n false)) ∈ dbW :=
    fun j b => hbsW_mem j (List.mem_finRange j) b
  have hX_acc : ∀ (rs : List (Fin (m * k))) (db0 : List (Clause (chainNumVars k m n false + 1))),
      (∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db0) →
      (∀ (j : Fin k) (b : Bool),
        clauseAddZ ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
          ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (chainNumVars k m n false)) ∈ db0) →
      ∃ bsG : List (InputDeriv (chainNumVars k m n false + 1)),
        AllMergeValid db0 bsG ∧
        (bsG.map InputDeriv.len).sum = 3 * rs.length ∧
        ∀ r ∈ rs, clauseAddZ (aXStepLits k m n false r) ∈ execBlocksDB db0 bsG := by
    intro rs
    induction rs with
    | nil =>
        intro db0 _ _
        exact ⟨[], trivial, rfl, fun r hr => by cases hr⟩
    | cons r rs ih =>
        intro db0 hF0 hW0
        obtain ⟨ι1, ι2, ι3, hvs, hl1, hl2, hl3, hf3⟩ := xGuardElimBlocks hk hm hn r db0 hF0 hW0
        let db3 := execBlocksDB db0 [ι1, ι2, ι3]
        have hF3 : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ db3 :=
          fun c hc => mem_execBlocksDB_of_mem [ι1, ι2, ι3] (hF0 c hc)
        have hW3 : ∀ (j : Fin k) (b : Bool),
            clauseAddZ ([⟨wVarIdx (k := k) (m := m) (n := n) (hasTail := false) j ⟨0, by omega⟩, b⟩,
              ⟨wVarIdx j ⟨n - 1, by omega⟩, !b⟩] : Clause (chainNumVars k m n false)) ∈ db3 :=
          fun j b => mem_execBlocksDB_of_mem [ι1, ι2, ι3] (hW0 j b)
        obtain ⟨bs, hbs_v, hbs_len, hbs_mem⟩ := ih db3 hF3 hW3
        refine ⟨[ι1, ι2, ι3] ++ bs, allMergeValid_append [ι1, ι2, ι3] bs hvs hbs_v, ?_, fun r' hr' => ?_⟩
        · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
            List.sum_nil, List.length_cons, hl1, hl2, hl3, hbs_len]
          rw [Nat.mul_add]
          omega
        · rw [execBlocksDB_append [ι1, ι2, ι3] bs db0]
          rcases List.mem_cons.mp hr' with rfl | hr''
          · exact mem_execBlocksDB_of_mem bs (by
              dsimp [db3, execBlocksDB]; rw [hf3]; exact List.mem_append_right _ List.mem_cons_self)
          · exact hbs_mem r' hr''
  obtain ⟨bsG, hbsG_v, hbsG_len, hbsG_mem⟩ := hX_acc (List.finRange (m * k)) dbW hF_W hW_all
  let dbG := execBlocksDB dbW bsG
  have hX_all : ∀ r : Fin (m * k), clauseAddZ (aXStepLits k m n false r) ∈ dbG :=
    fun r => hbsG_mem r (List.mem_finRange r)
  obtain ⟨ιX, hvX, hmX, hlX, hfX⟩ := xChainBlock_exists hk hm hn hk2 dbG hX_all
  let finBlock : InputDeriv (chainNumVars k m n false + 1) :=
    ⟨[⟨zVar, true⟩], [⟨[⟨zVar, false⟩], zVar, []⟩]⟩
  have hfin_v : finBlock.ValidFrom (dbG ++ [ιX.final]) := by
    have hzNeg' : ([⟨zVar, false⟩] : Clause (chainNumVars k m n false + 1)) ∈ dbG ++ [ιX.final] :=
      List.mem_append_left _ (mem_execBlocksDB_of_mem bsG (mem_execBlocksDB_of_mem bsW hzNeg))
    have hnt_z : ∀ sg : Bool, IsNonTaut ([⟨zVar, sg⟩] : Clause (chainNumVars k m n false + 1)) := by
      intro sg ⟨lt, h1, h2⟩
      obtain rfl := List.mem_singleton.mp h1
      have h2' := List.mem_singleton.mp h2
      cases sg <;> cases congrArg Lit.sign h2'
    refine ⟨by rw [hfX]; exact List.mem_append_right _ List.mem_cons_self, hnt_z true,
      inputStepsValid_push_single hzNeg' (hnt_z false) ?_ (fun ⟨_, h1, _⟩ => by cases h1)⟩
    exact Or.inl ⟨List.mem_singleton.mpr rfl, List.mem_singleton.mpr rfl, fun lt => by
      dsimp only [finBlock]
      simp only [List.mem_singleton, List.not_mem_nil, false_iff]
      rintro (⟨rfl, hne⟩ | ⟨rfl, hne⟩) <;> exact absurd rfl hne⟩
  have hpre_v : AllMergeValid db ((bsW ++ bsG) ++ [ιX]) := by
    refine allMergeValid_append (bsW ++ bsG) [ιX] (allMergeValid_append bsW bsG hbsW_v hbsG_v) ?_
    rw [execBlocksDB_append bsW bsG db]
    exact ⟨hvX, hmX, trivial⟩
  have hex2 : execBlocksDB db ((bsW ++ bsG) ++ [ιX]) = dbG ++ [ιX.final] := by
    rw [execBlocksDB_append (bsW ++ bsG) [ιX] db, execBlocksDB_append bsW bsG db]; rfl
  let bsFin := ((bsW ++ bsG) ++ [ιX]) ++ [finBlock]
  have hne_fin : bsFin ≠ [] := fun h => by
    have := List.append_eq_nil_iff.mp h; cases this.2
  have hfin_final : (bsFin.getLast hne_fin).final = [] := by
    dsimp only [bsFin]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨bsFin, hne_fin, allMergeValid_to_rmlBlocksValid _ finBlock hpre_v (hex2 ▸ hfin_v),
    hfin_final, ?_⟩
  dsimp only [bsFin]
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, List.map_nil,
    List.sum_nil, Nat.add_zero]
  rw [hbsW_len, hbsG_len, hlX, List.length_finRange, List.length_finRange]
  have hfin_len : finBlock.len = 1 := rfl
  rw [hfin_len]
  have hmk_ge : 1 ≤ m * k := Nat.mul_pos hm hk
  have h4 : 3 * (m * k) + (m * k - 1) + 1 = 4 * m * k := by
    rw [Nat.mul_assoc 4 m k]
    omega
  omega

/-- Explicit `O(n log n)`-size `RMLRefutation` of `FormulaFOrZAndNegZ k m n` (`2 ≤ m * k`, `3 ≤ n`). -/
theorem rml_formulaFOrZAndNegZ {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (hk2 : 2 ≤ m * k) :
    ∃ π : RMLRefutation (FormulaFOrZAndNegZ k m n hk hm (by omega)),
      π.deriv.size = 2 * k * (n - 2) + 4 * m * k := by
  let G := FormulaFOrZAndNegZ k m n hk hm (by omega)
  have hF : ∀ c ∈ FormulaF k m n hk hm (by omega), clauseAddZ c ∈ G :=
    fun c hc => List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hzNeg : ([⟨zVar, false⟩] : Clause (chainNumVars k m n false + 1)) ∈ G :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨bs, hne, hv, hlast, hlen⟩ := rml_from_formulaFOrZAndNegZ_db hk hm hn hk2 G hF hzNeg
  exact ⟨⟨⟨bs⟩, hne, hv, hlast⟩, hlen⟩

/-- Restriction `z := false` erasing `zVar` (`[VLFK23, Corollary 5.12]`). -/
def zFalseRestrict (N : Nat) : Fin (N + 1) → Sum (Fin N) Bool := fun u =>
  if h : u.1 < N then .inl ⟨u.1, h⟩ else .inr false

private theorem conseq_clauseRestrictBool_eq_some {n n' : Nat}
    {ρ : Fin n → Sum (Fin n') Bool} {c : Clause n} {c' : Clause n'}
    (hnd : c'.Nodup) (hnt : IsNonTaut c')
    (hmap : ((c.map (substLit ρ)).any (fun r => decide (r = .inr true))) = false)
    (hlits : ((c.map (substLit ρ)).filterMap (Sum.elim some (fun _ => none))) = c') :
    clauseRestrictBool ρ c = some c' := by
  have hdedup : ∀ xs : List (Lit n'), xs.Nodup → dedupLits xs = xs := by
    intro xs hx; induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [List.nodup_cons] at hx
        have hmb : memBool x xs = false :=
          Bool.eq_false_iff.mpr fun h => hx.1 ((dagMemBool_eq_true x xs).mp h)
        dsimp only [dedupLits]
        rw [hmb]
        simp only [Bool.false_eq_true, ↓reduceIte, ih hx.2]
  have h1 : (List.map (substLit ρ) c).any
      (fun r => match r with | .inr true => true | _ => false) = false := by
    rw [List.any_eq_false] at hmap ⊢
    intro r hr
    have h := hmap r hr
    cases r with
    | inl _ => simp
    | inr b => cases b <;> simp at h ⊢
  have h2 : ((c.map (substLit ρ)).filterMap
      (fun r => match r with | .inl lt => some lt | _ => none)) = c' := by
    have hfn : ∀ r : Sum (Lit n') Bool,
        (match r with | .inl lt => some lt | _ => none) = Sum.elim some (fun _ => none) r := by
      intro r; cases r <;> rfl
    rw [show (fun r : Sum (Lit n') Bool => match r with | .inl lt => some lt | _ => none) =
      Sum.elim some (fun _ => none) from funext hfn]
    exact hlits
  have hntb : isNonTautBool c' = true := isNonTautBool_iff.mpr hnt
  unfold clauseRestrictBool
  dsimp only
  split_ifs with hsat hnt'
  · have hsat' : (List.map (substLit ρ) c).any
        (fun r => match r with | .inr true => true | _ => false) = true := hsat
    rw [h1] at hsat'; cases hsat'
  · have hded : dedupLits ((c.map (substLit ρ)).filterMap
        (fun r => match r with | .inl lt => some lt | _ => none)) = c' := by
      rw [h2, hdedup c' hnd]
    exact congrArg some hded
  · exfalso
    have hded : dedupLits ((c.map (substLit ρ)).filterMap
        (fun r => match r with | .inl lt => some lt | _ => none)) = c' := by
      rw [h2, hdedup c' hnd]
    have hnt'' : isNonTautBool c' = false := Bool.eq_false_iff.mpr fun ht => hnt' (hded ▸ ht)
    rw [hntb] at hnt''; cases hnt''

private theorem clauseRestrict_zFalse_clauseAddZ {N : Nat} {c : Clause N} (hnt : IsNonTaut c)
    (hnd : c.Nodup) :
    clauseRestrictBool (zFalseRestrict N) (clauseAddZ c) = some c := by
  have hsub : ∀ lt : Lit N, substLit (zFalseRestrict N) (liftLitZ lt) = .inl lt := fun lt => by
    dsimp only [substLit, zFalseRestrict, liftLitZ]
    simp only [lt.var.2, ↓reduceDIte]
  have hzsub : substLit (zFalseRestrict N) ⟨zVar, true⟩ = .inr false := by
    dsimp only [substLit, zFalseRestrict, zVar]
    have hnlt : ¬ (N < N) := Nat.lt_irrefl N
    simp only [hnlt, ↓reduceDIte]
    rfl
  refine conseq_clauseRestrictBool_eq_some hnd hnt ?_ ?_
  · rw [List.any_eq_false]
    intro r hr
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hr
    rcases List.mem_append.mp hlt with hc | hz
    · obtain ⟨l0, _, rfl⟩ := List.mem_map.mp hc
      rw [hsub]; simp
    · obtain rfl := List.mem_singleton.mp hz
      rw [hzsub]; simp
  · unfold clauseAddZ liftClauseZ
    rw [List.map_append, List.filterMap_append, List.map_map]
    have hf1 : (c.map (substLit (zFalseRestrict N) ∘ liftLitZ)).filterMap
        (Sum.elim some (fun _ => none)) = c := by
      clear hnt hnd
      induction c with
      | nil => rfl
      | cons a as ih =>
          rw [List.map_cons, Function.comp_apply, hsub a, List.filterMap_cons, Sum.elim_inl]
          exact congrArg (a :: ·) ih
    have hf2 : (([⟨zVar, true⟩] : Clause (N + 1)).map
        (substLit (zFalseRestrict N))).filterMap (Sum.elim some (fun _ => none)) = [] := by
      simp [hzsub]
    rw [hf1, hf2, List.append_nil]

private theorem formulaF_all_nodup {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n) :
    ∀ c ∈ FormulaF k m n hk hm (by omega), c.Nodup := by
  intro c hc
  unfold FormulaF ChainCNF at hc
  rcases List.mem_append.mp hc with hW | hX
  · unfold chainWClauses at hW
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hW
    obtain ⟨j, _, q, _, rfl | rfl⟩ := hW <;>
    · unfold wEqClause
      rw [List.nodup_cons]
      refine ⟨fun h => ?_, List.nodup_singleton _⟩
      rw [List.mem_singleton] at h
      have hv := congrArg Fin.val (congrArg Lit.var h)
      dsimp only [wVarIdx] at hv; omega
  · unfold chainXClauses xTailClauses at hX
    simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
      List.mem_cons, List.not_mem_nil, or_false] at hX
    obtain ⟨r, _, rfl | rfl⟩ := hX <;>
    · unfold xChainClause aGuardLits aXStepLits
      rw [List.nodup_append]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.nodup_cons]
        refine ⟨fun h => ?_, List.nodup_singleton _⟩
        rw [List.mem_singleton] at h
        have hv := congrArg Fin.val (congrArg Lit.var h)
        dsimp only [wVarIdx] at hv; omega
      · by_cases hp : 0 < r.1 <;> by_cases hx : r.1 < xVarCount k m false
        · simp only [hp, hx, ↓reduceDIte, List.cons_append, List.nil_append, List.nodup_cons,
            List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
          intro h
          have hv := congrArg Fin.val (congrArg Lit.var h)
          dsimp only [xVarIdx] at hv; omega
        · simp only [hp, hx, ↓reduceDIte, List.append_nil, List.nodup_singleton]
        · simp only [hp, hx, ↓reduceDIte, List.nil_append, List.nodup_singleton]
        · simp only [hp, hx, ↓reduceDIte, List.append_nil, List.nodup_nil]
      · intro a ha b hb heq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
        simp only [List.mem_append] at hb
        have hmul_le : 0 ≤ (r.1 % k) * n := Nat.zero_le _
        have hxc : xVarCount k m false = m * k - 1 := by unfold xVarCount; simp
        rcases ha with rfl | rfl <;> rcases hb with hb | hb <;>
          (split_ifs at hb with hcond <;> simp only [List.mem_singleton, List.not_mem_nil] at hb) <;>
          (subst hb; have hv := congrArg Fin.val (congrArg Lit.var heq)
           dsimp only [wVarIdx, xVarIdx] at hv; omega)

/-- Restricting `FormulaFOrZAndNegZ` by `z := false` syntactically yields `FormulaF`. -/
theorem formulaFOrZAndNegZ_zFalse_eq {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n) :
    (FormulaFOrZAndNegZ k m n hk hm (by omega)).filterMap
        (clauseRestrictBool (zFalseRestrict (chainNumVars k m n false))) =
      FormulaF k m n hk hm (by omega) := by
  let N := chainNumVars k m n false
  have hzNone : clauseRestrictBool (zFalseRestrict N) [⟨zVar, false⟩] = none := by
    rw [clauseRestrict_none_iff]; left
    refine ⟨⟨zVar, false⟩, List.mem_singleton.mpr rfl, ?_⟩
    dsimp only [substLit, zFalseRestrict, zVar]
    have hnlt : ¬ (N < N) := Nat.lt_irrefl N
    simp only [hnlt, ↓reduceDIte]; rfl
  unfold FormulaFOrZAndNegZ
  rw [List.filterMap_append, List.filterMap_cons, hzNone, List.filterMap_nil, List.append_nil,
    List.filterMap_map]
  suffices h : ∀ cs : List (Clause N),
      (∀ c ∈ cs, clauseRestrictBool (zFalseRestrict N) (clauseAddZ c) = some c) →
      cs.filterMap (clauseRestrictBool (zFalseRestrict N) ∘ clauseAddZ) = cs from
    h _ fun c hc => clauseRestrict_zFalse_clauseAddZ
      (chainCNF_isNonTaut hk hm (by omega) false c hc) (formulaF_all_nodup hk hm hn c hc)
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rw [List.filterMap_cons, Function.comp_apply, hcs c List.mem_cons_self]
      exact congrArg (c :: ·) (ih fun y hy => hcs y (List.mem_cons_of_mem _ hy))

/-- **`[VLFK23, Corollary 5.12]` (Non-Closure Under Restrictions):**
For every `n ≥ 3`, setting `l = 60 * ceilLog2Exact n`, `G_n = FormulaFOrZAndNegZ l n n` has
`2 * l * (n - 1) + 2 * n * l + 1` clauses over `n * l + l * n` variables, admits an `RMLRefutation`
of size `2 * l * (n - 2) + 4 * n * l` (`O(n log n)`), while restricting `z := false` produces
`FormulaF l n n` where every `RMARefutation` requires `15 * n * (n - 2) * ceilLog2Exact n / 16`
steps (`Ω(n^2 log n)`). -/
theorem corollary_5_12_not_closed_under_restriction (n : Nat) (hn : 3 ≤ n) :
    let l := 60 * ceilLog2Exact n
    let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
    let G := FormulaFOrZAndNegZ l n n hl (by omega) (by omega)
    G.length = 2 * l * (n - 1) + 2 * n * l + 1 ∧
    chainNumVars l n n false + 1 = n * l + l * n ∧
    (∃ π_rml : RMLRefutation G, π_rml.deriv.size = 2 * l * (n - 2) + 4 * n * l) ∧
    (G.filterMap (clauseRestrictBool (zFalseRestrict (chainNumVars l n n false))) =
      FormulaF l n n hl (by omega) (by omega)) ∧
    (∀ π_rma : RMARefutation (FormulaF l n n hl (by omega) (by omega)),
      15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π_rma.deriv.size) := by
  intro l hl G
  have hk2 : 2 ≤ n * l := by
    have hb : 1 ≤ ceilLog2Exact n := one_le_ceilLog2Exact (by omega : 2 ≤ n)
    have hl2 : 60 ≤ l := by dsimp [l]; omega
    calc 2 ≤ 60 := by omega
    _ ≤ l := hl2
    _ = 1 * l := (Nat.one_mul l).symm
    _ ≤ n * l := Nat.mul_le_mul_right l (by omega)
  refine ⟨?_, ?_, rml_formulaFOrZAndNegZ hl (by omega) hn hk2,
    formulaFOrZAndNegZ_zFalse_eq hl (by omega) hn,
    fun π_rma => theorem_5_1_rma_quadratic_lower_bound (by omega) π_rma⟩
  · dsimp only [G, FormulaFOrZAndNegZ]
    rw [List.length_append, List.length_map, List.length_singleton]
    have hfl := chainCNF_length l n n hl (by omega) (by omega) false
    exact congrArg (· + 1) hfl
  · simp [chainNumVars, xVarCount]; omega

/-! ## Section 3: `Corollary 5.11` (Weakening Speedup for `RML` vs `RMA`) -/

private theorem conseq_lit_ext {N : Nat} {a b : Lit N} (hv : a.var = b.var)
    (hs : a.sign = b.sign) : a = b := by
  cases a; cases b; cases hv; cases hs; rfl

private def weakBlockSingleValid {M : Nat} (db : List (Clause M)) (b : RMLWeakBlock M) : Prop :=
  match b.weakFrom? with
  | none => b.deriv.ValidFrom db
  | some c₀ => c₀ ∈ db ∧ ClauseSubset c₀ b.deriv.top ∧ IsNonTaut b.deriv.top ∧
      inputStepsValid db b.deriv.top b.deriv.steps

private def AllWeakMergeValid {M : Nat} : List (Clause M) → List (RMLWeakBlock M) → Prop
  | _, [] => True
  | db, b :: bs =>
      weakBlockSingleValid db b ∧ b.deriv.LastIsMerge ∧
      AllWeakMergeValid (db ++ [b.deriv.final]) bs

private def execWeakBlocksDB {M : Nat} : List (Clause M) → List (RMLWeakBlock M) → List (Clause M)
  | db, [] => db
  | db, b :: bs => execWeakBlocksDB (db ++ [b.deriv.final]) bs

private theorem mem_execWeakBlocksDB_of_mem {M : Nat} {db : List (Clause M)}
    (bs : List (RMLWeakBlock M)) {c : Clause M} (hc : c ∈ db) :
    c ∈ execWeakBlocksDB db bs := by
  induction bs generalizing db with
  | nil => exact hc
  | cons b bs ih => exact ih (List.mem_append_left _ hc)

private theorem execWeakBlocksDB_append {M : Nat} (as bs : List (RMLWeakBlock M))
    (d : List (Clause M)) :
    execWeakBlocksDB d (as ++ bs) = execWeakBlocksDB (execWeakBlocksDB d as) bs := by
  induction as generalizing d with
  | nil => rfl
  | cons a as ih => exact ih (d ++ [a.deriv.final])

private theorem allWeakMergeValid_append {M : Nat} {db : List (Clause M)}
    (as bs : List (RMLWeakBlock M))
    (ha : AllWeakMergeValid db as) (hb : AllWeakMergeValid (execWeakBlocksDB db as) bs) :
    AllWeakMergeValid db (as ++ bs) := by
  induction as generalizing db with
  | nil => exact hb
  | cons a as ih => exact ⟨ha.1, ha.2.1, ih ha.2.2 hb⟩

private theorem allWeakMergeValid_to_rmlWeakBlocksValid {M : Nat} :
    ∀ (db : List (Clause M)) (as bs : List (RMLWeakBlock M)) (_ : bs ≠ []),
      AllWeakMergeValid db as → rmlWeakBlocksValid (execWeakBlocksDB db as) bs →
      rmlWeakBlocksValid db (as ++ bs)
  | _, [], [], hne, _, _ => absurd rfl hne
  | _, [], b :: bs, _, _, hb => by
      cases bs <;> exact hb
  | db, a :: as, bs, hne, ha, hb => by
      have ih := allWeakMergeValid_to_rmlWeakBlocksValid (db ++ [a.deriv.final]) as bs hne
        ha.2.2 hb
      cases hne_tail : as ++ bs with
      | nil => exact absurd hne_tail (List.append_ne_nil_of_right_ne_nil _ hne)
      | cons x xs =>
          rw [List.cons_append, hne_tail]
          exact ⟨ha.1, ha.2.1, hne_tail ▸ ih⟩

private theorem rmlBlocksValid_to_weak {M : Nat} :
    ∀ (db : List (Clause M)) (bs : List (InputDeriv M)),
      inputStructBlocksValid RMLAdmissible db bs →
      rmlWeakBlocksValid db (bs.map fun ι => ⟨none, ι⟩)
  | _, [], _ => trivial
  | _db, [_ι], h => h
  | _db, _ι :: ι' :: rest, h => ⟨h.1, h.2.1, rmlBlocksValid_to_weak _ (ι' :: rest) h.2.2⟩

private def weakLiftBlock {N : Nat} (c side : Clause N) (pv : Fin N) (sgn : Bool) :
    RMLWeakBlock (N + 1) :=
  let extra : Lit (N + 1) := liftLitZ ⟨pv, sgn⟩
  let top : Clause (N + 1) := clauseAddZ c ++ [extra]
  let pv' : Fin (N + 1) := ⟨pv.1, Nat.lt_succ_of_lt pv.2⟩
  ⟨some (liftClauseZ c), ⟨top, [⟨liftClauseZ side, pv', clauseAddZ c⟩]⟩⟩

private theorem weakLiftBlock_valid {N : Nat} (db : List (Clause (N + 1)))
    {c side : Clause N} {pv : Fin N} {sgn : Bool} {hm_l : Lit N}
    (hc_mem : liftClauseZ c ∈ db) (hc_nt : IsNonTaut c)
    (hs_mem : liftClauseZ side ∈ db) (hs_nt : IsNonTaut side)
    (hpv_nc : ∀ b : Bool, (⟨pv, b⟩ : Lit N) ∉ c)
    (hm_in_c : hm_l ∈ c) (hm_ne_pv : hm_l.var ≠ pv)
    (hside_eq : side = [⟨pv, !sgn⟩, hm_l] ∨ side = [hm_l, ⟨pv, !sgn⟩]) :
    weakBlockSingleValid db (weakLiftBlock c side pv sgn) ∧
    (weakLiftBlock c side pv sgn).deriv.LastIsMerge := by
  let extra : Lit (N + 1) := liftLitZ ⟨pv, sgn⟩
  let top : Clause (N + 1) := clauseAddZ c ++ [extra]
  let pv' : Fin (N + 1) := ⟨pv.1, Nat.lt_succ_of_lt pv.2⟩
  have hlift_not_add : ∀ sg : Bool, liftLitZ ⟨pv, sg⟩ ∉ clauseAddZ c := by
    intro sg hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · obtain ⟨l0, hl0, heq⟩ := List.mem_map.mp h1
      rw [liftLitZ_inj heq] at hl0
      exact hpv_nc sg hl0
    · rw [List.mem_singleton] at h2
      have hv := congrArg Fin.val (congrArg Lit.var h2)
      dsimp only [liftLitZ, zVar] at hv
      omega
  have hnt_add : IsNonTaut (clauseAddZ c) := clauseAddZ_isNonTaut hc_nt
  have hnt_top : IsNonTaut top := by
    intro ⟨lt, h1, h2⟩
    rcases List.mem_append.mp h1 with h1a | h1b <;>
      rcases List.mem_append.mp h2 with h2a | h2b
    · exact hnt_add ⟨lt, h1a, h2a⟩
    · rw [List.mem_singleton] at h2b
      have hlt_eq : lt = liftLitZ ⟨pv, !sgn⟩ := by
        cases lt with | mk v s =>
        have h2v : v = pv' := congrArg Lit.var h2b
        have h2s := congrArg Lit.sign h2b
        dsimp only [litNeg, liftLitZ, pv'] at h2v h2s ⊢
        have hs_eq : s = !sgn := by
          dsimp only [extra, litNeg, liftLitZ, pv'] at h2s
          cases s <;> cases sgn <;> simp at h2s ⊢
        exact conseq_lit_ext h2v hs_eq
      rw [hlt_eq] at h1a
      exact hlift_not_add (!sgn) h1a
    · rw [List.mem_singleton] at h1b
      rw [h1b] at h2a
      exact hlift_not_add (!sgn) h2a
    · rw [List.mem_singleton] at h1b h2b
      rw [h1b] at h2b
      have h2s := congrArg Lit.sign h2b
      cases sgn <;> cases h2s
  have hnt_side : IsNonTaut (liftClauseZ side) := by
    intro ⟨lt, h1, h2⟩
    obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp h1
    obtain ⟨l2, hl2, heq⟩ := List.mem_map.mp h2
    have hneg : l2 = litNeg l1 := liftLitZ_inj (by simpa [litNeg, liftLitZ] using heq)
    exact hs_nt ⟨l1, hl1, hneg ▸ hl2⟩
  have hiff_res : ∀ lt : Lit (N + 1), lt ∈ clauseAddZ c ↔
      (lt ∈ top ∧ lt ≠ liftLitZ ⟨pv, sgn⟩) ∨
      (lt ∈ liftClauseZ side ∧ lt ≠ liftLitZ ⟨pv, !sgn⟩) := by
    intro lt
    constructor
    · intro hlt
      exact Or.inl ⟨List.mem_append_left _ hlt, fun heq => hlift_not_add sgn (heq ▸ hlt)⟩
    · rintro (⟨ht, hne⟩ | ⟨hs, hne⟩)
      · rcases List.mem_append.mp ht with ha | hb
        · exact ha
        · rw [List.mem_singleton] at hb; exact absurd hb hne
      · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hs
        have hl0_eq : l0 = hm_l := by
          rcases hside_eq with hside | hside <;> rw [hside] at hl0 <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl0 <;>
            rcases hl0 with h | h
          · exact absurd (congrArg liftLitZ h) hne
          · exact h
          · exact h
          · exact absurd (congrArg liftLitZ h) hne
        rw [hl0_eq]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨hm_l, hm_in_c, rfl⟩)
  have htop_extra : extra ∈ top := List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have hside_pv : liftLitZ ⟨pv, !sgn⟩ ∈ liftClauseZ side := by
    refine List.mem_map.mpr ⟨⟨pv, !sgn⟩, ?_, rfl⟩
    rcases hside_eq with hside | hside <;> rw [hside]
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hres_e : IsExactResolveEither top (liftClauseZ side) pv' (clauseAddZ c) := by
    cases hsgn : sgn
    · refine Or.inr ⟨?_, ?_, fun lt => ?_⟩
      · rw [hsgn] at hside_pv; exact hside_pv
      · dsimp only [extra] at htop_extra; rw [hsgn] at htop_extra; exact htop_extra
      · have h := hiff_res lt; rw [hsgn] at h; rw [or_comm]; exact h
    · refine Or.inl ⟨?_, ?_, fun lt => ?_⟩
      · dsimp only [extra] at htop_extra; rw [hsgn] at htop_extra; exact htop_extra
      · rw [hsgn] at hside_pv; exact hside_pv
      · have h := hiff_res lt; rw [hsgn] at h; exact h
  have hmerge : IsMergePremises top (liftClauseZ side) pv' := by
    refine ⟨liftLitZ hm_l, List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨hm_l, hm_in_c, rfl⟩)), List.mem_map.mpr ⟨hm_l, ?_, rfl⟩,
      fun h => hm_ne_pv (Fin.ext (by
        have hv := congrArg Fin.val (congrArg Lit.var h)
        dsimp only [liftLitZ, pv'] at hv; exact hv)),
      fun h => hm_ne_pv (Fin.ext (by
        have hv := congrArg Fin.val (congrArg Lit.var h)
        dsimp only [liftLitZ, pv'] at hv; exact hv))⟩
    rcases hside_eq with hside | hside <;> rw [hside]
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
  have hsub : ClauseSubset (liftClauseZ c) top := fun lt hlt =>
    List.mem_append_left _ (List.mem_append_left _ hlt)
  refine ⟨⟨hc_mem, hsub, hnt_top, hs_mem, hnt_side, hres_e, hnt_add, trivial⟩, hmerge⟩

private theorem wVarIdx_inj_conseq {k m n : Nat} {hasTail : Bool} {j₁ j₂ : Fin k} {q₁ q₂ : Fin n}
    (h : @wVarIdx k m n hasTail j₁ q₁ = wVarIdx j₂ q₂) : j₁ = j₂ ∧ q₁ = q₂ := by
  have hv := congrArg Fin.val h
  dsimp only [wVarIdx] at hv
  have hmod : j₁.1 * n + q₁.1 = j₂.1 * n + q₂.1 := by omega
  have h1 := congrArg (· / n) hmod
  have h2 := congrArg (· % n) hmod
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) q₁.2
  rw [Nat.add_comm (j₁.1 * n) q₁.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q₁.2,
    Nat.add_comm (j₂.1 * n) q₂.1, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q₂.2,
    Nat.zero_add, Nat.zero_add] at h1
  rw [Nat.add_comm (j₁.1 * n) q₁.1, Nat.add_comm (j₂.1 * n) q₂.1,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₁.2,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt q₂.2] at h2
  exact ⟨Fin.ext h1, Fin.ext h2⟩

private theorem list_sum_map_append {α : Type} (f : α → Nat) (xs ys : List α) :
    ((xs ++ ys).map f).sum = (xs.map f).sum + (ys.map f).sum := by
  rw [List.map_append, List.sum_append]

private theorem conseq_countP_map {α β : Type} (p : β → Bool) (f : α → β) (xs : List α) :
    (xs.map f).countP p = xs.countP (fun x => p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.map_cons, List.countP_cons, ih]

/-- Explicit `O(k * n + m * k)` `RMLWeakRefutation` of `FormulaFAndNegZ`: first weaken each
lifted clause `c ∈ FormulaF` to `clauseAddZ c` in 1 merge step (`2 * |FormulaF|` size), then
reuse `rml_from_formulaFOrZAndNegZ_db` to derive `[]`. -/
theorem rmlWeak_formulaFAndNegZ {k m n : Nat} (hk : 0 < k) (hm : 0 < m) (hn : 3 ≤ n)
    (hk2 : 2 ≤ m * k) :
    ∃ π : RMLWeakRefutation (FormulaFAndNegZ k m n hk hm (by omega)),
      π.size ≤ 6 * k * n + 8 * m * k := by
  let N := chainNumVars k m n false
  let F := FormulaF k m n hk hm (by omega)
  let cnf := FormulaFAndNegZ k m n hk hm (by omega)
  have hF_in : ∀ c ∈ F, liftClauseZ c ∈ cnf := fun c hc =>
    List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have hzNeg_in : ([⟨zVar, false⟩] : Clause (N + 1)) ∈ cnf :=
    List.mem_append_right _ List.mem_cons_self
  let wBlock (j : Fin k) (q : Fin (n - 1)) (b : Bool) : RMLWeakBlock (N + 1) :=
    let c := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j q.1 (by omega) b
    if hq2 : q.1 + 1 < n - 1 then
      let side := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j (q.1 + 1)
        (by omega) (!b)
      weakLiftBlock c side (wVarIdx j ⟨q.1 + 2, by omega⟩) (!b)
    else
      let side := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j (n - 3)
        (by omega) (!b)
      weakLiftBlock c side (wVarIdx j ⟨n - 3, by omega⟩) b
  have hwBlock_mem_F : ∀ (j : Fin k) (q : Fin (n - 1)) (b : Bool),
      wEqClause (k := k) (m := m) (n := n) (hasTail := false) j q.1 (by omega) b ∈ F := by
    intro j q b
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
      List.mem_flatMap.mpr ⟨q, List.mem_finRange q, ?_⟩⟩)
    cases b <;> simp
  have hwBlock_spec : ∀ (j : Fin k) (q : Fin (n - 1)) (b : Bool) (db0 : List (Clause (N + 1))),
      (∀ c ∈ F, liftClauseZ c ∈ db0) →
      weakBlockSingleValid db0 (wBlock j q b) ∧
      (wBlock j q b).deriv.LastIsMerge ∧
      (wBlock j q b).deriv.len + (if (wBlock j q b).weakFrom?.isSome then 1 else 0) = 2 ∧
      (wBlock j q b).deriv.final =
        clauseAddZ (wEqClause (k := k) (m := m) (n := n) (hasTail := false) j q.1 (by omega) b) := by
    intro j q b db0 hdb0
    dsimp only [wBlock]
    let c := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j q.1 (by omega) b
    have hc_F : c ∈ F := hwBlock_mem_F j q b
    have hc_nt : IsNonTaut c := chainCNF_isNonTaut hk hm (by omega) false c hc_F
    by_cases hq2 : q.1 + 1 < n - 1
    · simp only [hq2, ↓reduceDIte]
      let side := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j (q.1 + 1)
        (by omega) (!b)
      have hs_F : side ∈ F := hwBlock_mem_F j ⟨q.1 + 1, hq2⟩ (!b)
      have hs_nt : IsNonTaut side := chainCNF_isNonTaut hk hm (by omega) false side hs_F
      have hpv_nc : ∀ s : Bool, (⟨wVarIdx j ⟨q.1 + 2, by omega⟩, s⟩ : Lit N) ∉ c := by
        intro s hmem
        simp only [c, wEqClause, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h <;>
          (have hq := congrArg Fin.val (wVarIdx_inj_conseq (congrArg Lit.var h)).2
           dsimp at hq; omega)
      have hv := weakLiftBlock_valid db0 (hdb0 _ hc_F) hc_nt (hdb0 _ hs_F) hs_nt hpv_nc
        (List.mem_cons_of_mem _ List.mem_cons_self)
        (fun h => by
          have hq := congrArg Fin.val (wVarIdx_inj_conseq h).2; dsimp at hq; omega)
        (Or.inr rfl)
      exact ⟨hv.1, hv.2, by cases b <;> rfl, rfl⟩
    · simp only [hq2, ↓reduceDIte]
      have hqn2 : q.1 = n - 2 := by have := q.2; omega
      let side := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j (n - 3)
        (by omega) (!b)
      have hs_F : side ∈ F := hwBlock_mem_F j ⟨n - 3, by omega⟩ (!b)
      have hs_nt : IsNonTaut side := chainCNF_isNonTaut hk hm (by omega) false side hs_F
      have hpv_nc : ∀ s : Bool, (⟨wVarIdx j ⟨n - 3, by omega⟩, s⟩ : Lit N) ∉ c := by
        intro s hmem
        simp only [c, wEqClause, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h | h <;>
          (have hq := congrArg Fin.val (wVarIdx_inj_conseq (congrArg Lit.var h)).2
           dsimp at hq; omega)
      have hm_in : (⟨wVarIdx j ⟨n - 2, by omega⟩, b⟩ : Lit N) ∈ c := by
        refine List.mem_cons.mpr (Or.inl ?_); simp [hqn2]
      have hside_eq : side = [⟨wVarIdx j ⟨n - 3, by omega⟩, !b⟩,
          ⟨wVarIdx j ⟨n - 2, by omega⟩, b⟩] := by
        dsimp only [side, wEqClause]
        have heq_f : (⟨n - 3 + 1, by omega⟩ : Fin n) = ⟨n - 2, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq_f, Bool.not_not]
      have hv := weakLiftBlock_valid db0 (hdb0 _ hc_F) hc_nt (hdb0 _ hs_F) hs_nt hpv_nc hm_in
        (fun h => by
          have hq := congrArg Fin.val (wVarIdx_inj_conseq h).2; dsimp at hq; omega)
        (Or.inl hside_eq)
      exact ⟨hv.1, hv.2, by cases b <;> rfl, rfl⟩
  let xBlock (r : Fin (m * k)) (b : Bool) : RMLWeakBlock (N + 1) :=
    let j : Fin k := ⟨r.1 % k, Nat.mod_lt _ hk⟩
    let c := xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r b
    let side := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j 0 (by omega) (!b)
    weakLiftBlock c side (wVarIdx j ⟨1, by omega⟩) (!b)
  have hxBlock_mem_F : ∀ (r : Fin (m * k)) (b : Bool),
      xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r b ∈ F := by
    intro r b
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r, List.mem_finRange r, ?_⟩))
    cases b <;> simp
  have hxBlock_spec : ∀ (r : Fin (m * k)) (b : Bool) (db0 : List (Clause (N + 1))),
      (∀ c ∈ F, liftClauseZ c ∈ db0) →
      weakBlockSingleValid db0 (xBlock r b) ∧
      (xBlock r b).deriv.LastIsMerge ∧
      (xBlock r b).deriv.len + (if (xBlock r b).weakFrom?.isSome then 1 else 0) = 2 ∧
      (xBlock r b).deriv.final =
        clauseAddZ (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk
          (by omega) r b) := by
    intro r b db0 hdb0
    dsimp only [xBlock]
    let j : Fin k := ⟨r.1 % k, Nat.mod_lt _ hk⟩
    let c := xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk (by omega) r b
    let side := wEqClause (k := k) (m := m) (n := n) (hasTail := false) j 0 (by omega) (!b)
    have hc_F : c ∈ F := hxBlock_mem_F r b
    have hs_F : side ∈ F := hwBlock_mem_F j ⟨0, by omega⟩ (!b)
    have hc_nt : IsNonTaut c := chainCNF_isNonTaut hk hm (by omega) false c hc_F
    have hs_nt : IsNonTaut side := chainCNF_isNonTaut hk hm (by omega) false side hs_F
    have hpv_nc : ∀ s : Bool, (⟨wVarIdx j ⟨1, by omega⟩, s⟩ : Lit N) ∉ c := by
      intro s hmem
      simp only [c, xChainClause, List.mem_append] at hmem
      rcases hmem with hg | hx
      · simp only [aGuardLits, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with h | h <;>
          (have hq := congrArg Fin.val (wVarIdx_inj_conseq (congrArg Lit.var h)).2
           dsimp at hq; omega)
      · simp only [aXStepLits, List.mem_append] at hx
        have h0_le : 0 ≤ j.1 * n := Nat.zero_le _
        have hxc : xVarCount k m false = m * k - 1 := by unfold xVarCount; simp
        rcases hx with h1 | h2
        · split_ifs at h1
          · simp only [List.mem_singleton] at h1
            have hv := congrArg Fin.val (congrArg Lit.var h1)
            dsimp only [xVarIdx, wVarIdx, j] at hv; simp only [hxc] at hv; omega
          · cases h1
        · split_ifs at h2
          · simp only [List.mem_singleton] at h2
            have hv := congrArg Fin.val (congrArg Lit.var h2)
            dsimp only [xVarIdx, wVarIdx, j] at hv; simp only [hxc] at hv; omega
          · cases h2
    have hv := weakLiftBlock_valid db0 (hdb0 _ hc_F) hc_nt (hdb0 _ hs_F) hs_nt hpv_nc
      (List.mem_append_left _ List.mem_cons_self)
      (fun h => by have hq := congrArg Fin.val (wVarIdx_inj_conseq h).2; dsimp at hq; omega)
      (Or.inr rfl)
    exact ⟨hv.1, hv.2, rfl, rfl⟩
  have hW_acc : ∀ (pairs : List (Fin k × Fin (n - 1))) (db0 : List (Clause (N + 1))),
      (∀ c ∈ F, liftClauseZ c ∈ db0) →
      ∃ bsW : List (RMLWeakBlock (N + 1)),
        AllWeakMergeValid db0 bsW ∧
        (bsW.map fun bl => bl.deriv.len + if bl.weakFrom?.isSome then 1 else 0).sum =
          4 * pairs.length ∧
        ∀ p ∈ pairs, ∀ b : Bool,
          clauseAddZ (wEqClause (k := k) (m := m) (n := n) (hasTail := false)
            p.1 p.2.1 (by omega) b) ∈ execWeakBlocksDB db0 bsW := by
    intro pairs
    induction pairs with
    | nil =>
        intro db0 _
        exact ⟨[], trivial, rfl, fun _ hp => by cases hp⟩
    | cons p ps ih =>
        intro db0 hdb0
        have hsT := hwBlock_spec p.1 p.2 true db0 hdb0
        let db1 := db0 ++ [(wBlock p.1 p.2 true).deriv.final]
        have hdb1 : ∀ c ∈ F, liftClauseZ c ∈ db1 := fun c hc => List.mem_append_left _ (hdb0 c hc)
        have hsF := hwBlock_spec p.1 p.2 false db1 hdb1
        let db2 := db1 ++ [(wBlock p.1 p.2 false).deriv.final]
        have hdb2 : ∀ c ∈ F, liftClauseZ c ∈ db2 := fun c hc => List.mem_append_left _ (hdb1 c hc)
        obtain ⟨bs, hbs_v, hbs_s, hbs_m⟩ := ih db2 hdb2
        refine ⟨wBlock p.1 p.2 true :: wBlock p.1 p.2 false :: bs,
          ⟨hsT.1, hsT.2.1, hsF.1, hsF.2.1, hbs_v⟩, ?_, fun p' hp' b => ?_⟩
        · simp only [List.map_cons, List.sum_cons, List.length_cons, hsT.2.2.1, hsF.2.2.1, hbs_s]
          omega
        · rcases List.mem_cons.mp hp' with rfl | hp''
          · cases b
            · exact mem_execWeakBlocksDB_of_mem bs (by
                have hmem : (wBlock p'.1 p'.2 false).deriv.final ∈ db2 :=
                  List.mem_append_right _ List.mem_cons_self
                rwa [hsF.2.2.2] at hmem)
            · exact mem_execWeakBlocksDB_of_mem bs (by
                have hmem : (wBlock p'.1 p'.2 true).deriv.final ∈ db2 :=
                  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
                rwa [hsT.2.2.2] at hmem)
          · exact hbs_m p' hp'' b
  let allPairs : List (Fin k × Fin (n - 1)) :=
    (List.finRange k).flatMap fun j => (List.finRange (n - 1)).map (j, ·)
  have hpairs_len : allPairs.length = k * (n - 1) := by
    dsimp only [allPairs]
    have hfl : ∀ (js : List (Fin k)),
        (js.flatMap fun j => (List.finRange (n - 1)).map (j, ·)).length = js.length * (n - 1) := by
      intro js
      induction js with
      | nil => simp
      | cons j js ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
            ih, List.length_cons, Nat.succ_mul]
          omega
    rw [hfl (List.finRange k), List.length_finRange]
  obtain ⟨bsW, hbsW_v, hbsW_sz, hbsW_m⟩ := hW_acc allPairs cnf hF_in
  let dbW := execWeakBlocksDB cnf bsW
  have hF_W : ∀ c ∈ F, liftClauseZ c ∈ dbW := fun c hc =>
    mem_execWeakBlocksDB_of_mem bsW (hF_in c hc)
  have hX_acc : ∀ (rs : List (Fin (m * k))) (db0 : List (Clause (N + 1))),
      (∀ c ∈ F, liftClauseZ c ∈ db0) →
      ∃ bsX : List (RMLWeakBlock (N + 1)),
        AllWeakMergeValid db0 bsX ∧
        (bsX.map fun bl => bl.deriv.len + if bl.weakFrom?.isSome then 1 else 0).sum =
          4 * rs.length ∧
        ∀ r ∈ rs, ∀ b : Bool,
          clauseAddZ (xChainClause (k := k) (m := m) (n := n) (hasTail := false) hk
            (by omega) r b) ∈ execWeakBlocksDB db0 bsX := by
    intro rs
    induction rs with
    | nil =>
        intro db0 _
        exact ⟨[], trivial, rfl, fun _ hr => by cases hr⟩
    | cons r rs ih =>
        intro db0 hdb0
        have hsT := hxBlock_spec r true db0 hdb0
        let db1 := db0 ++ [(xBlock r true).deriv.final]
        have hdb1 : ∀ c ∈ F, liftClauseZ c ∈ db1 := fun c hc => List.mem_append_left _ (hdb0 c hc)
        have hsF := hxBlock_spec r false db1 hdb1
        let db2 := db1 ++ [(xBlock r false).deriv.final]
        have hdb2 : ∀ c ∈ F, liftClauseZ c ∈ db2 := fun c hc => List.mem_append_left _ (hdb1 c hc)
        obtain ⟨bs, hbs_v, hbs_s, hbs_m⟩ := ih db2 hdb2
        refine ⟨xBlock r true :: xBlock r false :: bs,
          ⟨hsT.1, hsT.2.1, hsF.1, hsF.2.1, hbs_v⟩, ?_, fun r' hr' b => ?_⟩
        · simp only [List.map_cons, List.sum_cons, List.length_cons, hsT.2.2.1, hsF.2.2.1, hbs_s]
          omega
        · rcases List.mem_cons.mp hr' with rfl | hr''
          · cases b
            · exact mem_execWeakBlocksDB_of_mem bs (by
                have hmem : (xBlock r' false).deriv.final ∈ db2 :=
                  List.mem_append_right _ List.mem_cons_self
                rwa [hsF.2.2.2] at hmem)
            · exact mem_execWeakBlocksDB_of_mem bs (by
                have hmem : (xBlock r' true).deriv.final ∈ db2 :=
                  List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
                rwa [hsT.2.2.2] at hmem)
          · exact hbs_m r' hr'' b
  obtain ⟨bsX, hbsX_v, hbsX_sz, hbsX_m⟩ := hX_acc (List.finRange (m * k)) dbW hF_W
  let dbL := execWeakBlocksDB dbW bsX
  have hAdd_L : ∀ c ∈ F, clauseAddZ c ∈ dbL := by
    intro c hc
    rcases List.mem_append.mp hc with hW | hX
    · unfold chainWClauses at hW
      simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hW
      obtain ⟨j, _, q, _, rfl | rfl⟩ := hW
      · exact mem_execWeakBlocksDB_of_mem bsX
          (hbsW_m (j, q) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩⟩) true)
      · exact mem_execWeakBlocksDB_of_mem bsX
          (hbsW_m (j, q) (List.mem_flatMap.mpr ⟨j, List.mem_finRange j,
            List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩⟩) false)
    · unfold chainXClauses xTailClauses at hX
      simp only [Bool.false_eq_true, ↓reduceDIte, List.append_nil, List.mem_flatMap,
        List.mem_cons, List.not_mem_nil, or_false] at hX
      obtain ⟨r, _, rfl | rfl⟩ := hX
      · exact hbsX_m r (List.mem_finRange r) true
      · exact hbsX_m r (List.mem_finRange r) false
  have hz_L : ([⟨zVar, false⟩] : Clause (N + 1)) ∈ dbL :=
    mem_execWeakBlocksDB_of_mem bsX (mem_execWeakBlocksDB_of_mem bsW hzNeg_in)
  obtain ⟨bsC, hneC, hvC, hfinC, hszC⟩ := rml_from_formulaFOrZAndNegZ_db hk hm hn hk2 dbL hAdd_L hz_L
  let bsC_w : List (RMLWeakBlock (N + 1)) := bsC.map fun ι => ⟨none, ι⟩
  have hneC_w : bsC_w ≠ [] := fun h => hneC (List.map_eq_nil_iff.mp h)
  have hvC_w : rmlWeakBlocksValid dbL bsC_w := rmlBlocksValid_to_weak dbL bsC hvC
  let bsTot := (bsW ++ bsX) ++ bsC_w
  have hv_all : AllWeakMergeValid cnf (bsW ++ bsX) := allWeakMergeValid_append bsW bsX hbsW_v hbsX_v
  have hex_all : execWeakBlocksDB cnf (bsW ++ bsX) = dbL := by
    rw [execWeakBlocksDB_append bsW bsX cnf]
  have hvTot : rmlWeakBlocksValid cnf bsTot :=
    allWeakMergeValid_to_rmlWeakBlocksValid cnf (bsW ++ bsX) bsC_w hneC_w hv_all (hex_all ▸ hvC_w)
  have hneTot : bsTot ≠ [] := List.append_ne_nil_of_right_ne_nil _ hneC_w
  have hfinTot : (bsTot.getLast hneTot).deriv.final = [] := by
    dsimp only [bsTot]
    rw [List.getLast_append_of_ne_nil _ hneC_w]
    dsimp only [bsC_w]
    rw [List.getLast_map hneC_w]
    exact hfinC
  refine ⟨⟨bsTot, hneTot, hvTot, hfinTot⟩, ?_⟩
  have hsz_Cw : (bsC_w.map fun bl => bl.deriv.len + if bl.weakFrom?.isSome then 1 else 0).sum =
      (bsC.map InputDeriv.len).sum := by
    have hmap : bsC_w.map (fun bl => bl.deriv.len + if bl.weakFrom?.isSome then 1 else 0) =
        bsC.map InputDeriv.len := by
      dsimp only [bsC_w]; rw [List.map_map]; rfl
    rw [hmap]
  change (bsTot.map fun bl => bl.deriv.len + if bl.weakFrom?.isSome then 1 else 0).sum ≤
    6 * k * n + 8 * m * k
  dsimp only [bsTot]
  rw [list_sum_map_append, list_sum_map_append, hbsW_sz, hbsX_sz, hpairs_len,
    List.length_finRange, hsz_Cw, hszC]
  have hkn : 4 * (k * (n - 1)) + 2 * (k * (n - 2)) ≤ 6 * (k * n) := by
    have h1 : k * (n - 1) ≤ k * n := Nat.mul_le_mul_left k (by omega)
    have h2 : k * (n - 2) ≤ k * n := Nat.mul_le_mul_left k (by omega)
    omega
  rw [Nat.mul_assoc 6 k n, Nat.mul_assoc 8 m k, Nat.mul_assoc 4 m k, Nat.mul_assoc 2 k (n - 2)]
  omega

private def dropVarZ {N : Nat} (hN : 0 < N) (v : Fin (N + 1)) : Fin N :=
  ⟨if h : v.1 < N then v.1 else 0, by split_ifs <;> omega⟩

private def dropLitZ {N : Nat} (hN : 0 < N) (lt : Lit (N + 1)) : Lit N :=
  ⟨dropVarZ hN lt.var, lt.sign⟩

private def dropClauseZ {N : Nat} (hN : 0 < N) (c : Clause (N + 1)) : Clause N :=
  c.map (dropLitZ hN)

private def dropNodeZ {N : Nat} (hN : 0 < N) : ExactDAGNode (N + 1) → ExactDAGNode N
  | .axiomNode c => .axiomNode (dropClauseZ hN c)
  | .resolveNode iL iR pv c => .resolveNode iL iR (dropVarZ hN pv) (dropClauseZ hN c)

private theorem dropVarZ_lt {N : Nat} (hN : 0 < N) {v : Fin (N + 1)} (hv : v.1 < N) :
    dropVarZ hN v = ⟨v.1, hv⟩ :=
  Fin.ext (by dsimp only [dropVarZ]; split_ifs; rfl)

private theorem dropVarZ_inj {N : Nat} (hN : 0 < N) {v₁ v₂ : Fin (N + 1)}
    (h1 : v₁.1 < N) (h2 : v₂.1 < N) (heq : dropVarZ hN v₁ = dropVarZ hN v₂) : v₁ = v₂ := by
  have hv := congrArg Fin.val heq
  dsimp only [dropVarZ] at hv
  simp only [h1, h2, ↓reduceDIte] at hv
  exact Fin.ext hv

private theorem dropLitZ_inj {N : Nat} (hN : 0 < N) {l₁ l₂ : Lit (N + 1)}
    (h1 : l₁.var.1 < N) (h2 : l₂.var.1 < N) (heq : dropLitZ hN l₁ = dropLitZ hN l₂) :
    l₁ = l₂ :=
  conseq_lit_ext (dropVarZ_inj hN h1 h2 (congrArg Lit.var heq))
    (congrArg (Lit.sign : Lit N → Bool) heq)

private theorem dropClauseZ_lift {N : Nat} (hN : 0 < N) (c : Clause N) :
    dropClauseZ hN (liftClauseZ c) = c := by
  unfold dropClauseZ liftClauseZ
  rw [List.map_map]
  induction c with
  | nil => rfl
  | cons a as ih =>
      rw [List.map_cons, Function.comp_apply]
      have ha : dropLitZ hN (liftLitZ a) = a :=
        conseq_lit_ext (Fin.ext (by
          dsimp only [dropLitZ, liftLitZ, dropVarZ]; simp only [a.var.2, ↓reduceDIte])) rfl
      rw [ha]; exact congrArg (a :: ·) ih

private theorem exactDAGNodeIsResolve_dropNodeZ {N : Nat} (hN : 0 < N) (nd : ExactDAGNode (N + 1)) :
    exactDAGNodeIsResolve (dropNodeZ hN nd) = exactDAGNodeIsResolve nd := by
  cases nd <;> rfl

private theorem exactDAGAncestor_map_dropNodeZ {N : Nat} (hN : 0 < N)
    {nodes : List (ExactDAGNode (N + 1))} {u v : Nat}
    (h : ExactDAGAncestor nodes u v) :
    ExactDAGAncestor (nodes.map (dropNodeZ hN)) u v := by
  let nodes' := nodes.map (dropNodeZ hN)
  induction h with
  | refl hi =>
      exact .refl u (by rw [List.length_map]; exact hi)
  | @stepL iL iR j pv c hj hq _ ih =>
      have hj' : j < nodes'.length := by dsimp [nodes']; rw [List.length_map]; exact hj
      have hq' : nodes'[j]? =
          some (.resolveNode iL iR (dropVarZ hN pv) (dropClauseZ hN c)) := by
        dsimp [nodes']; rw [List.getElem?_map, hq]; rfl
      exact .stepL hj' hq' ih
  | @stepR iL iR j pv c hj hq _ ih =>
      have hj' : j < nodes'.length := by dsimp [nodes']; rw [List.length_map]; exact hj
      have hq' : nodes'[j]? =
          some (.resolveNode iL iR (dropVarZ hN pv) (dropClauseZ hN c)) := by
        dsimp [nodes']; rw [List.getElem?_map, hq]; rfl
      exact .stepR hj' hq' ih

/-- Any `ExactGeneralRMADAG` refutation of `FormulaFAndNegZ` translates to an
`ExactGeneralRMADAG` refutation of `FormulaF` with no larger resolve count, because `z` never
appears positively and can never be resolved on. -/
theorem exactGeneralRMADAG_formulaFAndNegZ_to_formulaF {k m n : Nat} (hk : 0 < k) (hm : 0 < m)
    (hn : 2 ≤ n)
    (π : ExactGeneralRMADAG (FormulaFAndNegZ k m n hk hm (by omega))) :
    ∃ π₀ : ExactGeneralRMADAG (FormulaF k m n hk hm (by omega)),
      exactDAGResolveCount π₀ ≤ exactDAGResolveCount π := by
  let N := chainNumVars k m n false
  have hN : 0 < N := by
    dsimp only [N, chainNumVars]
    have hkn : 2 ≤ k * n := by
      calc 2 ≤ 1 * 2 := by omega
      _ ≤ k * n := Nat.mul_le_mul hk hn
    omega
  obtain ⟨π', hcnt', _, hanc'⟩ :=
    exactGeneralRMADAG_prune π
  have hno_pos : ∀ j, (hj : j < π'.nodes.length) →
      (⟨zVar, true⟩ : Lit (N + 1)) ∉ π'.nodes[j].clause := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj hmem
        have hvj := π'.valid j hj
        cases hnj : π'.nodes[j]'hj with
        | axiomNode c =>
            rw [hnj] at hvj
            have hmem' : (⟨zVar, true⟩ : Lit (N + 1)) ∈ c := by
              have hcl := hmem; rw [hnj] at hcl; exact hcl
            rcases List.mem_append.mp hvj.1 with hF | hz
            · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hF
              obtain ⟨l0, _, heq⟩ := List.mem_map.mp hmem'
              have hv := congrArg Fin.val (congrArg Lit.var heq)
              dsimp only [liftLitZ, zVar] at hv; omega
            · rw [List.mem_singleton] at hz; rw [hz, List.mem_singleton] at hmem'
              cases congrArg Lit.sign hmem'
        | resolveNode iL iR pv c =>
            rw [hnj] at hvj
            have hmem' : (⟨zVar, true⟩ : Lit (N + 1)) ∈ c := by
              have hcl := hmem; rw [hnj] at hcl; exact hcl
            obtain ⟨hLi, hRi, nL, nR, hnL, hnR, hres, _⟩ := hvj
            have hLi_len : iL < π'.nodes.length := Nat.lt_trans hLi hj
            have hRi_len : iR < π'.nodes.length := Nat.lt_trans hRi hj
            have hnL_eq : π'.nodes[iL]'hLi_len = nL :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hLi_len, hnL])
            have hnR_eq : π'.nodes[iR]'hRi_len = nR :=
              Option.some.inj (by rw [← List.getElem?_eq_getElem hRi_len, hnR])
            rcases (hres.2.2 _).mp hmem' with ⟨h1, _⟩ | ⟨h2, _⟩
            · exact ih iL hLi hLi_len (hnL_eq ▸ h1)
            · exact ih iR hRi hRi_len (hnR_eq ▸ h2)
  have hno_piv : ∀ j, (hj : j < π'.nodes.length) → ∀ iL iR pv c,
      π'.nodes[j]'hj = .resolveNode iL iR pv c → pv ≠ zVar := by
    intro j hj iL iR pv c hnj hpv
    subst hpv
    have hvj := π'.valid j hj
    rw [hnj] at hvj
    obtain ⟨hLi, _, nL, _, hnL, _, hres, _⟩ := hvj
    have hLi_len : iL < π'.nodes.length := Nat.lt_trans hLi hj
    have hnL_eq : π'.nodes[iL]'hLi_len = nL :=
      Option.some.inj (by rw [← List.getElem?_eq_getElem hLi_len, hnL])
    exact hno_pos iL hLi_len (hnL_eq ▸ hres.1)
  have hanc_neg : ∀ {u a : Nat}, ExactDAGAncestor π'.nodes u a →
      (⟨zVar, false⟩ : Lit (N + 1)) ∈ (π'.nodes[u]?.map ExactDAGNode.clause).getD [] →
      (⟨zVar, false⟩ : Lit (N + 1)) ∈ (π'.nodes[a]?.map ExactDAGNode.clause).getD [] := by
    intro u a hanc
    induction hanc with
    | refl _ => exact id
    | @stepL iL iR j pv c hj hq _ ih =>
        intro hz_u
        have hih := ih hz_u
        have hvj := π'.valid j hj
        have hnj : π'.nodes[j]'hj = .resolveNode iL iR pv c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
        rw [hnj] at hvj
        obtain ⟨_, _, nL, _, hnL, _, hres, _⟩ := hvj
        have hpv_ne : pv ≠ zVar := hno_piv j hj iL iR pv c hnj
        rw [hnL, Option.map_some, Option.getD_some] at hih
        have hmem_c : (⟨zVar, false⟩ : Lit (N + 1)) ∈ c :=
          (hres.2.2 _).mpr (Or.inl ⟨hih, fun h => hpv_ne (congrArg Lit.var h).symm⟩)
        rw [hq, Option.map_some, Option.getD_some]; exact hmem_c
    | @stepR iL iR j pv c hj hq _ ih =>
        intro hz_u
        have hih := ih hz_u
        have hvj := π'.valid j hj
        have hnj : π'.nodes[j]'hj = .resolveNode iL iR pv c :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hq])
        rw [hnj] at hvj
        obtain ⟨_, _, _, nR, _, hnR, hres, _⟩ := hvj
        have hpv_ne : pv ≠ zVar := hno_piv j hj iL iR pv c hnj
        rw [hnR, Option.map_some, Option.getD_some] at hih
        have hmem_c : (⟨zVar, false⟩ : Lit (N + 1)) ∈ c :=
          (hres.2.2 _).mpr (Or.inr ⟨hih, fun h => hpv_ne (congrArg Lit.var h).symm⟩)
        rw [hq, Option.map_some, Option.getD_some]; exact hmem_c
  have hno_neg : ∀ j, (hj : j < π'.nodes.length) →
      (⟨zVar, false⟩ : Lit (N + 1)) ∉ π'.nodes[j].clause := by
    intro j hj hz_j
    have hpos : 0 < π'.nodes.length := List.length_pos_of_ne_nil π'.nonempty
    have hlast_lt : π'.nodes.length - 1 < π'.nodes.length := Nat.sub_lt hpos Nat.one_pos
    have hlast_z := hanc_neg (hanc' j hj)
      (by rw [List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]; exact hz_j)
    rw [List.getElem?_eq_getElem hlast_lt, Option.map_some, Option.getD_some] at hlast_z
    have hlast_eq : π'.nodes[π'.nodes.length - 1]'hlast_lt = π'.nodes.getLast π'.nonempty := by
      rw [List.getLast_eq_getElem]
    rw [hlast_eq, π'.last_nil] at hlast_z
    cases hlast_z
  have hlt_N : ∀ j, (hj : j < π'.nodes.length) →
      ∀ lt ∈ π'.nodes[j].clause, lt.var.1 < N := by
    intro j hj lt hmem
    have hne : lt.var ≠ zVar := by
      intro heq
      cases hsg : lt.sign
      · have hlt_eq : lt = ⟨zVar, false⟩ := conseq_lit_ext heq hsg
        exact hno_neg j hj (hlt_eq ▸ hmem)
      · have hlt_eq : lt = ⟨zVar, true⟩ := conseq_lit_ext heq hsg
        exact hno_pos j hj (hlt_eq ▸ hmem)
    have hne_v : lt.var.1 ≠ N := fun he => hne (Fin.ext he)
    have hle := lt.var.2
    omega
  let nodes0 : List (ExactDAGNode N) := π'.nodes.map (dropNodeZ hN)
  have hcl_drop : ∀ (nd : ExactDAGNode (N + 1)),
      (dropNodeZ hN nd).clause = dropClauseZ hN nd.clause := by
    intro nd; cases nd <;> rfl
  have hvalid0 : exactDAGNodesValid (FormulaF k m n hk hm (by omega)) nodes0 := by
    intro j hj
    have hj' : j < π'.nodes.length := by rw [List.length_map] at hj; exact hj
    have hvj := π'.valid j hj'
    dsimp only [nodes0]
    rw [List.getElem_map]
    cases hnj : π'.nodes[j]'hj' with
    | axiomNode c =>
        rw [hnj] at hvj
        rcases List.mem_append.mp hvj.1 with hF | hz
        · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hF
          dsimp only [dropNodeZ]
          rw [dropClauseZ_lift]
          exact ⟨hc₀, chainCNF_isNonTaut hk hm hn false c₀ hc₀⟩
        · exfalso
          rw [List.mem_singleton] at hz
          have hmem : (⟨zVar, false⟩ : Lit (N + 1)) ∈ π'.nodes[j].clause := by
            rw [hnj, hz]; exact List.mem_singleton.mpr rfl
          exact hno_neg j hj' hmem
    | resolveNode iL iR pv c =>
        rw [hnj] at hvj
        obtain ⟨hLi, hRi, nL, nR, hnL, hnR, hres, hnt⟩ := hvj
        have hLi_len : iL < π'.nodes.length := Nat.lt_trans hLi hj'
        have hRi_len : iR < π'.nodes.length := Nat.lt_trans hRi hj'
        have hpv_lt : pv.1 < N := by
          have hpv_ne := hno_piv j hj' iL iR pv c hnj
          have hpv_bd := pv.2
          have hne_v : pv.1 ≠ N := fun he => hpv_ne (Fin.ext he)
          omega
        have hnL_eq : π'.nodes[iL]'hLi_len = nL :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hLi_len, hnL])
        have hnR_eq : π'.nodes[iR]'hRi_len = nR :=
          Option.some.inj (by rw [← List.getElem?_eq_getElem hRi_len, hnR])
        have hC_lt : ∀ lt ∈ c, lt.var.1 < N := fun lt h => hlt_N j hj' lt (by rw [hnj]; exact h)
        refine ⟨hLi, hRi, dropNodeZ hN nL, dropNodeZ hN nR, by rw [List.getElem?_map, hnL]; rfl,
          by rw [List.getElem?_map, hnR]; rfl, ?_, ?_⟩
        · rw [hcl_drop, hcl_drop]
          dsimp only [dropNodeZ, dropClauseZ]
          refine ⟨List.mem_map.mpr ⟨⟨pv, true⟩, hres.1, rfl⟩,
            List.mem_map.mpr ⟨⟨pv, false⟩, hres.2.1, rfl⟩, fun lt => ?_⟩
          constructor
          · intro hlt
            obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp hlt
            rcases (hres.2.2 l0).mp hl0 with ⟨h1, hne⟩ | ⟨h2, hne⟩
            · exact Or.inl ⟨List.mem_map.mpr ⟨l0, h1, rfl⟩, fun heq =>
                hne (dropLitZ_inj hN (hC_lt l0 hl0) hpv_lt heq)⟩
            · exact Or.inr ⟨List.mem_map.mpr ⟨l0, h2, rfl⟩, fun heq =>
                hne (dropLitZ_inj hN (hC_lt l0 hl0) hpv_lt heq)⟩
          · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
            · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp h1
              have hne0 : l0 ≠ ⟨pv, true⟩ := fun heq => hne (by rw [heq]; rfl)
              exact List.mem_map.mpr ⟨l0, (hres.2.2 l0).mpr (Or.inl ⟨hl0, hne0⟩), rfl⟩
            · obtain ⟨l0, hl0, rfl⟩ := List.mem_map.mp h2
              have hne0 : l0 ≠ ⟨pv, false⟩ := fun heq => hne (by rw [heq]; rfl)
              exact List.mem_map.mpr ⟨l0, (hres.2.2 l0).mpr (Or.inr ⟨hl0, hne0⟩), rfl⟩
        · dsimp only [dropNodeZ, dropClauseZ]
          intro ⟨lt, h1, h2⟩
          obtain ⟨l1, hl1, rfl⟩ := List.mem_map.mp h1
          obtain ⟨l2, hl2, heq⟩ := List.mem_map.mp h2
          have heq' : dropLitZ hN l2 = dropLitZ hN (litNeg l1) := heq
          have hneg : l2 = litNeg l1 := dropLitZ_inj hN (hC_lt l2 hl2) (hC_lt l1 hl1) heq'
          exact hnt ⟨l1, hl1, hneg ▸ hl2⟩
  have hne0 : nodes0 ≠ [] := fun h => π'.nonempty (List.map_eq_nil_iff.mp h)
  have hlast0 : (nodes0.getLast hne0).clause = [] := by
    dsimp only [nodes0]
    rw [List.getLast_map hne0, hcl_drop, π'.last_nil]
    rfl
  have hdeg0 : ∀ u, exactDAGOutdegree nodes0 u = exactDAGOutdegree π'.nodes u := fun u => by
    unfold exactDAGOutdegree
    dsimp only [nodes0]
    rw [conseq_countP_map]
    congr 1; funext nd; cases nd <;> rfl
  have hreused0 : ∀ i, (hi : i < nodes0.length) →
      (∃ iL iR v c, nodes0[i] = .resolveNode iL iR v c) →
      2 ≤ exactDAGOutdegree nodes0 i →
      ∃ m0, ExactDAGAncestor nodes0 m0 i ∧
        ∃ nd0, nodes0[m0]? = some nd0 ∧ exactNodeIsMerge nodes0 nd0 := by
    intro i hi hres_i hdeg_i
    have hi' : i < π'.nodes.length := by rw [List.length_map] at hi; exact hi
    have hres' : ∃ iL iR v c, π'.nodes[i]'hi' = .resolveNode iL iR v c := by
      obtain ⟨iL, iR, v, c, hi_eq⟩ := hres_i
      dsimp only [nodes0] at hi_eq
      rw [List.getElem_map] at hi_eq
      cases hni : π'.nodes[i]'hi' with
      | axiomNode _ => rw [hni] at hi_eq; cases hi_eq
      | resolveNode a b p cl => exact ⟨a, b, p, cl, rfl⟩
    rw [hdeg0] at hdeg_i
    obtain ⟨m0, hm_anc, nd, hm_q, hm_merge⟩ := π'.reused_has_merge_ancestor i hi' hres' hdeg_i
    refine ⟨m0, exactDAGAncestor_map_dropNodeZ hN hm_anc, dropNodeZ hN nd, ?_, ?_⟩
    · dsimp only [nodes0]; rw [List.getElem?_map, hm_q]; rfl
    · cases hnd : nd with
      | axiomNode _ => rw [hnd] at hm_merge; cases hm_merge
      | resolveNode iL iR pv c =>
          rw [hnd] at hm_merge
          obtain ⟨nL, nR, hnL, hnR, lm, hl1, hl2, hnt_t, hnt_f⟩ := hm_merge
          have hm_lt : m0 < π'.nodes.length :=
            Nat.lt_of_le_of_lt (exactDAGAncestor_le (fun j hj => by
              have hvj := π'.valid j hj
              cases hjnd : π'.nodes[j] with
              | axiomNode _ => trivial
              | resolveNode _ _ _ _ => rw [hjnd] at hvj; exact ⟨hvj.1, hvj.2.1⟩)
              hm_anc).1 hi'
          have hnm : π'.nodes[m0]'hm_lt = .resolveNode iL iR pv c :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hm_lt, hm_q, hnd])
          have hvm := π'.valid m0 hm_lt
          rw [hnm] at hvm
          obtain ⟨hLm, hRm, _⟩ := hvm
          have hLi_len : iL < π'.nodes.length := Nat.lt_trans hLm hm_lt
          have hRi_len : iR < π'.nodes.length := Nat.lt_trans hRm hm_lt
          have hnL_eq : π'.nodes[iL]'hLi_len = nL :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hLi_len, hnL])
          have hnR_eq : π'.nodes[iR]'hRi_len = nR :=
            Option.some.inj (by rw [← List.getElem?_eq_getElem hRi_len, hnR])
          have hpv_lt : pv.1 < N := by
            have hpv_ne := hno_piv m0 hm_lt iL iR pv c hnm
            have hpv_bd := pv.2
            have hne_v : pv.1 ≠ N := fun he => hpv_ne (Fin.ext he)
            omega
          have hlm_lt : lm.var.1 < N := hlt_N iL hLi_len lm (hnL_eq ▸ hl1)
          refine ⟨dropNodeZ hN nL, dropNodeZ hN nR,
            by dsimp only [nodes0]; rw [List.getElem?_map, hnL]; rfl,
            by dsimp only [nodes0]; rw [List.getElem?_map, hnR]; rfl,
            dropLitZ hN lm, ?_, ?_, ?_, ?_⟩
          · rw [hcl_drop]; exact List.mem_map.mpr ⟨lm, hl1, rfl⟩
          · rw [hcl_drop]; exact List.mem_map.mpr ⟨lm, hl2, rfl⟩
          · intro heq
            exact hnt_t (dropLitZ_inj hN hlm_lt hpv_lt heq)
          · intro heq
            exact hnt_f (dropLitZ_inj hN hlm_lt hpv_lt heq)
  let π₀ : ExactGeneralRMADAG (FormulaF k m n hk hm (by omega)) :=
    ⟨nodes0, hvalid0, hne0, hlast0, hreused0⟩
  refine ⟨π₀, ?_⟩
  dsimp only [exactDAGResolveCount, π₀, nodes0]
  rw [conseq_countP_map]
  have heq_f : (fun nd => exactDAGNodeIsResolve (dropNodeZ hN nd)) = exactDAGNodeIsResolve := by
    funext nd; exact exactDAGNodeIsResolve_dropNodeZ hN nd
  rw [heq_f]
  exact hcnt'

/-- **`[VLFK23, Corollary 5.11]` (Weakening Speedup for `RML` vs `RMA`):**
For every `n ≥ 3`, setting `l = 60 * ceilLog2Exact n`, `F_n ∧ ¬z = FormulaFAndNegZ l n n` has
`2 * l * (n - 1) + 2 * n * l + 1` clauses over `n * l + l * n` variables, admits an
`RMLWeakRefutation` of size `≤ 6 * l * n + 8 * n * l` (`O(n log n)`), while every
`RMARefutation` still requires `15 * n * (n - 2) * ceilLog2Exact n / 16` steps (`Ω(n^2 log n)`). -/
theorem corollary_5_11_weakening_speedup (n : Nat) (hn : 3 ≤ n) :
    let l := 60 * ceilLog2Exact n
    let hl : 0 < l := by have := one_le_ceilLog2Exact (by omega : 2 ≤ n); omega
    let H := FormulaFAndNegZ l n n hl (by omega) (by omega)
    H.length = 2 * l * (n - 1) + 2 * n * l + 1 ∧
    chainNumVars l n n false + 1 = n * l + l * n ∧
    (∃ π_w : RMLWeakRefutation H, π_w.size ≤ 6 * l * n + 8 * n * l) ∧
    (∀ π_rma : RMARefutation H,
      15 * n * (n - 2) * ceilLog2Exact n ≤ 16 * π_rma.deriv.size) := by
  intro l hl H
  have hk2 : 2 ≤ n * l := by
    have hb : 1 ≤ ceilLog2Exact n := one_le_ceilLog2Exact (by omega : 2 ≤ n)
    have hl2 : 60 ≤ l := by dsimp [l]; omega
    calc 2 ≤ 60 := by omega
    _ ≤ l := hl2
    _ = 1 * l := (Nat.one_mul l).symm
    _ ≤ n * l := Nat.mul_le_mul_right l (by omega)
  refine ⟨?_, ?_, rmlWeak_formulaFAndNegZ hl (by omega) hn hk2, fun π_rma => ?_⟩
  · dsimp only [H, FormulaFAndNegZ]
    rw [List.length_append, List.length_map, List.length_singleton]
    exact congrArg (· + 1) (chainCNF_length l n n hl (by omega) (by omega) false)
  · simp [chainNumVars, xVarCount]; omega
  · obtain ⟨π_dag, hdag_le⟩ := rmaRefutation_to_exactGeneralRMADAG π_rma
    obtain ⟨π_f, hf_le⟩ := exactGeneralRMADAG_formulaFAndNegZ_to_formulaF hl (by omega)
      (by omega) π_dag
    have hlb := theorem_5_1_exactGeneralRMADAG_lower_bound (by omega) (by omega)
      (le_pow_ceilLog2Exact n) π_f
    exact Nat.le_trans hlb (Nat.mul_le_mul_left 16 (Nat.le_trans hf_le hdag_le))

end PNP.MergeResolutionConsequences
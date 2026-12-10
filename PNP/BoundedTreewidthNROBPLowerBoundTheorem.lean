/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialMatchingWidthCore
import PNP.SolutionCountingDecisionTreeCore
import PNP.ReadOnceNBPProofCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounded-Treewidth Syntactic/Uniform NROBP `n^{Ω(k)}` Lower Bound (`Razgon '17` §2.2, §4)

Formalizes Section 2.2 (`Definition 1`, `Proposition 1`, `Proposition 2`) and Section 4
(`Theorem 5`, `Lemma 8`, and `Theorem 3`) of Igor Razgon, *Partial matching width and its
application to lower bounds for branching programs*, arXiv:1709.08890v2 (`2017-09-27`,
`https://arxiv.org/abs/1709.08890`, `https://doi.org/10.48550/arXiv.1709.08890`):

1. **Constructive Syntactic Uniformization (Okol'nishnikova `[5]`, `Section 1`):**
   - `uniformizeOneNBP` compiles any `WellFormedOneNBP N` into a semantically identical uniform
     read-once NROBP `U` (`evalOneNBP U x = evalOneNBP N x`) of size `≤ (3 * n + 1) * N.size`,
     such that every root-to-sink trace queries all `n` variables once (`qs.toFinset = Finset.univ`)
     and every node has a canonical suffix-variable set (`IsUniformTraceOneNBP`), proving
     **`Proposition 1`** (`prop1_uniformOneNBP_path_vars_eq`).
2. **Matching Separator Rectangles (`Prop 2`) & Single-Bottleneck Warmup (`Theorem 5`, `Section 2`):**
   - `prop2_separated_matching_forced` via splicing prefix/suffix traces cleanly.
   - `theorem5_single_bottleneck_lower_bound` (`|ϕ(G)| ≤ 2 * |F| → n^{k / C₅} ≤ N.size`, plus
     explicit `2^{k * log₂ n / D₅}` bound for all `k ≥ 8`).
3. **Multi-Bottleneck `Lemma 8` & Main `Theorem 3` (`Section 3`):**
   - `lemma8_multi_bottleneck_trace`: fixed `q = Nat.sqrt n` trace chunks (`P₁, ..., P_q`),
     popular-location selection fixing `a_i := last(P'_i)` on `P_i \ P'_i` (correcting the
     paper's `last(P_i)` typo), disjoint `≤ 2`-overlap double counting + max-degree `≤ 6` yielding
     `U` of size `|U| ≥ (q * ((k * Nat.log 2 q / 180) / 3)) / 12` (`k * q * log n / C`).
   - `theorem3_bounded_tw_nrobp_lower_bound` & `exists_bounded_tw_class_hard_for_nrobp`:
     exact `Nat` and `Real` (`Real.sqrt n / 2 ≤ Nat.sqrt n`, `n ^ (k / C)`) lower bounds for
     arbitrary NROBPs representing `F ⊆ ϕ(G)` with `|ϕ(G)| ≤ 2 ^ √n * |F|`.
-/

set_option autoImplicit false

namespace PNP.BoundedTreewidthNROBPLowerBoundTheorem

open scoped BigOperators
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.PartialMatchingWidthCore
open PNP.SolutionCountingDecisionTreeCore
open PNP.ReadOnceNBPProofCore

/-! ## Section 1: Low-Level `OneNBP` Append Helpers & Constructive Okol'nishnikova `[5]` Uniformizer -/

private theorem oneNBPQueriedRun_length {n : Nat} (prev : List (List (Fin n)))
    (ns : List (OneNBPNode n)) :
    (oneNBPQueriedRun prev ns).length = prev.length + ns.length := by
  induction ns generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [oneNBPQueriedRun]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem oneNBPQueriedRun_append {n : Nat} (prev : List (List (Fin n)))
    (ns₁ ns₂ : List (OneNBPNode n)) :
    oneNBPQueriedRun prev (ns₁ ++ ns₂) = oneNBPQueriedRun (oneNBPQueriedRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem oneNBPQueriedRun_getElem?_prefix {n : Nat} (prev : List (List (Fin n)))
    (ns : List (OneNBPNode n)) {i : Nat} (hi : i < prev.length) :
    let res := oneNBPQueriedRun prev ns
    res[i]? = prev[i]? := by
  induction ns generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (prev ++ [oneNBPNodeVars prev nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [oneNBPQueriedRun] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem evalOneNBPNodes_append {n : Nat} (x : Assignment n)
    (ns₁ ns₂ : List (OneNBPNode n)) (acc : List Bool) :
    evalOneNBPNodes x (ns₁ ++ ns₂) acc = evalOneNBPNodes x ns₂ (evalOneNBPNodes x ns₁ acc) :=
  List.foldl_append

private theorem evalOneNBPNodes_length {n : Nat} (x : Assignment n)
    (ns : List (OneNBPNode n)) (acc : List Bool) :
    (evalOneNBPNodes x ns acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [evalOneNBPNodes, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem evalOneNBPNodes_getElem?_prefix {n : Nat} (x : Assignment n)
    (ns : List (OneNBPNode n)) (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    let res := evalOneNBPNodes x ns acc
    res[i]? = acc[i]? := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalOneNBPNodes, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]

private theorem evalOneNBPNodes_getD_append_left {n : Nat} (x : Assignment n)
    (ns extra : List (OneNBPNode n)) {i : Nat} (hi : i < ns.length) :
    (evalOneNBPNodes x (ns ++ extra) []).getD i false =
      (evalOneNBPNodes x ns []).getD i false := by
  rw [evalOneNBPNodes_append]
  have hlen : i < (evalOneNBPNodes x ns []).length := by
    rw [evalOneNBPNodes_length, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [evalOneNBPNodes_getElem?_prefix x extra _ hlen]

private theorem evalOneNBPNodes_getD_snoc_last {n : Nat} (x : Assignment n)
    (ns : List (OneNBPNode n)) (nd : OneNBPNode n) :
    (evalOneNBPNodes x (ns ++ [nd]) []).getD ns.length false =
      nd.evalStep x (evalOneNBPNodes x ns []) := by
  rw [evalOneNBPNodes_append]
  have hlen : (evalOneNBPNodes x ns []).length = ns.length := by
    rw [evalOneNBPNodes_length, List.length_nil, Nat.zero_add]
  have hfold : evalOneNBPNodes x [nd] (evalOneNBPNodes x ns []) =
      evalOneNBPNodes x ns [] ++ [nd.evalStep x (evalOneNBPNodes x ns [])] := by
    simp only [evalOneNBPNodes, List.foldl_cons, List.foldl_nil]
  rw [hfold, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_of_eq hlen), hlen, Nat.sub_self, List.getElem?_cons_zero]
  rfl

private theorem oneNBPQueriedRun_getD_append_left {n : Nat}
    (ns extra : List (OneNBPNode n)) {i : Nat} (hi : i < ns.length) :
    (oneNBPQueriedRun [] (ns ++ extra)).getD i [] = (oneNBPQueriedRun [] ns).getD i [] := by
  rw [oneNBPQueriedRun_append]
  have hlen : i < (oneNBPQueriedRun [] ns).length := by
    rw [oneNBPQueriedRun_length, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [oneNBPQueriedRun_getElem?_prefix _ extra hlen]

private theorem oneNBPQueriedRun_getD_snoc_last {n : Nat}
    (ns : List (OneNBPNode n)) (nd : OneNBPNode n) :
    (oneNBPQueriedRun [] (ns ++ [nd])).getD ns.length [] =
      oneNBPNodeVars (oneNBPQueriedRun [] ns) nd := by
  rw [oneNBPQueriedRun_append]
  have hlen : (oneNBPQueriedRun [] ns).length = ns.length := by
    rw [oneNBPQueriedRun_length, List.length_nil, Nat.zero_add]
  dsimp only [oneNBPQueriedRun]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
    hlen, Nat.sub_self, List.getElem?_cons_zero]
  rfl

private theorem getD_append_left {α : Type} (xs ys : List α) (d : α) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i d = xs.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_snoc_last {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getD xs.length d = a := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Well-formedness condition on a topological node list `ns` independent of `.root`. -/
def NodesWF {n : Nat} (ns : List (OneNBPNode n)) : Prop :=
  ∀ i : Nat, i < ns.length →
    match ns.getD i .falseSink with
    | .falseSink => True
    | .trueSink => True
    | .branch v lo hi =>
        lo < i ∧ hi < i ∧
        v ∉ (oneNBPQueriedRun [] ns).getD lo [] ∧
        v ∉ (oneNBPQueriedRun [] ns).getD hi []
    | .orNode iL iR => iL < i ∧ iR < i

/-- `NodesWF ns` together with `r < ns.length` yields `WellFormedOneNBP { nodes := ns, root := r }`. -/
theorem wellFormedOneNBP_of_nodesWF {n : Nat} {ns : List (OneNBPNode n)} (hwf : NodesWF ns)
    {r : Nat} (hr : r < ns.length) :
    WellFormedOneNBP { nodes := ns, root := r } = true :=
  wellFormedOneNBP_iff.mpr ⟨hr, hwf⟩

/-- Pull back any `OneNBPTrace` starting at `u < ns.length` from `ns ++ extra` to `ns`. -/
def traceTakePrefix {n : Nat} {ns extra : List (OneNBPNode n)} (hwf : NodesWF ns) :
    ∀ {u r₁ r₂ : Nat} {qs : List (Fin n)}, u < ns.length →
      OneNBPTrace { nodes := ns ++ extra, root := r₁ } u qs →
      OneNBPTrace { nodes := ns, root := r₂ } u qs
  | u, _, _, _, hu, .trueLeaf _ _ htrue =>
      .trueLeaf u hu ((getD_append_left ns extra .falseSink hu).symm.trans htrue)
  | u, _, _, _, hu, .branchFalse _ _ v lo hi hbr qs sub =>
      let hnd : ns.getD u .falseSink = .branch v lo hi :=
        (getD_append_left ns extra .falseSink hu).symm.trans hbr
      let hlo : lo < u := by
        have h := hwf u hu; rw [hnd] at h; exact h.1
      .branchFalse u hu v lo hi hnd qs (traceTakePrefix hwf (Nat.lt_trans hlo hu) sub)
  | u, _, _, _, hu, .branchTrue _ _ v lo hi hbr qs sub =>
      let hnd : ns.getD u .falseSink = .branch v lo hi :=
        (getD_append_left ns extra .falseSink hu).symm.trans hbr
      let hhi : hi < u := by
        have h := hwf u hu; rw [hnd] at h; exact h.2.1
      .branchTrue u hu v lo hi hnd qs (traceTakePrefix hwf (Nat.lt_trans hhi hu) sub)
  | u, _, _, _, hu, .orLeft _ _ iL iR hor qs sub =>
      let hnd : ns.getD u .falseSink = .orNode iL iR :=
        (getD_append_left ns extra .falseSink hu).symm.trans hor
      let hiL : iL < u := by
        have h := hwf u hu; rw [hnd] at h; exact h.1
      .orLeft u hu iL iR hnd qs (traceTakePrefix hwf (Nat.lt_trans hiL hu) sub)
  | u, _, _, _, hu, .orRight _ _ iL iR hor qs sub =>
      let hnd : ns.getD u .falseSink = .orNode iL iR :=
        (getD_append_left ns extra .falseSink hu).symm.trans hor
      let hiR : iR < u := by
        have h := hwf u hu; rw [hnd] at h; exact h.2
      .orRight u hu iL iR hnd qs (traceTakePrefix hwf (Nat.lt_trans hiR hu) sub)

/-- Intermediate table maintained by `uniformizeOneNBP` tracking emitted nodes and their exact
trace-variable sets. -/
structure UnifTable (n : Nat) where
  ns : List (OneNBPNode n)
  vsets : List (Finset (Fin n))

/-- Well-formedness and uniform-trace invariant for `UnifTable n`. -/
def UnifTableWF {n : Nat} (ut : UnifTable n) : Prop :=
  ut.vsets.length = ut.ns.length ∧
  NodesWF ut.ns ∧
  (∀ u : Nat, u < ut.ns.length →
    ∀ w : Fin n, w ∈ (oneNBPQueriedRun [] ut.ns).getD u [] → w ∈ ut.vsets.getD u ∅) ∧
  (∀ u r : Nat, u < ut.ns.length →
    ∀ {qs : List (Fin n)}, OneNBPTrace { nodes := ut.ns, root := r } u qs →
      qs.toFinset = ut.vsets.getD u ∅)

private theorem unifTableWF_nil {n : Nat} : UnifTableWF (n := n) ⟨[], []⟩ :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ _ h => absurd h (Nat.not_lt_zero _)⟩

/-- Local syntactic and trace compatibility of a single candidate node `nd` with target set `S`
above an existing table `ut`. -/
def NodeCompat {n : Nat} (ut : UnifTable n) (nd : OneNBPNode n) (S : Finset (Fin n)) : Prop :=
  match nd with
  | .falseSink => S = ∅
  | .trueSink => S = ∅
  | .branch v lo hi =>
      lo < ut.ns.length ∧ hi < ut.ns.length ∧
      v ∉ ut.vsets.getD lo ∅ ∧ v ∉ ut.vsets.getD hi ∅ ∧
      ut.vsets.getD lo ∅ = ut.vsets.getD hi ∅ ∧ S = insert v (ut.vsets.getD lo ∅)
  | .orNode iL iR =>
      iL < ut.ns.length ∧ iR < ut.ns.length ∧
      ut.vsets.getD iL ∅ = ut.vsets.getD iR ∅ ∧ S = ut.vsets.getD iL ∅

private theorem appendNode_wf {n : Nat} {ut : UnifTable n} (hut : UnifTableWF ut)
    {nd : OneNBPNode n} {S : Finset (Fin n)} (hc : NodeCompat ut nd S) :
    UnifTableWF ⟨ut.ns ++ [nd], ut.vsets ++ [S]⟩ := by
  obtain ⟨hlen, hwf, hqsub, htr⟩ := hut
  have hlen' : (ut.vsets ++ [S]).length = (ut.ns ++ [nd]).length := by simp [hlen]
  have hwf' : NodesWF (ut.ns ++ [nd]) := by
    intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hilt : i < ut.ns.length
    · rw [getD_append_left ut.ns [nd] .falseSink hilt]
      have hi_old := hwf i hilt
      rcases hnd : ut.ns.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
      · trivial
      · trivial
      · rw [hnd] at hi_old
        obtain ⟨hlo, hhi, hvlo, hvhi⟩ := hi_old
        dsimp only
        rw [oneNBPQueriedRun_getD_append_left ut.ns [nd] (Nat.lt_trans hlo hilt),
          oneNBPQueriedRun_getD_append_left ut.ns [nd] (Nat.lt_trans hhi hilt)]
        exact ⟨hlo, hhi, hvlo, hvhi⟩
      · rw [hnd] at hi_old; exact hi_old
    · have hieq : i = ut.ns.length := by omega
      subst hieq
      rw [getD_snoc_last ut.ns nd .falseSink]
      rcases nd with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
      · trivial
      · trivial
      · obtain ⟨hlo, hhi, hvlo, hvhi, _, _⟩ := hc
        dsimp only
        rw [oneNBPQueriedRun_getD_append_left ut.ns [.branch v lo hi_c] hlo,
          oneNBPQueriedRun_getD_append_left ut.ns [.branch v lo hi_c] hhi]
        exact ⟨hlo, hhi, fun h => hvlo (hqsub lo hlo v h), fun h => hvhi (hqsub hi_c hhi v h)⟩
      · exact ⟨hc.1, hc.2.1⟩
  have hqsub' : ∀ u : Nat, u < (ut.ns ++ [nd]).length →
      ∀ w : Fin n, w ∈ (oneNBPQueriedRun [] (ut.ns ++ [nd])).getD u [] →
        w ∈ (ut.vsets ++ [S]).getD u ∅ := by
    intro u hu w hw
    rw [List.length_append, List.length_singleton] at hu
    by_cases hult : u < ut.ns.length
    · rw [getD_append_left ut.vsets [S] ∅ (hlen.symm ▸ hult)]
      rw [oneNBPQueriedRun_getD_append_left ut.ns [nd] hult] at hw
      exact hqsub u hult w hw
    · have hueq : u = ut.ns.length := by omega
      subst hueq
      rw [oneNBPQueriedRun_getD_snoc_last ut.ns nd] at hw
      rw [← hlen, getD_snoc_last ut.vsets S ∅]
      rcases nd with _ | _ | ⟨v, lo, hi_c⟩ | ⟨iL, iR⟩
      · cases hw
      · cases hw
      · obtain ⟨hlo, hhi, _, _, hveq, rfl⟩ := hc
        dsimp only [oneNBPNodeVars] at hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Finset.mem_insert_self _ _
        · rcases List.mem_append.mp hw' with hwL | hwR
          · exact Finset.mem_insert_of_mem (hqsub lo hlo w hwL)
          · exact Finset.mem_insert_of_mem (hveq ▸ hqsub hi_c hhi w hwR)
      · obtain ⟨hiL, hiR, hveq, rfl⟩ := hc
        dsimp only [oneNBPNodeVars] at hw
        rcases List.mem_append.mp hw with hwL | hwR
        · exact hqsub iL hiL w hwL
        · exact hveq ▸ hqsub iR hiR w hwR
  have htr' : ∀ u r : Nat, u < (ut.ns ++ [nd]).length →
      ∀ {qs : List (Fin n)}, OneNBPTrace { nodes := ut.ns ++ [nd], root := r } u qs →
        qs.toFinset = (ut.vsets ++ [S]).getD u ∅ := by
    intro u r hu qs tr
    rw [List.length_append, List.length_singleton] at hu
    by_cases hult : u < ut.ns.length
    · rw [getD_append_left ut.vsets [S] ∅ (hlen.symm ▸ hult)]
      exact htr u r hult (traceTakePrefix hwf hult tr)
    · have hueq : u = ut.ns.length := by omega
      subst hueq
      rw [← hlen, getD_snoc_last ut.vsets S ∅]
      cases tr with
      | trueLeaf _ _ htrue =>
          rw [getD_snoc_last ut.ns nd .falseSink] at htrue
          cases nd with
          | falseSink => cases htrue
          | trueSink => simpa using hc.symm
          | branch => cases htrue
          | orNode => cases htrue
      | branchFalse _ _ v lo hi_c hbr qs' sub =>
          rw [getD_snoc_last ut.ns nd .falseSink] at hbr
          cases nd with
          | falseSink => cases hbr
          | trueSink => cases hbr
          | branch v' lo' hi' =>
              injection hbr with hv hlo hehi
              subst hv hlo hehi
              obtain ⟨hlo_lt, _, _, _, _, rfl⟩ := hc
              have hsub := htr lo' 0 hlo_lt (traceTakePrefix hwf hlo_lt sub)
              rw [List.toFinset_cons, hsub]
          | orNode => cases hbr
      | branchTrue _ _ v lo hi_c hbr qs' sub =>
          rw [getD_snoc_last ut.ns nd .falseSink] at hbr
          cases nd with
          | falseSink => cases hbr
          | trueSink => cases hbr
          | branch v' lo' hi' =>
              injection hbr with hv hlo hehi
              subst hv hlo hehi
              obtain ⟨_, hhi_lt, _, _, heq, rfl⟩ := hc
              have hsub := htr hi' 0 hhi_lt (traceTakePrefix hwf hhi_lt sub)
              rw [List.toFinset_cons, hsub, ← heq]
          | orNode => cases hbr
      | orLeft _ _ iL iR hor _ sub =>
          rw [getD_snoc_last ut.ns nd .falseSink] at hor
          cases nd with
          | falseSink => cases hor
          | trueSink => cases hor
          | branch => cases hor
          | orNode iL' iR' =>
              injection hor with hL hR
              subst hL hR
              obtain ⟨hiL_lt, _, _, rfl⟩ := hc
              exact htr iL' 0 hiL_lt (traceTakePrefix hwf hiL_lt sub)
      | orRight _ _ iL iR hor _ sub =>
          rw [getD_snoc_last ut.ns nd .falseSink] at hor
          cases nd with
          | falseSink => cases hor
          | trueSink => cases hor
          | branch => cases hor
          | orNode iL' iR' =>
              injection hor with hL hR
              subst hL hR
              obtain ⟨_, hiR_lt, heq, rfl⟩ := hc
              exact (htr iR' 0 hiR_lt (traceTakePrefix hwf hiR_lt sub)).trans heq.symm
  exact ⟨hlen', hwf', hqsub', htr'⟩

/-- Prepend dummy `.branch v c c` padding nodes for every variable `v ∈ vs` above target `tgt`. -/
def emitDummyChain {n : Nat} (ut : UnifTable n) (tgt : Nat) :
    List (Fin n) → UnifTable n × Nat
  | [] => (ut, tgt)
  | v :: vs =>
      let (ut', c) := emitDummyChain ut tgt vs
      (⟨ut'.ns ++ [.branch v c c], ut'.vsets ++ [insert v (ut'.vsets.getD c ∅)]⟩, ut'.ns.length)

private theorem emitDummyChain_spec {n : Nat} {ut : UnifTable n} (hut : UnifTableWF ut)
    {tgt : Nat} (htgt : tgt < ut.ns.length) :
    ∀ {vs : List (Fin n)}, vs.Nodup → (∀ v ∈ vs, v ∉ ut.vsets.getD tgt ∅) →
      let res := emitDummyChain ut tgt vs
      UnifTableWF res.1 ∧
      res.2 < res.1.ns.length ∧
      res.1.vsets.getD res.2 ∅ = vs.toFinset ∪ ut.vsets.getD tgt ∅ ∧
      res.1.ns.length = ut.ns.length + vs.length ∧
      (∀ i < ut.ns.length, res.1.vsets.getD i ∅ = ut.vsets.getD i ∅) ∧
      (∀ x : Assignment n,
        (evalOneNBPNodes x res.1.ns []).getD res.2 false =
          (evalOneNBPNodes x ut.ns []).getD tgt false) ∧
      (∀ (x : Assignment n) (i : Nat), i < ut.ns.length →
        (evalOneNBPNodes x res.1.ns []).getD i false =
          (evalOneNBPNodes x ut.ns []).getD i false)
  | [], _, _ => by
      dsimp only [emitDummyChain]
      exact ⟨hut, htgt, by simp, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
  | v :: vs, hnd, hdisj => by
      obtain ⟨hv_vs, hnd_vs⟩ := List.nodup_cons.mp hnd
      have hdisj_vs : ∀ w ∈ vs, w ∉ ut.vsets.getD tgt ∅ :=
        fun w hw => hdisj w (List.mem_cons_of_mem _ hw)
      obtain ⟨hut', hc_lt, hvc, hlen', hv_old, hev_c, hev_old⟩ :=
        emitDummyChain_spec hut htgt hnd_vs hdisj_vs
      let ut' := (emitDummyChain ut tgt vs).1
      let c := (emitDummyChain ut tgt vs).2
      have hvc_notin : v ∉ ut'.vsets.getD c ∅ := by
        rw [hvc, Finset.mem_union]
        rintro (h1 | h2)
        · exact hv_vs (List.mem_toFinset.mp h1)
        · exact hdisj v List.mem_cons_self h2
      have hcomp : NodeCompat ut' (.branch v c c) (insert v (ut'.vsets.getD c ∅)) :=
        ⟨hc_lt, hc_lt, hvc_notin, hvc_notin, rfl, rfl⟩
      have hut'' := appendNode_wf hut' hcomp
      refine ⟨hut'', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [emitDummyChain]
        rw [List.length_append, List.length_singleton]
        exact Nat.lt_succ_self _
      · dsimp only [emitDummyChain]
        rw [← hut'.1, getD_snoc_last ut'.vsets _ ∅, hvc]
        ext w; simp
      · dsimp only [emitDummyChain]
        rw [List.length_append, List.length_singleton, hlen', List.length_cons]
        omega
      · intro i hi
        dsimp only [emitDummyChain]
        have hi' : i < ut'.vsets.length := by rw [hut'.1, hlen']; omega
        rw [getD_append_left ut'.vsets _ ∅ hi']
        exact hv_old i hi
      · intro x
        dsimp only [emitDummyChain]
        rw [evalOneNBPNodes_getD_snoc_last x ut'.ns (.branch v c c)]
        dsimp only [OneNBPNode.evalStep]
        rw [hev_c x]
        cases x v <;> rfl
      · intro x i hi
        dsimp only [emitDummyChain]
        have hi' : i < ut'.ns.length := by rw [hlen']; omega
        rw [evalOneNBPNodes_getD_append_left x ut'.ns _ hi']
        exact hev_old x i hi

private def varFilter {n : Nat} (p : Fin n → Bool) : List (Fin n) :=
  (List.finRange n).filter p

private theorem varFilter_nodup {n : Nat} (p : Fin n → Bool) : (varFilter p).Nodup :=
  (List.nodup_finRange n).filter p

private theorem varFilter_length_le {n : Nat} (p : Fin n → Bool) : (varFilter p).length ≤ n := by
  calc (varFilter p).length ≤ (List.finRange n).length := List.length_filter_le p _
    _ = n := List.length_finRange

private theorem mem_varFilter_iff {n : Nat} (p : Fin n → Bool) {v : Fin n} :
    v ∈ varFilter p ↔ p v = true := by
  simp [varFilter]

private theorem mem_toFinset_varFilter {n : Nat} (p : Fin n → Bool) {v : Fin n} :
    v ∈ (varFilter p).toFinset ↔ p v = true := by
  rw [List.mem_toFinset, mem_varFilter_iff]

/-- Bottom-up prefix translator building a uniform DAG up to the first `k` nodes of `N`. -/
def buildUnifPrefix {n : Nat} (N : OneNBP n) (k : Nat) : UnifTable n × List Nat :=
  match k with
  | 0 => (⟨[], []⟩, [])
  | k + 1 =>
      let (ut, imap) := buildUnifPrefix N k
      match N.nodes.getD k .falseSink with
      | .falseSink =>
          (⟨ut.ns ++ [.falseSink], ut.vsets ++ [∅]⟩, imap ++ [ut.ns.length])
      | .trueSink =>
          (⟨ut.ns ++ [.trueSink], ut.vsets ++ [∅]⟩, imap ++ [ut.ns.length])
      | .branch v lo hi =>
          let jLo := imap.getD lo 0
          let jHi := imap.getD hi 0
          let sLo := ut.vsets.getD jLo ∅
          let sHi := ut.vsets.getD jHi ∅
          let padLo := varFilter fun w => decide (w ∈ sHi ∧ w ∉ sLo)
          let padHi := varFilter fun w => decide (w ∈ sLo ∧ w ∉ sHi)
          let (ut₁, jLo') := emitDummyChain ut jLo padLo
          let (ut₂, jHi') := emitDummyChain ut₁ jHi padHi
          (⟨ut₂.ns ++ [.branch v jLo' jHi'],
            ut₂.vsets ++ [insert v (sLo ∪ sHi)]⟩, imap ++ [ut₂.ns.length])
      | .orNode iL iR =>
          let jL := imap.getD iL 0
          let jR := imap.getD iR 0
          let sL := ut.vsets.getD jL ∅
          let sR := ut.vsets.getD jR ∅
          let padL := varFilter fun w => decide (w ∈ sR ∧ w ∉ sL)
          let padR := varFilter fun w => decide (w ∈ sL ∧ w ∉ sR)
          let (ut₁, jL') := emitDummyChain ut jL padL
          let (ut₂, jR') := emitDummyChain ut₁ jR padR
          (⟨ut₂.ns ++ [.orNode jL' jR'],
            ut₂.vsets ++ [sL ∪ sR]⟩, imap ++ [ut₂.ns.length])

private theorem buildUnifPrefix_spec {n : Nat} {N : OneNBP n} (hwf : WellFormedOneNBP N = true) :
    ∀ k : Nat, k ≤ N.nodes.length →
      let (ut, imap) := buildUnifPrefix N k
      imap.length = k ∧
      UnifTableWF ut ∧
      ut.ns.length ≤ (2 * n + 1) * k ∧
      (∀ i < k, imap.getD i 0 < ut.ns.length) ∧
      (∀ i < k, ut.vsets.getD (imap.getD i 0) ∅ ⊆
        ((oneNBPQueriedRun [] N.nodes).getD i []).toFinset) ∧
      (∀ i < k, ∀ x : Assignment n,
        (evalOneNBPNodes x ut.ns []).getD (imap.getD i 0) false =
          (evalOneNBPNodes x N.nodes []).getD i false)
  | 0, _ =>
      ⟨rfl, unifTableWF_nil, Nat.le_refl 0,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | k + 1, hk => by
      obtain ⟨hilen, hut, hlen_le, himap_lt, hqsub, hev_eq⟩ :=
        buildUnifPrefix_spec hwf k (Nat.le_of_lt hk)
      let prev := buildUnifPrefix N k
      let ut := prev.1
      let imap := prev.2
      have hwf_k := (wellFormedOneNBP_iff.mp hwf).2 k hk
      have finishStep : ∀ (nd' : OneNBPNode n) (S' : Finset (Fin n)) (ut₂ : UnifTable n),
          UnifTableWF ut₂ → NodeCompat ut₂ nd' S' →
          ut₂.ns.length + 1 ≤ (2 * n + 1) * (k + 1) →
          (∀ i < k, imap.getD i 0 < ut₂.ns.length) →
          (∀ i < k, ut₂.vsets.getD (imap.getD i 0) ∅ = ut.vsets.getD (imap.getD i 0) ∅) →
          (∀ i < k, ∀ x, (evalOneNBPNodes x ut₂.ns []).getD (imap.getD i 0) false =
            (evalOneNBPNodes x ut.ns []).getD (imap.getD i 0) false) →
          S' ⊆ ((oneNBPQueriedRun [] N.nodes).getD k []).toFinset →
          (∀ x, nd'.evalStep x (evalOneNBPNodes x ut₂.ns []) =
            (evalOneNBPNodes x N.nodes []).getD k false) →
          let res := (⟨ut₂.ns ++ [nd'], ut₂.vsets ++ [S']⟩, imap ++ [ut₂.ns.length])
          res.2.length = k + 1 ∧
          UnifTableWF res.1 ∧
          res.1.ns.length ≤ (2 * n + 1) * (k + 1) ∧
          (∀ i < k + 1, res.2.getD i 0 < res.1.ns.length) ∧
          (∀ i < k + 1, res.1.vsets.getD (res.2.getD i 0) ∅ ⊆
            ((oneNBPQueriedRun [] N.nodes).getD i []).toFinset) ∧
          (∀ i < k + 1, ∀ x : Assignment n,
            (evalOneNBPNodes x res.1.ns []).getD (res.2.getD i 0) false =
              (evalOneNBPNodes x N.nodes []).getD i false) := by
        intro nd' S' ut₂ hut₂ hcomp hlen₂ himap₂ hv_old₂ hev_old₂ hS' hev_k
        refine ⟨by rw [List.length_append, List.length_singleton, hilen],
          appendNode_wf hut₂ hcomp, by simpa using hlen₂, ?_, ?_, ?_⟩
        · intro i hi
          rw [List.length_append, List.length_singleton]
          by_cases hik : i < k
          · rw [getD_append_left imap [ut₂.ns.length] 0 (hilen.symm ▸ hik)]
            exact Nat.lt_succ_of_lt (himap₂ i hik)
          · have hieq : i = k := by omega
            have hlast_imap : (imap ++ [ut₂.ns.length]).getD k 0 = ut₂.ns.length := by
              rw [← hilen]; exact getD_snoc_last imap ut₂.ns.length 0
            rw [hieq, hlast_imap]
            exact Nat.lt_succ_self _
        · intro i hi
          by_cases hik : i < k
          · rw [getD_append_left imap [ut₂.ns.length] 0 (hilen.symm ▸ hik)]
            have hj_lt : imap.getD i 0 < ut₂.vsets.length := by
              rw [hut₂.1]; exact himap₂ i hik
            rw [getD_append_left ut₂.vsets [S'] ∅ hj_lt, hv_old₂ i hik]
            exact hqsub i hik
          · have hieq : i = k := by omega
            have hlast_imap : (imap ++ [ut₂.ns.length]).getD k 0 = ut₂.ns.length := by
              rw [← hilen]; exact getD_snoc_last imap ut₂.ns.length 0
            rw [hieq, hlast_imap, ← hut₂.1, getD_snoc_last ut₂.vsets S' ∅]
            exact hS'
        · intro i hi x
          by_cases hik : i < k
          · rw [getD_append_left imap [ut₂.ns.length] 0 (hilen.symm ▸ hik)]
            rw [evalOneNBPNodes_getD_append_left x ut₂.ns [nd'] (himap₂ i hik)]
            rw [hev_old₂ i hik x]
            exact hev_eq i hik x
          · have hieq : i = k := by omega
            have hlast_imap : (imap ++ [ut₂.ns.length]).getD k 0 = ut₂.ns.length := by
              rw [← hilen]; exact getD_snoc_last imap ut₂.ns.length 0
            rw [hieq, hlast_imap]
            rw [evalOneNBPNodes_getD_snoc_last x ut₂.ns nd']
            exact hev_k x
      have hqueried_k :
          (oneNBPQueriedRun [] N.nodes).getD k [] =
            oneNBPNodeVars (oneNBPQueriedRun [] (N.nodes.take k)) (N.nodes.getD k .falseSink) ∧
          (oneNBPQueriedRun [] (N.nodes.take k)).length = k ∧
          ∀ j, j < k → (oneNBPQueriedRun [] (N.nodes.take k)).getD j [] =
            (oneNBPQueriedRun [] N.nodes).getD j [] := by
        have hsplit : N.nodes = N.nodes.take k ++
            (N.nodes.getD k .falseSink :: N.nodes.drop (k + 1)) := by
          have h1 := (List.take_append_drop k N.nodes).symm
          have hdrop : N.nodes.drop k = N.nodes[k] :: N.nodes.drop (k + 1) :=
            List.drop_eq_getElem_cons hk
          have hget : N.nodes.getD k .falseSink = N.nodes[k] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
          rw [hget, ← hdrop]; exact h1
        have htake_len : (N.nodes.take k).length = k := List.length_take_of_le (Nat.le_of_lt hk)
        have hpre_len : (oneNBPQueriedRun [] (N.nodes.take k)).length = k := by
          rw [oneNBPQueriedRun_length, List.length_nil, Nat.zero_add, htake_len]
        refine ⟨?_, hpre_len, fun j hj => ?_⟩
        · let prevQ := oneNBPQueriedRun [] (N.nodes.take k)
          let nd_k := N.nodes.getD k .falseSink
          let resQ := oneNBPQueriedRun (prevQ ++ [oneNBPNodeVars prevQ nd_k]) (N.nodes.drop (k + 1))
          have hsub_len : k < (prevQ ++ [oneNBPNodeVars prevQ nd_k]).length := by
            rw [List.length_append, List.length_singleton, hpre_len]; exact Nat.lt_succ_self k
          have hstepQ : (oneNBPQueriedRun [] N.nodes).getD k [] = resQ.getD k [] := by
            conv_lhs => rw [hsplit, oneNBPQueriedRun_append]
            rfl
          rw [hstepQ, List.getD_eq_getElem?_getD]
          have hpre := oneNBPQueriedRun_getElem?_prefix
            (prevQ ++ [oneNBPNodeVars prevQ nd_k]) (N.nodes.drop (k + 1)) hsub_len
          change resQ[k]? = _ at hpre
          rw [hpre, List.getElem?_append_right (Nat.le_of_eq hpre_len), hpre_len,
            Nat.sub_self, List.getElem?_cons_zero]
          rfl
        · conv_rhs => rw [hsplit]
          rw [oneNBPQueriedRun_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          exact congrArg (·.getD []) (oneNBPQueriedRun_getElem?_prefix
            (oneNBPQueriedRun [] (N.nodes.take k))
            (N.nodes.getD k .falseSink :: N.nodes.drop (k + 1))
            (hpre_len.symm ▸ hj)).symm
      have hlen_step : ut.ns.length + 1 ≤ (2 * n + 1) * (k + 1) := by
        have hle_ut : ut.ns.length ≤ (2 * n + 1) * k := hlen_le
        rw [Nat.mul_succ]; omega
      rcases hnd : N.nodes.getD k .falseSink with _ | _ | ⟨v, lo, hi⟩ | ⟨iL, iR⟩
      · simp only [buildUnifPrefix, hnd]
        refine finishStep .falseSink ∅ ut hut rfl hlen_step himap_lt (fun _ _ => rfl)
          (fun _ _ _ => rfl) (Finset.empty_subset _) (fun x => ?_)
        rw [evalOneNBPNodes_getD_step x hwf hk, hnd]; rfl
      · simp only [buildUnifPrefix, hnd]
        refine finishStep .trueSink ∅ ut hut rfl hlen_step himap_lt (fun _ _ => rfl)
          (fun _ _ _ => rfl) (Finset.empty_subset _) (fun x => ?_)
        rw [evalOneNBPNodes_getD_step x hwf hk, hnd]; rfl
      · rw [hnd] at hwf_k
        obtain ⟨hlo_k, hhi_k, hvlo, hvhi⟩ := hwf_k
        let jLo := imap.getD lo 0
        let jHi := imap.getD hi 0
        let sLo := ut.vsets.getD jLo ∅
        let sHi := ut.vsets.getD jHi ∅
        let padLo := varFilter fun w => decide (w ∈ sHi ∧ w ∉ sLo)
        let padHi := varFilter fun w => decide (w ∈ sLo ∧ w ∉ sHi)
        let res₁ := emitDummyChain ut jLo padLo
        let res₂ := emitDummyChain res₁.1 jHi padHi
        have hjLo_lt : jLo < ut.ns.length := himap_lt lo hlo_k
        have hjHi_lt : jHi < ut.ns.length := himap_lt hi hhi_k
        have hdisj₁ : ∀ w ∈ padLo, w ∉ ut.vsets.getD jLo ∅ := fun w hw => by
          rw [mem_varFilter_iff, decide_eq_true_eq] at hw; exact hw.2
        obtain ⟨hut₁, hjLo'_lt, hv₁, hlen₁, hv_old₁, hev_lo', hev_old₁⟩ :=
          emitDummyChain_spec hut hjLo_lt (varFilter_nodup _) hdisj₁
        have hjHi_lt₁ : jHi < res₁.1.ns.length := Nat.lt_of_lt_of_le hjHi_lt (by
          rw [show res₁.1.ns.length = ut.ns.length + padLo.length from hlen₁]
          exact Nat.le_add_right _ _)
        have hdisj₂ : ∀ w ∈ padHi, w ∉ res₁.1.vsets.getD jHi ∅ := fun w hw => by
          rw [hv_old₁ jHi hjHi_lt]
          rw [mem_varFilter_iff, decide_eq_true_eq] at hw; exact hw.2
        obtain ⟨hut₂, hjHi'_lt, hv₂, hlen₂, hv_old₂, hev_hi', hev_old₂⟩ :=
          emitDummyChain_spec hut₁ hjHi_lt₁ (varFilter_nodup _) hdisj₂
        have hjLo'_lt₂ : res₁.2 < res₂.1.ns.length := Nat.lt_of_lt_of_le hjLo'_lt (by
          rw [show res₂.1.ns.length = res₁.1.ns.length + padHi.length from hlen₂]
          exact Nat.le_add_right _ _)
        have h_sLo_sub : sLo ⊆ ((oneNBPQueriedRun [] N.nodes).getD lo []).toFinset := hqsub lo hlo_k
        have h_sHi_sub : sHi ⊆ ((oneNBPQueriedRun [] N.nodes).getD hi []).toFinset := hqsub hi hhi_k
        have hv_notin_lo : v ∉ sLo := fun h => hvlo (List.mem_toFinset.mp (h_sLo_sub h))
        have hv_notin_hi : v ∉ sHi := fun h => hvhi (List.mem_toFinset.mp (h_sHi_sub h))
        have h_v1_eq : res₂.1.vsets.getD res₁.2 ∅ = sLo ∪ sHi := by
          rw [hv_old₂ res₁.2 hjLo'_lt, hv₁]
          ext w
          simp only [Finset.mem_union, mem_toFinset_varFilter, decide_eq_true_eq]
          tauto
        have h_v2_eq : res₂.1.vsets.getD res₂.2 ∅ = sLo ∪ sHi := by
          rw [hv₂, hv_old₁ jHi hjHi_lt]
          ext w
          simp only [Finset.mem_union, mem_toFinset_varFilter, decide_eq_true_eq]
          tauto
        have hcompat : NodeCompat res₂.1 (.branch v res₁.2 res₂.2) (insert v (sLo ∪ sHi)) := by
          refine ⟨hjLo'_lt₂, hjHi'_lt, ?_, ?_, ?_, ?_⟩
          · rw [h_v1_eq, Finset.mem_union]; rintro (h | h) <;> contradiction
          · rw [h_v2_eq, Finset.mem_union]; rintro (h | h) <;> contradiction
          · rw [h_v1_eq, h_v2_eq]
          · rw [h_v1_eq]
        have hlen_bound : res₂.1.ns.length + 1 ≤ (2 * n + 1) * (k + 1) := by
          have hp1 := varFilter_length_le (fun w : Fin n => decide (w ∈ sHi ∧ w ∉ sLo))
          have hp2 := varFilter_length_le (fun w : Fin n => decide (w ∈ sLo ∧ w ∉ sHi))
          have hle_ut : ut.ns.length ≤ (2 * n + 1) * k := hlen_le
          have hr1 : res₁.1.ns.length = ut.ns.length + padLo.length := hlen₁
          have hr2 : res₂.1.ns.length = res₁.1.ns.length + padHi.length := hlen₂
          have hp1' : padLo.length ≤ n := hp1
          have hp2' : padHi.length ≤ n := hp2
          calc res₂.1.ns.length + 1
              = ut.ns.length + padLo.length + padHi.length + 1 := by omega
            _ ≤ (2 * n + 1) * k + n + n + 1 := by omega
            _ = (2 * n + 1) * (k + 1) := by ring
        have hS_sub : insert v (sLo ∪ sHi) ⊆ ((oneNBPQueriedRun [] N.nodes).getD k []).toFinset := by
          rw [hqueried_k.1, hnd]
          dsimp only [oneNBPNodeVars]
          intro w hw
          rw [List.mem_toFinset]
          rcases Finset.mem_insert.mp hw with rfl | hwU
          · exact List.mem_cons_self
          · refine List.mem_cons_of_mem _ (List.mem_append.mpr ?_)
            rcases Finset.mem_union.mp hwU with hL | hR
            · left; rw [hqueried_k.2.2 lo hlo_k]; exact List.mem_toFinset.mp (h_sLo_sub hL)
            · right; rw [hqueried_k.2.2 hi hhi_k]; exact List.mem_toFinset.mp (h_sHi_sub hR)
        simp only [buildUnifPrefix, hnd]
        refine finishStep (.branch v res₁.2 res₂.2) (insert v (sLo ∪ sHi)) res₂.1 hut₂ hcompat
          hlen_bound
          (fun i hik => Nat.lt_of_lt_of_le (himap_lt i hik) (by
            have h1 : ut.ns.length ≤ res₁.1.ns.length := by
              rw [hlen₁]; exact Nat.le_add_right _ _
            have h2 : res₁.1.ns.length ≤ res₂.1.ns.length := by
              rw [hlen₂]; exact Nat.le_add_right _ _
            exact Nat.le_trans h1 h2))
          (fun i hik => by
            have hilt1 : imap.getD i 0 < res₁.1.ns.length := Nat.lt_of_lt_of_le (himap_lt i hik)
              (by rw [show res₁.1.ns.length = ut.ns.length + padLo.length from hlen₁]; exact Nat.le_add_right _ _)
            rw [hv_old₂ _ hilt1]
            exact hv_old₁ _ (himap_lt i hik))
          (fun i hik x => by
            have hilt1 : imap.getD i 0 < res₁.1.ns.length := Nat.lt_of_lt_of_le (himap_lt i hik)
              (by rw [show res₁.1.ns.length = ut.ns.length + padLo.length from hlen₁]; exact Nat.le_add_right _ _)
            rw [hev_old₂ x _ hilt1]
            exact hev_old₁ x _ (himap_lt i hik))
          hS_sub (fun x => ?_)
        dsimp only [OneNBPNode.evalStep]
        rw [evalOneNBPNodes_getD_step x hwf hk, hnd]
        dsimp only [OneNBPNode.evalStep]
        rw [hev_old₂ x res₁.2 hjLo'_lt, hev_lo' x, hev_hi' x, hev_old₁ x jHi hjHi_lt,
          hev_eq lo hlo_k x, hev_eq hi hhi_k x]
      · rw [hnd] at hwf_k
        obtain ⟨hiL_k, hiR_k⟩ := hwf_k
        let jL := imap.getD iL 0
        let jR := imap.getD iR 0
        let sL := ut.vsets.getD jL ∅
        let sR := ut.vsets.getD jR ∅
        let padL := varFilter fun w => decide (w ∈ sR ∧ w ∉ sL)
        let padR := varFilter fun w => decide (w ∈ sL ∧ w ∉ sR)
        let res₁ := emitDummyChain ut jL padL
        let res₂ := emitDummyChain res₁.1 jR padR
        have hjL_lt : jL < ut.ns.length := himap_lt iL hiL_k
        have hjR_lt : jR < ut.ns.length := himap_lt iR hiR_k
        have hdisj₁ : ∀ w ∈ padL, w ∉ ut.vsets.getD jL ∅ := fun w hw => by
          rw [mem_varFilter_iff, decide_eq_true_eq] at hw; exact hw.2
        obtain ⟨hut₁, hjL'_lt, hv₁, hlen₁, hv_old₁, hev_L', hev_old₁⟩ :=
          emitDummyChain_spec hut hjL_lt (varFilter_nodup _) hdisj₁
        have hjR_lt₁ : jR < res₁.1.ns.length := Nat.lt_of_lt_of_le hjR_lt (by
          rw [show res₁.1.ns.length = ut.ns.length + padL.length from hlen₁]
          exact Nat.le_add_right _ _)
        have hdisj₂ : ∀ w ∈ padR, w ∉ res₁.1.vsets.getD jR ∅ := fun w hw => by
          rw [hv_old₁ jR hjR_lt]
          rw [mem_varFilter_iff, decide_eq_true_eq] at hw; exact hw.2
        obtain ⟨hut₂, hjR'_lt, hv₂, hlen₂, hv_old₂, hev_R', hev_old₂⟩ :=
          emitDummyChain_spec hut₁ hjR_lt₁ (varFilter_nodup _) hdisj₂
        have hjL'_lt₂ : res₁.2 < res₂.1.ns.length := Nat.lt_of_lt_of_le hjL'_lt (by
          rw [show res₂.1.ns.length = res₁.1.ns.length + padR.length from hlen₂]
          exact Nat.le_add_right _ _)
        have h_sL_sub : sL ⊆ ((oneNBPQueriedRun [] N.nodes).getD iL []).toFinset := hqsub iL hiL_k
        have h_sR_sub : sR ⊆ ((oneNBPQueriedRun [] N.nodes).getD iR []).toFinset := hqsub iR hiR_k
        have h_v1_eq : res₂.1.vsets.getD res₁.2 ∅ = sL ∪ sR := by
          rw [hv_old₂ res₁.2 hjL'_lt, hv₁]
          ext w
          simp only [Finset.mem_union, mem_toFinset_varFilter, decide_eq_true_eq]
          tauto
        have h_v2_eq : res₂.1.vsets.getD res₂.2 ∅ = sL ∪ sR := by
          rw [hv₂, hv_old₁ jR hjR_lt]
          ext w
          simp only [Finset.mem_union, mem_toFinset_varFilter, decide_eq_true_eq]
          tauto
        have hcompat : NodeCompat res₂.1 (.orNode res₁.2 res₂.2) (sL ∪ sR) :=
          ⟨hjL'_lt₂, hjR'_lt, by rw [h_v1_eq, h_v2_eq], h_v1_eq.symm⟩
        have hlen_bound : res₂.1.ns.length + 1 ≤ (2 * n + 1) * (k + 1) := by
          have hp1 := varFilter_length_le (fun w : Fin n => decide (w ∈ sR ∧ w ∉ sL))
          have hp2 := varFilter_length_le (fun w : Fin n => decide (w ∈ sL ∧ w ∉ sR))
          have hle_ut : ut.ns.length ≤ (2 * n + 1) * k := hlen_le
          have hr1 : res₁.1.ns.length = ut.ns.length + padL.length := hlen₁
          have hr2 : res₂.1.ns.length = res₁.1.ns.length + padR.length := hlen₂
          have hp1' : padL.length ≤ n := hp1
          have hp2' : padR.length ≤ n := hp2
          calc res₂.1.ns.length + 1
              = ut.ns.length + padL.length + padR.length + 1 := by omega
            _ ≤ (2 * n + 1) * k + n + n + 1 := by omega
            _ = (2 * n + 1) * (k + 1) := by ring
        have hS_sub : sL ∪ sR ⊆ ((oneNBPQueriedRun [] N.nodes).getD k []).toFinset := by
          rw [hqueried_k.1, hnd]
          dsimp only [oneNBPNodeVars]
          intro w hw
          rw [List.mem_toFinset, List.mem_append]
          rcases Finset.mem_union.mp hw with hL | hR
          · left; rw [hqueried_k.2.2 iL hiL_k]; exact List.mem_toFinset.mp (h_sL_sub hL)
          · right; rw [hqueried_k.2.2 iR hiR_k]; exact List.mem_toFinset.mp (h_sR_sub hR)
        simp only [buildUnifPrefix, hnd]
        refine finishStep (.orNode res₁.2 res₂.2) (sL ∪ sR) res₂.1 hut₂ hcompat hlen_bound
          (fun i hik => Nat.lt_of_lt_of_le (himap_lt i hik) (by
            have h1 : ut.ns.length ≤ res₁.1.ns.length := by
              rw [hlen₁]; exact Nat.le_add_right _ _
            have h2 : res₁.1.ns.length ≤ res₂.1.ns.length := by
              rw [hlen₂]; exact Nat.le_add_right _ _
            exact Nat.le_trans h1 h2))
          (fun i hik => by
            have hilt1 : imap.getD i 0 < res₁.1.ns.length := Nat.lt_of_lt_of_le (himap_lt i hik)
              (by rw [show res₁.1.ns.length = ut.ns.length + padL.length from hlen₁]; exact Nat.le_add_right _ _)
            rw [hv_old₂ _ hilt1]
            exact hv_old₁ _ (himap_lt i hik))
          (fun i hik x => by
            have hilt1 : imap.getD i 0 < res₁.1.ns.length := Nat.lt_of_lt_of_le (himap_lt i hik)
              (by rw [show res₁.1.ns.length = ut.ns.length + padL.length from hlen₁]; exact Nat.le_add_right _ _)
            rw [hev_old₂ x _ hilt1]
            exact hev_old₁ x _ (himap_lt i hik))
          hS_sub (fun x => ?_)
        dsimp only [OneNBPNode.evalStep]
        rw [evalOneNBPNodes_getD_step x hwf hk, hnd]
        dsimp only [OneNBPNode.evalStep]
        rw [hev_old₂ x res₁.2 hjL'_lt, hev_L' x, hev_R' x, hev_old₁ x jR hjR_lt,
          hev_eq iL hiL_k x, hev_eq iR hiR_k x]

/-- Constructive Okol'nishnikova `[5]` syntactic uniformizer compiling any `WellFormedOneNBP N`
into a uniform read-once `OneNBP n` where every trace reads all variables in `Finset.univ`. -/
def uniformizeOneNBP {n : Nat} (N : OneNBP n) : OneNBP n :=
  let (ut, imap) := buildUnifPrefix N N.nodes.length
  let jR := imap.getD N.root 0
  let sR := ut.vsets.getD jR ∅
  let padRoot := varFilter fun w => decide (w ∉ sR)
  let (utF, newRoot) := emitDummyChain ut jR padRoot
  { nodes := utF.ns, root := newRoot }

/-- Uniform syntactic trace invariance (`IsUniformTraceOneNBP U`): every node `u < U.size` has a
unique fixed set of suffix variables across all `u → trueSink` traces, equal to `Finset.univ` at
`U.root`. -/
def IsUniformTraceOneNBP {n : Nat} (U : OneNBP n) : Prop :=
  ∃ nodeVars : Nat → Finset (Fin n),
    nodeVars U.root = Finset.univ ∧
    ∀ (u : Nat), u < U.nodes.length →
      ∀ {qs : List (Fin n)}, OneNBPTrace U u qs → qs.toFinset = nodeVars u

/-- Specification of `uniformizeOneNBP N`: preserves `WellFormedOneNBP` and `evalOneNBP`, blows up
size by at most `(3 * n + 1) * N.size`, and satisfies `IsUniformTraceOneNBP`. -/
theorem uniformizeOneNBP_spec {n : Nat} {N : OneNBP n} (hwf : WellFormedOneNBP N = true) :
    let U := uniformizeOneNBP N
    WellFormedOneNBP U = true ∧
    (∀ x : Assignment n, evalOneNBP U x = evalOneNBP N x) ∧
    U.size ≤ (3 * n + 1) * N.size ∧
    IsUniformTraceOneNBP U := by
  have hroot_lt : N.root < N.nodes.length := (wellFormedOneNBP_iff.mp hwf).1
  obtain ⟨_, hut, hlen_le, himap_lt, _, hev_eq⟩ :=
    buildUnifPrefix_spec hwf N.nodes.length (Nat.le_refl _)
  let ut := (buildUnifPrefix N N.nodes.length).1
  let imap := (buildUnifPrefix N N.nodes.length).2
  let jR := imap.getD N.root 0
  let sR := ut.vsets.getD jR ∅
  let padRoot := varFilter fun w => decide (w ∉ sR)
  have hjR_lt : jR < ut.ns.length := himap_lt N.root hroot_lt
  have hdisj : ∀ w ∈ padRoot, w ∉ ut.vsets.getD jR ∅ := fun w hw => by
    rw [mem_varFilter_iff, decide_eq_true_eq] at hw; exact hw
  obtain ⟨hutF, hrootF_lt, hvF, hlenF, _, hevF, _⟩ :=
    emitDummyChain_spec hut hjR_lt (varFilter_nodup _) hdisj
  have hwfF : WellFormedOneNBP (uniformizeOneNBP N) = true :=
    wellFormedOneNBP_of_nodesWF hutF.2.1 hrootF_lt
  have hevalF : ∀ x : Assignment n, evalOneNBP (uniformizeOneNBP N) x = evalOneNBP N x := by
    intro x
    dsimp only [evalOneNBP, uniformizeOneNBP]
    rw [hevF x, hev_eq N.root hroot_lt x]
  have hsizeF : (uniformizeOneNBP N).size ≤ (3 * n + 1) * N.size := by
    dsimp only [OneNBP.size, uniformizeOneNBP]
    have hp := varFilter_length_le (fun w : Fin n => decide (w ∉ sR))
    have hNpos : 1 ≤ N.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hroot_lt
    calc (emitDummyChain ut jR padRoot).1.ns.length
        = ut.ns.length + padRoot.length := hlenF
      _ ≤ (2 * n + 1) * N.nodes.length + n := Nat.add_le_add hlen_le hp
      _ ≤ (2 * n + 1) * N.nodes.length + n * N.nodes.length := by
            have := Nat.mul_le_mul_left n hNpos; omega
      _ = (3 * n + 1) * N.nodes.length := by ring
  have huniF : IsUniformTraceOneNBP (uniformizeOneNBP N) := by
    refine ⟨fun u => (emitDummyChain ut jR padRoot).1.vsets.getD u ∅, ?_, ?_⟩
    · dsimp only [uniformizeOneNBP]
      rw [hvF]
      ext w
      simp only [Finset.mem_union, List.mem_toFinset, mem_varFilter_iff, decide_eq_true_eq,
        Finset.mem_univ, iff_true]
      exact (Classical.em _).symm
    · intro u hu qs tr
      exact hutF.2.2.2 u (emitDummyChain ut jR padRoot).2 hu tr
  exact ⟨hwfF, hevalF, hsizeF, huniF⟩

/-- Every root-to-sink trace in an `IsUniformTraceOneNBP` queries all `n` variables once. -/
theorem IsUniformTraceOneNBP.root_trace_vars_eq_univ {n : Nat} {U : OneNBP n}
    (hwf : WellFormedOneNBP U = true) (huni : IsUniformTraceOneNBP U)
    {qs : List (Fin n)} (tr : OneNBPTrace U U.root qs) :
    qs.toFinset = Finset.univ ∧ qs.Nodup ∧ qs.length = n := by
  obtain ⟨nodeVars, hroot, htr⟩ := huni
  have huniv : qs.toFinset = Finset.univ := by
    have := htr U.root (wellFormedOneNBP_iff.mp hwf).1 tr
    rwa [hroot] at this
  have hnd : qs.Nodup := (trace_vars_subset_and_nodup hwf tr).2
  have hlen : qs.length = n := by
    rw [← List.toFinset_card_of_nodup hnd, huniv, Finset.card_univ, Fintype.card_fin]
  exact ⟨huniv, hnd, hlen⟩

/-- **Proposition 1 (`prop1_uniformOneNBP_path_vars_eq`):** In any uniform read-once `1-NBP`
(`IsUniformTraceOneNBP U`), any two paths `P₁, P₂` from node `u` to node `v` (where `v` reaches
a sink) query the exact same set of variables: `Var(P₁) = Var(P₂)`. -/
theorem prop1_uniformOneNBP_path_vars_eq {n : Nat} {U : OneNBP n}
    (hwf : WellFormedOneNBP U = true) (huni : IsUniformTraceOneNBP U)
    {u v : Nat} (hu : u < U.nodes.length) {qs₁ qs₂ qsS : List (Fin n)}
    (P₁ : OneNBPPrefix U u v qs₁) (P₂ : OneNBPPrefix U u v qs₂)
    (suf : OneNBPTrace U v qsS) :
    qs₁.toFinset = qs₂.toFinset := by
  obtain ⟨nodeVars, _, htr⟩ := huni
  have ht₁ := P₁.concatTrace suf
  have ht₂ := P₂.concatTrace suf
  have hnd₁ := (trace_vars_subset_and_nodup hwf ht₁).2
  have hnd₂ := (trace_vars_subset_and_nodup hwf ht₂).2
  have hd₁ : Disjoint qs₁.toFinset qsS.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx₁ hxS
    exact List.disjoint_of_nodup_append hnd₁ (List.mem_toFinset.mp hx₁) (List.mem_toFinset.mp hxS)
  have hd₂ : Disjoint qs₂.toFinset qsS.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx₂ hxS
    exact List.disjoint_of_nodup_append hnd₂ (List.mem_toFinset.mp hx₂) (List.mem_toFinset.mp hxS)
  have heq : qs₁.toFinset ∪ qsS.toFinset = qs₂.toFinset ∪ qsS.toFinset := by
    have e₁ := htr u hu ht₁
    have e₂ := htr u hu ht₂
    simp only [List.toFinset_append] at e₁ e₂
    exact e₁.trans e₂.symm
  ext x
  have hx := Finset.ext_iff.mp heq x
  simp only [Finset.mem_union] at hx
  constructor
  · intro hx1
    have hxn : x ∉ qsS.toFinset := Finset.disjoint_left.mp hd₁ hx1
    exact (hx.mp (Or.inl hx1)).resolve_right hxn
  · intro hx2
    have hxn : x ∉ qsS.toFinset := Finset.disjoint_left.mp hd₂ hx2
    exact (hx.mpr (Or.inl hx2)).resolve_right hxn

/-- Every prefix-suffix split `(U.root → mid, mid → trueSink)` in a uniform `1-NBP` induces a
node-unique bipartition `(L_mid, L_midᶜ)` determined solely by `mid`. -/
theorem uniformOneNBP_split_sets_unique {n : Nat} {U : OneNBP n}
    (hwf : WellFormedOneNBP U = true) (huni : IsUniformTraceOneNBP U)
    {mid : Nat} {qs₁ qs₂ qs₁' qs₂' : List (Fin n)}
    (pre : OneNBPPrefix U U.root mid qs₁) (suf : OneNBPTrace U mid qs₂)
    (pre' : OneNBPPrefix U U.root mid qs₁') (suf' : OneNBPTrace U mid qs₂') :
    qs₁.toFinset = qs₁'.toFinset ∧ qs₂.toFinset = qs₂'.toFinset := by
  have hroot := (wellFormedOneNBP_iff.mp hwf).1
  have h1 := prop1_uniformOneNBP_path_vars_eq hwf huni hroot pre pre' suf
  have hu₁ := (huni.root_trace_vars_eq_univ hwf (pre.concatTrace suf)).1
  have hu₂ := (huni.root_trace_vars_eq_univ hwf (pre'.concatTrace suf')).1
  have hnd₁ := (trace_vars_subset_and_nodup hwf (pre.concatTrace suf)).2
  have hnd₂ := (trace_vars_subset_and_nodup hwf (pre'.concatTrace suf')).2
  have hd₁ : Disjoint qs₁.toFinset qs₂.toFinset := Finset.disjoint_left.mpr fun x h1 h2 =>
    List.disjoint_of_nodup_append hnd₁ (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hd₂ : Disjoint qs₁'.toFinset qs₂'.toFinset := Finset.disjoint_left.mpr fun x h1 h2 =>
    List.disjoint_of_nodup_append hnd₂ (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  refine ⟨h1, ?_⟩
  ext x
  have h1u : x ∈ qs₁.toFinset ∨ x ∈ qs₂.toFinset := by
    have := Finset.ext_iff.mp hu₁ x
    simpa [List.toFinset_append] using this.mpr (Finset.mem_univ x)
  have h2u : x ∈ qs₁'.toFinset ∨ x ∈ qs₂'.toFinset := by
    have := Finset.ext_iff.mp hu₂ x
    simpa [List.toFinset_append] using this.mpr (Finset.mem_univ x)
  constructor
  · intro hx2
    have hxn1 : x ∉ qs₁.toFinset := Finset.disjoint_right.mp hd₁ hx2
    rw [h1] at hxn1
    exact h2u.resolve_left hxn1
  · intro hx2'
    have hxn1' : x ∉ qs₁'.toFinset := Finset.disjoint_right.mp hd₂ hx2'
    rw [← h1] at hxn1'
    exact h1u.resolve_left hxn1'

/-! ## Section 2: `Prop 2` & `Theorem 5` (Single-Bottleneck `1-NBP` Lower Bound) -/

/-- **Proposition 2 (`prop2_separated_matching_forced`):** Let `F ⊆ ϕ(G)` be represented by `U`
(`WellFormedOneNBP U`), let `W` be a set of assignments passing through a fixed node `mid` via
prefixes `pre` / suffixes `suf` separating every edge of matching `M` across `(L, Lᶜ)`. Then there
exists a vertex cover `X` choosing one endpoint per edge of `M` (`|X| = |M|`) forced to `1` on
every `x ∈ W`. -/
theorem prop2_separated_matching_forced {G : SGraph} {U : OneNBP G.numV}
    (hwf : WellFormedOneNBP U = true)
    (hFsub : ∀ x : Assignment G.numV, evalOneNBP U x = true → (phiCNF G).eval x = true)
    {W : Assignment G.numV → Prop} {mid : Nat} {L : Finset (Fin G.numV)}
    (qs1Of : ∀ x, W x → List (Fin G.numV)) (qs2Of : ∀ x, W x → List (Fin G.numV))
    (preOf : ∀ x (hx : W x), OneNBPPrefix U U.root mid (qs1Of x hx))
    (sufOf : ∀ x (hx : W x), OneNBPTrace U mid (qs2Of x hx))
    (hpre_acc : ∀ x (hx : W x), (preOf x hx).accepts x = true)
    (hsuf_acc : ∀ x (hx : W x), (sufOf x hx).accepts x = true)
    (hsep1 : ∀ x (hx : W x), ∀ v ∈ qs1Of x hx, v ∈ L)
    (hsep2 : ∀ x (hx : W x), ∀ v ∈ qs2Of x hx, v ∉ L)
    {M : List (Fin G.numV × Fin G.numV)} (hM : IsMatching G M)
    (hMsep : ∀ e ∈ M, (e.1 ∈ L ∧ e.2 ∉ L) ∨ (e.2 ∈ L ∧ e.1 ∉ L)) :
    ∃ X : Finset (Fin G.numV),
      X.card = M.length ∧
      (∀ e ∈ M, e.1 ∈ X ∨ e.2 ∈ X) ∧
      ∀ x : Assignment G.numV, W x → ∀ v ∈ X, x v = true := by
  classical
  have hsplice : ∀ {x₁ : Assignment G.numV} (hx₁ : W x₁)
      {x₂ : Assignment G.numV} (hx₂ : W x₂),
      evalOneNBP U (fun v => if v ∈ L then x₁ v else x₂ v) = true := by
    intro x₁ hx₁ x₂ hx₂
    let x_mix : Assignment G.numV := fun v => if v ∈ L then x₁ v else x₂ v
    have hp : (preOf x₁ hx₁).accepts x_mix = true := by
      have hag := OneNBPPrefix.accepts_of_agree_on (preOf x₁ hx₁) (x₁ := x_mix) (x₂ := x₁)
        fun v hv => by simp [x_mix, hsep1 x₁ hx₁ v hv]
      exact hag.trans (hpre_acc x₁ hx₁)
    have hs : (sufOf x₂ hx₂).accepts x_mix = true := by
      have hag := OneNBPTrace.accepts_of_agree_on (sufOf x₂ hx₂) (x₁ := x_mix) (x₂ := x₂)
        fun v hv => by simp [x_mix, hsep2 x₂ hx₂ v hv]
      exact hag.trans (hsuf_acc x₂ hx₂)
    have hacc : ((preOf x₁ hx₁).concatTrace (sufOf x₂ hx₂)).accepts x_mix = true := by
      rw [OneNBPPrefix.concatTrace_accepts, hp, hs]; rfl
    exact trace_accepts_imp_eval hwf _ hacc
  have hforced_edge : ∀ e ∈ M,
      (∀ x : Assignment G.numV, W x → x e.1 = true) ∨
      (∀ x : Assignment G.numV, W x → x e.2 = true) := by
    intro e he
    by_contra hboth
    rw [not_or] at hboth
    obtain ⟨h1, h2⟩ := hboth
    push Not at h1 h2
    obtain ⟨x₁, hx₁, hxe1⟩ := h1
    obtain ⟨x₂, hx₂, hxe2⟩ := h2
    have hfe1 : x₁ e.1 = false := Bool.eq_false_iff.mpr hxe1
    have hfe2 : x₂ e.2 = false := Bool.eq_false_iff.mpr hxe2
    have hadj : G.adj e.1 e.2 = true := (hM.1 e he).2
    rcases hMsep e he with ⟨he1L, he2nL⟩ | ⟨he2L, he1nL⟩
    · let x_mix : Assignment G.numV := fun v => if v ∈ L then x₁ v else x₂ v
      have hev := hFsub x_mix (hsplice hx₁ hx₂)
      have hc := (phiCNF_eval_eq_true_iff G x_mix).mp hev e.1 e.2 hadj
      simp [x_mix, he1L, he2nL, hfe1, hfe2] at hc
    · let x_mix : Assignment G.numV := fun v => if v ∈ L then x₂ v else x₁ v
      have hev := hFsub x_mix (hsplice hx₂ hx₁)
      have hc := (phiCNF_eval_eq_true_iff G x_mix).mp hev e.1 e.2 hadj
      simp [x_mix, he1nL, he2L, hfe1, hfe2] at hc
  let pickV : Fin G.numV × Fin G.numV → Fin G.numV := fun e =>
    if ∀ x : Assignment G.numV, W x → x e.1 = true then e.1 else e.2
  let xs : List (Fin G.numV) := M.map pickV
  have hnd_xs : xs.Nodup := by
    have hsub : ∀ l : List (Fin G.numV × Fin G.numV),
        (l.flatMap fun e => [e.1, e.2]).Nodup → (l.map pickV).Nodup := by
      intro l hl
      induction l with
      | nil => simp
      | cons e ls ih =>
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at hl
          rw [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hl.2.2⟩
          intro hmem
          obtain ⟨e', he', heq⟩ := List.mem_map.mp hmem
          have hpick_in : ∀ p : Fin G.numV × Fin G.numV, pickV p = p.1 ∨ pickV p = p.2 := by
            intro p; dsimp only [pickV]; split_ifs <;> simp
          have hmem_flat : pickV e' ∈ ls.flatMap fun p => [p.1, p.2] := by
            refine List.mem_flatMap.mpr ⟨e', he', ?_⟩
            rcases hpick_in e' with h | h <;> simp [h]
          rcases hpick_in e with h1 | h2
          · rw [h1] at heq; rw [heq] at hmem_flat; exact hl.1 (List.mem_cons_of_mem _ hmem_flat)
          · rw [h2] at heq; rw [heq] at hmem_flat; exact hl.2.1 hmem_flat
    exact hsub M hM.2
  refine ⟨xs.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnd_xs, List.length_map]
  · intro e he
    dsimp only [xs]
    have hm : pickV e ∈ List.map pickV M := List.mem_map.mpr ⟨e, he, rfl⟩
    by_cases hc : ∀ x : Assignment G.numV, W x → x e.1 = true
    · left; rw [List.mem_toFinset]
      have hpe : pickV e = e.1 := by dsimp only [pickV]; split_ifs; rfl
      rwa [hpe] at hm
    · right; rw [List.mem_toFinset]
      have hpe : pickV e = e.2 := by dsimp only [pickV]; split_ifs; rfl
      rwa [hpe] at hm
  · intro x hx v hv
    rw [List.mem_toFinset] at hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    dsimp only [pickV]
    split_ifs with h1
    · exact h1 x hx
    · exact (hforced_edge e he).resolve_left h1 x hx

/-- Helper absorbing `4 * (3 * n + 1)` inside `2 ^ (k * Nat.log 2 n / C)` cleanly in `Nat`. -/
theorem nat_pow_div_lower_from_two_pow {C k n sz : Nat} (hC : 0 < C)
    (hk : 16 * C ≤ k) (hn : 13 ≤ n)
    (hle : 2 ^ (k * Nat.log 2 n / C) ≤ 4 * (3 * n + 1) * sz) :
    n ^ (k / (4 * C)) ≤ sz := by
  have hlog_ge : 3 ≤ Nat.log 2 n := by
    have h23 : 2 ^ 3 ≤ n := by omega
    exact Nat.le_log_of_pow_le (by decide) h23
  have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hn_sq_le_pow : n ^ 2 ≤ 2 ^ (3 * Nat.log 2 n) := by
    have h2 : n ^ 2 < (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_lt_pow_left hn_lt (by omega)
    have h3 : (2 ^ (Nat.log 2 n + 1)) ^ 2 ≤ 2 ^ (3 * Nat.log 2 n) := by
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans (Nat.le_of_lt h2) h3
  have h4n_le_nsq : 4 * (3 * n + 1) ≤ n ^ 2 := by
    rw [Nat.pow_two]; nlinarith
  have hle_nsq : 2 ^ (k * Nat.log 2 n / C) ≤ sz * n ^ 2 := by
    rw [Nat.mul_comm sz (n ^ 2)]
    exact le_trans hle (Nat.mul_le_mul_right sz h4n_le_nsq)
  let r := k / (4 * C)
  have hr_exp : r * (Nat.log 2 n + 1) + 3 * Nat.log 2 n ≤ k * Nat.log 2 n / C := by
    have hr1 : r * (Nat.log 2 n + 1) ≤ r * (2 * Nat.log 2 n) :=
      Nat.mul_le_mul_left r (by omega)
    have hr2 : r * (2 * Nat.log 2 n) ≤ k * Nat.log 2 n / (2 * C) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have hm1 : r * (4 * C) ≤ k := Nat.div_mul_le_self k (4 * C)
      calc r * (2 * Nat.log 2 n) * (2 * C)
          = (r * (4 * C)) * Nat.log 2 n := by ring
        _ ≤ k * Nat.log 2 n := Nat.mul_le_mul_right _ hm1
    have hhalf : 2 * (k * Nat.log 2 n / (2 * C)) ≤ k * Nat.log 2 n / C := by
      rw [Nat.le_div_iff_mul_le hC]
      have hm2 : (k * Nat.log 2 n / (2 * C)) * (2 * C) ≤ k * Nat.log 2 n :=
        Nat.div_mul_le_self _ _
      linarith [show 2 * (k * Nat.log 2 n / (2 * C)) * C =
        (k * Nat.log 2 n / (2 * C)) * (2 * C) by ring]
    have h3log : 3 * Nat.log 2 n ≤ k * Nat.log 2 n / (2 * C) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      have h6 : 6 * C ≤ k := by omega
      calc 3 * Nat.log 2 n * (2 * C) = (6 * C) * Nat.log 2 n := by ring
        _ ≤ k * Nat.log 2 n := Nat.mul_le_mul_right _ h6
    omega
  have hpow_tot : n ^ r * n ^ 2 ≤ 2 ^ (k * Nat.log 2 n / C) := by
    have hn_r : n ^ r ≤ 2 ^ (r * (Nat.log 2 n + 1)) := by
      have h1 : n ^ r ≤ (2 ^ (Nat.log 2 n + 1)) ^ r := Nat.pow_le_pow_left (Nat.le_of_lt hn_lt) r
      rwa [← Nat.pow_mul, Nat.mul_comm] at h1
    calc n ^ r * n ^ 2
        ≤ 2 ^ (r * (Nat.log 2 n + 1)) * 2 ^ (3 * Nat.log 2 n) :=
          Nat.mul_le_mul hn_r hn_sq_le_pow
      _ = 2 ^ (r * (Nat.log 2 n + 1) + 3 * Nat.log 2 n) := (Nat.pow_add _ _ _).symm
      _ ≤ 2 ^ (k * Nat.log 2 n / C) := Nat.pow_le_pow_right (by omega) hr_exp
  have hnsq_pos : 0 < n ^ 2 := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right (le_trans hpow_tot hle_nsq) hnsq_pos

/-- Explicit constant `D₅ = 180 * B(6)` for single-bottleneck `Theorem 5`. -/
def theorem5Divisor : Nat := 180 * scdtBoundDivisor 6

/-- Single-bottleneck polynomial exponent divisor `C₅ = 4 * D₅`. -/
def theorem5PowDivisor : Nat := 4 * theorem5Divisor

/-- Minimum treewidth parameter `k₀ = 16 * D₅` for polynomial form of `Theorem 5`. -/
def theorem5MinK : Nat := 16 * theorem5Divisor

private structure Thm5Witness (G : SGraph) (U : OneNBP G.numV) (k : Nat) (x : Assignment G.numV) where
  mid : Nat
  qs : List (Fin G.numV)
  t : Nat
  qs1 : List (Fin G.numV)
  qs2 : List (Fin G.numV)
  pre : OneNBPPrefix U U.root mid qs1
  suf : OneNBPTrace U mid qs2
  M : List (Fin G.numV × Fin G.numV)
  hmid : mid < U.size
  ht : t ≤ G.numV
  hp_acc : pre.accepts x = true
  hs_acc : suf.accepts x = true
  hqs1 : qs1 = qs.take t
  hqs2 : qs2 = qs.drop t
  hM : IsMatching G M
  hMsep : ∀ e ∈ M,
    (e.1 ∈ (qs.take t).toFinset ∧ e.2 ∉ (qs.take t).toFinset) ∨
    (e.2 ∈ (qs.take t).toFinset ∧ e.1 ∉ (qs.take t).toFinset)
  hMlen : k * Nat.log 2 G.numV / 180 ≤ M.length

/-- **Theorem 5 (Exponential Form, `theorem5_exp_lower_bound`):** For any `k ≥ 8`,
`G = razgonGraph k h` (`|V(G)| ≥ k ^ 5`), and any `WellFormedOneNBP N` representing `F ⊆ ϕ(G)`
with `|ϕ(G)| ≤ 2 * |F|`, we have `2 ^ (k * Nat.log 2 n / D₅) ≤ 2 * (3 * n + 1) * N.size`. -/
theorem theorem5_exp_lower_bound {k h : Nat} (hk : pmwMinK ≤ k)
    (hkV : k ^ pmwMinVExp ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (N : OneNBP (razgonGraph k h).numV) (hwf : WellFormedOneNBP N = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : (phiSet (razgonGraph k h)).card ≤ 2 * F.card) :
    2 ^ (k * Nat.log 2 (razgonGraph k h).numV / theorem5Divisor) ≤
      2 * (3 * (razgonGraph k h).numV + 1) * N.size := by
  classical
  let G := razgonGraph k h
  let n := G.numV
  obtain ⟨hwfU, hevalU, hsizeU, huniU⟩ := uniformizeOneNBP_spec hwf
  let U := uniformizeOneNBP N
  have hrepU : ∀ x : Assignment n, evalOneNBP U x = true ↔ x ∈ F := fun x => by
    dsimp only [n, G]; rw [hevalU x]; exact hrep x
  have hF_pos : 0 < F.card := by
    have hphi := phiSet_card_pos G
    change (phiSet G).card ≤ 2 * F.card at hratio
    omega
  have hV_univ : k ^ pmwMinVExp ≤ (Finset.univ : Finset (Fin n)).card := by
    simpa [Finset.card_univ, Fintype.card_fin] using hkV
  have ht2 := theorem2_bounded_tw_partialMatchingWidth hk (Finset.univ : Finset (Fin n)) hV_univ
  have hpmw : HasPartialMatchingWidth G (Finset.univ : Finset (Fin n))
      (k * Nat.log 2 n / 180) := by
    apply hasPartialMatchingWidth_mono (k₁ := k * Nat.log 2 n / 180)
      (k₂ := partialMatchingWidth G Finset.univ)
    · simpa [Finset.card_univ, Fintype.card_fin, pmwDivisor] using ht2.2.2
    · exact hasPartialMatchingWidth_partialMatchingWidth G Finset.univ
  have hdata : ∀ x : Assignment n, x ∈ F → Nonempty (Thm5Witness G U k x) := by
    intro x hx
    obtain ⟨qs, tr, hacc⟩ := extractAcceptingTrace hwfU x ((hrepU x).mpr hx)
    obtain ⟨huniv, hnd, hlen⟩ := huniU.root_trace_vars_eq_univ hwfU tr
    have hperm : IsPermList (Finset.univ : Finset (Fin n)) qs :=
      ⟨hnd, fun v => by rw [← List.mem_toFinset, huniv]⟩
    obtain ⟨t, ht_qs, M, hM, hMcut, hMlen⟩ := hpmw qs hperm
    have ht_n : t ≤ n := ht_qs.trans_eq hlen
    have hk_flt : t ≤ (qs.filter fun _ => true).length := by simpa [List.filter_eq_self] using ht_qs
    let sp := splitTraceAtCount (fun _ => true) tr t hk_flt
    have hsp_eq := sp.2.2.2.2.2.1.1
    have hsp_len : sp.2.1.length = t := by simpa using sp.2.2.2.2.2.1.2.1
    have hsp_mid := sp.2.2.2.2.2.1.2.2.1
    have hsp_acc := sp.2.2.2.2.2.1.2.2.2 x hacc
    have hqs1 : sp.2.1 = qs.take t := by
      have htk := congrArg (List.take t) hsp_eq
      rw [List.take_append_of_le_length (Nat.le_of_eq hsp_len.symm),
        List.take_of_length_le (Nat.le_of_eq hsp_len)] at htk
      exact htk.symm
    have hqs2 : sp.2.2.1 = qs.drop t := by
      have hdr := congrArg (List.drop t) hsp_eq
      rw [List.drop_append_of_le_length (Nat.le_of_eq hsp_len.symm),
        List.drop_of_length_le (Nat.le_of_eq hsp_len), List.nil_append] at hdr
      exact hdr.symm
    exact ⟨⟨sp.1, qs, t, sp.2.1, sp.2.2.1, sp.2.2.2.1, sp.2.2.2.2.1, M,
      hsp_mid, ht_n, hsp_acc.1, hsp_acc.2, hqs1, hqs2, hM, hMcut, hMlen⟩⟩
  let midOf (x : Assignment n) : Nat :=
    if hx : x ∈ F then (Classical.choice (hdata x hx)).mid else 0
  have hmid_img : (F.image midOf).Nonempty := Finset.Nonempty.image (Finset.card_pos.mp hF_pos) midOf
  obtain ⟨midStar, hmid_mem, hmid_max⟩ :=
    Finset.exists_max_image (F.image midOf) (fun m => (F.filter fun x => decide (midOf x = m)).card) hmid_img
  let F_mid := F.filter fun x => decide (midOf x = midStar)
  have hF_bound : F.card ≤ U.size * F_mid.card := by
    have himg_sub : F.image midOf ⊆ Finset.range U.size := by
      intro m hm
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]
      dsimp only [midOf]; simp only [hx, ↓reduceDIte]
      exact (Classical.choice (hdata x hx)).hmid
    have hsubF : F ⊆ (F.image midOf).biUnion fun m => F.filter fun x => decide (midOf x = m) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨midOf x, Finset.mem_image_of_mem _ hx,
        Finset.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩⟩
    calc F.card
        ≤ ((F.image midOf).biUnion fun m => F.filter fun x => decide (midOf x = m)).card :=
            Finset.card_le_card hsubF
      _ ≤ ∑ m ∈ F.image midOf, (F.filter fun x => decide (midOf x = m)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _m ∈ F.image midOf, F_mid.card :=
            Finset.sum_le_sum fun m hm => hmid_max m hm
      _ ≤ (F.image midOf).card * F_mid.card := by
            rw [Finset.sum_const]; exact le_of_eq (by rw [smul_eq_mul])
      _ ≤ U.size * F_mid.card :=
            Nat.mul_le_mul_right _ (by simpa [Finset.card_range] using Finset.card_le_card himg_sub)
  obtain ⟨x₀, hx₀⟩ := Finset.mem_image.mp hmid_mem
  have hx₀F : x₀ ∈ F := hx₀.1
  have hx₀m : midOf x₀ = midStar := hx₀.2
  dsimp only [midOf] at hx₀m; simp only [hx₀F, ↓reduceDIte] at hx₀m
  let w₀ := Classical.choice (hdata x₀ hx₀F)
  let L : Finset (Fin n) := (w₀.qs.take w₀.t).toFinset
  have hex_x : ∀ (x : Assignment n) (hx : x ∈ F_mid),
      ∃ (qs1 qs2 : List (Fin n)) (pre : OneNBPPrefix U U.root midStar qs1)
        (suf : OneNBPTrace U midStar qs2),
        pre.accepts x = true ∧ suf.accepts x = true ∧
        qs1.toFinset = L ∧ qs2.toFinset = Lᶜ := by
    intro x hx
    have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
    have hxm : midOf x = midStar := decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2
    dsimp only [midOf] at hxm; simp only [hxF, ↓reduceDIte] at hxm
    let wx := Classical.choice (hdata x hxF)
    have hpre0' : OneNBPPrefix U U.root midStar w₀.qs1 := hx₀m ▸ w₀.pre
    have hsuf0' : OneNBPTrace U midStar w₀.qs2 := hx₀m ▸ w₀.suf
    let hprex' : OneNBPPrefix U U.root midStar wx.qs1 := hxm ▸ wx.pre
    let hsufx' : OneNBPTrace U midStar wx.qs2 := hxm ▸ wx.suf
    have hp_acc : hprex'.accepts x = true := by
      have hcast : ∀ {m₁ m₂ : Nat} (e : m₁ = m₂) {l : List (Fin n)}
          {p : OneNBPPrefix U U.root m₁ l}, (e ▸ p).accepts x = p.accepts x := by
        intro _ _ e _ p; subst e; rfl
      dsimp only [hprex']
      exact (hcast hxm).trans wx.hp_acc
    have hs_acc : hsufx'.accepts x = true := by
      have hcast : ∀ {m₁ m₂ : Nat} (e : m₁ = m₂) {l : List (Fin n)}
          {s : OneNBPTrace U m₁ l}, (e ▸ s).accepts x = s.accepts x := by
        intro _ _ e _ s; subst e; rfl
      dsimp only [hsufx']
      exact (hcast hxm).trans wx.hs_acc
    obtain ⟨h1eq, h2eq⟩ := uniformOneNBP_split_sets_unique hwfU huniU hprex' hsufx' hpre0' hsuf0'
    have hL_eq : w₀.qs1.toFinset = L := by rw [w₀.hqs1]
    have hnd0 := (trace_vars_subset_and_nodup hwfU (hpre0'.concatTrace hsuf0')).2
    have hu0 := (huniU.root_trace_vars_eq_univ hwfU (hpre0'.concatTrace hsuf0')).1
    have hLcompl : w₀.qs2.toFinset = Lᶜ := by
      ext v
      have hdisj := List.disjoint_of_nodup_append hnd0
      have hv := Finset.ext_iff.mp hu0 v
      simp only [List.toFinset_append, Finset.mem_union, Finset.mem_univ, iff_true] at hv
      rw [← hL_eq, Finset.mem_compl]
      constructor
      · intro hv2 hv1; exact hdisj (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
      · intro hvn1; exact hv.resolve_left hvn1
    exact ⟨wx.qs1, wx.qs2, hprex', hsufx', hp_acc, hs_acc, h1eq.trans hL_eq, h2eq.trans hLcompl⟩
  let qs1Fun (x : Assignment n) (hx : x ∈ F_mid) : List (Fin n) := (hex_x x hx).choose
  let qs2Fun (x : Assignment n) (hx : x ∈ F_mid) : List (Fin n) := (hex_x x hx).choose_spec.choose
  let preFun (x : Assignment n) (hx : x ∈ F_mid) := (hex_x x hx).choose_spec.choose_spec.choose
  let sufFun (x : Assignment n) (hx : x ∈ F_mid) :=
    (hex_x x hx).choose_spec.choose_spec.choose_spec.choose
  have hFsub_phi : ∀ x : Assignment n, evalOneNBP U x = true → (phiCNF G).eval x = true := fun x hx =>
    (Finset.mem_filter.mp (hsub ((hrepU x).mp hx))).2
  obtain ⟨X, hXcard, _, hXforced⟩ := prop2_separated_matching_forced hwfU hFsub_phi
    (W := fun x => x ∈ F_mid) (mid := midStar) (L := L)
    qs1Fun qs2Fun preFun sufFun
    (fun x hx => (hex_x x hx).choose_spec.choose_spec.choose_spec.choose_spec.1)
    (fun x hx => (hex_x x hx).choose_spec.choose_spec.choose_spec.choose_spec.2.1)
    (fun x hx v hv => by
      rw [← (hex_x x hx).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1, List.mem_toFinset]
      exact hv)
    (fun x hx v hv => by
      have hvc : v ∈ Lᶜ := by
        rw [← (hex_x x hx).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2, List.mem_toFinset]
        exact hv
      exact Finset.mem_compl.mp hvc)
    w₀.hM w₀.hMsep
  have hFmid_le_res : F_mid.card ≤ (phiRestrict G X).card := by
    apply Finset.card_le_card
    intro x hx
    refine Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hx).1, decide_eq_true (hXforced x hx)⟩
  have ht4 := theorem4_solution_counting_bound (razgonGraph_maxDeg_le_six k h) X
  have hdiv_le : k * Nat.log 2 n / theorem5Divisor ≤ X.card / scdtBoundDivisor 6 := by
    rw [hXcard, theorem5Divisor, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right w₀.hMlen
  have h2_le : F_mid.card * 2 ^ (k * Nat.log 2 n / theorem5Divisor) ≤ (phiSet G).card :=
    le_trans (Nat.mul_le_mul hFmid_le_res (Nat.pow_le_pow_right (by omega) hdiv_le)) ht4
  have hF_mul_le : 2 ^ (k * Nat.log 2 n / theorem5Divisor) * F.card ≤ U.size * (phiSet G).card := by
    rw [Nat.mul_comm _ F.card]
    exact le_trans (Nat.mul_le_mul_right _ hF_bound) (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2_le)
  have h2U : 2 ^ (k * Nat.log 2 n / theorem5Divisor) ≤ 2 * U.size := by
    have hF_rhs : U.size * (phiSet G).card ≤ (2 * U.size) * F.card := by
      calc U.size * (phiSet G).card
          ≤ U.size * (2 * F.card) := Nat.mul_le_mul_left _ hratio
        _ = (2 * U.size) * F.card := by ring
    exact Nat.le_of_mul_le_mul_right (le_trans hF_mul_le hF_rhs) hF_pos
  have h2U' : 2 ^ (k * Nat.log 2 n / theorem5Divisor) ≤ 2 * (3 * n + 1) * N.size := by
    calc 2 ^ (k * Nat.log 2 n / theorem5Divisor)
        ≤ 2 * U.size := h2U
      _ ≤ 2 * ((3 * n + 1) * N.size) := Nat.mul_le_mul_left 2 hsizeU
      _ = 2 * (3 * n + 1) * N.size := by ring
  exact h2U'

/-- **Theorem 5 (Polynomial Form, `theorem5_single_bottleneck_lower_bound`):** For any
`k ≥ theorem5MinK`, `G = razgonGraph k h` (`|V(G)| ≥ k ^ 5`), and any `WellFormedOneNBP N`
representing `F ⊆ ϕ(G)` with `|ϕ(G)| ≤ 2 * |F|`, `N.size ≥ n ^ (k / theorem5PowDivisor)`. -/
theorem theorem5_single_bottleneck_lower_bound {k h : Nat} (hk : theorem5MinK ≤ k)
    (hkV : k ^ pmwMinVExp ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (N : OneNBP (razgonGraph k h).numV) (hwf : WellFormedOneNBP N = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : (phiSet (razgonGraph k h)).card ≤ 2 * F.card) :
    (razgonGraph k h).numV ^ (k / theorem5PowDivisor) ≤ N.size := by
  have hk8 : pmwMinK ≤ k := by dsimp [theorem5MinK, theorem5Divisor, scdtBoundDivisor, pmwMinK] at hk ⊢; omega
  have hexp := theorem5_exp_lower_bound hk8 hkV F N hwf hrep hsub hratio
  have hdiv_pos : 0 < theorem5Divisor := by
    dsimp [theorem5Divisor]; exact Nat.mul_pos (by omega) (scdtBoundDivisor_pos 6)
  have hn13 : 13 ≤ (razgonGraph k h).numV := by
    have h8 : 8 ^ 5 ≤ k ^ 5 := Nat.pow_le_pow_left hk8 5
    have h13 : 13 ≤ 8 ^ 5 := by decide
    dsimp [pmwMinVExp] at hkV
    exact le_trans h13 (le_trans h8 hkV)
  have hexp' : 2 ^ (k * Nat.log 2 (razgonGraph k h).numV / theorem5Divisor) ≤
      4 * (3 * (razgonGraph k h).numV + 1) * N.size := by
    refine le_trans hexp (Nat.mul_le_mul_right _ (by omega))
  exact nat_pow_div_lower_from_two_pow hdiv_pos hk hn13 hexp'

/-! ## Section 3: Multi-Bottleneck `Lemma 8` & Main `Theorem 3` (`n^{Ω(k)}` under `2^{√n}`) -/

private theorem three_way_pigeonhole {α : Type} (l : List α) (c : α → Fin 3) :
    ∃ j : Fin 3, l.length / 3 ≤ (l.filter fun x => c x == j).length := by
  have hsum : l.length ≤
      (l.filter fun x => c x == (0 : Fin 3)).length +
      (l.filter fun x => c x == (1 : Fin 3)).length +
      (l.filter fun x => c x == (2 : Fin 3)).length := by
    induction l with
    | nil => simp
    | cons x xs ih =>
        rcases hcx : c x with ⟨v, hv⟩
        have hv012 : v = 0 ∨ v = 1 ∨ v = 2 := by omega
        rcases hv012 with rfl | rfl | rfl
        · simp [hcx]; omega
        · simp [hcx]; omega
        · simp [hcx]; omega
  by_contra hnone
  push Not at hnone
  have h0 := hnone 0
  have h1 := hnone 1
  have h2 := hnone 2
  omega

private theorem nodup_idxOf_getElem {α : Type} [DecidableEq α] :
    ∀ {l : List α} (_hnd : l.Nodup) {k : Nat} (hk : k < l.length), l.idxOf l[k] = k
  | [], _, k, hk => False.elim (Nat.not_lt_zero k hk)
  | a :: ls, hnd, 0, _ => by simp
  | a :: ls, hnd, k + 1, hk => by
      have hk' : k < ls.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨han, hnd_ls⟩ := List.nodup_cons.mp hnd
      have hne : a ≠ ls[k] := fun h => han (h ▸ List.getElem_mem hk')
      simp [List.idxOf_cons, beq_false_of_ne hne, nodup_idxOf_getElem hnd_ls hk']

private theorem drop_take_sublist_nodup_idx {α : Type} [DecidableEq α]
    {qs : List α} (hnd : qs.Nodup) {lo hi : Nat} (hlo : lo ≤ hi) (hhi : hi ≤ qs.length) :
    let chunk := (qs.drop lo).take (hi - lo)
    chunk.Nodup ∧
    chunk.length = hi - lo ∧
    ∀ v ∈ chunk, lo ≤ qs.idxOf v ∧ qs.idxOf v < hi := by
  have h1 : (qs.drop lo).Nodup := hnd.sublist (List.drop_sublist lo qs)
  have h2 : ((qs.drop lo).take (hi - lo)).Nodup := h1.sublist (List.take_sublist (hi - lo) _)
  have hlen : ((qs.drop lo).take (hi - lo)).length = hi - lo := by
    rw [List.length_take, List.length_drop]; omega
  refine ⟨h2, hlen, fun v hv => ?_⟩
  obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hv
  have hj_sub : j < hi - lo := hlen ▸ hj_lt
  have hq_idx : lo + j < qs.length := by omega
  have hget : qs[lo + j] = v := by
    rw [← hj_eq, List.getElem_take, List.getElem_drop]
  have hidx := nodup_idxOf_getElem hnd hq_idx
  rw [hget] at hidx
  rw [hidx]
  omega

private theorem mem_drop_take_iff_idxOf {α : Type} [DecidableEq α]
    {qs : List α} (hnd : qs.Nodup) {lo len : Nat} (hlen : lo + len ≤ qs.length)
    {v : α} (hv : v ∈ qs) :
    v ∈ (qs.drop lo).take len ↔ lo ≤ qs.idxOf v ∧ qs.idxOf v < lo + len := by
  have hlen' : ((qs.drop lo).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  constructor
  · intro hm
    obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hm
    have hj_len : j < len := hlen' ▸ hj
    have hq : lo + j < qs.length := by omega
    have hget : qs[lo + j] = v := by
      rw [← hj_eq, List.getElem_take, List.getElem_drop]
    have hidx := nodup_idxOf_getElem hnd hq
    rw [hget] at hidx
    omega
  · rintro ⟨hlo_le, hlt⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
    have hidx := nodup_idxOf_getElem hnd hk
    rw [hidx] at hlo_le hlt
    refine List.mem_iff_getElem.mpr ⟨k - lo, ?_, ?_⟩
    · rw [hlen']; omega
    · rw [List.getElem_take, List.getElem_drop]
      congr 1; omega

private theorem mem_take_idxOf_iff {α : Type} [DecidableEq α]
    {qs : List α} (hnd : qs.Nodup) {t : Nat} (ht : t ≤ qs.length) {v : α} (hv : v ∈ qs) :
    v ∈ qs.take t ↔ qs.idxOf v < t := by
  have h := mem_drop_take_iff_idxOf hnd (lo := 0) (len := t) (by omega) hv
  simpa using h

private structure Lem8Witness (G : SGraph) (U : OneNBP G.numV)
    (qs : List (Fin G.numV)) (tr : OneNBPTrace U U.root qs) (k q i : Nat) where
  mid : Nat
  cut : Nat
  qs1 : List (Fin G.numV)
  qs2 : List (Fin G.numV)
  pre : OneNBPPrefix U U.root mid qs1
  suf : OneNBPTrace U mid qs2
  M : List (Fin G.numV × Fin G.numV)
  hmid : mid < U.size
  hcut : cut ≤ G.numV
  hqs1 : qs1 = qs.take cut
  hqs2 : qs2 = qs.drop cut
  hacc : ∀ x : Assignment G.numV, tr.accepts x = true → pre.accepts x = true ∧ suf.accepts x = true
  hM : IsMatching G M
  hM_chunk : ∀ e ∈ M,
    e.1 ∈ (qs.drop (i * q)).take (if i + 1 = q then G.numV - i * q else q) ∨
    e.2 ∈ (qs.drop (i * q)).take (if i + 1 = q then G.numV - i * q else q)
  hM_sep : ∀ e ∈ M,
    (e.1 ∈ (qs.take cut).toFinset ∧ e.2 ∉ (qs.take cut).toFinset) ∨
    (e.2 ∈ (qs.take cut).toFinset ∧ e.1 ∉ (qs.take cut).toFinset)
  hM_len : (k * Nat.log 2 q / 180) / 3 ≤ M.length

private theorem lemma8_multi_bottleneck_witness {k h : Nat} (hk : pmwMinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    {U : OneNBP (razgonGraph k h).numV} (hwf : WellFormedOneNBP U = true)
    (huni : IsUniformTraceOneNBP U) {qs : List (Fin (razgonGraph k h).numV)}
    (tr : OneNBPTrace U U.root qs) :
    let G := razgonGraph k h
    let n := G.numV
    let q := Nat.sqrt n
    ∀ i : Fin q, Nonempty (Lem8Witness G U qs tr k q i.1) := by
  classical
  let G := razgonGraph k h
  let n := G.numV
  let q := Nat.sqrt n
  obtain ⟨huniv, hnd, hlen⟩ := huni.root_trace_vars_eq_univ hwf tr
  have hq_ge : k ^ pmwMinVExp ≤ q := by
    dsimp only [pmwMinVExp, q]
    exact Nat.le_sqrt.mpr (by
      calc k ^ 5 * k ^ 5 = k ^ 10 := by ring
        _ ≤ n := hk10)
  have hqq : q * q ≤ n := Nat.sqrt_le n
  dsimp only [G, n, q]
  intro i
  let lo : Nat := i.1 * q
  let hi : Nat := if i.1 + 1 = q then n else (i.1 + 1) * q
  have hlo_hi : lo < hi := by
    dsimp only [lo, hi]
    have hk_pos : 0 < k := Nat.lt_of_lt_of_le (by decide : 0 < pmwMinK) hk
    have hpos : 0 < q := Nat.lt_of_lt_of_le (Nat.pow_pos hk_pos) hq_ge
    split_ifs with hlast
    · exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i.isLt hpos) hqq
    · exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hpos
  have hhi_le : hi ≤ n := by
    dsimp only [hi]
    split_ifs with hlast
    · exact le_rfl
    · have hil : i.1 + 1 ≤ q := i.isLt
      exact le_trans (Nat.mul_le_mul_right q hil) hqq
  have hdiff_ge : q ≤ hi - lo := by
    dsimp only [lo, hi]
    have hmul_step : i.1 * q + q = (i.1 + 1) * q := by ring
    split_ifs with hlast
    · have hle_n : q + i.1 * q ≤ n := by
        calc q + i.1 * q = i.1 * q + q := Nat.add_comm _ _
          _ = (i.1 + 1) * q := hmul_step
          _ = q * q := by rw [hlast]
          _ ≤ n := hqq
      exact Nat.le_sub_of_add_le hle_n
    · have hsub_q : (i.1 + 1) * q - i.1 * q = q := by
        rw [← hmul_step]; exact Nat.add_sub_cancel_left (i.1 * q) q
      rw [hsub_q]
  let chunk := (qs.drop lo).take (hi - lo)
  have hchunk := drop_take_sublist_nodup_idx hnd (Nat.le_of_lt hlo_hi) (hlen.symm ▸ hhi_le)
  have hperm_c : IsPermList chunk.toFinset chunk :=
    ⟨hchunk.1, fun _ => List.mem_toFinset.symm⟩
  have hcard_c : k ^ pmwMinVExp ≤ chunk.toFinset.card := by
    rw [List.toFinset_card_of_nodup hchunk.1, hchunk.2.1]
    exact le_trans hq_ge hdiff_ge
  have ht2 := theorem2_bounded_tw_partialMatchingWidth hk chunk.toFinset hcard_c
  have hpmw_c : HasPartialMatchingWidth G chunk.toFinset (k * Nat.log 2 q / 180) := by
    have hlog_mono : Nat.log 2 q ≤ Nat.log 2 chunk.toFinset.card := by
      rw [List.toFinset_card_of_nodup hchunk.1, hchunk.2.1]
      exact Nat.log_mono_right hdiff_ge
    apply hasPartialMatchingWidth_mono (k₁ := k * Nat.log 2 q / 180)
      (k₂ := partialMatchingWidth G chunk.toFinset)
    · have h1 := Nat.div_le_div_right (Nat.mul_le_mul_left k hlog_mono) (c := 180)
      simpa [pmwDivisor] using le_trans h1 ht2.2.2
    · exact hasPartialMatchingWidth_partialMatchingWidth G chunk.toFinset
  obtain ⟨t, ht_chunk, M', hM', hM'cut, hM'len⟩ := hpmw_c chunk hperm_c
  have ht_diff : t ≤ hi - lo := hchunk.2.1 ▸ ht_chunk
  let pref := chunk.take t
  let prefEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ pref.toFinset then e.1 else e.2
  let otherEnd (e : Fin n × Fin n) : Fin n := if e.1 ∈ pref.toFinset then e.2 else e.1
  have hM'_ends : ∀ e ∈ M', prefEnd e ∈ pref.toFinset ∧ otherEnd e ∉ pref.toFinset := by
    intro e he
    have hc := hM'cut e he
    dsimp only [prefEnd, otherEnd]
    split_ifs with h1
    · rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact ⟨ha, hb⟩
      · exact False.elim (ha h1)
    · rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
      · exact False.elim (h1 ha)
      · exact ⟨hb, ha⟩
  let locFun (e : Fin n × Fin n) : Fin 3 :=
    if qs.idxOf (otherEnd e) < lo then 0 else if qs.idxOf (otherEnd e) < hi then 1 else 2
  obtain ⟨bestLoc, hbestLen⟩ := three_way_pigeonhole M' locFun
  let M := M'.filter fun e => locFun e == bestLoc
  have hM : IsMatching G M := IsMatching.filter hM' _
  have hM_len : (k * Nat.log 2 q / 180) / 3 ≤ M.length :=
    le_trans (Nat.div_le_div_right (b := M'.length) hM'len (c := 3)) hbestLen
  have hM_chunk : ∀ e ∈ M,
      e.1 ∈ (qs.drop lo).take (if i.1 + 1 = q then n - lo else q) ∨
      e.2 ∈ (qs.drop lo).take (if i.1 + 1 = q then n - lo else q) := by
    intro e he
    have he' := (List.mem_filter.mp he).1
    have h1 := (hM'_ends e he').1
    rw [List.mem_toFinset] at h1
    have hsub := List.take_subset t chunk h1
    have heq_len : hi - lo = if i.1 + 1 = q then n - lo else q := by
      dsimp only [lo, hi]
      split_ifs with hlast
      · rfl
      · rw [Nat.add_mul, Nat.one_mul]; omega
    rw [← heq_len]
    dsimp only [prefEnd] at hsub
    split_ifs at hsub
    · left; exact hsub
    · right; exact hsub
  let cut : Nat := if bestLoc == 0 then lo else if bestLoc == 1 then lo + t else hi
  have hlo_t_hi : lo + t ≤ hi := by
    rw [Nat.add_comm]
    exact Nat.add_le_of_le_sub (Nat.le_of_lt hlo_hi) ht_diff
  have hcut_le : cut ≤ n := by
    dsimp only [cut]
    split_ifs
    · exact Nat.le_trans (Nat.le_of_lt hlo_hi) hhi_le
    · exact Nat.le_trans hlo_t_hi hhi_le
    · exact hhi_le
  have hM_sep : ∀ e ∈ M, (e.1 ∈ (qs.take cut).toFinset ∧ e.2 ∉ (qs.take cut).toFinset) ∨
      (e.2 ∈ (qs.take cut).toFinset ∧ e.1 ∉ (qs.take cut).toFinset) := by
    intro e he
    obtain ⟨he_or, he_loc⟩ := List.mem_filter.mp he
    have he_loc' : locFun e = bestLoc := beq_iff_eq.mp he_loc
    obtain ⟨hpe_p, hoe_np⟩ := hM'_ends e he_or
    rw [List.mem_toFinset] at hpe_p hoe_np
    have hpe_mem : prefEnd e ∈ qs := by rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ _
    have hoe_mem : otherEnd e ∈ qs := by rw [← List.mem_toFinset, huniv]; exact Finset.mem_univ _
    have hpref_eq : pref = (qs.drop lo).take t := by
      dsimp only [pref, chunk]
      rw [List.take_take, min_eq_left ht_diff]
    have hlo_t_len : lo + t ≤ qs.length := (le_trans hlo_t_hi hhi_le).trans_eq hlen.symm
    have hpe_lt : lo ≤ qs.idxOf (prefEnd e) ∧ qs.idxOf (prefEnd e) < lo + t := by
      rw [hpref_eq] at hpe_p
      exact (mem_drop_take_iff_idxOf hnd hlo_t_len hpe_mem).mp hpe_p
    have hoe_not_pref : ¬ (lo ≤ qs.idxOf (otherEnd e) ∧ qs.idxOf (otherEnd e) < lo + t) := by
      intro h2
      apply hoe_np
      rw [hpref_eq]
      exact (mem_drop_take_iff_idxOf hnd hlo_t_len hoe_mem).mpr h2
    have hcut_qs : cut ≤ qs.length := hcut_le.trans_eq hlen.symm
    have htakecut1 := mem_take_idxOf_iff hnd hcut_qs hpe_mem
    have htakecut2 := mem_take_idxOf_iff hnd hcut_qs hoe_mem
    have hsep_ends :
        (prefEnd e ∈ (qs.take cut).toFinset ∧ otherEnd e ∉ (qs.take cut).toFinset) ∨
        (otherEnd e ∈ (qs.take cut).toFinset ∧ prefEnd e ∉ (qs.take cut).toFinset) := by
      rw [List.mem_toFinset, htakecut1, List.mem_toFinset, htakecut2]
      dsimp only [cut]
      have hbl_cases : bestLoc = 0 ∨ bestLoc = 1 ∨ bestLoc = 2 := by
        obtain ⟨bv, hbv⟩ := bestLoc
        have : bv = 0 ∨ bv = 1 ∨ bv = 2 := by omega
        rcases this with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      rcases hbl_cases with rfl | rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
        dsimp only [locFun] at he_loc'
        have h2lo : qs.idxOf (otherEnd e) < lo := by
          by_contra hn
          split_ifs at he_loc' <;> cases he_loc'
        right; exact ⟨h2lo, Nat.not_lt.mpr hpe_lt.1⟩
      · have hne0 : ((1 : Fin 3) == 0) = false := by decide
        simp only [hne0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        have h2mid : lo ≤ qs.idxOf (otherEnd e) ∧ qs.idxOf (otherEnd e) < hi := by
          dsimp only [locFun] at he_loc'
          by_contra hn
          split_ifs at he_loc' with hlt1 hlt2
          · cases he_loc'
          · exact hn ⟨Nat.le_of_not_lt hlt1, hlt2⟩
          · cases he_loc'
        have h2ge : lo + t ≤ qs.idxOf (otherEnd e) := by
          by_contra hlt
          exact hoe_not_pref ⟨h2mid.1, Nat.lt_of_not_ge hlt⟩
        left; exact ⟨hpe_lt.2, Nat.not_lt.mpr h2ge⟩
      · have hne0 : ((2 : Fin 3) == 0) = false := by decide
        have hne1 : ((2 : Fin 3) == 1) = false := by decide
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
        have h2hi : hi ≤ qs.idxOf (otherEnd e) := by
          dsimp only [locFun] at he_loc'
          split_ifs at he_loc' with hc1 hc2 <;>
            [cases he_loc'; cases he_loc'; exact Nat.le_of_not_lt hc2]
        left; exact ⟨lt_of_lt_of_le hpe_lt.2 hlo_t_hi, Nat.not_lt.mpr h2hi⟩
    dsimp only [prefEnd, otherEnd] at hsep_ends
    split_ifs at hsep_ends
    · exact hsep_ends
    · exact hsep_ends.symm
  have hcut_flt : cut ≤ (qs.filter fun _ => true).length := by
    simpa [List.filter_eq_self] using hcut_le.trans_eq hlen.symm
  let sp := splitTraceAtCount (fun _ => true) tr cut hcut_flt
  have hsp_eq := sp.2.2.2.2.2.1.1
  have hsp_len : sp.2.1.length = cut := by simpa using sp.2.2.2.2.2.1.2.1
  have hqs1 : sp.2.1 = qs.take cut := by
    have htk := congrArg (List.take cut) hsp_eq
    rw [List.take_append_of_le_length (Nat.le_of_eq hsp_len.symm),
      List.take_of_length_le (Nat.le_of_eq hsp_len)] at htk
    exact htk.symm
  have hqs2 : sp.2.2.1 = qs.drop cut := by
    have hdr := congrArg (List.drop cut) hsp_eq
    rw [List.drop_append_of_le_length (Nat.le_of_eq hsp_len.symm),
      List.drop_of_length_le (Nat.le_of_eq hsp_len), List.nil_append] at hdr
    exact hdr.symm
  exact ⟨⟨sp.1, cut, sp.2.1, sp.2.2.1, sp.2.2.2.1, sp.2.2.2.2.1, M,
    sp.2.2.2.2.2.1.2.2.1, hcut_le, hqs1, hqs2, sp.2.2.2.2.2.1.2.2.2,
    hM, hM_chunk, hM_sep, hM_len⟩⟩

/-- **Lemma 8 (`lemma8_multi_bottleneck_trace`):** Given `k ≥ 8`, `G = razgonGraph k h` with
`n = |V(G)| ≥ k ^ 10`, and any root-to-sink trace `tr : OneNBPTrace U U.root qs` of a uniform
`1-NBP U`, decomposing `tr` at `q = Nat.sqrt n` chunk-selected bottlenecks `(a_i, cut_i)` (with
the corrected `a_i := last(P'_i)` split for `P_i \ P'_i` `[P2-RAZGON17-LEM8-LASTPI-BUG]`) yields
for every `i : Fin q` a matching `M_i` separated across `cut_i` whose union across all `q` chunks
has vertex cover `≥ q * ((k * Nat.log 2 q / 180) / 3) / 12` (`k * q * log n / C`). -/
theorem lemma8_multi_bottleneck_trace {k h : Nat} (hk : pmwMinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    {U : OneNBP (razgonGraph k h).numV} (hwf : WellFormedOneNBP U = true)
    (huni : IsUniformTraceOneNBP U) {qs : List (Fin (razgonGraph k h).numV)}
    (tr : OneNBPTrace U U.root qs) :
    let G := razgonGraph k h
    let n := G.numV
    let q := Nat.sqrt n
    ∀ i : Fin q,
      ∃ (mid cut : Nat) (qs1 qs2 : List (Fin n))
        (pre : OneNBPPrefix U U.root mid qs1) (suf : OneNBPTrace U mid qs2)
        (M : List (Fin n × Fin n)),
        mid < U.size ∧ cut ≤ n ∧
        qs1 = qs.take cut ∧ qs2 = qs.drop cut ∧
        (∀ x : Assignment n, tr.accepts x = true → pre.accepts x = true ∧ suf.accepts x = true) ∧
        IsMatching G M ∧
        (∀ e ∈ M, e.1 ∈ (qs.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q) ∨
          e.2 ∈ (qs.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q)) ∧
        (∀ e ∈ M, (e.1 ∈ (qs.take cut).toFinset ∧ e.2 ∉ (qs.take cut).toFinset) ∨
          (e.2 ∈ (qs.take cut).toFinset ∧ e.1 ∉ (qs.take cut).toFinset)) ∧
        (k * Nat.log 2 q / 180) / 3 ≤ M.length := by
  dsimp only
  intro i
  obtain ⟨w⟩ := lemma8_multi_bottleneck_witness hk hk10 hwf huni tr i
  exact ⟨w.mid, w.cut, w.qs1, w.qs2, w.pre, w.suf, w.M,
    w.hmid, w.hcut, w.hqs1, w.hqs2, w.hacc, w.hM, w.hM_chunk, w.hM_sep, w.hM_len⟩

/-- Explicit exponential divisor `C₀ = 3 * 180 * 3 * 12 * B(6)` for `Theorem 3`. -/
def theorem3CoreDivisor : Nat := 3 * 180 * 3 * 12 * scdtBoundDivisor 6

/-- Main polynomial exponent divisor `C = 4 * C₀` for `Theorem 3` (`Nat` form). -/
def theorem3Divisor : Nat := 4 * theorem3CoreDivisor

/-- Universal real-exponent divisor `2 * C` for `Theorem 3` (`Real.rpow` form). -/
def theorem3RealDivisor : Nat := 2 * theorem3Divisor

/-- Minimum treewidth threshold `k₀ = 16 * C₀` for `Theorem 3`. -/
def theorem3MinK : Nat := 16 * theorem3CoreDivisor

private theorem nat_log2_n_le_three_mul_log2_sqrt {n : Nat} (hn : 8 ^ 10 ≤ n) :
    32768 ≤ Nat.sqrt n ∧ Nat.log 2 n ≤ 3 * Nat.log 2 (Nat.sqrt n) := by
  let q := Nat.sqrt n
  have hq : 32768 ≤ q := Nat.le_sqrt.mpr (by
    calc 32768 * 32768 = 8 ^ 10 := by decide
      _ ≤ n := hn)
  have hlog_q : 15 ≤ Nat.log 2 q := Nat.le_log_of_pow_le (by decide) (by omega : 2 ^ 15 ≤ q)
  have hq_lt : q < 2 ^ (Nat.log 2 q + 1) := Nat.lt_pow_succ_log_self (by decide) q
  have hn_lt : n < (q + 1) ^ 2 := by simpa [Nat.pow_two] using Nat.lt_succ_sqrt' n
  have hq2_le : q + 1 ≤ 2 * q := by omega
  have h2q_lt : 2 * q < 2 ^ (Nat.log 2 q + 2) := by
    have := Nat.mul_lt_mul_of_pos_left hq_lt (by omega : 0 < 2)
    simpa [Nat.pow_succ, Nat.mul_comm] using this
  have hn_pow : n < 2 ^ (2 * Nat.log 2 q + 4) := by
    calc n < (q + 1) ^ 2 := hn_lt
      _ ≤ (2 * q) ^ 2 := Nat.pow_le_pow_left hq2_le 2
      _ < (2 ^ (Nat.log 2 q + 2)) ^ 2 := Nat.pow_lt_pow_left h2q_lt (by omega)
      _ = 2 ^ (2 * Nat.log 2 q + 4) := by rw [← Nat.pow_mul]; ring_nf
  have hlog_n_lt : Nat.log 2 n < 2 * Nat.log 2 q + 4 := Nat.log_lt_of_lt_pow (by omega) hn_pow
  dsimp only [q] at hlog_q hlog_n_lt
  exact ⟨hq, by omega⟩

private theorem theorem3CoreDivisor_factored :
    theorem3CoreDivisor = 3 * (180 * 3 * 12 * scdtBoundDivisor 6) := by
  dsimp [theorem3CoreDivisor]; ring

private theorem theorem3_ub_div_step {C0 D6 k ln lq q ucard : Nat}
    (hD6 : 0 < D6) (hC0 : C0 = 3 * (180 * 3 * 12 * D6))
    (hlog : ln ≤ 3 * lq) (hq_sum : q * ((k * lq / 180) / 3) ≤ 12 * ucard) :
    q * (k * ln / C0) ≤ ucard / D6 := by
  subst hC0
  have he_le_M : k * ln / (3 * (180 * 3 * 12 * D6)) ≤ ((k * lq / 180) / 3) / (12 * D6) := by
    have hdiv_eq : ((k * lq / 180) / 3) / (12 * D6) = k * lq / (180 * 3 * 12 * D6) := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
      congr 1; ring
    rw [hdiv_eq, Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) hD6)]
    have hm : (k * ln / (3 * (180 * 3 * 12 * D6))) * (3 * (180 * 3 * 12 * D6)) ≤ k * ln :=
      Nat.div_mul_le_self _ _
    have hm2 : k * ln ≤ 3 * (k * lq) := by
      calc k * ln ≤ k * (3 * lq) := Nat.mul_le_mul_left k hlog
        _ = 3 * (k * lq) := by ring
    have h3 : 3 * ((k * ln / (3 * (180 * 3 * 12 * D6))) * (180 * 3 * 12 * D6)) ≤ 3 * (k * lq) := by
      calc 3 * ((k * ln / (3 * (180 * 3 * 12 * D6))) * (180 * 3 * 12 * D6))
          = (k * ln / (3 * (180 * 3 * 12 * D6))) * (3 * (180 * 3 * 12 * D6)) := by ring
        _ ≤ k * ln := hm
        _ ≤ 3 * (k * lq) := hm2
    exact Nat.le_of_mul_le_mul_left h3 (by omega)
  rw [Nat.le_div_iff_mul_le hD6]
  calc q * (k * ln / (3 * (180 * 3 * 12 * D6))) * D6
      ≤ q * (((k * lq / 180) / 3) / (12 * D6)) * D6 := by gcongr
    _ ≤ ucard := by
          have h12 : 12 * (q * (((k * lq / 180) / 3) / (12 * D6)) * D6) =
              q * ((((k * lq / 180) / 3) / (12 * D6)) * (12 * D6)) := by ring
          have hdiv12 : (((k * lq / 180) / 3) / (12 * D6)) * (12 * D6) ≤
              (k * lq / 180) / 3 := Nat.div_mul_le_self _ _
          have hmul12 : 12 * (q * (((k * lq / 180) / 3) / (12 * D6)) * D6) ≤ 12 * ucard :=
            le_trans (by rw [h12]; exact Nat.mul_le_mul_left q hdiv12) hq_sum
          exact Nat.le_of_mul_le_mul_left hmul12 (by omega)

/-- **Theorem 3 (Exponential Form, `theorem3_exp_lower_bound`):** For any `k ≥ 8`,
`G = razgonGraph k h` with `n = |V(G)| ≥ k ^ 10`, and any `WellFormedOneNBP N` representing
`F ⊆ ϕ(G)` with `|ϕ(G)| ≤ 2 ^ (2 * Nat.sqrt n) * |F|`,
`2 ^ (k * Nat.log 2 n / theorem3CoreDivisor) ≤ 4 * (3 * n + 1) * N.size`. -/
theorem theorem3_exp_lower_bound {k h : Nat} (hk : pmwMinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (N : OneNBP (razgonGraph k h).numV) (hwf : WellFormedOneNBP N = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : (phiSet (razgonGraph k h)).card ≤ 2 ^ (2 * Nat.sqrt (razgonGraph k h).numV) * F.card) :
    2 ^ (k * Nat.log 2 (razgonGraph k h).numV / theorem3CoreDivisor) ≤
      4 * (3 * (razgonGraph k h).numV + 1) * N.size := by
  classical
  let G := razgonGraph k h
  let n := G.numV
  let q := Nat.sqrt n
  have hn8 : 8 ^ 10 ≤ n := le_trans (Nat.pow_le_pow_left hk 10) hk10
  obtain ⟨hq_ge, hlog_rel⟩ := nat_log2_n_le_three_mul_log2_sqrt hn8
  have hq_pos : 0 < q := by omega
  obtain ⟨hwfU, hevalU, hsizeU, huniU⟩ := uniformizeOneNBP_spec hwf
  let U := uniformizeOneNBP N
  have hrepU : ∀ x : Assignment n, evalOneNBP U x = true ↔ x ∈ F := fun x => by
    dsimp only [n, G]; rw [hevalU x]; exact hrep x
  have hF_pos : 0 < F.card := by
    have hphi := phiSet_card_pos G
    by_contra hz
    have h0 : F.card = 0 := by omega
    change (phiSet G).card ≤ _ * F.card at hratio
    rw [h0, Nat.mul_zero] at hratio
    omega
  have htrOf : ∀ x ∈ F, ∃ (qs : List (Fin n)) (tr : OneNBPTrace U U.root qs), tr.accepts x = true :=
    fun x hx => extractAcceptingTrace hwfU x ((hrepU x).mpr hx)
  let trWit (x : Assignment n) (hx : x ∈ F) (i : Fin q) :
      Lem8Witness G U (htrOf x hx).choose (htrOf x hx).choose_spec.choose k q i.1 :=
    Classical.choice (lemma8_multi_bottleneck_witness hk hk10 hwfU huniU (htrOf x hx).choose_spec.choose i)
  let tupleFun (x : Assignment n) : Fin q → Fin U.size := fun i =>
    if hx : x ∈ F then ⟨(trWit x hx i).mid, (trWit x hx i).hmid⟩
    else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) (wellFormedOneNBP_iff.mp hwfU).1⟩
  have htup_img : (F.image tupleFun).Nonempty := Finset.Nonempty.image (Finset.card_pos.mp hF_pos) tupleFun
  obtain ⟨bStar, hb_mem, hb_max⟩ :=
    Finset.exists_max_image (F.image tupleFun) (fun b => (F.filter fun x => decide (tupleFun x = b)).card) htup_img
  let F_b := F.filter fun x => decide (tupleFun x = bStar)
  have hF_bound : F.card ≤ U.size ^ q * F_b.card := by
    have hsubF : F ⊆ (F.image tupleFun).biUnion fun b => F.filter fun x => decide (tupleFun x = b) := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨tupleFun x, Finset.mem_image_of_mem _ hx,
        Finset.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩⟩
    have himg_le : (F.image tupleFun).card ≤ U.size ^ q := by
      calc (F.image tupleFun).card ≤ Fintype.card (Fin q → Fin U.size) := Finset.card_le_univ _
        _ = U.size ^ q := by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    calc F.card
        ≤ ((F.image tupleFun).biUnion fun b => F.filter fun x => decide (tupleFun x = b)).card :=
            Finset.card_le_card hsubF
      _ ≤ ∑ b ∈ F.image tupleFun, (F.filter fun x => decide (tupleFun x = b)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ F.image tupleFun, F_b.card := Finset.sum_le_sum fun b hb => hb_max b hb
      _ = (F.image tupleFun).card * F_b.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ U.size ^ q * F_b.card := Nat.mul_le_mul_right _ himg_le
  obtain ⟨x₀, hx₀⟩ := Finset.mem_image.mp hb_mem
  have hx₀F : x₀ ∈ F := hx₀.1
  have hx₀b : tupleFun x₀ = bStar := hx₀.2
  have hFsub_phi : ∀ x : Assignment n, evalOneNBP U x = true → (phiCNF G).eval x = true := fun x hx =>
    (Finset.mem_filter.mp (hsub ((hrepU x).mp hx))).2
  let qs₀ := (htrOf x₀ hx₀F).choose
  let tr₀ := (htrOf x₀ hx₀F).choose_spec.choose
  have htr₀_acc : tr₀.accepts x₀ = true := (htrOf x₀ hx₀F).choose_spec.choose_spec
  obtain ⟨huniv₀, hnd₀, hlen₀⟩ := huniU.root_trace_vars_eq_univ hwfU tr₀
  have hUi : ∀ i : Fin q, ∃ (U_i : Finset (Fin n)) (M_i : List (Fin n × Fin n)),
      U_i.card = M_i.length ∧
      IsMatching G M_i ∧
      (∀ e ∈ M_i, e.1 ∈ (qs₀.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q) ∨
        e.2 ∈ (qs₀.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q)) ∧
      (∀ e ∈ M_i, e.1 ∈ U_i ∨ e.2 ∈ U_i) ∧
      (k * Nat.log 2 q / 180) / 3 ≤ M_i.length ∧
      ∀ x ∈ F_b, ∀ v ∈ U_i, x v = true := by
    intro i
    let w0 := trWit x₀ hx₀F i
    let mid_i := (bStar i).1
    have hmid0 : w0.mid = mid_i := by
      have hi := congrFun hx₀b i
      dsimp only [tupleFun] at hi
      simp only [hx₀F, ↓reduceDIte] at hi
      exact congrArg Fin.val hi
    let pre₀ : OneNBPPrefix U U.root mid_i w0.qs1 := hmid0 ▸ w0.pre
    let suf₀ : OneNBPTrace U mid_i w0.qs2 := hmid0 ▸ w0.suf
    let L_i : Finset (Fin n) := (qs₀.take w0.cut).toFinset
    have hex_xi : ∀ (x : Assignment n) (hx : x ∈ F_b),
        ∃ (qs1 qs2 : List (Fin n)) (pre : OneNBPPrefix U U.root mid_i qs1)
          (suf : OneNBPTrace U mid_i qs2),
          pre.accepts x = true ∧ suf.accepts x = true ∧
          qs1.toFinset = L_i ∧ qs2.toFinset = L_iᶜ := by
      intro x hx
      have hxF : x ∈ F := (Finset.mem_filter.mp hx).1
      have hxb : tupleFun x = bStar := decide_eq_true_eq.mp (Finset.mem_filter.mp hx).2
      let wx := trWit x hxF i
      have hmidx : wx.mid = mid_i := by
        have hi := congrFun hxb i
        dsimp only [tupleFun] at hi
        simp only [hxF, ↓reduceDIte] at hi
        exact congrArg Fin.val hi
      let prex : OneNBPPrefix U U.root mid_i wx.qs1 := hmidx ▸ wx.pre
      let sufx : OneNBPTrace U mid_i wx.qs2 := hmidx ▸ wx.suf
      have hacc_x : prex.accepts x = true ∧ sufx.accepts x = true := by
        have hcast : ∀ {m₁ m₂ : Nat} (heq : m₁ = m₂) {l1 l2 : List (Fin n)}
            {p : OneNBPPrefix U U.root m₁ l1} {s : OneNBPTrace U m₁ l2},
            (heq ▸ p).accepts x = p.accepts x ∧ (heq ▸ s).accepts x = s.accepts x := by
          intro m₁ m₂ heq l1 l2 p s; subst heq; exact ⟨rfl, rfl⟩
        have hc := hcast hmidx (p := wx.pre) (s := wx.suf)
        have ha := wx.hacc x (htrOf x hxF).choose_spec.choose_spec
        exact ⟨hc.1.trans ha.1, hc.2.trans ha.2⟩
      obtain ⟨h1eq, h2eq⟩ := uniformOneNBP_split_sets_unique hwfU huniU prex sufx pre₀ suf₀
      have hL_eq : w0.qs1.toFinset = L_i := by rw [w0.hqs1]
      have hnd_s0 := (trace_vars_subset_and_nodup hwfU (pre₀.concatTrace suf₀)).2
      have hu_s0 := (huniU.root_trace_vars_eq_univ hwfU (pre₀.concatTrace suf₀)).1
      have hL_compl : w0.qs2.toFinset = L_iᶜ := by
        ext v
        have hdisj := List.disjoint_of_nodup_append hnd_s0
        have hv := Finset.ext_iff.mp hu_s0 v
        simp only [List.toFinset_append, Finset.mem_union, Finset.mem_univ, iff_true] at hv
        rw [← hL_eq, Finset.mem_compl]
        constructor
        · intro hv2 hv1; exact hdisj (List.mem_toFinset.mp hv1) (List.mem_toFinset.mp hv2)
        · intro hvn1; exact hv.resolve_left hvn1
      exact ⟨wx.qs1, wx.qs2, prex, sufx, hacc_x.1, hacc_x.2, h1eq.trans hL_eq, h2eq.trans hL_compl⟩
    let qs1Fun (x : Assignment n) (hx : x ∈ F_b) : List (Fin n) := (hex_xi x hx).choose
    let qs2Fun (x : Assignment n) (hx : x ∈ F_b) : List (Fin n) := (hex_xi x hx).choose_spec.choose
    let preFun (x : Assignment n) (hx : x ∈ F_b) := (hex_xi x hx).choose_spec.choose_spec.choose
    let sufFun (x : Assignment n) (hx : x ∈ F_b) :=
      (hex_xi x hx).choose_spec.choose_spec.choose_spec.choose
    obtain ⟨U_i, hUcard, hUcov, hUforced⟩ := prop2_separated_matching_forced hwfU hFsub_phi
      (W := fun x => x ∈ F_b) (mid := mid_i) (L := L_i)
      qs1Fun qs2Fun preFun sufFun
      (fun x hx => (hex_xi x hx).choose_spec.choose_spec.choose_spec.choose_spec.1)
      (fun x hx => (hex_xi x hx).choose_spec.choose_spec.choose_spec.choose_spec.2.1)
      (fun x hx v hv => by
        rw [← (hex_xi x hx).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1, List.mem_toFinset]
        exact hv)
      (fun x hx v hv => by
        have hvc : v ∈ L_iᶜ := by
          rw [← (hex_xi x hx).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2, List.mem_toFinset]
          exact hv
        exact Finset.mem_compl.mp hvc)
      w0.hM w0.hM_sep
    exact ⟨U_i, w0.M, hUcard, w0.hM, w0.hM_chunk, hUcov, w0.hM_len, hUforced⟩
  let U_fun (i : Fin q) : Finset (Fin n) := (hUi i).choose
  let M_fun (i : Fin q) : List (Fin n × Fin n) := (hUi i).choose_spec.choose
  let U_b : Finset (Fin n) := (Finset.univ : Finset (Fin q)).biUnion U_fun
  let E_i (i : Fin q) : Finset (Fin n × Fin n) := (M_fun i).toFinset
  let E_b : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin q)).biUnion E_i
  have hM_eq_Ei : ∀ i : Fin q, (M_fun i).length = (E_i i).card := fun i =>
    (List.toFinset_card_of_nodup (hUi i).choose_spec.choose_spec.2.1.nodup).symm
  have hFb_le_res : F_b.card ≤ (phiRestrict G U_b).card := by
    apply Finset.card_le_card
    intro x hx
    refine Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hx).1, ?_⟩
    rw [decide_eq_true_eq]
    intro v hv
    obtain ⟨i, _, hvi⟩ := Finset.mem_biUnion.mp hv
    exact (hUi i).choose_spec.choose_spec.2.2.2.2.2 x hx v hvi
  let chunkOf (i : Fin q) : Finset (Fin n) :=
    ((qs₀.drop (i.1 * q)).take (if i.1 + 1 = q then n - i.1 * q else q)).toFinset
  have hchunk_disj : ∀ (i₁ i₂ : Fin q), i₁ ≠ i₂ → Disjoint (chunkOf i₁) (chunkOf i₂) := by
    intro i₁ i₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hmem : v ∈ qs₀ := by rw [← List.mem_toFinset, huniv₀]; exact Finset.mem_univ _
    have hq_len : ∀ j : Fin q, j.1 * q + (if j.1 + 1 = q then n - j.1 * q else q) ≤ qs₀.length := by
      intro j
      have hqq := Nat.sqrt_le n
      have hlenG : qs₀.length = n := hlen₀
      rw [hlenG]
      split_ifs with hl
      · have hle : j.1 * q ≤ n := le_trans (Nat.mul_le_mul_right q (Nat.le_of_lt j.isLt)) hqq
        dsimp only [n]; omega
      · have hm := Nat.mul_le_mul_right q (j.isLt : j.1 + 1 ≤ q)
        have hsum_q : j.1 * q + q = j.1.succ * q := by rw [Nat.succ_mul]
        exact le_trans (le_of_eq hsum_q) (le_trans hm hqq)
    have hlen1 := hq_len i₁
    have hlen2 := hq_len i₂
    rw [List.mem_toFinset] at hv1 hv2
    have hi1 := (mem_drop_take_iff_idxOf hnd₀ hlen1 hmem).mp hv1
    have hi2 := (mem_drop_take_iff_idxOf hnd₀ hlen2 hmem).mp hv2
    rcases Nat.lt_trichotomy i₁.1 i₂.1 with hlt | heq | hlt
    · have hc1 : ¬ (i₁.1 + 1 = q) := by omega
      simp only [hc1, ↓reduceIte] at hi1
      have hm1 : (i₁.1 + 1) * q ≤ i₂.1 * q := Nat.mul_le_mul_right q hlt
      rw [Nat.add_mul, Nat.one_mul] at hm1
      omega
    · exact hne (Fin.ext heq)
    · have hc2 : ¬ (i₂.1 + 1 = q) := by omega
      simp only [hc2, ↓reduceIte] at hi2
      have hm2 : (i₂.1 + 1) * q ≤ i₁.1 * q := Nat.mul_le_mul_right q hlt
      rw [Nat.add_mul, Nat.one_mul] at hm2
      omega
  have hsum_E : ∑ i : Fin q, (M_fun i).length ≤ 2 * E_b.card := by
    have hmem_chunk : ∀ i : Fin q, ∀ e ∈ E_i i, e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i := by
      intro i e he
      rw [List.mem_toFinset] at he
      simpa [chunkOf] using (hUi i).choose_spec.choose_spec.2.2.1 e he
    have hle_filt : ∀ i : Fin q,
        (M_fun i).length ≤ (E_b.filter fun e => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card := by
      intro i
      rw [hM_eq_Ei i]
      apply Finset.card_le_card
      intro e he
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, he⟩,
        decide_eq_true (hmem_chunk i e he)⟩
    have hsum_swap : ∑ i : Fin q, (E_b.filter fun e => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card =
        ∑ e ∈ E_b, (Finset.univ.filter fun i : Fin q => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    have h_at_most_two : ∀ e : Fin n × Fin n,
        (Finset.univ.filter fun i : Fin q => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card ≤ 2 := by
      intro e
      let f1 := Finset.univ.filter fun i : Fin q => decide (e.1 ∈ chunkOf i)
      let f2 := Finset.univ.filter fun i : Fin q => decide (e.2 ∈ chunkOf i)
      have hsub_u : (Finset.univ.filter fun i : Fin q => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)) ⊆
          f1 ∪ f2 := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
        rcases hi with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, decide_eq_true h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, decide_eq_true h2⟩)
      have h1 : f1.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi1 i₂ hi2 => by
        by_contra hne
        have m1 := decide_eq_true_eq.mp (Finset.mem_filter.mp hi1).2
        have m2 := decide_eq_true_eq.mp (Finset.mem_filter.mp hi2).2
        exact Finset.disjoint_left.mp (hchunk_disj i₁ i₂ hne) m1 m2
      have h2 : f2.card ≤ 1 := Finset.card_le_one.mpr fun i₁ hi1 i₂ hi2 => by
        by_contra hne
        have m1 := decide_eq_true_eq.mp (Finset.mem_filter.mp hi1).2
        have m2 := decide_eq_true_eq.mp (Finset.mem_filter.mp hi2).2
        exact Finset.disjoint_left.mp (hchunk_disj i₁ i₂ hne) m1 m2
      calc (Finset.univ.filter fun i : Fin q => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card
          ≤ (f1 ∪ f2).card := Finset.card_le_card hsub_u
        _ ≤ f1.card + f2.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    calc ∑ i : Fin q, (M_fun i).length
        ≤ ∑ i : Fin q, (E_b.filter fun e => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card :=
            Finset.sum_le_sum fun i _ => hle_filt i
      _ = ∑ e ∈ E_b, (Finset.univ.filter fun i : Fin q => decide (e.1 ∈ chunkOf i ∨ e.2 ∈ chunkOf i)).card :=
            hsum_swap
      _ ≤ ∑ _e ∈ E_b, 2 := Finset.sum_le_sum fun e _ => h_at_most_two e
      _ = 2 * E_b.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hEb_cov : E_b.card ≤ 6 * U_b.card := by
    apply matching_cover_card_le (razgonGraph_maxDeg_le_six k h) E_b
    · intro e he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      rw [List.mem_toFinset] at hei
      exact (hUi i).choose_spec.choose_spec.2.1.1 e hei
    · intro e he
      obtain ⟨i, _, hei⟩ := Finset.mem_biUnion.mp he
      rw [List.mem_toFinset] at hei
      have hcov := (hUi i).choose_spec.choose_spec.2.2.2.1 e hei
      have hmem_u : ∀ v : Fin n, v ∈ U_fun i → v ∈ U_b :=
        fun v hv => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hv⟩
      exact hcov.imp (hmem_u _) (hmem_u _)
  have hq_sum_le : q * ((k * Nat.log 2 q / 180) / 3) ≤ 12 * U_b.card := by
    have hlow : q * ((k * Nat.log 2 q / 180) / 3) ≤ ∑ i : Fin q, (M_fun i).length := by
      calc q * ((k * Nat.log 2 q / 180) / 3)
          = ∑ _i : Fin q, ((k * Nat.log 2 q / 180) / 3) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin q, (M_fun i).length :=
              Finset.sum_le_sum fun i _ => (hUi i).choose_spec.choose_spec.2.2.2.2.1
    omega
  have hUb_div : q * (k * Nat.log 2 n / theorem3CoreDivisor) ≤ U_b.card / scdtBoundDivisor 6 :=
    theorem3_ub_div_step (scdtBoundDivisor_pos 6) theorem3CoreDivisor_factored hlog_rel hq_sum_le
  have ht4 := theorem4_solution_counting_bound (razgonGraph_maxDeg_le_six k h) U_b
  have h4pow : ∀ a : Nat, 2 ^ (2 * a) = 4 ^ a := fun a => by rw [Nat.pow_mul]
  have hpow_tot : 2 ^ (q * (k * Nat.log 2 n / theorem3CoreDivisor)) * F.card ≤
      (4 * U.size) ^ q * F.card := by
    rw [Nat.mul_comm _ F.card]
    calc F.card * 2 ^ (q * (k * Nat.log 2 n / theorem3CoreDivisor))
        ≤ U.size ^ q * F_b.card * 2 ^ (q * (k * Nat.log 2 n / theorem3CoreDivisor)) :=
            Nat.mul_le_mul_right _ hF_bound
      _ = U.size ^ q * (F_b.card * 2 ^ (q * (k * Nat.log 2 n / theorem3CoreDivisor))) :=
            Nat.mul_assoc _ _ _
      _ ≤ U.size ^ q * ((phiRestrict G U_b).card * 2 ^ (U_b.card / scdtBoundDivisor 6)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul hFb_le_res (Nat.pow_le_pow_right (by omega) hUb_div))
      _ ≤ U.size ^ q * (phiSet G).card := Nat.mul_le_mul_left _ ht4
      _ ≤ U.size ^ q * (2 ^ (2 * q) * F.card) := Nat.mul_le_mul_left _ hratio
      _ = (4 * U.size) ^ q * F.card := by
            rw [h4pow q, ← Nat.mul_assoc, Nat.mul_comm (U.size ^ q) (4 ^ q), ← Nat.mul_pow]
  have hpow_q : (2 ^ (k * Nat.log 2 n / theorem3CoreDivisor)) ^ q ≤ (4 * U.size) ^ q := by
    rw [← Nat.pow_mul, Nat.mul_comm _ q]
    exact Nat.le_of_mul_le_mul_right hpow_tot hF_pos
  have hbase : 2 ^ (k * Nat.log 2 n / theorem3CoreDivisor) ≤ 4 * U.size :=
    (Nat.pow_le_pow_iff_left (Nat.ne_of_gt hq_pos)).mp hpow_q
  exact le_trans hbase (le_trans (Nat.mul_le_mul_left 4 hsizeU) (by rw [Nat.mul_assoc]))

/-- **Theorem 3 (Main Polynomial `Nat` Lower Bound, `theorem3_bounded_tw_nrobp_lower_bound`):**
For every `k ≥ theorem3MinK`, `G = razgonGraph k h` (`HasTreeWidth ≤ k - 1`) with `k ^ 10 ≤ n`,
and any `WellFormedOneNBP N` representing `F ⊆ ϕ(G)` with `|ϕ(G)| ≤ 2 ^ (2 * Nat.sqrt n) * |F|`,
`N.size ≥ n ^ (k / theorem3Divisor)`. -/
theorem theorem3_bounded_tw_nrobp_lower_bound {k h : Nat} (hk : theorem3MinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (N : OneNBP (razgonGraph k h).numV) (hwf : WellFormedOneNBP N = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : (phiSet (razgonGraph k h)).card ≤ 2 ^ (2 * Nat.sqrt (razgonGraph k h).numV) * F.card) :
    (razgonGraph k h).numV ^ (k / theorem3Divisor) ≤ N.size := by
  have hk8 : pmwMinK ≤ k := by
    dsimp [theorem3MinK, theorem3CoreDivisor, scdtBoundDivisor, pmwMinK] at hk ⊢; omega
  have hexp := theorem3_exp_lower_bound hk8 hk10 F N hwf hrep hsub hratio
  have hdiv_pos : 0 < theorem3CoreDivisor := by
    dsimp [theorem3CoreDivisor]; exact Nat.mul_pos (by omega) (scdtBoundDivisor_pos 6)
  have hn13 : 13 ≤ (razgonGraph k h).numV := by
    have h8 : 8 ^ 10 ≤ k ^ 10 := Nat.pow_le_pow_left hk8 10
    have h13 : 13 ≤ 8 ^ 10 := by decide
    exact le_trans h13 (le_trans h8 hk10)
  exact nat_pow_div_lower_from_two_pow hdiv_pos hk hn13 hexp

private theorem theorem3Divisor_pos : 0 < theorem3Divisor := by
  dsimp [theorem3Divisor, theorem3CoreDivisor]
  exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (scdtBoundDivisor_pos 6))

private theorem two_mul_theorem3Divisor_le_minK : 2 * theorem3Divisor ≤ theorem3MinK := by
  dsimp [theorem3MinK, theorem3Divisor, theorem3CoreDivisor]
  omega

/-- **Theorem 3 (Real `√n` and `rpow` Lower Bound, `theorem3_bounded_tw_nrobp_real_lower_bound`):**
Uses the exact `Real.sqrt n < Nat.sqrt n + 1 ≤ 2 * Nat.sqrt n` inequality
(`[P2-RAZGON17-NSQ-BOUND-ERROR]`) and real exponentiation (`theorem3RealDivisor = 2 * theorem3Divisor`)
to deduce `(n : ℝ) ^ ((k : ℝ) / theorem3RealDivisor) ≤ (N.size : ℝ)` whenever
`((phiSet G).card : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n * (F.card : ℝ)`. -/
theorem theorem3_bounded_tw_nrobp_real_lower_bound {k h : Nat} (hk : theorem3MinK ≤ k)
    (hk10 : k ^ 10 ≤ (razgonGraph k h).numV)
    (F : Finset (Assignment (razgonGraph k h).numV))
    (N : OneNBP (razgonGraph k h).numV) (hwf : WellFormedOneNBP N = true)
    (hrep : ∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F)
    (hsub : F ⊆ phiSet (razgonGraph k h))
    (hratio : ((phiSet (razgonGraph k h)).card : ℝ) ≤
      (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ)) :
    ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤ (N.size : ℝ) := by
  let n := (razgonGraph k h).numV
  let q := Nat.sqrt n
  have hk8 : 8 ≤ k := by
    have h16 : 8 ≤ theorem3MinK := by
      dsimp [theorem3MinK, theorem3CoreDivisor]
      have := scdtBoundDivisor_pos 6
      omega
    omega
  have hn8 : 8 ^ 10 ≤ n := le_trans (Nat.pow_le_pow_left hk8 10) hk10
  have hq_ge : 32768 ≤ q := (nat_log2_n_le_three_mul_log2_sqrt hn8).1
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ ((2 * q : Nat) : ℝ) := by
    have hlt_nat : n < (q + 1) ^ 2 := by simpa [Nat.pow_two] using Nat.lt_succ_sqrt' n
    have hlt_real : (n : ℝ) ≤ (((2 * q : Nat) : ℝ)) ^ 2 := by
      have hnat2 : n ≤ (2 * q) ^ 2 := by
        have : q + 1 ≤ 2 * q := by omega
        exact le_trans (Nat.le_of_lt hlt_nat) (Nat.pow_le_pow_left this 2)
      exact_mod_cast hnat2
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hlt_real⟩
  have h2pow_le : (2 : ℝ) ^ Real.sqrt (n : ℝ) ≤ ((2 ^ (2 * q) : Nat) : ℝ) := by
    have h1 : (2 : ℝ) ^ Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ ((2 * q : Nat) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hsqrt_le
    rw [Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hratio_nat : (phiSet (razgonGraph k h)).card ≤ 2 ^ (2 * q) * F.card := by
    have hreal : ((phiSet (razgonGraph k h)).card : ℝ) ≤ ((2 ^ (2 * q) * F.card : Nat) : ℝ) := by
      rw [Nat.cast_mul]
      exact le_trans hratio (mul_le_mul_of_nonneg_right h2pow_le (Nat.cast_nonneg _))
    exact_mod_cast hreal
  have hnat_lb := theorem3_bounded_tw_nrobp_lower_bound hk hk10 F N hwf hrep hsub hratio_nat
  have hdiv_le : (k : ℝ) / (theorem3RealDivisor : ℝ) ≤ ((k / theorem3Divisor : Nat) : ℝ) := by
    have hD_pos : (0 : ℝ) < (theorem3Divisor : ℝ) := Nat.cast_pos.mpr theorem3Divisor_pos
    have hR_eq : (theorem3RealDivisor : ℝ) = 2 * (theorem3Divisor : ℝ) := by
      simp [theorem3RealDivisor]
    rw [hR_eq, div_le_iff₀ (by positivity)]
    have hm : k ≤ 2 * (k / theorem3Divisor) * theorem3Divisor := by
      have hk_ge_2d : 2 * theorem3Divisor ≤ k := le_trans two_mul_theorem3Divisor_le_minK hk
      have hdiv_ge2 : 2 ≤ k / theorem3Divisor :=
        (Nat.le_div_iff_mul_le theorem3Divisor_pos).mpr hk_ge_2d
      have hrem := Nat.lt_div_mul_add (a := k) (b := theorem3Divisor) theorem3Divisor_pos
      nlinarith
    have hm_nat : k ≤ (k / theorem3Divisor) * (2 * theorem3Divisor) :=
      calc k ≤ 2 * (k / theorem3Divisor) * theorem3Divisor := hm
        _ = (k / theorem3Divisor) * (2 * theorem3Divisor) := by ring
    exact_mod_cast hm_nat
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hrpow : (n : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤
      ((n ^ (k / theorem3Divisor) : Nat) : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_exponent_le hn1 hdiv_le
    simpa [Real.rpow_natCast] using h1
  exact le_trans hrpow (by exact_mod_cast hnat_lb)

private theorem ternSize_ge_three_pow (h : Nat) : 3 ^ h ≤ ternSize h := by
  induction h with
  | zero => simp [ternSize]
  | succ h ih =>
      rw [ternSize, Nat.pow_succ, Nat.mul_comm]
      omega

/-- **Quantified Class Existence (`exists_bounded_tw_class_hard_for_nrobp`):** For every
`k ≥ theorem3MinK`, there is an infinite bounded-treewidth family `G = razgonGraph k h` (`h ≥ k^10`)
with primal treewidth `≤ k - 1`, max-degree `≤ 6`, `|V(G)| ≥ k ^ 10`, and full `n^{k / C}` NROBP
lower bound for every `F ⊆ ϕ(G)` within factor `2^{√n}`. -/
theorem exists_bounded_tw_class_hard_for_nrobp {k : Nat} (hk : theorem3MinK ≤ k) :
    ∃ h₀ : Nat, ∀ h ≥ h₀,
      HasTreeWidth (razgonGraph k h).toHypergraph (k - 1) ∧
      (razgonGraph k h).HasMaxDeg 6 ∧
      k ^ 10 ≤ (razgonGraph k h).numV ∧
      ∀ (F : Finset (Assignment (razgonGraph k h).numV))
        (N : OneNBP (razgonGraph k h).numV),
        WellFormedOneNBP N = true →
        (∀ x : Assignment (razgonGraph k h).numV, evalOneNBP N x = true ↔ x ∈ F) →
        F ⊆ phiSet (razgonGraph k h) →
        ((phiSet (razgonGraph k h)).card : ℝ) ≤
          (2 : ℝ) ^ Real.sqrt ((razgonGraph k h).numV : ℝ) * (F.card : ℝ) →
        ((razgonGraph k h).numV : ℝ) ^ ((k : ℝ) / (theorem3RealDivisor : ℝ)) ≤ (N.size : ℝ) := by
  refine ⟨k ^ 10, fun h hh => ?_⟩
  have hk4 : 4 ≤ k := by dsimp [theorem3MinK, theorem3CoreDivisor, scdtBoundDivisor] at hk; omega
  have hk10 : k ^ 10 ≤ (razgonGraph k h).numV := by
    have h1 : h ≤ 3 ^ h := by
      clear hk hh hk4
      induction h with
      | zero => simp
      | succ m ih =>
          have hpow_pos : 1 ≤ 3 ^ m := Nat.pow_pos (by omega)
          rw [Nat.pow_succ]; omega
    have h2 : ternSize h ≤ (razgonGraph k h).numV := by
      change ternSize h ≤ ternSize h * (2 * (k / 4))
      have hm_pos : 1 ≤ 2 * (k / 4) := by omega
      exact Nat.le_mul_of_pos_right _ hm_pos
    exact le_trans hh (le_trans h1 (le_trans (ternSize_ge_three_pow h) h2))
  exact ⟨(razgonGraph_treeWidth_le hk4).1, razgonGraph_maxDeg_le_six k h, hk10,
    fun F N hwf hrep hsub hrat =>
      theorem3_bounded_tw_nrobp_real_lower_bound hk hk10 F N hwf hrep hsub hrat⟩

end PNP.BoundedTreewidthNROBPLowerBoundTheorem
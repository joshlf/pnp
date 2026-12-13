/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DecDNNFToOneNBPCompression
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Semantic Equivalence, Repaired `Theorem 3.1` / `Corollary 3.2`, & `N = 7` Refutation (`BLRS13`)

Completes the full constructive compilation from any `WellFormedDecDNNF` to a deterministic
`WellFormedOneNBP` (`isDet = true`) for Section 4.1–4.3 of Beame, Li, Roy, & Suciu
(`https://arxiv.org/abs/1309.6815`):

1. **`Lemma 4.3` Semantic Equivalence (`compileDecDNNFToOneNBP_eval`):**
   - Defines `evalStack D (u, s) x := evalAt D u x && s.all (fun z => evalAt D (heavyChildOf D z) x)`,
     proves invariance under `resolveNoop` (`evalStack_resolveNoop`), and proves by strong
     induction on the topological state index that `evalOneNBP (compileDecDNNFToOneNBP D) x =
     evalDecDNNF D x` — even when `1`-sinks are shared.
2. **Combinatorial Stack Counting & `[BLRS13-E1]` Repaired Bounds:**
   - Proves `sum_choose_le_succ_pow`: `∑ i ∈ Finset.range (L + 1), Nat.choose M i ≤ (M + 1) ^ L`.
   - Proves `(stacksAt D u).length ≤ ∑ i ≤ L, choose M_root i ≤ (M_root + 1) ^ L` via the
     canonical stack-to-`Finset` injection (`stack_eq_of_toFinset_eq`).
   - Defines `decDNNFToOneNBP B := compileDecDNNFToOneNBP (normalizeDecDNNF B)` and proves
     repaired `Theorem 3.1` (`size ≤ N * ∑ choose M i ≤ N * (M + 1) ^ L`) and `Corollary 3.2`
     (`size ≤ N * N ^ Nat.log 2 N = N ^ (Nat.log 2 N + 1)`).
3. **Kernel-Checked `[BLRS13-E1]` Counterexample (`counterex7DecDNNF`):**
   - Exhibits the exact `7`-node `X -> (AND(Y, Z), Y)` `DecDNNF` with shared `0`-sink and
     separate `1`-sinks (`M = 1, L = 1`), refuting the printed `N * M ^ L = 7` bound twice:
     `(noopStates counterex7DecDNNF).length = 10 > 7` and
     `(compileDecDNNFToOneNBP counterex7DecDNNF).size = 8 > 7`, while `8 ≤ 14 = 7 * (1 + 1)^1`.
-/

set_option autoImplicit false

namespace PNP.DecDNNFToOneNBPTheorem

open PNP.FiniteSearch
open PNP.ReadOnceNBPProofCore
open PNP.Razgon25MainstreamDNNFCore
open PNP.DecDNNFToOneNBPCore
open PNP.DecDNNFToOneNBPCompression

/-! ## Section 1: `Lemma 4.3` — Semantic Equivalence of `(u, s)` Compilation -/

/-- Exact Boolean evaluation of a Section 4.2 state `(u, s)`: sub-DAG `D_u` conjoined with
every pending heavy child `D_{heavy(z)}` (`z ∈ s`). -/
def evalStack {n : Nat} (D : DecDNNF n) (st : FState) (x : Assignment n) : Bool :=
  evalAt D st.1 x && st.2.all (fun z => evalAt D (heavyChildOf D z) x)

private theorem evalStack_noopNext {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st : FState} (hr : ReachableStackState D st) (hn : isNoop D st = true)
    (x : Assignment n) :
    evalStack D (noopNext D st) x = evalStack D st x := by
  dsimp only [isNoop] at hn
  simp only [hr.lt_len, ↓reduceDIte] at hn
  rcases st with ⟨u, s⟩
  rcases hnd : D.nodes.getD u .falseSink with _ | _ | ⟨_, _, _⟩ | ⟨c₀, c₁⟩
  · rw [hnd] at hn; cases hn
  · rw [hnd] at hn
    cases s with
    | nil => simp at hn
    | cons z s' =>
        dsimp only [evalStack, noopNext]
        rw [hnd]
        dsimp only
        rw [evalAt_step x hwf hr.lt_len, hnd]
        simp only [List.all_cons, Bool.true_and]
  · rw [hnd] at hn; cases hn
  · obtain ⟨hcases, _, _, _, _, _, _, _⟩ := lightHeavy_props hwf hnvf hr.lt_len hnd
    dsimp only [evalStack, noopNext]
    rw [hnd]
    dsimp only
    rw [evalAt_step x hwf hr.lt_len, hnd]
    dsimp only [DecDNNFNode.evalStep]
    simp only [List.all_cons]
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Bool.and_assoc]
    · rw [h1, h2, Bool.and_comm (evalAt D c₀ x) (evalAt D c₁ x), Bool.and_assoc]

/-- `resolveNoop D` preserves `evalStack D st x` on every `ReachableStackState`. -/
theorem evalStack_resolveNoop {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    ∀ (rk : Nat) (st : FState), stateRank D st = rk → ReachableStackState D st →
      ∀ x : Assignment n, evalStack D (resolveNoop D st) x = evalStack D st x := by
  intro rk
  induction rk using Nat.strongRecOn with
  | ind rk ih =>
      intro st hrk hr x
      by_cases hn : isNoop D st = true
      · obtain ⟨hstep, hlt, heq⟩ := resolveNoop_step_of_isNoop hwf hnvf hr hn
        have hr_next := reachableStackState_of_FStep hwf hnvf hr hstep
        have hih := ih (stateRank D (noopNext D st)) (hrk ▸ hlt) (noopNext D st) rfl hr_next x
        rw [heq, hih, evalStack_noopNext hwf hnvf hr hn x]
      · have hres : resolveNoop D st = st := by
          conv_lhs => unfold resolveNoop; dsimp only
          split_ifs with hc
          · exact False.elim (hn hc.1)
          · rfl
        rw [hres]

private theorem getD_of_idxOf_sorted {n : Nat} {D : DecDNNF n} {st : FState}
    (hmem : st ∈ nonNoopStatesSorted D) :
    (nonNoopStatesSorted D).getD (stateIdx D st) (0, []) = st := by
  dsimp only [stateIdx]
  have hlt : (nonNoopStatesSorted D).idxOf st < (nonNoopStatesSorted D).length :=
    List.idxOf_lt_length_iff.mpr hmem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  exact List.getElem_idxOf hlt

private theorem branch_children_resolveNoop {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {st : FState} (hr : ReachableStackState D st) (hmem : st.2 ∈ stacksAt D st.1)
    {v : Fin n} {lo hi : Nat} (hnd : D.nodes.getD st.1 .falseSink = .branch v lo hi) :
    let stLo := resolveNoop D (lo, st.2)
    let stHi := resolveNoop D (hi, st.2)
    ReachableStackState D (lo, st.2) ∧
    ReachableStackState D (hi, st.2) ∧
    stLo ∈ nonNoopStatesSorted D ∧
    stHi ∈ nonNoopStatesSorted D := by
  have hr_lo := reachableStackState_of_FStep hwf hnvf hr (FStep.type2Lo hr.lt_len hnd)
  have hr_hi := reachableStackState_of_FStep hwf hnvf hr (FStep.type2Hi hr.lt_len hnd)
  obtain ⟨P, hP⟩ := (mem_stacksAt_iff_path hwf hnvf hr.lt_len st.2).mp hmem
  have hs_lo : (lo, st.2).2 ∈ stacksAt D (lo, st.2).1 := by
    rw [mem_stacksAt_iff_path hwf hnvf hr_lo.lt_len]
    exact ⟨DecDNNFPath.branchLo P hr.lt_len v lo hi hnd, by
      simpa [DecDNNFPath.lightStack] using hP⟩
  have hs_hi : (hi, st.2).2 ∈ stacksAt D (hi, st.2).1 := by
    rw [mem_stacksAt_iff_path hwf hnvf hr_hi.lt_len]
    exact ⟨DecDNNFPath.branchHi P hr.lt_len v lo hi hnd, by
      simpa [DecDNNFPath.lightStack] using hP⟩
  have hres_lo := resolveNoop_spec hwf hnvf (stateRank D (lo, st.2)) (lo, st.2) rfl hr_lo hs_lo
  have hres_hi := resolveNoop_spec hwf hnvf (stateRank D (hi, st.2)) (hi, st.2) rfl hr_hi hs_hi
  exact ⟨hr_lo, hr_hi,
    (mem_nonNoopStatesSorted_iff D _).mpr ⟨hres_lo.1.lt_len, hres_lo.2.2.1, hres_lo.2.1⟩,
    (mem_nonNoopStatesSorted_iff D _).mpr ⟨hres_hi.1.lt_len, hres_hi.2.2.1, hres_hi.2.1⟩⟩

/-- Every compiled node `i` evaluates identically to `evalStack D (nonNoopStatesSorted[i]) x`. -/
theorem evalOneNBPNodes_compileDecDNNFToOneNBP {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    (x : Assignment n) :
    let N := compileDecDNNFToOneNBP D
    ∀ i : Nat, i < N.nodes.length →
      (evalOneNBPNodes x N.nodes []).getD i false =
        evalStack D ((nonNoopStatesSorted D).getD i (0, [])) x := by
  intro N i
  have hwfN := (compileDecDNNFToOneNBP_wellFormed hwf hnvf).1
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi
      have hiL : i < (nonNoopStatesSorted D).length := by
        simpa [N, compileDecDNNFToOneNBP, List.length_map] using hi
      let st := (nonNoopStatesSorted D).getD i (0, [])
      have hst_mem : st ∈ nonNoopStatesSorted D := by
        dsimp only [st]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiL]
        exact List.getElem_mem hiL
      have hst_props := (mem_nonNoopStatesSorted_iff D st).mp hst_mem
      have hr_st := reachableStackState_of_mem_stacksAt hwf hnvf hst_props.1 hst_props.2.1
      have hgetN : N.nodes.getD i .falseSink = compileStateToOneNBPNode D st := by
        simp only [N, compileDecDNNFToOneNBP, st, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_eq_getElem hiL]
        rfl
      rw [evalOneNBPNodes_getD_step x hwfN hi]
      have haN := (wellFormedOneNBP_iff.mp hwfN).2 i hi
      rw [hgetN] at haN ⊢
      dsimp only [compileStateToOneNBPNode] at haN ⊢
      rcases hnd : D.nodes.getD st.1 .falseSink with _ | _ | ⟨v, lo, hi_c⟩ | ⟨c₀, c₁⟩
      · dsimp only [OneNBPNode.evalStep, evalStack]
        rw [evalAt_step x hwf hr_st.lt_len, hnd]
        rfl
      · have hemt : st.2.isEmpty = true := by
          have hni := hst_props.2.2
          dsimp only [isNoop] at hni
          simp only [hr_st.lt_len, ↓reduceDIte] at hni
          rw [hnd] at hni
          simpa using hni
        have hnil : st.2 = [] := List.isEmpty_iff.mp hemt
        dsimp only [OneNBPNode.evalStep, evalStack]
        rw [evalAt_step x hwf hr_st.lt_len, hnd, hnil]
        rfl
      · rw [hnd] at haN
        dsimp only at haN ⊢
        obtain ⟨hidx_lo, hidx_hi, _, _⟩ := haN
        obtain ⟨hr_lo, hr_hi, hmem_lo, hmem_hi⟩ :=
          branch_children_resolveNoop hwf hnvf hr_st hst_props.2.1 hnd
        let stLo := resolveNoop D (lo, st.2)
        let stHi := resolveNoop D (hi_c, st.2)
        have hih_lo := ih (stateIdx D stLo) hidx_lo (lt_trans hidx_lo hi)
        have hih_hi := ih (stateIdx D stHi) hidx_hi (lt_trans hidx_hi hi)
        rw [getD_of_idxOf_sorted hmem_lo,
          evalStack_resolveNoop hwf hnvf (stateRank D (lo, st.2)) (lo, st.2) rfl hr_lo x] at hih_lo
        rw [getD_of_idxOf_sorted hmem_hi,
          evalStack_resolveNoop hwf hnvf (stateRank D (hi_c, st.2)) (hi_c, st.2) rfl hr_hi x] at hih_hi
        dsimp only [OneNBPNode.evalStep]
        rw [hih_lo, hih_hi]
        dsimp only [evalStack]
        rw [evalAt_step x hwf hr_st.lt_len, hnd]
        dsimp only [DecDNNFNode.evalStep]
        cases x v <;> rfl
      · have hn_true : isNoop D st = true := by
          dsimp only [isNoop]
          simp only [hr_st.lt_len, ↓reduceDIte]
          rw [hnd]
        rw [hst_props.2.2] at hn_true
        cases hn_true

/-- **`Lemma 4.3` Main Theorem (`compileDecDNNFToOneNBP_eval`):**
For any normalized `DecDNNF` (`WellFormedDecDNNF D = true`, `NoVarFreeConjChild D = true`),
the compiled deterministic `OneNBP` computes the exact same Boolean function as `D`. -/
theorem compileDecDNNFToOneNBP_eval {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    (x : Assignment n) :
    evalOneNBP (compileDecDNNFToOneNBP D) x = evalDecDNNF D x := by
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hr_root : ReachableStackState D (D.root, []) := by
    simpa [DecDNNFPath.lightStack] using reachableStackState_of_path hwf hnvf (DecDNNFPath.start D.root)
  have hs_root : ([] : List Nat) ∈ stacksAt D D.root :=
    (mem_stacksAt_iff_path hwf hnvf hroot []).mpr
      ⟨DecDNNFPath.start D.root, by simp [DecDNNFPath.lightStack]⟩
  have hres_root := resolveNoop_spec hwf hnvf (stateRank D (D.root, [])) (D.root, []) rfl
    hr_root hs_root
  have hmem_root : resolveNoop D (D.root, []) ∈ nonNoopStatesSorted D :=
    (mem_nonNoopStatesSorted_iff D _).mpr ⟨hres_root.1.lt_len, hres_root.2.2.1, hres_root.2.1⟩
  have hwfN := (compileDecDNNFToOneNBP_wellFormed hwf hnvf).1
  have hrootN := (wellFormedOneNBP_iff.mp hwfN).1
  dsimp only [evalOneNBP]
  rw [evalOneNBPNodes_compileDecDNNFToOneNBP hwf hnvf x _ hrootN]
  have hidx_eq : (compileDecDNNFToOneNBP D).root = stateIdx D (resolveNoop D (D.root, [])) := rfl
  rw [hidx_eq, getD_of_idxOf_sorted hmem_root,
    evalStack_resolveNoop hwf hnvf (stateRank D (D.root, [])) (D.root, []) rfl hr_root x]
  dsimp only [evalStack, evalDecDNNF, List.all]
  rw [Bool.and_true]

/-! ## Section 2: Combinatorial Size Bound & Repaired `Theorem 3.1` / `Corollary 3.2` -/

private theorem choose_le_mul_choose (M L : Nat) :
    Nat.choose M (L + 1) ≤ M * Nat.choose M L := by
  by_cases hml : M ≤ L
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hml)]
    exact Nat.zero_le _
  · have heq := Nat.choose_succ_right_eq M L
    have h1 : Nat.choose M (L + 1) ≤ Nat.choose M (L + 1) * (L + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos L)
    have h2 : Nat.choose M L * (M - L) ≤ Nat.choose M L * M :=
      Nat.mul_le_mul_left _ (Nat.sub_le M L)
    rw [heq] at h1
    rw [Nat.mul_comm M (Nat.choose M L)]
    exact le_trans h1 h2

/-- Repaired combinatorial inequality (`[BLRS13-E1]`):
`∑ i ∈ Finset.range (L + 1), Nat.choose M i ≤ (M + 1) ^ L`. -/
theorem sum_choose_le_succ_pow (M L : Nat) :
    ∑ i ∈ Finset.range (L + 1), Nat.choose M i ≤ (M + 1) ^ L := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have hsingle : Nat.choose M L ≤ ∑ i ∈ Finset.range (L + 1), Nat.choose M i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self L))
      have hch : Nat.choose M (L + 1) ≤ M * ∑ i ∈ Finset.range (L + 1), Nat.choose M i :=
        le_trans (choose_le_mul_choose M L) (Nat.mul_le_mul_left M hsingle)
      calc
        (∑ i ∈ Finset.range (L + 1), Nat.choose M i) + Nat.choose M (L + 1)
            ≤ (∑ i ∈ Finset.range (L + 1), Nat.choose M i) +
                M * (∑ i ∈ Finset.range (L + 1), Nat.choose M i) := Nat.add_le_add_left hch _
        _ = (M + 1) * ∑ i ∈ Finset.range (L + 1), Nat.choose M i := by ring
        _ ≤ (M + 1) * (M + 1) ^ L := Nat.mul_le_mul_left (M + 1) ih

/-- Cardinality bound on `stacksAt D u` via `stack_eq_of_toFinset_eq`:
`(stacksAt D u).length ≤ ∑ i ∈ Finset.range (maxLightDepth D + 1), Nat.choose (andCountAt D D.root) i`. -/
theorem stacksAt_length_le_sum_choose {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true)
    {u : Nat} (hu : u < D.nodes.length) :
    (stacksAt D u).length ≤
      ∑ i ∈ Finset.range (maxLightDepth D + 1), Nat.choose (andCountAt D D.root) i := by
  let M := andCountAt D D.root
  let L := maxLightDepth D
  let dom := (stacksAt D u).toFinset
  let cod := (Finset.range (L + 1)).biUnion fun i => (subAndNodes D D.root).powersetCard i
  have hlen : (stacksAt D u).length = dom.card := by
    rw [List.toFinset_card_of_nodup (stacksAt_nodup D u)]
  have hmaps : ∀ s ∈ dom, s.toFinset ∈ cod := by
    intro s hs
    have hs_mem : s ∈ stacksAt D u := List.mem_toFinset.mp hs
    have hr := reachableStackState_of_mem_stacksAt hwf hnvf hu hs_mem
    have hsub : s.toFinset ⊆ subAndNodes D D.root := stack_toFinset_subset_subAndNodes hwf hnvf hr
    have hnd := validStack_nodup hwf hnvf hr.valid_stack
    have hcard_eq : s.toFinset.card = s.length := List.toFinset_card_of_nodup hnd
    have hlen_le := stack_length_add_lightDepth_le hwf hnvf hr.mem_root hr.stack_root hr.valid_stack
    have hcard_le : s.toFinset.card ≤ L :=
      le_trans (le_of_eq hcard_eq) (le_trans (Nat.le_add_right _ _) hlen_le)
    exact Finset.mem_biUnion.mpr ⟨s.toFinset.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hcard_le),
      Finset.mem_powersetCard.mpr ⟨hsub, rfl⟩⟩
  have hinj : Set.InjOn List.toFinset (↑dom : Set (List Nat)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have h1 := reachableStackState_of_mem_stacksAt hwf hnvf hu (List.mem_toFinset.mp hs₁)
    have h2 := reachableStackState_of_mem_stacksAt hwf hnvf hu (List.mem_toFinset.mp hs₂)
    exact stack_eq_of_toFinset_eq hwf hnvf h1.valid_stack h2.valid_stack heq
  have hcard1 : dom.card ≤ cod.card := Finset.card_le_card_of_injOn List.toFinset hmaps hinj
  have hcard2 : cod.card ≤ ∑ i ∈ Finset.range (L + 1), ((subAndNodes D D.root).powersetCard i).card :=
    Finset.card_biUnion_le
  have hcard3 :
      ∑ i ∈ Finset.range (L + 1), ((subAndNodes D D.root).powersetCard i).card =
      ∑ i ∈ Finset.range (L + 1), Nat.choose M i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.card_powersetCard i (subAndNodes D D.root)
  rw [hlen, ← hcard3]
  exact le_trans hcard1 hcard2

/-- Exact node-count bound on `noopStates D` (`|F_noop|`) and `(compileDecDNNFToOneNBP D).size`. -/
theorem compileDecDNNFToOneNBP_size_bound {n : Nat} {D : DecDNNF n}
    (hwf : WellFormedDecDNNF D = true) (hnvf : NoVarFreeConjChild D = true) :
    let M := andCountAt D D.root
    let L := maxLightDepth D
    (noopStates D).length ≤ D.size * ∑ i ∈ Finset.range (L + 1), Nat.choose M i ∧
    (noopStates D).length ≤ D.size * (M + 1) ^ L ∧
    (compileDecDNNFToOneNBP D).size ≤ D.size * ∑ i ∈ Finset.range (L + 1), Nat.choose M i ∧
    (compileDecDNNFToOneNBP D).size ≤ D.size * (M + 1) ^ L ∧
    (compileDecDNNFToOneNBP D).size ≤ D.size * (D.conjCount + 1) ^ L := by
  intro M L
  let S := ∑ i ∈ Finset.range (L + 1), Nat.choose M i
  have hsum_map : ∀ (xs : List Nat) (B : Nat),
      (∀ u ∈ xs, (stacksAt D u).length ≤ B) →
      (xs.map fun u => (stacksAt D u).length).sum ≤ xs.length * B := by
    intro xs B hxs
    induction xs with
    | nil => simp
    | cons a as ih =>
        rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
          Nat.add_comm (as.length * B) B]
        exact Nat.add_le_add (hxs a List.mem_cons_self)
          (ih fun u hu => hxs u (List.mem_cons_of_mem a hu))
  have hnoop_sum : (noopStates D).length ≤ D.size * S := by
    dsimp only [noopStates]
    rw [List.length_flatMap]
    have hmap_eq :
        ((List.range D.nodes.length).map fun u => ((stacksAt D u).map fun s => (u, s)).length) =
        ((List.range D.nodes.length).map fun u => (stacksAt D u).length) := by
      congr 1
      ext u
      exact List.length_map _
    rw [hmap_eq]
    have hle := hsum_map (List.range D.nodes.length) S fun u hu =>
      stacksAt_length_le_sum_choose hwf hnvf (List.mem_range.mp hu)
    simpa [DecDNNF.size, List.length_range] using hle
  have hpow := sum_choose_le_succ_pow M L
  have hnoop_pow : (noopStates D).length ≤ D.size * (M + 1) ^ L :=
    le_trans hnoop_sum (Nat.mul_le_mul_left D.size hpow)
  have hcomp_sum : (compileDecDNNFToOneNBP D).size ≤ D.size * S :=
    le_trans (compileDecDNNFToOneNBP_size_le_noopStates D) hnoop_sum
  have hcomp_pow : (compileDecDNNFToOneNBP D).size ≤ D.size * (M + 1) ^ L :=
    le_trans (compileDecDNNFToOneNBP_size_le_noopStates D) hnoop_pow
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hm_le : M ≤ D.conjCount := andCountAt_le_conjCount hwf hroot
  have hcomp_conj : (compileDecDNNFToOneNBP D).size ≤ D.size * (D.conjCount + 1) ^ L :=
    le_trans hcomp_pow (Nat.mul_le_mul_left D.size
      (Nat.pow_le_pow_left (Nat.add_le_add_right hm_le 1) L))
  exact ⟨hnoop_sum, hnoop_pow, hcomp_sum, hcomp_pow, hcomp_conj⟩

/-- Full compilation from any `WellFormedDecDNNF` via `[BLRS13-E2]` normalization into a
deterministic `OneNBP`. -/
def decDNNFToOneNBP {n : Nat} (B : DecDNNF n) : OneNBP n :=
  compileDecDNNFToOneNBP (normalizeDecDNNF B)

/-- **`Theorem 3.1` Repaired (`[BLRS13-E1, E2]`):**
Every `WellFormedDecDNNF B` compiles into a semantically equivalent, deterministic
`WellFormedOneNBP` of size `≤ N * (∑ i ≤ L, Nat.choose M i) ≤ N * (M + 1) ^ L ≤ N * (conjCount + 1) ^ L`
(after `[BLRS13-E2]` normalization `D = normalizeDecDNNF B`). -/
theorem theorem3_1_repaired_decDNNF_to_oneNBP {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) :
    let D := normalizeDecDNNF B
    let N := decDNNFToOneNBP B
    let M := andCountAt D D.root
    let L := maxLightDepth D
    WellFormedOneNBP N = true ∧
    N.isDet = true ∧
    (∀ x : Assignment n, evalOneNBP N x = evalDecDNNF B x) ∧
    N.size ≤ B.size * ∑ i ∈ Finset.range (L + 1), Nat.choose M i ∧
    N.size ≤ B.size * (M + 1) ^ L ∧
    N.size ≤ B.size * (B.conjCount + 1) ^ L := by
  intro D N M L
  obtain ⟨hwfD, hnvfD, hszD, hconjD, hevalD⟩ := normalizeDecDNNF_spec hwf
  obtain ⟨hwfN, hdetN⟩ := compileDecDNNFToOneNBP_wellFormed hwfD hnvfD
  have hevalN : ∀ x : Assignment n, evalOneNBP N x = evalDecDNNF B x := fun x => by
    dsimp only [N, decDNNFToOneNBP]
    rw [compileDecDNNFToOneNBP_eval hwfD hnvfD x, hevalD x]
  obtain ⟨_, _, hsum, hpow, hconj_d⟩ := compileDecDNNFToOneNBP_size_bound hwfD hnvfD
  rw [hszD] at hsum hpow hconj_d
  have hconj_b : N.size ≤ B.size * (B.conjCount + 1) ^ L :=
    le_trans hconj_d (Nat.mul_le_mul_left B.size
      (Nat.pow_le_pow_left (Nat.add_le_add_right hconjD 1) L))
  exact ⟨hwfN, hdetN, hevalN, hsum, hpow, hconj_b⟩

/-- **`Corollary 3.2` Repaired (`[BLRS13-E1, E2]`):**
Every `WellFormedDecDNNF B` compiles into a semantically equivalent, deterministic
`WellFormedOneNBP` of quasipolynomial size `≤ N * N ^ Nat.log 2 N = N ^ (Nat.log 2 N + 1)`. -/
theorem corollary3_2_quasipolynomial_decDNNF_to_oneNBP {n : Nat} {B : DecDNNF n}
    (hwf : WellFormedDecDNNF B = true) :
    let N := decDNNFToOneNBP B
    WellFormedOneNBP N = true ∧
    N.isDet = true ∧
    (∀ x : Assignment n, evalOneNBP N x = evalDecDNNF B x) ∧
    N.size ≤ B.size * B.size ^ Nat.log 2 B.size ∧
    N.size ≤ B.size ^ (Nat.log 2 B.size + 1) := by
  intro N
  let D := normalizeDecDNNF B
  obtain ⟨hwfD, hnvfD, hszD, _, _⟩ := normalizeDecDNNF_spec hwf
  obtain ⟨hwfN, hdetN, hevalN, _, hpow, _⟩ := theorem3_1_repaired_decDNNF_to_oneNBP hwf
  obtain ⟨_, hm_le, hlog_le⟩ := two_pow_maxLightDepth_le hwfD hnvfD
  rw [hszD] at hm_le hlog_le
  have hroot := (wellFormedDecDNNF_iff.mp hwf).1
  have hpos : 1 ≤ B.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hroot
  have hstep1 : (andCountAt D D.root + 1) ^ maxLightDepth D ≤ B.size ^ maxLightDepth D :=
    Nat.pow_le_pow_left hm_le _
  have hstep2 : B.size ^ maxLightDepth D ≤ B.size ^ Nat.log 2 B.size :=
    Nat.pow_le_pow_right hpos hlog_le
  have hqpoly : N.size ≤ B.size * B.size ^ Nat.log 2 B.size :=
    le_trans hpow (Nat.mul_le_mul_left B.size (le_trans hstep1 hstep2))
  have hqpoly' : N.size ≤ B.size ^ (Nat.log 2 B.size + 1) := by
    simpa [pow_succ'] using hqpoly
  exact ⟨hwfN, hdetN, hevalN, hqpoly, hqpoly'⟩

/-! ## Section 3: Kernel-Checked Refutation of Printed `N * M^L` (`N = 7` Witness) -/

/-- Exact node count of `compileDecDNNFToOneNBP D`: equals the number of non-no-op
reachable Section 4.2 states without expanding topological sorting. -/
theorem compileDecDNNFToOneNBP_size_eq_filter {n : Nat} (D : DecDNNF n) :
    (compileDecDNNFToOneNBP D).size =
      ((noopStates D).filter fun st => !(isNoop D st)).length := by
  have hlen_ins : ∀ (x : FState) (ys : List FState),
      (insertByRank D x ys).length = ys.length + 1 := by
    intro x ys
    induction ys with
    | nil => rfl
    | cons z zs ih => dsimp only [insertByRank]; split_ifs <;> simp [ih]
  have hlen_sort : ∀ (xs : List FState), (sortByRank D xs).length = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons z zs ih => dsimp only [sortByRank]; rw [hlen_ins, ih]; rfl
  dsimp only [OneNBP.size, compileDecDNNFToOneNBP, nonNoopStatesSorted]
  rw [List.length_map, hlen_sort]

/-- Exact `[BLRS13-E1]` `7`-node `DecDNNF` (`X -> (AND(Y, Z), Y)`, shared `0`-sink, separate
`1`-sinks; `N = 7, M = 1, L = 1`) refuting the printed `N * M ^ L` bound. -/
def counterex7DecDNNF : DecDNNF 3 where
  nodes :=
    [ .falseSink,
      .trueSink,
      .trueSink,
      .branch ⟨1, by decide⟩ 0 1,
      .branch ⟨2, by decide⟩ 0 2,
      .conj 3 4,
      .branch ⟨0, by decide⟩ 5 3 ]
  root := 6

/-- Kernel-checked proof that `counterex7DecDNNF` is well-formed and normalized with
`N = 7, M = 1, L = 1`, violates printed `N * M^L = 7` both before no-op elimination (`10 > 7`)
and after no-op elimination (`8 > 7`), and satisfies the repaired bound `8 ≤ 14 = 7 * (1 + 1)^1`. -/
theorem counterex7DecDNNF_refutes_N_mul_M_pow_L :
    WellFormedDecDNNF counterex7DecDNNF = true ∧
    NoVarFreeConjChild counterex7DecDNNF = true ∧
    counterex7DecDNNF.size = 7 ∧
    andCountAt counterex7DecDNNF counterex7DecDNNF.root = 1 ∧
    maxLightDepth counterex7DecDNNF = 1 ∧
    counterex7DecDNNF.size * (andCountAt counterex7DecDNNF counterex7DecDNNF.root) ^
      maxLightDepth counterex7DecDNNF = 7 ∧
    (noopStates counterex7DecDNNF).length = 10 ∧
    (compileDecDNNFToOneNBP counterex7DecDNNF).size = 8 ∧
    counterex7DecDNNF.size * (andCountAt counterex7DecDNNF counterex7DecDNNF.root) ^
      maxLightDepth counterex7DecDNNF < (noopStates counterex7DecDNNF).length ∧
    counterex7DecDNNF.size * (andCountAt counterex7DecDNNF counterex7DecDNNF.root) ^
      maxLightDepth counterex7DecDNNF < (compileDecDNNFToOneNBP counterex7DecDNNF).size ∧
    (compileDecDNNFToOneNBP counterex7DecDNNF).size ≤
      counterex7DecDNNF.size * (andCountAt counterex7DecDNNF counterex7DecDNNF.root + 1) ^
        maxLightDepth counterex7DecDNNF := by
  have h1 : WellFormedDecDNNF counterex7DecDNNF = true := by decide
  have h2 : NoVarFreeConjChild counterex7DecDNNF = true := by decide
  have h3 : counterex7DecDNNF.size = 7 := rfl
  have h4 : andCountAt counterex7DecDNNF counterex7DecDNNF.root = 1 := by decide
  have hld0 : lightDepth counterex7DecDNNF 0 = 0 := by rw [lightDepth_step h1 (by decide)]; rfl
  have hld1 : lightDepth counterex7DecDNNF 1 = 0 := by rw [lightDepth_step h1 (by decide)]; rfl
  have hld2 : lightDepth counterex7DecDNNF 2 = 0 := by rw [lightDepth_step h1 (by decide)]; rfl
  have hld3 : lightDepth counterex7DecDNNF 3 = 0 := by
    rw [lightDepth_step h1 (by decide),
      show counterex7DecDNNF.nodes.getD 3 .falseSink = .branch ⟨1, by decide⟩ 0 1 from rfl]
    dsimp only
    rw [hld0, hld1]; rfl
  have hld4 : lightDepth counterex7DecDNNF 4 = 0 := by
    rw [lightDepth_step h1 (by decide),
      show counterex7DecDNNF.nodes.getD 4 .falseSink = .branch ⟨2, by decide⟩ 0 2 from rfl]
    dsimp only
    rw [hld0, hld2]; rfl
  have hm3 : andCountAt counterex7DecDNNF 3 = 0 := by decide
  have hm4 : andCountAt counterex7DecDNNF 4 = 0 := by decide
  have hl5 : lightChildOf counterex7DecDNNF 5 = 3 := by
    dsimp only [lightChildOf]
    rw [show counterex7DecDNNF.nodes.getD 5 .falseSink = .conj 3 4 from rfl]
    dsimp only
    rw [hm3, hm4]; rfl
  have hh5 : heavyChildOf counterex7DecDNNF 5 = 4 := by
    dsimp only [heavyChildOf]
    rw [show counterex7DecDNNF.nodes.getD 5 .falseSink = .conj 3 4 from rfl]
    dsimp only
    rw [hm3, hm4]; rfl
  have hld5 : lightDepth counterex7DecDNNF 5 = 1 := by
    rw [lightDepth_step h1 (by decide),
      show counterex7DecDNNF.nodes.getD 5 .falseSink = .conj 3 4 from rfl]
    dsimp only
    rw [hl5, hh5, hld3, hld4]; rfl
  have h5 : maxLightDepth counterex7DecDNNF = 1 := by
    dsimp only [maxLightDepth]
    rw [lightDepth_step h1 (by decide),
      show counterex7DecDNNF.nodes.getD counterex7DecDNNF.root .falseSink =
        .branch ⟨0, by decide⟩ 5 3 from rfl]
    dsimp only
    rw [hld5, hld3]; rfl
  have h6 : (noopStates counterex7DecDNNF).length = 10 := by decide
  have h7 : (compileDecDNNFToOneNBP counterex7DecDNNF).size = 8 := by
    rw [compileDecDNNFToOneNBP_size_eq_filter]; decide
  refine ⟨h1, h2, h3, h4, h5, ?_, h6, h7, ?_, ?_, ?_⟩
  · rw [h3, h4, h5]; decide
  · rw [h3, h4, h5, h6]; decide
  · rw [h3, h4, h5, h7]; decide
  · rw [h3, h4, h5, h7]; decide

end PNP.DecDNNFToOneNBPTheorem

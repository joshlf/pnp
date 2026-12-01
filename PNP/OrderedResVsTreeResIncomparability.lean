/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SubResolutionHierarchyCore
import PNP.LeastNumberPrincipleSeparations

/-!
# Incomparability of Tree-Like and Ordered Resolution (`TreeRes ⋈_p OrderedRes`)

This module proves the strict mutual incomparability of Tree-Like Resolution (`treeResSystem`)
and Ordered Resolution (`orderedResSystem`), as well as the strict separation of both systems below
Regular Resolution (`regularResSystem`):

1. **Ordered Resolution polynomially refutes `lnpCNF n` (`TreeRes ⊈_p OrderedRes`):**
   We construct an explicit total variable ordering `lnpVarOrder n : VarOrder (n * n)` placing all
   diagonal variables `e_{i, i}` first in increasing order `i = 0, …, n - 1` and grouping
   off-diagonal variables `e_{i, j}` (`i ≠ j`) by stage `t = max i j`, ordering `(t, m)`
   (`m < t`) before `(0, t), …, (t - 1, t)`. Under `lnpVarOrder n`, a cubic-size top-down
   branching refutation of `lnpCNF n` satisfies `robpNodesOrdered`, yielding an `OrderedResProof`
   of size `≤ 3 * n ^ 3 + 3 * n`. Contrasting with `lnpCNF_exp_treeRes_lower_bound` proves
   `¬ PSimulates treeResSystem orderedResSystem`.

2. **All-order exponential lower bound for `orderedSepCNF D` (`OrderedRes ⊈_p TreeRes`):**
   For `D ≥ 4`, `N = 2 ^ D`, and `m = N / D`, `orderedSepCNF D` encodes `m` disjoint `D`-bit
   block-addressing pointers `B_k` into `N` data bits `dataVar ℓ` guarded by selector variables
   `selVar k`. A DPLL refutation resolves `selVar k`, branches over the `D` address bits of `B_k`,
   and immediately contradicts the addressed `dataVar ℓ`, giving an `O(N ^ 2)` `TreeResProof`.
   Conversely, for **every** variable ordering `π`, selecting the threshold `T` before the first
   `m / 2` data variables yields a block `B_{k*}` entirely beyond `T`; a `2 ^ (m / 2)` fooling
   set proves every `OrderedResProof π (orderedSepCNF D)` has size `≥ 2 ^ (m / 2)`, hence
   `¬ PSimulates orderedResSystem treeResSystem`.

3. **Diamond below Regular Resolution:** Combining these separations with `regularRes_p_simulates_treeRes`
   and `regularRes_p_simulates_orderedRes` yields
   `TreeRes ⋈_p OrderedRes`, `OrderedRes ⊊_p RegularRes`, and `TreeRes ⊊_p RegularRes`.
-/

namespace PNP.OrderedResVsTreeResIncomparability

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem exp_dominates_poly cnfSize_le cnfSize_append)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.OrderingPrincipleSeparation
open PNP.LeastNumberPrincipleSeparations
open PNP.SubResolutionHierarchyCore

/-! ## Section 1: Constructive Bijective Variable Orders and Ordered ROBP Builder -/

private theorem listFind_some_of_mem {α : Type} (xs : List α) (p : α → Bool) {x : α}
    (hx : x ∈ xs) (hpx : p x = true) : ∃ y, xs.find? p = some y ∧ p y = true := by
  induction xs with
  | nil => cases hx
  | cons hd tl ih =>
      dsimp only [List.find?]
      cases hhd : p hd
      · rcases List.mem_cons.mp hx with rfl | htl
        · rw [hpx] at hhd; cases hhd
        · exact ih htl
      · exact ⟨hd, rfl, hhd⟩

private theorem fin_surjective_of_injective {N : Nat} (key : Fin N → Fin N)
    (hinj : ∀ a b, key a = key b → a = b) (k : Fin N) : ∃ u : Fin N, key u = k := by
  by_contra hnone
  have hk_nmem : k ∉ (List.finRange N).map key := by
    intro hm
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hm
    exact hnone ⟨u, hu⟩
  have hnd : (k :: (List.finRange N).map key).Nodup :=
    List.nodup_cons.mpr ⟨hk_nmem, (List.nodup_finRange N).map hinj⟩
  have hsub : ∀ x ∈ k :: (List.finRange N).map key, x ∈ List.finRange N := fun x _ => List.mem_finRange x
  have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_cons, List.length_map, List.length_finRange] at hle
  omega

/-- Construct a `VarOrder N` directly from any injective rank function `key : Fin N → Fin N`. -/
def varOrderOfInjectiveKey {N : Nat} (key : Fin N → Fin N)
    (hinj : ∀ a b, key a = key b → a = b) : VarOrder N where
  toFun := key
  invFun k := ((List.finRange N).find? (fun u => decide (key u = k))).getD k
  left_inv u := by
    obtain ⟨y, hyFind, hyPred⟩ :=
      listFind_some_of_mem (List.finRange N) (fun v => decide (key v = key u))
        (List.mem_finRange u) (decide_eq_true rfl)
    rw [hyFind, Option.getD_some]
    exact hinj y u (of_decide_eq_true hyPred)
  right_inv k := by
    obtain ⟨u, hu⟩ := fin_surjective_of_injective key hinj k
    obtain ⟨y, hyFind, hyPred⟩ :=
      listFind_some_of_mem (List.finRange N) (fun v => decide (key v = k))
        (List.mem_finRange u) (decide_eq_true hu)
    rw [hyFind, Option.getD_some]
    exact of_decide_eq_true hyPred

private theorem robpNodesValid_append_loc {n : Nat} {cnf : CNF n}
    (prev : List (List (Fin n))) (nd1 nd2 : List (ROBPNode n)) :
    robpNodesValid cnf prev (nd1 ++ nd2) =
      (robpNodesValid cnf prev nd1 &&
        robpNodesValid cnf (robpQueriedRun prev nd1) nd2) :=
  robpNodesValid_append cnf prev nd1 nd2

private theorem robpNodesOrdered_append_loc {n : Nat} (τ : VarOrder n)
    (prev : List (List (Fin n))) (nd1 nd2 : List (ROBPNode n)) :
    robpNodesOrdered τ prev (nd1 ++ nd2) =
      (robpNodesOrdered τ prev nd1 &&
        robpNodesOrdered τ (robpQueriedRun prev nd1) nd2) := by
  induction nd1 generalizing prev with
  | nil => simp [robpNodesOrdered, robpQueriedRun]
  | cons nd nds ih =>
      simp only [List.cons_append, robpNodesOrdered, robpQueriedRun, Bool.and_assoc, ih]

private theorem robpNodesOrdered_take_loc {n : Nat} (τ : VarOrder n)
    (prev : List (List (Fin n))) (nodes : List (ROBPNode n)) (k : Nat) :
    robpNodesOrdered τ prev nodes = true →
    robpNodesOrdered τ prev (nodes.take k) = true := by
  induction nodes generalizing prev k with
  | nil => intro _; simp [robpNodesOrdered]
  | cons nd nds ih =>
      intro h
      cases k with
      | zero => simp [robpNodesOrdered]
      | succ k' =>
          simp only [List.take_succ_cons, robpNodesOrdered, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, ih _ k' h.2⟩

private theorem robpQueriedRun_len_loc {n : Nat} (prev : List (List (Fin n))) (nodes : List (ROBPNode n)) :
    (robpQueriedRun prev nodes).length = prev.length + nodes.length :=
  robpQueriedRun_length prev nodes

private theorem getD_append_self_loc {α : Type} (xs ys : List α) (d : α) :
    (xs ++ ys).getD xs.length d = ys.getD 0 d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
    List.getD_eq_getElem?_getD]

private theorem getD_append_left_loc {α : Type} (xs ys : List α) (d : α) {i : Nat}
    (hi : i < xs.length) : (xs ++ ys).getD i d = xs.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hi, List.getD_eq_getElem?_getD]

private theorem robpPushSink_spec_loc {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) :
    let res := b.pushSink c hc
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 = [] ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 = c) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) := by
  dsimp only
  have htake : (b.pushSink c hc).1.nodes.take b.nodes.length = b.nodes := by
    simp only [ROBPBuilder.pushSink, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hpresQ : ∀ i < b.nodes.length,
      robpQueriedAt (b.pushSink c hc).1.nodes i = robpQueriedAt b.nodes i := by
    intro i hi
    dsimp only [robpQueriedAt]
    have hl : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_len_loc, List.length_nil, Nat.zero_add]
    have h1 := getD_append_left_loc (robpQueriedRun [] b.nodes)
      [robpNodeQueriedVars (robpQueriedRun [] b.nodes) (.sink c)] [] (hl ▸ hi)
    simpa only [ROBPBuilder.pushSink, robpQueriedRun_append, robpQueriedRun] using h1
  have hpresE : ∀ i < b.nodes.length, ∀ a,
      robpEvalAt (b.pushSink c hc).1.nodes a i = robpEvalAt b.nodes a i := by
    intro i hi a
    have hev := robpEvalAt_take (b.pushSink c hc).1.valid a b.nodes.length i hi
      (by simp [ROBPBuilder.pushSink]; omega)
    rw [htake] at hev; exact hev.symm
  have hget : (b.pushSink c hc).1.nodes[(b.pushSink c hc).2]? = some (.sink c) := by
    simp [ROBPBuilder.pushSink]
  have hq : robpQueriedAt (b.pushSink c hc).1.nodes (b.pushSink c hc).2 = [] := by
    dsimp only [robpQueriedAt, ROBPBuilder.pushSink]
    rw [robpQueriedRun_append]
    dsimp only [robpQueriedRun, robpNodeQueriedVars]
    have hl : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_len_loc, List.length_nil, Nat.zero_add]
    rw [← hl, getD_append_self_loc]
    rfl
  exact ⟨rfl, by simp [ROBPBuilder.pushSink], hq, robpEvalAt_sink hget, hpresQ, hpresE⟩

private theorem robpPushBranch_spec_loc {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (v : Fin n) (iF iT : Nat) (hF : iF < b.nodes.length) (hT : iT < b.nodes.length)
    (hninF : v ∉ robpQueriedAt b.nodes iF) (hninT : v ∉ robpQueriedAt b.nodes iT) :
    let res := b.pushBranch v iF iT hF hT hninF hninT
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 =
      v :: (robpQueriedAt b.nodes iF ++ robpQueriedAt b.nodes iT) ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 =
      if a v then robpEvalAt b.nodes a iT else robpEvalAt b.nodes a iF) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) := by
  dsimp only
  have htake : (b.pushBranch v iF iT hF hT hninF hninT).1.nodes.take b.nodes.length = b.nodes := by
    simp only [ROBPBuilder.pushBranch, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
  have hpresQ : ∀ i < b.nodes.length,
      robpQueriedAt (b.pushBranch v iF iT hF hT hninF hninT).1.nodes i = robpQueriedAt b.nodes i := by
    intro i hi
    dsimp only [robpQueriedAt]
    have hl : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_len_loc, List.length_nil, Nat.zero_add]
    have h1 := getD_append_left_loc (robpQueriedRun [] b.nodes)
      [robpNodeQueriedVars (robpQueriedRun [] b.nodes) (.branch v iF iT)] [] (hl ▸ hi)
    simpa only [ROBPBuilder.pushBranch, robpQueriedRun_append, robpQueriedRun] using h1
  have hpresE : ∀ i < b.nodes.length, ∀ a,
      robpEvalAt (b.pushBranch v iF iT hF hT hninF hninT).1.nodes a i = robpEvalAt b.nodes a i := by
    intro i hi a
    have hev := robpEvalAt_take (b.pushBranch v iF iT hF hT hninF hninT).1.valid a b.nodes.length i hi
      (by simp [ROBPBuilder.pushBranch]; omega)
    rw [htake] at hev; exact hev.symm
  have hget : (b.pushBranch v iF iT hF hT hninF hninT).1.nodes[(b.pushBranch v iF iT hF hT hninF hninT).2]? =
      some (.branch v iF iT) := by
    simp [ROBPBuilder.pushBranch]
  have hq : robpQueriedAt (b.pushBranch v iF iT hF hT hninF hninT).1.nodes
      (b.pushBranch v iF iT hF hT hninF hninT).2 =
      v :: (robpQueriedAt b.nodes iF ++ robpQueriedAt b.nodes iT) := by
    dsimp only [robpQueriedAt, ROBPBuilder.pushBranch]
    rw [robpQueriedRun_append]
    dsimp only [robpQueriedRun, robpNodeQueriedVars]
    have hl : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_len_loc, List.length_nil, Nat.zero_add]
    rw [← hl, getD_append_self_loc]
    rfl
  refine ⟨rfl, by simp [ROBPBuilder.pushBranch], hq, fun a => ?_, hpresQ, hpresE⟩
  rw [robpEvalAt_branch (b.pushBranch v iF iT hF hT hninF hninT).1.valid hget]
  cases a v
  · simp [hpresE iF hF a]
  · simp [hpresE iT hT a]

private structure OrdROBPBuilder {n : Nat} (τ : VarOrder n) (cnf : CNF n) extends
    ROBPBuilder cnf where
  ordered : robpNodesOrdered τ [] nodes = true

private def OrdROBPBuilder.empty {n : Nat} (τ : VarOrder n) (cnf : CNF n) :
    OrdROBPBuilder τ cnf where
  toROBPBuilder := ROBPBuilder.empty cnf
  ordered := rfl

private def OrdROBPBuilder.pushSink {n : Nat} {τ : VarOrder n} {cnf : CNF n}
    (b : OrdROBPBuilder τ cnf) (c : Clause n) (hc : c ∈ cnf) : OrdROBPBuilder τ cnf × Nat :=
  let res := b.toROBPBuilder.pushSink c hc
  let b' : OrdROBPBuilder τ cnf :=
    { toROBPBuilder := res.1
      ordered := by
        dsimp only [res, ROBPBuilder.pushSink]
        rw [robpNodesOrdered_append_loc, b.ordered, Bool.true_and]
        simp [robpNodesOrdered, robpNodeOrdered] }
  (b', res.2)

private def OrdROBPBuilder.pushBranch {n : Nat} {τ : VarOrder n} {cnf : CNF n}
    (b : OrdROBPBuilder τ cnf) (v : Fin n) (iF iT : Nat)
    (hF : iF < b.nodes.length) (hT : iT < b.nodes.length)
    (hordF : ∀ u ∈ robpQueriedAt b.nodes iF, (τ.toFun v).val < (τ.toFun u).val)
    (hordT : ∀ u ∈ robpQueriedAt b.nodes iT, (τ.toFun v).val < (τ.toFun u).val) :
    OrdROBPBuilder τ cnf × Nat :=
  have hninF : v ∉ robpQueriedAt b.nodes iF := fun hm => by
    have := hordF v hm; omega
  have hninT : v ∉ robpQueriedAt b.nodes iT := fun hm => by
    have := hordT v hm; omega
  let res := b.toROBPBuilder.pushBranch v iF iT hF hT hninF hninT
  let b' : OrdROBPBuilder τ cnf :=
    { toROBPBuilder := res.1
      ordered := by
        dsimp only [res, ROBPBuilder.pushBranch]
        rw [robpNodesOrdered_append_loc, b.ordered, Bool.true_and]
        simp only [robpNodesOrdered, robpNodeOrdered, Bool.and_true, Bool.and_eq_true,
          List.all_eq_true, decide_eq_true_eq]
        exact ⟨fun w hw => hordF w hw, fun w hw => hordT w hw⟩ }
  (b', res.2)

private theorem ordPushSink_spec {n : Nat} {τ : VarOrder n} {cnf : CNF n}
    (b : OrdROBPBuilder τ cnf) (c : Clause n) (hc : c ∈ cnf) :
    let res := b.pushSink c hc
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 = [] ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 = c) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) :=
  robpPushSink_spec_loc b.toROBPBuilder c hc

private theorem ordPushBranch_spec {n : Nat} {τ : VarOrder n} {cnf : CNF n}
    (b : OrdROBPBuilder τ cnf) (v : Fin n) (iF iT : Nat)
    (hF : iF < b.nodes.length) (hT : iT < b.nodes.length)
    (hordF : ∀ u ∈ robpQueriedAt b.nodes iF, (τ.toFun v).val < (τ.toFun u).val)
    (hordT : ∀ u ∈ robpQueriedAt b.nodes iT, (τ.toFun v).val < (τ.toFun u).val) :
    let res := b.pushBranch v iF iT hF hT hordF hordT
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 =
      v :: (robpQueriedAt b.nodes iF ++ robpQueriedAt b.nodes iT) ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 =
      if a v then robpEvalAt b.nodes a iT else robpEvalAt b.nodes a iF) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) :=
  robpPushBranch_spec_loc b.toROBPBuilder v iF iT hF hT
    (fun hm => by have := hordF v hm; omega) (fun hm => by have := hordT v hm; omega)

/-! ## Section 2: Cubic `OrderedRes` Refutation of `lnpCNF n` and `TreeRes ⊈_p OrderedRes` -/

/-- Exact total rank key on `Fin n × Fin n` matching the variable query order of the cubic LNP ROBP:
diagonals `(i, i)` first (`0 .. n - 1`), then each stage `t ≥ 1` ordered as `(t, 0) … (t, t - 1)`
followed by `(0, t) … (t - 1, t)`. -/
def lnpOrderKey (n : Nat) (i j : Fin n) : Nat :=
  if i.val = j.val then i.val
  else if j.val < i.val then n + i.val * (i.val - 1) + j.val
  else n + j.val * j.val + i.val

private theorem lnpOrderKey_lt {n : Nat} (i j : Fin n) : lnpOrderKey n i j < n * n := by
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [lnpOrderKey]
  split_ifs with heq hlt
  · exact Nat.lt_of_lt_of_le hi (Nat.le_mul_self n)
  · have h1 : 1 ≤ i.val := by omega
    have hsub : (i.val - 1) + 1 = i.val := by omega
    have hmul : i.val * (i.val - 1) + j.val < i.val * i.val := by
      have hmul_eq : i.val * i.val = i.val * (i.val - 1) + i.val := by
        calc i.val * i.val = i.val * ((i.val - 1) + 1) := by rw [hsub]
          _ = i.val * (i.val - 1) + i.val := by rw [Nat.mul_add, Nat.mul_one]
      omega
    have hle1 : i.val ≤ n - 1 := by omega
    have hsq : i.val * i.val ≤ (n - 1) * (n - 1) := Nat.mul_le_mul hle1 hle1
    have h1n : 1 ≤ n := by omega
    have hnp : n = (n - 1) + 1 := by omega
    have hnn : n * n = (n - 1) * n + n := by
      calc n * n = ((n - 1) + 1) * n := by rw [← hnp]
        _ = (n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
    have hsq2 : (n - 1) * (n - 1) ≤ (n - 1) * n := Nat.mul_le_mul_left _ (Nat.sub_le n 1)
    have hnle : n ≤ n * n := Nat.le_mul_self n
    omega
  · have hlt2 : i.val < j.val := by omega
    have hmul : j.val * j.val + i.val < j.val * (j.val + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hj1 : j.val + 1 ≤ n := hj
    have hle1 : j.val ≤ n - 1 := by omega
    have hle2 : j.val * (j.val + 1) ≤ (n - 1) * n := Nat.mul_le_mul hle1 hj1
    have hnn : n * n = (n - 1) * n + n := by
      have : n = (n - 1) + 1 := by omega
      calc n * n = ((n - 1) + 1) * n := by rw [← this]
        _ = (n - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem lnpOrderKey_inj {n : Nat} {i₁ j₁ i₂ j₂ : Fin n}
    (h : lnpOrderKey n i₁ j₁ = lnpOrderKey n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have lower_bound : ∀ a b : Nat, b < a → a * (a - 1) + b < a * a := fun a b hba => by
    have hsub : (a - 1) + 1 = a := by omega
    calc a * (a - 1) + b < a * (a - 1) + a := by omega
      _ = a * ((a - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = a * a := by rw [hsub]
  have upper_bound : ∀ a b : Nat, a < b → b * b + a < b * (b + 1) := fun a b hab => by
    rw [Nat.mul_add, Nat.mul_one]; omega
  dsimp only [lnpOrderKey] at h
  rcases Nat.lt_trichotomy i₁.val j₁.val with h1 | h1 | h1 <;>
    rcases Nat.lt_trichotomy i₂.val j₂.val with h2 | h2 | h2
  · have hne1 : i₁.val ≠ j₁.val := by omega
    have hng1 : ¬ (j₁.val < i₁.val) := by omega
    have hne2 : i₂.val ≠ j₂.val := by omega
    have hng2 : ¬ (j₂.val < i₂.val) := by omega
    simp only [hne1, hng1, hne2, hng2, ↓reduceIte] at h
    have hm1 := upper_bound i₁.val j₁.val h1
    have hm2 := upper_bound i₂.val j₂.val h2
    have heqj : j₁.val = j₂.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle : j₁.val ≤ j₂.val - 1 := by omega
        have h_a : j₁.val * (j₁.val + 1) ≤ (j₂.val - 1) * j₂.val := Nat.mul_le_mul hle (by omega)
        have h_b : (j₂.val - 1) * j₂.val ≤ j₂.val * j₂.val := Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
        omega
      · have hle : j₂.val ≤ j₁.val - 1 := by omega
        have h_a : j₂.val * (j₂.val + 1) ≤ (j₁.val - 1) * j₁.val := Nat.mul_le_mul hle (by omega)
        have h_b : (j₁.val - 1) * j₁.val ≤ j₁.val * j₁.val := Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
        omega
    rw [heqj] at h
    exact ⟨Fin.ext (by omega), Fin.ext heqj⟩
  · have hne1 : i₁.val ≠ j₁.val := by omega
    have hng1 : ¬ (j₁.val < i₁.val) := by omega
    simp only [hne1, hng1, h2, ↓reduceIte] at h
    exfalso; have := i₂.isLt; omega
  · have hne1 : i₁.val ≠ j₁.val := by omega
    have hng1 : ¬ (j₁.val < i₁.val) := by omega
    have hne2 : i₂.val ≠ j₂.val := by omega
    simp only [hne1, hng1, hne2, h2, ↓reduceIte] at h
    exfalso
    have hm1 := upper_bound i₁.val j₁.val h1
    have hm2 := lower_bound i₂.val j₂.val h2
    rcases Nat.lt_trichotomy i₂.val j₁.val with hl | heq | hr
    · have := Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt hl); omega
    · rw [heq] at hm2; rw [heq] at h; omega
    · have hle : j₁.val ≤ i₂.val - 1 := by omega
      have h_a : j₁.val * (j₁.val + 1) ≤ (i₂.val - 1) * i₂.val := Nat.mul_le_mul hle (by omega)
      rw [Nat.mul_comm (i₂.val - 1) i₂.val] at h_a
      omega
  · have hne2 : i₂.val ≠ j₂.val := by omega
    have hng2 : ¬ (j₂.val < i₂.val) := by omega
    simp only [h1, hne2, hng2, ↓reduceIte] at h
    exfalso; have := i₁.isLt; omega
  · simp only [h1, h2, ↓reduceIte] at h
    exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · have hne2 : i₂.val ≠ j₂.val := by omega
    simp only [h1, hne2, h2, ↓reduceIte] at h
    exfalso; have := i₁.isLt; omega
  · have hne1 : i₁.val ≠ j₁.val := by omega
    have hne2 : i₂.val ≠ j₂.val := by omega
    have hng2 : ¬ (j₂.val < i₂.val) := by omega
    simp only [hne1, h1, hne2, hng2, ↓reduceIte] at h
    exfalso
    have hm1 := lower_bound i₁.val j₁.val h1
    have hm2 := upper_bound i₂.val j₂.val h2
    rcases Nat.lt_trichotomy i₁.val j₂.val with hl | heq | hr
    · have := Nat.mul_le_mul (Nat.le_of_lt hl) (Nat.le_of_lt hl); omega
    · rw [heq] at hm1; rw [heq] at h; omega
    · have hle : j₂.val ≤ i₁.val - 1 := by omega
      have h_a : j₂.val * (j₂.val + 1) ≤ (i₁.val - 1) * i₁.val := Nat.mul_le_mul hle (by omega)
      rw [Nat.mul_comm (i₁.val - 1) i₁.val] at h_a
      omega
  · have hne1 : i₁.val ≠ j₁.val := by omega
    simp only [hne1, h1, h2, ↓reduceIte] at h
    exfalso; have := i₂.isLt; omega
  · have hne1 : i₁.val ≠ j₁.val := by omega
    have hne2 : i₂.val ≠ j₂.val := by omega
    simp only [hne1, h1, hne2, h2, ↓reduceIte] at h
    have hm1 := lower_bound i₁.val j₁.val h1
    have hm2 := lower_bound i₂.val j₂.val h2
    have heqi : i₁.val = i₂.val := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hle1 : i₁.val ≤ i₂.val - 1 := by omega
        have h_a : i₁.val * i₁.val ≤ (i₂.val - 1) * (i₂.val - 1) := Nat.mul_le_mul hle1 hle1
        have h_b : (i₂.val - 1) * (i₂.val - 1) ≤ i₂.val * (i₂.val - 1) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
        omega
      · have hle2 : i₂.val ≤ i₁.val - 1 := by omega
        have h_a : i₂.val * i₂.val ≤ (i₁.val - 1) * (i₁.val - 1) := Nat.mul_le_mul hle2 hle2
        have h_b : (i₁.val - 1) * (i₁.val - 1) ≤ i₁.val * (i₁.val - 1) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ 1)
        omega
    rw [heqi] at h
    exact ⟨Fin.ext heqi, Fin.ext (by omega)⟩

/-- Variable order `lnpVarOrder n` for `lnpCNF n`, putting `e_{i, i}` first and grouping
off-diagonal variables `e_{i, j}` by stage `max i j`. -/
def lnpVarOrder (n : Nat) : VarOrder (n * n) :=
  varOrderOfInjectiveKey
    (fun u => ⟨lnpOrderKey n (decodeGtVar n u).1 (decodeGtVar n u).2,
      lnpOrderKey_lt _ _⟩)
    (fun a b hab => by
      have hk := congrArg Fin.val hab
      have hpair := lnpOrderKey_inj hk
      rw [← gtVar_decodeGtVar n a, ← gtVar_decodeGtVar n b, hpair.1, hpair.2])

private theorem lnpVarOrder_rank_diag {n : Nat} (i : Fin n) :
    ((lnpVarOrder n).toFun (lnpVar n i i)).val = i.val := by
  dsimp only [lnpVarOrder, varOrderOfInjectiveKey, lnpVar]
  rw [decodeGtVar_gtVar]
  simp [lnpOrderKey]

private theorem lnpVarOrder_rank_stage {n : Nat} {t m : Fin n} (hm : m.val < t.val) :
    ((lnpVarOrder n).toFun (lnpVar n t m)).val = n + t.val * (t.val - 1) + m.val := by
  dsimp only [lnpVarOrder, varOrderOfInjectiveKey, lnpVar]
  rw [decodeGtVar_gtVar]
  have hne : t.val ≠ m.val := by omega
  simp [lnpOrderKey, hne, hm]

private theorem lnpVarOrder_rank_check {n : Nat} {j t : Fin n} (hj : j.val < t.val) :
    ((lnpVarOrder n).toFun (lnpVar n j t)).val = n + t.val * t.val + j.val := by
  dsimp only [lnpVarOrder, varOrderOfInjectiveKey, lnpVar]
  rw [decodeGtVar_gtVar]
  have hne : j.val ≠ t.val := by omega
  have hnot : ¬ (t.val < j.val) := by omega
  simp [lnpOrderKey, hne, hnot]

private structure LnpOrdStageState (n t : Nat) where
  builder : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)
  stateIdx : Fin n → Nat
  idx_lt : ∀ m : Fin n, m.val < t → stateIdx m < builder.nodes.length
  queried_ok : ∀ m : Fin n, m.val < t →
    ∀ u ∈ robpQueriedAt builder.nodes (stateIdx m),
      n + t * (t - 1) ≤ ((lnpVarOrder n).toFun u).val
  sem_ok : ∀ m : Fin n, m.val < t → ∀ a : Assignment (n * n),
    (∀ i : Fin n, a (lnpVar n i i) = false) →
    (∀ j : Fin n, j.val < t → j ≠ m → a (lnpVar n j m) = false) →
    Clause.eval (robpEvalAt builder.nodes a (stateIdx m)) a = false

private def buildLnpOrdBaseAux (n : Nat) :
    ∀ (k : Nat), k ≤ n →
      { st : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n) × (Fin n → Nat) //
        st.1.nodes.length = k ∧
        (∀ m : Fin n, m.val < k → st.2 m < st.1.nodes.length) ∧
        (∀ m : Fin n, m.val < k → robpQueriedAt st.1.nodes (st.2 m) = []) ∧
        (∀ m : Fin n, m.val < k → ∀ a : Assignment (n * n),
          robpEvalAt st.1.nodes a (st.2 m) = lnpNoMinClause n m) }
  | 0, _ =>
      ⟨(OrdROBPBuilder.empty (lnpVarOrder n) (lnpCNF n), fun _ => 0), rfl,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | k + 1, hk =>
      let prev := buildLnpOrdBaseAux n k (by omega)
      let b := prev.val.1
      let f := prev.val.2
      let kFin : Fin n := ⟨k, hk⟩
      let c := lnpNoMinClause n kFin
      have hc : c ∈ lnpCNF n := lnpNoMinClause_mem_lnpCNF kFin
      let pushed := b.pushSink c hc
      have hsp := ordPushSink_spec b c hc
      let f' : Fin n → Nat := fun m => if m = kFin then pushed.2 else f m
      ⟨(pushed.1, f'),
        by rw [hsp.2.1, prev.property.1],
        fun m hm => by
          dsimp only [f']
          by_cases hmk : m = kFin
          · subst hmk; simp only [↓reduceIte]; rw [hsp.1, hsp.2.1]; omega
          · simp only [hmk, ↓reduceIte]
            have hlt : m.val < k := by
              have : m.val ≠ k := fun h => hmk (Fin.ext h)
              omega
            have h1 : f m < b.nodes.length := prev.property.2.1 m hlt
            rw [hsp.2.1]; omega,
        fun m hm => by
          dsimp only [f']
          by_cases hmk : m = kFin
          · subst hmk; simp only [↓reduceIte]; exact hsp.2.2.1
          · simp only [hmk, ↓reduceIte]
            have hlt : m.val < k := by
              have : m.val ≠ k := fun h => hmk (Fin.ext h)
              omega
            have h1 : f m < b.nodes.length := prev.property.2.1 m hlt
            rw [hsp.2.2.2.2.1 _ h1]
            exact prev.property.2.2.1 m hlt,
        fun m hm a => by
          dsimp only [f']
          by_cases hmk : m = kFin
          · subst hmk; simp only [↓reduceIte]; exact hsp.2.2.2.1 a
          · simp only [hmk, ↓reduceIte]
            have hlt : m.val < k := by
              have : m.val ≠ k := fun h => hmk (Fin.ext h)
              omega
            have h1 : f m < b.nodes.length := prev.property.2.1 m hlt
            rw [hsp.2.2.2.2.2 _ h1 a]
            exact prev.property.2.2.2 m hlt a⟩

private def buildLnpOrdBaseStage (n : Nat) :
    { S : LnpOrdStageState n n // S.builder.nodes.length = n } :=
  let res := buildLnpOrdBaseAux n n (Nat.le_refl n)
  ⟨{ builder := res.val.1
     stateIdx := res.val.2
     idx_lt := fun m _ => res.property.2.1 m m.isLt
     queried_ok := fun m _ u hu => by
       rw [res.property.2.2.1 m m.isLt] at hu; cases hu
     sem_ok := fun m _ a hirr hless => by
       rw [res.property.2.2.2 m m.isLt a]
       cases hce : Clause.eval (lnpNoMinClause n m) a with
       | false => rfl
       | true =>
           exfalso
           obtain ⟨l, hl, hj⟩ := (Clause.eval_eq_true_iff _ a).mp hce
           obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
           have heq : a (lnpVar n j m) = true := beq_iff_eq.mp hj
           by_cases hjm : j = m
           · subst hjm; rw [hirr j] at heq; cases heq
           · rw [hless j j.isLt hjm] at heq; cases heq },
   res.property.1⟩

private structure LnpOrdCheckRes (n t rem : Nat) (ht : t < n) (m : Fin n)
    (b0 : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)) where
  builder : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)
  idx : Nat
  len_eq : builder.nodes.length = b0.nodes.length + 2 * rem
  pres_q : ∀ i < b0.nodes.length, robpQueriedAt builder.nodes i = robpQueriedAt b0.nodes i
  pres_eval : ∀ i < b0.nodes.length, ∀ a : Assignment (n * n),
    robpEvalAt builder.nodes a i = robpEvalAt b0.nodes a i
  idx_lt : idx < builder.nodes.length
  queried_ok : ∀ u ∈ robpQueriedAt builder.nodes idx,
    n + t * t + (t - rem) ≤ ((lnpVarOrder n).toFun u).val
  sem_ok : ∀ a : Assignment (n * n),
    (∀ i : Fin n, a (lnpVar n i i) = false) →
    a (lnpVar n ⟨t, ht⟩ m) = true →
    (∀ k : Fin n, k.val < t → k ≠ m → a (lnpVar n k m) = false) →
    (∀ k : Fin n, k.val < t - rem → a (lnpVar n k ⟨t, ht⟩) = false) →
    Clause.eval (robpEvalAt builder.nodes a idx) a = false

private def buildLnpOrdCheckChain (n t : Nat) (ht : t < n) (m : Fin n) (hm : m.val < t)
    (b0 : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)) (nextTIdx : Nat)
    (hnextLt : nextTIdx < b0.nodes.length)
    (hnextQ : ∀ u ∈ robpQueriedAt b0.nodes nextTIdx,
      n + (t + 1) * t ≤ ((lnpVarOrder n).toFun u).val)
    (hnextSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      (∀ k : Fin n, k.val < t → a (lnpVar n k ⟨t, ht⟩) = false) →
      Clause.eval (robpEvalAt b0.nodes a nextTIdx) a = false) :
    ∀ (rem : Nat), rem ≤ t → LnpOrdCheckRes n t rem ht m b0
  | 0, _ =>
      { builder := b0
        idx := nextTIdx
        len_eq := by simp only [Nat.mul_zero, Nat.add_zero]
        pres_q := fun _ _ => rfl
        pres_eval := fun _ _ _ => rfl
        idx_lt := hnextLt
        queried_ok := fun u hu => by
          have hge := hnextQ u hu
          have hmul : (t + 1) * t = t * t + t := by rw [Nat.add_mul, Nat.one_mul]
          rw [Nat.sub_zero]; omega
        sem_ok := fun a hirr _ _ hlt =>
          hnextSem a hirr fun k hk => hlt k (by omega) }
  | rem + 1, hrem =>
      let prev := buildLnpOrdCheckChain n t ht m hm b0 nextTIdx hnextLt hnextQ hnextSem rem (by omega)
      let b := prev.builder
      let prevIdx := prev.idx
      let jVal := t - (rem + 1)
      have hjlt : jVal < t := by omega
      let jFin : Fin n := ⟨jVal, by omega⟩
      let tFin : Fin n := ⟨t, ht⟩
      let sinkClause : Clause (n * n) := lnpTransClause n jFin tFin m
      have hjt : jFin ≠ tFin := fun h => by
        have := congrArg Fin.val h; dsimp only [jFin, tFin] at this; omega
      have htm : tFin ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only [tFin] at this; omega
      have hsinkMem : sinkClause ∈ lnpCNF n := lnpTransClause_mem_lnpCNF hjt htm
      let p1 := b.pushSink sinkClause hsinkMem
      have hsp1 := ordPushSink_spec b sinkClause hsinkMem
      have hprevLtB : prevIdx < b.nodes.length := prev.idx_lt
      have hprevLt1 : prevIdx < p1.1.nodes.length := by rw [hsp1.2.1]; omega
      have hsinkLt1 : p1.2 < p1.1.nodes.length := by rw [hsp1.1, hsp1.2.1]; omega
      have hrank : ((lnpVarOrder n).toFun (lnpVar n jFin tFin)).val = n + t * t + jVal :=
        lnpVarOrder_rank_check (n := n) (j := jFin) (t := tFin) hjlt
      have hordPrev : ∀ u ∈ robpQueriedAt p1.1.nodes prevIdx,
          ((lnpVarOrder n).toFun (lnpVar n jFin tFin)).val < ((lnpVarOrder n).toFun u).val := by
        intro u hu
        rw [hsp1.2.2.2.2.1 prevIdx hprevLtB] at hu
        have hge := prev.queried_ok u hu
        have hsub : t - rem = jVal + 1 := by omega
        omega
      have hordSink : ∀ u ∈ robpQueriedAt p1.1.nodes p1.2,
          ((lnpVarOrder n).toFun (lnpVar n jFin tFin)).val < ((lnpVarOrder n).toFun u).val := by
        intro u hu
        rw [hsp1.2.2.1] at hu
        cases hu
      let p2 := p1.1.pushBranch (lnpVar n jFin tFin) prevIdx p1.2 hprevLt1 hsinkLt1 hordPrev hordSink
      have hsp2 := ordPushBranch_spec p1.1 (lnpVar n jFin tFin)
        prevIdx p1.2 hprevLt1 hsinkLt1 hordPrev hordSink
      have hlenB : b.nodes.length = b0.nodes.length + 2 * rem := prev.len_eq
      { builder := p2.1
        idx := p2.2
        len_eq := by rw [hsp2.2.1, hsp1.2.1, hlenB]; omega
        pres_q := fun i hi => by
          have hiB : i < b.nodes.length := by omega
          have hi1 : i < p1.1.nodes.length := by rw [hsp1.2.1]; omega
          rw [hsp2.2.2.2.2.1 i hi1, hsp1.2.2.2.2.1 i hiB]
          exact prev.pres_q i hi
        pres_eval := fun i hi a => by
          have hiB : i < b.nodes.length := by omega
          have hi1 : i < p1.1.nodes.length := by rw [hsp1.2.1]; omega
          rw [hsp2.2.2.2.2.2 i hi1 a, hsp1.2.2.2.2.2 i hiB a]
          exact prev.pres_eval i hi a
        idx_lt := by rw [hsp2.1, hsp2.2.1]; omega
        queried_ok := fun u hu => by
          rw [hsp2.2.2.1] at hu
          rcases List.mem_cons.mp hu with rfl | hlr
          · rw [hrank]
          · rcases List.mem_append.mp hlr with hl | hr
            · have := hordPrev u hl; omega
            · have := hordSink u hr; omega
        sem_ok := fun a hirr htm_val hless hjless => by
          rw [hsp2.2.2.2.1 a]
          cases hjt_val : a (lnpVar n jFin tFin) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hsp1.2.2.2.2.2 prevIdx hprevLtB a]
              refine prev.sem_ok a hirr htm_val hless fun k hk => ?_
              by_cases hkj : k.val < jVal
              · exact hjless k hkj
              · have heq : k = jFin := Fin.ext (by dsimp only [jFin]; omega)
                subst heq; exact hjt_val
          | true =>
              simp only [↓reduceIte]
              rw [hsp1.2.2.2.1 a]
              have hjm_false : a (lnpVar n jFin m) = false := by
                by_cases hjm : jFin = m
                · rw [hjm]; exact hirr m
                · exact hless jFin hjlt hjm
              dsimp only [sinkClause, tFin] at hjt_val htm_val hjm_false ⊢
              simp only [lnpTransClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
                hjt_val, htm_val, hjm_false, Bool.or_false]
              rfl }

private structure LnpOrdStageLoopRes (n t k : Nat) (nextS : LnpOrdStageState n (t + 1)) where
  builder : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)
  stateIdx : Fin n → Nat
  len_eq : builder.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1)
  pres_q : ∀ i < nextS.builder.nodes.length,
    robpQueriedAt builder.nodes i = robpQueriedAt nextS.builder.nodes i
  pres_eval : ∀ i < nextS.builder.nodes.length, ∀ a : Assignment (n * n),
    robpEvalAt builder.nodes a i = robpEvalAt nextS.builder.nodes a i
  idx_lt : ∀ m : Fin n, m.val < k → stateIdx m < builder.nodes.length
  queried_ok : ∀ m : Fin n, m.val < k →
    ∀ u ∈ robpQueriedAt builder.nodes (stateIdx m),
      n + t * (t - 1) ≤ ((lnpVarOrder n).toFun u).val
  sem_ok : ∀ m : Fin n, m.val < k → ∀ a : Assignment (n * n),
    (∀ i : Fin n, a (lnpVar n i i) = false) →
    (∀ j : Fin n, j.val < t → j ≠ m → a (lnpVar n j m) = false) →
    Clause.eval (robpEvalAt builder.nodes a (stateIdx m)) a = false

private def buildLnpOrdStageStep (n t : Nat) (ht : t < n) (nextS : LnpOrdStageState n (t + 1))
    (k : Nat) (hk : k + 1 ≤ t) (prev : LnpOrdStageLoopRes n t k nextS) :
    LnpOrdStageLoopRes n t (k + 1) nextS :=
  let b := prev.builder
  let f := prev.stateIdx
  let mFin : Fin n := ⟨k, by omega⟩
  let tFin : Fin n := ⟨t, ht⟩
  have hnextTLt0 : nextS.stateIdx tFin < nextS.builder.nodes.length :=
    nextS.idx_lt tFin (by dsimp only [tFin]; omega)
  have hlenB0 : b.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1) := prev.len_eq
  have hnextTLt : nextS.stateIdx tFin < b.nodes.length := by omega
  have hnextTQ : ∀ u ∈ robpQueriedAt b.nodes (nextS.stateIdx tFin),
      n + (t + 1) * t ≤ ((lnpVarOrder n).toFun u).val := by
    intro u hu
    rw [prev.pres_q _ hnextTLt0] at hu
    have hge := nextS.queried_ok tFin (by dsimp only [tFin]; omega) u hu
    simpa only [Nat.add_sub_cancel] using hge
  have hnextTSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      (∀ j : Fin n, j.val < t → a (lnpVar n j tFin) = false) →
      Clause.eval (robpEvalAt b.nodes a (nextS.stateIdx tFin)) a = false := by
    intro a hirr hall
    rw [prev.pres_eval _ hnextTLt0 a]
    refine nextS.sem_ok tFin (by dsimp only [tFin]; omega) a hirr fun j hj hne => ?_
    have hlt : j.val < t := by
      have hneV : j.val ≠ t := fun heq => hne (Fin.ext heq)
      omega
    exact hall j hlt
  let chain := buildLnpOrdCheckChain n t ht mFin (by dsimp only [mFin]; omega)
    b (nextS.stateIdx tFin) hnextTLt hnextTQ hnextTSem t (Nat.le_refl t)
  let b1 := chain.builder
  let chkIdx := chain.idx
  have hlen10 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
  have hnextMLt0 : nextS.stateIdx mFin < nextS.builder.nodes.length :=
    nextS.idx_lt mFin (by dsimp only [mFin]; omega)
  have hnextMLtB : nextS.stateIdx mFin < b.nodes.length := by omega
  have hnextMLt1 : nextS.stateIdx mFin < b1.nodes.length := by omega
  have hchkLt1 : chkIdx < b1.nodes.length := chain.idx_lt
  have hrank : ((lnpVarOrder n).toFun (lnpVar n tFin mFin)).val = n + t * (t - 1) + k :=
    lnpVarOrder_rank_stage (n := n) (t := tFin) (m := mFin) (by dsimp only [mFin, tFin]; omega)
  have hmul_tt : t * (t - 1) + t = t * t := by
    have ht1 : 1 ≤ t := by omega
    have hsub : (t - 1) + 1 = t := by omega
    calc t * (t - 1) + t = t * ((t - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = t * t := by rw [hsub]
  have hordM : ∀ u ∈ robpQueriedAt b1.nodes (nextS.stateIdx mFin),
      ((lnpVarOrder n).toFun (lnpVar n tFin mFin)).val < ((lnpVarOrder n).toFun u).val := by
    intro u hu
    rw [chain.pres_q _ hnextMLtB, prev.pres_q _ hnextMLt0] at hu
    have hge := nextS.queried_ok mFin (by dsimp only [mFin]; omega) u hu
    have hsub : t + 1 - 1 = t := Nat.add_sub_cancel t 1
    rw [hsub] at hge
    have hle : t * t ≤ (t + 1) * t := Nat.mul_le_mul_right t (Nat.le_succ t)
    omega
  have hordChk : ∀ u ∈ robpQueriedAt b1.nodes chkIdx,
      ((lnpVarOrder n).toFun (lnpVar n tFin mFin)).val < ((lnpVarOrder n).toFun u).val := by
    intro u hu
    have hge := chain.queried_ok u hu
    rw [Nat.sub_self, Nat.add_zero] at hge
    omega
  let pushed := b1.pushBranch (lnpVar n tFin mFin) (nextS.stateIdx mFin) chkIdx
    hnextMLt1 hchkLt1 hordM hordChk
  have hsp := ordPushBranch_spec b1 (lnpVar n tFin mFin)
    (nextS.stateIdx mFin) chkIdx hnextMLt1 hchkLt1 hordM hordChk
  let f' : Fin n → Nat := fun m => if m = mFin then pushed.2 else f m
  { builder := pushed.1
    stateIdx := f'
    len_eq := by
      have hmul : (k + 1) * (2 * t + 1) = k * (2 * t + 1) + (2 * t + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hsp.2.1, hlen10, hlenB0]
      omega
    pres_q := fun i hi => by
      have hiB : i < b.nodes.length := by omega
      have hi1 : i < b1.nodes.length := by omega
      rw [hsp.2.2.2.2.1 i hi1, chain.pres_q i hiB, prev.pres_q i hi]
    pres_eval := fun i hi a => by
      have hiB : i < b.nodes.length := by omega
      have hi1 : i < b1.nodes.length := by omega
      rw [hsp.2.2.2.2.2 i hi1 a, chain.pres_eval i hiB a, prev.pres_eval i hi a]
    idx_lt := fun m hm => by
      dsimp only [f']
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn, hsp.1, hsp.2.1]; omega
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm]
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        rw [hsp.2.1]; omega
    queried_ok := fun m hm u hu => by
      dsimp only [f'] at hu
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn, hsp.2.2.1] at hu
        rcases List.mem_cons.mp hu with rfl | hlr
        · rw [hrank]; omega
        · rcases List.mem_append.mp hlr with hl | hr
          · have := hordM u hl; omega
          · have := hordChk u hr; omega
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm] at hu
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlt1 : f m < b1.nodes.length := by omega
        rw [hsp.2.2.2.2.1 (f m) hlt1, chain.pres_q (f m) hltB] at hu
        exact prev.queried_ok m hlt u hu
    sem_ok := fun m hm a hirr hall => by
      dsimp only [f']
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn, hsp.2.2.2.1 a]
        rw [hmm] at hall
        cases htm_val : a (lnpVar n tFin mFin) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [chain.pres_eval _ hnextMLtB a, prev.pres_eval _ hnextMLt0 a]
            refine nextS.sem_ok mFin (by dsimp only [mFin]; omega) a hirr fun j hj hne => ?_
            by_cases hjt : j.val < t
            · exact hall j hjt hne
            · have heqt : j = tFin := Fin.ext (by dsimp only [tFin]; omega)
              rw [heqt]; exact htm_val
        | true =>
            simp only [↓reduceIte]
            refine chain.sem_ok a hirr htm_val hall fun j hj => ?_
            simp only [Nat.sub_self] at hj; omega
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm]
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlt1 : f m < b1.nodes.length := by omega
        rw [hsp.2.2.2.2.2 (f m) hlt1 a, chain.pres_eval (f m) hltB a]
        exact prev.sem_ok m hlt a hirr hall }

private def buildLnpOrdStageLoop (n t : Nat) (ht : t < n) (nextS : LnpOrdStageState n (t + 1)) :
    ∀ (k : Nat), k ≤ t → LnpOrdStageLoopRes n t k nextS
  | 0, _ =>
      { builder := nextS.builder
        stateIdx := fun _ => 0
        len_eq := by simp only [Nat.zero_mul, Nat.add_zero]
        pres_q := fun _ _ => rfl
        pres_eval := fun _ _ _ => rfl
        idx_lt := fun _ h => by omega
        queried_ok := fun _ h => by omega
        sem_ok := fun _ h => by omega }
  | k + 1, hk =>
      buildLnpOrdStageStep n t ht nextS k hk (buildLnpOrdStageLoop n t ht nextS k (by omega))

private def castLnpOrdStage {n t₁ t₂ : Nat} (h : t₁ = t₂) (S : LnpOrdStageState n t₁) :
    LnpOrdStageState n t₂ where
  builder := S.builder
  stateIdx := S.stateIdx
  idx_lt m hm := S.idx_lt m (h ▸ hm)
  queried_ok m hm u hu := h ▸ S.queried_ok m (h ▸ hm) u hu
  sem_ok m hm a hirr hall := S.sem_ok m (h ▸ hm) a hirr fun j hj hne => hall j (h ▸ hj) hne

private def buildLnpOrdStages (n : Nat) :
    ∀ (rem : Nat), rem < n →
      { S : LnpOrdStageState n (n - rem) //
        S.builder.nodes.length ≤ n + rem * n * (2 * n + 1) }
  | 0, _ =>
      let b0 := buildLnpOrdBaseStage n
      ⟨castLnpOrdStage (Nat.sub_zero n).symm b0.val,
        by simp only [castLnpOrdStage, Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_eq b0.property⟩
  | rem + 1, hrem =>
      let prev := buildLnpOrdStages n rem (by omega)
      let t := n - (rem + 1)
      have ht : t < n := by omega
      have hsucc : n - rem = t + 1 := by omega
      let nextS : LnpOrdStageState n (t + 1) := castLnpOrdStage hsucc prev.val
      have hprevLen : nextS.builder.nodes.length ≤ n + rem * n * (2 * n + 1) := prev.property
      let loop := buildLnpOrdStageLoop n t ht nextS t (Nat.le_refl t)
      ⟨{ builder := loop.builder
         stateIdx := loop.stateIdx
         idx_lt := loop.idx_lt
         queried_ok := loop.queried_ok
         sem_ok := loop.sem_ok },
        by
          have h1 : loop.builder.nodes.length = nextS.builder.nodes.length + t * (2 * t + 1) :=
            loop.len_eq
          have h2 : t * (2 * t + 1) ≤ n * (2 * n + 1) :=
            Nat.mul_le_mul (Nat.le_of_lt ht) (by omega)
          have h3 : (rem + 1) * n * (2 * n + 1) = rem * n * (2 * n + 1) + n * (2 * n + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
          dsimp only at h1 ⊢
          omega⟩

private structure LnpOrdRootRes (n rem : Nat) (b0 : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)) where
  builder : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n)
  idx : Nat
  len_eq : builder.nodes.length = b0.nodes.length + 2 * rem
  idx_lt : idx < builder.nodes.length
  queried_ok : ∀ u ∈ robpQueriedAt builder.nodes idx,
    n - rem ≤ ((lnpVarOrder n).toFun u).val
  sem_ok : ∀ a : Assignment (n * n),
    (∀ i : Fin n, i.val < n - rem → a (lnpVar n i i) = false) →
    Clause.eval (robpEvalAt builder.nodes a idx) a = false

private def buildLnpOrdIrreflRoot (n : Nat) (b0 : OrdROBPBuilder (lnpVarOrder n) (lnpCNF n))
    (baseIdx : Nat) (hbaseLt : baseIdx < b0.nodes.length)
    (hbaseQ : ∀ u ∈ robpQueriedAt b0.nodes baseIdx, n ≤ ((lnpVarOrder n).toFun u).val)
    (hbaseSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      Clause.eval (robpEvalAt b0.nodes a baseIdx) a = false) :
    ∀ (rem : Nat), rem ≤ n → LnpOrdRootRes n rem b0
  | 0, _ =>
      { builder := b0
        idx := baseIdx
        len_eq := by simp only [Nat.mul_zero, Nat.add_zero]
        idx_lt := hbaseLt
        queried_ok := fun u hu => by rw [Nat.sub_zero]; exact hbaseQ u hu
        sem_ok := fun a hall => hbaseSem a fun i => hall i i.isLt }
  | rem + 1, hrem =>
      let prev := buildLnpOrdIrreflRoot n b0 baseIdx hbaseLt hbaseQ hbaseSem rem (by omega)
      let b := prev.builder
      let prevIdx := prev.idx
      let kVal := n - (rem + 1)
      let kFin : Fin n := ⟨kVal, by omega⟩
      let sinkClause : Clause (n * n) := lnpIrreflClause n kFin
      have hsinkMem : sinkClause ∈ lnpCNF n := lnpIrreflClause_mem_lnpCNF kFin
      let p1 := b.pushSink sinkClause hsinkMem
      have hsp1 := ordPushSink_spec b sinkClause hsinkMem
      have hprevLtB : prevIdx < b.nodes.length := prev.idx_lt
      have hprevLt1 : prevIdx < p1.1.nodes.length := by rw [hsp1.2.1]; omega
      have hsinkLt1 : p1.2 < p1.1.nodes.length := by rw [hsp1.1, hsp1.2.1]; omega
      have hrank : ((lnpVarOrder n).toFun (lnpVar n kFin kFin)).val = kVal :=
        lnpVarOrder_rank_diag kFin
      have hordPrev : ∀ u ∈ robpQueriedAt p1.1.nodes prevIdx,
          ((lnpVarOrder n).toFun (lnpVar n kFin kFin)).val < ((lnpVarOrder n).toFun u).val := by
        intro u hu
        rw [hsp1.2.2.2.2.1 prevIdx hprevLtB] at hu
        have hge := prev.queried_ok u hu
        omega
      have hordSink : ∀ u ∈ robpQueriedAt p1.1.nodes p1.2,
          ((lnpVarOrder n).toFun (lnpVar n kFin kFin)).val < ((lnpVarOrder n).toFun u).val := by
        intro u hu
        rw [hsp1.2.2.1] at hu
        cases hu
      let p2 := p1.1.pushBranch (lnpVar n kFin kFin) prevIdx p1.2 hprevLt1 hsinkLt1 hordPrev hordSink
      have hsp2 := ordPushBranch_spec p1.1 (lnpVar n kFin kFin)
        prevIdx p1.2 hprevLt1 hsinkLt1 hordPrev hordSink
      { builder := p2.1
        idx := p2.2
        len_eq := by rw [hsp2.2.1, hsp1.2.1, prev.len_eq]; omega
        idx_lt := by rw [hsp2.1, hsp2.2.1]; omega
        queried_ok := fun u hu => by
          rw [hsp2.2.2.1] at hu
          rcases List.mem_cons.mp hu with rfl | hlr
          · rw [hrank]
          · rcases List.mem_append.mp hlr with hl | hr
            · have := hordPrev u hl; omega
            · have := hordSink u hr; omega
        sem_ok := fun a hirr => by
          rw [hsp2.2.2.2.1 a]
          cases hkk : a (lnpVar n kFin kFin) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hsp1.2.2.2.2.2 prevIdx hprevLtB a]
              refine prev.sem_ok a fun i hi => ?_
              by_cases hik : i.val < kVal
              · exact hirr i hik
              · have heq : i = kFin := Fin.ext (by dsimp only [kFin, kVal] at *; omega)
                subst heq; exact hkk
          | true =>
              simp only [↓reduceIte]
              rw [hsp1.2.2.2.1 a]
              simp only [sinkClause, lnpIrreflClause, Clause.eval, List.any_cons, List.any_nil,
                Lit.eval, hkk, Bool.or_false]
              rfl }

/-- Explicit ordered Search-ROBP refuting `lnpCNF n` under `lnpVarOrder n` for every `n ≥ 1`. -/
def lnpOrderedSearchROBP (n : Nat) (hn : 1 ≤ n) :
    OrderedSearchROBP (lnpVarOrder n) (lnpCNF n) :=
  let st := buildLnpOrdStages n (n - 1) (by omega)
  let S : LnpOrdStageState n 1 := castLnpOrdStage (by omega : n - (n - 1) = 1) st.val
  let baseIdx := S.stateIdx ⟨0, hn⟩
  have hbaseLt : baseIdx < S.builder.nodes.length := S.idx_lt ⟨0, hn⟩ Nat.zero_lt_one
  have hbaseQ : ∀ u ∈ robpQueriedAt S.builder.nodes baseIdx,
      n ≤ ((lnpVarOrder n).toFun u).val := fun u hu => by
    have hge := S.queried_ok ⟨0, hn⟩ Nat.zero_lt_one u hu
    simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hge
  have hbaseSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      Clause.eval (robpEvalAt S.builder.nodes a baseIdx) a = false := fun a hirr =>
    S.sem_ok ⟨0, hn⟩ Nat.zero_lt_one a hirr fun j hj hne => by
      exfalso; exact hne (Fin.ext (Nat.lt_one_iff.mp hj))
  let root := buildLnpOrdIrreflRoot n S.builder baseIdx hbaseLt hbaseQ hbaseSem n (Nat.le_refl n)
  let trimmed := root.builder.nodes.take (root.idx + 1)
  have htrimLen : trimmed.length = root.idx + 1 := by
    dsimp only [trimmed]; rw [List.length_take]; exact Nat.min_eq_left root.idx_lt
  { nodes := trimmed
    valid := robpNodesValid_take root.builder.valid (root.idx + 1)
    nonempty := by intro h; rw [h] at htrimLen; cases htrimLen
    correct := fun a => by
      rw [htrimLen, Nat.add_sub_cancel]
      rw [robpEvalAt_take root.builder.valid a (root.idx + 1) root.idx (Nat.lt_succ_self _) root.idx_lt]
      exact root.sem_ok a fun _ h => by simp only [Nat.sub_self] at h; omega
    ordered := robpNodesOrdered_take_loc (lnpVarOrder n) [] root.builder.nodes (root.idx + 1)
      root.builder.ordered }

/-- Cubic size bound `≤ 3 * n ^ 3 + 3 * n` on `lnpOrderedSearchROBP n hn`. -/
theorem lnpOrderedSearchROBP_size_le (n : Nat) (hn : 1 ≤ n) :
    (lnpOrderedSearchROBP n hn).size ≤ 3 * n ^ 3 + 3 * n := by
  dsimp only [lnpOrderedSearchROBP, SearchROBP.size]
  let st := buildLnpOrdStages n (n - 1) (by omega)
  let S : LnpOrdStageState n 1 := castLnpOrdStage (by omega : n - (n - 1) = 1) st.val
  let baseIdx := S.stateIdx ⟨0, hn⟩
  have hbaseLt : baseIdx < S.builder.nodes.length := S.idx_lt ⟨0, hn⟩ Nat.zero_lt_one
  have hbaseQ : ∀ u ∈ robpQueriedAt S.builder.nodes baseIdx,
      n ≤ ((lnpVarOrder n).toFun u).val := fun u hu => by
    have hge := S.queried_ok ⟨0, hn⟩ Nat.zero_lt_one u hu
    simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hge
  have hbaseSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      Clause.eval (robpEvalAt S.builder.nodes a baseIdx) a = false := fun a hirr =>
    S.sem_ok ⟨0, hn⟩ Nat.zero_lt_one a hirr fun j hj hne => by
      exfalso; exact hne (Fin.ext (Nat.lt_one_iff.mp hj))
  let root := buildLnpOrdIrreflRoot n S.builder baseIdx hbaseLt hbaseQ hbaseSem n (Nat.le_refl n)
  have htake : (root.builder.nodes.take (root.idx + 1)).length ≤ root.builder.nodes.length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  have hlenR : root.builder.nodes.length = S.builder.nodes.length + 2 * n := root.len_eq
  have hst : S.builder.nodes.length ≤ n + (n - 1) * n * (2 * n + 1) := st.property
  have hcub : (n - 1) * n * (2 * n + 1) ≤ 3 * n ^ 3 := by
    have hle1 : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
    have hle2 : (n - 1) * n * (2 * n + 1) ≤ n * n * (3 * n) :=
      Nat.mul_le_mul hle1 (by omega)
    have hpow : n * n * (3 * n) = 3 * n ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm 3 n, ← Nat.mul_assoc, Nat.mul_comm (n * n * n) 3]
    omega
  change (root.builder.nodes.take (root.idx + 1)).length ≤ 3 * n ^ 3 + 3 * n
  omega

/-- **Cubic Ordered Resolution Upper Bound for `LNP_n`:**
For every `n ≥ 1`, `lnpCNF n` has an `OrderedResProof` under `(lnpVarOrder n).reverse`
of size at most `3 * n ^ 3 + 3 * n`. -/
theorem lnpCNF_poly_orderedRes_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ p : OrderedResProof (lnpVarOrder n).reverse (lnpCNF n), p.size ≤ 3 * n ^ 3 + 3 * n := by
  obtain ⟨p, hsz⟩ := orderedSearchROBP_to_orderedRes (lnpOrderedSearchROBP n hn)
  exact ⟨p, hsz ▸ lnpOrderedSearchROBP_size_le n hn⟩

private theorem lnpCNF_cnfSize_le (n : Nat) (hn : 1 ≤ n) :
    cnfSize (lnpCNF n) ≤ 8 * (n + 2) ^ 4 := by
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
  have h1 : cnfSize (lnpIrreflClauses n) ≤ n * 2 := by
    refine Nat.le_trans (cnfSize_le 2 _ fun c hc => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; simp [lnpIrreflClause]
    · simp [lnpIrreflClauses]
  have h2 : cnfSize (lnpTransClauses n) ≤ n * (n * n) * 4 := by
    refine Nat.le_trans (cnfSize_le 4 _ fun c hc => ?_) ?_
    · simp only [lnpTransClauses, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨i, _, j, _, k, _, rfl⟩ := hc; simp [lnpTransClause]
    · apply Nat.mul_le_mul _ (Nat.le_refl 4)
      dsimp only [lnpTransClauses]
      refine Nat.le_trans (hflat (n * n) (List.finRange n) _ fun i _ => ?_) ?_
      · refine Nat.le_trans (hflat n _ _ fun j _ => ?_) ?_
        · simp only [List.length_map]
          exact Nat.le_trans (List.length_filter_le _ _) (by simp)
        · exact Nat.mul_le_mul (Nat.le_trans (List.length_filter_le _ _) (by simp)) (Nat.le_refl n)
      · simp
  have h3 : cnfSize (lnpNoMinClauses n) ≤ n * (n + 1) := by
    refine Nat.le_trans (cnfSize_le (n + 1) _ fun c hc => ?_) ?_
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc; simp [lnpNoMinClause]
    · simp [lnpNoMinClauses]
  dsimp only [lnpCNF]
  rw [cnfSize_append, cnfSize_append]
  have hn2 : n ≤ n + 2 := Nat.le_add_right n 2
  have hn1 : n + 1 ≤ n + 2 := Nat.le_add_right (n + 1) 1
  have h_nn : n * n ≤ (n + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hn2 hn2
  have h_n3 : n * (n * n) ≤ (n + 2) ^ 3 := by
    rw [Nat.pow_succ, Nat.mul_comm _ (n + 2)]; exact Nat.mul_le_mul hn2 h_nn
  have h_n4 : n * (n * n) * 4 ≤ 4 * (n + 2) ^ 4 := by
    have : n * (n * n) ≤ (n + 2) ^ 4 :=
      Nat.le_trans h_n3 (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have h_n2 : n * (n + 1) ≤ (n + 2) ^ 4 := by
    have : n * (n + 1) ≤ (n + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hn2 hn1
    exact Nat.le_trans this (Nat.pow_le_pow_right (by omega) (by decide))
  have h_n1 : n * 2 ≤ 2 * (n + 2) ^ 4 := by
    have h1n : (n + 2) ≤ (n + 2) ^ 4 := by
      calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have : n ≤ (n + 2) ^ 4 := Nat.le_trans hn2 h1n
    omega
  omega

/-- **`TreeRes` Cannot `p`-Simulate `OrderedRes` (`TreeRes ⊈_p OrderedRes`):**
Constructive cubic `OrderedRes` refutations of `lnpCNF n` defeat every polynomial bound `c, k`
against `lnpCNF_exp_treeRes_lower_bound`. -/
theorem treeRes_not_p_simulates_orderedRes :
    ¬ PSimulates treeResSystem orderedResSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (4 * k) (c * 256 ^ k + 1)
  let n := m + 1
  have hn3 : 3 ≤ n := by omega
  obtain ⟨p, hpsz⟩ := lnpCNF_poly_orderedRes_refutation n (by omega)
  let pAny : OrderedResAnyProof (lnpCNF n) := ⟨(lnpVarOrder n).reverse, p⟩
  obtain ⟨t, htsz⟩ := hsim pAny
  have hlb := (lnpCNF_exp_treeRes_lower_bound n t).2
  have hcsz := lnpCNF_cnfSize_le n (by omega)
  have hnn : n * n ≤ (n + 2) ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hn3b : n ^ 3 ≤ (n + 2) ^ 4 :=
    Nat.le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right (by omega) (by decide))
  have hnn4 : n * n ≤ (n + 2) ^ 4 :=
    Nat.le_trans hnn (Nat.pow_le_pow_right (by omega) (by decide))
  have hn4 : n ≤ (n + 2) ^ 4 := by
    have h1n : (n + 2) ≤ (n + 2) ^ 4 := by
      calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.le_trans (by omega : n ≤ n + 2) h1n
  have h2le : 2 ≤ (n + 2) ^ 4 := by
    have h1n : n + 2 ≤ (n + 2) ^ 4 := by
      calc n + 2 = (n + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    exact Nat.le_trans (by omega : 2 ≤ n + 2) h1n
  have hbase : orderedResSystem.size pAny + cnfSize (lnpCNF n) + n * n + 2 ≤ 16 * (n + 2) ^ 4 := by
    have hordSz : orderedResSystem.size pAny = p.size := rfl
    have hps : p.size ≤ 3 * (n + 2) ^ 4 + 3 * (n + 2) ^ 4 := by
      have : 3 * n ^ 3 + 3 * n ≤ 3 * (n + 2) ^ 4 + 3 * (n + 2) ^ 4 := Nat.add_le_add
        (Nat.mul_le_mul_left 3 hn3b) (Nat.mul_le_mul_left 3 hn4)
      exact Nat.le_trans hpsz this
    omega
  have hn2m : n + 2 ≤ 2 * (m + 2) := by dsimp only [n]; omega
  have hpow4 : (n + 2) ^ 4 ≤ 16 * (m + 2) ^ 4 := by
    calc (n + 2) ^ 4 ≤ (2 * (m + 2)) ^ 4 := Nat.pow_le_pow_left hn2m 4
      _ = 2 ^ 4 * (m + 2) ^ 4 := Nat.mul_pow _ _ 4
      _ = 16 * (m + 2) ^ 4 := by norm_num
  have hbase_m : orderedResSystem.size pAny + cnfSize (lnpCNF n) + n * n + 2 ≤ 256 * (m + 2) ^ 4 := by
    omega
  have hpow : (orderedResSystem.size pAny + cnfSize (lnpCNF n) + n * n + 2) ^ k ≤
      (256 * (m + 2) ^ 4) ^ k := Nat.pow_le_pow_left hbase_m k
  have hexp : (256 * (m + 2) ^ 4) ^ k = 256 ^ k * (m + 2) ^ (4 * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm 4 k]
  have hts : t.tree.size = treeResSystem.size t := rfl
  have h2m : 2 ^ m = 2 ^ (n - 1) := by dsimp only [n]; rfl
  have hbound : 2 ^ m ≤ (c * 256 ^ k + 1) * (m + 2) ^ (4 * k) := by
    calc 2 ^ m = 2 ^ (n - 1) := h2m
      _ ≤ t.tree.size := hlb
      _ = treeResSystem.size t := hts
      _ ≤ c * (orderedResSystem.size pAny + cnfSize (lnpCNF n) + n * n + 2) ^ k := htsz
      _ ≤ c * (256 ^ k * (m + 2) ^ (4 * k)) := Nat.mul_le_mul_left c (hexp ▸ hpow)
      _ = c * 256 ^ k * (m + 2) ^ (4 * k) := by rw [Nat.mul_assoc]
      _ ≤ (c * 256 ^ k + 1) * (m + 2) ^ (4 * k) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
  omega

/-! ## Section 3: Pointer-Addressing `orderedSepCNF D` (`O(N^2)` TreeRes vs. All-Order `2 ^ Ω(N / log N)` OrderedRes) -/

/-- `b`-th binary bit (`0` = least significant) of `x : Nat`. -/
def bitAt (x b : Nat) : Bool :=
  decide ((x / 2 ^ b) % 2 = 1)

private theorem bitAt_lt_two_pow :
    ∀ (D : Nat) (x y : Nat), x < 2 ^ D → y < 2 ^ D → (∀ b < D, bitAt x b = bitAt y b) → x = y
  | 0, x, y, hx, hy, _ => by simp only [Nat.pow_zero] at hx hy; omega
  | D + 1, x, y, hx, hy, hall => by
      have h0 := hall 0 (Nat.zero_lt_succ D)
      simp only [bitAt, Nat.pow_zero, Nat.div_one] at h0
      have hmod : x % 2 = y % 2 := by
        have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
        have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
        rcases hx2 with h1 | h1 <;> rcases hy2 with h2 | h2 <;> simp_all
      have hx_div : x / 2 < 2 ^ D := by
        have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hx; omega
      have hy_div : y / 2 < 2 ^ D := by
        have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [hpow] at hy; omega
      have ih := bitAt_lt_two_pow D (x / 2) (y / 2) hx_div hy_div fun b hb => by
        have hb1 := hall (b + 1) (Nat.succ_lt_succ hb)
        simp only [bitAt, Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, ← Nat.div_div_eq_div_mul] at hb1 ⊢
        exact hb1
      omega

private theorem bitAt_add_two_pow_lt {acc d j : Nat} (hjd : j < d) :
    bitAt (acc + 2 ^ d) j = bitAt acc j := by
  dsimp only [bitAt]
  have hpow : 2 ^ d = 2 ^ j * (2 ^ (d - j - 1) * 2) := by
    calc 2 ^ d = 2 ^ (j + ((d - j - 1) + 1)) := by congr 1; omega
      _ = 2 ^ j * (2 ^ (d - j - 1) * 2) := by rw [Nat.pow_add, Nat.pow_succ]
  rw [hpow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j), Nat.add_mul_mod_self_right]

private theorem bitAt_add_two_pow_eq {acc d : Nat} (hacc : acc < 2 ^ d) :
    bitAt (acc + 2 ^ d) d = true := by
  dsimp only [bitAt]
  have h1 : acc + 2 ^ d = acc + 1 * 2 ^ d := by rw [Nat.one_mul]
  rw [h1, Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt hacc]
  decide

private theorem bitAt_lt_eq_false {acc d : Nat} (hacc : acc < 2 ^ d) :
    bitAt acc d = false := by
  dsimp only [bitAt]
  rw [Nat.div_eq_of_lt hacc]
  decide

/-- Number of data bits in `orderedSepCNF D`: `N = 2 ^ D`. -/
abbrev sepN (D : Nat) : Nat := 2 ^ D

/-- Number of disjoint `D`-bit address blocks in `orderedSepCNF D`: `m = (2 ^ D) / D`. -/
abbrev sepM (D : Nat) : Nat := 2 ^ D / D

/-- Total variable count `N + m` in `orderedSepCNF D`. -/
abbrev sepTotal (D : Nat) : Nat := sepN D + sepM D

/-- Data variable `ℓ ∈ Fin (2 ^ D)` in `orderedSepCNF D`. -/
def sepDataVar (D : Nat) (ℓ : Fin (sepN D)) : Fin (sepTotal D) :=
  ⟨ℓ.val, Nat.lt_of_lt_of_le ℓ.isLt (Nat.le_add_right _ _)⟩

/-- Selector variable `s_k` (`k ∈ Fin (sepM D)`) in `orderedSepCNF D`. -/
def sepSelVar (D : Nat) (k : Fin (sepM D)) : Fin (sepTotal D) :=
  ⟨sepN D + k.val, Nat.add_lt_add_left k.isLt _⟩

/-- Address-bit variable `(k, b)` (`k : Fin (sepM D)`, `b : Fin D`) inside block `k` of `dataVar`. -/
def sepBlockVar (D : Nat) (k : Fin (sepM D)) (b : Fin D) : Fin (sepTotal D) :=
  ⟨k.val * D + b.val, by
    have hk : (k.val + 1) * D ≤ sepM D * D := Nat.mul_le_mul_right D k.isLt
    have hm : sepM D * D ≤ sepN D := Nat.div_mul_le_self (sepN D) D
    rw [Nat.add_mul, Nat.one_mul] at hk
    have hb : b.val < D := b.isLt
    have hlt : k.val * D + b.val < sepN D := by omega
    exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)⟩

/-- Address-bit `dataVar` index `⟨k * D + b, _⟩ : Fin (sepN D)` corresponding to `sepBlockVar D k b`. -/
def sepBlockDataFin (D : Nat) (k : Fin (sepM D)) (b : Fin D) : Fin (sepN D) :=
  ⟨k.val * D + b.val, by
    have hk : (k.val + 1) * D ≤ sepM D * D := Nat.mul_le_mul_right D k.isLt
    have hm : sepM D * D ≤ sepN D := Nat.div_mul_le_self (sepN D) D
    rw [Nat.add_mul, Nat.one_mul] at hk
    have hb : b.val < D := b.isLt
    omega⟩

private theorem sepDataVar_blockDataFin {D : Nat} (k : Fin (sepM D)) (b : Fin D) :
    sepDataVar D (sepBlockDataFin D k b) = sepBlockVar D k b := rfl

private theorem sepBlockVar_inj {D : Nat} {k₁ k₂ : Fin (sepM D)} {b₁ b₂ : Fin D}
    (h : sepBlockVar D k₁ b₁ = sepBlockVar D k₂ b₂) : k₁ = k₂ ∧ b₁ = b₂ := by
  have hv := congrArg Fin.val h
  dsimp only [sepBlockVar] at hv
  have hD : 0 < D := Nat.lt_of_le_of_lt (Nat.zero_le _) b₁.isLt
  have hk : k₁.val = k₂.val := by
    have hd := congrArg (· / D) hv
    rw [Nat.mul_comm k₁.val D, Nat.mul_add_div hD, Nat.div_eq_of_lt b₁.isLt, Nat.add_zero,
      Nat.mul_comm k₂.val D, Nat.mul_add_div hD, Nat.div_eq_of_lt b₂.isLt, Nat.add_zero] at hd
    exact hd
  exact ⟨Fin.ext hk, Fin.ext (by rw [hk] at hv; omega)⟩

private theorem sepSelVar_ne_dataVar {D : Nat} (k : Fin (sepM D)) (ℓ : Fin (sepN D)) :
    sepSelVar D k ≠ sepDataVar D ℓ := fun h => by
  have hv := congrArg Fin.val h
  dsimp only [sepSelVar, sepDataVar] at hv
  omega

private theorem sepSelVar_ne_blockVar {D : Nat} (k k' : Fin (sepM D)) (b : Fin D) :
    sepSelVar D k ≠ sepBlockVar D k' b := fun h =>
  sepSelVar_ne_dataVar k (sepBlockDataFin D k' b) h

private theorem sepSelVar_inj {D : Nat} {k₁ k₂ : Fin (sepM D)}
    (h : sepSelVar D k₁ = sepSelVar D k₂) : k₁ = k₂ :=
  Fin.ext (by have := congrArg Fin.val h; dsimp only [sepSelVar] at this; omega)

/-- Positive disjunction of all selector variables `[s_0, ..., s_{m - 1}]`. -/
def sepSelAllClause (D : Nat) : Clause (sepTotal D) :=
  (List.finRange (sepM D)).map fun k => ⟨sepSelVar D k, true⟩

/-- `D` address literals asserting `blockVar D k b = bitAt ℓ b` (so falsified iff all bits match `ℓ`). -/
def sepAddrBitLits (D : Nat) (k : Fin (sepM D)) (ℓ : Fin (sepN D)) : Clause (sepTotal D) :=
  (List.finRange D).map fun b => ⟨sepBlockVar D k b, !(bitAt ℓ.val b.val)⟩

/-- Pointer-addressing contradiction clause `¬s_k ∨ (B_k ≠ ℓ) ∨ dataLit(ℓ, sgn)`. -/
def sepAddrClause (D : Nat) (k : Fin (sepM D)) (ℓ : Fin (sepN D)) (sgn : Bool) :
    Clause (sepTotal D) :=
  ⟨sepSelVar D k, false⟩ :: (sepAddrBitLits D k ℓ ++ [⟨sepDataVar D ℓ, sgn⟩])

/-- Block `k` clauses checking all `N` targets `ℓ` with both polarities of `dataVar D ℓ`. -/
def sepBlockClauses (D : Nat) (k : Fin (sepM D)) : CNF (sepTotal D) :=
  (List.finRange (sepN D)).flatMap fun ℓ => [sepAddrClause D k ℓ false, sepAddrClause D k ℓ true]

/-- Full pointer-addressing formula `orderedSepCNF D` separating `TreeRes` (`O(N^2)`) from
all-order `OrderedRes` (`2 ^ Ω(N / log N)`). -/
def orderedSepCNF (D : Nat) : CNF (sepTotal D) :=
  sepSelAllClause D :: (List.finRange (sepM D)).flatMap (sepBlockClauses D)

private theorem sepSelAllClause_mem (D : Nat) : sepSelAllClause D ∈ orderedSepCNF D :=
  List.mem_cons_self

private theorem sepAddrClause_mem {D : Nat} (k : Fin (sepM D)) (ℓ : Fin (sepN D)) (sgn : Bool) :
    sepAddrClause D k ℓ sgn ∈ orderedSepCNF D := by
  refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, List.mem_finRange k, ?_⟩)
  refine List.mem_flatMap.mpr ⟨ℓ, List.mem_finRange ℓ, ?_⟩
  cases sgn <;> simp

private theorem mem_orderedSepCNF_iff {D : Nat} {c : Clause (sepTotal D)} :
    c ∈ orderedSepCNF D ↔
      c = sepSelAllClause D ∨ ∃ k ℓ sgn, c = sepAddrClause D k ℓ sgn := by
  constructor
  · intro hc
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact Or.inl rfl
    · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc'
      obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hk
      rcases List.mem_cons.mp hℓ with rfl | hℓ'
      · exact Or.inr ⟨k, ℓ, false, rfl⟩
      · rcases List.mem_cons.mp hℓ' with rfl | hnil
        · exact Or.inr ⟨k, ℓ, true, rfl⟩
        · cases hnil
  · rintro (rfl | ⟨k, ℓ, sgn, rfl⟩)
    · exact sepSelAllClause_mem D
    · exact sepAddrClause_mem k ℓ sgn

private theorem sepM_bounds {D : Nat} (hD : 4 ≤ D) : 4 ≤ sepM D ∧ sepM D ≤ sepN D := by
  have hle : 4 * D ≤ 2 ^ D := by
    have h4 : 4 ≤ D := hD
    clear hD
    induction h4 with
    | refl => decide
    | step h ih =>
        rename_i k
        have hk : 16 ≤ 2 ^ k := by
          calc 16 = 2 ^ 4 := by decide
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) h
        have hm : 4 * (k + 1) = 4 * k + 4 := by omega
        have hp : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
        omega
  have hpos : 0 < D := by omega
  have h1 : 4 ≤ sepN D / D := (Nat.le_div_iff_mul_le hpos).mpr hle
  have h2 : sepN D / D ≤ sepN D := Nat.div_le_self _ _
  exact ⟨h1, h2⟩

private theorem cnfSize_orderedSepCNF_le {D : Nat} (hD : 4 ≤ D) :
    cnfSize (orderedSepCNF D) ≤ 5 * (sepN D) ^ 2 + 1 := by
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
  let rest := (List.finRange (sepM D)).flatMap (sepBlockClauses D)
  have hrestLen : rest.length ≤ sepM D * (2 * sepN D) := by
    refine Nat.le_trans (hflat (2 * sepN D) (List.finRange (sepM D)) _ fun k _ => ?_) (by simp)
    refine Nat.le_trans (hflat 2 (List.finRange (sepN D)) _ fun _ _ => by simp) ?_
    simp [Nat.mul_comm]
  have hrestSz : cnfSize rest ≤ rest.length * (2 * D) := by
    refine cnfSize_le (2 * D) rest fun c hc => ?_
    obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp hc
    obtain ⟨ℓ, _, hℓ⟩ := List.mem_flatMap.mp hk
    have hlen : ∀ sgn : Bool, (sepAddrClause D k ℓ sgn).length = D + 2 := fun _ => by
      simp [sepAddrClause, sepAddrBitLits]
    rcases List.mem_cons.mp hℓ with rfl | hℓ'
    · rw [hlen false]; omega
    · rcases List.mem_cons.mp hℓ' with rfl | hnil
      · rw [hlen true]; omega
      · cases hnil
  have hprod : sepM D * (2 * sepN D) * (2 * D) ≤ 4 * (sepN D) ^ 2 := by
    have hm := Nat.div_mul_le_self (sepN D) D
    calc sepM D * (2 * sepN D) * (2 * D) = 4 * (sepM D * D) * sepN D := by ring
      _ ≤ 4 * sepN D * sepN D := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hm)
      _ = 4 * (sepN D) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
  have hrest_bnd : cnfSize rest ≤ 4 * (sepN D) ^ 2 :=
    Nat.le_trans hrestSz (Nat.le_trans (Nat.mul_le_mul_right _ hrestLen) hprod)
  have hsel : (sepSelAllClause D).length + 1 ≤ sepN D + 1 := by
    have hle := (sepM_bounds hD).2
    simp only [sepSelAllClause, List.length_map, List.length_finRange]; omega
  have hnn : sepN D ≤ (sepN D) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_self _
  change (sepSelAllClause D).length + 1 + cnfSize rest ≤ 5 * (sepN D) ^ 2 + 1
  omega

/-- Constructive `DPLLTree` refuting block `k` of `orderedSepCNF D` in `≤ 2 * 2 ^ rem` leaves. -/
private def sepBlockDPLL (D : Nat) (hD : 1 ≤ D) (k : Fin (sepM D)) :
    (rem : Nat) → rem ≤ D → (acc : Nat) → acc < 2 ^ (D - rem) → DPLLTree (sepTotal D)
  | 0, _, acc, hacc =>
      let haccN : acc < sepN D := by simpa only [Nat.sub_zero] using hacc
      let ℓ : Fin (sepN D) := ⟨acc, haccN⟩
      if acc / D = k.val then
        .falsified (sepAddrClause D k ℓ (!(bitAt acc (acc % D))))
      else
        .branch (sepDataVar D ℓ)
          (.falsified (sepAddrClause D k ℓ true))
          (.falsified (sepAddrClause D k ℓ false))
  | rem + 1, hrem, acc, hacc =>
      let d := D - (rem + 1)
      have hd : d < D := by omega
      have hsucc : D - rem = d + 1 := by omega
      have hacc' : acc < 2 ^ d := hacc
      have hacc0 : acc < 2 ^ (D - rem) := by
        rw [hsucc, Nat.pow_succ]; omega
      have hacc1 : acc + 2 ^ d < 2 ^ (D - rem) := by
        rw [hsucc, Nat.pow_succ]; omega
      .branch (sepBlockVar D k ⟨d, hd⟩)
        (sepBlockDPLL D hD k rem (by omega) acc hacc0)
        (sepBlockDPLL D hD k rem (by omega) (acc + 2 ^ d) hacc1)

private theorem sepBlockDPLL_leaves_le {D : Nat} (hD : 1 ≤ D) (k : Fin (sepM D)) :
    ∀ (rem : Nat) (hrem : rem ≤ D) (acc : Nat) (hacc : acc < 2 ^ (D - rem)),
      (sepBlockDPLL D hD k rem hrem acc hacc).leaves ≤ 2 * 2 ^ rem
  | 0, _, acc, hacc => by
      dsimp only [sepBlockDPLL]
      split_ifs <;> simp [DPLLTree.leaves]
  | rem + 1, hrem, acc, hacc => by
      dsimp only [sepBlockDPLL, DPLLTree.leaves]
      have hsucc : D - rem = (D - (rem + 1)) + 1 := by omega
      have hacc0 : acc < 2 ^ (D - rem) := by rw [hsucc, Nat.pow_succ]; omega
      have hacc1 : acc + 2 ^ (D - (rem + 1)) < 2 ^ (D - rem) := by rw [hsucc, Nat.pow_succ]; omega
      have ih0 := sepBlockDPLL_leaves_le hD k rem (by omega) acc hacc0
      have ih1 := sepBlockDPLL_leaves_le hD k rem (by omega) (acc + 2 ^ (D - (rem + 1))) hacc1
      rw [Nat.pow_succ]
      omega

private theorem sepAddrClause_falsified_of {D : Nat} {ρ : PartialAssign (sepTotal D)}
    {k : Fin (sepM D)} {ℓ : Fin (sepN D)} {sgn : Bool}
    (hsel : ρ (sepSelVar D k) = some true)
    (hbits : ∀ b : Fin D, ρ (sepBlockVar D k b) = some (bitAt ℓ.val b.val))
    (hdata : ρ (sepDataVar D ℓ) = some (!sgn)) :
    Clause.falsifiedBy ρ (sepAddrClause D k ℓ sgn) = true := by
  refine (Clause.falsifiedBy_iff ρ _).mpr fun lt hm => ?_
  dsimp only [sepAddrClause] at hm
  rcases List.mem_cons.mp hm with rfl | hm'
  · simp [hsel]
  · rcases List.mem_append.mp hm' with hbl | hdl
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hbl
      simp only [hbits b]
      cases bitAt ℓ.val b.val <;> rfl
    · simp only [List.mem_singleton] at hdl
      subst hdl
      simp [hdata]

private theorem sepBlockDPLL_valid {D : Nat} (hD : 1 ≤ D) (k : Fin (sepM D)) :
    ∀ (rem : Nat) (hrem : rem ≤ D) (acc : Nat) (hacc : acc < 2 ^ (D - rem))
      (ρ : PartialAssign (sepTotal D)),
      ρ (sepSelVar D k) = some true →
      (∀ b : Fin D, b.val < D - rem → ρ (sepBlockVar D k b) = some (bitAt acc b.val)) →
      (∀ b : Fin D, D - rem ≤ b.val → ρ (sepBlockVar D k b) = none) →
      (∀ ℓ : Fin (sepN D), ℓ.val / D ≠ k.val → ρ (sepDataVar D ℓ) = none) →
      (sepBlockDPLL D hD k rem hrem acc hacc).isValid (orderedSepCNF D) ρ = true
  | 0, _, acc, hacc, ρ, hsel, hbits, _, hdata => by
      dsimp only [sepBlockDPLL]
      have haccN : acc < sepN D := by simpa only [Nat.sub_zero] using hacc
      let ℓ : Fin (sepN D) := ⟨acc, haccN⟩
      have hbits' : ∀ b : Fin D, ρ (sepBlockVar D k b) = some (bitAt ℓ.val b.val) := fun b =>
        hbits b (by omega)
      by_cases hdiv : acc / D = k.val
      · simp only [hdiv, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨sepAddrClause_mem k ℓ _, sepAddrClause_falsified_of hsel hbits' ?_⟩
        let b0 : Fin D := ⟨acc % D, Nat.mod_lt acc hD⟩
        have heqv : sepDataVar D ℓ = sepBlockVar D k b0 := by
          apply Fin.ext
          dsimp only [sepDataVar, sepBlockVar, ℓ, b0]
          rw [← hdiv, Nat.mul_comm (acc / D) D]
          exact (Nat.div_add_mod acc D).symm
        rw [heqv, Bool.not_not]
        exact hbits' b0
      · simp only [hdiv, ↓reduceIte, DPLLTree.isValid, Bool.and_eq_true,
          Option.isNone_iff_eq_none, decide_eq_true_eq]
        have hnone : ρ (sepDataVar D ℓ) = none := hdata ℓ hdiv
        have hselF : assignSet ρ (sepDataVar D ℓ) false (sepSelVar D k) = some true := by
          rw [assignSet_ne ρ (sepSelVar_ne_dataVar k ℓ)]; exact hsel
        have hselT : assignSet ρ (sepDataVar D ℓ) true (sepSelVar D k) = some true := by
          rw [assignSet_ne ρ (sepSelVar_ne_dataVar k ℓ)]; exact hsel
        refine ⟨⟨hnone, sepAddrClause_mem k ℓ true,
            sepAddrClause_falsified_of hselF ?_ ?_⟩,
          sepAddrClause_mem k ℓ false, sepAddrClause_falsified_of hselT ?_ ?_⟩
        · intro b
          by_cases hbv : sepBlockVar D k b = sepDataVar D ℓ
          · exfalso
            have hv := congrArg Fin.val hbv
            have hdv : ℓ.val / D = k.val := by
              have hq := congrArg (· / D) hv
              dsimp only [sepBlockVar, sepDataVar] at hq
              rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt b.isLt, Nat.add_zero] at hq
              exact hq.symm
            exact hdiv hdv
          · rw [assignSet_ne ρ hbv]; exact hbits' b
        · rw [assignSet_self]; rfl
        · intro b
          by_cases hbv : sepBlockVar D k b = sepDataVar D ℓ
          · exfalso
            have hv := congrArg Fin.val hbv
            have hdv : ℓ.val / D = k.val := by
              have hq := congrArg (· / D) hv
              dsimp only [sepBlockVar, sepDataVar] at hq
              rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt b.isLt, Nat.add_zero] at hq
              exact hq.symm
            exact hdiv hdv
          · rw [assignSet_ne ρ hbv]; exact hbits' b
        · rw [assignSet_self]; rfl
  | rem + 1, hrem, acc, hacc, ρ, hsel, hbits, hnone, hdata => by
      dsimp only [sepBlockDPLL, DPLLTree.isValid]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
      let d := D - (rem + 1)
      let v := sepBlockVar D k ⟨d, by omega⟩
      have hv_none : ρ v = none := hnone ⟨d, by omega⟩ (by dsimp only [d]; omega)
      have hsel_ne : sepSelVar D k ≠ v := sepSelVar_ne_blockVar k k ⟨d, by omega⟩
      refine ⟨⟨hv_none, ?_⟩, ?_⟩
      · refine sepBlockDPLL_valid hD k rem (by omega) acc _ (assignSet ρ v false) ?_ ?_ ?_ ?_
        · rw [assignSet_ne ρ hsel_ne]; exact hsel
        · intro b hb
          have hb_le : b.val ≤ d := by dsimp only [d]; omega
          rcases Nat.lt_or_eq_of_le hb_le with hblt | hbeq
          · have hne : sepBlockVar D k b ≠ v := fun h => by
              have hbv : b.val = d := congrArg Fin.val (sepBlockVar_inj h).2
              omega
            rw [assignSet_ne ρ hne]; exact hbits b hblt
          · have heqb : sepBlockVar D k b = v := by
              congr 1; exact Fin.ext hbeq
            rw [heqb, assignSet_self]
            have hb_d : b.val = d := hbeq
            rw [hb_d, bitAt_lt_eq_false hacc]
        · intro b hb
          have hne : sepBlockVar D k b ≠ v := fun h => by
            have hbv : b.val = d := congrArg Fin.val (sepBlockVar_inj h).2
            dsimp only [d] at hbv; omega
          rw [assignSet_ne ρ hne]
          exact hnone b (by omega)
        · intro ℓ hdiv
          have hne : sepDataVar D ℓ ≠ v := fun h => by
            have hv := congrArg Fin.val h
            have hq := congrArg (· / D) hv
            dsimp only [sepDataVar, v, sepBlockVar] at hq
            rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega : d < D),
              Nat.add_zero] at hq
            exact hdiv hq
          rw [assignSet_ne ρ hne]; exact hdata ℓ hdiv
      · refine sepBlockDPLL_valid hD k rem (by omega) (acc + 2 ^ d) _ (assignSet ρ v true) ?_ ?_ ?_ ?_
        · rw [assignSet_ne ρ hsel_ne]; exact hsel
        · intro b hb
          have hb_le : b.val ≤ d := by dsimp only [d]; omega
          rcases Nat.lt_or_eq_of_le hb_le with hblt | hbeq
          · have hne : sepBlockVar D k b ≠ v := fun h => by
              have hbv : b.val = d := congrArg Fin.val (sepBlockVar_inj h).2
              omega
            rw [assignSet_ne ρ hne, bitAt_add_two_pow_lt hblt]
            exact hbits b hblt
          · have heqb : sepBlockVar D k b = v := by
              congr 1; exact Fin.ext hbeq
            rw [heqb, assignSet_self, hbeq, bitAt_add_two_pow_eq hacc]
        · intro b hb
          have hne : sepBlockVar D k b ≠ v := fun h => by
            have hbv : b.val = d := congrArg Fin.val (sepBlockVar_inj h).2
            dsimp only [d] at hbv; omega
          rw [assignSet_ne ρ hne]
          exact hnone b (by omega)
        · intro ℓ hdiv
          have hne : sepDataVar D ℓ ≠ v := fun h => by
            have hv := congrArg Fin.val h
            have hq := congrArg (· / D) hv
            dsimp only [sepDataVar, v, sepBlockVar] at hq
            rw [Nat.mul_comm, Nat.mul_add_div hD, Nat.div_eq_of_lt (by omega : d < D),
              Nat.add_zero] at hq
            exact hdiv hq
          rw [assignSet_ne ρ hne]; exact hdata ℓ hdiv

private def sepDPLL (D : Nat) (hD : 1 ≤ D) : (rem : Nat) → rem ≤ sepM D → DPLLTree (sepTotal D)
  | 0, _ => .falsified (sepSelAllClause D)
  | rem + 1, hrem =>
      let kVal := sepM D - (rem + 1)
      let k : Fin (sepM D) := ⟨kVal, by omega⟩
      .branch (sepSelVar D k)
        (sepDPLL D hD rem (by omega))
        (sepBlockDPLL D hD k D (Nat.le_refl D) 0 (by rw [Nat.sub_self]; exact Nat.two_pow_pos 0))

private theorem sepDPLL_leaves_le {D : Nat} (hD : 1 ≤ D) :
    ∀ (rem : Nat) (hrem : rem ≤ sepM D), (sepDPLL D hD rem hrem).leaves ≤ 2 * rem * sepN D + 1
  | 0, _ => by simp [sepDPLL, DPLLTree.leaves]
  | rem + 1, hrem => by
      dsimp only [sepDPLL, DPLLTree.leaves]
      have ih := sepDPLL_leaves_le hD rem (by omega)
      have hb := sepBlockDPLL_leaves_le hD ⟨sepM D - (rem + 1), by omega⟩ D (Nat.le_refl D)
        0 (by rw [Nat.sub_self]; exact Nat.two_pow_pos 0)
      have hmul : 2 * (rem + 1) * 2 ^ D = 2 * rem * 2 ^ D + 2 * 2 ^ D := by
        rw [Nat.mul_add 2 rem 1, Nat.add_mul, Nat.mul_one]
      change _ ≤ 2 * rem * 2 ^ D + 1 at ih
      change _ ≤ 2 * (rem + 1) * 2 ^ D + 1
      omega

private theorem sepDPLL_valid {D : Nat} (hD : 1 ≤ D) :
    ∀ (rem : Nat) (hrem : rem ≤ sepM D) (ρ : PartialAssign (sepTotal D)),
      (∀ k : Fin (sepM D), k.val < sepM D - rem → ρ (sepSelVar D k) = some false) →
      (∀ k : Fin (sepM D), sepM D - rem ≤ k.val → ρ (sepSelVar D k) = none) →
      (∀ ℓ : Fin (sepN D), ρ (sepDataVar D ℓ) = none) →
      (sepDPLL D hD rem hrem).isValid (orderedSepCNF D) ρ = true
  | 0, _, ρ, hfalse, _, _ => by
      simp only [sepDPLL, DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨sepSelAllClause_mem D, (Clause.falsifiedBy_iff ρ _).mpr fun lt hm => ?_⟩
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hm
      simpa using hfalse k (by omega)
  | rem + 1, hrem, ρ, hfalse, hnone, hdata => by
      dsimp only [sepDPLL, DPLLTree.isValid]
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none]
      let kVal := sepM D - (rem + 1)
      let k : Fin (sepM D) := ⟨kVal, by omega⟩
      have hk_none : ρ (sepSelVar D k) = none := hnone k (by dsimp only [k]; omega)
      refine ⟨⟨hk_none, ?_⟩, ?_⟩
      · refine sepDPLL_valid hD rem (by omega) _ ?_ ?_ ?_
        · intro k' hk'
          by_cases heq : k' = k
          · subst heq; rw [assignSet_self]
          · rw [assignSet_ne ρ (fun h => heq (sepSelVar_inj h))]
            exact hfalse k' (by
              have hne : k'.val ≠ kVal := fun he => heq (Fin.ext he)
              dsimp only [kVal] at hne; omega)
        · intro k' hk'
          have hne : k' ≠ k := fun he => by
            have := congrArg Fin.val he; dsimp only [k, kVal] at this; omega
          have hnek : k'.val ≠ sepM D - (rem + 1) := fun hv => hne (Fin.ext hv)
          rw [assignSet_ne ρ (fun h => hne (sepSelVar_inj h))]
          exact hnone k' (by omega)
        · intro ℓ
          rw [assignSet_ne ρ (fun h => sepSelVar_ne_dataVar k ℓ h.symm)]
          exact hdata ℓ
      · refine sepBlockDPLL_valid hD k D (Nat.le_refl D) 0
          (by rw [Nat.sub_self]; exact Nat.two_pow_pos 0) _
          (assignSet_self ρ _ true) ?_ ?_ ?_
        · intro b hb; rw [Nat.sub_self] at hb; cases hb
        · intro b _
          rw [assignSet_ne ρ (fun h => sepSelVar_ne_blockVar k k b h.symm)]
          exact hdata (sepBlockDataFin D k b)
        · intro ℓ _
          rw [assignSet_ne ρ (fun h => sepSelVar_ne_dataVar k ℓ h.symm)]
          exact hdata ℓ

private theorem treeResTree_size_plus_one_le_loc {n : Nat} (t : TreeResTree n) :
    t.size + 1 ≤ 2 * t.leaves := by
  induction t with
  | leaf _ => simp [TreeResTree.size, TreeResTree.leaves]
  | resolve _ _ l r ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves] at *; omega

/-- **Quadratic `TreeRes` Upper Bound for `orderedSepCNF D` (`O(N ^ 2)`):**
For every `D ≥ 4` (`N = 2 ^ D`), `orderedSepCNF D` has a `TreeResProof` of size `≤ 4 * N ^ 2 + 2`. -/
theorem orderedSepCNF_poly_treeRes_refutation {D : Nat} (hD : 4 ≤ D) :
    ∃ t : TreeResProof (orderedSepCNF D), t.tree.size ≤ 4 * (sepN D) ^ 2 + 2 := by
  have h1 : 1 ≤ D := by omega
  let d := sepDPLL D h1 (sepM D) (Nat.le_refl _)
  have hv : d.isValid (orderedSepCNF D) (emptyAssign (sepTotal D)) = true :=
    sepDPLL_valid h1 (sepM D) (Nat.le_refl _) (emptyAssign _) (fun _ h => by omega) (fun _ _ => rfl)
      (fun _ => rfl)
  let t : TreeResProof (orderedSepCNF D) :=
    { tree := dpllToTreeRes d (emptyAssign (sepTotal D))
      valid := (dpllToTreeRes_valid d (emptyAssign _) hv).1
      root_nil := dpllToTreeRes_root_nil hv }
  have hsz : t.tree.size + 1 ≤ 2 * t.tree.leaves := treeResTree_size_plus_one_le_loc t.tree
  have hlv : t.tree.leaves ≤ d.leaves := dpllToTreeRes_leaves_le d (emptyAssign _)
  have hdl : d.leaves ≤ 2 * sepM D * sepN D + 1 := sepDPLL_leaves_le h1 (sepM D) (Nat.le_refl _)
  have hmN : sepM D ≤ sepN D := (sepM_bounds hD).2
  have hmul : sepM D * sepN D ≤ (sepN D) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ hmN
  have hassoc : 2 * sepM D * sepN D = 2 * (sepM D * sepN D) := Nat.mul_assoc 2 _ _
  refine ⟨t, ?_⟩
  omega

/-- Threshold-walking evaluation for an ordered ROBP, stopping at the first sink or node whose
queried variable has `τ`-rank `≥ T`. -/
private def walkToThreshold {n : Nat} (nodes : List (ROBPNode n)) (τ : VarOrder n)
    (T : Nat) (a : Assignment n) : Nat → Nat → Nat
  | i, 0 => i
  | i, f + 1 =>
      match nodes[i]? with
      | some (.branch v iF iT) =>
          if (τ.toFun v).val < T then walkToThreshold nodes τ T a (if a v then iT else iF) f else i
      | _ => i

private theorem walkToThreshold_lt {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (τ : VarOrder n) (T : Nat) (a : Assignment n) :
    ∀ f i, i < nodes.length → walkToThreshold nodes τ T a i f < nodes.length
  | 0, i, hi => hi
  | f + 1, i, hi => by
      dsimp only [walkToThreshold]
      rcases hget : nodes[i]? with _ | nd
      · exact hi
      · cases nd with
        | sink _ => exact hi
        | branch v iF iT =>
            have hloc := robpNodesValid_at hv hget
            dsimp only
            by_cases hlt : (τ.toFun v).val < T
            · simp only [hlt, ↓reduceIte]
              cases a v
              · exact walkToThreshold_lt hv τ T a f iF (by omega)
              · exact walkToThreshold_lt hv τ T a f iT (by omega)
            · simp only [hlt, ↓reduceIte]; exact hi

private theorem walkToThreshold_eval {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (τ : VarOrder n) (T : Nat) (a : Assignment n) :
    ∀ f i, i < nodes.length →
      robpEvalAt nodes a (walkToThreshold nodes τ T a i f) = robpEvalAt nodes a i
  | 0, i, _ => rfl
  | f + 1, i, hi => by
      dsimp only [walkToThreshold]
      rcases hget : nodes[i]? with _ | nd
      · rfl
      · cases nd with
        | sink _ => rfl
        | branch v iF iT =>
            have hloc := robpNodesValid_at hv hget
            dsimp only
            by_cases hlt : (τ.toFun v).val < T
            · simp only [hlt, ↓reduceIte]
              rw [robpEvalAt_branch hv hget]
              cases hav : a v
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact walkToThreshold_eval hv τ T a f iF (by omega)
              · simp only [↓reduceIte]
                exact walkToThreshold_eval hv τ T a f iT (by omega)
            · simp only [hlt, ↓reduceIte]

private theorem walkToThreshold_prefix_eq {n : Nat} (nodes : List (ROBPNode n)) (τ : VarOrder n)
    (T : Nat) {a₁ a₂ : Assignment n}
    (hagree : ∀ u, (τ.toFun u).val < T → a₁ u = a₂ u) :
    ∀ f i, walkToThreshold nodes τ T a₁ i f = walkToThreshold nodes τ T a₂ i f
  | 0, _ => rfl
  | f + 1, i => by
      dsimp only [walkToThreshold]
      rcases hget : nodes[i]? with _ | nd
      · rfl
      · cases nd with
        | sink _ => rfl
        | branch v iF iT =>
            dsimp only
            by_cases hlt : (τ.toFun v).val < T
            · simp only [hlt, ↓reduceIte, hagree v hlt]
              exact walkToThreshold_prefix_eq nodes τ T hagree f _
            · simp only [hlt, ↓reduceIte]

private theorem robpNodesOrdered_at {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {τ : VarOrder n}
    (ho : robpNodesOrdered τ [] nodes = true)
    {i : Nat} {v : Fin n} {iF iT : Nat} (hget : nodes[i]? = some (.branch v iF iT)) :
    (∀ w ∈ robpQueriedAt nodes iF, (τ.toFun v).val < (τ.toFun w).val) ∧
      (∀ w ∈ robpQueriedAt nodes iT, (τ.toFun v).val < (τ.toFun w).val) := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hget
  have hloc := robpNodesValid_at hv hget
  have htake_len : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  have hsplit : nodes = nodes.take i ++ [.branch v iF iT] ++ nodes.drop (i + 1) := by
    have hdrop : nodes.drop i = .branch v iF iT :: nodes.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi]
      have heq : nodes[i] = .branch v iF iT := by
        have h2 := List.getElem?_eq_getElem hi
        rw [h2] at hget
        exact Option.some.inj hget
      rw [heq]
    calc nodes = nodes.take i ++ nodes.drop i := (List.take_append_drop i nodes).symm
      _ = nodes.take i ++ (.branch v iF iT :: nodes.drop (i + 1)) := by rw [hdrop]
      _ = nodes.take i ++ [.branch v iF iT] ++ nodes.drop (i + 1) := by
          simp only [List.append_assoc, List.singleton_append]
  have ho_mid := ho
  rw [hsplit, robpNodesOrdered_append_loc, robpNodesOrdered_append_loc] at ho_mid
  simp only [Bool.and_eq_true, robpNodesOrdered, robpNodeOrdered, Bool.and_true,
    List.all_eq_true, decide_eq_true_eq] at ho_mid
  have hpref : ∀ j < i, (robpQueriedRun [] (nodes.take i)).getD j [] = robpQueriedAt nodes j := by
    intro j hj
    dsimp only [robpQueriedAt]
    have hsp2 : nodes = nodes.take i ++ nodes.drop i := (List.take_append_drop i nodes).symm
    have hlenQ : (robpQueriedRun [] (nodes.take i)).length = i := by
      rw [robpQueriedRun_len_loc, List.length_nil, Nat.zero_add, htake_len]
    have h1 := robpQueriedRun_getD_prefix (nodes.drop i) (robpQueriedRun [] (nodes.take i)) j
      (by rw [hlenQ]; exact hj)
    rw [← robpQueriedRun_append, ← hsp2] at h1
    exact h1.symm
  rw [hpref iF hloc.1, hpref iT hloc.2.1] at ho_mid
  exact ho_mid.1.2

private theorem walkToThreshold_queried_ge {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {τ : VarOrder n}
    (ho : robpNodesOrdered τ [] nodes = true) (T : Nat) (a : Assignment n) :
    ∀ f i, i < nodes.length → i ≤ f →
      ∀ u ∈ robpQueriedAt nodes (walkToThreshold nodes τ T a i f), T ≤ (τ.toFun u).val
  | 0, i, hi, hle => by
      have hi0 : i = 0 := by omega
      subst hi0
      rcases hget : nodes[0]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hloc := robpNodesValid_at hv hget
        cases nd with
        | sink _ =>
            intro u hu
            dsimp only [walkToThreshold] at hu
            rw [hloc.2] at hu; cases hu
        | branch _ _ _ => exfalso; omega
  | f + 1, i, hi, hle => by
      dsimp only [walkToThreshold]
      rcases hget : nodes[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hloc := robpNodesValid_at hv hget
        cases nd with
        | sink _ =>
            intro u hu
            rw [hloc.2] at hu; cases hu
        | branch v iF iT =>
            by_cases hlt : (τ.toFun v).val < T
            · simp only [hlt, ↓reduceIte]
              cases a v
              · exact walkToThreshold_queried_ge hv ho T a f iF (by omega) (by omega)
              · exact walkToThreshold_queried_ge hv ho T a f iT (by omega) (by omega)
            · simp only [hlt, ↓reduceIte]
              have hord := robpNodesOrdered_at hv ho hget
              intro u hu
              rw [hloc.2.2.2.2] at hu
              rcases List.mem_cons.mp hu with rfl | hlr
              · omega
              · rcases List.mem_append.mp hlr with hl | hr
                · have := hord.1 u hl; omega
                · have := hord.2 u hr; omega

private def countLT {N : Nat} (f : Fin N → Nat) (xs : List (Fin N)) (T : Nat) : Nat :=
  (xs.filter (fun x => decide (f x < T))).length

private theorem filter_eq_len_le_one {N : Nat} (f : Fin N → Nat)
    (hf : ∀ a b, f a = f b → a = b) (xs : List (Fin N)) (hnd : xs.Nodup) (T : Nat) :
    (xs.filter (fun x => decide (f x = T))).length ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx_nmem, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [List.filter]
      cases hfx : decide (f x = T)
      · exact ih hxs_nd
      · have hxT : f x = T := of_decide_eq_true hfx
        have hnil : xs.filter (fun y => decide (f y = T)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro y hy hfy
          have hyT : f y = T := of_decide_eq_true (by simpa using hfy)
          exact hx_nmem ((hf y x (hyT.trans hxT.symm)) ▸ hy)
        simp [hnil]

private theorem countLT_succ_le {N : Nat} (f : Fin N → Nat)
    (hf : ∀ a b, f a = f b → a = b) (xs : List (Fin N)) (hnd : xs.Nodup) (T : Nat) :
    countLT f xs (T + 1) ≤ countLT f xs T + 1 := by
  have h1 := filter_eq_len_le_one f hf xs hnd T
  have hsub : ∀ {α : Type} (l : List α) (p q : α → Bool),
      (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
    intro α l p q
    induction l with
    | nil => simp
    | cons a as ih =>
        dsimp only [List.filter]
        cases hp : p a <;> cases hq : q a <;> simp <;> omega
  have hsplit : xs.filter (fun x => decide (f x < T + 1)) =
      xs.filter (fun x => decide (f x < T) || decide (f x = T)) := by
    congr 1; funext x; apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  dsimp only [countLT]
  rw [hsplit]
  have hle := hsub xs (fun x => decide (f x < T)) (fun x => decide (f x = T))
  omega

private theorem exists_countLT_eq {N : Nat} (f : Fin N → Nat)
    (hf : ∀ a b, f a = f b → a = b) (xs : List (Fin N)) (hnd : xs.Nodup)
    (r B : Nat) (hr0 : countLT f xs 0 ≤ r) (hrB : r ≤ countLT f xs B) :
    ∃ T ≤ B, countLT f xs T = r := by
  induction B with
  | zero => exact ⟨0, Nat.le_refl 0, Nat.le_antisymm hr0 hrB⟩
  | succ b ih =>
      by_cases heq : countLT f xs (b + 1) = r
      · exact ⟨b + 1, Nat.le_refl _, heq⟩
      · have hstep := countLT_succ_le f hf xs hnd b
        obtain ⟨T, hTB, hTeq⟩ := ih (by omega)
        exact ⟨T, Nat.le_trans hTB (Nat.le_succ b), hTeq⟩

private theorem idxOf_getElem_nodup {α : Type} [DecidableEq α] :
    ∀ (xs : List α), xs.Nodup → ∀ (j : Nat) (hj : j < xs.length), xs.idxOf xs[j] = j
  | [], _, j, hj => by cases hj
  | x :: xs, hnd, 0, _ => by
      simp [List.idxOf_cons_self]
  | x :: xs, hnd, j + 1, hj => by
      obtain ⟨hx_nmem, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hj' : j < xs.length := by simp only [List.length_cons] at hj; omega
      have hne : x ≠ xs[j]'hj' := fun he => hx_nmem (he ▸ List.getElem_mem hj')
      rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne]
      exact congrArg Nat.succ (idxOf_getElem_nodup xs hxs_nd j hj')

private def mkFoolAssign (D : Nat) (kStar : Fin (sepM D)) (Ldata : List (Fin (sepN D)))
    (s : Nat) (γ : Assignment (sepTotal D)) : Assignment (sepTotal D) := fun u =>
  if h : u.val < sepN D then
    let ℓ : Fin (sepN D) := ⟨u.val, h⟩
    if ℓ ∈ Ldata then bitAt s (Ldata.idxOf ℓ) else γ u
  else
    decide (u.val - sepN D = kStar.val)

/-- **All-Order Exponential Lower Bound for `orderedSepCNF D` (`OrderedRes`):**
For every `D ≥ 4`, **every** variable ordering `π : VarOrder (sepTotal D)`, and every
`OrderedResProof π (orderedSepCNF D)`, `p.size ≥ 2 ^ (sepM D / 2)`. -/
theorem orderedSepCNF_all_order_orderedRes_lb {D : Nat} (hD : 4 ≤ D)
    (π : VarOrder (sepTotal D)) (p : OrderedResProof π (orderedSepCNF D)) :
    2 ^ (sepM D / 2) ≤ p.size := by
  obtain ⟨B, hBsz⟩ := orderedRes_to_orderedSearchROBP p
  let τ : VarOrder (sepTotal D) := π.reverse
  let rankFn : Fin (sepN D) → Nat := fun ℓ => (τ.toFun (sepDataVar D ℓ)).val
  have hrank_inj : ∀ a b : Fin (sepN D), rankFn a = rankFn b → a = b := fun a b hab => by
    have hfin : τ.toFun (sepDataVar D a) = τ.toFun (sepDataVar D b) := Fin.ext hab
    have h1 := congrArg τ.invFun hfin
    rw [τ.left_inv, τ.left_inv] at h1
    exact Fin.ext (by simpa only [sepDataVar] using congrArg Fin.val h1)
  have hr0 : countLT rankFn (List.finRange (sepN D)) 0 ≤ sepM D / 2 := by
    have : countLT rankFn (List.finRange (sepN D)) 0 = 0 := by
      dsimp only [countLT]; simp
    omega
  have hrB : sepM D / 2 ≤ countLT rankFn (List.finRange (sepN D)) (sepTotal D) := by
    have hall : (List.finRange (sepN D)).filter (fun x => decide (rankFn x < sepTotal D)) =
        List.finRange (sepN D) := by
      rw [List.filter_eq_self]
      intro x _
      exact decide_eq_true (τ.toFun (sepDataVar D x)).isLt
    have hcount : countLT rankFn (List.finRange (sepN D)) (sepTotal D) = sepN D := by
      dsimp only [countLT]; rw [hall, List.length_finRange]
    have hm_le := (sepM_bounds hD).2
    omega
  obtain ⟨T, _, hTeq⟩ :=
    exists_countLT_eq rankFn hrank_inj (List.finRange (sepN D)) (List.nodup_finRange _)
      (sepM D / 2) (sepTotal D) hr0 hrB
  let Ldata : List (Fin (sepN D)) :=
    (List.finRange (sepN D)).filter (fun ℓ => decide (rankFn ℓ < T))
  have hLlen : Ldata.length = sepM D / 2 := hTeq
  have hLnd : Ldata.Nodup := (List.nodup_finRange _).filter _
  have hLmem : ∀ ℓ : Fin (sepN D), ℓ ∈ Ldata ↔ (τ.toFun (sepDataVar D ℓ)).val < T := fun ℓ => by
    simp [Ldata, rankFn]
  have hkStar_ex : ∃ k : Fin (sepM D), ∀ b : Fin D, T ≤ (τ.toFun (sepBlockVar D k b)).val := by
    by_contra hnone
    have hpick : ∀ k : Fin (sepM D), ∃ b : Fin D, sepBlockDataFin D k b ∈ Ldata := by
      intro k
      by_contra hnb
      refine hnone ⟨k, fun b => ?_⟩
      by_contra hlt
      exact hnb ⟨b, (hLmem (sepBlockDataFin D k b)).mpr (by rw [sepDataVar_blockDataFin]; omega)⟩
    let witness : Fin (sepM D) → Fin (sepN D) := fun k =>
      match ((List.finRange D).find? (fun b => decide (sepBlockDataFin D k b ∈ Ldata))) with
      | some b => sepBlockDataFin D k b
      | none => sepBlockDataFin D k ⟨0, by omega⟩
    have hw_spec : ∀ k : Fin (sepM D), ∃ b : Fin D, witness k = sepBlockDataFin D k b ∧ witness k ∈ Ldata := by
      intro k
      obtain ⟨b0, hb0⟩ := hpick k
      obtain ⟨b, hbFind, hbPred⟩ :=
        listFind_some_of_mem (List.finRange D) (fun b => decide (sepBlockDataFin D k b ∈ Ldata))
          (List.mem_finRange b0) (decide_eq_true hb0)
      refine ⟨b, ?_, ?_⟩
      · dsimp only [witness]; rw [hbFind]
      · dsimp only [witness]; rw [hbFind]; exact of_decide_eq_true hbPred
    have hw_inj : ∀ k₁ k₂ : Fin (sepM D), witness k₁ = witness k₂ → k₁ = k₂ := by
      intro k₁ k₂ heq
      obtain ⟨b₁, h1, _⟩ := hw_spec k₁
      obtain ⟨b₂, h2, _⟩ := hw_spec k₂
      rw [h1, h2] at heq
      have heq' : sepBlockVar D k₁ b₁ = sepBlockVar D k₂ b₂ := by
        simpa only [← sepDataVar_blockDataFin] using congrArg (sepDataVar D) heq
      exact (sepBlockVar_inj heq').1
    have hnd_w : ((List.finRange (sepM D)).map witness).Nodup :=
      (List.nodup_finRange _).map hw_inj
    have hsub_w : ∀ ℓ ∈ (List.finRange (sepM D)).map witness, ℓ ∈ Ldata := fun ℓ hℓ => by
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hℓ
      obtain ⟨_, _, hm⟩ := hw_spec k
      exact hm
    have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd_w hsub_w
    simp only [List.length_map, List.length_finRange, hLlen] at hle
    have hm4 := (sepM_bounds hD).1
    omega
  obtain ⟨kStar, hkStar⟩ := hkStar_ex
  let r := sepM D / 2
  let qNode : Nat → Nat := fun s =>
    walkToThreshold B.nodes τ T (mkFoolAssign D kStar Ldata s (fun _ => false))
      (B.nodes.length - 1) B.nodes.length
  have hpre_eq : ∀ s γ u, (τ.toFun u).val < T →
      mkFoolAssign D kStar Ldata s γ u = mkFoolAssign D kStar Ldata s (fun _ => false) u := by
    intro s γ u hu
    dsimp only [mkFoolAssign]
    split_ifs with hltN hmem
    · rfl
    · exfalso
      have hℓ : (⟨u.val, hltN⟩ : Fin (sepN D)) ∈ Ldata :=
        (hLmem ⟨u.val, hltN⟩).mpr (by simpa only [sepDataVar] using hu)
      exact hmem hℓ
    · rfl
  have hsuf_eq : ∀ s₁ s₂ γ u, T ≤ (τ.toFun u).val →
      mkFoolAssign D kStar Ldata s₁ γ u = mkFoolAssign D kStar Ldata s₂ γ u := by
    intro s₁ s₂ γ u hu
    dsimp only [mkFoolAssign]
    by_cases hltN : u.val < sepN D
    · simp only [hltN, ↓reduceDIte]
      by_cases hmem : (⟨u.val, hltN⟩ : Fin (sepN D)) ∈ Ldata
      · exfalso
        have hT : (τ.toFun (sepDataVar D ⟨u.val, hltN⟩)).val < T := (hLmem _).mp hmem
        change (τ.toFun u).val < T at hT
        omega
      · simp only [hmem, ↓reduceIte]
    · simp only [hltN, ↓reduceDIte]
  have hroot_lt : B.nodes.length - 1 < B.nodes.length := by
    have := B.one_le_size; change 1 ≤ B.nodes.length at this; omega
  have hq_lt : ∀ s : Fin (2 ^ r), qNode s.val ∈ List.range B.nodes.length := fun s =>
    List.mem_range.mpr (walkToThreshold_lt B.valid τ T _ B.nodes.length _ hroot_lt)
  have hq_inj : ∀ s₁ s₂ : Fin (2 ^ r), qNode s₁.val = qNode s₂.val → s₁ = s₂ := by
    intro s₁ s₂ hqeq
    by_contra hne
    have hval_ne : s₁.val ≠ s₂.val := fun hv => hne (Fin.ext hv)
    have hex_j : ∃ j < r, bitAt s₁.val j ≠ bitAt s₂.val j := by
      by_contra hall
      exact hval_ne (bitAt_lt_two_pow r s₁.val s₂.val s₁.isLt s₂.isLt fun j hj => by
        by_contra hdiff; exact hall ⟨j, hj, hdiff⟩)
    obtain ⟨j, hj, hjdiff⟩ := hex_j
    let ℓ₀ : Fin (sepN D) := Ldata[j]'(by rw [hLlen]; exact hj)
    let γ₀ : Assignment (sepTotal D) := fun u =>
      if h : u.val < sepN D then
        if u.val / D = kStar.val then bitAt ℓ₀.val (u.val % D) else false
      else false
    let a₁ := mkFoolAssign D kStar Ldata s₁.val γ₀
    let a₂ := mkFoolAssign D kStar Ldata s₂.val γ₀
    have hw₁ : walkToThreshold B.nodes τ T a₁ (B.nodes.length - 1) B.nodes.length = qNode s₁.val :=
      walkToThreshold_prefix_eq B.nodes τ T (fun u hu => hpre_eq s₁.val γ₀ u hu) _ _
    have hw₂ : walkToThreshold B.nodes τ T a₂ (B.nodes.length - 1) B.nodes.length = qNode s₂.val :=
      walkToThreshold_prefix_eq B.nodes τ T (fun u hu => hpre_eq s₂.val γ₀ u hu) _ _
    have hqge : ∀ u ∈ robpQueriedAt B.nodes (qNode s₁.val), T ≤ (τ.toFun u).val :=
      walkToThreshold_queried_ge B.valid B.ordered T _ B.nodes.length (B.nodes.length - 1) hroot_lt
        (Nat.sub_le _ 1)
    have hagreeQ : ∀ u ∈ robpQueriedAt B.nodes (qNode s₁.val), a₁ u = a₂ u := fun u hu =>
      hsuf_eq s₁.val s₂.val γ₀ u (hqge u hu)
    have hev₁ : robpEvalAt B.nodes a₁ (B.nodes.length - 1) = robpEvalAt B.nodes a₁ (qNode s₁.val) := by
      rw [← hw₁]; exact (walkToThreshold_eval B.valid τ T a₁ B.nodes.length _ hroot_lt).symm
    have hev₂ : robpEvalAt B.nodes a₂ (B.nodes.length - 1) = robpEvalAt B.nodes a₂ (qNode s₁.val) := by
      rw [hqeq, ← hw₂]; exact (walkToThreshold_eval B.valid τ T a₂ B.nodes.length _ hroot_lt).symm
    have hsameC : robpEvalAt B.nodes a₁ (B.nodes.length - 1) =
        robpEvalAt B.nodes a₂ (B.nodes.length - 1) := by
      rw [hev₁, hev₂]
      exact robpEvalAt_eq_of_agree_on_queried B.valid (qNode s₁.val)
        (walkToThreshold_lt B.valid τ T _ B.nodes.length _ hroot_lt) hagreeQ
    let C := robpEvalAt B.nodes a₁ (B.nodes.length - 1)
    have hCmem : C ∈ orderedSepCNF D := robpEvalAt_mem_cnf B.valid a₁ (B.nodes.length - 1) hroot_lt
    have hCf₁ : Clause.eval C a₁ = false := B.correct a₁
    have hCf₂ : Clause.eval C a₂ = false := by
      dsimp only [C]; rw [hsameC]; exact B.correct a₂
    rcases mem_orderedSepCNF_iff.mp hCmem with hCeq | ⟨k, ℓ, sgn, hCeq⟩
    · rw [hCeq] at hCf₁
      have htrue : Clause.eval (sepSelAllClause D) a₁ = true := by
        refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨sepSelVar D kStar, true⟩, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨kStar, List.mem_finRange kStar, rfl⟩
        · dsimp only [a₁, mkFoolAssign, sepSelVar, Lit.eval]
          simp
      rw [htrue] at hCf₁; cases hCf₁
    · rw [hCeq] at hCf₁ hCf₂
      rcases eq_or_ne k kStar with rfl | hk
      · by_cases hℓ : ℓ = ℓ₀
        · subst hℓ
          have hℓ₀_mem : ℓ₀ ∈ Ldata := List.getElem_mem _
          have ha₁_data : a₁ (sepDataVar D ℓ₀) = bitAt s₁.val j := by
            simp only [a₁, mkFoolAssign, sepDataVar, ℓ₀.isLt, ↓reduceDIte, hℓ₀_mem, ↓reduceIte]
            congr 1; exact idxOf_getElem_nodup Ldata hLnd j (by rw [hLlen]; exact hj)
          have ha₂_data : a₂ (sepDataVar D ℓ₀) = bitAt s₂.val j := by
            simp only [a₂, mkFoolAssign, sepDataVar, ℓ₀.isLt, ↓reduceDIte, hℓ₀_mem, ↓reduceIte]
            congr 1; exact idxOf_getElem_nodup Ldata hLnd j (by rw [hLlen]; exact hj)
          have hlit_mem : ⟨sepDataVar D ℓ₀, sgn⟩ ∈ sepAddrClause D k ℓ₀ sgn := by
            simp [sepAddrClause]
          have hlit₁ : Lit.eval ⟨sepDataVar D ℓ₀, sgn⟩ a₁ = false := by
            by_contra ht
            have hct : Clause.eval (sepAddrClause D k ℓ₀ sgn) a₁ = true :=
              (Clause.eval_eq_true_iff _ _).mpr ⟨⟨sepDataVar D ℓ₀, sgn⟩, hlit_mem,
                Bool.eq_true_of_not_eq_false ht⟩
            rw [hct] at hCf₁; cases hCf₁
          have hlit₂ : Lit.eval ⟨sepDataVar D ℓ₀, sgn⟩ a₂ = false := by
            by_contra ht
            have hct : Clause.eval (sepAddrClause D k ℓ₀ sgn) a₂ = true :=
              (Clause.eval_eq_true_iff _ _).mpr ⟨⟨sepDataVar D ℓ₀, sgn⟩, hlit_mem,
                Bool.eq_true_of_not_eq_false ht⟩
            rw [hct] at hCf₂; cases hCf₂
          simp only [Lit.eval, ha₁_data, ha₂_data, beq_eq_false_iff_ne, ne_eq] at hlit₁ hlit₂
          cases bsgn : sgn <;> cases hb1 : bitAt s₁.val j <;> cases hb2 : bitAt s₂.val j <;>
            simp_all
        · have hℓ_val : ℓ.val ≠ ℓ₀.val := fun hv => hℓ (Fin.ext hv)
          have hex_b : ∃ b : Fin D, bitAt ℓ.val b.val ≠ bitAt ℓ₀.val b.val := by
            by_contra hall
            exact hℓ_val (bitAt_lt_two_pow D ℓ.val ℓ₀.val ℓ.isLt ℓ₀.isLt fun b hb => by
              by_contra hdiff; exact hall ⟨⟨b, hb⟩, hdiff⟩)
          obtain ⟨b, hb⟩ := hex_b
          have ha₁_blk : a₁ (sepBlockVar D k b) = bitAt ℓ₀.val b.val := by
            have hnotL : sepBlockDataFin D k b ∉ Ldata := fun hm => by
              have hT := (hLmem (sepBlockDataFin D k b)).mp hm
              rw [sepDataVar_blockDataFin] at hT
              have hge := hkStar b; omega
            have hltN : (sepBlockVar D k b).val < sepN D := (sepBlockDataFin D k b).isLt
            simp only [a₁, mkFoolAssign, hltN, ↓reduceDIte]
            change (if sepBlockDataFin D k b ∈ Ldata then _ else γ₀ (sepBlockVar D k b)) = _
            simp only [hnotL, ↓reduceIte]
            have hdiv : (k.val * D + b.val) / D = k.val := by
              rw [Nat.mul_comm, Nat.mul_add_div (by omega : 0 < D), Nat.div_eq_of_lt b.isLt, Nat.add_zero]
            have hmod : (k.val * D + b.val) % D = b.val := by
              rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
            dsimp only [γ₀, sepBlockVar]
            have hltN' : k.val * D + b.val < sepN D := hltN
            simp only [hltN', ↓reduceDIte, hdiv, ↓reduceIte, hmod]
          have hmem_b : ⟨sepBlockVar D k b, !(bitAt ℓ.val b.val)⟩ ∈ sepAddrClause D k ℓ sgn := by
            dsimp only [sepAddrClause, sepAddrBitLits]
            exact List.mem_cons_of_mem _ (List.mem_append_left _
              (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩))
          have htrue : Clause.eval (sepAddrClause D k ℓ sgn) a₁ = true := by
            refine (Clause.eval_eq_true_iff _ _).mpr
              ⟨⟨sepBlockVar D k b, !(bitAt ℓ.val b.val)⟩, hmem_b, ?_⟩
            simp only [Lit.eval, ha₁_blk]
            cases hc1 : bitAt ℓ.val b.val <;> cases hc2 : bitAt ℓ₀.val b.val <;> simp_all
          rw [htrue] at hCf₁; cases hCf₁
      · have htrue : Clause.eval (sepAddrClause D k ℓ sgn) a₁ = true := by
          refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨sepSelVar D k, false⟩, by simp [sepAddrClause], ?_⟩
          have hne : k.val ≠ kStar.val := fun hv => hk (Fin.ext hv)
          dsimp only [a₁, mkFoolAssign, sepSelVar, Lit.eval]
          simp [hne]
        rw [htrue] at hCf₁; cases hCf₁
  have hnd_q : ((List.finRange (2 ^ r)).map (fun s : Fin (2 ^ r) => qNode s.val)).Nodup :=
    (List.nodup_finRange _).map hq_inj
  have hsub_q : ∀ x ∈ (List.finRange (2 ^ r)).map (fun s : Fin (2 ^ r) => qNode s.val),
      x ∈ List.range B.nodes.length := fun x hx => by
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
    exact hq_lt s
  have hle := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hnd_q hsub_q
  simp only [List.length_map, List.length_finRange, List.length_range] at hle
  exact Nat.le_trans hle hBsz

/-- **`OrderedRes` Cannot `p`-Simulate `TreeRes` (`OrderedRes ⊈_p TreeRes`):**
Quadratic `TreeRes` refutations of `orderedSepCNF D` defeat every polynomial simulation by
`orderedResSystem`. -/
theorem orderedRes_not_p_simulates_treeRes :
    ¬ PSimulates orderedResSystem treeResSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨D, _, hdom⟩ := exp_dominates_poly 2 (14 * k + 2 * c + 2 + 16)
  have hD4 : 4 ≤ D := by
    by_contra hlt
    have hD3 : D ≤ 3 := by omega
    have hpow3 : 2 ^ D ≤ 8 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) hD3) (by decide)
    have h16 : 16 * (D + 2) ^ 2 ≥ 64 := by
      have : (D + 2) ^ 2 ≥ 4 := by
        rw [Nat.pow_two]
        exact Nat.le_trans (by decide : 4 ≤ 2 * 2) (Nat.mul_le_mul (by omega) (by omega))
      omega
    have h16le : 16 * (D + 2) ^ 2 ≤ (14 * k + 2 * c + 2 + 16) * (D + 2) ^ 2 :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨t, htsz⟩ := orderedSepCNF_poly_treeRes_refutation hD4
  obtain ⟨pAny, hpsz⟩ := hsim t
  have hlb := orderedSepCNF_all_order_orderedRes_lb hD4 pAny.1 pAny.2
  have hcsz := cnfSize_orderedSepCNF_le hD4
  have hm_le : sepM D ≤ sepN D := (sepM_bounds hD4).2
  have hN1 : 1 ≤ sepN D := Nat.one_le_pow _ _ (by decide)
  have hNsq : sepN D ≤ (sepN D) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_self _
  have hts : treeResSystem.size t = t.tree.size := rfl
  have hps : orderedResSystem.size pAny = pAny.2.size := rfl
  have hbase : treeResSystem.size t + cnfSize (orderedSepCNF D) + sepTotal D + 2 ≤
      16 * (sepN D) ^ 2 := by
    have : sepTotal D ≤ 2 * sepN D := by dsimp only [sepTotal]; omega
    omega
  have hsq_pow : (sepN D) ^ 2 = 2 ^ (2 * D) := by
    dsimp only [sepN]; rw [← Nat.pow_mul, Nat.mul_comm]
  have hbase_pow : treeResSystem.size t + cnfSize (orderedSepCNF D) + sepTotal D + 2 ≤
      2 ^ (2 * D + 4) := by
    have h16_4 : 2 ^ 4 = 16 := rfl
    have h16p : 16 * (sepN D) ^ 2 = 2 ^ (2 * D + 4) := by
      rw [hsq_pow, Nat.pow_add, h16_4, Nat.mul_comm]
    omega
  have hc_pow : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hrhs_pow : c * (treeResSystem.size t + cnfSize (orderedSepCNF D) + sepTotal D + 2) ^ k ≤
      2 ^ (c + k * (2 * D + 4)) := by
    have hp1 : (treeResSystem.size t + cnfSize (orderedSepCNF D) + sepTotal D + 2) ^ k ≤
        2 ^ (k * (2 * D + 4)) := by
      calc _ ≤ (2 ^ (2 * D + 4)) ^ k := Nat.pow_le_pow_left hbase_pow k
        _ = 2 ^ ((2 * D + 4) * k) := (Nat.pow_mul 2 _ k).symm
        _ = 2 ^ (k * (2 * D + 4)) := by rw [Nat.mul_comm]
    calc c * _ ≤ 2 ^ c * 2 ^ (k * (2 * D + 4)) := Nat.mul_le_mul hc_pow hp1
      _ = 2 ^ (c + k * (2 * D + 4)) := (Nat.pow_add 2 c _).symm
  have hlin : c + k * (2 * D + 4) + 1 ≤ 7 * k * (D + 2) + c + 1 := by
    have hk2 : k * (2 * D + 4) = k * 2 * (D + 2) := by ring
    have : k * 2 ≤ 7 * k := by omega
    have := Nat.mul_le_mul_right (D + 2) this
    omega
  have hmulD : 2 * D * (c + k * (2 * D + 4) + 1) ≤ (14 * k + 2 * c + 2 + 16) * (D + 2) ^ 2 := by
    have h1 : c + k * (2 * D + 4) + 1 ≤ (7 * k + c + 1) * (D + 2) := by
      have hd1 : 1 ≤ D + 2 := by omega
      calc c + k * (2 * D + 4) + 1 ≤ 7 * k * (D + 2) + c + 1 := hlin
        _ ≤ 7 * k * (D + 2) + (c + 1) * (D + 2) := by
            have := Nat.le_mul_of_pos_right (c + 1) hd1; omega
        _ = (7 * k + c + 1) * (D + 2) := by ring
    have h2 : 2 * D ≤ 2 * (D + 2) := by omega
    calc 2 * D * (c + k * (2 * D + 4) + 1)
        ≤ 2 * (D + 2) * ((7 * k + c + 1) * (D + 2)) := Nat.mul_le_mul h2 h1
      _ = (14 * k + 2 * c + 2) * (D + 2) ^ 2 := by rw [Nat.pow_two]; ring
      _ ≤ (14 * k + 2 * c + 2 + 16) * (D + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  have hlt_exp : c + k * (2 * D + 4) < sepM D / 2 := by
    have hmul_lt : (c + k * (2 * D + 4) + 1) * (2 * D) < 2 ^ D := by
      rw [Nat.mul_comm]; exact Nat.lt_of_le_of_lt hmulD hdom
    have hdiv1 : (c + k * (2 * D + 4) + 1) * 2 ≤ sepM D := by
      refine (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr ?_
      have : (c + k * (2 * D + 4) + 1) * 2 * D = (c + k * (2 * D + 4) + 1) * (2 * D) := by ring
      omega
    have hdiv2 : c + k * (2 * D + 4) + 1 ≤ sepM D / 2 :=
      (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr hdiv1
    omega
  have hpow_lt : 2 ^ (c + k * (2 * D + 4)) < 2 ^ (sepM D / 2) :=
    Nat.pow_lt_pow_right (by decide) hlt_exp
  omega

/-! ## Section 4: Mutual Incomparability and Strict Diamond Below Regular Resolution -/

/-- **Theorem (`TreeRes ⋈_p OrderedRes`, Buresh-Oppenheim–Pitassi 2007):**
Tree-Like Resolution and Ordered Resolution are pairwise `p`-incomparable: neither system
`p`-simulates the other. -/
theorem treeRes_orderedRes_incomparable :
    ¬ PSimulates treeResSystem orderedResSystem ∧
    ¬ PSimulates orderedResSystem treeResSystem :=
  ⟨treeRes_not_p_simulates_orderedRes, orderedRes_not_p_simulates_treeRes⟩

/-- Regular Resolution `p`-simulates Tree-Like Resolution (`TreeRes ≤_p RegularRes`). -/
theorem regularRes_p_simulates_treeRes : PSimulates regularResSystem treeResSystem := by
  refine ⟨2, 1, fun {n cnf} t => ?_⟩
  obtain ⟨π, _, hsz⟩ := treeRes_to_regularRes t
  refine ⟨π, ?_⟩
  rw [Nat.pow_one]
  change π.size ≤ 2 * (t.tree.size + cnfSize cnf + n + 2)
  omega

/-- **Strict Dominance `OrderedRes ⊊_p RegularRes`:**
Regular Resolution `p`-simulates Ordered Resolution (`regularRes_p_simulates_orderedRes`),
while Ordered Resolution cannot `p`-simulate Regular Resolution (via `orderedSepCNF`). -/
theorem orderedRes_strictly_p_dominated_by_regularRes :
    PSimulates regularResSystem orderedResSystem ∧
    ¬ PSimulates orderedResSystem regularResSystem := by
  refine ⟨regularRes_p_simulates_orderedRes, fun h => ?_⟩
  exact orderedRes_not_p_simulates_treeRes (PSimulates.trans h regularRes_p_simulates_treeRes)

/-- **Strict Dominance `TreeRes ⊊_p RegularRes`:**
Regular Resolution `p`-simulates Tree-Like Resolution (`regularRes_p_simulates_treeRes`),
while Tree-Like Resolution cannot `p`-simulate Regular Resolution (via `lnpCNF`). -/
theorem treeRes_strictly_p_dominated_by_regularRes :
    PSimulates regularResSystem treeResSystem ∧
    ¬ PSimulates treeResSystem regularResSystem := by
  refine ⟨regularRes_p_simulates_treeRes, fun h => ?_⟩
  exact treeRes_not_p_simulates_orderedRes (PSimulates.trans h regularRes_p_simulates_orderedRes)

end PNP.OrderedResVsTreeResIncomparability



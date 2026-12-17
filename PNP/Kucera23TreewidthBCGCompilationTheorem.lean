/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Colnet24TopDownDecisionDNNFCore
import PNP.Kucera23BCTAndMVSDNNFCore
import PNP.Kucera23BCTToSDNNFTheorem

/-!
# Kučera (CP 2023) Treewidth-Parameterized BCG Compilation to BCT and SDNNF

This module formalizes Section 5 and Appendix A (`Definition 22`, `Theorems 23` and `24`, and
`Lemmas 26` and `27`) of Petr Kučera, *"Binary Constraint Trees and Structured Decomposability"*
(*29th International Conference on Principles and Practice of Constraint Programming (CP 2023)*,
LIPIcs Vol. 280, Art. 22, pp. 22:1–22:19, `https://doi.org/10.4230/LIPIcs.CP.2023.22`).

## Main Results

1. **Inline Tree-Decomposition Redundancy Contraction (Section 5):**
   - `cspGraph` and `BCGConstraintRepresents` (`Definition 22`).
   - `contractEdgeTD` and `kloks_reduce_treeDecomp`: constructive edge contraction turning any
     `Colnet24.TreeDecomp` into an irredundant decomposition of non-increasing width with at most
     `|V|` nodes, non-empty bags, and non-empty adjacent bag intersections whenever `G[V]` is
     connected.
2. **Dual-Style Tree Binary Encoding (`Lemmas 26–27` and `Theorem 24`):**
   - `bcgToBCT`: computable `(T1)`–`(T2)` BCT encoding on `TD.numNodes + m` variables whose bag
     variables range over local bag solutions (`|dom(v_t)| ≤ d ^ (tw + 1)`).
   - `lemma26_bag_consistency`, `lemma27_bcg_to_bct_correct`, and `theorem24_bcg_to_bct`.
3. **Treewidth-Parameterized SDNNF Compilation (`Theorem 23`):**
   - `mvAndCombineSum`: disjoint binary conjunction of smooth structured `MVNNF` circuits over
     disjoint variable blocks, preserving smoothness, structuredness, constant-freedom, non-empty
     disjunctions, and nodewise satisfiability.
   - `theorem23_connected_bcg_to_sdnnf` and `theorem23_bcg_to_sdnnf`: per-component compilation
     yielding a smooth structured DNNF representing any BCG constraint `(x, P)` (connected or
     disconnected, arbitrary domain bound `d`) with at most `6 * m * d ^ (tw + 1) + 1` nodes and
     at most `6 * m * d ^ (2 * tw + 1)` edges.
-/

set_option autoImplicit false

namespace PNP.Kucera23TreewidthBCGCompilationTheorem

open PNP.DM02KnowledgeCompilationMapCore
open PNP.XCD12SDDCanonicityAndApplyCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.Kucera23BCTAndMVSDNNFCore
open PNP.Kucera23BCTToSDNNFTheorem

/-! ## Section 1: Constraint Graph, `Definition 22`, and Inline Redundancy Contraction -/

private theorem mem_foldr_union_local {α : Type} [DecidableEq α] (L : List (Finset α)) (x : α) :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ L, x ∈ s := by
  induction L with
  | nil => simp
  | cons a r ih =>
    change x ∈ a ∪ r.foldr (· ∪ ·) ∅ ↔ ∃ s ∈ a :: r, x ∈ s
    rw [Finset.mem_union, ih]; simp

/-- The undirected constraint graph of a normalized binary CSP `P`. -/
def cspGraph {m : Nat} (P : BinaryCSP m) : UFiniteGraph m where
  adj := P.adj
  symm := P.adj_symm
  loopless := P.adj_loopless

/-- A BCG constraint `(x, P)` (`Definition 22`) representing relation `R = sol(P)[x]`. -/
def BCGConstraintRepresents {n m : Nat} (orig : Fin n ↪ Fin m) (P : BinaryCSP m)
    (R : (Fin n → Nat) → Prop) : Prop :=
  ∀ τ : Fin n → Nat, R τ ↔ ∃ σ : Fin m → Nat, P.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j

/-- Induced-subgraph solution predicate for `P` restricted to a variable subset `U`. -/
def IsSolutionOn {m : Nat} (P : BinaryCSP m) (U : Finset (Fin m)) (σ : Fin m → Nat) : Prop :=
  (∀ u ∈ U, σ u ∈ P.dom u) ∧
  (∀ u ∈ U, ∀ v ∈ U, P.adj u v = true → P.rel u v (σ u) (σ v) = true)

/-- `IsSolutionOn P Finset.univ σ` coincides with `P.IsSolution σ`. -/
theorem isSolutionOn_univ_iff {m : Nat} (P : BinaryCSP m) (σ : Fin m → Nat) :
    IsSolutionOn P Finset.univ σ ↔ P.IsSolution σ := by
  simp [IsSolutionOn, BinaryCSP.IsSolution]

/-- Irredundant tree decomposition: no adjacent pair of bags is comparable under inclusion. -/
def IsIrredundantTD {m : Nat} {G : UFiniteGraph m} {V : Finset (Fin m)}
    (TD : TreeDecomp G V) : Prop :=
  ∀ t p : Fin TD.numNodes, TD.tree.parent t = some p →
    ¬ (TD.bag t ⊆ TD.bag p) ∧ ¬ (TD.bag p ⊆ TD.bag t)

private def colVal (t0 p0 u : Nat) : Nat := if u = t0 then p0 else if u < t0 then u else u - 1
private def liftVal (t0 k : Nat) : Nat := if k < t0 then k else k + 1

private theorem colVal_lt_pred {N t0 p0 u : Nat} (hp : p0 < t0) (ht : t0 < N) (hu : u < N) :
    colVal t0 p0 u < N - 1 := by unfold colVal; split_ifs <;> omega
private theorem liftVal_lt {N t0 k : Nat} (ht : t0 < N) (hk : k < N - 1) :
    liftVal t0 k < N := by unfold liftVal; split_ifs <;> omega
private theorem liftVal_ne {t0 k : Nat} : liftVal t0 k ≠ t0 := by unfold liftVal; split_ifs <;> omega
private theorem colVal_liftVal {t0 p0 k : Nat} : colVal t0 p0 (liftVal t0 k) = k := by
  unfold colVal liftVal; split_ifs <;> omega
private theorem liftVal_colVal_of_ne {t0 p0 u : Nat} (hne : u ≠ t0) :
    liftVal t0 (colVal t0 p0 u) = u := by unfold liftVal colVal; split_ifs <;> omega
private theorem colVal_strict_lt {t0 p0 a b : Nat} (hp : p0 < t0) (hab : a < b) (hb : b ≠ t0) :
    colVal t0 p0 a < colVal t0 p0 b := by unfold colVal; split_ifs <;> omega
private theorem colVal_eq_p0_iff {t0 p0 u : Nat} (hp : p0 < t0) :
    colVal t0 p0 u = p0 ↔ u = t0 ∨ u = p0 := by unfold colVal; split_ifs <;> omega

/-- Contracts a single redundant tree edge `(t0, p0)` where `bag t0 ⊆ bag p0` or
`bag p0 ⊆ bag t0`, decreasing `numNodes` by `1` without increasing width. -/
def contractEdgeTD {m : Nat} {G : UFiniteGraph m} {V : Finset (Fin m)}
    (TD : TreeDecomp G V) {t0 p0 : Fin TD.numNodes}
    (hp0 : TD.tree.parent t0 = some p0)
    (hred : TD.bag t0 ⊆ TD.bag p0 ∨ TD.bag p0 ⊆ TD.bag t0) :
    { TD' : TreeDecomp G V // TD'.numNodes = TD.numNodes - 1 ∧ TD'.width ≤ TD.width } := by
  have hlt0 : p0.val < t0.val := TD.tree.parent_lt hp0
  have ht0N : t0.val < TD.numNodes := t0.isLt
  have hMpos : 0 < TD.numNodes - 1 := by omega
  let colIdx : Fin TD.numNodes → Fin (TD.numNodes - 1) :=
    fun u => ⟨colVal t0.val p0.val u.val, colVal_lt_pred hlt0 ht0N u.isLt⟩
  let liftIdx : Fin (TD.numNodes - 1) → Fin TD.numNodes :=
    fun k => ⟨liftVal t0.val k.val, liftVal_lt ht0N k.isLt⟩
  have hcol_lift : ∀ k, colIdx (liftIdx k) = k := fun k => Fin.ext colVal_liftVal
  have hlift_ne : ∀ k, liftIdx k ≠ t0 := fun k h => liftVal_ne (congrArg Fin.val h)
  have hlift_col : ∀ u, u ≠ t0 → liftIdx (colIdx u) = u := fun u hu =>
    Fin.ext (liftVal_colVal_of_ne (fun h => hu (Fin.ext h)))
  have hcol_p0_val : (colIdx p0).val = p0.val := by
    change colVal t0.val p0.val p0.val = p0.val; unfold colVal; split_ifs <;> omega
  have hcol_eq_p0 : ∀ u, colIdx u = colIdx p0 ↔ u = t0 ∨ u = p0 := fun u =>
    ⟨fun h => (colVal_eq_p0_iff hlt0).1 ((congrArg Fin.val h).trans hcol_p0_val) |>.imp Fin.ext Fin.ext,
     fun h => h.elim (fun hu => by
       rw [hu]; apply Fin.ext; change colVal t0.val p0.val t0.val = (colIdx p0).val; rw [hcol_p0_val]; simp [colVal])
       (fun hu => by rw [hu])⟩
  have hlift0 : liftIdx ⟨0, hMpos⟩ = ⟨0, TD.tree.pos⟩ := by
    apply Fin.ext; change liftVal t0.val 0 = 0; unfold liftVal; split_ifs <;> omega
  let T' : RootedTree (TD.numNodes - 1) :=
    ⟨hMpos, fun k => (TD.tree.parent (liftIdx k)).map colIdx, by simp [hlift0, TD.tree.root_none], fun k hk => by
      have hlk0 : (liftIdx k).val ≠ 0 := by change liftVal t0.val k.val ≠ 0; unfold liftVal; split_ifs <;> omega
      rcases TD.tree.nonroot_parent (liftIdx k) hlk0 with ⟨q, hq, hqlt⟩
      exact ⟨colIdx q, by simp [hq], by
        simpa [colIdx, liftIdx, colVal_liftVal] using colVal_strict_lt hlt0 hqlt (fun h => hlift_ne k (Fin.ext h))⟩⟩
  have hdesc : ∀ u v : Fin TD.numNodes,
      TD.tree.IsDescendantOf u v → T'.IsDescendantOf (colIdx u) (colIdx v) := by
    intro u v h; induction h with
    | refl _ => exact .refl _
    | @step u₀ q₀ _ hpar _ ih =>
      by_cases hu : u₀ = t0
      · rw [hu] at hpar; rw [hp0] at hpar; cases hpar; rw [hu, (hcol_eq_p0 t0).2 (Or.inl rfl)]; exact ih
      · exact .step (show (TD.tree.parent (liftIdx (colIdx u₀))).map colIdx = some (colIdx q₀) by
          rw [hlift_col u₀ hu, hpar]; rfl) ih
  let newBag : Fin (TD.numNodes - 1) → Finset (Fin m) :=
    fun k => if k = colIdx p0 then TD.bag t0 ∪ TD.bag p0 else TD.bag (liftIdx k)
  have hmem_newBag : ∀ k v, v ∈ newBag k ↔ ∃ u : Fin TD.numNodes, colIdx u = k ∧ v ∈ TD.bag u := by
    intro k v; dsimp only [newBag]; by_cases hk : k = colIdx p0
    · rw [hk]; simp only [↓reduceIte, Finset.mem_union]
      exact ⟨fun h => h.elim (fun h1 => ⟨t0, (hcol_eq_p0 t0).2 (Or.inl rfl), h1⟩) (fun h2 => ⟨p0, rfl, h2⟩),
        fun ⟨u, hu, hvu⟩ => ((hcol_eq_p0 u).1 hu).elim (fun h1 => Or.inl (h1 ▸ hvu)) (fun h2 => Or.inr (h2 ▸ hvu))⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨fun hv => ⟨liftIdx k, hcol_lift k, hv⟩, fun ⟨u, hu, hvu⟩ => by
        rw [← hu, hlift_col u (fun h => hk (hu.symm.trans ((hcol_eq_p0 u).2 (Or.inl h))))]; exact hvu⟩
  let TD' : TreeDecomp G V :=
    ⟨TD.numNodes - 1, T', newBag,
      fun k v hv => by rcases (hmem_newBag k v).1 hv with ⟨u, _, hvu⟩; exact TD.bag_subset u hvu,
      fun v => colIdx (TD.topNode v),
      fun v hv => (hmem_newBag _ v).2 ⟨TD.topNode v, rfl, TD.topNode_mem v hv⟩,
      fun v hv k hvk => by
        rcases (hmem_newBag k v).1 hvk with ⟨u, rfl, hvu⟩; exact hdesc u _ (TD.mem_bag_le_topNode v hv u hvu),
      fun v hv k q hvk hne hpar => by
        change (TD.tree.parent (liftIdx k)).map colIdx = some q at hpar
        cases hpar0 : TD.tree.parent (liftIdx k) with
        | none => rw [hpar0] at hpar; cases hpar
        | some q0 =>
          rw [hpar0] at hpar; simp only [Option.map_some, Option.some.injEq] at hpar; subst hpar
          have hv_lift : v ∈ TD.bag (liftIdx k) := by
            rcases (hmem_newBag k v).1 hvk with ⟨u, hu, hvu⟩
            by_cases hut : u = t0
            · have hlp : liftIdx k = p0 := by
                rw [hu.symm.trans ((hcol_eq_p0 u).2 (Or.inl hut))]
                exact hlift_col p0 (fun h => Nat.ne_of_lt hlt0 (congrArg Fin.val h))
              rw [hlp]
              exact TD.mem_bag_parent v hv t0 p0 (hut ▸ hvu)
                (fun h => hne (hu.symm.trans (congrArg colIdx (hut.trans h)))) hp0
            · rw [← hu, hlift_col u hut]; exact hvu
          exact (hmem_newBag _ v).2 ⟨q0, rfl, TD.mem_bag_parent v hv (liftIdx k) q0 hv_lift
            (fun h => hne ((hcol_lift k).symm.trans (congrArg colIdx h))) hpar0⟩,
      fun u hu v hv hadj => by
        rcases TD.cover_edges u hu v hv hadj with ⟨t, hut, hvt⟩
        exact ⟨colIdx t, (hmem_newBag _ u).2 ⟨t, rfl, hut⟩, (hmem_newBag _ v).2 ⟨t, rfl, hvt⟩⟩⟩
  refine ⟨TD', rfl, Finset.sup_le fun k _ => ?_⟩
  change (newBag k).card ≤ TD.width; dsimp only [newBag]; by_cases hk : k = colIdx p0
  · simp only [hk, ↓reduceIte]
    rcases hred with h | h
    · rw [Finset.union_eq_right.2 h]; exact TD.card_bag_le_width p0
    · rw [Finset.union_eq_left.2 h]; exact TD.card_bag_le_width t0
  · simp only [hk, ↓reduceIte]; exact TD.card_bag_le_width (liftIdx k)

private theorem reachIn_cross_edge {m : Nat} {G : UFiniteGraph m} {V S : Finset (Fin m)}
    {u w : Fin m} (hreach : ReachIn G V u w) (hu : u ∈ S) (hw : w ∉ S) :
    ∃ a ∈ S, ∃ b ∈ V, b ∉ S ∧ G.adj a b = true := by
  induction hreach with
  | refl _ => exact False.elim (hw hu)
  | @step a b _ _ hadj hbc ih =>
    by_cases hb : b ∈ S
    · exact ih hb hw
    · exact ⟨a, hu, b, hbc.mem_left, hb, hadj⟩

/-- **Kloks-style redundancy reduction (Section 5):** Every tree decomposition `TD` of `G[V]`
(`V` non-empty) reduces to an irredundant decomposition `TD*` with `TD*.width ≤ TD.width`,
`TD*.numNodes ≤ V.card`, every bag non-empty, and every tree edge intersecting non-trivially
whenever `G[V]` is connected. -/
theorem kloks_reduce_treeDecomp {m : Nat} {G : UFiniteGraph m} {V : Finset (Fin m)}
    (hV : V.Nonempty) (TD : TreeDecomp G V) :
    ∃ TD' : TreeDecomp G V,
      IsIrredundantTD TD' ∧ TD'.width ≤ TD.width ∧ TD'.numNodes ≤ V.card ∧
      (∀ t : Fin TD'.numNodes, (TD'.bag t).Nonempty) ∧
      (IsConnectedIn G V → ∀ t p : Fin TD'.numNodes, TD'.tree.parent t = some p →
        (TD'.bag t ∩ TD'.bag p).Nonempty) := by
  have hex : ∀ k (T0 : TreeDecomp G V), T0.numNodes = k →
      ∃ TD' : TreeDecomp G V, IsIrredundantTD TD' ∧ TD'.width ≤ T0.width := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro T0 hk
      by_cases hirr : IsIrredundantTD T0
      · exact ⟨T0, hirr, Nat.le_refl _⟩
      · simp only [IsIrredundantTD, not_forall, not_and_or, not_not] at hirr
        rcases hirr with ⟨t0, p0, hp0, hred⟩
        rcases contractEdgeTD T0 hp0 hred with ⟨T1, hN1, hW1⟩
        have hlt : T1.numNodes < k := by have := T0.tree.parent_lt hp0; have := t0.isLt; omega
        rcases ih T1.numNodes hlt T1 rfl with ⟨TD', hirr', hW'⟩
        exact ⟨TD', hirr', le_trans hW' hW1⟩
  rcases hex TD.numNodes TD rfl with ⟨TD', hirr, hW⟩
  have hsurj : ∀ t : Fin TD'.numNodes, ∃ v ∈ V, TD'.topNode v = t := fun t => by
    by_cases h0 : t.val = 0
    · have ht0 : t = TD'.tree.root := Fin.ext h0
      by_cases h1 : TD'.numNodes = 1
      · rcases hV with ⟨v, hv⟩; exact ⟨v, hv, Fin.ext (by have := (TD'.topNode v).isLt; omega)⟩
      · have hgt : 1 < TD'.numNodes := by have := TD'.tree.pos; omega
        let t1 : Fin TD'.numNodes := ⟨1, hgt⟩
        rcases TD'.tree.nonroot_parent t1 (by simp [t1]) with ⟨p1, hp1, hplt⟩
        rw [show p1 = TD'.tree.root from Fin.ext (by change p1.val = 0; have : p1.val < 1 := hplt; omega)] at hp1
        rcases Finset.not_subset.1 (hirr t1 TD'.tree.root hp1).2 with ⟨v, hvroot, _⟩
        have hvV := TD'.bag_subset TD'.tree.root hvroot
        exact ⟨v, hvV, (Fin.ext (Nat.eq_zero_of_le_zero (TD'.mem_bag_le_topNode v hvV _ hvroot).val_le)).trans ht0.symm⟩
    · rcases TD'.tree.nonroot_parent t h0 with ⟨p, hp, _⟩
      rcases Finset.not_subset.1 (hirr t p hp).1 with ⟨v, hvt, hvp⟩
      refine ⟨v, TD'.bag_subset t hvt, ?_⟩
      by_contra hne; exact hvp (TD'.mem_bag_parent v (TD'.bag_subset t hvt) t p hvt (Ne.symm hne) hp)
  have hnumLe : TD'.numNodes ≤ V.card := by
    have hsub : (Finset.univ : Finset (Fin TD'.numNodes)) ⊆ V.image TD'.topNode := fun t _ => by
      rcases hsurj t with ⟨v, hv, rfl⟩; exact Finset.mem_image_of_mem _ hv
    calc TD'.numNodes = (Finset.univ : Finset (Fin TD'.numNodes)).card := by simp
      _ ≤ (V.image TD'.topNode).card := Finset.card_le_card hsub
      _ ≤ V.card := Finset.card_image_le
  have hbagNe : ∀ t : Fin TD'.numNodes, (TD'.bag t).Nonempty := fun t => by
    rcases hsurj t with ⟨v, hv, htv⟩; exact ⟨v, htv ▸ TD'.topNode_mem v hv⟩
  refine ⟨TD', hirr, hW, hnumLe, hbagNe, fun hconn t p hp => ?_⟩
  rcases hbagNe t with ⟨u, hut⟩; rcases Finset.not_subset.1 (hirr t p hp).2 with ⟨w, hwp, hwt⟩
  have hpNot : ¬ TD'.tree.IsDescendantOf p t := fun hd => Nat.not_le_of_gt (TD'.tree.parent_lt hp) hd.val_le
  have hwNotSub : w ∉ TD'.subBag t := fun hwS => by
    rcases (TD'.mem_subBag t w).1 hwS with ⟨s, hst, hws⟩
    exact hwt (TD'.mem_bag_of_in_and_out_subtree hst hws hpNot hwp)
  rcases reachIn_cross_edge (hconn u (TD'.bag_subset t hut) w (TD'.bag_subset p hwp))
      ((TD'.mem_subBag t u).2 ⟨t, .refl t, hut⟩) hwNotSub with ⟨a, haS, b, hbV, hbNot, hadj⟩
  rcases TD'.cover_edges a (TD'.subBag_subset t haS) b hbV hadj with ⟨s, has, hbs⟩
  have hsNot : ¬ TD'.tree.IsDescendantOf s t := fun hst => hbNot ((TD'.mem_subBag t b).2 ⟨s, hst, hbs⟩)
  rcases (TD'.mem_subBag t a).1 haS with ⟨s1, hs1, has1⟩
  exact ⟨a, Finset.mem_inter.2
    ⟨TD'.mem_bag_of_in_and_out_subtree hs1 has1 hsNot has,
     TD'.mem_bag_of_in_and_out_child hp hs1 has1 hsNot has⟩⟩

/-! ## Section 2: Local-Solution Enumeration, `(T1)`–`(T2)` BCT, `Lemmas 26–27`, and `Theorem 24` -/

/-- Canonical duplicate-free variable list for a bag `B : Finset (Fin m)`. -/
def bagVars {m : Nat} (B : Finset (Fin m)) : List (Fin m) := (List.finRange m).filter fun i => decide (i ∈ B)
/-- Membership in `bagVars B` matches membership in `B`. -/
theorem mem_bagVars {m : Nat} (B : Finset (Fin m)) (i : Fin m) : i ∈ bagVars B ↔ i ∈ B := by
  simp [bagVars, List.mem_finRange]
/-- `bagVars B` is duplicate-free. -/
theorem nodup_bagVars {m : Nat} (B : Finset (Fin m)) : (bagVars B).Nodup :=
  List.Nodup.filter _ (List.nodup_finRange m)
/-- Length of `bagVars B` equals `B.card`. -/
theorem length_bagVars {m : Nat} (B : Finset (Fin m)) : (bagVars B).length = B.card := by
  have h1 : (bagVars B).toFinset = B := by ext i; simp [mem_bagVars]
  have h2 := List.toFinset_card_of_nodup (nodup_bagVars B); rw [h1] at h2; exact h2.symm

/-- Computable Cartesian enumeration of all domain-respecting tuples over a variable list `vs`. -/
def enumTupleVals {m : Nat} (P : BinaryCSP m) : List (Fin m) → List (List Nat)
  | [] => [[]]
  | v :: vs => (finsetNatToList (P.dom v)).flatMap fun a => (enumTupleVals P vs).map (a :: ·)
/-- Membership in `enumTupleVals P vs` characterizes domain-respecting tuples (`List.Forall₂`). -/
theorem mem_enumTupleVals_iff {m : Nat} (P : BinaryCSP m) :
    ∀ (vs : List (Fin m)) (xs : List Nat),
      xs ∈ enumTupleVals P vs ↔ List.Forall₂ (fun v a => a ∈ P.dom v) vs xs
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [enumTupleVals]
  | v :: vs, a :: xs => by
    simp only [enumTupleVals, List.mem_flatMap, List.mem_map, List.cons.injEq,
      mem_finsetNatToList, List.forall₂_cons]
    exact ⟨fun ⟨a', ha', xs', hxs', h1, h2⟩ => ⟨h1 ▸ ha', (mem_enumTupleVals_iff P vs xs).1 (h2 ▸ hxs')⟩,
      fun ⟨ha, hxs⟩ => ⟨a, ha, xs, (mem_enumTupleVals_iff P vs xs).2 hxs, rfl, rfl⟩⟩
/-- `enumTupleVals P vs` is duplicate-free. -/
theorem nodup_enumTupleVals {m : Nat} (P : BinaryCSP m) :
    ∀ vs : List (Fin m), (enumTupleVals P vs).Nodup
  | [] => by simp [enumTupleVals]
  | v :: vs => by
    unfold enumTupleVals; rw [List.nodup_flatMap]
    refine ⟨fun _ _ => (nodup_enumTupleVals P vs).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    exact (nodup_finsetNatToList (P.dom v)).imp fun hne xs h1 h2 => by
      rcases List.mem_map.1 h1 with ⟨_, _, rfl⟩; rcases List.mem_map.1 h2 with ⟨_, _, h⟩
      exact hne (List.cons.inj h).1.symm
/-- Length bound `|(enumTupleVals P vs)| ≤ d ^ vs.length` when all domains have size at most `d`. -/
theorem length_enumTupleVals_le {m d : Nat} {P : BinaryCSP m} (hd : P.DomBounded d) :
    ∀ vs : List (Fin m), (enumTupleVals P vs).length ≤ d ^ vs.length
  | [] => by simp [enumTupleVals]
  | v :: vs => by
    have hmap : ∀ l : List Nat,
        (l.flatMap fun a => (enumTupleVals P vs).map (a :: ·)).length =
          l.length * (enumTupleVals P vs).length := fun l => by
      induction l with
      | nil => simp
      | cons _ _ ih => simp [List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm]
    simp only [enumTupleVals, hmap, length_finsetNatToList, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hd v) (length_enumTupleVals_le hd vs)
/-- Any total assignment `σ` matching domains on `vs` produces `vs.map σ ∈ enumTupleVals P vs`. -/
theorem map_mem_enumTupleVals {m : Nat} (P : BinaryCSP m) (vs : List (Fin m)) (σ : Fin m → Nat)
    (hdom : ∀ v ∈ vs, σ v ∈ P.dom v) : vs.map σ ∈ enumTupleVals P vs := by
  rw [mem_enumTupleVals_iff]; induction vs with
  | nil => simp
  | cons v _ ih =>
    exact List.Forall₂.cons (hdom v (List.mem_cons_self ..)) (ih fun u hu => hdom u (List.mem_cons_of_mem _ hu))
/-- Looks up variable `v` inside a value tuple `xs` aligned with variable list `vs`. -/
def tupleLookup {m : Nat} : List (Fin m) → List Nat → Fin m → Nat
  | u :: us, a :: as, v => if v = u then a else tupleLookup us as v
  | _, _, _ => 0
/-- Looking up `v ∈ vs` in `vs.map σ` recovers `σ v`. -/
theorem tupleLookup_map {m : Nat} (vs : List (Fin m)) (σ : Fin m → Nat) {v : Fin m}
    (hv : v ∈ vs) : tupleLookup vs (vs.map σ) v = σ v := by
  induction vs with
  | nil => cases hv
  | cons u _ ih =>
    simp only [List.map_cons, tupleLookup]; by_cases hvu : v = u
    · subst hvu; simp
    · simp only [hvu, ↓reduceIte]; exact ih ((List.mem_cons.1 hv).resolve_left hvu)
/-- Two tuples of the same length agreeing on all `tupleLookup` queries over a `Nodup` list `vs`
are identical. -/
theorem tupleLookup_ext {m : Nat} :
    ∀ {vs : List (Fin m)} {xs ys : List Nat},
      vs.Nodup → xs.length = vs.length → ys.length = vs.length →
      (∀ v ∈ vs, tupleLookup vs xs v = tupleLookup vs ys v) → xs = ys
  | [], [], [], _, _, _, _ => rfl
  | u :: us, a :: as, b :: bs, hnd, hxs, hys, hag => by
    rw [List.nodup_cons] at hnd
    have hab : a = b := by simpa [tupleLookup] using hag u (List.mem_cons_self ..)
    have htail : as = bs := tupleLookup_ext hnd.2 (by simpa using hxs) (by simpa using hys) fun v hv => by
      have hne : v ≠ u := fun heq => hnd.1 (heq ▸ hv)
      simpa [tupleLookup, hne] using hag v (List.mem_cons_of_mem _ hv)
    rw [hab, htail]
/-- Domain membership of `tupleLookup` on any tuple in `enumTupleVals P vs`. -/
theorem tupleLookup_mem_dom {m : Nat} {P : BinaryCSP m} :
    ∀ {vs : List (Fin m)} {xs : List Nat},
      List.Forall₂ (fun v a => a ∈ P.dom v) vs xs → ∀ v ∈ vs, tupleLookup vs xs v ∈ P.dom v
  | [], [], _, _, hv => by cases hv
  | u :: us, a :: as, hfa, v, hv => by
    cases hfa with
    | cons ha hrest =>
      simp only [tupleLookup]; by_cases hvu : v = u
      · subst hvu; simpa using ha
      · simp only [hvu, ↓reduceIte]; exact tupleLookup_mem_dom hrest v ((List.mem_cons.1 hv).resolve_left hvu)

/-- Checks whether value tuple `xs` satisfies every binary constraint of `P` inside `vs`. -/
def isLocalSol {m : Nat} (P : BinaryCSP m) (vs : List (Fin m)) (xs : List Nat) : Bool :=
  vs.all fun u => vs.all fun v => !P.adj u v || P.rel u v (tupleLookup vs xs u) (tupleLookup vs xs v)
/-- Ordered duplicate-free list of local solutions `sol(χ(t), C_t)` for bag `B`. -/
def localSols {m : Nat} (P : BinaryCSP m) (B : Finset (Fin m)) : List (List Nat) :=
  (enumTupleVals P (bagVars B)).filter (isLocalSol P (bagVars B))
/-- `localSols P B` is duplicate-free. -/
theorem nodup_localSols {m : Nat} (P : BinaryCSP m) (B : Finset (Fin m)) : (localSols P B).Nodup :=
  List.Nodup.filter _ (nodup_enumTupleVals P (bagVars B))
/-- Length of `localSols P B` is bounded by `d ^ B.card`. -/
theorem length_localSols_le {m d : Nat} {P : BinaryCSP m} (hd : P.DomBounded d)
    (B : Finset (Fin m)) : (localSols P B).length ≤ d ^ B.card :=
  le_trans (List.length_filter_le _ _) (by rw [← length_bagVars B]; exact length_enumTupleVals_le hd (bagVars B))
/-- Value assigned to variable `w` by the `idx`-th local solution of bag `B`. -/
def bagVal {m : Nat} (P : BinaryCSP m) (B : Finset (Fin m)) (idx : Nat) (w : Fin m) : Nat :=
  tupleLookup (bagVars B) ((localSols P B).getD idx []) w
/-- Every `idx < (localSols P B).length` yields a valid local assignment on `B`. -/
theorem bagVal_local_spec {m : Nat} (P : BinaryCSP m) (B : Finset (Fin m)) {idx : Nat}
    (hidx : idx < (localSols P B).length) :
    (∀ w ∈ B, bagVal P B idx w ∈ P.dom w) ∧
    (∀ u ∈ B, ∀ v ∈ B, P.adj u v = true → P.rel u v (bagVal P B idx u) (bagVal P B idx v) = true) := by
  have hget : (localSols P B).getD idx [] = (localSols P B)[idx]'hidx := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  have hmem := List.mem_filter.1 (List.getElem_mem hidx)
  have hfa := (mem_enumTupleVals_iff P (bagVars B) _).1 hmem.1
  refine ⟨fun w hw => by unfold bagVal; rw [hget]; exact tupleLookup_mem_dom hfa w ((mem_bagVars B w).2 hw),
    fun u hu v hv hadj => ?_⟩
  have hall := hmem.2
  simp only [isLocalSol, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hall
  unfold bagVal; rw [hget]
  rcases hall u ((mem_bagVars B u).2 hu) v ((mem_bagVars B v).2 hv) with hna | hr
  · rw [hadj] at hna; cases hna
  · exact hr
/-- Any solution `σ` of `P` on `B` maps to a canonical index in `localSols P B`. -/
theorem exists_localSol_idx {m : Nat} (P : BinaryCSP m) (B : Finset (Fin m)) {σ : Fin m → Nat}
    (hsol : IsSolutionOn P B σ) :
    ∃ idx < (localSols P B).length, ∀ w ∈ B, bagVal P B idx w = σ w := by
  have hmemE := map_mem_enumTupleVals P (bagVars B) σ fun w hw => hsol.1 w ((mem_bagVars B w).1 hw)
  have hloc : isLocalSol P (bagVars B) ((bagVars B).map σ) = true := by
    simp only [isLocalSol, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']; intro u hu v hv
    by_cases hadj : P.adj u v = true
    · right; rw [tupleLookup_map (bagVars B) σ hu, tupleLookup_map (bagVars B) σ hv]
      exact hsol.2 u ((mem_bagVars B u).1 hu) v ((mem_bagVars B v).1 hv) hadj
    · left; exact Bool.eq_false_iff.2 hadj
  let idx := (localSols P B).idxOf ((bagVars B).map σ)
  have hlt : idx < (localSols P B).length := List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨hmemE, hloc⟩)
  refine ⟨idx, hlt, fun w hw => ?_⟩
  have hget : (localSols P B).getD idx [] = (bagVars B).map σ := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, idx, List.getElem_idxOf]
  unfold bagVal; rw [hget]; exact tupleLookup_map (bagVars B) σ ((mem_bagVars B w).2 hw)

/-- Preorder constraint tree for the `(T1)`–`(T2)` BCT encoding on `TD.numNodes + m` variables:
indices `0 .. TD.numNodes - 1` are bag variables `v_t` (inheriting `TD.tree`), and indices
`TD.numNodes .. TD.numNodes + m - 1` are leaf variables `z_i` attached to `TD.topNode i`. -/
def bcgConstraintTree {m : Nat} {P : BinaryCSP m}
    (TD : TreeDecomp (cspGraph P) Finset.univ) : ConstraintTree (TD.numNodes + m) where
  pos := Nat.add_pos_left TD.tree.pos m
  parent k :=
    if h : k.val < TD.numNodes then
      (TD.tree.parent ⟨k.val, h⟩).map fun p => ⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩
    else
      let i : Fin m := ⟨k.val - TD.numNodes, by omega⟩
      some ⟨(TD.topNode i).val, Nat.lt_of_lt_of_le (TD.topNode i).isLt (Nat.le_add_right _ _)⟩
  root_none := by simp only [TD.tree.pos, ↓reduceDIte]; exact congrArg (Option.map _) TD.tree.root_none
  nonroot_parent k hk := by
    by_cases h : k.val < TD.numNodes
    · simp only [h, ↓reduceDIte]
      rcases TD.tree.nonroot_parent ⟨k.val, h⟩ hk with ⟨p, hp, hlt⟩
      exact ⟨⟨p.val, Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right _ _)⟩, by simp [hp], hlt⟩
    · simp only [h, ↓reduceDIte]
      let i : Fin m := ⟨k.val - TD.numNodes, by omega⟩
      exact ⟨⟨(TD.topNode i).val, Nat.lt_of_lt_of_le (TD.topNode i).isLt (Nat.le_add_right _ _)⟩,
        rfl, Nat.lt_of_lt_of_le (TD.topNode i).isLt (Nat.le_of_not_lt h)⟩

/-- Embedding of original CSP variables `z_i` into `bcgToBCT` (`i ↦ TD.numNodes + i`). -/
def bcgVarEmbed {m : Nat} {P : BinaryCSP m} (TD : TreeDecomp (cspGraph P) Finset.univ) :
    Fin m ↪ Fin (TD.numNodes + m) where
  toFun i := ⟨TD.numNodes + i.val, by omega⟩
  inj' i j h := Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)

/-- Embedding of tree-decomposition bag nodes `v_t` into `bcgToBCT` (`t ↦ t`). -/
def bcgBagEmbed {m : Nat} {P : BinaryCSP m} (TD : TreeDecomp (cspGraph P) Finset.univ) :
    Fin TD.numNodes ↪ Fin (TD.numNodes + m) where
  toFun t := ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_add_right _ _)⟩
  inj' t s h := Fin.ext (by simpa using congrArg Fin.val h)

/-- Value projection of `bcgVarEmbed`. -/
@[simp] theorem bcgVarEmbed_val {m : Nat} {P : BinaryCSP m}
    (TD : TreeDecomp (cspGraph P) Finset.univ) (i : Fin m) :
    (bcgVarEmbed TD i).val = TD.numNodes + i.val := rfl

/-- Value projection of `bcgBagEmbed`. -/
@[simp] theorem bcgBagEmbed_val {m : Nat} {P : BinaryCSP m}
    (TD : TreeDecomp (cspGraph P) Finset.univ) (t : Fin TD.numNodes) :
    (bcgBagEmbed TD t).val = t.val := rfl

/-- Symmetric `(T1)`–`(T2)` binary constraint relation for `bcgToBCT`. -/
def bcgRel {m : Nat} (P : BinaryCSP m) (TD : TreeDecomp (cspGraph P) Finset.univ)
    (u v : Fin (TD.numNodes + m)) (a b : Nat) : Bool :=
  if hu : u.val < TD.numNodes then
    if hv : v.val < TD.numNodes then
      (List.finRange m).all fun w =>
        !(decide (w ∈ TD.bag ⟨u.val, hu⟩) && decide (w ∈ TD.bag ⟨v.val, hv⟩)) ||
        (bagVal P (TD.bag ⟨u.val, hu⟩) a w == bagVal P (TD.bag ⟨v.val, hv⟩) b w)
    else bagVal P (TD.bag ⟨u.val, hu⟩) a ⟨v.val - TD.numNodes, by omega⟩ == b
  else
    if hv : v.val < TD.numNodes then
      a == bagVal P (TD.bag ⟨v.val, hv⟩) b ⟨u.val - TD.numNodes, by omega⟩
    else false

/-- Symmetry of `bcgRel`. -/
theorem bcgRel_symm {m : Nat} (P : BinaryCSP m) (TD : TreeDecomp (cspGraph P) Finset.univ)
    (u v : Fin (TD.numNodes + m)) (a b : Nat) : bcgRel P TD u v a b = bcgRel P TD v u b a := by
  unfold bcgRel; by_cases hu : u.val < TD.numNodes <;> by_cases hv : v.val < TD.numNodes
  · simp only [hu, hv, ↓reduceDIte]; apply Bool.eq_iff_iff.2
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, beq_iff_eq]
    constructor <;> intro h w hw <;> rcases h w hw with (h1 | h2) | h3
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h2)
    · exact Or.inr h3.symm
    · exact Or.inl (Or.inr h1)
    · exact Or.inl (Or.inl h2)
    · exact Or.inr h3.symm
  · simp only [hu, hv, ↓reduceDIte]; apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]; exact eq_comm
  · simp only [hu, hv, ↓reduceDIte]; apply Bool.eq_iff_iff.2; simp only [beq_iff_eq]; exact eq_comm
  · simp only [hu, hv, ↓reduceDIte]
/-- Computable `(T1)`–`(T2)` dual-style BCT encoding of a binary CSP `P` from a tree decomposition
`TD` (Section 5 of Kučera 2023). -/
def bcgToBCT {m : Nat} (P : BinaryCSP m) (TD : TreeDecomp (cspGraph P) Finset.univ) :
    BCT (TD.numNodes + m) where
  csp :=
    ⟨fun k => if h : k.val < TD.numNodes then Finset.range (localSols P (TD.bag ⟨k.val, h⟩)).length
              else P.dom ⟨k.val - TD.numNodes, by omega⟩,
     fun u v => decide ((bcgConstraintTree TD).parent u = some v ∨ (bcgConstraintTree TD).parent v = some u),
     fun _ _ => by apply Bool.eq_iff_iff.2; simp only [decide_eq_true_eq]; exact Or.comm,
     fun u => by rw [Bool.eq_false_iff]; intro h; rw [decide_eq_true_eq, or_self] at h
                 exact Nat.lt_irrefl u.val ((bcgConstraintTree TD).parent_lt h),
     bcgRel P TD, fun u v a b _ => bcgRel_symm P TD u v a b⟩
  tree := bcgConstraintTree TD
  adj_eq_tree := fun _ _ => by simp

/-- **Lemma 26 (`Kučera 2023`, Appendix A):** For every solution `σ'` of `bcgToBCT P TD`, every
original variable `i` and every bag `t` containing `i`, the local tuple `σ'(v_t)` assigns `i` the
exact value `σ'(z_i)`. -/
theorem lemma26_bag_consistency {m : Nat} {P : BinaryCSP m}
    {TD : TreeDecomp (cspGraph P) Finset.univ} {σ' : Fin (TD.numNodes + m) → Nat}
    (hsol : (bcgToBCT P TD).csp.IsSolution σ') (i : Fin m) :
    ∀ t : Fin TD.numNodes, i ∈ TD.bag t →
      bagVal P (TD.bag t) (σ' (bcgBagEmbed TD t)) i = σ' (bcgVarEmbed TD i) := by
  have hbase : bagVal P (TD.bag (TD.topNode i)) (σ' (bcgBagEmbed TD (TD.topNode i))) i =
      σ' (bcgVarEmbed TD i) := by
    have hpar : (bcgToBCT P TD).tree.parent (bcgVarEmbed TD i) =
        some (bcgBagEmbed TD (TD.topNode i)) := by
      dsimp only [bcgToBCT, bcgConstraintTree]
      have hnot : ¬ ((bcgVarEmbed TD i).val < TD.numNodes) := by simp
      have hiEq : (⟨(bcgVarEmbed TD i).val - TD.numNodes, by simp⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [hnot, ↓reduceDIte, hiEq]; rfl
    have hrel := hsol.2 _ _ (((bcgToBCT P TD).adj_eq_tree _ _).2 (Or.inr hpar))
    change bcgRel P TD (bcgBagEmbed TD (TD.topNode i)) (bcgVarEmbed TD i) _ _ = true at hrel
    unfold bcgRel at hrel
    have h1 : (bcgBagEmbed TD (TD.topNode i)).val < TD.numNodes := (TD.topNode i).isLt
    have h2 : ¬ ((bcgVarEmbed TD i).val < TD.numNodes) := by simp
    have hiEq : (⟨(bcgVarEmbed TD i).val - TD.numNodes, by simp⟩ : Fin m) = i := Fin.ext (by simp)
    simp only [h1, h2, ↓reduceDIte, beq_iff_eq, hiEq] at hrel; exact hrel
  have hind : ∀ t s : Fin TD.numNodes, TD.tree.IsDescendantOf t s → s = TD.topNode i →
      i ∈ TD.bag t →
      bagVal P (TD.bag t) (σ' (bcgBagEmbed TD t)) i = σ' (bcgVarEmbed TD i) := by
    intro t s hdesc
    induction hdesc with
    | refl _ => intro htop _; subst htop; exact hbase
    | @step u p _ hp _ ih =>
      intro htop hui
      by_cases hut : u = TD.topNode i
      · subst hut; exact hbase
      · have hpi : i ∈ TD.bag p := TD.mem_bag_parent i (Finset.mem_univ i) u p hui hut hp
        have hpar : (bcgToBCT P TD).tree.parent (bcgBagEmbed TD u) = some (bcgBagEmbed TD p) := by
          dsimp only [bcgToBCT, bcgConstraintTree]
          have huLt : (bcgBagEmbed TD u).val < TD.numNodes := u.isLt
          have huEq : (⟨(bcgBagEmbed TD u).val, huLt⟩ : Fin TD.numNodes) = u := Fin.ext rfl
          simp only [huLt, ↓reduceDIte, huEq, hp, Option.map_some]; rfl
        have hrel := hsol.2 _ _ (((bcgToBCT P TD).adj_eq_tree _ _).2 (Or.inl hpar))
        change bcgRel P TD (bcgBagEmbed TD u) (bcgBagEmbed TD p) _ _ = true at hrel
        unfold bcgRel at hrel
        have huLt : (bcgBagEmbed TD u).val < TD.numNodes := u.isLt
        have hpLt : (bcgBagEmbed TD p).val < TD.numNodes := p.isLt
        have huEq : (⟨(bcgBagEmbed TD u).val, huLt⟩ : Fin TD.numNodes) = u := Fin.ext rfl
        have hpEq : (⟨(bcgBagEmbed TD p).val, hpLt⟩ : Fin TD.numNodes) = p := Fin.ext rfl
        simp only [huLt, hpLt, ↓reduceDIte, huEq, hpEq, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq] at hrel
        rcases hrel i (List.mem_finRange i) with (hnu | hnp) | heq
        · exact False.elim (hnu hui)
        · exact False.elim (hnp hpi)
        · exact heq.trans (ih htop hpi)
  intro t hit
  exact hind t (TD.topNode i) (TD.mem_bag_le_topNode i (Finset.mem_univ i) t hit) rfl hit

/-- **Lemma 27 (`Kučera 2023`, Appendix A):** `sol(bcgToBCT P TD)[z] = sol(P)`. -/
theorem lemma27_bcg_to_bct_correct {m : Nat} (P : BinaryCSP m)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (σ : Fin m → Nat) :
    P.IsSolution σ ↔
      ∃ σ' : Fin (TD.numNodes + m) → Nat,
        (bcgToBCT P TD).csp.IsSolution σ' ∧ ∀ i : Fin m, σ' (bcgVarEmbed TD i) = σ i := by
  constructor
  · intro hsol
    choose idx hidxLt hidxVal using fun t : Fin TD.numNodes =>
      exists_localSol_idx P (TD.bag t) ⟨fun w _ => hsol.1 w, fun u _ v _ h => hsol.2 u v h⟩
    let σ' : Fin (TD.numNodes + m) → Nat := fun k =>
      if h : k.val < TD.numNodes then idx ⟨k.val, h⟩ else σ ⟨k.val - TD.numNodes, by omega⟩
    have hσ'var : ∀ i : Fin m, σ' (bcgVarEmbed TD i) = σ i := fun i => by
      have hnot : ¬ ((bcgVarEmbed TD i).val < TD.numNodes) := by simp
      have hsub : (⟨(bcgVarEmbed TD i).val - TD.numNodes, by simp⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [σ', hnot, ↓reduceDIte, hsub]
    have hT2 : ∀ (u v : Fin (TD.numNodes + m)) (hu : u.val < TD.numNodes) (hv : ¬ v.val < TD.numNodes),
        (bcgToBCT P TD).csp.adj u v = true →
        bagVal P (TD.bag ⟨u.val, hu⟩) (σ' u) ⟨v.val - TD.numNodes, by omega⟩ = σ' v := by
      intro u v hu hv hadj
      let i : Fin m := ⟨v.val - TD.numNodes, by omega⟩
      have hvEq : v = bcgVarEmbed TD i := Fin.ext (by simp [i]; omega)
      have hiu : i ∈ TD.bag ⟨u.val, hu⟩ := by
        rcases ((bcgToBCT P TD).adj_eq_tree u v).1 hadj with hpu | hpv
        · have := (bcgToBCT P TD).tree.parent_lt hpu; omega
        · rw [hvEq] at hpv; dsimp only [bcgToBCT, bcgConstraintTree] at hpv
          have hnot : ¬ ((bcgVarEmbed TD i).val < TD.numNodes) := by simp
          have hsub : (⟨(bcgVarEmbed TD i).val - TD.numNodes, by simp⟩ : Fin m) = i := Fin.ext (by simp)
          simp only [hnot, ↓reduceDIte, hsub, Option.some.injEq] at hpv
          have huTop : (⟨u.val, hu⟩ : Fin TD.numNodes) = TD.topNode i :=
            Fin.ext (by simpa using (congrArg Fin.val hpv).symm)
          rw [huTop]; exact TD.topNode_mem i (Finset.mem_univ i)
      have hsu : σ' u = idx ⟨u.val, hu⟩ := by simp [σ', hu]
      have hsv : σ' v = σ i := by rw [hvEq]; exact hσ'var i
      rw [hsu, hsv]; exact hidxVal ⟨u.val, hu⟩ i hiu
    refine ⟨σ', ⟨fun k => ?_, fun u v hadj => ?_⟩, hσ'var⟩
    · dsimp only [bcgToBCT]
      by_cases h : k.val < TD.numNodes
      · simp only [σ', h, ↓reduceDIte, Finset.mem_range]; exact hidxLt ⟨k.val, h⟩
      · simp only [σ', h, ↓reduceDIte]; exact hsol.1 _
    · change bcgRel P TD u v (σ' u) (σ' v) = true; unfold bcgRel
      by_cases hu : u.val < TD.numNodes <;> by_cases hv : v.val < TD.numNodes
      · simp only [hu, hv, ↓reduceDIte, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq]
        intro w _
        by_cases hwu : w ∈ TD.bag ⟨u.val, hu⟩
        · by_cases hwv : w ∈ TD.bag ⟨v.val, hv⟩
          · right; simp only [σ', hu, hv, ↓reduceDIte]; rw [hidxVal _ w hwu, hidxVal _ w hwv]
          · exact Or.inl (Or.inr hwv)
        · exact Or.inl (Or.inl hwu)
      · simp only [hu, hv, ↓reduceDIte, beq_iff_eq]; exact hT2 u v hu hv hadj
      · simp only [hu, hv, ↓reduceDIte, beq_iff_eq]
        exact (hT2 v u hv hu (by rw [(bcgToBCT P TD).csp.adj_symm]; exact hadj)).symm
      · exfalso; rcases ((bcgToBCT P TD).adj_eq_tree u v).1 hadj with hpu | hpv
        · dsimp only [bcgToBCT, bcgConstraintTree] at hpu; simp only [hu, ↓reduceDIte, Option.some.injEq] at hpu
          exact hv ((congrArg Fin.val hpu) ▸ (TD.topNode _).isLt)
        · dsimp only [bcgToBCT, bcgConstraintTree] at hpv; simp only [hv, ↓reduceDIte, Option.some.injEq] at hpv
          exact hu ((congrArg Fin.val hpv) ▸ (TD.topNode _).isLt)
  · rintro ⟨σ', hsol', hproj⟩
    refine ⟨fun i => ?_, fun u v hadj => ?_⟩
    · have hdom := hsol'.1 (bcgVarEmbed TD i); dsimp only [bcgToBCT] at hdom
      have hnot : ¬ ((bcgVarEmbed TD i).val < TD.numNodes) := by simp
      have hsub : (⟨(bcgVarEmbed TD i).val - TD.numNodes, by simp⟩ : Fin m) = i := Fin.ext (by simp)
      simp only [hnot, ↓reduceDIte, hsub] at hdom; rw [← hproj i]; exact hdom
    · rcases TD.cover_edges u (Finset.mem_univ u) v (Finset.mem_univ v) hadj with ⟨t, hut, hvt⟩
      have hdomT := hsol'.1 (bcgBagEmbed TD t); dsimp only [bcgToBCT] at hdomT
      have htLt : (bcgBagEmbed TD t).val < TD.numNodes := t.isLt
      have htEq : (⟨(bcgBagEmbed TD t).val, htLt⟩ : Fin TD.numNodes) = t := Fin.ext rfl
      simp only [htLt, ↓reduceDIte, htEq, Finset.mem_range] at hdomT
      have hloc := (bagVal_local_spec P (TD.bag t) hdomT).2 u hut v hvt hadj
      rw [lemma26_bag_consistency hsol' u t hut, lemma26_bag_consistency hsol' v t hvt,
        hproj u, hproj v] at hloc
      exact hloc

/-- Helper: `d ^ a ≤ d ^ b` whenever `1 ≤ a ≤ b`, for all `d : Nat` (including `d = 0`). -/
theorem pow_le_pow_of_pos_exp {d a b : Nat} (ha : 1 ≤ a) (hab : a ≤ b) : d ^ a ≤ d ^ b := by
  by_cases hd : d = 0
  · subst hd; rw [zero_pow (by omega), zero_pow (by omega)]
  · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hd) hab

/-- Domain-size bound `d ^ (tw + 1)` for `bcgToBCT P TD` when all bags are non-empty and
`TD.width ≤ tw + 1`. -/
theorem bcgToBCT_domBounded {m d tw : Nat} {P : BinaryCSP m} (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1)
    (hne : ∀ t : Fin TD.numNodes, (TD.bag t).Nonempty) :
    (bcgToBCT P TD).csp.DomBounded (d ^ (tw + 1)) := by
  intro k; dsimp only [bcgToBCT]
  by_cases h : k.val < TD.numNodes
  · simp only [h, ↓reduceDIte, Finset.card_range]
    let t : Fin TD.numNodes := ⟨k.val, h⟩
    exact le_trans (length_localSols_le hd (TD.bag t))
      (pow_le_pow_of_pos_exp (Finset.card_pos.2 (hne t)) (le_trans (TD.card_bag_le_width t) htw))
  · simp only [h, ↓reduceDIte]
    have hpow := pow_le_pow_of_pos_exp (d := d) (Nat.le_refl 1) (by omega : 1 ≤ tw + 1)
    exact le_trans (hd _) (by simpa [pow_one] using hpow)

/-- Sharp `(T1)`–`(T2)` edge-relation size bound: every tree edge `(p, c)` of `bcgToBCT P TD` has
`edgeRelCard p c ≤ d ^ (2 * tw + 1)` whenever adjacent bags intersect non-trivially and
`TD.width ≤ tw + 1`. -/
theorem bcgToBCT_edgeRelCard_le {m d tw : Nat} {P : BinaryCSP m} (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1)
    (hne : ∀ t : Fin TD.numNodes, (TD.bag t).Nonempty)
    (hinter : ∀ t p : Fin TD.numNodes, TD.tree.parent t = some p → (TD.bag t ∩ TD.bag p).Nonempty)
    (p c : Fin (TD.numNodes + m)) (hpc : (bcgToBCT P TD).tree.parent c = some p) :
    (bcgToBCT P TD).csp.edgeRelCard p c ≤ d ^ (2 * tw + 1) := by
  have hpLt : p.val < TD.numNodes := by
    dsimp only [bcgToBCT, bcgConstraintTree] at hpc
    by_cases hc : c.val < TD.numNodes
    · simp only [hc, ↓reduceDIte] at hpc
      cases h0 : TD.tree.parent ⟨c.val, hc⟩ with
      | none => rw [h0] at hpc; cases hpc
      | some p0 => rw [h0] at hpc; simp only [Option.map_some, Option.some.injEq] at hpc; subst hpc; exact p0.isLt
    · simp only [hc, ↓reduceDIte, Option.some.injEq] at hpc; subst hpc; exact (TD.topNode _).isLt
  have hdomP := bcgToBCT_domBounded hd TD htw hne p
  by_cases hc : c.val < TD.numNodes
  · let tp : Fin TD.numNodes := ⟨p.val, hpLt⟩
    let tc : Fin TD.numNodes := ⟨c.val, hc⟩
    have hparT : TD.tree.parent tc = some tp := by
      dsimp only [bcgToBCT, bcgConstraintTree] at hpc; simp only [hc, ↓reduceDIte] at hpc
      cases h0 : TD.tree.parent tc with
      | none => rw [h0] at hpc; cases hpc
      | some p0 =>
        rw [h0] at hpc; simp only [Option.map_some, Option.some.injEq] at hpc
        exact congrArg some (Fin.ext (by simpa [tp] using congrArg Fin.val hpc))
    rcases hinter tc tp hparT with ⟨u0, hu0⟩
    rcases Finset.mem_inter.1 hu0 with ⟨hu0c, hu0p⟩
    let restVars := (bagVars (TD.bag tc)).erase u0
    have hrestLen : restVars.length ≤ tw := by
      have hm : u0 ∈ bagVars (TD.bag tc) := (mem_bagVars _ _).2 hu0c
      have := TD.card_bag_le_width tc; rw [List.length_erase_of_mem hm, length_bagVars]; omega
    let S := ((bcgToBCT P TD).csp.dom p ×ˢ (bcgToBCT P TD).csp.dom c).filter
      fun ab => (bcgToBCT P TD).csp.rel p c ab.1 ab.2
    let T := (bcgToBCT P TD).csp.dom p ×ˢ Finset.range (enumTupleVals P restVars).length
    let f : Nat × Nat → Nat × Nat := fun ab =>
      (ab.1, (enumTupleVals P restVars).idxOf (restVars.map (bagVal P (TD.bag tc) ab.2)))
    have hdom2 : ∀ {ab : Nat × Nat}, ab ∈ S → ab.2 < (localSols P (TD.bag tc)).length := fun hab => by
      have h2 := (Finset.mem_product.1 (Finset.mem_filter.1 hab).1).2
      dsimp only [bcgToBCT] at h2; simpa [hc, Finset.mem_range] using h2
    have hmemE : ∀ {ab : Nat × Nat}, ab ∈ S →
        restVars.map (bagVal P (TD.bag tc) ab.2) ∈ enumTupleVals P restVars := fun hab =>
      map_mem_enumTupleVals P restVars (bagVal P (TD.bag tc) _) fun v hv =>
        (bagVal_local_spec P (TD.bag tc) (hdom2 hab)).1 v ((mem_bagVars _ _).1 (List.mem_of_mem_erase hv))
    have hfMem : ∀ ab ∈ S, f ab ∈ T := fun ab hab =>
      Finset.mem_product.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hab).1).1,
        Finset.mem_range.2 (List.idxOf_lt_length_of_mem (hmemE hab))⟩
    have hfInj : Set.InjOn f (S : Set (Nat × Nat)) := by
      intro x hx y hy hxy
      have h1 : x.1 = y.1 := by simpa [f] using congrArg Prod.fst hxy
      have h2idx : (enumTupleVals P restVars).idxOf (restVars.map (bagVal P (TD.bag tc) x.2)) =
          (enumTupleVals P restVars).idxOf (restVars.map (bagVal P (TD.bag tc) y.2)) := by
        simpa [f] using congrArg Prod.snd hxy
      have hx2 := hdom2 hx; have hy2 := hdom2 hy
      have hmapEq : restVars.map (bagVal P (TD.bag tc) x.2) = restVars.map (bagVal P (TD.bag tc) y.2) := by
        rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmemE hx)),
          ← List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmemE hy))]; simp [h2idx]
      have hrelAt : ∀ {ab : Nat × Nat}, ab ∈ S →
          bagVal P (TD.bag tp) ab.1 u0 = bagVal P (TD.bag tc) ab.2 u0 := fun hab => by
        have hr : bcgRel P TD p c _ _ = true := (Finset.mem_filter.1 hab).2
        unfold bcgRel at hr; simp only [hpLt, hc, ↓reduceDIte, List.all_eq_true, Bool.or_eq_true,
          Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_iff_eq] at hr
        rcases hr u0 (List.mem_finRange u0) with (h1 | h2) | h3
        · exact False.elim (h1 hu0p)
        · exact False.elim (h2 hu0c)
        · exact h3
      have hlenAt : ∀ {k} (hk : k < (localSols P (TD.bag tc)).length),
          ((localSols P (TD.bag tc))[k]'hk).length = (bagVars (TD.bag tc)).length := fun hk =>
        ((mem_enumTupleVals_iff P _ _).1 (List.mem_filter.1 (List.getElem_mem hk)).1).length_eq.symm
      have hgetAt : ∀ {k} (hk : k < (localSols P (TD.bag tc)).length) (v : Fin m),
          tupleLookup (bagVars (TD.bag tc)) ((localSols P (TD.bag tc))[k]'hk) v = bagVal P (TD.bag tc) k v :=
        fun hk v => by unfold bagVal; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
      have hlistEq : (localSols P (TD.bag tc))[x.2]'hx2 = (localSols P (TD.bag tc))[y.2]'hy2 := by
        refine tupleLookup_ext (nodup_bagVars (TD.bag tc)) (hlenAt hx2) (hlenAt hy2) fun v hv => ?_
        rw [hgetAt hx2 v, hgetAt hy2 v]; by_cases hvu : v = u0
        · rw [hvu, ← hrelAt hx, h1, hrelAt hy]
        · simpa [tupleLookup_map restVars _ ((List.mem_erase_of_ne hvu).2 hv)] using
            congrArg (fun l => tupleLookup restVars l v) hmapEq
      exact Prod.ext h1 (congrArg Fin.val ((List.nodup_iff_injective_getElem.1 (nodup_localSols P (TD.bag tc)))
        (a₁ := ⟨x.2, hx2⟩) (a₂ := ⟨y.2, hy2⟩) hlistEq))
    have hTcard : T.card ≤ d ^ (tw + 1) * d ^ tw := by
      simp only [T, Finset.card_product, Finset.card_range]; by_cases hd0 : d = 0
      · subst hd0
        have h0 : ((bcgToBCT P TD).csp.dom p).card = 0 := Nat.eq_zero_of_le_zero (by simpa using hdomP)
        simp [h0]
      · exact Nat.mul_le_mul hdomP (le_trans (length_enumTupleVals_le hd restVars)
          (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hd0) hrestLen))
    calc (bcgToBCT P TD).csp.edgeRelCard p c = S.card := rfl
      _ ≤ d ^ (tw + 1) * d ^ tw := le_trans (Finset.card_le_card_of_injOn f hfMem hfInj) hTcard
      _ = d ^ (2 * tw + 1) := by rw [← pow_add]; congr 1; omega
  · let S := ((bcgToBCT P TD).csp.dom p ×ˢ (bcgToBCT P TD).csp.dom c).filter
      fun ab => (bcgToBCT P TD).csp.rel p c ab.1 ab.2
    have hcard : S.card ≤ ((bcgToBCT P TD).csp.dom p).card :=
      Finset.card_le_card_of_injOn Prod.fst (fun _ hab => (Finset.mem_product.1 (Finset.mem_filter.1 hab).1).1)
        fun x hx y hy hxy => by
          have hrx : bcgRel P TD p c x.1 x.2 = true := (Finset.mem_filter.1 hx).2
          have hry : bcgRel P TD p c y.1 y.2 = true := (Finset.mem_filter.1 hy).2
          unfold bcgRel at hrx hry; simp only [hpLt, hc, ↓reduceDIte, beq_iff_eq] at hrx hry
          exact Prod.ext hxy (by rw [← hrx, hxy, hry])
    exact le_trans hcard (le_trans hdomP (pow_le_pow_of_pos_exp (by omega) (by omega)))

/-- Total relation-size bound `s ≤ (TD.numNodes + m - 1) * d ^ (2 * tw + 1)` for `bcgToBCT P TD`. -/
theorem bcgToBCT_treeRelSize_le {m d tw : Nat} {P : BinaryCSP m} (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1)
    (hne : ∀ t : Fin TD.numNodes, (TD.bag t).Nonempty)
    (hinter : ∀ t p : Fin TD.numNodes, TD.tree.parent t = some p → (TD.bag t ∩ TD.bag p).Nonempty) :
    (bcgToBCT P TD).treeRelSize ≤ (TD.numNodes + m - 1) * d ^ (2 * tw + 1) := by
  let B := bcgToBCT P TD
  have hstep : ∀ i : Fin (TD.numNodes + m),
      ((B.tree.children i).map fun c => B.csp.edgeRelCard i c).sum ≤
        (B.tree.children i).length * d ^ (2 * tw + 1) := fun i => by
    have hmem : ∀ c ∈ B.tree.children i, B.csp.edgeRelCard i c ≤ d ^ (2 * tw + 1) := fun c hc =>
      bcgToBCT_edgeRelCard_le hd TD htw hne hinter i c ((B.tree.mem_children i c).1 hc)
    generalize B.tree.children i = cs at hmem ⊢
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have h1 := hmem c (List.mem_cons_self ..)
      have h2 := ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)
      omega
  calc B.treeRelSize ≤ ∑ i : Fin (TD.numNodes + m), (B.tree.children i).length * d ^ (2 * tw + 1) :=
        finset_sum_le fun i _ => hstep i
    _ = (∑ i : Fin (TD.numNodes + m), (B.tree.children i).length) * d ^ (2 * tw + 1) :=
        (finset_sum_mul ..).symm
    _ = (TD.numNodes + m - 1) * d ^ (2 * tw + 1) := by rw [B.tree.sum_children_length]

/-- **Theorem 24 (`Kučera 2023`, Section 5):** Every BCG constraint `(x, P)` on `m` variables with
domain bound `d` and tree decomposition `TD` of width at most `tw + 1` has a tree binary encoding
`P'` on `m' ≤ 2 * m` variables with all domain sizes bounded by `d ^ (tw + 1)`. -/
theorem theorem24_bcg_to_bct {n m d tw : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m)
    (P : BinaryCSP m) (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1) :
    ∃ (m' : Nat) (orig' : Fin n ↪ Fin m') (P' : BCT m'),
      m' ≤ 2 * m ∧ P'.csp.DomBounded (d ^ (tw + 1)) ∧
      BCTConstraintRepresents orig' P'
        (fun τ => ∃ σ : Fin m → Nat, P.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) := by
  rcases kloks_reduce_treeDecomp ⟨orig ⟨0, hn⟩, Finset.mem_univ _⟩ TD with ⟨TD', _, hW, hnum, hbagNe, _⟩
  have hNle : TD'.numNodes ≤ m := by simpa using hnum
  refine ⟨TD'.numNodes + m, orig.trans (bcgVarEmbed TD'), bcgToBCT P TD', by omega,
    bcgToBCT_domBounded hd TD' (le_trans hW htw) hbagNe, fun τ => ?_⟩
  constructor
  · rintro ⟨σ, hsol, hproj⟩
    rcases (lemma27_bcg_to_bct_correct P TD' σ).1 hsol with ⟨σ', hsol', hproj'⟩
    exact ⟨σ', hsol', fun j => by simpa [Function.Embedding.trans_apply] using (hproj' (orig j)).trans (hproj j)⟩
  · rintro ⟨σ', hsol', hproj'⟩
    exact ⟨fun i => σ' (bcgVarEmbed TD' i),
      (lemma27_bcg_to_bct_correct P TD' _).2 ⟨σ', hsol', fun _ => rfl⟩,
      fun j => by simpa [Function.Embedding.trans_apply] using hproj' j⟩

/-! ## Section 3: Disjoint `MVNNF` Conjunction and Per-Component `Theorem 23` -/

/-- Variable-relabeling map on v-trees along an embedding `f : Fin a ↪ Fin b`. -/
def vtreeMap {a b : Nat} (f : Fin a ↪ Fin b) : Vtree a → Vtree b
  | .leaf v => .leaf (f v)
  | .node l r => .node (vtreeMap f l) (vtreeMap f r)

/-- Variable set of `vtreeMap f T` equals `(T.vars).image f`. -/
theorem vtreeMap_vars {a b : Nat} (f : Fin a ↪ Fin b) (T : Vtree a) :
    (vtreeMap f T).vars = T.vars.image f := by
  induction T with
  | leaf _ => simp [vtreeMap, Vtree.vars]
  | node _ _ ihl ihr => simp [vtreeMap, Vtree.vars, ihl, ihr, Finset.image_union]

/-- `vtreeMap f` preserves v-tree validity. -/
theorem vtreeMap_isValid {a b : Nat} (f : Fin a ↪ Fin b) {T : Vtree a} (hv : T.IsValid) :
    (vtreeMap f T).IsValid := by
  induction T with
  | leaf _ => exact trivial
  | node _ _ ihl ihr =>
    refine ⟨ihl hv.1, ihr hv.2.1, ?_⟩
    rw [vtreeMap_vars, vtreeMap_vars, Finset.disjoint_left]; intro _ hx hy
    rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩; rcases Finset.mem_image.1 hy with ⟨v, hv', heq⟩
    exact Finset.disjoint_left.1 hv.2.2 hu (f.injective heq.symm ▸ hv')
/-- `vtreeMap f` preserves the `Vtree.Subtree` relation. -/
theorem vtreeMap_subtree {a b : Nat} (f : Fin a ↪ Fin b) {T₁ T₂ : Vtree a}
    (h : T₁.Subtree T₂) : (vtreeMap f T₁).Subtree (vtreeMap f T₂) := by
  induction T₂ with
  | leaf _ => change T₁ = _ at h; subst h; exact Vtree.Subtree.refl _
  | node _ _ ihl ihr =>
    exact h.elim (fun heq => heq ▸ Vtree.Subtree.refl _)
      (fun h' => h'.elim (fun hl => Or.inr (Or.inl (ihl hl))) (fun hr => Or.inr (Or.inr (ihr hr))))
/-- Left-block embedding `Fin a ↪ Fin (a + b)`. -/
def finCastAddEmb (a b : Nat) : Fin a ↪ Fin (a + b) :=
  ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩,
   fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
/-- Right-block embedding `Fin b ↪ Fin (a + b)`. -/
def finNatAddEmb (a b : Nat) : Fin b ↪ Fin (a + b) :=
  ⟨fun j => ⟨a + j.val, by omega⟩, fun _ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
/-- Value projection of `finCastAddEmb`. -/
@[simp] theorem finCastAddEmb_val (a b : Nat) (i : Fin a) : (finCastAddEmb a b i).val = i.val := rfl
/-- Value projection of `finNatAddEmb`. -/
@[simp] theorem finNatAddEmb_val (a b : Nat) (j : Fin b) : (finNatAddEmb a b j).val = a + j.val := rfl
/-- Combines assignments on `Fin a` and `Fin b` into an assignment on `Fin (a + b)`. -/
def finAddAssign {a b : Nat} (τ₁ : Fin a → Nat) (τ₂ : Fin b → Nat) : Fin (a + b) → Nat :=
  fun k => if h : k.val < a then τ₁ ⟨k.val, h⟩ else τ₂ ⟨k.val - a, by omega⟩
private theorem finAddAssign_left {a b : Nat} (τ₁ : Fin a → Nat) (τ₂ : Fin b → Nat) :
    finAddAssign τ₁ τ₂ ∘ finCastAddEmb a b = τ₁ := by
  funext i; change (if h : i.val < a then τ₁ ⟨i.val, h⟩ else _) = τ₁ i; simp [i.isLt]
private theorem finAddAssign_right {a b : Nat} (τ₁ : Fin a → Nat) (τ₂ : Fin b → Nat) :
    finAddAssign τ₁ τ₂ ∘ finNatAddEmb a b = τ₂ := by
  funext i; change (if h : a + i.val < a then _ else τ₂ ⟨a + i.val - a, _⟩) = τ₂ i
  have hnot : ¬ (a + i.val < a) := by omega
  have hsub : (⟨a + i.val - a, by omega⟩ : Fin b) = i := Fin.ext (by simp)
  simp only [hnot, ↓reduceDIte, hsub]
/-- Combining two full v-trees `T₁ : Vtree a` and `T₂ : Vtree b` into a full v-tree on `a + b`. -/
def vtreeCombine {a b : Nat} (T₁ : Vtree a) (T₂ : Vtree b) : Vtree (a + b) :=
  .node (vtreeMap (finCastAddEmb a b) T₁) (vtreeMap (finNatAddEmb a b) T₂)
/-- `vtreeCombine T₁ T₂` is full whenever `T₁` and `T₂` are full. -/
theorem vtreeCombine_isFull {a b : Nat} {T₁ : Vtree a} {T₂ : Vtree b}
    (h₁ : T₁.IsFull) (h₂ : T₂.IsFull) : (vtreeCombine T₁ T₂).IsFull := by
  refine ⟨⟨vtreeMap_isValid _ h₁.1, vtreeMap_isValid _ h₂.1, ?_⟩, ?_⟩
  · rw [vtreeMap_vars, vtreeMap_vars, Finset.disjoint_left]; intro _ hk1 hk2
    rcases Finset.mem_image.1 hk1 with ⟨i, _, rfl⟩; rcases Finset.mem_image.1 hk2 with ⟨j, _, heq⟩
    have := congrArg Fin.val heq; simp at this; omega
  · dsimp only [Vtree.CoversAll, vtreeCombine, Vtree.vars]
    rw [vtreeMap_vars, vtreeMap_vars, h₁.2, h₂.2]
    ext k; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    by_cases hk : k.val < a
    · exact Or.inl ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k.val - a, by omega⟩, Fin.ext (by simp; omega)⟩
/-- Relabels node variable indices by `f` and shifts child indices by `shift`. -/
def mvMapNode {a b : Nat} (shift : Nat) (f : Fin a ↪ Fin b) : MVNNFNode a → MVNNFNode b
  | .const c => .const c | .lit v val => .lit (f v) val
  | .andNode kids => .andNode (kids.map (· + shift)) | .orNode kids => .orNode (kids.map (· + shift))
/-- `mvMapNode` preserves gate arity. -/
theorem mvMapNode_arity {a b : Nat} (shift : Nat) (f : Fin a ↪ Fin b) (nd : MVNNFNode a) :
    (mvMapNode shift f nd).arity = nd.arity := by cases nd <;> simp [mvMapNode, MVNNFNode.arity]
/-- Disjoint binary conjunction of `D₁ : MVNNF a` and `D₂ : MVNNF b` over `Fin (a + b)`. -/
def mvAndCombineSum {a b : Nat} (D₁ : MVNNF a) (D₂ : MVNNF b) : MVNNF (a + b) :=
  let n1 := D₁.nodes.map (mvMapNode 0 (finCastAddEmb a b))
  let n2 := D₂.nodes.map (mvMapNode D₁.nodes.length (finNatAddEmb a b))
  ⟨n1 ++ n2 ++ [.andNode [D₁.root, D₁.nodes.length + D₂.root]], D₁.nodes.length + D₂.nodes.length⟩
private theorem unionFinsets_map_shift {a b : Nat} (shift : Nat) (f : Fin a ↪ Fin b)
    (kids : List Nat) (g₁ : Nat → Finset (Fin a)) (g₂ : Nat → Finset (Fin b))
    (heq : ∀ c ∈ kids, g₂ (c + shift) = (g₁ c).image f) :
    unionFinsets (kids.map (· + shift)) g₂ = (unionFinsets kids g₁).image f := by
  ext x; simp only [mem_unionFinsets, Finset.mem_image, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c0, hc0, rfl⟩, hx⟩
    rw [heq c0 hc0] at hx; rcases Finset.mem_image.1 hx with ⟨v, hv, rfl⟩; exact ⟨v, ⟨c0, hc0, hv⟩, rfl⟩
  · rintro ⟨v, ⟨c0, hc0, hv⟩, rfl⟩
    exact ⟨c0 + shift, ⟨c0, hc0, rfl⟩, by rw [heq c0 hc0]; exact Finset.mem_image_of_mem _ hv⟩

/-- Unified shifted-block lemma: `mvVarsAt` and `mvEvalAt` on any embedded shifted slice. -/
private theorem mvShiftBlock_spec {a b : Nat} {nodes : List (MVNNFNode a)}
    (hwf : MVWFPrefix nodes) (shift : Nat) (f : Fin a ↪ Fin b) (full : List (MVNNFNode b))
    (hmatch : ∀ i < nodes.length, full[shift + i]? = (nodes[i]?).map (mvMapNode shift f)) :
    ∀ i < nodes.length,
      mvVarsAt full (shift + i) = (mvVarsAt nodes i).image f ∧
      ∀ σ : Fin b → Nat, mvEvalAt full σ (shift + i) = mvEvalAt nodes (σ ∘ f) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hget0 : nodes[i]? = some (nodes[i]'hi) := List.getElem?_eq_getElem hi
    have hget1 : full[shift + i]? = some (mvMapNode shift f (nodes[i]'hi)) := by
      rw [hmatch i hi, hget0]; rfl
    cases hnd : nodes[i]'hi with
    | const _ =>
      rw [hnd] at hget0 hget1
      exact ⟨by rw [mvVarsAt_const _ hget1, mvVarsAt_const _ hget0]; simp,
        fun σ => by rw [mvEvalAt_const _ _ hget1, mvEvalAt_const _ _ hget0]⟩
    | lit _ _ =>
      rw [hnd] at hget0 hget1
      exact ⟨by rw [mvVarsAt_lit _ hget1, mvVarsAt_lit _ hget0]; simp,
        fun σ => by rw [mvEvalAt_lit _ _ hget1, mvEvalAt_lit _ _ hget0]; rfl⟩
    | andNode kids =>
      rw [hnd] at hget0 hget1
      have hlt0 : ∀ c ∈ kids, c < i := hwf i _ hget0
      have hlt1 : ∀ c ∈ kids.map (· + shift), c < shift + i := fun c hc => by
        rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩; have := hlt0 c0 hc0; omega
      refine ⟨?_, fun σ => ?_⟩
      · rw [mvVarsAt_andNode hget1 hlt1, mvVarsAt_andNode hget0 hlt0]
        exact unionFinsets_map_shift shift f kids _ _ fun c hc => by
          rw [Nat.add_comm c shift]; exact (ih c (hlt0 c hc) (Nat.lt_trans (hlt0 c hc) hi)).1
      · rw [mvEvalAt_andNode hget1 hlt1, mvEvalAt_andNode hget0 hlt0]
        apply Bool.eq_iff_iff.2; simp only [List.all_eq_true, List.mem_map]
        constructor
        · intro h c0 hc0
          have := h (c0 + shift) ⟨c0, hc0, rfl⟩
          rwa [Nat.add_comm c0 shift, (ih c0 (hlt0 c0 hc0) (Nat.lt_trans (hlt0 c0 hc0) hi)).2 σ] at this
        · rintro h _ ⟨c0, hc0, rfl⟩
          rw [Nat.add_comm c0 shift, (ih c0 (hlt0 c0 hc0) (Nat.lt_trans (hlt0 c0 hc0) hi)).2 σ]
          exact h c0 hc0
    | orNode kids =>
      rw [hnd] at hget0 hget1
      have hlt0 : ∀ c ∈ kids, c < i := hwf i _ hget0
      have hlt1 : ∀ c ∈ kids.map (· + shift), c < shift + i := fun c hc => by
        rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩; have := hlt0 c0 hc0; omega
      refine ⟨?_, fun σ => ?_⟩
      · rw [mvVarsAt_orNode hget1 hlt1, mvVarsAt_orNode hget0 hlt0]
        exact unionFinsets_map_shift shift f kids _ _ fun c hc => by
          rw [Nat.add_comm c shift]; exact (ih c (hlt0 c hc) (Nat.lt_trans (hlt0 c hc) hi)).1
      · rw [mvEvalAt_orNode hget1 hlt1, mvEvalAt_orNode hget0 hlt0]
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, List.mem_map]
        exact ⟨fun ⟨_, ⟨c0, hc0, rfl⟩, h⟩ => ⟨c0, hc0, by
            rwa [Nat.add_comm c0 shift, (ih c0 (hlt0 c0 hc0) (Nat.lt_trans (hlt0 c0 hc0) hi)).2 σ] at h⟩,
          fun ⟨c0, hc0, h⟩ => ⟨c0 + shift, ⟨c0, hc0, rfl⟩, by
            rw [Nat.add_comm c0 shift, (ih c0 (hlt0 c0 hc0) (Nat.lt_trans (hlt0 c0 hc0) hi)).2 σ]; exact h⟩⟩

/-- Complete specification of `mvAndCombineSum`: preserves smoothness, structuredness,
constant-freedom, non-empty disjunctions, `MVAllSat`, exact root support, evaluation, and exact
node/edge counts (`size₁ + size₂ + 1` and `edges₁ + edges₂ + 2`). -/
theorem mvAndCombineSum_spec {a b : Nat} {T₁ : Vtree a} {T₂ : Vtree b}
    {D₁ : MVNNF a} {D₂ : MVNNF b}
    (hT₁ : T₁.IsFull) (hT₂ : T₂.IsFull)
    (hsm₁ : MVIsSmoothSDNNF T₁ D₁) (hsm₂ : MVIsSmoothSDNNF T₂ D₂)
    (hnc₁ : MVNoConst D₁) (hnc₂ : MVNoConst D₂)
    (hneo₁ : MVNonEmptyOr D₁) (hneo₂ : MVNonEmptyOr D₂)
    (hsat₁ : MVAllSat D₁) (hsat₂ : MVAllSat D₂)
    (hvars₁ : mvVarsNNF D₁ = Finset.univ) (hvars₂ : mvVarsNNF D₂ = Finset.univ) :
    let T := vtreeCombine T₁ T₂
    let D := mvAndCombineSum D₁ D₂
    T.IsFull ∧ MVIsSmoothSDNNF T D ∧ MVNoConst D ∧ MVNonEmptyOr D ∧ MVAllSat D ∧
    mvVarsNNF D = Finset.univ ∧
    (∀ σ : Fin (a + b) → Nat,
      mvEval D σ = (mvEval D₁ (σ ∘ finCastAddEmb a b) && mvEval D₂ (σ ∘ finNatAddEmb a b))) ∧
    D.size = D₁.size + D₂.size + 1 ∧ D.numEdges = D₁.numEdges + D₂.numEdges + 2 := by
  let T := vtreeCombine T₁ T₂
  let n1 := D₁.nodes.map (mvMapNode 0 (finCastAddEmb a b))
  let n2 := D₂.nodes.map (mvMapNode D₁.nodes.length (finNatAddEmb a b))
  let pref := n1 ++ n2
  have hn1Len : n1.length = D₁.nodes.length := List.length_map ..
  have hn2Len : n2.length = D₂.nodes.length := List.length_map ..
  have hprefLen : pref.length = D₁.nodes.length + D₂.nodes.length := by simp [pref, hn1Len, hn2Len]
  have hTfull := vtreeCombine_isFull hT₁ hT₂
  have hL : ∀ i < D₁.nodes.length,
      mvVarsAt pref i = (mvVarsAt D₁.nodes i).image (finCastAddEmb a b) ∧
      ∀ σ, mvEvalAt pref σ i = mvEvalAt D₁.nodes (σ ∘ finCastAddEmb a b) i := fun i hi => by
    simpa using mvShiftBlock_spec hsm₁.1.1.2 0 (finCastAddEmb a b) pref
      (fun k hk => by simp [pref, n1, List.getElem?_append_left (by omega : k < n1.length), List.getElem?_map]) i hi
  have hR : ∀ j < D₂.nodes.length,
      mvVarsAt pref (D₁.nodes.length + j) = (mvVarsAt D₂.nodes j).image (finNatAddEmb a b) ∧
      ∀ σ, mvEvalAt pref σ (D₁.nodes.length + j) = mvEvalAt D₂.nodes (σ ∘ finNatAddEmb a b) j :=
    mvShiftBlock_spec hsm₂.1.1.2 D₁.nodes.length (finNatAddEmb a b) pref
      (fun k _ => by rw [List.getElem?_append_right (by omega), hn1Len, Nat.add_sub_cancel_left, List.getElem?_map])
  have hgetCases : ∀ (idx : Nat) (nd : MVNNFNode (a + b)), pref[idx]? = some nd →
      (idx < D₁.nodes.length ∧ ∃ nd₁ : MVNNFNode a,
        D₁.nodes[idx]? = some nd₁ ∧ nd = mvMapNode 0 (finCastAddEmb a b) nd₁) ∨
      (∃ j : Nat, j < D₂.nodes.length ∧ idx = D₁.nodes.length + j ∧ ∃ nd₂ : MVNNFNode b,
        D₂.nodes[j]? = some nd₂ ∧ nd = mvMapNode D₁.nodes.length (finNatAddEmb a b) nd₂) := by
    intro idx nd hget
    by_cases hi : idx < D₁.nodes.length
    · rw [List.getElem?_append_left (by omega), List.getElem?_map] at hget
      cases h0 : D₁.nodes[idx]? with
      | none => rw [h0] at hget; cases hget
      | some nd₁ => rw [h0] at hget; simp only [Option.map_some, Option.some.injEq] at hget
                    exact Or.inl ⟨hi, nd₁, rfl, hget.symm⟩
    · rw [List.getElem?_append_right (by omega), hn1Len, List.getElem?_map] at hget
      let j := idx - D₁.nodes.length
      cases h0 : D₂.nodes[j]? with
      | none => rw [h0] at hget; cases hget
      | some nd₂ =>
        rw [h0] at hget; simp only [Option.map_some, Option.some.injEq] at hget
        have hjLt : j < D₂.nodes.length := by
          by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h0; cases h0
        exact Or.inr ⟨j, hjLt, by omega, nd₂, h0, hget.symm⟩
  have hprefInv : SmoothPrefixInv T pref :=
    { wf := fun idx nd hget c hc => by
        rcases hgetCases idx nd hget with ⟨_, nd₁, h0, rfl⟩ | ⟨j, _, rfl, nd₂, h0, rfl⟩
        · cases nd₁ with
          | const _ | lit _ _ => simp [mvMapNode, MVNNFNode.children] at hc
          | andNode _ | orNode _ => rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩; simpa using hsm₁.1.1.2 idx _ h0 c0 hc0
        · cases nd₂ with
          | const _ | lit _ _ => simp [mvMapNode, MVNNFNode.children] at hc
          | andNode _ | orNode _ =>
            rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩; have := hsm₂.1.1.2 j _ h0 c0 hc0; omega
      bin := fun idx _ hget => by
        rcases hgetCases idx _ hget with ⟨_, nd₁, h0, heq⟩ | ⟨j, _, _, nd₂, h0, heq⟩
        · cases nd₁ with
          | andNode ks₁ =>
            simp only [mvMapNode, MVNNFNode.andNode.injEq] at heq
            rcases hsm₁.1.2.1 idx ks₁ h0 with ⟨l, r, rfl⟩; exact ⟨l + 0, r + 0, by simp [heq]⟩
          | _ => simp [mvMapNode] at heq
        · cases nd₂ with
          | andNode ks₂ =>
            simp only [mvMapNode, MVNNFNode.andNode.injEq] at heq
            rcases hsm₂.1.2.1 j ks₂ h0 with ⟨l, r, rfl⟩
            exact ⟨l + D₁.nodes.length, r + D₁.nodes.length, by simp [heq]⟩
          | _ => simp [mvMapNode] at heq
      respL := fun _ w _ _ => by rw [hTfull.2]; exact Finset.mem_univ w
      respA := fun idx l r hget => by
        rcases hgetCases idx _ hget with ⟨hi, nd₁, h0, heq⟩ | ⟨j, hj, rfl, nd₂, h0, heq⟩
        · cases nd₁ with
          | andNode ks₁ =>
            simp only [mvMapNode, MVNNFNode.andNode.injEq] at heq
            rcases hsm₁.1.2.1 idx ks₁ h0 with ⟨l₁, r₁, rfl⟩
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
            rcases heq with ⟨hlEq, hrEq⟩; rcases hsm₁.1.2.2.2.2 idx l₁ r₁ h0 with ⟨vL, vR, hsub, hdir⟩
            refine ⟨vtreeMap (finCastAddEmb a b) vL, vtreeMap (finCastAddEmb a b) vR,
              Or.inr (Or.inl (vtreeMap_subtree _ hsub)), ?_⟩
            rw [hlEq, hrEq, Nat.add_zero, Nat.add_zero,
              (hL l₁ (Nat.lt_trans (hsm₁.1.1.2 idx _ h0 l₁ (List.mem_cons_self ..)) hi)).1,
              (hL r₁ (Nat.lt_trans (hsm₁.1.1.2 idx _ h0 r₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hi)).1,
              vtreeMap_vars, vtreeMap_vars]
            exact hdir.imp (fun p => ⟨Finset.image_subset_image p.1, Finset.image_subset_image p.2⟩)
              (fun p => ⟨Finset.image_subset_image p.1, Finset.image_subset_image p.2⟩)
          | _ => simp [mvMapNode] at heq
        · cases nd₂ with
          | andNode ks₂ =>
            simp only [mvMapNode, MVNNFNode.andNode.injEq] at heq
            rcases hsm₂.1.2.1 j ks₂ h0 with ⟨l₂, r₂, rfl⟩
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
            rcases heq with ⟨hlEq, hrEq⟩; rcases hsm₂.1.2.2.2.2 j l₂ r₂ h0 with ⟨vL, vR, hsub, hdir⟩
            refine ⟨vtreeMap (finNatAddEmb a b) vL, vtreeMap (finNatAddEmb a b) vR,
              Or.inr (Or.inr (vtreeMap_subtree _ hsub)), ?_⟩
            rw [hlEq, hrEq, Nat.add_comm l₂ D₁.nodes.length, Nat.add_comm r₂ D₁.nodes.length,
              (hR l₂ (Nat.lt_trans (hsm₂.1.1.2 j _ h0 l₂ (List.mem_cons_self ..)) hj)).1,
              (hR r₂ (Nat.lt_trans (hsm₂.1.1.2 j _ h0 r₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) hj)).1,
              vtreeMap_vars, vtreeMap_vars]
            exact hdir.imp (fun p => ⟨Finset.image_subset_image p.1, Finset.image_subset_image p.2⟩)
              (fun p => ⟨Finset.image_subset_image p.1, Finset.image_subset_image p.2⟩)
          | _ => simp [mvMapNode] at heq
      smooth := fun idx _ hget c hc => by
        rcases hgetCases idx _ hget with ⟨hi, nd₁, h0, heq⟩ | ⟨j, hj, rfl, nd₂, h0, heq⟩
        · cases nd₁ with
          | orNode ks₁ =>
            simp only [mvMapNode, MVNNFNode.orNode.injEq] at heq; rw [heq] at hc
            rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩
            rw [Nat.add_zero, (hL c0 (Nat.lt_trans (hsm₁.1.1.2 idx _ h0 c0 hc0) hi)).1,
              (hL idx hi).1, hsm₁.2 idx ks₁ h0 c0 hc0]
          | _ => simp [mvMapNode] at heq
        · cases nd₂ with
          | orNode ks₂ =>
            simp only [mvMapNode, MVNNFNode.orNode.injEq] at heq; rw [heq] at hc
            rcases List.mem_map.1 hc with ⟨c0, hc0, rfl⟩
            rw [Nat.add_comm c0 D₁.nodes.length,
              (hR c0 (Nat.lt_trans (hsm₂.1.1.2 j _ h0 c0 hc0) hj)).1, (hR j hj).1, hsm₂.2 j ks₂ h0 c0 hc0]
          | _ => simp [mvMapNode] at heq
      noConst := fun idx _ hget => by
        rcases hgetCases idx _ hget with ⟨_, nd₁, h0, heq⟩ | ⟨j, _, _, nd₂, h0, heq⟩
        · cases nd₁ with | const c0 => exact hnc₁ idx c0 h0 | _ => simp [mvMapNode] at heq
        · cases nd₂ with | const c0 => exact hnc₂ j c0 h0 | _ => simp [mvMapNode] at heq
      nonEmptyOr := fun idx _ hget => by
        rcases hgetCases idx _ hget with ⟨_, nd₁, h0, heq⟩ | ⟨j, _, _, nd₂, h0, heq⟩
        · cases nd₁ with
          | orNode ks₁ => simp only [mvMapNode, MVNNFNode.orNode.injEq] at heq; rw [heq]; simp [hneo₁ idx ks₁ h0]
          | _ => simp [mvMapNode] at heq
        · cases nd₂ with
          | orNode ks₂ => simp only [mvMapNode, MVNNFNode.orNode.injEq] at heq; rw [heq]; simp [hneo₂ j ks₂ h0]
          | _ => simp [mvMapNode] at heq }
  have hrootL : D₁.root < pref.length := by have := hsm₁.1.1.1; omega
  have hrootR : D₁.nodes.length + D₂.root < pref.length := by have := hsm₂.1.1.1; omega
  let rootNode : MVNNFNode (a + b) := .andNode [D₁.root, D₁.nodes.length + D₂.root]
  have hfullInv : SmoothPrefixInv T (pref ++ [rootNode]) :=
    hprefInv.append_one rootNode
      (fun _ hc => by simp only [rootNode, MVNNFNode.children, List.mem_cons, List.not_mem_nil, or_false] at hc
                      rcases hc with rfl | rfl <;> assumption)
      (fun _ h => by dsimp only [rootNode] at h; cases h; exact ⟨_, _, rfl⟩)
      (fun _ _ h => by dsimp only [rootNode] at h; cases h)
      (fun _ _ h => by
        dsimp only [rootNode] at h; cases h
        exact ⟨vtreeMap (finCastAddEmb a b) T₁, vtreeMap (finNatAddEmb a b) T₂, Vtree.Subtree.refl T, Or.inl
          ⟨by rw [(hL D₁.root hsm₁.1.1.1).1, vtreeMap_vars, hT₁.2]
              exact Finset.image_subset_image (Finset.subset_univ _),
           by rw [(hR D₂.root hsm₂.1.1.1).1, vtreeMap_vars, hT₂.2]
              exact Finset.image_subset_image (Finset.subset_univ _)⟩⟩)
      (fun _ h => by dsimp only [rootNode] at h; cases h)
      (fun _ h => by dsimp only [rootNode] at h; cases h) (fun _ h => by dsimp only [rootNode] at h; cases h)
  have hgetRoot : (pref ++ [rootNode])[pref.length]? = some rootNode := by simp
  have hevalRoot : ∀ σ : Fin (a + b) → Nat,
      mvEval (mvAndCombineSum D₁ D₂) σ =
        (mvEval D₁ (σ ∘ finCastAddEmb a b) && mvEval D₂ (σ ∘ finNatAddEmb a b)) := fun σ => by
    change mvEvalAt (pref ++ [rootNode]) σ (D₁.nodes.length + D₂.nodes.length) = _
    rw [← hprefLen, mvEvalAt_andNode hgetRoot (fun _ hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl <;> assumption)]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    rw [mvEvalAt_append hprefInv.wf hrootL, mvEvalAt_append hprefInv.wf hrootR,
      (hL D₁.root hsm₁.1.1.1).2 σ, (hR D₂.root hsm₂.1.1.1).2 σ]; rfl
  have hvarsRoot : mvVarsNNF (mvAndCombineSum D₁ D₂) = Finset.univ := by
    change mvVarsAt (pref ++ [rootNode]) (D₁.nodes.length + D₂.nodes.length) = _
    rw [← hprefLen, mvVarsAt_and2 hgetRoot hrootL hrootR, mvVarsAt_append hprefInv.wf hrootL,
      mvVarsAt_append hprefInv.wf hrootR, (hL D₁.root hsm₁.1.1.1).1, (hR D₂.root hsm₂.1.1.1).1]
    change (mvVarsNNF D₁).image (finCastAddEmb a b) ∪ (mvVarsNNF D₂).image (finNatAddEmb a b) = Finset.univ
    rw [hvars₁, hvars₂, ← hT₁.2, ← hT₂.2, ← vtreeMap_vars, ← vtreeMap_vars]; exact hTfull.2
  have hallSat : MVAllSat (mvAndCombineSum D₁ D₂) := by
    intro idx hidx; change idx < (pref ++ [rootNode]).length at hidx
    change ∃ τ, mvEvalAt (pref ++ [rootNode]) τ idx = true
    by_cases hlt : idx < pref.length
    · by_cases hi : idx < D₁.nodes.length
      · rcases hsat₁ idx hi with ⟨τ₁, hτ₁⟩
        exact ⟨finAddAssign τ₁ (fun _ => 0), by
          rw [mvEvalAt_append hprefInv.wf hlt, (hL idx hi).2, finAddAssign_left]; exact hτ₁⟩
      · rcases hsat₂ (idx - D₁.nodes.length) (by omega) with ⟨τ₂, hτ₂⟩
        exact ⟨finAddAssign (fun _ => 0) τ₂, by
          rw [mvEvalAt_append hprefInv.wf hlt, show idx = D₁.nodes.length + (idx - D₁.nodes.length) by omega,
            (hR _ (by omega)).2, finAddAssign_right]; exact hτ₂⟩
    · rcases hsat₁ D₁.root hsm₁.1.1.1 with ⟨τ₁, hτ₁⟩; rcases hsat₂ D₂.root hsm₂.1.1.1 with ⟨τ₂, hτ₂⟩
      refine ⟨finAddAssign τ₁ τ₂, ?_⟩
      rw [show idx = D₁.nodes.length + D₂.nodes.length by simp [hprefLen] at hidx; omega]
      change mvEval (mvAndCombineSum D₁ D₂) (finAddAssign τ₁ τ₂) = true
      rw [hevalRoot, finAddAssign_left, finAddAssign_right]; exact Bool.and_eq_true_iff.2 ⟨hτ₁, hτ₂⟩
  have hedges : (mvAndCombineSum D₁ D₂).numEdges = D₁.numEdges + D₂.numEdges + 2 := by
    have h1 : n1.map MVNNFNode.arity = D₁.nodes.map MVNNFNode.arity := by
      simp only [n1, List.map_map]; exact List.map_congr_left fun x _ => mvMapNode_arity 0 _ x
    have h2 : n2.map MVNNFNode.arity = D₂.nodes.map MVNNFNode.arity := by
      simp only [n2, List.map_map]; exact List.map_congr_left fun x _ => mvMapNode_arity _ _ x
    change ((n1 ++ n2 ++ [rootNode]).map MVNNFNode.arity).sum =
      (D₁.nodes.map MVNNFNode.arity).sum + (D₂.nodes.map MVNNFNode.arity).sum + 2
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, h1, h2]
    simp [rootNode, MVNNFNode.arity]
  refine ⟨hTfull, ⟨⟨⟨by simp [mvAndCombineSum], hfullInv.wf⟩, hfullInv.bin,
      ⟨hTfull.1, hfullInv.respL, hfullInv.respA⟩⟩, hfullInv.smooth⟩,
    hfullInv.noConst, hfullInv.nonEmptyOr, hallSat, hvarsRoot, hevalRoot,
    by simp [mvAndCombineSum, MVNNF.size, Nat.add_assoc], hedges⟩

private theorem bcgToBCT_compile_bounds {m d tw N : Nat} (hN : N ≤ m) {sz ed rel : Nat}
    (hsz : sz ≤ (3 * (N + m) - 2) * d ^ (tw + 1) + 1)
    (hed : ed ≤ (2 * (N + m) - 1) * d ^ (tw + 1) + rel)
    (hrel : rel ≤ (N + m - 1) * d ^ (2 * tw + 1)) :
    sz ≤ (6 * m - 2) * d ^ (tw + 1) + 1 ∧ ed ≤ (6 * m - 2) * d ^ (2 * tw + 1) := by
  have hDleE := pow_le_pow_of_pos_exp (d := d) (by omega : 1 ≤ tw + 1) (by omega : tw + 1 ≤ 2 * tw + 1)
  refine ⟨le_trans hsz (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) 1), ?_⟩
  calc ed ≤ (2 * (N + m) - 1) * d ^ (tw + 1) + rel := hed
    _ ≤ (2 * (N + m) - 1) * d ^ (2 * tw + 1) + (N + m - 1) * d ^ (2 * tw + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hDleE) hrel
    _ = ((2 * (N + m) - 1) + (N + m - 1)) * d ^ (2 * tw + 1) := (Nat.add_mul ..).symm
    _ ≤ (6 * m - 2) * d ^ (2 * tw + 1) := Nat.mul_le_mul_right _ (by omega)

/-- **Connected-graph `Theorem 23` (`Kučera 2023`, Section 5):** When `cspGraph P` is connected on
`Finset.univ`, `bcgToBCT` + `Theorem 9` directly yields a smooth structured DNNF with at most
`(6 * m - 2) * d ^ (tw + 1) + 1` nodes and at most `(6 * m - 2) * d ^ (2 * tw + 1)` edges. -/
theorem theorem23_connected_bcg_to_sdnnf {n m d tw : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m)
    (P : BinaryCSP m) (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1)
    (hconn : IsConnectedIn (cspGraph P) Finset.univ) :
    ∃ (T' : Vtree n) (D : MVNNF n),
      T'.IsFull ∧ MVIsSmoothSDNNF T' D ∧
      (∀ τ : Fin n → Nat, mvEval D τ = true ↔
        ∃ σ : Fin m → Nat, P.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) ∧
      D.size ≤ (6 * m - 2) * d ^ (tw + 1) + 1 ∧ D.numEdges ≤ (6 * m - 2) * d ^ (2 * tw + 1) := by
  rcases kloks_reduce_treeDecomp ⟨orig ⟨0, hn⟩, Finset.mem_univ _⟩ TD with ⟨TD', _, hW, hnum, hbagNe, hinter⟩
  have hW' : TD'.width ≤ tw + 1 := le_trans hW htw
  have hNle : TD'.numNodes ≤ m := by simpa using hnum
  let B := bcgToBCT P TD'
  rcases theorem9_bctConstraint_to_sdnnf hn (orig.trans (bcgVarEmbed TD')) B
      (bcgToBCT_domBounded hd TD' hW' hbagNe) with ⟨hT'full, hsm, _, heval, hsz, hedge, _, _⟩
  have hb := bcgToBCT_compile_bounds hNle hsz hedge
    (bcgToBCT_treeRelSize_le hd TD' hW' hbagNe (hinter hconn))
  refine ⟨restrictVtreeToOrig hn (orig.trans (bcgVarEmbed TD')) (bctVtree B.tree),
    forgetVarsMVNNF (compileBCT B) (orig.trans (bcgVarEmbed TD')),
    hT'full, hsm, fun τ => ?_, hb.1, hb.2⟩
  rw [heval τ]
  exact ⟨fun ⟨σ', hsol', hproj'⟩ => ⟨fun i => σ' (bcgVarEmbed TD' i),
      (lemma27_bcg_to_bct_correct P TD' _).2 ⟨σ', hsol', fun _ => rfl⟩,
      fun j => by simpa [Function.Embedding.trans_apply] using hproj' j⟩,
    fun ⟨σ, hsol, hproj⟩ => by
      rcases (lemma27_bcg_to_bct_correct P TD' σ).1 hsol with ⟨σ', hsol', hproj'⟩
      exact ⟨σ', hsol', fun j => by simpa [Function.Embedding.trans_apply] using (hproj' (orig j)).trans (hproj j)⟩⟩

private theorem compileOneComponent {m d tw : Nat} (P : BinaryCSP m) (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1)
    (hsol0 : ∃ σ₀, P.IsSolution σ₀) {C : Finset (Fin m)}
    (hC : C ∈ connectedComps (cspGraph P) Finset.univ) :
    ∃ (M : Nat) (T : Vtree M) (D : MVNNF M) (emb : Fin m → Fin M),
      T.IsFull ∧ MVIsSmoothSDNNF T D ∧ MVNoConst D ∧ MVNonEmptyOr D ∧ MVAllSat D ∧
      mvVarsNNF D = Finset.univ ∧ (∀ u ∈ C, ∀ v ∈ C, emb u = emb v → u = v) ∧
      (∀ σ : Fin m → Nat, IsSolutionOn P C σ ↔
        ∃ σM : Fin M → Nat, mvEval D σM = true ∧ ∀ u ∈ C, σM (emb u) = σ u) ∧
      D.size ≤ (6 * C.card - 2) * d ^ (tw + 1) + 1 ∧
      D.numEdges ≤ (6 * C.card - 2) * d ^ (2 * tw + 1) := by
  rcases mem_connectedComps_spec hC with ⟨hCne, _, hCconn, _⟩
  let vs := bagVars C
  have hvsLen : vs.length = C.card := length_bagVars C
  have hvsNd : vs.Nodup := nodup_bagVars C
  have hmCpos : 0 < C.card := Finset.card_pos.2 hCne
  let embC : Fin C.card ↪ Fin m :=
    ⟨fun i => vs[i.val]'(by have := i.isLt; omega), fun i j hij => by
      have h := List.nodup_iff_injective_getElem.1 hvsNd
        (a₁ := ⟨i.val, by have := i.isLt; omega⟩) (a₂ := ⟨j.val, by have := j.isLt; omega⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hembC_mem : ∀ i : Fin C.card, embC i ∈ C := fun i =>
    (mem_bagVars C _).1 (List.getElem_mem (by rw [length_bagVars]; exact i.isLt))
  have hembC_surj : ∀ u ∈ C, ∃ i : Fin C.card, embC i = u := fun u hu => by
    have hk : vs.idxOf u < vs.length := List.idxOf_lt_length_of_mem ((mem_bagVars C u).2 hu)
    exact ⟨⟨vs.idxOf u, by omega⟩, List.getElem_idxOf hk⟩
  let P_C : BinaryCSP C.card :=
    ⟨fun i => P.dom (embC i), fun i j => P.adj (embC i) (embC j),
     fun i j => P.adj_symm _ _, fun i => P.adj_loopless _,
     fun i j => P.rel (embC i) (embC j), fun i j a b h => P.rel_symm _ _ a b h⟩
  have hdC : P_C.DomBounded d := fun i => hd (embC i)
  let TD0 := TD.restrict C (Finset.subset_univ C)
  let TD_C : TreeDecomp (cspGraph P_C) Finset.univ :=
    ⟨TD0.numNodes, TD0.tree, fun t => Finset.univ.filter fun i => embC i ∈ TD0.bag t,
     fun _ => Finset.subset_univ _, fun i => TD0.topNode (embC i),
     fun i _ => Finset.mem_filter.2 ⟨Finset.mem_univ i, TD0.topNode_mem (embC i) (hembC_mem i)⟩,
     fun i _ t ht => TD0.mem_bag_le_topNode (embC i) (hembC_mem i) t (Finset.mem_filter.1 ht).2,
     fun i _ t p ht hne hp => Finset.mem_filter.2 ⟨Finset.mem_univ i,
       TD0.mem_bag_parent (embC i) (hembC_mem i) t p (Finset.mem_filter.1 ht).2 hne hp⟩,
     fun u _ v _ hadj => by
       rcases TD0.cover_edges (embC u) (hembC_mem u) (embC v) (hembC_mem v) hadj with ⟨t, hu, hv⟩
       exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩⟩
  have hW_C : TD_C.width ≤ tw + 1 := Finset.sup_le fun t _ =>
    le_trans (Finset.card_le_card_of_injOn embC (fun _ hi => (Finset.mem_filter.1 hi).2)
      (fun _ _ _ _ h => embC.injective h))
      (le_trans (TD0.card_bag_le_width t) (le_trans (TD.width_restrict_le C (Finset.subset_univ C)) htw))
  have hconnC : IsConnectedIn (cspGraph P_C) Finset.univ := by
    intro u _ v _
    suffices ∀ a b, ReachIn (cspGraph P) C a b →
        ∀ i j : Fin C.card, embC i = a → embC j = b → ReachIn (cspGraph P_C) Finset.univ i j from
      this (embC u) (embC v) (hCconn (embC u) (hembC_mem u) (embC v) (hembC_mem v)) u v rfl rfl
    intro a b hreach
    induction hreach with
    | refl _ => intro i j hi hj; rw [embC.injective (hi.trans hj.symm)]; exact .refl (Finset.mem_univ _)
    | @step _ y _ _ hadj hyz ih =>
      intro i j hi hj; rcases hembC_surj y hyz.mem_left with ⟨k, hk⟩
      exact .step (Finset.mem_univ i) (by show P.adj (embC i) (embC k) = true; rw [hi, hk]; exact hadj)
        (ih k j hk hj)
  rcases kloks_reduce_treeDecomp ⟨⟨0, hmCpos⟩, Finset.mem_univ _⟩ TD_C with
    ⟨TD', _, hW', hnum', hbagNe, hinter⟩
  have hW'' : TD'.width ≤ tw + 1 := le_trans hW' hW_C
  have hNle : TD'.numNodes ≤ C.card := by simpa using hnum'
  let B := bcgToBCT P_C TD'
  have hBsat : ∃ σB, B.csp.IsSolution σB := by
    rcases hsol0 with ⟨σ₀, hσ₀⟩
    rcases (lemma27_bcg_to_bct_correct P_C TD' (σ₀ ∘ embC)).1
      ⟨fun i => hσ₀.1 (embC i), fun i j h => hσ₀.2 (embC i) (embC j) h⟩ with ⟨σB, hσB, _⟩
    exact ⟨σB, hσB⟩
  rcases lemmas11_13_compileBCT B with ⟨hsmB, _, _, hevalB, hneB⟩
  rcases hneB hBsat with ⟨hncB, hneoB, hvarsB, hsatB⟩
  rcases lemma12_compileBCT_bounds B (bcgToBCT_domBounded hdC TD' hW'' hbagNe) with ⟨hszB, hedgeB, _⟩
  have hb := bcgToBCT_compile_bounds hNle hszB hedgeB
    (bcgToBCT_treeRelSize_le hdC TD' hW'' hbagNe (hinter hconnC))
  let emb : Fin m → Fin (TD'.numNodes + C.card) := fun u =>
    if hu : u ∈ vs then bcgVarEmbed TD' ⟨vs.idxOf u, by have := List.idxOf_lt_length_of_mem hu; omega⟩
    else ⟨0, B.tree.pos⟩
  have hemb_eq : ∀ i : Fin C.card, emb (embC i) = bcgVarEmbed TD' i := fun i => by
    have hmem : embC i ∈ vs := List.getElem_mem (by have := i.isLt; omega)
    have hidx : vs.idxOf (embC i) = i.val := congrArg Fin.val
      (List.nodup_iff_injective_getElem.1 hvsNd
        (a₁ := ⟨vs.idxOf (embC i), List.idxOf_lt_length_of_mem hmem⟩)
        (a₂ := ⟨i.val, by have := i.isLt; omega⟩)
        (List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)))
    simp only [emb, hmem, ↓reduceDIte]; congr 1; exact Fin.ext hidx
  refine ⟨TD'.numNodes + C.card, bctVtree B.tree, compileBCT B, emb,
    bctVtree_isFull B.tree, hsmB, hncB, hneoB, hsatB, hvarsB, ?_, ?_, hb.1, hb.2⟩
  · intro u hu v hv heq
    rcases hembC_surj u hu with ⟨iu, rfl⟩; rcases hembC_surj v hv with ⟨iv, rfl⟩
    rw [hemb_eq iu, hemb_eq iv] at heq; rw [(bcgVarEmbed TD').injective heq]
  · intro σ
    have hsolEq : IsSolutionOn P C σ ↔ P_C.IsSolution (σ ∘ embC) :=
      ⟨fun h => ⟨fun i => h.1 (embC i) (hembC_mem i),
          fun i j hadj => h.2 (embC i) (hembC_mem i) (embC j) (hembC_mem j) hadj⟩,
        fun h => ⟨fun u hu => by rcases hembC_surj u hu with ⟨iu, rfl⟩; exact h.1 iu,
          fun u hu v hv hadj => by
            rcases hembC_surj u hu with ⟨iu, rfl⟩; rcases hembC_surj v hv with ⟨iv, rfl⟩; exact h.2 iu iv hadj⟩⟩
    rw [hsolEq, lemma27_bcg_to_bct_correct P_C TD' (σ ∘ embC)]
    exact ⟨fun ⟨σB, hsolB, hprojB⟩ => ⟨σB, (hevalB σB).2 hsolB, fun u hu => by
        rcases hembC_surj u hu with ⟨iu, rfl⟩; rw [hemb_eq iu]; exact hprojB iu⟩,
      fun ⟨σB, hevB, hprojB⟩ => ⟨σB, (hevalB σB).1 hevB, fun i => by
        rw [← hemb_eq i]; exact hprojB (embC i) (hembC_mem i)⟩⟩

private theorem compileCompList {m d tw : Nat} (P : BinaryCSP m) (hd : P.DomBounded d)
    (hd1 : 1 ≤ d) (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1)
    (hsol0 : ∃ σ₀, P.IsSolution σ₀) :
    ∀ (Cs : List (Finset (Fin m))),
      Cs ≠ [] → Cs.Nodup → (∀ C ∈ Cs, C ∈ connectedComps (cspGraph P) Finset.univ) →
      let U := Cs.foldr (· ∪ ·) ∅
      ∃ (M : Nat) (T : Vtree M) (D : MVNNF M) (emb : Fin m → Fin M),
        T.IsFull ∧ MVIsSmoothSDNNF T D ∧ MVNoConst D ∧ MVNonEmptyOr D ∧ MVAllSat D ∧
        mvVarsNNF D = Finset.univ ∧ (∀ u ∈ U, ∀ v ∈ U, emb u = emb v → u = v) ∧
        (∀ σ : Fin m → Nat, IsSolutionOn P U σ ↔
          ∃ σM : Fin M → Nat, mvEval D σM = true ∧ ∀ u ∈ U, σM (emb u) = σ u) ∧
        D.size ≤ 6 * U.card * d ^ (tw + 1) ∧ D.numEdges ≤ 6 * U.card * d ^ (2 * tw + 1) := by
  intro Cs
  induction Cs with
  | nil => intro hne; exact False.elim (hne rfl)
  | cons C rest ih =>
    intro _ hnd hmem
    rw [List.nodup_cons] at hnd
    have hCmem : C ∈ connectedComps (cspGraph P) Finset.univ := hmem C (List.mem_cons_self ..)
    have hCspec := mem_connectedComps_spec hCmem
    have hCcard : 1 ≤ C.card := Finset.card_pos.2 hCspec.1
    have hD1 : 1 ≤ d ^ (tw + 1) := Nat.one_le_pow _ _ hd1
    have hE1 : 1 ≤ d ^ (2 * tw + 1) := Nat.one_le_pow _ _ hd1
    rcases compileOneComponent P hd TD htw hsol0 hCmem with
      ⟨M₁, T₁, D₁, emb₁, hT₁, hsm₁, hnc₁, hneo₁, hsat₁, hvars₁, hinj₁, heval₁, hsz₁, hedge₁⟩
    cases rest with
    | nil =>
      have hU : ([C].foldr (· ∪ ·) ∅) = C := by simp
      refine ⟨M₁, T₁, D₁, emb₁, hT₁, hsm₁, hnc₁, hneo₁, hsat₁, hvars₁,
        by simpa [hU] using hinj₁, by simpa [hU] using heval₁, ?_, ?_⟩
      · rw [hU]
        have hsub : (6 * C.card - 2) * d ^ (tw + 1) + 2 * d ^ (tw + 1) = 6 * C.card * d ^ (tw + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        linarith
      · rw [hU]; exact le_trans hedge₁ (Nat.mul_le_mul_right _ (by omega))
    | cons C₂ tail =>
      let rest' := C₂ :: tail
      let U₂ := rest'.foldr (· ∪ ·) ∅
      rcases ih (by simp) hnd.2 (fun X hX => hmem X (List.mem_cons_of_mem _ hX)) with
        ⟨M₂, T₂, D₂, emb₂, hT₂, hsm₂, hnc₂, hneo₂, hsat₂, hvars₂, hinj₂, heval₂, hsz₂, hedge₂⟩
      have hdisj : Disjoint C U₂ := by
        rw [Finset.disjoint_left]; intro u huC hu2
        rcases (mem_foldr_union_local rest' u).1 hu2 with ⟨X, hX, huX⟩
        exact Finset.disjoint_left.1
          (connectedComps_pairwiseDisjoint (cspGraph P) Finset.univ hCmem
            (hmem X (List.mem_cons_of_mem _ hX)) (fun heq => hnd.1 (heq ▸ hX)))
          huC huX
      have hUeq : ((C :: rest').foldr (· ∪ ·) ∅) = C ∪ U₂ := rfl
      have hcardU : (C ∪ U₂).card = C.card + U₂.card := Finset.card_union_of_disjoint hdisj
      rcases mvAndCombineSum_spec hT₁ hT₂ hsm₁ hsm₂ hnc₁ hnc₂ hneo₁ hneo₂ hsat₁ hsat₂ hvars₁ hvars₂ with
        ⟨hT, hsm, hnc, hneo, hsat, hvars, hevComb, hszC, hedgeC⟩
      let emb : Fin m → Fin (M₁ + M₂) := fun u =>
        if u ∈ C then finCastAddEmb M₁ M₂ (emb₁ u) else finNatAddEmb M₁ M₂ (emb₂ u)
      refine ⟨M₁ + M₂, vtreeCombine T₁ T₂, mvAndCombineSum D₁ D₂, emb,
        hT, hsm, hnc, hneo, hsat, hvars, ?_, ?_, ?_, ?_⟩
      · rw [hUeq]; intro u hu v hv heq
        by_cases huC : u ∈ C <;> by_cases hvC : v ∈ C <;> simp only [emb, huC, hvC, ↓reduceIte] at heq
        · exact hinj₁ u huC v hvC ((finCastAddEmb M₁ M₂).injective heq)
        · have := congrArg Fin.val heq; simp at this; have := (emb₁ u).isLt; omega
        · have := congrArg Fin.val heq; simp at this; have := (emb₁ v).isLt; omega
        · exact hinj₂ u ((Finset.mem_union.1 hu).resolve_left huC) v
            ((Finset.mem_union.1 hv).resolve_left hvC) ((finNatAddEmb M₁ M₂).injective heq)
      · rw [hUeq]; intro σ
        have hsplit : IsSolutionOn P (C ∪ U₂) σ ↔ IsSolutionOn P C σ ∧ IsSolutionOn P U₂ σ := by
          refine ⟨fun h => ⟨⟨fun u hu => h.1 u (Finset.mem_union_left _ hu),
              fun u hu v hv => h.2 u (Finset.mem_union_left _ hu) v (Finset.mem_union_left _ hv)⟩,
            ⟨fun u hu => h.1 u (Finset.mem_union_right _ hu),
              fun u hu v hv => h.2 u (Finset.mem_union_right _ hu) v (Finset.mem_union_right _ hv)⟩⟩,
            fun ⟨h1, h2⟩ => ⟨fun u hu => (Finset.mem_union.1 hu).elim (h1.1 u) (h2.1 u), fun u hu v hv hadj => ?_⟩⟩
          rcases Finset.mem_union.1 hu with huC | hu2 <;> rcases Finset.mem_union.1 hv with hvC | hv2
          · exact h1.2 u huC v hvC hadj
          · exact False.elim (Finset.disjoint_left.1 hdisj (hCspec.2.2.2 u huC v (Finset.mem_univ v) hadj) hv2)
          · have hadj' : (cspGraph P).adj v u = true := by show P.adj v u = true; rw [P.adj_symm]; exact hadj
            exact False.elim (Finset.disjoint_left.1 hdisj (hCspec.2.2.2 v hvC u (Finset.mem_univ u) hadj') hu2)
          · exact h2.2 u hu2 v hv2 hadj
        rw [hsplit, heval₁ σ, heval₂ σ]
        constructor
        · rintro ⟨⟨σ₁, hσ₁, hp₁⟩, ⟨σ₂, hσ₂, hp₂⟩⟩
          refine ⟨finAddAssign σ₁ σ₂,
            by rw [hevComb, finAddAssign_left, finAddAssign_right]; exact Bool.and_eq_true_iff.2 ⟨hσ₁, hσ₂⟩,
            fun u hu => ?_⟩
          by_cases huC : u ∈ C
          · simp only [emb, huC, ↓reduceIte]
            exact (congrFun (finAddAssign_left σ₁ σ₂) (emb₁ u)).trans (hp₁ u huC)
          · simp only [emb, huC, ↓reduceIte]
            exact (congrFun (finAddAssign_right σ₁ σ₂) (emb₂ u)).trans
              (hp₂ u ((Finset.mem_union.1 hu).resolve_left huC))
        · rintro ⟨σM, hσM, hpM⟩
          rw [hevComb, Bool.and_eq_true_iff] at hσM
          exact ⟨⟨σM ∘ finCastAddEmb M₁ M₂, hσM.1, fun u hu => by
              simpa [emb, hu] using hpM u (Finset.mem_union_left _ hu)⟩,
            ⟨σM ∘ finNatAddEmb M₁ M₂, hσM.2, fun u hu => by
              simpa [emb, show u ∉ C from fun hc => Finset.disjoint_left.1 hdisj hc hu] using
                hpM u (Finset.mem_union_right _ hu)⟩⟩
      · rw [hUeq, hcardU, hszC]
        have hsub : (6 * C.card - 2) * d ^ (tw + 1) + 2 * d ^ (tw + 1) = 6 * C.card * d ^ (tw + 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hdist : 6 * (C.card + U₂.card) * d ^ (tw + 1) =
            6 * C.card * d ^ (tw + 1) + 6 * U₂.card * d ^ (tw + 1) := by ring
        linarith
      · rw [hUeq, hcardU, hedgeC]
        have hsub : (6 * C.card - 2) * d ^ (2 * tw + 1) + 2 * d ^ (2 * tw + 1) =
            6 * C.card * d ^ (2 * tw + 1) := by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        have hdist : 6 * (C.card + U₂.card) * d ^ (2 * tw + 1) =
            6 * C.card * d ^ (2 * tw + 1) + 6 * U₂.card * d ^ (2 * tw + 1) := by ring
        linarith

/-- **Theorem 23 (`Kučera 2023`, Section 5, general connected/disconnected statement):** Every BCG
constraint `(x, P)` on `m` variables (`n > 0` original variables `orig : Fin n ↪ Fin m`) with
domain bound `d` and tree decomposition `TD` of width at most `tw + 1` is represented by a smooth
structured DNNF `D` respecting a full v-tree `T'` with at most `6 * m * d ^ (tw + 1) + 1` nodes
and at most `6 * m * d ^ (2 * tw + 1)` edges. -/
theorem theorem23_bcg_to_sdnnf {n m d tw : Nat} (hn : 0 < n) (orig : Fin n ↪ Fin m)
    (P : BinaryCSP m) (hd : P.DomBounded d)
    (TD : TreeDecomp (cspGraph P) Finset.univ) (htw : TD.width ≤ tw + 1) :
    ∃ (T' : Vtree n) (D : MVNNF n),
      T'.IsFull ∧ MVIsSmoothSDNNF T' D ∧
      (∀ τ : Fin n → Nat, mvEval D τ = true ↔
        ∃ σ : Fin m → Nat, P.IsSolution σ ∧ ∀ j : Fin n, σ (orig j) = τ j) ∧
      D.size ≤ 6 * m * d ^ (tw + 1) + 1 ∧ D.numEdges ≤ 6 * m * d ^ (2 * tw + 1) := by
  by_cases hsol : ∃ σ, P.IsSolution σ
  · rcases hsol with ⟨σ₀, hσ₀⟩
    have hd1 : 1 ≤ d :=
      le_trans (Finset.card_pos.2 ⟨σ₀ (orig ⟨0, hn⟩), hσ₀.1 (orig ⟨0, hn⟩)⟩) (hd (orig ⟨0, hn⟩))
    let Cs := (connectedComps (cspGraph P) Finset.univ).toList
    have hCsNe : Cs ≠ [] := fun hemp => by
      have h0 : compOf (cspGraph P) Finset.univ (orig ⟨0, hn⟩) ∈ Cs :=
        Finset.mem_toList.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [hemp] at h0; cases h0
    have hUuniv : Cs.foldr (· ∪ ·) ∅ = Finset.univ := by
      ext u; simp only [mem_foldr_union_local, Finset.mem_univ, iff_true]
      exact ⟨compOf (cspGraph P) Finset.univ u,
        Finset.mem_toList.2 (Finset.mem_image_of_mem _ (Finset.mem_univ u)),
        self_mem_compOf (cspGraph P) (Finset.mem_univ u)⟩
    rcases compileCompList P hd hd1 TD htw ⟨σ₀, hσ₀⟩ Cs hCsNe (Finset.nodup_toList _)
        (fun _ hC => Finset.mem_toList.1 hC) with
      ⟨M, T, D_all, emb, hTfull, hsm, hnc, hneo, hsat, hvars, hinj, heval, hsz, hedge⟩
    rw [hUuniv] at hinj heval hsz hedge
    have hcardUniv : (Finset.univ : Finset (Fin m)).card = m := by simp
    rw [hcardUniv] at hsz hedge
    let embAll : Fin m ↪ Fin M := ⟨emb, fun u v h => hinj u (Finset.mem_univ u) v (Finset.mem_univ v) h⟩
    let orig' : Fin n ↪ Fin M := orig.trans embAll
    have hT'full := (restrictVtreeToOrig_spec hn orig' hTfull).1
    have hF := forgetLoop_spec hn orig' hTfull hsm hnc hneo hsat D_all.nodes.length (Nat.le_refl _)
    have hrSpec := hF.spec D_all.root hsm.1.1.1
    have hSroot : (Finset.univ.filter fun j : Fin n =>
        orig' j ∈ mvVarsAt D_all.nodes D_all.root) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change orig' j ∈ mvVarsNNF D_all; rw [hvars]; exact Finset.mem_univ _
    have hneRoot : (Finset.univ : Finset (Fin n)) ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.1 ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    cases hmR : (forgetLoop D_all orig' D_all.nodes.length).2.getD D_all.root none with
    | none => exact False.elim (hneRoot (hSroot ▸ hrSpec.1.1 hmR))
    | some r' =>
      rcases hrSpec.2 r' hmR with ⟨hr'Lt, _, hr'E⟩
      have hDeq : forgetVarsMVNNF D_all orig' =
          ⟨(forgetLoop D_all orig' D_all.nodes.length).1, r'⟩ := by
        dsimp only [forgetVarsMVNNF]; rw [hmR]
      have harLe := hF.arityLe; rw [List.take_length] at harLe
      refine ⟨restrictVtreeToOrig hn orig' T, forgetVarsMVNNF D_all orig', hT'full, ?_, ?_, ?_, ?_⟩
      · rw [hDeq]
        exact ⟨⟨⟨hr'Lt, hF.inv.wf⟩, hF.inv.bin, ⟨hT'full.1, hF.inv.respL, hF.inv.respA⟩⟩, hF.inv.smooth⟩
      · intro τ; rw [hDeq, mvEval, hr'E τ]; simp only [hSroot, Finset.mem_univ, forall_true_left]
        exact ⟨fun ⟨σM, hσM, hprojM⟩ => ⟨fun i => σM (emb i),
            (isSolutionOn_univ_iff P _).1 ((heval _).2 ⟨σM, hσM, fun _ _ => rfl⟩), fun j => hprojM j⟩,
          fun ⟨σ, hσ, hproj⟩ => by
            rcases (heval σ).1 ((isSolutionOn_univ_iff P σ).2 hσ) with ⟨σM, hσM, hprojM⟩
            exact ⟨σM, hσM, fun j => (hprojM (orig j) (Finset.mem_univ _)).trans (hproj j)⟩⟩
      · rw [hDeq]; exact le_trans hF.accLen (le_trans hsz (Nat.le_succ _))
      · rw [hDeq]; exact le_trans harLe hedge
  · let T' := restrictVtreeToOrig hn (orig.trans (bcgVarEmbed TD)) (bctVtree (bcgToBCT P TD).tree)
    have hT'full := (restrictVtreeToOrig_spec hn (orig.trans (bcgVarEmbed TD))
      (bctVtree_isFull (bcgToBCT P TD).tree)).1
    refine ⟨T', MVNNF.constDAG n false, hT'full, (constDAG_isSmoothSDNNF hT'full.1 false).1,
      fun τ => ⟨fun h => by simp [MVNNF.constDAG, mvEval, mvEvalAt] at h,
        fun ⟨σ, hσ, _⟩ => False.elim (hsol ⟨σ, hσ⟩)⟩,
      by simp [MVNNF.constDAG, MVNNF.size],
      by simp [MVNNF.constDAG, MVNNF.numEdges, MVNNFNode.arity]⟩

end PNP.Kucera23TreewidthBCGCompilationTheorem

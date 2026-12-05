/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import PNP.Bryant86OBDDCore

/-!
# Bryant (`1986`) ROBDD Canonicity, Exact Level-Width & Memoized `APPLY`/`RESTRICT`/`#SAT`

This module formalizes the core structural and algorithmic theorems of Randal E. Bryant,
*"Graph-Based Algorithms for Boolean Function Manipulation"* (*IEEE Transactions on Computers*
C-35(8):677–691, August 1986, `doi:10.1109/tc.1986.1676819`):

1. **Flagship Theorem 1 — Bryant's Canonicity Theorem (`bryant86_robdd_canonicity`):**
   - Semantics uniquely identifies vertices inside any reduced table (`reduced_evalNode_inj`).
   - Any two Reduced Ordered BDDs (`IsReduced π G₁`, `IsReduced π G₂`) under the same variable
     ordering `π : Equiv.Perm (Fin n)` compute the same Boolean function iff there is a **unique**
     rooted labeled DAG isomorphism `φ : Fin G₁.size ≃ Fin G₂.size` (`IsGraphIso G₁ G₂ φ`).
   - Immediate `O(1)` corollaries: exact size equality (`robdd_size_eq_of_eval_eq`), shared-table
     equivalence by index equality (`robdd_shared_equiv_iff_root_eq`), and constant-time tautology
     and unsatisfiability characterizations (`robdd_tautology_iff`, `robdd_unsat_iff`).
2. **Exact Level-Width & Myhill–Nerode / Fooling-Set Lower Bound:**
   - Prefix cofactors `cofactor π f k α` and `walkPrefix π G k α`.
   - **`bryant86_level_width_eq_subfunctions`:** For any ROBDD `G`, the number of internal nodes
     testing `π k` equals the exact number of distinct prefix cofactors at level `k` depending
     essentially on `π k`, yielding `robdd_size_eq_sinks_add_sum_essential`.
   - **`obdd_size_ge_distinct_cofactors` & `robdd_size_ge_distinct_cofactors`:** Across any cut
     `k ≤ n`, every well-ordered OBDD (reduced or unreduced) has at least as many vertices as
     distinct cofactors of `evalOBDD G` at cut `k`.
3. **Flagship Theorem 2 — Memoized `APPLY`, `RESTRICT`, and `#SAT`:**
   - Constructive memoized `bddApply op π G₁ G₂` computing `op (evalOBDD G₁) (evalOBDD G₂)`,
     proved reduced (`bddApply_isReduced`) with provable `O(|G₁| · |G₂|)` node count, cache-miss
     count (`≤ G₁.size * G₂.size`), and total recursive call count (`≤ 2 * G₁.size * G₂.size + 1`)
     (`bryant86_apply_poly_size`).
   - Constructive memoized `bddRestrict π G v val` (`O(|G|)` calls and nodes, reduced output).
   - Constructive memoized `#SAT` model counter `bddSatCount π G` executing in `O(|G|)` calls and
     proved exact: `bddSatCount π G = #{x : Fin n → Bool | evalOBDD G x = true}`
     (`bryant86_satCount_eq_card`).
-/

namespace PNP.Bryant86CanonicityAndApplyCore

open PNP.Bryant86OBDDCore

/-! ## Section 1: Essential Variable Dependence & Semantics Injectivity on Reduced Tables -/

/-- A Boolean function `f` depends essentially on variable `v` iff flipping `v` changes `f` on
some input assignment. -/
def DependsOn {n : Nat} (f : (Fin n → Bool) → Bool) (v : Fin n) : Prop :=
  ∃ x : Fin n → Bool, f (Function.update x v false) ≠ f (Function.update x v true)

/-- Evaluating a branch node at `Function.update x v false` equals evaluating its `lo` child at `x`. -/
theorem evalNode_branch_update_false {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length) {v : Fin n} {lo hi : Nat}
    (hnd : nodes[u] = .branch v lo hi) (x : Fin n → Bool) :
    evalNode nodes u (Function.update x v false) = evalNode nodes lo x := by
  have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
  have hchild := hwo u hu v lo hi hnd
  rw [evalNode_branch hwo hget (Function.update x v false)]
  simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte]
  refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes lo) lo hchild.1
    (Function.update x v false) x (Nat.le_refl _) ?_
  intro j hj
  have hne : j ≠ v := by
    intro heq
    subst heq
    omega
  exact Function.update_of_ne hne false x

/-- Evaluating a branch node at `Function.update x v true` equals evaluating its `hi` child at `x`. -/
theorem evalNode_branch_update_true {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length) {v : Fin n} {lo hi : Nat}
    (hnd : nodes[u] = .branch v lo hi) (x : Fin n → Bool) :
    evalNode nodes u (Function.update x v true) = evalNode nodes hi x := by
  have hget : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
  have hchild := hwo u hu v lo hi hnd
  rw [evalNode_branch hwo hget (Function.update x v true)]
  simp only [Function.update_self, ↓reduceIte]
  refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes hi) hi hchild.2.1
    (Function.update x v true) x (Nat.le_refl _) ?_
  intro j hj
  have hne : j ≠ v := by
    intro heq
    subst heq
    omega
  exact Function.update_of_ne hne true x

/-- A vertex of `π`-rank strictly greater than `(π.symm v).val` does not depend on `v`. -/
theorem evalNode_update_of_rank_gt {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u : Nat} (hu : u < nodes.length) {v : Fin n}
    (hgt : (π.symm v).val < idxRank π nodes u) (x : Fin n → Bool) (b : Bool) :
    evalNode nodes u (Function.update x v b) = evalNode nodes u x := by
  refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes u) u hu
    (Function.update x v b) x (Nat.le_refl _) ?_
  intro j hj
  have hne : j ≠ v := by
    intro heq
    subst heq
    omega
  exact Function.update_of_ne hne b x

/-- In a reduced node table (`WellOrderedNodes`, `NoRedundant`, `NoDuplicate`), distinct vertices
compute distinct Boolean functions. -/
theorem reduced_evalNode_inj_aux {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) (hnr : NoRedundant nodes) (hndup : NoDuplicate nodes) :
    ∀ (k u w : Nat) (_hu : u < nodes.length) (_hw : w < nodes.length),
      n - min (idxRank π nodes u) (idxRank π nodes w) ≤ k →
      evalNode nodes u = evalNode nodes w →
      u = w
  | 0, u, w, hu, hw, hk, hev => by
    have hlu := idxRank_le π nodes u
    have hlw := idxRank_le π nodes w
    have hru : idxRank π nodes u = n := by omega
    have hrw : idxRank π nodes w = n := by omega
    cases hnu : nodes[u] with
    | sink b₁ =>
      cases hnw : nodes[w] with
      | sink b₂ =>
        have hgu : nodes[u]? = some (.sink b₁) := by rw [List.getElem?_eq_getElem hu, hnu]
        have hgw : nodes[w]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hw, hnw]
        have hb : b₁ = b₂ := by
          have hx := congrFun hev (fun _ => false)
          rw [evalNode_sink nodes u b₁ hgu, evalNode_sink nodes w b₂ hgw] at hx
          exact hx
        subst hb
        exact hndup u w hu hw (by rw [hnu, hnw])
      | branch v _ _ =>
        rw [idxRank_getElem π nodes w hw, hnw] at hrw
        have hlt := (π.symm v).isLt
        simp [nodeRank] at hrw
        omega
    | branch v _ _ =>
      rw [idxRank_getElem π nodes u hu, hnu] at hru
      have hlt := (π.symm v).isLt
      simp [nodeRank] at hru
      omega
  | k + 1, u, w, hu, hw, hk, hev => by
    cases hnu : nodes[u] with
    | sink b₁ =>
      cases hnw : nodes[w] with
      | sink b₂ =>
        have hgu : nodes[u]? = some (.sink b₁) := by rw [List.getElem?_eq_getElem hu, hnu]
        have hgw : nodes[w]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hw, hnw]
        have hb : b₁ = b₂ := by
          have hx := congrFun hev (fun _ => false)
          rw [evalNode_sink nodes u b₁ hgu, evalNode_sink nodes w b₂ hgw] at hx
          exact hx
        subst hb
        exact hndup u w hu hw (by rw [hnu, hnw])
      | branch v₂ lo₂ hi₂ =>
        have hc₂ := hwo w hw v₂ lo₂ hi₂ hnw
        have hgu : nodes[u]? = some (.sink b₁) := by rw [List.getElem?_eq_getElem hu, hnu]
        have hlo_hi : evalNode nodes lo₂ = evalNode nodes hi₂ := by
          funext x
          have hf := congrFun hev (Function.update x v₂ false)
          have ht := congrFun hev (Function.update x v₂ true)
          rw [evalNode_sink nodes u b₁ hgu, evalNode_branch_update_false hwo hw hnw] at hf
          rw [evalNode_sink nodes u b₁ hgu, evalNode_branch_update_true hwo hw hnw] at ht
          exact hf.symm.trans ht
        rw [idxRank_getElem π nodes u hu, hnu, idxRank_getElem π nodes w hw, hnw] at hk
        simp only [nodeRank] at hk
        have hlt := (π.symm v₂).isLt
        have heq := reduced_evalNode_inj_aux hwo hnr hndup k lo₂ hi₂ hc₂.1 hc₂.2.1 (by omega) hlo_hi
        exact False.elim (hnr w hw v₂ lo₂ hi₂ hnw heq)
    | branch v₁ lo₁ hi₁ =>
      cases hnw : nodes[w] with
      | sink b₂ =>
        have hc₁ := hwo u hu v₁ lo₁ hi₁ hnu
        have hgw : nodes[w]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hw, hnw]
        have hlo_hi : evalNode nodes lo₁ = evalNode nodes hi₁ := by
          funext x
          have hf := congrFun hev (Function.update x v₁ false)
          have ht := congrFun hev (Function.update x v₁ true)
          rw [evalNode_branch_update_false hwo hu hnu, evalNode_sink nodes w b₂ hgw] at hf
          rw [evalNode_branch_update_true hwo hu hnu, evalNode_sink nodes w b₂ hgw] at ht
          exact hf.trans ht.symm
        rw [idxRank_getElem π nodes u hu, hnu, idxRank_getElem π nodes w hw, hnw] at hk
        simp only [nodeRank] at hk
        have hlt := (π.symm v₁).isLt
        have heq := reduced_evalNode_inj_aux hwo hnr hndup k lo₁ hi₁ hc₁.1 hc₁.2.1 (by omega) hlo_hi
        exact False.elim (hnr u hu v₁ lo₁ hi₁ hnu heq)
      | branch v₂ lo₂ hi₂ =>
        have hc₁ := hwo u hu v₁ lo₁ hi₁ hnu
        have hc₂ := hwo w hw v₂ lo₂ hi₂ hnw
        rw [idxRank_getElem π nodes u hu, hnu, idxRank_getElem π nodes w hw, hnw] at hk
        simp only [nodeRank] at hk
        by_cases hlt12 : (π.symm v₁).val < (π.symm v₂).val
        · have hlo_hi : evalNode nodes lo₁ = evalNode nodes hi₁ := by
            funext x
            have hf := congrFun hev (Function.update x v₁ false)
            have ht := congrFun hev (Function.update x v₁ true)
            rw [evalNode_branch_update_false hwo hu hnu] at hf
            rw [evalNode_branch_update_true hwo hu hnu] at ht
            have hrw : (π.symm v₁).val < idxRank π nodes w := by
              rw [idxRank_getElem π nodes w hw, hnw]; exact hlt12
            rw [evalNode_update_of_rank_gt hwo hw hrw] at hf ht
            exact hf.trans ht.symm
          have heq := reduced_evalNode_inj_aux hwo hnr hndup k lo₁ hi₁ hc₁.1 hc₁.2.1
            (by omega) hlo_hi
          exact False.elim (hnr u hu v₁ lo₁ hi₁ hnu heq)
        · by_cases hlt21 : (π.symm v₂).val < (π.symm v₁).val
          · have hlo_hi : evalNode nodes lo₂ = evalNode nodes hi₂ := by
              funext x
              have hf := congrFun hev (Function.update x v₂ false)
              have ht := congrFun hev (Function.update x v₂ true)
              rw [evalNode_branch_update_false hwo hw hnw] at hf
              rw [evalNode_branch_update_true hwo hw hnw] at ht
              have hru : (π.symm v₂).val < idxRank π nodes u := by
                rw [idxRank_getElem π nodes u hu, hnu]; exact hlt21
              rw [evalNode_update_of_rank_gt hwo hu hru] at hf ht
              exact hf.symm.trans ht
            have heq := reduced_evalNode_inj_aux hwo hnr hndup k lo₂ hi₂ hc₂.1 hc₂.2.1
              (by omega) hlo_hi
            exact False.elim (hnr w hw v₂ lo₂ hi₂ hnw heq)
          · have hv_eq : v₁ = v₂ := by
              apply π.symm.injective
              exact Fin.ext (by omega)
            subst hv_eq
            have hlo_ev : evalNode nodes lo₁ = evalNode nodes lo₂ := by
              funext x
              have hf := congrFun hev (Function.update x v₁ false)
              rw [evalNode_branch_update_false hwo hu hnu,
                  evalNode_branch_update_false hwo hw hnw] at hf
              exact hf
            have hhi_ev : evalNode nodes hi₁ = evalNode nodes hi₂ := by
              funext x
              have ht := congrFun hev (Function.update x v₁ true)
              rw [evalNode_branch_update_true hwo hu hnu,
                  evalNode_branch_update_true hwo hw hnw] at ht
              exact ht
            have hlo_eq := reduced_evalNode_inj_aux hwo hnr hndup k lo₁ lo₂ hc₁.1 hc₂.1
              (by omega) hlo_ev
            have hhi_eq := reduced_evalNode_inj_aux hwo hnr hndup k hi₁ hi₂ hc₁.2.1 hc₂.2.1
              (by omega) hhi_ev
            subst hlo_eq hhi_eq
            exact hndup u w hu hw (by rw [hnu, hnw])

/-- **Shared-Table `O(1)` Equivalence:** in any reduced node table, two vertices compute the same
Boolean function iff they are the exact same vertex index. -/
theorem robdd_shared_equiv_iff_root_eq {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) (hnr : NoRedundant nodes) (hndup : NoDuplicate nodes)
    {u w : Nat} (hu : u < nodes.length) (hw : w < nodes.length) :
    evalNode nodes u = evalNode nodes w ↔ u = w :=
  ⟨fun h => reduced_evalNode_inj_aux hwo hnr hndup n u w hu hw (by omega) h,
   fun h => by subst h; rfl⟩

/-- Every internal branch vertex in a reduced table depends essentially on its tested variable `v`. -/
theorem reduced_branch_dependsOn {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) (hnr : NoRedundant nodes) (hndup : NoDuplicate nodes)
    {u : Nat} (hu : u < nodes.length) {v : Fin n} {lo hi : Nat}
    (hnd : nodes[u] = .branch v lo hi) :
    DependsOn (evalNode nodes u) v := by
  have hc := hwo u hu v lo hi hnd
  have hne_idx : lo ≠ hi := hnr u hu v lo hi hnd
  have hne_fn : evalNode nodes lo ≠ evalNode nodes hi := fun heq =>
    hne_idx ((robdd_shared_equiv_iff_root_eq hwo hnr hndup hc.1 hc.2.1).mp heq)
  have hex : ∃ x, evalNode nodes lo x ≠ evalNode nodes hi x := by
    by_contra hall
    push Not at hall
    exact hne_fn (funext hall)
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, ?_⟩
  rw [evalNode_branch_update_false hwo hu hnd x, evalNode_branch_update_true hwo hu hnd x]
  exact hx

/-- Two vertices in possibly different reduced tables that compute the same Boolean function must
have the same node kind, identical sink value or tested variable, and semantically equivalent
`lo`/`hi` children. -/
theorem reduced_match_node {n : Nat} {π : Equiv.Perm (Fin n)}
    {nodes₁ nodes₂ : List (BDDNode n)}
    (hwo₁ : WellOrderedNodes π nodes₁) (hnr₁ : NoRedundant nodes₁) (hndup₁ : NoDuplicate nodes₁)
    (hwo₂ : WellOrderedNodes π nodes₂) (hnr₂ : NoRedundant nodes₂) (hndup₂ : NoDuplicate nodes₂)
    {u₁ u₂ : Nat} (hu₁ : u₁ < nodes₁.length) (hu₂ : u₂ < nodes₂.length)
    (hev : evalNode nodes₁ u₁ = evalNode nodes₂ u₂) :
    (∀ b, nodes₁[u₁] = .sink b → nodes₂[u₂] = .sink b) ∧
    (∀ v₁ lo₁ hi₁, nodes₁[u₁] = .branch v₁ lo₁ hi₁ →
      ∃ lo₂ hi₂, nodes₂[u₂] = .branch v₁ lo₂ hi₂ ∧
        evalNode nodes₁ lo₁ = evalNode nodes₂ lo₂ ∧
        evalNode nodes₁ hi₁ = evalNode nodes₂ hi₂) := by
  constructor
  · intro b hnd₁
    have hgu₁ : nodes₁[u₁]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu₁, hnd₁]
    cases hnd₂ : nodes₂[u₂] with
    | sink b₂ =>
      have hgu₂ : nodes₂[u₂]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hu₂, hnd₂]
      have hb : b = b₂ := by
        have hx := congrFun hev (fun _ => false)
        rw [evalNode_sink nodes₁ u₁ b hgu₁, evalNode_sink nodes₂ u₂ b₂ hgu₂] at hx
        exact hx
      rw [hb]
    | branch v₂ lo₂ hi₂ =>
      obtain ⟨x, hx⟩ := reduced_branch_dependsOn hwo₂ hnr₂ hndup₂ hu₂ hnd₂
      have hf := congrFun hev (Function.update x v₂ false)
      have ht := congrFun hev (Function.update x v₂ true)
      rw [evalNode_sink nodes₁ u₁ b hgu₁] at hf ht
      exact False.elim (hx (hf.symm.trans ht))
  · intro v₁ lo₁ hi₁ hnd₁
    cases hnd₂ : nodes₂[u₂] with
    | sink b₂ =>
      have hgu₂ : nodes₂[u₂]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hu₂, hnd₂]
      obtain ⟨x, hx⟩ := reduced_branch_dependsOn hwo₁ hnr₁ hndup₁ hu₁ hnd₁
      have hf := congrFun hev (Function.update x v₁ false)
      have ht := congrFun hev (Function.update x v₁ true)
      rw [evalNode_sink nodes₂ u₂ b₂ hgu₂] at hf ht
      exact False.elim (hx (hf.trans ht.symm))
    | branch v₂ lo₂ hi₂ =>
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        have hrank_ne : (π.symm v₁).val ≠ (π.symm v₂).val := fun h =>
          hne (π.symm.injective (Fin.ext h))
        rcases Nat.lt_or_gt_of_ne hrank_ne with hlt | hgt
        · obtain ⟨x, hx⟩ := reduced_branch_dependsOn hwo₁ hnr₁ hndup₁ hu₁ hnd₁
          have hf := congrFun hev (Function.update x v₁ false)
          have ht := congrFun hev (Function.update x v₁ true)
          have hrk : (π.symm v₁).val < idxRank π nodes₂ u₂ := by
            rw [idxRank_getElem π nodes₂ u₂ hu₂, hnd₂]; exact hlt
          rw [evalNode_update_of_rank_gt hwo₂ hu₂ hrk] at hf ht
          exact hx (hf.trans ht.symm)
        · obtain ⟨x, hx⟩ := reduced_branch_dependsOn hwo₂ hnr₂ hndup₂ hu₂ hnd₂
          have hf := congrFun hev (Function.update x v₂ false)
          have ht := congrFun hev (Function.update x v₂ true)
          have hrk : (π.symm v₂).val < idxRank π nodes₁ u₁ := by
            rw [idxRank_getElem π nodes₁ u₁ hu₁, hnd₁]; exact hgt
          rw [evalNode_update_of_rank_gt hwo₁ hu₁ hrk] at hf ht
          exact hx (hf.symm.trans ht)
      subst hv_eq
      refine ⟨lo₂, hi₂, rfl, ?_, ?_⟩
      · funext x
        have hf := congrFun hev (Function.update x v₁ false)
        rw [evalNode_branch_update_false hwo₁ hu₁ hnd₁,
            evalNode_branch_update_false hwo₂ hu₂ hnd₂] at hf
        exact hf
      · funext x
        have ht := congrFun hev (Function.update x v₁ true)
        rw [evalNode_branch_update_true hwo₁ hu₁ hnd₁,
            evalNode_branch_update_true hwo₂ hu₂ hnd₂] at ht
        exact ht

/-! ## Section 2: Flagship Theorem 1 — Bryant's ROBDD Canonicity Theorem (1986, Theorem 1) -/

/-- Rooted labeled DAG isomorphism between two concrete OBDDs `G₁` and `G₂`. -/
structure IsGraphIso {n : Nat} (G₁ G₂ : OBDD n) (φ : Fin G₁.size ≃ Fin G₂.size) : Prop where
  -- Maps the root of `G₁` to the root of `G₂`.
  map_root : ∀ h₁ : G₁.root < G₁.size, (φ ⟨G₁.root, h₁⟩).val = G₂.root
  -- Preserves terminal sink vertices and their Boolean labels.
  map_sink : ∀ (u : Fin G₁.size) (b : Bool),
    G₁.nodes[u.val] = .sink b → G₂.nodes[(φ u).val] = .sink b
  -- Preserves internal branch vertices, their tested variable, and their `lo`/`hi` edges.
  map_branch : ∀ (u : Fin G₁.size) (v : Fin n) (lo hi : Nat)
    (hlo : lo < G₁.size) (hhi : hi < G₁.size),
    G₁.nodes[u.val] = .branch v lo hi →
    G₂.nodes[(φ u).val] = .branch v (φ ⟨lo, hlo⟩).val (φ ⟨hi, hhi⟩).val

/-- Any rooted labeled DAG isomorphism between well-ordered OBDDs preserves vertex evaluation. -/
theorem isGraphIso_evalNode {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : OBDD n}
    (hwo₁ : WellOrdered π G₁) (hwo₂ : WellOrdered π G₂)
    {φ : Fin G₁.size ≃ Fin G₂.size} (hiso : IsGraphIso G₁ G₂ φ) :
    ∀ (k : Nat) (u : Fin G₁.size) (x : Fin n → Bool),
      n - idxRank π G₁.nodes u.val ≤ k →
      evalNode G₂.nodes (φ u).val x = evalNode G₁.nodes u.val x
  | 0, u, x, hk => by
    have hu : u.val < G₁.nodes.length := u.isLt
    have hφu : (φ u).val < G₂.nodes.length := (φ u).isLt
    have hle := idxRank_le π G₁.nodes u.val
    have hrk : idxRank π G₁.nodes u.val = n := by omega
    cases hnd : G₁.nodes[u.val]'hu with
    | sink b =>
      have h₂ := hiso.map_sink u b hnd
      have hg₁ : G₁.nodes[u.val]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hg₂ : G₂.nodes[(φ u).val]? = some (.sink b) := by rw [List.getElem?_eq_getElem hφu, h₂]
      rw [evalNode_sink _ _ b hg₂, evalNode_sink _ _ b hg₁]
    | branch v _ _ =>
      rw [idxRank_getElem π G₁.nodes u.val hu, hnd] at hrk
      have hv := (π.symm v).isLt
      simp [nodeRank] at hrk
      omega
  | k + 1, u, x, hk => by
    have hu : u.val < G₁.nodes.length := u.isLt
    have hφu : (φ u).val < G₂.nodes.length := (φ u).isLt
    cases hnd : G₁.nodes[u.val]'hu with
    | sink b =>
      have h₂ := hiso.map_sink u b hnd
      have hg₁ : G₁.nodes[u.val]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      have hg₂ : G₂.nodes[(φ u).val]? = some (.sink b) := by rw [List.getElem?_eq_getElem hφu, h₂]
      rw [evalNode_sink _ _ b hg₂, evalNode_sink _ _ b hg₁]
    | branch v lo hi =>
      have hc := hwo₁.nodes_wo u.val hu v lo hi hnd
      have h₂ := hiso.map_branch u v lo hi hc.1 hc.2.1 hnd
      have hg₁ : G₁.nodes[u.val]? = some (.branch v lo hi) := by
        rw [List.getElem?_eq_getElem hu, hnd]
      have hg₂ : G₂.nodes[(φ u).val]? =
          some (.branch v (φ ⟨lo, hc.1⟩).val (φ ⟨hi, hc.2.1⟩).val) := by
        rw [List.getElem?_eq_getElem hφu, h₂]
      rw [evalNode_branch hwo₂.nodes_wo hg₂, evalNode_branch hwo₁.nodes_wo hg₁]
      have hru : idxRank π G₁.nodes u.val = (π.symm v).val := by
        rw [idxRank_getElem π G₁.nodes u.val hu, hnd]; rfl
      rw [hru] at hk
      cases x v
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isGraphIso_evalNode hwo₁ hwo₂ hiso k ⟨lo, hc.1⟩ x (by dsimp only; have := hc.2.2.1; omega)
      · simp only [↓reduceIte]
        exact isGraphIso_evalNode hwo₁ hwo₂ hiso k ⟨hi, hc.2.1⟩ x (by dsimp only; have := hc.2.2.2; omega)

/-- Any vertex reachable from the root of a reduced OBDD `G₁` has a semantically equivalent vertex
in any semantically equivalent reduced OBDD `G₂`. -/
theorem exists_equiv_node_of_reachable {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : OBDD n}
    (h₁ : IsReduced π G₁) (h₂ : IsReduced π G₂) (hev : evalOBDD G₁ = evalOBDD G₂)
    {u₁ : Nat} (hreach : Reachable G₁.nodes G₁.root u₁) :
    ∃ (u₂ : Nat) (_hu₂ : u₂ < G₂.size), evalNode G₁.nodes u₁ = evalNode G₂.nodes u₂ := by
  induction hreach with
  | refl => exact ⟨G₂.root, h₂.wellOrdered.root_lt, hev⟩
  | @tail b c hrb hbc ih =>
    obtain ⟨b₂, hb₂, hbev⟩ := ih
    have hb_lt := (reachable_lt_and_rank_le h₁.wellOrdered.nodes_wo h₁.wellOrdered.root_lt hrb).1
    have hmatch := reduced_match_node
      h₁.wellOrdered.nodes_wo h₁.noRedundant h₁.noDuplicate
      h₂.wellOrdered.nodes_wo h₂.noRedundant h₂.noDuplicate hb_lt hb₂ hbev
    cases hbc with
    | lo hget =>
      rename_i v hi
      have hnd : G₁.nodes[b] = .branch v c hi := by
        rw [List.getElem?_eq_getElem hb_lt] at hget
        exact Option.some.inj hget
      obtain ⟨lo₂, hi₂, hnd₂, hlo_ev, _⟩ := hmatch.2 v c hi hnd
      have hc₂ := h₂.wellOrdered.nodes_wo b₂ hb₂ v lo₂ hi₂ hnd₂
      exact ⟨lo₂, hc₂.1, hlo_ev⟩
    | hi hget =>
      rename_i v lo
      have hnd : G₁.nodes[b] = .branch v lo c := by
        rw [List.getElem?_eq_getElem hb_lt] at hget
        exact Option.some.inj hget
      obtain ⟨lo₂, hi₂, hnd₂, _, hhi_ev⟩ := hmatch.2 v lo c hnd
      have hc₂ := h₂.wellOrdered.nodes_wo b₂ hb₂ v lo₂ hi₂ hnd₂
      exact ⟨hi₂, hc₂.2.1, hhi_ev⟩

/-- **Flagship Theorem 1 (Bryant's Canonicity Theorem, 1986 Theorem 1):**
Two Reduced Ordered BDDs `G₁`, `G₂` under the same variable ordering `π` compute the same Boolean
function iff there exists a **unique** rooted labeled DAG isomorphism `φ : Fin G₁.size ≃ Fin G₂.size`
between them. -/
theorem bryant86_robdd_canonicity {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : OBDD n}
    (h₁ : IsReduced π G₁) (h₂ : IsReduced π G₂) :
    evalOBDD G₁ = evalOBDD G₂ ↔ ∃! φ : Fin G₁.size ≃ Fin G₂.size, IsGraphIso G₁ G₂ φ := by
  constructor
  · intro hev
    have hfwd : ∀ u₁ : Fin G₁.size, ∃ u₂ : Fin G₂.size,
        evalNode G₁.nodes u₁.val = evalNode G₂.nodes u₂.val := by
      intro u₁
      obtain ⟨u₂, hu₂, heq⟩ := exists_equiv_node_of_reachable h₁ h₂ hev (h₁.allReachable u₁.val u₁.isLt)
      exact ⟨⟨u₂, hu₂⟩, heq⟩
    have hbwd : ∀ u₂ : Fin G₂.size, ∃ u₁ : Fin G₁.size,
        evalNode G₂.nodes u₂.val = evalNode G₁.nodes u₁.val := by
      intro u₂
      obtain ⟨u₁, hu₁, heq⟩ :=
        exists_equiv_node_of_reachable h₂ h₁ hev.symm (h₂.allReachable u₂.val u₂.isLt)
      exact ⟨⟨u₁, hu₁⟩, heq⟩
    choose f hf using hfwd
    choose g hg using hbwd
    have hfg : Function.LeftInverse g f := by
      intro u₁
      have heq : evalNode G₁.nodes (g (f u₁)).val = evalNode G₁.nodes u₁.val :=
        (hg (f u₁)).symm.trans (hf u₁).symm
      exact Fin.ext ((robdd_shared_equiv_iff_root_eq h₁.wellOrdered.nodes_wo h₁.noRedundant
        h₁.noDuplicate (g (f u₁)).isLt u₁.isLt).mp heq)
    have hgf : Function.RightInverse g f := by
      intro u₂
      have heq : evalNode G₂.nodes (f (g u₂)).val = evalNode G₂.nodes u₂.val :=
        (hf (g u₂)).symm.trans (hg u₂).symm
      exact Fin.ext ((robdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noRedundant
        h₂.noDuplicate (f (g u₂)).isLt u₂.isLt).mp heq)
    let φ : Fin G₁.size ≃ Fin G₂.size := ⟨f, g, hfg, hgf⟩
    have hiso : IsGraphIso G₁ G₂ φ := by
      refine ⟨?_, ?_, ?_⟩
      · intro hroot₁
        have hroot_ev : evalNode G₂.nodes (φ ⟨G₁.root, hroot₁⟩).val = evalNode G₂.nodes G₂.root :=
          (hf ⟨G₁.root, hroot₁⟩).symm.trans hev
        exact (robdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noRedundant h₂.noDuplicate
          (φ ⟨G₁.root, hroot₁⟩).isLt h₂.wellOrdered.root_lt).mp hroot_ev
      · intro u b hnd
        have hmatch := reduced_match_node
          h₁.wellOrdered.nodes_wo h₁.noRedundant h₁.noDuplicate
          h₂.wellOrdered.nodes_wo h₂.noRedundant h₂.noDuplicate u.isLt (φ u).isLt (hf u)
        exact hmatch.1 b hnd
      · intro u v lo hi hlo hhi hnd
        have hmatch := reduced_match_node
          h₁.wellOrdered.nodes_wo h₁.noRedundant h₁.noDuplicate
          h₂.wellOrdered.nodes_wo h₂.noRedundant h₂.noDuplicate u.isLt (φ u).isLt (hf u)
        obtain ⟨lo₂, hi₂, hnd₂, hlo_ev, hhi_ev⟩ := hmatch.2 v lo hi hnd
        have hc₂ := h₂.wellOrdered.nodes_wo (φ u).val (φ u).isLt v lo₂ hi₂ hnd₂
        have hlo_eq : (φ ⟨lo, hlo⟩).val = lo₂ :=
          (robdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noRedundant h₂.noDuplicate
            (φ ⟨lo, hlo⟩).isLt hc₂.1).mp ((hf ⟨lo, hlo⟩).symm.trans hlo_ev)
        have hhi_eq : (φ ⟨hi, hhi⟩).val = hi₂ :=
          (robdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noRedundant h₂.noDuplicate
            (φ ⟨hi, hhi⟩).isLt hc₂.2.1).mp ((hf ⟨hi, hhi⟩).symm.trans hhi_ev)
        rw [hlo_eq, hhi_eq]
        exact hnd₂
    refine ⟨φ, hiso, ?_⟩
    intro ψ hψ
    apply Equiv.ext
    intro u
    have hψ_ev : evalNode G₂.nodes (ψ u).val = evalNode G₁.nodes u.val :=
      funext fun x => isGraphIso_evalNode h₁.wellOrdered h₂.wellOrdered hψ n u x (by omega)
    have hEq : evalNode G₂.nodes (ψ u).val = evalNode G₂.nodes (φ u).val :=
      hψ_ev.trans (hf u)
    exact Fin.ext ((robdd_shared_equiv_iff_root_eq h₂.wellOrdered.nodes_wo h₂.noRedundant
      h₂.noDuplicate (ψ u).isLt (φ u).isLt).mp hEq)
  · rintro ⟨φ, hiso, _⟩
    funext x
    have h := isGraphIso_evalNode h₁.wellOrdered h₂.wellOrdered hiso n
      ⟨G₁.root, h₁.wellOrdered.root_lt⟩ x (by omega)
    have hr := hiso.map_root h₁.wellOrdered.root_lt
    unfold evalOBDD
    rw [← hr]
    exact h.symm

/-- Canonical ROBDD size invariance: any two reduced OBDDs under the same ordering computing the
same Boolean function have the exact same node count. -/
theorem robdd_size_eq_of_eval_eq {n : Nat} {π : Equiv.Perm (Fin n)} {G₁ G₂ : OBDD n}
    (h₁ : IsReduced π G₁) (h₂ : IsReduced π G₂) (hev : evalOBDD G₁ = evalOBDD G₂) :
    G₁.size = G₂.size := by
  obtain ⟨φ, _, _⟩ := (bryant86_robdd_canonicity h₁ h₂).mp hev
  exact Fintype.card_fin G₁.size ▸ Fintype.card_fin G₂.size ▸ Fintype.card_congr φ

/-- **Constant-Time Constant-Function Characterization:** a reduced OBDD computes the constant
function `b` iff its entire table is `[.sink b]` with root `0`. -/
theorem robdd_const_iff {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) (b : Bool) :
    (∀ x, evalOBDD G x = b) ↔ G.nodes = [.sink b] ∧ G.root = 0 := by
  constructor
  · intro hconst
    have hev : evalOBDD G = evalOBDD (OBDD.const n b) := funext fun x => by
      rw [hconst x, evalOBDD_const]
    obtain ⟨φ, hiso, _⟩ := (bryant86_robdd_canonicity hred (isReduced_const π b)).mp hev
    have hsize : G.size = 1 :=
      robdd_size_eq_of_eval_eq hred (isReduced_const π b) hev
    have hroot : G.root = 0 := by
      have := hred.wellOrdered.root_lt
      unfold OBDD.size at hsize
      omega
    have h0_lt : 0 < G.nodes.length := by unfold OBDD.size at hsize; omega
    have hnd0 : G.nodes[0] = .sink b := by
      cases hnd : G.nodes[0] with
      | sink b' =>
        have hs := hiso.map_sink ⟨0, h0_lt⟩ b' hnd
        simp [OBDD.const] at hs
        rw [hs]
      | branch v lo hi =>
        have hc := hred.wellOrdered.nodes_wo 0 h0_lt v lo hi hnd
        have hb := hiso.map_branch ⟨0, h0_lt⟩ v lo hi hc.1 hc.2.1 hnd
        simp [OBDD.const] at hb
    refine ⟨?_, hroot⟩
    cases hlist : G.nodes with
    | nil => simp [hlist, OBDD.size] at hsize
    | cons a as =>
      cases as with
      | nil =>
        simp [hlist] at hnd0
        rw [hnd0]
      | cons _ _ => simp [hlist, OBDD.size] at hsize
  · rintro ⟨hnodes, hroot⟩ x
    unfold evalOBDD evalNode evalNodeFuel
    simp [hnodes, hroot]

/-- **`O(1)` Tautology Test on ROBDDs:** `evalOBDD G` is a tautology iff `G = OBDD.const n true`. -/
theorem robdd_tautology_iff {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) :
    (∀ x, evalOBDD G x = true) ↔ G.nodes = [.sink true] ∧ G.root = 0 :=
  robdd_const_iff hred true

/-- **`O(1)` Unsatisfiability Test on ROBDDs:** `evalOBDD G` is unsatisfiable iff
`G = OBDD.const n false`. -/
theorem robdd_unsat_iff {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) :
    (∀ x, evalOBDD G x = false) ↔ G.nodes = [.sink false] ∧ G.root = 0 :=
  robdd_const_iff hred false

/-- **`O(1)` Satisfiability Test on ROBDDs:** `evalOBDD G` is satisfiable iff `G.nodes ≠ [.sink false]`. -/
theorem robdd_sat_iff {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) :
    (∃ x, evalOBDD G x = true) ↔ G.nodes ≠ [.sink false] := by
  constructor
  · rintro ⟨x, hx⟩ hnodes
    have hroot : G.root = 0 := by
      have := hred.wellOrdered.root_lt
      rw [hnodes] at this
      simp at this
      omega
    have hfalse := (robdd_unsat_iff hred).mpr ⟨hnodes, hroot⟩ x
    rw [hx] at hfalse
    cases hfalse
  · intro hne
    by_contra hno
    push Not at hno
    have hall : ∀ x, evalOBDD G x = false := fun x => Bool.eq_false_iff.mpr (hno x)
    exact hne ((robdd_unsat_iff hred).mp hall).1

/-! ## Section 3: Exact Level-Width & Myhill–Nerode / Cofactor Lower Bounds -/

/-- Overwrites the first `k` variables under ordering `π` (`π 0, ..., π (k - 1)`) using prefix
assignment `α : Fin k → Bool`, leaving all remaining variables taken from `x`. -/
def patchPrefix {n : Nat} (π : Equiv.Perm (Fin n)) (k : Nat) (α : Fin k → Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if h : (π.symm j).val < k then α ⟨(π.symm j).val, h⟩ else x j

/-- The prefix cofactor `f|_{x_{π(0)} = α(0), ..., x_{π(k-1)} = α(k-1)}`. -/
def cofactor {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool) (k : Nat)
    (α : Fin k → Bool) : (Fin n → Bool) → Bool :=
  fun x => f (patchPrefix π k α x)

/-- Walks downward from a vertex `u` following prefix assignment `α : Fin k → Bool` while the
current vertex tests a variable of `π`-rank `< k`. -/
def walkPrefixFuel {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (BDDNode n)) (k : Nat)
    (α : Fin k → Bool) : Nat → Nat → Nat
  | 0, u => u
  | fuel + 1, u =>
    match nodes[u]? with
    | some (.branch v lo hi) =>
      if h : (π.symm v).val < k then
        walkPrefixFuel π nodes k α fuel (if α ⟨(π.symm v).val, h⟩ then hi else lo)
      else
        u
    | _ => u

/-- Vertex reached in `G` by following prefix assignment `α : Fin k → Bool` down to the first
vertex of `π`-rank `≥ k`. -/
def walkPrefix {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (k : Nat)
    (α : Fin k → Bool) : Nat :=
  walkPrefixFuel π G.nodes k α (n + 1) G.root

/-- Exact invariants of `walkPrefixFuel`: stops in bounds at rank `≥ k` with `evalNode` equal to
the prefix-patched evaluation. -/
theorem walkPrefixFuel_spec {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {k : Nat} (hk : k ≤ n) (α : Fin k → Bool) :
    ∀ (fuel u : Nat) (_hu : u < nodes.length),
      n - idxRank π nodes u ≤ fuel →
      let w := walkPrefixFuel π nodes k α fuel u
      w < nodes.length ∧
      k ≤ idxRank π nodes w ∧
      (∀ x, evalNode nodes w x = evalNode nodes u (patchPrefix π k α x))
  | 0, u, hu, hfuel => by
    have hle := idxRank_le π nodes u
    have hrk : idxRank π nodes u = n := by omega
    cases hnd : nodes[u] with
    | sink b =>
      have hgu : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      refine ⟨hu, ?_, fun x => by simp [walkPrefixFuel, evalNode_sink nodes u b hgu]⟩
      rw [walkPrefixFuel, hrk]; exact hk
    | branch v _ _ =>
      rw [idxRank_getElem π nodes u hu, hnd] at hrk
      have hv := (π.symm v).isLt
      simp [nodeRank] at hrk
      omega
  | fuel + 1, u, hu, hfuel => by
    unfold walkPrefixFuel
    rw [List.getElem?_eq_getElem hu]
    cases hnd : nodes[u] with
    | sink b =>
      dsimp only
      have hgu : nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
      refine ⟨hu, ?_, fun x => by rw [evalNode_sink nodes u b hgu, evalNode_sink nodes u b hgu]⟩
      rw [idxRank_getElem π nodes u hu, hnd]
      simp only [nodeRank]
      omega
    | branch v lo hi =>
      dsimp only
      have hc := hwo u hu v lo hi hnd
      have hgu : nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
      by_cases hlt : (π.symm v).val < k
      · simp only [hlt, ↓reduceDIte]
        rw [idxRank_getElem π nodes u hu, hnd] at hfuel
        simp only [nodeRank] at hfuel
        cases hα : α ⟨(π.symm v).val, hlt⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have ih := walkPrefixFuel_spec hwo hk α fuel lo hc.1 (by omega)
          refine ⟨ih.1, ih.2.1, fun x => ?_⟩
          rw [ih.2.2 x, evalNode_branch hwo hgu (patchPrefix π k α x)]
          simp [patchPrefix, hlt, hα]
        · simp only [↓reduceIte]
          have ih := walkPrefixFuel_spec hwo hk α fuel hi hc.2.1 (by omega)
          refine ⟨ih.1, ih.2.1, fun x => ?_⟩
          rw [ih.2.2 x, evalNode_branch hwo hgu (patchPrefix π k α x)]
          simp [patchPrefix, hlt, hα]
      · simp only [hlt, ↓reduceDIte]
        refine ⟨hu, ?_, fun x => ?_⟩
        · rw [idxRank_getElem π nodes u hu, hnd]; simp [nodeRank]; omega
        · refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes u) u hu x
            (patchPrefix π k α x) (Nat.le_refl _) ?_
          intro j hj
          rw [idxRank_getElem π nodes u hu, hnd] at hj
          simp only [nodeRank] at hj
          have hge : ¬ (π.symm j).val < k := by omega
          simp [patchPrefix, hge]

/-- Specification of `walkPrefix π G k α` for any cut `k ≤ n`. -/
theorem walkPrefix_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {k : Nat} (hk : k ≤ n) (α : Fin k → Bool) :
    let w := walkPrefix π G k α
    w < G.size ∧
    k ≤ idxRank π G.nodes w ∧
    evalNode G.nodes w = cofactor π (evalOBDD G) k α := by
  have h := walkPrefixFuel_spec hwo.nodes_wo hk α (n + 1) G.root hwo.root_lt (by omega)
  exact ⟨h.1, h.2.1, funext h.2.2⟩

/-- Finite set of all distinct cofactors of `f` across cut `k` under ordering `π`. -/
noncomputable def allCofactors {n : Nat} (π : Equiv.Perm (Fin n)) (f : (Fin n → Bool) → Bool)
    (k : Nat) : Finset ((Fin n → Bool) → Bool) := by
  classical
  exact Finset.univ.image (cofactor π f k)

/-- **Fooling-Set / Myhill–Nerode OBDD Lower Bound:** for any well-ordered OBDD `G` under `π`,
any cut `k ≤ n`, and any finset `S` of prefixes whose cofactors of `evalOBDD G` are pairwise
distinct, `S.card ≤ G.size`. -/
theorem obdd_size_ge_fooling_set {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {k : Nat} (hk : k ≤ n) (S : Finset (Fin k → Bool))
    (hdist : ∀ α ∈ S, ∀ β ∈ S, α ≠ β →
      cofactor π (evalOBDD G) k α ≠ cofactor π (evalOBDD G) k β) :
    S.card ≤ G.size := by
  classical
  let φ : (Fin k → Bool) → Fin G.size := fun α =>
    ⟨walkPrefix π G k α, (walkPrefix_spec hwo hk α).1⟩
  have hinj : Set.InjOn φ S := by
    intro α hα β hβ heq
    by_contra hne
    have hval : walkPrefix π G k α = walkPrefix π G k β := congrArg Fin.val heq
    have hcα := (walkPrefix_spec hwo hk α).2.2
    have hcβ := (walkPrefix_spec hwo hk β).2.2
    exact hdist α hα β hβ hne (hcα.symm.trans (by rw [hval]; exact hcβ))
  calc S.card
      = (S.image φ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin G.size)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = G.size := Fintype.card_fin G.size

/-- **Exact Cofactor-Count Lower Bound on Any Well-Ordered OBDD:** across any cut `k ≤ n`,
`(allCofactors π (evalOBDD G) k).card ≤ G.size`. -/
theorem obdd_size_ge_distinct_cofactors {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) {k : Nat} (hk : k ≤ n) :
    (allCofactors π (evalOBDD G) k).card ≤ G.size := by
  classical
  have hsub : allCofactors π (evalOBDD G) k ⊆
      (Finset.univ : Finset (Fin G.size)).image (fun u => evalNode G.nodes u.val) := by
    intro g hg
    unfold allCofactors at hg
    rw [Finset.mem_image] at hg
    obtain ⟨α, _, rfl⟩ := hg
    have hw := walkPrefix_spec hwo hk α
    exact Finset.mem_image.mpr ⟨⟨walkPrefix π G k α, hw.1⟩, Finset.mem_univ _, hw.2.2⟩
  calc (allCofactors π (evalOBDD G) k).card
      ≤ ((Finset.univ : Finset (Fin G.size)).image (fun u => evalNode G.nodes u.val)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin G.size)).card := Finset.card_image_le
    _ = G.size := Fintype.card_fin G.size

/-- **Myhill–Nerode / Cofactor Lower Bound on ROBDDs:** specialized to `IsReduced π G`. -/
theorem robdd_size_ge_distinct_cofactors {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) {k : Nat} (hk : k ≤ n) :
    (allCofactors π (evalOBDD G) k).card ≤ G.size :=
  obdd_size_ge_distinct_cofactors hred.wellOrdered hk

/-- Set of vertices in `G` at level `k` (testing variable `π k`). -/
def levelNodes {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (k : Fin n) :
    Finset (Fin G.size) :=
  Finset.univ.filter fun u =>
    (match G.nodes[u.val]? with
    | some (.branch v _ _) => decide (v = π k)
    | _ => false) = true

/-- Set of terminal sink vertices in `G`. -/
def sinkNodes {n : Nat} (G : OBDD n) : Finset (Fin G.size) :=
  Finset.univ.filter fun u =>
    (match G.nodes[u.val]? with
    | some (.sink _) => true
    | _ => false) = true

/-- Set of distinct prefix cofactors of `f` at level `k` that depend essentially on `π k`. -/
noncomputable def essentialCofactors {n : Nat} (π : Equiv.Perm (Fin n))
    (f : (Fin n → Bool) → Bool) (k : Fin n) : Finset ((Fin n → Bool) → Bool) := by
  classical
  exact (allCofactors π f k.val).filter (fun g => DependsOn g (π k))

/-- Every reachable vertex `u` at level `k` is realized as the prefix cofactor of some path
assignment `α : Fin k.val → Bool`. -/
theorem exists_prefix_reaching_node {n : Nat} {π : Equiv.Perm (Fin n)} {nodes : List (BDDNode n)}
    (hwo : WellOrderedNodes π nodes) {u w : Nat} (hu : u < nodes.length)
    (hreach : Reachable nodes u w) :
    ∃ (α : Fin (idxRank π nodes w) → Bool),
      ∀ x, evalNode nodes u (patchPrefix π (idxRank π nodes w) α x) = evalNode nodes w x := by
  induction hreach with
  | refl =>
    refine ⟨fun _ => false, fun x => ?_⟩
    refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes u) u hu
      (patchPrefix π (idxRank π nodes u) (fun _ => false) x) x (Nat.le_refl _) ?_
    intro j hj
    have hge : ¬ (π.symm j).val < idxRank π nodes u := by omega
    simp [patchPrefix, hge]
  | @tail b c hrb hbc ih =>
    obtain ⟨αb, hαb⟩ := ih
    have hb_lt := (reachable_lt_and_rank_le hwo hu hrb).1
    have hstep := step_lt_and_rank hwo hbc
    have hrb_lt : idxRank π nodes b < idxRank π nodes c := hstep.2.2
    cases hbc with
    | lo hget =>
      rename_i v hi
      have hnd : nodes[b] = .branch v c hi := by
        rw [List.getElem?_eq_getElem hb_lt] at hget
        exact Option.some.inj hget
      have hrb_eq : idxRank π nodes b = (π.symm v).val := by
        rw [idxRank_getElem π nodes b hb_lt, hnd]; rfl
      let αc : Fin (idxRank π nodes c) → Bool := fun i =>
        if h : i.val < idxRank π nodes b then αb ⟨i.val, h⟩ else false
      refine ⟨αc, fun x => ?_⟩
      have hpatch : patchPrefix π (idxRank π nodes c) αc x =
          patchPrefix π (idxRank π nodes b) αb (patchPrefix π (idxRank π nodes c) αc x) := by
        funext j
        by_cases hj : (π.symm j).val < idxRank π nodes b
        · have hjc : (π.symm j).val < idxRank π nodes c := Nat.lt_trans hj hrb_lt
          simp [patchPrefix, hj, hjc, αc]
        · simp [patchPrefix, hj]
      rw [hpatch, hαb (patchPrefix π (idxRank π nodes c) αc x), evalNode_branch hwo hget]
      have hv_lt : (π.symm v).val < idxRank π nodes c := by omega
      have hv_not : ¬ (π.symm v).val < idxRank π nodes b := by omega
      have hval_v : patchPrefix π (idxRank π nodes c) αc x v = false := by
        simp [patchPrefix, hv_lt, αc, hv_not]
      rw [hval_v]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes c) c hstep.2.1
        (patchPrefix π (idxRank π nodes c) αc x) x (Nat.le_refl _) ?_
      intro j hj
      have hge : ¬ (π.symm j).val < idxRank π nodes c := by omega
      simp [patchPrefix, hge]
    | hi hget =>
      rename_i v lo
      have hnd : nodes[b] = .branch v lo c := by
        rw [List.getElem?_eq_getElem hb_lt] at hget
        exact Option.some.inj hget
      have hrb_eq : idxRank π nodes b = (π.symm v).val := by
        rw [idxRank_getElem π nodes b hb_lt, hnd]; rfl
      let αc : Fin (idxRank π nodes c) → Bool := fun i =>
        if h : i.val < idxRank π nodes b then αb ⟨i.val, h⟩
        else if i.val = idxRank π nodes b then true else false
      refine ⟨αc, fun x => ?_⟩
      have hpatch : patchPrefix π (idxRank π nodes c) αc x =
          patchPrefix π (idxRank π nodes b) αb (patchPrefix π (idxRank π nodes c) αc x) := by
        funext j
        by_cases hj : (π.symm j).val < idxRank π nodes b
        · have hjc : (π.symm j).val < idxRank π nodes c := Nat.lt_trans hj hrb_lt
          simp [patchPrefix, hj, hjc, αc]
        · simp [patchPrefix, hj]
      rw [hpatch, hαb (patchPrefix π (idxRank π nodes c) αc x), evalNode_branch hwo hget]
      have hv_lt : (π.symm v).val < idxRank π nodes c := by omega
      have hv_not : ¬ (π.symm v).val < idxRank π nodes b := by omega
      have hval_v : patchPrefix π (idxRank π nodes c) αc x v = true := by
        simp [patchPrefix, αc, ← hrb_eq, hrb_lt]
      rw [hval_v]
      simp only [↓reduceIte]
      refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π nodes c) c hstep.2.1
        (patchPrefix π (idxRank π nodes c) αc x) x (Nat.le_refl _) ?_
      intro j hj
      have hge : ¬ (π.symm j).val < idxRank π nodes c := by omega
      simp [patchPrefix, hge]

/-- **Exact Level-Width / Subfunction Characterization (`bryant86_level_width_eq_subfunctions`):**
For any ROBDD `G` under ordering `π` and any level `k : Fin n`, the number of ROBDD vertices
testing `π k` equals the exact number of distinct prefix cofactors at level `k` depending
essentially on `π k`. -/
theorem bryant86_level_width_eq_subfunctions {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) (k : Fin n) :
    (levelNodes π G k).card = (essentialCofactors π (evalOBDD G) k).card := by
  classical
  have himg : (levelNodes π G k).image (fun u : Fin G.size => evalNode G.nodes u.val) =
      essentialCofactors π (evalOBDD G) k := by
    ext g
    simp only [Finset.mem_image, essentialCofactors, Finset.mem_filter, allCofactors]
    constructor
    · rintro ⟨u, hu, rfl⟩
      simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hult : u.val < G.nodes.length := u.isLt
      rw [List.getElem?_eq_getElem hult] at hu
      cases hnd : G.nodes[u.val]'hult with
      | sink _ => rw [hnd] at hu; simp at hu
      | branch v lo hi =>
        rw [hnd] at hu
        simp only [decide_eq_true_eq] at hu
        subst hu
        have hdep := reduced_branch_dependsOn hred.wellOrdered.nodes_wo hred.noRedundant
          hred.noDuplicate hult hnd
        have hreach := hred.allReachable u.val hult
        obtain ⟨α, hα⟩ := exists_prefix_reaching_node hred.wellOrdered.nodes_wo
          hred.wellOrdered.root_lt hreach
        have hrk : idxRank π G.nodes u.val = k.val := by
          rw [idxRank_getElem π G.nodes u.val hult, hnd]
          simp [nodeRank]
        refine ⟨?_, hdep⟩
        refine ⟨fun i => α ⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
        funext x
        unfold cofactor evalOBDD
        have hpeq : patchPrefix π k.val (fun i => α ⟨i.val, by omega⟩) x =
            patchPrefix π (idxRank π G.nodes u.val) α x := by
          funext j
          unfold patchPrefix
          by_cases hj : (π.symm j).val < k.val
          · have hj' : (π.symm j).val < idxRank π G.nodes u.val := by omega
            simp [hj, hj']
          · have hj' : ¬ (π.symm j).val < idxRank π G.nodes u.val := by omega
            simp [hj, hj']
        rw [hpeq]
        exact hα x
    · rintro ⟨⟨α, _, rfl⟩, hdep⟩
      have hw := walkPrefix_spec hred.wellOrdered (Nat.le_of_lt k.isLt) α
      set w := walkPrefix π G k.val α
      have hw_lt : w < G.nodes.length := hw.1
      have hrk_eq : idxRank π G.nodes w = k.val := by
        by_contra hne
        have hgt : k.val < idxRank π G.nodes w := by omega
        obtain ⟨x, hx⟩ := hdep
        rw [← hw.2.2] at hx
        have hgt' : (π.symm (π k)).val < idxRank π G.nodes w := by simpa using hgt
        rw [evalNode_update_of_rank_gt hred.wellOrdered.nodes_wo hw_lt hgt',
            evalNode_update_of_rank_gt hred.wellOrdered.nodes_wo hw_lt hgt'] at hx
        exact hx rfl
      cases hnd : G.nodes[w]'hw_lt with
      | sink _ =>
        rw [idxRank_getElem π G.nodes w hw_lt, hnd] at hrk_eq
        simp [nodeRank] at hrk_eq
        omega
      | branch v lo hi =>
        rw [idxRank_getElem π G.nodes w hw_lt, hnd] at hrk_eq
        simp only [nodeRank] at hrk_eq
        have hv : v = π k := by
          apply π.symm.injective
          simpa using Fin.ext hrk_eq
        refine ⟨⟨w, hw_lt⟩, ?_, hw.2.2⟩
        simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [List.getElem?_eq_getElem hw_lt, hnd]
        simp [hv]
  rw [← himg]
  symm
  apply Finset.card_image_of_injOn
  intro u₁ _ u₂ _ heq
  exact Fin.ext ((robdd_shared_equiv_iff_root_eq hred.wellOrdered.nodes_wo hred.noRedundant
    hred.noDuplicate u₁.isLt u₂.isLt).mp heq)

/-- Exact total ROBDD size decomposition: terminal sinks plus the sum of essential cofactors across
all `n` levels. -/
theorem robdd_size_eq_sinks_add_sum_essential {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hred : IsReduced π G) :
    G.size = (sinkNodes G).card + ∑ k : Fin n, (essentialCofactors π (evalOBDD G) k).card := by
  classical
  have hsum : ∑ k : Fin n, (essentialCofactors π (evalOBDD G) k).card =
      ∑ k : Fin n, (levelNodes π G k).card := by
    apply Finset.sum_congr rfl
    intro k _
    exact (bryant86_level_width_eq_subfunctions hred k).symm
  rw [hsum]
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) (levelNodes π G) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    have hult : u.val < G.nodes.length := u.isLt
    simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getElem?_eq_getElem hult] at hu₁ hu₂
    cases hnd : G.nodes[u.val]'hult with
    | sink _ => rw [hnd] at hu₁; simp at hu₁
    | branch v _ _ =>
      rw [hnd] at hu₁ hu₂
      simp only [decide_eq_true_eq] at hu₁ hu₂
      exact hne (π.injective (hu₁.symm.trans hu₂))
  rw [← Finset.card_biUnion hdisj]
  have hdisj_sink : Disjoint (sinkNodes G) (Finset.univ.biUnion (levelNodes π G)) := by
    rw [Finset.disjoint_left]
    intro u hs hl
    have hult : u.val < G.nodes.length := u.isLt
    simp only [sinkNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getElem?_eq_getElem hult] at hs
    rw [Finset.mem_biUnion] at hl
    obtain ⟨k, _, hk⟩ := hl
    simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and,
      List.getElem?_eq_getElem hult] at hk
    cases hnd : G.nodes[u.val]'hult with
    | sink _ => rw [hnd] at hk; simp at hk
    | branch _ _ _ => rw [hnd] at hs; simp at hs
  rw [← Finset.card_union_of_disjoint hdisj_sink]
  have huniv : sinkNodes G ∪ Finset.univ.biUnion (levelNodes π G) = Finset.univ := by
    ext u
    have hult : u.val < G.nodes.length := u.isLt
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    cases hnd : G.nodes[u.val]'hult with
    | sink _ =>
      left
      simp only [sinkNodes, Finset.mem_filter, Finset.mem_univ, true_and,
        List.getElem?_eq_getElem hult, hnd]
    | branch v _ _ =>
      right
      refine ⟨π.symm v, ?_⟩
      simp only [levelNodes, Finset.mem_filter, Finset.mem_univ, true_and,
        List.getElem?_eq_getElem hult, hnd, Equiv.apply_symm_apply, decide_true]
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-! ## Section 4: Flagship Theorem 2 — Memoized `APPLY` (`O(|G₁| · |G₂|)`) -/

/-- Explicit state threaded through Bryant's memoized `APPLY` recursion:
the hash-consed output table, the pair memoization cache, the cache-miss counter, and the total
recursive call counter. -/
structure ApplyState (n : Nat) where
  -- Accumulated reduced output table.
  table : List (BDDNode n)
  -- Memoization cache mapping visited pairs `(u₁, u₂)` to output vertex indices.
  memo : List ((Nat × Nat) × Nat)
  -- Number of cache misses (expanded subproblems).
  misses : Nat
  -- Total recursive calls (including cache hits).
  visits : Nat

/-- Extracts the Boolean label of a terminal sink (defaulting to `false` on branch vertices). -/
def sinkVal {n : Nat} : BDDNode n → Bool
  | .sink b => b
  | .branch _ _ _ => false

/-- Splits a vertex at rank `r`: advances to `(lo, hi)` if it is a branch at rank `r`, otherwise
keeps `(u, u)`. -/
def splitNode {n : Nat} (π : Equiv.Perm (Fin n)) (u r : Nat) : BDDNode n → Nat × Nat
  | .branch v lo hi => if (π.symm v).val = r then (lo, hi) else (u, u)
  | .sink _ => (u, u)

/-- Fuel-bounded memoized Shannon-expansion `APPLY` recursion (Bryant 1986, Section 4.1). -/
def applyRec {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) :
    Nat → Nat → Nat → ApplyState n → ApplyState n × Nat
  | 0, _, _, st => (st, 0)
  | fuel + 1, u₁, u₂, st =>
    let st0 : ApplyState n := ⟨st.table, st.memo, st.misses, st.visits + 1⟩
    match st0.memo.lookup (u₁, u₂) with
    | some out => (st0, out)
    | none =>
      let nd₁ := G₁.nodes[u₁]?.getD (.sink false)
      let nd₂ := G₂.nodes[u₂]?.getD (.sink false)
      let r₁ := nodeRank π nd₁
      let r₂ := nodeRank π nd₂
      let r := min r₁ r₂
      if hr : r < n then
        let v := π ⟨r, hr⟩
        let (lo₁, hi₁) := splitNode π u₁ r nd₁
        let (lo₂, hi₂) := splitNode π u₂ r nd₂
        let (st1, loOut) := applyRec op π G₁ G₂ fuel lo₁ lo₂ st0
        let (st2, hiOut) := applyRec op π G₁ G₂ fuel hi₁ hi₂ st1
        let res := mkNode st2.table (.branch v loOut hiOut)
        let st3 : ApplyState n :=
          ⟨res.1, ((u₁, u₂), res.2) :: st2.memo, st2.misses + 1, st2.visits⟩
        (st3, res.2)
      else
        let res := mkNode st0.table (.sink (op (sinkVal nd₁) (sinkVal nd₂)))
        let st3 : ApplyState n :=
          ⟨res.1, ((u₁, u₂), res.2) :: st0.memo, st0.misses + 1, st0.visits⟩
        (st3, res.2)

/-- Runs memoized `applyRec` from the roots `(G₁.root, G₂.root)` with sufficient fuel `n + 1`. -/
def bddApplyState {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) :
    ApplyState n × Nat :=
  applyRec op π G₁ G₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩

/-- **Bryant's Memoized `APPLY` Algorithm:** constructs a reduced ROBDD computing
`fun x => op (evalOBDD G₁ x) (evalOBDD G₂ x)`. -/
def bddApply {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) :
    OBDD n :=
  let (st, root) := bddApplyState op π G₁ G₂
  pruneUnreachable ⟨st.table, root⟩

/-- Convenience ROBDD conjunction `G₁ ∧ G₂`. -/
def bddAnd {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) : OBDD n :=
  bddApply (· && ·) π G₁ G₂

/-- Convenience ROBDD disjunction `G₁ ∨ G₂`. -/
def bddOr {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) : OBDD n :=
  bddApply (· || ·) π G₁ G₂

/-- Convenience ROBDD exclusive-or `G₁ ⊕ G₂`. -/
def bddXor {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) : OBDD n :=
  bddApply xor π G₁ G₂

/-- Convenience ROBDD negation `¬ G`. -/
def bddNot {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : OBDD n :=
  bddApply (fun b _ => !b) π G (OBDD.const n false)

/-- Invariant maintained across every call to `applyRec`. -/
structure ApplyInv {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n)
    (st : ApplyState n) : Prop where
  -- Output table is strictly `π`-ordered.
  wo : WellOrderedNodes π st.table
  -- Output table satisfies the elimination rule.
  nr : NoRedundant st.table
  -- Output table satisfies the merging rule.
  ndup : NoDuplicate st.table
  -- Output table has at most as many nodes as memoized subproblems.
  len_le : st.table.length ≤ st.memo.length
  -- Every cache miss corresponds to one memoized subproblem.
  misses_eq : st.misses = st.memo.length
  -- Memoized keys are pairwise distinct.
  keys_nodup : (st.memo.map Prod.fst).Nodup
  -- Every memoized key lies in `Fin G₁.size × Fin G₂.size`.
  keys_lt : ∀ p ∈ st.memo, p.1.1 < G₁.size ∧ p.1.2 < G₂.size
  -- Every cached output is in bounds, respects minimum rank, and matches `op (eval G₁) (eval G₂)`.
  memo_ok : ∀ u₁ u₂ out, st.memo.lookup (u₁, u₂) = some out →
    out < st.table.length ∧
    min (idxRank π G₁.nodes u₁) (idxRank π G₂.nodes u₂) ≤ idxRank π st.table out ∧
    (∀ x, evalNode st.table out x = op (evalNode G₁.nodes u₁ x) (evalNode G₂.nodes u₂ x))

/-- Minimum `π`-rank of a pair `(u₁, u₂)` across `G₁` and `G₂`. -/
def pairRank {n : Nat} (π : Equiv.Perm (Fin n)) (G₁ G₂ : OBDD n) (p : Nat × Nat) : Nat :=
  min (idxRank π G₁.nodes p.1) (idxRank π G₂.nodes p.2)

/-- Helper: appending nodes to `st.table` preserves `memo_ok` on all existing entries. -/
theorem apply_memo_ok_append {n : Nat} {op : Bool → Bool → Bool} {π : Equiv.Perm (Fin n)}
    {G₁ G₂ : OBDD n} {table extra : List (BDDNode n)} {memo : List ((Nat × Nat) × Nat)}
    (hwo : WellOrderedNodes π table)
    (hmemo : ∀ u₁ u₂ out, memo.lookup (u₁, u₂) = some out →
      out < table.length ∧
      min (idxRank π G₁.nodes u₁) (idxRank π G₂.nodes u₂) ≤ idxRank π table out ∧
      (∀ x, evalNode table out x = op (evalNode G₁.nodes u₁ x) (evalNode G₂.nodes u₂ x)))
    (u₁ u₂ out : Nat) (h : memo.lookup (u₁, u₂) = some out) :
    out < (table ++ extra).length ∧
    min (idxRank π G₁.nodes u₁) (idxRank π G₂.nodes u₂) ≤ idxRank π (table ++ extra) out ∧
    (∀ x, evalNode (table ++ extra) out x = op (evalNode G₁.nodes u₁ x) (evalNode G₂.nodes u₂ x)) := by
  obtain ⟨hlt, hrk, hev⟩ := hmemo u₁ u₂ out h
  refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [idxRank_append_of_lt π table extra hlt]; exact hrk
  · intro x; rw [evalNode_append extra hwo hlt x]; exact hev x

/-- Helper: if `l.lookup a = none`, then `a` does not appear among the keys `l.map Prod.fst`. -/
theorem not_mem_map_fst_of_lookup_eq_none {α β : Type} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {a : α} (h : l.lookup a = none) : a ∉ l.map Prod.fst := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    intro hmem
    cases hbeq : (a == hd.1) with
    | true =>
      simp only [List.lookup, hbeq] at h
      cases h
    | false =>
      simp only [List.lookup, hbeq] at h
      rcases List.mem_cons.mp hmem with rfl | htl
      · simp at hbeq
      · exact ih h htl

/-- Core induction proving exact semantics, reduced table invariants, rank monotonicity,
memo-key locality (only keys with `pairRank ≥ pairRank (u₁, u₂)` are added), and visit-count
accounting (`visits' - visits ≤ 1 + 2 * (misses' - misses)`). -/
theorem applyRec_spec {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : OBDD n) (hwo₁ : WellOrdered π G₁) (hwo₂ : WellOrdered π G₂) :
    ∀ (fuel u₁ u₂ : Nat) (st : ApplyState n),
      u₁ < G₁.size →
      u₂ < G₂.size →
      n + 1 - pairRank π G₁ G₂ (u₁, u₂) ≤ fuel →
      ApplyInv op π G₁ G₂ st →
      let (st', out) := applyRec op π G₁ G₂ fuel u₁ u₂ st
      ApplyInv op π G₁ G₂ st' ∧
      (∃ extra, st'.table = st.table ++ extra) ∧
      out < st'.table.length ∧
      pairRank π G₁ G₂ (u₁, u₂) ≤ idxRank π st'.table out ∧
      (∀ x, evalNode st'.table out x = op (evalNode G₁.nodes u₁ x) (evalNode G₂.nodes u₂ x)) ∧
      (∀ p ∈ st'.memo, p ∈ st.memo ∨ pairRank π G₁ G₂ (u₁, u₂) ≤ pairRank π G₁ G₂ p.1) ∧
      st.misses ≤ st'.misses ∧
      st'.visits - st.visits ≤ 1 + 2 * (st'.misses - st.misses) ∧
      st.visits ≤ st'.visits
  | 0, u₁, u₂, _, _, _, hfuel, _ => by
    have hle : pairRank π G₁ G₂ (u₁, u₂) ≤ n := Nat.le_trans (Nat.min_le_left _ _) (idxRank_le _ _ _)
    omega
  | fuel + 1, u₁, u₂, st, hu₁, hu₂, hfuel, hinv => by
    unfold applyRec
    dsimp only
    cases hlook : st.memo.lookup (u₁, u₂) with
    | some out =>
      dsimp only
      obtain ⟨hlt, hrk, hev⟩ := hinv.memo_ok u₁ u₂ out hlook
      refine ⟨⟨hinv.wo, hinv.nr, hinv.ndup, hinv.len_le, hinv.misses_eq, hinv.keys_nodup,
        hinv.keys_lt, hinv.memo_ok⟩, ⟨[], by simp⟩, hlt, hrk, hev,
        fun p hp => Or.inl hp, Nat.le_refl _, by omega, by omega⟩
    | none =>
      dsimp only
      set nd₁ := G₁.nodes[u₁]?.getD (.sink false)
      set nd₂ := G₂.nodes[u₂]?.getD (.sink false)
      have hnd₁_eq : nd₁ = G₁.nodes[u₁] := by simp [nd₁, List.getElem?_eq_getElem hu₁]
      have hnd₂_eq : nd₂ = G₂.nodes[u₂] := by simp [nd₂, List.getElem?_eq_getElem hu₂]
      have hr₁_eq : nodeRank π nd₁ = idxRank π G₁.nodes u₁ := by
        rw [hnd₁_eq, idxRank_getElem π G₁.nodes u₁ hu₁]
      have hr₂_eq : nodeRank π nd₂ = idxRank π G₂.nodes u₂ := by
        rw [hnd₂_eq, idxRank_getElem π G₂.nodes u₂ hu₂]
      set r := min (nodeRank π nd₁) (nodeRank π nd₂)
      have hr_pair : r = pairRank π G₁ G₂ (u₁, u₂) := by
        simp [r, pairRank, hr₁_eq, hr₂_eq]
      by_cases hr : r < n
      · simp only [hr, ↓reduceDIte]
        set v := π ⟨r, hr⟩
        have hv_rk : (π.symm v).val = r := by simp [v]
        set p₁ := splitNode π u₁ r nd₁
        set p₂ := splitNode π u₂ r nd₂
        have hp₁ : p₁.1 < G₁.size ∧ p₁.2 < G₁.size ∧
            r < idxRank π G₁.nodes p₁.1 ∧ r < idxRank π G₁.nodes p₁.2 ∧
            (∀ x, evalNode G₁.nodes u₁ x =
              if x v then evalNode G₁.nodes p₁.2 x else evalNode G₁.nodes p₁.1 x) := by
          cases h1 : G₁.nodes[u₁] with
          | sink b =>
            have hg1 : G₁.nodes[u₁]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu₁, h1]
            have hp1_eq : p₁ = (u₁, u₁) := by simp [p₁, splitNode, hnd₁_eq, h1]
            rw [hp1_eq]
            refine ⟨hu₁, hu₁, ?_, ?_, fun x => by simp [evalNode_sink G₁.nodes u₁ b hg1]⟩
            · rw [idxRank_getElem π G₁.nodes u₁ hu₁, h1]; exact hr
            · rw [idxRank_getElem π G₁.nodes u₁ hu₁, h1]; exact hr
          | branch v₁ l₁ h₁ =>
            have hc₁ := hwo₁.nodes_wo u₁ hu₁ v₁ l₁ h₁ h1
            have hg1 : G₁.nodes[u₁]? = some (.branch v₁ l₁ h₁) := by
              rw [List.getElem?_eq_getElem hu₁, h1]
            by_cases heq1 : (π.symm v₁).val = r
            · have hp1_eq : p₁ = (l₁, h₁) := by
                simp [p₁, splitNode, hnd₁_eq, h1, heq1]
              have hv1 : v₁ = v := by
                apply π.symm.injective
                exact Fin.ext (heq1.trans hv_rk.symm)
              rw [hp1_eq]
              refine ⟨hc₁.1, hc₁.2.1, ?_, ?_, fun x => ?_⟩
              · exact heq1 ▸ hc₁.2.2.1
              · exact heq1 ▸ hc₁.2.2.2
              · rw [evalNode_branch hwo₁.nodes_wo hg1, hv1]
            · have hp1_eq : p₁ = (u₁, u₁) := by
                simp [p₁, splitNode, hnd₁_eq, h1, heq1]
              have hgt1 : r < idxRank π G₁.nodes u₁ := by
                have hle : r ≤ nodeRank π nd₁ := Nat.min_le_left _ _
                have hnr : nodeRank π nd₁ = (π.symm v₁).val := by simp [hnd₁_eq, h1, nodeRank]
                omega
              rw [hp1_eq]
              exact ⟨hu₁, hu₁, hgt1, hgt1, fun x => by cases x v <;> rfl⟩
        have hp₂ : p₂.1 < G₂.size ∧ p₂.2 < G₂.size ∧
            r < idxRank π G₂.nodes p₂.1 ∧ r < idxRank π G₂.nodes p₂.2 ∧
            (∀ x, evalNode G₂.nodes u₂ x =
              if x v then evalNode G₂.nodes p₂.2 x else evalNode G₂.nodes p₂.1 x) := by
          cases h2 : G₂.nodes[u₂] with
          | sink b =>
            have hg2 : G₂.nodes[u₂]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu₂, h2]
            have hp2_eq : p₂ = (u₂, u₂) := by simp [p₂, splitNode, hnd₂_eq, h2]
            rw [hp2_eq]
            refine ⟨hu₂, hu₂, ?_, ?_, fun x => by simp [evalNode_sink G₂.nodes u₂ b hg2]⟩
            · rw [idxRank_getElem π G₂.nodes u₂ hu₂, h2]; exact hr
            · rw [idxRank_getElem π G₂.nodes u₂ hu₂, h2]; exact hr
          | branch v₂ l₂ h₂ =>
            have hc₂ := hwo₂.nodes_wo u₂ hu₂ v₂ l₂ h₂ h2
            have hg2 : G₂.nodes[u₂]? = some (.branch v₂ l₂ h₂) := by
              rw [List.getElem?_eq_getElem hu₂, h2]
            by_cases heq2 : (π.symm v₂).val = r
            · have hp2_eq : p₂ = (l₂, h₂) := by
                simp [p₂, splitNode, hnd₂_eq, h2, heq2]
              have hv2 : v₂ = v := by
                apply π.symm.injective
                exact Fin.ext (heq2.trans hv_rk.symm)
              rw [hp2_eq]
              refine ⟨hc₂.1, hc₂.2.1, ?_, ?_, fun x => ?_⟩
              · exact heq2 ▸ hc₂.2.2.1
              · exact heq2 ▸ hc₂.2.2.2
              · rw [evalNode_branch hwo₂.nodes_wo hg2, hv2]
            · have hp2_eq : p₂ = (u₂, u₂) := by
                simp [p₂, splitNode, hnd₂_eq, h2, heq2]
              have hgt2 : r < idxRank π G₂.nodes u₂ := by
                have hle : r ≤ nodeRank π nd₂ := Nat.min_le_right _ _
                have hnr : nodeRank π nd₂ = (π.symm v₂).val := by simp [hnd₂_eq, h2, nodeRank]
                omega
              rw [hp2_eq]
              exact ⟨hu₂, hu₂, hgt2, hgt2, fun x => by cases x v <;> rfl⟩
        have hpr_lo : r < pairRank π G₁ G₂ (p₁.1, p₂.1) := by
          unfold pairRank; exact Nat.lt_min.mpr ⟨hp₁.2.2.1, hp₂.2.2.1⟩
        have hpr_hi : r < pairRank π G₁ G₂ (p₁.2, p₂.2) := by
          unfold pairRank; exact Nat.lt_min.mpr ⟨hp₁.2.2.2.1, hp₂.2.2.2.1⟩
        let st0 : ApplyState n := ⟨st.table, st.memo, st.misses, st.visits + 1⟩
        have hinv0 : ApplyInv op π G₁ G₂ st0 :=
          ⟨hinv.wo, hinv.nr, hinv.ndup, hinv.len_le, hinv.misses_eq,
            hinv.keys_nodup, hinv.keys_lt, hinv.memo_ok⟩
        set call1 := applyRec op π G₁ G₂ fuel p₁.1 p₂.1 st0 with hcall1_def
        have ih1 : ApplyInv op π G₁ G₂ call1.1 ∧
            (∃ extra, call1.1.table = st0.table ++ extra) ∧
            call1.2 < call1.1.table.length ∧
            pairRank π G₁ G₂ (p₁.1, p₂.1) ≤ idxRank π call1.1.table call1.2 ∧
            (∀ x, evalNode call1.1.table call1.2 x =
              op (evalNode G₁.nodes p₁.1 x) (evalNode G₂.nodes p₂.1 x)) ∧
            (∀ p ∈ call1.1.memo, p ∈ st0.memo ∨
              pairRank π G₁ G₂ (p₁.1, p₂.1) ≤ pairRank π G₁ G₂ p.1) ∧
            st0.misses ≤ call1.1.misses ∧
            call1.1.visits - st0.visits ≤ 1 + 2 * (call1.1.misses - st0.misses) ∧
            st0.visits ≤ call1.1.visits :=
          applyRec_spec op π G₁ G₂ hwo₁ hwo₂ fuel p₁.1 p₂.1 st0 hp₁.1 hp₂.1 (by omega) hinv0
        obtain ⟨hinv1, ⟨ex1, hex1⟩, hlo_lt, hlo_rk, hlo_ev, hmemo1, hm1, hv1_b, hv1_le⟩ := ih1
        set call2 := applyRec op π G₁ G₂ fuel p₁.2 p₂.2 call1.1 with hcall2_def
        have ih2 : ApplyInv op π G₁ G₂ call2.1 ∧
            (∃ extra, call2.1.table = call1.1.table ++ extra) ∧
            call2.2 < call2.1.table.length ∧
            pairRank π G₁ G₂ (p₁.2, p₂.2) ≤ idxRank π call2.1.table call2.2 ∧
            (∀ x, evalNode call2.1.table call2.2 x =
              op (evalNode G₁.nodes p₁.2 x) (evalNode G₂.nodes p₂.2 x)) ∧
            (∀ p ∈ call2.1.memo, p ∈ call1.1.memo ∨
              pairRank π G₁ G₂ (p₁.2, p₂.2) ≤ pairRank π G₁ G₂ p.1) ∧
            call1.1.misses ≤ call2.1.misses ∧
            call2.1.visits - call1.1.visits ≤ 1 + 2 * (call2.1.misses - call1.1.misses) ∧
            call1.1.visits ≤ call2.1.visits :=
          applyRec_spec op π G₁ G₂ hwo₁ hwo₂ fuel p₁.2 p₂.2 call1.1 hp₁.2.1 hp₂.2.1 (by omega) hinv1
        obtain ⟨hinv2, ⟨ex2, hex2⟩, hhi_lt, hhi_rk, hhi_ev, hmemo2, hm2, hv2_b, hv2_le⟩ := ih2
        have hlo_lt2 : call1.2 < call2.1.table.length := by rw [hex2, List.length_append]; omega
        have hlo_rk2 : pairRank π G₁ G₂ (p₁.1, p₂.1) ≤ idxRank π call2.1.table call1.2 := by
          rw [hex2, idxRank_append_of_lt π call1.1.table ex2 hlo_lt]; exact hlo_rk
        have hval : ValidNewNode π call2.1.table (.branch v call1.2 call2.2) :=
          ⟨hlo_lt2, hhi_lt, by omega, by omega⟩
        have hmk := mkNode_invariants hinv2.wo hinv2.nr hinv2.ndup hval
        obtain ⟨ex3, hex3, _⟩ := mkNode_extends call2.1.table (.branch v call1.2 call2.2)
        have hfresh : (u₁, u₂) ∉ call2.1.memo.map Prod.fst := by
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨q, hq, hq_eq⟩ := hmem
          rcases hmemo2 q hq with hq1 | hgt2
          · rcases hmemo1 q hq1 with hq0 | hgt1
            · exact not_mem_map_fst_of_lookup_eq_none hlook (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
            · rw [hq_eq] at hgt1; omega
          · rw [hq_eq] at hgt2; omega
        have hlo_ev2 : ∀ x, evalNode call2.1.table call1.2 x =
            op (evalNode G₁.nodes p₁.1 x) (evalNode G₂.nodes p₂.1 x) := by
          intro x
          rw [hex2, evalNode_append ex2 hinv1.wo hlo_lt x]
          exact hlo_ev x
        have hev_out : ∀ x, evalNode (mkNode call2.1.table (.branch v call1.2 call2.2)).1
            (mkNode call2.1.table (.branch v call1.2 call2.2)).2 x =
            op (evalNode G₁.nodes u₁ x) (evalNode G₂.nodes u₂ x) := by
          intro x
          have h := hmk.2.2.2.2.2 x
          dsimp only at h
          rw [h, hp₁.2.2.2.2 x, hp₂.2.2.2.2 x, hlo_ev2 x, hhi_ev x]
          cases x v <;> rfl
        have hinv3 : ApplyInv op π G₁ G₂
            ⟨(mkNode call2.1.table (.branch v call1.2 call2.2)).1,
              ((u₁, u₂), (mkNode call2.1.table (.branch v call1.2 call2.2)).2) :: call2.1.memo,
              call2.1.misses + 1, call2.1.visits⟩ :=
          { wo := hmk.1
            nr := hmk.2.1
            ndup := hmk.2.2.1
            len_le := by
              have := mkNode_length_le call2.1.table (.branch v call1.2 call2.2)
              have := hinv2.len_le
              simp; omega
            misses_eq := by simp [hinv2.misses_eq]
            keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv2.keys_nodup⟩
            keys_lt := by
              intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact ⟨hu₁, hu₂⟩
              · exact hinv2.keys_lt q hq'
            memo_ok := by
              intro a b out' hlk
              by_cases hab : (a, b) = (u₁, u₂)
              · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
                simp only [List.lookup_cons_self] at hlk
                have hout := Option.some.inj hlk
                subst hout
                refine ⟨hmk.2.2.2.1, ?_, hev_out⟩
                dsimp only
                have hrk' := hmk.2.2.2.2.1
                simp only [nodeRank, hv_rk] at hrk'
                omega
              · have hbeq : ((a, b) == (u₁, u₂)) = false := beq_false_of_ne hab
                simp only [List.lookup, hbeq] at hlk
                rw [hex3]
                exact apply_memo_ok_append hinv2.wo hinv2.memo_ok a b out' hlk }
        dsimp only [st0] at hex1 hm1 hv1_b hv1_le
        refine ⟨hinv3, ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
          hmk.2.2.2.1, ?_, hev_out, ?_, by omega, by omega, by omega⟩
        · have hrk' := hmk.2.2.2.2.1
          simp only [nodeRank, hv_rk] at hrk'
          omega
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inr (Nat.le_refl _)
          · rcases hmemo2 q hq' with hq1 | hgt2
            · rcases hmemo1 q hq1 with hq0 | hgt1
              · exact Or.inl hq0
              · exact Or.inr (by omega)
            · exact Or.inr (by omega)
      · simp only [hr, ↓reduceDIte]
        have hr_eq : r = n := by
          have : r ≤ n := Nat.le_trans (Nat.min_le_left _ _) (nodeRank_le π nd₁)
          omega
        have hr₁_n : nodeRank π nd₁ = n := by
          have h1 := Nat.min_le_left (nodeRank π nd₁) (nodeRank π nd₂)
          have h2 := nodeRank_le π nd₁
          omega
        have hr₂_n : nodeRank π nd₂ = n := by
          have h1 := Nat.min_le_right (nodeRank π nd₁) (nodeRank π nd₂)
          have h2 := nodeRank_le π nd₂
          omega
        cases h1 : G₁.nodes[u₁] with
        | branch v₁ _ _ =>
          rw [hnd₁_eq, h1] at hr₁_n
          have hv := (π.symm v₁).isLt
          simp [nodeRank] at hr₁_n; omega
        | sink b₁ =>
          cases h2 : G₂.nodes[u₂] with
          | branch v₂ _ _ =>
            rw [hnd₂_eq, h2] at hr₂_n
            have hv := (π.symm v₂).isLt
            simp [nodeRank] at hr₂_n; omega
          | sink b₂ =>
            have hg1 : G₁.nodes[u₁]? = some (.sink b₁) := by rw [List.getElem?_eq_getElem hu₁, h1]
            have hg2 : G₂.nodes[u₂]? = some (.sink b₂) := by rw [List.getElem?_eq_getElem hu₂, h2]
            have hb₁ : sinkVal nd₁ = b₁ := by rw [hnd₁_eq, h1]; rfl
            have hb₂ : sinkVal nd₂ = b₂ := by rw [hnd₂_eq, h2]; rfl
            rw [hb₁, hb₂]
            have hmk := mkNode_invariants hinv.wo hinv.nr hinv.ndup (nd := .sink (op b₁ b₂)) trivial
            obtain ⟨ex, hex, _⟩ := mkNode_extends st.table (.sink (op b₁ b₂))
            have hfresh : (u₁, u₂) ∉ st.memo.map Prod.fst :=
              not_mem_map_fst_of_lookup_eq_none hlook
            have hev_out : ∀ x, evalNode (mkNode st.table (.sink (op b₁ b₂))).1
                (mkNode st.table (.sink (op b₁ b₂))).2 x =
                op (evalNode G₁.nodes u₁ x) (evalNode G₂.nodes u₂ x) := by
              intro x
              rw [hmk.2.2.2.2.2 x, evalNode_sink G₁.nodes u₁ b₁ hg1, evalNode_sink G₂.nodes u₂ b₂ hg2]
            have hinv3 : ApplyInv op π G₁ G₂
                ⟨(mkNode st.table (.sink (op b₁ b₂))).1,
                  ((u₁, u₂), (mkNode st.table (.sink (op b₁ b₂))).2) :: st.memo,
                  st.misses + 1, st.visits + 1⟩ :=
              { wo := hmk.1
                nr := hmk.2.1
                ndup := hmk.2.2.1
                len_le := by
                  have := mkNode_length_le st.table (.sink (op b₁ b₂))
                  have := hinv.len_le
                  simp; omega
                misses_eq := by simp [hinv.misses_eq]
                keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
                keys_lt := by
                  intro q hq
                  rcases List.mem_cons.mp hq with rfl | hq'
                  · exact ⟨hu₁, hu₂⟩
                  · exact hinv.keys_lt q hq'
                memo_ok := by
                  intro a b out' hlk
                  by_cases hab : (a, b) = (u₁, u₂)
                  · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
                    simp only [List.lookup_cons_self] at hlk
                    have hout := Option.some.inj hlk
                    subst hout
                    refine ⟨hmk.2.2.2.1, ?_, hev_out⟩
                    dsimp only
                    have := hmk.2.2.2.2.1
                    simp only [nodeRank] at this
                    omega
                  · have hbeq : ((a, b) == (u₁, u₂)) = false := beq_false_of_ne hab
                    simp only [List.lookup, hbeq] at hlk
                    rw [hex]
                    exact apply_memo_ok_append hinv.wo hinv.memo_ok a b out' hlk }
            refine ⟨hinv3, ⟨ex, hex⟩, hmk.2.2.2.1, ?_, hev_out, ?_, by omega, by omega, by omega⟩
            · have := hmk.2.2.2.2.1
              simp only [nodeRank] at this
              omega
            · intro q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Or.inr (Nat.le_refl _)
              · exact Or.inl hq'

/-- Helper: any duplicate-free list of pairs in `[0, m₁) × [0, m₂)` has length `≤ m₁ * m₂`. -/
theorem nodup_pairs_length_le {l : List (Nat × Nat)} {m₁ m₂ : Nat}
    (hnodup : l.Nodup) (hlt : ∀ p ∈ l, p.1 < m₁ ∧ p.2 < m₂) :
    l.length ≤ m₁ * m₂ := by
  classical
  let f : (Nat × Nat) → Nat := fun p => p.1 * m₂ + p.2
  have hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a ha
    have hb' := hlt b hb
    have hm2 : 0 < m₂ := Nat.lt_of_le_of_lt (Nat.zero_le a.2) ha'.2
    have hq : a.1 = b.1 := by
      have h1 : (a.1 * m₂ + a.2) / m₂ = a.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt ha'.2, Nat.zero_add]
      have h2 : (b.1 * m₂ + b.2) / m₂ = b.1 := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm2, Nat.div_eq_of_lt hb'.2, Nat.zero_add]
      rw [← h1, ← h2]
      exact congrArg (· / m₂) heq
    have hr : a.2 = b.2 := by
      have : a.1 * m₂ + a.2 = b.1 * m₂ + b.2 := heq
      rw [hq] at this
      omega
    exact Prod.ext hq hr
  have hmap_nodup : (l.map f).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    exact fun a ha b hb heq => hinj a ha b hb heq
  have hmap_lt : ∀ x ∈ l.map f, x < m₁ * m₂ := by
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have hp' := hlt p hp
    have h1 : (p.1 + 1) * m₂ ≤ m₁ * m₂ := Nat.mul_le_mul_right m₂ hp'.1
    calc p.1 * m₂ + p.2 < p.1 * m₂ + m₂ := Nat.add_lt_add_left hp'.2 _
      _ = (p.1 + 1) * m₂ := by rw [Nat.succ_mul]
      _ ≤ m₁ * m₂ := h1
  have hlen := nodup_length_le_of_lt hmap_nodup hmap_lt
  simpa using hlen

/-- The empty initial `ApplyState` satisfies `ApplyInv`. -/
theorem applyInv_empty {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : OBDD n) : ApplyInv op π G₁ G₂ ⟨[], [], 0, 0⟩ where
  wo := fun _ hu => by cases hu
  nr := fun _ hu => by cases hu
  ndup := fun _ _ hu => by cases hu
  len_le := Nat.le_refl 0
  misses_eq := rfl
  keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  memo_ok := fun _ _ _ h => by cases h

/-- Exact semantics of `bddApply op π G₁ G₂`. -/
theorem bddApply_eval {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : OBDD n) (hwo₁ : WellOrdered π G₁) (hwo₂ : WellOrdered π G₂) (x : Fin n → Bool) :
    evalOBDD (bddApply op π G₁ G₂) x = op (evalOBDD G₁ x) (evalOBDD G₂ x) := by
  have h := applyRec_spec op π G₁ G₂ hwo₁ hwo₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩
    hwo₁.root_lt hwo₂.root_lt (by omega) (applyInv_empty op π G₁ G₂)
  unfold bddApply bddApplyState
  have hwoRaw : WellOrdered π ⟨(applyRec op π G₁ G₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩).1.table,
      (applyRec op π G₁ G₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩).2⟩ :=
    ⟨h.2.2.1, h.1.wo⟩
  rw [pruneUnreachable_eval hwoRaw x]
  exact h.2.2.2.2.1 x

/-- `bddApply op π G₁ G₂` always returns a fully reduced ROBDD. -/
theorem bddApply_isReduced {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : OBDD n) (hwo₁ : WellOrdered π G₁) (hwo₂ : WellOrdered π G₂) :
    IsReduced π (bddApply op π G₁ G₂) := by
  have h := applyRec_spec op π G₁ G₂ hwo₁ hwo₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩
    hwo₁.root_lt hwo₂.root_lt (by omega) (applyInv_empty op π G₁ G₂)
  unfold bddApply bddApplyState
  have hwoRaw : WellOrdered π ⟨(applyRec op π G₁ G₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩).1.table,
      (applyRec op π G₁ G₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩).2⟩ :=
    ⟨h.2.2.1, h.1.wo⟩
  exact
    { wellOrdered := pruneUnreachable_wellOrdered hwoRaw
      allReachable := pruneUnreachable_allReachable hwoRaw
      noRedundant := pruneUnreachable_noRedundant hwoRaw h.1.nr
      noDuplicate := pruneUnreachable_noDuplicate hwoRaw h.1.ndup }

/-- **Flagship Theorem 2a (Bryant 1986, Memoized `APPLY` `O(|G₁| · |G₂|)` Complexity Bound):**
Memoized `bddApply` produces a reduced ROBDD of size `≤ G₁.size * G₂.size`, expands at most
`G₁.size * G₂.size` subproblems (cache misses), and makes at most `2 * (G₁.size * G₂.size) + 1`
total recursive calls. -/
theorem bryant86_apply_poly_size {n : Nat} (op : Bool → Bool → Bool) (π : Equiv.Perm (Fin n))
    (G₁ G₂ : OBDD n) (hwo₁ : WellOrdered π G₁) (hwo₂ : WellOrdered π G₂) :
    (bddApply op π G₁ G₂).size ≤ G₁.size * G₂.size ∧
    (bddApplyState op π G₁ G₂).1.misses ≤ G₁.size * G₂.size ∧
    (bddApplyState op π G₁ G₂).1.visits ≤ 2 * (G₁.size * G₂.size) + 1 := by
  have h := applyRec_spec op π G₁ G₂ hwo₁ hwo₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩
    hwo₁.root_lt hwo₂.root_lt (by omega) (applyInv_empty op π G₁ G₂)
  dsimp only [bddApply, bddApplyState]
  rcases hres : applyRec op π G₁ G₂ (n + 1) G₁.root G₂.root ⟨[], [], 0, 0⟩ with ⟨st, out⟩
  rw [hres] at h
  dsimp only at h ⊢
  have hkeys_lt : ∀ p ∈ st.memo.map Prod.fst, p.1 < G₁.size ∧ p.2 < G₂.size := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact h.1.keys_lt q hq
  have hmemo_le : st.memo.length ≤ G₁.size * G₂.size := by
    have := nodup_pairs_length_le h.1.keys_nodup hkeys_lt
    simpa using this
  have hmisses_le : st.misses ≤ G₁.size * G₂.size := by
    rw [h.1.misses_eq]; exact hmemo_le
  have htable_le : st.table.length ≤ G₁.size * G₂.size :=
    Nat.le_trans h.1.len_le hmemo_le
  have hsize_le : (pruneUnreachable ⟨st.table, out⟩).size ≤ G₁.size * G₂.size :=
    Nat.le_trans (pruneUnreachable_size_le _) htable_le
  have hvisits_le : st.visits ≤ 2 * (G₁.size * G₂.size) + 1 := by
    have hv := h.2.2.2.2.2.2.2.1
    omega
  exact ⟨hsize_le, hmisses_le, hvisits_le⟩

/-! ## Section 5: Flagship Theorem 2b — Memoized `RESTRICT` (`O(|G|)`) -/

/-- State threaded through Bryant's memoized `RESTRICT` algorithm. -/
structure RestrictState (n : Nat) where
  -- Accumulated reduced output table.
  table : List (BDDNode n)
  -- Memoization cache mapping original vertices `u` to restricted vertices.
  memo : List (Nat × Nat)
  -- Number of cache misses.
  misses : Nat
  -- Total recursive calls.
  visits : Nat

/-- Fuel-bounded memoized restriction `G|_{v := val}`. -/
def restrictRec {n : Nat} (G : OBDD n) (v : Fin n) (val : Bool) :
    Nat → Nat → RestrictState n → RestrictState n × Nat
  | 0, _, st => (st, 0)
  | fuel + 1, u, st =>
    let st0 : RestrictState n := ⟨st.table, st.memo, st.misses, st.visits + 1⟩
    match st0.memo.lookup u with
    | some out => (st0, out)
    | none =>
      match G.nodes[u]? with
      | some (.sink b) =>
        let res := mkNode st0.table (.sink b)
        (⟨res.1, (u, res.2) :: st0.memo, st0.misses + 1, st0.visits⟩, res.2)
      | some (.branch w lo hi) =>
        if w = v then
          let (st1, out) := restrictRec G v val fuel (if val then hi else lo) st0
          (⟨st1.table, (u, out) :: st1.memo, st1.misses + 1, st1.visits⟩, out)
        else
          let (st1, loOut) := restrictRec G v val fuel lo st0
          let (st2, hiOut) := restrictRec G v val fuel hi st1
          let res := mkNode st2.table (.branch w loOut hiOut)
          (⟨res.1, (u, res.2) :: st2.memo, st2.misses + 1, st2.visits⟩, res.2)
      | none => (st0, 0)

/-- Runs memoized `restrictRec` from `G.root`. -/
def bddRestrictState {n : Nat} (G : OBDD n) (v : Fin n) (val : Bool) : RestrictState n × Nat :=
  restrictRec G v val (n + 1) G.root ⟨[], [], 0, 0⟩

/-- **Bryant's Memoized `RESTRICT` Algorithm:** computes the reduced ROBDD for
`fun x => evalOBDD G (Function.update x v val)`. -/
def bddRestrict {n : Nat} (G : OBDD n) (v : Fin n) (val : Bool) : OBDD n :=
  let (st, root) := bddRestrictState G v val
  pruneUnreachable ⟨st.table, root⟩

/-- Invariant maintained across every call to `restrictRec`. -/
structure RestrictInv {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (v : Fin n) (val : Bool)
    (st : RestrictState n) : Prop where
  -- Output table is strictly `π`-ordered.
  wo : WellOrderedNodes π st.table
  -- Output table has no redundant branches.
  nr : NoRedundant st.table
  -- Output table has no duplicates.
  ndup : NoDuplicate st.table
  -- Table length bounded by memo length.
  len_le : st.table.length ≤ st.memo.length
  -- Cache misses equal memo length.
  misses_eq : st.misses = st.memo.length
  -- Memo keys are duplicate-free.
  keys_nodup : (st.memo.map Prod.fst).Nodup
  -- Every memo key is in bounds.
  keys_lt : ∀ p ∈ st.memo, p.1 < G.size
  -- Every cached entry is in bounds, preserves rank non-decrease, and matches restricted semantics.
  memo_ok : ∀ u out, st.memo.lookup u = some out →
    out < st.table.length ∧
    idxRank π G.nodes u ≤ idxRank π st.table out ∧
    (∀ x, evalNode st.table out x = evalNode G.nodes u (Function.update x v val))

/-- Helper: appending to `table` preserves `RestrictInv.memo_ok`. -/
theorem restrict_memo_ok_append {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    {v : Fin n} {val : Bool} {table extra : List (BDDNode n)} {memo : List (Nat × Nat)}
    (hwo : WellOrderedNodes π table)
    (hmemo : ∀ u out, memo.lookup u = some out →
      out < table.length ∧
      idxRank π G.nodes u ≤ idxRank π table out ∧
      (∀ x, evalNode table out x = evalNode G.nodes u (Function.update x v val)))
    (u out : Nat) (h : memo.lookup u = some out) :
    out < (table ++ extra).length ∧
    idxRank π G.nodes u ≤ idxRank π (table ++ extra) out ∧
    (∀ x, evalNode (table ++ extra) out x = evalNode G.nodes u (Function.update x v val)) := by
  obtain ⟨hlt, hrk, hev⟩ := hmemo u out h
  refine ⟨by rw [List.length_append]; omega, ?_, ?_⟩
  · rw [idxRank_append_of_lt π table extra hlt]; exact hrk
  · intro x; rw [evalNode_append extra hwo hlt x]; exact hev x

/-- Core induction proving exact semantics, reduced table invariants, and linear call-count bounds
for `restrictRec`. -/
theorem restrictRec_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (v : Fin n) (val : Bool) :
    ∀ (fuel u : Nat) (st : RestrictState n),
      u < G.size →
      n + 1 - idxRank π G.nodes u ≤ fuel →
      RestrictInv π G v val st →
      let (st', out) := restrictRec G v val fuel u st
      RestrictInv π G v val st' ∧
      (∃ extra, st'.table = st.table ++ extra) ∧
      out < st'.table.length ∧
      idxRank π G.nodes u ≤ idxRank π st'.table out ∧
      (∀ x, evalNode st'.table out x = evalNode G.nodes u (Function.update x v val)) ∧
      (∀ p ∈ st'.memo, p ∈ st.memo ∨ idxRank π G.nodes u ≤ idxRank π G.nodes p.1) ∧
      st.misses ≤ st'.misses ∧
      st'.visits - st.visits ≤ 1 + 2 * (st'.misses - st.misses) ∧
      st.visits ≤ st'.visits
  | 0, u, _, _, hfuel, _ => by
    have := idxRank_le π G.nodes u; omega
  | fuel + 1, u, st, hu, hfuel, hinv => by
    unfold restrictRec
    dsimp only
    cases hlook : st.memo.lookup u with
    | some out =>
      dsimp only
      obtain ⟨hlt, hrk, hev⟩ := hinv.memo_ok u out hlook
      refine ⟨⟨hinv.wo, hinv.nr, hinv.ndup, hinv.len_le, hinv.misses_eq, hinv.keys_nodup,
        hinv.keys_lt, hinv.memo_ok⟩, ⟨[], by simp⟩, hlt, hrk, hev,
        fun p hp => Or.inl hp, Nat.le_refl _, by omega, by omega⟩
    | none =>
      dsimp only
      rw [List.getElem?_eq_getElem hu]
      cases hnd : G.nodes[u] with
      | sink b =>
        dsimp only
        have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hmk := mkNode_invariants hinv.wo hinv.nr hinv.ndup (nd := .sink b) trivial
        obtain ⟨ex, hex, _⟩ := mkNode_extends st.table (.sink b)
        have hfresh : u ∉ st.memo.map Prod.fst := not_mem_map_fst_of_lookup_eq_none hlook
        have hev : ∀ x, evalNode (mkNode st.table (.sink b)).1 (mkNode st.table (.sink b)).2 x =
            evalNode G.nodes u (Function.update x v val) := by
          intro x; rw [hmk.2.2.2.2.2 x, evalNode_sink G.nodes u b hgu]
        have hinv' : RestrictInv π G v val
            ⟨(mkNode st.table (.sink b)).1, (u, (mkNode st.table (.sink b)).2) :: st.memo,
              st.misses + 1, st.visits + 1⟩ :=
          { wo := hmk.1, nr := hmk.2.1, ndup := hmk.2.2.1
            len_le := by have := mkNode_length_le st.table (.sink b); have := hinv.len_le; simp; omega
            misses_eq := by simp [hinv.misses_eq]
            keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
            keys_lt := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact hu
              · exact hinv.keys_lt p hp'
            memo_ok := by
              intro a out' hlk
              by_cases hau : a = u
              · subst hau; simp only [List.lookup_cons_self] at hlk
                have hout := Option.some.inj hlk; subst hout
                refine ⟨hmk.2.2.2.1, ?_, hev⟩
                rw [idxRank_getElem π G.nodes a hu, hnd]; exact hmk.2.2.2.2.1
              · have hbeq : (a == u) = false := beq_false_of_ne hau
                simp only [List.lookup, hbeq] at hlk
                rw [hex]; exact restrict_memo_ok_append hinv.wo hinv.memo_ok a out' hlk }
        refine ⟨hinv', ⟨ex, hex⟩, hmk.2.2.2.1, ?_, hev, ?_, by omega, by omega, by omega⟩
        · rw [idxRank_getElem π G.nodes u hu, hnd]; exact hmk.2.2.2.2.1
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr (Nat.le_refl _)
          · exact Or.inl hp'
      | branch w lo hi =>
        dsimp only
        have hc := hwo.nodes_wo u hu w lo hi hnd
        have hgu : G.nodes[u]? = some (.branch w lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hrk_u : idxRank π G.nodes u = (π.symm w).val := by
          rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
        let st0 : RestrictState n := ⟨st.table, st.memo, st.misses, st.visits + 1⟩
        have hinv0 : RestrictInv π G v val st0 :=
          ⟨hinv.wo, hinv.nr, hinv.ndup, hinv.len_le, hinv.misses_eq,
            hinv.keys_nodup, hinv.keys_lt, hinv.memo_ok⟩
        by_cases hwv : w = v
        · subst hwv
          simp only [↓reduceIte]
          set child := if val then hi else lo
          have hch_lt : child < G.size := by cases val <;> [exact hc.1; exact hc.2.1]
          have hch_rk : idxRank π G.nodes u < idxRank π G.nodes child := by
            rw [hrk_u]; cases val <;> [exact hc.2.2.1; exact hc.2.2.2]
          set call1 := restrictRec G w val fuel child st0
          have ih1 : RestrictInv π G w val call1.1 ∧
              (∃ extra, call1.1.table = st0.table ++ extra) ∧
              call1.2 < call1.1.table.length ∧
              idxRank π G.nodes child ≤ idxRank π call1.1.table call1.2 ∧
              (∀ x, evalNode call1.1.table call1.2 x =
                evalNode G.nodes child (Function.update x w val)) ∧
              (∀ p ∈ call1.1.memo, p ∈ st0.memo ∨
                idxRank π G.nodes child ≤ idxRank π G.nodes p.1) ∧
              st0.misses ≤ call1.1.misses ∧
              call1.1.visits - st0.visits ≤ 1 + 2 * (call1.1.misses - st0.misses) ∧
              st0.visits ≤ call1.1.visits :=
            restrictRec_spec hwo w val fuel child st0 hch_lt (by omega) hinv0
          obtain ⟨hinv1, ⟨ex1, hex1⟩, hout_lt, hout_rk, hout_ev, hmemo1, hm1, hv1_b, hv1_le⟩ := ih1
          have hfresh : u ∉ call1.1.memo.map Prod.fst := by
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨q, hq, hq_eq⟩ := hmem
            rcases hmemo1 q hq with hq0 | hgt1
            · exact not_mem_map_fst_of_lookup_eq_none hlook (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
            · rw [hq_eq] at hgt1; omega
          have hev_u : ∀ x, evalNode call1.1.table call1.2 x =
              evalNode G.nodes u (Function.update x w val) := by
            intro x
            rw [hout_ev x, evalNode_branch hwo.nodes_wo hgu]
            simp only [Function.update_self]
            cases val <;> rfl
          have hinv' : RestrictInv π G w val
              ⟨call1.1.table, (u, call1.2) :: call1.1.memo, call1.1.misses + 1, call1.1.visits⟩ :=
            { wo := hinv1.wo, nr := hinv1.nr, ndup := hinv1.ndup
              len_le := by have := hinv1.len_le; simp; omega
              misses_eq := by simp [hinv1.misses_eq]
              keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv1.keys_nodup⟩
              keys_lt := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hu
                · exact hinv1.keys_lt p hp'
              memo_ok := by
                intro a out' hlk
                by_cases hau : a = u
                · subst hau; simp only [List.lookup_cons_self] at hlk
                  have hout := Option.some.inj hlk; subst hout
                  exact ⟨hout_lt, Nat.le_trans (Nat.le_of_lt hch_rk) hout_rk, hev_u⟩
                · have hbeq : (a == u) = false := beq_false_of_ne hau
                  simp only [List.lookup, hbeq] at hlk
                  exact hinv1.memo_ok a out' hlk }
          dsimp only [st0] at hex1 hm1 hv1_b hv1_le
          refine ⟨hinv', ⟨ex1, hex1⟩, hout_lt, Nat.le_trans (Nat.le_of_lt hch_rk) hout_rk,
            hev_u, ?_, by omega, by omega, by omega⟩
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact Or.inr (Nat.le_refl _)
            · rcases hmemo1 p hp' with hp0 | hgt
              · exact Or.inl hp0
              · exact Or.inr (by omega)
        · simp only [hwv, ↓reduceIte]
          set call1 := restrictRec G v val fuel lo st0
          have ih1 : RestrictInv π G v val call1.1 ∧
              (∃ extra, call1.1.table = st0.table ++ extra) ∧
              call1.2 < call1.1.table.length ∧
              idxRank π G.nodes lo ≤ idxRank π call1.1.table call1.2 ∧
              (∀ x, evalNode call1.1.table call1.2 x =
                evalNode G.nodes lo (Function.update x v val)) ∧
              (∀ p ∈ call1.1.memo, p ∈ st0.memo ∨
                idxRank π G.nodes lo ≤ idxRank π G.nodes p.1) ∧
              st0.misses ≤ call1.1.misses ∧
              call1.1.visits - st0.visits ≤ 1 + 2 * (call1.1.misses - st0.misses) ∧
              st0.visits ≤ call1.1.visits :=
            restrictRec_spec hwo v val fuel lo st0 hc.1 (by omega) hinv0
          obtain ⟨hinv1, ⟨ex1, hex1⟩, hlo_lt, hlo_rk, hlo_ev, hmemo1, hm1, hv1_b, hv1_le⟩ := ih1
          set call2 := restrictRec G v val fuel hi call1.1
          have ih2 : RestrictInv π G v val call2.1 ∧
              (∃ extra, call2.1.table = call1.1.table ++ extra) ∧
              call2.2 < call2.1.table.length ∧
              idxRank π G.nodes hi ≤ idxRank π call2.1.table call2.2 ∧
              (∀ x, evalNode call2.1.table call2.2 x =
                evalNode G.nodes hi (Function.update x v val)) ∧
              (∀ p ∈ call2.1.memo, p ∈ call1.1.memo ∨
                idxRank π G.nodes hi ≤ idxRank π G.nodes p.1) ∧
              call1.1.misses ≤ call2.1.misses ∧
              call2.1.visits - call1.1.visits ≤ 1 + 2 * (call2.1.misses - call1.1.misses) ∧
              call1.1.visits ≤ call2.1.visits :=
            restrictRec_spec hwo v val fuel hi call1.1 hc.2.1 (by omega) hinv1
          obtain ⟨hinv2, ⟨ex2, hex2⟩, hhi_lt, hhi_rk, hhi_ev, hmemo2, hm2, hv2_b, hv2_le⟩ := ih2
          have hlo_lt2 : call1.2 < call2.1.table.length := by rw [hex2, List.length_append]; omega
          have hlo_rk2 : idxRank π G.nodes lo ≤ idxRank π call2.1.table call1.2 := by
            rw [hex2, idxRank_append_of_lt π call1.1.table ex2 hlo_lt]; exact hlo_rk
          have hval : ValidNewNode π call2.1.table (.branch w call1.2 call2.2) :=
            ⟨hlo_lt2, hhi_lt, Nat.lt_of_lt_of_le hc.2.2.1 hlo_rk2,
              Nat.lt_of_lt_of_le hc.2.2.2 hhi_rk⟩
          have hmk := mkNode_invariants hinv2.wo hinv2.nr hinv2.ndup hval
          obtain ⟨ex3, hex3, _⟩ := mkNode_extends call2.1.table (.branch w call1.2 call2.2)
          have hfresh : u ∉ call2.1.memo.map Prod.fst := by
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨q, hq, hq_eq⟩ := hmem
            rcases hmemo2 q hq with hq1 | hgt2
            · rcases hmemo1 q hq1 with hq0 | hgt1
              · exact not_mem_map_fst_of_lookup_eq_none hlook (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
              · rw [hq_eq] at hgt1; omega
            · rw [hq_eq] at hgt2; omega
          have hlo_ev2 : ∀ x, evalNode call2.1.table call1.2 x =
              evalNode G.nodes lo (Function.update x v val) := by
            intro x
            rw [hex2, evalNode_append ex2 hinv1.wo hlo_lt x]
            exact hlo_ev x
          have hev_u : ∀ x, evalNode (mkNode call2.1.table (.branch w call1.2 call2.2)).1
              (mkNode call2.1.table (.branch w call1.2 call2.2)).2 x =
              evalNode G.nodes u (Function.update x v val) := by
            intro x
            have h := hmk.2.2.2.2.2 x
            dsimp only at h
            rw [h, evalNode_branch hwo.nodes_wo hgu, Function.update_of_ne hwv,
                hlo_ev2 x, hhi_ev x]
          have hinv' : RestrictInv π G v val
              ⟨(mkNode call2.1.table (.branch w call1.2 call2.2)).1,
                (u, (mkNode call2.1.table (.branch w call1.2 call2.2)).2) :: call2.1.memo,
                call2.1.misses + 1, call2.1.visits⟩ :=
            { wo := hmk.1, nr := hmk.2.1, ndup := hmk.2.2.1
              len_le := by
                have := mkNode_length_le call2.1.table (.branch w call1.2 call2.2)
                have := hinv2.len_le; simp; omega
              misses_eq := by simp [hinv2.misses_eq]
              keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv2.keys_nodup⟩
              keys_lt := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hu
                · exact hinv2.keys_lt p hp'
              memo_ok := by
                intro a out' hlk
                by_cases hau : a = u
                · subst hau; simp only [List.lookup_cons_self] at hlk
                  have hout := Option.some.inj hlk; subst hout
                  refine ⟨hmk.2.2.2.1, ?_, hev_u⟩
                  rw [hrk_u]; exact hmk.2.2.2.2.1
                · have hbeq : (a == u) = false := beq_false_of_ne hau
                  simp only [List.lookup, hbeq] at hlk
                  rw [hex3]; exact restrict_memo_ok_append hinv2.wo hinv2.memo_ok a out' hlk }
          dsimp only [st0] at hex1 hm1 hv1_b hv1_le
          refine ⟨hinv', ⟨ex1 ++ ex2 ++ ex3, by rw [hex3, hex2, hex1]; simp [List.append_assoc]⟩,
            hmk.2.2.2.1, ?_, hev_u, ?_, by omega, by omega, by omega⟩
          · rw [hrk_u]; exact hmk.2.2.2.2.1
          · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
            · exact Or.inr (Nat.le_refl _)
            · rcases hmemo2 p hp' with hp1 | hgt2
              · rcases hmemo1 p hp1 with hp0 | hgt1
                · exact Or.inl hp0
                · exact Or.inr (by omega)
              · exact Or.inr (by omega)

/-- Initial empty `RestrictState` satisfies `RestrictInv`. -/
theorem restrictInv_empty {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (v : Fin n) (val : Bool) :
    RestrictInv π G v val ⟨[], [], 0, 0⟩ where
  wo := fun _ hu => by cases hu
  nr := fun _ hu => by cases hu
  ndup := fun _ _ hu => by cases hu
  len_le := Nat.le_refl 0
  misses_eq := rfl
  keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  memo_ok := fun _ _ h => by cases h

/-- Exact semantics of `bddRestrict G v val`. -/
theorem bddRestrict_eval {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (v : Fin n) (val : Bool) (x : Fin n → Bool) :
    evalOBDD (bddRestrict G v val) x = evalOBDD G (Function.update x v val) := by
  have h := restrictRec_spec hwo v val (n + 1) G.root ⟨[], [], 0, 0⟩
    hwo.root_lt (by omega) (restrictInv_empty π G v val)
  unfold bddRestrict bddRestrictState
  have hwoRaw : WellOrdered π ⟨(restrictRec G v val (n + 1) G.root ⟨[], [], 0, 0⟩).1.table,
      (restrictRec G v val (n + 1) G.root ⟨[], [], 0, 0⟩).2⟩ := ⟨h.2.2.1, h.1.wo⟩
  rw [pruneUnreachable_eval hwoRaw x]
  exact h.2.2.2.2.1 x

/-- `bddRestrict G v val` always returns a fully reduced ROBDD. -/
theorem bddRestrict_isReduced {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (v : Fin n) (val : Bool) :
    IsReduced π (bddRestrict G v val) := by
  have h := restrictRec_spec hwo v val (n + 1) G.root ⟨[], [], 0, 0⟩
    hwo.root_lt (by omega) (restrictInv_empty π G v val)
  unfold bddRestrict bddRestrictState
  have hwoRaw : WellOrdered π ⟨(restrictRec G v val (n + 1) G.root ⟨[], [], 0, 0⟩).1.table,
      (restrictRec G v val (n + 1) G.root ⟨[], [], 0, 0⟩).2⟩ := ⟨h.2.2.1, h.1.wo⟩
  exact
    { wellOrdered := pruneUnreachable_wellOrdered hwoRaw
      allReachable := pruneUnreachable_allReachable hwoRaw
      noRedundant := pruneUnreachable_noRedundant hwoRaw h.1.nr
      noDuplicate := pruneUnreachable_noDuplicate hwoRaw h.1.ndup }

/-- **Linear `O(|G|)` Complexity Bound for `bddRestrict`:** node count `≤ G.size`, cache misses
`≤ G.size`, and total recursive calls `≤ 2 * G.size + 1`. -/
theorem bddRestrict_linear_size {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) (v : Fin n) (val : Bool) :
    (bddRestrict G v val).size ≤ G.size ∧
    (bddRestrictState G v val).1.misses ≤ G.size ∧
    (bddRestrictState G v val).1.visits ≤ 2 * G.size + 1 := by
  have h := restrictRec_spec hwo v val (n + 1) G.root ⟨[], [], 0, 0⟩
    hwo.root_lt (by omega) (restrictInv_empty π G v val)
  dsimp only [bddRestrict, bddRestrictState]
  rcases hres : restrictRec G v val (n + 1) G.root ⟨[], [], 0, 0⟩ with ⟨st, out⟩
  rw [hres] at h
  dsimp only at h ⊢
  have hkeys_lt : ∀ u ∈ st.memo.map Prod.fst, u < G.size := by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact h.1.keys_lt q hq
  have hmemo_le : st.memo.length ≤ G.size := by
    have := nodup_length_le_of_lt h.1.keys_nodup hkeys_lt
    simpa using this
  have hmisses_le : st.misses ≤ G.size := by
    rw [h.1.misses_eq]; exact hmemo_le
  have hsize_le : (pruneUnreachable ⟨st.table, out⟩).size ≤ G.size :=
    Nat.le_trans (pruneUnreachable_size_le _) (Nat.le_trans h.1.len_le hmemo_le)
  have hvisits_le : st.visits ≤ 2 * G.size + 1 := by
    have hv := h.2.2.2.2.2.2.2.1
    omega
  exact ⟨hsize_le, hmisses_le, hvisits_le⟩

/-! ## Section 6: Flagship Theorem 2c — Memoized `#SAT` Model Counting (`O(|G|)`) -/

/-- State threaded through Bryant's memoized `#SAT` model-counting recursion. -/
structure SatCountState where
  -- Memoization cache mapping vertex `u` to its suffix satisfying-assignment count.
  memo : List (Nat × Nat)
  -- Number of cache misses.
  misses : Nat
  -- Total recursive calls.
  visits : Nat

/-- Fuel-bounded memoized suffix model-counting recursion (Bryant 1986, Section 4.4). -/
def satCountRec {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    Nat → Nat → SatCountState → SatCountState × Nat
  | 0, _, st => (st, 0)
  | fuel + 1, u, st =>
    let st0 : SatCountState := ⟨st.memo, st.misses, st.visits + 1⟩
    match st0.memo.lookup u with
    | some c => (st0, c)
    | none =>
      match G.nodes[u]? with
      | some (.sink b) =>
        let c := if b then 1 else 0
        (⟨(u, c) :: st0.memo, st0.misses + 1, st0.visits⟩, c)
      | some (.branch v lo hi) =>
        let r := (π.symm v).val
        let rLo := idxRank π G.nodes lo
        let rHi := idxRank π G.nodes hi
        let (st1, cLo) := satCountRec π G fuel lo st0
        let (st2, cHi) := satCountRec π G fuel hi st1
        let c := 2 ^ (rLo - r - 1) * cLo + 2 ^ (rHi - r - 1) * cHi
        (⟨(u, c) :: st2.memo, st2.misses + 1, st2.visits⟩, c)
      | none => (st0, 0)

/-- Runs memoized `satCountRec` from `G.root`. -/
def bddSatCountState {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : SatCountState × Nat :=
  satCountRec π G (n + 1) G.root ⟨[], 0, 0⟩

/-- **Bryant's `O(|G|)` `#SAT` Model Counter:** returns the exact number of satisfying assignments
`x : Fin n → Bool` of `evalOBDD G`. -/
def bddSatCount {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Nat :=
  let (_, cRoot) := bddSatCountState π G
  2 ^ (idxRank π G.nodes G.root) * cRoot

/-- Embeds a suffix assignment `y : Fin (n - r) → Bool` into `Fin n → Bool` by setting variables of
`π`-rank `< r` to `false` and variables of `π`-rank `≥ r` via `y`. -/
def embedSuffix {n : Nat} (π : Equiv.Perm (Fin n)) (r : Nat) (y : Fin (n - r) → Bool) :
    Fin n → Bool :=
  fun j => if h : r ≤ (π.symm j).val then y ⟨(π.symm j).val - r, by omega⟩ else false

/-- Exact number of suffix assignments `y : Fin (n - r) → Bool` satisfying `evalNode G.nodes u`. -/
noncomputable def suffixSatCard {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (u : Nat)
    (r : Nat) : Nat := by
  classical
  exact (Finset.univ.filter (fun y : Fin (n - r) → Bool =>
    evalNode G.nodes u (embedSuffix π r y) = true)).card

/-- Scaling lemma: raising the suffix starting threshold from `r₁` to `r₂` (when `u` has rank `≥ r₂`)
scales `suffixSatCard` by `2 ^ (r₂ - r₁)`. -/
theorem suffixSatCard_shift {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrderedNodes π G.nodes) {u : Nat} (hu : u < G.size) {r₁ r₂ : Nat}
    (h12 : r₁ ≤ r₂) (h2u : r₂ ≤ idxRank π G.nodes u) :
    suffixSatCard π G u r₁ = 2 ^ (r₂ - r₁) * suffixSatCard π G u r₂ := by
  classical
  have hr2_le : r₂ ≤ n := Nat.le_trans h2u (idxRank_le π G.nodes u)
  -- Bijection between `Fin (n - r₁) → Bool` and `(Fin (r₂ - r₁) → Bool) × (Fin (n - r₂) → Bool)`.
  let split : (Fin (n - r₁) → Bool) ≃ (Fin (r₂ - r₁) → Bool) × (Fin (n - r₂) → Bool) :=
    { toFun := fun y =>
        (fun i => y ⟨i.val, by omega⟩, fun j => y ⟨(r₂ - r₁) + j.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < r₂ - r₁ then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - (r₂ - r₁), by omega⟩
      left_inv := by
        intro y
        funext i
        by_cases h : i.val < r₂ - r₁
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega
      right_inv := by
        rintro ⟨a, b⟩
        ext i
        · simp [i.isLt]
        · have hnot : ¬ ((r₂ - r₁) + i.val < r₂ - r₁) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  have hev_eq : ∀ y : Fin (n - r₁) → Bool,
      evalNode G.nodes u (embedSuffix π r₁ y) =
      evalNode G.nodes u (embedSuffix π r₂ (split y).2) := by
    intro y
    refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π G.nodes u) u hu _ _ (Nat.le_refl _) ?_
    intro j hj
    have hj2 : r₂ ≤ (π.symm j).val := Nat.le_trans h2u hj
    have hj1 : r₁ ≤ (π.symm j).val := Nat.le_trans h12 hj2
    simp only [embedSuffix, hj1, hj2, ↓reduceDIte, split]
    congr 1; apply Fin.ext; dsimp only; omega
  unfold suffixSatCard
  have hbij : (Finset.univ.filter fun y : Fin (n - r₁) → Bool =>
      evalNode G.nodes u (embedSuffix π r₁ y) = true).card =
      ((Finset.univ : Finset (Fin (r₂ - r₁) → Bool)) ×ˢ
        (Finset.univ.filter fun z : Fin (n - r₂) → Bool =>
          evalNode G.nodes u (embedSuffix π r₂ z) = true)).card := by
    refine Finset.card_bij (fun y _ => split y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and]
      rw [← hev_eq y]; exact hy
    · intro y₁ _ y₂ _ heq
      exact split.injective heq
    · rintro ⟨a, b⟩ hab
      simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_filter, true_and] at hab
      refine ⟨split.symm (a, b), ?_, split.apply_symm_apply (a, b)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hev_eq, split.apply_symm_apply]
      exact hab
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]

/-- Shannon splitting of `suffixSatCard` at a branch vertex `u` of rank `r = (π.symm v).val`. -/
theorem suffixSatCard_branch {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrderedNodes π G.nodes) {u : Nat} (hu : u < G.size) {v : Fin n} {lo hi : Nat}
    (hnd : G.nodes[u] = .branch v lo hi) :
    suffixSatCard π G u (π.symm v).val =
      2 ^ (idxRank π G.nodes lo - (π.symm v).val - 1) *
        suffixSatCard π G lo (idxRank π G.nodes lo) +
      2 ^ (idxRank π G.nodes hi - (π.symm v).val - 1) *
        suffixSatCard π G hi (idxRank π G.nodes hi) := by
  classical
  set r := (π.symm v).val
  have hr_lt : r < n := (π.symm v).isLt
  have hc := hwo u hu v lo hi hnd
  have hgu : G.nodes[u]? = some (.branch v lo hi) := by rw [List.getElem?_eq_getElem hu, hnd]
  let split1 : (Fin (n - r) → Bool) ≃ Bool × (Fin (n - (r + 1)) → Bool) :=
    { toFun := fun y => (y ⟨0, by omega⟩, fun i => y ⟨i.val + 1, by omega⟩)
      invFun := fun p i =>
        if h : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
      left_inv := by
        intro y; funext i
        by_cases h : i.val = 0
        · simp only [h, ↓reduceDIte]; congr 1; exact Fin.ext h.symm
        · simp only [h, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega
      right_inv := by
        rintro ⟨b, z⟩; ext i
        · simp
        · simp }
  have hev_split : ∀ y : Fin (n - r) → Bool,
      evalNode G.nodes u (embedSuffix π r y) =
      if (split1 y).1 then evalNode G.nodes hi (embedSuffix π (r + 1) (split1 y).2)
      else evalNode G.nodes lo (embedSuffix π (r + 1) (split1 y).2) := by
    intro y
    rw [evalNode_branch hwo hgu]
    have hv_val : embedSuffix π r y v = (split1 y).1 := by
      have hle : r ≤ (π.symm v).val := Nat.le_refl r
      simp only [embedSuffix, hle, ↓reduceDIte, split1]
      congr 1; apply Fin.ext; dsimp only; omega
    rw [hv_val]
    cases (split1 y).1
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π G.nodes lo) lo hc.1 _ _
        (Nat.le_refl _) ?_
      intro j hj
      have hj1 : r + 1 ≤ (π.symm j).val := by omega
      have hj0 : r ≤ (π.symm j).val := by omega
      simp only [embedSuffix, hj0, hj1, ↓reduceDIte, split1]
      congr 1; apply Fin.ext; dsimp only; omega
    · simp only [↓reduceIte]
      refine evalNode_eq_of_agree_ge_rank hwo (n - idxRank π G.nodes hi) hi hc.2.1 _ _
        (Nat.le_refl _) ?_
      intro j hj
      have hj1 : r + 1 ≤ (π.symm j).val := by omega
      have hj0 : r ≤ (π.symm j).val := by omega
      simp only [embedSuffix, hj0, hj1, ↓reduceDIte, split1]
      congr 1; apply Fin.ext; dsimp only; omega
  have hpart : suffixSatCard π G u r =
      suffixSatCard π G lo (r + 1) + suffixSatCard π G hi (r + 1) := by
    unfold suffixSatCard
    let S0 := (Finset.univ.filter fun y : Fin (n - r) → Bool =>
      evalNode G.nodes u (embedSuffix π r y) = true)
    let Sfalse := S0.filter (fun y => (split1 y).1 = false)
    let Strue := S0.filter (fun y => (split1 y).1 = true)
    have hunion : S0 = Sfalse ∪ Strue := by
      ext y; simp only [Sfalse, Strue, Finset.mem_union, Finset.mem_filter]
      cases (split1 y).1 <;> simp
    have hdisj : Disjoint Sfalse Strue := by
      rw [Finset.disjoint_left]
      intro y hf ht
      simp only [Sfalse, Strue, Finset.mem_filter] at hf ht
      rw [hf.2] at ht; cases ht.2
    have hcard_f : Sfalse.card = (Finset.univ.filter fun z : Fin (n - (r + 1)) → Bool =>
        evalNode G.nodes lo (embedSuffix π (r + 1) z) = true).card := by
      refine Finset.card_bij (fun y _ => (split1 y).2) ?_ ?_ ?_
      · intro y hy
        simp only [Sfalse, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hev_split y; rw [hy.2] at h; simpa [h] using hy.1
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Sfalse, Finset.mem_filter] at hy₁ hy₂
        exact split1.injective (Prod.ext (hy₁.2.trans hy₂.2.symm) heq)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨split1.symm (false, z), ?_, by simp⟩
        simp only [Sfalse, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hev_split (split1.symm (false, z))
        rw [split1.apply_symm_apply] at h
        simpa [h] using hz
    have hcard_t : Strue.card = (Finset.univ.filter fun z : Fin (n - (r + 1)) → Bool =>
        evalNode G.nodes hi (embedSuffix π (r + 1) z) = true).card := by
      refine Finset.card_bij (fun y _ => (split1 y).2) ?_ ?_ ?_
      · intro y hy
        simp only [Strue, S0, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hev_split y; rw [hy.2] at h; simpa [h] using hy.1
      · intro y₁ hy₁ y₂ hy₂ heq
        simp only [Strue, Finset.mem_filter] at hy₁ hy₂
        exact split1.injective (Prod.ext (hy₁.2.trans hy₂.2.symm) heq)
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
        refine ⟨split1.symm (true, z), ?_, by simp⟩
        simp only [Strue, S0, Finset.mem_filter, Finset.mem_univ, true_and]
        have h := hev_split (split1.symm (true, z))
        rw [split1.apply_symm_apply] at h
        simpa [h] using hz
    change S0.card = _
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard_f, hcard_t]
  rw [hpart,
      suffixSatCard_shift hwo hc.1 (by omega) (Nat.le_refl _),
      suffixSatCard_shift hwo hc.2.1 (by omega) (Nat.le_refl _)]
  have h1 : idxRank π G.nodes lo - (r + 1) = idxRank π G.nodes lo - r - 1 := by omega
  have h2 : idxRank π G.nodes hi - (r + 1) = idxRank π G.nodes hi - r - 1 := by omega
  rw [h1, h2]

/-- Invariant maintained across every call to `satCountRec`. -/
structure SatCountInv {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (st : SatCountState) : Prop where
  -- Cache misses equal memo length.
  misses_eq : st.misses = st.memo.length
  -- Memo keys are duplicate-free.
  keys_nodup : (st.memo.map Prod.fst).Nodup
  -- Memo keys are valid vertex indices of `G`.
  keys_lt : ∀ p ∈ st.memo, p.1 < G.size
  -- Every cached value equals `suffixSatCard π G u (idxRank π G.nodes u)`.
  memo_ok : ∀ u c, st.memo.lookup u = some c → c = suffixSatCard π G u (idxRank π G.nodes u)

/-- Core induction proving exact `#SAT` suffix-count correctness and `O(|G|)` call count for
`satCountRec`. -/
theorem satCountRec_spec {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) :
    ∀ (fuel u : Nat) (st : SatCountState),
      u < G.size →
      n + 1 - idxRank π G.nodes u ≤ fuel →
      SatCountInv π G st →
      let (st', c) := satCountRec π G fuel u st
      SatCountInv π G st' ∧
      c = suffixSatCard π G u (idxRank π G.nodes u) ∧
      (∀ p ∈ st'.memo, p ∈ st.memo ∨ idxRank π G.nodes u ≤ idxRank π G.nodes p.1) ∧
      st.misses ≤ st'.misses ∧
      st'.visits - st.visits ≤ 1 + 2 * (st'.misses - st.misses) ∧
      st.visits ≤ st'.visits
  | 0, u, _, _, hfuel, _ => by
    have := idxRank_le π G.nodes u; omega
  | fuel + 1, u, st, hu, hfuel, hinv => by
    unfold satCountRec
    dsimp only
    cases hlook : st.memo.lookup u with
    | some c =>
      dsimp only
      refine ⟨⟨hinv.misses_eq, hinv.keys_nodup, hinv.keys_lt, hinv.memo_ok⟩,
        hinv.memo_ok u c hlook, fun p hp => Or.inl hp, Nat.le_refl _, by omega, by omega⟩
    | none =>
      dsimp only
      rw [List.getElem?_eq_getElem hu]
      cases hnd : G.nodes[u] with
      | sink b =>
        dsimp only
        have hgu : G.nodes[u]? = some (.sink b) := by rw [List.getElem?_eq_getElem hu, hnd]
        have hrk : idxRank π G.nodes u = n := by
          rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
        have hcard : suffixSatCard π G u (idxRank π G.nodes u) = if b then 1 else 0 := by
          rw [hrk]
          unfold suffixSatCard
          have hev : ∀ y : Fin (n - n) → Bool, evalNode G.nodes u (embedSuffix π n y) = b :=
            fun y => evalNode_sink G.nodes u b hgu _
          simp only [hev]
          cases b
          · simp
          · simp
        have hfresh : u ∉ st.memo.map Prod.fst := not_mem_map_fst_of_lookup_eq_none hlook
        have hinv' : SatCountInv π G
            ⟨(u, if b then 1 else 0) :: st.memo, st.misses + 1, st.visits + 1⟩ :=
          { misses_eq := by simp [hinv.misses_eq]
            keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv.keys_nodup⟩
            keys_lt := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact hu
              · exact hinv.keys_lt p hp'
            memo_ok := by
              intro a c' hlk
              by_cases hau : a = u
              · subst hau; simp only [List.lookup_cons_self] at hlk
                have hc := Option.some.inj hlk; subst hc; exact hcard.symm
              · have hbeq : (a == u) = false := beq_false_of_ne hau
                simp only [List.lookup, hbeq] at hlk
                exact hinv.memo_ok a c' hlk }
        refine ⟨hinv', hcard.symm, ?_, by omega, by omega, by omega⟩
        intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
        · exact Or.inr (Nat.le_refl _)
        · exact Or.inl hp'
      | branch v lo hi =>
        dsimp only
        have hc := hwo.nodes_wo u hu v lo hi hnd
        have hrk : idxRank π G.nodes u = (π.symm v).val := by
          rw [idxRank_getElem π G.nodes u hu, hnd]; rfl
        let st0 : SatCountState := ⟨st.memo, st.misses, st.visits + 1⟩
        have hinv0 : SatCountInv π G st0 :=
          ⟨hinv.misses_eq, hinv.keys_nodup, hinv.keys_lt, hinv.memo_ok⟩
        set call1 := satCountRec π G fuel lo st0
        have ih1 : SatCountInv π G call1.1 ∧
            call1.2 = suffixSatCard π G lo (idxRank π G.nodes lo) ∧
            (∀ p ∈ call1.1.memo, p ∈ st0.memo ∨ idxRank π G.nodes lo ≤ idxRank π G.nodes p.1) ∧
            st0.misses ≤ call1.1.misses ∧
            call1.1.visits - st0.visits ≤ 1 + 2 * (call1.1.misses - st0.misses) ∧
            st0.visits ≤ call1.1.visits :=
          satCountRec_spec hwo fuel lo st0 hc.1 (by omega) hinv0
        obtain ⟨hinv1, hcLo, hmemo1, hm1, hv1_b, hv1_le⟩ := ih1
        set call2 := satCountRec π G fuel hi call1.1
        have ih2 : SatCountInv π G call2.1 ∧
            call2.2 = suffixSatCard π G hi (idxRank π G.nodes hi) ∧
            (∀ p ∈ call2.1.memo, p ∈ call1.1.memo ∨ idxRank π G.nodes hi ≤ idxRank π G.nodes p.1) ∧
            call1.1.misses ≤ call2.1.misses ∧
            call2.1.visits - call1.1.visits ≤ 1 + 2 * (call2.1.misses - call1.1.misses) ∧
            call1.1.visits ≤ call2.1.visits :=
          satCountRec_spec hwo fuel hi call1.1 hc.2.1 (by omega) hinv1
        obtain ⟨hinv2, hcHi, hmemo2, hm2, hv2_b, hv2_le⟩ := ih2
        have hcard : 2 ^ (idxRank π G.nodes lo - (π.symm v).val - 1) * call1.2 +
            2 ^ (idxRank π G.nodes hi - (π.symm v).val - 1) * call2.2 =
            suffixSatCard π G u (idxRank π G.nodes u) := by
          rw [hrk, suffixSatCard_branch hwo.nodes_wo hu hnd, hcLo, hcHi]
        have hfresh : u ∉ call2.1.memo.map Prod.fst := by
          intro hmem
          rw [List.mem_map] at hmem
          obtain ⟨q, hq, hq_eq⟩ := hmem
          rcases hmemo2 q hq with hq1 | hgt2
          · rcases hmemo1 q hq1 with hq0 | hgt1
            · exact not_mem_map_fst_of_lookup_eq_none hlook (List.mem_map.mpr ⟨q, hq0, hq_eq⟩)
            · rw [hq_eq] at hgt1; omega
          · rw [hq_eq] at hgt2; omega
        have hinv' : SatCountInv π G
            ⟨(u, 2 ^ (idxRank π G.nodes lo - (π.symm v).val - 1) * call1.2 +
              2 ^ (idxRank π G.nodes hi - (π.symm v).val - 1) * call2.2) :: call2.1.memo,
              call2.1.misses + 1, call2.1.visits⟩ :=
          { misses_eq := by simp [hinv2.misses_eq]
            keys_nodup := List.nodup_cons.mpr ⟨hfresh, hinv2.keys_nodup⟩
            keys_lt := by
              intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
              · exact hu
              · exact hinv2.keys_lt p hp'
            memo_ok := by
              intro a c' hlk
              by_cases hau : a = u
              · subst hau; simp only [List.lookup_cons_self] at hlk
                have hc := Option.some.inj hlk; subst hc; exact hcard
              · have hbeq : (a == u) = false := beq_false_of_ne hau
                simp only [List.lookup, hbeq] at hlk
                exact hinv2.memo_ok a c' hlk }
        dsimp only [st0] at hm1 hv1_b hv1_le
        refine ⟨hinv', hcard, ?_, by omega, by omega, by omega⟩
        · intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
          · exact Or.inr (Nat.le_refl _)
          · rcases hmemo2 p hp' with hp1 | hgt2
            · rcases hmemo1 p hp1 with hp0 | hgt1
              · exact Or.inl hp0
              · exact Or.inr (by omega)
            · exact Or.inr (by omega)

/-- Empty initial `SatCountState` satisfies `SatCountInv`. -/
theorem satCountInv_empty {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) :
    SatCountInv π G ⟨[], 0, 0⟩ where
  misses_eq := rfl
  keys_nodup := List.nodup_nil
  keys_lt := fun _ hp => by cases hp
  memo_ok := fun _ _ h => by cases h

/-- **Linear `O(|G|)` Step Bound for `bddSatCount`:** expands at most `G.size` vertices and makes
at most `2 * G.size + 1` total recursive calls. -/
theorem bddSatCount_linear_steps {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) :
    (bddSatCountState π G).1.misses ≤ G.size ∧
    (bddSatCountState π G).1.visits ≤ 2 * G.size + 1 := by
  have h := satCountRec_spec hwo (n + 1) G.root ⟨[], 0, 0⟩ hwo.root_lt (by omega)
    (satCountInv_empty π G)
  dsimp only [bddSatCountState]
  rcases hres : satCountRec π G (n + 1) G.root ⟨[], 0, 0⟩ with ⟨st, cRoot⟩
  rw [hres] at h
  dsimp only at h ⊢
  have hkeys_lt : ∀ u ∈ st.memo.map Prod.fst, u < G.size := by
    intro u hu
    rw [List.mem_map] at hu
    obtain ⟨q, hq, rfl⟩ := hu
    exact h.1.keys_lt q hq
  have hmemo_le : st.memo.length ≤ G.size := by
    have := nodup_length_le_of_lt h.1.keys_nodup hkeys_lt
    simpa using this
  have hmisses_le : st.misses ≤ G.size := by
    rw [h.1.misses_eq]; exact hmemo_le
  have hvisits_le : st.visits ≤ 2 * G.size + 1 := by
    have hv := h.2.2.2.2.1
    omega
  exact ⟨hmisses_le, hvisits_le⟩

/-- **Flagship Theorem 2c (Exact `#SAT` Model Counting in `O(|G|)` Steps — Bryant 1986):**
For every well-ordered OBDD `G`, `bddSatCount π G` equals the exact cardinality of its satisfying
assignment set `{x : Fin n → Bool | evalOBDD G x = true}`. -/
theorem bryant86_satCount_eq_card {n : Nat} {π : Equiv.Perm (Fin n)} {G : OBDD n}
    (hwo : WellOrdered π G) :
    bddSatCount π G =
      (Finset.univ.filter (fun x : Fin n → Bool => evalOBDD G x = true)).card := by
  classical
  have h := satCountRec_spec hwo (n + 1) G.root ⟨[], 0, 0⟩ hwo.root_lt (by omega)
    (satCountInv_empty π G)
  unfold bddSatCount bddSatCountState
  rcases hres : satCountRec π G (n + 1) G.root ⟨[], 0, 0⟩ with ⟨st, cRoot⟩
  rw [hres] at h
  dsimp only at h ⊢
  rw [h.2.1]
  have hshift := suffixSatCard_shift hwo.nodes_wo hwo.root_lt (Nat.zero_le _) (Nat.le_refl _)
  simp only [Nat.sub_zero] at hshift
  rw [← hshift]
  unfold suffixSatCard evalOBDD
  -- Bijection between `Fin (n - 0) → Bool` and `Fin n → Bool` via `π`.
  let perm : (Fin (n - 0) → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun y j => y ⟨(π.symm j).val, by omega⟩
      invFun := fun x i => x (π ⟨i.val, by omega⟩)
      left_inv := fun y => by funext i; simp
      right_inv := fun x => by funext j; simp }
  have hEq : ∀ y : Fin (n - 0) → Bool, embedSuffix π 0 y = perm y := by
    intro y; funext j
    simp [embedSuffix, perm]
  refine Finset.card_bij (fun y _ => perm y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rwa [← hEq y]
  · intro y₁ _ y₂ _ heq
    exact perm.injective heq
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨perm.symm x, ?_, perm.apply_symm_apply x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hEq, perm.apply_symm_apply]
    exact hx

end PNP.Bryant86CanonicityAndApplyCore

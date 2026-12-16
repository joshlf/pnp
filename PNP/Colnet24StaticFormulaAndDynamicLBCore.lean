/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Colnet24TopDownDecisionDNNFCore
import PNP.Colnet24DynamicBeatsStaticTheorem

/-!
# Colnet (SAT 2024) Static Formula `L_n ∧ R_n` & Dynamic Lower Bound Core

This module formalizes Sections 2–6 (lower-bound half) of Alexis de Colnet, *"On the Relative
Efficiency of Dynamic and Static Top-Down Compilation to Decision-DNNF"* (*LIPIcs* Vol. 305,
SAT 2024, pp. 11:1–11:21, `https://doi.org/10.4230/LIPIcs.SAT.2024.11`), providing the shared
static compilation infrastructure, explicit hard formula `L_n ∧ R_n`, treewidth/pathwidth bounds,
and exponential lower bound against `Compile_{d, ε}[smc, bb]` (`Lemmas 23–25`):

1. **Static Compilation Existence & Syntactic-Cache Size Bound:**
   `compileOutput_static_exists`, `validCutset_static_singleton_of_inj`, and
   `compileRun_syntactic_size_le_of_closed`.
2. **Formula `L_n ∧ R_n` & Treewidth (`[Colnet24-E5]`):**
   `hardStaticCNF`, `hardStaticCNF_primalGraph_spec`, `hardStaticCNF_treeDecomp_width_lb`
   (`n^2 ≤ 4 * TD.width`), and `hardStaticPathDecomp` (width `≤ 2 * n^2 + n ≤ 12 * tw`).
3. **Dynamic Exponential Lower Bound (`Lemmas 23–25`, `[Colnet24-E6, E7, E8]`):**
   - `nc_lemma24_small_n` (`[Colnet24-E7]`): `9 * n^4 > 4 * N` holds for `n ≥ 4` and fails at
     `n = 1, 2, 3`.
   - `lemma24_sep_contains_X` & `[Colnet24-E8]` tight good-block count `epsDen * (n - |I|) ≤ epsNum`.
   - `nc_beta_unextended_backbone` (`[Colnet24-E6]`): unextended `β` leaving `(U ∪ V) ∩ S` unfixed
     creates a forced backbone literal in `X`, repaired by fixing `(U ∪ V) ∩ S ↦ true`.
   - `lemma23_rnCNF_dynamic_lb` & `lemma25_LnRn_dynamic_smc_bb_lb`.
-/

set_option autoImplicit false

namespace PNP.Colnet24StaticFormulaAndDynamicLBCore

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.Colnet24DynamicBeatsStaticTheorem

/-! ## Section 1: Static Constructive Execution and Syntactic-Cache Size Bound -/

/-- Constructive existence of a static `CompileOutput` for any `TreeDecomp G V` covering `F`
(`procMode = .none`, in particular `cfgStaticBare TD` and `cfgStaticSMC TD`). -/
theorem compileOutput_static_exists {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V) (cm : CacheMode) {F : CNF n}
    (hsubV : varsCNF F ⊆ V) (hadj : ∀ u v, (primalGraph F).adj u v = true → G.adj u v = true) :
    ∃ C : DecisionDNNF n, CompileOutput ⟨.static V G TD, cm, .none⟩ F C := by
  let P (H : CNF n) : Prop :=
    varsCNF H ⊆ V ∧ ∀ u v, (primalGraph H).adj u v = true → G.adj u v = true
  have hP_comp : ∀ H C, P H → C ∈ connectedComps (primalGraph H) (varsCNF H) →
      P (cnfCompSubformula H C) := fun H C hPH hCm => by
    refine ⟨by rw [varsCNF_cnfCompSubformula hCm]; exact Finset.Subset.trans (mem_connectedComps_spec hCm).2.1 hPH.1,
      fun u v huv => hPH.2 u v ?_⟩
    rcases (primalGraph_adj_iff _ _ _).1 huv with ⟨hne, c, hc, hv, hu⟩
    exact (primalGraph_adj_iff _ _ _).2 ⟨hne, c, (List.mem_filter.1 hc).1, hv, hu⟩
  have hP_cond : ∀ H x b, P H → P (conditionCNF H (PartialAssign.single x b)) := fun H x b hPH =>
    ⟨Finset.Subset.trans (varsCNF_conditionCNF_subset H _) (Finset.Subset.trans Finset.sdiff_subset hPH.1),
     fun u v huv => hPH.2 u v (primalGraph_conditionCNF_le H _ u v huv)⟩
  have horacle : ∀ H, P H → [] ∉ H → H ≠ [] → IsConnectedIn (primalGraph H) (varsCNF H) →
      ∃ S_eff, ValidCutset (.static V G TD) H S_eff ∧ S_eff.Nonempty ∧ S_eff ⊆ varsCNF H := by
    intro H hPH hno hne hconn
    have hconnG : IsConnectedIn G (varsCNF H) := fun a ha b hb => (hconn a ha b hb).mono_graph hPH.2
    rcases exists_unique_highest_bag TD (varsCNF_nonempty_of_ne_nil hno hne) hPH.1 hconnG with
      ⟨tR, ⟨htR_ne, htR_top⟩, _⟩
    exact ⟨TD.bag tR ∩ varsCNF H, ⟨hPH.2, hPH.1, tR, htR_ne, htR_top, rfl⟩, htR_ne, Finset.inter_subset_right⟩
  rcases compileRun_exists_of_oracle ⟨.static V G TD, cm, .none⟩ rfl P hP_comp hP_cond horacle
    F ∅ (CompilerState.init n) ⟨hsubV, hadj⟩ with ⟨out, stOut, hrun⟩
  exact ⟨⟨stOut.nodes, out⟩, stOut, hrun, rfl⟩

/-- On any tree decomposition `TD` whose `topNode` map is injective on `V`, every admissible
static cutset `ValidCutset (.static V G TD) H S_eff` is the unique singleton `{x}` minimizing
`(TD.topNode x).val` over `varsCNF H`. -/
theorem validCutset_static_singleton_of_inj {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V)
    (hinj : ∀ u ∈ V, ∀ v ∈ V, TD.topNode u = TD.topNode v → u = v)
    {H : CNF n} {S_eff : Finset (Fin n)} (hvc : ValidCutset (.static V G TD) H S_eff) :
    ∃ x ∈ varsCNF H, S_eff = {x} ∧ ∀ y ∈ varsCNF H, (TD.topNode x).val ≤ (TD.topNode y).val := by
  rcases hvc with ⟨_, hsubV, tR, ⟨x, hx⟩, htop, rfl⟩
  rcases Finset.mem_inter.1 hx with ⟨hxBag, hxH⟩
  have hle_tR : ∀ y ∈ varsCNF H, tR.val ≤ (TD.topNode y).val := fun y hy =>
    (htop (TD.topNode y) ⟨y, Finset.mem_inter.2 ⟨TD.topNode_mem y (hsubV hy), hy⟩⟩).val_le
  have hx_top_le : (TD.topNode x).val ≤ tR.val := (TD.mem_bag_le_topNode x (hsubV hxH) tR hxBag).val_le
  have hx_eq : TD.topNode x = tR := Fin.ext (le_antisymm hx_top_le (hle_tR x hxH))
  refine ⟨x, hxH, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩, fun y hy => by
    rw [hx_eq]; exact hle_tR y hy⟩
  rcases Finset.mem_inter.1 hy with ⟨hyBag, hyH⟩
  have hy_top : TD.topNode y = tR := Fin.ext (le_antisymm
    (TD.mem_bag_le_topNode y (hsubV hyH) tR hyBag).val_le (hle_tR y hyH))
  exact hinj y (hsubV hyH) x (hsubV hxH) (hy_top.trans hx_eq.symm)

/-- Universal syntactic-cache upper bound for bare `Compile_s(F, TD)` on an injective-`topNode`
tree decomposition `TD`: if `M : Finset (CNF n)` contains `F` and is closed under component
splitting and conditioning by the unique `TD.topNode`-minimal variable, then every execution
produces a circuit of size `≤ 2 + M.card`. -/
theorem compileRun_syntactic_size_le_of_closed {n : Nat} {V : Finset (Fin n)} {G : UFiniteGraph n}
    (TD : TreeDecomp G V)
    (hinj : ∀ u ∈ V, ∀ v ∈ V, TD.topNode u = TD.topNode v → u = v)
    (M : Finset (CNF n))
    (hclosed_comp : ∀ H ∈ M, [] ∉ H → H ≠ [] →
      2 ≤ (connectedComps (primalGraph H) (varsCNF H)).card →
      ∀ C ∈ connectedComps (primalGraph H) (varsCNF H), cnfCompSubformula H C ∈ M)
    (hclosed_cond : ∀ H ∈ M, [] ∉ H → H ≠ [] → IsConnectedIn (primalGraph H) (varsCNF H) →
      ∀ x ∈ varsCNF H, (∀ y ∈ varsCNF H, (TD.topNode x).val ≤ (TD.topNode y).val) →
      ∀ b : Bool, conditionCNF H (PartialAssign.single x b) ∈ M)
    {F : CNF n} (hFM : F ∈ M) {C : DecisionDNNF n}
    (hout : CompileOutput (cfgStaticBare TD) F C) :
    C.size ≤ 2 + M.card := by
  classical
  let CacheInv (st : CompilerState n) : Prop :=
    st.nodes.length ≤ 2 + st.cache.length ∧
    (st.cache.map Prod.fst).Nodup ∧
    ∀ H idx, (H, idx) ∈ st.cache → H ∈ M
  have hstep : ∀ (k : Nat) (H : CNF n) (st stOut : CompilerState n) (idx : Nat),
      (varsCNF H).card = k → H ∈ M → CacheInv st →
      CompileRun (cfgStaticBare TD) H ∅ st idx stOut →
      CacheInv stOut ∧
      ∀ K j, (K, j) ∈ stOut.cache → (K, j) ∈ st.cache ∨ (varsCNF K).card ≤ (varsCNF H).card := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro H st stOut idx hcard hHM hinv hrun
      cases hrun with
      | base_false _ _ => exact ⟨hinv, fun _ _ h => Or.inl h⟩
      | base_true hproc => rcases hproc with ⟨_, rfl⟩; exact ⟨hinv, fun _ _ h => Or.inl h⟩
      | cache_hit hproc _ _ _ => rcases hproc with ⟨_, rfl⟩; exact ⟨hinv, fun _ _ h => Or.inl h⟩
      | @split_comps _ H' _ _ _ stMid comps kidIdxs hproc hno hne hmiss hnod hiff hmulti hsub =>
        rcases hproc with ⟨hHeq, rfl⟩; subst H'
        have hfin : comps.toFinset = connectedComps (primalGraph H) (varsCNF H) := by ext D; simp [hiff]
        have hcc2 : 2 ≤ (connectedComps (primalGraph H) (varsCNF H)).card := by
          rw [← hfin, List.toFinset_card_of_nodup hnod]; exact hmulti
        have hlist : ∀ (L : List (Finset (Fin n))) (st0 st1 : CompilerState n) (idxs : List Nat),
            (∀ D ∈ L, D ∈ comps) → CacheInv st0 →
            CompileRunList (cfgStaticBare TD) (L.map (cnfCompSubformula H)) st0 idxs st1 →
            CacheInv st1 ∧
            ∀ K j, (K, j) ∈ st1.cache → (K, j) ∈ st0.cache ∨ (varsCNF K).card < (varsCNF H).card := by
          intro L; induction L with
          | nil => intro st0 st1 idxs _ h0 hl; cases hl; exact ⟨h0, fun _ _ h => Or.inl h⟩
          | cons D r ihr =>
            intro st0 st1 idxs hL h0 hl; cases hl with
            | cons hH hR =>
              have hDm := (hiff D).1 (hL D (List.mem_cons_self ..))
              have hlt : D.card < (varsCNF H).card := by
                have ⟨D', hD'm, hne'⟩ : ∃ D' ∈ connectedComps (primalGraph H) (varsCNF H), D' ≠ D := by
                  by_contra hno'; push Not at hno'
                  have := Finset.card_le_one.2 fun A hA B hB => (hno' A hA).trans (hno' B hB).symm; omega
                have hdisj : Disjoint D D' := connectedComps_pairwiseDisjoint _ _ hDm hD'm hne'.symm
                have hle := Finset.card_le_card (Finset.union_subset (mem_connectedComps_spec hDm).2.1
                  (mem_connectedComps_spec hD'm).2.1)
                rw [Finset.card_union_of_disjoint hdisj] at hle
                have := Finset.card_pos.2 (mem_connectedComps_spec hDm).1
                have := Finset.card_pos.2 (mem_connectedComps_spec hD'm).1; omega
              have h1 := ih D.card (hcard ▸ hlt) (cnfCompSubformula H D) st0 _ _
                (by rw [varsCNF_cnfCompSubformula hDm]) (hclosed_comp H hHM hno hne hcc2 D hDm) h0 hH
              have h2 := ihr _ st1 _ (fun E hE => hL E (List.mem_cons_of_mem _ hE)) h1.1 hR
              refine ⟨h2.1, fun K j hKj => (h2.2 K j hKj).elim (fun h => (h1.2 K j h).elim Or.inl
                (fun hle => Or.inr (by rw [varsCNF_cnfCompSubformula hDm] at hle; omega))) Or.inr⟩
        have hmid := hlist comps st stMid kidIdxs (fun _ h => h) hinv hsub
        have hnot_in : H ∉ stMid.cache.map Prod.fst := by
          intro hmem; rcases List.mem_map.1 hmem with ⟨⟨K, j⟩, hKj, rfl⟩
          exact (hmid.2 K j hKj).elim (fun h => hmiss j h) (fun hlt => Nat.lt_irrefl _ hlt)
        dsimp only [CacheInv] at hmid ⊢
        simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
          List.length_append, List.length_cons, List.length_nil, List.map_cons, List.nodup_cons]
        refine ⟨⟨by have := hmid.1.1; omega, ⟨hnot_in, hmid.1.2.1⟩, fun K j hKj =>
          (List.mem_cons.1 hKj).elim (fun h => by cases h; exact hHM) (hmid.1.2.2 K j)⟩,
          fun K j hKj => (List.mem_cons.1 hKj).elim (fun h => by cases h; exact Or.inr (Nat.le_refl _))
            fun h => (hmid.2 K j h).elim Or.inl (fun hlt => Or.inr (Nat.le_of_lt hlt))⟩
      | @branch_dec _ H' _ S_eff _ _ stHi stLo x hiIdx loIdx
          hproc hno hne hmiss hconn hcut hx hhi hlo =>
        rcases hproc with ⟨hHeq, rfl⟩; subst H'
        have hvc : ValidCutset (.static V G TD) H S_eff := by
          rcases hcut with ⟨hneS, _⟩ | ⟨_, hvc⟩
          · simp at hneS
          · exact hvc
        rcases validCutset_static_singleton_of_inj TD hinj hvc with ⟨x₀, hx₀H, hSeff_eq, hmin⟩
        have hxeq : x = x₀ := Finset.mem_singleton.1 (hSeff_eq ▸ hx); subst hxeq
        have hSerase : S_eff.erase x = ∅ := by rw [hSeff_eq]; simp
        rw [hSerase] at hhi hlo
        have hlt_b : ∀ b : Bool, (varsCNF (conditionCNF H (PartialAssign.single x b))).card < (varsCNF H).card :=
          fun b => by
            have hle := Finset.card_le_card (by
              simpa [PartialAssign.dom_single, Finset.sdiff_singleton_eq_erase] using
                varsCNF_conditionCNF_subset H (PartialAssign.single x b))
            rw [Finset.card_erase_of_mem hx₀H] at hle; have := Finset.card_pos.2 ⟨x, hx₀H⟩; omega
        have h1 := ih _ (hcard ▸ hlt_b true) _ st stHi hiIdx rfl
          (hclosed_cond H hHM hno hne hconn x hx₀H hmin true) hinv hhi
        have h2 := ih _ (hcard ▸ hlt_b false) _ stHi stLo loIdx rfl
          (hclosed_cond H hHM hno hne hconn x hx₀H hmin false) h1.1 hlo
        have hlt_lo : ∀ K j, (K, j) ∈ stLo.cache →
            (K, j) ∈ st.cache ∨ (varsCNF K).card < (varsCNF H).card := fun K j hKj =>
          (h2.2 K j hKj).elim (fun h => (h1.2 K j h).elim Or.inl
            (fun hle => Or.inr (Nat.lt_of_le_of_lt hle (hlt_b true))))
            (fun hle => Or.inr (Nat.lt_of_le_of_lt hle (hlt_b false)))
        have hnot_in : H ∉ stLo.cache.map Prod.fst := by
          intro hmem; rcases List.mem_map.1 hmem with ⟨⟨K, j⟩, hKj, rfl⟩
          exact (hlt_lo K j hKj).elim (fun h => hmiss j h) (fun hlt => Nat.lt_irrefl _ hlt)
        dsimp only [CacheInv] at h2 ⊢
        simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
          List.length_append, List.length_cons, List.length_nil, List.map_cons, List.nodup_cons]
        refine ⟨⟨by have := h2.1.1; omega, ⟨hnot_in, h2.1.2.1⟩, fun K j hKj =>
          (List.mem_cons.1 hKj).elim (fun h => by cases h; exact hHM) (h2.1.2.2 K j)⟩,
          fun K j hKj => (List.mem_cons.1 hKj).elim (fun h => by cases h; exact Or.inr (Nat.le_refl _))
            fun h => (hlt_lo K j h).elim Or.inl (fun hlt => Or.inr (Nat.le_of_lt hlt))⟩
  rcases hout with ⟨stOut, hrun, hnodes⟩
  have hinit : CacheInv (CompilerState.init n) := ⟨by simp [CompilerState.init], by simp [CompilerState.init],
    fun _ _ h => by simp [CompilerState.init] at h⟩
  have hres := (hstep (varsCNF F).card F (CompilerState.init n) stOut C.root rfl hFM hinit hrun).1
  have hsubM : (stOut.cache.map Prod.fst).toFinset ⊆ M := fun H hH => by
    rcases List.mem_map.1 (List.mem_toFinset.1 hH) with ⟨⟨K, j⟩, hKj, rfl⟩; exact hres.2.2 K j hKj
  have hlen_le : stOut.cache.length ≤ M.card := by
    have h1 := List.toFinset_card_of_nodup hres.2.1
    rw [List.length_map] at h1; exact h1 ▸ Finset.card_le_card hsubM
  unfold DecisionDNNF.size; rw [hnodes]; have := hres.1; omega

/-! ## Section 2: Formula `L_n ∧ R_n`, Primal Graph, and Treewidth Bounds -/

/-- Total variable count of Colnet's `L_n ∧ R_n` formula: `n + 2 * n^2 + 2 * n^4`. -/
def staticVars (n : Nat) : Nat := n + 2 * (n * n) + 2 * (n * n * (n * n))

/-- Variable index embedding of `x_i` (`i ∈ Fin n`). -/
def sXVar (n : Nat) (i : Fin n) : Fin (staticVars n) :=
  ⟨i.val, by unfold staticVars; have := i.isLt; omega⟩

/-- Variable index embedding of `y_k` (`k ∈ Fin (n * n)`). -/
def sYVar (n : Nat) (k : Fin (n * n)) : Fin (staticVars n) :=
  ⟨n + k.val, by unfold staticVars; have := k.isLt; omega⟩

/-- Variable index embedding of `z_k` (`k ∈ Fin (n * n)`). -/
def sZVar (n : Nat) (k : Fin (n * n)) : Fin (staticVars n) :=
  ⟨n + n * n + k.val, by unfold staticVars; have := k.isLt; omega⟩

/-- Variable index embedding of `u_a` (`a ∈ Fin (n^2 * n^2)`). -/
def sUVar (n : Nat) (a : Fin (n * n * (n * n))) : Fin (staticVars n) :=
  ⟨n + 2 * (n * n) + a.val, by unfold staticVars; have := a.isLt; omega⟩

/-- Variable index embedding of `v_a` (`a ∈ Fin (n^2 * n^2)`). -/
def sVVar (n : Nat) (a : Fin (n * n * (n * n))) : Fin (staticVars n) :=
  ⟨n + 2 * (n * n) + n * n * (n * n) + a.val, by unfold staticVars; have := a.isLt; omega⟩

/-- Injectivity of `sXVar`. -/
theorem sXVar_inj (n : Nat) : Function.Injective (sXVar n) := fun _ _ h =>
  Fin.ext (by simpa [sXVar] using congrArg Fin.val h)

/-- Injectivity of `sYVar`. -/
theorem sYVar_inj (n : Nat) : Function.Injective (sYVar n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [sYVar] at this; omega)

/-- Injectivity of `sZVar`. -/
theorem sZVar_inj (n : Nat) : Function.Injective (sZVar n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [sZVar] at this; omega)

/-- Injectivity of `sUVar`. -/
theorem sUVar_inj (n : Nat) : Function.Injective (sUVar n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [sUVar] at this; omega)

/-- Injectivity of `sVVar`. -/
theorem sVVar_inj (n : Nat) : Function.Injective (sVVar n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [sVVar] at this; omega)

/-- Variable block `X` of `L_n ∧ R_n`. -/
def sXVars (n : Nat) : Finset (Fin (staticVars n)) := Finset.univ.image (sXVar n)

/-- Variable block `Y` of `L_n ∧ R_n`. -/
def sYVars (n : Nat) : Finset (Fin (staticVars n)) := Finset.univ.image (sYVar n)

/-- Variable block `Z` of `L_n ∧ R_n`. -/
def sZVars (n : Nat) : Finset (Fin (staticVars n)) := Finset.univ.image (sZVar n)

/-- Variable block `U` (`n^2 × n^2` grid `G_1`) of `L_n ∧ R_n`. -/
def sUVars (n : Nat) : Finset (Fin (staticVars n)) := Finset.univ.image (sUVar n)

/-- Variable block `V` (`n^2 × n^2` grid `G_2`) of `L_n ∧ R_n`. -/
def sVVars (n : Nat) : Finset (Fin (staticVars n)) := Finset.univ.image (sVVar n)

/-- Pairwise disjointness, cardinalities, and exact partition of `Fin (staticVars n)` into
`X, Y, Z, U, V`. -/
theorem staticVars_partition (n : Nat) :
    (sXVars n).card = n ∧ (sYVars n).card = n * n ∧ (sZVars n).card = n * n ∧
    (sUVars n).card = n * n * (n * n) ∧ (sVVars n).card = n * n * (n * n) ∧
    (∀ w : Fin (staticVars n),
      w ∈ sXVars n ∨ w ∈ sYVars n ∨ w ∈ sZVars n ∨ w ∈ sUVars n ∨ w ∈ sVVars n) := by
  refine ⟨by simp [sXVars, Finset.card_image_of_injective _ (sXVar_inj n)],
    by simp [sYVars, Finset.card_image_of_injective _ (sYVar_inj n)],
    by simp [sZVars, Finset.card_image_of_injective _ (sZVar_inj n)],
    by simp [sUVars, Finset.card_image_of_injective _ (sUVar_inj n)],
    by simp [sVVars, Finset.card_image_of_injective _ (sVVar_inj n)], fun w => ?_⟩
  have hw := w.isLt; unfold staticVars at hw
  by_cases h1 : w.val < n
  · exact Or.inl (Finset.mem_image.2 ⟨⟨w.val, h1⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  · by_cases h2 : w.val < n + n * n
    · exact Or.inr (Or.inl (Finset.mem_image.2 ⟨⟨w.val - n, by omega⟩, Finset.mem_univ _,
        Fin.ext (by simp [sYVar]; omega)⟩))
    · by_cases h3 : w.val < n + 2 * (n * n)
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_image.2 ⟨⟨w.val - (n + n * n), by omega⟩,
          Finset.mem_univ _, Fin.ext (by simp [sZVar]; omega)⟩)))
      · by_cases h4 : w.val < n + 2 * (n * n) + n * n * (n * n)
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image.2
            ⟨⟨w.val - (n + 2 * (n * n)), by omega⟩, Finset.mem_univ _, Fin.ext (by simp [sUVar]; omega)⟩))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image.2
            ⟨⟨w.val - (n + 2 * (n * n) + n * n * (n * n)), by omega⟩, Finset.mem_univ _,
              Fin.ext (by simp [sVVar]; omega)⟩))))

/-- Positive disjunction clause `x_0 ∨ ... ∨ x_{n-1}`. -/
def xPosClause (n : Nat) : Clause (staticVars n) :=
  (List.finRange n).map fun i => (sXVar n i, true)

/-- Big negative clause `¬z_0 ∨ ... ∨ ¬z_{n^2 - 1}` of `R_n`. -/
def bigZClause (n : Nat) : Clause (staticVars n) :=
  (List.finRange (n * n)).map fun k => (sZVar n k, false)

/-- Small clauses of `R_n`: `⋀_{i < n} ⋀_{j < n} (¬x_i ∨ y_{i*n + j} ∨ z_{i*n + j})`. -/
def rnSmallCNF (n : Nat) : CNF (staticVars n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).map fun j =>
      [(sXVar n i, false), (sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]

/-- Colnet's `R_n(X, Y, Z)` CNF formula. -/
def rnCNF (n : Nat) : CNF (staticVars n) := rnSmallCNF n ++ [bigZClause n]

/-- Biconditional CNF encoding `⋀_{(a, b) ∈ E(grid_{M, M})} ((¬e(a) ∨ e(b) ∨ extra) ∧ (e(a) ∨ ¬e(b) ∨ extra))`. -/
def gridEqCNF {N : Nat} (M : Nat) (emb : Fin (M * M) → Fin N) (extra : Clause N) : CNF N :=
  (List.finRange (M * M)).flatMap fun a =>
    (List.finRange (M * M)).flatMap fun b =>
      if a.val < b.val ∧ (gridGraph M M).adj a b = true then
        [[(emb a, false), (emb b, true)] ++ extra, [(emb a, true), (emb b, false)] ++ extra]
      else []

/-- Colnet's `L_n(X, U, V) = (F_{G_1}(U) ∧ F_{G_2}(V)) ∨ x_0 ∨ ... ∨ x_{n-1}` CNF formula. -/
def lnCNF (n : Nat) : CNF (staticVars n) :=
  gridEqCNF (n * n) (sUVar n) (xPosClause n) ++ gridEqCNF (n * n) (sVVar n) (xPosClause n)

/-- Colnet's combined `L_n ∧ R_n` hard formula for dynamic top-down compilation (`Theorem 22`). -/
def hardStaticCNF (n : Nat) : CNF (staticVars n) := lnCNF n ++ rnCNF n

/-- Evaluation characterization of `gridEqCNF`: satisfied iff either `extra` holds or `x ∘ emb` is
constant across every edge of `gridGraph M M`. -/
theorem evalCNF_gridEqCNF {N : Nat} (M : Nat) (emb : Fin (M * M) → Fin N) (extra : Clause N)
    (x : Fin N → Bool) :
    evalCNF (gridEqCNF M emb extra) x = true ↔
      (evalClause extra x = true ∨
        ∀ a b : Fin (M * M), (gridGraph M M).adj a b = true → x (emb a) = x (emb b)) := by
  unfold gridEqCNF; simp only [evalCNF, List.all_eq_true, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h; by_cases he : evalClause extra x = true
    · exact Or.inl he
    · right; intro a b hab
      have hne : a ≠ b := fun e => by subst e; rw [(gridGraph M M).loopless] at hab; cases hab
      have hpair : ∀ u v : Fin (M * M), u.val < v.val → (gridGraph M M).adj u v = true →
          x (emb u) = x (emb v) := fun u v huv hadj => by
        have h1 := h ([(emb u, false), (emb v, true)] ++ extra) ⟨u, v, by simp [huv, hadj]⟩
        have h2 := h ([(emb u, true), (emb v, false)] ++ extra) ⟨u, v, by simp [huv, hadj]⟩
        simp only [evalClause, List.any_append, List.any_cons, List.any_nil,
          Bool.or_false, Bool.or_eq_true] at h1 h2
        have hnot : extra.any (fun l => evalLit l x) = false := by
          unfold evalClause at he
          cases hce : extra.any (fun l => evalLit l x)
          · rfl
          · exact False.elim (he hce)
        rw [hnot] at h1 h2
        simp only [evalLit] at h1 h2
        cases hu : x (emb u) <;> cases hv : x (emb v) <;> simp [hu, hv] at h1 h2 ⊢
      by_cases hlt : a.val < b.val
      · exact hpair a b hlt hab
      · have hgt : b.val < a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun e => hne (Fin.ext e.symm))
        exact (hpair b a hgt (by rw [(gridGraph M M).symm]; exact hab)).symm
  · rintro (he | heq) c ⟨a, b, hc⟩
    · split_ifs at hc with hcond
      · rcases List.mem_cons.1 hc with rfl | hc'
        · rw [evalClause, List.any_append, show extra.any (fun l => evalLit l x) = true from he, Bool.or_true]
        · rcases List.mem_cons.1 hc' with rfl | hc''
          · rw [evalClause, List.any_append, show extra.any (fun l => evalLit l x) = true from he, Bool.or_true]
          · cases hc''
      · cases hc
    · split_ifs at hc with hcond
      · have hxy := heq a b hcond.2
        rcases List.mem_cons.1 hc with rfl | hc'
        · simp only [evalClause, List.any_append, List.any_cons, List.any_nil, evalLit,
            Bool.or_false, Bool.or_eq_true]; cases h : x (emb a) <;> simp [h, ← hxy]
        · rcases List.mem_cons.1 hc' with rfl | hc''
          · simp only [evalClause, List.any_append, List.any_cons, List.any_nil, evalLit,
              Bool.or_false, Bool.or_eq_true]; cases h : x (emb a) <;> simp [h, ← hxy]
          · cases hc''
      · cases hc

/-- Evaluation characterization of `rnCNF n`. -/
theorem evalCNF_rnCNF (n : Nat) (x : Fin (staticVars n) → Bool) :
    evalCNF (rnCNF n) x = true ↔
      (∀ i j : Fin n, x (sXVar n i) = true →
        x (sYVar n (gridVert n n i j)) = true ∨ x (sZVar n (gridVert n n i j)) = true) ∧
      (∃ k : Fin (n * n), x (sZVar n k) = false) := by
  unfold rnCNF rnSmallCNF bigZClause
  simp only [evalCNF, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, evalClause,
    List.any_map, List.any_eq_true, Function.comp_apply, evalLit]
  constructor
  · rintro ⟨hsm, ⟨k, hk⟩⟩
    refine ⟨fun i j hxi => ?_, ⟨k, by cases hz : x (sZVar n k) <;> simp [hz] at hk ⊢⟩⟩
    have h1 := hsm _ ⟨i, j, rfl⟩
    rcases h1 with ⟨l, hl, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · simp [hxi] at hv
    · exact Or.inl (by simpa using hv)
    · exact Or.inr (by simpa using hv)
  · rintro ⟨hsm, ⟨k, hk⟩⟩
    refine ⟨fun c ⟨i, j, hce⟩ => by
      subst hce; cases hxi : x (sXVar n i)
      · exact ⟨(sXVar n i, false), by simp, by simp [hxi]⟩
      · rcases hsm i j hxi with h | h
        · exact ⟨(sYVar n (gridVert n n i j), true), by simp, by simp [h]⟩
        · exact ⟨(sZVar n (gridVert n n i j), true), by simp, by simp [h]⟩, ⟨k, by simp [hk]⟩⟩

/-- Primal-graph structure of `hardStaticCNF n` (`2 ≤ n`). -/
theorem hardStaticCNF_primalGraph_spec {n : Nat} (hn : 2 ≤ n) :
    let G := primalGraph (hardStaticCNF n)
    varsCNF (hardStaticCNF n) = Finset.univ ∧
    (∀ a b : Fin (n * n * (n * n)),
      G.adj (sUVar n a) (sUVar n b) = (gridGraph (n * n) (n * n)).adj a b ∧
      G.adj (sVVar n a) (sVVar n b) = (gridGraph (n * n) (n * n)).adj a b) ∧
    (∀ i : Fin n, ∀ a : Fin (n * n * (n * n)),
      G.adj (sXVar n i) (sUVar n a) = true ∧ G.adj (sXVar n i) (sVVar n a) = true) ∧
    (∀ u ∈ sUVars n, ∀ v ∈ sVVars n, G.adj u v = false) ∧
    (∀ u ∈ sUVars n ∪ sVVars n, ∀ w ∈ sYVars n ∪ sZVars n, G.adj u w = false) := by
  have hm : 0 < n * n := by nlinarith
  have hm2 : 2 ≤ n * n := by nlinarith
  have hgrid_nbr : ∀ a : Fin (n * n * (n * n)),
      ∃ b : Fin (n * n * (n * n)), (gridGraph (n * n) (n * n)).adj a b = true := fun a => by
    by_cases h0 : (gridCol hm a).val = 0
    · refine ⟨gridVert (n * n) (n * n) (gridRow hm a) ⟨1, by omega⟩, ?_⟩
      rw [gridGraph_adj_iff hm, gridRow_gridVert hm, gridCol_gridVert hm]
      exact Or.inl ⟨rfl, by unfold natDist; simp [h0]⟩
    · refine ⟨gridVert (n * n) (n * n) (gridRow hm a)
        ⟨(gridCol hm a).val - 1, by have := (gridCol hm a).isLt; omega⟩, ?_⟩
      rw [gridGraph_adj_iff hm, gridRow_gridVert hm, gridCol_gridVert hm]
      exact Or.inl ⟨rfl, by unfold natDist; simp only; omega⟩
  have hmem_geq : ∀ {emb : Fin (n * n * (n * n)) → Fin (staticVars n)} {c : Clause (staticVars n)},
      c ∈ gridEqCNF (n * n) emb (xPosClause n) →
      ∃ a b : Fin (n * n * (n * n)), a.val < b.val ∧ (gridGraph (n * n) (n * n)).adj a b = true ∧
        (c = [(emb a, false), (emb b, true)] ++ xPosClause n ∨
         c = [(emb a, true), (emb b, false)] ++ xPosClause n) := by
    intro emb c hc; unfold gridEqCNF at hc
    simp only [List.mem_flatMap, List.mem_finRange, true_and] at hc
    rcases hc with ⟨a, b, hcb⟩; split_ifs at hcb with hcond
    · rcases List.mem_cons.1 hcb with rfl | h1
      · exact ⟨a, b, hcond.1, hcond.2, Or.inl rfl⟩
      · rcases List.mem_cons.1 h1 with rfl | h2
        · exact ⟨a, b, hcond.1, hcond.2, Or.inr rfl⟩
        · cases h2
    · cases hcb
  have hcl_in : ∀ (emb : Fin (n * n * (n * n)) → Fin (staticVars n)),
      (emb = sUVar n ∨ emb = sVVar n) → ∀ a b : Fin (n * n * (n * n)),
      (gridGraph (n * n) (n * n)).adj a b = true →
      ∃ c ∈ hardStaticCNF n, emb a ∈ varsClause c ∧ emb b ∈ varsClause c ∧
        ∀ i : Fin n, sXVar n i ∈ varsClause c := by
    intro emb hemb a b hab
    have hne : a ≠ b := fun h => by subst h; rw [(gridGraph _ _).loopless] at hab; cases hab
    have hpair : ∃ u v, u.val < v.val ∧ (gridGraph (n * n) (n * n)).adj u v = true ∧
        ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) := by
      by_cases hlt : a.val < b.val
      · exact ⟨a, b, hlt, hab, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, a, Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun e => hne (Fin.ext e.symm)),
          by rw [(gridGraph _ _).symm]; exact hab, Or.inr ⟨rfl, rfl⟩⟩
    rcases hpair with ⟨u, v, huv, hadj, hcases⟩
    let c := [(emb u, false), (emb v, true)] ++ xPosClause n
    have hc_eq : c ∈ gridEqCNF (n * n) emb (xPosClause n) := by
      unfold gridEqCNF; simp only [List.mem_flatMap, List.mem_finRange, true_and]
      exact ⟨u, v, by simp [huv, hadj, c]⟩
    have hc_in : c ∈ hardStaticCNF n := List.mem_append_left _ (by
      unfold lnCNF; rcases hemb with rfl | rfl
      · exact List.mem_append_left _ hc_eq
      · exact List.mem_append_right _ hc_eq)
    have hu : emb u ∈ varsClause c := (mem_varsClause _ _).2 ⟨false, by simp [c]⟩
    have hv : emb v ∈ varsClause c := (mem_varsClause _ _).2 ⟨true, by simp [c]⟩
    refine ⟨c, hc_in, hcases.elim (fun h => h.1 ▸ hu) (fun h => h.2 ▸ hv),
      hcases.elim (fun h => h.2 ▸ hv) (fun h => h.1 ▸ hu), fun i => (mem_varsClause _ _).2
        ⟨true, List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩)⟩⟩
  have hvar_in_cl : ∀ c ∈ hardStaticCNF n,
      (∀ w ∈ varsClause c, w ∈ sUVars n ∨ w ∈ sXVars n) ∨
      (∀ w ∈ varsClause c, w ∈ sVVars n ∨ w ∈ sXVars n) ∨
      (∀ w ∈ varsClause c, w ∈ sXVars n ∨ w ∈ sYVars n ∨ w ∈ sZVars n) := by
    intro c hc
    have hxcl : ∀ w ∈ varsClause (xPosClause n), w ∈ sXVars n := fun w hw => by
      rcases (mem_varsClause _ _).1 hw with ⟨_, hb⟩; rcases List.mem_map.1 hb with ⟨i, _, h⟩
      cases h; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases List.mem_append.1 hc with hL | hR
    · rcases List.mem_append.1 hL with hU | hV
      · left; rcases hmem_geq hU with ⟨a, b, _, _, rfl | rfl⟩ <;> intro w hw <;>
          (rcases (mem_varsClause _ _).1 hw with ⟨b', hb'⟩; simp only [List.cons_append, List.nil_append,
            List.mem_cons, Prod.mk.injEq] at hb'
           rcases hb' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hx
           · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
           · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
           · exact Or.inr (hxcl w ((mem_varsClause _ _).2 ⟨b', hx⟩)))
      · right; left; rcases hmem_geq hV with ⟨a, b, _, _, rfl | rfl⟩ <;> intro w hw <;>
          (rcases (mem_varsClause _ _).1 hw with ⟨b', hb'⟩; simp only [List.cons_append, List.nil_append,
            List.mem_cons, Prod.mk.injEq] at hb'
           rcases hb' with ⟨rfl, _⟩ | ⟨rfl, _⟩ | hx
           · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
           · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
           · exact Or.inr (hxcl w ((mem_varsClause _ _).2 ⟨b', hx⟩)))
    · right; right; intro w hw; rcases List.mem_append.1 hR with hsm | hbig
      · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsm
        rcases hsm with ⟨i, j, rfl⟩; rcases (mem_varsClause _ _).1 hw with ⟨_, hb⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
        rcases hb with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · exact Or.inr (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        · exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · rw [List.mem_singleton] at hbig; subst hbig; rcases (mem_varsClause _ _).1 hw with ⟨_, hb⟩
        rcases List.mem_map.1 hb with ⟨k, _, h⟩; cases h
        exact Or.inr (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have hdisj_val : ∀ {a b : Fin (staticVars n)}, a.val ≠ b.val → a ≠ b := fun h e => h (congrArg Fin.val e)
  have hU_not_X : ∀ a i, sUVar n a ≠ sXVar n i := fun a i => hdisj_val (by simp [sUVar, sXVar]; have := i.isLt; omega)
  have hV_not_X : ∀ a i, sVVar n a ≠ sXVar n i := fun a i => hdisj_val (by simp [sVVar, sXVar]; have := i.isLt; omega)
  have hU_not_V : ∀ a b, sUVar n a ≠ sVVar n b := fun a b => hdisj_val (by simp [sUVar, sVVar]; have := a.isLt; omega)
  have hUV_not_YZ : ∀ w ∈ sUVars n ∪ sVVars n, ∀ y ∈ sYVars n ∪ sZVars n, w ≠ y := fun w hw y hy => by
    have hw_ge : n + 2 * (n * n) ≤ w.val := (Finset.mem_union.1 hw).elim
      (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sUVar])
      (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sVVar]; omega)
    have hy_lt : y.val < n + 2 * (n * n) := (Finset.mem_union.1 hy).elim
      (fun h => by rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩; simp [sYVar]; have := k.isLt; omega)
      (fun h => by rcases Finset.mem_image.1 h with ⟨k, _, rfl⟩; simp [sZVar]; have := k.isLt; omega)
    exact hdisj_val (by omega)
  have hgrid_adj_eq : ∀ (emb : Fin (n * n * (n * n)) → Fin (staticVars n)),
      (emb = sUVar n ∨ emb = sVVar n) → Function.Injective emb →
      ∀ a b, (primalGraph (hardStaticCNF n)).adj (emb a) (emb b) = (gridGraph (n * n) (n * n)).adj a b := by
    intro emb hemb hinj a b; apply Bool.eq_iff_iff.2; constructor
    · intro hadj; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨hne, c, hc, hb, ha⟩
      rcases List.mem_append.1 hc with hL | hR
      · rcases List.mem_append.1 hL with hU | hV
        · rcases hemb with rfl | rfl
          · rcases hmem_geq hU with ⟨u, v, _, huv, rfl | rfl⟩ <;>
              (rcases (mem_varsClause _ _).1 ha with ⟨_, ha'⟩; rcases (mem_varsClause _ _).1 hb with ⟨_, hb'⟩
               simp only [List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq] at ha' hb'
               have hx_no : ∀ w : Fin (n * n * (n * n)), ∀ p : Bool, (sUVar n w, p) ∉ xPosClause n := fun w p hx => by
                 rcases List.mem_map.1 hx with ⟨i, _, h⟩
                 exact hU_not_X w i (congrArg Prod.fst h).symm
               rcases ha' with ⟨h1, _⟩ | ⟨h1, _⟩ | hx1 <;> rcases hb' with ⟨h2, _⟩ | ⟨h2, _⟩ | hx2
               · exact False.elim (hne (h1.trans h2.symm))
               · rw [hinj h1, hinj h2]; exact huv
               · exact False.elim (hx_no b _ hx2)
               · rw [hinj h1, hinj h2, (gridGraph _ _).symm]; exact huv
               · exact False.elim (hne (h1.trans h2.symm))
               · exact False.elim (hx_no b _ hx2)
               · exact False.elim (hx_no a _ hx1)
               · exact False.elim (hx_no a _ hx1)
               · exact False.elim (hx_no a _ hx1))
          · exfalso; rcases hvar_in_cl c hc with h1 | h2 | h3
            · rcases h1 (sVVar n a) ha with h1a | h1x
              · rcases Finset.mem_image.1 h1a with ⟨u, _, hu⟩; exact hU_not_V u a hu
              · rcases Finset.mem_image.1 h1x with ⟨i, _, hi⟩; exact hV_not_X a i hi.symm
            · rcases hmem_geq hU with ⟨u, v, _, _, rfl | rfl⟩ <;>
                (rcases (mem_varsClause _ _).1 ha with ⟨_, ha'⟩
                 simp only [List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq] at ha'
                 rcases ha' with ⟨h, _⟩ | ⟨h, _⟩ | hx
                 · exact hU_not_V u a h.symm
                 · exact hU_not_V v a h.symm
                 · rcases List.mem_map.1 hx with ⟨i, _, h⟩; exact hV_not_X a i (congrArg Prod.fst h).symm)
            · rcases h3 (sVVar n a) ha with hx | hy | hz
              · rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩; exact hV_not_X a i hi.symm
              · exact hUV_not_YZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
                  _ (Finset.mem_union_left _ hy) rfl
              · exact hUV_not_YZ _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
                  _ (Finset.mem_union_right _ hz) rfl
        · rcases hemb with rfl | rfl
          · exfalso; rcases hmem_geq hV with ⟨u, v, _, _, rfl | rfl⟩ <;>
              (rcases (mem_varsClause _ _).1 ha with ⟨_, ha'⟩
               simp only [List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq] at ha'
               rcases ha' with ⟨h, _⟩ | ⟨h, _⟩ | hx
               · exact hU_not_V a u h
               · exact hU_not_V a v h
               · rcases List.mem_map.1 hx with ⟨i, _, h⟩; exact hU_not_X a i (congrArg Prod.fst h).symm)
          · rcases hmem_geq hV with ⟨u, v, _, huv, rfl | rfl⟩ <;>
              (rcases (mem_varsClause _ _).1 ha with ⟨_, ha'⟩; rcases (mem_varsClause _ _).1 hb with ⟨_, hb'⟩
               simp only [List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq] at ha' hb'
               have hx_no : ∀ w : Fin (n * n * (n * n)), ∀ p : Bool, (sVVar n w, p) ∉ xPosClause n := fun w p hx => by
                 rcases List.mem_map.1 hx with ⟨i, _, h⟩; exact hV_not_X w i (congrArg Prod.fst h).symm
               rcases ha' with ⟨h1, _⟩ | ⟨h1, _⟩ | hx1 <;> rcases hb' with ⟨h2, _⟩ | ⟨h2, _⟩ | hx2
               · exact False.elim (hne (h1.trans h2.symm))
               · rw [hinj h1, hinj h2]; exact huv
               · exact False.elim (hx_no b _ hx2)
               · rw [hinj h1, hinj h2, (gridGraph _ _).symm]; exact huv
               · exact False.elim (hne (h1.trans h2.symm))
               · exact False.elim (hx_no b _ hx2)
               · exact False.elim (hx_no a _ hx1)
               · exact False.elim (hx_no a _ hx1)
               · exact False.elim (hx_no a _ hx1))
      · exfalso
        have ha_in_UV : emb a ∈ sUVars n ∪ sVVars n := hemb.elim
          (fun h => h ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
          (fun h => h ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
        have ha_lt : (emb a).val < n + 2 * (n * n) := by
          rcases List.mem_append.1 hR with hsm | hbig
          · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsm
            rcases hsm with ⟨i, j, rfl⟩; rcases (mem_varsClause _ _).1 ha with ⟨_, hb'⟩
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb'
            rcases hb' with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · rw [h]; simp [sXVar]; have := i.isLt; omega
            · rw [h]; simp [sYVar]; have := (gridVert n n i j).isLt; omega
            · rw [h]; simp [sZVar]; have := (gridVert n n i j).isLt; omega
          · rw [List.mem_singleton] at hbig; subst hbig; rcases (mem_varsClause _ _).1 ha with ⟨_, hb'⟩
            rcases List.mem_map.1 hb' with ⟨k, _, h⟩
            have h1 := congrArg (fun l => l.1.val) h; simp [sZVar] at h1; have := k.isLt; omega
        have ha_ge : n + 2 * (n * n) ≤ (emb a).val := hemb.elim
          (fun h => by rw [h]; simp [sUVar]) (fun h => by rw [h]; simp [sVVar]; omega)
        omega
    · intro hadj
      have hne : a ≠ b := fun h => by subst h; rw [(gridGraph _ _).loopless] at hadj; cases hadj
      rcases hcl_in emb hemb a b hadj with ⟨c, hc, ha, hb, _⟩
      exact (primalGraph_adj_iff _ _ _).2 ⟨fun h => hne (hinj h), c, hc, hb, ha⟩
  refine ⟨?_, fun a b => ⟨hgrid_adj_eq (sUVar n) (Or.inl rfl) (sUVar_inj n) a b,
    hgrid_adj_eq (sVVar n) (Or.inr rfl) (sVVar_inj n) a b⟩, fun i a => ⟨?_, ?_⟩, ?_, ?_⟩
  · ext w; simp only [Finset.mem_univ, iff_true]
    rcases (staticVars_partition n).2.2.2.2.2 w with hX | hY | hZ | hU | hV
    · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩
      exact (mem_varsCNF _ _).2 ⟨_, List.mem_append_right _ (List.mem_append_left _ (by
        simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨i, ⟨0, by omega⟩, rfl⟩)), (mem_varsClause _ _).2 ⟨false, by simp⟩⟩
    · rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
      have hpos : 0 < n := by omega
      exact (mem_varsCNF _ _).2 ⟨_, List.mem_append_right _ (List.mem_append_left _ (by
        simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨gridRow hpos k, gridCol hpos k, rfl⟩)),
        (mem_varsClause _ _).2 ⟨true, by simp [gridVert_gridRow_gridCol hpos k]⟩⟩
    · rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
      exact (mem_varsCNF _ _).2 ⟨bigZClause n, List.mem_append_right _ (List.mem_append_right _ (by simp)),
        (mem_varsClause _ _).2 ⟨false, List.mem_map.2 ⟨k, List.mem_finRange _, rfl⟩⟩⟩
    · rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩; rcases hgrid_nbr a with ⟨b, hab⟩
      rcases hcl_in (sUVar n) (Or.inl rfl) a b hab with ⟨c, hc, ha, _, _⟩
      exact (mem_varsCNF _ _).2 ⟨c, hc, ha⟩
    · rcases Finset.mem_image.1 hV with ⟨a, _, rfl⟩; rcases hgrid_nbr a with ⟨b, hab⟩
      rcases hcl_in (sVVar n) (Or.inr rfl) a b hab with ⟨c, hc, ha, _, _⟩
      exact (mem_varsCNF _ _).2 ⟨c, hc, ha⟩
  · rcases hgrid_nbr a with ⟨b, hab⟩; rcases hcl_in (sUVar n) (Or.inl rfl) a b hab with ⟨c, hc, ha, _, hx⟩
    exact (primalGraph_adj_iff _ _ _).2 ⟨(hU_not_X a i).symm, c, hc, ha, hx i⟩
  · rcases hgrid_nbr a with ⟨b, hab⟩; rcases hcl_in (sVVar n) (Or.inr rfl) a b hab with ⟨c, hc, ha, _, hx⟩
    exact (primalGraph_adj_iff _ _ _).2 ⟨(hV_not_X a i).symm, c, hc, ha, hx i⟩
  · intro u hu v hv; by_contra htrue; simp only [Bool.not_eq_false] at htrue
    rcases (primalGraph_adj_iff _ _ _).1 htrue with ⟨_, c, hc, hvc, huc⟩
    rcases Finset.mem_image.1 hu with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hv with ⟨b, _, rfl⟩
    rcases hvar_in_cl c hc with h1 | h2 | h3
    · rcases h1 (sVVar n b) hvc with h | h
      · rcases Finset.mem_image.1 h with ⟨a', _, h'⟩; exact hU_not_V a' b h'
      · rcases Finset.mem_image.1 h with ⟨i, _, h'⟩; exact hV_not_X b i h'.symm
    · rcases h2 (sUVar n a) huc with h | h
      · rcases Finset.mem_image.1 h with ⟨b', _, h'⟩; exact hU_not_V a b' h'.symm
      · rcases Finset.mem_image.1 h with ⟨i, _, h'⟩; exact hU_not_X a i h'.symm
    · rcases h3 (sUVar n a) huc with hx | hy | hz
      · rcases Finset.mem_image.1 hx with ⟨i, _, h'⟩; exact hU_not_X a i h'.symm
      · exact hUV_not_YZ _ (Finset.mem_union_left _ hu) _ (Finset.mem_union_left _ hy) rfl
      · exact hUV_not_YZ _ (Finset.mem_union_left _ hu) _ (Finset.mem_union_right _ hz) rfl
  · intro u hu w hw; by_contra htrue; simp only [Bool.not_eq_false] at htrue
    rcases (primalGraph_adj_iff _ _ _).1 htrue with ⟨_, c, hc, hwc, huc⟩
    rcases hvar_in_cl c hc with h1 | h2 | h3
    · rcases h1 w hwc with h | h
      · exact hUV_not_YZ w (Finset.mem_union_left _ h) w hw rfl
      · rcases Finset.mem_image.1 h with ⟨i, _, h'⟩; have hlt : w.val < n := h' ▸ i.isLt
        have hge : n ≤ w.val := (Finset.mem_union.1 hw).elim
          (fun h' => by rcases Finset.mem_image.1 h' with ⟨k, _, rfl⟩; simp [sYVar])
          (fun h' => by rcases Finset.mem_image.1 h' with ⟨k, _, rfl⟩; simp [sZVar]; omega)
        omega
    · rcases h2 w hwc with h | h
      · exact hUV_not_YZ w (Finset.mem_union_right _ h) w hw rfl
      · rcases Finset.mem_image.1 h with ⟨i, _, h'⟩; have hlt : w.val < n := h' ▸ i.isLt
        have hge : n ≤ w.val := (Finset.mem_union.1 hw).elim
          (fun h' => by rcases Finset.mem_image.1 h' with ⟨k, _, rfl⟩; simp [sYVar])
          (fun h' => by rcases Finset.mem_image.1 h' with ⟨k, _, rfl⟩; simp [sZVar]; omega)
        omega
    · rcases h3 u huc with hx | hy | hz
      · rcases Finset.mem_image.1 hx with ⟨i, _, h'⟩; have hlt : u.val < n := h' ▸ i.isLt
        have hge : n + 2 * (n * n) ≤ u.val := (Finset.mem_union.1 hu).elim
          (fun h' => by rcases Finset.mem_image.1 h' with ⟨a, _, rfl⟩; simp [sUVar])
          (fun h' => by rcases Finset.mem_image.1 h' with ⟨a, _, rfl⟩; simp [sVVar]; omega)
        omega
      · exact hUV_not_YZ u hu u (Finset.mem_union_left _ hy) rfl
      · exact hUV_not_YZ u hu u (Finset.mem_union_right _ hz) rfl

/-- Treewidth lower bound for `G_{L_n ∧ R_n}` (`[Colnet24-E5]`): every tree decomposition `TD` of
`primalGraph (hardStaticCNF n)` (`2 ≤ n`) has `n * n ≤ 4 * TD.width`. -/
theorem hardStaticCNF_treeDecomp_width_lb {n : Nat} (hn : 2 ≤ n)
    (TD : TreeDecomp (primalGraph (hardStaticCNF n)) Finset.univ) : n * n ≤ 4 * TD.width := by
  have hspec := hardStaticCNF_primalGraph_spec hn
  let TD_grid : TreeDecomp (gridGraph (n * n) (n * n)) Finset.univ :=
    { numNodes := TD.numNodes, tree := TD.tree
      bag := fun t => Finset.univ.filter fun a => sUVar n a ∈ TD.bag t
      bag_subset := fun _ => Finset.subset_univ _
      topNode := fun a => TD.topNode (sUVar n a)
      topNode_mem := fun a _ => by simp [TD.topNode_mem _ (Finset.mem_univ _)]
      mem_bag_le_topNode := fun a _ t h => TD.mem_bag_le_topNode _ (Finset.mem_univ _) t (Finset.mem_filter.1 h).2
      mem_bag_parent := fun a _ t p h hne hp =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          TD.mem_bag_parent _ (Finset.mem_univ _) t p (Finset.mem_filter.1 h).2 hne hp⟩
      cover_edges := fun a _ b _ hadj => by
        rcases TD.cover_edges (sUVar n a) (Finset.mem_univ _) (sUVar n b) (Finset.mem_univ _)
          (by rw [(hspec.2.1 a b).1]; exact hadj) with ⟨t, ha, hb⟩
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩⟩ }
  have hw_le : TD_grid.width ≤ TD.width := Finset.sup_le fun t _ => by
    have hsub : (TD_grid.bag t).image (sUVar n) ⊆ TD.bag t := fun w hw => by
      rcases Finset.mem_image.1 hw with ⟨a, ha, rfl⟩; exact (Finset.mem_filter.1 ha).2
    rw [← Finset.card_image_of_injective _ (sUVar_inj n)]
    exact le_trans (Finset.card_le_card hsub) (TD.card_bag_le_width t)
  have hlb := grid_treeDecomp_width_lb (n := n * n) (m := n * n) (by nlinarith) (Nat.le_refl _) TD_grid
  omega

/-- Variable ordering `π` of Colnet Section 6 (repaired with connected row-major `U, V` order
`[Colnet24-E3]`): `x_0, y_{0,0}, z_{0,0}, ..., x_{n-1}, y_{n-1,n-1}, z_{n-1,n-1}, u_0, ..., v_0, ...`. -/
def piPos {n : Nat} (hn : 0 < n) (w : Fin (staticVars n)) : Fin (staticVars n) :=
  if h1 : w.val < n then
    ⟨w.val * (2 * n + 1), by
      unfold staticVars; have : w.val + 1 ≤ n := h1
      have : (w.val + 1) * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ this; nlinarith⟩
  else if h2 : w.val < n + n * n then
    let k := w.val - n
    ⟨(k / n) * (2 * n + 1) + 1 + 2 * (k % n), by
      unfold staticVars
      have hdiv : k / n < n := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
      have hmod : k % n < n := Nat.mod_lt k hn
      have : (k / n + 1) * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hdiv; nlinarith⟩
  else if h3 : w.val < n + 2 * (n * n) then
    let k := w.val - (n + n * n)
    ⟨(k / n) * (2 * n + 1) + 2 + 2 * (k % n), by
      unfold staticVars
      have hdiv : k / n < n := (Nat.div_lt_iff_lt_mul hn).2 (by omega)
      have hmod : k % n < n := Nat.mod_lt k hn
      have : (k / n + 1) * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right _ hdiv; nlinarith⟩
  else w

/-- Exact `piPos` values on each variable block `X, Y, Z, U, V`. -/
theorem piPos_blocks {n : Nat} (hn : 0 < n) :
    (∀ i : Fin n, (piPos hn (sXVar n i)).val = i.val * (2 * n + 1)) ∧
    (∀ i j : Fin n, (piPos hn (sYVar n (gridVert n n i j))).val = i.val * (2 * n + 1) + 1 + 2 * j.val) ∧
    (∀ i j : Fin n, (piPos hn (sZVar n (gridVert n n i j))).val = i.val * (2 * n + 1) + 2 + 2 * j.val) ∧
    (∀ a : Fin (n * n * (n * n)), (piPos hn (sUVar n a)).val = n + 2 * (n * n) + a.val) ∧
    (∀ a : Fin (n * n * (n * n)), (piPos hn (sVVar n a)).val = n + 2 * (n * n) + n * n * (n * n) + a.val) := by
  refine ⟨fun i => by simp [piPos, sXVar, i.isLt],
    fun i j => by
      have h1 : ¬ n + (gridVert n n i j).val < n := by omega
      have h2 : n + (gridVert n n i j).val < n + n * n := by have := (gridVert n n i j).isLt; omega
      simp only [piPos, sYVar, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hd : (gridVert n n i j).val / n = i.val := congrArg Fin.val (gridRow_gridVert hn i j)
      have hm : (gridVert n n i j).val % n = j.val := congrArg Fin.val (gridCol_gridVert hn i j)
      rw [hd, hm],
    fun i j => by
      have h1 : ¬ n + n * n + (gridVert n n i j).val < n := by omega
      have h2 : ¬ n + n * n + (gridVert n n i j).val < n + n * n := by omega
      have h3 : n + n * n + (gridVert n n i j).val < n + 2 * (n * n) := by have := (gridVert n n i j).isLt; omega
      simp only [piPos, sZVar, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      have hd : (gridVert n n i j).val / n = i.val := congrArg Fin.val (gridRow_gridVert hn i j)
      have hm : (gridVert n n i j).val % n = j.val := congrArg Fin.val (gridCol_gridVert hn i j)
      rw [hd, hm],
    fun a => by
      have h1 : ¬ n + 2 * (n * n) + a.val < n := by omega
      have h2 : ¬ n + 2 * (n * n) + a.val < n + n * n := by omega
      have h3 : ¬ n + 2 * (n * n) + a.val < n + 2 * (n * n) := by omega
      simp [piPos, sUVar, h1, h2, h3],
    fun a => by
      have h1 : ¬ n + 2 * (n * n) + n * n * (n * n) + a.val < n := by omega
      have h2 : ¬ n + 2 * (n * n) + n * n * (n * n) + a.val < n + n * n := by omega
      have h3 : ¬ n + 2 * (n * n) + n * n * (n * n) + a.val < n + 2 * (n * n) := by omega
      simp [piPos, sVVar, h1, h2, h3]⟩

/-- Injectivity of the variable ordering `piPos hn`. -/
theorem piPos_injective {n : Nat} (hn : 0 < n) : Function.Injective (piPos hn) := by
  intro w₁ w₂ heq
  have hval := congrArg Fin.val heq
  have hblk := piPos_blocks hn
  have hdiv_mod : ∀ i r : Nat, r < 2 * n + 1 →
      (i * (2 * n + 1) + r) / (2 * n + 1) = i ∧ (i * (2 * n + 1) + r) % (2 * n + 1) = r := fun i r hr =>
    ⟨by rw [Nat.mul_comm i, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero],
     by rw [Nat.mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  have hph1 : ∀ w : Fin (staticVars n),
      w ∈ sXVars n ∪ sYVars n ∪ sZVars n → (piPos hn w).val < n + 2 * (n * n) := fun w hw => by
    rcases Finset.mem_union.1 hw with hXY | hZ
    · rcases Finset.mem_union.1 hXY with hX | hY
      · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; rw [hblk.1 i]
        have := Nat.mul_le_mul_right (2 * n + 1) i.isLt; nlinarith
      · rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
        rw [← gridVert_gridRow_gridCol hn k, hblk.2.1]
        have h1 := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn k).isLt
        have h2 := (gridCol hn k).isLt; nlinarith
    · rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
      rw [← gridVert_gridRow_gridCol hn k, hblk.2.2.1]
      have h1 := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn k).isLt
      have h2 := (gridCol hn k).isLt; nlinarith
  have hph2 : ∀ w : Fin (staticVars n),
      w ∈ sUVars n ∪ sVVars n → (piPos hn w).val = w.val ∧ n + 2 * (n * n) ≤ w.val := fun w hw => by
    rcases Finset.mem_union.1 hw with hU | hV
    · rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩; exact ⟨hblk.2.2.2.1 a, by simp [sUVar]⟩
    · rcases Finset.mem_image.1 hV with ⟨a, _, rfl⟩; exact ⟨hblk.2.2.2.2 a, by simp [sVVar]; omega⟩
  have hpart := (staticVars_partition n).2.2.2.2.2
  by_cases hp1 : w₁ ∈ sXVars n ∪ sYVars n ∪ sZVars n
  · by_cases hp2 : w₂ ∈ sXVars n ∪ sYVars n ∪ sZVars n
    · have hdecode : ∀ w ∈ sXVars n ∪ sYVars n ∪ sZVars n,
          (∃ i : Fin n, w = sXVar n i ∧ (piPos hn w).val / (2 * n + 1) = i.val ∧
            (piPos hn w).val % (2 * n + 1) = 0) ∨
          (∃ i j : Fin n, w = sYVar n (gridVert n n i j) ∧ (piPos hn w).val / (2 * n + 1) = i.val ∧
            (piPos hn w).val % (2 * n + 1) = 1 + 2 * j.val) ∨
          (∃ i j : Fin n, w = sZVar n (gridVert n n i j) ∧ (piPos hn w).val / (2 * n + 1) = i.val ∧
            (piPos hn w).val % (2 * n + 1) = 2 + 2 * j.val) := fun w hw => by
        rcases Finset.mem_union.1 hw with hXY | hZ
        · rcases Finset.mem_union.1 hXY with hX | hY
          · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩
            rw [hblk.1 i]
            exact Or.inl ⟨i, rfl, by simp, by simp⟩
          · rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
            let i := gridRow hn k; let j := gridCol hn k
            have hk : k = gridVert n n i j := (gridVert_gridRow_gridCol hn k).symm
            have hdm := hdiv_mod i.val (1 + 2 * j.val) (by have := j.isLt; omega)
            rw [hk, hblk.2.1 i j]
            exact Or.inr (Or.inl ⟨i, j, rfl, by simpa [Nat.add_assoc] using hdm.1,
              by simpa [Nat.add_assoc] using hdm.2⟩)
        · rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
          let i := gridRow hn k; let j := gridCol hn k
          have hk : k = gridVert n n i j := (gridVert_gridRow_gridCol hn k).symm
          have hdm := hdiv_mod i.val (2 + 2 * j.val) (by have := j.isLt; omega)
          rw [hk, hblk.2.2.1 i j]
          exact Or.inr (Or.inr ⟨i, j, rfl, by simpa [Nat.add_assoc] using hdm.1,
            by simpa [Nat.add_assoc] using hdm.2⟩)
      rcases hdecode w₁ hp1 with ⟨i₁, rfl, hd1, hm1⟩ | ⟨i₁, j₁, rfl, hd1, hm1⟩ | ⟨i₁, j₁, rfl, hd1, hm1⟩ <;>
        rcases hdecode w₂ hp2 with ⟨i₂, rfl, hd2, hm2⟩ | ⟨i₂, j₂, rfl, hd2, hm2⟩ | ⟨i₂, j₂, rfl, hd2, hm2⟩
      · exact congrArg (sXVar n) (Fin.ext (by rw [← hd1, hval, hd2]))
      · rw [hval] at hm1; omega
      · rw [hval] at hm1; omega
      · rw [hval] at hm1; omega
      · rw [hval] at hm1 hd1
        exact congrArg (sYVar n) (by congr 1; exact Fin.ext (by omega); exact Fin.ext (by omega))
      · rw [hval] at hm1; omega
      · rw [hval] at hm1; omega
      · rw [hval] at hm1; omega
      · rw [hval] at hm1 hd1
        exact congrArg (sZVar n) (by congr 1; exact Fin.ext (by omega); exact Fin.ext (by omega))
    · have hw2 : w₂ ∈ sUVars n ∪ sVVars n := by
        rcases hpart w₂ with h | h | h | h | h
        · exact False.elim (hp2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        · exact False.elim (hp2 (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        · exact False.elim (hp2 (Finset.mem_union_right _ h))
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      have := hph1 w₁ hp1; have := hph2 w₂ hw2; omega
  · have hw1 : w₁ ∈ sUVars n ∪ sVVars n := by
      rcases hpart w₁ with h | h | h | h | h
      · exact False.elim (hp1 (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      · exact False.elim (hp1 (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
      · exact False.elim (hp1 (Finset.mem_union_right _ h))
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    by_cases hp2 : w₂ ∈ sXVars n ∪ sYVars n ∪ sZVars n
    · have := hph2 w₁ hw1; have := hph1 w₂ hp2; omega
    · have hw2 : w₂ ∈ sUVars n ∪ sVVars n := by
        rcases hpart w₂ with h | h | h | h | h
        · exact False.elim (hp2 (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
        · exact False.elim (hp2 (Finset.mem_union_left _ (Finset.mem_union_right _ h)))
        · exact False.elim (hp2 (Finset.mem_union_right _ h))
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      have h1 := (hph2 w₁ hw1).1; have h2 := (hph2 w₂ hw2).1; exact Fin.ext (by omega)

/-- Explicit path decomposition `T_π` of `primalGraph (hardStaticCNF n)` (`2 ≤ n`) whose `topNode`
is `piPos` (bijective in `π`-order, with connected row-major `U` and `V` `[Colnet24-E3]`) and whose
width is `≤ 2 * n * n + n`. -/
def hardStaticPathDecomp {n : Nat} (hn : 2 ≤ n) :
    TreeDecomp (primalGraph (hardStaticCNF n)) Finset.univ := by
  have hn1 : 0 < n := by omega
  have hspec := hardStaticCNF_primalGraph_spec hn
  have hblk := piPos_blocks hn1
  let P1 := n + 2 * (n * n)
  let M := n * n
  let M2 := M * M
  have hN_eq : staticVars n = P1 + 2 * M2 := by unfold staticVars P1 M2 M; ring
  let tr : RootedTree (staticVars n) :=
    { pos := by unfold staticVars; nlinarith
      parent := fun t => if h : t.val = 0 then none else some ⟨t.val - 1, by have := t.isLt; omega⟩
      root_none := by simp
      nonroot_parent := fun t ht =>
        ⟨⟨t.val - 1, by have := t.isLt; omega⟩, by simp [ht], show t.val - 1 < t.val by omega⟩ }
  have hdesc_iff : ∀ a b : Fin (staticVars n), b.val ≤ a.val → tr.IsDescendantOf a b := by
    intro a b hba
    suffices ∀ d (a b : Fin (staticVars n)), b.val + d = a.val → tr.IsDescendantOf a b from
      this (a.val - b.val) a b (by omega)
    intro d; induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact .refl _
    | succ d ih =>
      intro a b hab
      exact .step (by simp [tr, show a.val ≠ 0 by omega])
        (ih ⟨a.val - 1, by have := a.isLt; omega⟩ b (show b.val + d = a.val - 1 by omega))
  let bagFn (t : Fin (staticVars n)) : Finset (Fin (staticVars n)) :=
    if t.val < P1 then
      Finset.univ.filter fun w => (piPos hn1 w).val ≤ t.val
    else if t.val < P1 + M2 then
      sXVars n ∪ (Finset.univ.filter fun a : Fin M2 =>
        t.val - P1 ≤ a.val + M ∧ a.val ≤ t.val - P1).image (sUVar n)
    else
      sXVars n ∪ (Finset.univ.filter fun a : Fin M2 =>
        t.val - (P1 + M2) ≤ a.val + M ∧ a.val ≤ t.val - (P1 + M2)).image (sVVar n)
  have hX_pi_lt : ∀ i : Fin n, (piPos hn1 (sXVar n i)).val < P1 := fun i => by
    rw [hblk.1 i]; have := Nat.mul_le_mul_right (2 * n + 1) i.isLt; unfold P1; nlinarith
  have hU_ge : ∀ a : Fin M2, P1 ≤ (piPos hn1 (sUVar n a)).val ∧ (piPos hn1 (sUVar n a)).val < P1 + M2 := fun a => by
    rw [hblk.2.2.2.1 a]; have : a.val < M2 := a.isLt; unfold P1; omega
  have hV_ge : ∀ a : Fin M2, P1 + M2 ≤ (piPos hn1 (sVVar n a)).val := fun a => by
    rw [hblk.2.2.2.2 a]; unfold P1 M2 M; omega
  refine
    { numNodes := staticVars n, tree := tr, bag := bagFn, bag_subset := fun _ => Finset.subset_univ _
      topNode := piPos hn1
      topNode_mem := fun w _ => by
        rcases (staticVars_partition n).2.2.2.2.2 w with hX | hY | hZ | hU | hV
        · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩
          simp only [bagFn, hX_pi_lt i, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
        · rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
          have hlt : (piPos hn1 (sYVar n k)).val < P1 := by
            rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.1]
            have := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn1 k).isLt
            have := (gridCol hn1 k).isLt; unfold P1; nlinarith
          simp only [bagFn, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
        · rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
          have hlt : (piPos hn1 (sZVar n k)).val < P1 := by
            rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.2.1]
            have := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn1 k).isLt
            have := (gridCol hn1 k).isLt; unfold P1; nlinarith
          simp only [bagFn, hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and, le_refl]
        · rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩
          have hge := hU_ge a
          simp only [bagFn, show ¬ (piPos hn1 (sUVar n a)).val < P1 by omega, hge.2, ↓reduceIte,
            Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨a, by rw [hblk.2.2.2.1 a]; unfold P1; omega, rfl⟩
        · rcases Finset.mem_image.1 hV with ⟨a, _, rfl⟩
          have hge := hV_ge a
          simp only [bagFn, show ¬ (piPos hn1 (sVVar n a)).val < P1 by omega,
            show ¬ (piPos hn1 (sVVar n a)).val < P1 + M2 by omega, ↓reduceIte,
            Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact Or.inr ⟨a, by rw [hblk.2.2.2.2 a]; unfold P1 M2 M; omega, rfl⟩
      mem_bag_le_topNode := fun w _ t hwt => by
        apply hdesc_iff; simp only [bagFn] at hwt; split_ifs at hwt with h1 h2
        · exact (Finset.mem_filter.1 hwt).2
        · rcases Finset.mem_union.1 hwt with hX | hU
          · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; have := hX_pi_lt i; omega
          · rcases Finset.mem_image.1 hU with ⟨a, ha, rfl⟩; rw [hblk.2.2.2.1 a]
            have := (Finset.mem_filter.1 ha).2; unfold P1 at *; omega
        · rcases Finset.mem_union.1 hwt with hX | hV
          · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; have := hX_pi_lt i; omega
          · rcases Finset.mem_image.1 hV with ⟨a, ha, rfl⟩; rw [hblk.2.2.2.2 a]
            have := (Finset.mem_filter.1 ha).2; unfold P1 M2 M at *; omega
      mem_bag_parent := fun w _ t p hwt hne hp => by
        by_cases ht0 : t.val = 0
        · simp [tr, ht0] at hp
        · simp only [tr, ht0, ↓reduceDIte, Option.some.injEq] at hp; subst hp
          have hne_v : (piPos hn1 w).val ≠ t.val := fun h => hne (Fin.ext h.symm)
          simp only [bagFn] at hwt ⊢; split_ifs at hwt with h1 h2
          · have hlt : t.val - 1 < P1 := by omega
            simp only [hlt, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            have := (Finset.mem_filter.1 hwt).2; omega
          · rcases Finset.mem_union.1 hwt with hX | hU
            · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; have := hX_pi_lt i
              split_ifs
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · exact Finset.mem_union_left _ hX
              · omega
            · rcases Finset.mem_image.1 hU with ⟨a, ha, rfl⟩
              have ha' := (Finset.mem_filter.1 ha).2; have hpi := hblk.2.2.2.1 a
              have hgtP1 : P1 < t.val := by unfold P1 at *; omega
              have hge' : ¬ t.val - 1 < P1 := by omega
              have hlt' : t.val - 1 < P1 + M2 := by omega
              simp only [hge', hlt', ↓reduceIte]
              exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold P1 at *; omega⟩, rfl⟩)
          · rcases Finset.mem_union.1 hwt with hX | hV
            · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; have := hX_pi_lt i
              split_ifs
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              · exact Finset.mem_union_left _ hX
              · exact Finset.mem_union_left _ hX
            · rcases Finset.mem_image.1 hV with ⟨a, ha, rfl⟩
              have ha' := (Finset.mem_filter.1 ha).2; have hpi := hblk.2.2.2.2 a
              have hgt : P1 + M2 < t.val := by unfold P1 M2 M at *; omega
              have hge1 : ¬ t.val - 1 < P1 := by omega
              have hge2 : ¬ t.val - 1 < P1 + M2 := by omega
              simp only [hge1, hge2, ↓reduceIte]
              exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
                Finset.mem_filter.2 ⟨Finset.mem_univ _, by unfold P1 M2 M at *; omega⟩, rfl⟩)
      cover_edges := fun u _ v _ hadj => by
        have hP1_pos : 0 < P1 := by unfold P1; omega
        have hP1_lt : P1 - 1 < staticVars n := by unfold staticVars P1; omega
        have hbag_p1 : ∀ w, w ∈ sXVars n ∪ sYVars n ∪ sZVars n → w ∈ bagFn ⟨P1 - 1, hP1_lt⟩ := fun w hw => by
          have hlt : (piPos hn1 w).val < P1 := by
            rcases Finset.mem_union.1 hw with hXY | hZ
            · rcases Finset.mem_union.1 hXY with hX | hY
              · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; exact hX_pi_lt i
              · rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
                rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.1]
                have := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn1 k).isLt
                have := (gridCol hn1 k).isLt; unfold P1; nlinarith
            · rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
              rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.2.1]
              have := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn1 k).isLt
              have := (gridCol hn1 k).isLt; unfold P1; nlinarith
          simp only [bagFn, show P1 - 1 < P1 by omega, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        have hgrid_diff : ∀ a b : Fin M2, (gridGraph M M).adj a b = true →
            a.val ≤ b.val + M ∧ b.val ≤ a.val + M := fun a b hab => by
          have hMpos : 0 < M := by unfold M; nlinarith
          rw [gridGraph_adj_iff hMpos] at hab
          have ha_eq : a.val = (gridRow hMpos a).val * M + (gridCol hMpos a).val :=
            (congrArg Fin.val (gridVert_gridRow_gridCol hMpos a)).symm
          have hb_eq : b.val = (gridRow hMpos b).val * M + (gridCol hMpos b).val :=
            (congrArg Fin.val (gridVert_gridRow_gridCol hMpos b)).symm
          rcases hab with ⟨hr, hc⟩ | ⟨hc, hr⟩
          · rw [hr] at ha_eq; unfold natDist at hc; omega
          · rw [hc] at ha_eq; rw [natDist_eq_one_iff] at hr
            rcases hr with h | h
            · rw [← h] at hb_eq; constructor <;> nlinarith
            · rw [← h] at ha_eq; constructor <;> nlinarith
        have hpart := (staticVars_partition n).2.2.2.2.2
        have hclass : ∀ w : Fin (staticVars n),
            w ∈ sXVars n ∨ w ∈ sYVars n ∪ sZVars n ∨ w ∈ sUVars n ∨ w ∈ sVVars n := fun w => by
          rcases hpart w with h | h | h | h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (Finset.mem_union_left _ h))
          · exact Or.inr (Or.inl (Finset.mem_union_right _ h))
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr h))
        rcases hclass u with huX | huYZ | huU | huV <;> rcases hclass v with hvX | hvYZ | hvU | hvV
        · exact ⟨⟨P1 - 1, hP1_lt⟩, hbag_p1 u (Finset.mem_union_left _ (Finset.mem_union_left _ huX)),
            hbag_p1 v (Finset.mem_union_left _ (Finset.mem_union_left _ hvX))⟩
        · exact ⟨⟨P1 - 1, hP1_lt⟩, hbag_p1 u (Finset.mem_union_left _ (Finset.mem_union_left _ huX)),
            hbag_p1 v ((Finset.mem_union.1 hvYZ).elim (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h))
              (Finset.mem_union_right _))⟩
        · rcases Finset.mem_image.1 hvU with ⟨a, _, rfl⟩
          have ha_lt : a.val < M2 := a.isLt
          refine ⟨⟨P1 + a.val, by omega⟩, ?_, ?_⟩
          · simp only [bagFn, show ¬ P1 + a.val < P1 by omega, show P1 + a.val < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_left _ huX
          · simp only [bagFn, show ¬ P1 + a.val < P1 by omega, show P1 + a.val < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        · rcases Finset.mem_image.1 hvV with ⟨a, _, rfl⟩
          have ha_lt : a.val < M2 := a.isLt
          refine ⟨⟨P1 + M2 + a.val, by omega⟩, ?_, ?_⟩
          · simp only [bagFn, show ¬ P1 + M2 + a.val < P1 by omega, show ¬ P1 + M2 + a.val < P1 + M2 by omega,
              ↓reduceIte]; exact Finset.mem_union_left _ huX
          · simp only [bagFn, show ¬ P1 + M2 + a.val < P1 by omega, show ¬ P1 + M2 + a.val < P1 + M2 by omega,
              ↓reduceIte]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
        · exact ⟨⟨P1 - 1, hP1_lt⟩,
            hbag_p1 u ((Finset.mem_union.1 huYZ).elim (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h))
              (Finset.mem_union_right _)),
            hbag_p1 v (Finset.mem_union_left _ (Finset.mem_union_left _ hvX))⟩
        · exact ⟨⟨P1 - 1, hP1_lt⟩,
            hbag_p1 u ((Finset.mem_union.1 huYZ).elim (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h))
              (Finset.mem_union_right _)),
            hbag_p1 v ((Finset.mem_union.1 hvYZ).elim (fun h => Finset.mem_union_left _ (Finset.mem_union_right _ h))
              (Finset.mem_union_right _))⟩
        · have hf := hspec.2.2.2.2 v (Finset.mem_union_left _ hvU) u huYZ
          rw [(primalGraph _).symm, hadj] at hf; cases hf
        · have hf := hspec.2.2.2.2 v (Finset.mem_union_right _ hvV) u huYZ
          rw [(primalGraph _).symm, hadj] at hf; cases hf
        · rcases Finset.mem_image.1 huU with ⟨a, _, rfl⟩
          have ha_lt : a.val < M2 := a.isLt
          refine ⟨⟨P1 + a.val, by omega⟩, ?_, ?_⟩
          · simp only [bagFn, show ¬ P1 + a.val < P1 by omega, show P1 + a.val < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
          · simp only [bagFn, show ¬ P1 + a.val < P1 by omega, show P1 + a.val < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_left _ hvX
        · have hf := hspec.2.2.2.2 u (Finset.mem_union_left _ huU) v hvYZ; rw [hadj] at hf; cases hf
        · rcases Finset.mem_image.1 huU with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hvU with ⟨b, _, rfl⟩
          rw [(hspec.2.1 a b).1] at hadj; have hdiff := hgrid_diff a b hadj
          let c := max a.val b.val
          have hc_lt : c < M2 := max_lt a.isLt b.isLt
          refine ⟨⟨P1 + c, by omega⟩, ?_, ?_⟩
          · simp only [bagFn, show ¬ P1 + c < P1 by omega, show P1 + c < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only [c]; omega⟩, rfl⟩)
          · simp only [bagFn, show ¬ P1 + c < P1 by omega, show P1 + c < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨b,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only [c]; omega⟩, rfl⟩)
        · have hf := hspec.2.2.2.1 u huU v hvV; rw [hadj] at hf; cases hf
        · rcases Finset.mem_image.1 huV with ⟨a, _, rfl⟩
          have ha_lt : a.val < M2 := a.isLt
          refine ⟨⟨P1 + M2 + a.val, by omega⟩, ?_, ?_⟩
          · simp only [bagFn, show ¬ P1 + M2 + a.val < P1 by omega, show ¬ P1 + M2 + a.val < P1 + M2 by omega,
              ↓reduceIte]; exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
          · simp only [bagFn, show ¬ P1 + M2 + a.val < P1 by omega, show ¬ P1 + M2 + a.val < P1 + M2 by omega,
              ↓reduceIte]; exact Finset.mem_union_left _ hvX
        · have hf := hspec.2.2.2.2 u (Finset.mem_union_right _ huV) v hvYZ; rw [hadj] at hf; cases hf
        · have hf := hspec.2.2.2.1 v hvU u huV; rw [(primalGraph _).symm, hadj] at hf; cases hf
        · rcases Finset.mem_image.1 huV with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hvV with ⟨b, _, rfl⟩
          rw [(hspec.2.1 a b).2] at hadj; have hdiff := hgrid_diff a b hadj
          let c := max a.val b.val
          have hc_lt : c < M2 := max_lt a.isLt b.isLt
          refine ⟨⟨P1 + M2 + c, by omega⟩, ?_, ?_⟩
          · simp only [bagFn, show ¬ P1 + M2 + c < P1 by omega, show ¬ P1 + M2 + c < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨a,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only [c]; omega⟩, rfl⟩)
          · simp only [bagFn, show ¬ P1 + M2 + c < P1 by omega, show ¬ P1 + M2 + c < P1 + M2 by omega, ↓reduceIte]
            exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨b,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp only [c]; omega⟩, rfl⟩) }

/-- Path-descendant property and width upper bound `≤ 2 * n^2 + n` for `hardStaticPathDecomp hn`. -/
theorem hardStaticPathDecomp_spec {n : Nat} (hn : 2 ≤ n) :
    (∀ a b : Fin (hardStaticPathDecomp hn).numNodes, b.val ≤ a.val →
      (hardStaticPathDecomp hn).tree.IsDescendantOf a b) ∧
    (hardStaticPathDecomp hn).width ≤ 2 * (n * n) + n := by
  have hn1 : 0 < n := by omega
  have hdesc : ∀ a b : Fin (hardStaticPathDecomp hn).numNodes, b.val ≤ a.val →
      (hardStaticPathDecomp hn).tree.IsDescendantOf a b := by
    intro a b hba
    suffices ∀ d (a b : Fin (hardStaticPathDecomp hn).numNodes), b.val + d = a.val →
        (hardStaticPathDecomp hn).tree.IsDescendantOf a b from this (a.val - b.val) a b (by omega)
    intro d; induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact .refl _
    | succ d ih =>
      intro a b hab
      exact .step (by simp [hardStaticPathDecomp, show a.val ≠ 0 by omega])
        (ih ⟨a.val - 1, by have := a.isLt; omega⟩ b (show b.val + d = a.val - 1 by omega))
  refine ⟨hdesc, Finset.sup_le fun t _ => ?_⟩
  have hinterval : ∀ (s : Finset Nat) (lo hi : Nat), (∀ x ∈ s, lo ≤ x ∧ x ≤ hi) → s.card ≤ hi + 1 - lo := by
    intro s lo hi h
    have hsub : s ⊆ (List.range (hi + 1 - lo)).toFinset.image (· + lo) := fun x hx => by
      rcases h x hx with ⟨_, _⟩
      exact Finset.mem_image.2 ⟨x - lo, by simp only [List.mem_toFinset, List.mem_range]; omega, by omega⟩
    exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le
      (le_trans (List.toFinset_card_le _) (by rw [List.length_range])))
  have hXcard := (staticVars_partition n).1
  simp only [hardStaticPathDecomp]; split_ifs with h1 h2
  · have hcard := hinterval ((Finset.univ.filter fun w => (piPos hn1 w).val ≤ t.val).image
      (fun w => (piPos hn1 w).val)) 0 t.val fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨w, hw, rfl⟩
        exact ⟨Nat.zero_le _, (Finset.mem_filter.1 hw).2⟩
    rw [Finset.card_image_of_injective _ fun a b h => piPos_injective hn1 (Fin.ext h)] at hcard
    omega
  · have hwin := hinterval ((Finset.univ.filter fun a : Fin (n * n * (n * n)) =>
        t.val - (n + 2 * (n * n)) ≤ a.val + n * n ∧ a.val ≤ t.val - (n + 2 * (n * n))).image Fin.val)
      (t.val - (n + 2 * (n * n)) - n * n) (t.val - (n + 2 * (n * n))) fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
        have := (Finset.mem_filter.1 ha).2; omega
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hwin
    have hu := Finset.card_union_le (sXVars n) ((Finset.univ.filter fun a : Fin (n * n * (n * n)) =>
      t.val - (n + 2 * (n * n)) ≤ a.val + n * n ∧ a.val ≤ t.val - (n + 2 * (n * n))).image (sUVar n))
    have himg : ((Finset.univ.filter fun a : Fin (n * n * (n * n)) =>
      t.val - (n + 2 * (n * n)) ≤ a.val + n * n ∧ a.val ≤ t.val - (n + 2 * (n * n))).image (sUVar n)).card ≤
        n * n + 1 := le_trans Finset.card_image_le (by omega)
    have hnn : 1 ≤ n * n := by nlinarith
    omega
  · have hwin := hinterval ((Finset.univ.filter fun a : Fin (n * n * (n * n)) =>
        t.val - (n + 2 * (n * n) + n * n * (n * n)) ≤ a.val + n * n ∧
        a.val ≤ t.val - (n + 2 * (n * n) + n * n * (n * n))).image Fin.val)
      (t.val - (n + 2 * (n * n) + n * n * (n * n)) - n * n)
      (t.val - (n + 2 * (n * n) + n * n * (n * n))) fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨a, ha, rfl⟩
        have := (Finset.mem_filter.1 ha).2; omega
    rw [Finset.card_image_of_injective _ Fin.val_injective] at hwin
    have hu := Finset.card_union_le (sXVars n) ((Finset.univ.filter fun a : Fin (n * n * (n * n)) =>
      t.val - (n + 2 * (n * n) + n * n * (n * n)) ≤ a.val + n * n ∧
      a.val ≤ t.val - (n + 2 * (n * n) + n * n * (n * n))).image (sVVar n))
    have himg : ((Finset.univ.filter fun a : Fin (n * n * (n * n)) =>
      t.val - (n + 2 * (n * n) + n * n * (n * n)) ≤ a.val + n * n ∧
      a.val ≤ t.val - (n + 2 * (n * n) + n * n * (n * n))).image (sVVar n)).card ≤
        n * n + 1 := le_trans Finset.card_image_le (by omega)
    have hnn : 1 ≤ n * n := by nlinarith
    omega

/-! ## Section 3: Dynamic Exponential Lower Bound (`Lemmas 23–25`, `[Colnet24-E6, E7, E8]`) -/

/-- Explicit size threshold `n₀(ε) = max 4 (16 * ⌈1 + ε⌉ + 1)` (`[Colnet24-E7]`) ensuring both
`9 * n^4 > 4 * staticVars n` (so `X ⊆ S` in Lemma 24) and `16 ≤ |I|`, `2 ≤ |Z \ S|`. -/
def staticDynThreshold (epsNum epsDen : Nat) : Nat :=
  max 4 (16 * (1 + (epsNum + epsDen - 1) / epsDen) + 1)

/-- Negative control `[Colnet24-E7]` (`NC-15`): the strict inequality `9 * n^4 > 4 * staticVars n`
(equivalently `(3/2) * n^4 > (2/3) * N`) used in Lemma 24 fails at `n = 1, 2, 3` and holds for
every `n ≥ 4`. -/
theorem nc_lemma24_small_n :
    (¬ (4 * staticVars 1 < 9 * 1 ^ 4)) ∧
    (¬ (4 * staticVars 2 < 9 * 2 ^ 4)) ∧
    (¬ (4 * staticVars 3 < 9 * 3 ^ 4)) ∧
    (∀ n : Nat, 4 ≤ n → 4 * staticVars n < 9 * n ^ 4) := by
  refine ⟨by decide, by decide, by decide, fun n hn => ?_⟩
  unfold staticVars
  have h16 : 16 ≤ n * n := by nlinarith
  have h1 : 16 * (n * n) ≤ n * n * (n * n) := Nat.mul_le_mul_right (n * n) h16
  have h2 : 4 * n ≤ n * n := by nlinarith
  have hpow : n ^ 4 = n * n * (n * n) := by ring
  rw [hpow]; omega

/-- Indices `i ∈ Fin n` whose `(Y_i, Z_i)` block contains at least one pair `(y_{i,j}, z_{i,j})`
completely disjoint from separator `S` (`I` in Colnet 2024, Section 6). -/
def goodBlocks (n : Nat) (S : Finset (Fin (staticVars n))) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    ∃ j : Fin n, sYVar n (gridVert n n i j) ∉ S ∧ sZVar n (gridVert n n i j) ∉ S

/-- Lemma 24 (`[Colnet24-E7, E8]`): for `n ≥ staticDynThreshold epsNum epsDen`, any
`(1 + epsNum/epsDen)`-approximate `(2/3)`-balanced separator `S` of `primalGraph (hardStaticCNF n)`
satisfies `X ⊆ S`, `epsDen * |S| ≤ (epsDen + epsNum) * n`, the tight good-block bound
`epsDen * (n - |I|) ≤ epsNum` (`[Colnet24-E8]`), `16 ≤ |I|`, `n / 2 ≤ |I|`, and `2 ≤ |Z \ S|`. -/
theorem lemma24_sep_contains_X {n epsNum epsDen : Nat} (heps : 0 < epsDen)
    (hn : staticDynThreshold epsNum epsDen ≤ n) {S : Finset (Fin (staticVars n))}
    (hvc : ValidCutset (.dynamic 2 3 epsNum epsDen) (hardStaticCNF n) S) :
    sXVars n ⊆ S ∧
    epsDen * S.card ≤ (epsDen + epsNum) * n ∧
    epsDen * (n - (goodBlocks n S).card) ≤ epsNum ∧
    16 ≤ (goodBlocks n S).card ∧
    n / 2 ≤ (goodBlocks n S).card ∧
    2 ≤ (sZVars n \ S).card := by
  unfold staticDynThreshold at hn
  let c := 1 + (epsNum + epsDen - 1) / epsDen
  have hc_pos : 1 ≤ c := Nat.le_add_right 1 _
  have hc_mul : epsDen + epsNum ≤ epsDen * c := by
    have hdiv := Nat.div_add_mod (epsNum + epsDen - 1) epsDen
    have hmod : (epsNum + epsDen - 1) % epsDen < epsDen := Nat.mod_lt _ heps
    have h1 : epsNum ≤ epsDen * ((epsNum + epsDen - 1) / epsDen) := by omega
    have h2 : epsDen * c = epsDen + epsDen * ((epsNum + epsDen - 1) / epsDen) := by
      dsimp only [c]; rw [Nat.mul_add, Nat.mul_one]
    omega
  have hn_ge4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn_gec : 16 * c + 1 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hspec := hardStaticCNF_primalGraph_spec hn2
  have hpart := staticVars_partition n
  have hvars : varsCNF (hardStaticCNF n) = Finset.univ := hspec.1
  unfold ValidCutset at hvc; rw [hvars] at hvc
  have hX_sep : IsBalancedSep (primalGraph (hardStaticCNF n)) Finset.univ (sXVars n) 2 3 := by
    refine ⟨Finset.subset_univ _, fun C hCm => ?_⟩
    rcases mem_connectedComps_spec hCm with ⟨⟨v₀, hv₀⟩, hCsub, hCconn, _⟩
    have hC_noX : ∀ w ∈ C, w ∉ sXVars n := fun w hw => (Finset.mem_sdiff.1 (hCsub hw)).2
    have hclosed : ∀ (P : Finset (Fin (staticVars n))),
        (∀ a ∈ P, ∀ b ∈ C, (primalGraph (hardStaticCNF n)).adj a b = true → b ∈ P) →
        v₀ ∈ P → C ⊆ P := fun P hstep hvP w hw => by
      have hgo : ∀ a b, ReachIn (primalGraph (hardStaticCNF n)) C a b → a ∈ P → b ∈ P := by
        intro a b hr; induction hr with
        | refl _ => exact id
        | @step a b _ _ hadj hbc ih => exact fun ha => ih (hstep a ha b hbc.mem_left hadj)
      exact hgo v₀ w (hCconn v₀ hv₀ w hw) hvP
    have hCle : C.card ≤ n * n * (n * n) := by
      rcases hpart.2.2.2.2.2 v₀ with hX | hY | hZ | hU | hV
      · exact False.elim (hC_noX v₀ hv₀ hX)
      · have hsub := hclosed (sYVars n ∪ sZVars n) (fun a ha b hb hadj => by
          rcases hpart.2.2.2.2.2 b with hX' | hY' | hZ' | hU' | hV'
          · exact False.elim (hC_noX b hb hX')
          · exact Finset.mem_union_left _ hY'
          · exact Finset.mem_union_right _ hZ'
          · have hf := hspec.2.2.2.2 b (Finset.mem_union_left _ hU') a ha
            rw [(primalGraph _).symm, hadj] at hf; cases hf
          · have hf := hspec.2.2.2.2 b (Finset.mem_union_right _ hV') a ha
            rw [(primalGraph _).symm, hadj] at hf; cases hf) (Finset.mem_union_left _ hY)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [hpart.2.1, hpart.2.2.1] at hle; have h16 : 2 ≤ n * n := by nlinarith
        exact le_trans hle (by nlinarith)
      · have hsub := hclosed (sYVars n ∪ sZVars n) (fun a ha b hb hadj => by
          rcases hpart.2.2.2.2.2 b with hX' | hY' | hZ' | hU' | hV'
          · exact False.elim (hC_noX b hb hX')
          · exact Finset.mem_union_left _ hY'
          · exact Finset.mem_union_right _ hZ'
          · have hf := hspec.2.2.2.2 b (Finset.mem_union_left _ hU') a ha
            rw [(primalGraph _).symm, hadj] at hf; cases hf
          · have hf := hspec.2.2.2.2 b (Finset.mem_union_right _ hV') a ha
            rw [(primalGraph _).symm, hadj] at hf; cases hf) (Finset.mem_union_right _ hZ)
        have hle := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
        rw [hpart.2.1, hpart.2.2.1] at hle; have h16 : 2 ≤ n * n := by nlinarith
        exact le_trans hle (by nlinarith)
      · have hsub := hclosed (sUVars n) (fun a ha b hb hadj => by
          rcases hpart.2.2.2.2.2 b with hX' | hY' | hZ' | hU' | hV'
          · exact False.elim (hC_noX b hb hX')
          · have hf := hspec.2.2.2.2 a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hY')
            rw [hadj] at hf; cases hf
          · have hf := hspec.2.2.2.2 a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hZ')
            rw [hadj] at hf; cases hf
          · exact hU'
          · have hf := hspec.2.2.2.1 a ha b hV'; rw [hadj] at hf; cases hf) hU
        exact le_trans (Finset.card_le_card hsub) (by rw [hpart.2.2.2.1])
      · have hsub := hclosed (sVVars n) (fun a ha b hb hadj => by
          rcases hpart.2.2.2.2.2 b with hX' | hY' | hZ' | hU' | hV'
          · exact False.elim (hC_noX b hb hX')
          · have hf := hspec.2.2.2.2 a (Finset.mem_union_right _ ha) b (Finset.mem_union_left _ hY')
            rw [hadj] at hf; cases hf
          · have hf := hspec.2.2.2.2 a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hZ')
            rw [hadj] at hf; cases hf
          · have hf := hspec.2.2.2.1 b hU' a ha; rw [(primalGraph _).symm, hadj] at hf; cases hf
          · exact hV') hV
        exact le_trans (Finset.card_le_card hsub) (by rw [hpart.2.2.2.2.1])
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (Nat.mul_le_mul_left 3 hCle) (by unfold staticVars; omega)
  have hmin_le : minBalancedSepSize (primalGraph (hardStaticCNF n)) Finset.univ 2 3 ≤ n := by
    have hle := minBalancedSepSize_le hX_sep
    rw [hpart.1] at hle; exact hle
  have hScard_eps : epsDen * S.card ≤ (epsDen + epsNum) * n :=
    le_trans hvc.2.2 (Nat.mul_le_mul_left _ hmin_le)
  have hScard_cn : S.card ≤ c * n := by
    have h1 : epsDen * S.card ≤ epsDen * (c * n) := by
      calc epsDen * S.card ≤ (epsDen + epsNum) * n := hScard_eps
        _ ≤ (epsDen * c) * n := Nat.mul_le_mul_right n hc_mul
        _ = epsDen * (c * n) := Nat.mul_assoc _ _ _
    exact Nat.le_of_mul_le_mul_left h1 heps
  have hXsub : sXVars n ⊆ S := by
    intro w hw; by_contra hwS
    rcases Finset.mem_image.1 hw with ⟨i, _, rfl⟩
    let C0 : Finset (Fin (staticVars n)) := insert (sXVar n i) ((sUVars n ∪ sVVars n) \ S)
    have hC0sub : C0 ⊆ Finset.univ \ S := fun u hu => by
      simp only [C0, Finset.mem_insert, Finset.mem_sdiff] at hu
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu.elim (fun h => h ▸ hwS) (fun h => h.2)⟩
    have hC0conn : IsConnectedIn (primalGraph (hardStaticCNF n)) C0 := by
      have htoX : ∀ u ∈ C0, ReachIn (primalGraph (hardStaticCNF n)) C0 u (sXVar n i) := fun u hu => by
        have hu' := hu
        simp only [C0, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_union] at hu'
        rcases hu' with rfl | ⟨hUV, _⟩
        · exact ReachIn.refl (Finset.mem_insert_self _ _)
        · have hadj : (primalGraph (hardStaticCNF n)).adj u (sXVar n i) = true := by
            rw [(primalGraph _).symm]
            rcases hUV with hU | hV
            · rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩; exact (hspec.2.2.1 i a).1
            · rcases Finset.mem_image.1 hV with ⟨a, _, rfl⟩; exact (hspec.2.2.1 i a).2
          exact ReachIn.step hu hadj (ReachIn.refl (Finset.mem_insert_self _ _))
      intro u hu v hv; exact (htoX u hu).trans (htoX v hv).symm
    let C := compOf (primalGraph (hardStaticCNF n)) (Finset.univ \ S) (sXVar n i)
    have hCm : C ∈ connectedComps (primalGraph (hardStaticCNF n)) (Finset.univ \ S) :=
      Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hwS⟩)
    have hC0_le_C : C0.card ≤ C.card :=
      Finset.card_le_card (connected_subset_compOf hC0sub hC0conn (Finset.mem_insert_self _ _))
    have hdisjUV : Disjoint (sUVars n) (sVVars n) := Finset.disjoint_left.2 fun u hU hV => by
      rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hV with ⟨b, _, h⟩
      have hv := congrArg Fin.val h; simp [sUVar, sVVar] at hv; have := a.isLt; omega
    have hUVcard : (sUVars n ∪ sVVars n).card = 2 * (n * n * (n * n)) := by
      rw [Finset.card_union_of_disjoint hdisjUV, hpart.2.2.2.1, hpart.2.2.2.2.1]; omega
    have hsub_card : (sUVars n ∪ sVVars n).card ≤ ((sUVars n ∪ sVVars n) \ S).card + S.card := by
      have hsub : sUVars n ∪ sVVars n ⊆ ((sUVars n ∪ sVVars n) \ S) ∪ S := fun u hu => by
        by_cases h : u ∈ S
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hu, h⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hC_lb : 2 * (n * n * (n * n)) ≤ C.card + S.card := by
      have h1 : ((sUVars n ∪ sVVars n) \ S).card ≤ C0.card := Finset.card_le_card (Finset.subset_insert _ _)
      omega
    have hbal := hvc.2.1.2 C hCm
    rw [Finset.card_univ, Fintype.card_fin] at hbal
    have hS_small : 2 * S.card ≤ n * n * (n * n) := by
      have hcn : 2 * (c * n) ≤ n * n := by nlinarith
      have hnn : n * n ≤ n * n * (n * n) := Nat.le_mul_of_pos_left _ (by nlinarith)
      omega
    have h4N := nc_lemma24_small_n.2.2.2 n hn_ge4
    have hpow : n ^ 4 = n * n * (n * n) := by ring
    rw [hpow] at h4N; omega
  have hbad_bound : epsDen * (n - (goodBlocks n S).card) ≤ epsNum := by
    let bad := Finset.univ \ goodBlocks n S
    have hbad_card : bad.card = n - (goodBlocks n S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    let pickBad : Fin n × Fin n → Fin (staticVars n) := fun p =>
      if sYVar n (gridVert n n p.1 p.2) ∈ S then sYVar n (gridVert n n p.1 p.2)
      else sZVar n (gridVert n n p.1 p.2)
    have hpick_inj : Function.Injective pickBad := fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h => by
      have hn1 : 0 < n := by omega
      have hgv : ∀ a₁ b₁ a₂ b₂ : Fin n, gridVert n n a₁ b₁ = gridVert n n a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂ :=
        fun a₁ b₁ a₂ b₂ heq =>
          ⟨by simpa [gridRow_gridVert hn1] using congrArg (gridRow hn1) heq,
           by simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) heq⟩
      have hYZ : ∀ k₁ k₂ : Fin (n * n), sYVar n k₁ ≠ sZVar n k₂ := fun k₁ k₂ e => by
        have hv := congrArg Fin.val e; simp [sYVar, sZVar] at hv; have := k₁.isLt; omega
      dsimp only [pickBad] at h; split_ifs at h
      · rcases hgv i₁ j₁ i₂ j₂ (sYVar_inj n h) with ⟨rfl, rfl⟩; rfl
      · exact False.elim (hYZ _ _ h)
      · exact False.elim (hYZ _ _ h.symm)
      · rcases hgv i₁ j₁ i₂ j₂ (sZVar_inj n h) with ⟨rfl, rfl⟩; rfl
    have hpick_mem : ∀ p ∈ bad ×ˢ (Finset.univ : Finset (Fin n)),
        pickBad p ∈ (sYVars n ∪ sZVars n) ∩ S := fun ⟨i, j⟩ hp => by
      have hi_bad : i ∉ goodBlocks n S := (Finset.mem_sdiff.1 (Finset.mem_product.1 hp).1).2
      simp only [goodBlocks, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and] at hi_bad
      dsimp only [pickBad]; split_ifs with hy
      · exact Finset.mem_inter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hy⟩
      · have hz : sZVar n (gridVert n n i j) ∈ S := Classical.byContradiction (hi_bad j hy)
        exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hz⟩
    have hYZS_lb : bad.card * n ≤ ((sYVars n ∪ sZVars n) ∩ S).card := by
      have h2 := Finset.card_le_card (Finset.image_subset_iff.2 hpick_mem)
      rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h2
      exact h2
    have hdisj_X_YZ : Disjoint (sXVars n) ((sYVars n ∪ sZVars n) ∩ S) := Finset.disjoint_left.2 fun w hX hYZ => by
      rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩
      rcases Finset.mem_union.1 (Finset.mem_inter.1 hYZ).1 with hY | hZ
      · rcases Finset.mem_image.1 hY with ⟨k, _, h⟩; have hv := congrArg Fin.val h
        simp [sXVar, sYVar] at hv; have := i.isLt; omega
      · rcases Finset.mem_image.1 hZ with ⟨k, _, h⟩; have hv := congrArg Fin.val h
        simp [sXVar, sZVar] at hv; have := i.isLt; omega
    have hS_lb : n + bad.card * n ≤ S.card := by
      have h1 : (sXVars n ∪ ((sYVars n ∪ sZVars n) ∩ S)).card ≤ S.card :=
        Finset.card_le_card (Finset.union_subset hXsub Finset.inter_subset_right)
      rw [Finset.card_union_of_disjoint hdisj_X_YZ, hpart.1] at h1; omega
    have hmul : epsDen * n + (epsDen * bad.card) * n ≤ epsDen * n + epsNum * n := by
      have h1 : epsDen * (n + bad.card * n) ≤ (epsDen + epsNum) * n :=
        le_trans (Nat.mul_le_mul_left epsDen hS_lb) hScard_eps
      have hL : epsDen * (n + bad.card * n) = epsDen * n + (epsDen * bad.card) * n := by ring
      have hR : (epsDen + epsNum) * n = epsDen * n + epsNum * n := by ring
      omega
    rw [← hbad_card]; exact Nat.le_of_mul_le_mul_right (by omega : (epsDen * bad.card) * n ≤ epsNum * n) (by omega)
  have hI_diff : n - (goodBlocks n S).card ≤ c :=
    Nat.le_of_mul_le_mul_left (le_trans hbad_bound (by omega : epsNum ≤ epsDen * c)) heps
  have hI_ge16 : 16 ≤ (goodBlocks n S).card := by omega
  have hI_half : n / 2 ≤ (goodBlocks n S).card := by omega
  have hZ_diff : 2 ≤ (sZVars n \ S).card := by
    let zOf : Fin n → Fin (staticVars n) := fun i =>
      if h : ∃ j : Fin n, sYVar n (gridVert n n i j) ∉ S ∧ sZVar n (gridVert n n i j) ∉ S then
        sZVar n (gridVert n n i (Classical.choose h))
      else sZVar n (gridVert n n i ⟨0, by omega⟩)
    have hz_inj : Function.Injective zOf := fun i₁ i₂ h => by
      have hn1 : 0 < n := by omega
      dsimp only [zOf] at h; split_ifs at h <;>
        simpa [gridRow_gridVert hn1] using congrArg (gridRow hn1) (sZVar_inj n h)
    have hsub : (goodBlocks n S).image zOf ⊆ sZVars n \ S := Finset.image_subset_iff.2 fun i hi => by
      have hgood := (Finset.mem_filter.1 hi).2
      dsimp only [zOf]; simp only [hgood, ↓reduceDIte]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), (Classical.choose_spec hgood).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hz_inj] at hle; omega
  exact ⟨hXsub, hScard_eps, hbad_bound, hI_ge16, hI_half, hZ_diff⟩

/- Helper: `evalCNF` distributes over list append. -/
private theorem evalCNF_append_eq {n : Nat} (F₁ F₂ : CNF n) (x : Fin n → Bool) :
    evalCNF (F₁ ++ F₂) x = (evalCNF F₁ x && evalCNF F₂ x) := by
  simp [evalCNF, List.all_append]

/-- Helper: unpack `restrictClause c δ = some c'`. -/
theorem restrictClause_eq_some_spec {n : Nat} {c c' : Clause n} {δ : PartialAssign n}
    (h : restrictClause c δ = some c') :
    c.any (litSatBy δ) = false ∧ c' = c.filter (fun l => (δ l.1).isNone) := by
  unfold restrictClause at h
  by_cases hs : c.any (litSatBy δ) = true
  · simp [hs] at h
  · have hf : c.any (litSatBy δ) = false := Bool.eq_false_iff.2 hs
    simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
    exact ⟨hf, h.symm⟩

/-- Negative control `[Colnet24-E6]` (`NC-16`): leaving `(U ∪ V) ∩ S` unfixed in Lemma 25's
assignment `β` allows `u_0 = false, u_1 = true` together with `x_0 = ⋯ = x_{n-2} = false` to
collapse the grid equality clause to the unit clause `[(x_{n-1}, true)]`, forcing `x_{n-1}` into
the backbone (`¬ EmptyBackbone`) and breaking the paper's unextended claim. -/
theorem nc_beta_unextended_backbone {n : Nat} (hn : 2 ≤ n) :
    let a0 : Fin (n * n * (n * n)) := ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩
    let a1 : Fin (n * n * (n * n)) :=
      ⟨1, by have h4 : 4 ≤ n * n := by nlinarith
             exact Nat.lt_of_lt_of_le (by omega : 1 < 4 * 4) (Nat.mul_le_mul h4 h4)⟩
    let xLast : Fin (staticVars n) := sXVar n ⟨n - 1, by omega⟩
    let αBad : PartialAssign (staticVars n) := fun w =>
      if w = sUVar n a0 then some false
      else if w = sUVar n a1 then some true
      else if w.val < n - 1 then some false
      else none
    xLast ∈ varsCNF (conditionCNF (hardStaticCNF n) αBad) ∧
    EntailsLit (conditionCNF (hardStaticCNF n) αBad) (xLast, true) ∧
    ¬ EmptyBackbone (conditionCNF (hardStaticCNF n) αBad) := by
  intro a0 a1 xLast αBad
  have hm : 0 < n * n := by nlinarith
  have hm2 : 2 ≤ n * n := by nlinarith
  have hadj : (gridGraph (n * n) (n * n)).adj a0 a1 = true := by
    rw [gridGraph_adj_iff hm]; left
    have hr0 : (gridRow hm a0).val = 0 := by simp [gridRow, a0]
    have hr1 : (gridRow hm a1).val = 0 := by
      change 1 / (n * n) = 0; exact Nat.div_eq_of_lt (by omega)
    have hc0 : (gridCol hm a0).val = 0 := by simp [gridCol, a0]
    have hc1 : (gridCol hm a1).val = 1 := by
      change 1 % (n * n) = 1; exact Nat.mod_eq_of_lt (by omega)
    exact ⟨Fin.ext (by omega), by unfold natDist; omega⟩
  have hcl_mem : [(sUVar n a0, true), (sUVar n a1, false)] ++ xPosClause n ∈ hardStaticCNF n := by
    apply List.mem_append_left; apply List.mem_append_left
    unfold gridEqCNF; simp only [List.mem_flatMap, List.mem_finRange, true_and]
    exact ⟨a0, a1, by simp [show a0.val < a1.val from by simp [a0, a1], hadj]⟩
  have hne_U : sUVar n a0 ≠ sUVar n a1 := fun h => by
    have := congrArg Fin.val h; simp [sUVar, a0, a1] at this
  have hne_UX : ∀ (a : Fin (n * n * (n * n))) (i : Fin n), sUVar n a ≠ sXVar n i := fun a i h => by
    have hv := congrArg Fin.val h; simp [sUVar, sXVar] at hv; have := i.isLt; omega
  have hα_x : ∀ i : Fin n, αBad (sXVar n i) = if i.val < n - 1 then some false else none := fun i => by
    dsimp only [αBad]; simp only [(hne_UX a0 i).symm, (hne_UX a1 i).symm, ↓reduceIte]; rfl
  have hα_last : αBad xLast = none := by dsimp only [xLast]; rw [hα_x]; simp
  have hrest_cl : restrictClause ([(sUVar n a0, true), (sUVar n a1, false)] ++ xPosClause n) αBad =
      some [(xLast, true)] := by
    unfold restrictClause
    have hnosat : ([(sUVar n a0, true), (sUVar n a1, false)] ++ xPosClause n).any (litSatBy αBad) = false := by
      rw [Bool.eq_false_iff]; intro h; simp only [List.any_eq_true] at h
      rcases h with ⟨l, hl, hsat⟩; simp only [List.cons_append, List.nil_append, List.mem_cons] at hl
      rcases hl with rfl | rfl | hx
      · simp [litSatBy, αBad] at hsat
      · simp [litSatBy, αBad, hne_U.symm] at hsat
      · rcases List.mem_map.1 hx with ⟨i, _, rfl⟩
        simp only [litSatBy, hα_x i] at hsat; split_ifs at hsat; simp at hsat
    rw [hnosat]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
    have hfa0 : (αBad (sUVar n a0)).isNone = false := by simp [αBad]
    have hfa1 : (αBad (sUVar n a1)).isNone = false := by simp [αBad, hne_U.symm]
    simp only [List.cons_append, List.nil_append, List.filter_cons, hfa0, hfa1, Bool.false_eq_true, ↓reduceIte]
    unfold xPosClause
    have huniq : ∀ l : Lit (staticVars n), l ∈ (List.finRange n).map (fun i => (sXVar n i, true)) →
        ((αBad l.1).isNone = true ↔ l = (xLast, true)) := fun l hl => by
      rcases List.mem_map.1 hl with ⟨i, _, rfl⟩
      simp only [hα_x i, Prod.mk.injEq, and_true]
      split_ifs with hlt
      · simp only [Option.isNone_some, Bool.false_eq_true, false_iff]
        intro h; have hv : i.val = n - 1 := by simpa [sXVar, xLast] using congrArg Fin.val h
        omega
      · simp only [Option.isNone_none, true_iff]
        dsimp only [xLast]; exact congrArg (sXVar n) (Fin.ext (show i.val = n - 1 by have := i.isLt; omega))
    have hnodup : ((List.finRange n).map (fun i => (sXVar n i, true))).Nodup :=
      (List.nodup_finRange n).map fun i j h => sXVar_inj n (congrArg Prod.fst h)
    have hmem : (xLast, true) ∈ (List.finRange n).map (fun i => (sXVar n i, true)) :=
      List.mem_map.2 ⟨⟨n - 1, by omega⟩, List.mem_finRange _, rfl⟩
    have hfnodup := hnodup.filter (fun l => (αBad l.1).isNone)
    have hfmem : ∀ l, l ∈ ((List.finRange n).map (fun i => (sXVar n i, true))).filter
        (fun l => (αBad l.1).isNone) ↔ l = (xLast, true) := fun l => by
      rw [List.mem_filter]
      exact ⟨fun ⟨hl, hb⟩ => (huniq l hl).1 hb, fun h => by subst h; exact ⟨hmem, (huniq _ hmem).2 rfl⟩⟩
    cases hL : ((List.finRange n).map (fun i => (sXVar n i, true))).filter (fun l => (αBad l.1).isNone) with
    | nil => exfalso; have := (hfmem (xLast, true)).2 rfl; rw [hL] at this; cases this
    | cons hd tl =>
      have hhd : hd = (xLast, true) := (hfmem hd).1 (by rw [hL]; simp)
      cases tl with
      | nil => exact congrArg (· :: []) hhd
      | cons hd2 tl2 =>
        exfalso; rw [hL] at hfnodup
        have hhd2 : hd2 = (xLast, true) := (hfmem hd2).1 (by rw [hL]; simp)
        simp [hhd, hhd2] at hfnodup
  have hsat_bad : IsSat (conditionCNF (hardStaticCNF n) αBad) := by
    let x : Fin (staticVars n) → Bool := fun w => decide (w ≠ sZVar n ⟨0, hm⟩)
    refine ⟨x, ?_⟩
    rw [evalCNF_conditionCNF, hardStaticCNF, evalCNF_append_eq, Bool.and_eq_true]
    have hx_last : (αBad.apply x) xLast = true := by
      simp only [PartialAssign.apply, hα_last, x]
      have hne : xLast ≠ sZVar n ⟨0, hm⟩ := fun h => by
        have hv := congrArg Fin.val h; simp [xLast, sXVar, sZVar] at hv; omega
      simp [hne]
    have hxpos : evalClause (xPosClause n) (αBad.apply x) = true := by
      simp only [evalClause, xPosClause, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
        Function.comp_apply, evalLit]
      exact ⟨⟨n - 1, by omega⟩, by simpa [xLast] using hx_last⟩
    refine ⟨by rw [lnCNF, evalCNF_append_eq, Bool.and_eq_true, evalCNF_gridEqCNF, evalCNF_gridEqCNF]
               exact ⟨Or.inl hxpos, Or.inl hxpos⟩, ?_⟩
    rw [evalCNF_rnCNF]; constructor
    · intro i j _; left
      have hne1 : sYVar n (gridVert n n i j) ≠ sUVar n a0 := fun h => by
        have hv := congrArg Fin.val h; simp [sYVar, sUVar] at hv; have := (gridVert n n i j).isLt; omega
      have hne2 : sYVar n (gridVert n n i j) ≠ sUVar n a1 := fun h => by
        have hv := congrArg Fin.val h; simp [sYVar, sUVar] at hv; have := (gridVert n n i j).isLt; omega
      have hne3 : sYVar n (gridVert n n i j) ≠ sZVar n ⟨0, hm⟩ := fun h => by
        have hv := congrArg Fin.val h; simp [sYVar, sZVar] at hv; have := (gridVert n n i j).isLt; omega
      have hαy : αBad (sYVar n (gridVert n n i j)) = none := by
        dsimp only [αBad]; simp only [hne1, hne2, ↓reduceIte]
        have hnot : ¬ (sYVar n (gridVert n n i j)).val < n - 1 := by simp [sYVar]; omega
        simp [hnot]
      simp [PartialAssign.apply, hαy, x, hne3]
    · refine ⟨⟨0, hm⟩, ?_⟩
      have hne1 : sZVar n ⟨0, hm⟩ ≠ sUVar n a0 := fun h => by
        have hv := congrArg Fin.val h; simp [sZVar, sUVar] at hv; omega
      have hne2 : sZVar n ⟨0, hm⟩ ≠ sUVar n a1 := fun h => by
        have hv := congrArg Fin.val h; simp [sZVar, sUVar] at hv; omega
      have hαz : αBad (sZVar n ⟨0, hm⟩) = none := by
        dsimp only [αBad]; simp only [hne1, hne2, ↓reduceIte]
        have hnot : ¬ (sZVar n ⟨0, hm⟩).val < n - 1 := by simp [sZVar]; omega
        simp [hnot]
      simp [PartialAssign.apply, hαz, x]
  have hno_nil : [] ∉ (hardStaticCNF n).filterMap (fun c => restrictClause c αBad) := by
    intro hmem; rcases hsat_bad with ⟨x, hx⟩
    unfold conditionCNF simplifyCNF at hx; simp only [hmem, ↓reduceIte] at hx; simp [evalCNF, evalClause] at hx
  have hunit_mem : [(xLast, true)] ∈ conditionCNF (hardStaticCNF n) αBad := by
    unfold conditionCNF simplifyCNF; simp only [hno_nil, ↓reduceIte]
    exact List.mem_filterMap.2 ⟨_, hcl_mem, hrest_cl⟩
  have hvar : xLast ∈ varsCNF (conditionCNF (hardStaticCNF n) αBad) :=
    (mem_varsCNF _ _).2 ⟨[(xLast, true)], hunit_mem, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩
  have hent : EntailsLit (conditionCNF (hardStaticCNF n) αBad) (xLast, true) := fun x hx => by
    simp only [evalCNF, List.all_eq_true] at hx
    simpa [evalClause, evalLit] using hx [(xLast, true)] hunit_mem
  exact ⟨hvar, hent, fun hbb => hbb.2 xLast hvar true hent⟩

/-- Sequential composition of two partial assignments: `δ₁` takes precedence over `δ₂`. -/
def paCompose {n : Nat} (δ₁ δ₂ : PartialAssign n) : PartialAssign n :=
  fun v => match δ₁ v with | some b => some b | none => δ₂ v

/-- `conditionCNF` composes cleanly under `paCompose` (unconditionally for every CNF). -/
theorem conditionCNF_paCompose {n : Nat} (F : CNF n) (δ₁ δ₂ : PartialAssign n) :
    conditionCNF (conditionCNF F δ₁) δ₂ = conditionCNF F (paCompose δ₁ δ₂) := by
  have hrc : ∀ c : Clause n,
      (match restrictClause c δ₁ with | none => none | some c₁ => restrictClause c₁ δ₂) =
        restrictClause c (paCompose δ₁ δ₂) := fun c => by
    unfold restrictClause
    by_cases h1 : c.any (litSatBy δ₁) = true
    · simp only [h1, ↓reduceIte]
      have h12 : c.any (litSatBy (paCompose δ₁ δ₂)) = true := by
        simp only [List.any_eq_true] at h1 ⊢
        rcases h1 with ⟨l, hl, hs⟩; refine ⟨l, hl, ?_⟩
        unfold litSatBy at hs ⊢; unfold paCompose
        cases hδ : δ₁ l.1 with | none => simp [hδ] at hs | some b => simpa [hδ] using hs
      simp [h12]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hsat_iff : (c.filter fun l => (δ₁ l.1).isNone).any (litSatBy δ₂) =
          c.any (litSatBy (paCompose δ₁ δ₂)) := by
        apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, List.mem_filter]
        constructor
        · rintro ⟨l, ⟨hl, hnone⟩, hs⟩; refine ⟨l, hl, ?_⟩
          cases hδ : δ₁ l.1 with
          | some _ => simp [hδ] at hnone
          | none => simpa [litSatBy, paCompose, hδ] using hs
        · rintro ⟨l, hl, hs⟩
          cases hδ : δ₁ l.1 with
          | some b =>
            exfalso; apply h1; simp only [List.any_eq_true]
            exact ⟨l, hl, by simpa [litSatBy, paCompose, hδ] using hs⟩
          | none => exact ⟨l, ⟨hl, by simp [hδ]⟩, by simpa [litSatBy, paCompose, hδ] using hs⟩
      rw [hsat_iff]; split_ifs with h2
      · rfl
      · congr 1; rw [List.filter_filter]; congr 1; funext l
        cases hδ : δ₁ l.1 <;> simp [paCompose, hδ]
  have hfm : (F.filterMap (fun c => restrictClause c δ₁)).filterMap (fun c => restrictClause c δ₂) =
      F.filterMap (fun c => restrictClause c (paCompose δ₁ δ₂)) := by
    induction F with
    | nil => rfl
    | cons c rest ih =>
      simp only [List.filterMap_cons]
      have hc := hrc c
      cases h1 : restrictClause c δ₁ with
      | none => rw [h1] at hc; rw [← hc]; exact ih
      | some c₁ =>
        rw [h1] at hc; simp only [List.filterMap_cons, hc]
        cases restrictClause c (paCompose δ₁ δ₂) <;> simp [ih]
  unfold conditionCNF simplifyCNF
  by_cases hemp : [] ∈ F.filterMap (fun c => restrictClause c δ₁)
  · simp only [hemp, ↓reduceIte]
    have hnil2 : [] ∈ F.filterMap (fun c => restrictClause c (paCompose δ₁ δ₂)) := by
      rw [← hfm]; exact List.mem_filterMap.2 ⟨[], hemp, by simp [restrictClause]⟩
    have hnil1 : [] ∈ ([[]] : CNF n).filterMap (fun c => restrictClause c δ₂) := by
      simp [restrictClause]
    simp [hnil1, hnil2]
  · simp only [hemp, ↓reduceIte, hfm]

/- `EmptyBackbone` is invariant under semantic equivalence (`SemEquiv`). -/
private theorem emptyBackbone_of_semEquiv {n : Nat} {F G : CNF n}
    (h : SemEquiv F G) (he : EmptyBackbone F) : EmptyBackbone G := by
  refine ⟨let ⟨x, hx⟩ := he.1; ⟨x, (h x).symm.trans hx⟩, fun v _ b hent => ?_⟩
  by_cases hv : v ∈ varsCNF F
  · exact he.2 v hv b fun x hx => hent x ((h x).symm.trans hx)
  · rcases he.1 with ⟨x, hx⟩
    let x' : Fin n → Bool := fun w => if w = v then !b else x w
    have hx' : evalCNF G x' = true := (h x').symm.trans (by
      rw [evalCNF_eq_of_agree_on_vars F x' x fun w hw => by
        simp [x', show w ≠ v from fun e => hv (e ▸ hw)]]; exact hx)
    have hl := hent x' hx'; cases b <;> simp [evalLit, x'] at hl

/-- `conditionCNF H (assignOfTerm []) = H` whenever `[] ∉ H`. -/
theorem conditionCNF_assignOfTerm_nil {n : Nat} {H : CNF n} (hne : [] ∉ H) :
    conditionCNF H (assignOfTerm []) = H := by
  have hfm : ∀ G : CNF n, G.filterMap (fun c => restrictClause c (assignOfTerm [])) = G := fun G => by
    induction G with
    | nil => rfl
    | cons c rest ih =>
      have hc : restrictClause c (assignOfTerm []) = some c := by
        unfold restrictClause
        have h1 : c.any (litSatBy (assignOfTerm [])) = false := by
          rw [Bool.eq_false_iff]; intro h; simp only [List.any_eq_true] at h
          rcases h with ⟨_, _, hs⟩; simp [litSatBy, assignOfTerm, PartialAssign.empty] at hs
        rw [h1]; simp [assignOfTerm, PartialAssign.empty]
      simp [hc, ih]
  unfold conditionCNF simplifyCNF; simp [hfm H, hne]

/-- Helper: `appendTermLits` only appends nodes. -/
theorem appendTermLits_append {n : Nat} (nodes : List (DecDNNFNode n)) (τ : Term n) :
    ∃ extra, (appendTermLits nodes τ).2 = nodes ++ extra := by
  induction τ generalizing nodes with
  | nil => exact ⟨[], by simp [appendTermLits]⟩
  | cons l rest ih =>
    rcases ih (nodes ++ [if l.2 then .dec l.1 0 1 else .dec l.1 1 0]) with ⟨e, he⟩
    exact ⟨(if l.2 then .dec l.1 0 1 else .dec l.1 1 0) :: e,
      by simpa [appendTermLits, List.append_assoc] using he⟩

/- Helper: `finalizeNode` only appends nodes to `st.nodes`. -/
private theorem finalizeNode_nodes_append {n : Nat} (st : CompilerState n) (nd : DecDNNFNode n)
    (τ : Term n) (F' : CNF n) :
    ∃ extra, (finalizeNode st nd τ F').2.nodes = st.nodes ++ extra := by
  cases τ with
  | nil => exact ⟨[nd], by simp [finalizeNode, wrapBackbone, CompilerState.addCache, CompilerState.pushNode]⟩
  | cons l ls =>
    rcases appendTermLits_append (st.nodes ++ [nd]) (l :: ls) with ⟨e, he⟩
    refine ⟨[nd] ++ e ++ [.andNode ((appendTermLits (st.nodes ++ [nd]) (l :: ls)).1 ++ [st.nodes.length])], ?_⟩
    simp only [finalizeNode, wrapBackbone, CompilerState.addCache, CompilerState.pushNode, he, List.append_assoc]

/-- Helper: exact cache after `finalizeNode`. -/
theorem finalizeNode_cache_eq {n : Nat} (st : CompilerState n) (nd : DecDNNFNode n)
    (τ : Term n) (F' : CNF n) :
    (finalizeNode st nd τ F').2.cache = (F', (st.pushNode nd).1) :: st.cache := by
  cases τ <;> rfl

/- Parameterized base formula (`hardStaticCNF n` when `withLn = true`, `rnCNF n` when `false`). -/
private def staticBaseCNF (n : Nat) (withLn : Bool) : CNF (staticVars n) :=
  if withLn then hardStaticCNF n else rnCNF n

/- Repaired Lemma 25 partial assignment `α_T` on `S`: sets `x_i ↦ (i ∈ T)` for `i : Fin n`,
and fixes `(Y ∪ Z ∪ U ∪ V) ∩ S ↦ true` (`[Colnet24-E6]`). -/
private def targetAssign (n : Nat) (S : Finset (Fin (staticVars n))) (T : Finset (Fin n)) :
    PartialAssign (staticVars n) := fun w =>
  if w ∈ S then
    if hX : w.val < n then some (decide (⟨w.val, hX⟩ ∈ T)) else some true
  else none

/- Syntactic positivity predicate on `Z \ S`: no clause contains a negative literal `(z, false)`
for any `z ∈ sZVars n \ S`. -/
private def AllZPos {n : Nat} (S : Finset (Fin (staticVars n))) (H : CNF (staticVars n)) : Prop :=
  ∀ c ∈ H, ∀ z ∈ sZVars n \ S, (z, false) ∉ c

/- Evaluation of `lnCNF n` when all `U ∪ V` variables are `true`. -/
private theorem evalCNF_lnCNF_of_allUV {n : Nat} {x : Fin (staticVars n) → Bool}
    (hUV : ∀ u ∈ sUVars n ∪ sVVars n, x u = true) : evalCNF (lnCNF n) x = true := by
  rw [lnCNF, evalCNF_append_eq, Bool.and_eq_true, evalCNF_gridEqCNF, evalCNF_gridEqCNF]
  exact ⟨Or.inr fun a b _ => by
    rw [hUV _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))),
        hUV _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))],
    Or.inr fun a b _ => by
    rw [hUV _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))),
        hUV _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))]⟩

/- Evaluation of `lnCNF n` when some `x_i` is `true`. -/
private theorem evalCNF_lnCNF_of_xtrue {n : Nat} {x : Fin (staticVars n) → Bool}
    (hx : ∃ i : Fin n, x (sXVar n i) = true) : evalCNF (lnCNF n) x = true := by
  rcases hx with ⟨i, hi⟩
  have hxpos : evalClause (xPosClause n) x = true := by
    simp only [evalClause, xPosClause, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
      Function.comp_apply, evalLit]; exact ⟨i, hi⟩
  rw [lnCNF, evalCNF_append_eq, Bool.and_eq_true, evalCNF_gridEqCNF, evalCNF_gridEqCNF]
  exact ⟨Or.inl hxpos, Or.inl hxpos⟩

/- Shared `EmptyBackbone` theorem for `conditionCNF (staticBaseCNF n withLn) α` whenever `α`
never sets any non-`X` variable to `false`, never sets `x_{i₀}` to `false`, and leaves two
distinct `Z`-variables `zA, zB` unassigned. -/
private theorem staticBase_cond_emptyBB {n : Nat} (withLn : Bool)
    {α : PartialAssign (staticVars n)} {i₀ : Fin n} {zA zB : Fin (staticVars n)}
    (hzA : zA ∈ sZVars n) (hzB : zB ∈ sZVars n) (hzAB : zA ≠ zB)
    (hαzA : α zA = none) (hαzB : α zB = none)
    (hα_nonX : ∀ w b, n ≤ w.val → α w = some b → b = true)
    (hα_x₀ : ∀ b, α (sXVar n i₀) = some b → b = true) :
    EmptyBackbone (conditionCNF (staticBaseCNF n withLn) α) := by
  let F := staticBaseCNF n withLn
  have hF_eval : ∀ x, evalCNF F x = true ↔
      (withLn = true → evalCNF (lnCNF n) x = true) ∧ evalCNF (rnCNF n) x = true := fun x => by
    cases withLn <;> simp [F, staticBaseCNF, hardStaticCNF, evalCNF_append_eq]
  have happly_nonX : ∀ (x : Fin (staticVars n) → Bool) w, n ≤ w.val → x w = true → α.apply x w = true :=
    fun x w hge hx => by
      unfold PartialAssign.apply; cases h : α w with | none => exact hx | some b => exact hα_nonX w b hge h
  have happly_x₀ : ∀ (x : Fin (staticVars n) → Bool), x (sXVar n i₀) = true → α.apply x (sXVar n i₀) = true :=
    fun x hx => by
      unfold PartialAssign.apply; cases h : α (sXVar n i₀) with | none => exact hx | some b => exact hα_x₀ b h
  have hUV_ge : ∀ u ∈ sUVars n ∪ sVVars n, n + 2 * (n * n) ≤ u.val := fun u hu => (Finset.mem_union.1 hu).elim
    (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sUVar])
    (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sVVar]; omega)
  have hZ_lt : ∀ z ∈ sZVars n, z.val < n + 2 * (n * n) := fun z hz => by
    rcases Finset.mem_image.1 hz with ⟨k, _, rfl⟩; simp [sZVar]; have := k.isLt; omega
  have hmodel_z : ∀ zS ∈ sZVars n, α zS = none →
      evalCNF (conditionCNF F α) (fun w => decide (w ≠ zS)) = true := fun zS hzS hαz => by
    rw [evalCNF_conditionCNF, hF_eval]; rcases Finset.mem_image.1 hzS with ⟨kz, _, rfl⟩
    refine ⟨fun _ => evalCNF_lnCNF_of_allUV fun u hu =>
        happly_nonX _ u (by have := hUV_ge u hu; omega) (by
          have h1 := hUV_ge u hu; have h2 := hZ_lt (sZVar n kz) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          simp [show u ≠ sZVar n kz from fun e => by rw [e] at h1; omega]),
      (evalCNF_rnCNF n _).2 ⟨fun i j _ => Or.inl (happly_nonX _ _ (by simp [sYVar]) (by
        have hne : sYVar n (gridVert n n i j) ≠ sZVar n kz := fun h => by
          have hv := congrArg Fin.val h; simp [sYVar, sZVar] at hv; have := (gridVert n n i j).isLt; omega
        simp [hne])), ⟨kz, by simp [PartialAssign.apply, hαz]⟩⟩⟩
  refine ⟨⟨_, hmodel_z zA hzA hαzA⟩, fun v hv b hent => ?_⟩
  have hαv : α v = none := by
    have hnot := (Finset.mem_sdiff.1 (varsCNF_conditionCNF_subset F α hv)).2
    rw [PartialAssign.mem_dom] at hnot; cases h : α v with | none => rfl | some _ => simp [h] at hnot
  cases b with
  | false =>
    let zS := if v = zA then zB else zA
    have hsat := hmodel_z zS (by dsimp only [zS]; split_ifs <;> assumption)
      (by dsimp only [zS]; split_ifs <;> assumption)
    have hne : v ≠ zS := by dsimp only [zS]; split_ifs with h; exact h ▸ hzAB; exact h
    have h1 := hent _ hsat; simp [evalLit, hne] at h1
  | true =>
    rcases (staticVars_partition n).2.2.2.2.2 v with hX | hY | hZ | hU | hV
    · rcases Finset.mem_image.1 hX with ⟨iv, _, rfl⟩
      rcases Finset.mem_image.1 hzA with ⟨kA, _, hzA_eq⟩
      let x : Fin (staticVars n) → Bool := fun w => decide (w ≠ sXVar n iv ∧ w ≠ zA)
      have hsat : evalCNF (conditionCNF F α) x = true := by
        rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_allUV fun u hu =>
          happly_nonX x u (by have := hUV_ge u hu; omega) (by
            have h1 := hUV_ge u hu; have h2 := hZ_lt zA hzA
            have hne1 : u ≠ sXVar n iv := fun h => by rw [h] at h1; simp [sXVar] at h1; have := iv.isLt; omega
            have hne2 : u ≠ zA := fun h => by rw [h] at h1; omega
            simp [x, hne1, hne2]),
          (evalCNF_rnCNF n _).2 ⟨fun i j _ => Or.inl (happly_nonX x _ (by simp [sYVar]) (by
            have hne1 : sYVar n (gridVert n n i j) ≠ sXVar n iv := fun h => by
              have hv' := congrArg Fin.val h; simp [sYVar, sXVar] at hv'; have := iv.isLt; omega
            have hne2 : sYVar n (gridVert n n i j) ≠ zA := fun h => by
              have hv' := congrArg Fin.val (h.trans hzA_eq.symm); simp [sYVar, sZVar] at hv'
              have := (gridVert n n i j).isLt; omega
            simp [x, hne1, hne2])), ⟨kA, by rw [hzA_eq]; simp [PartialAssign.apply, hαzA, x]⟩⟩⟩
      have h1 := hent x hsat; simp [evalLit, x] at h1
    · rcases Finset.mem_image.1 hY with ⟨kv, _, rfl⟩
      let zS := if zA = sZVar n kv then zB else zA
      have hzS_mem : zS ∈ sZVars n := by dsimp only [zS]; split_ifs <;> assumption
      have hαzS : α zS = none := by dsimp only [zS]; split_ifs <;> assumption
      have hzS_ne : zS ≠ sZVar n kv := by
        dsimp only [zS]; split_ifs with h; exact fun e => hzAB (h.trans e.symm); exact h
      rcases Finset.mem_image.1 hzS_mem with ⟨kS, _, hzS_eq⟩
      let x : Fin (staticVars n) → Bool := fun w => decide (w ≠ sYVar n kv ∧ w ≠ zS)
      have hsat : evalCNF (conditionCNF F α) x = true := by
        rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_allUV fun u hu =>
          happly_nonX x u (by have := hUV_ge u hu; omega) (by
            have h1 := hUV_ge u hu; have h2 := hZ_lt zS hzS_mem
            have hne1 : u ≠ sYVar n kv := fun h => by rw [h] at h1; simp [sYVar] at h1; have := kv.isLt; omega
            have hne2 : u ≠ zS := fun h => by rw [h] at h1; omega
            simp [x, hne1, hne2]),
          (evalCNF_rnCNF n _).2 ⟨fun i j _ => by
            by_cases hkv : gridVert n n i j = kv
            · right; rw [hkv]; exact happly_nonX x _ (by simp [sZVar]; omega) (by
                have hne1 : sZVar n kv ≠ sYVar n kv := fun h => by
                  have hv' := congrArg Fin.val h; simp [sZVar, sYVar] at hv'; have := kv.isLt; nlinarith
                simp [x, hne1, hzS_ne.symm])
            · left; exact happly_nonX x _ (by simp [sYVar]) (by
                have hne1 : sYVar n (gridVert n n i j) ≠ sYVar n kv := fun h => hkv (sYVar_inj n h)
                have hne2 : sYVar n (gridVert n n i j) ≠ zS := fun h => by
                  have hv' := congrArg Fin.val (h.trans hzS_eq.symm); simp [sYVar, sZVar] at hv'
                  have := (gridVert n n i j).isLt; omega
                simp [x, hne1, hne2]), ⟨kS, by rw [hzS_eq]; simp [PartialAssign.apply, hαzS, x]⟩⟩⟩
      have h1 := hent x hsat; simp [evalLit, x] at h1
    · have h1 := hent _ (hmodel_z v hZ hαv); simp [evalLit] at h1
    · have hv_ge : n + 2 * (n * n) ≤ v.val := hUV_ge v (Finset.mem_union_left _ hU)
      rcases Finset.mem_image.1 hzA with ⟨kA, _, hzA_eq⟩
      let x : Fin (staticVars n) → Bool := fun w => decide (w ≠ v ∧ w ≠ zA)
      have hsat : evalCNF (conditionCNF F α) x = true := by
        rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_xtrue ⟨i₀, happly_x₀ x (by
            have h1 : sXVar n i₀ ≠ v := fun h => by rw [← h] at hv_ge; simp [sXVar] at hv_ge; have := i₀.isLt; omega
            have h2 : sXVar n i₀ ≠ zA := fun h => by
              have hv' := congrArg Fin.val (h.trans hzA_eq.symm); simp [sXVar, sZVar] at hv'; have := i₀.isLt; omega
            simp [x, h1, h2])⟩,
          (evalCNF_rnCNF n _).2 ⟨fun i j _ => Or.inl (happly_nonX x _ (by simp [sYVar]) (by
            have h1 : sYVar n (gridVert n n i j) ≠ v := fun h => by
              rw [← h] at hv_ge; simp [sYVar] at hv_ge; have := (gridVert n n i j).isLt; omega
            have h2 : sYVar n (gridVert n n i j) ≠ zA := fun h => by
              have hv' := congrArg Fin.val (h.trans hzA_eq.symm); simp [sYVar, sZVar] at hv'
              have := (gridVert n n i j).isLt; omega
            simp [x, h1, h2])), ⟨kA, by rw [hzA_eq]; simp [PartialAssign.apply, hαzA, x]⟩⟩⟩
      have h1 := hent x hsat; simp [evalLit, x] at h1
    · have hv_ge : n + 2 * (n * n) ≤ v.val := hUV_ge v (Finset.mem_union_right _ hV)
      rcases Finset.mem_image.1 hzA with ⟨kA, _, hzA_eq⟩
      let x : Fin (staticVars n) → Bool := fun w => decide (w ≠ v ∧ w ≠ zA)
      have hsat : evalCNF (conditionCNF F α) x = true := by
        rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_xtrue ⟨i₀, happly_x₀ x (by
            have h1 : sXVar n i₀ ≠ v := fun h => by rw [← h] at hv_ge; simp [sXVar] at hv_ge; have := i₀.isLt; omega
            have h2 : sXVar n i₀ ≠ zA := fun h => by
              have hv' := congrArg Fin.val (h.trans hzA_eq.symm); simp [sXVar, sZVar] at hv'; have := i₀.isLt; omega
            simp [x, h1, h2])⟩,
          (evalCNF_rnCNF n _).2 ⟨fun i j _ => Or.inl (happly_nonX x _ (by simp [sYVar]) (by
            have h1 : sYVar n (gridVert n n i j) ≠ v := fun h => by
              rw [← h] at hv_ge; simp [sYVar] at hv_ge; have := (gridVert n n i j).isLt; omega
            have h2 : sYVar n (gridVert n n i j) ≠ zA := fun h => by
              have hv' := congrArg Fin.val (h.trans hzA_eq.symm); simp [sYVar, sZVar] at hv'
              have := (gridVert n n i j).isLt; omega
            simp [x, h1, h2])), ⟨kA, by rw [hzA_eq]; simp [PartialAssign.apply, hαzA, x]⟩⟩⟩
      have h1 := hent x hsat; simp [evalLit, x] at h1

/- Shared exponential lower bound engine powering both Lemma 23 (`rnCNF`) and Lemma 25
(`hardStaticCNF`) under `CompileRun` with `[smc, bb]` whenever the root cutset `S` contains `X`
and leaves at least `2` variables of `Z` outside `S`. -/
private theorem staticBase_rootCutset_exp_lb {n : Nat} (hn : 2 ≤ n) (withLn : Bool)
    {cfg : CompileConfig (staticVars n)} (hcm : cfg.cacheMode = .semantic)
    (hpm : cfg.procMode = .backbone)
    {S : Finset (Fin (staticVars n))} (hXsub : sXVars n ⊆ S) (hZ2 : 2 ≤ (sZVars n \ S).card)
    {xRoot : Fin (staticVars n)} (hxRoot : xRoot ∈ S)
    {stHi stLo : CompilerState (staticVars n)} {hiIdx loIdx : Nat}
    (hhi : CompileRun cfg (conditionCNF (staticBaseCNF n withLn) (PartialAssign.single xRoot true))
      (S.erase xRoot) (CompilerState.init (staticVars n)) hiIdx stHi)
    (hlo : CompileRun cfg (conditionCNF (staticBaseCNF n withLn) (PartialAssign.single xRoot false))
      (S.erase xRoot) stHi loIdx stLo)
    {C : DecisionDNNF (staticVars n)}
    (hCnodes : ∃ extra, C.nodes = stLo.nodes ++ extra) :
    2 ^ (goodBlocks n S).card - 1 ≤ C.size := by
  let F := staticBaseCNF n withLn
  rcases Finset.one_lt_card.1 (by omega : 1 < (sZVars n \ S).card) with ⟨zA, hzA, zB, hzB, hzAB⟩
  have hF_eval : ∀ x : Fin (staticVars n) → Bool,
      evalCNF F x = true ↔
        (withLn = true → evalCNF (lnCNF n) x = true) ∧ evalCNF (rnCNF n) x = true := fun x => by
    cases withLn <;> simp [F, staticBaseCNF, hardStaticCNF, evalCNF_append_eq]
  have hta_dom : ∀ T, (targetAssign n S T).dom = S := fun T => by
    ext w; rw [PartialAssign.mem_dom]; unfold targetAssign
    by_cases hw : w ∈ S
    · simp only [hw, ↓reduceIte, iff_true]; by_cases hlt : w.val < n <;> simp [hlt]
    · simp [hw]
  have hta_X : ∀ T (i : Fin n), targetAssign n S T (sXVar n i) = some (decide (i ∈ T)) := fun T i => by
    have hiS : sXVar n i ∈ S := hXsub (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    have hlt : (sXVar n i).val < n := i.isLt
    simp only [targetAssign, hiS, hlt, ↓reduceIte, ↓reduceDIte]; rfl
  have hta_nonX : ∀ T w, w ∈ S → n ≤ w.val → targetAssign n S T w = some true := fun T w hw hge => by
    simp only [targetAssign, hw, ↓reduceIte, show ¬ w.val < n by omega, ↓reduceDIte]
  have hta_out : ∀ T w, w ∉ S → targetAssign n S T w = none := fun T w hw => by
    simp only [targetAssign, hw, ↓reduceIte]
  have hsub_nonX_true : ∀ T {α : PartialAssign (staticVars n)}, α.SubAssign (targetAssign n S T) →
      ∀ (x : Fin (staticVars n) → Bool) (w : Fin (staticVars n)),
        n ≤ w.val → x w = true → α.apply x w = true := fun T α hsub x w hge hx => by
    unfold PartialAssign.apply; cases hα : α w with
    | none => exact hx
    | some b =>
      have hta := hsub w b hα
      by_cases hwS : w ∈ S
      · rw [hta_nonX T w hwS hge] at hta; cases hta; rfl
      · rw [hta_out T w hwS] at hta; cases hta
  have hsub_out_none : ∀ T {α : PartialAssign (staticVars n)}, α.SubAssign (targetAssign n S T) →
      ∀ w, w ∉ S → α w = none := fun T α hsub w hwS => by
    cases hα : α w with
    | none => rfl
    | some b => have hta := hsub w b hα; rw [hta_out T w hwS] at hta; cases hta
  have hsub_xtrue : ∀ T {α : PartialAssign (staticVars n)}, α.SubAssign (targetAssign n S T) →
      ∀ (x : Fin (staticVars n) → Bool) (i : Fin n),
        i ∈ T → x (sXVar n i) = true → α.apply x (sXVar n i) = true := fun T α hsub x i hiT hx => by
    unfold PartialAssign.apply; cases hα : α (sXVar n i) with
    | none => exact hx
    | some b =>
      have hta := hsub _ b hα; rw [hta_X T i] at hta; simp only [hiT, decide_true, Option.some.injEq] at hta
      simp [← hta]
  have hln_cl_spec : ∀ c ∈ lnCNF n,
      (∀ i : Fin n, (sXVar n i, true) ∈ c) ∧
      (∀ l ∈ c, l.1.val < n ∨ n + 2 * (n * n) ≤ l.1.val) := fun c hc => by
    have hgeq : ∀ {emb : Fin (n * n * (n * n)) → Fin (staticVars n)},
        (∀ a, n + 2 * (n * n) ≤ (emb a).val) → c ∈ gridEqCNF (n * n) emb (xPosClause n) →
        (∀ i : Fin n, (sXVar n i, true) ∈ c) ∧
        (∀ l ∈ c, l.1.val < n ∨ n + 2 * (n * n) ≤ l.1.val) := fun hemb hG => by
      unfold gridEqCNF at hG; simp only [List.mem_flatMap, List.mem_finRange, true_and] at hG
      rcases hG with ⟨a, b, hab⟩; split_ifs at hab with hcond
      · rcases List.mem_cons.1 hab with rfl | h1
        · refine ⟨fun i => List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩), fun l hl => ?_⟩
          simp only [List.cons_append, List.nil_append, List.mem_cons] at hl
          rcases hl with rfl | rfl | hx
          · exact Or.inr (hemb a)
          · exact Or.inr (hemb b)
          · rcases List.mem_map.1 hx with ⟨i, _, rfl⟩; exact Or.inl i.isLt
        · rcases List.mem_cons.1 h1 with rfl | h2
          · refine ⟨fun i => List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩), fun l hl => ?_⟩
            simp only [List.cons_append, List.nil_append, List.mem_cons] at hl
            rcases hl with rfl | rfl | hx
            · exact Or.inr (hemb a)
            · exact Or.inr (hemb b)
            · rcases List.mem_map.1 hx with ⟨i, _, rfl⟩; exact Or.inl i.isLt
          · cases h2
      · cases hab
    rcases List.mem_append.1 hc with hU | hV
    · exact hgeq (fun a => by simp [sUVar]) hU
    · exact hgeq (fun a => by simp [sVVar]; omega) hV
  have hAllZPos_cond : ∀ (H : CNF (staticVars n)) (δ : PartialAssign (staticVars n)),
      AllZPos S H → AllZPos S (conditionCNF H δ) := fun H δ hpos c hc z hz hneg => by
    unfold conditionCNF simplifyCNF at hc
    by_cases hemp : [] ∈ H.filterMap (fun c => restrictClause c δ)
    · simp only [hemp, ↓reduceIte, List.mem_singleton] at hc; subst hc; cases hneg
    · simp only [hemp, ↓reduceIte, List.mem_filterMap] at hc
      rcases hc with ⟨c0, hc0, hrc⟩; rcases restrictClause_eq_some_spec hrc with ⟨_, rfl⟩
      exact hpos c0 hc0 z hz (List.mem_filter.1 hneg).1
  have hAllZPos_comp : ∀ (H : CNF (staticVars n)) (D : Finset (Fin (staticVars n))),
      AllZPos S H → AllZPos S (cnfCompSubformula H D) := fun H D hpos c hc =>
    hpos c (List.mem_filter.1 hc).1
  have hAllZPos_mono : ∀ (H : CNF (staticVars n)) (x : Fin (staticVars n) → Bool),
      AllZPos S H → (∀ w, w ∉ sZVars n \ S → x w = true) →
      evalCNF H x = true → evalCNF H (fun _ => true) = true := fun H x hpos hx hev => by
    simp only [evalCNF, List.all_eq_true] at hev ⊢
    intro c hc; rcases List.any_eq_true.1 (hev c hc) with ⟨⟨w, b⟩, hmem, hlit⟩
    refine List.any_eq_true.2 ⟨(w, b), hmem, ?_⟩
    by_cases hw : w ∈ sZVars n \ S
    · cases b with
      | false => exact False.elim (hpos c hc w hw hmem)
      | true => simp [evalLit]
    · have hxw := hx w hw; cases b <;> simp [evalLit, hxw] at hlit ⊢
  have h3way : ∀ (δ : PartialAssign (staticVars n)) (y₀ : Fin (staticVars n)),
      y₀ ∈ sYVars n → [] ∉ conditionCNF F δ →
      AllZPos S (conditionCNF F δ) ∨ y₀ ∉ varsCNF (conditionCNF F δ) ∨
        IsConnectedIn (primalGraph (conditionCNF F δ)) (varsCNF (conditionCNF F δ)) := by
    intro δ y₀ hy₀Y hno_nil
    have hno_emp : [] ∉ F.filterMap (fun c => restrictClause c δ) := by
      intro hemp; unfold conditionCNF simplifyCNF at hno_nil
      simp only [hemp, ↓reduceIte] at hno_nil; exact hno_nil (List.mem_singleton.2 rfl)
    have hmem_cond : ∀ c, c ∈ conditionCNF F δ ↔ ∃ c0 ∈ F, restrictClause c0 δ = some c := fun c => by
      unfold conditionCNF simplifyCNF; simp only [hno_emp, ↓reduceIte, List.mem_filterMap]
    by_cases hzf : ∃ k : Fin (n * n), δ (sZVar n k) = some false
    · left; intro c hc z hz hneg
      rcases (hmem_cond c).1 hc with ⟨c0, hc0, hrc⟩
      rcases restrictClause_eq_some_spec hrc with ⟨hns, rfl⟩
      have hmem0 : (z, false) ∈ c0 := (List.mem_filter.1 hneg).1
      rcases Finset.mem_image.1 (Finset.mem_sdiff.1 hz).1 with ⟨kz, _, rfl⟩
      have hnot_big : c0 ≠ bigZClause n := fun heq => by
        subst heq; rcases hzf with ⟨k, hk⟩
        have h1 : (bigZClause n).any (litSatBy δ) = true := List.any_eq_true.2
          ⟨(sZVar n k, false), List.mem_map.2 ⟨k, List.mem_finRange _, rfl⟩, by simp [litSatBy, hk]⟩
        rw [h1] at hns; cases hns
      have hc0_in : c0 ∈ rnCNF n ∨ c0 ∈ lnCNF n := by
        cases withLn; exact Or.inl hc0; exact (List.mem_append.1 hc0).symm
      rcases hc0_in with hR | hL
      · rcases List.mem_append.1 hR with hsm | hbig
        · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsm
          rcases hsm with ⟨i, j, rfl⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem0
          rcases hmem0 with ⟨heq, _⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
          · have hv := congrArg Fin.val heq; simp [sZVar, sXVar] at hv; have := i.isLt; omega
          · cases hb
          · cases hb
        · exact hnot_big (List.mem_singleton.1 hbig)
      · rcases (hln_cl_spec c0 hL).2 _ hmem0 with hlt | hge
        · simp [sZVar] at hlt; omega
        · simp [sZVar] at hge; have := kz.isLt; omega
    · by_cases hy₀ : y₀ ∉ varsCNF (conditionCNF F δ)
      · exact Or.inr (Or.inl hy₀)
      · right; right; push Not at hzf hy₀
        rcases Finset.mem_image.1 hy₀Y with ⟨k₀, _, hy₀_eq⟩
        have hn1 : 0 < n := by omega
        let i₀ := gridRow hn1 k₀; let j₀ := gridCol hn1 k₀
        have hk₀ : gridVert n n i₀ j₀ = k₀ := gridVert_gridRow_gridCol hn1 k₀
        let c₀ : Clause (staticVars n) := [(sXVar n i₀, false), (sYVar n k₀, true), (sZVar n k₀, true)]
        have hc₀_F : c₀ ∈ F := by
          have hR : c₀ ∈ rnCNF n := List.mem_append_left _ (by
            simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨i₀, j₀, by rw [hk₀]⟩)
          cases withLn; exact hR; exact List.mem_append_right _ hR
        have hbig_F : bigZClause n ∈ F := by
          have hR : bigZClause n ∈ rnCNF n := List.mem_append_right _ (List.mem_singleton.2 rfl)
          cases withLn; exact hR; exact List.mem_append_right _ hR
        have hbig_ns : (bigZClause n).any (litSatBy δ) = false := by
          rw [Bool.eq_false_iff]; intro h; rcases List.any_eq_true.1 h with ⟨l, hl, hs⟩
          rcases List.mem_map.1 hl with ⟨k, _, rfl⟩
          unfold litSatBy at hs; cases hδ : δ (sZVar n k) with
          | none => simp [hδ] at hs
          | some b => cases b with | true => simp [hδ] at hs | false => exact hzf k hδ
        let cb := (bigZClause n).filter (fun l => (δ l.1).isNone)
        have hcb_mem : cb ∈ conditionCNF F δ :=
          (hmem_cond cb).2 ⟨bigZClause n, hbig_F, by unfold restrictClause; simp [hbig_ns, cb]⟩
        have hcb_z : ∀ k : Fin (n * n), δ (sZVar n k) = none → sZVar n k ∈ varsClause cb := fun k hk =>
          (mem_varsClause _ _).2 ⟨false, List.mem_filter.2
            ⟨List.mem_map.2 ⟨k, List.mem_finRange _, rfl⟩, by simp [hk]⟩⟩
        have hc₀_surv : ∃ c₀', restrictClause c₀ δ = some c₀' := by
          rcases (mem_varsCNF _ _).1 hy₀ with ⟨c, hc, hyc⟩
          rcases (hmem_cond c).1 hc with ⟨c1, hc1F, hrc1⟩
          rcases restrictClause_eq_some_spec hrc1 with ⟨_, rfl⟩
          have hyc1 : y₀ ∈ varsClause c1 := by
            rcases (mem_varsClause _ _).1 hyc with ⟨b, hb⟩
            exact (mem_varsClause _ _).2 ⟨b, (List.mem_filter.1 hb).1⟩
          have hc1_eq : c1 = c₀ := by
            have hc1_in : c1 ∈ rnCNF n ∨ c1 ∈ lnCNF n := by
              cases withLn; exact Or.inl hc1F; exact (List.mem_append.1 hc1F).symm
            rcases hc1_in with hR | hL
            · rcases List.mem_append.1 hR with hsm | hbig
              · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsm
                rcases hsm with ⟨i, j, rfl⟩; rcases (mem_varsClause _ _).1 hyc1 with ⟨_, hb⟩
                simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hb
                rcases hb with ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩
                · exfalso; have hv := congrArg Fin.val (hy₀_eq.trans heq)
                  simp [sYVar, sXVar] at hv; have := i.isLt; omega
                · have hkj := sYVar_inj n (hy₀_eq.trans heq)
                  have hi : i₀ = i := by simpa [i₀, gridRow_gridVert hn1] using congrArg (gridRow hn1) hkj
                  have hj : j₀ = j := by simpa [j₀, gridCol_gridVert hn1] using congrArg (gridCol hn1) hkj
                  subst hi; subst hj; simp [c₀, hk₀]
                · exfalso; have hv := congrArg Fin.val (hy₀_eq.trans heq)
                  simp [sYVar, sZVar] at hv; have := k₀.isLt; omega
              · exfalso; rw [List.mem_singleton] at hbig; subst hbig
                rcases (mem_varsClause _ _).1 hyc1 with ⟨_, hb⟩; rcases List.mem_map.1 hb with ⟨k, _, h⟩
                have hv := congrArg Fin.val (hy₀_eq.trans (congrArg Prod.fst h).symm)
                simp [sYVar, sZVar] at hv; have := k₀.isLt; omega
            · exfalso; rcases (mem_varsClause _ _).1 hyc1 with ⟨b, hb⟩
              rcases (hln_cl_spec c1 hL).2 (y₀, b) hb with hlt | hge
              · rw [← hy₀_eq] at hlt; simp [sYVar] at hlt
              · rw [← hy₀_eq] at hge; simp [sYVar] at hge; have := k₀.isLt; omega
          exact ⟨_, hc1_eq ▸ hrc1⟩
        rcases hc₀_surv with ⟨c₀', hc₀'_eq⟩
        have hc₀'_mem : c₀' ∈ conditionCNF F δ := (hmem_cond c₀').2 ⟨c₀, hc₀_F, hc₀'_eq⟩
        rcases restrictClause_eq_some_spec hc₀'_eq with ⟨hc₀_ns, rfl⟩
        have hδz₀ : δ (sZVar n k₀) = none := by
          cases h : δ (sZVar n k₀) with
          | none => rfl
          | some b =>
            cases b with
            | false => exact False.elim (hzf k₀ h)
            | true =>
              exfalso; have h1 : c₀.any (litSatBy δ) = true :=
                List.any_eq_true.2 ⟨(sZVar n k₀, true), by simp [c₀], by simp [litSatBy, h]⟩
              rw [h1] at hc₀_ns; cases hc₀_ns
        have hreach_cl : ∀ {c : Clause (staticVars n)} (_ : c ∈ conditionCNF F δ)
            {a b : Fin (staticVars n)}, a ∈ varsClause c → b ∈ varsClause c →
            ReachIn (primalGraph (conditionCNF F δ)) (varsCNF (conditionCNF F δ)) a b :=
          fun {c} hc {a b} ha hb => by
            have haU : a ∈ varsCNF (conditionCNF F δ) := (mem_varsCNF _ _).2 ⟨_, hc, ha⟩
            have hbU : b ∈ varsCNF (conditionCNF F δ) := (mem_varsCNF _ _).2 ⟨_, hc, hb⟩
            by_cases heq : a = b
            · subst heq; exact ReachIn.refl haU
            · exact ReachIn.step haU ((primalGraph_adj_iff _ _ _).2 ⟨heq, _, hc, hb, ha⟩) (ReachIn.refl hbU)
        have hto_z₀ : ∀ w ∈ varsCNF (conditionCNF F δ),
            ReachIn (primalGraph (conditionCNF F δ)) (varsCNF (conditionCNF F δ)) w (sZVar n k₀) := by
          intro w hw; rcases (mem_varsCNF _ _).1 hw with ⟨c, hc, hwc⟩
          rcases (hmem_cond c).1 hc with ⟨c1, hc1F, hrc1⟩
          rcases restrictClause_eq_some_spec hrc1 with ⟨hc1_ns, rfl⟩
          have hc1_in : c1 ∈ rnCNF n ∨ c1 ∈ lnCNF n := by
            cases withLn; exact Or.inl hc1F; exact (List.mem_append.1 hc1F).symm
          rcases hc1_in with hR | hL
          · rcases List.mem_append.1 hR with hsm | hbig
            · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsm
              rcases hsm with ⟨i, j, rfl⟩
              have hδz : δ (sZVar n (gridVert n n i j)) = none := by
                cases h : δ (sZVar n (gridVert n n i j)) with
                | none => rfl
                | some b =>
                  cases b with
                  | false => exact False.elim (hzf _ h)
                  | true =>
                    exfalso
                    have h1 : ([(sXVar n i, false), (sYVar n (gridVert n n i j), true),
                        (sZVar n (gridVert n n i j), true)] : Clause (staticVars n)).any (litSatBy δ) = true :=
                      List.any_eq_true.2 ⟨(sZVar n (gridVert n n i j), true), by simp, by simp [litSatBy, h]⟩
                    rw [h1] at hc1_ns; cases hc1_ns
              have hzc : sZVar n (gridVert n n i j) ∈ varsClause
                  ([(sXVar n i, false), (sYVar n (gridVert n n i j), true),
                    (sZVar n (gridVert n n i j), true)].filter fun l => (δ l.1).isNone) :=
                (mem_varsClause _ _).2 ⟨true, List.mem_filter.2 ⟨by simp, by simp [hδz]⟩⟩
              exact (hreach_cl hc hwc hzc).trans (hreach_cl hcb_mem (hcb_z _ hδz) (hcb_z k₀ hδz₀))
            · rw [List.mem_singleton] at hbig; subst hbig
              exact hreach_cl hcb_mem hwc (hcb_z k₀ hδz₀)
          · have hδx₀ : δ (sXVar n i₀) = none := by
              cases h : δ (sXVar n i₀) with
              | none => rfl
              | some b =>
                cases b with
                | false =>
                  exfalso; have h1 : c₀.any (litSatBy δ) = true :=
                    List.any_eq_true.2 ⟨(sXVar n i₀, false), by simp [c₀], by simp [litSatBy, h]⟩
                  rw [h1] at hc₀_ns; cases hc₀_ns
                | true =>
                  exfalso; have h1 : c1.any (litSatBy δ) = true :=
                    List.any_eq_true.2 ⟨(sXVar n i₀, true), (hln_cl_spec c1 hL).1 i₀, by simp [litSatBy, h]⟩
                  rw [h1] at hc1_ns; cases hc1_ns
            have hx_c : sXVar n i₀ ∈ varsClause (c1.filter fun l => (δ l.1).isNone) :=
              (mem_varsClause _ _).2 ⟨true, List.mem_filter.2 ⟨(hln_cl_spec c1 hL).1 i₀, by simp [hδx₀]⟩⟩
            have hx_c0 : sXVar n i₀ ∈ varsClause (c₀.filter fun l => (δ l.1).isNone) :=
              (mem_varsClause _ _).2 ⟨false, List.mem_filter.2 ⟨by simp [c₀], by simp [hδx₀]⟩⟩
            have hz_c0 : sZVar n k₀ ∈ varsClause (c₀.filter fun l => (δ l.1).isNone) :=
              (mem_varsClause _ _).2 ⟨true, List.mem_filter.2 ⟨by simp [c₀], by simp [hδz₀]⟩⟩
            exact (hreach_cl hc hwc hx_c).trans (hreach_cl hc₀'_mem hx_c0 hz_c0)
        intro u hu v hv; exact (hto_z₀ u hu).trans (hto_z₀ v hv).symm
  -- For every non-empty `T ⊆ goodBlocks n S`, prove `∃ w < C.nodes.length` computing `F | α_T`.
  have htarget_exists : ∀ T ∈ (goodBlocks n S).powerset.erase ∅,
      ∃ w < C.nodes.length, ∀ x, decEvalAt C.nodes x w = evalCNF (conditionCNF F (targetAssign n S T)) x := by
    intro T hT
    have hTsub : T ⊆ goodBlocks n S := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hT)
    rcases Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hT) with ⟨i₀, hi₀T⟩
    rcases (Finset.mem_filter.1 (hTsub hi₀T)).2 with ⟨j₀, hy₀S, hz₀S⟩
    let k₀ := gridVert n n i₀ j₀; let y₀ := sYVar n k₀; let z₀ := sZVar n k₀
    let αT := targetAssign n S T
    have hsig1 : ∀ {α : PartialAssign (staticVars n)}, α.SubAssign αT →
        evalCNF (conditionCNF F α) (fun w => decide (w ∉ sZVars n \ S)) = true ∧
        evalCNF (conditionCNF F α) (fun _ => true) = false := fun {α} hsub => by
      constructor
      · rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_allUV fun u hu => ?_, ?_⟩
        · have hge : n + 2 * (n * n) ≤ u.val := (Finset.mem_union.1 hu).elim
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sUVar])
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sVVar]; omega)
          have hu_notZ : u ∉ sZVars n \ S := fun h => by
            rcases Finset.mem_image.1 (Finset.mem_sdiff.1 h).1 with ⟨k, _, hk⟩
            rw [← hk] at hge; simp [sZVar] at hge; have := k.isLt; omega
          exact hsub_nonX_true T hsub _ u (by omega) (by simp [hu_notZ])
        · rw [evalCNF_rnCNF]; refine ⟨fun i j _ => Or.inl (hsub_nonX_true T hsub _ _ (by simp [sYVar]) (by
            have hy_notZ : sYVar n (gridVert n n i j) ∉ sZVars n \ S := fun h => by
              rcases Finset.mem_image.1 (Finset.mem_sdiff.1 h).1 with ⟨k, _, hk⟩
              have hv := congrArg Fin.val hk; simp [sZVar, sYVar] at hv; have := (gridVert n n i j).isLt; omega
            simp [hy_notZ])), ⟨k₀, ?_⟩⟩
          have hαz : α z₀ = none := hsub_out_none T hsub z₀ hz₀S
          have hz₀_in : z₀ ∈ sZVars n \ S :=
            Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k₀), hz₀S⟩
          simp [PartialAssign.apply, hαz, z₀, hz₀_in]
      · rw [evalCNF_conditionCNF, Bool.eq_false_iff]; intro ht
        rcases (evalCNF_rnCNF n _).1 ((hF_eval _).1 ht).2 with ⟨_, ⟨k, hk⟩⟩
        have htrue := hsub_nonX_true T hsub (fun _ => true) (sZVar n k) (by simp [sZVar]; omega) rfl
        rw [htrue] at hk; cases hk
    have hsig2 : ∀ {α : PartialAssign (staticVars n)}, α.SubAssign αT →
        let xY : Bool → Fin (staticVars n) → Bool := fun b w =>
          if w = y₀ then b else if w = z₀ then false else true
        evalCNF (conditionCNF F α) (xY true) = true ∧
        evalCNF (conditionCNF F α) (xY false) = false := fun {α} hsub => by
      intro xY
      have hy₀_ne_z₀ : y₀ ≠ z₀ := fun h => by
        have hv := congrArg Fin.val h; simp [y₀, z₀, sYVar, sZVar] at hv; have := k₀.isLt; omega
      have hαz₀ : α z₀ = none := hsub_out_none T hsub z₀ hz₀S
      have hαy₀ : α y₀ = none := hsub_out_none T hsub y₀ hy₀S
      constructor
      · rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_allUV fun u hu => ?_, ?_⟩
        · have hge : n + 2 * (n * n) ≤ u.val := (Finset.mem_union.1 hu).elim
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sUVar])
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sVVar]; omega)
          have h1 : u ≠ y₀ := fun h => by rw [h] at hge; simp [y₀, sYVar] at hge; have := k₀.isLt; omega
          have h2 : u ≠ z₀ := fun h => by rw [h] at hge; simp [z₀, sZVar] at hge; have := k₀.isLt; omega
          exact hsub_nonX_true T hsub _ u (by omega) (by simp [xY, h1, h2])
        · rw [evalCNF_rnCNF]; refine ⟨fun i j _ => Or.inl (hsub_nonX_true T hsub _ _ (by simp [sYVar]) (by
            have h2 : sYVar n (gridVert n n i j) ≠ z₀ := fun h => by
              have hv := congrArg Fin.val h; simp [z₀, sYVar, sZVar] at hv; have := (gridVert n n i j).isLt; omega
            dsimp only [xY]; split_ifs <;> simp_all)),
            ⟨k₀, by simp [PartialAssign.apply, hαz₀, xY, z₀, hy₀_ne_z₀.symm]⟩⟩
      · rw [evalCNF_conditionCNF, Bool.eq_false_iff]; intro ht
        rcases (evalCNF_rnCNF n _).1 ((hF_eval _).1 ht).2 with ⟨hsm, _⟩
        have h1 : sXVar n i₀ ≠ y₀ := fun h => by
          have hv := congrArg Fin.val h; simp [y₀, sXVar, sYVar] at hv; have := i₀.isLt; omega
        have h2 : sXVar n i₀ ≠ z₀ := fun h => by
          have hv := congrArg Fin.val h; simp [z₀, sXVar, sZVar] at hv; have := i₀.isLt; omega
        have hxi₀ := hsub_xtrue T hsub (xY false) i₀ hi₀T (by simp [xY, h1, h2])
        rcases hsm i₀ j₀ hxi₀ with hy | hz
        · simp [PartialAssign.apply, hαy₀, xY, y₀, k₀] at hy
        · simp [PartialAssign.apply, hαz₀, xY, z₀, k₀, hy₀_ne_z₀.symm] at hz
    have hEmptyBB : ∀ {α : PartialAssign (staticVars n)}, α.SubAssign αT →
        EmptyBackbone (conditionCNF F α) := fun {α} hsub =>
      staticBase_cond_emptyBB withLn (Finset.mem_sdiff.1 hzA).1 (Finset.mem_sdiff.1 hzB).1 hzAB
        (hsub_out_none T hsub zA (Finset.mem_sdiff.1 hzA).2)
        (hsub_out_none T hsub zB (Finset.mem_sdiff.1 hzB).2)
        (fun w b hge hαw => by
          have hta := hsub w b hαw; dsimp only [αT] at hta; by_cases hwS : w ∈ S
          · rw [hta_nonX T w hwS hge] at hta; cases hta; rfl
          · rw [hta_out T w hwS] at hta; cases hta)
        (fun b hαx => by
          have hta := hsub _ b hαx; dsimp only [αT] at hta; rw [hta_X T i₀] at hta
          simp only [hi₀T, decide_true, Option.some.injEq] at hta; exact hta.symm)
    let MatchesSub (H : CNF (staticVars n)) : Prop :=
      ∃ α : PartialAssign (staticVars n), α.SubAssign αT ∧ SemEquiv H (conditionCNF F α)
    let HasTarget (st : CompilerState (staticVars n)) : Prop :=
      ∃ w < st.nodes.length, ∀ x, decEvalAt st.nodes x w = evalCNF (conditionCNF F αT) x
    let CacheSafe (st : CompilerState (staticVars n)) : Prop :=
      StateSound st ∧ ∀ K j, (K, j) ∈ st.cache → MatchesSub K → HasTarget st
    let Trackable (H : CNF (staticVars n)) (Scur : Finset (Fin (staticVars n))) : Prop :=
      (∃ δ : PartialAssign (staticVars n), H = conditionCNF F δ ∧ Scur ⊆ S ∧ S ∩ varsCNF H ⊆ Scur) ∨
      (S ∩ varsCNF H = ∅) ∨ (y₀ ∉ varsCNF H) ∨ AllZPos S H
    have hHasTarget_mono : ∀ {st1 st2 : CompilerState (staticVars n)},
        (∃ extra, st2.nodes = st1.nodes ++ extra) → HasTarget st1 → HasTarget st2 := by
      rintro st1 st2 ⟨extra, heq⟩ ⟨w, hw, hval⟩
      exact ⟨w, by rw [heq, List.length_append]; omega, fun x => by
        rw [heq, decEvalAt_append _ _ _ hw]; exact hval x⟩
    have hno_AllZPos : ∀ {H : CNF (staticVars n)}, MatchesSub H → ¬ AllZPos S H := by
      rintro H ⟨α, hsub, heq⟩ hpos; have ⟨h1, h2⟩ := hsig1 hsub
      have hH2 := hAllZPos_mono H _ hpos (fun w hw => by simp [hw]) ((heq _).trans h1)
      rw [heq _, h2] at hH2; cases hH2
    have hno_y₀ : ∀ {H : CNF (staticVars n)}, MatchesSub H → y₀ ∈ varsCNF H := by
      rintro H ⟨α, hsub, heq⟩; by_contra hnot; have ⟨h1, h2⟩ := hsig2 hsub
      let xY : Bool → Fin (staticVars n) → Bool := fun b w =>
        if w = y₀ then b else if w = z₀ then false else true
      have heqY := evalCNF_eq_of_agree_on_vars H (xY true) (xY false) fun w hw => by
        simp [xY, show w ≠ y₀ from fun e => hnot (e ▸ hw)]
      rw [heq (xY true), heq (xY false), h1, h2] at heqY; cases heqY
    have hphase2_equiv : ∀ {H : CNF (staticVars n)}, MatchesSub H → S ∩ varsCNF H = ∅ →
        SemEquiv H (conditionCNF F αT) := by
      rintro H ⟨α, hsub, heq⟩ hdisj x
      have hagree := evalCNF_eq_of_agree_on_vars H x (αT.apply x) fun w hw => by
        have hwS : w ∉ S := fun h => by
          have := Finset.mem_inter.2 ⟨h, hw⟩; rw [hdisj] at this; exact Finset.notMem_empty _ this
        dsimp only [PartialAssign.apply, αT]; rw [hta_out T w hwS]; rfl
      rw [hagree, heq (αT.apply x), evalCNF_conditionCNF, evalCNF_conditionCNF,
        PartialAssign.apply_apply_of_sub hsub]
    have hproc_ne : ∀ {H H' : CNF (staticVars n)} {τ : Term (staticVars n)},
        ValidProcess cfg.procMode H H' τ → [] ∉ H' →
        IsBackboneTerm H τ ∧ H' = conditionCNF H (assignOfTerm τ) := by
      intro H H' τ hproc hno; rw [hpm] at hproc
      rcases hproc with ⟨_, rfl, _⟩ | hbb
      · exact False.elim (hno (List.mem_singleton.2 rfl))
      · exact hbb
    have hproc_match : ∀ {H H' : CNF (staticVars n)} {τ : Term (staticVars n)},
        ValidProcess cfg.procMode H H' τ → MatchesSub H → τ = [] ∧ H' = H := by
      intro H H' τ hproc ⟨α, hsub, heq⟩
      have hebb := emptyBackbone_of_semEquiv heq.symm (hEmptyBB hsub)
      rw [hpm] at hproc; rcases hproc with ⟨hunsat, _, _⟩ | ⟨hbb, hH'⟩
      · exact False.elim (hunsat hebb.1)
      · have hτ := isBackboneTerm_nil_of_empty hebb τ hbb
        have hno : [] ∉ H := fun hmem => by
          rcases hebb.1 with ⟨x, hx⟩; have := List.all_eq_true.1 hx [] hmem; simp [evalClause] at this
        exact ⟨hτ, by rw [hH', hτ, conditionCNF_assignOfTerm_nil hno]⟩
    have hmut :
        (∀ {H : CNF (staticVars n)} {Scur : Finset (Fin (staticVars n))}
           {st st' : CompilerState (staticVars n)} {out : Nat},
           CompileRun cfg H Scur st out st' →
           Trackable H Scur → CacheSafe st → CacheSafe st' ∧ (MatchesSub H → HasTarget st')) := by
      intro H Scur st st' out hrun
      exact (@CompileRun.rec (staticVars n) cfg
        (fun H Scur st out st' _ =>
          Trackable H Scur → CacheSafe st → CacheSafe st' ∧ (MatchesSub H → HasTarget st'))
        (fun Hs st idxs st' _ => (∀ H ∈ Hs, Trackable H ∅) → CacheSafe st → CacheSafe st')
        (by -- base_false
          intro H H' Scur τ st hproc hunsat _ hcs
          refine ⟨hcs, fun hM => False.elim ?_⟩
          have ⟨_, hH'⟩ := hproc_match hproc hM; rw [hH'] at hunsat
          rcases hM with ⟨α, hsub, heq⟩; rcases (hEmptyBB hsub).1 with ⟨x, hx⟩
          have := List.all_eq_true.1 ((heq x).trans hx) [] hunsat; simp [evalClause] at this)
        (by -- base_true
          intro H Scur τ st hproc _ hcs
          have hsd := compileRun_sound (CompileRun.base_true (S := Scur) hproc) hcs.1
          have hcache_eq : (wrapBackbone st τ 1).2.cache = st.cache := by
            cases τ <;> simp [wrapBackbone]
          refine ⟨⟨hsd.2.2.1, fun K j hKj hMK => hHasTarget_mono hsd.1 (hcs.2 K j (hcache_eq ▸ hKj) hMK)⟩,
            fun hM => False.elim ?_⟩
          have ⟨_, hH'⟩ := hproc_match hproc hM; rcases hM with ⟨α, hsub, heq⟩
          have h1 := heq (fun _ => true); rw [← hH', (hsig1 hsub).2] at h1; simp [evalCNF] at h1)
        (by -- cache_hit
          intro H H' Scur τ st idx hproc hnoempty hne hhit _ hcs
          have hsd := compileRun_sound (CompileRun.cache_hit (S := Scur) hproc hnoempty hne hhit) hcs.1
          have hcache_eq : (wrapBackbone st τ idx).2.cache = st.cache := by
            cases τ <;> simp [wrapBackbone]
          refine ⟨⟨hsd.2.2.1, fun K j hKj hMK => hHasTarget_mono hsd.1 (hcs.2 K j (hcache_eq ▸ hKj) hMK)⟩,
            fun hM => ?_⟩
          have ⟨_, hH'⟩ := hproc_match hproc hM; rw [hcm] at hhit
          rcases hhit with ⟨K, hKmem, hKeq, _⟩; rcases hM with ⟨α, hsub, heq⟩
          exact hHasTarget_mono hsd.1 (hcs.2 K idx hKmem ⟨α, hsub, hKeq.trans (hH' ▸ heq)⟩))
        (by -- split_comps
          intro H H' Scur τ st stMid comps kidIdxs hproc hnoempty hne hmiss hnodup hiff hmulti hsub ihSub
            htrack hcs
          have hsd_all := compileRun_sound
            (CompileRun.split_comps (S := Scur) hproc hnoempty hne hmiss hnodup hiff hmulti hsub) hcs.1
          rcases hproc_ne hproc hnoempty with ⟨_, hH'_eq⟩
          have hvars_sub : varsCNF H' ⊆ varsCNF H :=
            hH'_eq ▸ Finset.Subset.trans (varsCNF_conditionCNF_subset _ _) Finset.sdiff_subset
          have hnot_conn : ¬ IsConnectedIn (primalGraph H') (varsCNF H') := fun hc => by
            have h1 := (connectedComps_card_le_one_iff _ _).2 hc
            have h2 : comps.toFinset = connectedComps (primalGraph H') (varsCNF H') := by ext D; simp [hiff]
            have h3 := List.toFinset_card_of_nodup hnodup; rw [h2] at h3; omega
          have hH'_elim : (S ∩ varsCNF H' = ∅) ∨ (y₀ ∉ varsCNF H') ∨ AllZPos S H' := by
            rcases htrack with ⟨δ, rfl, _, _⟩ | hS0 | hy | hpos
            · have hH'_d : H' = conditionCNF F (paCompose δ (assignOfTerm τ)) := by
                rw [hH'_eq, conditionCNF_paCompose]
              rcases h3way (paCompose δ (assignOfTerm τ)) y₀ (Finset.mem_image_of_mem _ (Finset.mem_univ k₀))
                  (hH'_d ▸ hnoempty) with h1 | h2 | h3
              · exact Or.inr (Or.inr (hH'_d ▸ h1))
              · exact Or.inr (Or.inl (hH'_d ▸ h2))
              · exact False.elim (hnot_conn (hH'_d ▸ h3))
            · left; exact Finset.subset_empty.1 (hS0 ▸ Finset.inter_subset_inter_left hvars_sub)
            · exact Or.inr (Or.inl fun h => hy (hvars_sub h))
            · exact Or.inr (Or.inr (hH'_eq ▸ hAllZPos_cond H _ hpos))
          have hcomp_track : ∀ K ∈ comps.map (cnfCompSubformula H'), Trackable K ∅ := by
            intro K hK; rcases List.mem_map.1 hK with ⟨D, hD, rfl⟩
            have hDm := (hiff D).1 hD
            have hDv : varsCNF (cnfCompSubformula H' D) ⊆ varsCNF H' := by
              rw [varsCNF_cnfCompSubformula hDm]; exact (mem_connectedComps_spec hDm).2.1
            rcases hH'_elim with hS0 | hy | hpos
            · exact Or.inr (Or.inl (Finset.subset_empty.1 (hS0 ▸ Finset.inter_subset_inter_left hDv)))
            · exact Or.inr (Or.inr (Or.inl fun h => hy (hDv h)))
            · exact Or.inr (Or.inr (Or.inr (hAllZPos_comp H' D hpos)))
          have hcsMid := ihSub hcomp_track hcs
          have hnodes_mid := finalizeNode_nodes_append stMid (.andNode kidIdxs) τ H'
          have hnew_target : MatchesSub H' → HasTarget (finalizeNode stMid (.andNode kidIdxs) τ H').2 := fun hMH' => by
            have hS0 : S ∩ varsCNF H' = ∅ := by
              rcases hH'_elim with h1 | h2 | h3
              · exact h1
              · exact False.elim (h2 (hno_y₀ hMH'))
              · exact False.elim (hno_AllZPos hMH' h3)
            have heqT := hphase2_equiv hMH' hS0
            have hmem_new : (H', (stMid.pushNode (.andNode kidIdxs)).1) ∈
                (finalizeNode stMid (.andNode kidIdxs) τ H').2.cache := by
              rw [finalizeNode_cache_eq]; exact List.mem_cons_self ..
            have hce := hsd_all.2.2.1.2.2.2.2 H' _ hmem_new
            exact ⟨_, hce.1, fun x => (hce.2.1 x).trans (heqT x)⟩
          have hcsOut : CacheSafe (finalizeNode stMid (.andNode kidIdxs) τ H').2 := by
            refine ⟨hsd_all.2.2.1, fun K j hKj hMK => ?_⟩
            rw [finalizeNode_cache_eq, List.mem_cons] at hKj
            rcases hKj with hhead | htail
            · cases hhead; exact hnew_target hMK
            · exact hHasTarget_mono hnodes_mid (hcsMid.2 K j htail hMK)
          exact ⟨hcsOut, fun hMH => hnew_target ((hproc_match hproc hMH).2 ▸ hMH)⟩)
        (by -- branch_dec
          intro H H' Scur S_eff τ st stHi stLo x hiIdx loIdx
            hproc hnoempty hne hmiss hconn hcut hx hhi hlo ihHi ihLo htrack hcs
          have hsd_hi := compileRun_sound hhi hcs.1
          have hsd_lo := compileRun_sound hlo hsd_hi.2.2.1
          have hsd_all := compileRun_sound
            (CompileRun.branch_dec hproc hnoempty hne hmiss hconn hcut hx hhi hlo) hcs.1
          rcases hproc_ne hproc hnoempty with ⟨_, hH'_eq⟩
          have hvars_H' : varsCNF H' ⊆ varsCNF H \ varsTerm τ := by
            rw [hH'_eq, ← dom_assignOfTerm τ]; exact varsCNF_conditionCNF_subset H (assignOfTerm τ)
          have htrack_child : ∀ b : Bool,
              Trackable (conditionCNF H' (PartialAssign.single x b)) (S_eff.erase x) := fun b => by
            have hvb : varsCNF (conditionCNF H' (PartialAssign.single x b)) ⊆ varsCNF H' \ {x} := by
              simpa [PartialAssign.dom_single] using varsCNF_conditionCNF_subset H' (PartialAssign.single x b)
            rcases htrack with ⟨δ, rfl, hScurS, hSH⟩ | hS0 | hy | hpos
            · rcases hcut with ⟨_, hSeff_eq⟩ | ⟨hSeff0, _⟩
              · left; refine ⟨paCompose (paCompose δ (assignOfTerm τ)) (PartialAssign.single x b), ?_, ?_, ?_⟩
                · rw [hH'_eq, conditionCNF_paCompose, conditionCNF_paCompose]
                  congr 1; funext w; dsimp only [paCompose]; cases δ w <;> rfl
                · rw [hSeff_eq]; intro w hw
                  exact hScurS (Finset.mem_sdiff.1 (Finset.mem_inter.1 (Finset.mem_of_mem_erase hw)).1).1
                · intro w hw; rcases Finset.mem_inter.1 hw with ⟨hwS, hwb⟩
                  rcases Finset.mem_sdiff.1 (hvb hwb) with ⟨hwH', hne_x⟩
                  rcases Finset.mem_sdiff.1 (hvars_H' hwH') with ⟨hwH, hwτ⟩
                  exact Finset.mem_erase.2 ⟨by simpa using hne_x,
                    hSeff_eq ▸ Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hSH (Finset.mem_inter.2 ⟨hwS, hwH⟩), hwτ⟩, hwH'⟩⟩
              · right; left; apply Finset.eq_empty_iff_forall_notMem.2; intro w hw
                rcases Finset.mem_inter.1 hw with ⟨hwS, hwb⟩
                rcases Finset.mem_sdiff.1 (hvars_H' (Finset.mem_sdiff.1 (hvb hwb)).1) with ⟨hwH, hwτ⟩
                have hm : w ∈ (Scur \ varsTerm τ) ∩ varsCNF H' :=
                  Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hSH (Finset.mem_inter.2 ⟨hwS, hwH⟩), hwτ⟩,
                    (Finset.mem_sdiff.1 (hvb hwb)).1⟩
                rw [hSeff0] at hm; exact Finset.notMem_empty _ hm
            · right; left; apply Finset.eq_empty_iff_forall_notMem.2; intro w hw
              rcases Finset.mem_inter.1 hw with ⟨hwS, hwb⟩
              have hm := Finset.mem_inter.2 ⟨hwS, (Finset.mem_sdiff.1 (hvars_H' (Finset.mem_sdiff.1 (hvb hwb)).1)).1⟩
              rw [hS0] at hm; exact Finset.notMem_empty _ hm
            · right; right; left; intro h
              exact hy (Finset.mem_sdiff.1 (hvars_H' (Finset.mem_sdiff.1 (hvb h)).1)).1
            · exact Or.inr (Or.inr (Or.inr (hAllZPos_cond _ _ (hH'_eq ▸ hAllZPos_cond H _ hpos))))
          have hhi_res := ihHi (htrack_child true) hcs
          have hlo_res := ihLo (htrack_child false) hhi_res.1
          have hnodes_lo := finalizeNode_nodes_append stLo (.dec x loIdx hiIdx) τ H'
          have hnew_target : MatchesSub H' → HasTarget (finalizeNode stLo (.dec x loIdx hiIdx) τ H').2 := fun hMH' => by
            by_cases hS0 : S ∩ varsCNF H' = ∅
            · have heqT := hphase2_equiv hMH' hS0
              have hmem_new : (H', (stLo.pushNode (.dec x loIdx hiIdx)).1) ∈
                  (finalizeNode stLo (.dec x loIdx hiIdx) τ H').2.cache := by
                rw [finalizeNode_cache_eq]; exact List.mem_cons_self ..
              have hce := hsd_all.2.2.1.2.2.2.2 H' _ hmem_new
              exact ⟨_, hce.1, fun y => (hce.2.1 y).trans (heqT y)⟩
            · rcases Finset.nonempty_iff_ne_empty.2 hS0 with ⟨w₀, hw₀⟩
              rcases Finset.mem_inter.1 hw₀ with ⟨hw₀S, hw₀H'⟩
              have hSeff_sub_S : S_eff ⊆ S := by
                rcases htrack with ⟨_, _, hScurS, hSH⟩ | hS0' | hy | hpos
                · rcases hcut with ⟨_, hSeff_eq⟩ | ⟨hSeff0, _⟩
                  · rw [hSeff_eq]; intro w hw
                    exact hScurS (Finset.mem_sdiff.1 (Finset.mem_inter.1 hw).1).1
                  · exfalso; rcases Finset.mem_sdiff.1 (hvars_H' hw₀H') with ⟨hw₀H, hw₀τ⟩
                    have hm : w₀ ∈ (Scur \ varsTerm τ) ∩ varsCNF H' :=
                      Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨hSH (Finset.mem_inter.2 ⟨hw₀S, hw₀H⟩), hw₀τ⟩, hw₀H'⟩
                    rw [hSeff0] at hm; exact Finset.notMem_empty _ hm
                · exfalso; have hm := Finset.mem_inter.2 ⟨hw₀S, (Finset.mem_sdiff.1 (hvars_H' hw₀H')).1⟩
                  rw [hS0'] at hm; exact Finset.notMem_empty _ hm
                · exact False.elim (hy (Finset.mem_sdiff.1 (hvars_H' (hno_y₀ hMH'))).1)
                · exact False.elim (hno_AllZPos hMH' (hH'_eq ▸ hAllZPos_cond H _ hpos))
              have hx_some : ∃ b : Bool, αT x = some b := by
                have := (PartialAssign.mem_dom αT x).1 ((hta_dom T).symm ▸ hSeff_sub_S hx)
                cases hb : αT x with | none => simp [hb] at this | some b => exact ⟨b, rfl⟩
              rcases hx_some with ⟨b, hb⟩; rcases hMH' with ⟨α, hsub, heq⟩
              let α' := α.extend x b
              have hsub' : α'.SubAssign αT := fun w bw h => by
                dsimp only [α', PartialAssign.extend] at h; split_ifs at h with hwx
                · cases h; exact hwx ▸ hb
                · exact hsub w bw h
              have hmatch_b : MatchesSub (conditionCNF H' (PartialAssign.single x b)) := by
                refine ⟨α', hsub', fun y => ?_⟩
                rw [evalCNF_conditionCNF, heq, evalCNF_conditionCNF, evalCNF_conditionCNF]
                congr 1; funext w
                simp only [PartialAssign.apply, PartialAssign.single, α', PartialAssign.extend]
                by_cases hwx : w = x
                · subst hwx; simp only [↓reduceIte]
                  cases hαx : α w with
                  | none => rfl
                  | some b' => have h1 := hsub w b' hαx; rw [hb] at h1; cases h1; rfl
                · simp [hwx]
              cases b with
              | true => exact hHasTarget_mono hnodes_lo (hHasTarget_mono hsd_lo.1 (hhi_res.2 hmatch_b))
              | false => exact hHasTarget_mono hnodes_lo (hlo_res.2 hmatch_b)
          have hcsOut : CacheSafe (finalizeNode stLo (.dec x loIdx hiIdx) τ H').2 := by
            refine ⟨hsd_all.2.2.1, fun K j hKj hMK => ?_⟩
            rw [finalizeNode_cache_eq, List.mem_cons] at hKj
            rcases hKj with hhead | htail
            · cases hhead; exact hnew_target hMK
            · exact hHasTarget_mono hnodes_lo (hlo_res.1.2 K j htail hMK)
          exact ⟨hcsOut, fun hMH => hnew_target ((hproc_match hproc hMH).2 ▸ hMH)⟩)
        (by intro st _ hcs; exact hcs)
        (by intro K Ks st st1 st2 idx idxs _ _ ihH ihT htr hcs
            exact ihT (fun M hM => htr M (List.mem_cons_of_mem _ hM))
              (ihH (htr K (List.mem_cons_self ..)) hcs).1)
        H Scur st out st' hrun)
    have hcs0 : CacheSafe (CompilerState.init (staticVars n)) :=
      ⟨stateSound_init _, fun _ _ h => by simp [CompilerState.init] at h⟩
    have htrack_root : ∀ b : Bool,
        Trackable (conditionCNF F (PartialAssign.single xRoot b)) (S.erase xRoot) := fun b =>
      Or.inl ⟨PartialAssign.single xRoot b, rfl, Finset.erase_subset _ _, fun w hw => by
        rcases Finset.mem_inter.1 hw with ⟨hwS, hwb⟩
        have hsub := varsCNF_conditionCNF_subset F (PartialAssign.single xRoot b) hwb
        simp only [PartialAssign.dom_single, Finset.mem_sdiff, Finset.mem_singleton] at hsub
        exact Finset.mem_erase.2 ⟨hsub.2, hwS⟩⟩
    have hhi_res := hmut hhi (htrack_root true) hcs0
    have hlo_res := hmut hlo (htrack_root false) hhi_res.1
    have hsd_hi := compileRun_sound hhi hcs0.1
    have hsd_lo := compileRun_sound hlo hsd_hi.2.2.1
    have hx_some : ∃ b : Bool, αT xRoot = some b := by
      have := (PartialAssign.mem_dom αT xRoot).1 ((hta_dom T).symm ▸ hxRoot)
      cases hb : αT xRoot with | none => simp [hb] at this | some b => exact ⟨b, rfl⟩
    rcases hx_some with ⟨b, hb⟩
    have hmatch_b : MatchesSub (conditionCNF F (PartialAssign.single xRoot b)) := by
      refine ⟨PartialAssign.single xRoot b, fun w bw h => ?_, SemEquiv.refl _⟩
      simp only [PartialAssign.single] at h; split_ifs at h with hwx
      cases h; exact hwx ▸ hb
    have hHasLo : HasTarget stLo := by
      cases b with
      | true => exact hHasTarget_mono hsd_lo.1 (hhi_res.2 hmatch_b)
      | false => exact hlo_res.2 hmatch_b
    rcases hHasLo with ⟨w, hw, hval⟩; rcases hCnodes with ⟨extra, hCeq⟩
    exact ⟨w, by rw [hCeq, List.length_append]; omega, fun x => by
      rw [hCeq, decEvalAt_append _ _ _ hw]; exact hval x⟩
  let U := (goodBlocks n S).powerset.erase ∅
  let nodeOf : Finset (Fin n) → Nat := fun T =>
    if h : T ∈ U then Classical.choose (htarget_exists T h) else 0
  have hmaps : Set.MapsTo nodeOf (U : Set (Finset (Fin n))) (Finset.range C.nodes.length : Set Nat) := by
    intro T hT; rw [Finset.mem_coe] at hT; simp only [Finset.mem_coe, Finset.mem_range]
    dsimp only [nodeOf]; split_ifs
    exact (Classical.choose_spec (htarget_exists T hT)).1
  have hinj : Set.InjOn nodeOf (U : Set (Finset (Fin n))) := by
    intro T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe] at hT₁ hT₂
    have hspec1 := (Classical.choose_spec (htarget_exists T₁ hT₁)).2
    have hspec2 := (Classical.choose_spec (htarget_exists T₂ hT₂)).2
    dsimp only [nodeOf] at heq; split_ifs at heq
    have hsem : ∀ x, evalCNF (conditionCNF F (targetAssign n S T₁)) x =
        evalCNF (conditionCNF F (targetAssign n S T₂)) x := fun x => by rw [← hspec1 x, heq, hspec2 x]
    have hdiff : ∀ {A B : Finset (Fin n)}, A ∈ U → B ∈ U →
        (∀ x, evalCNF (conditionCNF F (targetAssign n S A)) x =
          evalCNF (conditionCNF F (targetAssign n S B)) x) → A ⊆ B := by
      intro A B hA _ hAB i hiA; by_contra hiB
      have hiI : i ∈ goodBlocks n S := Finset.mem_powerset.1 (Finset.mem_of_mem_erase hA) hiA
      rcases (Finset.mem_filter.1 hiI).2 with ⟨j, hyS, hzS⟩
      let k := gridVert n n i j; let y := sYVar n k; let z := sZVar n k
      let xF : Fin (staticVars n) → Bool := fun w => if w = y then false else if w = z then false else true
      have hy_ne_z : y ≠ z := fun h => by
        have hv := congrArg Fin.val h; simp [y, z, sYVar, sZVar] at hv; have := k.isLt; omega
      have hA_false : evalCNF (conditionCNF F (targetAssign n S A)) xF = false := by
        rw [evalCNF_conditionCNF, Bool.eq_false_iff]; intro ht
        rcases (evalCNF_rnCNF n _).1 ((hF_eval _).1 ht).2 with ⟨hsm, _⟩
        have hxi : (targetAssign n S A).apply xF (sXVar n i) = true := by
          simp [PartialAssign.apply, hta_X A i, hiA]
        rcases hsm i j hxi with hy | hz
        · simp [PartialAssign.apply, hta_out A y hyS, xF, y, k] at hy
        · simp [PartialAssign.apply, hta_out A z hzS, xF, z, k, hy_ne_z.symm] at hz
      have hB_true : evalCNF (conditionCNF F (targetAssign n S B)) xF = true := by
        rw [evalCNF_conditionCNF, hF_eval]; refine ⟨fun _ => evalCNF_lnCNF_of_allUV fun u hu => ?_, ?_⟩
        · have hge : n + 2 * (n * n) ≤ u.val := (Finset.mem_union.1 hu).elim
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sUVar])
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sVVar]; omega)
          have h1 : u ≠ y := fun h => by rw [h] at hge; simp [y, sYVar] at hge; have := k.isLt; omega
          have h2 : u ≠ z := fun h => by rw [h] at hge; simp [z, sZVar] at hge; have := k.isLt; omega
          exact hsub_nonX_true B (fun _ _ h => h) xF u (by omega) (by simp [xF, h1, h2])
        · rw [evalCNF_rnCNF]; refine ⟨fun i' j' hxi' => ?_,
            ⟨k, by simp [PartialAssign.apply, hta_out B z hzS, xF, z, hy_ne_z.symm]⟩⟩
          by_cases heqij : gridVert n n i' j' = k
          · exfalso; have hn1 : 0 < n := by omega
            have hi' : i' = i := by simpa [k, gridRow_gridVert hn1] using congrArg (gridRow hn1) heqij
            subst hi'; simp [PartialAssign.apply, hta_X B i', hiB] at hxi'
          · left; have h1 : sYVar n (gridVert n n i' j') ≠ y := fun h => heqij (sYVar_inj n h)
            have h2 : sYVar n (gridVert n n i' j') ≠ z := fun h => by
              have hv := congrArg Fin.val h; simp [z, sYVar, sZVar] at hv; have := (gridVert n n i' j').isLt; omega
            exact hsub_nonX_true B (fun _ _ h => h) xF _ (by simp [sYVar]) (by simp [xF, h1, h2])
      have hcontra := hAB xF; rw [hA_false, hB_true] at hcontra; cases hcontra
    exact Finset.Subset.antisymm (hdiff hT₁ hT₂ hsem) (hdiff hT₂ hT₁ fun x => (hsem x).symm)
  have hcard_le := Finset.card_le_card_of_injOn nodeOf hmaps hinj
  rw [Finset.card_range] at hcard_le
  have hUcard : U.card = 2 ^ (goodBlocks n S).card - 1 := by
    dsimp only [U]; rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
  unfold DecisionDNNF.size; omega

/-- Lemma 23 (Colnet 2024, Section 6): for any root cutset `S` of `rnCNF n` containing `X` with
`2 ≤ |Z \ S|`, every `CompileRun` with `[smc, bb]` that branches on `S` at the root produces a
`DecisionDNNF` circuit of size at least `2 ^ |goodBlocks n S| - 1`. -/
theorem lemma23_rnCNF_dynamic_lb {n : Nat} (hn : 2 ≤ n)
    {cfg : CompileConfig (staticVars n)} (hcm : cfg.cacheMode = .semantic)
    (hpm : cfg.procMode = .backbone)
    {S : Finset (Fin (staticVars n))} (hXsub : sXVars n ⊆ S) (hZ2 : 2 ≤ (sZVars n \ S).card)
    {xRoot : Fin (staticVars n)} (hxRoot : xRoot ∈ S)
    {stHi stLo : CompilerState (staticVars n)} {hiIdx loIdx : Nat}
    (hhi : CompileRun cfg (conditionCNF (rnCNF n) (PartialAssign.single xRoot true))
      (S.erase xRoot) (CompilerState.init (staticVars n)) hiIdx stHi)
    (hlo : CompileRun cfg (conditionCNF (rnCNF n) (PartialAssign.single xRoot false))
      (S.erase xRoot) stHi loIdx stLo)
    {C : DecisionDNNF (staticVars n)}
    (hCnodes : ∃ extra, C.nodes = stLo.nodes ++ extra) :
    2 ^ (goodBlocks n S).card - 1 ≤ C.size :=
  staticBase_rootCutset_exp_lb hn false hcm hpm hXsub hZ2 hxRoot hhi hlo hCnodes

/-- Lemma 25 (Colnet 2024, Section 6, with repairs `[Colnet24-E6, E7, E8]`): for every
`n ≥ staticDynThreshold epsNum epsDen`, EVERY execution of `Compile_{d, ε}[smc, bb]` on
`hardStaticCNF n` (`L_n ∧ R_n`) outputs a `DecisionDNNF` circuit of size at least
`2 ^ (n - ⌊ε⌋) - 1` (and at least `2 ^ (n / 2) - 1 ≥ 2 ^ 16 - 1`). -/
theorem lemma25_LnRn_dynamic_smc_bb_lb {n epsNum epsDen : Nat} (heps : 0 < epsDen)
    (hn : staticDynThreshold epsNum epsDen ≤ n) {C : DecisionDNNF (staticVars n)}
    (hout : CompileOutput (cfgDynamicSMCBB (staticVars n) epsNum epsDen) (hardStaticCNF n) C) :
    2 ^ (n - epsNum / epsDen) - 1 ≤ C.size ∧ 2 ^ (n / 2) - 1 ≤ C.size := by
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  rcases hout with ⟨stOut, hrun, hCnodes⟩
  have hspec := hardStaticCNF_primalGraph_spec hn2
  have hF_false_alltrue : evalCNF (hardStaticCNF n) (fun _ => true) = false := by
    rw [Bool.eq_false_iff]; intro ht
    rw [hardStaticCNF, evalCNF_append_eq, Bool.and_eq_true, evalCNF_rnCNF] at ht
    rcases ht.2.2 with ⟨_, hk⟩; cases hk
  have hF_emptyBB : EmptyBackbone (hardStaticCNF n) := by
    have hbb0 := @staticBase_cond_emptyBB n true (PartialAssign.empty (staticVars n)) ⟨0, by omega⟩
      (sZVar n ⟨0, by nlinarith⟩) (sZVar n ⟨1, by nlinarith⟩)
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun h => by have := congrArg Fin.val h; simp [sZVar] at this)
      rfl rfl (fun _ _ _ h => by cases h) (fun _ h => by cases h)
    exact emptyBackbone_of_semEquiv (fun x => by rw [evalCNF_conditionCNF]; rfl) hbb0
  have hF_sat : IsSat (hardStaticCNF n) := hF_emptyBB.1
  have hF_conn : IsConnectedIn (primalGraph (hardStaticCNF n)) (varsCNF (hardStaticCNF n)) := by
    rw [hspec.1]
    have hto0 : ∀ w : Fin (staticVars n),
        ReachIn (primalGraph (hardStaticCNF n)) Finset.univ w (sXVar n ⟨0, by omega⟩) := by
      intro w
      have h0u : (primalGraph (hardStaticCNF n)).adj (sUVar n ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩)
          (sXVar n ⟨0, by omega⟩) = true := by
        rw [(primalGraph _).symm]; exact (hspec.2.2.1 ⟨0, by omega⟩ _).1
      rcases (staticVars_partition n).2.2.2.2.2 w with hX | hY | hZ | hU | hV
      · rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩
        exact ReachIn.step (Finset.mem_univ _) (hspec.2.2.1 i ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩).1
          (ReachIn.step (Finset.mem_univ _) h0u (ReachIn.refl (Finset.mem_univ _)))
      · rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
        have hn1 : 0 < n := by omega
        let i := gridRow hn1 k; let j := gridCol hn1 k
        have hc : [(sXVar n i, false), (sYVar n k, true), (sZVar n k, true)] ∈ hardStaticCNF n :=
          List.mem_append_right _ (List.mem_append_left _ (by
            simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨i, j, by rw [gridVert_gridRow_gridCol hn1 k]⟩))
        have hyx : (primalGraph (hardStaticCNF n)).adj (sYVar n k) (sXVar n i) = true :=
          (primalGraph_adj_iff _ _ _).2 ⟨fun h => by
            have hv := congrArg Fin.val h; simp [sYVar, sXVar] at hv; have := i.isLt; omega,
            _, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩
        exact ReachIn.step (Finset.mem_univ _) hyx
          (ReachIn.step (Finset.mem_univ _) (hspec.2.2.1 i ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩).1
            (ReachIn.step (Finset.mem_univ _) h0u (ReachIn.refl (Finset.mem_univ _))))
      · rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
        have hn1 : 0 < n := by omega
        let i := gridRow hn1 k; let j := gridCol hn1 k
        have hc : [(sXVar n i, false), (sYVar n k, true), (sZVar n k, true)] ∈ hardStaticCNF n :=
          List.mem_append_right _ (List.mem_append_left _ (by
            simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
            exact ⟨i, j, by rw [gridVert_gridRow_gridCol hn1 k]⟩))
        have hzx : (primalGraph (hardStaticCNF n)).adj (sZVar n k) (sXVar n i) = true :=
          (primalGraph_adj_iff _ _ _).2 ⟨fun h => by
            have hv := congrArg Fin.val h; simp [sZVar, sXVar] at hv; have := i.isLt; omega,
            _, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩
        exact ReachIn.step (Finset.mem_univ _) hzx
          (ReachIn.step (Finset.mem_univ _) (hspec.2.2.1 i ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩).1
            (ReachIn.step (Finset.mem_univ _) h0u (ReachIn.refl (Finset.mem_univ _))))
      · rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩
        exact ReachIn.step (Finset.mem_univ _) (by rw [(primalGraph _).symm]; exact (hspec.2.2.1 ⟨0, by omega⟩ a).1)
          (ReachIn.refl (Finset.mem_univ _))
      · rcases Finset.mem_image.1 hV with ⟨a, _, rfl⟩
        exact ReachIn.step (Finset.mem_univ _) (by rw [(primalGraph _).symm]; exact (hspec.2.2.1 ⟨0, by omega⟩ a).2)
          (ReachIn.refl (Finset.mem_univ _))
    intro u _ v _; exact (hto0 u).trans (hto0 v).symm
  have hproc_root : ∀ {F' : CNF (staticVars n)} {τ : Term (staticVars n)},
      ValidProcess .backbone (hardStaticCNF n) F' τ → τ = [] ∧ F' = hardStaticCNF n := by
    intro F' τ hproc; rcases hproc with ⟨hunsat, _, _⟩ | ⟨hbb, hF'⟩
    · exact False.elim (hunsat hF_sat)
    · have hτ := isBackboneTerm_nil_of_empty hF_emptyBB τ hbb
      have hno : [] ∉ hardStaticCNF n := fun hmem => by
        rcases hF_sat with ⟨x, hx⟩; have := List.all_eq_true.1 hx [] hmem; simp [evalClause] at this
      exact ⟨hτ, by rw [hF', hτ, conditionCNF_assignOfTerm_nil hno]⟩
  generalize hF0 : hardStaticCNF n = F0 at hrun
  generalize hS0 : (∅ : Finset (Fin (staticVars n))) = S0 at hrun
  generalize hst0 : CompilerState.init (staticVars n) = st0 at hrun
  generalize hrt : C.root = rt at hrun
  cases hrun with
  | base_false hproc hunsat =>
    subst hF0; have ⟨_, hF'⟩ := hproc_root hproc; rw [hF'] at hunsat
    rcases hF_sat with ⟨x, hx⟩; have := List.all_eq_true.1 hx [] hunsat; simp [evalClause] at this
  | base_true hproc =>
    subst hF0; have ⟨_, hF'⟩ := hproc_root hproc; rw [← hF'] at hF_false_alltrue; simp [evalCNF] at hF_false_alltrue
  | cache_hit _ _ _ hhit =>
    subst hst0; rcases hhit with ⟨_, hmem, _, _⟩; simp [CompilerState.init] at hmem
  | @split_comps _ _ _ _ _ _ comps _ hproc _ _ _ hnodup hiff hmulti _ =>
    subst hF0; have ⟨_, hF'⟩ := hproc_root hproc; rw [hF'] at hiff
    have h1 := (connectedComps_card_le_one_iff _ _).2 hF_conn
    have h2 : comps.toFinset = connectedComps (primalGraph (hardStaticCNF n)) (varsCNF (hardStaticCNF n)) := by
      ext D; simp [hiff]
    have h3 := List.toFinset_card_of_nodup hnodup; rw [h2] at h3; omega
  | @branch_dec _ F' _ S_eff τ _ stHi stLo xRoot hiIdx loIdx
      hproc _ _ _ _ hcut hxRoot hhi hlo =>
    subst hF0; subst hS0; subst hst0
    have ⟨hτ, hF'⟩ := hproc_root hproc; subst hτ; subst hF'
    have hvc : ValidCutset (.dynamic 2 3 epsNum epsDen) (hardStaticCNF n) S_eff := by
      rcases hcut with ⟨hne, _⟩ | ⟨_, hvc⟩
      · simp at hne
      · exact hvc
    have ⟨hXsub, _, hbad, _, hIhalf, hZ2⟩ := lemma24_sep_contains_X heps hn hvc
    have hnodes : ∃ extra, C.nodes = stLo.nodes ++ extra := by
      rw [hCnodes]; unfold finalizeNode wrapBackbone CompilerState.addCache CompilerState.pushNode
      exact ⟨[.dec xRoot loIdx hiIdx], by simp⟩
    have hlb := staticBase_rootCutset_exp_lb hn2 true rfl rfl hXsub hZ2 hxRoot hhi hlo hnodes
    have hI_ge_sub : n - epsNum / epsDen ≤ (goodBlocks n S_eff).card := by
      have hdiv : n - (goodBlocks n S_eff).card ≤ epsNum / epsDen :=
        (Nat.le_div_iff_mul_le heps).2 (by rw [Nat.mul_comm]; exact hbad)
      omega
    exact ⟨le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hI_ge_sub) 1) hlb,
           le_trans (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hIhalf) 1) hlb⟩


end PNP.Colnet24StaticFormulaAndDynamicLBCore

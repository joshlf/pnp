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
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Colnet24TopDownDecisionDNNFCore

/-!
# Colnet (SAT 2024) Theorem 8: Dynamic Beats Static Top-Down Compilation

This module formalizes Section 5 of Alexis de Colnet, *"On the Relative Efficiency of Dynamic and
Static Top-Down Compilation to Decision-DNNF"* (*LIPIcs* Vol. 305, SAT 2024, pp. 11:1–11:21,
`https://doi.org/10.4230/LIPIcs.SAT.2024.11`), proving **`Theorem 8`**: an explicit infinite family
`F_n(X, X', Z) = SelectSpine_n(X, Z) ∧ SelectSpine_n(X', Z)` on which bare `Compile_d` builds
polynomial-size `DecisionDNNF` circuits while every `Compile_s[smc, bb](F_n, T)` run using any
tree decomposition `T` of width `≤ ρ · tw(G_{F_n})` requires size `2^{\Omega(\sqrt{n})}`.

## Main Results

1. **Constructive Execution Existence:** `compileRun_exists_of_oracle` and `compileOutput_dynamic_exists`.
2. **Self-Contained Pure-`ℕ` Grid Edge-Isoperimetry, `Lemma 9`, and Treewidth (`[Colnet24-E1,E5]`):**
   - `rect_grid_edge_isoperimetry`: for `1 ≤ n ≤ m` and `2 * |S| ≤ n * m`, either `n ≤ |∂(S)|` or
     `4 * |S| ≤ |∂(S)|^2` (elementary row/column partition, zero external black boxes, zero reals).
   - `lemma9_grid_balanced_sep` & `lemma9_grid_three_fourths_sep`: `(q - p) * n ≤ 4 * q * |S|`
     (repairing the paper's `o(\sqrt{n})` typo to the sharp `\Omega(n)` bound).
   - `grid_treeDecomp_width_lb` (`n ≤ 4 * TD.width`) and `gridPathDecomp` (`width ≤ n + 1`).
3. **Spine Subgraphs, `Lemma 12`, and `η`-Geometry:**
   - `lemma12_exists_good_spine`, `spine_eta_spec`, `spineGraph_one_vert_half_sep`, and the
     `dist < 2` negative control `nc_spine_dist_lt_two_eta_collision`.
4. **Totalized `SelectSpine_n`, `Lemma 13`, `Lemma 14`, `Claims 16–21`, `Lemma 15`, and `Theorem 8`:**
   - Totalized `spineAt` (`[Colnet24-E2]`) with negative control `nc_selectSpine_unmapped_code`.
   - `lemma13_compileD_poly_size`: unique `2/3`-balanced separator `Z` plus exact cubic tree
     recurrence `3 * m^3` giving universal `n^{O(1)}` size for bare `Compile_d(F_n)`.
   - `lemma14_exists_balanced_path`, `lemma15_organized_exp_lb`, and `colnet24_theorem8_dynamic_beats_static`.
-/

set_option autoImplicit false

namespace PNP.Colnet24DynamicBeatsStaticTheorem

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Colnet24TopDownDecisionDNNFCore

/-! ## Section 1: Constructive Execution Existence for Algorithm 1 -/

/-- Helper: a non-empty CNF without the empty clause has a non-empty variable set. -/
theorem varsCNF_nonempty_of_ne_nil {n : Nat} {F : CNF n} (hno : [] ∉ F) (hne : F ≠ []) : (varsCNF F).Nonempty := by
  cases F with
  | nil => exact False.elim (hne rfl)
  | cons c _ => cases c with
    | nil => exact False.elim (hno (List.mem_cons_self ..))
    | cons l _ => exact ⟨l.1, (mem_varsCNF _ _).2
        ⟨l :: _, List.mem_cons_self .., (mem_varsClause _ _).2 ⟨l.2, List.mem_cons_self ..⟩⟩⟩

/- Helper: if `connectedComps G U` has cardinality `≥ 2`, every component is strictly smaller than `U`. -/
private theorem card_lt_of_two_comps {N : Nat} {G : UFiniteGraph N} {U C : Finset (Fin N)}
    (hmulti : 2 ≤ (connectedComps G U).card) (hCm : C ∈ connectedComps G U) : C.card < U.card := by
  have ⟨C', hC'm, hne'⟩ : ∃ C' ∈ connectedComps G U, C' ≠ C := by
    by_contra hno; push Not at hno
    have := Finset.card_le_one.2 fun A hA B hB => (hno A hA).trans (hno B hB).symm; omega
  have hdisj : Disjoint C C' := connectedComps_pairwiseDisjoint G U hCm hC'm hne'.symm
  have hle := Finset.card_le_card
    (Finset.union_subset (mem_connectedComps_spec hCm).2.1 (mem_connectedComps_spec hC'm).2.1)
  rw [Finset.card_union_of_disjoint hdisj] at hle
  have := Finset.card_pos.2 (mem_connectedComps_spec hCm).1
  have := Finset.card_pos.2 (mem_connectedComps_spec hC'm).1; omega

/-- Constructive existence of a `CompileRun` trace for any `procMode = .none` configuration whose
cutset policy admits a valid cutset on every non-empty connected CNF formula. -/
theorem compileRun_exists_of_oracle {n : Nat} (cfg : CompileConfig n) (hpm : cfg.procMode = .none) (P : CNF n → Prop)
    (hP_comp : ∀ F C, P F → C ∈ connectedComps (primalGraph F) (varsCNF F) →
      P (cnfCompSubformula F C)) (hP_cond : ∀ F x b, P F → P (conditionCNF F (PartialAssign.single x b)))
    (horacle : ∀ F, P F → [] ∉ F → F ≠ [] → IsConnectedIn (primalGraph F) (varsCNF F) →
      ∃ S_eff, ValidCutset cfg.policy F S_eff ∧ S_eff.Nonempty ∧ S_eff ⊆ varsCNF F) :
    ∀ (F : CNF n) (S : Finset (Fin n)) (st : CompilerState n),
      P F → ∃ out stOut, CompileRun cfg F S st out stOut := by
  classical
  suffices ∀ (k : Nat) (F : CNF n) (S : Finset (Fin n)) (st : CompilerState n),
      (varsCNF F).card = k → P F → ∃ out stOut, CompileRun cfg F S st out stOut from
    fun F S st hPF => this (varsCNF F).card F S st rfl hPF
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro F S st hcard hPF; have hproc : ValidProcess cfg.procMode F F [] := by rw [hpm]; exact ⟨rfl, rfl⟩
    by_cases hemp : [] ∈ F
    · exact ⟨0, st, CompileRun.base_false hproc hemp⟩
    · by_cases hnil : F = []
      · subst hnil; exact ⟨_, _, CompileRun.base_true hproc⟩
      · by_cases hhit : ∃ idx, CacheHit cfg.cacheMode st.cache F idx
        · rcases hhit with ⟨idx, hidx⟩; exact ⟨_, _, CompileRun.cache_hit hproc hemp hnil hidx⟩
        · push Not at hhit; by_cases hmulti : 2 ≤ (connectedComps (primalGraph F) (varsCNF F)).card
          · let comps := (connectedComps (primalGraph F) (varsCNF F)).toList
            have hiff : ∀ C, C ∈ comps ↔ C ∈ connectedComps (primalGraph F) (varsCNF F) := fun _ => Finset.mem_toList
            have hlist : ∀ (L : List (Finset (Fin n))) (st0 : CompilerState n), (∀ C ∈ L, C ∈ comps) →
                ∃ idxs stOut, CompileRunList cfg (L.map (cnfCompSubformula F)) st0 idxs stOut := by
              intro L; induction L with
              | nil => intro st0 _; exact ⟨[], st0, CompileRunList.nil st0⟩
              | cons C rest ihL =>
                intro st0 hL; have hCm := (hiff C).1 (hL C (List.mem_cons_self ..))
                rcases ih C.card (hcard ▸ card_lt_of_two_comps hmulti hCm) (cnfCompSubformula F C) ∅ st0
                  (by rw [varsCNF_cnfCompSubformula hCm]) (hP_comp F C hPF hCm) with ⟨idx, st1, hrunC⟩
                rcases ihL st1 (fun D hD => hL D (List.mem_cons_of_mem _ hD)) with ⟨idxs, st2, hrunR⟩
                exact ⟨idx :: idxs, st2, CompileRunList.cons hrunC hrunR⟩
            rcases hlist comps st (fun _ h => h) with ⟨kidIdxs, stMid, hsub⟩
            exact ⟨_, _, CompileRun.split_comps hproc hemp hnil hhit (Finset.nodup_toList _) hiff
              (by simpa [comps] using hmulti) hsub⟩
          · have hconn := (connectedComps_card_le_one_iff (primalGraph F) (varsCNF F)).1 (by omega)
            have hcut_ex : ∃ S_eff, (((S \ varsTerm ([] : Term n)) ∩ varsCNF F).Nonempty ∧
                S_eff = (S \ varsTerm ([] : Term n)) ∩ varsCNF F ∨
                (S \ varsTerm ([] : Term n)) ∩ varsCNF F = ∅ ∧ ValidCutset cfg.policy F S_eff) ∧
                S_eff.Nonempty ∧ S_eff ⊆ varsCNF F := by
              by_cases hSne : (S ∩ varsCNF F).Nonempty
              · exact ⟨S ∩ varsCNF F, Or.inl ⟨by simpa [varsTerm] using hSne, by simp [varsTerm]⟩,
                  hSne, Finset.inter_subset_right⟩
              · rw [Finset.not_nonempty_iff_eq_empty] at hSne
                rcases horacle F hPF hemp hnil hconn with ⟨S_eff, hvc, hneS, hsubS⟩
                exact ⟨S_eff, Or.inr ⟨by simpa [varsTerm] using hSne, hvc⟩, hneS, hsubS⟩
            rcases hcut_ex with ⟨S_eff, hcut, ⟨x, hx⟩, hsubS⟩; have hxF : x ∈ varsCNF F := hsubS hx
            have hlt_cond : ∀ b : Bool, (varsCNF (conditionCNF F (PartialAssign.single x b))).card < k := fun b => by
              have hle := Finset.card_le_card (by
                simpa [PartialAssign.dom_single, Finset.sdiff_singleton_eq_erase] using
                  varsCNF_conditionCNF_subset F (PartialAssign.single x b))
              rw [Finset.card_erase_of_mem hxF] at hle; have := Finset.card_pos.2 ⟨x, hxF⟩; omega
            rcases ih _ (hlt_cond true) _ (S_eff.erase x) st rfl (hP_cond F x true hPF) with ⟨hiIdx, stHi, hhi⟩
            rcases ih _ (hlt_cond false) _ (S_eff.erase x) stHi rfl (hP_cond F x false hPF) with ⟨loIdx, stLo, hlo⟩
            exact ⟨_, _, CompileRun.branch_dec hproc hemp hnil hhit hconn hcut hx hhi hlo⟩

/-- Constructive existence of a dynamic `CompileOutput` for any `(p/q)`-balanced policy (`p < q`,
`0 < epsDen`, `procMode = .none`, in particular `cfgDynamicBare n`). -/
theorem compileOutput_dynamic_exists {n p q epsNum epsDen : Nat} (hpq : p < q) (cm : CacheMode) (F : CNF n) :
    ∃ C : DecisionDNNF n, CompileOutput ⟨.dynamic p q epsNum epsDen, cm, .none⟩ F C := by
  have horacle : ∀ H : CNF n, True → [] ∉ H → H ≠ [] → IsConnectedIn (primalGraph H) (varsCNF H) →
      ∃ S_eff, ValidCutset (.dynamic p q epsNum epsDen) H S_eff ∧ S_eff.Nonempty ∧ S_eff ⊆ varsCNF H := by
    intro H _ hno hne hconn; rcases exists_minBalancedSep (primalGraph H) (varsCNF H) p q with ⟨S, hScard, hSsep⟩
    have hSne : S.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
      rcases varsCNF_nonempty_of_ne_nil hno hne with ⟨v₀, hv₀⟩
      have hcomp_eq : compOf (primalGraph H) (varsCNF H \ ∅) v₀ = varsCNF H := by
        ext w; simp only [Finset.sdiff_empty, mem_compOf]; exact ⟨fun h => h.1, fun hw => ⟨hw, hconn v₀ hv₀ w hw⟩⟩
      have hbal := hSsep.2 _ (Finset.mem_image_of_mem _ (by simpa using hv₀)); rw [hcomp_eq] at hbal
      have hpos : 0 < (varsCNF H).card := Finset.card_pos.2 ⟨v₀, hv₀⟩; nlinarith
    exact ⟨S, ⟨hSne, hSsep, hScard ▸ Nat.mul_le_mul_right _ (Nat.le_add_right _ _)⟩, hSne, hSsep.1⟩
  rcases compileRun_exists_of_oracle ⟨.dynamic p q epsNum epsDen, cm, .none⟩ rfl (fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) horacle F ∅ (CompilerState.init n) trivial with ⟨out, stOut, hrun⟩
  exact ⟨⟨stOut.nodes, out⟩, stOut, hrun, rfl⟩

/-! ## Section 2: Pure-`ℕ` Rectangular Grid Edge-Isoperimetry, `Lemma 9`, and Grid Treewidth -/

/- Pure-`ℕ` Finset sum bound: `∀ x ∈ s, f x ≤ c → ∑ x ∈ s, f x ≤ c * s.card`. -/
private theorem finset_sum_le_const {α : Type} (s : Finset α) (f : α → Nat) (c : Nat) (h : ∀ x ∈ s, f x ≤ c) :
    ∑ x ∈ s, f x ≤ c * s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]; have := h a (Finset.mem_insert_self a t)
    have := ih fun x hx => h x (Finset.mem_insert_of_mem hx); nlinarith

/- Pure-`ℕ` interval cardinality bound: any `s : Finset Nat` contained in `[a, b]` has `s.card ≤ b + 1 - a`. -/
private theorem finset_nat_interval_card_le (s : Finset Nat) (a b : Nat) (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) :
    s.card ≤ b + 1 - a := by
  have hsub : s ⊆ (List.range (b + 1 - a)).toFinset.image (· + a) := fun x hx => by
    rcases h x hx with ⟨_, _⟩
    exact Finset.mem_image.2 ⟨x - a, by simp only [List.mem_toFinset, List.mem_range]; omega, by omega⟩
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le
    (le_trans (List.toFinset_card_le _) (by rw [List.length_range])))

/-- Pure-`ℕ` symmetric distance `|a - b|`. -/
def natDist (a b : Nat) : Nat := (a - b) + (b - a)

/-- `natDist` is symmetric. -/
theorem natDist_symm (a b : Nat) : natDist a b = natDist b a := by unfold natDist; omega

/-- `natDist a b = 0 ↔ a = b`. -/
theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by unfold natDist; omega

/-- `natDist a b = 1 ↔ a + 1 = b ∨ b + 1 = a`. -/
theorem natDist_eq_one_iff (a b : Nat) : natDist a b = 1 ↔ a + 1 = b ∨ b + 1 = a := by unfold natDist; omega

/-- Row-major vertex encoding of `(i, j) ∈ Fin n × Fin m` into `Fin (n * m)`. -/
def gridVert (n m : Nat) (i : Fin n) (j : Fin m) : Fin (n * m) :=
  ⟨i.val * m + j.val, by have := Nat.mul_le_mul_right m i.isLt; have := j.isLt; nlinarith⟩

/-- Row index of a grid vertex `v ∈ Fin (n * m)`. -/
def gridRow {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) : Fin n := ⟨v.val / m, (Nat.div_lt_iff_lt_mul hm).2 v.isLt⟩

/-- Column index of a grid vertex `v ∈ Fin (n * m)`. -/
def gridCol {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) : Fin m := ⟨v.val % m, Nat.mod_lt v.val hm⟩

/-- `gridRow (gridVert i j) = i`. -/
@[simp] theorem gridRow_gridVert {n m : Nat} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    gridRow hm (gridVert n m i j) = i := Fin.ext (by
  simp only [gridRow, gridVert]; rw [Nat.mul_comm i.val m, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, Nat.add_zero])

/-- `gridCol (gridVert i j) = j`. -/
@[simp] theorem gridCol_gridVert {n m : Nat} (hm : 0 < m) (i : Fin n) (j : Fin m) :
    gridCol hm (gridVert n m i j) = j := Fin.ext (by
  simp only [gridCol, gridVert]; rw [Nat.mul_comm i.val m, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt])

/-- `gridVert (gridRow v) (gridCol v) = v`. -/
@[simp] theorem gridVert_gridRow_gridCol {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) :
    gridVert n m (gridRow hm v) (gridCol hm v) = v := Fin.ext (by
  simp only [gridVert, gridRow, gridCol]; rw [Nat.mul_comm (v.val / m) m]; exact Nat.div_add_mod v.val m)

/-- Injectivity of `gridVert`. -/
theorem gridVert_injective {n m : Nat} (hm : 0 < m) {i₁ i₂ : Fin n} {j₁ j₂ : Fin m}
    (h : gridVert n m i₁ j₁ = gridVert n m i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨by simpa [gridRow_gridVert hm] using congrArg (gridRow hm) h,
   by simpa [gridCol_gridVert hm] using congrArg (gridCol hm) h⟩

/-- Rectangular grid graph `grid_{n, m}` on `Fin (n * m)`. -/
def gridGraph (n m : Nat) : UFiniteGraph (n * m) where
  adj u v :=
    if hm : 0 < m then
      decide ((gridRow hm u = gridRow hm v ∧ natDist (gridCol hm u).val (gridCol hm v).val = 1) ∨
              (gridCol hm u = gridCol hm v ∧ natDist (gridRow hm u).val (gridRow hm v).val = 1))
    else false
  symm u v := by
    split_ifs with hm
    · apply Bool.eq_iff_iff.2; simp only [natDist_symm, eq_comm]
    · rfl
  loopless u := by
    split_ifs with hm; simp [natDist]; rfl

/-- Adjacency characterization for `gridGraph n m` (`0 < m`). -/
theorem gridGraph_adj_iff {n m : Nat} (hm : 0 < m) (u v : Fin (n * m)) : (gridGraph n m).adj u v = true ↔
      (gridRow hm u = gridRow hm v ∧ natDist (gridCol hm u).val (gridCol hm v).val = 1) ∨
      (gridCol hm u = gridCol hm v ∧ natDist (gridRow hm u).val (gridRow hm v).val = 1) := by
  simp [gridGraph, hm]

/-- Directed edge boundary `∂(S)` in `grid_{n, m}`: ordered pairs `(u, v) ∈ S × (univ \ S)` with
`gridGraph n m` adjacency. -/
def gridBoundary (n m : Nat) (S : Finset (Fin (n * m))) : Finset (Fin (n * m) × Fin (n * m)) :=
  (S ×ˢ (Finset.univ \ S)).filter fun e => (gridGraph n m).adj e.1 e.2 = true

/-- Every vertex in `grid_{n, m}` has degree at most `4`. -/
theorem gridGraph_deg_le_four {n m : Nat} (hm : 0 < m) (w : Fin (n * m)) :
    (Finset.univ.filter fun u : Fin (n * m) => (gridGraph n m).adj u w = true).card ≤ 4 := by
  let r := gridRow hm w; let c := gridCol hm w
  let s1 := Finset.univ.filter fun u : Fin (n * m) => gridRow hm u = r ∧ (gridCol hm u).val + 1 = c.val
  let s2 := Finset.univ.filter fun u : Fin (n * m) => gridRow hm u = r ∧ c.val + 1 = (gridCol hm u).val
  let s3 := Finset.univ.filter fun u : Fin (n * m) => gridCol hm u = c ∧ (gridRow hm u).val + 1 = r.val
  let s4 := Finset.univ.filter fun u : Fin (n * m) => gridCol hm u = c ∧ r.val + 1 = (gridRow hm u).val
  have hsub : (Finset.univ.filter fun u : Fin (n * m) => (gridGraph n m).adj u w = true) ⊆ s1 ∪ s2 ∪ s3 ∪ s4 := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridGraph_adj_iff hm, natDist_eq_one_iff] at hu
    simp only [Finset.mem_union, s1, s2, s3, s4, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hu with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · exact Or.inl (Or.inl (Or.inl ⟨hr, hc⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨hr, hc⟩))
    · exact Or.inl (Or.inr ⟨hc, hr⟩)
    · exact Or.inr ⟨hc, hr⟩
  have hcard1 : s1.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [← gridVert_gridRow_gridCol hm a, ← gridVert_gridRow_gridCol hm b]
    congr 1; exact ha.1.trans hb.1.symm; apply Fin.ext; omega
  have hcard2 : s2.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [← gridVert_gridRow_gridCol hm a, ← gridVert_gridRow_gridCol hm b]
    congr 1; exact ha.1.trans hb.1.symm; apply Fin.ext; omega
  have hcard3 : s3.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [s3, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [← gridVert_gridRow_gridCol hm a, ← gridVert_gridRow_gridCol hm b]
    congr 1; apply Fin.ext; omega; exact ha.1.trans hb.1.symm
  have hcard4 : s4.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [s4, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [← gridVert_gridRow_gridCol hm a, ← gridVert_gridRow_gridCol hm b]
    congr 1; apply Fin.ext; omega; exact ha.1.trans hb.1.symm
  have hle := Finset.card_le_card hsub; have hu1 := Finset.card_union_le (s1 ∪ s2 ∪ s3) s4
  have hu2 := Finset.card_union_le (s1 ∪ s2) s3; have hu3 := Finset.card_union_le s1 s2; omega

/-- If `V' ⊆ univ \ S` is edge-closed in `univ \ S`, then `|∂(V')| ≤ 4 * |S|`. -/
theorem gridBoundary_card_le_four_mul_sep {n m : Nat} (hm : 0 < m)
    {S V' : Finset (Fin (n * m))} (_hsub : V' ⊆ Finset.univ \ S)
    (hclosed : ∀ u ∈ V', ∀ v ∈ Finset.univ \ S, (gridGraph n m).adj u v = true → v ∈ V') :
    (gridBoundary n m V').card ≤ 4 * S.card := by
  have hsubB : gridBoundary n m V' ⊆
      S.biUnion fun w => (Finset.univ.filter fun u => (gridGraph n m).adj u w = true).image fun u => (u, w) := by
    intro e he
    simp only [gridBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ, true_and] at he
    have he2S : e.2 ∈ S := by
      by_contra hnot; exact he.1.2 (hclosed e.1 he.1.1 e.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hnot⟩) he.2)
    rw [Finset.mem_biUnion]; exact ⟨e.2, he2S, Finset.mem_image.2 ⟨e.1, by simp [he.2], by cases e; rfl⟩⟩
  calc (gridBoundary n m V').card
      ≤ (S.biUnion fun w =>
          (Finset.univ.filter fun u => (gridGraph n m).adj u w = true).image fun u => (u, w)).card :=
        Finset.card_le_card hsubB
    _ ≤ ∑ w ∈ S, ((Finset.univ.filter fun u => (gridGraph n m).adj u w = true).image
          fun u => (u, w)).card := Finset.card_biUnion_le
    _ ≤ 4 * S.card := finset_sum_le_const S _ 4 fun w _ => le_trans Finset.card_image_le (gridGraph_deg_le_four hm w)

/- 1D discrete intermediate-value helper: if `p` is true at some `a : Fin k` and false at some
`b : Fin k`, then there is an adjacent pair `(t, t+1)` where `p` changes truth value. -/
private theorem fin_exists_adj_flip {k : Nat} (p : Fin k → Prop) [DecidablePred p]
    {a b : Fin k} (ha : p a) (hb : ¬ p b) : ∃ (t : Nat) (ht : t + 1 < k),
      (p ⟨t, by omega⟩ ∧ ¬ p ⟨t + 1, ht⟩) ∨ (¬ p ⟨t, by omega⟩ ∧ p ⟨t + 1, ht⟩) := by
  suffices ∀ d (x y : Fin k), x.val + d = y.val → (p x ↔ ¬ p y) →
      ∃ (t : Nat) (ht : t + 1 < k), (p ⟨t, by omega⟩ ∧ ¬ p ⟨t + 1, ht⟩) ∨ (¬ p ⟨t, by omega⟩ ∧ p ⟨t + 1, ht⟩) by
    by_cases hle : a.val ≤ b.val
    · exact this (b.val - a.val) a b (by omega) ⟨fun _ => hb, fun _ => ha⟩
    · exact this (a.val - b.val) b a (by omega) ⟨fun h => False.elim (hb h), fun h => False.elim (h ha)⟩
  intro d
  induction d with
  | zero =>
    intro x y hxy hiff; have heq : x = y := Fin.ext (by omega)
    subst heq; by_cases hx : p x; exact False.elim (hiff.1 hx hx); exact False.elim (hx (hiff.2 hx))
  | succ d ih =>
    intro x y hxy hiff; have hmid_lt : x.val + 1 < k := by have := y.isLt; omega
    let z : Fin k := ⟨x.val + 1, hmid_lt⟩
    by_cases hxz : p x ↔ p z
    · exact ih z y (by simp [z]; omega) (by tauto)
    · refine ⟨x.val, hmid_lt, ?_⟩
      by_cases hx : p x
      · exact Or.inl ⟨hx, fun hz => hxz ⟨fun _ => hz, fun _ => hx⟩⟩
      · have hz : p z := by
          by_contra hnz; exact hxz ⟨fun h => False.elim (hx h), fun h => False.elim (hnz h)⟩
        exact Or.inr ⟨hx, hz⟩

/-- Pure-`ℕ` AM-GM inequality `4 * a * b ≤ (a + b) ^ 2`. -/
theorem four_mul_le_add_sq (a b : Nat) : 4 * a * b ≤ (a + b) ^ 2 := by
  rcases Nat.le_total a b with hab | hba
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab; have : (a + (a + d)) ^ 2 = 4 * a * (a + d) + d ^ 2 := by ring
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba; have : (b + d + b) ^ 2 = 4 * (b + d) * b + d ^ 2 := (by ring); omega

/-- **Elementary Pure-`ℕ` Rectangular Grid Edge-Isoperimetry (`[Colnet24-E5]`):**
For every rectangular grid `grid_{n, m}` with `1 ≤ n ≤ m` and every half-sized subset
`S ⊆ Fin (n * m)` (`2 * |S| ≤ n * m`), either `n ≤ |∂(S)|` or `4 * |S| ≤ |∂(S)|^2`.
Self-contained (`0` external black boxes, `0` reals). -/
theorem rect_grid_edge_isoperimetry {n m : Nat} (hn : 1 ≤ n) (hnm : n ≤ m)
    (S : Finset (Fin (n * m))) (hhalf : 2 * S.card ≤ n * m) :
    n ≤ (gridBoundary n m S).card ∨ 4 * S.card ≤ (gridBoundary n m S).card ^ 2 := by
  classical
  have hm : 0 < m := by omega
  let fullRows : Finset (Fin n) := Finset.univ.filter fun i => ∀ j : Fin m, gridVert n m i j ∈ S
  let partRows : Finset (Fin n) := Finset.univ.filter fun i =>
    (∃ j : Fin m, gridVert n m i j ∈ S) ∧ (∃ j : Fin m, gridVert n m i j ∉ S)
  let fullCols : Finset (Fin m) := Finset.univ.filter fun j => ∀ i : Fin n, gridVert n m i j ∈ S
  let partCols : Finset (Fin m) := Finset.univ.filter fun j =>
    (∃ i : Fin n, gridVert n m i j ∈ S) ∧ (∃ i : Fin n, gridVert n m i j ∉ S)
  let hB : Finset (Fin (n * m) × Fin (n * m)) := (gridBoundary n m S).filter fun e => gridRow hm e.1 = gridRow hm e.2
  let vB : Finset (Fin (n * m) × Fin (n * m)) := (gridBoundary n m S).filter fun e => gridCol hm e.1 = gridCol hm e.2
  have hdisjHV : Disjoint hB vB := Finset.disjoint_left.2 fun e heH heV => by
    simp only [hB, vB, gridBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff,
      Finset.mem_univ, true_and] at heH heV
    have heq : e.1 = e.2 := by
      rw [← gridVert_gridRow_gridCol hm e.1, ← gridVert_gridRow_gridCol hm e.2, heH.2, heV.2]
    exact heH.1.1.2 (heq ▸ heH.1.1.1)
  have hpartR_le : partRows.card ≤ hB.card := le_trans (Finset.card_le_card (t := hB.image (fun e => gridRow hm e.1))
    fun i hi => by
      simp only [partRows, Finset.mem_filter, Finset.mem_univ, true_and] at hi; rcases hi with ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩
      rcases fin_exists_adj_flip (fun j : Fin m => gridVert n m i j ∈ S) hj₁ hj₂ with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Finset.mem_image.2 ⟨(gridVert n m i ⟨t, by omega⟩, gridVert n m i ⟨t + 1, ht⟩), by
          simp only [hB, gridBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
            true_and, gridGraph_adj_iff hm, gridRow_gridVert hm, gridCol_gridVert hm]
          exact ⟨⟨⟨h1, h2⟩, Or.inl (by unfold natDist; omega)⟩, trivial⟩, by simp [gridRow_gridVert hm]⟩
      · exact Finset.mem_image.2 ⟨(gridVert n m i ⟨t + 1, ht⟩, gridVert n m i ⟨t, by omega⟩), by
          simp only [hB, gridBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
            true_and, gridGraph_adj_iff hm, gridRow_gridVert hm, gridCol_gridVert hm]
          exact ⟨⟨⟨h2, h1⟩, Or.inl (by unfold natDist; omega)⟩, trivial⟩, by simp [gridRow_gridVert hm]⟩)
    Finset.card_image_le
  have hpartC_le : partCols.card ≤ vB.card := le_trans (Finset.card_le_card (t := vB.image (fun e => gridCol hm e.1))
    fun j hj => by
      simp only [partCols, Finset.mem_filter, Finset.mem_univ, true_and] at hj; rcases hj with ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩
      rcases fin_exists_adj_flip (fun i : Fin n => gridVert n m i j ∈ S) hi₁ hi₂ with ⟨t, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Finset.mem_image.2 ⟨(gridVert n m ⟨t, by omega⟩ j, gridVert n m ⟨t + 1, ht⟩ j), by
          simp only [vB, gridBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
            true_and, gridGraph_adj_iff hm, gridRow_gridVert hm, gridCol_gridVert hm]
          exact ⟨⟨⟨h1, h2⟩, Or.inr (by unfold natDist; omega)⟩, trivial⟩, by simp [gridCol_gridVert hm]⟩
      · exact Finset.mem_image.2 ⟨(gridVert n m ⟨t + 1, ht⟩ j, gridVert n m ⟨t, by omega⟩ j), by
          simp only [vB, gridBoundary, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_univ,
            true_and, gridGraph_adj_iff hm, gridRow_gridVert hm, gridCol_gridVert hm]
          exact ⟨⟨⟨h2, h1⟩, Or.inr (by unfold natDist; omega)⟩, trivial⟩, by simp [gridCol_gridVert hm]⟩)
    Finset.card_image_le
  have hpart_le_B : partRows.card + partCols.card ≤ (gridBoundary n m S).card := by
    have h1 := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _) :
      hB ∪ vB ⊆ gridBoundary n m S)
    rw [Finset.card_union_of_disjoint hdisjHV] at h1; omega
  have h4_of_prod : S.card ≤ partRows.card * partCols.card → 4 * S.card ≤ (gridBoundary n m S).card ^ 2 :=
    fun hSle => le_trans (by have := Nat.mul_le_mul_left 4 hSle; nlinarith)
      (le_trans (four_mul_le_add_sq _ _) (Nat.pow_le_pow_left hpart_le_B 2))
  have hprod_le : ∀ A : Finset (Fin (n * m)), A ⊆ (partRows ×ˢ partCols).image (fun p => gridVert n m p.1 p.2) →
      A.card ≤ partRows.card * partCols.card := fun A hsub =>
    le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le (by rw [Finset.card_product]))
  have hnot_fullR : fullRows = ∅ → ∀ i : Fin n, ∃ j : Fin m, gridVert n m i j ∉ S := fun hFR i => by
    by_contra hall; push Not at hall; exact Finset.notMem_empty i (hFR ▸ by simp [fullRows, hall])
  have hnot_fullC : fullCols = ∅ → ∀ j : Fin m, ∃ i : Fin n, gridVert n m i j ∉ S := fun hFC j => by
    by_contra hall; push Not at hall; exact Finset.notMem_empty j (hFC ▸ by simp [fullCols, hall])
  by_cases hFR : fullRows.Nonempty
  · by_cases hFC : fullCols.Nonempty
    · right; rcases hFR with ⟨iF, hiF⟩; rcases hFC with ⟨jF, hjF⟩
      simp only [fullRows, fullCols, Finset.mem_filter, Finset.mem_univ, true_and] at hiF hjF
      have hSc_le := hprod_le (Finset.univ \ S) fun v hv => by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hv
        refine Finset.mem_image.2 ⟨(gridRow hm v, gridCol hm v), ?_, gridVert_gridRow_gridCol hm v⟩
        simp only [Finset.mem_product, partRows, partCols, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨⟨jF, hjF (gridRow hm v)⟩, ⟨gridCol hm v, by simpa using hv⟩⟩,
               ⟨⟨iF, hiF (gridCol hm v)⟩, ⟨gridRow hm v, by simpa using hv⟩⟩⟩
      have hcard_sd : (Finset.univ \ S).card + S.card = n * m := by
        simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      exact h4_of_prod (by omega)
    · left; rw [Finset.not_nonempty_iff_eq_empty] at hFC; rcases hFR with ⟨iF, hiF⟩
      simp only [fullRows, Finset.mem_filter, Finset.mem_univ, true_and] at hiF
      have hallC : partCols = Finset.univ := by
        ext j; simp only [partCols, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨iF, hiF j⟩, hnot_fullC hFC j⟩
      have hm_eq : partCols.card = m := (by rw [hallC]; simp); omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hFR; by_cases hFC : fullCols.Nonempty
    · left; rcases hFC with ⟨jF, hjF⟩; simp only [fullCols, Finset.mem_filter, Finset.mem_univ, true_and] at hjF
      have hallR : partRows = Finset.univ := by
        ext i; simp only [partRows, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨⟨jF, hjF i⟩, hnot_fullR hFR i⟩
      have hn_eq : partRows.card = n := (by rw [hallR]; simp); omega
    · right; rw [Finset.not_nonempty_iff_eq_empty] at hFC
      exact h4_of_prod (hprod_le S fun v hv => by
        refine Finset.mem_image.2 ⟨(gridRow hm v, gridCol hm v), ?_, gridVert_gridRow_gridCol hm v⟩
        simp only [Finset.mem_product, partRows, partCols, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨⟨gridCol hm v, by simpa using hv⟩, hnot_fullR hFR _⟩,
          ⟨⟨gridRow hm v, by simpa using hv⟩, hnot_fullC hFC _⟩⟩)

/-- **`[Colnet24-E5]` Half-Size Guard Negative Control:** Without `2 * |S| ≤ n * m`, edge
isoperimetry fails on `grid_{3, 3}`: the `8`-vertex subset `univ \ {(0, 0)}` has boundary size `2`,
violating both `3 ≤ 2` and `4 * 8 ≤ 2^2`. -/
theorem nc_grid_isoperimetry_half_guard : ∃ S : Finset (Fin (3 * 3)),
      ¬ (2 * S.card ≤ 3 * 3) ∧
      ¬ (3 ≤ (gridBoundary 3 3 S).card ∨ 4 * S.card ≤ (gridBoundary 3 3 S).card ^ 2) := by
  let v0 : Fin (3 * 3) := gridVert 3 3 ⟨0, by omega⟩ ⟨0, by omega⟩
  let S : Finset (Fin (3 * 3)) := Finset.univ.erase v0; refine ⟨S, by decide, ?_⟩
  have hB : (gridBoundary 3 3 S).card = 2 := (by decide); have hS : S.card = 8 := (by decide); rw [hB, hS]; decide

/-- **Repaired `Lemma 9` (`[Colnet24-E1]`):** For every `1 ≤ n ≤ m` and `p < q`, every
`(p/q)`-balanced separator `S` of `grid_{n, m}` satisfies `(q - p) * n ≤ 4 * q * |S|`.
(Repairs the paper's `o(\sqrt{n})` typo on p. 9 to the true `\Omega(n)` linear lower bound.) -/
theorem lemma9_grid_balanced_sep {n m p q : Nat} (hn : 1 ≤ n) (hnm : n ≤ m) (hpq : p < q)
    {S : Finset (Fin (n * m))} (hsep : IsBalancedSep (gridGraph n m) Finset.univ S p q) :
    (q - p) * n ≤ 4 * q * S.card := by
  have hm : 0 < m := (by omega); by_contra hlt; push Not at hlt; have hqp_le : q - p ≤ q := Nat.sub_le q p
  have h4s_lt : 4 * S.card < n := by
    have : 4 * q * S.card < q * n := lt_of_lt_of_le hlt (Nat.mul_le_mul_right n hqp_le)
    have hqpos : 0 < q := (by omega); have hmul : q * (4 * S.card) < q * n := by linarith
    exact (Nat.mul_lt_mul_left hqpos).1 hmul
  rcases exists_balanced_comp_union hpq hsep with ⟨V', hVsub, hVclosed, hVhalf, hVlower⟩
  have hcardU : (Finset.univ : Finset (Fin (n * m))).card = n * m := (by simp); rw [hcardU] at hVhalf hVlower
  have hB_le : (gridBoundary n m V').card ≤ 4 * S.card := gridBoundary_card_le_four_mul_sep hm hVsub hVclosed
  have hB_lt : (gridBoundary n m V').card < n := lt_of_le_of_lt hB_le h4s_lt
  have hiso : 4 * V'.card ≤ (gridBoundary n m V').card ^ 2 := by
    rcases rect_grid_edge_isoperimetry hn hnm V' hVhalf with hge | hsq; omega; exact hsq
  have h4V_le : 4 * V'.card ≤ 16 * S.card * S.card := by
    calc 4 * V'.card ≤ (gridBoundary n m V').card ^ 2 := hiso
      _ ≤ (4 * S.card) ^ 2 := Nat.pow_le_pow_left hB_le 2
      _ = 16 * S.card * S.card := by ring
  have hlow_comb : (q - p) * (n * m) ≤ q * (4 * V'.card + 4 * S.card) := by
    rcases hVlower with h1 | h2
    · have : q * V'.card + q * S.card ≤ q * (4 * V'.card + 4 * S.card) := (by nlinarith); exact le_trans h1 this
    · have hcardS : S.card ≤ n * m := by simpa using Finset.card_le_univ S
      have hnm_le : n * m ≤ 4 * V'.card + 4 * S.card := by omega
      have hqp_nm : (q - p) * (n * m) ≤ q * (n * m) := Nat.mul_le_mul_right _ hqp_le
      exact le_trans hqp_nm (Nat.mul_le_mul_left q hnm_le)
  have hupper : q * (4 * V'.card + 4 * S.card) ≤ 4 * q * S.card * (4 * S.card + 1) := by
    have : 4 * V'.card + 4 * S.card ≤ 4 * S.card * (4 * S.card + 1) := by
      calc 4 * V'.card + 4 * S.card ≤ 16 * S.card * S.card + 4 * S.card := by omega
        _ = 4 * S.card * (4 * S.card + 1) := by ring
    calc q * (4 * V'.card + 4 * S.card) ≤ q * (4 * S.card * (4 * S.card + 1)) :=
          Nat.mul_le_mul_left q this
      _ = 4 * q * S.card * (4 * S.card + 1) := by ring
  have hstep1 : 4 * S.card + 1 ≤ m := by omega
  have hstrict : 4 * q * S.card * (4 * S.card + 1) < (q - p) * (n * m) := by
    calc 4 * q * S.card * (4 * S.card + 1)
        ≤ 4 * q * S.card * m := Nat.mul_le_mul_left _ hstep1
      _ < (q - p) * n * m := Nat.mul_lt_mul_of_pos_right hlt hm
      _ = (q - p) * (n * m) := by ring
  omega

/-- Sharp `3/4`-balanced separator lower bound on `grid_{n, m}` (`1 ≤ n ≤ m`): `n ≤ 4 * |S|`. -/
theorem lemma9_grid_three_fourths_sep {n m : Nat} (hn : 1 ≤ n) (hnm : n ≤ m)
    {S : Finset (Fin (n * m))} (hsep : IsBalancedSep (gridGraph n m) Finset.univ S 3 4) : n ≤ 4 * S.card := by
  have hm : 0 < m := (by omega); by_contra hlt; push Not at hlt
  rcases exists_three_fourths_comp_union hsep with ⟨V', hVsub, hVclosed, hVhalf, hVlower⟩
  have hcardU : (Finset.univ : Finset (Fin (n * m))).card = n * m := (by simp); rw [hcardU] at hVhalf hVlower
  have hB_le : (gridBoundary n m V').card ≤ 4 * S.card := gridBoundary_card_le_four_mul_sep hm hVsub hVclosed
  have hiso : 4 * V'.card ≤ (gridBoundary n m V').card ^ 2 := by
    rcases rect_grid_edge_isoperimetry hn hnm V' hVhalf with hge | hsq; omega; exact hsq
  have h4V_le : 4 * V'.card ≤ 16 * S.card * S.card := by
    calc 4 * V'.card ≤ (gridBoundary n m V').card ^ 2 := hiso
      _ ≤ (4 * S.card) ^ 2 := Nat.pow_le_pow_left hB_le 2
      _ = 16 * S.card * S.card := by ring
  have hnm_le : n * m ≤ 16 * S.card * S.card + 4 * S.card := (by omega); have hstep : 4 * S.card + 1 ≤ n := by omega
  have hsq : 16 * S.card * S.card + 4 * S.card < (4 * S.card + 1) * (4 * S.card + 1) := by nlinarith
  have hnm_ge : (4 * S.card + 1) * (4 * S.card + 1) ≤ n * m := Nat.mul_le_mul hstep (le_trans hstep hnm); omega

/-- **`[Colnet24-E1]` Separation Witness:** On `grid_{n^2, n^2}` (used in `Lemma 24`), every
`3/4`-balanced separator has size `≥ n^2 / 4`, strictly exceeding `c * n` for `n ≥ 4 * c + 1`
(which an `o(\sqrt{n^2}) = o(n)` statement would fail to exclude). -/
theorem nc_lemma9_linear_beats_sqrt {c n : Nat} (hn : 4 * c + 1 ≤ n) {S : Finset (Fin ((n * n) * (n * n)))}
    (hsep : IsBalancedSep (gridGraph (n * n) (n * n)) Finset.univ S 3 4) : c * n < S.card := by
  have h1 : 1 ≤ n * n := (by nlinarith); have hlb := lemma9_grid_three_fourths_sep h1 (Nat.le_refl _) hsep; nlinarith

/-- **Pure-`ℕ` Grid Treewidth Lower Bound (`[Colnet24-E5]`):** Every tree decomposition `TD` of
`grid_{n, m}` (`1 ≤ n ≤ m`) satisfies `n ≤ 4 * TD.width` (replacing Robertson–Seymour brambles). -/
theorem grid_treeDecomp_width_lb {n m : Nat} (hn : 1 ≤ n) (hnm : n ≤ m)
    (TD : TreeDecomp (gridGraph n m) Finset.univ) : n ≤ 4 * TD.width := by
  rcases treeDecomp_exists_half_balanced_sep TD with ⟨t, ht⟩
  have h34 : IsBalancedSep (gridGraph n m) Finset.univ (TD.bag t) 3 4 := ht.mono_ratio (by omega) (by omega)
  exact le_trans (lemma9_grid_three_fourths_sep hn hnm h34) (Nat.mul_le_mul_left 4 (TD.card_bag_le_width t))

/-- Column-major index of a grid vertex `v` (`col * n + row < n * m`). -/
def gridColMajor {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) : Nat := (gridCol hm v).val * n + (gridRow hm v).val

/-- `gridColMajor` lies strictly below `n * m`. -/
theorem gridColMajor_lt {n m : Nat} (hm : 0 < m) (v : Fin (n * m)) : gridColMajor hm v < n * m := by
  unfold gridColMajor; have hc : (gridCol hm v).val + 1 ≤ m := (gridCol hm v).isLt
  have hr : (gridRow hm v).val < n := (gridRow hm v).isLt
  have hmul : ((gridCol hm v).val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hc; nlinarith

/-- Explicit column-sliding path decomposition of `grid_{n, m}` (`1 ≤ n`, `1 ≤ m`) of width
`≤ n + 1` (`[Colnet24-E5]` matching treewidth upper bound). -/
def gridPathDecomp {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m) : TreeDecomp (gridGraph n m) Finset.univ where
  numNodes := n * m
  tree :=
    { pos := Nat.mul_pos hn hm
      parent := fun t => if h : t.val = 0 then none else some ⟨t.val - 1, by have := t.isLt; omega⟩
      root_none := by simp
      nonroot_parent := fun t ht =>
        ⟨⟨t.val - 1, by have := t.isLt; omega⟩, by simp [ht], show t.val - 1 < t.val by omega⟩ }
  bag t := Finset.univ.filter fun v => gridColMajor hm v ≤ t.val ∧ t.val ≤ gridColMajor hm v + n
  bag_subset _ := Finset.subset_univ _
  topNode v := ⟨gridColMajor hm v, gridColMajor_lt hm v⟩
  topNode_mem v _ := by simp
  mem_bag_le_topNode v _ t hvt := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvt
    let tr : RootedTree (n * m) :=
      { pos := Nat.mul_pos hn hm
        parent := fun t => if h : t.val = 0 then none else some ⟨t.val - 1, by have := t.isLt; omega⟩
        root_none := by simp
        nonroot_parent := fun t ht =>
          ⟨⟨t.val - 1, by have := t.isLt; omega⟩, by simp [ht], show t.val - 1 < t.val by omega⟩ }
    suffices ∀ d (a b : Fin (n * m)), b.val + d = a.val → tr.IsDescendantOf a b from
      this (t.val - gridColMajor hm v) t ⟨gridColMajor hm v, gridColMajor_lt hm v⟩
        (show gridColMajor hm v + (t.val - gridColMajor hm v) = t.val by omega)
    intro d
    induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact .refl _
    | succ d ih =>
      intro a b hab; have ha0 : a.val ≠ 0 := (by omega); have ha_lt : a.val - 1 < n * m := by have := a.isLt; omega
      exact .step (by simp [tr, ha0]) (ih ⟨a.val - 1, ha_lt⟩ b (show b.val + d = a.val - 1 by omega))
  mem_bag_parent v _ t p hvt hne hp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hvt ⊢
    by_cases ht0 : t.val = 0
    · simp [ht0] at hp
    · simp only [ht0, ↓reduceDIte, Option.some.injEq] at hp; subst hp
      have hne_val : t.val ≠ gridColMajor hm v := fun h => hne (Fin.ext h)
      show gridColMajor hm v ≤ t.val - 1 ∧ t.val - 1 ≤ gridColMajor hm v + n; omega
  cover_edges u _ v _ hadj := by
    rw [gridGraph_adj_iff hm, natDist_eq_one_iff, natDist_eq_one_iff] at hadj
    have hdiff : gridColMajor hm u ≤ gridColMajor hm v + n ∧ gridColMajor hm v ≤ gridColMajor hm u + n := by
      unfold gridColMajor; rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
      · have hr' : (gridRow hm u).val = (gridRow hm v).val := congrArg Fin.val hr
        rw [hr', ← hc]; constructor <;> nlinarith
      · have hr' : (gridRow hm u).val = (gridRow hm v).val := congrArg Fin.val hr
        rw [hr', ← hc]; constructor <;> nlinarith
      · have hc' : (gridCol hm u).val = (gridCol hm v).val := congrArg Fin.val hc; rw [hc']; omega
      · have hc' : (gridCol hm u).val = (gridCol hm v).val := congrArg Fin.val hc; rw [hc']; omega
    by_cases hle : gridColMajor hm u ≤ gridColMajor hm v
    · refine ⟨⟨gridColMajor hm v, gridColMajor_lt hm v⟩, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · refine ⟨⟨gridColMajor hm u, gridColMajor_lt hm u⟩, by simp, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega

/-- `gridPathDecomp` has width at most `n + 1`. -/
theorem gridPathDecomp_width_le {n m : Nat} (hn : 1 ≤ n) (hm : 1 ≤ m) : (gridPathDecomp hn hm).width ≤ n + 1 := by
  refine Finset.sup_le fun t _ => ?_
  have hinj : ∀ a b : Fin (n * m), gridColMajor hm a = gridColMajor hm b → a = b := by
    intro a b hab; unfold gridColMajor at hab; have hra : (gridRow hm a).val < n := (gridRow hm a).isLt
    have hrb : (gridRow hm b).val < n := (gridRow hm b).isLt
    have hc : (gridCol hm a).val = (gridCol hm b).val := by
      have h1 : ((gridCol hm a).val * n + (gridRow hm a).val) / n = (gridCol hm a).val := by
        rw [Nat.mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hra, Nat.add_zero]
      have h2 : ((gridCol hm b).val * n + (gridRow hm b).val) / n = (gridCol hm b).val := by
        rw [Nat.mul_comm _ n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt hrb, Nat.add_zero]
      rw [hab] at h1; exact h1.symm.trans h2
    have hr : (gridRow hm a).val = (gridRow hm b).val := by nlinarith
    rw [← gridVert_gridRow_gridCol hm a, ← gridVert_gridRow_gridCol hm b]; congr 1 <;> exact Fin.ext (by assumption)
  calc ((gridPathDecomp hn hm).bag t).card
      = (((gridPathDecomp hn hm).bag t).image (gridColMajor hm)).card :=
        (Finset.card_image_of_injective _ fun a b h => hinj a b h).symm
    _ ≤ t.val + 1 - (t.val - n) := finset_nat_interval_card_le _ (t.val - n) t.val fun k hk => by
        rcases Finset.mem_image.1 hk with ⟨v, hv, rfl⟩
        simp only [gridPathDecomp, Finset.mem_filter, Finset.mem_univ, true_and] at hv; omega
    _ ≤ n + 1 := by omega

/-! ## Section 3: Spine Subgraphs (`Definition 10`), `Lemma 12`, and `η`-Geometry -/

/-- Identifier of a spine subgraph of `grid_{n, m}` (`Definition 10` of Colnet 2024): either a
row spine `Grow i` (`i : Fin n`) or a column spine `Gcol j` (`j : Fin m`). -/
inductive SpineId (n m : Nat) where
  /- Row spine subgraph `Grow i`. -/
  | row (i : Fin n)
  /- Column spine subgraph `Gcol j`. -/
  | col (j : Fin m)
  deriving DecidableEq, Repr

/-- Vertex set of the spine of `id`. -/
def spineVerts {n m : Nat} (hm : 0 < m) (id : SpineId n m) : Finset (Fin (n * m)) :=
  match id with
  | .row i => Finset.univ.filter fun v => gridRow hm v = i
  | .col j => Finset.univ.filter fun v => gridCol hm v = j

/-- Spine subgraph `Grow i` or `Gcol j` of `grid_{n, m}` (`Definition 10`). -/
def spineGraph (n m : Nat) (id : SpineId n m) : UFiniteGraph (n * m) where
  adj u v :=
    if hm : 0 < m then
      match id with
      | .row i =>
          decide ((gridCol hm u = gridCol hm v ∧ natDist (gridRow hm u).val (gridRow hm v).val = 1) ∨
            (gridRow hm u = i ∧ gridRow hm v = i ∧ natDist (gridCol hm u).val (gridCol hm v).val = 1))
      | .col j =>
          decide ((gridRow hm u = gridRow hm v ∧ natDist (gridCol hm u).val (gridCol hm v).val = 1) ∨
            (gridCol hm u = j ∧ gridCol hm v = j ∧ natDist (gridRow hm u).val (gridRow hm v).val = 1))
    else false
  symm u v := by
    split_ifs with hm
    · cases id with
      | row i => apply Bool.eq_iff_iff.2; simp only [natDist_symm, eq_comm, and_left_comm]
      | col j => apply Bool.eq_iff_iff.2; simp only [natDist_symm, eq_comm, and_left_comm]
    · rfl
  loopless u := by
    split_ifs with hm
    · cases id <;> simp [natDist]
    · rfl

/-- Every spine subgraph is a subgraph of `grid_{n, m}`. -/
theorem spineGraph_le_gridGraph {n m : Nat} (id : SpineId n m) (u v : Fin (n * m))
    (h : (spineGraph n m id).adj u v = true) : (gridGraph n m).adj u v = true := by
  by_cases hm : 0 < m
  · rw [gridGraph_adj_iff hm]; simp only [spineGraph, hm, ↓reduceDIte] at h
    cases id with
    | row i =>
      simp only [decide_eq_true_eq] at h; rcases h with ⟨hc, hr⟩ | ⟨hu, hv, hc⟩
      · exact Or.inr ⟨hc, hr⟩
      · exact Or.inl ⟨hu.trans hv.symm, hc⟩
    | col j =>
      simp only [decide_eq_true_eq] at h; rcases h with ⟨hr, hc⟩ | ⟨hu, hv, hr⟩
      · exact Or.inl ⟨hr, hc⟩
      · exact Or.inr ⟨hu.trans hv.symm, hr⟩
  · simp [spineGraph, hm] at h

/-- Distance from vertex `v` to `spine(id)` along the unique perpendicular branch. -/
def distToSpine {n m : Nat} (hm : 0 < m) (id : SpineId n m) (v : Fin (n * m)) : Nat :=
  match id with
  | .row i => natDist (gridRow hm v).val i.val
  | .col j => natDist (gridCol hm v).val j.val

/-- `distToSpine = 0` iff `v ∈ spineVerts`. -/
theorem distToSpine_eq_zero_iff {n m : Nat} (hm : 0 < m) (id : SpineId n m) (v : Fin (n * m)) :
    distToSpine hm id v = 0 ↔ v ∈ spineVerts hm id := by
  cases id with
  | row i => simp [distToSpine, spineVerts, natDist_eq_zero_iff, Fin.ext_iff]
  | col j => simp [distToSpine, spineVerts, natDist_eq_zero_iff, Fin.ext_iff]

/-- **`Definition 11` (Colnet 2024):** Vertex `v` sees `spine(id)` despite `S` when no vertex of
`S \ {v}` lies on the shortest perpendicular path connecting `v` to `spine(id)`. -/
def SeesSpineDespite {n m : Nat} (hm : 0 < m) (id : SpineId n m)
    (S : Finset (Fin (n * m))) (v : Fin (n * m)) : Prop :=
  match id with
  | .row i =>
      ∀ k : Fin n, (((gridRow hm v).val < k.val ∧ k.val ≤ i.val) ∨ (i.val ≤ k.val ∧ k.val < (gridRow hm v).val)) →
        gridVert n m k (gridCol hm v) ∉ S
  | .col j =>
      ∀ k : Fin m, (((gridCol hm v).val < k.val ∧ k.val ≤ j.val) ∨ (j.val ≤ k.val ∧ k.val < (gridCol hm v).val)) →
        gridVert n m (gridRow hm v) k ∉ S

/-- Every vertex on `spine(id)` trivially sees `spine(id)` despite any `S`. -/
theorem seesSpineDespite_of_mem_spine {n m : Nat} (hm : 0 < m) (id : SpineId n m)
    (S : Finset (Fin (n * m))) {v : Fin (n * m)} (hv : v ∈ spineVerts hm id) : SeesSpineDespite hm id S v := by
  cases id with
  | row i =>
    simp only [spineVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv; intro k hk; rw [hv] at hk; omega
  | col j =>
    simp only [spineVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hv; intro k hk; rw [hv] at hk; omega

/-- One step along the shortest path from `v` toward `spine(id)` (leaves spine vertices fixed). -/
def stepTowardSpine {n m : Nat} (hm : 0 < m) (id : SpineId n m) (v : Fin (n * m)) : Fin (n * m) :=
  match id with
  | .row i =>
      let r := gridRow hm v; let c := gridCol hm v
      if hlt : r.val < i.val then gridVert n m ⟨r.val + 1, by omega⟩ c
      else if hgt : i.val < r.val then gridVert n m ⟨r.val - 1, by omega⟩ c
      else v
  | .col j =>
      let r := gridRow hm v; let c := gridCol hm v
      if hlt : c.val < j.val then gridVert n m r ⟨c.val + 1, by omega⟩
      else if hgt : j.val < c.val then gridVert n m r ⟨c.val - 1, by omega⟩
      else v

/-- Every non-spine vertex `v` is adjacent to `stepTowardSpine v` in `spineGraph`. -/
theorem stepTowardSpine_adj {n m : Nat} (hm : 0 < m) (id : SpineId n m) {v : Fin (n * m)}
    (hd : 1 ≤ distToSpine hm id v) : (spineGraph n m id).adj v (stepTowardSpine hm id v) = true := by
  cases id with
  | row i =>
    simp only [distToSpine, natDist] at hd
    simp only [stepTowardSpine, spineGraph, hm, ↓reduceDIte, decide_eq_true_eq]; split_ifs with hlt hgt
    · left; refine ⟨by simp [gridCol_gridVert hm], ?_⟩; simp only [gridRow_gridVert hm, natDist]; omega
    · left; refine ⟨by simp [gridCol_gridVert hm], ?_⟩; simp only [gridRow_gridVert hm, natDist]; omega
    · omega
  | col j =>
    simp only [distToSpine, natDist] at hd
    simp only [stepTowardSpine, spineGraph, hm, ↓reduceDIte, decide_eq_true_eq]; split_ifs with hlt hgt
    · left; refine ⟨by simp [gridRow_gridVert hm], ?_⟩; simp only [gridCol_gridVert hm, natDist]; omega
    · left; refine ⟨by simp [gridRow_gridVert hm], ?_⟩; simp only [gridCol_gridVert hm, natDist]; omega
    · omega

/-- `stepTowardSpine` decreases `distToSpine` by `1` whenever `1 ≤ distToSpine`. -/
theorem distToSpine_stepTowardSpine {n m : Nat} (hm : 0 < m) (id : SpineId n m) {v : Fin (n * m)}
    (hd : 1 ≤ distToSpine hm id v) : distToSpine hm id (stepTowardSpine hm id v) + 1 = distToSpine hm id v := by
  cases id with
  | row i =>
    simp only [distToSpine, natDist, stepTowardSpine] at hd ⊢; split_ifs with hlt hgt
    · simp only [gridRow_gridVert hm]; omega
    · simp only [gridRow_gridVert hm]; omega
    · omega
  | col j =>
    simp only [distToSpine, natDist, stepTowardSpine] at hd ⊢; split_ifs with hlt hgt
    · simp only [gridCol_gridVert hm]; omega
    · simp only [gridCol_gridVert hm]; omega
    · omega

/-- If `v` sees `spine(id)` despite `S` and `1 ≤ distToSpine v`, then `stepTowardSpine v ∉ S` and
`stepTowardSpine v` also sees `spine(id)` despite `S`. -/
theorem stepTowardSpine_sees {n m : Nat} (hm : 0 < m) (id : SpineId n m)
    {S : Finset (Fin (n * m))} {v : Fin (n * m)} (hsee : SeesSpineDespite hm id S v) (hd : 1 ≤ distToSpine hm id v) :
    stepTowardSpine hm id v ∉ S ∧ SeesSpineDespite hm id S (stepTowardSpine hm id v) := by
  cases id with
  | row i =>
    simp only [distToSpine, natDist] at hd; simp only [stepTowardSpine]; split_ifs with hlt hgt
    · let k₀ : Fin n := ⟨(gridRow hm v).val + 1, by omega⟩
      refine ⟨hsee k₀ (Or.inl ⟨by simp [k₀], by simp [k₀]; omega⟩), fun k hk => ?_⟩
      simp only [gridRow_gridVert hm, gridCol_gridVert hm] at hk ⊢; exact hsee k (Or.inl ⟨by omega, by omega⟩)
    · let k₀ : Fin n := ⟨(gridRow hm v).val - 1, by omega⟩
      refine ⟨hsee k₀ (Or.inr ⟨by simp [k₀]; omega, by simp [k₀]; omega⟩), fun k hk => ?_⟩
      simp only [gridRow_gridVert hm, gridCol_gridVert hm] at hk ⊢; exact hsee k (Or.inr ⟨by omega, by omega⟩)
    · omega
  | col j =>
    simp only [distToSpine, natDist] at hd; simp only [stepTowardSpine]; split_ifs with hlt hgt
    · let k₀ : Fin m := ⟨(gridCol hm v).val + 1, by omega⟩
      refine ⟨hsee k₀ (Or.inl ⟨by simp [k₀], by simp [k₀]; omega⟩), fun k hk => ?_⟩
      simp only [gridRow_gridVert hm, gridCol_gridVert hm] at hk ⊢; exact hsee k (Or.inl ⟨by omega, by omega⟩)
    · let k₀ : Fin m := ⟨(gridCol hm v).val - 1, by omega⟩
      refine ⟨hsee k₀ (Or.inr ⟨by simp [k₀]; omega, by simp [k₀]; omega⟩), fun k hk => ?_⟩
      simp only [gridRow_gridVert hm, gridCol_gridVert hm] at hk ⊢; exact hsee k (Or.inr ⟨by omega, by omega⟩)
    · omega

/-- `spineVerts` is connected inside `spineGraph`. -/
theorem spineVerts_connected {n m : Nat} (hm : 0 < m) (id : SpineId n m) :
    IsConnectedIn (spineGraph n m id) (spineVerts hm id) := by
  cases id with
  | row i =>
    have hstep : ∀ d (a b : Fin m), a.val + d = b.val →
        ReachIn (spineGraph n m (.row i)) (spineVerts hm (.row i)) (gridVert n m i a) (gridVert n m i b) := by
      intro d; induction d with
      | zero =>
        intro a b hab; have : a = b := Fin.ext (by omega); subst this
        exact .refl (by simp [spineVerts, gridRow_gridVert hm])
      | succ d ih =>
        intro a b hab; let a' : Fin m := ⟨a.val + 1, by have := b.isLt; omega⟩
        refine .step (by simp [spineVerts, gridRow_gridVert hm]) ?_ (ih a' b (by simp [a']; omega))
        simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq, gridRow_gridVert hm, gridCol_gridVert hm]
        exact Or.inr (by simp [a', natDist])
    intro u hu v hv; simp only [spineVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [← gridVert_gridRow_gridCol hm u, ← gridVert_gridRow_gridCol hm v, hu, hv]
    by_cases hle : (gridCol hm u).val ≤ (gridCol hm v).val
    · exact hstep ((gridCol hm v).val - (gridCol hm u).val) _ _ (by omega)
    · exact (hstep ((gridCol hm u).val - (gridCol hm v).val) _ _ (by omega)).symm
  | col j =>
    have hstep : ∀ d (a b : Fin n), a.val + d = b.val →
        ReachIn (spineGraph n m (.col j)) (spineVerts hm (.col j)) (gridVert n m a j) (gridVert n m b j) := by
      intro d; induction d with
      | zero =>
        intro a b hab; have : a = b := Fin.ext (by omega); subst this
        exact .refl (by simp [spineVerts, gridCol_gridVert hm])
      | succ d ih =>
        intro a b hab; let a' : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
        refine .step (by simp [spineVerts, gridCol_gridVert hm]) ?_ (ih a' b (by simp [a']; omega))
        simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq, gridRow_gridVert hm, gridCol_gridVert hm]
        exact Or.inr (by simp [a', natDist])
    intro u hu v hv; simp only [spineVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [← gridVert_gridRow_gridCol hm u, ← gridVert_gridRow_gridCol hm v, hu, hv]
    by_cases hle : (gridRow hm u).val ≤ (gridRow hm v).val
    · exact hstep ((gridRow hm v).val - (gridRow hm u).val) _ _ (by omega)
    · exact (hstep ((gridRow hm u).val - (gridRow hm v).val) _ _ (by omega)).symm

/-- Every spine subgraph is connected on all of `Fin (n * m)`. -/
theorem spineGraph_connected {n m : Nat} (hm : 0 < m) (id : SpineId n m) :
    IsConnectedIn (spineGraph n m id) Finset.univ := by
  have hreach_spine : ∀ d (v : Fin (n * m)), distToSpine hm id v = d →
      ∃ w ∈ spineVerts hm id, ReachIn (spineGraph n m id) Finset.univ v w := by
    intro d; induction d with
    | zero => intro v hv; exact ⟨v, (distToSpine_eq_zero_iff hm id v).1 hv, .refl (Finset.mem_univ _)⟩
    | succ d ih =>
      intro v hv; have hd1 : 1 ≤ distToSpine hm id v := (by omega); have hds := distToSpine_stepTowardSpine hm id hd1
      rcases ih (stepTowardSpine hm id v) (by omega) with ⟨w, hw, hr⟩
      exact ⟨w, hw, .step (Finset.mem_univ _) (stepTowardSpine_adj hm id hd1) hr⟩
  intro u _ v _; rcases hreach_spine _ u rfl with ⟨wu, hwu, hru⟩; rcases hreach_spine _ v rfl with ⟨wv, hwv, hrv⟩
  exact hru.trans (((spineVerts_connected hm id wu hwu wv hwv).mono (Finset.subset_univ _)).trans hrv.symm)

/-- Complete `η`-geometry for `Claims 18–21`: when every `s ∈ S` lies at distance `≥ 2` from
`spine(id)`, `η := stepTowardSpine` maps `S'` injectively into `V \ (S' ∪ spine)`, is the unique
neighbor of each `v ∈ S'` in `H[V]`, preserves connectivity of `H[V \ (S'' ∪ η(S''))]` for every
`S'' ⊆ S'`, and gives every `η(v)` a neighbor in `V \ (S' ∪ η(S'))`. -/
theorem spine_eta_spec {n m : Nat} (hm : 0 < m) (id : SpineId n m)
    {S : Finset (Fin (n * m))} (hdist2 : ∀ s ∈ S, 2 ≤ distToSpine hm id s) :
    let V : Finset (Fin (n * m)) :=
      Finset.univ.filter fun v => @decide (SeesSpineDespite hm id S v) (Classical.propDecidable _)
    let S' : Finset (Fin (n * m)) :=
      S.filter fun v => @decide (SeesSpineDespite hm id S v) (Classical.propDecidable _)
    let η := stepTowardSpine hm id
    spineVerts hm id ⊆ V ∧ S' ⊆ V ∧
    (∀ v ∈ S', η v ∈ V ∧ η v ∉ S' ∧ η v ∉ spineVerts hm id) ∧
    (∀ u ∈ S', ∀ v ∈ S', η u = η v → u = v) ∧
    (∀ v ∈ S', ∀ w ∈ V, (spineGraph n m id).adj v w = true ↔ w = η v) ∧
    (∀ S'' ⊆ S', IsConnectedIn (spineGraph n m id) (V \ (S'' ∪ S''.image η))) ∧
    (∀ v ∈ S', ∃ w ∈ V \ (S' ∪ S'.image η), (spineGraph n m id).adj (η v) w = true) := by
  classical
  dsimp only
  let V : Finset (Fin (n * m)) :=
    Finset.univ.filter fun v => @decide (SeesSpineDespite hm id S v) (Classical.propDecidable _)
  let S' : Finset (Fin (n * m)) := S.filter fun v => @decide (SeesSpineDespite hm id S v) (Classical.propDecidable _)
  let η := stepTowardSpine hm id; have hmemV : ∀ v, v ∈ V ↔ SeesSpineDespite hm id S v := fun v => by simp [V]
  have hmemS' : ∀ v, v ∈ S' ↔ v ∈ S ∧ SeesSpineDespite hm id S v := fun v => by simp [S']
  have hspineV : spineVerts hm id ⊆ V := fun v hv => (hmemV v).2 (seesSpineDespite_of_mem_spine hm id S hv)
  have hS'V : S' ⊆ V := fun v hv => (hmemV v).2 ((hmemS' v).1 hv).2
  have hη_mem : ∀ v ∈ S', η v ∈ V ∧ η v ∉ S' ∧ η v ∉ spineVerts hm id := by
    intro v hv; rcases (hmemS' v).1 hv with ⟨hvS, hvSee⟩; have hd2 := hdist2 v hvS
    have hstep := stepTowardSpine_sees hm id hvSee (by omega)
    have hds := distToSpine_stepTowardSpine hm id (v := v) (by omega)
    refine ⟨(hmemV _).2 hstep.2, fun h => hstep.1 ((hmemS' _).1 h).1, fun h => ?_⟩
    have h0 := (distToSpine_eq_zero_iff hm id _).2 h
    change distToSpine hm id (stepTowardSpine hm id v) = 0 at h0; omega
  have hstep_inj : ∀ u v, 1 ≤ distToSpine hm id u → 2 ≤ distToSpine hm id v → η u = η v → u = v := by
    intro u v hdu hdv heq; cases id with
    | row i =>
      simp only [distToSpine, natDist] at hdu hdv; simp only [η, stepTowardSpine] at heq
      split_ifs at heq with h1 h2 h3 h4 h5 h6; all_goals try omega
      · rcases gridVert_injective hm heq with ⟨hr, hc⟩; simp [Fin.ext_iff] at hr
        rw [← gridVert_gridRow_gridCol hm u, ← gridVert_gridRow_gridCol hm v, hc]; congr 1; exact Fin.ext (by omega)
      · rcases gridVert_injective hm heq with ⟨hr, _⟩; simp [Fin.ext_iff] at hr; omega
      · rcases gridVert_injective hm heq with ⟨hr, _⟩; simp [Fin.ext_iff] at hr; omega
      · rcases gridVert_injective hm heq with ⟨hr, hc⟩; simp [Fin.ext_iff] at hr
        rw [← gridVert_gridRow_gridCol hm u, ← gridVert_gridRow_gridCol hm v, hc]; congr 1; exact Fin.ext (by omega)
    | col j =>
      simp only [distToSpine, natDist] at hdu hdv; simp only [η, stepTowardSpine] at heq
      split_ifs at heq with h1 h2 h3 h4 h5 h6; all_goals try omega
      · rcases gridVert_injective hm heq with ⟨hr, hc⟩; simp [Fin.ext_iff] at hc
        rw [← gridVert_gridRow_gridCol hm u, ← gridVert_gridRow_gridCol hm v, hr]; congr 1; exact Fin.ext (by omega)
      · rcases gridVert_injective hm heq with ⟨_, hc⟩; simp [Fin.ext_iff] at hc; omega
      · rcases gridVert_injective hm heq with ⟨_, hc⟩; simp [Fin.ext_iff] at hc; omega
      · rcases gridVert_injective hm heq with ⟨hr, hc⟩; simp [Fin.ext_iff] at hc
        rw [← gridVert_gridRow_gridCol hm u, ← gridVert_gridRow_gridCol hm v, hr]; congr 1; exact Fin.ext (by omega)
  have hη_inj : ∀ u ∈ S', ∀ v ∈ S', η u = η v → u = v := fun u hu v hv heq =>
    hstep_inj u v (by have := hdist2 u ((hmemS' u).1 hu).1; omega) (hdist2 v ((hmemS' v).1 hv).1) heq
  have hstep_not_img : ∀ u, u ∈ V → u ∉ S' → 1 ≤ distToSpine hm id u → η u ∉ S'.image η := fun u _ huS' hdu himg => by
    rcases Finset.mem_image.1 himg with ⟨s, hs, hsu⟩
    exact huS' (hstep_inj u s hdu (hdist2 s ((hmemS' s).1 hs).1) hsu.symm ▸ hs)
  have huniq : ∀ v ∈ S', ∀ w ∈ V, (spineGraph n m id).adj v w = true ↔ w = η v := by
    intro v hv w hw; rcases (hmemS' v).1 hv with ⟨hvS, _⟩; have hwSee := (hmemV w).1 hw; have hd2 := hdist2 v hvS
    constructor
    · intro hadj
      cases id with
      | row i =>
        simp only [distToSpine, natDist] at hd2
        simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq, natDist_eq_one_iff] at hadj
        rcases hadj with ⟨hc, hr | hr⟩ | ⟨hvi, _, _⟩
        · simp only [η, stepTowardSpine]; split_ifs with hlt hgt
          · rw [← gridVert_gridRow_gridCol hm w, ← hc]; congr 1; exact Fin.ext hr.symm
          · exfalso; have hnot := hwSee (gridRow hm v) (Or.inr ⟨by omega, by omega⟩)
            rw [← hc, gridVert_gridRow_gridCol hm v] at hnot; exact hnot hvS
          · omega
        · simp only [η, stepTowardSpine]; split_ifs with hlt hgt
          · exfalso; have hnot := hwSee (gridRow hm v) (Or.inl ⟨by omega, by omega⟩)
            rw [← hc, gridVert_gridRow_gridCol hm v] at hnot; exact hnot hvS
          · rw [← gridVert_gridRow_gridCol hm w, ← hc]; congr 1
            exact Fin.ext (show (gridRow hm w).val = (gridRow hm v).val - 1 by omega)
          · omega
        · have : (gridRow hm v).val = i.val := congrArg Fin.val hvi; omega
      | col j =>
        simp only [distToSpine, natDist] at hd2
        simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq, natDist_eq_one_iff] at hadj
        rcases hadj with ⟨hr, hc | hc⟩ | ⟨hvj, _, _⟩
        · simp only [η, stepTowardSpine]; split_ifs with hlt hgt
          · rw [← gridVert_gridRow_gridCol hm w, ← hr]; congr 1; exact Fin.ext hc.symm
          · exfalso; have hnot := hwSee (gridCol hm v) (Or.inr ⟨by omega, by omega⟩)
            rw [← hr, gridVert_gridRow_gridCol hm v] at hnot; exact hnot hvS
          · omega
        · simp only [η, stepTowardSpine]; split_ifs with hlt hgt
          · exfalso; have hnot := hwSee (gridCol hm v) (Or.inl ⟨by omega, by omega⟩)
            rw [← hr, gridVert_gridRow_gridCol hm v] at hnot; exact hnot hvS
          · rw [← gridVert_gridRow_gridCol hm w, ← hr]; congr 1
            exact Fin.ext (show (gridCol hm w).val = (gridCol hm v).val - 1 by omega)
          · omega
        · have : (gridCol hm v).val = j.val := congrArg Fin.val hvj; omega
    · rintro rfl; exact stepTowardSpine_adj hm id (by omega)
  refine ⟨hspineV, hS'V, hη_mem, hη_inj, huniq, ?_, ?_⟩
  · intro S'' hS''; let U := V \ (S'' ∪ S''.image η)
    have hspU : spineVerts hm id ⊆ U := by
      intro w hw; refine Finset.mem_sdiff.2 ⟨hspineV hw, fun hbad => ?_⟩; rcases Finset.mem_union.1 hbad with h1 | h2
      · have hd2 := hdist2 w ((hmemS' w).1 (hS'' h1)).1; have h0 := (distToSpine_eq_zero_iff hm id w).2 hw; omega
      · rcases Finset.mem_image.1 h2 with ⟨s, hs, rfl⟩; exact (hη_mem s (hS'' hs)).2.2 hw
    have hreach : ∀ d u, distToSpine hm id u = d → u ∈ U →
        ∃ w ∈ spineVerts hm id, ReachIn (spineGraph n m id) U u w := by
      intro d; induction d with
      | zero => intro u hu hU; exact ⟨u, (distToSpine_eq_zero_iff hm id u).1 hu, .refl hU⟩
      | succ d ih =>
        intro u hu hU; have hU' := Finset.mem_sdiff.1 hU; have huSee := (hmemV u).1 hU'.1
        have hd1 : 1 ≤ distToSpine hm id u := (by omega); have hstep := stepTowardSpine_sees hm id huSee hd1
        have hηu_in : η u ∈ U := by
          refine Finset.mem_sdiff.2 ⟨(hmemV _).2 hstep.2, fun hbad => ?_⟩; rcases Finset.mem_union.1 hbad with h1 | h2
          · exact hstep.1 ((hmemS' _).1 (hS'' h1)).1
          · have hu_notS' : u ∉ S' := by
              intro huS'; exact hU'.2 (Finset.mem_union_left _ (by
                rcases Finset.mem_image.1 h2 with ⟨s, hs, hsu⟩
                have heq := hη_inj s (hS'' hs) u huS' hsu; exact heq ▸ hs))
            exact hstep_not_img u hU'.1 hu_notS' hd1 (Finset.image_subset_image hS'' h2)
        have hds := distToSpine_stepTowardSpine hm id hd1
        rcases ih (η u) (by change distToSpine hm id (stepTowardSpine hm id u) = d; omega) hηu_in with ⟨w, hw, hr⟩
        exact ⟨w, hw, .step hU (stepTowardSpine_adj hm id hd1) hr⟩
    intro u hu v hv; rcases hreach _ u rfl hu with ⟨wu, hwu, hru⟩; rcases hreach _ v rfl hv with ⟨wv, hwv, hrv⟩
    exact hru.trans (((spineVerts_connected hm id wu hwu wv hwv).mono hspU).trans hrv.symm)
  · intro v hv; rcases hη_mem v hv with ⟨hηV, hη_notS', hη_notSp⟩
    have hd1 : 1 ≤ distToSpine hm id (η v) := by
      by_contra h0; push Not at h0; exact hη_notSp ((distToSpine_eq_zero_iff hm id _).1 (by omega))
    have hstep := stepTowardSpine_sees hm id ((hmemV _).1 hηV) hd1
    refine ⟨η (η v), Finset.mem_sdiff.2 ⟨(hmemV _).2 hstep.2, fun hbad => (Finset.mem_union.1 hbad).elim
      (fun h1 => hstep.1 ((hmemS' _).1 h1).1) (hstep_not_img (η v) hηV hη_notS' hd1)⟩, stepTowardSpine_adj hm id hd1⟩

/-- **`dist < 2` Negative Control (`NC34`):** On `grid_{3, 3}` with `Grow 1`, vertices `(0, 0)` and
`(2, 0)` lie at distance `1 < 2` from the spine, both see the spine despite `S = {(0,0),(2,0)}`,
yet their `η`-images collide on the spine at `(1, 0)` (breaking injectivity and spine safety). -/
theorem nc_spine_dist_lt_two_eta_collision : let u := gridVert 3 3 ⟨0, by omega⟩ ⟨0, by omega⟩
    let v := gridVert 3 3 ⟨2, by omega⟩ ⟨0, by omega⟩; let id : SpineId 3 3 := .row ⟨1, by omega⟩; u ≠ v ∧
    distToSpine (by omega : 0 < 3) id u = 1 ∧
    distToSpine (by omega : 0 < 3) id v = 1 ∧
    stepTowardSpine (by omega : 0 < 3) id u = stepTowardSpine (by omega : 0 < 3) id v ∧
    stepTowardSpine (by omega : 0 < 3) id u ∈ spineVerts (by omega : 0 < 3) id := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- **`Lemma 12` (Colnet 2024, parametric pure-`ℕ` form):** For `9 ≤ n`, `1 ≤ K`, `1 ≤ c`,
`m ≥ (3 * c + 1) * n`, and any `S ⊆ Fin (n * m)` with `n ≤ K * |S|` and `|S| ≤ c * n`, there is a
spine subgraph `id` of `grid_{n, m}` at distance `≥ 2` from every vertex of `S` such that
`Nat.sqrt n ≤ K * |S'|`, where `S'` consists of the vertices of `S` seeing `spine(id)` despite `S`. -/
theorem lemma12_exists_good_spine {n m K c : Nat} (hn : 9 ≤ n) (hK : 1 ≤ K) (_hc : 1 ≤ c)
    (hm_ge : (3 * c + 1) * n ≤ m) {S : Finset (Fin (n * m))} (hSlb : n ≤ K * S.card) (hSub : S.card ≤ c * n) :
    ∃ id : SpineId n m, (∀ s ∈ S, 2 ≤ distToSpine (by nlinarith : 0 < m) id s) ∧
      Nat.sqrt n ≤ K * (S.filter fun v =>
        @decide (SeesSpineDespite (by nlinarith : 0 < m) id S v) (Classical.propDecidable _)).card := by
  classical
  have hm : 0 < m := (by nlinarith); let I : Finset (Fin n) := S.image (gridRow hm)
  let J : Finset (Fin m) := S.image (gridCol hm)
  have havoid : ∀ {k : Nat} (A : Finset (Fin k)), 3 * A.card < k → ∃ x : Fin k, ∀ a ∈ A, 2 ≤ natDist a.val x.val := by
    intro k A hlt
    let bad : Finset (Fin k) := A.biUnion fun a => Finset.univ.filter fun r : Fin k => natDist r.val a.val ≤ 1
    have hbad_le : bad.card ≤ 3 * A.card := le_trans Finset.card_biUnion_le (finset_sum_le_const A _ 3 fun a _ => by
      let s : Finset (Fin k) := Finset.univ.filter fun r : Fin k => natDist r.val a.val ≤ 1
      have h1 := finset_nat_interval_card_le (s.image Fin.val) (a.val - 1) (a.val + 1) fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨r, hr, rfl⟩
        have hr' : natDist r.val a.val ≤ 1 := (Finset.mem_filter.1 hr).2; unfold natDist at hr'; omega
      rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
      exact le_trans h1 (by omega))
    have hne : (Finset.univ \ bad).Nonempty := by
      rw [← Finset.card_pos]; have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
      have huniv : (Finset.univ : Finset (Fin k)).card = k := (by simp); omega
    rcases hne with ⟨x, hx⟩; refine ⟨x, fun a ha => ?_⟩; by_contra hlt2; push Not at hlt2
    exact (Finset.mem_sdiff.1 hx).2 (Finset.mem_biUnion.2 ⟨a, ha, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [natDist_symm]; omega⟩)
  by_cases hI : I.card < Nat.sqrt n
  · have hsqrt_ge : 3 ≤ Nat.sqrt n := (Nat.le_sqrt).2 (by omega)
    have hsqrt_sq : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n; rcases havoid I (by nlinarith) with ⟨i₀, hi₀⟩
    have hdist2 : ∀ s ∈ S, 2 ≤ distToSpine hm (.row i₀) s := fun s hs => hi₀ _ (Finset.mem_image_of_mem _ hs)
    let S' := S.filter fun v => @decide (SeesSpineDespite hm (.row i₀) S v) (Classical.propDecidable _)
    have hJ_le : J.card ≤ S'.card := le_trans (Finset.card_le_card (show J ⊆ S'.image (gridCol hm) from fun j hj => by
      let colS := S.filter fun s => gridCol hm s = j; rcases Finset.mem_image.1 hj with ⟨s₁, hs₁, rfl⟩
      rcases finset_exists_min colS (distToSpine hm (.row i₀)) ⟨s₁, Finset.mem_filter.2 ⟨hs₁, rfl⟩⟩ with ⟨s₀, hs₀, hmin⟩
      rcases Finset.mem_filter.1 hs₀ with ⟨hs₀S, hs₀c⟩; refine Finset.mem_image.2 ⟨s₀, ?_, hs₀c⟩
      simp only [S', Finset.mem_filter, decide_eq_true_eq]; refine ⟨hs₀S, fun k hk hwS => ?_⟩
      have hle := hmin _ (Finset.mem_filter.2 ⟨hwS, by rw [gridCol_gridVert hm, hs₀c]⟩)
      simp only [distToSpine, gridRow_gridVert hm, natDist] at hle; omega)) Finset.card_image_le
    have hS_le_IJ : S.card ≤ I.card * J.card := by
      have hsub : S ⊆ (I ×ˢ J).image fun p => gridVert n m p.1 p.2 := fun s hs =>
        Finset.mem_image.2 ⟨(gridRow hm s, gridCol hm s),
          Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hs, Finset.mem_image_of_mem _ hs⟩,
          gridVert_gridRow_gridCol hm s⟩
      calc S.card ≤ ((I ×ˢ J).image fun p => gridVert n m p.1 p.2).card := Finset.card_le_card hsub
        _ ≤ (I ×ˢ J).card := Finset.card_image_le
        _ = I.card * J.card := Finset.card_product _ _
    have hsqrt_le : Nat.sqrt n ≤ K * J.card := by
      have h1 : Nat.sqrt n * Nat.sqrt n ≤ K * I.card * J.card :=
        le_trans hsqrt_sq (le_trans hSlb (by rw [mul_assoc]; exact Nat.mul_le_mul_left K hS_le_IJ))
      nlinarith
    exact ⟨.row i₀, hdist2, le_trans hsqrt_le (Nat.mul_le_mul_left K hJ_le)⟩
  · push Not at hI; have hJ_le_S : J.card ≤ S.card := Finset.card_image_le
    rcases havoid J (by nlinarith) with ⟨j₀, hj₀⟩
    have hdist2 : ∀ s ∈ S, 2 ≤ distToSpine hm (.col j₀) s := fun s hs => hj₀ _ (Finset.mem_image_of_mem _ hs)
    let S' := S.filter fun v => @decide (SeesSpineDespite hm (.col j₀) S v) (Classical.propDecidable _)
    have hI_le : I.card ≤ S'.card := le_trans (Finset.card_le_card (show I ⊆ S'.image (gridRow hm) from fun i hi => by
      let rowS := S.filter fun s => gridRow hm s = i; rcases Finset.mem_image.1 hi with ⟨s₁, hs₁, rfl⟩
      rcases finset_exists_min rowS (distToSpine hm (.col j₀)) ⟨s₁, Finset.mem_filter.2 ⟨hs₁, rfl⟩⟩ with ⟨s₀, hs₀, hmin⟩
      rcases Finset.mem_filter.1 hs₀ with ⟨hs₀S, hs₀r⟩; refine Finset.mem_image.2 ⟨s₀, ?_, hs₀r⟩
      simp only [S', Finset.mem_filter, decide_eq_true_eq]; refine ⟨hs₀S, fun k hk hwS => ?_⟩
      have hle := hmin _ (Finset.mem_filter.2 ⟨hwS, by rw [gridRow_gridVert hm, hs₀r]⟩)
      simp only [distToSpine, gridCol_gridVert hm, natDist] at hle; omega)) Finset.card_image_le
    exact ⟨.col j₀, hdist2, le_trans hI (le_trans hI_le (Nat.le_mul_of_pos_left S'.card hK))⟩

/- Helper: any invariant preserved across edges of `G[W]` is preserved along `ReachIn G W`. -/
private theorem reachIn_preserve {N : Nat} {G : UFiniteGraph N} {W : Finset (Fin N)} {P : Fin N → Prop}
    (hstep : ∀ a b, a ∈ W → b ∈ W → G.adj a b = true → P a → P b)
    {u v : Fin N} (hr : ReachIn G W u v) (hu : P u) : P v := by
  induction hr with
  | refl _ => exact hu
  | step ha hadj hbc ih => exact ih (hstep _ _ ha hbc.mem_left hadj hu)

/- Descendant relation of a ranked tree parent map `parent : Fin N → Option (Fin N)`. -/
private inductive ParentDesc {N : Nat} (parent : Fin N → Option (Fin N)) : Fin N → Fin N → Prop where
  | refl (u : Fin N) : ParentDesc parent u u
  | step {u p v : Fin N} : parent u = some p → ParentDesc parent p v → ParentDesc parent u v

/- Centroid theorem: any finite graph whose edges all lie along a ranked rooted-tree parent map
admits a `≤ 1`-vertex `1/2`-balanced separator for every subset `U`. -/
private theorem tree_one_vert_half_sep {N : Nat} (G : UFiniteGraph N)
    (parent : Fin N → Option (Fin N)) (rank : Fin N → Nat) (r₀ : Fin N)
    (hdec : ∀ u p, parent u = some p → rank p < rank u) (hroot : ∀ u, parent u = none → u = r₀)
    (hedges : ∀ u v, G.adj u v = true → parent u = some v ∨ parent v = some u) (U : Finset (Fin N)) :
    ∃ S ⊆ U, S.card ≤ 1 ∧ IsBalancedSep G U S 1 2 := by
  classical
  have hto_root : ∀ u, ParentDesc parent u r₀ := by
    suffices ∀ k u, rank u = k → ParentDesc parent u r₀ from fun u => this (rank u) u rfl
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hu; cases hp : parent u with
      | none => rw [hroot u hp]; exact .refl r₀
      | some p => exact .step hp (ih (rank p) (hu ▸ hdec u p hp) p rfl)
  have hchild : ∀ {u v}, ParentDesc parent u v → u ≠ v → ∃ c, parent c = some v ∧ ParentDesc parent u c := by
    intro u v h; induction h with
    | refl _ => intro hne; exact False.elim (hne rfl)
    | @step a p b hap hpb ih =>
      intro _; by_cases hp : p = b
      · subst hp; exact ⟨a, hap, .refl a⟩
      · rcases ih hp with ⟨c, hcb, hpc⟩; exact ⟨c, hcb, .step hap hpc⟩
  let subU (v : Fin N) : Finset (Fin N) := U.filter fun u => ParentDesc parent u v
  let heavy : Finset (Fin N) := Finset.univ.filter fun v => U.card ≤ 2 * (subU v).card
  have hr₀_mem : r₀ ∈ heavy := by
    have hall : subU r₀ = U := by
      ext u; simp only [subU, Finset.mem_filter, and_iff_left_iff_imp]; intro _; exact hto_root u
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, hall]; omega
  rcases finset_exists_max heavy rank ⟨r₀, hr₀_mem⟩ with ⟨vStar, hvS_mem, hvS_max⟩
  simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and] at hvS_mem
  let S : Finset (Fin N) := U.filter fun u => u = vStar; have hSsub : S ⊆ U := Finset.filter_subset _ _
  have hScard : S.card ≤ 1 := Finset.card_le_one.2 fun a ha b hb => by
    simp only [S, Finset.mem_filter] at ha hb; exact ha.2.trans hb.2.symm
  refine ⟨S, hSsub, hScard, hSsub, fun C hC => ?_⟩
  have hspec := mem_connectedComps_spec hC; rcases hspec.1 with ⟨v₀, hv₀⟩
  have hneS : ∀ w ∈ U \ S, w ≠ vStar := fun w hw heq =>
    (Finset.mem_sdiff.1 hw).2 (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hw).1, heq⟩)
  by_cases hdesc : ParentDesc parent v₀ vStar
  · rcases hchild hdesc (hneS v₀ (hspec.2.1 hv₀)) with ⟨c, hcv, hv₀c⟩
    have hc_not : c ∉ heavy := fun hc => by have := hvS_max c hc; have := hdec c vStar hcv; omega
    simp only [heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hc_not
    have hsub : C ⊆ subU c := fun w hw => Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 (hspec.2.1 hw)).1,
      reachIn_preserve (P := fun a => ParentDesc parent a c) (fun a b _ hb hadj hac => by
        rcases hedges a b hadj with hab | hba
        · cases hac with
          | refl => rw [hab] at hcv; cases hcv; exact False.elim (hneS vStar hb rfl)
          | step hap hpc => rw [hab] at hap; cases hap; exact hpc
        · exact .step hba hac) ((hspec.2.2.1 v₀ hv₀ w hw).mono hspec.2.1) hv₀c⟩
    have := Finset.card_le_card hsub; omega
  · have hsub : C ⊆ U \ subU vStar := fun w hw => Finset.mem_sdiff.2
      ⟨(Finset.mem_sdiff.1 (hspec.2.1 hw)).1, fun hmem =>
        reachIn_preserve (P := fun a => ¬ ParentDesc parent a vStar) (fun a b _ hb hadj hna hbd => by
          rcases hedges a b hadj with hab | hba
          · exact hna (.step hab hbd)
          · cases hbd with
            | refl => exact hneS vStar hb rfl
            | step hbp hpv => rw [hba] at hbp; cases hbp; exact hna hpv)
          ((hspec.2.2.1 v₀ hv₀ w hw).mono hspec.2.1) hdesc (Finset.mem_filter.1 hmem).2⟩
    have hcard : (U \ subU vStar).card + (subU vStar).card = U.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ U)
    have := Finset.card_le_card hsub; omega

/- Every row-spine graph `Grow i` is a tree rooted at `(i, 0)`, hence has `s_{1/2} ≤ 1`. -/
private theorem comb_one_vert_half_sep {n m : Nat} (hm : 0 < m) (i : Fin n) (U : Finset (Fin (n * m))) :
    ∃ S ⊆ U, S.card ≤ 1 ∧ IsBalancedSep (spineGraph n m (.row i)) U S 1 2 := by
  let r₀ : Fin (n * m) := gridVert n m i ⟨0, hm⟩
  let rank (v : Fin (n * m)) : Nat := (gridCol hm v).val + distToSpine hm (.row i) v
  let parent (v : Fin (n * m)) : Option (Fin (n * m)) :=
    if (gridRow hm v).val ≠ i.val then some (stepTowardSpine hm (.row i) v)
    else if h : 0 < (gridCol hm v).val then
      some (gridVert n m i ⟨(gridCol hm v).val - 1, by have := (gridCol hm v).isLt; omega⟩)
    else none
  refine tree_one_vert_half_sep (spineGraph n m (.row i)) parent rank r₀ ?_ ?_ ?_ U
  · intro u p hp; simp only [parent] at hp; split_ifs at hp with hr hc
    · cases hp
      have hpos : 1 ≤ distToSpine hm (.row i) u := by simp only [distToSpine, natDist]; omega
      have hds := distToSpine_stepTowardSpine hm (.row i) hpos
      have hcol : gridCol hm (stepTowardSpine hm (.row i) u) = gridCol hm u := by
        simp only [stepTowardSpine]; split_ifs <;> simp [gridCol_gridVert]
      simp only [rank, hcol]; omega
    · cases hp
      have hdu : distToSpine hm (.row i) u = 0 := by simp only [distToSpine, natDist]; omega
      have hdp : distToSpine hm (.row i)
          (gridVert n m i ⟨(gridCol hm u).val - 1, by have := (gridCol hm u).isLt; omega⟩) = 0 := by
        simp [distToSpine, gridRow_gridVert, natDist]
      simp only [rank, gridCol_gridVert, hdu, hdp]; omega
  · intro u hu; simp only [parent] at hu
    by_cases hr : (gridRow hm u).val ≠ i.val
    · simp [hr] at hu
    · by_cases hc : 0 < (gridCol hm u).val
      · simp [hr, hc] at hu
      · rw [← gridVert_gridRow_gridCol hm u]
        exact congrArg₂ (gridVert n m) (Fin.ext (show (gridRow hm u).val = i.val by omega))
          (Fin.ext (show (gridCol hm u).val = 0 by omega))
  · intro u v hadj; simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq, natDist_eq_one_iff] at hadj
    have hstep_up : ∀ a b : Fin (n * m), gridCol hm a = gridCol hm b →
        (gridRow hm a).val + 1 = (gridRow hm b).val → (gridRow hm a).val < i.val →
        parent a = some b := fun a b hc hr hlt => by
      have hne : (gridRow hm a).val ≠ i.val := (by omega); have hlt' : gridRow hm a < i := hlt
      simp [parent, hne, stepTowardSpine, hlt']
      calc gridVert n m ⟨(gridRow hm a).val + 1, by have := (gridRow hm a).isLt; omega⟩ (gridCol hm a)
          = gridVert n m (gridRow hm b) (gridCol hm b) := congrArg₂ (gridVert n m) (Fin.ext hr) hc
        _ = b := gridVert_gridRow_gridCol hm b
    have hstep_dn : ∀ a b : Fin (n * m), gridCol hm a = gridCol hm b →
        (gridRow hm b).val + 1 = (gridRow hm a).val → i.val < (gridRow hm a).val →
        parent a = some b := fun a b hc hr hgt => by
      have hne : (gridRow hm a).val ≠ i.val := by omega
      have hnot : ¬ gridRow hm a < i := by show ¬ (gridRow hm a).val < i.val; omega
      have hgt' : i < gridRow hm a := hgt; simp [parent, hne, stepTowardSpine, hnot, hgt']
      calc gridVert n m ⟨(gridRow hm a).val - 1, by have := (gridRow hm a).isLt; omega⟩ (gridCol hm a)
          = gridVert n m (gridRow hm b) (gridCol hm b) :=
            congrArg₂ (gridVert n m) (Fin.ext (show (gridRow hm a).val - 1 = (gridRow hm b).val by omega)) hc
        _ = b := gridVert_gridRow_gridCol hm b
    have hstep_sp : ∀ a b : Fin (n * m), gridRow hm a = i → gridRow hm b = i →
        (gridCol hm b).val + 1 = (gridCol hm a).val → parent a = some b := fun a b hai hbi hc => by
      have hr_eq : ¬ (gridRow hm a).val ≠ i.val := by rw [hai]; exact not_not.2 rfl
      simp only [parent, hr_eq, ↓reduceIte, show 0 < (gridCol hm a).val by omega, ↓reduceDIte, Option.some.injEq]
      calc gridVert n m i ⟨(gridCol hm a).val - 1, by have := (gridCol hm a).isLt; omega⟩
          = gridVert n m (gridRow hm b) (gridCol hm b) :=
            congrArg₂ (gridVert n m) hbi.symm (Fin.ext (show (gridCol hm a).val - 1 = (gridCol hm b).val by omega))
        _ = b := gridVert_gridRow_gridCol hm b
    rcases hadj with ⟨hc, hr | hr⟩ | ⟨hui, hvi, hc | hc⟩
    · by_cases hlt : (gridRow hm u).val < i.val
      · exact Or.inl (hstep_up u v hc hr hlt)
      · exact Or.inr (hstep_dn v u hc.symm hr (by omega))
    · by_cases hlt : (gridRow hm v).val < i.val
      · exact Or.inr (hstep_up v u hc.symm hr hlt)
      · exact Or.inl (hstep_dn u v hc hr (by omega))
    · exact Or.inr (hstep_sp v u hvi hui hc)
    · exact Or.inl (hstep_sp u v hui hvi hc)

/-- Every spine subgraph (`Grow i` or `Gcol j`) has a `≤ 1`-vertex `1/2`-balanced separator on
every vertex subset `U ⊆ Fin (n * m)` (hence `s_{2/3} ≤ 1` for every subgraph of a spine). -/
theorem spineGraph_one_vert_half_sep {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (id : SpineId n m) (U : Finset (Fin (n * m))) :
    ∃ S ⊆ U, S.card ≤ 1 ∧ IsBalancedSep (spineGraph n m id) U S 1 2 := by
  cases id with
  | row i => exact comb_one_vert_half_sep hm i U
  | col j =>
    -- Transpose `grid_{n, m} ≃ grid_{m, n}` maps `Gcol j` isomorphically onto `Grow j`.
    let tr : Fin (n * m) → Fin (m * n) := fun v => gridVert m n (gridCol hm v) (gridRow hm v)
    let untr : Fin (m * n) → Fin (n * m) := fun v => gridVert n m (gridCol hn v) (gridRow hn v)
    have htr_inv : ∀ v, untr (tr v) = v := fun v => by simp [tr, untr, gridRow_gridVert, gridCol_gridVert]
    have huntr_inv : ∀ v, tr (untr v) = v := fun v => by simp [tr, untr, gridRow_gridVert, gridCol_gridVert]
    have hadj_iff : ∀ u v, (spineGraph n m (.col j)).adj u v =
        (spineGraph m n (.row j)).adj (tr u) (tr v) := fun u v => by
      simp only [spineGraph, hm, hn, ↓reduceDIte, tr, gridRow_gridVert, gridCol_gridVert]
    rcases comb_one_vert_half_sep hn j (U.image tr) with ⟨S', hS'sub, hS'card, hS'sep⟩; let S := S'.image untr
    have hSsub : S ⊆ U := by
      intro v hv; rcases Finset.mem_image.1 hv with ⟨w, hw, rfl⟩
      rcases Finset.mem_image.1 (hS'sub hw) with ⟨u, hu, rfl⟩; simpa [htr_inv u] using hu
    refine ⟨S, hSsub, le_trans Finset.card_image_le hS'card, hSsub, fun C hC => ?_⟩
    have hspec := mem_connectedComps_spec hC; rcases hspec.1 with ⟨v₀, hv₀⟩
    have hC_img_sub : C.image tr ⊆ U.image tr \ S' := by
      intro w hw; rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; have husd := Finset.mem_sdiff.1 (hspec.2.1 hu)
      refine Finset.mem_sdiff.2 ⟨Finset.mem_image_of_mem _ husd.1, fun hS' => ?_⟩
      exact husd.2 (Finset.mem_image.2 ⟨tr u, hS', htr_inv u⟩)
    have hC_img_conn : IsConnectedIn (spineGraph m n (.row j)) (C.image tr) := by
      have hmap : ∀ u v, ReachIn (spineGraph n m (.col j)) C u v →
          ReachIn (spineGraph m n (.row j)) (C.image tr) (tr u) (tr v) := by
        intro u v hr
        induction hr with
        | refl hw => exact .refl (Finset.mem_image_of_mem _ hw)
        | step hu' hadj _ ih => exact .step (Finset.mem_image_of_mem _ hu') (by rw [← hadj_iff]; exact hadj) ih
      intro a ha b hb; rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩; rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
      exact hmap u v (hspec.2.2.1 u hu v hv)
    have hC_sub_comp : C.image tr ⊆ compOf (spineGraph m n (.row j)) (U.image tr \ S') (tr v₀) :=
      connected_subset_compOf hC_img_sub hC_img_conn (Finset.mem_image_of_mem _ hv₀)
    have hcomp_mem : compOf (spineGraph m n (.row j)) (U.image tr \ S') (tr v₀) ∈
        connectedComps (spineGraph m n (.row j)) (U.image tr \ S') :=
      Finset.mem_image_of_mem _ (hC_img_sub (Finset.mem_image_of_mem _ hv₀))
    have hbal := hS'sep.2 _ hcomp_mem
    have hCcard : (C.image tr).card = C.card :=
      Finset.card_image_of_injective _ fun a b h => by simpa [htr_inv] using congrArg untr h
    have hUcard : (U.image tr).card = U.card :=
      Finset.card_image_of_injective _ fun a b h => by simpa [htr_inv] using congrArg untr h
    have hle := Finset.card_le_card hC_sub_comp; omega

/-! ## Section 4: Positive Graph CNFs, Totalized `SelectSpine_n` (`[Colnet24-E2]`), and `F_n` -/

/-- Canonical positive 2-CNF `F_{G[U]} = ⋀_{u < v, G.adj u v} (u ∨ v)` for graph `G` on `U`. -/
def graphPosCNF {N : Nat} (G : UFiniteGraph N) (U : Finset (Fin N)) : CNF N :=
  (List.finRange N).flatMap fun u =>
    (List.finRange N).filterMap fun v =>
      if u.val < v.val ∧ u ∈ U ∧ v ∈ U ∧ G.adj u v = true then
        some [(u, true), (v, true)]
      else none

/-- Clause membership characterization for `graphPosCNF`. -/
theorem mem_graphPosCNF {N : Nat} (G : UFiniteGraph N) (U : Finset (Fin N)) (c : Clause N) : c ∈ graphPosCNF G U ↔
      ∃ u v : Fin N, u.val < v.val ∧ u ∈ U ∧ v ∈ U ∧ G.adj u v = true ∧ c = [(u, true), (v, true)] := by
  simp only [graphPosCNF, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]; constructor
  · rintro ⟨u, v, hv⟩
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at hv
    exact ⟨u, v, hv.1.1, hv.1.2.1, hv.1.2.2.1, hv.1.2.2.2, hv.2.symm⟩
  · rintro ⟨u, v, hlt, hu, hv, hadj, rfl⟩
    exact ⟨u, v, by simp [hlt, hu, hv, hadj]⟩

/-- Exact evaluation semantics of `graphPosCNF`. -/
theorem evalCNF_graphPosCNF {N : Nat} (G : UFiniteGraph N) (U : Finset (Fin N)) (x : Fin N → Bool) :
    evalCNF (graphPosCNF G U) x = true ↔ ∀ u ∈ U, ∀ v ∈ U, G.adj u v = true → x u = true ∨ x v = true := by
  simp only [evalCNF, List.all_eq_true]; constructor
  · intro h u hu v hv hadj; have hne : u ≠ v := fun heq => by subst heq; rw [G.loopless] at hadj; cases hadj
    by_cases hlt : u.val < v.val
    · have hc := h [(u, true), (v, true)] ((mem_graphPosCNF G U _).2 ⟨u, v, hlt, hu, hv, hadj, rfl⟩)
      simpa [evalClause, evalLit] using hc
    · have hgt : v.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun he => hne (Fin.ext he.symm))
      have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
      have hc := h [(v, true), (u, true)] ((mem_graphPosCNF G U _).2 ⟨v, u, hgt, hv, hu, hadj', rfl⟩)
      simp only [evalClause, List.any_cons, List.any_nil, Bool.or_false, evalLit, Bool.or_eq_true] at hc
      exact hc.symm
  · intro h c hc; rcases (mem_graphPosCNF G U c).1 hc with ⟨u, v, _, hu, hv, hadj, rfl⟩
    simpa [evalClause, evalLit] using h u hu v hv hadj

/-- Primal graph of `graphPosCNF G U` equals `G[U]`. -/
theorem primalGraph_graphPosCNF {N : Nat} (G : UFiniteGraph N) (U : Finset (Fin N)) (u v : Fin N) :
    (primalGraph (graphPosCNF G U)).adj u v = true ↔ u ∈ U ∧ v ∈ U ∧ G.adj u v = true := by
  rw [primalGraph_adj_iff]; constructor
  · rintro ⟨hne, c, hc, hv, hu⟩
    rcases (mem_graphPosCNF G U c).1 hc with ⟨a, b, _, ha, hb, hadj, rfl⟩
    simp only [mem_varsClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hv hu
    rcases hv with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> rcases hu with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact False.elim (hne rfl)
    · exact ⟨hb, ha, by rw [G.symm]; exact hadj⟩
    · exact ⟨ha, hb, hadj⟩
    · exact False.elim (hne rfl)
  · rintro ⟨hu, hv, hadj⟩
    have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
    by_cases hlt : u.val < v.val
    · exact ⟨hne, [(u, true), (v, true)], (mem_graphPosCNF G U _).2 ⟨u, v, hlt, hu, hv, hadj, rfl⟩, by simp, by simp⟩
    · have hgt : v.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun h => hne (Fin.ext h.symm))
      exact ⟨hne, [(v, true), (u, true)],
        (mem_graphPosCNF G U _).2 ⟨v, u, hgt, hv, hu, by rw [G.symm]; exact hadj, rfl⟩,
        by simp, by simp⟩

/-- Variable support of `graphPosCNF G U` consists of non-isolated vertices of `G[U]`. -/
theorem varsCNF_graphPosCNF {N : Nat} (G : UFiniteGraph N) (U : Finset (Fin N)) (u : Fin N) :
    u ∈ varsCNF (graphPosCNF G U) ↔ u ∈ U ∧ ∃ v ∈ U, G.adj u v = true := by
  rw [mem_varsCNF]; constructor
  · rintro ⟨c, hc, hu⟩
    rcases (mem_graphPosCNF G U c).1 hc with ⟨a, b, _, ha, hb, hadj, rfl⟩
    simp only [mem_varsClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hu
    rcases hu with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩; exact ⟨ha, b, hb, hadj⟩; exact ⟨hb, a, ha, by rw [G.symm]; exact hadj⟩
  · rintro ⟨hu, v, hv, hadj⟩
    have hne : u ≠ v := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
    by_cases hlt : u.val < v.val
    · exact ⟨[(u, true), (v, true)], (mem_graphPosCNF G U _).2 ⟨u, v, hlt, hu, hv, hadj, rfl⟩, by simp⟩
    · have hgt : v.val < u.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun h => hne (Fin.ext h.symm))
      exact ⟨[(v, true), (u, true)],
        (mem_graphPosCNF G U _).2 ⟨v, u, hgt, hv, hu, by rw [G.symm]; exact hadj, rfl⟩, by simp⟩

/-- Column count `n' = (12 * ρ + 1) * n` for `Theorem 8`. -/
def nCol (ρ n : Nat) : Nat := (12 * ρ + 1) * n

/-- Number of selector bits `s = Nat.log2 (n + n') + 1` satisfying `n + n' < 2 ^ s`. -/
def selBits (ρ n : Nat) : Nat := Nat.log2 (n + nCol ρ n) + 1

/-- Total variable count `N = 2 * n * n' + s` of `F_n(X, X', Z)`. -/
def fnVars (ρ n : Nat) : Nat := 2 * (n * nCol ρ n) + selBits ρ n

/- Pure-`ℕ` `Nat.log2` upper bound: `m < 2 ^ (Nat.log2 m + 1)`. -/
private theorem lt_two_pow_log2_succ (m : Nat) : m < 2 ^ (Nat.log2 m + 1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [Nat.log2_def]; split_ifs with h2
    · have hsub := ih (m / 2) (by omega); rw [Nat.pow_succ]; omega
    · simp; omega

/- Pure-`ℕ` `Nat.log2` lower bound: `1 ≤ m → 2 ^ Nat.log2 m ≤ m`. -/
private theorem two_pow_log2_le {m : Nat} (hm : 1 ≤ m) : 2 ^ Nat.log2 m ≤ m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [Nat.log2_def]; split_ifs with h2
    · have hsub := ih (m / 2) (by omega) (by omega); rw [Nat.pow_succ]; omega
    · simp; omega

/-- `n + nCol ρ n < 2 ^ selBits ρ n`. -/
theorem lt_two_pow_selBits (ρ n : Nat) : n + nCol ρ n < 2 ^ selBits ρ n := lt_two_pow_log2_succ (n + nCol ρ n)

/-- `2 ^ selBits ρ n ≤ 2 * (n + nCol ρ n)` whenever `1 ≤ n`. -/
theorem two_pow_selBits_le (ρ n : Nat) (hn : 1 ≤ n) : 2 ^ selBits ρ n ≤ 2 * (n + nCol ρ n) := by
  unfold selBits; have hle := two_pow_log2_le (m := n + nCol ρ n) (by omega); rw [Nat.pow_succ]; omega

/-- Variable embedding of the first grid `X` into `Fin (fnVars ρ n)`. -/
def xVar (ρ n : Nat) (v : Fin (n * nCol ρ n)) : Fin (fnVars ρ n) := ⟨v.val, by unfold fnVars; have := v.isLt; omega⟩

/-- Variable embedding of the second grid `X'` into `Fin (fnVars ρ n)`. -/
def x'Var (ρ n : Nat) (v : Fin (n * nCol ρ n)) : Fin (fnVars ρ n) :=
  ⟨n * nCol ρ n + v.val, by unfold fnVars; have := v.isLt; omega⟩

/-- Variable embedding of selector bits `Z` into `Fin (fnVars ρ n)`. -/
def zVar (ρ n : Nat) (j : Fin (selBits ρ n)) : Fin (fnVars ρ n) :=
  ⟨2 * (n * nCol ρ n) + j.val, by unfold fnVars; have := j.isLt; omega⟩

/-- Variable sets `X`, `X'`, and `Z` inside `Fin (fnVars ρ n)`. -/
def xVars (ρ n : Nat) : Finset (Fin (fnVars ρ n)) := Finset.univ.image (xVar ρ n)
/-- Variable set `X'` inside `Fin (fnVars ρ n)`. -/
def x'Vars (ρ n : Nat) : Finset (Fin (fnVars ρ n)) := Finset.univ.image (x'Var ρ n)
/-- Variable set `Z` inside `Fin (fnVars ρ n)`. -/
def zVars (ρ n : Nat) : Finset (Fin (fnVars ρ n)) := Finset.univ.image (zVar ρ n)

/-- Injectivity of `xVar`, `x'Var`, and `zVar`. -/
theorem xVar_inj (ρ n : Nat) : Function.Injective (xVar ρ n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; exact this)
/-- Injectivity of `x'Var`. -/
theorem x'Var_inj (ρ n : Nat) : Function.Injective (x'Var ρ n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [x'Var] at this; omega)
/-- Injectivity of `zVar`. -/
theorem zVar_inj (ρ n : Nat) : Function.Injective (zVar ρ n) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [zVar] at this; omega)

/-- Cardinalities and disjointness of `xVars`, `x'Vars`, `zVars`. -/
theorem fnVars_partition (ρ n : Nat) : (xVars ρ n).card = n * nCol ρ n ∧ (x'Vars ρ n).card = n * nCol ρ n ∧
    (zVars ρ n).card = selBits ρ n ∧ Disjoint (xVars ρ n) (x'Vars ρ n) ∧ Disjoint (xVars ρ n) (zVars ρ n) ∧
    Disjoint (x'Vars ρ n) (zVars ρ n) ∧ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n = Finset.univ := by
  refine ⟨by simp [xVars, Finset.card_image_of_injective _ (xVar_inj ρ n)],
    by simp [x'Vars, Finset.card_image_of_injective _ (x'Var_inj ρ n)],
    by simp [zVars, Finset.card_image_of_injective _ (zVar_inj ρ n)],
    Finset.disjoint_left.2 fun v hv1 hv2 => ?_,
    Finset.disjoint_left.2 fun v hv1 hv2 => ?_,
    Finset.disjoint_left.2 fun v hv1 hv2 => ?_, ?_⟩
  · rcases Finset.mem_image.1 hv1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hv2 with ⟨b, _, h⟩
    have := congrArg Fin.val h; simp [xVar, x'Var] at this; have := a.isLt; omega
  · rcases Finset.mem_image.1 hv1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hv2 with ⟨b, _, h⟩
    have := congrArg Fin.val h; simp [xVar, zVar] at this; have := a.isLt; omega
  · rcases Finset.mem_image.1 hv1 with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hv2 with ⟨b, _, h⟩
    have := congrArg Fin.val h; simp [x'Var, zVar] at this; have := a.isLt; omega
  · ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    by_cases h1 : v.val < n * nCol ρ n
    · exact Or.inl (Or.inl (Finset.mem_image.2 ⟨⟨v.val, h1⟩, Finset.mem_univ _, Fin.ext rfl⟩))
    · by_cases h2 : v.val < 2 * (n * nCol ρ n)
      · exact Or.inl (Or.inr (Finset.mem_image.2 ⟨⟨v.val - n * nCol ρ n, by omega⟩,
          Finset.mem_univ _, Fin.ext (by simp [x'Var]; omega)⟩))
      · exact Or.inr (Finset.mem_image.2 ⟨⟨v.val - 2 * (n * nCol ρ n), by have := v.isLt; unfold fnVars at this; omega⟩,
          Finset.mem_univ _, Fin.ext (by simp [zVar]; omega)⟩)

/-- **Totalized spine indexing (`[Colnet24-E2]`):** maps `0 ≤ k < n` to `Grow k`, `n ≤ k < n + n'`
to `Gcol (k - n)`, and every unused code `k ≥ n + n'` to `Grow 0`. -/
def spineAt {ρ n : Nat} (hn : 1 ≤ n) (k : Nat) : SpineId n (nCol ρ n) :=
  if h1 : k < n then .row ⟨k, h1⟩
  else if h2 : k - n < nCol ρ n then .col ⟨k - n, h2⟩
  else .row ⟨0, hn⟩

/-- Every spine subgraph of `grid_{n, n'}` appears at some code `k < 2 ^ selBits ρ n`. -/
theorem spineAt_surj {ρ n : Nat} (hn : 1 ≤ n) (id : SpineId n (nCol ρ n)) :
    ∃ k < 2 ^ selBits ρ n, spineAt (ρ := ρ) hn k = id := by
  have hlt := lt_two_pow_selBits ρ n
  cases id with
  | row i => exact ⟨i.val, by have := i.isLt; omega, by simp [spineAt, i.isLt]⟩
  | col j =>
    refine ⟨n + j.val, by have := j.isLt; omega, ?_⟩; have hnot : ¬ n + j.val < n := by omega
    have hsub : n + j.val - n = j.val := (by omega); simp [spineAt, hnot, hsub, j.isLt]

/-- Bit `j` of natural number `k` (`true` iff bit `j` is `1`). -/
def bitOfNat (k j : Nat) : Bool := decide ((k / 2 ^ j) % 2 = 1)

/-- Distinct numbers `< 2 ^ s` differ on some bit `j < s`. -/
theorem bitOfNat_inj {s k₁ k₂ : Nat} (h1 : k₁ < 2 ^ s) (h2 : k₂ < 2 ^ s)
    (heq : ∀ j : Fin s, bitOfNat k₁ j.val = bitOfNat k₂ j.val) : k₁ = k₂ := by
  induction s generalizing k₁ k₂ with
  | zero => simp at h1 h2; omega
  | succ s ih =>
    have h0 := heq ⟨0, Nat.zero_lt_succ s⟩; simp only [bitOfNat, Nat.pow_zero, Nat.div_one, decide_eq_decide] at h0
    have hmod : k₁ % 2 = k₂ % 2 := by omega
    have hdiv : k₁ / 2 = k₂ / 2 := ih (by rw [Nat.pow_succ] at h1; omega)
      (by rw [Nat.pow_succ] at h2; omega) fun j => by
      have hj := heq ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
      simp only [bitOfNat, Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hj; exact hj
    omega

/-- Natural code `k < 2 ^ s` encoded by a Boolean assignment `f : Fin s → Bool`. -/
def codeOfBits : {s : Nat} → (Fin s → Bool) → Nat
  | 0, _ => 0
  | s + 1, f => (if f ⟨0, Nat.zero_lt_succ s⟩ then 1 else 0) +
      2 * codeOfBits (fun j : Fin s => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩)

/-- `codeOfBits f < 2 ^ s` and its bits recover `f`. -/
theorem codeOfBits_spec {s : Nat} (f : Fin s → Bool) :
    codeOfBits f < 2 ^ s ∧ ∀ j : Fin s, bitOfNat (codeOfBits f) j.val = f j := by
  induction s with
  | zero => exact ⟨by simp [codeOfBits], fun j => Fin.elim0 j⟩
  | succ s ih =>
    let f' : Fin s → Bool := fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩; rcases ih f' with ⟨hlt', hbits'⟩
    have hsum : codeOfBits f = (if f ⟨0, Nat.zero_lt_succ s⟩ then 1 else 0) + 2 * codeOfBits f' := rfl
    refine ⟨by rw [hsum, Nat.pow_succ]; split_ifs <;> omega, fun j => ?_⟩
    cases hj : j.val with
    | zero =>
      have hj0 : j = ⟨0, Nat.zero_lt_succ s⟩ := Fin.ext hj; subst hj0
      simp only [bitOfNat, Nat.pow_zero, Nat.div_one, hsum]
      cases f ⟨0, Nat.zero_lt_succ s⟩ <;> simp [Nat.add_mod]
    | succ j' =>
      have hjlt : j' < s := by have := j.isLt; omega
      have hdiv : codeOfBits f / 2 = codeOfBits f' := by rw [hsum]; split_ifs <;> omega
      have hfeq : f' ⟨j', hjlt⟩ = f j := by simp only [f']; congr 1; exact Fin.ext hj.symm
      rw [← hfeq, ← hbits' ⟨j', hjlt⟩]; unfold bitOfNat; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv]

/-- Selector guard clause `(w(Z) ≠ k)` falsified exclusively when `x (zVar j) = bitOfNat k j`
for every `j : Fin (selBits ρ n)`. -/
def zNeqClause (ρ n k : Nat) : Clause (fnVars ρ n) :=
  (List.finRange (selBits ρ n)).map fun j => (zVar ρ n j, !bitOfNat k j.val)

/-- Exact evaluation of `zNeqClause`. -/
theorem evalClause_zNeqClause (ρ n k : Nat) (x : Fin (fnVars ρ n) → Bool) : evalClause (zNeqClause ρ n k) x = false ↔
      ∀ j : Fin (selBits ρ n), x (zVar ρ n j) = bitOfNat k j.val := by
  rw [evalClause, Bool.eq_false_iff, Ne, List.any_eq_true]
  simp only [zNeqClause, List.mem_map, List.mem_finRange, true_and, not_exists]; constructor
  · intro h j
    have hj : ¬ evalLit (zVar ρ n j, !bitOfNat k j.val) x = true :=
      fun ht => h (zVar ρ n j, !bitOfNat k j.val) ⟨⟨j, rfl⟩, ht⟩
    cases hxj : x (zVar ρ n j) <;> cases hkj : bitOfNat k j.val <;>
      simp [evalLit, hxj, hkj] at hj ⊢
  · intro h l ⟨⟨j, hjl⟩, hl⟩; subst hjl; rw [evalLit, h j] at hl; cases bitOfNat k j.val <;> simp at hl

/-- Maps all literals of a grid CNF through a variable embedding `emb`. -/
def mapCNF {a b : Nat} (emb : Fin a → Fin b) (F : CNF a) : CNF b := F.map fun c => c.map fun l => (emb l.1, l.2)

/-- Evaluation of `mapCNF`. -/
theorem evalCNF_mapCNF {a b : Nat} (emb : Fin a → Fin b) (F : CNF a) (x : Fin b → Bool) :
    evalCNF (mapCNF emb F) x = evalCNF F (x ∘ emb) := by
  have hcl : ∀ c : Clause a, evalClause (c.map fun l => (emb l.1, l.2)) x = evalClause c (x ∘ emb) := by
    intro c; induction c with
    | nil => rfl
    | cons l r ih =>
      change (evalLit (emb l.1, l.2) x || evalClause (r.map fun l => (emb l.1, l.2)) x) =
        (evalLit l (x ∘ emb) || evalClause r (x ∘ emb))
      rw [ih]; rfl
  induction F with
  | nil => rfl
  | cons c rest ih =>
    change (evalClause (c.map fun l => (emb l.1, l.2)) x && evalCNF (mapCNF emb rest) x) =
      (evalClause c (x ∘ emb) && evalCNF rest (x ∘ emb))
    rw [hcl, ih]

/-- Totalized `SelectSpine_n(emb, Z)` (`[Colnet24-E2]`): clauses `(w(Z) ≠ k) ∨ (u ∨ v)` for all
`k < 2 ^ selBits ρ n` and every edge `{u, v}` of `spineAt hn k`. -/
def selectSpineCNF {ρ n : Nat} (hn : 1 ≤ n) (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)) : CNF (fnVars ρ n) :=
  (List.range (2 ^ selBits ρ n)).flatMap fun k =>
    (mapCNF emb (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k)) Finset.univ)).map
      fun c => zNeqClause ρ n k ++ c

/-- Colnet's Theorem 8 hard CNF `F_n(X, X', Z) = SelectSpine_n(X, Z) ∧ SelectSpine_n(X', Z)`. -/
def hardFnCNF {ρ n : Nat} (hn : 1 ≤ n) : CNF (fnVars ρ n) :=
  selectSpineCNF (ρ := ρ) hn (xVar ρ n) ++ selectSpineCNF (ρ := ρ) hn (x'Var ρ n)

/-- Partial assignment setting all `Z` variables to code `k` and leaving `X, X'` unassigned. -/
def zFullAssign (ρ n k : Nat) : PartialAssign (fnVars ρ n) :=
  fun v =>
    if 2 * (n * nCol ρ n) ≤ v.val then
      some (bitOfNat k (v.val - 2 * (n * nCol ρ n)))
    else none

/-- Domain of `zFullAssign` is `zVars ρ n`. -/
theorem dom_zFullAssign (ρ n k : Nat) : (zFullAssign ρ n k).dom = zVars ρ n := by
  ext v; simp only [PartialAssign.mem_dom, zFullAssign, zVars, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h; split_ifs at h with hge
    · exact ⟨⟨v.val - 2 * (n * nCol ρ n), by have := v.isLt; unfold fnVars at this; omega⟩,
        Fin.ext (by simp [zVar]; omega)⟩
    · simp at h
  · rintro ⟨j, rfl⟩; simp [zVar]

/-- Conditioning `selectSpineCNF` by `zFullAssign ρ n k` (`k < 2 ^ selBits ρ n`) yields the exact
embedded positive 2-CNF of `spineAt hn k`. -/
theorem conditionCNF_selectSpine_zFull {ρ n : Nat} (hn : 1 ≤ n) (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n))
    (hemb : ∀ u, (emb u).val < 2 * (n * nCol ρ n)) {k : Nat} (hk : k < 2 ^ selBits ρ n) :
    (selectSpineCNF (ρ := ρ) hn emb).filterMap (fun c => restrictClause c (zFullAssign ρ n k)) =
      mapCNF emb (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k)) Finset.univ) := by
  have hrestrict_clause : ∀ (k' : Nat) (c : Clause (fnVars ρ n)), (∀ l ∈ c, (zFullAssign ρ n k l.1).isNone = true) →
      k' < 2 ^ selBits ρ n →
      restrictClause (zNeqClause ρ n k' ++ c) (zFullAssign ρ n k) = if k' = k then some c else none := by
    intro k' c hc hk'
    have hnone_sat : ∀ l ∈ c, litSatBy (zFullAssign ρ n k) l = false := fun l hl => by
      have hn' := hc l hl; unfold litSatBy
      cases hz : zFullAssign ρ n k l.1 with | none => rfl | some _ => simp [hz] at hn'
    by_cases hkk : k' = k
    · subst hkk
      have hno_sat : (zNeqClause ρ n k' ++ c).any (litSatBy (zFullAssign ρ n k')) = false := by
        rw [Bool.eq_false_iff]; intro ht; simp only [List.any_eq_true, List.mem_append] at ht
        rcases ht with ⟨l, hl | hl, hsat⟩
        · simp only [zNeqClause, List.mem_map, List.mem_finRange, true_and] at hl; rcases hl with ⟨j, rfl⟩
          simp only [litSatBy, zFullAssign, zVar, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left] at hsat
          cases bitOfNat k' j.val <;> simp at hsat
        · rw [hnone_sat l hl] at hsat; cases hsat
      simp only [restrictClause, hno_sat, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, List.filter_append]
      rw [List.filter_eq_nil_iff.2 fun l hl => by
        simp only [zNeqClause, List.mem_map, List.mem_finRange, true_and] at hl
        rcases hl with ⟨j, rfl⟩; simp [zFullAssign, zVar], List.nil_append, List.filter_eq_self.2 hc]
    · have hdiff : ∃ j : Fin (selBits ρ n), bitOfNat k' j.val ≠ bitOfNat k j.val := by
        by_contra hall; push Not at hall; exact hkk (bitOfNat_inj hk' hk hall)
      rcases hdiff with ⟨j, hj⟩
      have hsat : (zNeqClause ρ n k' ++ c).any (litSatBy (zFullAssign ρ n k)) = true :=
        List.any_eq_true.2 ⟨(zVar ρ n j, !bitOfNat k' j.val),
          List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩), by
            simp only [litSatBy, zFullAssign, zVar, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
            cases h1 : bitOfNat k j.val <;> cases h2 : bitOfNat k' j.val <;> simp [h1, h2] at hj ⊢⟩
      simp [restrictClause, hsat, hkk]
  let block (k' : Nat) := mapCNF emb (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k')) Finset.univ)
  have hfilter_one : ∀ k' < 2 ^ selBits ρ n,
      ((block k').map (fun c => zNeqClause ρ n k' ++ c)).filterMap (fun c => restrictClause c (zFullAssign ρ n k)) =
      if k' = k then block k' else [] := by
    intro k' hk'
    have hall : ∀ c ∈ block k', ∀ l ∈ c, (zFullAssign ρ n k l.1).isNone = true := by
      intro c hc l hl; rcases List.mem_map.1 hc with ⟨c₀, _, rfl⟩; rcases List.mem_map.1 hl with ⟨l₀, _, rfl⟩
      have hlt := hemb l₀.1
      simp only [zFullAssign, show ¬ 2 * (n * nCol ρ n) ≤ (emb l₀.1).val by omega, ↓reduceIte, Option.isNone_none]
    generalize block k' = L at hall ⊢; induction L with
    | nil => split_ifs <;> rfl
    | cons c rest ih =>
      rw [List.map_cons, List.filterMap_cons, hrestrict_clause k' c (hall c (List.mem_cons_self ..)) hk']
      have ihr := ih fun d hd => hall d (List.mem_cons_of_mem _ hd)
      by_cases hkk : k' = k
      · simp only [hkk, ↓reduceIte] at ihr ⊢; rw [ihr]
      · simp only [hkk, ↓reduceIte] at ihr ⊢; exact ihr
  unfold selectSpineCNF; rw [List.filterMap_flatMap]
  suffices ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x < 2 ^ selBits ρ n) → k ∈ L →
      L.flatMap (fun k' => ((block k').map (fun c => zNeqClause ρ n k' ++ c)).filterMap
        (fun c => restrictClause c (zFullAssign ρ n k))) = block k from
    this (List.range (2 ^ selBits ρ n)) List.nodup_range (fun x hx => List.mem_range.1 hx) (List.mem_range.2 hk)
  intro L hnod hlt hkL; induction L with
  | nil => cases hkL
  | cons a r ihr =>
    rw [List.nodup_cons] at hnod; rw [List.flatMap_cons, hfilter_one a (hlt a (List.mem_cons_self ..))]
    by_cases hak : a = k
    · subst hak; simp only [↓reduceIte]
      rw [List.flatMap_eq_nil_iff.2 fun b hb => by
        rw [hfilter_one b (hlt b (List.mem_cons_of_mem _ hb))]; simp [show b ≠ a from fun h => hnod.1 (h ▸ hb)],
        List.append_nil]
    · simp only [hak, ↓reduceIte, List.nil_append]
      exact ihr hnod.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
        ((List.mem_cons.1 hkL).resolve_left (Ne.symm hak))

/-- Exact evaluation of `hardFnCNF` under `zFullAssign ρ n k` (`k < 2 ^ selBits ρ n`). -/
theorem conditionCNF_hardFnCNF_zFull {ρ n : Nat} (hn : 1 ≤ n) {k : Nat} (hk : k < 2 ^ selBits ρ n) :
    conditionCNF (hardFnCNF (ρ := ρ) hn) (zFullAssign ρ n k) =
      mapCNF (xVar ρ n) (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k)) Finset.univ) ++
      mapCNF (x'Var ρ n) (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k)) Finset.univ) := by
  unfold conditionCNF hardFnCNF
  rw [List.filterMap_append,
    conditionCNF_selectSpine_zFull hn (xVar ρ n) (fun u => by simp [xVar]; have := u.isLt; omega) hk,
    conditionCNF_selectSpine_zFull hn (x'Var ρ n) (fun u => by simp [x'Var]; have := u.isLt; omega) hk]
  have hno : [] ∉ mapCNF (xVar ρ n) (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k)) Finset.univ) ++
      mapCNF (x'Var ρ n) (graphPosCNF (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn k)) Finset.univ) := by
    intro hmem; rw [List.mem_append] at hmem
    rcases hmem with hm | hm <;>
      (simp only [mapCNF, List.mem_map] at hm; rcases hm with ⟨c, hc, hnil⟩
       rcases (mem_graphPosCNF _ _ c).1 hc with ⟨_, _, _, _, _, _, rfl⟩; simp at hnil)
  simp [simplifyCNF, hno]

/-- **`[Colnet24-E2]` Unmapped Selector-Code Negative Control (`NC-18`):**
If `SelectSpine_n` omits unused codes `k ≥ n + n'` (instead of totalizing `spineAt`), then at
`ρ = 1, n = 1` (`n + n' = 14 < 16 = 2 ^ 4`), conditioning on selector code `k = 15` collapses the
unmapped formula to `[]` (constant `true`), violating `F_n | (Z = k) = F_H(X) ∧ F_H(X')`. -/
theorem nc_selectSpine_unmapped_code :
    let unmapped : CNF (fnVars 1 1) :=
      (List.range (1 + nCol 1 1)).flatMap fun k =>
        (mapCNF (xVar 1 1) (graphPosCNF (spineGraph 1 (nCol 1 1) (spineAt (ρ := 1) (by omega) k)) Finset.univ)).map
          fun c => zNeqClause 1 1 k ++ c
    1 + nCol 1 1 < 2 ^ selBits 1 1 ∧
    conditionCNF unmapped (zFullAssign 1 1 (2 ^ selBits 1 1 - 1)) = [] := by
  dsimp only; have hlt : 1 + nCol 1 1 < 2 ^ selBits 1 1 := lt_two_pow_selBits 1 1; refine ⟨hlt, ?_⟩
  have hnil : ((List.range (1 + nCol 1 1)).flatMap fun k =>
      (mapCNF (xVar 1 1) (graphPosCNF (spineGraph 1 (nCol 1 1) (spineAt (ρ := 1) (by omega) k)) Finset.univ)).map
        fun c => zNeqClause 1 1 k ++ c).filterMap
        (fun c => restrictClause c (zFullAssign 1 1 (2 ^ selBits 1 1 - 1))) = [] := by
    rw [List.filterMap_flatMap, List.flatMap_eq_nil_iff]; intro k hk; rw [List.mem_range] at hk
    have hne : k ≠ 2 ^ selBits 1 1 - 1 := by omega
    have hdiff : ∃ j : Fin (selBits 1 1), bitOfNat k j.val ≠ bitOfNat (2 ^ selBits 1 1 - 1) j.val := by
      by_contra hall; push Not at hall; exact hne (bitOfNat_inj (by omega) (by omega) hall)
    rcases hdiff with ⟨j, hj⟩; rw [List.filterMap_eq_nil_iff]
    intro c hc; simp only [List.mem_map] at hc; rcases hc with ⟨c₀, _, rfl⟩
    have hsat : (zNeqClause 1 1 k ++ c₀).any (litSatBy (zFullAssign 1 1 (2 ^ selBits 1 1 - 1))) = true := by
      rw [List.any_eq_true]
      refine ⟨(zVar 1 1 j, !bitOfNat k j.val),
        List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩), ?_⟩
      simp only [litSatBy, zFullAssign, zVar, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
      cases h1 : bitOfNat (2 ^ selBits 1 1 - 1) j.val <;>
        cases h2 : bitOfNat k j.val <;> simp [h1, h2] at hj ⊢
    simp [restrictClause, hsat]
  unfold conditionCNF; rw [hnil]; rfl

/-- Explicit threshold `fnThreshold ρ` ensuring `8 * selBits ρ n < n` and `9 ≤ n`. -/
def fnThreshold (ρ : Nat) : Nat := 16 * max 10 (16 * (12 * ρ + 2))

/- Pure-`ℕ` exponential beats cube: `k ^ 3 ≤ 2 ^ k` for all `k ≥ 10`. -/
private theorem cube_le_two_pow {k : Nat} (hk : 10 ≤ k) : k ^ 3 ≤ 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h10 : 10 ≤ k
    · have hk3 := ih h10
      have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by
        have h1 : k ^ 3 = k * k * k := (by ring); have h2 : (k + 1) ^ 3 = k * k * k + 3 * (k * k) + 3 * k + 1 := by ring
        nlinarith
      rw [Nat.pow_succ 2 k]; linarith
    · have hk9 : k = 9 := (by omega); subst hk9; decide

/-- For every `n ≥ fnThreshold ρ`, `8 * selBits ρ n < n`. -/
theorem eight_mul_selBits_lt {ρ n : Nat} (hn : fnThreshold ρ ≤ n) : 8 * selBits ρ n < n := by
  unfold fnThreshold at hn; let t := n / 16; have ht10 : 10 ≤ t := by omega
  have htM : 16 * (12 * ρ + 2) ≤ t := (by omega); have hM_eq : n + nCol ρ n = (12 * ρ + 2) * n := by unfold nCol; ring
  have hM_lt : n + nCol ρ n < 2 ^ t := by
    have h1 : n ≤ 16 * (t + 1) := (by omega); have h2 : (12 * ρ + 2) * n ≤ 16 * (12 * ρ + 2) * (t + 1) := by nlinarith
    have h3 : 16 * (12 * ρ + 2) * (t + 1) ≤ t * (t + 1) := Nat.mul_le_mul_right _ htM
    have h4 : t * (t + 1) < t ^ 3 := (by nlinarith); have h5 : t ^ 3 ≤ 2 ^ t := cube_le_two_pow ht10; omega
  have hlog_lt : Nat.log2 (n + nCol ρ n) < t := by
    by_contra hge; push Not at hge
    have hpow : 2 ^ t ≤ 2 ^ Nat.log2 (n + nCol ρ n) := Nat.pow_le_pow_right (by omega) hge
    have hle := two_pow_log2_le (m := n + nCol ρ n) (by omega); omega
  unfold selBits; omega

/- Helper: in any spine graph with `2 ≤ n * m`, every vertex has a neighbor. -/
private theorem spineGraph_exists_neighbor {n m : Nat} (hm : 0 < m) (h2 : 2 ≤ n * m)
    (id : SpineId n m) (u : Fin (n * m)) : ∃ v : Fin (n * m), (spineGraph n m id).adj u v = true := by
  have ⟨w, hwu⟩ : ∃ w : Fin (n * m), w ≠ u := by
    by_contra hall; push Not at hall
    have hle1 : (Finset.univ : Finset (Fin (n * m))).card ≤ 1 :=
      Finset.card_le_one.2 fun a _ b _ => (hall a).trans (hall b).symm
    simp at hle1; omega
  cases spineGraph_connected hm id u (Finset.mem_univ _) w (Finset.mem_univ _) with
  | refl => exact False.elim (hwu rfl)
  | step _ hadj _ => exact ⟨_, hadj⟩

/-- Primal-graph structure of `hardFnCNF hn` (`2 ≤ n`): contains both embedded grids on `X` and `X'`,
connects every `z ∈ Z` to every `u ∈ X ∪ X'`, makes `Z` a clique, and has no direct `X`-to-`X'` edges. -/
theorem hardFnCNF_primalGraph_spec {ρ n : Nat} (hn : 2 ≤ n) :
    let G := primalGraph (hardFnCNF (ρ := ρ) (by omega : 1 ≤ n))
    varsCNF (hardFnCNF (ρ := ρ) (by omega : 1 ≤ n)) = Finset.univ ∧
    (∀ u v : Fin (n * nCol ρ n), (gridGraph n (nCol ρ n)).adj u v = true →
      G.adj (xVar ρ n u) (xVar ρ n v) = true ∧ G.adj (x'Var ρ n u) (x'Var ρ n v) = true) ∧
    (∀ z ∈ zVars ρ n, ∀ u ∈ xVars ρ n ∪ x'Vars ρ n, G.adj z u = true) ∧
    (∀ z₁ ∈ zVars ρ n, ∀ z₂ ∈ zVars ρ n, z₁ ≠ z₂ → G.adj z₁ z₂ = true) ∧
    (∀ u ∈ xVars ρ n, ∀ v ∈ x'Vars ρ n, G.adj u v = false) := by
  have hn1 : 1 ≤ n := (by omega); have hm : 0 < nCol ρ n := (by unfold nCol; nlinarith)
  have h2M : 2 ≤ n * nCol ρ n := (by nlinarith); have hlt_pow := lt_two_pow_selBits ρ n
  have hclause_sel : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
      (emb = xVar ρ n ∨ emb = x'Var ρ n) → ∀ k < 2 ^ selBits ρ n, ∀ u v : Fin (n * nCol ρ n),
      (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn1 k)).adj u v = true →
      ∃ c ∈ hardFnCNF (ρ := ρ) hn1, (∀ j : Fin (selBits ρ n), zVar ρ n j ∈ varsClause c) ∧
        emb u ∈ varsClause c ∧ emb v ∈ varsClause c := by
    intro emb hsub k hk u v hadj
    rcases (primalGraph_adj_iff _ _ _).1 ((primalGraph_graphPosCNF _ _ u v).2
      ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩) with ⟨_, c₀, hc₀, hv₀, hu₀⟩
    let c := zNeqClause ρ n k ++ c₀.map (fun l => (emb l.1, l.2))
    have hc_in_sel : c ∈ selectSpineCNF (ρ := ρ) hn1 emb := by
      simp only [selectSpineCNF, List.mem_flatMap, List.mem_range, List.mem_map, mapCNF]
      exact ⟨k, hk, c₀.map (fun l => (emb l.1, l.2)), ⟨c₀, hc₀, rfl⟩, rfl⟩
    refine ⟨c, ?_, fun j => (mem_varsClause _ _).2
        ⟨!bitOfNat k j.val, List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩)⟩, ?_, ?_⟩
    · unfold hardFnCNF
      exact hsub.elim (fun h => h ▸ List.mem_append_left _ hc_in_sel) (fun h => h ▸ List.mem_append_right _ hc_in_sel)
    · rcases (mem_varsClause _ _).1 hu₀ with ⟨b, hb⟩
      exact (mem_varsClause _ _).2 ⟨b, List.mem_append_right _ (List.mem_map.2 ⟨(u, b), hb, rfl⟩)⟩
    · rcases (mem_varsClause _ _).1 hv₀ with ⟨b, hb⟩
      exact (mem_varsClause _ _).2 ⟨b, List.mem_append_right _ (List.mem_map.2 ⟨(v, b), hb, rfl⟩)⟩
  have hzu : ∀ z ∈ zVars ρ n, ∀ u ∈ xVars ρ n ∪ x'Vars ρ n,
      (primalGraph (hardFnCNF (ρ := ρ) hn1)).adj z u = true := by
    intro z hz u hu; rcases Finset.mem_image.1 hz with ⟨j, _, rfl⟩
    have hp := fnVars_partition ρ n
    have hne : zVar ρ n j ≠ u := fun h => (Finset.mem_union.1 (h ▸ hu)).elim
      (fun h1 => Finset.disjoint_left.1 hp.2.2.2.2.1 h1 hz) (fun h2 => Finset.disjoint_left.1 hp.2.2.2.2.2.1 h2 hz)
    have hgo : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)), (emb = xVar ρ n ∨ emb = x'Var ρ n) →
        u ∈ Finset.univ.image emb → (primalGraph (hardFnCNF (ρ := ρ) hn1)).adj (zVar ρ n j) u = true := by
      intro emb he hu'; rcases Finset.mem_image.1 hu' with ⟨a, _, rfl⟩
      rcases spineGraph_exists_neighbor hm h2M (spineAt (ρ := ρ) hn1 0) a with ⟨b, hab⟩
      rcases hclause_sel emb he 0 (by omega) a b hab with ⟨c, hc, hzj, hua, _⟩
      exact (primalGraph_adj_iff _ _ _).2 ⟨hne, c, hc, hua, hzj j⟩
    exact (Finset.mem_union.1 hu).elim (hgo (xVar ρ n) (Or.inl rfl)) (hgo (x'Var ρ n) (Or.inr rfl))
  refine ⟨?_, ?_, hzu, ?_, ?_⟩
  · ext v; simp only [Finset.mem_univ, iff_true]; have hp := fnVars_partition ρ n
    have hv : v ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hp.2.2.2.2.2.2]; exact Finset.mem_univ v
    rcases Finset.mem_union.1 hv with hxx | hz
    · have hz0 : zVar ρ n ⟨0, by unfold selBits; omega⟩ ∈ zVars ρ n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rcases (primalGraph_adj_iff _ _ _).1 (hzu _ hz0 v hxx) with ⟨_, c, hc, hv', _⟩
      exact (mem_varsCNF _ _).2 ⟨c, hc, hv'⟩
    · rcases (primalGraph_adj_iff _ _ _).1 (hzu v hz _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, Nat.mul_pos hn1 hm⟩)))) with ⟨_, c, hc, _, hv'⟩
      exact (mem_varsCNF _ _).2 ⟨c, hc, hv'⟩
  · intro u v hadj; rw [gridGraph_adj_iff hm] at hadj
    have hsp : ∃ k < 2 ^ selBits ρ n, (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn1 k)).adj u v = true := by
      rcases hadj with ⟨hr, hc⟩ | ⟨hc, hr⟩
      · refine ⟨n, by omega, ?_⟩
        rw [show spineAt (ρ := ρ) hn1 n = .col ⟨0, hm⟩ by simp [spineAt, hm]]
        simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq]; exact Or.inl ⟨hr, hc⟩
      · refine ⟨0, by omega, ?_⟩
        rw [show spineAt (ρ := ρ) hn1 0 = .row ⟨0, hn1⟩ by simp [spineAt, show 0 < n by omega]]
        simp only [spineGraph, hm, ↓reduceDIte, decide_eq_true_eq]; exact Or.inl ⟨hc, hr⟩
    rcases hsp with ⟨k, hk, hsk⟩
    have hne : u ≠ v := fun h => by subst h; rw [(spineGraph _ _ _).loopless] at hsk; cases hsk
    rcases hclause_sel (xVar ρ n) (Or.inl rfl) k hk u v hsk with ⟨c1, hc1, _, hu1, hv1⟩
    rcases hclause_sel (x'Var ρ n) (Or.inr rfl) k hk u v hsk with ⟨c2, hc2, _, hu2, hv2⟩
    exact ⟨(primalGraph_adj_iff _ _ _).2 ⟨fun h => hne (xVar_inj ρ n h), c1, hc1, hv1, hu1⟩,
           (primalGraph_adj_iff _ _ _).2 ⟨fun h => hne (x'Var_inj ρ n h), c2, hc2, hv2, hu2⟩⟩
  · intro z₁ hz₁ z₂ hz₂ hne; rcases Finset.mem_image.1 hz₁ with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.1 hz₂ with ⟨j₂, _, rfl⟩; let u₀ : Fin (n * nCol ρ n) := ⟨0, Nat.mul_pos hn1 hm⟩
    rcases spineGraph_exists_neighbor hm h2M (spineAt (ρ := ρ) hn1 0) u₀ with ⟨v₀, hv₀⟩
    rcases hclause_sel (xVar ρ n) (Or.inl rfl) 0 (by omega) u₀ v₀ hv₀ with ⟨c, hc, hzj, _, _⟩
    exact (primalGraph_adj_iff _ _ _).2 ⟨hne, c, hc, hzj j₂, hzj j₁⟩
  · intro u hu v hv; by_contra htrue; simp only [Bool.not_eq_false] at htrue
    rcases (primalGraph_adj_iff _ _ _).1 htrue with ⟨_, c, hc, hv', hu'⟩; have hp := fnVars_partition ρ n
    have hvars_sel : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
        c ∈ selectSpineCNF (ρ := ρ) hn1 emb → ∀ w ∈ varsClause c, w ∈ zVars ρ n ∨ w ∈ Finset.univ.image emb := by
      intro emb hsel w hw; simp only [selectSpineCNF, List.mem_flatMap, List.mem_map, mapCNF] at hsel
      rcases hsel with ⟨_, _, _, ⟨_, _, rfl⟩, rfl⟩; rcases (mem_varsClause _ _).1 hw with ⟨_, hb⟩
      exact (List.mem_append.1 hb).elim
        (fun hbz => by simp only [zNeqClause, List.mem_map] at hbz; rcases hbz with ⟨_, _, h⟩; cases h
                       exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        (fun hbx => by simp only [List.mem_map] at hbx; rcases hbx with ⟨_, _, h⟩; cases h
                       exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
    exact (List.mem_append.1 hc).elim
      (fun hc1 => (hvars_sel (xVar ρ n) hc1 v hv').elim (Finset.disjoint_left.1 hp.2.2.2.2.2.1 hv)
        (fun h => Finset.disjoint_left.1 hp.2.2.2.1 h hv))
      (fun hc2 => (hvars_sel (x'Var ρ n) hc2 u hu').elim (Finset.disjoint_left.1 hp.2.2.2.2.1 hu)
        (fun h => Finset.disjoint_left.1 hp.2.2.2.1 hu h))

/-- Treewidth lower bound for `G_{F_n}` (`[Colnet24-E5]`): every tree decomposition `TD` of
`primalGraph (hardFnCNF hn)` (`2 ≤ n`) has `n ≤ 4 * TD.width`. -/
theorem hardFnCNF_treeDecomp_width_lb {ρ n : Nat} (hn : 2 ≤ n)
    (TD : TreeDecomp (primalGraph (hardFnCNF (ρ := ρ) (by omega : 1 ≤ n))) Finset.univ) :
    n ≤ 4 * TD.width := by
  have hspec := hardFnCNF_primalGraph_spec (ρ := ρ) hn; have hm : n ≤ nCol ρ n := by unfold nCol; nlinarith
  let TD_grid : TreeDecomp (gridGraph n (nCol ρ n)) Finset.univ :=
    { numNodes := TD.numNodes, tree := TD.tree, bag := fun t => Finset.univ.filter fun u => xVar ρ n u ∈ TD.bag t
      bag_subset _ := Finset.subset_univ _
      topNode u := TD.topNode (xVar ρ n u)
      topNode_mem u _ := by simp [TD.topNode_mem _ (Finset.mem_univ _)]
      mem_bag_le_topNode u _ t h := TD.mem_bag_le_topNode _ (Finset.mem_univ _) t (Finset.mem_filter.1 h).2
      mem_bag_parent u _ t p h hne hp :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          TD.mem_bag_parent _ (Finset.mem_univ _) t p (Finset.mem_filter.1 h).2 hne hp⟩
      cover_edges u _ v _ hadj := by
        rcases TD.cover_edges (xVar ρ n u) (Finset.mem_univ _) (xVar ρ n v) (Finset.mem_univ _)
          (hspec.2.1 u v hadj).1 with ⟨t, hu, hv⟩
        exact ⟨t, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩ }
  have hw_le : TD_grid.width ≤ TD.width := Finset.sup_le fun t _ => by
    have hsub : (TD_grid.bag t).image (xVar ρ n) ⊆ TD.bag t := by
      intro w hw; rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 hu).2
    calc (TD_grid.bag t).card = ((TD_grid.bag t).image (xVar ρ n)).card :=
          (Finset.card_image_of_injective _ (xVar_inj ρ n)).symm
      _ ≤ (TD.bag t).card := Finset.card_le_card hsub
      _ ≤ TD.width := TD.card_bag_le_width t
  have hlb := grid_treeDecomp_width_lb (by omega : 1 ≤ n) hm TD_grid; omega

/- Helper: any edge inside `xVars` or `x'Vars` of `primalGraph (hardFnCNF hn)` is a grid edge. -/
private theorem hardFnCNF_adj_emb_le_grid {ρ n : Nat} (hn : 1 ≤ n) (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n))
    (hemb : emb = xVar ρ n ∨ emb = x'Var ρ n) {a b : Fin (n * nCol ρ n)}
    (hadj : (primalGraph (hardFnCNF (ρ := ρ) hn)).adj (emb a) (emb b) = true) :
    (gridGraph n (nCol ρ n)).adj a b = true := by
  have hpart := fnVars_partition ρ n
  have hinj : Function.Injective emb := by rcases hemb with rfl | rfl; exact xVar_inj ρ n; exact x'Var_inj ρ n
  have hno_z : ∀ u, emb u ∉ zVars ρ n := fun u hz => by
    rcases hemb with rfl | rfl
    · exact Finset.disjoint_left.1 hpart.2.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hz
    · exact Finset.disjoint_left.1 hpart.2.2.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hz
  have hno_other : ∀ {emb' : Fin (n * nCol ρ n) → Fin (fnVars ρ n)},
      (emb = xVar ρ n ∧ emb' = x'Var ρ n ∨ emb = x'Var ρ n ∧ emb' = xVar ρ n) →
      ∀ u v, emb u ≠ emb' v := by
    intro emb' hpair u v heq; rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Finset.disjoint_left.1 hpart.2.2.2.1
        (Finset.mem_image_of_mem _ (Finset.mem_univ u)) (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v))
    · exact Finset.disjoint_left.1 hpart.2.2.2.1
        (heq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ v)) (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  rw [primalGraph_adj_iff] at hadj; rcases hadj with ⟨hne, c, hc, hvb, hua⟩
  unfold hardFnCNF at hc; rw [List.mem_append] at hc
  have hfrom_sel : ∀ (emb' : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
      c ∈ selectSpineCNF (ρ := ρ) hn emb' → emb' = xVar ρ n ∨ emb' = x'Var ρ n →
      (gridGraph n (nCol ρ n)).adj a b = true := by
    intro emb' hsel hemb'; simp only [selectSpineCNF, List.mem_flatMap, List.mem_map, mapCNF] at hsel
    rcases hsel with ⟨k, _, _, ⟨c₀, hc₀, rfl⟩, rfl⟩
    rcases (mem_graphPosCNF _ _ c₀).1 hc₀ with ⟨p, q, _, _, _, hsp, rfl⟩
    have hextract : ∀ u, emb u ∈ varsClause (zNeqClause ρ n k ++ [(emb' p, true), (emb' q, true)]) →
        emb u = emb' p ∨ emb u = emb' q := by
      intro u hu; rw [mem_varsClause] at hu; rcases hu with ⟨pol, hmem⟩; rw [List.mem_append] at hmem
      rcases hmem with hz | hx
      · simp only [zNeqClause, List.mem_map] at hz; rcases hz with ⟨j, _, heq⟩
        have hvu : emb u = zVar ρ n j := (Prod.mk.inj heq).1.symm
        exact False.elim (hno_z u (hvu ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx
        rcases hx with ⟨h1, _⟩ | ⟨h1, _⟩; exact Or.inl h1; exact Or.inr h1
    have ha' := hextract a hua; have hb' := hextract b hvb
    by_cases hsame : emb' = emb
    · subst hsame; rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact False.elim (hne (h1.trans h2.symm))
      · rw [hinj h1, hinj h2]; exact spineGraph_le_gridGraph _ p q hsp
      · rw [hinj h1, hinj h2, (gridGraph _ _).symm]; exact spineGraph_le_gridGraph _ p q hsp
      · exact False.elim (hne (h1.trans h2.symm))
    · have hpair : emb = xVar ρ n ∧ emb' = x'Var ρ n ∨ emb = x'Var ρ n ∧ emb' = xVar ρ n := by
        rcases hemb with rfl | rfl <;> rcases hemb' with rfl | rfl <;> simp_all
      rcases ha' with h1 | h1 <;> exact False.elim (hno_other hpair a _ h1)
  rcases hc with h1 | h2; exact hfrom_sel (xVar ρ n) h1 (Or.inl rfl); exact hfrom_sel (x'Var ρ n) h2 (Or.inr rfl)

/-- Treewidth upper bound for `G_{F_n}` (`[Colnet24-E5]`): there exists a tree decomposition `TD`
of `primalGraph (hardFnCNF hn)` of width `≤ n + 1 + selBits ρ n`. -/
theorem hardFnCNF_treeDecomp_width_ub {ρ n : Nat} (hn : 2 ≤ n) :
    ∃ TD : TreeDecomp (primalGraph (hardFnCNF (ρ := ρ) (by omega : 1 ≤ n))) Finset.univ,
      TD.width ≤ n + 1 + selBits ρ n := by
  have hn1 : 1 ≤ n := (by omega); have hm1 : 1 ≤ nCol ρ n := by unfold nCol; nlinarith
  have hspec := hardFnCNF_primalGraph_spec (ρ := ρ) hn; have hpart := fnVars_partition ρ n; let M := n * nCol ρ n
  have hMpos : 0 < M := Nat.mul_pos hn1 hm1; let gp := gridPathDecomp hn1 hm1
  let tr : RootedTree (2 * M) :=
    { pos := by omega
      parent := fun t => if h : t.val = 0 then none else some ⟨t.val - 1, by have := t.isLt; omega⟩
      root_none := by simp
      nonroot_parent := fun t ht =>
        ⟨⟨t.val - 1, by have := t.isLt; omega⟩, by simp [ht], show t.val - 1 < t.val by omega⟩ }
  have hdesc_iff : ∀ (a b : Fin (2 * M)), b.val ≤ a.val → tr.IsDescendantOf a b := by
    intro a b hba
    suffices ∀ d (a b : Fin (2 * M)), b.val + d = a.val → tr.IsDescendantOf a b from
      this (a.val - b.val) a b (by omega)
    intro d; induction d with
    | zero => intro a b hab; have : a = b := Fin.ext (by omega); subst this; exact .refl _
    | succ d ih =>
      intro a b hab
      exact .step (by simp [tr, show a.val ≠ 0 by omega])
        (ih ⟨a.val - 1, by have := a.isLt; omega⟩ b (show b.val + d = a.val - 1 by omega))
  let bagFn (t : Fin (2 * M)) : Finset (Fin (fnVars ρ n)) := zVars ρ n ∪
    if h : t.val < M then (gp.bag ⟨t.val, h⟩).image (xVar ρ n)
    else (gp.bag ⟨t.val - M, show t.val - M < M by have : t.val < 2 * M := t.isLt; omega⟩).image (x'Var ρ n)
  let topFn (v : Fin (fnVars ρ n)) : Fin (2 * M) :=
    if h1 : v.val < M then
      ⟨(gp.topNode ⟨v.val, h1⟩).val, by have hlt : (gp.topNode ⟨v.val, h1⟩).val < M := (gp.topNode _).isLt; omega⟩
    else if h2 : v.val < 2 * M then
      ⟨M + (gp.topNode ⟨v.val - M, by omega⟩).val,
        by have hlt : (gp.topNode ⟨v.val - M, by omega⟩).val < M := (gp.topNode _).isLt; omega⟩
    else ⟨0, by omega⟩
  have hno_xz : ∀ a : Fin M, xVar ρ n a ∉ zVars ρ n := fun a h =>
    Finset.disjoint_left.1 hpart.2.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
  have hno_x'z : ∀ a : Fin M, x'Var ρ n a ∉ zVars ρ n := fun a h =>
    Finset.disjoint_left.1 hpart.2.2.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) h
  have hno_xx' : ∀ (a : Fin M) (s : Finset (Fin M)), xVar ρ n a ∉ s.image (x'Var ρ n) := fun a s h => by
    rcases Finset.mem_image.1 h with ⟨b, _, heq⟩
    exact Finset.disjoint_left.1 hpart.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hno_x'x : ∀ (a : Fin M) (s : Finset (Fin M)), x'Var ρ n a ∉ s.image (xVar ρ n) := fun a s h => by
    rcases Finset.mem_image.1 h with ⟨b, _, heq⟩
    exact Finset.disjoint_left.1 hpart.2.2.2.1 (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ b))
      (Finset.mem_image_of_mem _ (Finset.mem_univ a))
  let TD : TreeDecomp (primalGraph (hardFnCNF (ρ := ρ) hn1)) Finset.univ :=
    { numNodes := 2 * M, tree := tr, bag := bagFn, bag_subset := fun _ => Finset.subset_univ _, topNode := topFn
      topNode_mem := fun v _ => by
        by_cases h1 : v.val < M
        · have hv : v = xVar ρ n ⟨v.val, h1⟩ := Fin.ext rfl
          have htlt : (gp.topNode ⟨v.val, h1⟩).val < M := (gp.topNode ⟨v.val, h1⟩).isLt
          simp only [bagFn, topFn, h1, ↓reduceDIte, htlt, Finset.mem_union]
          exact Or.inr (Finset.mem_image.2 ⟨⟨v.val, h1⟩, gp.topNode_mem _ (Finset.mem_univ _), hv.symm⟩)
        · by_cases h2 : v.val < 2 * M
          · have hv : v = x'Var ρ n ⟨v.val - M, by omega⟩ := Fin.ext (by simp [x'Var, M]; omega)
            have htge : ¬ M + (gp.topNode ⟨v.val - M, by omega⟩).val < M := by omega
            simp only [bagFn, topFn, h1, h2, ↓reduceDIte, htge, Finset.mem_union]
            exact Or.inr (Finset.mem_image.2 ⟨⟨v.val - M, by omega⟩, by
              simpa [Nat.add_sub_cancel_left] using gp.topNode_mem ⟨v.val - M, by omega⟩ (Finset.mem_univ _), hv.symm⟩)
          · simp only [bagFn, topFn, h1, h2, ↓reduceDIte, Finset.mem_union]
            exact Or.inl (Finset.mem_image.2 ⟨⟨v.val - 2 * M, by have := v.isLt; unfold fnVars at this; omega⟩,
              Finset.mem_univ _, Fin.ext (by simp [zVar, M]; omega)⟩)
      mem_bag_le_topNode := fun v _ t hvt => by
        apply hdesc_iff; by_cases h1 : v.val < M
        · have hv : v = xVar ρ n ⟨v.val, h1⟩ := Fin.ext rfl; simp only [bagFn, Finset.mem_union] at hvt
          rcases hvt with hvz | hvg
          · exact False.elim (hno_xz ⟨v.val, h1⟩ (hv ▸ hvz))
          · split_ifs at hvg with htlt
            · rcases Finset.mem_image.1 hvg with ⟨a, ha, haeq⟩; rw [xVar_inj ρ n (haeq.trans hv)] at ha
              simp only [topFn, h1, ↓reduceDIte]
              exact (gp.mem_bag_le_topNode _ (Finset.mem_univ _) ⟨t.val, htlt⟩ ha).val_le
            · exact False.elim (hno_xx' ⟨v.val, h1⟩ _ (hv ▸ hvg))
        · by_cases h2 : v.val < 2 * M
          · have hv : v = x'Var ρ n ⟨v.val - M, by omega⟩ := Fin.ext (by simp [x'Var, M]; omega)
            simp only [bagFn, Finset.mem_union] at hvt; rcases hvt with hvz | hvg
            · exact False.elim (hno_x'z ⟨v.val - M, by omega⟩ (hv ▸ hvz))
            · split_ifs at hvg with htlt
              · exact False.elim (hno_x'x ⟨v.val - M, by omega⟩ _ (hv ▸ hvg))
              · rcases Finset.mem_image.1 hvg with ⟨a, ha, haeq⟩; rw [x'Var_inj ρ n (haeq.trans hv)] at ha
                have hle : (gp.topNode ⟨v.val - M, by omega⟩).val ≤ t.val - M :=
                  (gp.mem_bag_le_topNode _ (Finset.mem_univ _)
                    ⟨t.val - M, show t.val - M < M by have : t.val < 2 * M := t.isLt; omega⟩ ha).val_le
                simp only [topFn, h1, h2, ↓reduceDIte]; omega
          · simp only [topFn, h1, h2, ↓reduceDIte]; omega
      mem_bag_parent := fun v _ t p hvt hne hp => by
        by_cases ht0 : t.val = 0
        · simp [tr, ht0] at hp
        · simp only [tr, ht0, ↓reduceDIte, Option.some.injEq] at hp; subst hp
          by_cases h1 : v.val < M
          · have hv : v = xVar ρ n ⟨v.val, h1⟩ := Fin.ext rfl; simp only [bagFn, Finset.mem_union] at hvt ⊢
            rcases hvt with hvz | hvg
            · exact Or.inl hvz
            · split_ifs at hvg with htlt
              · rcases Finset.mem_image.1 hvg with ⟨a, ha, haeq⟩; rw [xVar_inj ρ n (haeq.trans hv)] at ha
                have hptlt : t.val - 1 < M := (by omega); simp only [hptlt, ↓reduceDIte]
                have hne_g : (⟨t.val, htlt⟩ : Fin gp.numNodes) ≠ gp.topNode ⟨v.val, h1⟩ := fun heq =>
                  hne (Fin.ext (by simp [topFn, h1]; exact congrArg Fin.val heq))
                exact Or.inr (Finset.mem_image.2 ⟨⟨v.val, h1⟩, gp.mem_bag_parent _ (Finset.mem_univ _) _ _ ha hne_g
                  (by simp [gp, gridPathDecomp, ht0]), hv.symm⟩)
              · exact False.elim (hno_xx' ⟨v.val, h1⟩ _ (hv ▸ hvg))
          · by_cases h2 : v.val < 2 * M
            · have hv : v = x'Var ρ n ⟨v.val - M, by omega⟩ := Fin.ext (by simp [x'Var, M]; omega)
              simp only [bagFn, Finset.mem_union] at hvt ⊢; rcases hvt with hvz | hvg
              · exact Or.inl hvz
              · split_ifs at hvg with htlt
                · exact False.elim (hno_x'x ⟨v.val - M, by omega⟩ _ (hv ▸ hvg))
                · rcases Finset.mem_image.1 hvg with ⟨a, ha, haeq⟩; rw [x'Var_inj ρ n (haeq.trans hv)] at ha
                  have htlt2 : t.val < 2 * M := t.isLt
                  have hne_g : (⟨t.val - M, show t.val - M < M by omega⟩ : Fin gp.numNodes) ≠
                      gp.topNode ⟨v.val - M, by omega⟩ := fun heq => hne (Fin.ext (by
                    simp only [topFn, h1, h2, ↓reduceDIte]; have := congrArg Fin.val heq; simp at this; omega))
                  have hgtM : M < t.val := by
                    by_contra hleM; have htM : t.val = M := by omega
                    have ha0 : (gp.topNode ⟨v.val - M, by omega⟩).val ≤ t.val - M :=
                      (gp.mem_bag_le_topNode _ (Finset.mem_univ _) ⟨t.val - M, show t.val - M < M by omega⟩ ha).val_le
                    exact hne_g (Fin.ext (by simp [htM]; omega))
                  have hptge : ¬ t.val - 1 < M := (by omega); simp only [hptge, ↓reduceDIte]
                  exact Or.inr (Finset.mem_image.2 ⟨⟨v.val - M, by omega⟩,
                    gp.mem_bag_parent _ (Finset.mem_univ _) _ _ ha hne_g
                    (by simp only [gp, gridPathDecomp, show t.val - M ≠ 0 by omega, ↓reduceDIte, Option.some.injEq]
                        exact Fin.ext (show t.val - M - 1 = t.val - 1 - M by omega)), hv.symm⟩)
            · simp only [bagFn, Finset.mem_union]
              exact Or.inl (Finset.mem_image.2 ⟨⟨v.val - 2 * M, by have := v.isLt; unfold fnVars at this; omega⟩,
                Finset.mem_univ _, Fin.ext (by simp [zVar, M]; omega)⟩)
      cover_edges := fun u _ v _ hadj => by
        have hbagX : ∀ (t : Fin M) (a : Fin M), a ∈ gp.bag t →
            xVar ρ n a ∈ bagFn ⟨t.val, by have := t.isLt; omega⟩ := fun t a ha => by
          simp only [bagFn, t.isLt, ↓reduceDIte, Finset.mem_union]; exact Or.inr (Finset.mem_image_of_mem _ ha)
        have hbagX' : ∀ (t : Fin M) (a : Fin M), a ∈ gp.bag t →
            x'Var ρ n a ∈ bagFn ⟨M + t.val, by have := t.isLt; omega⟩ := fun t a ha => by
          have hge : ¬ M + t.val < M := (by omega); simp only [bagFn, hge, ↓reduceDIte, Finset.mem_union]
          have hsub : (⟨M + t.val - M, show M + t.val - M < M by have := t.isLt; omega⟩ : Fin gp.numNodes) = t :=
            Fin.ext (Nat.add_sub_cancel_left M t.val)
          exact Or.inr (Finset.mem_image_of_mem _ (hsub.symm ▸ ha))
        have htop_in : ∀ w : Fin (fnVars ρ n), w ∈ bagFn (topFn w) := fun w => by
          by_cases h1 : w.val < M
          · have hw : w = xVar ρ n ⟨w.val, h1⟩ := Fin.ext rfl
            simpa [topFn, h1, ← hw] using
              hbagX (gp.topNode ⟨w.val, h1⟩) ⟨w.val, h1⟩ (gp.topNode_mem _ (Finset.mem_univ _))
          · by_cases h2 : w.val < 2 * M
            · have hw : w = x'Var ρ n ⟨w.val - M, by omega⟩ := Fin.ext (by simp [x'Var, M]; omega)
              simpa [topFn, h1, h2, ← hw] using
                hbagX' (gp.topNode ⟨w.val - M, by omega⟩) ⟨w.val - M, by omega⟩ (gp.topNode_mem _ (Finset.mem_univ _))
            · exact Finset.mem_union_left _ (Finset.mem_image.2
                ⟨⟨w.val - 2 * M, by have := w.isLt; unfold fnVars at this; omega⟩,
                  Finset.mem_univ _, Fin.ext (by simp [zVar, M]; omega)⟩)
        by_cases huZ : u ∈ zVars ρ n
        · exact ⟨topFn v, Finset.mem_union_left _ huZ, htop_in v⟩
        · by_cases hvZ : v ∈ zVars ρ n
          · exact ⟨topFn u, htop_in u, Finset.mem_union_left _ hvZ⟩
          · have hnonZ : ∀ w, w ∉ zVars ρ n → w ∈ xVars ρ n ∨ w ∈ x'Vars ρ n := fun w hw => by
              have ha : w ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hpart.2.2.2.2.2.2]; exact Finset.mem_univ _
              rcases Finset.mem_union.1 ha with h | h; exact Finset.mem_union.1 h; exact False.elim (hw h)
            rcases hnonZ u huZ with huX | huX' <;> rcases hnonZ v hvZ with hvX | hvX'
            · rcases Finset.mem_image.1 huX with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hvX with ⟨b, _, rfl⟩
              rcases gp.cover_edges a (Finset.mem_univ _) b (Finset.mem_univ _)
                (hardFnCNF_adj_emb_le_grid hn1 (xVar ρ n) (Or.inl rfl) hadj) with ⟨t, ha, hb⟩
              have hlt : t.val < M := t.isLt; exact ⟨⟨t.val, by omega⟩, hbagX t a ha, hbagX t b hb⟩
            · have hf := hspec.2.2.2.2 u huX v hvX'; rw [hadj] at hf; cases hf
            · have hf := hspec.2.2.2.2 v hvX u huX'; rw [(primalGraph _).symm, hadj] at hf; cases hf
            · rcases Finset.mem_image.1 huX' with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hvX' with ⟨b, _, rfl⟩
              rcases gp.cover_edges a (Finset.mem_univ _) b (Finset.mem_univ _)
                (hardFnCNF_adj_emb_le_grid hn1 (x'Var ρ n) (Or.inr rfl) hadj) with ⟨t, ha, hb⟩
              have hlt : t.val < M := t.isLt; exact ⟨⟨M + t.val, by omega⟩, hbagX' t a ha, hbagX' t b hb⟩ }
  refine ⟨TD, Finset.sup_le fun t _ => ?_⟩; have hzcard := hpart.2.2.1; have hgw := gridPathDecomp_width_le hn1 hm1
  show (bagFn t).card ≤ n + 1 + selBits ρ n; unfold bagFn; have htl : t.val < 2 * M := t.isLt
  have h1 : ∀ t' : Fin gp.numNodes, ∀ emb : Fin M → Fin (fnVars ρ n), ((gp.bag t').image emb).card ≤ n + 1 :=
    fun t' _ => le_trans Finset.card_image_le (le_trans (gp.card_bag_le_width t') hgw)
  split_ifs with htlt
  · exact le_trans (Finset.card_union_le _ _) (by have := h1 ⟨t.val, htlt⟩ (xVar ρ n); omega)
  · exact le_trans (Finset.card_union_le _ _)
      (by have := h1 ⟨t.val - M, show t.val - M < M by omega⟩ (x'Var ρ n); omega)

/-! ## Section 5: `Lemma 13` — Universal Polynomial Upper Bound for Bare `Compile_d(F_n)` -/

/- Monotonicity of `nodes.length` across any `CompileRun` (no `StateSound` required). -/
private theorem compileRun_nodes_length_le {N : Nat} {cfg : CompileConfig N}
    {F : CNF N} {S : Finset (Fin N)} {st stOut : CompilerState N} {out : Nat}
    (hrun : CompileRun cfg F S st out stOut) : st.nodes.length ≤ stOut.nodes.length := by
  have hwb : ∀ (s : CompilerState N) (τ : Term N) (i : Nat),
      s.nodes.length ≤ (wrapBackbone s τ i).2.nodes.length := fun s τ i => by
    cases τ with
    | nil => simp [wrapBackbone]
    | cons l r =>
      suffices ∀ (ns : List (DecDNNFNode N)) (t : Term N), ns.length ≤ (appendTermLits ns t).2.length by
        have h1 := this s.nodes (l :: r); simp [wrapBackbone]; omega
      intro ns t; induction t generalizing ns with
      | nil => simp [appendTermLits]
      | cons a rest ih =>
        rcases a with ⟨v, pos⟩; have h1 := ih (ns ++ [if pos then .dec v 0 1 else .dec v 1 0])
        simp only [appendTermLits, List.length_append, List.length_singleton] at h1 ⊢; omega
  have hfin : ∀ (s : CompilerState N) (nd : DecDNNFNode N) (τ : Term N) (F' : CNF N),
      s.nodes.length ≤ (finalizeNode s nd τ F').2.nodes.length := fun s nd τ F' => by
    simp only [finalizeNode, CompilerState.addCache]; have h1 := hwb (s.pushNode nd).2 τ (s.pushNode nd).1
    simp only [CompilerState.pushNode, List.length_append, List.length_singleton] at h1 ⊢; omega
  exact @CompileRun.rec N cfg (fun _ _ s _ s' _ => s.nodes.length ≤ s'.nodes.length)
    (fun _ s _ s' _ => s.nodes.length ≤ s'.nodes.length)
    (fun _ _ => Nat.le_refl _) (fun _ => hwb _ _ _) (fun _ _ _ _ => hwb _ _ _)
    (fun _ _ _ _ _ _ _ _ ih => le_trans ih (hfin _ _ _ _))
    (fun _ _ _ _ _ _ _ _ _ ih1 ih2 => le_trans ih1 (le_trans ih2 (hfin _ _ _ _)))
    (fun _ => Nat.le_refl _) (fun _ _ ih1 ih2 => le_trans ih1 ih2)
    F S st out stOut hrun

/- Helper: a connected non-empty vertex set has a singleton `connectedComps`. -/
private theorem connectedComps_eq_singleton_of_connected {N : Nat} {G : UFiniteGraph N}
    {U : Finset (Fin N)} (hne : U.Nonempty) (hconn : IsConnectedIn G U) : connectedComps G U = {U} := by
  rcases hne with ⟨v₀, hv₀⟩; ext D; simp only [connectedComps, Finset.mem_image, Finset.mem_singleton]
  exact ⟨fun ⟨w, hw, h⟩ => h ▸ by
      ext z; simp only [mem_compOf]; exact ⟨fun h' => h'.1, fun hz => ⟨hz, hconn w hw z hz⟩⟩,
    fun h => by subst h; exact ⟨v₀, hv₀, by
      ext z; simp only [mem_compOf]; exact ⟨fun h' => h'.1, fun hz => ⟨hz, hconn v₀ hv₀ z hz⟩⟩⟩⟩

/- Helper: every connected component subformula `cnfCompSubformula F C` is connected on `C`. -/
private theorem isConnectedIn_cnfCompSubformula {N : Nat} {F : CNF N} {C : Finset (Fin N)}
    (hC : C ∈ connectedComps (primalGraph F) (varsCNF F)) :
    IsConnectedIn (primalGraph (cnfCompSubformula F C)) C := by
  have hsc := mem_connectedComps_spec hC
  have hwalk : ∀ a b, ReachIn (primalGraph F) C a b → ReachIn (primalGraph (cnfCompSubformula F C)) C a b := by
    intro a b hr; induction hr with
    | refl hw => exact .refl hw
    | @step x y _ hx hadj _ ih =>
      refine .step hx ?_ ih; rw [primalGraph_adj_iff] at hadj ⊢; rcases hadj with ⟨hn', c, hcF, hyc, hxc⟩
      exact ⟨hn', c, List.mem_filter.2 ⟨hcF, decide_eq_true ⟨x, hxc, hx⟩⟩, hyc, hxc⟩
  exact fun a ha b hb => hwalk a b (hsc.2.2.1 a ha b hb)

/-- For `n ≥ fnThreshold ρ`, `zVars ρ n` is the UNIQUE minimum `2/3`-balanced separator of
`primalGraph (hardFnCNF hn)`. -/
theorem hardFnCNF_unique_min_sep {ρ n : Nat} (hn : fnThreshold ρ ≤ n) :
    let F := hardFnCNF (ρ := ρ) (by unfold fnThreshold at hn; omega : 1 ≤ n)
    IsBalancedSep (primalGraph F) (varsCNF F) (zVars ρ n) 2 3 ∧
    ∀ S, IsBalancedSep (primalGraph F) (varsCNF F) S 2 3 → S.card ≤ (zVars ρ n).card → S = zVars ρ n := by
  have hn_ge2 : 2 ≤ n := (by unfold fnThreshold at hn; omega); have hn1 : 1 ≤ n := by omega
  have hm : n ≤ nCol ρ n := (by unfold nCol; nlinarith); have h8s : 8 * selBits ρ n < n := eight_mul_selBits_lt hn
  have hspec := hardFnCNF_primalGraph_spec (ρ := ρ) hn_ge2; have hpart := fnVars_partition ρ n
  let F := hardFnCNF (ρ := ρ) hn1; have hvars : varsCNF F = Finset.univ := hspec.1
  have hz_sep : IsBalancedSep (primalGraph F) (varsCNF F) (zVars ρ n) 2 3 := by
    rw [hvars]; refine ⟨Finset.subset_univ _, fun C hC => ?_⟩
    have hcs := mem_connectedComps_spec hC; rcases hcs.1 with ⟨v₀, hv₀⟩
    have hv₀_xx : v₀ ∈ xVars ρ n ∪ x'Vars ρ n := by
      have : v₀ ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hpart.2.2.2.2.2.2]; exact Finset.mem_univ _
      exact (Finset.mem_union.1 this).resolve_right (Finset.mem_sdiff.1 (hcs.2.1 hv₀)).2
    have hUcard : (Finset.univ : Finset (Fin (fnVars ρ n))).card = 2 * (n * nCol ρ n) + selBits ρ n := by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    rw [hUcard]
    have hstay_side : ∀ (A B : Finset (Fin (fnVars ρ n))),
        (∀ a ∈ A, ∀ b ∈ B, (primalGraph F).adj a b = false) → A ∪ B = xVars ρ n ∪ x'Vars ρ n →
        v₀ ∈ A → C ⊆ A := fun A B hno hAB hv₀A w hw =>
      reachIn_preserve (P := fun u => u ∈ A) (fun a b _ hb hadj haA => by
        have hbAB : b ∈ A ∪ B := by
          rw [hAB]; have : b ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hpart.2.2.2.2.2.2]; exact Finset.mem_univ _
          exact (Finset.mem_union.1 this).resolve_right (Finset.mem_sdiff.1 hb).2
        rcases Finset.mem_union.1 hbAB with hbA | hbB
        · exact hbA
        · have hf := hno a haA b hbB; rw [hadj] at hf; cases hf)
        ((hcs.2.2.1 v₀ hv₀ w hw).mono hcs.2.1) hv₀A
    rcases Finset.mem_union.1 hv₀_xx with hv₀X | hv₀X'
    · have := Finset.card_le_card (hstay_side (xVars ρ n) (x'Vars ρ n) hspec.2.2.2.2 rfl hv₀X)
      rw [hpart.1] at this; omega
    · have := Finset.card_le_card (hstay_side (x'Vars ρ n) (xVars ρ n)
        (fun a ha b hb => by rw [(primalGraph F).symm]; exact hspec.2.2.2.2 b hb a ha)
        (Finset.union_comm _ _) hv₀X')
      rw [hpart.2.1] at this; omega
  refine ⟨hz_sep, fun S hS hScard => ?_⟩; rw [hvars] at hS
  have hZsub : zVars ρ n ⊆ S := by
    intro z₀ hz₀; by_contra hz₀_not
    have hS_le_s : S.card ≤ selBits ρ n := by rw [hpart.2.2.1] at hScard; exact hScard
    have hbig_grid : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)), Function.Injective emb →
        (∀ u v, (gridGraph n (nCol ρ n)).adj u v = true → (primalGraph F).adj (emb u) (emb v) = true) →
        ∃ Cg : Finset (Fin (n * nCol ρ n)), Cg.image emb ⊆ Finset.univ \ S ∧ 3 * (n * nCol ρ n) < 4 * Cg.card := by
      intro emb hinj _; let Sg : Finset (Fin (n * nCol ρ n)) := Finset.univ.filter fun u => emb u ∈ S
      have hSg_le : Sg.card ≤ S.card := by
        have hsub : Sg.image emb ⊆ S := fun w hw => by
          rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 hu).2
        rw [← Finset.card_image_of_injective Sg hinj]; exact Finset.card_le_card hsub
      have hnot_sep : ¬ IsBalancedSep (gridGraph n (nCol ρ n)) Finset.univ Sg 3 4 := fun hsep => by
        have hlb := lemma9_grid_three_fourths_sep hn1 hm hsep; omega
      have hbad : ∃ Cg ∈ connectedComps (gridGraph n (nCol ρ n)) (Finset.univ \ Sg),
          3 * (n * nCol ρ n) < 4 * Cg.card := by
        by_contra hno; push Not at hno
        exact hnot_sep ⟨Finset.subset_univ _, fun C hC => by
          have := hno C hC; simp only [Finset.card_univ, Fintype.card_fin]; exact this⟩
      rcases hbad with ⟨Cg, hCg, hCg_big⟩; have hCspec := mem_connectedComps_spec hCg
      refine ⟨Cg, fun w hw => ?_, hCg_big⟩; rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩
      have husd := Finset.mem_sdiff.1 (hCspec.2.1 hu)
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hSm => husd.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hSm⟩)⟩
    rcases hbig_grid (xVar ρ n) (xVar_inj ρ n) (fun u v h => (hspec.2.1 u v h).1) with ⟨CX, hCX_sub, hCX_big⟩
    rcases hbig_grid (x'Var ρ n) (x'Var_inj ρ n) (fun u v h => (hspec.2.1 u v h).2) with ⟨CX', hCX'_sub, hCX'_big⟩
    let W := CX.image (xVar ρ n) ∪ CX'.image (x'Var ρ n) ∪ {z₀}
    have hW_sub : W ⊆ Finset.univ \ S := Finset.union_subset (Finset.union_subset hCX_sub hCX'_sub)
      (Finset.singleton_subset_iff.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hz₀_not⟩))
    have hW_conn : IsConnectedIn (primalGraph F) W := by
      have htoZ : ∀ w ∈ W, ReachIn (primalGraph F) W w z₀ := fun w hw => by
        have hz0W : z₀ ∈ W := Finset.mem_union_right _ (Finset.mem_singleton_self z₀)
        rcases Finset.mem_union.1 hw with hwXX | hwz
        · have hw' : w ∈ xVars ρ n ∪ x'Vars ρ n := (Finset.mem_union.1 hwXX).elim
            (fun h => Finset.mem_union_left _ (Finset.image_subset_image (Finset.subset_univ _) h))
            (fun h => Finset.mem_union_right _ (Finset.image_subset_image (Finset.subset_univ _) h))
          exact .step hw (by rw [(primalGraph F).symm]; exact hspec.2.2.1 z₀ hz₀ w hw') (.refl hz0W)
        · rw [Finset.mem_singleton.1 hwz]; exact .refl hz0W
      intro a ha b hb; exact (htoZ a ha).trans (htoZ b hb).symm
    have hW_sub_comp := connected_subset_compOf hW_sub hW_conn
      (Finset.mem_union_right _ (Finset.mem_singleton_self z₀))
    have hbal := hS.2 _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hz₀_not⟩))
    have hUcard : (Finset.univ : Finset (Fin (fnVars ρ n))).card = 2 * (n * nCol ρ n) + selBits ρ n := by
      rw [Finset.card_univ, Fintype.card_fin]; rfl
    rw [hUcard] at hbal
    have hdisj1 : Disjoint (CX.image (xVar ρ n)) (CX'.image (x'Var ρ n)) :=
      hpart.2.2.2.1.mono (Finset.image_subset_image (Finset.subset_univ _))
        (Finset.image_subset_image (Finset.subset_univ _))
    have hdisj2 : Disjoint (CX.image (xVar ρ n) ∪ CX'.image (x'Var ρ n)) {z₀} :=
      Finset.disjoint_singleton_right.2 fun h => (Finset.mem_union.1 h).elim
        (fun h1 => Finset.disjoint_left.1 hpart.2.2.2.2.1 (Finset.image_subset_image (Finset.subset_univ _) h1) hz₀)
        (fun h2 => Finset.disjoint_left.1 hpart.2.2.2.2.2.1 (Finset.image_subset_image (Finset.subset_univ _) h2) hz₀)
    have hWcard : W.card = CX.card + CX'.card + 1 := by
      unfold W; rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
        Finset.card_image_of_injective _ (xVar_inj ρ n), Finset.card_image_of_injective _ (x'Var_inj ρ n),
        Finset.card_singleton]
    have hWle := Finset.card_le_card hW_sub_comp; have hnn' : n ≤ n * nCol ρ n := Nat.le_mul_of_pos_right n (by omega)
    nlinarith
  exact (Finset.eq_of_subset_of_card_le hZsub hScard).symm

/- Pure-`ℕ` cubic-sum potential for bare `Compile_d` on subgraphs of any spine graph. -/
private noncomputable def compCubicBudget {N : Nat} (F : CNF N) : Nat :=
  let comps := connectedComps (primalGraph F) (varsCNF F)
  (if 2 ≤ comps.card then 1 else 0) + ∑ C ∈ comps, 3 * C.card ^ 3

/- Sum-of-cubes convexity over components with `3 * |C| ≤ 2 * m`. -/
private theorem cubic_sum_two_thirds_le {α : Type} (s : Finset α) (f : α → Nat) (m : Nat)
    (hbound : ∀ x ∈ s, 3 * f x ≤ 2 * m) : 3 * (∑ x ∈ s, 3 * f x ^ 3) ≤ 4 * m ^ 2 * (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hsq : 9 * f a ^ 2 ≤ 4 * m ^ 2 := by
      have := Nat.pow_le_pow_left (hbound a (Finset.mem_insert_self a t)) 2
      linarith [show (3 * f a) ^ 2 = 9 * f a ^ 2 by ring, show (2 * m) ^ 2 = 4 * m ^ 2 by ring]
    have hterm : 3 * (3 * f a ^ 3) ≤ 4 * m ^ 2 * f a := by
      calc 3 * (3 * f a ^ 3) = (9 * f a ^ 2) * f a := by ring
        _ ≤ (4 * m ^ 2) * f a := Nat.mul_le_mul_right (f a) hsq
    have h2 := ih fun x hx => hbound x (Finset.mem_insert_of_mem hx); linarith

/- Universal pure-`ℕ` cubic size bound for bare `Compile_d` on any subformula embedded in a spine. -/
private theorem compileRun_spine_cubic_bound {N n m : Nat} (hn : 0 < n) (hm : 0 < m)
    (id : SpineId n m) (emb : Fin (n * m) → Fin N) (hinj : Function.Injective emb)
    {F₀ : CNF N} {st₀ stOut₀ : CompilerState N} {out₀ : Nat}
    (hrun₀ : CompileRun (cfgDynamicBare N) F₀ ∅ st₀ out₀ stOut₀) (hvars₀ : varsCNF F₀ ⊆ Finset.univ.image emb)
    (hadj₀ : ∀ u v : Fin (n * m), (primalGraph F₀).adj (emb u) (emb v) = true →
      (spineGraph n m id).adj u v = true) : stOut₀.nodes.length ≤ st₀.nodes.length + compCubicBudget F₀ := by
  classical
  suffices ∀ (k : Nat) (F : CNF N) (st stOut : CompilerState N) (out : Nat),
      (varsCNF F).card = k → CompileRun (cfgDynamicBare N) F ∅ st out stOut →
      varsCNF F ⊆ Finset.univ.image emb →
      (∀ u v : Fin (n * m), (primalGraph F).adj (emb u) (emb v) = true → (spineGraph n m id).adj u v = true) →
      stOut.nodes.length ≤ st.nodes.length + compCubicBudget F from
    this (varsCNF F₀).card F₀ st₀ stOut₀ out₀ rfl hrun₀ hvars₀ hadj₀
  intro k; induction k using Nat.strong_induction_on with
  | h k ih =>
    intro F st stOut out hcard hrun hsubV hsubG
    cases hrun with
    | base_false _ _ => omega
    | base_true hproc => rcases hproc with ⟨_, rfl⟩; simp [wrapBackbone]
    | cache_hit hproc _ _ _ => rcases hproc with ⟨_, rfl⟩; simp [wrapBackbone]
    | @split_comps _ F' _ _ _ stMid comps kidIdxs hproc _ _ _ hnod hiff hmulti hsub =>
      rcases hproc with ⟨hFeq, rfl⟩; subst F'
      have hfin : comps.toFinset = connectedComps (primalGraph F) (varsCNF F) := by ext C; simp [hiff]
      have hcomps_card : 2 ≤ (connectedComps (primalGraph F) (varsCNF F)).card := by
        rw [← hfin, List.toFinset_card_of_nodup hnod]; exact hmulti
      have hlist_bd : ∀ (L : List (Finset (Fin N))) (st0 st1 : CompilerState N) (idxs : List Nat),
          L.Nodup → (∀ C ∈ L, C ∈ comps) →
          CompileRunList (cfgDynamicBare N) (L.map (cnfCompSubformula F)) st0 idxs st1 →
          st1.nodes.length ≤ st0.nodes.length + ∑ C ∈ L.toFinset, 3 * C.card ^ 3 := by
        intro L; induction L with
        | nil => intro st0 st1 idxs _ _ hl; cases hl; simp
        | cons C r ihr =>
          intro st0 st1 idxs hnodL hsubL hl; rw [List.nodup_cons] at hnodL
          cases hl with
          | cons hH hR =>
            have hCm := (hiff C).1 (hsubL C (List.mem_cons_self ..)); have hvarsC := varsCNF_cnfCompSubformula hCm
            have hsubGC : ∀ u v, (primalGraph (cnfCompSubformula F C)).adj (emb u) (emb v) = true →
                (spineGraph n m id).adj u v = true := fun u v huv => hsubG u v (by
              rw [primalGraph_adj_iff] at huv ⊢; rcases huv with ⟨hn', c, hc, hv, hu⟩
              exact ⟨hn', c, (List.mem_filter.1 hc).1, hv, hu⟩)
            have h1 := ih C.card (hcard ▸ card_lt_of_two_comps hcomps_card hCm) _ st0 _ _ (by rw [hvarsC]) hH
              (by rw [hvarsC]; exact Finset.Subset.trans (mem_connectedComps_spec hCm).2.1 hsubV) hsubGC
            have hsing := connectedComps_eq_singleton_of_connected (mem_connectedComps_spec hCm).1
              (isConnectedIn_cnfCompSubformula hCm)
            have hbudC : compCubicBudget (cnfCompSubformula F C) = 3 * C.card ^ 3 := by
              unfold compCubicBudget; dsimp only
              rw [hvarsC, hsing, Finset.card_singleton, Finset.sum_singleton]; simp
            have h2 := ihr _ st1 _ hnodL.2 (fun D hD => hsubL D (List.mem_cons_of_mem _ hD)) hR
            rw [List.toFinset_cons, Finset.sum_insert (by simpa using hnodL.1)]; omega
      have hmid := hlist_bd comps st stMid kidIdxs hnod (fun _ h => h) hsub; rw [hfin] at hmid
      simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
        List.length_append, List.length_singleton]
      unfold compCubicBudget; simp only [hcomps_card, ↓reduceIte]; omega
    | @branch_dec _ F' _ S_eff _ _ stHi stLo x hiIdx loIdx hproc hno hne _ hconn hcut hx hhi hlo =>
      rcases hproc with ⟨hFeq, rfl⟩; subst F'
      have hvc : ValidCutset (.dynamic 2 3 0 1) F S_eff := by
        rcases hcut with ⟨hneS, _⟩ | ⟨_, hvc⟩; simp at hneS; exact hvc
      have hmin_le1 : minBalancedSepSize (primalGraph F) (varsCNF F) 2 3 ≤ 1 := by
        have hpre_img : ∀ A : Finset (Fin N), A ⊆ Finset.univ.image emb →
            (Finset.univ.filter fun u => emb u ∈ A).image emb = A := fun A hA => by
          ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hw => by
            rcases Finset.mem_image.1 (hA hw) with ⟨u, _, rfl⟩; exact ⟨u, hw, rfl⟩⟩
        let Ug : Finset (Fin (n * m)) := Finset.univ.filter fun u => emb u ∈ varsCNF F
        rcases spineGraph_one_vert_half_sep hn hm id Ug with ⟨Sg, hSg_sub, hSg_card, hSg_sep⟩
        have hSg_23 : IsBalancedSep (spineGraph n m id) Ug Sg 2 3 := hSg_sep.mono_ratio (by omega) (by omega)
        have hSe_sub : Sg.image emb ⊆ varsCNF F := fun w hw => by
          rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 (hSg_sub hu)).2
        have hUg_card : Ug.card = (varsCNF F).card := by
          rw [← hpre_img _ hsubV, Finset.card_image_of_injective Ug hinj]
        have hSe_sep : IsBalancedSep (primalGraph F) (varsCNF F) (Sg.image emb) 2 3 := by
          refine ⟨hSe_sub, fun C hC => ?_⟩; have hCspec := mem_connectedComps_spec hC; rcases hCspec.1 with ⟨w₀, hw₀⟩
          let Cg : Finset (Fin (n * m)) := Finset.univ.filter fun u => emb u ∈ C
          have hCg_img : Cg.image emb = C :=
            hpre_img C (Finset.Subset.trans hCspec.2.1 (Finset.Subset.trans Finset.sdiff_subset hsubV))
          have hCg_sub : Cg ⊆ Ug \ Sg := fun u hu => by
            have husd := Finset.mem_sdiff.1 (hCspec.2.1 (Finset.mem_filter.1 hu).2)
            exact Finset.mem_sdiff.2
              ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, husd.1⟩, fun hS => husd.2 (Finset.mem_image_of_mem _ hS)⟩
          rcases Finset.mem_image.1 (hCg_img.symm ▸ hw₀) with ⟨u₀, hu₀, _⟩
          have hCg_conn : IsConnectedIn (spineGraph n m id) Cg := by
            have hmap : ∀ x y, ReachIn (primalGraph F) C x y → ∀ a' b', emb a' = x → emb b' = y →
                ReachIn (spineGraph n m id) Cg a' b' := by
              intro x y hr'; induction hr' with
              | refl hw =>
                intro a' b' ha' hb'; rw [hinj (ha'.trans hb'.symm)]
                exact .refl (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb'.symm ▸ hw⟩)
              | @step p q _ hp hadj hqr ih' =>
                intro a' b' ha' hb'; rcases Finset.mem_image.1 (hCg_img.symm ▸ hqr.mem_left) with ⟨c', _, hc'⟩
                exact .step (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'.symm ▸ hp⟩)
                  (hsubG a' c' (by rw [ha', hc']; exact hadj)) (ih' c' b' hc' hb')
            intro a ha b hb
            exact hmap _ _ (hCspec.2.2.1 _ (Finset.mem_filter.1 ha).2 _ (Finset.mem_filter.1 hb).2) a b rfl rfl
          have hbal := hSg_23.2 _ (Finset.mem_image_of_mem _ (hCg_sub hu₀))
          have hCg_card : Cg.card = C.card := by rw [← hCg_img, Finset.card_image_of_injective Cg hinj]
          have := Finset.card_le_card (connected_subset_compOf hCg_sub hCg_conn hu₀); omega
        exact le_trans (minBalancedSepSize_le hSe_sep) (le_trans Finset.card_image_le hSg_card)
      have hScard_le1 : S_eff.card ≤ 1 := by have h := hvc.2.2; simp at h; omega
      have hS_eq : S_eff = {x} := Finset.eq_singleton_iff_unique_mem.2
        ⟨hx, fun y hy => Finset.card_le_one.1 hScard_le1 y hy x hx⟩
      have hSerase : S_eff.erase x = ∅ := (by rw [hS_eq]; simp); rw [hSerase] at hhi hlo
      have hxF : x ∈ varsCNF F := hvc.2.1.1 hx; have hpos : 1 ≤ k := by rw [← hcard]; exact Finset.card_pos.2 ⟨x, hxF⟩
      have hbranch_bd : ∀ (b : Bool) (st0 st1 : CompilerState N) (idx : Nat),
          CompileRun (cfgDynamicBare N) (conditionCNF F (PartialAssign.single x b)) ∅ st0 idx st1 →
          3 * (st1.nodes.length - st0.nodes.length) ≤ 3 + 4 * k ^ 2 * (k - 1) := by
        intro b st0 st1 idx hrb; let Fb := conditionCNF F (PartialAssign.single x b)
        have hsub_b : varsCNF Fb ⊆ (varsCNF F).erase x := by
          simpa [Fb, PartialAssign.dom_single, Finset.sdiff_singleton_eq_erase] using
            varsCNF_conditionCNF_subset F (PartialAssign.single x b)
        have hcard_b : (varsCNF Fb).card ≤ k - 1 := by
          have := Finset.card_le_card hsub_b; rw [Finset.card_erase_of_mem hxF, hcard] at this; exact this
        have hih := ih (varsCNF Fb).card (by omega) Fb st0 st1 idx rfl hrb
          (Finset.Subset.trans hsub_b (Finset.Subset.trans (Finset.erase_subset _ _) hsubV))
          (fun u v huv => hsubG u v (primalGraph_conditionCNF_le F _ _ _ huv))
        have hcomp_23 : ∀ D ∈ connectedComps (primalGraph Fb) (varsCNF Fb), 3 * D.card ≤ 2 * k := by
          intro D hD; have hDs := mem_connectedComps_spec hD; rcases hDs.1 with ⟨v₀, hv₀⟩
          have hD_sub_sd : D ⊆ varsCNF F \ S_eff := by
            rw [hS_eq, Finset.sdiff_singleton_eq_erase]; exact Finset.Subset.trans hDs.2.1 hsub_b
          have hD_connF : IsConnectedIn (primalGraph F) D := fun u hu v hv =>
            (hDs.2.2.1 u hu v hv).mono_graph fun a b hab => primalGraph_conditionCNF_le F _ a b hab
          have hsub_c := connected_subset_compOf hD_sub_sd hD_connF hv₀
          have hbal := hvc.2.1.2 _ (Finset.mem_image_of_mem _ (hD_sub_sd hv₀))
          have := Finset.card_le_card hsub_c; omega
        have hcsum := cubic_sum_two_thirds_le (connectedComps (primalGraph Fb) (varsCNF Fb)) Finset.card k hcomp_23
        rw [sum_card_connectedComps] at hcsum; have := Nat.mul_le_mul_left (4 * k ^ 2) hcard_b
        unfold compCubicBudget at hih; dsimp only at hih; split_ifs at hih <;> omega
      have h1 := hbranch_bd true st stHi hiIdx hhi; have h2 := hbranch_bd false stHi stLo loIdx hlo
      have hmono1 := compileRun_nodes_length_le hhi; have hmono2 := compileRun_nodes_length_le hlo
      have hbudF : compCubicBudget F = 3 * k ^ 3 := by
        unfold compCubicBudget; dsimp only
        rw [connectedComps_eq_singleton_of_connected (varsCNF_nonempty_of_ne_nil hno hne) hconn,
          Finset.card_singleton, Finset.sum_singleton, hcard]; simp
      simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
        List.length_append, List.length_singleton]
      rw [hbudF]
      have harith : 9 + 8 * k ^ 2 * (k - 1) ≤ 9 * k ^ 3 := by
        cases hkm : k - 1 with
        | zero => have hk1 : k = 1 := (by omega); subst hk1; decide
        | succ m' => have hk2 : k = m' + 2 := (by omega); rw [hk2]; nlinarith
      have h2f : 8 * k ^ 2 * (k - 1) = 2 * (4 * k ^ 2 * (k - 1)) := (by ring); omega

/- Shared surviving-clause helper for `Lemma 13`: under any partial assignment `α` with
`α.dom = zVars \ S_rem`, the code `codeOfBits (fun j => (α (zVar j)).getD false)` yields a
surviving clause in `conditionCNF (hardFnCNF hn1) α` for every spine edge `(u, v)`, containing
every `z ∈ S_rem` together with `emb u` and `emb v`. -/
private theorem hardFnCNF_cond_survives_code {ρ n : Nat} (hn : 2 ≤ n)
    {S_rem : Finset (Fin (fnVars ρ n))} {α : PartialAssign (fnVars ρ n)}
    (hSsub : S_rem ⊆ zVars ρ n) (hdom : α.dom = zVars ρ n \ S_rem) : let hn1 : 1 ≤ n := by omega
    let fbits : Fin (selBits ρ n) → Bool := fun j => (α (zVar ρ n j)).getD false; let code := codeOfBits fbits
    ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)), (emb = xVar ρ n ∨ emb = x'Var ρ n) →
      ∀ u v : Fin (n * nCol ρ n), (spineGraph n (nCol ρ n) (spineAt (ρ := ρ) hn1 code)).adj u v = true →
        ∃ c' ∈ conditionCNF (hardFnCNF (ρ := ρ) hn1) α,
          (∀ z ∈ S_rem, z ∈ varsClause c') ∧ emb u ∈ varsClause c' ∧ emb v ∈ varsClause c' := by
  intro hn1 fbits code emb hemb u v hadj; have hpart := fnVars_partition ρ n
  rcases codeOfBits_spec fbits with ⟨hklt, hbits⟩
  have hα_none_emb : ∀ (emb' : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
      (emb' = xVar ρ n ∨ emb' = x'Var ρ n) → ∀ w, α (emb' w) = none := fun emb' hemb' w => by
    cases hαw : α (emb' w) with
    | none => rfl
    | some _ =>
      have hm' := (Finset.mem_sdiff.1 (hdom ▸ (PartialAssign.mem_dom α _).2 (by rw [hαw]; rfl))).1
      rcases hemb' with rfl | rfl
      · exact False.elim (Finset.disjoint_left.1 hpart.2.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm')
      · exact False.elim (Finset.disjoint_left.1 hpart.2.2.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm')
  have hno_empty : [] ∉ (hardFnCNF (ρ := ρ) hn1).filterMap (fun d => restrictClause d α) := fun hemp => by
    have hfalse : evalCNF (conditionCNF (hardFnCNF (ρ := ρ) hn1) α) (fun _ => true) = false := by
      unfold conditionCNF simplifyCNF; simp [hemp, evalCNF, evalClause]
    have htrue : evalCNF (hardFnCNF (ρ := ρ) hn1) (α.apply (fun _ => true)) = true := by
      rw [evalCNF, List.all_eq_true]; intro cl hcl
      have hsel_true : ∀ (emb' : Fin (n * nCol ρ n) → Fin (fnVars ρ n)), emb' = xVar ρ n ∨ emb' = x'Var ρ n →
          cl ∈ selectSpineCNF (ρ := ρ) hn1 emb' → evalClause cl (α.apply (fun _ => true)) = true :=
        fun emb' hemb' h => by
          simp only [selectSpineCNF, List.mem_flatMap, List.mem_map, mapCNF] at h
          rcases h with ⟨_, _, _, ⟨c', hc', rfl⟩, rfl⟩
          rcases (mem_graphPosCNF _ _ c').1 hc' with ⟨a, _, _, _, _, _, rfl⟩
          exact (List.any_eq_true (l := _)).2
            ⟨(emb' a, true), by simp, by simp [evalLit, PartialAssign.apply, hα_none_emb _ hemb' a]⟩
      exact (List.mem_append.1 hcl).elim (hsel_true _ (Or.inl rfl)) (hsel_true _ (Or.inr rfl))
    rw [evalCNF_conditionCNF, htrue] at hfalse; cases hfalse
  rcases (primalGraph_adj_iff _ _ _).1 ((primalGraph_graphPosCNF _ _ u v).2
    ⟨Finset.mem_univ _, Finset.mem_univ _, hadj⟩) with ⟨_, c₀, hc₀, hv₀, hu₀⟩
  let c := zNeqClause ρ n code ++ c₀.map fun l => (emb l.1, l.2)
  have hcF : c ∈ hardFnCNF (ρ := ρ) hn1 := by
    have hsel : c ∈ selectSpineCNF (ρ := ρ) hn1 emb := by
      simp only [selectSpineCNF, List.mem_flatMap, List.mem_range, List.mem_map, mapCNF]
      exact ⟨code, hklt, c₀.map fun l => (emb l.1, l.2), ⟨c₀, hc₀, rfl⟩, rfl⟩
    unfold hardFnCNF
    exact hemb.elim (fun h => h ▸ List.mem_append_left _ hsel) (fun h => h ▸ List.mem_append_right _ hsel)
  have hno_sat : c.any (litSatBy α) = false := by
    rw [Bool.eq_false_iff]; intro ht; rcases List.any_eq_true.1 ht with ⟨l, hl, hsat⟩
    rcases List.mem_append.1 hl with hlz | hle
    · simp only [zNeqClause, List.mem_map, List.mem_finRange, true_and] at hlz; rcases hlz with ⟨j, rfl⟩
      unfold litSatBy at hsat; cases hαj : α (zVar ρ n j) with
      | none => simp [hαj] at hsat
      | some b =>
        have hbit : bitOfNat code j.val = b := by
          have := hbits j; simp only [fbits, hαj, Option.getD_some] at this; exact this
        simp only [hαj, hbit] at hsat; cases b <;> simp at hsat
    · rcases List.mem_map.1 hle with ⟨l₀, _, rfl⟩; simp [litSatBy, hα_none_emb emb hemb l₀.1] at hsat
  refine ⟨c.filter fun l => (α l.1).isNone, ?_, fun z hz => ?_, ?_, ?_⟩
  · unfold conditionCNF simplifyCNF; simp only [hno_empty, ↓reduceIte, List.mem_filterMap]
    exact ⟨c, hcF, by simp [restrictClause, hno_sat]⟩
  · have hz_none : α z = none := by
      cases hαz : α z with
      | none => rfl
      | some _ => exact False.elim ((Finset.mem_sdiff.1 (hdom ▸ (PartialAssign.mem_dom α z).2 (by simp [hαz]))).2 hz)
    rcases Finset.mem_image.1 (hSsub hz) with ⟨j, _, rfl⟩
    exact (mem_varsClause _ _).2 ⟨!bitOfNat code j.val,
      List.mem_filter.2 ⟨List.mem_append_left _ (List.mem_map.2 ⟨j, List.mem_finRange _, rfl⟩), by simp [hz_none]⟩⟩
  · rcases (mem_varsClause _ _).1 hu₀ with ⟨b, hb⟩
    exact (mem_varsClause _ _).2 ⟨b, List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map.2 ⟨(u, b), hb, rfl⟩),
      by simp [hα_none_emb emb hemb u]⟩⟩
  · rcases (mem_varsClause _ _).1 hv₀ with ⟨b, hb⟩
    exact (mem_varsClause _ _).2 ⟨b, List.mem_filter.2 ⟨List.mem_append_right _ (List.mem_map.2 ⟨(v, b), hb, rfl⟩),
      by simp [hα_none_emb emb hemb v]⟩⟩

/-- **`Lemma 13` (Colnet 2024):** For every `ρ ≥ 1` and `n ≥ fnThreshold ρ`:
1. Bare `Compile_d(F_n)` constructively admits an execution trace `CompileOutput`; and
2. EVERY execution trace of bare `Compile_d(F_n)` produces a well-formed `DecisionDNNF` circuit
   representing `F_n` of polynomial size `≤ 2 + 2 * (12 * ρ + 2) * n * (3 + 6 * (n * nCol ρ n)^3)`
   (with linear `DM02.IsDDNNF` embedding of size `5 * C.size`). -/
theorem lemma13_compileD_poly_size {ρ n : Nat} (hn : fnThreshold ρ ≤ n) :
    let hn1 : 1 ≤ n := by unfold fnThreshold at hn; omega
    (∃ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) (hardFnCNF (ρ := ρ) hn1) C) ∧
    (∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) (hardFnCNF (ρ := ρ) hn1) C →
      DecWellFormed C ∧
      (∀ x, evalDecDNNF C x = evalCNF (hardFnCNF (ρ := ρ) hn1) x) ∧
      IsDDNNF C.toNNF ∧
      C.size ≤ 2 + 2 * (12 * ρ + 2) * n * (3 + 6 * (n * nCol ρ n) ^ 3)) := by
  classical
  have hn_ge2 : 2 ≤ n := (by unfold fnThreshold at hn; omega); have hn1 : 1 ≤ n := by omega
  have hm_pos : 0 < nCol ρ n := by unfold nCol; nlinarith
  have h2M : 2 ≤ n * nCol ρ n := (by have : 1 ≤ nCol ρ n := hm_pos; nlinarith); let F := hardFnCNF (ρ := ρ) hn1
  let B : Nat := 3 + 6 * (n * nCol ρ n) ^ 3
  refine ⟨compileOutput_dynamic_exists (by omega : 2 < 3) .syntactic F, fun C hout => ?_⟩
  rcases hout with ⟨stOut, hrun, hnodes⟩; have hsound := compileRun_sound hrun (stateSound_init (fnVars ρ n))
  have hwf : DecWellFormed C := ⟨by rw [hnodes]; exact hsound.2.1, by rw [hnodes]; exact hsound.2.2.1.2.2.2.1⟩
  refine ⟨hwf, fun x => by unfold evalDecDNNF; rw [hnodes]; exact hsound.2.2.2.1 x, toNNF_isDDNNF hwf, ?_⟩
  have hspec := hardFnCNF_primalGraph_spec (ρ := ρ) hn_ge2; have hpart := fnVars_partition ρ n
  have huniq := hardFnCNF_unique_min_sep hn
  have hz_branch : ∀ (k : Nat) (S_rem : Finset (Fin (fnVars ρ n))) (α : PartialAssign (fnVars ρ n))
      (st0 st1 : CompilerState (fnVars ρ n)) (idx : Nat),
      S_rem.card = k → S_rem ⊆ zVars ρ n → α.dom = zVars ρ n \ S_rem →
      CompileRun (cfgDynamicBare (fnVars ρ n)) (conditionCNF F α) S_rem st0 idx st1 →
      st1.nodes.length + 1 ≤ st0.nodes.length + 2 ^ k * B := by
    intro k; induction k with
    | zero =>
      intro S_rem α st0 st1 idx hcard _ hdom hr; have hSempty : S_rem = ∅ := Finset.card_eq_zero.1 hcard
      subst hSempty; simp only [Finset.sdiff_empty] at hdom
      let fbits : Fin (selBits ρ n) → Bool := fun j => (α (zVar ρ n j)).getD false
      rcases codeOfBits_spec fbits with ⟨hklt, hbits⟩; let code := codeOfBits fbits
      have hα_eq : α = zFullAssign ρ n code := by
        funext v; by_cases hvz : v ∈ zVars ρ n
        · rcases Finset.mem_image.1 hvz with ⟨j, _, rfl⟩; have his := (PartialAssign.mem_dom α _).1 (hdom.symm ▸ hvz)
          cases hαj : α (zVar ρ n j) with
          | none => simp [hαj] at his
          | some b =>
            have hbit : bitOfNat code j.val = b := by
              have := hbits j; simp only [fbits, hαj, Option.getD_some] at this; exact this
            simp only [zFullAssign, zVar, Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left, hbit]
        · have hnone : α v = none := by
            cases hαv : α v with
            | none => rfl
            | some _ => exact False.elim (hvz (hdom ▸ (PartialAssign.mem_dom α v).2 (by rw [hαv]; rfl)))
          have hlt2 : v.val < 2 * (n * nCol ρ n) := by
            by_contra hge
            exact hvz (Finset.mem_image.2
              ⟨⟨v.val - 2 * (n * nCol ρ n), by have := v.isLt; unfold fnVars at this; omega⟩,
                Finset.mem_univ _, Fin.ext (by simp [zVar]; omega)⟩)
          simp [hnone, zFullAssign, show ¬ 2 * (n * nCol ρ n) ≤ v.val by omega]
      rw [hα_eq, conditionCNF_hardFnCNF_zFull hn1 hklt] at hr; let id_k := spineAt (ρ := ρ) hn1 code
      let FX := mapCNF (xVar ρ n) (graphPosCNF (spineGraph n (nCol ρ n) id_k) Finset.univ)
      let FX' := mapCNF (x'Var ρ n) (graphPosCNF (spineGraph n (nCol ρ n) id_k) Finset.univ)
      have hvars_emb : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)), Function.Injective emb →
          varsCNF (mapCNF emb (graphPosCNF (spineGraph n (nCol ρ n) id_k) Finset.univ)) = Finset.univ.image emb ∧
          ∀ u v, (primalGraph (mapCNF emb (graphPosCNF (spineGraph n (nCol ρ n) id_k)
              Finset.univ))).adj (emb u) (emb v) = true ↔
            (spineGraph n (nCol ρ n) id_k).adj u v = true := by
        intro emb hinj; refine ⟨?_, fun u v => ?_⟩
        · ext w; simp only [mem_varsCNF, mapCNF, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨_, ⟨c₀, _, rfl⟩, hw⟩; rw [mem_varsClause] at hw; rcases hw with ⟨_, hb⟩
            rw [List.mem_map] at hb; rcases hb with ⟨l, _, heq⟩; cases heq; exact ⟨l.1, rfl⟩
          · rintro ⟨u, rfl⟩; rcases spineGraph_exists_neighbor hm_pos h2M id_k u with ⟨v, hv⟩
            have hu_mem := (varsCNF_graphPosCNF (spineGraph n (nCol ρ n) id_k) Finset.univ u).2
              ⟨Finset.mem_univ _, v, Finset.mem_univ _, hv⟩
            rcases (mem_varsCNF _ _).1 hu_mem with ⟨c₀, hc₀, huc₀⟩
            rw [mem_varsClause] at huc₀; rcases huc₀ with ⟨b, hb⟩
            exact ⟨_, ⟨c₀, hc₀, rfl⟩, (mem_varsClause _ _).2 ⟨b, List.mem_map.2 ⟨(u, b), hb, rfl⟩⟩⟩
        · rw [primalGraph_adj_iff]; constructor
          · rintro ⟨hne, _, hc, hv, hu⟩
            simp only [mapCNF, List.mem_map] at hc; rcases hc with ⟨c₀, hc₀, rfl⟩
            rcases (mem_graphPosCNF _ _ c₀).1 hc₀ with ⟨a, b, _, _, _, hab, rfl⟩
            simp only [List.map_cons, List.map_nil, mem_varsClause, List.mem_cons, List.not_mem_nil,
              or_false, Prod.mk.injEq] at hv hu
            rcases hv with ⟨_, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> rcases hu with ⟨_, ⟨h2, _⟩ | ⟨h2, _⟩⟩
            · exact False.elim (hne (h2.trans h1.symm))
            · rw [hinj h2, hinj h1, (spineGraph _ _ _).symm]; exact hab
            · rw [hinj h2, hinj h1]; exact hab
            · exact False.elim (hne (h2.trans h1.symm))
          · intro hab; have hne : u ≠ v := fun h => by subst h; rw [(spineGraph _ _ _).loopless] at hab; cases hab
            rcases (primalGraph_adj_iff _ _ _).1 ((primalGraph_graphPosCNF _ _ u v).2
              ⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩) with ⟨_, c₀, hc₀, hvc₀, huc₀⟩
            rw [mem_varsClause] at hvc₀ huc₀; rcases hvc₀ with ⟨bv, hbv⟩; rcases huc₀ with ⟨bu, hbu⟩
            exact ⟨fun h => hne (hinj h), _, List.mem_map.2 ⟨c₀, hc₀, rfl⟩,
              (mem_varsClause _ _).2 ⟨bv, List.mem_map.2 ⟨(v, bv), hbv, rfl⟩⟩,
              (mem_varsClause _ _).2 ⟨bu, List.mem_map.2 ⟨(u, bu), hbu, rfl⟩⟩⟩
      have hX := hvars_emb (xVar ρ n) (xVar_inj ρ n); have hX' := hvars_emb (x'Var ρ n) (x'Var_inj ρ n)
      have hvars_both : varsCNF (FX ++ FX') = xVars ρ n ∪ x'Vars ρ n := by
        ext w; simp only [Finset.mem_union]; unfold xVars x'Vars
        rw [mem_varsCNF, ← hX.1, ← hX'.1, mem_varsCNF, mem_varsCNF]
        exact ⟨fun ⟨c, hc, hw⟩ =>
            (List.mem_append.1 hc).elim (fun h1 => Or.inl ⟨c, h1, hw⟩) (fun h2 => Or.inr ⟨c, h2, hw⟩),
          fun h => h.elim (fun ⟨c, h1, hw⟩ => ⟨c, List.mem_append_left _ h1, hw⟩)
            (fun ⟨c, h2, hw⟩ => ⟨c, List.mem_append_right _ h2, hw⟩)⟩
      have hno_cross : ∀ a ∈ xVars ρ n, ∀ b ∈ x'Vars ρ n, (primalGraph (FX ++ FX')).adj a b = false := by
        intro a ha b hb; by_contra htrue; simp only [Bool.not_eq_false] at htrue
        rcases (primalGraph_adj_iff _ _ _).1 htrue with ⟨_, c, hc, hbc, hac⟩
        exact (List.mem_append.1 hc).elim
          (fun h1 => Finset.disjoint_left.1 hpart.2.2.2.1
            (by unfold xVars; rw [← hX.1]; exact (mem_varsCNF FX b).2 ⟨c, h1, hbc⟩) hb)
          (fun h2 => Finset.disjoint_left.1 hpart.2.2.2.1 ha
            (by unfold x'Vars; rw [← hX'.1]; exact (mem_varsCNF FX' a).2 ⟨c, h2, hac⟩))
      have hcomps_eq : connectedComps (primalGraph (FX ++ FX')) (varsCNF (FX ++ FX')) =
          {xVars ρ n, x'Vars ρ n} := by
        have hconn_emb : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
            (∀ u v, (spineGraph n (nCol ρ n) id_k).adj u v = true →
              (primalGraph (FX ++ FX')).adj (emb u) (emb v) = true) →
            IsConnectedIn (primalGraph (FX ++ FX')) (Finset.univ.image emb) := by
          intro emb hsub_adj
          have hmap : ∀ u v, ReachIn (spineGraph n (nCol ρ n) id_k) Finset.univ u v →
              ReachIn (primalGraph (FX ++ FX')) (Finset.univ.image emb) (emb u) (emb v) := by
            intro u v hr'; induction hr' with
            | refl _ => exact .refl (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            | step _ hadj _ ih' => exact .step (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hsub_adj _ _ hadj) ih'
          intro a ha b hb; rcases Finset.mem_image.1 ha with ⟨u, _, rfl⟩
          rcases Finset.mem_image.1 hb with ⟨v, _, rfl⟩
          exact hmap u v (spineGraph_connected hm_pos id_k u (Finset.mem_univ _) v (Finset.mem_univ _))
        have hcomp_side : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n))
            (A B : Finset (Fin (fnVars ρ n))), A = Finset.univ.image emb →
            A ∪ B = xVars ρ n ∪ x'Vars ρ n →
            (∀ a ∈ A, ∀ b ∈ B, (primalGraph (FX ++ FX')).adj a b = false) →
            (∀ u v, (spineGraph n (nCol ρ n) id_k).adj u v = true →
              (primalGraph (FX ++ FX')).adj (emb u) (emb v) = true) →
            ∀ v ∈ A, compOf (primalGraph (FX ++ FX')) (xVars ρ n ∪ x'Vars ρ n) v = A := by
          intro emb A B hA hAB hno hsub v hv; ext w; simp only [mem_compOf]
          refine ⟨fun ⟨_, hr⟩ => reachIn_preserve (P := fun u => u ∈ A) (fun a b _ hb2 hadj haA => by
              rw [← hAB] at hb2; rcases Finset.mem_union.1 hb2 with hbA | hbB
              · exact hbA
              · have hf := hno a haA b hbB; rw [hadj] at hf; cases hf) hr hv,
            fun hw => ⟨hAB ▸ Finset.mem_union_left _ hw, (hA ▸ hconn_emb emb hsub v (hA ▸ hv) w (hA ▸ hw)).mono
              (by rw [← hAB]; exact Finset.subset_union_left)⟩⟩
        have hcompX := hcomp_side (xVar ρ n) (xVars ρ n) (x'Vars ρ n) rfl rfl hno_cross fun u v h => by
          rcases (primalGraph_adj_iff _ _ _).1 ((hX.2 u v).2 h) with ⟨hn', c, hc, hvc, huc⟩
          exact (primalGraph_adj_iff _ _ _).2 ⟨hn', c, List.mem_append_left _ hc, hvc, huc⟩
        have hcompX' := hcomp_side (x'Var ρ n) (x'Vars ρ n) (xVars ρ n) rfl (Finset.union_comm _ _)
          (fun a ha b hb => by rw [(primalGraph _).symm]; exact hno_cross b hb a ha) fun u v h => by
          rcases (primalGraph_adj_iff _ _ _).1 ((hX'.2 u v).2 h) with ⟨hn', c, hc, hvc, huc⟩
          exact (primalGraph_adj_iff _ _ _).2 ⟨hn', c, List.mem_append_right _ hc, hvc, huc⟩
        let u0 : Fin (n * nCol ρ n) := ⟨0, Nat.mul_pos hn1 hm_pos⟩
        ext D; rw [hvars_both]; simp only [connectedComps, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨v, hv, h⟩ => (Finset.mem_union.1 hv).elim
            (fun h1 => Or.inl (h ▸ hcompX v h1)) (fun h2 => Or.inr (h ▸ hcompX' v h2)),
          fun h => h.elim
            (fun h1 => ⟨xVar ρ n u0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
              by rw [h1]; exact hcompX _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
            (fun h2 => ⟨x'Var ρ n u0, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
              by rw [h2]; exact hcompX' _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)⟩
      let u0 : Fin (n * nCol ρ n) := ⟨0, Nat.mul_pos hn1 hm_pos⟩
      have hne_XX' : xVars ρ n ≠ x'Vars ρ n := fun heq =>
        Finset.disjoint_left.1 hpart.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ u0))
          (heq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u0))
      cases hr with
      | base_false _ _ => simp [B]; omega
      | base_true hproc => rcases hproc with ⟨_, rfl⟩; simp [wrapBackbone, B]; omega
      | cache_hit hproc _ _ _ => rcases hproc with ⟨_, rfl⟩; simp [wrapBackbone, B]; omega
      | branch_dec hproc _ _ _ hconn _ _ _ _ =>
        rcases hproc with ⟨rfl, rfl⟩; have hle1 := (connectedComps_card_le_one_iff _ _).2 hconn
        rw [hcomps_eq, Finset.card_pair hne_XX'] at hle1; omega
      | @split_comps _ _ _ _ _ stMid comps kidIdxs hproc _ _ _ hnod hiff _ hsub =>
        rcases hproc with ⟨rfl, rfl⟩
        have hsub_bd : ∀ C ∈ comps, ∀ (stA stB : CompilerState (fnVars ρ n)) (idx' : Nat),
            CompileRun (cfgDynamicBare (fnVars ρ n)) (cnfCompSubformula (FX ++ FX') C) ∅ stA idx' stB →
            stB.nodes.length ≤ stA.nodes.length + 3 * (n * nCol ρ n) ^ 3 := by
          intro C hC stA stB idx' hrC; have hCm := (hiff C).1 hC; have hvarsC := varsCNF_cnfCompSubformula hCm
          have hsing := connectedComps_eq_singleton_of_connected (mem_connectedComps_spec hCm).1
            (isConnectedIn_cnfCompSubformula hCm)
          have hC_cases : C = xVars ρ n ∨ C = x'Vars ρ n := by
            rw [hcomps_eq, Finset.mem_insert, Finset.mem_singleton] at hCm; exact hCm
          have hbud_eq : compCubicBudget (cnfCompSubformula (FX ++ FX') C) = 3 * (n * nCol ρ n) ^ 3 := by
            unfold compCubicBudget; dsimp only; rw [hvarsC, hsing, Finset.card_singleton, Finset.sum_singleton]
            rcases hC_cases with rfl | rfl <;> simp [hpart.1, hpart.2.1]
          rcases hC_cases with rfl | rfl
          · have h1 := compileRun_spine_cubic_bound hn1 hm_pos id_k (xVar ρ n) (xVar_inj ρ n) hrC
              (by rw [hvarsC]; exact Finset.Subset.refl _) fun u v huv => (hX.2 u v).1 (by
                rw [primalGraph_adj_iff] at huv ⊢; rcases huv with ⟨hn', c, hc, hvc, huc⟩
                rcases List.mem_append.1 (List.mem_filter.1 hc).1 with h1 | h2
                · exact ⟨hn', c, h1, hvc, huc⟩
                · exact False.elim (Finset.disjoint_left.1 hpart.2.2.2.1
                    (Finset.mem_image_of_mem _ (Finset.mem_univ _)) (hX'.1 ▸ (mem_varsCNF FX' _).2 ⟨c, h2, huc⟩)))
            omega
          · have h1 := compileRun_spine_cubic_bound hn1 hm_pos id_k (x'Var ρ n) (x'Var_inj ρ n) hrC
              (by rw [hvarsC]; exact Finset.Subset.refl _) fun u v huv => (hX'.2 u v).1 (by
                rw [primalGraph_adj_iff] at huv ⊢; rcases huv with ⟨hn', c, hc, hvc, huc⟩
                rcases List.mem_append.1 (List.mem_filter.1 hc).1 with h1 | h2
                · exact False.elim (Finset.disjoint_left.1 hpart.2.2.2.1
                    (hX.1 ▸ (mem_varsCNF FX _).2 ⟨c, h1, huc⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
                · exact ⟨hn', c, h2, hvc, huc⟩)
            omega
        have hcomps_len : comps.length = 2 := by
          have hfin : comps.toFinset = connectedComps (primalGraph (FX ++ FX')) (varsCNF (FX ++ FX')) := by
            ext C; rw [List.mem_toFinset]; exact hiff C
          have h1 := List.toFinset_card_of_nodup hnod
          rw [hfin, hcomps_eq, Finset.card_pair hne_XX'] at h1; exact h1.symm
        match comps, hcomps_len, hsub_bd, hsub with
        | [C₁, C₂], _, hbd, CompileRunList.cons h1 (CompileRunList.cons h2 (CompileRunList.nil _)) =>
          have hb1 := hbd C₁ (List.mem_cons_self ..) _ _ _ h1
          have hb2 := hbd C₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) _ _ _ h2
          simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
            List.length_append, List.length_singleton, Nat.pow_zero, Nat.one_mul, B]; omega
    | succ k ih =>
      intro S_rem α st0 st1 idx hcard hSsub hdom hr; have hsurv := hardFnCNF_cond_survives_code hn_ge2 hSsub hdom
      let code := codeOfBits (fun j : Fin (selBits ρ n) => (α (zVar ρ n j)).getD false)
      have hSsub_vars : S_rem ⊆ varsCNF (conditionCNF F α) := by
        intro z hz
        rcases spineGraph_exists_neighbor hm_pos h2M (spineAt (ρ := ρ) hn1 code)
            ⟨0, Nat.mul_pos hn1 hm_pos⟩ with ⟨v₀, hv₀⟩
        rcases hsurv (xVar ρ n) (Or.inl rfl) ⟨0, Nat.mul_pos hn1 hm_pos⟩ v₀ hv₀ with ⟨c', hc', hzall, _, _⟩
        exact (mem_varsCNF _ _).2 ⟨c', hc', hzall z hz⟩
      have hpos : 1 ≤ 2 ^ (k + 1) * B := Nat.mul_pos (Nat.pow_pos (by omega)) (by unfold B; omega)
      cases hr with
      | base_false _ _ => omega
      | base_true hproc => rcases hproc with ⟨_, rfl⟩; simp only [wrapBackbone]; omega
      | cache_hit hproc _ _ _ => rcases hproc with ⟨_, rfl⟩; simp only [wrapBackbone]; omega
      | @split_comps _ _ _ _ _ _ comps _ hproc _ _ _ hnod hiff hmulti _ =>
        rcases hproc with ⟨rfl, rfl⟩; exfalso; rcases Finset.card_pos.1 (by omega : 0 < S_rem.card) with ⟨z₀, hz₀⟩
        have hz0_in : z₀ ∈ varsCNF (conditionCNF F α) := hSsub_vars hz₀
        have hreach_z0 : ∀ w ∈ varsCNF (conditionCNF F α),
            ReachIn (primalGraph (conditionCNF F α)) (varsCNF (conditionCNF F α)) w z₀ := by
          intro w hw; by_cases hwz0 : w = z₀
          · subst hwz0; exact .refl hw
          · have hall : w ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hpart.2.2.2.2.2.2]; exact Finset.mem_univ _
            simp only [Finset.mem_union] at hall
            have hadj_emb : ∀ (emb : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
                emb = xVar ρ n ∨ emb = x'Var ρ n → w ∈ Finset.univ.image emb →
                (primalGraph (conditionCNF F α)).adj w z₀ = true := fun emb hemb hwm => by
              rcases Finset.mem_image.1 hwm with ⟨u, _, rfl⟩
              rcases spineGraph_exists_neighbor hm_pos h2M (spineAt (ρ := ρ) hn1 code) u with ⟨v, hv⟩
              rcases hsurv emb hemb u v hv with ⟨c', hc', hzall, hu', _⟩
              exact (primalGraph_adj_iff _ _ _).2 ⟨hwz0, c', hc', hzall z₀ hz₀, hu'⟩
            have hadj : (primalGraph (conditionCNF F α)).adj w z₀ = true := by
              rcases hall with (hwX | hwX') | hwZ
              · exact hadj_emb (xVar ρ n) (Or.inl rfl) hwX
              · exact hadj_emb (x'Var ρ n) (Or.inr rfl) hwX'
              · have hwS : w ∈ S_rem := by
                  have hnotdom := (Finset.mem_sdiff.1 (varsCNF_conditionCNF_subset F α hw)).2
                  rw [hdom, Finset.mem_sdiff] at hnotdom; by_contra hnS; exact hnotdom ⟨hwZ, hnS⟩
                rcases spineGraph_exists_neighbor hm_pos h2M (spineAt (ρ := ρ) hn1 code)
                    ⟨0, Nat.mul_pos hn1 hm_pos⟩ with ⟨v₀, hv₀⟩
                rcases hsurv (xVar ρ n) (Or.inl rfl) ⟨0, Nat.mul_pos hn1 hm_pos⟩ v₀ hv₀ with ⟨c', hc', hzall, _, _⟩
                exact (primalGraph_adj_iff _ _ _).2 ⟨hwz0, c', hc', hzall z₀ hz₀, hzall w hwS⟩
            exact .step hw hadj (.refl hz0_in)
        have hconn_rem : IsConnectedIn (primalGraph (conditionCNF F α)) (varsCNF (conditionCNF F α)) :=
          fun a ha b hb => (hreach_z0 a ha).trans (hreach_z0 b hb).symm
        have hle1 := (connectedComps_card_le_one_iff _ _).2 hconn_rem
        have hfin : comps.toFinset = connectedComps (primalGraph (conditionCNF F α)) (varsCNF (conditionCNF F α)) := by
          ext C; simp [hiff]
        have := List.toFinset_card_of_nodup hnod; rw [hfin] at this; omega
      | @branch_dec _ _ _ S_eff _ _ stHi stLo x hiIdx loIdx hproc _ _ _ _ hcut hx hhi hlo =>
        rcases hproc with ⟨rfl, rfl⟩
        have hSeff_eq : S_eff = S_rem := by
          have hinter : (S_rem \ varsTerm ([] : Term (fnVars ρ n))) ∩ varsCNF (conditionCNF F α) = S_rem := by
            simp only [varsTerm, List.map_nil, List.toFinset_nil, Finset.sdiff_empty]
            exact Finset.inter_eq_left.2 hSsub_vars
          rcases hcut with ⟨_, h⟩ | ⟨hemp, _⟩
          · rw [h, hinter]
          · rw [hinter] at hemp; rw [hemp] at hcard; simp at hcard
        rw [hSeff_eq] at hx hhi hlo
        have hx_none : α x = none := by
          by_contra hne2; cases hα : α x with
          | none => exact hne2 hα
          | some _ => have hm' := (PartialAssign.mem_dom α x).2 (by rw [hα]; rfl); rw [hdom] at hm'
                      exact (Finset.mem_sdiff.1 hm').2 hx
        have hdom_ext : ∀ b : Bool, (α.extend x b).dom = zVars ρ n \ (S_rem.erase x) := fun b => by
          rw [PartialAssign.dom_extend, hdom]; ext w
          simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_erase]
          by_cases hwx : w = x
          · subst hwx; simp [hSsub hx]
          · simp [hwx]
        have hcard_er : (S_rem.erase x).card = k := by rw [Finset.card_erase_of_mem hx, hcard]; omega
        rw [conditionCNF_extend F α x true hx_none] at hhi; rw [conditionCNF_extend F α x false hx_none] at hlo
        have h1 := ih (S_rem.erase x) (α.extend x true) st0 stHi hiIdx hcard_er
          (Finset.Subset.trans (Finset.erase_subset _ _) hSsub) (hdom_ext true) hhi
        have h2 := ih (S_rem.erase x) (α.extend x false) stHi stLo loIdx hcard_er
          (Finset.Subset.trans (Finset.erase_subset _ _) hSsub) (hdom_ext false) hlo
        simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
          List.length_append, List.length_singleton, Nat.pow_succ]
        linarith [show 2 ^ k * 2 * B = 2 * (2 ^ k * B) by ring]
  have hroot_le : stOut.nodes.length ≤ 2 + 2 ^ selBits ρ n * B := by
    have hinit_len : (CompilerState.init (fnVars ρ n)).nodes.length = 2 := rfl
    have hrun' : CompileRun (cfgDynamicBare (fnVars ρ n)) F ∅ (CompilerState.init (fnVars ρ n)) C.root stOut := hrun
    generalize C.root = rootIdx at hrun'
    cases hrun' with
    | base_false _ _ => rw [hinit_len]; omega
    | base_true hproc => rcases hproc with ⟨_, rfl⟩; simp [wrapBackbone, hinit_len]
    | cache_hit _ _ _ hhit => simp [CacheHit, CompilerState.init, cfgDynamicBare] at hhit
    | @split_comps _ _ _ _ _ _ comps _ hproc _ _ _ hnod hiff hmulti _ =>
      rcases hproc with ⟨rfl, rfl⟩; exfalso
      have hconnF : IsConnectedIn (primalGraph F) (varsCNF F) := by
        rw [hspec.1]; let z0 := zVar ρ n ⟨0, by unfold selBits; omega⟩
        have hz0 : z0 ∈ zVars ρ n := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hto : ∀ v : Fin (fnVars ρ n), ReachIn (primalGraph F) Finset.univ v z0 := fun v => by
          by_cases hv : v = z0
          · exact hv ▸ .refl (Finset.mem_univ _)
          · have hall : v ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hpart.2.2.2.2.2.2]; exact Finset.mem_univ _
            exact .step (Finset.mem_univ _) ((Finset.mem_union.1 hall).elim
              (fun h => by rw [(primalGraph F).symm]; exact hspec.2.2.1 _ hz0 v h)
              (fun h => hspec.2.2.2.1 v h _ hz0 hv)) (.refl (Finset.mem_univ _))
        intro a _ b _; exact (hto a).trans (hto b).symm
      have hle1 := (connectedComps_card_le_one_iff _ _).2 hconnF
      have hfin : comps.toFinset = connectedComps (primalGraph F) (varsCNF F) := by ext C; simp [hiff]
      have := List.toFinset_card_of_nodup hnod; rw [hfin] at this; omega
    | @branch_dec _ _ _ S_eff _ _ stHi stLo x hiIdx loIdx hproc _ _ _ _ hcut hx hhi hlo =>
      rcases hproc with ⟨rfl, rfl⟩
      have hvc : ValidCutset (.dynamic 2 3 0 1) F S_eff := by
        rcases hcut with ⟨hneS, _⟩ | ⟨_, hvc⟩; simp at hneS; exact hvc
      have hScard_le : S_eff.card ≤ (zVars ρ n).card := by
        have h1 := hvc.2.2; simp at h1; exact le_trans h1 (minBalancedSepSize_le huniq.1)
      have hSeff_Z : S_eff = zVars ρ n := huniq.2 S_eff hvc.2.1 hScard_le; rw [hSeff_Z] at hx hhi hlo
      have hdom_s : ∀ b : Bool, (PartialAssign.single x b).dom = zVars ρ n \ ((zVars ρ n).erase x) := fun b => by
        rw [PartialAssign.dom_single]; ext w; simp only [Finset.mem_singleton, Finset.mem_sdiff, Finset.mem_erase]
        by_cases hwx : w = x
        · subst hwx; simp [hx]
        · simp [hwx]
      have hcard_er : ((zVars ρ n).erase x).card = selBits ρ n - 1 := by rw [Finset.card_erase_of_mem hx, hpart.2.2.1]
      have h1 := hz_branch (selBits ρ n - 1) ((zVars ρ n).erase x) (PartialAssign.single x true)
        (CompilerState.init (fnVars ρ n)) stHi hiIdx hcard_er (Finset.erase_subset _ _) (hdom_s true) hhi
      have h2 := hz_branch (selBits ρ n - 1) ((zVars ρ n).erase x) (PartialAssign.single x false)
        stHi stLo loIdx hcard_er (Finset.erase_subset _ _) (hdom_s false) hlo
      have hpow_eq : 2 ^ selBits ρ n = 2 * 2 ^ (selBits ρ n - 1) := by
        have hs1 : 1 ≤ selBits ρ n := by unfold selBits; omega
        conv_lhs => rw [show selBits ρ n = (selBits ρ n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hinit_s : (CompilerState.init (fnVars ρ n)).nodes.length = 2 := rfl
      simp only [finalizeNode, CompilerState.addCache, wrapBackbone, CompilerState.pushNode,
        List.length_append, List.length_singleton]
      rw [hpow_eq, Nat.mul_assoc]; linarith
  have h2pow : 2 ^ selBits ρ n ≤ 2 * (12 * ρ + 2) * n := by
    have := two_pow_selBits_le ρ n hn1; have hsum : n + nCol ρ n = (12 * ρ + 2) * n := (by unfold nCol; ring); linarith
  have hmul : 2 ^ selBits ρ n * B ≤ 2 * (12 * ρ + 2) * n * B := Nat.mul_le_mul_right B h2pow
  unfold DecisionDNNF.size; rw [hnodes]
  exact le_trans hroot_le (by change 2 + 2 ^ selBits ρ n * B ≤ 2 + 2 * (12 * ρ + 2) * n * B; omega)

/-! ## Section 6: `Lemma 14`, `Claims 16–21`, `Lemma 15`, and `Theorem 8` -/

/-- **`Lemma 14` (Colnet 2024):** Every tree decomposition `TD` of positive width `w = TD.width`
contains a node `s` whose root-to-`s` bag union `b(p_s)` satisfies `w ≤ |b(p_s)| ≤ 2 * w`. -/
theorem lemma14_exists_balanced_path {N : Nat} {G : UFiniteGraph N} {V : Finset (Fin N)}
    (TD : TreeDecomp G V) (_hw : 0 < TD.width) : ∃ s : Fin TD.numNodes,
      let bp := (TD.tree.pathFromRoot s).toFinset.biUnion TD.bag; TD.width ≤ bp.card ∧ bp.card ≤ 2 * TD.width := by
  classical
  let bp (t : Fin TD.numNodes) : Finset (Fin N) := (TD.tree.pathFromRoot t).toFinset.biUnion TD.bag
  have hmax_ex : ∃ t : Fin TD.numNodes, (TD.bag t).card = TD.width := by
    rcases finset_exists_max (Finset.univ : Finset (Fin TD.numNodes)) (fun t => (TD.bag t).card)
      ⟨TD.tree.root, Finset.mem_univ _⟩ with ⟨t₀, _, ht₀⟩
    exact ⟨t₀, le_antisymm (TD.card_bag_le_width t₀) (Finset.sup_le fun t _ => ht₀ t (Finset.mem_univ _))⟩
  rcases hmax_ex with ⟨t₀, ht₀⟩
  let heavy := (TD.tree.pathFromRoot t₀).toFinset.filter fun s => TD.width ≤ (bp s).card
  have ht₀_in : t₀ ∈ (TD.tree.pathFromRoot t₀).toFinset :=
    List.mem_toFinset.2 ((TD.tree.mem_pathFromRoot_iff t₀ t₀).2 (.refl t₀))
  have ht₀_mem : t₀ ∈ heavy := Finset.mem_filter.2
    ⟨ht₀_in, ht₀ ▸ Finset.card_le_card (Finset.subset_biUnion_of_mem TD.bag ht₀_in)⟩
  rcases finset_exists_min heavy Fin.val ⟨t₀, ht₀_mem⟩ with ⟨s, hs, hs_min⟩
  rcases Finset.mem_filter.1 hs with ⟨hs_path, hs_ge⟩; refine ⟨s, hs_ge, ?_⟩; change (bp s).card ≤ 2 * TD.width
  by_cases hroot : s.val = 0
  · have hsub : bp s ⊆ TD.bag s := Finset.biUnion_subset.2 fun u hu => by
      have hle := ((TD.tree.mem_pathFromRoot_iff s u).1 (List.mem_toFinset.1 hu)).val_le
      have heq : u = s := Fin.ext (by omega); subst heq; exact Finset.Subset.refl _
    have := Finset.card_le_card hsub; have := TD.card_bag_le_width s; omega
  · rcases TD.tree.nonroot_parent s hroot with ⟨p, hp, hplt⟩
    have hp_path : p ∈ (TD.tree.pathFromRoot t₀).toFinset := List.mem_toFinset.2
      ((TD.tree.mem_pathFromRoot_iff t₀ p).2
        (((TD.tree.mem_pathFromRoot_iff t₀ s).1 (List.mem_toFinset.1 hs_path)).trans (.step hp (.refl p))))
    have hp_lt : (bp p).card < TD.width := by
      by_contra hge; push Not at hge; have := hs_min p (Finset.mem_filter.2 ⟨hp_path, hge⟩); omega
    have hsub : bp s ⊆ bp p ∪ TD.bag s := Finset.biUnion_subset.2 fun u hu => by
      cases (TD.tree.mem_pathFromRoot_iff s u).1 (List.mem_toFinset.1 hu) with
      | refl => exact Finset.subset_union_right
      | step hsp hpu =>
        rw [hp] at hsp; cases hsp
        exact Finset.Subset.trans (Finset.subset_biUnion_of_mem TD.bag
          (List.mem_toFinset.2 ((TD.tree.mem_pathFromRoot_iff p u).2 hpu))) Finset.subset_union_left
    have := Finset.card_le_card hsub; have := Finset.card_union_le (bp p) (TD.bag s)
    have := TD.card_bag_le_width s; omega

/- Semantic predicate: node `u` computes `F_{G[U]} ∧ ⋀_{w ∈ L} w`. -/
private def ComputesPosAndLits {N : Nat} (G : UFiniteGraph N) (nodes : List (DecDNNFNode N))
    (u : Nat) (U L : Finset (Fin N)) : Prop :=
  ∀ x : Fin N → Bool, decEvalAt nodes x u = true ↔ (evalCNF (graphPosCNF G U) x = true ∧ ∀ w ∈ L, x w = true)

/- Helper: `OrganizedAt` is inherited along directed edges of `DecisionDNNF`. -/
private theorem organizedAt_of_edge {N : Nat} {G : UFiniteGraph N} {V : Finset (Fin N)}
    {TD : TreeDecomp G V} {nodes : List (DecDNNFNode N)} {u c : Nat}
    (horg : OrganizedAt TD nodes u) (hedge : DecEdge nodes u c) : OrganizedAt TD nodes c := by
  intro p hp a b hab x y hx hy
  exact horg (c :: p) (.cons hedge hp) ⟨a.val + 1, Nat.succ_lt_succ a.isLt⟩
    ⟨b.val + 1, Nat.succ_lt_succ b.isLt⟩ (Nat.succ_lt_succ hab) x y hx hy

/- **`Claim 16` + `Claims 18–19` Peeling Lemma:** If a decomposable `∧`-node `u` computes
`F_{G[U]} ∧ ⋀_{w ∈ L} w` where `G[U]` is connected, `2 ≤ |U|`, and `Disjoint U L`, then a unique
child `c* ∈ kids` contains all of `U` in its variable support and computes
`F_{G[U]} ∧ ⋀_{w ∈ L ∩ var(c*)} w`. -/
private theorem andNode_peel_posCNF {N : Nat} {G : UFiniteGraph N} {nodes : List (DecDNNFNode N)}
    {u : Nat} {kids : List Nat} {U L : Finset (Fin N)}
    (hwf : DecTableWF nodes) (hnd : nodes[u]? = some (.andNode kids))
    (hcomp : ComputesPosAndLits G nodes u U L) (hconn : IsConnectedIn G U) (h2U : 2 ≤ U.card) (hdisj : Disjoint U L) :
    ∃ c ∈ kids, c < u ∧ U ⊆ decVarsAt nodes c ∧ ComputesPosAndLits G nodes c U (L ∩ decVarsAt nodes c) := by
  classical
  have hch := hwf.1 u (.andNode kids) hnd; have hdisj_k := (hwf.2.2 u kids hnd).2
  have heval_and : ∀ x, decEvalAt nodes x u = true ↔ ∀ c ∈ kids, decEvalAt nodes x c = true := fun x => by
    rw [decEvalAt_andNode x hnd (fun c hc => hch c hc), List.all_eq_true]
  have hall1 : ∀ c ∈ kids, decEvalAt nodes (fun _ => true) c = true := (heval_and _).1
    ((hcomp _).2 ⟨(evalCNF_graphPosCNF G U _).2 fun _ _ _ _ _ => Or.inl rfl, fun _ _ => rfl⟩)
  have hdisj_ne : ∀ (p q : Fin kids.length), p ≠ q →
      Disjoint (decVarsAt nodes kids[p]) (decVarsAt nodes kids[q]) := fun p q hne => by
    by_cases hlt : p.val < q.val
    · exact hdisj_k p q hlt
    · exact (hdisj_k q p (Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun h => hne (Fin.ext h.symm)))).symm
  have hedge_child : ∀ a ∈ U, ∀ b ∈ U, G.adj a b = true →
      ∃ idx : Fin kids.length, a ∈ decVarsAt nodes kids[idx] ∧ b ∈ decVarsAt nodes kids[idx] := by
    intro a ha b hb hadj; have hne : a ≠ b := fun h => by subst h; rw [G.loopless] at hadj; cases hadj
    let xab : Fin N → Bool := fun z => if z = a ∨ z = b then false else true
    let xa : Fin N → Bool := fun z => if z = a then false else true
    let xb : Fin N → Bool := fun z => if z = b then false else true
    have hsat_single : ∀ v ∈ U, ∀ c ∈ kids, decEvalAt nodes (fun z => if z = v then false else true) c = true :=
      fun v hv => (heval_and _).1 ((hcomp _).2 ⟨(evalCNF_graphPosCNF G U _).2 fun p _ q _ hpq => by
        have hpq_ne : p ≠ q := fun h => by subst h; rw [G.loopless] at hpq; cases hpq
        by_cases hp : p = v <;> by_cases hq : q = v <;> simp_all,
        fun w hw => by simp [show w ≠ v from fun h => Finset.disjoint_left.1 hdisj hv (h ▸ hw)]⟩)
    have hfab : decEvalAt nodes xab u = false := by
      rw [Bool.eq_false_iff]; intro ht
      have h1 := ((evalCNF_graphPosCNF G U xab).1 ((hcomp xab).1 ht).1) a ha b hb hadj; simp [xab] at h1
    have hex_f : ∃ c ∈ kids, decEvalAt nodes xab c = false := by
      by_contra hall; push Not at hall
      have ht : decEvalAt nodes xab u = true := (heval_and xab).2 fun c hc => by
        cases hce : decEvalAt nodes xab c with | true => rfl | false => exact False.elim (hall c hc hce)
      rw [ht] at hfab; cases hfab
    rcases hex_f with ⟨c, hc, hcf⟩; rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩; refine ⟨⟨j, hj⟩, ?_, ?_⟩
    · by_contra ha_not
      have heq := decEvalAt_eq_of_agree_on_vars nodes kids[j] xab xb fun z hz => by
        have hza : z ≠ a := fun h => ha_not (h ▸ hz); simp [xab, xb, hza]
      rw [hcf, hsat_single b hb _ hc] at heq; cases heq
    · by_contra hb_not
      have heq := decEvalAt_eq_of_agree_on_vars nodes kids[j] xab xa fun z hz => by
        have hzb : z ≠ b := fun h => hb_not (h ▸ hz); simp [xab, xa, hzb]
      rw [hcf, hsat_single a ha _ hc] at heq; cases heq
  rcases Finset.one_lt_card.1 (by omega : 1 < U.card) with ⟨u₀, hu₀, u₁, hu₁, hne01⟩
  have ⟨w₀, hw₀, hadj0⟩ : ∃ w₀ ∈ U, G.adj u₀ w₀ = true := by
    cases hconn u₀ hu₀ u₁ hu₁ with
    | refl => exact False.elim (hne01 rfl)
    | step _ hadj hrest => exact ⟨_, hrest.mem_left, hadj⟩
  rcases hedge_child u₀ hu₀ w₀ hw₀ hadj0 with ⟨idxStar, hu₀_in, _⟩; let cStar := kids[idxStar]
  have hU_sub : U ⊆ decVarsAt nodes cStar := fun v hv =>
    reachIn_preserve (P := fun z => z ∈ decVarsAt nodes cStar) (fun a b ha hb hadj ha_in => by
      rcases hedge_child a ha b hb hadj with ⟨idx', ha', hb'⟩
      have heq : idx' = idxStar := by
        by_contra hne'; exact Finset.disjoint_left.1 (hdisj_ne idx' idxStar hne') ha' ha_in
      rw [heq] at hb'; exact hb') (hconn u₀ hu₀ v hv) hu₀_in
  refine ⟨cStar, List.getElem_mem idxStar.isLt, hch cStar (List.getElem_mem idxStar.isLt), hU_sub, fun x => ?_⟩
  let x₁ : Fin N → Bool := fun z => if z ∈ decVarsAt nodes cStar then x z else true
  have hcStar_eq : decEvalAt nodes x cStar = decEvalAt nodes x₁ cStar :=
    decEvalAt_eq_of_agree_on_vars nodes cStar x x₁ fun z hz => by simp [x₁, hz]
  have hother_true : ∀ c ∈ kids, c ≠ cStar → decEvalAt nodes x₁ c = true := by
    intro c hc hne; rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
    have hjne : (⟨j, hj⟩ : Fin kids.length) ≠ idxStar :=
      fun h => hne (congrArg (fun idx : Fin kids.length => kids[idx]) h)
    rw [decEvalAt_eq_of_agree_on_vars nodes kids[j] x₁ (fun _ => true) fun z hz => by
      have hznot : z ∉ decVarsAt nodes cStar := Finset.disjoint_left.1 (hdisj_ne ⟨j, hj⟩ idxStar hjne) hz
      simp only [x₁, hznot, ↓reduceIte]]
    exact hall1 _ hc
  have hu_iff : decEvalAt nodes x₁ u = true ↔ decEvalAt nodes x cStar = true := by
    rw [heval_and, hcStar_eq]; refine ⟨fun h => h cStar (List.getElem_mem idxStar.isLt), fun hc c hcm => ?_⟩
    by_cases he : c = cStar; exact he ▸ hc; exact hother_true c hcm he
  rw [← hu_iff, hcomp x₁]
  have hpos_eq : evalCNF (graphPosCNF G U) x₁ = true ↔ evalCNF (graphPosCNF G U) x = true := by
    rw [evalCNF_graphPosCNF, evalCNF_graphPosCNF]
    exact ⟨fun h a ha b hb hab => by simpa [x₁, hU_sub ha, hU_sub hb] using h a ha b hb hab,
           fun h a ha b hb hab => by simpa [x₁, hU_sub ha, hU_sub hb] using h a ha b hb hab⟩
  rw [hpos_eq]; refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun w hw => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun w hw => ?_⟩⟩
  · have := h2 w (Finset.mem_inter.1 hw).1; simp [x₁, (Finset.mem_inter.1 hw).2] at this; exact this
  · by_cases hwm : w ∈ decVarsAt nodes cStar
    · simp [x₁, hwm, h2 w (Finset.mem_inter.2 ⟨hw, hwm⟩)]
    · simp [x₁, hwm]

/- Helper (`Claims 17–20`): walking from `C'.root` following `γ : S' → Bool` reaches a node
computing `graphPosCNF G_H (V \ (S' ∪ η(S0 γ S'))) ∧ L` for some `L ⊆ η(S0 γ S')`. -/
private theorem claims17_20_walk {N : Nat} {G_F G_H : UFiniteGraph N} {V S' : Finset (Fin N)} {η : Fin N → Fin N}
    (TD : TreeDecomp G_F Finset.univ) (s : Fin TD.numNodes) (C' : DecisionDNNF N)
    (hwf : DecWellFormed C') (horg : IsOrganizedBy TD C')
    (heval : ∀ x, evalDecDNNF C' x = evalCNF (graphPosCNF G_H V) x)
    (hS'V : S' ⊆ V) (hη_mem : ∀ v ∈ S', η v ∈ V ∧ η v ∉ S') (hη_inj : ∀ u ∈ S', ∀ v ∈ S', η u = η v → u = v)
    (huniq : ∀ v ∈ S', ∀ w ∈ V, G_H.adj v w = true ↔ w = η v) (hcore2 : 2 ≤ (V \ (S' ∪ S'.image η)).card)
    (hconn_rm : ∀ S'' ⊆ S', IsConnectedIn G_H (V \ (S'' ∪ S''.image η)))
    (hη_ext : ∀ v ∈ S', ∃ w ∈ V \ (S' ∪ S'.image η), G_H.adj (η v) w = true)
    (hpath_in : ∀ x ∈ S', TD.topNode x ∈ TD.tree.pathFromRoot s)
    (hpath_out : ∀ v ∈ V \ S', TD.topNode v ∉ TD.tree.pathFromRoot s) (γ : {v : Fin N // v ∈ S'} → Bool) :
    let S0 := S'.filter fun v => ∃ h : v ∈ S', γ ⟨v, h⟩ = false
    ∃ u : Fin C'.nodes.length, ∃ L ⊆ S0.image η, ComputesPosAndLits G_H C'.nodes u.val (V \ (S' ∪ S0.image η)) L := by
  classical
  let upd (x : Fin N → Bool) (v : Fin N) (b : Bool) : Fin N → Bool := fun z => if z = v then b else x z
  have hclaim17 : ∀ x ∈ S', ∀ v ∈ V \ S', ¬ TD.tree.IsDescendantOf (TD.topNode x) (TD.topNode v) :=
    fun x hx v hv hdesc => hpath_out v hv ((TD.tree.mem_pathFromRoot_iff s _).2
      (((TD.tree.mem_pathFromRoot_iff s _).1 (hpath_in x hx)).trans hdesc))
  have hUA_props : ∀ (A A0 : Finset (Fin N)), A0 ⊆ A → A ⊆ S' →
      2 ≤ (V \ (A ∪ A0.image η)).card ∧ IsConnectedIn G_H (V \ (A ∪ A0.image η)) := by
    intro A A0 hA0A hAS'; let Base := V \ (A ∪ A.image η); let U := V \ (A ∪ A0.image η)
    have hcore_sub : V \ (S' ∪ S'.image η) ⊆ Base := Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (Finset.union_subset_union hAS' (Finset.image_subset_image hAS'))
    have hBase_sub : Base ⊆ U := Finset.sdiff_subset_sdiff (Finset.Subset.refl _)
      (Finset.union_subset_union (Finset.Subset.refl _) (Finset.image_subset_image hA0A))
    refine ⟨le_trans hcore2 (le_trans (Finset.card_le_card hcore_sub) (Finset.card_le_card hBase_sub)), ?_⟩
    have htoBase : ∀ z ∈ U, ∃ w ∈ Base, ReachIn G_H U z w := fun z hz => by
      by_cases hzb : z ∈ Base
      · exact ⟨z, hzb, .refl hz⟩
      · have hzsd := Finset.mem_sdiff.1 hz
        have hzimg : z ∈ A.image η := by
          by_contra hnot; exact hzb (Finset.mem_sdiff.2 ⟨hzsd.1, fun hu =>
            (Finset.mem_union.1 hu).elim (fun h => hzsd.2 (Finset.mem_union_left _ h)) hnot⟩)
        rcases Finset.mem_image.1 hzimg with ⟨a, ha, rfl⟩; rcases hη_ext a (hAS' ha) with ⟨w, hw, hadj⟩
        exact ⟨w, hcore_sub hw, .step hz hadj (.refl (hBase_sub (hcore_sub hw)))⟩
    intro a ha b hb; rcases htoBase a ha with ⟨wa, hwa, hra⟩; rcases htoBase b hb with ⟨wb, hwb, hrb⟩
    exact hra.trans (((hconn_rm A hAS' wa hwa wb hwb).mono hBase_sub).trans hrb.symm)
  let S0Of (A : Finset (Fin N)) : Finset (Fin N) := A.filter fun v => ∃ h : v ∈ S', γ ⟨v, h⟩ = false
  suffices ∀ (u : Nat) (hu : u < C'.nodes.length) (A L : Finset (Fin N)),
      OrganizedAt TD C'.nodes u → A ⊆ S' → L ⊆ (S0Of A).image η →
      ComputesPosAndLits G_H C'.nodes u (V \ (A ∪ (S0Of A).image η)) L →
      ∃ w : Fin C'.nodes.length, ∃ L' ⊆ (S0Of S').image η,
        ComputesPosAndLits G_H C'.nodes w.val (V \ (S' ∪ (S0Of S').image η)) L' from
    this C'.root hwf.1 ∅ ∅ horg (Finset.empty_subset _) (Finset.empty_subset _) fun x => by
      simpa [S0Of, evalDecDNNF] using congrArg (· = true) (heval x)
  intro u; induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu A L horu hAS' hLsub hcomp; let A0 := S0Of A; let U := V \ (A ∪ A0.image η)
    have hA0A : A0 ⊆ A := Finset.filter_subset _ _; rcases hUA_props A A0 hA0A hAS' with ⟨hU2, hUconn⟩
    change 2 ≤ U.card at hU2
    have hdisjUL : Disjoint U L := Finset.disjoint_left.2 fun z hzU hzL =>
      (Finset.mem_sdiff.1 hzU).2 (Finset.mem_union_right _ (hLsub hzL))
    have hnd : C'.nodes[u]? = some C'.nodes[u] := List.getElem?_eq_getElem hu; have hch := hwf.2.1 u C'.nodes[u] hnd
    cases hcase : C'.nodes[u] with
    | sink b =>
      rw [hcase] at hnd; exfalso
      have ht : decEvalAt C'.nodes (fun _ => true) u = true :=
        (hcomp _).2 ⟨(evalCNF_graphPosCNF G_H U _).2 fun _ _ _ _ _ => Or.inl rfl, fun _ _ => rfl⟩
      rcases Finset.one_lt_card.1 (by omega : 1 < U.card) with ⟨a, ha, b₀, hb₀, hne⟩
      have ⟨w, hw, hadj⟩ : ∃ w ∈ U, G_H.adj a w = true := by
        cases hUconn a ha b₀ hb₀ with
        | refl => exact False.elim (hne rfl)
        | step _ h hrest => exact ⟨_, hrest.mem_left, h⟩
      let xaw : Fin N → Bool := fun z => if z = a ∨ z = w then false else true
      have hf : decEvalAt C'.nodes xaw u = false := by
        rw [Bool.eq_false_iff]; intro ht'
        have := ((evalCNF_graphPosCNF G_H U xaw).1 ((hcomp xaw).1 ht').1) a ha w hw hadj; simp [xaw] at this
      rw [decEvalAt_sink C'.nodes _ hnd] at ht hf; rw [ht] at hf; cases hf
    | andNode kids =>
      rw [hcase] at hnd; rcases andNode_peel_posCNF hwf.2 hnd hcomp hUconn hU2 hdisjUL with ⟨c, hc, hcu, _, hc_comp⟩
      exact ih c hcu (Nat.lt_trans hcu hu) A (L ∩ decVarsAt C'.nodes c)
        (organizedAt_of_edge horu ⟨_, hnd, hc⟩) hAS' (Finset.Subset.trans Finset.inter_subset_left hLsub) hc_comp
    | dec v lo hi =>
      rw [hcase] at hnd hch; have hlo_lt : lo < u := hch lo (by simp [DecDNNFNode.children])
      have hhi_lt : hi < u := hch hi (by simp [DecDNNFNode.children]); have hro := hwf.2.2.1 u v lo hi hnd
      have heval_branch : ∀ (b : Bool) (x : Fin N → Bool), decEvalAt C'.nodes x (if b then hi else lo) = true ↔
          (evalCNF (graphPosCNF G_H U) (upd x v b) = true ∧ ∀ w ∈ L, upd x v b w = true) := fun b x => by
        rw [← hcomp (upd x v b)]
        have h1 : decEvalAt C'.nodes (upd x v b) u = decEvalAt C'.nodes (upd x v b) (if b then hi else lo) := by
          rw [decEvalAt_dec (upd x v b) hnd hlo_lt hhi_lt]; cases b <;> simp [upd]
        have h2 : decEvalAt C'.nodes (upd x v b) (if b then hi else lo) =
            decEvalAt C'.nodes x (if b then hi else lo) :=
          decEvalAt_eq_of_agree_on_vars C'.nodes _ _ x fun z hz => by
            have hzv : z ≠ v := fun h => by subst h; cases b <;> simp at hz; exact hro.1 hz; exact hro.2 hz
            simp [upd, hzv]
        rw [h1, h2]
      have hmemU : ∀ z ∈ S' \ A, z ∈ U ∧ η z ∈ U := fun z hz => by
        rcases Finset.mem_sdiff.1 hz with ⟨hzS', hzA⟩
        exact ⟨Finset.mem_sdiff.2 ⟨hS'V hzS', fun hu' => (Finset.mem_union.1 hu').elim hzA fun h2 => by
            rcases Finset.mem_image.1 h2 with ⟨a, ha, heq⟩; exact (hη_mem a (hAS' (hA0A ha))).2 (heq ▸ hzS')⟩,
          Finset.mem_sdiff.2 ⟨(hη_mem z hzS').1, fun hu' => (Finset.mem_union.1 hu').elim
            (fun h1 => (hη_mem z hzS').2 (hAS' h1)) fun h2 => by
              rcases Finset.mem_image.1 h2 with ⟨a, ha, heq⟩
              exact hzA (hη_inj a (hAS' (hA0A ha)) z hzS' heq ▸ hA0A ha)⟩⟩
      have hpos_upd : v ∉ U → ∀ x, (evalCNF (graphPosCNF G_H U) (upd x v true) = true) ↔
          (evalCNF (graphPosCNF G_H U) x = true) := fun hvU' x => by
        rw [evalCNF_graphPosCNF, evalCNF_graphPosCNF]
        exact ⟨fun h p hp q hq hab => by
            have hpv : p ≠ v := fun e => hvU' (e ▸ hp); have hqv : q ≠ v := fun e => hvU' (e ▸ hq)
            simpa [upd, hpv, hqv] using h p hp q hq hab,
          fun h p hp q hq hab => by
            have hpv : p ≠ v := fun e => hvU' (e ▸ hp); have hqv : q ≠ v := fun e => hvU' (e ▸ hq)
            simpa [upd, hpv, hqv] using h p hp q hq hab⟩
      have hL_upd : v ∉ L → ∀ x, (∀ w ∈ L, upd x v true w = true) ↔ (∀ w ∈ L, x w = true) := fun hvL' x =>
        ⟨fun h w hw => by have hwv : w ≠ v := fun e => hvL' (e ▸ hw); simpa [upd, hwv] using h w hw,
         fun h w hw => by have hwv : w ≠ v := fun e => hvL' (e ▸ hw); simpa [upd, hwv] using h w hw⟩
      by_cases hvSA : v ∈ S' \ A
      · rcases Finset.mem_sdiff.1 hvSA with ⟨hvS', hvA⟩; let b := γ ⟨v, hvS'⟩
        rcases hmemU v hvSA with ⟨hvU, hηvU⟩
        have hvnotL : v ∉ L := fun h => Finset.disjoint_left.1 hdisjUL hvU h
        have hA'sub : insert v A ⊆ S' := Finset.insert_subset_iff.2 ⟨hvS', hAS'⟩
        cases hb : b with
        | true =>
          have hS0eq : S0Of (insert v A) = A0 := by
            ext z; simp only [A0, S0Of, Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1.elim (fun he => by
              subst he; rcases h2 with ⟨_, hfl⟩; simp [b, hb] at hfl) id, h2⟩, fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
          have hU'eq : V \ (insert v A ∪ (S0Of (insert v A)).image η) = U.erase v := by
            rw [hS0eq]; ext z; simp [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase]; tauto
          refine ih hi hhi_lt (Nat.lt_trans hhi_lt hu) (insert v A) L
            (organizedAt_of_edge horu ⟨_, hnd, by simp [DecDNNFNode.children]⟩) hA'sub (hS0eq ▸ hLsub) fun x => ?_
          have hbr := heval_branch true x; simp only [↓reduceIte] at hbr; rw [hbr, hU'eq, hL_upd hvnotL x]
          rw [evalCNF_graphPosCNF, evalCNF_graphPosCNF]; constructor
          · rintro ⟨h1, h2⟩; refine ⟨fun p hp q hq hpq => ?_, h2⟩
            have hp' := Finset.mem_erase.1 hp; have hq' := Finset.mem_erase.1 hq
            simpa [upd, hp'.1, hq'.1] using h1 p hp'.2 q hq'.2 hpq
          · rintro ⟨h1, h2⟩; refine ⟨fun p hp q hq hpq => ?_, h2⟩
            by_cases hpv : p = v
            · subst p; exact Or.inl (by simp [upd])
            · by_cases hqv : q = v
              · subst q; exact Or.inr (by simp [upd])
              · simpa [upd, hpv, hqv] using h1 p (Finset.mem_erase.2 ⟨hpv, hp⟩) q (Finset.mem_erase.2 ⟨hqv, hq⟩) hpq
        | false =>
          have hS0eq : S0Of (insert v A) = insert v A0 := by
            ext z; simp only [A0, S0Of, Finset.mem_filter, Finset.mem_insert]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim Or.inl (fun h => Or.inr ⟨h, h2⟩),
                   fun h => h.elim (fun he => ⟨Or.inl he, he ▸ ⟨hvS', hb⟩⟩) (fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩)⟩
          have hU'eq : V \ (insert v A ∪ (S0Of (insert v A)).image η) = (U.erase v).erase (η v) := by
            rw [hS0eq, Finset.image_insert]; ext z
            simp [U, Finset.mem_sdiff, Finset.mem_union, Finset.mem_erase, Finset.mem_insert]; tauto
          have hL'sub : insert (η v) L ⊆ (S0Of (insert v A)).image η := by
            rw [hS0eq, Finset.image_insert]; exact Finset.insert_subset_insert _ hLsub
          refine ih lo hlo_lt (Nat.lt_trans hlo_lt hu) (insert v A) (insert (η v) L)
            (organizedAt_of_edge horu ⟨_, hnd, by simp [DecDNNFNode.children]⟩) hA'sub hL'sub fun x => ?_
          have hbr := heval_branch false x; simp only [Bool.false_eq_true, ↓reduceIte] at hbr; rw [hbr, hU'eq]
          rw [evalCNF_graphPosCNF, evalCNF_graphPosCNF]
          have hη_ne_v : η v ≠ v := fun h => (hη_mem v hvS').2 (by rw [h]; exact hvS'); constructor
          · rintro ⟨h1, h2⟩
            have hη_t : x (η v) = true := by
              have := h1 v hvU (η v) hηvU ((huniq v hvS' (η v) (hη_mem v hvS').1).2 rfl)
              simpa [upd, hη_ne_v] using this
            refine ⟨fun p hp q hq hpq => ?_, fun w hw => ?_⟩
            · rcases Finset.mem_erase.1 hp with ⟨_, hp'⟩; rcases Finset.mem_erase.1 hp' with ⟨hpv, hpU⟩
              rcases Finset.mem_erase.1 hq with ⟨_, hq'⟩; rcases Finset.mem_erase.1 hq' with ⟨hqv, hqU⟩
              simpa [upd, hpv, hqv] using h1 p hpU q hqU hpq
            · rcases Finset.mem_insert.1 hw with rfl | hwL
              · exact hη_t
              · simpa [upd, show w ≠ v from fun he => hvnotL (he ▸ hwL)] using h2 w hwL
          · rintro ⟨h1, h2⟩
            have hη_t : x (η v) = true := h2 (η v) (Finset.mem_insert_self _ _)
            refine ⟨fun p hp q hq hpq => ?_, fun w hw => ?_⟩
            · by_cases hpv : p = v
              · rw [hpv] at hpq; have hqη : q = η v := (huniq v hvS' q (Finset.mem_sdiff.1 hq).1).1 hpq
                rw [hqη]; exact Or.inr (by simp [upd, hη_ne_v, hη_t])
              · by_cases hqv : q = v
                · rw [hqv] at hpq
                  have hpη : p = η v := (huniq v hvS' p (Finset.mem_sdiff.1 hp).1).1 (by rw [G_H.symm]; exact hpq)
                  rw [hpη]; exact Or.inl (by simp [upd, hη_ne_v, hη_t])
                · by_cases hpη : p = η v
                  · rw [hpη]; exact Or.inl (by simp [upd, hη_ne_v, hη_t])
                  · by_cases hqη : q = η v
                    · rw [hqη]; exact Or.inr (by simp [upd, hη_ne_v, hη_t])
                    · simpa [upd, hpv, hqv] using h1 p (Finset.mem_erase.2 ⟨hpη, Finset.mem_erase.2 ⟨hpv, hp⟩⟩)
                        q (Finset.mem_erase.2 ⟨hqη, Finset.mem_erase.2 ⟨hqv, hq⟩⟩) hpq
            · simpa [upd, show w ≠ v from fun he => hvnotL (he ▸ hw)] using h2 w (Finset.mem_insert_of_mem hw)
      · by_cases hvL : v ∈ L
        · refine ih hi hhi_lt (Nat.lt_trans hhi_lt hu) A (L.erase v)
            (organizedAt_of_edge horu ⟨_, hnd, by simp [DecDNNFNode.children]⟩) hAS'
            (Finset.Subset.trans (Finset.erase_subset _ _) hLsub) fun x => ?_
          have hbr := heval_branch true x; simp only [↓reduceIte] at hbr
          rw [hbr, hpos_upd (fun h => Finset.disjoint_left.1 hdisjUL h hvL) x]
          refine ⟨fun ⟨h1, h2⟩ => ⟨h1, fun w hw => ?_⟩, fun ⟨h1, h2⟩ => ⟨h1, fun w hw => ?_⟩⟩
          · rcases Finset.mem_erase.1 hw with ⟨hne, hwL⟩; simpa [upd, hne] using h2 w hwL
          · by_cases hwe : w = v
            · simp [upd, hwe]
            · simpa [upd, hwe] using h2 w (Finset.mem_erase.2 ⟨hwe, hw⟩)
        · by_cases hvU : v ∈ U
          · have hvVS' : v ∈ V \ S' := Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hvU).1, fun hvS' =>
              hvSA (Finset.mem_sdiff.2 ⟨hvS', fun hvA => (Finset.mem_sdiff.1 hvU).2 (Finset.mem_union_left _ hvA)⟩)⟩
            have hAeq : A = S' := Finset.Subset.antisymm hAS' fun x hxS' => by
              by_contra hxA; rcases hmemU x (Finset.mem_sdiff.2 ⟨hxS', hxA⟩) with ⟨hxU, hηxU⟩
              have hx_in_vars : x ∈ decVarsAt C'.nodes u := by
                by_contra hxnot; let xg : Fin N → Bool := fun z => if z = η x then false else true
                let xb : Fin N → Bool := fun z => if z = x ∨ z = η x then false else true
                have hg : decEvalAt C'.nodes xg u = true := (hcomp xg).2
                  ⟨(evalCNF_graphPosCNF G_H U xg).2 fun p _ q _ hpq => by
                     have hne : p ≠ q := fun h => by subst h; rw [G_H.loopless] at hpq; cases hpq
                     by_cases hp : p = η x
                     · exact Or.inr (by simp [xg, show q ≠ η x from fun e => hne (hp.trans e.symm)])
                     · exact Or.inl (by simp [xg, hp]),
                   fun w hw => by simp [xg, show w ≠ η x from fun e => Finset.disjoint_left.1 hdisjUL hηxU (e ▸ hw)]⟩
                have hb : decEvalAt C'.nodes xb u = false := by
                  rw [Bool.eq_false_iff]; intro ht
                  have := ((evalCNF_graphPosCNF G_H U xb).1 ((hcomp xb).1 ht).1) x hxU (η x) hηxU
                    ((huniq x hxS' (η x) (hη_mem x hxS').1).2 rfl)
                  simp [xb] at this
                have heq := decEvalAt_eq_of_agree_on_vars C'.nodes u xg xb fun z hz => by
                  have hzx : z ≠ x := fun e => hxnot (e ▸ hz); simp [xg, xb, hzx]
                rw [hg, hb] at heq; cases heq
              rcases exists_path_decVar_of_mem_decVarsAt hwf.2 hu hx_in_vars with ⟨p, hp, w, hw, hdec_w⟩
              rcases List.mem_iff_getElem.1 hw with ⟨j, hj, rfl⟩
              have hj0 : 0 < j := by
                by_contra hj0'; have : j = 0 := by omega
                subst this; rcases hdec_w with ⟨lo', hi', hnd'⟩; simp only [List.getElem_cons_zero] at hnd'
                rw [hnd] at hnd'; cases hnd'; exact (Finset.mem_sdiff.1 hvVS').2 hxS'
              exact hclaim17 x hxS' v hvVS' (horu p hp ⟨0, Nat.zero_lt_succ _⟩ ⟨j, hj⟩ hj0 v x ⟨lo, hi, hnd⟩ hdec_w)
            subst hAeq; exact ⟨⟨u, hu⟩, L, hLsub, hcomp⟩
          · refine ih hi hhi_lt (Nat.lt_trans hhi_lt hu) A L
              (organizedAt_of_edge horu ⟨_, hnd, by simp [DecDNNFNode.children]⟩) hAS' hLsub fun x => ?_
            have hbr := heval_branch true x; simp only [↓reduceIte] at hbr
            rw [hbr, hpos_upd hvU x, hL_upd hvL x]

/- **`Claims 17–21` Exponential Lower Bound:** Any well-formed `DecisionDNNF` circuit `C'`
representing `graphPosCNF G_H V` and organized by `TD` on a spine-visibility geometry `(V, S', η)`
separated by a root-to-`s` path has size at least `2 ^ S'.card`. -/
private theorem claims16_21_posCNF_exp_lb {N : Nat} {G_F G_H : UFiniteGraph N}
    {V S' : Finset (Fin N)} {η : Fin N → Fin N}
    (TD : TreeDecomp G_F Finset.univ) (s : Fin TD.numNodes) (C' : DecisionDNNF N)
    (hwf : DecWellFormed C') (horg : IsOrganizedBy TD C')
    (heval : ∀ x, evalDecDNNF C' x = evalCNF (graphPosCNF G_H V) x)
    (hS'V : S' ⊆ V) (hη_mem : ∀ v ∈ S', η v ∈ V ∧ η v ∉ S') (hη_inj : ∀ u ∈ S', ∀ v ∈ S', η u = η v → u = v)
    (huniq : ∀ v ∈ S', ∀ w ∈ V, G_H.adj v w = true ↔ w = η v) (hcore2 : 2 ≤ (V \ (S' ∪ S'.image η)).card)
    (hconn_rm : ∀ S'' ⊆ S', IsConnectedIn G_H (V \ (S'' ∪ S''.image η)))
    (hη_ext : ∀ v ∈ S', ∃ w ∈ V \ (S' ∪ S'.image η), G_H.adj (η v) w = true)
    (hpath_in : ∀ x ∈ S', TD.topNode x ∈ TD.tree.pathFromRoot s)
    (hpath_out : ∀ v ∈ V \ S', TD.topNode v ∉ TD.tree.pathFromRoot s) : 2 ^ S'.card ≤ C'.size := by
  classical
  let S0 (γ : {v : Fin N // v ∈ S'} → Bool) : Finset (Fin N) := S'.filter fun v => ∃ h : v ∈ S', γ ⟨v, h⟩ = false
  have hwalk := claims17_20_walk TD s C' hwf horg heval hS'V hη_mem hη_inj huniq hcore2 hconn_rm
    hη_ext hpath_in hpath_out
  let endNode : ({v : Fin N // v ∈ S'} → Bool) → Fin C'.nodes.length := fun γ => (hwalk γ).choose
  have hinj_end : Function.Injective endNode := by
    intro γ₁ γ₂ heq; rcases (hwalk γ₁).choose_spec with ⟨L₁, hL₁, hc₁⟩
    rcases (hwalk γ₂).choose_spec with ⟨L₂, hL₂, hc₂⟩
    have hval_eq : (endNode γ₁).val = (endNode γ₂).val := congrArg Fin.val heq
    change ComputesPosAndLits G_H C'.nodes (endNode γ₁).val _ L₁ at hc₁
    change ComputesPosAndLits G_H C'.nodes (endNode γ₂).val _ L₂ at hc₂; rw [← hval_eq] at hc₂
    funext ⟨v, hvS'⟩; by_contra hne
    have hsep : ∀ (g1 g2 : {v : Fin N // v ∈ S'} → Bool) (La Lb : Finset (Fin N)),
        La ⊆ (S0 g1).image η → Lb ⊆ (S0 g2).image η →
        ComputesPosAndLits G_H C'.nodes (endNode γ₁).val (V \ (S' ∪ (S0 g1).image η)) La →
        ComputesPosAndLits G_H C'.nodes (endNode γ₁).val (V \ (S' ∪ (S0 g2).image η)) Lb →
        g1 ⟨v, hvS'⟩ = true → g2 ⟨v, hvS'⟩ = false → False := by
      intro g1 g2 La Lb hLa hLb hca hcb hg1 hg2; rcases hη_ext v hvS' with ⟨w, hwCore, hadj⟩
      have hη_in_U1 : η v ∈ V \ (S' ∪ (S0 g1).image η) := Finset.mem_sdiff.2 ⟨(hη_mem v hvS').1, fun hu => by
        rcases Finset.mem_union.1 hu with h1 | h2
        · exact (hη_mem v hvS').2 h1
        · rcases Finset.mem_image.1 h2 with ⟨a, ha, he⟩
          have hae := hη_inj a (Finset.mem_filter.1 ha).1 v hvS' he; subst hae
          rcases (Finset.mem_filter.1 ha).2 with ⟨_, hfl⟩; rw [hg1] at hfl; cases hfl⟩
      have hη_not_La : η v ∉ La := fun h => (Finset.mem_sdiff.1 hη_in_U1).2 (Finset.mem_union_right _ (hLa h))
      have hw_not_img : ∀ g, w ∉ (S0 g).image η := fun g h =>
        (Finset.mem_sdiff.1 hwCore).2 (Finset.mem_union_right _
          (Finset.image_subset_image (Finset.filter_subset _ _) h))
      have hw_in_U1 : w ∈ V \ (S' ∪ (S0 g1).image η) := Finset.mem_sdiff.2
        ⟨(Finset.mem_sdiff.1 hwCore).1, fun h => (Finset.mem_union.1 h).elim
          (fun h1 => (Finset.mem_sdiff.1 hwCore).2 (Finset.mem_union_left _ h1)) (hw_not_img g1)⟩
      have hη_not_U2 : η v ∉ V \ (S' ∪ (S0 g2).image η) := fun h =>
        (Finset.mem_sdiff.1 h).2 (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hvS', hvS', hg2⟩)))
      by_cases hη_Lb : η v ∈ Lb
      · let x₁ : Fin N → Bool := fun z => if z = η v then false else true
        have ht1 : decEvalAt C'.nodes x₁ (endNode γ₁).val = true := (hca x₁).2
          ⟨(evalCNF_graphPosCNF G_H _ x₁).2 fun p _ q _ hpq => by
             have hne' : p ≠ q := fun h => by subst h; rw [G_H.loopless] at hpq; cases hpq
             by_cases hp : p = η v
             · exact Or.inr (by simp [x₁, show q ≠ η v from fun e => hne' (hp.trans e.symm)])
             · exact Or.inl (by simp [x₁, hp]),
           fun z hz => by simp [x₁, show z ≠ η v from fun e => hη_not_La (e ▸ hz)]⟩
        have hf2 := ((hcb x₁).1 ht1).2 (η v) hη_Lb; simp [x₁] at hf2
      · let x₂ : Fin N → Bool := fun z => if z = η v ∨ z = w then false else true
        have ht2 : decEvalAt C'.nodes x₂ (endNode γ₁).val = true := (hcb x₂).2
          ⟨(evalCNF_graphPosCNF G_H _ x₂).2 fun p hp q hq hpq => by
             have hne' : p ≠ q := fun h => by subst h; rw [G_H.loopless] at hpq; cases hpq
             have hpη : p ≠ η v := fun e => hη_not_U2 (e ▸ hp); have hqη : q ≠ η v := fun e => hη_not_U2 (e ▸ hq)
             by_cases hpw : p = w
             · exact Or.inr (by simp [x₂, hqη, show q ≠ w from fun e => hne' (hpw.trans e.symm)])
             · exact Or.inl (by simp [x₂, hpη, hpw]),
           fun z hz => by
             have hzη : z ≠ η v := fun e => hη_Lb (e ▸ hz); have hzw : z ≠ w := fun e => hw_not_img g2 (e ▸ hLb hz)
             simp [x₂, hzη, hzw]⟩
        have hf1 := ((evalCNF_graphPosCNF G_H _ x₂).1 ((hca x₂).1 ht2).1) (η v) hη_in_U1 w hw_in_U1 hadj
        simp [x₂] at hf1
    cases h1 : γ₁ ⟨v, hvS'⟩ <;> cases h2 : γ₂ ⟨v, hvS'⟩
    · exact hne (h1.trans h2.symm)
    · exact hsep γ₂ γ₁ L₂ L₁ hL₂ hL₁ hc₂ hc₁ h2 h1
    · exact hsep γ₁ γ₂ L₁ L₂ hL₁ hL₂ hc₁ hc₂ h1 h2
    · exact hne (h1.trans h2.symm)
  have hcard := Fintype.card_le_of_injective endNode hinj_end
  simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_fin, DecisionDNNF.size] using hcard

/-- **`Lemma 15` (Colnet 2024):** For every `ρ ≥ 1`, `n ≥ fnThreshold ρ`, tree decomposition `TD`
of `primalGraph (hardFnCNF hn1)` of width `≤ 2 * ρ * n`, and well-formed `DecisionDNNF` circuit `C`
representing `hardFnCNF hn1` and organized by `TD`, there exists `k` with
`Nat.sqrt n ≤ 16 * k` and `2 ^ k ≤ C.size`. -/
theorem lemma15_organized_exp_lb {ρ n : Nat} (hρ : 1 ≤ ρ) (hn : fnThreshold ρ ≤ n)
    (TD : TreeDecomp (primalGraph (hardFnCNF (ρ := ρ) (by unfold fnThreshold at hn; omega : 1 ≤ n))) Finset.univ)
    (hTw : TD.width ≤ 2 * ρ * n) (C : DecisionDNNF (fnVars ρ n))
    (hwf : DecWellFormed C) (horg : IsOrganizedBy TD C)
    (heval : ∀ x, evalDecDNNF C x = evalCNF (hardFnCNF (ρ := ρ) (by unfold fnThreshold at hn; omega : 1 ≤ n)) x) :
    ∃ k : Nat, Nat.sqrt n ≤ 16 * k ∧ 2 ^ k ≤ C.size := by
  classical
  have hn_ge9 : 9 ≤ n := (by unfold fnThreshold at hn; omega); have hn_ge2 : 2 ≤ n := by omega
  have hn1 : 1 ≤ n := (by omega); have hm : 0 < nCol ρ n := by unfold nCol; nlinarith
  have hlb := hardFnCNF_treeDecomp_width_lb (ρ := ρ) hn_ge2 TD
  rcases lemma14_exists_balanced_path TD (by omega) with ⟨s, hbp_lb, hbp_ub⟩
  let bp : Finset (Fin (fnVars ρ n)) := (TD.tree.pathFromRoot s).toFinset.biUnion TD.bag
  change TD.width ≤ bp.card at hbp_lb; change bp.card ≤ 2 * TD.width at hbp_ub; have hpart := fnVars_partition ρ n
  have h8s := eight_mul_selBits_lt hn
  let SX : Finset (Fin (n * nCol ρ n)) := Finset.univ.filter fun u => xVar ρ n u ∈ bp
  let SX' : Finset (Fin (n * nCol ρ n)) := Finset.univ.filter fun u => x'Var ρ n u ∈ bp
  have hbp_split : bp.card ≤ SX.card + SX'.card + selBits ρ n := by
    have hsub : bp ⊆ SX.image (xVar ρ n) ∪ SX'.image (x'Var ρ n) ∪ zVars ρ n := fun w hw => by
      have hall : w ∈ xVars ρ n ∪ x'Vars ρ n ∪ zVars ρ n := by rw [hpart.2.2.2.2.2.2]; exact Finset.mem_univ _
      simp only [Finset.mem_union] at hall ⊢; rcases hall with (hX | hX') | hZ
      · rcases Finset.mem_image.1 hX with ⟨u, _, rfl⟩
        exact Or.inl (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)))
      · rcases Finset.mem_image.1 hX' with ⟨u, _, rfl⟩
        exact Or.inl (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw⟩)))
      · exact Or.inr hZ
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le (SX.image (xVar ρ n) ∪ SX'.image (x'Var ρ n)) (zVars ρ n)
    have h3 := Finset.card_union_le (SX.image (xVar ρ n)) (SX'.image (x'Var ρ n))
    rw [Finset.card_image_of_injective _ (xVar_inj ρ n), Finset.card_image_of_injective _ (x'Var_inj ρ n)] at h3
    rw [hpart.2.2.1] at h2; omega
  have hside : ∀ (emb emb' : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
      (emb = xVar ρ n ∧ emb' = x'Var ρ n ∨ emb = x'Var ρ n ∧ emb' = xVar ρ n) →
      let S : Finset (Fin (n * nCol ρ n)) := Finset.univ.filter fun u => emb u ∈ bp
      n ≤ 16 * S.card → ∃ k, Nat.sqrt n ≤ 16 * k ∧ 2 ^ k ≤ C.size := by
    intro emb emb' hpair S hSlb
    have hinj : Function.Injective emb := by
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact xVar_inj ρ n; exact x'Var_inj ρ n
    have hSub : S.card ≤ 4 * ρ * n := by
      have hsub : S.image emb ⊆ bp := fun w hw => by
        rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; exact (Finset.mem_filter.1 hu).2
      have h1 := Finset.card_le_card hsub; rw [Finset.card_image_of_injective _ hinj] at h1
      change S.card ≤ bp.card at h1; nlinarith
    have hm_ge : (3 * (4 * ρ) + 1) * n ≤ nCol ρ n := by unfold nCol; nlinarith
    rcases lemma12_exists_good_spine hn_ge9 (by omega : 1 ≤ 16) (by omega : 1 ≤ 4 * ρ) hm_ge hSlb hSub with
      ⟨id, hdist2, hS'lb⟩
    rcases spineAt_surj (ρ := ρ) hn1 id with ⟨code, hklt, hcode_eq⟩; let H := spineGraph n (nCol ρ n) id
    let Vg : Finset (Fin (n * nCol ρ n)) :=
      Finset.univ.filter fun v => @decide (SeesSpineDespite hm id S v) (Classical.propDecidable _)
    let S'g : Finset (Fin (n * nCol ρ n)) :=
      S.filter fun v => @decide (SeesSpineDespite hm id S v) (Classical.propDecidable _)
    have heta := spine_eta_spec hm id hdist2
    let invEmb (w : Fin (fnVars ρ n)) : Option (Fin (n * nCol ρ n)) :=
      if h : ∃ u, emb u = w then some h.choose else none
    have hinv_emb : ∀ u, invEmb (emb u) = some u := fun u => by
      have hex : ∃ a, emb a = emb u := ⟨u, rfl⟩
      simp only [invEmb, hex, ↓reduceDIte, Option.some.injEq]; exact hinj hex.choose_spec
    have hinv_other : ∀ u, invEmb (emb' u) = none := fun u => by
      have hno : ¬ ∃ a, emb a = emb' u := fun ⟨a, ha⟩ => by
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_left.1 hpart.2.2.2.1 (Finset.mem_image_of_mem _ (Finset.mem_univ a))
            (ha ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
        · exact Finset.disjoint_left.1 hpart.2.2.2.1 (ha.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u))
            (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      simp [invEmb, hno]
    let α₀ : PartialAssign (fnVars ρ n) := fun w =>
      match zFullAssign ρ n code w with
      | some b => some b
      | none => match invEmb w with | some u => if u ∈ Vg then none else some true | none => some true
    let C' := conditionDecDNNF C α₀
    let G_H : UFiniteGraph (fnVars ρ n) :=
      { adj := fun a b => match invEmb a, invEmb b with | some u, some v => H.adj u v | _, _ => false
        symm := fun a b => by cases invEmb a <;> cases invEmb b <;> simp [H.symm]
        loopless := fun a => by cases invEmb a <;> simp [H.loopless] }
    have hGH_emb : ∀ u v, G_H.adj (emb u) (emb v) = H.adj u v := fun u v => by simp [G_H, hinv_emb]
    have hC'_eval : ∀ x, evalDecDNNF C' x = evalCNF (graphPosCNF G_H (Vg.image emb)) x := fun x => by
      rw [evalDecDNNF_conditionDecDNNF, heval]
      have hαz : (zFullAssign ρ n code).apply (α₀.apply x) = α₀.apply x := by
        funext w; unfold PartialAssign.apply α₀
        cases hz : zFullAssign ρ n code w with | none => rfl | some b => rfl
      rw [← hαz, ← evalCNF_conditionCNF (hardFnCNF hn1) (zFullAssign ρ n code) (α₀.apply x),
        conditionCNF_hardFnCNF_zFull hn1 hklt, hcode_eq]
      change evalCNF (_ ++ _) _ = _; rw [show ∀ F₁ F₂ : CNF (fnVars ρ n), evalCNF (F₁ ++ F₂) (α₀.apply x) =
        (evalCNF F₁ (α₀.apply x) && evalCNF F₂ (α₀.apply x)) from fun _ _ => by simp [evalCNF]]
      have hemb_eval : ∀ (e : Fin (n * nCol ρ n) → Fin (fnVars ρ n)),
          (e = xVar ρ n ∨ e = x'Var ρ n) → ∀ u, zFullAssign ρ n code (e u) = none := fun e he u => by
        cases hz : zFullAssign ρ n code (e u) with
        | none => rfl
        | some _ =>
          have hmem : e u ∈ zVars ρ n := dom_zFullAssign ρ n code ▸ by simp [PartialAssign.dom, hz]
          rcases he with rfl | rfl
          · exact False.elim (Finset.disjoint_left.1 hpart.2.2.2.2.1
              (Finset.mem_image_of_mem _ (Finset.mem_univ u)) hmem)
          · exact False.elim (Finset.disjoint_left.1 hpart.2.2.2.2.2.1
              (Finset.mem_image_of_mem _ (Finset.mem_univ u)) hmem)
      have hother_t : evalCNF (mapCNF emb' (graphPosCNF H Finset.univ)) (α₀.apply x) = true := by
        rw [evalCNF_mapCNF, evalCNF_graphPosCNF]; intro u _ v _ _
        left; simp only [Function.comp_apply, PartialAssign.apply, α₀,
          hemb_eval emb' (by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inr rfl; exact Or.inl rfl) u,
          hinv_other u]; rfl
      have hmain : evalCNF (mapCNF emb (graphPosCNF H Finset.univ)) (α₀.apply x) =
          evalCNF (graphPosCNF G_H (Vg.image emb)) x := by
        rw [Bool.eq_iff_iff, evalCNF_mapCNF, evalCNF_graphPosCNF, evalCNF_graphPosCNF]
        have happ : ∀ u, α₀.apply x (emb u) = if u ∈ Vg then x (emb u) else true := fun u => by
          simp only [PartialAssign.apply, α₀,
            hemb_eval emb (by rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact Or.inl rfl; exact Or.inr rfl) u,
            hinv_emb u]; split_ifs <;> rfl
        constructor
        · intro h a ha b hb hadj
          rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩; rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
          rw [hGH_emb] at hadj
          simpa [Function.comp_apply, happ, hu, hv] using h u (Finset.mem_univ _) v (Finset.mem_univ _) hadj
        · intro h u _ v _ hadj; by_cases hu : u ∈ Vg
          · by_cases hv : v ∈ Vg
            · simpa [Function.comp_apply, happ, hu, hv] using h (emb u) (Finset.mem_image_of_mem _ hu)
                (emb v) (Finset.mem_image_of_mem _ hv) (by rw [hGH_emb]; exact hadj)
            · exact Or.inr (by simp [Function.comp_apply, happ, hv])
          · exact Or.inl (by simp [Function.comp_apply, happ, hu])
      rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hother_t, Bool.and_true]; exact hmain
      · rw [hother_t, Bool.true_and]; exact hmain
    let η' : Fin (fnVars ρ n) → Fin (fnVars ρ n) := fun w =>
      match invEmb w with | some u => emb (stepTowardSpine hm id u) | none => w
    have hη'_emb : ∀ u, η' (emb u) = emb (stepTowardSpine hm id u) := fun u => by simp [η', hinv_emb]
    have hsdiff_img : ∀ (A : Finset (Fin (n * nCol ρ n))),
        Vg.image emb \ (A.image emb ∪ (A.image emb).image η') =
          (Vg \ (A ∪ A.image (stepTowardSpine hm id))).image emb := fun A => by
      ext w; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_union]; constructor
      · rintro ⟨⟨u, hu, rfl⟩, hnot⟩
        refine ⟨u, ⟨hu, fun hbad => hnot ?_⟩, rfl⟩; rcases hbad with h1 | ⟨a, ha, he⟩
        · exact Or.inl ⟨u, h1, rfl⟩
        · exact Or.inr ⟨emb a, ⟨a, ha, rfl⟩, by rw [hη'_emb, he]⟩
      · rintro ⟨u, ⟨hu, hnot⟩, rfl⟩
        refine ⟨⟨u, hu, rfl⟩, fun hbad => hnot ?_⟩; rcases hbad with ⟨a, ha, he⟩ | ⟨_, ⟨a, ha, rfl⟩, he⟩
        · exact Or.inl (hinj he ▸ ha)
        · rw [hη'_emb] at he; exact Or.inr ⟨a, ha, hinj he⟩
    have hcore2 : 2 ≤ (Vg.image emb \ (S'g.image emb ∪ (S'g.image emb).image η')).card := by
      rw [hsdiff_img, Finset.card_image_of_injective _ hinj]
      have hsp_sub : spineVerts hm id ⊆ Vg \ (S'g ∪ S'g.image (stepTowardSpine hm id)) := fun w hw =>
        Finset.mem_sdiff.2 ⟨heta.1 hw, fun h => (Finset.mem_union.1 h).elim
          (fun h1 => by
            have := hdist2 w (Finset.mem_filter.1 h1).1; have := (distToSpine_eq_zero_iff hm id w).2 hw; omega)
          (fun h2 => by rcases Finset.mem_image.1 h2 with ⟨a, ha, rfl⟩; exact (heta.2.2.1 a ha).2.2 hw)⟩
      have hsp_ge2 : 2 ≤ (spineVerts hm id).card := by
        have hm2 : 2 ≤ nCol ρ n := by unfold nCol; nlinarith
        cases id with
        | row i =>
          exact Finset.one_lt_card.2 ⟨gridVert n (nCol ρ n) i ⟨0, hm⟩, by simp [spineVerts, gridRow_gridVert hm],
            gridVert n (nCol ρ n) i ⟨1, by omega⟩, by simp [spineVerts, gridRow_gridVert hm],
            fun h => by have := congrArg Fin.val (gridVert_injective hm h).2; simp at this⟩
        | col j =>
          exact Finset.one_lt_card.2 ⟨gridVert n (nCol ρ n) ⟨0, by omega⟩ j, by simp [spineVerts, gridCol_gridVert hm],
            gridVert n (nCol ρ n) ⟨1, by omega⟩ j, by simp [spineVerts, gridCol_gridVert hm],
            fun h => by have := congrArg Fin.val (gridVert_injective hm h).1; simp at this⟩
      exact le_trans hsp_ge2 (Finset.card_le_card hsp_sub)
    have hlb_sz := claims16_21_posCNF_exp_lb TD s C' (conditionDecDNNF_wellFormed hwf α₀)
      (conditionDecDNNF_organizedBy TD horg α₀) hC'_eval
      (Finset.image_subset_image heta.2.1)
      (fun w hw => by
        rcases Finset.mem_image.1 hw with ⟨u, hu, rfl⟩; rw [hη'_emb]
        exact ⟨Finset.mem_image_of_mem _ (heta.2.2.1 u hu).1, fun h => by
          rcases Finset.mem_image.1 h with ⟨a, ha, he⟩; exact (heta.2.2.1 u hu).2.1 (hinj he ▸ ha)⟩)
      (fun a ha b hb heq => by
        rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩; rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
        rw [hη'_emb, hη'_emb] at heq; exact congrArg emb (heta.2.2.2.1 u hu v hv (hinj heq)))
      (fun a ha b hb => by
        rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩; rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
        rw [hGH_emb, hη'_emb, heta.2.2.2.2.1 u hu v hv]; exact ⟨fun h => congrArg emb h, fun h => hinj h⟩)
      hcore2
      (fun S'' hS'' => by
        let A := Finset.univ.filter fun u => emb u ∈ S''
        have hAimg : A.image emb = S'' := by
          ext w; simp only [Finset.mem_image, A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨u, hu, h⟩ => h ▸ hu, fun hw => by
            rcases Finset.mem_image.1 (hS'' hw) with ⟨u, _, rfl⟩; exact ⟨u, hw, rfl⟩⟩
        have hAS' : A ⊆ S'g := fun u hu => by
          rcases Finset.mem_image.1 (hS'' (Finset.mem_filter.1 hu).2) with ⟨a, ha, he⟩; exact hinj he ▸ ha
        rw [← hAimg, hsdiff_img]
        have hmap : ∀ u v, ReachIn H (Vg \ (A ∪ A.image (stepTowardSpine hm id))) u v →
            ReachIn G_H ((Vg \ (A ∪ A.image (stepTowardSpine hm id))).image emb) (emb u) (emb v) := by
          intro u v hr; induction hr with
          | refl h => exact .refl (Finset.mem_image_of_mem _ h)
          | step h hadj _ ihr => exact .step (Finset.mem_image_of_mem _ h) (by rw [hGH_emb]; exact hadj) ihr
        intro a ha b hb; rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩; rcases Finset.mem_image.1 hb with ⟨v, hv, rfl⟩
        exact hmap u v (heta.2.2.2.2.2.1 A hAS' u hu v hv))
      (fun a ha => by
        rcases Finset.mem_image.1 ha with ⟨u, hu, rfl⟩; rw [hη'_emb]; rcases heta.2.2.2.2.2.2 u hu with ⟨w, hw, hadj⟩
        exact ⟨emb w, by rw [hsdiff_img]; exact Finset.mem_image_of_mem _ hw, by rw [hGH_emb]; exact hadj⟩)
      (fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨u, hu, rfl⟩
        have hbp : emb u ∈ bp := (Finset.mem_filter.1 (Finset.mem_filter.1 hu).1).2
        rcases Finset.mem_biUnion.1 hbp with ⟨t, ht, hxt⟩
        exact (TD.tree.mem_pathFromRoot_iff s _).2
          (((TD.tree.mem_pathFromRoot_iff s t).1 (List.mem_toFinset.1 ht)).trans
            (TD.mem_bag_le_topNode _ (Finset.mem_univ _) t hxt)))
      (fun w hw hmem => by
        rcases Finset.mem_sdiff.1 hw with ⟨hwV, hwnotS'⟩; rcases Finset.mem_image.1 hwV with ⟨u, huV, rfl⟩
        have hbp : emb u ∈ bp := Finset.mem_biUnion.2
          ⟨TD.topNode (emb u), List.mem_toFinset.2 hmem, TD.topNode_mem _ (Finset.mem_univ _)⟩
        exact hwnotS' (Finset.mem_image_of_mem _ (Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hbp⟩, (Finset.mem_filter.1 huV).2⟩)))
    have hC'sz : C'.size = C.size := List.length_map _; rw [hC'sz, Finset.card_image_of_injective _ hinj] at hlb_sz
    exact ⟨S'g.card, hS'lb, hlb_sz⟩
  by_cases hX : n ≤ 16 * SX.card
  · exact hside (xVar ρ n) (x'Var ρ n) (Or.inl ⟨rfl, rfl⟩) hX
  · exact hside (x'Var ρ n) (xVar ρ n) (Or.inr ⟨rfl, rfl⟩) (show n ≤ 16 * SX'.card by omega)

/-- **`Theorem 8` (Colnet 2024 — Dynamic Strictly Beats Static Top-Down Compilation):**
For every `ρ ≥ 1` and `n ≥ fnThreshold ρ`, Colnet's totalized formula `F_n = hardFnCNF hn1` satisfies:
1. **Linear treewidth (`[Colnet24-E5]`):** every tree decomposition of `G_{F_n}` has width `≥ n / 4`
   (`n ≤ 4 * TD.width`), and there exists a tree decomposition of width `≤ n + 1 + selBits ρ n`;
2. **Dynamic polynomial upper bound (`Lemma 13`):** bare `Compile_d(F_n)` constructively executes
   and EVERY trace produces a well-formed `DecisionDNNF` (with linear `DM02.IsDDNNF` embedding) of
   size `≤ 2 + 2 * (12 * ρ + 2) * n * (3 + 6 * (n * nCol ρ n) ^ 3)`;
3. **Static exponential lower bound (`Lemma 6` + `Lemma 15`):** for EVERY tree decomposition `TD`
   of `G_{F_n}` with `TD.width ≤ 2 * ρ * n` and EVERY execution of `Compile_s[smc, bb](F_n, TD)`,
   the output circuit has size `≥ 2 ^ k` for some `k` with `Nat.sqrt n ≤ 16 * k`. -/
theorem colnet24_theorem8_dynamic_beats_static {ρ n : Nat} (hρ : 1 ≤ ρ) (hn : fnThreshold ρ ≤ n) :
    let hn1 : 1 ≤ n := (by unfold fnThreshold at hn; omega); let F := hardFnCNF (ρ := ρ) hn1
    ((∀ TD : TreeDecomp (primalGraph F) Finset.univ, n ≤ 4 * TD.width) ∧
     (∃ TD : TreeDecomp (primalGraph F) Finset.univ, TD.width ≤ n + 1 + selBits ρ n)) ∧
    ((∃ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) F C) ∧
     (∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgDynamicBare (fnVars ρ n)) F C →
       DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF F x) ∧ IsDDNNF C.toNNF ∧
       C.size ≤ 2 + 2 * (12 * ρ + 2) * n * (3 + 6 * (n * nCol ρ n) ^ 3))) ∧
    (∀ (TD : TreeDecomp (primalGraph F) Finset.univ), TD.width ≤ 2 * ρ * n →
      ∀ C : DecisionDNNF (fnVars ρ n), CompileOutput (cfgStaticSMCBB TD) F C →
        ∃ k : Nat, Nat.sqrt n ≤ 16 * k ∧ 2 ^ k ≤ C.size) := by
  have hn_ge2 : 2 ≤ n := by unfold fnThreshold at hn; omega
  refine ⟨⟨hardFnCNF_treeDecomp_width_lb hn_ge2, hardFnCNF_treeDecomp_width_ub hn_ge2⟩,
    lemma13_compileD_poly_size hn, fun TD hTw C hout => ?_⟩
  rcases lemma6_compileS_smc_bb_organized TD (Finset.subset_univ _) hout with ⟨hwf, heval, horg⟩
  exact lemma15_organized_exp_lb hρ hn TD hTw C hwf horg heval

end PNP.Colnet24DynamicBeatsStaticTheorem

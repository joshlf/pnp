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
import PNP.Colnet24StaticFormulaAndDynamicLBCore

/-!
# Colnet (SAT 2024) Theorem 22: Static Beats Dynamic Top-Down Compilation

This module formalizes the static polynomial upper bound (`Lemma 26`) and **`Theorem 22`** of
Alexis de Colnet, *"On the Relative Efficiency of Dynamic and Static Top-Down Compilation to
Decision-DNNF"* (*LIPIcs* Vol. 305, SAT 2024, pp. 11:1–11:21,
`https://doi.org/10.4230/LIPIcs.SAT.2024.11`), building on `Colnet24StaticFormulaAndDynamicLBCore`:

1. **`[Colnet24-E3]` Refutation (`nc_lemma26_any_order_false`):**
   Ordering an independent set of size `(M / 3)^2` first on `grid_{M, M}` under bare `Compile_s`
   yields `≥ 2^((M / 3)^2)` pairwise distinct syntactic residuals, refuting the paper's
   `"in any order"` claim.
2. **Static Polynomial Upper Bound (`Lemma 26`, `lemma26_compileS_poly_size`):**
   Bare `Compile_s` (syntactic cache only, no `[bb]`, no `[smc]`) guided by the connected
   row-major path decomposition `hardStaticPathDecomp` produces a `DecisionDNNF` of size
   `≤ 10 * staticVars n = O(n^4)`.
3. **`Theorem 22` (`colnet24_theorem22_static_beats_dynamic`):**
   Combines the `n^2 / 4 ≤ tw ≤ 2 * n^2 + n` treewidth bounds, `Lemma 25`'s dynamic exponential
   lower bound `2^{\Omega(n)}`, and `Lemma 26`'s static polynomial upper bound `O(n^4)`.
-/

set_option autoImplicit false

namespace PNP.Colnet24StaticBeatsDynamicTheorem

open PNP.DM02KnowledgeCompilationMapCore
open PNP.Colnet24TopDownDecisionDNNFCore
open PNP.Colnet24DynamicBeatsStaticTheorem
open PNP.Colnet24StaticFormulaAndDynamicLBCore

/-! ## Section 4: Static Polynomial Upper Bound (`Lemma 26`) & `[Colnet24-E3]` Refutation -/

/- Helper: `CompileRun` never removes entries from `st.cache`. -/
private theorem compileRun_cache_sub {n : Nat} {cfg : CompileConfig n} {F : CNF n}
    {S : Finset (Fin n)} {st stOut : CompilerState n} {out : Nat}
    (hrun : CompileRun cfg F S st out stOut) :
    ∀ p, p ∈ st.cache → p ∈ stOut.cache := by
  exact (@CompileRun.rec n cfg
    (fun _ _ st _ stOut _ => ∀ p, p ∈ st.cache → p ∈ stOut.cache)
    (fun _ st _ stOut _ => ∀ p, p ∈ st.cache → p ∈ stOut.cache)
    (fun _ _ _ hp => hp)
    (fun {F S τ st} _ p hp => by cases τ <;> simpa [wrapBackbone] using hp)
    (fun {F F' S τ st idx} _ _ _ _ p hp => by cases τ <;> simpa [wrapBackbone] using hp)
    (fun {F F' S τ st stMid comps kidIdxs} _ _ _ _ _ _ _ _ ih p hp => by
      rw [finalizeNode_cache_eq]; exact List.mem_cons_of_mem _ (ih p hp))
    (fun {F F' S S_eff τ st stHi stLo x hiIdx loIdx} _ _ _ _ _ _ _ _ _ ihHi ihLo p hp => by
      rw [finalizeNode_cache_eq]; exact List.mem_cons_of_mem _ (ihLo p (ihHi p hp)))
    (fun _ _ hp => hp)
    (fun _ _ ihH ihT p hp => ihT p (ihH p hp))
    F S st out stOut hrun)

/- Helper: `st.cache.length ≤ st.nodes.length` is preserved by every `CompileRun`. -/
private theorem compileRun_cache_le_nodes {n : Nat} {cfg : CompileConfig n} {F : CNF n}
    {S : Finset (Fin n)} {st stOut : CompilerState n} {out : Nat}
    (hrun : CompileRun cfg F S st out stOut) (hle : st.cache.length ≤ st.nodes.length) :
    stOut.cache.length ≤ stOut.nodes.length := by
  have hfn_gt : ∀ (st0 : CompilerState n) (nd : DecDNNFNode n) (τ : Term n) (H' : CNF n),
      st0.nodes.length + 1 ≤ (finalizeNode st0 nd τ H').2.nodes.length := fun st0 nd τ H' => by
    cases τ with
    | nil => simp [finalizeNode, wrapBackbone, CompilerState.addCache, CompilerState.pushNode]
    | cons l ls =>
      rcases appendTermLits_append (st0.nodes ++ [nd]) (l :: ls) with ⟨e, he⟩
      simp only [finalizeNode, wrapBackbone, CompilerState.addCache, CompilerState.pushNode, he,
        List.length_append, List.length_cons, List.length_nil]; omega
  have hwb_le : ∀ (st0 : CompilerState n) (τ : Term n) (idx : Nat),
      st0.nodes.length ≤ (wrapBackbone st0 τ idx).2.nodes.length := fun st0 τ idx => by
    cases τ with
    | nil => exact Nat.le_refl _
    | cons l ls =>
      rcases appendTermLits_append st0.nodes (l :: ls) with ⟨e, he⟩
      simp only [wrapBackbone, he, List.length_append, List.length_cons, List.length_nil]; omega
  exact (@CompileRun.rec n cfg
    (fun _ _ st _ stOut _ => st.cache.length ≤ st.nodes.length → stOut.cache.length ≤ stOut.nodes.length)
    (fun _ st _ stOut _ => st.cache.length ≤ st.nodes.length → stOut.cache.length ≤ stOut.nodes.length)
    (fun _ _ h => h)
    (fun {F S τ st} _ h => by
      have hc : (wrapBackbone st τ 1).2.cache = st.cache := by cases τ <;> simp [wrapBackbone]
      rw [hc]; exact le_trans h (hwb_le st τ 1))
    (fun {F F' S τ st idx} _ _ _ _ h => by
      have hc : (wrapBackbone st τ idx).2.cache = st.cache := by cases τ <;> simp [wrapBackbone]
      rw [hc]; exact le_trans h (hwb_le st τ idx))
    (fun {F F' S τ st stMid comps kidIdxs} _ _ _ _ _ _ _ _ ih h => by
      rw [finalizeNode_cache_eq, List.length_cons]
      exact le_trans (Nat.add_le_add_right (ih h) 1) (hfn_gt stMid _ τ F'))
    (fun {F F' S S_eff τ st stHi stLo x hiIdx loIdx} _ _ _ _ _ _ _ _ _ ihHi ihLo h => by
      rw [finalizeNode_cache_eq, List.length_cons]
      exact le_trans (Nat.add_le_add_right (ihLo (ihHi h)) 1) (hfn_gt stLo _ τ F'))
    (fun _ h => h)
    (fun _ _ ihH ihT h => ihT (ihH h))
    F S st out stOut hrun hle)

/-- Stride-3 independent vertex `(3a, 3b)` on `grid_{M, M}` used to refute `[Colnet24-E3]`. -/
def privGridVert {M : Nat} (a b : Fin (M / 3)) : Fin (M * M) :=
  gridVert M M ⟨3 * a.val, by have := a.isLt; omega⟩ ⟨3 * b.val, by have := b.isLt; omega⟩

/-- Private east neighbor `(3a, 3b + 1)` of `privGridVert a b` on `grid_{M, M}`. -/
def privGridEast {M : Nat} (a b : Fin (M / 3)) : Fin (M * M) :=
  gridVert M M ⟨3 * a.val, by have := a.isLt; omega⟩ ⟨3 * b.val + 1, by have := b.isLt; omega⟩

/-- Partial assignment supported on the stride-3 independent set `{privGridVert a b}` setting
`privGridVert a b ↦ ((a, b) ∈ T)`. -/
def privGridAssign {M : Nat} (hM : 0 < M) (T : Finset (Fin (M / 3) × Fin (M / 3))) :
    PartialAssign (M * M) := fun w =>
  if h : (gridRow hM w).val % 3 = 0 ∧ (gridCol hM w).val % 3 = 0 ∧
         (gridRow hM w).val / 3 < M / 3 ∧ (gridCol hM w).val / 3 < M / 3 then
    some (decide ((⟨(gridRow hM w).val / 3, h.2.2.1⟩, ⟨(gridCol hM w).val / 3, h.2.2.2⟩) ∈ T))
  else none

/- Helper: `α v = some b` implies `v ∈ α.dom`. -/
private theorem mem_dom_of_eq_some {n : Nat} {α : PartialAssign n} {v : Fin n} {b : Bool}
    (h : α v = some b) : v ∈ α.dom := (PartialAssign.mem_dom α v).2 (by simp [h])

/- Helper: `v ∉ α.dom` implies `α v = none`. -/
private theorem eq_none_of_not_mem_dom {n : Nat} {α : PartialAssign n} {v : Fin n}
    (h : v ∉ α.dom) : α v = none := by
  cases hv : α v with | none => rfl | some b => exact False.elim (h (mem_dom_of_eq_some hv))

/- Helper: block disjointness inequalities on `sXVar`, `sYVar`, `sZVar`, `sUVar`, `sVVar`. -/
private theorem sX_ne_sY {n : Nat} (i : Fin n) (k : Fin (n * n)) : sXVar n i ≠ sYVar n k := fun h => by
  have hv := congrArg Fin.val h; simp [sXVar, sYVar] at hv; have := i.isLt; omega

/- Helper: `sXVar` and `sZVar` are disjoint. -/
private theorem sX_ne_sZ {n : Nat} (i : Fin n) (k : Fin (n * n)) : sXVar n i ≠ sZVar n k := fun h => by
  have hv := congrArg Fin.val h; simp [sXVar, sZVar] at hv; have := i.isLt; omega

/- Helper: `sYVar` and `sZVar` are disjoint. -/
private theorem sY_ne_sZ {n : Nat} (k₁ k₂ : Fin (n * n)) : sYVar n k₁ ≠ sZVar n k₂ := fun h => by
  have hv := congrArg Fin.val h; simp [sYVar, sZVar] at hv; have := k₁.isLt; omega

/- Helper: `sUVars n` and `sVVars n` are disjoint. -/
private theorem sUV_disj (n : Nat) : Disjoint (sUVars n) (sVVars n) := Finset.disjoint_left.2 fun _ hU hV => by
  rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hV with ⟨b, _, h⟩
  have hv := congrArg Fin.val h; simp [sUVar, sVVar] at hv; have := a.isLt; omega

/- Helper: `sUVars n` and `sZVars n` are disjoint. -/
private theorem sUZ_disj (n : Nat) : Disjoint (sUVars n) (sZVars n) := Finset.disjoint_left.2 fun _ hU hZ => by
  rcases Finset.mem_image.1 hU with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hZ with ⟨k, _, h⟩
  have hv := congrArg Fin.val h; simp [sUVar, sZVar] at hv; have := k.isLt; omega

/- Helper: `sVVars n` and `sZVars n` are disjoint. -/
private theorem sVZ_disj (n : Nat) : Disjoint (sVVars n) (sZVars n) := Finset.disjoint_left.2 fun _ hV hZ => by
  rcases Finset.mem_image.1 hV with ⟨a, _, rfl⟩; rcases Finset.mem_image.1 hZ with ⟨k, _, h⟩
  have hv := congrArg Fin.val h; simp [sVVar, sZVar] at hv; have := k.isLt; omega

/- Helper: quotient characterization `i * d ≤ t < (i + 1) * d → t / d = i`. -/
private theorem div_eq_of_block {t d i : Nat} (hd : 0 < d) (hlo : i * d ≤ t) (hhi : t < (i + 1) * d) :
    t / d = i := by
  have h1 : (t / d) * d + t % d = t := by rw [Nat.mul_comm]; exact Nat.div_add_mod t d
  have h2 := Nat.mod_lt t hd
  by_cases hlt : t / d < i
  · have : (t / d + 1) * d ≤ i * d := Nat.mul_le_mul_right d hlt; nlinarith
  · by_cases hgt : i < t / d
    · have : (i + 1) * d ≤ (t / d) * d := Nat.mul_le_mul_right d hgt; omega
    · omega

/-- Negative control `[Colnet24-E3]` (`NC-14` generalized to every `M ≥ 3`): Colnet (p. 18, Lemma 26)
claims `U` and `V` variables can be ordered `"in any order"` without `[bb]`. On `gridEqCNF M id []`
(`M ≥ 3`), the stride-3 independent set `I_priv` of size `(M / 3)^2` induces `2 ^ ((M / 3)^2)`
pairwise syntactically distinct residuals `conditionCNF (gridEqCNF M id []) (privGridAssign hM T)`,
and EVERY bare `Compile_s` run whose static tree decomposition orders `I_priv` first produces a
circuit of size at least `2 ^ ((M / 3)^2)`. -/
theorem nc_lemma26_any_order_false {M : Nat} (hM : 3 ≤ M) :
    let hMpos : 0 < M := by omega
    let Ipriv : Finset (Fin (M * M)) := Finset.univ.image fun p : Fin (M / 3) × Fin (M / 3) =>
      privGridVert p.1 p.2
    2 ^ ((M / 3) * (M / 3)) ≤
      ((Finset.univ : Finset (Fin (M / 3) × Fin (M / 3))).powerset.image fun T =>
        conditionCNF (gridEqCNF M id []) (privGridAssign hMpos T)).card ∧
    ∀ (TD : TreeDecomp (gridGraph M M) Finset.univ),
      (∀ u v, TD.topNode u = TD.topNode v → u = v) →
      (∀ u ∈ Ipriv, ∀ v ∉ Ipriv, (TD.topNode u).val < (TD.topNode v).val) →
      ∀ {C : DecisionDNNF (M * M)}, CompileOutput (cfgStaticBare TD) (gridEqCNF M id []) C →
        2 ^ ((M / 3) * (M / 3)) ≤ C.size := by
  intro hMpos Ipriv
  let G := gridEqCNF M id ([] : Clause (M * M))
  have hmem_G : ∀ c : Clause (M * M), c ∈ G ↔
      ∃ u v : Fin (M * M), u.val < v.val ∧ (gridGraph M M).adj u v = true ∧
        (c = [(u, false), (v, true)] ∨ c = [(u, true), (v, false)]) := fun c => by
    simp only [G, gridEqCNF, List.mem_flatMap, List.mem_finRange, true_and, id_eq, List.append_nil]
    constructor
    · rintro ⟨u, v, hc⟩; split_ifs at hc with hcond
      · rcases List.mem_cons.1 hc with rfl | h1
        · exact ⟨u, v, hcond.1, hcond.2, Or.inl rfl⟩
        · rcases List.mem_cons.1 h1 with rfl | h2
          · exact ⟨u, v, hcond.1, hcond.2, Or.inr rfl⟩
          · cases h2
      · cases hc
    · rintro ⟨u, v, hlt, hadj, rfl | rfl⟩ <;> exact ⟨u, v, by simp [hlt, hadj]⟩
  have hI_iff : ∀ w : Fin (M * M), w ∈ Ipriv ↔
      (gridRow hMpos w).val % 3 = 0 ∧ (gridCol hMpos w).val % 3 = 0 ∧
      (gridRow hMpos w).val / 3 < M / 3 ∧ (gridCol hMpos w).val / 3 < M / 3 := fun w => by
    simp only [Ipriv, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a, b, rfl⟩
      simp only [privGridVert, gridRow_gridVert hMpos, gridCol_gridVert hMpos]
      exact ⟨by omega, by omega, by have := a.isLt; omega, by have := b.isLt; omega⟩
    · rintro ⟨hr, hc, hrlt, hclt⟩
      refine ⟨⟨(gridRow hMpos w).val / 3, hrlt⟩, ⟨(gridCol hMpos w).val / 3, hclt⟩, ?_⟩
      unfold privGridVert
      have h1 : (⟨3 * ((gridRow hMpos w).val / 3), by omega⟩ : Fin M) = gridRow hMpos w := Fin.ext (by dsimp; omega)
      have h2 : (⟨3 * ((gridCol hMpos w).val / 3), by omega⟩ : Fin M) = gridCol hMpos w := Fin.ext (by dsimp; omega)
      rw [h1, h2, gridVert_gridRow_gridCol hMpos]
  have hdom_pa : ∀ T, (privGridAssign hMpos T).dom = Ipriv := fun T => by
    ext w; rw [PartialAssign.mem_dom, hI_iff]; unfold privGridAssign; split_ifs with h <;> simp [h]
  have hpa_vert : ∀ T (a b : Fin (M / 3)),
      privGridAssign hMpos T (privGridVert a b) = some (decide ((a, b) ∈ T)) := fun T a b => by
    have hcond := (hI_iff (privGridVert a b)).1 (Finset.mem_image.2 ⟨(a, b), Finset.mem_univ _, rfl⟩)
    unfold privGridAssign; split_ifs; congr 1; apply decide_eq_decide.2
    have ha : (⟨(gridRow hMpos (privGridVert a b)).val / 3, hcond.2.2.1⟩ : Fin (M / 3)) = a :=
      Fin.ext (by simp [privGridVert, gridRow_gridVert hMpos])
    have hb : (⟨(gridCol hMpos (privGridVert a b)).val / 3, hcond.2.2.2⟩ : Fin (M / 3)) = b :=
      Fin.ext (by simp [privGridVert, gridCol_gridVert hMpos])
    rw [ha, hb]
  have hpa_east : ∀ T (a b : Fin (M / 3)), privGridAssign hMpos T (privGridEast a b) = none := fun T a b => by
    have hnot : ¬ ((gridRow hMpos (privGridEast a b)).val % 3 = 0 ∧
        (gridCol hMpos (privGridEast a b)).val % 3 = 0 ∧
        (gridRow hMpos (privGridEast a b)).val / 3 < M / 3 ∧
        (gridCol hMpos (privGridEast a b)).val / 3 < M / 3) := fun h => by
      have hc := h.2.1; simp [privGridEast, gridCol_gridVert hMpos] at hc
    unfold privGridAssign; simp only [hnot, ↓reduceDIte]
  have hindep : ∀ u ∈ Ipriv, ∀ v ∈ Ipriv, (gridGraph M M).adj u v = false := fun u hu v hv => by
    rw [Bool.eq_false_iff]; intro hadj; rw [gridGraph_adj_iff hMpos] at hadj
    have hu' := (hI_iff u).1 hu; have hv' := (hI_iff v).1 hv
    rcases hadj with ⟨_, h⟩ | ⟨_, h⟩ <;> (unfold natDist at h; omega)
  have hno_nil : ∀ α : PartialAssign (M * M), α.dom ⊆ Ipriv →
      [] ∉ G.filterMap (fun c => restrictClause c α) := fun α hdom hmem => by
    rcases List.mem_filterMap.1 hmem with ⟨c, hcG, hrc⟩
    rcases restrictClause_eq_some_spec hrc with ⟨_, hfilt⟩
    have hpair_bad : ∀ {u v : Fin (M * M)} {p1 p2 : Bool}, (gridGraph M M).adj u v = true →
        [] = ([(u, p1), (v, p2)] : Clause (M * M)).filter (fun l => (α l.1).isNone) → False :=
      fun {u v p1 p2} hadj hf => by
        have huI : u ∈ Ipriv := hdom (by
          cases h : α u with
          | none => exfalso; simp [h] at hf
          | some b => exact mem_dom_of_eq_some h)
        have hvI : v ∈ Ipriv := hdom (by
          cases h : α v with
          | none => exfalso; simp [h] at hf
          | some b => exact mem_dom_of_eq_some h)
        rw [hindep u huI v hvI] at hadj; cases hadj
    rcases (hmem_G c).1 hcG with ⟨u, v, _, hadj, rfl | rfl⟩
    · exact hpair_bad hadj hfilt
    · exact hpair_bad hadj hfilt
  have hunit_iff : ∀ (T : Finset (Fin (M / 3) × Fin (M / 3))) (a b : Fin (M / 3)),
      [(privGridEast a b, true)] ∈ conditionCNF G (privGridAssign hMpos T) ↔ (a, b) ∈ T := by
    intro T a b
    have hne_nil := hno_nil (privGridAssign hMpos T) (by rw [hdom_pa])
    unfold conditionCNF simplifyCNF; simp only [hne_nil, ↓reduceIte, List.mem_filterMap]
    have huniq_nbr : ∀ w : Fin (M * M), w ∈ Ipriv → (gridGraph M M).adj w (privGridEast a b) = true →
        w = privGridVert a b := fun w hw hadj => by
      have hw' := (hI_iff w).1 hw; rw [gridGraph_adj_iff hMpos] at hadj
      simp only [privGridEast, gridRow_gridVert hMpos, gridCol_gridVert hMpos] at hadj
      rcases hadj with ⟨hr, hc⟩ | ⟨hc, _⟩
      · unfold natDist at hc
        rw [← gridVert_gridRow_gridCol hMpos w]; unfold privGridVert
        exact congrArg₂ (gridVert M M) hr (Fin.ext (by dsimp at hc ⊢; omega))
      · have hcv := congrArg Fin.val hc; dsimp at hcv; omega
    constructor
    · rintro ⟨c, hcG, hrc⟩; rcases restrictClause_eq_some_spec hrc with ⟨hns, hfilt⟩
      have hfrom_pair : ∀ {u v : Fin (M * M)}, (gridGraph M M).adj u v = true →
          ([(u, false), (v, true)] : Clause (M * M)).any (litSatBy (privGridAssign hMpos T)) = false →
          [(privGridEast a b, true)] = ([(u, false), (v, true)] : Clause (M * M)).filter
            (fun l => (privGridAssign hMpos T l.1).isNone) → (a, b) ∈ T := fun {u v} hadj hns' hf' => by
        have hmem : (privGridEast a b, true) ∈ [(u, false), (v, true)] :=
          (List.mem_filter.1 (hf' ▸ List.mem_cons_self ..)).1
        simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, hbf⟩ | ⟨rfl, _⟩
        · cases hbf
        · have huI : u ∈ Ipriv := (hdom_pa T) ▸ (by
            cases h : privGridAssign hMpos T u with
            | none => exfalso; have := congrArg List.length hf'; simp [h, hpa_east T a b] at this
            | some bv => exact mem_dom_of_eq_some h)
          have hu_eq : u = privGridVert a b := huniq_nbr u huI hadj
          subst hu_eq; cases hT : decide ((a, b) ∈ T) with
          | true => exact of_decide_eq_true hT
          | false => exfalso; simp [litSatBy, hpa_vert T a b, hT] at hns'
      rcases (hmem_G c).1 hcG with ⟨u, v, _, hadj, rfl | rfl⟩
      · exact hfrom_pair hadj hns hfilt
      · refine hfrom_pair (by rw [(gridGraph M M).symm]; exact hadj) ?_ ?_
        · simpa [List.any_cons, Bool.or_comm] using hns
        · simp only [List.filter_cons, List.filter_nil] at hfilt ⊢
          cases h1 : (privGridAssign hMpos T u).isNone <;> cases h2 : (privGridAssign hMpos T v).isNone <;>
            simp [h1, h2] at hfilt ⊢
          exact hfilt
    · intro hT
      have hlt : (privGridVert a b).val < (privGridEast a b).val := by simp [privGridVert, privGridEast, gridVert]
      have hadj : (gridGraph M M).adj (privGridVert a b) (privGridEast a b) = true := by
        rw [gridGraph_adj_iff hMpos]; left
        simp only [privGridVert, privGridEast, gridRow_gridVert hMpos, gridCol_gridVert hMpos]
        exact ⟨trivial, by unfold natDist; omega⟩
      refine ⟨[(privGridVert a b, false), (privGridEast a b, true)],
        (hmem_G _).2 ⟨_, _, hlt, hadj, Or.inl rfl⟩, ?_⟩
      unfold restrictClause; simp [litSatBy, hpa_vert T a b, hpa_east T a b, hT]
  have hinj_T : Function.Injective (fun T : Finset (Fin (M / 3) × Fin (M / 3)) =>
      conditionCNF G (privGridAssign hMpos T)) := fun T₁ T₂ heq => by
    dsimp only at heq; ext ⟨a, b⟩; rw [← hunit_iff T₁ a b, ← hunit_iff T₂ a b, heq]
  have hcard_res : 2 ^ ((M / 3) * (M / 3)) ≤
      ((Finset.univ : Finset (Fin (M / 3) × Fin (M / 3))).powerset.image fun T =>
        conditionCNF G (privGridAssign hMpos T)).card := by
    rw [Finset.card_image_of_injective _ hinj_T, Finset.card_powerset, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
  refine ⟨hcard_res, fun TD hTDinj hI_first C hout => ?_⟩
  rcases hout with ⟨stOut, hrun, hCnodes⟩
  have hconn_pref : ∀ α : PartialAssign (M * M), α.dom ⊆ Ipriv →
      [] ∉ conditionCNF G α ∧ conditionCNF G α ≠ [] ∧
      varsCNF (conditionCNF G α) = Finset.univ \ α.dom ∧
      IsConnectedIn (primalGraph (conditionCNF G α)) (varsCNF (conditionCNF G α)) := by
    intro α hdom
    have hnn := hno_nil α hdom
    have hmem_c : ∀ c, c ∈ conditionCNF G α ↔ ∃ c0 ∈ G, restrictClause c0 α = some c := fun c => by
      unfold conditionCNF simplifyCNF; simp only [hnn, ↓reduceIte, List.mem_filterMap]
    have hno : [] ∉ conditionCNF G α := fun h => by
      unfold conditionCNF simplifyCNF at h; simp only [hnn, ↓reduceIte] at h
    have hedge_keep : ∀ u v : Fin (M * M), α u = none → α v = none → (gridGraph M M).adj u v = true →
        (primalGraph (conditionCNF G α)).adj u v = true := fun u v hu hv hadj => by
      have hne : u ≠ v := fun e => by subst e; rw [(gridGraph M M).loopless] at hadj; cases hadj
      have hpair : ∃ a b : Fin (M * M), a.val < b.val ∧ (gridGraph M M).adj a b = true ∧
          ((a = u ∧ b = v) ∨ (a = v ∧ b = u)) := by
        by_cases hlt : u.val < v.val
        · exact ⟨u, v, hlt, hadj, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v, u, Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun e => hne (Fin.ext e.symm)),
            by rw [(gridGraph M M).symm]; exact hadj, Or.inr ⟨rfl, rfl⟩⟩
      rcases hpair with ⟨a, b, hlt, hab, hcs⟩
      have ha : α a = none := by rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu; exact hv
      have hb : α b = none := by rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hv; exact hu
      have hcl : [(a, false), (b, true)] ∈ conditionCNF G α :=
        (hmem_c _).2 ⟨_, (hmem_G _).2 ⟨a, b, hlt, hab, Or.inl rfl⟩, by unfold restrictClause; simp [litSatBy, ha, hb]⟩
      refine (primalGraph_adj_iff _ _ _).2 ⟨hne, [(a, false), (b, true)], hcl, ?_, ?_⟩
      · rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (mem_varsClause _ _).2 ⟨true, by simp⟩
        · exact (mem_varsClause _ _).2 ⟨false, by simp⟩
      · rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (mem_varsClause _ _).2 ⟨false, by simp⟩
        · exact (mem_varsClause _ _).2 ⟨true, by simp⟩
    have hα_out : ∀ w, w ∉ Ipriv → α w = none := fun w hw => eq_none_of_not_mem_dom (fun hd => hw (hdom hd))
    have hvars : varsCNF (conditionCNF G α) = Finset.univ \ α.dom := by
      apply Finset.Subset.antisymm
      · exact Finset.Subset.trans (varsCNF_conditionCNF_subset G α)
          (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _))
      · intro w hw; have hαw := eq_none_of_not_mem_dom (Finset.mem_sdiff.1 hw).2
        let r := gridRow hMpos w; let c := gridCol hMpos w
        have hnbr : ∃ v, v ∉ Ipriv ∧ (gridGraph M M).adj w v = true := by
          have hstepC : ∀ c' : Fin M, natDist c.val c'.val = 1 → gridVert M M r c' ∉ Ipriv →
              ∃ v, v ∉ Ipriv ∧ (gridGraph M M).adj w v = true := fun c' hd hnot =>
            ⟨gridVert M M r c', hnot, by
              rw [gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos]
              exact Or.inl ⟨rfl, hd⟩⟩
          have hstepR : ∀ r' : Fin M, natDist r.val r'.val = 1 → gridVert M M r' c ∉ Ipriv →
              ∃ v, v ∉ Ipriv ∧ (gridGraph M M).adj w v = true := fun r' hd hnot =>
            ⟨gridVert M M r' c, hnot, by
              rw [gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos]
              exact Or.inr ⟨rfl, hd⟩⟩
          by_cases hr : r.val % 3 ≠ 0
          · by_cases hc1 : c.val + 1 < M
            · exact hstepC ⟨c.val + 1, hc1⟩ (by unfold natDist; dsimp; omega) (fun h => hr (by
                have := ((hI_iff _).1 h).1; simpa [gridRow_gridVert hMpos] using this))
            · exact hstepC ⟨c.val - 1, by have := c.isLt; omega⟩ (by unfold natDist; dsimp; have := c.isLt; omega)
                (fun h => hr (by have := ((hI_iff _).1 h).1; simpa [gridRow_gridVert hMpos] using this))
          · by_cases hc : c.val % 3 ≠ 0
            · by_cases hr1 : r.val + 1 < M
              · exact hstepR ⟨r.val + 1, hr1⟩ (by unfold natDist; dsimp; omega) (fun h => hc (by
                  have := ((hI_iff _).1 h).2.1; simpa [gridCol_gridVert hMpos] using this))
              · exact hstepR ⟨r.val - 1, by have := r.isLt; omega⟩ (by unfold natDist; dsimp; have := r.isLt; omega)
                  (fun h => hc (by have := ((hI_iff _).1 h).2.1; simpa [gridCol_gridVert hMpos] using this))
            · push Not at hr hc
              by_cases hc1 : c.val + 1 < M
              · exact hstepC ⟨c.val + 1, hc1⟩ (by unfold natDist; dsimp; omega) (fun h => by
                  have h' := ((hI_iff _).1 h).2.1; simp [gridCol_gridVert hMpos] at h'; omega)
              · exact hstepC ⟨c.val - 1, by have := c.isLt; omega⟩ (by unfold natDist; dsimp; have := c.isLt; omega)
                  (fun h => by
                    have h' := ((hI_iff _).1 h).2.1; simp [gridCol_gridVert hMpos] at h'; have := c.isLt; omega)
        rcases hnbr with ⟨v, hv, hadj⟩
        rcases (primalGraph_adj_iff _ _ _).1 (hedge_keep w v hαw (hα_out v hv) hadj) with ⟨_, cl, hcl, _, hwcl⟩
        exact (mem_varsCNF _ _).2 ⟨cl, hcl, hwcl⟩
    let wRef : Fin (M * M) := gridVert M M ⟨1, by omega⟩ ⟨1, by omega⟩
    have hwRef_out : wRef ∉ Ipriv := fun h => by
      have := ((hI_iff wRef).1 h).1; simp [wRef, gridRow_gridVert hMpos] at this
    have hne : conditionCNF G α ≠ [] := fun h => by
      have hm : wRef ∈ varsCNF (conditionCNF G α) := by
        rw [hvars]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hd => hwRef_out (hdom hd)⟩
      rw [h] at hm; simp [varsCNF] at hm
    have htoRef : ∀ w ∈ varsCNF (conditionCNF G α),
        ReachIn (primalGraph (conditionCNF G α)) (varsCNF (conditionCNF G α)) w wRef := by
      have hwalk_row : ∀ (r c₁ c₂ : Fin M), r.val % 3 ≠ 0 →
          ReachIn (primalGraph (conditionCNF G α)) (varsCNF (conditionCNF G α))
            (gridVert M M r c₁) (gridVert M M r c₂) := fun r c₁ c₂ hr => by
        have hmem_r : ∀ c : Fin M, gridVert M M r c ∈ varsCNF (conditionCNF G α) := fun c => by
          rw [hvars]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hd =>
            hr (by have := ((hI_iff _).1 (hdom hd)).1; simpa [gridRow_gridVert hMpos] using this)⟩
        have hstep : ∀ d (a b : Fin M), a.val + d = b.val →
            ReachIn (primalGraph (conditionCNF G α)) (varsCNF (conditionCNF G α))
              (gridVert M M r a) (gridVert M M r b) := fun d => by
          induction d with
          | zero => intro a b h; have : a = b := Fin.ext (by omega); subst this; exact ReachIn.refl (hmem_r a)
          | succ d ih =>
            intro a b h; let a' : Fin M := ⟨a.val + 1, by have := b.isLt; omega⟩
            have hadj : (gridGraph M M).adj (gridVert M M r a) (gridVert M M r a') = true := by
              rw [gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos,
                gridRow_gridVert hMpos, gridCol_gridVert hMpos]
              exact Or.inl ⟨rfl, by unfold natDist; simp [a']⟩
            have hpa := hedge_keep _ _ (hα_out _ fun hd => hr (by
                have := ((hI_iff _).1 hd).1; simpa [gridRow_gridVert hMpos] using this))
              (hα_out _ fun hd => hr (by have := ((hI_iff _).1 hd).1; simpa [gridRow_gridVert hMpos] using this)) hadj
            exact ReachIn.step (hmem_r a) hpa (ih a' b (by simp [a']; omega))
        by_cases hle : c₁.val ≤ c₂.val
        · exact hstep (c₂.val - c₁.val) c₁ c₂ (by omega)
        · exact (hstep (c₁.val - c₂.val) c₂ c₁ (by omega)).symm
      have hwalk_col : ∀ (c r₁ r₂ : Fin M), c.val % 3 ≠ 0 →
          ReachIn (primalGraph (conditionCNF G α)) (varsCNF (conditionCNF G α))
            (gridVert M M r₁ c) (gridVert M M r₂ c) := fun c r₁ r₂ hc => by
        have hmem_c : ∀ r : Fin M, gridVert M M r c ∈ varsCNF (conditionCNF G α) := fun r => by
          rw [hvars]; exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun hd =>
            hc (by have := ((hI_iff _).1 (hdom hd)).2.1; simpa [gridCol_gridVert hMpos] using this)⟩
        have hstep : ∀ d (a b : Fin M), a.val + d = b.val →
            ReachIn (primalGraph (conditionCNF G α)) (varsCNF (conditionCNF G α))
              (gridVert M M a c) (gridVert M M b c) := fun d => by
          induction d with
          | zero => intro a b h; have : a = b := Fin.ext (by omega); subst this; exact ReachIn.refl (hmem_c a)
          | succ d ih =>
            intro a b h; let a' : Fin M := ⟨a.val + 1, by have := b.isLt; omega⟩
            have hadj : (gridGraph M M).adj (gridVert M M a c) (gridVert M M a' c) = true := by
              rw [gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos,
                gridRow_gridVert hMpos, gridCol_gridVert hMpos]
              exact Or.inr ⟨rfl, by unfold natDist; simp [a']⟩
            have hpa := hedge_keep _ _ (hα_out _ fun hd => hc (by
                have := ((hI_iff _).1 hd).2.1; simpa [gridCol_gridVert hMpos] using this))
              (hα_out _ fun hd => hc (by have := ((hI_iff _).1 hd).2.1; simpa [gridCol_gridVert hMpos] using this)) hadj
            exact ReachIn.step (hmem_c a) hpa (ih a' b (by simp [a']; omega))
        by_cases hle : r₁.val ≤ r₂.val
        · exact hstep (r₂.val - r₁.val) r₁ r₂ (by omega)
        · exact (hstep (r₁.val - r₂.val) r₂ r₁ (by omega)).symm
      intro w hw
      have hαw := eq_none_of_not_mem_dom (Finset.mem_sdiff.1 (hvars ▸ hw)).2
      let r := gridRow hMpos w; let c := gridCol hMpos w
      have hw_eq : gridVert M M r c = w := gridVert_gridRow_gridCol hMpos w
      by_cases hr : r.val % 3 ≠ 0
      · exact (hw_eq ▸ hwalk_row r c ⟨1, by omega⟩ hr).trans (hwalk_col ⟨1, by omega⟩ r ⟨1, by omega⟩ (by dsimp; omega))
      · by_cases hc : c.val % 3 ≠ 0
        · exact (hw_eq ▸ hwalk_col c r ⟨1, by omega⟩ hc).trans
            (hwalk_row ⟨1, by omega⟩ c ⟨1, by omega⟩ (by dsimp; omega))
        · push Not at hr hc
          have hcm : c.val % 3 = 0 := hc; have hclt := c.isLt
          have hnext : ∃ c' : Fin M, c'.val % 3 ≠ 0 ∧ natDist c.val c'.val = 1 := by
            by_cases hlt : c.val + 1 < M
            · exact ⟨⟨c.val + 1, hlt⟩, by dsimp; omega, by unfold natDist; dsimp; omega⟩
            · exact ⟨⟨c.val - 1, by omega⟩, by dsimp; omega, by unfold natDist; dsimp; omega⟩
          rcases hnext with ⟨c', hc'mod, hdist⟩
          have hadj : (gridGraph M M).adj w (gridVert M M r c') = true := by
            rw [← hw_eq, gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos,
              gridRow_gridVert hMpos, gridCol_gridVert hMpos]; exact Or.inl ⟨rfl, hdist⟩
          have hpa := hedge_keep w (gridVert M M r c') hαw (hα_out _ fun hd => hc'mod (by
              have := ((hI_iff _).1 hd).2.1; simpa [gridCol_gridVert hMpos] using this)) hadj
          exact ReachIn.step hw hpa
            ((hwalk_col c' r ⟨1, by omega⟩ hc'mod).trans (hwalk_row ⟨1, by omega⟩ c' ⟨1, by omega⟩ (by dsimp; omega)))
    exact ⟨hno, hne, hvars, fun u hu v hv => (htoRef u hu).trans (htoRef v hv).symm⟩
  have hmem_cache : ∀ T : Finset (Fin (M / 3) × Fin (M / 3)),
      ∃ j, (conditionCNF G (privGridAssign hMpos T), j) ∈ stOut.cache := by
    intro T
    let αT := privGridAssign hMpos T
    let Pref (α : PartialAssign (M * M)) : Prop :=
      α.SubAssign αT ∧ ∀ u ∈ Ipriv \ α.dom, ∀ w ∈ α.dom, (TD.topNode w).val < (TD.topNode u).val
    let HasT (st : CompilerState (M * M)) : Prop := ∃ j, (conditionCNF G αT, j) ∈ st.cache
    let CacheHas (st : CompilerState (M * M)) : Prop :=
      ∀ α, Pref α → (∃ j, (conditionCNF G α, j) ∈ st.cache) → HasT st
    have hdom_of_pref : ∀ {α : PartialAssign (M * M)}, Pref α → α.dom ⊆ Ipriv := fun {α} hP w hw => by
      have hs := (PartialAssign.mem_dom α w).1 hw
      cases h : α w with | none => simp [h] at hs | some b => exact (hdom_pa T) ▸ mem_dom_of_eq_some (hP.1 w b h)
    have hmut : ∀ {H : CNF (M * M)} {Scur : Finset (Fin (M * M))} {st st' : CompilerState (M * M)} {out : Nat},
        CompileRun (cfgStaticBare TD) H Scur st out st' →
        Scur = ∅ → CacheHas st → CacheHas st' ∧ (∀ α, Pref α → H = conditionCNF G α → HasT st') := by
      intro H Scur st st' out hr
      exact (@CompileRun.rec (M * M) (cfgStaticBare TD)
        (fun H Scur st _ st' _ =>
          Scur = ∅ → CacheHas st → CacheHas st' ∧ (∀ α, Pref α → H = conditionCNF G α → HasT st'))
        (fun _ st _ st' _ => CacheHas st → CacheHas st')
        (by intro H H' _ τ st hproc hunsat _ hch
            simp only [cfgStaticBare, ValidProcess] at hproc; rcases hproc with ⟨rfl, rfl⟩
            exact ⟨hch, fun α hP hEq => False.elim ((hconn_pref α (hdom_of_pref hP)).1 (hEq ▸ hunsat))⟩)
        (by intro H _ τ st hproc _ hch
            simp only [cfgStaticBare, ValidProcess] at hproc; rcases hproc with ⟨hnil, rfl⟩
            exact ⟨hch, fun α hP hEq => False.elim ((hconn_pref α (hdom_of_pref hP)).2.1 (hEq.symm.trans hnil.symm))⟩)
        (by intro H H' _ τ st idx hproc _ _ hhit _ hch
            simp only [cfgStaticBare, ValidProcess] at hproc; rcases hproc with ⟨rfl, rfl⟩
            exact ⟨hch, fun α hP hEq => hch α hP ⟨idx, hEq ▸ hhit⟩⟩)
        (by intro H H' _ τ st stMid comps kidIdxs hproc _ _ _ hnodup hiff hmulti _ ihSub _ hch
            simp only [cfgStaticBare, ValidProcess] at hproc; rcases hproc with ⟨rfl, rfl⟩
            have hchM := ihSub hch
            have hnot_pref : ∀ α, Pref α → H' ≠ conditionCNF G α := fun α hP hEq => by
              have h1 := (connectedComps_card_le_one_iff _ _).2 (hEq ▸ (hconn_pref α (hdom_of_pref hP)).2.2.2)
              have h2 : comps.toFinset = connectedComps (primalGraph H') (varsCNF H') := by ext D; simp [hiff]
              have h3 := List.toFinset_card_of_nodup hnodup; rw [h2] at h3; omega
            refine ⟨fun α hP ⟨j, hj⟩ => ?_, fun α hP hEq => False.elim (hnot_pref α hP hEq)⟩
            rw [finalizeNode_cache_eq, List.mem_cons] at hj
            rcases hj with heq | htail
            · cases heq; exact False.elim (hnot_pref α hP rfl)
            · rcases hchM α hP ⟨j, htail⟩ with ⟨k, hk⟩
              exact ⟨k, by rw [finalizeNode_cache_eq]; exact List.mem_cons_of_mem _ hk⟩)
        (by intro H H' Scur S_eff τ st stHi stLo x hiIdx loIdx
              hproc _ _ _ _ hcut hx hhi hlo ihHi ihLo hS0 hch
            simp only [cfgStaticBare, ValidProcess] at hproc; rcases hproc with ⟨rfl, rfl⟩; subst hS0
            have hvc : ValidCutset (.static Finset.univ (gridGraph M M) TD) H' S_eff := by
              rcases hcut with ⟨hne, _⟩ | ⟨_, hvc⟩
              · simp at hne
              · exact hvc
            rcases validCutset_static_singleton_of_inj TD (fun u _ v _ h => hTDinj u v h) hvc with
              ⟨x₀, hx₀H, hSeff, hmin⟩
            have hx_eq : x₀ = x := (Finset.mem_singleton.1 (hSeff ▸ hx)).symm; subst x₀
            have hSerase : S_eff.erase x = ∅ := by rw [hSeff]; simp
            have h1 := ihHi hSerase hch; have h2 := ihLo hSerase h1.1
            have hstep : ∀ α, Pref α → H' = conditionCNF G α →
                HasT (finalizeNode stLo (.dec x loIdx hiIdx) [] H').2 := fun α hP hEq => by
              have hdom := hdom_of_pref hP
              by_cases hfull : α.dom = Ipriv
              · have hα_eq : α = αT := by
                  funext w; by_cases hw : w ∈ Ipriv
                  · have hs := (PartialAssign.mem_dom α w).1 (hfull ▸ hw)
                    cases hαw : α w with | none => simp [hαw] at hs | some b => exact (hP.1 w b hαw).symm
                  · dsimp only [αT]
                    rw [eq_none_of_not_mem_dom (fun hd => hw (hdom hd)),
                        eq_none_of_not_mem_dom (fun hd => hw ((hdom_pa T) ▸ hd))]
                refine ⟨(stLo.pushNode (.dec x loIdx hiIdx)).1, ?_⟩
                rw [finalizeNode_cache_eq, hEq, hα_eq]; exact List.mem_cons_self ..
              · have hne_rem : (Ipriv \ α.dom).Nonempty := by
                  by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
                  exact hfull (Finset.Subset.antisymm hdom he)
                rcases hne_rem with ⟨u₀, hu₀⟩
                have hu₀V : u₀ ∈ varsCNF H' := by
                  rw [hEq, (hconn_pref α hdom).2.2.1]
                  exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, (Finset.mem_sdiff.1 hu₀).2⟩
                have hxI : x ∈ Ipriv := by
                  by_contra hxnot
                  have h1' := hI_first u₀ (Finset.mem_sdiff.1 hu₀).1 x hxnot
                  have h2' := hmin u₀ hu₀V; omega
                have hx_ndom : x ∉ α.dom := (Finset.mem_sdiff.1 ((hconn_pref α hdom).2.2.1 ▸ (hEq ▸ hx₀H))).2
                have hx_some : ∃ b, αT x = some b := by
                  have hs := (PartialAssign.mem_dom αT x).1 ((hdom_pa T).symm ▸ hxI)
                  cases hb : αT x with | none => simp [hb] at hs | some b => exact ⟨b, rfl⟩
                rcases hx_some with ⟨b, hb⟩
                let α' := α.extend x b
                have hP' : Pref α' := by
                  refine ⟨fun w bw h => by
                    dsimp only [α', PartialAssign.extend] at h; split_ifs at h with hwx
                    · cases h; exact hwx ▸ hb
                    · exact hP.1 w bw h, fun u hu w hw => ?_⟩
                  have hdom' : α'.dom = insert x α.dom := PartialAssign.dom_extend α x b
                  rw [hdom', Finset.mem_insert] at hw; rw [hdom', Finset.mem_sdiff, Finset.mem_insert] at hu
                  rcases hw with rfl | hw0
                  · have huV : u ∈ varsCNF H' := by
                      rw [hEq, (hconn_pref α hdom).2.2.1]
                      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => hu.2 (Or.inr h)⟩
                    exact Nat.lt_of_le_of_ne (hmin u huV) (fun e => hu.2 (Or.inl (hTDinj w u (Fin.ext e)).symm))
                  · exact hP.2 u (Finset.mem_sdiff.2 ⟨hu.1, fun h => hu.2 (Or.inr h)⟩) w hw0
                have hcond_eq : conditionCNF H' (PartialAssign.single x b) = conditionCNF G α' := by
                  rw [hEq, conditionCNF_paCompose]; congr 1; funext w
                  dsimp only [paCompose, PartialAssign.single, α', PartialAssign.extend]
                  by_cases hwx : w = x
                  · subst hwx; simp [eq_none_of_not_mem_dom hx_ndom]
                  · cases α w <;> simp [hwx]
                have hHasLo : HasT stLo := by
                  cases b with
                  | true => rcases h1.2 α' hP' hcond_eq with ⟨k, hk⟩; exact ⟨k, compileRun_cache_sub hlo _ hk⟩
                  | false => exact h2.2 α' hP' hcond_eq
                rcases hHasLo with ⟨k, hk⟩
                exact ⟨k, by rw [finalizeNode_cache_eq]; exact List.mem_cons_of_mem _ hk⟩
            refine ⟨fun α hP ⟨j, hj⟩ => ?_, hstep⟩
            rw [finalizeNode_cache_eq, List.mem_cons] at hj
            rcases hj with heq | htail
            · cases heq; exact hstep α hP rfl
            · rcases h2.1 α hP ⟨j, htail⟩ with ⟨k, hk⟩
              exact ⟨k, by rw [finalizeNode_cache_eq]; exact List.mem_cons_of_mem _ hk⟩)
        (fun _ h => h)
        (fun _ _ ihH ihT h => ihT (ihH rfl h).1)
        H Scur st out st' hr)
    have hmut0 := hmut hrun rfl (fun _ _ ⟨_, h⟩ => by simp [CompilerState.init] at h)
    have hP0 : Pref (PartialAssign.empty (M * M)) := by
      refine ⟨fun _ _ h => (by cases h), fun _ _ w hw => ?_⟩
      have := (PartialAssign.mem_dom (PartialAssign.empty (M * M)) w).1 hw; simp [PartialAssign.empty] at this
    have hG_eq : G = conditionCNF G (PartialAssign.empty (M * M)) :=
      (conditionCNF_assignOfTerm_nil (by
        intro hmem; rcases (hmem_G []).1 hmem with ⟨_, _, _, _, h | h⟩ <;> cases h)).symm
    exact hmut0.2 (PartialAssign.empty (M * M)) hP0 hG_eq
  have hsub : ((Finset.univ : Finset (Fin (M / 3) × Fin (M / 3))).powerset.image fun T =>
      conditionCNF G (privGridAssign hMpos T)) ⊆ (stOut.cache.map Prod.fst).toFinset := by
    intro K hK; rcases Finset.mem_image.1 hK with ⟨T, _, rfl⟩
    rcases hmem_cache T with ⟨j, hj⟩
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨(_, j), hj, rfl⟩)
  have h1 := Finset.card_le_card hsub
  have h2 : (stOut.cache.map Prod.fst).toFinset.card ≤ stOut.nodes.length :=
    le_trans (List.toFinset_card_le (stOut.cache.map Prod.fst))
      (by rw [List.length_map]; exact compileRun_cache_le_nodes hrun (by simp [CompilerState.init]))
  unfold DecisionDNNF.size; rw [hCnodes]; exact le_trans hcard_res (le_trans h1 h2)

/- Helper: conditioning a formula by a partial assignment disjoint from its variables is a no-op. -/
private theorem conditionCNF_ignore_outside {n : Nat} {H : CNF n} (hne : [] ∉ H)
    {δ : PartialAssign n} (hdisj : ∀ w ∈ varsCNF H, δ w = none) :
    conditionCNF H δ = H := by
  have hfm : ∀ L : CNF n, (∀ c ∈ L, ∀ w ∈ varsClause c, δ w = none) →
      L.filterMap (fun c => restrictClause c δ) = L := fun L hL => by
    induction L with
    | nil => rfl
    | cons c rest ih =>
      have hc : restrictClause c δ = some c := by
        unfold restrictClause
        have hns : c.any (litSatBy δ) = false := by
          rw [Bool.eq_false_iff]; intro h; rcases List.any_eq_true.1 h with ⟨l, hl, hs⟩
          have hd := hL c (List.mem_cons_self ..) l.1 ((mem_varsClause c l.1).2 ⟨l.2, hl⟩)
          simp [litSatBy, hd] at hs
        rw [hns]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
        exact List.filter_eq_self.2 fun l hl => by
          have hd := hL c (List.mem_cons_self ..) l.1 ((mem_varsClause c l.1).2 ⟨l.2, hl⟩); simp [hd]
      simp [hc, ih fun c' hc' => hL c' (List.mem_cons_of_mem _ hc')]
  have hall : ∀ c ∈ H, ∀ w ∈ varsClause c, δ w = none := fun c hc w hw =>
    hdisj w ((mem_varsCNF H w).2 ⟨c, hc, hw⟩)
  unfold conditionCNF simplifyCNF; rw [hfm H hall]; simp [hne]

/- Row-major prefix constant assignment on `gridEqCNF M emb []` (`[Colnet24-E3]` repair). -/
private def gridPrefAssign {N M : Nat} (emb : Fin (M * M) → Fin N) (k : Nat) (b : Bool) :
    PartialAssign N := fun w =>
  if ∃ a : Fin (M * M), a.val < k ∧ emb a = w then some b else none

/- Connectedness and closure of `gridEqCNF M emb []` under row-major prefix conditioning. -/
private theorem gridEqCNF_pref_props {N M : Nat} (hM : 2 ≤ M) {emb : Fin (M * M) → Fin N}
    (hinj : Function.Injective emb) (k : Nat) (hk : k ≤ M * M) (b : Bool) :
    let G := gridEqCNF M emb ([] : Clause N)
    let H := conditionCNF G (gridPrefAssign emb k b)
    [] ∉ H ∧
    (k = M * M → H = []) ∧
    (∀ hlt : k < M * M,
      IsConnectedIn (primalGraph H) (varsCNF H) ∧
      emb ⟨k, hlt⟩ ∈ varsCNF H ∧
      (∀ y ∈ varsCNF H, ∃ a : Fin (M * M), k ≤ a.val ∧ y = emb a) ∧
      (∀ b' : Bool,
        conditionCNF H (PartialAssign.single (emb ⟨k, hlt⟩) b') =
          if k = 0 then conditionCNF G (gridPrefAssign emb 1 b')
          else if b' = b then conditionCNF G (gridPrefAssign emb (k + 1) b)
          else [[]])) := by
  intro G H
  have hMpos : 0 < M := by omega
  have hmem_G : ∀ c : Clause N, c ∈ G ↔
      ∃ u v : Fin (M * M), u.val < v.val ∧ (gridGraph M M).adj u v = true ∧
        (c = [(emb u, false), (emb v, true)] ∨ c = [(emb u, true), (emb v, false)]) := fun c => by
    simp only [G, gridEqCNF, List.mem_flatMap, List.mem_finRange, true_and, List.append_nil]
    constructor
    · rintro ⟨u, v, hc⟩; split_ifs at hc with hcond
      · rcases List.mem_cons.1 hc with rfl | h1
        · exact ⟨u, v, hcond.1, hcond.2, Or.inl rfl⟩
        · rcases List.mem_cons.1 h1 with rfl | h2
          · exact ⟨u, v, hcond.1, hcond.2, Or.inr rfl⟩
          · cases h2
      · cases hc
    · rintro ⟨u, v, hlt, hadj, rfl | rfl⟩ <;> exact ⟨u, v, by simp [hlt, hadj]⟩
  have hpa_lt : ∀ a : Fin (M * M), a.val < k → gridPrefAssign emb k b (emb a) = some b := fun a ha => by
    unfold gridPrefAssign; simp [show ∃ c : Fin (M * M), c.val < k ∧ emb c = emb a from ⟨a, ha, rfl⟩]
  have hpa_ge : ∀ a : Fin (M * M), k ≤ a.val → gridPrefAssign emb k b (emb a) = none := fun a ha => by
    unfold gridPrefAssign
    have hnot : ¬ ∃ c : Fin (M * M), c.val < k ∧ emb c = emb a := fun ⟨c, hc, heq⟩ => by
      have := hinj heq; subst this; omega
    simp [hnot]
  have hnn : [] ∉ G.filterMap (fun c => restrictClause c (gridPrefAssign emb k b)) := fun hmem => by
    rcases List.mem_filterMap.1 hmem with ⟨c, hcG, hrc⟩
    rcases restrictClause_eq_some_spec hrc with ⟨hns, hfilt⟩
    have hbad : ∀ {u v : Fin (M * M)} {p1 p2 : Bool}, p1 = !p2 →
        ([(emb u, p1), (emb v, p2)] : Clause N).any (litSatBy (gridPrefAssign emb k b)) = false →
        [] = ([(emb u, p1), (emb v, p2)] : Clause N).filter (fun l => (gridPrefAssign emb k b l.1).isNone) →
        False := fun {u v p1 p2} hopp hns' hf' => by
      have hu : u.val < k := by by_contra hge; simp [hpa_ge u (by omega)] at hf'
      have hv : v.val < k := by by_contra hge; simp [hpa_ge v (by omega)] at hf'
      simp only [List.any_cons, List.any_nil, litSatBy, hpa_lt u hu, hpa_lt v hv, Bool.or_false] at hns'
      subst hopp; cases b <;> cases p2 <;> simp at hns'
    rcases (hmem_G c).1 hcG with ⟨u, v, _, _, rfl | rfl⟩
    · exact hbad rfl hns hfilt
    · exact hbad rfl hns hfilt
  have hno : [] ∉ H := fun h => by unfold H conditionCNF simplifyCNF at h; simp only [hnn, ↓reduceIte] at h
  have hmem_H : ∀ c, c ∈ H ↔ ∃ c0 ∈ G, restrictClause c0 (gridPrefAssign emb k b) = some c := fun c => by
    unfold H conditionCNF simplifyCNF; simp only [hnn, ↓reduceIte, List.mem_filterMap]
  have hfull : k = M * M → H = [] := fun heq => by
    cases hL : H with
    | nil => rfl
    | cons c _ =>
      exfalso; rcases (hmem_H c).1 (by rw [hL]; simp) with ⟨c0, hc0G, hrc⟩
      rcases (hmem_G c0).1 hc0G with ⟨u, v, _, _, rfl | rfl⟩ <;>
        (have hu : u.val < k := heq ▸ u.isLt; have hv : v.val < k := heq ▸ v.isLt
         cases b <;> simp [restrictClause, litSatBy, hpa_lt u hu, hpa_lt v hv] at hrc)
  refine ⟨hno, hfull, fun hlt => ?_⟩
  have hvars_sub : ∀ y ∈ varsCNF H, ∃ a : Fin (M * M), k ≤ a.val ∧ y = emb a := fun y hy => by
    rcases (mem_varsCNF H y).1 hy with ⟨c, hcH, hyc⟩
    rcases (hmem_H c).1 hcH with ⟨c0, hc0G, hrc⟩
    rcases restrictClause_eq_some_spec hrc with ⟨_, rfl⟩
    rcases (mem_varsClause _ y).1 hyc with ⟨p, hp⟩; rcases List.mem_filter.1 hp with ⟨hp0, hnone⟩
    rcases (hmem_G c0).1 hc0G with ⟨u, v, _, _, rfl | rfl⟩ <;>
      (simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp0
       rcases hp0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
       · exact ⟨u, by by_contra h'; simp [hpa_lt u (by omega)] at hnone, rfl⟩
       · exact ⟨v, by by_contra h'; simp [hpa_lt v (by omega)] at hnone, rfl⟩)
  have hedge : ∀ u v : Fin (M * M), k ≤ u.val → k ≤ v.val → (gridGraph M M).adj u v = true →
      (primalGraph H).adj (emb u) (emb v) = true := fun u v hu hv hadj => by
    have hne : u ≠ v := fun e => by subst e; rw [(gridGraph M M).loopless] at hadj; cases hadj
    have hpair : ∃ a c : Fin (M * M), a.val < c.val ∧ (gridGraph M M).adj a c = true ∧
        ((a = u ∧ c = v) ∨ (a = v ∧ c = u)) := by
      by_cases h : u.val < v.val
      · exact ⟨u, v, h, hadj, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨v, u, Nat.lt_of_le_of_ne (Nat.le_of_not_gt h) (fun e => hne (Fin.ext e.symm)),
          by rw [(gridGraph M M).symm]; exact hadj, Or.inr ⟨rfl, rfl⟩⟩
    rcases hpair with ⟨a, c, hac, hadj', hcs⟩
    have ha : gridPrefAssign emb k b (emb a) = none :=
      hpa_ge a (by rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hu; exact hv)
    have hc : gridPrefAssign emb k b (emb c) = none :=
      hpa_ge c (by rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hv; exact hu)
    have hcl : [(emb a, false), (emb c, true)] ∈ H :=
      (hmem_H _).2 ⟨_, (hmem_G _).2 ⟨a, c, hac, hadj', Or.inl rfl⟩, by unfold restrictClause; simp [litSatBy, ha, hc]⟩
    refine (primalGraph_adj_iff H _ _).2 ⟨fun h => hne (hinj h), _, hcl, ?_, ?_⟩
    · rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_varsClause _ _).2 ⟨true, by simp⟩
      · exact (mem_varsClause _ _).2 ⟨false, by simp⟩
    · rcases hcs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (mem_varsClause _ _).2 ⟨false, by simp⟩
      · exact (mem_varsClause _ _).2 ⟨true, by simp⟩
  have hunit_k : 0 < k → [(emb ⟨k, hlt⟩, b)] ∈ H := fun hkpos => by
    let vk : Fin (M * M) := ⟨k, hlt⟩
    have hpred : ∃ p : Fin (M * M), p.val < k ∧ (gridGraph M M).adj p vk = true := by
      let r := gridRow hMpos vk; let c := gridCol hMpos vk
      have hvk_eq : r.val * M + c.val = k := congrArg Fin.val (gridVert_gridRow_gridCol hMpos vk)
      by_cases hc0 : 0 < c.val
      · refine ⟨gridVert M M r ⟨c.val - 1, by have := c.isLt; omega⟩, ?_, ?_⟩
        · simp only [gridVert]; omega
        · rw [← gridVert_gridRow_gridCol hMpos vk, gridGraph_adj_iff hMpos,
            gridRow_gridVert hMpos, gridCol_gridVert hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos]
          exact Or.inl ⟨rfl, by unfold natDist; dsimp; omega⟩
      · have hrpos : 0 < r.val := by
          by_contra hr0; have h1 : r.val = 0 := by omega
          have h2 : c.val = 0 := by omega
          rw [h1, h2] at hvk_eq; simp at hvk_eq; omega
        refine ⟨gridVert M M ⟨r.val - 1, by have := r.isLt; omega⟩ c, ?_, ?_⟩
        · simp only [gridVert]
          have h1 : (r.val - 1) * M + M = r.val * M := by rw [← Nat.succ_mul]; congr 1; omega
          omega
        · rw [← gridVert_gridRow_gridCol hMpos vk, gridGraph_adj_iff hMpos,
            gridRow_gridVert hMpos, gridCol_gridVert hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos]
          exact Or.inr ⟨rfl, by unfold natDist; dsimp; omega⟩
    rcases hpred with ⟨p, hpk, hadj⟩
    refine (hmem_H _).2 ⟨[(emb p, !b), (emb vk, b)],
      (hmem_G _).2 ⟨p, vk, hpk, hadj, by cases b <;> simp⟩, ?_⟩
    unfold restrictClause; cases b <;> simp [litSatBy, hpa_lt p hpk, hpa_ge vk (le_refl k), vk]
  have hvk_mem : emb ⟨k, hlt⟩ ∈ varsCNF H := by
    by_cases hk0 : k = 0
    · have h0lt : 0 < M * M := by omega
      have hadj : (gridGraph M M).adj ⟨0, h0lt⟩ ⟨1, by have := Nat.mul_le_mul hM hM; omega⟩ = true := by
        rw [gridGraph_adj_iff hMpos]; left
        refine ⟨Fin.ext (by
          show 0 / M = 1 / M; rw [Nat.zero_div, Nat.div_eq_of_lt (by omega)]),
          by unfold natDist; show (0 % M - 1 % M) + (1 % M - 0 % M) = 1
             rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < M)]⟩
      have hpa := hedge ⟨0, h0lt⟩ ⟨1, by have := Nat.mul_le_mul hM hM; omega⟩ (by omega) (by omega) hadj
      rcases (primalGraph_adj_iff H _ _).1 hpa with ⟨_, c, hc, _, h0⟩
      subst hk0; exact (mem_varsCNF H _).2 ⟨c, hc, h0⟩
    · exact (mem_varsCNF H _).2 ⟨[(emb ⟨k, hlt⟩, b)], hunit_k (by omega), (mem_varsClause _ _).2 ⟨b, by simp⟩⟩
  have hconn : IsConnectedIn (primalGraph H) (varsCNF H) := by
    let vLast : Fin (M * M) := ⟨M * M - 1, by have := Nat.mul_le_mul hM hM; omega⟩
    have htoLast : ∀ a : Fin (M * M), k ≤ a.val → emb a ∈ varsCNF H →
        ReachIn (primalGraph H) (varsCNF H) (emb a) (emb vLast) := by
      have hmem_of_adj : ∀ u v : Fin (M * M), k ≤ u.val → k ≤ v.val → (gridGraph M M).adj u v = true →
          emb u ∈ varsCNF H ∧ emb v ∈ varsCNF H := fun u v hu hv hadj => by
        rcases (primalGraph_adj_iff H _ _).1 (hedge u v hu hv hadj) with ⟨_, c, hc, hv', hu'⟩
        exact ⟨(mem_varsCNF H _).2 ⟨c, hc, hu'⟩, (mem_varsCNF H _).2 ⟨c, hc, hv'⟩⟩
      have hstep_e : ∀ d (r c : Fin M), c.val + d = M - 1 → k ≤ (gridVert M M r c).val →
          emb (gridVert M M r c) ∈ varsCNF H →
          ReachIn (primalGraph H) (varsCNF H) (emb (gridVert M M r c)) (emb (gridVert M M r ⟨M - 1, by omega⟩)) := by
        intro d; induction d with
        | zero =>
          intro r c hc _ hm; have hce : c = ⟨M - 1, by omega⟩ := Fin.ext hc
          rw [hce]; exact ReachIn.refl (hce ▸ hm)
        | succ d ih =>
          intro r c hc hk_a hm; let c' : Fin M := ⟨c.val + 1, by omega⟩
          have hadj : (gridGraph M M).adj (gridVert M M r c) (gridVert M M r c') = true := by
            rw [gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos,
              gridRow_gridVert hMpos, gridCol_gridVert hMpos]; exact Or.inl ⟨rfl, by unfold natDist; simp [c']⟩
          have hk' : k ≤ (gridVert M M r c').val := by simp [gridVert, c'] at hk_a ⊢; omega
          exact ReachIn.step hm (hedge _ _ hk_a hk' hadj)
            (ih r c' (by simp [c']; omega) hk' (hmem_of_adj _ _ hk_a hk' hadj).2)
      have hstep_s : ∀ d (r : Fin M), r.val + d = M - 1 → k ≤ (gridVert M M r ⟨M - 1, by omega⟩).val →
          emb (gridVert M M r ⟨M - 1, by omega⟩) ∈ varsCNF H →
          ReachIn (primalGraph H) (varsCNF H) (emb (gridVert M M r ⟨M - 1, by omega⟩))
            (emb (gridVert M M ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩)) := by
        intro d; induction d with
        | zero =>
          intro r hr _ hm; have hre : r = ⟨M - 1, by omega⟩ := Fin.ext hr
          rw [hre]; exact ReachIn.refl (hre ▸ hm)
        | succ d ih =>
          intro r hr hk_a hm; let r' : Fin M := ⟨r.val + 1, by omega⟩
          have hadj : (gridGraph M M).adj (gridVert M M r ⟨M - 1, by omega⟩)
              (gridVert M M r' ⟨M - 1, by omega⟩) = true := by
            rw [gridGraph_adj_iff hMpos, gridRow_gridVert hMpos, gridCol_gridVert hMpos,
              gridRow_gridVert hMpos, gridCol_gridVert hMpos]; exact Or.inr ⟨rfl, by unfold natDist; simp [r']⟩
          have hk' : k ≤ (gridVert M M r' ⟨M - 1, by omega⟩).val := by
            simp only [gridVert, r'] at hk_a ⊢; have := Nat.mul_le_mul_right M (Nat.le_succ r.val); nlinarith
          exact ReachIn.step hm (hedge _ _ hk_a hk' hadj)
            (ih r' (by simp [r']; omega) hk' (hmem_of_adj _ _ hk_a hk' hadj).2)
      intro a ha hma
      have hvL : gridVert M M ⟨M - 1, by omega⟩ ⟨M - 1, by omega⟩ = vLast := by
        apply Fin.ext; simp only [gridVert, vLast]
        have h1 : (M - 1) * M + M = M * M := by rw [← Nat.succ_mul]; congr 1; omega
        omega
      let r := gridRow hMpos a; let c := gridCol hMpos a
      have ha_eq : gridVert M M r c = a := gridVert_gridRow_gridCol hMpos a
      have hka_v : r.val * M + c.val = a.val := congrArg Fin.val ha_eq
      have h1 := hstep_e (M - 1 - c.val) r c (by have := c.isLt; omega) (ha_eq.symm ▸ ha) (ha_eq.symm ▸ hma)
      rw [← hvL]; exact (ha_eq ▸ h1).trans (hstep_s (M - 1 - r.val) r (by have := r.isLt; omega)
        (by simp only [gridVert]; have := c.isLt; omega) h1.mem_right)
    intro u hu v hv
    rcases hvars_sub u hu with ⟨au, hau, rfl⟩; rcases hvars_sub v hv with ⟨av, hav, rfl⟩
    exact (htoLast au hau hu).trans (htoLast av hav hv).symm
  refine ⟨hconn, hvk_mem, hvars_sub, fun b' => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0; simp only [↓reduceIte]; rw [conditionCNF_paCompose]; congr 1; funext w
    dsimp only [paCompose, gridPrefAssign, PartialAssign.single]
    have h0 : ¬ ∃ a : Fin (M * M), a.val < 0 ∧ emb a = w := fun ⟨_, ha, _⟩ => by omega
    simp only [h0, ↓reduceIte]
    by_cases hwx : w = emb ⟨0, hlt⟩
    · subst hwx
      have hex1 : ∃ a : Fin (M * M), a.val < 1 ∧ emb a = emb ⟨0, hlt⟩ := ⟨⟨0, hlt⟩, Nat.zero_lt_one, rfl⟩
      simp only [hex1, ↓reduceIte]
    · have hno1 : ¬ ∃ a : Fin (M * M), a.val < 1 ∧ emb a = w := fun ⟨a, ha, heq⟩ =>
        hwx (heq.symm.trans (congrArg emb (Fin.ext (show a.val = 0 by omega))))
      simp only [hwx, hno1, ↓reduceIte]
  · by_cases hbb : b' = b
    · simp only [hk0, hbb, ↓reduceIte]; rw [conditionCNF_paCompose]; congr 1; funext w
      dsimp only [paCompose, gridPrefAssign, PartialAssign.single]
      by_cases h1 : ∃ a : Fin (M * M), a.val < k ∧ emb a = w
      · rcases h1 with ⟨a, ha, rfl⟩
        simp [show ∃ c : Fin (M * M), c.val < k ∧ emb c = emb a from ⟨a, ha, rfl⟩,
              show ∃ c : Fin (M * M), c.val < k + 1 ∧ emb c = emb a from ⟨a, by omega, rfl⟩]
      · simp only [h1, ↓reduceIte]
        by_cases hwx : w = emb ⟨k, hlt⟩
        · subst hwx
          have hex1 : ∃ a : Fin (M * M), a.val < k + 1 ∧ emb a = emb ⟨k, hlt⟩ := ⟨⟨k, hlt⟩, Nat.lt_succ_self k, rfl⟩
          simp only [hex1, ↓reduceIte]
        · have hno1 : ¬ ∃ a : Fin (M * M), a.val < k + 1 ∧ emb a = w := fun ⟨a, ha, heq⟩ => by
            by_cases hak : a.val = k
            · exact hwx (heq.symm.trans (congrArg emb (Fin.ext hak)))
            · exact h1 ⟨a, by omega, heq⟩
          simp [hwx, hno1]
    · simp only [hk0, hbb, ↓reduceIte]
      have hemp : [] ∈ H.filterMap (fun c => restrictClause c (PartialAssign.single (emb ⟨k, hlt⟩) b')) :=
        List.mem_filterMap.2 ⟨[(emb ⟨k, hlt⟩, b)], hunit_k (by omega), by
          unfold restrictClause; cases b <;> cases b' <;> simp [litSatBy, PartialAssign.single] at hbb ⊢⟩
      unfold conditionCNF simplifyCNF; simp [hemp]

/- Canonical Phase-1 prefix assignment matching `piPos` up to `t ≤ n + 2 * n^2`. -/
private def phase1Assign {n : Nat} (hn : 0 < n) (t : Nat)
    (xAnyTrue zAnyFalse curX curY : Bool) : PartialAssign (staticVars n) := fun w =>
  if (piPos hn w).val < t then
    let iCur := t / (2 * n + 1)
    if w.val < n then
      if w.val = iCur then some curX else some xAnyTrue
    else if w.val < n + n * n then
      if (piPos hn w).val + 1 = t then some curY else some true
    else some (!zAnyFalse)
  else none

/- Evaluation helpers for `phase1Assign` on `X`, `Y`, `Z` variables. -/
private theorem phase1Assign_x {n : Nat} (hn : 0 < n) (t : Nat) (xT zF cX cY : Bool) (i : Fin n)
    (hlt : (piPos hn (sXVar n i)).val < t) :
    phase1Assign hn t xT zF cX cY (sXVar n i) =
      if i.val = t / (2 * n + 1) then some cX else some xT := by
  unfold phase1Assign; simp only [hlt, ↓reduceIte]
  have h1 : (sXVar n i).val < n := i.isLt
  simp only [h1, ↓reduceIte]; rfl

/- Evaluation helper for `phase1Assign` on `Y` variables. -/
private theorem phase1Assign_y {n : Nat} (hn : 0 < n) (t : Nat) (xT zF cX cY : Bool) (k : Fin (n * n))
    (hlt : (piPos hn (sYVar n k)).val < t) :
    phase1Assign hn t xT zF cX cY (sYVar n k) =
      if (piPos hn (sYVar n k)).val + 1 = t then some cY else some true := by
  unfold phase1Assign; simp only [hlt, ↓reduceIte]
  have h1 : ¬ (sYVar n k).val < n := by simp [sYVar]
  have h2 : (sYVar n k).val < n + n * n := by simp [sYVar]
  simp only [h1, h2, ↓reduceIte]

/- Evaluation helper for `phase1Assign` on `Z` variables. -/
private theorem phase1Assign_z {n : Nat} (hn : 0 < n) (t : Nat) (xT zF cX cY : Bool) (k : Fin (n * n))
    (hlt : (piPos hn (sZVar n k)).val < t) :
    phase1Assign hn t xT zF cX cY (sZVar n k) = some (!zF) := by
  unfold phase1Assign; simp only [hlt, ↓reduceIte]
  have h1 : ¬ (sZVar n k).val < n := by simp [sZVar]; omega
  have h2 : ¬ (sZVar n k).val < n + n * n := by simp [sZVar]
  simp only [h1, h2, ↓reduceIte]

/- Single `rnSmallCNF` block `i` (star centered at `x_i`). -/
private def rnBlockCNF (n : Nat) (i : Fin n) : CNF (staticVars n) :=
  (List.finRange n).map fun j =>
    [(sXVar n i, false), (sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]

/- Conditioned `rnBlockCNF n i | x_i = true` (`n` disjoint 2-clauses `[y_{i,j}, z_{i,j}]`). -/
private def rnBlockTrueCNF (n : Nat) (i : Fin n) : CNF (staticVars n) :=
  (List.finRange n).map fun j =>
    [(sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]

/- Exact Phase-1 prefix canonicalization: for any `t ≤ n + 2 * n^2` and any `α` whose domain is
`{w | (piPos hn w).val < t}`, if `[] ∉ conditionCNF (hardStaticCNF n) α` then it equals
`conditionCNF (hardStaticCNF n) (phase1Assign ...)` list-identically. -/
private theorem phase1_canonical {n : Nat} (hn : 2 ≤ n) {t : Nat} (ht : t ≤ n + 2 * (n * n))
    {α : PartialAssign (staticVars n)}
    (hdom : ∀ w : Fin (staticVars n), (α w).isSome ↔ (piPos (by omega : 0 < n) w).val < t)
    (hno : [] ∉ conditionCNF (hardStaticCNF n) α) :
    ∃ xT zF cX cY : Bool,
      conditionCNF (hardStaticCNF n) α =
        conditionCNF (hardStaticCNF n) (phase1Assign (by omega : 0 < n) t xT zF cX cY) := by
  classical
  have hn1 : 0 < n := by omega
  have hblk := piPos_blocks hn1
  let iCur := t / (2 * n + 1)
  let xT : Bool := decide (∃ i : Fin n, i.val < iCur ∧ α (sXVar n i) = some true)
  let zF : Bool := decide (∃ k : Fin (n * n), (piPos hn1 (sZVar n k)).val < t ∧ α (sZVar n k) = some false)
  let cX : Bool := if h : iCur < n then decide (α (sXVar n ⟨iCur, h⟩) = some true) else false
  let cY : Bool := decide (∃ k : Fin (n * n), (piPos hn1 (sYVar n k)).val + 1 = t ∧ α (sYVar n k) = some true)
  let β := phase1Assign hn1 t xT zF cX cY
  have hdom_eq : ∀ w, (α w).isNone = (β w).isNone := fun w => by
    have h1 := hdom w; unfold β phase1Assign
    by_cases hlt : (piPos hn1 w).val < t
    · simp only [hlt, ↓reduceIte]; have hs := h1.2 hlt
      cases hα : α w with | none => simp [hα] at hs | some _ => split_ifs <;> rfl
    · simp only [hlt, ↓reduceIte, Option.isNone_none]
      cases hα : α w with | none => rfl | some _ => exfalso; exact hlt (h1.1 (by simp [hα]))
  have hno_emp : [] ∉ (hardStaticCNF n).filterMap (fun c => restrictClause c α) := fun h => by
    unfold conditionCNF simplifyCNF at hno; simp only [h, ↓reduceIte] at hno; exact hno (List.mem_singleton.2 rfl)
  have hlt_pi : ∀ w, (piPos hn1 w).val < t → ∃ b, α w = some b := fun w hw => by
    have hs := (hdom w).2 hw; cases h : α w with | none => simp [h] at hs | some b => exact ⟨b, rfl⟩
  have hge_pi : ∀ w, t ≤ (piPos hn1 w).val → α w = none := fun w hw => by
    cases h : α w with | none => rfl | some _ => exfalso; have := (hdom w).1 (by simp [h]); omega
  have hβ_x : ∀ (i : Fin n), (piPos hn1 (sXVar n i)).val < t →
      β (sXVar n i) = if i.val = iCur then some cX else some xT := fun i hlt =>
    phase1Assign_x hn1 t xT zF cX cY i hlt
  have hxPos_sat : (xPosClause n).any (litSatBy α) = (xPosClause n).any (litSatBy β) := by
    apply Bool.eq_iff_iff.2; simp only [xPosClause, List.any_map, List.any_eq_true,
      List.mem_finRange, true_and, Function.comp_apply, litSatBy]
    constructor
    · rintro ⟨i, hi⟩; cases hα : α (sXVar n i) with
      | none => simp [hα] at hi
      | some bv =>
        simp only [hα, beq_iff_eq] at hi; subst hi
        have hlt : (piPos hn1 (sXVar n i)).val < t := (hdom _).1 (by simp [hα])
        have hle : i.val ≤ iCur := by
          rw [hblk.1 i] at hlt; have h1 := Nat.div_add_mod t (2 * n + 1)
          have h2 := Nat.mod_lt t (by omega : 0 < 2 * n + 1); dsimp only [iCur]; nlinarith
        refine ⟨i, ?_⟩; rw [hβ_x i hlt]
        by_cases heq : i.val = iCur
        · have hlt_i : iCur < n := by have := i.isLt; omega
          have hcX : cX = true := by
            dsimp only [cX]; simp only [hlt_i, ↓reduceDIte, decide_eq_true_eq]
            have : (⟨iCur, hlt_i⟩ : Fin n) = i := Fin.ext heq.symm; rw [this]; exact hα
          simp [heq, hcX]
        · have hxT : xT = true := decide_eq_true ⟨i, by omega, hα⟩
          simp [heq, hxT]
    · rintro ⟨i, hi⟩
      by_cases hlt : (piPos hn1 (sXVar n i)).val < t
      · rw [hβ_x i hlt] at hi; split_ifs at hi with heq
        · simp only [beq_iff_eq] at hi; dsimp only [cX] at hi
          have hlt_i : iCur < n := by have := i.isLt; omega
          simp only [hlt_i, ↓reduceDIte, decide_eq_true_eq] at hi
          exact ⟨⟨iCur, hlt_i⟩, by simp [hi]⟩
        · simp only [beq_iff_eq] at hi; rcases of_decide_eq_true hi with ⟨j, _, hj⟩
          exact ⟨j, by simp [hj]⟩
      · have hβ0 : β (sXVar n i) = none := by unfold β phase1Assign; simp [hlt]
        simp [hβ0] at hi
  have hrc_eq : ∀ c ∈ hardStaticCNF n, restrictClause c α = restrictClause c β := fun c hc => by
    have hfilt_eq : c.filter (fun l => (α l.1).isNone) = c.filter (fun l => (β l.1).isNone) := by
      congr 1; funext l; exact hdom_eq l.1
    rcases List.mem_append.1 hc with hL | hR
    · have hUV_none : ∀ u ∈ sUVars n ∪ sVVars n, α u = none ∧ β u = none := fun u hu => by
        have hge : t ≤ (piPos hn1 u).val := (Finset.mem_union.1 hu).elim
          (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; rw [hblk.2.2.2.1 a]; omega)
          (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; rw [hblk.2.2.2.2 a]; omega)
        exact ⟨hge_pi u hge, by unfold β phase1Assign; simp [show ¬ (piPos hn1 u).val < t by omega]⟩
      have hsat_eq : c.any (litSatBy α) = c.any (litSatBy β) := by
        have hgeq : ∀ {emb : Fin (n * n * (n * n)) → Fin (staticVars n)},
            (∀ a, emb a ∈ sUVars n ∪ sVVars n) → c ∈ gridEqCNF (n * n) emb (xPosClause n) →
            c.any (litSatBy α) = c.any (litSatBy β) := fun hemb hG => by
          unfold gridEqCNF at hG; simp only [List.mem_flatMap, List.mem_finRange, true_and] at hG
          rcases hG with ⟨a, b, hab⟩; split_ifs at hab
          · rcases List.mem_cons.1 hab with rfl | h1
            · simp only [List.cons_append, List.nil_append, List.any_cons, litSatBy,
                (hUV_none _ (hemb a)).1, (hUV_none _ (hemb a)).2,
                (hUV_none _ (hemb b)).1, (hUV_none _ (hemb b)).2, Bool.false_or, hxPos_sat]
            · rcases List.mem_cons.1 h1 with rfl | h2
              · simp only [List.cons_append, List.nil_append, List.any_cons, litSatBy,
                  (hUV_none _ (hemb a)).1, (hUV_none _ (hemb a)).2,
                  (hUV_none _ (hemb b)).1, (hUV_none _ (hemb b)).2, Bool.false_or, hxPos_sat]
              · cases h2
          · cases hab
        rcases List.mem_append.1 hL with hU | hV
        · exact hgeq (fun a => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hU
        · exact hgeq (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hV
      unfold restrictClause; rw [hsat_eq, hfilt_eq]
    · rcases List.mem_append.1 hR with hsm | hbig
      · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hsm
        rcases hsm with ⟨i, j, rfl⟩
        have hpx := hblk.1 i; have hpy := hblk.2.1 i j; have hpz := hblk.2.2.1 i j
        by_cases hzt : (piPos hn1 (sZVar n (gridVert n n i j))).val < t
        · have hsat_α : ([(sXVar n i, false), (sYVar n (gridVert n n i j), true),
              (sZVar n (gridVert n n i j), true)] : Clause (staticVars n)).any (litSatBy α) = true := by
            by_contra hns; have hf := Bool.eq_false_iff.2 hns
            have hnil : restrictClause [(sXVar n i, false), (sYVar n (gridVert n n i j), true),
                (sZVar n (gridVert n n i j), true)] α = some [] := by
              unfold restrictClause; rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
              rcases hlt_pi (sXVar n i) (by omega) with ⟨bx, hbx⟩
              rcases hlt_pi (sYVar n (gridVert n n i j)) (by omega) with ⟨by', hby⟩
              rcases hlt_pi (sZVar n (gridVert n n i j)) hzt with ⟨bz, hbz⟩
              simp [hbx, hby, hbz]
            exact hno_emp (List.mem_filterMap.2 ⟨_, hc, hnil⟩)
          have hβy : β (sYVar n (gridVert n n i j)) = some true := by
            dsimp only [β]; rw [phase1Assign_y hn1 t xT zF cX cY _ (by omega)]
            simp [show ¬ (piPos hn1 (sYVar n (gridVert n n i j))).val + 1 = t by omega]
          have hsat_β : ([(sXVar n i, false), (sYVar n (gridVert n n i j), true),
              (sZVar n (gridVert n n i j), true)] : Clause (staticVars n)).any (litSatBy β) = true :=
            List.any_eq_true.2 ⟨(sYVar n (gridVert n n i j), true), by simp, by simp [litSatBy, hβy]⟩
          unfold restrictClause; rw [hsat_α, hsat_β]; rfl
        · have hαz : α (sZVar n (gridVert n n i j)) = none := hge_pi _ (by omega)
          have hβz : β (sZVar n (gridVert n n i j)) = none := by unfold β phase1Assign; simp [hzt]
          have hxy_eq : α (sXVar n i) = β (sXVar n i) ∧
              α (sYVar n (gridVert n n i j)) = β (sYVar n (gridVert n n i j)) := by
            constructor
            · by_cases hxt : (piPos hn1 (sXVar n i)).val < t
              · have hi_eq : i.val = iCur := by
                  have hj := j.isLt
                  exact (div_eq_of_block (by omega : 0 < 2 * n + 1) (by omega) (by nlinarith)).symm
                rw [hβ_x i hxt]; simp only [hi_eq, ↓reduceIte]
                rcases hlt_pi (sXVar n i) hxt with ⟨bx, hbx⟩
                have hcX_eq : cX = bx := by
                  dsimp only [cX]; have hlt_i : iCur < n := by have := i.isLt; omega
                  simp only [hlt_i, ↓reduceDIte]; have : (⟨iCur, hlt_i⟩ : Fin n) = i := Fin.ext hi_eq.symm
                  rw [this, hbx]; cases bx <;> rfl
                rw [hbx, hcX_eq]
              · rw [hge_pi _ (by omega)]; unfold β phase1Assign; simp [hxt]
            · by_cases hyt : (piPos hn1 (sYVar n (gridVert n n i j))).val < t
              · have hy1 : (piPos hn1 (sYVar n (gridVert n n i j))).val + 1 = t := by omega
                have hβy : β (sYVar n (gridVert n n i j)) = some cY := by
                  dsimp only [β]; rw [phase1Assign_y hn1 t xT zF cX cY _ hyt]; simp [hy1]
                rw [hβy]; rcases hlt_pi (sYVar n (gridVert n n i j)) hyt with ⟨by', hby⟩
                have hcY_eq : cY = by' := by
                  dsimp only [cY]; cases by' with
                  | true => exact decide_eq_true ⟨gridVert n n i j, hy1, hby⟩
                  | false =>
                    rw [decide_eq_false_iff_not]; rintro ⟨k', hk', hαk'⟩
                    have hkeq : k' = gridVert n n i j := sYVar_inj n (piPos_injective hn1 (Fin.ext (by omega)))
                    rw [hkeq, hby] at hαk'; cases hαk'
                rw [hby, hcY_eq]
              · rw [hge_pi _ (by omega)]; unfold β phase1Assign; simp [hyt]
          unfold restrictClause; simp [litSatBy, hxy_eq.1, hxy_eq.2, hαz, hβz, hfilt_eq]
      · rw [List.mem_singleton] at hbig; subst hbig
        have hsat_eq : (bigZClause n).any (litSatBy α) = (bigZClause n).any (litSatBy β) := by
          apply Bool.eq_iff_iff.2; simp only [bigZClause, List.any_map, List.any_eq_true,
            List.mem_finRange, true_and, Function.comp_apply, litSatBy]
          constructor
          · rintro ⟨k, hk⟩; cases hα : α (sZVar n k) with
            | none => simp [hα] at hk
            | some bz =>
              simp only [hα, beq_iff_eq] at hk; subst hk
              have hlt : (piPos hn1 (sZVar n k)).val < t := (hdom _).1 (by simp [hα])
              refine ⟨k, ?_⟩
              have hβz : β (sZVar n k) = some (!zF) := by
                unfold β phase1Assign
                have h1 : ¬ (sZVar n k).val < n := by simp [sZVar]; omega
                have h2 : ¬ (sZVar n k).val < n + n * n := by simp [sZVar]
                simp [hlt, h1, h2]
              simp [hβz, show zF = true from decide_eq_true ⟨k, hlt, hα⟩]
          · rintro ⟨k, hk⟩; unfold β phase1Assign at hk
            by_cases hlt : (piPos hn1 (sZVar n k)).val < t
            · have h1 : ¬ (sZVar n k).val < n := by simp [sZVar]; omega
              have h2 : ¬ (sZVar n k).val < n + n * n := by simp [sZVar]
              simp only [hlt, h1, h2, ↓reduceIte, beq_iff_eq, Bool.not_eq_false'] at hk
              rcases of_decide_eq_true hk with ⟨k', _, hk'⟩; exact ⟨k', by simp [hk']⟩
            · simp [hlt] at hk
        unfold restrictClause; rw [hsat_eq, hfilt_eq]
  exact ⟨xT, zF, cX, cY, by unfold conditionCNF; congr 1; exact List.filterMap_congr hrc_eq⟩

/- Predicate: `L_n` remains unsatisfied under `phase1Assign hn1 t xT zF cX cY`. -/
private def phase1LnAlive (n t : Nat) (xT cX : Bool) : Bool :=
  !(xT && decide (0 < t / (2 * n + 1))) &&
  !(cX && decide (0 < t % (2 * n + 1) ∧ t / (2 * n + 1) < n))

/- Predicate: `bigZClause` remains unsatisfied under `phase1Assign hn1 t xT zF cX cY`. -/
private def phase1ZSurv (t : Nat) (zF : Bool) : Bool :=
  !(zF && decide (2 < t))

/- Helper: exact structural decomposition of `(hardStaticCNF n).filterMap (restrictClause · (phase1Assign ...))`. -/
private theorem phase1_filterMap_spec {n : Nat} (hn : 2 ≤ n) {t : Nat} (ht : t ≤ n + 2 * (n * n))
    (xT zF cX cY : Bool) :
    let hn1 : 0 < n := by omega
    let α := phase1Assign hn1 t xT zF cX cY
    (lnCNF n).filterMap (fun c => restrictClause c α) =
      (if phase1LnAlive n t xT cX = true then
        let xTail := (xPosClause n).filter (fun l => t ≤ (piPos hn1 l.1).val)
        gridEqCNF (n * n) (sUVar n) xTail ++ gridEqCNF (n * n) (sVVar n) xTail
       else []) ∧
    [bigZClause n].filterMap (fun c => restrictClause c α) =
      (if phase1ZSurv t zF = true then [(bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val] else []) ∧
    (∀ i j : Fin n,
      restrictClause [(sXVar n i, false), (sYVar n (gridVert n n i j), true),
        (sZVar n (gridVert n n i j), true)] α =
      if (piPos hn1 (sZVar n (gridVert n n i j))).val < t then none
      else if t ≤ (piPos hn1 (sXVar n i)).val then
        some [(sXVar n i, false), (sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]
      else if cX = false then none
      else if (piPos hn1 (sYVar n (gridVert n n i j))).val < t then
        if cY = true then none else some [(sZVar n (gridVert n n i j), true)]
      else some [(sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]) := by
  intro hn1 α
  have hblk := piPos_blocks hn1
  let P1 := n + 2 * (n * n); let iCur := t / (2 * n + 1); let rCur := t % (2 * n + 1)
  refine ⟨?_, ?_, ?_⟩
  · have hgeq_fm : ∀ (emb : Fin (n * n * (n * n)) → Fin (staticVars n)),
        (∀ a, P1 ≤ (piPos hn1 (emb a)).val) →
        (gridEqCNF (n * n) emb (xPosClause n)).filterMap (fun c => restrictClause c α) =
          if phase1LnAlive n t xT cX = true then
            gridEqCNF (n * n) emb ((xPosClause n).filter fun l => t ≤ (piPos hn1 l.1).val)
          else [] := fun emb hemb => by
      have hα_emb : ∀ a, α (emb a) = none := fun a => by
        unfold α phase1Assign; simp [show ¬ (piPos hn1 (emb a)).val < t by have := hemb a; omega]
      have hx_sat : (xPosClause n).any (litSatBy α) = !(phase1LnAlive n t xT cX) := by
        apply Bool.eq_iff_iff.2
        have hrhs : ((!phase1LnAlive n t xT cX) = true) ↔
            (xT = true ∧ 0 < iCur) ∨ (cX = true ∧ 0 < rCur ∧ iCur < n) := by
          unfold phase1LnAlive; dsimp only [iCur, rCur]
          cases xT <;> cases cX <;> simp [Nat.pos_iff_ne_zero]
        rw [hrhs]; simp only [xPosClause, List.any_map, List.any_eq_true, List.mem_finRange, true_and,
          Function.comp_apply, litSatBy]
        constructor
        · rintro ⟨i, hi⟩
          by_cases hlt : (piPos hn1 (sXVar n i)).val < t
          · dsimp only [α] at hi; rw [phase1Assign_x hn1 t xT zF cX cY i hlt] at hi
            have hle : i.val ≤ iCur := by
              rw [hblk.1 i] at hlt; have h1 := Nat.div_add_mod t (2 * n + 1)
              have h2 := Nat.mod_lt t (by omega : 0 < 2 * n + 1); dsimp only [iCur]; nlinarith
            split_ifs at hi with heq
            · right; simp only [beq_true] at hi
              have hr : 0 < rCur := by
                rw [hblk.1 i, heq] at hlt
                have h1 : (t / (2 * n + 1)) * (2 * n + 1) + t % (2 * n + 1) = t := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod t (2 * n + 1)
                dsimp only [iCur, rCur] at *; omega
              exact ⟨hi, hr, by have := i.isLt; omega⟩
            · left; simp only [beq_true] at hi; exact ⟨hi, by omega⟩
          · have h0 : α (sXVar n i) = none := by unfold α phase1Assign; simp [hlt]
            simp [h0] at hi
        · rintro (⟨hxT, hi0⟩ | ⟨hcX, hr0, hlt⟩)
          · refine ⟨⟨0, hn1⟩, ?_⟩
            have hlt0 : (piPos hn1 (sXVar n ⟨0, hn1⟩)).val < t := by
              rw [hblk.1]; simp
              have h1 : (t / (2 * n + 1)) * (2 * n + 1) + t % (2 * n + 1) = t := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod t (2 * n + 1)
              have h2 : 1 * (2 * n + 1) ≤ (t / (2 * n + 1)) * (2 * n + 1) :=
                Nat.mul_le_mul_right (2 * n + 1) hi0
              omega
            dsimp only [α]; rw [phase1Assign_x hn1 t xT zF cX cY _ hlt0]
            simp [show (0 : Nat) ≠ t / (2 * n + 1) by dsimp only [iCur] at hi0; omega, hxT]
          · refine ⟨⟨iCur, hlt⟩, ?_⟩
            have hltc : (piPos hn1 (sXVar n ⟨iCur, hlt⟩)).val < t := by
              rw [hblk.1]
              have h1 : (t / (2 * n + 1)) * (2 * n + 1) + t % (2 * n + 1) = t := by
                rw [Nat.mul_comm]; exact Nat.div_add_mod t (2 * n + 1)
              dsimp only [iCur, rCur] at *; omega
            dsimp only [α]; rw [phase1Assign_x hn1 t xT zF cX cY _ hltc]; simp [iCur, hcX]
      have hpair_rc : ∀ (a b : Fin (n * n * (n * n))) (p1 p2 : Bool),
          restrictClause ([(emb a, p1), (emb b, p2)] ++ xPosClause n) α =
            if phase1LnAlive n t xT cX = true then
              some ([(emb a, p1), (emb b, p2)] ++ (xPosClause n).filter fun l => t ≤ (piPos hn1 l.1).val)
            else none := fun a b p1 p2 => by
        unfold restrictClause
        simp only [List.cons_append, List.nil_append, List.any_cons, litSatBy, hα_emb a, hα_emb b,
          Bool.false_or, hx_sat]
        cases hln : phase1LnAlive n t xT cX with
        | false => simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
            hα_emb a, hα_emb b, Option.isNone_none, Option.some.injEq, List.cons.injEq, true_and]
          congr 1; funext l; unfold α phase1Assign
          by_cases hlt : (piPos hn1 l.1).val < t
          · simp only [hlt, ↓reduceIte, show ¬ t ≤ (piPos hn1 l.1).val by omega, decide_false]; split_ifs <;> rfl
          · simp [hlt, show t ≤ (piPos hn1 l.1).val by omega]
      unfold gridEqCNF; rw [List.filterMap_flatMap]
      cases hln : phase1LnAlive n t xT cX with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_eq_nil_iff]
        intro a _; rw [List.filterMap_flatMap]; simp only [List.flatMap_eq_nil_iff]
        intro b _; split_ifs
        · rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_nil, hpair_rc, hpair_rc, hln]; rfl
        · rfl
      | true =>
        simp only [↓reduceIte]; congr 1; funext a; rw [List.filterMap_flatMap]; congr 1; funext b
        split_ifs
        · rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_nil, hpair_rc, hpair_rc, hln]; rfl
        · rfl
    rw [lnCNF, List.filterMap_append, hgeq_fm (sUVar n) (fun a => by rw [hblk.2.2.2.1 a]; dsimp only [P1]; omega),
      hgeq_fm (sVVar n) (fun a => by rw [hblk.2.2.2.2 a]; dsimp only [P1]; omega)]
    cases phase1LnAlive n t xT cX <;> rfl
  · have hsat : (bigZClause n).any (litSatBy α) = !(phase1ZSurv t zF) := by
      apply Bool.eq_iff_iff.2; simp only [bigZClause, List.any_map, List.any_eq_true,
        List.mem_finRange, true_and, Function.comp_apply, litSatBy, phase1ZSurv, Bool.not_not,
        Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨k, hk⟩
        by_cases hlt : (piPos hn1 (sZVar n k)).val < t
        · dsimp only [α] at hk; rw [phase1Assign_z hn1 t xT zF cX cY k hlt] at hk
          simp only [beq_iff_eq, Bool.not_eq_false'] at hk
          have hge2 : 2 ≤ (piPos hn1 (sZVar n k)).val := by
            rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.2.1]; omega
          exact ⟨hk, by omega⟩
        · have h0 : α (sZVar n k) = none := by unfold α phase1Assign; simp [hlt]
          simp [h0] at hk
      · rintro ⟨rfl, ht2⟩; refine ⟨gridVert n n ⟨0, hn1⟩ ⟨0, hn1⟩, ?_⟩
        have hlt : (piPos hn1 (sZVar n (gridVert n n ⟨0, hn1⟩ ⟨0, hn1⟩))).val < t := by
          rw [hblk.2.2.1]; simp; omega
        dsimp only [α]; rw [phase1Assign_z hn1 t xT true cX cY _ hlt]; rfl
    have hfilt : (bigZClause n).filter (fun l => (α l.1).isNone) =
        (bigZClause n).filter (fun l => t ≤ (piPos hn1 l.1).val) := by
      congr 1; funext l; unfold α phase1Assign
      by_cases hlt : (piPos hn1 l.1).val < t
      · simp only [hlt, ↓reduceIte, show ¬ t ≤ (piPos hn1 l.1).val by omega, decide_false]; split_ifs <;> rfl
      · simp [hlt, show t ≤ (piPos hn1 l.1).val by omega]
    simp only [List.filterMap_cons, List.filterMap_nil, restrictClause, hsat, hfilt]
    cases phase1ZSurv t zF <;> simp
  · intro i j
    have hpx := hblk.1 i; have hpy := hblk.2.1 i j; have hpz := hblk.2.2.1 i j
    split_ifs with hzt hxt hcx hyt hcy
    · have hβy : α (sYVar n (gridVert n n i j)) = some true := by
        dsimp only [α]; rw [phase1Assign_y hn1 t xT zF cX cY _ (by omega)]
        simp [show ¬ (piPos hn1 (sYVar n (gridVert n n i j))).val + 1 = t by omega]
      unfold restrictClause; simp [litSatBy, hβy]
    · have hx0 : α (sXVar n i) = none := by
        unfold α phase1Assign; simp [show ¬ (piPos hn1 (sXVar n i)).val < t by omega]
      have hy0 : α (sYVar n (gridVert n n i j)) = none := by
        unfold α phase1Assign; simp [show ¬ (piPos hn1 (sYVar n (gridVert n n i j))).val < t by omega]
      have hz0 : α (sZVar n (gridVert n n i j)) = none := by unfold α phase1Assign; simp [hzt]
      unfold restrictClause; simp [litSatBy, hx0, hy0, hz0]
    · have hi_eq : i.val = t / (2 * n + 1) := by
        have hj := j.isLt; exact (div_eq_of_block (by omega : 0 < 2 * n + 1) (by omega) (by nlinarith)).symm
      have hβx : α (sXVar n i) = some false := by
        dsimp only [α]; rw [phase1Assign_x hn1 t xT zF cX cY i (by omega)]; simp [hi_eq, hcx]
      unfold restrictClause; simp [litSatBy, hβx]
    · have hβy : α (sYVar n (gridVert n n i j)) = some true := by
        dsimp only [α]; rw [phase1Assign_y hn1 t xT zF cX cY _ hyt]
        simp [show (piPos hn1 (sYVar n (gridVert n n i j))).val + 1 = t by omega, hcy]
      unfold restrictClause; simp [litSatBy, hβy]
    · have hi_eq : i.val = t / (2 * n + 1) := by
        have hj := j.isLt; exact (div_eq_of_block (by omega : 0 < 2 * n + 1) (by omega) (by nlinarith)).symm
      have hcxt : cX = true := Bool.eq_true_of_not_eq_false hcx
      have hcyf : cY = false := Bool.eq_false_iff.2 hcy
      have hβx : α (sXVar n i) = some true := by
        dsimp only [α]; rw [phase1Assign_x hn1 t xT zF cX cY i (by omega)]; simp [hi_eq, hcxt]
      have hβy : α (sYVar n (gridVert n n i j)) = some false := by
        dsimp only [α]; rw [phase1Assign_y hn1 t xT zF cX cY _ hyt]
        simp [show (piPos hn1 (sYVar n (gridVert n n i j))).val + 1 = t by omega, hcyf]
      have hβz : α (sZVar n (gridVert n n i j)) = none := by unfold α phase1Assign; simp [hzt]
      unfold restrictClause; simp [litSatBy, hβx, hβy, hβz]
    · have hi_eq : i.val = t / (2 * n + 1) := by
        have hj := j.isLt; exact (div_eq_of_block (by omega : 0 < 2 * n + 1) (by omega) (by nlinarith)).symm
      have hcxt : cX = true := Bool.eq_true_of_not_eq_false hcx
      have hβx : α (sXVar n i) = some true := by
        dsimp only [α]; rw [phase1Assign_x hn1 t xT zF cX cY i (by omega)]; simp [hi_eq, hcxt]
      have hβy : α (sYVar n (gridVert n n i j)) = none := by unfold α phase1Assign; simp [hyt]
      have hβz : α (sZVar n (gridVert n n i j)) = none := by unfold α phase1Assign; simp [hzt]
      unfold restrictClause; simp [litSatBy, hβx, hβy, hβz]

/- Helper: `rnSmallCNF n` has no duplicate clauses. -/
private theorem rnSmallCNF_nodup {n : Nat} (hn : 0 < n) : (rnSmallCNF n).Nodup := by
  have hnod : ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).Nodup := by
    rw [List.nodup_flatMap]; refine ⟨fun i _ => (List.nodup_finRange n).map fun _ _ h => by cases h; rfl,
      (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hne p hp1 hp2 => by
        rcases List.mem_map.1 hp1 with ⟨_, _, rfl⟩; rcases List.mem_map.1 hp2 with ⟨_, _, h⟩; cases h; exact hne rfl⟩
  have hmap : rnSmallCNF n = ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)).map
      fun p => [(sXVar n p.1, false), (sYVar n (gridVert n n p.1 p.2), true),
        (sZVar n (gridVert n n p.1 p.2), true)] := by
    unfold rnSmallCNF; rw [List.map_flatMap]; congr 1; funext i; rw [List.map_map]; rfl
  rw [hmap]; exact hnod.map fun ⟨i1, j1⟩ ⟨i2, j2⟩ h => by
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at h
    exact Prod.ext (sXVar_inj n h.1) (by simpa [gridCol_gridVert hn] using congrArg (gridCol hn) (sYVar_inj n h.2.1))

/- Helper: if a `Nodup` list `L` has at most one element passing `restrictClause` + `D`,
then `(L.filterMap (restrictClause · α)).filter (hits D) = [cTarget]`. -/
private theorem filterMap_filter_singleton {N : Nat} (L : List (Clause N)) (hnd : L.Nodup)
    (α : PartialAssign N) (D : Finset (Fin N)) (cOrig cTarget : Clause N)
    (hmem : cOrig ∈ L) (hrc : restrictClause cOrig α = some cTarget)
    (hhit : ∃ v ∈ varsClause cTarget, v ∈ D)
    (huniq : ∀ c ∈ L, ∀ c', restrictClause c α = some c' → (∃ v ∈ varsClause c', v ∈ D) → c = cOrig) :
    ((L.filterMap (fun c => restrictClause c α)).filter
      fun c => decide (∃ v ∈ varsClause c, v ∈ D)) = [cTarget] := by
  have hlen : ∀ K : List (Clause N), K.Nodup →
      (∀ c ∈ K, ∀ c', restrictClause c α = some c' → (∃ v ∈ varsClause c', v ∈ D) → c = cOrig) →
      ((K.filterMap (fun c => restrictClause c α)).filter
        fun c => decide (∃ v ∈ varsClause c, v ∈ D)).length ≤ 1 := by
    intro K hK hu; induction K with
    | nil => simp
    | cons a tl ih =>
      rcases List.nodup_cons.1 hK with ⟨hnot, hnd'⟩; simp only [List.filterMap_cons]
      cases h : restrictClause a α with
      | none => exact ih hnd' fun c hc => hu c (List.mem_cons_of_mem _ hc)
      | some c' =>
        simp only [List.filter_cons]; split_ifs with hdec
        · have ha_eq := hu a (List.mem_cons_self ..) c' h (of_decide_eq_true hdec)
          have hnil : ((tl.filterMap (fun c => restrictClause c α)).filter
              fun c => decide (∃ v ∈ varsClause c, v ∈ D)) = [] := by
            apply List.filter_eq_nil_iff.2; intro c2 hc2; rcases List.mem_filterMap.1 hc2 with ⟨a2, ha2, hrc2⟩
            rw [decide_eq_true_eq]; intro hex
            exact hnot ((hu a2 (List.mem_cons_of_mem _ ha2) c2 hrc2 hex).trans ha_eq.symm ▸ ha2)
          rw [hnil]; simp
        · exact ih hnd' fun c hc => hu c (List.mem_cons_of_mem _ hc)
  have hle := hlen L hnd huniq
  have hmem_f : ∀ c, c ∈ ((L.filterMap (fun c => restrictClause c α)).filter
      fun c => decide (∃ v ∈ varsClause c, v ∈ D)) ↔ c = cTarget := fun c => by
    rw [List.mem_filter, decide_eq_true_eq, List.mem_filterMap]; constructor
    · rintro ⟨⟨a, ha, hrca⟩, hex⟩; rw [huniq a ha c hrca hex] at hrca; rw [hrc] at hrca; cases hrca; rfl
    · rintro rfl; exact ⟨⟨cOrig, hmem, hrc⟩, hhit⟩
  cases hRes : ((L.filterMap (fun c => restrictClause c α)).filter
      fun c => decide (∃ v ∈ varsClause c, v ∈ D)) with
  | nil => exfalso; have := (hmem_f cTarget).2 rfl; rw [hRes] at this; cases this
  | cons a tl =>
    have ha := (hmem_f a).1 (by rw [hRes]; simp)
    cases tl with
    | nil => exact congrArg (· :: []) ha
    | cons _ _ => rw [hRes] at hle; simp at hle

/- Helper: `phase1` component splitting closure. -/
private theorem phase1_comp_in_family {n : Nat} (hn : 2 ≤ n) {t : Nat} (ht : t ≤ n + 2 * (n * n))
    (xT zF cX cY : Bool)
    (hno : [] ∉ conditionCNF (hardStaticCNF n) (phase1Assign (by omega : 0 < n) t xT zF cX cY))
    (hnot_conn : ¬ IsConnectedIn (primalGraph (conditionCNF (hardStaticCNF n)
        (phase1Assign (by omega : 0 < n) t xT zF cX cY)))
      (varsCNF (conditionCNF (hardStaticCNF n) (phase1Assign (by omega : 0 < n) t xT zF cX cY))))
    {D : Finset (Fin (staticVars n))}
    (hDm : D ∈ connectedComps (primalGraph (conditionCNF (hardStaticCNF n)
        (phase1Assign (by omega : 0 < n) t xT zF cX cY)))
      (varsCNF (conditionCNF (hardStaticCNF n) (phase1Assign (by omega : 0 < n) t xT zF cX cY)))) :
    let hn1 : 0 < n := by omega
    let sub := cnfCompSubformula (conditionCNF (hardStaticCNF n) (phase1Assign hn1 t xT zF cX cY)) D
    sub = gridEqCNF (n * n) (sUVar n) [] ∨
    sub = gridEqCNF (n * n) (sVVar n) [] ∨
    sub = conditionCNF (hardStaticCNF n) (phase1Assign hn1 t true false false cY) ∨
    (∃ i : Fin n, sub = rnBlockCNF n i) ∨
    (∃ k : Fin (n * n), sub = [[(sYVar n k, true), (sZVar n k, true)]]) ∨
    (∃ k : Fin (n * n), sub = [[(sZVar n k, true)]]) := by
  intro hn1 sub
  let P1 := n + 2 * (n * n); let M_g := n * n; let M2 := M_g * M_g
  let α := phase1Assign hn1 t xT zF cX cY
  have hblk := piPos_blocks hn1
  have hMg2 : 2 ≤ M_g := by dsimp only [M_g]; nlinarith
  have hno_emp : [] ∉ (hardStaticCNF n).filterMap (fun c => restrictClause c α) := fun hemp => by
    change [] ∉ conditionCNF (hardStaticCNF n) α at hno
    unfold conditionCNF simplifyCNF at hno; simp only [hemp, ↓reduceIte] at hno; exact hno (List.mem_singleton.2 rfl)
  have hH_decomp : conditionCNF (hardStaticCNF n) α =
      (lnCNF n).filterMap (fun c => restrictClause c α) ++
      (rnSmallCNF n).filterMap (fun c => restrictClause c α) ++
      [bigZClause n].filterMap (fun c => restrictClause c α) := by
    unfold conditionCNF simplifyCNF; simp only [hno_emp, ↓reduceIte]
    simp only [hardStaticCNF, rnCNF, List.filterMap_append, List.append_assoc]
  have hspec := phase1_filterMap_spec hn ht xT zF cX cY
  rcases hspec with ⟨hln_eq, hbig_eq, hrc_sm⟩
  let iCur := t / (2 * n + 1); let rCur := t % (2 * n + 1)
  have hreach_cl : ∀ {c : Clause (staticVars n)} (_ : c ∈ conditionCNF (hardStaticCNF n) α)
      {a b : Fin (staticVars n)}, a ∈ varsClause c → b ∈ varsClause c →
      ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α))
        (varsCNF (conditionCNF (hardStaticCNF n) α)) a b := fun {c} hc {a b} ha hb => by
    have haU : a ∈ varsCNF _ := (mem_varsCNF _ _).2 ⟨c, hc, ha⟩
    have hbU : b ∈ varsCNF _ := (mem_varsCNF _ _).2 ⟨c, hc, hb⟩
    by_cases heq : a = b
    · subst heq; exact ReachIn.refl haU
    · exact ReachIn.step haU ((primalGraph_adj_iff _ _ _).2 ⟨heq, c, hc, hb, ha⟩) (ReachIn.refl hbU)
  by_cases hln : phase1LnAlive n t xT cX = true
  · by_cases htle : t ≤ (n - 1) * (2 * n + 1)
    · exfalso; apply hnot_conn
      let xLast := sXVar n ⟨n - 1, by omega⟩
      have hxLast_ge : t ≤ (piPos hn1 xLast).val := by rw [hblk.1]; exact htle
      have hcx_f : ∀ i : Fin n, (piPos hn1 (sXVar n i)).val < t →
          t ≤ (piPos hn1 (sZVar n (gridVert n n i ⟨n - 1, by omega⟩))).val → cX = false := fun i hxt hzt => by
        have hpx := hblk.1 i; have hpz := hblk.2.2.1 i ⟨n - 1, by omega⟩; dsimp at hpz
        have hsub : 2 + 2 * (n - 1) = 2 * n := by omega
        have hi_eq : i.val = iCur := (div_eq_of_block (by omega : 0 < 2 * n + 1) (by omega) (by nlinarith)).symm
        have hr_pos : 0 < rCur := by
          have h1 : (t / (2 * n + 1)) * (2 * n + 1) + t % (2 * n + 1) = t := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod t (2 * n + 1)
          dsimp only [iCur, rCur] at hi_eq ⊢; rw [← hi_eq] at h1; nlinarith
        have hi_lt : iCur < n := by have := i.isLt; omega
        unfold phase1LnAlive at hln; dsimp only [iCur, rCur] at hr_pos hi_lt
        cases cX with | false => rfl | true => exfalso; simp [hr_pos, hi_lt] at hln
      have htoLast : ∀ w ∈ varsCNF (conditionCNF (hardStaticCNF n) α),
          ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α))
            (varsCNF (conditionCNF (hardStaticCNF n) α)) w xLast := fun w hw => by
        rcases (mem_varsCNF _ _).1 hw with ⟨c, hc, hwc⟩
        rw [hH_decomp, List.mem_append, List.mem_append] at hc
        rcases hc with (hL | hSm) | hBig
        · rw [hln_eq] at hL; simp only [hln, ↓reduceIte] at hL
          have hxL_in : xLast ∈ varsClause c := by
            have hcl : ∀ {emb}, c ∈ gridEqCNF M_g emb ((xPosClause n).filter fun l => t ≤ (piPos hn1 l.1).val) →
                xLast ∈ varsClause c := fun hG => by
              unfold gridEqCNF at hG; simp only [List.mem_flatMap, List.mem_finRange, true_and] at hG
              rcases hG with ⟨a, b, hab⟩; split_ifs at hab
              · rcases List.mem_cons.1 hab with rfl | h1
                · exact (mem_varsClause _ _).2 ⟨true, List.mem_append_right _ (List.mem_filter.2
                    ⟨List.mem_map.2 ⟨⟨n - 1, by omega⟩, List.mem_finRange _, rfl⟩, by simp [hxLast_ge]⟩)⟩
                · rcases List.mem_cons.1 h1 with rfl | h2
                  · exact (mem_varsClause _ _).2 ⟨true, List.mem_append_right _ (List.mem_filter.2
                      ⟨List.mem_map.2 ⟨⟨n - 1, by omega⟩, List.mem_finRange _, rfl⟩, by simp [hxLast_ge]⟩)⟩
                  · cases h2
              · cases hab
            rcases List.mem_append.1 hL with hU | hV; exact hcl hU; exact hcl hV
          exact hreach_cl (by rw [hH_decomp]; exact List.mem_append_left _ (List.mem_append_left _
            (by rw [hln_eq]; simp only [hln, ↓reduceIte]; exact hL))) hwc hxL_in
        · rcases List.mem_filterMap.1 hSm with ⟨c0, hc0, hrc⟩
          simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc0
          rcases hc0 with ⟨i, j, rfl⟩; rw [hrc_sm i j] at hrc
          by_cases hzt : (piPos hn1 (sZVar n (gridVert n n i j))).val < t
          · simp only [hzt, ↓reduceIte] at hrc; cases hrc
          · simp only [hzt, ↓reduceIte] at hrc
            by_cases hxt : t ≤ (piPos hn1 (sXVar n i)).val
            · simp only [hxt, ↓reduceIte, Option.some.injEq] at hrc; subst hrc
              have h1 := hreach_cl (by rw [hH_decomp]; exact List.mem_append_left _ (List.mem_append_right _ hSm))
                hwc ((mem_varsClause _ (sXVar n i)).2 ⟨false, by simp⟩)
              let a0 : Fin M2 := ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩
              let a1 : Fin M2 := ⟨1, by have h4 : 4 ≤ M_g := by dsimp only [M_g]; nlinarith
                                        exact Nat.lt_of_lt_of_le (by omega : 1 < 4 * 4) (Nat.mul_le_mul h4 h4)⟩
              have hadj01 : (gridGraph M_g M_g).adj a0 a1 = true := by
                rw [gridGraph_adj_iff (by omega : 0 < M_g)]; left
                refine ⟨Fin.ext (by show 0 / M_g = 1 / M_g; rw [Nat.zero_div, Nat.div_eq_of_lt (by omega)]),
                  by unfold natDist; show (0 % M_g - 1 % M_g) + (1 % M_g - 0 % M_g) = 1
                     rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < M_g)]⟩
              let cU := [(sUVar n a0, false), (sUVar n a1, true)] ++
                (xPosClause n).filter fun l => t ≤ (piPos hn1 l.1).val
              have hcU : cU ∈ conditionCNF (hardStaticCNF n) α := by
                rw [hH_decomp]; apply List.mem_append_left; apply List.mem_append_left
                rw [hln_eq]; simp only [hln, ↓reduceIte]; apply List.mem_append_left
                unfold gridEqCNF; simp only [List.mem_flatMap, List.mem_finRange, true_and]
                exact ⟨a0, a1, by dsimp only [M_g] at hadj01; simp [a0, a1, hadj01, cU]⟩
              exact h1.trans (hreach_cl hcU
                ((mem_varsClause _ _).2 ⟨true, List.mem_append_right _ (List.mem_filter.2
                  ⟨List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩, by simp [hxt]⟩)⟩)
                ((mem_varsClause _ _).2 ⟨true, List.mem_append_right _ (List.mem_filter.2
                  ⟨List.mem_map.2 ⟨⟨n - 1, by omega⟩, List.mem_finRange _, rfl⟩, by simp [hxLast_ge]⟩)⟩))
            · exfalso; have hpx := hblk.1 i; have hpz := hblk.2.2.1 i j
              have hpz' := hblk.2.2.1 i ⟨n - 1, by omega⟩; dsimp at hpz'; have hj := j.isLt
              have hcx_eq : cX = false := hcx_f i (by omega) (by omega)
              simp only [hxt, hcx_eq, ↓reduceIte] at hrc; cases hrc
        · rw [hbig_eq] at hBig; split_ifs at hBig with hzs
          · rw [List.mem_singleton] at hBig; subst hBig
            let kL := gridVert n n ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
            have hzL_ge : t ≤ (piPos hn1 (sZVar n kL)).val := by
              rw [hblk.2.2.1]; have := hblk.1 ⟨n - 1, by omega⟩; dsimp at this ⊢; omega
            have h1 := hreach_cl (by rw [hH_decomp]; apply List.mem_append_right; rw [hbig_eq]; simp [hzs])
              hwc ((mem_varsClause _ _).2 ⟨false, List.mem_filter.2
                ⟨List.mem_map.2 ⟨kL, List.mem_finRange _, rfl⟩, by simp [hzL_ge]⟩⟩)
            have hcL : [(xLast, false), (sYVar n kL, true), (sZVar n kL, true)] ∈ conditionCNF (hardStaticCNF n) α := by
              rw [hH_decomp]; apply List.mem_append_left; apply List.mem_append_right
              refine List.mem_filterMap.2 ⟨[(xLast, false), (sYVar n kL, true), (sZVar n kL, true)], ?_, ?_⟩
              · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
                exact ⟨⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩, rfl⟩
              · rw [hrc_sm ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩]
                simp [show ¬ (piPos hn1 (sZVar n kL)).val < t by omega, hxLast_ge, xLast, kL]
            exact h1.trans (hreach_cl hcL ((mem_varsClause _ _).2 ⟨true, by simp⟩)
              ((mem_varsClause _ _).2 ⟨false, by simp⟩))
          · cases hBig
      intro u hu v hv; exact (htoLast u hu).trans (htoLast v hv).symm
    · -- `lnAlive = true ∧ (n - 1) * (2 * n + 1) < t`: `H = GridU ++ GridV ++ (if zSurv then [cb] else [])`!
      have hxTail_nil : (xPosClause n).filter (fun l => t ≤ (piPos hn1 l.1).val) = [] := by
        apply List.filter_eq_nil_iff.2; intro l hl; rcases List.mem_map.1 hl with ⟨i, _, rfl⟩
        simp; rw [hblk.1 i]; have := Nat.mul_le_mul_right (2 * n + 1) (Nat.le_sub_one_of_lt i.isLt); omega
      have hrnSm_nil : (rnSmallCNF n).filterMap (fun c => restrictClause c α) = [] := by
        apply List.filterMap_eq_nil_iff.2; intro c0 hc0
        simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc0
        rcases hc0 with ⟨i, j, rfl⟩; rw [hrc_sm i j]
        have hpx := hblk.1 i; have h1 := Nat.mul_le_mul_right (2 * n + 1) (Nat.le_sub_one_of_lt i.isLt)
        by_cases hzt : (piPos hn1 (sZVar n (gridVert n n i j))).val < t
        · simp only [hzt, ↓reduceIte]
        · have hnotx : ¬ t ≤ (piPos hn1 (sXVar n i)).val := by omega
          have hP1 : P1 = n * (2 * n + 1) := by dsimp only [P1]; ring
          have hltP : t < n * (2 * n + 1) := by
            have hpz := hblk.2.2.1 i j; have hj1 := j.isLt
            have : (i.val + 1) * (2 * n + 1) ≤ n * (2 * n + 1) := Nat.mul_le_mul_right (2 * n + 1) i.isLt
            nlinarith
          have hiCur_eq : iCur = n - 1 := div_eq_of_block (by omega : 0 < 2 * n + 1) (by omega) (by
            have : (n - 1 + 1) * (2 * n + 1) = n * (2 * n + 1) := by congr 1; omega
            omega)
          have hr_pos : 0 < rCur := by
            have hdiv : (t / (2 * n + 1)) * (2 * n + 1) + t % (2 * n + 1) = t := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod t (2 * n + 1)
            dsimp only [iCur, rCur] at hiCur_eq ⊢; rw [hiCur_eq] at hdiv; nlinarith
          have hi_lt : iCur < n := by omega
          have hcx_f : cX = false := by
            unfold phase1LnAlive at hln; dsimp only [iCur, rCur] at hr_pos hi_lt
            cases cX with | false => rfl | true => exfalso; simp [hr_pos, hi_lt] at hln
          simp only [hzt, hnotx, hcx_f, ↓reduceIte]
      have hH_ex : conditionCNF (hardStaticCNF n) α =
          gridEqCNF M_g (sUVar n) [] ++ gridEqCNF M_g (sVVar n) [] ++
          (if phase1ZSurv t zF = true then [(bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val] else []) := by
        rw [hH_decomp, hln_eq]; simp only [hln, ↓reduceIte, hxTail_nil, hrnSm_nil, List.append_nil]
        rw [hbig_eq]
      have hgrid_vars : ∀ (emb : Fin M2 → Fin (staticVars n)) (S0 : Finset (Fin (staticVars n))),
          (∀ a, emb a ∈ S0) → ∀ c ∈ gridEqCNF M_g emb [], ∀ w ∈ varsClause c, w ∈ S0 := fun emb S0 hS c hc w hw => by
        unfold gridEqCNF at hc; simp only [List.mem_flatMap, List.mem_finRange, true_and, List.append_nil] at hc
        rcases hc with ⟨a, b, hab⟩; split_ifs at hab
        · rcases List.mem_cons.1 hab with rfl | h1
          · rcases (mem_varsClause _ _).1 hw with ⟨_, hm⟩; simp at hm
            rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hS _
          · rcases List.mem_cons.1 h1 with rfl | h2
            · rcases (mem_varsClause _ _).1 hw with ⟨_, hm⟩; simp at hm
              rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact hS _
            · cases h2
        · cases hab
      have hU_v := hgrid_vars (sUVar n) (sUVars n) (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a))
      have hV_v := hgrid_vars (sVVar n) (sVVars n) (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a))
      have hZ_v : ∀ w ∈ varsClause ((bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val),
          w ∈ sZVars n := fun w hw => by
        rcases (mem_varsClause _ _).1 hw with ⟨_, hm⟩; rcases List.mem_map.1 (List.mem_filter.1 hm).1 with ⟨k, _, h⟩
        cases h; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hdisj_f : ∀ {c : Clause (staticVars n)} {A B : Finset (Fin (staticVars n))},
          (∀ w ∈ varsClause c, w ∈ A) → Disjoint A B → ¬ decide (∃ v ∈ varsClause c, v ∈ B) = true := fun hcA hd => by
        rw [decide_eq_true_eq]; rintro ⟨v, hvc, hvB⟩; exact Finset.disjoint_left.1 hd (hcA v hvc) hvB
      have hD_allG : ∀ (emb : Fin M2 → Fin (staticVars n)) (hinj : Function.Injective emb)
          (S0 : Finset (Fin (staticVars n))), (∀ a, emb a ∈ S0) →
          (∀ c ∈ gridEqCNF M_g emb [], c ∈ conditionCNF (hardStaticCNF n) α) →
          D ⊆ S0 → (∀ v₀ ∈ D, v₀ ∈ varsCNF (gridEqCNF M_g emb [])) →
          ∀ c ∈ gridEqCNF M_g emb [], decide (∃ v ∈ varsClause c, v ∈ D) = true := by
        intro emb hinj S0 _ hGsub _ hD_inG c hc
        have hG0 : gridEqCNF M_g emb [] = conditionCNF (gridEqCNF M_g emb []) (gridPrefAssign emb 0 false) := by
          have hpa : gridPrefAssign emb 0 false = assignOfTerm [] := by
            funext w; simp [gridPrefAssign, assignOfTerm, PartialAssign.empty]
          rw [hpa, conditionCNF_assignOfTerm_nil]; intro hmem
          unfold gridEqCNF at hmem; simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
          rcases hmem with ⟨a, b, hab⟩; split_ifs at hab <;> simp at hab
        have hGconn := (gridEqCNF_pref_props hMg2 hinj 0 (by omega) false).2.2 (by dsimp only [M2, M_g]; positivity)
        rcases mem_connectedComps_spec hDm with ⟨⟨v₀, hv₀⟩, _, _, hDcl⟩
        cases c with
        | nil =>
          exfalso; unfold gridEqCNF at hc; simp only [List.mem_flatMap, List.mem_finRange, true_and] at hc
          rcases hc with ⟨a, b, hab⟩; split_ifs at hab <;> simp at hab
        | cons l rest =>
          have hl : l.1 ∈ varsClause (l :: rest) := (mem_varsClause _ _).2 ⟨l.2, by simp⟩
          have hreach := hGconn.1 v₀ (hG0 ▸ hD_inG v₀ hv₀) l.1 (hG0 ▸ (mem_varsCNF _ _).2 ⟨_, hc, hl⟩)
          have hgo : ∀ a b, ReachIn (primalGraph (gridEqCNF M_g emb [])) (varsCNF (gridEqCNF M_g emb [])) a b →
              a ∈ D → b ∈ D := by
            intro a b hr; induction hr with
            | refl _ => exact id
            | @step a b _ _ hadj _ ih =>
              intro haD; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨hne', cl, hcl, hbc, hac⟩
              exact ih (hDcl a haD b ((mem_varsCNF _ _).2 ⟨cl, hGsub cl hcl, hbc⟩)
                ((primalGraph_adj_iff _ _ _).2 ⟨hne', cl, hGsub cl hcl, hbc, hac⟩))
          exact decide_eq_true ⟨l.1, hl, hgo v₀ l.1 (hG0 ▸ hreach) hv₀⟩
      have hD_pool : D ⊆ sUVars n ∨ D ⊆ sVVars n ∨ D ⊆ sZVars n := by
        rcases mem_connectedComps_spec hDm with ⟨⟨v₀, hv₀⟩, hDsub, hDconn, _⟩
        have hstay : ∀ P : Finset (Fin (staticVars n)), (P = sUVars n ∨ P = sVVars n ∨ P = sZVars n) →
            v₀ ∈ P → D ⊆ P := fun P hP hvP w hw => by
          have hgo : ∀ a b, ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α)) D a b → a ∈ P → b ∈ P := by
            intro a b hr; induction hr with
            | refl _ => exact id
            | @step a b _ _ hadj _ ih =>
              intro haP; apply ih; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨_, cl, hcl, hbc, hac⟩
              rw [hH_ex, List.mem_append, List.mem_append] at hcl
              rcases hcl with (hU | hV) | hZ
              · rcases hP with rfl | rfl | rfl
                · exact hU_v cl hU b hbc
                · exact False.elim (Finset.disjoint_left.1 (sUV_disj n) (hU_v cl hU a hac) haP)
                · exact False.elim (Finset.disjoint_left.1 (sUZ_disj n) (hU_v cl hU a hac) haP)
              · rcases hP with rfl | rfl | rfl
                · exact False.elim (Finset.disjoint_left.1 (sUV_disj n) haP (hV_v cl hV a hac))
                · exact hV_v cl hV b hbc
                · exact False.elim (Finset.disjoint_left.1 (sVZ_disj n) (hV_v cl hV a hac) haP)
              · split_ifs at hZ
                · rw [List.mem_singleton] at hZ; subst hZ
                  rcases hP with rfl | rfl | rfl
                  · exact False.elim (Finset.disjoint_left.1 (sUZ_disj n) haP (hZ_v a hac))
                  · exact False.elim (Finset.disjoint_left.1 (sVZ_disj n) haP (hZ_v a hac))
                  · exact hZ_v b hbc
                · cases hZ
          exact hgo v₀ w (hDconn v₀ hv₀ w hw) hvP
        rcases (mem_varsCNF _ _).1 (hDsub hv₀) with ⟨c0, hc0, hv0c⟩
        rw [hH_ex, List.mem_append, List.mem_append] at hc0
        rcases hc0 with (hU | hV) | hZ
        · exact Or.inl (hstay _ (Or.inl rfl) (hU_v c0 hU v₀ hv0c))
        · exact Or.inr (Or.inl (hstay _ (Or.inr (Or.inl rfl)) (hV_v c0 hV v₀ hv0c)))
        · split_ifs at hZ
          · rw [List.mem_singleton] at hZ; subst hZ
            exact Or.inr (Or.inr (hstay _ (Or.inr (Or.inr rfl)) (hZ_v v₀ hv0c)))
          · cases hZ
      rcases hD_pool with hDU | hDV | hDZ
      · left; dsimp only [sub]; unfold cnfCompSubformula; rw [hH_ex, List.filter_append, List.filter_append]
        have hall := hD_allG (sUVar n) (sUVar_inj n) (sUVars n) (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a))
          (fun c hc => by rw [hH_ex]; exact List.mem_append_left _ (List.mem_append_left _ hc)) hDU
          (fun v hv => by
            rcases (mem_varsCNF _ _).1 ((mem_connectedComps_spec hDm).2.1 hv) with ⟨c', hc', hv'⟩
            rw [hH_ex, List.mem_append, List.mem_append] at hc'
            rcases hc' with (hU | hV) | hZ
            · exact (mem_varsCNF _ _).2 ⟨c', hU, hv'⟩
            · exact False.elim (Finset.disjoint_left.1 (sUV_disj n) (hDU hv) (hV_v c' hV v hv'))
            · split_ifs at hZ
              · rw [List.mem_singleton] at hZ; subst hZ
                exact False.elim (Finset.disjoint_left.1 (sUZ_disj n) (hDU hv) (hZ_v v hv'))
              · cases hZ)
        rw [List.filter_eq_self.2 hall,
          List.filter_eq_nil_iff.2 fun c hc =>
            hdisj_f (hV_v c hc) (Finset.disjoint_of_subset_right hDU (sUV_disj n).symm),
          List.filter_eq_nil_iff.2 fun c hc => by
            split_ifs at hc
            · rw [List.mem_singleton] at hc; subst hc
              exact hdisj_f hZ_v (Finset.disjoint_of_subset_right hDU (sUZ_disj n).symm)
            · cases hc]; simp; rfl
      · right; left; dsimp only [sub]; unfold cnfCompSubformula; rw [hH_ex, List.filter_append, List.filter_append]
        have hall := hD_allG (sVVar n) (sVVar_inj n) (sVVars n) (fun a => Finset.mem_image_of_mem _ (Finset.mem_univ a))
          (fun c hc => by rw [hH_ex]; exact List.mem_append_left _ (List.mem_append_right _ hc)) hDV
          (fun v hv => by
            rcases (mem_varsCNF _ _).1 ((mem_connectedComps_spec hDm).2.1 hv) with ⟨c', hc', hv'⟩
            rw [hH_ex, List.mem_append, List.mem_append] at hc'
            rcases hc' with (hU | hV) | hZ
            · exact False.elim (Finset.disjoint_left.1 (sUV_disj n) (hU_v c' hU v hv') (hDV hv))
            · exact (mem_varsCNF _ _).2 ⟨c', hV, hv'⟩
            · split_ifs at hZ
              · rw [List.mem_singleton] at hZ; subst hZ
                exact False.elim (Finset.disjoint_left.1 (sVZ_disj n) (hDV hv) (hZ_v v hv'))
              · cases hZ)
        rw [List.filter_eq_nil_iff.2 fun c hc => hdisj_f (hU_v c hc) (Finset.disjoint_of_subset_right hDV (sUV_disj n)),
          List.filter_eq_self.2 hall,
          List.filter_eq_nil_iff.2 fun c hc => by
            split_ifs at hc
            · rw [List.mem_singleton] at hc; subst hc
              exact hdisj_f hZ_v (Finset.disjoint_of_subset_right hDV (sVZ_disj n).symm)
            · cases hc]; simp; rfl
      · right; right; left
        rcases mem_connectedComps_spec hDm with ⟨⟨v₀, hv₀⟩, hDsub, _, _⟩
        have hzs : phase1ZSurv t zF = true := by
          rcases (mem_varsCNF _ _).1 (hDsub hv₀) with ⟨c0, hc0, hv0c⟩
          rw [hH_ex, List.mem_append, List.mem_append] at hc0
          rcases hc0 with (hU | hV) | hZ
          · exact False.elim (Finset.disjoint_left.1 (sUZ_disj n) (hU_v c0 hU v₀ hv0c) (hDZ hv₀))
          · exact False.elim (Finset.disjoint_left.1 (sVZ_disj n) (hV_v c0 hV v₀ hv0c) (hDZ hv₀))
          · cases hz : phase1ZSurv t zF with | true => rfl | false => simp [hz] at hZ
        have hv0_cb : v₀ ∈ varsClause ((bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val) := by
          rcases (mem_varsCNF _ _).1 (hDsub hv₀) with ⟨c0, hc0, hv0c⟩
          rw [hH_ex] at hc0; simp only [hzs, ↓reduceIte, List.mem_append] at hc0
          rcases hc0 with (hU | hV) | hZ
          · exact False.elim (Finset.disjoint_left.1 (sUZ_disj n) (hU_v c0 hU v₀ hv0c) (hDZ hv₀))
          · exact False.elim (Finset.disjoint_left.1 (sVZ_disj n) (hV_v c0 hV v₀ hv0c) (hDZ hv₀))
          · rw [List.mem_singleton] at hZ; exact hZ ▸ hv0c
        have hsub : sub = [(bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val] := by
          dsimp only [sub]; unfold cnfCompSubformula; rw [hH_ex]; simp only [hzs, ↓reduceIte, List.filter_append]
          rw [List.filter_eq_nil_iff.2 fun c hc =>
              hdisj_f (hU_v c hc) (Finset.disjoint_of_subset_right hDZ (sUZ_disj n)),
            List.filter_eq_nil_iff.2 fun c hc => hdisj_f (hV_v c hc) (Finset.disjoint_of_subset_right hDZ (sVZ_disj n))]
          have hex : ∃ v ∈ varsClause ((bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val), v ∈ D :=
            ⟨v₀, hv0_cb, hv₀⟩
          rw [List.filter_cons, decide_eq_true hex]; simp
        -- Reuse `phase1_filterMap_spec` at `(true, false, false, cY)`!
        have hsp2 := phase1_filterMap_spec hn ht true false false cY
        have hiCur_pos : 0 < t / (2 * n + 1) := by
          have : 2 * n + 1 ≤ (n - 1) * (2 * n + 1) := by
            have := Nat.mul_le_mul_right (2 * n + 1) (show 1 ≤ n - 1 by omega); omega
          exact Nat.div_pos (by omega) (by omega)
        have hln2_nil : (lnCNF n).filterMap
            (fun c => restrictClause c (phase1Assign hn1 t true false false cY)) = [] := by
          rw [hsp2.1]; simp [phase1LnAlive, hiCur_pos]
        have hrn2_nil : (rnSmallCNF n).filterMap
            (fun c => restrictClause c (phase1Assign hn1 t true false false cY)) = [] := by
          apply List.filterMap_eq_nil_iff.2; intro c hc
          simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
          rcases hc with ⟨i, j, rfl⟩; rw [hsp2.2.2 i j]
          have hpx := hblk.1 i; have h1 := Nat.mul_le_mul_right (2 * n + 1) (Nat.le_sub_one_of_lt i.isLt)
          have hnotx : ¬ t ≤ (piPos hn1 (sXVar n i)).val := by omega
          simp only [hnotx, ↓reduceIte]; split_ifs <;> rfl
        have hbig2 : [bigZClause n].filterMap (fun c => restrictClause c (phase1Assign hn1 t true false false cY)) =
            [(bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val] := by rw [hsp2.2.1]; simp [phase1ZSurv]
        have hcb_ne : (bigZClause n).filter (fun l => t ≤ (piPos hn1 l.1).val) ≠ [] := fun h => by
          rw [h] at hv0_cb; simp [varsClause] at hv0_cb
        have hfm2 : (hardStaticCNF n).filterMap (fun c => restrictClause c (phase1Assign hn1 t true false false cY)) =
            [(bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val] := by
          rw [hardStaticCNF, rnCNF, List.filterMap_append, List.filterMap_append, hln2_nil, hrn2_nil, hbig2]; simp
        rw [hsub]; unfold conditionCNF simplifyCNF; rw [hfm2]; simp [hcb_ne.symm]
  · -- `phase1LnAlive n t xT cX = false` (`lnCNF` killed!).
    simp only [Bool.not_eq_true] at hln
    by_cases hzs : phase1ZSurv t zF = true
    · exfalso; apply hnot_conn
      let cb := (bigZClause n).filter fun l => t ≤ (piPos hn1 l.1).val
      have hcb_mem : cb ∈ conditionCNF (hardStaticCNF n) α := by
        rw [hH_decomp, hbig_eq]; simp only [hzs, ↓reduceIte]; exact List.mem_append_right _ (List.mem_singleton.2 rfl)
      rcases List.exists_mem_of_ne_nil cb (fun h => hno (h ▸ hcb_mem)) with ⟨l0, hl0⟩
      have hl0_in : l0.1 ∈ varsClause cb := (mem_varsClause _ _).2 ⟨l0.2, hl0⟩
      have hto0 : ∀ w ∈ varsCNF (conditionCNF (hardStaticCNF n) α),
          ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α))
            (varsCNF (conditionCNF (hardStaticCNF n) α)) w l0.1 := fun w hw => by
        rcases (mem_varsCNF _ _).1 hw with ⟨c, hc, hwc⟩
        rw [hH_decomp, hln_eq, hln, hbig_eq] at hc
        simp only [Bool.false_eq_true, hzs, ↓reduceIte, List.nil_append, List.mem_append] at hc
        rcases hc with hSm | hBig
        · rcases List.mem_filterMap.1 hSm with ⟨c0, hc0, hrc⟩
          simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc0
          rcases hc0 with ⟨i, j, rfl⟩; rw [hrc_sm i j] at hrc
          have hzt_ge : t ≤ (piPos hn1 (sZVar n (gridVert n n i j))).val := by
            by_contra hlt; simp only [show (piPos hn1 (sZVar n (gridVert n n i j))).val < t by omega, ↓reduceIte] at hrc
            cases hrc
          have hz_c : sZVar n (gridVert n n i j) ∈ varsClause c := by
            split_ifs at hrc <;> cases hrc <;> exact (mem_varsClause _ _).2 ⟨true, by simp⟩
          have hz_cb : sZVar n (gridVert n n i j) ∈ varsClause cb :=
            (mem_varsClause _ _).2 ⟨false, List.mem_filter.2
              ⟨List.mem_map.2 ⟨gridVert n n i j, List.mem_finRange _, rfl⟩, by simp [hzt_ge]⟩⟩
          exact (hreach_cl (by rw [hH_decomp, hln_eq, hln]; exact List.mem_append_left _ (by simp [hSm]))
            hwc hz_c).trans (hreach_cl hcb_mem hz_cb hl0_in)
        · rw [List.mem_singleton] at hBig; subst hBig; exact hreach_cl hcb_mem hwc hl0_in
      intro u hu v hv; exact (hto0 u hu).trans (hto0 v hv).symm
    · simp only [Bool.not_eq_true] at hzs
      have hH_sm : conditionCNF (hardStaticCNF n) α = (rnSmallCNF n).filterMap (fun c => restrictClause c α) := by
        rw [hH_decomp, hln_eq, hln, hbig_eq, hzs]; simp
      rcases mem_connectedComps_spec hDm with ⟨⟨v₀, hv₀⟩, hDsub, hDconn, hDcl⟩
      rcases (mem_varsCNF _ _).1 (hDsub hv₀) with ⟨c0, hc0, hv0c⟩
      rw [hH_sm] at hc0; rcases List.mem_filterMap.1 hc0 with ⟨cOrig, hcOrig, hrc0⟩
      simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcOrig
      rcases hcOrig with ⟨i0, j0, rfl⟩; rw [hrc_sm i0 j0] at hrc0
      -- Helper identifying which `(i, j)` owns any `y`/`z` variable in `rnSmallCNF`.
      have hrow_of_mem : ∀ (i1 j1 i2 : Fin n) (w : Fin (staticVars n)),
          w ∈ varsClause [(sXVar n i1, false), (sYVar n (gridVert n n i1 j1), true),
            (sZVar n (gridVert n n i1 j1), true)] →
          (w = sXVar n i2 ∨ ∃ j2, w = sYVar n (gridVert n n i2 j2) ∨ w = sZVar n (gridVert n n i2 j2)) → i1 = i2 := by
        intro i1 j1 i2 w hw h2; rcases (mem_varsClause _ _).1 hw with ⟨_, hm⟩; simp at hm
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with heq | ⟨j2, heq | heq⟩
        · exact sXVar_inj n heq
        · exact False.elim (sX_ne_sY i1 _ heq)
        · exact False.elim (sX_ne_sZ i1 _ heq)
        · exact False.elim (sX_ne_sY i2 _ heq.symm)
        · simpa [gridRow_gridVert hn1] using congrArg (gridRow hn1) (sYVar_inj n heq)
        · exact False.elim (sY_ne_sZ _ _ heq)
        · exact False.elim (sX_ne_sZ i2 _ heq.symm)
        · exact False.elim (sY_ne_sZ _ _ heq.symm)
        · simpa [gridRow_gridVert hn1] using congrArg (gridRow hn1) (sZVar_inj n heq)
      have hij_of_yz : ∀ (i1 j1 i2 j2 : Fin n) (w : Fin (staticVars n)),
          w ∈ varsClause [(sXVar n i1, false), (sYVar n (gridVert n n i1 j1), true),
            (sZVar n (gridVert n n i1 j1), true)] →
          (w = sYVar n (gridVert n n i2 j2) ∨ w = sZVar n (gridVert n n i2 j2)) → i1 = i2 ∧ j1 = j2 := by
        intro i1 j1 i2 j2 w hw h2; rcases (mem_varsClause _ _).1 hw with ⟨_, hm⟩; simp at hm
        have hgv : ∀ k1 k2 : Fin (n * n), k1 = k2 → gridRow hn1 k1 = gridRow hn1 k2 ∧ gridCol hn1 k1 = gridCol hn1 k2 :=
          fun _ _ h => ⟨congrArg _ h, congrArg _ h⟩
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases h2 with heq | heq
        · exact False.elim (sX_ne_sY i1 _ heq)
        · exact False.elim (sX_ne_sZ i1 _ heq)
        · simpa [gridRow_gridVert hn1, gridCol_gridVert hn1] using hgv _ _ (sYVar_inj n heq)
        · exact False.elim (sY_ne_sZ _ _ heq)
        · exact False.elim (sY_ne_sZ _ _ heq.symm)
        · simpa [gridRow_gridVert hn1, gridCol_gridVert hn1] using hgv _ _ (sZVar_inj n heq)
      by_cases hzt0 : (piPos hn1 (sZVar n (gridVert n n i0 j0))).val < t
      · simp only [hzt0, ↓reduceIte] at hrc0; cases hrc0
      · simp only [hzt0, ↓reduceIte] at hrc0
        by_cases hxt0 : t ≤ (piPos hn1 (sXVar n i0)).val
        · -- Untouched block `i0` -> `rnBlockCNF n i0`!
          simp only [hxt0, ↓reduceIte, Option.some.injEq] at hrc0; subst hrc0
          right; right; right; left; refine ⟨i0, ?_⟩
          have hbi0_sub : ∀ c ∈ rnBlockCNF n i0, c ∈ conditionCNF (hardStaticCNF n) α := fun c hc => by
            rcases List.mem_map.1 hc with ⟨j, _, rfl⟩
            rw [hH_sm]; refine List.mem_filterMap.2 ⟨[(sXVar n i0, false), (sYVar n (gridVert n n i0 j), true),
              (sZVar n (gridVert n n i0 j), true)], ?_, ?_⟩
            · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]; exact ⟨i0, j, rfl⟩
            · rw [hrc_sm i0 j]; have hpx := hblk.1 i0; have hpz := hblk.2.2.1 i0 j
              simp [show ¬ (piPos hn1 (sZVar n (gridVert n n i0 j))).val < t by omega, hxt0]
          have hblk_conn_i0 : IsConnectedIn (primalGraph (rnBlockCNF n i0)) (varsCNF (rnBlockCNF n i0)) := by
            have hto : ∀ w ∈ varsCNF (rnBlockCNF n i0),
                ReachIn (primalGraph (rnBlockCNF n i0)) (varsCNF (rnBlockCNF n i0)) w (sXVar n i0) := fun w hw => by
              rcases (mem_varsCNF _ _).1 hw with ⟨c, hc, hwc⟩; rcases List.mem_map.1 hc with ⟨j, _, rfl⟩
              have hxU : sXVar n i0 ∈ varsCNF (rnBlockCNF n i0) :=
                (mem_varsCNF _ _).2 ⟨_, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩⟩
              by_cases heq : w = sXVar n i0
              · subst heq; exact ReachIn.refl hxU
              · exact ReachIn.step hw ((primalGraph_adj_iff _ _ _).2
                  ⟨heq, _, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩, hwc⟩)
                  (ReachIn.refl hxU)
            intro u hu v hv; exact (hto u hu).trans (hto v hv).symm
          have hD_block : ∀ w, w ∈ D ↔ w ∈ varsCNF (rnBlockCNF n i0) := by
            have hv0B : v₀ ∈ varsCNF (rnBlockCNF n i0) :=
              (mem_varsCNF _ _).2 ⟨_, List.mem_map.2 ⟨j0, List.mem_finRange _, rfl⟩, hv0c⟩
            have hB_in_D : ∀ w ∈ varsCNF (rnBlockCNF n i0), w ∈ D := fun w hw => by
              have hgo : ∀ a b, ReachIn (primalGraph (rnBlockCNF n i0)) (varsCNF (rnBlockCNF n i0)) a b →
                  a ∈ D → b ∈ D := by
                intro a b hr; induction hr with
                | refl _ => exact id
                | @step a b _ _ hadj _ ih =>
                  intro haD; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨hne', cl, hcl, hbc, hac⟩
                  exact ih (hDcl a haD b ((mem_varsCNF _ _).2 ⟨cl, hbi0_sub cl hcl, hbc⟩)
                    ((primalGraph_adj_iff _ _ _).2 ⟨hne', cl, hbi0_sub cl hcl, hbc, hac⟩))
              exact hgo v₀ w (hblk_conn_i0 v₀ hv0B w hw) hv₀
            have hD_in_B : ∀ w ∈ D, w ∈ varsCNF (rnBlockCNF n i0) := fun w hw => by
              have hgo : ∀ a b, ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α)) D a b →
                  a ∈ varsCNF (rnBlockCNF n i0) → b ∈ varsCNF (rnBlockCNF n i0) := by
                intro a b hr; induction hr with
                | refl _ => exact id
                | @step a b _ _ hadj _ ih =>
                  intro haB; apply ih; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨_, cl, hcl, hbc, hac⟩
                  rw [hH_sm] at hcl; rcases List.mem_filterMap.1 hcl with ⟨c1, hc1, hrc1⟩
                  simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc1
                  rcases hc1 with ⟨i1, j1, rfl⟩; rcases restrictClause_eq_some_spec hrc1 with ⟨_, rfl⟩
                  have ha2 : a = sXVar n i0 ∨
                      ∃ j2, a = sYVar n (gridVert n n i0 j2) ∨ a = sZVar n (gridVert n n i0 j2) := by
                    rcases (mem_varsCNF _ _).1 haB with ⟨c', hc', hac'⟩; rcases List.mem_map.1 hc' with ⟨j', _, rfl⟩
                    rcases (mem_varsClause _ _).1 hac' with ⟨_, hm⟩; simp at hm
                    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨j', Or.inl rfl⟩
                    · exact Or.inr ⟨j', Or.inr rfl⟩
                  have ha_c1 : a ∈ varsClause [(sXVar n i1, false), (sYVar n (gridVert n n i1 j1), true),
                      (sZVar n (gridVert n n i1 j1), true)] := by
                    rcases (mem_varsClause _ _).1 hac with ⟨pa, hma⟩
                    exact (mem_varsClause _ _).2 ⟨pa, (List.mem_filter.1 hma).1⟩
                  have hi1 := hrow_of_mem i1 j1 i0 a ha_c1 ha2; subst hi1
                  rcases (mem_varsClause _ _).1 hbc with ⟨pb, hmb⟩
                  exact (mem_varsCNF _ _).2 ⟨_, List.mem_map.2 ⟨j1, List.mem_finRange _, rfl⟩,
                    (mem_varsClause _ _).2 ⟨pb, (List.mem_filter.1 hmb).1⟩⟩
              exact hgo v₀ w (hDconn v₀ hv₀ w hw) hv0B
            exact fun w => ⟨hD_in_B w, hB_in_D w⟩
          dsimp only [sub]; unfold cnfCompSubformula; rw [hH_sm]
          have hflat : ((rnSmallCNF n).filterMap (fun c => restrictClause c α)).filter
              (fun c => decide (∃ v ∈ varsClause c, v ∈ D)) =
              (List.finRange n).flatMap fun i =>
                ((rnBlockCNF n i).filterMap (fun c => restrictClause c α)).filter
                  (fun c => decide (∃ v ∈ varsClause c, v ∈ D)) := by
            unfold rnSmallCNF rnBlockCNF; rw [List.filterMap_flatMap, List.filter_flatMap]
          rw [hflat]
          have hper : ∀ i : Fin n, ((rnBlockCNF n i).filterMap (fun c => restrictClause c α)).filter
              (fun c => decide (∃ v ∈ varsClause c, v ∈ D)) = if i = i0 then rnBlockCNF n i0 else [] := fun i => by
            by_cases heq : i = i0
            · subst heq; simp only [↓reduceIte]
              have hfm : (rnBlockCNF n i).filterMap (fun c => restrictClause c α) = rnBlockCNF n i := by
                unfold rnBlockCNF; rw [List.filterMap_map]
                induction (List.finRange n) with
                | nil => rfl
                | cons j rest ih =>
                  simp only [List.filterMap_cons, List.map_cons, Function.comp_apply]
                  rw [hrc_sm i j]; have hpx := hblk.1 i; have hpz := hblk.2.2.1 i j
                  have hnz : ¬ (piPos hn1 (sZVar n (gridVert n n i j))).val < t := by omega
                  simp only [hnz, hxt0, ↓reduceIte]; exact congrArg (_ :: ·) ih
              rw [hfm]; apply List.filter_eq_self.2; intro c hc; rcases List.mem_map.1 hc with ⟨j, _, rfl⟩
              exact decide_eq_true ⟨sXVar n i, (mem_varsClause _ _).2 ⟨false, by simp⟩,
                (hD_block _).2 ((mem_varsCNF _ _).2 ⟨_, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩⟩)⟩
            · simp only [heq, ↓reduceIte]; apply List.filter_eq_nil_iff.2; intro c hc
              rcases List.mem_filterMap.1 hc with ⟨c1, hc1, hrc1⟩; rcases List.mem_map.1 hc1 with ⟨j, _, rfl⟩
              rcases restrictClause_eq_some_spec hrc1 with ⟨_, rfl⟩
              rw [decide_eq_true_eq]; rintro ⟨v, hvc, hvD⟩
              rcases (mem_varsClause _ _).1 hvc with ⟨pv, hmv⟩
              have hv1 : v ∈ varsClause [(sXVar n i, false), (sYVar n (gridVert n n i j), true),
                  (sZVar n (gridVert n n i j), true)] := (mem_varsClause _ _).2 ⟨pv, (List.mem_filter.1 hmv).1⟩
              have hv2 : v = sXVar n i0 ∨
                  ∃ j2, v = sYVar n (gridVert n n i0 j2) ∨ v = sZVar n (gridVert n n i0 j2) := by
                rcases (mem_varsCNF _ _).1 ((hD_block v).1 hvD) with ⟨c2, hc2, hvc2⟩
                rcases List.mem_map.1 hc2 with ⟨j2, _, rfl⟩
                rcases (mem_varsClause _ _).1 hvc2 with ⟨_, hm2⟩; simp at hm2
                rcases hm2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨j2, Or.inl rfl⟩
                · exact Or.inr ⟨j2, Or.inr rfl⟩
              exact heq (hrow_of_mem i j i0 v hv1 hv2)
          have hflat2 : ∀ L : List (Fin n), L.Nodup → i0 ∈ L →
              (L.flatMap fun i => if i = i0 then rnBlockCNF n i0 else []) = rnBlockCNF n i0 := by
            intro L hnd hm; induction L with
            | nil => cases hm
            | cons a tl ih =>
              rcases List.nodup_cons.1 hnd with ⟨hnot, hnd'⟩; simp only [List.flatMap_cons]
              by_cases ha : a = i0
              · subst ha; simp only [↓reduceIte]
                have hr : (tl.flatMap fun i => if i = a then rnBlockCNF n a else []) = [] :=
                  List.flatMap_eq_nil_iff.2 fun x hx => by simp [show x ≠ a from fun e => hnot (e ▸ hx)]
                rw [hr, List.append_nil]
              · simp only [ha, ↓reduceIte, List.nil_append]
                exact ih hnd' ((List.mem_cons.1 hm).resolve_left (Ne.symm ha))
          calc _ = (List.finRange n).flatMap (fun i => if i = i0 then rnBlockCNF n i0 else []) := by
                 congr 1; funext i; exact hper i
            _ = rnBlockCNF n i0 := hflat2 (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i0)
        · simp only [hxt0, ↓reduceIte] at hrc0
          by_cases hcx0 : cX = false
          · simp only [hcx0, ↓reduceIte] at hrc0; cases hrc0
          · simp only [hcx0, Bool.true_eq_false, ↓reduceIte] at hrc0
            by_cases hyt0 : (piPos hn1 (sYVar n (gridVert n n i0 j0))).val < t
            · simp only [hyt0, ↓reduceIte] at hrc0
              by_cases hcy0 : cY = true
              · simp only [hcy0, ↓reduceIte] at hrc0; cases hrc0
              · -- Single `z`-unit `[[(sZVar n k0, true)]]`!
                simp only [hcy0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hrc0
                subst hrc0
                let k0 := gridVert n n i0 j0
                right; right; right; right; right; refine ⟨k0, ?_⟩
                have hv0_eq : v₀ = sZVar n k0 := by
                  rcases (mem_varsClause _ _).1 hv0c with ⟨_, hm⟩; simp at hm; exact hm.1
                have hD_eq : D = {sZVar n k0} := by
                  ext w; simp only [Finset.mem_singleton]
                  refine ⟨fun hw => ?_, fun h => h ▸ (hv0_eq ▸ hv₀)⟩
                  have hgo : ∀ a b, ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α)) D a b →
                      a = sZVar n k0 → b = sZVar n k0 := by
                    intro a b hr; induction hr with
                    | refl _ => exact id
                    | @step a b _ _ hadj _ _ =>
                      intro ha; subst ha; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨hne', cl, hcl, hbc, hac⟩
                      rw [hH_sm] at hcl; rcases List.mem_filterMap.1 hcl with ⟨c1, hc1, hrc1⟩
                      simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc1
                      rcases hc1 with ⟨i1, j1, rfl⟩; rcases restrictClause_eq_some_spec hrc1 with ⟨_, rfl⟩
                      rcases (mem_varsClause _ _).1 hac with ⟨pa, hma⟩
                      rcases hij_of_yz i1 j1 i0 j0 _
                        ((mem_varsClause _ _).2 ⟨pa, (List.mem_filter.1 hma).1⟩) (Or.inr rfl) with ⟨hi1, hj1⟩
                      subst i1; subst j1
                      rw [hrc_sm i0 j0] at hrc1
                      simp only [hzt0, hxt0, hcx0, hyt0, hcy0, Bool.true_eq_false, Bool.false_eq_true,
                        ↓reduceIte, Option.some.injEq] at hrc1
                      rw [← hrc1] at hbc; rcases (mem_varsClause _ _).1 hbc with ⟨_, hm⟩; simp at hm
                      exact False.elim (hne' hm.1.symm)
                  exact hgo v₀ w (hDconn v₀ hv₀ w hw) hv0_eq
                dsimp only [sub]; unfold cnfCompSubformula; rw [hH_sm, hD_eq]
                refine filterMap_filter_singleton (rnSmallCNF n) (rnSmallCNF_nodup hn1) α {sZVar n k0}
                  [(sXVar n i0, false), (sYVar n k0, true), (sZVar n k0, true)] [(sZVar n k0, true)]
                  (by simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
                      exact ⟨i0, j0, rfl⟩)
                  (by rw [hrc_sm i0 j0]; simp [hzt0, hxt0, hcx0, hyt0, hcy0, k0])
                  ⟨sZVar n k0, (mem_varsClause _ _).2 ⟨true, by simp⟩, by simp⟩ ?_
                intro c hc c' hrc' ⟨v, hvc', hvD⟩; rw [Finset.mem_singleton] at hvD; subst hvD
                simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
                rcases hc with ⟨i1, j1, rfl⟩; rcases restrictClause_eq_some_spec hrc' with ⟨_, rfl⟩
                rcases (mem_varsClause _ _).1 hvc' with ⟨pv, hmv⟩
                rcases hij_of_yz i1 j1 i0 j0 _
                  ((mem_varsClause _ _).2 ⟨pv, (List.mem_filter.1 hmv).1⟩) (Or.inr rfl) with ⟨rfl, rfl⟩; rfl
            · -- Single pair `[[(sYVar n k0, true), (sZVar n k0, true)]]`!
              simp only [hyt0, ↓reduceIte, Option.some.injEq] at hrc0; subst hrc0
              let k0 := gridVert n n i0 j0
              right; right; right; right; left; refine ⟨k0, ?_⟩
              have hcl0 : [(sYVar n k0, true), (sZVar n k0, true)] ∈ conditionCNF (hardStaticCNF n) α := by
                rw [hH_sm]
                refine List.mem_filterMap.2
                  ⟨[(sXVar n i0, false), (sYVar n k0, true), (sZVar n k0, true)], ?_, ?_⟩
                · simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
                  exact ⟨i0, j0, rfl⟩
                · rw [hrc_sm i0 j0]; simp [hzt0, hxt0, hcx0, hyt0, k0]
              have hD_eq : D = {sYVar n k0, sZVar n k0} := by
                have hy0 : sYVar n k0 ∈ D := by
                  rcases (mem_varsClause _ _).1 hv0c with ⟨_, hm⟩; simp at hm
                  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hv₀
                  · exact hDcl _ hv₀ _ ((mem_varsCNF _ _).2 ⟨_, hcl0, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
                      ((primalGraph_adj_iff _ _ _).2 ⟨(sY_ne_sZ k0 k0).symm, _, hcl0,
                        (mem_varsClause _ _).2 ⟨true, by simp⟩, (mem_varsClause _ _).2 ⟨true, by simp [k0]⟩⟩)
                have hz0 : sZVar n k0 ∈ D := hDcl _ hy0 _
                  ((mem_varsCNF _ _).2 ⟨_, hcl0, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
                  ((primalGraph_adj_iff _ _ _).2 ⟨sY_ne_sZ k0 k0, _, hcl0,
                    (mem_varsClause _ _).2 ⟨true, by simp⟩, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
                ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
                refine ⟨fun hw => ?_, fun h => h.elim (fun e => e ▸ hy0) (fun e => e ▸ hz0)⟩
                have hgo : ∀ a b, ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α)) D a b →
                    (a = sYVar n k0 ∨ a = sZVar n k0) → (b = sYVar n k0 ∨ b = sZVar n k0) := by
                  intro a b hr; induction hr with
                  | refl _ => exact id
                  | @step a b _ _ hadj _ ih =>
                    intro ha; apply ih; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨_, cl, hcl, hbc, hac⟩
                    rw [hH_sm] at hcl; rcases List.mem_filterMap.1 hcl with ⟨c1, hc1, hrc1⟩
                    simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc1
                    rcases hc1 with ⟨i1, j1, rfl⟩; rcases restrictClause_eq_some_spec hrc1 with ⟨_, rfl⟩
                    rcases (mem_varsClause _ _).1 hac with ⟨pa, hma⟩
                    rcases hij_of_yz i1 j1 i0 j0 a
                      ((mem_varsClause _ _).2 ⟨pa, (List.mem_filter.1 hma).1⟩) ha with ⟨hi1, hj1⟩
                    subst i1; subst j1
                    rw [hrc_sm i0 j0] at hrc1
                    simp only [hzt0, hxt0, hcx0, hyt0, Bool.true_eq_false, ↓reduceIte, Option.some.injEq] at hrc1
                    rw [← hrc1] at hbc; rcases (mem_varsClause _ _).1 hbc with ⟨_, hm⟩; simp at hm
                    rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [k0]
                exact hgo _ w (hDconn _ hy0 w hw) (Or.inl rfl)
              dsimp only [sub]; unfold cnfCompSubformula; rw [hH_sm, hD_eq]
              refine filterMap_filter_singleton (rnSmallCNF n) (rnSmallCNF_nodup hn1) α {sYVar n k0, sZVar n k0}
                [(sXVar n i0, false), (sYVar n k0, true), (sZVar n k0, true)] [(sYVar n k0, true), (sZVar n k0, true)]
                (by simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
                    exact ⟨i0, j0, rfl⟩)
                (by rw [hrc_sm i0 j0]; simp [hzt0, hxt0, hcx0, hyt0, k0])
                ⟨sYVar n k0, (mem_varsClause _ _).2 ⟨true, by simp⟩, by simp⟩ ?_
              intro c hc c' hrc' ⟨v, hvc', hvD⟩; simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
              simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc
              rcases hc with ⟨i1, j1, rfl⟩; rcases restrictClause_eq_some_spec hrc' with ⟨_, rfl⟩
              rcases (mem_varsClause _ _).1 hvc' with ⟨pv, hmv⟩
              rcases hij_of_yz i1 j1 i0 j0 v
                ((mem_varsClause _ _).2 ⟨pv, (List.mem_filter.1 hmv).1⟩) hvD with ⟨rfl, rfl⟩; rfl

/-- Lemma 26 (Colnet 2024, Section 6, with `[Colnet24-E3]` connected row-major repair):
for every `n ≥ 2`, bare `Compile_s(hardStaticCNF n, hardStaticPathDecomp hn)` (syntactic caching
only, NO `[bb]`, NO `[smc]`) admits a valid execution, and EVERY execution outputs a `DecisionDNNF`
circuit `C` of polynomial size `C.size ≤ 10 * staticVars n = O(n^4)` whose linear embedding
`C.toNNF` is a `DM02.IsDDNNF` circuit computing `hardStaticCNF n`. -/
theorem lemma26_compileS_poly_size {n : Nat} (hn : 2 ≤ n) :
    (∃ C : DecisionDNNF (staticVars n),
      CompileOutput (cfgStaticBare (hardStaticPathDecomp hn)) (hardStaticCNF n) C) ∧
    ∀ {C : DecisionDNNF (staticVars n)},
      CompileOutput (cfgStaticBare (hardStaticPathDecomp hn)) (hardStaticCNF n) C →
        C.size ≤ 10 * staticVars n ∧
        DecWellFormed C ∧
        (∀ x, evalDecDNNF C x = evalCNF (hardStaticCNF n) x) ∧
        IsDDNNF C.toNNF ∧
        C.toNNF.size = 5 * C.size := by
  classical
  have hn1 : 0 < n := by omega
  let TD := hardStaticPathDecomp hn
  have hex : ∃ C, CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C :=
    compileOutput_static_exists TD .syntactic (Finset.subset_univ _) (fun _ _ h => h)
  refine ⟨hex, fun {C} hout => ?_⟩
  have hsd : DecWellFormed C ∧ (∀ x, evalDecDNNF C x = evalCNF (hardStaticCNF n) x) := by
    rcases hout with ⟨stOut, hrun, hCnodes⟩
    have hs := compileRun_sound hrun (stateSound_init _)
    exact ⟨⟨by rw [hCnodes]; exact hs.2.1, by rw [hCnodes]; exact hs.2.2.1.2.2.2.1⟩,
      fun x => by unfold evalDecDNNF; rw [hCnodes]; exact hs.2.2.2.1 x⟩
  let P1 := n + 2 * (n * n); let M_g := n * n; let M2 := M_g * M_g
  let ph1Set : Finset (CNF (staticVars n)) :=
    ((Finset.range (P1 + 1)) ×ˢ (Finset.univ : Finset (Bool × Bool × Bool × Bool))).image fun p =>
      conditionCNF (hardStaticCNF n) (phase1Assign hn1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  let blkSet : Finset (CNF (staticVars n)) := Finset.univ.image (rnBlockCNF n)
  let blkTSet : Finset (CNF (staticVars n)) := Finset.univ.image (rnBlockTrueCNF n)
  let pairSet : Finset (CNF (staticVars n)) :=
    Finset.univ.image fun k : Fin (n * n) => [[(sYVar n k, true), (sZVar n k, true)]]
  let zUnitSet : Finset (CNF (staticVars n)) := Finset.univ.image fun k : Fin (n * n) => [[(sZVar n k, true)]]
  let gridUSet : Finset (CNF (staticVars n)) :=
    ((Finset.range (M2 + 1)) ×ˢ (Finset.univ : Finset Bool)).image fun p =>
      conditionCNF (gridEqCNF M_g (sUVar n) []) (gridPrefAssign (sUVar n) p.1 p.2)
  let gridVSet : Finset (CNF (staticVars n)) :=
    ((Finset.range (M2 + 1)) ×ˢ (Finset.univ : Finset Bool)).image fun p =>
      conditionCNF (gridEqCNF M_g (sVVar n) []) (gridPrefAssign (sVVar n) p.1 p.2)
  let M : Finset (CNF (staticVars n)) :=
    ph1Set ∪ blkSet ∪ blkTSet ∪ pairSet ∪ zUnitSet ∪ gridUSet ∪ gridVSet ∪ {[], [[]]}
  have hM_card : 2 + M.card ≤ 10 * staticVars n := by
    have h1 : ph1Set.card ≤ 16 * (P1 + 1) := le_trans Finset.card_image_le (by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ]; simp; omega)
    have h2 : blkSet.card ≤ n := le_trans Finset.card_image_le (by simp)
    have h3 : blkTSet.card ≤ n := le_trans Finset.card_image_le (by simp)
    have h4 : pairSet.card ≤ n * n := le_trans Finset.card_image_le (by simp)
    have h5 : zUnitSet.card ≤ n * n := le_trans Finset.card_image_le (by simp)
    have h6 : gridUSet.card ≤ 2 * (M2 + 1) := le_trans Finset.card_image_le (by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ]; simp; omega)
    have h7 : gridVSet.card ≤ 2 * (M2 + 1) := le_trans Finset.card_image_le (by
      rw [Finset.card_product, Finset.card_range, Finset.card_univ]; simp; omega)
    have h8 : ({[], [[]]} : Finset (CNF (staticVars n))).card ≤ 2 := le_trans (Finset.card_insert_le _ _) (by simp)
    have hu : M.card ≤ ph1Set.card + blkSet.card + blkTSet.card + pairSet.card + zUnitSet.card +
        gridUSet.card + gridVSet.card + ({[], [[]]} : Finset (CNF (staticVars n))).card := by
      dsimp only [M]
      have := Finset.card_union_le (ph1Set ∪ blkSet ∪ blkTSet ∪ pairSet ∪ zUnitSet ∪ gridUSet ∪ gridVSet) {[], [[]]}
      have := Finset.card_union_le (ph1Set ∪ blkSet ∪ blkTSet ∪ pairSet ∪ zUnitSet ∪ gridUSet) gridVSet
      have := Finset.card_union_le (ph1Set ∪ blkSet ∪ blkTSet ∪ pairSet ∪ zUnitSet) gridUSet
      have := Finset.card_union_le (ph1Set ∪ blkSet ∪ blkTSet ∪ pairSet) zUnitSet
      have := Finset.card_union_le (ph1Set ∪ blkSet ∪ blkTSet) pairSet
      have := Finset.card_union_le (ph1Set ∪ blkSet) blkTSet
      have := Finset.card_union_le ph1Set blkSet; omega
    have hnn : 4 ≤ n * n := by nlinarith
    have h2n : 2 * n ≤ n * n := by nlinarith
    have h4n4 : 16 * (n * n) ≤ 4 * ((n * n) * (n * n)) := by
      have := Nat.mul_le_mul_right (n * n) hnn; omega
    dsimp only [P1, M2, M_g] at h1 h6 h7
    have hsv : staticVars n = n + 2 * (n * n) + 2 * ((n * n) * (n * n)) := by unfold staticVars; ring
    omega
  have hblk := piPos_blocks hn1
  have hMg2 : 2 ≤ M_g := by dsimp only [M_g]; nlinarith
  have hTD_top : TD.topNode = piPos hn1 := rfl
  have hmem_ph1 : ∀ t ≤ P1, ∀ a b c d : Bool,
      conditionCNF (hardStaticCNF n) (phase1Assign hn1 t a b c d) ∈ M := fun t ht a b c d => by
    simp only [M, ph1Set, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨(t, a, b, c, d), by omega, rfl⟩))))))
  have hmem_blk : ∀ i : Fin n, rnBlockCNF n i ∈ M := fun i => by
    simp only [M, blkSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩))))))
  have hmem_blkT : ∀ i : Fin n, rnBlockTrueCNF n i ∈ M := fun i => by
    simp only [M, blkTSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
  have hmem_pair : ∀ k : Fin (n * n), [[(sYVar n k, true), (sZVar n k, true)]] ∈ M := fun k => by
    simp only [M, pairSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))))
  have hmem_zU : ∀ k : Fin (n * n), [[(sZVar n k, true)]] ∈ M := fun k => by
    simp only [M, zUnitSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨k, rfl⟩)))
  have hmem_gU : ∀ k ≤ M2, ∀ b : Bool,
      conditionCNF (gridEqCNF M_g (sUVar n) []) (gridPrefAssign (sUVar n) k b) ∈ M := fun k hk b => by
    simp only [M, gridUSet, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true]
    exact Or.inl (Or.inl (Or.inr ⟨(k, b), by omega, rfl⟩))
  have hmem_gV : ∀ k ≤ M2, ∀ b : Bool,
      conditionCNF (gridEqCNF M_g (sVVar n) []) (gridPrefAssign (sVVar n) k b) ∈ M := fun k hk b => by
    simp only [M, gridVSet, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_univ, and_true]
    exact Or.inl (Or.inr ⟨(k, b), by omega, rfl⟩)
  have hmem_nil : ([] : CNF (staticVars n)) ∈ M := Finset.mem_union_right _ (by simp)
  have hmem_bot : ([[]] : CNF (staticVars n)) ∈ M := Finset.mem_union_right _ (by simp)
  have hgrid0_eq : ∀ (emb : Fin M2 → Fin (staticVars n)),
      gridEqCNF M_g emb [] = conditionCNF (gridEqCNF M_g emb []) (gridPrefAssign emb 0 false) := fun emb => by
    have hpa : gridPrefAssign emb 0 false = assignOfTerm [] := by
      funext w; simp [gridPrefAssign, assignOfTerm, PartialAssign.empty]
    rw [hpa, conditionCNF_assignOfTerm_nil]; intro hmem
    unfold gridEqCNF at hmem; simp only [List.mem_flatMap, List.mem_finRange, true_and] at hmem
    rcases hmem with ⟨a, b, hab⟩; split_ifs at hab <;> simp at hab
  have hFM : hardStaticCNF n ∈ M := by
    have h0 : hardStaticCNF n = conditionCNF (hardStaticCNF n) (phase1Assign hn1 0 false false false false) := by
      have hpa : phase1Assign hn1 0 false false false false = assignOfTerm [] := by
        funext w; simp [phase1Assign, assignOfTerm, PartialAssign.empty]
      rw [hpa, conditionCNF_assignOfTerm_nil]
      intro hmem; rcases List.mem_append.1 hmem with hL | hR
      · rcases List.mem_append.1 hL with hU | hV <;>
          (unfold gridEqCNF at *; simp only [List.mem_flatMap, List.mem_finRange, true_and] at *
           rcases ‹∃ _, _› with ⟨a, b, hab⟩; split_ifs at hab <;> simp at hab)
      · rcases List.mem_append.1 hR with hsm | hbig
        · simp [rnSmallCNF] at hsm
        · simp [bigZClause] at hbig; have : (List.finRange (n * n)).length = 0 := by rw [hbig]; rfl
          rw [List.length_finRange] at this; nlinarith
    rw [h0]; exact hmem_ph1 0 (by omega) false false false false
  have hblk_conn : ∀ i : Fin n, IsConnectedIn (primalGraph (rnBlockCNF n i)) (varsCNF (rnBlockCNF n i)) := fun i => by
    have hto : ∀ w ∈ varsCNF (rnBlockCNF n i),
        ReachIn (primalGraph (rnBlockCNF n i)) (varsCNF (rnBlockCNF n i)) w (sXVar n i) := fun w hw => by
      rcases (mem_varsCNF _ _).1 hw with ⟨c, hc, hwc⟩; rcases List.mem_map.1 hc with ⟨j, _, rfl⟩
      have hxU : sXVar n i ∈ varsCNF (rnBlockCNF n i) :=
        (mem_varsCNF _ _).2 ⟨_, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩⟩
      by_cases heq : w = sXVar n i
      · subst heq; exact ReachIn.refl hxU
      · exact ReachIn.step hw ((primalGraph_adj_iff _ _ _).2 ⟨heq, _, hc, (mem_varsClause _ _).2 ⟨false, by simp⟩, hwc⟩)
          (ReachIn.refl hxU)
    intro u hu v hv; exact (hto u hu).trans (hto v hv).symm
  have hpair_conn : ∀ k : Fin (n * n),
      IsConnectedIn (primalGraph [[(sYVar n k, true), (sZVar n k, true)]])
        (varsCNF [[(sYVar n k, true), (sZVar n k, true)]]) := fun k u hu v hv => by
    have hmem : ∀ w ∈ varsCNF [[(sYVar n k, true), (sZVar n k, true)]],
        w ∈ varsClause [(sYVar n k, true), (sZVar n k, true)] := fun w hw => by
      rcases (mem_varsCNF _ _).1 hw with ⟨c, hc, hwc⟩; rw [List.mem_singleton] at hc; exact hc ▸ hwc
    by_cases heq : u = v
    · subst heq; exact ReachIn.refl hu
    · exact ReachIn.step hu ((primalGraph_adj_iff _ _ _).2 ⟨heq, _, List.mem_singleton.2 rfl, hmem v hv, hmem u hu⟩)
        (ReachIn.refl hv)
  have hzU_conn : ∀ k : Fin (n * n),
      IsConnectedIn (primalGraph [[(sZVar n k, true)]]) (varsCNF [[(sZVar n k, true)]]) := fun k u hu v hv => by
    have h1 : u = sZVar n k := by
      rcases (mem_varsCNF _ _).1 hu with ⟨c, hc, hwc⟩; rw [List.mem_singleton] at hc; subst hc
      rcases (mem_varsClause _ _).1 hwc with ⟨_, hb⟩; simp at hb; exact hb.1
    have h2 : v = sZVar n k := by
      rcases (mem_varsCNF _ _).1 hv with ⟨c, hc, hwc⟩; rw [List.mem_singleton] at hc; subst hc
      rcases (mem_varsClause _ _).1 hwc with ⟨_, hb⟩; simp at hb; exact hb.1
    subst h1; subst h2; exact ReachIn.refl hu
  have hblkT_not_conn : ∀ i : Fin n,
      ¬ IsConnectedIn (primalGraph (rnBlockTrueCNF n i)) (varsCNF (rnBlockTrueCNF n i)) := fun i hconn => by
    let v0 := sYVar n (gridVert n n i ⟨0, hn1⟩); let v1 := sYVar n (gridVert n n i ⟨1, by omega⟩)
    have hv0 : v0 ∈ varsCNF (rnBlockTrueCNF n i) := (mem_varsCNF _ _).2 ⟨_,
      List.mem_map.2 ⟨⟨0, hn1⟩, List.mem_finRange _, rfl⟩, (mem_varsClause _ _).2 ⟨true, by simp [v0]⟩⟩
    have hv1 : v1 ∈ varsCNF (rnBlockTrueCNF n i) := (mem_varsCNF _ _).2 ⟨_,
      List.mem_map.2 ⟨⟨1, by omega⟩, List.mem_finRange _, rfl⟩, (mem_varsClause _ _).2 ⟨true, by simp [v1]⟩⟩
    have hstay : ∀ a b, ReachIn (primalGraph (rnBlockTrueCNF n i)) (varsCNF (rnBlockTrueCNF n i)) a b →
        (a = v0 ∨ a = sZVar n (gridVert n n i ⟨0, hn1⟩)) →
        (b = v0 ∨ b = sZVar n (gridVert n n i ⟨0, hn1⟩)) := by
      intro a b hr; induction hr with
      | refl _ => exact id
      | @step a b _ _ hadj _ ih =>
        intro ha; apply ih; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨_, c, hc, hbc, hac⟩
        rcases List.mem_map.1 hc with ⟨j, _, rfl⟩
        have hj0 : j = ⟨0, hn1⟩ := by
          rcases (mem_varsClause _ _).1 hac with ⟨_, hmem⟩; simp at hmem
          rcases hmem with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rcases ha with rfl | rfl
          · simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sYVar_inj n heq).symm
          · exact False.elim (sY_ne_sZ _ _ heq.symm)
          · exact False.elim (sY_ne_sZ _ _ heq)
          · simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sZVar_inj n heq).symm
        subst hj0; rcases (mem_varsClause _ _).1 hbc with ⟨_, hmem⟩; simp at hmem
        rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [v0]
    rcases hstay v0 v1 (hconn v0 hv0 v1 hv1) (Or.inl rfl) with h | h
    · have := congrArg (gridCol hn1) (sYVar_inj n h); simp [gridCol_gridVert hn1] at this
    · exact sY_ne_sZ _ _ h
  have hclosed_comp : ∀ H ∈ M, [] ∉ H → H ≠ [] →
      2 ≤ (connectedComps (primalGraph H) (varsCNF H)).card →
      ∀ D ∈ connectedComps (primalGraph H) (varsCNF H), cnfCompSubformula H D ∈ M := by
    intro H hHM hno hne hcc2 D hDm
    have hnot_conn : ¬ IsConnectedIn (primalGraph H) (varsCNF H) := fun h => by
      have := (connectedComps_card_le_one_iff _ _).2 h; omega
    simp only [M, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hHM
    rcases hHM with ((((((hP | hB) | hBT) | hPr) | hZU) | hGU) | hGV) | (rfl | rfl)
    · rcases Finset.mem_image.1 hP with ⟨⟨t, xT, zF, cX, cY⟩, hp, rfl⟩
      have ht : t ≤ P1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
      rcases phase1_comp_in_family hn ht xT zF cX cY hno hnot_conn hDm with
        h | h | h | ⟨i, h⟩ | ⟨k, h⟩ | ⟨k, h⟩
      · rw [h, hgrid0_eq (sUVar n)]; exact hmem_gU 0 (by omega) false
      · rw [h, hgrid0_eq (sVVar n)]; exact hmem_gV 0 (by omega) false
      · rw [h]; exact hmem_ph1 t ht true false false cY
      · rw [h]; exact hmem_blk i
      · rw [h]; exact hmem_pair k
      · rw [h]; exact hmem_zU k
    · exact False.elim (hnot_conn ((Finset.mem_image.1 hB).elim fun i ⟨_, e⟩ => e ▸ hblk_conn i))
    · rcases Finset.mem_image.1 hBT with ⟨i, _, rfl⟩
      rcases mem_connectedComps_spec hDm with ⟨⟨v₀, hv₀⟩, hDsub, hDconn, hDcl⟩
      rcases (mem_varsCNF _ _).1 (hDsub hv₀) with ⟨c0, hc0, hv0c⟩
      rcases List.mem_map.1 hc0 with ⟨j, _, rfl⟩
      have hD_eq : D = {sYVar n (gridVert n n i j), sZVar n (gridVert n n i j)} := by
        have hy : sYVar n (gridVert n n i j) ∈ D := by
          rcases (mem_varsClause _ _).1 hv0c with ⟨_, h⟩; simp at h
          rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hv₀
          · exact hDcl _ hv₀ _ ((mem_varsCNF _ _).2 ⟨_, hc0, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
              ((primalGraph_adj_iff _ _ _).2 ⟨(sY_ne_sZ _ _).symm, _, hc0,
                (mem_varsClause _ _).2 ⟨true, by simp⟩, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
        have hz : sZVar n (gridVert n n i j) ∈ D := hDcl _ hy _
          ((mem_varsCNF _ _).2 ⟨_, hc0, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
          ((primalGraph_adj_iff _ _ _).2 ⟨sY_ne_sZ _ _, _, hc0,
            (mem_varsClause _ _).2 ⟨true, by simp⟩, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩)
        ext w; simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hw => ?_, fun h => h.elim (fun e => e ▸ hy) (fun e => e ▸ hz)⟩
        have hstay : ∀ a b, ReachIn (primalGraph (rnBlockTrueCNF n i)) D a b →
            (a = sYVar n (gridVert n n i j) ∨ a = sZVar n (gridVert n n i j)) →
            (b = sYVar n (gridVert n n i j) ∨ b = sZVar n (gridVert n n i j)) := by
          intro a b hr; induction hr with
          | refl _ => exact id
          | @step a b _ _ hadj _ ih =>
            intro ha; apply ih; rcases (primalGraph_adj_iff _ _ _).1 hadj with ⟨_, cl, hcl, hbc, hac⟩
            rcases List.mem_map.1 hcl with ⟨j', _, rfl⟩
            have hj' : j' = j := by
              rcases (mem_varsClause _ _).1 hac with ⟨_, hm⟩; simp at hm
              rcases hm with ⟨heq, _⟩ | ⟨heq, _⟩ <;> rcases ha with rfl | rfl
              · simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sYVar_inj n heq).symm
              · exact False.elim (sY_ne_sZ _ _ heq.symm)
              · exact False.elim (sY_ne_sZ _ _ heq)
              · simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sZVar_inj n heq).symm
            subst hj'; rcases (mem_varsClause _ _).1 hbc with ⟨_, hm⟩; simp at hm
            rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
        exact hstay _ w (hDconn _ hy w hw) (Or.inl rfl)
      have hsub : cnfCompSubformula (rnBlockTrueCNF n i) D =
          [[(sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]] := by
        have hfm : rnBlockTrueCNF n i =
            (rnBlockTrueCNF n i).filterMap (fun c => restrictClause c (PartialAssign.empty _)) := by
          have h0 := conditionCNF_assignOfTerm_nil (H := rnBlockTrueCNF n i) (by simp [rnBlockTrueCNF])
          unfold conditionCNF simplifyCNF assignOfTerm at h0
          have hnn : [] ∉ (rnBlockTrueCNF n i).filterMap (fun c => restrictClause c (PartialAssign.empty _)) := by
            intro hm; simp only [hm, ↓reduceIte] at h0
            have hlen := congrArg List.length h0; simp [rnBlockTrueCNF] at hlen; omega
          simp only [hnn, ↓reduceIte] at h0; exact h0.symm
        unfold cnfCompSubformula; rw [hfm]
        have hnd : (rnBlockTrueCNF n i).Nodup := (List.nodup_finRange n).map fun j₁ j₂ heq => by
          simp only [List.cons.injEq, Prod.mk.injEq, and_true] at heq
          simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sYVar_inj n heq.1)
        have hrc_id : ∀ c : Clause (staticVars n), restrictClause c (PartialAssign.empty _) = some c := fun c => by
          unfold restrictClause
          have hns : c.any (litSatBy (PartialAssign.empty _)) = false := by
            rw [Bool.eq_false_iff]; intro h; rcases List.any_eq_true.1 h with ⟨_, _, hs⟩
            simp [litSatBy, PartialAssign.empty] at hs
          rw [hns]; simp [PartialAssign.empty]
        refine filterMap_filter_singleton (rnBlockTrueCNF n i) hnd (PartialAssign.empty _) D
          [(sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]
          [(sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)]
          hc0 (hrc_id _) ⟨sYVar n (gridVert n n i j), (mem_varsClause _ _).2 ⟨true, by simp⟩, by rw [hD_eq]; simp⟩ ?_
        intro c hc c' hrc' ⟨v, hvc', hvD⟩; rw [hrc_id] at hrc'; cases hrc'
        rcases List.mem_map.1 hc with ⟨j', _, rfl⟩; rw [hD_eq] at hvD
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvD
        rcases (mem_varsClause _ _).1 hvc' with ⟨_, hm⟩; simp at hm
        have hj' : j' = j := by
          rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hvD with heq | heq
          · simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sYVar_inj n heq)
          · exact False.elim (sY_ne_sZ _ _ heq)
          · exact False.elim (sY_ne_sZ _ _ heq.symm)
          · simpa [gridCol_gridVert hn1] using congrArg (gridCol hn1) (sZVar_inj n heq)
        subst hj'; rfl
      rw [hsub]; exact hmem_pair _
    · exact False.elim (hnot_conn ((Finset.mem_image.1 hPr).elim fun k ⟨_, e⟩ => e ▸ hpair_conn k))
    · exact False.elim (hnot_conn ((Finset.mem_image.1 hZU).elim fun k ⟨_, e⟩ => e ▸ hzU_conn k))
    · rcases Finset.mem_image.1 hGU with ⟨⟨k, b⟩, hk, rfl⟩
      have hkle : k ≤ M2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hk).1)
      have hp := gridEqCNF_pref_props hMg2 (sUVar_inj n) k hkle b
      by_cases hlt : k < M2; exact False.elim (hnot_conn (hp.2.2 hlt).1); exact False.elim (hne (hp.2.1 (by omega)))
    · rcases Finset.mem_image.1 hGV with ⟨⟨k, b⟩, hk, rfl⟩
      have hkle : k ≤ M2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hk).1)
      have hp := gridEqCNF_pref_props hMg2 (sVVar_inj n) k hkle b
      by_cases hlt : k < M2; exact False.elim (hnot_conn (hp.2.2 hlt).1); exact False.elim (hne (hp.2.1 (by omega)))
    · exact False.elim (hne rfl)
    · exact False.elim (hno (List.mem_singleton.2 rfl))
  have hclosed_cond : ∀ H ∈ M, [] ∉ H → H ≠ [] → IsConnectedIn (primalGraph H) (varsCNF H) →
      ∀ x ∈ varsCNF H, (∀ y ∈ varsCNF H, (TD.topNode x).val ≤ (TD.topNode y).val) →
      ∀ b : Bool, conditionCNF H (PartialAssign.single x b) ∈ M := by
    intro H hHM hno hne hconn x hxH hmin b
    simp only [M, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hHM
    rcases hHM with ((((((hP | hB) | hBT) | hPr) | hZU) | hGU) | hGV) | (rfl | rfl)
    · rcases Finset.mem_image.1 hP with ⟨⟨t, xT, zF, cX, cY⟩, hp, rfl⟩
      have ht : t ≤ P1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hp).1)
      let α := phase1Assign hn1 t xT zF cX cY; let tx := (piPos hn1 x).val
      have htx_ge : t ≤ tx := by
        have hxnd : x ∉ α.dom := (Finset.mem_sdiff.1 (varsCNF_conditionCNF_subset _ α hxH)).2
        by_contra hlt; apply hxnd; rw [PartialAssign.mem_dom]; unfold α phase1Assign
        simp only [show (piPos hn1 x).val < t by omega, ↓reduceIte]; split_ifs <;> simp
      by_cases htx_lt : tx < P1
      · let fill : PartialAssign (staticVars n) := fun w =>
          if t ≤ (piPos hn1 w).val ∧ (piPos hn1 w).val < tx then some true else none
        have hfill_out : ∀ w ∈ varsCNF (conditionCNF (hardStaticCNF n) α), fill w = none := fun w hw => by
          have hge : tx ≤ (piPos hn1 w).val := hmin w hw
          unfold fill; simp [show ¬ (t ≤ (piPos hn1 w).val ∧ (piPos hn1 w).val < tx) by omega]
        have h1 : conditionCNF (conditionCNF (hardStaticCNF n) α) (PartialAssign.single x b) =
            conditionCNF (hardStaticCNF n) (paCompose (paCompose α fill) (PartialAssign.single x b)) := by
          calc conditionCNF (conditionCNF (hardStaticCNF n) α) (PartialAssign.single x b)
              = conditionCNF (conditionCNF (conditionCNF (hardStaticCNF n) α) fill) (PartialAssign.single x b) := by
                  rw [conditionCNF_ignore_outside hno hfill_out]
            _ = conditionCNF (hardStaticCNF n) (paCompose α (paCompose fill (PartialAssign.single x b))) := by
                  rw [conditionCNF_paCompose, conditionCNF_paCompose]
            _ = conditionCNF (hardStaticCNF n) (paCompose (paCompose α fill) (PartialAssign.single x b)) := by
                  congr 1; funext w; dsimp only [paCompose]; cases α w <;> rfl
        let α' := paCompose (paCompose α fill) (PartialAssign.single x b)
        have hdom' : ∀ w, (α' w).isSome ↔ (piPos hn1 w).val < tx + 1 := fun w => by
          dsimp only [α', paCompose, α, phase1Assign, fill, PartialAssign.single]
          by_cases h1' : (piPos hn1 w).val < t
          · simp only [h1', ↓reduceIte, show (piPos hn1 w).val < tx + 1 by omega, iff_true]; split_ifs <;> rfl
          · simp only [h1', ↓reduceIte]
            by_cases h2' : (piPos hn1 w).val < tx
            · simp [show t ≤ (piPos hn1 w).val ∧ (piPos hn1 w).val < tx by omega,
                show (piPos hn1 w).val < tx + 1 by omega]
            · simp only [show ¬ (t ≤ (piPos hn1 w).val ∧ (piPos hn1 w).val < tx) by omega, ↓reduceIte]
              by_cases hwx : w = x
              · subst hwx; simp [tx]
              · have hne_v : (piPos hn1 w).val ≠ tx := fun e => hwx (piPos_injective hn1 (Fin.ext e))
                simp [hwx, show ¬ (piPos hn1 w).val < tx + 1 by omega]
        rw [h1]
        by_cases hbot : [] ∈ conditionCNF (hardStaticCNF n) α'
        · have : conditionCNF (hardStaticCNF n) α' = [[]] := by
            unfold conditionCNF simplifyCNF at hbot ⊢
            split_ifs at hbot ⊢ with h
            · rfl
            · exact False.elim (h hbot)
          rw [this]; exact hmem_bot
        · rcases phase1_canonical hn (by omega : tx + 1 ≤ P1) hdom' hbot with ⟨a', b', c', d', heq⟩
          rw [heq]; exact hmem_ph1 (tx + 1) (by omega) a' b' c' d'
      · exfalso
        have hU_mem : ∀ u ∈ sUVars n, ∀ v ∈ sVVars n,
            (primalGraph (conditionCNF (hardStaticCNF n) α)).adj u v = false := by
          intro u hu v hv; rw [Bool.eq_false_iff]; intro hadj
          have h1 := primalGraph_conditionCNF_le (hardStaticCNF n) α u v hadj
          rw [(hardStaticCNF_primalGraph_spec hn).2.2.2.1 u hu v hv] at h1; cases h1
        have honly_UV : ∀ w ∈ varsCNF (conditionCNF (hardStaticCNF n) α), w ∈ sUVars n ∪ sVVars n := fun w hw => by
          have hge : P1 ≤ (piPos hn1 w).val := le_trans (by omega : P1 ≤ tx) (hmin w hw)
          have hP1 : P1 = n * (2 * n + 1) := by dsimp only [P1]; ring
          rcases (staticVars_partition n).2.2.2.2.2 w with hX | hY | hZ | hU | hV
          · exfalso; rcases Finset.mem_image.1 hX with ⟨i, _, rfl⟩; rw [hblk.1 i, hP1] at hge
            have := Nat.mul_le_mul_right (2 * n + 1) i.isLt; nlinarith
          · exfalso; rcases Finset.mem_image.1 hY with ⟨k, _, rfl⟩
            rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.1, hP1] at hge
            have := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn1 k).isLt
            have := (gridCol hn1 k).isLt; nlinarith
          · exfalso; rcases Finset.mem_image.1 hZ with ⟨k, _, rfl⟩
            rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.2.1, hP1] at hge
            have := Nat.mul_le_mul_right (2 * n + 1) (gridRow hn1 k).isLt
            have := (gridCol hn1 k).isLt; nlinarith
          · exact Finset.mem_union_left _ hU
          · exact Finset.mem_union_right _ hV
        have hsp := phase1_filterMap_spec hn ht xT zF cX cY
        have hno_emp : [] ∉ (hardStaticCNF n).filterMap (fun c => restrictClause c α) := fun hemp => by
          change [] ∉ conditionCNF (hardStaticCNF n) α at hno
          unfold conditionCNF simplifyCNF at hno; simp only [hemp, ↓reduceIte] at hno
          exact hno (List.mem_singleton.2 rfl)
        have hln_t : phase1LnAlive n t xT cX = true := by
          by_contra hfl; simp only [Bool.not_eq_true] at hfl
          rcases (mem_varsCNF _ x).1 hxH with ⟨c, hcH, hxc⟩
          have hH_sm : conditionCNF (hardStaticCNF n) α =
              (rnSmallCNF n).filterMap (fun c => restrictClause c α) ++
              [bigZClause n].filterMap (fun c => restrictClause c α) := by
            unfold conditionCNF simplifyCNF; simp only [hno_emp, ↓reduceIte]
            rw [hardStaticCNF, rnCNF, List.filterMap_append, List.filterMap_append, hsp.1, hfl]; rfl
          rw [hH_sm, List.mem_append] at hcH
          have hx_ge : P1 ≤ x.val := (Finset.mem_union.1 (honly_UV x hxH)).elim
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sUVar, P1])
            (fun h => by rcases Finset.mem_image.1 h with ⟨a, _, rfl⟩; simp [sVVar, P1]; omega)
          rcases hcH with hSm | hBig
          · rcases List.mem_filterMap.1 hSm with ⟨c0, hc0, hrc⟩; rcases restrictClause_eq_some_spec hrc with ⟨_, rfl⟩
            simp only [rnSmallCNF, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hc0
            rcases hc0 with ⟨i, j, rfl⟩; rcases (mem_varsClause _ _).1 hxc with ⟨_, hm⟩
            have hm1 := (List.mem_filter.1 hm).1; simp at hm1
            rcases hm1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
            · simp [sXVar, P1] at hx_ge; have := i.isLt; omega
            · simp [sYVar, P1] at hx_ge; have := (gridVert n n i j).isLt; omega
            · simp [sZVar, P1] at hx_ge; have := (gridVert n n i j).isLt; omega
          · rw [hsp.2.1] at hBig; split_ifs at hBig
            · rw [List.mem_singleton] at hBig; subst hBig; rcases (mem_varsClause _ _).1 hxc with ⟨_, hm⟩
              rcases List.mem_map.1 (List.mem_filter.1 hm).1 with ⟨k, _, h⟩; cases h
              simp [sZVar, P1] at hx_ge; have := k.isLt; omega
            · cases hBig
        let a0 : Fin M2 := ⟨0, Nat.mul_pos (by nlinarith) (by nlinarith)⟩
        let a1 : Fin M2 := ⟨1, by have h4 : 4 ≤ M_g := by dsimp only [M_g]; nlinarith
                                  exact Nat.lt_of_lt_of_le (by omega : 1 < 4 * 4) (Nat.mul_le_mul h4 h4)⟩
        have hadj01 : (gridGraph M_g M_g).adj a0 a1 = true := by
          rw [gridGraph_adj_iff (by omega : 0 < M_g)]; left
          refine ⟨Fin.ext (by show 0 / M_g = 1 / M_g; rw [Nat.zero_div, Nat.div_eq_of_lt (by omega)]),
            by unfold natDist; show (0 % M_g - 1 % M_g) + (1 % M_g - 0 % M_g) = 1
               rw [Nat.zero_mod, Nat.mod_eq_of_lt (by omega : 1 < M_g)]⟩
        have hmem_UV : ∀ (emb : Fin M2 → Fin (staticVars n)), (emb = sUVar n ∨ emb = sVVar n) →
            emb a0 ∈ varsCNF (conditionCNF (hardStaticCNF n) α) := fun emb hemb => by
          have hcl : [(emb a0, false), (emb a1, true)] ++ (xPosClause n).filter (fun l => t ≤ (piPos hn1 l.1).val) ∈
              conditionCNF (hardStaticCNF n) α := by
            unfold conditionCNF simplifyCNF; simp only [hno_emp, ↓reduceIte]
            rw [hardStaticCNF, List.filterMap_append]
            apply List.mem_append_left; rw [hsp.1]; simp only [hln_t, ↓reduceIte]
            have hG : [(emb a0, false), (emb a1, true)] ++ (xPosClause n).filter (fun l => t ≤ (piPos hn1 l.1).val) ∈
                gridEqCNF M_g emb ((xPosClause n).filter fun l => t ≤ (piPos hn1 l.1).val) := by
              unfold gridEqCNF; simp only [List.mem_flatMap, List.mem_finRange, true_and]
              exact ⟨a0, a1, by simp [a0, a1, hadj01]⟩
            rcases hemb with rfl | rfl; exact List.mem_append_left _ hG; exact List.mem_append_right _ hG
          exact (mem_varsCNF _ _).2 ⟨_, hcl, (mem_varsClause _ _).2 ⟨false, by simp⟩⟩
        have hstayU : ∀ u v, ReachIn (primalGraph (conditionCNF (hardStaticCNF n) α))
            (varsCNF (conditionCNF (hardStaticCNF n) α)) u v → u ∈ sUVars n → v ∈ sUVars n := by
          intro u v hr; induction hr with
          | refl _ => exact id
          | @step a b _ _ hadj hbc ih =>
            intro haU; apply ih
            rcases Finset.mem_union.1 (honly_UV b hbc.mem_left) with hU | hV
            · exact hU
            · have hf := hU_mem a haU b hV; rw [hadj] at hf; cases hf
        have hvU := hstayU _ _ (hconn (sUVar n a0) (hmem_UV (sUVar n) (Or.inl rfl))
          (sVVar n a0) (hmem_UV (sVVar n) (Or.inr rfl))) (Finset.mem_image_of_mem _ (Finset.mem_univ a0))
        exact Finset.disjoint_left.1 (sUV_disj n) hvU (Finset.mem_image_of_mem _ (Finset.mem_univ a0))
    · rcases Finset.mem_image.1 hB with ⟨i, _, rfl⟩
      have hx_in : sXVar n i ∈ varsCNF (rnBlockCNF n i) := (mem_varsCNF _ _).2 ⟨_,
        List.mem_map.2 ⟨⟨0, hn1⟩, List.mem_finRange _, rfl⟩, (mem_varsClause _ _).2 ⟨false, by simp⟩⟩
      have hx_eq : x = sXVar n i := by
        rcases (mem_varsCNF _ _).1 hxH with ⟨c, hc, hxc⟩; rcases List.mem_map.1 hc with ⟨j, _, rfl⟩
        rcases (mem_varsClause _ _).1 hxc with ⟨_, hm⟩; simp at hm
        have hle := hmin (sXVar n i) hx_in; rw [hTD_top] at hle
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · rw [hblk.1 i, hblk.2.1 i j] at hle; omega
        · rw [hblk.1 i, hblk.2.2.1 i j] at hle; omega
      subst hx_eq; cases b with
      | false =>
        have hnil : conditionCNF (rnBlockCNF n i) (PartialAssign.single (sXVar n i) false) = [] := by
          unfold conditionCNF simplifyCNF
          have hfm : (rnBlockCNF n i).filterMap
              (fun c => restrictClause c (PartialAssign.single (sXVar n i) false)) = [] := by
            unfold rnBlockCNF; rw [List.filterMap_map]; apply List.filterMap_eq_nil_iff.2
            intro j _; dsimp only [Function.comp_apply]; unfold restrictClause
            have hsat : ([(sXVar n i, false), (sYVar n (gridVert n n i j), true),
                (sZVar n (gridVert n n i j), true)] : Clause (staticVars n)).any
                  (litSatBy (PartialAssign.single (sXVar n i) false)) = true := by
              simp [litSatBy, PartialAssign.single]
            rw [hsat]; rfl
          simp [hfm]
        rw [hnil]; exact hmem_nil
      | true =>
        have htr : conditionCNF (rnBlockCNF n i) (PartialAssign.single (sXVar n i) true) = rnBlockTrueCNF n i := by
          unfold conditionCNF simplifyCNF
          have hfm : (rnBlockCNF n i).filterMap (fun c => restrictClause c (PartialAssign.single (sXVar n i) true)) =
              rnBlockTrueCNF n i := by
            unfold rnBlockCNF rnBlockTrueCNF; rw [List.filterMap_map]
            induction (List.finRange n) with
            | nil => rfl
            | cons j rest ih =>
              simp only [List.filterMap_cons, List.map_cons, Function.comp_apply]
              have hrc : restrictClause [(sXVar n i, false), (sYVar n (gridVert n n i j), true),
                  (sZVar n (gridVert n n i j), true)] (PartialAssign.single (sXVar n i) true) =
                  some [(sYVar n (gridVert n n i j), true), (sZVar n (gridVert n n i j), true)] := by
                unfold restrictClause; simp [litSatBy, PartialAssign.single, (sX_ne_sY i _).symm, (sX_ne_sZ i _).symm]
              rw [hrc]; exact congrArg (_ :: ·) ih
          rw [hfm]; have hnn : [] ∉ rnBlockTrueCNF n i := fun h => by
            rcases List.mem_map.1 h with ⟨_, _, heq⟩; cases heq
          simp [hnn]
        rw [htr]; exact hmem_blkT i
    · exact False.elim ((Finset.mem_image.1 hBT).elim fun i ⟨_, e⟩ => hblkT_not_conn i (e ▸ hconn))
    · rcases Finset.mem_image.1 hPr with ⟨k, _, rfl⟩
      have hy_in : sYVar n k ∈ varsCNF [[(sYVar n k, true), (sZVar n k, true)]] :=
        (mem_varsCNF _ _).2 ⟨_, List.mem_singleton.2 rfl, (mem_varsClause _ _).2 ⟨true, by simp⟩⟩
      have hx_eq : x = sYVar n k := by
        rcases (mem_varsCNF _ _).1 hxH with ⟨c, hc, hxc⟩; rw [List.mem_singleton] at hc; subst hc
        rcases (mem_varsClause _ _).1 hxc with ⟨_, hm⟩; simp at hm
        have hle := hmin (sYVar n k) hy_in; rw [hTD_top] at hle
        rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rfl
        · rw [← gridVert_gridRow_gridCol hn1 k, hblk.2.1, hblk.2.2.1] at hle; omega
      subst hx_eq; cases b with
      | true =>
        have : conditionCNF [[(sYVar n k, true), (sZVar n k, true)]] (PartialAssign.single (sYVar n k) true) = [] := by
          simp [conditionCNF, simplifyCNF, restrictClause, litSatBy, PartialAssign.single]
        rw [this]; exact hmem_nil
      | false =>
        have : conditionCNF [[(sYVar n k, true), (sZVar n k, true)]] (PartialAssign.single (sYVar n k) false) =
            [[(sZVar n k, true)]] := by
          simp [conditionCNF, simplifyCNF, restrictClause, litSatBy, PartialAssign.single, (sY_ne_sZ k k).symm]
        rw [this]; exact hmem_zU k
    · rcases Finset.mem_image.1 hZU with ⟨k, _, rfl⟩
      have hx_eq : x = sZVar n k := by
        rcases (mem_varsCNF _ _).1 hxH with ⟨c, hc, hxc⟩; rw [List.mem_singleton] at hc; subst hc
        rcases (mem_varsClause _ _).1 hxc with ⟨_, hm⟩; simp at hm; exact hm.1
      subst hx_eq; cases b with
      | true =>
        have : conditionCNF [[(sZVar n k, true)]] (PartialAssign.single (sZVar n k) true) = [] := by
          simp [conditionCNF, simplifyCNF, restrictClause, litSatBy, PartialAssign.single]
        rw [this]; exact hmem_nil
      | false =>
        have : conditionCNF [[(sZVar n k, true)]] (PartialAssign.single (sZVar n k) false) = [[]] := by
          simp [conditionCNF, simplifyCNF, restrictClause, litSatBy, PartialAssign.single]
        rw [this]; exact hmem_bot
    · rcases Finset.mem_image.1 hGU with ⟨⟨k, bg⟩, hk, rfl⟩
      have hkle : k ≤ M2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hk).1)
      have hp := gridEqCNF_pref_props hMg2 (sUVar_inj n) k hkle bg
      by_cases hlt : k < M2
      · have hps := hp.2.2 hlt
        have hx_eq : x = sUVar n ⟨k, hlt⟩ := by
          rcases hps.2.2.1 x hxH with ⟨a, hak, rfl⟩
          have hle := hmin (sUVar n ⟨k, hlt⟩) hps.2.1
          rw [hTD_top, hblk.2.2.2.1 a, hblk.2.2.2.1 ⟨k, hlt⟩] at hle
          have hle' : a.val ≤ k := by simpa using hle
          exact congrArg (sUVar n) (Fin.ext (show a.val = k by omega))
        subst hx_eq; rw [hps.2.2.2 b]; split_ifs
        · exact hmem_gU 1 (by omega) b
        · exact hmem_gU (k + 1) (by omega) bg
        · exact hmem_bot
      · exact False.elim (hne (hp.2.1 (by omega)))
    · rcases Finset.mem_image.1 hGV with ⟨⟨k, bg⟩, hk, rfl⟩
      have hkle : k ≤ M2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 hk).1)
      have hp := gridEqCNF_pref_props hMg2 (sVVar_inj n) k hkle bg
      by_cases hlt : k < M2
      · have hps := hp.2.2 hlt
        have hx_eq : x = sVVar n ⟨k, hlt⟩ := by
          rcases hps.2.2.1 x hxH with ⟨a, hak, rfl⟩
          have hle := hmin (sVVar n ⟨k, hlt⟩) hps.2.1
          rw [hTD_top, hblk.2.2.2.2 a, hblk.2.2.2.2 ⟨k, hlt⟩] at hle
          have hle' : a.val ≤ k := by simpa using hle
          exact congrArg (sVVar n) (Fin.ext (show a.val = k by omega))
        subst hx_eq; rw [hps.2.2.2 b]; split_ifs
        · exact hmem_gV 1 (by omega) b
        · exact hmem_gV (k + 1) (by omega) bg
        · exact hmem_bot
      · exact False.elim (hne (hp.2.1 (by omega)))
    · exact False.elim (hne rfl)
    · exact False.elim (hno (List.mem_singleton.2 rfl))
  have hsz := compileRun_syntactic_size_le_of_closed TD (fun u _ v _ h => piPos_injective hn1 h)
    M hclosed_comp hclosed_cond hFM hout
  exact ⟨le_trans hsz hM_card, hsd.1, hsd.2, toNNF_isDDNNF hsd.1, toNNF_size C⟩

/-! ## Section 5: Main Theorem 22 (`Static Beats Dynamic`) -/

/-- **Colnet (SAT 2024), Theorem 22 (Static Beats Dynamic Top-Down Compilation):**
for every approximation parameter `ε = epsNum / epsDen` (`0 < epsDen`) and every
`n ≥ staticDynThreshold epsNum epsDen`, the explicit CNF `hardStaticCNF n` (`L_n ∧ R_n`) on
`N = staticVars n = 2 * n^4 + 2 * n^2 + n` variables satisfies:
1. **Treewidth Ratio:** every tree decomposition `TD` of `primalGraph (hardStaticCNF n)` has
   width `≥ n^2 / 4`, while the explicit path decomposition `T_π = hardStaticPathDecomp hn` has
   width `≤ 2 * n^2 + n` (`≤ 12 * tw`, with connected row-major `U, V` order `[Colnet24-E3]`).
2. **Dynamic Exponential Lower Bound (`Lemma 25`, `[Colnet24-E6, E7, E8]`):** EVERY execution of
   `Compile_{d, ε}[smc, bb]` produces a circuit of size at least `2 ^ (n - ⌊ε⌋) - 1` (and
   `≥ 2 ^ (n / 2) - 1 = 2^{\Omega(N^{1/4})}`).
3. **Static Polynomial Upper Bound (`Lemma 26`, `[Colnet24-E3]`):** bare `Compile_s` (syntactic
   caching only, no `[bb]`, no `[smc]`) guided by `T_π` admits a valid execution, and EVERY
   execution produces a `DecisionDNNF` circuit `C` of size `≤ 10 * staticVars n = O(n^4)` whose
   linear embedding `C.toNNF` is a `DM02.IsDDNNF` circuit of size `5 * C.size` computing
   `hardStaticCNF n`. -/
theorem colnet24_theorem22_static_beats_dynamic {epsNum epsDen n : Nat} (heps : 0 < epsDen)
    (hn : staticDynThreshold epsNum epsDen ≤ n) :
    let hn2 : 2 ≤ n := by
      have : 4 ≤ n := le_trans (le_max_left _ _) hn; omega
    let TD := hardStaticPathDecomp hn2
    (∀ TD' : TreeDecomp (primalGraph (hardStaticCNF n)) Finset.univ, n * n ≤ 4 * TD'.width) ∧
    TD.width ≤ 2 * (n * n) + n ∧
    (∀ C : DecisionDNNF (staticVars n),
      CompileOutput (cfgDynamicSMCBB (staticVars n) epsNum epsDen) (hardStaticCNF n) C →
        2 ^ (n - epsNum / epsDen) - 1 ≤ C.size ∧ 2 ^ (n / 2) - 1 ≤ C.size) ∧
    (∃ C : DecisionDNNF (staticVars n),
      CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C) ∧
    (∀ C : DecisionDNNF (staticVars n),
      CompileOutput (cfgStaticBare TD) (hardStaticCNF n) C →
        C.size ≤ 10 * staticVars n ∧
        DecWellFormed C ∧
        (∀ x, evalDecDNNF C x = evalCNF (hardStaticCNF n) x) ∧
        IsDDNNF C.toNNF ∧
        C.toNNF.size = 5 * C.size) := by
  intro hn2 TD
  have h26 := lemma26_compileS_poly_size hn2
  exact ⟨fun TD' => hardStaticCNF_treeDecomp_width_lb hn2 TD',
    (hardStaticPathDecomp_spec hn2).2,
    fun _ hout => lemma25_LnRn_dynamic_smc_bb_lb heps hn hout,
    h26.1, fun _ hout => h26.2 hout⟩


end PNP.Colnet24StaticBeatsDynamicTheorem

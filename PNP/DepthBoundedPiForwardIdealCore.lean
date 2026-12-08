/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DepthBoundedPiCalculusCore
import PNP.HierarchicalPiTypeForestTheorem
import PNP.WSTSBackwardCoverabilityCore
import PNP.KM69OmegaMarkingAndVASCore
import PNP.Minsky61TwoCounterUniversalCore
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Perm.Basic

/-!
# Depth-Bounded `π`-Calculus Coverability, Nested-Multiset Tree Ideals, & Decidability Frontier

This module formalizes the algorithmic coverability, nested-multiset tree-ideal forward analysis,
and decidability/undecidability frontier for depth-bounded `π`-calculus processes
(`PNP.DepthBoundedPiCalculusCore` and `PNP.HierarchicalPiTypeForestTheorem`):

1. **R. Meyer (*IFIP TCS* '08, IFIP 273, pp. 477–489, `doi:10.1007/978-0-387-09680-3_32`) &
   A. Finkel & P. Schnoebelen (*TCS* '01, `doi:10.1016/S0304-3975(00)00102-X`):**
   Computable decidability of the nested-multiset restriction-forest embedding
   (`instDecidableNestedEmb`), an explicit finite predecessor basis (`DepthKPiSystem.predBasis`,
   `DepthKPiSystem.hasPredBasis`), and unconditional coverability decidability
   (`DepthKPiSystem.coverability_decidable`) via `PNP.WSTSBackwardCoverabilityCore`.
2. **T. Wies, D. Zufferey, & T. A. Henzinger (*FoSSaCS* '10, pp. 94–108,
   `doi:10.1007/978-3-642-12032-9_8`):**
   Scoped to nested-multiset / tree-ideal forward analysis and ideal closure for depth-bounded
   processes: inductive `ℕ_ω`-marked tree ideals (`NestedIdeal Alph k`), denotation semantics
   (`NestedIdeal.denotes`), full order-theoretic ideal axioms (nonemptiness, downward closure,
   directedness), principal ideals (`principalIdeal`, `mem_denotes_principalIdeal_iff`), parallel
   ideal composition (`idealPar`), syntactic ideal inclusion (`IdealSub`, `idealSub_sound`),
   exact pumpable-orbit ideal acceleration (`pumpIdeal`,
   `mem_denotes_pumpIdeal_iff_exists_iterPar`), sound forward post-operators (`postIdeal`), and
   finite-ideal inductive coverability refutation (`ideal_invariant_refutes_coverability`,
   `ideal_cert_refutes_coverability`, `not_canCover_iff_exists_lowerSet_invariant`).
3. **R. Hüchting, R. Majumdar, & R. Meyer (*CONCUR* '13, pp. 182–196,
   `doi:10.1007/978-3-642-40184-8_14`):**
   - Exact depth-`0` equivalence with Place/Transition Petri nets (`PTNet`) and Vector Addition
     Systems (`KMVAS`), proving both exact step-for-step reachability equivalence under exact
     multiset firing (`hmm13_depth0_exact_reachability_iff_ptNet`, `hmm13_depth0_equiv_kmvas`)
     and exact coverability equivalence (`hmm13_depth0_coverability_iff_ptNet`).
   - Unconditional decidability of fixed-`k` depth-boundedness via coverability of the canonical
     depth-`(k + 1)` overflow sentinel (`overflowSentinel`, `overflowSentinel_le_iff_scopeDepth_gt`,
     `hmm13_fixed_k_depthBounded_iff_not_cover_overflow`, `hmm13_fixed_k_depthBounded_decidable`).
   - Undecidability of existential depth-boundedness (`∃ k`, depth-`k`-bounded): both via direct
     `2`-counter Minsky halting reduction into controlled `π`-processes spawning `chainGen`
     (`hmm13_controlled_pi_existential_depthBounded_undecidable`, proving `¬ REPred` and
     `¬ ComputablePred`), and via step-counting `3`-to-`2`-counter Minsky boundedness paired with
     unary restriction-chain depth (`minsky2Bounded_undecidable`,
     `hmm13_counter_chain_depthBounded_undecidable`).
-/

namespace PNP.DepthBoundedPiForwardIdealCore

open Relation
open PNP.DepthBoundedPiCalculusCore
open PNP.HierarchicalPiTypeForest
open PNP.WSTSBackwardCoverability
open PNP.KM69OmegaMarkingAndVASCore
open PNP.Minsky61

/-! ## Section 1: Decidable `NestedEmb`, Effective `PredBasis`, & Coverability Decidability -/

/-- Decidability of permutation-invariant multiset embedding `MultisetEmb R` over finite lists
whenever `R` is decidable. -/
instance instDecidableMultisetEmb {α : Type} {R : α → α → Prop} [DecidableRel R] :
    DecidableRel (MultisetEmb R) := fun xs ys =>
  Fintype.decidableExistsFintype (p := fun f : Fin xs.length → Fin ys.length =>
    Function.Injective f ∧ ∀ i : Fin xs.length, R (xs.get i) (ys.get (f i)))

/-- Decidability of the Meyer (2008) nested-multiset restriction embedding `NestedEmb` at every
depth `k : ℕ`. -/
instance instDecidableNestedEmb {Alph : Type} [DecidableEq Alph] :
    (k : ℕ) → DecidableRel (@NestedEmb Alph k)
  | 0 => instDecidableMultisetEmb
  | k + 1 =>
    haveI : DecidableRel (@NestedEmb Alph k) := instDecidableNestedEmb k
    fun (s₁, c₁) (s₂, c₂) =>
      inferInstanceAs (Decidable (MultisetEmb Eq s₁ s₂ ∧ MultisetEmb (@NestedEmb Alph k) c₁ c₂))

/-- Decidable preorder relation on `NestedForest Alph k` induced by `instDecidableNestedEmb`. -/
instance instDecidableLENestedForest {Alph : Type} [DecidableEq Alph] (k : ℕ) :
    DecidableRel ((· ≤ ·) : NestedForest Alph k → NestedForest Alph k → Prop) :=
  instDecidableNestedEmb k

/-- Exact characterization of `MultisetEmb Eq` by element multiplicities (`List.count`). -/
theorem multisetEmb_eq_iff_count_le {α : Type} [DecidableEq α] {xs ys : List α} :
    MultisetEmb Eq xs ys ↔ ∀ a : α, xs.count a ≤ ys.count a := by
  constructor
  · rintro ⟨f, hfinj, hf⟩ a
    have hcard : ∀ (l : List α),
        l.count a = (Finset.univ.filter (fun i : Fin l.length => l.get i = a)).card := by
      intro l
      induction l with
      | nil => simp
      | cons x rest ih =>
        rw [List.count_cons, ih]
        let emb : Fin rest.length ↪ Fin (x :: rest).length :=
          ⟨Fin.succ, Fin.succ_injective _⟩
        have hpart :
            Finset.univ.filter (fun i : Fin (x :: rest).length => (x :: rest).get i = a) =
              (if x = a then ({0} : Finset (Fin (x :: rest).length)) else ∅) ∪
                (Finset.univ.filter (fun i : Fin rest.length => rest.get i = a)).map emb := by
          ext i
          cases i using Fin.cases with
          | zero =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem,
              Finset.mem_union, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            split_ifs with hxa <;> simp [hxa]
          | succ j =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.get_eq_getElem,
              Finset.mem_union, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
            split_ifs with hxa
            · simp [Fin.succ_ne_zero]
            · simp
        rw [hpart, Finset.card_union_of_disjoint]
        · rw [Finset.card_map]
          by_cases hxa : x = a
          · subst hxa; simp [Nat.add_comm]
          · simp [hxa, beq_false_of_ne hxa]
        · split_ifs
          · rw [Finset.disjoint_singleton_left]
            simp [emb, Fin.succ_ne_zero]
          · exact Finset.disjoint_empty_left _
    rw [hcard xs, hcard ys]
    let fEmb : Fin xs.length ↪ Fin ys.length := ⟨f, hfinj⟩
    have hsub : (Finset.univ.filter (fun i : Fin xs.length => xs.get i = a)).map fEmb ⊆
        Finset.univ.filter (fun j : Fin ys.length => ys.get j = a) := by
      intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by change ys.get (f i) = a; rw [← hf i]; exact hi.2⟩
    calc (Finset.univ.filter (fun i : Fin xs.length => xs.get i = a)).card
        = ((Finset.univ.filter (fun i : Fin xs.length => xs.get i = a)).map fEmb).card :=
          (Finset.card_map fEmb).symm
      _ ≤ (Finset.univ.filter (fun j : Fin ys.length => ys.get j = a)).card :=
          Finset.card_le_card hsub
  · intro hcnt
    induction xs generalizing ys with
    | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | cons x rest ih =>
      have hxpos : 0 < ys.count x := by
        have h := hcnt x
        rw [List.count_cons_self] at h
        omega
      have hxmem : x ∈ ys := List.count_pos_iff.mp hxpos
      obtain ⟨ys₁, ys₂, rfl⟩ := List.append_of_mem hxmem
      have hcnt' : ∀ a : α, rest.count a ≤ (ys₁ ++ ys₂).count a := by
        intro a
        have h := hcnt a
        rw [List.count_cons, List.count_append, List.count_cons] at h
        rw [List.count_append]
        by_cases hax : a = x
        · subst hax; simp at h; omega
        · simp [beq_false_of_ne (Ne.symm hax)] at h; omega
      obtain ⟨f, hfinj, hf⟩ := ih hcnt'
      let liftIdx : Fin (ys₁ ++ ys₂).length → Fin (ys₁ ++ x :: ys₂).length := fun j =>
        if hlt : j.1 < ys₁.length then
          ⟨j.1, by simp only [List.length_append, List.length_cons]; omega⟩
        else
          ⟨j.1 + 1, by
            have := j.2; simp only [List.length_append] at this
            simp only [List.length_append, List.length_cons]; omega⟩
      have hlift_inj : Function.Injective liftIdx := by
        intro j₁ j₂ hEq
        have hv := congrArg Fin.val hEq
        by_cases h1 : j₁.1 < ys₁.length <;> by_cases h2 : j₂.1 < ys₁.length
        · simp only [liftIdx, h1, h2, ↓reduceDIte] at hv; exact Fin.ext hv
        · simp only [liftIdx, h1, h2, ↓reduceDIte] at hv; omega
        · simp only [liftIdx, h1, h2, ↓reduceDIte] at hv; omega
        · simp only [liftIdx, h1, h2, ↓reduceDIte] at hv; exact Fin.ext (by omega)
      have hlift_ne : ∀ j, liftIdx j ≠ ⟨ys₁.length, by simp⟩ := by
        intro j hEq
        have hv := congrArg Fin.val hEq
        by_cases h1 : j.1 < ys₁.length <;> simp only [liftIdx, h1, ↓reduceDIte] at hv <;> omega
      have hlift_get : ∀ j, (ys₁ ++ x :: ys₂).get (liftIdx j) = (ys₁ ++ ys₂).get j := by
        intro j
        by_cases h1 : j.1 < ys₁.length
        · simp only [liftIdx, h1, ↓reduceDIte, List.get_eq_getElem]
          rw [List.getElem_append_left h1, List.getElem_append_left h1]
        · simp only [liftIdx, h1, ↓reduceDIte, List.get_eq_getElem]
          have hge : ys₁.length ≤ j.1 := by omega
          rw [List.getElem_append_right (by omega), List.getElem_append_right hge]
          have hsub : j.1 + 1 - ys₁.length = (j.1 - ys₁.length) + 1 := by omega
          simp only [hsub, List.getElem_cons_succ]
      refine ⟨fun i => Fin.cases ⟨ys₁.length, by simp⟩ (fun j => liftIdx (f j)) i, ?_, ?_⟩
      · intro i₁ i₂ hEq
        cases i₁ using Fin.cases with
        | zero =>
          cases i₂ using Fin.cases with
          | zero => rfl
          | succ j₂ => exact False.elim (hlift_ne (f j₂) hEq.symm)
        | succ j₁ =>
          cases i₂ using Fin.cases with
          | zero => exact False.elim (hlift_ne (f j₁) hEq)
          | succ j₂ => exact congrArg Fin.succ (hfinj (hlift_inj hEq))
      · intro i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, List.get_eq_getElem]
          rw [List.getElem_append_right le_rfl]
          simp
        | succ j =>
          simp only [Fin.cases_succ]
          rw [hlift_get]
          exact hf j

/-- Multiset difference of finite lists (`R.foldl List.erase T`): subtracts one copy of each
element of `R` from `T`. -/
def listDiff {α : Type} [DecidableEq α] (T R : List α) : List α :=
  R.foldl List.erase T

/-- Exact element multiplicity of `listDiff T R`: `count a (listDiff T R) = count a T - count a R`. -/
theorem listDiff_count {α : Type} [DecidableEq α] (T R : List α) (a : α) :
    (listDiff T R).count a = T.count a - R.count a := by
  unfold listDiff
  induction R generalizing T with
  | nil => simp
  | cons r rest ih =>
    rw [List.foldl_cons, ih, List.count_erase, List.count_cons]
    by_cases har : r = a
    · subst har; simp; omega
    · simp [beq_false_of_ne har]

/-- `listDiff T R` is the minimal multiset context making `MultisetEmb Eq T (R ++ ctx)` hold. -/
theorem multisetEmb_eq_append_iff_listDiff {α : Type} [DecidableEq α] (T R ctx : List α) :
    MultisetEmb Eq T (R ++ ctx) ↔ MultisetEmb Eq (listDiff T R) ctx := by
  rw [multisetEmb_eq_iff_count_le, multisetEmb_eq_iff_count_le]
  constructor
  · intro h a
    have ha := h a
    rw [List.count_append] at ha
    rw [listDiff_count]
    omega
  · intro h a
    have ha := h a
    rw [listDiff_count] at ha
    rw [List.count_append]
    omega

/-- A list permutation `xs.Perm ys` yields an index bijection preserving elements. -/
private theorem perm_exists_equiv {α : Type} {xs ys : List α} (hp : xs.Perm ys) :
    ∃ e : Fin xs.length ≃ Fin ys.length, ∀ i : Fin xs.length, xs.get i = ys.get (e i) := by
  induction hp with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    let e' : Fin (_ + 1) ≃ Fin (_ + 1) :=
      { toFun := fun i => Fin.cases 0 (fun j => (e j).succ) i
        invFun := fun i => Fin.cases 0 (fun j => (e.symm j).succ) i
        left_inv := fun i => by cases i using Fin.cases <;> simp
        right_inv := fun i => by cases i using Fin.cases <;> simp }
    exact ⟨e', fun i => by cases i using Fin.cases with | zero => rfl | succ j => exact he j⟩
  | swap x y l =>
    let sw : Fin (y :: x :: l).length → Fin (x :: y :: l).length := fun i =>
      if i.1 = 0 then ⟨1, by simp⟩
      else if i.1 = 1 then ⟨0, by simp⟩
      else ⟨i.1, by simpa using i.2⟩
    let swInv : Fin (x :: y :: l).length → Fin (y :: x :: l).length := fun i =>
      if i.1 = 0 then ⟨1, by simp⟩
      else if i.1 = 1 then ⟨0, by simp⟩
      else ⟨i.1, by simpa using i.2⟩
    refine ⟨⟨sw, swInv, ?_, ?_⟩, ?_⟩
    · rintro ⟨n, hn⟩
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ r => exact Fin.ext (by simp [sw, swInv])
    · rintro ⟨n, hn⟩
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ r => exact Fin.ext (by simp [sw, swInv])
    · rintro ⟨n, hn⟩
      cases n with
      | zero => rfl
      | succ m =>
        cases m with
        | zero => rfl
        | succ r => rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₁ i).trans (he₂ (e₁ i))⟩

/-- A list permutation `xs.Perm ys` lifts `MultisetEmb R ys zs` to `MultisetEmb R xs zs`. -/
theorem multisetEmb_of_perm_left {α : Type} {R : α → α → Prop}
    {xs ys zs : List α} (hp : xs.Perm ys) (h : MultisetEmb R ys zs) : MultisetEmb R xs zs := by
  obtain ⟨e, he⟩ := perm_exists_equiv hp
  obtain ⟨f, hfinj, hf⟩ := h
  exact ⟨f ∘ e, hfinj.comp e.injective, fun i => by rw [he i]; exact hf (e i)⟩

/-- Elements of `xs` selected by a Boolean mask `mask : Fin xs.length → Bool` (`mask i = b`). -/
def maskSelect {α : Type} (xs : List α) (mask : Fin xs.length → Bool) (b : Bool) : List α :=
  ((List.finRange xs.length).filter (fun i => mask i == b)).map xs.get

/-- Every list is a permutation of its `true`-masked and `false`-masked parts concatenated. -/
private theorem perm_maskSelect_append {α : Type} (xs : List α) (mask : Fin xs.length → Bool) :
    xs.Perm (maskSelect xs mask true ++ maskSelect xs mask false) := by
  unfold maskSelect
  rw [← List.map_append]
  have hxs : xs = (List.finRange xs.length).map xs.get := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  conv => lhs; rw [hxs]
  apply List.Perm.map
  have hpart : ∀ (l : List (Fin xs.length)),
      l.Perm (l.filter (fun i => mask i == true) ++ l.filter (fun i => mask i == false)) := by
    intro l
    induction l with
    | nil => exact List.Perm.nil
    | cons a rest ih =>
      cases hma : mask a
      · simp only [List.filter_cons, hma, beq_self_eq_true, ↓reduceIte]
        exact (ih.cons a).trans (List.perm_middle.symm)
      · simp only [List.filter_cons, hma, beq_self_eq_true, ↓reduceIte, List.cons_append]
        exact ih.cons a
  exact hpart (List.finRange xs.length)

/-- Splitting a multiset embedding into `ys ++ zs` induces matching embeddings of the `true`-masked
elements into `ys` and the `false`-masked elements into `zs`. -/
private theorem multisetEmb_append_split {α : Type} {R : α → α → Prop}
    {xs ys zs : List α} (h : MultisetEmb R xs (ys ++ zs)) :
    ∃ mask : Fin xs.length → Bool,
      MultisetEmb R (maskSelect xs mask true) ys ∧
      MultisetEmb R (maskSelect xs mask false) zs := by
  obtain ⟨f, hfinj, hf⟩ := h
  let mask : Fin xs.length → Bool := fun i => decide ((f i).1 < ys.length)
  refine ⟨mask, ?_, ?_⟩
  · let idxL := (List.finRange xs.length).filter (fun i => mask i == true)
    have hnodup : idxL.Nodup := (List.nodup_finRange xs.length).filter _
    have hlen : (maskSelect xs mask true).length = idxL.length := List.length_map _
    have hlt_all : ∀ j : Fin idxL.length, (f (idxL.get j)).1 < ys.length := by
      intro j
      have hmem : idxL.get j ∈ idxL := List.get_mem idxL j
      have hfilt := (List.mem_filter.mp hmem).2
      simpa [mask] using hfilt
    refine ⟨fun j => ⟨(f (idxL.get ⟨j.1, hlen ▸ j.2⟩)).1, hlt_all ⟨j.1, hlen ▸ j.2⟩⟩, ?_, ?_⟩
    · intro j₁ j₂ hEq
      have hv : (f (idxL.get ⟨j₁.1, hlen ▸ j₁.2⟩)).1 = (f (idxL.get ⟨j₂.1, hlen ▸ j₂.2⟩)).1 :=
        by simpa using congrArg Fin.val hEq
      have hidx : idxL.get ⟨j₁.1, hlen ▸ j₁.2⟩ = idxL.get ⟨j₂.1, hlen ▸ j₂.2⟩ :=
        hfinj (Fin.ext hv)
      have hj : (⟨j₁.1, hlen ▸ j₁.2⟩ : Fin idxL.length) = ⟨j₂.1, hlen ▸ j₂.2⟩ :=
        (List.Nodup.get_inj_iff hnodup).mp hidx
      exact Fin.ext (by simpa using congrArg Fin.val hj)
    · intro j
      let k : Fin idxL.length := ⟨j.1, hlen ▸ j.2⟩
      have h1 : (maskSelect xs mask true).get j = xs.get (idxL.get k) := by
        simp only [maskSelect, List.get_eq_getElem]
        exact List.getElem_map (f := xs.get)
      have h2 : ys.get ⟨(f (idxL.get k)).1, hlt_all k⟩ = (ys ++ zs).get (f (idxL.get k)) := by
        simp only [List.get_eq_getElem]
        exact (List.getElem_append_left (hlt_all k)).symm
      rw [h1, h2]
      exact hf (idxL.get k)
  · let idxR := (List.finRange xs.length).filter (fun i => mask i == false)
    have hnodup : idxR.Nodup := (List.nodup_finRange xs.length).filter _
    have hlen : (maskSelect xs mask false).length = idxR.length := List.length_map _
    have hge_all : ∀ j : Fin idxR.length, ys.length ≤ (f (idxR.get j)).1 := by
      intro j
      have hmem : idxR.get j ∈ idxR := List.get_mem idxR j
      have hfilt := (List.mem_filter.mp hmem).2
      have hfalse : mask (idxR.get j) = false := by simpa using hfilt
      have hnot : ¬ (f (idxR.get j)).1 < ys.length := by simpa [mask] using hfalse
      omega
    have hsub_lt : ∀ j : Fin idxR.length, (f (idxR.get j)).1 - ys.length < zs.length := by
      intro j
      have h2 := (f (idxR.get j)).2
      simp only [List.length_append] at h2
      have := hge_all j
      omega
    refine ⟨fun j =>
      ⟨(f (idxR.get ⟨j.1, hlen ▸ j.2⟩)).1 - ys.length, hsub_lt ⟨j.1, hlen ▸ j.2⟩⟩, ?_, ?_⟩
    · intro j₁ j₂ hEq
      have hv : (f (idxR.get ⟨j₁.1, hlen ▸ j₁.2⟩)).1 - ys.length =
          (f (idxR.get ⟨j₂.1, hlen ▸ j₂.2⟩)).1 - ys.length := by simpa using congrArg Fin.val hEq
      have h1 := hge_all ⟨j₁.1, hlen ▸ j₁.2⟩
      have h2 := hge_all ⟨j₂.1, hlen ▸ j₂.2⟩
      have hidx : idxR.get ⟨j₁.1, hlen ▸ j₁.2⟩ = idxR.get ⟨j₂.1, hlen ▸ j₂.2⟩ :=
        hfinj (Fin.ext (by omega))
      have hj : (⟨j₁.1, hlen ▸ j₁.2⟩ : Fin idxR.length) = ⟨j₂.1, hlen ▸ j₂.2⟩ :=
        (List.Nodup.get_inj_iff hnodup).mp hidx
      exact Fin.ext (by simpa using congrArg Fin.val hj)
    · intro j
      let k : Fin idxR.length := ⟨j.1, hlen ▸ j.2⟩
      have h1 : (maskSelect xs mask false).get j = xs.get (idxR.get k) := by
        simp only [maskSelect, List.get_eq_getElem]
        exact List.getElem_map (f := xs.get)
      have h2 : zs.get ⟨(f (idxR.get k)).1 - ys.length, hsub_lt k⟩ =
          (ys ++ zs).get (f (idxR.get k)) := by
        simp only [List.get_eq_getElem]
        exact (List.getElem_append_right (hge_all k)).symm
      rw [h1, h2]
      exact hf (idxR.get k)

/-- Finite computable set of minimal parallel contexts `ctx` such that `NestedEmb T (nestedPar R ctx)`. -/
def minimalContexts {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → NestedForest Alph k → NestedForest Alph k → Finset (NestedForest Alph k)
  | 0, T, R => {listDiff T R}
  | k + 1, (sT, cT), (sR, cR) =>
    ((Finset.univ : Finset (Fin cT.length → Bool)).filter (fun mask =>
      MultisetEmb (@NestedEmb Alph k) (maskSelect cT mask true) cR)).image
      (fun mask => (listDiff sT sR, maskSelect cT mask false))

/-- Soundness and completeness of `minimalContexts T R`: every emitted context satisfies
`NestedEmb T (nestedPar R ctx)`, and every valid context dominates some emitted context. -/
theorem minimalContexts_spec {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → (T R : NestedForest Alph k) →
    (∀ ctx ∈ minimalContexts T R, NestedEmb T (nestedPar R ctx)) ∧
    (∀ ctx : NestedForest Alph k, NestedEmb T (nestedPar R ctx) →
      ∃ ctx₀ ∈ minimalContexts T R, NestedEmb ctx₀ ctx)
  | 0, T, R => by
    constructor
    · intro ctx hctx
      rw [minimalContexts, Finset.mem_singleton] at hctx
      subst hctx
      exact (multisetEmb_eq_append_iff_listDiff T R (listDiff T R)).mpr (multisetEmb_refl (fun _ => rfl) _)
    · intro ctx hEmb
      exact ⟨listDiff T R, Finset.mem_singleton_self _,
        (multisetEmb_eq_append_iff_listDiff T R ctx).mp hEmb⟩
  | k + 1, (sT, cT), (sR, cR) => by
    constructor
    · intro ctx hctx
      simp only [minimalContexts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hctx
      obtain ⟨mask, hmask, rfl⟩ := hctx
      refine ⟨(multisetEmb_eq_append_iff_listDiff sT sR (listDiff sT sR)).mpr
        (multisetEmb_refl (fun _ => rfl) _), ?_⟩
      exact multisetEmb_of_perm_left (perm_maskSelect_append cT mask)
        (multisetEmb_append_congr hmask (multisetEmb_refl (fun x => nestedEmb_refl (k := k) x) _))
    · rintro ⟨sC, cC⟩ ⟨hs, hc⟩
      obtain ⟨mask, hmTrue, hmFalse⟩ := multisetEmb_append_split hc
      refine ⟨(listDiff sT sR, maskSelect cT mask false), ?_, ?_⟩
      · simp only [minimalContexts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨mask, hmTrue, rfl⟩
      · exact ⟨(multisetEmb_eq_append_iff_listDiff sT sR sC).mp hs, hmFalse⟩

/-- Helper characterizing membership in a right fold of finite-set unions. -/
private theorem mem_foldr_union {α β : Type} [DecidableEq β] (g : α → Finset β)
    (init : Finset β) (l : List α) (x : β) :
    x ∈ l.foldr (fun r acc => acc ∪ g r) init ↔ x ∈ init ∨ ∃ r ∈ l, x ∈ g r := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro ((h | ⟨r, hr, hx⟩) | hx)
      · exact Or.inl h
      · exact Or.inr ⟨r, Or.inr hr, hx⟩
      · exact Or.inr ⟨a, Or.inl rfl, hx⟩
    · rintro (h | ⟨r, rfl | hr, hx⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inr hx
      · exact Or.inl (Or.inr ⟨r, hr, hx⟩)

/-- Effective finite predecessor basis `DepthKPiSystem.predBasis` for a depth-`k` `π`-forest
transition system (Meyer 2008 + Finkel & Schnoebelen 2001). -/
def _root_.PNP.DepthBoundedPiCalculusCore.DepthKPiSystem.predBasis {Alph : Type} [DecidableEq Alph]
    {k : ℕ} (sys : DepthKPiSystem Alph k) (T : NestedForest Alph k) :
    Finset (NestedForest Alph k) :=
  sys.rules.foldr
    (fun r acc => acc ∪ (minimalContexts T r.rhs).image (fun ctx => nestedPar r.lhs ctx)) {T}

/-- **Effective Predecessor Basis Theorem (`DepthKPiSystem.hasPredBasis`):**
`DepthKPiSystem.predBasis` satisfies `WSTS.HasPredBasis` for `sys.toWSTS`. -/
theorem _root_.PNP.DepthBoundedPiCalculusCore.DepthKPiSystem.hasPredBasis {Alph : Type}
    [Finite Alph] [DecidableEq Alph] {k : ℕ} (sys : DepthKPiSystem Alph k) :
    sys.toWSTS.HasPredBasis sys.predBasis := by
  intro T F
  constructor
  · rintro ⟨b, hb, hbF⟩
    rw [DepthKPiSystem.predBasis, mem_foldr_union, Finset.mem_singleton] at hb
    rcases hb with rfl | ⟨r, hr, hctx⟩
    · exact ⟨b, Or.inl rfl, hbF⟩
    · rw [Finset.mem_image] at hctx
      obtain ⟨ctx, hctxMem, rfl⟩ := hctx
      have hTcov : NestedEmb T (nestedPar r.rhs ctx) := (minimalContexts_spec T r.rhs).1 ctx hctxMem
      refine ⟨nestedPar r.lhs ctx, Or.inr ⟨nestedPar r.rhs ctx, ⟨T, rfl, hTcov⟩,
        ⟨r, hr, ctx, nestedEmb_refl _, rfl⟩⟩, hbF⟩
  · rintro ⟨F₀, hF₀mem, hF₀F⟩
    rcases hF₀mem with hself | ⟨F', ⟨T', hT', hTF'⟩, ⟨r, hr, ctx, hctx, rfl⟩⟩
    · rw [Set.mem_singleton_iff] at hself
      rw [hself] at hF₀F
      refine ⟨T, ?_, hF₀F⟩
      rw [DepthKPiSystem.predBasis, mem_foldr_union]
      exact Or.inl (Finset.mem_singleton_self T)
    · rw [Set.mem_singleton_iff] at hT'
      rw [hT'] at hTF'
      obtain ⟨ctx₀, hctx₀Mem, hctx₀Le⟩ := (minimalContexts_spec T r.rhs).2 ctx hTF'
      refine ⟨nestedPar r.lhs ctx₀, ?_, ?_⟩
      · rw [DepthKPiSystem.predBasis, mem_foldr_union]
        exact Or.inr ⟨r, hr, Finset.mem_image.mpr ⟨ctx₀, hctx₀Mem, rfl⟩⟩
      · exact nestedEmb_trans
          (nestedPar_mono (nestedEmb_refl r.lhs) hctx₀Le)
          (nestedEmb_trans hctx hF₀F)

/-- **Unconditional Depth-`k` Coverability Decidability (Meyer 2008 + Finkel & Schnoebelen 2001):**
Coverability in every finite-alphabet depth-`k` `π`-calculus restriction-forest system is
constructively decidable via `PNP.WSTSBackwardCoverability.canCover_decidable`. -/
def _root_.PNP.DepthBoundedPiCalculusCore.DepthKPiSystem.coverability_decidable {Alph : Type}
    [Finite Alph] [DecidableEq Alph] {k : ℕ}
    (sys : DepthKPiSystem Alph k) (s t : NestedForest Alph k) :
    Decidable (WSTS.CanCover sys.Step s t) :=
  canCover_decidable sys.toWSTS sys.hasPredBasis s t

/-! ## Section 2: Wies–Zufferey–Henzinger (*FoSSaCS* '10) Nested-Multiset Tree Ideals -/

/-- Addition on `ℕ_ω = ℕ ∪ {ω}` extending natural addition with absorbing `ω`. -/
def omegaAdd : NatOmega → NatOmega → NatOmega
  | .fin a, .fin b => .fin (a + b)
  | _, .omega => .omega
  | .omega, _ => .omega

/-- Monotonicity of `omegaAdd` in both arguments. -/
theorem omegaAdd_mono {x₁ x₂ y₁ y₂ : NatOmega} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) :
    omegaAdd x₁ y₁ ≤ omegaAdd x₂ y₂ := by
  cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;>
    simp only [omegaAdd] <;>
    try exact trivial
  · exact Nat.add_le_add hx hy
  · cases hy
  · cases hx
  · cases hx

/-- Lifting finite addition into `omegaAdd`. -/
theorem fin_add_le_omegaAdd {a b : ℕ} {x y : NatOmega}
    (ha : NatOmega.fin a ≤ x) (hb : NatOmega.fin b ≤ y) :
    NatOmega.fin (a + b) ≤ omegaAdd x y :=
  omegaAdd_mono ha hb

/-- **Wies–Zufferey–Henzinger (*FoSSaCS* '10) Depth-`k` Nested-Multiset Tree Ideals
(`NestedIdeal Alph k`):**
- At depth `0`: a Karp–Miller `ℕ_ω`-marking `Alph → NatOmega` bounding leaf multiplicities.
- At depth `k + 1`: a triple `(leaf, exact, omega)` combining a top-level `ℕ_ω`-marking `leaf`,
  a finite multiset `exact` of single-copy child sub-ideals, and a finite list `omega` of
  `ω`-replicated child sub-ideals (each instantiable arbitrarily many times). -/
@[reducible] def NestedIdeal (Alph : Type) : ℕ → Type
  | 0 => Alph → NatOmega
  | k + 1 => (Alph → NatOmega) × List (NestedIdeal Alph k) × List (NestedIdeal Alph k)

/-- Denotation of a depth-`k` tree ideal `I : NestedIdeal Alph k` as a subset of
`NestedForest Alph k`. -/
def NestedIdeal.denotes {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → NestedIdeal Alph k → Set (NestedForest Alph k)
  | 0, I => {xs | ∀ a : Alph, NatOmega.fin (xs.count a) ≤ I a}
  | k + 1, (leaf, exact, omega) =>
    {F | (∀ a : Alph, NatOmega.fin (F.1.count a) ≤ leaf a) ∧
      ∃ m : Fin F.2.length → Option (Fin exact.length),
        (∀ i j e, m i = some e → m j = some e → i = j) ∧
        (∀ i e, m i = some e → F.2.get i ∈ NestedIdeal.denotes (k := k) (exact.get e)) ∧
        (∀ i, m i = none → ∃ J ∈ omega, F.2.get i ∈ NestedIdeal.denotes (k := k) J)}

/-- Canonical empty depth-`k` forest (minimum element under `NestedEmb`). -/
def nestedEmpty {Alph : Type} : {k : ℕ} → NestedForest Alph k
  | 0 => []
  | _ + 1 => ([], [])

/-- `nestedEmpty` embeds into every depth-`k` forest. -/
theorem nestedEmpty_le {Alph : Type} : {k : ℕ} → (F : NestedForest Alph k) → NestedEmb nestedEmpty F
  | 0, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | _ + 1, (_, _) =>
    ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
     ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩⟩

/-- `nestedEmpty` belongs to the denotation of every depth-`k` tree ideal. -/
theorem nestedEmpty_mem_denotes {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → (I : NestedIdeal Alph k) → nestedEmpty ∈ NestedIdeal.denotes I
  | 0, I => fun a => by
    change NatOmega.fin (([] : List Alph).count a) ≤ I a
    cases I a with
    | fin n => exact Nat.zero_le n
    | omega => trivial
  | _ + 1, (leaf, _, _) => by
    refine ⟨fun a => ?_, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    change NatOmega.fin (([] : List Alph).count a) ≤ leaf a
    cases leaf a with
    | fin n => exact Nat.zero_le n
    | omega => trivial

/-- Every depth-`k` tree ideal has nonempty denotation. -/
theorem NestedIdeal.denotes_nonempty {Alph : Type} [DecidableEq Alph] {k : ℕ}
    (I : NestedIdeal Alph k) : (NestedIdeal.denotes I).Nonempty :=
  ⟨nestedEmpty, nestedEmpty_mem_denotes I⟩

/-- **Downward Closure (`NestedIdeal.denotes_isLowerSet`):**
The denotation of every depth-`k` tree ideal is downward closed under `NestedEmb`. -/
theorem NestedIdeal.denotes_isLowerSet {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → (I : NestedIdeal Alph k) → IsLowerSet (NestedIdeal.denotes I)
  | 0, I => fun ys xs hEmb hys a => by
    have hcnt : NatOmega.fin (xs.count a) ≤ NatOmega.fin (ys.count a) :=
      multisetEmb_eq_iff_count_le.mp hEmb a
    exact le_trans hcnt (hys a)
  | k + 1, (leaf, exact, omega) => by
    rintro ⟨s₂, c₂⟩ ⟨s₁, c₁⟩ ⟨hs, ⟨f, hfinj, hf⟩⟩ ⟨hleaf, m, hminj, hmsome, hmnone⟩
    refine ⟨fun a => le_trans (show NatOmega.fin (s₁.count a) ≤ NatOmega.fin (s₂.count a) from
        multisetEmb_eq_iff_count_le.mp hs a) (hleaf a),
      fun i => m (f i), ?_, ?_, ?_⟩
    · intro i j e hi hj
      exact hfinj (hminj (f i) (f j) e hi hj)
    · intro i e hi
      exact NestedIdeal.denotes_isLowerSet (k := k) (exact.get e) (hf i) (hmsome (f i) e hi)
    · intro i hi
      obtain ⟨J, hJmem, hJden⟩ := hmnone (f i) hi
      exact ⟨J, hJmem, NestedIdeal.denotes_isLowerSet (k := k) J (hf i) hJden⟩

/-- Construct a finite list over `[Fintype Alph]` whose count of every `a : Alph` equals `f a`. -/
noncomputable def listOfCount {Alph : Type} [Fintype Alph] (f : Alph → ℕ) : List Alph :=
  Finset.univ.toList.flatMap (fun b => List.replicate (f b) b)

/-- Helper: counting occurrences of `a` inside a `flatMap` of `List.replicate` over a `Nodup` list. -/
private theorem count_flatMap_replicate_nodup {α : Type} [DecidableEq α]
    (f : α → ℕ) (a : α) : (l : List α) → l.Nodup →
    (l.flatMap (fun b => List.replicate (f b) b)).count a = if a ∈ l then f a else 0
  | [], _ => by simp
  | x :: rest, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.count_append, count_flatMap_replicate_nodup f a rest hnd.2]
    by_cases hax : a = x
    · subst hax
      simp [hnd.1]
    · have h0 : (List.replicate (f x) x).count a = 0 := by
        rw [List.count_replicate]; simp [Ne.symm hax]
      rw [h0, Nat.zero_add]
      simp [hax]

/-- Exact multiplicity identity: `(listOfCount f).count a = f a`. -/
theorem listOfCount_count {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (f : Alph → ℕ) (a : Alph) : (listOfCount f).count a = f a := by
  unfold listOfCount
  rw [count_flatMap_replicate_nodup f a Finset.univ.toList (Finset.nodup_toList _)]
  simp

/-- **Directedness (`NestedIdeal.denotes_directed`):**
Over any finite alphabet, the denotation of every depth-`k` tree ideal is directed under
`NestedEmb`, confirming that every `NestedIdeal Alph k` denotes a genuine order-theoretic ideal. -/
theorem NestedIdeal.denotes_directed {Alph : Type} [Fintype Alph] [DecidableEq Alph] :
    {k : ℕ} → (I : NestedIdeal Alph k) → DirectedOn (· ≤ ·) (NestedIdeal.denotes I)
  | 0, I => by
    intro xs hxs ys hys
    let zs : List Alph := listOfCount (fun a => max (xs.count a) (ys.count a))
    refine ⟨zs, fun a => ?_, ?_, ?_⟩
    · rw [listOfCount_count]
      rcases le_total (xs.count a) (ys.count a) with hle | hle
      · rw [max_eq_right hle]; exact hys a
      · rw [max_eq_left hle]; exact hxs a
    · exact multisetEmb_eq_iff_count_le.mpr (fun a => by rw [listOfCount_count]; exact le_max_left _ _)
    · exact multisetEmb_eq_iff_count_le.mpr (fun a => by rw [listOfCount_count]; exact le_max_right _ _)
  | k + 1, (leaf, exact, omega) => by
    classical
    rintro ⟨s₁, c₁⟩ ⟨hleaf₁, m₁, hminj₁, hmsome₁, hmnone₁⟩
      ⟨s₂, c₂⟩ ⟨hleaf₂, m₂, hminj₂, hmsome₂, hmnone₂⟩
    let s₃ : List Alph := listOfCount (fun a => max (s₁.count a) (s₂.count a))
    have hs₃_leaf : ∀ a, NatOmega.fin (s₃.count a) ≤ leaf a := fun a => by
      rw [listOfCount_count]
      rcases le_total (s₁.count a) (s₂.count a) with hle | hle
      · rw [max_eq_right hle]; exact hleaf₂ a
      · rw [max_eq_left hle]; exact hleaf₁ a
    have hs₁₃ : MultisetEmb Eq s₁ s₃ :=
      multisetEmb_eq_iff_count_le.mpr (fun a => by rw [listOfCount_count]; exact le_max_left _ _)
    have hs₂₃ : MultisetEmb Eq s₂ s₃ :=
      multisetEmb_eq_iff_count_le.mpr (fun a => by rw [listOfCount_count]; exact le_max_right _ _)
    have hex_slot : ∀ e : Fin exact.length,
        ∃ z : NestedForest Alph k, z ∈ NestedIdeal.denotes (k := k) (exact.get e) ∧
          (∀ i : Fin c₁.length, m₁ i = some e → NestedEmb (c₁.get i) z) ∧
          (∀ j : Fin c₂.length, m₂ j = some e → NestedEmb (c₂.get j) z) := by
      intro e
      by_cases h1 : ∃ i : Fin c₁.length, m₁ i = some e
      · obtain ⟨i₀, hi₀⟩ := h1
        by_cases h2 : ∃ j : Fin c₂.length, m₂ j = some e
        · obtain ⟨j₀, hj₀⟩ := h2
          obtain ⟨z, hzden, hiz, hjz⟩ :=
            NestedIdeal.denotes_directed (k := k) (exact.get e)
              (c₁.get i₀) (hmsome₁ i₀ e hi₀) (c₂.get j₀) (hmsome₂ j₀ e hj₀)
          refine ⟨z, hzden, fun i hi => ?_, fun j hj => ?_⟩
          · rw [hminj₁ i i₀ e hi hi₀]; exact hiz
          · rw [hminj₂ j j₀ e hj hj₀]; exact hjz
        · refine ⟨c₁.get i₀, hmsome₁ i₀ e hi₀, fun i hi => ?_, fun j hj => (h2 ⟨j, hj⟩).elim⟩
          rw [hminj₁ i i₀ e hi hi₀]; exact nestedEmb_refl _
      · by_cases h2 : ∃ j : Fin c₂.length, m₂ j = some e
        · obtain ⟨j₀, hj₀⟩ := h2
          refine ⟨c₂.get j₀, hmsome₂ j₀ e hj₀, fun i hi => (h1 ⟨i, hi⟩).elim, fun j hj => ?_⟩
          rw [hminj₂ j j₀ e hj hj₀]; exact nestedEmb_refl _
        · exact ⟨nestedEmpty, nestedEmpty_mem_denotes (exact.get e),
            fun i hi => (h1 ⟨i, hi⟩).elim, fun j hj => (h2 ⟨j, hj⟩).elim⟩
    let exList : List (NestedForest Alph k) :=
      (List.finRange exact.length).map (fun e => Classical.choose (hex_slot e))
    let omIdx₁ : List (Fin c₁.length) := (List.finRange c₁.length).filter (fun i => (m₁ i).isNone)
    let omIdx₂ : List (Fin c₂.length) := (List.finRange c₂.length).filter (fun j => (m₂ j).isNone)
    let omList₁ : List (NestedForest Alph k) := omIdx₁.map c₁.get
    let omList₂ : List (NestedForest Alph k) := omIdx₂.map c₂.get
    let c₃ : List (NestedForest Alph k) := exList ++ omList₁ ++ omList₂
    have hexLen : exList.length = exact.length := by simp [exList]
    have homLen₁ : omList₁.length = omIdx₁.length := List.length_map _
    have homLen₂ : omList₂.length = omIdx₂.length := List.length_map _
    have hc₃Len : c₃.length = exact.length + omIdx₁.length + omIdx₂.length := by
      simp only [c₃, List.length_append, hexLen, homLen₁, homLen₂]
    refine ⟨(s₃, c₃), ⟨hs₃_leaf, ?_⟩, ⟨hs₁₃, ?_⟩, ⟨hs₂₃, ?_⟩⟩
    · let m₃ : Fin c₃.length → Option (Fin exact.length) := fun p =>
        if hp : p.1 < exact.length then some ⟨p.1, hp⟩ else none
      refine ⟨m₃, ?_, ?_, ?_⟩
      · intro p q e hp hq
        by_cases h1 : p.1 < exact.length <;> by_cases h2 : q.1 < exact.length <;>
          simp only [m₃, h1, h2, ↓reduceDIte] at hp hq
        · have heq : (⟨p.1, h1⟩ : Fin exact.length) = ⟨q.1, h2⟩ :=
            Option.some.inj (hp.trans hq.symm)
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · cases hq
        · cases hp
        · cases hp
      · intro p e hp
        by_cases h1 : p.1 < exact.length
        · simp only [m₃, h1, ↓reduceDIte, Option.some.injEq] at hp
          subst hp
          have hget : c₃.get p = exList.get ⟨p.1, hexLen.symm ▸ h1⟩ := by
            simp only [c₃, List.append_assoc, List.get_eq_getElem]
            rw [List.getElem_append_left (by omega)]
          rw [hget]
          simpa [exList] using (Classical.choose_spec (hex_slot ⟨p.1, h1⟩)).1
        · simp only [m₃, h1, ↓reduceDIte] at hp; cases hp
      · intro p hp
        have hge : exact.length ≤ p.1 := by
          by_contra hlt
          have h1 : p.1 < exact.length := Nat.lt_of_not_ge hlt
          simp only [m₃, h1, ↓reduceDIte] at hp; cases hp
        by_cases hmid : p.1 < exact.length + omIdx₁.length
        · have hsub : p.1 - exact.length < omIdx₁.length := by omega
          have hget : c₃.get p = omList₁.get ⟨p.1 - exact.length, homLen₁.symm ▸ hsub⟩ := by
            simp only [c₃, List.get_eq_getElem]
            rw [List.getElem_append_left (by simp [hexLen, homLen₁]; omega),
              List.getElem_append_right (by omega)]
            simp [hexLen]
          rw [hget]
          have hmem : omIdx₁.get ⟨p.1 - exact.length, hsub⟩ ∈ omIdx₁ := List.get_mem _ _
          have hnone : m₁ (omIdx₁.get ⟨p.1 - exact.length, hsub⟩) = none :=
            Option.isNone_iff_eq_none.mp (by simpa [omIdx₁] using (List.mem_filter.mp hmem).2)
          simpa [omList₁] using hmnone₁ _ hnone
        · have hp2 : p.1 < exact.length + omIdx₁.length + omIdx₂.length := hc₃Len ▸ p.2
          have hsub : p.1 - (exact.length + omIdx₁.length) < omIdx₂.length := by omega
          have hget : c₃.get p =
              omList₂.get ⟨p.1 - (exact.length + omIdx₁.length), homLen₂.symm ▸ hsub⟩ := by
            simp only [c₃, List.get_eq_getElem]
            rw [List.getElem_append_right (by simp [hexLen, homLen₁]; omega)]
            simp [hexLen, homLen₁]
          rw [hget]
          have hmem : omIdx₂.get ⟨p.1 - (exact.length + omIdx₁.length), hsub⟩ ∈ omIdx₂ :=
            List.get_mem _ _
          have hnone : m₂ (omIdx₂.get ⟨p.1 - (exact.length + omIdx₁.length), hsub⟩) = none :=
            Option.isNone_iff_eq_none.mp (by simpa [omIdx₂] using (List.mem_filter.mp hmem).2)
          simpa [omList₂] using hmnone₂ _ hnone
    · have hfind₁ : ∀ i : Fin c₁.length, m₁ i = none →
          ∃ r : Fin omIdx₁.length, omIdx₁.get r = i := fun i hi => by
        have hmem : i ∈ omIdx₁ := List.mem_filter.mpr ⟨List.mem_finRange i, by simp [hi]⟩
        obtain ⟨r, hr⟩ := List.get_of_mem hmem
        exact ⟨r, hr⟩
      let f₁ : Fin c₁.length → Fin c₃.length := fun i =>
        match hm : m₁ i with
        | some e => ⟨e.1, by rw [hc₃Len]; omega⟩
        | none =>
          let r := Classical.choose (hfind₁ i hm)
          ⟨exact.length + r.1, by rw [hc₃Len]; omega⟩
      refine ⟨f₁, ?_, ?_⟩
      · intro i j hEq
        have hv := congrArg Fin.val hEq
        dsimp only [f₁] at hv
        split at hv <;> split at hv
        · rename_i e₁ hi e₂ hj
          have he : e₁ = e₂ := Fin.ext (by simpa using hv)
          subst he; exact hminj₁ i j e₁ hi hj
        · rename_i e₁ _ _
          have := e₁.2; dsimp only at hv; omega
        · rename_i _ e₂ _
          have := e₂.2; dsimp only at hv; omega
        · rename_i hi hj
          dsimp only at hv
          have hr : Classical.choose (hfind₁ i hi) = Classical.choose (hfind₁ j hj) :=
            Fin.ext (by omega)
          rw [← Classical.choose_spec (hfind₁ i hi), ← Classical.choose_spec (hfind₁ j hj), hr]
      · intro i
        dsimp only [f₁]
        split
        · rename_i e hi
          have hget : c₃.get ⟨e.1, by rw [hc₃Len]; omega⟩ = exList.get ⟨e.1, hexLen.symm ▸ e.2⟩ := by
            simp only [c₃, List.append_assoc, List.get_eq_getElem]
            rw [List.getElem_append_left (by omega)]
          rw [hget]
          simpa [exList] using (Classical.choose_spec (hex_slot e)).2.1 i hi
        · rename_i hi
          let r := Classical.choose (hfind₁ i hi)
          have hrspec : omIdx₁.get r = i := Classical.choose_spec (hfind₁ i hi)
          have hget : c₃.get ⟨exact.length + r.1, by rw [hc₃Len]; omega⟩ = c₁.get i := by
            simp only [c₃, List.get_eq_getElem]
            rw [List.getElem_append_left (by simp only [List.length_append, hexLen, homLen₁]; omega),
              List.getElem_append_right (by omega)]
            simp [hexLen, omList₁, ← hrspec]
          rw [hget]
          exact nestedEmb_refl _
    · have hfind₂ : ∀ j : Fin c₂.length, m₂ j = none →
          ∃ r : Fin omIdx₂.length, omIdx₂.get r = j := fun j hj => by
        have hmem : j ∈ omIdx₂ := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj]⟩
        obtain ⟨r, hr⟩ := List.get_of_mem hmem
        exact ⟨r, hr⟩
      let f₂ : Fin c₂.length → Fin c₃.length := fun j =>
        match hm : m₂ j with
        | some e => ⟨e.1, by rw [hc₃Len]; omega⟩
        | none =>
          let r := Classical.choose (hfind₂ j hm)
          ⟨exact.length + omIdx₁.length + r.1, by rw [hc₃Len]; omega⟩
      refine ⟨f₂, ?_, ?_⟩
      · intro i j hEq
        have hv := congrArg Fin.val hEq
        dsimp only [f₂] at hv
        split at hv <;> split at hv
        · rename_i e₁ hi e₂ hj
          have he : e₁ = e₂ := Fin.ext (by simpa using hv)
          subst he; exact hminj₂ i j e₁ hi hj
        · rename_i e₁ _ _
          have := e₁.2; dsimp only at hv; omega
        · rename_i _ e₂ _
          have := e₂.2; dsimp only at hv; omega
        · rename_i hi hj
          dsimp only at hv
          have hr : Classical.choose (hfind₂ i hi) = Classical.choose (hfind₂ j hj) :=
            Fin.ext (by omega)
          rw [← Classical.choose_spec (hfind₂ i hi), ← Classical.choose_spec (hfind₂ j hj), hr]
      · intro j
        dsimp only [f₂]
        split
        · rename_i e hj
          have hget : c₃.get ⟨e.1, by rw [hc₃Len]; omega⟩ = exList.get ⟨e.1, hexLen.symm ▸ e.2⟩ := by
            simp only [c₃, List.append_assoc, List.get_eq_getElem]
            rw [List.getElem_append_left (by omega)]
          rw [hget]
          simpa [exList] using (Classical.choose_spec (hex_slot e)).2.2 j hj
        · rename_i hj
          let r := Classical.choose (hfind₂ j hj)
          have hrspec : omIdx₂.get r = j := Classical.choose_spec (hfind₂ j hj)
          have hget : c₃.get ⟨exact.length + omIdx₁.length + r.1, by rw [hc₃Len]; omega⟩ =
              c₂.get j := by
            simp only [c₃, List.get_eq_getElem]
            rw [List.getElem_append_right (by simp only [List.length_append, hexLen, homLen₁]; omega)]
            simp [hexLen, homLen₁, omList₂, ← hrspec]
          rw [hget]
          exact nestedEmb_refl _

/-- Bundled order-theoretic ideal theorem: every `NestedIdeal Alph k` denotes a nonempty,
downward-closed, directed subset of `(NestedForest Alph k, NestedEmb)`. -/
theorem NestedIdeal.isOrderIdeal {Alph : Type} [Fintype Alph] [DecidableEq Alph] {k : ℕ}
    (I : NestedIdeal Alph k) :
    (NestedIdeal.denotes I).Nonempty ∧
    IsLowerSet (NestedIdeal.denotes I) ∧
    DirectedOn (· ≤ ·) (NestedIdeal.denotes I) :=
  ⟨NestedIdeal.denotes_nonempty I, NestedIdeal.denotes_isLowerSet I, NestedIdeal.denotes_directed I⟩

/-- Principal tree ideal `↓{F}` generated by a single concrete depth-`k` forest `F`. -/
def principalIdeal {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → NestedForest Alph k → NestedIdeal Alph k
  | 0, xs => fun a => NatOmega.fin (xs.count a)
  | _ + 1, (s, cs) => (fun a => NatOmega.fin (s.count a), cs.map principalIdeal, [])

/-- Exact characterization of principal ideals: `F ∈ (principalIdeal G).denotes ↔ NestedEmb F G`. -/
theorem mem_denotes_principalIdeal_iff {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → (F G : NestedForest Alph k) →
    F ∈ NestedIdeal.denotes (principalIdeal G) ↔ NestedEmb F G
  | 0, xs, ys => by
    change (∀ a, xs.count a ≤ ys.count a) ↔ MultisetEmb Eq xs ys
    exact multisetEmb_eq_iff_count_le.symm
  | k + 1, (s₁, c₁), (s₂, c₂) => by
    constructor
    · rintro ⟨hleaf, m, hminj, hmsome, hmnone⟩
      refine ⟨multisetEmb_eq_iff_count_le.mpr hleaf, ?_⟩
      have hsome : ∀ i : Fin c₁.length, ∃ e : Fin (c₂.map principalIdeal).length, m i = some e := by
        intro i
        cases hm : m i with
        | some e => exact ⟨e, rfl⟩
        | none =>
          obtain ⟨J, hJ, _⟩ := hmnone i hm
          cases hJ
      let f : Fin c₁.length → Fin c₂.length := fun i =>
        ⟨(Classical.choose (hsome i)).1, by
          have := (Classical.choose (hsome i)).2; simpa using this⟩
      refine ⟨f, ?_, ?_⟩
      · intro i j hEq
        have he : Classical.choose (hsome i) = Classical.choose (hsome j) :=
          Fin.ext (by simpa [f] using congrArg Fin.val hEq)
        exact hminj i j _ (Classical.choose_spec (hsome i))
          (he ▸ Classical.choose_spec (hsome j))
      · intro i
        have hden := hmsome i _ (Classical.choose_spec (hsome i))
        have hget : (c₂.map principalIdeal).get (Classical.choose (hsome i)) =
            principalIdeal (c₂.get (f i)) := by simp [f]
        rw [hget] at hden
        exact (mem_denotes_principalIdeal_iff (k := k) (c₁.get i) (c₂.get (f i))).mp hden
    · rintro ⟨hs, ⟨f, hfinj, hf⟩⟩
      refine ⟨multisetEmb_eq_iff_count_le.mp hs,
        fun i => some ⟨(f i).1, by simp⟩, ?_, ?_, fun _ h => by cases h⟩
      · intro i j e hi hj
        have hEq : (f i).1 = (f j).1 := by
          have h := Option.some.inj (hi.trans hj.symm)
          simpa using congrArg Fin.val h
        exact hfinj (Fin.ext hEq)
      · intro i e hi
        have he : e = ⟨(f i).1, by simp⟩ := (Option.some.inj hi).symm
        subst he
        have hget : (c₂.map principalIdeal).get ⟨(f i).1, by simp⟩ =
            principalIdeal (c₂.get (f i)) := by simp
        rw [hget]
        exact (mem_denotes_principalIdeal_iff (k := k) (c₁.get i) (c₂.get (f i))).mpr (hf i)

/-- Parallel composition (Minkowski sum) of two depth-`k` tree ideals. -/
def idealPar {Alph : Type} :
    {k : ℕ} → NestedIdeal Alph k → NestedIdeal Alph k → NestedIdeal Alph k
  | 0, I₁, I₂ => fun a => omegaAdd (I₁ a) (I₂ a)
  | _ + 1, (l₁, ex₁, om₁), (l₂, ex₂, om₂) =>
    (fun a => omegaAdd (l₁ a) (l₂ a), ex₁ ++ ex₂, om₁ ++ om₂)

/-- Parallel composition of forests is sound with respect to `idealPar`. -/
theorem nestedPar_mem_denotes_idealPar {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → {I₁ I₂ : NestedIdeal Alph k} → {F G : NestedForest Alph k} →
    F ∈ NestedIdeal.denotes I₁ → G ∈ NestedIdeal.denotes I₂ →
    nestedPar F G ∈ NestedIdeal.denotes (idealPar I₁ I₂)
  | 0, I₁, I₂, xs, ys, hF, hG => fun a => by
    change NatOmega.fin ((xs ++ ys).count a) ≤ omegaAdd (I₁ a) (I₂ a)
    rw [List.count_append]
    exact fin_add_le_omegaAdd (hF a) (hG a)
  | k + 1, (l₁, ex₁, om₁), (l₂, ex₂, om₂), (s₁, c₁), (s₂, c₂),
      ⟨hl₁, m₁, hminj₁, hmsome₁, hmnone₁⟩, ⟨hl₂, m₂, hminj₂, hmsome₂, hmnone₂⟩ => by
    dsimp only [nestedPar, idealPar, NestedIdeal.denotes]
    refine ⟨fun a => by
      rw [List.count_append]
      exact fin_add_le_omegaAdd (hl₁ a) (hl₂ a), ?_⟩
    let m : Fin (c₁ ++ c₂).length → Option (Fin (ex₁ ++ ex₂).length) := fun i =>
      if hlt : i.1 < c₁.length then
        (m₁ ⟨i.1, hlt⟩).map (fun e => ⟨e.1, by simp only [List.length_append]; omega⟩)
      else
        (m₂ ⟨i.1 - c₁.length, by
          have hi2 : i.1 < c₁.length + c₂.length := by simpa [List.length_append] using i.2
          change i.1 - c₁.length < c₂.length; omega⟩).map
          (fun e => ⟨ex₁.length + e.1, by simp only [List.length_append]; omega⟩)
    refine ⟨m, ?_, ?_, ?_⟩
    · intro i j e hi hj
      by_cases h1 : i.1 < c₁.length <;> by_cases h2 : j.1 < c₁.length
      · simp only [m, h1, h2, ↓reduceDIte, Option.map_eq_some_iff] at hi hj
        obtain ⟨e₁, hm1, rfl⟩ := hi
        obtain ⟨e₂, hm2, heEq⟩ := hj
        have hval : e₂.1 = e₁.1 := by simpa using congrArg Fin.val heEq
        have heq : e₁ = e₂ := Fin.ext hval.symm
        subst heq
        exact Fin.ext (by simpa using congrArg Fin.val (hminj₁ _ _ e₁ hm1 hm2))
      · simp only [m, h1, h2, ↓reduceDIte, Option.map_eq_some_iff] at hi hj
        obtain ⟨e₁, _, rfl⟩ := hi
        obtain ⟨e₂, _, heEq⟩ := hj
        have hv : ex₁.length + e₂.1 = e₁.1 := by simpa using congrArg Fin.val heEq
        have := e₁.2; omega
      · simp only [m, h1, h2, ↓reduceDIte, Option.map_eq_some_iff] at hi hj
        obtain ⟨e₁, _, rfl⟩ := hi
        obtain ⟨e₂, _, heEq⟩ := hj
        have hv : e₂.1 = ex₁.length + e₁.1 := by simpa using congrArg Fin.val heEq
        have := e₂.2; omega
      · simp only [m, h1, h2, ↓reduceDIte, Option.map_eq_some_iff] at hi hj
        obtain ⟨e₁, hm1, rfl⟩ := hi
        obtain ⟨e₂, hm2, heEq⟩ := hj
        have hv : ex₁.length + e₂.1 = ex₁.length + e₁.1 := by simpa using congrArg Fin.val heEq
        have heq : e₁ = e₂ := Fin.ext (by omega)
        subst heq
        have hij : i.1 - c₁.length = j.1 - c₁.length := by
          simpa using congrArg Fin.val (hminj₂ _ _ e₁ hm1 hm2)
        exact Fin.ext (by omega)
    · intro i e hi
      by_cases h1 : i.1 < c₁.length
      · simp only [m, h1, ↓reduceDIte, Option.map_eq_some_iff] at hi
        obtain ⟨e₁, hm1, rfl⟩ := hi
        have hget1 : (c₁ ++ c₂).get i = c₁.get ⟨i.1, h1⟩ := by
          simp [List.getElem_append_left h1]
        have hget2 : (ex₁ ++ ex₂).get ⟨e₁.1, by simp only [List.length_append]; omega⟩ =
            ex₁.get e₁ := by
          simp [List.getElem_append_left e₁.2]
        rw [hget1, hget2]
        exact hmsome₁ ⟨i.1, h1⟩ e₁ hm1
      · simp only [m, h1, ↓reduceDIte, Option.map_eq_some_iff] at hi
        obtain ⟨e₂, hm2, rfl⟩ := hi
        have hge : c₁.length ≤ i.1 := by omega
        have hget1 : (c₁ ++ c₂).get i =
            c₂.get ⟨i.1 - c₁.length, by have := i.2; simp only [List.length_append] at this; omega⟩ := by
          simp [List.getElem_append_right hge]
        have hget2 : (ex₁ ++ ex₂).get ⟨ex₁.length + e₂.1, by simp only [List.length_append]; omega⟩ =
            ex₂.get e₂ := by
          simp [List.getElem_append_right (Nat.le_add_right ex₁.length _)]
        rw [hget1, hget2]
        exact hmsome₂ _ e₂ hm2
    · intro i hi
      by_cases h1 : i.1 < c₁.length
      · simp only [m, h1, ↓reduceDIte, Option.map_eq_none_iff] at hi
        obtain ⟨J, hJmem, hJden⟩ := hmnone₁ ⟨i.1, h1⟩ hi
        have hget1 : (c₁ ++ c₂).get i = c₁.get ⟨i.1, h1⟩ := by
          simp [List.getElem_append_left h1]
        rw [hget1]
        exact ⟨J, List.mem_append_left _ hJmem, hJden⟩
      · simp only [m, h1, ↓reduceDIte, Option.map_eq_none_iff] at hi
        obtain ⟨J, hJmem, hJden⟩ := hmnone₂ _ hi
        have hge : c₁.length ≤ i.1 := by omega
        have hget1 : (c₁ ++ c₂).get i =
            c₂.get ⟨i.1 - c₁.length, by have := i.2; simp only [List.length_append] at this; omega⟩ := by
          simp [List.getElem_append_right hge]
        rw [hget1]
        exact ⟨J, List.mem_append_right _ hJmem, hJden⟩

/-- Syntactic inclusion relation `IdealSub I₁ I₂` on depth-`k` tree ideals. -/
def IdealSub {Alph : Type} : {k : ℕ} → NestedIdeal Alph k → NestedIdeal Alph k → Prop
  | 0, I₁, I₂ => ∀ a : Alph, I₁ a ≤ I₂ a
  | k + 1, (l₁, ex₁, om₁), (l₂, ex₂, om₂) =>
    (∀ a : Alph, l₁ a ≤ l₂ a) ∧
    (∀ J ∈ om₁, ∃ K ∈ om₂, IdealSub (k := k) J K) ∧
    (∃ m : Fin ex₁.length → Option (Fin ex₂.length),
      (∀ i j e, m i = some e → m j = some e → i = j) ∧
      (∀ i e, m i = some e → IdealSub (k := k) (ex₁.get i) (ex₂.get e)) ∧
      (∀ i, m i = none → ∃ K ∈ om₂, IdealSub (k := k) (ex₁.get i) K))

/-- Reflexivity of `IdealSub`. -/
theorem idealSub_refl {Alph : Type} : {k : ℕ} → (I : NestedIdeal Alph k) → IdealSub I I
  | 0, _ => fun _ => le_rfl
  | k + 1, (_, ex, _) =>
    ⟨fun _ => le_rfl, fun J hJ => ⟨J, hJ, idealSub_refl (k := k) J⟩,
     fun i => some i, fun _ _ _ hi hj => Option.some.inj (hi.trans hj.symm),
     fun i e hi => by cases hi; exact idealSub_refl (k := k) _, fun _ h => by cases h⟩

/-- Transitivity of `IdealSub`. -/
theorem idealSub_trans {Alph : Type} :
    {k : ℕ} → {I₁ I₂ I₃ : NestedIdeal Alph k} →
    IdealSub I₁ I₂ → IdealSub I₂ I₃ → IdealSub I₁ I₃
  | 0, _, _, _, h₁, h₂ => fun a => le_trans (h₁ a) (h₂ a)
  | k + 1, (_, _, _), (_, _, _), (_, _, _),
      ⟨hl₁, hom₁, m₁, hm1inj, hm1s, hm1n⟩, ⟨hl₂, hom₂, m₂, hm2inj, hm2s, hm2n⟩ => by
    refine ⟨fun a => le_trans (hl₁ a) (hl₂ a), fun J hJ => ?_, fun i => (m₁ i).bind m₂, ?_, ?_, ?_⟩
    · obtain ⟨K, hK, hJK⟩ := hom₁ J hJ
      obtain ⟨L, hL, hKL⟩ := hom₂ K hK
      exact ⟨L, hL, idealSub_trans (k := k) hJK hKL⟩
    · intro i j e hi hj
      cases h1i : m₁ i with
      | none => simp [h1i] at hi
      | some e₁ =>
        cases h1j : m₁ j with
        | none => simp [h1j] at hj
        | some e₂ =>
          simp only [h1i, h1j, Option.bind_some] at hi hj
          have heq : e₁ = e₂ := hm2inj e₁ e₂ e hi hj
          subst heq
          exact hm1inj i j e₁ h1i h1j
    · intro i e hi
      cases h1i : m₁ i with
      | none => simp [h1i] at hi
      | some e₁ =>
        simp only [h1i, Option.bind_some] at hi
        exact idealSub_trans (k := k) (hm1s i e₁ h1i) (hm2s e₁ e hi)
    · intro i hi
      cases h1i : m₁ i with
      | none =>
        obtain ⟨K, hK, hsub1⟩ := hm1n i h1i
        obtain ⟨L, hL, hsub2⟩ := hom₂ K hK
        exact ⟨L, hL, idealSub_trans (k := k) hsub1 hsub2⟩
      | some e₁ =>
        simp only [h1i, Option.bind_some] at hi
        obtain ⟨L, hL, hsub2⟩ := hm2n e₁ hi
        exact ⟨L, hL, idealSub_trans (k := k) (hm1s i e₁ h1i) hsub2⟩

/-- **Soundness of Syntactic Ideal Inclusion (`idealSub_sound`):**
`IdealSub I₁ I₂` implies `NestedIdeal.denotes I₁ ⊆ NestedIdeal.denotes I₂`. -/
theorem idealSub_sound {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → {I₁ I₂ : NestedIdeal Alph k} →
    IdealSub I₁ I₂ → NestedIdeal.denotes I₁ ⊆ NestedIdeal.denotes I₂
  | 0, _, _, hsub => fun _ hF a => le_trans (hF a) (hsub a)
  | k + 1, (_, _, _), (_, _, _), ⟨hl, hom, mI, hmIinj, hmIs, hmIn⟩ => by
    rintro ⟨s, cs⟩ ⟨hleaf, mF, hmFinj, hmFs, hmFn⟩
    refine ⟨fun a => le_trans (hleaf a) (hl a), fun i => (mF i).bind mI, ?_, ?_, ?_⟩
    · intro i j e hi hj
      cases h1i : mF i with
      | none => simp [h1i] at hi
      | some e₁ =>
        cases h1j : mF j with
        | none => simp [h1j] at hj
        | some e₂ =>
          simp only [h1i, h1j, Option.bind_some] at hi hj
          have heq := hmIinj e₁ e₂ e hi hj
          subst heq
          exact hmFinj i j e₁ h1i h1j
    · intro i e hi
      cases h1i : mF i with
      | none => simp [h1i] at hi
      | some e₁ =>
        simp only [h1i, Option.bind_some] at hi
        exact idealSub_sound (k := k) (hmIs e₁ e hi) (hmFs i e₁ h1i)
    · intro i hi
      cases h1i : mF i with
      | none =>
        obtain ⟨J, hJmem, hJden⟩ := hmFn i h1i
        obtain ⟨K, hKmem, hJK⟩ := hom J hJmem
        exact ⟨K, hKmem, idealSub_sound (k := k) hJK hJden⟩
      | some e₁ =>
        simp only [h1i, Option.bind_some] at hi
        obtain ⟨K, hKmem, hsubK⟩ := hmIn e₁ hi
        exact ⟨K, hKmem, idealSub_sound (k := k) hsubK (hmFs i e₁ h1i)⟩

/-- Iterate parallel composition of a delta forest `Δ` onto a base forest `base` exactly `n` times. -/
def iterPar {Alph : Type} {k : ℕ} :
    ℕ → NestedForest Alph k → NestedForest Alph k → NestedForest Alph k
  | 0, _, base => base
  | n + 1, Δ, base => nestedPar Δ (iterPar n Δ base)

/-- Exact leaf count of `iterPar n Δ base` at depth `0`. -/
private theorem iterPar0_count {Alph : Type} [DecidableEq Alph]
    (n : ℕ) (Δ base : NestedForest Alph 0) (a : Alph) :
    (iterPar n Δ base).count a = n * Δ.count a + base.count a := by
  induction n with
  | zero => simp [iterPar]
  | succ m ih =>
    change (Δ ++ iterPar m Δ base).count a = _
    rw [List.count_append, ih]
    ring

/-- Exact leaf count of `iterPar n Δ base` at depth `k + 1`. -/
private theorem iterParSucc_leaf_count {Alph : Type} [DecidableEq Alph] {k : ℕ}
    (n : ℕ) (Δ base : NestedForest Alph (k + 1)) (a : Alph) :
    (iterPar n Δ base).1.count a = n * Δ.1.count a + base.1.count a := by
  induction n with
  | zero => simp [iterPar]
  | succ m ih =>
    change (Δ.1 ++ (iterPar m Δ base).1).count a = _
    rw [List.count_append, ih]
    ring

/-- Exact child-list length of `iterPar n Δ base` at depth `k + 1`. -/
private theorem iterParSucc_child_length {Alph : Type} {k : ℕ}
    (n : ℕ) (Δ base : NestedForest Alph (k + 1)) :
    (iterPar n Δ base).2.length = n * Δ.2.length + base.2.length := by
  induction n with
  | zero => simp [iterPar]
  | succ m ih =>
    change (Δ.2 ++ (iterPar m Δ base).2).length = _
    rw [List.length_append, ih]
    ring

/-- Indexing into the `q`-th pumped copy (`q < n`) of `Δ.2` inside `(iterPar n Δ base).2`. -/
private theorem iterParSucc_get_delta {Alph : Type} {k : ℕ}
    (n : ℕ) (Δ base : NestedForest Alph (k + 1)) (q : ℕ) (hq : q < n) (d : Fin Δ.2.length) :
    (iterPar n Δ base).2.get
      ⟨q * Δ.2.length + d.1, by
        rw [iterParSucc_child_length]
        have h1 : (q + 1) * Δ.2.length ≤ n * Δ.2.length := Nat.mul_le_mul_right _ hq
        have h2 : q * Δ.2.length + d.1 < (q + 1) * Δ.2.length := by
          rw [Nat.succ_mul]; omega
        omega⟩ = Δ.2.get d := by
  induction n generalizing q with
  | zero => omega
  | succ m ih =>
    cases q with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, iterPar, nestedPar, List.get_eq_getElem]
      rw [List.getElem_append_left d.2]
    | succ r =>
      have hr : r < m := by omega
      have hge : Δ.2.length ≤ (r + 1) * Δ.2.length + d.1 := by
        rw [Nat.succ_mul]; omega
      simp only [iterPar, nestedPar, List.get_eq_getElem]
      rw [List.getElem_append_right hge]
      have hsub : (r + 1) * Δ.2.length + d.1 - Δ.2.length = r * Δ.2.length + d.1 := by
        rw [Nat.succ_mul]; omega
      simpa [hsub] using ih r hr

/-- Indexing into the trailing `base.2` portion of `(iterPar n Δ base).2`. -/
private theorem iterParSucc_get_base {Alph : Type} {k : ℕ}
    (n : ℕ) (Δ base : NestedForest Alph (k + 1)) (e : Fin base.2.length) :
    (iterPar n Δ base).2.get
      ⟨n * Δ.2.length + e.1, by rw [iterParSucc_child_length]; omega⟩ = base.2.get e := by
  induction n with
  | zero => simp [iterPar]
  | succ m ih =>
    have hge : Δ.2.length ≤ (m + 1) * Δ.2.length + e.1 := by rw [Nat.succ_mul]; omega
    simp only [iterPar, nestedPar, List.get_eq_getElem]
    rw [List.getElem_append_right hge]
    have hsub : (m + 1) * Δ.2.length + e.1 - Δ.2.length = m * Δ.2.length + e.1 := by
      rw [Nat.succ_mul]; omega
    simpa [hsub] using ih

/-- **Exact Pumpable-Orbit Tree Ideal (`pumpIdeal base Δ`):**
Accelerates `base` along an iterable parallel increment `Δ` by promoting every strictly positive
leaf in `Δ` to `ω` and every child scope in `Δ` to an `ω`-replicated child ideal (Wies, Zufferey,
& Henzinger *FoSSaCS* '10). -/
def pumpIdeal {Alph : Type} [DecidableEq Alph] :
    {k : ℕ} → NestedForest Alph k → NestedForest Alph k → NestedIdeal Alph k
  | 0, base, Δ => fun a => if 0 < Δ.count a then .omega else .fin (base.count a)
  | _ + 1, (sB, cB), (sD, cD) =>
    (fun a => if 0 < sD.count a then .omega else .fin (sB.count a),
     cB.map principalIdeal,
     cD.map principalIdeal)

/-- **Exact Ideal Acceleration Completeness (`mem_denotes_pumpIdeal_iff_exists_iterPar`):**
The denotation of `pumpIdeal base Δ` coincides **exactly** with the downward closure of the
infinite pumpable orbit `{iterPar n Δ base | n : ℕ}`. -/
theorem mem_denotes_pumpIdeal_iff_exists_iterPar {Alph : Type} [Fintype Alph] [DecidableEq Alph] :
    {k : ℕ} → (base Δ F : NestedForest Alph k) →
    F ∈ NestedIdeal.denotes (pumpIdeal base Δ) ↔ ∃ n : ℕ, NestedEmb F (iterPar n Δ base)
  | 0, base, Δ, F => by
    constructor
    · intro hF
      let N : ℕ := Finset.univ.sup (fun a : Alph => F.count a)
      refine ⟨N, multisetEmb_eq_iff_count_le.mpr fun a => ?_⟩
      rw [iterPar0_count]
      have ha := hF a
      dsimp only [pumpIdeal] at ha
      by_cases hpos : 0 < Δ.count a
      · have hleN : F.count a ≤ N := Finset.le_sup (f := fun b : Alph => F.count b) (Finset.mem_univ a)
        have hmul : N ≤ N * Δ.count a := Nat.le_mul_of_pos_right N hpos
        omega
      · simp only [hpos, ↓reduceIte] at ha
        exact le_trans ha (Nat.le_add_left _ _)
    · rintro ⟨n, hEmb⟩ a
      have hcnt := multisetEmb_eq_iff_count_le.mp hEmb a
      rw [iterPar0_count] at hcnt
      dsimp only [pumpIdeal]
      by_cases hpos : 0 < Δ.count a
      · simp [hpos]
      · simp only [hpos, ↓reduceIte]
        have h0 : Δ.count a = 0 := by omega
        rw [h0, Nat.mul_zero, Nat.zero_add] at hcnt
        exact hcnt
  | k + 1, (sB, cB), (sD, cD), (s, cs) => by
    constructor
    · rintro ⟨hleaf, m, hminj, hmsome, hmnone⟩
      let N : ℕ := max (Finset.univ.sup (fun a : Alph => s.count a)) cs.length
      refine ⟨N, multisetEmb_eq_iff_count_le.mpr fun a => ?_, ?_⟩
      · rw [iterParSucc_leaf_count]
        dsimp only
        have ha := hleaf a
        dsimp only [pumpIdeal] at ha
        by_cases hpos : 0 < sD.count a
        · have hleN : s.count a ≤ N :=
            le_trans (Finset.le_sup (f := fun b : Alph => s.count b) (Finset.mem_univ a))
              (le_max_left _ _)
          have hmul : N ≤ N * sD.count a := Nat.le_mul_of_pos_right N hpos
          omega
        · simp only [hpos, ↓reduceIte] at ha
          exact le_trans ha (Nat.le_add_left _ _)
      · have hpick : ∀ i : Fin cs.length, m i = none →
            ∃ d : Fin cD.length, NestedEmb (cs.get i) (cD.get d) := by
          intro i hi
          obtain ⟨J, hJmem, hJden⟩ := hmnone i hi
          rw [List.mem_map] at hJmem
          obtain ⟨x, hxmem, rfl⟩ := hJmem
          obtain ⟨d, hd⟩ := List.get_of_mem hxmem
          subst hd
          exact ⟨d, (mem_denotes_principalIdeal_iff (k := k) (cs.get i) (cD.get d)).mp hJden⟩
        have hlenEq : (iterPar (k := k + 1) N (sD, cD) (sB, cB)).2.length =
            N * cD.length + cB.length := iterParSucc_child_length (k := k) N (sD, cD) (sB, cB)
        let f : Fin cs.length → Fin (iterPar (k := k + 1) N (sD, cD) (sB, cB)).2.length := fun i =>
          match hm : m i with
          | some e =>
            ⟨N * cD.length + e.1, by
              rw [hlenEq]; have he := e.2; simp only [List.length_map] at he; omega⟩
          | none =>
            let d := Classical.choose (hpick i hm)
            ⟨i.1 * cD.length + d.1, by
              rw [hlenEq]
              have hiN : i.1 < N := lt_of_lt_of_le i.2 (le_max_right _ _)
              have h1 : (i.1 + 1) * cD.length ≤ N * cD.length := Nat.mul_le_mul_right _ hiN
              have h2 : i.1 * cD.length + d.1 < (i.1 + 1) * cD.length := by
                rw [Nat.succ_mul]; omega
              omega⟩
        refine ⟨f, ?_, ?_⟩
        · intro i j hEq
          have hv := congrArg Fin.val hEq
          dsimp only [f] at hv
          split at hv <;> split at hv
          · rename_i e₁ hi e₂ hj
            dsimp only at hv
            have he : e₁ = e₂ := Fin.ext (by omega)
            subst he; exact hminj i j e₁ hi hj
          · rename_i e₁ hi hj
            dsimp only at hv
            let d₂ := Classical.choose (hpick j hj)
            have hjN : j.1 < N := lt_of_lt_of_le j.2 (le_max_right _ _)
            have h1 : (j.1 + 1) * cD.length ≤ N * cD.length := Nat.mul_le_mul_right _ hjN
            have h2 : j.1 * cD.length + d₂.1 < (j.1 + 1) * cD.length := by
              rw [Nat.succ_mul]; omega
            omega
          · rename_i hi e₂ hj
            dsimp only at hv
            let d₁ := Classical.choose (hpick i hi)
            have hiN : i.1 < N := lt_of_lt_of_le i.2 (le_max_right _ _)
            have h1 : (i.1 + 1) * cD.length ≤ N * cD.length := Nat.mul_le_mul_right _ hiN
            have h2 : i.1 * cD.length + d₁.1 < (i.1 + 1) * cD.length := by
              rw [Nat.succ_mul]; omega
            omega
          · rename_i hi hj
            dsimp only at hv
            let d₁ := Classical.choose (hpick i hi)
            let d₂ := Classical.choose (hpick j hj)
            have hdiv : i.1 = j.1 := by
              by_contra hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · have h1 : (i.1 + 1) * cD.length ≤ j.1 * cD.length := Nat.mul_le_mul_right _ hlt
                have h2 : i.1 * cD.length + d₁.1 < (i.1 + 1) * cD.length := by
                  rw [Nat.succ_mul]; omega
                omega
              · have h1 : (j.1 + 1) * cD.length ≤ i.1 * cD.length := Nat.mul_le_mul_right _ hgt
                have h2 : j.1 * cD.length + d₂.1 < (j.1 + 1) * cD.length := by
                  rw [Nat.succ_mul]; omega
                omega
            exact Fin.ext hdiv
        · intro i
          dsimp only [f]
          split
          · rename_i e hi
            have heLt : e.1 < cB.length := by simpa using e.2
            have hget := iterParSucc_get_base (k := k) N (sD, cD) (sB, cB) ⟨e.1, heLt⟩
            rw [hget]
            have hden := hmsome i e hi
            have heGet : (cB.map principalIdeal).get e = principalIdeal (cB.get ⟨e.1, heLt⟩) := by
              simp
            rw [heGet] at hden
            exact (mem_denotes_principalIdeal_iff (k := k) (cs.get i) (cB.get ⟨e.1, heLt⟩)).mp hden
          · rename_i hi
            let d := Classical.choose (hpick i hi)
            have hiN : i.1 < N := lt_of_lt_of_le i.2 (le_max_right _ _)
            have hget := iterParSucc_get_delta (k := k) N (sD, cD) (sB, cB) i.1 hiN d
            rw [hget]
            exact Classical.choose_spec (hpick i hi)
    · rintro ⟨n, hEmb⟩
      suffices hiter : iterPar (k := k + 1) n (sD, cD) (sB, cB) ∈
          NestedIdeal.denotes (k := k + 1) (pumpIdeal (k := k + 1) (sB, cB) (sD, cD)) from
        NestedIdeal.denotes_isLowerSet (k := k + 1) (pumpIdeal (k := k + 1) (sB, cB) (sD, cD))
          hEmb hiter
      refine ⟨fun a => ?_, ?_⟩
      · rw [iterParSucc_leaf_count]
        dsimp only [pumpIdeal]
        by_cases hpos : 0 < sD.count a
        · simp [hpos]
        · simp only [hpos, ↓reduceIte]
          have h0 : sD.count a = 0 := by omega
          rw [h0, Nat.mul_zero, Nat.zero_add]
      · have hlenEq : (iterPar (k := k + 1) n (sD, cD) (sB, cB)).2.length =
            n * cD.length + cB.length := iterParSucc_child_length (k := k) n (sD, cD) (sB, cB)
        let m : Fin (iterPar (k := k + 1) n (sD, cD) (sB, cB)).2.length →
            Option (Fin (cB.map principalIdeal).length) :=
          fun p =>
            if hp : n * cD.length ≤ p.1 then
              some ⟨p.1 - n * cD.length, by
                have hp2 : p.1 < n * cD.length + cB.length := hlenEq ▸ p.2
                simp only [List.length_map]; omega⟩
            else none
        refine ⟨m, ?_, ?_, ?_⟩
        · intro p q e hp hq
          by_cases h1 : n * cD.length ≤ p.1 <;> by_cases h2 : n * cD.length ≤ q.1 <;>
            simp only [m, h1, h2, ↓reduceDIte] at hp hq
          · have heq : p.1 - n * cD.length = q.1 - n * cD.length := by
              simpa using congrArg Fin.val (Option.some.inj (hp.trans hq.symm))
            exact Fin.ext (by omega)
          · cases hq
          · cases hp
          · cases hp
        · intro p e hp
          by_cases h1 : n * cD.length ≤ p.1
          · simp only [m, h1, ↓reduceDIte, Option.some.injEq] at hp
            subst hp
            have hp2 : p.1 < n * cD.length + cB.length := hlenEq ▸ p.2
            have hsub : p.1 - n * cD.length < cB.length := by omega
            have hp_lt : n * cD.length + (p.1 - n * cD.length) <
                (iterPar (k := k + 1) n (sD, cD) (sB, cB)).2.length := by
              have := p.2; omega
            have hpeq : p = ⟨n * cD.length + (p.1 - n * cD.length), hp_lt⟩ :=
              Fin.ext (by dsimp only; omega)
            have hget_base : (iterPar (k := k + 1) n (sD, cD) (sB, cB)).2.get p =
                cB.get ⟨p.1 - n * cD.length, hsub⟩ :=
              (congrArg (iterPar (k := k + 1) n (sD, cD) (sB, cB)).2.get hpeq).trans
                (iterParSucc_get_base (k := k) n (sD, cD) (sB, cB) ⟨p.1 - n * cD.length, hsub⟩)
            rw [hget_base]
            have hget : (cB.map principalIdeal).get ⟨p.1 - n * cD.length, by simp; omega⟩ =
                principalIdeal (cB.get ⟨p.1 - n * cD.length, hsub⟩) := by simp
            rw [hget]
            exact (mem_denotes_principalIdeal_iff (k := k) _ _).mpr (nestedEmb_refl _)
          · simp only [m, h1, ↓reduceDIte] at hp; cases hp
        · intro p hp
          have hlt : p.1 < n * cD.length := by
            by_contra hge
            simp only [m, Nat.le_of_not_lt hge, ↓reduceDIte] at hp; cases hp
          have hcDpos : 0 < cD.length := by
            by_contra h0; have : cD.length = 0 := by omega
            rw [this, Nat.mul_zero] at hlt; omega
          let q := p.1 / cD.length
          let r := p.1 % cD.length
          have hq : q < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
          have hr : r < cD.length := Nat.mod_lt p.1 hcDpos
          have hdiv : q * cD.length + r = p.1 := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod p.1 cD.length
          have hpeq : p = ⟨q * cD.length + r, by rw [hlenEq]; omega⟩ := Fin.ext hdiv.symm
          rw [hpeq, iterParSucc_get_delta n (sD, cD) (sB, cB) q hq ⟨r, hr⟩]
          refine ⟨principalIdeal (cD.get ⟨r, hr⟩),
            List.mem_map.mpr ⟨cD.get ⟨r, hr⟩, List.get_mem _ _, rfl⟩,
            (mem_denotes_principalIdeal_iff (k := k) _ _).mpr (nestedEmb_refl _)⟩

/-- Sound forward post-ideal operator for applying rule `r` to any state inside ideal `I`. -/
def postIdeal {Alph : Type} [DecidableEq Alph] {k : ℕ}
    (r : DepthKRule Alph k) (I : NestedIdeal Alph k) : NestedIdeal Alph k :=
  idealPar (principalIdeal r.rhs) I

/-- Parallel embedding projection: `NestedEmb F (nestedPar F G)` and `NestedEmb G (nestedPar F G)`. -/
theorem nestedPar_emb_left_right {Alph : Type} :
    {k : ℕ} → (F G : NestedForest Alph k) →
    NestedEmb F (nestedPar F G) ∧ NestedEmb G (nestedPar F G)
  | 0, xs, ys =>
    ⟨multisetEmb_append_right (multisetEmb_refl (fun _ => rfl) xs),
     by
       refine ⟨fun i => ⟨xs.length + i.1, by
         change xs.length + i.1 < (xs ++ ys).length; rw [List.length_append]; omega⟩, ?_, ?_⟩
       · intro i j hEq
         have hv : xs.length + i.1 = xs.length + j.1 := by simpa using congrArg Fin.val hEq
         exact Fin.ext (by omega)
       · intro i
         simp only [nestedPar, List.get_eq_getElem,
           List.getElem_append_right (Nat.le_add_right xs.length _), Nat.add_sub_cancel_left]⟩
  | k + 1, (s₁, c₁), (s₂, c₂) =>
    ⟨⟨(nestedPar_emb_left_right (k := 0) s₁ s₂).1,
      multisetEmb_append_right (multisetEmb_refl (fun x => nestedEmb_refl (k := k) x) c₁)⟩,
     ⟨(nestedPar_emb_left_right (k := 0) s₁ s₂).2,
      ⟨fun i => ⟨c₁.length + i.1, by simp only [List.length_append]; omega⟩,
       fun i j hEq => Fin.ext (by
         have hv : c₁.length + i.1 = c₁.length + j.1 := by simpa using congrArg Fin.val hEq
         omega),
       fun i => by
         simp only [List.get_eq_getElem,
           List.getElem_append_right (Nat.le_add_right c₁.length _), Nat.add_sub_cancel_left]
         exact nestedEmb_refl _⟩⟩⟩

/-- **Soundness of Forward Post-Ideal (`postIdeal_sound`):**
If `F ∈ I.denotes` fires rule `r` with context `ctx` to produce `F' = nestedPar r.rhs ctx`, then
`r.lhs ∈ I.denotes` and `F' ∈ (postIdeal r I).denotes`. -/
theorem postIdeal_sound {Alph : Type} [DecidableEq Alph] {k : ℕ}
    {r : DepthKRule Alph k} {I : NestedIdeal Alph k} {F ctx : NestedForest Alph k}
    (hF : F ∈ NestedIdeal.denotes I) (hctx : NestedEmb (nestedPar r.lhs ctx) F) :
    r.lhs ∈ NestedIdeal.denotes I ∧ nestedPar r.rhs ctx ∈ NestedIdeal.denotes (postIdeal r I) := by
  have hlhsF : NestedEmb r.lhs F := nestedEmb_trans (nestedPar_emb_left_right r.lhs ctx).1 hctx
  have hctxF : NestedEmb ctx F := nestedEmb_trans (nestedPar_emb_left_right r.lhs ctx).2 hctx
  have hlhsI : r.lhs ∈ NestedIdeal.denotes I := NestedIdeal.denotes_isLowerSet I hlhsF hF
  have hctxI : ctx ∈ NestedIdeal.denotes I := NestedIdeal.denotes_isLowerSet I hctxF hF
  exact ⟨hlhsI, nestedPar_mem_denotes_idealPar
    ((mem_denotes_principalIdeal_iff r.rhs r.rhs).mpr (nestedEmb_refl r.rhs)) hctxI⟩

/-- **Finite-Ideal Inductive Coverability Refutation (`ideal_invariant_refutes_coverability`):**
If a finite union of depth-`k` tree ideals contains `s`, is closed under `sys.Step`, and excludes
target `t`, then `t` is unreachable/uncoverable from `s`. -/
theorem ideal_invariant_refutes_coverability {Alph : Type} [DecidableEq Alph] {k : ℕ}
    (sys : DepthKPiSystem Alph k) (ℐ : Finset (NestedIdeal Alph k))
    (s t : NestedForest Alph k)
    (hs : ∃ I ∈ ℐ, s ∈ NestedIdeal.denotes I)
    (hclosed : ∀ F, (∃ I ∈ ℐ, F ∈ NestedIdeal.denotes I) →
      ∀ F', sys.Step F F' → ∃ J ∈ ℐ, F' ∈ NestedIdeal.denotes J)
    (havoid : ∀ I ∈ ℐ, t ∉ NestedIdeal.denotes I) :
    ¬ WSTS.CanCover sys.Step s t := by
  rintro ⟨F, hreach, htF⟩
  have hF : ∀ G, ReflTransGen sys.Step s G → ∃ I ∈ ℐ, G ∈ NestedIdeal.denotes I := by
    intro G hr
    induction hr with
    | refl => exact hs
    | tail _ hstep ih => exact hclosed _ ih _ hstep
  obtain ⟨I, hImem, hFI⟩ := hF F hreach
  exact havoid I hImem (NestedIdeal.denotes_isLowerSet I htF hFI)

/-- **Syntactic Ideal-Certificate Refutation (`ideal_cert_refutes_coverability`):**
A purely syntactic forward-closure certificate over a finite ideal set `ℐ` using `postIdeal` and
`IdealSub` suffices to refute coverability. -/
theorem ideal_cert_refutes_coverability {Alph : Type} [DecidableEq Alph] {k : ℕ}
    (sys : DepthKPiSystem Alph k) (ℐ : Finset (NestedIdeal Alph k))
    (s t : NestedForest Alph k)
    (hs : ∃ I ∈ ℐ, s ∈ NestedIdeal.denotes I)
    (hcert : ∀ I ∈ ℐ, ∀ r ∈ sys.rules,
      r.lhs ∈ NestedIdeal.denotes I → ∃ J ∈ ℐ, IdealSub (postIdeal r I) J)
    (havoid : ∀ I ∈ ℐ, t ∉ NestedIdeal.denotes I) :
    ¬ WSTS.CanCover sys.Step s t := by
  apply ideal_invariant_refutes_coverability sys ℐ s t hs _ havoid
  rintro F ⟨I, hImem, hFI⟩ F' ⟨r, hr, ctx, hctx, rfl⟩
  obtain ⟨hlhs, hpost⟩ := postIdeal_sound hFI hctx
  obtain ⟨J, hJmem, hsub⟩ := hcert I hImem r hr hlhs
  exact ⟨J, hJmem, idealSub_sound hsub hpost⟩

/-- **Exact Downward-Closed Invariant Duality (`not_canCover_iff_exists_lowerSet_invariant`):**
A depth-`k` system fails to cover `t` from `s` iff there exists a downward-closed inductive
invariant `D ⊆ NestedForest Alph k` containing `s` and avoiding `t`. -/
theorem not_canCover_iff_exists_lowerSet_invariant {Alph : Type} {k : ℕ}
    (sys : DepthKPiSystem Alph k) (s t : NestedForest Alph k) :
    ¬ WSTS.CanCover sys.Step s t ↔
      ∃ D : Set (NestedForest Alph k), IsLowerSet D ∧ s ∈ D ∧
        (∀ F ∈ D, ∀ F', sys.Step F F' → F' ∈ D) ∧ t ∉ D := by
  constructor
  · intro hncov
    let D : Set (NestedForest Alph k) :=
      {X | ∃ F, ReflTransGen sys.Step s F ∧ NestedEmb X F}
    refine ⟨D, ?_, ⟨s, .refl, nestedEmb_refl s⟩, ?_, ?_⟩
    · rintro X Y hXY ⟨F, hreach, hYF⟩
      exact ⟨F, hreach, nestedEmb_trans hXY hYF⟩
    · rintro X ⟨F, hreach, hXF⟩ X' hstep
      obtain ⟨F', hFF', hX'F'⟩ := sys.stronglyCompatible hXF hstep
      exact ⟨F', hreach.tail hFF', hX'F'⟩
    · rintro ⟨F, hreach, htF⟩
      exact hncov ⟨F, hreach, htF⟩
  · rintro ⟨D, hlow, hsD, hcl, htD⟩ ⟨F, hreach, htF⟩
    have hFD : ∀ G, ReflTransGen sys.Step s G → G ∈ D := by
      intro G hr
      induction hr with
      | refl => exact hsD
      | tail _ hstep ih => exact hcl _ ih _ hstep
    exact htD (hlow htF (hFD F hreach))

/-! ## Section 3: Hüchting–Majumdar–Meyer (*CONCUR* '13) — Depth-`0` Equivalence, Fixed-`k`
Decidability, & Existential Undecidability -/

/-! ### 3A. Exact Depth-`0` Equivalence with Place/Transition Petri Nets & VAS -/

/-- Exact multiset firing relation of a `DepthKPiSystem`: the context `ctx` accounts for **all**
remaining components (`NestedEmb (nestedPar r.lhs ctx) F ∧ NestedEmb F (nestedPar r.lhs ctx)`),
with zero silent dropping. -/
def _root_.PNP.DepthBoundedPiCalculusCore.DepthKPiSystem.ExactStep {Alph : Type} {k : ℕ}
    (sys : DepthKPiSystem Alph k) (F F' : NestedForest Alph k) : Prop :=
  ∃ r ∈ sys.rules, ∃ ctx : NestedForest Alph k,
    NestedEmb (nestedPar r.lhs ctx) F ∧ NestedEmb F (nestedPar r.lhs ctx) ∧
    F' = nestedPar r.rhs ctx

/-- Every `ExactStep` is a `Step`. -/
theorem _root_.PNP.DepthBoundedPiCalculusCore.DepthKPiSystem.ExactStep.toStep {Alph : Type} {k : ℕ}
    {sys : DepthKPiSystem Alph k} {F F' : NestedForest Alph k}
    (h : sys.ExactStep F F') : sys.Step F F' := by
  obtain ⟨r, hr, ctx, h1, _, rfl⟩ := h
  exact ⟨r, hr, ctx, h1, rfl⟩

/-- Map a depth-`0` nested forest (`List Alph`) to a Petri-net marking (`Alph → ℕ`). -/
def forest0ToMarking {Alph : Type} [DecidableEq Alph] (F : NestedForest Alph 0) :
    PTNet.Marking Alph :=
  fun a => F.count a

/-- Map a Petri-net marking (`Alph → ℕ`) to a canonical depth-`0` nested forest. -/
noncomputable def markingToForest0 {Alph : Type} [Fintype Alph] (M : PTNet.Marking Alph) :
    NestedForest Alph 0 :=
  listOfCount M

/-- Round-trip identity: `forest0ToMarking (markingToForest0 M) = M`. -/
theorem forest0ToMarking_markingToForest0 {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (M : PTNet.Marking Alph) : forest0ToMarking (markingToForest0 M) = M := by
  funext a; exact listOfCount_count M a

/-- Element count of `markingToForest0 M` at `a` equals `M a`. -/
theorem markingToForest0_count {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (M : PTNet.Marking Alph) (a : Alph) : (markingToForest0 M).count a = M a :=
  listOfCount_count M a

/-- Exact order isomorphism between depth-`0` `NestedEmb` and Petri-net marking order `≤`. -/
theorem nestedEmb0_iff_marking_le {Alph : Type} [DecidableEq Alph]
    (F G : NestedForest Alph 0) :
    NestedEmb F G ↔ forest0ToMarking F ≤ forest0ToMarking G :=
  multisetEmb_eq_iff_count_le

/-- Compile any finite place/transition Petri net `N : PTNet Alph T` into a depth-`0`
`π`-forest transition system. -/
noncomputable def ptNetToDepth0Sys {Alph T : Type} [Fintype Alph] [Fintype T] (N : PTNet Alph T) :
    DepthKPiSystem Alph 0 where
  rules := Finset.univ.toList.map fun t =>
    { lhs := markingToForest0 (fun p => N.input p t)
      rhs := markingToForest0 (fun p => N.output t p) }

/-- Compile any depth-`0` `π`-forest system into a finite place/transition Petri net whose
transitions index `sys.rules`. -/
def depth0SysToPTNet {Alph : Type} [Fintype Alph] [DecidableEq Alph]
    (sys : DepthKPiSystem Alph 0) : PTNet Alph (Fin sys.rules.length) where
  input := fun p i => (sys.rules.get i).lhs.count p
  output := fun i p => (sys.rules.get i).rhs.count p

/-- Exact step-for-step correspondence between Petri-net firing and `ptNetToDepth0Sys.ExactStep`. -/
theorem ptNet_step_iff_depth0_exactStep {Alph T : Type} [Fintype Alph] [Fintype T]
    [DecidableEq Alph] (N : PTNet Alph T) (F : NestedForest Alph 0) (M' : PTNet.Marking Alph) :
    N.UnlabelledStep (forest0ToMarking F) M' ↔
      ∃ F', (ptNetToDepth0Sys N).ExactStep F F' ∧ forest0ToMarking F' = M' := by
  constructor
  · rintro ⟨t, hen, hpost⟩
    let r : DepthKRule Alph 0 :=
      { lhs := markingToForest0 (fun p => N.input p t)
        rhs := markingToForest0 (fun p => N.output t p) }
    have hr : r ∈ (ptNetToDepth0Sys N).rules :=
      List.mem_map.mpr ⟨t, Finset.mem_toList.mpr (Finset.mem_univ t), rfl⟩
    let ctx : NestedForest Alph 0 :=
      markingToForest0 (fun p => forest0ToMarking F p - N.input p t)
    refine ⟨nestedPar r.rhs ctx, ?_, ?_⟩
    · refine ⟨r, hr, ctx, ?_, ?_, rfl⟩
      · exact multisetEmb_eq_iff_count_le.mpr fun p => by
          change (r.lhs ++ ctx).count p ≤ F.count p
          rw [List.count_append]
          change (markingToForest0 _).count p + (markingToForest0 _).count p ≤ forest0ToMarking F p
          rw [markingToForest0_count, markingToForest0_count]
          have := hen p; omega
      · exact multisetEmb_eq_iff_count_le.mpr fun p => by
          change F.count p ≤ (r.lhs ++ ctx).count p
          rw [List.count_append]
          change forest0ToMarking F p ≤ (markingToForest0 _).count p + (markingToForest0 _).count p
          rw [markingToForest0_count, markingToForest0_count]
          have := hen p; omega
    · funext p
      change (r.rhs ++ ctx).count p = M' p
      dsimp only [r, ctx, markingToForest0]
      rw [List.count_append, listOfCount_count, listOfCount_count, hpost p]
      omega
  · rintro ⟨F', ⟨r, hr, ctx, h1, h2, rfl⟩, hM'⟩
    rw [ptNetToDepth0Sys, List.mem_map] at hr
    obtain ⟨t, _, rfl⟩ := hr
    have hcnt1 := multisetEmb_eq_iff_count_le.mp h1
    have hcnt2 := multisetEmb_eq_iff_count_le.mp h2
    refine ⟨t, fun p => ?_, fun p => ?_⟩
    · have hc := hcnt1 p
      change (markingToForest0 (fun q => N.input q t) ++ ctx).count p ≤ F.count p at hc
      rw [List.count_append, markingToForest0_count] at hc
      change N.input p t ≤ F.count p
      omega
    · rw [← hM']
      have hc1 := hcnt1 p
      have hc2 := hcnt2 p
      change (markingToForest0 (fun q => N.input q t) ++ ctx).count p ≤ F.count p at hc1
      change F.count p ≤ (markingToForest0 (fun q => N.input q t) ++ ctx).count p at hc2
      rw [List.count_append, markingToForest0_count] at hc1 hc2
      change (markingToForest0 (fun q => N.output t q) ++ ctx).count p = _
      rw [List.count_append, markingToForest0_count]
      change N.output t p + ctx.count p = F.count p - N.input p t + N.output t p
      omega

/-- **HMM (2013) Depth-`0` Exact Reachability Equivalence with Petri Nets
(`hmm13_depth0_exact_reachability_iff_ptNet`):**
A Petri-net marking `M_t` is reachable from `M₀` in `N` iff some depth-`0` forest with marking
`M_t` is reachable from `markingToForest0 M₀` under exact multiset firing in `ptNetToDepth0Sys N`. -/
theorem hmm13_depth0_exact_reachability_iff_ptNet {Alph T : Type} [Fintype Alph] [Fintype T]
    [DecidableEq Alph] (N : PTNet Alph T) (M₀ M_t : PTNet.Marking Alph) :
    ReflTransGen N.UnlabelledStep M₀ M_t ↔
      ∃ F_t, ReflTransGen (ptNetToDepth0Sys N).ExactStep (markingToForest0 M₀) F_t ∧
        forest0ToMarking F_t = M_t := by
  constructor
  · intro hreach
    induction hreach with
    | refl => exact ⟨markingToForest0 M₀, .refl, forest0ToMarking_markingToForest0 M₀⟩
    | @tail M₁ M₂ _ hstep ih =>
      obtain ⟨F₁, hF₁reach, hF₁M⟩ := ih
      rw [← hF₁M] at hstep
      obtain ⟨F₂, hF₁₂, hF₂M⟩ := (ptNet_step_iff_depth0_exactStep N F₁ M₂).mp hstep
      exact ⟨F₂, hF₁reach.tail hF₁₂, hF₂M⟩
  · rintro ⟨F_t, hreach, rfl⟩
    have hgen : ∀ F₁ F₂, ReflTransGen (ptNetToDepth0Sys N).ExactStep F₁ F₂ →
        ReflTransGen N.UnlabelledStep (forest0ToMarking F₁) (forest0ToMarking F₂) := by
      intro F₁ F₂ hr
      induction hr with
      | refl => exact .refl
      | @tail X Y _ hstep ih =>
        have hpt := (ptNet_step_iff_depth0_exactStep N X (forest0ToMarking Y)).mpr ⟨Y, hstep, rfl⟩
        exact ih.tail hpt
    have h := hgen _ _ hreach
    rwa [forest0ToMarking_markingToForest0] at h

/-- **HMM (2013) Depth-`0` Coverability Equivalence with Petri Nets
(`hmm13_depth0_coverability_iff_ptNet`):**
Coverability in `PTNet` coincides exactly with coverability in `ptNetToDepth0Sys N` (for both
`ExactStep` and `Step`). -/
theorem hmm13_depth0_coverability_iff_ptNet {Alph T : Type} [Fintype Alph] [Fintype T]
    [DecidableEq Alph] (N : PTNet Alph T) (M₀ M_t : PTNet.Marking Alph) :
    WSTS.CanCover N.UnlabelledStep M₀ M_t ↔
      @WSTS.CanCover (NestedForest Alph 0) (instPreorderNestedForest Alph 0)
        (ptNetToDepth0Sys N).Step (markingToForest0 M₀) (markingToForest0 M_t) := by
  constructor
  · rintro ⟨M_end, hreach, hle⟩
    obtain ⟨F_end, hFreach, hFM⟩ := (hmm13_depth0_exact_reachability_iff_ptNet N M₀ M_end).mp hreach
    have hStepReach : ∀ F, ReflTransGen (ptNetToDepth0Sys N).ExactStep (markingToForest0 M₀) F →
        ReflTransGen (ptNetToDepth0Sys N).Step (markingToForest0 M₀) F := by
      intro F hr
      induction hr with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail hs.toStep
    refine ⟨F_end, hStepReach F_end hFreach, (nestedEmb0_iff_marking_le _ _).mpr ?_⟩
    rw [forest0ToMarking_markingToForest0, hFM]
    exact hle
  · rintro ⟨F_end, hreach, hle⟩
    have hsim : ∀ F₁ F₂, ReflTransGen (ptNetToDepth0Sys N).Step F₁ F₂ →
        ∃ M₂, ReflTransGen N.UnlabelledStep (forest0ToMarking F₁) M₂ ∧
          forest0ToMarking F₂ ≤ M₂ := by
      intro F₁ F₂ hr
      induction hr with
      | refl => exact ⟨forest0ToMarking F₁, .refl, le_rfl⟩
      | @tail X Y _ hstep ih =>
        obtain ⟨MX, hMXreach, hXMX⟩ := ih
        obtain ⟨r, hrMem, ctx, hctx, rfl⟩ := hstep
        rw [ptNetToDepth0Sys, List.mem_map] at hrMem
        obtain ⟨t, _, rfl⟩ := hrMem
        have hcnt := multisetEmb_eq_iff_count_le.mp hctx
        have hen : N.Enabled (forest0ToMarking X) t := fun p => by
          have hc := hcnt p
          change (markingToForest0 (fun q => N.input q t) ++ ctx).count p ≤ X.count p at hc
          rw [List.count_append, markingToForest0_count] at hc
          change N.input p t ≤ X.count p; omega
        let M' : PTNet.Marking Alph := fun p => forest0ToMarking X p - N.input p t + N.output t p
        have hstepX : N.UnlabelledStep (forest0ToMarking X) M' := ⟨t, hen, fun _ => rfl⟩
        obtain ⟨MY, hMYstep, hM'MY⟩ := N.stronglyCompatible hXMX hstepX
        refine ⟨MY, hMXreach.tail hMYstep, fun p => le_trans ?_ (hM'MY p)⟩
        have hc := hcnt p
        change (markingToForest0 (fun q => N.input q t) ++ ctx).count p ≤ X.count p at hc
        rw [List.count_append, markingToForest0_count] at hc
        change (markingToForest0 (fun q => N.output t q) ++ ctx).count p ≤
          X.count p - N.input p t + N.output t p
        rw [List.count_append, markingToForest0_count]
        omega
    obtain ⟨M_end, hMreach, hFM⟩ := hsim _ _ hreach
    rw [forest0ToMarking_markingToForest0] at hMreach
    change NestedEmb (markingToForest0 M_t) F_end at hle
    rw [nestedEmb0_iff_marking_le, forest0ToMarking_markingToForest0] at hle
    exact ⟨M_end, hMreach, le_trans hle hFM⟩

/-- Compile any `n`-dimensional Karp–Miller VAS `V : KMVAS n` into a `PTNet` over `Fin n`. -/
def kmvasToPTNet {n : ℕ} (V : KMVAS n) : PTNet (Fin n) (Fin V.W.length) where
  input := fun p i => (-(V.W.get i p)).toNat
  output := fun i p => (V.W.get i p).toNat

/-- Single-step equivalence between `KMVAS` transition firing and `kmvasToPTNet.UnlabelledStep`. -/
private theorem kmvas_step_iff_ptNet {n : ℕ} (V : KMVAS n) (u v : Fin n → ℕ) :
    (∃ w ∈ V.W, Enabled u w ∧ v = applyTrans u w) ↔ (kmvasToPTNet V).UnlabelledStep u v := by
  constructor
  · rintro ⟨w, hw, hen, rfl⟩
    obtain ⟨i, hi⟩ := List.get_of_mem hw
    refine ⟨i, fun p => ?_, fun p => ?_⟩
    · have hp := hen p
      dsimp only [kmvasToPTNet]; rw [hi]
      omega
    · have hp := hen p
      have hcoe := applyTrans_coe hen p
      dsimp only [kmvasToPTNet]; rw [hi]
      omega
  · rintro ⟨i, hen, hpost⟩
    refine ⟨V.W.get i, List.get_mem _ _, fun p => ?_, funext fun p => ?_⟩
    · have hp := hen p
      dsimp only [kmvasToPTNet] at hp
      omega
    · have hp := hen p
      have hpp := hpost p
      dsimp only [kmvasToPTNet] at hp hpp
      have hen' : Enabled u (V.W.get i) := fun q => by
        have hq := hen q; dsimp only [kmvasToPTNet] at hq; omega
      have hcoe := applyTrans_coe hen' p
      omega

/-- **HMM (2013) Depth-`0` Equivalence with Vector Addition Systems (`hmm13_depth0_equiv_kmvas`):**
Every `KMVAS n` has identical reachability and coverability to its depth-`0` `π`-forest system
`ptNetToDepth0Sys (kmvasToPTNet V)`. -/
theorem hmm13_depth0_equiv_kmvas {n : ℕ} (V : KMVAS n) :
    (∀ v : Fin n → ℕ, V.Reachable v ↔
      ∃ F, ReflTransGen (ptNetToDepth0Sys (kmvasToPTNet V)).ExactStep
        (markingToForest0 V.v₀) F ∧ forest0ToMarking F = v) ∧
    (∀ t : Fin n → ℕ, V.Covers t ↔
      @WSTS.CanCover (NestedForest (Fin n) 0) (instPreorderNestedForest (Fin n) 0)
        (ptNetToDepth0Sys (kmvasToPTNet V)).Step
        (markingToForest0 V.v₀) (markingToForest0 t)) := by
  have hreach_pt : ∀ v : Fin n → ℕ,
      V.Reachable v ↔ ReflTransGen (kmvasToPTNet V).UnlabelledStep V.v₀ v := by
    intro v
    constructor
    · rintro ⟨seq, hfires⟩
      have hgen : ∀ u x s, Fires V.W u s x →
          ReflTransGen (kmvasToPTNet V).UnlabelledStep u x := by
        intro u x s hf
        induction hf with
        | nil => exact .refl
        | cons hw hen _ ih =>
          exact ReflTransGen.head ((kmvas_step_iff_ptNet V _ _).mp ⟨_, hw, hen, rfl⟩) ih
      exact hgen _ _ _ hfires
    · intro hrt
      induction hrt with
      | refl => exact ⟨[], Fires.nil V.v₀⟩
      | @tail u x _ hstep ih =>
        obtain ⟨seq, hfires⟩ := ih
        obtain ⟨w, hw, hen, rfl⟩ := (kmvas_step_iff_ptNet V u x).mpr hstep
        exact ⟨seq ++ [w], hfires.append (Fires.single hw hen)⟩
  refine ⟨fun v => (hreach_pt v).trans (hmm13_depth0_exact_reachability_iff_ptNet _ _ _),
    fun t => ?_⟩
  rw [← hmm13_depth0_coverability_iff_ptNet]
  constructor
  · rintro ⟨v, hv, htv⟩
    exact ⟨v, (hreach_pt v).mp hv, htv⟩
  · rintro ⟨v, hv, htv⟩
    exact ⟨v, (hreach_pt v).mpr hv, htv⟩

/-! ### 3B. Fixed-`k` Depth-Boundedness Decidability (Hüchting–Majumdar–Meyer *CONCUR* '13) -/

/-- Exact restriction nesting depth `forestScopeDepth` of a nested forest `F : NestedForest Alph d`
(counting the longest chain of non-vacuous child scopes inside `F`). -/
def forestScopeDepth {Alph : Type} : {d : ℕ} → NestedForest Alph d → ℕ
  | 0, _ => 0
  | d + 1, (_, cs) => cs.foldr (fun c acc => max (forestScopeDepth (d := d) c + 1) acc) 0

/-- Helper characterizing `k < cs.foldr (fun c acc => max (forestScopeDepth c + 1) acc) 0`. -/
private theorem lt_foldr_scopeDepth_iff {Alph : Type} {d : ℕ} (k : ℕ)
    (cs : List (NestedForest Alph d)) :
    k < cs.foldr (fun c acc => max (forestScopeDepth (d := d) c + 1) acc) 0 ↔
      ∃ c ∈ cs, k < forestScopeDepth (d := d) c + 1 := by
  induction cs with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldr_cons, lt_max_iff, ih, List.mem_cons, exists_eq_or_imp]

/-- Canonical depth-`(k + 1)` overflow sentinel: a chain of `k + 1` nested empty scopes whose
embedding into `F : NestedForest Alph (k + 1)` tests `k < forestScopeDepth F`. -/
def overflowSentinel {Alph : Type} : (k : ℕ) → NestedForest Alph (k + 1)
  | 0 => ([], [[]])
  | k + 1 => ([], [overflowSentinel k])

/-- **Exact Overflow Sentinel Characterization (`overflowSentinel_le_iff_scopeDepth_gt`):**
For every `k : ℕ` and every `F : NestedForest Alph (k + 1)`, `NestedEmb (overflowSentinel k) F`
holds iff `k < forestScopeDepth F`. -/
theorem overflowSentinel_le_iff_scopeDepth_gt {Alph : Type} :
    (k : ℕ) → (F : NestedForest Alph (k + 1)) →
    NestedEmb (overflowSentinel k) F ↔ k < forestScopeDepth (d := k + 1) F
  | 0, (s, cs) => by
    change (MultisetEmb Eq [] s ∧ MultisetEmb (@NestedEmb Alph 0) [[]] cs) ↔
      0 < cs.foldr (fun c acc => max (forestScopeDepth (d := 0) c + 1) acc) 0
    rw [lt_foldr_scopeDepth_iff]
    constructor
    · rintro ⟨_, ⟨f, _, _⟩⟩
      exact ⟨cs.get (f 0), List.get_mem _ _, by omega⟩
    · rintro ⟨c, hc, _⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hc
      refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun _ => j,
        fun i₁ i₂ _ => Fin.ext (by have h1 : i₁.1 < 1 := i₁.2; have h2 : i₂.1 < 1 := i₂.2; omega),
        fun i => by
          have hi : i = ⟨0, by simp⟩ := Fin.ext (by dsimp only; have h1 : i.1 < 1 := i.2; omega)
          subst hi
          exact ⟨Fin.elim0, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩⟩
  | k + 1, (s, cs) => by
    change (MultisetEmb Eq [] s ∧ MultisetEmb (@NestedEmb Alph (k + 1)) [overflowSentinel k] cs) ↔
      k + 1 < cs.foldr (fun c acc => max (forestScopeDepth (d := k + 1) c + 1) acc) 0
    rw [lt_foldr_scopeDepth_iff]
    constructor
    · rintro ⟨_, ⟨f, _, hf⟩⟩
      have hgt : k < forestScopeDepth (d := k + 1) (cs.get (f 0)) :=
        (overflowSentinel_le_iff_scopeDepth_gt k (cs.get (f 0))).mp (hf 0)
      exact ⟨cs.get (f 0), List.get_mem _ _, by omega⟩
    · rintro ⟨c, hc, hgt⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hc
      have hEmb : NestedEmb (overflowSentinel k) (cs.get j) :=
        (overflowSentinel_le_iff_scopeDepth_gt k (cs.get j)).mpr (by omega)
      refine ⟨⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩,
        fun _ => j,
        fun i₁ i₂ _ => Fin.ext (by have h1 : i₁.1 < 1 := i₁.2; have h2 : i₂.1 < 1 := i₂.2; omega),
        fun i => by
          have hi : i = ⟨0, by simp⟩ := Fin.ext (by dsimp only; have h1 : i.1 < 1 := i.2; omega)
          subst hi; exact hEmb⟩

/-- Fixed-`k` depth-boundedness predicate for a monitored depth-`(k + 1)` forest system:
every forest reachable from `F₀` has scope depth at most `k`. -/
def DepthKBounded {Alph : Type} {k : ℕ} (sys : DepthKPiSystem Alph (k + 1))
    (F₀ : NestedForest Alph (k + 1)) : Prop :=
  ∀ F, ReflTransGen sys.Step F₀ F → forestScopeDepth (d := k + 1) F ≤ k

/-- **HMM (2013) Fixed-`k` Depth-Boundedness Reduction to Non-Coverability
(`hmm13_fixed_k_depthBounded_iff_not_cover_overflow`):**
A monitored depth-`(k + 1)` system stays within depth `k` iff its depth-`(k + 1)` overflow sentinel
is uncoverable. -/
theorem hmm13_fixed_k_depthBounded_iff_not_cover_overflow {Alph : Type} {k : ℕ}
    (sys : DepthKPiSystem Alph (k + 1)) (F₀ : NestedForest Alph (k + 1)) :
    DepthKBounded sys F₀ ↔
      ¬ @WSTS.CanCover (NestedForest Alph (k + 1)) (instPreorderNestedForest Alph (k + 1))
          sys.Step F₀ (overflowSentinel k) := by
  constructor
  · rintro hbd ⟨F, hreach, hcov⟩
    have hgt := (overflowSentinel_le_iff_scopeDepth_gt k F).mp hcov
    have hle := hbd F hreach
    omega
  · intro hncov F hreach
    by_contra hgt
    exact hncov ⟨F, hreach, (overflowSentinel_le_iff_scopeDepth_gt k F).mpr (Nat.lt_of_not_ge hgt)⟩

/-- **HMM (2013) Fixed-`k` Depth-Boundedness Decidability (`hmm13_fixed_k_depthBounded_decidable`):**
For every finite alphabet `Alph` and every fixed `k : ℕ`, `DepthKBounded sys F₀` is constructively
decidable. -/
def hmm13_fixed_k_depthBounded_decidable {Alph : Type} [Finite Alph] [DecidableEq Alph] {k : ℕ}
    (sys : DepthKPiSystem Alph (k + 1)) (F₀ : NestedForest Alph (k + 1)) :
    Decidable (DepthKBounded sys F₀) :=
  letI : Decidable (@WSTS.CanCover (NestedForest Alph (k + 1))
      (instPreorderNestedForest Alph (k + 1)) sys.Step F₀ (overflowSentinel k)) :=
    sys.coverability_decidable F₀ (overflowSentinel k)
  decidable_of_iff
    (¬ @WSTS.CanCover (NestedForest Alph (k + 1)) (instPreorderNestedForest Alph (k + 1))
        sys.Step F₀ (overflowSentinel k))
    (hmm13_fixed_k_depthBounded_iff_not_cover_overflow sys F₀).symm

/-- Concrete positive/negative witnesses illustrating `DepthKBounded` at `k = 0`:
an idle system on `([()], [])` is depth-`0`-bounded, whereas a single scope-spawning rule
`([()], []) ↦ ([], [[]])` violates depth-`0`-boundedness. -/
theorem hmm13_fixed_k_depthBounded_witnesses :
    DepthKBounded (k := 0) (⟨[]⟩ : DepthKPiSystem Unit 1) ([()], []) ∧
    ¬ DepthKBounded (k := 0)
      (⟨[{ lhs := ([()], []), rhs := overflowSentinel 0 }]⟩ : DepthKPiSystem Unit 1)
      ([()], []) := by
  constructor
  · intro F hreach
    cases hreach with
    | refl => decide
    | tail _ hstep => obtain ⟨_, hr, _⟩ := hstep; cases hr
  · intro hbd
    let sys : DepthKPiSystem Unit 1 := ⟨[{ lhs := ([()], []), rhs := overflowSentinel 0 }]⟩
    have hstep : sys.Step ([()], []) (overflowSentinel 0) :=
      ⟨{ lhs := ([()], []), rhs := overflowSentinel 0 }, List.mem_cons_self .., ([], []),
        by simp [nestedPar]; exact nestedEmb_refl _, by simp [nestedPar, overflowSentinel]⟩
    have hle := hbd (overflowSentinel 0) (ReflTransGen.single hstep)
    have hgt := (overflowSentinel_le_iff_scopeDepth_gt 0 (overflowSentinel (Alph := Unit) 0)).mp
      (nestedEmb_refl _)
    omega

/-! ### 3C. Existential Depth-Boundedness Undecidability (Hüchting–Majumdar–Meyer *CONCUR* '13) -/

/-- State space of a `2`-counter Minsky-controlled `π`-calculus machine: either running a
`Minsky2Config` (at zero restriction depth) or executing a spawned `PNP.DepthBoundedPiCalculusCore.Term`. -/
inductive ControlledPiState : Type
  | running (cfg : Minsky2Config)
  | spawned (P : Term)

/-- One-step transition relation of the `Minsky2CM`-controlled `π`-process: steps `M` while active,
releases the unbounded-depth `π`-term `chainGen` upon halting, and reduces spawned `π`-terms under
`PNP.DepthBoundedPiCalculusCore.Reduces`. -/
inductive ControlledPiStep (M : Minsky2CM) : ControlledPiState → ControlledPiState → Prop
  | run {c c' : Minsky2Config} (h : minskyStep M c = some c') :
      ControlledPiStep M (.running c) (.running c')
  | spawn {c : Minsky2Config} (h : minskyStep M c = none) :
      ControlledPiStep M (.running c) (.spawned chainGen)
  | red {P Q : Term} (h : Reduces P Q) :
      ControlledPiStep M (.spawned P) (.spawned Q)

/-- Restriction depth of a `ControlledPiState`: `0` while running control, `P.depth` once a
`π`-process `P` has been spawned. -/
noncomputable def controlledPiDepth : ControlledPiState → ℕ
  | .running _ => 0
  | .spawned P => P.depth

/-- Existential depth-boundedness predicate for `Minsky2CM`-controlled `π`-processes. -/
def ControlledPiDepthBounded (M : Minsky2CM) : Prop :=
  ∃ k : ℕ, ∀ st : ControlledPiState,
    ReflTransGen (ControlledPiStep M) (.running (mkCfg2 0 0 0)) st →
    controlledPiDepth st ≤ k

/-- Helper: every `running` state reachable from `c₀` is obtained by `minskyStepN M t c₀`. -/
private theorem controlledPi_reach_running (M : Minsky2CM) {c₀ : Minsky2Config}
    {st : ControlledPiState} (hr : ReflTransGen (ControlledPiStep M) (.running c₀) st) :
    (∀ c, st = .running c → ∃ t, minskyStepN M t c₀ = some c) ∧
    (∀ P, st = .spawned P →
      MinskyHaltsFrom M c₀ ∧ ReflTransGen Reduces chainGen P) := by
  induction hr with
  | refl =>
    exact ⟨fun c hc => by cases hc; exact ⟨0, rfl⟩, fun _ h => by cases h⟩
  | @tail mid dst _ hstep ih =>
    cases hstep with
    | run h =>
      refine ⟨fun c hc => ?_, fun _ h => by cases h⟩
      cases hc
      obtain ⟨t, ht⟩ := ih.1 _ rfl
      exact ⟨t + 1, detStepN_trans (f := minskyStep M) ht (by rwa [detStepN_one])⟩
    | spawn h =>
      refine ⟨fun _ h => (by cases h), fun P hP => ?_⟩
      cases hP
      obtain ⟨t, ht⟩ := ih.1 _ rfl
      exact ⟨⟨t, _, ht, h⟩, .refl⟩
    | red h =>
      refine ⟨fun _ h => (by cases h), fun P hP => ?_⟩
      cases hP
      obtain ⟨hhalt, hred⟩ := ih.2 _ rfl
      exact ⟨hhalt, hred.tail h⟩

/-- Exact equivalence: `ControlledPiDepthBounded M ↔ ¬ TwoCounterHalting M`. -/
theorem controlledPiDepthBounded_iff_not_twoCounterHalting (M : Minsky2CM) :
    ControlledPiDepthBounded M ↔ ¬ TwoCounterHalting M := by
  constructor
  · rintro ⟨k, hk⟩ ⟨t, c_end, hrun, hnone⟩
    have hrunReach : ∀ n c, minskyStepN M n (mkCfg2 0 0 0) = some c →
        ReflTransGen (ControlledPiStep M) (.running (mkCfg2 0 0 0)) (.running c) := by
      intro n
      induction n with
      | zero =>
        intro c hc
        have hEq : mkCfg2 0 0 0 = c := Option.some.inj hc
        subst hEq; exact .refl
      | succ m ih =>
        intro c hc
        rw [minskyStepN, detStepN_add (t₁ := m) (t₂ := 1)] at hc
        cases hm : detStepN (minskyStep M) m (mkCfg2 0 0 0) with
        | none => rw [hm] at hc; cases hc
        | some mid =>
          rw [hm, Option.bind_some, detStepN_one] at hc
          exact (ih mid hm).tail (.run hc)
    have hspawn : ReflTransGen (ControlledPiStep M) (.running (mkCfg2 0 0 0)) (.spawned chainGen) :=
      (hrunReach t c_end hrun).tail (.spawn hnone)
    have hliftRed : ∀ P, ReflTransGen Reduces chainGen P →
        ReflTransGen (ControlledPiStep M) (.spawned chainGen) (.spawned P) := by
      intro P hr
      induction hr with
      | refl => exact .refl
      | tail _ hstep ih => exact ih.tail (.red hstep)
    exact not_depthBounded_chainGen ⟨k, fun P hP =>
      hk (.spawned P) (hspawn.trans (hliftRed P hP))⟩
  · intro hnhalt
    refine ⟨0, fun st hr => ?_⟩
    cases st with
    | running _ => exact Nat.le_refl 0
    | spawned P =>
      obtain ⟨hhalt, _⟩ := (controlledPi_reach_running M hr).2 P rfl
      exact (hnhalt hhalt).elim

/-- **HMM (2013) Existential Depth-Boundedness Undecidability (Controlled `π`-Process Reduction):**
Existential depth-boundedness of `Minsky2CM`-controlled `π`-processes is neither recursively
enumerable nor computable (`¬ REPred` and `¬ ComputablePred`). -/
theorem hmm13_controlled_pi_existential_depthBounded_undecidable :
    ¬ REPred ControlledPiDepthBounded ∧ ¬ ComputablePred ControlledPiDepthBounded := by
  have heq : ControlledPiDepthBounded = TwoCounterHaltingᶜ := by
    funext M; exact propext (controlledPiDepthBounded_iff_not_twoCounterHalting M)
  rw [heq]
  have ⟨_, hnotcore, hnotcomp⟩ := twoCounterHalting_undecidable
  refine ⟨hnotcore, fun hc => hnotcomp ?_⟩
  obtain ⟨d, hd⟩ := hc
  let d' : DecidablePred TwoCounterHalting := fun M =>
    match d M with
    | isTrue h => isFalse (fun hm => h hm)
    | isFalse h => isTrue (by by_contra hm; exact h hm)
  refine ⟨d', (Computable.cond hd (Computable.const false) (Computable.const true)).of_eq fun M => ?_⟩
  by_cases hM : TwoCounterHalting M
  · have hnc : ¬ TwoCounterHaltingᶜ M := fun hc => hc hM
    rw [@decide_eq_false _ (d M) hnc, @decide_eq_true _ (d' M) hM]; rfl
  · have hcM : TwoCounterHaltingᶜ M := hM
    rw [@decide_eq_true _ (d M) hcM, @decide_eq_false _ (d' M) hM]; rfl

/-- Counter-boundedness predicate on `2`-counter Minsky machines: all reachable configurations from
`(0, 0, 0)` keep both registers bounded by some uniform `B : ℕ`. -/
def Minsky2Bounded : Set Minsky2CM :=
  {M | ∃ B : ℕ, ∀ t cfg, minskyStepN M t (mkCfg2 0 0 0) = some cfg →
    cfg.regs 0 ≤ B ∧ cfg.regs 1 ≤ B}

/-- Unary restriction-chain depth boundedness along a `2`-counter Minsky run: the `π`-calculus
restriction chains `chainState (cfg.regs 0)` and `chainState (cfg.regs 1)` stay uniformly bounded
in depth across all reachable configurations. -/
def CounterChainDepthBounded : Set Minsky2CM :=
  {M | ∃ k : ℕ, ∀ t cfg, minskyStepN M t (mkCfg2 0 0 0) = some cfg →
    (chainState (cfg.regs 0)).depth ≤ k ∧ (chainState (cfg.regs 1)).depth ≤ k}

/-- Auxiliary `nestNu` bound on `chainLinks n`: `chainLinks n` contains no `ν`-binders. -/
private theorem chainLinks_nestNu (n : ℕ) : (chainLinks n).nestNu = 0 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp [chainLinks, Proc.nestNu, Proc.lift, Proc.nestNu_rename, ih]

/-- Auxiliary upper bound on `(chainState n).depth`: `(chainState n).depth ≤ n + 1`. -/
theorem chainState_depth_le (n : ℕ) : (chainState n).depth ≤ n + 1 := by
  have hnest : (chainState n).nestNu = n + 1 := by
    have hwrap : ∀ (k : ℕ) (P : Term), (wrapNu k P).nestNu = k + P.nestNu := by
      intro k P
      induction k with
      | zero => simp [wrapNu]
      | succ m ih => simp [wrapNu, Proc.nestNu, ih]; omega
    simp [chainState, chainStepRepl, Proc.nestNu, hwrap, chainLinks_nestNu]
  exact le_trans (Nat.sInf_le ⟨chainState n, .refl _, rfl⟩) (le_of_eq hnest)

/-- `CounterChainDepthBounded` coincides identically with `Minsky2Bounded`. -/
theorem counterChainDepthBounded_iff_minsky2Bounded (M : Minsky2CM) :
    M ∈ CounterChainDepthBounded ↔ M ∈ Minsky2Bounded := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨2 ^ k, fun t cfg hcfg => ?_⟩
    obtain ⟨h0, h1⟩ := hk t cfg hcfg
    constructor
    · by_contra hgt
      have hge : 2 ^ k + 1 ≤ cfg.regs 0 := by omega
      have hlt : k < (chainState (cfg.regs 0)).depth :=
        depth_gt_of_simplePath (m := cfg.regs 0 + 1)
          (by have := Nat.two_pow_pos k; omega) (by omega) (chainState_simplePath (cfg.regs 0))
      omega
    · by_contra hgt
      have hge : 2 ^ k + 1 ≤ cfg.regs 1 := by omega
      have hlt : k < (chainState (cfg.regs 1)).depth :=
        depth_gt_of_simplePath (m := cfg.regs 1 + 1)
          (by have := Nat.two_pow_pos k; omega) (by omega) (chainState_simplePath (cfg.regs 1))
      omega
  · rintro ⟨B, hB⟩
    refine ⟨B + 1, fun t cfg hcfg => ?_⟩
    obtain ⟨h0, h1⟩ := hB t cfg hcfg
    exact ⟨le_trans (chainState_depth_le _) (by omega),
      le_trans (chainState_depth_le _) (by omega)⟩

/-- Lift a `2`-counter Minsky machine `M` into a `3`-counter machine `addStepCounter3 M` that
increments register `2` on every simulated step of `M` (2-instruction stride per source PC). -/
def addStepCounter3 (M : Minsky2CM) : MinskyMachine 3 :=
  ⟨((List.range M.prog.length).map fun i =>
      match M.prog[i]? with
      | none => [.halt, .halt]
      | some .halt => [.halt, .halt]
      | some (.inc r next) => [.inc 2 (2 * i + 1), .inc r.castSucc (2 * next)]
      | some (.decJump r nz ns) =>
          [.inc 2 (2 * i + 1), .decJump r.castSucc (2 * nz) (2 * ns)]).flatten⟩

/-- Total program length of `addStepCounter3 M` is `2 * M.prog.length`. -/
private theorem addStepCounter3_length (M : Minsky2CM) :
    (addStepCounter3 M).prog.length = 2 * M.prog.length := by
  unfold addStepCounter3
  rw [List.length_flatten, List.map_map]
  have hmap : (List.map (List.length ∘ fun i =>
      match (M.prog[i]? : Option (MinskyInstr 2)) with
      | none => ([.halt, .halt] : List (MinskyInstr 3))
      | some .halt => [.halt, .halt]
      | some (.inc r next) => [.inc 2 (2 * i + 1), .inc r.castSucc (2 * next)]
      | some (.decJump r nz ns) =>
          [.inc 2 (2 * i + 1), .decJump r.castSucc (2 * nz) (2 * ns)])
      (List.range M.prog.length)) = List.replicate M.prog.length 2 := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, Function.comp_def, List.getElem_range]
      rw [List.getElem_replicate]
      cases M.prog[i]? with
      | none => rfl
      | some ins => cases ins <;> rfl
  rw [hmap, List.sum_replicate, smul_eq_mul, Nat.mul_comm]

/-- Instruction lookup in `addStepCounter3 M` at `2 * i` and `2 * i + 1` for `i < M.prog.length`. -/
private theorem addStepCounter3_getElem? (M : Minsky2CM) {i : ℕ} (hi : i < M.prog.length) :
    (addStepCounter3 M).prog[2 * i]? =
      some (match M.prog[i] with
            | .halt => .halt
            | .inc _ _ => .inc 2 (2 * i + 1)
            | .decJump _ _ _ => .inc 2 (2 * i + 1)) ∧
    (addStepCounter3 M).prog[2 * i + 1]? =
      some (match M.prog[i] with
            | .halt => .halt
            | .inc r next => .inc r.castSucc (2 * next)
            | .decJump r nz ns => .decJump r.castSucc (2 * nz) (2 * ns)) := by
  let blk (j : ℕ) : List (MinskyInstr 3) :=
    match M.prog[j]? with
    | none => [.halt, .halt]
    | some .halt => [.halt, .halt]
    | some (.inc r next) => [.inc 2 (2 * j + 1), .inc r.castSucc (2 * next)]
    | some (.decJump r nz ns) =>
        [.inc 2 (2 * j + 1), .decJump r.castSucc (2 * nz) (2 * ns)]
  have hlen : ∀ j, (blk j).length = 2 := fun j => by
    dsimp only [blk]; cases M.prog[j]? with | none => rfl | some ins => cases ins <;> rfl
  have hflat : ∀ (l : List ℕ) (k : ℕ) (hk : k < l.length) (off : ℕ) (hoff : off < 2),
      ((l.map blk).flatten)[2 * k + off]? = (blk (l[k]))[off]? := by
    intro l
    induction l with
    | nil => intro k hk; cases hk
    | cons a rest ih =>
      intro k hk off hoff
      rw [List.map_cons, List.flatten_cons]
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
        rw [List.getElem?_append_left (by rw [hlen a]; exact hoff)]
      | succ m =>
        rw [List.getElem?_append_right (by rw [hlen a]; omega)]
        rw [hlen a]
        have hsub : 2 * (m + 1) + off - 2 = 2 * m + off := by omega
        rw [hsub]
        exact ih m (by simpa using hk) off hoff
  have h0 := hflat (List.range M.prog.length) i (by simpa using hi) 0 (by omega)
  have h1 := hflat (List.range M.prog.length) i (by simpa using hi) 1 (by omega)
  simp only [Nat.add_zero, List.getElem_range] at h0 h1
  have hblk_eq : blk i = match M.prog[i] with
      | .halt => [.halt, .halt]
      | .inc r next => [.inc 2 (2 * i + 1), .inc r.castSucc (2 * next)]
      | .decJump r nz ns => [.inc 2 (2 * i + 1), .decJump r.castSucc (2 * nz) (2 * ns)] := by
    dsimp only [blk]
    rw [List.getElem?_eq_getElem hi]
    cases M.prog[i] <;> rfl
  constructor
  · change ((List.range M.prog.length).map blk).flatten[2 * i]? = _
    rw [h0, hblk_eq]
    cases M.prog[i] <;> rfl
  · change ((List.range M.prog.length).map blk).flatten[2 * i + 1]? = _
    rw [h1, hblk_eq]
    cases M.prog[i] <;> rfl

/-- Single-step lockstep simulation of `M` inside `addStepCounter3 M` (advancing counter `2` by `1`). -/
private theorem addStepCounter3_step_some (M : Minsky2CM) {c c' : Minsky2Config} (s : ℕ)
    (hsome : minskyStep M c = some c') :
    minskyStepN (addStepCounter3 M) 2 (mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) =
      some (mkCfg3 (2 * c'.pc) (c'.regs 0) (c'.regs 1) (s + 1)) := by
  unfold minskyStep at hsome
  cases hpc : M.prog[c.pc]? with
  | none => rw [hpc] at hsome; cases hsome
  | some ins =>
    rw [hpc] at hsome
    have hi : c.pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc; cases hpc
    have hins : M.prog[c.pc] = ins := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hpc)
    obtain ⟨h0, h1⟩ := addStepCounter3_getElem? M hi
    rw [hins] at h0 h1
    cases ins with
    | halt => cases hsome
    | inc r next =>
      cases hsome
      have hs1 : minskyStep (addStepCounter3 M) (mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) =
          some (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) := by
        rw [minskyStep_inc (c := mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) h0]
        exact congrArg some (MinskyConfig.ext rfl (fun j : Fin 3 => by fin_cases j <;> rfl))
      have hs2 : minskyStep (addStepCounter3 M) (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) =
          some (mkCfg3 (2 * next) ((Function.update c.regs r (c.regs r + 1)) 0)
            ((Function.update c.regs r (c.regs r + 1)) 1) (s + 1)) := by
        rw [minskyStep_inc (c := mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) h1]
        exact congrArg some (MinskyConfig.ext rfl (fun j : Fin 3 => by
          fin_cases r <;> fin_cases j <;> simp [mkCfg3]))
      simpa [minskyStepN, detStepN, hs1] using hs2
    | decJump r nz ns =>
      dsimp only at hsome
      have hs1 : minskyStep (addStepCounter3 M) (mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) =
          some (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) := by
        rw [minskyStep_inc (c := mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) h0]
        exact congrArg some (MinskyConfig.ext rfl (fun j : Fin 3 => by fin_cases j <;> rfl))
      split_ifs at hsome with hzr
      · cases hsome
        have hzr3 : (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)).regs r.castSucc = 0 := by
          fin_cases r <;> simpa [mkCfg3] using hzr
        have hs2 : minskyStep (addStepCounter3 M)
            (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) =
            some (mkCfg3 (2 * nz) (c.regs 0) (c.regs 1) (s + 1)) :=
          minskyStep_decJump_zero (c := mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) h1 hzr3
        simpa [minskyStepN, detStepN, hs1] using hs2
      · cases hsome
        have hnz3 : (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)).regs r.castSucc ≠ 0 := by
          fin_cases r <;> simpa [mkCfg3] using hzr
        have hs2 : minskyStep (addStepCounter3 M)
            (mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) =
            some (mkCfg3 (2 * ns) ((Function.update c.regs r (c.regs r - 1)) 0)
              ((Function.update c.regs r (c.regs r - 1)) 1) (s + 1)) := by
          rw [minskyStep_decJump_succ
            (c := mkCfg3 (2 * c.pc + 1) (c.regs 0) (c.regs 1) (s + 1)) h1 hnz3]
          exact congrArg some (MinskyConfig.ext rfl (fun j : Fin 3 => by
            fin_cases r <;> fin_cases j <;> simp [mkCfg3]))
        simpa [minskyStepN, detStepN, hs1] using hs2

/-- Halted source configurations halt immediately in `addStepCounter3 M`. -/
private theorem addStepCounter3_step_none (M : Minsky2CM) {c : Minsky2Config} (s : ℕ)
    (hnone : minskyStep M c = none) :
    minskyStep (addStepCounter3 M) (mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) = none := by
  unfold minskyStep at hnone ⊢
  cases hpc : M.prog[c.pc]? with
  | none =>
    have hge : M.prog.length ≤ c.pc := List.getElem?_eq_none_iff.mp hpc
    have hge2 : (addStepCounter3 M).prog.length ≤ 2 * c.pc := by
      rw [addStepCounter3_length]; omega
    simp only [mkCfg3]
    rw [List.getElem?_eq_none hge2]
  | some ins =>
    rw [hpc] at hnone
    have hi : c.pc < M.prog.length := by
      by_contra hge
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hpc; cases hpc
    have hins : M.prog[c.pc] = ins := Option.some.inj (by rwa [List.getElem?_eq_getElem hi] at hpc)
    obtain ⟨h0, _⟩ := addStepCounter3_getElem? M hi
    rw [hins] at h0
    cases ins with
    | halt => simp only [mkCfg3]; rw [h0]
    | inc _ _ => cases hnone
    | decJump _ _ _ => dsimp only at hnone; split_ifs at hnone

/-- Multi-step lockstep simulation of `M` inside `addStepCounter3 M` tracking exact step count `n`. -/
private theorem addStepCounter3_stepN (M : Minsky2CM) (n : ℕ) {c c' : Minsky2Config} (s : ℕ)
    (h : minskyStepN M n c = some c') :
    minskyStepN (addStepCounter3 M) (2 * n) (mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) s) =
      some (mkCfg3 (2 * c'.pc) (c'.regs 0) (c'.regs 1) (s + n)) := by
  induction n generalizing c s with
  | zero =>
    have hEq : c = c' := Option.some.inj h
    subst hEq; simp [minskyStepN]
  | succ m ih =>
    rw [minskyStepN, detStepN_succ] at h
    cases h1 : minskyStep M c with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1, Option.bind_some] at h
      have hs1 := addStepCounter3_step_some M s h1
      have hs2 := ih (s + 1) h
      have hcomb := detStepN_trans (f := minskyStep (addStepCounter3 M)) hs1 hs2
      simpa [minskyStepN, Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2 (2 * m),
        Nat.add_comm 1 m] using hcomb

/-- Multi-step lifting through `compileKTo2`: any finite run in a `k`-counter machine lifts to a
finite run in `compileKTo2 M`. -/
private theorem compileKTo2_stepN {k : ℕ} (M : MinskyMachine k) (n : ℕ) {c c' : MinskyConfig k}
    (h : minskyStepN M n c = some c') :
    ∃ t, minskyStepN (compileKTo2 M) t (encodeKTo2Cfg M c) = some (encodeKTo2Cfg M c') := by
  induction n generalizing c with
  | zero =>
    have hEq : c = c' := Option.some.inj h
    subst hEq; exact ⟨0, rfl⟩
  | succ m ih =>
    rw [minskyStepN, detStepN_succ] at h
    cases h1 : minskyStep M c with
    | none => rw [h1] at h; cases h
    | some mid =>
      rw [h1, Option.bind_some] at h
      obtain ⟨t₁, _, ht₁⟩ := compileKTo2_step_some M h1
      obtain ⟨t₂, ht₂⟩ := ih h
      exact ⟨t₁ + t₂, detStepN_trans (f := minskyStep (compileKTo2 M)) ht₁ ht₂⟩

/-- Every halting `2`-counter machine is counter-bounded (`TwoCounterHalting ⊆ Minsky2Bounded`). -/
theorem minsky2Bounded_of_halts {M : Minsky2CM} (h : M ∈ TwoCounterHalting) :
    M ∈ Minsky2Bounded := by
  obtain ⟨T, c_end, hT⟩ := h
  let regMax (t : ℕ) : ℕ :=
    match minskyStepN M t (mkCfg2 0 0 0) with
    | none => 0
    | some cfg => max (cfg.regs 0) (cfg.regs 1)
  refine ⟨(Finset.range (T + 1)).sup regMax, fun t cfg hcfg => ?_⟩
  have hle : t ≤ T := le_of_detStepN_some_of_haltsIn hcfg hT
  have hmem : t ∈ Finset.range (T + 1) := Finset.mem_range.mpr (by omega)
  have hsup : regMax t ≤ (Finset.range (T + 1)).sup regMax := Finset.le_sup hmem
  simp only [regMax, hcfg] at hsup
  exact ⟨le_trans (le_max_left _ _) hsup, le_trans (le_max_right _ _) hsup⟩

/-- **Minsky `2`-Counter Boundedness Undecidability (`minsky2Bounded_undecidable`):**
Counter-boundedness `Minsky2Bounded : Set Minsky2CM` is undecidable (`¬ ComputablePred`). -/
theorem minsky2Bounded_undecidable : ¬ ComputablePred Minsky2Bounded := by
  intro hcomp
  obtain ⟨U, hU⟩ := exists_universal_two_counter
  let U3 : MinskyMachine 3 := addStepCounter3 U
  let U2 : Minsky2CM := compileKTo2 U3
  have hstep_sim : ∀ c : Minsky2Config,
      MinskyHaltsFrom U c ↔ MinskyHaltsFrom U3 (mkCfg3 (2 * c.pc) (c.regs 0) (c.regs 1) 0) := by
    intro c
    constructor
    · rintro ⟨n, c_end, hrun, hnone⟩
      exact ⟨2 * n, _, addStepCounter3_stepN U n 0 hrun, addStepCounter3_step_none U (0 + n) hnone⟩
    · intro h3
      by_contra hnh
      have htot : ∀ n, ∃ c', minskyStepN U n c = some c' := by
        intro n
        induction n with
        | zero => exact ⟨c, rfl⟩
        | succ m ih =>
          obtain ⟨cm, hcm⟩ := ih
          cases hs : minskyStep U cm with
          | none => exact (hnh ⟨m, cm, hcm, hs⟩).elim
          | some cm' =>
            exact ⟨cm', detStepN_trans (f := minskyStep U) hcm (by rwa [detStepN_one])⟩
      obtain ⟨T, c3_end, hT⟩ := h3
      obtain ⟨c', hc'⟩ := htot (T + 1)
      have h3step := addStepCounter3_stepN U (T + 1) 0 hc'
      have hle := le_of_detStepN_some_of_haltsIn h3step hT
      omega
  have hgodel_init : ∀ m : ℕ,
      encodeKTo2Cfg U3 (mkCfg3 0 m 0 0) = mkCfg2 0 (2 ^ m) 0 := by
    intro m
    have hpc0 : entryAddr U3 0 = 0 := rfl
    have hg : godelEncode 3 (mkCfg3 0 m 0 0).regs = 2 ^ m := by
      simp only [godelEncode, mkCfg3, Fin.prod_univ_three]
      change (nthPrime 0) ^ m * (nthPrime 1) ^ 0 * (nthPrime 2) ^ 0 = 2 ^ m
      have hp0 : nthPrime 0 = 2 := rfl
      rw [hp0, pow_zero, pow_zero, mul_one, mul_one]
    unfold encodeKTo2Cfg
    rw [hg]
    change mkCfg2 (entryAddr U3 0) (2 ^ m) 0 = mkCfg2 0 (2 ^ m) 0
    rw [hpc0]
  have hred_iff : ∀ c : Nat.Partrec.Code,
      prependInc0 (2 ^ (2 ^ Encodable.encode c)) U2 ∈ Minsky2Bounded ↔ (c.eval 0).Dom := by
    intro c
    let m := 2 ^ Encodable.encode c
    let M_c := prependInc0 (2 ^ m) U2
    constructor
    · intro hbd
      by_contra hndom
      have hnhU : ¬ MinskyHaltsFrom U (mkCfg2 0 m 0) := fun h => hndom ((hU c).mp h)
      have htotU : ∀ n, ∃ c', minskyStepN U n (mkCfg2 0 m 0) = some c' := by
        intro n
        induction n with
        | zero => exact ⟨mkCfg2 0 m 0, rfl⟩
        | succ r ih =>
          obtain ⟨cr, hcr⟩ := ih
          cases hs : minskyStep U cr with
          | none => exact (hnhU ⟨r, cr, hcr, hs⟩).elim
          | some cr' =>
            exact ⟨cr', detStepN_trans (f := minskyStep U) hcr (by rwa [detStepN_one])⟩
      obtain ⟨B, hB⟩ := hbd
      obtain ⟨c', hc'⟩ := htotU (B + 1)
      have h3run := addStepCounter3_stepN U (B + 1) 0 hc'
      obtain ⟨t2, ht2⟩ := compileKTo2_stepN U3 (2 * (B + 1)) h3run
      have hinit : encodeKTo2Cfg U3 (mkCfg3 (2 * (mkCfg2 0 m 0).pc) ((mkCfg2 0 m 0).regs 0)
          ((mkCfg2 0 m 0).regs 1) 0) = mkCfg2 0 (2 ^ m) 0 := hgodel_init m
      rw [hinit] at ht2
      have hpref : minskyStepN M_c (2 ^ m) (mkCfg2 0 0 0) = some (mkCfg2 (2 ^ m) (2 ^ m) 0) := by
        have hgen : ∀ r (hr : r ≤ 2 ^ m),
            minskyStepN M_c r (mkCfg2 0 0 0) = some (mkCfg2 r r 0) := by
          intro r hr
          induction r with
          | zero => rfl
          | succ q ih =>
            have hstep : minskyStep M_c (mkCfg2 q q 0) = some (mkCfg2 (q + 1) (q + 1) 0) := by
              apply minskyStep_inc0
              unfold M_c prependInc0
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_map,
                List.getElem?_range (by omega)]
              rfl
            exact detStepN_trans (f := minskyStep M_c) (ih (by omega)) (by rwa [detStepN_one])
        exact hgen (2 ^ m) le_rfl
      have hshift_step : ∀ (a b : Minsky2Config), minskyStep U2 a = some b →
          minskyStep M_c ⟨2 ^ m + a.pc, a.regs⟩ = some ⟨2 ^ m + b.pc, b.regs⟩ := by
        intro a b hs
        have hget : M_c.prog[2 ^ m + a.pc]? = (U2.prog[a.pc]?).map (shiftInstr (2 ^ m)) := by
          unfold M_c prependInc0 shiftProg
          rw [List.getElem?_append_right (by simp), List.length_map, List.length_range,
            Nat.add_sub_cancel_left, List.getElem?_map]
        unfold minskyStep at hs ⊢
        dsimp only
        rw [hget]
        cases hpc : U2.prog[a.pc]? with
        | none => rw [hpc] at hs; cases hs
        | some ins =>
          rw [hpc] at hs
          cases ins with
          | halt => cases hs
          | inc r next => cases hs; rfl
          | decJump r nz ns =>
            dsimp only [Option.map, shiftInstr] at hs ⊢
            split_ifs at hs ⊢ <;> (cases hs; rfl)
      have hshift_run : ∀ (n : ℕ) (a b : Minsky2Config), minskyStepN U2 n a = some b →
          minskyStepN M_c n ⟨2 ^ m + a.pc, a.regs⟩ = some ⟨2 ^ m + b.pc, b.regs⟩ := by
        intro n
        induction n with
        | zero => intro a b h; cases h; rfl
        | succ r ih =>
          intro a b h
          rw [minskyStepN, detStepN_succ] at h ⊢
          cases h1 : minskyStep U2 a with
          | none => rw [h1] at h; cases h
          | some mid =>
            rw [h1, Option.bind_some] at h
            rw [hshift_step a mid h1, Option.bind_some]
            exact ih mid b h
      have hfull := detStepN_trans (f := minskyStep M_c) hpref (hshift_run t2 _ _ ht2)
      have hbd0 := (hB (2 ^ m + t2) _ hfull).1
      have hge : B + 1 ≤ (encodeKTo2Cfg U3
          (mkCfg3 (2 * c'.pc) (c'.regs 0) (c'.regs 1) (0 + (B + 1)))).regs 0 := by
        simp only [encodeKTo2Cfg, mkCfg2_regs_zero, godelEncode, mkCfg3, Fin.prod_univ_three]
        change B + 1 ≤ (nthPrime 0) ^ (c'.regs 0) * (nthPrime 1) ^ (c'.regs 1) *
          (nthPrime 2) ^ (0 + (B + 1))
        have hp0 : 1 ≤ (nthPrime 0) ^ (c'.regs 0) := Nat.one_le_pow _ _ (by have := nthPrime_ge_two 0; omega)
        have hp1 : 1 ≤ (nthPrime 1) ^ (c'.regs 1) := Nat.one_le_pow _ _ (by have := nthPrime_ge_two 1; omega)
        have hp2 : 2 ≤ nthPrime 2 := nthPrime_ge_two 2
        have hpow : B + 1 ≤ (nthPrime 2) ^ (0 + (B + 1)) := by
          rw [Nat.zero_add]
          exact le_trans (Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left hp2 (B + 1))
        calc B + 1 ≤ (nthPrime 2) ^ (0 + (B + 1)) := hpow
          _ = 1 * 1 * (nthPrime 2) ^ (0 + (B + 1)) := by ring
          _ ≤ (nthPrime 0) ^ (c'.regs 0) * (nthPrime 1) ^ (c'.regs 1) *
              (nthPrime 2) ^ (0 + (B + 1)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul hp0 hp1)
      dsimp only at hbd0
      omega
    · intro hdom
      have hhaltU : MinskyHaltsFrom U (mkCfg2 0 m 0) := (hU c).mpr hdom
      have hhaltU3 : MinskyHaltsFrom U3 (mkCfg3 0 m 0 0) := (hstep_sim (mkCfg2 0 m 0)).mp hhaltU
      have hhaltU2 : MinskyHaltsFrom U2 (mkCfg2 0 (2 ^ m) 0) := by
        rw [← hgodel_init m]
        exact (minsky_k_to_2_simulation U3 (mkCfg3 0 m 0 0)).1.mp hhaltU3
      have hhaltMc : M_c ∈ TwoCounterHalting := (halts_prependInc0_iff (2 ^ m) U2).mpr hhaltU2
      exact minsky2Bounded_of_halts hhaltMc
  have hpow1 : Primrec (fun n : ℕ => 2 ^ n) := by
    have hstep : Primrec₂ (fun (_ : ℕ) (acc : ℕ) => 2 * acc) :=
      Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
    refine (Primrec.nat_rec₁ (1 : ℕ) hstep).of_eq fun n => ?_
    induction n with
    | zero => rfl
    | succ r ih => rw [pow_succ', ← ih]
  have hpow2 : Primrec (fun c : Nat.Partrec.Code => 2 ^ (2 ^ Encodable.encode c)) :=
    hpow1.comp (hpow1.comp Primrec.encode)
  have hred : Computable (fun c : Nat.Partrec.Code =>
      prependInc0 (2 ^ (2 ^ Encodable.encode c)) U2) :=
    ((primrec_prependInc0_fixed U2).comp hpow2).to_comp
  obtain ⟨d, hd⟩ := hcomp
  have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    classical
    refine ⟨inferInstance, (hd.comp hred).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    exact hred_iff c
  exact ComputablePred.halting_problem 0 hhalt

/-- **HMM (2013) Existential Depth-Boundedness Undecidability (Unary Restriction-Chain Depth):**
Deciding whether there exists `k : ℕ` bounding the `π`-calculus restriction-chain depth
`(chainState (cfg.regs 0)).depth` and `(chainState (cfg.regs 1)).depth` along all reachable
configurations of a `2`-counter Minsky machine is undecidable (`¬ ComputablePred`). -/
theorem hmm13_counter_chain_depthBounded_undecidable :
    ¬ ComputablePred CounterChainDepthBounded := by
  have heq : CounterChainDepthBounded = Minsky2Bounded := by
    ext M; exact counterChainDepthBounded_iff_minsky2Bounded M
  rw [heq]
  exact minsky2Bounded_undecidable

end PNP.DepthBoundedPiForwardIdealCore

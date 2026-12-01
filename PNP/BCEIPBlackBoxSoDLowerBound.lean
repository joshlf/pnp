/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Perm
import PNP.BCEIPBlackBoxSoDCore
import PNP.BCEIPBlackBoxSoDLagrangeCore

/-!
# Split-Activity Sink-of-DAG (`sodProblem`) Lower Bound Against Sherali–Adams

This module proves an exponential Unary Sherali–Adams (`uSA`) lower bound for the
split-activity Sink-of-DAG (`sodProblem n`) family using `sodSAQueryDomain` from
`PNP.BCEIPBlackBoxSoDCore` and `poly_lagrange_or_bound` from `PNP.BCEIPBlackBoxSoDLagrangeCore`:

1. **One-Step-Closed Non-Witnessing Sherali–Adams Preprocessing (`sodPreprocessSAProof`):**
   Expands every conical junta term of an `SAPolyProof (sodSAAxioms n)` through `sodCloseSubtree`
   (`K = 0`), eliminates all witnessing leaves via `(sodSAQueryDomain n).pathKills`, and preserves
   `deg ≤ 3 * d + 2`, `sodClosed1Step`, `sodHasTrueOfFalse`, and `sodWitSol = none`.
2. **Stage/Swap Involution Lemma & Exponential `(8 / 5)^{sodSub n}` Iteration (`sod_saPoly_degree_lower_bound`):**
   Embeds `z : Fin (sodSub n - 1) → Bool` and row permutations `π` across `sodSub n - 1` disjoint
   column blocks, proves the exact swap-involution identity `(1 + |z|) · Q(z) = ∑_π (denom + J)`,
   and amplifies the clean-up lower bound by `(8 / 5)` per stage over `sodSub n - 1` stages.
-/

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.FiniteSearch
open PNP.SheraliAdamsCore
open PNP.BCEIPTFNP

/-! ## Section 2: One-Step-Closed Non-Witnessing Sherali–Adams Preprocessing -/

/-- Functional one-hot assignment `sodAssign n f` encoding `f : sodQ n → sodAns n`. -/
def sodAssign (n : Nat) (f : sodQ n → sodAns n) : Assignment (sodVarCount n) :=
  fun w => let qa := decodeSodVar n w; decide (f qa.1 = qa.2)

private theorem sodAssign_sodVar (n : Nat) (f : sodQ n → sodAns n) (q : sodQ n) (a : sodAns n) :
    sodAssign n f (sodVar n q a) = decide (f q = a) := by
  dsimp only [sodAssign]
  rw [decodeSodVar_sodVar]

private theorem sodLit_eval_sodAssign_eq (n : Nat) (f : sodQ n → sodAns n)
    (l : PigeonholeTreeResolution.Lit (sodVarCount n)) :
    l.eval (sodAssign n f) =
      ((f (decodeSodVar n l.var).1 == (decodeSodVar n l.var).2) == l.sign) := by
  dsimp only [PigeonholeTreeResolution.Lit.eval, sodAssign]
  cases l.sign <;> cases h : decide (f (decodeSodVar n l.var).1 = (decodeSodVar n l.var).2) <;>
    simp_all

/-- Decision tree evaluating a deduplicated literal list of a `JuntaTerm (sodVarCount n)`. -/
def sodJuntaEvalDT (n : Nat) :
    List (PigeonholeTreeResolution.Lit (sodVarCount n)) → QueryDT (sodQ n) (sodAns n) Bool
  | [] => .leaf true
  | l :: rest =>
    let qa := decodeSodVar n l.var
    .branch qa.1 fun a =>
      if (a == qa.2) == l.sign then sodJuntaEvalDT n rest else .leaf false

private theorem sodJuntaEvalDT_depth (n : Nat) :
    ∀ L : List (PigeonholeTreeResolution.Lit (sodVarCount n)),
      (sodJuntaEvalDT n L).DepthLe L.length
  | [] => trivial
  | l :: rest => fun a => by
    dsimp only [sodJuntaEvalDT]
    split_ifs
    · exact sodJuntaEvalDT_depth n rest
    · exact QueryDT.depthLe_mono (Nat.zero_le _) (show QueryDT.DepthLe 0 (.leaf false) from trivial)

private theorem sodJuntaEvalDT_eval (n : Nat)
    (L : List (PigeonholeTreeResolution.Lit (sodVarCount n))) (f : sodQ n → sodAns n) :
    (sodJuntaEvalDT n L).eval f = L.all (fun l => l.eval (sodAssign n f)) := by
  induction L with
  | nil => rfl
  | cons l rest ih =>
    dsimp only [sodJuntaEvalDT, QueryDT.eval, List.all_cons]
    have hl := sodLit_eval_sodAssign_eq n f l
    rw [hl]
    split_ifs with hc
    · rw [hc, Bool.true_and, ih]
    · have hf : ((f (decodeSodVar n l.var).1 == (decodeSodVar n l.var).2) == l.sign) = false :=
        Bool.eq_false_iff.mpr hc
      rw [hf, Bool.false_and]
      rfl

private theorem dedupLits_all_eval {V : Nat} (lits : List (PigeonholeTreeResolution.Lit V))
    (a : Assignment V) :
    (DAGResolutionWidthSize.dedupLits lits).all (fun l => l.eval a) =
      lits.all (fun l => l.eval a) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  constructor
  · intro h l hl
    exact h l (DAGResolutionWidthSize.mem_dedupLits.mpr hl)
  · intro h l hl
    exact h l (DAGResolutionWidthSize.mem_dedupLits.mp hl)

private theorem list_sum_map_flatMap {α β : Type*} (l : List α) (g : α → List β) (w : β → Int) :
    ((l.flatMap g).map w).sum = (l.map fun a => ((g a).map w).sum).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private theorem partialLeaves_true_sum_eval {Q Ans : Type*} [DecidableEq Q] [DecidableEq Ans]
    (ansList : List Ans) (hndA : ansList.Nodup) (hcomp : ∀ a : Ans, a ∈ ansList)
    (f : Q → Ans) :
    ∀ (t : QueryDT Q Ans Bool) (ρ₀ : List (Q × Ans)),
      NodupKeys ρ₀ → (∀ p ∈ ρ₀, f p.1 = p.2) →
      ((partialLeaves ansList t ρ₀).map fun lf =>
        if lf.2 && decide (∀ p ∈ lf.1, f p.1 = p.2) then (1 : Int) else 0).sum =
      if t.eval f = true then 1 else 0
  | .leaf b, ρ₀, _, hρ => by
    simp only [partialLeaves, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      QueryDT.eval, decide_eq_true hρ]
    cases b <;> rfl
  | .branch q k, ρ₀, hnd₀, hρ₀ => by
    have hrhs : (if (QueryDT.branch q k).eval f = true then (1 : Int) else 0) =
        if (k (f q)).eval f = true then 1 else 0 := by
      cases h : (k (f q)).eval f <;> simp [QueryDT.eval, h]
    rw [hrhs]
    conv_lhs => rw [partialLeaves]
    cases hlu : ρ₀.lookup q with
    | some a =>
      dsimp only
      have ha_eq : f q = a := hρ₀ (q, a) (mem_of_lookup_some hlu)
      rw [ha_eq]
      exact partialLeaves_true_sum_eval ansList hndA hcomp f (k a) ρ₀ hnd₀ hρ₀
    | none =>
      dsimp only
      rw [list_sum_map_flatMap]
      have hfq_mem : f q ∈ ansList := hcomp (f q)
      have hnd_ext : NodupKeys ((q, f q) :: ρ₀) :=
        List.nodup_cons.mpr ⟨not_mem_fst_of_lookup_none hlu, hnd₀⟩
      have hρ_ext : ∀ p ∈ ((q, f q) :: ρ₀), f p.1 = p.2 := fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · rfl
        · exact hρ₀ p hp'
      have hih := partialLeaves_true_sum_eval ansList hndA hcomp f (k (f q))
        ((q, f q) :: ρ₀) hnd_ext hρ_ext
      have hother : ∀ a ∈ ansList, a ≠ f q →
          ((partialLeaves ansList (k a) ((q, a) :: ρ₀)).map fun lf =>
            if lf.2 && decide (∀ p ∈ lf.1, f p.1 = p.2) then (1 : Int) else 0).sum = 0 := by
        intro a _ hne
        refine List.sum_eq_zero fun r hr => ?_
        obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hr
        have hsub := partialLeaves_subset ansList (k a) hlf
        have hnot : ¬ (∀ p ∈ lf.1, f p.1 = p.2) := fun hall =>
          hne (hall (q, a) (hsub List.mem_cons_self)).symm
        simp only [decide_eq_false hnot, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hsum_single : ∀ (l : List Ans) (hl : l.Nodup) (g : Ans → Int),
          f q ∈ l → (∀ a ∈ l, a ≠ f q → g a = 0) → (l.map g).sum = g (f q) := by
        intro l hl g hmem ho
        induction l with
        | nil => cases hmem
        | cons a rest ihr =>
          have hl' := List.nodup_cons.mp hl
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · have hr0 : (rest.map g).sum = 0 := List.sum_eq_zero fun r hr => by
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
              exact ho x (List.mem_cons_of_mem _ hx) (fun h => hl'.1 (h ▸ hx))
            rw [hr0, add_zero]
          · have ha0 : g a = 0 := ho a List.mem_cons_self (fun h => hl'.1 (h ▸ hrest))
            rw [ha0, zero_add]
            exact ihr hl'.2 hrest fun x hx hne => ho x (List.mem_cons_of_mem _ hx) hne
      rw [hsum_single ansList hndA _ hfq_mem hother]
      exact hih

/-- Kept leaf invariant: every `(r, c, false)` query in `path` has a matching `(r, c, true)` query. -/
private def sodHasTrueOfFalse (n : Nat) (ρ : List (sodQ n × sodAns n)) : Prop :=
  ∀ r c c', ((r, c, false), c') ∈ ρ → ∃ a₀, ((r, c, true), a₀) ∈ ρ

private theorem lb_partialLeaves_branch_elim {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) (q : Q) (k : Ans → QueryDT Q Ans Out)
    (ρ₀ ρ : List (Q × Ans)) (out : Out) (hnd : NodupKeys ρ₀)
    (hmem : (ρ, out) ∈ partialLeaves ansList (.branch q k) ρ₀) :
    ∃ a ρ₁, (q, a) ∈ ρ₁ ∧ ρ₁ ⊆ ρ ∧ NodupKeys ρ₁ ∧
      (∀ p ∈ ρ₀, p ∈ ρ₁) ∧ (∀ p ∈ ρ₁, p = (q, a) ∨ p ∈ ρ₀) ∧
      (ρ, out) ∈ partialLeaves ansList (k a) ρ₁ := by
  unfold partialLeaves at hmem
  cases hlu : ρ₀.lookup q with
  | some a =>
    rw [hlu] at hmem
    have hq : (q, a) ∈ ρ₀ := mem_of_lookup_some hlu
    exact ⟨a, ρ₀, hq, partialLeaves_subset ansList (k a) hmem, hnd,
      fun _ hp => hp, fun _ hp => Or.inr hp, hmem⟩
  | none =>
    rw [hlu] at hmem
    obtain ⟨a, _, ha_mem⟩ := List.mem_flatMap.mp hmem
    have hnq : q ∉ ρ₀.map Prod.fst := not_mem_fst_of_lookup_none hlu
    have hnd₁ : NodupKeys ((q, a) :: ρ₀) := List.nodup_cons.mpr ⟨hnq, hnd⟩
    refine ⟨a, (q, a) :: ρ₀, List.mem_cons_self, partialLeaves_subset ansList (k a) ha_mem,
      hnd₁, fun _ hp => List.mem_cons_of_mem _ hp, fun p hp => List.mem_cons.mp hp, ha_mem⟩

private theorem sodCloseSubtree_hasTrue (n : Nat) {Out : Type*} :
    ∀ (t : QueryDT (sodQ n) (sodAns n) Out) (acc ρ₀ ρ : List (sodQ n × sodAns n)) (out : Out),
      NodupKeys ρ₀ → sodHasTrueOfFalse n ρ₀ →
      (ρ, out) ∈ partialLeaves (List.finRange (sodSide n)) (sodCloseSubtree n 0 t acc) ρ₀ →
      sodHasTrueOfFalse n ρ
  | .leaf out, acc, ρ₀, ρ, out', _, htrue₀, hmem => by
    have hd := sodCloseSubtree_depth n 0 (.leaf out) acc (show QueryDT.DepthLe 0 (.leaf out) from trivial)
    cases htree : sodCloseSubtree n 0 (.leaf out) acc with
    | branch q k => rw [htree] at hd; exact False.elim hd
    | leaf o =>
      rw [htree] at hmem
      simp only [partialLeaves, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, _⟩
      exact htrue₀
  | .branch q k, acc, ρ₀, ρ, out', hnd₀, htrue₀, hmem => by
    dsimp only [sodCloseSubtree] at hmem
    by_cases hq : q.2.2 = true
    · simp only [hq, ↓reduceDIte] at hmem
      obtain ⟨a, ρ₁, _, _, hnd₁, hsub₁₀, hor₁, hmem₁⟩ :=
        lb_partialLeaves_branch_elim _ q _ ρ₀ ρ out' hnd₀ hmem
      have htrue₁ : sodHasTrueOfFalse n ρ₁ := fun r c c' hm => by
        rcases hor₁ _ hm with heq | hm₀
        · have hb := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq
          dsimp only at hb
          rw [← hb] at hq
          cases hq
        · obtain ⟨a₀, ha₀⟩ := htrue₀ r c c' hm₀
          exact ⟨a₀, hsub₁₀ _ ha₀⟩
      exact sodCloseSubtree_hasTrue n (k a) ((q, a) :: acc) ρ₁ ρ out' hnd₁ htrue₁ hmem₁
    · rw [dite_eq_right_of_eq_false (eq_false hq)] at hmem
      obtain ⟨c', ρ₁, hc', _, hnd₁, hsub₁₀, hor₁, hmem₁⟩ :=
        lb_partialLeaves_branch_elim _ q _ ρ₀ ρ out' hnd₀ hmem
      obtain ⟨a₀, ρ₂, ha₀, _, hnd₂, hsub₂₁, hor₂, hmem₂⟩ :=
        lb_partialLeaves_branch_elim _ (q.1, q.2.1, true) _ ρ₁ ρ out' hnd₁ hmem₁
      have htrue₂ : sodHasTrueOfFalse n ρ₂ := fun r c c'' hm => by
        rcases hor₂ _ hm with heq₂ | hm₁
        · have hb := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq₂
          cases hb
        · rcases hor₁ _ hm₁ with heq₁ | hm₀
          · have hq₁ : r = q.1 ∧ c = q.2.1 := by
              have hr := congrArg (fun p : sodQ n × sodAns n => p.1.1) heq₁
              have hc := congrArg (fun p : sodQ n × sodAns n => p.1.2.1) heq₁
              exact ⟨hr, hc⟩
            rw [hq₁.1, hq₁.2]
            exact ⟨a₀, ha₀⟩
          · obtain ⟨a', ha'⟩ := htrue₀ r c c'' hm₀
            exact ⟨a', hsub₂₁ _ (hsub₁₀ _ ha')⟩
      by_cases hr : q.1.val + 1 < sodSide n
      · simp only [hr, ↓reduceDIte] at hmem₂
        obtain ⟨a₁, ρ₃, _, _, hnd₃, hsub₃₂, hor₃, hmem₃⟩ :=
          lb_partialLeaves_branch_elim _ (⟨q.1.val + 1, hr⟩, c', true) _ ρ₂ ρ out' hnd₂ hmem₂
        have htrue₃ : sodHasTrueOfFalse n ρ₃ := fun r c c'' hm => by
          rcases hor₃ _ hm with heq₃ | hm₂
          · have hb := congrArg (fun p : sodQ n × sodAns n => p.1.2.2) heq₃
            cases hb
          · obtain ⟨a', ha'⟩ := htrue₂ r c c'' hm₂
            exact ⟨a', hsub₃₂ _ ha'⟩
        exact sodCloseSubtree_hasTrue n (k c') _ ρ₃ ρ out' hnd₃ htrue₃ hmem₃
      · simp only [hr, ↓reduceDIte] at hmem₂
        exact sodCloseSubtree_hasTrue n (k c') _ ρ₂ ρ out' hnd₂ htrue₂ hmem₂

/-- Kept leaf term produced by preprocessing an `SAPolyProof (sodSAAxioms n)`. -/
structure SodKeptLeaf (n : Nat) where
  coeff : Nat
  path : List (sodQ n × sodAns n)
  nodup : NodupKeys path
  closed : sodClosed1Step n path
  hasTrue : sodHasTrueOfFalse n path
  nonwit : sodWitSol n path = none
  len_le : Nat

/-- Signed axiom term used in the preprocessed Sherali–Adams linear identity over `sodAssign`. -/
structure SodSignedAxTerm (n : Nat) where
  coeff : Int
  junta : JuntaTerm (sodVarCount n)
  axIdx : Nat
  axIdx_lt : axIdx < (sodSAAxioms n).length

private theorem sodStartAx_mem' (n : Nat) : sodStartAx n ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_append_right _ (List.mem_singleton.mpr rfl))))

private theorem sodBotAx_mem' (n : Nat) (c : Fin (sodSide n)) :
    sodBotAx n c ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨c, List.mem_finRange c, rfl⟩)))

private theorem sodEdgeAx_mem' (n : Nat) (r : Fin (sodSide n - 1)) (c c' : Fin (sodSide n)) :
    sodEdgeAx n r c c' ∈ sodSAAxioms n := by
  dsimp only [sodSAAxioms]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, List.mem_finRange r,
    List.mem_flatMap.mpr ⟨c, List.mem_finRange c,
      List.mem_map.mpr ⟨c', List.mem_finRange c', rfl⟩⟩⟩)

private def findListIdx {α : Type*} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = a then 0 else findListIdx a xs + 1

private theorem findListIdx_getD {α : Type*} [DecidableEq α] {a d : α} :
    ∀ {xs : List α}, a ∈ xs →
      findListIdx a xs < xs.length ∧ xs.getD (findListIdx a xs) d = a
  | [], ha => nomatch ha
  | x :: xs, ha => by
    dsimp only [findListIdx]
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte, List.length_cons, Nat.zero_lt_succ, List.getD_cons_zero, true_and]
    · simp only [hxa, ↓reduceIte, List.length_cons, List.getD_cons_succ]
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact False.elim (hxa rfl)
      · have ih := findListIdx_getD (d := d) hxs
        exact ⟨Nat.succ_lt_succ ih.1, ih.2⟩

private theorem list_find?_spec {α : Type*} {p : α → Bool} :
    ∀ {xs : List α} {a : α}, xs.find? p = some a → a ∈ xs ∧ p a = true
  | [], _, h => by simp at h
  | x :: xs, a, h => by
    dsimp only [List.find?] at h
    cases hpx : p x with
    | true =>
      rw [hpx] at h
      dsimp only at h
      injection h with hxa
      subst hxa
      exact ⟨List.mem_cons_self, hpx⟩
    | false =>
      rw [hpx] at h
      dsimp only at h
      obtain ⟨hm, hp⟩ := list_find?_spec h
      exact ⟨List.mem_cons_of_mem _ hm, hp⟩

private theorem sodPathJunta_eval_sodAssign (n : Nat) (ρ : List (sodQ n × sodAns n))
    (f : sodQ n → sodAns n) :
    (sodPathJunta n ρ).toMLPoly.eval (sodAssign n f) =
      if ∀ p ∈ ρ, f p.1 = p.2 then 1 else 0 := by
  rcases sodPathJunta_eval_zero_or_one n ρ (sodAssign n f) with h0 | h1
  · have hnot : ¬ (∀ p ∈ ρ, f p.1 = p.2) := by
      intro hall
      have he1 : (sodPathJunta n ρ).toMLPoly.eval (sodAssign n f) = 1 :=
        (sodPathJunta_eval_eq_one_iff n ρ (sodAssign n f)).mpr fun p hp => by
          rw [sodAssign_sodVar, decide_eq_true (hall p hp)]
      omega
    rw [h0]
    exact (ite_eq_right_iff.mpr fun h => False.elim (hnot h)).symm
  · have hall : ∀ p ∈ ρ, f p.1 = p.2 := fun p hp =>
      of_decide_eq_true (by
        have := (sodPathJunta_eval_eq_one_iff n ρ (sodAssign n f)).mp h1 p hp
        rwa [sodAssign_sodVar] at this)
    rw [h1]
    exact (ite_eq_left_iff.mpr fun h => False.elim (h hall)).symm

private def sodWitSolAxIdx (n : Nat) (ρ : List (sodQ n × sodAns n)) : Nat :=
  if ρ.any (fun p => decide (p.1 = (sodFin0 n, sodFin0 n, true) ∧ p.2 ≠ sodFin1 n)) then
    findListIdx (sodStartAx n) (sodSAAxioms n)
  else
    match ρ.find? fun p =>
        decide (p.1.1.val + 1 = sodSide n ∧ p.1.2.2 = true ∧ p.2 = sodFin1 n) with
    | some p => findListIdx (sodBotAx n p.1.2.1) (sodSAAxioms n)
    | none =>
      match ρ.find? fun p =>
          if hr : p.1.1.val + 1 < sodSide n then
            p.1.2.2 == false &&
              ρ.any (fun p₁ => decide (p₁ = ((p.1.1, p.1.2.1, true), sodFin1 n))) &&
              ρ.any (fun p₂ => decide (p₂.1 = (⟨p.1.1.val + 1, hr⟩, p.2, true) ∧ p₂.2 ≠ sodFin1 n))
          else false with
      | some p =>
        if _hr : p.1.1.val + 1 < sodSide n then
          findListIdx (sodEdgeAx n ⟨p.1.1.val, by omega⟩ p.1.2.1 p.2) (sodSAAxioms n)
        else 0
      | none => 0

private theorem sodWitSolAxIdx_spec (n : Nat) (ρ : List (sodQ n × sodAns n))
    (s : Fin (sodSide n) × Fin (sodSide n)) (hs : sodWitSol n ρ = some s) :
    sodWitSolAxIdx n ρ < (sodSAAxioms n).length ∧
      ∀ f : sodQ n → sodAns n, (∀ p ∈ ρ, f p.1 = p.2) →
        ((sodSAAxioms n).getD (sodWitSolAxIdx n ρ) (MLPoly.zero (sodVarCount n))).eval
          (sodAssign n f) = -1 := by
  dsimp only [sodWitSol] at hs
  dsimp only [sodWitSolAxIdx]
  by_cases h1 :
      ρ.any (fun p => decide (p.1 = (sodFin0 n, sodFin0 n, true) ∧ p.2 ≠ sodFin1 n)) = true
  · simp only [h1, ↓reduceIte]
    obtain ⟨p, hp, hdp⟩ := List.any_eq_true.mp h1
    obtain ⟨hp1, hp2⟩ := of_decide_eq_true hdp
    have hmem := sodStartAx_mem' n
    have hidx := findListIdx_getD (d := MLPoly.zero (sodVarCount n)) hmem
    refine ⟨hidx.1, fun f hf => ?_⟩
    rw [hidx.2, sodStartAx_eval, sodAssign_sodVar]
    have hfp : f (sodFin0 n, sodFin0 n, true) = p.2 := hp1 ▸ hf p hp
    rw [hfp]
    simp only [decide_eq_false hp2, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    cases h2 :
        ρ.find? (fun p =>
          decide (p.1.1.val + 1 = sodSide n ∧ p.1.2.2 = true ∧ p.2 = sodFin1 n)) with
    | some p =>
      dsimp only
      obtain ⟨hp, hdp⟩ := list_find?_spec h2
      obtain ⟨hrow, hb, ha⟩ := of_decide_eq_true hdp
      have hmem := sodBotAx_mem' n p.1.2.1
      have hidx := findListIdx_getD (d := MLPoly.zero (sodVarCount n)) hmem
      refine ⟨hidx.1, fun f hf => ?_⟩
      rw [hidx.2, sodBotAx_eval, sodAssign_sodVar]
      have hsub := sodSide_ge n
      have hp1 : p.1 = (⟨sodSide n - 1, by omega⟩, p.1.2.1, true) := by
        rcases p with ⟨⟨r0, c0, b0⟩, a0⟩
        dsimp only at hrow hb ⊢
        subst hb
        have hr0 : r0 = ⟨sodSide n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hr0]
      have hfeq : f (⟨sodSide n - 1, by omega⟩, p.1.2.1, true) = sodFin1 n := by
        have := hf p hp
        rw [hp1, ha] at this
        exact this
      rw [hfeq]
      simp only [decide_true, ↓reduceIte]
    | none =>
      rw [h2] at hs
      dsimp only at hs ⊢
      cases h3 : ρ.find? (fun p =>
          if hr : p.1.1.val + 1 < sodSide n then
            p.1.2.2 == false &&
              ρ.any (fun p₁ => decide (p₁ = ((p.1.1, p.1.2.1, true), sodFin1 n))) &&
              ρ.any (fun p₂ => decide (p₂.1 = (⟨p.1.1.val + 1, hr⟩, p.2, true) ∧ p₂.2 ≠ sodFin1 n))
          else false) with
      | none => rw [h3] at hs; cases hs
      | some p =>
        dsimp only
        obtain ⟨hp, hdp⟩ := list_find?_spec h3
        by_cases hr : p.1.1.val + 1 < sodSide n
        · simp only [hr, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq, List.any_eq_true,
            decide_eq_true_eq] at hdp
          simp only [hr, ↓reduceDIte]
          obtain ⟨⟨hb, ⟨p₁, hp₁, hp₁eq⟩⟩, ⟨p₂, hp₂, hp₂1, hp₂2⟩⟩ := hdp
          let r : Fin (sodSide n - 1) := ⟨p.1.1.val, by omega⟩
          have hmem := sodEdgeAx_mem' n r p.1.2.1 p.2
          have hidx := findListIdx_getD (d := MLPoly.zero (sodVarCount n)) hmem
          refine ⟨hidx.1, fun f hf => ?_⟩
          change ((sodSAAxioms n).getD (findListIdx (sodEdgeAx n r p.1.2.1 p.2) (sodSAAxioms n))
            (MLPoly.zero (sodVarCount n))).eval (sodAssign n f) = -1
          rw [hidx.2, sodEdgeAx_eval, sodAssign_sodVar, sodAssign_sodVar, sodAssign_sodVar]
          have hq1 : (⟨r.val, by omega⟩, p.1.2.1, true) = (p.1.1, p.1.2.1, true) := by
            have hreq : (⟨r.val, by omega⟩ : Fin (sodSide n)) = p.1.1 := Fin.ext rfl
            rw [hreq]
          have hf1 : f (⟨r.val, by omega⟩, p.1.2.1, true) = sodFin1 n := by
            rw [hq1]
            have := hf p₁ hp₁
            rw [hp₁eq] at this
            exact this
          have hq2 : (⟨r.val, by omega⟩, p.1.2.1, false) = p.1 := by
            rcases p with ⟨⟨r0, c0, b0⟩, a0⟩
            dsimp only at hb ⊢
            subst hb
            have hreq : (⟨r.val, by omega⟩ : Fin (sodSide n)) = r0 := Fin.ext rfl
            rw [hreq]
          have hf2 : f (⟨r.val, by omega⟩, p.1.2.1, false) = p.2 := by
            rw [hq2]
            exact hf p hp
          have hq3 : ((⟨r.val + 1, by omega⟩ : Fin (sodSide n)), p.2, true) =
              (⟨p.1.1.val + 1, hr⟩, p.2, true) := by
            have hreq : (⟨r.val + 1, by omega⟩ : Fin (sodSide n)) = ⟨p.1.1.val + 1, hr⟩ :=
              Fin.ext rfl
            rw [hreq]
          have hf3 : f (⟨r.val + 1, by omega⟩, p.2, true) = p₂.2 := by
            rw [hq3, ← hp₂1]
            exact hf p₂ hp₂
          rw [hf1, hf2, hf3]
          simp only [decide_true, decide_eq_false hp₂2, ↓reduceIte, Bool.false_eq_true]
          ring
        · simp only [hr, ↓reduceDIte] at hdp
          cases hdp

private theorem partialLeaves_length_le_pow {Q Ans Out : Type*} [DecidableEq Q]
    (ansList : List Ans) (hpos : 1 ≤ ansList.length) :
    ∀ (depth : Nat) (t : QueryDT Q Ans Out) (ρ₀ : List (Q × Ans)),
      t.DepthLe depth →
      (partialLeaves ansList t ρ₀).length ≤ ansList.length ^ depth
  | 0, .leaf _, _, _ => by simp [partialLeaves]
  | 0, .branch _ _, _, ht => False.elim ht
  | _ + 1, .leaf _, _, _ => by
    simp only [partialLeaves, List.length_singleton, Nat.pow_succ]
    exact Nat.le_trans hpos (Nat.le_mul_of_pos_left _ (Nat.pow_pos hpos))
  | k + 1, .branch q f, ρ₀, ht => by
    rw [partialLeaves]
    cases hlu : ρ₀.lookup q with
    | some a =>
      dsimp only
      have ih := partialLeaves_length_le_pow ansList hpos k (f a) ρ₀ (ht a)
      refine Nat.le_trans ih ?_
      rw [Nat.pow_succ]
      exact Nat.le_mul_of_pos_right _ hpos
    | none =>
      dsimp only
      rw [List.length_flatMap]
      have hle_each : ∀ a ∈ ansList, (partialLeaves ansList (f a) ((q, a) :: ρ₀)).length ≤
          ansList.length ^ k := fun a _ =>
        partialLeaves_length_le_pow ansList hpos k (f a) ((q, a) :: ρ₀) (ht a)
      have hsum_le : ∀ (l : List Ans),
          (l.map fun a => (partialLeaves ansList (f a) ((q, a) :: ρ₀)).length).sum ≤
            l.length * ansList.length ^ k := by
        intro l
        induction l with
        | nil => simp
        | cons a rest ihr =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have h1 := partialLeaves_length_le_pow ansList hpos k (f a) ((q, a) :: ρ₀) (ht a)
          nlinarith
      rw [Nat.pow_succ, Nat.mul_comm]
      exact hsum_le ansList

private theorem list_map_mul_const_sum {α : Type*} (c : Int) (l : List α) (w : α → Int) :
    (l.map fun x => c * w x).sum = c * (l.map w).sum := by
  induction l with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private theorem eval_foldr_axTerms {N : Nat} (ts : List (SAPolyAxTerm N))
    (axioms : List (MLPoly N)) (a : Assignment N) :
    (ts.foldr (fun t acc =>
        ((t.junta.toMLPoly.mul (axioms.getD t.axIdx (MLPoly.zero N))).scale t.coeff).add acc)
        (MLPoly.zero N)).eval a =
      (ts.map fun t => (t.coeff : Int) * t.junta.toMLPoly.eval a *
        (axioms.getD t.axIdx (MLPoly.zero N)).eval a).sum := by
  induction ts with
  | nil => simp [MLPoly.eval_zero]
  | cons t rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, MLPoly.eval_scale,
      MLPoly.eval_mul, ih]
    ring

private theorem eval_foldr_juntaTerms {N : Nat} (hs : List (SAJuntaTerm N)) (a : Assignment N) :
    (hs.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
        (MLPoly.zero N)).eval a =
      (hs.map fun h => (h.coeff : Int) * h.junta.toMLPoly.eval a).sum := by
  induction hs with
  | nil => simp [MLPoly.eval_zero]
  | cons h rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, MLPoly.eval_add, MLPoly.eval_scale,
      ih]

private noncomputable def sodExpandLeavesAux (n d coeff : Nat)
    (tClosed : QueryDT (sodQ n) (sodAns n) Bool) (htDepth : tClosed.DepthLe (3 * d))
    (hclClosed : ∀ ρ out, (ρ, out) ∈ partialLeaves (List.finRange (sodSide n)) tClosed [] →
      sodWitSol n ρ = none → sodClosed1Step n ρ ∧ sodHasTrueOfFalse n ρ) :
    ∀ (ys : List (List (sodQ n × sodAns n) × Bool)),
      (∀ lf ∈ ys, lf ∈ partialLeaves (List.finRange (sodSide n)) tClosed []) →
      Σ' (kept : List (SodKeptLeaf n)) (axT : List (SodSignedAxTerm n)),
        (∀ kl ∈ kept, kl.path.length ≤ 3 * d) ∧
        (∀ t ∈ axT, t.junta.deg ≤ 3 * d + 2) ∧
        (kept.map SodKeptLeaf.coeff).sum ≤ coeff * ys.length ∧
        ∀ f : sodQ n → sodAns n,
          (kept.map fun kl =>
            if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
          (axT.map fun t =>
            t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
              ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
                (sodAssign n f)).sum =
          (ys.map fun lf =>
            if lf.2 && decide (∀ p ∈ lf.1, f p.1 = p.2) then (coeff : Int) else 0).sum
  | [], _ =>
    ⟨[], [], ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), Nat.zero_le _, fun _ => rfl⟩⟩
  | (ρ, out) :: rest, hsub =>
    let ih := sodExpandLeavesAux n d coeff tClosed htDepth hclClosed rest fun lf h =>
      hsub lf (List.mem_cons_of_mem _ h)
    let hmem : (ρ, out) ∈ partialLeaves (List.finRange (sodSide n)) tClosed [] :=
      hsub (ρ, out) List.mem_cons_self
    match hout : out with
    | false =>
      ⟨ih.1, ih.2.1, ⟨ih.2.2.1, ih.2.2.2.1,
        Nat.le_trans ih.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.le_succ _)),
        fun f => by
          have heq := ih.2.2.2.2.2 f
          simp only [List.map_cons, List.sum_cons, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            zero_add]
          exact heq⟩⟩
    | true =>
      let hmem' : (ρ, true) ∈ partialLeaves (List.finRange (sodSide n)) tClosed [] :=
        hout ▸ hmem
      let hlen : ρ.length ≤ 3 * d := by
        simpa using partialLeaves_length_le (List.finRange (sodSide n)) htDepth hmem'
      let hnd : NodupKeys ρ :=
        partialLeaves_nodupKeys (List.finRange (sodSide n)) tClosed (ρ₀ := []) List.nodup_nil hmem'
      match hw : sodWitSol n ρ with
      | none =>
        let hclht := hclClosed ρ true hmem' hw
        let kl : SodKeptLeaf n :=
          { coeff := coeff
            path := ρ
            nodup := hnd
            closed := hclht.1
            hasTrue := hclht.2
            nonwit := hw
            len_le := 3 * d }
        ⟨kl :: ih.1, ih.2.1,
          ⟨fun k hk => by
            rcases List.mem_cons.mp hk with rfl | hkr
            · exact hlen
            · exact ih.2.2.1 k hkr,
          ih.2.2.2.1,
          by
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, kl]
            have := ih.2.2.2.2.1
            omega,
          fun f => by
            have heq := ih.2.2.2.2.2 f
            simp only [List.map_cons, List.sum_cons, Bool.true_and, decide_eq_true_eq, kl]
            linarith⟩⟩
      | some s =>
        have haxSpec := sodWitSolAxIdx_spec n ρ s hw
        let axt : SodSignedAxTerm n :=
          { coeff := -(coeff : Int)
            junta := sodPathJunta n ρ
            axIdx := sodWitSolAxIdx n ρ
            axIdx_lt := haxSpec.1 }
        ⟨ih.1, axt :: ih.2.1,
          ⟨ih.2.2.1,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | htr
            · dsimp only [axt]; exact Nat.le_trans (sodPathJunta_deg_le n ρ) (by omega)
            · exact ih.2.2.2.1 t htr,
          Nat.le_trans ih.2.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.le_succ _)),
          fun f => by
            have heq := ih.2.2.2.2.2 f
            have hterm : axt.coeff * axt.junta.toMLPoly.eval (sodAssign n f) *
                ((sodSAAxioms n).getD axt.axIdx (MLPoly.zero (sodVarCount n))).eval
                  (sodAssign n f) =
                if ∀ p ∈ ρ, f p.1 = p.2 then (coeff : Int) else 0 := by
              dsimp only [axt]
              rw [sodPathJunta_eval_sodAssign]
              by_cases hall : ∀ p ∈ ρ, f p.1 = p.2
              · have hax := haxSpec.2 f hall
                simp only [eq_true hall, ↓reduceIte, hax]
                ring
              · simp only [eq_false hall, ↓reduceIte]
                ring
            simp only [List.map_cons, List.sum_cons, Bool.true_and, decide_eq_true_eq]
            rw [hterm]
            linarith⟩⟩

private lemma list_sum_map_bool_coeff {α : Type*} (coeff : Nat)
    (P Q : α → Bool) (hPQ : ∀ lf, P lf = Q lf) (R : Int) (xs : List α)
    (hsum : (xs.map fun lf => if Q lf = true then (1 : Int) else 0).sum = R) :
    (xs.map fun lf => if P lf = true then (coeff : Int) else 0).sum = (coeff : Int) * R := by
  rw [← hsum, ← list_map_mul_const_sum]
  congr 1
  refine List.map_congr_left fun lf _ => ?_
  rw [hPQ lf]
  cases Q lf <;> simp

private lemma sodExpandJuntaTermsAux_eval_lfs (n coeff : Nat)
    (j : JuntaTerm (sodVarCount n)) (tClosed : QueryDT (sodQ n) (sodAns n) Bool)
    (f : sodQ n → sodAns n) (htEval : tClosed.eval f = j.evalBool (sodAssign n f)) :
    ((partialLeaves (List.finRange (sodSide n)) tClosed []).map fun lf =>
      if lf.2 && decide (∀ p ∈ lf.1, f p.1 = p.2) then (coeff : Int) else 0).sum =
      (coeff : Int) * j.toMLPoly.eval (sodAssign n f) := by
  have hpt := partialLeaves_true_sum_eval (List.finRange (sodSide n))
    (List.nodup_finRange (sodSide n)) List.mem_finRange f tClosed [] List.nodup_nil
    (fun _ hm => nomatch hm)
  have hfact := list_sum_map_bool_coeff coeff
    (fun lf => lf.2 && decide (∀ p ∈ lf.1, f p.1 = p.2)) _
    (fun lf => by
      by_cases h1 : lf.2 = true
      · simp only [h1, Bool.true_and]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
      · simp only [h1, Bool.false_and])
    (if tClosed.eval f = true then (1 : Int) else 0)
    (partialLeaves (List.finRange (sodSide n)) tClosed []) hpt
  rw [hfact, htEval, JuntaTerm.toMLPoly_eval]

private noncomputable def sodExpandJuntaTermsAux (n d : Nat) :
    ∀ (hs : List (SAJuntaTerm (sodVarCount n))),
      (∀ h ∈ hs, h.junta.deg ≤ d) →
      Σ' (kept : List (SodKeptLeaf n)) (axT : List (SodSignedAxTerm n)),
        (∀ kl ∈ kept, kl.path.length ≤ 3 * d) ∧
        (∀ t ∈ axT, t.junta.deg ≤ 3 * d + 2) ∧
        (kept.map SodKeptLeaf.coeff).sum ≤ (hs.map SAJuntaTerm.coeff).sum * (sodSide n) ^ (3 * d) ∧
        ∀ f : sodQ n → sodAns n,
          (kept.map fun kl =>
            if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
          (axT.map fun t =>
            t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
              ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
                (sodAssign n f)).sum =
          (hs.map fun h => (h.coeff : Int) * h.junta.toMLPoly.eval (sodAssign n f)).sum
  | [], _ =>
    ⟨[], [], ⟨fun _ h => (nomatch h), fun _ h => (nomatch h), Nat.zero_le _, fun _ => rfl⟩⟩
  | h :: rest, hdeg =>
    let L := DAGResolutionWidthSize.dedupLits h.junta.lits
    have hL : L.length ≤ d := hdeg h List.mem_cons_self
    let tRaw := sodJuntaEvalDT n L
    let tClosed := sodCloseSubtree n 0 tRaw []
    have htDepth : tClosed.DepthLe (3 * d) := by
      have h0 : tClosed.DepthLe (3 * L.length + 2 * 0) :=
        sodCloseSubtree_depth n 0 tRaw [] (sodJuntaEvalDT_depth n L)
      exact QueryDT.depthLe_mono (by omega) h0
    let hclClosed : ∀ ρ out, (ρ, out) ∈ partialLeaves (List.finRange (sodSide n)) tClosed [] →
        sodWitSol n ρ = none → sodClosed1Step n ρ ∧ sodHasTrueOfFalse n ρ := fun ρ out hmem hw =>
      ⟨(sodCloseSubtree_leaf_props n 0 tRaw [] [] ρ out List.nodup_nil (fun _ => Iff.rfl)
        (fun _ _ _ _ hm => nomatch hm) hmem hw).1,
       sodCloseSubtree_hasTrue n tRaw [] [] ρ out List.nodup_nil (fun _ _ _ hm => nomatch hm) hmem⟩
    let lfs := partialLeaves (List.finRange (sodSide n)) tClosed []
    let one := sodExpandLeavesAux n d h.coeff tClosed htDepth hclClosed lfs fun _ hf => hf
    let ih := sodExpandJuntaTermsAux n d rest fun h' hh' =>
      hdeg h' (List.mem_cons_of_mem _ hh')
    have hlen_lfs : lfs.length ≤ (sodSide n) ^ (3 * d) := by
      have hpos : 1 ≤ (List.finRange (sodSide n)).length := by
        rw [List.length_finRange]; have := sodSide_ge n; omega
      have hb := partialLeaves_length_le_pow (List.finRange (sodSide n)) hpos (3 * d) tClosed []
        htDepth
      simpa only [List.length_finRange] using hb
    ⟨one.1 ++ ih.1, one.2.1 ++ ih.2.1,
      ⟨fun kl hkl => by
        rcases List.mem_append.mp hkl with h1 | h2
        · exact one.2.2.1 kl h1
        · exact ih.2.2.1 kl h2,
      fun t ht => by
        rcases List.mem_append.mp ht with h1 | h2
        · exact one.2.2.2.1 t h1
        · exact ih.2.2.2.1 t h2,
      by
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons, Nat.add_mul]
        exact Nat.add_le_add (Nat.le_trans one.2.2.2.2.1 (Nat.mul_le_mul_left _ hlen_lfs))
          ih.2.2.2.2.1,
      fun f => by
        have h1 := one.2.2.2.2.2 f
        have h2 := ih.2.2.2.2.2 f
        have htEval : tClosed.eval f = h.junta.evalBool (sodAssign n f) := by
          dsimp only [tClosed, tRaw, L]
          rw [sodCloseSubtree_eval, sodJuntaEvalDT_eval, dedupLits_all_eval]
          rfl
        have heval_lfs := sodExpandJuntaTermsAux_eval_lfs n h.coeff h.junta tClosed f htEval
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
        change _ = (h.coeff : Int) * h.junta.toMLPoly.eval (sodAssign n f) + _
        rw [← heval_lfs, ← h1, ← h2]
        ring⟩⟩

private def sodConvertOrigAxTermsAux (n d : Nat) :
    ∀ (ts : List (SAPolyAxTerm (sodVarCount n))),
      (∀ t ∈ ts, decide (t.axIdx < (sodSAAxioms n).length) = true) →
      (∀ t ∈ ts, t.junta.deg ≤ d) →
      Σ' (axT : List (SodSignedAxTerm n)),
        (∀ t ∈ axT, t.junta.deg ≤ 3 * d + 2) ∧
        ∀ f : sodQ n → sodAns n,
          (axT.map fun t =>
            t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
              ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
                (sodAssign n f)).sum =
          (ts.map fun t => (t.coeff : Int) * t.junta.toMLPoly.eval (sodAssign n f) *
            ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
              (sodAssign n f)).sum
  | [], _, _ => ⟨[], ⟨fun _ h => (nomatch h), fun _ => rfl⟩⟩
  | t :: rest, hlt, hdeg =>
    let axt : SodSignedAxTerm n :=
      { coeff := (t.coeff : Int)
        junta := t.junta
        axIdx := t.axIdx
        axIdx_lt := of_decide_eq_true (hlt t List.mem_cons_self) }
    let ih := sodConvertOrigAxTermsAux n d rest
      (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      (fun x hx => hdeg x (List.mem_cons_of_mem _ hx))
    ⟨axt :: ih.1,
      ⟨fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hxr
        · dsimp only [axt]; have := hdeg t List.mem_cons_self; omega
        · exact ih.2.1 x hxr,
      fun f => by
        simp only [List.map_cons, List.sum_cons, ih.2.2 f]
        rfl⟩⟩

/-- Preprocesses an `SAPolyProof (sodSAAxioms n)` of `degree ≤ d` into
1-step-closed non-witnessing `SodKeptLeaf`s and signed axiom terms of degree `≤ 3 * d + 2`. -/
noncomputable def sodPreprocessSAProof (n d : Nat) (π : SAPolyProof (sodSAAxioms n))
    (hdeg : π.degree ≤ d) :
    Σ' (kept : List (SodKeptLeaf n)) (axTerms : List (SodSignedAxTerm n)),
      (∀ kl ∈ kept, kl.path.length ≤ 3 * d) ∧
      (∀ t ∈ axTerms, t.junta.deg ≤ 3 * d + 2) ∧
      (kept.map SodKeptLeaf.coeff).sum ≤
        (π.juntaTerms.map SAJuntaTerm.coeff).sum * (sodSide n) ^ (3 * d) ∧
      ∀ f : sodQ n → sodAns n,
        (π.denom : Int) +
          (kept.map fun kl =>
            if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
          (axTerms.map fun t =>
            t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
              ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
                (sodAssign n f)).sum = 0 := by
  have hdeg_iff := (SAPolyProof.degree_le_iff π d).mp hdeg
  let origAx := sodConvertOrigAxTermsAux n d π.axiomTerms (List.all_eq_true.mp π.indices_valid)
    fun t ht => Nat.le_trans (Nat.le_add_right _ _) (hdeg_iff.1 t ht)
  let expJu := sodExpandJuntaTermsAux n d π.juntaTerms hdeg_iff.2
  refine ⟨expJu.1, origAx.1 ++ expJu.2.1, expJu.2.2.1, ?_, expJu.2.2.2.2.1, fun f => ?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact origAx.2.1 t h1
    · exact expJu.2.2.2.1 t h2
  · have href := MLPoly.eval_eq_of_equiv ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes)
      (sodAssign n f)
    rw [MLPoly.eval_add, MLPoly.eval_const, eval_foldr_axTerms, eval_foldr_juntaTerms] at href
    have h1 : (origAx.1.map fun t => t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
        ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval (sodAssign n f)).sum =
        (π.axiomTerms.map fun t => (t.coeff : Int) * t.junta.toMLPoly.eval (sodAssign n f) *
          ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval (sodAssign n f)).sum :=
      origAx.2.2 f
    have h2 : (expJu.1.map fun kl =>
        if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
        (expJu.2.1.map fun t => t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
          ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval (sodAssign n f)).sum =
        (π.juntaTerms.map fun h => (h.coeff : Int) * h.junta.toMLPoly.eval (sodAssign n f)).sum :=
      expJu.2.2.2.2.2 f
    simp only [List.map_append, List.sum_append]
    linarith

/-! ## Section 3: Stage-by-Stage `Sink-of-DAG` Sherali–Adams Lower Bound -/

private lemma sodSub_pos (n : Nat) : 0 < sodSub n := by
  dsimp only [sodSub]; omega

private lemma sodSub_ge32 (n : Nat) : 32 ≤ sodSub n := by
  dsimp only [sodSub]; omega

private def sodDeadCol (n : Nat) : Fin (sodSide n) := sodFin0 n

private def sodLastR (n : Nat) : Fin (sodSub n) :=
  ⟨sodSub n - 1, Nat.sub_lt (sodSub_pos n) Nat.zero_lt_one⟩

private def sodUFin (n : Nat) (u : Fin (sodSub n - 1)) : Fin (sodSub n) :=
  ⟨u.val, lt_of_lt_of_le u.isLt (Nat.sub_le _ 1)⟩

private lemma sodUFin_ne_lastR (n : Nat) (u : Fin (sodSub n - 1)) :
    sodUFin n u ≠ sodLastR n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [sodUFin, sodLastR] at hv
  omega

private lemma sodUFin_inj (n : Nat) {u₁ u₂ : Fin (sodSub n - 1)}
    (h : sodUFin n u₁ = sodUFin n u₂) : u₁ = u₂ :=
  Fin.ext (@congrArg (Fin (sodSub n)) Nat (sodUFin n u₁) (sodUFin n u₂) Fin.val h)

private def sodBlockCol (n : Nat) (j : Fin (sodSub n - 1)) (v : Fin (sodSub n)) : Fin (sodSide n) :=
  ⟨(j.val + 1) * sodSub n + v.val, by
    have hj : j.val + 1 ≤ sodSub n - 1 := j.isLt
    have hv : v.val < sodSub n := v.isLt
    have hs : sodSide n = sodSub n * sodSub n := rfl
    have hm : (j.val + 1) * sodSub n ≤ (sodSub n - 1) * sodSub n := Nat.mul_le_mul_right _ hj
    have hsub : (sodSub n - 1) * sodSub n + sodSub n = sodSub n * sodSub n := by
      have hp := sodSub_pos n
      zify [hp]
      ring
    omega⟩

private lemma sodBlockCol_div (n : Nat) (j : Fin (sodSub n - 1)) (v : Fin (sodSub n)) :
    (sodBlockCol n j v).val / sodSub n = j.val + 1 := by
  dsimp only [sodBlockCol]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (sodSub_pos n), Nat.div_eq_of_lt v.isLt, Nat.zero_add]

private lemma sodBlockCol_mod (n : Nat) (j : Fin (sodSub n - 1)) (v : Fin (sodSub n)) :
    (sodBlockCol n j v).val % sodSub n = v.val := by
  dsimp only [sodBlockCol]
  rw [Nat.mul_comm _ (sodSub n), Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]

private lemma sodBlockCol_ne_deadCol (n : Nat) (j : Fin (sodSub n - 1)) (v : Fin (sodSub n)) :
    sodBlockCol n j v ≠ sodDeadCol n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [sodBlockCol, sodDeadCol, sodFin0] at hv
  have hs := sodSub_pos n
  nlinarith

private lemma sodBlockCol_inj (n : Nat) {j₁ j₂ : Fin (sodSub n - 1)} {v₁ v₂ : Fin (sodSub n)} :
    sodBlockCol n j₁ v₁ = sodBlockCol n j₂ v₂ ↔ j₁ = j₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    have hd := congrArg (fun x => x.val / sodSub n) h
    have hm := congrArg (fun x => x.val % sodSub n) h
    rw [sodBlockCol_div, sodBlockCol_div] at hd
    rw [sodBlockCol_mod, sodBlockCol_mod] at hm
    exact ⟨Fin.ext (by omega), Fin.ext hm⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma col_eq_sodBlockCol_of_div {n : Nat} {c : Fin (sodSide n)} {j : Fin (sodSub n - 1)}
    (hdiv : c.val / sodSub n = j.val + 1) :
    c = sodBlockCol n j ⟨c.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩ := by
  apply Fin.ext
  dsimp only [sodBlockCol]
  have hdm := Nat.div_add_mod c.val (sodSub n)
  rw [hdiv] at hdm
  nlinarith [sodSub_pos n]

/-- Extended Boolean vector adding a fixed active anchor at index `sodSub n - 1`. -/
private def sodZPlus (n : Nat) (z : Fin (sodSub n - 1) → Bool) (w : Fin (sodSub n)) : Bool :=
  if hw : w.val < sodSub n - 1 then z ⟨w.val, hw⟩ else true

private lemma sodZPlus_lastR (n : Nat) (z : Fin (sodSub n - 1) → Bool) :
    sodZPlus n z (sodLastR n) = true := by
  dsimp only [sodZPlus, sodLastR]
  split_ifs with h
  · omega
  · rfl

private lemma sodZPlus_uFin (n : Nat) (z : Fin (sodSub n - 1) → Bool) (u : Fin (sodSub n - 1)) :
    sodZPlus n z (sodUFin n u) = z u := by
  dsimp only [sodZPlus, sodUFin]
  rw [dite_eq_left_of_eq_true (eq_true u.isLt)]

private lemma sodZPlus_swap (n : Nat) (z : Fin (sodSub n - 1) → Bool) (u : Fin (sodSub n - 1))
    (hu : z u = true) (w : Fin (sodSub n)) :
    sodZPlus n z (Equiv.swap (sodUFin n u) (sodLastR n) w) = sodZPlus n z w := by
  by_cases h1 : w = sodUFin n u
  · subst h1
    rw [Equiv.swap_apply_left, sodZPlus_lastR, sodZPlus_uFin, hu]
  · by_cases h2 : w = sodLastR n
    · subst h2
      rw [Equiv.swap_apply_right, sodZPlus_uFin, sodZPlus_lastR, hu]
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private abbrev sodPermTuple (n : Nat) := Fin (sodSub n) → Equiv.Perm (Fin (sodSub n))

/-- Choice of block, sub-row permutations, and tail indicator vector for one SoD stage. -/
private structure SodStageChoice (n : Nat) where
  block : Fin (sodSub n - 1)
  perms : sodPermTuple n
  bits : Fin (sodSub n - 1) → Bool

/-- Appends one stage choice onto a length-`len` stage prefix. -/
private def sodPrefixSnoc {n len : Nat} (st : ∀ t, t < len → SodStageChoice n)
    (ch : SodStageChoice n) : ∀ t, t < len + 1 → SodStageChoice n := fun t _ht =>
  if hlt : t < len then st t hlt else ch

private def sodPrefixAct (n len : Nat) (st : ∀ t, t < len → SodStageChoice n)
    (r c : Fin (sodSide n)) : sodAns n :=
  if r.val = 0 then
    if c = sodFin0 n then sodFin1 n else sodFin0 n
  else
    let t := (r.val - 1) / sodSub n
    let kVal := (r.val - 1) % sodSub n
    if ht : t < len then
      let ch := st t ht
      if c.val / sodSub n = ch.block.val + 1 then
        let k : Fin (sodSub n) := ⟨kVal, Nat.mod_lt _ (sodSub_pos n)⟩
        let v : Fin (sodSub n) := ⟨c.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
        if sodZPlus n ch.bits ((ch.perms k).symm v) then sodFin1 n else sodFin0 n
      else sodFin0 n
    else sodFin0 n

private def sodPrefixSucc (n len : Nat) (st : ∀ t, t < len → SodStageChoice n)
    (r c : Fin (sodSide n)) : sodAns n :=
  if r.val % sodSub n = 0 then
    let t := r.val / sodSub n
    if ht : t < len then
      if sodPrefixAct n len st r c = sodFin1 n then
        let ch := st t ht
        sodBlockCol n ch.block (ch.perms ⟨0, sodSub_pos n⟩ (sodLastR n))
      else sodFin0 n
    else sodFin0 n
  else
    let t := (r.val - 1) / sodSub n
    let kVal := (r.val - 1) % sodSub n
    if ht : t < len then
      let ch := st t ht
      if c.val / sodSub n = ch.block.val + 1 then
        if hk : kVal + 1 < sodSub n then
          let k : Fin (sodSub n) := ⟨kVal, by omega⟩
          let kNext : Fin (sodSub n) := ⟨kVal + 1, hk⟩
          let v : Fin (sodSub n) := ⟨c.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
          sodBlockCol n ch.block (ch.perms kNext ((ch.perms k).symm v))
        else sodFin0 n
      else sodFin0 n
    else sodFin0 n

/-- Total `sodQ n → sodAns n` assignment induced by `len` stage choices. -/
private def sodPrefixFn (n len : Nat) (st : ∀ t, t < len → SodStageChoice n) :
    sodQ n → sodAns n := fun q =>
  if q.2.2 then sodPrefixAct n len st q.1 q.2.1 else sodPrefixSucc n len st q.1 q.2.1

private lemma sodFin0_ne_sodFin1 (n : Nat) : sodFin0 n ≠ sodFin1 n := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [sodFin0, sodFin1] at hv
  omega

private lemma sodPrefixAct_snoc_le {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr : r.val ≤ i * sodSub n) :
    sodPrefixAct n (i + 1) (sodPrefixSnoc st ch) r c = sodPrefixAct n i st r c := by
  dsimp only [sodPrefixAct]
  by_cases hr0 : r.val = 0
  · simp only [hr0, ↓reduceIte]
  · simp only [hr0, ↓reduceIte]
    have ht_lt : (r.val - 1) / sodSub n < i := by
      rw [Nat.div_lt_iff_lt_mul (sodSub_pos n)]
      omega
    have ht_lt1 : (r.val - 1) / sodSub n < i + 1 := Nat.lt_succ_of_lt ht_lt
    simp only [ht_lt, ht_lt1, ↓reduceDIte, sodPrefixSnoc]

private lemma sodPrefixAct_snoc_gt {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr : (i + 1) * sodSub n < r.val) :
    sodPrefixAct n (i + 1) (sodPrefixSnoc st ch) r c = sodFin0 n ∧
      sodPrefixAct n i st r c = sodFin0 n := by
  have hr0 : r.val ≠ 0 := by omega
  have ht_ge1 : ¬ ((r.val - 1) / sodSub n < i + 1) := by
    rw [not_lt, Nat.le_div_iff_mul_le (sodSub_pos n)]
    omega
  have ht_ge0 : ¬ ((r.val - 1) / sodSub n < i) := by omega
  dsimp only [sodPrefixAct]
  simp only [hr0, ↓reduceIte, ht_ge1, ht_ge0, ↓reduceDIte, and_self]

private lemma sodPrefixAct_snoc_mid_nonblock {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr1 : i * sodSub n < r.val)
    (hr2 : r.val ≤ (i + 1) * sodSub n) (hc : c.val / sodSub n ≠ ch.block.val + 1) :
    sodPrefixAct n (i + 1) (sodPrefixSnoc st ch) r c = sodFin0 n ∧
      sodPrefixAct n i st r c = sodFin0 n := by
  have hr0 : r.val ≠ 0 := by omega
  have ht_eq : (r.val - 1) / sodSub n = i := by
    have hmul : (i + 1) * sodSub n = i * sodSub n + sodSub n := Nat.succ_mul i (sodSub n)
    rw [Nat.div_eq_iff (sodSub_pos n)]
    omega
  have ht_ge : ¬ (r.val - 1) / sodSub n < i := by omega
  have ht_lt : (r.val - 1) / sodSub n < i + 1 := by omega
  dsimp only [sodPrefixAct]
  simp only [hr0, ↓reduceIte, ht_lt, ht_ge, ↓reduceDIte]
  have hst : sodPrefixSnoc st ch ((r.val - 1) / sodSub n) ht_lt = ch := by
    dsimp only [sodPrefixSnoc]
    simp only [ht_ge, ↓reduceDIte]
  rw [hst]
  simp only [hc, ↓reduceIte, and_self]

private lemma sodPrefixAct_stage_block {n len t : Nat} (st : ∀ u, u < len → SodStageChoice n)
    (ht : t < len) (k : Fin (sodSub n)) (v : Fin (sodSub n))
    (hr : t * sodSub n + 1 + k.val < sodSide n) :
    sodPrefixAct n len st ⟨t * sodSub n + 1 + k.val, hr⟩ (sodBlockCol n (st t ht).block v) =
      if sodZPlus n (st t ht).bits (((st t ht).perms k).symm v) then sodFin1 n else sodFin0 n := by
  have hr0 : (⟨t * sodSub n + 1 + k.val, hr⟩ : Fin (sodSide n)).val ≠ 0 := by
    dsimp only; omega
  have ht_comm : t * sodSub n = sodSub n * t := Nat.mul_comm t (sodSub n)
  have ht_eq : (t * sodSub n + 1 + k.val - 1) / sodSub n = t := by
    have : t * sodSub n + 1 + k.val - 1 = k.val + sodSub n * t := by omega
    rw [this, Nat.add_mul_div_left _ _ (sodSub_pos n), Nat.div_eq_of_lt k.isLt, Nat.zero_add]
  have hk_eq : (t * sodSub n + 1 + k.val - 1) % sodSub n = k.val := by
    have : t * sodSub n + 1 + k.val - 1 = sodSub n * t + k.val := by omega
    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]
  dsimp only [sodPrefixAct]
  simp only [hr0, ↓reduceIte]
  have ht_lt : (t * sodSub n + 1 + k.val - 1) / sodSub n < len := by rw [ht_eq]; exact ht
  simp only [ht_lt, ↓reduceDIte]
  have hch : st ((t * sodSub n + 1 + k.val - 1) / sodSub n) ht_lt = st t ht := by
    congr 1
  rw [hch, sodBlockCol_div]
  simp only [↓reduceIte]
  have hk_fin : (⟨(t * sodSub n + 1 + k.val - 1) % sodSub n,
      Nat.mod_lt _ (sodSub_pos n)⟩ : Fin (sodSub n)) = k := Fin.ext hk_eq
  have hv_fin : (⟨(sodBlockCol n (st t ht).block v).val % sodSub n,
      Nat.mod_lt _ (sodSub_pos n)⟩ : Fin (sodSub n)) = v :=
    Fin.ext (sodBlockCol_mod n (st t ht).block v)
  rw [hk_fin, hv_fin]

private lemma sodPrefixSucc_snoc_lt {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr : r.val < i * sodSub n) :
    sodPrefixSucc n (i + 1) (sodPrefixSnoc st ch) r c = sodPrefixSucc n i st r c := by
  dsimp only [sodPrefixSucc]
  by_cases hmod : r.val % sodSub n = 0
  · simp only [hmod, ↓reduceIte]
    have ht_lt : r.val / sodSub n < i := (Nat.div_lt_iff_lt_mul (sodSub_pos n)).mpr hr
    have ht_lt1 : r.val / sodSub n < i + 1 := Nat.lt_succ_of_lt ht_lt
    simp only [ht_lt, ht_lt1, ↓reduceDIte, sodPrefixSnoc]
    rw [sodPrefixAct_snoc_le st ch (Nat.le_of_lt hr)]
  · simp only [hmod, ↓reduceIte]
    have ht_lt : (r.val - 1) / sodSub n < i := by
      rw [Nat.div_lt_iff_lt_mul (sodSub_pos n)]; omega
    have ht_lt1 : (r.val - 1) / sodSub n < i + 1 := Nat.lt_succ_of_lt ht_lt
    simp only [ht_lt, ht_lt1, ↓reduceDIte, sodPrefixSnoc]

private lemma sodPrefixSucc_snoc_entry {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr : r.val = i * sodSub n) :
    sodPrefixSucc n i st r c = sodFin0 n ∧
      sodPrefixSucc n (i + 1) (sodPrefixSnoc st ch) r c =
        if sodPrefixAct n i st r c = sodFin1 n then
          sodBlockCol n ch.block (ch.perms ⟨0, sodSub_pos n⟩ (sodLastR n))
        else sodFin0 n := by
  have hmod : r.val % sodSub n = 0 := by rw [hr, Nat.mul_mod_left]
  have hdiv : r.val / sodSub n = i := by rw [hr, Nat.mul_div_cancel _ (sodSub_pos n)]
  have hge : ¬ (r.val / sodSub n < i) := by omega
  have hlt : r.val / sodSub n < i + 1 := by omega
  dsimp only [sodPrefixSucc]
  simp only [hmod, ↓reduceIte, hge, hlt, ↓reduceDIte]
  refine ⟨trivial, ?_⟩
  rw [sodPrefixAct_snoc_le st ch (Nat.le_of_eq hr)]
  have hst : sodPrefixSnoc st ch (r.val / sodSub n) hlt = ch := by
    dsimp only [sodPrefixSnoc]; simp only [hge, ↓reduceDIte]
  rw [hst]

private lemma sodPrefixSucc_snoc_mid_nonblock {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr1 : i * sodSub n < r.val)
    (hr2 : r.val ≤ (i + 1) * sodSub n) (hc : c.val / sodSub n ≠ ch.block.val + 1) :
    sodPrefixSucc n (i + 1) (sodPrefixSnoc st ch) r c = sodFin0 n ∧
      sodPrefixSucc n i st r c = sodFin0 n := by
  dsimp only [sodPrefixSucc]
  by_cases hmod : r.val % sodSub n = 0
  · simp only [hmod, ↓reduceIte]
    have hr_end : r.val = (i + 1) * sodSub n := by
      have hm := Nat.div_add_mod r.val (sodSub n)
      rw [hmod, add_zero] at hm
      have hd1 : i < r.val / sodSub n := by
        by_contra hle; have hle' : r.val / sodSub n ≤ i := Nat.le_of_not_lt hle
        nlinarith [sodSub_pos n]
      have hd2 : r.val / sodSub n ≤ i + 1 := Nat.div_le_of_le_mul (by nlinarith)
      nlinarith
    have hd : r.val / sodSub n = i + 1 := by
      rw [hr_end, Nat.mul_div_cancel _ (sodSub_pos n)]
    have hge1 : ¬ r.val / sodSub n < i + 1 := by omega
    have hge0 : ¬ r.val / sodSub n < i := by omega
    simp only [hge1, hge0, ↓reduceDIte, and_self]
  · simp only [hmod, ↓reduceIte]
    have ht_eq : (r.val - 1) / sodSub n = i := by
      have hmul : (i + 1) * sodSub n = i * sodSub n + sodSub n := Nat.succ_mul i (sodSub n)
      rw [Nat.div_eq_iff (sodSub_pos n)]
      omega
    have ht_ge : ¬ (r.val - 1) / sodSub n < i := by omega
    have ht_lt : (r.val - 1) / sodSub n < i + 1 := by omega
    simp only [ht_lt, ht_ge, ↓reduceDIte]
    have hst : sodPrefixSnoc st ch ((r.val - 1) / sodSub n) ht_lt = ch := by
      dsimp only [sodPrefixSnoc]; simp only [ht_ge, ↓reduceDIte]
    rw [hst]
    simp only [hc, ↓reduceIte, and_self]

private lemma sodPrefixSucc_snoc_gt {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (ch : SodStageChoice n) {r c : Fin (sodSide n)} (hr : (i + 1) * sodSub n < r.val) :
    sodPrefixSucc n (i + 1) (sodPrefixSnoc st ch) r c = sodFin0 n ∧
      sodPrefixSucc n i st r c = sodFin0 n := by
  dsimp only [sodPrefixSucc]
  by_cases hmod : r.val % sodSub n = 0
  · simp only [hmod, ↓reduceIte]
    have hge1 : ¬ r.val / sodSub n < i + 1 := by
      rw [not_lt, Nat.le_div_iff_mul_le (sodSub_pos n)]
      have hm := Nat.div_add_mod r.val (sodSub n)
      rw [hmod, add_zero] at hm
      omega
    have hge0 : ¬ r.val / sodSub n < i := by omega
    simp only [hge1, hge0, ↓reduceDIte, and_self]
  · simp only [hmod, ↓reduceIte]
    have hge1 : ¬ (r.val - 1) / sodSub n < i + 1 := by
      rw [not_lt, Nat.le_div_iff_mul_le (sodSub_pos n)]
      omega
    have hge0 : ¬ (r.val - 1) / sodSub n < i := by omega
    simp only [hge1, hge0, ↓reduceDIte, and_self]

/-! ### Block 3B: Evaluation of `sodSAAxioms` on Stage Extensions -/

private lemma sod_edgeAx_inj_on_triple (n : Nat) {r₁ r₂ : Fin (sodSide n - 1)}
    {c₁ c₂ c'₁ c'₂ : Fin (sodSide n)}
    (heq : sodEdgeAx n r₁ c₁ c'₁ = sodEdgeAx n r₂ c₂ c'₂) :
    r₁ = r₂ ∧ c₁ = c₂ ∧ c'₁ = c'₂ := by
  have hr1_lt : r₁.val < sodSide n := lt_of_lt_of_le r₁.isLt (Nat.sub_le _ 1)
  have hr1_succ : r₁.val + 1 < sodSide n := by have := r₁.isLt; have := sodSide_ge n; omega
  let q1 : sodQ n := (⟨r₁.val, hr1_lt⟩, c₁, true)
  let q2 : sodQ n := (⟨r₁.val, hr1_lt⟩, c₁, false)
  let f : sodQ n → sodAns n := fun q =>
    if q = q1 then sodFin1 n else if q = q2 then c'₁ else sodFin0 n
  have h1 : (sodEdgeAx n r₁ c₁ c'₁).eval (sodAssign n f) = -1 := by
    rw [sodEdgeAx_eval, sodAssign_sodVar, sodAssign_sodVar, sodAssign_sodVar]
    have hf1 : f (⟨r₁.val, hr1_lt⟩, c₁, true) = sodFin1 n := by dsimp only [f, q1]; simp
    have hf2 : f (⟨r₁.val, hr1_lt⟩, c₁, false) = c'₁ := by
      have hne : (⟨r₁.val, hr1_lt⟩, c₁, false) ≠ q1 := by
        intro h
        have hc := congrArg (fun x : sodQ n => x.2.2) h
        dsimp only [q1] at hc
        cases hc
      dsimp only [f, q2]
      simp only [hne, ↓reduceIte]
    have hf3 : f (⟨r₁.val + 1, hr1_succ⟩, c'₁, true) = sodFin0 n := by
      have hne1 : (⟨r₁.val + 1, hr1_succ⟩, c'₁, true) ≠ q1 := by
        intro h; have := congrArg (fun x : sodQ n => x.1.val) h; dsimp only [q1] at this; omega
      have hne2 : (⟨r₁.val + 1, hr1_succ⟩, c'₁, true) ≠ q2 := by
        intro h
        have hc := congrArg (fun x : sodQ n => x.2.2) h
        dsimp only [q2] at hc
        cases hc
      dsimp only [f]
      simp only [hne1, hne2, ↓reduceIte]
    rw [hf1, hf2, hf3]
    simp only [decide_true, ↓reduceIte, decide_eq_false (sodFin0_ne_sodFin1 n), Bool.false_eq_true]
    ring
  have h2 : (sodEdgeAx n r₂ c₂ c'₂).eval (sodAssign n f) = -1 := heq ▸ h1
  rw [sodEdgeAx_eval, sodAssign_sodVar, sodAssign_sodVar, sodAssign_sodVar] at h2
  have hact2 : f (⟨r₂.val, lt_of_lt_of_le r₂.isLt (Nat.sub_le _ 1)⟩, c₂, true) = sodFin1 n := by
    by_contra hne
    rw [decide_eq_false hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, neg_zero] at h2
    omega
  have hq2eq : (⟨r₂.val, lt_of_lt_of_le r₂.isLt (Nat.sub_le _ 1)⟩, c₂, true) = q1 := by
    by_contra hne
    have hval := hact2
    dsimp only [f] at hval
    simp only [hne, ↓reduceIte] at hval
    split_ifs at hval with hq
    · have hc := congrArg (fun x : sodQ n => x.2.2) hq
      dsimp only [q2] at hc
      cases hc
    · exact sodFin0_ne_sodFin1 n hval
  have hr_eq : r₁ = r₂ := Fin.ext (congrArg (fun x : sodQ n => x.1.val) hq2eq).symm
  have hc_eq : c₁ = c₂ := (congrArg (fun x : sodQ n => x.2.1) hq2eq).symm
  subst hr_eq hc_eq
  have hsucc2 : f (⟨r₁.val, hr1_lt⟩, c₁, false) = c'₂ := by
    by_contra hne
    rw [decide_eq_false hne] at h2
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_mul, neg_zero] at h2
    omega
  have hc' : c'₁ = c'₂ := by
    have hne : (⟨r₁.val, hr1_lt⟩, c₁, false) ≠ q1 := by
      intro h
      have hc := congrArg (fun x : sodQ n => x.2.2) h
      dsimp only [q1] at hc
      cases hc
    dsimp only [f, q2] at hsucc2
    simp only [hne, ↓reduceIte] at hsucc2
    exact hsucc2
  exact ⟨rfl, rfl, hc'⟩

private lemma sod_len_mul_sub_lt (n len : Nat) (hlen : len ≤ sodSub n - 1) :
    len * sodSub n < sodSide n - 1 := by
  have hs : sodSide n = sodSub n * sodSub n := rfl
  have hs32 := sodSub_ge32 n
  have hmul : len * sodSub n ≤ (sodSub n - 1) * sodSub n := Nat.mul_le_mul_right _ hlen
  have hsub : (sodSub n - 1) * sodSub n + sodSub n = sodSub n * sodSub n := by
    have hp := sodSub_pos n; zify [hp]; ring
  omega

private lemma sodPrefix_row_end_act_iff {n len : Nat} (hlen1 : 1 ≤ len) (hlen2 : len ≤ sodSub n - 1)
    (st : ∀ t, t < len → SodStageChoice n) (c : Fin (sodSide n)) :
    let hrow : len * sodSub n < sodSide n - 1 := sod_len_mul_sub_lt n len hlen2
    let lastCh := st (len - 1) (by omega)
    sodPrefixAct n len st ⟨len * sodSub n, by omega⟩ c = sodFin1 n ↔
      ∃ v : Fin (sodSub n), c = sodBlockCol n lastCh.block v ∧
        sodZPlus n lastCh.bits ((lastCh.perms (sodLastR n)).symm v) = true := by
  have hr0 : len * sodSub n ≠ 0 := by nlinarith [sodSub_pos n]
  have ht_eq : (len * sodSub n - 1) / sodSub n = len - 1 := by
    have hdec : len * sodSub n - 1 = (sodSub n - 1) + sodSub n * (len - 1) := by
      cases len with
      | zero => omega
      | succ l =>
        have hs := sodSub_pos n
        have hm : (l + 1) * sodSub n = l * sodSub n + sodSub n := Nat.succ_mul l (sodSub n)
        have hc : l * sodSub n = sodSub n * l := Nat.mul_comm l (sodSub n)
        have hsub1 : l + 1 - 1 = l := rfl
        rw [hsub1]
        omega
    rw [hdec, Nat.add_mul_div_left _ _ (sodSub_pos n),
      Nat.div_eq_of_lt (Nat.sub_lt (sodSub_pos n) Nat.zero_lt_one), Nat.zero_add]
  have hk_eq : (len * sodSub n - 1) % sodSub n = sodSub n - 1 := by
    have hdec : len * sodSub n - 1 = sodSub n * (len - 1) + (sodSub n - 1) := by
      cases len with
      | zero => omega
      | succ l =>
        have hs := sodSub_pos n
        have hm : (l + 1) * sodSub n = l * sodSub n + sodSub n := Nat.succ_mul l (sodSub n)
        have hc : l * sodSub n = sodSub n * l := Nat.mul_comm l (sodSub n)
        have hsub1 : l + 1 - 1 = l := rfl
        rw [hsub1]
        omega
    rw [hdec, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt (sodSub_pos n) Nat.zero_lt_one)]
  dsimp only [sodPrefixAct]
  simp only [hr0, ↓reduceIte]
  have ht_lt : (len * sodSub n - 1) / sodSub n < len := by rw [ht_eq]; omega
  simp only [ht_lt, ↓reduceDIte]
  have hst_eq : st ((len * sodSub n - 1) / sodSub n) ht_lt = st (len - 1) (by omega) := by
    congr 1
  rw [hst_eq]
  have hk_fin : (⟨(len * sodSub n - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩ : Fin (sodSub n)) =
      sodLastR n := Fin.ext hk_eq
  rw [hk_fin]
  constructor
  · intro hact
    by_cases hdiv : c.val / sodSub n = (st (len - 1) (by omega)).block.val + 1
    · simp only [hdiv, ↓reduceIte] at hact
      let v : Fin (sodSub n) := ⟨c.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
      have hcz : sodZPlus n (st (len - 1) (by omega)).bits
          (((st (len - 1) (by omega)).perms (sodLastR n)).symm v) = true := by
        by_contra hfalse
        have hf : sodZPlus n (st (len - 1) (by omega)).bits
            (((st (len - 1) (by omega)).perms (sodLastR n)).symm v) = false :=
          Bool.eq_false_iff.mpr hfalse
        rw [hf] at hact
        simp only [Bool.false_eq_true, ↓reduceIte] at hact
        exact sodFin0_ne_sodFin1 n hact
      exact ⟨v, col_eq_sodBlockCol_of_div hdiv, hcz⟩
    · simp only [hdiv, ↓reduceIte] at hact
      exact False.elim (sodFin0_ne_sodFin1 n hact)
  · rintro ⟨v, rfl, hz⟩
    rw [sodBlockCol_div]
    simp only [↓reduceIte]
    have hv : (⟨(sodBlockCol n (st (len - 1) (by omega)).block v).val % sodSub n,
        Nat.mod_lt _ (sodSub_pos n)⟩ : Fin (sodSub n)) = v :=
      Fin.ext (sodBlockCol_mod n _ _)
    rw [hv, hz]
    simp only [↓reduceIte]

private lemma sod_edgeAx_eval_sodPrefixFn {n len : Nat} (hlen1 : 1 ≤ len) (hlen2 : len ≤ sodSub n - 1)
    (st : ∀ t, t < len → SodStageChoice n) (r : Fin (sodSide n - 1)) (c c' : Fin (sodSide n)) :
    let f := sodPrefixFn n len st
    let rEnd : Fin (sodSide n - 1) := ⟨len * sodSub n, sod_len_mul_sub_lt n len hlen2⟩
    (sodEdgeAx n r c c').eval (sodAssign n f) =
      if hr : r = rEnd then
        if c' = sodDeadCol n then
          if sodPrefixAct n len st ⟨len * sodSub n,
              lt_trans (sod_len_mul_sub_lt n len hlen2)
                (Nat.sub_lt (by have := sodSide_ge n; omega) Nat.zero_lt_one)⟩ c = sodFin1 n then
            (-1 : Int)
          else 0
        else 0
      else 0 := by
  have hr_lt : r.val < sodSide n := lt_of_lt_of_le r.isLt (Nat.sub_le _ 1)
  have hr1_lt : r.val + 1 < sodSide n := by have := r.isLt; have := sodSide_ge n; omega
  have hrEnd_lt : len * sodSub n < sodSide n - 1 := sod_len_mul_sub_lt n len hlen2
  let f := sodPrefixFn n len st
  let rEnd : Fin (sodSide n - 1) := ⟨len * sodSub n, hrEnd_lt⟩
  dsimp only [f]
  rw [sodEdgeAx_eval]
  simp only [sodAssign_sodVar, decide_eq_true_eq]
  change -((if sodPrefixAct n len st ⟨r.val, hr_lt⟩ c = sodFin1 n then (1 : Int) else 0) *
      (if sodPrefixSucc n len st ⟨r.val, hr_lt⟩ c = c' then (1 : Int) else 0) *
      (1 - if sodPrefixAct n len st ⟨r.val + 1, hr1_lt⟩ c' = sodFin1 n then (1 : Int) else 0)) = _
  by_cases hr_eq : r = rEnd
  · subst hr_eq
    dsimp only [rEnd]
    simp only [↓reduceDIte]
    have hsucc : sodPrefixSucc n len st ⟨rEnd.val, hr_lt⟩ c = sodDeadCol n := by
      dsimp only [sodPrefixSucc, rEnd]
      have hmod : (len * sodSub n) % sodSub n = 0 := Nat.mul_mod_left _ _
      have hdiv : (len * sodSub n) / sodSub n = len := Nat.mul_div_cancel _ (sodSub_pos n)
      simp only [hmod, ↓reduceIte, hdiv, lt_self_iff_false, ↓reduceDIte]
      rfl
    have hact_next : sodPrefixAct n len st ⟨rEnd.val + 1, hr1_lt⟩ c' = sodFin0 n := by
      dsimp only [sodPrefixAct, rEnd]
      have hr0 : len * sodSub n + 1 ≠ 0 := by omega
      have hdiv : (len * sodSub n + 1 - 1) / sodSub n = len := by
        simpa using Nat.mul_div_cancel len (sodSub_pos n)
      simp only [hr0, ↓reduceIte, hdiv, lt_self_iff_false, ↓reduceDIte]
    rw [hsucc, hact_next]
    simp only [sodFin0_ne_sodFin1 n, ↓reduceIte]
    by_cases hact : sodPrefixAct n len st ⟨len * sodSub n, by omega⟩ c = sodFin1 n
    · by_cases hc' : c' = sodDeadCol n
      · subst hc'
        simp only [hact, ↓reduceIte]
        norm_num
      · have hne : sodDeadCol n ≠ c' := fun h => hc' h.symm
        simp only [hc', hne, ↓reduceIte]
        norm_num
    · simp only [hact, ↓reduceIte]
      split_ifs <;> norm_num
  · dsimp only [rEnd] at hr_eq
    simp only [hr_eq, ↓reduceDIte]
    have hval_ne : r.val ≠ len * sodSub n := fun h => hr_eq (Fin.ext h)
    by_cases hact : sodPrefixAct n len st ⟨r.val, hr_lt⟩ c = sodFin1 n
    · by_cases hgt : len * sodSub n < r.val
      · have hact0 : sodPrefixAct n len st ⟨r.val, hr_lt⟩ c = sodFin0 n := by
          dsimp only [sodPrefixAct]
          have hr0 : r.val ≠ 0 := by omega
          have hge : ¬ (r.val - 1) / sodSub n < len := by
            rw [not_lt, Nat.le_div_iff_mul_le (sodSub_pos n)]; omega
          simp only [hr0, ↓reduceIte, hge, ↓reduceDIte]
        exact False.elim (sodFin0_ne_sodFin1 n (hact0.symm.trans hact))
      · have hlt : r.val < len * sodSub n := by omega
        by_cases hmod : r.val % sodSub n = 0
        · let t := r.val / sodSub n
          have ht : t < len := (Nat.div_lt_iff_lt_mul (sodSub_pos n)).mpr hlt
          let ch := st t ht
          have hsucc_eq : sodPrefixSucc n len st ⟨r.val, hr_lt⟩ c =
              sodBlockCol n ch.block (ch.perms ⟨0, sodSub_pos n⟩ (sodLastR n)) := by
            have ht' : (⟨r.val, hr_lt⟩ : Fin (sodSide n)).val / sodSub n < len := ht
            have hact' : sodPrefixAct n len st ⟨r.val, hr_lt⟩ c = sodFin1 n := hact
            dsimp only [sodPrefixSucc]
            simp only [hmod, ↓reduceIte, ht', ↓reduceDIte, hact']
            rfl
          by_cases hc' : c' = sodBlockCol n ch.block (ch.perms ⟨0, sodSub_pos n⟩ (sodLastR n))
          · subst hc'
            have hr_eq_t : r.val = t * sodSub n := by
              have hm := Nat.div_add_mod r.val (sodSub n)
              rw [hmod, add_zero] at hm
              dsimp only [t]; nlinarith
            have hnext_lt : t * sodSub n + 1 + (⟨0, sodSub_pos n⟩ : Fin (sodSub n)).val < sodSide n := by
              dsimp only; omega
            have hnext_eq : (⟨r.val + 1, hr1_lt⟩ : Fin (sodSide n)) =
                ⟨t * sodSub n + 1 + (⟨0, sodSub_pos n⟩ : Fin (sodSub n)).val, hnext_lt⟩ := by
              apply Fin.ext; dsimp only; omega
            have hact_next : sodPrefixAct n len st ⟨r.val + 1, hr1_lt⟩
                (sodBlockCol n ch.block (ch.perms ⟨0, sodSub_pos n⟩ (sodLastR n))) = sodFin1 n := by
              rw [hnext_eq, sodPrefixAct_stage_block st ht]
              rw [Equiv.symm_apply_apply, sodZPlus_lastR]
              simp
            rw [hact_next]
            norm_num
          · have hne : sodPrefixSucc n len st ⟨r.val, hr_lt⟩ c ≠ c' := by
              rw [hsucc_eq]; exact fun h => hc' h.symm
            simp only [hne, ↓reduceIte]
            norm_num
        · have hsucc_pos : r.val ≠ 0 := by intro h0; rw [h0, Nat.zero_mod] at hmod; exact hmod rfl
          let t := (r.val - 1) / sodSub n
          let kVal := (r.val - 1) % sodSub n
          have ht : t < len := by
            dsimp only [t]; rw [Nat.div_lt_iff_lt_mul (sodSub_pos n)]; omega
          let ch := st t ht
          have ht' : ((⟨r.val, hr_lt⟩ : Fin (sodSide n)).val - 1) / sodSub n < len := ht
          have hdiv_c : c.val / sodSub n = ch.block.val + 1 := by
            dsimp only [sodPrefixAct] at hact
            simp only [hsucc_pos, ↓reduceIte, ht', ↓reduceDIte] at hact
            dsimp only [ch, t]
            by_contra hne
            simp only [hne, ↓reduceIte] at hact
            exact sodFin0_ne_sodFin1 n hact
          have hk1 : kVal + 1 < sodSub n := by
            by_contra hge
            have hkeq : kVal = sodSub n - 1 := by
              have := Nat.mod_lt (r.val - 1) (sodSub_pos n); omega
            have hm := Nat.div_add_mod (r.val - 1) (sodSub n)
            have hmul : (t + 1) * sodSub n = sodSub n * ((r.val - 1) / sodSub n) + sodSub n := by
              dsimp only [t]; rw [Nat.succ_mul, Nat.mul_comm]
            have hr_mul : r.val = (t + 1) * sodSub n := by dsimp only [kVal] at *; omega
            have h0 : r.val % sodSub n = 0 := by rw [hr_mul, Nat.mul_mod_left]
            exact hmod h0
          let k : Fin (sodSub n) := ⟨kVal, by omega⟩
          let kNext : Fin (sodSub n) := ⟨kVal + 1, hk1⟩
          let v : Fin (sodSub n) := ⟨c.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
          have hz : sodZPlus n ch.bits ((ch.perms k).symm v) = true := by
            dsimp only [sodPrefixAct] at hact
            have hdiv' : c.val / sodSub n = (st ((r.val - 1) / sodSub n) ht').block.val + 1 := hdiv_c
            simp only [hsucc_pos, ↓reduceIte, ht', ↓reduceDIte, hdiv'] at hact
            by_contra hzf
            have hzf' : sodZPlus n ch.bits ((ch.perms k).symm v) = false :=
              Bool.eq_false_iff.mpr hzf
            dsimp only [k, v, ch, t, kVal] at hzf'
            rw [hzf'] at hact
            simp only [Bool.false_eq_true, ↓reduceIte] at hact
            exact sodFin0_ne_sodFin1 n hact
          have hsucc_eq : sodPrefixSucc n len st ⟨r.val, hr_lt⟩ c =
              sodBlockCol n ch.block (ch.perms kNext ((ch.perms k).symm v)) := by
            have hdiv' : c.val / sodSub n = (st ((r.val - 1) / sodSub n) ht').block.val + 1 := hdiv_c
            dsimp only [sodPrefixSucc, kVal, kNext, ch, t]
            simp only [hmod, ↓reduceIte, ht', ↓reduceDIte, hdiv']
            rw [dite_eq_left_of_eq_true (eq_true hk1)]
          by_cases hc' : c' = sodBlockCol n ch.block (ch.perms kNext ((ch.perms k).symm v))
          · subst hc'
            have hr_eq_tk : r.val + 1 = t * sodSub n + 1 + kNext.val := by
              have hm := Nat.div_add_mod (r.val - 1) (sodSub n)
              have hmul : t * sodSub n = sodSub n * ((r.val - 1) / sodSub n) := by
                dsimp only [t]; exact Nat.mul_comm _ _
              dsimp only [kVal, kNext] at *; omega
            have hnext_eq : (⟨r.val + 1, hr1_lt⟩ : Fin (sodSide n)) =
                ⟨t * sodSub n + 1 + kNext.val, by omega⟩ := Fin.ext hr_eq_tk
            have hact_next : sodPrefixAct n len st ⟨r.val + 1, hr1_lt⟩
                (sodBlockCol n ch.block (ch.perms kNext ((ch.perms k).symm v))) = sodFin1 n := by
              rw [hnext_eq, sodPrefixAct_stage_block st ht kNext]
              rw [Equiv.symm_apply_apply]
              dsimp only [ch] at hz
              rw [hz]
              simp only [↓reduceIte]
            rw [hact_next]
            norm_num
          · have hne : sodPrefixSucc n len st ⟨r.val, hr_lt⟩ c ≠ c' := by
              rw [hsucc_eq]; exact fun h => hc' h.symm
            simp only [hne, ↓reduceIte]
            norm_num
    · simp only [hact, ↓reduceIte]
      norm_num

private lemma list_sum_indicator_eq_one {α : Type*} [DecidableEq α] (x₀ : α) :
    ∀ {xs : List α}, xs.Nodup → x₀ ∈ xs →
      (xs.map fun a => if a = x₀ then (1 : Int) else 0).sum = 1
  | [], _, h => nomatch h
  | x :: xs, hnd, hmem => by
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hxs
    · simp only [↓reduceIte]
      have h0 : (xs.map fun a => if a = x₀ then (1 : Int) else 0).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          have hne : a ≠ x₀ := fun he => hnd'.1 (he ▸ ha)
          simp only [hne, ↓reduceIte]
      rw [h0, add_zero]
    · have hne : x ≠ x₀ := fun h => hnd'.1 (h ▸ hxs)
      simp only [hne, ↓reduceIte, zero_add]
      exact list_sum_indicator_eq_one x₀ hnd'.2 hxs

private lemma sodSAAxiom_eval_sodPrefixFn {n len : Nat} (hlen1 : 1 ≤ len) (hlen2 : len ≤ sodSub n - 1)
    (st : ∀ t, t < len → SodStageChoice n) {ax : MLPoly (sodVarCount n)}
    (hax : ax ∈ sodSAAxioms n) :
    let f := sodPrefixFn n len st
    let rEnd : Fin (sodSide n - 1) := ⟨len * sodSub n, sod_len_mul_sub_lt n len hlen2⟩
    let lastCh := st (len - 1) (by omega)
    (∃ v : Fin (sodSub n), ax = sodEdgeAx n rEnd (sodBlockCol n lastCh.block v) (sodDeadCol n) ∧
        ax.eval (sodAssign n f) =
          if sodZPlus n lastCh.bits ((lastCh.perms (sodLastR n)).symm v) then (-1 : Int) else 0) ∨
      ((∀ v : Fin (sodSub n), ax ≠ sodEdgeAx n rEnd (sodBlockCol n lastCh.block v) (sodDeadCol n)) ∧
        ax.eval (sodAssign n f) = 0) := by
  classical
  have hrEnd_lt : len * sodSub n < sodSide n - 1 := sod_len_mul_sub_lt n len hlen2
  let rEnd : Fin (sodSide n - 1) := ⟨len * sodSub n, hrEnd_lt⟩
  let lastCh := st (len - 1) (by omega)
  by_cases hex : ∃ v : Fin (sodSub n),
      ax = sodEdgeAx n rEnd (sodBlockCol n lastCh.block v) (sodDeadCol n)
  · obtain ⟨v, rfl⟩ := hex
    refine Or.inl ⟨v, rfl, ?_⟩
    rw [sod_edgeAx_eval_sodPrefixFn hlen1 hlen2 st rEnd (sodBlockCol n lastCh.block v) (sodDeadCol n)]
    dsimp only [rEnd, lastCh]
    simp only [↓reduceDIte, ↓reduceIte]
    have hact_iff := sodPrefix_row_end_act_iff hlen1 hlen2 st (sodBlockCol n lastCh.block v)
    by_cases hz : sodZPlus n lastCh.bits ((lastCh.perms (sodLastR n)).symm v) = true
    · have h1 : sodPrefixAct n len st ⟨len * sodSub n, by omega⟩ (sodBlockCol n lastCh.block v) =
          sodFin1 n := hact_iff.mpr ⟨v, rfl, hz⟩
      dsimp only [lastCh] at h1 hz
      simp only [h1, hz, ↓reduceIte]
    · have h0 : sodPrefixAct n len st ⟨len * sodSub n, by omega⟩ (sodBlockCol n lastCh.block v) ≠
          sodFin1 n := by
        intro h1
        obtain ⟨v', hv', hz'⟩ := hact_iff.mp h1
        have hvv : v = v' := ((sodBlockCol_inj n).mp hv').2
        subst hvv
        exact hz hz'
      dsimp only [lastCh] at h0 hz
      simp only [h0, hz, Bool.false_eq_true, ↓reduceIte]
  · refine Or.inr ⟨fun v hv => hex ⟨v, hv⟩, ?_⟩
    rcases mem_sodSAAxioms_cases hax with
      ⟨q, rfl⟩ | ⟨q, rfl⟩ | ⟨q, a₁, a₂, hne, rfl⟩ | rfl | ⟨c, rfl⟩ | ⟨c', rfl⟩ | ⟨r, c, c', rfl⟩
    · rw [sodPartPosAx_eval]
      have hf := fun a => sodAssign_sodVar n (sodPrefixFn n len st) q a
      simp only [hf]
      have hmap : ((List.finRange (sodSide n)).map fun a =>
          if decide (sodPrefixFn n len st q = a) = true then (1 : Int) else 0) =
          (List.finRange (sodSide n)).map fun a =>
            if a = sodPrefixFn n len st q then (1 : Int) else 0 := by
        refine List.map_congr_left fun a _ => ?_
        by_cases ha : a = sodPrefixFn n len st q
        · subst ha; simp
        · simp [ha, Ne.symm ha]
      rw [hmap, list_sum_indicator_eq_one _ (List.nodup_finRange _) (List.mem_finRange _)]
      norm_num
    · rw [sodPartNegAx_eval]
      have hf := fun a => sodAssign_sodVar n (sodPrefixFn n len st) q a
      simp only [hf]
      have hmap : ((List.finRange (sodSide n)).map fun a =>
          if decide (sodPrefixFn n len st q = a) = true then (1 : Int) else 0) =
          (List.finRange (sodSide n)).map fun a =>
            if a = sodPrefixFn n len st q then (1 : Int) else 0 := by
        refine List.map_congr_left fun a _ => ?_
        by_cases ha : a = sodPrefixFn n len st q
        · subst ha; simp
        · simp [ha, Ne.symm ha]
      rw [hmap, list_sum_indicator_eq_one _ (List.nodup_finRange _) (List.mem_finRange _)]
      norm_num
    · rw [sodConflictAx_eval, sodAssign_sodVar, sodAssign_sodVar]
      by_cases h1 : sodPrefixFn n len st q = a₁
      · subst h1; simp [hne]
      · simp [h1]
    · rw [sodStartAx_eval, sodAssign_sodVar]
      have hact0 : sodPrefixFn n len st (sodFin0 n, sodFin0 n, true) = sodFin1 n := by
        dsimp only [sodPrefixFn, sodPrefixAct, sodFin0]
        simp
      rw [hact0]; simp
    · rw [sodBotAx_eval, sodAssign_sodVar]
      have hlast : sodPrefixFn n len st (⟨sodSide n - 1,
          Nat.sub_lt (lt_of_lt_of_le (by omega) (sodSide_ge n)) Nat.zero_lt_one⟩, c, true) = sodFin0 n := by
        dsimp only [sodPrefixFn, sodPrefixAct]
        have hs : sodSide n = sodSub n * sodSub n := rfl
        have hr0 : sodSide n - 1 ≠ 0 := by have := sodSide_ge n; omega
        have hge : ¬ (sodSide n - 1 - 1) / sodSub n < len := by
          rw [not_lt, Nat.le_div_iff_mul_le (sodSub_pos n)]
          have hs32 := sodSub_ge32 n
          have hmul : len * sodSub n ≤ (sodSub n - 1) * sodSub n := Nat.mul_le_mul_right _ hlen2
          have hsub : (sodSub n - 1) * sodSub n + sodSub n = sodSub n * sodSub n := by
            have hp := sodSub_pos n; zify [hp]; ring
          omega
        simp only [hr0, ↓reduceIte, hge, ↓reduceDIte]
      rw [hlast, decide_eq_false (sodFin0_ne_sodFin1 n)]
      norm_num
    · rw [sodRow0EdgeAx_eval, sodAssign_sodVar, sodAssign_sodVar]
      let ch0 := st 0 (by omega)
      have hsucc0 : sodPrefixFn n len st (sodFin0 n, sodFin0 n, false) =
          sodBlockCol n ch0.block (ch0.perms ⟨0, sodSub_pos n⟩ (sodLastR n)) := by
        have hlen0 : 0 < len := hlen1
        dsimp only [sodPrefixFn, sodPrefixSucc, sodPrefixAct, sodFin0]
        simp only [Nat.zero_mod, Nat.zero_div, hlen0, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
        rfl
      by_cases hc' : c' = sodBlockCol n ch0.block (ch0.perms ⟨0, sodSub_pos n⟩ (sodLastR n))
      · subst hc'
        have hr1 : (⟨1, lt_of_lt_of_le (by omega) (sodSide_ge n)⟩ : Fin (sodSide n)) = sodFin1 n := rfl
        have h1lt : 0 * sodSub n + 1 + (⟨0, sodSub_pos n⟩ : Fin (sodSub n)).val < sodSide n := by
          dsimp only; have := sodSide_ge n; omega
        have hact1 : sodPrefixFn n len st (sodFin1 n,
            sodBlockCol n ch0.block (ch0.perms ⟨0, sodSub_pos n⟩ (sodLastR n)), true) = sodFin1 n := by
          have h1eq : (sodFin1 n : Fin (sodSide n)) =
              ⟨0 * sodSub n + 1 + (⟨0, sodSub_pos n⟩ : Fin (sodSub n)).val, h1lt⟩ :=
            Fin.ext (by simp [sodFin1])
          change sodPrefixAct n len st (sodFin1 n)
            (sodBlockCol n ch0.block (ch0.perms ⟨0, sodSub_pos n⟩ (sodLastR n))) = sodFin1 n
          conv_lhs => rw [h1eq]
          dsimp only [ch0]
          rw [sodPrefixAct_stage_block st (by omega) ⟨0, sodSub_pos n⟩]
          rw [Equiv.symm_apply_apply, sodZPlus_lastR]
          simp
        rw [hact1]; simp
      · have hne : sodPrefixFn n len st (sodFin0 n, sodFin0 n, false) ≠ c' := by
          rw [hsucc0]; exact fun h => hc' h.symm
        rw [decide_eq_false hne]; simp
    · rw [sod_edgeAx_eval_sodPrefixFn hlen1 hlen2 st r c c']
      by_cases hre : r = ⟨len * sodSub n, sod_len_mul_sub_lt n len hlen2⟩
      · subst hre
        simp only [↓reduceDIte]
        by_cases hc' : c' = sodDeadCol n
        · subst hc'
          by_cases hact : sodPrefixAct n len st ⟨len * sodSub n, by omega⟩ c = sodFin1 n
          · obtain ⟨v, hcv, _⟩ := (sodPrefix_row_end_act_iff hlen1 hlen2 st c).mp hact
            subst hcv
            exact False.elim (hex ⟨v, rfl⟩)
          · simp [hact]
        · simp [hc']
      · simp only [hre, ↓reduceDIte]

/-! ### Block 3C: Kept-Leaf Clean-Up, `swapTail` Involution, and Polynomial Extraction -/

private lemma sod_kept_preserves_nonblock {n i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (ch : SodStageChoice n) (kl : SodKeptLeaf n)
    (hfires : ∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2)
    (havoid : ∀ p ∈ kl.path, i * sodSub n < p.1.1.val →
      p.1.2.1.val / sodSub n ≠ ch.block.val + 1) :
    ∀ p ∈ kl.path, sodPrefixFn n (i + 1) (sodPrefixSnoc st ch) p.1 = p.2 := by
  intro p hp
  rcases p with ⟨⟨r, c, b⟩, a⟩
  have hpre := hfires ((r, c, b), a) hp
  dsimp only [sodPrefixFn] at hpre ⊢
  by_cases hr_lt : r.val < i * sodSub n
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
      exact (sodPrefixSucc_snoc_lt st ch hr_lt).trans hpre
    · simp only [↓reduceIte] at hpre ⊢
      exact (sodPrefixAct_snoc_le st ch (Nat.le_of_lt hr_lt)).trans hpre
  · by_cases hr_eq : r.val = i * sodSub n
    · cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
        obtain ⟨h0, h1⟩ := sodPrefixSucc_snoc_entry st ch hr_eq
        have ha : a = sodFin0 n := hpre.symm.trans h0
        rw [h1]
        by_cases hact : sodPrefixAct n i st r c = sodFin1 n
        · have hr1_lt : r.val + 1 < sodSide n := by
            have hmul : (i + 1) * sodSub n < sodSide n - 1 := sod_len_mul_sub_lt n (i + 1) hi
            have hs : 0 < sodSub n := sodSub_pos n
            have hi1 : i * sodSub n + sodSub n = (i + 1) * sodSub n := (Nat.succ_mul i (sodSub n)).symm
            omega
          obtain ⟨⟨a₀, ha₀⟩, ⟨a₁, ha₁⟩⟩ := kl.closed r c a hr1_lt hp
          have ha₀_eq : a₀ = sodFin1 n := by
            have h' := hfires ((r, c, true), a₀) ha₀
            dsimp only [sodPrefixFn] at h'
            rw [hact] at h'
            exact h'.symm
          have ha₁_eq : a₁ = sodFin0 n := by
            have hact1 : sodPrefixAct n i st ⟨r.val + 1, hr1_lt⟩ a = sodFin0 n := by
              dsimp only [sodPrefixAct]
              have hr0 : r.val + 1 ≠ 0 := by omega
              have hdiv : (r.val + 1 - 1) / sodSub n = i := by
                rw [hr_eq]; simp [Nat.mul_div_cancel _ (sodSub_pos n)]
              simp only [hr0, ↓reduceIte, hdiv, lt_self_iff_false, ↓reduceDIte]
            have h' := hfires ((⟨r.val + 1, hr1_lt⟩, a, true), a₁) ha₁
            dsimp only [sodPrefixFn] at h'
            rw [hact1] at h'
            exact h'.symm
          have hbot := (sodWitSol_none_props n kl.path kl.nonwit).2.2 r c a hr1_lt a₁ hp
            (ha₀_eq ▸ ha₀) ha₁
          exact False.elim (sodFin0_ne_sodFin1 n (ha₁_eq ▸ hbot))
        · simp only [hact, ↓reduceIte, ha]
      · simp only [↓reduceIte] at hpre ⊢
        exact (sodPrefixAct_snoc_le st ch (Nat.le_of_eq hr_eq)).trans hpre
    · have hr_gt : i * sodSub n < r.val := by omega
      by_cases hr_le : r.val ≤ (i + 1) * sodSub n
      · have hc := havoid ((r, c, b), a) hp hr_gt
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
          obtain ⟨h1, h0⟩ := sodPrefixSucc_snoc_mid_nonblock st ch hr_gt hr_le hc
          exact h1.trans (h0.symm.trans hpre)
        · simp only [↓reduceIte] at hpre ⊢
          obtain ⟨h1, h0⟩ := sodPrefixAct_snoc_mid_nonblock st ch hr_gt hr_le hc
          exact h1.trans (h0.symm.trans hpre)
      · have hr_big : (i + 1) * sodSub n < r.val := by omega
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hpre ⊢
          obtain ⟨h1, h0⟩ := sodPrefixSucc_snoc_gt st ch hr_big
          exact h1.trans (h0.symm.trans hpre)
        · simp only [↓reduceIte] at hpre ⊢
          obtain ⟨h1, h0⟩ := sodPrefixAct_snoc_gt st ch hr_big
          exact h1.trans (h0.symm.trans hpre)

private lemma list_sum_nat_swap {α β : Type*} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b ys ihy =>
      simp only [List.map_cons, List.sum_cons]
      omega

private lemma sod_exists_min_weighted {α : Type*} :
    ∀ (xs : List α) (_hxs : xs ≠ []) (w : α → Nat) (B : Nat),
      (xs.map w).sum ≤ B → ∃ x ∈ xs, xs.length * w x ≤ B
  | [], hxs, _, _, _ => False.elim (hxs rfl)
  | [x], _, w, B, hsum => ⟨x, List.mem_cons_self, by simpa using hsum⟩
  | x :: y :: ys, _, w, B, hsum => by
    have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
    have hsum' : w x + ((y :: ys).map w).sum ≤ B := by simpa using hsum
    obtain ⟨m, hm_mem, hm_le⟩ :=
      sod_exists_min_weighted (y :: ys) hne w ((y :: ys).map w).sum (le_refl _)
    by_cases hxm : w x ≤ w m
    · refine ⟨x, List.mem_cons_self, ?_⟩
      simp only [List.length_cons] at hm_le ⊢
      have hm_le' : (ys.length + 1) * w x ≤ (ys.length + 1) * w m := Nat.mul_le_mul_left _ hxm
      nlinarith
    · refine ⟨m, List.mem_cons_of_mem _ hm_mem, ?_⟩
      simp only [List.length_cons] at hm_le ⊢
      have hmx : w m ≤ w x := by omega
      nlinarith

private lemma sod_touchesBlock_sum_le (n i : Nat) :
    ∀ path : List (sodQ n × sodAns n),
      ((List.finRange (sodSub n - 1)).map fun j =>
        if path.any (fun p => decide (i * sodSub n < p.1.1.val ∧
            p.1.2.1.val / sodSub n = j.val + 1)) then (1 : Nat) else 0).sum ≤ path.length
  | [] => by simp
  | p :: rest => by
    have ih := sod_touchesBlock_sum_le n i rest
    have hpoint : ((List.finRange (sodSub n - 1)).map fun j =>
        if (p :: rest).any (fun p' => decide (i * sodSub n < p'.1.1.val ∧
            p'.1.2.1.val / sodSub n = j.val + 1)) then (1 : Nat) else 0).sum ≤
        ((List.finRange (sodSub n - 1)).map fun j =>
          (if decide (i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j.val + 1) then 1 else 0) +
          (if rest.any (fun p' => decide (i * sodSub n < p'.1.1.val ∧
            p'.1.2.1.val / sodSub n = j.val + 1)) then 1 else 0)).sum := by
      refine List.sum_le_sum fun j _ => ?_
      simp only [List.any_cons]
      by_cases h1 : i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j.val + 1
      · simp only [decide_eq_true h1, Bool.true_or, ↓reduceIte]; omega
      · simp only [decide_eq_false h1, Bool.false_or, Bool.false_eq_true, ↓reduceIte, zero_add]
        exact le_refl _
    have hsplit : ((List.finRange (sodSub n - 1)).map fun j =>
        (if decide (i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j.val + 1) then 1 else 0) +
        (if rest.any (fun p' => decide (i * sodSub n < p'.1.1.val ∧
          p'.1.2.1.val / sodSub n = j.val + 1)) then 1 else 0)).sum =
        ((List.finRange (sodSub n - 1)).map fun j =>
          if decide (i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j.val + 1) then 1 else 0).sum +
        ((List.finRange (sodSub n - 1)).map fun j =>
          if rest.any (fun p' => decide (i * sodSub n < p'.1.1.val ∧
            p'.1.2.1.val / sodSub n = j.val + 1)) then 1 else 0).sum := by
      induction List.finRange (sodSub n - 1) with
      | nil => simp
      | cons a xs ihl => simp only [List.map_cons, List.sum_cons, ihl]; omega
    have hsingle : ((List.finRange (sodSub n - 1)).map fun j =>
        if decide (i * sodSub n < p.1.1.val ∧
          p.1.2.1.val / sodSub n = j.val + 1) then (1 : Nat) else 0).sum ≤ 1 := by
      have hnd := List.nodup_finRange (sodSub n - 1)
      have hsub : ∀ (xs : List (Fin (sodSub n - 1))), xs.Nodup →
          (xs.map fun j => if decide (i * sodSub n < p.1.1.val ∧
            p.1.2.1.val / sodSub n = j.val + 1) then (1 : Nat) else 0).sum ≤ 1 := by
        intro xs hndxs
        induction xs with
        | nil => simp
        | cons j₁ restj ihj =>
          have hnd' := List.nodup_cons.mp hndxs
          simp only [List.map_cons, List.sum_cons]
          by_cases hhit : i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j₁.val + 1
          · simp only [decide_eq_true hhit, ↓reduceIte]
            have hrest0 : (restj.map fun j₂ => if decide (i * sodSub n < p.1.1.val ∧
                p.1.2.1.val / sodSub n = j₂.val + 1) then (1 : Nat) else 0).sum = 0 := by
              refine List.sum_eq_zero fun y hy => ?_
              obtain ⟨j₂, hj₂, rfl⟩ := List.mem_map.mp hy
              have hne : ¬ (i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j₂.val + 1) := by
                intro h2
                have heq : j₁ = j₂ := Fin.ext (by omega)
                exact hnd'.1 (heq ▸ hj₂)
              simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [decide_eq_false hhit, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ihj hnd'.2
      exact hsub _ hnd
    simp only [List.length_cons]
    omega

private lemma list_mul_sum_nat {α : Type*} (c : Nat) (xs : List α) (f : α → Nat) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, Nat.mul_add, ih]

private lemma list_sum_split_bool {α : Type*} (f g : α → Bool) (w : α → Nat) :
    ∀ xs : List α,
      (xs.map fun a => if f a && g a then w a else 0).sum +
        (xs.map fun a => if f a && !g a then w a else 0).sum =
      (xs.map fun a => if f a then w a else 0).sum
  | [] => by simp
  | x :: rest => by
    have ih := list_sum_split_bool f g w rest
    simp only [List.map_cons, List.sum_cons]
    cases f x <;> cases g x <;>
      simp only [Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte] <;>
      omega

private lemma sodPerm_mul_swap_symm {m : Nat} (p : Equiv.Perm (Fin m)) (a b v : Fin m) :
    ((p * Equiv.swap a b).symm v) = Equiv.swap a b (p.symm v) := by
  rw [Equiv.Perm.mul_def]
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap]

private lemma sodPerm_mul_swap_cancel {m : Nat} (p q : Equiv.Perm (Fin m)) (a b v : Fin m) :
    (p * Equiv.swap a b) ((q * Equiv.swap a b).symm v) = p (q.symm v) := by
  rw [Equiv.Perm.mul_def, Equiv.Perm.mul_def]
  simp

private lemma sod_exists_cleanup_block {n d i : Nat} (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1)
    (kept : List (SodKeptLeaf n)) (hkept_len : ∀ kl ∈ kept, kl.path.length ≤ 3 * d)
    (st : ∀ t, t < i → SodStageChoice n) :
    let fires (kl : SodKeptLeaf n) : Bool := decide (∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2)
    let J := (kept.map fun kl => if fires kl then kl.coeff else 0).sum
    ∃ j : Fin (sodSub n - 1),
      199 * J ≤ 200 * (kept.map fun kl =>
        if fires kl && !(kl.path.any fun p => decide (i * sodSub n < p.1.1.val ∧
            p.1.2.1.val / sodSub n = j.val + 1)) then kl.coeff else 0).sum := by
  classical
  dsimp only
  let fires (kl : SodKeptLeaf n) : Bool := decide (∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2)
  let touch (j : Fin (sodSub n - 1)) (kl : SodKeptLeaf n) : Bool :=
    kl.path.any fun p => decide (i * sodSub n < p.1.1.val ∧ p.1.2.1.val / sodSub n = j.val + 1)
  let loss (j : Fin (sodSub n - 1)) : Nat :=
    (kept.map fun kl => if fires kl && touch j kl then kl.coeff else 0).sum
  let J := (kept.map fun kl => if fires kl then kl.coeff else 0).sum
  have hsum_loss : ((List.finRange (sodSub n - 1)).map loss).sum ≤ (3 * d) * J := by
    have hsw := list_sum_nat_swap (List.finRange (sodSub n - 1)) kept
      (fun j kl => if fires kl && touch j kl then kl.coeff else 0)
    have hswap' : ((List.finRange (sodSub n - 1)).map loss).sum =
        (kept.map fun kl => ((List.finRange (sodSub n - 1)).map fun j =>
          if fires kl && touch j kl then kl.coeff else 0).sum).sum := hsw
    rw [hswap']
    have hmulJ : (3 * d) * J = (kept.map fun kl => (3 * d) * (if fires kl then kl.coeff else 0)).sum :=
      list_mul_sum_nat (3 * d) kept fun kl => if fires kl then kl.coeff else 0
    rw [hmulJ]
    refine List.sum_le_sum fun kl hkl => ?_
    by_cases hf : fires kl = true
    · simp only [hf, Bool.true_and, ↓reduceIte]
      have hsplit : ((List.finRange (sodSub n - 1)).map fun j =>
          if touch j kl = true then kl.coeff else 0).sum =
          kl.coeff * ((List.finRange (sodSub n - 1)).map fun j =>
            if touch j kl = true then 1 else 0).sum := by
        rw [list_mul_sum_nat]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        cases touch j kl <;> simp
      rw [hsplit]
      have hbd := le_trans (sod_touchesBlock_sum_le n i kl.path) (hkept_len kl hkl)
      rw [Nat.mul_comm kl.coeff]
      exact Nat.mul_le_mul_right _ hbd
    · have hff : fires kl = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.false_and, Bool.false_eq_true, ↓reduceIte, mul_zero]
      exact Nat.le_of_eq (List.sum_eq_zero fun y hy => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; rfl)
  have hne : List.finRange (sodSub n - 1) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    rw [List.length_finRange, List.length_nil] at hlen
    omega
  obtain ⟨j, _, hj⟩ := sod_exists_min_weighted (List.finRange (sodSub n - 1)) hne loss ((3 * d) * J)
    hsum_loss
  rw [List.length_finRange] at hj
  have h200 : 200 * (3 * d) ≤ sodSub n - 1 := by
    cases d with
    | zero => omega
    | succ d' => nlinarith
  have hloss200 : 200 * loss j ≤ J := by
    by_cases hd0 : d = 0
    · subst hd0
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.le_zero] at hj
      have hpos : 0 < sodSub n - 1 := by have := sodSub_ge32 n; omega
      have hloss0 : loss j = 0 := (Nat.mul_eq_zero.mp hj).resolve_left (Nat.ne_of_gt hpos)
      rw [hloss0]; omega
    · have h1 : (200 * (3 * d)) * loss j ≤ (sodSub n - 1) * loss j := Nat.mul_le_mul_right _ h200
      have h2 : 200 * ((3 * d) * loss j) ≤ (3 * d) * J := by
        have : (200 * (3 * d)) * loss j = 200 * ((3 * d) * loss j) := by ring
        omega
      have h3 : (3 * d) * (200 * loss j) ≤ (3 * d) * J := by
        have : (3 * d) * (200 * loss j) = 200 * ((3 * d) * loss j) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left h3 (by omega)
  have hadd : loss j + (kept.map fun kl => if fires kl && !touch j kl then kl.coeff else 0).sum = J :=
    list_sum_split_bool fires (touch j) SodKeptLeaf.coeff kept
  refine ⟨j, ?_⟩
  have hk_sum := hadd
  dsimp only [loss, J, fires, touch] at hloss200 hk_sum
  omega

private def sodSwapTail (n : Nat) (π : sodPermTuple n) (gap : Fin (sodSub n))
    (u : Fin (sodSub n - 1)) : sodPermTuple n := fun k =>
  if gap.val ≤ k.val then π k * Equiv.swap (sodUFin n u) (sodLastR n) else π k

private lemma sodSwapTail_involutive (n : Nat) (gap : Fin (sodSub n)) (u : Fin (sodSub n - 1))
    (π : sodPermTuple n) : sodSwapTail n (sodSwapTail n π gap u) gap u = π := by
  funext k
  dsimp only [sodSwapTail]
  by_cases hk : gap.val ≤ k.val
  · simp only [hk, ↓reduceIte]
    ext x
    simp
  · simp only [hk, ↓reduceIte]

private def sodSwapTailEquiv (n : Nat) (gap : Fin (sodSub n)) (u : Fin (sodSub n - 1)) :
    sodPermTuple n ≃ sodPermTuple n where
  toFun := fun π => sodSwapTail n π gap u
  invFun := fun π => sodSwapTail n π gap u
  left_inv := sodSwapTail_involutive n gap u
  right_inv := sodSwapTail_involutive n gap u

private lemma sodSwapTail_lastR_symm (n : Nat) (π : sodPermTuple n) (gap : Fin (sodSub n))
    (u : Fin (sodSub n - 1)) (v : Fin (sodSub n)) :
    ((sodSwapTail n π gap u (sodLastR n)).symm v) =
      Equiv.swap (sodUFin n u) (sodLastR n) ((π (sodLastR n)).symm v) := by
  have hle : gap.val ≤ (sodLastR n).val := by
    dsimp only [sodLastR]; omega
  dsimp only [sodSwapTail]
  simp only [hle, ↓reduceIte]
  rw [Equiv.Perm.mul_def]
  simp [Equiv.trans_apply, Equiv.symm_swap]

private lemma sodPrefixFn_swapTail_eq {n i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1)) (π : sodPermTuple n)
    (gap : Fin (sodSub n)) (u : Fin (sodSub n - 1)) (z : Fin (sodSub n - 1) → Bool)
    (hu : z u = true) (q : sodQ n) (hq : ¬ (q.2.2 = false ∧ q.1.val = i * sodSub n + gap.val)) :
    sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, sodSwapTail n π gap u, z⟩) q =
      sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩) q := by
  rcases q with ⟨r, c, b⟩
  dsimp only at hq
  have hact_eq : ∀ r' c',
      sodPrefixAct n (i + 1) (sodPrefixSnoc st ⟨j, sodSwapTail n π gap u, z⟩) r' c' =
      sodPrefixAct n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩) r' c' := by
    intro r' c'
    dsimp only [sodPrefixAct]
    by_cases hr0 : r'.val = 0
    · simp only [hr0, ↓reduceIte]
    · simp only [hr0, ↓reduceIte]
      by_cases ht1 : (r'.val - 1) / sodSub n < i + 1
      · simp only [ht1, ↓reduceDIte]
        by_cases hti : (r'.val - 1) / sodSub n < i
        · dsimp only [sodPrefixSnoc]
          simp only [hti, ↓reduceDIte]
        · have hteq : (r'.val - 1) / sodSub n = i := by omega
          dsimp only [sodPrefixSnoc]
          simp only [hti, ↓reduceDIte]
          by_cases hdiv : c'.val / sodSub n = j.val + 1
          · simp only [hdiv, ↓reduceIte]
            dsimp only [sodSwapTail]
            by_cases hle : gap.val ≤ (⟨(r'.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩ :
                Fin (sodSub n)).val
            · simp only [hle, ↓reduceIte]
              rw [sodPerm_mul_swap_symm, sodZPlus_swap n z u hu]
            · simp only [hle, ↓reduceIte]
          · simp only [hdiv, ↓reduceIte]
      · simp only [ht1, ↓reduceDIte]
  cases b
  · dsimp only [sodPrefixFn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [sodPrefixSucc]
    by_cases hmod : r.val % sodSub n = 0
    · simp only [hmod, ↓reduceIte]
      by_cases ht1 : r.val / sodSub n < i + 1
      · simp only [ht1, ↓reduceDIte]
        rw [hact_eq r c]
        by_cases hti : r.val / sodSub n < i
        · dsimp only [sodPrefixSnoc]
          simp only [hti, ↓reduceDIte]
        · have hteq : r.val / sodSub n = i := by omega
          have hr_eq : r.val = i * sodSub n := by
            have hm := Nat.div_add_mod r.val (sodSub n)
            rw [hmod, add_zero, hteq, Nat.mul_comm] at hm
            exact hm.symm
          have hgap_ne : gap.val ≠ 0 := by
            intro hg0; apply hq; refine ⟨rfl, ?_⟩; omega
          have hnotle : ¬ gap.val ≤ 0 := by omega
          dsimp only [sodPrefixSnoc]
          simp only [hti, ↓reduceDIte]
          dsimp only [sodSwapTail]
          simp only [hnotle, ↓reduceIte]
      · simp only [ht1, ↓reduceDIte]
    · simp only [hmod, ↓reduceIte]
      by_cases ht1 : (r.val - 1) / sodSub n < i + 1
      · simp only [ht1, ↓reduceDIte]
        by_cases hti : (r.val - 1) / sodSub n < i
        · dsimp only [sodPrefixSnoc]
          simp only [hti, ↓reduceDIte]
        · have hteq : (r.val - 1) / sodSub n = i := by omega
          dsimp only [sodPrefixSnoc]
          simp only [hti, ↓reduceDIte]
          by_cases hdiv : c.val / sodSub n = j.val + 1
          · simp only [hdiv, ↓reduceIte]
            have hk1 : (r.val - 1) % sodSub n + 1 < sodSub n := by
              by_contra hge
              have hkeq : (r.val - 1) % sodSub n = sodSub n - 1 := by
                have := Nat.mod_lt (r.val - 1) (sodSub_pos n); omega
              have hr0 : r.val ≠ 0 := by
                intro h0; rw [h0, Nat.zero_mod] at hmod; exact hmod rfl
              have hm := Nat.div_add_mod (r.val - 1) (sodSub n)
              rw [hteq, hkeq] at hm
              have hsub : sodSub n * i + (sodSub n - 1) + 1 = (i + 1) * sodSub n := by
                have hp := sodSub_pos n; rw [Nat.succ_mul, Nat.mul_comm]; omega
              have hr_mul : r.val = (i + 1) * sodSub n := by omega
              exact hmod (by rw [hr_mul, Nat.mul_mod_left])
            simp only [hk1, ↓reduceDIte]
            have hr_ne0 : r.val ≠ 0 := by
              intro h0; rw [h0, Nat.zero_mod] at hmod; exact hmod rfl
            have hr_eq : r.val = i * sodSub n + 1 + (r.val - 1) % sodSub n := by
              have hm := Nat.div_add_mod (r.val - 1) (sodSub n)
              rw [hteq, Nat.mul_comm] at hm
              omega
            have hkne : (r.val - 1) % sodSub n + 1 ≠ gap.val := by
              intro hg; apply hq; refine ⟨rfl, ?_⟩; omega
            dsimp only [sodSwapTail]
            by_cases hklt : (r.val - 1) % sodSub n + 1 < gap.val
            · have h1 : ¬ gap.val ≤ (⟨(r.val - 1) % sodSub n + 1, hk1⟩ : Fin (sodSub n)).val := by
                dsimp only; omega
              have h2 : ¬ gap.val ≤ (⟨(r.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩ :
                  Fin (sodSub n)).val := by
                dsimp only; omega
              simp only [h1, h2, ↓reduceIte]
            · have h1 : gap.val ≤ (⟨(r.val - 1) % sodSub n + 1, hk1⟩ : Fin (sodSub n)).val := by
                dsimp only; omega
              have h2 : gap.val ≤ (⟨(r.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩ :
                  Fin (sodSub n)).val := by
                dsimp only; omega
              simp only [h1, h2, ↓reduceIte]
              rw [sodPerm_mul_swap_cancel]
          · simp only [hdiv, ↓reduceIte]
      · simp only [ht1, ↓reduceDIte]
  · exact hact_eq r c

private lemma sod_exists_gap_junta (n i : Nat) (J : JuntaTerm (sodVarCount n))
    (hdeg : J.deg < sodSub n) :
    ∃ gap : Fin (sodSub n), ∀ l ∈ DAGResolutionWidthSize.dedupLits J.lits,
      ¬ ((decodeSodVar n l.var).1.2.2 = false ∧
        (decodeSodVar n l.var).1.1.val = i * sodSub n + gap.val) := by
  let L := DAGResolutionWidthSize.dedupLits J.lits
  have hsum : ((List.finRange (sodSub n)).map fun g =>
      if L.any (fun l => decide ((decodeSodVar n l.var).1.2.2 = false ∧
        (decodeSodVar n l.var).1.1.val = i * sodSub n + g.val)) then (1 : Nat) else 0).sum ≤
      L.length := by
    clear hdeg
    induction L with
    | nil => simp
    | cons l rest ih =>
      have hpoint : ((List.finRange (sodSub n)).map fun g =>
          if (l :: rest).any (fun l' => decide ((decodeSodVar n l'.var).1.2.2 = false ∧
            (decodeSodVar n l'.var).1.1.val = i * sodSub n + g.val)) then (1 : Nat) else 0).sum ≤
          ((List.finRange (sodSub n)).map fun g =>
            if decide ((decodeSodVar n l.var).1.2.2 = false ∧
              (decodeSodVar n l.var).1.1.val = i * sodSub n + g.val) then 1 else 0).sum +
          ((List.finRange (sodSub n)).map fun g =>
            if rest.any (fun l' => decide ((decodeSodVar n l'.var).1.2.2 = false ∧
              (decodeSodVar n l'.var).1.1.val = i * sodSub n + g.val)) then 1 else 0).sum := by
        have hle : ∀ xs : List (Fin (sodSub n)),
            (xs.map fun g => if (l :: rest).any (fun l' =>
              decide ((decodeSodVar n l'.var).1.2.2 = false ∧
                (decodeSodVar n l'.var).1.1.val = i * sodSub n + g.val)) then 1 else 0).sum ≤
            (xs.map fun g => if decide ((decodeSodVar n l.var).1.2.2 = false ∧
              (decodeSodVar n l.var).1.1.val = i * sodSub n + g.val) then 1 else 0).sum +
            (xs.map fun g => if rest.any (fun l' =>
              decide ((decodeSodVar n l'.var).1.2.2 = false ∧
                (decodeSodVar n l'.var).1.1.val = i * sodSub n + g.val)) then 1 else 0).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons g gs ihx =>
            simp only [List.map_cons, List.sum_cons]
            rw [List.any_cons]
            by_cases h1 : (decodeSodVar n l.var).1.2.2 = false ∧
                (decodeSodVar n l.var).1.1.val = i * sodSub n + g.val
            · simp only [decide_eq_true h1, Bool.true_or, ↓reduceIte]; omega
            · simp only [decide_eq_false h1, Bool.false_or, Bool.false_eq_true, ↓reduceIte, zero_add]
              have := ihx; omega
        exact hle _
      have hsingle : ∀ xs : List (Fin (sodSub n)), xs.Nodup →
          (xs.map fun g => if decide ((decodeSodVar n l.var).1.2.2 = false ∧
            (decodeSodVar n l.var).1.1.val = i * sodSub n + g.val) then (1 : Nat) else 0).sum ≤ 1 := by
        intro xs hnd
        induction xs with
        | nil => simp
        | cons g gs ixg =>
          have hnd' := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.sum_cons]
          by_cases hg : (decodeSodVar n l.var).1.2.2 = false ∧
              (decodeSodVar n l.var).1.1.val = i * sodSub n + g.val
          · simp only [decide_eq_true hg, ↓reduceIte]
            have h0 : (gs.map fun g' => if decide ((decodeSodVar n l.var).1.2.2 = false ∧
                (decodeSodVar n l.var).1.1.val = i * sodSub n + g'.val) then (1 : Nat) else 0).sum = 0 := by
              refine List.sum_eq_zero fun y hy => ?_
              obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hy
              have hne : ¬ ((decodeSodVar n l.var).1.2.2 = false ∧
                  (decodeSodVar n l.var).1.1.val = i * sodSub n + g'.val) := by
                intro h2
                have hgv : g.val = g'.val := by have := hg.2; have := h2.2; omega
                exact hnd'.1 (Fin.ext hgv ▸ hg')
              simp only [decide_eq_false hne, Bool.false_eq_true, ↓reduceIte]
            omega
          · simp only [decide_eq_false hg, Bool.false_eq_true, ↓reduceIte, zero_add]
            exact ixg hnd'.2
      simp only [List.length_cons]
      have hs1 := hsingle (List.finRange (sodSub n)) (List.nodup_finRange _)
      omega
  have hne : List.finRange (sodSub n) ≠ [] := by
    intro hnil; have hl := congrArg List.length hnil
    rw [List.length_finRange, List.length_nil] at hl; have := sodSub_pos n; omega
  obtain ⟨gap, _, hgap⟩ := sod_exists_min_weighted (List.finRange (sodSub n)) hne _ L.length hsum
  rw [List.length_finRange] at hgap
  have hLlt : L.length < sodSub n := hdeg
  have hzero : (if L.any (fun l => decide ((decodeSodVar n l.var).1.2.2 = false ∧
      (decodeSodVar n l.var).1.1.val = i * sodSub n + gap.val)) then (1 : Nat) else 0) = 0 := by
    by_contra hnz
    have h1 : (if L.any (fun l => decide ((decodeSodVar n l.var).1.2.2 = false ∧
        (decodeSodVar n l.var).1.1.val = i * sodSub n + gap.val)) then (1 : Nat) else 0) = 1 := by
      split_ifs at hnz ⊢ <;> omega
    rw [h1, mul_one] at hgap
    omega
  refine ⟨gap, fun l hl hbad => ?_⟩
  have hany : L.any (fun l' => decide ((decodeSodVar n l'.var).1.2.2 = false ∧
      (decodeSodVar n l'.var).1.1.val = i * sodSub n + gap.val)) = true :=
    List.any_eq_true.mpr ⟨l, hl, decide_eq_true hbad⟩
  rw [hany] at hzero
  simp at hzero

private lemma sod_junta_swapTail_eq {n i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1)) (π : sodPermTuple n)
    (gap : Fin (sodSub n)) (u : Fin (sodSub n - 1)) (z : Fin (sodSub n - 1) → Bool)
    (hu : z u = true) (J : JuntaTerm (sodVarCount n))
    (hgap : ∀ l ∈ DAGResolutionWidthSize.dedupLits J.lits,
      ¬ ((decodeSodVar n l.var).1.2.2 = false ∧
        (decodeSodVar n l.var).1.1.val = i * sodSub n + gap.val)) :
    J.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, sodSwapTail n π gap u, z⟩))) =
      J.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) := by
  rw [JuntaTerm.toMLPoly_eval, JuntaTerm.toMLPoly_eval]
  have hall : (J.evalBool (sodAssign n (sodPrefixFn n (i + 1)
      (sodPrefixSnoc st ⟨j, sodSwapTail n π gap u, z⟩)))) =
      J.evalBool (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) := by
    dsimp only [JuntaTerm.evalBool]
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    constructor
    · intro h l hl
      have h1 := h l hl
      rw [sodLit_eval_sodAssign_eq, sodPrefixFn_swapTail_eq hi st j π gap u z hu _
        (hgap l (DAGResolutionWidthSize.mem_dedupLits.mpr hl))] at h1
      rw [sodLit_eval_sodAssign_eq]
      exact h1
    · intro h l hl
      have h1 := h l hl
      rw [sodLit_eval_sodAssign_eq, sodPrefixFn_swapTail_eq hi st j π gap u z hu _
        (hgap l (DAGResolutionWidthSize.mem_dedupLits.mpr hl))]
      rw [← sodLit_eval_sodAssign_eq]
      exact h1
  rw [hall]

/-! ### Block 3D: Polynomial Averaging, Stage Amplification, and `sod_saPoly_degree_lower_bound` -/

private def scaleRatConjPoly {m : Nat} (c : Rat) (P : RatConjPoly m) : RatConjPoly m :=
  P.map fun t => (c * t.1, t.2)

private lemma evalRatConjPoly_scale {m : Nat} (c : Rat) (P : RatConjPoly m) (z : Fin m → Bool) :
    evalRatConjPoly (scaleRatConjPoly c P) z = c * evalRatConjPoly P z := by
  induction P with
  | nil => simp [evalRatConjPoly, scaleRatConjPoly]
  | cons t rest ih =>
    simp only [scaleRatConjPoly, evalRatConjPoly, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    split_ifs <;> ring

private lemma scaleRatConjPoly_deg {m d : Nat} (c : Rat) (P : RatConjPoly m)
    (hdeg : ∀ t ∈ P, t.2.card ≤ d) : ∀ t ∈ scaleRatConjPoly c P, t.2.card ≤ d := by
  intro t ht
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  exact hdeg t₀ ht₀

private def mulRatConjPoly {m : Nat} (P Q : RatConjPoly m) : RatConjPoly m :=
  P.flatMap fun t₁ => Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ∪ t₂.2)

private lemma evalRatConjPoly_append {m : Nat} (P Q : RatConjPoly m) (z : Fin m → Bool) :
    evalRatConjPoly (P ++ Q) z = evalRatConjPoly P z + evalRatConjPoly Q z := by
  dsimp only [evalRatConjPoly]
  simp only [List.map_append, List.sum_append]

private lemma evalRatConjPoly_map_mul {m : Nat} (t₁ : Rat × Finset (Fin m))
    (Q : RatConjPoly m) (z : Fin m → Bool) :
    evalRatConjPoly (Q.map fun t₂ => (t₁.1 * t₂.1, t₁.2 ∪ t₂.2)) z =
      (if ∀ i ∈ t₁.2, z i = true then t₁.1 else 0) * evalRatConjPoly Q z := by
  induction Q with
  | nil => simp [evalRatConjPoly]
  | cons t₂ qrest ihq =>
    simp only [evalRatConjPoly, List.map_cons, List.sum_cons] at ihq ⊢
    rw [ihq]
    have hunion : (∀ i ∈ t₁.2 ∪ t₂.2, z i = true) ↔
        (∀ i ∈ t₁.2, z i = true) ∧ (∀ i ∈ t₂.2, z i = true) := by
      simp only [Finset.mem_union]
      exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩,
        fun ⟨h1, h2⟩ i hi => hi.elim (h1 i) (h2 i)⟩
    by_cases h1 : ∀ i ∈ t₁.2, z i = true <;> by_cases h2 : ∀ i ∈ t₂.2, z i = true
    · have h12 : ∀ i ∈ t₁.2 ∪ t₂.2, z i = true := hunion.mpr ⟨h1, h2⟩
      simp only [eq_true h1, eq_true h2, eq_true h12, ↓reduceIte]; ring
    · have h12 : ¬ ∀ i ∈ t₁.2 ∪ t₂.2, z i = true := fun h => h2 (hunion.mp h).2
      simp only [eq_true h1, eq_false h2, eq_false h12, ↓reduceIte]; ring
    · have h12 : ¬ ∀ i ∈ t₁.2 ∪ t₂.2, z i = true := fun h => h1 (hunion.mp h).1
      simp only [eq_false h1, eq_true h2, eq_false h12, ↓reduceIte]; ring
    · have h12 : ¬ ∀ i ∈ t₁.2 ∪ t₂.2, z i = true := fun h => h1 (hunion.mp h).1
      simp only [eq_false h1, eq_false h2, eq_false h12, ↓reduceIte]; ring

private lemma evalRatConjPoly_mul {m : Nat} (P Q : RatConjPoly m) (z : Fin m → Bool) :
    evalRatConjPoly (mulRatConjPoly P Q) z = evalRatConjPoly P z * evalRatConjPoly Q z := by
  dsimp only [mulRatConjPoly]
  induction P with
  | nil => simp [evalRatConjPoly]
  | cons t₁ rest ih =>
    rw [List.flatMap_cons, evalRatConjPoly_append, ih, evalRatConjPoly_map_mul]
    change (if ∀ i ∈ t₁.2, z i = true then t₁.1 else 0) * evalRatConjPoly Q z +
        evalRatConjPoly rest z * evalRatConjPoly Q z =
      ((if ∀ i ∈ t₁.2, z i = true then t₁.1 else 0) + evalRatConjPoly rest z) *
        evalRatConjPoly Q z
    ring

private lemma mulRatConjPoly_deg {m d₁ d₂ : Nat} (P Q : RatConjPoly m)
    (h1 : ∀ t ∈ P, t.2.card ≤ d₁) (h2 : ∀ t ∈ Q, t.2.card ≤ d₂) :
    ∀ t ∈ mulRatConjPoly P Q, t.2.card ≤ d₁ + d₂ := by
  intro t ht
  obtain ⟨t₁, ht₁, ht₂⟩ := List.mem_flatMap.mp ht
  obtain ⟨t₂, ht₂', rfl⟩ := List.mem_map.mp ht₂
  exact le_trans (Finset.card_union_le _ _) (Nat.add_le_add (h1 t₁ ht₁) (h2 t₂ ht₂'))

private lemma evalRatConjPoly_flatMap {α : Type*} {m : Nat} (xs : List α)
    (g : α → RatConjPoly m) (z : Fin m → Bool) :
    evalRatConjPoly (xs.flatMap g) z = (xs.map fun x => evalRatConjPoly (g x) z).sum := by
  induction xs with
  | nil => simp [evalRatConjPoly]
  | cons x rest ih =>
    rw [List.flatMap_cons, evalRatConjPoly_append, ih, List.map_cons, List.sum_cons]

private lemma sodPrefixFn_indep_bits {n i : Nat} (st : ∀ t, t < i → SodStageChoice n)
    (j : Fin (sodSub n - 1)) (π : sodPermTuple n) (z₁ z₂ : Fin (sodSub n - 1) → Bool)
    (q : sodQ n)
    (hn : ¬ (q.2.2 = true ∧ i * sodSub n < q.1.val ∧ q.1.val ≤ (i + 1) * sodSub n ∧
      q.2.1.val / sodSub n = j.val + 1)) :
    sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z₁⟩) q =
      sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z₂⟩) q := by
  rcases q with ⟨r, c, b⟩
  dsimp only at hn
  have hact_le_or_gt : ∀ r' c',
      r'.val ≤ i * sodSub n ∨ (i + 1) * sodSub n < r'.val ∨ c'.val / sodSub n ≠ j.val + 1 →
      sodPrefixAct n (i + 1) (sodPrefixSnoc st ⟨j, π, z₁⟩) r' c' =
      sodPrefixAct n (i + 1) (sodPrefixSnoc st ⟨j, π, z₂⟩) r' c' := by
    intro r' c' hor
    rcases hor with hrle | hrgt | hcne
    · rw [sodPrefixAct_snoc_le st ⟨j, π, z₁⟩ hrle, sodPrefixAct_snoc_le st ⟨j, π, z₂⟩ hrle]
    · rw [(sodPrefixAct_snoc_gt st ⟨j, π, z₁⟩ hrgt).1,
        (sodPrefixAct_snoc_gt st ⟨j, π, z₂⟩ hrgt).1]
    · by_cases hrle : r'.val ≤ i * sodSub n
      · rw [sodPrefixAct_snoc_le st ⟨j, π, z₁⟩ hrle, sodPrefixAct_snoc_le st ⟨j, π, z₂⟩ hrle]
      · by_cases hrgt : (i + 1) * sodSub n < r'.val
        · rw [(sodPrefixAct_snoc_gt st ⟨j, π, z₁⟩ hrgt).1,
            (sodPrefixAct_snoc_gt st ⟨j, π, z₂⟩ hrgt).1]
        · have hr1 : i * sodSub n < r'.val := by omega
          have hr2 : r'.val ≤ (i + 1) * sodSub n := by omega
          rw [(sodPrefixAct_snoc_mid_nonblock st ⟨j, π, z₁⟩ hr1 hr2 hcne).1,
            (sodPrefixAct_snoc_mid_nonblock st ⟨j, π, z₂⟩ hr1 hr2 hcne).1]
  cases b
  · dsimp only [sodPrefixFn]
    simp only [Bool.false_eq_true, ↓reduceIte]
    dsimp only [sodPrefixSucc]
    by_cases hmod : r.val % sodSub n = 0
    · simp only [hmod, ↓reduceIte]
      by_cases ht1 : r.val / sodSub n < i + 1
      · simp only [ht1, ↓reduceDIte]
        have hr_le : r.val ≤ i * sodSub n := by
          have hm := Nat.div_add_mod r.val (sodSub n)
          rw [hmod, add_zero] at hm
          have hdi : r.val / sodSub n ≤ i := by omega
          nlinarith
        rw [hact_le_or_gt r c (Or.inl hr_le)]
        by_cases hti : r.val / sodSub n < i <;> simp only [sodPrefixSnoc, hti, ↓reduceDIte]
      · simp only [ht1, ↓reduceDIte]
    · simp only [hmod, ↓reduceIte]
      by_cases ht1 : (r.val - 1) / sodSub n < i + 1
      · simp only [ht1, ↓reduceDIte]
        by_cases hti : (r.val - 1) / sodSub n < i <;> simp only [sodPrefixSnoc, hti, ↓reduceDIte]
      · simp only [ht1, ↓reduceDIte]
  · refine hact_le_or_gt r c ?_
    by_cases h1 : r.val ≤ i * sodSub n
    · exact Or.inl h1
    · by_cases h2 : (i + 1) * sodSub n < r.val
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr fun hc => hn ⟨rfl, by omega, by omega, hc⟩)

private def sodLitToConjPoly (n i : Nat) (st : ∀ t, t < i → SodStageChoice n)
    (j : Fin (sodSub n - 1)) (π : sodPermTuple n)
    (l : PigeonholeTreeResolution.Lit (sodVarCount n)) : RatConjPoly (sodSub n - 1) :=
  let qa := decodeSodVar n l.var
  let q := qa.1
  let a := qa.2
  if q.2.2 = true ∧ i * sodSub n < q.1.val ∧ q.1.val ≤ (i + 1) * sodSub n ∧
      q.2.1.val / sodSub n = j.val + 1 then
    let k : Fin (sodSub n) := ⟨(q.1.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
    let v : Fin (sodSub n) := ⟨q.2.1.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
    let w := (π k).symm v
    if hw : w.val < sodSub n - 1 then
      let u : Fin (sodSub n - 1) := ⟨w.val, hw⟩
      let b1 := ((sodFin1 n == a) == l.sign)
      let b0 := ((sodFin0 n == a) == l.sign)
      if b1 && b0 then [(1, ∅)]
      else if b1 then [(1, {u})]
      else if b0 then [(1, ∅), (-1, {u})]
      else []
    else
      if (sodFin1 n == a) == l.sign then [(1, ∅)] else []
  else
    let z₀ : Fin (sodSub n - 1) → Bool := fun _ => false
    if l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z₀⟩))) then [(1, ∅)] else []

private lemma sodLitToConjPoly_deg (n i : Nat) (st : ∀ t, t < i → SodStageChoice n)
    (j : Fin (sodSub n - 1)) (π : sodPermTuple n)
    (l : PigeonholeTreeResolution.Lit (sodVarCount n)) :
    ∀ t ∈ sodLitToConjPoly n i st j π l, t.2.card ≤ 1 := by
  dsimp only [sodLitToConjPoly]
  split_ifs <;> simp

private lemma eval_sod_lit_gadget {m : Nat} (u : Fin m) (z : Fin m → Bool) (b1 b0 : Bool) :
    evalRatConjPoly (if b1 && b0 then [(1, ∅)] else if b1 then [(1, {u})]
      else if b0 then [(1, ∅), (-1, {u})] else []) z =
    if (if z u then b1 else b0) then 1 else 0 := by
  cases b1 <;> cases b0 <;> cases hzu : z u <;> simp [evalRatConjPoly] <;> simp [hzu]

private lemma eval_sod_lit_lastR_gadget {m : Nat} (z : Fin m → Bool) (b1 : Bool) :
    evalRatConjPoly (if b1 then [(1, ∅)] else []) z = if b1 then 1 else 0 := by
  cases b1 <;> simp [evalRatConjPoly]

private lemma sodLitToConjPoly_eval (n i : Nat) (_hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1)) (π : sodPermTuple n)
    (l : PigeonholeTreeResolution.Lit (sodVarCount n)) (z : Fin (sodSub n - 1) → Bool) :
    evalRatConjPoly (sodLitToConjPoly n i st j π l) z =
      if l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) then 1 else 0 := by
  dsimp only [sodLitToConjPoly]
  by_cases hc : (decodeSodVar n l.var).1.2.2 = true ∧
      i * sodSub n < (decodeSodVar n l.var).1.1.val ∧
      (decodeSodVar n l.var).1.1.val ≤ (i + 1) * sodSub n ∧
      (decodeSodVar n l.var).1.2.1.val / sodSub n = j.val + 1
  · simp only [eq_true hc, ↓reduceIte]
    rcases hc with ⟨hb, hr1, hr2, hdiv⟩
    let k : Fin (sodSub n) :=
      ⟨((decodeSodVar n l.var).1.1.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
    let v : Fin (sodSub n) :=
      ⟨(decodeSodVar n l.var).1.2.1.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩
    have hq_fn : sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩) (decodeSodVar n l.var).1 =
        if sodZPlus n z ((π k).symm v) then sodFin1 n else sodFin0 n := by
      have hr0 : (decodeSodVar n l.var).1.1.val ≠ 0 :=
        Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hr1)
      have hdiv_r : ((decodeSodVar n l.var).1.1.val - 1) / sodSub n = i := by
        have hmul : (i + 1) * sodSub n = i * sodSub n + sodSub n := Nat.succ_mul i (sodSub n)
        rw [Nat.div_eq_iff (sodSub_pos n)]
        omega
      have hlt_i1 : ((decodeSodVar n l.var).1.1.val - 1) / sodSub n < i + 1 := by omega
      have hge_i : ¬ ((decodeSodVar n l.var).1.1.val - 1) / sodSub n < i := by omega
      dsimp only [sodPrefixFn]
      simp only [hb, ↓reduceIte]
      dsimp only [sodPrefixAct]
      simp only [hr0, ↓reduceIte, hlt_i1, ↓reduceDIte, sodPrefixSnoc, hge_i, hdiv]
      rfl
    have hle_eval : l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) =
        (((if sodZPlus n z ((π k).symm v) then sodFin1 n else sodFin0 n) ==
          (decodeSodVar n l.var).2) == l.sign) := by
      rw [sodLit_eval_sodAssign_eq]
      exact congrArg (fun x => ((x == (decodeSodVar n l.var).2) == l.sign)) hq_fn
    rw [hle_eval]
    by_cases hw : ((π k).symm v).val < sodSub n - 1
    · have hw' : ((π ⟨((decodeSodVar n l.var).1.1.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩).symm
          ⟨(decodeSodVar n l.var).1.2.1.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩).val <
          sodSub n - 1 := hw
      simp only [eq_true hw', ↓reduceDIte]
      let u' : Fin (sodSub n - 1) :=
        ⟨((π ⟨((decodeSodVar n l.var).1.1.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩).symm
          ⟨(decodeSodVar n l.var).1.2.1.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩).val, hw'⟩
      have hzp : sodZPlus n z ((π k).symm v) = z u' := by
        dsimp only [sodZPlus, u', k, v]; simp only [hw', ↓reduceDIte]
      rw [hzp]
      have hg := eval_sod_lit_gadget u' z
        ((sodFin1 n == (decodeSodVar n l.var).2) == l.sign)
        ((sodFin0 n == (decodeSodVar n l.var).2) == l.sign)
      have hcond : (if z u' = true then ((sodFin1 n == (decodeSodVar n l.var).2) == l.sign)
          else ((sodFin0 n == (decodeSodVar n l.var).2) == l.sign)) =
          (((if z u' = true then sodFin1 n else sodFin0 n) ==
            (decodeSodVar n l.var).2) == l.sign) := by
        cases z u' <;> rfl
      rw [hcond] at hg
      exact hg
    · have hw' : ¬ ((π ⟨((decodeSodVar n l.var).1.1.val - 1) % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩).symm
          ⟨(decodeSodVar n l.var).1.2.1.val % sodSub n, Nat.mod_lt _ (sodSub_pos n)⟩).val <
          sodSub n - 1 := hw
      simp only [eq_false hw', ↓reduceDIte]
      have hlast : (π k).symm v = sodLastR n := by
        apply Fin.ext
        have hlt := ((π k).symm v).isLt
        dsimp only [sodLastR]
        omega
      rw [hlast, sodZPlus_lastR]
      exact eval_sod_lit_lastR_gadget z
        ((sodFin1 n == (decodeSodVar n l.var).2) == l.sign)
  · simp only [eq_false hc, ↓reduceIte]
    have hindep := sodPrefixFn_indep_bits st j π (fun _ => false) z (decodeSodVar n l.var).1 hc
    have hev : l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, fun _ => false⟩))) =
        l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) := by
      rw [sodLit_eval_sodAssign_eq, sodLit_eval_sodAssign_eq, hindep]
    rw [hev]
    cases l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) <;>
      simp [evalRatConjPoly]

private def sodLitsToConjPoly (n i : Nat) (st : ∀ t, t < i → SodStageChoice n)
    (j : Fin (sodSub n - 1)) (π : sodPermTuple n) :
    List (PigeonholeTreeResolution.Lit (sodVarCount n)) → RatConjPoly (sodSub n - 1)
  | [] => [(1, ∅)]
  | l :: rest => mulRatConjPoly (sodLitToConjPoly n i st j π l) (sodLitsToConjPoly n i st j π rest)

private lemma sodLitsToConjPoly_deg (n i : Nat) (st : ∀ t, t < i → SodStageChoice n)
    (j : Fin (sodSub n - 1)) (π : sodPermTuple n) :
    ∀ L, ∀ t ∈ sodLitsToConjPoly n i st j π L, t.2.card ≤ L.length
  | [], t, ht => by simp [sodLitsToConjPoly] at ht; rcases ht with ⟨_, rfl⟩; simp
  | l :: rest, t, ht => by
    dsimp only [sodLitsToConjPoly] at ht
    have hbd := mulRatConjPoly_deg _ _ (sodLitToConjPoly_deg n i st j π l)
      (sodLitsToConjPoly_deg n i st j π rest) t ht
    simp only [List.length_cons]
    omega

private lemma sodLitsToConjPoly_eval (n i : Nat) (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1)) (π : sodPermTuple n) :
    ∀ L z, evalRatConjPoly (sodLitsToConjPoly n i st j π L) z =
      if L.all (fun l => l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))))
      then 1 else 0
  | [], z => by simp [sodLitsToConjPoly, evalRatConjPoly]
  | l :: rest, z => by
    dsimp only [sodLitsToConjPoly]
    rw [evalRatConjPoly_mul, sodLitToConjPoly_eval n i hi st j π l z,
      sodLitsToConjPoly_eval n i hi st j π rest z, List.all_cons]
    cases l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) <;>
      cases rest.all (fun l' => l'.eval (sodAssign n (sodPrefixFn n (i + 1)
        (sodPrefixSnoc st ⟨j, π, z⟩)))) <;>
      simp

private noncomputable def sodTermConjPoly (n i : Nat) (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1))
    (t : SodSignedAxTerm n) : RatConjPoly (sodSub n - 1) := by
  classical
  let ax := (sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))
  let rEnd : Fin (sodSide n - 1) := ⟨(i + 1) * sodSub n, sod_len_mul_sub_lt n (i + 1) hi⟩
  exact if h : ∃ v : Fin (sodSub n), ax = sodEdgeAx n rEnd (sodBlockCol n j v) (sodDeadCol n) then
    let v_t := Classical.choose h
    let S := (Finset.univ : Finset (sodPermTuple n)).filter fun π =>
      (π (sodLastR n)).symm v_t = sodLastR n
    S.toList.flatMap fun π =>
      scaleRatConjPoly (t.coeff : Rat)
        (sodLitsToConjPoly n i st j π (DAGResolutionWidthSize.dedupLits t.junta.lits))
  else []

private lemma sodTermConjPoly_eq_of_edge {n i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1))
    (t : SodSignedAxTerm n) (v_t : Fin (sodSub n))
    (hv : (sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n)) =
      sodEdgeAx n ⟨(i + 1) * sodSub n, sod_len_mul_sub_lt n (i + 1) hi⟩
        (sodBlockCol n j v_t) (sodDeadCol n)) :
    sodTermConjPoly n i hi st j t =
      ((Finset.univ : Finset (sodPermTuple n)).filter fun π =>
        (π (sodLastR n)).symm v_t = sodLastR n).toList.flatMap fun π =>
          scaleRatConjPoly (t.coeff : Rat)
            (sodLitsToConjPoly n i st j π (DAGResolutionWidthSize.dedupLits t.junta.lits)) := by
  classical
  dsimp only [sodTermConjPoly]
  split_ifs with h
  · have hveq : ∀ h' : ∃ v : Fin (sodSub n),
        (sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n)) =
          sodEdgeAx n ⟨(i + 1) * sodSub n, sod_len_mul_sub_lt n (i + 1) hi⟩
            (sodBlockCol n j v) (sodDeadCol n),
        Classical.choose h' = v_t := fun h' =>
      ((sodBlockCol_inj n).mp (sod_edgeAx_inj_on_triple n ((Classical.choose_spec h').symm.trans hv)).2.1).2
    simp only [hveq]
  · exact False.elim (h ⟨v_t, hv⟩)

private lemma sodTermConjPoly_eq_nil_of_not_edge {n i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1))
    (t : SodSignedAxTerm n)
    (hn : ¬ ∃ v : Fin (sodSub n),
      (sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n)) =
        sodEdgeAx n ⟨(i + 1) * sodSub n, sod_len_mul_sub_lt n (i + 1) hi⟩
          (sodBlockCol n j v) (sodDeadCol n)) :
    sodTermConjPoly n i hi st j t = [] := by
  classical
  dsimp only [sodTermConjPoly]
  split_ifs with h
  · exact False.elim (hn h)
  · rfl

private lemma sodTermConjPoly_deg {n d i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1))
    (t : SodSignedAxTerm n) (hdeg : t.junta.deg ≤ 3 * d + 2) :
    ∀ p ∈ sodTermConjPoly n i hi st j t, p.2.card ≤ 3 * d + 2 := by
  classical
  dsimp only [sodTermConjPoly]
  split_ifs with h
  · intro p hp
    obtain ⟨π, _, hp'⟩ := List.mem_flatMap.mp hp
    exact le_trans (scaleRatConjPoly_deg _ _ (sodLitsToConjPoly_deg n i st j π _) p hp')
      (show (DAGResolutionWidthSize.dedupLits t.junta.lits).length ≤ 3 * d + 2 from hdeg)
  · intro _ h; cases h

private lemma intCast_list_sum_rat {α : Type*} (xs : List α) (f : α → Int) :
    ((xs.map f).sum : Rat) = (xs.map fun x => Int.cast (R := Rat) (f x)).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]

private lemma sod_kept_rat_sum_eq {n : Nat} (kept : List (SodKeptLeaf n)) (f : sodQ n → sodAns n) :
    (kept.map fun kl =>
      Int.cast (R := Rat) (if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0)).sum =
      ((kept.map fun kl => if ∀ p ∈ kl.path, f p.1 = p.2 then kl.coeff else (0 : Nat)).sum : Rat) := by
  induction kept with
  | nil => simp
  | cons kl rest ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.cast_add, ih]
    refine congrArg (fun x : Rat => x + _) ?_
    by_cases hf : ∀ p ∈ kl.path, f p.1 = p.2
    · simp only [eq_true hf, ↓reduceIte, Int.cast_natCast]
    · simp only [eq_false hf, ↓reduceIte, Int.cast_zero, Nat.cast_zero]

private lemma finset_toList_map_sum {α : Type*} (S : Finset α) (f : α → Rat) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [Finset.sum_eq_multiset_sum]
  change ((S.1.toList : Multiset α).map f).sum = (S.1.map f).sum
  rw [Multiset.coe_toList]

private lemma sod_slice_swap_eq {n i : Nat} (hi : i < sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1))
    (t : SodSignedAxTerm n) (v_t gap : Fin (sodSub n)) (z : Fin (sodSub n - 1) → Bool)
    (u : Fin (sodSub n - 1)) (hu : z u = true)
    (hgap : ∀ l ∈ DAGResolutionWidthSize.dedupLits t.junta.lits,
      ¬ ((decodeSodVar n l.var).1.2.2 = false ∧
        (decodeSodVar n l.var).1.1.val = i * sodSub n + gap.val)) :
    (∑ π : sodPermTuple n,
      if (π (sodLastR n)).symm v_t = sodUFin n u then
        (t.coeff : Rat) * (t.junta.toMLPoly.eval
          (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)
      else 0) =
    (∑ π : sodPermTuple n,
      if (π (sodLastR n)).symm v_t = sodLastR n then
        (t.coeff : Rat) * (t.junta.toMLPoly.eval
          (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)
      else 0) := by
  refine (Fintype.sum_equiv (sodSwapTailEquiv n gap u)
    (fun π => if (π (sodLastR n)).symm v_t = sodLastR n then
      (t.coeff : Rat) * (t.junta.toMLPoly.eval
        (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)
      else 0)
    (fun π => if (π (sodLastR n)).symm v_t = sodUFin n u then
      (t.coeff : Rat) * (t.junta.toMLPoly.eval
        (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)
      else 0)
    fun π => ?_).symm
  dsimp only [sodSwapTailEquiv, Equiv.coe_fn_mk]
  have hswap_iff : Equiv.swap (sodUFin n u) (sodLastR n) ((π (sodLastR n)).symm v_t) = sodUFin n u ↔
      (π (sodLastR n)).symm v_t = sodLastR n := by
    constructor
    · intro he
      have he' := congrArg (Equiv.swap (sodUFin n u) (sodLastR n)) he
      rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at he'
      exact he'
    · intro he; rw [he, Equiv.swap_apply_right]
  have hcond1 : (π (sodLastR n)).symm v_t = sodLastR n ↔
      (sodSwapTail n π gap u (sodLastR n)).symm v_t = sodUFin n u := by
    rw [sodSwapTail_lastR_symm]
    exact hswap_iff.symm
  by_cases hp : (π (sodLastR n)).symm v_t = sodLastR n
  · have hp' : (sodSwapTail n π gap u (sodLastR n)).symm v_t = sodUFin n u := hcond1.mp hp
    simp only [eq_true hp, eq_true hp', ↓reduceIte]
    rw [sod_junta_swapTail_eq hi st j π gap u z hu t.junta hgap]
  · have hp' : ¬ (sodSwapTail n π gap u (sodLastR n)).symm v_t = sodUFin n u :=
      fun h => hp (hcond1.mpr h)
    simp only [eq_false hp, eq_false hp', ↓reduceIte]

private lemma sodTermConjPoly_sum_eq {n d i : Nat} (hi : i < sodSub n - 1)
    (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1))
    (t : SodSignedAxTerm n) (hdeg : t.junta.deg ≤ 3 * d + 2)
    (z : Fin (sodSub n - 1) → Bool) :
    (∑ π : sodPermTuple n,
      - ((t.coeff : Rat) *
        (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
        (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
          (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat))) =
      (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
        evalRatConjPoly (sodTermConjPoly n i hi st j t) z := by
  classical
  have hax_mem : (sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n)) ∈ sodSAAxioms n := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.axIdx_lt]
    exact List.getElem_mem t.axIdx_lt
  let ax := (sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))
  let rEnd : Fin (sodSide n - 1) := ⟨(i + 1) * sodSub n, sod_len_mul_sub_lt n (i + 1) hi⟩
  have hlen1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hlen2 : i + 1 ≤ sodSub n - 1 := hi
  have hlast_eq : ∀ π : sodPermTuple n, sodPrefixSnoc st ⟨j, π, z⟩ (i + 1 - 1) (by omega) = ⟨j, π, z⟩ :=
    fun π => by dsimp only [sodPrefixSnoc]; simp
  by_cases hex : ∃ v : Fin (sodSub n), ax = sodEdgeAx n rEnd (sodBlockCol n j v) (sodDeadCol n)
  · let v_t := Classical.choose hex
    have hv_t : ax = sodEdgeAx n rEnd (sodBlockCol n j v_t) (sodDeadCol n) := Classical.choose_spec hex
    have hdeg_sub : t.junta.deg < sodSub n := by
      have hsq : 3 * d + 2 ≤ (3 * d + 2) ^ 2 := Nat.le_self_pow (Nat.succ_ne_zero 1) _
      omega
    obtain ⟨gap, hgap⟩ := sod_exists_gap_junta n i t.junta hdeg_sub
    let evalJ (π : sodPermTuple n) : Rat :=
      (t.coeff : Rat) * (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1)
        (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)
    have hterm_eq : ∀ π : sodPermTuple n,
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (ax.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)) =
        if sodZPlus n z ((π (sodLastR n)).symm v_t) = true then evalJ π else 0 := by
      intro π
      have hsaa := sodSAAxiom_eval_sodPrefixFn hlen1 hlen2 (sodPrefixSnoc st ⟨j, π, z⟩) hax_mem
      dsimp only at hsaa
      rw [hlast_eq π] at hsaa
      rcases hsaa with ⟨v', hv', hev'⟩ | ⟨hne, _⟩
      · have hv_eq : v' = v_t := by
          have hinj := (sod_edgeAx_inj_on_triple n (hv'.symm.trans hv_t)).2.1
          exact ((sodBlockCol_inj n).mp hinj).2
        rw [hv_eq] at hev'
        rw [hev']
        cases sodZPlus n z ((π (sodLastR n)).symm v_t) <;> simp [evalJ]
      · exact False.elim (hne v_t hv_t)
    have hsum_lhs : (∑ π : sodPermTuple n,
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (ax.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat))) =
        ∑ w : Fin (sodSub n), if sodZPlus n z w = true then
          ∑ π : sodPermTuple n, if (π (sodLastR n)).symm v_t = w then evalJ π else 0
        else 0 := by
      simp_rw [hterm_eq]
      have hrhs_pull : (∑ w : Fin (sodSub n), if sodZPlus n z w = true then
            ∑ π : sodPermTuple n, if (π (sodLastR n)).symm v_t = w then evalJ π else 0
          else 0) =
          ∑ w : Fin (sodSub n), ∑ π : sodPermTuple n,
            if sodZPlus n z w = true then
              (if (π (sodLastR n)).symm v_t = w then evalJ π else 0)
            else 0 := by
        refine Finset.sum_congr rfl fun w _ => ?_
        by_cases hz : sodZPlus n z w = true
        · simp only [hz, ↓reduceIte]
        · simp only [eq_false hz, ↓reduceIte, Finset.sum_const_zero]
      rw [hrhs_pull, Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have hsingle : (∑ w : Fin (sodSub n), if (π (sodLastR n)).symm v_t = w then
          (if sodZPlus n z w = true then evalJ π else 0) else 0) =
          if sodZPlus n z ((π (sodLastR n)).symm v_t) = true then evalJ π else 0 := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← hsingle]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : (π (sodLastR n)).symm v_t = w <;> by_cases hz : sodZPlus n z w = true
      · simp only [eq_true hw, eq_true hz, ↓reduceIte]
      · simp only [eq_true hw, eq_false hz, ↓reduceIte]
      · simp only [eq_false hw, eq_true hz, ↓reduceIte]
      · simp only [eq_false hw, eq_false hz, ↓reduceIte]
    let slice (w : Fin (sodSub n)) : Rat :=
      ∑ π : sodPermTuple n, if (π (sodLastR n)).symm v_t = w then evalJ π else 0
    have hsplit_w : (∑ w : Fin (sodSub n), if sodZPlus n z w = true then slice w else 0) =
        slice (sodLastR n) + ∑ u : Fin (sodSub n - 1), if z u = true then slice (sodUFin n u) else 0 := by
      rw [← Finset.add_sum_erase Finset.univ (fun w => if sodZPlus n z w = true then slice w else 0)
        (Finset.mem_univ (sodLastR n))]
      rw [sodZPlus_lastR]
      simp only [↓reduceIte]
      refine congrArg (fun x : Rat => slice (sodLastR n) + x) ?_
      refine (Finset.sum_bij (fun (u : Fin (sodSub n - 1)) _ => sodUFin n u) ?_ ?_ ?_ ?_).symm
      · intro u _; exact Finset.mem_erase.mpr ⟨sodUFin_ne_lastR n u, Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ h; exact sodUFin_inj n h
      · intro w hw
        have hne : w ≠ sodLastR n := (Finset.mem_erase.mp hw).1
        have hwlt : w.val < sodSub n - 1 := by
          have hlt := w.isLt
          have hne_val : w.val ≠ sodSub n - 1 := fun h => hne (Fin.ext h)
          omega
        exact ⟨⟨w.val, hwlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro u _; rw [sodZPlus_uFin]
    have hsum_z : (∑ u : Fin (sodSub n - 1), if z u = true then slice (sodUFin n u) else 0) =
        ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat) * slice (sodLastR n) := by
      have hcon : (∑ u : Fin (sodSub n - 1), if z u = true then slice (sodUFin n u) else 0) =
          ∑ u : Fin (sodSub n - 1), if z u = true then slice (sodLastR n) else 0 :=
        Finset.sum_congr rfl fun u _ => by
          by_cases hu : z u = true
          · simp only [hu, ↓reduceIte]
            exact sod_slice_swap_eq hi st j t v_t gap z u hu hgap
          · simp only [eq_false hu, ↓reduceIte]
      rw [hcon, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have heval_Q : evalRatConjPoly (sodTermConjPoly n i hi st j t) z = slice (sodLastR n) := by
      rw [sodTermConjPoly_eq_of_edge hi st j t v_t hv_t,
        evalRatConjPoly_flatMap, finset_toList_map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun π _ => ?_
      split_ifs with hp
      · rw [evalRatConjPoly_scale, sodLitsToConjPoly_eval n i hi st j π]
        have hj_eval : (if (DAGResolutionWidthSize.dedupLits t.junta.lits).all (fun l =>
            l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)))) then (1 : Rat) else 0) =
            (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1)
              (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) := by
          rw [dedupLits_all_eval, JuntaTerm.toMLPoly_eval]
          have hbool : (t.junta.lits.all fun l =>
              l.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)))) =
              t.junta.evalBool (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) := rfl
          rw [hbool]
          cases t.junta.evalBool (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) <;> simp
        rw [hj_eval]
      · rfl
    rw [hsum_lhs, hsplit_w, hsum_z, heval_Q]
    ring
  · have hterm_zero : ∀ π : sodPermTuple n,
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)) = 0 := by
      intro π
      have hsaa := sodSAAxiom_eval_sodPrefixFn hlen1 hlen2 (sodPrefixSnoc st ⟨j, π, z⟩) hax_mem
      dsimp only at hsaa
      rw [hlast_eq π] at hsaa
      rcases hsaa with ⟨v', hv', _⟩ | ⟨_, hev0⟩
      · exact False.elim (hex ⟨v', hv'⟩)
      · change - ((t.coeff : Rat) * _ * (ax.eval _ : Rat)) = 0
        rw [hev0]; simp
    have hQ_zero : sodTermConjPoly n i hi st j t = [] :=
      sodTermConjPoly_eq_nil_of_not_edge hi st j t hex
    rw [Finset.sum_eq_zero (fun π _ => hterm_zero π), hQ_zero]
    simp [evalRatConjPoly]

private def sodKeptFunSum {n : Nat} (kept : List (SodKeptLeaf n)) (f : sodQ n → sodAns n) : Nat :=
  (kept.map fun kl => if ∀ p ∈ kl.path, f p.1 = p.2 then kl.coeff else 0).sum

private lemma sod_stage_P_eval {n d i : Nat} (hi : i < sodSub n - 1)
    (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1)
    (πProof : SAPolyProof (sodSAAxioms n)) (kept : List (SodKeptLeaf n))
    (axTerms : List (SodSignedAxTerm n))
    (hax_deg : ∀ t ∈ axTerms, t.junta.deg ≤ 3 * d + 2)
    (h_id : ∀ f : sodQ n → sodAns n,
      (πProof.denom : Int) +
        (kept.map fun kl => if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
        (axTerms.map fun t => t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
          ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval (sodAssign n f)).sum = 0)
    (st : ∀ t, t < i → SodStageChoice n) (j : Fin (sodSub n - 1)) :
    let M : Rat := (Fintype.card (sodPermTuple n) : Rat)
    let Qsum : RatConjPoly (sodSub n - 1) := axTerms.flatMap (sodTermConjPoly n i hi st j)
    let P : RatConjPoly (sodSub n - 1) := scaleRatConjPoly (1 / M) Qsum
    ∀ z : Fin (sodSub n - 1) → Bool,
      (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
        evalRatConjPoly P z =
      (1 / M) * ∑ π : sodPermTuple n,
        ((πProof.denom : Rat) + (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)) : Rat)) := by
  classical
  intro M Qsum P z
  have hJ_int_cast : ∀ f : sodQ n → sodAns n,
      (kept.map fun kl =>
        Int.cast (R := Rat) (if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0)).sum =
      (sodKeptFunSum kept f : Rat) :=
    sod_kept_rat_sum_eq kept
  dsimp only [P, Qsum]
  rw [evalRatConjPoly_scale, evalRatConjPoly_flatMap]
  have hlhs : (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
      ((1 / M) * (axTerms.map fun t => evalRatConjPoly (sodTermConjPoly n i hi st j t) z).sum) =
      (1 / M) * (axTerms.map fun t =>
        (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
          evalRatConjPoly (sodTermConjPoly n i hi st j t) z).sum := by
    have hmap_mul : ∀ xs : List (SodSignedAxTerm n),
        (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
          (xs.map fun t => evalRatConjPoly (sodTermConjPoly n i hi st j t) z).sum =
        (xs.map fun t =>
          (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
            evalRatConjPoly (sodTermConjPoly n i hi st j t) z).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons t rest ihr => simp only [List.map_cons, List.sum_cons, mul_add, ihr]
    rw [mul_left_comm, hmap_mul]
  rw [hlhs]
  refine congrArg (fun x : Rat => (1 / M) * x) ?_
  have hterm_map : (axTerms.map fun t =>
      (1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat)) *
        evalRatConjPoly (sodTermConjPoly n i hi st j t) z).sum =
      (axTerms.map fun t => ∑ π : sodPermTuple n,
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat))).sum :=
    congrArg List.sum (List.map_congr_left fun t ht =>
      (sodTermConjPoly_sum_eq hi hd_side st j t (hax_deg t ht) z).symm)
  rw [hterm_map]
  have hswap : ∀ xs : List (SodSignedAxTerm n),
      (xs.map fun t => ∑ π : sodPermTuple n,
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat))).sum =
      ∑ π : sodPermTuple n, (xs.map fun t =>
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat))).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons t rest ihr =>
      simp only [List.map_cons, List.sum_cons, ihr, Finset.sum_add_distrib]
  rw [hswap]
  refine Finset.sum_congr rfl fun π _ => ?_
  have hid := congrArg (fun x : Int => (x : Rat)) (h_id (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)))
  rw [Int.cast_zero, Int.cast_add, Int.cast_add, Int.cast_natCast,
    intCast_list_sum_rat, intCast_list_sum_rat] at hid
  rw [hJ_int_cast] at hid
  have hax_cast : (axTerms.map fun t =>
      Int.cast (R := Rat)
        (t.coeff * t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) *
          ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))))).sum =
      (axTerms.map fun t =>
        (t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)).sum := by
    exact congrArg List.sum (List.map_congr_left fun t _ => by simp only [Int.cast_mul])
  rw [hax_cast] at hid
  have hneg_map : ∀ xs : List (SodSignedAxTerm n),
      (xs.map fun t =>
        - ((t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat))).sum =
      - (xs.map fun t =>
        (t.coeff : Rat) *
          (t.junta.toMLPoly.eval (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat) *
          (((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval
            (sodAssign n (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩))) : Rat)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons t rest ihr => simp only [List.map_cons, List.sum_cons, ihr]; ring
  rw [hneg_map]
  linarith

private lemma sod_stage_step {n d i : Nat} (hi : i < sodSub n - 1)
    (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1)
    (πProof : SAPolyProof (sodSAAxioms n)) (kept : List (SodKeptLeaf n))
    (axTerms : List (SodSignedAxTerm n))
    (hkept_len : ∀ kl ∈ kept, kl.path.length ≤ 3 * d)
    (hax_deg : ∀ t ∈ axTerms, t.junta.deg ≤ 3 * d + 2)
    (h_id : ∀ f : sodQ n → sodAns n,
      (πProof.denom : Int) +
        (kept.map fun kl => if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
        (axTerms.map fun t => t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
          ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval (sodAssign n f)).sum = 0)
    (st : ∀ t, t < i → SodStageChoice n) :
    ∃ ch : SodStageChoice n,
      (8 / 5 : Rat) * ((πProof.denom : Rat) + (sodKeptFunSum kept (sodPrefixFn n i st) : Rat)) ≤
        (πProof.denom : Rat) + (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ch)) : Rat) := by
  obtain ⟨j, hj⟩ := sod_exists_cleanup_block hd_side kept hkept_len st
  let keepNat : Nat := (kept.map fun kl =>
    if decide (∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2) &&
        !(kl.path.any fun p => decide (i * sodSub n < p.1.1.val ∧
          p.1.2.1.val / sodSub n = j.val + 1)) then kl.coeff else 0).sum
  have hkeep_bd : ∀ ch : SodStageChoice n, ch.block = j →
      keepNat ≤ sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ch)) := by
    intro ch hcb
    dsimp only [keepNat, sodKeptFunSum]
    refine List.sum_le_sum fun kl _ => ?_
    cases hk : decide (∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2) &&
        !(kl.path.any fun p => decide (i * sodSub n < p.1.1.val ∧
          p.1.2.1.val / sodSub n = j.val + 1))
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_le]
    · simp only [↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        List.any_eq_false, decide_eq_true_eq, not_and] at hk
      have hpres := sod_kept_preserves_nonblock hi st ch kl hk.1 (fun p hp hr => by
        rw [hcb]; exact hk.2 p hp hr)
      simp only [eq_true hpres, ↓reduceIte, le_refl]
  have hJ_decide : sodKeptFunSum kept (sodPrefixFn n i st) =
      (kept.map fun kl =>
        if decide (∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2) then kl.coeff else 0).sum := by
    dsimp only [sodKeptFunSum]
    exact congrArg List.sum (List.map_congr_left fun kl _ => by
      by_cases hp : ∀ p ∈ kl.path, sodPrefixFn n i st p.1 = p.2
      · have hd := decide_eq_true hp
        rw [hd]
        simp only [eq_true hp, ↓reduceIte]
      · have hd := decide_eq_false hp
        rw [hd]
        simp only [eq_false hp, Bool.false_eq_true, ↓reduceIte])
  have hj_nat : 199 * (sodKeptFunSum kept (sodPrefixFn n i st)) ≤ 200 * keepNat := by
    dsimp only at hj
    rw [← hJ_decide] at hj
    exact hj
  classical
  let M : Rat := (Fintype.card (sodPermTuple n) : Rat)
  have hM_pos : (0 : Rat) < M := by
    have : Nonempty (sodPermTuple n) := ⟨fun _ => Equiv.refl _⟩
    dsimp only [M]
    exact_mod_cast Fintype.card_pos (α := sodPermTuple n)
  let Qsum : RatConjPoly (sodSub n - 1) := axTerms.flatMap (sodTermConjPoly n i hi st j)
  let P : RatConjPoly (sodSub n - 1) := scaleRatConjPoly (1 / M) Qsum
  have hdegP : ∀ t ∈ P, t.2.card ≤ 3 * d + 2 := by
    refine scaleRatConjPoly_deg _ _ fun t ht => ?_
    obtain ⟨ax, hax, hmem⟩ := List.mem_flatMap.mp ht
    exact sodTermConjPoly_deg hi st j ax (hax_deg ax hax) t hmem
  have hP_eval := sod_stage_P_eval hi hd_side πProof kept axTerms hax_deg h_id st j
  let R_eff : Rat := (199 / 200 : Rat) *
    ((πProof.denom : Rat) + (sodKeptFunSum kept (sodPrefixFn n i st) : Rat))
  have hkeep_eff : ∀ π : sodPermTuple n, ∀ z : Fin (sodSub n - 1) → Bool,
      R_eff ≤ (πProof.denom : Rat) +
        (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)) : Rat) := by
    intro π z
    have h1 := hkeep_bd ⟨j, π, z⟩ rfl
    have hq1 : R_eff ≤ (πProof.denom : Rat) + (keepNat : Rat) := by
      dsimp only [R_eff]
      have hj_rat : (199 : Rat) * (sodKeptFunSum kept (sodPrefixFn n i st) : Rat) ≤
          (200 : Rat) * (keepNat : Rat) := by
        exact_mod_cast hj_nat
      have hden_nonneg : (0 : Rat) ≤ (πProof.denom : Rat) := by exact_mod_cast Nat.zero_le _
      linarith
    have hq2 : (keepNat : Rat) ≤
        (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)) : Rat) := by
      exact_mod_cast h1
    linarith
  have hR0 : R_eff ≤ evalRatConjPoly P (fun _ => false) := by
    have hp0 := hP_eval (fun _ => false)
    have hfilt : (Finset.univ.filter fun _ : Fin (sodSub n - 1) => (false : Bool) = true) = ∅ := by
      ext u; simp
    rw [hfilt, Finset.card_empty, Nat.cast_zero, add_zero, one_mul] at hp0
    rw [hp0]
    have hsum_ge : M * R_eff ≤ ∑ π : sodPermTuple n,
        ((πProof.denom : Rat) +
          (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, fun _ => false⟩)) : Rat)) := by
      have hconst : M * R_eff = ∑ _π : sodPermTuple n, R_eff := by
        dsimp only [M]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_le_sum fun π _ => hkeep_eff π (fun _ => false)
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (div_nonneg zero_le_one (le_of_lt hM_pos))
    have hcancel : (1 / M) * (M * R_eff) = R_eff := by
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hM_pos), one_mul]
    linarith
  have hnonneg : ∀ z : Fin (sodSub n - 1) → Bool, (∃ u, z u = true) → 0 ≤ evalRatConjPoly P z := by
    intro z _
    have hpz := hP_eval z
    have hden_pos : (0 : Rat) <
        1 + ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat) := by
      have hnn : (0 : Rat) ≤
          ((Finset.univ.filter fun u : Fin (sodSub n - 1) => z u = true).card : Rat) :=
        Nat.cast_nonneg _
      linarith
    have hsum_nn : 0 ≤ (1 / M) * ∑ π : sodPermTuple n,
        ((πProof.denom : Rat) +
          (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)) : Rat)) := by
      refine mul_nonneg (div_nonneg zero_le_one (le_of_lt hM_pos)) (Finset.sum_nonneg fun π _ => ?_)
      have : (0 : Rat) ≤ (πProof.denom : Rat) := Nat.cast_nonneg _
      have : (0 : Rat) ≤
          (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, π, z⟩)) : Rat) :=
        Nat.cast_nonneg _
      linarith
    exact nonneg_of_mul_nonneg_right (hpz.symm ▸ hsum_nn) hden_pos
  let candZ : Finset (Fin (sodSub n - 1) → Bool) :=
    Finset.univ.filter fun z => decide (∃ u, z u = true)
  let candPair : Finset (sodPermTuple n × (Fin (sodSub n - 1) → Bool)) := Finset.univ ×ˢ candZ
  have hcand_ne : candPair.Nonempty := by
    have hz1 : (fun _ : Fin (sodSub n - 1) => true) ∈ candZ := by
      simp [candZ]
      exact ⟨0, by omega⟩
    exact ⟨(fun _ => Equiv.refl _, fun _ => true), Finset.mem_product.mpr ⟨Finset.mem_univ _, hz1⟩⟩
  let obj (pz : sodPermTuple n × (Fin (sodSub n - 1) → Bool)) : Rat :=
    (πProof.denom : Rat) + (sodKeptFunSum kept (sodPrefixFn n (i + 1) (sodPrefixSnoc st ⟨j, pz.1, pz.2⟩)) : Rat)
  obtain ⟨⟨π_max, z_max⟩, hmax_mem, hmax⟩ := Finset.exists_max_image candPair obj hcand_ne
  let M_max : Rat := obj (π_max, z_max)
  have hU : ∀ z : Fin (sodSub n - 1) → Bool, (∃ u, z u = true) → evalRatConjPoly P z ≤ M_max / 2 := by
    intro z ⟨u, hu⟩
    have hpz := hP_eval z
    have hcard_ge1 : 1 ≤ (Finset.univ.filter fun u' : Fin (sodSub n - 1) => z u' = true).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hden_ge2 : (2 : Rat) ≤
        1 + ((Finset.univ.filter fun u' : Fin (sodSub n - 1) => z u' = true).card : Rat) := by
      have h1 : (1 : Rat) ≤
          ((Finset.univ.filter fun u' : Fin (sodSub n - 1) => z u' = true).card : Rat) := by
        exact_mod_cast hcard_ge1
      linarith
    have hz_in : z ∈ candZ := Finset.mem_filter.mpr ⟨Finset.mem_univ z, decide_eq_true ⟨u, hu⟩⟩
    have hsum_le : ∑ π : sodPermTuple n, obj (π, z) ≤ M * M_max := by
      have hconst : M * M_max = ∑ _π : sodPermTuple n, M_max := by
        dsimp only [M]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [hconst]
      exact Finset.sum_le_sum fun π _ =>
        hmax (π, z) (Finset.mem_product.mpr ⟨Finset.mem_univ π, hz_in⟩)
    have havg_le : (1 / M) * ∑ π : sodPermTuple n, obj (π, z) ≤ M_max := by
      have hmul := mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one (le_of_lt hM_pos))
      have hcancel : (1 / M) * (M * M_max) = M_max := by
        rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hM_pos), one_mul]
      linarith
    have hev_nn : 0 ≤ evalRatConjPoly P z := hnonneg z ⟨u, hu⟩
    have hmul2 : 2 * evalRatConjPoly P z ≤ M_max := by
      have h2 := mul_le_mul_of_nonneg_right hden_ge2 hev_nn
      dsimp only [obj] at havg_le
      linarith
    linarith
  have hlag := poly_lagrange_or_bound hd_side P hdegP R_eff (M_max / 2) hR0 hnonneg hU
  refine ⟨⟨j, π_max, z_max⟩, ?_⟩
  dsimp only [M_max, obj] at hlag
  dsimp only [R_eff] at hlag
  linarith

private def sodKeptEvalSum {n len : Nat} (st : ∀ t, t < len → SodStageChoice n)
    (kept : List (SodKeptLeaf n)) : Nat :=
  sodKeptFunSum kept (sodPrefixFn n len st)

private lemma sod_stage_iter {n d : Nat} (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1)
    (πProof : SAPolyProof (sodSAAxioms n)) (kept : List (SodKeptLeaf n))
    (axTerms : List (SodSignedAxTerm n))
    (hkept_len : ∀ kl ∈ kept, kl.path.length ≤ 3 * d)
    (hax_deg : ∀ t ∈ axTerms, t.junta.deg ≤ 3 * d + 2)
    (h_id : ∀ f : sodQ n → sodAns n,
      (πProof.denom : Int) +
        (kept.map fun kl => if ∀ p ∈ kl.path, f p.1 = p.2 then (kl.coeff : Int) else 0).sum +
        (axTerms.map fun t => t.coeff * t.junta.toMLPoly.eval (sodAssign n f) *
          ((sodSAAxioms n).getD t.axIdx (MLPoly.zero (sodVarCount n))).eval (sodAssign n f)).sum = 0) :
    ∀ (len : Nat), len ≤ sodSub n - 1 →
      ∃ st : ∀ t, t < len → SodStageChoice n,
        ((8 / 5 : Rat) ^ len) * (πProof.denom : Rat) ≤
          (πProof.denom : Rat) + (sodKeptEvalSum st kept : Rat)
  | 0, _ => by
    refine ⟨fun t ht => False.elim (Nat.not_lt_zero t ht), ?_⟩
    simp only [pow_zero, one_mul]
    exact le_add_of_nonneg_right (Nat.cast_nonneg (sodKeptEvalSum _ kept))
  | len + 1, hle => by
    obtain ⟨st, hst⟩ := sod_stage_iter hd_side πProof kept axTerms hkept_len hax_deg h_id
      len (Nat.le_of_succ_le hle)
    obtain ⟨ch, hstep⟩ := sod_stage_step (by omega) hd_side πProof kept axTerms
      hkept_len hax_deg h_id st
    change (8 / 5 : Rat) * ((πProof.denom : Rat) + (sodKeptEvalSum st kept : Rat)) ≤
        (πProof.denom : Rat) + (sodKeptEvalSum (sodPrefixSnoc st ch) kept : Rat) at hstep
    refine ⟨sodPrefixSnoc st ch, ?_⟩
    rw [pow_succ']
    have hmul : (8 / 5 : Rat) * ((8 / 5 : Rat) ^ len * (πProof.denom : Rat)) ≤
        (8 / 5 : Rat) * ((πProof.denom : Rat) + (sodKeptEvalSum st kept : Rat)) :=
      mul_le_mul_of_nonneg_left hst (by norm_num)
    linarith

/-- Exponential Unary Sherali–Adams lower bound for `sodSAAxioms n`: any `SAPolyProof` of
degree `≤ d` with `1 + 32 * (3 * d + 2)^2 ≤ sodSub n - 1` requires
`((8 / 5 : Rat) ^ (sodSub n - 1) - 1) * (π.denom : Rat) ≤
(π.juntaTerms.map SAJuntaTerm.coeff).sum * (sodSide n) ^ (3 * d)`. -/
theorem sod_saPoly_degree_lower_bound (n d : Nat) (π : SAPolyProof (sodSAAxioms n))
    (hdeg : π.degree ≤ d) (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1) :
    ((8 / 5 : Rat) ^ (sodSub n - 1) - 1) * (π.denom : Rat) ≤
      ((π.juntaTerms.map SAJuntaTerm.coeff).sum : Rat) * ((sodSide n : Rat) ^ (3 * d)) := by
  obtain ⟨kept, axTerms, hkept_len, hax_deg, hkept_sum, h_id⟩ := sodPreprocessSAProof n d π hdeg
  obtain ⟨st, hiter⟩ := sod_stage_iter hd_side π kept axTerms hkept_len hax_deg h_id
    (sodSub n - 1) (le_refl _)
  have hle_kept : sodKeptEvalSum st kept ≤ (kept.map SodKeptLeaf.coeff).sum := by
    dsimp only [sodKeptEvalSum]
    refine List.sum_le_sum fun kl _ => ?_
    split_ifs <;> omega
  have hkept_rat : ((kept.map SodKeptLeaf.coeff).sum : Rat) ≤
      ((π.juntaTerms.map SAJuntaTerm.coeff).sum : Rat) * ((sodSide n : Rat) ^ (3 * d)) := by
    exact_mod_cast hkept_sum
  have hle_rat : (sodKeptEvalSum st kept : Rat) ≤ ((kept.map SodKeptLeaf.coeff).sum : Rat) :=
    Nat.cast_le.mpr hle_kept
  linarith

/-- Normalized Corollary of `sod_saPoly_degree_lower_bound` using `1 ≤ π.denom`. -/
theorem sod_saPoly_degree_lower_bound_one (n d : Nat) (π : SAPolyProof (sodSAAxioms n))
    (hdeg : π.degree ≤ d) (hd_side : 1 + 32 * (3 * d + 2) ^ 2 ≤ sodSub n - 1) :
    (8 / 5 : Rat) ^ (sodSub n - 1) ≤
      1 + ((π.juntaTerms.map SAJuntaTerm.coeff).sum : Rat) * ((sodSide n : Rat) ^ (3 * d)) := by
  have hlb := sod_saPoly_degree_lower_bound n d π hdeg hd_side
  have hpow : (1 : Rat) ≤ (8 / 5 : Rat) ^ (sodSub n - 1) :=
    one_le_pow₀ (by norm_num : (1 : Rat) ≤ 8 / 5)
  have hden : (1 : Rat) ≤ (π.denom : Rat) := by exact_mod_cast π.denom_pos
  have hmul : ((8 / 5 : Rat) ^ (sodSub n - 1) - 1) * 1 ≤
      ((8 / 5 : Rat) ^ (sodSub n - 1) - 1) * (π.denom : Rat) :=
    mul_le_mul_of_nonneg_left hden (by linarith)
  linarith

end PNP.BCEIPTFNP

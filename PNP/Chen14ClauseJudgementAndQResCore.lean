/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Chen14QCSPJudgementProofCore
import PNP.FregeTreeAndDepthCore

set_option autoImplicit false

/-!
# Clause Judgement Proof System and Q-Resolution Simulation (Chen 2014, §4 & Appendix A)

Formalizes the propositional clause judgement proof system (`Definition 4.1`), two-valued QCSP
translations (`Definition 4.2`), quantifier-free `BForm` embedding, quantitative equivalence with
constraint judgement proofs (`Theorem A.1`, repaired `Theorem A.2` with tight `s * 3^w` bound and
unrestricted `∀`-removal propagation, and `Theorem 4.3`), and simulation plus first-order
soundness of Q-resolution (`Theorem 4.4`).
-/

namespace PNP.Chen14ClauseJudgementAndQResCore

open PNP.Chen14QCSPJudgementProofCore
open PNP.FregeTreeAndDepth

/-! ## Section 1: Clauses, Literal Satisfaction, `BForm` Bridge, and Resolution -/

/-- Any strictly `StrictOrd.lt`-sorted list has no duplicate elements. -/
theorem pairwise_lt_nodup {α : Type} [StrictOrd α] {l : List α}
    (h : l.Pairwise StrictOrd.lt) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.pairwise_cons] at h
    rw [List.nodup_cons]
    exact ⟨fun ha => StrictOrd.irrefl a (h.1 a ha), ih h.2⟩

/-- A canonical non-tautological propositional clause mapping variables to literal polarities
(`true` for positive literal `v`, `false` for negative literal `¬v`). -/
abbrev Clause := SortedMap Bool

namespace Clause

/-- Empty clause `□` containing no literals. -/
def empty : Clause := SortedMap.empty

/-- Variables appearing in a clause (`vars(α)`). -/
def vars (c : Clause) : VarSet := c.dom

/-- Width `|vars(α)|` of a clause. -/
def width (c : Clause) : Nat := c.dom.card

/-- Evaluates whether a Boolean assignment `ρ` satisfies clause `c`. -/
def satFn (c : Clause) (ρ : Nat → Bool) : Bool :=
  c.dom.elems.any fun v => c.lookup? v == some (ρ v)

/-- Characterization of `Clause.satFn c ρ = true`. -/
theorem satFn_eq_true_iff (c : Clause) (ρ : Nat → Bool) :
    c.satFn ρ = true ↔ ∃ v b, c.lookup? v = some b ∧ ρ v = b := by
  unfold satFn
  rw [List.any_eq_true]
  constructor
  · rintro ⟨v, _, hbeq⟩
    exact ⟨v, ρ v, beq_iff_eq.mp hbeq, rfl⟩
  · rintro ⟨v, b, hlu, hrv⟩
    have hv : v ∈ c.dom := (SortedMap.isSome_lookup_iff_mem_dom c v).mp (by simp [hlu])
    exact ⟨v, hv, beq_iff_eq.mpr (by simpa [hrv] using hlu)⟩

/-- Characterization of `Clause.satFn c ρ = false` (falsification). -/
theorem satFn_eq_false_iff (c : Clause) (ρ : Nat → Bool) :
    c.satFn ρ = false ↔ ∀ v b, c.lookup? v = some b → ρ v = !b := by
  constructor
  · intro hf v b hlu
    have hnot : ¬ (c.satFn ρ = true) := fun h => by rw [hf] at h; exact Bool.false_ne_true h
    have hne : ρ v ≠ b := fun h => hnot ((satFn_eq_true_iff c ρ).mpr ⟨v, b, hlu, h⟩)
    cases hrv : ρ v <;> cases hb : b <;> simp_all
  · intro h
    cases hsat : c.satFn ρ with
    | false => rfl
    | true =>
      obtain ⟨v, b, hlu, hrv⟩ := (satFn_eq_true_iff c ρ).mp hsat
      have hbad := h v b hlu
      rw [hrv] at hbad
      cases b <;> simp at hbad

/-- The empty clause is never satisfied. -/
@[simp] theorem satFn_empty (ρ : Nat → Bool) : empty.satFn ρ = false := by
  rw [satFn_eq_false_iff]
  intro v b hlu
  have hmem : v ∈ empty.dom := (SortedMap.isSome_lookup_iff_mem_dom empty v).mp (by simp [hlu])
  have hem : empty.dom = SortedSet.empty := SortedMap.dom_empty
  rw [hem] at hmem
  exact False.elim (SortedSet.mem_empty v hmem)

/-- `Clause.satFn` depends only on `ρ` restricted to `c.dom`. -/
theorem satFn_congr (c : Clause) {ρ₁ ρ₂ : Nat → Bool}
    (h : ∀ v ∈ c.dom, ρ₁ v = ρ₂ v) : c.satFn ρ₁ = c.satFn ρ₂ := by
  apply Bool.eq_iff_iff.mpr
  simp only [satFn, List.any_eq_true]
  exact ⟨fun ⟨v, hv, heq⟩ => ⟨v, hv, by rwa [← h v hv]⟩,
    fun ⟨v, hv, heq⟩ => ⟨v, hv, by rwa [h v hv]⟩⟩

/-- Converts a list of variables of a clause to a disjunction `BForm`. -/
def toBFormList (c : Clause) : List Nat → BForm
  | [] => .bot
  | v :: vs =>
    let lit := if c.lookup? v == some true then .var v else .neg (.var v)
    .or lit (toBFormList c vs)

/-- Converts a clause `c` into a quantifier-free Boolean formula `BForm`. -/
def toBForm (c : Clause) : BForm :=
  toBFormList c c.dom.elems

private theorem bEval_toBFormList_iff (c : Clause) (ρ : Nat → Bool) :
    ∀ vs : List Nat, (∀ v ∈ vs, v ∈ c.dom) →
      (BForm.bEval ρ (toBFormList c vs) = true ↔
        ∃ v ∈ vs, ∃ b, c.lookup? v = some b ∧ ρ v = b) := by
  intro vs
  induction vs with
  | nil => intro _; simp [toBFormList, BForm.bEval]
  | cons v vs ih =>
    intro hsub
    have hv : v ∈ c.dom := hsub v List.mem_cons_self
    obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp
      ((SortedMap.isSome_lookup_iff_mem_dom c v).mpr hv)
    have hlit : BForm.bEval ρ (if c.lookup? v == some true then BForm.var v else .neg (.var v)) =
        true ↔ ρ v = bv := by
      rw [hbv]
      cases bv <;> simp [BForm.bEval]
    have ih' := ih fun u hu => hsub u (List.mem_cons_of_mem v hu)
    simp only [toBFormList, BForm.bEval, Bool.or_eq_true, hlit, ih']
    constructor
    · rintro (h | ⟨u, hu, b, hlu, hru⟩)
      · exact ⟨v, List.mem_cons_self, bv, hbv, h⟩
      · exact ⟨u, List.mem_cons_of_mem v hu, b, hlu, hru⟩
    · rintro ⟨u, hu, b, hlu, hru⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hbv] at hlu; cases hlu; exact Or.inl hru
      · exact Or.inr ⟨u, hu', b, hlu, hru⟩

/-- Evaluating `c.toBForm` under `BForm.bEval` coincides with `c.satFn`. -/
@[simp] theorem bEval_toBForm (c : Clause) (ρ : Nat → Bool) :
    BForm.bEval ρ c.toBForm = c.satFn ρ := by
  apply Bool.eq_iff_iff.mpr
  rw [toBForm, bEval_toBFormList_iff c ρ c.dom.elems (fun _ h => h), satFn_eq_true_iff]
  exact ⟨fun ⟨v, _, b, hlu, hrv⟩ => ⟨v, b, hlu, hrv⟩, fun ⟨v, b, hlu, hrv⟩ =>
    ⟨v, (SortedMap.isSome_lookup_iff_mem_dom c v).mp (by simp [hlu]), b, hlu, hrv⟩⟩

/-- Maps `Bool` to `{0, 1} ⊆ Nat`. -/
def boolToDom (b : Bool) : Nat := if b then 1 else 0

/-- `boolToDom b < 2` for every Boolean `b`. -/
theorem boolToDom_lt_two (b : Bool) : boolToDom b < 2 := by cases b <;> decide

/-- Inverse check: `(boolToDom b != 0) = b`. -/
@[simp] theorem bne_zero_boolToDom (b : Bool) : (boolToDom b != 0) = b := by cases b <;> rfl

/-- Reconstruction for `{0, 1}` values: `boolToDom (d != 0) = d`. -/
theorem boolToDom_bne_zero {d : Nat} (hd : d < 2) : boolToDom (d != 0) = d := by
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => omega

/-- Builds the unique `{0, 1}` `Assign` on `c.dom` that falsifies clause `c`. -/
def falsifyingAssign (c : Clause) : Assign :=
  c.dom.elems.foldl
    (fun acc v => acc.insert v (if c.lookup? v == some true then 0 else 1))
    SortedMap.empty

private theorem dom_foldl_falsify (c : Clause) :
    ∀ (vs : List Nat) (init : Assign),
      (vs.foldl (fun acc v => acc.insert v (if c.lookup? v == some true then 0 else 1)) init).dom =
        init.dom.union (SortedSet.ofList vs) := by
  intro vs
  induction vs with
  | nil =>
    intro init
    apply SortedSet.ext; intro u
    rw [SortedSet.mem_union]
    exact ⟨fun h => Or.inl h, fun h => h.elim id fun hu => False.elim (SortedSet.mem_empty u hu)⟩
  | cons v vs ih =>
    intro init
    simp only [List.foldl_cons, ih]
    apply SortedSet.ext; intro u
    simp only [SortedSet.mem_union, SortedMap.dom_insert, SortedSet.mem_insert,
      SortedSet.mem_ofList, List.mem_cons]
    constructor
    · intro h
      rcases h with (rfl | hu) | hu
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl hu
      · exact Or.inr (Or.inr hu)
    · intro h
      rcases h with hu | (rfl | hu)
      · exact Or.inl (Or.inr hu)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hu

private theorem eval_foldl_falsify (c : Clause) :
    ∀ (vs : List Nat) (init : Assign) (u : Nat),
      vs.Nodup → u ∈ vs →
      (vs.foldl (fun acc x => acc.insert x (if c.lookup? x == some true then 0 else 1)) init).eval u =
        if c.lookup? u == some true then 0 else 1 := by
  intro vs
  induction vs with
  | nil => intro _ _ _ hu; simp at hu
  | cons a as ih =>
    intro init u hnodup hu
    have hnd : a ∉ as ∧ as.Nodup := List.nodup_cons.mp hnodup
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hu with rfl | hu_as
    · have hconst : ∀ (l : List Nat) (acc : Assign), u ∉ l →
          (l.foldl (fun acc x => acc.insert x (if c.lookup? x == some true then 0 else 1)) acc).eval u =
            acc.eval u := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons b bs ihb =>
          intro acc hub
          simp only [List.foldl_cons]
          have hub1 : u ≠ b := fun h => hub (h ▸ List.mem_cons_self)
          have hubs : u ∉ bs := fun h => hub (List.mem_cons_of_mem b h)
          rw [ihb _ hubs]
          dsimp only [Assign.eval]
          rw [SortedMap.evalNat_insert]
          simp [hub1]
      rw [hconst as _ hnd.1]
      dsimp only [Assign.eval]
      rw [SortedMap.evalNat_insert]
      simp
    · exact ih _ u hnd.2 hu_as

/-- Domain of `c.falsifyingAssign` is `c.dom`. -/
@[simp] theorem dom_falsifyingAssign (c : Clause) : c.falsifyingAssign.dom = c.dom := by
  rw [falsifyingAssign, dom_foldl_falsify, SortedMap.dom_empty]
  apply SortedSet.ext; intro u
  simp only [SortedSet.mem_union, SortedSet.mem_ofList]
  exact ⟨fun h => h.elim (fun he => False.elim (SortedSet.mem_empty u he)) id, Or.inr⟩

/-- Every variable in `c.dom` evaluates to `< 2` under `c.falsifyingAssign`. -/
theorem eval_falsifyingAssign_lt_two (c : Clause) {v : Nat} (hv : v ∈ c.dom) :
    c.falsifyingAssign.eval v < 2 := by
  rw [falsifyingAssign,
    eval_foldl_falsify c c.dom.elems SortedMap.empty v (pairwise_lt_nodup c.dom.sorted) hv]
  cases hlu : c.lookup? v with
  | none => simp
  | some b => cases b <;> decide

/-- `c.falsifyingAssign` falsifies `c`. -/
theorem satFn_falsifyingAssign (c : Clause) :
    c.satFn (fun v => c.falsifyingAssign.eval v != 0) = false := by
  rw [satFn_eq_false_iff]
  intro v b hlu
  have hv : v ∈ c.dom := (SortedMap.isSome_lookup_iff_mem_dom c v).mp (by simp [hlu])
  rw [falsifyingAssign,
    eval_foldl_falsify c c.dom.elems SortedMap.empty v (pairwise_lt_nodup c.dom.sorted) hv, hlu]
  cases b <;> rfl

/-- Uniqueness of the `{0, 1}` falsifying assignment on `c.dom`. -/
theorem falsifyingAssign_unique (c : Clause) {g : Assign} (hdom : g.dom = c.dom)
    (hlt : ∀ v ∈ c.dom, g.eval v < 2)
    (hfals : c.satFn (fun v => g.eval v != 0) = false) :
    g = c.falsifyingAssign := by
  refine Assign.eval_ext (by rw [hdom, dom_falsifyingAssign]) fun v hv => ?_
  have hvc : v ∈ c.dom := hdom ▸ hv
  obtain ⟨b, hlu⟩ := Option.isSome_iff_exists.mp ((SortedMap.isSome_lookup_iff_mem_dom c v).mpr hvc)
  have hgv := (satFn_eq_false_iff c _).mp hfals v b hlu
  have hg2 : g.eval v < 2 := hlt v hvc
  rw [falsifyingAssign,
    eval_foldl_falsify c c.dom.elems SortedMap.empty v (pairwise_lt_nodup c.dom.sorted) hvc, hlu]
  cases b
  · simp only [Bool.not_false] at hgv
    have hne : g.eval v ≠ 0 := bne_iff_ne.mp hgv
    have heq1 : g.eval v = 1 := by omega
    simp [heq1]
  · simp only [Bool.not_true] at hgv
    have : g.eval v = 0 := by
      cases hval : g.eval v with
      | zero => rfl
      | succ _ => rw [hval] at hgv; simp at hgv
    simp [this]

/-- Boolean decision procedure checking whether `α` is a subclause of `β`. -/
def subclause (α β : Clause) : Bool :=
  α.dom.subsetBool β.dom && α.dom.elems.all fun v => α.lookup? v == β.lookup? v

/-- Subclause property implies satisfaction monotonicity. -/
theorem satFn_of_subclause {α β : Clause} {ρ : Nat → Bool}
    (hsub : α.subclause β = true) (hsat : α.satFn ρ = true) : β.satFn ρ = true := by
  simp only [subclause, Bool.and_eq_true, SortedSet.subsetBool_eq_true, List.all_eq_true,
    beq_iff_eq] at hsub
  obtain ⟨_, hmatch⟩ := hsub
  obtain ⟨v, b, hlu, hrv⟩ := (satFn_eq_true_iff α ρ).mp hsat
  have hv : v ∈ α.dom := (SortedMap.isSome_lookup_iff_mem_dom α v).mp (by simp [hlu])
  have hlu' : β.lookup? v = some b := by rw [← hmatch v hv, hlu]
  exact (satFn_eq_true_iff β ρ).mpr ⟨v, b, hlu', hrv⟩

/-- Merges two non-conflicting clauses into their union clause. -/
def merge (α β : Clause) : Clause :=
  α.dom.elems.foldl (fun acc v => match α.lookup? v with | some b => acc.insert v b | none => acc) β

private theorem dom_foldl_merge (α : Clause) :
    ∀ (vs : List Nat) (init : Clause),
      (vs.foldl (fun acc v => match α.lookup? v with | some b => acc.insert v b | none => acc) init).dom =
        init.dom.union (SortedSet.ofList (vs.filter fun v => (α.lookup? v).isSome)) := by
  intro vs
  induction vs with
  | nil =>
    intro init; apply SortedSet.ext; intro u; rw [SortedSet.mem_union]
    exact ⟨fun h => Or.inl h, fun h => h.elim id fun hu => False.elim (SortedSet.mem_empty u hu)⟩
  | cons v vs ih =>
    intro init
    simp only [List.foldl_cons]
    cases hlu : α.lookup? v with
    | none =>
      simp only [List.filter_cons, hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      exact ih init
    | some b =>
      simp only [List.filter_cons, hlu, Option.isSome_some, ↓reduceIte]
      rw [ih (init.insert v b)]
      apply SortedSet.ext; intro u
      simp only [SortedSet.mem_union, SortedMap.dom_insert, SortedSet.mem_insert,
        SortedSet.mem_ofList, List.mem_cons, List.mem_filter]
      by_cases huv : u = v
      · subst huv; simp [hlu]
      · simp [huv]

private theorem lookup_foldl_merge (α : Clause) :
    ∀ (vs : List Nat) (init : Clause) (u : Nat),
      vs.Nodup →
      (vs.foldl (fun acc v => match α.lookup? v with | some b => acc.insert v b | none => acc) init).lookup? u =
        if u ∈ vs ∧ (α.lookup? u).isSome then α.lookup? u else init.lookup? u := by
  intro vs
  induction vs with
  | nil => intro init u _; simp
  | cons w ws ih =>
    intro init u hnd
    obtain ⟨hw_not, hws_nd⟩ := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    rw [ih _ u hws_nd]
    by_cases huw : u = w
    · subst huw
      simp only [List.mem_cons, true_or, true_and, hw_not, false_and, ↓reduceIte]
      cases hlu : α.lookup? u with
      | none => rfl
      | some b => simp [SortedMap.lookup_insert]
    · have hm : u ∈ w :: ws ↔ u ∈ ws := by simp [List.mem_cons, huw]
      simp only [hm]
      split
      · rfl
      · cases hlw : α.lookup? w with
        | none => rfl
        | some b => simp [SortedMap.lookup_insert, huw]

/-- Domain of `Clause.merge α β` is `α.dom.union β.dom`. -/
@[simp] theorem dom_merge (α β : Clause) : (merge α β).dom = α.dom.union β.dom := by
  rw [merge, dom_foldl_merge]
  apply SortedSet.ext; intro u
  simp only [SortedSet.mem_union, SortedSet.mem_ofList, List.mem_filter]
  rw [SortedMap.isSome_lookup_iff_mem_dom]
  constructor
  · intro h
    rcases h with hu | ⟨hu, _⟩
    · exact Or.inr hu
    · exact Or.inl hu
  · intro h
    rcases h with hu | hu
    · exact Or.inr ⟨hu, hu⟩
    · exact Or.inl hu

/-- Lookup of `Clause.merge α β` prefers `α` where defined and falls back to `β`. -/
theorem lookup_merge (α β : Clause) (u : Nat) :
    (merge α β).lookup? u = if u ∈ α.dom then α.lookup? u else β.lookup? u := by
  rw [merge, lookup_foldl_merge α α.dom.elems β u (pairwise_lt_nodup α.dom.sorted)]
  by_cases hu : u ∈ α.dom
  · have hu_el : u ∈ α.dom.elems := hu
    have hsome : (α.lookup? u).isSome = true := (SortedMap.isSome_lookup_iff_mem_dom α u).mpr hu
    simp [hu, hu_el, hsome]
  · have hu_el : ¬ (u ∈ α.dom.elems) := hu
    simp [hu, hu_el]

/-- Resolves clauses `α` and `β` on pivot variable `v` if they contain complementary literals at `v`
and agree on all shared variables distinct from `v` (ensuring the resolvent is non-tautological). -/
def resolveOn? (α β : Clause) (v : Nat) : Option Clause :=
  match α.lookup? v, β.lookup? v with
  | some b₁, some b₂ =>
    if b₁ == !b₂ then
      let compat := (α.dom.inter β.dom).elems.all fun u =>
        (u == v) || (α.lookup? u == β.lookup? u)
      if compat then some (merge (α.erase v) (β.erase v)) else none
    else none
  | _, _ => none

/-- Domain of a resolvent on `v` equals `(α.dom.erase v).union (β.dom.erase v)`. -/
theorem dom_of_resolveOn? {α β γ : Clause} {v : Nat} (h : resolveOn? α β v = some γ) :
    γ.dom = (α.dom.erase v).union (β.dom.erase v) := by
  unfold resolveOn? at h
  cases h₁ : α.lookup? v <;> cases h₂ : β.lookup? v <;> simp only [h₁, h₂] at h
  all_goals try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  injection h with hγ
  rw [← hγ, dom_merge, SortedMap.dom_erase, SortedMap.dom_erase]

/-- Variables of a resolvent satisfy `α.dom ∪ β.dom ⊆ γ.dom.insert v`. -/
theorem dom_union_subset_insert_of_resolveOn? {α β γ : Clause} {v : Nat}
    (h : resolveOn? α β v = some γ) :
    (α.dom.union β.dom).subset (γ.dom.insert v) := by
  intro u hu
  rw [SortedSet.mem_insert, dom_of_resolveOn? h, SortedSet.mem_union,
    SortedSet.mem_erase, SortedSet.mem_erase]
  rw [SortedSet.mem_union] at hu
  by_cases huv : u = v
  · exact Or.inl huv
  · exact Or.inr (hu.elim (fun hα => Or.inl ⟨huv, hα⟩) (fun hβ => Or.inr ⟨huv, hβ⟩))

/-- `resolveOn?` preserves literals at variables distinct from `v` cleanly. -/
theorem lookup_of_resolveOn? {α β γ : Clause} {v u : Nat} (h : resolveOn? α β v = some γ)
    (hne : u ≠ v) :
    (∀ b, α.lookup? u = some b → γ.lookup? u = some b) ∧
    (∀ b, β.lookup? u = some b → γ.lookup? u = some b) := by
  unfold resolveOn? at h
  cases h₁ : α.lookup? v with
  | none => simp [h₁] at h
  | some b₁ =>
    cases h₂ : β.lookup? v with
    | none => simp [h₁, h₂] at h
    | some b₂ =>
      simp only [h₁, h₂] at h
      split at h <;> try contradiction
      split at h
      case isTrue hcomp =>
        injection h with hγ; subst hγ
        rw [lookup_merge]
        have heα : (α.erase v).lookup? u = α.lookup? u := SortedMap.lookup_erase_of_ne hne
        have heβ : (β.erase v).lookup? u = β.lookup? u := SortedMap.lookup_erase_of_ne hne
        simp only [List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hcomp
        constructor
        · intro b hαu
          have huα : u ∈ (α.erase v).dom := by
            rw [SortedMap.dom_erase, SortedSet.mem_erase]
            exact ⟨hne, (SortedMap.isSome_lookup_iff_mem_dom α u).mp (by simp [hαu])⟩
          split
          · rw [heα, hαu]
          · contradiction
        · intro b hβu
          split
          · rename_i huα
            have huα' : u ∈ α.dom := by
              rw [SortedMap.dom_erase, SortedSet.mem_erase] at huα; exact huα.2
            have huβ : u ∈ β.dom := (SortedMap.isSome_lookup_iff_mem_dom β u).mp (by simp [hβu])
            have hinter : u ∈ α.dom.inter β.dom := (SortedSet.mem_inter α.dom β.dom u).mpr ⟨huα', huβ⟩
            have hmatch := (hcomp u hinter).resolve_left hne
            rw [heα, hmatch, hβu]
          · rw [heβ, hβu]
      case isFalse => contradiction

/-- Soundness of resolution: if `ρ` satisfies both `α` and `β`, it satisfies their resolvent `γ`. -/
theorem resolveOn_sound {α β γ : Clause} {v : Nat} {ρ : Nat → Bool}
    (hres : resolveOn? α β v = some γ) (hα : α.satFn ρ = true) (hβ : β.satFn ρ = true) :
    γ.satFn ρ = true := by
  have hv₁ : ∃ b₁ b₂, α.lookup? v = some b₁ ∧ β.lookup? v = some b₂ ∧ b₁ = !b₂ := by
    unfold resolveOn? at hres
    cases h₁ : α.lookup? v <;> cases h₂ : β.lookup? v <;> simp only [h₁, h₂] at hres
    all_goals try contradiction
    split at hres
    case isTrue hb => exact ⟨_, _, rfl, rfl, beq_iff_eq.mp hb⟩
    case isFalse => contradiction
  obtain ⟨b₁, b₂, hlu₁, hlu₂, hopp⟩ := hv₁
  by_cases hrv : ρ v = b₁
  · obtain ⟨u, b, hlu, hru⟩ := (satFn_eq_true_iff β ρ).mp hβ
    have huv : u ≠ v := by
      intro heq; subst heq; rw [hlu₂] at hlu; injection hlu with hb
      have hc : b₂ = !b₂ :=
        calc b₂ = b := hb
          _ = ρ u := hru.symm
          _ = b₁ := hrv
          _ = !b₂ := hopp
      cases b₂ <;> simp at hc
    exact (satFn_eq_true_iff γ ρ).mpr
      ⟨u, b, (lookup_of_resolveOn? hres huv).2 b hlu, hru⟩
  · obtain ⟨u, b, hlu, hru⟩ := (satFn_eq_true_iff α ρ).mp hα
    have huv : u ≠ v := by
      intro heq; subst heq; rw [hlu₁] at hlu; injection hlu with hb
      exact hrv (by rw [hru, hb])
    exact (satFn_eq_true_iff γ ρ).mpr
      ⟨u, b, (lookup_of_resolveOn? hres huv).1 b hlu, hru⟩

/-- Enumerates all canonical clauses whose variable sets lie in `vs`. -/
def allClausesOnList : List Nat → List Clause
  | [] => [Clause.empty]
  | v :: vs =>
    let rest := allClausesOnList vs
    rest ++ rest.map (fun c => c.insert v true) ++ rest.map (fun c => c.insert v false)

/-- Exact length formula `(allClausesOnList vs).length = 3 ^ vs.length`. -/
theorem length_allClausesOnList (vs : List Nat) :
    (allClausesOnList vs).length = 3 ^ vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [allClausesOnList, List.length_append, List.length_map, List.length_cons, ih,
      Nat.pow_succ]
    omega

/-- Completeness of `allClausesOnList`: every clause with variables in `vs` appears in it. -/
theorem mem_allClausesOnList {vs : List Nat} {c : Clause}
    (hsub : ∀ x ∈ c.dom, x ∈ vs) : c ∈ allClausesOnList vs := by
  induction vs generalizing c with
  | nil =>
    have hempty : c.dom = SortedSet.empty := SortedSet.eq_empty_of_subset_empty fun x hx =>
      False.elim (List.not_mem_nil (hsub x hx))
    have hceq : c = Clause.empty := SortedMap.eq_empty_of_dom_empty hempty
    rw [hceq]; simp [allClausesOnList]
  | cons v vs ih =>
    simp only [allClausesOnList, List.mem_append, List.mem_map]
    by_cases hv : v ∈ c.dom
    · obtain ⟨b, hlu⟩ := Option.isSome_iff_exists.mp
        ((SortedMap.isSome_lookup_iff_mem_dom c v).mpr hv)
      have hsub' : ∀ x ∈ (c.erase v).dom, x ∈ vs := by
        intro x hx
        rw [SortedMap.dom_erase, SortedSet.mem_erase] at hx
        exact (List.mem_cons.mp (hsub x hx.2)).resolve_left hx.1
      have hmem : c.erase v ∈ allClausesOnList vs := ih hsub'
      have heq : (c.erase v).insert v b = c := by
        refine SortedMap.ext (SortedSet.ext fun u => by
          simp only [SortedMap.dom_insert, SortedMap.dom_erase, SortedSet.mem_insert,
            SortedSet.mem_erase]
          exact ⟨fun h => h.elim (· ▸ hv) (·.2),
            fun hu => by by_cases huv : u = v <;> simp [huv, hu]⟩) fun u hu => ?_
        by_cases huv : u = v
        · subst huv; simp [SortedMap.lookup_insert, hlu]
        · simp [SortedMap.lookup_insert, huv, SortedMap.lookup_erase_of_ne huv]
      cases b
      · exact Or.inr ⟨c.erase v, hmem, heq⟩
      · exact Or.inl (Or.inr ⟨c.erase v, hmem, heq⟩)
    · have hsub' : ∀ x ∈ c.dom, x ∈ vs := fun x hx =>
        (List.mem_cons.mp (hsub x hx)).resolve_left (fun heq => hv (heq ▸ hx))
      exact Or.inl (Or.inl (ih hsub'))

/-- Enumerates all clauses `α` with `α.dom.subset V`. -/
def allClausesOn (V : VarSet) : List Clause :=
  allClausesOnList V.elems

/-- Exact length `(allClausesOn V).length = 3 ^ V.card`. -/
theorem length_allClausesOn (V : VarSet) : (allClausesOn V).length = 3 ^ V.card :=
  length_allClausesOnList V.elems

/-- Membership completeness of `allClausesOn V`. -/
theorem mem_allClausesOn {V : VarSet} {c : Clause} (hsub : c.dom.subset V) :
    c ∈ allClausesOn V :=
  mem_allClausesOnList fun x hx => hsub x hx

/-- Domain containment for every clause in `allClausesOnList vs`. -/
theorem subset_of_mem_allClausesOnList {vs : List Nat} {c : Clause}
    (hc : c ∈ allClausesOnList vs) : ∀ x ∈ c.dom, x ∈ vs := by
  induction vs generalizing c with
  | nil =>
    simp only [allClausesOnList, List.mem_singleton] at hc
    subst hc
    intro x hx
    have hem : Clause.empty.dom = SortedSet.empty := SortedMap.dom_empty
    rw [hem] at hx
    exact False.elim (SortedSet.mem_empty x hx)
  | cons v vs ih =>
    simp only [allClausesOnList, List.mem_append, List.mem_map] at hc
    rcases hc with (h | ⟨c', hc', rfl⟩) | ⟨c', hc', rfl⟩
    · intro x hx; exact List.mem_cons_of_mem v (ih h x hx)
    · intro x hx
      rw [SortedMap.dom_insert, SortedSet.mem_insert] at hx
      exact hx.elim (fun heq => heq ▸ List.mem_cons_self)
        (fun hx' => List.mem_cons_of_mem v (ih hc' x hx'))
    · intro x hx
      rw [SortedMap.dom_insert, SortedSet.mem_insert] at hx
      exact hx.elim (fun heq => heq ▸ List.mem_cons_self)
        (fun hx' => List.mem_cons_of_mem v (ih hc' x hx'))

/-- Every clause in `allClausesOn V` satisfies `c.dom.subset V`. -/
theorem dom_subset_of_mem_allClausesOn {V : VarSet} {c : Clause}
    (hc : c ∈ allClausesOn V) : c.dom.subset V :=
  fun x hx => subset_of_mem_allClausesOnList hc x hx

end Clause

/-! ## Section 2: `QCBFFormula`, `BForm` Embedding, and QCSP Translation (`Def 4.2`) -/

/-- Non-prenex Quantified CNF Boolean Formula (`QCBF`) built from clauses, conjunctions,
and existential/universal quantifiers (Chen 2014, Section 4). -/
inductive QCBFFormula : Type where
  -- Atomic propositional clause leaf.
  | clause (c : Clause)
  -- Conjunction of subformulas.
  | conj (cs : List QCBFFormula)
  -- Existential propositional quantifier `∃ x ψ`.
  | ex (x : Nat) (body : QCBFFormula)
  -- Universal propositional quantifier `∀ y ψ`.
  | all (y : Nat) (body : QCBFFormula)
  deriving Repr

namespace QCBFFormula

mutual
/-- Boolean truth evaluation of a `QCBFFormula` under assignment `ρ : Nat → Bool`. -/
def evalQCBF (ρ : Nat → Bool) : QCBFFormula → Bool
  | .clause c => BForm.bEval ρ c.toBForm
  | .conj cs => evalQCBFList ρ cs
  | .ex x body =>
    evalQCBF (fun v => if v == x then false else ρ v) body ||
      evalQCBF (fun v => if v == x then true else ρ v) body
  | .all y body =>
    evalQCBF (fun v => if v == y then false else ρ v) body &&
      evalQCBF (fun v => if v == y then true else ρ v) body

/-- Conjunction evaluation for lists of `QCBFFormula`. -/
def evalQCBFList (ρ : Nat → Bool) : List QCBFFormula → Bool
  | [] => true
  | c :: cs => evalQCBF ρ c && evalQCBFList ρ cs
end

/-- `evalQCBFList` holds iff every conjunct evaluates to `true`. -/
theorem evalQCBFList_eq_true {ρ : Nat → Bool} {cs : List QCBFFormula} :
    evalQCBFList ρ cs = true ↔ ∀ c ∈ cs, evalQCBF ρ c = true := by
  induction cs with
  | nil => simp [evalQCBFList]
  | cons c _ ih =>
    simp only [evalQCBFList, Bool.and_eq_true, ih, List.mem_cons]
    exact ⟨fun ⟨hc, hcs⟩ x hx => hx.elim (· ▸ hc) (hcs x),
      fun h => ⟨h c (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩⟩

/-- Checks whether a `QCBFFormula` contains no quantifiers. -/
def isQuantifierFree : QCBFFormula → Bool
  | .clause _ => true
  | .conj cs => isQuantifierFreeList cs
  | .ex _ _ => false
  | .all _ _ => false
where
  -- Helper over conjunct lists.
  isQuantifierFreeList : List QCBFFormula → Bool
    | [] => true
    | c :: cs => isQuantifierFree c && isQuantifierFreeList cs

mutual
/-- Converts a `QCBFFormula` (intended quantifier-free) to `PNP.FregeTreeAndDepth.BForm`. -/
def toBForm : QCBFFormula → BForm
  | .clause c => c.toBForm
  | .conj cs => toBFormList cs
  | .ex _ body => body.toBForm
  | .all _ body => body.toBForm

/-- Conjunction conversion to `BForm`. -/
def toBFormList : List QCBFFormula → BForm
  | [] => .top
  | c :: cs => .and (toBForm c) (toBFormList cs)
end

/-- `BForm.bEval` of a quantifier-free `QCBFFormula` agrees with `evalQCBF`. -/
theorem bEval_toBForm_of_qf :
    ∀ (ψ : QCBFFormula), ψ.isQuantifierFree = true →
      ∀ ρ : Nat → Bool, BForm.bEval ρ ψ.toBForm = ψ.evalQCBF ρ := by
  refine QCBFFormula.rec
    (motive_1 := fun ψ => ψ.isQuantifierFree = true →
      ∀ ρ : Nat → Bool, BForm.bEval ρ ψ.toBForm = ψ.evalQCBF ρ)
    (motive_2 := fun cs => isQuantifierFree.isQuantifierFreeList cs = true →
      ∀ ρ : Nat → Bool, BForm.bEval ρ (toBFormList cs) = evalQCBFList ρ cs)
    (fun c _ ρ => by simp [toBForm, evalQCBF])
    (fun cs ih hqf ρ => by simp only [toBForm, evalQCBF]; exact ih hqf ρ)
    (fun _ _ _ hqf => by simp [isQuantifierFree] at hqf)
    (fun _ _ _ hqf => by simp [isQuantifierFree] at hqf)
    (fun _ _ => by simp [toBFormList, evalQCBFList, BForm.bEval])
    (fun c cs ihc ihcs hqf ρ => by
      simp only [isQuantifierFree.isQuantifierFreeList, Bool.and_eq_true] at hqf
      simp [toBFormList, evalQCBFList, BForm.bEval, ihc hqf.1 ρ, ihcs hqf.2 ρ])

mutual
/-- Extracts the `QCFormula` tree skeleton from a `QCBFFormula` for uniform path/location indexing. -/
def toShape : QCBFFormula → QCFormula
  | .clause c => .atom 0 c.dom.elems
  | .conj cs => .conj (toShapeList cs)
  | .ex x body => .ex x (toShape body)
  | .all y body => .all y (toShape body)

/-- Skeleton projection across conjunct lists. -/
def toShapeList : List QCBFFormula → List QCFormula
  | [] => []
  | c :: cs => toShape c :: toShapeList cs
end

private theorem toShapeList_eq_map (cs : List QCBFFormula) :
    toShapeList cs = cs.map toShape := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [toShapeList, ih]

/-- Free variable set `free(ψ)` of a `QCBFFormula`. -/
def freeVars (ψ : QCBFFormula) : VarSet := ψ.toShape.freeVars

/-- `freeVars (.clause c) = c.dom`. -/
@[simp] theorem freeVars_clause (c : Clause) : freeVars (.clause c) = c.dom := by
  rw [freeVars, toShape, QCFormula.freeVars]
  exact SortedSet.ext fun v => SortedSet.mem_ofList c.dom.elems v

/-- `freeVars (.ex x body) = body.freeVars.erase x`. -/
@[simp] theorem freeVars_ex (x : Nat) (body : QCBFFormula) :
    freeVars (.ex x body) = body.freeVars.erase x := rfl

/-- `freeVars (.all y body) = body.freeVars.erase y`. -/
@[simp] theorem freeVars_all (y : Nat) (body : QCBFFormula) :
    freeVars (.all y body) = body.freeVars.erase y := rfl

/-- Node count `|I_ψ|` of a `QCBFFormula`. -/
def nodeCount (ψ : QCBFFormula) : Nat := ψ.toShape.nodeCount

/-- Width `max |free(ψ(i))|` of a `QCBFFormula`. -/
def width (ψ : QCBFFormula) : Nat := ψ.toShape.width

/-- Validity of DFS location `i` in `ψ`. -/
def ValidLoc (ψ : QCBFFormula) (i : LocIdx) : Prop := ψ.toShape.ValidLoc i

/-- Decidable `ValidLoc` instance. -/
instance (ψ : QCBFFormula) (i : LocIdx) : Decidable (ValidLoc ψ i) :=
  inferInstanceAs (Decidable (QCFormula.ValidLoc ψ.toShape i))

/-- DFS path corresponding to location `i` in `ψ`. -/
def locToPath? (ψ : QCBFFormula) (i : LocIdx) : Option TreePath :=
  ψ.toShape.locToPath? i

/-- Parent relation `isParent ψ i j`. -/
def isParent (ψ : QCBFFormula) (i j : LocIdx) : Bool :=
  ψ.toShape.isParent i j

/-- Ancestor relation `isAncestor ψ i j`. -/
def isAncestor (ψ : QCBFFormula) (i j : LocIdx) : Bool :=
  ψ.toShape.isAncestor i j

/-- If `isParent ψ i j = true`, then both `i` and `j` are valid DFS locations. -/
theorem validLoc_of_isParent {ψ : QCBFFormula} {i j : LocIdx} (hpar : ψ.isParent i j = true) :
    ψ.ValidLoc i ∧ ψ.ValidLoc j := by
  have hpi : ∃ pi pj k, ψ.toShape.locToPath? i = some pi ∧
      ψ.toShape.locToPath? j = some pj ∧ pj = pi ++ [k] :=
    QCFormula.isParent_eq_true_iff.mp hpar
  obtain ⟨pi, pj, _, hli, hlj, _⟩ := hpi
  have hv : ∀ idx p, ψ.toShape.locToPath? idx = some p → ψ.ValidLoc idx := by
    intro idx p hloc
    unfold QCFormula.locToPath? at hloc
    by_cases h0 : idx = 0
    · simp [h0] at hloc
    · simp only [h0, ↓reduceIte] at hloc
      have hlt : idx - 1 < ψ.toShape.dfsPaths.length :=
        (List.getElem?_eq_some_iff.mp hloc).1
      rw [QCFormula.dfsPaths_length] at hlt
      have hpos : 1 ≤ idx := Nat.pos_of_ne_zero h0
      have hle : idx ≤ ψ.toShape.nodeCount := by
        rw [← Nat.sub_add_cancel hpos]; exact Nat.succ_le_of_lt hlt
      exact ⟨hpos, hle⟩
  exact ⟨hv i pi hli, hv j pj hlj⟩

/-- Subformula of a `QCBFFormula` at `TreePath`. -/
def subformulaAtPath : QCBFFormula → TreePath → QCBFFormula
  | ψ, [] => ψ
  | .conj cs, k :: rest =>
    match cs[k]? with
    | some c => subformulaAtPath c rest
    | none => .conj []
  | .ex _ body, 0 :: rest => subformulaAtPath body rest
  | .all _ body, 0 :: rest => subformulaAtPath body rest
  | _, _ => .conj []

/-- Subformula occurrence of `ψ` at DFS location `i`. -/
def subformulaAt (ψ : QCBFFormula) (i : LocIdx) : QCBFFormula :=
  match ψ.locToPath? i with
  | some p => subformulaAtPath ψ p
  | none => .conj []

private theorem subformulaAtPath_toShape :
    ∀ (p : TreePath) (ψ : QCBFFormula),
      (subformulaAtPath ψ p).toShape = QCFormula.subformulaAtPath ψ.toShape p := by
  intro p
  induction p with
  | nil => intro ψ; rfl
  | cons k rest ih =>
    intro ψ
    cases ψ with
    | clause c =>
      simp [subformulaAtPath, toShape, QCFormula.subformulaAtPath, toShapeList]
    | conj cs =>
      simp only [subformulaAtPath, toShape, QCFormula.subformulaAtPath, toShapeList_eq_map,
        List.getElem?_map]
      cases hcs : cs[k]? with
      | none => simp [toShape, toShapeList]
      | some c => exact ih c
    | ex x body =>
      cases k with
      | zero => exact ih body
      | succ k => simp [subformulaAtPath, toShape, QCFormula.subformulaAtPath, toShapeList]
    | all y body =>
      cases k with
      | zero => exact ih body
      | succ k => simp [subformulaAtPath, toShape, QCFormula.subformulaAtPath, toShapeList]

/-- `toShape` commutes with `subformulaAt`. -/
theorem toShape_subformulaAt (ψ : QCBFFormula) (i : LocIdx) :
    (ψ.subformulaAt i).toShape = ψ.toShape.subformulaAt i := by
  unfold subformulaAt locToPath? QCFormula.subformulaAt
  cases h : ψ.toShape.locToPath? i with
  | none => simp [toShape, toShapeList]
  | some p => exact subformulaAtPath_toShape p ψ

/-- Free variables of `ψ.subformulaAt i` equal those of `ψ.toShape.subformulaAt i`. -/
@[simp] theorem freeVars_subformulaAt_toShape (ψ : QCBFFormula) (i : LocIdx) :
    (ψ.subformulaAt i).freeVars = (ψ.toShape.subformulaAt i).freeVars := by
  rw [freeVars, toShape_subformulaAt]

/-- Child of `∀ y` has `free(ψ(i)) = free(ψ(j)).erase y`. -/
theorem freeVars_all_child {ψ : QCBFFormula} {i j y : Nat} {body : QCBFFormula}
    (hpar : ψ.isParent i j = true) (hall : ψ.subformulaAt i = .all y body) :
    (ψ.subformulaAt i).freeVars = ((ψ.subformulaAt j).freeVars).erase y := by
  have hall' : ψ.toShape.subformulaAt i = .all y body.toShape := by
    rw [← toShape_subformulaAt, hall, toShape]
  have hchild : ψ.toShape.subformulaAt j = body.toShape := subformulaAt_all_child hpar hall'
  rw [freeVars_subformulaAt_toShape, freeVars_subformulaAt_toShape, hall', hchild]
  rfl

/-- `freeVars (.conj cs)` contains `freeVars c` for every `c ∈ cs`. -/
theorem subset_freeVars_conj_of_mem {cs : List QCBFFormula} {c : QCBFFormula} (hc : c ∈ cs) :
    c.freeVars.subset (QCBFFormula.conj cs).freeVars := by
  change c.toShape.freeVars.subset (QCFormula.freeVarsList (toShapeList cs))
  rw [toShapeList_eq_map]
  induction cs with
  | nil => simp at hc
  | cons a as ih =>
    rcases List.mem_cons.mp hc with rfl | hmem
    · simp only [List.map_cons, QCFormula.freeVarsList]
      exact SortedSet.subset_union_left _ _
    · simp only [List.map_cons, QCFormula.freeVarsList]
      exact SortedSet.subset_trans (ih hmem) (SortedSet.subset_union_right _ _)

end QCBFFormula

mutual
/-- Subformula-level semantic and structural alignment between a `QCBFFormula` and a `QCFormula`
over a binary `{0, 1}` structure (`Definition 4.2`). -/
def QCBFQCSPMatch (sig : QCSignature) (B : QCStructure sig) :
    QCBFFormula → QCFormula → Prop
  | .clause c, .atom r args =>
    SortedSet.ofList args = c.dom ∧
    ∀ env : Nat → Nat, (∀ v ∈ c.dom, env v < 2) →
      (B.relInterp r (args.map env) = true ↔ c.satFn (fun v => env v != 0) = true)
  | .conj cs, .conj fs => QCBFQCSPMatchList sig B cs fs
  | .ex x b₁, .ex y b₂ => x = y ∧ QCBFQCSPMatch sig B b₁ b₂
  | .all x b₁, .all y b₂ => x = y ∧ QCBFQCSPMatch sig B b₁ b₂
  | _, _ => False

/-- Conjunct-list companion for `QCBFQCSPMatch`. -/
def QCBFQCSPMatchList (sig : QCSignature) (B : QCStructure sig) :
    List QCBFFormula → List QCFormula → Prop
  | [], [] => True
  | c :: cs, f :: fs => QCBFQCSPMatch sig B c f ∧ QCBFQCSPMatchList sig B cs fs
  | _, _ => False
end

/-- `QCBFQCSPMatch` preserves `freeVars`. -/
theorem freeVars_eq_of_match {sig : QCSignature} {B : QCStructure sig} :
    ∀ (ψ : QCBFFormula) (φ : QCFormula), QCBFQCSPMatch sig B ψ φ → ψ.freeVars = φ.freeVars := by
  refine QCBFFormula.rec
    (motive_1 := fun ψ => ∀ φ, QCBFQCSPMatch sig B ψ φ → ψ.freeVars = φ.freeVars)
    (motive_2 := fun cs => ∀ fs, QCBFQCSPMatchList sig B cs fs →
      QCFormula.freeVarsList (QCBFFormula.toShapeList cs) = QCFormula.freeVarsList fs)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro c φ hm
    cases φ with
    | atom r args =>
      simp only [QCBFQCSPMatch] at hm
      simp only [QCBFFormula.freeVars_clause, QCFormula.freeVars, hm.1]
    | _ => simp [QCBFQCSPMatch] at hm
  · intro cs ih φ hm
    cases φ with
    | conj fs =>
      simp only [QCBFQCSPMatch] at hm
      simpa [QCBFFormula.freeVars, QCBFFormula.toShape, QCFormula.freeVars] using ih fs hm
    | _ => simp [QCBFQCSPMatch] at hm
  · intro x body ih φ hm
    cases φ with
    | ex y body' =>
      simp only [QCBFQCSPMatch] at hm
      rcases hm with ⟨rfl, hb⟩
      simpa [QCBFFormula.freeVars_ex, QCFormula.freeVars] using congrArg (SortedSet.erase x) (ih body' hb)
    | _ => simp [QCBFQCSPMatch] at hm
  · intro y body ih φ hm
    cases φ with
    | all z body' =>
      simp only [QCBFQCSPMatch] at hm
      rcases hm with ⟨rfl, hb⟩
      simpa [QCBFFormula.freeVars_all, QCFormula.freeVars] using congrArg (SortedSet.erase y) (ih body' hb)
    | _ => simp [QCBFQCSPMatch] at hm
  · intro fs hm
    cases fs with
    | nil => rfl
    | cons _ _ => simp [QCBFQCSPMatchList] at hm
  · intro c cs ihc ihcs fs hm
    cases fs with
    | nil => simp [QCBFQCSPMatchList] at hm
    | cons f fs =>
      simp only [QCBFQCSPMatchList] at hm
      simp only [QCBFFormula.toShapeList, QCFormula.freeVarsList]
      change (SortedSet.union c.freeVars (QCFormula.freeVarsList (QCBFFormula.toShapeList cs))) =
        SortedSet.union f.freeVars (QCFormula.freeVarsList fs)
      rw [ihc f hm.1, ihcs fs hm.2]

/-- `QCBFQCSPMatch` preserves `dfsPaths` relative to `toShape`. -/
theorem dfsPaths_eq_of_match {sig : QCSignature} {B : QCStructure sig} :
    ∀ (ψ : QCBFFormula) (φ : QCFormula), QCBFQCSPMatch sig B ψ φ →
      ψ.toShape.dfsPaths = φ.dfsPaths := by
  refine QCBFFormula.rec
    (motive_1 := fun ψ => ∀ φ, QCBFQCSPMatch sig B ψ φ → ψ.toShape.dfsPaths = φ.dfsPaths)
    (motive_2 := fun cs => ∀ fs, QCBFQCSPMatchList sig B cs fs →
      ∀ idx, QCFormula.dfsPathsList idx (QCBFFormula.toShapeList cs) = QCFormula.dfsPathsList idx fs)
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro c φ hm
    cases φ <;> simp [QCBFQCSPMatch] at hm
    rfl
  · intro cs ih φ hm
    cases φ with
    | conj fs =>
      simp only [QCBFQCSPMatch] at hm
      simp [QCBFFormula.toShape, QCFormula.dfsPaths, ih fs hm 0]
    | _ => simp [QCBFQCSPMatch] at hm
  · intro x body ih φ hm
    cases φ with
    | ex y body' =>
      simp only [QCBFQCSPMatch] at hm
      simp [QCBFFormula.toShape, QCFormula.dfsPaths, ih body' hm.2]
    | _ => simp [QCBFQCSPMatch] at hm
  · intro y body ih φ hm
    cases φ with
    | all z body' =>
      simp only [QCBFQCSPMatch] at hm
      simp [QCBFFormula.toShape, QCFormula.dfsPaths, ih body' hm.2]
    | _ => simp [QCBFQCSPMatch] at hm
  · intro fs hm idx
    cases fs with
    | nil => rfl
    | cons _ _ => simp [QCBFQCSPMatchList] at hm
  · intro c cs ihc ihcs fs hm idx
    cases fs with
    | nil => simp [QCBFQCSPMatchList] at hm
    | cons f fs =>
      simp only [QCBFQCSPMatchList] at hm
      simp [QCBFFormula.toShapeList, QCFormula.dfsPathsList, ihc f hm.1, ihcs fs hm.2 (idx + 1)]

/-- `QCBFQCSPMatchList` preserves list indexing `getElem?` and length. -/
private theorem getElem?_match_of_matchList {sig : QCSignature} {B : QCStructure sig} :
    ∀ {cs : List QCBFFormula} {fs : List QCFormula},
      QCBFQCSPMatchList sig B cs fs →
      cs.length = fs.length ∧
        ∀ (k : Nat) (c : QCBFFormula), cs[k]? = some c → ∃ f, fs[k]? = some f ∧ QCBFQCSPMatch sig B c f := by
  intro cs
  induction cs with
  | nil =>
    intro fs hm
    cases fs with
    | nil => exact ⟨rfl, fun _ _ hc => by simp at hc⟩
    | cons _ _ => simp [QCBFQCSPMatchList] at hm
  | cons hd tl ih =>
    intro fs hm
    cases fs with
    | nil => simp [QCBFQCSPMatchList] at hm
    | cons f fs' =>
      simp only [QCBFQCSPMatchList] at hm
      obtain ⟨hlen, hget⟩ := ih hm.2
      refine ⟨congrArg Nat.succ hlen, fun k c hc => ?_⟩
      cases k with
      | zero => simp at hc; subst hc; exact ⟨f, rfl, hm.1⟩
      | succ k => simp only [List.getElem?_cons_succ] at hc ⊢; exact hget k c hc

/-- `QCBFQCSPMatch` is preserved along any `TreePath`. -/
theorem match_subformulaAtPath {sig : QCSignature} {B : QCStructure sig} :
    ∀ (p : TreePath) (ψ : QCBFFormula) (φ : QCFormula),
      QCBFQCSPMatch sig B ψ φ → QCBFQCSPMatch sig B (ψ.subformulaAtPath p) (φ.subformulaAtPath p) := by
  intro p
  induction p with
  | nil => intro ψ φ hm; exact hm
  | cons k rest ih =>
    intro ψ φ hm
    cases ψ with
    | clause c =>
      cases φ <;> simp [QCBFQCSPMatch] at hm
      simp only [QCBFFormula.subformulaAtPath, QCFormula.subformulaAtPath,
        QCBFQCSPMatch, QCBFQCSPMatchList]
    | conj cs =>
      cases φ with
      | conj fs =>
        simp only [QCBFQCSPMatch] at hm
        obtain ⟨hlen, hget⟩ := getElem?_match_of_matchList hm
        simp only [QCBFFormula.subformulaAtPath, QCFormula.subformulaAtPath]
        cases hcs : cs[k]? with
        | none =>
          have hnone : fs[k]? = none := List.getElem?_eq_none (hlen ▸ (List.getElem?_eq_none_iff.mp hcs))
          rw [hnone]
          simp only [QCBFQCSPMatch, QCBFQCSPMatchList]
        | some c =>
          obtain ⟨f, hfs, hcf⟩ := hget k c hcs
          rw [hfs]
          exact ih c f hcf
      | _ => simp [QCBFQCSPMatch] at hm
    | ex x body =>
      cases φ with
      | ex y body' =>
        simp only [QCBFQCSPMatch] at hm
        cases k with
        | zero => exact ih body body' hm.2
        | succ _ =>
          simp only [QCBFFormula.subformulaAtPath, QCFormula.subformulaAtPath,
            QCBFQCSPMatch, QCBFQCSPMatchList]
      | _ => simp [QCBFQCSPMatch] at hm
    | all y body =>
      cases φ with
      | all z body' =>
        simp only [QCBFQCSPMatch] at hm
        cases k with
        | zero => exact ih body body' hm.2
        | succ _ =>
          simp only [QCBFFormula.subformulaAtPath, QCFormula.subformulaAtPath,
            QCBFQCSPMatch, QCBFQCSPMatchList]
      | _ => simp [QCBFQCSPMatch] at hm

/-- Predicate stating that `(φ, sig, B)` is a two-valued QCSP translation of QCBF `ψ`
(`Definition 4.2`). -/
structure IsQCSPTranslation (ψ : QCBFFormula) (φ : QCFormula)
    (sig : QCSignature) (B : QCStructure sig) : Prop where
  -- Every sort in `B` has two-element universe `{0, 1}`.
  domTwo : ∀ s, B.domSize s = 2
  -- Subformula-level semantic and structural alignment.
  structMatch : QCBFQCSPMatch sig B ψ φ

namespace IsQCSPTranslation

/-- Location validity coincides between `ψ` and `φ`. -/
theorem validLoc_iff {ψ : QCBFFormula} {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht : IsQCSPTranslation ψ φ sig B) (i : LocIdx) :
    ψ.ValidLoc i ↔ φ.ValidLoc i := by
  change (1 ≤ i ∧ i ≤ ψ.toShape.nodeCount) ↔ (1 ≤ i ∧ i ≤ φ.nodeCount)
  have hdf := dfsPaths_eq_of_match ψ φ ht.structMatch
  rw [← QCFormula.dfsPaths_length ψ.toShape, ← QCFormula.dfsPaths_length φ, hdf]

/-- `locToPath?` coincides between `ψ` and `φ`. -/
theorem locToPath?_eq {ψ : QCBFFormula} {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht : IsQCSPTranslation ψ φ sig B) (i : LocIdx) :
    ψ.locToPath? i = φ.locToPath? i := by
  unfold QCBFFormula.locToPath? QCFormula.locToPath?
  cases i with
  | zero => rfl
  | succ k => rw [dfsPaths_eq_of_match ψ φ ht.structMatch]

/-- `isParent` coincides between `ψ` and `φ`. -/
theorem isParent_eq {ψ : QCBFFormula} {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht : IsQCSPTranslation ψ φ sig B) (i j : LocIdx) :
    ψ.isParent i j = φ.isParent i j := by
  change ψ.toShape.isParent i j = φ.isParent i j
  unfold QCFormula.isParent
  have hi : ψ.toShape.locToPath? i = φ.locToPath? i := locToPath?_eq ht i
  have hj : ψ.toShape.locToPath? j = φ.locToPath? j := locToPath?_eq ht j
  rw [hi, hj]

/-- Subformulas at the same location match under `QCBFQCSPMatch`. -/
theorem match_subformulaAt {ψ : QCBFFormula} {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht : IsQCSPTranslation ψ φ sig B) (i : LocIdx) :
    QCBFQCSPMatch sig B (ψ.subformulaAt i) (φ.subformulaAt i) := by
  unfold QCBFFormula.subformulaAt QCFormula.subformulaAt
  rw [locToPath?_eq ht i]
  cases φ.locToPath? i with
  | none => simp [QCBFQCSPMatch, QCBFQCSPMatchList]
  | some p => exact match_subformulaAtPath p ψ φ ht.structMatch

/-- Free variables at every location coincide between `ψ` and `φ`. -/
theorem freeVars_subformulaAt_eq {ψ : QCBFFormula} {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht : IsQCSPTranslation ψ φ sig B) (i : LocIdx) :
    (ψ.subformulaAt i).freeVars = (φ.subformulaAt i).freeVars :=
  freeVars_eq_of_match _ _ (match_subformulaAt ht i)

/-- Semantic equivalence (`L1180-1185`): `ψ` evaluates to `true` under `env != 0` iff `φ`
evaluates to `true` under `env` on `B`. -/
theorem evalQCBF_iff_evalQC {ψ : QCBFFormula} {φ : QCFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht : IsQCSPTranslation ψ φ sig B) :
    ∀ env : Nat → Nat, (∀ v, env v < 2) →
      (ψ.evalQCBF (fun v => env v != 0) = true ↔ φ.evalQC sig B env = true) := by
  suffices h : ∀ (ψ' : QCBFFormula) (φ' : QCFormula), QCBFQCSPMatch sig B ψ' φ' →
      ∀ env : Nat → Nat, (∀ v, env v < 2) →
        (ψ'.evalQCBF (fun v => env v != 0) = true ↔ φ'.evalQC sig B env = true) from
    h ψ φ ht.structMatch
  refine QCBFFormula.rec
    (motive_1 := fun ψ' => ∀ φ', QCBFQCSPMatch sig B ψ' φ' →
      ∀ env : Nat → Nat, (∀ v, env v < 2) →
        (ψ'.evalQCBF (fun v => env v != 0) = true ↔ φ'.evalQC sig B env = true))
    (motive_2 := fun cs => ∀ fs, QCBFQCSPMatchList sig B cs fs →
      ∀ env : Nat → Nat, (∀ v, env v < 2) →
        (QCBFFormula.evalQCBFList (fun v => env v != 0) cs = true ↔ QCFormula.evalQCList sig B env fs = true))
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro c φ' hm env henv
    cases φ' with
    | atom r args =>
      simp only [QCBFQCSPMatch] at hm
      simp only [QCBFFormula.evalQCBF, Clause.bEval_toBForm, QCFormula.evalQC]
      exact (hm.2 env fun v _ => henv v).symm
    | _ => simp [QCBFQCSPMatch] at hm
  · intro cs ih φ' hm env henv
    cases φ' with
    | conj fs =>
      simp only [QCBFQCSPMatch] at hm
      exact ih fs hm env henv
    | _ => simp [QCBFQCSPMatch] at hm
  · intro x body ih φ' hm env henv
    cases φ' with
    | ex y body' =>
      simp only [QCBFQCSPMatch] at hm
      rcases hm with ⟨rfl, hb⟩
      have hdom2 : B.domSize (sig.varSort x) = 2 := ht.domTwo _
      simp only [QCBFFormula.evalQCBF, QCFormula.evalQC, hdom2, List.any_eq_true, List.mem_range,
        Bool.or_eq_true]
      have h0 : ∀ v, (fun u => if u == x then 0 else env u) v < 2 := fun v => by
        by_cases hvx : v == x
        · simp [hvx]
        · simp [hvx]; exact henv v
      have h1 : ∀ v, (fun u => if u == x then 1 else env u) v < 2 := fun v => by
        by_cases hvx : v == x
        · simp [hvx]
        · simp [hvx]; exact henv v
      have hfn0 : (fun v => (if v == x then 0 else env v) != 0) =
          (fun v => if v == x then false else env v != 0) := by funext v; split <;> rfl
      have hfn1 : (fun v => (if v == x then 1 else env v) != 0) =
          (fun v => if v == x then true else env v != 0) := by funext v; split <;> rfl
      have ih0 := ih body' hb (fun v => if v == x then 0 else env v) h0
      have ih1 := ih body' hb (fun v => if v == x then 1 else env v) h1
      rw [hfn0] at ih0; rw [hfn1] at ih1
      constructor
      · rintro (hf | ht1)
        · exact ⟨0, by decide, ih0.mp hf⟩
        · exact ⟨1, by decide, ih1.mp ht1⟩
      · rintro ⟨d, hd, hsat⟩
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · exact Or.inl (ih0.mpr hsat)
        · exact Or.inr (ih1.mpr hsat)
    | _ => simp [QCBFQCSPMatch] at hm
  · intro y body ih φ' hm env henv
    cases φ' with
    | all z body' =>
      simp only [QCBFQCSPMatch] at hm
      rcases hm with ⟨rfl, hb⟩
      have hdom2 : B.domSize (sig.varSort y) = 2 := ht.domTwo _
      simp only [QCBFFormula.evalQCBF, QCFormula.evalQC, hdom2, List.all_eq_true, List.mem_range,
        Bool.and_eq_true]
      have h0 : ∀ v, (fun u => if u == y then 0 else env u) v < 2 := fun v => by
        by_cases hvy : v == y
        · simp [hvy]
        · simp [hvy]; exact henv v
      have h1 : ∀ v, (fun u => if u == y then 1 else env u) v < 2 := fun v => by
        by_cases hvy : v == y
        · simp [hvy]
        · simp [hvy]; exact henv v
      have hfn0 : (fun v => (if v == y then 0 else env v) != 0) =
          (fun v => if v == y then false else env v != 0) := by funext v; split <;> rfl
      have hfn1 : (fun v => (if v == y then 1 else env v) != 0) =
          (fun v => if v == y then true else env v != 0) := by funext v; split <;> rfl
      have ih0 := ih body' hb (fun v => if v == y then 0 else env v) h0
      have ih1 := ih body' hb (fun v => if v == y then 1 else env v) h1
      rw [hfn0] at ih0; rw [hfn1] at ih1
      constructor
      · rintro ⟨hf, ht1⟩ d hd
        rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
        · exact ih0.mp hf
        · exact ih1.mp ht1
      · intro h
        exact ⟨ih0.mpr (h 0 (by decide)), ih1.mpr (h 1 (by decide))⟩
    | _ => simp [QCBFQCSPMatch] at hm
  · intro fs hm _ _
    cases fs with
    | nil => simp [QCBFFormula.evalQCBFList, QCFormula.evalQCList]
    | cons _ _ => simp [QCBFQCSPMatchList] at hm
  · intro c cs ihc ihcs fs hm env henv
    cases fs with
    | nil => simp [QCBFQCSPMatchList] at hm
    | cons f fs' =>
      simp only [QCBFQCSPMatchList] at hm
      simp only [QCBFFormula.evalQCBFList, QCFormula.evalQCList, Bool.and_eq_true]
      exact ⟨fun ⟨hc, hcs⟩ => ⟨(ihc f hm.1 env henv).mp hc, (ihcs fs' hm.2 env henv).mp hcs⟩,
        fun ⟨hf, hfs⟩ => ⟨(ihc f hm.1 env henv).mpr hf, (ihcs fs' hm.2 env henv).mpr hfs⟩⟩

end IsQCSPTranslation

/-- Environment built from matching variable and value lists. -/
def envOfZip : List Nat → List Nat → Nat → Nat
  | v :: vs, d :: ds => fun u => if u = v then d else envOfZip vs ds u
  | _, _ => fun _ => 0

private theorem envOfZip_map {vs : List Nat} {env : Nat → Nat} {u : Nat} (hu : u ∈ vs) :
    envOfZip vs (vs.map env) u = env u := by
  induction vs with
  | nil => simp at hu
  | cons v vs ih =>
    simp only [List.map_cons, envOfZip]
    by_cases huv : u = v
    · simp [huv]
    · simp only [huv, ↓reduceIte]
      exact ih ((List.mem_cons.mp hu).resolve_left huv)

mutual
/-- Collects clauses in deterministic DFS order while emitting matching `QCFormula` atoms. -/
def compileQCSP : QCBFFormula → List Clause → (QCFormula × List Clause)
  | .clause c, acc => (.atom acc.length c.dom.elems, acc ++ [c])
  | .conj cs, acc => (.conj (compileQCSPList cs acc).1, (compileQCSPList cs acc).2)
  | .ex x body, acc => (.ex x (compileQCSP body acc).1, (compileQCSP body acc).2)
  | .all y body, acc => (.all y (compileQCSP body acc).1, (compileQCSP body acc).2)

/-- List companion for `compileQCSP`. -/
def compileQCSPList : List QCBFFormula → List Clause → (List QCFormula × List Clause)
  | [], acc => ([], acc)
  | c :: cs, acc =>
    (.cons (compileQCSP c acc).1 (compileQCSPList cs (compileQCSP c acc).2).1,
      (compileQCSPList cs (compileQCSP c acc).2).2)
end

private theorem compileQCSP_prefix_one :
    ∀ ψ acc, ∃ suf, (compileQCSP ψ acc).2 = acc ++ suf := by
  refine QCBFFormula.rec
    (motive_1 := fun ψ => ∀ acc, ∃ suf, (compileQCSP ψ acc).2 = acc ++ suf)
    (motive_2 := fun cs => ∀ acc, ∃ suf, (compileQCSPList cs acc).2 = acc ++ suf)
    (fun c acc => ⟨[c], rfl⟩)
    (fun cs ih acc => ih acc)
    (fun _ body ih acc => ih acc)
    (fun _ body ih acc => ih acc)
    (fun acc => ⟨[], by simp [compileQCSPList]⟩)
    (fun c cs ihc ihcs acc => by
      obtain ⟨s1, hs1⟩ := ihc acc
      obtain ⟨s2, hs2⟩ := ihcs (compileQCSP c acc).2
      refine ⟨s1 ++ s2, ?_⟩
      simp only [compileQCSPList]
      rw [hs2, hs1, List.append_assoc])

private theorem compileQCSP_prefix_list (cs : List QCBFFormula) (acc : List Clause) :
    ∃ suf, (compileQCSPList cs acc).2 = acc ++ suf := by
  induction cs generalizing acc with
  | nil => exact ⟨[], by simp [compileQCSPList]⟩
  | cons c cs ih =>
    obtain ⟨s1, hs1⟩ := compileQCSP_prefix_one c acc
    obtain ⟨s2, hs2⟩ := ih (compileQCSP c acc).2
    refine ⟨s1 ++ s2, ?_⟩
    simp only [compileQCSPList]
    rw [hs2, hs1, List.append_assoc]

private def translationSig (clauses : List Clause) : QCSignature where
  varSort _ := 0
  relArity r :=
    match clauses[r]? with
    | some c => c.dom.elems.map fun _ => 0
    | none => []

private def translationStruct (clauses : List Clause) : QCStructure (translationSig clauses) where
  domSize _ := 2
  domSize_pos _ := by decide
  domBound := 2
  domSize_le _ := Nat.le_refl 2
  relInterp r t :=
    match clauses[r]? with
    | some c =>
      (t.length == c.dom.elems.length) &&
      (t.all fun d => decide (d < 2)) &&
      c.satFn (fun v => envOfZip c.dom.elems t v != 0)
    | none => false

private theorem compileQCSP_matches_one (clauses : List Clause) :
    ∀ ψ acc suf, (compileQCSP ψ acc).2 ++ suf = clauses →
      QCBFQCSPMatch (translationSig clauses) (translationStruct clauses) ψ (compileQCSP ψ acc).1 := by
  refine QCBFFormula.rec
    (motive_1 := fun ψ => ∀ acc suf, (compileQCSP ψ acc).2 ++ suf = clauses →
      QCBFQCSPMatch (translationSig clauses) (translationStruct clauses) ψ (compileQCSP ψ acc).1)
    (motive_2 := fun cs => ∀ acc suf, (compileQCSPList cs acc).2 ++ suf = clauses →
      QCBFQCSPMatchList (translationSig clauses) (translationStruct clauses) cs (compileQCSPList cs acc).1)
    (fun c acc suf hcl => by
      simp only [compileQCSP] at hcl ⊢
      refine ⟨SortedSet.ext fun v => SortedSet.mem_ofList c.dom.elems v, fun env henv => ?_⟩
      have hget : clauses[acc.length]? = some c := by rw [← hcl, List.append_assoc]; simp
      simp only [translationStruct, hget, Bool.and_eq_true, List.length_map, beq_self_eq_true,
        List.all_eq_true, List.mem_map, decide_eq_true_eq, true_and]
      have hbd : ∀ d, (∃ v ∈ c.dom.elems, env v = d) → d < 2 := by
        rintro d ⟨v, hv, rfl⟩; exact henv v hv
      have hcongr : c.satFn (fun v => envOfZip c.dom.elems (c.dom.elems.map env) v != 0) =
          c.satFn (fun v => env v != 0) :=
        Clause.satFn_congr c fun v hv => by rw [envOfZip_map hv]
      rw [hcongr]
      exact ⟨fun h => h.2, fun h => ⟨hbd, h⟩⟩)
    (fun cs ih acc suf hcl => by
      dsimp only [compileQCSP, QCBFQCSPMatch]; exact ih acc suf hcl)
    (fun x body ih acc suf hcl => by
      dsimp only [compileQCSP, QCBFQCSPMatch]; exact ⟨rfl, ih acc suf hcl⟩)
    (fun y body ih acc suf hcl => by
      dsimp only [compileQCSP, QCBFQCSPMatch]; exact ⟨rfl, ih acc suf hcl⟩)
    (fun acc suf _ => by simp only [compileQCSPList, QCBFQCSPMatchList])
    (fun c cs ihc ihcs acc suf hcl => by
      simp only [compileQCSPList] at hcl ⊢
      obtain ⟨s2, hs2⟩ := compileQCSP_prefix_list cs (compileQCSP c acc).2
      have hcl1 : (compileQCSP c acc).2 ++ (s2 ++ suf) = clauses := by
        rw [← hcl, hs2, List.append_assoc]
      exact ⟨ihc acc (s2 ++ suf) hcl1, ihcs _ suf hcl⟩)

private theorem compileQCSP_matches (clauses : List Clause) :
    (∀ ψ acc suf, (compileQCSP ψ acc).2 ++ suf = clauses →
      QCBFQCSPMatch (translationSig clauses) (translationStruct clauses) ψ (compileQCSP ψ acc).1) ∧
    (∀ cs acc suf, (compileQCSPList cs acc).2 ++ suf = clauses →
      QCBFQCSPMatchList (translationSig clauses) (translationStruct clauses) cs (compileQCSPList cs acc).1) :=
  ⟨compileQCSP_matches_one clauses, fun cs => by
    induction cs with
    | nil => intro _ _ _; simp only [compileQCSPList, QCBFQCSPMatchList]
    | cons c cs ih =>
      intro acc suf hcl
      simp only [compileQCSPList] at hcl ⊢
      obtain ⟨s2, hs2⟩ := compileQCSP_prefix_list cs (compileQCSP c acc).2
      have hcl1 : (compileQCSP c acc).2 ++ (s2 ++ suf) = clauses := by
        rw [← hcl, hs2, List.append_assoc]
      exact ⟨compileQCSP_matches_one clauses c acc (s2 ++ suf) hcl1, ih _ suf hcl⟩⟩

/-- Canonical two-valued QCSP translation `(φ, sig, B)` for any `QCBFFormula` `ψ`. -/
def QCBFFormula.toQCSP (ψ : QCBFFormula) :
    Σ sig : QCSignature, (QCStructure sig × QCFormula) :=
  let res := compileQCSP ψ []
  ⟨translationSig res.2, translationStruct res.2, res.1⟩

/-- The canonical translation satisfies `IsQCSPTranslation`. -/
theorem QCBFFormula.isQCSPTranslation_toQCSP (ψ : QCBFFormula) :
    IsQCSPTranslation ψ (ψ.toQCSP).2.2 (ψ.toQCSP).1 (ψ.toQCSP).2.1 :=
  { domTwo := fun _ => rfl
    structMatch := (compileQCSP_matches (compileQCSP ψ []).2).1 ψ [] [] (by simp) }

/-! ## Section 3: Clause Judgement Proof System (`Definition 4.1`) -/

/-- A clause judgement `(i, α)` associating a DFS location `i` with clause `α`. -/
structure ClauseJudgement where
  -- DFS subformula index `i ∈ I_ψ`.
  loc : LocIdx
  -- Propositional clause `α` with `vars(α) ⊆ free(ψ(i))`.
  clause : Clause
  deriving DecidableEq, Repr

/-- Well-formedness of a clause judgement `(i, α)` on `ψ`: `i ∈ I_ψ` and `vars(α) ⊆ free(ψ(i))`. -/
def ClauseJudgement.Valid (ψ : QCBFFormula) (j : ClauseJudgement) : Prop :=
  ψ.ValidLoc j.loc ∧ j.clause.dom.subset (ψ.subformulaAt j.loc).freeVars

/-- Width `|vars(α)|` of a clause judgement. -/
def ClauseJudgement.width (j : ClauseJudgement) : Nat := j.clause.dom.card

/-- Single derivation step predicate for the clause judgement proof system (`Definition 4.1`). -/
inductive ClauseValidStep (ψ : QCBFFormula) (prev : List ClauseJudgement) : ClauseJudgement → Prop where
  -- `(clause)`: leaf clause `ψ(i) = α`.
  | clause (i : LocIdx) (c : Clause)
      (hi : ψ.ValidLoc i)
      (hsub : ψ.subformulaAt i = .clause c) :
      ClauseValidStep ψ prev ⟨i, c⟩
  -- `(resolve)`: non-tautological resolvent of two prior clauses at the same location `i`.
  | resolve (i : LocIdx) (j₁ j₂ : ClauseJudgement) (v : Nat) (γ : Clause)
      (hj₁ : j₁ ∈ prev) (hj₂ : j₂ ∈ prev)
      (hloc₁ : j₁.loc = i) (hloc₂ : j₂.loc = i)
      (hres : Clause.resolveOn? j₁.clause j₂.clause v = some γ) :
      ClauseValidStep ψ prev ⟨i, γ⟩
  -- `(upward flow)`: propagate `α` from child `j₀.loc` to parent `i` preserving `vars(α) ⊆ free(ψ(i))`.
  | upwardFlow (i : LocIdx) (j₀ : ClauseJudgement)
      (hj₀ : j₀ ∈ prev)
      (hpar : ψ.isParent i j₀.loc = true)
      (hsub : j₀.clause.dom.subset (ψ.subformulaAt i).freeVars) :
      ClauseValidStep ψ prev ⟨i, j₀.clause⟩
  -- `(∀-removal)`: remove `y` and `¬y` when moving from child `j₀.loc` to `ψ(i) = ∀ y ψ(j₀.loc)`.
  | univElim (i y : Nat) (body : QCBFFormula) (j₀ : ClauseJudgement)
      (hj₀ : j₀ ∈ prev)
      (hpar : ψ.isParent i j₀.loc = true)
      (hall : ψ.subformulaAt i = .all y body) :
      ClauseValidStep ψ prev ⟨i, j₀.clause.erase y⟩
  -- `(downward flow)`: propagate `α` from parent `j₀.loc` to child `jloc`.
  | downwardFlow (jloc : LocIdx) (j₀ : ClauseJudgement)
      (hj₀ : j₀ ∈ prev)
      (hpar : ψ.isParent j₀.loc jloc = true)
      (hsub : j₀.clause.dom.subset (ψ.subformulaAt jloc).freeVars) :
      ClauseValidStep ψ prev ⟨jloc, j₀.clause⟩

/-- Valid clause judgement proof predicate: every step is derived from prior judgements. -/
def IsClauseJudgementProof (ψ : QCBFFormula) (P : List ClauseJudgement) : Prop :=
  ∀ idx, (hlt : idx < P.length) → ClauseValidStep ψ (P.take idx) (P[idx]'hlt)

/-- Clause judgement proof width: maximum clause size across all judgements. -/
def clauseProofWidth (P : List ClauseJudgement) : Nat :=
  P.foldl (fun acc j => max acc j.clause.dom.card) 0

private theorem clauseProofWidth_foldl_eq (l : List ClauseJudgement) (init : Nat) :
    l.foldl (fun acc j => max acc j.clause.dom.card) init = max init (clauseProofWidth l) := by
  have hgen : ∀ (q : List ClauseJudgement) (a b : Nat),
      q.foldl (fun m j => max m j.clause.dom.card) (max a b) =
        max a (q.foldl (fun m j => max m j.clause.dom.card) b) := by
    intro q
    induction q with
    | nil => intro _ _; rfl
    | cons x _ ih => intro a b; simp only [List.foldl_cons, Nat.max_assoc]; exact ih a (max b x.clause.dom.card)
  simp only [clauseProofWidth]
  simpa [Nat.max_zero] using hgen l init 0

/-- Width bound for any element of a clause judgement list. -/
theorem mem_clauseProofWidth_ge {P : List ClauseJudgement} {j : ClauseJudgement} (hj : j ∈ P) :
    j.clause.dom.card ≤ clauseProofWidth P := by
  induction P with
  | nil => simp at hj
  | cons a as ih =>
    simp only [clauseProofWidth, List.foldl_cons] at ih ⊢
    rw [clauseProofWidth_foldl_eq as (max 0 a.clause.dom.card), Nat.zero_max]
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hj') (Nat.le_max_right _ _)

/-- Width of `P₁ ++ P₂` equals `max (clauseProofWidth P₁) (clauseProofWidth P₂)`. -/
theorem clauseProofWidth_append (P₁ P₂ : List ClauseJudgement) :
    clauseProofWidth (P₁ ++ P₂) = max (clauseProofWidth P₁) (clauseProofWidth P₂) := by
  unfold clauseProofWidth
  rw [List.foldl_append]
  exact clauseProofWidth_foldl_eq P₂ _

/-- `ClauseValidStep` is monotone under extending the prefix proof. -/
theorem ClauseValidStep.mono {ψ : QCBFFormula} {P₁ P₂ : List ClauseJudgement} {j : ClauseJudgement}
    (hsub : ∀ x ∈ P₁, x ∈ P₂) (hs : ClauseValidStep ψ P₁ j) : ClauseValidStep ψ P₂ j := by
  cases hs with
  | clause i c hi hsubc => exact .clause i c hi hsubc
  | resolve i j₁ j₂ v γ hj₁ hj₂ hloc₁ hloc₂ hres =>
    exact .resolve i j₁ j₂ v γ (hsub _ hj₁) (hsub _ hj₂) hloc₁ hloc₂ hres
  | upwardFlow i j₀ hj₀ hpar hsubv => exact .upwardFlow i j₀ (hsub _ hj₀) hpar hsubv
  | univElim i y body j₀ hj₀ hpar hall => exact .univElim i y body j₀ (hsub _ hj₀) hpar hall
  | downwardFlow jloc j₀ hj₀ hpar hsubv => exact .downwardFlow jloc j₀ (hsub _ hj₀) hpar hsubv

/-- Empty list is a valid clause judgement proof. -/
theorem isClauseJudgementProof_nil (ψ : QCBFFormula) : IsClauseJudgementProof ψ [] :=
  fun _ h => by simp at h

/-- Appending a single valid step preserves `IsClauseJudgementProof`. -/
theorem isClauseJudgementProof_snoc {ψ : QCBFFormula} {P : List ClauseJudgement}
    {j : ClauseJudgement} (hP : IsClauseJudgementProof ψ P)
    (hj : ClauseValidStep ψ P j) : IsClauseJudgementProof ψ (P ++ [j]) := by
  intro idx hlt
  simp only [List.length_append, List.length_singleton] at hlt
  by_cases hlast : idx = P.length
  · subst hlast; simpa using hj
  · have hlt' : idx < P.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) hlast
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt'), List.getElem_append_left hlt']
    exact hP idx hlt'

/-- Appending a batch of steps derived from `P` preserves `IsClauseJudgementProof`. -/
theorem isClauseJudgementProof_append_batch {ψ : QCBFFormula} {P delta : List ClauseJudgement}
    (hP : IsClauseJudgementProof ψ P)
    (hdelta : ∀ j ∈ delta, ClauseValidStep ψ P j) :
    IsClauseJudgementProof ψ (P ++ delta) := by
  have hgen : ∀ l₁ l₂, IsClauseJudgementProof ψ l₁ →
      (∀ x ∈ l₂, ClauseValidStep ψ l₁ x) → IsClauseJudgementProof ψ (l₁ ++ l₂) := by
    intro l₁ l₂
    induction l₂ generalizing l₁ with
    | nil => intro h _; simpa using h
    | cons a as ih =>
      intro hl₁ hl₂
      have ha : ClauseValidStep ψ l₁ a := hl₂ a List.mem_cons_self
      have h1 : IsClauseJudgementProof ψ (l₁ ++ [a]) := isClauseJudgementProof_snoc hl₁ ha
      have h2 : ∀ x ∈ as, ClauseValidStep ψ (l₁ ++ [a]) x := fun x hx =>
        (hl₂ x (List.mem_cons_of_mem a hx)).mono fun y hy => List.mem_append_left [a] hy
      simpa [List.append_assoc] using ih (l₁ ++ [a]) h1 h2
  exact hgen P delta hP hdelta

/-- Concatenating two clause judgement proofs preserves `IsClauseJudgementProof`. -/
theorem isClauseJudgementProof_append {ψ : QCBFFormula} {P₁ P₂ : List ClauseJudgement}
    (h₁ : IsClauseJudgementProof ψ P₁) (h₂ : IsClauseJudgementProof ψ P₂) :
    IsClauseJudgementProof ψ (P₁ ++ P₂) := by
  intro idx hlt; simp only [List.length_append] at hlt
  by_cases hleft : idx < P₁.length
  · rw [List.take_append_of_le_length (Nat.le_of_lt hleft), List.getElem_append_left hleft]
    exact h₁ idx hleft
  · have hge : P₁.length ≤ idx := Nat.not_lt.mp hleft
    rw [List.take_append, List.take_of_length_le hge, List.getElem_append_right hge]
    exact (h₂ (idx - P₁.length) (by omega)).mono fun _ hx => List.mem_append_right P₁ hx

/-- Prefix invariance of `IsClauseJudgementProof`. -/
theorem isClauseJudgementProof_take {ψ : QCBFFormula} {P : List ClauseJudgement}
    (hP : IsClauseJudgementProof ψ P) (n : Nat) :
    IsClauseJudgementProof ψ (P.take n) := by
  intro idx hlt; rw [List.length_take] at hlt; have hlen := Nat.lt_min.mp hlt
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlen.1), List.getElem_take]
  exact hP idx hlen.2

/-- Every judgement in a valid clause judgement proof satisfies `ClauseJudgement.Valid`. -/
theorem valid_of_isClauseJudgementProof {ψ : QCBFFormula} {P : List ClauseJudgement}
    (hP : IsClauseJudgementProof ψ P) : ∀ j ∈ P, j.Valid ψ := by
  have hlen : ∀ (n : Nat), n ≤ P.length → ∀ j ∈ P.take n, j.Valid ψ := by
    intro n
    induction n with
    | zero => intro _ _ h; simp at h
    | succ n ih =>
      intro hn j hj
      have hlt : n < P.length := hn
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.mem_append, List.mem_singleton] at hj
      rcases hj with hj_prev | hjeq
      · exact ih (Nat.le_of_lt hlt) j hj_prev
      · have ih_prev := ih (Nat.le_of_lt hlt)
        have hstep : ClauseValidStep ψ (P.take n) j := hjeq ▸ hP n hlt
        cases hstep with
        | clause i c hi hsubc =>
          refine ⟨hi, ?_⟩
          have hfv : (ψ.subformulaAt i).freeVars = c.dom := by
            rw [hsubc, QCBFFormula.freeVars_clause]
          rw [hfv]; exact SortedSet.subset_refl _
        | resolve i j₁ j₂ v γ hj₁ hj₂ hloc₁ hloc₂ hres =>
          obtain ⟨hvl₁, hsub₁⟩ := ih_prev j₁ hj₁
          obtain ⟨_, hsub₂⟩ := ih_prev j₂ hj₂
          refine ⟨hloc₁ ▸ hvl₁, ?_⟩
          intro u hu
          rw [Clause.dom_of_resolveOn? hres, SortedSet.mem_union,
            SortedSet.mem_erase, SortedSet.mem_erase] at hu
          rcases hu with ⟨_, hu₁⟩ | ⟨_, hu₂⟩
          · exact hloc₁ ▸ hsub₁ u hu₁
          · exact hloc₂ ▸ hsub₂ u hu₂
        | upwardFlow i j₀ _ hpar hsubv =>
          exact ⟨(QCBFFormula.validLoc_of_isParent hpar).1, hsubv⟩
        | univElim i y body j₀ hj₀ hpar hall =>
          have hvl : ψ.ValidLoc i := (QCBFFormula.validLoc_of_isParent hpar).1
          obtain ⟨_, hsub₀⟩ := ih_prev j₀ hj₀
          refine ⟨hvl, ?_⟩
          rw [QCBFFormula.freeVars_all_child hpar hall]
          intro u hu
          rw [SortedMap.dom_erase, SortedSet.mem_erase] at hu
          rw [SortedSet.mem_erase]
          exact ⟨hu.1, hsub₀ u hu.2⟩
        | downwardFlow jloc j₀ _ hpar hsubv =>
          exact ⟨(QCBFFormula.validLoc_of_isParent hpar).2, hsubv⟩
  simpa [List.take_length] using hlen P.length (Nat.le_refl P.length)

/-- Derivable clause judgement predicate on `ψ`. -/
def ClauseDerivable (ψ : QCBFFormula) (j : ClauseJudgement) : Prop :=
  ∃ P : List ClauseJudgement, IsClauseJudgementProof ψ P ∧ j ∈ P

/-- Bounded-width derivable clause judgement predicate on `ψ`. -/
def ClauseDerivableInWidth (ψ : QCBFFormula) (w : Nat) (j : ClauseJudgement) : Prop :=
  ∃ P : List ClauseJudgement, IsClauseJudgementProof ψ P ∧ clauseProofWidth P ≤ w ∧ j ∈ P

/-! ## Section 4: `Theorem A.1`, Repaired `Theorem A.2` (`s · 3^w`), and `Theorem 4.3` -/

/-- Constraint entailment invariant for `Theorem A.1`: every valid tuple in `F` satisfies `α`. -/
def ConstraintEntailsClause (sig : QCSignature) (B : QCStructure sig)
    (Q : List Judgement) (i : LocIdx) (α : Clause) : Prop :=
  ∃ F : AssignSet, ⟨i, α.dom, F⟩ ∈ Q ∧
    ∀ f ∈ F, Assign.Valid sig B α.dom f ∧ α.satFn (fun v => f.eval v != 0) = true

/-- Helper: if every `f ∈ F` satisfies `α`, then `α.falsifyingAssign ∉ F`. -/
theorem falsifyingAssign_not_mem_of_entails {sig : QCSignature} {B : QCStructure sig}
    {F : AssignSet} {α : Clause}
    (h : ∀ f ∈ F, Assign.Valid sig B α.dom f ∧ α.satFn (fun v => f.eval v != 0) = true) :
    ¬ (α.falsifyingAssign ∈ F) := by
  intro hm
  have hsat := (h _ hm).2
  rw [Clause.satFn_falsifyingAssign] at hsat
  exact Bool.false_ne_true hsat

/-- Theorem A.1 (`L1872-1888`): Every clause judgement proof `P` of length `s` and width `w`
translates to a constraint judgement proof `Q` of `(φ, sig, B)` of length `≤ 2s` and width `≤ w + 1`
preserving clause entailment (and handling both vacuous and non-vacuous `(∀-removal)` cleanly). -/
theorem thmA1_clauseProof_to_constraintProof {ψ : QCBFFormula} {φ : QCFormula}
    {sig : QCSignature} {B : QCStructure sig} (ht : IsQCSPTranslation ψ φ sig B) :
    ∀ {P : List ClauseJudgement}, IsClauseJudgementProof ψ P →
      ∃ Q : List Judgement, IsJudgementProof φ sig B Q ∧
        Q.length ≤ 2 * P.length ∧ proofWidth Q ≤ clauseProofWidth P + 1 ∧
        ∀ j ∈ P, ConstraintEntailsClause sig B Q j.loc j.clause := by
  intro P hP
  let w := clauseProofWidth P
  have hv_all := valid_of_isClauseJudgementProof hP
  suffices h : ∀ (n : Nat), n ≤ P.length →
      ∃ Q : List Judgement, IsJudgementProof φ sig B Q ∧
        Q.length ≤ 2 * n ∧ proofWidth Q ≤ w + 1 ∧
        ∀ j ∈ P.take n, ConstraintEntailsClause sig B Q j.loc j.clause by
    simpa [List.take_length] using h P.length (Nat.le_refl P.length)
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[], isJudgementProof_nil φ sig B, by simp, by simp [proofWidth], fun _ h => by simp at h⟩
  | succ n ih =>
    intro hn
    have hlt : n < P.length := hn
    obtain ⟨Q, hQ, hlen, hwid, hent⟩ := ih (Nat.le_of_lt hlt)
    have hstep : ClauseValidStep ψ (P.take n) (P[n]'hlt) := hP n hlt
    have hj_card : (P[n]'hlt).clause.dom.card ≤ w := mem_clauseProofWidth_ge (List.getElem_mem hlt)
    have htake : P.take (n + 1) = P.take n ++ [P[n]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    generalize (P[n]'hlt) = j at hstep hj_card htake
    have hv_prev : ∀ x ∈ P.take n, x.Valid ψ := fun x hx => hv_all x (List.mem_of_mem_take hx)
    cases hstep with
    | clause i c hi hsubc =>
      have hm := ht.match_subformulaAt i
      rw [hsubc] at hm
      cases φi : φ.subformulaAt i with
      | atom r args =>
        rw [φi] at hm
        simp only [QCBFQCSPMatch] at hm
        obtain ⟨hdom, hinterp⟩ := hm
        let J : Judgement := ⟨i, c.dom, atomConstraint sig B r args⟩
        have hstepJ : ValidStep φ sig B Q J := by
          have hs := ValidStep.atom (φ := φ) (sig := sig) (B := B) (prev := Q) i r args
            ((ht.validLoc_iff i).mp hi) φi
          simpa [J, hdom] using hs
        refine ⟨Q ++ [J], isJudgementProof_snoc hQ hstepJ, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [proofWidth_append, Nat.max_le]
          refine ⟨hwid, ?_⟩
          have : proofWidth [J] = c.dom.card := by simp [proofWidth, J]
          rw [this]; exact Nat.le_trans hj_card (Nat.le_add_right _ 1)
        · intro x hx
          rw [htake, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · obtain ⟨F, hFQ, hF⟩ := hent x hx'
            exact ⟨F, List.mem_append_left [J] hFQ, hF⟩
          · refine ⟨atomConstraint sig B r args, List.mem_append_right Q (List.mem_singleton_self _), ?_⟩
            intro f hf
            rw [mem_atomConstraint] at hf
            have hvf : Assign.Valid sig B c.dom f := by simpa [hdom] using hf.1
            have hlt2 : ∀ v ∈ c.dom, f.eval v < 2 := fun v _ => by
              have := Assign.valid_toEnv hvf v; rw [ht.domTwo] at this; exact this
            exact ⟨hvf, (hinterp f.eval hlt2).mp hf.2⟩
      | conj _ => rw [φi] at hm; simp [QCBFQCSPMatch] at hm
      | ex _ _ => rw [φi] at hm; simp [QCBFQCSPMatch] at hm
      | all _ _ => rw [φi] at hm; simp [QCBFQCSPMatch] at hm
    | resolve i j₁ j₂ v γ hj₁ hj₂ hloc₁ hloc₂ hres =>
      obtain ⟨F₁, hF₁Q, hF₁⟩ := hent j₁ hj₁
      obtain ⟨F₂, hF₂Q, hF₂⟩ := hent j₂ hj₂
      rw [hloc₁] at hF₁Q
      rw [hloc₂] at hF₂Q
      let J₁ : Judgement := ⟨i, j₁.clause.dom.union j₂.clause.dom,
        joinConstraint sig B j₁.clause.dom j₂.clause.dom F₁ F₂⟩
      let J₂ : Judgement := ⟨i, γ.dom, projConstraint sig B γ.dom J₁.tuples⟩
      have hstep₁ : ValidStep φ sig B Q J₁ :=
        ValidStep.join ⟨i, j₁.clause.dom, F₁⟩ ⟨i, j₂.clause.dom, F₂⟩ hF₁Q hF₂Q rfl
      have hsub_union : γ.dom.subset (j₁.clause.dom.union j₂.clause.dom) := by
        intro u hu
        rw [Clause.dom_of_resolveOn? hres, SortedSet.mem_union,
          SortedSet.mem_erase, SortedSet.mem_erase] at hu
        rw [SortedSet.mem_union]
        exact hu.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
      have hstep₂ : ValidStep φ sig B (Q ++ [J₁]) J₂ :=
        ValidStep.proj J₁ γ.dom (List.mem_append_right Q (List.mem_singleton_self _)) hsub_union
      have hQ' : IsJudgementProof φ sig B (Q ++ [J₁, J₂]) := by
        have h1 := isJudgementProof_snoc (isJudgementProof_snoc hQ hstep₁) hstep₂
        simpa [List.append_assoc] using h1
      have hwγ : γ.dom.card ≤ w := hj_card
      have hw_join : (j₁.clause.dom.union j₂.clause.dom).card ≤ γ.dom.card + 1 := by
        have hle := SortedSet.card_le_of_subset (Clause.dom_union_subset_insert_of_resolveOn? hres)
        have hcard_ins : (γ.dom.insert v).card ≤ γ.dom.card + 1 := by
          have hv_mem : v ∈ γ.dom.insert v := (SortedSet.mem_insert v v γ.dom).mpr (Or.inl rfl)
          have hce := SortedSet.card_erase_of_mem hv_mem
          have hsub_er : ((γ.dom.insert v).erase v).subset γ.dom := by
            intro u hu
            rw [SortedSet.mem_erase, SortedSet.mem_insert] at hu
            exact hu.2.resolve_left hu.1
          have hle_er := SortedSet.card_le_of_subset hsub_er
          omega
        exact Nat.le_trans hle hcard_ins
      refine ⟨Q ++ [J₁, J₂], hQ', ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [proofWidth_append, Nat.max_le]
        refine ⟨hwid, ?_⟩
        have hw12 : proofWidth [J₁, J₂] = max J₁.vars.card J₂.vars.card := by
          simp [proofWidth]
        rw [hw12, Nat.max_le]
        exact ⟨by dsimp [J₁]; omega, by dsimp [J₂]; omega⟩
      · intro x hx
        rw [htake, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · obtain ⟨F, hFQ, hF⟩ := hent x hx'
          exact ⟨F, List.mem_append_left [J₁, J₂] hFQ, hF⟩
        · refine ⟨J₂.tuples, List.mem_append_right Q (by simp [J₂]), ?_⟩
          intro f hf
          rw [mem_projConstraint] at hf
          obtain ⟨hvf, g, hg_join, rfl⟩ := hf
          have hg' := mem_joinConstraint.mp hg_join
          have hs₁ := (hF₁ _ hg'.2.1).2
          have hs₂ := (hF₂ _ hg'.2.2).2
          have hgγ : γ.satFn (fun u => g.eval u != 0) = true := by
            have h1' : j₁.clause.satFn (fun u => g.eval u != 0) = true := by
              rw [Clause.satFn_congr j₁.clause (fun u hu => by
                change (SortedMap.evalNat (g.restrict j₁.clause.dom) u != 0) = (SortedMap.evalNat g u != 0)
                rw [SortedMap.evalNat_restrict_of_mem hu])] at hs₁
              exact hs₁
            have h2' : j₂.clause.satFn (fun u => g.eval u != 0) = true := by
              rw [Clause.satFn_congr j₂.clause (fun u hu => by
                change (SortedMap.evalNat (g.restrict j₂.clause.dom) u != 0) = (SortedMap.evalNat g u != 0)
                rw [SortedMap.evalNat_restrict_of_mem hu])] at hs₂
              exact hs₂
            exact Clause.resolveOn_sound hres h1' h2'
          refine ⟨hvf, ?_⟩
          rw [Clause.satFn_congr γ (fun u hu => by
            change (SortedMap.evalNat (g.restrict γ.dom) u != 0) = (SortedMap.evalNat g u != 0)
            rw [SortedMap.evalNat_restrict_of_mem hu])]
          exact hgγ
    | upwardFlow i j₀ hj₀ hpar hsubv =>
      obtain ⟨F₀, hF₀Q, hF₀⟩ := hent j₀ hj₀
      let J : Judgement := ⟨i, j₀.clause.dom, F₀⟩
      have hpar' : φ.isParent i j₀.loc = true := by rw [← ht.isParent_eq]; exact hpar
      have hsubv' : j₀.clause.dom.subset (φ.subformulaAt i).freeVars := by
        rw [← ht.freeVars_subformulaAt_eq]; exact hsubv
      have hstepJ : ValidStep φ sig B Q J :=
        ValidStep.upwardFlow i ⟨j₀.loc, j₀.clause.dom, F₀⟩ hF₀Q hpar' hsubv'
      refine ⟨Q ++ [J], isJudgementProof_snoc hQ hstepJ, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [proofWidth_append, Nat.max_le]
        exact ⟨hwid, by
          have : proofWidth [J] = j₀.clause.dom.card := by simp [proofWidth, J]
          rw [this]; exact Nat.le_trans hj_card (Nat.le_add_right _ 1)⟩
      · intro x hx
        rw [htake, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · obtain ⟨F, hFQ, hF⟩ := hent x hx'
          exact ⟨F, List.mem_append_left [J] hFQ, hF⟩
        · exact ⟨F₀, List.mem_append_right Q (List.mem_singleton_self _), hF₀⟩
    | univElim i y body j₀ hj₀ hpar hall =>
      obtain ⟨F₀, hF₀Q, hF₀⟩ := hent j₀ hj₀
      by_cases hy : y ∈ j₀.clause.dom
      · have hm := ht.match_subformulaAt i
        rw [hall] at hm
        cases φi : φ.subformulaAt i with
        | all z body' =>
          rw [φi] at hm
          simp only [QCBFQCSPMatch] at hm
          rcases hm with ⟨rfl, _⟩
          have hpar' : φ.isParent i j₀.loc = true := by rw [← ht.isParent_eq]; exact hpar
          let J : Judgement :=
            ⟨i, (j₀.clause.erase y).dom, univElimConstraint sig B y j₀.clause.dom F₀⟩
          have hstepJ : ValidStep φ sig B Q J := by
            have hs := ValidStep.univElim (φ := φ) (sig := sig) (B := B) (prev := Q)
              i y body' ⟨j₀.loc, j₀.clause.dom, F₀⟩ hF₀Q hpar' φi hy
            simpa [J, SortedMap.dom_erase] using hs
          refine ⟨Q ++ [J], isJudgementProof_snoc hQ hstepJ, ?_, ?_, ?_⟩
          · simp only [List.length_append, List.length_singleton]; omega
          · rw [proofWidth_append, Nat.max_le]
            exact ⟨hwid, by
              have : proofWidth [J] = (j₀.clause.erase y).dom.card := by simp [proofWidth, J]
              rw [this]; exact Nat.le_trans hj_card (Nat.le_add_right _ 1)⟩
          · intro x hx
            rw [htake, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx' | rfl
            · obtain ⟨F, hFQ, hF⟩ := hent x hx'
              exact ⟨F, List.mem_append_left [J] hFQ, hF⟩
            · refine ⟨J.tuples, List.mem_append_right Q (List.mem_singleton_self _), ?_⟩
              intro f hf
              rw [mem_univElimConstraint] at hf
              have hvf : Assign.Valid sig B (j₀.clause.erase y).dom f := by
                simpa [SortedMap.dom_erase] using hf.1
              refine ⟨hvf, ?_⟩
              let dBad : Nat := if j₀.clause.lookup? y == some true then 0 else 1
              have hdBad : dBad < B.domSize (sig.varSort y) := by
                rw [ht.domTwo]; dsimp only [dBad]; split <;> decide
              have hsat := (hF₀ _ (hf.2 dBad hdBad)).2
              obtain ⟨u, b, hlu, hru⟩ := (Clause.satFn_eq_true_iff j₀.clause _).mp hsat
              have huy : u ≠ y := by
                intro heq; subst heq
                dsimp only [Assign.eval] at hru
                rw [SortedMap.evalNat_insert] at hru
                simp only [↓reduceIte] at hru
                dsimp only [dBad] at hru
                rw [hlu] at hru
                cases b <;> simp at hru
              dsimp only [Assign.eval] at hru
              rw [SortedMap.evalNat_insert] at hru
              simp only [huy, ↓reduceIte] at hru
              exact (Clause.satFn_eq_true_iff (j₀.clause.erase y) _).mpr
                ⟨u, b, by rw [SortedMap.lookup_erase_of_ne huy, hlu], hru⟩
        | atom _ _ => rw [φi] at hm; simp [QCBFQCSPMatch] at hm
        | conj _ => rw [φi] at hm; simp [QCBFQCSPMatch] at hm
        | ex _ _ => rw [φi] at hm; simp [QCBFQCSPMatch] at hm
      · have herase : j₀.clause.erase y = j₀.clause := by
          refine SortedMap.ext (SortedSet.ext fun u => ?_) fun u hu => ?_
          · rw [SortedMap.dom_erase, SortedSet.mem_erase]
            exact ⟨(·.2), fun h => ⟨fun heq => hy (heq ▸ h), h⟩⟩
          · rw [SortedMap.dom_erase, SortedSet.mem_erase] at hu
            exact SortedMap.lookup_erase_of_ne hu.1
        have hpar' : φ.isParent i j₀.loc = true := by rw [← ht.isParent_eq]; exact hpar
        have hsub₀ := (hv_prev j₀ hj₀).2
        have hsubv' : j₀.clause.dom.subset (φ.subformulaAt i).freeVars := by
          rw [← ht.freeVars_subformulaAt_eq, QCBFFormula.freeVars_all_child hpar hall]
          intro u hu
          rw [SortedSet.mem_erase]
          exact ⟨fun heq => hy (heq ▸ hu), hsub₀ u hu⟩
        let J : Judgement := ⟨i, j₀.clause.dom, F₀⟩
        have hstepJ : ValidStep φ sig B Q J :=
          ValidStep.upwardFlow i ⟨j₀.loc, j₀.clause.dom, F₀⟩ hF₀Q hpar' hsubv'
        refine ⟨Q ++ [J], isJudgementProof_snoc hQ hstepJ, ?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_singleton]; omega
        · rw [proofWidth_append, Nat.max_le]
          have hwe : j₀.clause.dom.card = (j₀.clause.erase y).dom.card := by rw [herase]
          exact ⟨hwid, by
            have : proofWidth [J] = j₀.clause.dom.card := by simp [proofWidth, J]
            rw [this, hwe]; exact Nat.le_trans hj_card (Nat.le_add_right _ 1)⟩
        · intro x hx
          rw [htake, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx' | rfl
          · obtain ⟨F, hFQ, hF⟩ := hent x hx'
            exact ⟨F, List.mem_append_left [J] hFQ, hF⟩
          · rw [herase]
            exact ⟨F₀, List.mem_append_right Q (List.mem_singleton_self _), hF₀⟩
    | downwardFlow jloc j₀ hj₀ hpar hsubv =>
      obtain ⟨F₀, hF₀Q, hF₀⟩ := hent j₀ hj₀
      let J : Judgement := ⟨jloc, j₀.clause.dom, F₀⟩
      have hpar' : φ.isParent j₀.loc jloc = true := by rw [← ht.isParent_eq]; exact hpar
      have hsubv' : j₀.clause.dom.subset (φ.subformulaAt jloc).freeVars := by
        rw [← ht.freeVars_subformulaAt_eq]; exact hsubv
      have hstepJ : ValidStep φ sig B Q J :=
        ValidStep.downwardFlow jloc ⟨j₀.loc, j₀.clause.dom, F₀⟩ hF₀Q hpar' hsubv'
      refine ⟨Q ++ [J], isJudgementProof_snoc hQ hstepJ, ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · rw [proofWidth_append, Nat.max_le]
        exact ⟨hwid, by
          have : proofWidth [J] = j₀.clause.dom.card := by simp [proofWidth, J]
          rw [this]; exact Nat.le_trans hj_card (Nat.le_add_right _ 1)⟩
      · intro x hx
        rw [htake, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · obtain ⟨F, hFQ, hF⟩ := hent x hx'
          exact ⟨F, List.mem_append_left [J] hFQ, hF⟩
        · exact ⟨F₀, List.mem_append_right Q (List.mem_singleton_self _), hF₀⟩

/-- Clause entailment invariant for `Theorem A.2`: every valid tuple missing from `F` falsifies
some derived clause `(i, α)` with `vars(α) ⊆ V`. -/
def ClauseEntailsConstraint (sig : QCSignature) (B : QCStructure sig)
    (C : List ClauseJudgement) (i : LocIdx) (V : VarSet) (F : AssignSet) : Prop :=
  ∀ g : Assign, Assign.Valid sig B V g → ¬ (g ∈ F) →
    ∃ α : Clause, ⟨i, α⟩ ∈ C ∧ α.dom.subset V ∧ α.satFn (fun v => g.eval v != 0) = false

/-- Monotonicity of `3 ^ a ≤ 3 ^ b` when `a ≤ b`. -/
private theorem pow_three_le_of_le {a b : Nat} (h : a ≤ b) : 3 ^ a ≤ 3 ^ b :=
  Nat.pow_le_pow_right (by omega) h

/-- Geometric sum helper: `2 * (∑_{j < k} 3^j) + 1 = 3^k`, so `∑_{j < k} 3^j ≤ 3^k`. -/
private def geomSum3 : Nat → Nat
  | 0 => 0
  | k + 1 => geomSum3 k + 3 ^ k

private theorem two_mul_geomSum3_add_one (k : Nat) : 2 * geomSum3 k + 1 = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [geomSum3, Nat.pow_succ]
    omega

private theorem geomSum3_le_pow3 (k : Nat) : geomSum3 k ≤ 3 ^ k := by
  have := two_mul_geomSum3_add_one k
  omega

/-- Generates all resolvents on variable `v` with variables in `U'` from clauses already at
location `i` in `C`, bounded in count by `(allClausesOn U').length = 3 ^ U'.card`. -/
def resolventsOn (C : List ClauseJudgement) (i : LocIdx) (v : Nat) (U' : VarSet) :
    List ClauseJudgement :=
  ((Clause.allClausesOn U').filter fun α =>
    C.any fun j₁ =>
      C.any fun j₂ =>
        decide (j₁.loc = i) && decide (j₂.loc = i) &&
          (Clause.resolveOn? j₁.clause j₂.clause v == some α)).map fun α => ⟨i, α⟩

private theorem length_resolventsOn_le (C : List ClauseJudgement) (i : LocIdx) (v : Nat) (U' : VarSet) :
    (resolventsOn C i v U').length ≤ 3 ^ U'.card := by
  unfold resolventsOn
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (Clause.length_allClausesOn U'))

private theorem resolventsOn_valid_steps {ψ : QCBFFormula} (C : List ClauseJudgement)
    (i : LocIdx) (v : Nat) (U' : VarSet) :
    ∀ j ∈ resolventsOn C i v U', ClauseValidStep ψ C j := by
  intro j hj
  unfold resolventsOn at hj
  rw [List.mem_map] at hj
  obtain ⟨α, hfilt, rfl⟩ := hj
  rw [List.mem_filter] at hfilt
  obtain ⟨_, hany⟩ := hfilt
  rw [List.any_eq_true] at hany
  obtain ⟨j₁, hj₁C, hany₂⟩ := hany
  rw [List.any_eq_true] at hany₂
  obtain ⟨j₂, hj₂C, hcond⟩ := hany₂
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
  exact .resolve i j₁ j₂ v α hj₁C hj₂C hcond.1.1 hcond.1.2 hcond.2

private theorem resolventsOn_width_le (C : List ClauseJudgement) (i : LocIdx) (v : Nat)
    (U' : VarSet) : ∀ j ∈ resolventsOn C i v U', j.clause.dom.card ≤ U'.card := by
  intro j hj
  unfold resolventsOn at hj
  rw [List.mem_map] at hj
  obtain ⟨α, hfilt, rfl⟩ := hj
  exact SortedSet.card_le_of_subset
    (Clause.dom_subset_of_mem_allClausesOn (List.mem_filter.mp hfilt).1)

private theorem mem_resolventsOn_of_witness {C : List ClauseJudgement} {i : LocIdx} {v : Nat}
    {U' : VarSet} {j₁ j₂ : ClauseJudgement} {α : Clause}
    (hj₁ : j₁ ∈ C) (hj₂ : j₂ ∈ C) (hl₁ : j₁.loc = i) (hl₂ : j₂.loc = i)
    (hres : Clause.resolveOn? j₁.clause j₂.clause v = some α) (hsub : α.dom.subset U') :
    ⟨i, α⟩ ∈ resolventsOn C i v U' := by
  unfold resolventsOn
  rw [List.mem_map]
  refine ⟨α, List.mem_filter.mpr ⟨Clause.mem_allClausesOn hsub, ?_⟩, rfl⟩
  rw [List.any_eq_true]
  refine ⟨j₁, hj₁, List.any_eq_true.mpr ⟨j₂, hj₂, ?_⟩⟩
  simp [hl₁, hl₂, hres]

/-- Single variable-elimination resolution step across `{0, 1}` structure (`|V| -> |V \ {v}|`). -/
private theorem resolveStep_one_var {ψ : QCBFFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht2 : ∀ s, B.domSize s = 2) {C : List ClauseJudgement} {i : LocIdx} {V : VarSet} {v : Nat}
    {F : AssignSet} (hC : IsClauseJudgementProof ψ C) (hv : v ∈ V)
    (hent : ClauseEntailsConstraint sig B C i V F) :
    ∃ C' : List ClauseJudgement, IsClauseJudgementProof ψ C' ∧
      (∀ x ∈ C, x ∈ C') ∧
      C'.length ≤ C.length + 3 ^ (V.erase v).card ∧
      clauseProofWidth C' ≤ max (clauseProofWidth C) (V.erase v).card ∧
      ClauseEntailsConstraint sig B C' i (V.erase v) (projConstraint sig B (V.erase v) F) := by
  let U' := V.erase v
  let delta := resolventsOn C i v U'
  refine ⟨C ++ delta, isClauseJudgementProof_append_batch hC (resolventsOn_valid_steps C i v U'),
    fun x hx => List.mem_append_left delta hx, ?_, ?_, ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add_left (length_resolventsOn_le C i v U') C.length
  · rw [clauseProofWidth_append, Nat.max_le]
    refine ⟨Nat.le_max_left _ _, ?_⟩
    unfold clauseProofWidth
    suffices h : ∀ (l : List ClauseJudgement) (acc : Nat),
        (∀ x ∈ l, x.clause.dom.card ≤ U'.card) → acc ≤ max (clauseProofWidth C) U'.card →
        l.foldl (fun a x => max a x.clause.dom.card) acc ≤ max (clauseProofWidth C) U'.card from
      h delta 0 (resolventsOn_width_le C i v U') (Nat.zero_le _)
    intro l
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons a as ih =>
      intro acc hl hacc
      simp only [List.foldl_cons]
      refine ih _ (fun x hx => hl x (List.mem_cons_of_mem a hx)) ?_
      exact Nat.max_le.mpr ⟨hacc, Nat.le_trans (hl a List.mem_cons_self) (Nat.le_max_right _ _)⟩
  · intro g hvg hg_not_proj
    have hvg0 : ∀ d < 2, Assign.Valid sig B V (g.insert v d) := fun d hd => by
      have hins := Assign.valid_insert hvg (v := v) (b := d) (by rw [ht2]; exact hd)
      have hset : U'.insert v = V := SortedSet.insert_erase_of_mem hv
      rwa [hset] at hins
    have hnot_F : ∀ d < 2, ¬ (g.insert v d ∈ F) := by
      intro d hd hm
      apply hg_not_proj
      rw [mem_projConstraint]
      refine ⟨hvg, g.insert v d, hm, ?_⟩
      have hv_not : ¬ (v ∈ U') := fun hm' => ((SortedSet.mem_erase v v V).mp hm').1 rfl
      rw [SortedMap.restrict_insert_of_not_mem hv_not]
      simpa [hvg.1] using g.restrict_self
    obtain ⟨α₀, hα₀C, hsub₀, hfals₀⟩ := hent (g.insert v 0) (hvg0 0 (by decide)) (hnot_F 0 (by decide))
    obtain ⟨α₁, hα₁C, hsub₁, hfals₁⟩ := hent (g.insert v 1) (hvg0 1 (by decide)) (hnot_F 1 (by decide))
    by_cases hv₀ : v ∈ α₀.dom
    · by_cases hv₁ : v ∈ α₁.dom
      · obtain ⟨b₀, hlu₀⟩ := Option.isSome_iff_exists.mp
          ((SortedMap.isSome_lookup_iff_mem_dom α₀ v).mpr hv₀)
        obtain ⟨b₁, hlu₁⟩ := Option.isSome_iff_exists.mp
          ((SortedMap.isSome_lookup_iff_mem_dom α₁ v).mpr hv₁)
        have hb₀ : b₀ = true := by
          have h0 := (Clause.satFn_eq_false_iff α₀ _).mp hfals₀ v b₀ hlu₀
          change (SortedMap.evalNat (g.insert v 0) v != 0) = !b₀ at h0
          rw [SortedMap.evalNat_insert] at h0
          simp only [↓reduceIte] at h0
          cases b₀ <;> simp at h0 <;> rfl
        have hb₁ : b₁ = false := by
          have h1 := (Clause.satFn_eq_false_iff α₁ _).mp hfals₁ v b₁ hlu₁
          change (SortedMap.evalNat (g.insert v 1) v != 0) = !b₁ at h1
          rw [SortedMap.evalNat_insert] at h1
          simp only [↓reduceIte] at h1
          cases b₁ <;> simp at h1 <;> rfl
        subst hb₀; subst hb₁
        have hcompat : (α₀.dom.inter α₁.dom).elems.all
            (fun u => (u == v) || (α₀.lookup? u == α₁.lookup? u)) = true := by
          rw [List.all_eq_true]
          intro u hu
          change u ∈ α₀.dom.inter α₁.dom at hu
          rw [SortedSet.mem_inter] at hu
          by_cases huv : u = v
          · simp [huv]
          · simp only [beq_false_of_ne huv, Bool.false_or, beq_iff_eq]
            obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp
              ((SortedMap.isSome_lookup_iff_mem_dom α₀ u).mpr hu.1)
            obtain ⟨c₁, hc₁⟩ := Option.isSome_iff_exists.mp
              ((SortedMap.isSome_lookup_iff_mem_dom α₁ u).mpr hu.2)
            have hf0 := (Clause.satFn_eq_false_iff α₀ _).mp hfals₀ u c₀ hc₀
            have hf1 := (Clause.satFn_eq_false_iff α₁ _).mp hfals₁ u c₁ hc₁
            change (SortedMap.evalNat (g.insert v 0) u != 0) = !c₀ at hf0
            change (SortedMap.evalNat (g.insert v 1) u != 0) = !c₁ at hf1
            rw [SortedMap.evalNat_insert] at hf0 hf1
            simp only [huv, ↓reduceIte] at hf0 hf1
            rw [hc₀, hc₁]
            cases c₀ <;> cases c₁ <;> simp_all
        have hres : Clause.resolveOn? α₀ α₁ v = some (Clause.merge (α₀.erase v) (α₁.erase v)) := by
          simp [Clause.resolveOn?, hlu₀, hlu₁, hcompat]
        let γ := Clause.merge (α₀.erase v) (α₁.erase v)
        have hγ_sub : γ.dom.subset U' := by
          intro u hu
          rw [Clause.dom_of_resolveOn? hres, SortedSet.mem_union,
            SortedSet.mem_erase, SortedSet.mem_erase] at hu
          rw [SortedSet.mem_erase]
          exact hu.elim (fun h => ⟨h.1, hsub₀ u h.2⟩) (fun h => ⟨h.1, hsub₁ u h.2⟩)
        refine ⟨γ, List.mem_append_right C
            (mem_resolventsOn_of_witness hα₀C hα₁C rfl rfl hres hγ_sub),
          hγ_sub, ?_⟩
        rw [Clause.satFn_eq_false_iff]
        intro u b hlu
        have huγ : u ∈ γ.dom := (SortedMap.isSome_lookup_iff_mem_dom γ u).mp (by simp [hlu])
        have huv : u ≠ v := ((SortedSet.mem_erase v u V).mp (hγ_sub u huγ)).1
        rw [Clause.lookup_merge] at hlu
        split at hlu
        · have hlu' : α₀.lookup? u = some b := by rwa [SortedMap.lookup_erase_of_ne huv] at hlu
          have h0 := (Clause.satFn_eq_false_iff α₀ _).mp hfals₀ u b hlu'
          change (SortedMap.evalNat (g.insert v 0) u != 0) = !b at h0
          rw [SortedMap.evalNat_insert] at h0
          simpa [huv, Assign.eval] using h0
        · have hlu' : α₁.lookup? u = some b := by rwa [SortedMap.lookup_erase_of_ne huv] at hlu
          have h1 := (Clause.satFn_eq_false_iff α₁ _).mp hfals₁ u b hlu'
          change (SortedMap.evalNat (g.insert v 1) u != 0) = !b at h1
          rw [SortedMap.evalNat_insert] at h1
          simpa [huv, Assign.eval] using h1
      · have hsub₁' : α₁.dom.subset U' := fun u hu => by
          rw [SortedSet.mem_erase]
          exact ⟨fun heq => hv₁ (heq ▸ hu), hsub₁ u hu⟩
        refine ⟨α₁, List.mem_append_left delta hα₁C, hsub₁', ?_⟩
        rw [Clause.satFn_congr α₁ fun u hu => by
          have huv : u ≠ v := fun heq => hv₁ (heq ▸ hu)
          change (SortedMap.evalNat (g.insert v 1) u != 0) = (SortedMap.evalNat g u != 0)
          rw [SortedMap.evalNat_insert]; simp [huv]] at hfals₁
        exact hfals₁
    · have hsub₀' : α₀.dom.subset U' := fun u hu => by
        rw [SortedSet.mem_erase]
        exact ⟨fun heq => hv₀ (heq ▸ hu), hsub₀ u hu⟩
      refine ⟨α₀, List.mem_append_left delta hα₀C, hsub₀', ?_⟩
      rw [Clause.satFn_congr α₀ fun u hu => by
        have huv : u ≠ v := fun heq => hv₀ (heq ▸ hu)
        change (SortedMap.evalNat (g.insert v 0) u != 0) = (SortedMap.evalNat g u != 0)
        rw [SortedMap.evalNat_insert]; simp [huv]] at hfals₀
      exact hfals₀

/-- Multi-variable resolution projection loop projecting `V` down to `U ⊆ V` via `|V \ U|` steps,
emitting at most `geomSum3 V.card ≤ 3 ^ V.card` clauses total. -/
private theorem resolveStep_proj_subset {ψ : QCBFFormula} {sig : QCSignature} {B : QCStructure sig}
    (ht2 : ∀ s, B.domSize s = 2) {i : LocIdx} :
    ∀ (vs : List Nat) (U V : VarSet) (F : AssignSet) (C : List ClauseJudgement),
      vs.Nodup → (∀ v ∈ vs, v ∈ V ∧ ¬ (v ∈ U)) →
      (∀ u ∈ V, u ∈ U ∨ u ∈ vs) →
      U.subset V →
      (∀ f ∈ F, Assign.Valid sig B V f) →
      IsClauseJudgementProof ψ C →
      ClauseEntailsConstraint sig B C i V F →
      ∃ C' : List ClauseJudgement, IsClauseJudgementProof ψ C' ∧
        (∀ x ∈ C, x ∈ C') ∧
        C'.length ≤ C.length + geomSum3 V.card ∧
        clauseProofWidth C' ≤ max (clauseProofWidth C) V.card ∧
        ClauseEntailsConstraint sig B C' i U (projConstraint sig B U F) := by
  intro vs
  induction vs with
  | nil =>
    intro U V F C _ _ hcov hUV _ hC hent
    have hVU : V = U := SortedSet.subset_antisymm
      (fun u hu => (hcov u hu).elim id fun hn => False.elim (List.not_mem_nil hn)) hUV
    subst hVU
    refine ⟨C, hC, fun _ h => h, Nat.le_add_right _ _, Nat.le_max_left _ _, ?_⟩
    intro g hvg hg_not
    have hg_not_F : ¬ (g ∈ F) := by
      intro hgF
      apply hg_not
      rw [mem_projConstraint]
      exact ⟨hvg, g, hgF, by rw [← hvg.1, SortedMap.restrict_self]⟩
    exact hent g hvg hg_not_F
  | cons v vs ih =>
    intro U V F C hnd hmem hcov hUV hVF hC hent
    obtain ⟨hv_not_vs, hvs_nd⟩ := List.nodup_cons.mp hnd
    have hvV : v ∈ V := (hmem v List.mem_cons_self).1
    have hv_notU : ¬ (v ∈ U) := (hmem v List.mem_cons_self).2
    have hUV' : U.subset (V.erase v) := fun u hu =>
      (SortedSet.mem_erase v u V).mpr ⟨fun heq => hv_notU (heq ▸ hu), hUV u hu⟩
    have hcov' : ∀ u ∈ V.erase v, u ∈ U ∨ u ∈ vs := fun u hu => by
      rw [SortedSet.mem_erase] at hu
      rcases hcov u hu.2 with huU | hcons
      · exact Or.inl huU
      · exact Or.inr ((List.mem_cons.mp hcons).resolve_left hu.1)
    have hmem' : ∀ w ∈ vs, w ∈ V.erase v ∧ ¬ (w ∈ U) := fun w hw => by
      have hw' := hmem w (List.mem_cons_of_mem v hw)
      exact ⟨(SortedSet.mem_erase v w V).mpr ⟨fun heq => hv_not_vs (heq ▸ hw), hw'.1⟩, hw'.2⟩
    obtain ⟨C1, hC1, hsub1, hlen1, hwid1, hent1⟩ :=
      resolveStep_one_var ht2 hC hvV hent
    have hVF1 : ∀ f₁ ∈ projConstraint sig B (V.erase v) F, Assign.Valid sig B (V.erase v) f₁ :=
      fun _ hf => (mem_projConstraint.mp hf).1
    have hcard_er : (V.erase v).card + 1 = V.card := SortedSet.card_erase_of_mem hvV
    obtain ⟨C2, hC2, hsub2, hlen2, hwid2, hent2⟩ :=
      ih U (V.erase v) (projConstraint sig B (V.erase v) F) C1 hvs_nd hmem' hcov' hUV' hVF1 hC1 hent1
    have hproj_eq : projConstraint sig B U (projConstraint sig B (V.erase v) F) =
        projConstraint sig B U F := by
      apply SortedSet.ext; intro g
      rw [mem_projConstraint, mem_projConstraint]
      constructor
      · rintro ⟨hvg, f₁, hf₁, rfl⟩
        have hf₁' := mem_projConstraint.mp hf₁
        obtain ⟨f, hfF, rfl⟩ := hf₁'.2
        exact ⟨hvg, f, hfF, (SortedMap.restrict_restrict hUV').symm⟩
      · rintro ⟨hvg, f, hfF, rfl⟩
        have hvf : Assign.Valid sig B V f := hVF f hfF
        have hvf1 : Assign.Valid sig B (V.erase v) (f.restrict (V.erase v)) :=
          Assign.valid_restrict hvf (SortedSet.erase_subset v V)
        refine ⟨hvg, f.restrict (V.erase v), mem_projConstraint.mpr ⟨hvf1, f, hfF, rfl⟩, ?_⟩
        exact SortedMap.restrict_restrict hUV'
    rw [hproj_eq] at hent2
    refine ⟨C2, hC2, fun x hx => hsub2 x (hsub1 x hx), ?_, ?_, hent2⟩
    · have hgs : geomSum3 V.card = geomSum3 (V.erase v).card + 3 ^ (V.erase v).card := by
        rw [← hcard_er]; rfl
      omega
    · have hle_er : (V.erase v).card ≤ V.card := by omega
      exact Nat.le_trans hwid2 (Nat.max_le.mpr
        ⟨Nat.le_trans hwid1 (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hle_er (Nat.le_max_right _ _)⟩),
         Nat.le_trans hle_er (Nat.le_max_right _ _)⟩)

/-- Repaired Theorem A.2 (`[Chen14-P2-1]`, `[Chen14-E5]`): Every constraint judgement proof `P` of
length `s` and width `w` on a QCSP translation `(φ, sig, B)` translates to a clause judgement proof
`C` of `ψ` having length `≤ s · 3 ^ w` and width `≤ w`, preserving entailment of all falsified
tuples via `ClauseValidStep.univElim` / `ClauseValidStep.upwardFlow` regardless of whether `y`
occurs in the child clause. -/
theorem thmA2_constraintProof_to_clauseProof {ψ : QCBFFormula} {φ : QCFormula}
    {sig : QCSignature} {B : QCStructure sig} (ht : IsQCSPTranslation ψ φ sig B)
    {P : List Judgement} (hP : IsJudgementProof φ sig B P) :
    ∃ C : List ClauseJudgement, IsClauseJudgementProof ψ C ∧
      C.length ≤ P.length * 3 ^ (proofWidth P) ∧
      clauseProofWidth C ≤ proofWidth P ∧
      ∀ j ∈ P, ClauseEntailsConstraint sig B C j.loc j.vars j.tuples := by
  let w := proofWidth P
  have hvalidP := valid_of_isJudgementProof hP
  suffices h : ∀ (n : Nat), n ≤ P.length →
      ∃ C : List ClauseJudgement, IsClauseJudgementProof ψ C ∧
        C.length ≤ n * 3 ^ w ∧ clauseProofWidth C ≤ w ∧
        ∀ j ∈ P.take n, ClauseEntailsConstraint sig B C j.loc j.vars j.tuples by
    simpa [List.take_length] using h P.length (Nat.le_refl P.length)
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨[], isClauseJudgementProof_nil ψ, by simp, by simp [clauseProofWidth],
      fun _ h => by simp at h⟩
  | succ n ih =>
    intro hn
    have hlt : n < P.length := hn
    obtain ⟨C, hC, hlen, hwid, hent⟩ := ih (Nat.le_of_lt hlt)
    have hStep : ValidStep φ sig B (P.take n) (P[n]'hlt) := hP n hlt
    have hJ_card : (P[n]'hlt).vars.card ≤ w := mem_proofWidth_ge (List.getElem_mem hlt)
    have htake : P.take (n + 1) = P.take n ++ [P[n]'hlt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
    generalize (P[n]'hlt) = J at hStep hJ_card htake
    have finish_with :
        ∀ C' : List ClauseJudgement, IsClauseJudgementProof ψ C' →
          (∀ x ∈ C, x ∈ C') →
          C'.length ≤ C.length + 3 ^ w →
          clauseProofWidth C' ≤ w →
          ClauseEntailsConstraint sig B C' J.loc J.vars J.tuples →
          ∃ C'' : List ClauseJudgement, IsClauseJudgementProof ψ C'' ∧
            C''.length ≤ (n + 1) * 3 ^ w ∧ clauseProofWidth C'' ≤ w ∧
            ∀ j ∈ P.take (n + 1), ClauseEntailsConstraint sig B C'' j.loc j.vars j.tuples := by
      intro C' hC' hsub hlen' hwid' hJent
      refine ⟨C', hC', ?_, hwid', ?_⟩
      · have hmul : (n + 1) * 3 ^ w = n * 3 ^ w + 3 ^ w := by rw [Nat.succ_mul]
        omega
      · intro x hx
        rw [htake, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · intro g hvg hg
          obtain ⟨α, hαC, hsubα, hfals⟩ := hent x hx' g hvg hg
          exact ⟨α, hsub _ hαC, hsubα, hfals⟩
        · exact hJent
    cases hStep with
    | atom i r args hi hatom =>
      have hm := ht.match_subformulaAt i
      rw [hatom] at hm
      cases ψi : ψ.subformulaAt i with
      | clause c =>
        rw [ψi] at hm
        simp only [QCBFQCSPMatch] at hm
        obtain ⟨hdom, hinterp⟩ := hm
        have hstep_c : ClauseValidStep ψ C ⟨i, c⟩ :=
          .clause i c ((ht.validLoc_iff i).mpr hi) ψi
        let C' := C ++ [⟨i, c⟩]
        refine finish_with C' (isClauseJudgementProof_snoc hC hstep_c)
          (fun x hx => List.mem_append_left [⟨i, c⟩] hx) ?_ ?_ ?_
        · simp only [C', List.length_append, List.length_singleton]
          have hpow_pos : 1 ≤ 3 ^ w := Nat.one_le_pow w 3 (by decide)
          omega
        · rw [clauseProofWidth_append, Nat.max_le]
          have hc_card : c.dom.card ≤ w := by
            have : c.dom = (⟨i, SortedSet.ofList args, atomConstraint sig B r args⟩ : Judgement).vars :=
              hdom.symm
            rw [this]; exact hJ_card
          have hw1 : clauseProofWidth [⟨i, c⟩] = c.dom.card := by simp [clauseProofWidth]
          exact ⟨hwid, hw1 ▸ hc_card⟩
        · intro g hvg hg_not
          have hlt2 : ∀ v ∈ c.dom, g.eval v < 2 := fun v _ => by
            have := Assign.valid_toEnv hvg v; rw [ht.domTwo] at this; exact this
          have hnot_rel : ¬ (B.relInterp r (args.map g.eval) = true) := fun hrel => by
            apply hg_not
            rw [mem_atomConstraint]
            exact ⟨hvg, hrel⟩
          have hsat_f : c.satFn (fun v => g.eval v != 0) = false :=
            Bool.eq_false_iff.mpr fun h => hnot_rel ((hinterp g.eval hlt2).mpr h)
          exact ⟨c, List.mem_append_right C (List.mem_singleton_self _),
            fun u hu => hdom.symm ▸ hu, hsat_f⟩
      | conj _ => rw [ψi] at hm; simp [QCBFQCSPMatch] at hm
      | ex _ _ => rw [ψi] at hm; simp [QCBFQCSPMatch] at hm
      | all _ _ => rw [ψi] at hm; simp [QCBFQCSPMatch] at hm
    | trivial i V hi hsub =>
      refine finish_with C hC (fun _ h => h) (Nat.le_add_right _ _) hwid ?_
      intro g hvg hg_not
      exact False.elim (hg_not (mem_trivialConstraint.mpr hvg))
    | join j₁ j₂ hj₁ hj₂ hloc =>
      refine finish_with C hC (fun _ h => h) (Nat.le_add_right _ _) hwid ?_
      intro g hvg hg_not
      have hg1 : Assign.Valid sig B j₁.vars (g.restrict j₁.vars) :=
        Assign.valid_restrict hvg (SortedSet.subset_union_left _ _)
      have hg2 : Assign.Valid sig B j₂.vars (g.restrict j₂.vars) :=
        Assign.valid_restrict hvg (SortedSet.subset_union_right _ _)
      by_cases hmem1 : g.restrict j₁.vars ∈ j₁.tuples
      · have hnot2 : ¬ (g.restrict j₂.vars ∈ j₂.tuples) := fun hmem2 =>
          hg_not (mem_joinConstraint.mpr ⟨hvg, hmem1, hmem2⟩)
        obtain ⟨α, hαC, hsubα, hfals⟩ := hent j₂ hj₂ (g.restrict j₂.vars) hg2 hnot2
        rw [← hloc] at hαC
        refine ⟨α, hαC, SortedSet.subset_trans hsubα (SortedSet.subset_union_right _ _), ?_⟩
        rw [Clause.satFn_congr α (fun u hu => by
          change (SortedMap.evalNat (g.restrict j₂.vars) u != 0) = (SortedMap.evalNat g u != 0)
          rw [SortedMap.evalNat_restrict_of_mem (hsubα u hu)])] at hfals
        exact hfals
      · obtain ⟨α, hαC, hsubα, hfals⟩ := hent j₁ hj₁ (g.restrict j₁.vars) hg1 hmem1
        refine ⟨α, hαC, SortedSet.subset_trans hsubα (SortedSet.subset_union_left _ _), ?_⟩
        rw [Clause.satFn_congr α (fun u hu => by
          change (SortedMap.evalNat (g.restrict j₁.vars) u != 0) = (SortedMap.evalNat g u != 0)
          rw [SortedMap.evalNat_restrict_of_mem (hsubα u hu)])] at hfals
        exact hfals
    | proj j₀ U hj₀ hsub =>
      have hj₀P : j₀ ∈ P := List.mem_of_mem_take hj₀
      have hj₀_card : j₀.vars.card ≤ w := mem_proofWidth_ge hj₀P
      have hVF : ∀ f ∈ j₀.tuples, Assign.Valid sig B j₀.vars f := (hvalidP j₀ hj₀P).2.2
      let vs := (j₀.vars.diff U).elems
      have hnd : vs.Nodup := pairwise_lt_nodup (j₀.vars.diff U).sorted
      have hmem : ∀ v ∈ vs, v ∈ j₀.vars ∧ ¬ (v ∈ U) := fun v hv =>
        (SortedSet.mem_diff j₀.vars U v).mp hv
      have hcov : ∀ u ∈ j₀.vars, u ∈ U ∨ u ∈ vs := fun u hu => by
        by_cases huU : u ∈ U
        · exact Or.inl huU
        · exact Or.inr ((SortedSet.mem_diff j₀.vars U u).mpr ⟨hu, huU⟩)
      obtain ⟨C', hC', hsub', hlen', hwid', hent'⟩ :=
        resolveStep_proj_subset ht.domTwo vs U j₀.vars j₀.tuples C
          hnd hmem hcov hsub hVF hC (hent j₀ hj₀)
      have hlen_w : C'.length ≤ C.length + 3 ^ w :=
        Nat.le_trans hlen' (Nat.add_le_add_left
          (Nat.le_trans (geomSum3_le_pow3 j₀.vars.card) (pow_three_le_of_le hj₀_card)) C.length)
      have hwid_w : clauseProofWidth C' ≤ w :=
        Nat.le_trans hwid' (Nat.max_le.mpr ⟨hwid, hj₀_card⟩)
      exact finish_with C' hC' hsub' hlen_w hwid_w hent'
    | upwardFlow i j₀ hj₀ hpar hsubv =>
      have hj₀P : j₀ ∈ P := List.mem_of_mem_take hj₀
      have hj₀_card : j₀.vars.card ≤ w := mem_proofWidth_ge hj₀P
      have hpar' : ψ.isParent i j₀.loc = true := by rw [ht.isParent_eq]; exact hpar
      have hsubv' : j₀.vars.subset (ψ.subformulaAt i).freeVars := by
        rw [ht.freeVars_subformulaAt_eq]; exact hsubv
      let delta := ((Clause.allClausesOn j₀.vars).filter fun α =>
        C.any fun x => decide (x.loc = j₀.loc) && decide (x.clause = α)).map fun α =>
          (⟨i, α⟩ : ClauseJudgement)
      have hdelta : ∀ x ∈ delta, ClauseValidStep ψ C x := by
        intro x hx
        dsimp only [delta] at hx
        rw [List.mem_map] at hx
        obtain ⟨α, hfilt, rfl⟩ := hx
        rw [List.mem_filter] at hfilt
        obtain ⟨hα_all, hany⟩ := hfilt
        rw [List.any_eq_true] at hany
        obtain ⟨x₀, hx₀C, hcond⟩ := hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have heq_cl : x₀.clause = α := hcond.2
        have hsub_cl : x₀.clause.dom.subset (ψ.subformulaAt i).freeVars := by
          rw [heq_cl]
          exact SortedSet.subset_trans (Clause.dom_subset_of_mem_allClausesOn hα_all) hsubv'
        have step := ClauseValidStep.upwardFlow i x₀ hx₀C (hcond.1 ▸ hpar') hsub_cl
        simpa [heq_cl] using step
      let C' := C ++ delta
      refine finish_with C' (isClauseJudgementProof_append_batch hC hdelta)
        (fun x hx => List.mem_append_left delta hx) ?_ ?_ ?_
      · rw [List.length_append]
        have hdl : delta.length ≤ 3 ^ w := by
          dsimp only [delta]; rw [List.length_map]
          exact Nat.le_trans (List.length_filter_le _ _)
            (Nat.le_trans (Nat.le_of_eq (Clause.length_allClausesOn j₀.vars))
              (pow_three_le_of_le hj₀_card))
        exact Nat.add_le_add_left hdl C.length
      · rw [clauseProofWidth_append, Nat.max_le]
        refine ⟨hwid, ?_⟩
        unfold clauseProofWidth
        suffices hs : ∀ (l : List ClauseJudgement) (acc : Nat),
            (∀ x ∈ l, x.clause.dom.card ≤ w) → acc ≤ w →
            l.foldl (fun a x => max a x.clause.dom.card) acc ≤ w from
          hs delta 0 (fun x hx => by
            dsimp only [delta] at hx; rw [List.mem_map] at hx
            obtain ⟨α, hfilt, rfl⟩ := hx
            exact Nat.le_trans (SortedSet.card_le_of_subset
              (Clause.dom_subset_of_mem_allClausesOn (List.mem_filter.mp hfilt).1)) hj₀_card)
            (Nat.zero_le _)
        intro l
        induction l with
        | nil => intro acc _ hacc; exact hacc
        | cons a as iha =>
          intro acc hl hacc
          simp only [List.foldl_cons]
          exact iha _ (fun y hy => hl y (List.mem_cons_of_mem a hy))
            (Nat.max_le.mpr ⟨hacc, hl a List.mem_cons_self⟩)
      · intro g hvg hg_not
        obtain ⟨α, hαC, hsubα, hfals⟩ := hent j₀ hj₀ g hvg hg_not
        have hmem_delta : ⟨i, α⟩ ∈ delta := by
          dsimp only [delta]; rw [List.mem_map]
          refine ⟨α, List.mem_filter.mpr ⟨Clause.mem_allClausesOn hsubα, ?_⟩, rfl⟩
          rw [List.any_eq_true]
          exact ⟨⟨j₀.loc, α⟩, hαC, by simp⟩
        exact ⟨α, List.mem_append_right C hmem_delta, hsubα, hfals⟩
    | univElim i y body j₀ hj₀ hpar hall hy =>
      have hm := ht.match_subformulaAt i
      rw [hall] at hm
      cases ψi : ψ.subformulaAt i with
      | all z body_ψ =>
        rw [ψi] at hm
        simp only [QCBFQCSPMatch] at hm
        rcases hm with ⟨hzy, _⟩
        rw [hzy] at ψi
        have hpar' : ψ.isParent i j₀.loc = true := by rw [ht.isParent_eq]; exact hpar
        let V' := j₀.vars.erase y
        let delta := ((Clause.allClausesOn V').filter fun β =>
          C.any fun x => decide (x.loc = j₀.loc) && decide (x.clause.erase y = β)).map fun β =>
            (⟨i, β⟩ : ClauseJudgement)
        have hdelta : ∀ x ∈ delta, ClauseValidStep ψ C x := by
          intro x hx
          dsimp only [delta] at hx; rw [List.mem_map] at hx
          obtain ⟨β, hfilt, rfl⟩ := hx
          rw [List.mem_filter] at hfilt
          obtain ⟨_, hany⟩ := hfilt
          rw [List.any_eq_true] at hany
          obtain ⟨x₀, hx₀C, hcond⟩ := hany
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have step := ClauseValidStep.univElim i y body_ψ x₀ hx₀C (hcond.1 ▸ hpar') ψi
          simpa [hcond.2] using step
        let C' := C ++ delta
        refine finish_with C' (isClauseJudgementProof_append_batch hC hdelta)
          (fun x hx => List.mem_append_left delta hx) ?_ ?_ ?_
        · rw [List.length_append]
          have hV'_w : V'.card ≤ w := hJ_card
          have hdl : delta.length ≤ 3 ^ w := by
            dsimp only [delta]; rw [List.length_map]
            exact Nat.le_trans (List.length_filter_le _ _)
              (Nat.le_trans (Nat.le_of_eq (Clause.length_allClausesOn V'))
                (pow_three_le_of_le hV'_w))
          exact Nat.add_le_add_left hdl C.length
        · rw [clauseProofWidth_append, Nat.max_le]
          refine ⟨hwid, ?_⟩
          unfold clauseProofWidth
          suffices hs : ∀ (l : List ClauseJudgement) (acc : Nat),
              (∀ x ∈ l, x.clause.dom.card ≤ w) → acc ≤ w →
              l.foldl (fun a x => max a x.clause.dom.card) acc ≤ w from
            hs delta 0 (fun x hx => by
              dsimp only [delta] at hx; rw [List.mem_map] at hx
              obtain ⟨β, hfilt, rfl⟩ := hx
              exact Nat.le_trans (SortedSet.card_le_of_subset
                (Clause.dom_subset_of_mem_allClausesOn (List.mem_filter.mp hfilt).1)) hJ_card)
              (Nat.zero_le _)
          intro l
          induction l with
          | nil => intro acc _ hacc; exact hacc
          | cons a as iha =>
            intro acc hl hacc
            simp only [List.foldl_cons]
            exact iha _ (fun x hx => hl x (List.mem_cons_of_mem a hx))
              (Nat.max_le.mpr ⟨hacc, hl a List.mem_cons_self⟩)
        · intro g hvg hg_not
          have hnot_all : ¬ ∀ d < B.domSize (sig.varSort y), g.insert y d ∈ j₀.tuples := by
            intro hall_d
            exact hg_not (mem_univElimConstraint.mpr ⟨hvg, hall_d⟩)
          have hdom2 : B.domSize (sig.varSort y) = 2 := ht.domTwo _
          have hex : ∃ d < B.domSize (sig.varSort y), ¬ (g.insert y d ∈ j₀.tuples) := by
            by_cases h0 : g.insert y 0 ∈ j₀.tuples
            · by_cases h1 : g.insert y 1 ∈ j₀.tuples
              · refine False.elim (hnot_all fun d hd => ?_)
                rw [hdom2] at hd
                rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl <;> assumption
              · exact ⟨1, by rw [hdom2]; decide, h1⟩
            · exact ⟨0, by rw [hdom2]; decide, h0⟩
          obtain ⟨d, hd, hnot_gd⟩ := hex
          have hvg' : Assign.Valid sig B j₀.vars (g.insert y d) := by
            have hins := Assign.valid_insert hvg (v := y) (b := d) hd
            have hset : V'.insert y = j₀.vars := SortedSet.insert_erase_of_mem hy
            rwa [hset] at hins
          obtain ⟨α, hαC, hsubα, hfals⟩ := hent j₀ hj₀ (g.insert y d) hvg' hnot_gd
          let β : Clause := α.erase y
          have hβ_sub : β.dom.subset V' := by
            intro u hu
            have hβdom : β.dom = α.dom.erase y := SortedMap.dom_erase α y
            rw [hβdom, SortedSet.mem_erase] at hu
            rw [SortedSet.mem_erase]
            exact ⟨hu.1, hsubα u hu.2⟩
          have hfals_β : Clause.satFn β (fun u => g.eval u != 0) = false := by
            rw [Clause.satFn_eq_false_iff]
            intro u b hlu
            have huβ : u ∈ β.dom := (SortedMap.isSome_lookup_iff_mem_dom β u).mp (by simp [hlu])
            have huy : u ≠ y := ((SortedSet.mem_erase y u j₀.vars).mp (hβ_sub u huβ)).1
            have hlu' : α.lookup? u = some b := by
              rwa [SortedMap.lookup_erase_of_ne huy] at hlu
            have hf := (Clause.satFn_eq_false_iff α _).mp hfals u b hlu'
            change (SortedMap.evalNat (g.insert y d) u != 0) = !b at hf
            rw [SortedMap.evalNat_insert] at hf
            simpa [huy, Assign.eval] using hf
          have hmem_delta : ⟨i, β⟩ ∈ delta := by
            dsimp only [delta]; rw [List.mem_map]
            refine ⟨β, List.mem_filter.mpr ⟨Clause.mem_allClausesOn hβ_sub, ?_⟩, rfl⟩
            rw [List.any_eq_true]
            exact ⟨⟨j₀.loc, α⟩, hαC, by simp [β]⟩
          exact ⟨β, List.mem_append_right C hmem_delta, hβ_sub, hfals_β⟩
      | clause _ => rw [ψi] at hm; simp [QCBFQCSPMatch] at hm
      | conj _ => rw [ψi] at hm; simp [QCBFQCSPMatch] at hm
      | ex _ _ => rw [ψi] at hm; simp [QCBFQCSPMatch] at hm
    | downwardFlow jloc j₀ hj₀ hpar hsubv =>
      have hj₀P : j₀ ∈ P := List.mem_of_mem_take hj₀
      have hj₀_card : j₀.vars.card ≤ w := mem_proofWidth_ge hj₀P
      have hpar' : ψ.isParent j₀.loc jloc = true := by rw [ht.isParent_eq]; exact hpar
      have hsubv' : j₀.vars.subset (ψ.subformulaAt jloc).freeVars := by
        rw [ht.freeVars_subformulaAt_eq]; exact hsubv
      let delta := ((Clause.allClausesOn j₀.vars).filter fun α =>
        C.any fun x => decide (x.loc = j₀.loc) && decide (x.clause = α)).map fun α =>
          (⟨jloc, α⟩ : ClauseJudgement)
      have hdelta : ∀ x ∈ delta, ClauseValidStep ψ C x := by
        intro x hx
        dsimp only [delta] at hx; rw [List.mem_map] at hx
        obtain ⟨α, hfilt, rfl⟩ := hx
        rw [List.mem_filter] at hfilt
        obtain ⟨hα_all, hany⟩ := hfilt
        rw [List.any_eq_true] at hany
        obtain ⟨x₀, hx₀C, hcond⟩ := hany
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hsub_cl : x₀.clause.dom.subset (ψ.subformulaAt jloc).freeVars := by
          rw [hcond.2]
          exact SortedSet.subset_trans (Clause.dom_subset_of_mem_allClausesOn hα_all) hsubv'
        have step := ClauseValidStep.downwardFlow jloc x₀ hx₀C (hcond.1 ▸ hpar') hsub_cl
        simpa [hcond.2] using step
      let C' := C ++ delta
      refine finish_with C' (isClauseJudgementProof_append_batch hC hdelta)
        (fun x hx => List.mem_append_left delta hx) ?_ ?_ ?_
      · rw [List.length_append]
        have hdl : delta.length ≤ 3 ^ w := by
          dsimp only [delta]; rw [List.length_map]
          exact Nat.le_trans (List.length_filter_le _ _)
            (Nat.le_trans (Nat.le_of_eq (Clause.length_allClausesOn j₀.vars))
              (pow_three_le_of_le hj₀_card))
        exact Nat.add_le_add_left hdl C.length
      · rw [clauseProofWidth_append, Nat.max_le]
        refine ⟨hwid, ?_⟩
        unfold clauseProofWidth
        suffices hs : ∀ (l : List ClauseJudgement) (acc : Nat),
            (∀ x ∈ l, x.clause.dom.card ≤ w) → acc ≤ w →
            l.foldl (fun a x => max a x.clause.dom.card) acc ≤ w from
          hs delta 0 (fun x hx => by
            dsimp only [delta] at hx; rw [List.mem_map] at hx
            obtain ⟨α, hfilt, rfl⟩ := hx
            exact Nat.le_trans (SortedSet.card_le_of_subset
              (Clause.dom_subset_of_mem_allClausesOn (List.mem_filter.mp hfilt).1)) hj₀_card)
            (Nat.zero_le _)
        intro l
        induction l with
        | nil => intro acc _ hacc; exact hacc
        | cons a as iha =>
          intro acc hl hacc
          simp only [List.foldl_cons]
          exact iha _ (fun y hy => hl y (List.mem_cons_of_mem a hy))
            (Nat.max_le.mpr ⟨hacc, hl a List.mem_cons_self⟩)
      · intro g hvg hg_not
        obtain ⟨α, hαC, hsubα, hfals⟩ := hent j₀ hj₀ g hvg hg_not
        have hmem_delta : ⟨jloc, α⟩ ∈ delta := by
          dsimp only [delta]; rw [List.mem_map]
          refine ⟨α, List.mem_filter.mpr ⟨Clause.mem_allClausesOn hsubα, ?_⟩, rfl⟩
          rw [List.any_eq_true]
          exact ⟨⟨j₀.loc, α⟩, hαC, by simp⟩
        exact ⟨α, List.mem_append_right C hmem_delta, hsubα, hfals⟩

/-- Empty-clause corollary of Theorem A.2: deriving any empty-tuple constraint judgement on `(φ, B)`
yields an empty clause judgement proof on `ψ` of length `≤ (s + 1) · 3 ^ w` and width `≤ w`. -/
theorem thmA2_empty_clause_of_empty_constraint {ψ : QCBFFormula} {φ : QCFormula}
    {sig : QCSignature} {B : QCStructure sig} (ht : IsQCSPTranslation ψ φ sig B)
    {P : List Judgement} (hP : IsJudgementProof φ sig B P) {j : Judgement}
    (hj : j ∈ P) (hempty : j.tuples = SortedSet.empty) :
    ∃ C : List ClauseJudgement, IsClauseJudgementProof ψ C ∧
      C.length ≤ (P.length + 1) * 3 ^ (proofWidth P) ∧
      clauseProofWidth C ≤ proofWidth P ∧
      ⟨j.loc, Clause.empty⟩ ∈ C := by
  let j0 : Judgement := ⟨j.loc, SortedSet.empty, projConstraint sig B SortedSet.empty j.tuples⟩
  have hj0_eq : j0 = ⟨j.loc, SortedSet.empty, SortedSet.empty⟩ := by
    dsimp only [j0]; congr 1
    apply SortedSet.ext; intro g; rw [mem_projConstraint]
    exact ⟨fun ⟨_, f, hf, _⟩ => by rw [hempty] at hf; exact False.elim (SortedSet.mem_empty f hf),
      fun hg => False.elim (SortedSet.mem_empty g hg)⟩
  have hP' : IsJudgementProof φ sig B (P ++ [j0]) :=
    isJudgementProof_snoc hP (ValidStep.proj j SortedSet.empty hj (fun _ h => False.elim (SortedSet.mem_empty _ h)))
  rw [hj0_eq] at hP'
  have hwid' : proofWidth (P ++ [⟨j.loc, SortedSet.empty, SortedSet.empty⟩]) = proofWidth P := by
    rw [proofWidth_append]; simp [proofWidth]
  obtain ⟨C, hC, hlen, hwid, hent⟩ := thmA2_constraintProof_to_clauseProof ht hP'
  rw [List.length_append, List.length_singleton, hwid'] at hlen
  rw [hwid'] at hwid
  have hmem0 : (⟨j.loc, SortedSet.empty, SortedSet.empty⟩ : Judgement) ∈ P ++
      [⟨j.loc, SortedSet.empty, SortedSet.empty⟩] :=
    List.mem_append_right P (List.mem_singleton_self _)
  have hvalid0 : Assign.Valid sig B SortedSet.empty (SortedMap.empty : Assign) :=
    ⟨SortedMap.dom_empty, fun _ hp => by simp [SortedMap.empty] at hp⟩
  have hnot0 : ¬ ((SortedMap.empty : Assign) ∈ (SortedSet.empty : AssignSet)) :=
    SortedSet.mem_empty _
  obtain ⟨α, hαC, hsubα, _⟩ := hent _ hmem0 (SortedMap.empty : Assign) hvalid0 hnot0
  have hα_empty : α = Clause.empty :=
    SortedMap.eq_empty_of_dom_empty (SortedSet.eq_empty_of_subset_empty hsubα)
  rw [hα_empty] at hαC
  exact ⟨C, hC, hlen, hwid, hαC⟩

/-- Theorem 4.3 (`Theorem 4.3`, L1191-1213): Exact equivalence between derivability of clause
judgements on `ψ` and constraint judgements on any QCSP translation `(φ, sig, B)`, together with
empty-judgement equivalence. -/
theorem theorem43_equivalence {ψ : QCBFFormula} {φ : QCFormula}
    {sig : QCSignature} {B : QCStructure sig} (ht : IsQCSPTranslation ψ φ sig B) :
    (∀ i α, ClauseDerivable ψ ⟨i, α⟩ →
      ∃ F, Derivable φ sig B ⟨i, α.dom, F⟩ ∧ ¬ (α.falsifyingAssign ∈ F) ∧
        ∀ f ∈ F, Assign.Valid sig B α.dom f ∧ α.satFn (fun v => f.eval v != 0) = true) ∧
    (∀ i V F, Derivable φ sig B ⟨i, V, F⟩ →
      ∀ g : Assign, Assign.Valid sig B V g → ¬ (g ∈ F) →
        ∃ α : Clause, ClauseDerivable ψ ⟨i, α⟩ ∧ α.dom.subset V ∧
          α.satFn (fun v => g.eval v != 0) = false) ∧
    ((∃ i, ClauseDerivable ψ ⟨i, Clause.empty⟩) ↔
      (∃ i, Derivable φ sig B ⟨i, SortedSet.empty, SortedSet.empty⟩)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i α ⟨P, hP, hmem⟩
    obtain ⟨Q, hQ, _, _, hent⟩ := thmA1_clauseProof_to_constraintProof ht hP
    obtain ⟨F, hFQ, hF⟩ := hent ⟨i, α⟩ hmem
    exact ⟨F, ⟨Q, hQ, hFQ⟩, falsifyingAssign_not_mem_of_entails hF, hF⟩
  · intro i V F ⟨P, hP, hmem⟩ g hvg hg_not
    obtain ⟨C, hC, _, _, hent⟩ := thmA2_constraintProof_to_clauseProof ht hP
    obtain ⟨α, hαC, hsubα, hfals⟩ := hent ⟨i, V, F⟩ hmem g hvg hg_not
    exact ⟨α, ⟨C, hC, hαC⟩, hsubα, hfals⟩
  · constructor
    · rintro ⟨i, P, hP, hmem⟩
      obtain ⟨Q, hQ, _, _, hent⟩ := thmA1_clauseProof_to_constraintProof ht hP
      obtain ⟨F, hFQ, hF⟩ := hent ⟨i, Clause.empty⟩ hmem
      have hF_empty : F = SortedSet.empty := SortedSet.ext fun f =>
        ⟨fun hm => by have h := (hF f hm).2; simp at h,
         fun hm => False.elim (SortedSet.mem_empty f hm)⟩
      have hdom0 : Clause.empty.dom = SortedSet.empty := SortedMap.dom_empty
      rw [hdom0, hF_empty] at hFQ
      exact ⟨i, Q, hQ, hFQ⟩
    · rintro ⟨i, P, hP, hmem⟩
      obtain ⟨C, hC, _, _, hmemC⟩ := thmA2_empty_clause_of_empty_constraint ht hP hmem rfl
      exact ⟨i, C, hC, hmemC⟩

/-- Soundness and completeness of the clause judgement proof system for `QCBFFormula`:
`(1, □)` is derivable iff `ψ` is false under all Boolean assignments. -/
theorem clauseJudgement_root_empty_iff_false (ψ : QCBFFormula) :
    ClauseDerivable ψ ⟨1, Clause.empty⟩ ↔ ∀ ρ : Nat → Bool, ψ.evalQCBF ρ = false := by
  let tr := ψ.toQCSP
  let ht := ψ.isQCSPTranslation_toQCSP
  constructor
  · rintro ⟨P, hP, hmem⟩ ρ
    obtain ⟨Q, hQ, _, _, hent⟩ := thmA1_clauseProof_to_constraintProof ht hP
    obtain ⟨F, hFQ, hF⟩ := hent ⟨1, Clause.empty⟩ hmem
    have hF_empty : F = SortedSet.empty := SortedSet.ext fun f =>
      ⟨fun hm => by have h := (hF f hm).2; simp at h,
       fun hm => False.elim (SortedSet.mem_empty f hm)⟩
    let env : Nat → Nat := fun v => Clause.boolToDom (ρ v)
    have henv : ValidEnv tr.1 tr.2.1 env := fun v => by
      have := ht.domTwo (tr.1.varSort v)
      rw [this]; exact Clause.boolToDom_lt_two (ρ v)
    have hqc := theorem36_soundness hQ hFQ hF_empty env henv
    have hlt2 : ∀ v, env v < 2 := fun v => Clause.boolToDom_lt_two (ρ v)
    have hfn : (fun v => env v != 0) = ρ := funext fun v => Clause.bne_zero_boolToDom (ρ v)
    have heqv := ht.evalQCBF_iff_evalQC env hlt2
    rw [hfn] at heqv
    exact Bool.eq_false_iff.mpr fun h => Bool.false_ne_true (hqc ▸ heqv.mp h)
  · intro hfalse
    have hunsat : ∀ env, ValidEnv tr.1 tr.2.1 env → tr.2.2.evalQC tr.1 tr.2.1 env = false := by
      intro env henv
      have hlt2 : ∀ v, env v < 2 := fun v => by
        have hv := henv v; rw [ht.domTwo] at hv; exact hv
      have heqv := ht.evalQCBF_iff_evalQC env hlt2
      exact Bool.eq_false_iff.mpr fun h =>
        Bool.false_ne_true (hfalse (fun v => env v != 0) ▸ heqv.mpr h)
    obtain ⟨Q, hQ, _, hmem⟩ := theorem36_completeness tr.2.2 tr.1 tr.2.1 hunsat
    obtain ⟨C, hC, _, _, hmemC⟩ := thmA2_empty_clause_of_empty_constraint ht hQ hmem rfl
    exact ⟨C, hC, hmemC⟩

/-! ## Section 5: Prenex Q-Resolution Simulation and Soundness (`Theorem 4.4`) -/

/-- Prenex QCBF instance consisting of a quantifier prefix `prefixQ` (outermost first,
`(true, x)` for `∃ x`, `(false, y)` for `∀ y`) and a CNF clause list `clauses`. -/
structure PrenexQCBF where
  -- Quantifier prefix `(isExistential, var)` ordered from outermost to innermost.
  prefixQ : List (Bool × Nat)
  -- Conjunctive clause matrix.
  clauses : List Clause
  deriving DecidableEq, Repr

namespace PrenexQCBF

/-- Builds the CNF matrix conjunction `QCBFFormula`. -/
def matrixFormula (clauses : List Clause) : QCBFFormula :=
  .conj (clauses.map QCBFFormula.clause)

/-- Wraps a matrix `QCBFFormula` in a quantifier prefix ordered outermost-first. -/
def buildPrenex : List (Bool × Nat) → QCBFFormula → QCBFFormula
  | [], m => m
  | (true, x) :: qs, m => .ex x (buildPrenex qs m)
  | (false, y) :: qs, m => .all y (buildPrenex qs m)

/-- Converts a `PrenexQCBF` to its `QCBFFormula`. -/
def toQCBFFormula (p : PrenexQCBF) : QCBFFormula :=
  buildPrenex p.prefixQ (matrixFormula p.clauses)

/-- 1-based DFS location `c` of the CNF matrix conjunction in `p.toQCBFFormula`. -/
def matrixLoc (p : PrenexQCBF) : LocIdx := p.prefixQ.length + 1

private theorem dfsPaths_buildPrenex_getElem? (qs : List (Bool × Nat)) (m : QCBFFormula) :
    ∀ k ≤ qs.length,
      (buildPrenex qs m).toShape.dfsPaths[k]? = some (List.replicate k 0) := by
  induction qs with
  | nil =>
    intro k hk
    have hlen0 : ([] : List (Bool × Nat)).length = 0 := rfl
    have hk0 : k = 0 := by omega
    subst hk0
    cases hm : m.toShape <;> simp [buildPrenex, QCFormula.dfsPaths, hm]
  | cons q qs ih =>
    intro k hk
    cases k with
    | zero =>
      rcases q with ⟨_ | _, v⟩ <;> simp [buildPrenex, QCBFFormula.toShape, QCFormula.dfsPaths]
    | succ k =>
      have ihk := ih k (Nat.le_of_succ_le_succ hk)
      rcases q with ⟨_ | _, v⟩
      · simp only [buildPrenex, QCBFFormula.toShape, QCFormula.dfsPaths, List.getElem?_cons_succ,
          List.getElem?_map, ihk]
        rfl
      · simp only [buildPrenex, QCBFFormula.toShape, QCFormula.dfsPaths, List.getElem?_cons_succ,
          List.getElem?_map, ihk]
        rfl

private theorem locToPath?_buildPrenex (qs : List (Bool × Nat)) (m : QCBFFormula)
    {k : Nat} (hk : k ≤ qs.length) :
    (buildPrenex qs m).locToPath? (k + 1) = some (List.replicate k 0) := by
  unfold QCBFFormula.locToPath? QCFormula.locToPath?
  simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
  exact dfsPaths_buildPrenex_getElem? qs m k hk

private theorem subformulaAtPath_replicate_buildPrenex (qs : List (Bool × Nat)) (m : QCBFFormula) :
    ∀ k ≤ qs.length,
      QCBFFormula.subformulaAtPath (buildPrenex qs m) (List.replicate k 0) =
        buildPrenex (qs.drop k) m := by
  induction qs with
  | nil =>
    intro k hk
    have hlen0 : ([] : List (Bool × Nat)).length = 0 := rfl
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | cons q qs ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have hk' : k ≤ qs.length := Nat.le_of_succ_le_succ hk
      rcases q with ⟨_ | _, v⟩ <;>
        simp [buildPrenex, List.replicate_succ, QCBFFormula.subformulaAtPath, ih k hk']

/-- Subformula at location `k + 1` along the quantifier prefix (`k ≤ p.prefixQ.length`). -/
theorem subformulaAt_prefix (p : PrenexQCBF) {k : Nat} (hk : k ≤ p.prefixQ.length) :
    p.toQCBFFormula.subformulaAt (k + 1) =
      buildPrenex (p.prefixQ.drop k) (matrixFormula p.clauses) := by
  unfold QCBFFormula.subformulaAt toQCBFFormula
  rw [locToPath?_buildPrenex p.prefixQ (matrixFormula p.clauses) hk]
  exact subformulaAtPath_replicate_buildPrenex p.prefixQ (matrixFormula p.clauses) k hk

/-- Parent link `(k + 1) → (k + 2)` along the quantifier prefix (`k < p.prefixQ.length`). -/
theorem isParent_prefix (p : PrenexQCBF) {k : Nat} (hk : k < p.prefixQ.length) :
    p.toQCBFFormula.isParent (k + 1) (k + 2) = true := by
  change p.toQCBFFormula.toShape.isParent (k + 1) (k + 2) = true
  rw [QCFormula.isParent_eq_true_iff]
  refine ⟨List.replicate k 0, List.replicate (k + 1) 0, 0, ?_, ?_, by simp [List.replicate_succ']⟩
  · exact locToPath?_buildPrenex p.prefixQ (matrixFormula p.clauses) (Nat.le_of_lt hk)
  · exact locToPath?_buildPrenex p.prefixQ (matrixFormula p.clauses) hk

/-- Free variable containment along the quantifier tail `drop k` when none of the quantifiers
in `drop k` bind variables in `V`. -/
theorem subset_freeVars_buildPrenex_drop {qs : List (Bool × Nat)} {m : QCBFFormula}
    {V : VarSet} (hm : V.subset m.freeVars) :
    ∀ k ≤ qs.length,
      (∀ j, k ≤ j → (hj : j < qs.length) → ¬ ((qs[j]'hj).2 ∈ V)) →
      V.subset (buildPrenex (qs.drop k) m).freeVars := by
  intro k hk hno
  have hdrop : ∀ (l : List (Bool × Nat)), (∀ q ∈ l, ¬ (q.2 ∈ V)) →
      V.subset (buildPrenex l m).freeVars := by
    intro l
    induction l with
    | nil => intro _; exact hm
    | cons q qs' ih =>
      intro hl u hu
      have hq : ¬ (q.2 ∈ V) := hl q List.mem_cons_self
      have hsub := ih (fun x hx => hl x (List.mem_cons_of_mem q hx)) u hu
      rcases q with ⟨_ | _, v⟩ <;>
        simp only [buildPrenex, QCBFFormula.freeVars_ex, QCBFFormula.freeVars_all,
          SortedSet.mem_erase] <;>
        exact ⟨fun heq => hq (heq ▸ hu), hsub⟩
  refine hdrop (qs.drop k) fun q hq => ?_
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hq
  rw [List.length_drop] at hj
  rw [List.getElem_drop] at hget
  rw [← hget]
  exact hno (k + j) (Nat.le_add_right k j) (by omega)

/-- Inductive Q-resolution derivability from `p` (Chen 2014, Theorem 4.4 / KBKF'95 `(∀-reduction)`):
input clauses, non-tautological resolution, and universal reduction on the innermost variable
`y ∈ vars(α)` encountered walking from matrix `c` up to root `1`. -/
inductive QResDerivable (p : PrenexQCBF) : Clause → Prop where
  -- Clause appearing in the matrix.
  | input (c : Clause) (hc : c ∈ p.clauses) : QResDerivable p c
  -- Resolution on complementary literals at `v`.
  | resolve (α β γ : Clause) (v : Nat)
      (hα : QResDerivable p α) (hβ : QResDerivable p β)
      (hres : Clause.resolveOn? α β v = some γ) :
      QResDerivable p γ
  -- Universal reduction removing innermost universal variable `y ∈ vars(α)`.
  | univReduce (α : Clause) (idx : Nat) (y : Nat)
      (hα : QResDerivable p α)
      (hidx : idx < p.prefixQ.length)
      (hq : p.prefixQ[idx] = (false, y))
      (hy : y ∈ α.dom)
      (hinner : ∀ k, idx < k → (hk : k < p.prefixQ.length) → ¬ ((p.prefixQ[k]'hk).2 ∈ α.dom)) :
      QResDerivable p (α.erase y)

/-- Every Q-resolution derivable clause has variables contained in `free(matrix)`. -/
theorem QResDerivable.dom_subset_matrix {p : PrenexQCBF} {γ : Clause} (h : QResDerivable p γ) :
    γ.dom.subset (matrixFormula p.clauses).freeVars := by
  induction h with
  | input c hc =>
    have hc' : QCBFFormula.clause c ∈ p.clauses.map QCBFFormula.clause :=
      List.mem_map_of_mem hc
    simpa [matrixFormula, QCBFFormula.freeVars_clause] using
      QCBFFormula.subset_freeVars_conj_of_mem hc'
  | resolve α β γ v _ _ hres ihα ihβ =>
    intro u hu
    rw [Clause.dom_of_resolveOn? hres, SortedSet.mem_union,
      SortedSet.mem_erase, SortedSet.mem_erase] at hu
    exact hu.elim (fun h => ihα u h.2) (fun h => ihβ u h.2)
  | univReduce α _ y _ _ _ _ _ ih =>
    intro u hu
    rw [SortedMap.dom_erase, SortedSet.mem_erase] at hu
    exact ih u hu.2

/-- Upward flow along a suffix of the prenex quantifier prefix from `matrixLoc` up to `k₀ + 1`. -/
private theorem upwardFlow_prefix_range (p : PrenexQCBF) {α : Clause}
    (hmat : α.dom.subset (matrixFormula p.clauses).freeVars)
    {k₀ : Nat} (_hk₀ : k₀ ≤ p.prefixQ.length)
    (hno : ∀ j, k₀ ≤ j → (hj : j < p.prefixQ.length) → ¬ ((p.prefixQ[j]'hj).2 ∈ α.dom)) :
    ∀ m, k₀ ≤ m → m ≤ p.prefixQ.length →
      ClauseDerivable p.toQCBFFormula ⟨p.matrixLoc, α⟩ →
      ClauseDerivable p.toQCBFFormula ⟨m + 1, α⟩ := by
  intro m hm₀ hm_le hbase
  have hdiff : ∀ d, m + d = p.prefixQ.length →
      ClauseDerivable p.toQCBFFormula ⟨m + 1, α⟩ := by
    intro d
    induction d generalizing m with
    | zero =>
      intro hmeq
      have heq : m + 1 = p.matrixLoc := by simp [matrixLoc]; omega
      rwa [heq]
    | succ d ih =>
      intro hmeq
      have hm_lt : m < p.prefixQ.length := by omega
      have hsucc := ih (m + 1) (by omega) hm_lt (by omega)
      obtain ⟨P, hP, hmem⟩ := hsucc
      have hsub : α.dom.subset (p.toQCBFFormula.subformulaAt (m + 1)).freeVars := by
        rw [subformulaAt_prefix p (Nat.le_of_lt hm_lt)]
        exact subset_freeVars_buildPrenex_drop hmat m (Nat.le_of_lt hm_lt)
          fun j hj₁ hj₂ => hno j (by omega) hj₂
      exact ⟨P ++ [⟨m + 1, α⟩], isClauseJudgementProof_snoc hP
        (ClauseValidStep.upwardFlow (m + 1) ⟨m + 2, α⟩ hmem (isParent_prefix p hm_lt) hsub),
        List.mem_append_right P (List.mem_singleton_self _)⟩
  exact hdiff (p.prefixQ.length - m) (by omega)

/-- Downward flow along the quantifier prefix from `k₀ + 1` down to `matrixLoc`. -/
private theorem downwardFlow_prefix_range (p : PrenexQCBF) {β : Clause}
    (hmat : β.dom.subset (matrixFormula p.clauses).freeVars)
    {k₀ : Nat} (hk₀ : k₀ ≤ p.prefixQ.length)
    (hno : ∀ j, k₀ ≤ j → (hj : j < p.prefixQ.length) → ¬ ((p.prefixQ[j]'hj).2 ∈ β.dom)) :
    ∀ m, k₀ ≤ m → m ≤ p.prefixQ.length →
      ClauseDerivable p.toQCBFFormula ⟨k₀ + 1, β⟩ →
      ClauseDerivable p.toQCBFFormula ⟨m + 1, β⟩ := by
  intro m hm₀ hm_le hstart
  induction m with
  | zero =>
    have hk0 : k₀ = 0 := by omega
    subst hk0; exact hstart
  | succ m ih =>
    by_cases heq : k₀ = m + 1
    · subst heq; exact hstart
    · have hm_ge : k₀ ≤ m := by omega
      obtain ⟨P, hP, hmem⟩ := ih hm_ge (Nat.le_of_lt hm_le)
      have hsub : β.dom.subset (p.toQCBFFormula.subformulaAt (m + 2)).freeVars := by
        rw [subformulaAt_prefix p hm_le]
        exact subset_freeVars_buildPrenex_drop hmat (m + 1) hm_le
          fun j hj₁ hj₂ => hno j (by omega) hj₂
      exact ⟨P ++ [⟨m + 2, β⟩], isClauseJudgementProof_snoc hP
        (ClauseValidStep.downwardFlow (m + 2) ⟨m + 1, β⟩ hmem (isParent_prefix p hm_le) hsub),
        List.mem_append_right P (List.mem_singleton_self _)⟩

private theorem validPath_replicate_append_buildPrenex (qs : List (Bool × Nat)) (m : QCBFFormula)
    (pt : TreePath) (hm : m.toShape.validPath pt = true) :
    (buildPrenex qs m).toShape.validPath (List.replicate qs.length 0 ++ pt) = true := by
  induction qs with
  | nil => simpa [buildPrenex] using hm
    | cons q qs ih =>
      rcases q with ⟨_ | _, _⟩ <;>
        · rw [List.length_cons, List.replicate_succ]
          change (buildPrenex (_ :: qs) m).toShape.validPath (0 :: (List.replicate qs.length 0 ++ pt)) = true
          simp [buildPrenex, QCBFFormula.toShape, QCFormula.validPath, ih]

/-- Theorem 4.4 (`thm:simulation-of-qres`, L1223-1231): Every clause `γ` derivable from prenex `p`
by Q-resolution yields a derivable clause judgement `(matrixLoc, γ)` in the clause judgement
proof system. -/
theorem qres_sim_clauseJudgement (p : PrenexQCBF) {γ : Clause} (h : QResDerivable p γ) :
    ClauseDerivable p.toQCBFFormula ⟨p.matrixLoc, γ⟩ := by
  induction h with
  | input c hc =>
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hc
    let p_leaf : TreePath := List.replicate p.prefixQ.length 0 ++ [idx]
    have hvp_mat : p.toQCBFFormula.toShape.validPath p_leaf = true := by
      refine validPath_replicate_append_buildPrenex p.prefixQ (matrixFormula p.clauses) [idx] ?_
      change QCFormula.validPath (.conj (QCBFFormula.toShapeList (p.clauses.map QCBFFormula.clause))) [idx] = true
      have hlen : idx < (QCBFFormula.toShapeList (p.clauses.map QCBFFormula.clause)).length := by
        rw [QCBFFormula.toShapeList_eq_map, List.length_map, List.length_map]; exact hidx_lt
      simp only [QCFormula.validPath, List.getElem?_eq_getElem hlen]
    obtain ⟨leaf, hvl, _, hloc_leaf⟩ := QCFormula.pathToLoc?_eq_some_of_valid hvp_mat
    have hpar : p.toQCBFFormula.isParent p.matrixLoc leaf = true := by
      change p.toQCBFFormula.toShape.isParent p.matrixLoc leaf = true
      rw [QCFormula.isParent_eq_true_iff]
      exact ⟨List.replicate p.prefixQ.length 0, p_leaf, idx,
        locToPath?_buildPrenex p.prefixQ (matrixFormula p.clauses) (Nat.le_refl _),
        hloc_leaf, rfl⟩
    have hsub_leaf : p.toQCBFFormula.subformulaAt leaf = .clause c := by
      unfold QCBFFormula.subformulaAt
      change (match p.toQCBFFormula.toShape.locToPath? leaf with
        | some pt => QCBFFormula.subformulaAtPath p.toQCBFFormula pt
        | none => QCBFFormula.conj []) = QCBFFormula.clause c
      rw [hloc_leaf]
      have hap : ∀ (pt₁ pt₂ : TreePath) (ψ : QCBFFormula),
          QCBFFormula.subformulaAtPath ψ (pt₁ ++ pt₂) =
            QCBFFormula.subformulaAtPath (QCBFFormula.subformulaAtPath ψ pt₁) pt₂ := by
        intro pt₁
        induction pt₁ with
        | nil => intro pt₂ ψ; rfl
        | cons a as iha =>
          intro pt₂ ψ
          cases ψ with
          | clause _ =>
            simp only [List.cons_append, QCBFFormula.subformulaAtPath]
            cases pt₂ <;> simp [QCBFFormula.subformulaAtPath]
          | conj cs =>
            simp only [List.cons_append, QCBFFormula.subformulaAtPath]
            cases cs[a]? with
            | none =>
              cases pt₂ <;> simp [QCBFFormula.subformulaAtPath]
            | some x => exact iha pt₂ x
          | ex _ b =>
            cases a with
            | zero => exact iha pt₂ b
            | succ _ =>
              simp only [List.cons_append, QCBFFormula.subformulaAtPath]
              cases pt₂ <;> simp [QCBFFormula.subformulaAtPath]
          | all _ b =>
            cases a with
            | zero => exact iha pt₂ b
            | succ _ =>
              simp only [List.cons_append, QCBFFormula.subformulaAtPath]
              cases pt₂ <;> simp [QCBFFormula.subformulaAtPath]
      simp only [p_leaf, hap, toQCBFFormula,
        subformulaAtPath_replicate_buildPrenex _ _ _ (Nat.le_refl _), List.drop_length, buildPrenex]
      simp [matrixFormula, QCBFFormula.subformulaAtPath, List.getElem?_map,
        List.getElem?_eq_getElem hidx_lt, hidx_eq]
    have hsub_mat : c.dom.subset (p.toQCBFFormula.subformulaAt p.matrixLoc).freeVars := by
      rw [matrixLoc, subformulaAt_prefix p (Nat.le_refl _), List.drop_length, buildPrenex]
      have hc' : QCBFFormula.clause c ∈ p.clauses.map QCBFFormula.clause := List.mem_map_of_mem hc
      simpa [matrixFormula, QCBFFormula.freeVars_clause] using
        QCBFFormula.subset_freeVars_conj_of_mem hc'
    have hstep1 : ClauseValidStep p.toQCBFFormula [] ⟨leaf, c⟩ :=
      .clause leaf c hvl hsub_leaf
    have hstep2 : ClauseValidStep p.toQCBFFormula [⟨leaf, c⟩] ⟨p.matrixLoc, c⟩ :=
      .upwardFlow p.matrixLoc ⟨leaf, c⟩ List.mem_cons_self hpar hsub_mat
    exact ⟨[⟨leaf, c⟩, ⟨p.matrixLoc, c⟩],
      isClauseJudgementProof_snoc (isClauseJudgementProof_snoc (isClauseJudgementProof_nil _) hstep1) hstep2,
      by simp⟩
  | resolve α β γ v _ _ hres ihα ihβ =>
    obtain ⟨P₁, hP₁, hm₁⟩ := ihα
    obtain ⟨P₂, hP₂, hm₂⟩ := ihβ
    have h12 := isClauseJudgementProof_append hP₁ hP₂
    refine ⟨(P₁ ++ P₂) ++ [⟨p.matrixLoc, γ⟩],
      isClauseJudgementProof_snoc h12 (.resolve p.matrixLoc ⟨p.matrixLoc, α⟩ ⟨p.matrixLoc, β⟩ v γ
        (List.mem_append_left P₂ hm₁) (List.mem_append_right P₁ hm₂) rfl rfl hres),
      List.mem_append_right _ (List.mem_singleton_self _)⟩
  | univReduce α idx y hα hidx hq hy hinner ih =>
    have hmat_α : α.dom.subset (matrixFormula p.clauses).freeVars := hα.dom_subset_matrix
    have hchild : ClauseDerivable p.toQCBFFormula ⟨idx + 2, α⟩ :=
      upwardFlow_prefix_range p hmat_α (k₀ := idx + 1) hidx
        (fun j hj₁ hj₂ => hinner j (by omega) hj₂) (idx + 1) (Nat.le_refl _) hidx ih
    obtain ⟨P, hP, hmem⟩ := hchild
    have hdrop_eq : p.prefixQ.drop idx = (false, y) :: p.prefixQ.drop (idx + 1) :=
      List.drop_eq_getElem_cons hidx |>.trans (by rw [hq])
    have hall : p.toQCBFFormula.subformulaAt (idx + 1) =
        .all y (buildPrenex (p.prefixQ.drop (idx + 1)) (matrixFormula p.clauses)) := by
      rw [subformulaAt_prefix p (Nat.le_of_lt hidx), hdrop_eq]; rfl
    have hpar : p.toQCBFFormula.isParent (idx + 1) (idx + 2) = true := isParent_prefix p hidx
    have hidx1 : ClauseDerivable p.toQCBFFormula ⟨idx + 1, α.erase y⟩ :=
      ⟨P ++ [⟨idx + 1, α.erase y⟩], isClauseJudgementProof_snoc hP
        (.univElim (idx + 1) y _ ⟨idx + 2, α⟩ hmem hpar hall),
        List.mem_append_right P (List.mem_singleton_self _)⟩
    have hmat_er : (α.erase y).dom.subset (matrixFormula p.clauses).freeVars := by
      intro u hu; rw [SortedMap.dom_erase, SortedSet.mem_erase] at hu; exact hmat_α u hu.2
    have hno_er : ∀ j, idx < j → (hj₂ : j < p.prefixQ.length) →
        ¬ ((p.prefixQ[j]'hj₂).2 ∈ (α.erase y).dom) := by
      intro j hj₁ hj₂ hm
      rw [SortedMap.dom_erase, SortedSet.mem_erase] at hm
      exact hinner j hj₁ hj₂ hm.2
    have hno_tail : ∀ j, idx ≤ j → (hj₂ : j < p.prefixQ.length) →
        ¬ ((p.prefixQ[j]'hj₂).2 ∈ (α.erase y).dom) := by
      intro j hj₁ hj₂ hm
      rcases Nat.eq_or_lt_of_le hj₁ with rfl | hlt
      · rw [SortedMap.dom_erase, SortedSet.mem_erase] at hm
        have hqy : (p.prefixQ[idx]).2 = y := by rw [hq]
        rw [hqy] at hm; exact hm.1 rfl
      · exact hno_er j hlt hj₂ hm
    exact downwardFlow_prefix_range p hmat_er (k₀ := idx) (Nat.le_of_lt hidx) hno_tail
      p.prefixQ.length (Nat.le_of_lt hidx) (Nat.le_refl _) hidx1

/-- First-order soundness of Q-resolution (Chen 2014, L1287-1291): deriving the empty clause `□`
from prenex QCBF `p` by Q-resolution implies `p.toQCBFFormula` is false under every assignment. -/
theorem qres_sound (p : PrenexQCBF) (h : QResDerivable p Clause.empty) :
    ∀ ρ : Nat → Bool, p.toQCBFFormula.evalQCBF ρ = false := by
  have hmat : ClauseDerivable p.toQCBFFormula ⟨p.matrixLoc, Clause.empty⟩ :=
    qres_sim_clauseJudgement p h
  have hsub0 : Clause.empty.dom.subset (matrixFormula p.clauses).freeVars := by
    intro u hu
    have hem : Clause.empty.dom = SortedSet.empty := SortedMap.dom_empty
    rw [hem] at hu
    exact False.elim (SortedSet.mem_empty u hu)
  have hno0 : ∀ j, 0 ≤ j → (hj : j < p.prefixQ.length) →
      ¬ ((p.prefixQ[j]'hj).2 ∈ Clause.empty.dom) := by
    intro _ _ _ hm
    have hem : Clause.empty.dom = SortedSet.empty := SortedMap.dom_empty
    rw [hem] at hm
    exact SortedSet.mem_empty _ hm
  have hroot : ClauseDerivable p.toQCBFFormula ⟨1, Clause.empty⟩ :=
    upwardFlow_prefix_range p hsub0 (k₀ := 0) (Nat.zero_le _) hno0 0 (Nat.le_refl _) (Nat.zero_le _) hmat
  exact (clauseJudgement_root_empty_iff_false p.toQCBFFormula).mp hroot

end PrenexQCBF

/-! ## Section 5: Coherent Located Variables and Clause-Assignment Conversion -/

/-- Injectivity of appending a singleton element at the end of a list. -/
theorem append_singleton_inj {α : Type} :
    ∀ {xs ys : List α} {a b : α}, xs ++ [a] = ys ++ [b] → xs = ys ∧ a = b
  | [], [], _, _, h => by simp at h; exact ⟨rfl, h⟩
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, a, b, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    have hr := append_singleton_inj h.2
    exact ⟨by rw [h.1, hr.1], hr.2⟩

/-- Path characterization of `QCFormula.isAncestor i j = true`. -/
theorem isAncestor_eq_true_iff {φ : QCFormula} {i j : LocIdx} :
    φ.isAncestor i j = true ↔
      ∃ pi pj, φ.locToPath? i = some pi ∧ φ.locToPath? j = some pj ∧ pi.isPrefixOf pj = true := by
  unfold QCFormula.isAncestor
  cases hi : φ.locToPath? i with
  | none => simp
  | some pi =>
    cases hj : φ.locToPath? j with
    | none => simp
    | some pj =>
      simp only
      exact ⟨fun h => ⟨pi, pj, rfl, rfl, h⟩, fun ⟨_, _, h1, h2, h3⟩ => by
        injection h1 with e1; injection h2 with e2; subst e1; subst e2; exact h3⟩

/-- Reflexivity of `QCFormula.isAncestor` at valid locations. -/
theorem isAncestor_refl {φ : QCFormula} {i : LocIdx} (hi : φ.ValidLoc i) :
    φ.isAncestor i i = true := by
  obtain ⟨pi, hpi, _⟩ := QCFormula.locToPath?_eq_some_of_valid hi
  rw [isAncestor_eq_true_iff]
  exact ⟨pi, pi, hpi, hpi, List.isPrefixOf_iff_prefix.mpr (List.prefix_refl pi)⟩

/-- Antisymmetry of `QCFormula.isAncestor`. -/
theorem isAncestor_antisymm {φ : QCFormula} {i j : LocIdx}
    (hij : φ.isAncestor i j = true) (hji : φ.isAncestor j i = true) : i = j := by
  rw [isAncestor_eq_true_iff] at hij hji
  obtain ⟨pi, pj, hpi, hpj, hp1⟩ := hij; obtain ⟨pj', pi', hpj', hpi', hp2⟩ := hji
  rw [hpi] at hpi'; injection hpi' with e1; subst e1
  rw [hpj] at hpj'; injection hpj' with e2; subst e2
  have heq : pi = pj := by
    rw [List.isPrefixOf_iff_prefix] at hp1 hp2
    exact List.IsPrefix.eq_of_length hp1 (Nat.le_antisymm hp1.length_le hp2.length_le)
  subst heq
  have hi1 := QCFormula.pathToLoc?_of_locToPath? hpi; have hj1 := QCFormula.pathToLoc?_of_locToPath? hpj
  rw [hi1] at hj1; injection hj1

/-- Transitivity of `QCFormula.isAncestor`. -/
theorem isAncestor_trans {φ : QCFormula} {i k j : LocIdx}
    (hik : φ.isAncestor i k = true) (hkj : φ.isAncestor k j = true) :
    φ.isAncestor i j = true := by
  rw [isAncestor_eq_true_iff] at hik hkj ⊢
  obtain ⟨pi, pk, hpi, hpk, hp1⟩ := hik; obtain ⟨pk', pj, hpk', hpj, hp2⟩ := hkj
  rw [hpk] at hpk'; injection hpk' with ek; subst ek
  rw [List.isPrefixOf_iff_prefix] at hp1 hp2
  exact ⟨pi, pj, hpi, hpj, List.isPrefixOf_iff_prefix.mpr (hp1.trans hp2)⟩

/-- Transitivity of `QCFormula.isStrictAncestor`. -/
theorem isStrictAncestor_trans {φ : QCFormula} {i m j : LocIdx}
    (him : φ.isStrictAncestor i m = true) (hmj : φ.isStrictAncestor m j = true) :
    φ.isStrictAncestor i j = true := by
  simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at him hmj ⊢
  refine ⟨isAncestor_trans him.1 hmj.1, fun he => ?_⟩
  subst he; exact him.2 (isAncestor_antisymm him.1 hmj.1)

/-- Irreflexivity/asymmetry of `QCFormula.isStrictAncestor`. -/
theorem isStrictAncestor_antisymm {φ : QCFormula} {i j : LocIdx}
    (hij : φ.isStrictAncestor i j = true) (hji : φ.isStrictAncestor j i = true) : False := by
  simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] at hij hji
  exact hij.2 (isAncestor_antisymm hij.1 hji.1)

/-- Any ancestor `k ≠ j` of child `j` with parent `i` is an ancestor of `i`. -/
theorem isAncestor_parent_of_ne_child {φ : QCFormula} {i j k : LocIdx}
    (hpar : φ.isParent i j = true) (hkj : φ.isAncestor k j = true) (hkj_ne : k ≠ j) :
    φ.isAncestor k i = true := by
  obtain ⟨pi, pj, c, hpi, hpj, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  rw [isAncestor_eq_true_iff] at hkj ⊢
  obtain ⟨pk, pj', hpk, hpj', hpref⟩ := hkj
  rw [hpj] at hpj'; injection hpj' with ep; subst ep
  rw [List.isPrefixOf_iff_prefix] at hpref; obtain ⟨suf, hsuf⟩ := hpref
  cases hsuf_rev : suf.reverse with
  | nil =>
    have hnil : suf = [] := List.reverse_eq_nil_iff.mp hsuf_rev
    subst hnil; have : pk = pj := by simpa using hsuf
    subst this
    have hk' := QCFormula.pathToLoc?_of_locToPath? hpk; have hj' := QCFormula.pathToLoc?_of_locToPath? hpj
    rw [hk'] at hj'; injection hj' with ek; exact False.elim (hkj_ne ek)
  | cons last rest =>
    have hsuf_eq : suf = rest.reverse ++ [last] := by simpa using congrArg List.reverse hsuf_rev
    rw [hsuf_eq, ← List.append_assoc, hcat] at hsuf
    exact ⟨pk, pi, hpk, hpi, List.isPrefixOf_iff_prefix.mpr ⟨rest.reverse, (append_singleton_inj hsuf).1⟩⟩

/-- Any index with `φ.locToPath? i = some p` satisfies `φ.ValidLoc i`. -/
theorem validLoc_of_locToPath?_eq_some {φ : QCFormula} {i : LocIdx} {p : TreePath}
    (h : φ.locToPath? i = some p) : φ.ValidLoc i := by
  unfold QCFormula.locToPath? at h
  by_cases h0 : i = 0
  · simp [h0] at h
  · simp only [h0, ↓reduceIte] at h
    have hlt : i - 1 < φ.dfsPaths.length := (List.getElem?_eq_some_iff.mp h).1
    rw [QCFormula.dfsPaths_length] at hlt
    have hpos : 1 ≤ i := Nat.pos_of_ne_zero h0
    change 1 ≤ i ∧ i ≤ φ.nodeCount
    exact ⟨hpos, by rw [← Nat.sub_add_cancel hpos]; exact Nat.succ_le_of_lt hlt⟩

/-- A pair `(loc, var)` identifying variable `var` quantified at DFS subformula index `loc`. -/
structure LocatedVar where
  -- DFS subformula index where the variable is quantified.
  loc : LocIdx
  -- Quantified variable identifier.
  var : Nat
  deriving DecidableEq, Repr

/-- Lexicographic strict total order on `LocatedVar`. -/
def LocatedVar.lt (a b : LocatedVar) : Prop :=
  a.loc < b.loc ∨ (a.loc = b.loc ∧ a.var < b.var)

instance : StrictOrd LocatedVar where
  lt := LocatedVar.lt
  decLt a b := inferInstanceAs (Decidable (a.loc < b.loc ∨ (a.loc = b.loc ∧ a.var < b.var)))
  irrefl a h := by rcases h with h | ⟨_, h⟩ <;> exact Nat.lt_irrefl _ h
  trans {a b c} hab hbc := by
    rcases hab with h1 | ⟨e1, v1⟩ <;> rcases hbc with h2 | ⟨e2, v2⟩
    · exact Or.inl (Nat.lt_trans h1 h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, Nat.lt_trans v1 v2⟩
  trich a b := by
    by_cases h1 : a.loc < b.loc
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : b.loc < a.loc
      · exact Or.inr (Or.inr (Or.inl h2))
      · have he : a.loc = b.loc := Nat.le_antisymm (Nat.not_lt.mp h2) (Nat.not_lt.mp h1)
        by_cases v1 : a.var < b.var
        · exact Or.inl (Or.inr ⟨he, v1⟩)
        · by_cases v2 : b.var < a.var
          · exact Or.inr (Or.inr (Or.inr ⟨he.symm, v2⟩))
          · have hv : a.var = b.var := Nat.le_antisymm (Nat.not_lt.mp v2) (Nat.not_lt.mp v1)
            refine Or.inr (Or.inl ?_)
            cases a; cases b; simp only at he hv; subst he; subst hv; rfl

/-- Canonical finite set of located variables. -/
abbrev LocatedVarSet := SortedSet LocatedVar

/-- Set of variable identifiers underlying `S : LocatedVarSet`. -/
def LocatedVarSet.vars (S : LocatedVarSet) : VarSet :=
  SortedSet.ofList (S.elems.map LocatedVar.var)

/-- Membership in `LocatedVarSet.vars S`. -/
@[simp] theorem LocatedVarSet.mem_vars (S : LocatedVarSet) (u : Nat) :
    u ∈ S.vars ↔ ∃ lv ∈ S, lv.var = u := by
  simp only [LocatedVarSet.vars, SortedSet.mem_ofList, List.mem_map]
  exact ⟨fun ⟨lv, h, e⟩ => ⟨lv, h, e⟩, fun ⟨lv, h, e⟩ => ⟨lv, h, e⟩⟩

/-- Predicate stating `lv` is a quantifier occurrence in `ψ`. -/
def IsLocatedVar (ψ : QCBFFormula) (lv : LocatedVar) : Prop :=
  ψ.ValidLoc lv.loc ∧
    ∃ body, ψ.subformulaAt lv.loc = .ex lv.var body ∨ ψ.subformulaAt lv.loc = .all lv.var body

/-- Predicate stating `lv` is a universal quantifier occurrence `∀ y` in `ψ`. -/
def IsUnivLocatedVar (ψ : QCBFFormula) (lv : LocatedVar) : Prop :=
  ψ.ValidLoc lv.loc ∧ ∃ body, ψ.subformulaAt lv.loc = .all lv.var body

/-- Any universal located variable is a located variable. -/
theorem IsUnivLocatedVar.toIsLocatedVar {ψ : QCBFFormula} {lv : LocatedVar}
    (h : IsUnivLocatedVar ψ lv) : IsLocatedVar ψ lv :=
  ⟨h.1, let ⟨b, hb⟩ := h.2; ⟨b, Or.inr hb⟩⟩

/-- `lv.var` is NOT free in `ψ.subformulaAt lv.loc` whenever `lv` is quantified there. -/
theorem not_mem_freeVars_of_locatedVar {ψ : QCBFFormula} {lv : LocatedVar}
    (h : IsLocatedVar ψ lv) : ¬ (lv.var ∈ (ψ.subformulaAt lv.loc).freeVars) := by
  rcases h.2 with ⟨body, hsub | hsub⟩
  · rw [hsub, QCBFFormula.freeVars_ex, SortedSet.mem_erase]; exact fun hn => hn.1 rfl
  · rw [hsub, QCBFFormula.freeVars_all, SortedSet.mem_erase]; exact fun hn => hn.1 rfl

/-- `j` follows located variable `lv` in `ψ`: `lv.loc` is a strict ancestor of `j` and `lv.var`
remains free at every node `k` with `lv.loc < k ≤ j`. -/
def followsLoc (ψ : QCBFFormula) (lv : LocatedVar) (j : LocIdx) : Prop :=
  ψ.toShape.isStrictAncestor lv.loc j = true ∧
    ∀ k : LocIdx, ψ.toShape.isStrictAncestor lv.loc k = true →
      ψ.toShape.isAncestor k j = true → lv.var ∈ (ψ.subformulaAt k).freeVars

/-- `followsLoc` restricts to any intermediate ancestor `m` (`lv.loc < m ≤ j`). -/
theorem followsLoc_of_between {ψ : QCBFFormula} {lv : LocatedVar} {m j : LocIdx}
    (hf : followsLoc ψ lv j)
    (hlm : ψ.toShape.isStrictAncestor lv.loc m = true)
    (hmj : ψ.toShape.isAncestor m j = true) :
    followsLoc ψ lv m :=
  ⟨hlm, fun k hlk hkm => hf.2 k hlk (isAncestor_trans hkm hmj)⟩

/-- If `ψ.isParent i j = true`, `followsLoc ψ lv i`, and `lv.var ∈ free(ψ(j))`, then `followsLoc ψ lv j`. -/
theorem followsLoc_child_of_parent {ψ : QCBFFormula} {lv : LocatedVar} {i j : LocIdx}
    (hpar : ψ.isParent i j = true) (hi : followsLoc ψ lv i)
    (hjv : lv.var ∈ (ψ.subformulaAt j).freeVars) : followsLoc ψ lv j := by
  obtain ⟨pi, pj, c, hpi, hpj, hcat⟩ := QCFormula.isParent_eq_true_iff.mp hpar
  obtain ⟨hi_strict, hi_free⟩ := hi
  have hi_anc : ψ.toShape.isAncestor lv.loc i = true ∧ lv.loc ≠ i := by
    simpa [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne] using hi_strict
  have hij : ψ.toShape.isAncestor i j = true :=
    isAncestor_eq_true_iff.mpr ⟨pi, pj, hpi, hpj, List.isPrefixOf_iff_prefix.mpr ⟨[c], hcat.symm⟩⟩
  have hlj : ψ.toShape.isStrictAncestor lv.loc j = true := by
    simp only [QCFormula.isStrictAncestor, Bool.and_eq_true, bne_iff_ne]
    refine ⟨isAncestor_trans hi_anc.1 hij, fun heq => ?_⟩
    subst heq; exact hi_anc.2 (isAncestor_antisymm hi_anc.1 hij)
  refine ⟨hlj, fun k hlk hkj => ?_⟩
  by_cases hkj_eq : k = j
  · subst hkj_eq; exact hjv
  · exact hi_free k hlk (isAncestor_parent_of_ne_child hpar hkj hkj_eq)

/-- A located variable set `S` is coherent iff every element is a quantifier occurrence in `ψ`
and for any two distinct elements one follows the other. -/
def CoherentSet (ψ : QCBFFormula) (S : LocatedVarSet) : Prop :=
  (∀ lv ∈ S, IsLocatedVar ψ lv) ∧
    ∀ lv₁ ∈ S, ∀ lv₂ ∈ S, lv₁ ≠ lv₂ → followsLoc ψ lv₁ lv₂.loc ∨ followsLoc ψ lv₂ lv₁.loc

/-- In a coherent set `S`, no variable occurs at two distinct locations (`|S| = |vars(S)|`). -/
theorem coherent_var_inj {ψ : QCBFFormula} {S : LocatedVarSet} (hcoh : CoherentSet ψ S)
    {lv₁ lv₂ : LocatedVar} (h₁ : lv₁ ∈ S) (h₂ : lv₂ ∈ S) (hvar : lv₁.var = lv₂.var) :
    lv₁ = lv₂ := by
  by_cases heq : lv₁ = lv₂
  · exact heq
  · exfalso; rcases hcoh.2 lv₁ h₁ lv₂ h₂ heq with hf | hf
    · have hm := hf.2 lv₂.loc hf.1 (isAncestor_refl (hcoh.1 lv₂ h₂).1)
      rw [hvar] at hm; exact (not_mem_freeVars_of_locatedVar (hcoh.1 lv₂ h₂)) hm
    · have hm := hf.2 lv₁.loc hf.1 (isAncestor_refl (hcoh.1 lv₁ h₁).1)
      rw [← hvar] at hm; exact (not_mem_freeVars_of_locatedVar (hcoh.1 lv₁ h₁)) hm

/-- Exact cardinality equality `|S| = |vars(S)|` for any coherent set `S`. -/
theorem card_vars_eq_of_coherent {ψ : QCBFFormula} {S : LocatedVarSet} (hcoh : CoherentSet ψ S) :
    S.vars.card = S.card := by
  have hinj : ∀ l : List LocatedVar, (∀ x ∈ l, x ∈ S) → l.Nodup → (l.map LocatedVar.var).Nodup := by
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
      intro hl hnd; obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (fun x hx => hl x (List.mem_cons_of_mem a hx)) has_nd⟩
      intro hm; rw [List.mem_map] at hm; obtain ⟨b, hb, hvar⟩ := hm
      have heq := coherent_var_inj hcoh (hl b (List.mem_cons_of_mem a hb)) (hl a List.mem_cons_self) hvar
      exact ha_not (heq ▸ hb)
  have hnd_vars : (S.elems.map LocatedVar.var).Nodup :=
    hinj S.elems (fun _ h => h) (pairwise_lt_nodup S.sorted)
  have hsub1 : (SortedSet.ofList (S.elems.map LocatedVar.var)).card ≤ (S.elems.map LocatedVar.var).length :=
    SortedSet.card_ofList_le _
  have hsub2 : ∀ l : List Nat, l.Nodup → l.length ≤ (SortedSet.ofList l).card := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hnd; obtain ⟨hx_not, hxs⟩ := List.nodup_cons.mp hnd
      have hins : (SortedSet.ofList (x :: xs)).erase x = SortedSet.ofList xs := by
        apply SortedSet.ext; intro u
        rw [SortedSet.mem_erase, SortedSet.mem_ofList, SortedSet.mem_ofList, List.mem_cons]
        exact ⟨fun ⟨hne, hu⟩ => hu.resolve_left hne, fun hu => ⟨fun heq => hx_not (heq ▸ hu), Or.inr hu⟩⟩
      have hc := SortedSet.card_erase_of_mem ((SortedSet.mem_ofList (x :: xs) x).mpr List.mem_cons_self)
      rw [hins] at hc; have ih' := ih hxs; rw [← hc, List.length_cons]; omega
  have h2 := hsub2 _ hnd_vars; rw [List.length_map] at hsub1 h2
  exact Nat.le_antisymm hsub1 h2

/-- Converts a Boolean assignment `a : SortedMap Bool` into the unique clause `α` on `a.dom`
that `a` falsifies (flipping each Boolean literal polarity). -/
def boolAssignToClause (a : SortedMap Bool) : Clause :=
  a.dom.elems.foldl
    (fun acc v => match a.lookup? v with | some b => acc.insert v (!b) | none => acc)
    SortedMap.empty

private theorem dom_boolAssignToClause_foldl (a : SortedMap Bool) :
    ∀ (vs : List Nat) (init : Clause), (∀ v ∈ vs, v ∈ a.dom) →
      (vs.foldl (fun acc v => match a.lookup? v with | some b => acc.insert v (!b) | none => acc)
          init).dom = init.dom.union (SortedSet.ofList vs) := by
  intro vs; induction vs with
  | nil => intro init _; apply SortedSet.ext; intro u; rw [SortedSet.mem_union]
           exact ⟨Or.inl, fun h => h.elim id fun hn => False.elim (SortedSet.mem_empty u hn)⟩
  | cons v vs ih =>
    intro init hsub
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      ((SortedMap.isSome_lookup_iff_mem_dom a v).mpr (hsub v List.mem_cons_self))
    simp only [List.foldl_cons, hb]; rw [ih (init.insert v (!b)) (fun u hu => hsub u (List.mem_cons_of_mem v hu))]
    apply SortedSet.ext; intro u
    simp only [SortedSet.mem_union, SortedMap.dom_insert, SortedSet.mem_insert, SortedSet.mem_ofList, List.mem_cons]
    by_cases huv : u = v <;> simp [huv]

private theorem lookup_boolAssignToClause_foldl (a : SortedMap Bool) :
    ∀ (vs : List Nat) (init : Clause) (u : Nat), vs.Nodup → (∀ v ∈ vs, v ∈ a.dom) →
      (vs.foldl (fun acc v => match a.lookup? v with | some b => acc.insert v (!b) | none => acc) init).lookup? u =
        if u ∈ vs then (a.lookup? u).map Bool.not else init.lookup? u := by
  intro vs; induction vs with
  | nil => intro _ _ _ _; simp
  | cons w ws ih =>
    intro init u hnd hsub; obtain ⟨hw_not, hws_nd⟩ := List.nodup_cons.mp hnd
    obtain ⟨bw, hbw⟩ := Option.isSome_iff_exists.mp
      ((SortedMap.isSome_lookup_iff_mem_dom a w).mpr (hsub w List.mem_cons_self))
    simp only [List.foldl_cons, hbw]
    rw [ih (init.insert w (!bw)) u hws_nd (fun x hx => hsub x (List.mem_cons_of_mem w hx))]
    by_cases huw : u = w
    · subst huw
      rw [ite_eq_left List.mem_cons_self, ite_eq_right hw_not, SortedMap.lookup_insert, ite_eq_left rfl, hbw]; rfl
    · have hmem_iff : (u ∈ w :: ws) ↔ (u ∈ ws) := by simp [List.mem_cons, huw]
      by_cases hu_ws : u ∈ ws
      · rw [ite_eq_left (hmem_iff.mpr hu_ws), ite_eq_left hu_ws]
      · rw [ite_eq_right (fun h => hu_ws (hmem_iff.mp h)), ite_eq_right hu_ws]
        rw [SortedMap.lookup_insert, ite_eq_right huw]

/-- Domain of `boolAssignToClause a` equals `a.dom`. -/
@[simp] theorem dom_boolAssignToClause (a : SortedMap Bool) : (boolAssignToClause a).dom = a.dom := by
  rw [boolAssignToClause, dom_boolAssignToClause_foldl a a.dom.elems SortedMap.empty (fun _ h => h)]
  rw [SortedMap.dom_empty]
  apply SortedSet.ext; intro u; rw [SortedSet.mem_union, SortedSet.mem_ofList]
  exact ⟨fun h => h.elim (fun he => False.elim (SortedSet.mem_empty u he)) id, Or.inr⟩

/-- Lookup on `boolAssignToClause a` complements `a.lookup?`. -/
theorem lookup_boolAssignToClause (a : SortedMap Bool) (u : Nat) :
    (boolAssignToClause a).lookup? u = (a.lookup? u).map Bool.not := by
  rw [boolAssignToClause, lookup_boolAssignToClause_foldl a a.dom.elems SortedMap.empty u
    (pairwise_lt_nodup a.dom.sorted) (fun _ h => h)]
  by_cases hu : u ∈ a.dom
  · exact ite_eq_left hu
  · have hnone : a.lookup? u = none := by
      cases h : a.lookup? u
      · rfl
      · exact False.elim (hu ((SortedMap.isSome_lookup_iff_mem_dom a u).mp (by simp [h])))
    rw [ite_eq_right (show ¬ (u ∈ a.dom.elems) from hu), hnone]; rfl

/-- Total Boolean evaluation function extracted from `a : SortedMap Bool`. -/
def BoolAssign.eval (a : SortedMap Bool) (v : Nat) : Bool := (a.lookup? v).getD false

/-- `boolAssignToClause a` is falsified by `BoolAssign.eval a`. -/
theorem satFn_boolAssignToClause_false (a : SortedMap Bool) :
    (boolAssignToClause a).satFn (BoolAssign.eval a) = false := by
  rw [Clause.satFn_eq_false_iff]; intro v b hlu; rw [lookup_boolAssignToClause] at hlu
  cases ha : a.lookup? v with
  | none => simp [ha] at hlu
  | some bv => rw [ha] at hlu; simp only [Option.map_some, Option.some.injEq] at hlu
               rw [← hlu]; unfold BoolAssign.eval; rw [ha]; simp

/-- Any clause `c` with `c.dom = a.dom` falsified by `BoolAssign.eval a` equals `boolAssignToClause a`. -/
theorem eq_boolAssignToClause_of_satFn_false {c : Clause} {a : SortedMap Bool}
    (hdom : c.dom = a.dom) (hfals : c.satFn (BoolAssign.eval a) = false) : c = boolAssignToClause a := by
  refine SortedMap.ext (by rw [hdom, dom_boolAssignToClause]) fun v hv => ?_
  obtain ⟨bv, hbv⟩ := Option.isSome_iff_exists.mp ((SortedMap.isSome_lookup_iff_mem_dom a v).mpr (hdom ▸ hv))
  obtain ⟨bc, hbc⟩ := Option.isSome_iff_exists.mp ((SortedMap.isSome_lookup_iff_mem_dom c v).mpr hv)
  have hne := (Clause.satFn_eq_false_iff c (BoolAssign.eval a)).mp hfals v bc hbc
  have hev : BoolAssign.eval a v = bv := by unfold BoolAssign.eval; rw [hbv]; rfl
  rw [hev] at hne
  have hbc_eq : bc = !bv := by cases bc <;> cases bv <;> first | rfl | exact absurd hne (by decide)
  rw [hbc, lookup_boolAssignToClause, hbv, hbc_eq]; rfl

/-- Updating `boolAssignToClause` by erasing `y` commutes with `SortedMap.erase`. -/
@[simp] theorem erase_boolAssignToClause (a : SortedMap Bool) (y : Nat) :
    (boolAssignToClause a).erase y = boolAssignToClause (a.erase y) := by
  refine SortedMap.ext ?_ ?_
  · rw [SortedMap.dom_erase, dom_boolAssignToClause, dom_boolAssignToClause, SortedMap.dom_erase]
  · intro u hu
    rw [SortedMap.dom_erase, dom_boolAssignToClause, SortedSet.mem_erase] at hu
    rw [SortedMap.lookup_erase_of_ne hu.1, lookup_boolAssignToClause, lookup_boolAssignToClause,
      SortedMap.lookup_erase_of_ne hu.1]

/-- Complementary resolution lemma for `boolAssignToClause`. -/
theorem resolve_boolAssignToClause {a : SortedMap Bool} {S₀ S₁ : VarSet} {u : Nat}
    (hu₀ : ¬ (u ∈ S₀)) (hu₁ : ¬ (u ∈ S₁)) (hunion : S₀.union S₁ = a.dom) :
    Clause.resolveOn? (boolAssignToClause ((a.restrict S₀).insert u false))
      (boolAssignToClause ((a.restrict S₁).insert u true)) u = some (boolAssignToClause a) := by
  let α := boolAssignToClause ((a.restrict S₀).insert u false)
  let β := boolAssignToClause ((a.restrict S₁).insert u true)
  have hluα : α.lookup? u = some true := by
    dsimp only [α]; rw [lookup_boolAssignToClause, SortedMap.lookup_insert, ite_eq_left rfl]; rfl
  have hluβ : β.lookup? u = some false := by
    dsimp only [β]; rw [lookup_boolAssignToClause, SortedMap.lookup_insert, ite_eq_left rfl]; rfl
  have hu_in : ∀ {S_b bval w}, w ≠ u →
      w ∈ (boolAssignToClause ((a.restrict S_b).insert u bval)).dom → w ∈ S_b := fun hwu hw => by
    rw [dom_boolAssignToClause, SortedMap.dom_insert, SortedMap.dom_restrict, SortedSet.mem_insert,
      SortedSet.mem_inter] at hw; exact (hw.resolve_left hwu).2
  have hcomp : (α.dom.inter β.dom).elems.all (fun w => (w == u) || (α.lookup? w == β.lookup? w)) = true := by
    rw [List.all_eq_true]; intro w hw; change w ∈ α.dom.inter β.dom at hw; rw [SortedSet.mem_inter] at hw
    by_cases hwu : w = u
    · simp [hwu]
    · simp only [beq_false_of_ne hwu, Bool.false_or, beq_iff_eq, α, β, lookup_boolAssignToClause,
        SortedMap.lookup_insert, ite_eq_right hwu,
        SortedMap.lookup_restrict_of_mem (hu_in hwu hw.1), SortedMap.lookup_restrict_of_mem (hu_in hwu hw.2)]
  have hres : Clause.resolveOn? α β u = some (Clause.merge (α.erase u) (β.erase u)) := by
    unfold Clause.resolveOn?; rw [hluα, hluβ]; simp only [Bool.not_false, beq_self_eq_true, ↓reduceIte, hcomp]
  rw [hres]; congr 1; refine SortedMap.ext ?_ ?_
  · rw [Clause.dom_merge, SortedMap.dom_erase, SortedMap.dom_erase]
    simp only [α, β, dom_boolAssignToClause, SortedMap.dom_insert, SortedMap.dom_restrict]
    refine SortedSet.ext fun w => ?_
    rw [SortedSet.mem_union, SortedSet.mem_erase, SortedSet.mem_erase, SortedSet.mem_insert, SortedSet.mem_insert,
      SortedSet.mem_inter, SortedSet.mem_inter, ← hunion, SortedSet.mem_union]
    by_cases hwu : w = u
    · subst hwu; simp [hu₀, hu₁]
    · exact ⟨fun h => h.elim (fun h1 => Or.inl (h1.2.resolve_left hwu).2) (fun h2 => Or.inr (h2.2.resolve_left hwu).2),
        fun h => h.elim (fun h0 => Or.inl ⟨hwu, Or.inr ⟨Or.inl h0, h0⟩⟩)
          (fun h1 => Or.inr ⟨hwu, Or.inr ⟨Or.inr h1, h1⟩⟩)⟩
  · intro w hw; rw [Clause.lookup_merge]; by_cases hmem : w ∈ (α.erase u).dom
    · have hw' := (SortedSet.mem_erase u w α.dom).mp (SortedMap.dom_erase α u ▸ hmem)
      rw [ite_eq_left hmem, SortedMap.lookup_erase_of_ne hw'.1]
      simp [α, lookup_boolAssignToClause, SortedMap.lookup_insert, hw'.1,
        SortedMap.lookup_restrict_of_mem (hu_in hw'.1 hw'.2)]
    · rw [Clause.dom_merge, SortedSet.mem_union] at hw
      have hwβ := (SortedSet.mem_erase u w β.dom).mp (SortedMap.dom_erase β u ▸ (hw.resolve_left hmem))
      rw [ite_eq_right hmem, SortedMap.lookup_erase_of_ne hwβ.1]
      simp [β, lookup_boolAssignToClause, SortedMap.lookup_insert, hwβ.1,
        SortedMap.lookup_restrict_of_mem (hu_in hwβ.1 hwβ.2)]

end PNP.Chen14ClauseJudgementAndQResCore

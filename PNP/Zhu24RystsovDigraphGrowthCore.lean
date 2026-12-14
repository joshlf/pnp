/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Logic.Relation
import PNP.Moore56SequentialMachineCore
import PNP.Zhu24SyncLinearConeCore

/-!
# Zhu (`2024`) Rystsov Digraphs: Growth, Strong Components, and Sink-Component Potential

This module formalizes Section 3.1 of Yinfeng Zhu, *A Quadratic Upper Bound on the Reset
Thresholds of Synchronizing Automata Containing a Transitive Permutation Group*, 44th IARCS Annual
Conference on Foundations of Software Technology and Theoretical Computer Science
(*FSTTCS 2024*), LIPIcs Vol. 323, Art. 34, pp. 34:1–34:14
(`https://doi.org/10.4230/LIPIcs.FSTTCS.2024.34`, `https://doi.org/10.48550/arXiv.2407.08135`):

1. **Digraphs and components (`Sections 1–3`):** a digraph on a finite vertex set `V` is an arc
   relation `E : V → V → Prop`; `SC E` and `WC E` are the strong and weak connectivity
   equivalences, `sccSet`, `wccSet`, `sinkSet`, `sourceSet` are the finite sets of strongly
   connected, weakly connected, sink, and source components. `card_sinkSet_mono` is the
   condensation lemma: adding arcs never increases the number of sink components, because every
   sink component of the larger digraph contains a sink component of the smaller one.
2. **`A`-growth (`Section 4`):** `growth δ A E₀ i` is the arc set `E_i = {(p.w, q.w) : (p, q) ∈
   E₀, w ∈ A^{≤ i}}` of the `i`-th Rystsov digraph (`growth_iff_word`), with limit `growthInf`.
3. **Lemmas 15, 17, 18 (`Section 5`):** for a transitive group, `wc(Γ_∞) = sc(Γ_∞)`
   (`zhu24_lemma15`), `wc(Γ_{n-d-1}) = sc(Γ_∞)` (`zhu24_lemma17`), and every vertex has an
   in-arc and an out-arc in `Γ_{n-1}` (`zhu24_lemma18`).
4. **Lemmas 19–22 (`Sections 6–7`):** `zhu24_lemma19` is stated for every index `i ≥ 0`;
   `zhu24_lemma20` and `potential_descent` give the strict decrease of
   `f(i) = |SCC(Γ_i)| + |SinkC(Γ_i)|`; `zhu24_lemma21` and its sharpening
   `zhu24_lemma21_sharp` (`Γ_{n-1} = Γ_∞` when `E₀ ≠ ∅` and `d > n/3`) and `zhu24_lemma22`
   (`sc(Γ_{2n-3d-1}) = sc(Γ_∞)` when `d ≤ n/3`).
5. **Lemma 16 (`Section 8`):** the arc space `L(Γ) = span(χ_e)` has orthogonal complement
   `span(1_W : W ∈ WCC(Γ))` of dimension `|WCC(Γ)|` (`zhu24_lemma16`,
   `zhu24_lemma16_finrank`), and `dim L(Γ) = n - |WCC(Γ)|` (`finrank_arcSpace`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PNP.Zhu24RystsovDigraphGrowthCore

open PNP.Moore56SequentialMachineCore
open PNP.Zhu24SyncLinearConeCore

/-! ## Section 1: Stabilizing Chains -/

/-- If a sequence satisfies `X_i = X_{i+1} → X_{i+1} = X_{i+2}`, then it is constant from the
first index at which two consecutive terms agree. -/
theorem chain_stable_of_step {β : Type*} (X : ℕ → β)
    (hstep : ∀ i, X i = X (i + 1) → X (i + 1) = X (i + 2)) {i : ℕ} (h : X i = X (i + 1)) :
    ∀ j, X (i + j) = X i := by
  have hs : ∀ j, X (i + j) = X (i + j + 1) := by
    intro j
    induction j with
    | zero => exact h
    | succ j ih => exact hstep _ ih
  intro j
  induction j with
  | zero => rfl
  | succ j ih => exact (hs j).symm.trans ih

/-- **Strictly monotone potential bound.** Let `X` be a sequence that stays constant once two
consecutive terms agree, and let `ν` be a natural-valued potential that strictly decreases at
every step where `X` changes, is bounded below by `d`, and starts at most at `c`. Then `X` is
constant from index `c - d` on. -/
theorem chain_stable_of_measure {β : Type*} (X : ℕ → β) (ν : β → ℕ) (c d : ℕ)
    (hstep : ∀ i, X i = X (i + 1) → X (i + 1) = X (i + 2))
    (hν : ∀ i, X i ≠ X (i + 1) → ν (X (i + 1)) < ν (X i))
    (hd : ∀ i, d ≤ ν (X i)) (hc : ν (X 0) ≤ c) :
    ∀ j, c - d ≤ j → X j = X (c - d) := by
  have key : ∀ i, (∃ j, j < i ∧ X j = X (j + 1)) ∨ ν (X i) + i ≤ c := by
    intro i
    induction i with
    | zero => exact Or.inr (by omega)
    | succ i ih =>
      rcases ih with ⟨j, hj, hjeq⟩ | h
      · exact Or.inl ⟨j, by omega, hjeq⟩
      · by_cases hi : X i = X (i + 1)
        · exact Or.inl ⟨i, by omega, hi⟩
        · have h1 := hν i hi
          exact Or.inr (by omega)
  have hex : ∃ j, j ≤ c - d ∧ X j = X (j + 1) := by
    rcases key (c - d + 1) with ⟨j, hj, hjeq⟩ | h
    · exact ⟨j, by omega, hjeq⟩
    · have h1 := hd (c - d + 1)
      omega
  obtain ⟨j₀, hj₀, hjeq⟩ := hex
  have hst := chain_stable_of_step X hstep hjeq
  intro j hj
  have h1 := hst (j - j₀)
  have h2 := hst (c - d - j₀)
  have e1 : j₀ + (j - j₀) = j := by omega
  have e2 : j₀ + (c - d - j₀) = c - d := by omega
  rw [e1] at h1
  rw [e2] at h2
  rw [h1, h2]

/-! ## Section 2: Equivalence-Class Partitions of a Finite Set -/

section Classes

variable {V : Type*} [Fintype V]

/-- Membership in the set of classes: `D` is a class iff it is the class of some element. -/
theorem mem_relClasses_iff {R : V → V → Prop} {D : Finset V} :
    D ∈ relClasses R ↔ ∃ v, relClass R v = D := by
  classical
  simp only [relClasses, Finset.mem_image, Finset.mem_univ, true_and]

/-- A class containing `v` is the class of `v`. -/
theorem relClass_eq_of_mem {R : V → V → Prop} (hR : Equivalence R) {D : Finset V}
    (hD : D ∈ relClasses R) {v : V} (hv : v ∈ D) : relClass R v = D := by
  obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hD
  exact (relClass_eq_iff hR).mpr (hR.symm (mem_relClass.mp hv))

/-- Two classes sharing an element are equal. -/
theorem eq_of_mem_relClasses {R : V → V → Prop} (hR : Equivalence R) {D D' : Finset V}
    (hD : D ∈ relClasses R) (hD' : D' ∈ relClasses R) {x : V} (hx : x ∈ D) (hx' : x ∈ D') :
    D = D' := by
  rw [← relClass_eq_of_mem hR hD hx, relClass_eq_of_mem hR hD' hx']

/-- Every class is nonempty. -/
theorem nonempty_of_mem_relClasses {R : V → V → Prop} (hR : Equivalence R) {D : Finset V}
    (hD : D ∈ relClasses R) : D.Nonempty := by
  obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hD
  exact ⟨w, self_mem_relClass hR w⟩

/-- If `R₂` refines `R₁` and both have the same number of classes, then `R₁ = R₂`. -/
theorem refines_of_card_relClasses_eq {R₁ R₂ : V → V → Prop} (hR₁ : Equivalence R₁)
    (hR₂ : Equivalence R₂) (hsub : ∀ s t, R₂ s t → R₁ s t)
    (hcard : (relClasses R₁).card = (relClasses R₂).card) : ∀ s t, R₁ s t → R₂ s t := by
  intro s t h1
  by_contra h2
  have h3 := card_relClasses_lt_of_strict_refines hR₁ hR₂ hsub h1 h2
  omega

/-- Pointwise equivalent relations have the same set of classes. -/
theorem relClasses_congr {R₁ R₂ : V → V → Prop} (h : ∀ s t, R₁ s t ↔ R₂ s t) :
    relClasses R₁ = relClasses R₂ := by
  have hR : R₁ = R₂ := by
    funext s t
    exact propext (h s t)
  rw [hR]

/-- Pointwise equivalent relations have the same class at every element. -/
theorem relClass_congr {R₁ R₂ : V → V → Prop} (h : ∀ s t, R₁ s t ↔ R₂ s t) (v : V) :
    relClass R₁ v = relClass R₂ v := by
  ext t
  rw [mem_relClass, mem_relClass]
  exact h v t

/-- The class sizes of an equivalence relation on `V` add up to `|V|`. -/
theorem sum_card_relClasses {R : V → V → Prop} (hR : Equivalence R) :
    ∑ D ∈ relClasses R, D.card = Fintype.card V := by
  classical
  have himg : relClasses R = Finset.univ.image (relClass R) := by
    ext D
    simp only [relClasses, Finset.mem_image, Finset.mem_univ, true_and]
  rw [himg, ← Finset.card_univ, Finset.card_eq_sum_card_image (relClass R) Finset.univ]
  refine Finset.sum_congr rfl (fun D hD => ?_)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hD
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_relClass]
  rw [relClass_eq_iff hR]
  exact ⟨fun h => hR.symm h, fun h => hR.symm h⟩

/-- An injective self-map of a finite set that preserves a relation also reflects it. -/
theorem rel_reflect_of_injective {r : V → V → Prop} {f : V → V} (hf : Function.Injective f)
    (hpres : ∀ u v, r u v → r (f u) (f v)) : ∀ u v, r (f u) (f v) → r u v := by
  classical
  intro u v h
  let F : {p : V × V // r p.1 p.2} → {p : V × V // r p.1 p.2} :=
    fun p => ⟨(f p.1.1, f p.1.2), hpres _ _ p.2⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ heq
    have h1 : (f a, f b) = (f c, f d) := congrArg Subtype.val heq
    have h2 := Prod.mk.inj h1
    exact Subtype.ext (Prod.ext (hf h2.1) (hf h2.2))
  obtain ⟨⟨⟨a, b⟩, hab⟩, hp⟩ := (Finite.injective_iff_surjective.mp hF) ⟨(f u, f v), h⟩
  have h1 : (f a, f b) = (f u, f v) := congrArg Subtype.val hp
  have h2 := Prod.mk.inj h1
  have ha : a = u := hf h2.1
  have hb : b = v := hf h2.2
  rw [← ha, ← hb]
  exact hab

end Classes

/-! ## Section 3: Digraphs, Strong and Weak Connectivity, Sink and Source Components -/

section Digraph

variable {V : Type*}

/-- Strong connectivity `sc(Γ)`: `u` and `v` are joined by directed paths in both directions. -/
def SC (E : V → V → Prop) (u v : V) : Prop :=
  Relation.ReflTransGen E u v ∧ Relation.ReflTransGen E v u

/-- Weak connectivity `wc(Γ)`: `u` and `v` are joined by a path ignoring arc directions. -/
def WC (E : V → V → Prop) (u v : V) : Prop := Relation.EqvGen E u v

/-- Strong connectivity is an equivalence relation. -/
theorem SC_equivalence (E : V → V → Prop) : Equivalence (SC E) :=
  ⟨fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩,
    fun h => ⟨h.2, h.1⟩, fun h₁ h₂ => ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩⟩

/-- Weak connectivity is an equivalence relation. -/
theorem WC_equivalence (E : V → V → Prop) : Equivalence (WC E) :=
  Relation.EqvGen.is_equivalence E

/-- Directed reachability is monotone in the arc set. -/
theorem reach_mono {E E' : V → V → Prop} (h : ∀ x y, E x y → E' x y) {u v : V}
    (huv : Relation.ReflTransGen E u v) : Relation.ReflTransGen E' u v := by
  induction huv with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- A reflexive transitive relation containing all arcs contains directed reachability. -/
theorem reach_le_of_arcs {E r : V → V → Prop} (hrefl : ∀ x, r x x)
    (htrans : ∀ x y z, r x y → r y z → r x z) (h : ∀ x y, E x y → r x y) {u v : V}
    (huv : Relation.ReflTransGen E u v) : r u v := by
  induction huv with
  | refl => exact hrefl _
  | tail _ hbc ih => exact htrans _ _ _ ih (h _ _ hbc)

/-- An equivalence relation containing all arcs contains weak connectivity. -/
theorem WC_le_of_arcs {E r : V → V → Prop} (hr : Equivalence r) (h : ∀ x y, E x y → r x y)
    {u v : V} (huv : WC E u v) : r u v := by
  have huv' : Relation.EqvGen E u v := huv
  clear huv
  induction huv' with
  | rel x y hxy => exact h x y hxy
  | refl x => exact hr.refl x
  | symm x y _ ih => exact hr.symm ih
  | trans x y z _ _ ih₁ ih₂ => exact hr.trans ih₁ ih₂

/-- Every arc joins weakly connected vertices. -/
theorem WC_of_arc {E : V → V → Prop} {x y : V} (h : E x y) : WC E x y :=
  Relation.EqvGen.rel x y h

/-- Strong connectivity is monotone in the arc set. -/
theorem SC_mono {E E' : V → V → Prop} (h : ∀ x y, E x y → E' x y) {u v : V}
    (huv : SC E u v) : SC E' u v :=
  ⟨reach_mono h huv.1, reach_mono h huv.2⟩

/-- Weak connectivity is monotone in the arc set. -/
theorem WC_mono {E E' : V → V → Prop} (h : ∀ x y, E x y → E' x y) {u v : V}
    (huv : WC E u v) : WC E' u v :=
  WC_le_of_arcs (WC_equivalence E') (fun x y hxy => WC_of_arc (h x y hxy)) huv

/-- Directed reachability implies weak connectivity. -/
theorem WC_of_reach {E : V → V → Prop} {u v : V} (h : Relation.ReflTransGen E u v) :
    WC E u v :=
  reach_le_of_arcs (WC_equivalence E).refl (fun _ _ _ => (WC_equivalence E).trans)
    (fun _ _ hxy => WC_of_arc hxy) h

/-- Strong connectivity refines weak connectivity. -/
theorem SC_le_WC {E : V → V → Prop} {u v : V} (h : SC E u v) : WC E u v := WC_of_reach h.1

/-- Reversing all arcs does not change strong connectivity. -/
theorem SC_swap (E : V → V → Prop) : SC (Function.swap E) = SC E := by
  funext u v
  apply propext
  simp only [SC, Relation.reflTransGen_swap]
  exact and_comm

/-- Reversing all arcs does not change weak connectivity. -/
theorem WC_swap (E : V → V → Prop) : WC (Function.swap E) = WC E := by
  funext u v
  apply propext
  constructor
  · exact WC_le_of_arcs (WC_equivalence E)
      (fun x y hxy => (WC_equivalence E).symm (WC_of_arc (E := E) hxy))
  · exact WC_le_of_arcs (WC_equivalence (Function.swap E))
      (fun x y hxy => (WC_equivalence (Function.swap E)).symm
        (WC_of_arc (E := Function.swap E) (x := y) (y := x) hxy))

/-- The vertex `v` lies in a *sink* strongly connected component: no arc leaves its component. -/
def IsSinkV (E : V → V → Prop) (v : V) : Prop := ∀ x y, SC E v x → E x y → SC E v y

/-- A set closed under arcs is closed under directed reachability. -/
theorem reach_of_closed {E : V → V → Prop} {D : Finset V}
    (hcl : ∀ x ∈ D, ∀ y, E x y → y ∈ D) {x y : V} (hx : x ∈ D)
    (h : Relation.ReflTransGen E x y) : y ∈ D := by
  induction h with
  | refl => exact hx
  | tail _ hbc ih => exact hcl _ ih _ hbc

variable [Fintype V]

/-- The finite set of vertices reachable from `v` by a directed path. -/
noncomputable def reachSet (E : V → V → Prop) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => Relation.ReflTransGen E v u)

/-- Membership in `reachSet`. -/
theorem mem_reachSet {E : V → V → Prop} {u v : V} :
    u ∈ reachSet E v ↔ Relation.ReflTransGen E v u := by
  classical
  simp [reachSet]

/-- **Existence of sink components.** Every nonempty set of vertices closed under arcs contains
a vertex lying in a sink strongly connected component (a vertex with the fewest reachable
vertices). -/
theorem exists_sinkV_of_closed (E : V → V → Prop) (D : Finset V) (hD : D.Nonempty)
    (hcl : ∀ x ∈ D, ∀ y, E x y → y ∈ D) : ∃ v ∈ D, IsSinkV E v := by
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image D (fun v => (reachSet E v).card) hD
  refine ⟨v, hv, fun x y hvx hxy => ?_⟩
  have hvy : Relation.ReflTransGen E v y := hvx.1.tail hxy
  have hyD : y ∈ D := reach_of_closed hcl hv hvy
  have hsub : reachSet E y ⊆ reachSet E v :=
    fun z hz => mem_reachSet.mpr (hvy.trans (mem_reachSet.mp hz))
  have heq : reachSet E y = reachSet E v := Finset.eq_of_subset_of_card_le hsub (hmin y hyD)
  have hvmem : v ∈ reachSet E y := by
    rw [heq]
    exact mem_reachSet.mpr Relation.ReflTransGen.refl
  exact ⟨hvy, mem_reachSet.mp hvmem⟩

/-- The set `SCC(Γ)` of strongly connected components. -/
noncomputable def sccSet (E : V → V → Prop) : Finset (Finset V) := relClasses (SC E)

/-- The set `WCC(Γ)` of weakly connected components. -/
noncomputable def wccSet (E : V → V → Prop) : Finset (Finset V) := relClasses (WC E)

/-- The set `SinkC(Γ)` of sink components: strongly connected components with no leaving arc. -/
noncomputable def sinkSet (E : V → V → Prop) : Finset (Finset V) := by
  classical
  exact (sccSet E).filter (fun D => ∀ x ∈ D, ∀ y, E x y → y ∈ D)

/-- The set of source components: strongly connected components with no entering arc. -/
noncomputable def sourceSet (E : V → V → Prop) : Finset (Finset V) :=
  sinkSet (Function.swap E)

/-- Membership in `SinkC(Γ)`. -/
theorem mem_sinkSet {E : V → V → Prop} {D : Finset V} :
    D ∈ sinkSet E ↔ D ∈ sccSet E ∧ ∀ x ∈ D, ∀ y, E x y → y ∈ D := by
  classical
  simp [sinkSet]

/-- Reversing all arcs does not change the set of strongly connected components. -/
theorem sccSet_swap (E : V → V → Prop) : sccSet (Function.swap E) = sccSet E := by
  unfold sccSet
  rw [SC_swap]

/-- Reversing all arcs does not change the set of weakly connected components. -/
theorem wccSet_swap (E : V → V → Prop) : wccSet (Function.swap E) = wccSet E := by
  unfold wccSet
  rw [WC_swap]

/-- Membership in the set of source components. -/
theorem mem_sourceSet {E : V → V → Prop} {D : Finset V} :
    D ∈ sourceSet E ↔ D ∈ sccSet E ∧ ∀ y ∈ D, ∀ x, E x y → x ∈ D := by
  unfold sourceSet
  rw [mem_sinkSet, sccSet_swap]

/-- Sink components are strongly connected components. -/
theorem sinkSet_subset_sccSet (E : V → V → Prop) : sinkSet E ⊆ sccSet E :=
  fun _ hD => (mem_sinkSet.mp hD).1

/-- Source components are strongly connected components. -/
theorem sourceSet_subset_sccSet (E : V → V → Prop) : sourceSet E ⊆ sccSet E :=
  fun _ hD => (mem_sourceSet.mp hD).1

/-- The component of `v` is a sink component iff `v` is a sink vertex. -/
theorem relClass_mem_sinkSet_iff {E : V → V → Prop} {v : V} :
    relClass (SC E) v ∈ sinkSet E ↔ IsSinkV E v := by
  rw [mem_sinkSet]
  constructor
  · rintro ⟨_, h⟩ x y hvx hxy
    exact mem_relClass.mp (h x (mem_relClass.mpr hvx) y hxy)
  · intro h
    exact ⟨relClass_mem_relClasses (SC E) v,
      fun x hx y hxy => mem_relClass.mpr (h x y (mem_relClass.mp hx) hxy)⟩

/-- **Disjoint closed sets inject into sink components.** A family of pairwise disjoint nonempty
vertex sets, each closed under arcs, has at most as many members as there are sink components:
each member contains a sink component. -/
theorem card_le_card_sinkSet (E : V → V → Prop) (F : Finset (Finset V))
    (hne : ∀ D ∈ F, D.Nonempty) (hcl : ∀ D ∈ F, ∀ x ∈ D, ∀ y, E x y → y ∈ D)
    (hdisj : ∀ D ∈ F, ∀ D' ∈ F, ∀ x, x ∈ D → x ∈ D' → D = D') :
    F.card ≤ (sinkSet E).card := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have hF : F = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨D, hD⟩
      obtain ⟨x, _⟩ := hne D hD
      exact hV.elim x
    rw [hF, Finset.card_empty]
    exact Nat.zero_le _
  · have key : ∀ D ∈ F, ∃ v, v ∈ D ∧ IsSinkV E v := fun D hD => by
      obtain ⟨v, hv, hs⟩ := exists_sinkV_of_closed E D (hne D hD) (hcl D hD)
      exact ⟨v, hv, hs⟩
    choose! f hf using key
    refine Finset.card_le_card_of_injOn (fun D => relClass (SC E) (f D)) ?_ ?_
    · intro D hD
      exact relClass_mem_sinkSet_iff.mpr (hf D hD).2
    · intro D hD D' hD' heq
      have heq' : relClass (SC E) (f D) = relClass (SC E) (f D') := heq
      have h1 : f D ∈ relClass (SC E) (f D') := by
        rw [← heq']
        exact self_mem_relClass (SC_equivalence E) (f D)
      have h2 : f D ∈ D' :=
        reach_of_closed (hcl D' hD') (hf D' hD').1 (mem_relClass.mp h1).1
      exact hdisj D hD D' hD' (f D) (hf D hD).1 h2

/-- **Condensation monotonicity of sink components.** If `E ⊆ E'` then
`|SinkC(E')| ≤ |SinkC(E)|`: every sink component of the larger digraph contains at least one
sink component of the smaller digraph, even when strongly connected components merge. -/
theorem card_sinkSet_mono {E E' : V → V → Prop} (h : ∀ x y, E x y → E' x y) :
    (sinkSet E').card ≤ (sinkSet E).card := by
  refine card_le_card_sinkSet E (sinkSet E') ?_ ?_ ?_
  · intro D hD
    exact nonempty_of_mem_relClasses (SC_equivalence E') (mem_sinkSet.mp hD).1
  · intro D hD x hx y hxy
    exact (mem_sinkSet.mp hD).2 x hx y (h x y hxy)
  · intro D hD D' hD' x hx hx'
    exact eq_of_mem_relClasses (SC_equivalence E') (mem_sinkSet.mp hD).1
      (mem_sinkSet.mp hD').1 hx hx'

/-- Every weakly connected component contains a sink component. -/
theorem card_wccSet_le_card_sinkSet (E : V → V → Prop) :
    (wccSet E).card ≤ (sinkSet E).card := by
  refine card_le_card_sinkSet E (wccSet E) ?_ ?_ ?_
  · intro D hD
    exact nonempty_of_mem_relClasses (WC_equivalence E) hD
  · intro D hD x hx y hxy
    obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hD
    exact mem_relClass.mpr ((WC_equivalence E).trans (mem_relClass.mp hx) (WC_of_arc hxy))
  · intro D hD D' hD' x hx hx'
    exact eq_of_mem_relClasses (WC_equivalence E) hD hD' hx hx'

/-- Every weakly connected component contains a source component. -/
theorem card_wccSet_le_card_sourceSet (E : V → V → Prop) :
    (wccSet E).card ≤ (sourceSet E).card := by
  rw [← wccSet_swap]
  exact card_wccSet_le_card_sinkSet (Function.swap E)

/-- A strongly connected component closed under arcs in both directions contains the whole
weakly connected component of each of its vertices. -/
theorem relClass_WC_subset_of_closed {E : V → V → Prop} {D : Finset V}
    (hf : ∀ x ∈ D, ∀ y, E x y → y ∈ D) (hb : ∀ y ∈ D, ∀ x, E x y → x ∈ D) {v : V}
    (hv : v ∈ D) : relClass (WC E) v ⊆ D := by
  have key : ∀ x y, WC E x y → (x ∈ D ↔ y ∈ D) :=
    fun x y hxy => WC_le_of_arcs (r := fun x y => x ∈ D ↔ y ∈ D)
      ⟨fun _ => Iff.rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩
      (fun x y hxy => ⟨fun hx => hf x hx y hxy, fun hy => hb y hy x hxy⟩) hxy
  intro u hu
  exact (key v u (mem_relClass.mp hu)).mp hv

/-- **Counting components.** If every strongly connected component `D` has at least
`1 + [D is a sink] + [D is a source]` vertices, then
`|SCC(Γ)| + |SinkC(Γ)| + |WCC(Γ)| ≤ n`. -/
theorem card_scc_add_sink_add_wcc_le (E : V → V → Prop)
    (hbound : ∀ D ∈ sccSet E, ∀ a b : ℕ, (D ∈ sinkSet E → a = 1) → (D ∉ sinkSet E → a = 0) →
      (D ∈ sourceSet E → b = 1) → (D ∉ sourceSet E → b = 0) → 1 + a + b ≤ D.card) :
    (sccSet E).card + (sinkSet E).card + (wccSet E).card ≤ Fintype.card V := by
  classical
  have hsink : (sinkSet E).card = ∑ D ∈ sccSet E, if D ∈ sinkSet E then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (sinkSet_subset_sccSet E),
      Finset.card_eq_sum_ones]
  have hsource : (sourceSet E).card = ∑ D ∈ sccSet E, if D ∈ sourceSet E then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (sourceSet_subset_sccSet E),
      Finset.card_eq_sum_ones]
  have hsum : ∑ D ∈ sccSet E,
      (1 + (if D ∈ sinkSet E then 1 else 0) + (if D ∈ sourceSet E then 1 else 0)) ≤
        ∑ D ∈ sccSet E, D.card := by
    refine Finset.sum_le_sum (fun D hD => ?_)
    exact hbound D hD _ _ (fun h => by simp only [h, ↓reduceIte])
      (fun h => by simp only [h, ↓reduceIte]) (fun h => by simp only [h, ↓reduceIte])
      (fun h => by simp only [h, ↓reduceIte])
  have hn : ∑ D ∈ sccSet E, D.card = Fintype.card V := sum_card_relClasses (SC_equivalence E)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsink, ← hsource, hn,
    Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hw := card_wccSet_le_card_sourceSet E
  omega

end Digraph

/-! ## Section 4: `A`-Growth of a Digraph (Rystsov Digraphs) -/

section Growth

variable {V α : Type*} {δ : V → α → V} {A : Set α} {E₀ : V → V → Prop}

/-- The `A`-growth `Γ_0, Γ_1, …` of a digraph `Γ_0 = (V, E₀)`: `E_{i+1} = E_i ∪ E_i.A`, where the
letters of `A` act on vertices through `δ`. -/
def growth (δ : V → α → V) (A : Set α) (E₀ : V → V → Prop) : ℕ → V → V → Prop
  | 0 => E₀
  | i + 1 => fun x y => growth δ A E₀ i x y ∨
      ∃ a ∈ A, ∃ p q, growth δ A E₀ i p q ∧ x = δ p a ∧ y = δ q a

/-- The limit digraph `Γ_∞` of the `A`-growth: the union of all arc sets `E_i`. -/
def growthInf (δ : V → α → V) (A : Set α) (E₀ : V → V → Prop) (x y : V) : Prop :=
  ∃ i, growth δ A E₀ i x y

/-- `E_i ⊆ E_{i+1}`. -/
theorem growth_le_succ {i : ℕ} {x y : V} (h : growth δ A E₀ i x y) :
    growth δ A E₀ (i + 1) x y := Or.inl h

/-- The arc sets of an `A`-growth are increasing. -/
theorem growth_mono {i j : ℕ} (hij : i ≤ j) {x y : V} (h : growth δ A E₀ i x y) :
    growth δ A E₀ j x y := by
  induction hij with
  | refl => exact h
  | step _ ih => exact growth_le_succ ih

/-- A letter of `A` maps arcs of `Γ_i` to arcs of `Γ_{i+1}`. -/
theorem growth_step {a : α} (ha : a ∈ A) {i : ℕ} {p q : V} (h : growth δ A E₀ i p q) :
    growth δ A E₀ (i + 1) (δ p a) (δ q a) := Or.inr ⟨a, ha, p, q, h, rfl, rfl⟩

/-- A word `u` over `A` maps arcs of `Γ_i` to arcs of `Γ_{i + |u|}`. -/
theorem growth_word {u : List α} (hu : WordIn A u) :
    ∀ {i : ℕ} {p q : V}, growth δ A E₀ i p q →
      growth δ A E₀ (i + u.length) (runW δ p u) (runW δ q u) := by
  induction u with
  | nil =>
    intro i p q h
    exact h
  | cons a u ih =>
    intro i p q h
    have hu' := wordIn_cons.mp hu
    have h1 := ih hu'.2 (growth_step hu'.1 h)
    have e : i + (a :: u).length = i + 1 + u.length := by
      rw [List.length_cons]
      omega
    rw [e]
    exact h1

/-- **Word description of the `A`-growth.** `E_i = {(p.w, q.w) : (p, q) ∈ E₀, w ∈ A^{≤ i}}`. -/
theorem growth_iff_word {i : ℕ} {x y : V} :
    growth δ A E₀ i x y ↔ ∃ u : List α, WordIn A u ∧ u.length ≤ i ∧
      ∃ p q, E₀ p q ∧ x = runW δ p u ∧ y = runW δ q u := by
  constructor
  · intro h
    induction i generalizing x y with
    | zero => exact ⟨[], wordIn_nil A, le_rfl, x, y, h, rfl, rfl⟩
    | succ i ih =>
      rcases h with h | ⟨a, ha, p', q', hpq, rfl, rfl⟩
      · obtain ⟨u, hu, hlen, p, q, hpq, hx, hy⟩ := ih h
        exact ⟨u, hu, hlen.trans (Nat.le_succ i), p, q, hpq, hx, hy⟩
      · obtain ⟨u, hu, hlen, p, q, hE, rfl, rfl⟩ := ih hpq
        refine ⟨u ++ [a], wordIn_append hu (wordIn_cons.mpr ⟨ha, wordIn_nil A⟩), ?_, p, q, hE,
          (runW_concat δ p u a).symm, (runW_concat δ q u a).symm⟩
        rw [List.length_append, List.length_singleton]
        omega
  · rintro ⟨u, hu, hlen, p, q, hpq, rfl, rfl⟩
    have h0 : growth δ A E₀ 0 p q := hpq
    have h1 := growth_word hu h0
    exact growth_mono (by omega) h1

/-- If `E_{i+1} = E_i` then `E_{i+2} = E_{i+1}`. -/
theorem growth_stable_step {i : ℕ}
    (h : ∀ x y, growth δ A E₀ (i + 1) x y → growth δ A E₀ i x y) :
    ∀ x y, growth δ A E₀ (i + 2) x y → growth δ A E₀ (i + 1) x y := by
  rintro x y (h1 | ⟨a, ha, p, q, hpq, rfl, rfl⟩)
  · exact h1
  · exact growth_step ha (h p q hpq)

/-- Function-equality form of `growth_stable_step`. -/
theorem growth_eq_step {i : ℕ} (h : growth δ A E₀ i = growth δ A E₀ (i + 1)) :
    growth δ A E₀ (i + 1) = growth δ A E₀ (i + 2) := by
  funext x y
  apply propext
  refine ⟨growth_le_succ, growth_stable_step (fun x y hxy => ?_) x y⟩
  rw [h]
  exact hxy

/-- Every arc of `Γ_i` is an arc of `Γ_∞`. -/
theorem growthInf_of_growth {i : ℕ} {x y : V} (h : growth δ A E₀ i x y) :
    growthInf δ A E₀ x y := ⟨i, h⟩

/-- A word over `A` maps arcs of `Γ_∞` to arcs of `Γ_∞`. -/
theorem growthInf_word {u : List α} (hu : WordIn A u) {p q : V} (h : growthInf δ A E₀ p q) :
    growthInf δ A E₀ (runW δ p u) (runW δ q u) := by
  obtain ⟨i, hi⟩ := h
  exact ⟨_, growth_word hu hi⟩

/-- A word over `A` maps directed paths of `Γ_∞` to directed paths of `Γ_∞`. -/
theorem reach_growthInf_word {u : List α} (hu : WordIn A u) {x y : V}
    (h : Relation.ReflTransGen (growthInf δ A E₀) x y) :
    Relation.ReflTransGen (growthInf δ A E₀) (runW δ x u) (runW δ y u) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (growthInf_word hu hbc)

/-- A word over `A` preserves strong connectivity in `Γ_∞`. -/
theorem SC_growthInf_word {u : List α} (hu : WordIn A u) {x y : V}
    (h : SC (growthInf δ A E₀) x y) :
    SC (growthInf δ A E₀) (runW δ x u) (runW δ y u) :=
  ⟨reach_growthInf_word hu h.1, reach_growthInf_word hu h.2⟩

/-- A letter of `A` maps directed paths of `Γ_i` to directed paths of `Γ_{i+1}`. -/
theorem reach_growth_step {a : α} (ha : a ∈ A) {i : ℕ} {x y : V}
    (h : Relation.ReflTransGen (growth δ A E₀ i) x y) :
    Relation.ReflTransGen (growth δ A E₀ (i + 1)) (δ x a) (δ y a) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (growth_step ha hbc)

/-- A letter of `A` maps strongly connected pairs of `Γ_i` to strongly connected pairs of
`Γ_{i+1}`. -/
theorem SC_growth_step {a : α} (ha : a ∈ A) {i : ℕ} {x y : V}
    (h : SC (growth δ A E₀ i) x y) : SC (growth δ A E₀ (i + 1)) (δ x a) (δ y a) :=
  ⟨reach_growth_step ha h.1, reach_growth_step ha h.2⟩

/-- A letter of `A` maps weakly connected pairs of `Γ_i` to weakly connected pairs of
`Γ_{i+1}`. -/
theorem WC_growth_step {a : α} (ha : a ∈ A) {i : ℕ} {p q : V}
    (h : WC (growth δ A E₀ i) p q) : WC (growth δ A E₀ (i + 1)) (δ p a) (δ q a) :=
  WC_le_of_arcs (r := fun p q => WC (growth δ A E₀ (i + 1)) (δ p a) (δ q a))
    ⟨fun _ => (WC_equivalence _).refl _, fun h => (WC_equivalence _).symm h,
      fun h₁ h₂ => (WC_equivalence _).trans h₁ h₂⟩
    (fun _ _ hxy => WC_of_arc (growth_step ha hxy)) h

/-- If `wc(Γ_i) = wc(Γ_{i+1})` then `wc(Γ_{i+1}) = wc(Γ_{i+2})`. -/
theorem WC_growth_eq_step {i : ℕ}
    (h : WC (growth δ A E₀ i) = WC (growth δ A E₀ (i + 1))) :
    WC (growth δ A E₀ (i + 1)) = WC (growth δ A E₀ (i + 2)) := by
  funext u v
  apply propext
  constructor
  · exact WC_mono (fun _ _ => growth_le_succ)
  · refine WC_le_of_arcs (WC_equivalence _) ?_
    rintro x y (h1 | ⟨a, ha, p, q, hpq, rfl, rfl⟩)
    · exact WC_of_arc h1
    · have h2 : WC (growth δ A E₀ i) p q := by
        rw [h]
        exact WC_of_arc hpq
      exact WC_growth_step ha h2

/-- Loop-freeness is preserved by the growth under permutation letters. -/
theorem growth_irrefl (hA : ∀ a ∈ A, IsPermLetter δ a) (h0 : ∀ v, ¬ E₀ v v) :
    ∀ (i : ℕ) (v : V), ¬ growth δ A E₀ i v v := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    rintro v (h | ⟨a, ha, p, q, hpq, hp, hq⟩)
    · exact ih v h
    · have hpq' : p = q := hA a ha (hp.symm.trans hq)
      rw [hpq'] at hpq
      exact ih q hpq

/-- The limit digraph `Γ_∞` is loop-free when `Γ_0` is. -/
theorem growthInf_irrefl (hA : ∀ a ∈ A, IsPermLetter δ a) (h0 : ∀ v, ¬ E₀ v v) (v : V) :
    ¬ growthInf δ A E₀ v v := fun ⟨i, h⟩ => growth_irrefl hA h0 i v h

variable [Fintype V]

/-- The growth is eventually constant: some `Γ_N` already contains every arc of `Γ_∞`. -/
theorem exists_growth_eq_growthInf (δ : V → α → V) (A : Set α) (E₀ : V → V → Prop) :
    ∃ N, ∀ x y, growthInf δ A E₀ x y → growth δ A E₀ N x y := by
  classical
  have hex : ∀ p : V × V, ∃ i, growthInf δ A E₀ p.1 p.2 → growth δ A E₀ i p.1 p.2 := by
    intro p
    by_cases h : growthInf δ A E₀ p.1 p.2
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun _ => hi⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose idx hidx using hex
  refine ⟨Finset.univ.sup idx, fun x y h => ?_⟩
  exact growth_mono (Finset.le_sup (f := idx) (Finset.mem_univ (x, y))) (hidx (x, y) h)

/-- **Short transitivity words.** If the letters `A` generate a transitive action on `V`, any two
vertices are joined by a word over `A` of length at most `|V| - 1`. -/
theorem exists_word_le_card (δ : V → α → V) (A : Set α) (htrans : IsTransOn δ A) (p q : V) :
    ∃ u : List α, WordIn A u ∧ u.length ≤ Fintype.card V - 1 ∧ runW δ p u = q := by
  classical
  let X : ℕ → Finset V := fun i => Finset.univ.filter
    (fun q => ∃ u : List α, WordIn A u ∧ u.length ≤ i ∧ runW δ p u = q)
  have hXmem : ∀ i q, q ∈ X i ↔ ∃ u : List α, WordIn A u ∧ u.length ≤ i ∧ runW δ p u = q := by
    intro i q
    simp [X]
  have hmono : ∀ i, X i ⊆ X (i + 1) := by
    intro i q hq
    obtain ⟨u, hu, hlen, hq⟩ := (hXmem i q).mp hq
    exact (hXmem _ q).mpr ⟨u, hu, by omega, hq⟩
  have hstep : ∀ i, X i = X (i + 1) → X (i + 1) = X (i + 2) := by
    intro i h
    apply Finset.Subset.antisymm (hmono (i + 1))
    intro q hq
    obtain ⟨u, hu, hlen, rfl⟩ := (hXmem _ q).mp hq
    rcases List.eq_nil_or_concat' u with rfl | ⟨u', a, rfl⟩
    · exact (hXmem _ _).mpr ⟨[], wordIn_nil A, Nat.zero_le _, rfl⟩
    · have hlen' : u'.length ≤ i + 1 := by
        rw [List.length_append, List.length_singleton] at hlen
        omega
      have hu' : WordIn A u' := fun b hb => hu b (List.mem_append_left _ hb)
      have ha : a ∈ A := hu a (List.mem_append_right _ List.mem_cons_self)
      have h1 : runW δ p u' ∈ X i := by
        rw [h]
        exact (hXmem _ _).mpr ⟨u', hu', hlen', rfl⟩
      obtain ⟨u'', hu'', hlen'', heq⟩ := (hXmem _ _).mp h1
      refine (hXmem _ _).mpr
        ⟨u'' ++ [a], wordIn_append hu'' (wordIn_cons.mpr ⟨ha, wordIn_nil A⟩), ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]
        omega
      · rw [runW_concat, runW_concat, heq]
  have hν : ∀ i, X i ≠ X (i + 1) →
      Fintype.card V - (X (i + 1)).card < Fintype.card V - (X i).card := by
    intro i hne
    have hss : X i ⊂ X (i + 1) := Finset.ssubset_iff_subset_ne.mpr ⟨hmono i, hne⟩
    have h1 := Finset.card_lt_card hss
    have h2 := Finset.card_le_univ (X (i + 1))
    omega
  have h0 : p ∈ X 0 := (hXmem 0 p).mpr ⟨[], wordIn_nil A, le_rfl, rfl⟩
  have hc : Fintype.card V - (X 0).card ≤ Fintype.card V - 1 := by
    have hpos := Finset.card_pos.mpr ⟨p, h0⟩
    omega
  have hstab := chain_stable_of_measure X (fun S => Fintype.card V - S.card)
    (Fintype.card V - 1) 0 hstep hν (fun _ => Nat.zero_le _) hc
  rw [Nat.sub_zero] at hstab
  obtain ⟨u, hu, rfl⟩ := htrans p q
  have hq : runW δ p u ∈ X (max u.length (Fintype.card V - 1)) :=
    (hXmem _ _).mpr ⟨u, hu, le_max_left _ _, rfl⟩
  rw [hstab _ (le_max_right _ _)] at hq
  exact (hXmem _ _).mp hq

/-! ## Section 5: Lemmas 15, 17, 18 -/

/-- Core of Lemma 15: for a transitive group, every arc `(u, v)` of `Γ_∞` lies on a directed
cycle, i.e. `v` reaches `u` in `Γ_∞`. A group element carrying `u` to `v` injects the set `R(u)`
of vertices reachable from `u` into `R(v) ⊆ R(u)`. -/
theorem zhu24_lemma15_arc (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) {u v : V} (h : growthInf δ A E₀ u v) :
    Relation.ReflTransGen (growthInf δ A E₀) v u := by
  obtain ⟨g, hg, hgv⟩ := htrans u v
  have hsub : reachSet (growthInf δ A E₀) v ⊆ reachSet (growthInf δ A E₀) u :=
    fun z hz => mem_reachSet.mpr (Relation.ReflTransGen.head h (mem_reachSet.mp hz))
  have hcard : (reachSet (growthInf δ A E₀) u).card ≤ (reachSet (growthInf δ A E₀) v).card := by
    refine Finset.card_le_card_of_injOn (fun x => runW δ x g) ?_
      ((runW_injective δ hA hg).injOn)
    intro x hx
    have hx' := mem_reachSet.mp (Finset.mem_coe.mp hx)
    have h1 := reach_growthInf_word hg hx'
    rw [hgv] at h1
    exact Finset.mem_coe.mpr (mem_reachSet.mpr h1)
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hu : u ∈ reachSet (growthInf δ A E₀) v := by
    rw [heq]
    exact mem_reachSet.mpr Relation.ReflTransGen.refl
  exact mem_reachSet.mp hu

/-- **Lemma 15.** If the group generated by the permutation letters `A` is transitive, then
`wc(Γ_∞) = sc(Γ_∞)`. -/
theorem zhu24_lemma15 (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (u v : V) :
    WC (growthInf δ A E₀) u v ↔ SC (growthInf δ A E₀) u v :=
  ⟨fun h => WC_le_of_arcs (SC_equivalence _)
    (fun _ _ hxy => ⟨Relation.ReflTransGen.single hxy,
      zhu24_lemma15_arc δ A hA htrans E₀ hxy⟩) h, SC_le_WC⟩

/-- **Lemma 17.** Let `d = |SCC(Γ_∞)|`. If `E₀` is nonempty and loop-free and the group
generated by `A` is transitive, then `wc(Γ_{n-d-1}) = wc(Γ_∞) = sc(Γ_∞)`. The number of weakly
connected components (equivalently `n - dim L(Γ_i)`) strictly drops until `wc` stabilizes. -/
theorem zhu24_lemma17 (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (hirr : ∀ v, ¬ E₀ v v)
    (hne : ∃ p q, E₀ p q) (u v : V) :
    WC (growth δ A E₀ (Fintype.card V - (sccSet (growthInf δ A E₀)).card - 1)) u v ↔
      SC (growthInf δ A E₀) u v := by
  have hν : ∀ i, WC (growth δ A E₀ i) ≠ WC (growth δ A E₀ (i + 1)) →
      (relClasses (WC (growth δ A E₀ (i + 1)))).card <
        (relClasses (WC (growth δ A E₀ i))).card := by
    intro i hne'
    have hex : ∃ s t, WC (growth δ A E₀ (i + 1)) s t ∧ ¬ WC (growth δ A E₀ i) s t := by
      by_contra hno
      apply hne'
      funext s t
      apply propext
      refine ⟨WC_mono (fun _ _ => growth_le_succ), fun h => ?_⟩
      by_contra h'
      exact hno ⟨s, t, h, h'⟩
    obtain ⟨s, t, h1, h2⟩ := hex
    exact card_relClasses_lt_of_strict_refines (WC_equivalence _) (WC_equivalence _)
      (fun _ _ => WC_mono (fun _ _ => growth_le_succ)) h1 h2
  have hinf : ∀ i s t, WC (growth δ A E₀ i) s t → SC (growthInf δ A E₀) s t :=
    fun i s t h => (zhu24_lemma15 δ A hA htrans E₀ s t).mp
      (WC_mono (fun _ _ hxy => ⟨i, hxy⟩) h)
  have hd : ∀ i, (sccSet (growthInf δ A E₀)).card ≤
      (relClasses (WC (growth δ A E₀ i))).card :=
    fun i => card_relClasses_le_of_refines (SC_equivalence _) (WC_equivalence _) (hinf i)
  have hc : (relClasses (WC (growth δ A E₀ 0))).card ≤ Fintype.card V - 1 := by
    obtain ⟨p, q, hpq⟩ := hne
    have hle := card_relClasses_le (WC (growth δ A E₀ 0))
    have hneq : (relClasses (WC (growth δ A E₀ 0))).card ≠ Fintype.card V := by
      intro heq
      have hpq' : p = q :=
        eq_of_card_relClasses_eq (WC_equivalence _) heq (WC_of_arc (E := growth δ A E₀ 0) hpq)
      rw [hpq'] at hpq
      exact hirr q hpq
    omega
  have hstab := chain_stable_of_measure (fun i => WC (growth δ A E₀ i))
    (fun R => (relClasses R).card) (Fintype.card V - 1) (sccSet (growthInf δ A E₀)).card
    (fun _ => WC_growth_eq_step) hν hd hc
  have hidx : Fintype.card V - (sccSet (growthInf δ A E₀)).card - 1 =
      Fintype.card V - 1 - (sccSet (growthInf δ A E₀)).card := by omega
  rw [hidx]
  constructor
  · exact hinf _ u v
  · intro h
    have hW := (zhu24_lemma15 δ A hA htrans E₀ u v).mpr h
    obtain ⟨N, hN⟩ := exists_growth_eq_growthInf δ A E₀
    have h1 : WC (growth δ A E₀ N) u v := WC_mono hN hW
    have h2 : WC (growth δ A E₀
        (max N (Fintype.card V - 1 - (sccSet (growthInf δ A E₀)).card))) u v :=
      WC_mono (fun _ _ => growth_mono (le_max_left _ _)) h1
    have h3 : WC (growth δ A E₀
        (max N (Fintype.card V - 1 - (sccSet (growthInf δ A E₀)).card))) =
        WC (growth δ A E₀ (Fintype.card V - 1 - (sccSet (growthInf δ A E₀)).card)) :=
      hstab _ (le_max_right _ _)
    rw [h3] at h2
    exact h2

/-- **Lemma 18.** If `E₀` is nonempty and the group generated by `A` is transitive, every vertex
`v` has an out-arc `(v, p)` and an in-arc `(q, v)` in `Γ_{n-1}`. -/
theorem zhu24_lemma18 (δ : V → α → V) (A : Set α) (htrans : IsTransOn δ A)
    (E₀ : V → V → Prop) (hne : ∃ p q, E₀ p q) (v : V) :
    ∃ p q, growth δ A E₀ (Fintype.card V - 1) v p ∧ growth δ A E₀ (Fintype.card V - 1) q v := by
  obtain ⟨x, y, hxy⟩ := hne
  obtain ⟨w, hw, hwlen, hwv⟩ := exists_word_le_card δ A htrans x v
  obtain ⟨w', hw', hwlen', hwv'⟩ := exists_word_le_card δ A htrans y v
  exact ⟨runW δ y w, runW δ x w',
    growth_iff_word.mpr ⟨w, hw, hwlen, x, y, hxy, hwv.symm, rfl⟩,
    growth_iff_word.mpr ⟨w', hw', hwlen', x, y, hxy, rfl, hwv'.symm⟩⟩

/-! ## Section 6: Lemmas 19 and 20 — Strict Decrease of the Sink-Component Potential -/

/-- **Lemma 19 (for every index `i ≥ 0`).** If `sc(Γ_{i+1}) = sc(Γ_i) ≠ sc(Γ_∞)` and the group
generated by `A` is transitive, then some vertex `p` in a non-sink strongly connected component
`C` of `Γ_i` and some letter `a ∈ A` have `p.a` in a sink component of `Γ_i` (so `C.a` is a sink
component). -/
theorem zhu24_lemma19 (δ : V → α → V) (A : Set α) (htrans : IsTransOn δ A)
    (E₀ : V → V → Prop) (i : ℕ)
    (hsc : ∀ u v, SC (growth δ A E₀ (i + 1)) u v → SC (growth δ A E₀ i) u v)
    (hne : ¬ ∀ u v, SC (growthInf δ A E₀) u v → SC (growth δ A E₀ i) u v) :
    ∃ p, ∃ a ∈ A, ¬ IsSinkV (growth δ A E₀ i) p ∧ IsSinkV (growth δ A E₀ i) (δ p a) := by
  have hinv : ∀ a ∈ A, ∀ u v, SC (growth δ A E₀ i) u v →
      SC (growth δ A E₀ i) (δ u a) (δ v a) :=
    fun a ha u v h => hsc _ _ (SC_growth_step ha h)
  by_cases hall : ∀ p, IsSinkV (growth δ A E₀ i) p
  · exfalso
    apply hne
    have harc : ∀ x y, growth δ A E₀ i x y → SC (growth δ A E₀ i) x y :=
      fun x y hxy => hall x x y ((SC_equivalence _).refl x) hxy
    have hallj : ∀ j x y, growth δ A E₀ (i + j) x y → SC (growth δ A E₀ i) x y := by
      intro j
      induction j with
      | zero => exact harc
      | succ j ih =>
        rintro x y (h | ⟨a, ha, p, q, hpq, rfl, rfl⟩)
        · exact ih x y h
        · exact hinv a ha p q (ih p q hpq)
    have hinf : ∀ x y, growthInf δ A E₀ x y → SC (growth δ A E₀ i) x y := by
      rintro x y ⟨k, hk⟩
      exact hallj k x y (growth_mono (Nat.le_add_left k i) hk)
    intro u v huv
    exact reach_le_of_arcs (SC_equivalence _).refl
      (fun _ _ _ => (SC_equivalence _).trans) hinf huv.1
  · have hex : ∃ p₀, ¬ IsSinkV (growth δ A E₀ i) p₀ := by
      by_contra hno
      exact hall (fun p => by
        by_contra hp
        exact hno ⟨p, hp⟩)
    obtain ⟨p₀, hp₀⟩ := hex
    by_contra hno
    have hstep : ∀ p, ∀ a ∈ A, ¬ IsSinkV (growth δ A E₀ i) p →
        ¬ IsSinkV (growth δ A E₀ i) (δ p a) :=
      fun p a ha hp hs => hno ⟨p, a, ha, hp, hs⟩
    have hword : ∀ u : List α, WordIn A u → ∀ p, ¬ IsSinkV (growth δ A E₀ i) p →
        ¬ IsSinkV (growth δ A E₀ i) (runW δ p u) := by
      intro u
      induction u with
      | nil =>
        intro _ p hp
        exact hp
      | cons a u ih =>
        intro hu p hp
        have hu' := wordIn_cons.mp hu
        exact ih hu'.2 _ (hstep p a hu'.1 hp)
    obtain ⟨v, _, hv⟩ := exists_sinkV_of_closed (growth δ A E₀ i) Finset.univ
      ⟨p₀, Finset.mem_univ _⟩ (fun _ _ _ _ => Finset.mem_univ _)
    obtain ⟨g, hg, hgv⟩ := htrans p₀ v
    rw [← hgv] at hv
    exact hword g hg p₀ hp₀ hv

/-- **Lemma 20.** If `sc(Γ_i) ≠ sc(Γ_∞)` and the group generated by the permutation letters `A`
is transitive, then `|SCC(Γ_i)| > |SCC(Γ_{i+1})|` or `|SinkC(Γ_i)| > |SinkC(Γ_{i+1})|`. -/
theorem zhu24_lemma20 (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (i : ℕ)
    (hne : ¬ ∀ u v, SC (growthInf δ A E₀) u v → SC (growth δ A E₀ i) u v) :
    (sccSet (growth δ A E₀ (i + 1))).card < (sccSet (growth δ A E₀ i)).card ∨
      (sinkSet (growth δ A E₀ (i + 1))).card < (sinkSet (growth δ A E₀ i)).card := by
  classical
  have hle : (sccSet (growth δ A E₀ (i + 1))).card ≤ (sccSet (growth δ A E₀ i)).card :=
    card_relClasses_le_of_refines (SC_equivalence _) (SC_equivalence _)
      (fun _ _ => SC_mono (fun _ _ => growth_le_succ))
  by_cases hlt : (sccSet (growth δ A E₀ (i + 1))).card < (sccSet (growth δ A E₀ i)).card
  · exact Or.inl hlt
  · right
    have hcard : (relClasses (SC (growth δ A E₀ (i + 1)))).card =
        (relClasses (SC (growth δ A E₀ i))).card := le_antisymm hle (not_lt.mp hlt)
    have hsc : ∀ u v, SC (growth δ A E₀ (i + 1)) u v → SC (growth δ A E₀ i) u v :=
      refines_of_card_relClasses_eq (SC_equivalence _) (SC_equivalence _)
        (fun _ _ => SC_mono (fun _ _ => growth_le_succ)) hcard
    have hscc : sccSet (growth δ A E₀ (i + 1)) = sccSet (growth δ A E₀ i) :=
      relClasses_congr (fun u v => ⟨hsc u v, SC_mono (fun _ _ => growth_le_succ)⟩)
    obtain ⟨p, a, ha, hp, hpa⟩ := zhu24_lemma19 δ A htrans E₀ i hsc hne
    have hinv : ∀ u v, SC (growth δ A E₀ i) u v → SC (growth δ A E₀ i) (δ u a) (δ v a) :=
      fun u v h => hsc _ _ (SC_growth_step ha h)
    have hrefl := rel_reflect_of_injective (r := SC (growth δ A E₀ i)) (hA a ha) hinv
    have hsub : sinkSet (growth δ A E₀ (i + 1)) ⊆ sinkSet (growth δ A E₀ i) := by
      intro D hD
      have hD' := mem_sinkSet.mp hD
      rw [hscc] at hD'
      exact mem_sinkSet.mpr ⟨hD'.1, fun x hx y hxy => hD'.2 x hx y (growth_le_succ hxy)⟩
    have hin : relClass (SC (growth δ A E₀ i)) (δ p a) ∈ sinkSet (growth δ A E₀ i) :=
      relClass_mem_sinkSet_iff.mpr hpa
    have hnotin : relClass (SC (growth δ A E₀ i)) (δ p a) ∉ sinkSet (growth δ A E₀ (i + 1)) := by
      intro hmem
      have hcl := (mem_sinkSet.mp hmem).2
      have hex : ∃ x y, SC (growth δ A E₀ i) p x ∧ growth δ A E₀ i x y ∧
          ¬ SC (growth δ A E₀ i) p y := by
        by_contra hno
        exact hp (fun x y hpx hxy => by
          by_contra hpy
          exact hno ⟨x, y, hpx, hxy, hpy⟩)
      obtain ⟨x, y, hpx, hxy, hpy⟩ := hex
      have h1 : δ x a ∈ relClass (SC (growth δ A E₀ i)) (δ p a) :=
        mem_relClass.mpr (hinv p x hpx)
      have h2 := hcl (δ x a) h1 (δ y a) (growth_step ha hxy)
      exact hpy (hrefl p y (mem_relClass.mp h2))
    have hss : sinkSet (growth δ A E₀ (i + 1)) ⊂ sinkSet (growth δ A E₀ i) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hnotin (heq ▸ hin)⟩
    exact Finset.card_lt_card hss

/-- **Lemma 19 (component form).** Under the hypotheses of Lemma 19, there are a non-sink
strongly connected component `C` of `Γ_i` and a letter `a ∈ A` such that the image `C.a` is a
sink component of `Γ_i`. The image `C.a` is a whole component (not merely contained in one)
because `a` is surjective on the finite vertex set and reflects `sc(Γ_i)`. -/
theorem zhu24_lemma19_component [DecidableEq V] (δ : V → α → V) (A : Set α)
    (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (i : ℕ)
    (hsc : ∀ u v, SC (growth δ A E₀ (i + 1)) u v → SC (growth δ A E₀ i) u v)
    (hne : ¬ ∀ u v, SC (growthInf δ A E₀) u v → SC (growth δ A E₀ i) u v) :
    ∃ C ∈ sccSet (growth δ A E₀ i), ∃ a ∈ A, C ∉ sinkSet (growth δ A E₀ i) ∧
      C.image (fun v => δ v a) ∈ sinkSet (growth δ A E₀ i) := by
  obtain ⟨p, a, ha, hp, hpa⟩ := zhu24_lemma19 δ A htrans E₀ i hsc hne
  have hinv : ∀ u v, SC (growth δ A E₀ i) u v → SC (growth δ A E₀ i) (δ u a) (δ v a) :=
    fun u v h => hsc _ _ (SC_growth_step ha h)
  have hrefl := rel_reflect_of_injective (r := SC (growth δ A E₀ i)) (hA a ha) hinv
  have hsurj : Function.Surjective (fun v => δ v a) :=
    Finite.injective_iff_surjective.mp (hA a ha)
  have himg : (relClass (SC (growth δ A E₀ i)) p).image (fun v => δ v a) =
      relClass (SC (growth δ A E₀ i)) (δ p a) := by
    ext y
    simp only [Finset.mem_image, mem_relClass]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hinv p x hx
    · intro hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact ⟨x, hrefl p x hy, rfl⟩
  refine ⟨relClass (SC (growth δ A E₀ i)) p, relClass_mem_relClasses _ p, a, ha, ?_, ?_⟩
  · exact fun h => hp (relClass_mem_sinkSet_iff.mp h)
  · rw [himg]
    exact relClass_mem_sinkSet_iff.mpr hpa

/-- The potential `f(i) = |SCC(Γ_i)| + |SinkC(Γ_i)|`. -/
noncomputable def potential (δ : V → α → V) (A : Set α) (E₀ : V → V → Prop) (i : ℕ) : ℕ :=
  (sccSet (growth δ A E₀ i)).card + (sinkSet (growth δ A E₀ i)).card

/-- **Strict descent of the potential.** While `sc(Γ_i) ≠ sc(Γ_∞)`, `f(i + 1) ≤ f(i) - 1`:
Lemma 20 gives a strict drop of one summand, and neither summand can increase (the number of
sink components by the condensation monotonicity `card_sinkSet_mono`). -/
theorem potential_descent (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (i : ℕ)
    (hne : ¬ ∀ u v, SC (growthInf δ A E₀) u v → SC (growth δ A E₀ i) u v) :
    potential δ A E₀ (i + 1) + 1 ≤ potential δ A E₀ i := by
  have h1 : (sccSet (growth δ A E₀ (i + 1))).card ≤ (sccSet (growth δ A E₀ i)).card :=
    card_relClasses_le_of_refines (SC_equivalence _) (SC_equivalence _)
      (fun _ _ => SC_mono (fun _ _ => growth_le_succ))
  have h2 : (sinkSet (growth δ A E₀ (i + 1))).card ≤ (sinkSet (growth δ A E₀ i)).card :=
    card_sinkSet_mono (fun _ _ => growth_le_succ)
  have h3 := zhu24_lemma20 δ A hA htrans E₀ i hne
  unfold potential
  omega

/-- In `Γ_∞` every strongly connected component is a sink component (for a transitive group). -/
theorem sinkSet_growthInf_eq (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) :
    sinkSet (growthInf δ A E₀) = sccSet (growthInf δ A E₀) := by
  apply Finset.Subset.antisymm (sinkSet_subset_sccSet _)
  intro D hD
  refine mem_sinkSet.mpr ⟨hD, fun x hx y hxy => ?_⟩
  obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hD
  exact mem_relClass.mpr ((SC_equivalence _).trans (mem_relClass.mp hx)
    ⟨Relation.ReflTransGen.single hxy, zhu24_lemma15_arc δ A hA htrans E₀ hxy⟩)

/-- The potential is always at least `2 d`, where `d = |SCC(Γ_∞)|`. -/
theorem potential_ge (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (i : ℕ) :
    2 * (sccSet (growthInf δ A E₀)).card ≤ potential δ A E₀ i := by
  have h1 : (sccSet (growthInf δ A E₀)).card ≤ (sccSet (growth δ A E₀ i)).card :=
    card_relClasses_le_of_refines (SC_equivalence _) (SC_equivalence _)
      (fun _ _ => SC_mono (fun _ _ hxy => ⟨i, hxy⟩))
  have h2 : (sinkSet (growthInf δ A E₀)).card ≤ (sinkSet (growth δ A E₀ i)).card :=
    card_sinkSet_mono (fun _ _ hxy => ⟨i, hxy⟩)
  rw [sinkSet_growthInf_eq δ A hA htrans E₀] at h2
  unfold potential
  omega

/-- If the potential has reached its minimum `2 d`, then `sc(Γ_i) = sc(Γ_∞)`. -/
theorem SC_of_potential_le (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (i : ℕ)
    (h : potential δ A E₀ i ≤ 2 * (sccSet (growthInf δ A E₀)).card) :
    ∀ u v, SC (growthInf δ A E₀) u v → SC (growth δ A E₀ i) u v := by
  have h1 : (sccSet (growthInf δ A E₀)).card ≤ (sccSet (growth δ A E₀ i)).card :=
    card_relClasses_le_of_refines (SC_equivalence _) (SC_equivalence _)
      (fun _ _ => SC_mono (fun _ _ hxy => ⟨i, hxy⟩))
  have h2 : (sinkSet (growthInf δ A E₀)).card ≤ (sinkSet (growth δ A E₀ i)).card :=
    card_sinkSet_mono (fun _ _ hxy => ⟨i, hxy⟩)
  rw [sinkSet_growthInf_eq δ A hA htrans E₀] at h2
  unfold potential at h
  have hcard : (relClasses (SC (growthInf δ A E₀))).card =
      (relClasses (SC (growth δ A E₀ i))).card := by
    have h1' : (relClasses (SC (growthInf δ A E₀))).card ≤
        (relClasses (SC (growth δ A E₀ i))).card := h1
    have h3 : (relClasses (SC (growth δ A E₀ i))).card ≤
        (relClasses (SC (growthInf δ A E₀))).card := by
      have h4 : (sccSet (growth δ A E₀ i)).card ≤ (sccSet (growthInf δ A E₀)).card := by omega
      exact h4
    exact le_antisymm h1' h3
  exact refines_of_card_relClasses_eq (SC_equivalence _) (SC_equivalence _)
    (fun _ _ => SC_mono (fun _ _ hxy => ⟨i, hxy⟩)) hcard

end Growth

/-! ## Section 7: Lemmas 21 and 22 -/

section Lemma2122

variable {V α : Type*} [Fintype V]

/-- A group element carrying `u` to `v` injects the strongly connected component of `u` in `Γ_∞`
into that of `v`. -/
theorem card_relClass_SC_growthInf_le (δ : V → α → V) (A : Set α)
    (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (u v : V) :
    (relClass (SC (growthInf δ A E₀)) u).card ≤ (relClass (SC (growthInf δ A E₀)) v).card := by
  obtain ⟨g, hg, hgv⟩ := htrans u v
  refine Finset.card_le_card_of_injOn (fun x => runW δ x g) ?_
    ((runW_injective δ hA hg).injOn)
  intro x hx
  have hx' := mem_relClass.mp (Finset.mem_coe.mp hx)
  have h1 := SC_growthInf_word (E₀ := E₀) hg hx'
  rw [hgv] at h1
  exact Finset.mem_coe.mpr (mem_relClass.mpr h1)

/-- For a transitive group all strongly connected components of `Γ_∞` have the same size. -/
theorem card_relClass_SC_growthInf_eq (δ : V → α → V) (A : Set α)
    (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (u v : V) :
    (relClass (SC (growthInf δ A E₀)) u).card = (relClass (SC (growthInf δ A E₀)) v).card :=
  le_antisymm (card_relClass_SC_growthInf_le δ A hA htrans E₀ u v)
    (card_relClass_SC_growthInf_le δ A hA htrans E₀ v u)

/-- For a transitive group, `n = d · s` where `d = |SCC(Γ_∞)|` and `s` is the common size of the
strongly connected components of `Γ_∞`; in particular `d` divides `n`. -/
theorem card_eq_sccSet_mul (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (v : V) :
    Fintype.card V =
      (sccSet (growthInf δ A E₀)).card * (relClass (SC (growthInf δ A E₀)) v).card := by
  rw [← sum_card_relClasses (SC_equivalence (growthInf δ A E₀))]
  refine Finset.sum_const_nat (fun D hD => ?_)
  obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hD
  exact card_relClass_SC_growthInf_eq δ A hA htrans E₀ w v

/-- The finite set of arcs of a digraph. -/
noncomputable def arcFinset (E : V → V → Prop) : Finset (V × V) := by
  classical
  exact Finset.univ.filter (fun p => E p.1 p.2)

/-- Membership in the arc set. -/
theorem mem_arcFinset {E : V → V → Prop} {p : V × V} : p ∈ arcFinset E ↔ E p.1 p.2 := by
  classical
  simp [arcFinset]

/-- If `d > n/3` for a transitive group and loop-free `Γ_0`, then `Γ_∞` has at most `n` arcs:
every strongly connected component has at most two vertices and all arcs lie inside components,
so every vertex has at most one out-neighbour. -/
theorem card_arcFinset_growthInf_le (δ : V → α → V) (A : Set α)
    (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A) (E₀ : V → V → Prop)
    (hirr : ∀ v, ¬ E₀ v v)
    (h3 : Fintype.card V < 3 * (sccSet (growthInf δ A E₀)).card) :
    (arcFinset (growthInf δ A E₀)).card ≤ Fintype.card V := by
  classical
  have hsize : ∀ v, (relClass (SC (growthInf δ A E₀)) v).card ≤ 2 := by
    intro v
    have hn := card_eq_sccSet_mul δ A hA htrans E₀ v
    by_contra hgt
    have hgt' : 3 ≤ (relClass (SC (growthInf δ A E₀)) v).card := by omega
    have hmul := Nat.mul_le_mul_left (sccSet (growthInf δ A E₀)).card hgt'
    omega
  refine (Finset.card_le_card_of_injOn Prod.fst
    (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_).trans_eq Finset.card_univ
  rintro ⟨x, y⟩ hxy ⟨x', y'⟩ hxy' hfst
  have hfst' : x = x' := hfst
  rw [← hfst'] at hxy'
  have h1 : growthInf δ A E₀ x y := mem_arcFinset.mp (Finset.mem_coe.mp hxy)
  have h2 : growthInf δ A E₀ x y' := mem_arcFinset.mp (Finset.mem_coe.mp hxy')
  have hy : y ∈ relClass (SC (growthInf δ A E₀)) x :=
    mem_relClass.mpr ⟨Relation.ReflTransGen.single h1, zhu24_lemma15_arc δ A hA htrans E₀ h1⟩
  have hy' : y' ∈ relClass (SC (growthInf δ A E₀)) x :=
    mem_relClass.mpr ⟨Relation.ReflTransGen.single h2, zhu24_lemma15_arc δ A hA htrans E₀ h2⟩
  have hxy_ne : x ≠ y := fun e => growthInf_irrefl hA hirr y (by rw [e] at h1; exact h1)
  have hxy'_ne : x ≠ y' := fun e => growthInf_irrefl hA hirr y' (by rw [e] at h2; exact h2)
  by_contra hne
  have hyy' : y ≠ y' := fun e => hne (by rw [e, hfst'])
  have hsub : ({x, y, y'} : Finset V) ⊆ relClass (SC (growthInf δ A E₀)) x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]
      exact self_mem_relClass (SC_equivalence _) x
    · rcases Finset.mem_insert.mp h with h | h
      · rw [h]
        exact hy
      · rw [Finset.mem_singleton.mp h]
        exact hy'
  have hcard3 : ({x, y, y'} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, y', hxy_ne, hxy'_ne, hyy', rfl⟩
  have h4 := Finset.card_le_card hsub
  have h5 := hsize x
  omega

/-- If every `Γ_i` has at most `n` arcs and `n - |E₀| ≤ c`, then `Γ_c = Γ_∞`: the number of arcs
strictly increases until the growth stabilizes. -/
theorem growth_stable_of_arc_bound (δ : V → α → V) (A : Set α) (E₀ : V → V → Prop) (c : ℕ)
    (hbound : ∀ i, (arcFinset (growth δ A E₀ i)).card ≤ Fintype.card V)
    (hc : Fintype.card V - (arcFinset (growth δ A E₀ 0)).card ≤ c) :
    ∀ x y, growthInf δ A E₀ x y → growth δ A E₀ c x y := by
  have hν : ∀ i, growth δ A E₀ i ≠ growth δ A E₀ (i + 1) →
      Fintype.card V - (arcFinset (growth δ A E₀ (i + 1))).card <
        Fintype.card V - (arcFinset (growth δ A E₀ i)).card := by
    intro i hne
    have hex : ∃ x y, growth δ A E₀ (i + 1) x y ∧ ¬ growth δ A E₀ i x y := by
      by_contra hno
      apply hne
      funext x y
      apply propext
      refine ⟨growth_le_succ, fun h => ?_⟩
      by_contra h'
      exact hno ⟨x, y, h, h'⟩
    obtain ⟨x, y, h1, h2⟩ := hex
    have hss : arcFinset (growth δ A E₀ i) ⊂ arcFinset (growth δ A E₀ (i + 1)) := by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨fun p hp => mem_arcFinset.mpr (growth_le_succ (mem_arcFinset.mp hp)), fun heq => ?_⟩
      have hmem : (x, y) ∈ arcFinset (growth δ A E₀ (i + 1)) := mem_arcFinset.mpr h1
      rw [← heq] at hmem
      exact h2 (mem_arcFinset.mp hmem)
    have h3 := Finset.card_lt_card hss
    have h4 := hbound (i + 1)
    omega
  have hstab := chain_stable_of_measure (fun i => growth δ A E₀ i)
    (fun E => Fintype.card V - (arcFinset E).card) c 0 (fun _ => growth_eq_step) hν
    (fun _ => Nat.zero_le _) hc
  rw [Nat.sub_zero] at hstab
  intro x y hxy
  obtain ⟨N, hN⟩ := exists_growth_eq_growthInf δ A E₀
  have h1 : growth δ A E₀ (max N c) x y := growth_mono (le_max_left _ _) (hN x y hxy)
  have h2 : growth δ A E₀ (max N c) = growth δ A E₀ c := hstab _ (le_max_right _ _)
  rw [h2] at h1
  exact h1

/-- Arc sets of the growth are bounded by the arc set of the limit digraph. -/
theorem card_arcFinset_growth_le (δ : V → α → V) (A : Set α) (E₀ : V → V → Prop) (i : ℕ) :
    (arcFinset (growth δ A E₀ i)).card ≤ (arcFinset (growthInf δ A E₀)).card :=
  Finset.card_le_card (fun _ hp => mem_arcFinset.mpr ⟨i, mem_arcFinset.mp hp⟩)

/-- **Lemma 21 (arc form).** If the group is transitive, `Γ_0` is loop-free, and
`d = |SCC(Γ_∞)| > n/3`, then `Γ_n = Γ_∞`. -/
theorem zhu24_lemma21_growth (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (hirr : ∀ v, ¬ E₀ v v)
    (h3 : Fintype.card V < 3 * (sccSet (growthInf δ A E₀)).card) :
    ∀ x y, growthInf δ A E₀ x y → growth δ A E₀ (Fintype.card V) x y :=
  growth_stable_of_arc_bound δ A E₀ _
    (fun i => (card_arcFinset_growth_le δ A E₀ i).trans
      (card_arcFinset_growthInf_le δ A hA htrans E₀ hirr h3))
    (Nat.sub_le _ _)

/-- **Lemma 21.** If the group is transitive and `d = |SCC(Γ_∞)| > n/3`, then
`sc(Γ_n) = sc(Γ_∞)`. -/
theorem zhu24_lemma21 (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (hirr : ∀ v, ¬ E₀ v v)
    (h3 : Fintype.card V < 3 * (sccSet (growthInf δ A E₀)).card) (u v : V) :
    SC (growth δ A E₀ (Fintype.card V)) u v ↔ SC (growthInf δ A E₀) u v :=
  ⟨SC_mono (fun _ _ h => ⟨_, h⟩),
    SC_mono (zhu24_lemma21_growth δ A hA htrans E₀ hirr h3)⟩

/-- **Sharpened Lemma 21 (arc form).** If moreover `E₀ ≠ ∅`, then already `Γ_{n-1} = Γ_∞`:
`|E_i|` grows strictly from `|E_0| ≥ 1` up to `|E_∞| ≤ n`. -/
theorem zhu24_lemma21_sharp_growth (δ : V → α → V) (A : Set α)
    (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A) (E₀ : V → V → Prop)
    (hirr : ∀ v, ¬ E₀ v v) (hne : ∃ p q, E₀ p q)
    (h3 : Fintype.card V < 3 * (sccSet (growthInf δ A E₀)).card) :
    ∀ x y, growthInf δ A E₀ x y → growth δ A E₀ (Fintype.card V - 1) x y := by
  refine growth_stable_of_arc_bound δ A E₀ _
    (fun i => (card_arcFinset_growth_le δ A E₀ i).trans
      (card_arcFinset_growthInf_le δ A hA htrans E₀ hirr h3)) ?_
  obtain ⟨p, q, hpq⟩ := hne
  have hmem : (p, q) ∈ arcFinset (growth δ A E₀ 0) := mem_arcFinset.mpr hpq
  have hpos := Finset.card_pos.mpr ⟨(p, q), hmem⟩
  omega

/-- **Sharpened Lemma 21.** If the group is transitive, `E₀` is nonempty and loop-free, and
`d = |SCC(Γ_∞)| > n/3`, then `sc(Γ_{n-1}) = sc(Γ_∞)`. -/
theorem zhu24_lemma21_sharp (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (hirr : ∀ v, ¬ E₀ v v)
    (hne : ∃ p q, E₀ p q) (h3 : Fintype.card V < 3 * (sccSet (growthInf δ A E₀)).card)
    (u v : V) :
    SC (growth δ A E₀ (Fintype.card V - 1)) u v ↔ SC (growthInf δ A E₀) u v :=
  ⟨SC_mono (fun _ _ h => ⟨_, h⟩),
    SC_mono (zhu24_lemma21_sharp_growth δ A hA htrans E₀ hirr hne h3)⟩

/-- A finite set containing two distinct elements has at least two elements. -/
theorem two_le_card_of_mem_ne {D : Finset V} {x y : V} (hx : x ∈ D) (hy : y ∈ D)
    (hne : x ≠ y) : 2 ≤ D.card :=
  Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne⟩

/-- **Base bound in Lemma 22.** If `d ≤ n/3`, then `f(n - 1) ≤ n - d`: in `Γ_{n-1}` every sink
component and every source component has at least two vertices (Lemma 18), a component that is
both has at least `n/d ≥ 3` vertices, and every weakly connected component contains a source
component. -/
theorem potential_base_bound (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (hirr : ∀ v, ¬ E₀ v v)
    (hne : ∃ p q, E₀ p q) (h3 : 3 * (sccSet (growthInf δ A E₀)).card ≤ Fintype.card V) :
    potential δ A E₀ (Fintype.card V - 1) + (sccSet (growthInf δ A E₀)).card ≤
      Fintype.card V := by
  classical
  have hWC : ∀ u v, WC (growth δ A E₀ (Fintype.card V - 1)) u v ↔
      SC (growthInf δ A E₀) u v := by
    intro u v
    constructor
    · intro h
      exact (zhu24_lemma15 δ A hA htrans E₀ u v).mp (WC_mono (fun _ _ hxy => ⟨_, hxy⟩) h)
    · intro h
      have h1 := (zhu24_lemma17 δ A hA htrans E₀ hirr hne u v).mpr h
      exact WC_mono (fun _ _ => growth_mono (by omega)) h1
  have hwcc : (wccSet (growth δ A E₀ (Fintype.card V - 1))).card =
      (sccSet (growthInf δ A E₀)).card :=
    congrArg Finset.card (relClasses_congr hWC)
  have hsize : ∀ v, 3 ≤ (relClass (SC (growthInf δ A E₀)) v).card := by
    intro v
    have hn := card_eq_sccSet_mul δ A hA htrans E₀ v
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    by_contra hlt
    have hlt' : (relClass (SC (growthInf δ A E₀)) v).card ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_left (sccSet (growthInf δ A E₀)).card hlt'
    have hd : (sccSet (growthInf δ A E₀)).card ≠ 0 := by
      intro h0
      rw [h0, Nat.zero_mul] at hn
      omega
    omega
  have hirrE := growth_irrefl hA hirr (Fintype.card V - 1)
  have hmain := card_scc_add_sink_add_wcc_le (growth δ A E₀ (Fintype.card V - 1)) (by
    intro D hD a b ha1 ha0 hb1 hb0
    obtain ⟨v, rfl⟩ := mem_relClasses_iff.mp hD
    have hvD := self_mem_relClass (SC_equivalence (growth δ A E₀ (Fintype.card V - 1))) v
    obtain ⟨p, q, hvp, hqv⟩ := zhu24_lemma18 δ A htrans E₀ hne v
    by_cases hs : relClass (SC (growth δ A E₀ (Fintype.card V - 1))) v ∈
        sinkSet (growth δ A E₀ (Fintype.card V - 1))
    · have hp := (mem_sinkSet.mp hs).2 v hvD p hvp
      have hvp_ne : v ≠ p := fun e => hirrE p (by rw [e] at hvp; exact hvp)
      have h2 := two_le_card_of_mem_ne hvD hp hvp_ne
      by_cases ht : relClass (SC (growth δ A E₀ (Fintype.card V - 1))) v ∈
          sourceSet (growth δ A E₀ (Fintype.card V - 1))
      · have hsub := relClass_WC_subset_of_closed (mem_sinkSet.mp hs).2
          (mem_sourceSet.mp ht).2 hvD
        have h5 := Finset.card_le_card hsub
        rw [relClass_congr hWC v] at h5
        have h6 := hsize v
        rw [ha1 hs, hb1 ht]
        omega
      · rw [ha1 hs, hb0 ht]
        omega
    · by_cases ht : relClass (SC (growth δ A E₀ (Fintype.card V - 1))) v ∈
          sourceSet (growth δ A E₀ (Fintype.card V - 1))
      · have hq := (mem_sourceSet.mp ht).2 v hvD q hqv
        have hqv_ne : v ≠ q := fun e => hirrE q (by rw [e] at hqv; exact hqv)
        have h2 := two_le_card_of_mem_ne hvD hq hqv_ne
        rw [ha0 hs, hb1 ht]
        omega
      · have h1 := Finset.card_pos.mpr ⟨v, hvD⟩
        rw [ha0 hs, hb0 ht]
        omega)
  rw [hwcc] at hmain
  unfold potential
  exact hmain

/-- **Lemma 22.** If the group is transitive, `Γ_0` is loop-free, and `d = |SCC(Γ_∞)| ≤ n/3`,
then `sc(Γ_{2n-3d-1}) = sc(Γ_∞)`. -/
theorem zhu24_lemma22 (δ : V → α → V) (A : Set α) (hA : ∀ a ∈ A, IsPermLetter δ a)
    (htrans : IsTransOn δ A) (E₀ : V → V → Prop) (hirr : ∀ v, ¬ E₀ v v)
    (h3 : 3 * (sccSet (growthInf δ A E₀)).card ≤ Fintype.card V) (u v : V) :
    SC (growth δ A E₀ (2 * Fintype.card V - 3 * (sccSet (growthInf δ A E₀)).card - 1)) u v ↔
      SC (growthInf δ A E₀) u v := by
  refine ⟨SC_mono (fun _ _ hxy => ⟨_, hxy⟩), fun h => ?_⟩
  by_cases hne : ∃ p q, E₀ p q
  swap
  · have hempty : ∀ i x y, ¬ growth δ A E₀ i x y := by
      intro i
      induction i with
      | zero => exact fun x y hxy => hne ⟨x, y, hxy⟩
      | succ i ih =>
        rintro x y (h1 | ⟨a, _, p, q, hpq, _, _⟩)
        · exact ih x y h1
        · exact ih p q hpq
    exact SC_mono (fun x y hxy => by
      obtain ⟨i, hi⟩ := hxy
      exact absurd hi (hempty i x y)) h
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
  have hb := potential_base_bound δ A hA htrans E₀ hirr hne h3
  have hdesc : ∀ j, (∀ u v, SC (growthInf δ A E₀) u v →
      SC (growth δ A E₀ (Fintype.card V - 1 + j)) u v) ∨
      potential δ A E₀ (Fintype.card V - 1 + j) + j ≤ potential δ A E₀ (Fintype.card V - 1) := by
    intro j
    induction j with
    | zero => exact Or.inr le_rfl
    | succ j ih =>
      rcases ih with h' | h'
      · exact Or.inl (fun u v huv => SC_mono (fun _ _ => growth_le_succ) (h' u v huv))
      · by_cases hsc : ∀ u v, SC (growthInf δ A E₀) u v →
            SC (growth δ A E₀ (Fintype.card V - 1 + j)) u v
        · exact Or.inl (fun u v huv => SC_mono (fun _ _ => growth_le_succ) (hsc u v huv))
        · have h4 := potential_descent δ A hA htrans E₀ (Fintype.card V - 1 + j) hsc
          have e : Fintype.card V - 1 + (j + 1) = Fintype.card V - 1 + j + 1 := by omega
          rw [e]
          exact Or.inr (by omega)
  have hidx : 2 * Fintype.card V - 3 * (sccSet (growthInf δ A E₀)).card - 1 =
      Fintype.card V - 1 + (Fintype.card V - 3 * (sccSet (growthInf δ A E₀)).card) := by omega
  rw [hidx]
  rcases hdesc (Fintype.card V - 3 * (sccSet (growthInf δ A E₀)).card) with h' | h'
  · exact h' u v h
  · exact SC_of_potential_le δ A hA htrans E₀ _ (by omega) u v h

/-- **Remark 23 (1).** If `Γ_∞` is strongly connected (`d = 1`) and `n ≥ 3`, then
`sc(Γ_{2n-4}) = sc(Γ_∞)`. -/
theorem zhu24_remark23_strongly_connected (δ : V → α → V) (A : Set α)
    (hA : ∀ a ∈ A, IsPermLetter δ a) (htrans : IsTransOn δ A) (E₀ : V → V → Prop)
    (hirr : ∀ v, ¬ E₀ v v) (hd : (sccSet (growthInf δ A E₀)).card = 1)
    (hn : 3 ≤ Fintype.card V) (u v : V) :
    SC (growth δ A E₀ (2 * Fintype.card V - 4)) u v ↔ SC (growthInf δ A E₀) u v := by
  have h := zhu24_lemma22 δ A hA htrans E₀ hirr (by rw [hd]; omega) u v
  rw [hd] at h
  have e : 2 * Fintype.card V - 3 * 1 - 1 = 2 * Fintype.card V - 4 := by omega
  rw [e] at h
  exact h

end Lemma2122

/-! ## Section 8: Lemma 16 — The Arc Space and Its Orthogonal Complement -/

section Lemma16

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The incidence vector `χ_{(p,q)} = 1_p - 1_q` of a pair of vertices. -/
def chi (p q : V) : V → ℚ := ind {p} - ind {q}

/-- `⟨χ_{(p,q)}, y⟩ = y(p) - y(q)`. -/
theorem dotProduct_chi (p q : V) (y : V → ℚ) : dotProduct (chi p q) y = y p - y q := by
  rw [chi, sub_dotProduct, dotProduct_ind, dotProduct_ind, Finset.sum_singleton,
    Finset.sum_singleton]

/-- `χ_{(p,p)} = 0`. -/
theorem chi_self (p : V) : chi p p = 0 := sub_self _

/-- `χ_{(q,p)} = -χ_{(p,q)}`. -/
theorem chi_symm (p q : V) : chi q p = -chi p q := by
  unfold chi
  rw [neg_sub]

/-- `χ_{(p,q)} + χ_{(q,r)} = χ_{(p,r)}`: incidence vectors telescope along paths. -/
theorem chi_trans (p q r : V) : chi p q + chi q r = chi p r := by
  unfold chi
  rw [sub_add_sub_cancel]

/-- The arc space `L(Γ) = span(χ_e : e ∈ E)` of a digraph. -/
def arcSpace (E : V → V → Prop) : Submodule ℚ (V → ℚ) :=
  Submodule.span ℚ {x | ∃ p q, E p q ∧ x = chi p q}

/-- The incidence vector of every weakly connected pair lies in the arc space. -/
theorem chi_mem_arcSpace_of_WC {E : V → V → Prop} {u v : V} (h : WC E u v) :
    chi u v ∈ arcSpace E :=
  WC_le_of_arcs (r := fun u v => chi u v ∈ arcSpace E)
    ⟨fun x => by
      show chi x x ∈ arcSpace E
      rw [chi_self]
      exact Submodule.zero_mem _,
    fun {x y} hxy => by
      show chi y x ∈ arcSpace E
      rw [chi_symm]
      exact Submodule.neg_mem _ hxy,
    fun {x y z} h₁ h₂ => by
      show chi x z ∈ arcSpace E
      rw [← chi_trans x y z]
      exact Submodule.add_mem _ h₁ h₂⟩
    (fun x y hxy => Submodule.subset_span ⟨x, y, hxy, rfl⟩) h

/-- The arc space is spanned by the incidence vectors of all weakly connected pairs; in
particular it depends only on `wc(Γ)`. -/
theorem arcSpace_eq_span_WC (E : V → V → Prop) :
    arcSpace E = Submodule.span ℚ {x | ∃ p q, WC E p q ∧ x = chi p q} := by
  apply le_antisymm
  · exact Submodule.span_mono (fun _ ⟨p, q, h, hx⟩ => ⟨p, q, WC_of_arc h, hx⟩)
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, h, rfl⟩
    exact chi_mem_arcSpace_of_WC h

/-- Digraphs with the same weak connectivity have the same arc space. -/
theorem arcSpace_congr {E E' : V → V → Prop} (h : ∀ u v, WC E u v ↔ WC E' u v) :
    arcSpace E = arcSpace E' := by
  rw [arcSpace_eq_span_WC E, arcSpace_eq_span_WC E']
  apply le_antisymm
  · exact Submodule.span_mono (fun _ ⟨p, q, hpq, hx⟩ => ⟨p, q, (h p q).mp hpq, hx⟩)
  · exact Submodule.span_mono (fun _ ⟨p, q, hpq, hx⟩ => ⟨p, q, (h p q).mpr hpq, hx⟩)

/-- The orthogonal complement `L^⊥ = {y : ⟨x, y⟩ = 0 for all x ∈ L}` of a subspace of `ℚ^V`. -/
def orthCompl (L : Submodule ℚ (V → ℚ)) : Submodule ℚ (V → ℚ) where
  carrier := {y | ∀ x ∈ L, dotProduct x y = 0}
  add_mem' := by
    intro y z hy hz x hx
    rw [dotProduct_add, hy x hx, hz x hx, add_zero]
  zero_mem' := fun x _ => dotProduct_zero x
  smul_mem' := by
    intro c y hy x hx
    rw [dotProduct_smul, hy x hx, smul_zero]

/-- Membership in the orthogonal complement. -/
theorem mem_orthCompl {L : Submodule ℚ (V → ℚ)} {y : V → ℚ} :
    y ∈ orthCompl L ↔ ∀ x ∈ L, dotProduct x y = 0 := Iff.rfl

/-- A vector is orthogonal to the arc space iff it is constant on weakly connected components. -/
theorem mem_orthCompl_arcSpace_iff (E : V → V → Prop) (y : V → ℚ) :
    y ∈ orthCompl (arcSpace E) ↔ ∀ u v, WC E u v → y u = y v := by
  constructor
  · intro h u v huv
    have h1 := h (chi u v) (chi_mem_arcSpace_of_WC huv)
    rw [dotProduct_chi] at h1
    exact sub_eq_zero.mp h1
  · intro h
    refine dot_eq_zero_of_mem_span ?_
    rintro t ⟨p, q, hpq, rfl⟩
    rw [dotProduct_chi, h p q (WC_of_arc hpq), sub_self]

/-- The indicator vector of a weakly connected component is constant on weakly connected
components. -/
theorem ind_relClass_WC_const (E : V → V → Prop) (w : V) {u v : V} (h : WC E u v) :
    ind (relClass (WC E) w) u = ind (relClass (WC E) w) v := by
  have hiff : u ∈ relClass (WC E) w ↔ v ∈ relClass (WC E) w := by
    rw [mem_relClass, mem_relClass]
    exact ⟨fun hu => (WC_equivalence E).trans hu h,
      fun hv => (WC_equivalence E).trans hv ((WC_equivalence E).symm h)⟩
  simp only [ind, hiff]

/-- **Lemma 16.** If `W₁, …, W_d` are the weakly connected components of `Γ`, then
`(L(Γ))^⊥ = span(1_{W₁}, …, 1_{W_d})`. -/
theorem zhu24_lemma16 (E : V → V → Prop) :
    orthCompl (arcSpace E) = Submodule.span ℚ {y | ∃ W ∈ wccSet E, y = ind W} := by
  classical
  apply le_antisymm
  · intro y hy
    have hconst := (mem_orthCompl_arcSpace_iff E y).mp hy
    have hy_eq : y = ∑ W ∈ wccSet E, (if h : W.Nonempty then y h.choose else 0) • ind W := by
      funext k
      rw [Finset.sum_apply, Finset.sum_eq_single (relClass (WC E) k)]
      · have hne : (relClass (WC E) k).Nonempty := ⟨k, self_mem_relClass (WC_equivalence E) k⟩
        have hk : k ∈ relClass (WC E) k := self_mem_relClass (WC_equivalence E) k
        rw [Pi.smul_apply, smul_eq_mul]
        simp only [hne, ↓reduceDIte, ind, hk, ↓reduceIte, mul_one]
        exact hconst k hne.choose (mem_relClass.mp hne.choose_spec)
      · intro W hW hWne
        have hk : k ∉ W := fun hk => hWne (relClass_eq_of_mem (WC_equivalence E) hW hk).symm
        rw [Pi.smul_apply, smul_eq_mul]
        simp only [ind, hk, ↓reduceIte, mul_zero]
      · intro hnot
        exact absurd (relClass_mem_relClasses (WC E) k) hnot
    rw [hy_eq]
    exact Submodule.sum_mem _
      (fun W hW => Submodule.smul_mem _ _ (Submodule.subset_span ⟨W, hW, rfl⟩))
  · refine Submodule.span_le.mpr ?_
    rintro y ⟨W, hW, rfl⟩
    obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hW
    exact (mem_orthCompl_arcSpace_iff E _).mpr (fun u v h => ind_relClass_WC_const E w h)

/-- The linear map sending a function on weakly connected components to the vector that is
constant on each component. -/
noncomputable def classFun (E : V → V → Prop) : ({W // W ∈ wccSet E} → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun c := fun i => c ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `classFun` is injective: every component has a vertex. -/
theorem classFun_injective (E : V → V → Prop) : Function.Injective (classFun E) := by
  intro c c' h
  funext W
  obtain ⟨W, hW⟩ := W
  obtain ⟨w, rfl⟩ := mem_relClasses_iff.mp hW
  exact congrFun h w

/-- The range of `classFun` is the orthogonal complement of the arc space. -/
theorem range_classFun (E : V → V → Prop) :
    LinearMap.range (classFun E) = orthCompl (arcSpace E) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    refine (mem_orthCompl_arcSpace_iff E _).mpr (fun u v h => ?_)
    exact congrArg c (Subtype.ext ((relClass_eq_iff (WC_equivalence E)).mpr h))
  · intro y hy
    have hconst := (mem_orthCompl_arcSpace_iff E y).mp hy
    have hrepW : ∀ W : {W // W ∈ wccSet E}, ∃ w, relClass (WC E) w = W.1 :=
      fun W => mem_relClasses_iff.mp W.2
    choose rep hrep using hrepW
    refine ⟨fun W => y (rep W), ?_⟩
    funext i
    exact hconst _ _ ((relClass_eq_iff (WC_equivalence E)).mp
      (hrep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩))

/-- **Lemma 16 (dimension).** The subspace `(L(Γ))^⊥` is `d`-dimensional, where `d` is the
number of weakly connected components of `Γ`. -/
theorem zhu24_lemma16_finrank (E : V → V → Prop) :
    Module.finrank ℚ (orthCompl (arcSpace E)) = (wccSet E).card := by
  rw [← range_classFun, LinearMap.finrank_range_of_inj (classFun_injective E),
    Module.finrank_fintype_fun_eq_card, Fintype.card_coe]

/-- The linear map sending a vector `x` to the vector of its sums over weakly connected
components: `k ↦ ∑_{i ~ k} x(i)`. -/
noncomputable def classSum (E : V → V → Prop) : (V → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x := fun k => dotProduct (ind (relClass (WC E) k)) x
  map_add' x y := by
    funext k
    exact dotProduct_add _ _ _
  map_smul' c x := by
    funext k
    simp only [dotProduct_smul, RingHom.id_apply, Pi.smul_apply]

/-- The range of `classSum` is the orthogonal complement of the arc space. -/
theorem range_classSum (E : V → V → Prop) :
    LinearMap.range (classSum E) = orthCompl (arcSpace E) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    refine (mem_orthCompl_arcSpace_iff E _).mpr (fun u v h => ?_)
    show dotProduct (ind (relClass (WC E) u)) x = dotProduct (ind (relClass (WC E) v)) x
    rw [(relClass_eq_iff (WC_equivalence E)).mpr h]
  · intro y hy
    have hconst := (mem_orthCompl_arcSpace_iff E y).mp hy
    refine ⟨fun i => y i / ((relClass (WC E) i).card : ℚ), ?_⟩
    funext k
    show dotProduct (ind (relClass (WC E) k)) (fun i => y i / ((relClass (WC E) i).card : ℚ)) =
      y k
    have hk : k ∈ relClass (WC E) k := self_mem_relClass (WC_equivalence E) k
    have hcard : ((relClass (WC E) k).card : ℚ) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨k, hk⟩).ne'
    rw [dotProduct_ind, Finset.sum_congr rfl (fun i hi => by
      rw [(relClass_eq_iff (WC_equivalence E)).mpr ((WC_equivalence E).symm (mem_relClass.mp hi)),
        ← hconst k i (mem_relClass.mp hi)]), Finset.sum_const, nsmul_eq_mul,
      mul_div_cancel₀ _ hcard]

/-- The kernel of `classSum` is the arc space: a vector whose sums over all weakly connected
components vanish is a combination of incidence vectors `χ_{(i, r(i))}` towards component
representatives. -/
theorem ker_classSum (E : V → V → Prop) : LinearMap.ker (classSum E) = arcSpace E := by
  apply le_antisymm
  · intro x hx
    have hx' : ∀ k, dotProduct (ind (relClass (WC E) k)) x = 0 :=
      fun k => congrFun (LinearMap.mem_ker.mp hx) k
    have hrepW : ∀ W : {W // W ∈ wccSet E}, ∃ w, relClass (WC E) w = W.1 :=
      fun W => mem_relClasses_iff.mp W.2
    choose rep hrep using hrepW
    have hr1 : ∀ k, WC E (rep ⟨relClass (WC E) k, relClass_mem_relClasses (WC E) k⟩) k :=
      fun k => (relClass_eq_iff (WC_equivalence E)).mp
        (hrep ⟨relClass (WC E) k, relClass_mem_relClasses (WC E) k⟩)
    have hr2 : ∀ i j, WC E i j →
        rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩ =
          rep ⟨relClass (WC E) j, relClass_mem_relClasses (WC E) j⟩ :=
      fun i j h => congrArg rep (Subtype.ext ((relClass_eq_iff (WC_equivalence E)).mpr h))
    have hz : x = ∑ i, x i •
        chi i (rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩) := by
      funext k
      rw [Finset.sum_apply]
      have h1 : ∀ i, (x i •
          chi i (rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩)) k =
          (if k = i then x i else 0) -
            (if k = rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩ then x i
              else 0) := by
        intro i
        simp only [Pi.smul_apply, chi, Pi.sub_apply, ind, Finset.mem_singleton, smul_eq_mul,
          mul_sub, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_sub_distrib,
        Finset.sum_ite_eq Finset.univ k x]
      have h2 : ∑ i, (if k = rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩
          then x i else 0) = 0 := by
        rw [← Finset.sum_filter]
        by_cases hk : rep ⟨relClass (WC E) k, relClass_mem_relClasses (WC E) k⟩ = k
        · have hfilter : Finset.univ.filter (fun i =>
              k = rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩) =
              relClass (WC E) k := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_relClass]
            constructor
            · intro h
              have h3 := hr1 i
              rw [← h] at h3
              exact h3
            · intro h
              rw [← hr2 k i h]
              exact hk.symm
          rw [hfilter, ← dotProduct_ind]
          exact hx' k
        · have hfilter : Finset.univ.filter (fun i =>
              k = rep ⟨relClass (WC E) i, relClass_mem_relClasses (WC E) i⟩) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr
            intro i _ h
            apply hk
            have h3 := hr1 i
            rw [← h] at h3
            rw [hr2 k i h3]
            exact h.symm
          rw [hfilter, Finset.sum_empty]
      rw [h2, sub_zero]
      simp only [Finset.mem_univ, ↓reduceIte]
    rw [hz]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (chi_mem_arcSpace_of_WC ((WC_equivalence E).symm (hr1 i))))
  · refine Submodule.span_le.mpr ?_
    rintro x ⟨p, q, hpq, rfl⟩
    refine LinearMap.mem_ker.mpr ?_
    funext k
    show dotProduct (ind (relClass (WC E) k)) (chi p q) = 0
    rw [dotProduct_comm, dotProduct_chi, ind_relClass_WC_const E k (WC_of_arc hpq), sub_self]

/-- **Dimension of the arc space.** `dim L(Γ) = n - |WCC(Γ)|`, by rank–nullity for the
component-sum map. -/
theorem finrank_arcSpace (E : V → V → Prop) :
    Module.finrank ℚ (arcSpace E) + (wccSet E).card = Fintype.card V := by
  have h := LinearMap.finrank_range_add_finrank_ker (classSum E)
  rw [range_classSum, ker_classSum, zhu24_lemma16_finrank,
    Module.finrank_fintype_fun_eq_card] at h
  omega

end Lemma16

end PNP.Zhu24RystsovDigraphGrowthCore

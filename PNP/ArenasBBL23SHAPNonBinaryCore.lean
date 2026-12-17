/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.DM02KnowledgeCompilationMapCore
import PNP.ArenasBBL23SHAPdDNNFCore

/-!
# Tractable SHAP-Score Computation over Finite Non-Binary Domains (Section 4)

Formalizes Section 4 (`Theorem 5`) of Arenas, Barceló, Bertossi, and Monet (JMLR 2023):
exact SHAP computation in `O(dom(x) · (|C| + edgeSize) · n^2)` rational operations over
arbitrary finite non-binary feature domains `Fin (dom x)` and deterministic decomposable
circuits `NBCircuit` with equality atoms `x = v`.

Built over exact rational arithmetic (`ℚ`), finite sets (`Finset`), and dependent product spaces
without reals, measure theory, or unproved placeholders.
-/

set_option autoImplicit false

namespace PNP.ArenasBBL23SHAPNonBinaryCore

open scoped BigOperators
open PNP.DM02KnowledgeCompilationMapCore
open PNP.ArenasBBL23SHAPdDNNFCore

/-- Entity over finite non-binary feature domains `dom x` (`Fin (dom x)`). -/
abbrev NBEntity {n : Nat} (dom : Fin n → Nat) : Type := (x : Fin n) → Fin (dom x)

/-- Witness entities `e'` matching `e` on subset `S`. -/
def nbCw {n : Nat} {dom : Fin n → Nat} (e : NBEntity dom) (S : Finset (Fin n)) : Finset (NBEntity dom) :=
  Finset.univ.filter fun e' => ∀ x ∈ S, e' x = e x

/-- Product weight over features outside `S`: `∏_{x ∉ S} p_x(e'(x))`. -/
def nbProdWeightOff {n : Nat} {dom : Fin n → Nat} (S : Finset (Fin n))
    (p : (x : Fin n) → Fin (dom x) → ℚ) (e : NBEntity dom) : ℚ :=
  ∏ x ∈ Finset.univ \ S, p x (e x)

/-- Full non-binary product probability `∏_x p_x(e(x))`. -/
def nbProdWeight {n : Nat} {dom : Fin n → Nat} (p : (x : Fin n) → Fin (dom x) → ℚ) (e : NBEntity dom) : ℚ :=
  ∏ x : Fin n, p x (e x)

/-- Conditional expectation `E[M | e_S]` under a non-binary product distribution. -/
def nbCondExpProd {n : Nat} {dom : Fin n → Nat} (p : (x : Fin n) → Fin (dom x) → ℚ)
    (M : NBEntity dom → Bool) (e : NBEntity dom) (S : Finset (Fin n)) : ℚ :=
  ∑ e' ∈ nbCw e S, nbProdWeightOff S p e' * if M e' then 1 else 0

/-- Conditional expectation under an arbitrary non-binary discrete probability table `D`. -/
def nbCondExpDist {n : Nat} {dom : Fin n → Nat} (D : NBEntity dom → ℚ)
    (M : NBEntity dom → Bool) (e : NBEntity dom) (S : Finset (Fin n)) : ℚ :=
  if (∑ e' ∈ nbCw e S, D e') = 0 then 0
  else (∑ e' ∈ nbCw e S, D e' * if M e' then 1 else 0) / (∑ e' ∈ nbCw e S, D e')

/-- Non-binary Shapley score `SHAP(M, e, x)` over product distributions. -/
def nbShapProd {n : Nat} {dom : Fin n → Nat} (p : (x : Fin n) → Fin (dom x) → ℚ)
    (M : NBEntity dom → Bool) (e : NBEntity dom) (x : Fin n) : ℚ :=
  ∑ S ∈ (Finset.univ.erase x).powerset,
    shapWeight n S.card * (nbCondExpProd p M e (insert x S) - nbCondExpProd p M e S)

/-- Semantic locality: `M` depends only on coordinates in `V`. -/
def NBLocalTo {n : Nat} {dom : Fin n → Nat} (V : Finset (Fin n)) (M : NBEntity dom → Bool) : Prop :=
  ∀ e₁ e₂ : NBEntity dom, (∀ x ∈ V, e₁ x = e₂ x) → M e₁ = M e₂

private def nbCwEquiv {n : Nat} {dom : Fin n → Nat} (e : NBEntity dom) (S : Finset (Fin n)) :
    {e' : NBEntity dom // e' ∈ nbCw e S} ≃ ((y : ↥(Finset.univ \ S)) → Fin (dom y.1)) where
  toFun x y := x.1 y.1
  invFun f := ⟨fun z => if hz : z ∈ S then e z else f ⟨z, by simp [hz]⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => by simp [hz]⟩⟩
  left_inv x := Subtype.ext <| funext fun z => by
    dsimp only; split_ifs with hz
    · exact ((Finset.mem_filter.1 x.2).2 z hz).symm
    · rfl
  right_inv f := funext fun y => by simp [(Finset.mem_sdiff.1 y.2).2]

private theorem nbSum_cw_eq_sum_off {n : Nat} {dom : Fin n → Nat} (e : NBEntity dom)
    (S : Finset (Fin n)) (g : NBEntity dom → ℚ) :
    ∑ e' ∈ nbCw e S, g e' = ∑ f : (y : ↥(Finset.univ \ S)) → Fin (dom y.1),
      g fun z => if hz : z ∈ S then e z else f ⟨z, by simp [hz]⟩ := by
  rw [← Finset.sum_coe_sort (nbCw e S)]
  exact Fintype.sum_equiv (nbCwEquiv e S) _ _ fun x => congrArg g <| funext fun z => by
    dsimp only [nbCwEquiv]; split_ifs with hz
    · exact (Finset.mem_filter.1 x.2).2 z hz
    · rfl

private theorem nbSum_prod_eq_one {n : Nat} {dom : Fin n → Nat} (T : Finset (Fin n))
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) :
    (∑ f : (y : ↥T) → Fin (dom y.1), ∏ y : ↥T, p y.1 (f y)) = 1 := by
  rw [← Fintype.prod_sum (fun (y : ↥T) (v : Fin (dom y.1)) => p y.1 v)]
  exact Finset.prod_eq_one fun y _ => hp y.1

private theorem nbProd_coe_congr {n : Nat} (U : Finset (Fin n)) (g : Fin n → ℚ) (h : ↥U → ℚ)
    (hh : ∀ y : ↥U, h y = g y.1) : ∏ y : ↥U, h y = ∏ x ∈ U, g x := by
  rw [Finset.prod_congr rfl fun y _ => hh y, Finset.prod_coe_sort U g]

private theorem nbSum_prodWeightOff_cw {n : Nat} {dom : Fin n → Nat}
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (e : NBEntity dom) (S : Finset (Fin n)) :
    ∑ e' ∈ nbCw e S, nbProdWeightOff S p e' = 1 := by
  rw [nbSum_cw_eq_sum_off, ← nbSum_prod_eq_one (Finset.univ \ S) p hp]
  refine Fintype.sum_congr _ _ fun f => ?_
  rw [nbProdWeightOff]; symm
  exact nbProd_coe_congr (Finset.univ \ S) (fun x => p x (if hx : x ∈ S then e x else f ⟨x, by simp [hx]⟩)) _
    fun y => by simp [(Finset.mem_sdiff.1 y.2).2]

/-- `nbCondExpDist (nbProdWeight p)` agrees with `nbCondExpProd p` whenever `∏_{x ∈ S} p_x(e(x)) ≠ 0`. -/
theorem nbCondExpDist_prodWeight_eq {n : Nat} {dom : Fin n → Nat}
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (M : NBEntity dom → Bool) (e : NBEntity dom) (S : Finset (Fin n))
    (hne : (∏ x ∈ S, p x (e x)) ≠ 0) :
    nbCondExpDist (nbProdWeight p) M e S = nbCondExpProd p M e S := by
  have hsplit : ∀ e' ∈ nbCw e S,
      nbProdWeight p e' = (∏ x ∈ S, p x (e x)) * nbProdWeightOff S p e' := fun e' he' => by
    rw [nbProdWeight, nbProdWeightOff, ← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
    refine congrArg (· * ∏ x ∈ Finset.univ \ S, p x (e' x)) ?_
    exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.1 he').2 x hx]
  have hnum : ∑ e' ∈ nbCw e S, nbProdWeight p e' * (if M e' then (1 : ℚ) else 0) =
      (∏ x ∈ S, p x (e x)) * nbCondExpProd p M e S := by
    rw [nbCondExpProd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' he' => by rw [hsplit e' he', mul_assoc]
  have hden : ∑ e' ∈ nbCw e S, nbProdWeight p e' = ∏ x ∈ S, p x (e x) := by
    calc ∑ e' ∈ nbCw e S, nbProdWeight p e'
        = (∏ x ∈ S, p x (e x)) * ∑ e' ∈ nbCw e S, nbProdWeightOff S p e' := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun e' he' => hsplit e' he'
      _ = ∏ x ∈ S, p x (e x) := by rw [nbSum_prodWeightOff_cw p hp e S, mul_one]
  unfold nbCondExpDist; simp only [hnum, hden, hne, ↓reduceIte, mul_div_cancel_left₀ _ hne]

private def nbPiSplitEquiv {n : Nat} {dom : Fin n → Nat} {A B U : Finset (Fin n)}
    (hU : U = A ∪ B) (hdisj : Disjoint A B) :
    ((y : ↥U) → Fin (dom y.1)) ≃ ((y : ↥A) → Fin (dom y.1)) × ((y : ↥B) → Fin (dom y.1)) where
  toFun f := (fun y => f ⟨y.1, hU ▸ Finset.mem_union_left B y.2⟩,
    fun y => f ⟨y.1, hU ▸ Finset.mem_union_right A y.2⟩)
  invFun q y := if hy : y.1 ∈ A then q.1 ⟨y.1, hy⟩
    else q.2 ⟨y.1, (Finset.mem_union.1 (hU ▸ y.2)).resolve_left hy⟩
  left_inv _ := funext fun _ => by dsimp only; split_ifs <;> rfl
  right_inv _ := Prod.ext (funext fun y => by simp [y.2])
    (funext fun y => by simp [Finset.disjoint_right.1 hdisj y.2])

private theorem nbProd_split {n : Nat} {dom : Fin n → Nat} {A B U : Finset (Fin n)}
    (hU : U = A ∪ B) (hdisj : Disjoint A B) (p : (x : Fin n) → Fin (dom x) → ℚ)
    (f : (y : ↥U) → Fin (dom y.1)) :
    ∏ y : ↥U, p y.1 (f y) = (∏ y : ↥A, p y.1 ((nbPiSplitEquiv hU hdisj f).1 y)) *
      (∏ y : ↥B, p y.1 ((nbPiSplitEquiv hU hdisj f).2 y)) := by
  let g : Fin n → ℚ := fun x => if hx : x ∈ U then p x (f ⟨x, hx⟩) else 1
  have h1 : ∏ y : ↥U, p y.1 (f y) = ∏ x ∈ U, g x :=
    nbProd_coe_congr U g _ fun y => by simp [g, y.2]
  have h2 : ∏ y : ↥A, p y.1 ((nbPiSplitEquiv hU hdisj f).1 y) = ∏ x ∈ A, g x :=
    nbProd_coe_congr A g _ fun y => by simp [g, nbPiSplitEquiv, hU ▸ Finset.mem_union_left B y.2]
  have h3 : ∏ y : ↥B, p y.1 ((nbPiSplitEquiv hU hdisj f).2 y) = ∏ x ∈ B, g x :=
    nbProd_coe_congr B g _ fun y => by simp [g, nbPiSplitEquiv, hU ▸ Finset.mem_union_right A y.2]
  rw [h1, h2, h3, hU, Finset.prod_union hdisj]

private theorem nbCondExpProd_on {n : Nat} {dom : Fin n → Nat} {V : Finset (Fin n)}
    {M : NBEntity dom → Bool} (hloc : NBLocalTo V M) {p : (x : Fin n) → Fin (dom x) → ℚ}
    (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (e : NBEntity dom) (S : Finset (Fin n)) :
    nbCondExpProd p M e S = ∑ f : (y : ↥(V \ S)) → Fin (dom y.1), (∏ y : ↥(V \ S), p y.1 (f y)) *
      if M fun z => if hz : z ∈ V \ S then f ⟨z, hz⟩ else e z then 1 else 0 := by
  have hU : Finset.univ \ S = (V \ S) ∪ ((Finset.univ \ S) \ (V \ S)) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]; tauto
  have hdisj : Disjoint (V \ S) ((Finset.univ \ S) \ (V \ S)) := disjoint_sdiff_self_right
  rw [nbCondExpProd, nbSum_cw_eq_sum_off, Fintype.sum_equiv (nbPiSplitEquiv hU hdisj) _
    (fun q => ((∏ y : ↥(V \ S), p y.1 (q.1 y)) *
      if M fun z => if hz : z ∈ V \ S then q.1 ⟨z, hz⟩ else e z then 1 else 0) *
      (∏ y : ↥((Finset.univ \ S) \ (V \ S)), p y.1 (q.2 y))) fun f => by
      have hpw : nbProdWeightOff S p (fun z => if hz : z ∈ S then e z else f ⟨z, by simp [hz]⟩) =
          (∏ y : ↥(V \ S), p y.1 ((nbPiSplitEquiv hU hdisj f).1 y)) *
          (∏ y : ↥((Finset.univ \ S) \ (V \ S)), p y.1 ((nbPiSplitEquiv hU hdisj f).2 y)) := by
        rw [← nbProd_split hU hdisj p f, nbProdWeightOff]; symm
        exact nbProd_coe_congr (Finset.univ \ S)
          (fun x => p x (if hx : x ∈ S then e x else f ⟨x, by simp [hx]⟩)) _ fun y => by
          simp [(Finset.mem_sdiff.1 y.2).2]
      have hM : M (fun z => if hz : z ∈ S then e z else f ⟨z, by simp [hz]⟩) =
          M (fun z => if hz : z ∈ V \ S then (nbPiSplitEquiv hU hdisj f).1 ⟨z, hz⟩ else e z) :=
        hloc _ _ fun z hz => by
          by_cases hzS : z ∈ S
          · simp [hzS]
          · have hzVS : z ∈ V \ S := Finset.mem_sdiff.2 ⟨hz, hzS⟩
            simp [hzS, hzVS, nbPiSplitEquiv]
      rw [hpw, hM, mul_right_comm]]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f₁ _ => ?_
  have hsub : ∀ f₂ : (y : ↥((Finset.univ \ S) \ (V \ S))) → Fin (dom y.1),
      ((∏ y : ↥(V \ S), p y.1 ((f₁, f₂).1 y)) *
        if M fun z => if hz : z ∈ V \ S then (f₁, f₂).1 ⟨z, hz⟩ else e z then 1 else 0) *
        (∏ y : ↥((Finset.univ \ S) \ (V \ S)), p y.1 ((f₁, f₂).2 y)) =
      ((∏ y : ↥(V \ S), p y.1 (f₁ y)) *
        if M fun z => if hz : z ∈ V \ S then f₁ ⟨z, hz⟩ else e z then 1 else 0) *
        (∏ y : ↥((Finset.univ \ S) \ (V \ S)), p y.1 (f₂ y)) := fun _ => rfl
  simp_rw [hsub]; rw [← Finset.mul_sum, nbSum_prod_eq_one _ p hp, mul_one]

/-- Locality for non-binary `nbCondExpProd`: conditioning on `S` equals conditioning on `S ∩ V`. -/
theorem nbCondExpProd_local_inter {n : Nat} {dom : Fin n → Nat} {V : Finset (Fin n)}
    {M : NBEntity dom → Bool} (hloc : NBLocalTo V M) {p : (x : Fin n) → Fin (dom x) → ℚ}
    (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (e : NBEntity dom) (S : Finset (Fin n)) :
    nbCondExpProd p M e S = nbCondExpProd p M e (S ∩ V) := by
  have hsd : V \ (S ∩ V) = V \ S := by ext z; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [nbCondExpProd_on hloc hp e S, nbCondExpProd_on hloc hp e (S ∩ V)]
  let eqv : ((y : ↥(V \ S)) → Fin (dom y.1)) ≃ ((y : ↥(V \ (S ∩ V))) → Fin (dom y.1)) :=
    { toFun := fun f y => f ⟨y.1, hsd ▸ y.2⟩
      invFun := fun f y => f ⟨y.1, hsd.symm ▸ y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv eqv _ _ fun f => by
    have hp1 : ∏ y : ↥(V \ S), p y.1 (f y) = ∏ y : ↥(V \ (S ∩ V)), p y.1 (eqv f y) := by
      let g : Fin n → ℚ := fun x => if hx : x ∈ V \ S then p x (f ⟨x, hx⟩) else 1
      have ha := nbProd_coe_congr (V \ S) g (fun y => p y.1 (f y)) fun y => by
        simp only [g, y.2, ↓reduceDIte]
      have hb := nbProd_coe_congr (V \ (S ∩ V)) g (fun y => p y.1 (eqv f y)) fun y => by
        have hy : y.1 ∈ V \ S := hsd ▸ y.2
        simp only [g, hy, ↓reduceDIte]; rfl
      rw [ha, hb, hsd]
    have hM1 : (fun z => if hz : z ∈ V \ S then f ⟨z, hz⟩ else e z) =
        fun z => if hz : z ∈ V \ (S ∩ V) then eqv f ⟨z, hz⟩ else e z := funext fun z => by
      by_cases hz : z ∈ V \ S
      · simp [hz, eqv]
      · simp [hz]
    rw [hp1, hM1]

/-- Multiplicative factorization of `nbCondExpProd` across variable-disjoint classifiers. -/
theorem nbCondExpProd_indep_and {n : Nat} {dom : Fin n → Nat} {V₁ V₂ : Finset (Fin n)}
    {M₁ M₂ : NBEntity dom → Bool} (h1 : NBLocalTo V₁ M₁) (h2 : NBLocalTo V₂ M₂)
    (hdisj : Disjoint V₁ V₂) {p : (x : Fin n) → Fin (dom x) → ℚ}
    (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (e : NBEntity dom) (S : Finset (Fin n)) :
    nbCondExpProd p (fun e' => M₁ e' && M₂ e') e S =
      nbCondExpProd p M₁ e S * nbCondExpProd p M₂ e S := by
  have h12 : NBLocalTo (V₁ ∪ V₂) (fun e' => M₁ e' && M₂ e') := fun e₁ e₂ he => by
    dsimp only
    rw [h1 e₁ e₂ (fun x hx => he x (Finset.mem_union_left _ hx)),
        h2 e₁ e₂ (fun x hx => he x (Finset.mem_union_right _ hx))]
  have hU : (V₁ ∪ V₂) \ S = (V₁ \ S) ∪ (V₂ \ S) := by ext z; simp [Finset.mem_sdiff]; tauto
  have hd : Disjoint (V₁ \ S) (V₂ \ S) := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  rw [nbCondExpProd_on h12 hp, nbCondExpProd_on h1 hp, nbCondExpProd_on h2 hp]
  have hsumEq :
      (∑ f : (y : ↥((V₁ ∪ V₂) \ S)) → Fin (dom y.1), (∏ y : ↥((V₁ ∪ V₂) \ S), p y.1 (f y)) *
        if M₁ (fun z => if hz : z ∈ (V₁ ∪ V₂) \ S then f ⟨z, hz⟩ else e z) &&
           M₂ (fun z => if hz : z ∈ (V₁ ∪ V₂) \ S then f ⟨z, hz⟩ else e z) then 1 else 0) =
      ∑ q : ((y : ↥(V₁ \ S)) → Fin (dom y.1)) × ((y : ↥(V₂ \ S)) → Fin (dom y.1)),
        ((∏ y : ↥(V₁ \ S), p y.1 (q.1 y)) *
          if M₁ fun z => if hz : z ∈ V₁ \ S then q.1 ⟨z, hz⟩ else e z then 1 else 0) *
        ((∏ y : ↥(V₂ \ S), p y.1 (q.2 y)) *
          if M₂ fun z => if hz : z ∈ V₂ \ S then q.2 ⟨z, hz⟩ else e z then 1 else 0) := by
    refine Fintype.sum_equiv (nbPiSplitEquiv hU hd) _ _ fun f => ?_
    have hM1 : M₁ (fun z => if hz : z ∈ (V₁ ∪ V₂) \ S then f ⟨z, hz⟩ else e z) =
        M₁ (fun z => if hz : z ∈ V₁ \ S then (nbPiSplitEquiv hU hd f).1 ⟨z, hz⟩ else e z) :=
      h1 _ _ fun z hz => by
        by_cases hzS : z ∈ S
        · simp [hzS]
        · have hz1 : z ∈ V₁ \ S := Finset.mem_sdiff.2 ⟨hz, hzS⟩
          simp [nbPiSplitEquiv, hz1, hU ▸ Finset.mem_union_left _ hz1]
    have hM2 : M₂ (fun z => if hz : z ∈ (V₁ ∪ V₂) \ S then f ⟨z, hz⟩ else e z) =
        M₂ (fun z => if hz : z ∈ V₂ \ S then (nbPiSplitEquiv hU hd f).2 ⟨z, hz⟩ else e z) :=
      h2 _ _ fun z hz => by
        by_cases hzS : z ∈ S
        · simp [hzS]
        · have hz2 : z ∈ V₂ \ S := Finset.mem_sdiff.2 ⟨hz, hzS⟩
          simp [nbPiSplitEquiv, hz2, hU ▸ Finset.mem_union_right _ hz2]
    rw [nbProd_split hU hd p f, hM1, hM2]
    cases hB1 : M₁ (fun z => if hz : z ∈ V₁ \ S then (nbPiSplitEquiv hU hd f).1 ⟨z, hz⟩ else e z) <;>
      cases hB2 : M₂ (fun z => if hz : z ∈ V₂ \ S then (nbPiSplitEquiv hU hd f).2 ⟨z, hz⟩ else e z) <;>
      simp
  have hsub : ∀ f₁ : (y : ↥(V₁ \ S)) → Fin (dom y.1), ∀ f₂ : (y : ↥(V₂ \ S)) → Fin (dom y.1),
      ((∏ y : ↥(V₁ \ S), p y.1 ((f₁, f₂).1 y)) *
        if M₁ fun z => if hz : z ∈ V₁ \ S then (f₁, f₂).1 ⟨z, hz⟩ else e z then 1 else 0) *
      ((∏ y : ↥(V₂ \ S), p y.1 ((f₁, f₂).2 y)) *
        if M₂ fun z => if hz : z ∈ V₂ \ S then (f₁, f₂).2 ⟨z, hz⟩ else e z then 1 else 0) =
      ((∏ y : ↥(V₁ \ S), p y.1 (f₁ y)) *
        if M₁ fun z => if hz : z ∈ V₁ \ S then f₁ ⟨z, hz⟩ else e z then 1 else 0) *
      ((∏ y : ↥(V₂ \ S), p y.1 (f₂ y)) *
        if M₂ fun z => if hz : z ∈ V₂ \ S then f₂ ⟨z, hz⟩ else e z then 1 else 0) := fun _ _ => rfl
  rw [hsumEq, Fintype.sum_prod_type]
  simp_rw [hsub]; rw [← Fintype.sum_mul_sum]

private theorem nbCondExpProd_not {n : Nat} {dom : Fin n → Nat} (p : (x : Fin n) → Fin (dom x) → ℚ)
    (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (M : NBEntity dom → Bool)
    (e : NBEntity dom) (S : Finset (Fin n)) :
    nbCondExpProd p (fun e' => !M e') e S = 1 - nbCondExpProd p M e S := by
  conv_rhs => lhs; rw [← nbSum_prodWeightOff_cw p hp e S]
  rw [nbCondExpProd, nbCondExpProd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases hM : M e' = true <;> simp [hM]

private theorem nbCondExpProd_disjoint_or {n : Nat} {dom : Fin n → Nat}
    (p : (x : Fin n) → Fin (dom x) → ℚ) (M₁ M₂ : NBEntity dom → Bool)
    (e : NBEntity dom) (S : Finset (Fin n))
    (hdisj : ∀ e' : NBEntity dom, ¬(M₁ e' = true ∧ M₂ e' = true)) :
    nbCondExpProd p (fun e' => M₁ e' || M₂ e') e S =
      nbCondExpProd p M₁ e S + nbCondExpProd p M₂ e S := by
  simp only [nbCondExpProd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases h1 : M₁ e' = true <;> by_cases h2 : M₂ e' = true
  · exact absurd ⟨h1, h2⟩ (hdisj e')
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Update coordinate `x` of a non-binary entity `e` to `v : Fin (dom x)`. -/
def nbUpdate {n : Nat} {dom : Fin n → Nat} (e : NBEntity dom) (x : Fin n)
    (v : Fin (dom x)) : NBEntity dom :=
  fun y => if h : y = x then h ▸ v else e y

private def nbSingletonPiEquiv {n : Nat} {dom : Fin n → Nat} (x : Fin n) :
    ((y : ↥({x} : Finset (Fin n))) → Fin (dom y.1)) ≃ Fin (dom x) where
  toFun f := f ⟨x, Finset.mem_singleton_self x⟩
  invFun v y := (Finset.mem_singleton.1 y.2).symm ▸ v
  left_inv _ := funext fun ⟨_, hz⟩ => by obtain rfl := Finset.mem_singleton.1 hz; rfl
  right_inv _ := rfl

private theorem nbCondExpProd_split_var {n : Nat} {dom : Fin n → Nat}
    (p : (x : Fin n) → Fin (dom x) → ℚ) (M : NBEntity dom → Bool)
    (e : NBEntity dom) {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S) :
    nbCondExpProd p M e S =
      ∑ v : Fin (dom x), p x v * nbCondExpProd p M (nbUpdate e x v) (insert x S) := by
  have hU : Finset.univ \ S = {x} ∪ (Finset.univ \ insert x S) := by
    ext y; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    by_cases hyx : y = x
    · subst hyx; simp [hx]
    · simp [hyx]
  have hd : Disjoint {x} (Finset.univ \ insert x S) := Finset.disjoint_singleton_left.2 (by simp)
  rw [nbCondExpProd, nbSum_cw_eq_sum_off, Fintype.sum_equiv (nbPiSplitEquiv hU hd) _
    (fun q => p x (nbSingletonPiEquiv x q.1) * (∏ y : ↥(Finset.univ \ insert x S), p y.1 (q.2 y)) *
      if M fun z => if hz : z ∈ insert x S then nbUpdate e x (nbSingletonPiEquiv x q.1) z
        else q.2 ⟨z, by simp [hz]⟩ then 1 else 0) fun f => by
      have hp1 : ∏ y : ↥({x} : Finset (Fin n)), p y.1 ((nbPiSplitEquiv hU hd f).1 y) =
          p x (nbSingletonPiEquiv x (nbPiSplitEquiv hU hd f).1) := by
        rw [nbProd_coe_congr ({x} : Finset (Fin n))
          (fun y => if hy : y ∈ ({x} : Finset (Fin n)) then p y ((nbPiSplitEquiv hU hd f).1 ⟨y, hy⟩) else 1)
          _ fun y => by simp only [y.2, ↓reduceDIte], Finset.prod_singleton]
        simp only [Finset.mem_singleton_self, ↓reduceDIte]; rfl
      have hpw : nbProdWeightOff S p (fun z => if hz : z ∈ S then e z else f ⟨z, by simp [hz]⟩) =
          p x (nbSingletonPiEquiv x (nbPiSplitEquiv hU hd f).1) *
          ∏ y : ↥(Finset.univ \ insert x S), p y.1 ((nbPiSplitEquiv hU hd f).2 y) := by
        rw [← hp1, ← nbProd_split hU hd p f, nbProdWeightOff]; symm
        exact nbProd_coe_congr (Finset.univ \ S)
          (fun y => p y (if hy : y ∈ S then e y else f ⟨y, by simp [hy]⟩)) _ fun y => by
          have hyS : y.1 ∉ S := (Finset.mem_sdiff.1 y.2).2
          simp only [hyS, ↓reduceDIte]
      have hM : (fun z => if hz : z ∈ S then e z else f ⟨z, by simp [hz]⟩) =
          fun z => if hz : z ∈ insert x S then
            nbUpdate e x (nbSingletonPiEquiv x (nbPiSplitEquiv hU hd f).1) z
            else (nbPiSplitEquiv hU hd f).2 ⟨z, by simp [hz]⟩ := funext fun z => by
        by_cases hzS : z ∈ S
        · have hzx : z ≠ x := fun h => hx (h ▸ hzS)
          simp [hzS, Finset.mem_insert_of_mem hzS, nbUpdate, hzx]
        · by_cases hzx : z = x
          · subst hzx; simp [hzS, nbUpdate, nbSingletonPiEquiv, nbPiSplitEquiv]
          · simp [hzS, Finset.mem_insert, hzx, nbPiSplitEquiv]
      rw [hpw, hM]]
  rw [Fintype.sum_prod_type, Fintype.sum_equiv (nbSingletonPiEquiv x) _
    (fun v => p x v * nbCondExpProd p M (nbUpdate e x v) (insert x S)) fun g => by
      rw [nbCondExpProd, nbSum_cw_eq_sum_off, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f₂ _ => ?_
      have hpw2 : nbProdWeightOff (insert x S) p
          (fun z => if hz : z ∈ insert x S then nbUpdate e x (nbSingletonPiEquiv x g) z
            else f₂ ⟨z, by simp [hz]⟩) =
          ∏ y : ↥(Finset.univ \ insert x S), p y.1 (f₂ y) := by
        rw [nbProdWeightOff]; symm
        exact nbProd_coe_congr (Finset.univ \ insert x S)
          (fun y => p y (if hy : y ∈ insert x S then nbUpdate e x (nbSingletonPiEquiv x g) y
            else f₂ ⟨y, by simp [hy]⟩)) _ fun y => by
          have hyS : y.1 ∉ insert x S := (Finset.mem_sdiff.1 y.2).2
          simp only [hyS, ↓reduceDIte]
      rw [hpw2, mul_assoc]]

private theorem nbCondExpProd_cond_eq {n : Nat} {dom : Fin n → Nat}
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (M : NBEntity dom → Bool) (e : NBEntity dom) {S : Finset (Fin n)} {x : Fin n} (hx : x ∉ S)
    (v : Fin (dom x)) :
    nbCondExpProd p (fun e' => M (nbUpdate e' x v)) e S =
      nbCondExpProd p M (nbUpdate e x v) (insert x S) := by
  rw [nbCondExpProd_split_var p (fun e' => M (nbUpdate e' x v)) e hx]
  have hupd : ∀ u : Fin (dom x),
      nbCondExpProd p (fun e' => M (nbUpdate e' x v)) (nbUpdate e x u) (insert x S) =
      nbCondExpProd p M (nbUpdate e x v) (insert x S) := fun u => by
    simp only [nbCondExpProd]
    refine Finset.sum_bij (fun e' _ => nbUpdate e' x v) ?_ ?_ ?_ ?_
    · intro e' he'; simp only [nbCw, Finset.mem_filter, Finset.mem_univ, true_and] at he' ⊢
      intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
      · simp [nbUpdate]
      · have hne : y ≠ x := fun h => hx (h ▸ hyS)
        simpa [nbUpdate, hne] using he' y (Finset.mem_insert_of_mem hyS)
    · intro a ha b hb hab; funext y; by_cases hy : y = x
      · subst hy
        have ha1 := (Finset.mem_filter.1 ha).2 y (Finset.mem_insert_self y S)
        have hb1 := (Finset.mem_filter.1 hb).2 y (Finset.mem_insert_self y S)
        exact ha1.trans hb1.symm
      · simpa [nbUpdate, hy] using congrFun hab y
    · intro e'' he''; refine ⟨nbUpdate e'' x u, ?_, ?_⟩
      · simp only [nbCw, Finset.mem_filter, Finset.mem_univ, true_and] at he'' ⊢
        intro y hy; rcases Finset.mem_insert.1 hy with rfl | hyS
        · simp [nbUpdate]
        · have hne : y ≠ x := fun h => hx (h ▸ hyS)
          simpa [nbUpdate, hne] using he'' y (Finset.mem_insert_of_mem hyS)
      · funext y; by_cases hy : y = x
        · subst hy
          have hev : e'' y = v := by
            simpa [nbUpdate] using (Finset.mem_filter.1 he'').2 y (Finset.mem_insert_self y S)
          simp [nbUpdate, hev]
        · simp [nbUpdate, hy]
    · intro e' _; congr 1; rw [nbProdWeightOff, nbProdWeightOff]
      have hcongr : ∀ y ∈ Finset.univ \ insert x S, p y (e' y) = p y (nbUpdate e' x v y) := fun y hy => by
        have hyx : y ≠ x := fun h => by simp [h] at hy
        simp [nbUpdate, hyx]
      exact Finset.prod_congr rfl hcongr
  simp_rw [hupd, ← Finset.sum_mul, hp x, one_mul]

/-- Circuit gates over non-binary equality atoms `x = v` (`v ∈ dom x`). -/
inductive NBCircuitNode {n : Nat} (dom : Fin n → Nat) where
  | const (b : Bool)
  | eqLit (x : Fin n) (v : Fin (dom x))
  | notGate (c : Nat)
  | andGate (cs : List Nat)
  | orGate (cs : List Nat)
  deriving DecidableEq

/-- Child indices of a non-binary circuit gate. -/
def NBCircuitNode.children {n : Nat} {dom : Fin n → Nat} : NBCircuitNode dom → List Nat
  | .const _ | .eqLit _ _ => []
  | .notGate c => [c]
  | .andGate cs | .orGate cs => cs

/-- Directed acyclic Boolean circuit over non-binary equality atoms `x = v`. -/
structure NBCircuit {n : Nat} (dom : Fin n → Nat) where
  nodes : List (NBCircuitNode dom)
  root : Nat
  deriving DecidableEq

/-- Number of gates in a non-binary circuit `C`. -/
def NBCircuit.size {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Nat := C.nodes.length

/-- Total number of incoming wires in a non-binary circuit `C`. -/
def NBCircuit.edgeSize {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Nat :=
  (C.nodes.map (fun nd => nd.children.length)).sum

/-- Topological well-formedness (`c < i`) and valid root index for `NBCircuit`. -/
def NBCircuit.WellFormed {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Prop :=
  C.root < C.nodes.length ∧ ∀ i : Nat, ∀ nd : NBCircuitNode dom, C.nodes[i]? = some nd →
    ∀ c ∈ nd.children, c < i

/-- Evaluate gate `i` in `nodes` on non-binary entity `e`. -/
def NBCircuit.evalAt {n : Nat} {dom : Fin n → Nat} (nodes : List (NBCircuitNode dom))
    (e : NBEntity dom) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.eqLit v w) => decide (e v = w)
  | some (.notGate c) => if _h : c < i then !NBCircuit.evalAt nodes e c else false
  | some (.andGate kids) => kids.all fun c => if _h : c < i then NBCircuit.evalAt nodes e c else false
  | some (.orGate kids) => kids.any fun c => if _h : c < i then NBCircuit.evalAt nodes e c else false
termination_by i

/-- Evaluate a non-binary circuit at its root gate. -/
def NBCircuit.eval {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) (e : NBEntity dom) : Bool :=
  NBCircuit.evalAt C.nodes e C.root

/-- Syntactic variable support `var(g)` of gate `i` in `nodes`. -/
def NBCircuit.varsAt {n : Nat} {dom : Fin n → Nat} (nodes : List (NBCircuitNode dom))
    (i : Nat) : Finset (Fin n) :=
  match nodes[i]? with
  | none | some (.const _) => ∅
  | some (.eqLit v _) => {v}
  | some (.notGate c) => if _h : c < i then NBCircuit.varsAt nodes c else ∅
  | some (.andGate kids) | some (.orGate kids) =>
      unionFinsets kids fun c => if _h : c < i then NBCircuit.varsAt nodes c else ∅
termination_by i

/-- Syntactic variable support at the root gate of `C`. -/
def NBCircuit.vars {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Finset (Fin n) :=
  NBCircuit.varsAt C.nodes C.root

/-- Decomposability for `NBCircuit`: distinct children of every `∧`-gate have disjoint `varsAt`. -/
def NBCircuit.IsDecomposable {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, C.nodes[i]? = some (.andGate kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (NBCircuit.varsAt C.nodes kids[p]) (NBCircuit.varsAt C.nodes kids[q])

/-- Determinism for `NBCircuit`: distinct children of every `∨`-gate are mutually exclusive. -/
def NBCircuit.IsDeterministic {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, C.nodes[i]? = some (.orGate kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      ∀ e : NBEntity dom, ¬(NBCircuit.evalAt C.nodes e kids[p] = true ∧ NBCircuit.evalAt C.nodes e kids[q] = true)

/-- Bundled well-formed, deterministic, decomposable `NBCircuit` predicate (`d-D`). -/
def NBCircuit.IsDetDecomp {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom) : Prop :=
  C.WellFormed ∧ C.IsDecomposable ∧ C.IsDeterministic

private theorem nbEvalAt_local {n : Nat} {dom : Fin n → Nat}
    (nodes : List (NBCircuitNode dom)) (i : Nat) :
    NBLocalTo (NBCircuit.varsAt nodes i) (fun e => NBCircuit.evalAt nodes e i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro e₁ e₂ he; dsimp only; cases hnd : nodes[i]? with
    | none => rw [NBCircuit.evalAt, hnd, NBCircuit.evalAt, hnd]
    | some nd => cases nd with
      | const b => rw [NBCircuit.evalAt, hnd, NBCircuit.evalAt, hnd]
      | eqLit v w =>
        have hv : v ∈ NBCircuit.varsAt nodes i := by rw [NBCircuit.varsAt, hnd]; simp
        rw [NBCircuit.evalAt, hnd, NBCircuit.evalAt, hnd]
        dsimp only
        rw [he v hv]
      | notGate c =>
        rw [NBCircuit.evalAt, hnd, NBCircuit.evalAt, hnd]
        by_cases hci : c < i
        · have hv : NBCircuit.varsAt nodes c ⊆ NBCircuit.varsAt nodes i := by
            intro z hz; rw [NBCircuit.varsAt, hnd]; simp [hci, hz]
          simp [hci, ih c hci e₁ e₂ fun z hz => he z (hv hz)]
        · simp [hci]
      | andGate kids =>
        rw [NBCircuit.evalAt, hnd, NBCircuit.evalAt, hnd]
        refine circList_all_congr fun c hc => ?_
        by_cases hci : c < i
        · have hv : NBCircuit.varsAt nodes c ⊆ NBCircuit.varsAt nodes i := by
            intro z hz; rw [NBCircuit.varsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hz]⟩
          simp [hci, ih c hci e₁ e₂ fun z hz => he z (hv hz)]
        · simp [hci]
      | orGate kids =>
        rw [NBCircuit.evalAt, hnd, NBCircuit.evalAt, hnd]
        refine circList_any_congr fun c hc => ?_
        by_cases hci : c < i
        · have hv : NBCircuit.varsAt nodes c ⊆ NBCircuit.varsAt nodes i := by
            intro z hz; rw [NBCircuit.varsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hz]⟩
          simp [hci, ih c hci e₁ e₂ fun z hz => he z (hv hz)]
        · simp [hci]

/-- Condition one equality-atom gate on `x = v`: `x = w` becomes `const (w = v)`. -/
def nbConditionNode {n : Nat} {dom : Fin n → Nat} (x : Fin n) (v : Fin (dom x)) :
    NBCircuitNode dom → NBCircuitNode dom
  | .eqLit y w => if y = x then .const (decide (w.val = v.val)) else .eqLit y w
  | nd => nd

/-- Conditioning `C_{x = v}` substituting `x = v` throughout all equality leaves. -/
def nbConditionCircuit {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom)
    (x : Fin n) (v : Fin (dom x)) : NBCircuit dom :=
  ⟨C.nodes.map (nbConditionNode x v), C.root⟩

private theorem nbConditionCircuit_evalAt {n : Nat} {dom : Fin n → Nat}
    (nodes : List (NBCircuitNode dom)) (x : Fin n) (v : Fin (dom x)) (e : NBEntity dom) (i : Nat) :
    NBCircuit.evalAt (nodes.map (nbConditionNode x v)) e i =
      NBCircuit.evalAt nodes (nbUpdate e x v) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : nodes[i]? with
    | none =>
      have hnd' : (nodes.map (nbConditionNode x v))[i]? = none := by simp [hnd]
      rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]
    | some nd =>
      have hnd' : (nodes.map (nbConditionNode x v))[i]? = some (nbConditionNode x v nd) := by simp [hnd]
      cases nd with
      | const b =>
        simp only [nbConditionNode] at hnd'
        rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]
      | eqLit y w =>
        by_cases hyx : y = x
        · subst hyx
          rw [show nbConditionNode y v (.eqLit y w) = .const (decide (w.val = v.val)) by simp [nbConditionNode]] at hnd'
          rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]; simp [nbUpdate, Fin.ext_iff, eq_comm]
        · rw [show nbConditionNode x v (.eqLit y w) = .eqLit y w by simp [nbConditionNode, hyx]] at hnd'
          rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]; simp [nbUpdate, hyx]
      | notGate c =>
        rw [show nbConditionNode x v (.notGate c) = .notGate c by rfl] at hnd'
        rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]
        by_cases hci : c < i <;> simp [hci, ih]
      | andGate kids =>
        rw [show nbConditionNode x v (.andGate kids) = .andGate kids by rfl] at hnd'
        rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]
        exact circList_all_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
      | orGate kids =>
        rw [show nbConditionNode x v (.orGate kids) = .orGate kids by rfl] at hnd'
        rw [NBCircuit.evalAt, hnd', NBCircuit.evalAt, hnd]
        exact circList_any_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]

private theorem nbConditionCircuit_varsAt {n : Nat} {dom : Fin n → Nat}
    (nodes : List (NBCircuitNode dom)) (x : Fin n) (v : Fin (dom x)) (i : Nat) :
    NBCircuit.varsAt (nodes.map (nbConditionNode x v)) i = (NBCircuit.varsAt nodes i).erase x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : nodes[i]? with
    | none =>
      have hnd' : (nodes.map (nbConditionNode x v))[i]? = none := by simp [hnd]
      rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd]; simp
    | some nd =>
      have hnd' : (nodes.map (nbConditionNode x v))[i]? = some (nbConditionNode x v nd) := by simp [hnd]
      cases nd with
      | const b =>
        simp only [nbConditionNode] at hnd'
        rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd]; simp
      | eqLit y w =>
        by_cases hyx : y = x
        · subst hyx; simp only [nbConditionNode, ↓reduceIte] at hnd'
          rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd]; simp
        · simp only [nbConditionNode, hyx, ↓reduceIte] at hnd'
          rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd]
          exact (Finset.erase_eq_of_notMem (by simp [Ne.symm hyx])).symm
      | notGate c =>
        rw [show nbConditionNode x v (.notGate c) = .notGate c by rfl] at hnd'
        rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd]
        by_cases hci : c < i <;> simp [hci, ih]
      | andGate kids =>
        rw [show nbConditionNode x v (.andGate kids) = .andGate kids by rfl] at hnd'
        rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd, unionFinsets_erase]
        exact unionFinsets_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]
      | orGate kids =>
        rw [show nbConditionNode x v (.orGate kids) = .orGate kids by rfl] at hnd'
        rw [NBCircuit.varsAt, hnd', NBCircuit.varsAt, hnd, unionFinsets_erase]
        exact unionFinsets_congr fun c _ => by by_cases hci : c < i <;> simp [hci, ih]

/-- Conditioning `nbConditionCircuit C x v` preserves `NBCircuit.IsDetDecomp`. -/
theorem nbConditionCircuit_isDetDecomp {n : Nat} {dom : Fin n → Nat} {C : NBCircuit dom}
    (h : C.IsDetDecomp) (x : Fin n) (v : Fin (dom x)) : (nbConditionCircuit C x v).IsDetDecomp := by
  refine ⟨⟨by simpa [nbConditionCircuit] using h.1.1, fun i nd hnd c hc => ?_⟩, ?_, ?_⟩
  · simp only [nbConditionCircuit, List.getElem?_map] at hnd
    cases hold : C.nodes[i]? with
    | none => simp [hold] at hnd
    | some old =>
      rw [hold] at hnd; simp only [Option.map_some, Option.some.injEq] at hnd; subst hnd
      have hch : (nbConditionNode x v old).children = old.children := by
        cases old with
        | eqLit y _ => by_cases h : y = x <;> simp [nbConditionNode, h, NBCircuitNode.children]
        | _ => rfl
      rw [hch] at hc; exact h.1.2 i old hold c hc
  · intro i kids hnd p q hpq; simp only [nbConditionCircuit, List.getElem?_map] at hnd
    cases hold : C.nodes[i]? with
    | none => simp [hold] at hnd
    | some old =>
      rw [hold] at hnd; simp only [Option.map_some, Option.some.injEq] at hnd
      have holdAnd : old = .andGate kids := by
        cases old with
        | eqLit y _ => by_cases hy : y = x <;> simp [nbConditionNode, hy] at hnd
        | const _ | notGate _ | orGate _ => simp [nbConditionNode] at hnd
        | andGate _ => simpa [nbConditionNode] using hnd
      subst holdAnd
      dsimp only [nbConditionCircuit]
      rw [nbConditionCircuit_varsAt, nbConditionCircuit_varsAt]
      exact (h.2.1 i kids hold p q hpq).mono (Finset.erase_subset x _) (Finset.erase_subset x _)
  · intro i kids hnd p q hpq e ⟨h1, h2⟩; simp only [nbConditionCircuit, List.getElem?_map] at hnd
    cases hold : C.nodes[i]? with
    | none => simp [hold] at hnd
    | some old =>
      rw [hold] at hnd; simp only [Option.map_some, Option.some.injEq] at hnd
      have holdOr : old = .orGate kids := by
        cases old with
        | eqLit y _ => by_cases hy : y = x <;> simp [nbConditionNode, hy] at hnd
        | const _ | notGate _ | andGate _ => simp [nbConditionNode] at hnd
        | orGate _ => simpa [nbConditionNode] using hnd
      subst holdOr
      dsimp only [nbConditionCircuit] at h1 h2
      rw [nbConditionCircuit_evalAt] at h1 h2
      exact h.2.2 i kids hold p q hpq (nbUpdate e x v) ⟨h1, h2⟩

/-- Subset-size-restricted conditional expectation `H(M, e, ℓ)` over non-binary features. -/
def nbHRestr {n : Nat} {dom : Fin n → Nat} (p : (x : Fin n) → Fin (dom x) → ℚ)
    (M : NBEntity dom → Bool) (e : NBEntity dom) (V : Finset (Fin n)) (ℓ : Nat) : ℚ :=
  GenHRestr (nbCondExpProd p M e) V ℓ

private theorem nbHRestr_not {n : Nat} {dom : Fin n → Nat}
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (M : NBEntity dom → Bool) (e : NBEntity dom) (V : Finset (Fin n)) (ℓ : Nat) :
    nbHRestr p (fun e' => !M e') e V ℓ = (Nat.choose V.card ℓ : ℚ) - nbHRestr p M e V ℓ :=
  genHRestr_not (fun T => nbCondExpProd_not p hp M e T) V ℓ

private theorem nbSum_powersetCard_local {n : Nat} {dom : Fin n → Nat}
    {U V : Finset (Fin n)} {M : NBEntity dom → Bool} (hVU : V ⊆ U) (hloc : NBLocalTo V M)
    {p : (x : Fin n) → Fin (dom x) → ℚ} (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (e : NBEntity dom) (k : Nat) :
    ∑ S ∈ U.powersetCard k, nbCondExpProd p M e S =
      ∑ ℓ ∈ Finset.range (min k V.card + 1),
        (Nat.choose (U.card - V.card) (k - ℓ) : ℚ) * nbHRestr p M e V ℓ := by
  have hcard : (U \ V).card = U.card - V.card := by rw [Finset.card_sdiff, Finset.inter_eq_left.2 hVU]
  rw [← hcard]; exact genSum_powersetCard_local hVU (fun S => nbCondExpProd_local_inter hloc hp e S) k

private theorem nbHRestr_indep_and {n : Nat} {dom : Fin n → Nat} {V₁ V₂ : Finset (Fin n)}
    {M₁ M₂ : NBEntity dom → Bool} (h1 : NBLocalTo V₁ M₁) (h2 : NBLocalTo V₂ M₂)
    (hdisj : Disjoint V₁ V₂) {p : (x : Fin n) → Fin (dom x) → ℚ}
    (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (e : NBEntity dom) (ℓ : Nat) :
    nbHRestr p (fun e' => M₁ e' && M₂ e') e (V₁ ∪ V₂) ℓ =
      ∑ ℓ₁ ∈ Finset.range (min ℓ V₁.card + 1), if ℓ - ℓ₁ ≤ V₂.card then
        nbHRestr p M₁ e V₁ ℓ₁ * nbHRestr p M₂ e V₂ (ℓ - ℓ₁) else 0 := by
  have h := genHRestr_indep_and (φ₁₂ := nbCondExpProd p (fun e' => M₁ e' && M₂ e') e)
    (φ₁ := nbCondExpProd p M₁ e) (φ₂ := nbCondExpProd p M₂ e) hdisj (fun S => by
      rw [nbCondExpProd_indep_and h1 h2 hdisj hp e S,
        ← nbCondExpProd_local_inter h1 hp e S, ← nbCondExpProd_local_inter h2 hp e S]) ℓ
  simpa [nbHRestr, ← Finset.sum_filter] using h

private theorem nbHRestr_det_or {n : Nat} {dom : Fin n → Nat} {V₁ V₂ : Finset (Fin n)}
    {M₁ M₂ : NBEntity dom → Bool} (h1 : NBLocalTo V₁ M₁) (h2 : NBLocalTo V₂ M₂)
    (hdisj : ∀ e' : NBEntity dom, ¬(M₁ e' = true ∧ M₂ e' = true))
    {p : (x : Fin n) → Fin (dom x) → ℚ} (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (e : NBEntity dom) (ℓ : Nat) :
    nbHRestr p (fun e' => M₁ e' || M₂ e') e (V₁ ∪ V₂) ℓ =
      (∑ ℓ₁ ∈ Finset.range (min ℓ V₁.card + 1),
        nbHRestr p M₁ e V₁ ℓ₁ * (Nat.choose ((V₁ ∪ V₂) \ V₁).card (ℓ - ℓ₁) : ℚ)) +
      (∑ ℓ₂ ∈ Finset.range (min ℓ V₂.card + 1),
        nbHRestr p M₂ e V₂ ℓ₂ * (Nat.choose ((V₁ ∪ V₂) \ V₂).card (ℓ - ℓ₂) : ℚ)) := by
  have h := genHRestr_det_or (fun T => nbCondExpProd_disjoint_or p M₁ M₂ e T hdisj)
    (fun S => nbCondExpProd_local_inter h1 hp e S) (fun S => nbCondExpProd_local_inter h2 hp e S) ℓ
  rw [show (V₁ ∪ V₂) \ V₁ = V₂ \ V₁ by ext y; simp; tauto,
    show (V₁ ∪ V₂) \ V₂ = V₁ \ V₂ by ext y; simp; tauto]
  exact h

private theorem nbShapProd_eq_dummy_conv {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom)
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1)
    (e : NBEntity dom) (x : Fin n) :
    nbShapProd p C.eval e x =
      let V := C.vars.erase x
      ∑ k ∈ Finset.range n, shapWeight n k *
        ∑ ℓ ∈ Finset.range (min k V.card + 1), (Nat.choose ((n - 1) - V.card) (k - ℓ) : ℚ) *
          ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
            nbHRestr p (nbConditionCircuit C x v).eval e V ℓ := by
  let U := Finset.univ.erase x; let V := C.vars.erase x
  have hUcard : U.card = n - 1 := by simp [U]
  have hVU : V ⊆ U := Finset.erase_subset_erase x (Finset.subset_univ _)
  have hDcard : (U \ V).card = (n - 1) - V.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hVU, hUcard]
  have hterm : ∀ S ∈ U.powerset, nbCondExpProd p C.eval e (insert x S) - nbCondExpProd p C.eval e S =
      ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
        nbCondExpProd p (nbConditionCircuit C x v).eval e S := fun S hS => by
    have hxS : x ∉ S := fun hx => (Finset.mem_erase.1 (Finset.mem_powerset.1 hS hx)).1 rfl
    have hev_cond : ∀ v e', (nbConditionCircuit C x v).eval e' = C.eval (nbUpdate e' x v) := fun v e' =>
      nbConditionCircuit_evalAt C.nodes x v e' C.root
    have he_upd : nbUpdate e x (e x) = e := funext fun y => by
      by_cases h : y = x
      · subst h; simp [nbUpdate]
      · simp [nbUpdate, h]
    have hins : nbCondExpProd p C.eval e (insert x S) =
        nbCondExpProd p (nbConditionCircuit C x (e x)).eval e S := by
      conv_lhs => rw [← he_upd]
      rw [← nbCondExpProd_cond_eq p hp C.eval e hxS (e x)]
      congr 1; exact funext fun e' => (hev_cond (e x) e').symm
    have hsplit : nbCondExpProd p C.eval e S =
        ∑ v : Fin (dom x), p x v * nbCondExpProd p (nbConditionCircuit C x v).eval e S := by
      rw [nbCondExpProd_split_var p C.eval e hxS]
      refine Finset.sum_congr rfl fun v _ => congrArg (p x v * ·) ?_
      rw [← nbCondExpProd_cond_eq p hp C.eval e hxS v]
      congr 1; exact funext fun e' => (hev_cond v e').symm
    rw [hins, hsplit]; simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hpu : U.powerset = (Finset.range (U.card + 1)).biUnion U.powersetCard := by
    ext S; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨S.card, Nat.lt_succ_of_le (Finset.card_le_card h), h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [nbShapProd, hpu, Finset.sum_biUnion]
  · have hxlt := x.isLt
    have hU1 : U.card + 1 = n := by omega
    rw [hU1]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : ∑ S ∈ U.powersetCard k,
        shapWeight n S.card * (nbCondExpProd p C.eval e (insert x S) - nbCondExpProd p C.eval e S) =
        shapWeight n k * ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
          ∑ S ∈ U.powersetCard k, nbCondExpProd p (nbConditionCircuit C x v).eval e S := by
      calc ∑ S ∈ U.powersetCard k, shapWeight n S.card * _
          = ∑ S ∈ U.powersetCard k, shapWeight n k *
              ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
                nbCondExpProd p (nbConditionCircuit C x v).eval e S := Finset.sum_congr rfl fun S hS => by
            rw [(Finset.mem_powersetCard.1 hS).2, hterm S (Finset.mem_powerset.2 (Finset.mem_powersetCard.1 hS).1)]
        _ = shapWeight n k * ∑ S ∈ U.powersetCard k,
              ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
                nbCondExpProd p (nbConditionCircuit C x v).eval e S := by rw [← Finset.mul_sum]
        _ = shapWeight n k * ∑ v : Fin (dom x), ∑ S ∈ U.powersetCard k,
              ((if v = e x then (1 : ℚ) else 0) - p x v) *
                nbCondExpProd p (nbConditionCircuit C x v).eval e S := by rw [Finset.sum_comm]
        _ = shapWeight n k * ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
              ∑ S ∈ U.powersetCard k, nbCondExpProd p (nbConditionCircuit C x v).eval e S := by
            congr 1; exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum]
    rw [hsub]; congr 1
    have hsum_v : ∀ v : Fin (dom x),
        ∑ S ∈ U.powersetCard k, nbCondExpProd p (nbConditionCircuit C x v).eval e S =
        ∑ ℓ ∈ Finset.range (min k V.card + 1), (Nat.choose ((n - 1) - V.card) (k - ℓ) : ℚ) *
          nbHRestr p (nbConditionCircuit C x v).eval e V ℓ := fun v => by
      have hl : NBLocalTo V (nbConditionCircuit C x v).eval := by
        have hloc := nbEvalAt_local (nbConditionCircuit C x v).nodes (nbConditionCircuit C x v).root
        dsimp only [nbConditionCircuit] at hloc
        rw [nbConditionCircuit_varsAt] at hloc
        exact hloc
      rw [← hUcard]; exact nbSum_powersetCard_local hVU hl hp e k
    simp_rw [hsum_v, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun _ _ => by ring
  · intro i _ j _ hij
    exact Finset.disjoint_left.2 fun S hSi hSj =>
      hij ((Finset.mem_powersetCard.1 hSi).2.symm.trans (Finset.mem_powersetCard.1 hSj).2)

/-- Bottom-up DP gate transition for non-binary `NBCircuit` (`Theorem 5`). -/
def nbDpGateStep {n : Nat} {dom : Fin n → Nat} (p : (x : Fin n) → Fin (dom x) → ℚ)
    (e : NBEntity dom) (st : List (List ℚ × Finset (Fin n))) (nd : NBCircuitNode dom) :
    List (List ℚ × Finset (Fin n)) :=
  let entry : List ℚ × Finset (Fin n) := match nd with
    | .const b => ([if b then (1 : ℚ) else 0], ∅)
    | .eqLit v w => ([p v w, if e v = w then (1 : ℚ) else 0], {v})
    | .notGate c =>
        let g := st.getD c ([], ∅)
        ((List.range (g.2.card + 1)).map fun ℓ => (Nat.choose g.2.card ℓ : ℚ) - g.1.getD ℓ 0, g.2)
    | .andGate kids =>
        kids.foldl (fun acc c => let g := st.getD c ([], ∅); let V := acc.2 ∪ g.2
          (alg2MulVec acc.1 g.1 V.card, V)) ([1], ∅)
    | .orGate kids =>
        kids.foldl (fun acc c => let g := st.getD c ([], ∅); let V := acc.2 ∪ g.2
          (alg2OrVec acc.1 g.1 (V \ acc.2).card (V \ g.2).card V.card, V)) ([0], ∅)
  st ++ [entry]

/-- Bottom-up DP pass over all gates of a non-binary `NBCircuit`. -/
def nbDpPass {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom)
    (p : (x : Fin n) → Fin (dom x) → ℚ) (e : NBEntity dom) : List (List ℚ × Finset (Fin n)) :=
  C.nodes.foldl (nbDpGateStep p e) []

/-- Exact `O(dom(x) · (|C| + edgeSize) · n^2)` Shapley algorithm for non-binary features (`Theorem 5`). -/
def nbAlg2SHAP {n : Nat} {dom : Fin n → Nat} (C : NBCircuit dom)
    (p : (x : Fin n) → Fin (dom x) → ℚ) (e : NBEntity dom) (x : Fin n) : ℚ :=
  let V := C.vars.erase x
  let rVec : List ℚ := (List.range (V.card + 1)).map fun ℓ =>
    ∑ v : Fin (dom x), ((if v = e x then (1 : ℚ) else 0) - p x v) *
      ((nbDpPass (nbConditionCircuit C x v) p e).getD C.root ([], ∅)).1.getD ℓ 0
  ∑ k ∈ Finset.range n, shapWeight n k *
    ∑ ℓ ∈ Finset.range (min k V.card + 1), (Nat.choose ((n - 1) - V.card) (k - ℓ) : ℚ) * rVec.getD ℓ 0

/-- Operation cost model for one gate in `nbDpPass`. -/
def nbDpGateOps {n : Nat} {dom : Fin n → Nat} (nd : NBCircuitNode dom) : Nat :=
  match nd with
  | .const _ => 1
  | .eqLit _ _ => 2
  | .notGate _ => n + 1
  | .andGate cs => cs.length * ((n + 1) * (n + 1))
  | .orGate cs => cs.length * (2 * (n + 1) * (n + 1))

/-- Rational operation budget for `nbAlg2SHAP`. -/
def nbAlg2OpCount {n : Nat} (dom : Fin n → Nat) (C : NBCircuit dom) (x : Fin n) : Nat :=
  dom x * ((C.nodes.map nbDpGateOps).sum + (n + 1)) + n * n

private theorem nbDpKidsFold_spec {n : Nat} {dom : Fin n → Nat} (isAnd : Bool)
    (nodes : List (NBCircuitNode dom)) (m : Nat) (p : (x : Fin n) → Fin (dom x) → ℚ)
    (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (e : NBEntity dom)
    (st : List (List ℚ × Finset (Fin n)))
    (hmap : ∀ k < m, ∃ vec, st[k]? = some (vec, NBCircuit.varsAt nodes k) ∧
      vec.length = (NBCircuit.varsAt nodes k).card + 1 ∧ ∀ ℓ ≤ (NBCircuit.varsAt nodes k).card,
        vec.getD ℓ 0 = nbHRestr p (fun e' => NBCircuit.evalAt nodes e' k) e (NBCircuit.varsAt nodes k) ℓ)
    (ks : List Nat) (acc : List ℚ × Finset (Fin n)) (φ₀ : NBEntity dom → Bool) (V₀ : Finset (Fin n))
    (hacc2 : acc.2 = V₀) (haccLen : acc.1.length = V₀.card + 1)
    (haccVal : ∀ ℓ ≤ V₀.card, acc.1.getD ℓ 0 = nbHRestr p φ₀ e V₀ ℓ) (hloc0 : NBLocalTo V₀ φ₀)
    (hks : ∀ c ∈ ks, c < m)
    (hrel : if isAnd then (∀ c ∈ ks, Disjoint V₀ (NBCircuit.varsAt nodes c)) ∧
        ks.Pairwise (fun a b => Disjoint (NBCircuit.varsAt nodes a) (NBCircuit.varsAt nodes b))
      else (∀ c ∈ ks, ∀ e', ¬(φ₀ e' = true ∧ NBCircuit.evalAt nodes e' c = true)) ∧
        ks.Pairwise (fun a b => ∀ e', ¬(NBCircuit.evalAt nodes e' a = true ∧ NBCircuit.evalAt nodes e' b = true))) :
    let res := ks.foldl (fun a c => let g := st.getD c ([], ∅); let V := a.2 ∪ g.2
      (cond isAnd (alg2MulVec a.1 g.1 V.card)
        (alg2OrVec a.1 g.1 (V \ a.2).card (V \ g.2).card V.card), V)) acc
    res.2 = V₀ ∪ unionFinsets ks (NBCircuit.varsAt nodes) ∧ res.1.length = res.2.card + 1 ∧
    ∀ ℓ ≤ res.2.card, res.1.getD ℓ 0 = nbHRestr p (fun e' =>
      cond isAnd (φ₀ e' && ks.all (NBCircuit.evalAt nodes e'))
        (φ₀ e' || ks.any (NBCircuit.evalAt nodes e'))) e res.2 ℓ := by
  induction ks generalizing acc φ₀ V₀ with
  | nil =>
    cases isAnd <;> simpa [List.foldl_nil, unionFinsets, hacc2, haccLen] using haccVal
  | cons c cs ih =>
    obtain ⟨vc, hgc, hcl, hcv⟩ := hmap c (hks c (by simp))
    let Vc := NBCircuit.varsAt nodes c; let V' := V₀ ∪ Vc
    have hgcD : st.getD c ([], ∅) = (vc, Vc) := by simp [List.getD, hgc, Vc]
    let φ' : NBEntity dom → Bool := fun e' =>
      if isAnd then φ₀ e' && NBCircuit.evalAt nodes e' c else φ₀ e' || NBCircuit.evalAt nodes e' c
    let acc' : List ℚ × Finset (Fin n) := (cond isAnd (alg2MulVec acc.1 vc V'.card)
      (alg2OrVec acc.1 vc (V' \ V₀).card (V' \ Vc).card V'.card), V')
    have hloc' : NBLocalTo V' φ' := fun e₁ e₂ he => by
      have h0 := hloc0 e₁ e₂ fun z hz => he z (Finset.mem_union_left _ hz)
      have hc := nbEvalAt_local nodes c e₁ e₂ fun z hz => he z (Finset.mem_union_right _ hz)
      cases isAnd <;> simp [φ', h0, hc]
    have hval' : ∀ ℓ ≤ V'.card, acc'.1.getD ℓ 0 = nbHRestr p φ' e V' ℓ := fun ℓ hℓ => by
      cases isAnd with
      | true =>
        dsimp only [acc']; simp only [Bool.cond_true]
        conv_rhs => dsimp only [φ', V', Vc]; simp only [↓reduceIte]
        rw [alg2MulVec, getD_range_map _ _ hℓ]
        rw [nbHRestr_indep_and hloc0 (nbEvalAt_local nodes c) (hrel.1 c (by simp)) hp e ℓ]
        simp only [haccLen, hcl, Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ => ?_
        by_cases hcond : ℓ - ℓ₁ ≤ (NBCircuit.varsAt nodes c).card
        · simp only [hcond, ↓reduceIte]
          rw [Finset.mem_range] at hℓ₁
          rw [haccVal ℓ₁ (by omega), hcv (ℓ - ℓ₁) hcond]
        · simp only [hcond, ↓reduceIte]
      | false =>
        dsimp only [acc', φ', V', Vc]; simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        rw [alg2OrVec, getD_range_map _ _ hℓ]
        rw [nbHRestr_det_or hloc0 (nbEvalAt_local nodes c) (hrel.1 c (by simp)) hp e ℓ,
          haccLen, hcl, Nat.add_sub_cancel, Nat.add_sub_cancel]
        congr 1 <;> refine Finset.sum_congr rfl fun k hk => ?_
        · rw [Finset.mem_range] at hk; rw [haccVal k (by omega)]
        · rw [Finset.mem_range] at hk; rw [hcv k (by omega)]
    have hlen' : acc'.1.length = V'.card + 1 := by
      cases isAnd <;> simp [acc', alg2MulVec, alg2OrVec]
    have hrel' : if isAnd then (∀ d ∈ cs, Disjoint V' (NBCircuit.varsAt nodes d)) ∧
          cs.Pairwise (fun a b => Disjoint (NBCircuit.varsAt nodes a) (NBCircuit.varsAt nodes b))
        else (∀ d ∈ cs, ∀ e', ¬(φ' e' = true ∧ NBCircuit.evalAt nodes e' d = true)) ∧
          cs.Pairwise (fun a b => ∀ e',
            ¬(NBCircuit.evalAt nodes e' a = true ∧ NBCircuit.evalAt nodes e' b = true)) := by
      cases isAnd with
      | true =>
        have hpw := List.pairwise_cons.1 hrel.2
        exact ⟨fun d hd => Finset.disjoint_union_left.2 ⟨hrel.1 d (by simp [hd]), hpw.1 d hd⟩, hpw.2⟩
      | false =>
        have hpw := List.pairwise_cons.1 hrel.2
        exact ⟨fun d hd e' ⟨hL, hR⟩ => by
          dsimp only [φ'] at hL; simp only [Bool.false_eq_true, ↓reduceIte] at hL
          rcases (Bool.or_eq_true _ _).mp hL with h0 | hc
          · exact hrel.1 d (by simp [hd]) e' ⟨h0, hR⟩
          · exact hpw.1 d hd e' ⟨hc, hR⟩, hpw.2⟩
    have hstepEq : (let g := st.getD c ([], ∅); let V := acc.2 ∪ g.2
        (cond isAnd (alg2MulVec acc.1 g.1 V.card)
          (alg2OrVec acc.1 g.1 (V \ acc.2).card (V \ g.2).card V.card), V)) = acc' := by
      dsimp only [acc']; rw [hgcD, hacc2]
    have hih := ih acc' φ' V' rfl hlen' hval' hloc' (fun d hd => hks d (by simp [hd])) hrel'
    simp only [List.foldl_cons, hstepEq] at hih ⊢
    rcases hih with ⟨hV, hL, hVal⟩
    have hVeq : V₀ ∪ unionFinsets (c :: cs) (NBCircuit.varsAt nodes) =
        V' ∪ unionFinsets cs (NBCircuit.varsAt nodes) := by
      simp [unionFinsets, V', Vc, Finset.union_assoc]
    refine ⟨hV.trans hVeq.symm, hL, fun ℓ hℓ => ?_⟩
    rw [hVal ℓ hℓ]; cases isAnd <;> simp [φ', Bool.and_assoc, Bool.or_assoc]

/-- Exact bottom-up DP invariant for non-binary `NBCircuit`. -/
theorem nbDpPass_spec {n : Nat} {dom : Fin n → Nat} {C : NBCircuit dom} (h : C.IsDetDecomp)
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x, ∑ v : Fin (dom x), p x v = 1) (e : NBEntity dom) :
    (nbDpPass C p e).length = C.nodes.length ∧
    ∀ k < C.nodes.length, ∃ vec : List ℚ,
      (nbDpPass C p e)[k]? = some (vec, NBCircuit.varsAt C.nodes k) ∧
      vec.length = (NBCircuit.varsAt C.nodes k).card + 1 ∧
      ∀ ℓ ≤ (NBCircuit.varsAt C.nodes k).card,
        vec.getD ℓ 0 = nbHRestr p (fun e' => NBCircuit.evalAt C.nodes e' k) e (NBCircuit.varsAt C.nodes k) ℓ := by
  let inv := fun (m : Nat) (st : List (List ℚ × Finset (Fin n))) => st.length = m ∧
    ∀ k < m, ∃ vec : List ℚ, st[k]? = some (vec, NBCircuit.varsAt C.nodes k) ∧
      vec.length = (NBCircuit.varsAt C.nodes k).card + 1 ∧ ∀ ℓ ≤ (NBCircuit.varsAt C.nodes k).card,
        vec.getD ℓ 0 = nbHRestr p (fun e' => NBCircuit.evalAt C.nodes e' k) e (NBCircuit.varsAt C.nodes k) ℓ
  have hfold : ∀ m ≤ C.nodes.length, inv m ((C.nodes.take m).foldl (nbDpGateStep p e) []) := by
    intro m hm; induction m with
    | zero => exact ⟨rfl, fun _ hk => by omega⟩
    | succ m ih =>
      have hm0 : m < C.nodes.length := hm; obtain ⟨hlen, hmap⟩ := ih (Nat.le_of_lt hm0)
      rw [List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      set st := (C.nodes.take m).foldl (nbDpGateStep p e) []
      have hCm : C.nodes[m]? = some (C.nodes[m]'hm0) := List.getElem?_eq_getElem hm0
      have hwf : ∀ c ∈ (C.nodes[m]'hm0).children, c < m := h.1.2 m (C.nodes[m]'hm0) hCm
      have hstep : ∀ (entry : List ℚ × Finset (Fin n)), entry.2 = NBCircuit.varsAt C.nodes m →
          entry.1.length = entry.2.card + 1 →
          (∀ ℓ ≤ entry.2.card, entry.1.getD ℓ 0 =
            nbHRestr p (fun e' => NBCircuit.evalAt C.nodes e' m) e entry.2 ℓ) →
          inv (m + 1) (st ++ [entry]) := fun entry he2 hel hev => ⟨by simp [hlen], fun k hk => by
        by_cases hkm : k < m
        · obtain ⟨vc, hvc, hcl, hcv⟩ := hmap k hkm
          exact ⟨vc, by rw [List.getElem?_append_left (by omega)]; exact hvc, hcl, hcv⟩
        · obtain rfl : k = m := by omega
          exact ⟨entry.1, by rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, ← he2]; rfl,
            by rw [← he2]; exact hel, fun ℓ hℓ => by rw [← he2] at hℓ ⊢; exact hev ℓ hℓ⟩⟩
      cases hnd : C.nodes[m]'hm0 with
      | const b =>
        have hCm' : C.nodes[m]? = some (.const b) := hnd ▸ hCm
        have hv : NBCircuit.varsAt C.nodes m = ∅ := by rw [NBCircuit.varsAt, hCm']
        refine hstep _ hv.symm (by simp) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [Finset.card_empty] at hℓ; obtain rfl : ℓ = 0 := by omega
        simp [nbHRestr, GenHRestr, NBCircuit.evalAt, hCm']
        cases b <;> simp [nbCondExpProd, nbSum_prodWeightOff_cw p hp e ∅]
      | eqLit v w =>
        have hCm' : C.nodes[m]? = some (.eqLit v w) := hnd ▸ hCm
        have hv : NBCircuit.varsAt C.nodes m = {v} := by rw [NBCircuit.varsAt, hCm']
        refine hstep _ hv.symm (by simp) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [Finset.card_singleton] at hℓ
        have hevM : (fun e' => NBCircuit.evalAt C.nodes e' m) = fun e' => decide (e' v = w) :=
          funext fun e' => by rw [NBCircuit.evalAt, hCm']
        have hloc : NBLocalTo ({v} : Finset (Fin n)) (fun e' => decide (e' v = w)) :=
          fun e₁ e₂ he => by dsimp only; rw [he v (by simp)]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hℓ with rfl | rfl
        · rw [hevM, nbHRestr, GenHRestr, Finset.powersetCard_zero, Finset.sum_singleton]
          rw [nbCondExpProd_on hloc hp e ∅]
          let eqv : ((y : ↥(({v} : Finset (Fin n)) \ ∅)) → Fin (dom y.1)) ≃ Fin (dom v) :=
            { toFun := fun f => f ⟨v, by simp⟩
              invFun := fun u y => (Finset.mem_singleton.1 (Finset.mem_sdiff.1 y.2).1).symm ▸ u
              left_inv := fun _ => funext fun ⟨z, hz⟩ => by
                obtain rfl : z = v := Finset.mem_singleton.1 (Finset.mem_sdiff.1 hz).1; rfl
              right_inv := fun _ => rfl }
          rw [Fintype.sum_equiv eqv _ (fun u => p v u * if u = w then (1 : ℚ) else 0) fun f => by
              have hpv : ∏ y : ↥(({v} : Finset (Fin n)) \ ∅), p y.1 (f y) = p v (eqv f) := by
                rw [Fintype.prod_eq_single ⟨v, by simp⟩ fun y hy => ?_]
                · rfl
                · exact absurd (Subtype.ext (Finset.mem_singleton.1 (Finset.mem_sdiff.1 y.2).1)) hy
              rw [hpv]; simp [eqv]]
          simp
        · rw [hevM, nbHRestr, GenHRestr, Finset.powersetCard_one, Finset.sum_map, Finset.sum_singleton]
          dsimp only [Function.Embedding.coeFn_mk]
          rw [nbCondExpProd_on hloc hp e {v}, Finset.sdiff_self]
          have hsing : ∀ f : (y : ↥(∅ : Finset (Fin n))) → Fin (dom y.1),
              (∏ y : ↥(∅ : Finset (Fin n)), p y.1 (f y)) *
                (if decide ((if hz : v ∈ (∅ : Finset (Fin n)) then f ⟨v, hz⟩ else e v) = w) then (1 : ℚ) else 0) =
              if e v = w then 1 else 0 := fun _ => by simp
          have hcard1 : Fintype.card ((y : ↥(∅ : Finset (Fin n))) → Fin (dom y.1)) = 1 :=
            Fintype.card_eq_one_iff.2
              ⟨fun y => by cases y with | mk _ ha => simp at ha,
               fun _ => funext fun y => by cases y with | mk _ ha => simp at ha⟩
          simp_rw [hsing, Finset.sum_const, Finset.card_univ, hcard1]; simp
      | notGate c =>
        have hCm' : C.nodes[m]? = some (.notGate c) := hnd ▸ hCm
        have hcm := hwf c (by simp [hnd, NBCircuitNode.children])
        obtain ⟨vc, hgc, _, hcv⟩ := hmap c hcm
        have hst : st.getD c ([], ∅) = (vc, NBCircuit.varsAt C.nodes c) := by simp [List.getD, hgc]
        have hv : NBCircuit.varsAt C.nodes m = NBCircuit.varsAt C.nodes c := by
          rw [NBCircuit.varsAt, hCm']; simp [hcm]
        simp only [nbDpGateStep, hst]
        refine hstep _ hv.symm (by simp) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [getD_range_map _ _ hℓ, hcv ℓ hℓ]
        rw [show (fun e' => NBCircuit.evalAt C.nodes e' m) = fun e' => !NBCircuit.evalAt C.nodes e' c from
          funext fun e' => by rw [NBCircuit.evalAt, hCm']; simp [hcm]]
        exact (nbHRestr_not p hp (fun e' => NBCircuit.evalAt C.nodes e' c) e (NBCircuit.varsAt C.nodes c) ℓ).symm
      | andGate kids =>
        have hCm' : C.nodes[m]? = some (.andGate kids) := hnd ▸ hCm
        have hk : ∀ c ∈ kids, c < m := fun c hc => hwf c (by simp [hnd, NBCircuitNode.children, hc])
        have hpw : kids.Pairwise (fun a b =>
            Disjoint (NBCircuit.varsAt C.nodes a) (NBCircuit.varsAt C.nodes b)) :=
          List.pairwise_iff_getElem.2 fun p q hp' hq' hpq => by
            simpa [Fin.getElem_fin] using h.2.1 m kids hCm' ⟨p, hp'⟩ ⟨q, hq'⟩ hpq
        have hf := nbDpKidsFold_spec true C.nodes m p hp e st hmap kids ([1], ∅) (fun _ => true) ∅
          rfl rfl (fun ℓ hℓ => by
            simp only [Finset.card_empty] at hℓ; obtain rfl : ℓ = 0 := by omega
            simp [nbHRestr, GenHRestr, nbCondExpProd, nbSum_prodWeightOff_cw p hp e ∅])
          (fun _ _ _ => rfl) hk ⟨fun _ _ => Finset.disjoint_empty_left _, hpw⟩
        have hv : NBCircuit.varsAt C.nodes m = ∅ ∪ unionFinsets kids (NBCircuit.varsAt C.nodes) := by
          rw [Finset.empty_union, NBCircuit.varsAt, hCm']
          exact unionFinsets_congr fun c hc => by simp [hk c hc]
        have hev : (fun e' => NBCircuit.evalAt C.nodes e' m) =
            fun e' => true && kids.all (NBCircuit.evalAt C.nodes e') :=
          funext fun e' => by
            rw [Bool.true_and, NBCircuit.evalAt, hCm']
            exact circList_all_congr fun c hc => by simp [hk c hc]
        dsimp only at hf; simp only [Bool.cond_true] at hf; dsimp only [nbDpGateStep]
        refine hstep _ (hf.1.trans hv.symm) (by rw [hf.2.1]) fun ℓ hℓ => ?_
        rw [hf.2.2 ℓ hℓ, hev]
      | orGate kids =>
        have hCm' : C.nodes[m]? = some (.orGate kids) := hnd ▸ hCm
        have hk : ∀ c ∈ kids, c < m := fun c hc => hwf c (by simp [hnd, NBCircuitNode.children, hc])
        have hpw : kids.Pairwise (fun a b => ∀ e',
            ¬(NBCircuit.evalAt C.nodes e' a = true ∧ NBCircuit.evalAt C.nodes e' b = true)) :=
          List.pairwise_iff_getElem.2 fun p q hp' hq' hpq => by
            simpa [Fin.getElem_fin] using h.2.2 m kids hCm' ⟨p, hp'⟩ ⟨q, hq'⟩ hpq
        have hf := nbDpKidsFold_spec false C.nodes m p hp e st hmap kids ([0], ∅) (fun _ => false) ∅
          rfl rfl (fun ℓ hℓ => by
            simp only [Finset.card_empty] at hℓ; obtain rfl : ℓ = 0 := by omega
            simp [nbHRestr, GenHRestr, nbCondExpProd])
          (fun _ _ _ => rfl) hk ⟨fun _ _ _ h' => Bool.noConfusion h'.1, hpw⟩
        have hv : NBCircuit.varsAt C.nodes m = ∅ ∪ unionFinsets kids (NBCircuit.varsAt C.nodes) := by
          rw [Finset.empty_union, NBCircuit.varsAt, hCm']
          exact unionFinsets_congr fun c hc => by simp [hk c hc]
        have hev : (fun e' => NBCircuit.evalAt C.nodes e' m) =
            fun e' => false || kids.any (NBCircuit.evalAt C.nodes e') :=
          funext fun e' => by
            rw [Bool.false_or, NBCircuit.evalAt, hCm']
            exact circList_any_congr fun c hc => by simp [hk c hc]
        dsimp only at hf; simp only [Bool.cond_false] at hf; dsimp only [nbDpGateStep]
        refine hstep _ (hf.1.trans hv.symm) (by rw [hf.2.1]) fun ℓ hℓ => ?_
        rw [hf.2.2 ℓ hℓ, hev]
  have hall := hfold C.nodes.length le_rfl; rwa [List.take_length] at hall

/-- Theorem 5 (Non-Binary Features): `nbAlg2SHAP` computes exact SHAP scores over finite
non-binary product distributions (`∑_{v ∈ dom(x)} p_x(v) = 1`). -/
theorem nbAlg2SHAP_eq {n : Nat} {dom : Fin n → Nat} {C : NBCircuit dom} (h : C.IsDetDecomp)
    (p : (x : Fin n) → Fin (dom x) → ℚ) (hp : ∀ x : Fin n, ∑ v : Fin (dom x), p x v = 1)
    (e : NBEntity dom) (x : Fin n) :
    nbAlg2SHAP C p e x = nbShapProd p C.eval e x := by
  rw [nbShapProd_eq_dummy_conv C p hp e x]; dsimp only [nbAlg2SHAP]
  refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  have hℓV : ℓ ≤ (C.vars.erase x).card := by simp only [Finset.mem_range] at hℓ; omega
  rw [getD_range_map _ _ hℓV]
  congr 1; refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
  have hspec := nbDpPass_spec (nbConditionCircuit_isDetDecomp h x v) p hp e
  have hroot : C.root < (nbConditionCircuit C x v).nodes.length := by simpa [nbConditionCircuit] using h.1.1
  obtain ⟨vec, hget, _, hval⟩ := hspec.2 C.root hroot
  have hvEq : NBCircuit.varsAt (nbConditionCircuit C x v).nodes C.root = C.vars.erase x :=
    nbConditionCircuit_varsAt C.nodes x v C.root
  rw [show (nbDpPass (nbConditionCircuit C x v) p e).getD C.root ([], ∅) = (vec, C.vars.erase x) by
    simp [List.getD, hget, hvEq]]
  have hval' := hval ℓ (hvEq ▸ hℓV)
  rw [hvEq] at hval'; exact hval'

/-- Polynomial-time (`O(dom(x) · (|C| + edgeSize) · n^2)`) operation bound for `nbAlg2SHAP`. -/
theorem nbAlg2OpCount_le {n : Nat} (dom : Fin n → Nat) (C : NBCircuit dom) (x : Fin n) :
    nbAlg2OpCount dom C x ≤ 2 * dom x * (n + 1) * (n + 1) * (C.edgeSize + C.size + 1) + n * n := by
  have hgate : ∀ nd : NBCircuitNode dom,
      nbDpGateOps nd ≤ 2 * (n + 1) * (n + 1) * (nd.children.length + 1) := by
    intro nd; cases nd with
    | const _ | eqLit _ _ | notGate _ => simp [nbDpGateOps, NBCircuitNode.children]; nlinarith
    | andGate cs | orGate cs => simp [nbDpGateOps, NBCircuitNode.children]; nlinarith
  have hsum : ∀ l : List (NBCircuitNode dom),
      (l.map nbDpGateOps).sum ≤ 2 * (n + 1) * (n + 1) * ((l.map (fun nd => nd.children.length)).sum + l.length) := by
    intro l; induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hgate a; nlinarith
  have hl := hsum C.nodes
  dsimp only [nbAlg2OpCount, NBCircuit.edgeSize, NBCircuit.size] at hl ⊢; nlinarith

end PNP.ArenasBBL23SHAPNonBinaryCore

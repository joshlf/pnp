/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import PNP.DeRugy13FermionantGadget
import PNP.CaiChenLiCharNe2DetLowerBoundTheorem

/-!
# De Rugy-Altherre (2013) Graph Duplication (`Lemma 2`), Vandermonde Extraction, `Theorem 1`, and Lower-Bound Bridge

This module completes the formalization of Section 3 of Nicolas de Rugy-Altherre (*CiE 2013*,
LNCS 7921 pp. 87–96, `arXiv:1309.2156`, `doi:10.1007/978-3-642-39053-1_10`):

1. **Canonical Proxy-Chained Graph Duplication `P_l(G)` and `Lemma 2` (`Section 1`):**
   - Models pure Valiant projections via `VarOrConst R m` (`const c` or `var i`) and builds
     `dupSpec n invK inv2 t` (`l = t + 1` copies of `G`) by inductively forming the block-diagonal
     union with the all-ones graph `J_n` and chaining iff-gadgets on canonical exit proxy edges
     `dupProxy n t`.
   - Proves zero parallel edges (`dupProxy_injective`), exact vertex count
     `dupVertCount n t = n * (t + 1) + 3 * (n * n) * t`, and the exact signed fermionant identity
     (`lemma2_fermionant_eval`, `lemma2_fermionantFlatPoly`) tracking both the vertex-parity factor
     `(-1)^{n (t + 1) + 3 n^2 t}` and the exact `(inv2 * (1 - k))^{(n^2 - n) t}` exponent.
2. **Repaired Vandermonde Inversion and Cycle-Stratum Extraction (`Section 2`):**
   - Constructs `vandermondeCoeffMat K k n` with entries `((-k)^{r + 1})^{s + 1}` and proves
     nonsingularity over any field `K` where `(2 : K) ≠ 0`, `k ≠ 0`, `k ≠ 1`, and the powers
     `r ↦ (-k)^{r + 1}` are injective on `Fin n`.
   - Extracts explicit linear-combination projection formulas for every cycle-cover stratum `c_m`,
     the Hamiltonian cycle polynomial `Ham_n = c_1`, and the permanent `Perm_n = ∑ c_m`.
   - Includes negative controls refuting the misstated `diag(α, …, α^n)` factor (at `n = 2, k = 2`
     over `ℚ`) and demonstrating the necessity of the distinct-powers hypothesis over finite fields
     (`k = 2` in `ZMod 5` at `n = 5`).
3. **Valiant `c`-Reductions, `VP`-Closure, `Theorem 1` Dichotomy, and `CaiChenLi` Bridge (`Section 3`):**
   - Formalizes `LinearProjectionCReduction` and proves `VP`-closure
     (`hasAlgCircuitSize_of_linearProjectionCReduction`) by compiling variable/constant substitution
     and shifted DAG concatenation directly into well-formed `ArithDAG` circuits.
   - Proves the general field dichotomy `deRugy13_theorem1_field`, the unconditional rational
     dichotomy `deRugy13_theorem1_rat` for all `k : ℚ`, and transfers Cai–Chen–Li's quadratic
     determinantal lower bounds to `Ferm_{-1}` in characteristic `0` and every odd prime
     characteristic `p`.
-/

set_option autoImplicit false

namespace PNP.DeRugy13FermionantReduction

open scoped BigOperators Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.CaiChenLiCharNe2HessianCore
open PNP.CaiChenLiCharNe2DetLowerBoundTheorem
open PNP.DeRugy13FermionantCore
open PNP.DeRugy13FermionantGadget

attribute [local instance] fintypeMultiGadgetVert decidableEqMultiGadgetVert

/-! ## Section 1: Pure Projections, Proxy-Chained `P_l(G)`, and `Lemma 2` -/

/-- A single entry of a Valiant projection matrix: either a ring constant `c` or a single input
variable `i : Fin m`. -/
inductive VarOrConst (R : Type*) (m : ℕ) where
  | const : R → VarOrConst R m
  | var : Fin m → VarOrConst R m
  deriving DecidableEq

/-- Evaluate a `VarOrConst R m` entry in a target semiring `S` via `φ : R → S` and `x : Fin m → S`. -/
def evalVarOrConst {R S : Type*} {m : ℕ} (φ : R → S) (x : Fin m → S) : VarOrConst R m → S
  | .const c => φ c
  | .var i => x i

/-- Interpret `VarOrConst R m` as a formal multivariate polynomial in `MvPolynomial (Fin m) R`. -/
noncomputable def VarOrConst.toMvPoly {R : Type*} [CommSemiring R] {m : ℕ}
    (v : VarOrConst R m) : MvPolynomial (Fin m) R :=
  evalVarOrConst MvPolynomial.C MvPolynomial.X v

/-- Duplicate-free enumeration of all `n^2` directed pairs `(i, j) : Fin n × Fin n`. -/
def allFinPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => (i, j)

/-- Exact length of `allFinPairs n`: `n * n`. -/
theorem length_allFinPairs (n : ℕ) : (allFinPairs n).length = n * n := by
  unfold allFinPairs
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate,
    smul_eq_mul]

/-- Every directed edge `e : Fin n × Fin n` occurs in `allFinPairs n`. -/
theorem mem_allFinPairs {n : ℕ} (e : Fin n × Fin n) : e ∈ allFinPairs n := by
  rcases e with ⟨i, j⟩
  simp [allFinPairs]

/-- `allFinPairs n` has no duplicate pairs. -/
theorem nodup_allFinPairs (n : ℕ) : (allFinPairs n).Nodup := by
  unfold allFinPairs
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
  change List.Disjoint _ _
  rw [List.disjoint_left]
  intro e h1 h2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1
  obtain ⟨_, _, hEq⟩ := List.mem_map.mp h2
  exact hne (Prod.mk.inj hEq).1.symm

/-- Product over `allFinPairs n` equals the `Fintype` product over `Fin n × Fin n`. -/
theorem prod_map_allFinPairs {R : Type*} [CommMonoid R] {n : ℕ} (f : Fin n × Fin n → R) :
    ((allFinPairs n).map f).prod = ∏ e : Fin n × Fin n, f e := by
  rw [← List.prod_toFinset f (nodup_allFinPairs n)]
  congr 1
  ext e
  simp [mem_allFinPairs]

/-- Lift `iffGadgetMatrix` to symbolic `VarOrConst R m` projection matrices. -/
def iffGadgetSpec {α R : Type*} [DecidableEq α] [CommRing R] {m : ℕ}
    (S : Matrix α α (VarOrConst R m)) (u v u' v' : α) (invK inv2 : R) :
    Matrix (α ⊕ Fin 3) (α ⊕ Fin 3) (VarOrConst R m) :=
  Matrix.of fun x y =>
    match x, y with
    | .inl a, .inl b => if (a, b) = (u, v) ∨ (a, b) = (u', v') then .const 0 else S a b
    | .inl a, .inr q =>
        match q with
        | 0 => if a = u then S u v else .const 0
        | 1 => .const 0
        | 2 => if a = u' then S u' v' else .const 0
    | .inr q, .inl b =>
        match q with
        | 0 => .const 0
        | 1 => if b = v then .const 1 else .const 0
        | 2 => if b = v' then .const 1 else .const 0
    | .inr p, .inr q => .const (iffGadgetInnerMat invK inv2 p q)

private theorem map_iffGadgetInnerMat {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (invK inv2 : R) (p q : Fin 3) :
    φ (iffGadgetInnerMat invK inv2 p q) = iffGadgetInnerMat (φ invK) (φ inv2) p q := by
  fin_cases p <;> fin_cases q <;> simp [iffGadgetInnerMat]

/-- Evaluating `iffGadgetSpec` along `(φ, x)` yields `iffGadgetMatrix` on the evaluated matrix. -/
theorem map_evalVarOrConst_iffGadgetSpec {α R S : Type*} [DecidableEq α]
    [CommRing R] [CommRing S] {m : ℕ}
    (M : Matrix α α (VarOrConst R m)) (u v u' v' : α) (invK inv2 : R)
    (φ : R →+* S) (x : Fin m → S) :
    (iffGadgetSpec M u v u' v' invK inv2).map (evalVarOrConst φ x) =
      iffGadgetMatrix (M.map (evalVarOrConst φ x)) u v u' v' (φ invK) (φ inv2) := by
  ext a b
  cases a with
  | inl a =>
      cases b with
      | inl b =>
          by_cases h : (a, b) = (u, v) ∨ (a, b) = (u', v')
          · simp only [Matrix.map_apply, iffGadgetSpec, iffGadgetMatrix, Matrix.of_apply, h,
              ↓reduceIte, evalVarOrConst, map_zero]
          · simp only [Matrix.map_apply, iffGadgetSpec, iffGadgetMatrix, Matrix.of_apply, h,
              ↓reduceIte, evalVarOrConst]
      | inr q =>
          fin_cases q
          · by_cases ha : a = u <;> simp [iffGadgetSpec, iffGadgetMatrix, evalVarOrConst, ha]
          · simp [iffGadgetSpec, iffGadgetMatrix, evalVarOrConst]
          · by_cases ha : a = u' <;> simp [iffGadgetSpec, iffGadgetMatrix, evalVarOrConst, ha]
  | inr p =>
      cases b with
      | inl b =>
          fin_cases p
          · simp [iffGadgetSpec, iffGadgetMatrix, evalVarOrConst]
          · by_cases hb : b = v <;> simp [iffGadgetSpec, iffGadgetMatrix, evalVarOrConst, hb]
          · by_cases hb : b = v' <;> simp [iffGadgetSpec, iffGadgetMatrix, evalVarOrConst, hb]
      | inr q =>
          simp only [Matrix.map_apply, iffGadgetSpec, iffGadgetMatrix, Matrix.of_apply,
            evalVarOrConst]
          exact map_iffGadgetInnerMat φ invK inv2 p q

/-- Sequentially insert iff-gadgets pairing `oldE e` with `newE e` for every `e ∈ L` at the
symbolic projection level. -/
def chainSpec {β R : Type*} [DecidableEq β] [CommRing R] {n m : ℕ}
    (B : Matrix β β (VarOrConst R m))
    (oldE newE : Fin n × Fin n → β × β) (invK inv2 : R) :
    (L : List (Fin n × Fin n)) →
      Matrix (MultiGadgetVert β L.length) (MultiGadgetVert β L.length) (VarOrConst R m)
  | [] => B
  | e :: rest =>
      let inlR : β → MultiGadgetVert β rest.length := multiGadgetInl (m := rest.length)
      iffGadgetSpec (chainSpec B oldE newE invK inv2 rest)
        (inlR (oldE e).1) (inlR (oldE e).2) (inlR (newE e).1) (inlR (newE e).2) invK inv2

/-- Canonical updated exit-proxy map after chaining iff-gadgets along `L`: each processed edge `e`
is tracked at its dedicated gadget exit `(p₁^{(e)}, inl (newE e).2)`, guaranteeing zero parallel
edges in subsequent layers. -/
def chainProxy {β : Type*} {n : ℕ} (newE : Fin n × Fin n → β × β) :
    (L : List (Fin n × Fin n)) →
      Fin n × Fin n → MultiGadgetVert β L.length × MultiGadgetVert β L.length
  | [], e => newE e
  | e₀ :: rest, e =>
      if e = e₀ then
        (Sum.inr 2, Sum.inl (multiGadgetInl (m := rest.length) (newE e₀).2))
      else
        (Sum.inl (chainProxy newE rest e).1, Sum.inl (chainProxy newE rest e).2)

private theorem chainProxy_of_notMem {β : Type*} {n : ℕ} (newE : Fin n × Fin n → β × β) :
    ∀ (L : List (Fin n × Fin n)) {e : Fin n × Fin n}, e ∉ L →
      chainProxy newE L e =
        (multiGadgetInl (m := L.length) (newE e).1, multiGadgetInl (m := L.length) (newE e).2)
  | [], _, _ => rfl
  | e₀ :: rest, e, hnot => by
      have hne : e ≠ e₀ := fun h => hnot (h ▸ List.mem_cons_self)
      have hnr : e ∉ rest := fun h => hnot (List.mem_cons_of_mem e₀ h)
      have ih := chainProxy_of_notMem newE rest hnr
      simp only [chainProxy, hne, ↓reduceIte, ih, multiGadgetInl, List.length_cons]

private theorem chainProxy_fst_ne_inl_of_mem {β : Type*} {n : ℕ} (newE : Fin n × Fin n → β × β) :
    ∀ (L : List (Fin n × Fin n)) {e : Fin n × Fin n}, e ∈ L →
      ∀ b : β, (chainProxy newE L e).1 ≠ multiGadgetInl (m := L.length) b
  | [], _, h, _ => nomatch h
  | e₀ :: rest, e, hmem, b => by
      by_cases h : e = e₀
      · subst h
        simp only [chainProxy, ↓reduceIte, multiGadgetInl, List.length_cons]
        exact Sum.inr_ne_inl
      · have hr : e ∈ rest := (List.mem_cons.mp hmem).resolve_left h
        simp only [chainProxy, h, ↓reduceIte, multiGadgetInl, List.length_cons]
        intro hEq
        exact chainProxy_fst_ne_inl_of_mem newE rest hr b (Sum.inl.inj hEq)

/-- Distinct processed edges in `L` receive distinct proxy edges under `chainProxy` (zero parallel
edges). -/
theorem chainProxy_inj_on_mem {β : Type*} {n : ℕ} (newE : Fin n × Fin n → β × β) :
    ∀ (L : List (Fin n × Fin n)) {e₁ e₂ : Fin n × Fin n},
      e₁ ∈ L → e₂ ∈ L → chainProxy newE L e₁ = chainProxy newE L e₂ → e₁ = e₂
  | [], _, _, h, _, _ => nomatch h
  | e₀ :: rest, e₁, e₂, h1, h2, hEq => by
      by_cases he1 : e₁ = e₀
      · by_cases he2 : e₂ = e₀
        · exact he1.trans he2.symm
        · simp only [chainProxy, he1, he2, ↓reduceIte] at hEq
          exact absurd (congrArg Prod.fst hEq) Sum.inr_ne_inl
      · by_cases he2 : e₂ = e₀
        · simp only [chainProxy, he1, he2, ↓reduceIte] at hEq
          exact absurd (congrArg Prod.fst hEq) Sum.inl_ne_inr
        · simp only [chainProxy, he1, he2, ↓reduceIte] at hEq
          have h1' : e₁ ∈ rest := (List.mem_cons.mp h1).resolve_left he1
          have h2' : e₂ ∈ rest := (List.mem_cons.mp h2).resolve_left he2
          exact chainProxy_inj_on_mem newE rest h1' h2'
            (Prod.ext (Sum.inl.inj (congrArg Prod.fst hEq)) (Sum.inl.inj (congrArg Prod.snd hEq)))

/-- Compositional proxy-tracking collapse of `chainSpec` along any duplicate-free list `L` of
edge indices. -/
theorem weightedRawFermionant_chainSpec {β R S : Type*} [Fintype β] [DecidableEq β]
    [CommRing R] [CommRing S] {n m : ℕ}
    (B : Matrix β β (VarOrConst R m))
    (oldE newE : Fin n × Fin n → β × β)
    (hOldInj : Function.Injective oldE) (hNewInj : Function.Injective newE)
    (hDisj : ∀ e₁ e₂ : Fin n × Fin n, oldE e₁ ≠ newE e₂)
    (invK inv2 : R) (φ : R →+* S) (x : Fin m → S) (kS : S) (hk : kS * φ invK = 1) :
    ∀ (L : List (Fin n × Fin n)), L.Nodup →
      ∀ (Φ : (Fin n × Fin n → Bool) → (Fin n × Fin n → Bool) → S),
        (∀ o₁ o₂ n₁ n₂, (∀ e ∉ L, o₁ e = o₂ e) → n₁ = n₂ → Φ o₁ n₁ = Φ o₂ n₂) →
        weightedRawFermionant kS ((chainSpec B oldE newE invK inv2 L).map (evalVarOrConst φ x))
          (fun π' =>
            Φ (fun e => decide (π' (multiGadgetInl (m := L.length) (oldE e).1) =
                multiGadgetInl (m := L.length) (oldE e).2))
              (fun e => decide (π' (chainProxy newE L e).1 = (chainProxy newE L e).2))) =
        weightedRawFermionant kS (B.map (evalVarOrConst φ x))
          (fun σ =>
            (L.map fun e => iffMatchFactor kS (φ inv2)
              (decide (σ (oldE e).1 = (oldE e).2)) (decide (σ (newE e).1 = (newE e).2))).prod *
            Φ (fun e => decide (σ (oldE e).1 = (oldE e).2))
              (fun e => decide (σ (newE e).1 = (newE e).2)))
  | [], _, Φ, _ => by
      unfold weightedRawFermionant
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [List.map_nil, List.prod_nil, one_mul, chainSpec, chainProxy, multiGadgetInl]
      rfl
  | e₀ :: rest, hnd, Φ, hΦ => by
      rw [List.nodup_cons] at hnd
      obtain ⟨he₀_not, hnd_rest⟩ := hnd
      let inlR : β → MultiGadgetVert β rest.length := multiGadgetInl (m := rest.length)
      let u := inlR (oldE e₀).1
      let v := inlR (oldE e₀).2
      let u' := inlR (newE e₀).1
      let v' := inlR (newE e₀).2
      have hne_uv : (u, v) ≠ (u', v') := fun h =>
        hDisj e₀ e₀ (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst h))
          (multiGadgetInl_injective (congrArg Prod.snd h)))
      let M_r := (chainSpec B oldE newE invK inv2 rest).map (evalVarOrConst φ x)
      have hMat_eq : (chainSpec B oldE newE invK inv2 (e₀ :: rest)).map (evalVarOrConst φ x) =
          iffGadgetMatrix M_r u v u' v' (φ invK) (φ inv2) := by
        exact map_evalVarOrConst_iffGadgetSpec _ u v u' v' invK inv2 φ x
      let Ψ : (MultiGadgetVert β rest.length × MultiGadgetVert β rest.length → Bool) → S :=
        fun g => Φ (fun e => g (inlR (oldE e).1, inlR (oldE e).2)) (fun e => g (chainProxy newE rest e))
      have hΨ_ind : ∀ (π' : Equiv.Perm (MultiGadgetVert β rest.length ⊕ Fin 3)),
          Φ (fun e => decide (π' (multiGadgetInl (m := rest.length + 1) (oldE e).1) =
              multiGadgetInl (m := rest.length + 1) (oldE e).2))
            (fun e => decide (π' (chainProxy newE (e₀ :: rest) e).1 =
              (chainProxy newE (e₀ :: rest) e).2)) =
          Ψ (gadgetProxyInd u' v' π') := by
        intro π'
        refine hΦ _ _ _ _ ?_ ?_
        · intro e he_not
          have hne_pair : (inlR (oldE e).1, inlR (oldE e).2) ≠ (u', v') := fun h =>
            hDisj e e₀ (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst h))
              (multiGadgetInl_injective (congrArg Prod.snd h)))
          simp only [gadgetProxyInd, hne_pair, ↓reduceIte, multiGadgetInl, inlR]
          exact decide_eq_decide.mpr Iff.rfl
        · funext e
          by_cases he : e = e₀
          · subst he
            have hcp : chainProxy newE rest e = (u', v') :=
              chainProxy_of_notMem newE rest he₀_not
            simp only [chainProxy, ↓reduceIte, hcp, gadgetProxyInd]
            exact decide_eq_decide.mpr Iff.rfl
          · have hcp_ne : chainProxy newE rest e ≠ (u', v') := by
              by_cases hmem : e ∈ rest
              · intro hEq
                exact chainProxy_fst_ne_inl_of_mem newE rest hmem (newE e₀).1 (congrArg Prod.fst hEq)
              · rw [chainProxy_of_notMem newE rest hmem]
                intro hEq
                exact he (hNewInj (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst hEq))
                  (multiGadgetInl_injective (congrArg Prod.snd hEq))))
            simp only [chainProxy, he, ↓reduceIte, gadgetProxyInd, hcp_ne]
      have hΨ_ign : ∀ g₁ g₂, (∀ p, p ≠ (u, v) → g₁ p = g₂ p) → Ψ g₁ = Ψ g₂ := by
        intro g₁ g₂ hg
        refine hΦ _ _ _ _ ?_ ?_
        · intro e he_not
          have he_ne : e ≠ e₀ := fun h => he_not (h ▸ List.mem_cons_self)
          apply hg
          intro hEq
          exact he_ne (hOldInj (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst hEq))
            (multiGadgetInl_injective (congrArg Prod.snd hEq))))
        · funext e
          apply hg
          by_cases hmem : e ∈ rest
          · intro hEq
            exact chainProxy_fst_ne_inl_of_mem newE rest hmem (oldE e₀).1 (congrArg Prod.fst hEq)
          · rw [chainProxy_of_notMem newE rest hmem]
            intro hEq
            exact hDisj e₀ e (Prod.ext (multiGadgetInl_injective (congrArg Prod.fst hEq)).symm
              (multiGadgetInl_injective (congrArg Prod.snd hEq)).symm)
      have hstep1 : weightedRawFermionant kS
          ((chainSpec B oldE newE invK inv2 (e₀ :: rest)).map (evalVarOrConst φ x))
          (fun π' =>
            Φ (fun e => decide (π' (multiGadgetInl (m := rest.length + 1) (oldE e).1) =
                multiGadgetInl (m := rest.length + 1) (oldE e).2))
              (fun e => decide (π' (chainProxy newE (e₀ :: rest) e).1 =
                (chainProxy newE (e₀ :: rest) e).2))) =
          weightedRawFermionant kS (iffGadgetMatrix M_r u v u' v' (φ invK) (φ inv2))
            (fun π' => Ψ (gadgetProxyInd u' v' π')) := by
        rw [hMat_eq]
        unfold weightedRawFermionant
        refine Finset.sum_congr rfl fun π' _ => ?_
        congr 2
        exact hΨ_ind π'
      rw [hstep1, weightedRawFermionant_iffGadget_proxy M_r u v u' v' hne_uv kS (φ invK) (φ inv2)
        hk Ψ hΨ_ign]
      let Φ' : (Fin n × Fin n → Bool) → (Fin n × Fin n → Bool) → S := fun o g =>
        iffMatchFactor kS (φ inv2) (o e₀) (g e₀) * Φ o g
      have hΦ'_ign : ∀ o₁ o₂ n₁ n₂, (∀ e ∉ rest, o₁ e = o₂ e) → n₁ = n₂ →
          Φ' o₁ n₁ = Φ' o₂ n₂ := by
        intro o₁ o₂ n₁ n₂ ho hn
        subst hn
        dsimp only [Φ']
        rw [ho e₀ he₀_not]
        congr 1
        exact hΦ o₁ o₂ n₁ n₁ (fun e he => ho e (fun hr => he (List.mem_cons_of_mem e₀ hr))) rfl
      have hih := weightedRawFermionant_chainSpec B oldE newE hOldInj hNewInj hDisj invK inv2 φ x
        kS hk rest hnd_rest Φ' hΦ'_ign
      have hmatch : weightedRawFermionant kS M_r
          (fun π => iffMatchFactor kS (φ inv2) (decide (π u = v)) (decide (π u' = v')) *
            Ψ (fun p => decide (π p.1 = p.2))) =
          weightedRawFermionant kS M_r
            (fun π => Φ' (fun e => decide (π (inlR (oldE e).1) = inlR (oldE e).2))
              (fun e => decide (π (chainProxy newE rest e).1 = (chainProxy newE rest e).2))) := by
        unfold weightedRawFermionant
        refine Finset.sum_congr rfl fun π _ => ?_
        have hcp0 : chainProxy newE rest e₀ = (u', v') :=
          chainProxy_of_notMem newE rest he₀_not
        simp only [Φ', Ψ, hcp0, u, v, u', v']
      rw [hmatch, hih]
      unfold weightedRawFermionant
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [Φ', List.map_cons, List.prod_cons]
      ring

/-- Vertex type of the canonical proxy-chained `(t + 1)`-copy duplication graph `P_{t + 1}(G)`. -/
abbrev DupVert (n : ℕ) : ℕ → Type
  | 0 => Fin n
  | t + 1 => MultiGadgetVert (DupVert n t ⊕ Fin n) (allFinPairs n).length

/-- `Fintype` instance for `DupVert n t`. -/
@[instance_reducible]
def fintypeDupVert (n : ℕ) : (t : ℕ) → Fintype (DupVert n t)
  | 0 => inferInstance
  | t + 1 =>
      @fintypeMultiGadgetVert (DupVert n t ⊕ Fin n)
        (@instFintypeSum _ _ (fintypeDupVert n t) inferInstance) (allFinPairs n).length

attribute [local instance] fintypeDupVert

/-- `DecidableEq` instance for `DupVert n t`. -/
@[instance_reducible]
def decidableEqDupVert (n : ℕ) : (t : ℕ) → DecidableEq (DupVert n t)
  | 0 => inferInstance
  | t + 1 =>
      @decidableEqMultiGadgetVert (DupVert n t ⊕ Fin n)
        (@instDecidableEqSum _ _ (decidableEqDupVert n t) inferInstance) (allFinPairs n).length

attribute [local instance] decidableEqDupVert

/-- Exact vertex count of `P_{t + 1}(G)`: `n * (t + 1) + 3 * (n * n) * t`. -/
def dupVertCount (n t : ℕ) : ℕ :=
  n * (t + 1) + 3 * (n * n) * t

/-- Cardinality of `DupVert n t` equals `dupVertCount n t`. -/
theorem card_dupVert (n : ℕ) : ∀ t : ℕ, Fintype.card (DupVert n t) = dupVertCount n t
  | 0 => by simp [dupVertCount]
  | t + 1 => by
      change Fintype.card (MultiGadgetVert (DupVert n t ⊕ Fin n) (allFinPairs n).length) =
        dupVertCount n (t + 1)
      rw [card_multiGadgetVert, Fintype.card_sum, Fintype.card_fin, card_dupVert n t,
        length_allFinPairs]
      unfold dupVertCount
      ring

/-- Canonical bijection `DupVert n t ≃ Fin (dupVertCount n t)`. -/
noncomputable def dupVertEquiv (n t : ℕ) : DupVert n t ≃ Fin (dupVertCount n t) :=
  Fintype.equivFinOfCardEq (card_dupVert n t)

/-- Canonical exit-proxy map `dupProxy n t : Fin n × Fin n → DupVert n t × DupVert n t` for
`P_{t + 1}(G)`. -/
def dupProxy (n : ℕ) : (t : ℕ) → Fin n × Fin n → DupVert n t × DupVert n t
  | 0 => id
  | _ + 1 => chainProxy (fun e => (.inr e.1, .inr e.2)) (allFinPairs n)

/-- `dupProxy n t` is injective for every `n, t` (guaranteeing zero parallel edges at every layer). -/
theorem dupProxy_injective (n : ℕ) : ∀ t : ℕ, Function.Injective (dupProxy n t)
  | 0 => Function.injective_id
  | _ + 1 => fun e₁ e₂ h =>
      chainProxy_inj_on_mem _ (allFinPairs n) (mem_allFinPairs e₁) (mem_allFinPairs e₂) h

/-- Symbolic pure-projection adjacency matrix of `P_{t + 1}(G)` on `DupVert n t`. -/
def dupSpec (n : ℕ) {R : Type*} [CommRing R] (invK inv2 : R) :
    (t : ℕ) → Matrix (DupVert n t) (DupVert n t) (VarOrConst R (n * n))
  | 0 => Matrix.of fun i j => .var (flatMatIdx i j)
  | t + 1 =>
      let B : Matrix (DupVert n t ⊕ Fin n) (DupVert n t ⊕ Fin n) (VarOrConst R (n * n)) :=
        Matrix.fromBlocks (dupSpec n invK inv2 t)
          (Matrix.of fun _ _ => .const 0)
          (Matrix.of fun _ _ => .const 0)
          (Matrix.of fun _ _ => .const 1)
      chainSpec B
        (fun e => (.inl (dupProxy n t e).1, .inl (dupProxy n t e).2))
        (fun e => (.inr e.1, .inr e.2))
        invK inv2 (allFinPairs n)

/-- Reindexed symbolic pure-projection matrix of `P_{t + 1}(G)` on `Fin (dupVertCount n t)`. -/
noncomputable def dupFinSpec (n : ℕ) {R : Type*} [CommRing R] (invK inv2 : R) (t : ℕ) :
    Matrix (Fin (dupVertCount n t)) (Fin (dupVertCount n t)) (VarOrConst R (n * n)) :=
  (dupSpec n invK inv2 t).submatrix (dupVertEquiv n t).symm (dupVertEquiv n t).symm

private theorem prod_iffMatchFactor_allFinPairs {S : Type*} [CommRing S] {n : ℕ}
    (kS inv2S : S) (π σ : Equiv.Perm (Fin n)) :
    ((allFinPairs n).map fun e =>
      iffMatchFactor kS inv2S (decide (π e.1 = e.2)) (decide (σ e.1 = e.2))).prod =
      if π = σ then (inv2S * (1 - kS)) ^ (n * n - n) else 0 := by
  rw [prod_map_allFinPairs]
  by_cases hEq : π = σ
  · subst hEq
    simp only [↓reduceIte]
    have hterm : ∀ e : Fin n × Fin n,
        iffMatchFactor kS inv2S (decide (π e.1 = e.2)) (decide (π e.1 = e.2)) =
          if π e.1 = e.2 then 1 else inv2S * (1 - kS) := by
      intro e
      by_cases h : π e.1 = e.2
      · simp [iffMatchFactor, h]
      · simp only [iffMatchFactor, h, decide_false, Bool.false_eq_true, and_self, ↓reduceIte]
    simp_rw [hterm]
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 1
    have hcompl : (Finset.univ.filter fun e : Fin n × Fin n => ¬ π e.1 = e.2).card +
        (Finset.univ.filter fun e : Fin n × Fin n => π e.1 = e.2).card = n * n := by
      rw [add_comm, Finset.card_filter_add_card_filter_not]
      simp
    have hgraph : (Finset.univ.filter fun e : Fin n × Fin n => π e.1 = e.2).card = n := by
      have hEqSet : (Finset.univ.filter fun e : Fin n × Fin n => π e.1 = e.2) =
          Finset.univ.image (fun i : Fin n => (i, π i)) := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun h => ⟨i, rfl, h⟩, fun ⟨i', hi, hj⟩ => hi ▸ hj⟩
      rw [hEqSet, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1),
        Finset.card_fin]
    omega
  · simp only [hEq, ↓reduceIte]
    have hex : ∃ i : Fin n, π i ≠ σ i := by
      by_contra hall
      push Not at hall
      exact hEq (Equiv.ext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ (i, π i)) ?_
    have hne : ¬ σ i = π i := Ne.symm hi
    simp only [iffMatchFactor, decide_true, hne, decide_false, Bool.false_eq_true,
      Bool.true_eq_false, and_false, false_and, ↓reduceIte]

/-- Inductive weighted raw fermionant identity for `dupSpec n invK inv2 t` (core of `Lemma 2`). -/
theorem weightedRawFermionant_dupSpec {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (invK inv2 : R) (φ : R →+* S) (x : Fin (n * n) → S) (kS : S) (hk : kS * φ invK = 1) :
    ∀ (t : ℕ) (Φ : (Fin n × Fin n → Bool) → S),
      weightedRawFermionant kS ((dupSpec n invK inv2 t).map (evalVarOrConst φ x))
        (fun σ => Φ (fun e => decide (σ (dupProxy n t e).1 = (dupProxy n t e).2))) =
      (φ inv2 * (1 - kS)) ^ ((n * n - n) * t) *
        ∑ π : Equiv.Perm (Fin n),
          Φ (fun e => decide (π e.1 = e.2)) *
            (-kS) ^ ((t + 1) * numCycles π) * ∏ i : Fin n, x (flatMatIdx i (π i))
  | 0, Φ => by
      simp only [dupSpec, dupProxy, id_eq, mul_zero, pow_zero, one_mul, zero_add]
      unfold weightedRawFermionant
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [Matrix.map_apply, Matrix.of_apply, evalVarOrConst]
      rfl
  | t + 1, Φ => by
      let oldE : Fin n × Fin n → (DupVert n t ⊕ Fin n) × (DupVert n t ⊕ Fin n) :=
        fun e => (.inl (dupProxy n t e).1, .inl (dupProxy n t e).2)
      let newE : Fin n × Fin n → (DupVert n t ⊕ Fin n) × (DupVert n t ⊕ Fin n) :=
        fun e => (.inr e.1, .inr e.2)
      have hOldInj : Function.Injective oldE := fun e₁ e₂ h =>
        dupProxy_injective n t
          (Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h)))
      have hNewInj : Function.Injective newE := fun e₁ e₂ h =>
        Prod.ext (Sum.inr.inj (congrArg Prod.fst h)) (Sum.inr.inj (congrArg Prod.snd h))
      have hDisj : ∀ e₁ e₂, oldE e₁ ≠ newE e₂ := fun _ _ h =>
        Sum.inl_ne_inr (congrArg Prod.fst h)
      let B : Matrix (DupVert n t ⊕ Fin n) (DupVert n t ⊕ Fin n) (VarOrConst R (n * n)) :=
        Matrix.fromBlocks (dupSpec n invK inv2 t)
          (Matrix.of fun _ _ => .const 0)
          (Matrix.of fun _ _ => .const 0)
          (Matrix.of fun _ _ => .const 1)
      have hchain := weightedRawFermionant_chainSpec B oldE newE hOldInj hNewInj hDisj invK inv2
        φ x kS hk (allFinPairs n) (nodup_allFinPairs n) (fun _ g => Φ g) (fun _ _ _ _ _ hn => by
          rw [hn])
      change weightedRawFermionant kS
          ((chainSpec B oldE newE invK inv2 (allFinPairs n)).map (evalVarOrConst φ x))
          (fun π' => Φ (fun e => decide (π' (chainProxy newE (allFinPairs n) e).1 =
            (chainProxy newE (allFinPairs n) e).2))) = _
      rw [hchain]
      have hB_eval : B.map (evalVarOrConst φ x) =
          Matrix.fromBlocks ((dupSpec n invK inv2 t).map (evalVarOrConst φ x)) 0 0
            (Matrix.of fun (_ _ : Fin n) => (1 : S)) := by
        ext a b
        cases a <;> cases b <;> simp [B, evalVarOrConst]
      rw [hB_eval, weightedRawFermionant_fromBlocks_zero, Finset.sum_comm]
      have hinner : ∀ σ₂ : Equiv.Perm (Fin n),
          ∑ σ₁ : Equiv.Perm (DupVert n t),
            (((allFinPairs n).map fun e => iffMatchFactor kS (φ inv2)
                (decide ((Equiv.Perm.sumCongr σ₁ σ₂) (oldE e).1 = (oldE e).2))
                (decide ((Equiv.Perm.sumCongr σ₁ σ₂) (newE e).1 = (newE e).2))).prod *
              Φ (fun e => decide ((Equiv.Perm.sumCongr σ₁ σ₂) (newE e).1 = (newE e).2))) *
              (-kS) ^ (numCycles σ₁ + numCycles σ₂) *
              ((∏ i : DupVert n t, ((dupSpec n invK inv2 t).map (evalVarOrConst φ x)) i (σ₁ i)) *
                ∏ j : Fin n, (Matrix.of fun (_ _ : Fin n) => (1 : S)) j (σ₂ j)) =
            (-kS) ^ (numCycles σ₂) *
              weightedRawFermionant kS ((dupSpec n invK inv2 t).map (evalVarOrConst φ x))
                (fun σ₁ =>
                  ((allFinPairs n).map fun e => iffMatchFactor kS (φ inv2)
                      (decide (σ₁ (dupProxy n t e).1 = (dupProxy n t e).2))
                      (decide (σ₂ e.1 = e.2))).prod *
                    Φ (fun e => decide (σ₂ e.1 = e.2))) := by
        intro σ₂
        unfold weightedRawFermionant
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ₁ _ => ?_
        have h1 : ∀ e : Fin n × Fin n,
            decide ((Equiv.Perm.sumCongr σ₁ σ₂) (oldE e).1 = (oldE e).2) =
              decide (σ₁ (dupProxy n t e).1 = (dupProxy n t e).2) := by
          intro e; simp [oldE]
        have h2 : ∀ e : Fin n × Fin n,
            decide ((Equiv.Perm.sumCongr σ₁ σ₂) (newE e).1 = (newE e).2) =
              decide (σ₂ e.1 = e.2) := by
          intro e; simp [newE]
        simp_rw [h1, h2]
        simp only [Matrix.of_apply, Finset.prod_const_one, mul_one, pow_add]
        ring
      simp_rw [hinner]
      have hih_all : ∀ σ₂ : Equiv.Perm (Fin n),
          weightedRawFermionant kS ((dupSpec n invK inv2 t).map (evalVarOrConst φ x))
            (fun σ₁ =>
              ((allFinPairs n).map fun e => iffMatchFactor kS (φ inv2)
                  (decide (σ₁ (dupProxy n t e).1 = (dupProxy n t e).2))
                  (decide (σ₂ e.1 = e.2))).prod *
                Φ (fun e => decide (σ₂ e.1 = e.2))) =
          (φ inv2 * (1 - kS)) ^ ((n * n - n) * t) *
            ∑ π : Equiv.Perm (Fin n),
              (((allFinPairs n).map fun e => iffMatchFactor kS (φ inv2)
                  (decide (π e.1 = e.2)) (decide (σ₂ e.1 = e.2))).prod *
                Φ (fun e => decide (σ₂ e.1 = e.2))) *
                (-kS) ^ ((t + 1) * numCycles π) * ∏ i : Fin n, x (flatMatIdx i (π i)) := by
        intro σ₂
        exact weightedRawFermionant_dupSpec invK inv2 φ x kS hk t
          (fun g => ((allFinPairs n).map fun e =>
            iffMatchFactor kS (φ inv2) (g e) (decide (σ₂ e.1 = e.2))).prod *
            Φ (fun e => decide (σ₂ e.1 = e.2)))
      simp_rw [hih_all, prod_iffMatchFactor_allFinPairs]
      have hcollapse : ∀ σ₂ : Equiv.Perm (Fin n),
          (-kS) ^ (numCycles σ₂) *
            ((φ inv2 * (1 - kS)) ^ ((n * n - n) * t) *
              ∑ π : Equiv.Perm (Fin n),
                ((if π = σ₂ then (φ inv2 * (1 - kS)) ^ (n * n - n) else 0) *
                  Φ (fun e => decide (σ₂ e.1 = e.2))) *
                  (-kS) ^ ((t + 1) * numCycles π) * ∏ i : Fin n, x (flatMatIdx i (π i))) =
          (φ inv2 * (1 - kS)) ^ ((n * n - n) * (t + 1)) *
            (Φ (fun e => decide (σ₂ e.1 = e.2)) *
              (-kS) ^ ((t + 1 + 1) * numCycles σ₂) * ∏ i : Fin n, x (flatMatIdx i (σ₂ i))) := by
        intro σ₂
        rw [Finset.sum_eq_single σ₂]
        · simp only [↓reduceIte]
          have he1 : (n * n - n) * (t + 1) = (n * n - n) * t + (n * n - n) := by ring
          have he2 : (t + 1 + 1) * numCycles σ₂ = (t + 1) * numCycles σ₂ + numCycles σ₂ := by ring
          rw [he1, he2, pow_add, pow_add]
          ring
        · intro π _ hne
          simp [hne]
        · intro hm; exact absurd (Finset.mem_univ σ₂) hm
      simp_rw [hcollapse, ← Finset.mul_sum]

/-- **Lemma 2 (Signed Fermionant of `P_{t + 1}(G)` over Arbitrary Commutative Rings):**
For every `n, t : ℕ`, every homomorphism `φ : R →+* S` with `kS * φ invK = 1`, and every input
vector `x : Fin (n * n) → S`, the signed fermionant of the reindexed projection matrix
`dupFinSpec n invK inv2 t` equals
`(-1)^{n (t + 1) + 3 n^2 t} * (φ inv2 * (1 - kS))^{(n^2 - n) t} * ∑_π (-kS)^{(t + 1) numCycles π} ∏ x_{i, π(i)}`. -/
theorem lemma2_fermionant_eval {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (invK inv2 : R) (φ : R →+* S) (x : Fin (n * n) → S) (kS : S) (hk : kS * φ invK = 1) (t : ℕ) :
    fermionant kS ((dupFinSpec n invK inv2 t).map (evalVarOrConst φ x)) =
      (-1 : S) ^ (dupVertCount n t) * (φ inv2 * (1 - kS)) ^ ((n * n - n) * t) *
        ∑ π : Equiv.Perm (Fin n),
          (-kS) ^ ((t + 1) * numCycles π) * ∏ i : Fin n, x (flatMatIdx i (π i)) := by
  have hsub : (dupFinSpec n invK inv2 t).map (evalVarOrConst φ x) =
      ((dupSpec n invK inv2 t).map (evalVarOrConst φ x)).submatrix
        (dupVertEquiv n t).symm (dupVertEquiv n t).symm := rfl
  rw [hsub, fermionant_reindex (dupVertEquiv n t) kS]
  unfold fermionant
  rw [card_dupVert n t]
  have hraw := weightedRawFermionant_dupSpec invK inv2 φ x kS hk t (fun _ => (1 : S))
  simp only [weightedRawFermionant_one, one_mul] at hraw
  rw [hraw, mul_assoc]

/-- Exact scalar prefactor of `Lemma 2` for `l = t + 1` copies:
`(-1)^{dupVertCount n t} * (inv2 * (1 - k))^{(n^2 - n) * t}`. -/
def dupScaleFactor {R : Type*} [CommRing R] (k inv2 : R) (n t : ℕ) : R :=
  (-1 : R) ^ (dupVertCount n t) * (inv2 * (1 - k)) ^ ((n * n - n) * t)

/-- **Formal Polynomial `Lemma 2` Identity:**
Evaluating `fermionantFlatPoly R k (dupVertCount n t)` along the pure Valiant projection
`flatMat (dupFinSpec n invK inv2 t)` yields the exact linear combination of cycle-cover strata
`c_1, …, c_n` scaled by `dupScaleFactor k inv2 n t` and weights `((-k)^{t + 1})^m`. -/
theorem lemma2_fermionantFlatPoly (R : Type) [CommRing R] (k invK inv2 : R) (hk : k * invK = 1)
    {n : ℕ} (hn : 1 ≤ n) (t : ℕ) :
    MvPolynomial.aeval (fun idx => (flatMat (dupFinSpec n invK inv2 t) idx).toMvPoly)
      (fermionantFlatPoly R k (dupVertCount n t)) =
      MvPolynomial.C (dupScaleFactor k inv2 n t) *
        ∑ m : Fin n,
          MvPolynomial.C (((-k) ^ (t + 1)) ^ (m.val + 1)) * cycleCoverFlatPoly R n (m.val + 1) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let proj : Fin (dupVertCount n t * dupVertCount n t) → MvPolynomial (Fin (n * n)) R :=
    fun idx => (flatMat (dupFinSpec n invK inv2 t) idx).toMvPoly
  have haeval : MvPolynomial.aeval proj (fermionantFlatPoly R k (dupVertCount n t)) =
      fermionant (MvPolynomial.C k)
        ((dupFinSpec n invK inv2 t).map (evalVarOrConst MvPolynomial.C MvPolynomial.X)) := by
    unfold fermionantFlatPoly
    let ev : MvPolynomial (Fin (dupVertCount n t * dupVertCount n t)) R →+*
        MvPolynomial (Fin (n * n)) R :=
      (MvPolynomial.aeval (R := R) proj).toRingHom
    change ev (fermionant (MvPolynomial.C k) (genericFlatMatrix R (dupVertCount n t))) = _
    rw [map_fermionant ev]
    have hevC : ev (MvPolynomial.C k) = MvPolynomial.C k := by
      simp [ev]
    rw [hevC]
    congr 1
    ext i j
    simp [ev, genericFlatMatrix, proj, VarOrConst.toMvPoly]
  rw [haeval]
  have hkC : (MvPolynomial.C k : MvPolynomial (Fin (n * n)) R) * MvPolynomial.C invK = 1 := by
    rw [← map_mul, hk, map_one]
  rw [lemma2_fermionant_eval invK inv2 MvPolynomial.C MvPolynomial.X (MvPolynomial.C k) hkC t]
  have hscale : (-1 : MvPolynomial (Fin (n * n)) R) ^ (dupVertCount n t) *
      (MvPolynomial.C inv2 * (1 - MvPolynomial.C k)) ^ ((n * n - n) * t) =
      MvPolynomial.C (dupScaleFactor k inv2 n t) := by
    simp [dupScaleFactor, map_mul, map_pow, map_sub, map_one, map_neg]
  rw [hscale]
  congr 1
  let f : Equiv.Perm (Fin n) → Fin n := fun π =>
    ⟨numCycles π - 1, by
      have hpos := numCycles_pos π
      have hle := numCycles_le_card π
      simp only [Fintype.card_fin] at hle
      omega⟩
  have hfiber : ∀ m : Fin n,
      Finset.univ.filter (fun π : Equiv.Perm (Fin n) => f π = m) =
        Finset.univ.filter (fun π : Equiv.Perm (Fin n) => numCycles π = m.val + 1) := by
    intro m
    ext π
    have hpos := numCycles_pos π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Fin.ext_iff]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hfiber m, cycleCoverFlatPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π hπ => ?_
  have hc : numCycles π = m.val + 1 := (Finset.mem_filter.mp hπ).2
  rw [hc, pow_mul, ← map_neg, ← map_pow, ← map_pow]

/-! ## Section 2: Repaired Vandermonde Inversion, Extraction of `c_m`/`Ham_n`/`Perm_n`, and Controls -/

/-- The `n × n` Vandermonde-scaled coefficient matrix with `(r, s)` entry `((-k)^{r + 1})^{s + 1}`. -/
def vandermondeCoeffMat (K : Type*) [CommRing K] (k : K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun r s => ((-k) ^ (r.val + 1)) ^ (s.val + 1)

/-- Factorization `vandermondeCoeffMat K k n = diagonal w * vandermonde w` where
`w r = (-k)^{r + 1}`. -/
theorem vandermondeCoeffMat_eq_diagonal_mul_vandermonde (K : Type*) [CommRing K] (k : K) (n : ℕ) :
    vandermondeCoeffMat K k n =
      Matrix.diagonal (fun r : Fin n => (-k) ^ (r.val + 1)) *
        Matrix.vandermonde (fun r : Fin n => (-k) ^ (r.val + 1)) := by
  ext r s
  simp only [vandermondeCoeffMat, Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply,
    pow_succ']

/-- Nonsingularity of `vandermondeCoeffMat K k n` over any field `K` whenever `k ≠ 0` and the
powers `r ↦ (-k)^{r + 1}` are pairwise distinct on `Fin n`. -/
theorem det_vandermondeCoeffMat_ne_zero {K : Type*} [Field K] {k : K} {n : ℕ}
    (hk0 : k ≠ 0) (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) :
    (vandermondeCoeffMat K k n).det ≠ 0 := by
  rw [vandermondeCoeffMat_eq_diagonal_mul_vandermonde, Matrix.det_mul, Matrix.det_diagonal]
  refine mul_ne_zero ?_ ?_
  · rw [Finset.prod_ne_zero_iff]
    intro r _
    exact pow_ne_zero _ (neg_ne_zero.mpr hk0)
  · rw [Matrix.det_vandermonde]
    rw [Finset.prod_ne_zero_iff]
    intro i _
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    have hlt : i < j := Finset.mem_Ioi.mp hj
    exact sub_ne_zero.mpr (fun h => ne_of_gt hlt (hpow h))

/-- Non-vanishing of `dupScaleFactor k (2 : K)⁻¹ n t` whenever `(2 : K) ≠ 0` and `k ≠ 1`. -/
theorem dupScaleFactor_ne_zero {K : Type*} [Field K] {k : K}
    (h2 : (2 : K) ≠ 0) (hk1 : k ≠ 1) (n t : ℕ) :
    dupScaleFactor k (2 : K)⁻¹ n t ≠ 0 := by
  unfold dupScaleFactor
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) ?_
  refine pow_ne_zero _ (mul_ne_zero (inv_ne_zero h2) (sub_ne_zero.mpr hk1.symm))

/-- Explicit scalar extraction coefficients recovering `cycleCoverFlatPoly K n (m + 1)` from the
`n` projection evaluations of `fermionantFlatPoly K k (dupVertCount n r)`. -/
noncomputable def stratumExtractCoeff {K : Type*} [Field K] (k : K) (n : ℕ) (m r : Fin n) : K :=
  (vandermondeCoeffMat K k n)⁻¹ m r * (dupScaleFactor k (2 : K)⁻¹ n r.val)⁻¹

/-- **Exact Cycle-Cover Stratum Extraction Theorem:**
Over every field `K` with `(2 : K) ≠ 0`, `k ≠ 0`, `k ≠ 1`, and distinct powers
`r ↦ (-k)^{r + 1}` on `Fin n`, every cycle-cover stratum `c_{m + 1}` is an explicit `K`-linear
combination of `n` pure-projection evaluations of `fermionantFlatPoly K k`. -/
theorem cycleCoverFlatPoly_eq_linear_comb_fermionant (K : Type) [Field K] {k : K} {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) (m : Fin n) :
    cycleCoverFlatPoly K n (m.val + 1) =
      ∑ r : Fin n,
        MvPolynomial.C (stratumExtractCoeff k n m r) *
          MvPolynomial.aeval
            (fun idx => (flatMat (dupFinSpec n k⁻¹ (2 : K)⁻¹ r.val) idx).toMvPoly)
            (fermionantFlatPoly K k (dupVertCount n r.val)) := by
  have hk_inv : k * k⁻¹ = 1 := mul_inv_cancel₀ hk0
  have hunit : IsUnit (vandermondeCoeffMat K k n).det :=
    isUnit_iff_ne_zero.mpr (det_vandermondeCoeffMat_ne_zero hk0 hpow)
  have hinv_mul : (vandermondeCoeffMat K k n)⁻¹ * vandermondeCoeffMat K k n = 1 :=
    Matrix.nonsing_inv_mul _ hunit
  have hrow : ∀ r : Fin n,
      MvPolynomial.C (stratumExtractCoeff k n m r) *
        MvPolynomial.aeval
          (fun idx => (flatMat (dupFinSpec n k⁻¹ (2 : K)⁻¹ r.val) idx).toMvPoly)
          (fermionantFlatPoly K k (dupVertCount n r.val)) =
      ∑ s : Fin n,
        MvPolynomial.C ((vandermondeCoeffMat K k n)⁻¹ m r * vandermondeCoeffMat K k n r s) *
          cycleCoverFlatPoly K n (s.val + 1) := by
    intro r
    rw [lemma2_fermionantFlatPoly K k k⁻¹ (2 : K)⁻¹ hk_inv hn r.val, ← mul_assoc, ← map_mul]
    have hcancel : stratumExtractCoeff k n m r * dupScaleFactor k (2 : K)⁻¹ n r.val =
        (vandermondeCoeffMat K k n)⁻¹ m r := by
      unfold stratumExtractCoeff
      rw [mul_assoc, inv_mul_cancel₀ (dupScaleFactor_ne_zero h2 hk1 n r.val), mul_one]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, ← map_mul]
    rfl
  simp_rw [hrow]
  rw [Finset.sum_comm]
  have hcol : ∀ s : Fin n,
      (∑ r : Fin n,
        MvPolynomial.C ((vandermondeCoeffMat K k n)⁻¹ m r * vandermondeCoeffMat K k n r s) *
          cycleCoverFlatPoly K n (s.val + 1)) =
      MvPolynomial.C ((1 : Matrix (Fin n) (Fin n) K) m s) * cycleCoverFlatPoly K n (s.val + 1) := by
    intro s
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    have hms := congrFun (congrFun hinv_mul m) s
    simpa [Matrix.mul_apply] using hms
  simp_rw [hcol]
  symm
  rw [Finset.sum_eq_single m]
  · simp
  · intro s _ hne
    simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ m) hm

/-- **Exact Hamiltonian Cycle Extraction (`Ham_n = c_1`):**
Specializes `cycleCoverFlatPoly_eq_linear_comb_fermionant` to `m = 0` (`m.val + 1 = 1`). -/
theorem hamFlatPoly_eq_linear_comb_fermionant (K : Type) [Field K] {k : K} {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) :
    hamFlatPoly K n =
      ∑ r : Fin n,
        MvPolynomial.C (stratumExtractCoeff k n ⟨0, hn⟩ r) *
          MvPolynomial.aeval
            (fun idx => (flatMat (dupFinSpec n k⁻¹ (2 : K)⁻¹ r.val) idx).toMvPoly)
            (fermionantFlatPoly K k (dupVertCount n r.val)) :=
  cycleCoverFlatPoly_eq_linear_comb_fermionant K hn h2 hk0 hk1 hpow ⟨0, hn⟩

/-- **Exact Permanent Extraction (`Perm_n = ∑_{m=1}^n c_m`):**
Sums `stratumExtractCoeff` over all `m : Fin n` to recover `permFlatPoly K n` as a single
`n`-call `K`-linear combination of `fermionantFlatPoly K k` projections. -/
theorem permFlatPoly_eq_linear_comb_fermionant (K : Type) [Field K] {k : K} {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) :
    permFlatPoly K n =
      ∑ r : Fin n,
        MvPolynomial.C (∑ m : Fin n, stratumExtractCoeff k n m r) *
          MvPolynomial.aeval
            (fun idx => (flatMat (dupFinSpec n k⁻¹ (2 : K)⁻¹ r.val) idx).toMvPoly)
            (fermionantFlatPoly K k (dupVertCount n r.val)) := by
  rw [permFlatPoly_eq_sum_cycleCoverFlatPoly K hn]
  simp_rw [cycleCoverFlatPoly_eq_linear_comb_fermionant K hn h2 hk0 hk1 hpow]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_mul, ← map_sum]

/-- **Negative Control (`diag(α, …, α^n)` Exponent Refutation):**
At `n = 2, k = 2` over `ℚ`, `α := ((1 - k)/2)^{n^2 - n} = 1/4 ≠ 1`. The true `Lemma 2` scale
factor at `l = 1` (`t = 0`) has `α^0 = 1` (and at `l = 2`, `α^1 = 1/4`), strictly refuting the
printed `diag(α, α^2)` entries `α^1 = 1/4` and `α^2 = 1/16`. -/
theorem diag_alpha_pow_l_refutation :
    let k : ℚ := 2
    let inv2 : ℚ := (2 : ℚ)⁻¹
    let α : ℚ := (inv2 * (1 - k)) ^ (2 * 2 - 2)
    α = (1 : ℚ) / 4 ∧
      dupScaleFactor k inv2 2 0 = 1 ∧
      dupScaleFactor k inv2 2 0 ≠ α ^ 1 ∧
      dupScaleFactor k inv2 2 1 = 1 / 4 ∧
      dupScaleFactor k inv2 2 1 ≠ α ^ 2 := by
  dsimp only [dupScaleFactor, dupVertCount]
  norm_num

/-- **Negative Control (Necessity of Distinct-Powers Guard over Finite Fields):**
Over `ZMod 5` (`char = 5 ≠ 2`), `k = 2` satisfies `k ≠ 0, 1, -1`, yet `(-k)^1 = (-k)^5` by
Fermat's little theorem, so `vandermondeCoeffMat (ZMod 5) 2 5` has duplicate rows `0` and `4` and
zero determinant. -/
theorem gf5_distinct_powers_counterexample :
    (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ≠ 1 ∧ (2 : ZMod 5) ≠ -1 ∧
      (-(2 : ZMod 5)) ^ 1 = (-(2 : ZMod 5)) ^ 5 ∧
      (vandermondeCoeffMat (ZMod 5) 2 5).det = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  apply Matrix.det_zero_of_row_eq (i := (0 : Fin 5)) (j := (4 : Fin 5)) (by decide)
  ext s
  fin_cases s <;> decide

/-! ## Section 3: Valiant `c`-Reductions, `VP`-Closure, `Theorem 1`, and `CaiChenLi` Bridge -/

/-- A Valiant linear-combination projection `c`-reduction from `f ∈ MvPolynomial (Fin m) K` to a
matrix-polynomial family `g : (N : ℕ) → MvPolynomial (Fin (N * N)) K` using `numCalls` oracle
queries of dimension at most `maxOracleDim`. -/
structure LinearProjectionCReduction (K : Type) [CommRing K] {m : ℕ}
    (f : MvPolynomial (Fin m) K) (g : (N : ℕ) → MvPolynomial (Fin (N * N)) K)
    (numCalls maxOracleDim : ℕ) where
  oracleDim : Fin numCalls → ℕ
  oracleDim_le : ∀ r : Fin numCalls, oracleDim r ≤ maxOracleDim
  coeff : Fin numCalls → K
  proj : (r : Fin numCalls) → Fin (oracleDim r * oracleDim r) → VarOrConst K m
  poly_eq :
    f = ∑ r : Fin numCalls,
      MvPolynomial.C (coeff r) *
        MvPolynomial.aeval (fun idx => (proj r idx).toMvPoly) (g (oracleDim r))

/-- Substitute each variable `i : Fin n` of an `ArithGate F n` by a `VarOrConst F m` projection. -/
def substGate {F : Type} {n m : ℕ} (p : Fin n → VarOrConst F m) : ArithGate F n → ArithGate F m
  | .const c => .const c
  | .var i => match p i with | .const c => .const c | .var j => .var j
  | .add u v => .add u v
  | .mul u v => .mul u v

/-- Substitute variables of `C : ArithDAG F n` along a projection `p : Fin n → VarOrConst F m`. -/
def substDAG {F : Type} {n m : ℕ} (p : Fin n → VarOrConst F m) (C : ArithDAG F n) :
    ArithDAG F m :=
  ⟨C.gates.map (substGate p), C.output⟩

/-- Shift all wire references of an `ArithGate F m` upward by `off : ℕ`. -/
def shiftGate {F : Type} {m : ℕ} (off : ℕ) : ArithGate F m → ArithGate F m
  | .const c => .const c
  | .var i => .var i
  | .add u v => .add (u + off) (v + off)
  | .mul u v => .mul (u + off) (v + off)

private theorem getD_append_left' {α : Type} (xs ys : List α) (d : α) {u : ℕ} (hu : u < xs.length) :
    (xs ++ ys).getD u d = xs.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hu]

private theorem getD_append_right' {α : Type} (xs ys : List α) (d : α) (u : ℕ) :
    (xs ++ ys).getD (u + xs.length) d = ys.getD u d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_left xs.length u), Nat.add_sub_cancel]

private theorem getD_snoc_self' {α : Type} (xs : List α) (v d : α) :
    (xs ++ [v]).getD xs.length d = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

private theorem gatesValidFrom_append' {F : Type} {m : ℕ} :
    ∀ (gs₁ gs₂ : List (ArithGate F m)) (idx : ℕ),
      ArithDAG.gatesValidFrom idx (gs₁ ++ gs₂) =
        (ArithDAG.gatesValidFrom idx gs₁ && ArithDAG.gatesValidFrom (idx + gs₁.length) gs₂)
  | [], gs₂, idx => by simp [ArithDAG.gatesValidFrom]
  | g :: gs₁, gs₂, idx => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom,
        gatesValidFrom_append' gs₁ gs₂ (idx + 1), List.length_cons, Bool.and_assoc]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem substDAG_spec {F : Type} [CommSemiring F] {n m : ℕ}
    (p : Fin n → VarOrConst F m) (C : ArithDAG F n) :
    (C.WellFormed → (substDAG p C).WellFormed) ∧
    (substDAG p C).size = C.size ∧
    (substDAG p C).degree ≤ C.degree ∧
    (substDAG p C).toMvPoly = MvPolynomial.aeval (fun i => (p i).toMvPoly) C.toMvPoly := by
  have hvalid : ∀ (gs : List (ArithGate F n)) (idx : ℕ),
      ArithDAG.gatesValidFrom idx (gs.map (substGate p)) = ArithDAG.gatesValidFrom idx gs := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro idx
        have hg : (substGate p g).valid idx = g.valid idx := by
          cases g with
          | const _ => rfl
          | var i => cases hpi : p i <;> simp [substGate, hpi, ArithGate.valid]
          | add _ _ => rfl
          | mul _ _ => rfl
        simp [ArithDAG.gatesValidFrom, hg, ih]
  have hdeg : ∀ (gs : List (ArithGate F n)) (u : ℕ),
      (ArithDAG.degWires (gs.map (substGate p))).getD u 0 ≤ (ArithDAG.degWires gs).getD u 0 := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => intro u; simp [ArithDAG.degWires]
    | append_singleton gs g ih =>
        have hs1 : ArithDAG.degWires ((gs ++ [g]).map (substGate p)) =
            ArithDAG.degWires (gs.map (substGate p)) ++
              [(substGate p g).degStep (ArithDAG.degWires (gs.map (substGate p)))] := by
          simp [ArithDAG.degWires]
        have hs2 : ArithDAG.degWires (gs ++ [g]) =
            ArithDAG.degWires gs ++ [g.degStep (ArithDAG.degWires gs)] := by
          simp [ArithDAG.degWires]
        intro u
        by_cases hu : u < gs.length
        · rw [hs1, hs2,
            getD_append_left' _ _ 0 (by simpa using hu),
            getD_append_left' _ _ 0 (by simpa using hu)]
          exact ih u
        · by_cases heq : u = gs.length
          · subst heq
            rw [hs1, hs2]
            have hl1 : (ArithDAG.degWires (gs.map (substGate p))).length = gs.length := by
              simp
            have hl2 : (ArithDAG.degWires gs).length = gs.length := by simp
            rw [← hl1, getD_snoc_self', hl1, ← hl2, getD_snoc_self']
            cases g with
            | const _ => simp [substGate, ArithGate.degStep]
            | var i => cases hpi : p i <;> simp [substGate, hpi, ArithGate.degStep]
            | add a b => exact max_le_max (ih a) (ih b)
            | mul a b => exact Nat.add_le_add (ih a) (ih b)
          · have hgt : gs.length + 1 ≤ u := by omega
            have hn1 : (ArithDAG.degWires ((gs ++ [g]).map (substGate p)))[u]? = none :=
              List.getElem?_eq_none (by simp; omega)
            have hn2 : (ArithDAG.degWires (gs ++ [g]))[u]? = none :=
              List.getElem?_eq_none (by simp; omega)
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hn1, hn2]
  have hev : ∀ (gs : List (ArithGate F n)),
      ArithDAG.evalWires (R := MvPolynomial (Fin m) F) MvPolynomial.C MvPolynomial.X
          (gs.map (substGate p)) =
        ArithDAG.evalWires (R := MvPolynomial (Fin m) F) MvPolynomial.C
          (fun i => (p i).toMvPoly) gs := by
    intro gs
    induction gs using List.reverseRecOn with
    | nil => rfl
    | append_singleton gs g ih =>
        have hs1 : ArithDAG.evalWires (R := MvPolynomial (Fin m) F) MvPolynomial.C MvPolynomial.X
            ((gs ++ [g]).map (substGate p)) =
            ArithDAG.evalWires MvPolynomial.C MvPolynomial.X (gs.map (substGate p)) ++
              [(substGate p g).evalStep MvPolynomial.C MvPolynomial.X
                (ArithDAG.evalWires MvPolynomial.C MvPolynomial.X (gs.map (substGate p)))] := by
          simp [ArithDAG.evalWires]
        have hs2 : ArithDAG.evalWires (R := MvPolynomial (Fin m) F) MvPolynomial.C
            (fun i => (p i).toMvPoly) (gs ++ [g]) =
            ArithDAG.evalWires MvPolynomial.C (fun i => (p i).toMvPoly) gs ++
              [g.evalStep MvPolynomial.C (fun i => (p i).toMvPoly)
                (ArithDAG.evalWires MvPolynomial.C (fun i => (p i).toMvPoly) gs)] := by
          simp [ArithDAG.evalWires]
        rw [hs1, hs2, ih]
        congr 2
        cases g with
        | const _ => rfl
        | var i => cases hpi : p i <;> simp [substGate, hpi, ArithGate.evalStep, VarOrConst.toMvPoly,
            evalVarOrConst]
        | add _ _ => rfl
        | mul _ _ => rfl
  refine ⟨?_, by simp [substDAG, ArithDAG.size], hdeg C.gates C.output, ?_⟩
  · rintro ⟨hv, ho⟩
    exact ⟨by simpa [substDAG, hvalid] using hv, by simpa [substDAG] using ho⟩
  · let ev : MvPolynomial (Fin n) F →+* MvPolynomial (Fin m) F :=
      (MvPolynomial.aeval (R := F) (fun i => (p i).toMvPoly)).toRingHom
    have hmap := ArithDAG.map_evalRing C ev MvPolynomial.C MvPolynomial.X
    have hC : ev.comp MvPolynomial.C = MvPolynomial.C := by
      ext c; simp [ev]
    have hX : (ev ∘ (MvPolynomial.X : Fin n → MvPolynomial (Fin n) F)) = fun i => (p i).toMvPoly := by
      funext i; simp [ev]
    have hto : MvPolynomial.aeval (fun i => (p i).toMvPoly) C.toMvPoly =
        C.evalRing MvPolynomial.C (fun i => (p i).toMvPoly) := by
      change ev C.toMvPoly = _
      rw [ArithDAG.toMvPoly, hmap, hC, hX]
    rw [hto]
    simp [substDAG, ArithDAG.toMvPoly, ArithDAG.evalRing, hev]

private theorem gatesValidFrom_shift {F : Type} {m : ℕ} (off : ℕ) :
    ∀ (gs : List (ArithGate F m)) (idx : ℕ),
      ArithDAG.gatesValidFrom (idx + off) (gs.map (shiftGate off)) =
        ArithDAG.gatesValidFrom idx gs
  | [], _ => rfl
  | g :: gs, idx => by
      have hg : (shiftGate off g).valid (idx + off) = g.valid idx := by
        cases g <;> simp [shiftGate, ArithGate.valid]
      have hidx : idx + off + 1 = (idx + 1) + off := by omega
      simp only [List.map_cons, ArithDAG.gatesValidFrom, hg, hidx, gatesValidFrom_shift off gs]

private theorem evalWires_append_shift {F R : Type} [CommSemiring R] {m : ℕ}
    (φ : F → R) (x : Fin m → R) (base gs : List (ArithGate F m)) :
    ArithDAG.evalWires φ x (base ++ gs.map (shiftGate base.length)) =
      ArithDAG.evalWires φ x base ++ ArithDAG.evalWires φ x gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [ArithDAG.evalWires]
  | append_singleton gs g ih =>
      have h1 : base ++ (gs ++ [g]).map (shiftGate base.length) =
          (base ++ gs.map (shiftGate base.length)) ++ [shiftGate base.length g] := by
        simp [List.append_assoc]
      rw [h1]
      have hs1 : ArithDAG.evalWires φ x
          ((base ++ gs.map (shiftGate base.length)) ++ [shiftGate base.length g]) =
          ArithDAG.evalWires φ x (base ++ gs.map (shiftGate base.length)) ++
            [(shiftGate base.length g).evalStep φ x
              (ArithDAG.evalWires φ x (base ++ gs.map (shiftGate base.length)))] := by
        simp [ArithDAG.evalWires]
      have hs2 : ArithDAG.evalWires φ x (gs ++ [g]) =
          ArithDAG.evalWires φ x gs ++ [g.evalStep φ x (ArithDAG.evalWires φ x gs)] := by
        simp [ArithDAG.evalWires]
      rw [hs1, hs2, ih, List.append_assoc]
      congr 2
      have hlen : (ArithDAG.evalWires φ x base).length = base.length := ArithDAG.evalWires_length ..
      cases g with
      | const _ => rfl
      | var _ => rfl
      | add u v =>
          simp only [shiftGate, ArithGate.evalStep]
          rw [← hlen, getD_append_right', getD_append_right']
      | mul u v =>
          simp only [shiftGate, ArithGate.evalStep]
          rw [← hlen, getD_append_right', getD_append_right']

private theorem degWires_append_shift {F : Type} {m : ℕ}
    (base gs : List (ArithGate F m)) :
    ArithDAG.degWires (base ++ gs.map (shiftGate base.length)) =
      ArithDAG.degWires base ++ ArithDAG.degWires gs := by
  induction gs using List.reverseRecOn with
  | nil => simp [ArithDAG.degWires]
  | append_singleton gs g ih =>
      have h1 : base ++ (gs ++ [g]).map (shiftGate base.length) =
          (base ++ gs.map (shiftGate base.length)) ++ [shiftGate base.length g] := by
        simp [List.append_assoc]
      rw [h1]
      have hs1 : ArithDAG.degWires
          ((base ++ gs.map (shiftGate base.length)) ++ [shiftGate base.length g]) =
          ArithDAG.degWires (base ++ gs.map (shiftGate base.length)) ++
            [(shiftGate base.length g).degStep
              (ArithDAG.degWires (base ++ gs.map (shiftGate base.length)))] := by
        simp [ArithDAG.degWires]
      have hs2 : ArithDAG.degWires (gs ++ [g]) =
          ArithDAG.degWires gs ++ [g.degStep (ArithDAG.degWires gs)] := by
        simp [ArithDAG.degWires]
      rw [hs1, hs2, ih, List.append_assoc]
      congr 2
      have hlen : (ArithDAG.degWires base).length = base.length := ArithDAG.degWires_length ..
      cases g with
      | const _ => rfl
      | var _ => rfl
      | add u v =>
          simp only [shiftGate, ArithGate.degStep]
          rw [← hlen, getD_append_right', getD_append_right']
      | mul u v =>
          simp only [shiftGate, ArithGate.degStep]
          rw [← hlen, getD_append_right', getD_append_right']

/-- Combine two well-formed `ArithDAG`s into `acc + C_scalar * D` with exact size and degree bounds. -/
private theorem combine_scaled_dag {F : Type} [CommSemiring F] {m : ℕ}
    (A B : ArithDAG F m) (c : F) (hA : A.WellFormed) (hB : B.WellFormed) :
    ∃ C : ArithDAG F m,
      C.WellFormed ∧
      C.size = A.size + B.size + 3 ∧
      C.degree = max A.degree B.degree ∧
      C.toMvPoly = A.toMvPoly + MvPolynomial.C c * B.toMvPoly := by
  let off := A.gates.length
  let gs1 := A.gates ++ B.gates.map (shiftGate off)
  let bOut := B.output + off
  let cWire := gs1.length
  let gs2 := gs1 ++ [.const c]
  let mulWire := gs2.length
  let gs3 := gs2 ++ [.mul cWire bOut]
  let addWire := gs3.length
  let gs4 := gs3 ++ [.add A.output mulWire]
  let C : ArithDAG F m := ⟨gs4, addWire⟩
  have hlen1 : gs1.length = A.gates.length + B.gates.length := by simp [gs1]
  have hlen2 : gs2.length = A.gates.length + B.gates.length + 1 := by simp [gs2, hlen1]
  have hlen3 : gs3.length = A.gates.length + B.gates.length + 2 := by simp [gs3, hlen2]
  have hlen4 : gs4.length = A.gates.length + B.gates.length + 3 := by simp [gs4, hlen3]
  have hb_lt1 : bOut < gs1.length := by
    have := hB.2; dsimp only [bOut, off]; omega
  have hA_lt3 : A.output < gs3.length := by
    have := hA.2; omega
  have hwf1 : ArithDAG.gatesValidFrom 0 gs1 = true := by
    dsimp only [gs1]
    rw [gatesValidFrom_append', hA.1, Bool.true_and]
    simpa [off] using (gatesValidFrom_shift off B.gates 0).trans hB.1
  have hwf2 : ArithDAG.gatesValidFrom 0 gs2 = true := by
    dsimp only [gs2]
    rw [gatesValidFrom_append', hwf1, Bool.true_and]
    simp [ArithDAG.gatesValidFrom, ArithGate.valid]
  have hwf3 : ArithDAG.gatesValidFrom 0 gs3 = true := by
    dsimp only [gs3]
    rw [gatesValidFrom_append', hwf2, Bool.true_and]
    simp only [ArithDAG.gatesValidFrom, ArithGate.valid, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, cWire, gs2, List.length_append, List.length_singleton]
    omega
  have hwf4 : ArithDAG.gatesValidFrom 0 gs4 = true := by
    dsimp only [gs4]
    rw [gatesValidFrom_append', hwf3, Bool.true_and]
    simp only [ArithDAG.gatesValidFrom, ArithGate.valid, Bool.and_true, Bool.and_eq_true,
      decide_eq_true_eq, mulWire, gs3, List.length_append, List.length_singleton]
    omega
  have hdeg1 : ArithDAG.degWires gs1 = ArithDAG.degWires A.gates ++ ArithDAG.degWires B.gates :=
    degWires_append_shift A.gates B.gates
  have hdeg2 : ArithDAG.degWires gs2 = ArithDAG.degWires gs1 ++ [0] := by
    simp [gs2, ArithDAG.degWires, ArithGate.degStep]
  have hdeg_c : (ArithDAG.degWires gs2).getD cWire 0 = 0 := by
    rw [hdeg2, show cWire = (ArithDAG.degWires gs1).length by simp [cWire], getD_snoc_self']
  have hdeg_b : (ArithDAG.degWires gs2).getD bOut 0 = B.degree := by
    rw [hdeg2, getD_append_left' _ _ 0 (by simpa using hb_lt1), hdeg1]
    have hA_len : (ArithDAG.degWires A.gates).length = off := ArithDAG.degWires_length A.gates
    rw [show bOut = B.output + (ArithDAG.degWires A.gates).length by simp [bOut, hA_len],
      getD_append_right']
    rfl
  have hdeg3 : ArithDAG.degWires gs3 = ArithDAG.degWires gs2 ++ [B.degree] := by
    have hs : ArithDAG.degWires gs3 =
        ArithDAG.degWires gs2 ++ [(ArithGate.mul (F := F) (n := m) cWire bOut).degStep
          (ArithDAG.degWires gs2)] := by
      simp [gs3, ArithDAG.degWires]
    rw [hs, ArithGate.degStep, hdeg_c, hdeg_b, Nat.zero_add]
  have hdeg_mul : (ArithDAG.degWires gs3).getD mulWire 0 = B.degree := by
    rw [hdeg3, show mulWire = (ArithDAG.degWires gs2).length by simp [mulWire], getD_snoc_self']
  have hdeg_A : (ArithDAG.degWires gs3).getD A.output 0 = A.degree := by
    have h1 : A.output < (ArithDAG.degWires gs2).length := by simp [hlen2]; have := hA.2; omega
    have h2 : A.output < (ArithDAG.degWires gs1).length := by simp [hlen1]; have := hA.2; omega
    have h3 : A.output < (ArithDAG.degWires A.gates).length := by simpa using hA.2
    rw [hdeg3, getD_append_left' _ _ 0 h1, hdeg2, getD_append_left' _ _ 0 h2, hdeg1,
      getD_append_left' _ _ 0 h3]
    rfl
  have hdeg4 : C.degree = max A.degree B.degree := by
    unfold ArithDAG.degree
    change (ArithDAG.degWires gs4).getD addWire 0 = max A.degree B.degree
    have hs : ArithDAG.degWires gs4 =
        ArithDAG.degWires gs3 ++ [(ArithGate.add (F := F) (n := m) A.output mulWire).degStep
          (ArithDAG.degWires gs3)] := by
      simp [gs4, ArithDAG.degWires]
    rw [hs, show addWire = (ArithDAG.degWires gs3).length by simp [addWire], getD_snoc_self']
    simp only [ArithGate.degStep, hdeg_A, hdeg_mul]
  -- Exact polynomial evaluation.
  let φ : F → MvPolynomial (Fin m) F := MvPolynomial.C
  let X : Fin m → MvPolynomial (Fin m) F := MvPolynomial.X
  have hev1 : ArithDAG.evalWires φ X gs1 =
      ArithDAG.evalWires φ X A.gates ++ ArithDAG.evalWires φ X B.gates :=
    evalWires_append_shift φ X A.gates B.gates
  have hev2 : ArithDAG.evalWires φ X gs2 = ArithDAG.evalWires φ X gs1 ++ [MvPolynomial.C c] := by
    simp [gs2, ArithDAG.evalWires, ArithGate.evalStep, φ]
  have hev_c : (ArithDAG.evalWires φ X gs2).getD cWire 0 = MvPolynomial.C c := by
    rw [hev2, show cWire = (ArithDAG.evalWires φ X gs1).length by simp [cWire], getD_snoc_self']
  have hev_b : (ArithDAG.evalWires φ X gs2).getD bOut 0 = B.toMvPoly := by
    rw [hev2, getD_append_left' _ _ 0 (by simpa using hb_lt1), hev1]
    have hA_len : (ArithDAG.evalWires φ X A.gates).length = off := ArithDAG.evalWires_length ..
    rw [show bOut = B.output + (ArithDAG.evalWires φ X A.gates).length by simp [bOut, hA_len],
      getD_append_right']
    rfl
  have hev3 : ArithDAG.evalWires φ X gs3 =
      ArithDAG.evalWires φ X gs2 ++ [MvPolynomial.C c * B.toMvPoly] := by
    have hs : ArithDAG.evalWires φ X gs3 =
        ArithDAG.evalWires φ X gs2 ++ [(ArithGate.mul (F := F) (n := m) cWire bOut).evalStep φ X
          (ArithDAG.evalWires φ X gs2)] := by
      simp [gs3, ArithDAG.evalWires]
    rw [hs, ArithGate.evalStep, hev_c, hev_b]
  have hev_mul : (ArithDAG.evalWires φ X gs3).getD mulWire 0 = MvPolynomial.C c * B.toMvPoly := by
    rw [hev3, show mulWire = (ArithDAG.evalWires φ X gs2).length by simp [mulWire], getD_snoc_self']
  have hev_A : (ArithDAG.evalWires φ X gs3).getD A.output 0 = A.toMvPoly := by
    have h1 : A.output < (ArithDAG.evalWires φ X gs2).length := by simp [hlen2]; have := hA.2; omega
    have h2 : A.output < (ArithDAG.evalWires φ X gs1).length := by simp [hlen1]; have := hA.2; omega
    have h3 : A.output < (ArithDAG.evalWires φ X A.gates).length := by simpa using hA.2
    rw [hev3, getD_append_left' _ _ 0 h1, hev2, getD_append_left' _ _ 0 h2, hev1,
      getD_append_left' _ _ 0 h3]
    rfl
  have hpoly4 : C.toMvPoly = A.toMvPoly + MvPolynomial.C c * B.toMvPoly := by
    unfold ArithDAG.toMvPoly ArithDAG.evalRing
    change (ArithDAG.evalWires φ X gs4).getD addWire 0 = _
    have hs : ArithDAG.evalWires φ X gs4 =
        ArithDAG.evalWires φ X gs3 ++ [(ArithGate.add (F := F) (n := m) A.output mulWire).evalStep
          φ X (ArithDAG.evalWires φ X gs3)] := by
      simp [gs4, ArithDAG.evalWires]
    rw [hs, show addWire = (ArithDAG.evalWires φ X gs3).length by simp [addWire], getD_snoc_self']
    simp only [ArithGate.evalStep, hev_A, hev_mul]
    rfl
  exact ⟨C, ⟨hwf4, by simp [C, addWire, hlen3, hlen4]⟩, by simp [C, ArithDAG.size, hlen4],
    hdeg4, hpoly4⟩

/-- **`VP`-Closure under Valiant `LinearProjectionCReduction`:**
If `f` reduces to `g` via `t` projection calls of dimension `≤ Nmax` and every oracle `g N`
(`N ≤ Nmax`) has an `ArithDAG` of size `≤ Smax` and degree `≤ Dmax`, then `f` has an explicit
well-formed `ArithDAG` of size `≤ 1 + t * (Smax + 3)` and degree `≤ Dmax`. -/
theorem hasAlgCircuitSize_of_linearProjectionCReduction {K : Type} [CommRing K] {m t Nmax Smax Dmax : ℕ}
    {f : MvPolynomial (Fin m) K} {g : (N : ℕ) → MvPolynomial (Fin (N * N)) K}
    (red : LinearProjectionCReduction K f g t Nmax)
    (horacle : ∀ N ≤ Nmax, HasAlgCircuitSize K (N * N) (g N) Smax Dmax) :
    HasAlgCircuitSize K m f (1 + t * (Smax + 3)) Dmax := by
  have hlist : ∀ (L : List (Fin t)),
      HasAlgCircuitSize K m
        (L.map fun r => MvPolynomial.C (red.coeff r) *
          MvPolynomial.aeval (fun idx => (red.proj r idx).toMvPoly) (g (red.oracleDim r))).sum
        (1 + L.length * (Smax + 3)) Dmax := by
    intro L
    induction L with
    | nil =>
        simp only [List.map_nil, List.sum_nil, List.length_nil, zero_mul, add_zero]
        have h0 := (ArithCirc.const (F := K) (n := m) 0).hasAlgCircuitSize
        obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := h0
        refine ⟨C, hwf, by simpa [ArithCirc.size] using hsz, le_trans hdeg (Nat.zero_le Dmax), ?_⟩
        simpa [ArithCirc.toMvPoly, ArithCirc.evalRing] using hpoly
    | cons r rest ih =>
        obtain ⟨A, hAwf, hAsz, hAdeg, hApoly⟩ := ih
        obtain ⟨G, hGwf, hGsz, hGdeg, hGpoly⟩ := horacle (red.oracleDim r) (red.oracleDim_le r)
        obtain ⟨hSwf, hSsz, hSdeg, hSpoly⟩ := substDAG_spec (red.proj r) G
        let B := substDAG (red.proj r) G
        have hBwf : B.WellFormed := hSwf hGwf
        have hBsz : B.size ≤ Smax := by rw [hSsz]; exact hGsz
        have hBdeg : B.degree ≤ Dmax := le_trans hSdeg hGdeg
        obtain ⟨C, hCwf, hCsz, hCdeg, hCpoly⟩ := combine_scaled_dag A B (red.coeff r) hAwf hBwf
        refine ⟨C, hCwf, ?_, ?_, ?_⟩
        · rw [hCsz, List.length_cons]
          have : A.size + B.size + 3 ≤ (1 + rest.length * (Smax + 3)) + Smax + 3 := by omega
          have hring : 1 + (rest.length + 1) * (Smax + 3) =
              (1 + rest.length * (Smax + 3)) + Smax + 3 := by ring
          omega
        · rw [hCdeg]; exact max_le hAdeg hBdeg
        · rw [hCpoly, hApoly, hSpoly, hGpoly, List.map_cons, List.sum_cons, add_comm]
  have hsum_eq : (List.finRange t |>.map fun r =>
      MvPolynomial.C (red.coeff r) *
        MvPolynomial.aeval (fun idx => (red.proj r idx).toMvPoly) (g (red.oracleDim r))).sum = f := by
    have hfin := List.sum_toFinset
      (fun r : Fin t => MvPolynomial.C (red.coeff r) *
        MvPolynomial.aeval (fun idx => (red.proj r idx).toMvPoly) (g (red.oracleDim r)))
      (List.nodup_finRange t)
    calc (List.finRange t |>.map fun r =>
            MvPolynomial.C (red.coeff r) *
              MvPolynomial.aeval (fun idx => (red.proj r idx).toMvPoly) (g (red.oracleDim r))).sum
        = ∑ r ∈ (List.finRange t).toFinset,
            MvPolynomial.C (red.coeff r) *
              MvPolynomial.aeval (fun idx => (red.proj r idx).toMvPoly) (g (red.oracleDim r)) := hfin.symm
      _ = ∑ r : Fin t,
            MvPolynomial.C (red.coeff r) *
              MvPolynomial.aeval (fun idx => (red.proj r idx).toMvPoly) (g (red.oracleDim r)) := by
          congr 1; ext r; simp
      _ = f := red.poly_eq.symm
  have hres := hlist (List.finRange t)
  rw [hsum_eq] at hres
  simpa only [List.length_finRange] using hres

/-- Direct `1`-call `LinearProjectionCReduction` from `permFlatPoly K n` to `fermionantFlatPoly K (-1)`
over every commutative ring `K` (including characteristic `2`). -/
noncomputable def permToFermNegOneCReduction (K : Type) [CommRing K] (n : ℕ) :
    LinearProjectionCReduction K (permFlatPoly K n) (fermionantFlatPoly K (-1)) 1 n where
  oracleDim := fun _ => n
  oracleDim_le := fun _ => le_refl n
  coeff := fun _ => (-1 : K) ^ n
  proj := fun _ idx => .var idx
  poly_eq := by
    simp only [Fin.sum_univ_one]
    have haev : MvPolynomial.aeval (fun idx : Fin (n * n) => (VarOrConst.var idx).toMvPoly)
        (fermionantFlatPoly K (-1) n) = fermionantFlatPoly K (-1) n := by
      have hid : (fun idx : Fin (n * n) => (VarOrConst.var idx (R := K)).toMvPoly) =
          MvPolynomial.X := rfl
      rw [hid, MvPolynomial.aeval_X_left]
      rfl
    rw [haev, fermionantFlatPoly_neg_one, ← mul_assoc]
    have hsq : MvPolynomial.C ((-1 : K) ^ n) * (-1 : MvPolynomial (Fin (n * n)) K) ^ n = 1 := by
      rw [map_pow, map_neg, map_one, ← mul_pow]
      simp
    rw [hsq, one_mul]

/-- Exact `dupVertCount n r.val ≤ 3 * n ^ 3` upper bound for every `r : Fin n`. -/
theorem dupVertCount_le_three_mul_cube {n : ℕ} (r : Fin n) :
    dupVertCount n r.val ≤ 3 * n ^ 3 := by
  unfold dupVertCount
  have hr : r.val + 1 ≤ n := r.isLt
  have h1 : n * (r.val + 1) ≤ n * n := Nat.mul_le_mul_left n hr
  have h2 : 3 * (n * n) * r.val ≤ 3 * (n * n) * (n - 1) :=
    Nat.mul_le_mul_left (3 * (n * n)) (by omega)
  have hpos : 1 ≤ n := by omega
  have h3 : n * n + 3 * (n * n) * (n - 1) ≤ 3 * n ^ 3 := by
    cases n with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        have : (m + 1) * (m + 1) + 3 * ((m + 1) * (m + 1)) * m + 2 * ((m + 1) * (m + 1)) =
            3 * (m + 1) ^ 3 := by ring
        omega
  omega

/-- Construct the explicit `n`-call `LinearProjectionCReduction` from `cycleCoverFlatPoly K n (m + 1)`
to `fermionantFlatPoly K k` with oracle dimension `≤ 3 * n ^ 3`. -/
noncomputable def stratumToFermCReduction (K : Type) [Field K] {k : K} {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) (m : Fin n) :
    LinearProjectionCReduction K (cycleCoverFlatPoly K n (m.val + 1))
      (fermionantFlatPoly K k) n (3 * n ^ 3) where
  oracleDim := fun r => dupVertCount n r.val
  oracleDim_le := fun r => dupVertCount_le_three_mul_cube r
  coeff := fun r => stratumExtractCoeff k n m r
  proj := fun r idx => flatMat (dupFinSpec n k⁻¹ (2 : K)⁻¹ r.val) idx
  poly_eq := cycleCoverFlatPoly_eq_linear_comb_fermionant K hn h2 hk0 hk1 hpow m

/-- Construct the explicit `n`-call `LinearProjectionCReduction` from `hamFlatPoly K n`
to `fermionantFlatPoly K k` with oracle dimension `≤ 3 * n ^ 3`. -/
noncomputable def hamToFermCReduction (K : Type) [Field K] {k : K} {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) :
    LinearProjectionCReduction K (hamFlatPoly K n)
      (fermionantFlatPoly K k) n (3 * n ^ 3) :=
  stratumToFermCReduction K hn h2 hk0 hk1 hpow ⟨0, hn⟩

/-- Construct the explicit `n`-call `LinearProjectionCReduction` from `permFlatPoly K n`
to `fermionantFlatPoly K k` with oracle dimension `≤ 3 * n ^ 3`. -/
noncomputable def permToFermCReduction (K : Type) [Field K] {k : K} {n : ℕ}
    (hn : 1 ≤ n) (h2 : (2 : K) ≠ 0) (hk0 : k ≠ 0) (hk1 : k ≠ 1)
    (hpow : Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1))) :
    LinearProjectionCReduction K (permFlatPoly K n)
      (fermionantFlatPoly K k) n (3 * n ^ 3) where
  oracleDim := fun r => dupVertCount n r.val
  oracleDim_le := fun r => dupVertCount_le_three_mul_cube r
  coeff := fun r => ∑ m : Fin n, stratumExtractCoeff k n m r
  proj := fun r idx => flatMat (dupFinSpec n k⁻¹ (2 : K)⁻¹ r.val) idx
  poly_eq := permFlatPoly_eq_linear_comb_fermionant K hn h2 hk0 hk1 hpow

/-- **De Rugy-Altherre (2013) `Theorem 1` (General Field Version):**
Over any field `K` and any `k : K`:
1. `Ferm_k ∈ VNP` unconditionally with explicit witness/size/degree bounds;
2. `k = 0`: `Ferm_0 = 0 ∈ VP` (1 gate, degree `0`) for `n ≥ 1`;
3. `k = 1`: `Ferm_1 = det ∈ VP` (explicit Bird DAG of size `≤ 4 n^4 + 5 n^3 + n^2 + 2`, degree `≤ n`);
4. `k = -1`: `Perm_n` reduces to `Ferm_{-1}` via a `1`-call projection `c`-reduction of dimension `n`;
5. `k ≠ 0, 1`, `(2 : K) ≠ 0`, distinct powers `r ↦ (-k)^{r + 1}` on `Fin n` (`n ≥ 1`):
   each stratum `c_m`, `Ham_n`, and `Perm_n` reduces to `Ferm_k` via an `n`-call projection
   `c`-reduction of dimension `≤ 3 n^3` (hence `Ferm_k ∈ VP` implies `Perm_n ∈ VP`!). -/
theorem deRugy13_theorem1_field (K : Type) [Field K] (k : K) :
    (∀ n : ℕ, HasVNPWitness K (n * n) (fermionantFlatPoly K k n)
      (fermVnpWitnessLen n) (fermVnpSizeBound n) (fermVnpDegBound n)) ∧
    (k = 0 → ∀ {n : ℕ}, 1 ≤ n → HasAlgCircuitSize K (n * n) (fermionantFlatPoly K k n) 1 0) ∧
    (k = 1 → ∀ n : ℕ, HasAlgCircuitSize K (n * n) (fermionantFlatPoly K k n)
      (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) n) ∧
    (k = -1 → ∀ n : ℕ,
      Nonempty (LinearProjectionCReduction K (permFlatPoly K n) (fermionantFlatPoly K k) 1 n)) ∧
    ((2 : K) ≠ 0 → k ≠ 0 → k ≠ 1 →
      ∀ {n : ℕ}, 1 ≤ n → Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1)) →
        (∀ m : Fin n, Nonempty (LinearProjectionCReduction K (cycleCoverFlatPoly K n (m.val + 1))
          (fermionantFlatPoly K k) n (3 * n ^ 3))) ∧
        Nonempty (LinearProjectionCReduction K (hamFlatPoly K n)
          (fermionantFlatPoly K k) n (3 * n ^ 3)) ∧
        Nonempty (LinearProjectionCReduction K (permFlatPoly K n)
          (fermionantFlatPoly K k) n (3 * n ^ 3))) := by
  refine ⟨fun n => fermionantFlatPoly_in_VNP K k n, ?_, ?_, ?_, ?_⟩
  · rintro rfl n hn
    exact fermionant_zero_hasAlgCircuitSize K hn
  · rintro rfl n
    exact fermionant_one_hasAlgCircuitSize K n
  · rintro rfl n
    exact ⟨permToFermNegOneCReduction K n⟩
  · intro h2 hk0 hk1 n hn hpow
    exact ⟨fun m => ⟨stratumToFermCReduction K hn h2 hk0 hk1 hpow m⟩,
      ⟨hamToFermCReduction K hn h2 hk0 hk1 hpow⟩,
      ⟨permToFermCReduction K hn h2 hk0 hk1 hpow⟩⟩

/-- For any rational `k ∈ ℚ \ {0, 1, -1}`, the powers `r ↦ (-k)^{r + 1}` are strictly injective
on `Fin n` for every `n : ℕ`. -/
theorem rat_neg_pow_injective {k : ℚ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1) (n : ℕ) :
    Function.Injective (fun r : Fin n => (-k) ^ (r.val + 1)) := by
  intro i j hEq
  by_contra hne
  wlog hlt : i.val < j.val generalizing i j
  · exact this hEq.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hne (Fin.ext h.symm)))
  have habs_eq : |k| ^ (i.val + 1) = |k| ^ (j.val + 1) := by
    have h1 := congrArg abs hEq
    simpa [abs_pow, abs_neg] using h1
  have hpos : 0 < |k| := abs_pos.mpr hk0
  have hne1 : |k| ≠ 1 := by
    intro h
    rcases abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp h with rfl | rfl
    · exact hk1 rfl
    · exact hkm1 rfl
  have hd_pos : 0 < j.val - i.val := by omega
  have hsplit : j.val + 1 = (i.val + 1) + (j.val - i.val) := by omega
  rw [hsplit] at habs_eq
  rw [pow_add |k| (i.val + 1) (j.val - i.val)] at habs_eq
  have hpow1 : |k| ^ (j.val - i.val) = 1 := by
    have hne0 : |k| ^ (i.val + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hpos)
    have : |k| ^ (i.val + 1) * 1 = |k| ^ (i.val + 1) * |k| ^ (j.val - i.val) :=
      (mul_one _).trans habs_eq
    exact (mul_left_cancel₀ hne0 this).symm
  rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
  · exact ne_of_lt (pow_lt_one₀ (le_of_lt hpos) hlt1 (Nat.pos_iff_ne_zero.mp hd_pos)) hpow1
  · exact ne_of_gt (one_lt_pow₀ hgt1 (Nat.pos_iff_ne_zero.mp hd_pos)) hpow1

/-- **De Rugy-Altherre (2013) `Theorem 1` (Unconditional Rational Dichotomy over `ℚ`):**
For EVERY rational parameter `k : ℚ`:
- If `k = 0 ∨ k = 1`, `fermionantFlatPoly ℚ k n` lies in `VP` (`size ≤ 4 n^4 + 5 n^3 + n^2 + 2`,
  `deg ≤ n`) for all `n ≥ 1`;
- If `k ≠ 0 ∧ k ≠ 1`, `fermionantFlatPoly ℚ k` lies in `VNP` AND is `VNP`-hard under Valiant
  projection `c`-reductions: for every `n ≥ 1`, `permFlatPoly ℚ n` reduces to
  `fermionantFlatPoly ℚ k` via at most `n` projection calls of dimension `≤ 3 n^3` (so any
  polynomial-size/degree `ArithDAG` family for `Ferm_k` yields one for `Perm`). -/
theorem deRugy13_theorem1_rat (k : ℚ) :
    (k = 0 ∨ k = 1 → ∀ {n : ℕ}, 1 ≤ n →
      HasAlgCircuitSize ℚ (n * n) (fermionantFlatPoly ℚ k n)
        (4 * n ^ 4 + 5 * n ^ 3 + n ^ 2 + 2) n) ∧
    (k ≠ 0 ∧ k ≠ 1 →
      (∀ n : ℕ, HasVNPWitness ℚ (n * n) (fermionantFlatPoly ℚ k n)
        (fermVnpWitnessLen n) (fermVnpSizeBound n) (fermVnpDegBound n)) ∧
      (∀ {n : ℕ}, 1 ≤ n → ∃ t ≤ n,
        Nonempty (LinearProjectionCReduction ℚ (permFlatPoly ℚ n)
          (fermionantFlatPoly ℚ k) t (3 * n ^ 3))) ∧
      (∀ {n Smax Dmax : ℕ}, 1 ≤ n →
        (∀ N ≤ 3 * n ^ 3, HasAlgCircuitSize ℚ (N * N) (fermionantFlatPoly ℚ k N) Smax Dmax) →
        HasAlgCircuitSize ℚ (n * n) (permFlatPoly ℚ n) (1 + n * (Smax + 3)) Dmax)) := by
  constructor
  · rintro (rfl | rfl) n hn
    · obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := fermionant_zero_hasAlgCircuitSize ℚ hn
      exact ⟨C, hwf, le_trans hsz (by omega), le_trans hdeg (Nat.zero_le n), hpoly⟩
    · exact fermionant_one_hasAlgCircuitSize ℚ n
  · rintro ⟨hk0, hk1⟩
    have hred : ∀ {n : ℕ}, 1 ≤ n →
        ∃ t ≤ n, Nonempty (LinearProjectionCReduction ℚ (permFlatPoly ℚ n)
          (fermionantFlatPoly ℚ k) t (3 * n ^ 3)) := by
      intro n hn
      by_cases hkm1 : k = -1
      · subst hkm1
        have hle : n ≤ 3 * n ^ 3 := by
          cases n with
          | zero => omega
          | succ m =>
              have hsq : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 (m + 1) (Nat.succ_pos m)
              calc m + 1 = (m + 1) * 1 := (mul_one _).symm
                _ ≤ (m + 1) * (3 * (m + 1) ^ 2) := Nat.mul_le_mul_left _ (by omega)
                _ = 3 * (m + 1) ^ 3 := by ring
        refine ⟨1, hn, ⟨{
          oracleDim := fun _ => n
          oracleDim_le := fun _ => hle
          coeff := fun _ => (-1 : ℚ) ^ n
          proj := fun _ idx => .var idx
          poly_eq := (permToFermNegOneCReduction ℚ n).poly_eq
        }⟩⟩
      · exact ⟨n, le_refl n, ⟨permToFermCReduction ℚ hn (by norm_num) hk0 hk1
          (rat_neg_pow_injective hk0 hk1 hkm1 n)⟩⟩
    refine ⟨fun n => fermionantFlatPoly_in_VNP ℚ k n, hred, ?_⟩
    intro n Smax Dmax hn horacle
    obtain ⟨t, ht_le, ⟨red⟩⟩ := hred hn
    obtain ⟨C, hwf, hsz, hdeg, hpoly⟩ := hasAlgCircuitSize_of_linearProjectionCReduction red horacle
    refine ⟨C, hwf, le_trans hsz ?_, hdeg, hpoly⟩
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (Smax + 3) ht_le) 1

/-- Transfer an affine determinantal representation of `fermionantPoly F (-1) n` to `permPoly F n`
of the exact same size `m` over every field `F` (by scaling row `0` by `(-1)^n`). -/
theorem hasDetRep_permPoly_of_fermionant_neg_one {F : Type*} [Field F] {n m : ℕ}
    (hrep : HasDetRep F (fermionantPoly F (-1) n) m) :
    HasDetRep F (permPoly F n) m := by
  rcases hrep with ⟨rep⟩
  by_cases hm : m = 0
  · subst hm
    have hdet1 : (1 : MvPolynomial (Fin n × Fin n) F) = fermionantPoly F (-1) n := by
      simpa using rep.det_eq
    cases n with
    | zero =>
        refine ⟨rep.constPart, rep.linPart, ?_⟩
        rw [rep.det_eq, fermionantPoly_neg_one, pow_zero, one_mul]
    | succ k =>
        have hev := congrArg (MvPolynomial.eval (fun _ : Fin (k + 1) × Fin (k + 1) => (0 : F))) hdet1
        have hzero : (fun _ : Fin (k + 1) × Fin (k + 1) => (0 : F)) =
            Function.uncurry (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) := rfl
        rw [map_one, fermionantPoly_neg_one, map_mul, hzero, eval_permPoly] at hev
        have hp0 : Matrix.permanent (0 : Matrix (Fin (k + 1)) (Fin (k + 1)) F) = 0 := by
          unfold Matrix.permanent
          refine Finset.sum_eq_zero fun σ _ => ?_
          exact Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (k + 1))) rfl
        rw [hp0, mul_zero] at hev
        exact absurd hev one_ne_zero
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let i0 : Fin m := ⟨0, hm_pos⟩
    let s : Fin m → F := fun i => if i = i0 then (-1 : F) ^ n else 1
    refine ⟨{
      constPart := Matrix.of fun i j => s i * rep.constPart i j
      linPart := fun p u => s p.1 * rep.linPart p u
      det_eq := by
        let D : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) F) :=
          Matrix.diagonal (fun i => MvPolynomial.C (s i))
        let M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) F) :=
          Matrix.of fun i j =>
            MvPolynomial.C (rep.constPart i j) +
              ∑ u : Fin n × Fin n, MvPolynomial.C (rep.linPart (i, j) u) * MvPolynomial.X u
        have hDM : (Matrix.of fun i j =>
            MvPolynomial.C (s i * rep.constPart i j) +
              ∑ u : Fin n × Fin n, MvPolynomial.C (s i * rep.linPart (i, j) u) * MvPolynomial.X u) =
            D * M := by
          ext i j
          simp only [Matrix.of_apply, D, M, Matrix.diagonal_mul, mul_add, Finset.mul_sum,
            map_mul, mul_assoc]
        change (Matrix.of fun i j =>
            MvPolynomial.C (s i * rep.constPart i j) +
              ∑ u : Fin n × Fin n, MvPolynomial.C (s i * rep.linPart (i, j) u) * MvPolynomial.X u).det =
            permPoly F n
        rw [hDM, Matrix.det_mul, Matrix.det_diagonal]
        have hdetD : (∏ i : Fin m, MvPolynomial.C (s i)) =
            (-1 : MvPolynomial (Fin n × Fin n) F) ^ n := by
          rw [Finset.prod_eq_single i0]
          · simp [s]
          · intro i _ hne; simp [s, hne]
          · intro h; exact absurd (Finset.mem_univ i0) h
        rw [hdetD, rep.det_eq, fermionantPoly_neg_one, ← mul_assoc]
        have hsq : (-1 : MvPolynomial (Fin n × Fin n) F) ^ n *
            (-1 : MvPolynomial (Fin n × Fin n) F) ^ n = 1 := by
          rw [← mul_pow]; simp
        rw [hsq, one_mul]
    }⟩

/-- **Cai–Chen–Li Determinantal Complexity Bridge (Characteristic `0`):**
Over every field `F` of characteristic `0`, every size-`m` affine determinantal representation of
`fermionantPoly F (-1) (n + 1)` satisfies `(n - 2) * (n - 3) ≤ 2 * m`. -/
theorem fermionant_neg_one_detRep_lower_bound_charZero {F : Type*} [Field F] [CharZero F]
    {n m : ℕ} (hrep : HasDetRep F (fermionantPoly F (-1) (n + 1)) m) :
    (n - 2) * (n - 3) ≤ 2 * m :=
  ccl_quadratic_lower_bound_charZero (hasDetRep_permPoly_of_fermionant_neg_one hrep)

/-- **Cai–Chen–Li Determinantal Complexity Bridge (Odd Prime Characteristic `p`):**
Over every field `F` of odd prime characteristic `p`, every size-`m` affine determinantal
representation of `fermionantPoly F (-1) N` satisfies `(N - p - 2) * (N - p - 3) ≤ 2 * m`. -/
theorem fermionant_neg_one_detRep_lower_bound_odd_prime {F : Type*} [Field F] {p : ℕ}
    [CharP F p] (hp : Nat.Prime p) (hp2 : p ≠ 2) {N m : ℕ}
    (hrep : HasDetRep F (fermionantPoly F (-1) N) m) :
    (N - p - 2) * (N - p - 3) ≤ 2 * m :=
  ccl_quadratic_lower_bound_odd_prime hp hp2 (hasDetRep_permPoly_of_fermionant_neg_one hrep)

end PNP.DeRugy13FermionantReduction

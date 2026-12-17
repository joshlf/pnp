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
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Bryant86OBDDCore
import PNP.DM02KnowledgeCompilationMapCore

/-!
# Tractable SHAP-Score Computation & Knowledge Compilation Dichotomy (`Arenas et al., JMLR 2023`)

This module formalizes Sections 2–5 of Marcelo Arenas, Pablo Barceló, Leopoldo Bertossi, and
Mikaël Monet, *"On the Complexity of SHAP-Score-Based Explanations: Tractability via Knowledge
Compilation and Non-Approximability Results"* (*Journal of Machine Learning Research*
**24**(63):1–58, 2023; `arXiv:2104.08015v2`), over exact rational (`ℚ`) product distributions.

## Main Components

1. **Exact Rational Product Distributions & SHAP-Scores (`Section 2.1–2.2`):**
   - `Entity n`, product weights `prodWeight`, conditional witness sets `cw e S`, conditional
     expectations `condExpProd`, `condExpDist`, `condExpUnif`, and `shapProd`, `shapDist`,
     `shapUnif`, together with exact equivalence between the subset formula (Eq. 1) and the
     permutation-average formula (Eq. 2).
2. **Deterministic & Decomposable Circuits with Internal Negation (`DetDecompCircuit`):**
   - Concrete topologically ordered DAGs `Circuit n` supporting `.const`, `.var`, `.notGate`,
     `.andGate`, and `.orGate`, plus faithful embeddings from `PNP.DM02KnowledgeCompilationMapCore`
     (`nnfToCircuit`) and `PNP.Bryant86OBDDCore` (`obddToCircuit`), alongside an explicit witness
     that pushing negations to leaves breaks determinism on `¬(x₀ ∧ x₁)`.
3. **Exact Polynomial-Time Bottom-Up DP (`Theorem 2`, `Lemma 4`, `Algorithms 1 & 2`):**
   - Fan-in-2 binarization (`binarizeCircuit`), smoothing (`smoothCircuit`), and exact bottom-up
     dynamic programming (`alg1SHAP`, `alg2SHAP`) including dummy-variable convolution at the
     output gate (`X_eff = var(g_out) ∪ {x}`), together with a counterexample showing why the
     unrepaired Line 28 outputs `1/4` instead of `1/2` on `C(x, y) = x`, an `O(|C| · n^2)`
     operation-count bound, and kernel-checked verification of Paper Example 2 (`23/64`, `-9/64`,
     `15/64`, `15/64`).
4. **Modular Architecture Note:**
   - Finite non-binary feature domains (`Section 4`, `Theorem 5`) reside in
     `PNP.ArenasBBL23SHAPNonBinaryCore`, and `#P`-hardness / non-approximability results
     (`Sections 5–6`, `Lemma 7`, `Theorem 6`, `Theorem 9`) reside in
     `PNP.ArenasBBL23SHAPNonApproxCore`.
-/

set_option autoImplicit false

namespace PNP.ArenasBBL23SHAPdDNNFCore

open scoped BigOperators
open PNP.Bryant86OBDDCore
open PNP.DM02KnowledgeCompilationMapCore

/-! ## Section 1: Exact Rational Product Distributions, Expectations & SHAP-Score -/

/-- A binary entity over `n` Boolean features. -/
abbrev Entity (n : Nat) := Fin n → Bool

/-- Set of entities over `Fin n` that agree with `e` on every feature in `S`. -/
def cw {n : Nat} (e : Entity n) (S : Finset (Fin n)) : Finset (Entity n) :=
  Finset.univ.filter fun e' => ∀ y ∈ S, e' y = e y

/-- Membership characterization of `cw e S`. -/
@[simp] theorem mem_cw {n : Nat} {e e' : Entity n} {S : Finset (Fin n)} :
    e' ∈ cw e S ↔ ∀ y ∈ S, e' y = e y := by
  simp [cw]

/-- Product-distribution weight `Π_p(e)` over `Entity n` for rational marginals `p : Fin n → ℚ`. -/
def prodWeight {n : Nat} (p : Fin n → ℚ) (e : Entity n) : ℚ :=
  ∏ x : Fin n, if e x then p x else 1 - p x

/-- Product weight restricted to features outside `S`. -/
def prodWeightOff {n : Nat} (S : Finset (Fin n)) (p : Fin n → ℚ) (e : Entity n) : ℚ :=
  ∏ x ∈ Finset.univ \ S, if e x then p x else 1 - p x

/-- Product weight restricted to features inside `S`. -/
def prodWeightOn {n : Nat} (S : Finset (Fin n)) (p : Fin n → ℚ) (e : Entity n) : ℚ :=
  ∏ x ∈ S, if e x then p x else 1 - p x

/-- Product weight factors cleanly across `S` and `univ \ S`. -/
theorem prodWeight_eq_on_mul_off {n : Nat} (S : Finset (Fin n)) (p : Fin n → ℚ) (e : Entity n) :
    prodWeight p e = prodWeightOn S p e * prodWeightOff S p e := by
  unfold prodWeight prodWeightOn prodWeightOff
  rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]

/-- On `cw e S`, `prodWeightOn S p e'` is constant and equals `prodWeightOn S p e`. -/
theorem prodWeightOn_eq_of_mem_cw {n : Nat} {e e' : Entity n} {S : Finset (Fin n)}
    (p : Fin n → ℚ) (he' : e' ∈ cw e S) :
    prodWeightOn S p e' = prodWeightOn S p e := by
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [(mem_cw.1 he') y hy]

/-- Equivalence between assignments on `Finset.univ \ S` and entities in `cw e S`. -/
def cwEquiv {n : Nat} (e : Entity n) (S : Finset (Fin n)) :
    ({y : Fin n // y ∈ Finset.univ \ S} → Bool) ≃ {e' : Entity n // e' ∈ cw e S} where
  toFun f :=
    ⟨fun y => if hy : y ∈ Finset.univ \ S then f ⟨y, hy⟩ else e y,
      mem_cw.2 fun y hy => by
        have hnot : y ∉ Finset.univ \ S := by simp [hy]
        simp [hnot]⟩
  invFun e' y := e'.1 y.1
  left_inv f := funext fun ⟨y, hy⟩ => by simp [hy]
  right_inv e' := by
    ext y
    by_cases hy : y ∈ Finset.univ \ S
    · simp [hy]
    · have hyS : y ∈ S := by simpa using hy
      simp [hy, (mem_cw.1 e'.2) y hyS]

/-- Sum over `cw e S` transfers via `cwEquiv` to sum over assignments on `univ \ S`. -/
theorem sum_cw_eq_sum_off {n : Nat} (e : Entity n) (S : Finset (Fin n)) (g : Entity n → ℚ) :
    ∑ e' ∈ cw e S, g e' =
      ∑ f : {y : Fin n // y ∈ Finset.univ \ S} → Bool,
        g (fun y => if hy : y ∈ Finset.univ \ S then f ⟨y, hy⟩ else e y) := by
  rw [← Finset.sum_coe_sort (cw e S)]
  refine (Equiv.sum_comp (cwEquiv e S) (fun x : {e' : Entity n // e' ∈ cw e S} => g x.1)).symm

/-- Helper: product of `∑ f, ∏ y, ...` over any `Finset` subtype equals `1`. -/
private theorem sum_prod_bool_eq_one {n : Nat} (T : Finset (Fin n)) (p : Fin n → ℚ) :
    ∑ f : {y : Fin n // y ∈ T} → Bool,
      (∏ y : {y : Fin n // y ∈ T}, if f y then p y.1 else 1 - p y.1) = 1 := by
  have h := Fintype.prod_sum
    (fun (y : {y : Fin n // y ∈ T}) (b : Bool) => if b then p y.1 else 1 - p y.1)
  rw [← h]
  refine Finset.prod_eq_one fun y _ => ?_
  simp

/-- Total product weight over all entities equals `1`. -/
theorem sum_prodWeight_eq_one {n : Nat} (p : Fin n → ℚ) :
    ∑ e : Entity n, prodWeight p e = 1 := by
  unfold prodWeight
  have h := Fintype.prod_sum (fun (x : Fin n) (b : Bool) => if b then p x else 1 - p x)
  rw [← h]
  refine Finset.prod_eq_one fun x _ => ?_
  simp

/-- Total product weight off `S` over `cw e S` equals `1`. -/
theorem sum_prodWeightOff_cw {n : Nat} (e : Entity n) (S : Finset (Fin n)) (p : Fin n → ℚ) :
    ∑ e' ∈ cw e S, prodWeightOff S p e' = 1 := by
  rw [sum_cw_eq_sum_off]
  have hcong : ∀ f : {y : Fin n // y ∈ Finset.univ \ S} → Bool,
      prodWeightOff S p (fun y => if hy : y ∈ Finset.univ \ S then f ⟨y, hy⟩ else e y) =
      ∏ y : {y : Fin n // y ∈ Finset.univ \ S}, if f y then p y.1 else 1 - p y.1 := by
    intro f
    unfold prodWeightOff
    rw [← Finset.prod_coe_sort (Finset.univ \ S)]
    refine Finset.prod_congr rfl fun ⟨y, hy⟩ _ => by simp [hy]
  simp_rw [hcong]
  exact sum_prod_bool_eq_one (Finset.univ \ S) p

/-- Exact cardinality of `cw e S` is `2 ^ (n - S.card)`. -/
theorem card_cw {n : Nat} (e : Entity n) (S : Finset (Fin n)) :
    (cw e S).card = 2 ^ (n - S.card) := by
  rw [← Fintype.card_coe (cw e S), Fintype.card_congr (cwEquiv e S).symm, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ S),
    Finset.card_univ, Fintype.card_fin]

/-- Conditional expectation `φ_{Π_p}(M, e, S)` of Boolean classifier `M` under product
distribution `Π_p` conditioned on `cw e S`. Defining it via `prodWeightOff S p` avoids `0/0`
on boundary marginals `p(x) ∈ {0, 1}` while matching `condExpDist` whenever `Π_p(cw e S) ≠ 0`. -/
def condExpProd {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (S : Finset (Fin n)) : ℚ :=
  ∑ e' ∈ cw e S, prodWeightOff S p e' * if M e' then 1 else 0

/-- General conditional expectation `φ_D(M, e, S)` under an arbitrary distribution `D`. -/
def condExpDist {n : Nat} (D : Entity n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (S : Finset (Fin n)) : ℚ :=
  (∑ e' ∈ cw e S, D e' * if M e' then 1 else 0) / ∑ e' ∈ cw e S, D e'

/-- Uniform conditional expectation `φ_U(M, e, S)`. -/
def condExpUnif {n : Nat} (M : Entity n → Bool) (e : Entity n) (S : Finset (Fin n)) : ℚ :=
  (∑ e' ∈ cw e S, if M e' then (1 : ℚ) else 0) / (2 : ℚ) ^ (n - S.card)

/-- `condExpDist (prodWeight p)` agrees with `condExpProd p` whenever `prodWeightOn S p e ≠ 0`. -/
theorem condExpDist_prodWeight_eq {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool)
    (e : Entity n) (S : Finset (Fin n)) (hne : prodWeightOn S p e ≠ 0) :
    condExpDist (prodWeight p) M e S = condExpProd p M e S := by
  unfold condExpDist condExpProd
  have hnum : ∑ e' ∈ cw e S, prodWeight p e' * (if M e' then 1 else 0) =
      prodWeightOn S p e * ∑ e' ∈ cw e S, prodWeightOff S p e' * (if M e' then 1 else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' he' => ?_
    rw [prodWeight_eq_on_mul_off S p e', prodWeightOn_eq_of_mem_cw p he', mul_assoc]
  have hden : ∑ e' ∈ cw e S, prodWeight p e' = prodWeightOn S p e := by
    calc ∑ e' ∈ cw e S, prodWeight p e'
        = ∑ e' ∈ cw e S, prodWeightOn S p e * prodWeightOff S p e' := by
          refine Finset.sum_congr rfl fun e' he' => ?_
          rw [prodWeight_eq_on_mul_off S p e', prodWeightOn_eq_of_mem_cw p he']
      _ = prodWeightOn S p e * ∑ e' ∈ cw e S, prodWeightOff S p e' := by rw [← Finset.mul_sum]
      _ = prodWeightOn S p e := by rw [sum_prodWeightOff_cw, mul_one]
  rw [hnum, hden, mul_div_cancel_left₀ _ hne]

/-- `condExpProd` at `p ≡ 1/2` equals `condExpUnif`. -/
theorem condExpProd_unif_eq {n : Nat} (M : Entity n → Bool) (e : Entity n) (S : Finset (Fin n)) :
    condExpProd (fun _ => (1 / 2 : ℚ)) M e S = condExpUnif M e S := by
  unfold condExpProd condExpUnif
  have hcard : (Finset.univ \ S).card = n - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
  have hwt : ∀ e' : Entity n,
      prodWeightOff S (fun _ => (1 / 2 : ℚ)) e' = 1 / (2 : ℚ) ^ (n - S.card) := by
    intro e'
    unfold prodWeightOff
    have hconst : ∀ x ∈ Finset.univ \ S,
        (if e' x then (1 / 2 : ℚ) else 1 - 1 / 2) = 1 / 2 := fun x _ => by
      cases e' x <;> norm_num
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcard, one_div, inv_pow, one_div]
  simp_rw [hwt]
  rw [← Finset.mul_sum]
  ring

/-- `condExpDist` at uniform weights `1 / 2^n` equals `condExpUnif`. -/
theorem condExpDist_unif_eq {n : Nat} (M : Entity n → Bool) (e : Entity n) (S : Finset (Fin n)) :
    condExpDist (fun _ => 1 / (2 : ℚ) ^ n) M e S = condExpUnif M e S := by
  unfold condExpDist condExpUnif
  have hden : ∑ _e' ∈ cw e S, (1 / (2 : ℚ) ^ n) =
      ((2 : ℚ) ^ (n - S.card)) / (2 : ℚ) ^ n := by
    rw [Finset.sum_const, card_cw, nsmul_eq_mul]
    push_cast
    ring
  have hnum : ∑ e' ∈ cw e S, (1 / (2 : ℚ) ^ n) * (if M e' then 1 else 0) =
      (1 / (2 : ℚ) ^ n) * ∑ e' ∈ cw e S, (if M e' then 1 else 0) := by
    rw [Finset.mul_sum]
  rw [hnum, hden]
  have hpow : (2 : ℚ) ^ n ≠ 0 := by positivity
  field_simp [hpow]

/-- Shapley coalition weight `k! (n - k - 1)! / n!` as an exact rational number. -/
def shapWeight (n k : Nat) : ℚ :=
  ((Nat.factorial k * Nat.factorial (n - k - 1) : Nat) : ℚ) / (Nat.factorial n : ℚ)

/-- SHAP-score `SHAP_{Π_p}(M, e, x)` via Definition 1 (Equation 1). -/
def shapProd {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n) (x : Fin n) : ℚ :=
  ∑ S ∈ (Finset.univ.erase x).powerset,
    shapWeight n S.card * (condExpProd p M e (insert x S) - condExpProd p M e S)

/-- SHAP-score `SHAP_D(M, e, x)` for an arbitrary rational distribution `D`. -/
def shapDist {n : Nat} (D : Entity n → ℚ) (M : Entity n → Bool) (e : Entity n) (x : Fin n) : ℚ :=
  ∑ S ∈ (Finset.univ.erase x).powerset,
    shapWeight n S.card * (condExpDist D M e (insert x S) - condExpDist D M e S)

/-- SHAP-score `SHAP_U(M, e, x)` under the uniform distribution `U`. -/
def shapUnif {n : Nat} (M : Entity n → Bool) (e : Entity n) (x : Fin n) : ℚ :=
  shapProd (fun _ => (1 / 2 : ℚ)) M e x

/-- `shapUnif` equals `shapDist` under uniform weights `1 / 2^n`. -/
theorem shapUnif_eq_shapDist {n : Nat} (M : Entity n → Bool) (e : Entity n) (x : Fin n) :
    shapUnif M e x = shapDist (fun _ => 1 / (2 : ℚ) ^ n) M e x := by
  unfold shapUnif shapProd shapDist
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [condExpProd_unif_eq, condExpProd_unif_eq, condExpDist_unif_eq, condExpDist_unif_eq]

/-- Set `S_π^x := {y : Fin n | π y < π x}` of features preceding `x` in permutation `π`. -/
def beforeInPerm {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun y => π y < π x

/-- `x` never lies in `beforeInPerm π x`, so `beforeInPerm π x ⊆ Finset.univ.erase x`. -/
theorem beforeInPerm_subset_erase {n : Nat} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    beforeInPerm π x ⊆ Finset.univ.erase x := by
  intro y hy
  simp only [beforeInPerm, Finset.mem_filter, Finset.mem_univ, true_and] at hy
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]
  intro hxy
  subst hxy
  exact Nat.lt_irrefl _ hy

/-- Number of permutations `π : Equiv.Perm (Fin n)` with `beforeInPerm π x = S` equals
`S.card ! * (n - S.card - 1)!` for every `S ⊆ Finset.univ.erase x`. -/
theorem card_perm_beforeInPerm_eq {n : Nat} (x : Fin n) (S : Finset (Fin n))
    (hS : S ⊆ Finset.univ.erase x) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) => beforeInPerm π x = S).card =
      S.card.factorial * (n - S.card - 1).factorial := by
  have hxnot : x ∉ S := fun hx => (Finset.mem_erase.1 (hS hx)).1 rfl; let k := S.card
  have hk_lt : k < n := by
    have := Finset.card_le_card hS
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin] at this
    have := x.pos; omega
  let R := Finset.univ \ insert x S
  have hR_card : R.card = n - k - 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hxnot]; omega
  have hmemR : ∀ {y : Fin n}, y ∈ R ↔ y ≠ x ∧ y ∉ S := fun {y} => by
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, true_and, not_or]
  rcases Fintype.equivFinOfCardEq (by simp [k] : Fintype.card {y // y ∈ S} = k) with eS
  rcases Fintype.equivFinOfCardEq (by simp [hR_card] : Fintype.card {y // y ∈ R} = n - k - 1) with eR
  let toPerm : (Equiv.Perm {y // y ∈ S} × Equiv.Perm {y // y ∈ R}) → Equiv.Perm (Fin n) := fun pq =>
    let f : Fin n → Fin n := fun y =>
      if hyS : y ∈ S then ⟨(eS (pq.1 ⟨y, hyS⟩)).1, by have := (eS (pq.1 ⟨y, hyS⟩)).isLt; omega⟩
      else if hyx : y = x then ⟨k, hk_lt⟩
      else ⟨k + 1 + (eR (pq.2 ⟨y, hmemR.2 ⟨hyx, hyS⟩⟩)).1, by have := (eR (pq.2 ⟨y, hmemR.2 ⟨hyx, hyS⟩⟩)).isLt; omega⟩
    let g : Fin n → Fin n := fun z =>
      if hz : z.val < k then (pq.1.symm (eS.symm ⟨z.val, hz⟩)).1
      else if _ : z.val = k then x else (pq.2.symm (eR.symm ⟨z.val - (k + 1), by omega⟩)).1
    { toFun := f, invFun := g
      left_inv := fun y => by
        by_cases hyS : y ∈ S <;> [simp [f, g, hyS, (eS (pq.1 ⟨y, hyS⟩)).isLt];
          (by_cases hyx : y = x <;> [ (subst hyx; simp [f, g, hyS]);
            (have hyR := hmemR.2 ⟨hyx, hyS⟩; have := (eR (pq.2 ⟨y, hyR⟩)).isLt;
             simp [f, g, hyS, hyx, show ¬(k + 1 + (eR (pq.2 ⟨y, hyR⟩)).val < k) by omega,
               show k + 1 + (eR (pq.2 ⟨y, hyR⟩)).val ≠ k by omega])])]
      right_inv := fun z => by
        by_cases hz : z.val < k
        · ext; simp [f, g, hz, (pq.1.symm (eS.symm ⟨z.val, hz⟩)).2]
        · by_cases hzEq : z.val = k <;> [ (ext; simp [f, g, hzEq, hxnot]);
            (have hyM := (pq.2.symm (eR.symm ⟨z.val - (k + 1), by omega⟩)).2
             obtain ⟨hyx, hyS⟩ := hmemR.1 hyM; ext; simp only [f, g, hz, ↓reduceDIte, hzEq, hyS, hyx]
             have h1 : (eR (pq.2 ⟨_, hyM⟩)).val = z.val - (k + 1) := by simp
             omega)] }
  have hbefore : ∀ pq, beforeInPerm (toPerm pq) x = S := fun pq => by
    ext y; simp only [beforeInPerm, Finset.mem_filter, Finset.mem_univ, true_and]
    change (toPerm pq y).val < (toPerm pq x).val ↔ y ∈ S; rw [show (toPerm pq x).val = k by simp [toPerm, hxnot]]
    by_cases hyS : y ∈ S <;> [simp [toPerm, hyS, (eS (pq.1 ⟨y, hyS⟩)).isLt];
      (by_cases hyx : y = x <;> [ (subst hyx; simp [toPerm, hyS]);
        simpa [toPerm, hyS, hyx] using show ¬(k + 1 + (eR (pq.2 ⟨y, hmemR.2 ⟨hyx, hyS⟩⟩)).val < k) by omega])]
  have hinj : Function.Injective toPerm := fun pq1 pq2 h => by
    have hev : ∀ y, (toPerm pq1 y).val = (toPerm pq2 y).val :=
      fun y => congrArg (fun π : Equiv.Perm (Fin n) => (π y).val) h
    ext1 <;> apply Equiv.ext
    · rintro ⟨y, hyS⟩; have := hev y; dsimp only [toPerm, Equiv.coe_fn_mk] at this
      simp only [hyS, ↓reduceDIte] at this; exact eS.injective (Fin.ext this)
    · rintro ⟨y, hyR⟩; obtain ⟨hyx, hyS⟩ := hmemR.1 hyR; have := hev y; dsimp only [toPerm, Equiv.coe_fn_mk] at this
      simp only [hyS, ↓reduceDIte, hyx] at this; exact eR.injective (Fin.ext (by omega))
  have hsurj : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => beforeInPerm π x = S),
      ∃ pq, toPerm pq = π := fun π hπ => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hlt_iff : ∀ y, (π y).val < (π x).val ↔ y ∈ S := fun y => by
      simpa [beforeInPerm] using congrArg (fun T => y ∈ T) hπ
    have hpx : (π x).val = k := by
      have hsub : Finset.univ.filter (fun z : Fin n => z.val < (π x).val) = S.image π := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hz => ⟨π.symm z, (hlt_iff _).1 (by simpa using hz), by simp⟩,
          fun ⟨y, hyS, hyz⟩ => hyz ▸ (hlt_iff y).2 hyS⟩
      have hc1 : (Finset.univ.filter fun z : Fin n => z.val < (π x).val).card = (π x).val := by
        conv_rhs => rw [← Finset.card_range (π x).val]
        exact Finset.card_bij (fun z _ => z.val) (fun z hz => Finset.mem_range.2 (Finset.mem_filter.1 hz).2)
          (fun _ _ _ _ h => Fin.ext h) (fun i hi => ⟨⟨i, Nat.lt_trans (Finset.mem_range.1 hi) (π x).isLt⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hi⟩, rfl⟩)
      have := congrArg Finset.card hsub; rwa [hc1, Finset.card_image_of_injective S π.injective] at this
    have hgt : ∀ y ∈ R, k < (π y).val := fun y hy => by
      obtain ⟨hyx, hyS⟩ := hmemR.1 hy; have := mt (hlt_iff y).1 hyS
      have hne : (π y).val ≠ (π x).val := fun h => hyx (π.injective (Fin.ext h)); omega
    let p1 : Equiv.Perm {y // y ∈ S} :=
      { toFun := fun ⟨y, hy⟩ => eS.symm ⟨(π y).val, by rw [← hpx]; exact (hlt_iff y).2 hy⟩
        invFun := fun ⟨y, hy⟩ => ⟨π.symm ⟨(eS ⟨y, hy⟩).val, by have := (eS ⟨y, hy⟩).isLt; omega⟩,
          (hlt_iff _).1 (by simp [hpx, (eS ⟨y, hy⟩).isLt])⟩
        left_inv := fun ⟨y, hy⟩ => by ext; simp
        right_inv := fun ⟨y, hy⟩ => (Equiv.symm_apply_eq eS).2 (by ext; simp) }
    let p2 : Equiv.Perm {y // y ∈ R} :=
      { toFun := fun ⟨y, hy⟩ => eR.symm ⟨(π y).val - (k + 1), by have := hgt y hy; omega⟩
        invFun := fun ⟨y, hy⟩ => ⟨π.symm ⟨k + 1 + (eR ⟨y, hy⟩).val, by have := (eR ⟨y, hy⟩).isLt; omega⟩,
          hmemR.2 ⟨fun h => by have := congrArg (fun w => (π w).val) h; simp [hpx] at this; omega,
            fun h => by have := (hlt_iff _).2 h; simp [hpx] at this; omega⟩⟩
        left_inv := fun ⟨y, hy⟩ => Subtype.ext ((Equiv.symm_apply_eq π).2 (Fin.ext (by have := hgt y hy; simp; omega)))
        right_inv := fun ⟨y, hy⟩ => (Equiv.symm_apply_eq eR).2 (Fin.ext (by
          dsimp only; rw [Equiv.apply_symm_apply]; dsimp only; omega)) }
    refine ⟨(p1, p2), ?_⟩; ext y
    by_cases hyS : y ∈ S
    · simp [toPerm, hyS, p1]
    · by_cases hyx : y = x
      · subst hyx; simp [toPerm, hyS, hpx]
      · have hyR := hmemR.2 ⟨hyx, hyS⟩; have hlt := hgt y hyR
        dsimp only [toPerm, Equiv.coe_fn_mk]; simp only [hyS, ↓reduceDIte, hyx]
        have hf2 : (eR (p2 ⟨y, hyR⟩)).val = (π y).val - (k + 1) := by
          dsimp only [p2, Equiv.coe_fn_mk]; rw [Equiv.apply_symm_apply]
        rw [hf2]; omega
  have hcard_eq : (Finset.univ.filter fun π : Equiv.Perm (Fin n) => beforeInPerm π x = S).card =
      Fintype.card (Equiv.Perm {y // y ∈ S} × Equiv.Perm {y // y ∈ R}) := by
    symm; rw [← Finset.card_univ]
    exact Finset.card_bij (fun pq _ => toPerm pq) (fun pq _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, hbefore pq⟩)
      (fun _ _ _ _ h => hinj h) (fun π hπ => let ⟨pq, hpq⟩ := hsurj π hπ; ⟨pq, Finset.mem_univ _, hpq⟩)
  rw [hcard_eq, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hR_card]

/-- Equivalence between Equation (1) and Equation (2) (permutation-average formula) for any
expectation functional `φ : Finset (Fin n) → ℚ`. -/
theorem shap_eq_perm_avg_general {n : Nat} (φ : Finset (Fin n) → ℚ) (x : Fin n) :
    (∑ S ∈ (Finset.univ.erase x).powerset,
      shapWeight n S.card * (φ (insert x S) - φ S)) =
    (1 / (Nat.factorial n : ℚ)) *
      ∑ π : Equiv.Perm (Fin n), (φ (insert x (beforeInPerm π x)) - φ (beforeInPerm π x)) := by
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
    (t := (Finset.univ.erase x).powerset)
    (g := fun π => beforeInPerm π x)
    (fun π _ => Finset.mem_powerset.2 (beforeInPerm_subset_erase π x))
    (fun π => φ (insert x (beforeInPerm π x)) - φ (beforeInPerm π x))
  rw [← hfib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hSsub : S ⊆ Finset.univ.erase x := Finset.mem_powerset.1 hS
  have hcongr : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => beforeInPerm π x = S),
      φ (insert x (beforeInPerm π x)) - φ (beforeInPerm π x) = φ (insert x S) - φ S := by
    intro π hπ
    rw [(Finset.mem_filter.1 hπ).2]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
    card_perm_beforeInPerm_eq x S hSsub]
  unfold shapWeight
  push_cast
  ring

/-- Equation (2) permutation-average identity for `shapProd`. -/
theorem shapProd_eq_perm_avg {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (x : Fin n) :
    shapProd p M e x =
      (1 / (Nat.factorial n : ℚ)) * ∑ π : Equiv.Perm (Fin n),
        (condExpProd p M e (insert x (beforeInPerm π x)) -
         condExpProd p M e (beforeInPerm π x)) :=
  shap_eq_perm_avg_general (condExpProd p M e) x

/-- Equation (2) permutation-average identity for `shapDist`. -/
theorem shapDist_eq_perm_avg {n : Nat} (D : Entity n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (x : Fin n) :
    shapDist D M e x =
      (1 / (Nat.factorial n : ℚ)) * ∑ π : Equiv.Perm (Fin n),
        (condExpDist D M e (insert x (beforeInPerm π x)) -
         condExpDist D M e (beforeInPerm π x)) :=
  shap_eq_perm_avg_general (condExpDist D M e) x

/-- Equation (2) permutation-average identity for `shapUnif`. -/
theorem shapUnif_eq_perm_avg {n : Nat} (M : Entity n → Bool) (e : Entity n) (x : Fin n) :
    shapUnif M e x =
      (1 / (Nat.factorial n : ℚ)) * ∑ π : Equiv.Perm (Fin n),
        (condExpUnif M e (insert x (beforeInPerm π x)) -
         condExpUnif M e (beforeInPerm π x)) := by
  unfold shapUnif
  rw [shapProd_eq_perm_avg]
  refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
  rw [condExpProd_unif_eq, condExpProd_unif_eq]

/-- A Boolean classifier `M` is local to feature set `V` if its output depends only on `V`. -/
def LocalTo {n : Nat} (V : Finset (Fin n)) (M : Entity n → Bool) : Prop :=
  ∀ e₁ e₂ : Entity n, (∀ v ∈ V, e₁ v = e₂ v) → M e₁ = M e₂

/-- Constant `true` classifier has `condExpProd = 1`. -/
theorem condExpProd_const_true {n : Nat} (p : Fin n → ℚ) (e : Entity n) (S : Finset (Fin n)) :
    condExpProd p (fun _ => true) e S = 1 := by
  unfold condExpProd
  simp only [↓reduceIte, mul_one]
  exact sum_prodWeightOff_cw e S p

/-- Constant `false` classifier has `condExpProd = 0`. -/
theorem condExpProd_const_false {n : Nat} (p : Fin n → ℚ) (e : Entity n) (S : Finset (Fin n)) :
    condExpProd p (fun _ => false) e S = 0 := by
  unfold condExpProd
  simp

/-- Negation flips conditional expectation: `φ_{Π_p}(¬M, e, S) = 1 - φ_{Π_p}(M, e, S)`. -/
theorem condExpProd_not {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (S : Finset (Fin n)) :
    condExpProd p (fun e' => !M e') e S = 1 - condExpProd p M e S := by
  unfold condExpProd
  have h1 : ∑ e' ∈ cw e S, prodWeightOff S p e' = 1 := sum_prodWeightOff_cw e S p
  have hsplit : ∀ e' ∈ cw e S,
      prodWeightOff S p e' * (if (!M e') = true then (1 : ℚ) else 0) =
        prodWeightOff S p e' - prodWeightOff S p e' * (if M e' = true then 1 else 0) := by
    intro e' _
    cases M e' <;> simp
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, h1]

/-- Deterministic disjunction adds conditional expectations: if `M₁` and `M₂` are mutually
exclusive, `φ_{Π_p}(M₁ ∨ M₂, e, S) = φ_{Π_p}(M₁, e, S) + φ_{Π_p}(M₂, e, S)`. -/
theorem condExpProd_disjoint_or {n : Nat} (p : Fin n → ℚ) (M₁ M₂ : Entity n → Bool)
    (hdisj : ∀ e' : Entity n, ¬(M₁ e' = true ∧ M₂ e' = true)) (e : Entity n)
    (S : Finset (Fin n)) :
    condExpProd p (fun e' => M₁ e' || M₂ e') e S =
      condExpProd p M₁ e S + condExpProd p M₂ e S := by
  unfold condExpProd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  have hnot := hdisj e'
  cases h1 : M₁ e' <;> cases h2 : M₂ e' <;> simp_all

/-- Helper: split a conditional expectation sum on `cw e S` along `e' x = b` (`x ∉ S`). -/
private theorem condExpProd_filter_update {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool)
    (e : Entity n) (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) (b : Bool) :
    ∑ e' ∈ ((cw e S).filter fun e' => e' x = b),
      prodWeightOff S p e' * (if M e' = true then (1 : ℚ) else 0) =
    (if b then p x else 1 - p x) *
      condExpProd p (fun e' => M (Function.update e' x b)) e (insert x S) := by
  let bij : Entity n → Entity n := fun e' => Function.update e' x (e x)
  have hwt : ∀ e' ∈ ((cw e S).filter fun e' => e' x = b),
      prodWeightOff S p e' = (if b then p x else 1 - p x) * prodWeightOff (insert x S) p (bij e') := fun e' he' => by
    simp only [Finset.mem_filter] at he'
    have hsd : insert x (Finset.univ \ insert x S) = Finset.univ \ S := by
      ext y; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hyx : y = x
      · subst hyx; simp [hx]
      · by_cases hyS : y ∈ S <;> simp [hyx, hyS]
    unfold prodWeightOff; rw [← hsd, Finset.prod_insert (by simp), he'.2]
    exact congrArg _ (Finset.prod_congr rfl fun y hy => by simp [bij, show y ≠ x from fun h => by simp [h] at hy])
  have hM : ∀ e' ∈ ((cw e S).filter fun e' => e' x = b), M e' = M (Function.update (bij e') x b) := fun e' he' => by
    simp only [Finset.mem_filter] at he'; congr 1; funext y; by_cases hy : y = x <;> simp [bij, hy, he'.2]
  have hsum_eq : ∑ e' ∈ ((cw e S).filter fun e' => e' x = b),
      prodWeightOff (insert x S) p (bij e') * (if M (Function.update (bij e') x b) = true then (1 : ℚ) else 0) =
      condExpProd p (fun e' => M (Function.update e' x b)) e (insert x S) := by
    unfold condExpProd; refine Finset.sum_bij (fun e' _ => bij e') ?_ ?_ ?_ (fun _ _ => rfl)
    · intro e' he'; simp only [Finset.mem_filter, mem_cw] at he' ⊢; intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hyS
      · simp [bij]
      · simp [bij, show y ≠ x from fun h => hx (h ▸ hyS), he'.1 y hyS]
    · intro a ha b' hb' hab; simp only [Finset.mem_filter] at ha hb'; ext y
      by_cases hy : y = x
      · subst hy; exact ha.2.trans hb'.2.symm
      · simpa [bij, hy] using congrFun hab y
    · intro e'' he''; refine ⟨Function.update e'' x b, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_cw] at he'' ⊢
        exact ⟨fun y hy => by
          simp [show y ≠ x from fun h => hx (h ▸ hy), he'' y (Finset.mem_insert_of_mem hy)], by simp⟩
      · ext y; by_cases hyx : y = x
        · rw [hyx]; simp only [mem_cw] at he''; simp [bij, he'' x (Finset.mem_insert_self x S)]
        · simp [bij, hyx]
  calc ∑ e' ∈ ((cw e S).filter fun e' => e' x = b), prodWeightOff S p e' * (if M e' = true then (1 : ℚ) else 0)
      = ∑ e' ∈ ((cw e S).filter fun e' => e' x = b), (if b then p x else 1 - p x) *
          (prodWeightOff (insert x S) p (bij e') *
            (if M (Function.update (bij e') x b) = true then (1 : ℚ) else 0)) :=
        Finset.sum_congr rfl fun e' he' => by rw [hwt e' he', hM e' he', mul_assoc]
    _ = (if b then p x else 1 - p x) * condExpProd p (fun e' => M (Function.update e' x b)) e (insert x S) := by
        rw [← Finset.mul_sum, hsum_eq]

/-- Dropping a variable `v ∉ V` from `S` leaves `condExpProd p M e S` unchanged. -/
theorem condExpProd_local_erase {n : Nat} {V : Finset (Fin n)} {M : Entity n → Bool}
    (hloc : LocalTo V M) (p : Fin n → ℚ) (e : Entity n) (S : Finset (Fin n))
    {v : Fin n} (hv : v ∉ V) :
    condExpProd p M e S = condExpProd p M e (S.erase v) := by
  by_cases hvS : v ∈ S
  · have hS : insert v (S.erase v) = S := Finset.insert_erase hvS
    have hsplit : cw e (S.erase v) =
        ((cw e (S.erase v)).filter fun e' => e' v = true) ∪
        ((cw e (S.erase v)).filter fun e' => e' v = false) := by
      ext e'; simp only [Finset.mem_union, Finset.mem_filter]; cases e' v <;> simp
    have hdisj : Disjoint ((cw e (S.erase v)).filter fun e' => e' v = true)
        ((cw e (S.erase v)).filter fun e' => e' v = false) := by
      rw [Finset.disjoint_left]; intro e' h1 h2
      simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
    have hM_upd : ∀ b e', M (Function.update e' v b) = M e' := fun b e' =>
      hloc _ e' fun y hy => Function.update_of_ne (fun (h : y = v) => hv (h ▸ hy)) ..
    have hbr : ∀ b, condExpProd p (fun e' => M (Function.update e' v b)) e (insert v (S.erase v)) =
        condExpProd p M e S := fun b => by rw [hS]; simp_rw [hM_upd b]
    conv_rhs =>
      rw [condExpProd, hsplit, Finset.sum_union hdisj,
        condExpProd_filter_update p M e (S.erase v) (Finset.notMem_erase v S) true,
        condExpProd_filter_update p M e (S.erase v) (Finset.notMem_erase v S) false,
        hbr true, hbr false]
    simp only [↓reduceIte, Bool.false_eq_true]; ring
  · rw [Finset.erase_eq_of_notMem hvS]

/-- Iterated locality: `condExpProd p M e S = condExpProd p M e (S ∩ V)` when `M` is `V`-local. -/
theorem condExpProd_local_inter {n : Nat} {V : Finset (Fin n)} {M : Entity n → Bool}
    (hloc : LocalTo V M) (p : Fin n → ℚ) (e : Entity n) (S : Finset (Fin n)) :
    condExpProd p M e S = condExpProd p M e (S ∩ V) := by
  have haux : ∀ (T : Finset (Fin n)) (S' : Finset (Fin n)),
      (∀ v ∈ T, v ∉ V) → condExpProd p M e S' = condExpProd p M e (S' \ T) := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro S' _; simp
    | @insert a T ha ih =>
      intro S' hnot
      have haV : a ∉ V := hnot a (Finset.mem_insert_self a T)
      have hTV : ∀ v ∈ T, v ∉ V := fun v hv => hnot v (Finset.mem_insert_of_mem hv)
      rw [condExpProd_local_erase hloc p e S' haV, ih (S'.erase a) hTV]
      congr 1; ext y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
  rw [haux (S \ V) S (fun v hv => (Finset.mem_sdiff.1 hv).2)]
  congr 1; ext v; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- Conditional expectation of a `V`-local classifier depends only on `e` on `S ∩ V`. -/
theorem condExpProd_eq_of_agree_on_inter {n : Nat} {V : Finset (Fin n)} {M : Entity n → Bool}
    (hloc : LocalTo V M) (p : Fin n → ℚ) (e₁ e₂ : Entity n) (S : Finset (Fin n))
    (hagree : ∀ v ∈ S ∩ V, e₁ v = e₂ v) :
    condExpProd p M e₁ S = condExpProd p M e₂ S := by
  rw [condExpProd_local_inter hloc p e₁ S, condExpProd_local_inter hloc p e₂ S]
  unfold condExpProd
  have hcw : cw e₁ (S ∩ V) = cw e₂ (S ∩ V) := by
    ext e'; simp only [mem_cw]
    exact ⟨fun h v hv => (h v hv).trans (hagree v hv),
      fun h v hv => (h v hv).trans (hagree v hv).symm⟩
  rw [hcw]

/-- Equivalence splitting assignments on a disjoint union `C = A ∪ B` into pairs on `A` and `B`. -/
private def unionBoolEquiv {n : Nat} {A B C : Finset (Fin n)} (hC : C = A ∪ B)
    (hdisj : Disjoint A B) :
    (({y // y ∈ A} → Bool) × ({y // y ∈ B} → Bool)) ≃ ({y // y ∈ C} → Bool) where
  toFun := fun ⟨fA, fB⟩ ⟨y, hy⟩ =>
    if hA : y ∈ A then fA ⟨y, hA⟩
    else fB ⟨y, (Finset.mem_union.1 (hC ▸ hy)).resolve_left hA⟩
  invFun := fun f =>
    (fun ⟨y, hy⟩ => f ⟨y, hC.symm ▸ Finset.mem_union_left B hy⟩,
     fun ⟨y, hy⟩ => f ⟨y, hC.symm ▸ Finset.mem_union_right A hy⟩)
  left_inv := fun ⟨fA, fB⟩ => by
    ext ⟨y, hy⟩
    · simp [hy]
    · simp [Finset.disjoint_right.1 hdisj hy]
  right_inv := fun f => funext fun ⟨y, hy⟩ => by by_cases hA : y ∈ A <;> simp [hA]

/-- Product-weight factorization over `unionBoolEquiv` (`C = A ∪ B` disjoint). -/
private theorem prod_unionBoolEquiv {n : Nat} {A B C : Finset (Fin n)} (hC : C = A ∪ B)
    (hdisj : Disjoint A B) (p : Fin n → ℚ)
    (fA : {y // y ∈ A} → Bool) (fB : {y // y ∈ B} → Bool) :
    (∏ y : {y // y ∈ C}, if unionBoolEquiv hC hdisj (fA, fB) y then p y.1 else 1 - p y.1) =
      (∏ y : {y // y ∈ A}, if fA y then p y.1 else 1 - p y.1) *
      (∏ y : {y // y ∈ B}, if fB y then p y.1 else 1 - p y.1) := by
  let gFn : Fin n → ℚ := fun x =>
    if hx : x ∈ C then (if unionBoolEquiv hC hdisj (fA, fB) ⟨x, hx⟩ then p x else 1 - p x) else 0
  have hL : (∏ y : {y // y ∈ C}, if unionBoolEquiv hC hdisj (fA, fB) y then p y.1 else 1 - p y.1) =
      ∏ x ∈ C, gFn x := by
    rw [← Finset.prod_coe_sort C]; exact Finset.prod_congr rfl fun ⟨y, hy⟩ _ => by simp [gFn, hy]
  rw [hL, hC, Finset.prod_union hdisj]
  congr 1
  · rw [← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl fun ⟨y, hy⟩ _ => ?_
    simp [gFn, hC ▸ Finset.mem_union_left B hy, unionBoolEquiv, hy]
  · rw [← Finset.prod_coe_sort B]
    refine Finset.prod_congr rfl fun ⟨y, hy⟩ _ => ?_
    simp [gFn, hC ▸ Finset.mem_union_right A hy, unionBoolEquiv, Finset.disjoint_right.1 hdisj hy]

/-- Restricted expectation formula: for `S ⊆ V` and `LocalTo V M`, `condExpProd p M e S`
averages only over features in `V \ S`. -/
theorem condExpProd_restricted {n : Nat} {V S : Finset (Fin n)} {M : Entity n → Bool}
    (hSV : S ⊆ V) (hloc : LocalTo V M) (p : Fin n → ℚ) (e : Entity n) :
    condExpProd p M e S =
      ∑ f : {y // y ∈ V \ S} → Bool,
        (∏ y : {y // y ∈ V \ S}, if f y then p y.1 else 1 - p y.1) *
        (if M (fun y => if hy : y ∈ V \ S then f ⟨y, hy⟩ else e y) then 1 else 0) := by
  let O := V \ S; let R := Finset.univ \ V
  have hOR : Finset.univ \ S = O ∪ R := by
    ext y; simp only [O, R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun h => by by_cases hyV : y ∈ V <;> [exact Or.inl ⟨hyV, h⟩; exact Or.inr hyV],
      fun h => h.elim And.right fun hnr hs => hnr (hSV hs)⟩
  have hdisj : Disjoint O R :=
    Finset.disjoint_left.2 fun y hyO hyR => (Finset.mem_sdiff.1 hyR).2 (Finset.mem_sdiff.1 hyO).1
  let eqv := unionBoolEquiv hOR hdisj
  unfold condExpProd; rw [sum_cw_eq_sum_off, ← Equiv.sum_comp eqv]; simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun fO _ => ?_
  have hfac : ∀ fR : {y // y ∈ R} → Bool,
      prodWeightOff S p (fun y => if hy : y ∈ Finset.univ \ S then eqv (fO, fR) ⟨y, hy⟩ else e y) *
        (if M (fun y => if hy : y ∈ Finset.univ \ S then eqv (fO, fR) ⟨y, hy⟩ else e y) then 1 else 0) =
      ((∏ y : {y // y ∈ O}, if fO y then p y.1 else 1 - p y.1) *
       (if M (fun y => if hy : y ∈ O then fO ⟨y, hy⟩ else e y) then 1 else 0)) *
      (∏ y : {y // y ∈ R}, if fR y then p y.1 else 1 - p y.1) := fun fR => by
    have hw : prodWeightOff S p (fun y => if hy : y ∈ Finset.univ \ S then eqv (fO, fR) ⟨y, hy⟩ else e y) =
        (∏ y : {y // y ∈ O}, if fO y then p y.1 else 1 - p y.1) *
        (∏ y : {y // y ∈ R}, if fR y then p y.1 else 1 - p y.1) := by
      rw [← prod_unionBoolEquiv hOR hdisj p fO fR, prodWeightOff, ← Finset.prod_coe_sort (Finset.univ \ S)]
      exact Finset.prod_congr rfl fun ⟨y, hy⟩ _ => by dsimp only; simp [eqv, hy]
    have hm : M (fun y => if hy : y ∈ Finset.univ \ S then eqv (fO, fR) ⟨y, hy⟩ else e y) =
        M (fun y => if hy : y ∈ O then fO ⟨y, hy⟩ else e y) := hloc _ _ fun y hyV => by
      by_cases hyO : y ∈ O
      · simp [hOR ▸ Finset.mem_union_left R hyO, eqv, unionBoolEquiv, hyO]
      · have hy' : y ∉ Finset.univ \ S := fun h =>
          (Finset.mem_union.1 (hOR ▸ h)).elim hyO fun h2 => (Finset.mem_sdiff.1 h2).2 hyV
        simp [hy', hyO]
    rw [hw, hm]; ring
  simp_rw [hfac, ← Finset.mul_sum, sum_prod_bool_eq_one R p, mul_one]; rfl

/-- Independence factorization for conjunction over disjoint supports `V₁` and `V₂`:
`φ_{Π_p}(M₁ ∧ M₂, e, S) = φ_{Π_p}(M₁, e, S ∩ V₁) * φ_{Π_p}(M₂, e, S ∩ V₂)`. -/
theorem condExpProd_indep_and {n : Nat} {V₁ V₂ : Finset (Fin n)} {M₁ M₂ : Entity n → Bool}
    (hloc₁ : LocalTo V₁ M₁) (hloc₂ : LocalTo V₂ M₂) (hdisj : Disjoint V₁ V₂)
    (p : Fin n → ℚ) (e : Entity n) (S : Finset (Fin n)) :
    condExpProd p (fun e' => M₁ e' && M₂ e') e S =
      condExpProd p M₁ e (S ∩ V₁) * condExpProd p M₂ e (S ∩ V₂) := by
  have hloc12 : LocalTo (V₁ ∪ V₂) (fun e' => M₁ e' && M₂ e') := fun e₁ e₂ ha => by
    dsimp only; rw [hloc₁ e₁ e₂ (fun v hv => ha v (Finset.mem_union_left V₂ hv)),
      hloc₂ e₁ e₂ (fun v hv => ha v (Finset.mem_union_right V₁ hv))]
  rw [condExpProd_local_inter hloc12 p e S,
    condExpProd_restricted (Finset.inter_subset_right : S ∩ (V₁ ∪ V₂) ⊆ V₁ ∪ V₂) hloc12 p e,
    condExpProd_restricted (Finset.inter_subset_right : S ∩ V₁ ⊆ V₁) hloc₁ p e,
    condExpProd_restricted (Finset.inter_subset_right : S ∩ V₂ ⊆ V₂) hloc₂ p e]
  let O₁ := V₁ \ (S ∩ V₁); let O₂ := V₂ \ (S ∩ V₂); let O₁₂ := (V₁ ∪ V₂) \ (S ∩ (V₁ ∪ V₂))
  have hO : O₁₂ = O₁ ∪ O₂ := by
    ext y; simp only [O₁₂, O₁, O₂, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]; tauto
  have hdisjO : Disjoint O₁ O₂ := hdisj.mono Finset.sdiff_subset Finset.sdiff_subset
  let prodEquiv := unionBoolEquiv hO hdisjO
  rw [← Equiv.sum_comp prodEquiv, Fintype.sum_prod_type]
  have hterm : ∀ f1 f2,
      (∏ y : {y // y ∈ O₁₂}, if prodEquiv (f1, f2) y then p y.1 else 1 - p y.1) *
        (if M₁ (fun y => if hy : y ∈ O₁₂ then prodEquiv (f1, f2) ⟨y, hy⟩ else e y) &&
            M₂ (fun y => if hy : y ∈ O₁₂ then prodEquiv (f1, f2) ⟨y, hy⟩ else e y) then (1 : ℚ) else 0) =
      ((∏ y : {y // y ∈ O₁}, if f1 y then p y.1 else 1 - p y.1) *
        (if M₁ (fun y => if hy : y ∈ O₁ then f1 ⟨y, hy⟩ else e y) then 1 else 0)) *
      ((∏ y : {y // y ∈ O₂}, if f2 y then p y.1 else 1 - p y.1) *
        (if M₂ (fun y => if hy : y ∈ O₂ then f2 ⟨y, hy⟩ else e y) then 1 else 0)) := fun f1 f2 => by
    have hm1 : M₁ (fun y => if hy : y ∈ O₁₂ then prodEquiv (f1, f2) ⟨y, hy⟩ else e y) =
        M₁ (fun y => if hy : y ∈ O₁ then f1 ⟨y, hy⟩ else e y) := hloc₁ _ _ fun y hy1 => by
      by_cases h1 : y ∈ O₁
      · simp [hO ▸ Finset.mem_union_left O₂ h1, prodEquiv, unionBoolEquiv, h1]
      · have hy' : y ∉ O₁₂ := fun h =>
          (Finset.mem_union.1 (hO ▸ h)).elim h1 fun hb => Finset.disjoint_left.1 hdisj hy1 (Finset.mem_sdiff.1 hb).1
        simp [hy', h1]
    have hm2 : M₂ (fun y => if hy : y ∈ O₁₂ then prodEquiv (f1, f2) ⟨y, hy⟩ else e y) =
        M₂ (fun y => if hy : y ∈ O₂ then f2 ⟨y, hy⟩ else e y) := hloc₂ _ _ fun y hy2 => by
      by_cases h2 : y ∈ O₂
      · simp [hO ▸ Finset.mem_union_right O₁ h2, prodEquiv, unionBoolEquiv, Finset.disjoint_right.1 hdisjO h2, h2]
      · have hy' : y ∉ O₁₂ := fun h => (Finset.mem_union.1 (hO ▸ h)).elim
          (fun ha => Finset.disjoint_left.1 hdisj (Finset.mem_sdiff.1 ha).1 hy2) h2
        simp [hy', h2]
    rw [prod_unionBoolEquiv hO hdisjO p f1 f2, hm1, hm2]
    cases M₁ (fun y => if hy : y ∈ O₁ then f1 ⟨y, hy⟩ else e y) <;>
      cases M₂ (fun y => if hy : y ∈ O₂ then f2 ⟨y, hy⟩ else e y) <;> simp
  refine (Finset.sum_congr rfl fun f1 _ => Finset.sum_congr rfl fun f2 _ => hterm f1 f2).trans ?_
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-- Splitting `condExpProd p M e S` along a variable `x ∉ S` (Equation 5):
`φ_{Π_p}(M, e, S) = p(x) φ_{Π_p}(M_{+x}, e, S) + (1 - p(x)) φ_{Π_p}(M_{-x}, e, S)`. -/
theorem condExpProd_split_var {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    condExpProd p M e S =
      p x * condExpProd p (fun e' => M (Function.update e' x true)) e S +
      (1 - p x) * condExpProd p (fun e' => M (Function.update e' x false)) e S := by
  have hL : ∀ b : Bool, condExpProd p (fun e' => M (Function.update e' x b)) e S =
      condExpProd p (fun e' => M (Function.update e' x b)) e (insert x S) := fun b => by
    have hloc : LocalTo (Finset.univ.erase x) (fun e' => M (Function.update e' x b)) := fun e1 e2 ha => by
      dsimp only; congr 1; funext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy, ha y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)]
    have h1 := condExpProd_local_erase hloc p e (insert x S) (Finset.notMem_erase x _)
    rw [Finset.erase_insert hx] at h1; exact h1.symm
  have hsplit : cw e S = (cw e S |>.filter fun e' => e' x = true) ∪ (cw e S |>.filter fun e' => e' x = false) := by
    ext e'; simp only [Finset.mem_union, Finset.mem_filter]; cases e' x <;> simp
  have hdisj : Disjoint (cw e S |>.filter fun e' => e' x = true) (cw e S |>.filter fun e' => e' x = false) :=
    Finset.disjoint_left.2 fun e' h1 h2 => by
      simp only [Finset.mem_filter] at h1 h2; exact absurd (h1.2.symm.trans h2.2) (by decide)
  rw [hL true, hL false]; unfold condExpProd
  rw [hsplit, Finset.sum_union hdisj, condExpProd_filter_update p M e S hx true,
    condExpProd_filter_update p M e S hx false]
  simp only [↓reduceIte, Bool.false_eq_true]; rfl

/-- Conditioning a classifier on `x ↦ e(x)` equals `Function.update e' x (e x)` inside `cw`. -/
theorem condExpProd_insert_self {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (S : Finset (Fin n)) (x : Fin n) (hx : x ∉ S) :
    condExpProd p M e (insert x S) =
      condExpProd p (fun e' => M (Function.update e' x (e x))) e S := by
  have hloc : LocalTo (Finset.univ.erase x) (fun e' => M (Function.update e' x (e x))) := by
    intro e1 e2 hagree; dsimp only; congr 1; funext y
    by_cases hy : y = x
    · subst hy; simp
    · simp [hy, hagree y (Finset.mem_erase.2 ⟨hy, Finset.mem_univ y⟩)]
  have h1 := condExpProd_local_erase hloc p e (insert x S) (Finset.notMem_erase x _)
  rw [Finset.erase_insert hx] at h1
  rw [← h1]
  unfold condExpProd
  refine Finset.sum_congr rfl fun e' he' => ?_
  have hex : e' x = e x := (mem_cw.1 he') x (Finset.mem_insert_self x S)
  have hupd : Function.update e' x (e x) = e' := by
    funext y; by_cases hy : y = x <;> simp [hy, hex]
  change prodWeightOff (insert x S) p e' * (if M e' = true then 1 else 0) =
    prodWeightOff (insert x S) p e' * (if M (Function.update e' x (e x)) = true then 1 else 0)
  rw [hupd]

/-- Combined marginal-difference identity (`Diff_k` integrand): for `S ⊆ univ \ {x}`,
`φ_{Π_p}(M, e, S ∪ {x}) - φ_{Π_p}(M, e, S) = (e(x) - p(x)) * (φ(M_{+x}, e, S) - φ(M_{-x}, e, S))`. -/
theorem condExpProd_diff_eq {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    condExpProd p M e (insert x S) - condExpProd p M e S =
      ((if e x then (1 : ℚ) else 0) - p x) *
        (condExpProd p (fun e' => M (Function.update e' x true)) e S -
         condExpProd p (fun e' => M (Function.update e' x false)) e S) := by
  rw [condExpProd_insert_self p M e S x hx, condExpProd_split_var p M e S hx]
  cases e x <;> simp <;> ring

/-! ## Section 2: Deterministic & Decomposable Boolean Circuits (`DetDecompCircuit`) -/

/-- A single gate in a general Boolean circuit DAG over `Fin n` (with internal negation gates):
constant gate `const b`, input variable gate `var v`, unary negation gate `notGate c`,
or unbounded fan-in conjunction `andGate kids` / disjunction `orGate kids`. -/
inductive CircuitNode (n : Nat) where
  | const (b : Bool)
  | var (v : Fin n)
  | notGate (c : Nat)
  | andGate (kids : List Nat)
  | orGate (kids : List Nat)
  deriving DecidableEq, Repr

/-- Number of incoming wires (fan-in) of a `CircuitNode`. -/
def CircuitNode.arity {n : Nat} : CircuitNode n → Nat
  | .const _ => 0
  | .var _ => 0
  | .notGate _ => 1
  | .andGate kids => kids.length
  | .orGate kids => kids.length

/-- List of input gate indices of a `CircuitNode`. -/
def CircuitNode.children {n : Nat} : CircuitNode n → List Nat
  | .const _ => []
  | .var _ => []
  | .notGate c => [c]
  | .andGate kids => kids
  | .orGate kids => kids

/-- A topologically ordered Boolean circuit DAG over `n` Boolean features. -/
structure Circuit (n : Nat) where
  -- Table of circuit gates in topological order.
  nodes : List (CircuitNode n)
  -- Index of the designated output gate in `nodes`.
  root : Nat
  deriving DecidableEq, Repr

/-- Gate count of a `Circuit`. -/
def Circuit.size {n : Nat} (C : Circuit n) : Nat :=
  C.nodes.length

/-- Edge count (wire count `|C|`) of a `Circuit`. -/
def Circuit.edgeSize {n : Nat} (C : Circuit n) : Nat :=
  (C.nodes.map CircuitNode.arity).sum

/-- Topological well-formedness of a `Circuit` DAG (`c < i` for every child `c` of gate `i`). -/
def Circuit.WellFormed {n : Nat} (C : Circuit n) : Prop :=
  C.root < C.nodes.length ∧
  ∀ i : Nat, ∀ nd : CircuitNode n, C.nodes[i]? = some nd →
    ∀ c ∈ nd.children, c < i

/-- Total bottom-up Boolean evaluation of gate `i` in `nodes` under entity `e`. -/
def Circuit.evalAt {n : Nat} (nodes : List (CircuitNode n)) (e : Entity n) (i : Nat) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.var v) => e v
  | some (.notGate c) => if _h : c < i then !Circuit.evalAt nodes e c else false
  | some (.andGate kids) =>
      kids.all fun c => if _h : c < i then Circuit.evalAt nodes e c else false
  | some (.orGate kids) =>
      kids.any fun c => if _h : c < i then Circuit.evalAt nodes e c else false
termination_by i

/-- Boolean classifier computed by `C` at its output gate. -/
def Circuit.eval {n : Nat} (C : Circuit n) (e : Entity n) : Bool :=
  Circuit.evalAt C.nodes e C.root

/-- Exact evaluation equation for a `const` gate. -/
theorem Circuit.evalAt_const {n : Nat} (nodes : List (CircuitNode n)) (e : Entity n) {i : Nat}
    {b : Bool} (h : nodes[i]? = some (.const b)) :
    Circuit.evalAt nodes e i = b := by
  rw [Circuit.evalAt, h]

/-- Exact evaluation equation for a `var` gate. -/
theorem Circuit.evalAt_var {n : Nat} (nodes : List (CircuitNode n)) (e : Entity n) {i : Nat}
    {v : Fin n} (h : nodes[i]? = some (.var v)) :
    Circuit.evalAt nodes e i = e v := by
  rw [Circuit.evalAt, h]

/-- Exact evaluation equation for a well-formed `notGate`. -/
theorem Circuit.evalAt_notGate {n : Nat} (nodes : List (CircuitNode n)) (e : Entity n) {i c : Nat}
    (h : nodes[i]? = some (.notGate c)) (hlt : c < i) :
    Circuit.evalAt nodes e i = !Circuit.evalAt nodes e c := by
  rw [Circuit.evalAt, h]
  simp [hlt]

/-- Local elementwise congruence helper for `List.all`. -/
theorem circList_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Local elementwise congruence helper for `List.any`. -/
theorem circList_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ a ∈ l, p a = q a) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (List.mem_cons_self ..),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Exact evaluation equation for a well-formed `andGate`. -/
theorem Circuit.evalAt_andGate {n : Nat} {nodes : List (CircuitNode n)} {e : Entity n}
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.andGate kids))
    (hlt : ∀ c ∈ kids, c < i) :
    Circuit.evalAt nodes e i = kids.all (Circuit.evalAt nodes e) := by
  rw [Circuit.evalAt, h]
  exact circList_all_congr fun c hc => by simp [hlt c hc]

/-- Exact evaluation equation for a well-formed `orGate`. -/
theorem Circuit.evalAt_orGate {n : Nat} {nodes : List (CircuitNode n)} {e : Entity n}
    {i : Nat} {kids : List Nat} (h : nodes[i]? = some (.orGate kids))
    (hlt : ∀ c ∈ kids, c < i) :
    Circuit.evalAt nodes e i = kids.any (Circuit.evalAt nodes e) := by
  rw [Circuit.evalAt, h]
  exact circList_any_congr fun c hc => by simp [hlt c hc]

/-- Syntactic variable support `var(g)` of gate `i` in `nodes`. -/
def Circuit.varsAt {n : Nat} (nodes : List (CircuitNode n)) (i : Nat) : Finset (Fin n) :=
  match nodes[i]? with
  | none => ∅
  | some (.const _) => ∅
  | some (.var v) => {v}
  | some (.notGate c) => if _h : c < i then Circuit.varsAt nodes c else ∅
  | some (.andGate kids) =>
      unionFinsets kids fun c => if _h : c < i then Circuit.varsAt nodes c else ∅
  | some (.orGate kids) =>
      unionFinsets kids fun c => if _h : c < i then Circuit.varsAt nodes c else ∅
termination_by i

/-- Syntactic variable support of a circuit at its output gate. -/
def Circuit.vars {n : Nat} (C : Circuit n) : Finset (Fin n) :=
  Circuit.varsAt C.nodes C.root

/-- Exact `varsAt` equation for a `const` gate. -/
theorem Circuit.varsAt_const {n : Nat} (nodes : List (CircuitNode n)) {i : Nat} {b : Bool}
    (h : nodes[i]? = some (.const b)) : Circuit.varsAt nodes i = ∅ := by
  rw [Circuit.varsAt, h]

/-- Exact `varsAt` equation for a `var` gate. -/
theorem Circuit.varsAt_var {n : Nat} (nodes : List (CircuitNode n)) {i : Nat} {v : Fin n}
    (h : nodes[i]? = some (.var v)) : Circuit.varsAt nodes i = {v} := by
  rw [Circuit.varsAt, h]

/-- Exact `varsAt` equation for a well-formed `notGate`. -/
theorem Circuit.varsAt_notGate {n : Nat} (nodes : List (CircuitNode n)) {i c : Nat}
    (h : nodes[i]? = some (.notGate c)) (hlt : c < i) :
    Circuit.varsAt nodes i = Circuit.varsAt nodes c := by
  rw [Circuit.varsAt, h]
  simp [hlt]

/-- Exact `varsAt` equation for a well-formed `andGate`. -/
theorem Circuit.varsAt_andGate {n : Nat} {nodes : List (CircuitNode n)} {i : Nat}
    {kids : List Nat} (h : nodes[i]? = some (.andGate kids)) (hlt : ∀ c ∈ kids, c < i) :
    Circuit.varsAt nodes i = unionFinsets kids (Circuit.varsAt nodes) := by
  rw [Circuit.varsAt, h]
  exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Exact `varsAt` equation for a well-formed `orGate`. -/
theorem Circuit.varsAt_orGate {n : Nat} {nodes : List (CircuitNode n)} {i : Nat}
    {kids : List Nat} (h : nodes[i]? = some (.orGate kids)) (hlt : ∀ c ∈ kids, c < i) :
    Circuit.varsAt nodes i = unionFinsets kids (Circuit.varsAt nodes) := by
  rw [Circuit.varsAt, h]
  exact unionFinsets_congr fun c hc => by simp [hlt c hc]

/-- Gate evaluation depends only on features in `Circuit.varsAt nodes i`. -/
theorem Circuit.evalAt_local {n : Nat} (nodes : List (CircuitNode n)) (i : Nat) :
    LocalTo (Circuit.varsAt nodes i) (fun e => Circuit.evalAt nodes e i) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro e₁ e₂ hagree; dsimp only
    cases hnd : nodes[i]? with
    | none =>
      conv_lhs => rw [Circuit.evalAt, hnd]
      conv_rhs => rw [Circuit.evalAt, hnd]
    | some nd =>
      cases nd with
      | const b => rw [Circuit.evalAt_const nodes e₁ hnd, Circuit.evalAt_const nodes e₂ hnd]
      | var v =>
        rw [Circuit.evalAt_var nodes e₁ hnd, Circuit.evalAt_var nodes e₂ hnd]
        exact hagree v (by rw [Circuit.varsAt_var nodes hnd]; simp)
      | notGate c =>
        by_cases hci : c < i
        · rw [Circuit.evalAt_notGate nodes e₁ hnd hci, Circuit.evalAt_notGate nodes e₂ hnd hci]
          exact congrArg _ (ih c hci e₁ e₂ fun v hv => hagree v (by rwa [Circuit.varsAt_notGate nodes hnd hci]))
        · conv_lhs => rw [Circuit.evalAt, hnd]; simp [hci]
          conv_rhs => rw [Circuit.evalAt, hnd]; simp [hci]
      | andGate kids =>
        conv_lhs => rw [Circuit.evalAt, hnd]
        conv_rhs => rw [Circuit.evalAt, hnd]
        exact circList_all_congr fun c hc => by
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte]
            exact ih c hci e₁ e₂ fun v hv => hagree v
              (by rw [Circuit.varsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hv]⟩)
          · simp [hci]
      | orGate kids =>
        conv_lhs => rw [Circuit.evalAt, hnd]
        conv_rhs => rw [Circuit.evalAt, hnd]
        exact circList_any_congr fun c hc => by
          by_cases hci : c < i
          · simp only [hci, ↓reduceDIte]
            exact ih c hci e₁ e₂ fun v hv => hagree v
              (by rw [Circuit.varsAt, hnd, mem_unionFinsets]; exact ⟨c, hc, by simp [hci, hv]⟩)
          · simp [hci]

/-- **Decomposability:** at every `andGate kids`, distinct input positions have disjoint
syntactic variable sets `Circuit.varsAt`. -/
def Circuit.IsDecomposable {n : Nat} (C : Circuit n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, C.nodes[i]? = some (.andGate kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (Circuit.varsAt C.nodes kids[p]) (Circuit.varsAt C.nodes kids[q])

/-- **Determinism:** at every `orGate kids`, distinct input positions cannot both evaluate to
`true` on the same entity. -/
def Circuit.IsDeterministic {n : Nat} (C : Circuit n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, C.nodes[i]? = some (.orGate kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      ∀ e : Entity n,
        ¬(Circuit.evalAt C.nodes e kids[p] = true ∧ Circuit.evalAt C.nodes e kids[q] = true)

/-- **Smoothness:** at every `orGate kids`, every child has the same syntactic variable set
as the gate itself. -/
def Circuit.IsSmooth {n : Nat} (C : Circuit n) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, C.nodes[i]? = some (.orGate kids) →
    ∀ c ∈ kids, Circuit.varsAt C.nodes c = Circuit.varsAt C.nodes i

/-- Deterministic and decomposable Boolean circuit (`C` is well-formed, decomposable, and
deterministic, including internal `.notGate`s). -/
def Circuit.IsDetDecomp {n : Nat} (C : Circuit n) : Prop :=
  C.WellFormed ∧ C.IsDecomposable ∧ C.IsDeterministic

/-! ### Anchors to `DM02KnowledgeCompilationMapCore` & `Bryant86OBDDCore` -/

/-- Translates a single `NNFNode` at original index `i` into a 2-slot `CircuitNode` block
whose output gate sits at `2 * i + 1` (eliminating index-mapping tables). -/
def nnfNodeBlock {n : Nat} (i : Nat) : NNFNode n → List (CircuitNode n)
  | .const b => [.const b, .const b]
  | .lit v true => [.var v, .var v]
  | .lit v false => [.var v, .notGate (2 * i)]
  | .andNode kids => [.const true, .andGate (kids.map fun c => 2 * c + 1)]
  | .orNode kids => [.const false, .orGate (kids.map fun c => 2 * c + 1)]

/-- Auxiliary builder for `nnfToCircuit` over a node list starting at original index `i`. -/
def nnfToCircuitAux {n : Nat} : Nat → List (NNFNode n) → List (CircuitNode n)
  | _, [] => []
  | i, nd :: rest => nnfNodeBlock i nd ++ nnfToCircuitAux (i + 1) rest

/-- **Faithful `DM02.NNF → Circuit` Embedding:** embeds any `DM02.NNF` DAG into `Circuit n`
using `2 * G.size` gates (`root = 2 * G.root + 1`), preserving evaluation, variable support,
decomposability, determinism, and smoothness. -/
def nnfToCircuit {n : Nat} (G : NNF n) : Circuit n :=
  ⟨nnfToCircuitAux 0 G.nodes, 2 * G.root + 1⟩

/-- Length of `nnfNodeBlock` is always `2`. -/
@[simp] theorem nnfNodeBlock_length {n : Nat} (i : Nat) (nd : NNFNode n) :
    (nnfNodeBlock i nd).length = 2 := by
  cases nd with
  | const _ => rfl
  | lit _ pos => cases pos <;> rfl
  | andNode _ => rfl
  | orNode _ => rfl

/-- Length of `nnfToCircuitAux` is `2 * l.length`. -/
theorem nnfToCircuitAux_length {n : Nat} (i : Nat) (l : List (NNFNode n)) :
    (nnfToCircuitAux i l).length = 2 * l.length := by
  induction l generalizing i with
  | nil => rfl
  | cons nd rest ih =>
    simp only [nnfToCircuitAux, List.length_append, nnfNodeBlock_length, ih, List.length_cons]
    omega

/-- Exact slot lookup in `nnfToCircuitAux`. -/
theorem nnfToCircuitAux_getElem? {n : Nat} (base k r : Nat) (hr : r < 2)
    (l : List (NNFNode n)) (hk : k < l.length) :
    (nnfToCircuitAux base l)[2 * k + r]? = (nnfNodeBlock (base + k) (l[k]'hk))[r]? := by
  induction l generalizing base k with
  | nil => simp at hk
  | cons nd rest ih =>
    cases k with
    | zero =>
      simp only [nnfToCircuitAux, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by simp [hr])]
    | succ k' =>
      simp only [nnfToCircuitAux, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [nnfNodeBlock_length]; omega), nnfNodeBlock_length]
      have hsub : 2 * (k' + 1) + r - 2 = 2 * k' + r := by omega
      rw [hsub, ih (base + 1) k' (Nat.lt_of_succ_lt_succ hk)]
      congr 2; omega

/-- Every gate in `nnfToCircuit G` at odd index `2 * i + 1` matches vertex `i` of `G` in both
Boolean evaluation and syntactic variable support. -/
theorem nnfToCircuit_node_spec {n : Nat} {G : NNF n} (hwf : WellFormed G) :
    ∀ i : Nat, i < G.nodes.length →
      (∀ e : Entity n, Circuit.evalAt (nnfToCircuit G).nodes e (2 * i + 1) = evalAt G.nodes e i) ∧
      Circuit.varsAt (nnfToCircuit G).nodes (2 * i + 1) = varsAt G.nodes i := by
  intro i; induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    have hndG : G.nodes[i]? = some (G.nodes[i]'hi) := List.getElem?_eq_getElem hi
    have h0 : (nnfToCircuit G).nodes[2 * i]? = (nnfNodeBlock i (G.nodes[i]'hi))[0]? := by
      simpa [nnfToCircuit] using nnfToCircuitAux_getElem? 0 i 0 (by omega) G.nodes hi
    have h1 : (nnfToCircuit G).nodes[2 * i + 1]? = (nnfNodeBlock i (G.nodes[i]'hi))[1]? := by
      simpa [nnfToCircuit] using nnfToCircuitAux_getElem? 0 i 1 (by omega) G.nodes hi
    cases hcur : G.nodes[i]'hi with
    | const b =>
      rw [hcur] at hndG h1; simp only [nnfNodeBlock, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
      exact ⟨fun e => by rw [Circuit.evalAt_const _ _ h1, evalAt_const _ _ hndG],
        by rw [Circuit.varsAt_const _ h1, varsAt_const _ hndG]⟩
    | lit v pos =>
      rw [hcur] at hndG h0 h1; cases pos
      · simp only [nnfNodeBlock, List.getElem?_cons_zero, List.getElem?_cons_succ] at h0 h1
        have hlt : 2 * i < 2 * i + 1 := by omega
        exact ⟨fun e => by rw [Circuit.evalAt_notGate _ _ h1 hlt, Circuit.evalAt_var _ _ h0, evalAt_lit _ _ hndG]; rfl,
          by rw [Circuit.varsAt_notGate _ h1 hlt, Circuit.varsAt_var _ h0, varsAt_lit _ hndG]⟩
      · simp only [nnfNodeBlock, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
        exact ⟨fun e => by rw [Circuit.evalAt_var _ _ h1, evalAt_lit _ _ hndG]; rfl,
          by rw [Circuit.varsAt_var _ h1, varsAt_lit _ hndG]⟩
    | andNode kids =>
      rw [hcur] at hndG h1; simp only [nnfNodeBlock, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
      have hltG : ∀ c ∈ kids, c < i := hwf.2 i (.andNode kids) hndG
      have hltC : ∀ d ∈ kids.map (fun c => 2 * c + 1), d < 2 * i + 1 := fun d hd => by
        rcases List.mem_map.1 hd with ⟨c, hc, rfl⟩; have := hltG c hc; omega
      have hih : ∀ c ∈ kids, (∀ e, Circuit.evalAt (nnfToCircuit G).nodes e (2 * c + 1) = evalAt G.nodes e c) ∧
          Circuit.varsAt (nnfToCircuit G).nodes (2 * c + 1) = varsAt G.nodes c :=
        fun c hc => ih c (hltG c hc) (Nat.lt_trans (hltG c hc) hi)
      refine ⟨fun e => ?_, ?_⟩
      · rw [Circuit.evalAt_andGate h1 hltC, evalAt_andNode hndG hltG, List.all_map]
        exact circList_all_congr fun c hc => (hih c hc).1 e
      · rw [Circuit.varsAt_andGate h1 hltC, varsAt_andNode hndG hltG]; ext v; simp only [mem_unionFinsets, List.mem_map]
        exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hv⟩ => ⟨c, hc, (hih c hc).2 ▸ hv⟩,
          fun ⟨c, hc, hv⟩ => ⟨2 * c + 1, ⟨c, hc, rfl⟩, (hih c hc).2.symm ▸ hv⟩⟩
    | orNode kids =>
      rw [hcur] at hndG h1; simp only [nnfNodeBlock, List.getElem?_cons_succ, List.getElem?_cons_zero] at h1
      have hltG : ∀ c ∈ kids, c < i := hwf.2 i (.orNode kids) hndG
      have hltC : ∀ d ∈ kids.map (fun c => 2 * c + 1), d < 2 * i + 1 := fun d hd => by
        rcases List.mem_map.1 hd with ⟨c, hc, rfl⟩; have := hltG c hc; omega
      have hih : ∀ c ∈ kids, (∀ e, Circuit.evalAt (nnfToCircuit G).nodes e (2 * c + 1) = evalAt G.nodes e c) ∧
          Circuit.varsAt (nnfToCircuit G).nodes (2 * c + 1) = varsAt G.nodes c :=
        fun c hc => ih c (hltG c hc) (Nat.lt_trans (hltG c hc) hi)
      refine ⟨fun e => ?_, ?_⟩
      · rw [Circuit.evalAt_orGate h1 hltC, evalAt_orNode hndG hltG, List.any_map]
        exact circList_any_congr fun c hc => (hih c hc).1 e
      · rw [Circuit.varsAt_orGate h1 hltC, varsAt_orNode hndG hltG]; ext v; simp only [mem_unionFinsets, List.mem_map]
        exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hv⟩ => ⟨c, hc, (hih c hc).2 ▸ hv⟩,
          fun ⟨c, hc, hv⟩ => ⟨2 * c + 1, ⟨c, hc, rfl⟩, (hih c hc).2.symm ▸ hv⟩⟩

/-- Helper: index in `List.getElem? = some _` implies strict bound `< length`. -/
private theorem getElem?_lt_length {α : Type} {l : List α} {i : Nat} {a : α}
    (h : l[i]? = some a) : i < l.length := by
  by_contra hle
  have hnone : l[i]? = none := List.getElem?_eq_none_iff.2 (Nat.not_lt.1 hle)
  rw [hnone] at h; cases h

/-- Helper: locate the originating `NNF` node `(k, r)` for slot `j` of `nnfToCircuit G`. -/
private theorem nnfToCircuit_slot {n : Nat} (G : NNF n) {j : Nat} {nd : CircuitNode n}
    (hnd : (nnfToCircuit G).nodes[j]? = some nd) :
    ∃ (k : Nat) (hk : k < G.nodes.length) (r : Nat) (hr : r < 2),
      j = 2 * k + r ∧ nd = (nnfNodeBlock k (G.nodes[k]'hk))[r]'(by simp [hr]) := by
  have hlen : (nnfToCircuit G).nodes.length = 2 * G.nodes.length := by
    simp [nnfToCircuit, nnfToCircuitAux_length]
  have hj : j < 2 * G.nodes.length := by
    rw [← hlen]; exact getElem?_lt_length hnd
  have hk : j / 2 < G.nodes.length := by omega
  have hr : j % 2 < 2 := by omega
  have hj_eq : j = 2 * (j / 2) + j % 2 := (Nat.div_add_mod j 2).symm
  have hlookup := nnfToCircuitAux_getElem? 0 (j / 2) (j % 2) hr G.nodes hk
  change (nnfToCircuit G).nodes[2 * (j / 2) + j % 2]? = _ at hlookup
  rw [← hj_eq, hnd, Nat.zero_add, List.getElem?_eq_getElem (by simp [hr]), Option.some.injEq] at hlookup
  exact ⟨j / 2, hk, j % 2, hr, hj_eq, hlookup⟩

/-- Helper: any `.andGate` in `nnfToCircuit G` comes from slot `1` of an `.andNode`. -/
private theorem nnfToCircuit_and_slot {n : Nat} (G : NNF n) {j : Nat} {kids' : List Nat}
    (hnd : (nnfToCircuit G).nodes[j]? = some (.andGate kids')) :
    ∃ (k : Nat), k < G.nodes.length ∧ ∃ (kids : List Nat),
      G.nodes[k]? = some (.andNode kids) ∧ j = 2 * k + 1 ∧ kids' = kids.map fun c => 2 * c + 1 := by
  rcases nnfToCircuit_slot G hnd with ⟨k, hk, r, hr, rfl, hndEq⟩
  have hgk : G.nodes[k]? = some (G.nodes[k]'hk) := List.getElem?_eq_getElem hk
  cases hcur : G.nodes[k]'hk with
  | const _ | orNode _ => rw [hcur] at hndEq; (rcases r with _ | _ | _ <;> simp [nnfNodeBlock] at hndEq); omega
  | lit _ pos =>
    rw [hcur] at hndEq; (cases pos <;> rcases r with _ | _ | _ <;> simp [nnfNodeBlock] at hndEq); all_goals omega
  | andNode kids =>
    rw [hcur] at hgk hndEq
    rcases r with _ | _ | _
    · simp [nnfNodeBlock] at hndEq
    · simp only [nnfNodeBlock, List.getElem_cons_succ, List.getElem_cons_zero,
        CircuitNode.andGate.injEq] at hndEq
      exact ⟨k, hk, kids, hgk, rfl, hndEq⟩
    · omega

/-- Helper: any `.orGate` in `nnfToCircuit G` comes from slot `1` of an `.orNode`. -/
private theorem nnfToCircuit_or_slot {n : Nat} (G : NNF n) {j : Nat} {kids' : List Nat}
    (hnd : (nnfToCircuit G).nodes[j]? = some (.orGate kids')) :
    ∃ (k : Nat), k < G.nodes.length ∧ ∃ (kids : List Nat),
      G.nodes[k]? = some (.orNode kids) ∧ j = 2 * k + 1 ∧ kids' = kids.map fun c => 2 * c + 1 := by
  rcases nnfToCircuit_slot G hnd with ⟨k, hk, r, hr, rfl, hndEq⟩
  have hgk : G.nodes[k]? = some (G.nodes[k]'hk) := List.getElem?_eq_getElem hk
  cases hcur : G.nodes[k]'hk with
  | const _ | andNode _ => rw [hcur] at hndEq; (rcases r with _ | _ | _ <;> simp [nnfNodeBlock] at hndEq); omega
  | lit _ pos =>
    rw [hcur] at hndEq; (cases pos <;> rcases r with _ | _ | _ <;> simp [nnfNodeBlock] at hndEq); all_goals omega
  | orNode kids =>
    rw [hcur] at hgk hndEq
    rcases r with _ | _ | _
    · simp [nnfNodeBlock] at hndEq
    · simp only [nnfNodeBlock, List.getElem_cons_succ, List.getElem_cons_zero,
        CircuitNode.orGate.injEq] at hndEq
      exact ⟨k, hk, kids, hgk, rfl, hndEq⟩
    · omega

/-- `nnfToCircuit` preserves `WellFormed`, `IsDecomposable`, `IsDeterministic`, `IsSmooth`,
exact semantics, variable support, and linear size `2 * G.size`. -/
theorem nnfToCircuit_spec {n : Nat} {G : NNF n} (h : IsDDNNF G) :
    (nnfToCircuit G).IsDetDecomp ∧
    (IsSmooth G → (nnfToCircuit G).IsSmooth) ∧
    (nnfToCircuit G).size = 2 * G.size ∧
    (nnfToCircuit G).vars = varsNNF G ∧
    ∀ e : Entity n, (nnfToCircuit G).eval e = evalNNF G e := by
  have hlen : (nnfToCircuit G).nodes.length = 2 * G.nodes.length := by simp [nnfToCircuit, nnfToCircuitAux_length]
  have hwfC : (nnfToCircuit G).WellFormed := by
    refine ⟨by simp only [nnfToCircuit]; rw [nnfToCircuitAux_length]; have hr := h.1.1; omega,
      fun j nd hnd c hc => ?_⟩
    rcases nnfToCircuit_slot G hnd with ⟨k, hk, r, hr, rfl, rfl⟩
    have hgk : G.nodes[k]? = some (G.nodes[k]'hk) := List.getElem?_eq_getElem hk
    cases hcur : G.nodes[k]'hk with
    | const _ => rw [hcur] at hc; (rcases r with _ | _ | _ <;> simp [nnfNodeBlock, CircuitNode.children] at hc); omega
    | lit _ pos =>
      rw [hcur] at hc
      cases pos <;> rcases r with _ | _ | _ <;> simp [nnfNodeBlock, CircuitNode.children] at hc <;> omega
    | andNode kids | orNode kids =>
      rw [hcur] at hgk hc; rcases r with _ | _ | _
      · simp [nnfNodeBlock, CircuitNode.children] at hc
      · simp only [nnfNodeBlock, List.getElem_cons_succ, List.getElem_cons_zero,
          CircuitNode.children, List.mem_map] at hc
        rcases hc with ⟨d, hd, rfl⟩; have := h.1.2 k _ hgk d hd; omega
      · omega
  have hdecC : (nnfToCircuit G).IsDecomposable := fun j kids' hnd p q hpq => by
    rcases nnfToCircuit_and_slot G hnd with ⟨k, hk, kids, hgk, rfl, rfl⟩
    have hltG := h.1.2 k (.andNode kids) hgk
    have hpLt : p.val < kids.length := by simpa using p.isLt
    have hqLt : q.val < kids.length := by simpa using q.isLt
    change Disjoint (Circuit.varsAt (nnfToCircuit G).nodes ((kids.map fun c => 2 * c + 1)[p.val]'p.isLt))
      (Circuit.varsAt (nnfToCircuit G).nodes ((kids.map fun c => 2 * c + 1)[q.val]'q.isLt))
    rw [List.getElem_map, List.getElem_map,
      (nnfToCircuit_node_spec h.1 (kids[p.val]'hpLt) (Nat.lt_trans (hltG _ (List.getElem_mem hpLt)) hk)).2,
      (nnfToCircuit_node_spec h.1 (kids[q.val]'hqLt) (Nat.lt_trans (hltG _ (List.getElem_mem hqLt)) hk)).2]
    exact h.2.1 k kids hgk ⟨p.val, hpLt⟩ ⟨q.val, hqLt⟩ hpq
  have hdetC : (nnfToCircuit G).IsDeterministic := fun j kids' hnd p q hpq e => by
    rcases nnfToCircuit_or_slot G hnd with ⟨k, hk, kids, hgk, rfl, rfl⟩
    have hltG := h.1.2 k (.orNode kids) hgk
    have hpLt : p.val < kids.length := by simpa using p.isLt
    have hqLt : q.val < kids.length := by simpa using q.isLt
    change ¬(Circuit.evalAt (nnfToCircuit G).nodes e ((kids.map fun c => 2 * c + 1)[p.val]'p.isLt) = true ∧
      Circuit.evalAt (nnfToCircuit G).nodes e ((kids.map fun c => 2 * c + 1)[q.val]'q.isLt) = true)
    rw [List.getElem_map, List.getElem_map,
      (nnfToCircuit_node_spec h.1 (kids[p.val]'hpLt) (Nat.lt_trans (hltG _ (List.getElem_mem hpLt)) hk)).1 e,
      (nnfToCircuit_node_spec h.1 (kids[q.val]'hqLt) (Nat.lt_trans (hltG _ (List.getElem_mem hqLt)) hk)).1 e]
    exact h.2.2 k kids hgk ⟨p.val, hpLt⟩ ⟨q.val, hqLt⟩ hpq e
  have hsmC : IsSmooth G → (nnfToCircuit G).IsSmooth := fun hsm j kids' hnd c hc => by
    rcases nnfToCircuit_or_slot G hnd with ⟨k, hk, kids, hgk, rfl, rfl⟩; rcases List.mem_map.1 hc with ⟨d, hd, rfl⟩
    rw [(nnfToCircuit_node_spec h.1 d (Nat.lt_trans (h.1.2 k (.orNode kids) hgk d hd) hk)).2,
      (nnfToCircuit_node_spec h.1 k hk).2]; exact hsm k kids hgk d hd
  have hroot := nnfToCircuit_node_spec h.1 G.root h.1.1
  exact ⟨⟨hwfC, hdecC, hdetC⟩, hsmC, by simp [Circuit.size, NNF.size, hlen], hroot.2, hroot.1⟩

/-- Direct linear-size embedding from any `WellOrdered` `Bryant86.OBDD` into `Circuit` via
`DM02.obddToDDNNF` (`10 * G.size` gates). -/
def obddToCircuit {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) : Circuit n :=
  nnfToCircuit (obddToDDNNF π G)

/-- Specification of `obddToCircuit`: produces a valid `IsDetDecomp` circuit of size
`10 * G.size` computing `evalOBDD G`. -/
theorem obddToCircuit_spec {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n)
    (hwo : WellOrdered π G) :
    (obddToCircuit π G).IsDetDecomp ∧
    (obddToCircuit π G).size = 10 * G.size ∧
    ∀ e : Entity n, (obddToCircuit π G).eval e = evalOBDD G e := by
  have hdd := obddToDDNNF_spec π G hwo
  have hnc := nnfToCircuit_spec hdd.1
  refine ⟨hnc.1, ?_, ?_⟩
  · unfold obddToCircuit; rw [hnc.2.2.1, hdd.2.1]; ring
  · intro e; unfold obddToCircuit; rw [hnc.2.2.2.2 e, hdd.2.2.2 e]

/-- **Witness for Internal `.notGate` Necessity:** pushing negation to leaves via De Morgan on
`¬(x₀ ∧ x₁)` produces the `NNF` `¬x₀ ∨ ¬x₁`, which violates determinism at `(false, false)`,
whereas the `Circuit` with an internal `.notGate` on `x₀ ∧ x₁` is `IsDetDecomp`. -/
theorem deMorgan_not_and_not_deterministic :
    let deMorganNNF : NNF 2 :=
      ⟨[.lit (0 : Fin 2) false, .lit (1 : Fin 2) false, .orNode [0, 1]], 2⟩
    let internalNotCirc : Circuit 2 :=
      ⟨[.var (0 : Fin 2), .var (1 : Fin 2), .andGate [0, 1], .notGate 2], 3⟩
    (¬IsDeterministic deMorganNNF) ∧
    internalNotCirc.IsDetDecomp ∧
    ∀ e : Entity 2, evalNNF deMorganNNF e = internalNotCirc.eval e := by
  dsimp only; refine ⟨fun hdet => ?_, ⟨?_, ?_, ?_⟩, fun e => ?_⟩
  · exact hdet 2 [0, 1] rfl ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (fun _ => false)
      ⟨by rw [evalAt]; rfl, by rw [evalAt]; rfl⟩
  · refine ⟨by decide, fun i nd hnd c hc => ?_⟩
    rcases i with _ | _ | _ | _ | i <;> simp at hnd <;>
      (subst hnd; simp [CircuitNode.children] at hc <;> omega)
  · intro i kids hnd p q hpq; rcases i with _ | _ | _ | _ | i <;> simp at hnd; subst hnd
    have hpLt : p.val < 2 := p.isLt; have hqLt : q.val < 2 := q.isLt; have hpq' : p.val < q.val := hpq
    have hp0 : p.val = 0 := by omega
    have hq1 : q.val = 1 := by omega
    let ns : List (CircuitNode 2) := [.var 0, .var 1, .andGate [0, 1], .notGate 2]
    change Disjoint (Circuit.varsAt ns ([0, 1][p.val]'p.isLt)) (Circuit.varsAt ns ([0, 1][q.val]'q.isLt))
    rw [show ([0, 1] : List Nat)[p.val]'p.isLt = 0 by simp [hp0],
      show ([0, 1] : List Nat)[q.val]'q.isLt = 1 by simp [hq1],
      Circuit.varsAt_var ns rfl, Circuit.varsAt_var ns rfl]; decide
  · intro i kids hnd; rcases i with _ | _ | _ | _ | i <;> simp at hnd
  · let deM : List (NNFNode 2) := [.lit 0 false, .lit 1 false, .orNode [0, 1]]
    let notC : List (CircuitNode 2) := [.var 0, .var 1, .andGate [0, 1], .notGate 2]
    have hc2 : Circuit.evalAt notC e 2 = (e 0 && e 1) := by
      rw [Circuit.evalAt_andGate rfl (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> omega)]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [Circuit.evalAt_var notC e (show notC[0]? = some (.var 0) from rfl),
        Circuit.evalAt_var notC e (show notC[1]? = some (.var 1) from rfl)]
    have hnnf : evalNNF ⟨deM, 2⟩ e = (!(e 0) || !(e 1)) := by
      rw [evalNNF, evalAt]
      simp [deM, show evalAt deM e 0 = !(e 0) from by rw [evalAt]; rfl,
        show evalAt deM e 1 = !(e 1) from by rw [evalAt]; rfl]
    rw [hnnf, Circuit.eval, Circuit.evalAt_notGate _ e rfl (by decide), hc2]
    cases e 0 <;> cases e 1 <;> rfl

/-! ## Section 3: Conditioning, Preprocessing, Algorithms 1 & 2, Theorem 2, Lemma 4, Examples -/

/-- Conditioning a single `CircuitNode` on feature `x := b` replaces `.var x` by `.const b`. -/
def conditionNode {n : Nat} (x : Fin n) (b : Bool) : CircuitNode n → CircuitNode n
  | .var v => if v = x then .const b else .var v
  | nd => nd

/-- Conditioning a circuit `C` on feature `x := b` (`C_{+x}` / `C_{-x}`). -/
def conditionCircuit {n : Nat} (C : Circuit n) (x : Fin n) (b : Bool) : Circuit n :=
  ⟨C.nodes.map (conditionNode x b), C.root⟩

/-- Children of a conditioned gate are unchanged. -/
theorem conditionNode_children {n : Nat} (x : Fin n) (b : Bool) (nd : CircuitNode n) :
    (conditionNode x b nd).children = nd.children := by
  cases nd with
  | const _ => rfl
  | var v => by_cases h : v = x <;> simp [conditionNode, h, CircuitNode.children]
  | notGate _ => rfl
  | andGate _ => rfl
  | orGate _ => rfl

/-- Size of a conditioned circuit equals `C.size`. -/
theorem conditionCircuit_size {n : Nat} (C : Circuit n) (x : Fin n) (b : Bool) :
    (conditionCircuit C x b).size = C.size := by
  simp [conditionCircuit, Circuit.size]

/-- Conditioning preserves topological well-formedness. -/
theorem conditionCircuit_wellFormed {n : Nat} {C : Circuit n} (h : C.WellFormed)
    (x : Fin n) (b : Bool) : (conditionCircuit C x b).WellFormed := by
  refine ⟨by simpa [conditionCircuit] using h.1, fun i nd hnd c hc => ?_⟩
  simp only [conditionCircuit, List.getElem?_map] at hnd
  cases hold : C.nodes[i]? with
  | none => rw [hold] at hnd; simp at hnd
  | some old =>
    rw [hold] at hnd
    simp only [Option.map_some, Option.some.injEq] at hnd
    subst hnd
    rw [conditionNode_children] at hc
    exact h.2 i old hold c hc

/-- Evaluating gate `i` of `conditionCircuit C x b` at `e` equals evaluating gate `i` of `C` at
`Function.update e x b`. -/
theorem conditionCircuit_evalAt {n : Nat} (nodes : List (CircuitNode n)) (x : Fin n) (b : Bool)
    (e : Entity n) (i : Nat) :
    Circuit.evalAt (nodes.map (conditionNode x b)) e i =
      Circuit.evalAt nodes (Function.update e x b) i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : nodes[i]? with
    | none =>
      have hnd' : (nodes.map (conditionNode x b))[i]? = none := by simp [hnd]
      conv_lhs => rw [Circuit.evalAt, hnd']
      conv_rhs => rw [Circuit.evalAt, hnd]
    | some nd =>
      have hnd' : (nodes.map (conditionNode x b))[i]? = some (conditionNode x b nd) := by simp [hnd]
      cases nd with
      | const a => rw [Circuit.evalAt_const _ e hnd', Circuit.evalAt_const _ _ hnd]
      | var v =>
        by_cases hv : v = x
        · subst hv; rw [show conditionNode v b (.var v) = .const b by simp [conditionNode]] at hnd'
          rw [Circuit.evalAt_const _ e hnd', Circuit.evalAt_var _ _ hnd, Function.update_self]
        · rw [show conditionNode x b (.var v) = .var v by simp [conditionNode, hv]] at hnd'
          rw [Circuit.evalAt_var _ e hnd', Circuit.evalAt_var _ _ hnd, Function.update_of_ne hv]
      | notGate c =>
        have hnd'' : (nodes.map (conditionNode x b))[i]? = some (.notGate c) := hnd'
        by_cases hci : c < i
        · rw [Circuit.evalAt_notGate _ e hnd'' hci, Circuit.evalAt_notGate _ _ hnd hci, ih c hci]
        · rw [Circuit.evalAt, hnd'']; conv_rhs => rw [Circuit.evalAt, hnd]
          simp only [hci, ↓reduceDIte]
      | andGate kids =>
        conv_lhs => rw [Circuit.evalAt, hnd']
        conv_rhs => rw [Circuit.evalAt, hnd]
        exact circList_all_congr fun c hc => by by_cases hci : c < i <;> simp [hci, ih]
      | orGate kids =>
        conv_lhs => rw [Circuit.evalAt, hnd']
        conv_rhs => rw [Circuit.evalAt, hnd]
        exact circList_any_congr fun c hc => by by_cases hci : c < i <;> simp [hci, ih]

/-- Root evaluation of `conditionCircuit C x b` at `e` equals `C.eval (Function.update e x b)`. -/
theorem conditionCircuit_eval {n : Nat} (C : Circuit n) (x : Fin n) (b : Bool) (e : Entity n) :
    (conditionCircuit C x b).eval e = C.eval (Function.update e x b) :=
  conditionCircuit_evalAt C.nodes x b e C.root

/-- Variable support helper: `unionFinsets` commutes with `Finset.erase x`. -/
theorem unionFinsets_erase {n : Nat} (l : List Nat) (f : Nat → Finset (Fin n)) (x : Fin n) :
    (unionFinsets l f).erase x = unionFinsets l (fun a => (f a).erase x) := by
  ext z; simp only [Finset.mem_erase, mem_unionFinsets]
  exact ⟨fun ⟨hnz, c, hc, hzc⟩ => ⟨c, hc, hnz, hzc⟩, fun ⟨c, hc, hnz, hzc⟩ => ⟨hnz, c, hc, hzc⟩⟩

/-- Variable support helper: `unionFinsets` distributes over list append. -/
theorem unionFinsets_append {n : Nat} (l₁ l₂ : List Nat) (f : Nat → Finset (Fin n)) :
    unionFinsets (l₁ ++ l₂) f = unionFinsets l₁ f ∪ unionFinsets l₂ f := by
  ext z; simp only [Finset.mem_union, mem_unionFinsets, List.mem_append]
  exact ⟨fun ⟨c, h, hzc⟩ => h.elim (fun hc => Or.inl ⟨c, hc, hzc⟩) (fun hc => Or.inr ⟨c, hc, hzc⟩),
    fun h => h.elim (fun ⟨c, hc, hzc⟩ => ⟨c, Or.inl hc, hzc⟩) (fun ⟨c, hc, hzc⟩ => ⟨c, Or.inr hc, hzc⟩)⟩

/-- Variable support of gate `i` in `conditionCircuit C x b` equals `(varsAt C.nodes i).erase x`. -/
theorem conditionCircuit_varsAt {n : Nat} (nodes : List (CircuitNode n)) (x : Fin n) (b : Bool) (i : Nat) :
    Circuit.varsAt (nodes.map (conditionNode x b)) i = (Circuit.varsAt nodes i).erase x := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases hnd : nodes[i]? with
    | none =>
      have hnd' : (nodes.map (conditionNode x b))[i]? = none := by simp [hnd]
      conv_lhs => rw [Circuit.varsAt, hnd']
      conv_rhs => rw [Circuit.varsAt, hnd]; simp
    | some nd =>
      have hnd' : (nodes.map (conditionNode x b))[i]? = some (conditionNode x b nd) := by simp [hnd]
      cases nd with
      | const a => rw [Circuit.varsAt_const _ hnd', Circuit.varsAt_const _ hnd, Finset.erase_empty]
      | var v =>
        by_cases hv : v = x
        · subst hv; rw [show conditionNode v b (.var v) = .const b by simp [conditionNode]] at hnd'
          rw [Circuit.varsAt_const _ hnd', Circuit.varsAt_var _ hnd, Finset.erase_singleton]
        · rw [show conditionNode x b (.var v) = .var v by simp [conditionNode, hv]] at hnd'
          rw [Circuit.varsAt_var _ hnd', Circuit.varsAt_var _ hnd]
          ext z; simp only [Finset.mem_erase, Finset.mem_singleton]
          exact ⟨fun hz => ⟨hz ▸ hv, hz⟩, fun hz => hz.2⟩
      | notGate c =>
        have hnd'' : (nodes.map (conditionNode x b))[i]? = some (.notGate c) := hnd'
        by_cases hci : c < i
        · rw [Circuit.varsAt_notGate _ hnd'' hci, Circuit.varsAt_notGate _ hnd hci, ih c hci]
        · rw [Circuit.varsAt, hnd'']; conv_rhs => rw [Circuit.varsAt, hnd]
          simp only [hci, ↓reduceDIte, Finset.erase_empty]
      | andGate kids =>
        conv_lhs => rw [Circuit.varsAt, hnd']
        conv_rhs => rw [Circuit.varsAt, hnd]
        rw [unionFinsets_erase]; exact unionFinsets_congr fun c hc => by by_cases hci : c < i <;> simp [hci, ih]
      | orGate kids =>
        conv_lhs => rw [Circuit.varsAt, hnd']
        conv_rhs => rw [Circuit.varsAt, hnd]
        rw [unionFinsets_erase]; exact unionFinsets_congr fun c hc => by by_cases hci : c < i <;> simp [hci, ih]

/-- Helper: extract underlying `andGate` at `i` inside `conditionCircuit C x b`. -/
private theorem conditionCircuit_getElem?_andGate {n : Nat} {C : Circuit n} {x : Fin n} {b : Bool}
    {i : Nat} {kids : List Nat} (hnd : (conditionCircuit C x b).nodes[i]? = some (.andGate kids)) :
    C.nodes[i]? = some (.andGate kids) := by
  simp only [conditionCircuit, List.getElem?_map] at hnd
  cases hold : C.nodes[i]? with
  | none => rw [hold] at hnd; simp at hnd
  | some old =>
    rw [hold] at hnd; cases old with
    | const _ | notGate _ | orGate _ => simp [conditionNode] at hnd
    | var v => by_cases hv : v = x <;> simp [conditionNode, hv] at hnd
    | andGate _ => simpa [conditionNode] using hnd

/-- Helper: extract underlying `orGate` at `i` inside `conditionCircuit C x b`. -/
private theorem conditionCircuit_getElem?_orGate {n : Nat} {C : Circuit n} {x : Fin n} {b : Bool}
    {i : Nat} {kids : List Nat} (hnd : (conditionCircuit C x b).nodes[i]? = some (.orGate kids)) :
    C.nodes[i]? = some (.orGate kids) := by
  simp only [conditionCircuit, List.getElem?_map] at hnd
  cases hold : C.nodes[i]? with
  | none => rw [hold] at hnd; simp at hnd
  | some old =>
    rw [hold] at hnd; cases old with
    | const _ | notGate _ | andGate _ => simp [conditionNode] at hnd
    | var v => by_cases hv : v = x <;> simp [conditionNode, hv] at hnd
    | orGate _ => simpa [conditionNode] using hnd

/-- Conditioning preserves decomposability and determinism. -/
theorem conditionCircuit_isDetDecomp {n : Nat} {C : Circuit n} (h : C.IsDetDecomp)
    (x : Fin n) (b : Bool) : (conditionCircuit C x b).IsDetDecomp := by
  refine ⟨conditionCircuit_wellFormed h.1 x b, ?_, ?_⟩
  · intro i kids hnd p q hpq
    have hold := conditionCircuit_getElem?_andGate hnd
    dsimp only [conditionCircuit]; rw [conditionCircuit_varsAt, conditionCircuit_varsAt]
    exact (h.2.1 i kids hold p q hpq).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  · intro i kids hnd p q hpq e
    have hold := conditionCircuit_getElem?_orGate hnd
    dsimp only [conditionCircuit]; rw [conditionCircuit_evalAt, conditionCircuit_evalAt]
    exact h.2.2 i kids hold p q hpq (Function.update e x b)

/-- Conditioning preserves smoothness. -/
theorem conditionCircuit_isSmooth {n : Nat} {C : Circuit n} (h : C.IsSmooth)
    (x : Fin n) (b : Bool) : (conditionCircuit C x b).IsSmooth := by
  intro i kids hnd c hc
  have hold := conditionCircuit_getElem?_orGate hnd
  dsimp only [conditionCircuit]; rw [conditionCircuit_varsAt, conditionCircuit_varsAt, h i kids hold c hc]

/-- Circuit marginal-difference identity using `conditionCircuit C x true` and
`conditionCircuit C x false`. -/
theorem condExpProd_diff_circuit {n : Nat} (p : Fin n → ℚ) (C : Circuit n) (e : Entity n)
    (S : Finset (Fin n)) {x : Fin n} (hx : x ∉ S) :
    condExpProd p C.eval e (insert x S) - condExpProd p C.eval e S =
      ((if e x then (1 : ℚ) else 0) - p x) *
        (condExpProd p (conditionCircuit C x true).eval e S -
         condExpProd p (conditionCircuit C x false).eval e S) := by
  rw [condExpProd_diff_eq p C.eval e S hx]
  congr 2
  · unfold condExpProd
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [conditionCircuit_eval]
  · unfold condExpProd
    refine Finset.sum_congr rfl fun e' _ => ?_
    rw [conditionCircuit_eval]

/-- Generic subset-cardinality sum `∑ T ∈ V.powersetCard ℓ, φ T` shared by binary and non-binary DP. -/
def GenHRestr {n : Nat} (φ : Finset (Fin n) → ℚ) (V : Finset (Fin n)) (ℓ : Nat) : ℚ :=
  ∑ T ∈ V.powersetCard ℓ, φ T

/-- Restricted expectation sum `HRestr p M e V ℓ := ∑ T ∈ V.powersetCard ℓ, condExpProd p M e T`.
For `V = var(g) \ {x}` and conditioned circuits, this equals `γ_g^ℓ` / `δ_g^ℓ` in Algorithms 1–2. -/
def HRestr {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (V : Finset (Fin n)) (ℓ : Nat) : ℚ :=
  GenHRestr (condExpProd p M e) V ℓ

/-- Helper: intersecting a disjoint union with the left host recovers the left subset. -/
private theorem disjoint_union_inter_left {α : Type} [DecidableEq α] {A B T U : Finset α}
    (hd : Disjoint A B) (hT : T ⊆ A) (hU : U ⊆ B) : (T ∪ U) ∩ A = T := by
  ext z; simp only [Finset.mem_inter, Finset.mem_union]
  exact ⟨fun ⟨hz, hzA⟩ => hz.elim id fun hzU => absurd hzA (Finset.disjoint_right.1 hd (hU hzU)),
    fun hz => ⟨Or.inl hz, hT hz⟩⟩

/-- Helper: intersecting a disjoint union with each host recovers both subsets. -/
private theorem disjoint_union_pair_eq {α : Type} [DecidableEq α] {A B T₁ T₂ U₁ U₂ : Finset α}
    (hd : Disjoint A B) (hT₁ : T₁ ⊆ A) (hU₁ : U₁ ⊆ B) (hT₂ : T₂ ⊆ A) (hU₂ : U₂ ⊆ B)
    (heq : T₁ ∪ U₁ = T₂ ∪ U₂) : T₁ = T₂ ∧ U₁ = U₂ := by
  have hT := (disjoint_union_inter_left hd hT₁ hU₁).symm.trans
    ((congrArg (· ∩ A) heq).trans (disjoint_union_inter_left hd hT₂ hU₂))
  have hU₁' := disjoint_union_inter_left hd.symm hU₁ hT₁
  have hU₂' := disjoint_union_inter_left hd.symm hU₂ hT₂; rw [Finset.union_comm] at hU₁' hU₂'
  exact ⟨hT, hU₁'.symm.trans ((congrArg (· ∩ B) heq).trans hU₂')⟩

/-- Negation identity for generic subset-size-restricted sums `GenHRestr`. -/
theorem genHRestr_not {n : Nat} {φ φc : Finset (Fin n) → ℚ} (h : ∀ T, φc T = 1 - φ T)
    (V : Finset (Fin n)) (ℓ : Nat) : GenHRestr φc V ℓ = (Nat.choose V.card ℓ : ℚ) - GenHRestr φ V ℓ := by
  unfold GenHRestr
  have hsum : ∑ T ∈ V.powersetCard ℓ, (φc T + φ T) = (Nat.choose V.card ℓ : ℚ) := by
    trans ∑ _T ∈ V.powersetCard ℓ, (1 : ℚ)
    · exact Finset.sum_congr rfl fun T _ => by rw [h T]; ring
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_powersetCard]
  rw [Finset.sum_add_distrib] at hsum; linarith

/-- Dummy-variable binomial convolution for generic `V`-local functions `φ` over `U ⊇ V`. -/
theorem genSum_powersetCard_local {n : Nat} {U V : Finset (Fin n)} (hVU : V ⊆ U)
    {φ : Finset (Fin n) → ℚ} (hloc : ∀ S, φ S = φ (S ∩ V)) (k : Nat) :
    ∑ S ∈ U.powersetCard k, φ S =
      ∑ ℓ ∈ Finset.range (min k V.card + 1), (Nat.choose (U \ V).card (k - ℓ) : ℚ) * GenHRestr φ V ℓ := by
  let D := U \ V; have hdisj : Disjoint V D := disjoint_sdiff_self_right
  let P := (Finset.range (min k V.card + 1)).sigma fun ℓ => (V.powersetCard ℓ) ×ˢ (D.powersetCard (k - ℓ))
  have hbij : ∑ S ∈ U.powersetCard k, φ S = ∑ x ∈ P, φ (x.2.1 ∪ x.2.2) := by
    symm; refine Finset.sum_bij (fun x _ => x.2.1 ∪ x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨ℓ, T, W⟩ hx
      simp only [P, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard] at hx
      rcases hx with ⟨hℓ, ⟨hTV, hTc⟩, ⟨hWD, hWc⟩⟩
      refine Finset.mem_powersetCard.2 ⟨Finset.union_subset (hTV.trans hVU) (hWD.trans Finset.sdiff_subset), ?_⟩
      rw [Finset.card_union_of_disjoint (hdisj.mono hTV hWD), hTc, hWc]; omega
    · rintro ⟨ℓ1, T1, W1⟩ h1 ⟨ℓ2, T2, W2⟩ h2 heq
      simp only [P, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard] at h1 h2
      obtain ⟨rfl, rfl⟩ := disjoint_union_pair_eq hdisj h1.2.1.1 h1.2.2.1 h2.2.1.1 h2.2.2.1 heq
      obtain rfl : ℓ1 = ℓ2 := h1.2.1.2.symm.trans h2.2.1.2; rfl
    · intro S hS; rw [Finset.mem_powersetCard] at hS; let T := S ∩ V; let W := S \ V
      have hTW : T ∪ W = S := by ext z; by_cases hz : z ∈ V <;> simp [T, W, hz]
      have hdisjTW : Disjoint T W := disjoint_sdiff_self_right.mono_left Finset.inter_subset_right
      have hWc : W.card = k - T.card := by
        have := Finset.card_union_of_disjoint hdisjTW
        rw [show S ∩ V ∪ S \ V = S from hTW, hS.2] at this; omega
      have hTc : T.card ≤ min k V.card := le_min ((Finset.card_le_card Finset.inter_subset_left).trans hS.2.le)
        (Finset.card_le_card Finset.inter_subset_right)
      refine ⟨⟨T.card, T, W⟩, ?_, hTW⟩
      simp only [P, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨by omega, ⟨Finset.inter_subset_right, trivial⟩,
        ⟨fun z hz => by simp only [W, D, Finset.mem_sdiff] at hz ⊢; exact ⟨hS.1 hz.1, hz.2⟩, hWc⟩⟩
  rw [hbij]; dsimp only [P]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun ℓ _ => ?_; rw [Finset.sum_product]
  trans ∑ T ∈ V.powersetCard ℓ, (Nat.choose D.card (k - ℓ) : ℚ) * φ T
  · refine Finset.sum_congr rfl fun T hT => ?_
    have heq : ∀ W ∈ D.powersetCard (k - ℓ), φ (T ∪ W) = φ T := fun W hW => by
      rw [hloc (T ∪ W), disjoint_union_inter_left hdisj
        (Finset.mem_powersetCard.1 hT).1 (Finset.mem_powersetCard.1 hW).1]
    rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard]
  · rw [← Finset.mul_sum]; rfl

/-- Independent conjunction convolution for `GenHRestr` over disjoint supports. -/
theorem genHRestr_indep_and {n : Nat} {V₁ V₂ : Finset (Fin n)} (hdisj : Disjoint V₁ V₂)
    {φ₁₂ φ₁ φ₂ : Finset (Fin n) → ℚ} (hand : ∀ S, φ₁₂ S = φ₁ (S ∩ V₁) * φ₂ (S ∩ V₂)) (ℓ : Nat) :
    GenHRestr φ₁₂ (V₁ ∪ V₂) ℓ =
      ∑ ℓ₁ ∈ (Finset.range (min ℓ V₁.card + 1)).filter (fun a => ℓ - a ≤ V₂.card),
        GenHRestr φ₁ V₁ ℓ₁ * GenHRestr φ₂ V₂ (ℓ - ℓ₁) := by
  let P := ((Finset.range (min ℓ V₁.card + 1)).filter fun a => ℓ - a ≤ V₂.card).sigma fun ℓ₁ =>
    (V₁.powersetCard ℓ₁) ×ˢ (V₂.powersetCard (ℓ - ℓ₁))
  have hbij : GenHRestr φ₁₂ (V₁ ∪ V₂) ℓ = ∑ x ∈ P, φ₁₂ (x.2.1 ∪ x.2.2) := by
    unfold GenHRestr; symm; refine Finset.sum_bij (fun x _ => x.2.1 ∪ x.2.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨ℓ₁, T1, T2⟩ hx
      simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard] at hx
      rcases hx with ⟨⟨_, _⟩, ⟨hT1V, hT1c⟩, ⟨hT2V, hT2c⟩⟩
      refine Finset.mem_powersetCard.2 ⟨Finset.union_subset
        (hT1V.trans Finset.subset_union_left) (hT2V.trans Finset.subset_union_right), ?_⟩
      rw [Finset.card_union_of_disjoint (hdisj.mono hT1V hT2V), hT1c, hT2c]; omega
    · rintro ⟨a1, T1, U1⟩ h1 ⟨a2, T2, U2⟩ h2 heq
      simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product,
        Finset.mem_powersetCard] at h1 h2
      obtain ⟨rfl, rfl⟩ := disjoint_union_pair_eq hdisj h1.2.1.1 h1.2.2.1 h2.2.1.1 h2.2.2.1 heq
      obtain rfl : a1 = a2 := h1.2.1.2.symm.trans h2.2.1.2; rfl
    · intro S hS; rw [Finset.mem_powersetCard] at hS; let T1 := S ∩ V₁; let T2 := S ∩ V₂
      have hU : T1 ∪ T2 = S := by rw [← Finset.inter_union_distrib_left]; exact Finset.inter_eq_left.2 hS.1
      have hc : T1.card + T2.card = ℓ := by
        rw [← Finset.card_union_of_disjoint (hdisj.mono Finset.inter_subset_right Finset.inter_subset_right), hU, hS.2]
      have h1le := Finset.card_le_card (s := T1) Finset.inter_subset_right
      have h2le := Finset.card_le_card (s := T2) Finset.inter_subset_right
      refine ⟨⟨T1.card, T1, T2⟩, ?_, hU⟩
      simp only [P, Finset.mem_sigma, Finset.mem_filter, Finset.mem_range, Finset.mem_product, Finset.mem_powersetCard]
      exact ⟨⟨by omega, by omega⟩, ⟨Finset.inter_subset_right, trivial⟩, ⟨Finset.inter_subset_right, by omega⟩⟩
  rw [hbij]; dsimp only [P]; rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun ℓ₁ _ => ?_; rw [Finset.sum_product]
  trans ∑ T1 ∈ V₁.powersetCard ℓ₁, ∑ T2 ∈ V₂.powersetCard (ℓ - ℓ₁), φ₁ T1 * φ₂ T2
  · refine Finset.sum_congr rfl fun T1 hT1 => Finset.sum_congr rfl fun T2 hT2 => ?_
    have hU2 := disjoint_union_inter_left hdisj.symm (Finset.mem_powersetCard.1 hT2).1 (Finset.mem_powersetCard.1 hT1).1
    rw [Finset.union_comm] at hU2
    rw [hand, disjoint_union_inter_left hdisj (Finset.mem_powersetCard.1 hT1).1 (Finset.mem_powersetCard.1 hT2).1, hU2]
  · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; rfl

/-- Disjoint disjunction identity for `GenHRestr`. -/
theorem genHRestr_det_or {n : Nat} {V₁ V₂ : Finset (Fin n)} {φ₁₂ φ₁ φ₂ : Finset (Fin n) → ℚ}
    (hor : ∀ T, φ₁₂ T = φ₁ T + φ₂ T) (hloc₁ : ∀ S, φ₁ S = φ₁ (S ∩ V₁))
    (hloc₂ : ∀ S, φ₂ S = φ₂ (S ∩ V₂)) (ℓ : Nat) :
    GenHRestr φ₁₂ (V₁ ∪ V₂) ℓ =
      (∑ ℓ₁ ∈ Finset.range (min ℓ V₁.card + 1), GenHRestr φ₁ V₁ ℓ₁ * (Nat.choose (V₂ \ V₁).card (ℓ - ℓ₁) : ℚ)) +
      (∑ ℓ₂ ∈ Finset.range (min ℓ V₂.card + 1), GenHRestr φ₂ V₂ ℓ₂ * (Nat.choose (V₁ \ V₂).card (ℓ - ℓ₂) : ℚ)) := by
  have hsplit : GenHRestr φ₁₂ (V₁ ∪ V₂) ℓ = GenHRestr φ₁ (V₁ ∪ V₂) ℓ + GenHRestr φ₂ (V₁ ∪ V₂) ℓ := by
    unfold GenHRestr; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun T _ => hor T
  have h1 := genSum_powersetCard_local (Finset.subset_union_left : V₁ ⊆ V₁ ∪ V₂) hloc₁ ℓ
  rw [show (V₁ ∪ V₂) \ V₁ = V₂ \ V₁ by ext y; simp; tauto] at h1
  have h2 := genSum_powersetCard_local (Finset.subset_union_right : V₂ ⊆ V₁ ∪ V₂) hloc₂ ℓ
  rw [show (V₁ ∪ V₂) \ V₂ = V₁ \ V₂ by ext y; simp; tauto] at h2
  rw [hsplit]; simp only [GenHRestr]; rw [h1, h2]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

/-- `HRestr` vanishes when `ℓ > V.card`. -/
theorem HRestr_of_gt {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (V : Finset (Fin n)) {ℓ : Nat} (hgt : V.card < ℓ) : HRestr p M e V ℓ = 0 := by
  unfold HRestr GenHRestr; rw [Finset.powersetCard_eq_empty.2 hgt, Finset.sum_empty]

/-- Complement identity for `HRestr` (`¬`-gate relation in Lemma 4):
`HRestr p (!M) e V ℓ = choose V.card ℓ - HRestr p M e V ℓ`. -/
theorem HRestr_not {n : Nat} (p : Fin n → ℚ) (M : Entity n → Bool) (e : Entity n)
    (V : Finset (Fin n)) (ℓ : Nat) :
    HRestr p (fun e' => !M e') e V ℓ = (Nat.choose V.card ℓ : ℚ) - HRestr p M e V ℓ :=
  genHRestr_not (fun T => condExpProd_not p M e T) V ℓ

/-- Sum of `condExpProd p M e` over all `k`-subsets of `U` when `M` is `V`-local (`V ⊆ U`),
factored via binomial convolution over dummy features `U \ V` (repairing Line 28 of Algorithms 1–2). -/
theorem sum_powersetCard_condExpProd_local {n : Nat} {U V : Finset (Fin n)} {M : Entity n → Bool}
    (hVU : V ⊆ U) (hloc : LocalTo V M) (p : Fin n → ℚ) (e : Entity n) (k : Nat) :
    ∑ S ∈ U.powersetCard k, condExpProd p M e S =
      ∑ ℓ ∈ Finset.range (min k V.card + 1), (Nat.choose (U \ V).card (k - ℓ) : ℚ) * HRestr p M e V ℓ :=
  genSum_powersetCard_local hVU (fun S => condExpProd_local_inter hloc p e S) k

/-- Convolution identity for `HRestr` of two disjointly local factors (`∧`-gate in Lemma 4). -/
theorem HRestr_indep_and {n : Nat} {V₁ V₂ : Finset (Fin n)} {M₁ M₂ : Entity n → Bool}
    (hloc₁ : LocalTo V₁ M₁) (hloc₂ : LocalTo V₂ M₂) (hdisj : Disjoint V₁ V₂)
    (p : Fin n → ℚ) (e : Entity n) (ℓ : Nat) :
    HRestr p (fun e' => M₁ e' && M₂ e') e (V₁ ∪ V₂) ℓ =
      ∑ ℓ₁ ∈ (Finset.range (min ℓ V₁.card + 1)).filter (fun a => ℓ - a ≤ V₂.card),
        HRestr p M₁ e V₁ ℓ₁ * HRestr p M₂ e V₂ (ℓ - ℓ₁) :=
  genHRestr_indep_and hdisj (fun S => condExpProd_indep_and hloc₁ hloc₂ hdisj p e S) ℓ

/-- Linearity + non-smoothed convolution identity for `HRestr` of a deterministic disjunction
(`∨`-gate relation in Algorithms 1 and 2, Lemma 4). -/
theorem HRestr_det_or {n : Nat} {V₁ V₂ : Finset (Fin n)} {M₁ M₂ : Entity n → Bool}
    (hloc₁ : LocalTo V₁ M₁) (hloc₂ : LocalTo V₂ M₂)
    (hdisjM : ∀ e' : Entity n, ¬(M₁ e' = true ∧ M₂ e' = true))
    (p : Fin n → ℚ) (e : Entity n) (ℓ : Nat) :
    HRestr p (fun e' => M₁ e' || M₂ e') e (V₁ ∪ V₂) ℓ =
      (∑ ℓ₁ ∈ Finset.range (min ℓ V₁.card + 1),
        HRestr p M₁ e V₁ ℓ₁ * (Nat.choose (V₂ \ V₁).card (ℓ - ℓ₁) : ℚ)) +
      (∑ ℓ₂ ∈ Finset.range (min ℓ V₂.card + 1),
        HRestr p M₂ e V₂ ℓ₂ * (Nat.choose (V₁ \ V₂).card (ℓ - ℓ₂) : ℚ)) :=
  genHRestr_det_or (condExpProd_disjoint_or p M₁ M₂ hdisjM e)
    (fun S => condExpProd_local_inter hloc₁ p e S) (fun S => condExpProd_local_inter hloc₂ p e S) ℓ

/-- Exact formula linking `shapProd p C.eval e x` to `HRestr` via dummy-variable convolution
(`k! (n - k - 1)! / n!` outside, binomial convolution inside — repairing Line 28). -/
theorem shapProd_eq_dummy_conv {n : Nat} (C : Circuit n)
    (p : Fin n → ℚ) (e : Entity n) (x : Fin n) :
    shapProd p C.eval e x =
      ∑ k ∈ Finset.range n,
        shapWeight n k * ((if e x then (1 : ℚ) else 0) - p x) *
          ∑ ℓ ∈ Finset.range (min k (C.vars.erase x).card + 1),
            (Nat.choose ((n - 1) - (C.vars.erase x).card) (k - ℓ) : ℚ) *
              (HRestr p (conditionCircuit C x true).eval e (C.vars.erase x) ℓ -
               HRestr p (conditionCircuit C x false).eval e (C.vars.erase x) ℓ) := by
  let U := Finset.univ.erase x; let V := C.vars.erase x
  have hVU : V ⊆ U := Finset.erase_subset_erase x (Finset.subset_univ _)
  have hDcard : (U \ V).card = (n - 1) - V.card := by
    rw [Finset.card_sdiff_of_subset hVU, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin]
  have hpart : U.powerset = (Finset.range n).biUnion fun k => U.powersetCard k := by
    ext S; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
    refine ⟨fun hSU => ⟨S.card, ?_, hSU, rfl⟩, fun ⟨_, _, hSU, _⟩ => hSU⟩
    have := Finset.card_le_card hSU; rw [Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Fintype.card_fin] at this; have := x.pos; omega
  have hpdisj : (Finset.range n : Set Nat).PairwiseDisjoint fun k => U.powersetCard k := fun _ _ _ _ hab =>
    Finset.disjoint_left.2 fun _ ha hb =>
      hab ((Finset.mem_powersetCard.1 ha).2.symm.trans (Finset.mem_powersetCard.1 hb).2)
  unfold shapProd; rw [show Finset.univ.erase x = U from rfl, hpart, Finset.sum_biUnion hpdisj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hterm : ∑ S ∈ U.powersetCard k,
      shapWeight n S.card * (condExpProd p C.eval e (insert x S) - condExpProd p C.eval e S) =
      shapWeight n k * ((if e x then (1 : ℚ) else 0) - p x) *
        (∑ S ∈ U.powersetCard k, condExpProd p (conditionCircuit C x true).eval e S -
         ∑ S ∈ U.powersetCard k, condExpProd p (conditionCircuit C x false).eval e S) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun S hS => ?_
    have hxS : x ∉ S := fun hx => (Finset.mem_erase.1 ((Finset.mem_powersetCard.1 hS).1 hx)).1 rfl
    rw [(Finset.mem_powersetCard.1 hS).2, condExpProd_diff_circuit p C e S hxS]; ring
  have hlocT : LocalTo V (conditionCircuit C x true).eval := by
    have hl := Circuit.evalAt_local (conditionCircuit C x true).nodes (conditionCircuit C x true).root
    dsimp only [Circuit.vars, conditionCircuit, Circuit.eval, V] at hl ⊢; rwa [conditionCircuit_varsAt] at hl
  have hlocF : LocalTo V (conditionCircuit C x false).eval := by
    have hl := Circuit.evalAt_local (conditionCircuit C x false).nodes (conditionCircuit C x false).root
    dsimp only [Circuit.vars, conditionCircuit, Circuit.eval, V] at hl ⊢; rwa [conditionCircuit_varsAt] at hl
  rw [hterm, sum_powersetCard_condExpProd_local hVU hlocT p e k,
    sum_powersetCard_condExpProd_local hVU hlocF p e k, hDcard, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun ℓ _ => by ring

/-- Topological prefix well-formedness on a raw gate list `nodes`. -/
def Circuit.WFPrefix {n : Nat} (nodes : List (CircuitNode n)) : Prop :=
  ∀ i < nodes.length, ∀ nd : CircuitNode n, nodes[i]? = some nd →
    ∀ c ∈ nd.children, c < i

/-- Decomposability prefix property on `nodes`. -/
def Circuit.DecompPrefix {n : Nat} (nodes : List (CircuitNode n)) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, nodes[i]? = some (.andGate kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (Circuit.varsAt nodes kids[p]) (Circuit.varsAt nodes kids[q])

/-- Determinism prefix property on `nodes`. -/
def Circuit.DetPrefix {n : Nat} (nodes : List (CircuitNode n)) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, nodes[i]? = some (.orGate kids) →
    ∀ p q : Fin kids.length, p.val < q.val →
      ∀ e : Entity n, ¬(Circuit.evalAt nodes e kids[p] = true ∧ Circuit.evalAt nodes e kids[q] = true)

/-- Appending suffix gates to a well-formed prefix preserves `evalAt` for existing gates. -/
theorem Circuit.evalAt_append {n : Nat} {nodes suf : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix nodes) (e : Entity n) {i : Nat} (hi : i < nodes.length) :
    Circuit.evalAt (nodes ++ suf) e i = Circuit.evalAt nodes e i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (nodes ++ suf)[i]? = nodes[i]? := List.getElem?_append_left hi
    cases hnd : nodes[i]? with
    | none =>
      have : i < nodes.length := hi
      simp [List.getElem?_eq_getElem this] at hnd
    | some nd =>
      have hget' : (nodes ++ suf)[i]? = some nd := hget.trans hnd
      have hlt : ∀ c ∈ nd.children, c < i := hwf i hi nd hnd
      cases nd with
      | const b => rw [Circuit.evalAt_const _ e hget', Circuit.evalAt_const _ e hnd]
      | var v => rw [Circuit.evalAt_var _ e hget', Circuit.evalAt_var _ e hnd]
      | notGate c =>
        have hci : c < i := hlt c (by simp [CircuitNode.children])
        rw [Circuit.evalAt_notGate _ e hget' hci, Circuit.evalAt_notGate _ e hnd hci,
          ih c hci (Nat.lt_trans hci hi)]
      | andGate kids =>
        rw [Circuit.evalAt_andGate hget' hlt, Circuit.evalAt_andGate hnd hlt]
        exact circList_all_congr fun c hc =>
          ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)
      | orGate kids =>
        rw [Circuit.evalAt_orGate hget' hlt, Circuit.evalAt_orGate hnd hlt]
        exact circList_any_congr fun c hc =>
          ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)

/-- Appending suffix gates to a well-formed prefix preserves `varsAt` for existing gates. -/
theorem Circuit.varsAt_append {n : Nat} {nodes suf : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix nodes) {i : Nat} (hi : i < nodes.length) :
    Circuit.varsAt (nodes ++ suf) i = Circuit.varsAt nodes i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have hget : (nodes ++ suf)[i]? = nodes[i]? := List.getElem?_append_left hi
    cases hnd : nodes[i]? with
    | none => simp [List.getElem?_eq_getElem hi] at hnd
    | some nd =>
      have hget' : (nodes ++ suf)[i]? = some nd := hget.trans hnd
      have hlt : ∀ c ∈ nd.children, c < i := hwf i hi nd hnd
      cases nd with
      | const b => rw [Circuit.varsAt_const _ hget', Circuit.varsAt_const _ hnd]
      | var v => rw [Circuit.varsAt_var _ hget', Circuit.varsAt_var _ hnd]
      | notGate c =>
        have hci : c < i := hlt c (by simp [CircuitNode.children])
        rw [Circuit.varsAt_notGate _ hget' hci, Circuit.varsAt_notGate _ hnd hci,
          ih c hci (Nat.lt_trans hci hi)]
      | andGate kids =>
        rw [Circuit.varsAt_andGate hget' hlt, Circuit.varsAt_andGate hnd hlt]
        exact unionFinsets_congr fun c hc =>
          ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)
      | orGate kids =>
        rw [Circuit.varsAt_orGate hget' hlt, Circuit.varsAt_orGate hnd hlt]
        exact unionFinsets_congr fun c hc =>
          ih c (hlt c hc) (Nat.lt_trans (hlt c hc) hi)

/-- Appending a single valid gate preserves `WFPrefix`. -/
theorem Circuit.WFPrefix_snoc {n : Nat} {nodes : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix nodes) (nd : CircuitNode n)
    (hch : ∀ c ∈ nd.children, c < nodes.length) :
    Circuit.WFPrefix (nodes ++ [nd]) := by
  intro i hi nd' hnd' c hc
  by_cases hilt : i < nodes.length
  · have hget := (List.getElem?_append_left hilt).symm.trans hnd'
    exact hwf i hilt nd' hget c hc
  · have hiEq : i = nodes.length := by simp at hi; omega
    subst hiEq
    rw [List.getElem?_append_right le_rfl, Nat.sub_self] at hnd'
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hnd'
    subst hnd'
    exact hch c hc

/-- Binary fan-in predicate (`every andGate and orGate has fan-in exactly 2`). -/
def Circuit.IsFanInTwo {n : Nat} (C : Circuit n) : Prop :=
  ∀ i : Nat, ∀ nd : CircuitNode n, C.nodes[i]? = some nd →
    (∀ kids, nd = .andGate kids → kids.length = 2) ∧
    (∀ kids, nd = .orGate kids → kids.length = 2)

/-- Gate-list prefix version of `IsFanInTwo`. -/
def Circuit.FanInTwoPrefix {n : Nat} (nodes : List (CircuitNode n)) : Prop :=
  ∀ i : Nat, ∀ nd : CircuitNode n, nodes[i]? = some nd →
    (∀ kids, nd = .andGate kids → kids.length = 2) ∧
    (∀ kids, nd = .orGate kids → kids.length = 2)

/-- Smoothness prefix property on `nodes`. -/
def Circuit.SmoothPrefix {n : Nat} (nodes : List (CircuitNode n)) : Prop :=
  ∀ i : Nat, ∀ kids : List Nat, nodes[i]? = some (.orGate kids) →
    ∀ c ∈ kids, Circuit.varsAt nodes c = Circuit.varsAt nodes i

/-- Bundled prefix invariants maintained during incremental DAG construction. -/
structure Circuit.PrefixOk {n : Nat} (nodes : List (CircuitNode n)) : Prop where
  -- Topological order (`c < i`).
  wf : Circuit.WFPrefix nodes
  -- Decomposability of every `andGate`.
  decomp : Circuit.DecompPrefix nodes
  -- Determinism of every `orGate`.
  det : Circuit.DetPrefix nodes
  -- Binary fan-in of every `andGate` and `orGate`.
  fanIn2 : Circuit.FanInTwoPrefix nodes

/-- Helper: extract elements of a 2-element list cleanly. -/
private theorem list_len_two_eq {α : Type} {l : List α} (h : l.length = 2) :
    ∃ a b, l = [a, b] := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at h
  exact ⟨a, b, rfl⟩

/-- Helper: membership in `t.take m` gives a strict index `< m` and `< t.length`. -/
private theorem mem_take_iff_getElem {α : Type} {t : List α} {m : Nat} {y : α}
    (hy : y ∈ t.take m) : ∃ j < m, ∃ hj : j < t.length, y = t[j]'hj := by
  rcases List.mem_iff_getElem.1 hy with ⟨j, hj, rfl⟩
  have hjlen : j < min m t.length := by simpa [List.length_take] using hj
  exact ⟨j, (lt_min_iff.1 hjlen).1, (lt_min_iff.1 hjlen).2, by simp⟩

/-- Helper: extract the appended element when indexing at `≥ nodes.length`. -/
private theorem getElem?_snoc_tail {α : Type} {nodes : List α} {nd y : α} {i : Nat}
    (hni : ¬i < nodes.length) (h : (nodes ++ [nd])[i]? = some y) : i = nodes.length ∧ nd = y := by
  have hlt := getElem?_lt_length h; simp at hlt
  have hi : i = nodes.length := by omega
  subst hi; rw [List.getElem?_append_right le_rfl, Nat.sub_self] at h
  simp only [List.getElem?_cons_zero, Option.some.injEq] at h
  exact ⟨rfl, h⟩

/-- Helper: resolve the unique pair `(0, 1)` for `p < q` in `Fin [a, b].length`. -/
private theorem fin_pair_lt {a b : Nat} {p q : Fin ([a, b] : List Nat).length} (hpq : p.val < q.val) :
    [a, b][p.val]'p.isLt = a ∧ [a, b][q.val]'q.isLt = b := by
  have hp := p.isLt; have hq := q.isLt; simp only [List.length_cons, List.length_nil] at hp hq
  have hp0 : p.val = 0 := by omega
  have hq1 : q.val = 1 := by omega
  simp [hp0, hq1]

/-- Single shared extension theorem for `Circuit.PrefixOk` when appending one gate `nd`. -/
theorem Circuit.PrefixOk.snoc {n : Nat} {nodes : List (CircuitNode n)} (h : Circuit.PrefixOk nodes)
    (nd : CircuitNode n) (hch : ∀ c ∈ nd.children, c < nodes.length)
    (hdec : ∀ a b, nd = .andGate [a, b] → Disjoint (Circuit.varsAt nodes a) (Circuit.varsAt nodes b))
    (hdet : ∀ a b, nd = .orGate [a, b] →
      ∀ e : Entity n, ¬(Circuit.evalAt nodes e a = true ∧ Circuit.evalAt nodes e b = true))
    (hfit : (∀ ks, nd = .andGate ks → ks.length = 2) ∧ (∀ ks, nd = .orGate ks → ks.length = 2)) :
    Circuit.PrefixOk (nodes ++ [nd]) := by
  refine ⟨Circuit.WFPrefix_snoc h.wf nd hch, ?_, ?_, ?_⟩
  · intro i ks hndi p q hpq; by_cases hi : i < nodes.length
    · have hnd0 := (List.getElem?_append_left hi).symm.trans hndi
      have hlt0 := h.wf i hi (.andGate ks) hnd0
      have hp : ks[p] < nodes.length := Nat.lt_trans (hlt0 _ (List.getElem_mem p.isLt)) hi
      have hq : ks[q] < nodes.length := Nat.lt_trans (hlt0 _ (List.getElem_mem q.isLt)) hi
      rw [Circuit.varsAt_append h.wf hp, Circuit.varsAt_append h.wf hq]
      exact h.decomp i ks hnd0 p q hpq
    · obtain ⟨rfl, hndEq⟩ := getElem?_snoc_tail hi hndi; subst hndEq
      obtain ⟨a, b, rfl⟩ := list_len_two_eq (hfit.1 ks rfl); obtain ⟨hp', hq'⟩ := fin_pair_lt hpq
      change Disjoint (Circuit.varsAt (nodes ++ [.andGate [a, b]]) ([a, b][p.val]'p.isLt))
        (Circuit.varsAt (nodes ++ [.andGate [a, b]]) ([a, b][q.val]'q.isLt))
      rw [hp', hq', Circuit.varsAt_append h.wf (hch a (by simp [CircuitNode.children])),
        Circuit.varsAt_append h.wf (hch b (by simp [CircuitNode.children]))]; exact hdec a b rfl
  · intro i ks hndi p q hpq e; by_cases hi : i < nodes.length
    · have hnd0 := (List.getElem?_append_left hi).symm.trans hndi
      have hlt0 := h.wf i hi (.orGate ks) hnd0
      have hp : ks[p] < nodes.length := Nat.lt_trans (hlt0 _ (List.getElem_mem p.isLt)) hi
      have hq : ks[q] < nodes.length := Nat.lt_trans (hlt0 _ (List.getElem_mem q.isLt)) hi
      rw [Circuit.evalAt_append h.wf e hp, Circuit.evalAt_append h.wf e hq]
      exact h.det i ks hnd0 p q hpq e
    · obtain ⟨rfl, hndEq⟩ := getElem?_snoc_tail hi hndi; subst hndEq
      obtain ⟨a, b, rfl⟩ := list_len_two_eq (hfit.2 ks rfl); obtain ⟨hp', hq'⟩ := fin_pair_lt hpq
      change ¬(Circuit.evalAt (nodes ++ [.orGate [a, b]]) e ([a, b][p.val]'p.isLt) = true ∧
        Circuit.evalAt (nodes ++ [.orGate [a, b]]) e ([a, b][q.val]'q.isLt) = true)
      rw [hp', hq', Circuit.evalAt_append h.wf e (hch a (by simp [CircuitNode.children])),
        Circuit.evalAt_append h.wf e (hch b (by simp [CircuitNode.children]))]; exact hdet a b rfl e
  · intro i nd' hndi; by_cases hi : i < nodes.length
    · exact h.fanIn2 i nd' ((List.getElem?_append_left hi).symm.trans hndi)
    · obtain ⟨rfl, hndEq⟩ := getElem?_snoc_tail hi hndi; subst hndEq; exact hfit

/-- Specialized `PrefixOk.snoc` for `.var` and `.notGate` leaf/unary extensions. -/
private theorem Circuit.PrefixOk.snoc_var {n : Nat} {nodes : List (CircuitNode n)}
    (h : Circuit.PrefixOk nodes) (v : Fin n) : Circuit.PrefixOk (nodes ++ [.var v]) :=
  h.snoc (.var v) (fun _ h' => by simp [CircuitNode.children] at h') (fun _ _ h' => nomatch h')
    (fun _ _ h' => nomatch h') ⟨(fun _ h' => nomatch h'), (fun _ h' => nomatch h')⟩

/-- Specialized `PrefixOk.snoc` for `.notGate`. -/
private theorem Circuit.PrefixOk.snoc_not {n : Nat} {nodes : List (CircuitNode n)}
    (h : Circuit.PrefixOk nodes) {c : Nat} (hc : c < nodes.length) : Circuit.PrefixOk (nodes ++ [.notGate c]) :=
  h.snoc (.notGate c) (fun z hz => by simp [CircuitNode.children] at hz; subst hz; exact hc)
    (fun _ _ h' => nomatch h') (fun _ _ h' => nomatch h') ⟨(fun _ h' => nomatch h'), (fun _ h' => nomatch h')⟩

/-- Single shared extension theorem for `Circuit.SmoothPrefix` when appending one gate `nd`. -/
theorem Circuit.SmoothPrefix.snoc {n : Nat} {nodes : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix nodes) (hsm : Circuit.SmoothPrefix nodes) (nd : CircuitNode n)
    (hch : ∀ c ∈ nd.children, c < nodes.length)
    (hnd_sm : ∀ a b, nd = .orGate [a, b] → Circuit.varsAt nodes a = Circuit.varsAt nodes b)
    (hfit : ∀ ks, nd = .orGate ks → ks.length = 2) :
    Circuit.SmoothPrefix (nodes ++ [nd]) := by
  intro i ks hndi c hc; by_cases hi : i < nodes.length
  · have hnd0 := (List.getElem?_append_left hi).symm.trans hndi
    rw [Circuit.varsAt_append hwf (Nat.lt_trans (hwf i hi (.orGate ks) hnd0 c hc) hi), Circuit.varsAt_append hwf hi]
    exact hsm i ks hnd0 c hc
  · obtain ⟨rfl, hndEq⟩ := getElem?_snoc_tail hi hndi
    subst hndEq; obtain ⟨a, b, rfl⟩ := list_len_two_eq (hfit ks rfl)
    have ha := hch a (by simp [CircuitNode.children]); have hb := hch b (by simp [CircuitNode.children])
    have hnd_eq : (nodes ++ [.orGate [a, b]])[nodes.length]? = some (.orGate [a, b]) := by simp
    rw [Circuit.varsAt_orGate hnd_eq (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)]
    dsimp only [unionFinsets]; simp only [List.foldr_cons, List.foldr_nil]
    rw [Circuit.varsAt_append hwf ha, Circuit.varsAt_append hwf hb,
      hnd_sm a b rfl, Finset.union_empty, Finset.union_self]
    rcases List.mem_cons.1 hc with hc | hc
    · rw [hc, Circuit.varsAt_append hwf ha, hnd_sm a b rfl]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rw [hc, Circuit.varsAt_append hwf hb]

/-- Specialized `SmoothPrefix.snoc` for `.var`. -/
private theorem Circuit.SmoothPrefix.snoc_var {n : Nat} {nodes : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix nodes) (hsm : Circuit.SmoothPrefix nodes) (v : Fin n) :
    Circuit.SmoothPrefix (nodes ++ [.var v]) :=
  Circuit.SmoothPrefix.snoc hwf hsm (.var v) (fun _ h' => by simp [CircuitNode.children] at h')
    (fun _ _ h' => nomatch h') (fun _ h' => nomatch h')

/-- Specialized `SmoothPrefix.snoc` for `.notGate`. -/
private theorem Circuit.SmoothPrefix.snoc_not {n : Nat} {nodes : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix nodes) (hsm : Circuit.SmoothPrefix nodes) {c : Nat} (hc : c < nodes.length) :
    Circuit.SmoothPrefix (nodes ++ [.notGate c]) :=
  Circuit.SmoothPrefix.snoc hwf hsm (.notGate c)
    (fun z hz => by simp [CircuitNode.children] at hz; subst hz; exact hc)
    (fun _ _ h' => nomatch h') (fun _ h' => nomatch h')

/-- Fold-left step building a binary conjunction or disjunction gate (`isAnd = true` for `∧`). -/
private def binGateFold {n : Nat} (isAnd : Bool) (st : List (CircuitNode n) × Nat) (b : Nat) :
    List (CircuitNode n) × Nat :=
  (st.1 ++ [if isAnd then .andGate [st.2, b] else .orGate [st.2, b]], st.1.length)

/-- Binarize an arbitrary-arity `andGate` child list into fan-in-2 conjunctions. -/
def binAndAux {n : Nat} (acc : List (CircuitNode n)) (cTrue : Nat) :
    List Nat → List (CircuitNode n) × Nat
  | [] => (acc, cTrue)
  | a :: t => t.foldl (binGateFold true) (acc, a)

/-- Binarize an arbitrary-arity `orGate` child list into fan-in-2 disjunctions. -/
def binOrAux {n : Nat} (acc : List (CircuitNode n)) (cFalse : Nat) :
    List Nat → List (CircuitNode n) × Nat
  | [] => (acc, cFalse)
  | a :: t => t.foldl (binGateFold false) (acc, a)

/-- Shared specification for binarizing arbitrary-arity `andGate` / `orGate` lists. -/
private theorem binGateAux_spec {n : Nat} (isAnd : Bool) (acc : List (CircuitNode n))
    (cUnit : Nat) (hcU : cUnit < acc.length) (hcU_node : acc[cUnit]? = some (.const isAnd))
    (hok : Circuit.PrefixOk acc) (kids : List Nat) (hk_lt : ∀ c ∈ kids, c < acc.length)
    (hk_ok : ∀ p q : Fin kids.length, p.val < q.val →
      (isAnd = true → Disjoint (Circuit.varsAt acc kids[p]) (Circuit.varsAt acc kids[q])) ∧
      (isAnd = false → ∀ e : Entity n,
        ¬(Circuit.evalAt acc e kids[p] = true ∧ Circuit.evalAt acc e kids[q] = true))) :
    let res := match kids with | [] => (acc, cUnit) | a :: t => t.foldl (binGateFold isAnd) (acc, a)
    (∃ suf, res.1 = acc ++ suf) ∧ res.1.length ≤ acc.length + kids.length ∧ res.2 < res.1.length ∧
    Circuit.PrefixOk res.1 ∧
    (∀ e : Entity n, Circuit.evalAt res.1 e res.2 =
      if isAnd then kids.all (Circuit.evalAt acc e) else kids.any (Circuit.evalAt acc e)) ∧
    Circuit.varsAt res.1 res.2 = unionFinsets kids (Circuit.varsAt acc) := by
  cases kids with
  | nil => exact ⟨⟨[], by simp⟩, by simp, hcU, hok,
      fun e => by rw [Circuit.evalAt_const _ e hcU_node]; cases isAnd <;> rfl,
      by rw [Circuit.varsAt_const _ hcU_node]; rfl⟩
  | cons a t =>
    let inv := fun (m : Nat) (st : List (CircuitNode n) × Nat) =>
      (∃ suf, st.1 = acc ++ suf) ∧ st.1.length ≤ acc.length + m ∧ st.2 < st.1.length ∧ Circuit.PrefixOk st.1 ∧
      (∀ e : Entity n, Circuit.evalAt st.1 e st.2 =
        if isAnd then (a :: t.take m).all (Circuit.evalAt acc e) else (a :: t.take m).any (Circuit.evalAt acc e)) ∧
      Circuit.varsAt st.1 st.2 = unionFinsets (a :: t.take m) (Circuit.varsAt acc)
    have hfold : ∀ m ≤ t.length, inv m ((t.take m).foldl (binGateFold isAnd) (acc, a)) := by
      intro m hm; induction m with
    | zero => simp only [List.take_zero, List.foldl_nil, inv]; exact ⟨⟨[], by simp⟩, by omega, hk_lt a (by simp), hok,
        fun e => by cases isAnd <;> simp, by simp [unionFinsets]⟩
    | succ m ih =>
      have hm0 : m < t.length := hm; obtain ⟨⟨suf, hsuf⟩, hlen, hcur, hok1, hev1, hvars1⟩ := ih (Nat.le_of_lt hm0)
      rw [List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      set st := (t.take m).foldl (binGateFold isAnd) (acc, a); set b := t[m]'hm0
      have hb_acc : b < acc.length := hk_lt b (by simp [b])
      have hb1 : b < st.1.length := by rw [hsuf]; simp; omega
      let gate : CircuitNode n := if isAnd then .andGate [st.2, b] else .orGate [st.2, b]
      have hchG : ∀ z ∈ gate.children, z < st.1.length := fun z hz => by
        cases isAnd <;> simp [gate, CircuitNode.children] at hz <;> rcases hz with rfl | rfl <;> assumption
      have hchL : ∀ z ∈ [st.2, b], z < st.1.length := fun z hz => by
        simp at hz; rcases hz with rfl | rfl <;> assumption
      have hok2 : Circuit.PrefixOk (st.1 ++ [gate]) := by
        cases isAnd with
        | true =>
          have hdisj : Disjoint (Circuit.varsAt st.1 st.2) (Circuit.varsAt st.1 b) := by
            rw [hvars1, hsuf, Circuit.varsAt_append hok.wf hb_acc, Finset.disjoint_left]
            intro x hx1 hx2; rw [mem_unionFinsets] at hx1; rcases hx1 with ⟨y, hy, hxy⟩
            rcases List.mem_cons.1 hy with rfl | hyT
            · exact Finset.disjoint_left.1 ((hk_ok ⟨0, by simp⟩ ⟨m + 1, by simp; exact hm0⟩ (by simp)).1 rfl) hxy hx2
            · obtain ⟨j, hjm, hjt, rfl⟩ := mem_take_iff_getElem hyT
              exact Finset.disjoint_left.1
                ((hk_ok ⟨j + 1, by simp; exact hjt⟩ ⟨m + 1, by simp; exact hm0⟩ (by simp [hjm])).1 rfl) hxy hx2
          exact hok1.snoc gate hchG (fun x y h' => by
              rcases (by simpa [gate] using h' : st.2 = x ∧ b = y) with ⟨rfl, rfl⟩; exact hdisj)
            (fun _ _ h' => nomatch h')
            ⟨(fun _ h' => by simp only [gate] at h'; injection h' with h'; subst h'; rfl), (fun _ h' => nomatch h')⟩
        | false =>
          have hdet : ∀ e : Entity n, ¬(Circuit.evalAt st.1 e st.2 = true ∧ Circuit.evalAt st.1 e b = true) :=
            fun e ⟨hcurT, hbT⟩ => by
              rw [show Circuit.evalAt st.1 e st.2 = (a :: t.take m).any (Circuit.evalAt acc e) by simpa using hev1 e,
                List.any_eq_true] at hcurT; rw [hsuf, Circuit.evalAt_append hok.wf e hb_acc] at hbT
              rcases hcurT with ⟨y, hy, hyT⟩; rcases List.mem_cons.1 hy with rfl | hyT'
              · exact (hk_ok ⟨0, by simp⟩ ⟨m + 1, by simp; exact hm0⟩ (by simp)).2 rfl e ⟨hyT, hbT⟩
              · obtain ⟨j, hjm, hjt, rfl⟩ := mem_take_iff_getElem hyT'
                exact (hk_ok ⟨j + 1, by simp; exact hjt⟩ ⟨m + 1, by simp; exact hm0⟩ (by simp [hjm])).2
                  rfl e ⟨hyT, hbT⟩
          exact hok1.snoc gate hchG (fun _ _ h' => nomatch h') (fun x y h' => by
              rcases (by simpa [gate] using h' : st.2 = x ∧ b = y) with ⟨rfl, rfl⟩; exact hdet)
            ⟨(fun _ h' => nomatch h'), (fun _ h' => by simp only [gate] at h'; injection h' with h'; subst h'; rfl)⟩
      have hnd : (st.1 ++ [gate])[st.1.length]? = some gate := by simp
      simp only [binGateFold, inv]
      refine ⟨⟨suf ++ [gate], by rw [hsuf, List.append_assoc]⟩,
        by simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega, by simp, hok2,
        fun e => ?_, ?_⟩
      · have hevF := hev1 e
        have hdrop : ∀ z ∈ [st.2, b], Circuit.evalAt (st.1 ++ [gate]) e z = Circuit.evalAt st.1 e z :=
          fun z hz => Circuit.evalAt_append hok1.wf e (hchL z hz)
        cases isAnd with
        | true =>
          rw [Circuit.evalAt_andGate (hnd : (st.1 ++ [gate])[st.1.length]? = some (.andGate [st.2, b])) hchL,
            List.all_cons, List.all_cons, List.all_nil, Bool.and_true, hdrop _ (by simp), hdrop _ (by simp),
            hsuf, Circuit.evalAt_append hok.wf e hb_acc, ← hsuf,
            show Circuit.evalAt st.1 e st.2 = (a :: t.take m).all (Circuit.evalAt acc e) by simpa using hevF,
            List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, ← List.cons_append, List.all_append]
          simp [b]
        | false =>
          rw [Circuit.evalAt_orGate (hnd : (st.1 ++ [gate])[st.1.length]? = some (.orGate [st.2, b])) hchL,
            List.any_cons, List.any_cons, List.any_nil, Bool.or_false, hdrop _ (by simp), hdrop _ (by simp),
            hsuf, Circuit.evalAt_append hok.wf e hb_acc, ← hsuf,
            show Circuit.evalAt st.1 e st.2 = (a :: t.take m).any (Circuit.evalAt acc e) by simpa using hevF,
            List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, ← List.cons_append, List.any_append]
          simp [b]
      · have hv_eq : Circuit.varsAt (st.1 ++ [gate]) st.1.length = Circuit.varsAt st.1 st.2 ∪ Circuit.varsAt acc b := by
          cases isAnd with
          | true =>
            rw [Circuit.varsAt_andGate (hnd : (st.1 ++ [gate])[st.1.length]? = some (.andGate [st.2, b])) hchL]
            dsimp only [unionFinsets]; simp only [List.foldr_cons, List.foldr_nil]
            rw [Circuit.varsAt_append hok1.wf hcur, Circuit.varsAt_append hok1.wf hb1, hsuf,
              Circuit.varsAt_append hok.wf hb_acc, Finset.union_empty]
          | false =>
            rw [Circuit.varsAt_orGate (hnd : (st.1 ++ [gate])[st.1.length]? = some (.orGate [st.2, b])) hchL]
            dsimp only [unionFinsets]; simp only [List.foldr_cons, List.foldr_nil]
            rw [Circuit.varsAt_append hok1.wf hcur, Circuit.varsAt_append hok1.wf hb1, hsuf,
              Circuit.varsAt_append hok.wf hb_acc, Finset.union_empty]
        rw [hv_eq, hvars1, List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some]
        dsimp only [unionFinsets]; rw [List.foldr_cons]
        change Circuit.varsAt acc a ∪ unionFinsets (t.take m) (Circuit.varsAt acc) ∪ Circuit.varsAt acc b =
          Circuit.varsAt acc a ∪ unionFinsets (t.take m ++ [t[m]]) (Circuit.varsAt acc)
        rw [unionFinsets_append, show unionFinsets [t[m]] (Circuit.varsAt acc) = Circuit.varsAt acc b from
          Finset.union_empty _, Finset.union_assoc]
    have hall := hfold t.length le_rfl; dsimp only [inv] at hall; rw [List.take_length] at hall
    exact ⟨hall.1, by simp only [List.length_cons] at hall ⊢; omega, hall.2.2.1, hall.2.2.2.1,
      hall.2.2.2.2.1, hall.2.2.2.2.2⟩

/-- Specification of `binAndAux`: extension, linear size, `PrefixOk`, `evalAt`, and `varsAt`. -/
theorem binAndAux_spec {n : Nat} (acc : List (CircuitNode n)) (cTrue : Nat)
    (hcT : cTrue < acc.length) (hcT_node : acc[cTrue]? = some (.const true))
    (hok : Circuit.PrefixOk acc) (kids : List Nat) (hk_lt : ∀ c ∈ kids, c < acc.length)
    (hk_disj : ∀ p q : Fin kids.length, p.val < q.val →
      Disjoint (Circuit.varsAt acc kids[p]) (Circuit.varsAt acc kids[q])) :
    let res := binAndAux acc cTrue kids
    (∃ suf, res.1 = acc ++ suf) ∧ res.1.length ≤ acc.length + kids.length ∧ res.2 < res.1.length ∧
    Circuit.PrefixOk res.1 ∧
    (∀ e : Entity n, Circuit.evalAt res.1 e res.2 = kids.all (Circuit.evalAt acc e)) ∧
    Circuit.varsAt res.1 res.2 = unionFinsets kids (Circuit.varsAt acc) := by
  have h := binGateAux_spec true acc cTrue hcT hcT_node hok kids hk_lt
    (fun p q hpq => ⟨fun _ => hk_disj p q hpq, fun h' => Bool.noConfusion h'⟩)
  cases kids <;> simpa [binAndAux] using h

/-- Specification of `binOrAux`: extension, linear size, `PrefixOk`, `evalAt`, and `varsAt`. -/
theorem binOrAux_spec {n : Nat} (acc : List (CircuitNode n)) (cFalse : Nat)
    (hcF : cFalse < acc.length) (hcF_node : acc[cFalse]? = some (.const false))
    (hok : Circuit.PrefixOk acc) (kids : List Nat) (hk_lt : ∀ c ∈ kids, c < acc.length)
    (hk_det : ∀ p q : Fin kids.length, p.val < q.val →
      ∀ e : Entity n, ¬(Circuit.evalAt acc e kids[p] = true ∧ Circuit.evalAt acc e kids[q] = true)) :
    let res := binOrAux acc cFalse kids
    (∃ suf, res.1 = acc ++ suf) ∧ res.1.length ≤ acc.length + kids.length ∧ res.2 < res.1.length ∧
    Circuit.PrefixOk res.1 ∧
    (∀ e : Entity n, Circuit.evalAt res.1 e res.2 = kids.any (Circuit.evalAt acc e)) ∧
    Circuit.varsAt res.1 res.2 = unionFinsets kids (Circuit.varsAt acc) := by
  have h := binGateAux_spec false acc cFalse hcF hcF_node hok kids hk_lt
    (fun p q hpq => ⟨fun h' => Bool.noConfusion h', fun _ => hk_det p q hpq⟩)
  cases kids <;> simpa [binOrAux] using h

/-- Helper: extend a gate-index map by appending suffix gates with one mapped index `newIdx`. -/
private theorem map_extend_snoc {n m : Nat} {acc suf : List (CircuitNode n)} {imap : List Nat}
    {nodes : List (CircuitNode n)} (hwf : Circuit.WFPrefix acc) (hmlen : imap.length = m)
    (hmap : ∀ k < m, ∃ k' < acc.length, imap[k]? = some k' ∧
      (∀ e, Circuit.evalAt acc e k' = Circuit.evalAt nodes e k) ∧
      Circuit.varsAt acc k' = Circuit.varsAt nodes k)
    {newIdx : Nat} (hlt : newIdx < (acc ++ suf).length)
    (hev : ∀ e, Circuit.evalAt (acc ++ suf) e newIdx = Circuit.evalAt nodes e m)
    (hvars : Circuit.varsAt (acc ++ suf) newIdx = Circuit.varsAt nodes m) :
    ∀ k < m + 1, ∃ k' < (acc ++ suf).length, (imap ++ [newIdx])[k]? = some k' ∧
      (∀ e, Circuit.evalAt (acc ++ suf) e k' = Circuit.evalAt nodes e k) ∧
      Circuit.varsAt (acc ++ suf) k' = Circuit.varsAt nodes k := by
  intro k hk
  by_cases hkm : k < m
  · obtain ⟨k', hk', hget, hevk, hvk⟩ := hmap k hkm
    exact ⟨k', by simp; omega, by rw [List.getElem?_append_left (by rw [hmlen]; exact hkm)]; exact hget,
      fun e => by rw [Circuit.evalAt_append hwf e hk', hevk e],
      by rw [Circuit.varsAt_append hwf hk', hvk]⟩
  · have hkEq : k = m := by omega
    subst hkEq; rw [List.getElem?_append_right (by rw [hmlen]), hmlen, Nat.sub_self]
    exact ⟨newIdx, hlt, rfl, hev, hvars⟩

/-- Helper: mapped `List.all` / `List.any` congruence for `binarizeCircuit_spec`. -/
private theorem bin_map_bool {n : Nat} (isAll : Bool) (acc nodes : List (CircuitNode n))
    (imap : List Nat) (e : Entity n) (kids : List Nat)
    (h : ∀ c ∈ kids, ∃ c' < acc.length, imap.getD c 1 = c' ∧
      Circuit.evalAt acc e c' = Circuit.evalAt nodes e c) :
    (if isAll then (kids.map fun c => imap.getD c 1).all (Circuit.evalAt acc e)
     else (kids.map fun c => imap.getD c 1).any (Circuit.evalAt acc e)) =
      if isAll then kids.all (Circuit.evalAt nodes e) else kids.any (Circuit.evalAt nodes e) := by
  induction kids with
  | nil => cases isAll <;> rfl
  | cons a t ih =>
    obtain ⟨a', _, hga, heva⟩ := h a (by simp)
    have ht := ih fun c hc => h c (by simp [hc])
    cases isAll
    · change ((a :: t).map fun c => imap.getD c 1).any (Circuit.evalAt acc e) =
        (a :: t).any (Circuit.evalAt nodes e)
      change (t.map fun c => imap.getD c 1).any (Circuit.evalAt acc e) =
        t.any (Circuit.evalAt nodes e) at ht
      rw [List.map_cons, List.any_cons, List.any_cons, hga, heva, ht]
    · change ((a :: t).map fun c => imap.getD c 1).all (Circuit.evalAt acc e) =
        (a :: t).all (Circuit.evalAt nodes e)
      change (t.map fun c => imap.getD c 1).all (Circuit.evalAt acc e) =
        t.all (Circuit.evalAt nodes e) at ht
      rw [List.map_cons, List.all_cons, List.all_cons, hga, heva, ht]

/-- Helper: mapped `unionFinsets` congruence for `binarizeCircuit_spec`. -/
private theorem bin_map_vars {n : Nat} (acc nodes : List (CircuitNode n)) (imap : List Nat)
    (kids : List Nat)
    (h : ∀ c ∈ kids, ∃ c' < acc.length, imap.getD c 1 = c' ∧
      Circuit.varsAt acc c' = Circuit.varsAt nodes c) :
    unionFinsets (kids.map fun c => imap.getD c 1) (Circuit.varsAt acc) =
      unionFinsets kids (Circuit.varsAt nodes) := by
  induction kids with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨a', _, hga, hva⟩ := h a (by simp)
    simp only [List.map_cons, unionFinsets, List.foldr_cons, hga, hva]
    exact congrArg _ (ih fun c hc => h c (by simp [hc]))

/-- Helper: map child gate indices and lift `evalAt`/`varsAt` across `binStep`. -/
private theorem binStep_kids_props {n m : Nat} {acc nodes : List (CircuitNode n)} {imap : List Nat}
    (hmap : ∀ k < m, ∃ k' < acc.length, imap[k]? = some k' ∧
      (∀ e, Circuit.evalAt acc e k' = Circuit.evalAt nodes e k) ∧
      Circuit.varsAt acc k' = Circuit.varsAt nodes k)
    (kids : List Nat) (hch : ∀ c ∈ kids, c < m) :
    let kids' := kids.map fun c => imap.getD c 1
    (∀ j (hj : j < kids.length), ∃ k' < acc.length, imap.getD (kids[j]'hj) 1 = k' ∧
      (∀ e, Circuit.evalAt acc e k' = Circuit.evalAt nodes e (kids[j]'hj)) ∧
      Circuit.varsAt acc k' = Circuit.varsAt nodes (kids[j]'hj)) ∧
    (∀ z ∈ kids', z < acc.length) ∧
    (∀ e c, c ∈ kids → ∃ c' < acc.length, imap.getD c 1 = c' ∧
      Circuit.evalAt acc e c' = Circuit.evalAt nodes e c) ∧
    (∀ c ∈ kids, ∃ c' < acc.length, imap.getD c 1 = c' ∧
      Circuit.varsAt acc c' = Circuit.varsAt nodes c) := by
  have hkm : ∀ j (hj : j < kids.length), ∃ k' < acc.length, imap.getD (kids[j]'hj) 1 = k' ∧
      (∀ e, Circuit.evalAt acc e k' = Circuit.evalAt nodes e (kids[j]'hj)) ∧
      Circuit.varsAt acc k' = Circuit.varsAt nodes (kids[j]'hj) := fun j hj => by
    obtain ⟨k', hk', hget, hev, hv⟩ := hmap _ (hch _ (List.getElem_mem hj))
    exact ⟨k', hk', by simp [List.getD, hget], hev, hv⟩
  refine ⟨hkm, fun z hz => ?_, fun e c hc => ?_, fun c hc => ?_⟩
  · rcases List.mem_map.1 hz with ⟨c, hc, rfl⟩
    rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
    obtain ⟨k', hk', hk'eq, _⟩ := hkm j hj; rw [hk'eq]; exact hk'
  · rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
    obtain ⟨k', hk', hge, hev, _⟩ := hkm j hj; exact ⟨k', hk', hge, hev e⟩
  · rcases List.mem_iff_getElem.1 hc with ⟨j, hj, rfl⟩
    obtain ⟨k', hk', hge, _, hv⟩ := hkm j hj; exact ⟨k', hk', hge, hv⟩

/-- Single-pass binarization step for `binarizeCircuit`. -/
private def binStep {n : Nat} (st : List (CircuitNode n) × List Nat) (nd : CircuitNode n) :
    List (CircuitNode n) × List Nat :=
  let acc := st.1; let imap := st.2
  match nd with
  | .const b => (acc, imap ++ [if b then 0 else 1])
  | .var v => (acc ++ [.var v], imap ++ [acc.length])
  | .notGate c => (acc ++ [.notGate (imap.getD c 1)], imap ++ [acc.length])
  | .andGate kids => let res := binAndAux acc 0 (kids.map fun c => imap.getD c 1); (res.1, imap ++ [res.2])
  | .orGate kids => let res := binOrAux acc 1 (kids.map fun c => imap.getD c 1); (res.1, imap ++ [res.2])

/-- Convert any `Circuit` into an equivalent fan-in-2 `Circuit` in linear time (Algorithms 1 & 2,
Line 1). Preserves `WellFormed` and `IsDetDecomp` with `size ≤ edgeSize + size + 2`. -/
def binarizeCircuit {n : Nat} (C : Circuit n) : Circuit n :=
  let st := C.nodes.foldl binStep ([.const true, .const false], [])
  ⟨st.1, st.2.getD C.root 1⟩

/-- Initial two-constant table `[.const true, .const false]` satisfies `PrefixOk`. -/
private theorem init_prefix_ok {n : Nat} : Circuit.PrefixOk ([.const true, .const false] : List (CircuitNode n)) :=
  ⟨fun i _ _ hnd c hc => by rcases i with _ | _ | _ <;> simp at hnd <;> (subst hnd; simp [CircuitNode.children] at hc),
   fun i _ hnd => by rcases i with _ | _ | _ <;> simp at hnd,
   fun i _ hnd => by rcases i with _ | _ | _ <;> simp at hnd,
   fun i _ hnd => by rcases i with _ | _ | _ <;> simp at hnd <;>
     (subst hnd; exact ⟨(fun _ h' => nomatch h'), (fun _ h' => nomatch h')⟩)⟩

/-- Initial two-constant table `[.const true, .const false]` satisfies `SmoothPrefix`. -/
private theorem init_smooth_prefix {n : Nat} :
    Circuit.SmoothPrefix ([.const true, .const false] : List (CircuitNode n)) :=
  fun i _ hnd => by rcases i with _ | _ | _ <;> simp at hnd

/-- Invariant maintained across `binStep` prefix iterations. -/
private def binInv {n : Nat} (C : Circuit n) (m : Nat) (st : List (CircuitNode n) × List Nat) : Prop :=
  st.2.length = m ∧ 2 ≤ st.1.length ∧ st.1[0]? = some (.const true) ∧
  st.1[1]? = some (.const false) ∧ Circuit.PrefixOk st.1 ∧
  st.1.length ≤ 2 + m + ((C.nodes.take m).map CircuitNode.arity).sum ∧
  ∀ k < m, ∃ k' < st.1.length, st.2[k]? = some k' ∧
    (∀ e, Circuit.evalAt st.1 e k' = Circuit.evalAt C.nodes e k) ∧
    Circuit.varsAt st.1 k' = Circuit.varsAt C.nodes k

/-- Shared step update helper for `binarizeCircuit_spec`. -/
private theorem bin_inv_step {n m : Nat} {C : Circuit n} {acc : List (CircuitNode n)} {imap : List Nat}
    (hm0 : m < C.nodes.length) (h : binInv C m (acc, imap)) {suf : List (CircuitNode n)}
    (hok' : Circuit.PrefixOk (acc ++ suf)) (hsuf_len : suf.length ≤ 1 + (C.nodes[m]'hm0).arity)
    {newIdx : Nat} (hlt : newIdx < (acc ++ suf).length)
    (hev : ∀ e, Circuit.evalAt (acc ++ suf) e newIdx = Circuit.evalAt C.nodes e m)
    (hvs : Circuit.varsAt (acc ++ suf) newIdx = Circuit.varsAt C.nodes m) :
    binInv C (m + 1) (acc ++ suf, imap ++ [newIdx]) := by
  dsimp only [binInv] at h
  obtain ⟨hmlen, h2, h0, h1, hok, hsz, hmap⟩ := h
  have hCm : C.nodes[m]? = some (C.nodes[m]'hm0) := List.getElem?_eq_getElem hm0
  have hsum_step : ((C.nodes.take (m + 1)).map CircuitNode.arity).sum =
      ((C.nodes.take m).map CircuitNode.arity).sum + (C.nodes[m]'hm0).arity := by
    rw [List.take_add_one, hCm, Option.toList_some, List.map_append, List.sum_append]; simp
  exact ⟨by simp [hmlen], by simp; omega,
    by rw [List.getElem?_append_left (by omega)]; exact h0,
    by rw [List.getElem?_append_left (by omega)]; exact h1, hok',
    by simp only [List.length_append] at *; rw [hsum_step]; omega,
    map_extend_snoc hok.wf hmlen hmap hlt hev hvs⟩

/-- Correctness and linear size bound for `binarizeCircuit`. -/
theorem binarizeCircuit_spec {n : Nat} {C : Circuit n} (h : C.IsDetDecomp) :
    (binarizeCircuit C).IsDetDecomp ∧ (binarizeCircuit C).IsFanInTwo ∧
    (binarizeCircuit C).size ≤ C.edgeSize + C.size + 2 ∧
    ∀ e : Entity n, (binarizeCircuit C).eval e = C.eval e ∧ (binarizeCircuit C).vars = C.vars := by
  have hfold : ∀ m ≤ C.nodes.length,
      binInv C m ((C.nodes.take m).foldl binStep ([.const true, .const false], [])) := by
    intro m hm; induction m with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, binInv, List.length_nil, List.length_cons, List.map_nil, List.sum_nil]
      exact ⟨trivial, by omega, rfl, rfl, init_prefix_ok, by omega, fun k hk => by omega⟩
    | succ m ih =>
      have hm0 : m < C.nodes.length := hm
      rw [List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rcases hst : (C.nodes.take m).foldl binStep ([.const true, .const false], []) with ⟨acc, imap⟩
      have hih := ih (Nat.le_of_lt hm0); rw [hst] at hih; dsimp only [binInv] at hih
      obtain ⟨_, h2, h0, h1, hok, _, hmap⟩ := id hih
      have hCm : C.nodes[m]? = some (C.nodes[m]'hm0) := List.getElem?_eq_getElem hm0
      have hwf_child : ∀ c ∈ (C.nodes[m]'hm0).children, c < m := h.1.2 m (C.nodes[m]'hm0) hCm
      cases hnd : C.nodes[m]'hm0 with
      | const b =>
        simp only [binStep]; have hlt01 : (if b then 0 else 1) < (acc ++ []).length := by cases b <;> simp <;> omega
        have hevC : ∀ e, Circuit.evalAt (acc ++ []) e (if b then 0 else 1) = Circuit.evalAt C.nodes e m := fun e => by
          rw [List.append_nil]; cases b <;>
            simp [Circuit.evalAt_const _ e h0, Circuit.evalAt_const _ e h1, Circuit.evalAt_const _ e (hnd ▸ hCm)]
        have hvsC : Circuit.varsAt (acc ++ []) (if b then 0 else 1) = Circuit.varsAt C.nodes m := by
          rw [List.append_nil]; cases b <;>
            simp [Circuit.varsAt_const _ h0, Circuit.varsAt_const _ h1, Circuit.varsAt_const _ (hnd ▸ hCm)]
        have hstep := bin_inv_step hm0 hih (suf := []) (by simpa using hok) (by simp)
          (newIdx := if b then 0 else 1) hlt01 hevC hvsC
        rwa [List.append_nil] at hstep
      | var v =>
        have hnode : (acc ++ [.var v])[acc.length]? = some (.var v) := by simp
        exact bin_inv_step hm0 hih (suf := [.var v]) (hok.snoc_var v) (by simp) (newIdx := acc.length) (by simp)
          (fun e => by rw [Circuit.evalAt_var _ e hnode, Circuit.evalAt_var _ e (hnd ▸ hCm)])
          (by rw [Circuit.varsAt_var _ hnode, Circuit.varsAt_var _ (hnd ▸ hCm)])
      | notGate c =>
        have hcm := hwf_child c (by simp [hnd, CircuitNode.children])
        obtain ⟨c', hc', hgetc, hevc, hvc⟩ := hmap c hcm
        simp only [binStep]; rw [show imap.getD c 1 = c' by simp [List.getD, hgetc]]
        exact bin_inv_step hm0 hih (suf := [.notGate c']) (hok.snoc_not hc')
          (by simp [hnd, CircuitNode.arity]) (newIdx := acc.length) (by simp)
          (fun e => by rw [Circuit.evalAt_notGate _ e (by simp) hc', Circuit.evalAt_notGate _ e (hnd ▸ hCm) hcm,
            Circuit.evalAt_append hok.wf e hc', hevc e])
          (by rw [Circuit.varsAt_notGate _ (by simp) hc', Circuit.varsAt_notGate _ (hnd ▸ hCm) hcm,
            Circuit.varsAt_append hok.wf hc', hvc])
      | andGate kids =>
        simp only [binStep]; let kids' := kids.map fun c => imap.getD c 1
        obtain ⟨hkids_map, hkl, hkids_c, hkids_v⟩ :=
          binStep_kids_props hmap kids (fun c hc => hwf_child c (by simp [hnd, CircuitNode.children, hc]))
        obtain ⟨⟨suf, hsuf⟩, hlen, hres2, hok1, hev1, hvars1⟩ := binAndAux_spec acc 0 (by omega) h0 hok kids' hkl
          fun p q hpq => by
            have hpL : p.val < kids.length := by simpa [kids'] using p.isLt
            have hqL : q.val < kids.length := by simpa [kids'] using q.isLt
            obtain ⟨_, _, hkpEq, _, hvP⟩ := hkids_map p.val hpL; obtain ⟨_, _, hkqEq, _, hvQ⟩ := hkids_map q.val hqL
            change Disjoint (Circuit.varsAt acc (kids'[p.val]'p.isLt)) (Circuit.varsAt acc (kids'[q.val]'q.isLt))
            simp only [kids', List.getElem_map, hkpEq, hkqEq, hvP, hvQ]
            exact h.2.1 m kids (hnd ▸ hCm) ⟨p.val, hpL⟩ ⟨q.val, hqL⟩ hpq
        set res := binAndAux acc 0 kids'; rw [hsuf, List.length_append] at hlen
        have hstep := bin_inv_step hm0 hih (suf := suf) (hsuf ▸ hok1)
          (by simp only [kids', List.length_map] at hlen; simp [hnd, CircuitNode.arity]; omega)
          (newIdx := res.2) (hsuf ▸ hres2)
          (fun e => by
            have hb : kids'.all (Circuit.evalAt acc e) = kids.all (Circuit.evalAt C.nodes e) := by
              simpa [kids'] using bin_map_bool true acc C.nodes imap e kids (hkids_c e)
            rw [← hsuf, hev1 e, hb, Circuit.evalAt_andGate (hnd ▸ hCm)
              (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))])
          (by rw [← hsuf, hvars1, bin_map_vars acc C.nodes imap kids hkids_v,
            Circuit.varsAt_andGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))])
        change binInv C (m + 1) (res.1, imap ++ [res.2]); rw [hsuf]; exact hstep
      | orGate kids =>
        simp only [binStep]; let kids' := kids.map fun c => imap.getD c 1
        obtain ⟨hkids_map, hkl, hkids_c, hkids_v⟩ :=
          binStep_kids_props hmap kids (fun c hc => hwf_child c (by simp [hnd, CircuitNode.children, hc]))
        obtain ⟨⟨suf, hsuf⟩, hlen, hres2, hok1, hev1, hvars1⟩ := binOrAux_spec acc 1 (by omega) h1 hok kids' hkl
          fun p q hpq e => by
            have hpL : p.val < kids.length := by simpa [kids'] using p.isLt
            have hqL : q.val < kids.length := by simpa [kids'] using q.isLt
            obtain ⟨_, _, hkpEq, heP, _⟩ := hkids_map p.val hpL; obtain ⟨_, _, hkqEq, heQ, _⟩ := hkids_map q.val hqL
            change ¬(Circuit.evalAt acc e (kids'[p.val]'p.isLt) = true ∧
              Circuit.evalAt acc e (kids'[q.val]'q.isLt) = true)
            simp only [kids', List.getElem_map, hkpEq, hkqEq, heP e, heQ e]
            exact h.2.2 m kids (hnd ▸ hCm) ⟨p.val, hpL⟩ ⟨q.val, hqL⟩ hpq e
        set res := binOrAux acc 1 kids'; rw [hsuf, List.length_append] at hlen
        have hstep := bin_inv_step hm0 hih (suf := suf) (hsuf ▸ hok1)
          (by simp only [kids', List.length_map] at hlen; simp [hnd, CircuitNode.arity]; omega)
          (newIdx := res.2) (hsuf ▸ hres2)
          (fun e => by
            have hb : kids'.any (Circuit.evalAt acc e) = kids.any (Circuit.evalAt C.nodes e) := by
              simpa [kids'] using bin_map_bool false acc C.nodes imap e kids (hkids_c e)
            rw [← hsuf, hev1 e, hb, Circuit.evalAt_orGate (hnd ▸ hCm)
              (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))])
          (by rw [← hsuf, hvars1, bin_map_vars acc C.nodes imap kids hkids_v,
            Circuit.varsAt_orGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))])
        change binInv C (m + 1) (res.1, imap ++ [res.2]); rw [hsuf]; exact hstep
  have hall := hfold C.nodes.length le_rfl; dsimp only [binInv] at hall; rw [List.take_length] at hall
  obtain ⟨_, _, _, _, hok, hsz, hmap⟩ := hall; obtain ⟨r', hr', hgetr, hevr, hvr⟩ := hmap C.root h.1.1
  have hrEq : (C.nodes.foldl binStep ([.const true, .const false], [])).2.getD C.root 1 = r' := by
    simp [List.getD, hgetr]
  refine ⟨⟨⟨by dsimp only [binarizeCircuit]; rw [hrEq]; exact hr',
    fun i nd hnd c hc => hok.wf i (getElem?_lt_length hnd) nd hnd c hc⟩, hok.decomp, hok.det⟩, hok.fanIn2,
    by dsimp only [binarizeCircuit, Circuit.size, Circuit.edgeSize]; omega,
    fun e => ⟨by dsimp only [Circuit.eval, binarizeCircuit]; rw [hrEq]; exact hevr e,
      by dsimp only [Circuit.vars, binarizeCircuit]; rw [hrEq]; exact hvr⟩⟩

/-- Append `(v ∨ ¬v)` and conjoin with `cur` for one missing variable `v`. -/
private def smoothAddVar {n : Nat} (st : List (CircuitNode n) × Nat) (v : Fin n) :
    List (CircuitNode n) × Nat :=
  let acc := st.1; let cur := st.2; let b0 := acc.length
  (acc ++ [.var v, .notGate b0, .orGate [b0, b0 + 1], .andGate [cur, b0 + 2]], b0 + 3)

/-- Single-step specification of `smoothAddVar`. -/
private theorem smoothAddVar_spec {n : Nat} (acc : List (CircuitNode n)) (cur : Nat)
    (hcur : cur < acc.length) (hok : Circuit.PrefixOk acc) (hsm : Circuit.SmoothPrefix acc)
    (v : Fin n) (hv : v ∉ Circuit.varsAt acc cur) :
    let res := smoothAddVar (acc, cur) v
    (∃ suf, res.1 = acc ++ suf) ∧ res.1.length = acc.length + 4 ∧ res.2 < res.1.length ∧
    Circuit.PrefixOk res.1 ∧ Circuit.SmoothPrefix res.1 ∧
    (∀ e : Entity n, Circuit.evalAt res.1 e res.2 = Circuit.evalAt acc e cur) ∧
    Circuit.varsAt res.1 res.2 = insert v (Circuit.varsAt acc cur) := by
  let b0 := acc.length; let acc1 := acc ++ [.var v]; let acc2 := acc1 ++ [.notGate b0]
  let acc3 := acc2 ++ [.orGate [b0, b0 + 1]]; let acc4 := acc3 ++ [.andGate [cur, b0 + 2]]
  have h1 : acc1.length = b0 + 1 := by simp [acc1, b0]
  have h2 : acc2.length = b0 + 2 := by simp [acc2, h1]
  have h3 : acc3.length = b0 + 3 := by simp [acc3, h2]
  have hb0 : acc1[b0]? = some (.var v) := by simp [acc1, b0]
  have hn2 : acc2[b0 + 1]? = some (.notGate b0) := by dsimp only [acc2]; rw [← h1]; simp
  have ho3 : acc3[b0 + 2]? = some (.orGate [b0, b0 + 1]) := by dsimp only [acc3]; rw [← h2]; simp
  have ha4 : acc4[b0 + 3]? = some (.andGate [cur, b0 + 2]) := by dsimp only [acc4]; rw [← h3]; simp
  have hok1 := hok.snoc_var v; have hsm1 := Circuit.SmoothPrefix.snoc_var hok.wf hsm v
  have hok2 := hok1.snoc_not (show b0 < acc1.length by rw [h1]; omega)
  have hsm2 := Circuit.SmoothPrefix.snoc_not hok1.wf hsm1 (show b0 < acc1.length by rw [h1]; omega)
  have hev_or : ∀ e, Circuit.evalAt acc2 e b0 = e v ∧ Circuit.evalAt acc2 e (b0 + 1) = !(e v) := fun e => by
    rw [Circuit.evalAt_append hok1.wf e (by rw [h1]; omega), Circuit.evalAt_var _ e hb0,
      Circuit.evalAt_notGate _ e hn2 (by omega), Circuit.evalAt_append hok1.wf e (by rw [h1]; omega),
      Circuit.evalAt_var _ e hb0]; exact ⟨rfl, rfl⟩
  have hvs_or : Circuit.varsAt acc2 b0 = {v} ∧ Circuit.varsAt acc2 (b0 + 1) = {v} := by
    rw [Circuit.varsAt_append hok1.wf (by rw [h1]; omega), Circuit.varsAt_var _ hb0,
      Circuit.varsAt_notGate _ hn2 (by omega), Circuit.varsAt_append hok1.wf (by rw [h1]; omega),
      Circuit.varsAt_var _ hb0]; exact ⟨rfl, rfl⟩
  have hok3 := hok2.snoc (.orGate [b0, b0 + 1]) (fun c hc => by simp [CircuitNode.children] at hc; rw [h2]; omega)
    (fun _ _ h' => nomatch h') (fun a b h' e => by
      simp only [CircuitNode.orGate.injEq, List.cons.injEq, and_true] at h'; rcases h' with ⟨rfl, rfl⟩
      rw [(hev_or e).1, (hev_or e).2]; cases e v <;> simp)
    ⟨(fun _ h' => nomatch h'), (fun _ h' => by injection h' with h'; subst h'; rfl)⟩
  have hsm3 := Circuit.SmoothPrefix.snoc hok2.wf hsm2 (.orGate [b0, b0 + 1])
    (fun c hc => by simp [CircuitNode.children] at hc; rw [h2]; omega)
    (fun a b h' => by simp only [CircuitNode.orGate.injEq, List.cons.injEq, and_true] at h'
                      rcases h' with ⟨rfl, rfl⟩; exact hvs_or.1.trans hvs_or.2.symm)
    (fun _ h' => by injection h' with h'; subst h'; rfl)
  have hvc : Circuit.varsAt acc3 cur = Circuit.varsAt acc cur := by
    simp only [acc3, acc2, acc1, List.append_assoc]; exact Circuit.varsAt_append hok.wf hcur
  have hvt : Circuit.varsAt acc3 (b0 + 2) = {v} := by
    rw [Circuit.varsAt_orGate ho3 (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> omega)]
    simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [Circuit.varsAt_append hok2.wf (by rw [h2]; omega), Circuit.varsAt_append hok2.wf (by rw [h2]; omega),
      hvs_or.1, hvs_or.2, Finset.union_self]
  have hec : ∀ e, Circuit.evalAt acc3 e cur = Circuit.evalAt acc e cur := fun e => by
    simp only [acc3, acc2, acc1, List.append_assoc]; exact Circuit.evalAt_append hok.wf e hcur
  have het : ∀ e, Circuit.evalAt acc3 e (b0 + 2) = true := fun e => by
    rw [Circuit.evalAt_orGate ho3 (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> omega)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [Circuit.evalAt_append hok2.wf e (by rw [h2]; omega), Circuit.evalAt_append hok2.wf e (by rw [h2]; omega),
      (hev_or e).1, (hev_or e).2]; cases e v <;> rfl
  have hok4 := hok3.snoc (.andGate [cur, b0 + 2])
    (fun c hc => by simp [CircuitNode.children] at hc; rw [h3]; rcases hc with rfl | rfl <;> omega)
    (fun a b h' => by simp only [CircuitNode.andGate.injEq, List.cons.injEq, and_true] at h'
                      rcases h' with ⟨rfl, rfl⟩; rw [hvc, hvt]; exact Finset.disjoint_singleton_right.2 hv)
    (fun _ _ h' => nomatch h') ⟨(fun _ h' => by injection h' with h'; subst h'; rfl), (fun _ h' => nomatch h')⟩
  have hsm4 := Circuit.SmoothPrefix.snoc hok3.wf hsm3 (.andGate [cur, b0 + 2])
    (fun c hc => by simp [CircuitNode.children] at hc; rw [h3]; rcases hc with rfl | rfl <;> omega)
    (fun _ _ h' => nomatch h') (fun _ h' => nomatch h')
  dsimp only
  rw [show (smoothAddVar (acc, cur) v).1 = acc4 by
    simp [smoothAddVar, acc4, acc3, acc2, acc1, b0, List.append_assoc]]
  refine ⟨⟨[.var v, .notGate b0, .orGate [b0, b0 + 1], .andGate [cur, b0 + 2]],
      by simp [acc4, acc3, acc2, acc1, List.append_assoc]⟩,
    by simp [acc4, h3, b0], by simp [smoothAddVar, acc4, h3, b0], hok4, hsm4, fun e => ?_, ?_⟩
  · change Circuit.evalAt acc4 e (b0 + 3) = _
    rw [Circuit.evalAt_andGate ha4 (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> omega)]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    rw [Circuit.evalAt_append hok3.wf e (by rw [h3]; omega), Circuit.evalAt_append hok3.wf e (by rw [h3]; omega),
      hec e, het e, Bool.and_true]
  · change Circuit.varsAt acc4 (b0 + 3) = _
    rw [Circuit.varsAt_andGate ha4 (fun c hc => by simp at hc; rcases hc with rfl | rfl <;> omega)]
    simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [Circuit.varsAt_append hok3.wf (by rw [h3]; omega), Circuit.varsAt_append hok3.wf (by rw [h3]; omega), hvc, hvt]
    exact Finset.union_comm _ _ |>.trans (Finset.insert_eq v (Circuit.varsAt acc cur)).symm

/-- Specification of folding `smoothAddVar` over a nodup list of missing variables. -/
private theorem smoothAddList_spec {n : Nat} (acc : List (CircuitNode n)) (cur : Nat)
    (hcur : cur < acc.length) (hok : Circuit.PrefixOk acc) (hsm : Circuit.SmoothPrefix acc)
    (vs : List (Fin n)) (hnodup : vs.Nodup) (hdisj : ∀ v ∈ vs, v ∉ Circuit.varsAt acc cur) :
    let res := vs.foldl smoothAddVar (acc, cur)
    (∃ suf, res.1 = acc ++ suf) ∧ res.1.length = acc.length + 4 * vs.length ∧ res.2 < res.1.length ∧
    Circuit.PrefixOk res.1 ∧ Circuit.SmoothPrefix res.1 ∧
    (∀ e : Entity n, Circuit.evalAt res.1 e res.2 = Circuit.evalAt acc e cur) ∧
    Circuit.varsAt res.1 res.2 = Circuit.varsAt acc cur ∪ vs.toFinset := by
  induction vs generalizing acc cur with
  | nil => exact ⟨⟨[], by simp⟩, by simp, hcur, hok, hsm, fun _ => rfl, by simp⟩
  | cons v vs ih =>
    have hnd := List.nodup_cons.1 hnodup
    obtain ⟨⟨suf1, hsuf1⟩, hlen1, hcur1, hok1, hsm1, hev1, hvars1⟩ :=
      smoothAddVar_spec acc cur hcur hok hsm v (hdisj v (by simp))
    set res1 := smoothAddVar (acc, cur) v
    have hdisj1 : ∀ w ∈ vs, w ∉ Circuit.varsAt res1.1 res1.2 := fun w hw => by
      rw [hvars1, Finset.mem_insert]; rintro (rfl | hwA)
      · exact hnd.1 hw
      · exact hdisj w (by simp [hw]) hwA
    obtain ⟨⟨suf2, hsuf2⟩, hlen2, hcur2, hok2, hsm2, hev2, hvars2⟩ :=
      ih res1.1 res1.2 hcur1 hok1 hsm1 hnd.2 hdisj1
    simp only [List.foldl_cons]
    refine ⟨⟨suf1 ++ suf2, by rw [hsuf2, hsuf1, List.append_assoc]⟩,
      by rw [hlen2, hlen1]; simp only [List.length_cons]; omega, hcur2, hok2, hsm2,
      fun e => (hev2 e).trans (hev1 e), ?_⟩
    rw [hvars2, hvars1]; ext z; simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]; tauto

/-- Shared step extension helper for `smoothCircuit_spec`. -/
private theorem smooth_map_extend {n m : Nat} {acc suf : List (CircuitNode n)}
    {vs : List (Finset (Fin n))} {imap : List Nat} {nodes : List (CircuitNode n)}
    (hwf : Circuit.WFPrefix acc) (h2 : 2 ≤ acc.length)
    (h0 : acc[0]? = some (.const true)) (h1 : acc[1]? = some (.const false))
    (hvlen : vs.length = m) (hmlen : imap.length = m)
    (hmap : ∀ k < m, ∃ k' < acc.length, imap[k]? = some k' ∧ vs[k]? = some (Circuit.varsAt nodes k) ∧
      (∀ e, Circuit.evalAt acc e k' = Circuit.evalAt nodes e k) ∧
      Circuit.varsAt acc k' = Circuit.varsAt nodes k)
    {newIdx : Nat} (hlt : newIdx < (acc ++ suf).length)
    (hev : ∀ e, Circuit.evalAt (acc ++ suf) e newIdx = Circuit.evalAt nodes e m)
    (hvs : Circuit.varsAt (acc ++ suf) newIdx = Circuit.varsAt nodes m) :
    (vs ++ [Circuit.varsAt nodes m]).length = m + 1 ∧ (imap ++ [newIdx]).length = m + 1 ∧
    2 ≤ (acc ++ suf).length ∧ (acc ++ suf)[0]? = some (.const true) ∧
    (acc ++ suf)[1]? = some (.const false) ∧ ∀ k < m + 1, ∃ k' < (acc ++ suf).length,
      (imap ++ [newIdx])[k]? = some k' ∧ (vs ++ [Circuit.varsAt nodes m])[k]? = some (Circuit.varsAt nodes k) ∧
      (∀ e, Circuit.evalAt (acc ++ suf) e k' = Circuit.evalAt nodes e k) ∧
      Circuit.varsAt (acc ++ suf) k' = Circuit.varsAt nodes k := by
  have hm := map_extend_snoc hwf hmlen (fun k hk => by
    obtain ⟨k', hk', hgi, _, hevk, hvk⟩ := hmap k hk; exact ⟨k', hk', hgi, hevk, hvk⟩) hlt hev hvs
  refine ⟨by simp [hvlen], by simp [hmlen], by simp; omega,
    by rw [List.getElem?_append_left (by omega)]; exact h0,
    by rw [List.getElem?_append_left (by omega)]; exact h1, fun k hk => ?_⟩
  obtain ⟨k', hk', hgi, hevk, hvk⟩ := hm k hk
  refine ⟨k', hk', hgi, ?_, hevk, hvk⟩
  by_cases hkm : k < m
  · obtain ⟨_, _, _, hgv, _, _⟩ := hmap k hkm
    rw [List.getElem?_append_left (by rw [hvlen]; exact hkm)]; exact hgv
  · obtain rfl : k = m := by omega
    rw [List.getElem?_append_right (by rw [hvlen]), hvlen, Nat.sub_self]; rfl

/-- Single-pass smoothing step for `smoothCircuit` (assumes fan-in-2 input). -/
private def smoothStep {n : Nat}
    (st : List (CircuitNode n) × List (Finset (Fin n)) × List Nat) (nd : CircuitNode n) :
    List (CircuitNode n) × List (Finset (Fin n)) × List Nat :=
  let acc := st.1; let vs := st.2.1; let imap := st.2.2
  match nd with
  | .const b => (acc, vs ++ [∅], imap ++ [if b then 0 else 1])
  | .var v => (acc ++ [.var v], vs ++ [{v}], imap ++ [acc.length])
  | .notGate c => (acc ++ [.notGate (imap.getD c 1)], vs ++ [vs.getD c ∅], imap ++ [acc.length])
  | .andGate [g1, g2] =>
      (acc ++ [.andGate [imap.getD g1 1, imap.getD g2 1]],
       vs ++ [vs.getD g1 ∅ ∪ vs.getD g2 ∅], imap ++ [acc.length])
  | .andGate _ => (acc, vs ++ [∅], imap ++ [1])
  | .orGate [g1, g2] =>
      let V1 := vs.getD g1 ∅; let V2 := vs.getD g2 ∅
      let d1 := (List.finRange n).filter fun v => v ∈ V2 ∧ v ∉ V1
      let d2 := (List.finRange n).filter fun v => v ∈ V1 ∧ v ∉ V2
      let res1 := d1.foldl smoothAddVar (acc, imap.getD g1 1)
      let res2 := d2.foldl smoothAddVar (res1.1, imap.getD g2 1)
      (res2.1 ++ [.orGate [res1.2, res2.2]], vs ++ [V1 ∪ V2], imap ++ [res2.1.length])
  | .orGate _ => (acc, vs ++ [∅], imap ++ [1])

/-- Convert any fan-in-2 `Circuit` into an equivalent smooth, deterministic, decomposable,
fan-in-2 circuit (`Algorithm 1` preprocessing, `O(n · |C|)` size). -/
def smoothCircuit {n : Nat} (C : Circuit n) : Circuit n :=
  let st := C.nodes.foldl smoothStep ([.const true, .const false], [], [])
  ⟨st.1, st.2.2.getD C.root 1⟩

/-- Invariant maintained across `smoothStep` prefix iterations. -/
private def smoothInv {n : Nat} (C : Circuit n) (m : Nat)
    (st : List (CircuitNode n) × List (Finset (Fin n)) × List Nat) : Prop :=
  st.2.1.length = m ∧ st.2.2.length = m ∧ 2 ≤ st.1.length ∧
  st.1[0]? = some (.const true) ∧ st.1[1]? = some (.const false) ∧
  Circuit.PrefixOk st.1 ∧ Circuit.SmoothPrefix st.1 ∧ st.1.length ≤ (8 * n + 1) * m + 2 ∧
  ∀ k < m, ∃ k' < st.1.length, st.2.2[k]? = some k' ∧
    st.2.1[k]? = some (Circuit.varsAt C.nodes k) ∧
    (∀ e, Circuit.evalAt st.1 e k' = Circuit.evalAt C.nodes e k) ∧
    Circuit.varsAt st.1 k' = Circuit.varsAt C.nodes k

/-- Shared step update helper for `smoothCircuit_spec`. -/
private theorem smooth_inv_step {n m : Nat} {C : Circuit n}
    {acc : List (CircuitNode n)} {vs : List (Finset (Fin n))} {imap : List Nat}
    (h : smoothInv C m (acc, vs, imap)) {suf : List (CircuitNode n)}
    (hok' : Circuit.PrefixOk (acc ++ suf)) (hsm' : Circuit.SmoothPrefix (acc ++ suf))
    (hsuf_len : suf.length ≤ 8 * n + 1) {newIdx : Nat} (hlt : newIdx < (acc ++ suf).length)
    (hev : ∀ e, Circuit.evalAt (acc ++ suf) e newIdx = Circuit.evalAt C.nodes e m)
    (hvs : Circuit.varsAt (acc ++ suf) newIdx = Circuit.varsAt C.nodes m) :
    smoothInv C (m + 1) (acc ++ suf, vs ++ [Circuit.varsAt C.nodes m], imap ++ [newIdx]) := by
  obtain ⟨hvlen, hmlen, h2, h0, h1, hok, _, hsz, hmap⟩ := h
  have hsz' : acc.length ≤ (8 * n + 1) * m + 2 := hsz
  have hext := smooth_map_extend hok.wf h2 h0 h1 hvlen hmlen hmap hlt hev hvs
  refine ⟨hext.1, hext.2.1, hext.2.2.1, hext.2.2.2.1, hext.2.2.2.2.1, hok', hsm', ?_, hext.2.2.2.2.2⟩
  dsimp only; rw [List.length_append, Nat.mul_add, Nat.mul_one]; omega

/-- Specification of `smoothCircuit`: preserves `IsDetDecomp` and `IsFanInTwo`, ensures
`IsSmooth`, preserves `eval` and `vars`, and satisfies `size ≤ (8 * n + 1) * C.size + 2`. -/
theorem smoothCircuit_spec {n : Nat} {C : Circuit n} (h : C.IsDetDecomp) (hfit : C.IsFanInTwo) :
    (smoothCircuit C).IsDetDecomp ∧ (smoothCircuit C).IsSmooth ∧ (smoothCircuit C).IsFanInTwo ∧
    (smoothCircuit C).size ≤ (8 * n + 1) * C.size + 2 ∧
    ∀ e : Entity n, (smoothCircuit C).eval e = C.eval e ∧ (smoothCircuit C).vars = C.vars := by
  have hfold : ∀ m ≤ C.nodes.length,
      smoothInv C m ((C.nodes.take m).foldl smoothStep ([.const true, .const false], [], [])) := by
    intro m hm; induction m with
    | zero =>
      simp only [List.take_zero, List.foldl_nil, smoothInv, List.length_nil, List.length_cons,
        Nat.mul_zero, Nat.zero_add]
      exact ⟨trivial, trivial, by omega, rfl, rfl, init_prefix_ok, init_smooth_prefix, by omega, fun _ hk => by omega⟩
    | succ m ih =>
      have hm0 : m < C.nodes.length := hm
      rw [List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      rcases hst : (C.nodes.take m).foldl smoothStep ([.const true, .const false], [], []) with ⟨acc, vs, imap⟩
      have hih := ih (Nat.le_of_lt hm0); rw [hst] at hih; dsimp only [smoothInv] at hih
      obtain ⟨_, _, h2, h0, h1, hok, hsm, _, hmap⟩ := id hih
      have hCm : C.nodes[m]? = some (C.nodes[m]'hm0) := List.getElem?_eq_getElem hm0
      have hwf_child : ∀ c ∈ (C.nodes[m]'hm0).children, c < m := h.1.2 m (C.nodes[m]'hm0) hCm
      cases hnd : C.nodes[m]'hm0 with
      | const b =>
        simp only [smoothStep]; have hcv : Circuit.varsAt C.nodes m = ∅ := Circuit.varsAt_const _ (hnd ▸ hCm)
        have hstep := smooth_inv_step hih (suf := []) (by simpa using hok) (by simpa using hsm) (by simp)
          (newIdx := if b then 0 else 1) (by cases b <;> simp <;> omega)
          (fun e => by rw [List.append_nil]; cases b <;>
            simp [Circuit.evalAt_const _ e h0, Circuit.evalAt_const _ e h1, Circuit.evalAt_const _ e (hnd ▸ hCm)])
          (by rw [List.append_nil]; cases b <;> simp [Circuit.varsAt_const _ h0, Circuit.varsAt_const _ h1, hcv])
        rwa [List.append_nil, hcv] at hstep
      | var v =>
        have hnode : (acc ++ [.var v])[acc.length]? = some (.var v) := by simp
        have hcv : Circuit.varsAt C.nodes m = {v} := Circuit.varsAt_var _ (hnd ▸ hCm)
        simpa only [smoothStep, ← hcv] using smooth_inv_step hih (suf := [.var v]) (hok.snoc_var v)
          (Circuit.SmoothPrefix.snoc_var hok.wf hsm v) (by simp) (newIdx := acc.length) (by simp)
          (fun e => by rw [Circuit.evalAt_var _ e hnode, Circuit.evalAt_var _ e (hnd ▸ hCm)])
          (by rw [Circuit.varsAt_var _ hnode, hcv])
      | notGate c =>
        simp only [smoothStep]; have hcm := hwf_child c (by simp [hnd, CircuitNode.children])
        obtain ⟨c', hc', hgci, hgcv, hevc, hvc⟩ := hmap c hcm
        rw [show imap.getD c 1 = c' by simp [List.getD, hgci],
          show vs.getD c ∅ = Circuit.varsAt C.nodes c by simp [List.getD, hgcv]]
        have hnode : (acc ++ [.notGate c'])[acc.length]? = some (.notGate c') := by simp
        have hcv : Circuit.varsAt C.nodes m = Circuit.varsAt C.nodes c := Circuit.varsAt_notGate _ (hnd ▸ hCm) hcm
        have hstep := smooth_inv_step hih (suf := [.notGate c']) (hok.snoc_not hc')
          (Circuit.SmoothPrefix.snoc_not hok.wf hsm hc') (by simp) (newIdx := acc.length) (by simp)
          (fun e => by rw [Circuit.evalAt_notGate _ e hnode hc', Circuit.evalAt_notGate _ e (hnd ▸ hCm) hcm,
            Circuit.evalAt_append hok.wf e hc', hevc e])
          (by rw [Circuit.varsAt_notGate _ hnode hc', Circuit.varsAt_append hok.wf hc', hvc, hcv])
        rwa [hcv] at hstep
      | andGate kids =>
        obtain ⟨g1, g2, rfl⟩ := list_len_two_eq ((hfit m (.andGate kids) (hnd ▸ hCm)).1 kids rfl)
        simp only [smoothStep]
        obtain ⟨g1', hg1', hgi1, hgv1, hev1, hv1⟩ := hmap g1 (hwf_child g1 (by simp [hnd, CircuitNode.children]))
        obtain ⟨g2', hg2', hgi2, hgv2, hev2, hv2⟩ := hmap g2 (hwf_child g2 (by simp [hnd, CircuitNode.children]))
        rw [show imap.getD g1 1 = g1' by simp [List.getD, hgi1],
          show imap.getD g2 1 = g2' by simp [List.getD, hgi2],
          show vs.getD g1 ∅ = Circuit.varsAt C.nodes g1 by simp [List.getD, hgv1],
          show vs.getD g2 ∅ = Circuit.varsAt C.nodes g2 by simp [List.getD, hgv2]]
        have hch : ∀ z ∈ (CircuitNode.andGate [g1', g2'] : CircuitNode n).children, z < acc.length := fun z hz => by
          simp [CircuitNode.children] at hz; rcases hz with rfl | rfl <;> assumption
        have hok' := hok.snoc (.andGate [g1', g2']) hch (fun a b h' => by
            simp only [CircuitNode.andGate.injEq, List.cons.injEq, and_true] at h'; rcases h' with ⟨rfl, rfl⟩
            rw [hv1, hv2]; exact h.2.1 m [g1, g2] (hnd ▸ hCm) ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp))
          (fun _ _ h' => nomatch h') ⟨(fun _ h' => by injection h' with h'; subst h'; rfl), (fun _ h' => nomatch h')⟩
        have hsm' := Circuit.SmoothPrefix.snoc hok.wf hsm (.andGate [g1', g2']) hch
          (fun _ _ h' => nomatch h') (fun _ h' => nomatch h')
        have hnode : (acc ++ [.andGate [g1', g2']])[acc.length]? = some (.andGate [g1', g2']) := by simp
        have hcv : Circuit.varsAt C.nodes m = Circuit.varsAt C.nodes g1 ∪ Circuit.varsAt C.nodes g2 := by
          rw [Circuit.varsAt_andGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]
          simp [unionFinsets]
        have hstep := smooth_inv_step hih (suf := [.andGate [g1', g2']]) hok' hsm' (by simp)
          (newIdx := acc.length) (by simp)
          (fun e => by
            rw [Circuit.evalAt_andGate hnode (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption),
              Circuit.evalAt_andGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]
            simp only [List.all_cons, List.all_nil, Bool.and_true]
            rw [Circuit.evalAt_append hok.wf e hg1', Circuit.evalAt_append hok.wf e hg2', hev1 e, hev2 e])
          (by rw [Circuit.varsAt_andGate hnode (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)]
              simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
              rw [Circuit.varsAt_append hok.wf hg1', Circuit.varsAt_append hok.wf hg2', hv1, hv2, hcv])
        rwa [hcv] at hstep
      | orGate kids =>
        obtain ⟨g1, g2, rfl⟩ := list_len_two_eq ((hfit m (.orGate kids) (hnd ▸ hCm)).2 kids rfl)
        simp only [smoothStep]
        obtain ⟨g1', hg1', hgi1, hgv1, hev1, hv1⟩ := hmap g1 (hwf_child g1 (by simp [hnd, CircuitNode.children]))
        obtain ⟨g2', hg2', hgi2, hgv2, hev2, hv2⟩ := hmap g2 (hwf_child g2 (by simp [hnd, CircuitNode.children]))
        rw [show imap.getD g1 1 = g1' by simp [List.getD, hgi1],
          show imap.getD g2 1 = g2' by simp [List.getD, hgi2],
          show vs.getD g1 ∅ = Circuit.varsAt C.nodes g1 by simp [List.getD, hgv1],
          show vs.getD g2 ∅ = Circuit.varsAt C.nodes g2 by simp [List.getD, hgv2]]
        let V1 := Circuit.varsAt C.nodes g1; let V2 := Circuit.varsAt C.nodes g2
        let d1 := (List.finRange n).filter fun v => v ∈ V2 ∧ v ∉ V1
        let d2 := (List.finRange n).filter fun v => v ∈ V1 ∧ v ∉ V2
        obtain ⟨⟨suf1, hsuf1⟩, hlen1, ht1, hok1, hsm1, hev_t1, hv_t1⟩ := smoothAddList_spec acc g1' hg1' hok hsm d1
          ((List.nodup_finRange n).sublist List.filter_sublist)
          (fun v hv_d1 => by rw [hv1]; simp [d1] at hv_d1; exact hv_d1.2)
        set res1 := d1.foldl smoothAddVar (acc, g1')
        obtain ⟨⟨suf2, hsuf2⟩, hlen2, ht2, hok2, hsm2, hev_t2, hv_t2⟩ := smoothAddList_spec res1.1 g2'
          (by rw [hsuf1]; simp; omega) hok1 hsm1 d2 ((List.nodup_finRange n).sublist List.filter_sublist)
          (fun v hv_d2 => by rw [hsuf1, Circuit.varsAt_append hok.wf hg2', hv2]; simp [d2] at hv_d2; exact hv_d2.2)
        set res2 := d2.foldl smoothAddVar (res1.1, g2')
        have ht1_2 : res1.2 < res2.1.length := by rw [hsuf2]; simp; omega
        have hv1_eq : Circuit.varsAt res2.1 res1.2 = V1 ∪ V2 := by
          rw [hsuf2, Circuit.varsAt_append hok1.wf ht1, hv_t1, hv1]; ext v; simp [d1, V1, V2, Finset.mem_union]; tauto
        have hv2_eq : Circuit.varsAt res2.1 res2.2 = V1 ∪ V2 := by
          rw [hv_t2, hsuf1, Circuit.varsAt_append hok.wf hg2', hv2]; ext v; simp [d2, V1, V2, Finset.mem_union]; tauto
        have hch3 : ∀ z ∈ (CircuitNode.orGate [res1.2, res2.2] : CircuitNode n).children, z < res2.1.length :=
          fun z hz => by simp [CircuitNode.children] at hz; rcases hz with rfl | rfl <;> assumption
        have hok3 := hok2.snoc (.orGate [res1.2, res2.2]) hch3 (fun _ _ h' => nomatch h')
          (fun a b h' e ⟨h1T, h2T⟩ => by
            simp only [CircuitNode.orGate.injEq, List.cons.injEq, and_true] at h'; rcases h' with ⟨rfl, rfl⟩
            rw [hsuf2, Circuit.evalAt_append hok1.wf e ht1, hev_t1 e, hev1 e] at h1T
            rw [hev_t2 e, hsuf1, Circuit.evalAt_append hok.wf e hg2', hev2 e] at h2T
            exact h.2.2 m [g1, g2] (hnd ▸ hCm) ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp) e ⟨h1T, h2T⟩)
          ⟨(fun _ h' => nomatch h'), (fun _ h' => by injection h' with h'; subst h'; rfl)⟩
        have hsm3 := Circuit.SmoothPrefix.snoc hok2.wf hsm2 (.orGate [res1.2, res2.2]) hch3
          (fun a b h' => by simp only [CircuitNode.orGate.injEq, List.cons.injEq, and_true] at h'
                            rcases h' with ⟨rfl, rfl⟩; exact hv1_eq.trans hv2_eq.symm)
          (fun _ h' => by injection h' with h'; subst h'; rfl)
        have hnode : (res2.1 ++ [.orGate [res1.2, res2.2]])[res2.1.length]? = some (.orGate [res1.2, res2.2]) := by simp
        have hd1_len : d1.length ≤ n := (List.length_filter_le _ _).trans (by simp)
        have hd2_len : d2.length ≤ n := (List.length_filter_le _ _).trans (by simp)
        have hcv : Circuit.varsAt C.nodes m = V1 ∪ V2 := by
          rw [Circuit.varsAt_orGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]
          simp [unionFinsets, V1, V2]
        rw [hsuf1, List.length_append] at hlen1; rw [hsuf2, List.length_append] at hlen2
        have hsub : res2.1 ++ [.orGate [res1.2, res2.2]] =
            acc ++ (suf1 ++ (suf2 ++ [.orGate [res1.2, res2.2]])) := by
          rw [hsuf2, hsuf1, List.append_assoc, List.append_assoc]
        have hstep := smooth_inv_step hih (suf := suf1 ++ (suf2 ++ [.orGate [res1.2, res2.2]]))
          (hsub ▸ hok3) (hsub ▸ hsm3) (by simp; omega) (newIdx := res2.1.length) (by rw [← hsub]; simp)
          (fun e => by
            rw [← hsub, Circuit.evalAt_orGate hnode
                (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption),
              Circuit.evalAt_orGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]
            simp only [List.any_cons, List.any_nil, Bool.or_false]
            rw [Circuit.evalAt_append hok2.wf e ht1_2, Circuit.evalAt_append hok2.wf e ht2, hsuf2,
              Circuit.evalAt_append hok1.wf e ht1, hev_t1 e, hev1 e, ← hsuf2, hev_t2 e, hsuf1,
              Circuit.evalAt_append hok.wf e hg2', hev2 e])
          (by rw [← hsub, Circuit.varsAt_orGate hnode
                (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> assumption)]
              simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
              rw [Circuit.varsAt_append hok2.wf ht1_2, Circuit.varsAt_append hok2.wf ht2, hv1_eq, hv2_eq,
                Finset.union_self, hcv])
        change smoothInv C (m + 1) (res2.1 ++ [.orGate [res1.2, res2.2]], vs ++ [V1 ∪ V2], imap ++ [res2.1.length])
        rw [hsub, ← hcv]; exact hstep
  have hall := hfold C.nodes.length le_rfl; dsimp only [smoothInv] at hall; rw [List.take_length] at hall
  obtain ⟨_, _, _, _, _, hok, hsm, hsz, hmap⟩ := hall; obtain ⟨r', hr', hgetr, _, hevr, hvr⟩ := hmap C.root h.1.1
  have hrEq : (C.nodes.foldl smoothStep ([.const true, .const false], [], [])).2.2.getD C.root 1 = r' := by
    simp [List.getD, hgetr]
  refine ⟨⟨⟨by dsimp only [smoothCircuit]; rw [hrEq]; exact hr',
    fun i nd hnd c hc => hok.wf i (getElem?_lt_length hnd) nd hnd c hc⟩, hok.decomp, hok.det⟩,
    fun i ks hnd c hc => hsm i ks hnd c hc, hok.fanIn2, by dsimp only [smoothCircuit, Circuit.size]; exact hsz,
    fun e => ⟨by dsimp only [Circuit.eval, smoothCircuit]; rw [hrEq]; exact hevr e,
      by dsimp only [Circuit.vars, smoothCircuit]; rw [hrEq]; exact hvr⟩⟩

/-! ### Section 3c: Bottom-Up DP Algorithms 1 and 2, Repair of Line 28, and Example 2 -/

/-- Conjunction DP vector update (`∧`-gate convolution in Algorithms 1 and 2). -/
def alg2MulVec (v₁ v₂ : List ℚ) (d : Nat) : List ℚ :=
  (List.range (d + 1)).map fun ℓ =>
    ∑ ℓ₁ ∈ Finset.range (min ℓ (v₁.length - 1) + 1),
      if ℓ - ℓ₁ ≤ v₂.length - 1 then v₁.getD ℓ₁ 0 * v₂.getD (ℓ - ℓ₁) 0 else 0

/-- Unsmoothed disjunction DP vector update (`∨`-gate non-smoothed convolution in Algorithm 2). -/
def alg2OrVec (v₁ v₂ : List ℚ) (c₁ c₂ d : Nat) : List ℚ :=
  (List.range (d + 1)).map fun ℓ =>
    (∑ ℓ₁ ∈ Finset.range (min ℓ (v₁.length - 1) + 1), v₁.getD ℓ₁ 0 * (Nat.choose c₁ (ℓ - ℓ₁) : ℚ)) +
    (∑ ℓ₂ ∈ Finset.range (min ℓ (v₂.length - 1) + 1), v₂.getD ℓ₂ 0 * (Nat.choose c₂ (ℓ - ℓ₂) : ℚ))

/-- Smoothed disjunction DP vector update (`∨`-gate point-sum in Algorithm 1). -/
def alg1OrVec (v₁ v₂ : List ℚ) (d : Nat) : List ℚ :=
  (List.range (d + 1)).map fun ℓ => v₁.getD ℓ 0 + v₂.getD ℓ 0

/-- Single bottom-up gate step computing `(HRestr vector, vars)` for a circuit gate. -/
def dpGateStep {n : Nat} (smooth : Bool) (p : Fin n → ℚ) (e : Entity n)
    (st : List (List ℚ × Finset (Fin n))) (nd : CircuitNode n) : List (List ℚ × Finset (Fin n)) :=
  let entry : List ℚ × Finset (Fin n) := match nd with
    | .const b => ([if b then (1 : ℚ) else 0], ∅)
    | .var v => ([p v, if e v then (1 : ℚ) else 0], {v})
    | .notGate c =>
        let g := st.getD c ([], ∅)
        ((List.range (g.2.card + 1)).map fun ℓ => (Nat.choose g.2.card ℓ : ℚ) - g.1.getD ℓ 0, g.2)
    | .andGate [g1, g2] =>
        let a := st.getD g1 ([], ∅); let b := st.getD g2 ([], ∅); let V := a.2 ∪ b.2
        (alg2MulVec a.1 b.1 V.card, V)
    | .andGate _ => ([], ∅)
    | .orGate [g1, g2] =>
        let a := st.getD g1 ([], ∅); let b := st.getD g2 ([], ∅); let V := a.2 ∪ b.2
        (if smooth then alg1OrVec a.1 b.1 V.card
         else alg2OrVec a.1 b.1 (V \ a.2).card (V \ b.2).card V.card, V)
    | .orGate _ => ([], ∅)
  st ++ [entry]

/-- Execute the bottom-up DP pass (`smooth = false` for Algorithm 2, `smooth = true` for Algorithm 1). -/
def dpPass {n : Nat} (smooth : Bool) (C : Circuit n) (p : Fin n → ℚ) (e : Entity n) :
    List (List ℚ × Finset (Fin n)) :=
  C.nodes.foldl (dpGateStep smooth p e) []

/-- Repaired Line-28 aggregation using dummy-variable convolution over `(X \ {x}) \ var(g_out)`. -/
def algDPShap {n : Nat} (smooth : Bool) (C : Circuit n) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) : ℚ :=
  let gT := (dpPass smooth (conditionCircuit C x true) p e).getD C.root ([], ∅)
  let gF := (dpPass smooth (conditionCircuit C x false) p e).getD C.root ([], ∅)
  ∑ k ∈ Finset.range n, shapWeight n k * ((if e x then (1 : ℚ) else 0) - p x) *
    ∑ ℓ ∈ Finset.range (min k gT.2.card + 1),
      (Nat.choose ((n - 1) - gT.2.card) (k - ℓ) : ℚ) * (gT.1.getD ℓ 0 - gF.1.getD ℓ 0)

/-- Algorithm 2 (linear-size binarization, no smoothing, `O(|C| · n^2)` arithmetic operations). -/
def alg2SHAP {n : Nat} (C : Circuit n) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) : ℚ :=
  algDPShap false (binarizeCircuit C) p e x

/-- Algorithm 1 (linear-size binarization + `O(n · |C|)` smoothing, `O(|C| · n^3)` arithmetic operations). -/
def alg1SHAP {n : Nat} (C : Circuit n) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) : ℚ :=
  algDPShap true (smoothCircuit (binarizeCircuit C)) p e x

/-- Published Line-28 aggregation omitting dummy-variable convolution (kept only to refute Line 28). -/
def alg2SHAP_published_buggy {n : Nat} (C : Circuit n) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) : ℚ :=
  let D := binarizeCircuit C
  let gT := (dpPass false (conditionCircuit D x true) p e).getD D.root ([], ∅)
  let gF := (dpPass false (conditionCircuit D x false) p e).getD D.root ([], ∅)
  ∑ k ∈ Finset.range n, shapWeight n k * ((if e x then (1 : ℚ) else 0) - p x) * (gT.1.getD k 0 - gF.1.getD k 0)

/-- Upper-bound model of rational arithmetic operations executed per gate in `dpPass`. -/
def dpGateOps (smooth : Bool) {n : Nat} (nd : CircuitNode n) : Nat :=
  match nd with
  | .const _ => 1
  | .var _ => 2
  | .notGate _ => n + 1
  | .andGate _ => (n + 1) * (n + 1)
  | .orGate _ => if smooth then n + 1 else 2 * (n + 1) * (n + 1)

/-- Arithmetic operation budget for `alg2SHAP`. -/
def alg2OpCount {n : Nat} (C : Circuit n) : Nat :=
  2 * ((binarizeCircuit C).nodes.map (dpGateOps false)).sum + n * n

/-- Arithmetic operation budget for `alg1SHAP`. -/
def alg1OpCount {n : Nat} (C : Circuit n) : Nat :=
  2 * ((smoothCircuit (binarizeCircuit C)).nodes.map (dpGateOps true)).sum + n * n

/-- Conditioning preserves binary fan-in (`IsFanInTwo`). -/
theorem conditionCircuit_isFanInTwo {n : Nat} {C : Circuit n} (h : C.IsFanInTwo)
    (x : Fin n) (b : Bool) : (conditionCircuit C x b).IsFanInTwo := by
  intro i nd hnd
  simp only [conditionCircuit, List.getElem?_map] at hnd
  cases hold : C.nodes[i]? with
  | none => simp [hold] at hnd
  | some old =>
    rw [hold] at hnd; simp only [Option.map_some, Option.some.injEq] at hnd; subst hnd
    cases old with
    | const _ | notGate _ => exact h i _ hold
    | var v => by_cases hv : v = x <;> simp [conditionNode, hv]
    | andGate _ | orGate _ => exact h i _ hold

/-- Lookup helper for `(List.range (d + 1)).map f`. -/
theorem getD_range_map (f : Nat → ℚ) (d : Nat) {ℓ : Nat} (hℓ : ℓ ≤ d) :
    ((List.range (d + 1)).map f).getD ℓ 0 = f ℓ := by
  rw [List.getD, List.getElem?_map, List.getElem?_eq_getElem (by simp; omega), List.getElem_range]; rfl

private theorem HRestr_const {n : Nat} (p : Fin n → ℚ) (b : Bool) (e : Entity n) :
    HRestr p (fun _ => b) e ∅ 0 = if b then 1 else 0 := by
  unfold HRestr GenHRestr; rw [Finset.powersetCard_zero, Finset.sum_singleton]
  cases b <;> simp [condExpProd_const_true, condExpProd_const_false]

private theorem HRestr_var_zero {n : Nat} (p : Fin n → ℚ) (e : Entity n) (v : Fin n) :
    HRestr p (fun e' => e' v) e {v} 0 = p v := by
  unfold HRestr GenHRestr
  rw [Finset.powersetCard_zero, Finset.sum_singleton, condExpProd_split_var p (fun e' => e' v) e ∅ (by simp)]
  have hT : (fun e' : Entity n => Function.update e' v true v) = fun _ => true :=
    funext fun e' => Function.update_self v true e'
  have hF : (fun e' : Entity n => Function.update e' v false v) = fun _ => false :=
    funext fun e' => Function.update_self v false e'
  rw [hT, hF, condExpProd_const_true, condExpProd_const_false]; ring

private theorem HRestr_var_one {n : Nat} (p : Fin n → ℚ) (e : Entity n) (v : Fin n) :
    HRestr p (fun e' => e' v) e {v} 1 = if e v then 1 else 0 := by
  have h1 : ({v} : Finset (Fin n)).powersetCard 1 = {{v}} := by
    ext S; simp only [Finset.mem_powersetCard, Finset.subset_singleton_iff, Finset.mem_singleton]
    exact ⟨fun ⟨h, hc⟩ => h.elim (fun r => by simp [r] at hc) id, fun h => by simp [h]⟩
  have hce : condExpProd p (fun e' => e' v) e {v} = condExpProd p (fun _ => e v) e {v} := by
    unfold condExpProd; refine Finset.sum_congr rfl fun e' he' => ?_
    simp only [(mem_cw.1 he') v (Finset.mem_singleton_self v)]
  unfold HRestr GenHRestr; rw [h1, Finset.sum_singleton, hce]
  cases e v <;> simp [condExpProd_const_true, condExpProd_const_false]

/-- Evaluate `(∑ a < ℓ+1, f a * C(0, ℓ - a)) = f ℓ`. -/
theorem sum_range_choose_zero (f : Nat → ℚ) (ℓ : Nat) :
    ∑ a ∈ Finset.range (ℓ + 1), f a * (Nat.choose 0 (ℓ - a) : ℚ) = f ℓ := by
  rw [Finset.sum_eq_single ℓ (fun a ha hne => by
    rw [Finset.mem_range] at ha; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp)
    (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
  simp

/-- Lemma 4: At every gate `k` of a deterministic, decomposable, fan-in-2 circuit `C`, `dpPass`
computes exact `HRestr p (evalAt C.nodes · k) e (varsAt C.nodes k) ℓ` for all `ℓ ≤ |var(k)|`. -/
theorem dpPass_spec {n : Nat} (smooth : Bool) {C : Circuit n}
    (hdet : C.IsDetDecomp) (hfit : C.IsFanInTwo) (hsm : smooth = true → C.IsSmooth)
    (p : Fin n → ℚ) (e : Entity n) :
    let res := dpPass smooth C p e
    res.length = C.nodes.length ∧ ∀ k < C.nodes.length, ∃ vec : List ℚ,
      res[k]? = some (vec, Circuit.varsAt C.nodes k) ∧ vec.length = (Circuit.varsAt C.nodes k).card + 1 ∧
      ∀ ℓ ≤ (Circuit.varsAt C.nodes k).card,
        vec.getD ℓ 0 = HRestr p (fun e' => Circuit.evalAt C.nodes e' k) e (Circuit.varsAt C.nodes k) ℓ := by
  let inv := fun (m : Nat) (st : List (List ℚ × Finset (Fin n))) =>
    st.length = m ∧ ∀ k < m, ∃ vec : List ℚ, st[k]? = some (vec, Circuit.varsAt C.nodes k) ∧
      vec.length = (Circuit.varsAt C.nodes k).card + 1 ∧ ∀ ℓ ≤ (Circuit.varsAt C.nodes k).card,
        vec.getD ℓ 0 = HRestr p (fun e' => Circuit.evalAt C.nodes e' k) e (Circuit.varsAt C.nodes k) ℓ
  have hfold : ∀ m ≤ C.nodes.length, inv m ((C.nodes.take m).foldl (dpGateStep smooth p e) []) := by
    intro m hm; induction m with
    | zero => exact ⟨rfl, fun _ hk => by omega⟩
    | succ m ih =>
      have hm0 : m < C.nodes.length := hm
      obtain ⟨hlen, hmap⟩ := ih (Nat.le_of_lt hm0)
      rw [List.take_add_one, List.getElem?_eq_getElem hm0, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil]
      set st := (C.nodes.take m).foldl (dpGateStep smooth p e) []
      have hCm : C.nodes[m]? = some (C.nodes[m]'hm0) := List.getElem?_eq_getElem hm0
      have hwf_child : ∀ c ∈ (C.nodes[m]'hm0).children, c < m := hdet.1.2 m (C.nodes[m]'hm0) hCm
      have hstep_ok : ∀ (entry : List ℚ × Finset (Fin n)), entry.2 = Circuit.varsAt C.nodes m →
          entry.1.length = entry.2.card + 1 →
          (∀ ℓ ≤ entry.2.card, entry.1.getD ℓ 0 =
            HRestr p (fun e' => Circuit.evalAt C.nodes e' m) e entry.2 ℓ) →
          inv (m + 1) (st ++ [entry]) := fun entry he2 helen heval =>
        ⟨by simp [hlen], fun k hk => by
          by_cases hkm : k < m
          · obtain ⟨vc, hvc, hcl, hcv⟩ := hmap k hkm
            exact ⟨vc, by rw [List.getElem?_append_left (by omega)]; exact hvc, hcl, hcv⟩
          · obtain rfl : k = m := by omega
            exact ⟨entry.1, by rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, ← he2]; rfl,
              by rw [← he2]; exact helen, fun ℓ hℓ => by rw [← he2] at hℓ ⊢; exact heval ℓ hℓ⟩⟩
      cases hnd : C.nodes[m]'hm0 with
      | const b =>
        simp only [dpGateStep]; refine hstep_ok _ (Circuit.varsAt_const _ (hnd ▸ hCm)).symm (by simp) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [Finset.card_empty] at hℓ; obtain rfl : ℓ = 0 := by omega
        rw [show (fun e' => Circuit.evalAt C.nodes e' m) = fun _ => b from
          funext fun e' => Circuit.evalAt_const _ e' (hnd ▸ hCm), HRestr_const]; rfl
      | var v =>
        simp only [dpGateStep]; refine hstep_ok _ (Circuit.varsAt_var _ (hnd ▸ hCm)).symm (by simp) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [Finset.card_singleton] at hℓ
        rw [show (fun e' => Circuit.evalAt C.nodes e' m) = fun e' => e' v from
          funext fun e' => Circuit.evalAt_var _ e' (hnd ▸ hCm)]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hℓ with rfl | rfl <;>
          [rw [HRestr_var_zero]; rw [HRestr_var_one]] <;> rfl
      | notGate c =>
        obtain ⟨vc, hgc, _, hcv⟩ := hmap c (hwf_child c (by simp [hnd, CircuitNode.children]))
        simp only [dpGateStep, show st.getD c ([], ∅) = (vc, Circuit.varsAt C.nodes c) by simp [List.getD, hgc]]
        refine hstep_ok _
          (Circuit.varsAt_notGate _ (hnd ▸ hCm) (hwf_child c (by simp [hnd, CircuitNode.children]))).symm
          (by simp) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [getD_range_map _ _ hℓ, hcv ℓ hℓ, show (fun e' => Circuit.evalAt C.nodes e' m) =
          fun e' => !Circuit.evalAt C.nodes e' c from funext fun e' => Circuit.evalAt_notGate _ e' (hnd ▸ hCm)
            (hwf_child c (by simp [hnd, CircuitNode.children])), HRestr_not]
      | andGate kids =>
        obtain ⟨g1, g2, rfl⟩ := list_len_two_eq ((hfit m (.andGate kids) (hnd ▸ hCm)).1 kids rfl)
        obtain ⟨v1, hg1, hv1L, hv1V⟩ := hmap g1 (hwf_child g1 (by simp [hnd, CircuitNode.children]))
        obtain ⟨v2, hg2, hv2L, hv2V⟩ := hmap g2 (hwf_child g2 (by simp [hnd, CircuitNode.children]))
        have hv : Circuit.varsAt C.nodes m = Circuit.varsAt C.nodes g1 ∪ Circuit.varsAt C.nodes g2 := by
          rw [Circuit.varsAt_andGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]
          dsimp only [unionFinsets]; simp
        have hev : (fun e' => Circuit.evalAt C.nodes e' m) =
            fun e' => Circuit.evalAt C.nodes e' g1 && Circuit.evalAt C.nodes e' g2 := funext fun e' => by
          rw [Circuit.evalAt_andGate (hnd ▸ hCm)
            (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]; simp
        simp only [dpGateStep, show st.getD g1 ([], ∅) = (v1, Circuit.varsAt C.nodes g1) by simp [List.getD, hg1],
          show st.getD g2 ([], ∅) = (v2, Circuit.varsAt C.nodes g2) by simp [List.getD, hg2]]
        refine hstep_ok _ hv.symm (by simp [alg2MulVec]) fun ℓ hℓ => ?_
        dsimp only at hℓ ⊢; rw [alg2MulVec, getD_range_map _ _ hℓ, hev,
          HRestr_indep_and (Circuit.evalAt_local C.nodes g1) (Circuit.evalAt_local C.nodes g2)
            (hdet.2.1 m [g1, g2] (hnd ▸ hCm) ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)) p e ℓ]
        simp only [hv1L, hv2L, Nat.add_sub_cancel]; rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun ℓ₁ hℓ₁ => ?_
        rw [Finset.mem_filter, Finset.mem_range] at hℓ₁; rw [hv1V ℓ₁ (by omega), hv2V (ℓ - ℓ₁) hℓ₁.2]
      | orGate kids =>
        obtain ⟨g1, g2, rfl⟩ := list_len_two_eq ((hfit m (.orGate kids) (hnd ▸ hCm)).2 kids rfl)
        obtain ⟨v1, hg1, hv1L, hv1V⟩ := hmap g1 (hwf_child g1 (by simp [hnd, CircuitNode.children]))
        obtain ⟨v2, hg2, hv2L, hv2V⟩ := hmap g2 (hwf_child g2 (by simp [hnd, CircuitNode.children]))
        let V1 := Circuit.varsAt C.nodes g1; let V2 := Circuit.varsAt C.nodes g2
        have hdisjM : ∀ e', ¬(Circuit.evalAt C.nodes e' g1 = true ∧ Circuit.evalAt C.nodes e' g2 = true) :=
          hdet.2.2 m [g1, g2] (hnd ▸ hCm) ⟨0, by simp⟩ ⟨1, by simp⟩ (by simp)
        have hv : Circuit.varsAt C.nodes m = V1 ∪ V2 := by
          rw [Circuit.varsAt_orGate (hnd ▸ hCm) (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]
          dsimp only [unionFinsets, V1, V2]; simp
        have hev : (fun e' => Circuit.evalAt C.nodes e' m) =
            fun e' => Circuit.evalAt C.nodes e' g1 || Circuit.evalAt C.nodes e' g2 := funext fun e' => by
          rw [Circuit.evalAt_orGate (hnd ▸ hCm)
            (fun z hz => hwf_child z (by simp [hnd, CircuitNode.children, hz]))]; simp
        simp only [dpGateStep, show st.getD g1 ([], ∅) = (v1, V1) by simp [List.getD, hg1, V1],
          show st.getD g2 ([], ∅) = (v2, V2) by simp [List.getD, hg2, V2]]
        cases hs : smooth with
        | false =>
          refine hstep_ok _ hv.symm (by simp [alg2OrVec]) fun ℓ hℓ => ?_
          dsimp only at hℓ ⊢; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [alg2OrVec, getD_range_map _ _ hℓ, hev,
            HRestr_det_or (Circuit.evalAt_local C.nodes g1) (Circuit.evalAt_local C.nodes g2) hdisjM p e ℓ]
          simp only [hv1L, hv2L, Nat.add_sub_cancel, show (V1 ∪ V2) \ V1 = V2 \ V1 by ext z; simp; tauto,
            show (V1 ∪ V2) \ V2 = V1 \ V2 by ext z; simp; tauto]
          exact congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun ℓ₁ hℓ₁ => by rw [hv1V ℓ₁ (by simp only [Finset.mem_range] at hℓ₁; omega)])
            (Finset.sum_congr rfl fun ℓ₂ hℓ₂ => by rw [hv2V ℓ₂ (by simp only [Finset.mem_range] at hℓ₂; omega)])
        | true =>
          refine hstep_ok _ hv.symm (by simp [alg1OrVec]) fun ℓ hℓ => ?_
          dsimp only at hℓ ⊢; simp only [↓reduceIte]
          have h12 : V1 = V2 := (hsm hs m [g1, g2] (hnd ▸ hCm) g1 (by simp)).trans
            (hsm hs m [g1, g2] (hnd ▸ hCm) g2 (by simp)).symm
          have hℓ1 : ℓ ≤ V1.card := by rwa [← h12, Finset.union_self] at hℓ
          have hℓ2 : ℓ ≤ V2.card := h12 ▸ hℓ1
          rw [alg1OrVec, getD_range_map _ _ hℓ, hev,
            HRestr_det_or (Circuit.evalAt_local C.nodes g1) (Circuit.evalAt_local C.nodes g2) hdisjM p e ℓ,
            hv1V ℓ hℓ1, hv2V ℓ hℓ2, show V2 \ V1 = ∅ by simp [h12], show V1 \ V2 = ∅ by simp [h12],
            Finset.card_empty, Nat.min_eq_left hℓ1, Nat.min_eq_left hℓ2, sum_range_choose_zero, sum_range_choose_zero]
  have hall := hfold C.nodes.length le_rfl; rw [List.take_length] at hall; exact hall

/-- Correctness of `algDPShap` on any deterministic, decomposable, fan-in-2 circuit. -/
theorem algDPShap_eq {n : Nat} (smooth : Bool) {C : Circuit n}
    (hdet : C.IsDetDecomp) (hfit : C.IsFanInTwo) (hsm : smooth = true → C.IsSmooth)
    (p : Fin n → ℚ) (e : Entity n) (x : Fin n) :
    algDPShap smooth C p e x = shapProd p C.eval e x := by
  have hT := dpPass_spec smooth (conditionCircuit_isDetDecomp hdet x true)
    (conditionCircuit_isFanInTwo hfit x true) (fun hs => conditionCircuit_isSmooth (hsm hs) x true) p e
  have hF := dpPass_spec smooth (conditionCircuit_isDetDecomp hdet x false)
    (conditionCircuit_isFanInTwo hfit x false) (fun hs => conditionCircuit_isSmooth (hsm hs) x false) p e
  have hroot : C.root < (conditionCircuit C x true).nodes.length := by simpa [conditionCircuit] using hdet.1.1
  have hrootF : C.root < (conditionCircuit C x false).nodes.length := by simpa [conditionCircuit] using hdet.1.1
  obtain ⟨vT, hgT, _, hTval⟩ := hT.2 C.root hroot; obtain ⟨vF, hgF, _, hFval⟩ := hF.2 C.root hrootF
  have hvT : Circuit.varsAt (conditionCircuit C x true).nodes C.root = C.vars.erase x :=
    conditionCircuit_varsAt C.nodes x true C.root
  have hvF : Circuit.varsAt (conditionCircuit C x false).nodes C.root = C.vars.erase x :=
    conditionCircuit_varsAt C.nodes x false C.root
  have hgT' : (dpPass smooth (conditionCircuit C x true) p e).getD C.root ([], ∅) = (vT, C.vars.erase x) := by
    simp [List.getD, hgT, hvT]
  have hgF' : (dpPass smooth (conditionCircuit C x false) p e).getD C.root ([], ∅) = (vF, C.vars.erase x) := by
    simp [List.getD, hgF, hvF]
  rw [shapProd_eq_dummy_conv]; dsimp only [algDPShap]; rw [hgT', hgF']
  refine Finset.sum_congr rfl fun k _ => congrArg _ (Finset.sum_congr rfl fun ℓ hℓ => ?_)
  have hℓV : ℓ ≤ (C.vars.erase x).card := by simp only [Finset.mem_range] at hℓ; omega
  have hVT := hTval ℓ (hvT ▸ hℓV); have hVF := hFval ℓ (hvF ▸ hℓV)
  rw [hvT] at hVT; rw [hvF] at hVF; rw [hVT, hVF]; rfl

/-- Theorem 2 (Algorithm 2): Exact SHAP computation on `IsDetDecomp` circuits over `ℚ`. -/
theorem alg2SHAP_eq {n : Nat} {C : Circuit n} (h : C.IsDetDecomp) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) :
    alg2SHAP C p e x = shapProd p C.eval e x := by
  have hb := binarizeCircuit_spec h
  rw [alg2SHAP, algDPShap_eq false hb.1 hb.2.1 (fun h' => Bool.noConfusion h')]
  exact congrArg (fun f => shapProd p f e x) (funext fun e' => (hb.2.2.2 e').1)

/-- Theorem 2 (Algorithm 1): Exact SHAP computation via smoothing on `IsDetDecomp` circuits over `ℚ`. -/
theorem alg1SHAP_eq {n : Nat} {C : Circuit n} (h : C.IsDetDecomp) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) :
    alg1SHAP C p e x = shapProd p C.eval e x := by
  have hb := binarizeCircuit_spec h; have hs := smoothCircuit_spec hb.1 hb.2.1
  rw [alg1SHAP, algDPShap_eq true hs.1 hs.2.2.1 (fun _ => hs.2.1)]
  exact congrArg (fun f => shapProd p f e x) (funext fun e' => (hs.2.2.2.2 e').1.trans (hb.2.2.2 e').1)

/-- Polynomial-time (`O(|C| · n^2)`) operation bound for Algorithm 2 (`alg2SHAP`). -/
theorem alg2OpCount_le {n : Nat} {C : Circuit n} (h : C.IsDetDecomp) :
    alg2OpCount C ≤ 4 * (n + 1) * (n + 1) * (C.edgeSize + C.size + 2) + n * n := by
  have hgate : ∀ nd : CircuitNode n, dpGateOps false nd ≤ 2 * (n + 1) * (n + 1) := by
    intro nd; cases nd <;> simp only [dpGateOps, Bool.false_eq_true, ↓reduceIte] <;> nlinarith
  have hsum : ∀ l : List (CircuitNode n), (l.map (dpGateOps false)).sum ≤ 2 * (n + 1) * (n + 1) * l.length := by
    intro l; induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; have ha := hgate a; nlinarith
  have hsz := (binarizeCircuit_spec h).2.2.1; have hl := hsum (binarizeCircuit C).nodes
  dsimp only [alg2OpCount, Circuit.size] at hl hsz ⊢; nlinarith

/-- Corollary 3 (`d-DNNF`): `alg2SHAP` computes exact SHAP scores on `DM02.IsDDNNF` in `O(|G| · n^2)`. -/
theorem nnf_shap_tractable {n : Nat} {G : NNF n} (h : IsDDNNF G) (p : Fin n → ℚ) (e : Entity n) (x : Fin n) :
    alg2SHAP (nnfToCircuit G) p e x = shapProd p (evalNNF G) e x ∧
    alg2OpCount (nnfToCircuit G) ≤ 4 * (n + 1) * (n + 1) * ((nnfToCircuit G).edgeSize + 2 * G.size + 2) + n * n :=
  have hc := nnfToCircuit_spec h
  ⟨(alg2SHAP_eq hc.1 p e x).trans (congrArg (fun f => shapProd p f e x) (funext fun e' => hc.2.2.2.2 e')),
   by simpa [hc.2.2.1] using alg2OpCount_le hc.1⟩

/-- Corollary 3 (`OBDD`): `alg2SHAP` computes exact SHAP scores on `WellOrdered` `Bryant86.OBDD`s. -/
theorem obdd_shap_tractable {n : Nat} (π : Equiv.Perm (Fin n)) (G : OBDD n) (hwo : WellOrdered π G)
    (p : Fin n → ℚ) (e : Entity n) (x : Fin n) :
    alg2SHAP (obddToCircuit π G) p e x = shapProd p (evalOBDD G) e x :=
  have hc := obddToCircuit_spec π G hwo
  (alg2SHAP_eq hc.1 p e x).trans (congrArg (fun f => shapProd p f e x) (funext fun e' => hc.2.2 e'))

/-- `[Arenas23-E1]` counterexample: on `C(x₀, x₁) = x₀`, published Line 28 outputs `1/4` instead of `1/2`,
while repaired `alg2SHAP` outputs `1/2 = shapProd`. -/
theorem arenas23_E1_dummy_counterexample :
    let C : Circuit 2 := ⟨[.var ⟨0, by omega⟩], 0⟩
    let p : Fin 2 → ℚ := fun _ => 1 / 2
    let e : Entity 2 := fun _ => true
    let x : Fin 2 := ⟨0, by omega⟩
    alg2SHAP C p e x = 1 / 2 ∧ shapProd p C.eval e x = 1 / 2 ∧
    alg2SHAP_published_buggy C p e x = 1 / 4 ∧ alg2SHAP_published_buggy C p e x ≠ shapProd p C.eval e x := by
  intro C p e x
  have hc : C.IsDetDecomp := ⟨⟨by simp [C], fun i nd hnd c hc => by
    rcases i with _ | _ <;> simp [C] at hnd; subst hnd; simp [CircuitNode.children] at hc⟩,
    fun i ks hnd => by rcases i with _ | _ <;> simp [C] at hnd,
    fun i ks hnd => by rcases i with _ | _ <;> simp [C] at hnd⟩
  have hrep : alg2SHAP C p e x = 1 / 2 := by
    simp [alg2SHAP, algDPShap, binarizeCircuit, binStep, conditionCircuit, conditionNode,
      dpPass, dpGateStep, shapWeight, Finset.sum_range_succ, List.getD, C, p, e, x]
    norm_num [Nat.factorial, Nat.choose]
  have hshap : shapProd p C.eval e x = 1 / 2 := (alg2SHAP_eq hc p e x).symm.trans hrep
  have hbug : alg2SHAP_published_buggy C p e x = 1 / 4 := by
    simp [alg2SHAP_published_buggy, binarizeCircuit, binStep, conditionCircuit, conditionNode,
      dpPass, dpGateStep, shapWeight, Finset.sum_range_succ, List.getD, C, p, e, x]
    norm_num [Nat.factorial, Nat.choose]
  exact ⟨hrep, hshap, hbug, by rw [hbug, hshap]; norm_num⟩

/-- Paper Example 2 circuit `fg ∧ (dtr ∨ (¬dtr ∧ nf ∧ na))` (`0=fg, 1=dtr, 2=nf, 3=na`). -/
def ex2Circuit : Circuit 4 :=
  ⟨[.var 0, .var 1, .notGate 1, .var 2, .var 3, .andGate [2, 3, 4], .orGate [1, 5], .andGate [0, 6]], 7⟩

/-- Paper Example 2 classifier function `fg && (dtr || (!dtr && nf && na))`. -/
def ex2Classifier (e : Entity 4) : Bool := e 0 && (e 1 || (!e 1 && e 2 && e 3))

/-- Paper Example 2: `ex2Circuit` is deterministic, decomposable, computes `ex2Classifier`,
and yields exact rational SHAP values `(23/64, -9/64, 15/64, 15/64)` on `(1, 0, 1, 1)` under uniform `1/2`. -/
theorem paper_example2_shap_verified :
    ex2Circuit.IsDetDecomp ∧ (∀ e : Entity 4, ex2Circuit.eval e = ex2Classifier e) ∧
    let p : Fin 4 → ℚ := fun _ => 1 / 2
    let e : Entity 4 := ![true, false, true, true]
    shapProd p ex2Classifier e 0 = 23 / 64 ∧ shapProd p ex2Classifier e 1 = -9 / 64 ∧
    shapProd p ex2Classifier e 2 = 15 / 64 ∧ shapProd p ex2Classifier e 3 = 15 / 64 := by
  have hvv : ∀ (i : Nat) (v : Fin 4),
      ex2Circuit.nodes[i]? = some (.var v) → Circuit.varsAt ex2Circuit.nodes i = {v} :=
    fun _ _ h => Circuit.varsAt_var _ h
  have hv2 : Circuit.varsAt ex2Circuit.nodes 2 = {1} := by
    rw [Circuit.varsAt_notGate _ rfl (by decide), hvv 1 1 rfl]
  have hv5 : Circuit.varsAt ex2Circuit.nodes 5 = {1, 2, 3} := by
    rw [Circuit.varsAt_andGate (nodes := ex2Circuit.nodes) rfl
      (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> decide)]
    simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [hv2, hvv 3 2 rfl, hvv 4 3 rfl]; decide
  have hv6 : Circuit.varsAt ex2Circuit.nodes 6 = {1, 2, 3} := by
    rw [Circuit.varsAt_orGate (nodes := ex2Circuit.nodes) rfl
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> decide)]
    simp only [unionFinsets, List.foldr_cons, List.foldr_nil, Finset.union_empty]
    rw [hvv 1 1 rfl, hv5]; decide
  have hdet : ex2Circuit.IsDetDecomp := by
    refine ⟨⟨by simp [ex2Circuit], fun i nd hnd c hc => ?_⟩, ?_, ?_⟩
    · rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [ex2Circuit] at hnd <;>
        (subst hnd; simp [CircuitNode.children] at hc <;> omega)
    · intro i ks hnd p q hpq; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [ex2Circuit] at hnd
      · subst hnd; fin_cases p <;> fin_cases q <;> simp at hpq <;>
          simp [hv2, hvv 3 2 rfl, hvv 4 3 rfl, Fin.ext_iff]
      · subst hnd; obtain ⟨hp', hq'⟩ := fin_pair_lt hpq
        change Disjoint (Circuit.varsAt ex2Circuit.nodes ([0, 6][p.val]'p.isLt))
          (Circuit.varsAt ex2Circuit.nodes ([0, 6][q.val]'q.isLt))
        rw [hp', hq', hvv 0 0 rfl, hv6]; simp [Fin.ext_iff]
    · intro i ks hnd p q hpq e ⟨h1, h2⟩; rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [ex2Circuit] at hnd
      subst hnd; obtain ⟨hp', hq'⟩ := fin_pair_lt hpq
      change Circuit.evalAt ex2Circuit.nodes e ([1, 5][p.val]'p.isLt) = true at h1
      change Circuit.evalAt ex2Circuit.nodes e ([1, 5][q.val]'q.isLt) = true at h2
      rw [hp', Circuit.evalAt_var _ e rfl] at h1; rw [hq'] at h2
      rw [Circuit.evalAt_andGate (nodes := ex2Circuit.nodes) rfl
        (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> decide)] at h2
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
      rw [Circuit.evalAt_notGate _ e rfl (by decide), Circuit.evalAt_var _ e rfl] at h2; simp [h1] at h2
  have heval : ∀ e : Entity 4, ex2Circuit.eval e = ex2Classifier e := fun e => by
    have hev : ∀ (i : Nat) (v : Fin 4),
        ex2Circuit.nodes[i]? = some (.var v) → Circuit.evalAt ex2Circuit.nodes e i = e v :=
      fun _ _ h => Circuit.evalAt_var _ e h
    have e2 : Circuit.evalAt ex2Circuit.nodes e 2 = !(e 1) := by
      rw [Circuit.evalAt_notGate _ e rfl (by decide), hev 1 1 rfl]
    have e5 : Circuit.evalAt ex2Circuit.nodes e 5 = (!e 1 && e 2 && e 3) := by
      rw [Circuit.evalAt_andGate (nodes := ex2Circuit.nodes) rfl
        (fun z hz => by simp at hz; rcases hz with rfl | rfl | rfl <;> decide)]
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [e2, hev 3 2 rfl, hev 4 3 rfl]; simp [Bool.and_assoc]
    have e6 : Circuit.evalAt ex2Circuit.nodes e 6 = (e 1 || (!e 1 && e 2 && e 3)) := by
      rw [Circuit.evalAt_orGate (nodes := ex2Circuit.nodes) rfl
        (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> decide)]
      simp only [List.any_cons, List.any_nil, Bool.or_false]; rw [hev 1 1 rfl, e5]
    rw [Circuit.eval, Circuit.evalAt_andGate (nodes := ex2Circuit.nodes) rfl
      (fun z hz => by simp at hz; rcases hz with rfl | rfl <;> decide)]
    simp only [List.all_cons, List.all_nil, Bool.and_true]; rw [hev 0 0 rfl, e6]; rfl
  refine ⟨hdet, heval, ?_⟩; intro p e
  have hce_var : ∀ (S : Finset (Fin 4)) (v : Fin 4),
      condExpProd p (fun e' => e' v) e S = if v ∈ S then (if e v then 1 else 0) else p v := fun S v => by
    by_cases hv : v ∈ S
    · simp only [hv, ↓reduceIte]
      have hce : condExpProd p (fun e' => e' v) e S = condExpProd p (fun _ => e v) e S := by
        unfold condExpProd; exact Finset.sum_congr rfl fun e' he' => by simp only [(mem_cw.1 he') v hv]
      rw [hce]; cases e v <;> simp [condExpProd_const_true, condExpProd_const_false]
    · simp only [hv, ↓reduceIte, condExpProd_split_var p (fun e' => e' v) e S hv]
      rw [show (fun e' : Entity 4 => Function.update e' v true v) = fun _ => true from funext fun _ =>
          Function.update_self .., show (fun e' : Entity 4 => Function.update e' v false v) = fun _ => false from
          funext fun _ => Function.update_self .., condExpProd_const_true, condExpProd_const_false]; ring
  let ex2CE : Finset (Fin 4) → ℚ := fun S => (if (0 : Fin 4) ∈ S then 1 else 1 / 2) *
    ((if (1 : Fin 4) ∈ S then 0 else 1 / 2) + (1 - if (1 : Fin 4) ∈ S then 0 else 1 / 2) *
      ((if (2 : Fin 4) ∈ S then 1 else 1 / 2) * (if (3 : Fin 4) ∈ S then 1 else 1 / 2)))
  have hce : ∀ S : Finset (Fin 4), condExpProd p ex2Classifier e S = ex2CE S := fun S => by
    have hm : ex2Classifier = fun e' : Entity 4 => e' 0 && (e' 1 || (!e' 1 && e' 2 && e' 3)) := rfl
    rw [hm, condExpProd_indep_and (V₁ := {0}) (V₂ := {1, 2, 3}) (fun _ _ h => h 0 (by simp))
        (fun _ _ h => by rw [h 1 (by simp), h 2 (by simp), h 3 (by simp)]) (by decide),
      condExpProd_disjoint_or _ _ _ (fun e' ⟨ha, hb⟩ => by simp [ha] at hb),
      show (fun e' : Entity 4 => !e' 1 && e' 2 && e' 3) = fun e' => !e' 1 && (e' 2 && e' 3) from
        funext fun e' => Bool.and_assoc ..,
      condExpProd_indep_and (V₁ := {1}) (V₂ := {2, 3}) (fun _ _ h => by simp [h 1 (by simp)])
        (fun _ _ h => by rw [h 2 (by simp), h 3 (by simp)]) (by decide),
      condExpProd_not, condExpProd_indep_and (V₁ := {2}) (V₂ := {3})
        (fun _ _ h => h 2 (by simp)) (fun _ _ h => h 3 (by simp)) (by decide)]
    simp only [hce_var, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_true,
      p, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ex2CE]; simp
  have eval4 : ∀ (x : Fin 4) (L : Finset (Finset (Fin 4))), (Finset.univ.erase x).powerset = L →
      shapProd p ex2Classifier e x = ∑ S ∈ L, shapWeight 4 S.card * (ex2CE (insert x S) - ex2CE S) := fun x L hL => by
    unfold shapProd; rw [hL]; exact Finset.sum_congr rfl fun S _ => by rw [hce, hce]
  rw [eval4 0 {∅, {1}, {2}, {3}, {1, 2}, {1, 3}, {2, 3}, {1, 2, 3}} (by decide),
    eval4 1 {∅, {0}, {2}, {3}, {0, 2}, {0, 3}, {2, 3}, {0, 2, 3}} (by decide),
    eval4 2 {∅, {0}, {1}, {3}, {0, 1}, {0, 3}, {1, 3}, {0, 1, 3}} (by decide),
    eval4 3 {∅, {0}, {1}, {2}, {0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (repeat' (first | rw [Finset.sum_insert (by decide)] | rw [Finset.sum_singleton])) <;>
    (simp [ex2CE, shapWeight]; norm_num [Nat.factorial])

end PNP.ArenasBBL23SHAPdDNNFCore

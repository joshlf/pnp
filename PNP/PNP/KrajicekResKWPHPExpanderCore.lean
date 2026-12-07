/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT license; see LICENSE for details.
SPDX-License-Identifier: Apache-2.0 OR MIT
-/
import PNP.WeakPigeonholeCompositionCore
import PNP.ResKSwitchingCore
import PNP.ResKSwitchingAndSeparations
import PNP.AC0FregePHPLowerBound

/-!
# Sparse Bipartite Expanders & Product-Space Counting Core for Weak PHP

This core module constructs the sparse bipartite expander graph family `SparseWPHPGraph n`
(`2 * n` pigeons into `n` holes, deterministic cyclic base edges plus `64 * ceilLog2 n` random
edges per pigeon) and establishes its existence `exists_sparseWPHPGraph` for all `2 ^ 20 ≤ n` via
an explicit finite three-event union bound (bounded hole degree `≤ 18 * krD n`, small-set
expansion `8 * ceilLog2 n * |S|`, and medium-set expansion `8 * |S|`), together with elementary
pure-`Nat` binomial bounds, product-space counting (`krCountTrue_prodLists_indices`), and monotone
polynomial-vs-exponential comparison helpers supporting `PNP.KrajicekResKWPHPLowerBoundCore`.

Constructive attribution to external Lean 4 prior art: we build cleanly alongside
`cslib-community/cslib-frontier` (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`
and `Algebraic/FunctionalPigeonhole.lean`) and `open-goat/pequalnp-proofs`
(`ProofComplexity/Helpers/WeakPhpBase.lean` and `SmallPhpLin.lean`), which formalize propositional
and algebraic `PHP` variants; our contribution here provides the deterministic-plus-random
probabilistic-method construction of `SparseWPHPGraph n` on `wphpSurplusCNF (2 * n) n` and its
reusable `prodLists` / `krKSublists` counting machinery.

## Main Components

1. **Pure `Nat` Binomial, Product-Space, & Poly-vs-Exp Helpers:**
   - `krCountTrue`, `krSumMap`, `krProdNat`, `prodLists`, `krKSublists`, and
     `krCountTrue_prodLists_indices` for exact coordinate-wise counting on product spaces.
   - `kr_choose_mul_pow_le`, `kr_two_pow_ceilLog2_pred_lt`, `kr_exists_poly_le_two_pow_forall`,
     `kr_exists_max_nat`, and `kr_extend_nodup_length`.

2. **Sparse Bipartite Expander (`SparseWPHPGraph n` & `exists_sparseWPHPGraph`):**
   - Cyclic base graph `krBaseAdj` (`krBaseAdj_pigeonDeg_le`, `krBaseAdj_holeDeg_ge`,
     `krBaseAdj_holeDeg_le`) augmented with `krD n = 64 * ceilLog2 n` random edges per pigeon,
     proving `exists_sparseWPHPGraph` for every `n ≥ 2 ^ 20`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KrajicekResKWPHPExpanderCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ResKCoreAndHierarchy
open PNP.ParallelKtAndWeakProofBarrier
open PNP.ResKSwitchingCore hiding countTrue sumMap
open PNP.WeakPigeonholeComposition
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound

/-! ## Section 1: Pure `Nat` Binomial, Product-Space, & Poly-vs-Exp Helpers -/

/-- Decidable `memBool x xs = true ↔ x ∈ xs` characterization. -/
theorem kr_memBool_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  dsimp only [memBool]
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, heq⟩ => (of_decide_eq_true heq) ▸ hy,
    fun hx => ⟨x, hx, decide_eq_true rfl⟩⟩

/-- Decidable `memBool x xs = false ↔ x ∉ xs` characterization. -/
theorem kr_memBool_false_iff {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = false ↔ x ∉ xs := by
  constructor
  · intro hf hm
    rw [kr_memBool_iff.mpr hm] at hf
    cases hf
  · intro hnin
    cases hb : memBool x xs with
    | false => rfl
    | true => exact False.elim (hnin (kr_memBool_iff.mp hb))

/-- Count elements of `xs` satisfying Boolean predicate `P`. -/
def krCountTrue {α : Type} (P : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if P x then 1 else 0) + krCountTrue P xs

/-- Sum of `f` mapped over `xs`. -/
def krSumMap {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + krSumMap f xs

/-- Product of `f` over `xs`. -/
def krProdNat {α : Type} (f : α → Nat) : List α → Nat
  | [] => 1
  | x :: xs => f x * krProdNat f xs

/-- `krCountTrue` is at most list length. -/
theorem krCountTrue_le_length {α : Type} (P : α → Bool) :
    ∀ xs : List α, krCountTrue P xs ≤ xs.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      dsimp only [krCountTrue, List.length_cons]
      have ih := krCountTrue_le_length P xs
      cases P x <;> simp <;> omega

/-- Monotonicity of `krCountTrue` under pointwise implication. -/
theorem krCountTrue_mono {α : Type} {P Q : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, P x = true → Q x = true) →
      krCountTrue P xs ≤ krCountTrue Q xs
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      dsimp only [krCountTrue]
      have ih := krCountTrue_mono xs (fun y hy => h y (List.mem_cons_of_mem x hy))
      cases hp : P x with
      | false =>
          have hq : (if Q x then 1 else 0) ≥ 0 := Nat.zero_le _
          simp; omega
      | true =>
          have hqt := h x List.mem_cons_self hp
          simp [hqt]; omega

/-- Zero count when `P` is uniformly `false` on `xs`. -/
theorem krCountTrue_eq_zero_of_all_false {α : Type} {P : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, P x = false) → krCountTrue P xs = 0
  | [], _ => rfl
  | x :: xs, h => by
      dsimp only [krCountTrue]
      rw [h x List.mem_cons_self]
      have ih := krCountTrue_eq_zero_of_all_false xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [ih]

/-- Full-length count when `P` is uniformly `true` on `xs`. -/
theorem krCountTrue_eq_length_of_all_true {α : Type} {P : α → Bool} :
    ∀ xs : List α, (∀ x ∈ xs, P x = true) → krCountTrue P xs = xs.length
  | [], _ => rfl
  | x :: xs, h => by
      dsimp only [krCountTrue, List.length_cons]
      rw [h x List.mem_cons_self]
      have ih := krCountTrue_eq_length_of_all_true xs fun y hy => h y (List.mem_cons_of_mem x hy)
      simp [ih]; omega

/-- Witness extraction from positive `krCountTrue`. -/
theorem kr_exists_mem_of_countTrue_pos {α : Type} {P : α → Bool} :
    ∀ {xs : List α}, 0 < krCountTrue P xs → ∃ x ∈ xs, P x = true
  | [], h => by simp [krCountTrue] at h
  | x :: xs, h => by
      cases hx : P x with
      | true => exact ⟨x, List.mem_cons_self, hx⟩
      | false =>
          dsimp only [krCountTrue] at h
          rw [hx] at h
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
          obtain ⟨y, hy, hpy⟩ := kr_exists_mem_of_countTrue_pos h
          exact ⟨y, List.mem_cons_of_mem x hy, hpy⟩

/-- Complementary count partition identity. -/
theorem krCountTrue_add_neg {α : Type} (P : α → Bool) :
    ∀ xs : List α, krCountTrue P xs + krCountTrue (fun x => !(P x)) xs = xs.length
  | [] => rfl
  | x :: xs => by
      dsimp only [krCountTrue, List.length_cons]
      have ih := krCountTrue_add_neg P xs
      by_cases hx : P x = true <;> simp [hx] <;> omega

/-- Additivity of `krCountTrue` over list append. -/
theorem krCountTrue_append {α : Type} (P : α → Bool) :
    ∀ xs ys : List α, krCountTrue P (xs ++ ys) = krCountTrue P xs + krCountTrue P ys
  | [], ys => by simp [krCountTrue]
  | x :: xs, ys => by
      dsimp only [List.cons_append, krCountTrue]
      rw [krCountTrue_append P xs ys, Nat.add_assoc]

/-- Pullback of `krCountTrue` along `List.map`. -/
theorem krCountTrue_map {α β : Type} (P : β → Bool) (f : α → β) :
    ∀ xs : List α, krCountTrue P (xs.map f) = krCountTrue (fun x => P (f x)) xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, krCountTrue, krCountTrue_map P f xs]

/-- Expansion of `krCountTrue` over `List.flatMap` into `krSumMap`. -/
theorem krCountTrue_flatMap {α β : Type} (P : β → Bool) (f : α → List β) :
    ∀ xs : List α, krCountTrue P (xs.flatMap f) = krSumMap (fun x => krCountTrue P (f x)) xs
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, krSumMap, krCountTrue_append, krCountTrue_flatMap P f xs]

/-- Union bound for `krCountTrue` of existential `List.any`. -/
theorem krCountTrue_any_le_sumMap {α β : Type} (R : α → β → Bool) :
    ∀ (xs : List α) (ys : List β),
      krCountTrue (fun y => xs.any (fun x => R x y)) ys ≤
        krSumMap (fun x => krCountTrue (R x) ys) xs
  | [], ys => by
      dsimp only [krSumMap]
      have h0 : krCountTrue (fun y => ([] : List α).any (fun x => R x y)) ys = 0 :=
        krCountTrue_eq_zero_of_all_false ys (fun _ _ => rfl)
      rw [h0]
  | x :: xs, ys => by
      dsimp only [krSumMap]
      have hsub : krCountTrue (fun y => (x :: xs).any (fun z => R z y)) ys ≤
          krCountTrue (R x) ys + krCountTrue (fun y => xs.any (fun z => R z y)) ys := by
        induction ys with
        | nil => simp [krCountTrue]
        | cons y ys' ih =>
            dsimp only [krCountTrue]
            by_cases h1 : R x y = true <;> by_cases h2 : xs.any (fun z => R z y) = true <;>
              simp [List.any_cons, h1, h2] at ih ⊢ <;> omega
      have ih := krCountTrue_any_le_sumMap R xs ys
      omega

/-- Pointwise monotonicity of `krSumMap`. -/
theorem krSumMap_le_sumMap {α : Type} {f g : α → Nat} :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) → krSumMap f xs ≤ krSumMap g xs
  | [], _ => Nat.le_refl 0
  | x :: xs, h => by
      dsimp only [krSumMap]
      exact Nat.add_le_add (h x List.mem_cons_self)
        (krSumMap_le_sumMap xs fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Constant evaluation of `krSumMap`. -/
theorem krSumMap_const {α : Type} (c : Nat) :
    ∀ xs : List α, krSumMap (fun _ => c) xs = xs.length * c
  | [] => by simp [krSumMap]
  | _ :: xs => by
      dsimp only [krSumMap, List.length_cons]
      rw [krSumMap_const c xs, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Left-distributivity of scalar multiplication over `krSumMap`. -/
theorem kr_mul_sumMap {α : Type} (c : Nat) (f : α → Nat) :
    ∀ xs : List α, c * krSumMap f xs = krSumMap (fun x => c * f x) xs
  | [] => by simp [krSumMap]
  | x :: xs => by
      dsimp only [krSumMap]
      rw [Nat.mul_add, kr_mul_sumMap c f xs]

/-- Fubini summation swap over finite lists. -/
theorem krSumMap_comm {α β : Type} (h : α → β → Nat) :
    ∀ (xs : List α) (ys : List β),
      krSumMap (fun x => krSumMap (fun y => h x y) ys) xs =
        krSumMap (fun y => krSumMap (fun x => h x y) xs) ys
  | [], ys => by
      dsimp only [krSumMap]
      symm
      simpa [Nat.zero_mul] using krSumMap_const 0 ys
  | x :: xs, ys => by
      dsimp only [krSumMap]
      rw [krSumMap_comm h xs ys]
      induction ys with
      | nil => simp [krSumMap]
      | cons y ys' ihy =>
          dsimp only [krSumMap]
          omega

/-- Additivity of `krSumMap` over list append. -/
theorem krSumMap_append {α : Type} (f : α → Nat) :
    ∀ xs ys : List α, krSumMap f (xs ++ ys) = krSumMap f xs + krSumMap f ys
  | [], ys => by simp [krSumMap]
  | x :: xs, ys => by
      dsimp only [List.cons_append, krSumMap]
      rw [krSumMap_append f xs ys, Nat.add_assoc]

/-- Pointwise monotonicity of `krProdNat`. -/
theorem krProdNat_le_prodNat {α : Type} {f g : α → Nat} :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ g x) → krProdNat f xs ≤ krProdNat g xs
  | [], _ => Nat.le_refl 1
  | x :: xs, h => by
      dsimp only [krProdNat]
      exact Nat.mul_le_mul (h x List.mem_cons_self)
        (krProdNat_le_prodNat xs fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Constant evaluation of `krProdNat`. -/
theorem krProdNat_const {α : Type} (c : Nat) :
    ∀ xs : List α, krProdNat (fun _ => c) xs = c ^ xs.length
  | [] => rfl
  | _ :: xs => by
      dsimp only [krProdNat, List.length_cons]
      rw [krProdNat_const c xs, Nat.pow_succ, Nat.mul_comm]

/-- Positivity of `krProdNat` given positive factors. -/
theorem krProdNat_pos {α : Type} {f : α → Nat} :
    ∀ xs : List α, (∀ x ∈ xs, 1 ≤ f x) → 1 ≤ krProdNat f xs
  | [], _ => Nat.le_refl 1
  | x :: xs, h => by
      dsimp only [krProdNat]
      exact Nat.mul_pos (h x List.mem_cons_self)
        (krProdNat_pos xs fun y hy => h y (List.mem_cons_of_mem x hy))

/-- Multiplicativity of `krProdNat` over list append. -/
theorem krProdNat_append {α : Type} (f : α → Nat) :
    ∀ xs ys : List α, krProdNat f (xs ++ ys) = krProdNat f xs * krProdNat f ys
  | [], ys => by simp [krProdNat]
  | x :: xs, ys => by
      dsimp only [List.cons_append, krProdNat]
      rw [krProdNat_append f xs ys, Nat.mul_assoc]

private theorem kr_choose_le_two_pow : ∀ m i : Nat, m.choose i ≤ 2 ^ m
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | m + 1, 0 => by simp [Nat.one_le_pow]
  | m + 1, i + 1 => by
      rw [Nat.choose_succ_succ, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (kr_choose_le_two_pow m i) (kr_choose_le_two_pow m (i + 1))

private theorem kr_succ_mul_choose_eq : ∀ N K : Nat,
    (N + 1) * N.choose K = (N + 1).choose (K + 1) * (K + 1)
  | _, 0 => by simp
  | 0, K + 1 => by
      have hz1 : Nat.choose 0 (K + 1) = 0 := Nat.choose_eq_zero_of_lt (Nat.succ_pos K)
      have hz2 : Nat.choose 1 (K + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hz1, hz2]
  | N + 1, K + 1 => by
      have ih1 := kr_succ_mul_choose_eq N (K + 1)
      have ih2 := kr_succ_mul_choose_eq N K
      have h1 : (N + 2).choose (K + 2) = (N + 1).choose (K + 1) + (N + 1).choose (K + 2) :=
        Nat.choose_succ_succ (N + 1) (K + 1)
      have h2 : (N + 1).choose (K + 1) = N.choose K + N.choose (K + 1) :=
        Nat.choose_succ_succ N K
      rw [h1, h2]
      calc (N + 2) * (N.choose K + N.choose (K + 1))
          = (N + 1) * N.choose (K + 1) + (N + 1) * N.choose K + (N.choose K + N.choose (K + 1)) := by
              ring
        _ = (N + 1).choose (K + 2) * (K + 2) + (N + 1).choose (K + 1) * (K + 1) +
              (N + 1).choose (K + 1) := by rw [ih1, ih2, h2]
        _ = ((N + 1).choose (K + 1) + (N + 1).choose (K + 2)) * (K + 2) := by ring

private theorem kr_choose_mul_fac_le : ∀ K N : Nat, N.choose K * K.factorial ≤ N ^ K
  | 0, N => by simp
  | K + 1, 0 => by simp
  | K + 1, N + 1 => by
      have ih := kr_choose_mul_fac_le K N
      have hsucc := kr_succ_mul_choose_eq N K
      calc (N + 1).choose (K + 1) * (K + 1).factorial
          = (N + 1).choose (K + 1) * ((K + 1) * K.factorial) := by rw [Nat.factorial_succ]
        _ = ((N + 1).choose (K + 1) * (K + 1)) * K.factorial := (Nat.mul_assoc _ _ _).symm
        _ = ((N + 1) * N.choose K) * K.factorial := by rw [← hsucc]
        _ = (N + 1) * (N.choose K * K.factorial) := Nat.mul_assoc _ _ _
        _ ≤ (N + 1) * N ^ K := Nat.mul_le_mul_left (N + 1) ih
        _ ≤ (N + 1) * (N + 1) ^ K :=
            Nat.mul_le_mul_left (N + 1) (Nat.pow_le_pow_left (Nat.le_succ N) K)
        _ = (N + 1) ^ (K + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem kr_pow_le_add_choose_fac (m : Nat) :
    ∀ j : Nat, m ^ j ≤ (m + j).choose j * j.factorial
  | 0 => by simp
  | j + 1 => by
      have ih := kr_pow_le_add_choose_fac m j
      have hsucc := kr_succ_mul_choose_eq (m + j) j
      have hm_le : m ≤ m + j + 1 := by omega
      calc m ^ (j + 1) = m * m ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (m + j + 1) * ((m + j).choose j * j.factorial) := Nat.mul_le_mul hm_le ih
        _ = ((m + j + 1) * (m + j).choose j) * j.factorial := (Nat.mul_assoc _ _ _).symm
        _ = ((m + j + 1).choose (j + 1) * (j + 1)) * j.factorial := by rw [hsucc]
        _ = (m + j + 1).choose (j + 1) * ((j + 1) * j.factorial) := Nat.mul_assoc _ _ _
        _ = (m + j + 1).choose (j + 1) * (j + 1).factorial := by rw [← Nat.factorial_succ]

private theorem kr_pow_self_le_four_pow_fac (K : Nat) :
    K ^ K ≤ 4 ^ K * K.factorial := by
  have h1 := kr_pow_le_add_choose_fac K K
  have h2 : (K + K).choose K ≤ 4 ^ K := by
    calc (K + K).choose K ≤ 2 ^ (K + K) := kr_choose_le_two_pow (K + K) K
      _ = 2 ^ (2 * K) := by congr 1; omega
      _ = (2 ^ 2) ^ K := (Nat.pow_mul 2 2 K).symm ▸ rfl
      _ = 4 ^ K := rfl
  exact Nat.le_trans h1 (Nat.mul_le_mul_right K.factorial h2)

/-- Elementary Stirling-style binomial upper bound: `N.choose K * K ^ K ≤ (4 * N) ^ K`. -/
theorem kr_choose_mul_pow_le (N K : Nat) :
    N.choose K * K ^ K ≤ (4 * N) ^ K := by
  have h1 := kr_pow_self_le_four_pow_fac K
  have h2 := kr_choose_mul_fac_le K N
  calc N.choose K * K ^ K
      ≤ N.choose K * (4 ^ K * K.factorial) := Nat.mul_le_mul_left _ h1
    _ = 4 ^ K * (N.choose K * K.factorial) := by ring
    _ ≤ 4 ^ K * N ^ K := Nat.mul_le_mul_left (4 ^ K) h2
    _ = (4 * N) ^ K := (Nat.mul_pow 4 N K).symm

/-- Cartesian product list over a list of coordinate candidate lists. -/
def prodLists {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | L :: Ls => L.flatMap (fun x => (prodLists Ls).map (fun xs => x :: xs))

/-- Length of `prodLists Lss` equals the product of candidate list lengths. -/
theorem prodLists_length {α : Type} :
    ∀ Lss : List (List α), (prodLists Lss).length = krProdNat List.length Lss
  | [] => rfl
  | L :: Ls => by
      dsimp only [prodLists, krProdNat]
      rw [List.length_flatMap]
      have hsum : ∀ xs : List α,
          (xs.map (fun x => ((prodLists Ls).map (fun ys => x :: ys)).length)).sum =
            xs.length * (prodLists Ls).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs' ih =>
            simp only [List.map_cons, List.sum_cons, List.length_map, List.length_cons] at ih ⊢
            rw [ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hsum L, prodLists_length Ls]

/-- Membership characterization for `prodLists Lss`. -/
theorem mem_prodLists_simple {α : Type} :
    ∀ {Lss : List (List α)} {xs : List α},
      xs ∈ prodLists Lss ↔
        xs.length = Lss.length ∧
        ∀ (i : Nat) (x : α) (L : List α), xs[i]? = some x → Lss[i]? = some L → x ∈ L
  | [], xs => by
      dsimp only [prodLists]
      rw [List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, fun _ _ _ _ h => by cases h⟩
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | L :: Ls, xs => by
      dsimp only [prodLists]
      rw [List.mem_flatMap]
      constructor
      · rintro ⟨x, hxL, hm⟩
        obtain ⟨ys, hys, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hyl, hy⟩ := (mem_prodLists_simple (Lss := Ls)).mp hys
        refine ⟨by simp [hyl], fun i v C hv hC => ?_⟩
        cases i with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hv hC
            subst hv; subst hC; exact hxL
        | succ i' => exact hy i' v C hv hC
      · rintro ⟨hlen, hspec⟩
        cases xs with
        | nil => simp at hlen
        | cons x ys =>
            have hxL : x ∈ L := hspec 0 x L rfl rfl
            refine ⟨x, hxL, List.mem_map.mpr ⟨ys, (mem_prodLists_simple (Lss := Ls)).mpr
              ⟨by simpa using hlen, fun i v C hv hC => hspec (i + 1) v C hv hC⟩, rfl⟩⟩

/-- Safe list-indexing Boolean predicate. -/
def listIdxPred {α : Type} (P : Nat → α → Bool) (xs : List α) (idx : Nat) : Bool :=
  match xs[idx]? with
  | some x => P idx x
  | none => false

/-- Factorized upper bound on `krCountTrue` over coordinate-wise conditions in `prodLists`. -/
theorem krCountTrue_prodLists_indices {α : Type} :
    ∀ (Lss : List (List α)) (P : Nat → α → Bool) (start : Nat) (bound : Nat → Nat),
      (∀ (idx : Nat) (L : List α), Lss[idx]? = some L → krCountTrue (P (start + idx)) L ≤ bound (start + idx)) →
      krCountTrue (fun xs => (List.range Lss.length).all fun idx =>
        listIdxPred (fun i x => P (start + i) x) xs idx)
        (prodLists Lss) ≤
      krProdNat (fun idx => bound (start + idx)) (List.range Lss.length)
  | [], _, _, _, _ => by
      simp [prodLists, krCountTrue, krProdNat]
  | L :: Ls, P, start, bound, hb => by
      dsimp only [prodLists, List.length_cons]
      rw [krCountTrue_flatMap]
      have hterm : ∀ x ∈ L,
          krCountTrue (fun xs => (List.range (Ls.length + 1)).all fun idx =>
            listIdxPred (fun i y => P (start + i) y) xs idx)
            ((prodLists Ls).map (fun ys => x :: ys)) ≤
          (if P start x then
            krProdNat (fun idx => bound (start + 1 + idx)) (List.range Ls.length) else 0) := by
        intro x _
        rw [krCountTrue_map]
        by_cases hPx : P start x = true
        · simp only [hPx, ↓reduceIte]
          have hsub : krCountTrue (fun ys => (List.range (Ls.length + 1)).all fun idx =>
              listIdxPred (fun i y => P (start + i) y) (x :: ys) idx)
              (prodLists Ls) ≤
              krCountTrue (fun ys => (List.range Ls.length).all fun idx =>
              listIdxPred (fun i y => P (start + 1 + i) y) ys idx)
              (prodLists Ls) := by
            refine krCountTrue_mono _ fun ys _ hall => ?_
            rw [List.all_eq_true] at hall ⊢
            intro idx hidx
            have hidx' : idx + 1 ∈ List.range (Ls.length + 1) :=
              List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp hidx))
            have hh := hall (idx + 1) hidx'
            dsimp only [listIdxPred] at hh ⊢
            simpa [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 idx] using hh
          have ih := krCountTrue_prodLists_indices Ls P (start + 1) bound
            (fun idx C hC => by
              have hC' := hb (idx + 1) C hC
              simpa [Nat.add_assoc, Nat.add_comm 1 idx] using hC')
          exact Nat.le_trans hsub ih
        · have hPxF : P start x = false := Bool.eq_false_iff.mpr hPx
          simp only [hPxF, Bool.false_eq_true, ↓reduceIte]
          have h0 : krCountTrue (fun ys => (List.range (Ls.length + 1)).all fun idx =>
              listIdxPred (fun i y => P (start + i) y) (x :: ys) idx)
              (prodLists Ls) = 0 := by
            refine krCountTrue_eq_zero_of_all_false _ fun ys _ => ?_
            refine List.all_eq_false.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), ?_⟩
            simp [listIdxPred, hPxF]
          rw [h0]
      have hsum : krSumMap (fun x =>
          krCountTrue (fun xs => (List.range (Ls.length + 1)).all fun idx =>
            listIdxPred (fun i y => P (start + i) y) xs idx)
            ((prodLists Ls).map (fun ys => x :: ys))) L ≤
          krCountTrue (P start) L *
            krProdNat (fun idx => bound (start + 1 + idx)) (List.range Ls.length) := by
        calc krSumMap _ L
            ≤ krSumMap (fun x => if P start x then
                krProdNat (fun idx => bound (start + 1 + idx)) (List.range Ls.length) else 0) L :=
              krSumMap_le_sumMap L hterm
          _ = krCountTrue (P start) L *
                krProdNat (fun idx => bound (start + 1 + idx)) (List.range Ls.length) := by
              clear hterm hb
              induction L with
              | nil => simp [krSumMap, krCountTrue]
              | cons a as ihl =>
                  dsimp only [krSumMap, krCountTrue]
                  rw [ihl]
                  by_cases ha : P start a = true
                  · simp [ha]; ring
                  · simp [ha]
      have hL_bound : krCountTrue (P start) L ≤ bound start := by
        simpa using hb 0 L rfl
      have hprod_eq : krProdNat (fun idx => bound (start + idx)) (List.range (Ls.length + 1)) =
          bound start * krProdNat (fun idx => bound (start + 1 + idx)) (List.range Ls.length) := by
        have hstep : ∀ m : Nat, List.range (m + 1) = 0 :: (List.range m).map (· + 1) := by
          intro m
          induction m with
          | zero => rfl
          | succ m ihm =>
              calc List.range (m + 1 + 1)
                  = List.range (m + 1) ++ [m + 1] := List.range_succ
                _ = (0 :: (List.range m).map (· + 1)) ++ [m + 1] := by rw [ihm]
                _ = 0 :: ((List.range m).map (· + 1) ++ [m + 1]) := rfl
                _ = 0 :: ((List.range m ++ [m]).map (· + 1)) := by simp [List.map_append]
                _ = 0 :: (List.range (m + 1)).map (· + 1) := by rw [List.range_succ]
        rw [hstep Ls.length]
        dsimp only [krProdNat, Nat.add_zero]
        congr 1
        clear hsum hL_bound hterm hb
        induction Ls.length with
        | zero => rfl
        | succ m ihm =>
            rw [List.range_succ, List.map_append, List.map_singleton,
              krProdNat_append, krProdNat_append, ihm]
            dsimp only [krProdNat]
            congr 1; congr 1; ring_nf
      rw [hprod_eq]
      exact Nat.le_trans hsum (Nat.mul_le_mul_right _ hL_bound)

/-- Enumerate all `k`-element order-preserving sublists of `xs`. -/
def krKSublists {α : Type} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => krKSublists (k + 1) xs ++ (krKSublists k xs).map (fun s => x :: s)

/-- Exact binomial count `(krKSublists k xs).length = xs.length.choose k`. -/
theorem krKSublists_length {α : Type} :
    ∀ (k : Nat) (xs : List α), (krKSublists k xs).length = xs.length.choose k
  | 0, xs => by simp [krKSublists]
  | k + 1, [] => by simp [krKSublists]
  | k + 1, x :: xs => by
      dsimp only [krKSublists, List.length_cons]
      rw [List.length_append, List.length_map, krKSublists_length (k + 1) xs,
        krKSublists_length k xs, Nat.choose_succ_succ, Nat.add_comm]

/-- Membership invariants of `krKSublists k xs`. -/
theorem krKSublists_mem_props {α : Type} :
    ∀ (k : Nat) (xs s : List α),
      s ∈ krKSublists k xs →
        s.length = k ∧ (∀ y ∈ s, y ∈ xs) ∧ (xs.Nodup → s.Nodup)
  | 0, xs, s, hs => by
      have hs' : s = [] := by simp only [krKSublists, List.mem_singleton] at hs; exact hs
      subst hs'
      exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h), fun _ => List.nodup_nil⟩
  | _ + 1, [], _, hs => by simp only [krKSublists] at hs; cases hs
  | k + 1, x :: xs, s, hs => by
      simp only [krKSublists] at hs
      rcases List.mem_append.mp hs with h1 | h2
      · obtain ⟨hl, hm, hnd⟩ := krKSublists_mem_props (k + 1) xs s h1
        exact ⟨hl, fun y hy => List.mem_cons_of_mem x (hm y hy),
          fun hxs => hnd (List.nodup_cons.mp hxs).2⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
        obtain ⟨hl, hm, hnd⟩ := krKSublists_mem_props k xs t ht
        refine ⟨by simp [hl], fun y hy => ?_, fun hxs => ?_⟩
        · rcases List.mem_cons.mp hy with rfl | hyt
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem x (hm y hyt)
        · obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hxs
          exact List.nodup_cons.mpr ⟨fun hxt => hx_nin (hm x hxt), hnd hxs_nd⟩

/-- First `k` matching elements of `xs.filter p` belong to `krKSublists k xs`. -/
theorem kr_take_filter_mem_kSublists {α : Type} (p : α → Bool) :
    ∀ (k : Nat) (xs : List α), k ≤ (xs.filter p).length →
      (xs.filter p).take k ∈ krKSublists k xs
  | 0, _, _ => by simp [krKSublists]
  | _ + 1, [], hk => by simp at hk
  | k + 1, x :: xs, hk => by
      rw [List.filter_cons]
      rw [List.filter_cons] at hk
      by_cases hp : p x = true
      · simp only [hp, ↓reduceIte, List.length_cons] at hk ⊢
        rw [List.take_succ_cons]
        exact List.mem_append_right _
          (List.mem_map.mpr ⟨(xs.filter p).take k,
            kr_take_filter_mem_kSublists p k xs (by omega), rfl⟩)
      · have hpf : p x = false := Bool.eq_false_iff.mpr hp
        simp only [hpf, Bool.false_eq_true, ↓reduceIte] at hk ⊢
        exact List.mem_append_left _ (kr_take_filter_mem_kSublists p (k + 1) xs hk)

/-- Extract an exact `krKSublists K xs` representative matching a given `Nodup` subset `U` of
length `K`. -/
theorem kr_mem_kSublists_of_props {α : Type} (xs : List α) {K : Nat} (U : List α)
    (hnd : U.Nodup) (hlen : U.length = K) (hsub : ∀ x ∈ U, x ∈ xs) (hxnd : xs.Nodup) :
    ∃ V ∈ krKSublists K xs, V.Nodup ∧ V.length = K ∧ (∀ x ∈ V, x ∈ U) ∧ (∀ x ∈ U, x ∈ V) := by
  classical
  let p : α → Bool := fun x => decide (x ∈ U)
  have hfilt_sub_U : ∀ x ∈ xs.filter p, x ∈ U := fun x hx =>
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hU_sub_filt : ∀ x ∈ U, x ∈ xs.filter p := fun x hx =>
    List.mem_filter.mpr ⟨hsub x hx, decide_eq_true hx⟩
  have hfilt_nd : (xs.filter p).Nodup := List.Nodup.filter p hxnd
  have hlen_ge : K ≤ (xs.filter p).length := by
    rw [← hlen]
    exact hnd.length_le_of_subset hU_sub_filt
  have hlen_le : (xs.filter p).length ≤ K := by
    rw [← hlen]
    exact hfilt_nd.length_le_of_subset hfilt_sub_U
  have heq_len : (xs.filter p).length = K := Nat.le_antisymm hlen_le hlen_ge
  have hmem : xs.filter p ∈ krKSublists K xs := by
    have h := kr_take_filter_mem_kSublists p K xs hlen_ge
    rwa [List.take_of_length_le (by omega)] at h
  exact ⟨xs.filter p, hmem, hfilt_nd, heq_len, hfilt_sub_U, hU_sub_filt⟩

/-- Strict predecessor power bound `2 ^ (ceilLog2 n - 1) < n` for `n ≥ 2`. -/
theorem kr_two_pow_ceilLog2_pred_lt : ∀ n : Nat, 2 ≤ n → 2 ^ (ceilLog2 n - 1) < n
  | 0, hn | 1, hn => by omega
  | 2, _ => by rw [show ceilLog2 2 = 1 by rw [ceilLog2, ceilLog2]]; decide
  | n + 3, _ => by
      let m := n + 3
      let q := (n + 1 + 3) / 2
      have hq2 : 2 ≤ q := by dsimp only [q]; omega
      have hqn : q < m := by dsimp only [q, m]; omega
      have ih := kr_two_pow_ceilLog2_pred_lt q hq2
      have hc : ceilLog2 m = 1 + ceilLog2 q := by
        change ceilLog2 ((n + 1) + 2) = 1 + ceilLog2 ((n + 1 + 3) / 2)
        rw [ceilLog2]
      have hR1 : 1 ≤ ceilLog2 q := by
        have h := ceilLog2_mono 2 q hq2
        have h2 : ceilLog2 2 = 1 := by rw [ceilLog2, ceilLog2]
        omega
      have hpow : 2 ^ ceilLog2 q = 2 * 2 ^ (ceilLog2 q - 1) := by
        have heq : ceilLog2 q = (ceilLog2 q - 1) + 1 := by omega
        conv_lhs => rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hm1 : ceilLog2 m - 1 = ceilLog2 q := by omega
      rw [hm1, hpow]
      dsimp only [q, m] at ih ⊢
      omega
termination_by n => n

private theorem kr_sq_add4_le_two_pow : ∀ m : Nat, (m + 4) * (m + 4) ≤ 2 ^ (m + 4)
  | 0 => by decide
  | m + 1 => by
      have ih := kr_sq_add4_le_two_pow m
      let u := m + 4
      have h4u : 4 * u ≤ u * u := Nat.mul_le_mul_right u (by dsimp only [u]; omega)
      have hlin : 2 * u + 1 ≤ u * u := by omega
      calc (m + 1 + 4) * (m + 1 + 4) = (u + 1) * (u + 1) := rfl
        _ = u * u + (2 * u + 1) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
        _ ≤ u * u + u * u := Nat.add_le_add_left hlin _
        _ = 2 * (u * u) := (Nat.two_mul _).symm
        _ ≤ 2 * 2 ^ u := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 + 4) := by rw [Nat.pow_succ 2 u, Nat.mul_comm]

private theorem kr_le_two_pow_self : ∀ c : Nat, c ≤ 2 ^ c
  | 0 => Nat.zero_le 1
  | c + 1 => by
      have ih := kr_le_two_pow_self c
      have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega

/-- Monotone polynomial-vs-exponential threshold: `(800 * C * r ^ E) ^ 2 ≤ 2 ^ (r - 1)` holds for
every `r ≥ R₀`. -/
theorem kr_exists_poly_le_two_pow_forall (C E : Nat) :
    ∃ R₀ : Nat, 20 ≤ R₀ ∧ ∀ r : Nat, R₀ ≤ r → (800 * C * r ^ E) ^ 2 ≤ 2 ^ (r - 1) := by
  let A := 1600 * C + 4 * E + 20
  let R₀ := 2 ^ A
  have hR₀ : 20 ≤ R₀ := by
    have h1 : 20 ≤ A := by dsimp only [A]; omega
    exact Nat.le_trans h1 (kr_le_two_pow_self A)
  refine ⟨R₀, hR₀, fun r hr => ?_⟩
  let b := ceilLog2 r
  have hr2 : 2 ≤ r := Nat.le_trans (by omega : 2 ≤ 20) (Nat.le_trans hR₀ hr)
  have hbr : r ≤ 2 ^ b := le_two_pow_ceilLog2 r (by omega)
  have hpred : 2 ^ (b - 1) < r := kr_two_pow_ceilLog2_pred_lt r hr2
  have hb_ge : A ≤ b := by
    have hm := ceilLog2_mono R₀ r hr
    rwa [ceilLog2_two_pow] at hm
  have hb4 : 5 ≤ b - 1 := by dsimp only [A] at hb_ge; omega
  let m := (b - 1) - 4
  have hm_eq : m + 4 = b - 1 := by omega
  have hsq : (b - 1) * (b - 1) ≤ 2 ^ (b - 1) := by
    rw [← hm_eq]; exact kr_sq_add4_le_two_pow m
  have hC'_exp : (800 * C) ^ 2 ≤ 2 ^ (1600 * C) := by
    calc (800 * C) ^ 2
        ≤ (2 ^ (800 * C)) ^ 2 := Nat.pow_le_pow_left (kr_le_two_pow_self (800 * C)) 2
      _ = 2 ^ (800 * C * 2) := (Nat.pow_mul 2 (800 * C) 2).symm
      _ = 2 ^ (1600 * C) := by congr 1; omega
  have hC_b : 1600 * C + b * (2 * E) ≤ 2 ^ (b - 1) := by
    have hE2 : 2 * E ≤ b - 1 := by dsimp only [A] at hb_ge; omega
    have hC2 : 1600 * C ≤ b - 1 := by dsimp only [A] at hb_ge; omega
    have hb_eq : b = (b - 1) + 1 := by omega
    have hlin : 1600 * C + ((b - 1) + 1) * (2 * E) ≤ (b - 1) * (b - 1) := by
      have hmul : ((b - 1) + 1) * (2 * E) ≤ (b - 1) * (2 * E) + (b - 1) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have hmul2 : (b - 1) * (2 * E) + 2 * (b - 1) ≤ (b - 1) * (b - 1) := by
        have hsum : 2 * E + 2 ≤ b - 1 := by dsimp only [A] at hb_ge; omega
        calc (b - 1) * (2 * E) + 2 * (b - 1)
            = (b - 1) * (2 * E + 2) := by rw [Nat.mul_add, Nat.mul_comm 2 (b - 1)]
          _ ≤ (b - 1) * (b - 1) := Nat.mul_le_mul_left (b - 1) hsum
      omega
    rw [← hb_eq] at hlin
    exact Nat.le_trans hlin hsq
  calc (800 * C * r ^ E) ^ 2
      = (800 * C) ^ 2 * r ^ (2 * E) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm E 2]
    _ ≤ 2 ^ (1600 * C) * (2 ^ b) ^ (2 * E) :=
        Nat.mul_le_mul hC'_exp (Nat.pow_le_pow_left hbr (2 * E))
    _ = 2 ^ (1600 * C + b * (2 * E)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
    _ ≤ 2 ^ (2 ^ (b - 1)) := Nat.pow_le_pow_right (by decide : 0 < 2) hC_b
    _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)

/-- Maximum witness in `[0, M]` for any predicate `P` holding at `0`. -/
theorem kr_exists_max_nat (P : Nat → Prop) (M : Nat) (h0 : P 0) :
    ∃ m ≤ M, P m ∧ ∀ m' ≤ M, P m' → m' ≤ m := by
  classical
  induction M with
  | zero => exact ⟨0, Nat.le_refl 0, h0, fun m' hm' _ => hm'⟩
  | succ M ih =>
      by_cases hM : P (M + 1)
      · exact ⟨M + 1, Nat.le_refl _, hM, fun m' hm' _ => hm'⟩
      · obtain ⟨m, hmM, hPm, hmax⟩ := ih
        refine ⟨m, Nat.le_succ_of_le hmM, hPm, fun m' hm' hPm' => ?_⟩
        rcases Nat.eq_or_lt_of_le hm' with rfl | hlt
        · exact False.elim (hM hPm')
        · exact hmax m' (Nat.lt_succ_iff.mp hlt) hPm'

private theorem kr_mem_take_append_left {α : Type} :
    ∀ (U R : List α) (k : Nat), U.length ≤ k → ∀ x ∈ U, x ∈ (U ++ R).take k
  | [], _, _, _, _, hx => False.elim (List.not_mem_nil hx)
  | _ :: _, _, 0, hk, _, _ => by simp at hk
  | u :: us, R, k' + 1, hk, x, hx => by
      dsimp only [List.length_cons] at hk
      dsimp only [List.cons_append, List.take_succ_cons]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (kr_mem_take_append_left us R k' (by omega) x hx')

/-- Pad a `Nodup` list `U : List (Fin n)` of length `≤ target ≤ n` to exact length `target`. -/
theorem kr_extend_nodup_length {n target : Nat} (U : List (Fin n))
    (hu : U.Nodup) (hle : U.length ≤ target) (ht : target ≤ n) :
    ∃ V : List (Fin n), V.Nodup ∧ V.length = target ∧ ∀ x ∈ U, x ∈ V := by
  let rest := (List.finRange n).filter (fun j => !(memBool j U))
  have hrest_nd : rest.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
  have htot_nd : (U ++ rest).Nodup := by
    refine List.nodup_append.mpr ⟨hu, hrest_nd, ?_⟩
    intro a haU b haR hab
    subst hab
    have hnf := (List.mem_filter.mp haR).2
    rw [kr_memBool_iff.mpr haU] at hnf
    cases hnf
  have hsub_tot : ∀ j ∈ List.finRange n, j ∈ U ++ rest := by
    intro j hj
    cases hb : memBool j U with
    | true => exact List.mem_append_left _ (kr_memBool_iff.mp hb)
    | false =>
        exact List.mem_append_right _ (List.mem_filter.mpr ⟨hj, by simp [hb]⟩)
  have hlen_ge : n ≤ (U ++ rest).length := by
    have := (List.nodup_finRange n).length_le_of_subset hsub_tot
    simpa [List.length_finRange] using this
  let V := (U ++ rest).take target
  refine ⟨V, htot_nd.sublist (List.take_sublist _ _),
    List.length_take_of_le (Nat.le_trans ht hlen_ge), fun x hxU => ?_⟩
  exact kr_mem_take_append_left U rest target hle x hxU

/-! ## Section 2: Deterministic Cyclic Base Graph & `SparseWPHPGraph n` Existence -/

/-- Degree parameter `D := 64 * ceilLog2 n` of the sparse bipartite WPHP expander. -/
def krD (n : Nat) : Nat :=
  64 * ceilLog2 n

/-- Sparse bipartite expander between `2 * n` pigeons and `n` holes supporting Krajíček's
`Res(k)` switching and Hall-defect lower bound. -/
structure SparseWPHPGraph (n : Nat) where
  adj : Fin (2 * n) → Fin n → Bool
  pigeonDeg_le : ∀ p : Fin (2 * n),
    ((List.finRange n).filter (fun j => adj p j)).length ≤ 2 * krD n
  holeDeg_ge : ∀ j : Fin n,
    2 * krD n ≤ ((List.finRange (2 * n)).filter (fun p => adj p j)).length
  holeDeg_le : ∀ j : Fin n,
    ((List.finRange (2 * n)).filter (fun p => adj p j)).length ≤ 18 * krD n
  expand_small : ∀ S : List (Fin (2 * n)),
    S.Nodup → 1 ≤ S.length → S.length ≤ n / (32 * ceilLog2 n) →
      8 * ceilLog2 n * S.length ≤
        ((List.finRange n).filter (fun j => S.any (fun p => adj p j))).length
  expand_large : ∀ S : List (Fin (2 * n)),
    S.Nodup → n / (32 * ceilLog2 n) < S.length → S.length ≤ n / 32 →
      8 * S.length ≤
        ((List.finRange n).filter (fun j => S.any (fun p => adj p j))).length

private def krBaseAdj (n : Nat) (p : Fin (2 * n)) (j : Fin n) : Bool :=
  (List.range (krD n)).any (fun t => decide ((p.val + t) % n = j.val))

private theorem krBaseAdj_pigeonDeg_le (n : Nat) :
    ∀ p : Fin (2 * n), ((List.finRange n).filter (fun j => krBaseAdj n p j)).length ≤ krD n := by
  intro p
  have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact Fin.elim0 p)
  let targets := (List.range (krD n)).map (fun t : Nat => (⟨(p.val + t) % n, Nat.mod_lt _ hn0⟩ : Fin n))
  have hsub : ∀ j ∈ (List.finRange n).filter (fun j => krBaseAdj n p j), j ∈ targets := by
    intro j hj
    have hba := (List.mem_filter.mp hj).2
    obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hba
    refine List.mem_map.mpr ⟨t, ht, ?_⟩
    apply Fin.ext
    exact of_decide_eq_true heq
  have hnd : ((List.finRange n).filter (fun j => krBaseAdj n p j)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange n)
  exact Nat.le_trans (hnd.length_le_of_subset hsub) (by simp [targets])

private theorem kr_add_sub_cancel_mod {n j t : Nat} (hj : j < n) (ht : t < n) :
    ((j + n - t) % n + t) % n = j := by
  have heq : j + n - t + t = j + n := by omega
  rw [Nat.add_mod ((j + n - t) % n) t n, Nat.mod_mod, ← Nat.add_mod, heq,
    Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private theorem kr_mod_add_inj {n j a b : Nat} (hn : 0 < n) (ha : a < n) (hb : b < n)
    (heq : (j + a) % n = (j + b) % n) : a = b := by
  let r := n - j % n
  have h0 : (j + r) % n = 0 := by
    have hdiv : j = n * (j / n) + j % n := (Nat.div_add_mod j n).symm
    have hr : j % n < n := Nat.mod_lt j hn
    have h1 : j + r = n * (j / n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]; dsimp only [r]; omega
    rw [h1, Nat.mul_mod_right]
  have hc := congrArg (fun z => (z + r) % n) heq
  have hL : ((j + a) % n + r) % n = a := by
    rw [Nat.add_mod ((j + a) % n) r n, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_right_comm j a r, Nat.add_mod (j + r) a n, h0, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]
  have hR : ((j + b) % n + r) % n = b := by
    rw [Nat.add_mod ((j + b) % n) r n, Nat.mod_mod, ← Nat.add_mod,
      Nat.add_right_comm j b r, Nat.add_mod (j + r) b n, h0, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt hb]
  exact hL.symm.trans (hc.trans hR)

private theorem krBaseAdj_holeDeg_ge (n : Nat) (hn : 0 < n) (hDn : krD n ≤ n) :
    ∀ j : Fin n, 2 * krD n ≤ ((List.finRange (2 * n)).filter (fun p => krBaseAdj n p j)).length := by
  intro j
  let witness (q : Nat) (t : Fin (krD n)) : Fin (2 * n) :=
    ⟨(q % 2) * n + ((j.val + n - t.val % n) % n), by
      have h1 : (j.val + n - t.val % n) % n < n := Nat.mod_lt _ hn
      have h2 : q % 2 < 2 := Nat.mod_lt q (by decide)
      nlinarith⟩
  let xs := (List.finRange (krD n)).map (witness 0) ++ (List.finRange (krD n)).map (witness 1)
  have hlen_xs : xs.length = 2 * krD n := by
    dsimp only [xs]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
    omega
  have hmem_xs : ∀ p ∈ xs, p ∈ (List.finRange (2 * n)).filter (fun p => krBaseAdj n p j) := by
    intro p hp
    have hcases : (∃ t : Fin (krD n), p = witness 0 t) ∨ (∃ t : Fin (krD n), p = witness 1 t) := by
      rcases List.mem_append.mp hp with h0 | h1
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h0; exact Or.inl ⟨t, rfl⟩
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h1; exact Or.inr ⟨t, rfl⟩
    rcases hcases with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · refine List.mem_filter.mpr ⟨List.mem_finRange _,
        List.any_eq_true.mpr ⟨t.val, List.mem_range.mpr t.isLt, decide_eq_true ?_⟩⟩
      dsimp only [witness]
      have ht_lt : t.val < n := Nat.lt_of_lt_of_le t.isLt hDn
      rw [Nat.mod_eq_of_lt ht_lt, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
      exact kr_add_sub_cancel_mod j.isLt ht_lt
    · refine List.mem_filter.mpr ⟨List.mem_finRange _,
        List.any_eq_true.mpr ⟨t.val, List.mem_range.mpr t.isLt, decide_eq_true ?_⟩⟩
      dsimp only [witness]
      have ht_lt : t.val < n := Nat.lt_of_lt_of_le t.isLt hDn
      rw [Nat.mod_eq_of_lt ht_lt]
      simp only [Nat.one_mod, Nat.one_mul]
      rw [Nat.add_assoc, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod]
      exact kr_add_sub_cancel_mod j.isLt ht_lt
  have hw_inj : ∀ q, Function.Injective (witness q) := by
    intro q t₁ t₂ heq
    have hv := congrArg Fin.val heq
    dsimp only [witness] at hv
    have ht1 : t₁.val < n := Nat.lt_of_lt_of_le t₁.isLt hDn
    have ht2 : t₂.val < n := Nat.lt_of_lt_of_le t₂.isLt hDn
    rw [Nat.mod_eq_of_lt ht1, Nat.mod_eq_of_lt ht2] at hv
    have hrem : (j.val + n - t₁.val) % n = (j.val + n - t₂.val) % n := by omega
    have h1 := kr_add_sub_cancel_mod j.isLt ht1
    have h2 := kr_add_sub_cancel_mod j.isLt ht2
    have hj_add : (j.val + t₂.val) % n = (j.val + t₁.val) % n := by
      have hc := congrArg (fun z => (z + t₁.val + t₂.val) % n) hrem
      have hL : ((j.val + n - t₁.val) % n + t₁.val + t₂.val) % n = (j.val + t₂.val) % n := by
        rw [Nat.add_mod ((j.val + n - t₁.val) % n + t₁.val) t₂.val n, h1, Nat.mod_eq_of_lt ht2]
      have hR : ((j.val + n - t₂.val) % n + t₁.val + t₂.val) % n = (j.val + t₁.val) % n := by
        rw [Nat.add_right_comm ((j.val + n - t₂.val) % n) t₁.val t₂.val,
          Nat.add_mod ((j.val + n - t₂.val) % n + t₂.val) t₁.val n, h2, Nat.mod_eq_of_lt ht1]
      exact hL.symm.trans (hc.trans hR)
    exact Fin.ext (kr_mod_add_inj hn ht1 ht2 hj_add.symm)
  have hnd_xs : xs.Nodup := by
    refine List.nodup_append.mpr ⟨List.Nodup.map (hw_inj 0) (List.nodup_finRange _),
      List.Nodup.map (hw_inj 1) (List.nodup_finRange _), ?_⟩
    intro p hp0 q hq1 hpq
    subst hpq
    obtain ⟨t₁, _, ht1eq⟩ := List.mem_map.mp hp0
    obtain ⟨t₂, _, ht2eq⟩ := List.mem_map.mp hq1
    have hv := congrArg Fin.val (ht1eq.trans ht2eq.symm)
    dsimp only [witness] at hv
    have hm1 : (j.val + n - t₁.val % n) % n < n := Nat.mod_lt _ hn
    have hm2 : (j.val + n - t₂.val % n) % n < n := Nat.mod_lt _ hn
    omega
  rw [← hlen_xs]
  exact hnd_xs.length_le_of_subset hmem_xs

private theorem krBaseAdj_holeDeg_le (n : Nat) (hn : 0 < n) (hDn : krD n ≤ n) :
    ∀ j : Fin n, ((List.finRange (2 * n)).filter (fun p => krBaseAdj n p j)).length ≤ 2 * krD n := by
  intro j
  let witness (q : Nat) (t : Fin (krD n)) : Fin (2 * n) :=
    ⟨(q % 2) * n + ((j.val + n - t.val % n) % n), by
      have h1 : (j.val + n - t.val % n) % n < n := Nat.mod_lt _ hn
      have h2 : q % 2 < 2 := Nat.mod_lt q (by decide)
      nlinarith⟩
  let xs := (List.finRange (krD n)).map (witness 0) ++ (List.finRange (krD n)).map (witness 1)
  have hlen_xs : xs.length = 2 * krD n := by
    dsimp only [xs]
    rw [List.length_append, List.length_map, List.length_map, List.length_finRange]
    omega
  have hsub : ∀ p ∈ (List.finRange (2 * n)).filter (fun p => krBaseAdj n p j), p ∈ xs := by
    intro p hp
    have hba := (List.mem_filter.mp hp).2
    obtain ⟨t, ht, heq⟩ := List.any_eq_true.mp hba
    have hteq : (p.val + t) % n = j.val := of_decide_eq_true heq
    have ht_lt : t < krD n := List.mem_range.mp ht
    have htn : t < n := Nat.lt_of_lt_of_le ht_lt hDn
    have hp_lt : p.val < 2 * n := p.isLt
    have hq_lt : p.val / n < 2 :=
      (Nat.div_lt_iff_lt_mul hn).mpr hp_lt
    have hdiv : p.val = (p.val / n) * n + p.val % n := by
      rw [Nat.mul_comm (p.val / n) n]; exact (Nat.div_add_mod p.val n).symm
    have hrem : (p.val % n + t) % n = j.val := by
      have heq1 : p.val + t = n * (p.val / n) + (p.val % n + t) := by
        rw [Nat.mul_comm n (p.val / n)]; omega
      rw [heq1, Nat.mul_add_mod] at hteq
      exact hteq
    have hrem_eq : p.val % n = (j.val + n - t) % n := by
      have h_cancel : ((p.val % n + t) % n + (n - t)) % n = p.val % n := by
        have h2 : p.val % n + t + (n - t) = p.val % n + n := by omega
        rw [Nat.add_mod ((p.val % n + t) % n) (n - t) n, Nat.mod_mod, ← Nat.add_mod,
          h2, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt p.val hn)]
      have hc := congrArg (fun z => (z + (n - t)) % n) hrem
      rw [h_cancel] at hc
      rw [hc]; congr 1; omega
    have hmem_pair : p = witness (p.val / n) ⟨t, ht_lt⟩ := by
      apply Fin.ext
      show p.val = ((p.val / n) % 2) * n + ((j.val + n - t % n) % n)
      rw [Nat.mod_eq_of_lt hq_lt, Nat.mod_eq_of_lt htn, ← hrem_eq]
      exact hdiv
    rw [hmem_pair]
    cases hqv : p.val / n with
    | zero => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange _))
    | succ q' =>
        have hq0 : q' = 0 := by rw [hqv] at hq_lt; omega
        subst hq0
        exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))
  have hnd : ((List.finRange (2 * n)).filter (fun p => krBaseAdj n p j)).Nodup :=
    List.Nodup.filter _ (List.nodup_finRange (2 * n))
  exact Nat.le_trans (hnd.length_le_of_subset hsub) (by omega)

private def krGraphAdj (n D : Nat) (hn : 0 < n) (g : List (Fin n)) (p : Fin (2 * n)) (j : Fin n) : Bool :=
  krBaseAdj n p j ||
    (List.finRange D).any (fun i => decide (g.getD (p.val * D + i.val) ⟨0, hn⟩ = j))

private def krGraphSpace (n D : Nat) : List (List (Fin n)) :=
  prodLists (List.replicate (2 * n * D) (List.finRange n))

private theorem krGraphSpace_length (n D : Nat) :
    (krGraphSpace n D).length = n ^ (2 * n * D) := by
  dsimp only [krGraphSpace]
  rw [prodLists_length]
  suffices h : ∀ M : Nat, krProdNat List.length (List.replicate M (List.finRange n)) = n ^ M from h (2 * n * D)
  intro M
  induction M with
  | zero => simp [krProdNat]
  | succ m ih =>
      rw [List.replicate_succ]
      dsimp only [krProdNat]
      rw [ih, List.length_finRange, Nat.pow_succ, Nat.mul_comm]

private theorem kr_choose_bound_of_mul_le {N K B : Nat} (hK : 1 ≤ K)
    (hle : 4 * N ≤ B * K) :
    N.choose K ≤ B ^ K := by
  have h1 : N.choose K * K ^ K ≤ (B * K) ^ K :=
    Nat.le_trans (kr_choose_mul_pow_le N K) (Nat.pow_le_pow_left hle K)
  rw [Nat.mul_pow] at h1
  exact Nat.le_of_mul_le_mul_right h1 (Nat.pow_pos hK)

private theorem krGraphSpace_coord_count {n M : Nat} (P : Nat → Fin n → Bool)
    (idxs : List Nat) (hnd : idxs.Nodup) (hlt : ∀ e ∈ idxs, e < M)
    (B : Nat → Nat) (hB : ∀ e ∈ idxs, krCountTrue (P e) (List.finRange n) ≤ B e) :
    krCountTrue (fun g => idxs.all fun e => listIdxPred P g e)
      (prodLists (List.replicate M (List.finRange n))) ≤
      krProdNat B idxs * n ^ (M - idxs.length) := by
  let pFull : Nat → Fin n → Bool := fun e x =>
    if memBool e idxs then P e x else true
  let boundFull : Nat → Nat := fun e =>
    if memBool e idxs then B e else n
  have hpred : ∀ g ∈ prodLists (List.replicate M (List.finRange n)),
      (idxs.all fun e => listIdxPred P g e) = true →
      ((List.range M).all fun e => listIdxPred pFull g e) = true := by
    intro g hg hall
    obtain ⟨hglen, _⟩ := (mem_prodLists_simple (Lss := List.replicate M (List.finRange n))).mp hg
    rw [List.length_replicate] at hglen
    rw [List.all_eq_true] at hall ⊢
    intro e he
    have heM : e < M := List.mem_range.mp he
    have heg : e < g.length := hglen ▸ heM
    have hv : g[e]? = some g[e] := List.getElem?_eq_some_iff.mpr ⟨heg, rfl⟩
    dsimp only [listIdxPred]
    rw [hv]
    dsimp only [pFull]
    by_cases hm : memBool e idxs = true
    · have hmem : e ∈ idxs := kr_memBool_iff.mp hm
      have ha := hall e hmem
      dsimp only [listIdxPred] at ha
      rw [hv] at ha
      simp [hm, ha]
    · have hmf : memBool e idxs = false := Bool.eq_false_iff.mpr hm
      simp [hmf]
  have hcnt_sub := krCountTrue_mono _ hpred
  let rsRep := List.replicate M (List.finRange n)
  have hprod_bound := krCountTrue_prodLists_indices rsRep
    (fun e x => pFull e x) 0 boundFull (fun idx L hL => by
      have hLeq : L = List.finRange n := by
        by_cases hidx : idx < M
        · have hsome : rsRep[idx]? = some (List.finRange n) := by
            dsimp only [rsRep]; simp [hidx]
          rw [hsome] at hL; exact (Option.some.inj hL).symm
        · have hnone : rsRep[idx]? = none := by
            dsimp only [rsRep]; exact List.getElem?_eq_none (by simp; omega)
          rw [hnone] at hL; cases hL
      subst hLeq
      rw [Nat.zero_add]
      dsimp only [pFull, boundFull]
      by_cases hm : memBool idx idxs = true
      · simpa [hm] using hB idx (kr_memBool_iff.mp hm)
      · simpa [hm, List.length_finRange] using
          krCountTrue_le_length (fun _ : Fin n => true) (List.finRange n))
  dsimp only [rsRep] at hprod_bound
  simp only [List.length_replicate, Nat.zero_add] at hprod_bound
  have hprod_eq : ∀ (rs : List Nat) (sub : List Nat), sub.Nodup → (∀ e ∈ sub, e ∈ rs) → rs.Nodup →
      krProdNat (fun e => if memBool e sub then B e else n) rs =
        krProdNat B sub * n ^ (rs.length - sub.length) := by
    intro rs
    induction rs with
    | nil =>
        intro sub _ hsub _
        cases sub with
        | nil => simp [krProdNat]
        | cons x _ => exact False.elim (List.not_mem_nil (hsub x List.mem_cons_self))
    | cons r rs ih =>
        intro sub hs_nd hsub hrs_nd
        obtain ⟨hr_nin, hrs_nd'⟩ := List.nodup_cons.mp hrs_nd
        have hperm : ∀ e ∈ rs, (if memBool e sub then B e else n) =
            (if memBool e (sub.erase r) then B e else n) := by
          intro e he
          have hne : e ≠ r := fun heq => hr_nin (heq ▸ he)
          by_cases hs : e ∈ sub
          · have h1 : memBool e sub = true := kr_memBool_iff.mpr hs
            have h2 : memBool e (sub.erase r) = true :=
              kr_memBool_iff.mpr ((List.mem_erase_of_ne hne).mpr hs)
            simp [h1, h2]
          · have h1 : memBool e sub = false := kr_memBool_false_iff.mpr hs
            have h2 : memBool e (sub.erase r) = false :=
              kr_memBool_false_iff.mpr (fun hm => hs (List.mem_of_mem_erase hm))
            simp [h1, h2]
        have hsub_erase : ∀ e ∈ sub.erase r, e ∈ rs := by
          intro e he
          have he_sub : e ∈ sub := List.mem_of_mem_erase he
          have hnot_mem : ∀ xs : List Nat, xs.Nodup → r ∉ xs.erase r := by
            intro xs hnd_xs hr_er
            induction xs with
            | nil => cases hr_er
            | cons z zs ihz =>
                obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hnd_xs
                by_cases hzr : z = r
                · subst hzr
                  rw [List.erase_cons_head] at hr_er
                  exact hz_nin hr_er
                · rw [List.erase_cons_tail (by simp [hzr, Ne.symm hzr])] at hr_er
                  rcases List.mem_cons.mp hr_er with rfl | hzs_er
                  · exact hzr rfl
                  · exact ihz hzs_nd hzs_er
          have hne : e ≠ r := fun heq => hnot_mem sub hs_nd (heq ▸ he)
          rcases List.mem_cons.mp (hsub e he_sub) with rfl | hrs
          · exact False.elim (hne rfl)
          · exact hrs
        have hcongr_aux : ∀ rs' : List Nat,
            (∀ e ∈ rs', (if memBool e sub then B e else n) = (if memBool e (sub.erase r) then B e else n)) →
            krProdNat (fun e => if memBool e sub then B e else n) rs' =
              krProdNat (fun e => if memBool e (sub.erase r) then B e else n) rs' := by
          intro rs' hp'
          induction rs' with
          | nil => rfl
          | cons a as iha =>
              dsimp only [krProdNat]
              rw [hp' a List.mem_cons_self, iha (fun e he => hp' e (List.mem_cons_of_mem _ he))]
        have hcongr := hcongr_aux rs hperm
        have hlen_sub : sub.length ≤ (r :: rs).length :=
          hs_nd.length_le_of_subset hsub
        dsimp only [krProdNat]
        by_cases hr_sub : r ∈ sub
        · have hmr : memBool r sub = true := kr_memBool_iff.mpr hr_sub
          simp only [hmr, ↓reduceIte]
          have hih := ih (sub.erase r) (hs_nd.erase r) hsub_erase hrs_nd'
          have hprod_erase : krProdNat B sub = B r * krProdNat B (sub.erase r) := by
            suffices h : ∀ xs : List Nat, r ∈ xs → krProdNat B xs = B r * krProdNat B (xs.erase r) from
              h sub hr_sub
            intro xs hrx
            induction xs with
            | nil => cases hrx
            | cons y ys ihy =>
                dsimp only [krProdNat]
                by_cases hy : y = r
                · subst hy; rw [List.erase_cons_head]
                · rw [List.erase_cons_tail (by simp [hy, Ne.symm hy])]
                  rcases List.mem_cons.mp hrx with rfl | hys
                  · exact False.elim (hy rfl)
                  · dsimp only [krProdNat]; rw [ihy hys]; ring
          have hlen_er' : (sub.erase r).length = sub.length - 1 := List.length_erase_of_mem hr_sub
          rw [hcongr, hih, hprod_erase]
          dsimp only [List.length_cons]
          have hdiff : rs.length - (sub.erase r).length = rs.length + 1 - sub.length := by
            rw [hlen_er']
            have : 1 ≤ sub.length := List.length_pos_of_ne_nil (List.ne_nil_of_mem hr_sub)
            omega
          rw [hdiff]; ring
        · have hmr : memBool r sub = false := kr_memBool_false_iff.mpr hr_sub
          simp only [hmr, Bool.false_eq_true, ↓reduceIte]
          have her : sub.erase r = sub := List.erase_of_not_mem hr_sub
          rw [her] at hsub_erase hcongr
          have hih := ih sub hs_nd hsub_erase hrs_nd'
          rw [hcongr, hih]
          have hlen_rs : sub.length ≤ rs.length := hs_nd.length_le_of_subset hsub_erase
          dsimp only [List.length_cons]
          have hpow : n * n ^ (rs.length - sub.length) = n ^ (rs.length + 1 - sub.length) := by
            have : rs.length + 1 - sub.length = (rs.length - sub.length) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          calc n * (krProdNat B sub * n ^ (rs.length - sub.length))
              = krProdNat B sub * (n * n ^ (rs.length - sub.length)) := by ring
            _ = krProdNat B sub * n ^ (rs.length + 1 - sub.length) := by rw [hpow]
  have hsub_r : ∀ e ∈ idxs, e ∈ List.range M := fun e he => List.mem_range.mpr (hlt e he)
  have hpe := hprod_eq (List.range M) idxs hnd hsub_r List.nodup_range
  rw [List.length_range] at hpe
  exact Nat.le_trans hcnt_sub (hpe ▸ hprod_bound)

private theorem kr_geom_sum_bound (f : Nat → Nat) (B : Nat) :
    ∀ m : Nat, (∀ k < m, 4 * 2 ^ (k + 1) * f k ≤ B) →
      4 * krSumMap f (List.range m) ≤ B
  | 0, _ => by simp [krSumMap]
  | N + 1, hbound => by
      have hstrong : ∀ m ≤ N + 1, 2 ^ m * (4 * krSumMap f (List.range m)) ≤ (2 ^ m - 1) * B := by
        intro m
        induction m with
        | zero => intro _; simp [krSumMap]
        | succ m ih =>
            intro hm
            rw [List.range_succ, krSumMap_append]
            dsimp only [krSumMap]
            have ihm := ih (by omega)
            have hlast := hbound m (by omega)
            have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            calc 2 ^ (m + 1) * (4 * (krSumMap f (List.range m) + (f m + 0)))
                = 2 * (2 ^ m * (4 * krSumMap f (List.range m))) + 4 * 2 ^ (m + 1) * f m := by
                    rw [Nat.pow_succ]; ring
              _ ≤ 2 * ((2 ^ m - 1) * B) + B := Nat.add_le_add (Nat.mul_le_mul_left 2 ihm) hlast
              _ = (2 * (2 ^ m - 1) + 1) * B := by ring
              _ = (2 ^ (m + 1) - 1) * B := by congr 1; rw [Nat.pow_succ]; omega
      have hs := hstrong (N + 1) (Nat.le_refl _)
      have h2pos : 0 < 2 ^ (N + 1) := Nat.one_le_two_pow
      exact Nat.le_of_mul_le_mul_left
        (Nat.le_trans hs (Nat.mul_le_mul_right B (Nat.sub_le _ 1))) h2pos

private theorem kr_expand_pair_count (n D s K : Nat) (hDpos : 0 < D) :
    krCountTrue (fun g =>
      (krKSublists s (List.finRange (2 * n))).any fun S =>
        (krKSublists K (List.finRange n)).any fun T =>
          S.all fun p => (List.finRange D).all fun i =>
            listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val))
      (krGraphSpace n D) ≤
    (2 * n).choose s * n.choose K * K ^ (D * s) * n ^ (2 * n * D - D * s) := by
  let M := 2 * n * D
  have hsingle : ∀ S ∈ krKSublists s (List.finRange (2 * n)),
      ∀ T ∈ krKSublists K (List.finRange n),
        krCountTrue (fun g => S.all fun p => (List.finRange D).all fun i =>
          listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val)) (krGraphSpace n D) ≤
          K ^ (D * s) * n ^ (M - D * s) := by
    intro S hS T hT
    obtain ⟨hSl, _, hSnd_f⟩ := krKSublists_mem_props s (List.finRange (2 * n)) S hS
    obtain ⟨hTl, _, _⟩ := krKSublists_mem_props K (List.finRange n) T hT
    have hSnd : S.Nodup := hSnd_f (List.nodup_finRange (2 * n))
    let idxs := S.flatMap (fun p => (List.finRange D).map (fun i => p.val * D + i.val))
    have hidxs_len : idxs.length = D * s := by
      dsimp only [idxs]
      have hmap : ∀ S' : List (Fin (2 * n)),
          (S'.flatMap (fun p => (List.finRange D).map (fun i => p.val * D + i.val))).length =
            D * S'.length := by
        intro S'
        induction S' with
        | nil => simp
        | cons p S'' ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map,
              List.length_finRange, List.length_cons, ih]
            ring
      rw [hmap S, hSl]
    have hidxs_nd : idxs.Nodup := by
      refine List.nodup_flatMap.mpr ⟨fun p _ => ?_, ?_⟩
      · exact List.Nodup.map (fun i₁ i₂ heq => Fin.ext (by omega)) (List.nodup_finRange D)
      · exact (List.nodup_iff_pairwise_ne.mp hSnd).imp (fun {p₁ p₂} hne =>
          List.disjoint_left.mpr fun e he₁ he₂ => by
            obtain ⟨i₁, _, rfl⟩ := List.mem_map.mp he₁
            obtain ⟨i₂, _, heq⟩ := List.mem_map.mp he₂
            have hpv : p₁.val = p₂.val := by
              have := congrArg (· / D) heq
              rw [Nat.mul_comm p₁.val D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt i₁.isLt,
                Nat.mul_comm p₂.val D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt i₂.isLt] at this
              exact (by simpa using this : p₂.val = p₁.val).symm
            exact hne (Fin.ext hpv))
    have hidxs_lt : ∀ e ∈ idxs, e < M := by
      intro e he
      obtain ⟨p, _, hep⟩ := List.mem_flatMap.mp he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hep
      have : p.val * D + i.val < (p.val + 1) * D := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
      exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right D p.isLt)
    have hpred : krCountTrue (fun g => S.all fun p => (List.finRange D).all fun i =>
        listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val)) (krGraphSpace n D) ≤
        krCountTrue (fun g => idxs.all fun e =>
          listIdxPred (fun _ x => memBool x T) g e) (krGraphSpace n D) := by
      refine krCountTrue_mono _ fun g _ hall => ?_
      rw [List.all_eq_true] at hall ⊢
      intro e he
      obtain ⟨p, hp, hep⟩ := List.mem_flatMap.mp he
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hep
      exact List.all_eq_true.mp (hall p hp) i hi
    have hTcnt : krCountTrue (fun x : Fin n => memBool x T) (List.finRange n) ≤ K := by
      have hsub : ∀ x ∈ (List.finRange n).filter (fun x => memBool x T), x ∈ T :=
        fun x hx => kr_memBool_iff.mp (List.mem_filter.mp hx).2
      have hc_eq : ∀ (P : Fin n → Bool) (xs : List (Fin n)),
          krCountTrue P xs = (xs.filter P).length := by
        intro P xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            dsimp only [krCountTrue, List.filter_cons]
            by_cases hx : P x = true
            · simp [hx, ih]; omega
            · simp [hx, ih]
      rw [hc_eq]
      exact Nat.le_trans ((List.Nodup.filter _ (List.nodup_finRange n)).length_le_of_subset hsub)
        (Nat.le_of_eq hTl)
    have hc := krGraphSpace_coord_count (M := M) (fun _ x => memBool x T) idxs hidxs_nd hidxs_lt
      (fun _ => K) (fun _ _ => hTcnt)
    rw [krProdNat_const, hidxs_len] at hc
    exact Nat.le_trans hpred hc
  have h1 := krCountTrue_any_le_sumMap
    (fun S g => (krKSublists K (List.finRange n)).any fun T =>
      S.all fun p => (List.finRange D).all fun i =>
        listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val))
    (krKSublists s (List.finRange (2 * n))) (krGraphSpace n D)
  have h2 : ∀ S ∈ krKSublists s (List.finRange (2 * n)),
      krCountTrue (fun g => (krKSublists K (List.finRange n)).any fun T =>
        S.all fun p => (List.finRange D).all fun i =>
          listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val)) (krGraphSpace n D) ≤
        n.choose K * (K ^ (D * s) * n ^ (M - D * s)) := by
    intro S hS
    have ha := krCountTrue_any_le_sumMap
      (fun T g => S.all fun p => (List.finRange D).all fun i =>
        listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val))
      (krKSublists K (List.finRange n)) (krGraphSpace n D)
    calc krCountTrue _ _ ≤ krSumMap _ (krKSublists K (List.finRange n)) := ha
      _ ≤ krSumMap (fun _ => K ^ (D * s) * n ^ (M - D * s)) (krKSublists K (List.finRange n)) :=
          krSumMap_le_sumMap _ fun T hT => hsingle S hS T hT
      _ = n.choose K * (K ^ (D * s) * n ^ (M - D * s)) := by
          rw [krSumMap_const, krKSublists_length, List.length_finRange]
  calc krCountTrue _ _ ≤ krSumMap _ (krKSublists s (List.finRange (2 * n))) := h1
    _ ≤ krSumMap (fun _ => n.choose K * (K ^ (D * s) * n ^ (M - D * s)))
          (krKSublists s (List.finRange (2 * n))) := krSumMap_le_sumMap _ h2
    _ = (2 * n).choose s * n.choose K * K ^ (D * s) * n ^ (M - D * s) := by
        rw [krSumMap_const, krKSublists_length, List.length_finRange]; ring

/-- Probabilistic existence of a `SparseWPHPGraph n` for every `n ≥ 2 ^ 20`. -/
theorem exists_sparseWPHPGraph (n : Nat) (hn : 2 ^ 20 ≤ n) : Nonempty (SparseWPHPGraph n) := by
  let D := krD n
  let R := ceilLog2 n
  let M := 2 * n * D
  have hn0 : 0 < n := by omega
  have hR20 : 20 ≤ R := by
    have h := ceilLog2_mono (2 ^ 20) n hn
    rwa [ceilLog2_two_pow] at h
  have hnR : n ≤ 2 ^ R := le_two_pow_ceilLog2 n hn0
  have hDpos : 0 < D := by dsimp only [D, krD]; omega
  have hDn : D ≤ n := by
    have h2 : 2 ^ (R - 1) < n := kr_two_pow_ceilLog2_pred_lt n (by omega)
    have hstep : ∀ k : Nat, 64 * (k + 20) ≤ 2 ^ (k + 19) := by
      intro k
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have hk : R = (R - 20) + 20 := by omega
    have h64 := hstep (R - 20)
    rw [← hk, show R - 20 + 19 = R - 1 by omega] at h64
    dsimp only [D, krD]; omega
  let P_deg : List (Fin n) → Bool := fun g =>
    (List.finRange n).any fun j =>
      decide (18 * D < ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).length)
  let P_small_s : Nat → List (Fin n) → Bool := fun sPred g =>
    let s := sPred + 1
    (krKSublists s (List.finRange (2 * n))).any fun S =>
      (krKSublists (8 * R * s) (List.finRange n)).any fun T =>
        S.all fun p => (List.finRange D).all fun i =>
          listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val)
  let P_small : List (Fin n) → Bool := fun g =>
    (List.range (n / (32 * R))).any fun sPred => P_small_s sPred g
  let P_large_s : Nat → List (Fin n) → Bool := fun s g =>
    decide (n / (32 * R) < s) &&
    (krKSublists s (List.finRange (2 * n))).any fun S =>
      (krKSublists (8 * s) (List.finRange n)).any fun T =>
        S.all fun p => (List.finRange D).all fun i =>
          listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val)
  let P_large : List (Fin n) → Bool := fun g =>
    (List.range (n / 32 + 1)).any fun s => P_large_s s g
  have hbad1 : 4 * krCountTrue P_deg (krGraphSpace n D) ≤ n ^ M := by
    let K₁ := 16 * D
    have hK₁_pos : 1 ≤ K₁ := by dsimp only [K₁, D, krD]; omega
    have hK₁_le_M : K₁ ≤ M := by
      dsimp only [K₁, M]
      exact Nat.mul_le_mul_right D (by omega)
    have hmem_witness : ∀ g ∈ krGraphSpace n D, ∀ j : Fin n,
        18 * D < ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).length →
        ∃ T ∈ krKSublists K₁ (List.range M),
          T.all (fun e => listIdxPred (fun _ x => decide (x = j)) g e) = true := by
      intro g hg j hdeg
      have hbase := krBaseAdj_holeDeg_le n hn0 hDn j
      let hitP := (List.finRange (2 * n)).filter (fun p =>
        (List.finRange D).any (fun i => decide (g.getD (p.val * D + i.val) ⟨0, hn0⟩ = j)))
      have hsplit : ∀ p ∈ (List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j),
          p ∈ (List.finRange (2 * n)).filter (fun p => krBaseAdj n p j) ++ hitP := by
        intro p hp
        obtain ⟨hpr, hba⟩ := List.mem_filter.mp hp
        rcases (Bool.or_eq_true _ _).mp hba with hb | hr
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hpr, hb⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hpr, hr⟩)
      have hnd_all : ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).Nodup :=
        List.Nodup.filter _ (List.nodup_finRange _)
      have hlen_sum : 16 * D < hitP.length := by
        have h1 := hnd_all.length_le_of_subset hsplit
        rw [List.length_append] at h1
        omega
      let edgeOf (p : Fin (2 * n)) : Nat :=
        match (List.finRange D).find? (fun i => decide (g.getD (p.val * D + i.val) ⟨0, hn0⟩ = j)) with
        | some i => p.val * D + i.val
        | none => 0
      let E := hitP.map edgeOf
      have hE_inj : ∀ p₁ ∈ hitP, ∀ p₂ ∈ hitP, edgeOf p₁ = edgeOf p₂ → p₁ = p₂ := by
        intro p₁ hp₁ p₂ hp₂ heq
        have hfind : ∀ p ∈ hitP, ∃ i : Fin D,
            (List.finRange D).find? (fun i => decide (g.getD (p.val * D + i.val) ⟨0, hn0⟩ = j)) = some i := by
          intro p hp
          cases hf : (List.finRange D).find? _ with
          | some i => exact ⟨i, rfl⟩
          | none =>
              exfalso
              obtain ⟨_, ha⟩ := List.mem_filter.mp hp
              obtain ⟨i₀, hi₀, ha₀⟩ := List.any_eq_true.mp ha
              exact List.find?_eq_none.mp hf i₀ hi₀ ha₀
        obtain ⟨i₁, hi₁⟩ := hfind p₁ hp₁
        obtain ⟨i₂, hi₂⟩ := hfind p₂ hp₂
        have he1 : edgeOf p₁ = p₁.val * D + i₁.val := by dsimp only [edgeOf]; rw [hi₁]
        have he2 : edgeOf p₂ = p₂.val * D + i₂.val := by dsimp only [edgeOf]; rw [hi₂]
        have hv : p₁.val * D + i₁.val = p₂.val * D + i₂.val := he1.symm.trans (heq.trans he2)
        have hpv : p₁.val = p₂.val := by
          have := congrArg (· / D) hv
          rw [Nat.mul_comm p₁.val D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt i₁.isLt,
            Nat.mul_comm p₂.val D, Nat.mul_add_div hDpos, Nat.div_eq_of_lt i₂.isLt] at this
          simpa using this
        exact Fin.ext hpv
      have hE_nd : E.Nodup := List.Nodup.map_on hE_inj (List.Nodup.filter _ (List.nodup_finRange _))
      have hE_prop : ∀ e ∈ E, e < M ∧ listIdxPred (fun _ x => decide (x = j)) g e = true := by
        intro e he
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp he
        cases hf : (List.finRange D).find? (fun i => decide (g.getD (p.val * D + i.val) ⟨0, hn0⟩ = j)) with
        | none =>
            exfalso
            obtain ⟨_, ha⟩ := List.mem_filter.mp hp
            obtain ⟨i₀, hi₀, ha₀⟩ := List.any_eq_true.mp ha
            exact List.find?_eq_none.mp hf i₀ hi₀ ha₀
        | some i =>
            have hsat : g.getD (p.val * D + i.val) ⟨0, hn0⟩ = j :=
              of_decide_eq_true (List.find?_some
                (p := fun i : Fin D => decide (g.getD (p.val * D + i.val) ⟨0, hn0⟩ = j)) hf)
            have heM : p.val * D + i.val < M := by
              have : p.val * D + i.val < (p.val + 1) * D := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
              exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right D p.isLt)
            have hglen : g.length = M := by
              have := (mem_prodLists_simple (Lss := List.replicate M (List.finRange n))).mp hg
              simpa [List.length_replicate] using this.1
            have hidx_eq : listIdxPred (fun _ x => decide (x = j)) g (p.val * D + i.val) = true := by
              dsimp only [listIdxPred]
              have hv : g[p.val * D + i.val]? = some g[p.val * D + i.val] :=
                List.getElem?_eq_some_iff.mpr ⟨hglen.symm ▸ heM, rfl⟩
              rw [hv]
              have hgetD : g.getD (p.val * D + i.val) ⟨0, hn0⟩ = g[p.val * D + i.val] := by
                rw [List.getD_eq_getElem?_getD, hv]; rfl
              rw [← hgetD]
              exact decide_eq_true hsat
            have he_val : edgeOf p = p.val * D + i.val := by dsimp only [edgeOf]; rw [hf]
            rw [he_val]
            exact ⟨heM, hidx_eq⟩
      let E' := E.take K₁
      have hE'_len : E'.length = K₁ := List.length_take_of_le (by simp [E]; omega)
      have hE'_nd : E'.Nodup := hE_nd.sublist (List.take_sublist _ _)
      have hE'_sub : ∀ e ∈ E', e ∈ List.range M := fun e he =>
        List.mem_range.mpr (hE_prop e (List.mem_of_mem_take he)).1
      obtain ⟨T, hT_mem, _, _, hTU, _⟩ :=
        kr_mem_kSublists_of_props (List.range M) E' hE'_nd hE'_len hE'_sub List.nodup_range
      refine ⟨T, hT_mem, List.all_eq_true.mpr fun e he => ?_⟩
      exact (hE_prop e (List.mem_of_mem_take (hTU e he))).2
    have hsingle : ∀ j : Fin n,
        krCountTrue (fun g =>
          decide (18 * D < ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).length))
          (krGraphSpace n D) ≤ M.choose K₁ * n ^ (M - K₁) := by
      intro j
      have hsub : krCountTrue (fun g =>
          decide (18 * D < ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).length))
          (krGraphSpace n D) ≤
          krCountTrue (fun g => (krKSublists K₁ (List.range M)).any fun T =>
            T.all fun e => listIdxPred (fun _ x => decide (x = j)) g e) (krGraphSpace n D) := by
        refine krCountTrue_mono _ fun g hg hdeg => ?_
        obtain ⟨T, hT, hall⟩ := hmem_witness g hg j (of_decide_eq_true hdeg)
        exact List.any_eq_true.mpr ⟨T, hT, hall⟩
      have hsum := krCountTrue_any_le_sumMap
        (fun T g => T.all fun e => listIdxPred (fun _ x => decide (x = j)) g e)
        (krKSublists K₁ (List.range M)) (krGraphSpace n D)
      let fT : List Nat → Nat := fun T =>
        krCountTrue (fun g => T.all fun e => listIdxPred (fun _ x => decide (x = j)) g e) (krGraphSpace n D)
      have hterm : krSumMap fT (krKSublists K₁ (List.range M)) ≤ M.choose K₁ * n ^ (M - K₁) := by
        calc krSumMap fT (krKSublists K₁ (List.range M))
            ≤ krSumMap (fun _ => n ^ (M - K₁)) (krKSublists K₁ (List.range M)) := by
              refine krSumMap_le_sumMap _ fun T hT => ?_
              obtain ⟨hTl, hTsub, hTnd⟩ := krKSublists_mem_props K₁ (List.range M) T hT
              have hc := krGraphSpace_coord_count (M := M) (fun _ x => decide (x = j))
                T (hTnd List.nodup_range) (fun e he => List.mem_range.mp (hTsub e he)) (fun _ => 1)
                (fun _ _ => by
                  have hinj : ∀ xs : List (Fin n), xs.Nodup → j ∈ xs →
                      krCountTrue (fun x => decide (x = j)) xs = 1 := by
                    intro xs hnd hj
                    induction xs with
                    | nil => cases hj
                    | cons y ys ihy =>
                        obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
                        dsimp only [krCountTrue]
                        rcases List.mem_cons.mp hj with rfl | hys
                        · have hz : krCountTrue (fun x => decide (x = j)) ys = 0 :=
                            krCountTrue_eq_zero_of_all_false ys fun z hz =>
                              decide_eq_false (fun heq => hy_nin (heq ▸ hz))
                          simp [hz]
                        · have hne : decide (y = j) = false :=
                            decide_eq_false (fun heq => hy_nin (heq ▸ hys))
                          simp [hne]
                          exact ihy hys_nd hys
                  exact Nat.le_of_eq (hinj (List.finRange n) (List.nodup_finRange n) (List.mem_finRange j)))
              rw [krProdNat_const, Nat.one_pow, Nat.one_mul, hTl] at hc
              exact hc
          _ = M.choose K₁ * n ^ (M - K₁) := by
              rw [krSumMap_const, krKSublists_length, List.length_range]
      exact Nat.le_trans hsub (Nat.le_trans hsum hterm)
    have hunion : krCountTrue P_deg (krGraphSpace n D) ≤ n * (M.choose K₁ * n ^ (M - K₁)) := by
      have ha := krCountTrue_any_le_sumMap
        (fun j g => decide (18 * D < ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).length))
        (List.finRange n) (krGraphSpace n D)
      calc krCountTrue P_deg (krGraphSpace n D)
          ≤ krSumMap _ (List.finRange n) := ha
        _ ≤ krSumMap (fun _ => M.choose K₁ * n ^ (M - K₁)) (List.finRange n) :=
            krSumMap_le_sumMap _ fun j _ => hsingle j
        _ = n * (M.choose K₁ * n ^ (M - K₁)) := by rw [krSumMap_const, List.length_finRange]
    have hch_mul : M.choose K₁ * 2 ^ K₁ ≤ n ^ K₁ := by
      have h4 : (M.choose K₁ * 2 ^ K₁) * K₁ ^ K₁ ≤ n ^ K₁ * K₁ ^ K₁ := by
        calc (M.choose K₁ * 2 ^ K₁) * K₁ ^ K₁
            = (M.choose K₁ * K₁ ^ K₁) * 2 ^ K₁ := by ring
          _ ≤ (4 * M) ^ K₁ * 2 ^ K₁ := Nat.mul_le_mul_right _ (kr_choose_mul_pow_le M K₁)
          _ = (4 * M * 2) ^ K₁ := (Nat.mul_pow (4 * M) 2 K₁).symm
          _ = (n * K₁) ^ K₁ := by
              congr 1; dsimp only [M, K₁]; ring
          _ = n ^ K₁ * K₁ ^ K₁ := Nat.mul_pow n K₁ K₁
      exact Nat.le_of_mul_le_mul_right h4 (Nat.pow_pos hK₁_pos)
    have h4n_le : 4 * n ≤ 2 ^ K₁ := by
      have h4n : 4 * n ≤ 2 ^ (R + 2) := by
        rw [show R + 2 = 2 + R from Nat.add_comm R 2, Nat.pow_add]
        exact Nat.mul_le_mul_left 4 hnR
      exact Nat.le_trans h4n (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp only [K₁, D, krD]; omega))
    calc 4 * krCountTrue P_deg (krGraphSpace n D)
        ≤ 4 * (n * (M.choose K₁ * n ^ (M - K₁))) := Nat.mul_le_mul_left 4 hunion
      _ = (4 * n) * (M.choose K₁ * n ^ (M - K₁)) := by ring
      _ ≤ 2 ^ K₁ * (M.choose K₁ * n ^ (M - K₁)) := Nat.mul_le_mul_right _ h4n_le
      _ = (M.choose K₁ * 2 ^ K₁) * n ^ (M - K₁) := by ring
      _ ≤ n ^ K₁ * n ^ (M - K₁) := Nat.mul_le_mul_right _ hch_mul
      _ = n ^ M := by rw [← Nat.pow_add, Nat.add_sub_of_le hK₁_le_M]
  have hbad2 : 4 * krCountTrue P_small (krGraphSpace n D) ≤ n ^ M := by
    have hstep : ∀ sPred < n / (32 * R),
        4 * 2 ^ (sPred + 1) * krCountTrue (P_small_s sPred) (krGraphSpace n D) ≤ n ^ M := by
      intro sPred hs_lt
      let s := sPred + 1
      let K := 8 * R * s
      have houter := kr_expand_pair_count n D s K hDpos
      have hS_bound : (2 * n).choose s ≤ (8 * n) ^ s :=
        kr_choose_bound_of_mul_le (Nat.succ_pos sPred) (by
          calc 4 * (2 * n) = 8 * n := by ring
            _ ≤ 8 * n * s := Nat.le_mul_of_pos_right _ (Nat.succ_pos sPred))
      have hT_bound : n.choose K * K ^ K ≤ (4 * n) ^ K := kr_choose_mul_pow_le n K
      have hKs : K * 4 ≤ n := by
        have hs_le' : s ≤ n / (32 * R) := Nat.succ_le_of_lt hs_lt
        have h32 := (Nat.le_div_iff_mul_le (by omega)).mp hs_le'
        calc K * 4 = s * (32 * R) := by dsimp only [K]; ring
          _ ≤ n := h32
      have hK_le_M : D * s ≤ M := by
        have : s ≤ n := Nat.le_trans hs_lt (Nat.div_le_self n (32 * R))
        dsimp only [M]; calc D * s ≤ D * n := Nat.mul_le_mul_left D this
          _ ≤ D * (2 * n) := Nat.mul_le_mul_left D (by omega)
          _ = 2 * n * D := by ring
      have hD_split : D * s = K + 56 * R * s := by dsimp only [D, krD, K]; ring
      have h4_le : 4 * 2 ^ s ≤ 2 ^ (3 * s) := by
        have h1 : 4 * 2 ^ s = 2 ^ (s + 2) := by
          calc 4 * 2 ^ s = 2 ^ 2 * 2 ^ s := by ring
            _ = 2 ^ (2 + s) := (Nat.pow_add 2 2 s).symm
            _ = 2 ^ (s + 2) := by congr 1; ring
        exact h1 ▸ Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have h8n : (8 * n) ^ s ≤ (2 ^ (R + 3)) ^ s := by
        refine Nat.pow_le_pow_left ?_ s
        rw [Nat.add_comm R 3, Nat.pow_add, show (2 ^ 3 : Nat) = 8 by decide]
        exact Nat.mul_le_mul_left 8 hnR
      have hfactor_4 : 4 * 2 ^ s * (2 * n).choose s * 4 ^ K ≤ 4 ^ (56 * R * s) := by
        calc 4 * 2 ^ s * (2 * n).choose s * 4 ^ K
            ≤ 2 ^ (3 * s) * (2 ^ (R + 3)) ^ s * (2 ^ 2) ^ K :=
              Nat.mul_le_mul (Nat.mul_le_mul h4_le (Nat.le_trans hS_bound h8n)) (Nat.le_refl _)
          _ = 2 ^ ((17 * R + 6) * s) := by
              dsimp only [K]
              rw [← Nat.pow_mul, ← Nat.pow_mul 2 2 _, ← Nat.pow_add, ← Nat.pow_add]
              congr 1; ring
          _ ≤ 2 ^ (112 * R * s) := by
              refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
              have : 6 * s ≤ 6 * R * s := Nat.mul_le_mul_right s (by omega)
              nlinarith
          _ = 4 ^ (56 * R * s) := by
              rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; ring
      have hbig_num : 4 * 2 ^ s * ((2 * n).choose s * n.choose K * K ^ (D * s)) ≤ n ^ (D * s) := by
        have hfin_pow : 4 * 2 ^ s * ((2 * n).choose s * n.choose K * K ^ (D * s)) * 4 ^ (56 * R * s) ≤
            n ^ (D * s) * 4 ^ (56 * R * s) := by
          have hK_left := Nat.mul_le_mul hT_bound
            (Nat.pow_le_pow_left (by omega : K ≤ n / 4) (56 * R * s))
          have hndiv : (n / 4) * 4 ≤ n := Nat.div_mul_le_self n 4
          have h4_diff : (4 * n) ^ K * (n / 4) ^ (56 * R * s) * 4 ^ (56 * R * s) ≤
              4 ^ K * n ^ (D * s) := by
            rw [Nat.mul_pow 4 n K, Nat.mul_assoc ((4 ^ K * n ^ K)), ← Nat.mul_pow (n / 4) 4 (56 * R * s)]
            calc 4 ^ K * n ^ K * ((n / 4 * 4) ^ (56 * R * s))
                ≤ 4 ^ K * n ^ K * n ^ (56 * R * s) :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hndiv _)
              _ = 4 ^ K * n ^ (D * s) := by rw [Nat.mul_assoc, ← Nat.pow_add, ← hD_split]
          calc 4 * 2 ^ s * ((2 * n).choose s * n.choose K * K ^ (D * s)) * 4 ^ (56 * R * s)
              = (4 * 2 ^ s * (2 * n).choose s) * ((n.choose K * K ^ K) * K ^ (56 * R * s) * 4 ^ (56 * R * s)) := by
                rw [hD_split, Nat.pow_add]; ring
            _ ≤ (4 * 2 ^ s * (2 * n).choose s) * (4 ^ K * n ^ (D * s)) :=
                Nat.mul_le_mul_left _ (Nat.le_trans (Nat.mul_le_mul_right _ hK_left) h4_diff)
            _ = (4 * 2 ^ s * (2 * n).choose s * 4 ^ K) * n ^ (D * s) := by ring
            _ ≤ 4 ^ (56 * R * s) * n ^ (D * s) := Nat.mul_le_mul_right _ hfactor_4
            _ = n ^ (D * s) * 4 ^ (56 * R * s) := Nat.mul_comm _ _
        exact Nat.le_of_mul_le_mul_right hfin_pow (Nat.pow_pos (by decide : 0 < 4))
      calc 4 * 2 ^ s * krCountTrue (P_small_s sPred) (krGraphSpace n D)
          ≤ 4 * 2 ^ s * ((2 * n).choose s * n.choose K * K ^ (D * s) * n ^ (M - D * s)) :=
            Nat.mul_le_mul_left _ houter
        _ = (4 * 2 ^ s * ((2 * n).choose s * n.choose K * K ^ (D * s))) * n ^ (M - D * s) := by ring
        _ ≤ n ^ (D * s) * n ^ (M - D * s) := Nat.mul_le_mul_right _ hbig_num
        _ = n ^ M := by rw [← Nat.pow_add, Nat.add_sub_of_le hK_le_M]
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (krCountTrue_any_le_sumMap P_small_s _ _))
      (kr_geom_sum_bound (fun sPred => krCountTrue (P_small_s sPred) (krGraphSpace n D)) (n ^ M) (n / (32 * R)) hstep)
  have hbad3 : 4 * krCountTrue P_large (krGraphSpace n D) ≤ n ^ M := by
    have hstep : ∀ s < n / 32 + 1,
        4 * 2 ^ (s + 1) * krCountTrue (P_large_s s) (krGraphSpace n D) ≤ n ^ M := by
      intro s hs_lt
      by_cases hgt : n / (32 * R) < s
      · let K := 8 * s
        have hs1 : 1 ≤ s := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
        have hK1 : 1 ≤ K := by dsimp only [K]; omega
        have hs_le : s ≤ n / 32 := Nat.lt_succ_iff.mp hs_lt
        have houter_cnt : krCountTrue (P_large_s s) (krGraphSpace n D) ≤
            (2 * n).choose s * n.choose K * K ^ (D * s) * n ^ (M - D * s) := by
          have hsub : krCountTrue (P_large_s s) (krGraphSpace n D) ≤
              krCountTrue (fun g =>
                (krKSublists s (List.finRange (2 * n))).any fun S =>
                  (krKSublists K (List.finRange n)).any fun T =>
                    S.all fun p => (List.finRange D).all fun i =>
                      listIdxPred (fun _ x => memBool x T) g (p.val * D + i.val))
                (krGraphSpace n D) := by
            refine krCountTrue_mono _ fun g _ hg => ?_
            exact ((Bool.and_eq_true _ _).mp hg).2
          exact Nat.le_trans hsub (kr_expand_pair_count n D s K hDpos)
        have hn_lt : n < 64 * R * s := by
          have hdiv : n / (32 * R) + 1 ≤ s := hgt
          have h1 : n < n / (32 * R) * (32 * R) + 32 * R := Nat.lt_div_mul_add (a := n) (b := 32 * R) (by omega)
          have h1' : n < (n / (32 * R) + 1) * (32 * R) := by rw [Nat.add_mul, Nat.one_mul]; exact h1
          have h2 : (n / (32 * R) + 1) * (32 * R) ≤ s * (32 * R) := Nat.mul_le_mul_right _ hdiv
          nlinarith
        have hS_bound : (2 * n).choose s ≤ (512 * R) ^ s :=
          kr_choose_bound_of_mul_le hs1 (by
            calc 4 * (2 * n) = 8 * n := by ring
              _ ≤ 8 * (64 * R * s) := Nat.mul_le_mul_left 8 (by omega)
              _ = (512 * R) * s := by ring)
        have hT_bound : n.choose K ≤ (32 * R) ^ K :=
          kr_choose_bound_of_mul_le hK1 (by
            calc 4 * n ≤ 4 * (64 * R * s) := Nat.mul_le_mul_left 4 (by omega)
              _ = (32 * R) * K := by dsimp only [K]; ring)
        have hKs4 : 4 * K ≤ n := by
          have h32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp hs_le
          dsimp only [K]; omega
        have hDs_M : D * s ≤ M := by
          have : s ≤ n := Nat.le_trans hs_le (Nat.div_le_self n 32)
          dsimp only [M]
          calc D * s ≤ D * n := Nat.mul_le_mul_left D this
            _ ≤ D * (2 * n) := Nat.mul_le_mul_left D (by omega)
            _ = 2 * n * D := by ring
        have h512R : 512 * R ≤ 2 ^ (2 * R) := by
          have h1 : 512 * R ≤ 2 ^ 9 * 2 ^ R := by
            rw [show (2 ^ 9 : Nat) = 512 by decide]
            exact Nat.mul_le_mul_left 512 (kr_le_two_pow_self R)
          rw [← Nat.pow_add] at h1
          exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        have h4s : 4 * 2 ^ (s + 1) ≤ 2 ^ (4 * s) := by
          calc 4 * 2 ^ (s + 1) = 2 ^ 2 * 2 ^ (s + 1) := by ring
            _ = 2 ^ (2 + (s + 1)) := (Nat.pow_add 2 2 (s + 1)).symm
            _ ≤ 2 ^ (4 * s) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        have h4_le_ds : 4 * 2 ^ (s + 1) * ((2 * n).choose s * n.choose K) ≤ 4 ^ (D * s) := by
          have h32R : 32 * R ≤ 2 ^ (2 * R) := Nat.le_trans (by omega : 32 * R ≤ 512 * R) h512R
          calc 4 * 2 ^ (s + 1) * ((2 * n).choose s * n.choose K)
              ≤ 2 ^ (4 * s) * ((512 * R) ^ s * (32 * R) ^ K) :=
                Nat.mul_le_mul h4s (Nat.mul_le_mul hS_bound hT_bound)
            _ ≤ 2 ^ (4 * s) * ((2 ^ (2 * R)) ^ s * (2 ^ (2 * R)) ^ K) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left h512R s)
                  (Nat.pow_le_pow_left h32R K))
            _ = 2 ^ (4 * s + 18 * R * s) := by
                dsimp only [K]
                rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
                congr 1; ring
            _ ≤ 2 ^ (128 * R * s) := by
                refine Nat.pow_le_pow_right (by decide : 0 < 2) ?_
                have h1 : 4 * s ≤ 4 * R * s := by nlinarith
                have h2 : 4 * R * s + 18 * R * s ≤ 128 * R * s := by
                  calc 4 * R * s + 18 * R * s = 22 * (R * s) := by ring
                    _ ≤ 128 * (R * s) := Nat.mul_le_mul_right _ (by omega)
                    _ = 128 * R * s := by ring
                exact Nat.le_trans (Nat.add_le_add_right h1 _) h2
            _ = 4 ^ (D * s) := by
                dsimp only [D, krD]
                rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; ring
        have hKd : K ^ (D * s) * 4 ^ (D * s) ≤ n ^ (D * s) := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega : K * 4 ≤ n) (D * s)
        calc 4 * 2 ^ (s + 1) * krCountTrue (P_large_s s) (krGraphSpace n D)
            ≤ (4 * 2 ^ (s + 1) * ((2 * n).choose s * n.choose K)) * K ^ (D * s) * n ^ (M - D * s) := by
              calc _ ≤ 4 * 2 ^ (s + 1) * ((2 * n).choose s * n.choose K * K ^ (D * s) * n ^ (M - D * s)) :=
                    Nat.mul_le_mul_left _ houter_cnt
                _ = _ := by ring
          _ ≤ (4 ^ (D * s) * K ^ (D * s)) * n ^ (M - D * s) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4_le_ds)
          _ = (K ^ (D * s) * 4 ^ (D * s)) * n ^ (M - D * s) := by ring
          _ ≤ n ^ (D * s) * n ^ (M - D * s) := Nat.mul_le_mul_right _ hKd
          _ = n ^ M := by rw [← Nat.pow_add, Nat.add_sub_of_le hDs_M]
      · have hz : krCountTrue (P_large_s s) (krGraphSpace n D) = 0 := by
          refine krCountTrue_eq_zero_of_all_false _ fun g _ => ?_
          dsimp only [P_large_s]
          rw [decide_eq_false hgt, Bool.false_and]
        rw [hz, Nat.mul_zero]; exact Nat.zero_le _
    exact Nat.le_trans (Nat.mul_le_mul_left 4 (krCountTrue_any_le_sumMap P_large_s _ _))
      (kr_geom_sum_bound (fun s => krCountTrue (P_large_s s) (krGraphSpace n D)) (n ^ M) (n / 32 + 1) hstep)
  let anyBad : List (Fin n) → Bool := fun g => P_deg g || P_small g || P_large g
  have hbad_tot : krCountTrue anyBad (krGraphSpace n D) < (krGraphSpace n D).length := by
    have hsplit : krCountTrue anyBad (krGraphSpace n D) ≤
        krCountTrue P_deg (krGraphSpace n D) +
        krCountTrue P_small (krGraphSpace n D) +
        krCountTrue P_large (krGraphSpace n D) := by
      have hor3 : ∀ b1 b2 b3 : Bool,
          (if (b1 || b2 || b3) = true then 1 else 0) ≤
            (if b1 = true then 1 else 0) + (if b2 = true then 1 else 0) + (if b3 = true then 1 else 0) := by
        intro b1 b2 b3; cases b1 <;> cases b2 <;> cases b3 <;> decide
      dsimp only [anyBad]
      suffices h : ∀ gs : List (List (Fin n)),
          krCountTrue (fun g => P_deg g || P_small g || P_large g) gs ≤
            krCountTrue P_deg gs + krCountTrue P_small gs + krCountTrue P_large gs from h _
      intro gs
      induction gs with
      | nil => simp [krCountTrue]
      | cons g gs ih =>
          dsimp only [krCountTrue]
          have h1 := hor3 (P_deg g) (P_small g) (P_large g)
          omega
    have h4 : 4 * krCountTrue anyBad (krGraphSpace n D) ≤ 3 * n ^ (2 * n * D) := by
      dsimp only [M] at hbad1 hbad2 hbad3
      omega
    have hpos : 0 < n ^ (2 * n * D) := Nat.pow_pos hn0
    rw [krGraphSpace_length]
    omega
  have hgood_cnt : 0 < krCountTrue (fun g => !(anyBad g)) (krGraphSpace n D) := by
    have hadd := krCountTrue_add_neg anyBad (krGraphSpace n D)
    omega
  obtain ⟨g, hg_mem, hg_good⟩ := kr_exists_mem_of_countTrue_pos hgood_cnt
  have hnot1 : P_deg g = false := by
    cases h : P_deg g with
    | false => rfl
    | true => simp [anyBad, h] at hg_good
  have hnot2 : P_small g = false := by
    cases h : P_small g with
    | false => rfl
    | true => simp [anyBad, h] at hg_good
  have hnot3 : P_large g = false := by
    cases h : P_large g with
    | false => rfl
    | true => simp [anyBad, h] at hg_good
  refine ⟨{
    adj := krGraphAdj n D hn0 g
    pigeonDeg_le := fun p => by
      have hb := krBaseAdj_pigeonDeg_le n p
      let hits := (List.finRange D).map (fun i => g.getD (p.val * D + i.val) ⟨0, hn0⟩)
      have hsub : ∀ j ∈ (List.finRange n).filter (fun j => krGraphAdj n D hn0 g p j),
          j ∈ (List.finRange n).filter (fun j => krBaseAdj n p j) ++ hits := by
        intro j hj
        obtain ⟨hjr, hadj⟩ := List.mem_filter.mp hj
        rcases (Bool.or_eq_true _ _).mp hadj with hbase | hrand
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hjr, hbase⟩)
        · obtain ⟨i, _, heq⟩ := List.any_eq_true.mp hrand
          exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, of_decide_eq_true heq⟩)
      have hnd := List.Nodup.filter (fun j => krGraphAdj n D hn0 g p j) (List.nodup_finRange n)
      have hlen := hnd.length_le_of_subset hsub
      rw [List.length_append, List.length_map, List.length_finRange] at hlen
      dsimp only [D] at hlen ⊢
      omega
    holeDeg_ge := fun j => by
      have hb := krBaseAdj_holeDeg_ge n hn0 hDn j
      refine Nat.le_trans hb ((List.Nodup.filter _ (List.nodup_finRange (2 * n))).length_le_of_subset ?_)
      intro p hp
      obtain ⟨hpr, hba⟩ := List.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨hpr, by simp [krGraphAdj, hba]⟩
    holeDeg_le := fun j => by
      by_cases hgt : 18 * D < ((List.finRange (2 * n)).filter (fun p => krGraphAdj n D hn0 g p j)).length
      · exfalso
        have ht : P_deg g = true := List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true hgt⟩
        rw [ht] at hnot1; cases hnot1
      · exact Nat.le_of_not_lt hgt
    expand_small := fun S hSnd hS1 hSle => by
      let U := (List.finRange n).filter (fun j => S.any (fun p => krGraphAdj n D hn0 g p j))
      by_cases hlt : U.length < 8 * R * S.length
      · exfalso
        have hUnd : U.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
        have hK_le_n : 8 * R * S.length ≤ n := by
          have h32 := (Nat.le_div_iff_mul_le (by omega)).mp hSle
          nlinarith
        obtain ⟨V, hVnd, hVlen, hUV⟩ :=
          kr_extend_nodup_length U hUnd (Nat.le_of_lt hlt) hK_le_n
        obtain ⟨T', hT'mem, _, _, hT'V, hVT'⟩ :=
          kr_mem_kSublists_of_props (List.finRange n) V hVnd hVlen
            (fun x _ => List.mem_finRange x) (List.nodup_finRange n)
        obtain ⟨S', hS'mem, _, _, hS'S, hSS'⟩ :=
          kr_mem_kSublists_of_props (List.finRange (2 * n)) S hSnd rfl
            (fun p _ => List.mem_finRange p) (List.nodup_finRange (2 * n))
        have hs_pred_lt : S.length - 1 < n / (32 * R) := by
          dsimp only [R]; omega
        have hglen : g.length = M := by
          have := (mem_prodLists_simple (Lss := List.replicate M (List.finRange n))).mp hg_mem
          simpa [List.length_replicate] using this.1
        have hS'all : S'.all (fun p => (List.finRange D).all fun i =>
            listIdxPred (fun _ x => memBool x T') g (p.val * D + i.val)) = true := by
          rw [List.all_eq_true]; intro p hp
          rw [List.all_eq_true]; intro i _
          have heM : p.val * D + i.val < M := by
            have : p.val * D + i.val < (p.val + 1) * D := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
            exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right D p.isLt)
          let v := g[p.val * D + i.val]'(hglen.symm ▸ heM)
          have hv : g[p.val * D + i.val]? = some v :=
            List.getElem?_eq_some_iff.mpr ⟨hglen.symm ▸ heM, rfl⟩
          dsimp only [listIdxPred]
          rw [hv]
          have hv_get : g.getD (p.val * D + i.val) ⟨0, hn0⟩ = v := by
            rw [List.getD_eq_getElem?_getD, hv]; rfl
          have hvU : v ∈ U := by
            refine List.mem_filter.mpr ⟨List.mem_finRange v, List.any_eq_true.mpr ⟨p, hS'S p hp, ?_⟩⟩
            dsimp only [krGraphAdj]
            exact (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr
              ⟨i, List.mem_finRange i, decide_eq_true hv_get⟩))
          exact kr_memBool_iff.mpr (hVT' v (hUV v hvU))
        have heq_s : S.length - 1 + 1 = S.length := by omega
        have hps : P_small g = true := by
          refine List.any_eq_true.mpr ⟨S.length - 1, List.mem_range.mpr hs_pred_lt, ?_⟩
          dsimp only [P_small_s]
          rw [heq_s]
          exact List.any_eq_true.mpr ⟨S', hS'mem, List.any_eq_true.mpr ⟨T', hT'mem, hS'all⟩⟩
        rw [hps] at hnot2; cases hnot2
      · dsimp only [R] at hlt; exact Nat.le_of_not_lt hlt
    expand_large := fun S hSnd hSgt hSle => by
      let U := (List.finRange n).filter (fun j => S.any (fun p => krGraphAdj n D hn0 g p j))
      by_cases hlt : U.length < 8 * S.length
      · exfalso
        have hUnd : U.Nodup := List.Nodup.filter _ (List.nodup_finRange n)
        have hK_le_n : 8 * S.length ≤ n := by
          have h32 := (Nat.le_div_iff_mul_le (by decide : 0 < 32)).mp hSle
          omega
        obtain ⟨V, hVnd, hVlen, hUV⟩ :=
          kr_extend_nodup_length U hUnd (Nat.le_of_lt hlt) hK_le_n
        obtain ⟨T', hT'mem, _, _, hT'V, hVT'⟩ :=
          kr_mem_kSublists_of_props (List.finRange n) V hVnd hVlen
            (fun x _ => List.mem_finRange x) (List.nodup_finRange n)
        obtain ⟨S', hS'mem, _, _, hS'S, _⟩ :=
          kr_mem_kSublists_of_props (List.finRange (2 * n)) S hSnd rfl
            (fun p _ => List.mem_finRange p) (List.nodup_finRange (2 * n))
        have hglen : g.length = M := by
          have := (mem_prodLists_simple (Lss := List.replicate M (List.finRange n))).mp hg_mem
          simpa [List.length_replicate] using this.1
        have hS'all : S'.all (fun p => (List.finRange D).all fun i =>
            listIdxPred (fun _ x => memBool x T') g (p.val * D + i.val)) = true := by
          rw [List.all_eq_true]; intro p hp
          rw [List.all_eq_true]; intro i _
          have heM : p.val * D + i.val < M := by
            have : p.val * D + i.val < (p.val + 1) * D := by
              rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left i.isLt _
            exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right D p.isLt)
          let v := g[p.val * D + i.val]'(hglen.symm ▸ heM)
          have hv : g[p.val * D + i.val]? = some v :=
            List.getElem?_eq_some_iff.mpr ⟨hglen.symm ▸ heM, rfl⟩
          dsimp only [listIdxPred]
          rw [hv]
          have hv_get : g.getD (p.val * D + i.val) ⟨0, hn0⟩ = v := by
            rw [List.getD_eq_getElem?_getD, hv]; rfl
          have hvU : v ∈ U := by
            refine List.mem_filter.mpr ⟨List.mem_finRange v, List.any_eq_true.mpr ⟨p, hS'S p hp, ?_⟩⟩
            dsimp only [krGraphAdj]
            exact (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr
              ⟨i, List.mem_finRange i, decide_eq_true hv_get⟩))
          exact kr_memBool_iff.mpr (hVT' v (hUV v hvU))
        have hpl : P_large g = true := by
          refine List.any_eq_true.mpr ⟨S.length, List.mem_range.mpr (by omega), ?_⟩
          dsimp only [P_large_s]
          refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true hSgt, ?_⟩
          exact List.any_eq_true.mpr ⟨S', hS'mem, List.any_eq_true.mpr ⟨T', hT'mem, hS'all⟩⟩
        rw [hpl] at hnot3; cases hnot3
      · exact Nat.le_of_not_lt hlt
  }⟩

end PNP.KrajicekResKWPHPExpanderCore

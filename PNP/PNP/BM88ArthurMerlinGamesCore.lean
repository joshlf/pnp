/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderPHDefinability
import PNP.BogdanovTrevisanAMDerandCore
import PNP.PolyTimeTransducerBridge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Babai–Moran (1988) Core: Clocked `k`-Round Arthur–Merlin Games and Pure-`ℚ` Amplification

This module establishes the computational game model, exact rational game value, complexity-class
hierarchy, base inclusions, and inductive parallel majority amplification for
László Babai and Shlomo Moran, *"Arthur-Merlin games: A randomized proof system, and a hierarchy
of complexity classes"*, *Journal of Computer and System Sciences* **36**(2):254–276, 1988
(`doi:10.1016/0022-0000(88)90028-1`).

## Main Definitions and Theorems

1. **Concrete Clocked Polynomial-Time `k`-Round Public-Coin Games (`AMGame`):**
   - `AMGame start k` packages an actual clocked 3-symbol `BinaryMachine.Program` verifier with
     explicit polynomial clock `timeC * (|z| + 1) ^ timeD`, Arthur public-coin length
     `coinC * (|x| + 1) ^ coinD`, and Merlin message length `msgC * (|x| + 1) ^ msgD`.
   - `evalGameVal` and `AMGame.gameVal G x : ℚ` compute the exact rational value of the `k`-move
     alternating game inductively by uniform averaging over Arthur's public coins (`wordsOfLen m`)
     and maximum over Merlin's replies (`wordsOfLen wLen`).
2. **Arthur–Merlin Complexity Hierarchy & Base Inclusions:**
   - `InAMk k` (`AM[k]`, starting with Arthur), `InMAk k` (`MA[k]`, starting with Merlin),
     `InAM := InAMk 2`, `InMA := InMAk 2`, `InBPP := InAMk 1`, `InNP := InMAk 1`, and
     `InAM1` (`AM` with perfect completeness `= 1`).
   - Exact characterizations `AM[0] = MA[0] = P` (`bm88_inAMk0_iff_inBM_P`), length-padding
     invariance (`AMGame.padLengths`), dummy-move insertion (`addDummyLeading`, `addDummyTrailing`),
     monotonicity `AM[k] ⊆ AM[k + 1]` and `MA[k] ⊆ MA[k + 1]`, and the base chain
     `P ⊆ BPP ⊆ MA ⊆ AM[3]`, `P ⊆ NP ⊆ MA`, and `AM[k] ⊆ MA[k + 1] ⊆ AM[k + 2]`.
3. **Pure-`ℚ` Inductive Parallel MGF & Majority Amplification (`bm88_k_round_parallel_chernoff`,
   `bm88_parallel_game_amplification`):**
   - Proves by induction on `k` (handling arbitrary adaptive Merlin strategies across `t` parallel
     copies) the exact affine product domination bound `evalParPayoff_affine_prod_le`:
     - At `(α = 0, β = 1)`: unanimous `AND` soundness `≤ ∏_i gameVal_i`
       (`bm88_parallel_and_soundness`).
     - At `(α = 1, β = 1)`: exponential moment `E[2^S] ≤ ∏_i (1 + gameVal_i)`, yielding exact
       rational Chernoff/Hoeffding soundness `≤ ((1 + p)^2 / 2)^u ≤ (8/9)^u`
       (`bm88_k_round_parallel_chernoff`).
   - Constructs the product strategy `optStrat` to establish matching completeness `≥ 1 - (8/9)^u`
     and compiles `AMGame.parMajorityPoly G uC uD` as a genuine clocked `BinaryMachine` `k`-move
     game (`bm88_parallel_game_amplification`).
-/

set_option autoImplicit false

namespace PNP.BM88

open scoped BigOperators
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (CorePolyTimeFn core_id core_const core_fst core_snd core_fst_of core_snd_of core_comp core_pair
    core_append core_ite core_iteBool core_consBit_of core_tailW_of core_isNil_of
    core_loopBits_bounded core_unaryLenMul corePolyTimeFn_iff_bmPolyTimeFn)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.BogdanovTrevisanAMDerandCore
  (core_polyUnary wordsOfLen_add_eq_flatMap)
open PNP.SecondOrderBoundedArith
  (InBM_P)
open PNP.SecondOrderPHHierarchy
  (inBM_P_iff_corePolyTimeFn core_take core_drop core_lenLe core_lenEq core_andBool
    core_orBool core_notBool core_toUnary core_headBool)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)

/-- Binary word (`List Bool`), shared across `PNP` complexity classes. -/
abbrev Word := List Bool

/-! ## Section 1: Pure-`ℚ` List-Max, Word Slicing, and `CorePolyTimeFn` Combinators -/

/-- Non-negative rational maximum over a list, returning `0` on the empty list. -/
def listMax (xs : List ℚ) : ℚ :=
  xs.foldl max 0

private theorem foldl_max_ge_init (xs : List ℚ) (acc : ℚ) :
    acc ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => exact le_refl acc
  | cons a as ih =>
      exact le_trans (le_max_left acc a) (ih (max acc a))

private theorem foldl_max_ge_mem (xs : List ℚ) (acc : ℚ) :
    ∀ q ∈ xs, q ≤ xs.foldl max acc := by
  induction xs generalizing acc with
  | nil => intro _ h; cases h
  | cons a as ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hmem
      · exact le_trans (le_max_right acc q) (foldl_max_ge_init as (max acc q))
      · exact ih (max acc a) q hmem

private theorem foldl_max_le (xs : List ℚ) (acc B : ℚ) (hacc : acc ≤ B)
    (hxs : ∀ q ∈ xs, q ≤ B) : xs.foldl max acc ≤ B := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
      exact ih (max acc a) (max_le hacc (hxs a List.mem_cons_self))
        (fun q hq => hxs q (List.mem_cons_of_mem a hq))

private theorem foldl_max_exists (xs : List ℚ) (acc : ℚ) :
    xs.foldl max acc = acc ∨ ∃ q ∈ xs, xs.foldl max acc = q := by
  induction xs generalizing acc with
  | nil => exact Or.inl rfl
  | cons a as ih =>
      rcases ih (max acc a) with h | ⟨q, hq, heq⟩
      · rcases max_choice acc a with hm | hm
        · exact Or.inl (h.trans hm)
        · exact Or.inr ⟨a, List.mem_cons_self, h.trans hm⟩
      · exact Or.inr ⟨q, List.mem_cons_of_mem a hq, heq⟩

/-- `listMax xs` is always non-negative. -/
theorem listMax_nonneg (xs : List ℚ) : 0 ≤ listMax xs :=
  foldl_max_ge_init xs 0

/-- Every element of `xs` is bounded above by `listMax xs`. -/
theorem le_listMax {xs : List ℚ} {q : ℚ} (hq : q ∈ xs) : q ≤ listMax xs :=
  foldl_max_ge_mem xs 0 q hq

/-- If `0 ≤ B` and every element of `xs` is `≤ B`, then `listMax xs ≤ B`. -/
theorem listMax_le {xs : List ℚ} {B : ℚ} (hB : 0 ≤ B) (hxs : ∀ q ∈ xs, q ≤ B) :
    listMax xs ≤ B :=
  foldl_max_le xs 0 B hB hxs

/-- On any nonempty list of non-negative rationals, `listMax xs` is attained by some element. -/
theorem exists_eq_listMax {xs : List ℚ} (hne : xs ≠ []) (hnn : ∀ q ∈ xs, 0 ≤ q) :
    ∃ q ∈ xs, listMax xs = q := by
  rcases foldl_max_exists xs 0 with h0 | ⟨q, hq, heq⟩
  · cases xs with
    | nil => exact absurd rfl hne
    | cons a as =>
        have ha0 : 0 ≤ a := hnn a List.mem_cons_self
        have ha_le : a ≤ listMax (a :: as) := le_listMax List.mem_cons_self
        change listMax (a :: as) = 0 at h0
        exact ⟨a, List.mem_cons_self, by linarith⟩
  · exact ⟨q, hq, heq⟩

/-- Finite union bound for non-negative lists: `listMax xs ≤ xs.sum`. -/
theorem listMax_le_sum {xs : List ℚ} (hnn : ∀ q ∈ xs, 0 ≤ q) :
    listMax xs ≤ xs.sum := by
  have hsum_nn : ∀ ys : List ℚ, (∀ q ∈ ys, 0 ≤ q) → 0 ≤ ys.sum := by
    intro ys
    induction ys with
    | nil => intro _; exact le_refl 0
    | cons a as ih =>
        intro h
        rw [List.sum_cons]
        exact add_nonneg (h a List.mem_cons_self)
          (ih fun q hq => h q (List.mem_cons_of_mem a hq))
  have hmem_le_sum : ∀ ys : List ℚ, (∀ q ∈ ys, 0 ≤ q) → ∀ q ∈ ys, q ≤ ys.sum := by
    intro ys
    induction ys with
    | nil => intro _ _ h; cases h
    | cons a as ih =>
        intro h q hq
        rw [List.sum_cons]
        have ha : 0 ≤ a := h a List.mem_cons_self
        have has : ∀ x ∈ as, 0 ≤ x := fun x hx => h x (List.mem_cons_of_mem a hx)
        rcases List.mem_cons.mp hq with rfl | hmem
        · linarith [hsum_nn as has]
        · linarith [ih has q hmem]
  exact listMax_le (hsum_nn xs hnn) (hmem_le_sum xs hnn)

/-- Pointwise monotonicity of `listMax` under `List.map`. -/
theorem listMax_map_mono {α : Type} (xs : List α) (f g : α → ℚ)
    (hfg : ∀ a ∈ xs, f a ≤ g a) :
    listMax (xs.map f) ≤ listMax (xs.map g) :=
  listMax_le (listMax_nonneg _) fun q hq => by
    rcases List.mem_map.mp hq with ⟨a, ha, rfl⟩
    exact le_trans (hfg a ha) (le_listMax (List.mem_map.mpr ⟨a, ha, rfl⟩))

/-- Pointwise congruence of `listMax` under `List.map`. -/
theorem listMax_map_congr {α : Type} (xs : List α) (f g : α → ℚ)
    (hfg : ∀ a ∈ xs, f a = g a) :
    listMax (xs.map f) = listMax (xs.map g) :=
  le_antisymm
    (listMax_map_mono xs f g fun a ha => le_of_eq (hfg a ha))
    (listMax_map_mono xs g f fun a ha => le_of_eq (hfg a ha).symm)

/-- Constant non-negative function over a nonempty list has `listMax` equal to the constant. -/
theorem listMax_map_const {α : Type} {xs : List α} (hne : xs ≠ []) {c : ℚ} (hc : 0 ≤ c) :
    listMax (xs.map fun _ => c) = c := by
  refine le_antisymm (listMax_le hc fun q hq => ?_) ?_
  · rcases List.mem_map.mp hq with ⟨_, _, rfl⟩; exact le_refl c
  · cases xs with
    | nil => exact absurd rfl hne
    | cons a _ => exact le_listMax (List.mem_map.mpr ⟨a, List.mem_cons_self, rfl⟩)

/-- Scaling a `listMax` by a non-negative rational `s ≥ 0`. -/
theorem listMax_map_mul_left {α : Type} (xs : List α) (f : α → ℚ) {s : ℚ} (hs : 0 ≤ s)
    (hnn : ∀ a ∈ xs, 0 ≤ f a) :
    listMax (xs.map fun a => s * f a) = s * listMax (xs.map f) := by
  cases xs with
  | nil => simp [listMax]
  | cons a as =>
      refine le_antisymm ?_ ?_
      · refine listMax_le (mul_nonneg hs (listMax_nonneg _)) fun q hq => ?_
        rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_listMax (List.mem_map.mpr ⟨b, hb, rfl⟩)) hs
      · obtain ⟨q, hq, hmax⟩ := exists_eq_listMax (xs := (a :: as).map f)
          (by simp)
          (fun q hq => by rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩; exact hnn b hb)
        rcases List.mem_map.mp hq with ⟨b, hb, rfl⟩
        rw [hmax]
        exact le_listMax (List.mem_map.mpr ⟨b, hb, rfl⟩)

/-- Helper: non-negativity of `List.sum` over non-negative rational entries. -/
theorem list_sum_nonneg_rat {xs : List ℚ} (hnn : ∀ q ∈ xs, 0 ≤ q) : 0 ≤ xs.sum := by
  induction xs with
  | nil => exact le_refl 0
  | cons a as ih =>
      rw [List.sum_cons]
      exact add_nonneg (hnn a List.mem_cons_self)
        (ih fun q hq => hnn q (List.mem_cons_of_mem a hq))

/-- Pointwise monotonicity of `List.sum` under `List.map` over `ℚ`. -/
theorem list_sum_map_le_rat {α : Type} (xs : List α) (f g : α → ℚ)
    (hfg : ∀ a ∈ xs, f a ≤ g a) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact le_refl 0
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (hfg a List.mem_cons_self)
        (ih fun b hb => hfg b (List.mem_cons_of_mem a hb))

/-- Sum of a constant over a list in `ℚ`. -/
theorem list_sum_map_const_rat {α : Type} (xs : List α) (c : ℚ) :
    (xs.map fun _ => c).sum = (xs.length : ℚ) * c := by
  induction xs with
  | nil => simp
  | cons _ as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- Distributivity of left multiplication over `List.sum` in `ℚ`. -/
theorem list_sum_map_mul_left_rat {α : Type} (xs : List α) (c : ℚ) (f : α → ℚ) :
    (xs.map fun a => c * f a).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Distributivity of right multiplication over `List.sum` in `ℚ`. -/
theorem list_sum_map_mul_right_rat {α : Type} (xs : List α) (f : α → ℚ) (c : ℚ) :
    (xs.map fun a => f a * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Sum of a pointwise sum of two functions over a list in `ℚ`. -/
theorem list_sum_map_add_rat {α : Type} (xs : List α) (f g : α → ℚ) :
    (xs.map fun a => f a + g a).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- Sum over `List.flatMap` in `ℚ`. -/
theorem list_sum_flatMap_rat {α β : Type} (xs : List α) (g : α → List β) (f : β → ℚ) :
    ((xs.flatMap g).map f).sum = (xs.map fun a => ((g a).map f).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        ih]

/-- Fubini swap of two nested `List.sum`s in `ℚ`. -/
theorem list_sum_comm_rat {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      symm
      simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← list_sum_map_add_rat]

/-- Non-emptiness of `wordsOfLen m` for every `m : Nat`. -/
theorem wordsOfLen_ne_nil (m : Nat) : wordsOfLen m ≠ [] := by
  intro h
  have hl := wordsOfLen_length m
  rw [h, List.length_nil] at hl
  have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  omega

/-- Extract the `i`-th fixed-width slice of length `stride` from a concatenated bitstring `w`. -/
def sliceWord (w : Word) (i stride : Nat) : Word :=
  (w.drop (i * stride)).take stride

/-- Taking slice `0` of `u ++ v` when `u.length = m` recovers `u`. -/
theorem sliceWord_append_zero {u v : Word} {m : Nat} (hu : u.length = m) :
    sliceWord (u ++ v) 0 m = u := by
  simp only [sliceWord, Nat.zero_mul, List.drop_zero, List.take_left' hu]

/-- Taking slice `i + 1` of `u ++ v` when `u.length = m` equals slice `i` of `v`. -/
theorem sliceWord_append_succ {u v : Word} {i m : Nat} (hu : u.length = m) :
    sliceWord (u ++ v) (i + 1) m = sliceWord v i m := by
  simp only [sliceWord, show (i + 1) * m = m + i * m by rw [Nat.succ_mul, Nat.add_comm],
    ← List.drop_drop, List.drop_left' hu]

/-- Every slice `i < t` of a word `w ∈ wordsOfLen (t * m)` belongs to `wordsOfLen m`. -/
theorem sliceWord_mem_wordsOfLen {t m : Nat} {w : Word} (hw : w ∈ wordsOfLen (t * m))
    (i : Fin t) : sliceWord w i.1 m ∈ wordsOfLen m := by
  rw [mem_wordsOfLen_iff] at hw ⊢
  simp only [sliceWord, List.length_take, List.length_drop, hw]
  have hi : (i.1 + 1) * m ≤ t * m := Nat.mul_le_mul_right m i.2
  rw [Nat.succ_mul] at hi
  omega

/-- Concatenating `t` words of length `m` into a single word of length `t * m`. -/
def packWords : {t : Nat} → (Fin t → Word) → Word
  | 0, _ => []
  | _ + 1, ws => ws 0 ++ packWords (fun j => ws j.succ)

/-- `packWords ws` has length `t * m` when every `ws i` has length `m`. -/
theorem packWords_length {m : Nat} :
    ∀ {t : Nat} (ws : Fin t → Word), (∀ i, (ws i).length = m) →
      (packWords ws).length = t * m
  | 0, _, _ => by simp [packWords]
  | t + 1, ws, hlen => by
      simp only [packWords, List.length_append, hlen 0,
        packWords_length (fun j => ws j.succ) (fun j => hlen j.succ)]
      rw [Nat.succ_mul, Nat.add_comm]

/-- `packWords ws` belongs to `wordsOfLen (t * m)` when every `ws i` has length `m`. -/
theorem packWords_mem_wordsOfLen {m : Nat} {t : Nat} (ws : Fin t → Word)
    (hlen : ∀ i, (ws i).length = m) :
    packWords ws ∈ wordsOfLen (t * m) :=
  (mem_wordsOfLen_iff _ _).mpr (packWords_length ws hlen)

/-- Slicing `packWords ws` at coordinate `i` recovers `ws i`. -/
theorem sliceWord_packWords {m : Nat} :
    ∀ {t : Nat} (ws : Fin t → Word), (∀ i, (ws i).length = m) →
      ∀ i : Fin t, sliceWord (packWords ws) i.1 m = ws i
  | 0, _, _, i => Fin.elim0 i
  | _ + 1, ws, hlen, i => by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [packWords] using sliceWord_append_zero (v := packWords (fun j => ws j.succ)) (hlen 0)
      · have h1 := sliceWord_append_succ (v := packWords (fun k => ws k.succ)) (i := j.1) (hlen 0)
        have h2 := sliceWord_packWords (fun k => ws k.succ) (fun k => hlen k.succ) j
        simpa [packWords] using h1.trans h2

/-- Exact product-sum identity over `wordsOfLen (t * m)`: the sum of a coordinatewise product
over all concatenated `t`-tuples factors into the product of coordinate sums. -/
theorem sum_wordsOfLen_prod_rat (m : Nat) :
    ∀ (t : Nat) (F : Fin t → Word → ℚ),
      ((wordsOfLen (t * m)).map fun R => ∏ i : Fin t, F i (sliceWord R i.1 m)).sum =
        ∏ i : Fin t, ((wordsOfLen m).map (F i)).sum
  | 0, F => by simp [wordsOfLen]
  | t + 1, F => by
      have hmul : (t + 1) * m = m + t * m := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hmul, wordsOfLen_add_eq_flatMap m (t * m), list_sum_flatMap_rat]
      have hinner :
          ((wordsOfLen m).map fun u =>
            (((wordsOfLen (t * m)).map (u ++ ·)).map fun R =>
              ∏ i : Fin (t + 1), F i (sliceWord R i.1 m)).sum) =
          ((wordsOfLen m).map fun u =>
            F 0 u * ∏ j : Fin t, ((wordsOfLen m).map (F j.succ)).sum) := by
        refine List.map_congr_left fun u hu => ?_
        have huM : u.length = m := (mem_wordsOfLen_iff m u).mp hu
        rw [List.map_map]
        have hpt :
            ((wordsOfLen (t * m)).map
              ((fun R => ∏ i : Fin (t + 1), F i (sliceWord R i.1 m)) ∘ (u ++ ·))) =
            ((wordsOfLen (t * m)).map fun v =>
              F 0 u * ∏ j : Fin t, F j.succ (sliceWord v j.1 m)) := by
          refine List.map_congr_left fun v _ => ?_
          simp only [Function.comp_def, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
            sliceWord_append_zero huM, sliceWord_append_succ huM]
        rw [hpt, list_sum_map_mul_left_rat, sum_wordsOfLen_prod_rat m t (fun j => F j.succ)]
      rw [hinner, list_sum_map_mul_right_rat, Fin.prod_univ_succ]

/-- Exact average-of-product factorization over `wordsOfLen (t * m)`. -/
theorem avg_wordsOfLen_prod_rat (m t : Nat) (F : Fin t → Word → ℚ) :
    ((wordsOfLen (t * m)).map fun R => ∏ i : Fin t, F i (sliceWord R i.1 m)).sum /
        (2 : ℚ) ^ (t * m) =
      ∏ i : Fin t, (((wordsOfLen m).map (F i)).sum / (2 : ℚ) ^ m) := by
  rw [sum_wordsOfLen_prod_rat m t F, Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- Iterated `fstWord` extracting the base input `x` from a `k`-move packed transcript. -/
def fstIter : Nat → Word → Word
  | 0, u => u
  | k + 1, u => fstIter k (fstWord u)

/-- `fstIter k` is computable in `CorePolyTimeFn`. -/
theorem core_fstIter : ∀ k : Nat, CorePolyTimeFn (fstIter k)
  | 0 => core_id
  | k + 1 => (core_comp (core_fstIter k) core_fst).of_eq fun _ => rfl

/-- Stepping `fstIter` past one `pairWord` peels off the trailing message. -/
@[simp] theorem fstIter_succ_pairWord (k : Nat) (u w : Word) :
    fstIter (k + 1) (pairWord u w) = fstIter k u := by
  simp only [fstIter, fstWord_pairWord]

/-- Bounded counting loop in `CorePolyTimeFn`: computes `(List.range |bFn u|).countP (P u)` in unary. -/
theorem core_boundedCount_bm88 {bFn : Word → Word} {P : Word → Nat → Bool}
    (hb : CorePolyTimeFn bFn)
    (hP : CorePolyTimeFn (fun p => [P (fstWord p) (sndWord p).length])) :
    CorePolyTimeFn (fun u => List.replicate ((List.range (bFn u).length).countP (P u)) true) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord (fstWord acc)
    let idx := sndWord (fstWord acc)
    let cnt := sndWord acc
    if rem.isEmpty then acc
    else pairWord (pairWord rem.tail (true :: idx)) (if P u idx.length then true :: cnt else cnt)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of (core_fst_of hacc)
  have hidx := core_snd_of (core_fst_of hacc)
  have hcnt := core_snd_of hacc
  have hP' : CorePolyTimeFn (fun p =>
      [P (sndWord (sndWord p)) (sndWord (fstWord (fstWord (sndWord p)))).length]) :=
    (core_comp hP (core_pair hu hidx)).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
        (core_iteBool hP' (core_consBit_of hcnt true) hcnt))).of_eq fun p => by
      dsimp only [step]
  rcases hb with ⟨wb⟩
  have hloop := core_loopBits_bounded ⟨wb⟩
    (core_pair (core_pair ⟨wb⟩ (core_const [])) (core_const [])) hstep
    (fun u acc => ∃ rem idx cnt, acc = pairWord (pairWord rem idx) cnt ∧
      rem.length + idx.length = (bFn u).length ∧ cnt.length ≤ idx.length)
    (7 * wb.coeff + 6) wb.deg
    (fun u => ⟨bFn u, [], [], rfl, Nat.add_zero _, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, idx, cnt, heq, hsum, hcnt_le⟩ => by
      subst heq
      have hbl : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ wb.deg := wb.len_le u
      have h1pow : 1 ≤ (u.length + 1) ^ wb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length]
        rw [Nat.add_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil =>
            exact ⟨[], idx, cnt, by simp [step], hsum, hcnt_le⟩
        | cons _ remt =>
            refine ⟨remt, true :: idx, if P u idx.length then true :: cnt else cnt,
              by simp [step], by simp only [List.length_cons] at hsum ⊢; omega, ?_⟩
            cases P u idx.length <;> simp <;> omega)
  have hfold : ∀ (ks rem idx cnt u : Word), rem.length = ks.length →
      ks.foldl (fun a b => step b a u) (pairWord (pairWord rem idx) cnt) =
        pairWord (pairWord [] (List.replicate ks.length true ++ idx))
          (List.replicate ((List.range ks.length).countP fun j => P u (idx.length + j)) true ++ cnt) := by
    intro ks
    induction ks with
    | nil =>
        intro rem idx cnt u h
        have hr : rem = [] := List.eq_nil_of_length_eq_zero h
        subst hr; simp
    | cons _ kst ih =>
        intro rem idx cnt u h
        cases rem with
        | nil => simp at h
        | cons _ remt =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih remt (true :: idx) (if P u idx.length then true :: cnt else cnt) u
              (Nat.succ.inj h)]
            have hrep : ∀ (k : Nat) (ws : Word),
                List.replicate k true ++ (true :: ws) = List.replicate (k + 1) true ++ ws := by
              intro k ws
              induction k with
              | zero => simp
              | succ k ihk => simp only [List.replicate_succ, List.cons_append, ihk]
            congr 1
            · congr 1; rw [List.length_cons, hrep]
            · have hfun : (fun x => P u (idx.length + x)) ∘ Nat.succ =
                  fun k => P u (idx.length + 1 + k) := by
                funext k; simp only [Function.comp_def]; congr 1; omega
              cases h0 : P u idx.length
              · simp only [Bool.false_eq_true, ↓reduceIte]
                apply congrArg (fun n => List.replicate n true ++ cnt)
                simp only [List.length_cons, List.range_succ_eq_map, List.countP_cons,
                  List.countP_map, hfun, Nat.add_zero, h0, Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
                rw [hrep]
                apply congrArg (fun n => List.replicate n true ++ cnt)
                simp only [List.length_cons, List.range_succ_eq_map, List.countP_cons,
                  List.countP_map, hfun, Nat.add_zero, h0, ↓reduceIte]
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hfold (bFn u) (bFn u) [] [] u rfl, sndWord_pairWord, List.append_nil]
    simp

/-- The two players in an Arthur–Merlin game: Arthur (uniform public coins) and Merlin (optimal
prover messages). -/
inductive Player : Type where
  | arthur
  | merlin
  deriving DecidableEq, Repr

/-- Alternating turn flip swapping Arthur and Merlin. -/
def Player.flip : Player → Player
  | .arthur => .merlin
  | .merlin => .arthur

/-- Flipping twice returns the same player. -/
@[simp] theorem Player.flip_flip (p : Player) : p.flip.flip = p := by
  cases p <;> rfl

/-- Player moving at `0`-based round index `j` in a game starting with `start`. -/
def playerAt (start : Player) (j : Nat) : Player :=
  if j % 2 = 0 then start else start.flip

/-- Advancing the round index by `1` flips the starting player. -/
theorem playerAt_succ (start : Player) (j : Nat) :
    playerAt start (j + 1) = playerAt start.flip j := by
  simp only [playerAt]
  rcases Nat.mod_two_eq_zero_or_one j with h | h
  · have h1 : (j + 1) % 2 = 1 := by omega
    simp [h, h1]
  · have h1 : (j + 1) % 2 = 0 := by omega
    simp [h, h1]

/-! ## Section 2: Concrete Clocked `k`-Round Arthur–Merlin Game (`AMGame`) & Exact `gameVal` -/

/-- **Concrete Clocked Polynomial-Time `k`-Round Public-Coin Arthur–Merlin Game (`AMGame start k`):**
A 3-symbol clocked `BinaryMachine.Program` verifier deciding transcripts of `k` alternating moves
starting with `start`, where each Arthur move is a uniform public bitstring of length
`coinC * (|x| + 1) ^ coinD` and each Merlin move is a bitstring of length
`msgC * (|x| + 1) ^ msgD`. Transcripts are packed iteratively via `pairWord`. -/
structure AMGame (start : Player) (k : Nat) where
  -- Clocked 3-symbol Turing machine verifier program.
  prog : PNP.BinaryMachine.Program
  -- Leading coefficient of the verifier's polynomial transition clock.
  timeC : Nat
  -- Degree of the verifier's polynomial transition clock.
  timeD : Nat
  -- Verifier halts with a Boolean output within `timeC * (|z| + 1) ^ timeD` transitions.
  halting : ∀ z : Word, ∃ b : Bool,
    PNP.BinaryMachine.evaluate prog z (timeC * (z.length + 1) ^ timeD) = some b
  -- Leading coefficient of Arthur's per-round coin length.
  coinC : Nat
  -- Degree of Arthur's per-round coin length.
  coinD : Nat
  -- Leading coefficient of Merlin's per-round message length.
  msgC : Nat
  -- Degree of Merlin's per-round message length.
  msgD : Nat

/-- Arthur's per-round coin length on inputs of length `n`. -/
def AMGame.coinLen {start : Player} {k : Nat} (G : AMGame start k) (n : Nat) : Nat :=
  G.coinC * (n + 1) ^ G.coinD

/-- Merlin's per-round message length on inputs of length `n`. -/
def AMGame.msgLen {start : Player} {k : Nat} (G : AMGame start k) (n : Nat) : Nat :=
  G.msgC * (n + 1) ^ G.msgD

/-- Raw Boolean acceptance of the clocked `BinaryMachine` verifier of `G` on packed transcript `z`. -/
def AMGame.acceptsRaw {start : Player} {k : Nat} (G : AMGame start k) (z : Word) : Bool :=
  (PNP.BinaryMachine.evaluate G.prog z (G.timeC * (z.length + 1) ^ G.timeD) == some true)

/-- The raw verifier predicate of any `AMGame` is computable in `CorePolyTimeFn`. -/
theorem AMGame.core_acceptsRaw {start : Player} {k : Nat} (G : AMGame start k) :
    CorePolyTimeFn (fun z => [G.acceptsRaw z]) := by
  refine (inBM_P_iff_corePolyTimeFn_singleton _).mp
    ((inBM_P_iff_satInP _).mpr ⟨G.prog, G.timeC, G.timeD, fun z => ?_⟩)
  obtain ⟨b, hb⟩ := G.halting z
  simp only [AMGame.acceptsRaw, hb]
  cases b <;> rfl

/-- Compile any `CorePolyTimeFn` Boolean transcript verifier `R` into a genuine clocked
`BinaryMachine` `AMGame start k` with `acceptsRaw = R`. -/
theorem AMGame.ofCorePolyTime (start : Player) (k : Nat) (R : Word → Bool)
    (hR : CorePolyTimeFn (fun z => [R z])) (coinC coinD msgC msgD : Nat) :
    ∃ G : AMGame start k,
      G.coinC = coinC ∧ G.coinD = coinD ∧ G.msgC = msgC ∧ G.msgD = msgD ∧
      ∀ z : Word, G.acceptsRaw z = R z := by
  obtain ⟨prog, c, d, hprog⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  refine ⟨⟨prog, c, d, fun z => ⟨R z, hprog z⟩, coinC, coinD, msgC, msgD⟩,
    rfl, rfl, rfl, rfl, fun z => ?_⟩
  simp only [AMGame.acceptsRaw, hprog z]
  cases R z <;> rfl

/-- Exact inductive rational value of a `k`-move public-coin Arthur–Merlin game with verifier `V`,
Arthur coin length `m`, Merlin message length `wLen`, next player `p`, and accumulated transcript
`acc`. Arthur averages uniformly over `wordsOfLen m`; Merlin maximizes over `wordsOfLen wLen`. -/
def evalGameVal (V : Word → Bool) (m wLen : Nat) : Player → Nat → Word → ℚ
  | _, 0, acc => if V acc then 1 else 0
  | .arthur, k + 1, acc =>
      ((wordsOfLen m).map fun r =>
        evalGameVal V m wLen .merlin k (pairWord acc r)).sum / (2 : ℚ) ^ m
  | .merlin, k + 1, acc =>
      listMax ((wordsOfLen wLen).map fun y =>
        evalGameVal V m wLen .arthur k (pairWord acc y))

/-- Exact rational game value `G.gameVal x : ℚ` of an `AMGame start k` on input `x`. -/
def AMGame.gameVal {start : Player} {k : Nat} (G : AMGame start k) (x : Word) : ℚ :=
  evalGameVal G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length) start k x

/-- `evalGameVal` is always non-negative. -/
theorem evalGameVal_nonneg (V : Word → Bool) (m wLen : Nat) :
    ∀ (p : Player) (k : Nat) (acc : Word), 0 ≤ evalGameVal V m wLen p k acc
  | _, 0, acc => by
      dsimp only [evalGameVal]
      cases V acc <;> norm_num
  | .arthur, k + 1, acc => by
      dsimp only [evalGameVal]
      exact div_nonneg (list_sum_nonneg_rat fun q hq => by
        rcases List.mem_map.mp hq with ⟨r, _, rfl⟩
        exact evalGameVal_nonneg V m wLen .merlin k (pairWord acc r)) (by positivity)
  | .merlin, k + 1, _ => listMax_nonneg _

/-- `evalGameVal` is always at most `1`. -/
theorem evalGameVal_le_one (V : Word → Bool) (m wLen : Nat) :
    ∀ (p : Player) (k : Nat) (acc : Word), evalGameVal V m wLen p k acc ≤ 1
  | _, 0, acc => by
      dsimp only [evalGameVal]
      cases V acc <;> norm_num
  | .arthur, k + 1, acc => by
      dsimp only [evalGameVal]
      have hpos : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
      rw [div_le_iff₀ hpos, one_mul]
      calc ((wordsOfLen m).map fun r =>
              evalGameVal V m wLen .merlin k (pairWord acc r)).sum
          ≤ ((wordsOfLen m).map fun _ => (1 : ℚ)).sum :=
            list_sum_map_le_rat _ _ _ fun r _ => evalGameVal_le_one V m wLen .merlin k _
        _ = (2 : ℚ) ^ m := by
            rw [list_sum_map_const_rat, wordsOfLen_length]; norm_num
  | .merlin, k + 1, acc =>
      listMax_le (by norm_num) fun q hq => by
        rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
        exact evalGameVal_le_one V m wLen .arthur k (pairWord acc y)

/-- Game value congruence under pointwise equal verifiers. -/
theorem evalGameVal_congr {V₁ V₂ : Word → Bool} (m wLen : Nat) :
    ∀ (p : Player) (k : Nat) (acc : Word),
      (∀ z, V₁ z = V₂ z) → evalGameVal V₁ m wLen p k acc = evalGameVal V₂ m wLen p k acc
  | _, 0, acc, hV => by simp [evalGameVal, hV acc]
  | .arthur, k + 1, acc, hV => by
      dsimp only [evalGameVal]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun r _ =>
        evalGameVal_congr m wLen .merlin k (pairWord acc r) hV)
  | .merlin, k + 1, acc, hV =>
      listMax_map_congr _ _ _ fun y _ => evalGameVal_congr m wLen .arthur k (pairWord acc y) hV

/-- `G.gameVal x` lies in `[0, 1]`. -/
theorem AMGame.gameVal_nonneg {start : Player} {k : Nat} (G : AMGame start k) (x : Word) :
    0 ≤ G.gameVal x :=
  evalGameVal_nonneg _ _ _ _ _ _

/-- `G.gameVal x` is at most `1`. -/
theorem AMGame.gameVal_le_one {start : Player} {k : Nat} (G : AMGame start k) (x : Word) :
    G.gameVal x ≤ 1 :=
  evalGameVal_le_one _ _ _ _ _ _

/-- Exact formula for `evalGameVal` on a `1`-move Merlin game (`NP`): `1` if some witness accepts,
`0` otherwise. -/
theorem evalGameVal_merlin_one (V : Word → Bool) (m wLen : Nat) (acc : Word) :
    evalGameVal V m wLen .merlin 1 acc =
      if ∃ y ∈ wordsOfLen wLen, V (pairWord acc y) = true then 1 else 0 := by
  dsimp only [evalGameVal]
  by_cases hex : ∃ y ∈ wordsOfLen wLen, V (pairWord acc y) = true
  · simp only [hex, ↓reduceIte]
    refine le_antisymm (listMax_le (by norm_num) fun q hq => by
      rcases List.mem_map.mp hq with ⟨y, _, rfl⟩; cases V (pairWord acc y) <;> norm_num) ?_
    rcases hex with ⟨y, hy, hVy⟩
    have hmem : (1 : ℚ) ∈ (wordsOfLen wLen).map fun w => if V (pairWord acc w) then (1 : ℚ) else 0 :=
      List.mem_map.mpr ⟨y, hy, by simp [hVy]⟩
    exact le_listMax hmem
  · simp only [hex, ↓reduceIte]
    refine le_antisymm (listMax_le (le_refl 0) fun q hq => ?_) (listMax_nonneg _)
    rcases List.mem_map.mp hq with ⟨y, hy, rfl⟩
    have hVf : V (pairWord acc y) = false :=
      Bool.eq_false_iff.mpr fun ht => hex ⟨y, hy, ht⟩
    simp [hVf]

/-- Exact formula for `evalGameVal` on a `2`-move Arthur–Merlin game (`AM[2]`): fraction of Arthur
coins for which some Merlin reply is accepted. -/
theorem evalGameVal_arthur_two (V : Word → Bool) (m wLen : Nat) (x : Word) :
    evalGameVal V m wLen .arthur 2 x =
      ((wordsOfLen m).map fun r =>
        if ∃ y ∈ wordsOfLen wLen, V (pairWord (pairWord x r) y) = true then (1 : ℚ) else 0).sum /
        (2 : ℚ) ^ m := by
  dsimp only [evalGameVal]
  congr 1
  exact congrArg List.sum (List.map_congr_left fun r _ => evalGameVal_merlin_one V m wLen _)

/-- Exact filter-cardinality formula for a `1`-move Arthur game (`BPP`). -/
theorem evalGameVal_arthur_one_eq_filter (V : Word → Bool) (m wLen : Nat) (x : Word) :
    evalGameVal V m wLen .arthur 1 x =
      (((wordsOfLen m).filter fun r => V (pairWord x r)).length : ℚ) / (2 : ℚ) ^ m := by
  dsimp only [evalGameVal]
  congr 1
  have hlen : ∀ (xs : List Word) (P : Word → Bool),
      (xs.map fun r => if P r then (1 : ℚ) else 0).sum = ((xs.filter P).length : ℚ) := by
    intro xs P
    induction xs with
    | nil => simp
    | cons a as ih =>
        cases h : P a <;> simp [h, ih, add_comm]
  exact hlen (wordsOfLen m) (fun r => V (pairWord x r))

/-! ## Section 3: Complexity Classes (`InAMk`, `InMAk`, `InAM`, `InMA`, `InBPP`, `InNP`) & Base Inclusions -/

/-- `G` decides language `L` with two-sided bounded error `(2/3, 1/3)`. -/
def AMGame.Decides {start : Player} {k : Nat} (G : AMGame start k) (L : Word → Bool) : Prop :=
  ∀ x : Word,
    (L x = true → (2 : ℚ) / 3 ≤ G.gameVal x) ∧
    (L x = false → G.gameVal x ≤ (1 : ℚ) / 3)

/-- `G` decides language `L` with perfect completeness (`= 1`) and soundness `≤ 1/3`. -/
def AMGame.DecidesPerfect {start : Player} {k : Nat} (G : AMGame start k)
    (L : Word → Bool) : Prop :=
  ∀ x : Word,
    (L x = true → G.gameVal x = 1) ∧
    (L x = false → G.gameVal x ≤ (1 : ℚ) / 3)

/-- Languages decidable by a clocked `k`-move Arthur-first game (`AM[k]`). -/
def InAMk (k : Nat) (L : Word → Bool) : Prop :=
  ∃ G : AMGame .arthur k, G.Decides L

/-- Languages decidable by a clocked `k`-move Merlin-first game (`MA[k]`). -/
def InMAk (k : Nat) (L : Word → Bool) : Prop :=
  ∃ G : AMGame .merlin k, G.Decides L

/-- Classical `AM := AM[2]` (Arthur sends public coins, Merlin replies). -/
abbrev InAM (L : Word → Bool) : Prop := InAMk 2 L

/-- Classical `MA := MA[2]` (Merlin sends proof, Arthur flips public coins). -/
abbrev InMA (L : Word → Bool) : Prop := InMAk 2 L

/-- Classical `BPP := AM[1]` (single Arthur coin flip, zero Merlin moves). -/
abbrev InBPP (L : Word → Bool) : Prop := InAMk 1 L

/-- Classical `NP := MA[1]` (single Merlin proof, zero Arthur coins). -/
abbrev InNP (L : Word → Bool) : Prop := InMAk 1 L

/-- Perfect-completeness Arthur–Merlin class `AM₁` (`completeness = 1`, `soundness ≤ 1/3`). -/
def InAM1 (L : Word → Bool) : Prop :=
  ∃ G : AMGame .arthur 2, G.DecidesPerfect L

/-- Exact characterization `AM[0] = P` (`InBM_P`). -/
theorem bm88_inAMk0_iff_inBM_P (L : Word → Bool) : InAMk 0 L ↔ InBM_P L := by
  constructor
  · rintro ⟨G, hG⟩
    refine (inBM_P_iff_corePolyTimeFn L).mpr (G.core_acceptsRaw.of_eq fun x => ?_)
    congr 1
    have hx := hG x
    dsimp only [AMGame.gameVal, evalGameVal] at hx
    cases hL : L x <;> cases hA : G.acceptsRaw x
    · rfl
    · have hle := hx.2 hL; simp [hA] at hle; norm_num at hle
    · have hge := hx.1 hL; simp [hA] at hge; norm_num at hge
    · rfl
  · intro hP
    obtain ⟨G, _, _, _, _, hAcc⟩ :=
      AMGame.ofCorePolyTime .arthur 0 L ((inBM_P_iff_corePolyTimeFn L).mp hP) 0 0 0 0
    refine ⟨G, fun x => ?_⟩
    dsimp only [AMGame.gameVal, evalGameVal]
    rw [hAcc x]
    exact ⟨fun h => by simp [h]; norm_num, fun h => by simp [h]⟩

/-- Exact characterization `MA[0] = P` (`InBM_P`). -/
theorem bm88_inMAk0_iff_inBM_P (L : Word → Bool) : InMAk 0 L ↔ InBM_P L := by
  constructor
  · rintro ⟨G, hG⟩
    refine (inBM_P_iff_corePolyTimeFn L).mpr (G.core_acceptsRaw.of_eq fun x => ?_)
    congr 1
    have hx := hG x
    dsimp only [AMGame.gameVal, evalGameVal] at hx
    cases hL : L x <;> cases hA : G.acceptsRaw x
    · rfl
    · have hle := hx.2 hL; simp [hA] at hle; norm_num at hle
    · have hge := hx.1 hL; simp [hA] at hge; norm_num at hge
    · rfl
  · intro hP
    obtain ⟨G, _, _, _, _, hAcc⟩ :=
      AMGame.ofCorePolyTime .merlin 0 L ((inBM_P_iff_corePolyTimeFn L).mp hP) 0 0 0 0
    refine ⟨G, fun x => ?_⟩
    dsimp only [AMGame.gameVal, evalGameVal]
    rw [hAcc x]
    exact ⟨fun h => by simp [h]; norm_num, fun h => by simp [h]⟩

/-- Truncating every move in a `k`-move transcript to `(m, wLen)` prefixes. -/
def truncTranscript (m wLen : Nat) (start : Player) : Nat → Word → Word
  | 0, u => u
  | k + 1, u =>
      let stride := match playerAt start k with | .arthur => m | .merlin => wLen
      pairWord (truncTranscript m wLen start k (fstWord u)) ((sndWord u).take stride)

/-- Stepping `truncTranscript` past one `pairWord` truncates the trailing message. -/
@[simp] theorem truncTranscript_succ_pairWord (m wLen : Nat) (start : Player) (k : Nat)
    (u w : Word) :
    truncTranscript m wLen start (k + 1) (pairWord u w) =
      pairWord (truncTranscript m wLen start k u)
        (w.take (match playerAt start k with | .arthur => m | .merlin => wLen)) := by
  simp only [truncTranscript, fstWord_pairWord, sndWord_pairWord]

/-- `truncTranscript` with polynomial target lengths is computable in `CorePolyTimeFn`. -/
theorem core_truncTranscript (coinC coinD msgC msgD : Nat) (start : Player) :
    ∀ k : Nat, CorePolyTimeFn (fun u =>
      truncTranscript (coinC * ((fstIter k u).length + 1) ^ coinD)
        (msgC * ((fstIter k u).length + 1) ^ msgD) start k u)
  | 0 => core_id
  | k + 1 => by
      have hx : CorePolyTimeFn (fstIter (k + 1)) := core_fstIter (k + 1)
      have hprev : CorePolyTimeFn (fun u =>
          truncTranscript (coinC * ((fstIter (k + 1) u).length + 1) ^ coinD)
            (msgC * ((fstIter (k + 1) u).length + 1) ^ msgD) start k (fstWord u)) :=
        (core_comp (core_truncTranscript coinC coinD msgC msgD start k) core_fst).of_eq fun u => rfl
      have hstride : CorePolyTimeFn (fun u =>
          List.replicate (match playerAt start k with
            | .arthur => coinC * ((fstIter (k + 1) u).length + 1) ^ coinD
            | .merlin => msgC * ((fstIter (k + 1) u).length + 1) ^ msgD) true) := by
        cases playerAt start k
        · exact core_polyUnary coinC coinD hx
        · exact core_polyUnary msgC msgD hx
      exact (core_pair hprev (core_take core_snd hstride)).of_eq fun u => by
        simp only [truncTranscript, List.length_replicate]

/-- Averaging a function depending only on the length-`m` prefix over `wordsOfLen m'` (`m ≤ m'`)
equals averaging over `wordsOfLen m`. -/
theorem avg_wordsOfLen_take {m m' : Nat} (hm : m ≤ m') (f : Word → ℚ) :
    ((wordsOfLen m').map fun r => f (r.take m)).sum / (2 : ℚ) ^ m' =
      ((wordsOfLen m).map f).sum / (2 : ℚ) ^ m := by
  have hadd : m' = m + (m' - m) := (Nat.add_sub_cancel' hm).symm
  rw [hadd, wordsOfLen_add_eq_flatMap m (m' - m), list_sum_flatMap_rat]
  have hmap :
      ((wordsOfLen m).map fun u =>
        (((wordsOfLen (m' - m)).map (u ++ ·)).map fun r => f (r.take m)).sum) =
      ((wordsOfLen m).map fun u => f u * (2 : ℚ) ^ (m' - m)) := by
    refine List.map_congr_left fun u hu => ?_
    have huM : u.length = m := (mem_wordsOfLen_iff m u).mp hu
    rw [List.map_map]
    have hpt :
        ((wordsOfLen (m' - m)).map ((fun r => f (r.take m)) ∘ (u ++ ·))) =
        ((wordsOfLen (m' - m)).map fun _ => f u) :=
      List.map_congr_left fun v _ => by simp only [Function.comp_def, List.take_left' huM]
    rw [hpt, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  rw [hmap, list_sum_map_mul_right_rat, pow_add]
  have hpos : (2 : ℚ) ^ (m' - m) ≠ 0 := by positivity
  field_simp [hpos]

/-- Taking `listMax` of a function depending only on the length-`wLen` prefix over
`wordsOfLen wLen'` (`wLen ≤ wLen'`) equals `listMax` over `wordsOfLen wLen`. -/
theorem listMax_wordsOfLen_take {wLen wLen' : Nat} (hw : wLen ≤ wLen') (f : Word → ℚ) :
    listMax ((wordsOfLen wLen').map fun y => f (y.take wLen)) =
      listMax ((wordsOfLen wLen).map f) := by
  refine le_antisymm ?_ ?_
  · refine listMax_le (listMax_nonneg _) fun q hq => ?_
    rcases List.mem_map.mp hq with ⟨y, hy, rfl⟩
    have hyl : y.length = wLen' := (mem_wordsOfLen_iff wLen' y).mp hy
    have htk : y.take wLen ∈ wordsOfLen wLen := by
      rw [mem_wordsOfLen_iff, List.length_take, hyl, Nat.min_eq_left hw]
    exact le_listMax (List.mem_map.mpr ⟨y.take wLen, htk, rfl⟩)
  · refine listMax_le (listMax_nonneg _) fun q hq => ?_
    rcases List.mem_map.mp hq with ⟨y, hy, rfl⟩
    have hyl : y.length = wLen := (mem_wordsOfLen_iff wLen y).mp hy
    let y' := y ++ List.replicate (wLen' - wLen) false
    have hy' : y' ∈ wordsOfLen wLen' := by
      rw [mem_wordsOfLen_iff]; simp only [y', List.length_append, hyl, List.length_replicate]; omega
    have htk : y'.take wLen = y := List.take_left' hyl
    exact le_listMax (List.mem_map.mpr ⟨y', hy', by rw [htk]⟩)

private theorem evalGameVal_truncTranscript (V : Word → Bool) (m wLen m' wLen' : Nat)
    (hm : m ≤ m') (hw : wLen ≤ wLen') (start : Player) :
    ∀ (rem hist : Nat) (acc : Word),
      evalGameVal (fun u => V (truncTranscript m wLen start (hist + rem) u))
        m' wLen' (playerAt start hist) rem acc =
      evalGameVal V m wLen (playerAt start hist) rem (truncTranscript m wLen start hist acc)
  | 0, hist, acc => by simp [evalGameVal]
  | rem + 1, hist, acc => by
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      have hstep : playerAt start (hist + 1) = (playerAt start hist).flip := by
        simp only [playerAt]
        rcases Nat.mod_two_eq_zero_or_one hist with h | h
        · have h' : (hist + 1) % 2 = 1 := by omega
          simp [h, h']
        · have h' : (hist + 1) % 2 = 0 := by omega
          simp [h, h']
      cases hp : playerAt start hist with
      | arthur =>
          have hfl : playerAt start (hist + 1) = .merlin := by rw [hstep, hp]; rfl
          dsimp only [evalGameVal]
          have hmap :
              ((wordsOfLen m').map fun r =>
                evalGameVal (fun u => V (truncTranscript m wLen start (hist + (rem + 1)) u))
                  m' wLen' .merlin rem (pairWord acc r)) =
              ((wordsOfLen m').map fun r =>
                evalGameVal V m wLen .merlin rem
                  (pairWord (truncTranscript m wLen start hist acc) (r.take m))) := by
            refine List.map_congr_left fun r _ => ?_
            rw [h1, ← hfl, evalGameVal_truncTranscript V m wLen m' wLen' hm hw start rem (hist + 1)
              (pairWord acc r), truncTranscript_succ_pairWord, hp]
          rw [hmap]
          exact avg_wordsOfLen_take hm (fun r =>
            evalGameVal V m wLen .merlin rem (pairWord (truncTranscript m wLen start hist acc) r))
      | merlin =>
          have hfl : playerAt start (hist + 1) = .arthur := by rw [hstep, hp]; rfl
          dsimp only [evalGameVal]
          have hmap :
              ((wordsOfLen wLen').map fun y =>
                evalGameVal (fun u => V (truncTranscript m wLen start (hist + (rem + 1)) u))
                  m' wLen' .arthur rem (pairWord acc y)) =
              ((wordsOfLen wLen').map fun y =>
                evalGameVal V m wLen .arthur rem
                  (pairWord (truncTranscript m wLen start hist acc) (y.take wLen))) := by
            refine List.map_congr_left fun y _ => ?_
            rw [h1, ← hfl, evalGameVal_truncTranscript V m wLen m' wLen' hm hw start rem (hist + 1)
              (pairWord acc y), truncTranscript_succ_pairWord, hp]
          rw [hmap]
          exact listMax_wordsOfLen_take hw (fun y =>
            evalGameVal V m wLen .arthur rem (pairWord (truncTranscript m wLen start hist acc) y))

/-- Padding Arthur's coin length and Merlin's message length to any larger polynomial bounds
preserves `gameVal` identically. -/
theorem AMGame.padLengths {start : Player} {k : Nat} (G : AMGame start k)
    (coinC' coinD' msgC' msgD' : Nat)
    (hc : ∀ n, G.coinLen n ≤ coinC' * (n + 1) ^ coinD')
    (hm : ∀ n, G.msgLen n ≤ msgC' * (n + 1) ^ msgD') :
    ∃ G' : AMGame start k,
      G'.coinC = coinC' ∧ G'.coinD = coinD' ∧ G'.msgC = msgC' ∧ G'.msgD = msgD' ∧
      ∀ x : Word, G'.gameVal x = G.gameVal x := by
  let R : Word → Bool := fun u =>
    G.acceptsRaw (truncTranscript (G.coinLen (fstIter k u).length)
      (G.msgLen (fstIter k u).length) start k u)
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    core_comp G.core_acceptsRaw (core_truncTranscript G.coinC G.coinD G.msgC G.msgD start k)
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime start k R hR coinC' coinD' msgC' msgD'
  refine ⟨G', hcc, hcd, hmc, hmd, fun x => ?_⟩
  have hcl : G'.coinLen x.length = coinC' * (x.length + 1) ^ coinD' := by
    simp [AMGame.coinLen, hcc, hcd]
  have hml : G'.msgLen x.length = msgC' * (x.length + 1) ^ msgD' := by
    simp [AMGame.msgLen, hmc, hmd]
  have hfstGen : ∀ (rem hist : Nat) (hk : hist + rem = k) (p : Player) (acc : Word),
      fstIter hist acc = x →
      evalGameVal R (G'.coinLen x.length) (G'.msgLen x.length) p rem acc =
      evalGameVal (fun u => G.acceptsRaw (truncTranscript (G.coinLen x.length)
        (G.msgLen x.length) start k u))
        (G'.coinLen x.length) (G'.msgLen x.length) p rem acc := by
    intro rem
    induction rem with
    | zero =>
        intro hist hk p acc hacc
        have hhk : hist = k := by omega
        subst hhk
        simp only [evalGameVal, R, hacc]
    | succ rem ih =>
        intro hist hk p acc hacc
        cases p <;> dsimp only [evalGameVal]
        · congr 1
          exact congrArg List.sum (List.map_congr_left fun r _ =>
            ih (hist + 1) (by omega) .merlin (pairWord acc r) (by simpa using hacc))
        · exact listMax_map_congr _ _ _ fun y _ =>
            ih (hist + 1) (by omega) .arthur (pairWord acc y) (by simpa using hacc)
  dsimp only [AMGame.gameVal]
  rw [evalGameVal_congr _ _ _ _ _ hAcc, hfstGen k 0 (Nat.zero_add k) start x rfl]
  have htr := evalGameVal_truncTranscript G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length)
    (G'.coinLen x.length) (G'.msgLen x.length) (by rw [hcl]; exact hc x.length)
    (by rw [hml]; exact hm x.length) start k 0 x
  simpa [playerAt, truncTranscript] using htr

/-- Ignoring an extra trailing move leaves `evalGameVal` completely unchanged. -/
theorem evalGameVal_dummy_trailing (V : Word → Bool) (m wLen : Nat) :
    ∀ (p : Player) (k : Nat) (acc : Word),
      evalGameVal (fun u => V (fstWord u)) m wLen p (k + 1) acc =
        evalGameVal V m wLen p k acc
  | .arthur, 0, acc => by
      simp only [evalGameVal, fstWord_pairWord, list_sum_map_const_rat, wordsOfLen_length,
        Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp [hpos]
  | .merlin, 0, acc => by
      simp only [evalGameVal, fstWord_pairWord]
      refine listMax_map_const (wordsOfLen_ne_nil wLen) ?_
      cases V acc <;> norm_num
  | .arthur, k + 1, acc => by
      dsimp only [evalGameVal]
      congr 1
      exact congrArg List.sum (List.map_congr_left fun r _ =>
        evalGameVal_dummy_trailing V m wLen .merlin k (pairWord acc r))
  | .merlin, k + 1, acc =>
      listMax_map_congr _ _ _ fun y _ =>
        evalGameVal_dummy_trailing V m wLen .arthur k (pairWord acc y)

/-- Inserting a dummy trailing move embeds any `k`-move game into a `(k + 1)`-move game with the
same starting player and identical `gameVal`. -/
theorem AMGame.addDummyTrailing {start : Player} {k : Nat} (G : AMGame start k) :
    ∃ G' : AMGame start (k + 1), ∀ x : Word, G'.gameVal x = G.gameVal x := by
  let R : Word → Bool := fun u => G.acceptsRaw (fstWord u)
  have hR : CorePolyTimeFn (fun u => [R u]) := core_comp G.core_acceptsRaw core_fst
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime start (k + 1) R hR G.coinC G.coinD G.msgC G.msgD
  refine ⟨G', fun x => ?_⟩
  have hcl : G'.coinLen x.length = G.coinLen x.length := by simp [AMGame.coinLen, hcc, hcd]
  have hml : G'.msgLen x.length = G.msgLen x.length := by simp [AMGame.msgLen, hmc, hmd]
  dsimp only [AMGame.gameVal]
  rw [hcl, hml, evalGameVal_congr _ _ _ _ _ hAcc]
  exact evalGameVal_dummy_trailing G.acceptsRaw _ _ start k x

/-- Drop the innermost (leading) move from a `(k + 1)`-move transcript, shifting outer moves down
by one level. -/
def dropFirstMove : Nat → Word → Word
  | 0, u => fstWord u
  | k + 1, u => pairWord (dropFirstMove k (fstWord u)) (sndWord u)

/-- `dropFirstMove k` is computable in `CorePolyTimeFn`. -/
theorem core_dropFirstMove : ∀ k : Nat, CorePolyTimeFn (dropFirstMove k)
  | 0 => core_fst
  | k + 1 => core_pair (core_comp (core_dropFirstMove k) core_fst) core_snd

/-- Stepping `dropFirstMove` past an outer move `w` commutes with `pairWord`. -/
@[simp] theorem dropFirstMove_succ_pairWord (k : Nat) (u w : Word) :
    dropFirstMove (k + 1) (pairWord u w) = pairWord (dropFirstMove k u) w := by
  simp only [dropFirstMove, fstWord_pairWord, sndWord_pairWord]

private theorem evalGameVal_dropFirstMove (V : Word → Bool) (m wLen : Nat) :
    ∀ (rem hist : Nat) (p : Player) (acc : Word),
      evalGameVal (fun u => V (dropFirstMove (hist + rem) u)) m wLen p rem acc =
        evalGameVal V m wLen p rem (dropFirstMove hist acc)
  | 0, hist, _, acc => by simp [evalGameVal]
  | rem + 1, hist, .arthur, acc => by
      dsimp only [evalGameVal]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      rw [h1, evalGameVal_dropFirstMove V m wLen rem (hist + 1) .merlin (pairWord acc r),
        dropFirstMove_succ_pairWord]
  | rem + 1, hist, .merlin, acc => by
      dsimp only [evalGameVal]
      refine listMax_map_congr _ _ _ fun y _ => ?_
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      rw [h1, evalGameVal_dropFirstMove V m wLen rem (hist + 1) .arthur (pairWord acc y),
        dropFirstMove_succ_pairWord]

/-- Prepending a dummy leading move embeds any `(start, k)` game into a `(start.flip, k + 1)` game
with identical `gameVal`. -/
theorem AMGame.addDummyLeading {start : Player} {k : Nat} (G : AMGame start k) :
    ∃ G' : AMGame start.flip (k + 1), ∀ x : Word, G'.gameVal x = G.gameVal x := by
  let R : Word → Bool := fun u => G.acceptsRaw (dropFirstMove k u)
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    core_comp G.core_acceptsRaw (core_dropFirstMove k)
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime start.flip (k + 1) R hR G.coinC G.coinD G.msgC G.msgD
  refine ⟨G', fun x => ?_⟩
  have hcl : G'.coinLen x.length = G.coinLen x.length := by simp [AMGame.coinLen, hcc, hcd]
  have hml : G'.msgLen x.length = G.msgLen x.length := by simp [AMGame.msgLen, hmc, hmd]
  dsimp only [AMGame.gameVal]
  rw [hcl, hml, evalGameVal_congr _ _ _ _ _ hAcc]
  have hstep : ∀ w : Word,
      evalGameVal R (G.coinLen x.length) (G.msgLen x.length) start k (pairWord x w) =
        evalGameVal G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length) start k x := fun w => by
    have h0 := evalGameVal_dropFirstMove G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length)
      k 0 start (pairWord x w)
    simpa [R, dropFirstMove, fstWord_pairWord] using h0
  cases start with
  | arthur =>
      dsimp only [Player.flip, evalGameVal]
      rw [listMax_map_congr _ _ _ fun y _ => hstep y]
      exact listMax_map_const (wordsOfLen_ne_nil _) (evalGameVal_nonneg _ _ _ _ _ _)
  | merlin =>
      dsimp only [Player.flip, evalGameVal]
      have hmap : ((wordsOfLen (G.coinLen x.length)).map fun r =>
          evalGameVal R (G.coinLen x.length) (G.msgLen x.length) .merlin k (pairWord x r)) =
          ((wordsOfLen (G.coinLen x.length)).map fun _ =>
            evalGameVal G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length) .merlin k x) :=
        List.map_congr_left fun r _ => hstep r
      rw [hmap, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (2 : ℚ) ^ G.coinLen x.length ≠ 0 := by positivity
      field_simp [hpos]

/-- Monotonicity `AM[k] ⊆ AM[k + 1]`. -/
theorem bm88_amk_subset_amk_succ (k : Nat) {L : Word → Bool} (h : InAMk k L) :
    InAMk (k + 1) L := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hval⟩ := G.addDummyTrailing
  exact ⟨G', fun x => by rw [hval x]; exact hG x⟩

/-- Monotonicity `MA[k] ⊆ MA[k + 1]`. -/
theorem bm88_mak_subset_mak_succ (k : Nat) {L : Word → Bool} (h : InMAk k L) :
    InMAk (k + 1) L := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hval⟩ := G.addDummyTrailing
  exact ⟨G', fun x => by rw [hval x]; exact hG x⟩

/-- Alternating inclusion `AM[k] ⊆ MA[k + 1]`. -/
theorem bm88_amk_subset_mak_succ (k : Nat) {L : Word → Bool} (h : InAMk k L) :
    InMAk (k + 1) L := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hval⟩ := G.addDummyLeading
  exact ⟨G', fun x => by
    have hv : AMGame.gameVal (start := .merlin) G' x = G.gameVal x := hval x
    rw [hv]; exact hG x⟩

/-- Alternating inclusion `MA[k] ⊆ AM[k + 1]`. -/
theorem bm88_mak_subset_amk_succ (k : Nat) {L : Word → Bool} (h : InMAk k L) :
    InAMk (k + 1) L := by
  obtain ⟨G, hG⟩ := h
  obtain ⟨G', hval⟩ := G.addDummyLeading
  exact ⟨G', fun x => by
    have hv : AMGame.gameVal (start := .arthur) G' x = G.gameVal x := hval x
    rw [hv]; exact hG x⟩

/-- General monotonicity `k ≤ k' → AM[k] ⊆ AM[k']`. -/
theorem bm88_amk_mono {k k' : Nat} (hle : k ≤ k') {L : Word → Bool} (h : InAMk k L) :
    InAMk k' L := by
  induction k', hle using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact bm88_amk_subset_amk_succ m ih

/-- General monotonicity `k ≤ k' → MA[k] ⊆ MA[k']`. -/
theorem bm88_mak_mono {k k' : Nat} (hle : k ≤ k') {L : Word → Bool} (h : InMAk k L) :
    InMAk k' L := by
  induction k', hle using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact bm88_mak_subset_mak_succ m ih

/-- Base inclusion `P ⊆ BPP` (`AM[0] ⊆ AM[1]`). -/
theorem bm88_p_subset_bpp {L : Word → Bool} (h : InBM_P L) : InBPP L :=
  bm88_amk_subset_amk_succ 0 ((bm88_inAMk0_iff_inBM_P L).mpr h)

/-- Base inclusion `P ⊆ NP` (`MA[0] ⊆ MA[1]`). -/
theorem bm88_p_subset_np {L : Word → Bool} (h : InBM_P L) : InNP L :=
  bm88_mak_subset_mak_succ 0 ((bm88_inMAk0_iff_inBM_P L).mpr h)

/-- Base inclusion `BPP ⊆ MA` (`AM[1] ⊆ MA[2]`). -/
theorem bm88_bpp_subset_ma {L : Word → Bool} (h : InBPP L) : InMA L :=
  bm88_amk_subset_mak_succ 1 h

/-- Base inclusion `NP ⊆ MA` (`MA[1] ⊆ MA[2]`). -/
theorem bm88_np_subset_ma {L : Word → Bool} (h : InNP L) : InMA L :=
  bm88_mak_subset_mak_succ 1 h

/-- Base inclusion `MA ⊆ AM[3]` (`MA[2] ⊆ AM[3]`). -/
theorem bm88_ma_subset_am3 {L : Word → Bool} (h : InMA L) : InAMk 3 L :=
  bm88_mak_subset_amk_succ 2 h

/-- Alternating hierarchy sandwich `AM[k] ⊆ MA[k + 1] ⊆ AM[k + 2]`. -/
theorem bm88_amk_sandwich (k : Nat) (L : Word → Bool) :
    (InAMk k L → InMAk (k + 1) L) ∧ (InMAk (k + 1) L → InAMk (k + 2) L) :=
  ⟨bm88_amk_subset_mak_succ k, bm88_mak_subset_amk_succ (k + 1)⟩

/-! ## Section 4: Pure-`ℚ` Inductive Parallel MGF, Chernoff Soundness & Majority Amplification -/

/-- Exact rational value of `t` parallel copies of a `k`-move game under an arbitrary joint leaf
payoff `payoff : (Fin t → Word) → ℚ`, allowing fully adaptive coordinated Merlin strategies across
all `t` coordinates simultaneously. -/
def evalParPayoff (m wLen : Nat) {t : Nat} (payoff : (Fin t → Word) → ℚ) :
    Player → Nat → (Fin t → Word) → ℚ
  | _, 0, accs => payoff accs
  | .arthur, k + 1, accs =>
      ((wordsOfLen (t * m)).map fun R =>
        evalParPayoff m wLen payoff .merlin k
          (fun i => pairWord (accs i) (sliceWord R i.1 m))).sum / (2 : ℚ) ^ (t * m)
  | .merlin, k + 1, accs =>
      listMax ((wordsOfLen (t * wLen)).map fun Y =>
        evalParPayoff m wLen payoff .arthur k
          (fun i => pairWord (accs i) (sliceWord Y i.1 wLen)))

/-- Non-negativity of `evalParPayoff` for non-negative leaf payoffs. -/
theorem evalParPayoff_nonneg (m wLen : Nat) {t : Nat} {payoff : (Fin t → Word) → ℚ}
    (hnn : ∀ accs, 0 ≤ payoff accs) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      0 ≤ evalParPayoff m wLen payoff p k accs
  | _, 0, accs => hnn accs
  | .arthur, k + 1, accs => by
      dsimp only [evalParPayoff]
      exact div_nonneg (list_sum_nonneg_rat fun q hq => by
        rcases List.mem_map.mp hq with ⟨R, _, rfl⟩
        exact evalParPayoff_nonneg m wLen hnn .merlin k _) (by positivity)
  | .merlin, k + 1, _ => listMax_nonneg _

/-- Monotonicity of `evalParPayoff` in the leaf payoff. -/
theorem evalParPayoff_mono (m wLen : Nat) {t : Nat} {f g : (Fin t → Word) → ℚ}
    (hfg : ∀ accs, f accs ≤ g accs) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParPayoff m wLen f p k accs ≤ evalParPayoff m wLen g p k accs
  | _, 0, accs => hfg accs
  | .arthur, k + 1, accs => by
      dsimp only [evalParPayoff]
      exact div_le_div_of_nonneg_right
        (list_sum_map_le_rat _ _ _ fun R _ => evalParPayoff_mono m wLen hfg .merlin k _)
        (by positivity)
  | .merlin, k + 1, accs =>
      listMax_map_mono _ _ _ fun Y _ => evalParPayoff_mono m wLen hfg .arthur k _

/-- Left scalar multiplication by `s ≥ 0` pulls out of `evalParPayoff`. -/
theorem evalParPayoff_mul_left (m wLen : Nat) {t : Nat} {f : (Fin t → Word) → ℚ}
    (hnn : ∀ accs, 0 ≤ f accs) {s : ℚ} (hs : 0 ≤ s) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParPayoff m wLen (fun a => s * f a) p k accs =
        s * evalParPayoff m wLen f p k accs
  | _, 0, _ => rfl
  | .arthur, k + 1, accs => by
      dsimp only [evalParPayoff]
      have hmap :
          ((wordsOfLen (t * m)).map fun R =>
            evalParPayoff m wLen (fun a => s * f a) .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) =
          ((wordsOfLen (t * m)).map fun R =>
            s * evalParPayoff m wLen f .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) :=
        List.map_congr_left fun R _ => evalParPayoff_mul_left m wLen hnn hs .merlin k _
      rw [hmap, list_sum_map_mul_left_rat, mul_div_assoc]
  | .merlin, k + 1, accs => by
      dsimp only [evalParPayoff]
      rw [listMax_map_congr _ _ _ fun Y _ => evalParPayoff_mul_left m wLen hnn hs .arthur k _]
      exact listMax_map_mul_left _ _ hs fun Y _ => evalParPayoff_nonneg m wLen hnn .arthur k _

/-- **Inductive Affine Product Domination for Adaptive Merlin (`evalParPayoff_affine_prod_le`):**
For any `0 ≤ α`, `0 ≤ β`, any number of rounds `k`, either starting player `p`, and any `t`
parallel instances, the optimal coordinated adaptive Merlin value of the product leaf payoff
`∏ i, (if V (accs i) then α + β else α)` is bounded above by the independent product
`∏ i, (α + β * evalGameVal V m wLen p k (accs i))`. -/
theorem evalParPayoff_affine_prod_le (V : Word → Bool) (m wLen : Nat) {α β : ℚ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (t : Nat) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParPayoff m wLen (fun a => ∏ i : Fin t, (if V (a i) then α + β else α)) p k accs ≤
        ∏ i : Fin t, (α + β * evalGameVal V m wLen p k (accs i))
  | _, 0, accs => by
      dsimp only [evalParPayoff, evalGameVal]
      refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
      cases V (accs i) <;> simp only [↓reduceIte, Bool.false_eq_true] <;> ring
  | .arthur, k + 1, accs => by
      dsimp only [evalParPayoff, evalGameVal]
      have hsum :
          ((wordsOfLen (t * m)).map fun R =>
            evalParPayoff m wLen (fun a => ∏ i : Fin t, (if V (a i) then α + β else α))
              .merlin k (fun i => pairWord (accs i) (sliceWord R i.1 m))).sum ≤
          ((wordsOfLen (t * m)).map fun R =>
            ∏ i : Fin t, (α + β * evalGameVal V m wLen .merlin k
              (pairWord (accs i) (sliceWord R i.1 m)))).sum :=
        list_sum_map_le_rat _ _ _ fun R _ =>
          evalParPayoff_affine_prod_le V m wLen hα hβ t .merlin k _
      calc _ ≤ ((wordsOfLen (t * m)).map fun R =>
                ∏ i : Fin t, (α + β * evalGameVal V m wLen .merlin k
                  (pairWord (accs i) (sliceWord R i.1 m)))).sum / (2 : ℚ) ^ (t * m) :=
            div_le_div_of_nonneg_right hsum (by positivity)
        _ = ∏ i : Fin t, (((wordsOfLen m).map fun r =>
              α + β * evalGameVal V m wLen .merlin k (pairWord (accs i) r)).sum / (2 : ℚ) ^ m) :=
            avg_wordsOfLen_prod_rat m t (fun i r =>
              α + β * evalGameVal V m wLen .merlin k (pairWord (accs i) r))
        _ = ∏ i : Fin t, (α + β * (((wordsOfLen m).map fun r =>
              evalGameVal V m wLen .merlin k (pairWord (accs i) r)).sum / (2 : ℚ) ^ m)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [list_sum_map_add_rat, list_sum_map_const_rat, list_sum_map_mul_left_rat,
              wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
            have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
            field_simp [hpos]
  | .merlin, k + 1, accs => by
      dsimp only [evalParPayoff, evalGameVal]
      have hrhs_nn : 0 ≤ ∏ i : Fin t, (α + β * listMax ((wordsOfLen wLen).map fun y =>
          evalGameVal V m wLen .arthur k (pairWord (accs i) y))) :=
        Finset.prod_nonneg fun i _ => add_nonneg hα (mul_nonneg hβ (listMax_nonneg _))
      refine listMax_le hrhs_nn fun q hq => ?_
      rcases List.mem_map.mp hq with ⟨Y, hY, rfl⟩
      refine le_trans (evalParPayoff_affine_prod_le V m wLen hα hβ t .arthur k _) ?_
      have hprod_mono : ∀ (s : Finset (Fin t)) (f g : Fin t → ℚ),
          (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
        intro s f g hf hfg
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            have hfa := hf a (Finset.mem_insert_self a s)
            have hga := hfg a (Finset.mem_insert_self a s)
            have hfs := Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
            exact mul_le_mul hga
              (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
                (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
              hfs (le_trans hfa hga)
      refine hprod_mono Finset.univ _ _
        (fun i _ => add_nonneg hα (mul_nonneg hβ (evalGameVal_nonneg V m wLen .arthur k _)))
        fun i _ => ?_
      have hslice : sliceWord Y i.1 wLen ∈ wordsOfLen wLen := sliceWord_mem_wordsOfLen hY i
      have hle : evalGameVal V m wLen .arthur k (pairWord (accs i) (sliceWord Y i.1 wLen)) ≤
          listMax ((wordsOfLen wLen).map fun y =>
            evalGameVal V m wLen .arthur k (pairWord (accs i) y)) :=
        le_listMax (List.mem_map.mpr ⟨sliceWord Y i.1 wLen, hslice, rfl⟩)
      exact add_le_add (le_refl α) (mul_le_mul_of_nonneg_left hle hβ)

/-- Number of accepting coordinates among `t` parallel transcripts `accs : Fin t → Word`. -/
def parAccCount (V : Word → Bool) {t : Nat} (accs : Fin t → Word) : Nat :=
  (Finset.univ.filter fun i : Fin t => V (accs i) = true).card

/-- Unanimous `AND` payoff for `t` parallel copies (`1` iff every copy accepts). -/
def parAndPayoff (V : Word → Bool) {t : Nat} (accs : Fin t → Word) : ℚ :=
  if parAccCount V accs = t then 1 else 0

/-- Majority payoff for `2 * u` parallel copies (`1` iff at least `u` copies accept). -/
def parMajPayoff (V : Word → Bool) (u : Nat) (accs : Fin (2 * u) → Word) : ℚ :=
  if u ≤ parAccCount V accs then 1 else 0

/-- **Unanimous `AND` Soundness (`bm88_parallel_and_soundness`):**
Across `t` parallel copies of any `k`-move game, an adaptive Merlin's optimal probability of making
all `t` copies accept simultaneously is at most `∏_i evalGameVal_i` (in particular `(gameVal G x)^t`). -/
theorem bm88_parallel_and_soundness (V : Word → Bool) (m wLen : Nat) (t : Nat)
    (p : Player) (k : Nat) (accs : Fin t → Word) :
    evalParPayoff m wLen (parAndPayoff V) p k accs ≤
      ∏ i : Fin t, evalGameVal V m wLen p k (accs i) := by
  have heq : (parAndPayoff V (t := t)) =
      fun a => ∏ i : Fin t, (if V (a i) then (0 : ℚ) + 1 else 0) := by
    funext a
    dsimp only [parAndPayoff]
    by_cases hall : ∀ i : Fin t, V (a i) = true
    · have hfilt : (Finset.univ.filter fun i : Fin t => V (a i) = true) = Finset.univ :=
        Finset.filter_true_of_mem fun i _ => hall i
      have hcnt : parAccCount V a = t := by
        dsimp only [parAccCount]; rw [hfilt, Finset.card_univ, Fintype.card_fin]
      simp only [hcnt, ↓reduceIte]
      symm
      exact Finset.prod_eq_one fun i _ => by simp [hall i]
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have hne : parAccCount V a ≠ t := by
        intro hc
        dsimp only [parAccCount] at hc
        have hsub : Finset.univ.filter (fun i : Fin t => V (a i) = true) = Finset.univ :=
          Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hc])
        have hmem : i₀ ∈ Finset.univ.filter (fun i : Fin t => V (a i) = true) := by
          rw [hsub]; exact Finset.mem_univ i₀
        exact hi₀ (Finset.mem_filter.mp hmem).2
      simp only [hne, ↓reduceIte]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [Bool.eq_false_iff.mpr hi₀])
  rw [heq]
  simpa using evalParPayoff_affine_prod_le V m wLen (le_refl 0) (by norm_num : (0 : ℚ) ≤ 1)
    t p k accs

/-- **Exact Pure-`ℚ` Inductive Chernoff / Hoeffding Soundness for `k`-Round Parallel Majority
(`bm88_k_round_parallel_chernoff`):**
For any `k`-move Arthur–Merlin game with `evalGameVal V m wLen p k x ≤ q` (`0 ≤ q`), running
`2 * u` parallel copies with threshold `≥ u` against arbitrary adaptive Merlin strategies achieves
soundness at most `((1 + q) ^ 2 / 2) ^ u` (and `≤ (8 / 9) ^ u` whenever `q ≤ 1 / 3`). -/
theorem bm88_k_round_parallel_chernoff (V : Word → Bool) (m wLen u : Nat)
    (p : Player) (k : Nat) (x : Word) {q : ℚ}
    (hval : evalGameVal V m wLen p k x ≤ q) :
    evalParPayoff m wLen (parMajPayoff V u) p k (fun _ => x) ≤ ((1 + q) ^ 2 / 2) ^ u := by
  have hmgf_eq : ∀ a : Fin (2 * u) → Word,
      (∏ i : Fin (2 * u), (if V (a i) then (1 : ℚ) + 1 else 1)) = (2 : ℚ) ^ (parAccCount V a) := by
    intro a
    dsimp only [parAccCount]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * u) => V (a i) = true)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * u) => V (a i) = true),
        (if V (a i) then (1 : ℚ) + 1 else 1) =
        (2 : ℚ) ^ (Finset.univ.filter fun i : Fin (2 * u) => V (a i) = true).card := by
      have hc : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * u) => V (a i) = true),
          (if V (a i) then (1 : ℚ) + 1 else 1) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * u) => V (a i) = true), (2 : ℚ) :=
        Finset.prod_congr rfl fun i hi => by
          have hv : V (a i) = true := (Finset.mem_filter.mp hi).2
          simp only [hv, ↓reduceIte]
          norm_num
      rw [hc, Finset.prod_const]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * u) => ¬ V (a i) = true),
        (if V (a i) then (1 : ℚ) + 1 else 1) = 1 :=
      Finset.prod_eq_one fun i hi => by
        have hv : V (a i) = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
        simp [hv]
    rw [h1, h2, mul_one]
  have hmarkov_pt : ∀ a : Fin (2 * u) → Word,
      (2 : ℚ) ^ u * parMajPayoff V u a ≤ ∏ i : Fin (2 * u), (if V (a i) then (1 : ℚ) + 1 else 1) := by
    intro a
    rw [hmgf_eq a]
    dsimp only [parMajPayoff]
    split_ifs with hge
    · rw [mul_one]
      exact pow_le_pow_right₀ (by norm_num) hge
    · rw [mul_zero]; positivity
  have hmaj_nn : ∀ a : Fin (2 * u) → Word, 0 ≤ parMajPayoff V u a := fun a => by
    dsimp only [parMajPayoff]; split_ifs <;> norm_num
  have hstep1 : (2 : ℚ) ^ u * evalParPayoff m wLen (parMajPayoff V u) p k (fun _ => x) ≤
      ∏ _i : Fin (2 * u), (1 + 1 * evalGameVal V m wLen p k x) := by
    rw [← evalParPayoff_mul_left m wLen hmaj_nn (by positivity)]
    exact le_trans (evalParPayoff_mono m wLen hmarkov_pt p k _)
      (evalParPayoff_affine_prod_le V m wLen (by norm_num) (by norm_num) (2 * u) p k _)
  have hprod_le : (∏ _i : Fin (2 * u), (1 + 1 * evalGameVal V m wLen p k x)) ≤ (1 + q) ^ (2 * u) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hbase_nn : 0 ≤ 1 + 1 * evalGameVal V m wLen p k x := by
      have := evalGameVal_nonneg V m wLen p k x; linarith
    exact pow_le_pow_left₀ hbase_nn (by linarith) (2 * u)
  have h2u_pos : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
  rw [div_pow, le_div_iff₀ h2u_pos, mul_comm _ ((2 : ℚ) ^ u), ← pow_mul]
  exact le_trans hstep1 hprod_le

/-- Soundness corollary at `q = 1 / 3`: `((1 + 1/3)^2 / 2)^u = (8 / 9)^u`. -/
theorem bm88_k_round_parallel_soundness (V : Word → Bool) (m wLen u : Nat)
    (p : Player) (k : Nat) (x : Word)
    (hs : evalGameVal V m wLen p k x ≤ (1 : ℚ) / 3) :
    evalParPayoff m wLen (parMajPayoff V u) p k (fun _ => x) ≤ ((8 : ℚ) / 9) ^ u := by
  have h := bm88_k_round_parallel_chernoff V m wLen u p k x hs
  have h89 : ((1 + (1 : ℚ) / 3) ^ 2 / 2) = (8 : ℚ) / 9 := by norm_num
  rwa [h89] at h

/-- Fixed-strategy single-copy evaluation under a deterministic Merlin strategy `σ : Nat → Word → Word`
and arbitrary leaf payoff `f : Word → ℚ`. -/
def evalFixedStratPayoff (m : Nat) (σ : Nat → Word → Word) (f : Word → ℚ) :
    Player → Nat → Word → ℚ
  | _, 0, acc => f acc
  | .arthur, k + 1, acc =>
      ((wordsOfLen m).map fun r =>
        evalFixedStratPayoff m σ f .merlin k (pairWord acc r)).sum / (2 : ℚ) ^ m
  | .merlin, k + 1, acc =>
      evalFixedStratPayoff m σ f .arthur k (pairWord acc (σ k acc))

/-- Fixed-strategy parallel evaluation under independent product strategy `σ^{\otimes t}`. -/
def evalParFixedStrat (m : Nat) (σ : Nat → Word → Word) {t : Nat}
    (payoff : (Fin t → Word) → ℚ) : Player → Nat → (Fin t → Word) → ℚ
  | _, 0, accs => payoff accs
  | .arthur, k + 1, accs =>
      ((wordsOfLen (t * m)).map fun R =>
        evalParFixedStrat m σ payoff .merlin k
          (fun i => pairWord (accs i) (sliceWord R i.1 m))).sum / (2 : ℚ) ^ (t * m)
  | .merlin, k + 1, accs =>
      evalParFixedStrat m σ payoff .arthur k
        (fun i => pairWord (accs i) (σ k (accs i)))

/-- Linearity of `evalFixedStratPayoff` in affine leaf payoffs `a + b * f`. -/
private theorem evalFixedStratPayoff_affine (m : Nat) (σ : Nat → Word → Word) (f : Word → ℚ)
    (a b : ℚ) :
    ∀ (p : Player) (k : Nat) (acc : Word),
      evalFixedStratPayoff m σ (fun w => a + b * f w) p k acc =
        a + b * evalFixedStratPayoff m σ f p k acc
  | _, 0, _ => rfl
  | .arthur, k + 1, acc => by
      dsimp only [evalFixedStratPayoff]
      have hmap :
          ((wordsOfLen m).map fun r =>
            evalFixedStratPayoff m σ (fun w => a + b * f w) .merlin k (pairWord acc r)) =
          ((wordsOfLen m).map fun r =>
            a + b * evalFixedStratPayoff m σ f .merlin k (pairWord acc r)) :=
        List.map_congr_left fun r _ => evalFixedStratPayoff_affine m σ f a b .merlin k _
      rw [hmap, list_sum_map_add_rat, list_sum_map_const_rat, list_sum_map_mul_left_rat,
        wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat]
      have hpos : (2 : ℚ) ^ m ≠ 0 := by positivity
      field_simp [hpos]
  | .merlin, k + 1, acc =>
      evalFixedStratPayoff_affine m σ f a b .arthur k (pairWord acc (σ k acc))

/-- Pointwise existence of an optimal Merlin strategy `σ` achieving `evalGameVal`. -/
private theorem exists_optStrat (V : Word → Bool) (m wLen : Nat) :
    ∃ σ : Nat → Word → Word,
      (∀ rem acc, (σ rem acc).length = wLen) ∧
      ∀ (p : Player) (k : Nat) (acc : Word),
        evalFixedStratPayoff m σ (fun w => if V w then 1 else 0) p k acc =
          evalGameVal V m wLen p k acc := by
  classical
  have hpick : ∀ (rem : Nat) (acc : Word), ∃ y ∈ wordsOfLen wLen,
      evalGameVal V m wLen .arthur rem (pairWord acc y) =
        evalGameVal V m wLen .merlin (rem + 1) acc := by
    intro rem acc
    obtain ⟨q, hq, hmax⟩ := exists_eq_listMax
      (xs := (wordsOfLen wLen).map fun y => evalGameVal V m wLen .arthur rem (pairWord acc y))
      (by simp [wordsOfLen_ne_nil])
      (fun q hq => by
        rcases List.mem_map.mp hq with ⟨y, _, rfl⟩
        exact evalGameVal_nonneg V m wLen .arthur rem _)
    rcases List.mem_map.mp hq with ⟨y, hy, rfl⟩
    exact ⟨y, hy, hmax.symm⟩
  let σ : Nat → Word → Word := fun rem acc => Classical.choose (hpick rem acc)
  have hσ_mem : ∀ rem acc, σ rem acc ∈ wordsOfLen wLen :=
    fun rem acc => (Classical.choose_spec (hpick rem acc)).1
  have hσ_eq : ∀ rem acc, evalGameVal V m wLen .arthur rem (pairWord acc (σ rem acc)) =
      evalGameVal V m wLen .merlin (rem + 1) acc :=
    fun rem acc => (Classical.choose_spec (hpick rem acc)).2
  refine ⟨σ, fun rem acc => (mem_wordsOfLen_iff wLen _).mp (hσ_mem rem acc), ?_⟩
  intro p k
  induction k generalizing p with
  | zero => intro acc; rfl
  | succ k ih =>
      intro acc
      cases p with
      | arthur =>
          dsimp only [evalFixedStratPayoff, evalGameVal]
          congr 1
          exact congrArg List.sum (List.map_congr_left fun r _ => ih .merlin (pairWord acc r))
      | merlin =>
          dsimp only [evalFixedStratPayoff]
          rw [ih .arthur (pairWord acc (σ k acc)), hσ_eq k acc]

private theorem evalParFixedStrat_le_evalParPayoff (m wLen : Nat) (σ : Nat → Word → Word)
    (hσ : ∀ rem acc, (σ rem acc).length = wLen) {t : Nat} (payoff : (Fin t → Word) → ℚ) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParFixedStrat m σ payoff p k accs ≤ evalParPayoff m wLen payoff p k accs
  | _, 0, _ => le_refl _
  | .arthur, k + 1, accs => by
      dsimp only [evalParFixedStrat, evalParPayoff]
      exact div_le_div_of_nonneg_right
        (list_sum_map_le_rat _ _ _ fun R _ =>
          evalParFixedStrat_le_evalParPayoff m wLen σ hσ payoff .merlin k _)
        (by positivity)
  | .merlin, k + 1, accs => by
      dsimp only [evalParFixedStrat, evalParPayoff]
      let Y := packWords (fun i : Fin t => σ k (accs i))
      have hY : Y ∈ wordsOfLen (t * wLen) :=
        packWords_mem_wordsOfLen _ fun i => hσ k (accs i)
      have hslice : (fun i : Fin t => pairWord (accs i) (sliceWord Y i.1 wLen)) =
          (fun i : Fin t => pairWord (accs i) (σ k (accs i))) := by
        funext i
        rw [sliceWord_packWords (fun j => σ k (accs j)) (fun j => hσ k (accs j)) i]
      refine le_trans (evalParFixedStrat_le_evalParPayoff m wLen σ hσ payoff .arthur k _) ?_
      have hmem :
          evalParPayoff m wLen payoff .arthur k (fun i => pairWord (accs i) (σ k (accs i))) ∈
          ((wordsOfLen (t * wLen)).map fun W =>
            evalParPayoff m wLen payoff .arthur k
              (fun i => pairWord (accs i) (sliceWord W i.1 wLen))) :=
        List.mem_map.mpr ⟨Y, hY, by rw [hslice]⟩
      exact le_listMax hmem

private theorem evalParFixedStrat_mono (m : Nat) (σ : Nat → Word → Word) {t : Nat}
    {f g : (Fin t → Word) → ℚ} (hfg : ∀ a, f a ≤ g a) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParFixedStrat m σ f p k accs ≤ evalParFixedStrat m σ g p k accs
  | _, 0, accs => hfg accs
  | .arthur, k + 1, accs =>
      div_le_div_of_nonneg_right
        (list_sum_map_le_rat _ _ _ fun R _ => evalParFixedStrat_mono m σ hfg .merlin k _)
        (by positivity)
  | .merlin, k + 1, accs => evalParFixedStrat_mono m σ hfg .arthur k _

private theorem evalParFixedStrat_mul_left (m : Nat) (σ : Nat → Word → Word) {t : Nat}
    (f : (Fin t → Word) → ℚ) (s : ℚ) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParFixedStrat m σ (fun a => s * f a) p k accs =
        s * evalParFixedStrat m σ f p k accs
  | _, 0, _ => rfl
  | .arthur, k + 1, accs => by
      dsimp only [evalParFixedStrat]
      have hmap :
          ((wordsOfLen (t * m)).map fun R =>
            evalParFixedStrat m σ (fun a => s * f a) .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) =
          ((wordsOfLen (t * m)).map fun R =>
            s * evalParFixedStrat m σ f .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) :=
        List.map_congr_left fun R _ => evalParFixedStrat_mul_left m σ f s .merlin k _
      rw [hmap, list_sum_map_mul_left_rat, mul_div_assoc]
  | .merlin, k + 1, accs => evalParFixedStrat_mul_left m σ f s .arthur k _

private theorem evalParFixedStrat_add (m : Nat) (σ : Nat → Word → Word) {t : Nat}
    (f g : (Fin t → Word) → ℚ) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParFixedStrat m σ (fun a => f a + g a) p k accs =
        evalParFixedStrat m σ f p k accs + evalParFixedStrat m σ g p k accs
  | _, 0, _ => rfl
  | .arthur, k + 1, accs => by
      dsimp only [evalParFixedStrat]
      have hmap :
          ((wordsOfLen (t * m)).map fun R =>
            evalParFixedStrat m σ (fun a => f a + g a) .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) =
          ((wordsOfLen (t * m)).map fun R =>
            evalParFixedStrat m σ f .merlin k (fun i => pairWord (accs i) (sliceWord R i.1 m)) +
            evalParFixedStrat m σ g .merlin k (fun i => pairWord (accs i) (sliceWord R i.1 m))) :=
        List.map_congr_left fun R _ => evalParFixedStrat_add m σ f g .merlin k _
      rw [hmap, list_sum_map_add_rat, add_div]
  | .merlin, k + 1, accs => evalParFixedStrat_add m σ f g .arthur k _

private theorem evalParFixedStrat_const_one (m : Nat) (σ : Nat → Word → Word) (t : Nat) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParFixedStrat m σ (fun _ => (1 : ℚ)) p k accs = 1
  | _, 0, _ => rfl
  | .arthur, k + 1, accs => by
      dsimp only [evalParFixedStrat]
      have hmap :
          ((wordsOfLen (t * m)).map fun R =>
            evalParFixedStrat m σ (fun _ => (1 : ℚ)) .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) =
          ((wordsOfLen (t * m)).map fun _ => (1 : ℚ)) :=
        List.map_congr_left fun R _ => evalParFixedStrat_const_one m σ t .merlin k _
      rw [hmap, list_sum_map_const_rat, wordsOfLen_length, Nat.cast_pow, Nat.cast_ofNat, mul_one]
      have hpos : (2 : ℚ) ^ (t * m) ≠ 0 := by positivity
      exact div_self hpos
  | .merlin, k + 1, accs => evalParFixedStrat_const_one m σ t .arthur k _

private theorem evalParFixedStrat_prod (m : Nat) (σ : Nat → Word → Word) (f : Word → ℚ) (t : Nat) :
    ∀ (p : Player) (k : Nat) (accs : Fin t → Word),
      evalParFixedStrat m σ (fun a => ∏ i : Fin t, f (a i)) p k accs =
        ∏ i : Fin t, evalFixedStratPayoff m σ f p k (accs i)
  | _, 0, _ => rfl
  | .arthur, k + 1, accs => by
      dsimp only [evalParFixedStrat, evalFixedStratPayoff]
      have hmap :
          ((wordsOfLen (t * m)).map fun R =>
            evalParFixedStrat m σ (fun a => ∏ i : Fin t, f (a i)) .merlin k
              (fun i => pairWord (accs i) (sliceWord R i.1 m))) =
          ((wordsOfLen (t * m)).map fun R =>
            ∏ i : Fin t, evalFixedStratPayoff m σ f .merlin k
              (pairWord (accs i) (sliceWord R i.1 m))) :=
        List.map_congr_left fun R _ => evalParFixedStrat_prod m σ f t .merlin k _
      rw [hmap]
      exact avg_wordsOfLen_prod_rat m t (fun i r =>
        evalFixedStratPayoff m σ f .merlin k (pairWord (accs i) r))
  | .merlin, k + 1, accs => evalParFixedStrat_prod m σ f t .arthur k _

/-- **Inductive Parallel Majority Completeness (`bm88_k_round_parallel_completeness`):**
If `evalGameVal V m wLen p k x ≥ 2 / 3`, then playing the product optimal strategy `σ^{\otimes (2u)}`
achieves majority acceptance probability at least `1 - (8 / 9) ^ u`. -/
theorem bm88_k_round_parallel_completeness (V : Word → Bool) (m wLen u : Nat)
    (p : Player) (k : Nat) (x : Word)
    (hc : (2 : ℚ) / 3 ≤ evalGameVal V m wLen p k x) :
    1 - ((8 : ℚ) / 9) ^ u ≤ evalParPayoff m wLen (parMajPayoff V u) p k (fun _ => x) := by
  obtain ⟨σ, hσlen, hσval⟩ := exists_optStrat V m wLen
  refine le_trans ?_ (evalParFixedStrat_le_evalParPayoff m wLen σ hσlen (parMajPayoff V u) p k _)
  let failPay : (Fin (2 * u) → Word) → ℚ := fun a => if u ≤ parAccCount V a then 0 else 1
  have hsum1 : evalParFixedStrat m σ (parMajPayoff V u) p k (fun _ => x) +
      evalParFixedStrat m σ failPay p k (fun _ => x) = 1 := by
    rw [← evalParFixedStrat_add]
    have hpt : (fun a => parMajPayoff V u a + failPay a) = fun _ => (1 : ℚ) := by
      funext a; dsimp only [parMajPayoff, failPay]; split_ifs <;> norm_num
    rw [hpt, evalParFixedStrat_const_one]
  let failFactor : Word → ℚ := fun w => if V w then 1 else 2
  have hmarkov : ∀ a : Fin (2 * u) → Word,
      (2 : ℚ) ^ u * failPay a ≤ ∏ i : Fin (2 * u), failFactor (a i) := by
    intro a
    have hprod : (∏ i : Fin (2 * u), failFactor (a i)) =
        (2 : ℚ) ^ (Finset.univ.filter fun i : Fin (2 * u) => ¬ V (a i) = true).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun i : Fin (2 * u) => V (a i) = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * u) => V (a i) = true),
          failFactor (a i) = 1 :=
        Finset.prod_eq_one fun i hi => by simp [failFactor, (Finset.mem_filter.mp hi).2]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * u) => ¬ V (a i) = true),
          failFactor (a i) =
          (2 : ℚ) ^ (Finset.univ.filter fun i : Fin (2 * u) => ¬ V (a i) = true).card := by
        have hc' : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * u) => ¬ V (a i) = true),
            failFactor (a i) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * u) => ¬ V (a i) = true), (2 : ℚ) :=
          Finset.prod_congr rfl fun i hi => by
            have hf : V (a i) = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
            simp [failFactor, hf]
        rw [hc', Finset.prod_const]
      rw [h1, one_mul, h2]
    rw [hprod]
    dsimp only [failPay]
    split_ifs with hge
    · rw [mul_zero]; positivity
    · rw [mul_one]
      have hcard : (Finset.univ.filter fun i : Fin (2 * u) => V (a i) = true).card +
          (Finset.univ.filter fun i : Fin (2 * u) => ¬ V (a i) = true).card = 2 * u := by
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin (2 * u) => V (a i) = true)
            (Finset.univ.filter fun i : Fin (2 * u) => ¬ V (a i) = true) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
        have hunion : (Finset.univ.filter fun i : Fin (2 * u) => V (a i) = true) ∪
            (Finset.univ.filter fun i : Fin (2 * u) => ¬ V (a i) = true) = Finset.univ := by
          ext i; simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hfail_ge : u ≤ (Finset.univ.filter fun i : Fin (2 * u) => ¬ V (a i) = true).card := by
        dsimp only [parAccCount] at hge; omega
      exact pow_le_pow_right₀ (by norm_num) hfail_ge
  have hfail_mgf : evalFixedStratPayoff m σ failFactor p k x =
      2 - evalGameVal V m wLen p k x := by
    have hff : failFactor = fun w => (2 : ℚ) + (-1 : ℚ) * (if V w then 1 else 0) := by
      funext w; dsimp only [failFactor]; cases V w <;> norm_num
    rw [hff, evalFixedStratPayoff_affine, hσval p k x]
    ring
  have hfail_ub : evalParFixedStrat m σ failPay p k (fun _ => x) ≤ ((8 : ℚ) / 9) ^ u := by
    have h2u_pos : (0 : ℚ) < (2 : ℚ) ^ u := by positivity
    have hle1 : (2 : ℚ) ^ u * evalParFixedStrat m σ failPay p k (fun _ => x) ≤
        (2 - evalGameVal V m wLen p k x) ^ (2 * u) := by
      rw [← evalParFixedStrat_mul_left]
      refine le_trans (evalParFixedStrat_mono m σ hmarkov p k _) ?_
      rw [evalParFixedStrat_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        hfail_mgf]
    have hle2 : (2 - evalGameVal V m wLen p k x) ^ (2 * u) ≤ ((4 : ℚ) / 3) ^ (2 * u) := by
      have hnn : 0 ≤ 2 - evalGameVal V m wLen p k x := by
        have := evalGameVal_le_one V m wLen p k x; linarith
      exact pow_le_pow_left₀ hnn (by linarith) (2 * u)
    have h89 : ((8 : ℚ) / 9) ^ u = ((4 : ℚ) / 3) ^ (2 * u) / (2 : ℚ) ^ u := by
      rw [pow_mul, ← div_pow]
      congr 1; norm_num
    rw [h89, le_div_iff₀ h2u_pos, mul_comm _ ((2 : ℚ) ^ u)]
    exact le_trans hle1 hle2
  linarith

/-- Key elementary rational decay inequality `(8 / 9) ^ 6 ≤ 1 / 2`. -/
theorem eight_ninths_pow_six_le_half : ((8 : ℚ) / 9) ^ 6 ≤ 1 / 2 := by
  norm_num

/-- Exponential decay `(8 / 9) ^ (6 * q) ≤ (1 / 2) ^ q` for every `q : Nat`. -/
theorem eight_ninths_pow_six_mul_le (q : Nat) :
    ((8 : ℚ) / 9) ^ (6 * q) ≤ (1 / 2) ^ q := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) eight_ninths_pow_six_le_half q

/-- Extract the `i`-th copy's full `k`-move transcript from a `t`-fold parallel packed transcript. -/
def unpackCopy (m wLen : Nat) (start : Player) : Nat → Word → Nat → Word
  | 0, u, _ => u
  | k + 1, u, i =>
      let stride := match playerAt start k with | .arthur => m | .merlin => wLen
      pairWord (unpackCopy m wLen start k (fstWord u) i) (sliceWord (sndWord u) i stride)

/-- Stepping `unpackCopy` past one packed move `W` appends slice `i` of `W`. -/
@[simp] theorem unpackCopy_succ_pairWord (m wLen : Nat) (start : Player) (k : Nat)
    (u W : Word) (i : Nat) :
    unpackCopy m wLen start (k + 1) (pairWord u W) i =
      pairWord (unpackCopy m wLen start k u i)
        (sliceWord W i (match playerAt start k with | .arthur => m | .merlin => wLen)) := by
  simp only [unpackCopy, fstWord_pairWord, sndWord_pairWord]

/-- `unpackCopy` with polynomial per-round lengths is computable in `CorePolyTimeFn`. -/
theorem core_unpackCopy (coinC coinD msgC msgD : Nat) (start : Player) :
    ∀ k : Nat, CorePolyTimeFn (fun p =>
      unpackCopy (coinC * ((fstIter k (fstWord p)).length + 1) ^ coinD)
        (msgC * ((fstIter k (fstWord p)).length + 1) ^ msgD) start k (fstWord p) (sndWord p).length)
  | 0 => core_fst
  | k + 1 => by
      have hx : CorePolyTimeFn (fun p => fstIter (k + 1) (fstWord p)) :=
        core_comp (core_fstIter (k + 1)) core_fst
      have hprev : CorePolyTimeFn (fun p =>
          unpackCopy (coinC * ((fstIter (k + 1) (fstWord p)).length + 1) ^ coinD)
            (msgC * ((fstIter (k + 1) (fstWord p)).length + 1) ^ msgD)
            start k (fstWord (fstWord p)) (sndWord p).length) :=
        (core_comp (core_unpackCopy coinC coinD msgC msgD start k)
          (core_pair (core_fst_of core_fst) core_snd)).of_eq fun p => by
          simp only [fstWord_pairWord, sndWord_pairWord, fstIter]
      have hstride : CorePolyTimeFn (fun p =>
          List.replicate (match playerAt start k with
            | .arthur => coinC * ((fstIter (k + 1) (fstWord p)).length + 1) ^ coinD
            | .merlin => msgC * ((fstIter (k + 1) (fstWord p)).length + 1) ^ msgD) true) := by
        cases playerAt start k
        · exact core_polyUnary coinC coinD hx
        · exact core_polyUnary msgC msgD hx
      have hslice : CorePolyTimeFn (fun p =>
          sliceWord (sndWord (fstWord p)) (sndWord p).length
            (match playerAt start k with
              | .arthur => coinC * ((fstIter (k + 1) (fstWord p)).length + 1) ^ coinD
              | .merlin => msgC * ((fstIter (k + 1) (fstWord p)).length + 1) ^ msgD)) :=
        (core_take (core_drop (core_snd_of core_fst) (core_unaryLenMul core_snd hstride))
          hstride).of_eq fun p => by
          simp only [sliceWord, List.length_replicate]
      exact (core_pair hprev hslice).of_eq fun p => rfl

private theorem evalGameVal_parMajority_eq (V : Word → Bool) (m wLen u : Nat) (start : Player) :
    ∀ (rem hist : Nat) (acc : Word),
      evalGameVal
        (fun z => decide (u ≤ (List.range (2 * u)).countP fun i =>
          V (unpackCopy m wLen start (hist + rem) z i)))
        (2 * u * m) (2 * u * wLen) (playerAt start hist) rem acc =
      evalParPayoff m wLen (parMajPayoff V u) (playerAt start hist) rem
        (fun i : Fin (2 * u) => unpackCopy m wLen start hist acc i.1)
  | 0, hist, acc => by
      dsimp only [evalGameVal, evalParPayoff, parMajPayoff, parAccCount]
      have hcnt : (List.range (2 * u)).countP (fun i => V (unpackCopy m wLen start hist acc i)) =
          (Finset.univ.filter fun i : Fin (2 * u) =>
            V (unpackCopy m wLen start hist acc i.1) = true).card := by
        have hfin : (Finset.univ.filter fun i : Fin (2 * u) =>
            V (unpackCopy m wLen start hist acc i.1) = true).card =
            ((List.finRange (2 * u)).filter fun i : Fin (2 * u) =>
              V (unpackCopy m wLen start hist acc i.1)).length := by
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange (2 * u)).filter _)]
          congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
            List.mem_filter, List.mem_finRange]
        rw [hfin, List.countP_eq_length_filter]
        have hmap : (List.range (2 * u)) = (List.finRange (2 * u)).map Fin.val := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2; simp
        rw [hmap, List.filter_map, List.length_map]
        rfl
      simp only [Nat.add_zero, hcnt]
      by_cases hge : u ≤ (Finset.univ.filter fun i : Fin (2 * u) =>
          V (unpackCopy m wLen start hist acc i.1) = true).card <;>
        simp [hge]
  | rem + 1, hist, acc => by
      have h1 : hist + (rem + 1) = (hist + 1) + rem := by omega
      have hstep : playerAt start (hist + 1) = (playerAt start hist).flip := by
        simp only [playerAt]
        rcases Nat.mod_two_eq_zero_or_one hist with h | h
        · have h' : (hist + 1) % 2 = 1 := by omega
          simp [h, h']
        · have h' : (hist + 1) % 2 = 0 := by omega
          simp [h, h']
      cases hp : playerAt start hist with
      | arthur =>
          have hfl : playerAt start (hist + 1) = .merlin := by rw [hstep, hp]; rfl
          dsimp only [evalGameVal, evalParPayoff]
          congr 1
          refine congrArg List.sum (List.map_congr_left fun R _ => ?_)
          rw [h1, ← hfl, evalGameVal_parMajority_eq V m wLen u start rem (hist + 1) (pairWord acc R)]
          congr 1
          funext i
          rw [unpackCopy_succ_pairWord, hp]
      | merlin =>
          have hfl : playerAt start (hist + 1) = .arthur := by rw [hstep, hp]; rfl
          dsimp only [evalGameVal, evalParPayoff]
          refine listMax_map_congr _ _ _ fun Y _ => ?_
          rw [h1, ← hfl, evalGameVal_parMajority_eq V m wLen u start rem (hist + 1) (pairWord acc Y)]
          congr 1
          funext i
          rw [unpackCopy_succ_pairWord, hp]

/-- **Compiled Polynomial-Parallel Majority Amplification for `k`-Round Games
(`bm88_parallel_game_amplification`):**
Given any clocked `AMGame start k` and polynomial repetition factor `u(n) = uC * (n + 1) ^ uD`,
compiles a genuine clocked `BinaryMachine` `AMGame start k` (`G'`) with coin length
`2 * u(n) * G.coinLen n` and message length `2 * u(n) * G.msgLen n` such that for every input `x`:
1. `G'.gameVal x = evalParPayoff (G.coinLen |x|) (G.msgLen |x|)`
   `(parMajPayoff G.acceptsRaw u(|x|)) start k (fun _ => x)`;
2. If `2 / 3 ≤ G.gameVal x`, then `1 - (8 / 9) ^ u(|x|) ≤ G'.gameVal x`;
3. If `G.gameVal x ≤ 1 / 3`, then `G'.gameVal x ≤ (8 / 9) ^ u(|x|)`. -/
theorem bm88_parallel_game_amplification {start : Player} {k : Nat} (G : AMGame start k)
    (uC uD : Nat) :
    ∃ G' : AMGame start k,
      G'.coinC = 2 * uC * G.coinC ∧ G'.coinD = uD + G.coinD ∧
      G'.msgC = 2 * uC * G.msgC ∧ G'.msgD = uD + G.msgD ∧
      ∀ x : Word,
        let u := uC * (x.length + 1) ^ uD
        (G'.gameVal x = evalParPayoff (G.coinLen x.length) (G.msgLen x.length)
          (parMajPayoff G.acceptsRaw u) start k (fun _ => x)) ∧
        ((2 : ℚ) / 3 ≤ G.gameVal x → 1 - ((8 : ℚ) / 9) ^ u ≤ G'.gameVal x) ∧
        (G.gameVal x ≤ (1 : ℚ) / 3 → G'.gameVal x ≤ ((8 : ℚ) / 9) ^ u) := by
  let xFn : Word → Word := fstIter k
  have hxFn : CorePolyTimeFn xFn := core_fstIter k
  let uFn : Word → Word := fun z => List.replicate (uC * ((xFn z).length + 1) ^ uD) true
  have huFn : CorePolyTimeFn uFn := core_polyUnary uC uD hxFn
  let twoUFn : Word → Word := fun z => List.replicate (2 * (uFn z).length) true
  have htwoUFn : CorePolyTimeFn twoUFn :=
    (core_append huFn huFn).of_eq fun z => by
      simp only [twoUFn, uFn, List.length_replicate]
      rw [← List.replicate_add]
      congr 1; omega
  let copyAcc : Word → Nat → Bool := fun z i =>
    G.acceptsRaw (unpackCopy (G.coinLen (xFn z).length) (G.msgLen (xFn z).length) start k z i)
  have hcopyAcc : CorePolyTimeFn (fun p => [copyAcc (fstWord p) (sndWord p).length]) :=
    core_comp G.core_acceptsRaw (core_unpackCopy G.coinC G.coinD G.msgC G.msgD start k)
  let R : Word → Bool := fun z =>
    decide ((uFn z).length ≤ (List.range (twoUFn z).length).countP (copyAcc z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_lenLe huFn (core_boundedCount_bm88 htwoUFn hcopyAcc)).of_eq fun z => by
      simp only [R, List.length_replicate]
  obtain ⟨G', hcc, hcd, hmc, hmd, hAcc⟩ :=
    AMGame.ofCorePolyTime start k R hR (2 * uC * G.coinC) (uD + G.coinD)
      (2 * uC * G.msgC) (uD + G.msgD)
  refine ⟨G', hcc, hcd, hmc, hmd, fun x => ?_⟩
  let u := uC * (x.length + 1) ^ uD
  have hcl : G'.coinLen x.length = 2 * u * G.coinLen x.length := by
    simp only [AMGame.coinLen, hcc, hcd, u, pow_add]; ring
  have hml : G'.msgLen x.length = 2 * u * G.msgLen x.length := by
    simp only [AMGame.msgLen, hmc, hmd, u, pow_add]; ring
  have hfstExact : ∀ (rem hist : Nat) (hk : hist + rem = k) (p : Player) (acc : Word),
      fstIter hist acc = x →
      evalGameVal R (2 * u * G.coinLen x.length) (2 * u * G.msgLen x.length) p rem acc =
      evalGameVal
        (fun z => decide (u ≤ (List.range (2 * u)).countP fun i =>
          G.acceptsRaw (unpackCopy (G.coinLen x.length) (G.msgLen x.length) start k z i)))
        (2 * u * G.coinLen x.length) (2 * u * G.msgLen x.length) p rem acc := by
    intro rem
    induction rem with
    | zero =>
        intro hist hk p acc hacc
        have hhk : hist = k := by omega
        subst hhk
        dsimp only [evalGameVal, R, copyAcc, uFn, twoUFn, xFn]
        simp only [hacc, List.length_replicate, u]
    | succ rem ih =>
        intro hist hk p acc hacc
        cases p <;> dsimp only [evalGameVal]
        · congr 1
          exact congrArg List.sum (List.map_congr_left fun Rw _ =>
            ih (hist + 1) (by omega) .merlin (pairWord acc Rw) (by simpa using hacc))
        · exact listMax_map_congr _ _ _ fun Yw _ =>
            ih (hist + 1) (by omega) .arthur (pairWord acc Yw) (by simpa using hacc)
  have hval : G'.gameVal x = evalParPayoff (G.coinLen x.length) (G.msgLen x.length)
      (parMajPayoff G.acceptsRaw u) start k (fun _ => x) := by
    dsimp only [AMGame.gameVal]
    rw [hcl, hml, evalGameVal_congr _ _ _ _ _ hAcc, hfstExact k 0 (Nat.zero_add k) start x rfl]
    have heq := evalGameVal_parMajority_eq G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length)
      u start k 0 x
    simpa [playerAt, unpackCopy] using heq
  refine ⟨hval, fun hc => ?_, fun hs => ?_⟩
  · rw [hval]
    exact bm88_k_round_parallel_completeness G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length)
      u start k x hc
  · rw [hval]
    exact bm88_k_round_parallel_soundness G.acceptsRaw (G.coinLen x.length) (G.msgLen x.length)
      u start k x hs

end PNP.BM88

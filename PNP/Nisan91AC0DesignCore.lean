/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Combinatorial Designs, Algebraic Polynomial-Graph Designs, and Nisan's `AC⁰` Generator

This module is the first of four modules formalizing Noam Nisan, *Pseudorandom bits for constant
depth circuits*, *Combinatorica* 11(1):63–70, 1991 (`doi:10.1007/bf01375474`). It provides the
combinatorial, algebraic, and finite-probability foundations:

1. **Combinatorial `(ℓ, a)`-Designs (`NisanDesign`):**
   A family of `m` subsets `S_0, …, S_{m-1} ⊆ Fin t`, each of exact cardinality `ℓ`, with every
   distinct pair intersecting in at most `a` elements (`|S_i ∩ S_j| ≤ a`), together with prefix
   truncation (`NisanDesign.take`), overlap monotonicity (`NisanDesign.mono_inter`), and the
   `(1, 1)`-singleton family (`NisanDesign.singletonDesign`).
2. **Computable Algebraic Polynomial-Graph Design (`polyDesign`):**
   For any prime `q`, block size `ℓ ≤ q`, and degree bound `a`, evaluating all `q ^ (a + 1)`
   univariate polynomials of degree `≤ a` over `ZMod q` on `{0, …, ℓ - 1}` produces an explicit,
   100% computable `(ℓ, a)`-design inside `Fin (q * q)`. Pairwise overlap `|S_i ∩ S_j| ≤ a` is
   proved via root counting (`Polynomial.card_roots`) over the finite field `ZMod q`.
3. **Parity, Restriction, and Nisan's `PARITY`-Instantiated PRG (`nisanAC0PRG`):**
   Defines computable Boolean parity on vectors (`parityVec`) and subsets (`parityOnSet`), exact
   restriction (`restrictBit`) and seed merging (`mergeSeed`), sign-product identities
   (`boolSign_parityVec`, `boolSign_parityOnSet`), and Nisan's generator
   `nisanAC0PRG D z i := parityVec (restrictBit (D.sets i) z)`.
4. **Exact Finite Distributions, Hybrid Distributions (`hybridDist`), and Yao Next-Bit Averaging:**
   Defines exact `ℚ`-valued probabilities (`unifProb`, `genProb`, `distAdv`), exact Yao hybrid
   distributions `H_0, …, H_m` (`hybridDist`), the telescoping hybrid identity
   (`genProb_sub_unifProb_eq_sum_hybrid`), and exact next-bit predictor extraction
   (`yao_hybrid_next_bit_predictor`).
-/

set_option autoImplicit false

namespace PNP.Nisan91AC0DesignCore

open scoped BigOperators

/-! ## Section 1: Combinatorial `(ℓ, a)`-Designs (`NisanDesign`) -/

section Designs

/-- A combinatorial `(ℓ, a)`-design of `m` subsets inside universe `Fin t`: every set `sets i`
has exact cardinality `ℓ` and any two distinct sets intersect in at most `a` elements. -/
structure NisanDesign (m t ℓ a : Nat) where
  -- The `m` subsets of `Fin t` forming the design.
  sets : Fin m → Finset (Fin t)
  -- Every set has exact cardinality `ℓ`.
  card_eq : ∀ i : Fin m, (sets i).card = ℓ
  -- Every pair of distinct sets shares at most `a` elements.
  inter_le : ∀ i j : Fin m, i ≠ j → (sets i ∩ sets j).card ≤ a

/-- Truncate a `NisanDesign m t ℓ a` to its first `m' ≤ m` sets. -/
def NisanDesign.take {m' m t ℓ a : Nat} (D : NisanDesign m t ℓ a) (hm : m' ≤ m) :
    NisanDesign m' t ℓ a where
  sets i := D.sets ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  card_eq i := D.card_eq ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  inter_le i j hij := by
    apply D.inter_le
    intro heq
    apply hij
    exact Fin.ext (congrArg (fun x : Fin m => x.val) heq)

/-- Weaken the pairwise intersection bound of a `NisanDesign` from `a` to any `a' ≥ a`. -/
def NisanDesign.mono_inter {m t ℓ a a' : Nat} (D : NisanDesign m t ℓ a) (ha : a ≤ a') :
    NisanDesign m t ℓ a' where
  sets := D.sets
  card_eq := D.card_eq
  inter_le i j hij := le_trans (D.inter_le i j hij) ha

/-- Explicit `(1, 1)`-singleton design inside `Fin t` (`t ≥ 1`), placing `S_i = {i mod t}`.
In particular, when `i < t` the set `S_i` is the exact singleton `{i}`. -/
def NisanDesign.singletonDesign (m t : Nat) (ht : 0 < t) : NisanDesign m t 1 1 where
  sets i := {⟨i.val % t, Nat.mod_lt i.val ht⟩}
  card_eq _ := Finset.card_singleton _
  inter_le i _ _ := by
    calc ({⟨i.val % t, Nat.mod_lt i.val ht⟩} ∩ _ : Finset (Fin t)).card
        ≤ ({⟨i.val % t, Nat.mod_lt i.val ht⟩} : Finset (Fin t)).card :=
          Finset.card_le_card Finset.inter_subset_left
      _ = 1 := Finset.card_singleton _

end Designs

/-! ## Section 2: Computable Algebraic Polynomial-Graph Design (`polyDesign`) over `ZMod q` -/

section PolyDesign

/-- Base-`q` digit extraction mapping an index `idx : Fin (q ^ (a + 1))` to the `k`-th coefficient
of a degree-`≤ a` polynomial over `ZMod q`. -/
def polyCoeff (q a : Nat) (idx : Fin (q ^ (a + 1))) (k : Fin (a + 1)) : ZMod q :=
  ((idx.val / q ^ k.val) % q : Nat)

/-- Two natural numbers below `q ^ n` whose base-`q` digits agree at every position `< n` are
equal. -/
theorem eq_of_base_digits_eq {q : Nat} (hq : 0 < q) :
    ∀ (n x y : Nat), x < q ^ n → y < q ^ n →
      (∀ k : Fin n, (x / q ^ k.val) % q = (y / q ^ k.val) % q) → x = y
  | 0, x, y, hx, hy, _ => by
      simp only [pow_zero] at hx hy
      omega
  | n + 1, x, y, hx, hy, hdig => by
      have h0 : x % q = y % q := by
        simpa only [pow_zero, Nat.div_one] using hdig ⟨0, Nat.succ_pos n⟩
      have hx' : x / q < q ^ n := by
        rw [pow_succ] at hx
        exact (Nat.div_lt_iff_lt_mul hq).mpr hx
      have hy' : y / q < q ^ n := by
        rw [pow_succ] at hy
        exact (Nat.div_lt_iff_lt_mul hq).mpr hy
      have hdiv : x / q = y / q := by
        apply eq_of_base_digits_eq hq n (x / q) (y / q) hx' hy'
        intro k
        have hk := hdig ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩
        simpa only [pow_succ', Nat.div_div_eq_div_mul] using hk
      have hx_eq := Nat.div_add_mod x q
      have hy_eq := Nat.div_add_mod y q
      rw [hdiv] at hx_eq
      omega

/-- Coefficient tuples `polyCoeff q a` uniquely identify polynomial indices in `Fin (q ^ (a + 1))`. -/
theorem polyCoeff_injective {q a : Nat} (hq : 0 < q) {i j : Fin (q ^ (a + 1))}
    (h : ∀ k : Fin (a + 1), polyCoeff q a i k = polyCoeff q a j k) : i = j := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  apply Fin.ext
  apply eq_of_base_digits_eq hq (a + 1) i.val j.val i.isLt j.isLt
  intro k
  have hk := congrArg ZMod.val (h k)
  unfold polyCoeff at hk
  rw [ZMod.val_natCast, ZMod.val_natCast] at hk
  rw [Nat.mod_eq_of_lt (Nat.mod_lt _ hq), Nat.mod_eq_of_lt (Nat.mod_lt _ hq)] at hk
  exact hk

/-- Computable evaluation of the polynomial indexed by `idx : Fin (q ^ (a + 1))` at `x : ZMod q`. -/
def evalPolyAt (q a : Nat) (idx : Fin (q ^ (a + 1))) (x : ZMod q) : ZMod q :=
  ∑ k : Fin (a + 1), polyCoeff q a idx k * x ^ k.val

/-- Computable bijection pairing `(x, y) : Fin q × Fin q` into `Fin (q * q)`. -/
def pairToFinSq {q : Nat} (x y : Fin q) : Fin (q * q) :=
  ⟨x.val * q + y.val, by
    have hx : x.val + 1 ≤ q := x.isLt
    have hmul : (x.val + 1) * q ≤ q * q := Nat.mul_le_mul_right q hx
    have hadd : (x.val + 1) * q = x.val * q + q := by ring
    omega⟩

/-- Recovering the first coordinate from `pairToFinSq x y` via division by `q`. -/
theorem pairToFinSq_div {q : Nat} (x y : Fin q) : (pairToFinSq x y).val / q = x.val := by
  dsimp only [pairToFinSq]
  have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le _) y.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hq, Nat.div_eq_of_lt y.isLt, Nat.zero_add]

/-- Recovering the second coordinate from `pairToFinSq x y` via remainder modulo `q`. -/
theorem pairToFinSq_mod {q : Nat} (x y : Fin q) : (pairToFinSq x y).val % q = y.val := by
  dsimp only [pairToFinSq]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y.isLt]

/-- `pairToFinSq` is injective. -/
theorem pairToFinSq_injective {q : Nat} {x₁ y₁ x₂ y₂ : Fin q}
    (h : pairToFinSq x₁ y₁ = pairToFinSq x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx := congrArg (fun p : Fin (q * q) => p.val / q) h
  have hy := congrArg (fun p : Fin (q * q) => p.val % q) h
  rw [pairToFinSq_div, pairToFinSq_div] at hx
  rw [pairToFinSq_mod, pairToFinSq_mod] at hy
  exact ⟨Fin.ext hx, Fin.ext hy⟩

/-- Computable graph subset of the `idx`-th degree-`≤ a` polynomial over `ZMod q` evaluated on
`{0, …, ℓ - 1}` (`ℓ ≤ q`), embedded in `Fin (q * q)`. -/
def polyGraphSet (q ℓ a : Nat) (hℓ : ℓ ≤ q) (hq : 0 < q) (idx : Fin (q ^ (a + 1))) :
    Finset (Fin (q * q)) :=
  haveI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  Finset.univ.image fun x : Fin ℓ =>
    pairToFinSq ⟨x.val, lt_of_lt_of_le x.isLt hℓ⟩
      ⟨(evalPolyAt q a idx (x.val : ZMod q)).val, ZMod.val_lt _⟩

/-- Every `polyGraphSet` has exact cardinality `ℓ`. -/
theorem card_polyGraphSet (q ℓ a : Nat) (hℓ : ℓ ≤ q) (hq : 0 < q) (idx : Fin (q ^ (a + 1))) :
    (polyGraphSet q ℓ a hℓ hq idx).card = ℓ := by
  unfold polyGraphSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro x₁ x₂ h
    have hx := (pairToFinSq_injective h).1
    exact Fin.ext (congrArg (fun x : Fin q => x.val) hx)

/-- Formal `Polynomial (ZMod q)` corresponding to index `idx : Fin (q ^ (a + 1))`. -/
noncomputable def toZModPoly (q a : Nat) (idx : Fin (q ^ (a + 1))) : Polynomial (ZMod q) :=
  ∑ k : Fin (a + 1), Polynomial.C (polyCoeff q a idx k) * Polynomial.X ^ k.val

/-- Evaluation of `toZModPoly q a idx` agrees pointwise with computable `evalPolyAt`. -/
theorem eval_toZModPoly (q a : Nat) (idx : Fin (q ^ (a + 1))) (x : ZMod q) :
    Polynomial.eval x (toZModPoly q a idx) = evalPolyAt q a idx x := by
  unfold toZModPoly evalPolyAt
  simp [Polynomial.eval_finsetSum]

/-- The `n`-th coefficient of `toZModPoly q a idx` equals `polyCoeff q a idx ⟨n, _⟩` for
`n < a + 1` and `0` otherwise. -/
theorem coeff_toZModPoly (q a : Nat) (idx : Fin (q ^ (a + 1))) (n : Nat) :
    (toZModPoly q a idx).coeff n =
      if hn : n < a + 1 then polyCoeff q a idx ⟨n, hn⟩ else 0 := by
  unfold toZModPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro k _ hk
      have hne : n ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · apply Finset.sum_eq_zero
    intro k _
    have hne : n ≠ k.val := by omega
    simp [hne]

/-- `toZModPoly q a idx` has degree at most `a`. -/
theorem natDegree_toZModPoly_le (q a : Nat) (idx : Fin (q ^ (a + 1))) :
    (toZModPoly q a idx).natDegree ≤ a := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_toZModPoly]
  have hnot : ¬ n < a + 1 := by omega
  simp [hnot]

/-- Distinct indices yield distinct `Polynomial (ZMod q)`s. -/
theorem toZModPoly_ne_of_ne {q a : Nat} (hq : 0 < q) {i j : Fin (q ^ (a + 1))} (hij : i ≠ j) :
    toZModPoly q a i ≠ toZModPoly q a j := by
  intro heq
  apply hij
  apply polyCoeff_injective hq
  intro k
  have hc := congrArg (fun p : Polynomial (ZMod q) => p.coeff k.val) heq
  rw [coeff_toZModPoly, coeff_toZModPoly] at hc
  simpa [k.isLt] using hc

/-- Pairwise intersection bound for `polyGraphSet` via `Polynomial.card_roots` over the field
`ZMod q`: distinct degree-`≤ a` polynomials agree on at most `a` inputs in `ZMod q`. -/
theorem card_inter_polyGraphSet_le (q ℓ a : Nat) (hq : Nat.Prime q) (hℓ : ℓ ≤ q)
    {i j : Fin (q ^ (a + 1))} (hij : i ≠ j) :
    (polyGraphSet q ℓ a hℓ hq.pos i ∩ polyGraphSet q ℓ a hℓ hq.pos j).card ≤ a := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  let P : Polynomial (ZMod q) := toZModPoly q a i - toZModPoly q a j
  have hP_ne : P ≠ 0 := sub_ne_zero.mpr (toZModPoly_ne_of_ne hq.pos hij)
  have hP_deg : P.natDegree ≤ a :=
    le_trans (Polynomial.natDegree_sub_le _ _)
      (max_le (natDegree_toZModPoly_le q a i) (natDegree_toZModPoly_le q a j))
  let proj : Fin (q * q) → ZMod q := fun u => (u.val / q : Nat)
  let interSet := polyGraphSet q ℓ a hℓ hq.pos i ∩ polyGraphSet q ℓ a hℓ hq.pos j
  have hmaps : ∀ u ∈ interSet, proj u ∈ P.roots.toFinset := by
    intro u hu
    obtain ⟨hui, huj⟩ := Finset.mem_inter.mp hu
    unfold polyGraphSet at hui huj
    obtain ⟨xi, _, hxi⟩ := Finset.mem_image.mp hui
    obtain ⟨xj, _, hxj⟩ := Finset.mem_image.mp huj
    have hpair : pairToFinSq ⟨xi.val, lt_of_lt_of_le xi.isLt hℓ⟩
        ⟨(evalPolyAt q a i (xi.val : ZMod q)).val, ZMod.val_lt _⟩ =
        pairToFinSq ⟨xj.val, lt_of_lt_of_le xj.isLt hℓ⟩
        ⟨(evalPolyAt q a j (xj.val : ZMod q)).val, ZMod.val_lt _⟩ := by
      rw [hxi, hxj]
    obtain ⟨hx_eq, hy_eq⟩ := pairToFinSq_injective hpair
    have hxi_xj : xi.val = xj.val := congrArg (fun x : Fin q => x.val) hx_eq
    have hy_val : (evalPolyAt q a i (xi.val : ZMod q)).val =
        (evalPolyAt q a j (xj.val : ZMod q)).val := congrArg (fun x : Fin q => x.val) hy_eq
    have heval_eq : evalPolyAt q a i (xi.val : ZMod q) = evalPolyAt q a j (xi.val : ZMod q) := by
      rw [← hxi_xj] at hy_val
      exact ZMod.val_injective q hy_val
    have hproj : proj u = (xi.val : ZMod q) := by
      dsimp only [proj]
      rw [← hxi, pairToFinSq_div]
    rw [hproj, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    dsimp only [P]
    rw [Polynomial.eval_sub, eval_toZModPoly, eval_toZModPoly, heval_eq, sub_self]
  have hinj : Set.InjOn proj (interSet : Set (Fin (q * q))) := by
    intro u₁ hu₁ u₂ hu₂ hproj_eq
    have hui₁ := (Finset.mem_inter.mp hu₁).1
    have hui₂ := (Finset.mem_inter.mp hu₂).1
    unfold polyGraphSet at hui₁ hui₂
    obtain ⟨x₁, _, hx₁⟩ := Finset.mem_image.mp hui₁
    obtain ⟨x₂, _, hx₂⟩ := Finset.mem_image.mp hui₂
    have hp₁ : proj u₁ = (x₁.val : ZMod q) := by
      dsimp only [proj]; rw [← hx₁, pairToFinSq_div]
    have hp₂ : proj u₂ = (x₂.val : ZMod q) := by
      dsimp only [proj]; rw [← hx₂, pairToFinSq_div]
    rw [hp₁, hp₂] at hproj_eq
    have hv := congrArg ZMod.val hproj_eq
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (lt_of_lt_of_le x₁.isLt hℓ),
      Nat.mod_eq_of_lt (lt_of_lt_of_le x₂.isLt hℓ)] at hv
    have hx12 : x₁ = x₂ := Fin.ext hv
    rw [← hx₁, ← hx₂, hx12]
  calc interSet.card
      = (interSet.image proj).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ P.roots.toFinset.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
    _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
    _ ≤ P.natDegree := Polynomial.card_roots' P
    _ ≤ a := hP_deg

/-- Explicit computable **Algebraic Polynomial-Graph Design** (`polyDesign`): for prime `q`,
block size `ℓ ≤ q`, and overlap `a`, produces `q ^ (a + 1)` subsets of `Fin (q * q)` of exact
size `ℓ` with pairwise overlap at most `a`. -/
def polyDesign (q ℓ a : Nat) (hq : Nat.Prime q) (hℓ : ℓ ≤ q) :
    NisanDesign (q ^ (a + 1)) (q * q) ℓ a where
  sets := polyGraphSet q ℓ a hℓ hq.pos
  card_eq := card_polyGraphSet q ℓ a hℓ hq.pos
  inter_le _ _ hij := card_inter_polyGraphSet_le q ℓ a hq hℓ hij

/-- Full-evaluation specialization `ℓ = q` of `polyDesign`: `q ^ (a + 1)` subsets of size `q`
inside `Fin (q * q)` with pairwise overlap at most `a`. -/
def polyDesignFull (q a : Nat) (hq : Nat.Prime q) :
    NisanDesign (q ^ (a + 1)) (q * q) q a :=
  polyDesign q q a hq le_rfl

end PolyDesign

/-! ## Section 3: Parity, Restriction, Seed Merging, and `nisanAC0PRG` -/

section ParityAndPRG

/-- Boolean sign character `boolSign false = 1`, `boolSign true = -1` in `ℤ`. -/
def boolSign (b : Bool) : Int :=
  if b then -1 else 1

/-- `boolSign` converts Boolean `xor` to multiplication in `ℤ`. -/
@[simp] theorem boolSign_xor (a b : Bool) : boolSign (xor a b) = boolSign a * boolSign b := by
  cases a <;> cases b <;> rfl

/-- Negating a Boolean negates its `boolSign`. -/
@[simp] theorem boolSign_not (a : Bool) : boolSign (!a) = -boolSign a := by
  cases a <;> rfl

/-- `boolSign b * boolSign b = 1`. -/
@[simp] theorem boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> rfl

/-- `|boolSign b| = 1`. -/
@[simp] theorem abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> decide

/-- `boolSign` is injective. -/
theorem boolSign_injective {a b : Bool} (h : boolSign a = boolSign b) : a = b := by
  cases a <;> cases b <;> simp [boolSign] at h ⊢

/-- Parity of a list of Booleans (`xor`-fold starting from `false`). -/
def parityList (xs : List Bool) : Bool :=
  xs.foldl xor false

private theorem foldl_xor_init (init : Bool) (xs : List Bool) :
    xs.foldl xor init = xor init (parityList xs) := by
  induction xs generalizing init with
  | nil => simp [parityList]
  | cons b bs ih =>
      simp only [parityList, List.foldl_cons, Bool.false_xor] at ih ⊢
      rw [ih (xor init b), ih b, Bool.xor_assoc]

/-- Empty list has `false` parity. -/
@[simp] theorem parityList_nil : parityList [] = false := rfl

/-- Cons lemma for `parityList`. -/
@[simp] theorem parityList_cons (b : Bool) (xs : List Bool) :
    parityList (b :: xs) = xor b (parityList xs) := by
  simp only [parityList, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init b xs

/-- Append lemma for `parityList`. -/
theorem parityList_append (xs ys : List Bool) :
    parityList (xs ++ ys) = xor (parityList xs) (parityList ys) := by
  induction xs with
  | nil => simp
  | cons b xs ih => simp [ih]

/-- Sign of `parityList` equals the list product of `boolSign`. -/
theorem boolSign_parityList (xs : List Bool) :
    boolSign (parityList xs) = (xs.map boolSign).prod := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [ih]

/-- Exact sorted list of elements of a `Finset (Fin t)` in ascending index order. -/
def finsetElems {t : Nat} (S : Finset (Fin t)) : List (Fin t) :=
  (List.finRange t).filter (fun p => decide (p ∈ S))

/-- `finsetElems S` is duplicate-free. -/
theorem finsetElems_nodup {t : Nat} (S : Finset (Fin t)) : (finsetElems S).Nodup :=
  (List.nodup_finRange t).filter _

/-- Membership in `finsetElems S` coincides with membership in `S`. -/
@[simp] theorem mem_finsetElems {t : Nat} {S : Finset (Fin t)} {p : Fin t} :
    p ∈ finsetElems S ↔ p ∈ S := by
  simp [finsetElems]

/-- `finsetElems S` has exact length `S.card`. -/
theorem finsetElems_length {t : Nat} (S : Finset (Fin t)) : (finsetElems S).length = S.card := by
  have h : (finsetElems S).toFinset = S := by
    ext p; simp [mem_finsetElems]
  conv_rhs => rw [← h]
  exact (List.toFinset_card_of_nodup (finsetElems_nodup S)).symm

/-- Computable Boolean parity of a vector `x : Fin n → Bool`. -/
def parityVec {n : Nat} (x : Fin n → Bool) : Bool :=
  parityList ((List.finRange n).map x)

/-- Computable Boolean parity of the bits of `z : Fin t → Bool` indexed by `S : Finset (Fin t)`. -/
def parityOnSet {t : Nat} (S : Finset (Fin t)) (z : Fin t → Bool) : Bool :=
  parityList ((finsetElems S).map z)

/-- `boolSign (parityOnSet S z)` equals the order-independent product `∏ p ∈ S, boolSign (z p)`. -/
theorem boolSign_parityOnSet {t : Nat} (S : Finset (Fin t)) (z : Fin t → Bool) :
    boolSign (parityOnSet S z) = ∏ p ∈ S, boolSign (z p) := by
  unfold parityOnSet
  rw [boolSign_parityList, List.map_map]
  have hnd := finsetElems_nodup S
  have hto : (finsetElems S).toFinset = S := by ext p; simp [mem_finsetElems]
  conv_rhs => rw [← hto]
  have hprod : ∀ (l : List (Fin t)), l.Nodup →
      (l.map (boolSign ∘ z)).prod = ∏ p ∈ l.toFinset, boolSign (z p) := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
        intro hl
        obtain ⟨ha, hl'⟩ := List.nodup_cons.mp hl
        have ha' : a ∉ l.toFinset := by simpa using ha
        rw [List.map_cons, List.prod_cons, List.toFinset_cons, Finset.prod_insert ha', ih hl']
        rfl
  exact hprod (finsetElems S) hnd

/-- `boolSign (parityVec x)` equals `∏ i : Fin n, boolSign (x i)`. -/
theorem boolSign_parityVec {n : Nat} (x : Fin n → Bool) :
    boolSign (parityVec x) = ∏ i : Fin n, boolSign (x i) := by
  have heq : parityVec x = parityOnSet Finset.univ x := by
    unfold parityVec parityOnSet finsetElems
    have hfilt : (List.finRange n).filter (fun p => decide (p ∈ (Finset.univ : Finset (Fin n)))) =
        List.finRange n := by
      simp
    rw [hfilt]
  rw [heq, boolSign_parityOnSet]

/-- Parity on the empty set is `false`. -/
@[simp] theorem parityOnSet_empty {t : Nat} (z : Fin t → Bool) :
    parityOnSet (∅ : Finset (Fin t)) z = false := by
  apply boolSign_injective
  rw [boolSign_parityOnSet]
  simp [boolSign]

/-- Parity on a singleton set `{p}` is `z p`. -/
@[simp] theorem parityOnSet_singleton {t : Nat} (p : Fin t) (z : Fin t → Bool) :
    parityOnSet ({p} : Finset (Fin t)) z = z p := by
  apply boolSign_injective
  rw [boolSign_parityOnSet]
  simp

/-- Parity on a disjoint union splits into `xor` of parities. -/
theorem parityOnSet_union_disjoint {t : Nat} {A B : Finset (Fin t)} (hdisj : Disjoint A B)
    (z : Fin t → Bool) :
    parityOnSet (A ∪ B) z = xor (parityOnSet A z) (parityOnSet B z) := by
  apply boolSign_injective
  rw [boolSign_xor, boolSign_parityOnSet, boolSign_parityOnSet, boolSign_parityOnSet,
    Finset.prod_union hdisj]

/-- Splitting `parityOnSet S z` across `S ∩ T` and `S \ T`. -/
theorem parityOnSet_inter_sdiff {t : Nat} (S T : Finset (Fin t)) (z : Fin t → Bool) :
    parityOnSet S z = xor (parityOnSet (S ∩ T) z) (parityOnSet (S \ T) z) := by
  have hdisj : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hunion : (S ∩ T) ∪ (S \ T) = S := by
    rw [Finset.union_comm]; exact Finset.sdiff_union_inter S T
  conv_lhs => rw [← hunion]
  exact parityOnSet_union_disjoint hdisj z

/-- Parity on `symmDiff A B` equals the `xor` of parities on `A` and `B`. -/
theorem parityOnSet_symmDiff {t : Nat} (A B : Finset (Fin t)) (z : Fin t → Bool) :
    parityOnSet (symmDiff A B) z = xor (parityOnSet A z) (parityOnSet B z) := by
  apply boolSign_injective
  rw [boolSign_xor, boolSign_parityOnSet, boolSign_parityOnSet, boolSign_parityOnSet]
  have hA : (A \ B) ∪ (A ∩ B) = A := Finset.sdiff_union_inter A B
  have hB : (B \ A) ∪ (A ∩ B) = B := by rw [Finset.inter_comm]; exact Finset.sdiff_union_inter B A
  have hdA : Disjoint (A \ B) (A ∩ B) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  have hdB : Disjoint (B \ A) (A ∩ B) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).1
  have hdAB : Disjoint (A \ B) (B \ A) :=
    Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hsym : symmDiff A B = (A \ B) ∪ (B \ A) := Finset.symmDiff_def A B
  have hprodA : ∏ x ∈ A, boolSign (z x) =
      (∏ x ∈ A \ B, boolSign (z x)) * (∏ x ∈ A ∩ B, boolSign (z x)) := by
    conv_lhs => rw [← hA]
    exact Finset.prod_union hdA
  have hprodB : ∏ x ∈ B, boolSign (z x) =
      (∏ x ∈ B \ A, boolSign (z x)) * (∏ x ∈ A ∩ B, boolSign (z x)) := by
    conv_lhs => rw [← hB]
    exact Finset.prod_union hdB
  rw [hsym, Finset.prod_union hdAB, hprodA, hprodB]
  have hsq : (∏ x ∈ A ∩ B, boolSign (z x)) * (∏ x ∈ A ∩ B, boolSign (z x)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun x _ => boolSign_mul_self (z x)
  calc
    (∏ x ∈ A \ B, boolSign (z x)) * (∏ x ∈ B \ A, boolSign (z x))
        = (∏ x ∈ A \ B, boolSign (z x)) * (∏ x ∈ B \ A, boolSign (z x)) *
            ((∏ x ∈ A ∩ B, boolSign (z x)) * (∏ x ∈ A ∩ B, boolSign (z x))) := by
          rw [hsq, mul_one]
    _ = ((∏ x ∈ A \ B, boolSign (z x)) * (∏ x ∈ A ∩ B, boolSign (z x))) *
          ((∏ x ∈ B \ A, boolSign (z x)) * (∏ x ∈ A ∩ B, boolSign (z x))) := by ring

/-- Flipping coordinate `v ∈ S` negates `parityOnSet S z`. -/
theorem parityOnSet_update_not {t : Nat} {S : Finset (Fin t)} {v : Fin t} (hv : v ∈ S)
    (z : Fin t → Bool) :
    parityOnSet S (Function.update z v (!(z v))) = !(parityOnSet S z) := by
  apply boolSign_injective
  rw [boolSign_not, boolSign_parityOnSet, boolSign_parityOnSet,
    ← Finset.mul_prod_erase S _ hv, ← Finset.mul_prod_erase S _ hv]
  have hrest : ∏ p ∈ S.erase v, boolSign (Function.update z v (!(z v)) p) =
      ∏ p ∈ S.erase v, boolSign (z p) := by
    apply Finset.prod_congr rfl
    intro p hp
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hp)]
  rw [hrest, Function.update_self, boolSign_not]
  ring

/-- Restricted sub-vector `z|_{S}` of length `ℓ` reading the elements of `S` in ascending `Fin t`
order (padding with `false` beyond `S.card`). -/
def restrictBit {t ℓ : Nat} (S : Finset (Fin t)) (z : Fin t → Bool) : Fin ℓ → Bool :=
  let elems := finsetElems S
  fun k =>
    match elems[k.val]? with
    | some p => z p
    | none => false

/-- When `S.card = ℓ`, `parityVec (restrictBit S z)` coincides with `parityOnSet S z`. -/
theorem parityVec_restrictBit {t ℓ : Nat} {S : Finset (Fin t)} (hS : S.card = ℓ)
    (z : Fin t → Bool) :
    parityVec (restrictBit (ℓ := ℓ) S z) = parityOnSet S z := by
  unfold parityVec parityOnSet
  congr 1
  have hlen : (finsetElems S).length = ℓ := by rw [finsetElems_length, hS]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [List.length_map, List.length_finRange] at hi1
    simp only [List.getElem_map, List.getElem_finRange, restrictBit, Fin.val_cast]
    have hi' : i < (finsetElems S).length := by omega
    rw [List.getElem?_eq_getElem hi']

/-- **Nisan (`1991`) `PARITY`-Instantiated Pseudorandom Generator (`nisanAC0PRG`):**
Given a design `D : NisanDesign m t ℓ a`, maps a `t`-bit seed `z` to the `m`-bit string whose
`i`-th output bit is `PARITY_ℓ (z|_{D.sets i})`. -/
def nisanAC0PRG {m t ℓ a : Nat} (D : NisanDesign m t ℓ a) (z : Fin t → Bool) : Fin m → Bool :=
  fun i => parityVec (restrictBit (ℓ := ℓ) (D.sets i) z)

/-- Pointwise characterization of `nisanAC0PRG` via order-independent `parityOnSet`. -/
theorem nisanAC0PRG_eq_parityOnSet {m t ℓ a : Nat} (D : NisanDesign m t ℓ a)
    (z : Fin t → Bool) (i : Fin m) :
    nisanAC0PRG D z i = parityOnSet (D.sets i) z :=
  parityVec_restrictBit (D.card_eq i) z

/-- Position of `p` in `l : List α` (choice-free `Option Nat`). -/
def listIndexOf {α : Type} [DecidableEq α] : List α → α → Option Nat
  | [], _ => none
  | a :: as, p =>
      if a = p then some 0
      else (listIndexOf as p).map Nat.succ

/-- If `l[k]? = some p` and `l.Nodup`, then `listIndexOf l p = some k`. -/
theorem listIndexOf_getElem {α : Type} [DecidableEq α] :
    ∀ (l : List α), l.Nodup → ∀ (k : Nat) (hk : k < l.length),
      listIndexOf l l[k] = some k
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | a :: as, hnd, 0, _ => by simp [listIndexOf]
  | a :: as, hnd, k + 1, hk => by
      obtain ⟨ha, has⟩ := List.nodup_cons.mp hnd
      have hlt : k < as.length := Nat.lt_of_succ_lt_succ hk
      have hne : a ≠ as[k] := fun h => ha (h ▸ List.getElem_mem hlt)
      simp only [List.getElem_cons_succ, listIndexOf, hne, ↓reduceIte]
      rw [listIndexOf_getElem as has k hlt]
      rfl

/-- If `listIndexOf l p = some k`, then `l[k]? = some p`. -/
theorem getElem?_of_listIndexOf {α : Type} [DecidableEq α] :
    ∀ (l : List α) (p : α) (k : Nat), listIndexOf l p = some k → l[k]? = some p
  | [], _, _, h => by simp [listIndexOf] at h
  | a :: as, p, k, h => by
      unfold listIndexOf at h
      split_ifs at h with hap
      · subst hap
        have hk : k = 0 := (Option.some.inj h).symm
        subst hk; rfl
      · cases hsub : listIndexOf as p with
        | none => rw [hsub] at h; simp at h
        | some j =>
            rw [hsub] at h
            have hk : k = j + 1 := (Option.some.inj h).symm
            subst hk
            simpa using getElem?_of_listIndexOf as p j hsub

/-- If `listIndexOf l p = none`, then `p ∉ l`. -/
theorem not_mem_of_listIndexOf_none {α : Type} [DecidableEq α] :
    ∀ (l : List α) (p : α), listIndexOf l p = none → p ∉ l
  | [], _, _ => by simp
  | a :: as, p, h => by
      unfold listIndexOf at h
      by_cases hap : a = p
      · simp [hap] at h
      · simp only [hap, ↓reduceIte] at h
        have hsub : listIndexOf as p = none := by
          cases hrec : listIndexOf as p with
          | none => rfl
          | some j => rw [hrec] at h; simp at h
        intro hmem
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hap rfl
        · exact not_mem_of_listIndexOf_none as p hsub hmem'

/-- If `p ∉ l`, then `listIndexOf l p = none`. -/
theorem listIndexOf_eq_none_of_not_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (p : α), p ∉ l → listIndexOf l p = none
  | [], _, _ => rfl
  | a :: as, p, h => by
      have hne : a ≠ p := fun heq => h (heq ▸ List.mem_cons_self)
      have hnot : p ∉ as := fun hm => h (List.mem_cons_of_mem a hm)
      simp [listIndexOf, hne, listIndexOf_eq_none_of_not_mem as p hnot]

/-- Merge an inner assignment `x : Fin ℓ → Bool` on the coordinates of `S : Finset (Fin t)` with
an outer seed `z_out : Fin t → Bool` on the complement `Sᶜ`. -/
def mergeSeed {t ℓ : Nat} (S : Finset (Fin t)) (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    Fin t → Bool :=
  fun p =>
    match listIndexOf (finsetElems S) p with
    | some k => if hk : k < ℓ then x ⟨k, hk⟩ else z_out p
    | none => z_out p

/-- Outside `S`, `mergeSeed S z_out x` agrees with `z_out`. -/
theorem mergeSeed_of_not_mem {t ℓ : Nat} {S : Finset (Fin t)} (z_out : Fin t → Bool)
    (x : Fin ℓ → Bool) {p : Fin t} (hp : p ∉ S) :
    mergeSeed S z_out x p = z_out p := by
  have hnot : p ∉ finsetElems S := by simpa [mem_finsetElems] using hp
  simp [mergeSeed, listIndexOf_eq_none_of_not_mem _ _ hnot]

/-- Restricting `mergeSeed S z_out x` back to `S` recovers `x` when `S.card = ℓ`. -/
theorem restrictBit_mergeSeed {t ℓ : Nat} {S : Finset (Fin t)} (hS : S.card = ℓ)
    (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    restrictBit S (mergeSeed S z_out x) = x := by
  funext k
  have hlen : (finsetElems S).length = ℓ := by rw [finsetElems_length, hS]
  have hk : k.val < (finsetElems S).length := by omega
  simp only [restrictBit, List.getElem?_eq_getElem hk, mergeSeed]
  rw [listIndexOf_getElem (finsetElems S) (finsetElems_nodup S) k.val hk]
  simp [k.isLt]

/-- Merging `z_out` with `restrictBit S z` on `S` and swapping with `restrictBit S z_out` is an
involution on `(Fin t → Bool) × (Fin ℓ → Bool)`. -/
theorem mergeSeed_restrictBit_inv {t ℓ : Nat} {S : Finset (Fin t)} (hS : S.card = ℓ)
    (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    mergeSeed S (mergeSeed S z_out x) (restrictBit (ℓ := ℓ) S z_out) = z_out := by
  funext p
  have hlen : (finsetElems S).length = ℓ := by rw [finsetElems_length, hS]
  dsimp only [mergeSeed]
  cases hidx : listIndexOf (finsetElems S) p with
  | none => rfl
  | some k =>
      have hget := getElem?_of_listIndexOf (finsetElems S) p k hidx
      have hk : k < ℓ := by
        have hlt : k < (finsetElems S).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        omega
      simp only [hk, ↓reduceDIte, restrictBit, hget]

/-- `parityOnSet S (mergeSeed S z_out x) = parityVec x` when `S.card = ℓ`. -/
theorem parityOnSet_mergeSeed {t ℓ : Nat} {S : Finset (Fin t)} (hS : S.card = ℓ)
    (z_out : Fin t → Bool) (x : Fin ℓ → Bool) :
    parityOnSet S (mergeSeed S z_out x) = parityVec x := by
  rw [← parityVec_restrictBit hS, restrictBit_mergeSeed hS]

end ParityAndPRG

/-! ## Section 4: Exact Finite Probabilities, Hybrid Distributions, and Yao Next-Bit Predictor -/

section HybridsAndYao

/-- Exact uniform probability of Boolean event `E : (Fin n → Bool) → Bool` over `{0, 1}^n`. -/
def unifProb {n : Nat} (E : (Fin n → Bool) → Bool) : ℚ :=
  ((Finset.univ.filter (fun x : Fin n → Bool => E x = true)).card : ℚ) / (2 ^ n : ℚ)

/-- Exact probability that `E (G z) = true` for uniform seed `z : Fin t → Bool`. -/
def genProb {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool) : ℚ :=
  ((Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card : ℚ) / (2 ^ t : ℚ)

/-- Exact distinguishing advantage `|Pr[E(G(U_t))] - Pr[E(U_m)]|`. -/
def distAdv {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool) : ℚ :=
  |genProb G E - unifProb E|

/-- `unifProb` is nonnegative. -/
theorem unifProb_nonneg {n : Nat} (E : (Fin n → Bool) → Bool) : 0 ≤ unifProb E := by
  unfold unifProb; positivity

/-- `unifProb` is at most `1`. -/
theorem unifProb_le_one {n : Nat} (E : (Fin n → Bool) → Bool) : unifProb E ≤ 1 := by
  unfold unifProb
  have hcard : (Finset.univ.filter (fun x : Fin n → Bool => E x = true)).card ≤ 2 ^ n := by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n → Bool)).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ n := by simp
  have hpos : (0 : ℚ) < (2 ^ n : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

/-- `genProb` is nonnegative. -/
theorem genProb_nonneg {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) : 0 ≤ genProb G E := by
  unfold genProb; positivity

/-- `genProb` is at most `1`. -/
theorem genProb_le_one {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) : genProb G E ≤ 1 := by
  unfold genProb
  have hcard : (Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card ≤ 2 ^ t := by
    calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin t → Bool)).card :=
          Finset.card_filter_le _ _
      _ = 2 ^ t := by simp
  have hpos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  rw [div_le_one hpos]
  exact_mod_cast hcard

private theorem card_filter_true_add_false {α : Type} [Fintype α] [DecidableEq α] (P : α → Bool) :
    (Finset.univ.filter (fun x : α => P x = true)).card +
      (Finset.univ.filter (fun x : α => P x = false)).card = Fintype.card α := by
  have hdisj : Disjoint (Finset.univ.filter (fun x : α => P x = true))
      (Finset.univ.filter (fun x : α => P x = false)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have h1' := (Finset.mem_filter.mp h1).2
    have h2' := (Finset.mem_filter.mp h2).2
    rw [h1'] at h2'; cases h2'
  have hunion : Finset.univ.filter (fun x : α => P x = true) ∪
      Finset.univ.filter (fun x : α => P x = false) = Finset.univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases P x <;> simp
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

/-- `unifProb` of a negated event is `1 - unifProb E`. -/
theorem unifProb_not {n : Nat} (E : (Fin n → Bool) → Bool) :
    unifProb (fun x => !E x) = 1 - unifProb E := by
  unfold unifProb
  have hadd : (Finset.univ.filter (fun x : Fin n → Bool => (!E x) = true)).card +
      (Finset.univ.filter (fun x : Fin n → Bool => E x = true)).card = 2 ^ n := by
    have h1 := card_filter_true_add_false E
    have heq : Finset.univ.filter (fun x : Fin n → Bool => (!E x) = true) =
        Finset.univ.filter (fun x : Fin n → Bool => E x = false) := by
      ext x; simp
    rw [heq]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    omega
  have hq : ((Finset.univ.filter (fun x : Fin n → Bool => (!E x) = true)).card : ℚ) +
      ((Finset.univ.filter (fun x : Fin n → Bool => E x = true)).card : ℚ) = (2 ^ n : ℚ) := by
    exact_mod_cast hadd
  have hne : (2 ^ n : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- `genProb` of a negated event is `1 - genProb G E`. -/
theorem genProb_not {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) :
    genProb G (fun y => !E y) = 1 - genProb G E := by
  unfold genProb
  have hadd : (Finset.univ.filter (fun z : Fin t → Bool => (!E (G z)) = true)).card +
      (Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card = 2 ^ t := by
    have h1 := card_filter_true_add_false (fun z : Fin t → Bool => E (G z))
    have heq : Finset.univ.filter (fun z : Fin t → Bool => (!E (G z)) = true) =
        Finset.univ.filter (fun z : Fin t → Bool => E (G z) = false) := by
      ext z; simp
    rw [heq]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    omega
  have hq : ((Finset.univ.filter (fun z : Fin t → Bool => (!E (G z)) = true)).card : ℚ) +
      ((Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card : ℚ) = (2 ^ t : ℚ) := by
    exact_mod_cast hadd
  have hne : (2 ^ t : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Uniform parity of any nonempty subset `S ⊆ Fin n` is balanced (`unifProb = 1 / 2`). -/
theorem unifProb_parityOnSet_eq_half {n : Nat} {S : Finset (Fin n)} (hS : S.Nonempty) :
    unifProb (fun x => parityOnSet S x) = (1 : ℚ) / 2 := by
  obtain ⟨v, hv⟩ := hS
  have hcard_eq : (Finset.univ.filter (fun x : Fin n → Bool => parityOnSet S x = true)).card =
      (Finset.univ.filter (fun x : Fin n → Bool => parityOnSet S x = false)).card := by
    refine Finset.card_bij (fun x _ => Function.update x v (!(x v))) ?_ ?_ ?_
    · intro x hx
      have hxt := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, by rw [parityOnSet_update_not hv, hxt]; rfl⟩
    · intro x₁ _ x₂ _ heq
      funext j
      by_cases hj : j = v
      · rw [hj]
        have hv1 := congrFun heq v
        simp only [Function.update_self] at hv1
        cases hx1 : x₁ v <;> cases hx2 : x₂ v <;> simp [hx1, hx2] at hv1 ⊢
      · have hj1 := congrFun heq j
        simpa [Function.update_of_ne hj] using hj1
    · intro y hy
      have hyf := (Finset.mem_filter.mp hy).2
      refine ⟨Function.update y v (!(y v)), ?_, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [parityOnSet_update_not hv, hyf]; rfl⟩
      · funext j
        by_cases hj : j = v
        · subst hj; simp
        · simp [Function.update_of_ne hj]
  have hsum : (Finset.univ.filter (fun x : Fin n → Bool => parityOnSet S x = true)).card +
      (Finset.univ.filter (fun x : Fin n → Bool => parityOnSet S x = false)).card = 2 ^ n := by
    have h1 := card_filter_true_add_false (fun x : Fin n → Bool => parityOnSet S x)
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h1
    exact h1
  unfold unifProb
  have h2 : 2 * ((Finset.univ.filter (fun x : Fin n → Bool => parityOnSet S x = true)).card : ℚ) =
      (2 ^ n : ℚ) := by
    have : 2 * (Finset.univ.filter (fun x : Fin n → Bool => parityOnSet S x = true)).card =
        2 ^ n := by omega
    exact_mod_cast this
  have hne : (2 ^ n : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- The `k`-th hybrid vector combining the first `k` output bits of `G z` with the suffix bits
`k, …, m - 1` of uniform `r : Fin m → Bool`. -/
def hybridVec {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat)
    (z : Fin t → Bool) (r : Fin m → Bool) : Fin m → Bool :=
  fun j => if j.val < k then G z j else r j

/-- Exact `ℚ`-valued probability mass function of the `k`-th hybrid distribution `H_k` on
`Fin m → Bool`. -/
def hybridDist {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat)
    (y : Fin m → Bool) : ℚ :=
  (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
      fun p => hybridVec G k p.1 p.2 = y).card : ℚ) / (2 ^ (t + m) : ℚ)

/-- Nonnegativity of `hybridDist`. -/
theorem hybridDist_nonneg {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat)
    (y : Fin m → Bool) : 0 ≤ hybridDist G k y := by
  unfold hybridDist; positivity

/-- Total probability mass of `hybridDist G k` equals `1`. -/
theorem hybridDist_sum_one {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat) :
    ∑ y : Fin m → Bool, hybridDist G k y = 1 := by
  unfold hybridDist
  rw [← Finset.sum_div]
  have hcard : ∑ y : Fin m → Bool,
      ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => hybridVec G k p.1 p.2 = y).card = 2 ^ (t + m) := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))))
      (t := (Finset.univ : Finset (Fin m → Bool)))
      (f := fun p => hybridVec G k p.1 p.2) (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    simp [pow_add]
  have hq : (∑ y : Fin m → Bool,
      (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => hybridVec G k p.1 p.2 = y).card : ℚ)) = (2 ^ (t + m) : ℚ) := by
    exact_mod_cast hcard
  rw [hq]
  have hne : (2 ^ (t + m) : ℚ) ≠ 0 := by positivity
  exact div_self hne

/-- Acceptance probability of event `E` under the `k`-th hybrid distribution `H_k`. -/
def hybridProb {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat)
    (E : (Fin m → Bool) → Bool) : ℚ :=
  ∑ y : Fin m → Bool, if E y = true then hybridDist G k y else 0

/-- Direct pair-counting formula for `hybridProb G k E`. -/
theorem hybridProb_eq_pairCount {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool)) (k : Nat)
    (E : (Fin m → Bool) → Bool) :
    hybridProb G k E =
      (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => E (hybridVec G k p.1 p.2) = true).card : ℚ) / (2 ^ (t + m) : ℚ) := by
  unfold hybridProb hybridDist
  have hfilt : ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => E y = true),
      (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => hybridVec G k p.1 p.2 = y).card : ℚ) / (2 ^ (t + m) : ℚ) =
      (∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => E y = true),
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => hybridVec G k p.1 p.2 = y).card : ℚ)) / (2 ^ (t + m) : ℚ) := by
    rw [Finset.sum_div]
  have hite : (∑ y : Fin m → Bool,
      if y ∈ Finset.univ.filter (fun y => E y = true) then
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => hybridVec G k p.1 p.2 = y).card : ℚ) / (2 ^ (t + m) : ℚ)
      else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => E y = true),
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => hybridVec G k p.1 p.2 = y).card : ℚ) / (2 ^ (t + m) : ℚ) := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hcongr : (∑ y : Fin m → Bool,
      if E y = true then
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => hybridVec G k p.1 p.2 = y).card : ℚ) / (2 ^ (t + m) : ℚ)
      else 0) =
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => E y = true),
        (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => hybridVec G k p.1 p.2 = y).card : ℚ) / (2 ^ (t + m) : ℚ) := by
    rw [← hite]
    apply Finset.sum_congr rfl
    intro y _; simp
  rw [hcongr, hfilt]
  congr 1
  have hnat : ∑ y ∈ Finset.univ.filter (fun y : Fin m → Bool => E y = true),
      ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => hybridVec G k p.1 p.2 = y).card =
      ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => E (hybridVec G k p.1 p.2) = true).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => E (hybridVec G k p.1 p.2) = true)
      (t := Finset.univ.filter (fun y : Fin m → Bool => E y = true))
      (f := fun p => hybridVec G k p.1 p.2)
      (fun p hp => by
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp)
    rw [hfib]
    apply Finset.sum_congr rfl
    intro y hy
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h ▸ (Finset.mem_filter.mp hy).2, h⟩
    · intro h; exact h.2
  exact_mod_cast hnat

/-- Hybrid `H_0` equals the uniform distribution `U_m`. -/
theorem hybridProb_zero {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) :
    hybridProb G 0 E = unifProb E := by
  rw [hybridProb_eq_pairCount]
  unfold unifProb
  have hvec : ∀ z r, hybridVec G 0 z r = r := fun _ _ => funext fun _ => by simp [hybridVec]
  have hcard : ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
      fun p => E (hybridVec G 0 p.1 p.2) = true).card =
      2 ^ t * (Finset.univ.filter (fun r : Fin m → Bool => E r = true)).card := by
    have heq : (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        (fun p => E (hybridVec G 0 p.1 p.2) = true) =
        (Finset.univ : Finset (Fin t → Bool)) ×ˢ
          (Finset.univ.filter (fun r : Fin m → Bool => E r = true)) := by
      ext ⟨z, r⟩; simp [hvec]
    rw [heq, Finset.card_product]
    simp
  rw [hcard, Nat.cast_mul, Nat.cast_pow, pow_add]
  have ht : (2 ^ t : ℚ) ≠ 0 := by positivity
  have hm : (2 ^ m : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [ht, hm]

/-- Hybrid `H_m` equals the generator distribution `G(U_t)`. -/
theorem hybridProb_full {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) :
    hybridProb G m E = genProb G E := by
  rw [hybridProb_eq_pairCount]
  unfold genProb
  have hvec : ∀ z r, hybridVec G m z r = G z := fun _ _ => funext fun j => by simp [hybridVec, j.isLt]
  have hcard : ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
      fun p => E (hybridVec G m p.1 p.2) = true).card =
      (Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)).card * 2 ^ m := by
    have heq : (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        (fun p => E (hybridVec G m p.1 p.2) = true) =
        (Finset.univ.filter (fun z : Fin t → Bool => E (G z) = true)) ×ˢ
          (Finset.univ : Finset (Fin m → Bool)) := by
      ext ⟨z, r⟩; simp [hvec]
    rw [heq, Finset.card_product]
    simp
  rw [hcard, Nat.cast_mul, Nat.cast_pow, pow_add]
  have ht : (2 ^ t : ℚ) ≠ 0 := by positivity
  have hm : (2 ^ m : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [ht, hm]

/-- Telescoping sum over `Fin m`. -/
theorem sum_fin_telescope (m : Nat) (f : Nat → ℚ) :
    ∑ i : Fin m, (f (i.val + 1) - f i.val) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      ring

/-- Exact telescoping hybrid decomposition of `genProb G E - unifProb E`. -/
theorem genProb_sub_unifProb_eq_sum_hybrid {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) :
    genProb G E - unifProb E =
      ∑ i : Fin m, (hybridProb G (i.val + 1) E - hybridProb G i.val E) := by
  rw [sum_fin_telescope m (fun k => hybridProb G k E), hybridProb_full, hybridProb_zero]

/-- Yao's next-bit predictor at index `i` with polarity `flip` and suffix `r`: evaluates `E` on
`(prefix_{< i}, r_{≥ i})`, XORs with `flip`, and outputs `r i` if `true` or `!(r i)` if `false`. -/
def nextBitPred {m : Nat} (E : (Fin m → Bool) → Bool) (flip : Bool) (i : Fin m)
    (r : Fin m → Bool) (pref : Fin m → Bool) : Bool :=
  let u : Fin m → Bool := fun j => if j.val < i.val then pref j else r j
  if xor (E u) flip then r i else !(r i)

/-- Exact identity relating one Yao hybrid step `H_{i+1} - H_i` to the next-bit prediction
accuracy averaged over `(z, r)`. -/
theorem yao_hybrid_step_eq {t m : Nat} (G : (Fin t → Bool) → (Fin m → Bool))
    (E : (Fin m → Bool) → Bool) (flip : Bool) (i : Fin m) :
    let E' : (Fin m → Bool) → Bool := fun y => xor (E y) flip
    (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i).card : ℚ) / (2 ^ (t + m) : ℚ) -
      (1 : ℚ) / 2 =
      hybridProb G (i.val + 1) E' - hybridProb G i.val E' := by
  intro E'
  rw [hybridProb_eq_pairCount, hybridProb_eq_pairCount]
  let flipI : (Fin t → Bool) × (Fin m → Bool) → (Fin t → Bool) × (Fin m → Bool) :=
    fun p => (p.1, Function.update p.2 i (!(p.2 i)))
  have hflip_inv : ∀ p, flipI (flipI p) = p := by
    intro ⟨z, r⟩
    refine Prod.ext rfl ?_
    funext j
    simp only [flipI]
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have hsum_int :
      (2 : ℤ) * ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i).card - (2 ^ (t + m) : ℤ) =
      (2 : ℤ) * (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => E' (hybridVec G (i.val + 1) p.1 p.2) = true).card : ℤ) -
      (2 : ℤ) * (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => E' (hybridVec G i.val p.1 p.2) = true).card : ℤ) := by
    have hcard_sum : ∀ (P : (Fin t → Bool) × (Fin m → Bool) → Bool),
        (((Finset.univ.filter (fun p => P p = true)).card : ℤ)) =
          ∑ p : (Fin t → Bool) × (Fin m → Bool), if P p = true then (1 : ℤ) else 0 := by
      intro P; simp [Finset.sum_boole]
    have hfilt_eq : (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        (fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i) =
        (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          (fun p => (nextBitPred E flip i p.2 (G p.1) == G p.1 i) = true) := by
      ext p; simp
    have hcard_univ : (2 ^ (t + m) : ℤ) =
        ∑ _p : (Fin t → Bool) × (Fin m → Bool), (1 : ℤ) := by
      simp [pow_add]
    rw [hfilt_eq, hcard_sum (fun p => nextBitPred E flip i p.2 (G p.1) == G p.1 i),
      hcard_sum (fun p => E' (hybridVec G (i.val + 1) p.1 p.2)),
      hcard_sum (fun p => E' (hybridVec G i.val p.1 p.2)),
      hcard_univ, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    have hpair : ∀ (f : (Fin t → Bool) × (Fin m → Bool) → ℤ),
        ∑ p, f (flipI p) = ∑ p, f p := by
      intro f
      refine Finset.sum_bij (fun p _ => flipI p) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by have := congrArg flipI h; rwa [hflip_inv, hflip_inv] at this)
        (fun b _ => ⟨flipI b, Finset.mem_univ _, hflip_inv b⟩) (fun _ _ => rfl)
    have hmain : ∀ (A B : (Fin t → Bool) × (Fin m → Bool) → ℤ),
        (∀ p, A p + A (flipI p) = B p + B (flipI p)) → ∑ p, A p = ∑ p, B p := by
      intro A B hAB
      have h2 : (2 : ℤ) * ∑ p, A p = (2 : ℤ) * ∑ p, B p := by
        have hA : (2 : ℤ) * ∑ p, A p = ∑ p, (A p + A (flipI p)) := by
          rw [Finset.sum_add_distrib, hpair A]; ring
        have hB : (2 : ℤ) * ∑ p, B p = ∑ p, (B p + B (flipI p)) := by
          rw [Finset.sum_add_distrib, hpair B]; ring
        rw [hA, hB]
        exact Finset.sum_congr rfl fun p _ => hAB p
      omega
    have hbool_id : ∀ (g b e1 e2 fl : Bool),
        ((2 : ℤ) * (if ((if xor e1 fl then b else !b) == g) = true then 1 else 0) - 1) +
        ((2 : ℤ) * (if ((if xor e2 fl then !b else b) == g) = true then 1 else 0) - 1) =
        ((2 : ℤ) * (if xor (if b == g then e1 else e2) fl = true then 1 else 0) -
          (2 : ℤ) * (if xor e1 fl = true then 1 else 0)) +
        ((2 : ℤ) * (if xor (if b == g then e1 else e2) fl = true then 1 else 0) -
          (2 : ℤ) * (if xor e2 fl = true then 1 else 0)) := by
      decide
    apply hmain
    intro ⟨z, r⟩
    have hv1 : hybridVec G (i.val + 1) z (Function.update r i (!(r i))) =
        hybridVec G (i.val + 1) z r := by
      funext j
      dsimp only [hybridVec]
      by_cases hj : j.val < i.val + 1
      · simp [hj]
      · have hne : j ≠ i := fun h => hj (by rw [h]; omega)
        simp [hj, Function.update_of_ne hne]
    have hv_match : E (hybridVec G (i.val + 1) z r) =
        if (r i == G z i) then E (hybridVec G i.val z r)
        else E (hybridVec G i.val z (Function.update r i (!(r i)))) := by
      by_cases hrg : r i = G z i
      · simp only [hrg, beq_self_eq_true, ↓reduceIte]
        congr 1; funext j; dsimp only [hybridVec]
        by_cases hj : j.val < i.val
        · have hj1 : j.val < i.val + 1 := by omega
          simp [hj, hj1]
        · by_cases hjeq : j.val = i.val
          · have hji : j = i := Fin.ext hjeq
            subst hji; simp [hrg]
          · have hj1 : ¬ j.val < i.val + 1 := by omega
            simp [hj, hj1]
      · have hbeq : (r i == G z i) = false := beq_false_of_ne hrg
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        congr 1; funext j; dsimp only [hybridVec]
        by_cases hj : j.val < i.val
        · have hj1 : j.val < i.val + 1 := by omega
          simp [hj, hj1]
        · by_cases hjeq : j.val = i.val
          · have hji : j = i := Fin.ext hjeq
            subst hji
            simp only [Nat.lt_add_one, ↓reduceIte, lt_self_iff_false, Function.update_self]
            cases h1 : r j <;> cases h2 : G z j <;> simp [h1, h2] at hrg ⊢
          · have hj1 : ¬ j.val < i.val + 1 := by omega
            have hne : j ≠ i := fun h => hjeq (congrArg Fin.val h)
            simp [hj, hj1, Function.update_of_ne hne]
    have hnb1 : nextBitPred E flip i r (G z) =
        if xor (E (hybridVec G i.val z r)) flip then r i else !(r i) := rfl
    have hnb2 : nextBitPred E flip i (Function.update r i (!(r i))) (G z) =
        if xor (E (hybridVec G i.val z (Function.update r i (!(r i))))) flip then
          !(r i) else r i := by
      simp only [nextBitPred, Function.update_self, Bool.not_not]; rfl
    simp only [flipI, E', hv1, hnb1, hnb2, hv_match]
    exact hbool_id (G z i) (r i) (E (hybridVec G i.val z r))
      (E (hybridVec G i.val z (Function.update r i (!(r i))))) flip
  have hq : (2 : ℚ) * (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i).card : ℚ) - (2 ^ (t + m) : ℚ) =
      (2 : ℚ) * (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => E' (hybridVec G (i.val + 1) p.1 p.2) = true).card : ℚ) -
      (2 : ℚ) * (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => E' (hybridVec G i.val p.1 p.2) = true).card : ℚ) := by
    exact_mod_cast hsum_int
  have hne : (2 ^ (t + m) : ℚ) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-- Averaging principle over a nonempty `Finset`: some element achieves at least the average. -/
theorem exists_mem_ge_avg {α : Type} {s : Finset α} (hs : s.Nonempty) (f : α → ℚ) :
    ∃ a ∈ s, (∑ x ∈ s, f x) ≤ (s.card : ℚ) * f a := by
  by_contra h
  push Not at h
  have hlt : ∑ x ∈ s, (s.card : ℚ) * f x < ∑ _x ∈ s, ∑ y ∈ s, f y :=
    Finset.sum_lt_sum_of_nonempty hs fun x hx => h x hx
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hlt
  exact lt_irrefl _ hlt

/-- **Yao (`1982`) Next-Bit Hybrid Averaging Theorem:**
If `E` distinguishes `G(U_t)` from `U_m` (`m ≥ 1`), then there exist an index `i : Fin m`,
polarity `flip : Bool`, and fixed suffix `r₀ : Fin m → Bool` such that `nextBitPred E flip i r₀`
predicts bit `i` of `G z` from bits `0, …, i - 1` with advantage at least `distAdv G E / m`. -/
theorem yao_hybrid_next_bit_predictor {t m : Nat} (hm : 1 ≤ m)
    (G : (Fin t → Bool) → (Fin m → Bool)) (E : (Fin m → Bool) → Bool) :
    ∃ (i : Fin m) (flip : Bool) (r₀ : Fin m → Bool),
      distAdv G E / (m : ℚ) ≤
        genProb G (fun y => nextBitPred E flip i r₀ y == y i) - (1 : ℚ) / 2 := by
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast hm
  -- Step 1: Choose `flip : Bool` so that `genProb G E' - unifProb E' = distAdv G E`.
  have hflip_exists : ∃ flip : Bool,
      let E' : (Fin m → Bool) → Bool := fun y => xor (E y) flip
      distAdv G E = genProb G E' - unifProb E' := by
    unfold distAdv
    by_cases hle : unifProb E ≤ genProb G E
    · refine ⟨false, ?_⟩
      dsimp only
      have hE : (fun y => xor (E y) false) = E := funext fun y => Bool.xor_false (E y)
      rw [hE, abs_of_nonneg (by linarith)]
    · refine ⟨true, ?_⟩
      dsimp only
      have hE : (fun y => xor (E y) true) = fun y => !E y := funext fun y => Bool.xor_true (E y)
      rw [hE, genProb_not, unifProb_not, abs_of_neg (by linarith)]
      ring
  obtain ⟨flip, hflip⟩ := hflip_exists
  dsimp only at hflip
  let E' : (Fin m → Bool) → Bool := fun y => xor (E y) flip
  -- Step 2: Telescope and pick the best hybrid index `i : Fin m`.
  have hne_fin : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := exists_mem_ge_avg hne_fin
    (fun i : Fin m => hybridProb G (i.val + 1) E' - hybridProb G i.val E')
  rw [← genProb_sub_unifProb_eq_sum_hybrid, ← hflip, Finset.card_univ, Fintype.card_fin] at hi
  -- Step 3: Convert hybrid step `i` to averaged next-bit prediction over `r`, and fix best `r₀`.
  have hy := yao_hybrid_step_eq G E flip i
  dsimp only at hy
  have hne_r : (Finset.univ : Finset (Fin m → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  let accOf : (Fin m → Bool) → ℚ := fun r =>
    genProb G (fun y => nextBitPred E flip i r y == y i)
  have havg_r : (∑ r : Fin m → Bool, accOf r) / (2 ^ m : ℚ) =
      (((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
        fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i).card : ℚ) / (2 ^ (t + m) : ℚ) := by
    have hnat : ∑ r : Fin m → Bool,
        (Finset.univ.filter (fun z : Fin t → Bool =>
          (nextBitPred E flip i r (G z) == G z i) = true)).card =
        ((Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset ((Fin t → Bool) × (Fin m → Bool))).filter
          fun p => nextBitPred E flip i p.2 (G p.1) = G p.1 i)
        (t := (Finset.univ : Finset (Fin m → Bool)))
        (f := Prod.snd) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro r _
      refine Finset.card_bij (fun z _ => (z, r)) ?_ ?_ ?_
      · intro z hz
        have hzt := (Finset.mem_filter.mp hz).2
        simp only [beq_iff_eq] at hzt
        simp [hzt]
      · intro z₁ _ z₂ _ h; exact (Prod.mk.inj h).1
      · intro ⟨z, r'⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨heq, rfl⟩
        exact ⟨z, by simp [heq], rfl⟩
    dsimp only [accOf, genProb]
    rw [← Finset.sum_div, div_div, ← pow_add]
    congr 1
    exact_mod_cast hnat
  obtain ⟨r₀, _, hr₀⟩ := exists_mem_ge_avg hne_r accOf
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hr₀
  have h2m_pos : (0 : ℚ) < (2 ^ m : ℚ) := by positivity
  have hr₀_ge : (∑ r : Fin m → Bool, accOf r) / (2 ^ m : ℚ) ≤ accOf r₀ := by
    rw [div_le_iff₀ h2m_pos]
    simpa [mul_comm] using hr₀
  refine ⟨i, flip, r₀, ?_⟩
  rw [div_le_iff₀ hm_pos]
  have hstep : distAdv G E ≤ (m : ℚ) * (accOf r₀ - 1 / 2) := by
    have h1 : hybridProb G (i.val + 1) E' - hybridProb G i.val E' ≤ accOf r₀ - 1 / 2 := by
      rw [← hy, ← havg_r]; linarith
    have h2 : (m : ℚ) * (hybridProb G (i.val + 1) E' - hybridProb G i.val E') ≤
        (m : ℚ) * (accOf r₀ - 1 / 2) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hm_pos)
    linarith
  linarith

/-- Averaging over outside-`S` bits `z_out`: for any `S : Finset (Fin t)` of size `ℓ` and any
predicate `Q : (Fin t → Bool) → Bool`, there exists `z_out : Fin t → Bool` such that the
conditional acceptance probability over `x : Fin ℓ → Bool` of `Q (mergeSeed S z_out x)` is at
least the unconditional probability over `z : Fin t → Bool` of `Q z`. -/
theorem exists_fixed_outside_ge_prob {t ℓ : Nat} {S : Finset (Fin t)} (hS : S.card = ℓ)
    (Q : (Fin t → Bool) → Bool) :
    ∃ z_out : Fin t → Bool,
      unifProb Q ≤ unifProb (fun x : Fin ℓ → Bool => Q (mergeSeed S z_out x)) := by
  let inv : (Fin t → Bool) × (Fin ℓ → Bool) → (Fin t → Bool) × (Fin ℓ → Bool) :=
    fun p => (mergeSeed S p.1 p.2, restrictBit S p.1)
  have hinv : ∀ p, inv (inv p) = p := by
    intro ⟨z, x⟩
    exact Prod.ext (mergeSeed_restrictBit_inv hS z x) (restrictBit_mergeSeed hS z x)
  have hnat : ∑ z_out : Fin t → Bool,
      (Finset.univ.filter (fun x : Fin ℓ → Bool => Q (mergeSeed S z_out x) = true)).card =
      2 ^ ℓ * (Finset.univ.filter (fun z : Fin t → Bool => Q z = true)).card := by
    have hlhs : ∑ z_out : Fin t → Bool,
        (Finset.univ.filter (fun x : Fin ℓ → Bool => Q (mergeSeed S z_out x) = true)).card =
        ((Finset.univ : Finset ((Fin t → Bool) × (Fin ℓ → Bool))).filter
          fun p => Q (inv p).1 = true).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset ((Fin t → Bool) × (Fin ℓ → Bool))).filter
          fun p => Q (inv p).1 = true)
        (t := (Finset.univ : Finset (Fin t → Bool)))
        (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      apply Finset.sum_congr rfl
      intro z _
      refine Finset.card_bij (fun x _ => (z, x)) ?_ ?_ ?_
      · intro x hx
        have hxt := (Finset.mem_filter.mp hx).2
        simp [inv, hxt]
      · intro x₁ _ x₂ _ h; exact (Prod.mk.inj h).2
      · intro ⟨z', x⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hqt, rfl⟩
        exact ⟨x, by simp [inv] at hqt; simp [hqt], rfl⟩
    have hbij : ((Finset.univ : Finset ((Fin t → Bool) × (Fin ℓ → Bool))).filter
        fun p => Q (inv p).1 = true).card =
        ((Finset.univ : Finset ((Fin t → Bool) × (Fin ℓ → Bool))).filter
          fun p => Q p.1 = true).card := by
      refine Finset.card_bij (fun p _ => inv p) ?_ ?_ ?_
      · intro p hp
        have hpt := (Finset.mem_filter.mp hp).2
        simp [hpt]
      · intro a _ b _ h
        have := congrArg inv h; rwa [hinv, hinv] at this
      · intro b hb
        have hbt := (Finset.mem_filter.mp hb).2
        exact ⟨inv b, by simp [hinv, hbt], hinv b⟩
    have hrhs : ((Finset.univ : Finset ((Fin t → Bool) × (Fin ℓ → Bool))).filter
        fun p => Q p.1 = true).card =
        2 ^ ℓ * (Finset.univ.filter (fun z : Fin t → Bool => Q z = true)).card := by
      have heq : (Finset.univ : Finset ((Fin t → Bool) × (Fin ℓ → Bool))).filter
          (fun p => Q p.1 = true) =
          (Finset.univ.filter (fun z : Fin t → Bool => Q z = true)) ×ˢ
            (Finset.univ : Finset (Fin ℓ → Bool)) := by
        ext ⟨z, x⟩; simp
      rw [heq, Finset.card_product]
      simp [mul_comm]
    rw [hlhs, hbij, hrhs]
  have hne : (Finset.univ : Finset (Fin t → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨z_out, _, hz⟩ := exists_mem_ge_avg hne
    (fun z => unifProb (fun x : Fin ℓ → Bool => Q (mergeSeed S z x)))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hz
  refine ⟨z_out, ?_⟩
  have hsum_q : ∑ z : Fin t → Bool, unifProb (fun x : Fin ℓ → Bool => Q (mergeSeed S z x)) =
      (2 ^ t : ℚ) * unifProb Q := by
    unfold unifProb
    rw [← Finset.sum_div]
    have hq : (∑ z : Fin t → Bool,
        ((Finset.univ.filter (fun x : Fin ℓ → Bool => Q (mergeSeed S z x) = true)).card : ℚ)) =
        (2 ^ ℓ : ℚ) * ((Finset.univ.filter (fun z : Fin t → Bool => Q z = true)).card : ℚ) := by
      exact_mod_cast hnat
    rw [hq]
    have h2l : (2 ^ ℓ : ℚ) ≠ 0 := by positivity
    have h2t : (2 ^ t : ℚ) ≠ 0 := by positivity
    field_simp [h2l, h2t]
  rw [hsum_q] at hz
  have h2t_pos : (0 : ℚ) < (2 ^ t : ℚ) := by positivity
  push_cast at hz
  exact le_of_mul_le_mul_left hz h2t_pos

end HybridsAndYao

end PNP.Nisan91AC0DesignCore

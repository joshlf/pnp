/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PolynomialCalculusPHPCore

/-!
# Razborov–IPS Partial-Injection Pigeon-Dance Reduction Over Arbitrary Fields

This module implements the partial-injection ("pigeon-dance") algebraic quotient space and
linear pseudo-reduction operator `R_d` over arbitrary fields `[Field F]`, following Razborov (1998)
and Impagliazzo–Pudlák–Sgall (1999).

## Main Results

1. **Partial Injections (`PartialInj m n`) and Quotient Module (`PartialInjPoly F m n`)**:
   - Finite-type encoding of partial injective maps `Fin m ⇀ Fin n` with cardinality `size`,
     domain `dom`, image `ran`, compatibility `CompatPair`, and insertion/erasure combinators.
   - `toPartialInjPoly : MvPolynomial (Fin (m * n)) R →ₗ[R] PartialInjPoly R m n`: linear quotient
     map modulo Boolean (`x_{i,j}^2 - x_{i,j}`), collision (`x_{i₁,j} x_{i₂,j}`), and
     functionality (`x_{i,j₁} x_{i,j₂}`) axioms, intertwining `X (i, j)` multiplication with
     `mulVar i j` and mapping degree-`≤ k` polynomials into `W_space k`.
   - Right-inverse `liftToMv : PartialInjPoly R m n →ₗ[R] MvPolynomial (Fin (m * n)) R`
     preserving degree upper bounds.
2. **Disjoint-Cube Spanning Theorem (`dual_cubes_mem_N`)**:
   - For every `r` and hole subset `H : Finset (Fin n)` with `2 * r ≤ H.card`, any functional on
     size-`r` partial injections into `H` orthogonal to all disjoint `r`-cubes lies in the
     pigeon-extension subspace `N_space F m n r H` over every field `F` (including characteristic `2`).
3. **Graded Submodules `W_space` and `M_space` (`W_space`, `M_space`, `mulVar_mem_M_space`)**:
   - Submodules `W_space F m n k` (support size `≤ k`) and `M_space F m n k` (pigeonhole-axiom
     ideal), monotonicity, `M_space_le_W_space`, and closure under `mulVar`.
     (`dual_kernel_orthog_cubes`, `M_space_inf_W_space`, and `pigeonDanceReduce` live in
     `PNP.RazborovPCPHPLowerBound`.)

## References and Provenance

This formalization draws inspiration from:
- `cslib-frontier` (`Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`,
  `Logics/Propositional/Algebraic/Nullstellensatz/*`, and
  `Logics/Propositional/Algebraic/PolynomialCalculus/*`),
- Søren Riis (`SR123/degree-profiles-linear-bounds`),
- `open-goat/pequalnp-proofs` (`L109`),
- Beame, Impagliazzo, Krajíček, Pitassi, and Pudlák (1996), *"Lower bounds on Hilbert's
  Nullstellensatz and propositional proofs"*, Proc. LMS 73(1), 1–26,
- Razborov (1998), *"Lower bounds for the polynomial calculus"*, Computational Complexity 7, 291–324,
- Impagliazzo, Pudlák, and Sgall (1999), *"Lower bounds for the polynomial calculus and the
  Gröbner basis algorithm"*, Computational Complexity 8, 127–144.
-/

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP

namespace PNP.PigeonDance

/-! ## Section 1: Partial Injections `PartialInj m n` -/

/-- Partial injection from `Fin m` pigeons to `Fin n` holes represented as a map
`Fin m → Option (Fin n)` that is injective on mapped pigeons. -/
@[ext]
structure PartialInj (m n : Nat) where
  /- Assignment of each pigeon to an optional hole. -/
  toFun : Fin m → Option (Fin n)
  /- Injectivity on assigned pigeons. -/
  inj : ∀ {i₁ i₂ : Fin m} {j : Fin n}, toFun i₁ = some j → toFun i₂ = some j → i₁ = i₂

instance (m n : Nat) : DecidableEq (PartialInj m n) :=
  fun a b => decidable_of_iff (∀ i : Fin m, a.toFun i = b.toFun i)
    ⟨fun h => PartialInj.ext (funext h), fun h i => congrArg (fun x => x.toFun i) h⟩

private def partialInjEquiv (m n : Nat) :
    PartialInj m n ≃
      { f : Fin m → Option (Fin n) // ∀ i₁ i₂ : Fin m, ∀ j : Fin n,
          f i₁ = some j → f i₂ = some j → i₁ = i₂ } where
  toFun π := ⟨π.toFun, fun _ _ _ h₁ h₂ => π.inj h₁ h₂⟩
  invFun s := ⟨s.1, fun h₁ h₂ => s.2 _ _ _ h₁ h₂⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (m n : Nat) : Fintype (PartialInj m n) :=
  Fintype.ofEquiv _ (partialInjEquiv m n).symm

namespace PartialInj

/-- Domain of assigned pigeons in `π`. -/
def dom {m n : Nat} (π : PartialInj m n) : Finset (Fin m) :=
  Finset.univ.filter fun i => (π.toFun i).isSome

/-- Image of assigned holes in `π`. -/
def ran {m n : Nat} (π : PartialInj m n) : Finset (Fin n) :=
  Finset.univ.filter fun j => ∃ i : Fin m, π.toFun i = some j

/-- Number of matched pigeon-hole pairs in `π`. -/
def size {m n : Nat} (π : PartialInj m n) : Nat :=
  π.dom.card

/-- Membership in `π.dom` characterizes `isSome (π.toFun i)`. -/
@[simp] theorem mem_dom {m n : Nat} (π : PartialInj m n) (i : Fin m) :
    i ∈ π.dom ↔ (π.toFun i).isSome := by
  simp [dom]

/-- Pigeon `i` lies in `π.dom` iff some hole `j` has `π.toFun i = some j`. -/
theorem mem_dom_iff_exists {m n : Nat} (π : PartialInj m n) (i : Fin m) :
    i ∈ π.dom ↔ ∃ j : Fin n, π.toFun i = some j := by
  simp [dom, Option.isSome_iff_exists]

/-- Hole `j` lies in `π.ran` iff some pigeon `i` has `π.toFun i = some j`. -/
@[simp] theorem mem_ran {m n : Nat} (π : PartialInj m n) (j : Fin n) :
    j ∈ π.ran ↔ ∃ i : Fin m, π.toFun i = some j := by
  simp [ran]

/-- Empty partial injection `∅`. -/
def empty (m n : Nat) : PartialInj m n where
  toFun := fun _ => none
  inj := fun h => by simp at h

/-- `empty m n` leaves every pigeon unassigned. -/
@[simp] theorem empty_toFun (m n : Nat) (i : Fin m) : (empty m n).toFun i = none := rfl

/-- Domain of `empty m n` is `∅`. -/
@[simp] theorem dom_empty (m n : Nat) : (empty m n).dom = ∅ := by
  ext i; simp [dom]

/-- Image of `empty m n` is `∅`. -/
@[simp] theorem ran_empty (m n : Nat) : (empty m n).ran = ∅ := by
  ext j; simp [ran]

/-- Size of `empty m n` is `0`. -/
@[simp] theorem size_empty (m n : Nat) : (empty m n).size = 0 := by
  simp [size]

/-- Singleton partial injection `{(i, j)}`. -/
def singleton {m n : Nat} (i : Fin m) (j : Fin n) : PartialInj m n where
  toFun := fun i' => if i' = i then some j else none
  inj := by
    intro i₁ i₂ j' h₁ h₂
    by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i <;> simp [h1, h2] at h₁ h₂
    exact h1.trans h2.symm

/-- Value of `(singleton i j).toFun` at pigeon `i'`. -/
@[simp] theorem singleton_toFun {m n : Nat} (i i' : Fin m) (j : Fin n) :
    (singleton i j).toFun i' = if i' = i then some j else none := rfl

/-- Compatibility of adding pair `(i, j)` to partial injection `π` (either already present or disjoint). -/
def CompatPair {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n) : Prop :=
  (π.toFun i = none ∨ π.toFun i = some j) ∧ (∀ i' : Fin m, π.toFun i' = some j → i' = i)

instance {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n) :
    Decidable (CompatPair π i j) := by
  unfold CompatPair
  infer_instance

/-- Characterization of `CompatPair π i j` in terms of absence of row or column conflicts. -/
theorem compatPair_iff_not_conflict {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n) :
    CompatPair π i j ↔ (∀ j' : Fin n, π.toFun i = some j' → j' = j) ∧
      (∀ i' : Fin m, π.toFun i' = some j → i' = i) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j' hj => ?_, h2⟩
    rcases h1 with hn | hs
    · rw [hn] at hj; simp at hj
    · rw [hs] at hj; exact (Option.some.inj hj).symm
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hpi : π.toFun i with
    | none => left; rfl
    | some j' => right; rw [h1 j' hpi]

/-- Adjoin a compatible pair `(i, j)` to `π`. -/
def insertOrEq {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) : PartialInj m n where
  toFun := fun i' => if i' = i then some j else π.toFun i'
  inj := by
    intro i₁ i₂ j' h₁ h₂
    by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i
    · exact h1.trans h2.symm
    · simp only [h1, ↓reduceIte, h2] at h₁ h₂
      have hj : j' = j := (Option.some.inj h₁).symm
      subst hj
      exact absurd (h.2 i₂ h₂) h2
    · simp only [h1, h2, ↓reduceIte] at h₁ h₂
      have hj : j' = j := (Option.some.inj h₂).symm
      subst hj
      exact absurd (h.2 i₁ h₁) h1
    · simp only [h1, h2, ↓reduceIte] at h₁ h₂
      exact π.inj h₁ h₂

/-- Value of `(π.insertOrEq i j h).toFun` at pigeon `i` is `some j`. -/
@[simp] theorem insertOrEq_toFun_self {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) : (π.insertOrEq i j h).toFun i = some j := by
  simp [insertOrEq]

/-- Value of `(π.insertOrEq i j h).toFun` at `i' ≠ i` matches `π.toFun i'`. -/
theorem insertOrEq_toFun_ne {m n : Nat} (π : PartialInj m n) {i i' : Fin m} (j : Fin n)
    (h : CompatPair π i j) (hne : i' ≠ i) : (π.insertOrEq i j h).toFun i' = π.toFun i' := by
  simp [insertOrEq, hne]

/-- Inserting an already-present pair `(i, j)` leaves `π` unchanged. -/
theorem insertOrEq_eq_self {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) (hpres : π.toFun i = some j) : π.insertOrEq i j h = π := by
  ext i'
  by_cases hi : i' = i <;> simp [insertOrEq, hi, hpres]

/-- Domain of `π.insertOrEq i j h` when `π.toFun i = none` is `insert i π.dom`. -/
theorem dom_insertOrEq_of_none {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) (hn : π.toFun i = none) :
    (π.insertOrEq i j h).dom = insert i π.dom := by
  ext i'
  by_cases hi : i' = i
  · subst hi; simp [mem_dom, insertOrEq, hn]
  · simp [mem_dom, insertOrEq, hi]

/-- Image of `π.insertOrEq i j h` is `insert j π.ran`. -/
theorem ran_insertOrEq {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) : (π.insertOrEq i j h).ran = insert j π.ran := by
  ext j'
  simp only [ran, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i', hi'⟩
    by_cases hii : i' = i
    · subst hii; simp [insertOrEq] at hi'; left; exact hi'.symm
    · rw [insertOrEq_toFun_ne π j h hii] at hi'; right; exact ⟨i', hi'⟩
  · rintro (hjeq | ⟨i', hi'⟩)
    · subst hjeq; exact ⟨i, insertOrEq_toFun_self π i j' h⟩
    · by_cases hii : i' = i
      · subst hii
        rcases h.1 with hn | hs
        · rw [hn] at hi'; simp at hi'
        · rw [hs] at hi'
          have hj' : j' = j := (Option.some.inj hi').symm
          subst hj'
          exact ⟨i', insertOrEq_toFun_self π i' j' h⟩
      · exact ⟨i', by rw [insertOrEq_toFun_ne π j h hii]; exact hi'⟩

/-- Inserting a fresh pigeon `i` increments `size` by `1`. -/
theorem size_insertOrEq_of_none {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) (hn : π.toFun i = none) :
    (π.insertOrEq i j h).size = π.size + 1 := by
  unfold size
  rw [dom_insertOrEq_of_none π i j h hn, Finset.card_insert_of_notMem]
  simp [dom, hn]

/-- Inserting a compatible pair `(i, j)` increases `size` by at most `1`. -/
theorem size_insertOrEq_le {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n)
    (h : CompatPair π i j) :
    (π.insertOrEq i j h).size ≤ π.size + 1 := by
  rcases h.1 with hn | hs
  · rw [size_insertOrEq_of_none π i j h hn]
  · rw [insertOrEq_eq_self π i j h hs]; omega

/-- Constructive compatibility when `i ∉ π.dom` and `j ∉ π.ran`. -/
theorem compatPair_of_not_mem {m n : Nat} (π : PartialInj m n) {i : Fin m} {j : Fin n}
    (hi : i ∉ π.dom) (hj : j ∉ π.ran) : CompatPair π i j := by
  refine ⟨Or.inl ?_, fun i' hi' => False.elim (hj (by simp [ran]; exact ⟨i', hi'⟩))⟩
  cases hpi : π.toFun i with
  | none => rfl
  | some _ => exact False.elim (hi (by simp [dom, hpi]))

/-- Erase pigeon `i` from partial injection `π`. -/
def erase {m n : Nat} (π : PartialInj m n) (i : Fin m) : PartialInj m n where
  toFun := fun i' => if i' = i then none else π.toFun i'
  inj := by
    intro i₁ i₂ j h₁ h₂
    by_cases h1 : i₁ = i <;> by_cases h2 : i₂ = i <;> simp [h1, h2] at h₁ h₂
    exact π.inj h₁ h₂

/-- Value of `(π.erase i).toFun` at pigeon `i` is `none`. -/
@[simp] theorem erase_toFun_self {m n : Nat} (π : PartialInj m n) (i : Fin m) :
    (π.erase i).toFun i = none := by
  simp [erase]

/-- Value of `(π.erase i).toFun` at any `i' ≠ i` matches `π.toFun i'`. -/
theorem erase_toFun_ne {m n : Nat} (π : PartialInj m n) {i i' : Fin m} (hne : i' ≠ i) :
    (π.erase i).toFun i' = π.toFun i' := by
  simp [erase, hne]

/-- Domain of `π.erase i` is `π.dom.erase i`. -/
@[simp] theorem dom_erase {m n : Nat} (π : PartialInj m n) (i : Fin m) :
    (π.erase i).dom = π.dom.erase i := by
  ext i'
  by_cases hi : i' = i <;> simp [mem_dom, erase, hi]

/-- Image of `π.erase i` when `π.toFun i = some j` is `π.ran.erase j`. -/
theorem ran_erase {m n : Nat} (π : PartialInj m n) {i : Fin m} {j : Fin n}
    (hi : π.toFun i = some j) : (π.erase i).ran = π.ran.erase j := by
  ext j'
  simp only [ran, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨i', hi'⟩
    by_cases hii : i' = i
    · subst hii; simp [erase] at hi'
    · rw [erase_toFun_ne π hii] at hi'
      refine ⟨?_, i', hi'⟩
      intro hjeq; subst hjeq
      exact hii (π.inj hi' hi)
  · rintro ⟨hne, i', hi'⟩
    refine ⟨i', ?_⟩
    have hii : i' ≠ i := by intro h; subst h; rw [hi'] at hi; exact hne (Option.some.inj hi)
    rw [erase_toFun_ne π hii]
    exact hi'

/-- Erasing an assigned pigeon decrements `size` by `1`. -/
theorem size_erase_of_some {m n : Nat} (π : PartialInj m n) {i : Fin m} {j : Fin n}
    (hi : π.toFun i = some j) : (π.erase i).size + 1 = π.size := by
  unfold size
  rw [dom_erase, Finset.card_erase_add_one (by simp [dom, hi])]

/-- Pair `(i, j)` is compatible with `π.erase i` whenever `π.toFun i = some j`. -/
theorem compatPair_erase {m n : Nat} (π : PartialInj m n) {i : Fin m} {j : Fin n}
    (hi : π.toFun i = some j) : CompatPair (π.erase i) i j := by
  apply compatPair_of_not_mem
  · simp [dom]
  · rw [ran_erase π hi]; simp

/-- Re-inserting `(i, j)` after erasing `i` recovers `π`. -/
@[simp] theorem insertOrEq_erase {m n : Nat} (π : PartialInj m n) {i : Fin m} {j : Fin n}
    (hi : π.toFun i = some j) (hc : CompatPair (π.erase i) i j := compatPair_erase π hi) :
    (π.erase i).insertOrEq i j hc = π := by
  ext i'
  by_cases hii : i' = i <;> simp [insertOrEq, erase, hii, hi]

/-- Constructive search for the unique pigeon mapped to hole `j`, if any. -/
def pickPigeonForHole {m n : Nat} (π : PartialInj m n) (j : Fin n) : Option (Fin m) :=
  (List.finRange m).find? fun i => decide (π.toFun i = some j)

/-- `pickPigeonForHole π j = some i` iff `π.toFun i = some j`. -/
theorem pickPigeonForHole_eq_some_iff {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n) :
    π.pickPigeonForHole j = some i ↔ π.toFun i = some j := by
  unfold pickPigeonForHole
  constructor
  · intro h
    have hf := List.find?_some h
    simpa using hf
  · intro h
    cases hf : (List.finRange m).find? (fun i' => decide (π.toFun i' = some j)) with
    | none =>
        have hno := List.find?_eq_none.mp hf i (List.mem_finRange i)
        simp [h] at hno
    | some i' =>
        have hi' : π.toFun i' = some j := by simpa using List.find?_some hf
        rw [π.inj hi' h]

/-- Hole `j` lies in `π.ran` iff `pickPigeonForHole π j` succeeds. -/
theorem mem_ran_iff_pickPigeonForHole {m n : Nat} (π : PartialInj m n) (j : Fin n) :
    j ∈ π.ran ↔ (π.pickPigeonForHole j).isSome := by
  rw [mem_ran, Option.isSome_iff_exists]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, (pickPigeonForHole_eq_some_iff π i j).mpr hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, (pickPigeonForHole_eq_some_iff π i j).mp hi⟩

/-- Erase whichever pigeon (if any) maps to hole `j`. -/
def eraseHole {m n : Nat} (π : PartialInj m n) (j : Fin n) : PartialInj m n where
  toFun := fun i => if π.toFun i = some j then none else π.toFun i
  inj := by
    intro i₁ i₂ j' h₁ h₂
    by_cases e1 : π.toFun i₁ = some j <;> by_cases e2 : π.toFun i₂ = some j <;> simp [e1, e2] at h₁ h₂
    exact π.inj h₁ h₂

/-- When `π.toFun i = some j`, erasing hole `j` coincides with `π.erase i`. -/
theorem eraseHole_eq_erase {m n : Nat} (π : PartialInj m n) {i : Fin m} {j : Fin n}
    (hi : π.toFun i = some j) : π.eraseHole j = π.erase i := by
  ext i'
  by_cases hii : i' = i
  · subst hii; simp [eraseHole, erase, hi]
  · have hne : π.toFun i' ≠ some j := fun h => hii (π.inj h hi)
    simp [eraseHole, erase, hii, hne]

/-- Card of `ran` equals `size` (`dom.card`). -/
theorem card_ran_eq_size {m n : Nat} (π : PartialInj m n) : π.ran.card = π.size := by
  unfold size
  symm
  refine Finset.card_bij (fun i hi => (π.toFun i).get ((mem_dom π i).mp hi)) ?_ ?_ ?_
  · intro i hi
    simp only [ran, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, (Option.some_get ((mem_dom π i).mp hi)).symm⟩
  · intro i₁ hi₁ i₂ hi₂ heq
    have h1 : π.toFun i₁ = some ((π.toFun i₁).get ((mem_dom π i₁).mp hi₁)) :=
      (Option.some_get _).symm
    have h2 : π.toFun i₂ = some ((π.toFun i₂).get ((mem_dom π i₂).mp hi₂)) :=
      (Option.some_get _).symm
    rw [heq] at h1
    exact π.inj h1 h2
  · intro j hj
    obtain ⟨i, hi⟩ := (mem_ran π j).mp hj
    refine ⟨i, (mem_dom π i).mpr (by simp [hi]), ?_⟩
    simp [hi]

/-- Construct an injection from any subset `T : Finset (Fin m)` into holes when `T.card ≤ n`. -/
theorem exists_with_dom {m n : Nat} (T : Finset (Fin m)) (hTn : T.card ≤ n) :
    ∃ π : PartialInj m n, π.dom = T := by
  let l := T.toList
  let f : Fin m → Option (Fin n) := fun i =>
    if h : i ∈ l then
      let k := l.idxOf i
      have hk : k < n := by
        have hlt := List.idxOf_lt_length_of_mem h
        have hlen : l.length = T.card := Finset.length_toList T
        omega
      some ⟨k, hk⟩
    else none
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro i₁ i₂ j h₁ h₂
    have m1 : i₁ ∈ l := by
      by_contra hm
      simp [f, hm] at h₁
    have m2 : i₂ ∈ l := by
      by_contra hm
      simp [f, hm] at h₂
    simp only [f, m1, m2, ↓reduceDIte, Option.some.injEq] at h₁ h₂
    have hk : l.idxOf i₁ = l.idxOf i₂ := congrArg Fin.val (h₁.trans h₂.symm)
    have hget1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem m1)
    have hget2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem m2)
    rw [← hget1, ← hget2]
    congr 1
  · ext i
    simp only [mem_dom, f]
    by_cases hi : i ∈ l
    · simp only [hi, ↓reduceDIte, Option.isSome_some, true_iff]
      exact Finset.mem_toList.mp hi
    · simp only [hi, ↓reduceDIte, Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun ht => hi (Finset.mem_toList.mpr ht)

end PartialInj

/-! ## Section 2: Partial-Injection Polynomial Module `PartialInjPoly R m n` -/

/-- Free `R`-module spanned by partial injections `π : PartialInj m n`, representing
`MvPolynomial (Fin (m * n)) R` modulo Boolean, hole-collision, and pigeon-functionality ideals. -/
abbrev PartialInjPoly (R : Type) [CommRing R] (m n : Nat) := PartialInj m n →₀ R

/-- Basis element `e_π` of `PartialInjPoly R m n`. -/
noncomputable def injBasis {R : Type} [CommRing R] {m n : Nat} (π : PartialInj m n) :
    PartialInjPoly R m n :=
  Finsupp.single π 1

private noncomputable def mulVarBasis {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) (j : Fin n) (π : PartialInj m n) : PartialInjPoly R m n :=
  if h : π.CompatPair i j then Finsupp.single (π.insertOrEq i j h) 1 else 0

/-- Linear operator multiplying by variable `x_{i,j}` in `PartialInjPoly R m n`. -/
noncomputable def mulVar {R : Type} [CommRing R] {m n : Nat} (i : Fin m) (j : Fin n) :
    PartialInjPoly R m n →ₗ[R] PartialInjPoly R m n where
  toFun v := v.sum fun π c => c • mulVarBasis i j π
  map_add' u v := by
    rw [Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; rw [add_smul]
  map_smul' a v := by
    rw [Finsupp.sum_smul_index', RingHom.id_apply, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun π _ => ?_
      rw [smul_eq_mul, mul_smul]
    · intro _; simp

/-- Value of `mulVar i j` on a single term `Finsupp.single π c`. -/
@[simp] theorem mulVar_single {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) (j : Fin n) (π : PartialInj m n) (c : R) :
    mulVar i j (Finsupp.single π c) =
      if h : π.CompatPair i j then Finsupp.single (π.insertOrEq i j h) c else 0 := by
  simp only [mulVar, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum_single_index, zero_smul,
    mulVarBasis]
  split_ifs <;> simp

/-- Action of `mulVar i j` on a basis vector `injBasis π`. -/
theorem mulVar_injBasis {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) (j : Fin n) (π : PartialInj m n) :
    mulVar i j (injBasis π : PartialInjPoly R m n) =
      if h : π.CompatPair i j then injBasis (π.insertOrEq i j h) else 0 :=
  mulVar_single i j π 1

private def CompatTwo {m n : Nat} (π : PartialInj m n) (i₁ : Fin m) (j₁ : Fin n)
    (i₂ : Fin m) (j₂ : Fin n) : Prop :=
  π.CompatPair i₁ j₁ ∧ π.CompatPair i₂ j₂ ∧ (i₁ = i₂ → j₁ = j₂) ∧ (j₁ = j₂ → i₁ = i₂)

private theorem compatPair_insertOrEq_iff {m n : Nat} (π : PartialInj m n)
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (h1 : π.CompatPair i₁ j₁) :
    (π.insertOrEq i₁ j₁ h1).CompatPair i₂ j₂ ↔ CompatTwo π i₁ j₁ i₂ j₂ := by
  rw [PartialInj.compatPair_iff_not_conflict]
  have h1c := (π.compatPair_iff_not_conflict i₁ j₁).mp h1
  constructor
  · rintro ⟨ha, hb⟩
    refine ⟨h1, ?_, ?_, ?_⟩
    · rw [PartialInj.compatPair_iff_not_conflict]
      refine ⟨fun j' hj' => ?_, fun i' hi' => ?_⟩
      · by_cases hii : i₂ = i₁
        · subst hii
          have hjj : j₂ = j₁ := (ha j₁ (PartialInj.insertOrEq_toFun_self π i₂ j₁ h1)).symm
          subst hjj
          exact h1c.1 j' hj'
        · exact ha j' (by rw [PartialInj.insertOrEq_toFun_ne π j₁ h1 hii]; exact hj')
      · by_cases hii : i' = i₁
        · subst hii
          rcases h1.1 with hn | hs
          · rw [hn] at hi'; simp at hi'
          · rw [hs] at hi'
            have hj : j₂ = j₁ := (Option.some.inj hi').symm
            subst hj
            exact hb i' (PartialInj.insertOrEq_toFun_self π i' j₂ h1)
        · exact hb i' (by rw [PartialInj.insertOrEq_toFun_ne π j₁ h1 hii]; exact hi')
    · intro heq; subst heq; exact ha j₁ (PartialInj.insertOrEq_toFun_self π i₁ j₁ h1)
    · intro hjeq; subst hjeq; exact hb i₁ (PartialInj.insertOrEq_toFun_self π i₁ j₁ h1)
  · rintro ⟨_, h2, hij, hji⟩
    have h2c := (π.compatPair_iff_not_conflict i₂ j₂).mp h2
    refine ⟨fun j' hj' => ?_, fun i' hi' => ?_⟩
    · by_cases hii : i₂ = i₁
      · subst hii
        rw [PartialInj.insertOrEq_toFun_self] at hj'
        have := Option.some.inj hj'
        exact this.symm.trans (hij rfl)
      · rw [PartialInj.insertOrEq_toFun_ne π j₁ h1 hii] at hj'
        exact h2c.1 j' hj'
    · by_cases hii : i' = i₁
      · subst hii
        rw [PartialInj.insertOrEq_toFun_self] at hi'
        exact hji (Option.some.inj hi')
      · rw [PartialInj.insertOrEq_toFun_ne π j₁ h1 hii] at hi'
        exact h2c.2 i' hi'

private theorem compatTwo_symm {m n : Nat} (π : PartialInj m n) (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) :
    CompatTwo π i₁ j₁ i₂ j₂ ↔ CompatTwo π i₂ j₂ i₁ j₁ := by
  simp only [CompatTwo]
  tauto

/-- Commutativity of `mulVar i₁ j₁` and `mulVar i₂ j₂` on singletons. -/
theorem mulVar_comm_single {R : Type} [CommRing R] {m n : Nat}
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (π : PartialInj m n) (c : R) :
    mulVar i₁ j₁ (mulVar i₂ j₂ (Finsupp.single π c)) =
      mulVar i₂ j₂ (mulVar i₁ j₁ (Finsupp.single π c)) := by
  by_cases hc : CompatTwo π i₁ j₁ i₂ j₂
  · have hc21 : CompatTwo π i₂ j₂ i₁ j₁ := (compatTwo_symm π i₁ i₂ j₁ j₂).mp hc
    rcases hc with ⟨h1, h2, hij, hji⟩
    have h12 : (π.insertOrEq i₂ j₂ h2).CompatPair i₁ j₁ :=
      (compatPair_insertOrEq_iff π i₂ i₁ j₂ j₁ h2).mpr hc21
    have h21 : (π.insertOrEq i₁ j₁ h1).CompatPair i₂ j₂ :=
      (compatPair_insertOrEq_iff π i₁ i₂ j₁ j₂ h1).mpr ⟨h1, h2, hij, hji⟩
    simp only [mulVar_single, h1, h2, ↓reduceDIte, h12, h21]
    congr 1
    apply PartialInj.ext
    funext i
    by_cases ei1 : i = i₁ <;> by_cases ei2 : i = i₂
    · subst ei1; subst ei2; simp [hij rfl]
    · subst ei1
      rw [PartialInj.insertOrEq_toFun_self, PartialInj.insertOrEq_toFun_ne _ _ _ ei2,
        PartialInj.insertOrEq_toFun_self]
    · subst ei2
      rw [PartialInj.insertOrEq_toFun_ne _ _ _ ei1, PartialInj.insertOrEq_toFun_self,
        PartialInj.insertOrEq_toFun_self]
    · simp [PartialInj.insertOrEq_toFun_ne, ei1, ei2]
  · have hL : mulVar i₁ j₁ (mulVar i₂ j₂ (Finsupp.single π c)) = 0 := by
      rw [mulVar_single]
      split_ifs with h2
      · have hnot : ¬ (π.insertOrEq i₂ j₂ h2).CompatPair i₁ j₁ := by
          intro h12
          exact hc ((compatTwo_symm π i₁ i₂ j₁ j₂).mpr
            ((compatPair_insertOrEq_iff π i₂ i₁ j₂ j₁ h2).mp h12))
        rw [mulVar_single]
        simp only [hnot, ↓reduceDIte]
      · simp
    have hR : mulVar i₂ j₂ (mulVar i₁ j₁ (Finsupp.single π c)) = 0 := by
      rw [mulVar_single]
      split_ifs with h1
      · have hnot : ¬ (π.insertOrEq i₁ j₁ h1).CompatPair i₂ j₂ := by
          intro h21
          exact hc ((compatPair_insertOrEq_iff π i₁ i₂ j₁ j₂ h1).mp h21)
        rw [mulVar_single]
        simp only [hnot, ↓reduceDIte]
      · simp
    exact hL.trans hR.symm

/-- `mulVar i₁ j₁` and `mulVar i₂ j₂` commute on all `PartialInjPoly R m n`. -/
theorem mulVar_comm {R : Type} [CommRing R] {m n : Nat}
    (i₁ i₂ : Fin m) (j₁ j₂ : Fin n) (v : PartialInjPoly R m n) :
    mulVar i₁ j₁ (mulVar i₂ j₂ v) = mulVar i₂ j₂ (mulVar i₁ j₁ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w ihu ihw => simp only [map_add, ihu, ihw]
  | single π c => exact mulVar_comm_single i₁ i₂ j₁ j₂ π c

/-- `mulVar i j` is idempotent (`x_{i,j}^2 = x_{i,j}`). -/
theorem mulVar_idemp {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) (j : Fin n) (v : PartialInjPoly R m n) :
    mulVar i j (mulVar i j v) = mulVar i j v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w ihu ihw => simp only [map_add, ihu, ihw]
  | single π c =>
      rw [mulVar_single]
      split_ifs with h
      · rw [mulVar_single]
        have hself : (π.insertOrEq i j h).CompatPair i j := by
          refine ⟨Or.inr (PartialInj.insertOrEq_toFun_self π i j h), fun i' hi' => ?_⟩
          by_cases hii : i' = i
          · exact hii
          · rw [PartialInj.insertOrEq_toFun_ne π j h hii] at hi'
            exact h.2 i' hi'
        simp only [hself, ↓reduceDIte, PartialInj.insertOrEq_eq_self _ _ _ _
          (PartialInj.insertOrEq_toFun_self π i j h)]
      · simp

/-- `mulVar i₁ j ∘ mulVar i₂ j = 0` whenever `i₁ ≠ i₂`. -/
theorem mulVar_col_zero {R : Type} [CommRing R] {m n : Nat}
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j : Fin n) (v : PartialInjPoly R m n) :
    mulVar i₁ j (mulVar i₂ j v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w ihu ihw => simp only [map_add, ihu, ihw, add_zero]
  | single π c =>
      rw [mulVar_single]
      split_ifs with h2
      · have hnot : ¬ (π.insertOrEq i₂ j h2).CompatPair i₁ j := by
          intro h12
          exact hne (h12.2 i₂ (PartialInj.insertOrEq_toFun_self π i₂ j h2)).symm
        rw [mulVar_single]
        simp only [hnot, ↓reduceDIte]
      · simp

/-- `mulVar i j₁ ∘ mulVar i j₂ = 0` whenever `j₁ ≠ j₂`. -/
theorem mulVar_func_zero {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (v : PartialInjPoly R m n) :
    mulVar i j₁ (mulVar i j₂ v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w ihu ihw => simp only [map_add, ihu, ihw, add_zero]
  | single π c =>
      rw [mulVar_single]
      split_ifs with h2
      · have hnot : ¬ (π.insertOrEq i j₂ h2).CompatPair i j₁ := by
          intro h12
          have h12c := (compatPair_insertOrEq_iff π i i j₂ j₁ h2).mp h12
          exact hne (h12c.2.2.1 rfl).symm
        rw [mulVar_single]
        simp only [hnot, ↓reduceDIte]
      · simp

/-- Pigeon index decoded from `v : Fin (m * n)`. -/
def varPigeon {m n : Nat} (v : Fin (m * n)) : Fin m :=
  ⟨v.val / n, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq v.isLt (Nat.mul_comm m n))⟩

/-- Hole index decoded from `v : Fin (m * n)`. -/
def varHole {m n : Nat} (v : Fin (m * n)) : Fin n :=
  ⟨v.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 => by subst h0; exact v.elim0)⟩

/-- Re-encoding `varPigeon v` and `varHole v` via `phpVarIdx` recovers `v`. -/
@[simp] theorem phpVarIdx_varPigeon_varHole {m n : Nat} (v : Fin (m * n)) :
    phpVarIdx m n (varPigeon v) (varHole v) = v := by
  apply Fin.ext
  change (v.val / n) * n + v.val % n = v.val
  rw [mul_comm]
  exact Nat.div_add_mod v.val n

/-- Monomial exponent `e : Fin (m * n) →₀ Nat` is conflict-free if active `(i, j)` pairs form a
partial injection. -/
def ValidExp (m n : Nat) (e : Fin (m * n) →₀ Nat) : Prop :=
  (∀ (i : Fin m) (j₁ j₂ : Fin n),
    e (phpVarIdx m n i j₁) ≠ 0 → e (phpVarIdx m n i j₂) ≠ 0 → j₁ = j₂) ∧
  (∀ (i₁ i₂ : Fin m) (j : Fin n),
    e (phpVarIdx m n i₁ j) ≠ 0 → e (phpVarIdx m n i₂ j) ≠ 0 → i₁ = i₂)

instance (m n : Nat) (e : Fin (m * n) →₀ Nat) : Decidable (ValidExp m n e) := by
  unfold ValidExp
  infer_instance

private def toFunOfExp (m n : Nat) (e : Fin (m * n) →₀ Nat) (i : Fin m) : Option (Fin n) :=
  (List.finRange n).find? fun j => decide (e (phpVarIdx m n i j) ≠ 0)

private theorem toFunOfExp_eq_some_iff {m n : Nat} {e : Fin (m * n) →₀ Nat}
    (hv : ValidExp m n e) (i : Fin m) (j : Fin n) :
    toFunOfExp m n e i = some j ↔ e (phpVarIdx m n i j) ≠ 0 := by
  unfold toFunOfExp
  constructor
  · intro h
    simpa using List.find?_some h
  · intro hne
    cases hf : (List.finRange n).find? (fun j' => decide (e (phpVarIdx m n i j') ≠ 0)) with
    | none =>
        have hno := List.find?_eq_none.mp hf j (List.mem_finRange j)
        simp [hne] at hno
    | some j' =>
        have hj' : e (phpVarIdx m n i j') ≠ 0 := by simpa using List.find?_some hf
        rw [hv.1 i j' j hj' hne]

/-- Partial injection denoted by monomial `e`, or `none` if `e` has a collision or double image. -/
def evalExp {m n : Nat} (e : Fin (m * n) →₀ Nat) : Option (PartialInj m n) :=
  if hv : ValidExp m n e then
    some ⟨toFunOfExp m n e, by
      intro i₁ i₂ j h₁ h₂
      exact hv.2 i₁ i₂ j ((toFunOfExp_eq_some_iff hv i₁ j).mp h₁)
        ((toFunOfExp_eq_some_iff hv i₂ j).mp h₂)⟩
  else none

private noncomputable def evalExpBasis {R : Type} [CommRing R] {m n : Nat}
    (e : Fin (m * n) →₀ Nat) : PartialInjPoly R m n :=
  match evalExp e with
  | some π => injBasis π
  | none => 0

/-- Linear quotient map from `MvPolynomial (Fin (m * n)) R` to `PartialInjPoly R m n`. -/
noncomputable def toPartialInjPoly {R : Type} [CommRing R] {m n : Nat} :
    MvPolynomial (Fin (m * n)) R →ₗ[R] PartialInjPoly R m n where
  toFun p := p.support.sum fun e => p.coeff e • evalExpBasis e
  map_add' p q := by
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hpq (fun e _ he => by
          rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
        Finset.sum_subset hp (fun e _ he => by
          rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
        Finset.sum_subset hq (fun e _ he => by
          rw [MvPolynomial.notMem_support_iff.mp he, zero_smul]),
        ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    have hadd := DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) e
    change (p + q).coeff e = p.coeff e + q.coeff e at hadd
    rw [hadd, add_smul]
  map_smul' a p := by
    have hsub : (a • p).support ⊆ p.support := fun _ h => MvPolynomial.support_smul h
    rw [RingHom.id_apply, Finset.smul_sum, Finset.sum_subset hsub
      (fun e _ he => by rw [MvPolynomial.notMem_support_iff.mp he, zero_smul])]
    apply Finset.sum_congr rfl
    intro e _
    rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul]

/-- Value of `toPartialInjPoly` on a single monomial `MvPolynomial.monomial e c`. -/
@[simp] theorem toPartialInjPoly_monomial {R : Type} [CommRing R] {m n : Nat}
    (e : Fin (m * n) →₀ Nat) (c : R) :
    (toPartialInjPoly (R := R) (MvPolynomial.monomial e c) : PartialInjPoly R m n) =
      c • evalExpBasis e := by
  classical
  change (MvPolynomial.monomial e c).support.sum
      (fun e' => (MvPolynomial.monomial e c).coeff e' • evalExpBasis e') = c • evalExpBasis e
  by_cases hc : c = 0
  · subst hc; simp
  · simp [MvPolynomial.support_monomial, hc, MvPolynomial.coeff_monomial]

/-- Zero exponent vector decodes to the empty partial injection. -/
@[simp] theorem evalExp_zero (m n : Nat) :
    evalExp (0 : Fin (m * n) →₀ Nat) = some (PartialInj.empty m n) := by
  have hv : ValidExp m n 0 := ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h⟩
  simp only [evalExp, hv, ↓reduceDIte]
  congr 1
  apply PartialInj.ext
  funext i
  rw [PartialInj.empty_toFun, Option.eq_none_iff_forall_ne_some]
  intro j h
  have := (toFunOfExp_eq_some_iff hv i j).mp h
  simp at this

/-- Quotient map `toPartialInjPoly` sends `1` to `injBasis (PartialInj.empty m n)`. -/
@[simp] theorem toPartialInjPoly_one {R : Type} [CommRing R] {m n : Nat} :
    (toPartialInjPoly (1 : MvPolynomial (Fin (m * n)) R) : PartialInjPoly R m n) =
      injBasis (PartialInj.empty m n) := by
  have h1 : (1 : MvPolynomial (Fin (m * n)) R) = MvPolynomial.monomial 0 1 := rfl
  rw [h1, toPartialInjPoly_monomial, evalExpBasis, evalExp_zero, one_smul]

private theorem add_single_ne_zero_iff {N : Type} [DecidableEq N]
    (e : N →₀ Nat) (v u : N) :
    (e + Finsupp.single v (1 : Nat)) u ≠ 0 ↔ e u ≠ 0 ∨ u = v := by
  rw [Finsupp.add_apply]
  by_cases huv : u = v
  · subst huv; simp
  · simp [huv]

private theorem evalExp_add_single {m n : Nat} (e : Fin (m * n) →₀ Nat) (i : Fin m) (j : Fin n) :
    evalExp (e + Finsupp.single (phpVarIdx m n i j) 1) =
      match evalExp e with
      | some π => if h : π.CompatPair i j then some (π.insertOrEq i j h) else none
      | none => none := by
  let v := phpVarIdx m n i j
  by_cases hve : ValidExp m n e
  · let π : PartialInj m n := ⟨toFunOfExp m n e, by
      intro i₁ i₂ j' h₁ h₂
      exact hve.2 i₁ i₂ j' ((toFunOfExp_eq_some_iff hve i₁ j').mp h₁)
        ((toFunOfExp_eq_some_iff hve i₂ j').mp h₂)⟩
    have hpi_eq : evalExp e = some π := by simp [evalExp, hve, π]
    have hpi_iff : ∀ i' j', π.toFun i' = some j' ↔ e (phpVarIdx m n i' j') ≠ 0 :=
      fun i' j' => toFunOfExp_eq_some_iff hve i' j'
    have hcomp : π.CompatPair i j ↔
        ValidExp m n (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) := by
      rw [PartialInj.compatPair_iff_not_conflict]
      constructor
      · rintro ⟨hc1, hc2⟩
        refine ⟨fun i' j₁ j₂ h₁ h₂ => ?_, fun i₁ i₂ j' h₁ h₂ => ?_⟩
        · rw [add_single_ne_zero_iff] at h₁ h₂
          rcases h₁ with he1 | heq1 <;> rcases h₂ with he2 | heq2
          · exact hve.1 i' j₁ j₂ he1 he2
          · obtain ⟨rfl, rfl⟩ := phpVarIdx_inj heq2
            exact hc1 j₁ ((hpi_iff i' j₁).mpr he1)
          · obtain ⟨rfl, rfl⟩ := phpVarIdx_inj heq1
            exact (hc1 j₂ ((hpi_iff i' j₂).mpr he2)).symm
          · exact (phpVarIdx_inj (heq1.trans heq2.symm)).2
        · rw [add_single_ne_zero_iff] at h₁ h₂
          rcases h₁ with he1 | heq1 <;> rcases h₂ with he2 | heq2
          · exact hve.2 i₁ i₂ j' he1 he2
          · obtain ⟨rfl, rfl⟩ := phpVarIdx_inj heq2
            exact hc2 i₁ ((hpi_iff i₁ j').mpr he1)
          · obtain ⟨rfl, rfl⟩ := phpVarIdx_inj heq1
            exact (hc2 i₂ ((hpi_iff i₂ j').mpr he2)).symm
          · exact (phpVarIdx_inj (heq1.trans heq2.symm)).1
      · intro hv2
        refine ⟨fun j' hj' => ?_, fun i' hi' => ?_⟩
        · have he1 : (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) (phpVarIdx m n i j') ≠ 0 :=
            (add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inl ((hpi_iff i j').mp hj'))
          have he2 : (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) (phpVarIdx m n i j) ≠ 0 :=
            (add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inr rfl)
          exact hv2.1 i j' j he1 he2
        · have he1 : (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) (phpVarIdx m n i' j) ≠ 0 :=
            (add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inl ((hpi_iff i' j).mp hi'))
          have he2 : (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) (phpVarIdx m n i j) ≠ 0 :=
            (add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inr rfl)
          exact hv2.2 i' i j he1 he2
    rw [hpi_eq]
    dsimp only
    by_cases hc : π.CompatPair i j
    · have hv2 : ValidExp m n (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) := hcomp.mp hc
      simp only [evalExp, hv2, ↓reduceDIte, hc]
      congr 1
      apply PartialInj.ext
      funext i'
      by_cases hii : i' = i
      · subst hii
        rw [PartialInj.insertOrEq_toFun_self]
        exact (toFunOfExp_eq_some_iff hv2 i' j).mpr
          ((add_single_ne_zero_iff e (phpVarIdx m n i' j) _).mpr (Or.inr rfl))
      · rw [PartialInj.insertOrEq_toFun_ne π j hc hii]
        cases hres : π.toFun i' with
        | some j' =>
            exact (toFunOfExp_eq_some_iff hv2 i' j').mpr
              ((add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr
                (Or.inl ((hpi_iff i' j').mp hres)))
        | none =>
            rw [Option.eq_none_iff_forall_ne_some]
            intro j' hj'
            have hne := (toFunOfExp_eq_some_iff hv2 i' j').mp hj'
            rw [add_single_ne_zero_iff] at hne
            rcases hne with he0 | heq
            · have hs := (hpi_iff i' j').mpr he0
              rw [hres] at hs; simp at hs
            · exact hii (phpVarIdx_inj heq).1
    · have hnv2 : ¬ ValidExp m n (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) :=
        fun h => hc (hcomp.mpr h)
      simp only [evalExp, hnv2, ↓reduceDIte, hc]
  · have hnv2 : ¬ ValidExp m n (e + Finsupp.single (phpVarIdx m n i j) (1 : Nat)) := by
      intro hv2
      apply hve
      refine ⟨fun i' j₁ j₂ h₁ h₂ => hv2.1 i' j₁ j₂
        ((add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inl h₁))
        ((add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inl h₂)),
        fun i₁ i₂ j' h₁ h₂ => hv2.2 i₁ i₂ j'
        ((add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inl h₁))
        ((add_single_ne_zero_iff e (phpVarIdx m n i j) _).mpr (Or.inl h₂))⟩
    simp only [evalExp, hve, hnv2, ↓reduceDIte]

/-- Multiplying by `MvPolynomial.X (phpVarIdx m n i j)` intertwines with `mulVar i j`. -/
theorem toPartialInjPoly_X_mul {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) (j : Fin n) (g : MvPolynomial (Fin (m * n)) R) :
    toPartialInjPoly (MvPolynomial.X (phpVarIdx m n i j) * g) =
      mulVar i j (toPartialInjPoly g) := by
  conv_lhs => rw [MvPolynomial.as_sum g, Finset.mul_sum, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum g, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hmul : MvPolynomial.X (phpVarIdx m n i j) * MvPolynomial.monomial e (g.coeff e) =
      (MvPolynomial.monomial (e + Finsupp.single (phpVarIdx m n i j) 1) (g.coeff e) :
        MvPolynomial (Fin (m * n)) R) := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  rw [hmul, toPartialInjPoly_monomial, toPartialInjPoly_monomial, map_smul, evalExpBasis,
    evalExp_add_single]
  congr 1
  dsimp only [evalExpBasis]
  cases evalExp e with
  | none => simp
  | some π =>
      dsimp only
      rw [mulVar_injBasis]
      split_ifs <;> rfl

/-- Multiplying by `MvPolynomial.X v` corresponds under `toPartialInjPoly` to `mulVar (varPigeon v) (varHole v)`. -/
theorem toPartialInjPoly_X_var_mul {R : Type} [CommRing R] {m n : Nat}
    (v : Fin (m * n)) (g : MvPolynomial (Fin (m * n)) R) :
    toPartialInjPoly (MvPolynomial.X v * g) = mulVar (varPigeon v) (varHole v) (toPartialInjPoly g) := by
  conv_lhs => rw [← phpVarIdx_varPigeon_varHole v]
  exact toPartialInjPoly_X_mul (varPigeon v) (varHole v) g

/-- `toPartialInjPoly` annihilates every Boolean axiom `X v ^ 2 - X v`. -/
theorem toPartialInjPoly_boolAxiom {R : Type} [CommRing R] {m n : Nat} (v : Fin (m * n)) :
    (toPartialInjPoly ((boolAxiomCircuit R v).toMvPoly) : PartialInjPoly R m n) = 0 := by
  rw [toMvPoly_boolAxiomCircuit, map_sub]
  have hsq : (toPartialInjPoly (MvPolynomial.X v ^ 2) : PartialInjPoly R m n) =
      mulVar (varPigeon v) (varHole v) (toPartialInjPoly (MvPolynomial.X v)) := by
    rw [pow_two, toPartialInjPoly_X_var_mul]
  have hx : (toPartialInjPoly (MvPolynomial.X v) : PartialInjPoly R m n) =
      mulVar (varPigeon v) (varHole v) (toPartialInjPoly 1) := by
    rw [← mul_one (MvPolynomial.X v), toPartialInjPoly_X_var_mul]
  rw [hsq, hx, mulVar_idemp, sub_self]

/-- `toPartialInjPoly` annihilates every hole-collision axiom `X (i₁, j) * X (i₂, j)` (`i₁ ≠ i₂`). -/
theorem toPartialInjPoly_fphpCol {R : Type} [CommRing R] {m n : Nat}
    {i₁ i₂ : Fin m} (hne : i₁ ≠ i₂) (j : Fin n) :
    (toPartialInjPoly ((fphpColCircuit R m n i₁ i₂ j).toMvPoly) : PartialInjPoly R m n) = 0 := by
  rw [toMvPoly_fphpColCircuit, ← mul_one (MvPolynomial.X _ * MvPolynomial.X _), mul_assoc,
    toPartialInjPoly_X_mul, toPartialInjPoly_X_mul, mulVar_col_zero hne]

/-- `toPartialInjPoly` annihilates every functionality axiom `X (i, j₁) * X (i, j₂)` (`j₁ ≠ j₂`). -/
theorem toPartialInjPoly_fphpFunc {R : Type} [CommRing R] {m n : Nat}
    (i : Fin m) {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    (toPartialInjPoly ((fphpFuncCircuit R m n i j₁ j₂).toMvPoly) : PartialInjPoly R m n) = 0 := by
  rw [toMvPoly_fphpFuncCircuit, ← mul_one (MvPolynomial.X _ * MvPolynomial.X _), mul_assoc,
    toPartialInjPoly_X_mul, toPartialInjPoly_X_mul, mulVar_func_zero i hne]

/-- `toPartialInjPoly` maps `fphpPigeonCircuit` to `e_∅ - ∑ j, e_{(i, j)}`. -/
theorem toPartialInjPoly_fphpPigeon {R : Type} [CommRing R] {m n : Nat} (i : Fin m) :
    (toPartialInjPoly ((fphpPigeonCircuit R m n i).toMvPoly) : PartialInjPoly R m n) =
      injBasis (PartialInj.empty m n) - ∑ j : Fin n, mulVar i j (injBasis (PartialInj.empty m n)) := by
  rw [toMvPoly_fphpPigeonCircuit, map_sub, toPartialInjPoly_one, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_one (MvPolynomial.X (phpVarIdx m n i j)), toPartialInjPoly_X_mul, toPartialInjPoly_one]

private def phpVarEquiv (m n : Nat) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p := phpVarIdx m n p.1 p.2
  invFun v := (varPigeon v, varHole v)
  left_inv p := by
    rcases p with ⟨i, j⟩
    ext
    · simp only [varPigeon, phpVarIdx]
      have hn : 0 < n := j.pos
      have hval : (i.val * n + j.val) / n = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      exact hval
    · simp only [varHole, phpVarIdx]
      have hval : (i.val * n + j.val) % n = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      exact hval
  right_inv v := phpVarIdx_varPigeon_varHole v

/-- Every partial injection in `(toPartialInjPoly g).support` has size at most `g.totalDegree`. -/
theorem toPartialInjPoly_size_le_totalDegree {R : Type} [CommRing R] {m n : Nat}
    (g : MvPolynomial (Fin (m * n)) R) :
    ∀ π ∈ (toPartialInjPoly g).support, π.size ≤ g.totalDegree := by
  intro π hπ
  have hex : ∃ e ∈ g.support, evalExp e = some π := by
    by_contra hnone
    push Not at hnone
    have hcoeff : (toPartialInjPoly g) π = 0 := by
      change (g.support.sum fun e => g.coeff e • evalExpBasis e) π = 0
      rw [Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro e he
      dsimp only [evalExpBasis]
      cases hev : evalExp e with
      | none => simp
      | some π' =>
          have hne : π' ≠ π := fun h => hnone e he (by rw [hev, h])
          simp [injBasis, hne]
    exact (Finsupp.mem_support_iff.mp hπ) hcoeff
  obtain ⟨e, he, hev⟩ := hex
  have hve : ValidExp m n e := by
    by_contra hnv
    simp [evalExp, hnv] at hev
  have hpi_iff : ∀ i j, π.toFun i = some j ↔ e (phpVarIdx m n i j) ≠ 0 := by
    have hsub : π = ⟨toFunOfExp m n e, by
        intro i₁ i₂ j h₁ h₂
        exact hve.2 i₁ i₂ j ((toFunOfExp_eq_some_iff hve i₁ j).mp h₁)
          ((toFunOfExp_eq_some_iff hve i₂ j).mp h₂)⟩ := by
      simpa [evalExp, hve] using hev.symm
    intro i j
    rw [hsub]
    exact toFunOfExp_eq_some_iff hve i j
  have hdom_card : π.size ≤ e.sum fun _ k => k := by
    have hsum_e : e.sum (fun _ k => k) =
        ∑ i : Fin m, ∑ j : Fin n, e (phpVarIdx m n i j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      rw [← Equiv.sum_comp (phpVarEquiv m n), Fintype.sum_prod_type]
      rfl
    rw [hsum_e]
    unfold PartialInj.size PartialInj.dom
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro i _
    cases hpi : π.toFun i with
    | none => simp
    | some j =>
        have hpos : 1 ≤ e (phpVarIdx m n i j) :=
          Nat.pos_of_ne_zero ((hpi_iff i j).mp hpi)
        have hle : e (phpVarIdx m n i j) ≤ ∑ j' : Fin n, e (phpVarIdx m n i j') :=
          Finset.single_le_sum (fun j' _ => Nat.zero_le (e (phpVarIdx m n i j'))) (Finset.mem_univ j)
        simp only [Option.isSome_some, ↓reduceIte]
        omega
  exact le_trans hdom_card (MvPolynomial.le_totalDegree he)

/-- Monomial exponent `injExp π` corresponding to partial injection `π`. -/
noncomputable def injExp {m n : Nat} (π : PartialInj m n) : Fin (m * n) →₀ Nat :=
  (Finset.univ : Finset (Fin m)).sum fun i =>
    match π.toFun i with
    | some j => Finsupp.single (phpVarIdx m n i j) 1
    | none => 0

/-- Coordinate formula for `injExp π` on variable `(i, j)`. -/
theorem injExp_apply {m n : Nat} (π : PartialInj m n) (i : Fin m) (j : Fin n) :
    injExp π (phpVarIdx m n i j) = if π.toFun i = some j then 1 else 0 := by
  unfold injExp
  rw [Finset.sum_apply']
  rw [Finset.sum_eq_single i]
  · cases hpi : π.toFun i with
    | none => simp
    | some j' =>
        by_cases hjj : j' = j
        · subst hjj; simp
        · have hne : phpVarIdx m n i j ≠ phpVarIdx m n i j' := fun h => hjj (phpVarIdx_inj h).2.symm
          simp [hne, hjj]
  · intro i' _ hii
    cases hpi' : π.toFun i' with
    | none => simp
    | some j' =>
        have hne : phpVarIdx m n i j ≠ phpVarIdx m n i' j' := fun h => hii (phpVarIdx_inj h).1.symm
        simp [hne]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Sum of exponents in `injExp π` equals `π.size`. -/
theorem injExp_sum_eq_size {m n : Nat} (π : PartialInj m n) :
    (injExp π).sum (fun _ k => k) = π.size := by
  unfold injExp PartialInj.size
  have hadd : ∀ s : Finset (Fin m),
      (s.sum fun i => match π.toFun i with
        | some j => Finsupp.single (phpVarIdx m n i j) 1
        | none => 0).sum (fun _ k => k) =
      s.sum fun i => if (π.toFun i).isSome then 1 else 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
          Finset.sum_insert ha]
        cases hpa : π.toFun a with
        | none => simp
        | some j => simp [Finsupp.sum_single_index]
  rw [hadd Finset.univ, Finset.sum_boole]
  rfl

/-- Decoding `injExp π` via `evalExp` recovers `some π`. -/
@[simp] theorem evalExp_injExp {m n : Nat} (π : PartialInj m n) :
    evalExp (injExp π) = some π := by
  have hv : ValidExp m n (injExp π) := by
    refine ⟨fun i j₁ j₂ h₁ h₂ => ?_, fun i₁ i₂ j h₁ h₂ => ?_⟩
    · rw [injExp_apply] at h₁ h₂
      split_ifs at h₁ with e1 <;> simp at h₁
      split_ifs at h₂ with e2 <;> simp at h₂
      rw [e1] at e2; exact Option.some.inj e2
    · rw [injExp_apply] at h₁ h₂
      split_ifs at h₁ with e1 <;> simp at h₁
      split_ifs at h₂ with e2 <;> simp at h₂
      exact π.inj e1 e2
  simp only [evalExp, hv, ↓reduceDIte]
  congr 1
  apply PartialInj.ext
  funext i
  cases hpi : π.toFun i with
  | none =>
      rw [Option.eq_none_iff_forall_ne_some]
      intro j hj
      have hne := (toFunOfExp_eq_some_iff hv i j).mp hj
      rw [injExp_apply, hpi] at hne
      simp at hne
  | some j =>
      exact (toFunOfExp_eq_some_iff hv i j).mpr (by rw [injExp_apply, hpi]; simp)

/-- Right-inverse linear lift `PartialInjPoly R m n →ₗ[R] MvPolynomial (Fin (m * n)) R`. -/
noncomputable def liftToMv {R : Type} [CommRing R] {m n : Nat} :
    PartialInjPoly R m n →ₗ[R] MvPolynomial (Fin (m * n)) R where
  toFun v := v.sum fun π c => MvPolynomial.monomial (injExp π) c
  map_add' u v := by
    change (u + v).sum (fun π c => MvPolynomial.monomial (injExp π) c) = _
    rw [Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; rw [← map_add]
  map_smul' a v := by
    change (a • v).sum (fun π c => MvPolynomial.monomial (injExp π) c) = _
    rw [Finsupp.sum_smul_index', RingHom.id_apply, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun π _ => ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul]
    · intro _; simp

/-- Image of basis vector `injBasis π` under `liftToMv` is `monomial (injExp π) 1`. -/
@[simp] theorem liftToMv_injBasis {R : Type} [CommRing R] {m n : Nat} (π : PartialInj m n) :
    (liftToMv (injBasis π : PartialInjPoly R m n) : MvPolynomial (Fin (m * n)) R) =
      MvPolynomial.monomial (injExp π) 1 := by
  change (Finsupp.single π (1 : R)).sum (fun π' c => MvPolynomial.monomial (injExp π') c) = _
  rw [Finsupp.sum_single_index (by simp)]

/-- Quotient map `toPartialInjPoly` is a left inverse to `liftToMv`. -/
@[simp] theorem toPartialInjPoly_liftToMv {R : Type} [CommRing R] {m n : Nat}
    (v : PartialInjPoly R m n) :
    toPartialInjPoly (liftToMv v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w ihu ihw => simp only [map_add, ihu, ihw]
  | single π c =>
      have hsingle : Finsupp.single π c = c • injBasis π := by
        rw [injBasis, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hsingle, map_smul, map_smul, liftToMv_injBasis, toPartialInjPoly_monomial,
        evalExpBasis, evalExp_injExp, one_smul]

/-- Support bound `≤ k` implies `(liftToMv v).totalDegree ≤ k`. -/
theorem totalDegree_liftToMv_le {R : Type} [CommRing R] {m n : Nat}
    (v : PartialInjPoly R m n) (k : Nat) (hk : ∀ π ∈ v.support, π.size ≤ k) :
    (liftToMv v).totalDegree ≤ k := by
  change (v.sum fun π c => MvPolynomial.monomial (injExp π) c).totalDegree ≤ k
  rw [Finsupp.sum]
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) (Finset.sup_le fun π hπ => ?_)
  refine le_trans (MvPolynomial.totalDegree_monomial_le (injExp π) (v π)) ?_
  have hsum : (injExp π).sum (fun _ => id) = π.size := injExp_sum_eq_size π
  rw [hsum]
  exact hk π hπ

/-! ## Section 3: Zero-Marginal Space and Disjoint-Cube Spanning Theorem -/

/-- Canonical bilinear dot product on `PartialInjPoly R m n`. -/
noncomputable def dot {R : Type} [CommRing R] {m n : Nat} (u v : PartialInjPoly R m n) : R :=
  ∑ π : PartialInj m n, u π * v π

/-- Dot product with `0` on the left vanishes. -/
@[simp] theorem dot_zero_left {R : Type} [CommRing R] {m n : Nat} (v : PartialInjPoly R m n) :
    dot (0 : PartialInjPoly R m n) v = 0 := by
  simp [dot]

/-- Dot product with `0` on the right vanishes. -/
@[simp] theorem dot_zero_right {R : Type} [CommRing R] {m n : Nat} (u : PartialInjPoly R m n) :
    dot u (0 : PartialInjPoly R m n) = 0 := by
  simp [dot]

/-- Left additivity of `dot`. -/
theorem dot_add_left {R : Type} [CommRing R] {m n : Nat} (u₁ u₂ v : PartialInjPoly R m n) :
    dot (u₁ + u₂) v = dot u₁ v + dot u₂ v := by
  simp only [dot, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `dot`. -/
theorem dot_add_right {R : Type} [CommRing R] {m n : Nat} (u v₁ v₂ : PartialInjPoly R m n) :
    dot u (v₁ + v₂) = dot u v₁ + dot u v₂ := by
  simp only [dot, Finsupp.add_apply, mul_add, Finset.sum_add_distrib]

/-- Left subtractivity of `dot`. -/
theorem dot_sub_left {R : Type} [CommRing R] {m n : Nat} (u₁ u₂ v : PartialInjPoly R m n) :
    dot (u₁ - u₂) v = dot u₁ v - dot u₂ v := by
  simp only [dot, Finsupp.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Right subtractivity of `dot`. -/
theorem dot_sub_right {R : Type} [CommRing R] {m n : Nat} (u v₁ v₂ : PartialInjPoly R m n) :
    dot u (v₁ - v₂) = dot u v₁ - dot u v₂ := by
  simp only [dot, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar linearity of `dot`. -/
theorem dot_smul_left {R : Type} [CommRing R] {m n : Nat} (a : R) (u v : PartialInjPoly R m n) :
    dot (a • u) v = a * dot u v := by
  simp only [dot, Finsupp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity of `dot`. -/
theorem dot_smul_right {R : Type} [CommRing R] {m n : Nat} (a : R) (u v : PartialInjPoly R m n) :
    dot u (a • v) = a * dot u v := by
  simp only [dot, Finsupp.smul_apply, smul_eq_mul, mul_left_comm, Finset.mul_sum]

/-- Left finite-sum linearity of `dot`. -/
theorem dot_sum_left {R : Type} [CommRing R] {m n : Nat} {α : Type} [DecidableEq α]
    (s : Finset α) (f : α → PartialInjPoly R m n) (v : PartialInjPoly R m n) :
    dot (s.sum f) v = s.sum fun a => dot (f a) v := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, dot_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum linearity of `dot`. -/
theorem dot_sum_right {R : Type} [CommRing R] {m n : Nat} {α : Type} [DecidableEq α]
    (s : Finset α) (u : PartialInjPoly R m n) (f : α → PartialInjPoly R m n) :
    dot u (s.sum f) = s.sum fun a => dot u (f a) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, dot_add_right, ih, Finset.sum_insert ha]

/-- Pairing `injBasis π` on the left extracts coefficient `v π`. -/
@[simp] theorem dot_injBasis_left {R : Type} [CommRing R] {m n : Nat}
    (π : PartialInj m n) (v : PartialInjPoly R m n) :
    dot (injBasis π) v = v π := by
  simp only [dot, injBasis, Finsupp.single_apply]
  rw [Finset.sum_eq_single π]
  · simp
  · intro σ _ hne; simp [hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ π))

/-- Pairing `injBasis π` on the right extracts coefficient `u π`. -/
@[simp] theorem dot_injBasis_right {R : Type} [CommRing R] {m n : Nat}
    (u : PartialInjPoly R m n) (π : PartialInj m n) :
    dot u (injBasis π) = u π := by
  simp only [dot, injBasis, Finsupp.single_apply]
  rw [Finset.sum_eq_single π]
  · simp
  · intro σ _ hne; simp [hne.symm]
  · intro h; exact False.elim (h (Finset.mem_univ π))

/-- Two vectors with disjoint supports have zero dot product. -/
theorem dot_eq_zero_of_disjoint {R : Type} [CommRing R] {m n : Nat}
    (u v : PartialInjPoly R m n) (h : ∀ π : PartialInj m n, u π = 0 ∨ v π = 0) :
    dot u v = 0 := by
  apply Finset.sum_eq_zero
  intro π _
  rcases h π with hu | hv
  · simp [hu]
  · simp [hv]

/-- Linear operator summing `mulVar i j` over holes `j ∈ H`. -/
noncomputable def mulAllJH {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n)) (i : Fin m) :
    PartialInjPoly R m n →ₗ[R] PartialInjPoly R m n :=
  H.sum fun j => mulVar i j

/-- Pigeon-extension vector `vExt H π i` summing `e_{π ∪ {(i, j)}}` over `j ∈ H \ π.ran`. -/
noncomputable def vExt {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n))
    (π : PartialInj m n) (i : Fin m) : PartialInjPoly R m n :=
  (H \ π.ran).sum fun j =>
    if h : π.CompatPair i j then injBasis (π.insertOrEq i j h) else 0

/-- When `i ∉ π.dom`, `vExt H π i` agrees with `mulAllJH H i (injBasis π)`. -/
theorem vExt_eq_mulAllJH {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n))
    (π : PartialInj m n) {i : Fin m} (hi : i ∉ π.dom) :
    (vExt H π i : PartialInjPoly R m n) = mulAllJH H i (injBasis π) := by
  unfold vExt mulAllJH
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  rw [← Finset.sum_sdiff (s₁ := π.ran ∩ H) (s₂ := H) Finset.inter_subset_right]
  have hsdiff : H \ (π.ran ∩ H) = H \ π.ran := by
    ext j; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  rw [hsdiff]
  have hzero : (π.ran ∩ H).sum (fun j => mulVar i j (injBasis π : PartialInjPoly R m n)) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [Finset.mem_inter] at hj
    obtain ⟨i', hi'⟩ := (PartialInj.mem_ran π j).mp hj.1
    have hne : i' ≠ i := by
      intro h; subst h; exact hi ((PartialInj.mem_dom_iff_exists π i').mpr ⟨j, hi'⟩)
    have hnc : ¬ π.CompatPair i j := fun hc => hne (hc.2 i' hi')
    simp only [mulVar_injBasis, hnc, ↓reduceDIte]
  rw [hzero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [mulVar_injBasis]

/-- Coordinate evaluation formula for `vExt H π i`. -/
theorem vExt_coeff {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n))
    (π : PartialInj m n) (i : Fin m) (σ : PartialInj m n) :
    (vExt H π i : PartialInjPoly R m n) σ =
      if ∃ j ∈ H \ π.ran, ∃ h : π.CompatPair i j, σ = π.insertOrEq i j h then 1 else 0 := by
  classical
  rw [vExt]
  simp only [Finset.sum_apply', injBasis]
  by_cases hex : ∃ j ∈ H \ π.ran, ∃ h : π.CompatPair i j, σ = π.insertOrEq i j h
  · simp only [hex, ↓reduceIte]
    obtain ⟨j₀, hj₀, h0, rfl⟩ := hex
    rw [Finset.sum_eq_single j₀]
    · simp [h0]
    · intro j _ hjne
      split_ifs with h
      · have hne : π.insertOrEq i j h ≠ π.insertOrEq i j₀ h0 := by
          intro heq
          have hfun := congrArg (fun x => x.toFun i) heq
          simp at hfun
          exact hjne hfun
        simp [hne]
      · rfl
    · intro hnot; exact False.elim (hnot hj₀)
  · rw [Finset.sum_eq_zero]
    · simp only [hex, ↓reduceIte]
    · intro j hj
      split_ifs with h
      · simp only [Finsupp.single_apply]
        split_ifs with heq
        · exact False.elim (hex ⟨j, hj, h, heq.symm⟩)
        · rfl
      · rfl

/-- Support invariants for elements in `vExt H π i` (`size`, `ran ⊆ H`, `dom`, and `erase`). -/
theorem vExt_support_subset {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n))
    (π : PartialInj m n) {i : Fin m} (hi : i ∉ π.dom) (hH : π.ran ⊆ H)
    {σ : PartialInj m n} (hσ : (vExt H π i : PartialInjPoly R m n) σ ≠ 0) :
    σ.size = π.size + 1 ∧ σ.ran ⊆ H ∧ σ.dom = insert i π.dom ∧ σ.erase i = π := by
  rw [vExt] at hσ
  simp only [Finset.sum_apply'] at hσ
  by_contra hbad
  apply hσ
  apply Finset.sum_eq_zero
  intro j hj
  rw [Finset.mem_sdiff] at hj
  have hc := π.compatPair_of_not_mem hi hj.2
  simp only [hc, ↓reduceDIte, injBasis, Finsupp.single_apply]
  split_ifs with heq
  · subst heq
    exfalso
    apply hbad
    have hnone : π.toFun i = none := by
      cases hp : π.toFun i with
      | none => rfl
      | some j' => exact False.elim (hi ((PartialInj.mem_dom_iff_exists π i).mpr ⟨j', hp⟩))
    refine ⟨PartialInj.size_insertOrEq_of_none π i j hc hnone, ?_,
      PartialInj.dom_insertOrEq_of_none π i j hc hnone, ?_⟩
    · rw [PartialInj.ran_insertOrEq]
      exact Finset.insert_subset hj.1 hH
    · ext i'
      by_cases hii : i' = i
      · subst hii; simp [hnone]
      · simp [PartialInj.erase_toFun_ne, PartialInj.insertOrEq_toFun_ne, hii]
  · rfl

/-- Span `N_space F m n r H` of pigeon-extension vectors at exact size `r` into holes `H`. -/
noncomputable def N_space (F : Type) [Field F] (m n r : Nat) (H : Finset (Fin n)) :
    Submodule F (PartialInjPoly F m n) :=
  Submodule.span F { v : PartialInjPoly F m n |
    ∃ (π : PartialInj m n) (i : Fin m),
      π.size + 1 = r ∧ π.ran ⊆ H ∧ i ∉ π.dom ∧ v = vExt H π i }

/-- Linear restriction of `u` to partial injections with exact domain `P : Finset (Fin m)`. -/
noncomputable def restrictDom {R : Type} [CommRing R] {m n : Nat}
    (u : PartialInjPoly R m n) (P : Finset (Fin m)) : PartialInjPoly R m n :=
  u.sum fun π c => if π.dom = P then Finsupp.single π c else 0

private noncomputable def restrictDomLM (F : Type) [Field F] {m n : Nat}
    (P : Finset (Fin m)) : PartialInjPoly F m n →ₗ[F] PartialInjPoly F m n where
  toFun u := restrictDom u P
  map_add' u₁ u₂ := by
    unfold restrictDom
    rw [Finsupp.sum_add_index']
    · intro _; simp
    · intro _ _ _; split_ifs <;> simp [Finsupp.single_add]
  map_smul' a u := by
    unfold restrictDom
    rw [Finsupp.sum_smul_index', RingHom.id_apply, Finsupp.smul_sum]
    · refine Finsupp.sum_congr fun π _ => ?_
      split_ifs <;> simp [Finsupp.smul_single, smul_eq_mul]
    · intro _; simp

/-- Coordinate evaluation formula for domain restriction `restrictDom u P`. -/
@[simp] theorem restrictDom_apply {R : Type} [CommRing R] {m n : Nat}
    (u : PartialInjPoly R m n) (P : Finset (Fin m)) (π : PartialInj m n) :
    restrictDom u P π = if π.dom = P then u π else 0 := by
  unfold restrictDom
  rw [Finsupp.sum, Finset.sum_apply']
  by_cases hπ : π ∈ u.support
  · rw [Finset.sum_eq_single π]
    · split_ifs <;> simp
    · intro σ _ hne; split_ifs <;> simp [hne]
    · intro hnot; exact False.elim (hnot hπ)
  · have hu0 : u π = 0 := Finsupp.notMem_support_iff.mp hπ
    have hz : (u.support.sum fun k => (if k.dom = P then Finsupp.single k (u k) else 0) π) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hne : k ≠ π := fun h => hπ (by rw [← h]; exact hk)
      split_ifs <;> simp [hne]
    rw [hz, hu0]
    split_ifs <;> rfl

/-- Summing `restrictDom u P` over `r`-element pigeon sets `P` recovers a size-`r` homogeneous `u`. -/
theorem sum_restrictDom_eq {R : Type} [CommRing R] {m n r : Nat}
    (u : PartialInjPoly R m n) (hu : ∀ π ∈ u.support, π.size = r) :
    (Finset.univ.filter fun P : Finset (Fin m) => P.card = r).sum (restrictDom u) = u := by
  ext π
  rw [Finset.sum_apply']
  by_cases hπ : π ∈ u.support
  · have hsz : π.dom.card = r := hu π hπ
    rw [Finset.sum_eq_single π.dom]
    · simp
    · intro P _ hne; simp [hne.symm]
    · intro hnot; exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsz⟩))
  · have hu0 : u π = 0 := Finsupp.notMem_support_iff.mp hπ
    rw [hu0]
    apply Finset.sum_eq_zero
    intro P _
    simp [hu0]

/-- Valid disjoint-cube descriptor list `[(p₁, a₁, b₁), ...]` inside hole set `H`. -/
def ValidCubeList {m n : Nat} (H : Finset (Fin n)) : List (Fin m × Fin n × Fin n) → Prop
  | [] => True
  | (p, a, b) :: xs =>
      a ∈ H ∧ b ∈ H ∧ a ≠ b ∧
      (∀ x ∈ xs, p ≠ x.1 ∧ a ≠ x.2.1 ∧ a ≠ x.2.2 ∧ b ≠ x.2.1 ∧ b ≠ x.2.2) ∧
      ValidCubeList H xs

/-- Disjoint-cube polynomial `∏_t (x_{p_t, a_t} - x_{p_t, b_t})` in `PartialInjPoly R m n`. -/
noncomputable def cubeVec {R : Type} [CommRing R] {m n : Nat} :
    List (Fin m × Fin n × Fin n) → PartialInjPoly R m n
  | [] => injBasis (PartialInj.empty m n)
  | (p, a, b) :: xs => mulVar p a (cubeVec xs) - mulVar p b (cubeVec xs)

/-- Holes used by a cube descriptor list `xs`. -/
def cubeHoles {m n : Nat} : List (Fin m × Fin n × Fin n) → Finset (Fin n)
  | [] => ∅
  | (_, a, b) :: xs => insert a (insert b (cubeHoles xs))

/-- Pigeons used by a cube descriptor list `xs`. -/
def cubePigeons {m n : Nat} : List (Fin m × Fin n × Fin n) → Finset (Fin m)
  | [] => ∅
  | (p, _, _) :: xs => insert p (cubePigeons xs)

/-- Each cube entry adds at most two holes, so `(cubeHoles xs).card ≤ 2 * xs.length`. -/
theorem card_cubeHoles_le {m n : Nat} :
    ∀ xs : List (Fin m × Fin n × Fin n), (cubeHoles xs).card ≤ 2 * xs.length
  | [] => by simp [cubeHoles]
  | (_, a, b) :: xs => by
      simp only [cubeHoles, List.length_cons]
      have ih := card_cubeHoles_le xs
      have h1 := Finset.card_insert_le a (insert b (cubeHoles xs))
      have h2 := Finset.card_insert_le b (cubeHoles xs)
      omega

/-- Every valid cube list over `H` has `cubeHoles xs ⊆ H`. -/
theorem cubeHoles_subset {m n : Nat} {H : Finset (Fin n)} :
    ∀ {xs : List (Fin m × Fin n × Fin n)}, ValidCubeList H xs → cubeHoles xs ⊆ H
  | [], _ => by simp [cubeHoles]
  | (p, a, b) :: xs, ⟨ha, hb, _, _, hrest⟩ => by
      simp only [cubeHoles]
      exact Finset.insert_subset ha (Finset.insert_subset hb (cubeHoles_subset hrest))

/-- Membership characterization for `cubeHoles xs`. -/
theorem mem_cubeHoles_iff {m n : Nat} (c : Fin n) :
    ∀ xs : List (Fin m × Fin n × Fin n),
      c ∈ cubeHoles xs ↔ ∃ x ∈ xs, c = x.2.1 ∨ c = x.2.2
  | [] => by simp [cubeHoles]
  | x :: xs => by
      simp only [cubeHoles, Finset.mem_insert, List.mem_cons, mem_cubeHoles_iff c xs]
      constructor
      · rintro (rfl | rfl | ⟨y, hy, hc⟩)
        · exact ⟨x, Or.inl rfl, Or.inl rfl⟩
        · exact ⟨x, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨y, Or.inr hy, hc⟩
      · rintro ⟨y, rfl | hy, hc⟩
        · rcases hc with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨y, hy, hc⟩)

/-- Membership characterization for `cubePigeons xs`. -/
theorem mem_cubePigeons_iff {m n : Nat} (p : Fin m) :
    ∀ xs : List (Fin m × Fin n × Fin n), p ∈ cubePigeons xs ↔ ∃ x ∈ xs, p = x.1
  | [] => by simp [cubePigeons]
  | x :: xs => by
      simp only [cubePigeons, Finset.mem_insert, List.mem_cons, mem_cubePigeons_iff p xs]
      constructor
      · rintro (rfl | ⟨y, hy, hp⟩)
        · exact ⟨x, Or.inl rfl, rfl⟩
        · exact ⟨y, Or.inr hy, hp⟩
      · rintro ⟨y, rfl | hy, hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨y, hy, hp⟩

/-- Support elements of `cubeVec xs` under `ValidCubeList H xs` have size `xs.length` and exact domain. -/
theorem cubeVec_support_prop {R : Type} [CommRing R] {m n : Nat} :
    ∀ {H : Finset (Fin n)} {xs : List (Fin m × Fin n × Fin n)}, ValidCubeList H xs →
      ∀ π ∈ (cubeVec xs : PartialInjPoly R m n).support,
        π.size = xs.length ∧ π.dom = cubePigeons xs ∧ π.ran ⊆ cubeHoles xs
  | H, [], _, π, hπ => by
      simp only [cubeVec, injBasis] at hπ
      have hpeq := Finsupp.support_single_subset hπ
      simp only [Finset.mem_singleton] at hpeq
      subst hpeq
      simp [cubePigeons, cubeHoles]
  | H, (p, a, b) :: xs, ⟨ha, hb, hab, hdisj, hrest⟩, π, hπ => by
      have ih := cubeVec_support_prop (R := R) hrest
      have hsub := Finset.mem_of_subset Finsupp.support_sub hπ
      simp only [Finset.mem_union] at hsub
      have hstep : ∀ c : Fin n, c ∈ H → (∀ x ∈ xs, c ≠ x.2.1 ∧ c ≠ x.2.2) →
          π ∈ (mulVar p c (cubeVec xs : PartialInjPoly R m n)).support →
          π.size = xs.length + 1 ∧ π.dom = insert p (cubePigeons xs) ∧
            π.ran ⊆ insert c (cubeHoles xs) := by
        intro c _ hcxs hpm
        have hex : ∃ σ ∈ (cubeVec xs : PartialInjPoly R m n).support,
            ∃ hc : σ.CompatPair p c, π = σ.insertOrEq p c hc := by
          by_contra hnone
          push Not at hnone
          have hcoeff : (mulVar p c (cubeVec xs : PartialInjPoly R m n)) π = 0 := by
            rw [mulVar, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, Finset.sum_apply']
            apply Finset.sum_eq_zero
            intro σ hσ
            simp only [Finsupp.smul_apply, mulVarBasis]
            split_ifs with hcompat
            · have hne : σ.insertOrEq p c hcompat ≠ π := fun h => hnone σ hσ hcompat h.symm
              simp [hne]
            · simp
          exact (Finsupp.mem_support_iff.mp hpm) hcoeff
        obtain ⟨σ, hσ, hcompat, rfl⟩ := hex
        obtain ⟨hsz, hdom, hran⟩ := ih σ hσ
        have hp_not : p ∉ σ.dom := by
          rw [hdom, mem_cubePigeons_iff]
          rintro ⟨x, hx, rfl⟩
          exact (hdisj x hx).1 rfl
        have hc_not : c ∉ σ.ran := by
          intro hcr
          have hch := hran hcr
          rw [mem_cubeHoles_iff] at hch
          rcases hch with ⟨x, hx, rfl | rfl⟩
          · exact (hcxs x hx).1 rfl
          · exact (hcxs x hx).2 rfl
        have hnone : σ.toFun p = none := by
          cases hst : σ.toFun p with
          | none => rfl
          | some j' => exact False.elim (hp_not ((PartialInj.mem_dom_iff_exists σ p).mpr ⟨j', hst⟩))
        refine ⟨by rw [PartialInj.size_insertOrEq_of_none σ p c hcompat hnone, hsz],
          by rw [PartialInj.dom_insertOrEq_of_none σ p c hcompat hnone, hdom],
          by rw [PartialInj.ran_insertOrEq]; exact Finset.insert_subset_insert c hran⟩
      rcases hsub with hpa | hpb
      · obtain ⟨h1, h2, h3⟩ := hstep a ha (fun x hx => ⟨(hdisj x hx).2.1, (hdisj x hx).2.2.1⟩) hpa
        refine ⟨h1, h2, Finset.Subset.trans h3 ?_⟩
        simp only [cubeHoles]
        exact Finset.insert_subset_insert a (Finset.subset_insert b _)
      · obtain ⟨h1, h2, h3⟩ := hstep b hb (fun x hx => ⟨(hdisj x hx).2.2.2.1, (hdisj x hx).2.2.2.2⟩) hpb
        refine ⟨h1, h2, Finset.Subset.trans h3 ?_⟩
        simp only [cubeHoles]
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj')

/-- Restrict `L` along pair `(p, a)` on partial injections `π` with `p ∉ π.dom ∧ a ∉ π.ran`. -/
noncomputable def shiftPair {R : Type} [CommRing R] {m n : Nat}
    (L : PartialInjPoly R m n) (p : Fin m) (a : Fin n) : PartialInjPoly R m n :=
  Finset.univ.sum fun π : PartialInj m n =>
    if h : p ∉ π.dom ∧ a ∉ π.ran then
      L (π.insertOrEq p a (π.compatPair_of_not_mem h.1 h.2)) • injBasis π
    else 0

/-- Coordinate evaluation formula for `shiftPair L p a`. -/
@[simp] theorem shiftPair_apply {R : Type} [CommRing R] {m n : Nat}
    (L : PartialInjPoly R m n) (p : Fin m) (a : Fin n) (π : PartialInj m n) :
    shiftPair L p a π =
      if h : p ∉ π.dom ∧ a ∉ π.ran then
        L (π.insertOrEq p a (π.compatPair_of_not_mem h.1 h.2))
      else 0 := by
  unfold shiftPair
  rw [Finset.sum_apply', Finset.sum_eq_single π]
  · split_ifs <;> simp [injBasis]
  · intro σ _ hne
    split_ifs <;> simp [injBasis, hne]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ π))

/-- Every partial-injection polynomial equals the support sum of `u π • injBasis π`. -/
theorem eq_sum_injBasis {R : Type} [CommRing R] {m n : Nat}
    (u : PartialInjPoly R m n) : u = u.support.sum fun π => u π • injBasis π := by
  ext σ
  rw [Finset.sum_apply']
  by_cases hσ : σ ∈ u.support
  · rw [Finset.sum_eq_single σ]
    · simp [injBasis]
    · intro π _ hne; simp [injBasis, hne.symm]
    · intro hn; exact False.elim (hn hσ)
  · rw [Finsupp.notMem_support_iff.mp hσ]
    symm
    apply Finset.sum_eq_zero
    intro π hπ
    simp [injBasis, show π ≠ σ from fun h => hσ (h ▸ hπ)]

/-- If `i ∉ π.dom`, then `π.toFun i = none`. -/
theorem toFun_eq_none_of_not_mem {m n : Nat} (π : PartialInj m n) {i : Fin m}
    (hi : i ∉ π.dom) : π.toFun i = none := by
  cases hs : π.toFun i with
  | none => rfl
  | some j => exact False.elim (hi ((PartialInj.mem_dom_iff_exists π i).mpr ⟨j, hs⟩))

/-- Every element in `(mulVar i j u).support` arises from inserting `(i, j)` into `u.support`. -/
theorem mem_support_mulVar_exists {R : Type} [CommRing R] {m n : Nat}
    {i : Fin m} {j : Fin n} {u : PartialInjPoly R m n} {σ : PartialInj m n}
    (hσ : σ ∈ (mulVar i j u).support) :
    ∃ τ ∈ u.support, ∃ hc : τ.CompatPair i j, σ = τ.insertOrEq i j hc := by
  by_contra hnone; push Not at hnone
  apply (Finsupp.mem_support_iff.mp hσ)
  rw [mulVar, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, Finset.sum_apply']
  apply Finset.sum_eq_zero
  intro τ hτ
  simp only [Finsupp.smul_apply, mulVarBasis]
  split_ifs with hc
  · simp [show τ.insertOrEq i j hc ≠ σ from fun h => hnone τ hτ hc h.symm]
  · simp

/-- Inserting `(i, h)` at an unused pigeon `i ∉ σ.dom` and erasing `i` recovers `σ`. -/
theorem erase_insertOrEq_self {m n : Nat} (σ : PartialInj m n) {i : Fin m} {h : Fin n}
    (hi : i ∉ σ.dom) (hc : σ.CompatPair i h) : (σ.insertOrEq i h hc).erase i = σ := by
  have hnone := toFun_eq_none_of_not_mem σ hi
  ext i'
  by_cases hii : i' = i
  · subst hii; simp [hnone]
  · simp [PartialInj.erase_toFun_ne, PartialInj.insertOrEq_toFun_ne, hii]

/-- Every support element `π` of `shiftPair L p a` satisfies `p ∉ π.dom ∧ a ∉ π.ran`. -/
theorem mem_support_shiftPair_not_dom {R : Type} [CommRing R] {m n : Nat}
    {L : PartialInjPoly R m n} {p : Fin m} {a : Fin n} {π : PartialInj m n}
    (hπ : π ∈ (shiftPair L p a).support) : p ∉ π.dom ∧ a ∉ π.ran := by
  have hnz := Finsupp.mem_support_iff.mp hπ
  rw [shiftPair_apply] at hnz
  split_ifs at hnz with hpa
  · exact hpa
  · exact False.elim (hnz rfl)

/-- Adjointness of `mulVar p a` with `shiftPair L p a` under `dot` on `(p, a)`-free support. -/
theorem dot_mulVar_eq_dot_shiftPair {R : Type} [CommRing R] {m n : Nat}
    (L : PartialInjPoly R m n) (p : Fin m) (a : Fin n) (w : PartialInjPoly R m n)
    (hw : ∀ π ∈ w.support, p ∉ π.dom ∧ a ∉ π.ran) :
    dot L (mulVar p a w) = dot (shiftPair L p a) w := by
  have hw_sum := eq_sum_injBasis w
  conv_lhs => rw [hw_sum, map_sum, dot_sum_right]
  conv_rhs => rw [hw_sum, dot_sum_right]
  apply Finset.sum_congr rfl
  intro π hπ
  obtain ⟨hp, ha⟩ := hw π hπ
  have hc := π.compatPair_of_not_mem hp ha
  rw [map_smul, dot_smul_right, dot_smul_right, mulVar_injBasis]
  simp only [hc, ↓reduceDIte, dot_injBasis_right, shiftPair_apply]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hp, ha⟩)

/-- Coordinate formula for `mulVar p a u` when `u` is supported away from pigeon `p`. -/
theorem mulVar_apply_of_not_dom {R : Type} [CommRing R] {m n : Nat}
    (p : Fin m) (a : Fin n) (u : PartialInjPoly R m n)
    (hu : ∀ τ ∈ u.support, p ∉ τ.dom) (σ : PartialInj m n) :
    (mulVar p a u) σ = if σ.toFun p = some a then u (σ.erase p) else 0 := by
  classical
  rw [mulVar, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, Finset.sum_apply']
  by_cases hσ : σ.toFun p = some a
  · simp only [hσ, ↓reduceIte]
    have hc_er : (σ.erase p).CompatPair p a := PartialInj.compatPair_erase σ hσ
    by_cases hmem : σ.erase p ∈ u.support
    · rw [Finset.sum_eq_single (σ.erase p)]
      · simp only [Finsupp.smul_apply, mulVarBasis, hc_er, ↓reduceDIte,
          PartialInj.insertOrEq_erase σ hσ, Finsupp.single_apply, ↓reduceIte,
          smul_eq_mul, mul_one]
      · intro τ hτ hne
        simp only [Finsupp.smul_apply, mulVarBasis]
        split_ifs with hc
        · have hneq : τ.insertOrEq p a hc ≠ σ := by
            intro heq
            have her := congrArg (fun x : PartialInj m n => x.erase p) heq
            rw [erase_insertOrEq_self τ (hu τ hτ) hc] at her
            exact hne her
          simp [hneq]
        · simp
      · intro hnot; exact False.elim (hnot hmem)
    · rw [Finsupp.notMem_support_iff.mp hmem]
      apply Finset.sum_eq_zero
      intro τ hτ
      simp only [Finsupp.smul_apply, mulVarBasis]
      split_ifs with hc
      · have hneq : τ.insertOrEq p a hc ≠ σ := by
          intro heq
          have her := congrArg (fun x : PartialInj m n => x.erase p) heq
          rw [erase_insertOrEq_self τ (hu τ hτ) hc] at her
          exact hmem (her ▸ hτ)
        simp [hneq]
      · simp
  · simp only [hσ, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro τ _
    simp only [Finsupp.smul_apply, mulVarBasis]
    split_ifs with hc
    · have hneq : τ.insertOrEq p a hc ≠ σ := by
        intro heq; apply hσ; rw [← heq, PartialInj.insertOrEq_toFun_self]
      simp [hneq]
    · simp

private theorem dot_vExt_mulVar_cube_aux {R : Type} [CommRing R] {m n : Nat}
    (H : Finset (Fin n)) (π : PartialInj m n) {i p : Fin m} {c : Fin n}
    (hi : i ∉ π.dom) (hpi : p ≠ i) (_hcH : c ∈ H)
    (xs : List (Fin m × Fin n × Fin n)) (hvalid : ValidCubeList H xs)
    (hcxs : ∀ x ∈ xs, c ≠ x.2.1 ∧ c ≠ x.2.2) (hp_not : p ∉ cubePigeons xs)
    (ih : ∀ (π' : PartialInj m n), π'.ran ⊆ H → i ∉ π'.dom → i ∈ cubePigeons xs →
      π'.size + 1 = xs.length → dot (vExt H π' i : PartialInjPoly R m n) (cubeVec xs) = 0)
    (hπH : π.ran ⊆ H) (hi_xs : i ∈ cubePigeons xs) (hsz : π.size + 1 = xs.length + 1) :
    dot (vExt H π i : PartialInjPoly R m n) (mulVar p c (cubeVec xs)) = 0 := by
  have hw : ∀ σ ∈ (cubeVec xs : PartialInjPoly R m n).support, p ∉ σ.dom ∧ c ∉ σ.ran := by
    intro σ hσ
    obtain ⟨_, hdom, hran⟩ := cubeVec_support_prop (R := R) hvalid σ hσ
    refine ⟨by rw [hdom]; exact hp_not, fun hcr => ?_⟩
    have hch := hran hcr
    rw [mem_cubeHoles_iff] at hch
    rcases hch with ⟨x, hx, rfl | rfl⟩
    · exact (hcxs x hx).1 rfl
    · exact (hcxs x hx).2 rfl
  rw [dot_mulVar_eq_dot_shiftPair _ p c _ hw]
  by_cases hpc : π.toFun p = some c
  · let π' := π.erase p
    have hπ'H : π'.ran ⊆ H := by
      intro j hj
      rw [PartialInj.ran_erase π hpc, Finset.mem_erase] at hj
      exact hπH hj.2
    have hi_π' : i ∉ π'.dom := by
      rw [PartialInj.dom_erase, Finset.mem_erase]
      exact fun h => hi h.2
    have hsz' : π'.size + 1 = xs.length := by
      have hse : π'.size + 1 = π.size := PartialInj.size_erase_of_some π hpc
      omega
    have hih := ih π' hπ'H hi_π' hi_xs hsz'
    have hdiff : dot (shiftPair (vExt H π i : PartialInjPoly R m n) p c - vExt H π' i)
        (cubeVec xs) = 0 := by
      apply dot_eq_zero_of_disjoint
      intro σ
      by_cases hσ : σ ∈ (cubeVec xs : PartialInjPoly R m n).support
      · left
        simp only [Finsupp.sub_apply, sub_eq_zero]
        obtain ⟨hpσ, hcσ⟩ := hw σ hσ
        rw [shiftPair_apply]
        split_ifs with hpa
        · let hc_σ := σ.compatPair_of_not_mem hpσ hcσ
          rw [vExt_coeff, vExt_coeff]
          congr 1
          apply propext
          constructor
          · rintro ⟨k, hk, hkc, heq⟩
            rw [Finset.mem_sdiff] at hk
            have hk_ran' : k ∈ H \ π'.ran := by
              rw [Finset.mem_sdiff, PartialInj.ran_erase π hpc, Finset.mem_erase]
              refine ⟨hk.1, fun h => hk.2 h.2⟩
            have hkc' : π'.CompatPair i k :=
              π'.compatPair_of_not_mem hi_π' (Finset.mem_sdiff.mp hk_ran').2
            refine ⟨k, hk_ran', hkc', ?_⟩
            have heq' := congrArg (fun x : PartialInj m n => x.erase p) heq
            have hσnone : σ.toFun p = none := by
              cases hs : σ.toFun p with
              | none => rfl
              | some j' =>
                  exact False.elim (hpσ ((PartialInj.mem_dom_iff_exists σ p).mpr ⟨j', hs⟩))
            have hlhs : (σ.insertOrEq p c hc_σ).erase p = σ := by
              ext i'
              by_cases hii : i' = p
              · subst hii; simp [hσnone]
              · simp [PartialInj.erase_toFun_ne, PartialInj.insertOrEq_toFun_ne, hii]
            have hrhs : (π.insertOrEq i k hkc).erase p = π'.insertOrEq i k hkc' := by
              ext i'
              by_cases hii : i' = p
              · subst hii
                rw [PartialInj.erase_toFun_self, PartialInj.insertOrEq_toFun_ne _ k hkc' hpi,
                  PartialInj.erase_toFun_self]
              · by_cases hi'i : i' = i
                · subst hi'i
                  rw [PartialInj.erase_toFun_ne _ hii, PartialInj.insertOrEq_toFun_self,
                    PartialInj.insertOrEq_toFun_self]
                · rw [PartialInj.erase_toFun_ne _ hii, PartialInj.insertOrEq_toFun_ne _ k hkc hi'i,
                    PartialInj.insertOrEq_toFun_ne _ k hkc' hi'i, PartialInj.erase_toFun_ne _ hii]
            rw [hlhs, hrhs] at heq'
            exact heq'
          · rintro ⟨k, hk, hkc', heq⟩
            rw [Finset.mem_sdiff] at hk
            have hkn : k ≠ c := by
              intro hkc_eq
              rw [← hkc_eq] at hcσ
              apply hcσ
              rw [heq]
              exact (PartialInj.mem_ran _ k).mpr
                ⟨i, PartialInj.insertOrEq_toFun_self π' i k hkc'⟩
            have hk_ran : k ∈ H \ π.ran := by
              rw [Finset.mem_sdiff]
              refine ⟨hk.1, fun h => hk.2 ?_⟩
              rw [PartialInj.ran_erase π hpc, Finset.mem_erase]
              exact ⟨hkn, h⟩
            have hkc : π.CompatPair i k :=
              π.compatPair_of_not_mem hi (Finset.mem_sdiff.mp hk_ran).2
            refine ⟨k, hk_ran, hkc, ?_⟩
            ext i'
            by_cases hii : i' = p
            · subst hii
              rw [PartialInj.insertOrEq_toFun_self,
                PartialInj.insertOrEq_toFun_ne _ k hkc hpi, hpc]
            · have hσ_er := congrArg (fun x : PartialInj m n => x.toFun i') heq
              rw [PartialInj.insertOrEq_toFun_ne _ c hc_σ hii, hσ_er]
              by_cases hi'i : i' = i
              · subst hi'i
                rw [PartialInj.insertOrEq_toFun_self, PartialInj.insertOrEq_toFun_self]
              · rw [PartialInj.insertOrEq_toFun_ne _ k hkc' hi'i,
                  PartialInj.insertOrEq_toFun_ne _ k hkc hi'i,
                  PartialInj.erase_toFun_ne _ hii]
        · exact False.elim (hpa ⟨hpσ, hcσ⟩)
      · right
        exact Finsupp.notMem_support_iff.mp hσ
    rw [dot_sub_left, hih, sub_zero] at hdiff
    exact hdiff
  · apply dot_eq_zero_of_disjoint
    intro σ
    by_cases hσ : σ ∈ (cubeVec xs : PartialInjPoly R m n).support
    · left
      obtain ⟨hpσ, hcσ⟩ := hw σ hσ
      rw [shiftPair_apply]
      split_ifs with hpa
      · by_contra hnz
        have hsub := vExt_support_subset H π hi hπH hnz
        have her := congrArg (fun x : PartialInj m n => x.toFun p) hsub.2.2.2
        rw [PartialInj.erase_toFun_ne _ hpi, PartialInj.insertOrEq_toFun_self] at her
        exact hpc her.symm
      · exact False.elim (hpa ⟨hpσ, hcσ⟩)
    · right
      exact Finsupp.notMem_support_iff.mp hσ

/-- Extension vector `vExt H π i` is orthogonal to all valid `(π.size + 1)`-cubes over `H`. -/
theorem dot_cubeVec_vExt_eq_zero {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n))
    : ∀ {xs : List (Fin m × Fin n × Fin n)}, ValidCubeList H xs →
      ∀ (π : PartialInj m n) (i : Fin m),
        π.ran ⊆ H → i ∉ π.dom → π.size + 1 = xs.length →
        dot (vExt H π i : PartialInjPoly R m n) (cubeVec xs) = 0
  | [], _, π, i, _, _, hsz => by simp at hsz
  | (p, a, b) :: xs, ⟨ha, hb, hab, hdisj, hrest⟩, π, i, hπH, hi, hsz => by
      by_cases hdom : insert i π.dom = insert p (cubePigeons xs)
      · by_cases hpi : p = i
        · subst hpi
          have hp_not : p ∉ cubePigeons xs := by
            rw [mem_cubePigeons_iff]
            rintro ⟨x, hx, rfl⟩
            exact (hdisj x hx).1 rfl
          have hwa : ∀ σ ∈ (cubeVec xs : PartialInjPoly R m n).support,
              p ∉ σ.dom ∧ a ∉ σ.ran := by
            intro σ hσ
            obtain ⟨_, hdomσ, hranσ⟩ := cubeVec_support_prop (R := R) hrest σ hσ
            refine ⟨by rw [hdomσ]; exact hp_not, fun har => ?_⟩
            have hch := hranσ har
            rw [mem_cubeHoles_iff] at hch
            rcases hch with ⟨x, hx, rfl | rfl⟩
            · exact (hdisj x hx).2.1 rfl
            · exact (hdisj x hx).2.2.1 rfl
          have hwb : ∀ σ ∈ (cubeVec xs : PartialInjPoly R m n).support,
              p ∉ σ.dom ∧ b ∉ σ.ran := by
            intro σ hσ
            obtain ⟨_, hdomσ, hranσ⟩ := cubeVec_support_prop (R := R) hrest σ hσ
            refine ⟨by rw [hdomσ]; exact hp_not, fun hbr => ?_⟩
            have hch := hranσ hbr
            rw [mem_cubeHoles_iff] at hch
            rcases hch with ⟨x, hx, rfl | rfl⟩
            · exact (hdisj x hx).2.2.2.1 rfl
            · exact (hdisj x hx).2.2.2.2 rfl
          rw [cubeVec, dot_sub_right, dot_mulVar_eq_dot_shiftPair _ p a _ hwa,
            dot_mulVar_eq_dot_shiftPair _ p b _ hwb, ← dot_sub_left]
          apply dot_eq_zero_of_disjoint
          intro σ
          by_cases hσ : σ ∈ (cubeVec xs : PartialInjPoly R m n).support
          · left
            simp only [Finsupp.sub_apply, sub_eq_zero]
            obtain ⟨hpσ, haσ⟩ := hwa σ hσ
            have hbσ := (hwb σ hσ).2
            rw [shiftPair_apply, shiftPair_apply]
            split_ifs with h1 h2
            · by_cases hsp : σ = π
              · subst hsp
                rw [vExt_coeff, vExt_coeff]
                have ha_mem : a ∈ H \ σ.ran := Finset.mem_sdiff.mpr ⟨ha, haσ⟩
                have hb_mem : b ∈ H \ σ.ran := Finset.mem_sdiff.mpr ⟨hb, hbσ⟩
                have hca : σ.CompatPair p a := σ.compatPair_of_not_mem hpσ haσ
                have hcb : σ.CompatPair p b := σ.compatPair_of_not_mem hpσ hbσ
                have h1e : ∃ j ∈ H \ σ.ran, ∃ hc : σ.CompatPair p j,
                    σ.insertOrEq p a hca = σ.insertOrEq p j hc := ⟨a, ha_mem, hca, rfl⟩
                have h2e : ∃ j ∈ H \ σ.ran, ∃ hc : σ.CompatPair p j,
                    σ.insertOrEq p b hcb = σ.insertOrEq p j hc := ⟨b, hb_mem, hcb, rfl⟩
                simp only [h1e, h2e, ↓reduceIte]
              · have hz1 : (vExt H π p : PartialInjPoly R m n)
                    (σ.insertOrEq p a (σ.compatPair_of_not_mem hpσ haσ)) = 0 := by
                  by_contra hnz
                  have hsub := vExt_support_subset H π hi hπH hnz
                  rw [erase_insertOrEq_self σ hpσ (σ.compatPair_of_not_mem hpσ haσ)] at hsub
                  exact hsp hsub.2.2.2
                have hz2 : (vExt H π p : PartialInjPoly R m n)
                    (σ.insertOrEq p b (σ.compatPair_of_not_mem hpσ hbσ)) = 0 := by
                  by_contra hnz
                  have hsub := vExt_support_subset H π hi hπH hnz
                  rw [erase_insertOrEq_self σ hpσ (σ.compatPair_of_not_mem hpσ hbσ)] at hsub
                  exact hsp hsub.2.2.2
                rw [hz1, hz2]
            · exact False.elim (h2 ⟨hpσ, hbσ⟩)
            · exact False.elim (h1 ⟨hpσ, haσ⟩)
            · exact False.elim (h1 ⟨hpσ, haσ⟩)
          · right; exact Finsupp.notMem_support_iff.mp hσ
        · have hi_xs : i ∈ cubePigeons xs := by
            have hmem : i ∈ insert p (cubePigeons xs) := by
              rw [← hdom]; exact Finset.mem_insert_self i π.dom
            exact (Finset.mem_insert.mp hmem).resolve_left (Ne.symm hpi)
          have hp_not : p ∉ cubePigeons xs := by
            rw [mem_cubePigeons_iff]
            rintro ⟨x, hx, rfl⟩
            exact (hdisj x hx).1 rfl
          have ih_fn : ∀ (π' : PartialInj m n), π'.ran ⊆ H → i ∉ π'.dom → i ∈ cubePigeons xs →
              π'.size + 1 = xs.length →
              dot (vExt H π' i : PartialInjPoly R m n) (cubeVec xs) = 0 := by
            intro π' h1 h2 _ h4
            exact dot_cubeVec_vExt_eq_zero H hrest π' i h1 h2 h4
          rw [cubeVec, dot_sub_right]
          have hca := dot_vExt_mulVar_cube_aux H π hi hpi ha xs hrest
            (fun x hx => ⟨(hdisj x hx).2.1, (hdisj x hx).2.2.1⟩) hp_not ih_fn hπH hi_xs
            (by simpa [List.length_cons] using hsz)
          have hcb := dot_vExt_mulVar_cube_aux H π hi hpi hb xs hrest
            (fun x hx => ⟨(hdisj x hx).2.2.2.1, (hdisj x hx).2.2.2.2⟩) hp_not ih_fn hπH hi_xs
            (by simpa [List.length_cons] using hsz)
          rw [hca, hcb, sub_zero]
      · apply dot_eq_zero_of_disjoint
        intro σ
        by_cases hσ : σ ∈ (cubeVec ((p, a, b) :: xs) : PartialInjPoly R m n).support
        · left
          by_contra hnz
          have hsub := vExt_support_subset H π hi hπH hnz
          have hcs := cubeVec_support_prop (R := R)
            (show ValidCubeList H ((p, a, b) :: xs) from ⟨ha, hb, hab, hdisj, hrest⟩) σ hσ
          exact hdom (hsub.2.2.1.symm.trans hcs.2.1)
        · right; exact Finsupp.notMem_support_iff.mp hσ

/-- Every vector in `N_space F m n r H` is orthogonal to all valid `r`-cubes over `H`. -/
theorem dot_N_space_cubeVec_eq_zero (F : Type) [Field F] {m n r : Nat} (H : Finset (Fin n))
    {v : PartialInjPoly F m n} (hv : v ∈ N_space F m n r H)
    {xs : List (Fin m × Fin n × Fin n)} (hvalid : ValidCubeList H xs) (hlen : xs.length = r) :
    dot v (cubeVec xs) = 0 := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨π, i, hsz, hH, hi, rfl⟩ := hx
      exact dot_cubeVec_vExt_eq_zero H hvalid π i hH hi (hsz.trans hlen.symm)
  | zero => simp [dot]
  | add x y _ _ ihx ihy => rw [dot_add_left, ihx, ihy, add_zero]
  | smul c x _ ihx => rw [dot_smul_left, ihx, mul_zero]

private theorem dual_cubes_peel_h0 (F : Type) [Field F] {m n r : Nat} (H : Finset (Fin n))
    (h₀ : Fin n) (L : PartialInjPoly F m n)
    (hsupp : ∀ π ∈ L.support, π.size = r + 1 ∧ π.ran ⊆ H)
    (hcube : ∀ xs : List (Fin m × Fin n × Fin n),
      ValidCubeList H xs → xs.length = r + 1 → dot L (cubeVec xs) = 0) :
    ∃ corr ∈ N_space F m n (r + 1) H,
      (∀ σ ∈ (L - corr).support, σ.size = r + 1 ∧ σ.ran ⊆ H.erase h₀) ∧
      (∀ xs : List (Fin m × Fin n × Fin n),
        ValidCubeList H xs → xs.length = r + 1 → dot (L - corr) (cubeVec xs) = 0) := by
  let corr : PartialInjPoly F m n :=
    L.support.sum fun π =>
      match π.pickPigeonForHole h₀ with
      | some p => L π • vExt H (π.erase p) p
      | none => 0
  have hcorr_mem : corr ∈ N_space F m n (r + 1) H := by
    apply Submodule.sum_mem
    intro π hπ
    cases hp : π.pickPigeonForHole h₀ with
    | none => simp
    | some p =>
        have hp_to : π.toFun p = some h₀ := (PartialInj.pickPigeonForHole_eq_some_iff π p h₀).mp hp
        obtain ⟨hsz, hran⟩ := hsupp π hπ
        apply Submodule.smul_mem
        apply Submodule.subset_span
        refine ⟨π.erase p, p, by rw [PartialInj.size_erase_of_some π hp_to, hsz], ?_, ?_, rfl⟩
        · intro j hj
          rw [PartialInj.ran_erase π hp_to, Finset.mem_erase] at hj
          exact hran hj.2
        · simp [PartialInj.mem_dom]
  have hcorr_supp : ∀ σ ∈ corr.support, σ.size = r + 1 ∧ σ.ran ⊆ H := by
    intro σ hσ
    have hmem : ∃ π ∈ L.support, ∃ p : Fin m,
        π.pickPigeonForHole h₀ = some p ∧ (vExt H (π.erase p) p : PartialInjPoly F m n) σ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have hc0 : corr σ = 0 := by
        simp only [corr, Finset.sum_apply']
        apply Finset.sum_eq_zero
        intro π hπ
        cases hp : π.pickPigeonForHole h₀ with
        | none => simp
        | some p =>
            simp only [Finsupp.smul_apply, smul_eq_mul]
            rw [hnone π hπ p hp, mul_zero]
      exact (Finsupp.mem_support_iff.mp hσ) hc0
    obtain ⟨π, hπ, p, hp, hnz⟩ := hmem
    have hp_to : π.toFun p = some h₀ := (PartialInj.pickPigeonForHole_eq_some_iff π p h₀).mp hp
    obtain ⟨hsz, hran⟩ := hsupp π hπ
    have hsub := vExt_support_subset H (π.erase p) (by simp [PartialInj.mem_dom])
      (fun j hj => by rw [PartialInj.ran_erase π hp_to, Finset.mem_erase] at hj; exact hran hj.2) hnz
    exact ⟨by rw [hsub.1, PartialInj.size_erase_of_some π hp_to, hsz], hsub.2.1⟩
  have hvanish : ∀ σ : PartialInj m n, h₀ ∈ σ.ran → (L - corr) σ = 0 := by
    intro σ hσ_h0
    rw [Finsupp.sub_apply, sub_eq_zero]
    have hterm : ∀ π ∈ L.support, ∀ p : Fin m, π.pickPigeonForHole h₀ = some p →
        (vExt H (π.erase p) p : PartialInjPoly F m n) σ ≠ 0 → π = σ := by
      intro π hπ p hp hnz
      have hp_to : π.toFun p = some h₀ := (PartialInj.pickPigeonForHole_eq_some_iff π p h₀).mp hp
      have hran' : (π.erase p).ran ⊆ H := by
        intro j hj
        rw [PartialInj.ran_erase π hp_to, Finset.mem_erase] at hj
        exact (hsupp π hπ).2 hj.2
      have hsub := vExt_support_subset H (π.erase p) (by simp [PartialInj.mem_dom]) hran' hnz
      have hσp : σ.toFun p = some h₀ := by
        have hnot_er : h₀ ∉ (σ.erase p).ran := by
          rw [hsub.2.2.2, PartialInj.ran_erase π hp_to]
          exact Finset.notMem_erase _ _
        obtain ⟨p', hp'⟩ := (PartialInj.mem_ran σ h₀).mp hσ_h0
        by_cases hpp' : p' = p
        · subst hpp'; exact hp'
        · exfalso; apply hnot_er
          exact (PartialInj.mem_ran (σ.erase p) h₀).mpr
            ⟨p', by rw [PartialInj.erase_toFun_ne σ hpp']; exact hp'⟩
      have hpeq : π = σ := by
        apply PartialInj.ext
        funext i'
        by_cases hii : i' = p
        · subst hii; rw [hp_to, hσp]
        · have heq' := congrArg (fun τ : PartialInj m n => τ.toFun i') hsub.2.2.2
          simp only [PartialInj.erase_toFun_ne _ hii] at heq'
          exact heq'.symm
      exact hpeq
    by_cases hmem : σ ∈ L.support
    · obtain ⟨p₀, hp₀⟩ := (PartialInj.mem_ran σ h₀).mp hσ_h0
      have hpick : σ.pickPigeonForHole h₀ = some p₀ :=
        (PartialInj.pickPigeonForHole_eq_some_iff σ p₀ h₀).mpr hp₀
      simp only [corr, Finset.sum_apply']
      rw [Finset.sum_eq_single σ]
      · rw [hpick]
        simp only [Finsupp.smul_apply, smul_eq_mul]
        have hcoeff1 : (vExt H (σ.erase p₀) p₀ : PartialInjPoly F m n) σ = 1 := by
          rw [vExt_coeff]
          have hh0_er : h₀ ∈ H \ (σ.erase p₀).ran := by
            rw [Finset.mem_sdiff, PartialInj.ran_erase σ hp₀]
            exact ⟨(hsupp σ hmem).2 hσ_h0, Finset.notMem_erase _ _⟩
          have hex : ∃ j ∈ H \ (σ.erase p₀).ran,
              ∃ hc : (σ.erase p₀).CompatPair p₀ j,
                σ = (σ.erase p₀).insertOrEq p₀ j hc :=
            ⟨h₀, hh0_er, PartialInj.compatPair_erase σ hp₀,
              (PartialInj.insertOrEq_erase σ hp₀).symm⟩
          simp only [hex, ↓reduceIte]
        rw [hcoeff1, mul_one]
      · intro π hπ hne
        cases hp : π.pickPigeonForHole h₀ with
        | none => simp
        | some p =>
            simp only [Finsupp.smul_apply, smul_eq_mul]
            by_cases hnz : (vExt H (π.erase p) p : PartialInjPoly F m n) σ = 0
            · rw [hnz, mul_zero]
            · exact False.elim (hne (hterm π hπ p hp hnz))
      · intro hnot; exact False.elim (hnot hmem)
    · rw [Finsupp.notMem_support_iff.mp hmem]
      symm
      simp only [corr, Finset.sum_apply']
      apply Finset.sum_eq_zero
      intro π hπ
      cases hp : π.pickPigeonForHole h₀ with
      | none => simp
      | some p =>
          simp only [Finsupp.smul_apply, smul_eq_mul]
          by_cases hnz : (vExt H (π.erase p) p : PartialInjPoly F m n) σ = 0
          · rw [hnz, mul_zero]
          · exfalso; exact hmem ((hterm π hπ p hp hnz) ▸ hπ)
  refine ⟨corr, hcorr_mem, ?_, ?_⟩
  · intro σ hσ
    have hsub := Finset.mem_of_subset Finsupp.support_sub hσ
    have hnot_h0 : h₀ ∉ σ.ran := fun h =>
      (Finsupp.mem_support_iff.mp hσ) (hvanish σ h)
    rcases Finset.mem_union.mp hsub with hL | hc
    · exact ⟨(hsupp σ hL).1, fun j hj =>
        Finset.mem_erase.mpr ⟨fun heq => hnot_h0 (heq ▸ hj), (hsupp σ hL).2 hj⟩⟩
    · exact ⟨(hcorr_supp σ hc).1, fun j hj =>
        Finset.mem_erase.mpr ⟨fun heq => hnot_h0 (heq ▸ hj), (hcorr_supp σ hc).2 hj⟩⟩
  · intro xs hvalid hlen
    rw [dot_sub_left, hcube xs hvalid hlen,
      dot_N_space_cubeVec_eq_zero F H hcorr_mem hvalid hlen, sub_zero]

private theorem restrictDom_cube_zero (F : Type) [Field F] {m n r : Nat} (H : Finset (Fin n))
    (L : PartialInjPoly F m n) (P : Finset (Fin m))
    (hcube : ∀ xs : List (Fin m × Fin n × Fin n),
      ValidCubeList H xs → xs.length = r → dot L (cubeVec xs) = 0)
    (xs : List (Fin m × Fin n × Fin n)) (hvalid : ValidCubeList H xs) (hlen : xs.length = r) :
    dot (restrictDom L P) (cubeVec xs) = 0 := by
  by_cases hP : cubePigeons xs = P
  · have heq : dot (restrictDom L P) (cubeVec xs) = dot L (cubeVec xs) := by
      have hdiff : dot (restrictDom L P - L) (cubeVec xs) = 0 := by
        apply dot_eq_zero_of_disjoint
        intro σ
        by_cases hσ : σ ∈ (cubeVec xs : PartialInjPoly F m n).support
        · left
          have hdom := (cubeVec_support_prop (R := F) hvalid σ hσ).2.1
          simp [Finsupp.sub_apply, hdom, hP]
        · right; exact Finsupp.notMem_support_iff.mp hσ
      rw [dot_sub_left, sub_eq_zero] at hdiff
      exact hdiff
    rw [heq]
    exact hcube xs hvalid hlen
  · apply dot_eq_zero_of_disjoint
    intro σ
    by_cases hσ : σ ∈ (cubeVec xs : PartialInjPoly F m n).support
    · left
      have hdom := (cubeVec_support_prop (R := F) hvalid σ hσ).2.1
      simp [hdom, hP]
    · right; exact Finsupp.notMem_support_iff.mp hσ

private theorem restrictDom_in_subspan (F : Type) [Field F] {m n r : Nat}
    (H : Finset (Fin n)) (P : Finset (Fin m)) (g : PartialInjPoly F m n)
    (hgN : g ∈ N_space F m n r H) (hgdom : ∀ π ∈ g.support, π.dom = P) :
    g ∈ Submodule.span F { v : PartialInjPoly F m n |
      ∃ (τ : PartialInj m n) (i : Fin m),
        τ.size + 1 = r ∧ τ.ran ⊆ H ∧ i ∉ τ.dom ∧ insert i τ.dom = P ∧ v = vExt H τ i } := by
  let S_P : Set (PartialInjPoly F m n) := { v |
    ∃ (τ : PartialInj m n) (i : Fin m),
      τ.size + 1 = r ∧ τ.ran ⊆ H ∧ i ∉ τ.dom ∧ insert i τ.dom = P ∧ v = vExt H τ i }
  have hg_eq : restrictDomLM F P g = g := by
    ext σ
    simp only [restrictDomLM, LinearMap.coe_mk, AddHom.coe_mk, restrictDom_apply]
    split_ifs with h
    · rfl
    · symm
      by_contra hnz
      exact h (hgdom σ (Finsupp.mem_support_iff.mpr hnz))
  rw [← hg_eq]
  have hmap : Submodule.map (restrictDomLM F P) (N_space F m n r H) ≤ Submodule.span F S_P := by
    rw [N_space, Submodule.map_span_le]
    rintro _ ⟨τ, i, hsz, hH, hi, rfl⟩
    by_cases hdom : insert i τ.dom = P
    · have hfix : restrictDomLM F P (vExt H τ i : PartialInjPoly F m n) = vExt H τ i := by
        ext σ
        simp only [restrictDomLM, LinearMap.coe_mk, AddHom.coe_mk, restrictDom_apply]
        split_ifs with h
        · rfl
        · symm; by_contra hnz
          exact h ((vExt_support_subset H τ hi hH hnz).2.2.1.trans hdom)
      rw [hfix]
      exact Submodule.subset_span ⟨τ, i, hsz, hH, hi, hdom, rfl⟩
    · have hzero : restrictDomLM F P (vExt H τ i : PartialInjPoly F m n) = 0 := by
        ext σ
        simp only [restrictDomLM, LinearMap.coe_mk, AddHom.coe_mk, restrictDom_apply,
          Finsupp.zero_apply]
        split_ifs with h
        · by_contra hnz
          exact hdom ((vExt_support_subset H τ hi hH hnz).2.2.1.symm.trans h)
        · rfl
      rw [hzero]
      exact Submodule.zero_mem _
  exact hmap (Submodule.mem_map_of_mem hgN)

private theorem lift_step_b (F : Type) [Field F] {m n r : Nat}
    (H : Finset (Fin n)) (h₀ j₀ : Fin n) (_hh₀ : h₀ ∈ H) (hj₀ : j₀ ∈ H.erase h₀)
    (P : Finset (Fin m)) (p₀ : Fin m) (hp₀ : p₀ ∈ P)
    (g : PartialInjPoly F m n) (hgN : g ∈ N_space F m n r ((H.erase h₀).erase j₀))
    (hgdom : ∀ π ∈ g.support, π.dom = P.erase p₀) :
    ∃ G ∈ N_space F m n (r + 1) H,
      (∀ σ : PartialInj m n, h₀ ∉ σ.ran → G σ = (mulVar p₀ j₀ g) σ) ∧
      (∀ σ ∈ G.support, σ.dom = P ∧ σ.ran ⊆ H) := by
  have hg_sub := restrictDom_in_subspan F ((H.erase h₀).erase j₀) (P.erase p₀) g hgN hgdom
  clear hgN hgdom
  induction hg_sub using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨τ, i, hsz, hH₂, hi, hdom_ins, rfl⟩ := hx
      have hp₀_not_er : p₀ ∉ P.erase p₀ := Finset.notMem_erase p₀ P
      have hp₀_not_τ : p₀ ∉ τ.dom := fun h =>
        hp₀_not_er (hdom_ins ▸ Finset.mem_insert_of_mem h)
      have hpi : p₀ ≠ i := fun h =>
        hp₀_not_er (hdom_ins ▸ h ▸ Finset.mem_insert_self p₀ τ.dom)
      have hj₀_not_τ : j₀ ∉ τ.ran := fun h => (Finset.mem_erase.mp (hH₂ h)).1 rfl
      have hcτ := τ.compatPair_of_not_mem hp₀_not_τ hj₀_not_τ
      let τ' := τ.insertOrEq p₀ j₀ hcτ
      have hj₀H : j₀ ∈ H := (Finset.mem_erase.mp hj₀).2
      have hh₀j₀ : h₀ ≠ j₀ := (Finset.mem_erase.mp hj₀).1.symm
      have hτ'_ran : τ'.ran ⊆ H := by
        rw [PartialInj.ran_insertOrEq]
        exact Finset.insert_subset hj₀H
          (Finset.Subset.trans hH₂ (Finset.Subset.trans (Finset.erase_subset _ _)
            (Finset.erase_subset _ _)))
      have hτ'_sz : τ'.size + 1 = r + 1 := by
        have hτnone : τ.toFun p₀ = none := by
          cases hs : τ.toFun p₀ with
          | none => rfl
          | some j' =>
              exact False.elim (hp₀_not_τ ((PartialInj.mem_dom_iff_exists τ p₀).mpr ⟨j', hs⟩))
        rw [PartialInj.size_insertOrEq_of_none τ p₀ j₀ hcτ hτnone]
        omega
      have hi_τ' : i ∉ τ'.dom := by
        have hτnone : τ.toFun p₀ = none := by
          cases hs : τ.toFun p₀ with
          | none => rfl
          | some j' =>
              exact False.elim (hp₀_not_τ ((PartialInj.mem_dom_iff_exists τ p₀).mpr ⟨j', hs⟩))
        rw [PartialInj.dom_insertOrEq_of_none τ p₀ j₀ hcτ hτnone, Finset.mem_insert]
        rintro (rfl | h)
        · exact hpi rfl
        · exact hi h
      refine ⟨vExt H τ' i, Submodule.subset_span ⟨τ', i, hτ'_sz, hτ'_ran, hi_τ', rfl⟩, ?_, ?_⟩
      · intro σ hh₀_not_σ
        have hsup_v : ∀ π ∈ (vExt ((H.erase h₀).erase j₀) τ i : PartialInjPoly F m n).support,
            p₀ ∉ π.dom := by
          intro π hπ
          have hsub := vExt_support_subset ((H.erase h₀).erase j₀) τ hi hH₂
            (Finsupp.mem_support_iff.mp hπ)
          rw [hsub.2.2.1, hdom_ins]
          exact hp₀_not_er
        rw [mulVar_apply_of_not_dom p₀ j₀ _ hsup_v, vExt_coeff, vExt_coeff]
        by_cases hσp₀ : σ.toFun p₀ = some j₀
        · simp only [hσp₀, ↓reduceIte]
          congr 1
          apply propext
          constructor
          · rintro ⟨k, hk, hkc, heq⟩
            rw [Finset.mem_sdiff] at hk
            have hk_ne_h0 : k ≠ h₀ := by
              intro hkh
              apply hh₀_not_σ
              rw [heq, ← hkh]
              exact (PartialInj.mem_ran _ k).mpr
                ⟨i, PartialInj.insertOrEq_toFun_self τ' i k hkc⟩
            have hk_ne_j0 : k ≠ j₀ := by
              intro hkj
              apply hk.2
              rw [hkj, PartialInj.ran_insertOrEq]
              exact Finset.mem_insert_self j₀ τ.ran
            have hk_ran : k ∈ (H.erase h₀).erase j₀ \ τ.ran := by
              rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase]
              refine ⟨⟨hk_ne_j0, hk_ne_h0, hk.1⟩, fun h => hk.2 ?_⟩
              rw [PartialInj.ran_insertOrEq]
              exact Finset.mem_insert_of_mem h
            have hkcτ : τ.CompatPair i k :=
              τ.compatPair_of_not_mem hi (Finset.mem_sdiff.mp hk_ran).2
            refine ⟨k, hk_ran, hkcτ, ?_⟩
            have heq' := congrArg (fun x : PartialInj m n => x.erase p₀) heq
            have hτnone : τ.toFun p₀ = none := by
              cases hs : τ.toFun p₀ with
              | none => rfl
              | some j' =>
                  exact False.elim (hp₀_not_τ ((PartialInj.mem_dom_iff_exists τ p₀).mpr ⟨j', hs⟩))
            have hrhs : (τ'.insertOrEq i k hkc).erase p₀ = τ.insertOrEq i k hkcτ := by
              ext i'
              by_cases hii : i' = p₀
              · subst hii; rw [PartialInj.erase_toFun_self,
                  PartialInj.insertOrEq_toFun_ne _ k hkcτ hpi, hτnone]
              · by_cases hi'i : i' = i
                · subst hi'i
                  rw [PartialInj.erase_toFun_ne _ hii, PartialInj.insertOrEq_toFun_self,
                    PartialInj.insertOrEq_toFun_self]
                · rw [PartialInj.erase_toFun_ne _ hii,
                    PartialInj.insertOrEq_toFun_ne _ k hkc hi'i,
                    PartialInj.insertOrEq_toFun_ne _ k hkcτ hi'i,
                    PartialInj.insertOrEq_toFun_ne _ j₀ hcτ hii]
            exact heq'.trans hrhs
          · rintro ⟨k, hk, hkcτ, heq⟩
            rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase] at hk
            have hk_ran' : k ∈ H \ τ'.ran := by
              rw [Finset.mem_sdiff, PartialInj.ran_insertOrEq, Finset.mem_insert]
              exact ⟨hk.1.2.2, by rintro (rfl | h); exact hk.1.1 rfl; exact hk.2 h⟩
            have hkc' : τ'.CompatPair i k :=
              τ'.compatPair_of_not_mem hi_τ' (Finset.mem_sdiff.mp hk_ran').2
            refine ⟨k, hk_ran', hkc', ?_⟩
            ext i'
            by_cases hii : i' = p₀
            · subst hii
              rw [hσp₀, PartialInj.insertOrEq_toFun_ne _ k hkc' hpi,
                PartialInj.insertOrEq_toFun_self]
            · have heq_fn := congrArg (fun x : PartialInj m n => x.toFun i') heq
              rw [PartialInj.erase_toFun_ne _ hii] at heq_fn
              rw [heq_fn]
              by_cases hi'i : i' = i
              · subst hi'i
                rw [PartialInj.insertOrEq_toFun_self, PartialInj.insertOrEq_toFun_self]
              · rw [PartialInj.insertOrEq_toFun_ne _ k hkcτ hi'i,
                  PartialInj.insertOrEq_toFun_ne _ k hkc' hi'i,
                  PartialInj.insertOrEq_toFun_ne _ j₀ hcτ hii]
        · simp only [hσp₀, ↓reduceIte]
          split_ifs with hex
          · obtain ⟨k, _, hkc, rfl⟩ := hex
            exfalso; apply hσp₀
            rw [PartialInj.insertOrEq_toFun_ne _ k hkc hpi,
              PartialInj.insertOrEq_toFun_self]
          · rfl
      · intro σ hσ
        have hsub := vExt_support_subset H τ' hi_τ' hτ'_ran (Finsupp.mem_support_iff.mp hσ)
        have hτnone : τ.toFun p₀ = none := by
          cases hs : τ.toFun p₀ with
          | none => rfl
          | some j' =>
              exact False.elim (hp₀_not_τ ((PartialInj.mem_dom_iff_exists τ p₀).mpr ⟨j', hs⟩))
        have hdom_σ : σ.dom = P := by
          rw [hsub.2.2.1, PartialInj.dom_insertOrEq_of_none τ p₀ j₀ hcτ hτnone,
            Finset.insert_comm, hdom_ins, Finset.insert_erase hp₀]
        exact ⟨hdom_σ, hsub.2.1⟩
  | zero =>
      refine ⟨0, Submodule.zero_mem _, fun _ _ => by simp, fun σ hσ => by simp at hσ⟩
  | add x y _ _ ihx ihy =>
      obtain ⟨Gx, hxN, hxEq, hxSup⟩ := ihx
      obtain ⟨Gy, hyN, hyEq, hySup⟩ := ihy
      refine ⟨Gx + Gy, Submodule.add_mem _ hxN hyN, ?_, ?_⟩
      · intro σ hh0
        rw [Finsupp.add_apply, hxEq σ hh0, hyEq σ hh0, map_add, Finsupp.add_apply]
      · intro σ hσ
        rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_add hσ) with h1 | h2
        · exact hxSup σ h1
        · exact hySup σ h2
  | smul c x _ ihx =>
      obtain ⟨Gx, hxN, hxEq, hxSup⟩ := ihx
      refine ⟨c • Gx, Submodule.smul_mem _ c hxN, ?_, ?_⟩
      · intro σ hh0
        rw [Finsupp.smul_apply, hxEq σ hh0, map_smul, Finsupp.smul_apply]
      · intro σ hσ
        have hσG : σ ∈ Gx.support := Finsupp.mem_support_iff.mpr fun hz =>
          (Finsupp.mem_support_iff.mp hσ) (by simp [hz])
        exact hxSup σ hσG

private theorem lift_step_c (F : Type) [Field F] {m n r : Nat}
    (H : Finset (Fin n)) (h₀ : Fin n) (hh₀ : h₀ ∈ H)
    (P : Finset (Fin m)) (p : Fin m)
    (h : PartialInjPoly F m n) (hhN : h ∈ N_space F m n r (H.erase h₀))
    (hhdom : ∀ π ∈ h.support, π.dom = P.erase p) :
    mulVar p h₀ h ∈ N_space F m n (r + 1) H := by
  have hh_sub := restrictDom_in_subspan F (H.erase h₀) (P.erase p) h hhN hhdom
  clear hhN hhdom
  induction hh_sub using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨τ, i, hsz, hH₁, hi, hdom_ins, rfl⟩ := hx
      have hp_not_er : p ∉ P.erase p := Finset.notMem_erase p P
      have hp_not_τ : p ∉ τ.dom := fun h =>
        hp_not_er (hdom_ins ▸ Finset.mem_insert_of_mem h)
      have hpi : p ≠ i := fun h =>
        hp_not_er (hdom_ins ▸ h ▸ Finset.mem_insert_self p τ.dom)
      have hh0_not_τ : h₀ ∉ τ.ran := fun h => (Finset.mem_erase.mp (hH₁ h)).1 rfl
      have hcτ := τ.compatPair_of_not_mem hp_not_τ hh0_not_τ
      let τ' := τ.insertOrEq p h₀ hcτ
      have hτ'_ran : τ'.ran ⊆ H := by
        rw [PartialInj.ran_insertOrEq]
        exact Finset.insert_subset hh₀ (Finset.Subset.trans hH₁ (Finset.erase_subset _ _))
      have hτ'_sz : τ'.size + 1 = r + 1 := by
        have hτnone : τ.toFun p = none := by
          cases hs : τ.toFun p with
          | none => rfl
          | some j' =>
              exact False.elim (hp_not_τ ((PartialInj.mem_dom_iff_exists τ p).mpr ⟨j', hs⟩))
        rw [PartialInj.size_insertOrEq_of_none τ p h₀ hcτ hτnone]
        omega
      have hi_τ' : i ∉ τ'.dom := by
        have hτnone : τ.toFun p = none := by
          cases hs : τ.toFun p with
          | none => rfl
          | some j' =>
              exact False.elim (hp_not_τ ((PartialInj.mem_dom_iff_exists τ p).mpr ⟨j', hs⟩))
        rw [PartialInj.dom_insertOrEq_of_none τ p h₀ hcτ hτnone, Finset.mem_insert]
        rintro (rfl | h)
        · exact hpi rfl
        · exact hi h
      have heq : mulVar p h₀ (vExt (H.erase h₀) τ i : PartialInjPoly F m n) = vExt H τ' i := by
        ext σ
        have hsup_v : ∀ π ∈ (vExt (H.erase h₀) τ i : PartialInjPoly F m n).support,
            p ∉ π.dom := by
          intro π hπ
          have hsub := vExt_support_subset (H.erase h₀) τ hi hH₁
            (Finsupp.mem_support_iff.mp hπ)
          rw [hsub.2.2.1, hdom_ins]
          exact hp_not_er
        rw [mulVar_apply_of_not_dom p h₀ _ hsup_v, vExt_coeff, vExt_coeff]
        by_cases hσp : σ.toFun p = some h₀
        · simp only [hσp, ↓reduceIte]
          congr 1
          apply propext
          constructor
          · rintro ⟨k, hk, hkcτ, heq⟩
            rw [Finset.mem_sdiff, Finset.mem_erase] at hk
            have hk_ran' : k ∈ H \ τ'.ran := by
              rw [Finset.mem_sdiff, PartialInj.ran_insertOrEq, Finset.mem_insert]
              exact ⟨hk.1.2, by rintro (rfl | h); exact hk.1.1 rfl; exact hk.2 h⟩
            have hkc' : τ'.CompatPair i k :=
              τ'.compatPair_of_not_mem hi_τ' (Finset.mem_sdiff.mp hk_ran').2
            refine ⟨k, hk_ran', hkc', ?_⟩
            ext i'
            by_cases hii : i' = p
            · subst hii
              rw [hσp, PartialInj.insertOrEq_toFun_ne _ k hkc' hpi,
                PartialInj.insertOrEq_toFun_self]
            · have heq_fn := congrArg (fun x : PartialInj m n => x.toFun i') heq
              rw [PartialInj.erase_toFun_ne _ hii] at heq_fn
              rw [heq_fn]
              by_cases hi'i : i' = i
              · subst hi'i
                rw [PartialInj.insertOrEq_toFun_self, PartialInj.insertOrEq_toFun_self]
              · rw [PartialInj.insertOrEq_toFun_ne _ k hkcτ hi'i,
                  PartialInj.insertOrEq_toFun_ne _ k hkc' hi'i,
                  PartialInj.insertOrEq_toFun_ne _ h₀ hcτ hii]
          · rintro ⟨k, hk, hkc', heq⟩
            rw [Finset.mem_sdiff, PartialInj.ran_insertOrEq, Finset.mem_insert] at hk
            have hkh0 : k ≠ h₀ := fun h => hk.2 (Or.inl h)
            have hk_ran : k ∈ H.erase h₀ \ τ.ran := by
              rw [Finset.mem_sdiff, Finset.mem_erase]
              exact ⟨⟨hkh0, hk.1⟩, fun h => hk.2 (Or.inr h)⟩
            have hkcτ : τ.CompatPair i k :=
              τ.compatPair_of_not_mem hi (Finset.mem_sdiff.mp hk_ran).2
            refine ⟨k, hk_ran, hkcτ, ?_⟩
            have heq' := congrArg (fun x : PartialInj m n => x.erase p) heq
            have hτnone : τ.toFun p = none := by
              cases hs : τ.toFun p with
              | none => rfl
              | some j' =>
                  exact False.elim (hp_not_τ ((PartialInj.mem_dom_iff_exists τ p).mpr ⟨j', hs⟩))
            have hrhs : (τ'.insertOrEq i k hkc').erase p = τ.insertOrEq i k hkcτ := by
              ext i'
              by_cases hii : i' = p
              · subst hii; rw [PartialInj.erase_toFun_self,
                  PartialInj.insertOrEq_toFun_ne _ k hkcτ hpi, hτnone]
              · by_cases hi'i : i' = i
                · subst hi'i
                  rw [PartialInj.erase_toFun_ne _ hii, PartialInj.insertOrEq_toFun_self,
                    PartialInj.insertOrEq_toFun_self]
                · rw [PartialInj.erase_toFun_ne _ hii,
                    PartialInj.insertOrEq_toFun_ne _ k hkc' hi'i,
                    PartialInj.insertOrEq_toFun_ne _ k hkcτ hi'i,
                    PartialInj.insertOrEq_toFun_ne _ h₀ hcτ hii]
            exact heq'.trans hrhs
        · simp only [hσp, ↓reduceIte]
          symm
          split_ifs with hex
          · obtain ⟨k, _, hkc', rfl⟩ := hex
            exfalso; apply hσp
            rw [PartialInj.insertOrEq_toFun_ne _ k hkc' hpi,
              PartialInj.insertOrEq_toFun_self]
          · rfl
      rw [heq]
      exact Submodule.subset_span ⟨τ', i, hτ'_sz, hτ'_ran, hi_τ', rfl⟩
  | zero => simp
  | add x y _ _ ihx ihy =>
      rw [map_add]
      exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ihx

/-- Dual characterization of `N_space`: every vector supported at size `r` in `H` orthogonal to
all valid `r`-cubes in `H` lies in `N_space F m n r H` whenever `2 * r ≤ H.card`. -/
theorem dual_cubes_mem_N (F : Type) [Field F] {m n r : Nat} (H : Finset (Fin n))
    (hr : 2 * r ≤ H.card) (L : PartialInjPoly F m n)
    (hsupp : ∀ π ∈ L.support, π.size = r ∧ π.ran ⊆ H)
    (hcube : ∀ xs : List (Fin m × Fin n × Fin n),
      ValidCubeList H xs → xs.length = r → dot L (cubeVec xs) = 0) :
    L ∈ N_space F m n r H := by
  induction r generalizing H L with
  | zero =>
      have h0 : L (PartialInj.empty m n) = 0 := by
        simpa [cubeVec] using hcube [] trivial rfl
      have hL0 : L = 0 := by
        ext π
        by_cases hπ : π ∈ L.support
        · have hsz : π.size = 0 := (hsupp π hπ).1
          have heq : π = PartialInj.empty m n := by
            ext i
            cases hpi : π.toFun i with
            | none => simp [PartialInj.empty]
            | some j =>
                have hmem : i ∈ π.dom := (PartialInj.mem_dom_iff_exists π i).mpr ⟨j, hpi⟩
                exact False.elim (Finset.card_ne_zero_of_mem hmem hsz)
          rw [heq, h0, Finsupp.zero_apply]
        · exact Finsupp.notMem_support_iff.mp hπ
      rw [hL0]
      exact Submodule.zero_mem _
  | succ r ih =>
      obtain ⟨h₀, hh₀⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
      let H₁ := H.erase h₀
      have hH1_card : 2 * r + 1 ≤ H₁.card := by
        have hc : H₁.card + 1 = H.card := Finset.card_erase_add_one hh₀
        omega
      obtain ⟨corr₁, hcorr₁_mem, hL₁_supp, hL₁_cube⟩ :=
        dual_cubes_peel_h0 F H h₀ L hsupp hcube
      let L₁ := L - corr₁
      have hL₁_sz : ∀ π ∈ L₁.support, π.size = r + 1 := fun π hπ => (hL₁_supp π hπ).1
      have hsum_P := sum_restrictDom_eq L₁ hL₁_sz
      have hL₁_mem : L₁ ∈ N_space F m n (r + 1) H := by
        rw [← hsum_P]
        apply Submodule.sum_mem
        intro P hP
        rw [Finset.mem_filter] at hP
        have hPcard : P.card = r + 1 := hP.2
        obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
        let L_P := restrictDom L₁ P
        have hLP_supp : ∀ π ∈ L_P.support,
            π.size = r + 1 ∧ π.ran ⊆ H₁ ∧ π.dom = P := by
          intro π hπ
          have hnz := Finsupp.mem_support_iff.mp hπ
          simp only [L_P, restrictDom_apply] at hnz
          split_ifs at hnz with hdom
          · have hmem₁ := Finsupp.mem_support_iff.mpr hnz
            exact ⟨(hL₁_supp π hmem₁).1, (hL₁_supp π hmem₁).2, hdom⟩
          · exact False.elim (hnz rfl)
        have hLP_cube : ∀ xs : List (Fin m × Fin n × Fin n),
            ValidCubeList H xs → xs.length = r + 1 → dot L_P (cubeVec xs) = 0 :=
          restrictDom_cube_zero F H L₁ P hL₁_cube
        have hstepB : ∀ j₀ ∈ H₁, ∃ G ∈ N_space F m n (r + 1) H,
            (∀ σ : PartialInj m n, h₀ ∉ σ.ran →
              G σ = (mulVar p₀ j₀ (shiftPair L_P p₀ j₀)) σ) ∧
            (∀ σ ∈ G.support, σ.dom = P ∧ σ.ran ⊆ H) := by
          intro j₀ hj₀
          let H₂ := H₁.erase j₀
          let g := shiftPair L_P p₀ j₀
          have hg_supp : ∀ π ∈ g.support, π.size = r ∧ π.ran ⊆ H₂ ∧ π.dom = P.erase p₀ := by
            intro π hπ
            have hnz := Finsupp.mem_support_iff.mp hπ
            simp only [g, shiftPair_apply] at hnz
            split_ifs at hnz with hpa
            · have hσ_mem := Finsupp.mem_support_iff.mpr hnz
              obtain ⟨hszσ, hranσ, hdomσ⟩ := hLP_supp _ hσ_mem
              have hπnone : π.toFun p₀ = none := by
                cases hs : π.toFun p₀ with
                | none => rfl
                | some j' =>
                    exact False.elim (hpa.1 ((PartialInj.mem_dom_iff_exists π p₀).mpr ⟨j', hs⟩))
              have hcπ := π.compatPair_of_not_mem hpa.1 hpa.2
              have hdom_ins : insert p₀ π.dom = P := by
                rw [← PartialInj.dom_insertOrEq_of_none π p₀ j₀ hcπ hπnone]; exact hdomσ
              have hdomπ : π.dom = P.erase p₀ := by
                rw [← hdom_ins, Finset.erase_insert hpa.1]
              have hranπ : π.ran ⊆ H₂ := by
                intro j hj
                have hj1 : j ∈ H₁ := hranσ (by
                  rw [PartialInj.ran_insertOrEq]; exact Finset.mem_insert_of_mem hj)
                exact Finset.mem_erase.mpr ⟨fun heq => hpa.2 (heq ▸ hj), hj1⟩
              refine ⟨?_, hranπ, hdomπ⟩
              rw [PartialInj.size, hdomπ, Finset.card_erase_of_mem hp₀, hPcard]; omega
            · exact False.elim (hnz rfl)
          have hg_cube : ∀ xs' : List (Fin m × Fin n × Fin n),
              ValidCubeList H₂ xs' → xs'.length = r → dot g (cubeVec xs') = 0 := by
            intro xs' hvalid' hlen'
            by_cases hP' : cubePigeons xs' = P.erase p₀
            · have hp₀_not_xs' : p₀ ∉ cubePigeons xs' := by
                rw [hP']; exact Finset.notMem_erase p₀ P
              have hj₀_not_xs' : j₀ ∉ cubeHoles xs' := fun h =>
                (Finset.mem_erase.mp (cubeHoles_subset hvalid' h)).1 rfl
              have hh₀_not_xs' : h₀ ∉ cubeHoles xs' := fun h =>
                (Finset.mem_erase.mp (Finset.erase_subset _ _ (cubeHoles_subset hvalid' h))).1 rfl
              have hdisj' : ∀ x ∈ xs', p₀ ≠ x.1 ∧
                  j₀ ≠ x.2.1 ∧ j₀ ≠ x.2.2 ∧ h₀ ≠ x.2.1 ∧ h₀ ≠ x.2.2 := by
                intro x hx
                refine ⟨fun h => hp₀_not_xs' ((mem_cubePigeons_iff p₀ xs').mpr ⟨x, hx, h⟩),
                  fun h => hj₀_not_xs' ((mem_cubeHoles_iff j₀ xs').mpr ⟨x, hx, Or.inl h⟩),
                  fun h => hj₀_not_xs' ((mem_cubeHoles_iff j₀ xs').mpr ⟨x, hx, Or.inr h⟩),
                  fun h => hh₀_not_xs' ((mem_cubeHoles_iff h₀ xs').mpr ⟨x, hx, Or.inl h⟩),
                  fun h => hh₀_not_xs' ((mem_cubeHoles_iff h₀ xs').mpr ⟨x, hx, Or.inr h⟩)⟩
              have hj₀H : j₀ ∈ H := (Finset.mem_erase.mp hj₀).2
              have hh₀j₀ : j₀ ≠ h₀ := (Finset.mem_erase.mp hj₀).1
              have hvalid_sub : ValidCubeList H xs' := by
                clear hP' hp₀_not_xs' hj₀_not_xs' hh₀_not_xs' hdisj' hlen'
                induction xs' with
                | nil => trivial
                | cons x xs'' ihxs =>
                    obtain ⟨hxa, hxb, hxab, hxdisj, hxrest⟩ := hvalid'
                    exact ⟨(Finset.erase_subset _ _ (Finset.erase_subset _ _ hxa)),
                      (Finset.erase_subset _ _ (Finset.erase_subset _ _ hxb)),
                      hxab, hxdisj, ihxs hxrest⟩
              have hvalid_ext : ValidCubeList H ((p₀, j₀, h₀) :: xs') :=
                ⟨hj₀H, hh₀, hh₀j₀, hdisj', hvalid_sub⟩
              have hc_ext := hLP_cube ((p₀, j₀, h₀) :: xs') hvalid_ext
                (by simp [hlen'])
              have hw_j0 : ∀ σ ∈ (cubeVec xs' : PartialInjPoly F m n).support,
                  p₀ ∉ σ.dom ∧ j₀ ∉ σ.ran := by
                intro σ hσ
                obtain ⟨_, hdomσ, hranσ⟩ := cubeVec_support_prop (R := F) hvalid' σ hσ
                exact ⟨by rw [hdomσ]; exact hp₀_not_xs', fun h => hj₀_not_xs' (hranσ h)⟩
              have hzero_h0 : dot L_P (mulVar p₀ h₀ (cubeVec xs')) = 0 := by
                apply dot_eq_zero_of_disjoint
                intro σ
                by_cases hσ : σ ∈ (mulVar p₀ h₀ (cubeVec xs' : PartialInjPoly F m n)).support
                · left
                  obtain ⟨τ, _, hc, rfl⟩ := mem_support_mulVar_exists hσ
                  by_contra hnz
                  have hran1 := (hLP_supp _ (Finsupp.mem_support_iff.mpr hnz)).2.1
                  have hh0_ran : h₀ ∈ (τ.insertOrEq p₀ h₀ hc).ran :=
                    (PartialInj.mem_ran _ h₀).mpr ⟨p₀, PartialInj.insertOrEq_toFun_self τ p₀ h₀ hc⟩
                  exact (Finset.mem_erase.mp (hran1 hh0_ran)).1 rfl
                · right; exact Finsupp.notMem_support_iff.mp hσ
              rw [cubeVec, dot_sub_right, hzero_h0, sub_zero] at hc_ext
              rw [← dot_mulVar_eq_dot_shiftPair L_P p₀ j₀ (cubeVec xs') hw_j0]
              exact hc_ext
            · apply dot_eq_zero_of_disjoint
              intro σ
              by_cases hσ : σ ∈ (cubeVec xs' : PartialInjPoly F m n).support
              · left
                have hdomσ := (cubeVec_support_prop (R := F) hvalid' σ hσ).2.1
                by_contra hnz
                exact hP' (hdomσ.symm.trans (hg_supp σ (Finsupp.mem_support_iff.mpr hnz)).2.2)
              · right; exact Finsupp.notMem_support_iff.mp hσ
          have hg_N : g ∈ N_space F m n r H₂ := by
            apply ih H₂
            · have h2c : H₂.card + 1 = H₁.card := Finset.card_erase_add_one hj₀
              omega
            · exact fun π hπ => ⟨(hg_supp π hπ).1, (hg_supp π hπ).2.1⟩
            · exact hg_cube
          exact lift_step_b F H h₀ j₀ hh₀ hj₀ P p₀ hp₀ g hg_N
            (fun π hπ => (hg_supp π hπ).2.2)
        -- Assemble `corr₂ := ∑ j₀ ∈ H₁, G_{j₀}` using `Classical.choose`
        let G_of : Fin n → PartialInjPoly F m n := fun j₀ =>
          if hj₀ : j₀ ∈ H₁ then (hstepB j₀ hj₀).choose else 0
        let corr₂ : PartialInjPoly F m n := H₁.sum G_of
        have hcorr₂_mem : corr₂ ∈ N_space F m n (r + 1) H := by
          apply Submodule.sum_mem
          intro j₀ hj₀
          simp only [hj₀, ↓reduceDIte]
          exact (hstepB j₀ hj₀).choose_spec.1
        let L₂ := L_P - corr₂
        have hL₂_vanish_no_h0 : ∀ σ : PartialInj m n, h₀ ∉ σ.ran → L₂ σ = 0 := by
          intro σ hh0
          rw [Finsupp.sub_apply, sub_eq_zero]
          by_cases hσ_dom : σ.dom = P
          · by_cases hσH : σ.ran ⊆ H
            · have hσH1 : σ.ran ⊆ H₁ := fun j hj =>
                Finset.mem_erase.mpr ⟨fun heq => hh0 (heq ▸ hj), hσH hj⟩
              obtain ⟨jσ, hjσ⟩ : ∃ j, σ.toFun p₀ = some j := by
                have hmem := hσ_dom.symm ▸ hp₀
                exact (PartialInj.mem_dom_iff_exists σ p₀).mp hmem
              have hjσH1 : jσ ∈ H₁ := hσH1 ((PartialInj.mem_ran σ jσ).mpr ⟨p₀, hjσ⟩)
              simp only [corr₂, Finset.sum_apply']
              rw [Finset.sum_eq_single jσ]
              · simp only [G_of, hjσH1, ↓reduceDIte]
                rw [(hstepB jσ hjσH1).choose_spec.2.1 σ hh0]
                rw [mulVar_apply_of_not_dom p₀ jσ _ (fun _ hπ => (mem_support_shiftPair_not_dom hπ).1)]
                simp only [hjσ, ↓reduceIte, shiftPair_apply]
                have hp0_er : p₀ ∉ (σ.erase p₀).dom := by simp [PartialInj.mem_dom]
                have hjσ_er : jσ ∉ (σ.erase p₀).ran := by
                  rw [PartialInj.ran_erase σ hjσ]; exact Finset.notMem_erase _ _
                split_ifs with hpa
                · rw [PartialInj.insertOrEq_erase σ hjσ]
                · exact False.elim (hpa ⟨hp0_er, hjσ_er⟩)
              · intro j hj hjne
                simp only [G_of, hj, ↓reduceDIte]
                rw [(hstepB j hj).choose_spec.2.1 σ hh0]
                rw [mulVar_apply_of_not_dom p₀ j _ (fun _ hπ => (mem_support_shiftPair_not_dom hπ).1)]
                have hneq : σ.toFun p₀ ≠ some j := by rw [hjσ]; intro heq; exact hjne (Option.some.inj heq).symm
                simp [hneq]
              · intro hn; exact False.elim (hn hjσH1)
            · have hLP0 : L_P σ = 0 := by
                by_contra hnz
                exact hσH (Finset.Subset.trans (hLP_supp σ (Finsupp.mem_support_iff.mpr hnz)).2.1
                  (Finset.erase_subset _ _))
              have hc20 : corr₂ σ = 0 := by
                simp only [corr₂, Finset.sum_apply']
                apply Finset.sum_eq_zero
                intro j hj
                simp only [G_of, hj, ↓reduceDIte]
                by_contra hnz
                exact hσH ((hstepB j hj).choose_spec.2.2 σ (Finsupp.mem_support_iff.mpr hnz)).2
              rw [hLP0, hc20]
          · have hLP0 : L_P σ = 0 := by
              by_contra hnz
              exact hσ_dom (hLP_supp σ (Finsupp.mem_support_iff.mpr hnz)).2.2
            have hc20 : corr₂ σ = 0 := by
              simp only [corr₂, Finset.sum_apply']
              apply Finset.sum_eq_zero
              intro j hj
              simp only [G_of, hj, ↓reduceDIte]
              by_contra hnz
              exact hσ_dom ((hstepB j hj).choose_spec.2.2 σ (Finsupp.mem_support_iff.mpr hnz)).1
            rw [hLP0, hc20]
        have hL₂_supp : ∀ σ ∈ L₂.support, σ.dom = P ∧ σ.ran ⊆ H ∧ h₀ ∈ σ.ran := by
          intro σ hσ
          have hnz := Finsupp.mem_support_iff.mp hσ
          have hh0_in : h₀ ∈ σ.ran := by
            by_contra hnot
            exact hnz (hL₂_vanish_no_h0 σ hnot)
          rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_sub hσ) with h1 | h2
          · obtain ⟨_, hran, hdom⟩ := hLP_supp σ h1
            exact ⟨hdom, Finset.Subset.trans hran (Finset.erase_subset _ _), hh0_in⟩
          · have hmem : ∃ j ∈ H₁, σ ∈ (G_of j).support := by
              by_contra hnone; push Not at hnone
              have hz : corr₂ σ = 0 := by
                simp only [corr₂, Finset.sum_apply']
                apply Finset.sum_eq_zero
                intro j hj
                exact Finsupp.notMem_support_iff.mp (hnone j hj)
              exact (Finsupp.mem_support_iff.mp h2) hz
            obtain ⟨j, hj, hσj⟩ := hmem
            simp only [G_of, hj, ↓reduceDIte] at hσj
            obtain ⟨h1, h2⟩ := (hstepB j hj).choose_spec.2.2 σ hσj
            exact ⟨h1, h2, hh0_in⟩
        have hL₂_cube : ∀ xs : List (Fin m × Fin n × Fin n),
            ValidCubeList H xs → xs.length = r + 1 → dot L₂ (cubeVec xs) = 0 := by
          intro xs hvalid hlen
          rw [dot_sub_left, hLP_cube xs hvalid hlen,
            dot_N_space_cubeVec_eq_zero F H hcorr₂_mem hvalid hlen, sub_zero]
        -- Step C: peel `L₂` using `h_p := shiftPair L₂ p h₀` for each `p ∈ P`
        have hL₂_stepC : ∀ p ∈ P, mulVar p h₀ (shiftPair L₂ p h₀) ∈ N_space F m n (r + 1) H := by
          intro p hpP
          let hp := shiftPair L₂ p h₀
          have hp_supp : ∀ π ∈ hp.support, π.size = r ∧ π.ran ⊆ H₁ ∧ π.dom = P.erase p := by
            intro π hπ
            have hnz := Finsupp.mem_support_iff.mp hπ
            simp only [hp, shiftPair_apply] at hnz
            split_ifs at hnz with hpa
            · have hσ_mem := Finsupp.mem_support_iff.mpr hnz
              obtain ⟨hdomσ, hranσ, _⟩ := hL₂_supp _ hσ_mem
              have hπnone := toFun_eq_none_of_not_mem π hpa.1
              have hcπ := π.compatPair_of_not_mem hpa.1 hpa.2
              have hdom_ins : insert p π.dom = P := by
                rw [← PartialInj.dom_insertOrEq_of_none π p h₀ hcπ hπnone]; exact hdomσ
              have hdomπ : π.dom = P.erase p := by rw [← hdom_ins, Finset.erase_insert hpa.1]
              have hranπ : π.ran ⊆ H₁ := by
                intro j hj
                have hjH : j ∈ H := hranσ (by
                  rw [PartialInj.ran_insertOrEq]; exact Finset.mem_insert_of_mem hj)
                exact Finset.mem_erase.mpr ⟨fun heq => hpa.2 (heq ▸ hj), hjH⟩
              refine ⟨?_, hranπ, hdomπ⟩
              rw [PartialInj.size, hdomπ, Finset.card_erase_of_mem hpP, hPcard]; omega
            · exact False.elim (hnz rfl)
          have hp_cube : ∀ xs' : List (Fin m × Fin n × Fin n),
              ValidCubeList H₁ xs' → xs'.length = r → dot hp (cubeVec xs') = 0 := by
            intro xs' hvalid' hlen'
            by_cases hPp : cubePigeons xs' = P.erase p
            · have hp_not_xs' : p ∉ cubePigeons xs' := by
                rw [hPp]; exact Finset.notMem_erase p P
              have hh₀_not_xs' : h₀ ∉ cubeHoles xs' := fun h =>
                (Finset.mem_erase.mp (cubeHoles_subset hvalid' h)).1 rfl
              have hfree : ∃ hf ∈ H₁, hf ∉ cubeHoles xs' := by
                have hc_sdiff : 0 < (H₁ \ cubeHoles xs').card := by
                  have hch := card_cubeHoles_le xs'
                  have hsub_card := Finset.card_sdiff_add_card_inter H₁ (cubeHoles xs')
                  have hinter : (H₁ ∩ cubeHoles xs').card ≤ (cubeHoles xs').card :=
                    Finset.card_le_card Finset.inter_subset_right
                  omega
                obtain ⟨hf, hhf⟩ := Finset.card_pos.mp hc_sdiff
                rw [Finset.mem_sdiff] at hhf
                exact ⟨hf, hhf.1, hhf.2⟩
              obtain ⟨hf, hhfH1, hhf_not_xs'⟩ := hfree
              have hdisj' : ∀ x ∈ xs', p ≠ x.1 ∧
                  h₀ ≠ x.2.1 ∧ h₀ ≠ x.2.2 ∧ hf ≠ x.2.1 ∧ hf ≠ x.2.2 := by
                intro x hx
                refine ⟨fun h => hp_not_xs' ((mem_cubePigeons_iff p xs').mpr ⟨x, hx, h⟩),
                  fun h => hh₀_not_xs' ((mem_cubeHoles_iff h₀ xs').mpr ⟨x, hx, Or.inl h⟩),
                  fun h => hh₀_not_xs' ((mem_cubeHoles_iff h₀ xs').mpr ⟨x, hx, Or.inr h⟩),
                  fun h => hhf_not_xs' ((mem_cubeHoles_iff hf xs').mpr ⟨x, hx, Or.inl h⟩),
                  fun h => hhf_not_xs' ((mem_cubeHoles_iff hf xs').mpr ⟨x, hx, Or.inr h⟩)⟩
              have hhfH : hf ∈ H := (Finset.mem_erase.mp hhfH1).2
              have hh0hf : h₀ ≠ hf := (Finset.mem_erase.mp hhfH1).1.symm
              have hvalid_sub : ValidCubeList H xs' := by
                clear hPp hp_not_xs' hh₀_not_xs' hhf_not_xs' hdisj' hlen' hhfH1
                induction xs' with
                | nil => trivial
                | cons x xs'' ihxs =>
                    obtain ⟨hxa, hxb, hxab, hxdisj, hxrest⟩ := hvalid'
                    exact ⟨Finset.erase_subset _ _ hxa, Finset.erase_subset _ _ hxb,
                      hxab, hxdisj, ihxs hxrest⟩
              have hvalid_ext : ValidCubeList H ((p, h₀, hf) :: xs') :=
                ⟨hh₀, hhfH, hh0hf, hdisj', hvalid_sub⟩
              have hc_ext := hL₂_cube ((p, h₀, hf) :: xs') hvalid_ext (by simp [hlen'])
              have hw_h0 : ∀ σ ∈ (cubeVec xs' : PartialInjPoly F m n).support,
                  p ∉ σ.dom ∧ h₀ ∉ σ.ran := by
                intro σ hσ
                obtain ⟨_, hdomσ, hranσ⟩ := cubeVec_support_prop (R := F) hvalid' σ hσ
                exact ⟨by rw [hdomσ]; exact hp_not_xs', fun h => hh₀_not_xs' (hranσ h)⟩
              have hzero_hf : dot L₂ (mulVar p hf (cubeVec xs')) = 0 := by
                apply dot_eq_zero_of_disjoint
                intro σ
                by_cases hσ : σ ∈ (mulVar p hf (cubeVec xs' : PartialInjPoly F m n)).support
                · left
                  apply hL₂_vanish_no_h0 σ
                  obtain ⟨τ, hτ, hc, rfl⟩ := mem_support_mulVar_exists hσ
                  rw [PartialInj.ran_insertOrEq, Finset.mem_insert]
                  rintro (rfl | h)
                  · exact hh0hf rfl
                  · exact hh₀_not_xs' ((cubeVec_support_prop (R := F) hvalid' τ hτ).2.2 h)
                · right; exact Finsupp.notMem_support_iff.mp hσ
              rw [cubeVec, dot_sub_right, hzero_hf, sub_zero] at hc_ext
              rw [← dot_mulVar_eq_dot_shiftPair L₂ p h₀ (cubeVec xs') hw_h0]
              exact hc_ext
            · apply dot_eq_zero_of_disjoint
              intro σ
              by_cases hσ : σ ∈ (cubeVec xs' : PartialInjPoly F m n).support
              · left
                have hdomσ := (cubeVec_support_prop (R := F) hvalid' σ hσ).2.1
                by_contra hnz
                exact hPp (hdomσ.symm.trans (hp_supp σ (Finsupp.mem_support_iff.mpr hnz)).2.2)
              · right; exact Finsupp.notMem_support_iff.mp hσ
          have hp_N : hp ∈ N_space F m n r H₁ := by
            have hH1_c : 2 * r ≤ H₁.card := by omega
            exact ih H₁ hH1_c hp (fun π hπ => ⟨(hp_supp π hπ).1, (hp_supp π hπ).2.1⟩) hp_cube
          exact lift_step_c F H h₀ hh₀ P p hp hp_N (fun π hπ => (hp_supp π hπ).2.2)
        have hL₂_eq : L₂ = P.sum fun p => mulVar p h₀ (shiftPair L₂ p h₀) := by
          ext σ
          rw [Finset.sum_apply']
          by_cases hσ_mem : σ ∈ L₂.support
          · obtain ⟨hdomσ, _, hh0_ran⟩ := hL₂_supp σ hσ_mem
            obtain ⟨p₀, hp₀_to⟩ := (PartialInj.mem_ran σ h₀).mp hh0_ran
            have hp₀P : p₀ ∈ P := hdomσ ▸ (PartialInj.mem_dom_iff_exists σ p₀).mpr ⟨h₀, hp₀_to⟩
            symm
            rw [Finset.sum_eq_single p₀]
            · rw [mulVar_apply_of_not_dom p₀ h₀ _ (fun _ hπ => (mem_support_shiftPair_not_dom hπ).1)]
              simp only [hp₀_to, ↓reduceIte, shiftPair_apply]
              have hp0_er : p₀ ∉ (σ.erase p₀).dom := by simp [PartialInj.mem_dom]
              have hh0_er : h₀ ∉ (σ.erase p₀).ran := by
                rw [PartialInj.ran_erase σ hp₀_to]; exact Finset.notMem_erase _ _
              split_ifs with hpa
              · rw [PartialInj.insertOrEq_erase σ hp₀_to]
              · exact False.elim (hpa ⟨hp0_er, hh0_er⟩)
            · intro p _ hpne
              rw [mulVar_apply_of_not_dom p h₀ _ (fun _ hπ => (mem_support_shiftPair_not_dom hπ).1)]
              have hneq : σ.toFun p ≠ some h₀ := fun heq => hpne (σ.inj heq hp₀_to)
              simp [hneq]
            · intro hnot; exact False.elim (hnot hp₀P)
          · rw [Finsupp.notMem_support_iff.mp hσ_mem]
            symm
            apply Finset.sum_eq_zero
            intro p _
            rw [mulVar_apply_of_not_dom p h₀ _ (fun _ hπ => (mem_support_shiftPair_not_dom hπ).1)]
            split_ifs with hsp
            · rw [shiftPair_apply]
              have hp_er : p ∉ (σ.erase p).dom := by simp [PartialInj.mem_dom]
              have hh0_er : h₀ ∉ (σ.erase p).ran := by
                rw [PartialInj.ran_erase σ hsp]; exact Finset.notMem_erase _ _
              split_ifs with hpa
              · rw [PartialInj.insertOrEq_erase σ hsp]
                exact Finsupp.notMem_support_iff.mp hσ_mem
              · exact False.elim (hpa ⟨hp_er, hh0_er⟩)
            · rfl
        have hLP_eq : L_P = corr₂ + L₂ := by dsimp [L₂]; abel
        change L_P ∈ N_space F m n (r + 1) H
        rw [hLP_eq]
        refine Submodule.add_mem _ hcorr₂_mem ?_
        rw [hL₂_eq]
        exact Submodule.sum_mem _ hL₂_stepC
      have hL_eq : L = corr₁ + L₁ := by dsimp [L₁]; abel
      rw [hL_eq]
      exact Submodule.add_mem _ hcorr₁_mem hL₁_mem

/-! ## Section 4: `M_space`, `generalized_dual_reduction`, and `pigeonDanceReduce` -/

/-- Submodule `W_space F m n k` of partial-injection polynomials supported on size `≤ k`. -/
noncomputable def W_space (F : Type) [Field F] (m n k : Nat) :
    Submodule F (PartialInjPoly F m n) where
  carrier := { u : PartialInjPoly F m n | ∀ π ∈ u.support, π.size ≤ k }
  zero_mem' := fun _ hπ => by simp at hπ
  add_mem' {u v} hu hv π hπ := by
    rcases Finset.mem_union.mp (Finset.mem_of_subset Finsupp.support_add hπ) with h | h
    · exact hu π h
    · exact hv π h
  smul_mem' c {u} hu π hπ := by
    have hπu : π ∈ u.support := Finsupp.mem_support_iff.mpr fun hz =>
      (Finsupp.mem_support_iff.mp hπ) (by simp [hz])
    exact hu π hπu

/-- Membership in `W_space F m n k` characterizes support elements of size `≤ k`. -/
@[simp] theorem mem_W_space_iff (F : Type) [Field F] {m n k : Nat} (u : PartialInjPoly F m n) :
    u ∈ W_space F m n k ↔ ∀ π ∈ u.support, π.size ≤ k := Iff.rfl

/-- `W_space` is monotone in its degree bound `k`. -/
theorem W_space_mono (F : Type) [Field F] {m n k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    W_space F m n k₁ ≤ W_space F m n k₂ :=
  fun _ hu π hπ => Nat.le_trans (hu π hπ) hk

/-- Basis vector `injBasis π` lies in `W_space F m n k` whenever `π.size ≤ k`. -/
theorem injBasis_mem_W_space (F : Type) [Field F] {m n k : Nat} {π : PartialInj m n}
    (hπ : π.size ≤ k) : (injBasis π : PartialInjPoly F m n) ∈ W_space F m n k := by
  intro σ hσ
  have heq := Finsupp.support_single_subset hσ
  simp only [Finset.mem_singleton] at heq
  subst heq
  exact hπ

/-- Multiplying by `mulVar i j` sends `W_space k` into `W_space (k + 1)`. -/
theorem mulVar_mem_W_space (F : Type) [Field F] {m n k : Nat} (i : Fin m) (j : Fin n)
    {u : PartialInjPoly F m n} (hu : u ∈ W_space F m n k) :
    mulVar i j u ∈ W_space F m n (k + 1) := by
  intro σ hσ
  have hex : ∃ π ∈ u.support, ∃ hc : π.CompatPair i j, σ = π.insertOrEq i j hc := by
    by_contra hnone; push Not at hnone
    apply (Finsupp.mem_support_iff.mp hσ)
    rw [mulVar, LinearMap.coe_mk, AddHom.coe_mk, Finsupp.sum, Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro π hπ
    simp only [Finsupp.smul_apply, mulVarBasis]
    split_ifs with hc
    · have hne : π.insertOrEq i j hc ≠ σ := fun h => hnone π hπ hc h.symm
      simp [hne]
    · simp
  obtain ⟨π, hπ, hc, rfl⟩ := hex
  exact Nat.le_trans (PartialInj.size_insertOrEq_le π i j hc) (Nat.add_le_add_right (hu π hπ) 1)

/-- Truncated pigeonhole-axiom ideal `M_space F m n k` spanned by
`injBasis π - vExt Finset.univ π i` for `π.size + 1 ≤ k` and `i ∉ π.dom`. -/
noncomputable def M_space (F : Type) [Field F] (m n k : Nat) :
    Submodule F (PartialInjPoly F m n) :=
  Submodule.span F { v : PartialInjPoly F m n |
    ∃ (π : PartialInj m n) (i : Fin m),
      π.size + 1 ≤ k ∧ i ∉ π.dom ∧ v = injBasis π - vExt Finset.univ π i }

/-- At degree `0`, `M_space F m n 0` is trivial (`⊥`). -/
theorem M_space_zero (F : Type) [Field F] (m n : Nat) : M_space F m n 0 = ⊥ := by
  rw [M_space, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨_, _, hsz, _⟩
  omega

/-- `M_space` is monotone in its degree bound `k`. -/
theorem M_space_mono (F : Type) [Field F] {m n k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    M_space F m n k₁ ≤ M_space F m n k₂ := by
  apply Submodule.span_mono
  rintro v ⟨π, i, hsz, hi, rfl⟩
  exact ⟨π, i, Nat.le_trans hsz hk, hi, rfl⟩

/-- Every element of `M_space F m n k` has support size `≤ k` (`M_space ≤ W_space`). -/
theorem M_space_le_W_space (F : Type) [Field F] (m n k : Nat) :
    M_space F m n k ≤ W_space F m n k := by
  rw [M_space, Submodule.span_le]
  rintro _ ⟨π, i, hsz, hi, rfl⟩
  refine (W_space F m n k).sub_mem (injBasis_mem_W_space F (by omega)) ?_
  intro σ hσ
  have hsub := vExt_support_subset Finset.univ π hi (Finset.subset_univ _)
    (Finsupp.mem_support_iff.mp hσ)
  omega

/-- `mulAllJH Finset.univ i` fixes `injBasis π` whenever `i ∈ π.dom`. -/
theorem mulAllJH_injBasis_of_mem_dom {R : Type} [CommRing R] {m n : Nat}
    (π : PartialInj m n) {i : Fin m} (hi : i ∈ π.dom) :
    mulAllJH Finset.univ i (injBasis π : PartialInjPoly R m n) = injBasis π := by
  obtain ⟨j₀, hj₀⟩ := (PartialInj.mem_dom_iff_exists π i).mp hi
  unfold mulAllJH
  simp only [LinearMap.coe_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single j₀]
  · have hc : π.CompatPair i j₀ := ⟨Or.inr hj₀, fun i' hi' => π.inj hi' hj₀⟩
    rw [mulVar_injBasis]
    simp only [hc, ↓reduceDIte, PartialInj.insertOrEq_eq_self π i j₀ hc hj₀]
  · intro j _ hjne
    rw [mulVar_injBasis]
    split_ifs with h
    · exfalso
      rcases h.1 with hn | hs
      · rw [hn] at hj₀; simp at hj₀
      · rw [hs] at hj₀; exact hjne (Option.some.inj hj₀)
    · rfl
  · intro hn; exact False.elim (hn (Finset.mem_univ j₀))

/-- Operators `mulAllJH H i₁` and `mulAllJH H i₂` commute for all pigeons `i₁, i₂`. -/
theorem mulAllJH_comm {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n)) (i₁ i₂ : Fin m) :
    (mulAllJH (R := R) H i₁).comp (mulAllJH H i₂) =
      (mulAllJH (R := R) H i₂).comp (mulAllJH H i₁) := by
  apply LinearMap.ext
  intro u
  unfold mulAllJH
  simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j₂ _
  apply Finset.sum_congr rfl; intro j₁ _
  exact mulVar_comm i₁ i₂ j₂ j₁ u

/-- `mulVar i₁ j₁` commutes with `mulAllJH H i₂`. -/
theorem mulVar_mulAllJH_comm {R : Type} [CommRing R] {m n : Nat} (H : Finset (Fin n))
    (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) :
    (mulVar (R := R) i₁ j₁).comp (mulAllJH H i₂) =
      (mulAllJH (R := R) H i₂).comp (mulVar i₁ j₁) := by
  apply LinearMap.ext
  intro u
  unfold mulAllJH
  simp only [LinearMap.comp_apply, LinearMap.coe_sum, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl; intro j₂ _
  exact mulVar_comm i₁ i₂ j₁ j₂ u

/-- Multiplying by `mulVar i j` sends `M_space k` into `M_space (k + 1)`. -/
theorem mulVar_mem_M_space (F : Type) [Field F] {m n k : Nat} (i : Fin m) (j : Fin n)
    {u : PartialInjPoly F m n} (hu : u ∈ M_space F m n k) :
    mulVar i j u ∈ M_space F m n (k + 1) := by
  rw [M_space] at hu ⊢
  induction hu using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨π, p, hsz, hp, rfl⟩ := hx
      rw [map_sub, vExt_eq_mulAllJH Finset.univ π hp]
      have hcomm : mulVar i j (mulAllJH Finset.univ p (injBasis π : PartialInjPoly F m n)) =
          mulAllJH Finset.univ p (mulVar i j (injBasis π)) := by
        simpa [LinearMap.comp_apply] using
          LinearMap.congr_fun (mulVar_mulAllJH_comm (R := F) Finset.univ i j p) (injBasis π)
      rw [hcomm, mulVar_injBasis]
      split_ifs with hc
      · set σ := π.insertOrEq i j hc
        have hσsz : σ.size + 1 ≤ k + 1 := by
          have := PartialInj.size_insertOrEq_le π i j hc
          dsimp [σ]; omega
        by_cases hpσ : p ∈ σ.dom
        · rw [mulAllJH_injBasis_of_mem_dom σ hpσ, sub_self]
          exact Submodule.zero_mem _
        · rw [← vExt_eq_mulAllJH Finset.univ σ hpσ]
          exact Submodule.subset_span ⟨σ, p, hσsz, hpσ, rfl⟩
      · simp
  | zero => simp
  | add x y _ _ ihx ihy => rw [map_add]; exact Submodule.add_mem _ ihx ihy
  | smul c x _ ihx => rw [map_smul]; exact Submodule.smul_mem _ c ihx

end PNP.PigeonDance

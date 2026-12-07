/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Data.Set.Lattice.Order
import Mathlib.Order.CompleteLattice.Basic
import Mathlib.Order.Directed
import Mathlib.Order.GaloisConnection.Basic

/-!
# Scott (1976) `Pω` Power-Set Domain, Coding, Continuity, and Graph Retraction

This module formalizes the lattice-theoretic and coding foundations of Dana S. Scott,
*Data Types as Lattices*, *SIAM Journal on Computing* 5(3):522–587 (September 1976),
`doi:10.1137/0205037`, Sections 1–2.

## Prior-Art Credit and Context

Dana Scott introduced inverse-limit models `D_∞` of the untyped `λ`-calculus in 1972 and
subsequently constructed the elementary power-set graph model `Pω` in 1976 (`doi:10.1137/0205037`);
Gordon Plotkin independently studied the closely related flat-domain graph model `T^ω`
(1972/1978). Domain theory and continuous lattices have extensive prior formalizations in
HOLCF/Isabelle, Coq, and Lean, and this module builds directly on Mathlib's
`Order.CompleteLattice`, `Order.Directed`, and `Order.GaloisConnection` interfaces.

## Contents

1. **Power-set domain `Pω = Set ℕ`:** Complete lattice ordered by subset inclusion (`⊥ = ∅`,
   `⊤ = Set.univ`, `sSup = ⋃₀`, `iSup = ⋃`).
2. **Computable Cantor pairing:** `pair n m = (n + m) * (n + m + 1) / 2 + m` together with its
   computable inverse `unpair`, proving bijectivity (`pair_unpair`, `unpair_pair`) and the
   order bounds `n ≤ pair n m` and `m ≤ pair n m`.
3. **Computable finite-subset Gödel enumeration `e_n`:** Binary-bit decoding `finSetOf : ℕ → Finset ℕ`
   and encoding `codeOfFinset : Finset ℕ → ℕ`, proving exact round-trips
   (`finSetOf_codeOfFinset`, `codeOfFinset_finSetOf`), bit-length dominance
   (`lt_code_of_pair_mem_finSet`), and finite-element compactness (`finSet_compact`).
4. **Scott continuity (`ScottCont`, `ScottCont2`):** Finitary characterization
   `f x = ⋃ { f (e_n) | e_n ⊆ x }`, equivalence with preservation of all directed joins
   (`scottCont_iff_directed_sup`), monotonicity, composition, arbitrary supremum closure, and
   joint-versus-separate continuity (`scottCont2_iff_separate`).
5. **Graph theorem and continuous-function retraction `[Pω →_cont Pω] ◁ Pω`:**
   `graph f = { pair n m | m ∈ f (e_n) }` and `pApp u x = { m | ∃ n, pair n m ∈ u ∧ e_n ⊆ x }`,
   proving `pApp (graph f) x = f x` for every Scott-continuous `f`, `ScottCont (pApp u)` for
   every `u`, `u ⊆ graph (pApp u)`, Galois connection `pAppHom ⊣ graphHom`, directed-join
   continuity of `graphHom` and `pAppHom`, and `scott76_graph_retraction_theorem`.
-/

namespace PNP.Scott76PomegaLatticeCore

/-! ## Section 1: The Power-Set Domain `Pω = Set ℕ` -/

/-- Scott's power-set lattice `Pω`, represented as subsets of `ℕ` ordered by inclusion. -/
abbrev Pomega : Type := Set ℕ

/-- `Pω` inherits the standard `CompleteLattice` structure on `Set ℕ`. -/
@[instance_reducible]
def pomegaCompleteLattice : CompleteLattice Pomega := inferInstance

/-- The bottom element of `Pω` is the empty set `∅`. -/
theorem pomega_bot_eq : (⊥ : Pomega) = ∅ := rfl

/-- The top element of `Pω` is the full set `Set.univ`. -/
theorem pomega_top_eq : (⊤ : Pomega) = Set.univ := rfl

/-- The lattice order on `Pω` is subset inclusion. -/
theorem pomega_le_iff (x y : Pomega) : x ≤ y ↔ x ⊆ y := Iff.rfl

/-- Arbitrary suprema in `Pω` are set-theoretic unions. -/
theorem pomega_sSup_eq (S : Set Pomega) : sSup S = ⋃₀ S := Set.sSup_eq_sUnion S

/-- Indexed suprema in `Pω` are indexed unions. -/
theorem pomega_iSup_eq {ι : Sort*} (f : ι → Pomega) : (⨆ i, f i) = ⋃ i, f i := rfl

/-! ## Section 2: Computable Cantor Pairing -/

/-- Triangular number `tri d = d * (d + 1) / 2`. -/
def tri (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Base value `tri 0 = 0`. -/
@[simp] theorem tri_zero : tri 0 = 0 := rfl

/-- Recurrence `tri (d + 1) = tri d + (d + 1)`. -/
theorem tri_succ (d : ℕ) : tri (d + 1) = tri d + (d + 1) := by
  unfold tri
  have hmul : (d + 1) * (d + 1 + 1) = d * (d + 1) + 2 * (d + 1) := by
    rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.two_mul]
    omega
  rw [hmul, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]

/-- `tri` is monotone on `ℕ`. -/
theorem tri_mono {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rw [tri_succ]
    omega

/-- Scott's computable Cantor pairing function `(n, m) = ½(n + m)(n + m + 1) + m`. -/
def pair (n m : ℕ) : ℕ := tri (n + m) + m

/-- Recursive diagonal-subtraction worker inverting Cantor's `pair` without `Nat.sqrt`. -/
def unpairAux (rem d : ℕ) : ℕ × ℕ :=
  if h : rem ≤ d then (d - rem, rem)
  else unpairAux (rem - (d + 1)) (d + 1)
termination_by rem
decreasing_by omega

/-- Computable inverse `unpair : ℕ → ℕ × ℕ` of Cantor pairing `pair`. -/
def unpair (k : ℕ) : ℕ × ℕ := unpairAux k 0

/-- Loop invariant for `unpairAux`: re-pairing its output recovers `rem + tri d`. -/
theorem pair_unpairAux (rem d : ℕ) :
    pair (unpairAux rem d).1 (unpairAux rem d).2 = rem + tri d := by
  induction rem using Nat.strong_induction_on generalizing d with
  | _ rem ih =>
    rw [unpairAux]
    split_ifs with h
    · unfold pair
      have hsum : d - rem + rem = d := Nat.sub_add_cancel h
      rw [hsum]
      omega
    · have hlt : rem - (d + 1) < rem := by omega
      have hrec := ih (rem - (d + 1)) hlt (d + 1)
      rw [hrec, tri_succ]
      omega

/-- Left-right cancellation `pair (unpair k).1 (unpair k).2 = k` for every `k : ℕ`. -/
@[simp] theorem pair_unpair (k : ℕ) : pair (unpair k).1 (unpair k).2 = k := by
  simpa [unpair, tri_zero] using pair_unpairAux k 0

/-- Diagonal-stepping invariant for `unpairAux` on outputs of `pair`. -/
theorem unpairAux_tri_add (k d m : ℕ) (hm : m ≤ d + k) :
    unpairAux (tri (d + k) - tri d + m) d = (d + k - m, m) := by
  induction k generalizing d with
  | zero =>
    have hrem : tri (d + 0) - tri d + m = m := by simp
    rw [hrem, unpairAux]
    have hle : m ≤ d := by simpa using hm
    simp [hle]
  | succ k ih =>
    have htri : tri (d + 1) ≤ tri (d + (k + 1)) := tri_mono (by omega)
    have hstep : tri (d + (k + 1)) - tri d + m =
        (d + 1) + (tri ((d + 1) + k) - tri (d + 1) + m) := by
      have heq : d + (k + 1) = (d + 1) + k := by omega
      rw [heq]
      have h1 : tri (d + 1) = tri d + (d + 1) := tri_succ d
      have h2 : tri (d + 1) ≤ tri ((d + 1) + k) := tri_mono (by omega)
      omega
    rw [unpairAux]
    have hnot : ¬ (tri (d + (k + 1)) - tri d + m ≤ d) := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : tri (d + (k + 1)) - tri d + m - (d + 1) =
        tri ((d + 1) + k) - tri (d + 1) + m := by omega
    rw [hsub]
    have hm' : m ≤ (d + 1) + k := by omega
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ih (d + 1) hm'

/-- Exact inverse identity `unpair (pair n m) = (n, m)` for all `n m : ℕ`. -/
@[simp] theorem unpair_pair (n m : ℕ) : unpair (pair n m) = (n, m) := by
  have h := unpairAux_tri_add (n + m) 0 m (by omega)
  have hrem : tri (0 + (n + m)) - tri 0 + m = pair n m := by
    simp [pair, tri_zero]
  rw [hrem] at h
  simpa [unpair, Nat.add_sub_cancel] using h

/-- Cantor pairing is injective. -/
theorem pair_injective {n₁ m₁ n₂ m₂ : ℕ} (h : pair n₁ m₁ = pair n₂ m₂) :
    n₁ = n₂ ∧ m₁ = m₂ := by
  have hu := congrArg unpair h
  rw [unpair_pair, unpair_pair] at hu
  exact Prod.mk.inj hu

/-- Equality criterion for Cantor pairs. -/
theorem pair_eq_iff (n₁ m₁ n₂ m₂ : ℕ) :
    pair n₁ m₁ = pair n₂ m₂ ↔ n₁ = n₂ ∧ m₁ = m₂ :=
  ⟨pair_injective, fun ⟨hn, hm⟩ => by rw [hn, hm]⟩

/-- The first coordinate is always bounded by its Cantor pair: `n ≤ pair n m`. -/
theorem left_le_pair (n m : ℕ) : n ≤ pair n m := by
  unfold pair tri
  have h1 : 2 * (n + m) ≤ (n + m) * (n + m + 1) := by
    cases hnm : n + m with
    | zero => simp
    | succ k =>
      have hk : 2 ≤ k + 1 + 1 := by omega
      calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm 2 (k + 1)
        _ ≤ (k + 1) * (k + 1 + 1) := Nat.mul_le_mul_left (k + 1) hk
  have h2 : n + m ≤ (n + m) * (n + m + 1) / 2 := by omega
  omega

/-- The second coordinate is always bounded by its Cantor pair: `m ≤ pair n m`. -/
theorem right_le_pair (n m : ℕ) : m ≤ pair n m := by
  unfold pair
  omega

/-! ## Section 3: Computable Finite-Subset Gödel Enumeration `e_n` -/

/-- Recursive `O(log n)` binary-bit decoder producing the finite subset encoded by `n` shifted
by `shift`. -/
def finSetOfAux : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | n + 1, shift =>
    let rest := finSetOfAux ((n + 1) / 2) (shift + 1)
    if (n + 1) % 2 = 1 then insert shift rest else rest
termination_by n => n

/-- Computable finite-subset decoding `finSetOf n = e_n : Finset ℕ`, where `k ∈ finSetOf n`
iff bit `k` of `n` is `1`. -/
def finSetOf (n : ℕ) : Finset ℕ := finSetOfAux n 0

/-- The `Pω` element `e_n = (finSetOf n : Set ℕ)` represented by natural number `n`. -/
def finSet (n : ℕ) : Pomega := (finSetOf n : Set ℕ)

/-- Computable binary-sum encoding `codeOfFinset F = ∑ k ∈ F, 2 ^ k` of a finite subset of `ℕ`. -/
def codeOfFinset (F : Finset ℕ) : ℕ := F.sum (fun k => 2 ^ k)

/-- Bit-membership characterization of `finSetOfAux`. -/
theorem mem_finSetOfAux (n shift k : ℕ) :
    k ∈ finSetOfAux n shift ↔ shift ≤ k ∧ n.testBit (k - shift) = true := by
  induction n using Nat.strong_induction_on generalizing shift k with
  | _ n ih =>
    cases n with
    | zero =>
      simp [finSetOfAux]
    | succ m =>
      rw [finSetOfAux]
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hrec := ih ((m + 1) / 2) hlt (shift + 1) k
      by_cases hpar : (m + 1) % 2 = 1
      · simp only [hpar, ↓reduceIte, Finset.mem_insert, hrec]
        by_cases hkeq : k = shift
        · subst hkeq
          simp [Nat.testBit_zero, hpar]
        · constructor
          · rintro (rfl | ⟨hle, hbit⟩)
            · exact (hkeq rfl).elim
            · refine ⟨by omega, ?_⟩
              have hsub : k - shift = (k - (shift + 1)) + 1 := by omega
              rw [hsub, Nat.testBit_succ]
              exact hbit
          · rintro ⟨hle, hbit⟩
            right
            have hle' : shift + 1 ≤ k := by omega
            refine ⟨hle', ?_⟩
            have hsub : k - shift = (k - (shift + 1)) + 1 := by omega
            rw [hsub, Nat.testBit_succ] at hbit
            exact hbit
      · simp only [hpar, ↓reduceIte, hrec]
        by_cases hkeq : k = shift
        · subst hkeq
          have hmod0 : (m + 1) % 2 = 0 := by omega
          simp [Nat.testBit_zero, hmod0]
        · constructor
          · rintro ⟨hle, hbit⟩
            refine ⟨by omega, ?_⟩
            have hsub : k - shift = (k - (shift + 1)) + 1 := by omega
            rw [hsub, Nat.testBit_succ]
            exact hbit
          · rintro ⟨hle, hbit⟩
            have hle' : shift + 1 ≤ k := by omega
            refine ⟨hle', ?_⟩
            have hsub : k - shift = (k - (shift + 1)) + 1 := by omega
            rw [hsub, Nat.testBit_succ] at hbit
            exact hbit

/-- Exact bit membership in `finSetOf n`: `k ∈ finSetOf n ↔ n.testBit k = true`. -/
theorem mem_finSetOf (n k : ℕ) : k ∈ finSetOf n ↔ n.testBit k = true := by
  simpa [finSetOf] using mem_finSetOfAux n 0 k

/-- Exact bit membership in `finSet n`: `k ∈ finSet n ↔ n.testBit k = true`. -/
theorem mem_finSet (n k : ℕ) : k ∈ finSet n ↔ n.testBit k = true :=
  mem_finSetOf n k

/-- Code `0` decodes to the empty finite set `e_0 = ∅`. -/
@[simp] theorem finSetOf_zero : finSetOf 0 = ∅ := by
  simp [finSetOf, finSetOfAux]

/-- Code `0` denotes `∅` in `Pω`. -/
@[simp] theorem finSet_zero : finSet 0 = ∅ := by
  simp [finSet]

/-- Every member `k ∈ finSet n` satisfies `2 ^ k ≤ n`. -/
theorem two_pow_le_of_mem_finSet {n k : ℕ} (h : k ∈ finSet n) : 2 ^ k ≤ n := by
  rw [mem_finSet] at h
  have hne : n / 2 ^ k ≠ 0 := by
    intro hdiv
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv] at h
    simp at h
  have hge : 1 ≤ n / 2 ^ k := Nat.pos_of_ne_zero hne
  have hmul := Nat.mul_le_mul_left (2 ^ k) hge
  calc 2 ^ k = 2 ^ k * 1 := (Nat.mul_one _).symm
    _ ≤ 2 ^ k * (n / 2 ^ k) := hmul
    _ ≤ n := Nat.mul_div_le n (2 ^ k)

/-- Every member `k ∈ finSet n` is strictly smaller than the code `n`. -/
theorem lt_of_mem_finSet {n k : ℕ} (h : k ∈ finSet n) : k < n :=
  lt_of_lt_of_le (Nat.lt_two_pow_self (n := k)) (two_pow_le_of_mem_finSet h)

/-- Key rank-decrease inequality for Scott–Park fixed-point induction:
whenever `pair n m ∈ finSet k`, we have `n < k` strictly. -/
theorem lt_code_of_pair_mem_finSet {n m k : ℕ} (h : pair n m ∈ finSet k) : n < k :=
  lt_of_le_of_lt (left_le_pair n m) (lt_of_mem_finSet h)

/-- Adding an unset bit `2 ^ k` sets bit `k` and leaves all other bits unchanged. -/
theorem testBit_two_pow_add {m k : ℕ} (hm : m.testBit k = false) (j : ℕ) :
    (2 ^ k + m).testBit j = (decide (j = k) || m.testBit j) := by
  induction k generalizing m j with
  | zero =>
    have hpar : m % 2 = 0 := by
      rw [Nat.testBit_zero] at hm
      have hne : m % 2 ≠ 1 := by
        intro h1
        rw [h1] at hm
        simp at hm
      omega
    cases j with
    | zero =>
      have hpar' : (1 + m) % 2 = 1 := by omega
      simp [Nat.testBit_zero, hpar']
    | succ j =>
      have hdiv : (1 + m) / 2 = m / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  | succ k ih =>
    have hm' : (m / 2).testBit k = false := by
      rwa [Nat.testBit_succ] at hm
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [Nat.pow_succ, Nat.mul_comm]
    cases j with
    | zero =>
      have hpar : (2 ^ (k + 1) + m) % 2 = m % 2 := by
        rw [hpow]
        omega
      simp [Nat.testBit_zero, hpar]
    | succ j =>
      have hdiv : (2 ^ (k + 1) + m) / 2 = 2 ^ k + m / 2 := by
        rw [hpow]
        omega
      rw [Nat.testBit_succ, hdiv, ih hm' j, Nat.testBit_succ]
      simp

/-- Bit `j` of `codeOfFinset F` is `1` iff `j ∈ F`. -/
theorem testBit_codeOfFinset (F : Finset ℕ) (j : ℕ) :
    (codeOfFinset F).testBit j = decide (j ∈ F) := by
  classical
  induction F using Finset.induction_on generalizing j with
  | empty =>
    simp [codeOfFinset]
  | @insert k s hk ih =>
    unfold codeOfFinset
    rw [Finset.sum_insert hk]
    have hm : (codeOfFinset s).testBit k = false := by
      rw [ih k]
      simp [hk]
    have hadd := testBit_two_pow_add hm j
    change (2 ^ k + codeOfFinset s).testBit j = decide (j ∈ insert k s)
    rw [hadd, ih j]
    by_cases hjk : j = k
    · subst hjk
      simp
    · simp [hjk]

/-- Round-trip identity `finSetOf (codeOfFinset F) = F` for every finite set `F : Finset ℕ`. -/
@[simp] theorem finSetOf_codeOfFinset (F : Finset ℕ) :
    finSetOf (codeOfFinset F) = F := by
  ext k
  rw [mem_finSetOf, testBit_codeOfFinset]
  simp

/-- Round-trip identity `codeOfFinset (finSetOf n) = n` for every code `n : ℕ`. -/
@[simp] theorem codeOfFinset_finSetOf (n : ℕ) :
    codeOfFinset (finSetOf n) = n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_codeOfFinset]
  by_cases h : n.testBit j = true
  · have hm : j ∈ finSetOf n := (mem_finSetOf n j).mpr h
    simp [h, hm]
  · have hf : n.testBit j = false := Bool.eq_false_iff.mpr h
    have hm : j ∉ finSetOf n := by
      rw [mem_finSetOf]
      exact h
    simp [hf, hm]

/-- Set-level round-trip `finSet (codeOfFinset F) = (F : Set ℕ)`. -/
@[simp] theorem finSet_codeOfFinset (F : Finset ℕ) :
    finSet (codeOfFinset F) = (F : Set ℕ) := by
  simp [finSet]

/-- The finite-subset enumeration `n ↦ finSet n` is injective. -/
theorem finSet_injective {m n : ℕ} (h : finSet m = finSet n) : m = n := by
  have hfs : finSetOf m = finSetOf n := by
    ext k
    have hk := congrArg (fun s : Set ℕ => k ∈ s) h
    simpa [finSet] using hk
  rw [← codeOfFinset_finSetOf m, ← codeOfFinset_finSetOf n, hfs]

/-- Singleton code: `finSet (codeOfFinset {k}) = {k}`. -/
theorem finSet_singleton (k : ℕ) : finSet (codeOfFinset {k}) = {k} := by
  simp [finSet]

/-- Union code: finite subsets are closed under binary union via `codeOfFinset`. -/
theorem finSet_union (n₁ n₂ : ℕ) :
    finSet (codeOfFinset (finSetOf n₁ ∪ finSetOf n₂)) = finSet n₁ ∪ finSet n₂ := by
  ext k
  simp [finSet]

/-- Every `Finset ℕ` appears as `finSet n` for an explicit code `n`. -/
theorem exists_code_of_finset (F : Finset ℕ) : ∃ n : ℕ, finSet n = (F : Set ℕ) :=
  ⟨codeOfFinset F, finSet_codeOfFinset F⟩

/-! ## Section 4: Directed Sets, Compactness, and Scott Continuity -/

/-- A subset `D ⊆ Pω` is directed if it is nonempty and every pair has an upper bound in `D`. -/
def IsDirectedSet (D : Set Pomega) : Prop :=
  D.Nonempty ∧ ∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, x ⊆ z ∧ y ⊆ z

/-- `IsDirectedSet` agrees with Mathlib's `D.Nonempty ∧ DirectedOn (· ⊆ ·) D`. -/
theorem isDirectedSet_iff_directedOn (D : Set Pomega) :
    IsDirectedSet D ↔ D.Nonempty ∧ DirectedOn (· ⊆ ·) D :=
  Iff.rfl

/-- Every finite subset contained in the union of a directed family is already contained in a
single member of that family. -/
theorem finset_subset_sUnion_of_directed {D : Set Pomega} (hD : IsDirectedSet D)
    (F : Finset ℕ) (hF : (F : Set ℕ) ⊆ ⋃₀ D) :
    ∃ x ∈ D, (F : Set ℕ) ⊆ x := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    rcases hD.1 with ⟨x, hx⟩
    exact ⟨x, hx, by simp⟩
  | @insert k s _ ih =>
    have hk : k ∈ ⋃₀ D := hF (by simp)
    rcases hk with ⟨x₁, hx₁, hkx₁⟩
    have hs : (s : Set ℕ) ⊆ ⋃₀ D := by
      intro m hm
      exact hF (by simp [hm])
    rcases ih hs with ⟨x₂, hx₂, hsx₂⟩
    rcases hD.2 x₁ hx₁ x₂ hx₂ with ⟨z, hz, hx₁z, hx₂z⟩
    refine ⟨z, hz, ?_⟩
    intro m hm
    simp only [Finset.coe_insert, Set.mem_insert_iff] at hm
    rcases hm with rfl | hms
    · exact hx₁z hkx₁
    · exact hx₂z (hsx₂ hms)

/-- Compactness (finiteness) of basis elements `e_n` in the algebraic lattice `Pω`. -/
theorem finSet_compact {D : Set Pomega} (hD : IsDirectedSet D) (n : ℕ)
    (hn : finSet n ⊆ ⋃₀ D) : ∃ x ∈ D, finSet n ⊆ x :=
  finset_subset_sUnion_of_directed hD (finSetOf n) hn

/-- The directed family of finite approximations `{ e_n | e_n ⊆ x }` below `x : Pω`. -/
def approxFinSets (x : Pomega) : Set Pomega :=
  { y | ∃ n : ℕ, y = finSet n ∧ finSet n ⊆ x }

/-- The finite approximations below any `x : Pω` form a directed family. -/
theorem isDirectedSet_approxFinSets (x : Pomega) : IsDirectedSet (approxFinSets x) := by
  refine ⟨⟨∅, 0, finSet_zero.symm, by rw [finSet_zero]; exact Set.empty_subset x⟩, ?_⟩
  rintro _ ⟨n₁, rfl, h₁⟩ _ ⟨n₂, rfl, h₂⟩
  refine ⟨finSet (codeOfFinset (finSetOf n₁ ∪ finSetOf n₂)), ?_, ?_, ?_⟩
  · refine ⟨codeOfFinset (finSetOf n₁ ∪ finSetOf n₂), rfl, ?_⟩
    rw [finSet_union]
    exact Set.union_subset h₁ h₂
  · rw [finSet_union]
    exact Set.subset_union_left
  · rw [finSet_union]
    exact Set.subset_union_right

/-- Every element `x : Pω` is the directed supremum of its finite approximations. -/
theorem sUnion_approxFinSets (x : Pomega) : ⋃₀ approxFinSets x = x := by
  ext m
  constructor
  · rintro ⟨_, ⟨n, rfl, hn⟩, hm⟩
    exact hn hm
  · intro hm
    refine ⟨{m}, ⟨codeOfFinset {m}, (finSet_singleton m).symm, ?_⟩, rfl⟩
    rw [finSet_singleton]
    exact Set.singleton_subset_iff.mpr hm

/-- Scott continuity on `Pω` (Scott 1976 §1): `f` is completely determined by its values on
finite subsets `e_n`, via `f x = ⋃ { f (e_n) | e_n ⊆ x }`. -/
def ScottCont (f : Pomega → Pomega) : Prop :=
  ∀ x : Pomega, f x = ⋃ (n : ℕ) (_ : finSet n ⊆ x), f (finSet n)

/-- Pointwise membership characterization of Scott continuity. -/
theorem scottCont_iff_mem (f : Pomega → Pomega) :
    ScottCont f ↔ ∀ x m, m ∈ f x ↔ ∃ n : ℕ, finSet n ⊆ x ∧ m ∈ f (finSet n) := by
  constructor
  · intro hf x m
    conv_lhs => rw [hf x]
    simp
  · intro h x
    ext m
    simpa using h x m

/-- Every Scott-continuous function on `Pω` is monotone. -/
theorem scottCont_mono {f : Pomega → Pomega} (hf : ScottCont f) : Monotone f := by
  intro x y hxy m hm
  rw [scottCont_iff_mem] at hf
  rcases (hf x m).mp hm with ⟨n, hn, hfn⟩
  exact (hf y m).mpr ⟨n, hn.trans hxy, hfn⟩

/-- Sufficient criterion for Scott continuity: monotonicity plus finite witnesses for membership. -/
theorem scottCont_of_mono_finWitness {f : Pomega → Pomega} (hmono : Monotone f)
    (hfin : ∀ x m, m ∈ f x → ∃ n : ℕ, finSet n ⊆ x ∧ m ∈ f (finSet n)) :
    ScottCont f := by
  rw [scottCont_iff_mem]
  intro x m
  exact ⟨hfin x m, fun ⟨n, hn, hfn⟩ => hmono hn hfn⟩

/-- Equivalence between finitary Scott continuity and preservation of all directed suprema
(Scott 1976, Theorem 1.2). -/
theorem scottCont_iff_directed_sup (f : Pomega → Pomega) :
    ScottCont f ↔ ∀ D : Set Pomega, IsDirectedSet D → f (⋃₀ D) = ⋃ x ∈ D, f x := by
  constructor
  · intro hf D hD
    have hmono := scottCont_mono hf
    ext m
    constructor
    · intro hm
      rw [scottCont_iff_mem] at hf
      rcases (hf (⋃₀ D) m).mp hm with ⟨n, hn, hfn⟩
      rcases finSet_compact hD n hn with ⟨x, hx, hnx⟩
      exact Set.mem_biUnion hx (hmono hnx hfn)
    · intro hm
      rcases Set.mem_iUnion₂.mp hm with ⟨x, hx, hfx⟩
      exact hmono (Set.subset_sUnion_of_mem hx) hfx
  · intro hdir
    have hmono : Monotone f := by
      intro x y hxy
      let D : Set Pomega := {x, y}
      have hD : IsDirectedSet D := by
        refine ⟨⟨x, by simp [D]⟩, ?_⟩
        intro a ha b hb
        refine ⟨y, by simp [D], ?_, ?_⟩
        · rcases ha with rfl | rfl
          · exact hxy
          · exact le_rfl
        · rcases hb with rfl | rfl
          · exact hxy
          · exact le_rfl
      have hU : ⋃₀ D = y := by
        ext m
        simp only [D, Set.mem_sUnion, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨_, rfl | rfl, hm⟩
          · exact hxy hm
          · exact hm
        · intro hm
          exact ⟨y, Or.inr rfl, hm⟩
      have hfy := hdir D hD
      rw [hU] at hfy
      intro m hm
      rw [hfy]
      exact Set.mem_biUnion (by simp [D]) hm
    intro x
    have hD := isDirectedSet_approxFinSets x
    have hfx := hdir (approxFinSets x) hD
    rw [sUnion_approxFinSets] at hfx
    rw [hfx]
    ext m
    simp only [approxFinSets, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨_, ⟨n, rfl, hn⟩, hm⟩
      exact ⟨n, hn, hm⟩
    · rintro ⟨n, hn, hm⟩
      exact ⟨finSet n, ⟨n, rfl, hn⟩, hm⟩

/-- Indexed form of directed-join preservation for Scott-continuous functions. -/
theorem scottCont_iSup_of_directed {f : Pomega → Pomega} (hf : ScottCont f)
    {ι : Type*} [Nonempty ι] {g : ι → Pomega}
    (hdir : ∀ i j, ∃ k, g i ⊆ g k ∧ g j ⊆ g k) :
    f (⋃ i, g i) = ⋃ i, f (g i) := by
  let D : Set Pomega := Set.range g
  have hD : IsDirectedSet D := by
    refine ⟨Set.range_nonempty g, ?_⟩
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rcases hdir i j with ⟨k, hik, hjk⟩
    exact ⟨g k, ⟨k, rfl⟩, hik, hjk⟩
  have h := (scottCont_iff_directed_sup f).mp hf D hD
  have hU : ⋃₀ D = ⋃ i, g i := Set.sUnion_range g
  rw [hU] at h
  rw [h]
  ext m
  simp [D]

/-- The identity map on `Pω` is Scott-continuous. -/
theorem scottCont_id : ScottCont (fun x : Pomega => x) := by
  apply scottCont_of_mono_finWitness monotone_id
  intro x m hm
  refine ⟨codeOfFinset {m}, ?_, ?_⟩
  · rw [finSet_singleton]
    exact Set.singleton_subset_iff.mpr hm
  · rw [finSet_singleton]
    exact rfl

/-- Every constant function on `Pω` is Scott-continuous. -/
theorem scottCont_const (c : Pomega) : ScottCont (fun _ : Pomega => c) := by
  apply scottCont_of_mono_finWitness monotone_const
  intro x m hm
  exact ⟨0, by simp, hm⟩

/-- Scott-continuous functions are closed under composition. -/
theorem scottCont_comp {f g : Pomega → Pomega} (hf : ScottCont f) (hg : ScottCont g) :
    ScottCont (fun x => f (g x)) := by
  apply scottCont_of_mono_finWitness ((scottCont_mono hf).comp (scottCont_mono hg))
  intro x m hm
  rcases ((scottCont_iff_mem f).mp hf (g x) m).mp hm with ⟨k, hk, hfk⟩
  have hD := isDirectedSet_approxFinSets x
  have hgx : g x = ⋃ y ∈ approxFinSets x, g y := by
    have h := (scottCont_iff_directed_sup g).mp hg (approxFinSets x) hD
    rwa [sUnion_approxFinSets] at h
  let Dg : Set Pomega := g '' approxFinSets x
  have hDg : IsDirectedSet Dg := by
    refine ⟨hD.1.image g, ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rcases hD.2 a ha b hb with ⟨c, hc, hac, hbc⟩
    exact ⟨g c, ⟨c, hc, rfl⟩, scottCont_mono hg hac, scottCont_mono hg hbc⟩
  have hU : ⋃₀ Dg = g x := by
    rw [hgx]
    ext a
    simp [Dg]
  rw [← hU] at hk
  rcases finSet_compact hDg k hk with ⟨_, ⟨_, ⟨n, rfl, hnx⟩, rfl⟩, hkn⟩
  exact ⟨n, hnx, scottCont_mono hf hkn hfk⟩

/-- Pointwise union of two Scott-continuous functions is Scott-continuous. -/
theorem scottCont_union {f g : Pomega → Pomega} (hf : ScottCont f) (hg : ScottCont g) :
    ScottCont (fun x => f x ∪ g x) := by
  apply scottCont_of_mono_finWitness
  · intro x y hxy
    exact Set.union_subset_union (scottCont_mono hf hxy) (scottCont_mono hg hxy)
  · intro x m hm
    rcases hm with hfm | hgm
    · rcases ((scottCont_iff_mem f).mp hf x m).mp hfm with ⟨n, hn, hfn⟩
      exact ⟨n, hn, Or.inl hfn⟩
    · rcases ((scottCont_iff_mem g).mp hg x m).mp hgm with ⟨n, hn, hgn⟩
      exact ⟨n, hn, Or.inr hgn⟩

/-- Pointwise intersection of two Scott-continuous functions is Scott-continuous. -/
theorem scottCont_inter {f g : Pomega → Pomega} (hf : ScottCont f) (hg : ScottCont g) :
    ScottCont (fun x => f x ∩ g x) := by
  apply scottCont_of_mono_finWitness
  · intro x y hxy
    exact Set.inter_subset_inter (scottCont_mono hf hxy) (scottCont_mono hg hxy)
  · intro x m ⟨hfm, hgm⟩
    rcases ((scottCont_iff_mem f).mp hf x m).mp hfm with ⟨n₁, hn₁, hfn₁⟩
    rcases ((scottCont_iff_mem g).mp hg x m).mp hgm with ⟨n₂, hn₂, hgn₂⟩
    let n := codeOfFinset (finSetOf n₁ ∪ finSetOf n₂)
    refine ⟨n, ?_, ?_, ?_⟩
    · rw [finSet_union]
      exact Set.union_subset hn₁ hn₂
    · exact scottCont_mono hf (by rw [finSet_union]; exact Set.subset_union_left) hfn₁
    · exact scottCont_mono hg (by rw [finSet_union]; exact Set.subset_union_right) hgn₂

/-- Arbitrary pointwise suprema of Scott-continuous functions are Scott-continuous. -/
theorem scottCont_iSup {ι : Sort*} {F : ι → Pomega → Pomega} (hF : ∀ i, ScottCont (F i)) :
    ScottCont (fun x => ⋃ i, F i x) := by
  rw [scottCont_iff_mem]
  intro x m
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨i, hm⟩
    rcases ((scottCont_iff_mem (F i)).mp (hF i) x m).mp hm with ⟨n, hn, hfn⟩
    exact ⟨n, hn, i, hfn⟩
  · rintro ⟨n, hn, i, hfn⟩
    exact ⟨i, ((scottCont_iff_mem (F i)).mp (hF i) x m).mpr ⟨n, hn, hfn⟩⟩

/-- Joint Scott continuity for binary operations `f : Pω → Pω → Pω`. -/
def ScottCont2 (f : Pomega → Pomega → Pomega) : Prop :=
  ∀ x y : Pomega,
    f x y = ⋃ (n : ℕ) (_ : finSet n ⊆ x) (k : ℕ) (_ : finSet k ⊆ y),
      f (finSet n) (finSet k)

/-- Scott (1976, Theorem 1.4): a binary function on `Pω` is jointly Scott-continuous iff it is
separately Scott-continuous in each argument. -/
theorem scottCont2_iff_separate (f : Pomega → Pomega → Pomega) :
    ScottCont2 f ↔
      (∀ y, ScottCont (fun x => f x y)) ∧ (∀ x, ScottCont (fun y => f x y)) := by
  constructor
  · intro hf
    refine ⟨fun y => ?_, fun x => ?_⟩
    · rw [scottCont_iff_mem]
      intro x m
      conv_lhs => rw [hf x y]
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨n, hn, k, hk, hnk⟩
        refine ⟨n, hn, ?_⟩
        rw [hf (finSet n) y]
        exact Set.mem_iUnion₂.mpr ⟨n, le_rfl, Set.mem_iUnion₂.mpr ⟨k, hk, hnk⟩⟩
      · rintro ⟨n, hn, hfn⟩
        rw [hf (finSet n) y] at hfn
        rcases Set.mem_iUnion₂.mp hfn with ⟨n', hn', hfn'⟩
        rcases Set.mem_iUnion₂.mp hfn' with ⟨k, hk, hnk⟩
        exact ⟨n', hn'.trans hn, k, hk, hnk⟩
    · rw [scottCont_iff_mem]
      intro y m
      conv_lhs => rw [hf x y]
      simp only [Set.mem_iUnion, exists_prop]
      constructor
      · rintro ⟨n, hn, k, hk, hnk⟩
        refine ⟨k, hk, ?_⟩
        rw [hf x (finSet k)]
        exact Set.mem_iUnion₂.mpr ⟨n, hn, Set.mem_iUnion₂.mpr ⟨k, le_rfl, hnk⟩⟩
      · rintro ⟨k, hk, hfk⟩
        rw [hf x (finSet k)] at hfk
        rcases Set.mem_iUnion₂.mp hfk with ⟨n, hn, hfn⟩
        rcases Set.mem_iUnion₂.mp hfn with ⟨k', hk', hnk⟩
        exact ⟨n, hn, k', hk'.trans hk, hnk⟩
  · rintro ⟨hL, hR⟩ x y
    ext m
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hm
      rcases ((scottCont_iff_mem _).mp (hL y) x m).mp hm with ⟨n, hn, hfn⟩
      rcases ((scottCont_iff_mem _).mp (hR (finSet n)) y m).mp hfn with ⟨k, hk, hnk⟩
      exact ⟨n, hn, k, hk, hnk⟩
    · rintro ⟨n, hn, k, hk, hnk⟩
      have h1 : m ∈ f (finSet n) y := scottCont_mono (hR (finSet n)) hk hnk
      exact scottCont_mono (hL y) hn h1

/-- Substitution of two Scott-continuous functions into a jointly Scott-continuous binary
operation preserves Scott continuity. -/
theorem scottCont_comp2 {h : Pomega → Pomega → Pomega} {f g : Pomega → Pomega}
    (hh : ScottCont2 h) (hf : ScottCont f) (hg : ScottCont g) :
    ScottCont (fun x => h (f x) (g x)) := by
  rcases (scottCont2_iff_separate h).mp hh with ⟨hL, hR⟩
  apply scottCont_of_mono_finWitness
  · intro x y hxy
    exact (scottCont_mono (hL (g x)) (scottCont_mono hf hxy)).trans
      (scottCont_mono (hR (f y)) (scottCont_mono hg hxy))
  · intro x m hm
    have hm' : m ∈ ⋃ (n : ℕ) (_ : finSet n ⊆ f x) (k : ℕ) (_ : finSet k ⊆ g x),
        h (finSet n) (finSet k) := by
      rwa [← hh (f x) (g x)]
    rcases Set.mem_iUnion₂.mp hm' with ⟨n₁, hn₁, hm''⟩
    rcases Set.mem_iUnion₂.mp hm'' with ⟨k₁, hk₁, hnk⟩
    have hD := isDirectedSet_approxFinSets x
    let Df : Set Pomega := f '' approxFinSets x
    have hDf : IsDirectedSet Df := by
      refine ⟨hD.1.image f, ?_⟩
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases hD.2 a ha b hb with ⟨c, hc, hac, hbc⟩
      exact ⟨f c, ⟨c, hc, rfl⟩, scottCont_mono hf hac, scottCont_mono hf hbc⟩
    have hUf : ⋃₀ Df = f x := by
      have hfx := (scottCont_iff_directed_sup f).mp hf (approxFinSets x) hD
      rw [sUnion_approxFinSets] at hfx
      rw [hfx]
      ext a
      simp [Df]
    rw [← hUf] at hn₁
    rcases finSet_compact hDf n₁ hn₁ with ⟨_, ⟨_, ⟨a, rfl, hax⟩, rfl⟩, hna⟩
    let Dg : Set Pomega := g '' approxFinSets x
    have hDg : IsDirectedSet Dg := by
      refine ⟨hD.1.image g, ?_⟩
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rcases hD.2 u hu v hv with ⟨w, hw, huw, hvw⟩
      exact ⟨g w, ⟨w, hw, rfl⟩, scottCont_mono hg huw, scottCont_mono hg hvw⟩
    have hUg : ⋃₀ Dg = g x := by
      have hgx := (scottCont_iff_directed_sup g).mp hg (approxFinSets x) hD
      rw [sUnion_approxFinSets] at hgx
      rw [hgx]
      ext a
      simp [Dg]
    rw [← hUg] at hk₁
    rcases finSet_compact hDg k₁ hk₁ with ⟨_, ⟨_, ⟨b, rfl, hbx⟩, rfl⟩, hkb⟩
    let c := codeOfFinset (finSetOf a ∪ finSetOf b)
    have hcx : finSet c ⊆ x := by
      rw [finSet_union]
      exact Set.union_subset hax hbx
    have hac : finSet a ⊆ finSet c := by
      rw [finSet_union]
      exact Set.subset_union_left
    have hbc : finSet b ⊆ finSet c := by
      rw [finSet_union]
      exact Set.subset_union_right
    refine ⟨c, hcx, ?_⟩
    have h1 : m ∈ h (f (finSet c)) (finSet k₁) :=
      scottCont_mono (hL (finSet k₁)) (hna.trans (scottCont_mono hf hac)) hnk
    exact scottCont_mono (hR (f (finSet c))) (hkb.trans (scottCont_mono hg hbc)) h1

/-! ## Section 5: Graph Encoding, Application, and Retraction `[Pω →_cont Pω] ◁ Pω` -/

/-- Scott's graph encoding `graph f = { pair n m | m ∈ f (e_n) }` (Scott 1976 §2). -/
def graph (f : Pomega → Pomega) : Pomega :=
  { k | (unpair k).2 ∈ f (finSet (unpair k).1) }

/-- Direct membership characterization of `graph f`. -/
theorem mem_graph_iff (f : Pomega → Pomega) (k : ℕ) :
    k ∈ graph f ↔ (unpair k).2 ∈ f (finSet (unpair k).1) :=
  Iff.rfl

/-- Paired membership characterization: `pair n m ∈ graph f ↔ m ∈ f (e_n)`. -/
@[simp] theorem pair_mem_graph_iff (f : Pomega → Pomega) (n m : ℕ) :
    pair n m ∈ graph f ↔ m ∈ f (finSet n) := by
  simp [graph]

/-- Existential membership characterization matching Scott's set-builder formula. -/
theorem mem_graph_iff_exists (f : Pomega → Pomega) (k : ℕ) :
    k ∈ graph f ↔ ∃ n m, k = pair n m ∧ m ∈ f (finSet n) := by
  constructor
  · intro hk
    exact ⟨(unpair k).1, (unpair k).2, (pair_unpair k).symm, hk⟩
  · rintro ⟨n, m, rfl, hm⟩
    exact (pair_mem_graph_iff f n m).mpr hm

/-- Scott's graph application `pApp u x = { m | ∃ n, pair n m ∈ u ∧ e_n ⊆ x }` (Scott 1976 §2). -/
def pApp (u x : Pomega) : Pomega :=
  { m | ∃ n : ℕ, pair n m ∈ u ∧ finSet n ⊆ x }

/-- Direct membership characterization of `pApp u x`. -/
theorem mem_pApp_iff (u x : Pomega) (m : ℕ) :
    m ∈ pApp u x ↔ ∃ n : ℕ, pair n m ∈ u ∧ finSet n ⊆ x :=
  Iff.rfl

/-- Applying the bottom graph `∅` yields `∅`. -/
@[simp] theorem pApp_empty_left (x : Pomega) : pApp ∅ x = ∅ := by
  ext m
  simp [pApp]

/-- Graph application is monotone in its function (left) argument. -/
theorem pApp_mono_left {u v : Pomega} (h : u ⊆ v) (x : Pomega) :
    pApp u x ⊆ pApp v x := by
  rintro m ⟨n, hnm, hnx⟩
  exact ⟨n, h hnm, hnx⟩

/-- Graph application is monotone in its input (right) argument. -/
theorem pApp_mono_right (u : Pomega) {x y : Pomega} (h : x ⊆ y) :
    pApp u x ⊆ pApp u y := by
  rintro m ⟨n, hnm, hnx⟩
  exact ⟨n, hnm, hnx.trans h⟩

/-- Every element `u : Pω` acts as a Scott-continuous function `pApp u : Pω → Pω`. -/
theorem scottCont_pApp (u : Pomega) : ScottCont (pApp u) := by
  apply scottCont_of_mono_finWitness (fun _ _ h => pApp_mono_right u h)
  rintro x m ⟨n, hnm, hnx⟩
  exact ⟨n, hnx, ⟨n, hnm, le_rfl⟩⟩

/-- Graph application `u ↦ pApp u x` is Scott-continuous in its function argument. -/
theorem scottCont_pApp_left (x : Pomega) : ScottCont (fun u => pApp u x) := by
  apply scottCont_of_mono_finWitness (fun _ _ h => pApp_mono_left h x)
  rintro u m ⟨n, hnm, hnx⟩
  refine ⟨codeOfFinset {pair n m}, ?_, ?_⟩
  · rw [finSet_singleton]
    exact Set.singleton_subset_iff.mpr hnm
  · refine ⟨n, ?_, hnx⟩
    rw [finSet_singleton]
    exact rfl

/-- Graph application `pApp : Pω → Pω → Pω` is jointly Scott-continuous. -/
theorem scottCont2_pApp : ScottCont2 pApp :=
  (scottCont2_iff_separate pApp).mpr ⟨scottCont_pApp_left, scottCont_pApp⟩

/-- **Scott's Graph Evaluation Theorem:** for every Scott-continuous `f : Pω → Pω` and every
`x : Pω`, `pApp (graph f) x = f x`. -/
theorem pApp_graph {f : Pomega → Pomega} (hf : ScottCont f) (x : Pomega) :
    pApp (graph f) x = f x := by
  ext m
  rw [mem_pApp_iff, (scottCont_iff_mem f).mp hf x m]
  simp [pair_mem_graph_iff, and_comm]

/-- Functional form of Scott's Graph Evaluation Theorem: `pApp (graph f) = f`. -/
theorem pApp_graph_fun {f : Pomega → Pomega} (hf : ScottCont f) :
    pApp (graph f) = f :=
  funext (pApp_graph hf)

/-- Extensivity of `graph ∘ pApp`: every `u : Pω` is contained in `graph (pApp u)`. -/
theorem subset_graph_pApp (u : Pomega) : u ⊆ graph (pApp u) := by
  intro k hk
  rw [mem_graph_iff, mem_pApp_iff]
  exact ⟨(unpair k).1, by rwa [pair_unpair], le_rfl⟩

/-- Idempotence of `graph ∘ pApp`: applying `pApp` then `graph` stabilizes in one step. -/
theorem graph_pApp_idem (u : Pomega) :
    graph (pApp (graph (pApp u))) = graph (pApp u) := by
  rw [pApp_graph_fun (scottCont_pApp u)]

/-- Exact characterization of extensional (graph-closed) elements of `Pω`: `graph (pApp u) = u`
iff `u` is upward-closed in the first pair coordinate. -/
theorem graph_pApp_eq_self_iff_upward_closed (u : Pomega) :
    graph (pApp u) = u ↔
      ∀ n n' m : ℕ, pair n m ∈ u → finSet n ⊆ finSet n' → pair n' m ∈ u := by
  constructor
  · intro heq n n' m hnm hsub
    rw [← heq, pair_mem_graph_iff, mem_pApp_iff]
    exact ⟨n, hnm, hsub⟩
  · intro hup
    apply Set.Subset.antisymm _ (subset_graph_pApp u)
    intro k hk
    rw [mem_graph_iff, mem_pApp_iff] at hk
    rcases hk with ⟨n, hnm, hsub⟩
    have hmem := hup n (unpair k).1 (unpair k).2 hnm hsub
    rwa [pair_unpair] at hmem

/-- `graph` is injective on Scott-continuous functions. -/
theorem graph_injective_on_scottCont {f g : Pomega → Pomega}
    (hf : ScottCont f) (hg : ScottCont g) (h : graph f = graph g) : f = g := by
  rw [← pApp_graph_fun hf, ← pApp_graph_fun hg, h]

/-- `graph` is monotone with respect to pointwise inclusion. -/
theorem graph_mono {f g : Pomega → Pomega} (h : ∀ x, f x ⊆ g x) :
    graph f ⊆ graph g := by
  intro k hk
  exact h (finSet (unpair k).1) hk

/-- `graph` preserves arbitrary pointwise unions. -/
theorem graph_iSup {ι : Sort*} (F : ι → Pomega → Pomega) :
    graph (fun x => ⋃ i, F i x) = ⋃ i, graph (F i) := by
  ext k
  simp [graph]

/-- Parametric Scott continuity of `graph`: if `x ↦ F x y` is Scott-continuous for every `y`,
then `x ↦ graph (F x)` is Scott-continuous. -/
theorem scottCont_graph_param {F : Pomega → Pomega → Pomega}
    (hF : ∀ y, ScottCont (fun x => F x y)) :
    ScottCont (fun x => graph (F x)) := by
  rw [scottCont_iff_mem]
  intro x k
  simp only [mem_graph_iff]
  exact (scottCont_iff_mem (fun x => F x (finSet (unpair k).1))).mp (hF _) x (unpair k).2

/-- The space `[Pω →_cont Pω]` of Scott-continuous endomorphisms of `Pω`. -/
structure ContFun : Type where
  -- Underlying function `Pω → Pω`.
  toFun : Pomega → Pomega
  -- Witness that `toFun` is Scott-continuous.
  cont : ScottCont toFun

/-- Function coercion for `ContFun`. -/
instance : CoeFun ContFun (fun _ => Pomega → Pomega) := ⟨ContFun.toFun⟩

/-- Extensionality for `ContFun`. -/
@[ext] theorem ContFun.ext {f g : ContFun} (h : ∀ x, f x = g x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

/-- Pointwise inclusion partial order on `[Pω →_cont Pω]`. -/
instance : PartialOrder ContFun where
  le f g := ∀ x, f x ⊆ g x
  le_refl f _ := le_rfl
  le_trans _ _ _ h₁ h₂ x := (h₁ x).trans (h₂ x)
  le_antisymm _ _ h₁ h₂ := ContFun.ext fun x => Set.Subset.antisymm (h₁ x) (h₂ x)

/-- Pointwise order characterization on `ContFun`. -/
theorem contFun_le_iff (f g : ContFun) : f ≤ g ↔ ∀ x, f x ⊆ g x := Iff.rfl

/-- Pointwise supremum of an indexed family in `[Pω →_cont Pω]`. -/
def contFunSup {ι : Sort*} (F : ι → ContFun) : ContFun where
  toFun x := ⋃ i, F i x
  cont := scottCont_iSup (fun i => (F i).cont)

/-- Pointwise supremum of a set of Scott-continuous functions. -/
def contFunSSup (S : Set ContFun) : ContFun where
  toFun x := ⋃ f ∈ S, f x
  cont := scottCont_iSup fun f => scottCont_iSup fun _ => f.cont

/-- Graph embedding `graphHom : [Pω →_cont Pω] → Pω`. -/
def graphHom (f : ContFun) : Pomega := graph f.toFun

/-- Graph application projection `pAppHom : Pω → [Pω →_cont Pω]`. -/
def pAppHom (u : Pomega) : ContFun where
  toFun := pApp u
  cont := scottCont_pApp u

/-- Retraction section identity `pAppHom (graphHom f) = f`. -/
@[simp] theorem pAppHom_graphHom (f : ContFun) : pAppHom (graphHom f) = f := by
  apply ContFun.ext
  intro x
  exact pApp_graph f.cont x

/-- Closure inequality `u ≤ graphHom (pAppHom u)`. -/
theorem le_graphHom_pAppHom (u : Pomega) : u ≤ graphHom (pAppHom u) :=
  subset_graph_pApp u

/-- `graphHom` is monotone. -/
theorem graphHom_mono : Monotone graphHom := fun _ _ h => graph_mono h

/-- `pAppHom` is monotone. -/
theorem pAppHom_mono : Monotone pAppHom := fun _ _ h x => pApp_mono_left h x

/-- `(pAppHom, graphHom)` forms a Galois connection (coinsertion) between `Pω` and
`[Pω →_cont Pω]`: `pAppHom u ≤ f ↔ u ≤ graphHom f`. -/
theorem galoisConnection_pAppHom_graphHom : GaloisConnection pAppHom graphHom := by
  intro u f
  constructor
  · intro h
    exact (le_graphHom_pAppHom u).trans (graphHom_mono h)
  · intro h
    calc pAppHom u ≤ pAppHom (graphHom f) := pAppHom_mono h
      _ = f := pAppHom_graphHom f

/-- `graphHom` preserves arbitrary suprema (and in particular all directed joins). -/
theorem graphHom_preserves_sSup (S : Set ContFun) :
    graphHom (contFunSSup S) = ⋃ f ∈ S, graphHom f := by
  ext k
  simp [graphHom, contFunSSup, graph]

/-- `pAppHom` preserves arbitrary suprema (and in particular all directed joins). -/
theorem pAppHom_preserves_sSup (D : Set Pomega) :
    pAppHom (⋃₀ D) = contFunSSup (pAppHom '' D) := by
  ext x m
  simp only [pAppHom, contFunSSup, mem_pApp_iff, Set.mem_sUnion, Set.mem_iUnion,
    Set.mem_image, exists_prop]
  constructor
  · rintro ⟨n, ⟨u, hu, hnm⟩, hnx⟩
    exact ⟨pAppHom u, ⟨u, hu, rfl⟩, ⟨n, hnm, hnx⟩⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, ⟨n, hnm, hnx⟩⟩
    exact ⟨n, ⟨u, hu, hnm⟩, hnx⟩

/-- **Flagship Theorem 1 (Scott 1976 Graph & Retraction Theorem, `doi:10.1137/0205037` §2):**
In the power-set lattice `Pω`, finite-subset Scott continuity coincides with directed-join
preservation, every `u : Pω` induces a Scott-continuous map `pApp u`, every Scott-continuous
map `f` satisfies `pApp (graph f) x = f x`, every `u` satisfies `u ⊆ graph (pApp u)`, and
`(pAppHom, graphHom)` exhibits `[Pω →_cont Pω]` as a Scott-continuous retract (and Galois
coinsertion) of `Pω`. -/
theorem scott76_graph_retraction_theorem :
    (∀ f : Pomega → Pomega,
      ScottCont f ↔ ∀ D : Set Pomega, IsDirectedSet D → f (⋃₀ D) = ⋃ x ∈ D, f x) ∧
    (∀ f : Pomega → Pomega, ScottCont f → ∀ x : Pomega, pApp (graph f) x = f x) ∧
    (∀ u : Pomega, ScottCont (pApp u)) ∧
    (∀ u : Pomega, u ⊆ graph (pApp u)) ∧
    (∀ f : ContFun, pAppHom (graphHom f) = f) ∧
    GaloisConnection pAppHom graphHom ∧
    (∀ S : Set ContFun, graphHom (contFunSSup S) = ⋃ f ∈ S, graphHom f) ∧
    (∀ D : Set Pomega, pAppHom (⋃₀ D) = contFunSSup (pAppHom '' D)) :=
  ⟨scottCont_iff_directed_sup,
   fun _ hf x => pApp_graph hf x,
   scottCont_pApp,
   subset_graph_pApp,
   pAppHom_graphHom,
   galoisConnection_pAppHom_graphHom,
   graphHom_preserves_sSup,
   pAppHom_preserves_sSup⟩

end PNP.Scott76PomegaLatticeCore

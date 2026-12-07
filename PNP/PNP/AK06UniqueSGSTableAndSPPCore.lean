/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AK06SchreierSimsCosetMinCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arvind–Kurur (2006) Unique Canonical SGS Table, Exact `{0, 1}` Gap Indicator, and `GI ∈ SPP`

This module formalizes the central uniqueness, cancellation, and `SPP` containment theorems of
V. Arvind and Piyush P. Kurur, *Graph Isomorphism is in SPP*, *Information and Computation*
204(5):835–852 (2006), `doi:10.1016/j.ic.2006.02.002` (conference version: *FOCS 2002*,
pp. 743–750, `doi:10.1109/sfcs.2002.1181999`):

1. **Computable Permutation Enumeration (`allPermsList`) and Canonical SGS Tables:**
   - Constructs a computable, duplicate-free enumeration `allPermsList n : List (Equiv.Perm (Fin n))`
     covering `Equiv.Perm (Fin n)` (`mem_allPermsList`, `allPermsList_nodup`, `countPerms_eq_card`).
   - Defines **`isCanonicalSGSTable T G : Bool`**: `isClosedSGS T G = true` and every strict
     upper-triangular entry `T.entry i j = some r` (`i < j`) satisfies `isCosetMin T (i.val + 1) r`.
   - Constructs the computable unique canonical SGS table **`trueCanonicalSGS G`** and proves
     **Existence and Uniqueness at Full `Aut(G)` (`ak06_unique_full_canonical_sgs`):**
     `T = trueCanonicalSGS G ↔ (isCanonicalSGSTable T G = true ∧ ∀ π, inGenSetFrom T 0 π ↔ isAut G π = true)`.
2. **Exact `{0, 1}` Subgroup-Completeness Indicator in `GapP` (`C_full`):**
   - For each missing upper-triangular entry `(i, j)` (`i < j`, `T.entry i j = none`), defines
     the `#P` count `missingFiberMinCount G T i j` (`N(G, T, i, j)`) of canonical coset-minimal
     elements in `Aut(G)^{[i ↦ j]}` relative to `H_{i + 1}(T)`.
   - Defines the polynomial-product `GapP` completeness indicator:
     `cFull G T := ∏ p ∈ missingPairs T, (1 - (N(G, T, p.1, p.2) : ℤ))`.
   - Proves **`ak06_C_full_dichotomy`** (`ak06_sgs_complete_gap_zero_one`):
     - If `T = trueCanonicalSGS G`, every missing fiber is empty, so `cFull G T = 1`.
     - If `isCanonicalSGSTable T G = true` and `T ≠ trueCanonicalSGS G`, taking the **largest**
       level `i` where `H_i(T) ⊊ Aut(G)^{[i]}` yields `H_{i + 1}(T) = Aut(G)^{[i + 1]}`, so some
       missing `j* > i` has `Aut(G)^{[i ↦ j*]} = π₀ • H_{i + 1}(T)` as a single left coset,
       forcing `N(G, T, i, j*) = 1` and `cFull G T = 0`.
3. **Concrete `GapP` Leaf-Sign Realization and Flagship Theorem 1 (`GI ∈ SPP`):**
   - Realizes `cFull G T` and the Arvind–Kurur functional
     `F_SPP G₀ G₁ := ∑ T : SGSTable n with isCanonicalSGSTable T G₀, cFull G₀ T * isoMinCount G₀ G₁ T`
     explicitly as a `{-1, 0, +1}` signed-leaf `GapP` sum (`ak06LeafSign`) over the polynomial-size
     witness space `AK06Witness n` (`#ak06Acc - #ak06Rej = F_SPP G₀ G₁`).
   - Proves **`ak06_F_SPP_exact_zero_one`**: `F_SPP G₀ G₁ = 1` if `Isomorphic G₀ G₁` and
     `F_SPP G₀ G₁ = 0` otherwise.
   - Defines sized-family `InGapP` and `InSPP` (explicit finite witness families with polynomial
     bit-length ceiling and `{-1, 0, +1}` executable leaf evaluators) and proves **`ak06_gi_in_SPP`**.

## Scope Note

This module proves the exact algebraic, group-theoretic, and finitary signed-witness-sum
(`#acc - #rej ∈ {0, 1}`) realization of `GI ∈ SPP` over the polynomial-bit-width witness
family `AK06Witness n` (`O(n³ log n)` bits), together with explicit polynomial-time verifier
operation bounds from `AK06SchreierSimsCosetMinCore`; compiling the Lean verifier functions to
a fixed-tape Turing machine is outside the scope of this formalization.
-/

namespace PNP.AK06UniqueSGSTableAndSPPCore

open PNP.AK06SchreierSimsCosetMinCore

/-! ## Section 1: Computable Enumeration of `Equiv.Perm (Fin n)` -/

/-- Embeds a permutation `π : Equiv.Perm (Fin n)` into `Equiv.Perm (Fin (n + 1))` by fixing
the last vertex `Fin.last n`. -/
def liftPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) where
  toFun x :=
    if h : x.val < n then
      (π ⟨x.val, h⟩).castSucc
    else
      Fin.last n
  invFun x :=
    if h : x.val < n then
      (π⁻¹ ⟨x.val, h⟩).castSucc
    else
      Fin.last n
  left_inv x := by
    by_cases h : x.val < n
    · have hlt : (π ⟨x.val, h⟩).castSucc.val < n := (π ⟨x.val, h⟩).isLt
      simp only [h, hlt, ↓reduceDIte]
      apply Fin.ext
      have hinv : π⁻¹ (π ⟨x.val, h⟩) = ⟨x.val, h⟩ := by
        change (π⁻¹ * π) ⟨x.val, h⟩ = ⟨x.val, h⟩
        simp
      have _ := hinv
      simp [Fin.castSucc]
    · have hge : ¬ (Fin.last n).val < n := by simp
      simp only [h, hge, ↓reduceDIte]
      apply Fin.ext
      have : x.val = n := Nat.le_antisymm (Nat.lt_succ_iff.mp x.isLt) (Nat.le_of_not_lt h)
      exact this.symm
  right_inv x := by
    by_cases h : x.val < n
    · have hlt : (π⁻¹ ⟨x.val, h⟩).castSucc.val < n := (π⁻¹ ⟨x.val, h⟩).isLt
      simp only [h, hlt, ↓reduceDIte]
      apply Fin.ext
      have hinv : π (π⁻¹ ⟨x.val, h⟩) = ⟨x.val, h⟩ := by
        change (π * π⁻¹) ⟨x.val, h⟩ = ⟨x.val, h⟩
        simp
      have _ := hinv
      simp [Fin.castSucc]
    · have hge : ¬ (Fin.last n).val < n := by simp
      simp only [h, hge, ↓reduceDIte]
      apply Fin.ext
      have : x.val = n := Nat.le_antisymm (Nat.lt_succ_iff.mp x.isLt) (Nat.le_of_not_lt h)
      exact this.symm

/-- `liftPerm π` fixes `Fin.last n`. -/
@[simp] theorem liftPerm_last {n : ℕ} (π : Equiv.Perm (Fin n)) :
    liftPerm π (Fin.last n) = Fin.last n := by
  simp [liftPerm]

/-- `liftPerm π` acts as `π` on `Fin.castSucc i`. -/
@[simp] theorem liftPerm_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    liftPerm π i.castSucc = (π i).castSucc := by
  simp [liftPerm, i.isLt]

/-- `liftPerm` is injective. -/
theorem liftPerm_injective {n : ℕ} : Function.Injective (@liftPerm n) := by
  intro π₁ π₂ h
  ext i
  have hi := congrArg (fun σ : Equiv.Perm (Fin (n + 1)) => (σ i.castSucc).val) h
  simpa using hi

/-- Restricts a permutation `σ : Equiv.Perm (Fin (n + 1))` fixing `Fin.last n` to
`Equiv.Perm (Fin n)`. -/
def restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (hfix : σ (Fin.last n) = Fin.last n) :
    Equiv.Perm (Fin n) where
  toFun i := ⟨(σ i.castSucc).val, by
    have hne : σ i.castSucc ≠ Fin.last n := by
      intro heq
      have := σ.injective (heq.trans hfix.symm)
      exact Fin.castSucc_ne_last i this
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ i.castSucc).isLt)
      (fun hv => hne (Fin.ext hv))⟩
  invFun i := ⟨(σ⁻¹ i.castSucc).val, by
    have hfix_inv : σ⁻¹ (Fin.last n) = Fin.last n := by
      have := congrArg (fun x => σ⁻¹ x) hfix
      have hinv : σ⁻¹ (σ (Fin.last n)) = Fin.last n := by
        change (σ⁻¹ * σ) (Fin.last n) = Fin.last n; simp
      rw [hinv] at this
      exact this.symm
    have hne : σ⁻¹ i.castSucc ≠ Fin.last n := by
      intro heq
      have := σ⁻¹.injective (heq.trans hfix_inv.symm)
      exact Fin.castSucc_ne_last i this
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (σ⁻¹ i.castSucc).isLt)
      (fun hv => hne (Fin.ext hv))⟩
  left_inv i := by
    apply Fin.ext
    dsimp only
    have hcast : ∀ (h : (σ i.castSucc).val < n),
        (⟨(σ i.castSucc).val, h⟩ : Fin n).castSucc = σ i.castSucc := fun _ => Fin.ext rfl
    rw [hcast]
    have hinv : σ⁻¹ (σ i.castSucc) = i.castSucc := by
      change (σ⁻¹ * σ) i.castSucc = i.castSucc; simp
    rw [hinv]
    rfl
  right_inv i := by
    apply Fin.ext
    dsimp only
    have hcast : ∀ (h : (σ⁻¹ i.castSucc).val < n),
        (⟨(σ⁻¹ i.castSucc).val, h⟩ : Fin n).castSucc = σ⁻¹ i.castSucc := fun _ => Fin.ext rfl
    rw [hcast]
    have hinv : σ (σ⁻¹ i.castSucc) = i.castSucc := by
      change (σ * σ⁻¹) i.castSucc = i.castSucc; simp
    rw [hinv]
    rfl

/-- Lifting the restriction of `σ` fixing `Fin.last n` recovers `σ`. -/
theorem liftPerm_restrictPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (hfix : σ (Fin.last n) = Fin.last n) :
    liftPerm (restrictPerm σ hfix) = σ := by
  ext x
  by_cases h : x.val < n
  · have hx : x = (⟨x.val, h⟩ : Fin n).castSucc := Fin.ext rfl
    rw [hx, liftPerm_castSucc]
    rfl
  · have hx : x = Fin.last n :=
      Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp x.isLt) (Nat.le_of_not_lt h))
    rw [hx, liftPerm_last, hfix]

/-- Computable, duplicate-free enumeration of all permutations in `Equiv.Perm (Fin n)`. -/
def allPermsList : (n : ℕ) → List (Equiv.Perm (Fin n))
  | 0 => [1]
  | n + 1 =>
    (List.finRange (n + 1)).flatMap fun k =>
      (allPermsList n).map fun π => Equiv.swap (Fin.last n) k * liftPerm π

/-- Every permutation `σ : Equiv.Perm (Fin n)` appears in `allPermsList n`. -/
theorem mem_allPermsList {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ ∈ allPermsList n := by
  induction n with
  | zero =>
    have h1 : σ = 1 := by
      ext i
      exact Fin.elim0 i
    subst h1
    simp [allPermsList]
  | succ n ih =>
    simp only [allPermsList, List.mem_flatMap, List.mem_map]
    let k : Fin (n + 1) := σ (Fin.last n)
    let τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap (Fin.last n) k * σ
    have hfix : τ (Fin.last n) = Fin.last n := by
      simp [τ, k, Equiv.Perm.mul_apply]
    refine ⟨k, List.mem_finRange k, restrictPerm τ hfix, ih _, ?_⟩
    rw [liftPerm_restrictPerm]
    simp [τ, ← mul_assoc]

/-- `allPermsList n` contains no duplicates. -/
theorem allPermsList_nodup (n : ℕ) : (allPermsList n).Nodup := by
  induction n with
  | zero => simp [allPermsList]
  | succ n ih =>
    simp only [allPermsList]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      apply List.Nodup.map _ ih
      intro π₁ π₂ heq
      exact liftPerm_injective (mul_left_cancel heq)
    · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange (n + 1))
      intro k₁ k₂ _ _ hne σ h₁ h₂
      simp only [List.mem_map] at h₁ h₂
      rcases h₁ with ⟨π₁, _, rfl⟩
      rcases h₂ with ⟨π₂, _, hEq⟩
      have hval := congrArg (fun τ : Equiv.Perm (Fin (n + 1)) => τ (Fin.last n)) hEq
      simp only [Equiv.Perm.mul_apply, liftPerm_last, Equiv.swap_apply_left] at hval
      exact hne hval.symm

/-- Computable permutation counter `countPerms P` counting `{π : Equiv.Perm (Fin n) | P π = true}`. -/
def countPerms {n : ℕ} (P : Equiv.Perm (Fin n) → Bool) : ℕ :=
  ((allPermsList n).filter P).length

/-- Exact equality between the computable counter `countPerms P` and `Finset.card`. -/
theorem countPerms_eq_card {n : ℕ} (P : Equiv.Perm (Fin n) → Bool) :
    countPerms P =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun π => P π = true)).card := by
  unfold countPerms
  have hnodup : ((allPermsList n).filter P).Nodup := (allPermsList_nodup n).filter P
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext π
  simp [mem_allPermsList]

/-! ## Section 2: Canonical SGS Tables and Uniqueness at Full `Aut(G)` -/

/-- Executable polynomial-time predicate **`isCanonicalSGSTable T G`**:
`T` is a closed SGS table for `G` (`isClosedSGS T G = true`) AND every strictly
upper-triangular present entry `T.entry i j = some r` (`i < j`) is the unique greedy
left-coset minimum relative to `H_{i + 1}(T)` (`isCosetMin T (i.val + 1) r = true`). -/
def isCanonicalSGSTable {n : ℕ} (T : SGSTable n) (G : Graph n) : Bool :=
  isClosedSGS T G &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if i < j then
        match T.entry i j with
        | none => true
        | some r => isCosetMin T (i.val + 1) r
      else true))

/-- Specification of `isCanonicalSGSTable T G = true`. -/
theorem isCanonicalSGSTable_eq_true_iff {n : ℕ} (T : SGSTable n) (G : Graph n) :
    isCanonicalSGSTable T G = true ↔
      isClosedSGS T G = true ∧
      ∀ i j : Fin n, i < j → ∀ r, T.entry i j = some r → isCosetMin T (i.val + 1) r = true := by
  simp only [isCanonicalSGSTable, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    true_implies]
  constructor
  · rintro ⟨hclosed, hcan⟩
    refine ⟨hclosed, fun i j hij r hr => ?_⟩
    have := hcan i j
    simp only [hij, ↓reduceIte, hr] at this
    exact this
  · rintro ⟨hclosed, hcan⟩
    refine ⟨hclosed, fun i j => ?_⟩
    split_ifs with hij
    · cases hr : T.entry i j with
      | none => rfl
      | some r => exact hcan i j hij r hr
    · rfl

/-- Every present entry of a canonical SGS table (including the diagonal `i = j`) satisfies
`isCosetMin T (i.val + 1) r = true`. -/
theorem isCosetMin_entry_of_canonical {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hcan : isCanonicalSGSTable T G = true) {i j : Fin n} {r : Equiv.Perm (Fin n)}
    (hr : T.entry i j = some r) :
    isCosetMin T (i.val + 1) r = true := by
  obtain ⟨hclosed, hstrict⟩ := (isCanonicalSGSTable_eq_true_iff T G).mp hcan
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  have hle : i ≤ j := le_of_entry_some_of_wf hwf hr
  rcases eq_or_lt_of_le hle with rfl | hlt
  · rw [entry_diag_of_wf hwf i] at hr
    have h1 : r = 1 := (Option.some.inj hr).symm
    subst h1
    exact isCosetMin_one hwf (i.val + 1)
  · exact hstrict i j hlt r hr

/-- The trivial diagonal table `emptySGSTable n` is always canonical for every graph `G`. -/
theorem isCanonicalSGSTable_empty {n : ℕ} (G : Graph n) :
    isCanonicalSGSTable (emptySGSTable n) G = true := by
  rw [isCanonicalSGSTable_eq_true_iff]
  refine ⟨isClosedSGS_empty G, ?_⟩
  intro i j hij r hr
  have hne : i ≠ j := ne_of_lt hij
  simp [emptySGSTable, hne] at hr

/-- Executable predicate for membership in the automorphism stabilizer fiber `Aut(G)^{[i ↦ j]}`:
`π ∈ Aut(G)`, `π` fixes `0 .. i - 1`, and `π i = j`. -/
def inAutFiber {n : ℕ} (G : Graph n) (i j : Fin n) (π : Equiv.Perm (Fin n)) : Bool :=
  isAut G π && fixesLt π i.val && decide (π i = j)

/-- Specification of `inAutFiber G i j π = true`. -/
theorem inAutFiber_eq_true_iff {n : ℕ} (G : Graph n) (i j : Fin n) (π : Equiv.Perm (Fin n)) :
    inAutFiber G i j π = true ↔
      π ∈ stabSubgroup (autSubgroup G) i.val ∧ π i = j := by
  simp [inAutFiber, Bool.and_eq_true]

/-- Computable construction of the unique canonical SGS table **`trueCanonicalSGS G`** of
`Aut(G)`: for each `(i, j)`, selects the unique lexicographically minimum element of the
fiber `Aut(G)^{[i ↦ j]}` (or `none` if that fiber is empty). -/
def trueCanonicalSGS {n : ℕ} (G : Graph n) : SGSTable n where
  entry i j := lexMinList ((allPermsList n).filter (inAutFiber G i j))

/-- Specification of `trueCanonicalSGS G` when an entry is `none`: the fiber `Aut(G)^{[i ↦ j]}`
is empty. -/
theorem trueCanonicalSGS_entry_none_iff {n : ℕ} (G : Graph n) (i j : Fin n) :
    (trueCanonicalSGS G).entry i j = none ↔
      ∀ π : Equiv.Perm (Fin n), π ∈ stabSubgroup (autSubgroup G) i.val → π i ≠ j := by
  unfold trueCanonicalSGS
  rw [lexMinList_eq_none_iff, List.filter_eq_nil_iff]
  constructor
  · intro h π hπ hval
    have hnot := h π (mem_allPermsList π)
    exact hnot ((inAutFiber_eq_true_iff G i j π).mpr ⟨hπ, hval⟩)
  · intro h π _ hf
    obtain ⟨hπ, hval⟩ := (inAutFiber_eq_true_iff G i j π).mp hf
    exact h π hπ hval

/-- Specification of `trueCanonicalSGS G` when an entry is `some r`: `r` is the unique
lexicographic minimum of the fiber `Aut(G)^{[i ↦ j]}`. -/
theorem trueCanonicalSGS_entry_some_iff {n : ℕ} (G : Graph n) (i j : Fin n)
    (r : Equiv.Perm (Fin n)) :
    (trueCanonicalSGS G).entry i j = some r ↔
      (r ∈ stabSubgroup (autSubgroup G) i.val ∧ r i = j) ∧
      ∀ π : Equiv.Perm (Fin n),
        π ∈ stabSubgroup (autSubgroup G) i.val → π i = j → permLe r π := by
  unfold trueCanonicalSGS
  rw [lexMinList_eq_some_iff]
  simp only [List.mem_filter, mem_allPermsList, true_and, inAutFiber_eq_true_iff]
  constructor
  · rintro ⟨hr, hmin⟩
    exact ⟨hr, fun π hπ hval => hmin π ⟨hπ, hval⟩⟩
  · rintro ⟨hr, hmin⟩
    exact ⟨hr, fun π ⟨hπ, hval⟩ => hmin π hπ hval⟩

/-- `trueCanonicalSGS G` is structurally well-formed. -/
theorem isWellFormedSGS_trueCanonicalSGS {n : ℕ} (G : Graph n) :
    isWellFormedSGS (trueCanonicalSGS G) = true := by
  rw [isWellFormedSGS_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [trueCanonicalSGS_entry_some_iff]
    exact ⟨⟨(stabSubgroup (autSubgroup G) i.val).one_mem, rfl⟩, fun π _ _ => permLe_one_left π⟩
  · intro i j hji
    rw [trueCanonicalSGS_entry_none_iff]
    intro π hπ hval
    have hge : i ≤ π i := le_apply_of_fixesLt hπ.2
    rw [hval] at hge
    exact Nat.not_lt.mpr hge hji
  · intro i j r hr
    obtain ⟨⟨⟨_, hfix⟩, hval⟩, _⟩ := (trueCanonicalSGS_entry_some_iff G i j r).mp hr
    exact ⟨hfix, hval⟩

/-- Every level `m` of `trueCanonicalSGS G` generates the exact pointwise stabilizer
`stabSubgroup (autSubgroup G) m`. -/
theorem inGenSetFrom_trueCanonicalSGS_iff {n : ℕ} (G : Graph n) (m : ℕ)
    (π : Equiv.Perm (Fin n)) :
    inGenSetFrom (trueCanonicalSGS G) m π ↔ π ∈ stabSubgroup (autSubgroup G) m := by
  have hwf := isWellFormedSGS_trueCanonicalSGS G
  have haut : ∀ i j : Fin n, ∀ r, (trueCanonicalSGS G).entry i j = some r → isAut G r = true := by
    intro i j r hr
    exact ((trueCanonicalSGS_entry_some_iff G i j r).mp hr).1.1.1
  constructor
  · intro hπ
    exact ⟨inGenSetFrom_isAut haut m hπ, inGenSetFrom_fixesLt hwf m hπ⟩
  · intro hπ
    by_cases hm : m < n
    · let i : Fin n := ⟨m, hm⟩
      let j : Fin n := π i
      cases hr : (trueCanonicalSGS G).entry i j with
      | none =>
        have hnone := (trueCanonicalSGS_entry_none_iff G i j).mp hr π hπ rfl
        exact False.elim hnone
      | some r =>
        obtain ⟨⟨hr_stab, hr_val⟩, _⟩ := (trueCanonicalSGS_entry_some_iff G i j r).mp hr
        have htail_mem : r⁻¹ * π ∈ stabSubgroup (autSubgroup G) (m + 1) := by
          refine ⟨(autSubgroup G).mul_mem ((autSubgroup G).inv_mem hr_stab.1) hπ.1, ?_⟩
          apply fixesLt_succ_of_fix (fixesLt_mul (fixesLt_inv hr_stab.2) hπ.2)
          simp only [Equiv.Perm.mul_apply]
          have : r⁻¹ (π i) = r⁻¹ (r i) := congrArg (fun x => r⁻¹ x) hr_val.symm
          rw [this]
          change (r⁻¹ * r) i = i
          simp
        have htail_gen : inGenSetFrom (trueCanonicalSGS G) (m + 1) (r⁻¹ * π) :=
          (inGenSetFrom_trueCanonicalSGS_iff G (m + 1) (r⁻¹ * π)).mpr htail_mem
        rw [inGenSetFrom_lt_iff (trueCanonicalSGS G) hm]
        exact ⟨j, r, hr, r⁻¹ * π, htail_gen, by simp⟩
    · rw [inGenSetFrom_ge_iff (trueCanonicalSGS G) (Nat.le_of_not_lt hm)]
      exact eq_one_of_fixesLt_ge (Nat.le_of_not_lt hm) hπ.2
termination_by n - m

/-- `trueCanonicalSGS G` is a closed SGS table for `G`. -/
theorem isClosedSGS_trueCanonicalSGS {n : ℕ} (G : Graph n) :
    isClosedSGS (trueCanonicalSGS G) G = true := by
  apply isClosedSGS_of_eq_stab (isWellFormedSGS_trueCanonicalSGS G)
  · intro i j r hr
    exact ((trueCanonicalSGS_entry_some_iff G i j r).mp hr).1.1.1
  · exact inGenSetFrom_trueCanonicalSGS_iff G

/-- `trueCanonicalSGS G` is a canonical SGS table for `G`. -/
theorem isCanonicalSGSTable_trueCanonicalSGS {n : ℕ} (G : Graph n) :
    isCanonicalSGSTable (trueCanonicalSGS G) G = true := by
  have hclosed := isClosedSGS_trueCanonicalSGS G
  rw [isCanonicalSGSTable_eq_true_iff]
  refine ⟨hclosed, ?_⟩
  intro i j _ r hr
  rw [isCosetMin_iff_lex_min hclosed (i.val + 1) r]
  intro h hh
  obtain ⟨⟨hr_stab, hr_val⟩, hmin⟩ := (trueCanonicalSGS_entry_some_iff G i j r).mp hr
  have hh_stab : h ∈ stabSubgroup (autSubgroup G) (i.val + 1) :=
    (inGenSetFrom_trueCanonicalSGS_iff G (i.val + 1) h).mp hh
  have hrh_mem : r * h ∈ stabSubgroup (autSubgroup G) i.val ∧ (r * h) i = j := by
    have hhi : h i = i :=
      (fixesLt_eq_true_iff h (i.val + 1)).mp hh_stab.2 i (Nat.lt_succ_self i.val)
    refine ⟨(stabSubgroup (autSubgroup G) i.val).mul_mem hr_stab
      (stabSubgroup_antitone (autSubgroup G) (Nat.le_succ i.val) hh_stab), ?_⟩
    simp [Equiv.Perm.mul_apply, hhi, hr_val]
  exact hmin (r * h) hrh_mem.1 hrh_mem.2

/-- Downward-induction characterization of `trueCanonicalSGS G`: for any witness
`π₀ ∈ Aut(G)^{[i ↦ j]}`, the `(i, j)` entry of `trueCanonicalSGS G` equals
`some (canonCosetRep (trueCanonicalSGS G) (i.val + 1) π₀)`. -/
theorem trueCanonicalSGS_entry_eq_canonCosetRep {n : ℕ} (G : Graph n) {i j : Fin n}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : π₀ ∈ stabSubgroup (autSubgroup G) i.val) (hval : π₀ i = j) :
    (trueCanonicalSGS G).entry i j =
      some (canonCosetRep (trueCanonicalSGS G) (i.val + 1) π₀) := by
  have hclosed := isClosedSGS_trueCanonicalSGS G
  have hwf := isWellFormedSGS_trueCanonicalSGS G
  rw [trueCanonicalSGS_entry_some_iff]
  obtain ⟨h, hh, heq⟩ := canonCosetRep_mem_coset hwf (i.val + 1) π₀
  have hh_stab : h ∈ stabSubgroup (autSubgroup G) (i.val + 1) :=
    (inGenSetFrom_trueCanonicalSGS_iff G (i.val + 1) h).mp hh
  have hhi : h i = i :=
    (fixesLt_eq_true_iff h (i.val + 1)).mp hh_stab.2 i (Nat.lt_succ_self i.val)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [heq]
    exact (stabSubgroup (autSubgroup G) i.val).mul_mem hπ₀
      (stabSubgroup_antitone (autSubgroup G) (Nat.le_succ i.val) hh_stab)
  · rw [heq]
    simp [Equiv.Perm.mul_apply, hhi, hval]
  · intro π hπ hπval
    have hcoset : π ∈ {σ | ∃ t ∈ stabSubgroup (autSubgroup G) (i.val + 1), σ = π₀ * t} := by
      rw [← stab_fiber_eq_leftCoset (autSubgroup G) hπ₀]
      exact ⟨hπ, hπval.trans hval.symm⟩
    rcases hcoset with ⟨t, ht, rfl⟩
    have ht_gen : inGenSetFrom (trueCanonicalSGS G) (i.val + 1) t :=
      (inGenSetFrom_trueCanonicalSGS_iff G (i.val + 1) t).mpr ht
    exact canonCosetRep_is_lex_min hwf (i.val + 1) π₀ t ht_gen

/-- **Existence and Uniqueness of the Full Canonical SGS Table (`ak06_unique_full_canonical_sgs`):**
An `SGSTable n` equals `trueCanonicalSGS G` if and only if it is canonical for `G` AND
generates the full automorphism group `Aut(G)` at level `0`. -/
theorem ak06_unique_full_canonical_sgs {n : ℕ} (G : Graph n) (T : SGSTable n) :
    T = trueCanonicalSGS G ↔
      isCanonicalSGSTable T G = true ∧
      ∀ π : Equiv.Perm (Fin n), inGenSetFrom T 0 π ↔ isAut G π = true := by
  constructor
  · rintro rfl
    refine ⟨isCanonicalSGSTable_trueCanonicalSGS G, fun π => ?_⟩
    rw [inGenSetFrom_trueCanonicalSGS_iff G 0 π, stabSubgroup_zero, mem_autSubgroup]
  · rintro ⟨hcan, hfull⟩
    have hclosed : isClosedSGS T G = true := ((isCanonicalSGSTable_eq_true_iff T G).mp hcan).1
    have hwf : isWellFormedSGS T = true := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
    have hstab : ∀ m π, inGenSetFrom T m π ↔ π ∈ stabSubgroup (autSubgroup G) m :=
      genSubgroup_eq_stab_of_level_zero hclosed hfull
    apply SGSTable.ext
    intro i j
    cases hr : T.entry i j with
    | none =>
      symm
      rw [trueCanonicalSGS_entry_none_iff]
      intro π hπ hval
      have horb := ((isClosedSGS_subgroup_spec T G hclosed).2.1 i.val i.isLt j).mp
        ⟨π, (hstab i.val π).mpr hπ, hval⟩
      simp [hr] at horb
    | some r =>
      symm
      rw [trueCanonicalSGS_entry_some_iff]
      have hr_gen : inGenSetFrom T i.val r := inGenSetFrom_entry hwf (le_refl _) hr
      have hr_stab : r ∈ stabSubgroup (autSubgroup G) i.val := (hstab i.val r).mp hr_gen
      have hr_val : r i = j := (entry_some_spec_of_wf hwf hr).2
      refine ⟨⟨hr_stab, hr_val⟩, ?_⟩
      intro π hπ hπval
      have hmin : isCosetMin T (i.val + 1) r = true := isCosetMin_entry_of_canonical hcan hr
      have hlex := (isCosetMin_iff_lex_min hclosed (i.val + 1) r).mp hmin
      have hcoset : π ∈ {σ | ∃ t ∈ stabSubgroup (autSubgroup G) (i.val + 1), σ = r * t} := by
        rw [← stab_fiber_eq_leftCoset (autSubgroup G) hr_stab]
        exact ⟨hπ, hπval.trans hr_val.symm⟩
      rcases hcoset with ⟨t, ht, rfl⟩
      exact hlex t ((hstab (i.val + 1) t).mpr ht)

/-! ## Section 3: Exact `{0, 1}` Subgroup-Completeness Indicator (`C_full`) in `GapP` -/

/-- Executable Boolean predicate testing whether `π` is a coset-minimal element of the missing
automorphism fiber `Aut(G)^{[i ↦ j]}` relative to `H_{i + 1}(T)`. -/
def isMissingFiberMin {n : ℕ} (G : Graph n) (T : SGSTable n) (i j : Fin n)
    (π : Equiv.Perm (Fin n)) : Bool :=
  inAutFiber G i j π && isCosetMin T (i.val + 1) π

/-- The `#P` fiber-minimum count `N(G, T, i, j) = #{π ∈ Aut(G)^{[i ↦ j]} | isCosetMin T (i + 1) π}`. -/
def missingFiberMinCount {n : ℕ} (G : Graph n) (T : SGSTable n) (i j : Fin n) : ℕ :=
  countPerms (isMissingFiberMin G T i j)

/-- Exact `Finset.card` characterization of `missingFiberMinCount`. -/
theorem missingFiberMinCount_eq_card {n : ℕ} (G : Graph n) (T : SGSTable n) (i j : Fin n) :
    missingFiberMinCount G T i j =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun π => inAutFiber G i j π && isCosetMin T (i.val + 1) π)).card := by
  simpa [missingFiberMinCount, isMissingFiberMin] using countPerms_eq_card (isMissingFiberMin G T i j)

/-- Finite set of missing strictly upper-triangular pairs `(i, j)` of `T`. -/
def missingPairs {n : ℕ} (T : SGSTable n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2 ∧ T.entry p.1 p.2 = none)

/-- Single-pair factor in the Arvind–Kurur completeness product:
`1 - (N(G, T, i, j) : ℤ)` if `i < j` and `T.entry i j = none`, and `1` otherwise. -/
def cFullFactor {n : ℕ} (G : Graph n) (T : SGSTable n) (p : Fin n × Fin n) : ℤ :=
  if p.1 < p.2 ∧ T.entry p.1 p.2 = none then
    1 - (missingFiberMinCount G T p.1 p.2 : ℤ)
  else
    1

/-- The polynomial-product `GapP` completeness indicator:
`C_full(G, T) := ∏_{i < j, T.entry i j = none} (1 - N(G, T, i, j))`. -/
def cFull {n : ℕ} (G : Graph n) (T : SGSTable n) : ℤ :=
  ∏ p ∈ missingPairs T, (1 - (missingFiberMinCount G T p.1 p.2 : ℤ))

/-- Equivalent full-grid product formulation of `cFull G T` over all `(i, j) : Fin n × Fin n`. -/
theorem cFull_eq_prod_univ {n : ℕ} (G : Graph n) (T : SGSTable n) :
    cFull G T = ∏ p : Fin n × Fin n, cFullFactor G T p := by
  unfold cFull cFullFactor missingPairs
  rw [Finset.prod_filter]

/-- Helper: if `H_m(T) ⊊ Aut(G)^{[m]}` for some `m ≤ n`, there is a **largest** level `i < n`
where `H_i(T) ⊊ Aut(G)^{[i]}` and `H_{i + 1}(T) = Aut(G)^{[i + 1]}`. -/
private theorem exists_max_incomplete_level {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true)
    (hinc : ∃ π, isAut G π = true ∧ ¬ inGenSetFrom T 0 π) :
    ∃ i : Fin n,
      (∃ π₀ ∈ stabSubgroup (autSubgroup G) i.val, ¬ inGenSetFrom T i.val π₀) ∧
      (∀ π, inGenSetFrom T (i.val + 1) π ↔ π ∈ stabSubgroup (autSubgroup G) (i.val + 1)) := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  have hsub : ∀ m π, inGenSetFrom T m π → π ∈ stabSubgroup (autSubgroup G) m :=
    fun m _ hπ => (isClosedSGS_subgroup_spec T G hclosed).1 m hπ
  suffices ∀ k : ℕ, k ≤ n →
      (∃ π ∈ stabSubgroup (autSubgroup G) k, ¬ inGenSetFrom T k π) →
      ∃ i : Fin n, k ≤ i.val ∧
        (∃ π₀ ∈ stabSubgroup (autSubgroup G) i.val, ¬ inGenSetFrom T i.val π₀) ∧
        (∀ π, inGenSetFrom T (i.val + 1) π ↔ π ∈ stabSubgroup (autSubgroup G) (i.val + 1)) by
    rcases hinc with ⟨π, haut, hnot⟩
    obtain ⟨i, _, hi1, hi2⟩ := this 0 (Nat.zero_le n) ⟨π, ⟨haut, fixesLt_zero π⟩, hnot⟩
    exact ⟨i, hi1, hi2⟩
  intro k hk hne
  by_cases hkn : k < n
  · by_cases hnext : ∃ π ∈ stabSubgroup (autSubgroup G) (k + 1), ¬ inGenSetFrom T (k + 1) π
    · obtain ⟨i, hki, hi1, hi2⟩ :=
        exists_max_incomplete_level_aux hclosed hsub (k + 1) (Nat.succ_le_of_lt hkn) hnext
      exact ⟨i, Nat.le_of_succ_le hki, hi1, hi2⟩
    · refine ⟨⟨k, hkn⟩, le_refl k, hne, ?_⟩
      intro π
      constructor
      · exact hsub (k + 1) π
      · intro hπ
        by_contra hnot
        exact hnext ⟨π, hπ, hnot⟩
  · exfalso
    rcases hne with ⟨π, hπ, hnot⟩
    have h1 : π = 1 := eq_one_of_fixesLt_ge (Nat.le_of_not_lt hkn) hπ.2
    subst h1
    exact hnot (inGenSetFrom_one hwf k)
where
  exists_max_incomplete_level_aux {n : ℕ} {T : SGSTable n} {G : Graph n}
      (hclosed : isClosedSGS T G = true)
      (hsub : ∀ m π, inGenSetFrom T m π → π ∈ stabSubgroup (autSubgroup G) m)
      (k : ℕ) (hk : k ≤ n)
      (hne : ∃ π ∈ stabSubgroup (autSubgroup G) k, ¬ inGenSetFrom T k π) :
      ∃ i : Fin n, k ≤ i.val ∧
        (∃ π₀ ∈ stabSubgroup (autSubgroup G) i.val, ¬ inGenSetFrom T i.val π₀) ∧
        (∀ π, inGenSetFrom T (i.val + 1) π ↔ π ∈ stabSubgroup (autSubgroup G) (i.val + 1)) := by
    have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
    by_cases hkn : k < n
    · by_cases hnext : ∃ π ∈ stabSubgroup (autSubgroup G) (k + 1), ¬ inGenSetFrom T (k + 1) π
      · obtain ⟨i, hki, hi1, hi2⟩ :=
          exists_max_incomplete_level_aux hclosed hsub (k + 1) (Nat.succ_le_of_lt hkn) hnext
        exact ⟨i, Nat.le_of_succ_le hki, hi1, hi2⟩
      · refine ⟨⟨k, hkn⟩, le_refl k, hne, ?_⟩
        intro π
        constructor
        · exact hsub (k + 1) π
        · intro hπ
          by_contra hnot
          exact hnext ⟨π, hπ, hnot⟩
    · exfalso
      rcases hne with ⟨π, hπ, hnot⟩
      have h1 : π = 1 := eq_one_of_fixesLt_ge (Nat.le_of_not_lt hkn) hπ.2
      subst h1
      exact hnot (inGenSetFrom_one hwf k)
  termination_by n - k

/-- **Key Cancellation Dichotomy (`ak06_C_full_dichotomy` / `ak06_sgs_complete_gap_zero_one`):**
For every canonical SGS table `T` of `G` (`isCanonicalSGSTable T G = true`):
1. If `T = trueCanonicalSGS G` (equivalently `H_0(T) = Aut(G)`), then `cFull G T = 1`.
2. If `T ≠ trueCanonicalSGS G` (equivalently `H_0(T) ⊊ Aut(G)`), then `cFull G T = 0`. -/
theorem ak06_C_full_dichotomy {n : ℕ} (G : Graph n) (T : SGSTable n)
    (hcan : isCanonicalSGSTable T G = true) :
    (T = trueCanonicalSGS G → cFull G T = 1) ∧
    (T ≠ trueCanonicalSGS G → cFull G T = 0) := by
  have hclosed : isClosedSGS T G = true := ((isCanonicalSGSTable_eq_true_iff T G).mp hcan).1
  have hwf : isWellFormedSGS T = true := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  constructor
  · rintro rfl
    unfold cFull
    apply Finset.prod_eq_one
    intro p hp
    simp only [missingPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hzero : missingFiberMinCount G (trueCanonicalSGS G) p.1 p.2 = 0 := by
      rw [missingFiberMinCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro π _
      simp only [Bool.and_eq_true, not_and]
      intro hfib _
      obtain ⟨hπ, hval⟩ := (inAutFiber_eq_true_iff G p.1 p.2 π).mp hfib
      exact (trueCanonicalSGS_entry_none_iff G p.1 p.2).mp hp.2 π hπ hval
    simp [hzero]
  · intro hne
    have hnotfull : ¬ (∀ π, inGenSetFrom T 0 π ↔ isAut G π = true) := by
      intro hfull
      exact hne ((ak06_unique_full_canonical_sgs G T).mpr ⟨hcan, hfull⟩)
    have hinc : ∃ π, isAut G π = true ∧ ¬ inGenSetFrom T 0 π := by
      by_contra hall
      apply hnotfull
      intro π
      constructor
      · intro hπ
        exact ((isClosedSGS_subgroup_spec T G hclosed).1 0 hπ).1
      · intro haut
        by_contra hnot
        exact hall ⟨π, haut, hnot⟩
    obtain ⟨i, ⟨π₀, hπ₀_stab, hπ₀_not⟩, hnext_eq⟩ := exists_max_incomplete_level hclosed hinc
    let jstar : Fin n := π₀ i
    have hmissing : T.entry i jstar = none := by
      cases hr : T.entry i jstar with
      | none => rfl
      | some r =>
        exfalso
        have hr_gen : inGenSetFrom T i.val r := inGenSetFrom_entry hwf (le_refl _) hr
        have hr_stab : r ∈ stabSubgroup (autSubgroup G) i.val :=
          (isClosedSGS_subgroup_spec T G hclosed).1 i.val hr_gen
        have hr_val : r i = jstar := (entry_some_spec_of_wf hwf hr).2
        have htail_stab : r⁻¹ * π₀ ∈ stabSubgroup (autSubgroup G) (i.val + 1) := by
          refine ⟨(autSubgroup G).mul_mem ((autSubgroup G).inv_mem hr_stab.1) hπ₀_stab.1, ?_⟩
          apply fixesLt_succ_of_fix (fixesLt_mul (fixesLt_inv hr_stab.2) hπ₀_stab.2)
          simp only [Equiv.Perm.mul_apply]
          have : r⁻¹ (π₀ i) = r⁻¹ (r i) := congrArg (fun x => r⁻¹ x) hr_val.symm
          rw [this]
          change (r⁻¹ * r) i = i
          simp
        have htail_gen : inGenSetFrom T (i.val + 1) (r⁻¹ * π₀) := (hnext_eq _).mpr htail_stab
        have hπ₀_gen : inGenSetFrom T i.val π₀ := by
          rw [inGenSetFrom_lt_iff T i.isLt]
          exact ⟨jstar, r, hr, r⁻¹ * π₀, htail_gen, by simp⟩
        exact hπ₀_not hπ₀_gen
    have hij : i < jstar := by
      have hle : i ≤ jstar := le_apply_of_fixesLt hπ₀_stab.2
      rcases eq_or_lt_of_le hle with heq | hlt
      · exfalso
        rw [← heq, entry_diag_of_wf hwf i] at hmissing
        cases hmissing
      · exact hlt
    have hmem_pair : (i, jstar) ∈ missingPairs T := by
      simp [missingPairs, hij, hmissing]
    have hcount_one : missingFiberMinCount G T i jstar = 1 := by
      rw [missingFiberMinCount_eq_card]
      apply card_isCosetMin_of_leftCoset_eq_one hclosed (i.val + 1) π₀ (inAutFiber G i jstar)
      intro σ
      rw [inAutFiber_eq_true_iff]
      have hcos := congrFun (congrArg Set.Mem (stab_fiber_eq_leftCoset (autSubgroup G) hπ₀_stab)) σ
      change (σ ∈ stabSubgroup (autSubgroup G) i.val ∧ σ i = jstar) ↔ _
      have hmem_iff :
          (σ ∈ stabSubgroup (autSubgroup G) i.val ∧ σ i = π₀ i) ↔
            ∃ h ∈ stabSubgroup (autSubgroup G) (i.val + 1), σ = π₀ * h := by
        simpa using
          Set.ext_iff.mp (stab_fiber_eq_leftCoset (autSubgroup G) hπ₀_stab) σ
      rw [show jstar = π₀ i from rfl, hmem_iff]
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h, (hnext_eq h).mpr hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨h, (hnext_eq h).mp hh, rfl⟩
    unfold cFull
    apply Finset.prod_eq_zero hmem_pair
    simp [hcount_one]

/-- Exact `{0, 1}` Kronecker-delta form of `cFull G T` on canonical SGS tables. -/
theorem ak06_sgs_complete_gap_zero_one {n : ℕ} (G : Graph n) (T : SGSTable n)
    (hcan : isCanonicalSGSTable T G = true) :
    cFull G T = if T = trueCanonicalSGS G then 1 else 0 := by
  split_ifs with h
  · exact (ak06_C_full_dichotomy G T hcan).1 h
  · exact (ak06_C_full_dichotomy G T hcan).2 h

/-! ## Section 4: Arvind–Kurur `F_SPP` Functional and Exact `{0, 1}` Theorem -/

/-- Executable Boolean predicate testing whether `σ` is an isomorphism `G₀ → G₁` that is
left-coset minimal relative to `H_0(T)`. -/
def isIsoMin {n : ℕ} (G₀ G₁ : Graph n) (T : SGSTable n) (σ : Equiv.Perm (Fin n)) : Bool :=
  isIso G₀ G₁ σ && isCosetMin T 0 σ

/-- The `#P` count `#{σ ∈ isoSet G₀ G₁ | isCosetMin T 0 σ = true}`. -/
def isoMinCount {n : ℕ} (G₀ G₁ : Graph n) (T : SGSTable n) : ℕ :=
  countPerms (isIsoMin G₀ G₁ T)

/-- Exact `Finset.card` characterization of `isoMinCount`. -/
theorem isoMinCount_eq_card {n : ℕ} (G₀ G₁ : Graph n) (T : SGSTable n) :
    isoMinCount G₀ G₁ T =
      ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => isIso G₀ G₁ σ && isCosetMin T 0 σ)).card := by
  simpa [isoMinCount, isIsoMin] using countPerms_eq_card (isIsoMin G₀ G₁ T)

/-- At `T* = trueCanonicalSGS G₀`, `isoMinCount G₀ G₁ T*` equals `1` if `Isomorphic G₀ G₁`
and `0` otherwise. -/
theorem isoMinCount_trueCanonicalSGS {n : ℕ} (G₀ G₁ : Graph n) :
    isoMinCount G₀ G₁ (trueCanonicalSGS G₀) = if Isomorphic G₀ G₁ then 1 else 0 := by
  split_ifs with hiso
  · rcases hiso with ⟨σ₀, hσ₀⟩
    rw [isoMinCount_eq_card]
    apply card_isCosetMin_of_leftCoset_eq_one (isClosedSGS_trueCanonicalSGS G₀) 0 σ₀ (isIso G₀ G₁)
    intro σ
    have hcos := Set.ext_iff.mp (isoSet_eq_leftCoset hσ₀) σ
    change isIso G₀ G₁ σ = true ↔ _
    have hmem : isIso G₀ G₁ σ = true ↔ ∃ h ∈ autSubgroup G₀, σ = σ₀ * h := by
      simpa [isoSet] using hcos
    rw [hmem]
    constructor
    · rintro ⟨h, hh, rfl⟩
      refine ⟨h, ?_, rfl⟩
      rw [inGenSetFrom_trueCanonicalSGS_iff G₀ 0 h, stabSubgroup_zero]
      exact hh
    · rintro ⟨h, hh, rfl⟩
      rw [inGenSetFrom_trueCanonicalSGS_iff G₀ 0 h, stabSubgroup_zero] at hh
      exact ⟨h, hh, rfl⟩
  · rw [isoMinCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _
    simp only [Bool.and_eq_true, not_and]
    intro hσ _
    exact hiso ⟨σ, hσ⟩

/-- The Arvind–Kurur (2006) `GapP` functional on graph pairs `(G₀, G₁)`:
`F_SPP(G₀, G₁) := ∑_{T : isCanonicalSGSTable T G₀} C_full(G₀, T) * isoMinCount(G₀, G₁, T)`. -/
def F_SPP {n : ℕ} (G₀ G₁ : Graph n) : ℤ :=
  ∑ T ∈ (Finset.univ : Finset (SGSTable n)).filter (fun T => isCanonicalSGSTable T G₀ = true),
    cFull G₀ T * (isoMinCount G₀ G₁ T : ℤ)

/-- All non-full canonical SGS tables cancel out of `F_SPP`, leaving only `trueCanonicalSGS G₀`. -/
theorem ak06_F_SPP_eq_trueCanonical {n : ℕ} (G₀ G₁ : Graph n) :
    F_SPP G₀ G₁ = (isoMinCount G₀ G₁ (trueCanonicalSGS G₀) : ℤ) := by
  unfold F_SPP
  have hmem : trueCanonicalSGS G₀ ∈
      (Finset.univ : Finset (SGSTable n)).filter (fun T => isCanonicalSGSTable T G₀ = true) := by
    simp [isCanonicalSGSTable_trueCanonicalSGS G₀]
  rw [Finset.sum_eq_single (trueCanonicalSGS G₀)]
  · rw [(ak06_C_full_dichotomy G₀ _ (isCanonicalSGSTable_trueCanonicalSGS G₀)).1 rfl, one_mul]
  · intro T hT hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [(ak06_C_full_dichotomy G₀ T hT).2 hne, zero_mul]
  · intro hnot
    exact False.elim (hnot hmem)

/-- **Exact `{0, 1}` Gap Dichotomy (`ak06_F_SPP_exact_zero_one`):**
`F_SPP G₀ G₁ = 1` if `Isomorphic G₀ G₁`, and `F_SPP G₀ G₁ = 0` if `¬ Isomorphic G₀ G₁`. -/
theorem ak06_F_SPP_exact_zero_one {n : ℕ} (G₀ G₁ : Graph n) :
    F_SPP G₀ G₁ = if Isomorphic G₀ G₁ then 1 else 0 := by
  rw [ak06_F_SPP_eq_trueCanonical, isoMinCount_trueCanonicalSGS]
  split_ifs <;> rfl

/-- Equivalent split form of `ak06_F_SPP_exact_zero_one`. -/
theorem ak06_F_SPP_iff_isomorphic {n : ℕ} (G₀ G₁ : Graph n) :
    (Isomorphic G₀ G₁ → F_SPP G₀ G₁ = 1) ∧
    (¬ Isomorphic G₀ G₁ → F_SPP G₀ G₁ = 0) := by
  rw [ak06_F_SPP_exact_zero_one]
  constructor
  · intro h; simp [h]
  · intro h; simp [h]

/-! ## Section 5: Concrete `{-1, 0, +1}` Signed-Leaf `GapP` Realization & `GI ∈ SPP` -/

/-- A signed leaf weight `w : ℤ` is unit-signed (`IsUnitSign w`) iff `w ∈ {-1, 0, 1}`. -/
def IsUnitSign (z : ℤ) : Prop := z = -1 ∨ z = 0 ∨ z = 1

/-- Products of unit-signed integers remain unit-signed. -/
theorem isUnitSign_mul {a b : ℤ} (ha : IsUnitSign a) (hb : IsUnitSign b) :
    IsUnitSign (a * b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [IsUnitSign]

/-- Finite products of unit-signed integers remain unit-signed. -/
theorem isUnitSign_prod {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, IsUnitSign (f i)) :
    IsUnitSign (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => exact Or.inr (Or.inr rfl)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isUnitSign_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Single-pair `{-1, 0, +1}` signed leaf evaluator for the factor `cFullFactor G T p`:
`none` contributes `+1`, while `some π` contributes `-1` iff `p.1 < p.2`, `T.entry p.1 p.2 = none`,
and `isMissingFiberMin G T p.1 p.2 π = true`. -/
def cFullFactorLeaf {n : ℕ} (G : Graph n) (T : SGSTable n) (p : Fin n × Fin n) :
    Option (Equiv.Perm (Fin n)) → ℤ
  | none => 1
  | some π =>
    if p.1 < p.2 ∧ T.entry p.1 p.2 = none ∧ isMissingFiberMin G T p.1 p.2 π = true then
      -1
    else
      0

/-- Every value of `cFullFactorLeaf` lies in `{-1, 0, 1}`. -/
theorem isUnitSign_cFullFactorLeaf {n : ℕ} (G : Graph n) (T : SGSTable n) (p : Fin n × Fin n)
    (opt : Option (Equiv.Perm (Fin n))) :
    IsUnitSign (cFullFactorLeaf G T p opt) := by
  cases opt with
  | none => exact Or.inr (Or.inr rfl)
  | some π =>
    change IsUnitSign
      (if p.1 < p.2 ∧ T.entry p.1 p.2 = none ∧ isMissingFiberMin G T p.1 p.2 π = true then
        -1
      else
        0)
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

/-- Summing `cFullFactorLeaf G T p` over `Option (Equiv.Perm (Fin n))` recovers `cFullFactor G T p`. -/
theorem sum_cFullFactorLeaf_eq {n : ℕ} (G : Graph n) (T : SGSTable n) (p : Fin n × Fin n) :
    ∑ opt : Option (Equiv.Perm (Fin n)), cFullFactorLeaf G T p opt = cFullFactor G T p := by
  rw [Fintype.sum_option]
  unfold cFullFactor cFullFactorLeaf
  by_cases hcond : p.1 < p.2 ∧ T.entry p.1 p.2 = none
  · simp only [hcond, true_and, ↓reduceIte]
    have hsum :
        (∑ π : Equiv.Perm (Fin n),
            if isMissingFiberMin G T p.1 p.2 π = true then (-1 : ℤ) else 0) =
          -(missingFiberMinCount G T p.1 p.2 : ℤ) := by
      rw [missingFiberMinCount_eq_card, Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul]
      simp [isMissingFiberMin]
    rw [hsum]
    ring
  · have hfalse : ∀ π : Equiv.Perm (Fin n),
        ¬ (p.1 < p.2 ∧ T.entry p.1 p.2 = none ∧ isMissingFiberMin G T p.1 p.2 π = true) :=
      fun _ h => hcond ⟨h.1, h.2.1⟩
    simp [hcond, hfalse]

/-- Product-of-leaves signed evaluator `cFullLeafSign G T ψ` over the grid
`ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n))`. -/
def cFullLeafSign {n : ℕ} (G : Graph n) (T : SGSTable n)
    (ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n))) : ℤ :=
  ∏ p : Fin n × Fin n, cFullFactorLeaf G T p (ψ p)

/-- Every value of `cFullLeafSign` lies in `{-1, 0, 1}`. -/
theorem isUnitSign_cFullLeafSign {n : ℕ} (G : Graph n) (T : SGSTable n)
    (ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n))) :
    IsUnitSign (cFullLeafSign G T ψ) :=
  isUnitSign_prod Finset.univ _ (fun p _ => isUnitSign_cFullFactorLeaf G T p (ψ p))

/-- Summing `cFullLeafSign G T ψ` over all `ψ` yields `cFull G T`. -/
theorem sum_cFullLeafSign_eq_cFull {n : ℕ} (G : Graph n) (T : SGSTable n) :
    ∑ ψ : (Fin n × Fin n → Option (Equiv.Perm (Fin n))), cFullLeafSign G T ψ = cFull G T := by
  rw [cFull_eq_prod_univ]
  unfold cFullLeafSign
  rw [← Fintype.prod_sum]
  refine Finset.prod_congr rfl fun p _ => sum_cFullFactorLeaf_eq G T p

/-- Complete Arvind–Kurur nondeterministic witness tuple at vertex count `n`:
1. a candidate canonical SGS table `T : SGSTable n`,
2. a grid `ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n))` expanding the `C_full` product, and
3. a candidate canonical isomorphism `σ : Equiv.Perm (Fin n)`. -/
abbrev AK06Witness (n : ℕ) : Type :=
  SGSTable n × (Fin n × Fin n → Option (Equiv.Perm (Fin n))) × Equiv.Perm (Fin n)

/-- Executable `{-1, 0, +1}` signed leaf evaluator for `GI ∈ SPP` on graph pair `(G₀, G₁)` and
witness `(T, ψ, σ) : AK06Witness n`. -/
def ak06LeafSign {n : ℕ} (G₀ G₁ : Graph n) (w : AK06Witness n) : ℤ :=
  if isCanonicalSGSTable w.1 G₀ && isIsoMin G₀ G₁ w.1 w.2.2 then
    cFullLeafSign G₀ w.1 w.2.1
  else
    0

/-- Accepting-leaf predicate (`ak06LeafSign = +1`) for the `#P` difference realization of `F_SPP`. -/
def ak06Acc {n : ℕ} (G₀ G₁ : Graph n) (w : AK06Witness n) : Bool :=
  decide (ak06LeafSign G₀ G₁ w = 1)

/-- Rejecting-leaf predicate (`ak06LeafSign = -1`) for the `#P` difference realization of `F_SPP`. -/
def ak06Rej {n : ℕ} (G₀ G₁ : Graph n) (w : AK06Witness n) : Bool :=
  decide (ak06LeafSign G₀ G₁ w = -1)

/-- Every leaf sign of `ak06LeafSign` lies in `{-1, 0, 1}`. -/
theorem isUnitSign_ak06LeafSign {n : ℕ} (G₀ G₁ : Graph n) (w : AK06Witness n) :
    IsUnitSign (ak06LeafSign G₀ G₁ w) := by
  unfold ak06LeafSign
  split_ifs
  · exact isUnitSign_cFullLeafSign G₀ w.1 w.2.1
  · exact Or.inr (Or.inl rfl)

/-- Every unit-signed leaf equals `(+1 if acc) - (+1 if rej)`. -/
theorem unitSign_eq_acc_sub_rej {z : ℤ} (hz : IsUnitSign z) :
    z = (if z = 1 then (1 : ℤ) else 0) - (if z = -1 then (1 : ℤ) else 0) := by
  rcases hz with rfl | rfl | rfl <;> decide

/-- **Exact `GapP` Signed-Leaf Sum Identity (`ak06_gap_sum_eq_F_SPP`):**
Summing `ak06LeafSign G₀ G₁` over all witnesses `w : AK06Witness n` equals `F_SPP G₀ G₁`. -/
theorem ak06_gap_sum_eq_F_SPP {n : ℕ} (G₀ G₁ : Graph n) :
    ∑ w : AK06Witness n, ak06LeafSign G₀ G₁ w = F_SPP G₀ G₁ := by
  unfold AK06Witness ak06LeafSign F_SPP
  rw [Fintype.sum_prod_type]
  trans ∑ T : SGSTable n,
      if isCanonicalSGSTable T G₀ = true then
        cFull G₀ T * (isoMinCount G₀ G₁ T : ℤ)
      else
        0
  · refine Finset.sum_congr rfl fun T _ => ?_
    rw [Fintype.sum_prod_type]
    by_cases hcan : isCanonicalSGSTable T G₀ = true
    · simp only [hcan, Bool.true_and, ↓reduceIte]
      have hinner : ∀ ψ : Fin n × Fin n → Option (Equiv.Perm (Fin n)),
          (∑ σ : Equiv.Perm (Fin n),
              if isIsoMin G₀ G₁ T σ = true then cFullLeafSign G₀ T ψ else 0) =
            cFullLeafSign G₀ T ψ * (isoMinCount G₀ G₁ T : ℤ) := by
        intro ψ
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
          isoMinCount_eq_card]
        simp [isIsoMin, mul_comm]
      simp_rw [hinner, ← Finset.sum_mul, sum_cFullLeafSign_eq_cFull]
    · simp [hcan]
  · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Exact `#P` Difference Identity (`ak06_acc_sub_rej_eq_F_SPP`):**
`#(ak06Acc G₀ G₁) - #(ak06Rej G₀ G₁) = F_SPP G₀ G₁`. -/
theorem ak06_acc_sub_rej_eq_F_SPP {n : ℕ} (G₀ G₁ : Graph n) :
    (((Finset.univ : Finset (AK06Witness n)).filter (fun w => ak06Acc G₀ G₁ w = true)).card : ℤ) -
    (((Finset.univ : Finset (AK06Witness n)).filter (fun w => ak06Rej G₀ G₁ w = true)).card : ℤ) =
      F_SPP G₀ G₁ := by
  rw [← ak06_gap_sum_eq_F_SPP G₀ G₁]
  have hpoint : ∀ w : AK06Witness n,
      ak06LeafSign G₀ G₁ w =
        (if ak06Acc G₀ G₁ w = true then (1 : ℤ) else 0) -
        (if ak06Rej G₀ G₁ w = true then (1 : ℤ) else 0) := by
    intro w
    simpa [ak06Acc, ak06Rej] using unitSign_eq_acc_sub_rej (isUnitSign_ak06LeafSign G₀ G₁ w)
  calc
    (((Finset.univ : Finset (AK06Witness n)).filter (fun w => ak06Acc G₀ G₁ w = true)).card : ℤ) -
      (((Finset.univ : Finset (AK06Witness n)).filter (fun w => ak06Rej G₀ G₁ w = true)).card : ℤ)
      = (∑ w : AK06Witness n, if ak06Acc G₀ G₁ w = true then (1 : ℤ) else 0) -
        (∑ w : AK06Witness n, if ak06Rej G₀ G₁ w = true then (1 : ℤ) else 0) := by
          simp [Finset.sum_boole]
    _ = ∑ w : AK06Witness n,
          ((if ak06Acc G₀ G₁ w = true then (1 : ℤ) else 0) -
           (if ak06Rej G₀ G₁ w = true then (1 : ℤ) else 0)) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ w : AK06Witness n, ak06LeafSign G₀ G₁ w := by
          refine Finset.sum_congr rfl fun w _ => (hpoint w).symm

/-- Cardinality ceiling for `Equiv.Perm (Fin n)`: `|S_n| = n! ≤ (n + 1)^n`. -/
theorem card_perm_le_pow (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) ≤ (n + 1) ^ n := by
  rw [Fintype.card_perm, Fintype.card_fin]
  calc
    n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 1) ^ n := Nat.pow_le_pow_left (Nat.le_succ n) n

/-- Helper: `1 + a ^ b ≤ 2 ^ ((b + 1) * (Nat.size a + 1))` for all `a, b : ℕ`. -/
private theorem one_add_pow_le_two_pow (a b : ℕ) :
    1 + a ^ b ≤ 2 ^ ((b + 1) * (Nat.size a + 1)) := by
  have ha : a ≤ 2 ^ Nat.size a := Nat.le_of_lt (Nat.lt_size_self a)
  have h1 : a ^ b ≤ (2 ^ Nat.size a) ^ b := Nat.pow_le_pow_left ha b
  have h2 : (2 ^ Nat.size a) ^ b = 2 ^ (Nat.size a * b) := (Nat.pow_mul 2 _ _).symm
  have h3 : Nat.size a * b + 1 ≤ (b + 1) * (Nat.size a + 1) := by
    nlinarith
  have h4 : 1 ≤ 2 ^ (Nat.size a * b) := Nat.one_le_pow _ _ (by decide)
  calc
    1 + a ^ b ≤ 2 ^ (Nat.size a * b) + 2 ^ (Nat.size a * b) := Nat.add_le_add h4 (h2 ▸ h1)
    _ = 2 ^ (Nat.size a * b + 1) := by rw [Nat.pow_succ]; ring
    _ ≤ 2 ^ ((b + 1) * (Nat.size a + 1)) := Nat.pow_le_pow_right (by decide) h3

/-- Explicit polynomial witness bit-length ceiling for `AK06Witness n`:
`|AK06Witness n| ≤ 2 ^ ((2 * n^2 + 1) * (n + 1) * (Nat.size (n + 1) + 1))`, which is bounded
by `2 ^ (6 * (n + 1)^4)` (`O(n³ log n)` bits!). -/
theorem card_ak06Witness_le_two_pow_poly (n : ℕ) :
    Fintype.card (AK06Witness n) ≤ 2 ^ (6 * (n + 1) ^ 4) := by
  have hopt : Fintype.card (Option (Equiv.Perm (Fin n))) ≤
      2 ^ ((n + 1) * (Nat.size (n + 1) + 1)) := by
    rw [Fintype.card_option, add_comm]
    exact le_trans (Nat.add_le_add_left (card_perm_le_pow n) 1) (one_add_pow_le_two_pow (n + 1) n)
  have hperm : Fintype.card (Equiv.Perm (Fin n)) ≤
      2 ^ ((n + 1) * (Nat.size (n + 1) + 1)) := by
    exact le_trans (Nat.le_add_left _ 1)
      (le_trans (Nat.add_le_add_left (card_perm_le_pow n) 1) (one_add_pow_le_two_pow (n + 1) n))
  have hsgs : Fintype.card (SGSTable n) =
      (Fintype.card (Option (Equiv.Perm (Fin n)))) ^ (n * n) := by
    rw [Fintype.card_congr (sgsTableEquiv n)]
    simp [Fintype.card_pi, Fintype.card_fin, pow_mul]
  have hgrid : Fintype.card (Fin n × Fin n → Option (Equiv.Perm (Fin n))) =
      (Fintype.card (Option (Equiv.Perm (Fin n)))) ^ (n * n) := by
    simp [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin]
  have hbits_sz : Nat.size (n + 1) + 1 ≤ 2 * (n + 1) := by
    have hs : Nat.size (n + 1) ≤ n + 1 := Nat.size_le.mpr Nat.lt_two_pow_self
    omega
  have hbase : (n + 1) * (Nat.size (n + 1) + 1) ≤ 2 * (n + 1) ^ 2 := by
    calc
      (n + 1) * (Nat.size (n + 1) + 1) ≤ (n + 1) * (2 * (n + 1)) :=
        Nat.mul_le_mul_left (n + 1) hbits_sz
      _ = 2 * (n + 1) ^ 2 := by ring
  have hexp :
      (2 * (n * n) + 1) * ((n + 1) * (Nat.size (n + 1) + 1)) ≤ 6 * (n + 1) ^ 4 := by
    have hnn : 2 * (n * n) + 1 ≤ 3 * (n + 1) ^ 2 := by nlinarith
    calc
      (2 * (n * n) + 1) * ((n + 1) * (Nat.size (n + 1) + 1))
        ≤ (3 * (n + 1) ^ 2) * (2 * (n + 1) ^ 2) := Nat.mul_le_mul hnn hbase
      _ = 6 * (n + 1) ^ 4 := by ring
  have hcard : Fintype.card (AK06Witness n) ≤
      (2 ^ ((n + 1) * (Nat.size (n + 1) + 1))) ^ (2 * (n * n) + 1) := by
    unfold AK06Witness
    rw [Fintype.card_prod, Fintype.card_prod, hsgs, hgrid]
    set B := 2 ^ ((n + 1) * (Nat.size (n + 1) + 1))
    have h1 : Fintype.card (Option (Equiv.Perm (Fin n))) ^ (n * n) ≤ B ^ (n * n) :=
      Nat.pow_le_pow_left hopt (n * n)
    calc
      Fintype.card (Option (Equiv.Perm (Fin n))) ^ (n * n) *
        (Fintype.card (Option (Equiv.Perm (Fin n))) ^ (n * n) *
          Fintype.card (Equiv.Perm (Fin n)))
        ≤ B ^ (n * n) * (B ^ (n * n) * B) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 hperm)
      _ = B ^ (2 * (n * n) + 1) := by
          rw [two_mul, pow_add, pow_add, pow_one, mul_assoc]
  calc
    Fintype.card (AK06Witness n)
      ≤ (2 ^ ((n + 1) * (Nat.size (n + 1) + 1))) ^ (2 * (n * n) + 1) := hcard
    _ = 2 ^ (((n + 1) * (Nat.size (n + 1) + 1)) * (2 * (n * n) + 1)) := (Nat.pow_mul 2 _ _).symm
    _ = 2 ^ ((2 * (n * n) + 1) * ((n + 1) * (Nat.size (n + 1) + 1))) := by rw [mul_comm]
    _ ≤ 2 ^ (6 * (n + 1) ^ 4) := Nat.pow_le_pow_right (by decide) hexp

/-! ## Section 6: Sized Complexity-Class Definitions (`InGapP`, `InSPP`) and Flagship Theorem 1 -/

/-- A sized-family `GapP` witness machine over input family `Inst : ℕ → Type`:
consists of a polynomial-bit-width finite witness family `Witness : ℕ → Type`
(`|Witness n| ≤ 2 ^ (c * (n + 1) ^ d)`), together with accepting and rejecting leaf predicates
`acc, rej : ∀ {n}, Inst n → Witness n → Bool`. -/
structure GapPWitnessFamily (Inst : ℕ → Type) where
  -- Witness space at size parameter `n`.
  Witness : ℕ → Type
  -- Finiteness of each witness space.
  fintypeWitness : ∀ n, Fintype (Witness n)
  -- Polynomial bit-length coefficient `c`.
  polyC : ℕ
  -- Polynomial bit-length degree `d`.
  polyD : ℕ
  -- Cardinality ceiling `|Witness n| ≤ 2 ^ (c * (n + 1) ^ d)`.
  card_le : ∀ n, @Fintype.card (Witness n) (fintypeWitness n) ≤ 2 ^ (polyC * (n + 1) ^ polyD)
  -- Accepting-leaf Boolean predicate.
  acc : ∀ {n}, Inst n → Witness n → Bool
  -- Rejecting-leaf Boolean predicate.
  rej : ∀ {n}, Inst n → Witness n → Bool

/-- Gap value `#(acc x) - #(rej x)` computed by a `GapPWitnessFamily` on instance `x : Inst n`. -/
def GapPWitnessFamily.gap {Inst : ℕ → Type} (M : GapPWitnessFamily Inst) {n : ℕ}
    (x : Inst n) : ℤ :=
  letI := M.fintypeWitness n
  (((Finset.univ : Finset (M.Witness n)).filter (fun w => M.acc x w = true)).card : ℤ) -
  (((Finset.univ : Finset (M.Witness n)).filter (fun w => M.rej x w = true)).card : ℤ)

/-- An integer-valued function family `f : ∀ n : ℕ, Inst n → ℤ` lies in `InGapP` iff it is
realized as `M.gap` by a polynomial-bit-width `GapPWitnessFamily`. -/
def InGapP {Inst : ℕ → Type} (f : ∀ n : ℕ, Inst n → ℤ) : Prop :=
  ∃ M : GapPWitnessFamily Inst, ∀ (n : ℕ) (x : Inst n), M.gap x = f n x

/-- A sized decision problem `L : ∀ n : ℕ, Inst n → Prop` lies in **`InSPP`** iff there exists a
`GapPWitnessFamily` whose gap value is strictly `1` on positive instances and `0` on negative
instances. -/
def InSPP {Inst : ℕ → Type} (L : ∀ n : ℕ, Inst n → Prop) : Prop :=
  ∃ M : GapPWitnessFamily Inst,
    ∀ (n : ℕ) (x : Inst n), (L n x → M.gap x = 1) ∧ (¬ L n x → M.gap x = 0)

/-- The Graph Isomorphism input family: pairs of `n`-vertex simple graphs `Graph n × Graph n`. -/
abbrev GraphPair (n : ℕ) : Type := Graph n × Graph n

/-- The Graph Isomorphism language `GraphIsomorphismLang` on `GraphPair n`. -/
def GraphIsomorphismLang (n : ℕ) (p : GraphPair n) : Prop :=
  Isomorphic p.1 p.2

/-- The Graph Non-Isomorphism language `GraphNonIsomorphismLang` (`co-GI`) on `GraphPair n`. -/
def GraphNonIsomorphismLang (n : ℕ) (p : GraphPair n) : Prop :=
  ¬ Isomorphic p.1 p.2

/-- Explicit `GapPWitnessFamily` realizing `F_SPP` for Graph Isomorphism. -/
def ak06GIGapFamily : GapPWitnessFamily GraphPair where
  Witness := AK06Witness
  fintypeWitness := fun _ => inferInstance
  polyC := 6
  polyD := 4
  card_le := card_ak06Witness_le_two_pow_poly
  acc := fun p w => ak06Acc p.1 p.2 w
  rej := fun p w => ak06Rej p.1 p.2 w

/-- `ak06GIGapFamily.gap (G₀, G₁)` equals `F_SPP G₀ G₁`. -/
theorem ak06GIGapFamily_gap_eq {n : ℕ} (p : GraphPair n) :
    ak06GIGapFamily.gap p = F_SPP p.1 p.2 :=
  ak06_acc_sub_rej_eq_F_SPP p.1 p.2

/-- `F_SPP` belongs to `InGapP`. -/
theorem ak06_F_SPP_in_GapP : InGapP (fun (n : ℕ) (p : GraphPair n) => F_SPP p.1 p.2) :=
  ⟨ak06GIGapFamily, fun _ p => ak06GIGapFamily_gap_eq p⟩

/-- **Flagship Theorem 1 (`ak06_gi_in_SPP` — Arvind–Kurur 2006, Theorem 1.1 / 4.2):**
Graph Isomorphism belongs to `SPP`: `ak06GIGapFamily` achieves gap `1` on isomorphic graph
pairs and gap `0` on non-isomorphic graph pairs with witness bit-length `≤ 6 · (n + 1)^4`. -/
theorem ak06_gi_in_SPP : InSPP GraphIsomorphismLang := by
  refine ⟨ak06GIGapFamily, fun _ p => ?_⟩
  rw [ak06GIGapFamily_gap_eq p]
  exact ak06_F_SPP_iff_isomorphic p.1 p.2

/-! ## Section 7: Computable Executable Evaluators `cFullExec` and `F_SPP_exec` -/

/-- Duplicate-free list of all strictly upper-triangular vertex pairs `(i, j)` with `i < j`. -/
def upperPairsList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (i < j))).map fun j => (i, j)

/-- Membership specification for `upperPairsList n`. -/
theorem mem_upperPairsList {n : ℕ} (p : Fin n × Fin n) :
    p ∈ upperPairsList n ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  simp [upperPairsList, List.mem_finRange]

/-- `upperPairsList n` has no duplicate pairs. -/
theorem upperPairsList_nodup (n : ℕ) : (upperPairsList n).Nodup := by
  unfold upperPairsList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro i _
    apply List.Nodup.map
    · intro j₁ j₂ h; exact (Prod.mk.inj h).2
    · exact (List.nodup_finRange n).filter _
  · refine List.Pairwise.imp_of_mem ?_ (List.nodup_finRange n)
    intro i₁ i₂ _ _ hne p h₁ h₂
    simp only [List.mem_map] at h₁ h₂
    rcases h₁ with ⟨_, _, rfl⟩
    rcases h₂ with ⟨_, _, hEq⟩
    exact hne (Prod.mk.inj hEq).1.symm

/-- Executable list-product evaluator for `cFull G T`. -/
def cFullExec {n : ℕ} (G : Graph n) (T : SGSTable n) : ℤ :=
  (((upperPairsList n).filter (fun p => (T.entry p.1 p.2).isNone)).map
    (fun p => 1 - (missingFiberMinCount G T p.1 p.2 : ℤ))).prod

/-- Exact equality `cFullExec G T = cFull G T` for all graphs `G` and tables `T`. -/
theorem cFullExec_eq_cFull {n : ℕ} (G : Graph n) (T : SGSTable n) :
    cFullExec G T = cFull G T := by
  unfold cFullExec cFull
  have hnodup : ((upperPairsList n).filter (fun p => (T.entry p.1 p.2).isNone)).Nodup :=
    (upperPairsList_nodup n).filter _
  have hfinset :
      ((upperPairsList n).filter (fun p => (T.entry p.1 p.2).isNone)).toFinset =
        missingPairs T := by
    ext p
    simp [missingPairs, mem_upperPairsList, Option.isNone_iff_eq_none]
  rw [← hfinset, List.prod_toFinset _ hnodup]

/-- Single-cell table update `setEntry T i j val` replacing only `(i, j)`. -/
def setEntry {n : ℕ} (T : SGSTable n) (i j : Fin n) (val : Option (Equiv.Perm (Fin n))) :
    SGSTable n where
  entry a b := if a = i ∧ b = j then val else T.entry a b

/-- Computable list of candidate entries at `(i, j)` for an automorphism-supported SGS table:
`none` plus every `some r` with `r ∈ Aut(G)`, `fixesLt r i`, and `r i = j`. -/
def autFiberCandidates {n : ℕ} (G : Graph n) (i j : Fin n) :
    List (Option (Equiv.Perm (Fin n))) :=
  none :: ((allPermsList n).filter (inAutFiber G i j)).map some

/-- Membership characterization of `autFiberCandidates G i j`. -/
theorem mem_autFiberCandidates {n : ℕ} (G : Graph n) (i j : Fin n)
    (opt : Option (Equiv.Perm (Fin n))) :
    opt ∈ autFiberCandidates G i j ↔
      match opt with
      | none => True
      | some r => isAut G r = true ∧ fixesLt r i.val = true ∧ r i = j := by
  cases opt with
  | none => simp [autFiberCandidates]
  | some r =>
    simp [autFiberCandidates, mem_allPermsList, inAutFiber_eq_true_iff, mem_stabSubgroup,
      mem_autSubgroup, and_assoc]

/-- `autFiberCandidates G i j` has no duplicates. -/
theorem autFiberCandidates_nodup {n : ℕ} (G : Graph n) (i j : Fin n) :
    (autFiberCandidates G i j).Nodup := by
  unfold autFiberCandidates
  rw [List.nodup_cons]
  refine ⟨by simp, ?_⟩
  apply List.Nodup.map (fun _ _ h => Option.some.inj h)
  exact (allPermsList_nodup n).filter _

/-- Recursively enumerates all `SGSTable n` agreeing with `emptySGSTable n` outside `ps` and
taking values in `autFiberCandidates G p.1 p.2` on each `p ∈ ps`. -/
def buildAutTables {n : ℕ} (G : Graph n) : List (Fin n × Fin n) → List (SGSTable n)
  | [] => [emptySGSTable n]
  | p :: ps =>
    (autFiberCandidates G p.1 p.2).flatMap fun opt =>
      (buildAutTables G ps).map fun T => setEntry T p.1 p.2 opt

/-- Membership characterization of `buildAutTables G ps` for duplicate-free `ps` of strict
upper-triangular pairs. -/
theorem mem_buildAutTables {n : ℕ} (G : Graph n) (ps : List (Fin n × Fin n))
    (hnodup : ps.Nodup) (hupper : ∀ p ∈ ps, p.1 < p.2) (T : SGSTable n) :
    T ∈ buildAutTables G ps ↔
      (∀ p ∉ ps, T.entry p.1 p.2 = (emptySGSTable n).entry p.1 p.2) ∧
      (∀ p ∈ ps, T.entry p.1 p.2 ∈ autFiberCandidates G p.1 p.2) := by
  induction ps generalizing T with
  | nil =>
    simp only [buildAutTables, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      forall_const, false_implies]
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, fun _ => trivial⟩
    · rintro ⟨h, _⟩
      apply SGSTable.ext
      intro i j
      exact h (i, j)
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not, hps_nodup⟩ := hnodup
    have hps_upper : ∀ q ∈ ps, q.1 < q.2 := fun q hq => hupper q (List.mem_cons_of_mem p hq)
    simp only [buildAutTables, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨opt, hopt, T', hT', rfl⟩
      obtain ⟨hout, hin⟩ := (ih hps_nodup hps_upper T').mp hT'
      constructor
      · intro q hq
        have hne : q ≠ p := fun heq => hq (heq ▸ List.mem_cons_self)
        have hnot_ps : q ∉ ps := fun hmem => hq (List.mem_cons_of_mem p hmem)
        have hcond : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
        simp only [setEntry, hcond, ↓reduceIte]
        exact hout q hnot_ps
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq_ps
        · simp [setEntry, hopt]
        · have hne : q ≠ p := fun heq => hp_not (heq ▸ hq_ps)
          have hcond : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hne (Prod.ext h1 h2)
          simp only [setEntry, hcond, ↓reduceIte]
          exact hin q hq_ps
    · rintro ⟨hout, hin⟩
      let T' : SGSTable n := setEntry T p.1 p.2 none
      refine ⟨T.entry p.1 p.2, hin p List.mem_cons_self, T', ?_, ?_⟩
      · rw [ih hps_nodup hps_upper T']
        constructor
        · intro q hq
          by_cases hqp : q = p
          · subst hqp
            have hne : q.1 ≠ q.2 := ne_of_lt (hupper q List.mem_cons_self)
            simp [T', setEntry, emptySGSTable, hne]
          · have hcond : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hqp (Prod.ext h1 h2)
            simp only [T', setEntry, hcond, ↓reduceIte]
            exact hout q (by simp [hqp, hq])
        · intro q hq
          have hqp : q ≠ p := fun heq => hp_not (heq ▸ hq)
          have hcond : ¬ (q.1 = p.1 ∧ q.2 = p.2) := fun ⟨h1, h2⟩ => hqp (Prod.ext h1 h2)
          simp only [T', setEntry, hcond, ↓reduceIte]
          exact hin q (List.mem_cons_of_mem p hq)
      · apply SGSTable.ext
        intro i j
        by_cases h : i = p.1 ∧ j = p.2
        · rcases h with ⟨rfl, rfl⟩
          simp [setEntry]
        · simp [T', setEntry, h]

/-- `buildAutTables G ps` contains no duplicate tables whenever `ps` is duplicate-free and
strictly upper-triangular. -/
theorem buildAutTables_nodup {n : ℕ} (G : Graph n) (ps : List (Fin n × Fin n))
    (hnodup : ps.Nodup) (hupper : ∀ p ∈ ps, p.1 < p.2) :
    (buildAutTables G ps).Nodup := by
  induction ps with
  | nil => simp [buildAutTables]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not, hps_nodup⟩ := hnodup
    have hps_upper : ∀ q ∈ ps, q.1 < q.2 := fun q hq => hupper q (List.mem_cons_of_mem p hq)
    simp only [buildAutTables]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro opt _
      rw [List.nodup_map_iff_inj_on (ih hps_nodup hps_upper)]
      intro T₁ hT₁ T₂ hT₂ hEq
      have h₁ := ((mem_buildAutTables G ps hps_nodup hps_upper T₁).mp hT₁).1 p hp_not
      have h₂ := ((mem_buildAutTables G ps hps_nodup hps_upper T₂).mp hT₂).1 p hp_not
      apply SGSTable.ext
      intro i j
      by_cases hij : i = p.1 ∧ j = p.2
      · rcases hij with ⟨rfl, rfl⟩
        exact h₁.trans h₂.symm
      · have hval := congrArg (fun S : SGSTable n => S.entry i j) hEq
        simpa [setEntry, hij] using hval
    · refine List.Pairwise.imp_of_mem ?_ (autFiberCandidates_nodup G p.1 p.2)
      intro o₁ o₂ _ _ hne T h₁ h₂
      simp only [List.mem_map] at h₁ h₂
      rcases h₁ with ⟨T₁, _, rfl⟩
      rcases h₂ with ⟨T₂, _, hEq⟩
      have hval := congrArg (fun S : SGSTable n => S.entry p.1 p.2) hEq
      simp [setEntry] at hval
      exact hne hval.symm

/-- Computable duplicate-free list of all canonical SGS tables for `G`. -/
def canonicalSGSTablesList {n : ℕ} (G : Graph n) : List (SGSTable n) :=
  (buildAutTables G (upperPairsList n)).filter (fun T => isCanonicalSGSTable T G)

/-- Membership in `canonicalSGSTablesList G` is exact equality `isCanonicalSGSTable T G = true`. -/
theorem mem_canonicalSGSTablesList {n : ℕ} (G : Graph n) (T : SGSTable n) :
    T ∈ canonicalSGSTablesList G ↔ isCanonicalSGSTable T G = true := by
  simp only [canonicalSGSTablesList, List.mem_filter, and_iff_right_iff_imp]
  intro hcan
  have hclosed := ((isCanonicalSGSTable_eq_true_iff T G).mp hcan).1
  have hspec := (isClosedSGS_eq_true_iff T G).mp hclosed
  have hwf := hspec.1
  have haut := hspec.2.1
  rw [mem_buildAutTables G (upperPairsList n) (upperPairsList_nodup n)
    (fun p hp => (mem_upperPairsList p).mp hp)]
  constructor
  · intro p hp
    have hnotlt : ¬ p.1 < p.2 := fun hlt => hp ((mem_upperPairsList p).mpr hlt)
    rcases eq_or_lt_of_le (Nat.le_of_not_lt hnotlt) with heq | hgt
    · have hpeq : p.2 = p.1 := Fin.ext heq
      rw [hpeq, entry_diag_of_wf hwf p.1]
      simp [emptySGSTable]
    · have hji : p.2 < p.1 := hgt
      rw [entry_lt_eq_none_of_wf hwf hji]
      have hne : p.1 ≠ p.2 := ne_of_gt hji
      simp [emptySGSTable, hne]
  · intro p _
    rw [mem_autFiberCandidates]
    cases hr : T.entry p.1 p.2 with
    | none => trivial
    | some r =>
      have hwf_r := entry_some_spec_of_wf hwf hr
      exact ⟨haut p.1 p.2 r hr, hwf_r.1, hwf_r.2⟩

/-- Computable executable evaluator `F_SPP_exec G₀ G₁` summing `cFullExec * isoMinCount` over
the compact automorphism-supported canonical SGS table list `canonicalSGSTablesList G₀`. -/
def F_SPP_exec {n : ℕ} (G₀ G₁ : Graph n) : ℤ :=
  ((canonicalSGSTablesList G₀).map
    (fun T => cFullExec G₀ T * (isoMinCount G₀ G₁ T : ℤ))).sum

/-- Exact equality `F_SPP_exec G₀ G₁ = F_SPP G₀ G₁` for every `n`-vertex graph pair `(G₀, G₁)`. -/
theorem F_SPP_exec_eq_F_SPP {n : ℕ} (G₀ G₁ : Graph n) :
    F_SPP_exec G₀ G₁ = F_SPP G₀ G₁ := by
  unfold F_SPP_exec F_SPP
  have hnodup : (canonicalSGSTablesList G₀).Nodup :=
    (buildAutTables_nodup G₀ (upperPairsList n) (upperPairsList_nodup n)
      (fun p hp => (mem_upperPairsList p).mp hp)).filter _
  have hfinset : (canonicalSGSTablesList G₀).toFinset =
      (Finset.univ : Finset (SGSTable n)).filter (fun T => isCanonicalSGSTable T G₀ = true) := by
    ext T
    simp [mem_canonicalSGSTablesList]
  rw [← List.sum_toFinset (fun T => cFullExec G₀ T * (isoMinCount G₀ G₁ T : ℤ)) hnodup, hfinset]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [cFullExec_eq_cFull]

end PNP.AK06UniqueSGSTableAndSPPCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# Arvind–Kurur (2006) Schreier–Sims Tables and Greedy `O(n²)` Left-Coset Minimization

This module formalizes the permutation-group algorithmic engine underlying V. Arvind and
Piyush P. Kurur, *Graph Isomorphism is in SPP*, *Information and Computation* 204(5):835–852
(2006), `doi:10.1016/j.ic.2006.02.002` (conference version: *FOCS 2002*, pp. 743–750,
`doi:10.1109/sfcs.2002.1181999`):

1. **Concrete Graphs, Automorphisms, Isomorphisms, and Pointwise Stabilizers:**
   - Finite undirected simple graphs `Graph n` on `Fin n`, decidable isomorphism and
     automorphism predicates (`isIso`, `isAut`), automorphism subgroup `autSubgroup G`,
     isomorphism left coset `isoSet G₀ G₁` (`isoSet_eq_leftCoset`), and pointwise stabilizer
     chain `stabSubgroup H m` (`stab_fiber_eq_leftCoset`).
2. **Strong Generating Transversal Tables (`SGSTable n`) and Sims Sifting (`siftFrom`):**
   - Upper-triangular partial transversal tables `SGSTable n` (`isWellFormedSGS`), deterministic
     polynomial-time Sims sifting `siftFrom T m π`, exact equivalence with transversal products
     `inGenSetFrom T m π` (`siftFrom_eq_some_one_iff_inGenSetFrom`), unique factorization
     (`inGenSetFrom_unique_factorization`), and exact transversal-product cardinality
     (`inGenSetFrom_card_prod`).
3. **Furst–Hopcroft–Luks Subgroup Closure (`isClosedSGS`):**
   - Deterministic polynomial-time closure checker `isClosedSGS T G` verifying that every table
     entry belongs to `Aut(G)` and that pairwise products and inverses of entries at levels `≥ m`
     sift to `1` from level `m`.
   - Proves `isClosedSGS_subgroup_spec`: whenever `isClosedSGS T G = true`, the transversal
     product sets `inGenSetFrom T m` form genuine subgroups `genSubgroup T G h m ≤
     stabSubgroup (autSubgroup G) m` with exact orbits and bijective coset transversals, and
     matching `Aut(G)` at level `0` forces exact equality at every stabilizer level `m`.
4. **Greedy `O(n²)` Canonical Left-Coset Minimization (`canonCosetRep`, `isCosetMin`):**
   - Strict lexicographic order `permLt` on `Equiv.Perm (Fin n)` and deterministic greedy
     coordinate-by-coordinate coset minimizer `canonCosetRep T m π` (choosing `bestEntry T k π`
     at each level `k = m .. n - 1`).
   - Proves locality (`canonCosetRep_congr_ge`), coset membership (`canonCosetRep_mem_coset`),
     lexicographic optimality (`canonCosetRep_is_lex_min`), left-coset invariance
     (`canonCosetRep_invariant`), and **exact uniqueness** (`unique_isCosetMin_in_left_coset`,
     `card_isCosetMin_of_leftCoset_eq_one`): every left coset `π • H_m` contains literally one
     permutation `σ` satisfying `isCosetMin T m σ = true`.
-/

namespace PNP.AK06SchreierSimsCosetMinCore

/-! ## Section 1: Concrete `n`-Vertex Graphs, Automorphisms, Isomorphisms, and Stabilizers -/

/-- A concrete simple undirected graph on vertex set `Fin n`, represented by a symmetric
(`symm`), irreflexive (`loopless`) Boolean adjacency matrix `adj`. -/
structure Graph (n : ℕ) where
  -- Adjacency indicator `adj u v = true` iff `{u, v}` is an edge.
  adj : Fin n → Fin n → Bool
  -- Undirectedness: adjacency is symmetric.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Simplicity: no self-loops.
  loopless : ∀ u : Fin n, adj u u = false
  deriving DecidableEq

/-- Executable list-based equality test on `Equiv.Perm (Fin n)` (structurally recursive for
fast kernel `decide` reduction without `Fintype` quotient overhead). -/
def permEqBool {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all (fun k => decide (σ k = τ k))

/-- Exact specification of `permEqBool`: `permEqBool σ τ = true ↔ σ = τ`. -/
theorem permEqBool_eq_true_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permEqBool σ τ = true ↔ σ = τ := by
  simp only [permEqBool, List.all_eq_true, List.mem_finRange, decide_eq_true_eq, true_implies]
  constructor
  · intro h; ext k; exact congrArg Fin.val (h k)
  · rintro rfl k; rfl

/-- Executable Boolean predicate testing whether permutation `π` is a graph isomorphism from
`G₀` to `G₁`, meaning `G₀.adj u v = G₁.adj (π u) (π v)` for all vertices `u, v`. -/
def isIso {n : ℕ} (G₀ G₁ : Graph n) (π : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all (fun u =>
    (List.finRange n).all (fun v => G₀.adj u v == G₁.adj (π u) (π v)))

/-- Executable Boolean predicate testing whether permutation `π` is an automorphism of `G`. -/
def isAut {n : ℕ} (G : Graph n) (π : Equiv.Perm (Fin n)) : Bool :=
  isIso G G π

/-- Propositional graph isomorphism relation `Isomorphic G₀ G₁`: there exists a permutation
`π : Equiv.Perm (Fin n)` with `isIso G₀ G₁ π = true`. -/
def Isomorphic {n : ℕ} (G₀ G₁ : Graph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), isIso G₀ G₁ π = true

instance instDecidableIsomorphic {n : ℕ} (G₀ G₁ : Graph n) : Decidable (Isomorphic G₀ G₁) := by
  unfold Isomorphic
  infer_instance

/-- Set of all graph isomorphisms from `G₀` to `G₁`. -/
def isoSet {n : ℕ} (G₀ G₁ : Graph n) : Set (Equiv.Perm (Fin n)) :=
  {π | isIso G₀ G₁ π = true}

/-- Specification of `isIso G₀ G₁ π = true` as pointwise adjacency preservation. -/
theorem isIso_eq_true_iff {n : ℕ} (G₀ G₁ : Graph n) (π : Equiv.Perm (Fin n)) :
    isIso G₀ G₁ π = true ↔ ∀ u v : Fin n, G₀.adj u v = G₁.adj (π u) (π v) := by
  simp [isIso, List.mem_finRange]

/-- Specification of `isAut G π = true` as pointwise adjacency preservation. -/
theorem isAut_eq_true_iff {n : ℕ} (G : Graph n) (π : Equiv.Perm (Fin n)) :
    isAut G π = true ↔ ∀ u v : Fin n, G.adj u v = G.adj (π u) (π v) := by
  simp [isAut, isIso, List.mem_finRange]

/-- The identity permutation is always an automorphism of `G`. -/
theorem isAut_one {n : ℕ} (G : Graph n) : isAut G 1 = true := by
  rw [isAut_eq_true_iff]
  intro u v
  rfl

/-- Composition of an isomorphism `G₀ → G₁` with an automorphism of `G₀` on the right is an
isomorphism `G₀ → G₁`. -/
theorem isIso_mul_isAut {n : ℕ} {G₀ G₁ : Graph n} {σ h : Equiv.Perm (Fin n)}
    (hσ : isIso G₀ G₁ σ = true) (hh : isAut G₀ h = true) :
    isIso G₀ G₁ (σ * h) = true := by
  rw [isIso_eq_true_iff] at hσ ⊢
  rw [isAut_eq_true_iff] at hh
  intro u v
  rw [hh u v, hσ (h u) (h v)]
  rfl

/-- Composition of two automorphisms of `G` is an automorphism of `G`. -/
theorem isAut_mul {n : ℕ} {G : Graph n} {a b : Equiv.Perm (Fin n)}
    (ha : isAut G a = true) (hb : isAut G b = true) :
    isAut G (a * b) = true :=
  isIso_mul_isAut ha hb

/-- The inverse of an isomorphism `G₀ → G₁` is an isomorphism `G₁ → G₀`. -/
theorem isIso_inv {n : ℕ} {G₀ G₁ : Graph n} {π : Equiv.Perm (Fin n)}
    (hπ : isIso G₀ G₁ π = true) :
    isIso G₁ G₀ π⁻¹ = true := by
  rw [isIso_eq_true_iff] at hπ ⊢
  intro u v
  have h := hπ (π⁻¹ u) (π⁻¹ v)
  simpa using h.symm

/-- The inverse of an automorphism of `G` is an automorphism of `G`. -/
theorem isAut_inv {n : ℕ} {G : Graph n} {a : Equiv.Perm (Fin n)}
    (ha : isAut G a = true) :
    isAut G a⁻¹ = true :=
  isIso_inv ha

/-- If `σ₀` and `σ₁` are both isomorphisms `G₀ → G₁`, then `σ₀⁻¹ * σ₁` is an automorphism
of `G₀`. -/
theorem isAut_inv_mul_of_isIso {n : ℕ} {G₀ G₁ : Graph n} {σ₀ σ₁ : Equiv.Perm (Fin n)}
    (h₀ : isIso G₀ G₁ σ₀ = true) (h₁ : isIso G₀ G₁ σ₁ = true) :
    isAut G₀ (σ₀⁻¹ * σ₁) = true := by
  rw [isIso_eq_true_iff] at h₀ h₁
  rw [isAut_eq_true_iff]
  intro u v
  have hinv : ∀ x, σ₀ (σ₀⁻¹ x) = x := fun x => by
    change (σ₀ * σ₀⁻¹) x = x
    simp
  have h := h₀ (σ₀⁻¹ (σ₁ u)) (σ₀⁻¹ (σ₁ v))
  rw [hinv, hinv] at h
  rw [h₁ u v, ← h]
  rfl

/-- The automorphism subgroup `Aut(G) ≤ S_n` of a graph `G : Graph n`. -/
def autSubgroup {n : ℕ} (G : Graph n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | isAut G π = true}
  one_mem' := isAut_one G
  mul_mem' ha hb := isAut_mul ha hb
  inv_mem' ha := isAut_inv ha

/-- Membership in `autSubgroup G` is exact equality `isAut G π = true`. -/
@[simp] theorem mem_autSubgroup {n : ℕ} (G : Graph n) (π : Equiv.Perm (Fin n)) :
    π ∈ autSubgroup G ↔ isAut G π = true :=
  Iff.rfl

/-- Whenever `σ₀ ∈ isoSet G₀ G₁`, the full isomorphism set `isoSet G₀ G₁` is the single left
coset `{σ₀ * h | h ∈ autSubgroup G₀}`. -/
theorem isoSet_eq_leftCoset {n : ℕ} {G₀ G₁ : Graph n} {σ₀ : Equiv.Perm (Fin n)}
    (hσ₀ : σ₀ ∈ isoSet G₀ G₁) :
    isoSet G₀ G₁ = {σ | ∃ h ∈ autSubgroup G₀, σ = σ₀ * h} := by
  ext σ
  constructor
  · intro hσ
    refine ⟨σ₀⁻¹ * σ, isAut_inv_mul_of_isIso hσ₀ hσ, ?_⟩
    simp
  · rintro ⟨h, hh, rfl⟩
    exact isIso_mul_isAut hσ₀ hh

/-- Executable Boolean predicate testing whether permutation `π` fixes every vertex strictly
below `m` (i.e., `∀ k : Fin n, k.val < m → π k = k`). -/
def fixesLt {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) : Bool :=
  (List.finRange n).all (fun k => if k.val < m then decide (π k = k) else true)

/-- Specification of `fixesLt π m = true`. -/
theorem fixesLt_eq_true_iff {n : ℕ} (π : Equiv.Perm (Fin n)) (m : ℕ) :
    fixesLt π m = true ↔ ∀ k : Fin n, k.val < m → π k = k := by
  simp only [fixesLt, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h k hk
    have := h k
    simpa [hk] using this
  · intro h k
    split_ifs with hk
    · simp [h k hk]
    · rfl

/-- The identity permutation fixes all vertices below any level `m`. -/
theorem fixesLt_one {n : ℕ} (m : ℕ) : fixesLt (1 : Equiv.Perm (Fin n)) m = true := by
  rw [fixesLt_eq_true_iff]
  intro k _
  rfl

/-- Every permutation vacuously fixes all vertices below `0`. -/
theorem fixesLt_zero {n : ℕ} (π : Equiv.Perm (Fin n)) : fixesLt π 0 = true := by
  rw [fixesLt_eq_true_iff]
  intro k hk
  omega

/-- Fixing all vertices below `m` is downward-monotone in `m`. -/
theorem fixesLt_of_le {n : ℕ} {π : Equiv.Perm (Fin n)} {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) (h : fixesLt π m₂ = true) : fixesLt π m₁ = true := by
  rw [fixesLt_eq_true_iff] at h ⊢
  intro k hk
  exact h k (lt_of_lt_of_le hk hle)

/-- Fixing all vertices below `n` forces `π = 1`. -/
theorem eq_one_of_fixesLt_ge {n : ℕ} {π : Equiv.Perm (Fin n)} {m : ℕ}
    (hm : n ≤ m) (h : fixesLt π m = true) : π = 1 := by
  rw [fixesLt_eq_true_iff] at h
  ext k
  exact congrArg Fin.val (h k (lt_of_lt_of_le k.isLt hm))

/-- Product of two permutations fixing `< m` also fixes `< m`. -/
theorem fixesLt_mul {n : ℕ} {a b : Equiv.Perm (Fin n)} {m : ℕ}
    (ha : fixesLt a m = true) (hb : fixesLt b m = true) : fixesLt (a * b) m = true := by
  rw [fixesLt_eq_true_iff] at ha hb ⊢
  intro k hk
  simp [Equiv.Perm.mul_apply, hb k hk, ha k hk]

/-- Inverse of a permutation fixing `< m` also fixes `< m`. -/
theorem fixesLt_inv {n : ℕ} {a : Equiv.Perm (Fin n)} {m : ℕ}
    (ha : fixesLt a m = true) : fixesLt a⁻¹ m = true := by
  rw [fixesLt_eq_true_iff] at ha ⊢
  intro k hk
  have h := congrArg (fun x => a⁻¹ x) (ha k hk)
  have hinv : a⁻¹ (a k) = k := by
    change (a⁻¹ * a) k = k
    simp
  rw [hinv] at h
  exact h.symm

/-- A permutation fixing `< i` satisfies `i ≤ (π i).val` because `π` is a bijection preserving
`0 .. i - 1`. -/
theorem le_apply_of_fixesLt {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n}
    (h : fixesLt π i.val = true) : i ≤ π i := by
  rw [fixesLt_eq_true_iff] at h
  by_contra hlt
  have hlt' : (π i).val < i.val := Nat.lt_of_not_le hlt
  have hfix : π (π i) = π i := h (π i) hlt'
  have heq : π i = i := π.injective hfix
  rw [heq] at hlt'
  exact Nat.lt_irrefl _ hlt'

/-- Extending `fixesLt π i` with `π i = i` gives `fixesLt π (i + 1)`. -/
theorem fixesLt_succ_of_fix {n : ℕ} {π : Equiv.Perm (Fin n)} {i : Fin n}
    (h : fixesLt π i.val = true) (hi : π i = i) : fixesLt π (i.val + 1) = true := by
  rw [fixesLt_eq_true_iff] at h ⊢
  intro k hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
  · exact h k hlt
  · have hk' : k = i := Fin.ext heq
    subst hk'
    exact hi

/-- Pointwise stabilizer subgroup `H^{[m]} = {π ∈ H | ∀ k < m, π k = k}` for any subgroup
`H ≤ S_n` and level `m : ℕ`. -/
def stabSubgroup {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (m : ℕ) :
    Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | π ∈ H ∧ fixesLt π m = true}
  one_mem' := ⟨H.one_mem, fixesLt_one m⟩
  mul_mem' ha hb := ⟨H.mul_mem ha.1 hb.1, fixesLt_mul ha.2 hb.2⟩
  inv_mem' ha := ⟨H.inv_mem ha.1, fixesLt_inv ha.2⟩

/-- Membership characterization of `stabSubgroup H m`. -/
@[simp] theorem mem_stabSubgroup {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) (m : ℕ)
    (π : Equiv.Perm (Fin n)) :
    π ∈ stabSubgroup H m ↔ π ∈ H ∧ fixesLt π m = true :=
  Iff.rfl

/-- At level `0`, the pointwise stabilizer equals `H`. -/
theorem stabSubgroup_zero {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) :
    stabSubgroup H 0 = H := by
  ext π
  simp [fixesLt_zero]

/-- At any level `m ≥ n`, the pointwise stabilizer is trivial (`⊥`). -/
theorem stabSubgroup_eq_bot {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) {m : ℕ} (hm : n ≤ m) :
    stabSubgroup H m = ⊥ := by
  ext π
  simp only [mem_stabSubgroup, Subgroup.mem_bot]
  constructor
  · intro ⟨_, hfix⟩
    exact eq_one_of_fixesLt_ge hm hfix
  · rintro rfl
    exact ⟨H.one_mem, fixesLt_one m⟩

/-- The pointwise stabilizer chain is antitone: `m₁ ≤ m₂ → H^{[m₂]} ≤ H^{[m₁]}`. -/
theorem stabSubgroup_antitone {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) {m₁ m₂ : ℕ}
    (hle : m₁ ≤ m₂) :
    stabSubgroup H m₂ ≤ stabSubgroup H m₁ := by
  intro π hπ
  exact ⟨hπ.1, fixesLt_of_le hle hπ.2⟩

/-- For any `π₀ ∈ H^{[i]}`, the fiber `{π ∈ H^{[i]} | π i = π₀ i}` is the single left coset
`{π₀ * h | h ∈ H^{[i + 1]}}`. -/
theorem stab_fiber_eq_leftCoset {n : ℕ} (H : Subgroup (Equiv.Perm (Fin n))) {i : Fin n}
    {π₀ : Equiv.Perm (Fin n)} (hπ₀ : π₀ ∈ stabSubgroup H i.val) :
    {π | π ∈ stabSubgroup H i.val ∧ π i = π₀ i} =
      {π | ∃ h ∈ stabSubgroup H (i.val + 1), π = π₀ * h} := by
  ext π
  constructor
  · rintro ⟨hπ, hval⟩
    refine ⟨π₀⁻¹ * π, ⟨H.mul_mem (H.inv_mem hπ₀.1) hπ.1, ?_⟩, by simp⟩
    apply fixesLt_succ_of_fix (fixesLt_mul (fixesLt_inv hπ₀.2) hπ.2)
    simp [Equiv.Perm.mul_apply, hval]
  · rintro ⟨h, hh, rfl⟩
    have hhi : h i = i := (fixesLt_eq_true_iff h (i.val + 1)).mp hh.2 i (Nat.lt_succ_self i.val)
    refine ⟨⟨H.mul_mem hπ₀.1 hh.1, fixesLt_mul hπ₀.2 (fixesLt_of_le (Nat.le_succ _) hh.2)⟩, ?_⟩
    simp [Equiv.Perm.mul_apply, hhi]

/-! ## Section 2: Strong Generating Transversal Tables (`SGSTable n`) and Sims Sifting -/

/-- A Strong Generating Transversal Table for subgroups of `S_n`: for each stabilizer level
`i : Fin n` and orbit target `j : Fin n`, `entry i j` optionally stores a transversal
representative mapping `i ↦ j` while fixing `0 .. i - 1`. -/
structure SGSTable (n : ℕ) where
  -- Partial transversal matrix indexed by stabilizer level `i` and orbit target `j`.
  entry : Fin n → Fin n → Option (Equiv.Perm (Fin n))
  deriving DecidableEq

/-- Equivalence between `SGSTable n` and its underlying entry matrix, providing a computable
`Fintype` instance. -/
def sgsTableEquiv (n : ℕ) :
    SGSTable n ≃ (Fin n → Fin n → Option (Equiv.Perm (Fin n))) where
  toFun := SGSTable.entry
  invFun := SGSTable.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance instFintypeSGSTable (n : ℕ) : Fintype (SGSTable n) :=
  Fintype.ofEquiv (Fin n → Fin n → Option (Equiv.Perm (Fin n))) (sgsTableEquiv n).symm

/-- Extensionality lemma for `SGSTable n`. -/
@[ext] theorem SGSTable.ext {n : ℕ} {T₁ T₂ : SGSTable n}
    (h : ∀ i j : Fin n, T₁.entry i j = T₂.entry i j) : T₁ = T₂ := by
  cases T₁; cases T₂
  congr
  funext i j
  exact h i j

/-- The trivial (identity-only) transversal table with `entry i i = some 1` and `none` off the
diagonal. -/
def emptySGSTable (n : ℕ) : SGSTable n where
  entry i j := if i = j then some 1 else none

/-- Executable Boolean predicate verifying structural well-formedness of an `SGSTable n`:
diagonal entries are `some 1`, strictly lower-triangular entries are `none`, and every present
entry `some r` at `(i, j)` fixes `0 .. i - 1` and satisfies `r i = j`. -/
def isWellFormedSGS {n : ℕ} (T : SGSTable n) : Bool :=
  (List.finRange n).all (fun i =>
    match T.entry i i with
    | none => false
    | some r => permEqBool r 1) &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      if j < i then
        (T.entry i j).isNone
      else
        match T.entry i j with
        | none => true
        | some r => fixesLt r i.val && decide (r i = j)))

/-- Specification of `isWellFormedSGS T = true`. -/
theorem isWellFormedSGS_eq_true_iff {n : ℕ} (T : SGSTable n) :
    isWellFormedSGS T = true ↔
      (∀ i : Fin n, T.entry i i = some 1) ∧
      (∀ i j : Fin n, j < i → T.entry i j = none) ∧
      (∀ i j : Fin n, ∀ r : Equiv.Perm (Fin n),
        T.entry i j = some r → fixesLt r i.val = true ∧ r i = j) := by
  simp only [isWellFormedSGS, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨hdiag, hbody⟩
    have h1 : ∀ i : Fin n, T.entry i i = some 1 := by
      intro i
      have hi := hdiag i
      cases hr : T.entry i i with
      | none => simp [hr] at hi
      | some r =>
        simp only [hr, permEqBool_eq_true_iff] at hi
        rw [hi]
    have h2 : ∀ i j : Fin n, j < i → T.entry i j = none := by
      intro i j hji
      have hij := hbody i j
      simp only [hji, ↓reduceIte, Option.isNone_iff_eq_none] at hij
      exact hij
    have h3 : ∀ i j : Fin n, ∀ r : Equiv.Perm (Fin n),
        T.entry i j = some r → fixesLt r i.val = true ∧ r i = j := by
      intro i j r hr
      by_cases hji : j < i
      · rw [h2 i j hji] at hr; cases hr
      · have hij := hbody i j
        simp only [hji, ↓reduceIte, hr, Bool.and_eq_true, decide_eq_true_eq] at hij
        exact hij
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_⟩
    · intro i
      rw [h1 i, permEqBool_eq_true_iff]
    · intro i j
      split_ifs with hji
      · rw [h2 i j hji]; rfl
      · cases hr : T.entry i j with
        | none => rfl
        | some r =>
          have := h3 i j r hr
          simp [this.1, this.2]

/-- The empty (diagonal-only) table `emptySGSTable n` is always well-formed. -/
theorem isWellFormedSGS_empty (n : ℕ) : isWellFormedSGS (emptySGSTable n) = true := by
  rw [isWellFormedSGS_eq_true_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro i; simp [emptySGSTable]
  · intro i j hji
    have hne : i ≠ j := ne_of_gt hji
    simp [emptySGSTable, hne]
  · intro i j r hr
    simp only [emptySGSTable] at hr
    split_ifs at hr with hij
    · simp only [Option.some.injEq] at hr
      subst hr; subst hij
      exact ⟨fixesLt_one _, rfl⟩

/-- Diagonal entry lemma for a well-formed `SGSTable`. -/
theorem entry_diag_of_wf {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) (i : Fin n) :
    T.entry i i = some 1 :=
  ((isWellFormedSGS_eq_true_iff T).mp hwf).1 i

/-- Lower-triangular vanishing lemma for a well-formed `SGSTable`. -/
theorem entry_lt_eq_none_of_wf {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {i j : Fin n} (hji : j < i) :
    T.entry i j = none :=
  ((isWellFormedSGS_eq_true_iff T).mp hwf).2.1 i j hji

/-- Present-entry specification for a well-formed `SGSTable`: `r` fixes `< i` and maps `i ↦ j`. -/
theorem entry_some_spec_of_wf {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {i j : Fin n} {r : Equiv.Perm (Fin n)} (hr : T.entry i j = some r) :
    fixesLt r i.val = true ∧ r i = j :=
  ((isWellFormedSGS_eq_true_iff T).mp hwf).2.2 i j r hr

/-- Any present entry `(i, j)` of a well-formed `SGSTable` satisfies `i ≤ j`. -/
theorem le_of_entry_some_of_wf {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {i j : Fin n} {r : Equiv.Perm (Fin n)} (hr : T.entry i j = some r) :
    i ≤ j := by
  by_contra hlt
  have hji : j < i := lt_of_not_ge hlt
  rw [entry_lt_eq_none_of_wf hwf hji] at hr
  cases hr

/-- Structurally recursive step helper for Sims sifting over `steps` remaining levels starting at `m`. -/
def siftAux {n : ℕ} (T : SGSTable n) :
    ℕ → ℕ → Equiv.Perm (Fin n) → Option (Equiv.Perm (Fin n))
  | 0, _, π => some π
  | steps + 1, m, π =>
    if h : m < n then
      match T.entry ⟨m, h⟩ (π ⟨m, h⟩) with
      | none => none
      | some r => siftAux T steps (m + 1) (r⁻¹ * π)
    else
      some π

/-- Deterministic polynomial-time **Sims sifting** from level `m`: at each step `k = m .. n - 1`,
looks up `T.entry k (π k)` and left-multiplies `π` by `r⁻¹`, returning `none` if any lookup
misses and `some π_final` once `k ≥ n`. -/
def siftFrom {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    Option (Equiv.Perm (Fin n)) :=
  siftAux T (n - m) m π

/-- Unfolding lemma for `siftFrom` when `m < n`. -/
theorem siftFrom_lt {n : ℕ} (T : SGSTable n) {m : ℕ} (h : m < n) (π : Equiv.Perm (Fin n)) :
    siftFrom T m π =
      match T.entry ⟨m, h⟩ (π ⟨m, h⟩) with
      | none => none
      | some r => siftFrom T (m + 1) (r⁻¹ * π) := by
  unfold siftFrom
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  rw [hsub, siftAux]
  simp [h]

/-- Unfolding lemma for `siftFrom` when `n ≤ m`. -/
theorem siftFrom_ge {n : ℕ} (T : SGSTable n) {m : ℕ} (h : n ≤ m) (π : Equiv.Perm (Fin n)) :
    siftFrom T m π = some π := by
  unfold siftFrom
  have hsub : n - m = 0 := Nat.sub_eq_zero_of_le h
  rw [hsub, siftAux]

/-- Locality of `siftFrom`: sifting from level `m` depends only on rows `k ≥ m` of `T`. -/
theorem siftFrom_congr_ge {n : ℕ} {T₁ T₂ : SGSTable n} {m : ℕ}
    (hagree : ∀ k : Fin n, m ≤ k.val → ∀ j : Fin n, T₁.entry k j = T₂.entry k j)
    (π : Equiv.Perm (Fin n)) :
    siftFrom T₁ m π = siftFrom T₂ m π := by
  by_cases h : m < n
  · rw [siftFrom_lt T₁ h, siftFrom_lt T₂ h, hagree ⟨m, h⟩ (le_refl m) (π ⟨m, h⟩)]
    cases T₂.entry ⟨m, h⟩ (π ⟨m, h⟩) with
    | none => rfl
    | some r =>
      exact siftFrom_congr_ge
        (fun k hk j => hagree k (Nat.le_trans (Nat.le_succ m) hk) j) (r⁻¹ * π)
  · rw [siftFrom_ge T₁ (Nat.le_of_not_lt h), siftFrom_ge T₂ (Nat.le_of_not_lt h)]
termination_by n - m

/-- Sifting the identity permutation from any level `m` on a well-formed table yields `some 1`. -/
theorem siftFrom_one {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) (m : ℕ) :
    siftFrom T m 1 = some 1 := by
  by_cases h : m < n
  · rw [siftFrom_lt T h]
    have hdiag : T.entry ⟨m, h⟩ ((1 : Equiv.Perm (Fin n)) ⟨m, h⟩) = some 1 :=
      entry_diag_of_wf hwf ⟨m, h⟩
    rw [hdiag]
    simpa using siftFrom_one hwf (m + 1)
  · exact siftFrom_ge T (Nat.le_of_not_lt h) 1
termination_by n - m

/-- Transversal product membership `inGenSetFrom T m π`: `π` is a product
`r_m * r_{m+1} * … * r_{n-1}` of table entries drawn one from each row `m .. n - 1`. -/
def inGenSetFrom {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) : Prop :=
  if h : m < n then
    ∃ (j : Fin n) (r : Equiv.Perm (Fin n)),
      T.entry ⟨m, h⟩ j = some r ∧ ∃ π', inGenSetFrom T (m + 1) π' ∧ π = r * π'
  else
    π = 1
termination_by n - m

/-- Unfolding lemma for `inGenSetFrom` when `m < n`. -/
theorem inGenSetFrom_lt_iff {n : ℕ} (T : SGSTable n) {m : ℕ} (h : m < n)
    (π : Equiv.Perm (Fin n)) :
    inGenSetFrom T m π ↔
      ∃ (j : Fin n) (r : Equiv.Perm (Fin n)),
        T.entry ⟨m, h⟩ j = some r ∧ ∃ π', inGenSetFrom T (m + 1) π' ∧ π = r * π' := by
  rw [inGenSetFrom]
  simp [h]

/-- Unfolding lemma for `inGenSetFrom` when `n ≤ m`. -/
theorem inGenSetFrom_ge_iff {n : ℕ} (T : SGSTable n) {m : ℕ} (h : n ≤ m)
    (π : Equiv.Perm (Fin n)) :
    inGenSetFrom T m π ↔ π = 1 := by
  rw [inGenSetFrom]
  have hnot : ¬ m < n := Nat.not_lt.mpr h
  simp [hnot]

/-- Every element of `inGenSetFrom T m` on a well-formed table fixes all vertices `< m`. -/
theorem inGenSetFrom_fixesLt {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    (m : ℕ) {π : Equiv.Perm (Fin n)} (hπ : inGenSetFrom T m π) :
    fixesLt π m = true := by
  by_cases h : m < n
  · rw [inGenSetFrom_lt_iff T h] at hπ
    rcases hπ with ⟨j, r, hr, π', hπ', rfl⟩
    have hrf := (entry_some_spec_of_wf hwf hr).1
    have hπ'f := fixesLt_of_le (Nat.le_succ m) (inGenSetFrom_fixesLt hwf (m + 1) hπ')
    exact fixesLt_mul hrf hπ'f
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt h)] at hπ
    subst hπ
    exact fixesLt_one m
termination_by n - m

/-- Every element of `inGenSetFrom T m` on a well-formed table lies in `Aut(G)` whenever all
table entries lie in `Aut(G)`. -/
theorem inGenSetFrom_isAut {n : ℕ} {T : SGSTable n} {G : Graph n}
    (haut : ∀ i j : Fin n, ∀ r, T.entry i j = some r → isAut G r = true)
    (m : ℕ) {π : Equiv.Perm (Fin n)} (hπ : inGenSetFrom T m π) :
    isAut G π = true := by
  by_cases h : m < n
  · rw [inGenSetFrom_lt_iff T h] at hπ
    rcases hπ with ⟨j, r, hr, π', hπ', rfl⟩
    exact isAut_mul (haut ⟨m, h⟩ j r hr) (inGenSetFrom_isAut haut (m + 1) hπ')
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt h)] at hπ
    subst hπ
    exact isAut_one G
termination_by n - m

/-- The identity permutation always lies in `inGenSetFrom T m` for any well-formed `T`. -/
theorem inGenSetFrom_one {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) (m : ℕ) :
    inGenSetFrom T m 1 := by
  by_cases h : m < n
  · rw [inGenSetFrom_lt_iff T h]
    exact ⟨⟨m, h⟩, 1, entry_diag_of_wf hwf ⟨m, h⟩, 1, inGenSetFrom_one hwf (m + 1), by simp⟩
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt h)]
termination_by n - m

/-- `inGenSetFrom T` is nested downward: `inGenSetFrom T (m + 1) π → inGenSetFrom T m π`. -/
theorem inGenSetFrom_of_succ {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {m : ℕ} {π : Equiv.Perm (Fin n)} (hπ : inGenSetFrom T (m + 1) π) :
    inGenSetFrom T m π := by
  by_cases h : m < n
  · rw [inGenSetFrom_lt_iff T h]
    exact ⟨⟨m, h⟩, 1, entry_diag_of_wf hwf ⟨m, h⟩, π, hπ, by simp⟩
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt h)]
    rw [inGenSetFrom_ge_iff T (Nat.le_trans (Nat.le_of_not_lt h) (Nat.le_succ m))] at hπ
    exact hπ

/-- Monotonicity of `inGenSetFrom T`: for `m₁ ≤ m₂`, `inGenSetFrom T m₂ ⊆ inGenSetFrom T m₁`. -/
theorem inGenSetFrom_of_le {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {π : Equiv.Perm (Fin n)} (hπ : inGenSetFrom T m₂ π) :
    inGenSetFrom T m₁ π := by
  induction hle with
  | refl => exact hπ
  | step _ ih => exact ih (inGenSetFrom_of_succ hwf hπ)

/-- Every table entry `T.entry i j = some r` at level `i ≥ m` belongs to `inGenSetFrom T m`. -/
theorem inGenSetFrom_entry {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {m : ℕ} {i j : Fin n} {r : Equiv.Perm (Fin n)} (hmi : m ≤ i.val)
    (hr : T.entry i j = some r) :
    inGenSetFrom T m r := by
  apply inGenSetFrom_of_le hwf hmi
  rw [inGenSetFrom_lt_iff T i.isLt]
  exact ⟨j, r, hr, 1, inGenSetFrom_one hwf (i.val + 1), by simp⟩

/-- **Exact Sifting Equivalence (`siftFrom_eq_some_one_iff_inGenSetFrom`):**
For any well-formed `SGSTable`, `siftFrom T m π = some 1` holds if and only if `π` belongs to
the transversal product set `inGenSetFrom T m`. -/
theorem siftFrom_eq_some_one_iff_inGenSetFrom {n : ℕ} {T : SGSTable n}
    (hwf : isWellFormedSGS T = true) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    siftFrom T m π = some 1 ↔ inGenSetFrom T m π := by
  by_cases h : m < n
  · constructor
    · intro hs
      rw [siftFrom_lt T h] at hs
      cases htr : T.entry ⟨m, h⟩ (π ⟨m, h⟩) with
      | none => simp [htr] at hs
      | some r =>
        simp only [htr] at hs
        have hih := (siftFrom_eq_some_one_iff_inGenSetFrom hwf (m + 1) (r⁻¹ * π)).mp hs
        rw [inGenSetFrom_lt_iff T h]
        exact ⟨π ⟨m, h⟩, r, htr, r⁻¹ * π, hih, by simp⟩
    · intro hgen
      rw [inGenSetFrom_lt_iff T h] at hgen
      rcases hgen with ⟨j, r, hr, π', hπ', rfl⟩
      have hfix' : fixesLt π' (m + 1) = true := inGenSetFrom_fixesLt hwf (m + 1) hπ'
      have hπ'm : π' ⟨m, h⟩ = ⟨m, h⟩ :=
        (fixesLt_eq_true_iff π' (m + 1)).mp hfix' ⟨m, h⟩ (Nat.lt_succ_self m)
      have hrm : r ⟨m, h⟩ = j := (entry_some_spec_of_wf hwf hr).2
      have heval : (r * π') ⟨m, h⟩ = j := by
        simp [Equiv.Perm.mul_apply, hπ'm, hrm]
      rw [siftFrom_lt T h, heval, hr]
      simpa using (siftFrom_eq_some_one_iff_inGenSetFrom hwf (m + 1) π').mpr hπ'
  · rw [siftFrom_ge T (Nat.le_of_not_lt h), inGenSetFrom_ge_iff T (Nat.le_of_not_lt h)]
    simp
termination_by n - m

/-- Skipping prefix levels on a permutation that already fixes `< m`: sifting from `k ≤ m`
gives the exact same result as sifting from `m`. -/
theorem siftFrom_skip_prefix {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {k m : ℕ} (hkm : k ≤ m) {π : Equiv.Perm (Fin n)} (hfix : fixesLt π m = true) :
    siftFrom T k π = siftFrom T m π := by
  by_cases hlt : k < m
  · by_cases hkn : k < n
    · rw [siftFrom_lt T hkn]
      have hπk : π ⟨k, hkn⟩ = ⟨k, hkn⟩ :=
        (fixesLt_eq_true_iff π m).mp hfix ⟨k, hkn⟩ hlt
      rw [hπk, entry_diag_of_wf hwf ⟨k, hkn⟩]
      simpa using siftFrom_skip_prefix hwf (Nat.succ_le_of_lt hlt) hfix
    · rw [siftFrom_ge T (Nat.le_of_not_lt hkn),
          siftFrom_ge T (Nat.le_trans (Nat.le_of_not_lt hkn) hkm)]
  · have heq : k = m := Nat.le_antisymm hkm (Nat.le_of_not_lt hlt)
    subst heq
    rfl
termination_by m - k

/-- Unique transversal factorization at level `m < n`: if `r₁ * π₁ = r₂ * π₂` with
`T.entry m j₁ = some r₁`, `T.entry m j₂ = some r₂`, and `π₁, π₂ ∈ inGenSetFrom T (m + 1)`,
then `j₁ = j₂`, `r₁ = r₂`, and `π₁ = π₂`. -/
theorem inGenSetFrom_unique_factorization {n : ℕ} {T : SGSTable n}
    (hwf : isWellFormedSGS T = true) {m : ℕ} (h : m < n)
    {j₁ j₂ : Fin n} {r₁ r₂ π₁ π₂ : Equiv.Perm (Fin n)}
    (hr₁ : T.entry ⟨m, h⟩ j₁ = some r₁) (hr₂ : T.entry ⟨m, h⟩ j₂ = some r₂)
    (hπ₁ : inGenSetFrom T (m + 1) π₁) (hπ₂ : inGenSetFrom T (m + 1) π₂)
    (heq : r₁ * π₁ = r₂ * π₂) :
    j₁ = j₂ ∧ r₁ = r₂ ∧ π₁ = π₂ := by
  have h1m : π₁ ⟨m, h⟩ = ⟨m, h⟩ :=
    (fixesLt_eq_true_iff π₁ (m + 1)).mp (inGenSetFrom_fixesLt hwf (m + 1) hπ₁) ⟨m, h⟩
      (Nat.lt_succ_self m)
  have h2m : π₂ ⟨m, h⟩ = ⟨m, h⟩ :=
    (fixesLt_eq_true_iff π₂ (m + 1)).mp (inGenSetFrom_fixesLt hwf (m + 1) hπ₂) ⟨m, h⟩
      (Nat.lt_succ_self m)
  have hj : j₁ = j₂ := by
    have hval := congrArg (fun σ : Equiv.Perm (Fin n) => σ ⟨m, h⟩) heq
    simp only [Equiv.Perm.mul_apply, h1m, h2m, (entry_some_spec_of_wf hwf hr₁).2,
      (entry_some_spec_of_wf hwf hr₂).2] at hval
    exact hval
  subst hj
  have hr : r₁ = r₂ := by
    rw [hr₁] at hr₂
    exact Option.some.inj hr₂
  subst hr
  exact ⟨rfl, rfl, mul_left_cancel heq⟩

/-- Finite set of permutations generated from level `m` (decidably filtered via `siftFrom`). -/
def genFinsetFrom {n : ℕ} (T : SGSTable n) (m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun π => siftFrom T m π = some 1)

/-- Membership in `genFinsetFrom T m` equals `inGenSetFrom T m` for well-formed tables. -/
theorem mem_genFinsetFrom_iff {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    (m : ℕ) (π : Equiv.Perm (Fin n)) :
    π ∈ genFinsetFrom T m ↔ inGenSetFrom T m π := by
  simp [genFinsetFrom, siftFrom_eq_some_one_iff_inGenSetFrom hwf]

/-- Finite set of populated orbit indices in row `i` of `T`. -/
def rowOrbitFinset {n : ℕ} (T : SGSTable n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (T.entry i j).isSome)

/-- One-level cardinality recursion: `|genFinsetFrom T m| = |rowOrbitFinset T m| *
|genFinsetFrom T (m + 1)|` for every `m < n`. -/
theorem genFinsetFrom_card_step {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    {m : ℕ} (h : m < n) :
    (genFinsetFrom T m).card =
      (rowOrbitFinset T ⟨m, h⟩).card * (genFinsetFrom T (m + 1)).card := by
  let f : (Fin n × Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) :=
    fun p =>
      match T.entry ⟨m, h⟩ p.1 with
      | none => 1
      | some r => r * p.2
  have himg : (rowOrbitFinset T ⟨m, h⟩ ×ˢ genFinsetFrom T (m + 1)).image f = genFinsetFrom T m := by
    ext π
    simp only [Finset.mem_image, Finset.mem_product, mem_genFinsetFrom_iff hwf,
      rowOrbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, π'⟩, ⟨hj, hπ'⟩, rfl⟩
      cases hr : T.entry ⟨m, h⟩ j with
      | none => simp [hr] at hj
      | some r =>
        rw [inGenSetFrom_lt_iff T h]
        exact ⟨j, r, hr, π', hπ', by simp [f, hr]⟩
    · intro hπ
      rw [inGenSetFrom_lt_iff T h] at hπ
      rcases hπ with ⟨j, r, hr, π', hπ', rfl⟩
      refine ⟨⟨j, π'⟩, ⟨by simp [hr], hπ'⟩, ?_⟩
      simp [f, hr]
  have hinj : Set.InjOn f ↑(rowOrbitFinset T ⟨m, h⟩ ×ˢ genFinsetFrom T (m + 1)) := by
    rintro ⟨j₁, π₁⟩ hp₁ ⟨j₂, π₂⟩ hp₂ hEq
    simp only [Finset.mem_coe, Finset.mem_product, rowOrbitFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, mem_genFinsetFrom_iff hwf] at hp₁ hp₂
    cases hr₁ : T.entry ⟨m, h⟩ j₁ with
    | none => simp [hr₁] at hp₁
    | some r₁ =>
      cases hr₂ : T.entry ⟨m, h⟩ j₂ with
      | none => simp [hr₂] at hp₂
      | some r₂ =>
        simp only [f, hr₁, hr₂] at hEq
        obtain ⟨hj, _, hπ⟩ :=
          inGenSetFrom_unique_factorization hwf h hr₁ hr₂ hp₁.2 hp₂.2 hEq
        exact Prod.ext hj hπ
  rw [← himg, Finset.card_image_of_injOn hinj, Finset.card_product]

/-- Exact transversal-product order formula: `|genFinsetFrom T 0| = ∏ i : Fin n, |rowOrbitFinset T i|`. -/
theorem genFinsetFrom_card_prod {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) :
    ∀ k ≤ n, (genFinsetFrom T k).card =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (rowOrbitFinset T i).card := by
  intro k hk
  by_cases hlt : k < n
  · rw [genFinsetFrom_card_step hwf hlt,
        genFinsetFrom_card_prod hwf (k + 1) (Nat.succ_le_of_lt hlt)]
    have hsplit :
        Finset.univ.filter (fun i : Fin n => k ≤ i.val) =
          insert ⟨k, hlt⟩ (Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hik
        rcases eq_or_lt_of_le hik with heq | hgt
        · left; exact Fin.ext heq.symm
        · right; exact hgt
      · rintro (rfl | hgt)
        · exact le_refl k
        · exact Nat.le_of_succ_le hgt
    have hnotmem : ⟨k, hlt⟩ ∉ Finset.univ.filter (fun i : Fin n => k + 1 ≤ i.val) := by
      simp
    rw [hsplit, Finset.prod_insert hnotmem]
  · have hkeq : k = n := Nat.le_antisymm hk (Nat.le_of_not_lt hlt)
    rw [hkeq]
    have hgen : genFinsetFrom T n = {1} := by
      ext π
      simp [mem_genFinsetFrom_iff hwf, inGenSetFrom_ge_iff T (le_refl n)]
    have hempty : Finset.univ.filter (fun i : Fin n => n ≤ i.val) = ∅ := by
      ext i
      simp [Nat.not_le.mpr i.isLt]
    rw [hgen, hempty]
    simp
termination_by k => n - k

/-! ## Section 3: Furst–Hopcroft–Luks Subgroup Closure (`isClosedSGS`) -/

/-- Executable deterministic polynomial-time **Furst–Hopcroft–Luks / Sims subgroup closure
checker** `isClosedSGS T G`:
1. `T` is structurally well-formed (`isWellFormedSGS T = true`),
2. every present entry `r` of `T` belongs to `Aut(G)`, and
3. for every level `m : Fin n` and all entries `a, b` at levels `i₁, i₂ ≥ m`, both `a * b`
   and `a⁻¹` sift to `1` from level `m`. -/
def isClosedSGS {n : ℕ} (T : SGSTable n) (G : Graph n) : Bool :=
  isWellFormedSGS T &&
  (List.finRange n).all (fun i =>
    (List.finRange n).all (fun j =>
      match T.entry i j with
      | none => true
      | some r => isAut G r)) &&
  (List.finRange n).all (fun m =>
    (List.finRange n).all (fun i₁ =>
      (List.finRange n).all (fun j₁ =>
        if m ≤ i₁ then
          match T.entry i₁ j₁ with
          | none => true
          | some a =>
            (match siftFrom T m.val a⁻¹ with
             | none => false
             | some r => permEqBool r 1) &&
            (List.finRange n).all (fun i₂ =>
              (List.finRange n).all (fun j₂ =>
                if m ≤ i₂ then
                  match T.entry i₂ j₂ with
                  | none => true
                  | some b =>
                    match siftFrom T m.val (a * b) with
                    | none => false
                    | some r => permEqBool r 1
                else true))
        else true)))

/-- Specification of `isClosedSGS T G = true`. -/
theorem isClosedSGS_eq_true_iff {n : ℕ} (T : SGSTable n) (G : Graph n) :
    isClosedSGS T G = true ↔
      isWellFormedSGS T = true ∧
      (∀ i j : Fin n, ∀ r, T.entry i j = some r → isAut G r = true) ∧
      (∀ m : Fin n, ∀ i₁ j₁ i₂ j₂ : Fin n, m ≤ i₁ → m ≤ i₂ →
        ∀ a b, T.entry i₁ j₁ = some a → T.entry i₂ j₂ = some b →
          siftFrom T m.val (a * b) = some 1) ∧
      (∀ m : Fin n, ∀ i₁ j₁ : Fin n, m ≤ i₁ →
        ∀ a, T.entry i₁ j₁ = some a →
          siftFrom T m.val a⁻¹ = some 1) := by
  simp only [isClosedSGS, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · rintro ⟨⟨hwf, haut⟩, hcl⟩
    refine ⟨hwf, ?_, ?_, ?_⟩
    · intro i j r hr
      have := haut i j
      rwa [hr] at this
    · intro m i₁ j₁ i₂ j₂ hle₁ hle₂ a b ha hb
      have h1 := hcl m i₁ j₁
      simp only [hle₁, ↓reduceIte, ha, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
        true_implies] at h1
      have h2 := h1.2 i₂ j₂
      simp only [hle₂, ↓reduceIte, hb] at h2
      cases hs : siftFrom T m.val (a * b) with
      | none => simp [hs] at h2
      | some r =>
        simp only [hs, permEqBool_eq_true_iff] at h2
        rw [h2]
    · intro m i₁ j₁ hle₁ a ha
      have h1 := hcl m i₁ j₁
      simp only [hle₁, ↓reduceIte, ha, Bool.and_eq_true] at h1
      cases hs : siftFrom T m.val a⁻¹ with
      | none => simp [hs] at h1
      | some r =>
        have h1' := h1.1
        simp only [hs, permEqBool_eq_true_iff] at h1'
        rw [h1']
  · rintro ⟨hwf, haut, hmul, hinv⟩
    refine ⟨⟨hwf, ?_⟩, ?_⟩
    · intro i j
      cases hr : T.entry i j with
      | none => rfl
      | some r => exact haut i j r hr
    · intro m i₁ j₁
      split_ifs with hle₁
      · cases ha : T.entry i₁ j₁ with
        | none => rfl
        | some a =>
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies]
          refine ⟨?_, ?_⟩
          · rw [hinv m i₁ j₁ hle₁ a ha, permEqBool_eq_true_iff]
          · intro i₂ j₂
            split_ifs with hle₂
            · cases hb : T.entry i₂ j₂ with
              | none => rfl
              | some b =>
                dsimp only
                rw [hmul m i₁ j₁ i₂ j₂ hle₁ hle₂ a b ha hb, permEqBool_eq_true_iff]
            · rfl
      · rfl

/-- The trivial table `emptySGSTable n` is closed for every graph `G`. -/
theorem isClosedSGS_empty {n : ℕ} (G : Graph n) :
    isClosedSGS (emptySGSTable n) G = true := by
  rw [isClosedSGS_eq_true_iff]
  have hwf := isWellFormedSGS_empty n
  refine ⟨hwf, ?_, ?_, ?_⟩
  · intro i j r hr
    simp only [emptySGSTable] at hr
    split_ifs at hr
    simp only [Option.some.injEq] at hr
    subst hr
    exact isAut_one G
  · intro m i₁ j₁ i₂ j₂ _ _ a b ha hb
    simp only [emptySGSTable] at ha hb
    split_ifs at ha
    split_ifs at hb
    simp only [Option.some.injEq] at ha hb
    subst ha; subst hb
    simpa using siftFrom_one hwf m.val
  · intro m i₁ j₁ _ a ha
    simp only [emptySGSTable] at ha
    split_ifs at ha
    simp only [Option.some.injEq] at ha
    subst ha
    simpa using siftFrom_one hwf m.val

/-- Helper: under `isClosedSGS T G = true`, pushing any `h ∈ inGenSetFrom T k` (for `k ≥ m + 1`)
past a level-`m` transversal entry `r` lands back in `inGenSetFrom T m`, given multiplication
closure at level `m + 1`. -/
private theorem push_tail_past_row {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true)
    {m : ℕ} (hm : m < n)
    (hmul_next : ∀ x y, inGenSetFrom T (m + 1) x → inGenSetFrom T (m + 1) y →
      inGenSetFrom T (m + 1) (x * y))
    (k : ℕ) (hk : m + 1 ≤ k) :
    ∀ h : Equiv.Perm (Fin n), inGenSetFrom T k h →
      ∀ j r, T.entry ⟨m, hm⟩ j = some r → inGenSetFrom T m (h * r) := by
  have hspec := (isClosedSGS_eq_true_iff T G).mp hclosed
  have hwf := hspec.1
  have hpair := hspec.2.2.1
  intro h hh j r hr
  by_cases hkn : k < n
  · rw [inGenSetFrom_lt_iff T hkn] at hh
    rcases hh with ⟨jg, g, hg, h', hh', rfl⟩
    have h'r : inGenSetFrom T m (h' * r) :=
      push_tail_past_row hclosed hm hmul_next (k + 1) (Nat.le_trans hk (Nat.le_succ k))
        h' hh' j r hr
    rw [inGenSetFrom_lt_iff T hm] at h'r
    rcases h'r with ⟨j', r', hr', t, ht, h'r_eq⟩
    have hgr' : inGenSetFrom T m (g * r') := by
      have hs := hpair ⟨m, hm⟩ ⟨k, hkn⟩ jg ⟨m, hm⟩ j'
        (Nat.le_of_succ_le hk) (le_refl _) g r' hg hr'
      exact (siftFrom_eq_some_one_iff_inGenSetFrom hwf m (g * r')).mp hs
    rw [inGenSetFrom_lt_iff T hm] at hgr'
    rcases hgr' with ⟨j'', r'', hr'', u, hu, hgr'_eq⟩
    rw [inGenSetFrom_lt_iff T hm]
    refine ⟨j'', r'', hr'', u * t, hmul_next u t hu ht, ?_⟩
    calc
      (g * h') * r = g * (h' * r) := mul_assoc g h' r
      _ = g * (r' * t) := by rw [h'r_eq]
      _ = (g * r') * t := (mul_assoc g r' t).symm
      _ = (r'' * u) * t := by rw [hgr'_eq]
      _ = r'' * (u * t) := mul_assoc r'' u t
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt hkn)] at hh
    subst hh
    rw [one_mul]
    exact inGenSetFrom_entry hwf (le_refl m) hr
termination_by n - k

/-- Under `isClosedSGS T G = true`, `inGenSetFrom T m` is closed under multiplication for every
level `m : ℕ`. -/
theorem inGenSetFrom_mul_closed {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) :
    ∀ x y : Equiv.Perm (Fin n),
      inGenSetFrom T m x → inGenSetFrom T m y → inGenSetFrom T m (x * y) := by
  have hspec := (isClosedSGS_eq_true_iff T G).mp hclosed
  have hwf := hspec.1
  have hpair := hspec.2.2.1
  intro x y hx hy
  by_cases hm : m < n
  · have hmul_next := inGenSetFrom_mul_closed hclosed (m + 1)
    rw [inGenSetFrom_lt_iff T hm] at hx hy
    rcases hx with ⟨j₁, r₁, hr₁, h₁, hh₁, rfl⟩
    rcases hy with ⟨j₂, r₂, hr₂, h₂, hh₂, rfl⟩
    have hh₁r₂ : inGenSetFrom T m (h₁ * r₂) :=
      push_tail_past_row hclosed hm hmul_next (m + 1) (le_refl _) h₁ hh₁ j₂ r₂ hr₂
    rw [inGenSetFrom_lt_iff T hm] at hh₁r₂
    rcases hh₁r₂ with ⟨j₃, r₃, hr₃, h₃, hh₃, hh₁r₂_eq⟩
    have hr₁r₃ : inGenSetFrom T m (r₁ * r₃) := by
      have hs := hpair ⟨m, hm⟩ ⟨m, hm⟩ j₁ ⟨m, hm⟩ j₃ (le_refl _) (le_refl _) r₁ r₃ hr₁ hr₃
      exact (siftFrom_eq_some_one_iff_inGenSetFrom hwf m (r₁ * r₃)).mp hs
    rw [inGenSetFrom_lt_iff T hm] at hr₁r₃
    rcases hr₁r₃ with ⟨j₄, r₄, hr₄, h₄, hh₄, hr₁r₃_eq⟩
    rw [inGenSetFrom_lt_iff T hm]
    refine ⟨j₄, r₄, hr₄, h₄ * (h₃ * h₂), hmul_next h₄ (h₃ * h₂) hh₄ (hmul_next h₃ h₂ hh₃ hh₂), ?_⟩
    calc
      (r₁ * h₁) * (r₂ * h₂) = r₁ * ((h₁ * r₂) * h₂) := by simp only [mul_assoc]
      _ = r₁ * ((r₃ * h₃) * h₂) := by rw [hh₁r₂_eq]
      _ = (r₁ * r₃) * (h₃ * h₂) := by simp only [mul_assoc]
      _ = (r₄ * h₄) * (h₃ * h₂) := by rw [hr₁r₃_eq]
      _ = r₄ * (h₄ * (h₃ * h₂)) := mul_assoc r₄ h₄ (h₃ * h₂)
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt hm)] at hx hy ⊢
    subst hx; subst hy
    simp
termination_by n - m

/-- Under `isClosedSGS T G = true`, `inGenSetFrom T m` is closed under group inverses for every
level `m : ℕ` (using finite order in `Equiv.Perm (Fin n)`). -/
theorem inGenSetFrom_inv_closed {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) {x : Equiv.Perm (Fin n)}
    (hx : inGenSetFrom T m x) :
    inGenSetFrom T m x⁻¹ := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  have hpow : ∀ k : ℕ, inGenSetFrom T m (x ^ k) := by
    intro k
    induction k with
    | zero => simpa using inGenSetFrom_one hwf m
    | succ k ih =>
      rw [pow_succ]
      exact inGenSetFrom_mul_closed hclosed m (x ^ k) x ih hx
  have hfin : IsOfFinOrder x := isOfFinOrder_of_finite x
  have hpos : 0 < orderOf x := hfin.orderOf_pos
  have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    calc
      x ^ (orderOf x - 1) * x = x ^ (orderOf x - 1 + 1) := (pow_succ x _).symm
      _ = x ^ orderOf x := by rw [Nat.sub_add_cancel hpos]
      _ = 1 := pow_orderOf_eq_one x
  rw [hinv_eq]
  exact hpow (orderOf x - 1)

/-- The genuine subgroup `H_m = genSubgroup T G hclosed m ≤ S_n` generated by rows `m .. n - 1`
of a closed SGS table `T`. -/
def genSubgroup {n : ℕ} (T : SGSTable n) (G : Graph n) (hclosed : isClosedSGS T G = true)
    (m : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | inGenSetFrom T m π}
  one_mem' := inGenSetFrom_one ((isClosedSGS_eq_true_iff T G).mp hclosed).1 m
  mul_mem' ha hb := inGenSetFrom_mul_closed hclosed m _ _ ha hb
  inv_mem' ha := inGenSetFrom_inv_closed hclosed m ha

/-- Membership characterization of `genSubgroup T G hclosed m`. -/
@[simp] theorem mem_genSubgroup {n : ℕ} (T : SGSTable n) (G : Graph n)
    (hclosed : isClosedSGS T G = true) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    π ∈ genSubgroup T G hclosed m ↔ inGenSetFrom T m π :=
  Iff.rfl

/-- **Furst–Hopcroft–Luks / Sims Subgroup Closure Specification (`isClosedSGS_subgroup_spec`):**
Whenever `isClosedSGS T G = true`:
1. Every `genSubgroup T G hclosed m` is a subgroup of `stabSubgroup (autSubgroup G) m`.
2. For each `m < n`, the orbit of `m` under `H_m` is exactly `{j | (T.entry ⟨m, hm⟩ j).isSome}`.
3. For each `m < n`, every element of `H_m` factors uniquely as `r * h'` with `r` in row `m`
   and `h' ∈ H_{m + 1}` (so row `m` is a bijective transversal for `H_m / H_{m + 1}`). -/
theorem isClosedSGS_subgroup_spec {n : ℕ} (T : SGSTable n) (G : Graph n)
    (hclosed : isClosedSGS T G = true) :
    (∀ m : ℕ, genSubgroup T G hclosed m ≤ stabSubgroup (autSubgroup G) m) ∧
    (∀ (m : ℕ) (hm : m < n) (j : Fin n),
      (∃ π ∈ genSubgroup T G hclosed m, π ⟨m, hm⟩ = j) ↔ (T.entry ⟨m, hm⟩ j).isSome = true) ∧
    (∀ (m : ℕ) (hm : m < n) (π : Equiv.Perm (Fin n)),
      π ∈ genSubgroup T G hclosed m ↔
        ∃! p : {j : Fin n // (T.entry ⟨m, hm⟩ j).isSome = true} × Equiv.Perm (Fin n),
          p.2 ∈ genSubgroup T G hclosed (m + 1) ∧
          ∃ r, T.entry ⟨m, hm⟩ p.1.1 = some r ∧ π = r * p.2) := by
  have hspec := (isClosedSGS_eq_true_iff T G).mp hclosed
  have hwf := hspec.1
  have haut := hspec.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro m π hπ
    exact ⟨inGenSetFrom_isAut haut m hπ, inGenSetFrom_fixesLt hwf m hπ⟩
  · intro m hm j
    constructor
    · rintro ⟨π, hπ, hπm⟩
      rw [mem_genSubgroup, inGenSetFrom_lt_iff T hm] at hπ
      rcases hπ with ⟨j', r, hr, π', hπ', rfl⟩
      have hπ'm : π' ⟨m, hm⟩ = ⟨m, hm⟩ :=
        (fixesLt_eq_true_iff π' (m + 1)).mp (inGenSetFrom_fixesLt hwf (m + 1) hπ') ⟨m, hm⟩
          (Nat.lt_succ_self m)
      have hj' : j' = j := by
        rw [← hπm]
        simp [Equiv.Perm.mul_apply, hπ'm, (entry_some_spec_of_wf hwf hr).2]
      subst hj'
      simp [hr]
    · intro hsome
      cases hr : T.entry ⟨m, hm⟩ j with
      | none => simp [hr] at hsome
      | some r =>
        exact ⟨r, inGenSetFrom_entry hwf (le_refl m) hr, (entry_some_spec_of_wf hwf hr).2⟩
  · intro m hm π
    constructor
    · intro hπ
      rw [mem_genSubgroup, inGenSetFrom_lt_iff T hm] at hπ
      rcases hπ with ⟨j, r, hr, π', hπ', rfl⟩
      refine ⟨(⟨j, by simp [hr]⟩, π'), ⟨hπ', r, hr, rfl⟩, ?_⟩
      rintro ⟨⟨j₂, hj₂⟩, π₂⟩ ⟨hπ₂, r₂, hr₂, heq⟩
      obtain ⟨hj, _, hπeq⟩ :=
        inGenSetFrom_unique_factorization hwf hm hr₂ hr hπ₂ hπ' heq.symm
      exact Prod.ext (Subtype.ext hj) hπeq
    · rintro ⟨⟨⟨j, _⟩, π'⟩, ⟨hπ', r, hr, rfl⟩, _⟩
      rw [mem_genSubgroup, inGenSetFrom_lt_iff T hm]
      exact ⟨j, r, hr, π', hπ', rfl⟩

/-- **Stabilizer-Tower Completeness Transfer:**
If a closed SGS table `T` generates the full automorphism group `Aut(G)` at level `0`, then
it automatically generates the exact pointwise stabilizer `stabSubgroup (autSubgroup G) m` at
every level `m : ℕ`. -/
theorem genSubgroup_eq_stab_of_level_zero {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true)
    (hfull : ∀ π, inGenSetFrom T 0 π ↔ isAut G π = true) (m : ℕ) :
    ∀ π, inGenSetFrom T m π ↔ π ∈ stabSubgroup (autSubgroup G) m := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  intro π
  constructor
  · intro hπ
    exact (isClosedSGS_subgroup_spec T G hclosed).1 m hπ
  · rintro ⟨haut, hfix⟩
    have h0 : siftFrom T 0 π = some 1 :=
      (siftFrom_eq_some_one_iff_inGenSetFrom hwf 0 π).mpr ((hfull π).mpr haut)
    have hskip : siftFrom T 0 π = siftFrom T m π :=
      siftFrom_skip_prefix hwf (Nat.zero_le m) hfix
    rw [hskip] at h0
    exact (siftFrom_eq_some_one_iff_inGenSetFrom hwf m π).mp h0

/-- Converse closure criterion: any well-formed `T` whose entries lie in `Aut(G)` and whose
sets `inGenSetFrom T m` equal `stabSubgroup (autSubgroup G) m` for all `m` satisfies
`isClosedSGS T G = true`. -/
theorem isClosedSGS_of_eq_stab {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hwf : isWellFormedSGS T = true)
    (haut : ∀ i j : Fin n, ∀ r, T.entry i j = some r → isAut G r = true)
    (hstab : ∀ m : ℕ, ∀ π, inGenSetFrom T m π ↔ π ∈ stabSubgroup (autSubgroup G) m) :
    isClosedSGS T G = true := by
  rw [isClosedSGS_eq_true_iff]
  refine ⟨hwf, haut, ?_, ?_⟩
  · intro m i₁ j₁ i₂ j₂ h₁ h₂ a b ha hb
    rw [siftFrom_eq_some_one_iff_inGenSetFrom hwf m.val (a * b), hstab m.val]
    have ha' : a ∈ stabSubgroup (autSubgroup G) m.val :=
      ⟨haut i₁ j₁ a ha, fixesLt_of_le h₁ (entry_some_spec_of_wf hwf ha).1⟩
    have hb' : b ∈ stabSubgroup (autSubgroup G) m.val :=
      ⟨haut i₂ j₂ b hb, fixesLt_of_le h₂ (entry_some_spec_of_wf hwf hb).1⟩
    exact (stabSubgroup (autSubgroup G) m.val).mul_mem ha' hb'
  · intro m i₁ j₁ h₁ a ha
    rw [siftFrom_eq_some_one_iff_inGenSetFrom hwf m.val a⁻¹, hstab m.val]
    have ha' : a ∈ stabSubgroup (autSubgroup G) m.val :=
      ⟨haut i₁ j₁ a ha, fixesLt_of_le h₁ (entry_some_spec_of_wf hwf ha).1⟩
    exact (stabSubgroup (autSubgroup G) m.val).inv_mem ha'

/-! ## Section 4: Lexicographic Order and Greedy `O(n²)` Canonical Left-Coset Minimization -/

/-- Strict lexicographic order on `Equiv.Perm (Fin n)`: `permLt σ τ` holds iff there is a
first vertex `k : Fin n` where `σ` and `τ` differ, and `(σ k).val < (τ k).val`. -/
def permLt {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  ∃ k : Fin n, (∀ j : Fin n, j < k → σ j = τ j) ∧ (σ k).val < (τ k).val

/-- Non-strict lexicographic order on `Equiv.Perm (Fin n)`. -/
def permLe {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Prop :=
  σ = τ ∨ permLt σ τ

/-- `permLt` is irreflexive. -/
theorem permLt_irrefl {n : ℕ} (σ : Equiv.Perm (Fin n)) : ¬ permLt σ σ := by
  rintro ⟨k, _, hlt⟩
  exact Nat.lt_irrefl _ hlt

/-- `permLt` is asymmetric. -/
theorem permLt_asymm {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h₁ : permLt σ τ) (h₂ : permLt τ σ) : False := by
  rcases h₁ with ⟨k₁, heq₁, hlt₁⟩
  rcases h₂ with ⟨k₂, heq₂, hlt₂⟩
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := heq₂ k₁ hlt
    rw [this] at hlt₁
    exact Nat.lt_irrefl _ hlt₁
  · exact Nat.lt_asymm hlt₁ hlt₂
  · have := heq₁ k₂ hgt
    rw [this] at hlt₂
    exact Nat.lt_irrefl _ hlt₂

/-- `permLe` is reflexive. -/
theorem permLe_refl {n : ℕ} (σ : Equiv.Perm (Fin n)) : permLe σ σ :=
  Or.inl rfl

/-- `permLe` is antisymmetric. -/
theorem permLe_antisymm {n : ℕ} {σ τ : Equiv.Perm (Fin n)}
    (h₁ : permLe σ τ) (h₂ : permLe τ σ) : σ = τ := by
  rcases h₁ with rfl | hlt₁
  · rfl
  · rcases h₂ with rfl | hlt₂
    · rfl
    · exact False.elim (permLt_asymm hlt₁ hlt₂)

/-- `permLe` is transitive. -/
theorem permLe_trans {n : ℕ} {σ τ ρ : Equiv.Perm (Fin n)}
    (h₁ : permLe σ τ) (h₂ : permLe τ ρ) : permLe σ ρ := by
  rcases h₁ with rfl | ⟨k₁, heq₁, hlt₁⟩
  · exact h₂
  · rcases h₂ with rfl | ⟨k₂, heq₂, hlt₂⟩
    · exact Or.inr ⟨k₁, heq₁, hlt₁⟩
    · right
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · refine ⟨k₁, fun j hj => (heq₁ j hj).trans (heq₂ j (lt_trans hj hlt)), ?_⟩
        rw [← heq₂ k₁ hlt]
        exact hlt₁
      · exact ⟨k₁, fun j hj => (heq₁ j hj).trans (heq₂ j hj), lt_trans hlt₁ hlt₂⟩
      · refine ⟨k₂, fun j hj => (heq₁ j (lt_trans hj hgt)).trans (heq₂ j hj), ?_⟩
        rw [heq₁ k₂ hgt]
        exact hlt₂

/-- Helper scanning a list of candidate target vertices `js` to keep the row-`m` transversal
representative minimizing `(π (r m)).val = (π j).val`. -/
def bestEntryAux {n : ℕ} (T : SGSTable n) (m : Fin n) (π : Equiv.Perm (Fin n)) :
    List (Fin n) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | [], best => best
  | j :: js, best =>
    match T.entry m j with
    | none => bestEntryAux T m π js best
    | some r =>
      if (π j).val < (π (best m)).val then
        bestEntryAux T m π js r
      else
        bestEntryAux T m π js best

/-- Deterministic `O(n)` single-level greedy selector `bestEntry T m π`: chooses the unique
transversal entry `r` in row `m` of `T` minimizing `(π (r m)).val`. -/
def bestEntry {n : ℕ} (T : SGSTable n) (m : Fin n) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  bestEntryAux T m π (List.finRange n) 1

/-- Invariant of `bestEntryAux`: the returned permutation is either the accumulator `best` or
some present entry `T.entry m j = some r` with `j ∈ js`, and its value `(π (res m)).val` is
at most `(π (best m)).val` and at most `(π j).val` for every populated `j ∈ js`. -/
private theorem bestEntryAux_spec {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    (m : Fin n) (π : Equiv.Perm (Fin n)) (js : List (Fin n)) (best : Equiv.Perm (Fin n))
    (hbest : ∃ jb, T.entry m jb = some best) :
    (∃ jres, T.entry m jres = some (bestEntryAux T m π js best)) ∧
    (π (bestEntryAux T m π js best m)).val ≤ (π (best m)).val ∧
    (∀ j ∈ js, ∀ r, T.entry m j = some r →
      (π (bestEntryAux T m π js best m)).val ≤ (π j).val) := by
  induction js generalizing best with
  | nil =>
    exact ⟨hbest, le_refl _, fun _ hj => by simp at hj⟩
  | cons j rest ih =>
    simp only [bestEntryAux]
    cases hr : T.entry m j with
    | none =>
      obtain ⟨hmem, hle_best, hle_rest⟩ := ih best hbest
      refine ⟨hmem, hle_best, ?_⟩
      intro j' hj' r' hr'
      rcases List.mem_cons.mp hj' with rfl | hrest
      · rw [hr] at hr'; cases hr'
      · exact hle_rest j' hrest r' hr'
    | some r =>
      have hrm : r m = j := (entry_some_spec_of_wf hwf hr).2
      split_ifs with hlt
      · obtain ⟨hmem, hle_r, hle_rest⟩ := ih r ⟨j, hr⟩
        refine ⟨hmem, le_trans hle_r (by rw [hrm]; exact Nat.le_of_lt hlt), ?_⟩
        intro j' hj' r' hr'
        rcases List.mem_cons.mp hj' with rfl | hrest
        · simpa [hrm] using hle_r
        · exact hle_rest j' hrest r' hr'
      · obtain ⟨hmem, hle_best, hle_rest⟩ := ih best hbest
        refine ⟨hmem, hle_best, ?_⟩
        intro j' hj' r' hr'
        rcases List.mem_cons.mp hj' with rfl | hrest
        · exact le_trans hle_best (Nat.le_of_not_lt hlt)
        · exact hle_rest j' hrest r' hr'

/-- Specification of `bestEntry T m π` on a well-formed table: it is a present entry in row `m`
minimizing `(π (r m)).val` over all present entries in row `m`. -/
theorem bestEntry_spec {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    (m : Fin n) (π : Equiv.Perm (Fin n)) :
    (∃ j, T.entry m j = some (bestEntry T m π)) ∧
    (∀ j r, T.entry m j = some r → (π (bestEntry T m π m)).val ≤ (π (r m)).val) := by
  obtain ⟨hmem, _, hmin⟩ :=
    bestEntryAux_spec hwf m π (List.finRange n) 1 ⟨m, entry_diag_of_wf hwf m⟩
  refine ⟨hmem, ?_⟩
  intro j r hr
  have hrm : r m = j := (entry_some_spec_of_wf hwf hr).2
  rw [hrm]
  exact hmin j (List.mem_finRange j) r hr

/-- `bestEntry T m π` depends only on row `m` of `T`. -/
theorem bestEntry_congr_row {n : ℕ} {T₁ T₂ : SGSTable n} (m : Fin n)
    (hrow : ∀ j : Fin n, T₁.entry m j = T₂.entry m j) (π : Equiv.Perm (Fin n)) :
    bestEntry T₁ m π = bestEntry T₂ m π := by
  unfold bestEntry
  suffices ∀ js best, bestEntryAux T₁ m π js best = bestEntryAux T₂ m π js best from
    this (List.finRange n) 1
  intro js
  induction js with
  | nil => intro best; rfl
  | cons j rest ih =>
    intro best
    simp only [bestEntryAux, hrow j]
    cases T₂.entry m j with
    | none => exact ih best
    | some r =>
      split_ifs
      · exact ih r
      · exact ih best

/-- On the identity permutation `π = 1`, `bestEntry T m 1 = 1` for every well-formed `T`. -/
theorem bestEntry_one {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) (m : Fin n) :
    bestEntry T m 1 = 1 := by
  obtain ⟨⟨j, hj⟩, hmin⟩ := bestEntry_spec hwf m 1
  have hle1 : (bestEntry T m 1 m).val ≤ m.val := by
    simpa using hmin m 1 (entry_diag_of_wf hwf m)
  have hge1 : m ≤ bestEntry T m 1 m := by
    rw [(entry_some_spec_of_wf hwf hj).2]
    exact le_of_entry_some_of_wf hwf hj
  have hjm : j = m := by
    have hrm := (entry_some_spec_of_wf hwf hj).2
    rw [hrm] at hle1 hge1
    exact Fin.ext (Nat.le_antisymm hle1 hge1)
  rw [hjm, entry_diag_of_wf hwf m] at hj
  exact (Option.some.inj hj).symm

/-- Structurally recursive step helper for greedy left-coset minimization over `steps` levels. -/
def canonCosetRepAux {n : ℕ} (T : SGSTable n) :
    ℕ → ℕ → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | 0, _, π => π
  | steps + 1, m, π =>
    if h : m < n then
      canonCosetRepAux T steps (m + 1) (π * bestEntry T ⟨m, h⟩ π)
    else
      π

/-- Deterministic `O(n²)` **greedy left-coset minimizer** `canonCosetRep T m π`: iteratively
multiplies `π` on the right by `bestEntry T k π` for `k = m .. n - 1` to compute the unique
lexicographically smallest element of `π • H_m`. -/
def canonCosetRep {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) :=
  canonCosetRepAux T (n - m) m π

/-- Unfolding lemma for `canonCosetRep` when `m < n`. -/
theorem canonCosetRep_lt {n : ℕ} (T : SGSTable n) {m : ℕ} (h : m < n)
    (π : Equiv.Perm (Fin n)) :
    canonCosetRep T m π = canonCosetRep T (m + 1) (π * bestEntry T ⟨m, h⟩ π) := by
  unfold canonCosetRep
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  rw [hsub, canonCosetRepAux]
  simp [h]

/-- Unfolding lemma for `canonCosetRep` when `n ≤ m`. -/
theorem canonCosetRep_ge {n : ℕ} (T : SGSTable n) {m : ℕ} (h : n ≤ m)
    (π : Equiv.Perm (Fin n)) :
    canonCosetRep T m π = π := by
  unfold canonCosetRep
  have hsub : n - m = 0 := Nat.sub_eq_zero_of_le h
  rw [hsub, canonCosetRepAux]

/-- Executable Boolean canonical-coset-minimum test: `isCosetMin T m π = true` iff
`π = canonCosetRep T m π`. -/
def isCosetMin {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) : Bool :=
  permEqBool π (canonCosetRep T m π)

/-- Specification of `isCosetMin T m π = true`. -/
theorem isCosetMin_eq_true_iff {n : ℕ} (T : SGSTable n) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    isCosetMin T m π = true ↔ π = canonCosetRep T m π := by
  simp [isCosetMin, permEqBool_eq_true_iff]

/-- **Locality of `canonCosetRep`:** `canonCosetRep T m π` depends ONLY on rows `k ≥ m` of `T`. -/
theorem canonCosetRep_congr_ge {n : ℕ} {T₁ T₂ : SGSTable n} {m : ℕ}
    (hagree : ∀ k : Fin n, m ≤ k.val → ∀ j : Fin n, T₁.entry k j = T₂.entry k j)
    (π : Equiv.Perm (Fin n)) :
    canonCosetRep T₁ m π = canonCosetRep T₂ m π := by
  by_cases h : m < n
  · rw [canonCosetRep_lt T₁ h, canonCosetRep_lt T₂ h,
        bestEntry_congr_row ⟨m, h⟩ (hagree ⟨m, h⟩ (le_refl m)) π]
    exact canonCosetRep_congr_ge
      (fun k hk j => hagree k (Nat.le_trans (Nat.le_succ m) hk) j) _
  · rw [canonCosetRep_ge T₁ (Nat.le_of_not_lt h), canonCosetRep_ge T₂ (Nat.le_of_not_lt h)]
termination_by n - m

/-- **Locality of `isCosetMin`:** `isCosetMin T m π` depends ONLY on rows `k ≥ m` of `T`. -/
theorem isCosetMin_congr_ge {n : ℕ} {T₁ T₂ : SGSTable n} {m : ℕ}
    (hagree : ∀ k : Fin n, m ≤ k.val → ∀ j : Fin n, T₁.entry k j = T₂.entry k j)
    (π : Equiv.Perm (Fin n)) :
    isCosetMin T₁ m π = isCosetMin T₂ m π := by
  simp [isCosetMin, canonCosetRep_congr_ge hagree π]

/-- On the identity permutation `1`, `canonCosetRep T m 1 = 1` for every well-formed `T`. -/
theorem canonCosetRep_one {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) (m : ℕ) :
    canonCosetRep T m 1 = 1 := by
  by_cases h : m < n
  · rw [canonCosetRep_lt T h, bestEntry_one hwf ⟨m, h⟩, mul_one]
    exact canonCosetRep_one hwf (m + 1)
  · exact canonCosetRep_ge T (Nat.le_of_not_lt h) 1
termination_by n - m

/-- The identity permutation is always coset-minimal on any well-formed `T`. -/
theorem isCosetMin_one {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true) (m : ℕ) :
    isCosetMin T m 1 = true := by
  rw [isCosetMin_eq_true_iff, canonCosetRep_one hwf m]

/-- **Coset Membership (`canonCosetRep_mem_coset`):**
For every well-formed `T`, `canonCosetRep T m π` lies in the left coset `π • inGenSetFrom T m`. -/
theorem canonCosetRep_mem_coset {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    (m : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ h : Equiv.Perm (Fin n), inGenSetFrom T m h ∧ canonCosetRep T m π = π * h := by
  by_cases hm : m < n
  · obtain ⟨⟨j, hj⟩, _⟩ := bestEntry_spec hwf ⟨m, hm⟩ π
    obtain ⟨h', hh', heq⟩ := canonCosetRep_mem_coset hwf (m + 1) (π * bestEntry T ⟨m, hm⟩ π)
    refine ⟨bestEntry T ⟨m, hm⟩ π * h', ?_, ?_⟩
    · rw [inGenSetFrom_lt_iff T hm]
      exact ⟨j, bestEntry T ⟨m, hm⟩ π, hj, h', hh', rfl⟩
    · rw [canonCosetRep_lt T hm, heq, mul_assoc]
  · refine ⟨1, ?_, by rw [canonCosetRep_ge T (Nat.le_of_not_lt hm), mul_one]⟩
    rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt hm)]
termination_by n - m

/-- **Greedy Lexicographic Optimality (`canonCosetRep_is_lex_min`):**
For every well-formed `T`, `canonCosetRep T m π` is lexicographically `≤` every element
`π * h` with `h ∈ inGenSetFrom T m`. -/
theorem canonCosetRep_is_lex_min {n : ℕ} {T : SGSTable n} (hwf : isWellFormedSGS T = true)
    (m : ℕ) (π : Equiv.Perm (Fin n)) :
    ∀ h : Equiv.Perm (Fin n), inGenSetFrom T m h → permLe (canonCosetRep T m π) (π * h) := by
  intro h hh
  by_cases hm : m < n
  · obtain ⟨⟨j_star, hj_star⟩, hmin⟩ := bestEntry_spec hwf ⟨m, hm⟩ π
    rw [inGenSetFrom_lt_iff T hm] at hh
    rcases hh with ⟨j, r, hr, h', hh', rfl⟩
    obtain ⟨h_star, hh_star, hσ_eq⟩ :=
      canonCosetRep_mem_coset hwf (m + 1) (π * bestEntry T ⟨m, hm⟩ π)
    have hσ_eq' : canonCosetRep T m π = (π * bestEntry T ⟨m, hm⟩ π) * h_star := by
      rw [canonCosetRep_lt T hm, hσ_eq]
    have hle_at_m : (π (bestEntry T ⟨m, hm⟩ π ⟨m, hm⟩)).val ≤ (π (r ⟨m, hm⟩)).val :=
      hmin j r hr
    rcases lt_or_eq_of_le hle_at_m with hlt_m | heq_m
    · right
      refine ⟨⟨m, hm⟩, ?_, ?_⟩
      · intro k hk
        have hfix_rstar := (entry_some_spec_of_wf hwf hj_star).1
        have hfix_r := (entry_some_spec_of_wf hwf hr).1
        have hfix_hstar := fixesLt_of_le (Nat.le_succ m) (inGenSetFrom_fixesLt hwf (m + 1) hh_star)
        have hfix_h' := fixesLt_of_le (Nat.le_succ m) (inGenSetFrom_fixesLt hwf (m + 1) hh')
        have hk_lt : k.val < m := hk
        rw [hσ_eq']
        simp only [Equiv.Perm.mul_apply,
          (fixesLt_eq_true_iff _ m).mp hfix_hstar k hk_lt,
          (fixesLt_eq_true_iff _ m).mp hfix_rstar k hk_lt,
          (fixesLt_eq_true_iff _ m).mp hfix_h' k hk_lt,
          (fixesLt_eq_true_iff _ m).mp hfix_r k hk_lt]
      · have hfix_hstar :=
          (fixesLt_eq_true_iff _ (m + 1)).mp (inGenSetFrom_fixesLt hwf (m + 1) hh_star)
            ⟨m, hm⟩ (Nat.lt_succ_self m)
        have hfix_h' :=
          (fixesLt_eq_true_iff _ (m + 1)).mp (inGenSetFrom_fixesLt hwf (m + 1) hh')
            ⟨m, hm⟩ (Nat.lt_succ_self m)
        rw [hσ_eq']
        simpa only [Equiv.Perm.mul_apply, hfix_hstar, hfix_h'] using hlt_m
    · have hfin_eq : π (bestEntry T ⟨m, hm⟩ π ⟨m, hm⟩) = π (r ⟨m, hm⟩) := Fin.ext heq_m
      have hrm_eq : bestEntry T ⟨m, hm⟩ π ⟨m, hm⟩ = r ⟨m, hm⟩ := π.injective hfin_eq
      have hj_eq : j_star = j := by
        rw [(entry_some_spec_of_wf hwf hj_star).2, (entry_some_spec_of_wf hwf hr).2] at hrm_eq
        exact hrm_eq
      rw [hj_eq] at hj_star
      have hr_eq : bestEntry T ⟨m, hm⟩ π = r := by
        rw [hj_star] at hr
        exact Option.some.inj hr
      rw [canonCosetRep_lt T hm, hr_eq, ← mul_assoc]
      exact canonCosetRep_is_lex_min hwf (m + 1) (π * r) h' hh'
  · rw [inGenSetFrom_ge_iff T (Nat.le_of_not_lt hm)] at hh
    subst hh
    rw [canonCosetRep_ge T (Nat.le_of_not_lt hm), mul_one]
    exact permLe_refl π
termination_by n - m

/-- **Left-Coset Invariance (`canonCosetRep_invariant`):**
For any closed SGS table `T` and any `h ∈ H_m`, `canonCosetRep T m (π * h) = canonCosetRep T m π`. -/
theorem canonCosetRep_invariant {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) (π : Equiv.Perm (Fin n))
    {h : Equiv.Perm (Fin n)} (hh : inGenSetFrom T m h) :
    canonCosetRep T m (π * h) = canonCosetRep T m π := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  obtain ⟨h₁, hh₁, heq₁⟩ := canonCosetRep_mem_coset hwf m (π * h)
  obtain ⟨h₂, hh₂, heq₂⟩ := canonCosetRep_mem_coset hwf m π
  have hle1 : permLe (canonCosetRep T m π) (canonCosetRep T m (π * h)) := by
    rw [heq₁, mul_assoc]
    exact canonCosetRep_is_lex_min hwf m π (h * h₁)
      (inGenSetFrom_mul_closed hclosed m h h₁ hh hh₁)
  have hle2 : permLe (canonCosetRep T m (π * h)) (canonCosetRep T m π) := by
    have hrewrite : canonCosetRep T m π = (π * h) * (h⁻¹ * h₂) := by
      rw [heq₂, mul_assoc, ← mul_assoc h h⁻¹ h₂, mul_inv_cancel, one_mul]
    rw [hrewrite]
    exact canonCosetRep_is_lex_min hwf m (π * h) (h⁻¹ * h₂)
      (inGenSetFrom_mul_closed hclosed m h⁻¹ h₂ (inGenSetFrom_inv_closed hclosed m hh) hh₂)
  exact permLe_antisymm hle2 hle1

/-- Idempotence of `canonCosetRep` on any closed SGS table `T`. -/
theorem canonCosetRep_idempotent {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    canonCosetRep T m (canonCosetRep T m π) = canonCosetRep T m π := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  obtain ⟨h, hh, heq⟩ := canonCosetRep_mem_coset hwf m π
  calc
    canonCosetRep T m (canonCosetRep T m π) = canonCosetRep T m (π * h) := by rw [heq]
    _ = canonCosetRep T m π := canonCosetRep_invariant hclosed m π hh

/-- `canonCosetRep T m π` always satisfies `isCosetMin T m _ = true` on a closed SGS table `T`. -/
theorem isCosetMin_canonCosetRep {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    isCosetMin T m (canonCosetRep T m π) = true := by
  rw [isCosetMin_eq_true_iff]
  exact (canonCosetRep_idempotent hclosed m π).symm

/-- Exact characterization of `isCosetMin`: `σ` is coset-minimal iff `σ ≤_lex σ * h` for all
`h ∈ H_m`. -/
theorem isCosetMin_iff_lex_min {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    isCosetMin T m σ = true ↔ ∀ h, inGenSetFrom T m h → permLe σ (σ * h) := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  rw [isCosetMin_eq_true_iff]
  constructor
  · intro heq h hh
    have hmin := canonCosetRep_is_lex_min hwf m σ h hh
    rwa [← heq] at hmin
  · intro hmin
    obtain ⟨h, hh, heq⟩ := canonCosetRep_mem_coset hwf m σ
    have hle1 : permLe σ (canonCosetRep T m σ) := by
      rw [heq]
      exact hmin h hh
    have hle2 : permLe (canonCosetRep T m σ) σ := by
      simpa using canonCosetRep_is_lex_min hwf m σ 1 (inGenSetFrom_one hwf m)
    exact permLe_antisymm hle1 hle2

/-- **Uniqueness of Canonical Left-Coset Representative (`unique_isCosetMin_in_left_coset`):**
For any closed SGS table `T`, any level `m : ℕ`, and any permutation `π`, the left coset
`π • H_m` contains **EXACTLY ONE** permutation `σ` satisfying `isCosetMin T m σ = true`,
namely `canonCosetRep T m π`. -/
theorem unique_isCosetMin_in_left_coset {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃! σ : Equiv.Perm (Fin n),
      (∃ h, inGenSetFrom T m h ∧ σ = π * h) ∧ isCosetMin T m σ = true := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  refine ⟨canonCosetRep T m π,
    ⟨canonCosetRep_mem_coset hwf m π, isCosetMin_canonCosetRep hclosed m π⟩, ?_⟩
  rintro σ ⟨⟨h, hh, rfl⟩, hmin⟩
  rw [isCosetMin_eq_true_iff] at hmin
  rw [hmin]
  exact canonCosetRep_invariant hclosed m π hh

/-- **Finset Cardinality Corollary (`card_isCosetMin_of_leftCoset_eq_one`):**
For any Boolean predicate `P : Equiv.Perm (Fin n) → Bool` whose true set equals a single left
coset `π • H_m` of a closed SGS table `T`, the number of permutations satisfying both `P` and
`isCosetMin T m` is literally `1`. -/
theorem card_isCosetMin_of_leftCoset_eq_one {n : ℕ} {T : SGSTable n} {G : Graph n}
    (hclosed : isClosedSGS T G = true) (m : ℕ) (π : Equiv.Perm (Fin n))
    (P : Equiv.Perm (Fin n) → Bool)
    (hP : ∀ σ, P σ = true ↔ ∃ h, inGenSetFrom T m h ∧ σ = π * h) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => P σ && isCosetMin T m σ)).card = 1 := by
  have hwf := ((isClosedSGS_eq_true_iff T G).mp hclosed).1
  have hset :
      (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
        (fun σ => P σ && isCosetMin T m σ) = {canonCosetRep T m π} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      Finset.mem_singleton, hP]
    constructor
    · rintro ⟨⟨h, hh, rfl⟩, hmin⟩
      rw [isCosetMin_eq_true_iff] at hmin
      rw [hmin]
      exact canonCosetRep_invariant hclosed m π hh
    · rintro rfl
      exact ⟨canonCosetRep_mem_coset hwf m π, isCosetMin_canonCosetRep hclosed m π⟩
  rw [hset, Finset.card_singleton]

/-! ## Section 5: Computable Lexicographic Totality, Minimum Selection, and Complexity Bounds -/

/-- Structurally recursive helper for strict lexicographic comparison over `steps` coordinates. -/
def permLtAux {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ → ℕ → Bool
  | 0, _ => false
  | steps + 1, k =>
    if h : k < n then
      if σ ⟨k, h⟩ = τ ⟨k, h⟩ then
        permLtAux σ τ steps (k + 1)
      else
        decide ((σ ⟨k, h⟩).val < (τ ⟨k, h⟩).val)
    else
      false

/-- Executable Boolean strict lexicographic comparator starting at coordinate `k`. -/
def permLtFrom {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (k : ℕ) : Bool :=
  permLtAux σ τ (n - k) k

/-- Unfolding lemma for `permLtFrom` when `k < n`. -/
theorem permLtFrom_lt {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {k : ℕ} (h : k < n) :
    permLtFrom σ τ k =
      if σ ⟨k, h⟩ = τ ⟨k, h⟩ then
        permLtFrom σ τ (k + 1)
      else
        decide ((σ ⟨k, h⟩).val < (τ ⟨k, h⟩).val) := by
  unfold permLtFrom
  have hsub : n - k = (n - (k + 1)) + 1 := by omega
  rw [hsub, permLtAux]
  simp [h]

/-- Unfolding lemma for `permLtFrom` when `n ≤ k`. -/
theorem permLtFrom_ge {n : ℕ} (σ τ : Equiv.Perm (Fin n)) {k : ℕ} (h : n ≤ k) :
    permLtFrom σ τ k = false := by
  unfold permLtFrom
  have hsub : n - k = 0 := Nat.sub_eq_zero_of_le h
  rw [hsub, permLtAux]

/-- Executable Boolean strict lexicographic comparator on `Equiv.Perm (Fin n)`. -/
def permLtBool {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Bool :=
  permLtFrom σ τ 0

/-- Executable Boolean non-strict lexicographic comparator on `Equiv.Perm (Fin n)`. -/
def permLeBool {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : Bool :=
  decide (σ = τ) || permLtBool σ τ

/-- Specification of `permLtFrom`: `permLtFrom σ τ k = true` iff there exists `j ≥ k` where
`σ` and `τ` first differ (on `≥ k`) with `(σ j).val < (τ j).val`. -/
theorem permLtFrom_eq_true_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (k : ℕ) :
    permLtFrom σ τ k = true ↔
      ∃ j : Fin n, k ≤ j.val ∧ (∀ i : Fin n, k ≤ i.val → i < j → σ i = τ i) ∧
        (σ j).val < (τ j).val := by
  by_cases hk : k < n
  · rw [permLtFrom_lt σ τ hk]
    split_ifs with heq
    · rw [permLtFrom_eq_true_iff σ τ (k + 1)]
      constructor
      · rintro ⟨j, hkj, hagree, hlt⟩
        refine ⟨j, Nat.le_of_succ_le hkj, ?_, hlt⟩
        intro i hki hij
        rcases eq_or_lt_of_le hki with hkeq | hklt
        · have hi : i = ⟨k, hk⟩ := Fin.ext hkeq.symm
          subst hi
          exact heq
        · exact hagree i hklt hij
      · rintro ⟨j, hkj, hagree, hlt⟩
        rcases eq_or_lt_of_le hkj with hkeq | hklt
        · have hj : j = ⟨k, hk⟩ := Fin.ext hkeq.symm
          subst hj
          rw [heq] at hlt
          exact False.elim (Nat.lt_irrefl _ hlt)
        · exact ⟨j, hklt, fun i hki hij => hagree i (Nat.le_of_succ_le hki) hij, hlt⟩
    · simp only [decide_eq_true_eq]
      constructor
      · intro hlt
        exact ⟨⟨k, hk⟩, le_refl k, fun i hki hik => False.elim (Nat.not_lt.mpr hki hik), hlt⟩
      · rintro ⟨j, hkj, hagree, hlt⟩
        rcases eq_or_lt_of_le hkj with hkeq | hklt
        · have hj : j = ⟨k, hk⟩ := Fin.ext hkeq.symm
          subst hj
          exact hlt
        · exact False.elim (heq (hagree ⟨k, hk⟩ (le_refl k) hklt))
  · rw [permLtFrom_ge σ τ (Nat.le_of_not_lt hk)]
    simp only [Bool.false_eq_true, false_iff, not_exists]
    intro j hj
    exact False.elim (hk (lt_of_le_of_lt hj.1 j.isLt))
termination_by n - k

/-- `permLtBool σ τ = true` iff `permLt σ τ`. -/
theorem permLtBool_eq_true_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permLtBool σ τ = true ↔ permLt σ τ := by
  rw [permLtBool, permLtFrom_eq_true_iff]
  constructor
  · rintro ⟨j, _, hagree, hlt⟩
    exact ⟨j, fun i hij => hagree i (Nat.zero_le _) hij, hlt⟩
  · rintro ⟨j, hagree, hlt⟩
    exact ⟨j, Nat.zero_le _, fun i _ hij => hagree i hij, hlt⟩

/-- `permLeBool σ τ = true` iff `permLe σ τ`. -/
theorem permLeBool_eq_true_iff {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permLeBool σ τ = true ↔ permLe σ τ := by
  simp [permLeBool, permLe, permLtBool_eq_true_iff]

/-- Helper for totality: if `σ` and `τ` disagree at some coordinate `≥ k`, then either
`permLtFrom σ τ k = true` or `permLtFrom τ σ k = true`. -/
private theorem permLtFrom_or_of_ne {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (k : ℕ)
    (hne : ∃ j : Fin n, k ≤ j.val ∧ σ j ≠ τ j) :
    permLtFrom σ τ k = true ∨ permLtFrom τ σ k = true := by
  by_cases hk : k < n
  · by_cases heq : σ ⟨k, hk⟩ = τ ⟨k, hk⟩
    · have hstep1 : permLtFrom σ τ k = permLtFrom σ τ (k + 1) := by
        rw [permLtFrom_lt σ τ hk]
        simp only [heq, ↓reduceIte]
      have hstep2 : permLtFrom τ σ k = permLtFrom τ σ (k + 1) := by
        rw [permLtFrom_lt τ σ hk]
        have heq' : τ ⟨k, hk⟩ = σ ⟨k, hk⟩ := heq.symm
        simp only [heq', ↓reduceIte]
      rw [hstep1, hstep2]
      apply permLtFrom_or_of_ne σ τ (k + 1)
      rcases hne with ⟨j, hkj, hjne⟩
      rcases eq_or_lt_of_le hkj with hkeq | hklt
      · have hj : j = ⟨k, hk⟩ := Fin.ext hkeq.symm
        subst hj
        exact False.elim (hjne heq)
      · exact ⟨j, hklt, hjne⟩
    · have hne_val : (σ ⟨k, hk⟩).val ≠ (τ ⟨k, hk⟩).val := fun hv => heq (Fin.ext hv)
      rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
      · left
        rw [permLtFrom_lt σ τ hk]
        simp [heq, hlt]
      · right
        rw [permLtFrom_lt τ σ hk]
        have hne' : τ ⟨k, hk⟩ ≠ σ ⟨k, hk⟩ := Ne.symm heq
        simp [hne', hgt]
  · rcases hne with ⟨j, hkj, _⟩
    exact False.elim (hk (lt_of_le_of_lt hkj j.isLt))
termination_by n - k

/-- **Totality of Lexicographic Order (`permLe_total`):**
For any two permutations `σ, τ : Equiv.Perm (Fin n)`, either `permLe σ τ` or `permLe τ σ`. -/
theorem permLe_total {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permLe σ τ ∨ permLe τ σ := by
  by_cases h : σ = τ
  · exact Or.inl (Or.inl h)
  · have hne : ∃ j : Fin n, 0 ≤ j.val ∧ σ j ≠ τ j := by
      by_contra hall
      apply h
      ext j
      by_contra hne_j
      exact hall ⟨j, Nat.zero_le _, fun hEq => hne_j (congrArg Fin.val hEq)⟩
    rcases permLtFrom_or_of_ne σ τ 0 hne with h1 | h2
    · exact Or.inl (Or.inr ((permLtBool_eq_true_iff σ τ).mp h1))
    · exact Or.inr (Or.inr ((permLtBool_eq_true_iff τ σ).mp h2))

/-- The identity permutation is the global lexicographic minimum of `Equiv.Perm (Fin n)`. -/
theorem permLe_one_left {n : ℕ} (π : Equiv.Perm (Fin n)) : permLe 1 π := by
  rcases permLe_total 1 π with h | h
  · exact h
  · rcases h with hEq | ⟨k, hagree, hlt⟩
    · exact Or.inl hEq.symm
    · have hfix : fixesLt π k.val = true := by
        rw [fixesLt_eq_true_iff]
        intro j hj
        exact hagree j hj
      have hge : k ≤ π k := le_apply_of_fixesLt hfix
      exact False.elim (Nat.not_lt.mpr hge hlt)

/-- Computable helper finding the lexicographic minimum of a non-empty list of permutations. -/
def lexMinAux {n : ℕ} : List (Equiv.Perm (Fin n)) → Equiv.Perm (Fin n) → Equiv.Perm (Fin n)
  | [], best => best
  | x :: xs, best =>
    if permLtBool x best then
      lexMinAux xs x
    else
      lexMinAux xs best

/-- Computable lexicographic minimum of a list of permutations (`none` iff the list is empty). -/
def lexMinList {n : ℕ} : List (Equiv.Perm (Fin n)) → Option (Equiv.Perm (Fin n))
  | [] => none
  | x :: xs => some (lexMinAux xs x)

/-- Specification of `lexMinAux`: the result lies in `best :: xs` and is lexicographically
`≤` `best` and every element of `xs`. -/
private theorem lexMinAux_spec {n : ℕ} (xs : List (Equiv.Perm (Fin n)))
    (best : Equiv.Perm (Fin n)) :
    (lexMinAux xs best = best ∨ lexMinAux xs best ∈ xs) ∧
    permLe (lexMinAux xs best) best ∧
    ∀ y ∈ xs, permLe (lexMinAux xs best) y := by
  induction xs generalizing best with
  | nil =>
    exact ⟨Or.inl rfl, permLe_refl best, fun _ hy => by simp at hy⟩
  | cons x rest ih =>
    simp only [lexMinAux]
    split_ifs with hlt
    · have hlt' : permLt x best := (permLtBool_eq_true_iff x best).mp hlt
      obtain ⟨hmem, hlex, hrest⟩ := ih x
      refine ⟨?_, permLe_trans hlex (Or.inr hlt'), ?_⟩
      · rcases hmem with heq | hrin
        · exact Or.inr (List.mem_cons.mpr (Or.inl heq))
        · exact Or.inr (List.mem_cons.mpr (Or.inr hrin))
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hrin
        · exact hlex
        · exact hrest y hrin
    · have hge : permLe best x := by
        rcases permLe_total best x with hle | hle
        · exact hle
        · rcases hle with rfl | hlt'
          · exact permLe_refl _
          · exact False.elim (hlt ((permLtBool_eq_true_iff x best).mpr hlt'))
      obtain ⟨hmem, hleb, hrest⟩ := ih best
      refine ⟨?_, hleb, ?_⟩
      · rcases hmem with heq | hrin
        · exact Or.inl heq
        · exact Or.inr (List.mem_cons.mpr (Or.inr hrin))
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hrin
        · exact permLe_trans hleb hge
        · exact hrest y hrin

/-- `lexMinList xs = none` iff `xs = []`. -/
theorem lexMinList_eq_none_iff {n : ℕ} (xs : List (Equiv.Perm (Fin n))) :
    lexMinList xs = none ↔ xs = [] := by
  cases xs <;> simp [lexMinList]

/-- `lexMinList xs = some r` iff `r ∈ xs` and `r` is lexicographically `≤` every element of `xs`. -/
theorem lexMinList_eq_some_iff {n : ℕ} (xs : List (Equiv.Perm (Fin n)))
    (r : Equiv.Perm (Fin n)) :
    lexMinList xs = some r ↔ r ∈ xs ∧ ∀ y ∈ xs, permLe r y := by
  cases xs with
  | nil => simp [lexMinList]
  | cons x rest =>
    simp only [lexMinList, Option.some.injEq]
    obtain ⟨hmem, hlex, hrest⟩ := lexMinAux_spec rest x
    constructor
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rcases hmem with heq | hrin
        · exact List.mem_cons.mpr (Or.inl heq)
        · exact List.mem_cons.mpr (Or.inr hrin)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hrin
        · exact hlex
        · exact hrest y hrin
    · rintro ⟨hrin, hmin⟩
      have h1 : permLe (lexMinAux rest x) r := by
        rcases List.mem_cons.mp hrin with rfl | hrin'
        · exact hlex
        · exact hrest r hrin'
      have h2 : permLe r (lexMinAux rest x) := by
        apply hmin
        rcases hmem with heq | hrin'
        · exact List.mem_cons.mpr (Or.inl heq)
        · exact List.mem_cons.mpr (Or.inr hrin')
      exact permLe_antisymm h1 h2

/-- Operation count of `siftFrom`: at most `n - m` transversal lookups. -/
def siftLookupCount {n : ℕ} (m : ℕ) : ℕ := n - m

/-- Operation count of `canonCosetRep`: `(n - m) * n` candidate evaluations (`O(n²)`). -/
def canonCosetRepEvalCount {n : ℕ} (m : ℕ) : ℕ := (n - m) * n

/-- `canonCosetRep` evaluates at most `n²` table candidates from any starting level `m`. -/
theorem canonCosetRepEvalCount_le_sq {n : ℕ} (m : ℕ) :
    canonCosetRepEvalCount (n := n) m ≤ n * n :=
  Nat.mul_le_mul_right n (Nat.sub_le n m)

/-- Exact polynomial-time step count bound for `isClosedSGS`: checking all entries, pairs
`(m, i₁, j₁, i₂, j₂)` and inverses `(m, i₁, j₁)` with `n`-step sifting uses at most
`n² + (n⁵ + n³) * n` elementary table lookups (`O(n⁶)`). -/
theorem isClosedSGS_poly_lookup_bound (n : ℕ) :
    n ^ 2 + (n ^ 5 + n ^ 3) * siftLookupCount (n := n) 0 ≤ 3 * (n + 1) ^ 6 := by
  unfold siftLookupCount
  simp only [Nat.sub_zero]
  have h1 : n ^ 2 ≤ (n + 1) ^ 6 := by
    calc n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ n) 2
      _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  have h2 : n ^ 5 * n ≤ (n + 1) ^ 6 := by
    calc n ^ 5 * n = n ^ 6 := by rfl
      _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_left (Nat.le_succ n) 6
  have h3 : n ^ 3 * n ≤ (n + 1) ^ 6 := by
    calc n ^ 3 * n = n ^ 4 := by rfl
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (Nat.le_succ n) 4
      _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by decide)
  rw [Nat.add_mul]
  linarith

end PNP.AK06SchreierSimsCosetMinCore

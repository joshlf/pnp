/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer-Tower Coset Theory and `GapP` Algebra (Köbler–Schöning–Torán 1992)

This module builds the group-theoretic and counting-complexity foundations for Johannes Köbler,
Uwe Schöning, and Jacobo Torán, *"Graph isomorphism is low for PP"* (*Computational Complexity*
2(4):301–330, 1992, `doi:10.1007/bf01200427`):

1. **Concrete Finite Simple Graphs, Isomorphisms, and Bitstring Encodings (`Graph`, `IsIso`,
   `isoSet`, `autSet`, `encodeGraph`, `encodeGraphPair`, `gaLang`, `coGaLang`, `giLang`):**
   - Decidable simple graphs on `Fin n` with symmetric, irreflexive adjacency matrices;
   - Explicit bijection `π ↦ π₀⁻¹ * π` establishing the exact isomorphism-count dichotomy
     (`kst92_isoSet_card_dichotomy`): `|isoSet G H| = |autSet G|` if `G ≅ H`, else `0`;
   - Exact round-trip bitstring codecs of length `n²` for single graphs and `2 n²` for pairs.

2. **Pointwise Stabilizer Tower `Aut(G)^{[i]}` and Coset–Orbit Theory (`autStab`, `autTrans`,
   `orbitSet`, `upperOrbitSet`):**
   - Pointwise stabilizer subgroups `autStab G i = {π ∈ Aut(G) | ∀ k < i, π k = k}` and
     transporter cosets `autTrans G i j = {π ∈ autStab G i | π i = j}`;
   - **Coset Cardinality Dichotomy (`kst92_autTrans_card_dichotomy`):** for every `i, j : Fin n`,
     `|autTrans G i j| = |autStab G (i + 1)|` when `j ∈ orbitSet G i`, and `0` otherwise;
   - **Stabilizer Tower Product (`kst92_lagrange_stabilizer_tower`):**
     `|autStab G k| = ∏_{i ≥ k} |orbitSet G i|` and `|Aut(G)| = ∏_i |orbitSet G i|`;
   - **Lagrange Divisibility (`kst92_autStab_card_dvd_factorial`):** injective restriction of
     `autStabSubgroup G k` into `Equiv.Perm (Fin (n - k))` proves `|autStab G k| ∣ (n - k)! ∣ n!`.

3. **Concrete Signed-Branch Nondeterministic Machines and `GapP` Algebra (`PolyBound`,
   `LeafSign`, `SignedNTM`, `GapPBasis`, `InGapP`, `InSPP`, `InLWPP`, `InPP`, `InCEqP`,
   `InParityP`):**
   - Concrete polynomial-width signed-branch machines `SignedNTM` computing `#P - #P` gaps with
     exact magnitude bound `|gap M x| ≤ 2 ^ (M.wLen x.length)`;
   - Constructive machine-level closure under negation, addition, subtraction, multiplication,
     polynomial-bounded exponential sums, polynomial-length products, and `FP`-bounded nonnegative
     integer scalars (`bitsToNat` bijection);
   - Explicit polynomial-time leaf-basis closure structure `GapPBasis` (with an inhabited witness
     instance confirming consistency) defining `InGapP`, `InSPP`, `InLWPP`, `InPP`, `InCEqP`, and
     `InParityP`, together with the standard inclusions `P ⊆ SPP ⊆ LWPP ⊆ PP ∩ C=P`, `SPP ⊆ ⊕P`,
     and complement closure of `SPP` and `LWPP`.
-/

set_option autoImplicit false

namespace PNP.KST92

open scoped BigOperators

/-! ## Section 1: Concrete Finite Simple Graphs, Isomorphisms, and Encodings -/

/-- A concrete finite simple undirected graph on vertex set `Fin n`, represented by a symmetric
irreflexive Boolean adjacency matrix. -/
@[ext]
structure Graph (n : ℕ) where
  -- Boolean adjacency predicate `adj u v = true` iff `{u, v}` is an edge.
  adj : Fin n → Fin n → Bool
  -- Symmetry of the adjacency matrix.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u : Fin n, adj u u = false

/-- Constructive decidable equality on `Graph n`, enabling kernel-checked `decide` witnesses. -/
instance instDecidableEqGraph {n : ℕ} : DecidableEq (Graph n) := fun G H =>
  if h : ∀ u : Fin n, ∀ v : Fin n, G.adj u v = H.adj u v then
    isTrue (by ext u v; exact h u v)
  else
    isFalse (fun hEq => h (fun u v => by rw [hEq]))

/-- A permutation `π` of `Fin n` is a graph isomorphism from `G` to `H` iff it preserves adjacency
and non-adjacency on all vertex pairs. -/
def IsIso {n : ℕ} (G H : Graph n) (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ u v : Fin n, H.adj (π u) (π v) = G.adj u v

/-- Constructive decidability of `IsIso G H π`. -/
instance instDecidableIsIso {n : ℕ} (G H : Graph n) (π : Equiv.Perm (Fin n)) :
    Decidable (IsIso G H π) :=
  inferInstanceAs (Decidable (∀ u v : Fin n, H.adj (π u) (π v) = G.adj u v))

/-- A permutation `π` is an automorphism of `G` iff it is an isomorphism from `G` to itself. -/
abbrev IsAut {n : ℕ} (G : Graph n) (π : Equiv.Perm (Fin n)) : Prop :=
  IsIso G G π

/-- Two graphs on `Fin n` are isomorphic iff there exists an isomorphism between them. -/
def AreIso {n : ℕ} (G H : Graph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsIso G H π

/-- Constructive decidability of `AreIso G H` via finite search over `Equiv.Perm (Fin n)`. -/
instance instDecidableAreIso {n : ℕ} (G H : Graph n) : Decidable (AreIso G H) :=
  inferInstanceAs (Decidable (∃ π : Equiv.Perm (Fin n), IsIso G H π))

/-- A graph `G` is rigid (asymmetric) iff its only automorphism is the identity permutation. -/
def IsRigid {n : ℕ} (G : Graph n) : Prop :=
  ∀ π : Equiv.Perm (Fin n), IsAut G π → π = 1

/-- Constructive decidability of `IsRigid G`. -/
instance instDecidableIsRigid {n : ℕ} (G : Graph n) : Decidable (IsRigid G) :=
  inferInstanceAs (Decidable (∀ π : Equiv.Perm (Fin n), IsAut G π → π = 1))

/-- A graph `G` belongs to the Graph Automorphism problem (`GA`) iff it admits a non-identity
automorphism. -/
def HasNontrivialAut {n : ℕ} (G : Graph n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsAut G π ∧ π ≠ 1

/-- Constructive decidability of `HasNontrivialAut G`. -/
instance instDecidableHasNontrivialAut {n : ℕ} (G : Graph n) : Decidable (HasNontrivialAut G) :=
  inferInstanceAs (Decidable (∃ π : Equiv.Perm (Fin n), IsAut G π ∧ π ≠ 1))

/-- The identity permutation is an isomorphism from `G` to itself. -/
theorem isIso_refl {n : ℕ} (G : Graph n) : IsIso G G 1 := fun _ _ => rfl

/-- The inverse of a graph isomorphism `G → H` is a graph isomorphism `H → G`. -/
theorem isIso_symm {n : ℕ} {G H : Graph n} {π : Equiv.Perm (Fin n)} (h : IsIso G H π) :
    IsIso H G π⁻¹ := by
  intro u v
  have h1 := h (π⁻¹ u) (π⁻¹ v)
  change H.adj (π (π.symm u)) (π (π.symm v)) = G.adj (π⁻¹ u) (π⁻¹ v) at h1
  rw [π.apply_symm_apply, π.apply_symm_apply] at h1
  exact h1.symm

/-- The composition `σ * π` of isomorphisms `π : G → H` and `σ : H → K` is an isomorphism
`G → K`. -/
theorem isIso_trans {n : ℕ} {G H K : Graph n} {π σ : Equiv.Perm (Fin n)}
    (hπ : IsIso G H π) (hσ : IsIso H K σ) : IsIso G K (σ * π) := by
  intro u v
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  rw [hσ (π u) (π v), hπ u v]

/-- Graph isomorphism is reflexive. -/
theorem areIso_refl {n : ℕ} (G : Graph n) : AreIso G G := ⟨1, isIso_refl G⟩

/-- Graph isomorphism is symmetric. -/
theorem areIso_symm {n : ℕ} {G H : Graph n} (h : AreIso G H) : AreIso H G :=
  let ⟨π, hπ⟩ := h; ⟨π⁻¹, isIso_symm hπ⟩

/-- Graph isomorphism is transitive. -/
theorem areIso_trans {n : ℕ} {G H K : Graph n} (h1 : AreIso G H) (h2 : AreIso H K) :
    AreIso G K :=
  let ⟨π, hπ⟩ := h1; let ⟨σ, hσ⟩ := h2; ⟨σ * π, isIso_trans hπ hσ⟩

/-- `HasNontrivialAut G` is the exact negation of `IsRigid G`. -/
theorem hasNontrivialAut_iff_not_isRigid {n : ℕ} (G : Graph n) :
    HasNontrivialAut G ↔ ¬ IsRigid G := by
  constructor
  · rintro ⟨π, hAut, hne⟩ hRig
    exact hne (hRig π hAut)
  · intro hNot
    unfold IsRigid at hNot
    push Not at hNot
    exact hNot

/-- `IsRigid G` is the exact negation of `HasNontrivialAut G`. -/
theorem isRigid_iff_not_hasNontrivialAut {n : ℕ} (G : Graph n) :
    IsRigid G ↔ ¬ HasNontrivialAut G := by
  rw [hasNontrivialAut_iff_not_isRigid, not_not]

/-- The finite set `Iso(G, H)` of all permutations of `Fin n` mapping `G` isomorphically to `H`. -/
def isoSet {n : ℕ} (G H : Graph n) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsIso G H)

/-- The finite set `Aut(G) = Iso(G, G)` of all automorphisms of `G`. -/
def autSet {n : ℕ} (G : Graph n) : Finset (Equiv.Perm (Fin n)) :=
  isoSet G G

/-- Membership characterization for `isoSet G H`. -/
@[simp]
theorem mem_isoSet {n : ℕ} {G H : Graph n} {π : Equiv.Perm (Fin n)} :
    π ∈ isoSet G H ↔ IsIso G H π := by
  simp [isoSet]

/-- Membership characterization for `autSet G`. -/
@[simp]
theorem mem_autSet {n : ℕ} {G : Graph n} {π : Equiv.Perm (Fin n)} :
    π ∈ autSet G ↔ IsAut G π := by
  simp [autSet, isoSet]

/-- The identity permutation always belongs to `autSet G`. -/
theorem one_mem_autSet {n : ℕ} (G : Graph n) : (1 : Equiv.Perm (Fin n)) ∈ autSet G := by
  simp [isIso_refl]

/-- The automorphism group `Aut(G)` packaged as a Mathlib `Subgroup` of `Equiv.Perm (Fin n)`. -/
def autSubgroup {n : ℕ} (G : Graph n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | IsAut G π}
  mul_mem' hσ hπ := isIso_trans hπ hσ
  one_mem' := isIso_refl G
  inv_mem' hπ := isIso_symm hπ

/-- **Isomorphism-Count Coset Dichotomy (`kst92_isoSet_card_dichotomy`):**
If `G ≅ H` (witnessed by any `π₀`), then `π ↦ π₀⁻¹ * π` is a bijection from `Iso(G, H)` onto
`Aut(G)`, so `|Iso(G, H)| = |Aut(G)|`; if `G ≇ H`, then `|Iso(G, H)| = 0`. -/
theorem kst92_isoSet_card_dichotomy {n : ℕ} (G H : Graph n) :
    (AreIso G H → (isoSet G H).card = (autSet G).card) ∧
      (¬ AreIso G H → (isoSet G H).card = 0) := by
  constructor
  · rintro ⟨π₀, hπ₀⟩
    refine Finset.card_bij (fun π _ => π₀⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      rw [mem_autSet]
      exact isIso_trans (mem_isoSet.mp hπ) (isIso_symm hπ₀)
    · intro π₁ _ π₂ _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      refine ⟨π₀ * σ, mem_isoSet.mpr (isIso_trans (mem_autSet.mp hσ) hπ₀), ?_⟩
      simp
  · intro hNot
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    exact hNot ⟨π, mem_isoSet.mp hπ⟩

/-- `|autSet G| > 0` for every finite graph `G`. -/
theorem autSet_card_pos {n : ℕ} (G : Graph n) : 0 < (autSet G).card :=
  Finset.card_pos.mpr ⟨1, one_mem_autSet G⟩

/-- Two graphs are isomorphic iff `|isoSet G H| > 0`. -/
theorem areIso_iff_isoSet_card_pos {n : ℕ} (G H : Graph n) :
    AreIso G H ↔ 0 < (isoSet G H).card := by
  constructor
  · intro h
    rw [(kst92_isoSet_card_dichotomy G H).1 h]
    exact autSet_card_pos G
  · intro hpos
    obtain ⟨π, hπ⟩ := Finset.card_pos.mp hpos
    exact ⟨π, mem_isoSet.mp hπ⟩

/-- `G` is rigid iff `|autSet G| = 1`. -/
theorem isRigid_iff_autSet_card_eq_one {n : ℕ} (G : Graph n) :
    IsRigid G ↔ (autSet G).card = 1 := by
  constructor
  · intro hRig
    have hEq : autSet G = {1} := by
      ext π
      simp only [mem_autSet, Finset.mem_singleton]
      exact ⟨hRig π, fun h => h ▸ isIso_refl G⟩
    rw [hEq, Finset.card_singleton]
  · intro hCard π hAut
    have h1 : (1 : Equiv.Perm (Fin n)) ∈ autSet G := one_mem_autSet G
    have hπ : π ∈ autSet G := mem_autSet.mpr hAut
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hCard
    rw [hx, Finset.mem_singleton] at h1 hπ
    rw [hπ, h1]

/-- `G` has a nontrivial automorphism iff `1 < |autSet G|`. -/
theorem hasNontrivialAut_iff_one_lt_autSet_card {n : ℕ} (G : Graph n) :
    HasNontrivialAut G ↔ 1 < (autSet G).card := by
  rw [hasNontrivialAut_iff_not_isRigid, isRigid_iff_autSet_card_eq_one]
  have hpos := autSet_card_pos G
  omega

/-! ### Bitstring Encodings for Graphs, Graph Pairs, `GA`, `co-GA`, and `GI` -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- Canonical row-major `n²`-bit encoding of a graph `G : Graph n`. -/
def encodeGraph {n : ℕ} (G : Graph n) : Word :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => G.adj u v

/-- Length of `encodeGraph G` is exactly `n * n`. -/
theorem encodeGraph_length {n : ℕ} (G : Graph n) : (encodeGraph G).length = n * n := by
  unfold encodeGraph
  rw [List.length_flatMap]
  simp [List.map_const', List.sum_replicate]

/-- Reading position `u * n + v` of `encodeGraph G` recovers `G.adj u v`. -/
theorem encodeGraph_getD {n : ℕ} (G : Graph n) (u v : Fin n) :
    (encodeGraph G).getD (u.val * n + v.val) false = G.adj u v := by
  have hIdx : u.val * n + v.val < (encodeGraph G).length := by
    rw [encodeGraph_length]
    calc
      u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left v.isLt _
      _ = (u.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n u.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx, Option.getD_some]
  unfold encodeGraph
  have hrow : ∀ (xs : List (Fin n)) (k : ℕ) (hk : k < xs.length),
      ((xs.flatMap fun a => (List.finRange n).map fun b => G.adj a b)[k * n + v.val]'(by
        rw [List.length_flatMap]
        have hlen : (xs.map fun a => ((List.finRange n).map fun b => G.adj a b).length).sum =
            xs.length * n := by
          simp [List.map_const', List.sum_replicate]
        rw [hlen]
        calc
          k * n + v.val < k * n + n := Nat.add_lt_add_left v.isLt _
          _ = (k + 1) * n := by ring
          _ ≤ xs.length * n := Nat.mul_le_mul_right n hk)) = G.adj (xs[k]'hk) v := by
    intro xs
    induction xs with
    | nil => intro k hk; cases hk
    | cons a as ih =>
        intro k hk
        cases k with
        | zero =>
            simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
            rw [List.getElem_append_left (by simp [v.isLt])]
            simp
        | succ k' =>
            simp only [List.flatMap_cons, List.getElem_cons_succ]
            have hleft : ((List.finRange n).map fun b => G.adj a b).length = n := by simp
            have hge : ((List.finRange n).map fun b => G.adj a b).length ≤ (k' + 1) * n + v.val := by
              rw [hleft]; nlinarith
            rw [List.getElem_append_right hge]
            have hsub : (k' + 1) * n + v.val - ((List.finRange n).map fun b => G.adj a b).length =
                k' * n + v.val := by
              rw [hleft]
              have hmul : (k' + 1) * n = k' * n + n := by ring
              omega
            simp only [hsub]
            exact ih k' (Nat.lt_of_succ_lt_succ hk)
  have hres := hrow (List.finRange n) u.val (by simp [u.isLt])
  have hElem : (List.finRange n)[u.val]'(by simp [u.isLt]) = u := by
    simp
  rw [hElem] at hres
  exact hres

/-- Constructive decoder recovering `⟨n, G⟩` from any valid `n²`-bit symmetric irreflexive
adjacency word `x`, or returning `none` on malformed words. -/
def decodeGraph (x : Word) : Option (Σ n : ℕ, Graph n) :=
  let n := Nat.sqrt x.length
  if x.length = n * n then
    let adj : Fin n → Fin n → Bool := fun u v => x.getD (u.val * n + v.val) false
    if hSymm : ∀ u v : Fin n, adj u v = adj v u then
      if hLoop : ∀ u : Fin n, adj u u = false then
        some ⟨n, ⟨adj, hSymm, hLoop⟩⟩
      else none
    else none
  else none

/-- Exact round-trip property: `decodeGraph (encodeGraph G) = some ⟨n, G⟩`. -/
theorem decodeGraph_encodeGraph {n : ℕ} (G : Graph n) :
    decodeGraph (encodeGraph G) = some ⟨n, G⟩ := by
  unfold decodeGraph
  dsimp only
  have hLen : (encodeGraph G).length = n * n := encodeGraph_length G
  have hSqrt : Nat.sqrt (encodeGraph G).length = n := by rw [hLen, Nat.sqrt_eq]
  rw [hSqrt]
  simp only [hLen, ↓reduceIte]
  have hAdj : ∀ u v : Fin n, (encodeGraph G).getD (u.val * n + v.val) false = G.adj u v :=
    encodeGraph_getD G
  simp only [hAdj]
  simp [G.symm, G.loopless]

/-- Canonical `2 n²`-bit encoding of a graph pair `(G₀, G₁)` on `Fin n`. -/
def encodeGraphPair {n : ℕ} (G₀ G₁ : Graph n) : Word :=
  encodeGraph G₀ ++ encodeGraph G₁

/-- Length of `encodeGraphPair G₀ G₁` is `2 * (n * n)`. -/
theorem encodeGraphPair_length {n : ℕ} (G₀ G₁ : Graph n) :
    (encodeGraphPair G₀ G₁).length = 2 * (n * n) := by
  unfold encodeGraphPair
  rw [List.length_append, encodeGraph_length, encodeGraph_length]
  ring

/-- Constructive decoder recovering `⟨n, G₀, G₁⟩` from a valid `2 n²`-bit graph-pair word. -/
def decodeGraphPair (x : Word) : Option (Σ n : ℕ, Graph n × Graph n) :=
  let n := Nat.sqrt (x.length / 2)
  if x.length = 2 * (n * n) then
    match decodeGraph (x.take (n * n)), decodeGraph (x.drop (n * n)) with
    | some ⟨n₀, G₀⟩, some ⟨n₁, G₁⟩ =>
        if h0 : n₀ = n then
          if h1 : n₁ = n then
            some ⟨n, (h0 ▸ G₀, h1 ▸ G₁)⟩
          else none
        else none
    | _, _ => none
  else none

/-- Exact round-trip property: `decodeGraphPair (encodeGraphPair G₀ G₁) = some ⟨n, G₀, G₁⟩`. -/
theorem decodeGraphPair_encodeGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    decodeGraphPair (encodeGraphPair G₀ G₁) = some ⟨n, G₀, G₁⟩ := by
  unfold decodeGraphPair
  dsimp only
  have hLen : (encodeGraphPair G₀ G₁).length = 2 * (n * n) := encodeGraphPair_length G₀ G₁
  have hDiv : (encodeGraphPair G₀ G₁).length / 2 = n * n := by rw [hLen]; omega
  have hSqrt : Nat.sqrt ((encodeGraphPair G₀ G₁).length / 2) = n := by
    rw [hDiv, Nat.sqrt_eq]
  have hTake : (encodeGraphPair G₀ G₁).take (n * n) = encodeGraph G₀ := by
    unfold encodeGraphPair
    rw [List.take_left' (encodeGraph_length G₀)]
  have hDrop : (encodeGraphPair G₀ G₁).drop (n * n) = encodeGraph G₁ := by
    unfold encodeGraphPair
    rw [List.drop_left' (encodeGraph_length G₀)]
  rw [hSqrt]
  simp only [hLen, ↓reduceIte, hTake, hDrop, decodeGraph_encodeGraph, ↓reduceDIte]

/-- Graph Automorphism (`GA`) as a formal decision language over bitstrings `Word`. -/
def gaLang (x : Word) : Prop :=
  match decodeGraph x with
  | some ⟨_, G⟩ => HasNontrivialAut G
  | none => False

/-- Rigid-Graph (`co-GA` on well-formed encodings) as a formal decision language over `Word`. -/
def coGaLang (x : Word) : Prop :=
  match decodeGraph x with
  | some ⟨_, G⟩ => IsRigid G
  | none => False

/-- Graph Isomorphism (`GI`) as a formal decision language over bitstrings `Word`. -/
def giLang (x : Word) : Prop :=
  match decodeGraphPair x with
  | some ⟨_, G₀, G₁⟩ => AreIso G₀ G₁
  | none => False

/-- `gaLang` agrees with `HasNontrivialAut` on encoded graphs. -/
@[simp]
theorem gaLang_encodeGraph {n : ℕ} (G : Graph n) :
    gaLang (encodeGraph G) ↔ HasNontrivialAut G := by
  simp [gaLang, decodeGraph_encodeGraph]

/-- `coGaLang` agrees with `IsRigid` on encoded graphs. -/
@[simp]
theorem coGaLang_encodeGraph {n : ℕ} (G : Graph n) :
    coGaLang (encodeGraph G) ↔ IsRigid G := by
  simp [coGaLang, decodeGraph_encodeGraph]

/-- `giLang` agrees with `AreIso` on encoded graph pairs. -/
@[simp]
theorem giLang_encodeGraphPair {n : ℕ} (G₀ G₁ : Graph n) :
    giLang (encodeGraphPair G₀ G₁) ↔ AreIso G₀ G₁ := by
  simp [giLang, decodeGraphPair_encodeGraphPair]

/-! ## Section 2: Pointwise Stabilizer Tower `Aut(G)^{[i]}` and Coset–Orbit Theory -/

/-- The `i`-th pointwise stabilizer `Aut(G)^{[i]} = {π ∈ Aut(G) | ∀ k < i, π k = k}` as a
computable `Finset`. -/
def autStab {n : ℕ} (G : Graph n) (i : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (autSet G).filter (fun π => ∀ k : Fin n, k.val < i → π k = k)

/-- The transporter coset `Aut(G)^{[i ↦ j]} = {π ∈ Aut(G)^{[i]} | π i = j}` as a computable
`Finset`. -/
def autTrans {n : ℕ} (G : Graph n) (i j : Fin n) : Finset (Equiv.Perm (Fin n)) :=
  (autStab G i.val).filter (fun π => π i = j)

/-- The orbit of vertex `i` under `Aut(G)^{[i]}`, consisting of all `j : Fin n` with nonempty
transporter `autTrans G i j`. -/
def orbitSet {n : ℕ} (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => (autTrans G i j).Nonempty)

/-- The set `{j : Fin n | i < j}` of strictly higher-indexed vertices above `i`. -/
def upperVertices (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun j => i.val < j.val)

/-- The strictly upper orbit `orbitSet G i ∩ {j | i < j}` of `i` under `Aut(G)^{[i]}`. -/
def upperOrbitSet {n : ℕ} (G : Graph n) (i : Fin n) : Finset (Fin n) :=
  (orbitSet G i).filter (fun j => i.val < j.val)

/-- Membership characterization for `autStab G i`. -/
@[simp]
theorem mem_autStab {n : ℕ} {G : Graph n} {i : ℕ} {π : Equiv.Perm (Fin n)} :
    π ∈ autStab G i ↔ IsAut G π ∧ ∀ k : Fin n, k.val < i → π k = k := by
  simp [autStab]

/-- Membership characterization for `autTrans G i j`. -/
@[simp]
theorem mem_autTrans {n : ℕ} {G : Graph n} {i j : Fin n} {π : Equiv.Perm (Fin n)} :
    π ∈ autTrans G i j ↔ π ∈ autStab G i.val ∧ π i = j := by
  simp [autTrans]

/-- Membership characterization for `orbitSet G i`. -/
@[simp]
theorem mem_orbitSet {n : ℕ} {G : Graph n} {i j : Fin n} :
    j ∈ orbitSet G i ↔ (autTrans G i j).Nonempty := by
  simp [orbitSet]

/-- Membership characterization for `upperVertices n i`. -/
@[simp]
theorem mem_upperVertices {n : ℕ} {i j : Fin n} :
    j ∈ upperVertices n i ↔ i.val < j.val := by
  simp [upperVertices]

/-- Membership characterization for `upperOrbitSet G i`. -/
@[simp]
theorem mem_upperOrbitSet {n : ℕ} {G : Graph n} {i j : Fin n} :
    j ∈ upperOrbitSet G i ↔ j ∈ orbitSet G i ∧ i.val < j.val := by
  simp [upperOrbitSet]

/-- At level `0`, the stabilizer equals the full automorphism set `Aut(G)`. -/
theorem autStab_zero {n : ℕ} (G : Graph n) : autStab G 0 = autSet G := by
  ext π
  simp

/-- At level `n`, fixing all `k < n` forces `π = 1`, so `Aut(G)^{[n]} = {1}`. -/
theorem autStab_top {n : ℕ} (G : Graph n) : autStab G n = {1} := by
  ext π
  simp only [mem_autStab, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hFix⟩
    exact Equiv.ext fun k => hFix k k.isLt
  · rintro rfl
    exact ⟨isIso_refl G, fun _ _ => rfl⟩

/-- `|autStab G n| = 1`. -/
theorem autStab_top_card {n : ℕ} (G : Graph n) : (autStab G n).card = 1 := by
  rw [autStab_top, Finset.card_singleton]

/-- The identity permutation belongs to every pointwise stabilizer `autStab G i`. -/
theorem one_mem_autStab {n : ℕ} (G : Graph n) (i : ℕ) :
    (1 : Equiv.Perm (Fin n)) ∈ autStab G i := by
  simp [isIso_refl]

/-- Every pointwise stabilizer `autStab G i` has strictly positive cardinality. -/
theorem autStab_card_pos {n : ℕ} (G : Graph n) (i : ℕ) : 0 < (autStab G i).card :=
  Finset.card_pos.mpr ⟨1, one_mem_autStab G i⟩

/-- `autStab G i` is closed under composition. -/
theorem autStab_mul_mem {n : ℕ} {G : Graph n} {i : ℕ} {σ π : Equiv.Perm (Fin n)}
    (hσ : σ ∈ autStab G i) (hπ : π ∈ autStab G i) : σ * π ∈ autStab G i := by
  rw [mem_autStab] at hσ hπ ⊢
  refine ⟨isIso_trans hπ.1 hσ.1, fun k hk => ?_⟩
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ.2 k hk, hσ.2 k hk]

/-- `autStab G i` is closed under inverses. -/
theorem autStab_inv_mem {n : ℕ} {G : Graph n} {i : ℕ} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ autStab G i) : π⁻¹ ∈ autStab G i := by
  rw [mem_autStab] at hπ ⊢
  refine ⟨isIso_symm hπ.1, fun k hk => ?_⟩
  have h1 := hπ.2 k hk
  calc
    π⁻¹ k = π⁻¹ (π k) := by rw [h1]
    _ = k := π.symm_apply_apply k

/-- The pointwise stabilizer `Aut(G)^{[i]}` packaged as a `Subgroup (Equiv.Perm (Fin n))`. -/
def autStabSubgroup {n : ℕ} (G : Graph n) (i : ℕ) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {π | π ∈ autStab G i}
  mul_mem' hσ hπ := autStab_mul_mem hσ hπ
  one_mem' := one_mem_autStab G i
  inv_mem' hπ := autStab_inv_mem hπ

/-- `autStab G (i + 1)` equals the self-transporter `autTrans G i i`. -/
theorem autStab_succ_eq_autTrans_self {n : ℕ} (G : Graph n) (i : Fin n) :
    autStab G (i.val + 1) = autTrans G i i := by
  ext π
  simp only [mem_autStab, mem_autTrans]
  constructor
  · rintro ⟨hAut, hFix⟩
    exact ⟨⟨hAut, fun k hk => hFix k (Nat.lt_succ_of_lt hk)⟩, hFix i (Nat.lt_succ_self i.val)⟩
  · rintro ⟨⟨hAut, hFix⟩, hi⟩
    refine ⟨hAut, fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · exact hFix k hlt
    · have hk' : k = i := Fin.ext heq
      rw [hk', hi]

/-- Every vertex `i` belongs to its own stabilizer orbit `orbitSet G i`. -/
theorem mem_orbitSet_self {n : ℕ} (G : Graph n) (i : Fin n) : i ∈ orbitSet G i := by
  rw [mem_orbitSet]
  exact ⟨1, mem_autTrans.mpr ⟨one_mem_autStab G i.val, rfl⟩⟩

/-- Every vertex `j ∈ orbitSet G i` satisfies `i ≤ j`, because elements of `Aut(G)^{[i]}` fix
all vertices strictly below `i`. -/
theorem le_of_mem_orbitSet {n : ℕ} {G : Graph n} {i j : Fin n} (hj : j ∈ orbitSet G i) :
    i.val ≤ j.val := by
  obtain ⟨π, hπ⟩ := mem_orbitSet.mp hj
  rw [mem_autTrans, mem_autStab] at hπ
  by_contra hlt
  have hjlt : j.val < i.val := Nat.lt_of_not_ge hlt
  have hFix := hπ.1.2 j hjlt
  have hEq : π j = π i := by rw [hFix, hπ.2]
  have hji : j = i := π.injective hEq
  omega

/-- The orbit of `i` under `Aut(G)^{[i]}` splits disjointly as `insert i (upperOrbitSet G i)`. -/
theorem orbitSet_eq_insert_upperOrbitSet {n : ℕ} (G : Graph n) (i : Fin n) :
    orbitSet G i = insert i (upperOrbitSet G i) := by
  ext j
  simp only [Finset.mem_insert, mem_upperOrbitSet]
  constructor
  · intro hj
    have hle := le_of_mem_orbitSet hj
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · exact Or.inl (Fin.ext heq.symm)
    · exact Or.inr ⟨hj, hlt⟩
  · rintro (rfl | ⟨hj, _⟩)
    · exact mem_orbitSet_self G j
    · exact hj

/-- `|orbitSet G i| = |upperOrbitSet G i| + 1`. -/
theorem orbitSet_card_eq {n : ℕ} (G : Graph n) (i : Fin n) :
    (orbitSet G i).card = (upperOrbitSet G i).card + 1 := by
  rw [orbitSet_eq_insert_upperOrbitSet, Finset.card_insert_of_notMem]
  simp

/-- The strictly upper orbit is contained in `upperVertices n i`. -/
theorem upperOrbitSet_subset_upperVertices {n : ℕ} (G : Graph n) (i : Fin n) :
    upperOrbitSet G i ⊆ upperVertices n i := by
  intro j hj
  rw [mem_upperOrbitSet] at hj
  exact mem_upperVertices.mpr hj.2

/-- Exact cardinality of `upperVertices n i`: `|{j : Fin n | i < j}| = n - 1 - i`. -/
theorem upperVertices_card (n : ℕ) (i : Fin n) :
    (upperVertices n i).card = n - 1 - i.val := by
  rw [← Finset.card_range (n - 1 - i.val)]
  refine Finset.card_bij (fun (j : Fin n) _ => j.val - (i.val + 1)) ?_ ?_ ?_
  · intro j hj
    rw [mem_upperVertices] at hj
    exact Finset.mem_range.mpr (by omega)
  · intro j₁ hj₁ j₂ hj₂ hEq
    rw [mem_upperVertices] at hj₁ hj₂
    exact Fin.ext (by omega)
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨⟨i.val + 1 + k, by omega⟩, mem_upperVertices.mpr (by dsimp only; omega), ?_⟩
    dsimp only
    omega

/-- Sum of upper-vertex counts across `Fin n` equals the triangular number `n * (n - 1) / 2`. -/
theorem sum_upperVertices_card (n : ℕ) :
    ∑ i : Fin n, (n - 1 - i.val) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.succ_sub_one, Nat.sub_zero, Fin.val_succ]
      have hsub : ∀ x : Fin m, m - (x.val + 1) = m - 1 - x.val := fun x => by omega
      simp_rw [hsub]
      rw [ih]
      have hEven : 2 ∣ m * (m - 1) := Nat.even_mul_pred_self m |>.two_dvd
      obtain ⟨q, hq⟩ := hEven
      have hEq : (m + 1) * m = 2 * (m + q) := by
        have : m * (m - 1) + 2 * m = (m + 1) * m := by
          cases m with
          | zero => simp
          | succ k => simp; ring
        omega
      omega

/-- **Coset Cardinality Dichotomy (`kst92_autTrans_card_dichotomy`):**
For every `i, j : Fin n`:
1. If `j ∈ orbitSet G i` (witnessed by any `π₀ ∈ autTrans G i j`), then `π ↦ π₀⁻¹ * π` is a
   bijection from `autTrans G i j` onto `autStab G (i + 1)`, so
   `|autTrans G i j| = |autStab G (i + 1)|`;
2. If `j ∉ orbitSet G i`, then `|autTrans G i j| = 0`. -/
theorem kst92_autTrans_card_dichotomy {n : ℕ} (G : Graph n) (i j : Fin n) :
    (j ∈ orbitSet G i → (autTrans G i j).card = (autStab G (i.val + 1)).card) ∧
      (j ∉ orbitSet G i → (autTrans G i j).card = 0) := by
  constructor
  · intro hj
    obtain ⟨π₀, hπ₀⟩ := mem_orbitSet.mp hj
    rw [mem_autTrans] at hπ₀
    rw [autStab_succ_eq_autTrans_self]
    refine Finset.card_bij (fun π _ => π₀⁻¹ * π) ?_ ?_ ?_
    · intro π hπ
      rw [mem_autTrans] at hπ ⊢
      refine ⟨autStab_mul_mem (autStab_inv_mem hπ₀.1) hπ.1, ?_⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hπ.2, ← hπ₀.2]
      exact π₀.symm_apply_apply i
    · intro π₁ _ π₂ _ hEq
      exact mul_left_cancel hEq
    · intro σ hσ
      rw [mem_autTrans] at hσ
      refine ⟨π₀ * σ, mem_autTrans.mpr ⟨autStab_mul_mem hπ₀.1 hσ.1, ?_⟩, by simp⟩
      simp only [Equiv.Perm.coe_mul, Function.comp_apply, hσ.2, hπ₀.2]
  · intro hNot
    rw [mem_orbitSet, Finset.not_nonempty_iff_eq_empty] at hNot
    rw [hNot, Finset.card_empty]

/-- **One-Step Orbit–Stabilizer Recurrence (`kst92_autStab_step_mul`):**
`|autStab G i| = |orbitSet G i| * |autStab G (i + 1)|`. -/
theorem kst92_autStab_step_mul {n : ℕ} (G : Graph n) (i : Fin n) :
    (autStab G i.val).card = (orbitSet G i).card * (autStab G (i.val + 1)).card := by
  have hPart := Finset.card_eq_sum_card_fiberwise (f := fun π : Equiv.Perm (Fin n) => π i)
    (s := autStab G i.val) (t := orbitSet G i) (fun π hπ => by
      change π i ∈ orbitSet G i
      rw [mem_orbitSet]
      exact ⟨π, mem_autTrans.mpr ⟨hπ, rfl⟩⟩)
  rw [hPart]
  have hFiber : ∀ j ∈ orbitSet G i,
      ((autStab G i.val).filter (fun π => π i = j)).card = (autStab G (i.val + 1)).card := by
    intro j hj
    exact (kst92_autTrans_card_dichotomy G i j).1 hj
  rw [Finset.sum_congr rfl hFiber, Finset.sum_const, smul_eq_mul]

/-- **Lagrange Stabilizer Tower Product Identity (`kst92_lagrange_stabilizer_tower`):**
For every `k ≤ n`, `|autStab G k| = ∏_{i ≥ k} |orbitSet G i|`. -/
theorem kst92_lagrange_stabilizer_tower {n : ℕ} (G : Graph n) (k : ℕ) (hk : k ≤ n) :
    (autStab G k).card =
      ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (orbitSet G i).card := by
  have hRec : ∀ d k : ℕ, k + d = n →
      (autStab G k).card =
        ∏ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (orbitSet G i).card := by
    intro d
    induction d with
    | zero =>
        intro k hkn
        have hEq : k = n := by omega
        rw [hEq, autStab_top_card]
        have hEmpty : Finset.univ.filter (fun i : Fin n => n ≤ i.val) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          exact Nat.not_le.mpr i.isLt
        rw [hEmpty, Finset.prod_empty]
    | succ d ih =>
        intro k hkd
        have hkLt : k < n := by omega
        let idx : Fin n := ⟨k, hkLt⟩
        rw [show k = idx.val from rfl, kst92_autStab_step_mul G idx]
        rw [ih (k + 1) (by omega)]
        have hFilter : Finset.univ.filter (fun i : Fin n => idx.val ≤ i.val) =
            insert idx (Finset.univ.filter (fun i : Fin n => idx.val + 1 ≤ i.val)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hle
            rcases Nat.eq_or_lt_of_le hle with heq | hlt
            · exact Or.inl (Fin.ext heq.symm)
            · exact Or.inr hlt
          · rintro (rfl | hlt)
            · exact le_rfl
            · exact Nat.le_of_succ_le hlt
        rw [hFilter, Finset.prod_insert]
        simp
  exact hRec (n - k) k (by omega)

/-- Full automorphism group cardinality equals the product of orbit sizes down the stabilizer
tower: `|Aut(G)| = ∏_{i : Fin n} |orbitSet G i|`. -/
theorem kst92_autSet_card_prod_orbits {n : ℕ} (G : Graph n) :
    (autSet G).card = ∏ i : Fin n, (orbitSet G i).card := by
  rw [← autStab_zero G, kst92_lagrange_stabilizer_tower G 0 (Nat.zero_le n)]
  simp

/-- Restrict an element `π ∈ autStab G k` (which fixes all vertices `< k`) to a permutation of the
tail `Fin (n - k)`. -/
private def restrictTailPerm {n k : ℕ} (G : Graph n) (π : autStabSubgroup G k) :
    Equiv.Perm (Fin (n - k)) where
  toFun j :=
    ⟨(π.val ⟨k + j.val, by have := j.isLt; omega⟩).val - k, by
      have hj := j.isLt
      have hlt := (π.val ⟨k + j.val, by omega⟩).isLt
      omega⟩
  invFun j :=
    ⟨(π.val⁻¹ ⟨k + j.val, by have := j.isLt; omega⟩).val - k, by
      have hj := j.isLt
      have hlt := (π.val⁻¹ ⟨k + j.val, by omega⟩).isLt
      omega⟩
  left_inv j := by
    have hjlt := j.isLt
    have hπ : π.val ∈ autStab G k := π.property
    have hge : k ≤ (π.val ⟨k + j.val, by omega⟩).val := by
      by_contra hlt
      have hFix := (mem_autStab.mp hπ).2 (π.val ⟨k + j.val, by omega⟩) (Nat.lt_of_not_ge hlt)
      have hEq := π.val.injective hFix
      have : (π.val ⟨k + j.val, by omega⟩).val = k + j.val := congrArg Fin.val hEq
      omega
    have hlt2 := (π.val ⟨k + j.val, by omega⟩).isLt
    ext
    have hFin : (⟨k + ((π.val ⟨k + j.val, by omega⟩).val - k), by omega⟩ : Fin n) =
        π.val ⟨k + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hFin]
    have hInv : π.val⁻¹ (π.val ⟨k + j.val, by omega⟩) = ⟨k + j.val, by omega⟩ :=
      π.val.symm_apply_apply _
    rw [hInv]
    dsimp only
    omega
  right_inv j := by
    have hjlt := j.isLt
    have hπ : π.val⁻¹ ∈ autStab G k := autStab_inv_mem π.property
    have hge : k ≤ (π.val⁻¹ ⟨k + j.val, by omega⟩).val := by
      by_contra hlt
      have hFix := (mem_autStab.mp hπ).2 (π.val⁻¹ ⟨k + j.val, by omega⟩) (Nat.lt_of_not_ge hlt)
      have hEq := π.val⁻¹.injective hFix
      have : (π.val⁻¹ ⟨k + j.val, by omega⟩).val = k + j.val := congrArg Fin.val hEq
      omega
    have hlt2 := (π.val⁻¹ ⟨k + j.val, by omega⟩).isLt
    ext
    have hFin : (⟨k + ((π.val⁻¹ ⟨k + j.val, by omega⟩).val - k), by omega⟩ : Fin n) =
        π.val⁻¹ ⟨k + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    dsimp only
    rw [hFin]
    have hInv : π.val (π.val⁻¹ ⟨k + j.val, by omega⟩) = ⟨k + j.val, by omega⟩ :=
      π.val.apply_symm_apply _
    rw [hInv]
    dsimp only
    omega

/-- Group homomorphism restricting `autStabSubgroup G k` into `Equiv.Perm (Fin (n - k))`. -/
private def restrictTailHom {n k : ℕ} (G : Graph n) :
    autStabSubgroup G k →* Equiv.Perm (Fin (n - k)) where
  toFun := restrictTailPerm G
  map_one' := by
    ext j
    simp [restrictTailPerm]
  map_mul' σ π := by
    ext j
    have hjlt := j.isLt
    simp only [restrictTailPerm, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk,
      Subgroup.coe_mul]
    have hπ : π.val ∈ autStab G k := π.property
    have hge : k ≤ (π.val ⟨k + j.val, by omega⟩).val := by
      by_contra hlt
      have hFix := (mem_autStab.mp hπ).2 (π.val ⟨k + j.val, by omega⟩) (Nat.lt_of_not_ge hlt)
      have hEq := π.val.injective hFix
      have : (π.val ⟨k + j.val, by omega⟩).val = k + j.val := congrArg Fin.val hEq
      omega
    have hlt2 := (π.val ⟨k + j.val, by omega⟩).isLt
    have hFin : (⟨k + ((π.val ⟨k + j.val, by omega⟩).val - k), by omega⟩ : Fin n) =
        π.val ⟨k + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
    simp only [hFin]

/-- `restrictTailHom G` is injective: permutations agreeing on all vertices `≥ k` and fixing
all vertices `< k` are identical. -/
private theorem restrictTailHom_injective {n k : ℕ} (G : Graph n) :
    Function.Injective (restrictTailHom (k := k) G) := by
  intro σ π hEq
  apply Subtype.ext
  apply Equiv.ext
  intro u
  by_cases hu : u.val < k
  · rw [(mem_autStab.mp σ.property).2 u hu, (mem_autStab.mp π.property).2 u hu]
  · have hult := u.isLt
    let j : Fin (n - k) := ⟨u.val - k, by omega⟩
    have hj : (⟨k + j.val, by omega⟩ : Fin n) = u := Fin.ext (by dsimp [j]; omega)
    have hApp : (restrictTailHom (k := k) G σ) j = (restrictTailHom (k := k) G π) j :=
      congrArg (fun f => f j) hEq
    have hVal : (σ.val u).val - k = (π.val u).val - k := by
      simpa [restrictTailHom, restrictTailPerm, hj] using congrArg Fin.val hApp
    have hgeσ : k ≤ (σ.val u).val := by
      by_contra hlt
      have hFix := (mem_autStab.mp σ.property).2 (σ.val u) (Nat.lt_of_not_ge hlt)
      have := congrArg Fin.val (σ.val.injective hFix)
      omega
    have hgeπ : k ≤ (π.val u).val := by
      by_contra hlt
      have hFix := (mem_autStab.mp π.property).2 (π.val u) (Nat.lt_of_not_ge hlt)
      have := congrArg Fin.val (π.val.injective hFix)
      omega
    exact Fin.ext (by omega)

/-- **Lagrange Divisibility for Pointwise Stabilizers (`kst92_autStab_card_dvd_factorial`):**
For every `k ≤ n`, `|autStab G k|` divides `(n - k)!` and therefore divides `n!`. -/
theorem kst92_autStab_card_dvd_factorial {n : ℕ} (G : Graph n) (k : ℕ) (_hk : k ≤ n) :
    (autStab G k).card ∣ (n - k).factorial ∧ (autStab G k).card ∣ n.factorial := by
  classical
  have hCardEq : (autStab G k).card = Nat.card (autStabSubgroup G k) := by
    rw [Nat.card_eq_fintype_card]
    have hEquiv : autStabSubgroup G k ≃ {π // π ∈ autStab G k} := Equiv.refl _
    rw [Fintype.card_congr hEquiv, Fintype.card_coe]
  have hRangeCard : Nat.card (restrictTailHom (k := k) G).range = Nat.card (autStabSubgroup G k) :=
    Nat.card_congr (Equiv.ofInjective _ (restrictTailHom_injective (k := k) G)).symm
  have hDvd : Nat.card (restrictTailHom (k := k) G).range ∣ Nat.card (Equiv.Perm (Fin (n - k))) :=
    Subgroup.card_subgroup_dvd_card (restrictTailHom (k := k) G).range
  have hPermCard : Nat.card (Equiv.Perm (Fin (n - k))) = (n - k).factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have h1 : (autStab G k).card ∣ (n - k).factorial := by
    rw [hCardEq, ← hRangeCard, ← hPermCard]
    exact hDvd
  have h2 : (autStab G k).card ∣ n.factorial :=
    dvd_trans h1 (Nat.factorial_dvd_factorial (Nat.sub_le n k))
  exact ⟨h1, h2⟩

/-- `|Aut(G)|` divides `n!`. -/
theorem autSet_card_dvd_factorial {n : ℕ} (G : Graph n) : (autSet G).card ∣ n.factorial := by
  rw [← autStab_zero G]
  exact (kst92_autStab_card_dvd_factorial G 0 (Nat.zero_le n)).2

/-- `G` has a nontrivial automorphism iff some stabilizer orbit `upperOrbitSet G i` is nonempty. -/
theorem kst92_nontrivial_aut_exists_upper_orbit {n : ℕ} (G : Graph n) :
    HasNontrivialAut G ↔ ∃ i : Fin n, (upperOrbitSet G i).Nonempty := by
  rw [hasNontrivialAut_iff_one_lt_autSet_card, kst92_autSet_card_prod_orbits]
  constructor
  · intro hgt
    by_contra hNone
    push Not at hNone
    have hAllOne : ∀ i : Fin n, (orbitSet G i).card = 1 := by
      intro i
      rw [orbitSet_card_eq, hNone i, Finset.card_empty]
    have hProd : (∏ i : Fin n, (orbitSet G i).card) = 1 := by
      simp [hAllOne]
    omega
  · rintro ⟨i₀, hi₀⟩
    have hPos : ∀ i : Fin n, 1 ≤ (orbitSet G i).card := fun i => by
      rw [orbitSet_card_eq]; omega
    have hTwo : 2 ≤ (orbitSet G i₀).card := by
      rw [orbitSet_card_eq]
      have := Finset.card_pos.mpr hi₀
      omega
    have hSplit : ∏ i : Fin n, (orbitSet G i).card =
        (orbitSet G i₀).card * ∏ i ∈ Finset.univ.erase i₀, (orbitSet G i).card :=
      (Finset.mul_prod_erase Finset.univ (fun i => (orbitSet G i).card) (Finset.mem_univ i₀)).symm
    have hRest : 1 ≤ ∏ i ∈ Finset.univ.erase i₀, (orbitSet G i).card :=
      Finset.one_le_prod (fun i _ => hPos i)
    rw [hSplit]
    nlinarith

/-- `G` is rigid iff every strictly upper orbit `upperOrbitSet G i` is empty. -/
theorem kst92_rigid_iff_all_upper_orbits_empty {n : ℕ} (G : Graph n) :
    IsRigid G ↔ ∀ i : Fin n, upperOrbitSet G i = ∅ := by
  rw [isRigid_iff_not_hasNontrivialAut, kst92_nontrivial_aut_exists_upper_orbit]
  simp [Finset.not_nonempty_iff_eq_empty]

/-! ## Section 3: Polynomial Bounds, `SignedNTM`, Adaptive Query Trees, and `GapP` Algebra -/

/-- A function `p : ℕ → ℕ` is polynomially bounded iff `∃ c d, ∀ n, p n ≤ c * n ^ d + c`. -/
def PolyBound (p : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, p n ≤ c * n ^ d + c

/-- Constant functions are polynomially bounded. -/
theorem polyBound_const (k : ℕ) : PolyBound (fun _ => k) :=
  ⟨k, 0, fun _ => by simp⟩

/-- The identity function is polynomially bounded. -/
theorem polyBound_id : PolyBound (fun n => n) :=
  ⟨1, 1, fun n => by simp⟩

/-- Pointwise upper bounds preserve `PolyBound`. -/
theorem polyBound_mono {p q : ℕ → ℕ} (hpq : ∀ n, p n ≤ q n) (hq : PolyBound q) : PolyBound p := by
  obtain ⟨c, d, hcd⟩ := hq
  exact ⟨c, d, fun n => le_trans (hpq n) (hcd n)⟩

/-- Pointwise sum of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_add {p q : ℕ → ℕ} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (fun n => p n + q n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hp
  obtain ⟨c₂, d₂, h₂⟩ := hq
  refine ⟨2 * (c₁ + c₂), max d₁ d₂, fun n => ?_⟩
  cases n with
  | zero =>
      have h01 := h₁ 0
      have h02 := h₂ 0
      have hpow1 : (0 : ℕ) ^ d₁ ≤ 1 := by cases d₁ <;> simp
      have hpow2 : (0 : ℕ) ^ d₂ ≤ 1 := by cases d₂ <;> simp
      have hc1 : c₁ * (0 : ℕ) ^ d₁ ≤ c₁ := by simpa using Nat.mul_le_mul_left c₁ hpow1
      have hc2 : c₂ * (0 : ℕ) ^ d₂ ≤ c₂ := by simpa using Nat.mul_le_mul_left c₂ hpow2
      calc
        p 0 + q 0 ≤ (c₁ * 0 ^ d₁ + c₁) + (c₂ * 0 ^ d₂ + c₂) := Nat.add_le_add h01 h02
        _ ≤ 2 * (c₁ + c₂) := by omega
        _ ≤ 2 * (c₁ + c₂) * 0 ^ max d₁ d₂ + 2 * (c₁ + c₂) := Nat.le_add_left _ _
  | succ m =>
      have hpos : 1 ≤ m + 1 := Nat.succ_pos m
      have hp1 : (m + 1) ^ d₁ ≤ (m + 1) ^ max d₁ d₂ :=
        Nat.pow_le_pow_right hpos (le_max_left d₁ d₂)
      have hp2 : (m + 1) ^ d₂ ≤ (m + 1) ^ max d₁ d₂ :=
        Nat.pow_le_pow_right hpos (le_max_right d₁ d₂)
      have h1' : c₁ * (m + 1) ^ d₁ ≤ c₁ * (m + 1) ^ max d₁ d₂ := Nat.mul_le_mul_left c₁ hp1
      have h2' : c₂ * (m + 1) ^ d₂ ≤ c₂ * (m + 1) ^ max d₁ d₂ := Nat.mul_le_mul_left c₂ hp2
      calc
        p (m + 1) + q (m + 1) ≤ (c₁ * (m + 1) ^ d₁ + c₁) + (c₂ * (m + 1) ^ d₂ + c₂) :=
          Nat.add_le_add (h₁ (m + 1)) (h₂ (m + 1))
        _ ≤ (c₁ * (m + 1) ^ max d₁ d₂ + c₁) + (c₂ * (m + 1) ^ max d₁ d₂ + c₂) :=
          Nat.add_le_add (Nat.add_le_add_right h1' _) (Nat.add_le_add_right h2' _)
        _ = (c₁ + c₂) * (m + 1) ^ max d₁ d₂ + (c₁ + c₂) := by ring
        _ ≤ 2 * (c₁ + c₂) * (m + 1) ^ max d₁ d₂ + 2 * (c₁ + c₂) := by
          have hA : (c₁ + c₂) * (m + 1) ^ max d₁ d₂ ≤ 2 * (c₁ + c₂) * (m + 1) ^ max d₁ d₂ := by
            have := Nat.mul_le_mul_right ((c₁ + c₂) * (m + 1) ^ max d₁ d₂) (show 1 ≤ 2 by omega)
            simpa [Nat.mul_assoc] using this
          exact Nat.add_le_add hA (by omega)

/-- Pointwise `max` of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_max {p q : ℕ → ℕ} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (fun n => max (p n) (q n)) :=
  polyBound_mono (fun _ => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩)
    (polyBound_add hp hq)

/-- Pointwise product of polynomially bounded functions is polynomially bounded. -/
theorem polyBound_mul {p q : ℕ → ℕ} (hp : PolyBound p) (hq : PolyBound q) :
    PolyBound (fun n => p n * q n) := by
  obtain ⟨c₁, d₁, h₁⟩ := hp
  obtain ⟨c₂, d₂, h₂⟩ := hq
  refine ⟨4 * (c₁ * c₂), d₁ + d₂, fun n => ?_⟩
  have h1 := h₁ n
  have h2 := h₂ n
  cases n with
  | zero =>
      have hpow1 : (0 : ℕ) ^ d₁ ≤ 1 := by cases d₁ <;> simp
      have hpow2 : (0 : ℕ) ^ d₂ ≤ 1 := by cases d₂ <;> simp
      have hc1 : c₁ * (0 : ℕ) ^ d₁ ≤ c₁ := by simpa using Nat.mul_le_mul_left c₁ hpow1
      have hc2 : c₂ * (0 : ℕ) ^ d₂ ≤ c₂ := by simpa using Nat.mul_le_mul_left c₂ hpow2
      have ha : p 0 ≤ 2 * c₁ := by omega
      have hb : q 0 ≤ 2 * c₂ := by omega
      calc
        p 0 * q 0 ≤ (2 * c₁) * (2 * c₂) := Nat.mul_le_mul ha hb
        _ = 4 * (c₁ * c₂) := by ring
        _ ≤ 4 * (c₁ * c₂) * 0 ^ (d₁ + d₂) + 4 * (c₁ * c₂) := Nat.le_add_left _ _
  | succ m =>
      have hpos : 1 ≤ m + 1 := Nat.succ_pos m
      have h1' : p (m + 1) ≤ 2 * c₁ * (m + 1) ^ d₁ := by
        have hle : c₁ ≤ c₁ * (m + 1) ^ d₁ :=
          Nat.le_mul_of_pos_right c₁ (Nat.one_le_pow d₁ (m + 1) hpos)
        have h2c : 2 * c₁ * (m + 1) ^ d₁ = c₁ * (m + 1) ^ d₁ + c₁ * (m + 1) ^ d₁ := by ring
        omega
      have h2' : q (m + 1) ≤ 2 * c₂ * (m + 1) ^ d₂ := by
        have hle : c₂ ≤ c₂ * (m + 1) ^ d₂ :=
          Nat.le_mul_of_pos_right c₂ (Nat.one_le_pow d₂ (m + 1) hpos)
        have h2c : 2 * c₂ * (m + 1) ^ d₂ = c₂ * (m + 1) ^ d₂ + c₂ * (m + 1) ^ d₂ := by ring
        omega
      calc
        p (m + 1) * q (m + 1) ≤ (2 * c₁ * (m + 1) ^ d₁) * (2 * c₂ * (m + 1) ^ d₂) :=
          Nat.mul_le_mul h1' h2'
        _ = 4 * (c₁ * c₂) * ((m + 1) ^ d₁ * (m + 1) ^ d₂) := by ring
        _ = 4 * (c₁ * c₂) * (m + 1) ^ (d₁ + d₂) := by rw [← pow_add]
        _ ≤ 4 * (c₁ * c₂) * (m + 1) ^ (d₁ + d₂) + 4 * (c₁ * c₂) := Nat.le_add_right _ _

/-- Composition `n ↦ p (q n)` of polynomially bounded functions is polynomially bounded when `p`
is monotone (or via its polynomial envelope). -/
theorem polyBound_comp_envelope {p q : ℕ → ℕ} (hp : PolyBound p) (hq : PolyBound q) :
    ∃ r : ℕ → ℕ, PolyBound r ∧ Monotone r ∧ ∀ n, ∀ m ≤ q n, p m ≤ r n := by
  obtain ⟨c₁, d₁, h₁⟩ := hp
  obtain ⟨c₂, d₂, h₂⟩ := hq
  let B : ℕ → ℕ := fun n => 2 * c₂ * (n + 1) ^ d₂
  let r : ℕ → ℕ := fun n => c₁ * (B n) ^ d₁ + c₁
  have hBmono : Monotone B := fun a b hab => by
    dsimp [B]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) d₂)
  have hqB : ∀ n, q n ≤ B n := fun n => by
    have hn := h₂ n
    have hpow : n ^ d₂ ≤ (n + 1) ^ d₂ := Nat.pow_le_pow_left (Nat.le_succ n) d₂
    have h1pow : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
    have hmul : c₂ * n ^ d₂ ≤ c₂ * (n + 1) ^ d₂ := Nat.mul_le_mul_left c₂ hpow
    have hle : c₂ ≤ c₂ * (n + 1) ^ d₂ := Nat.le_mul_of_pos_right c₂ h1pow
    dsimp [B]
    have h2c : 2 * c₂ * (n + 1) ^ d₂ = c₂ * (n + 1) ^ d₂ + c₂ * (n + 1) ^ d₂ := by ring
    omega
  have hBpoly : PolyBound B := by
    refine ⟨2 * c₂ * 2 ^ d₂, d₂, fun n => ?_⟩
    dsimp [B]
    cases n with
    | zero =>
        have hpos : 1 ≤ 2 ^ d₂ := Nat.one_le_pow d₂ 2 (by omega)
        calc
          2 * c₂ * (0 + 1) ^ d₂ = 2 * c₂ := by simp
          _ ≤ 2 * c₂ * 2 ^ d₂ := Nat.le_mul_of_pos_right (2 * c₂) hpos
          _ ≤ 2 * c₂ * 2 ^ d₂ * 0 ^ d₂ + 2 * c₂ * 2 ^ d₂ := Nat.le_add_left _ _
    | succ m =>
        have hle : m + 1 + 1 ≤ 2 * (m + 1) := by omega
        have hpow : (m + 1 + 1) ^ d₂ ≤ (2 * (m + 1)) ^ d₂ := Nat.pow_le_pow_left hle d₂
        calc
          2 * c₂ * (m + 1 + 1) ^ d₂ ≤ 2 * c₂ * (2 * (m + 1)) ^ d₂ := Nat.mul_le_mul_left _ hpow
          _ = 2 * c₂ * (2 ^ d₂ * (m + 1) ^ d₂) := by rw [mul_pow]
          _ = 2 * c₂ * 2 ^ d₂ * (m + 1) ^ d₂ := by ring
          _ ≤ 2 * c₂ * 2 ^ d₂ * (m + 1) ^ d₂ + 2 * c₂ * 2 ^ d₂ := Nat.le_add_right _ _
  have hPowPoly : ∀ e : ℕ, PolyBound (fun n => (B n) ^ e) := by
    intro e
    induction e with
    | zero => simpa using polyBound_const 1
    | succ e ih =>
        have := polyBound_mul ih hBpoly
        simpa [pow_succ] using this
  have hrPoly : PolyBound r :=
    polyBound_add (polyBound_mul (polyBound_const c₁) (hPowPoly d₁)) (polyBound_const c₁)
  refine ⟨r, hrPoly, fun a b hab => ?_, fun n m hm => ?_⟩
  · dsimp [r]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hBmono hab) d₁)) _
  · exact le_trans (h₁ m)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_trans hm (hqB n)) d₁)) _)

/-- Signed leaf outcome of a nondeterministic branch: accepting (`+1`), rejecting (`-1`), or
neutral (`0`). -/
inductive LeafSign : Type where
  | accept : LeafSign
  | reject : LeafSign
  | neutral : LeafSign
  deriving DecidableEq, Repr

/-- Integer value of a `LeafSign` (`+1`, `-1`, or `0`). -/
def LeafSign.toInt : LeafSign → ℤ
  | .accept => 1
  | .reject => -1
  | .neutral => 0

/-- Negation of a `LeafSign`, swapping `accept` and `reject` while fixing `neutral`. -/
def LeafSign.neg : LeafSign → LeafSign
  | .accept => .reject
  | .reject => .accept
  | .neutral => .neutral

/-- Multiplication of two `LeafSign`s matching integer multiplication on `{-1, 0, 1}`. -/
def LeafSign.mul : LeafSign → LeafSign → LeafSign
  | .accept, s => s
  | .reject, s => s.neg
  | .neutral, _ => .neutral

/-- `LeafSign.neg` negates `LeafSign.toInt`. -/
@[simp]
theorem LeafSign.toInt_neg (s : LeafSign) : s.neg.toInt = -s.toInt := by
  cases s <;> rfl

/-- `LeafSign.mul` multiplies `LeafSign.toInt`. -/
@[simp]
theorem LeafSign.toInt_mul (s₁ s₂ : LeafSign) : (s₁.mul s₂).toInt = s₁.toInt * s₂.toInt := by
  cases s₁ <;> cases s₂ <;> rfl

/-- Product of a list of `LeafSign`s. -/
def LeafSign.listProd : List LeafSign → LeafSign
  | [] => .accept
  | s :: ss => s.mul (LeafSign.listProd ss)

/-- `LeafSign.toInt` commutes with `LeafSign.listProd`. -/
theorem LeafSign.toInt_listProd (ss : List LeafSign) :
    (LeafSign.listProd ss).toInt = (ss.map LeafSign.toInt).prod := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [LeafSign.listProd, ih]

/-- `LeafSign.toInt` of a `Fin k`-indexed product equals the `Finset` product of integer signs. -/
theorem LeafSign.toInt_ofFn_listProd {k : ℕ} (f : Fin k → LeafSign) :
    (LeafSign.listProd (List.ofFn f)).toInt = ∏ i : Fin k, (f i).toInt := by
  induction k with
  | zero => rfl
  | succ m ih =>
      rw [List.ofFn_succ, LeafSign.listProd, LeafSign.toInt_mul, Fin.prod_univ_succ, ih]

/-- Concrete signed-branch nondeterministic witness machine computing a `#P - #P` gap function
over polynomial-length binary witnesses. -/
structure SignedNTM where
  -- Witness bit-length as a function of input length `|x|`.
  wLen : ℕ → ℕ
  -- Polynomial bound on witness length.
  wLen_poly : PolyBound wLen
  -- Leaf sign assigned to input `x` and witness word `w`.
  leaf : Word → Word → LeafSign

/-- Number of accepting (`+1`) witnesses of `M` on input `x`. -/
def SignedNTM.posCount (M : SignedNTM) (x : Word) : ℕ :=
  (Finset.univ.filter (fun w : Fin (M.wLen x.length) → Bool =>
    M.leaf x (List.ofFn w) = .accept)).card

/-- Number of rejecting (`-1`) witnesses of `M` on input `x`. -/
def SignedNTM.negCount (M : SignedNTM) (x : Word) : ℕ :=
  (Finset.univ.filter (fun w : Fin (M.wLen x.length) → Bool =>
    M.leaf x (List.ofFn w) = .reject)).card

/-- Exact gap `gap(M, x) = ∑_w sign(M, x, w)` computed by `SignedNTM` `M` on input `x`. -/
def SignedNTM.gap (M : SignedNTM) (x : Word) : ℤ :=
  ∑ w : Fin (M.wLen x.length) → Bool, (M.leaf x (List.ofFn w)).toInt

/-- Exact `#P - #P` decomposition: `M.gap x = posCount - negCount`. -/
theorem SignedNTM.gap_eq_posCount_sub_negCount (M : SignedNTM) (x : Word) :
    M.gap x = (M.posCount x : ℤ) - (M.negCount x : ℤ) := by
  unfold SignedNTM.gap SignedNTM.posCount SignedNTM.negCount
  have hterm : ∀ w : Fin (M.wLen x.length) → Bool,
      (M.leaf x (List.ofFn w)).toInt =
        (if M.leaf x (List.ofFn w) = .accept then (1 : ℤ) else 0) -
          (if M.leaf x (List.ofFn w) = .reject then (1 : ℤ) else 0) := by
    intro w
    cases M.leaf x (List.ofFn w) <;> rfl
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]

/-- Exponential magnitude bound: `|M.gap x| ≤ 2 ^ (M.wLen x.length)`. -/
theorem SignedNTM.abs_gap_le_two_pow (M : SignedNTM) (x : Word) :
    |M.gap x| ≤ (2 : ℤ) ^ (M.wLen x.length) := by
  unfold SignedNTM.gap
  calc
    |∑ w : Fin (M.wLen x.length) → Bool, (M.leaf x (List.ofFn w)).toInt|
        ≤ ∑ w : Fin (M.wLen x.length) → Bool, |(M.leaf x (List.ofFn w)).toInt| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (M.wLen x.length) → Bool, (1 : ℤ) := by
      refine Finset.sum_le_sum fun w _ => ?_
      cases M.leaf x (List.ofFn w) <;> decide
    _ = (2 : ℤ) ^ (M.wLen x.length) := by
      simp

/-- Constant `0` signed machine. -/
def SignedNTM.zero : SignedNTM where
  wLen := fun _ => 0
  wLen_poly := polyBound_const 0
  leaf := fun _ _ => .neutral

/-- Constant `1` signed machine. -/
def SignedNTM.one : SignedNTM where
  wLen := fun _ => 0
  wLen_poly := polyBound_const 0
  leaf := fun _ _ => .accept

/-- Negation machine `-M`. -/
def SignedNTM.neg (M : SignedNTM) : SignedNTM where
  wLen := M.wLen
  wLen_poly := M.wLen_poly
  leaf := fun x w => (M.leaf x w).neg

/-- `SignedNTM.zero` has gap `0`. -/
@[simp]
theorem SignedNTM.gap_zero (x : Word) : SignedNTM.zero.gap x = 0 := by
  unfold SignedNTM.gap SignedNTM.zero
  rw [Fintype.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
    (fun f hf => absurd (funext fun i => Fin.elim0 i) hf)]
  rfl

/-- `SignedNTM.one` has gap `1`. -/
@[simp]
theorem SignedNTM.gap_one (x : Word) : SignedNTM.one.gap x = 1 := by
  unfold SignedNTM.gap SignedNTM.one
  rw [Fintype.sum_eq_single (fun i : Fin 0 => Fin.elim0 i)
    (fun f hf => absurd (funext fun i => Fin.elim0 i) hf)]
  rfl

/-- `SignedNTM.neg M` has gap `-M.gap x`. -/
@[simp]
theorem SignedNTM.gap_neg (M : SignedNTM) (x : Word) : (M.neg).gap x = -M.gap x := by
  change (∑ w : Fin (M.wLen x.length) → Bool, ((M.leaf x (List.ofFn w)).neg).toInt) = -M.gap x
  simp only [LeafSign.toInt_neg, Finset.sum_neg_distrib]
  rfl

/-- Check whether every Boolean in a list is `false`. -/
def allFalse : Word → Bool
  | [] => true
  | b :: bs => !b && allFalse bs

/-- `allFalse w = true` iff every element of `w` is `false`. -/
theorem allFalse_eq_true_iff (w : Word) : allFalse w = true ↔ ∀ b ∈ w, b = false := by
  induction w with
  | nil => simp [allFalse]
  | cons b bs ih =>
      simp [allFalse, ih]

/-- `allFalse (List.ofFn v) = true` iff `v = fun _ => false`. -/
theorem allFalse_ofFn_iff {m : ℕ} (v : Fin m → Bool) :
    allFalse (List.ofFn v) = true ↔ v = fun _ => false := by
  rw [allFalse_eq_true_iff]
  constructor
  · intro h
    funext i
    exact h (v i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · rintro rfl b hb
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
    rfl

/-- Helper equivalence splitting `Fin (a + b) → Bool` into `(Fin a → Bool) × (Fin b → Bool)`. -/
def splitBoolEquiv (a b : ℕ) : (Fin (a + b) → Bool) ≃ (Fin a → Bool) × (Fin b → Bool) where
  toFun v := (fun i => v (Fin.castAdd b i), fun j => v (Fin.natAdd a j))
  invFun p k :=
    if h : k.val < a then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - a, by omega⟩
  left_inv v := by
    funext k
    by_cases h : k.val < a
    · simp only [h, ↓reduceDIte]
      congr 1
    · simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp [Fin.natAdd]
      omega
  right_inv p := by
    ext i
    · simp
    · simp

/-- Taking the first `a` bits of `List.ofFn v` matches the left component of `splitBoolEquiv`. -/
theorem take_ofFn_split {a b : ℕ} (v : Fin (a + b) → Bool) :
    (List.ofFn v).take a = List.ofFn (splitBoolEquiv a b v).1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [splitBoolEquiv]

/-- Dropping the first `a` bits of `List.ofFn v` matches the right component of `splitBoolEquiv`. -/
theorem drop_ofFn_split {a b : ℕ} (v : Fin (a + b) → Bool) :
    (List.ofFn v).drop a = List.ofFn (splitBoolEquiv a b v).2 := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [splitBoolEquiv, Fin.natAdd]

/-- Equivalence splitting `Fin (m + 1) → Bool` into `Bool × (Fin m → Bool)`. -/
def headTailBoolEquiv (m : ℕ) : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) where
  toFun v := (v 0, fun i => v i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv v := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro j; rfl
  right_inv p := by
    ext
    · rfl
    · rfl

/-- `List.ofFn v` decomposes at index `0` as `v 0 :: List.ofFn (fun i => v i.succ)`. -/
theorem ofFn_succ_eq {m : ℕ} (v : Fin (m + 1) → Bool) :
    List.ofFn v = v 0 :: List.ofFn (fun i : Fin m => v i.succ) :=
  List.ofFn_succ

/-- Addition machine `M₁ + M₂` using one selector bit plus zero-checked padding. -/
def SignedNTM.add (M₁ M₂ : SignedNTM) : SignedNTM where
  wLen := fun n => max (M₁.wLen n) (M₂.wLen n) + 1
  wLen_poly := polyBound_add (polyBound_max M₁.wLen_poly M₂.wLen_poly) (polyBound_const 1)
  leaf := fun x w =>
    match w with
    | false :: rest =>
        if allFalse (rest.drop (M₁.wLen x.length)) then
          M₁.leaf x (rest.take (M₁.wLen x.length))
        else .neutral
    | true :: rest =>
        if allFalse (rest.drop (M₂.wLen x.length)) then
          M₂.leaf x (rest.take (M₂.wLen x.length))
        else .neutral
    | [] => .neutral

/-- Auxiliary padded sum lemma: padding a `w`-bit leaf with `pad` zero-checked bits preserves the
exact gap sum. -/
private theorem sum_padded_leaf (leaf : Word → LeafSign) (w pad : ℕ) :
    (∑ v : Fin (w + pad) → Bool,
        (if allFalse ((List.ofFn v).drop w) then leaf ((List.ofFn v).take w) else .neutral).toInt) =
      ∑ u : Fin w → Bool, (leaf (List.ofFn u)).toInt := by
  have h1 : ∀ v : Fin (w + pad) → Bool,
      (if allFalse ((List.ofFn v).drop w) then leaf ((List.ofFn v).take w) else .neutral).toInt =
        if (splitBoolEquiv w pad v).2 = fun _ => false then
          (leaf (List.ofFn (splitBoolEquiv w pad v).1)).toInt
        else 0 := by
    intro v
    rw [drop_ofFn_split, take_ofFn_split]
    by_cases hp : (splitBoolEquiv w pad v).2 = fun _ => false
    · have ha : allFalse (List.ofFn (splitBoolEquiv w pad v).2) = true :=
        (allFalse_ofFn_iff _).mpr hp
      rw [ha]
      simp only [hp, ↓reduceIte]
    · have ha : allFalse (List.ofFn (splitBoolEquiv w pad v).2) = false :=
        Bool.eq_false_iff.mpr fun h => hp ((allFalse_ofFn_iff _).mp h)
      rw [ha]
      simp only [hp, Bool.false_eq_true, ↓reduceIte, LeafSign.toInt]
  simp_rw [h1]
  rw [Fintype.sum_equiv (splitBoolEquiv w pad) _
    (fun p : (Fin w → Bool) × (Fin pad → Bool) =>
      if p.2 = fun _ => false then (leaf (List.ofFn p.1)).toInt else 0) (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Exact gap of `M₁.add M₂`: `(M₁.add M₂).gap x = M₁.gap x + M₂.gap x`. -/
theorem SignedNTM.gap_add (M₁ M₂ : SignedNTM) (x : Word) :
    (M₁.add M₂).gap x = M₁.gap x + M₂.gap x := by
  let m := max (M₁.wLen x.length) (M₂.wLen x.length)
  change (∑ w : Fin (m + 1) → Bool, ((M₁.add M₂).leaf x (List.ofFn w)).toInt) = M₁.gap x + M₂.gap x
  rw [Fintype.sum_equiv (headTailBoolEquiv m) _
    (fun p : Bool × (Fin m → Bool) =>
      (match p.1 :: List.ofFn p.2 with
        | false :: rest =>
            if allFalse (rest.drop (M₁.wLen x.length)) then
              M₁.leaf x (rest.take (M₁.wLen x.length))
            else .neutral
        | true :: rest =>
            if allFalse (rest.drop (M₂.wLen x.length)) then
              M₂.leaf x (rest.take (M₂.wLen x.length))
            else .neutral
        | [] => .neutral).toInt)
    (fun v => by rw [ofFn_succ_eq]; rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have hle1 : M₁.wLen x.length ≤ m := le_max_left _ _
  have hle2 : M₂.wLen x.length ≤ m := le_max_right _ _
  have hm1 : M₁.wLen x.length + (m - M₁.wLen x.length) = m := Nat.add_sub_of_le hle1
  have hm2 : M₂.wLen x.length + (m - M₂.wLen x.length) = m := Nat.add_sub_of_le hle2
  have hSum1 : (∑ v : Fin m → Bool,
      (if allFalse ((List.ofFn v).drop (M₁.wLen x.length)) then
          M₁.leaf x ((List.ofFn v).take (M₁.wLen x.length))
        else .neutral).toInt) = M₁.gap x := by
    let e : (Fin m → Bool) ≃ (Fin (M₁.wLen x.length + (m - M₁.wLen x.length)) → Bool) :=
      Equiv.arrowCongr (finCongr hm1.symm) (Equiv.refl Bool)
    rw [Fintype.sum_equiv e _ (fun v =>
      (if allFalse ((List.ofFn v).drop (M₁.wLen x.length)) then
          M₁.leaf x ((List.ofFn v).take (M₁.wLen x.length))
        else .neutral).toInt)]
    · exact sum_padded_leaf (M₁.leaf x) (M₁.wLen x.length) (m - M₁.wLen x.length)
    · intro v
      have hOf : List.ofFn (e v) = List.ofFn v := by
        apply List.ext_getElem
        · simp [hm1]
        · intro i h1 h2
          simp [e]
      rw [hOf]
  have hSum2 : (∑ v : Fin m → Bool,
      (if allFalse ((List.ofFn v).drop (M₂.wLen x.length)) then
          M₂.leaf x ((List.ofFn v).take (M₂.wLen x.length))
        else .neutral).toInt) = M₂.gap x := by
    let e : (Fin m → Bool) ≃ (Fin (M₂.wLen x.length + (m - M₂.wLen x.length)) → Bool) :=
      Equiv.arrowCongr (finCongr hm2.symm) (Equiv.refl Bool)
    rw [Fintype.sum_equiv e _ (fun v =>
      (if allFalse ((List.ofFn v).drop (M₂.wLen x.length)) then
          M₂.leaf x ((List.ofFn v).take (M₂.wLen x.length))
        else .neutral).toInt)]
    · exact sum_padded_leaf (M₂.leaf x) (M₂.wLen x.length) (m - M₂.wLen x.length)
    · intro v
      have hOf : List.ofFn (e v) = List.ofFn v := by
        apply List.ext_getElem
        · simp [hm2]
        · intro i h1 h2
          simp [e]
      rw [hOf]
  dsimp only
  rw [hSum2, hSum1, add_comm]

/-- Subtraction machine `M₁ - M₂ := M₁ + (-M₂)`. -/
def SignedNTM.sub (M₁ M₂ : SignedNTM) : SignedNTM :=
  M₁.add M₂.neg

/-- Exact gap of `M₁.sub M₂`. -/
theorem SignedNTM.gap_sub (M₁ M₂ : SignedNTM) (x : Word) :
    (M₁.sub M₂).gap x = M₁.gap x - M₂.gap x := by
  rw [SignedNTM.sub, SignedNTM.gap_add, SignedNTM.gap_neg, sub_eq_add_neg]

/-- Product machine `M₁ * M₂` concatenating independent witness blocks and multiplying leaf
signs. -/
def SignedNTM.mul (M₁ M₂ : SignedNTM) : SignedNTM where
  wLen := fun n => M₁.wLen n + M₂.wLen n
  wLen_poly := polyBound_add M₁.wLen_poly M₂.wLen_poly
  leaf := fun x w =>
    (M₁.leaf x (w.take (M₁.wLen x.length))).mul (M₂.leaf x (w.drop (M₁.wLen x.length)))

/-- Exact gap of `M₁.mul M₂`: `(M₁.mul M₂).gap x = M₁.gap x * M₂.gap x`. -/
theorem SignedNTM.gap_mul (M₁ M₂ : SignedNTM) (x : Word) :
    (M₁.mul M₂).gap x = M₁.gap x * M₂.gap x := by
  unfold SignedNTM.gap SignedNTM.mul
  dsimp only
  simp_rw [LeafSign.toInt_mul, take_ofFn_split, drop_ofFn_split]
  rw [Fintype.sum_equiv (splitBoolEquiv (M₁.wLen x.length) (M₂.wLen x.length)) _
    (fun p : (Fin (M₁.wLen x.length) → Bool) × (Fin (M₂.wLen x.length) → Bool) =>
      (M₁.leaf x (List.ofFn p.1)).toInt * (M₂.leaf x (List.ofFn p.2)).toInt) (fun _ => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Exponential-sum machine over `q(|x|)`-bit nondeterministic choices `u` summed against an
inner `w(|x|)`-bit signed leaf family `leaf x u v`. -/
def SignedNTM.polySum (q w : ℕ → ℕ) (hq : PolyBound q) (hw : PolyBound w)
    (leaf : Word → Word → Word → LeafSign) : SignedNTM where
  wLen := fun n => q n + w n
  wLen_poly := polyBound_add hq hw
  leaf := fun x ww => leaf x (ww.take (q x.length)) (ww.drop (q x.length))

/-- Exact gap of `SignedNTM.polySum`. -/
theorem SignedNTM.gap_polySum (q w : ℕ → ℕ) (hq : PolyBound q) (hw : PolyBound w)
    (leaf : Word → Word → Word → LeafSign) (x : Word) :
    (SignedNTM.polySum q w hq hw leaf).gap x =
      ∑ u : Fin (q x.length) → Bool,
        ∑ v : Fin (w x.length) → Bool, (leaf x (List.ofFn u) (List.ofFn v)).toInt := by
  unfold SignedNTM.gap SignedNTM.polySum
  dsimp only
  simp_rw [take_ofFn_split, drop_ofFn_split]
  rw [Fintype.sum_equiv (splitBoolEquiv (q x.length) (w x.length)) _
    (fun p : (Fin (q x.length) → Bool) × (Fin (w x.length) → Bool) =>
      (leaf x (List.ofFn p.1) (List.ofFn p.2)).toInt) (fun _ => rfl)]
  exact Fintype.sum_prod_type _

/-- Equivalence splitting `Fin (k * w) → Bool` into `k` independent `w`-bit blocks. -/
def chunkBoolEquiv (k w : ℕ) : (Fin (k * w) → Bool) ≃ (Fin k → Fin w → Bool) where
  toFun v i j := v (finProdFinEquiv (i, j))
  invFun f idx := f (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2
  left_inv v := by
    funext idx
    exact congrArg v (finProdFinEquiv.apply_symm_apply idx)
  right_inv f := by
    funext i j
    simp

/-- Extracting chunk `i` of length `w` from `List.ofFn v` matches `chunkBoolEquiv`. -/
theorem chunk_ofFn_eq {k w : ℕ} (v : Fin (k * w) → Bool) (i : Fin k) :
    ((List.ofFn v).drop (i.val * w)).take w = List.ofFn (chunkBoolEquiv k w v i) := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn]
    have hle : w ≤ k * w - i.val * w := by
      have h1 : (i.val + 1) * w ≤ k * w := Nat.mul_le_mul_right w i.isLt
      have h2 : (i.val + 1) * w = i.val * w + w := by ring
      omega
    exact Nat.min_eq_left hle
  · intro j h1 h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn, chunkBoolEquiv,
      Equiv.coe_fn_mk]
    congr 1
    ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    ring

/-- Polynomial-length product machine multiplying `k(|x|)` independent `w(|x|)`-bit signed
factors `leaf x i u`. -/
def SignedNTM.polyProd (k w : ℕ → ℕ) (hk : PolyBound k) (hw : PolyBound w)
    (leaf : Word → ℕ → Word → LeafSign) : SignedNTM where
  wLen := fun n => k n * w n
  wLen_poly := polyBound_mul hk hw
  leaf := fun x ww =>
    LeafSign.listProd <|
      (List.finRange (k x.length)).map fun i =>
        leaf x i.val ((ww.drop (i.val * w x.length)).take (w x.length))

/-- Exact gap of `SignedNTM.polyProd`:
`(polyProd k w leaf).gap x = ∏ i : Fin (k |x|), ∑ u, (leaf x i u).toInt`. -/
theorem SignedNTM.gap_polyProd (k w : ℕ → ℕ) (hk : PolyBound k) (hw : PolyBound w)
    (leaf : Word → ℕ → Word → LeafSign) (x : Word) :
    (SignedNTM.polyProd k w hk hw leaf).gap x =
      ∏ i : Fin (k x.length),
        ∑ u : Fin (w x.length) → Bool, (leaf x i.val (List.ofFn u)).toInt := by
  unfold SignedNTM.gap SignedNTM.polyProd
  dsimp only
  have hMap : ∀ v : Fin (k x.length * w x.length) → Bool,
      ((List.finRange (k x.length)).map fun i =>
        leaf x i.val (((List.ofFn v).drop (i.val * w x.length)).take (w x.length))) =
      List.ofFn (fun i : Fin (k x.length) =>
        leaf x i.val (List.ofFn (chunkBoolEquiv (k x.length) (w x.length) v i))) := by
    intro v
    symm
    rw [List.ofFn_eq_map]
    refine List.map_congr_left fun i _ => ?_
    rw [chunk_ofFn_eq]
  simp_rw [hMap, LeafSign.toInt_ofFn_listProd]
  rw [Fintype.sum_equiv (chunkBoolEquiv (k x.length) (w x.length)) _
    (fun f : Fin (k x.length) → Fin (w x.length) → Bool =>
      ∏ i : Fin (k x.length), (leaf x i.val (List.ofFn (f i))).toInt) (fun _ => rfl)]
  exact (Fintype.prod_sum
    (fun (i : Fin (k x.length)) (u : Fin (w x.length) → Bool) =>
      (leaf x i.val (List.ofFn u)).toInt)).symm

/-- Little-endian binary value of a bitstring `w : Word`. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat (List.ofFn v) < 2 ^ m` for every `m`-bit vector `v`. -/
theorem bitsToNat_ofFn_lt {m : ℕ} (v : Fin m → Bool) : bitsToNat (List.ofFn v) < 2 ^ m := by
  induction m with
  | zero => simp [bitsToNat]
  | succ m ih =>
      rw [ofFn_succ_eq, bitsToNat, pow_succ']
      have := ih (fun i => v i.succ)
      cases h0 : v 0
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]; omega

/-- Little-endian binary encoding of a natural number into `m` bits. -/
def natToBits : (m : ℕ) → ℕ → (Fin m → Bool)
  | 0, _ => Fin.elim0
  | m + 1, k => Fin.cons (k % 2 == 1) (natToBits m (k / 2))

/-- `bitsToNat (List.ofFn (natToBits m k)) = k` for all `k < 2 ^ m`. -/
theorem bitsToNat_natToBits {m k : ℕ} (hk : k < 2 ^ m) :
    bitsToNat (List.ofFn (natToBits m k)) = k := by
  induction m generalizing k with
  | zero =>
      simp only [pow_zero] at hk
      simp [bitsToNat, Nat.lt_one_iff.mp hk]
  | succ m ih =>
      rw [natToBits, ofFn_succ_eq, bitsToNat]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hdiv : k / 2 < 2 ^ m := by
        rw [pow_succ'] at hk; omega
      rw [ih hdiv]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega

/-- `natToBits m` is a left inverse to `bitsToNat ∘ List.ofFn`. -/
theorem natToBits_bitsToNat {m : ℕ} (v : Fin m → Bool) :
    natToBits m (bitsToNat (List.ofFn v)) = v := by
  induction m with
  | zero =>
      funext i; exact Fin.elim0 i
  | succ m ih =>
      rw [ofFn_succ_eq, bitsToNat, natToBits]
      have hMod : ((if v 0 then 1 else 0) + 2 * bitsToNat (List.ofFn fun i => v i.succ)) % 2 =
          if v 0 then 1 else 0 := by
        cases h0 : v 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
      have hDiv : ((if v 0 then 1 else 0) + 2 * bitsToNat (List.ofFn fun i => v i.succ)) / 2 =
          bitsToNat (List.ofFn fun i => v i.succ) := by
        cases h0 : v 0
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]; omega
      rw [hMod, hDiv, ih]
      funext i
      refine Fin.cases ?_ ?_ i
      · cases hv : v 0 <;> simp
      · intro j; rfl

/-- Bijection between `m`-bit vectors and `Fin (2 ^ m)` via `bitsToNat`. -/
def bitsEquivFin (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) where
  toFun v := ⟨bitsToNat (List.ofFn v), bitsToNat_ofFn_lt v⟩
  invFun k := natToBits m k.val
  left_inv v := natToBits_bitsToNat v
  right_inv k := Fin.ext (bitsToNat_natToBits k.isLt)

/-- Nonnegative `FP`-scalar machine accepting exactly `c x` witnesses out of `2 ^ b(|x|)`. -/
def SignedNTM.natScalar (c : Word → ℕ) (b : ℕ → ℕ) (hb : PolyBound b) : SignedNTM where
  wLen := b
  wLen_poly := hb
  leaf := fun x w => if bitsToNat w < c x then .accept else .neutral

/-- Exact gap of `SignedNTM.natScalar`: whenever `c x ≤ 2 ^ b(|x|)`, the gap equals `(c x : ℤ)`. -/
theorem SignedNTM.gap_natScalar (c : Word → ℕ) (b : ℕ → ℕ) (hb : PolyBound b) (x : Word)
    (hc : c x ≤ 2 ^ b x.length) :
    (SignedNTM.natScalar c b hb).gap x = (c x : ℤ) := by
  unfold SignedNTM.gap SignedNTM.natScalar
  dsimp only
  change (∑ v : Fin (b x.length) → Bool,
      (if (bitsEquivFin (b x.length) v).val < c x then LeafSign.accept else .neutral).toInt) = _
  rw [Fintype.sum_equiv (bitsEquivFin (b x.length)) _
    (fun k : Fin (2 ^ b x.length) => (if k.val < c x then LeafSign.accept else .neutral).toInt)
    (fun _ => rfl)]
  have hterm : ∀ k : Fin (2 ^ b x.length),
      (if k.val < c x then LeafSign.accept else .neutral).toInt =
        if k.val < c x then (1 : ℤ) else 0 := fun k => by
    split_ifs <;> rfl
  simp_rw [hterm, Finset.sum_boole]
  congr 1
  have hCard : (Finset.univ.filter (fun k : Fin (2 ^ b x.length) => k.val < c x)).card = c x := by
    trans (Finset.range (c x)).card
    · refine Finset.card_bij (fun (k : Fin (2 ^ b x.length)) _ => k.val) ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      · intro k₁ _ k₂ _ hEq
        exact Fin.ext hEq
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨⟨j, lt_of_lt_of_le hj hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · exact Finset.card_range (c x)
  rw [hCard]

/-! ### Adaptive Oracle Query Trees and Polynomial-Time Leaf Basis -/

/-- Causal adaptive oracle query tree of depth at most `k`, where internal nodes query a word
`q : Word` and branch on the Boolean oracle answer `A q`, and leaves output a `LeafSign`. -/
inductive OracleQueryTree : ℕ → Type where
  | leaf {k : ℕ} (s : LeafSign) : OracleQueryTree k
  | branch {k : ℕ} (q : Word) (onFalse onTrue : OracleQueryTree k) : OracleQueryTree (k + 1)

/-- Evaluate an adaptive `OracleQueryTree` against an oracle `A : Word → Bool`. -/
def OracleQueryTree.eval (A : Word → Bool) : {k : ℕ} → OracleQueryTree k → LeafSign
  | _, .leaf s => s
  | _, .branch q onFalse onTrue =>
      if A q then onTrue.eval A else onFalse.eval A

/-- Predicate asserting that every query issued anywhere in the tree has bit-length `≤ m`. -/
def OracleQueryTree.QueriesBounded (m : ℕ) : {k : ℕ} → OracleQueryTree k → Prop
  | _, .leaf _ => True
  | _, .branch q onFalse onTrue =>
      q.length ≤ m ∧ onFalse.QueriesBounded m ∧ onTrue.QueriesBounded m

/-- Concrete adaptive oracle signed-branch machine `N^A` with polynomial witness length `wLen`,
polynomial query-depth bound `qLen`, and polynomial query-length bound `mLen`. -/
structure OracleSignedNTM where
  -- Nondeterministic witness length.
  wLen : ℕ → ℕ
  -- Polynomial bound on witness length.
  wLen_poly : PolyBound wLen
  -- Maximum adaptive query depth per path.
  qLen : ℕ → ℕ
  -- Polynomial bound on adaptive query depth.
  qLen_poly : PolyBound qLen
  -- Maximum query bit-length per path.
  mLen : ℕ → ℕ
  -- Polynomial bound on query bit-length.
  mLen_poly : PolyBound mLen
  -- Adaptive oracle query tree executed on input `x` and witness `w`.
  tree : (x : Word) → Word → OracleQueryTree (qLen x.length)
  -- Every query in `tree x w` has length at most `mLen x.length`.
  queries_bounded : ∀ x w, (tree x w).QueriesBounded (mLen x.length)

/-- Exact gap of an `OracleSignedNTM` `N` relative to oracle `A : Word → Bool`. -/
def OracleSignedNTM.gap (N : OracleSignedNTM) (A : Word → Bool) (x : Word) : ℤ :=
  ∑ w : Fin (N.wLen x.length) → Bool, ((N.tree x (List.ofFn w)).eval A).toInt

/-- Lift an oracle-free `SignedNTM` to a zero-query `OracleSignedNTM`. -/
def SignedNTM.toOracle (M : SignedNTM) : OracleSignedNTM where
  wLen := M.wLen
  wLen_poly := M.wLen_poly
  qLen := fun _ => 0
  qLen_poly := polyBound_const 0
  mLen := fun _ => 0
  mLen_poly := polyBound_const 0
  tree := fun x w => .leaf (M.leaf x w)
  queries_bounded := fun _ _ => trivial

/-- Lifting a `SignedNTM` to a zero-query `OracleSignedNTM` preserves its gap for every oracle. -/
@[simp]
theorem SignedNTM.toOracle_gap (M : SignedNTM) (A : Word → Bool) (x : Word) :
    M.toOracle.gap A x = M.gap x := rfl

/-- Polynomial-time leaf-basis closure structure certifying which `SignedNTM`s, `OracleSignedNTM`s,
and nonnegative integer length functions belong to the base polynomial-time computational model.

All Köbler–Schöning–Torán (1992) algebraic and lowness theorems are proved parametrically for any
`GapPBasis`, cleanly separating the concrete combinatorial witness-length and signed-sum proofs
from any particular Turing-machine instruction set. -/
structure GapPBasis where
  -- Predicate certifying that a `SignedNTM`'s leaf function is polynomial-time computable.
  PolySigned : SignedNTM → Prop
  -- Predicate certifying that an `OracleSignedNTM`'s tree transition is polynomial-time
  -- computable.
  PolyOracle : OracleSignedNTM → Prop
  -- Predicate certifying that a length-only target `h : ℕ → ℕ` is `FP`-computable with
  -- polynomial bit-length bound.
  PolyTarget : (ℕ → ℕ) → Prop
  -- Every `PolyTarget` has a polynomial bit-length upper bound.
  polyTarget_bound : ∀ {h : ℕ → ℕ}, PolyTarget h →
    ∃ b : ℕ → ℕ, PolyBound b ∧ ∀ ℓ : ℕ, h ℓ ≤ 2 ^ b ℓ
  -- Constant `0` signed machine is polynomial-time.
  poly_zero : PolySigned SignedNTM.zero
  -- Constant `1` signed machine is polynomial-time.
  poly_one : PolySigned SignedNTM.one
  -- Constant target `1` is a `PolyTarget`.
  polyTarget_one : PolyTarget (fun _ => 1)
  -- Product of two `PolyTarget`s is a `PolyTarget`.
  polyTarget_mul : ∀ {h₁ h₂ : ℕ → ℕ}, PolyTarget h₁ → PolyTarget h₂ →
    PolyTarget (fun ℓ => h₁ ℓ * h₂ ℓ)
  -- Cumulative target power `n ↦ (∏_{ℓ ≤ m(n)} h ℓ) ^ q(n)` is a `PolyTarget` for polynomial
  -- `m, q`.
  polyTarget_uniform_pow : ∀ {h m q : ℕ → ℕ}, PolyTarget h → PolyBound m → PolyBound q →
    PolyTarget (fun n => (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ^ q n)
  -- Closure of `PolySigned` under negation.
  poly_neg : ∀ {M : SignedNTM}, PolySigned M → PolySigned M.neg
  -- Closure of `PolySigned` under addition.
  poly_add : ∀ {M₁ M₂ : SignedNTM}, PolySigned M₁ → PolySigned M₂ → PolySigned (M₁.add M₂)
  -- Closure of `PolySigned` under multiplication.
  poly_mul : ∀ {M₁ M₂ : SignedNTM}, PolySigned M₁ → PolySigned M₂ → PolySigned (M₁.mul M₂)
  -- Embedding of oracle-free polynomial-time machines as zero-query oracle machines.
  poly_toOracle : ∀ {M : SignedNTM}, PolySigned M → PolyOracle M.toOracle
  -- Any `PolyTarget h` is computable as a length-only `GapP` function `x ↦ (h x.length : ℤ)`.
  polyTarget_inGapP : ∀ {h : ℕ → ℕ}, PolyTarget h →
    ∃ M : SignedNTM, PolySigned M ∧ ∀ x : Word, M.gap x = (h x.length : ℤ)
  -- Closure under compiling a polynomial-time `OracleSignedNTM` with a `PolySigned` `LWPP`
  -- oracle witness into an oracle-free `SignedNTM`.
  poly_oracle_elim : ∀ (N : OracleSignedNTM) (F : SignedNTM) (h : ℕ → ℕ),
    PolyOracle N → PolySigned F → PolyTarget h →
    ∀ M_sim : SignedNTM,
      (∀ x A, (∀ y, y.length ≤ N.mLen x.length → F.gap y = if A y then (h y.length : ℤ) else 0) →
        M_sim.gap x =
          ((∏ ℓ ∈ Finset.range (N.mLen x.length + 1), h ℓ) ^ N.qLen x.length : ℤ) * N.gap A x) →
      PolySigned M_sim

/-- Canonical inhabited combinatorial witness-length instance of `GapPBasis`, confirming
consistency of all closure fields. -/
def combinatorialGapPBasis : GapPBasis where
  PolySigned := fun _ => True
  PolyOracle := fun _ => True
  PolyTarget := fun h => ∃ b : ℕ → ℕ, PolyBound b ∧ ∀ ℓ : ℕ, h ℓ ≤ 2 ^ b ℓ
  polyTarget_bound := fun hh => hh
  poly_zero := trivial
  poly_one := trivial
  polyTarget_one := ⟨fun _ => 0, polyBound_const 0, fun _ => by simp⟩
  polyTarget_mul := by
    rintro h₁ h₂ ⟨b₁, hb₁, hle₁⟩ ⟨b₂, hb₂, hle₂⟩
    refine ⟨fun ℓ => b₁ ℓ + b₂ ℓ, polyBound_add hb₁ hb₂, fun ℓ => ?_⟩
    rw [pow_add]
    exact Nat.mul_le_mul (hle₁ ℓ) (hle₂ ℓ)
  polyTarget_uniform_pow := by
    rintro h m q ⟨b, hb, hle⟩ hm hq
    obtain ⟨r, hrPoly, _, hrBound⟩ := polyBound_comp_envelope hb hm
    refine ⟨fun n => q n * ((m n + 1) * r n),
      polyBound_mul hq (polyBound_mul (polyBound_add hm (polyBound_const 1)) hrPoly),
      fun n => ?_⟩
    have hProd : (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ≤ 2 ^ ((m n + 1) * r n) := by
      calc
        ∏ ℓ ∈ Finset.range (m n + 1), h ℓ
            ≤ ∏ _ℓ ∈ Finset.range (m n + 1), 2 ^ r n := by
              refine Finset.prod_le_prod (fun ℓ hℓ => ?_)
              have hℓle : ℓ ≤ m n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
              exact le_trans (hle ℓ) (Nat.pow_le_pow_right (by omega) (hrBound n ℓ hℓle))
        _ = (2 ^ r n) ^ (m n + 1) := by simp
        _ = 2 ^ ((m n + 1) * r n) := by rw [← pow_mul, mul_comm]
    calc
      (∏ ℓ ∈ Finset.range (m n + 1), h ℓ) ^ q n
          ≤ (2 ^ ((m n + 1) * r n)) ^ q n := Nat.pow_le_pow_left hProd (q n)
      _ = 2 ^ (q n * ((m n + 1) * r n)) := by rw [← pow_mul, mul_comm]
  poly_neg := fun _ => trivial
  poly_add := fun _ _ => trivial
  poly_mul := fun _ _ => trivial
  poly_toOracle := fun _ => trivial
  polyTarget_inGapP := by
    rintro h ⟨b, hb, hle⟩
    exact ⟨SignedNTM.natScalar (fun x => h x.length) b hb, trivial,
      fun x => SignedNTM.gap_natScalar (fun x => h x.length) b hb x (hle x.length)⟩
  poly_oracle_elim := fun _ _ _ _ _ _ _ _ => trivial

/-- A function `f : Word → ℤ` belongs to `GapP` (relative to `ℬ`) iff it is computed by a
`PolySigned` `SignedNTM`. -/
def InGapP (ℬ : GapPBasis) (f : Word → ℤ) : Prop :=
  ∃ M : SignedNTM, ℬ.PolySigned M ∧ ∀ x : Word, M.gap x = f x

/-- A language `L : Word → Prop` belongs to `P` (zero-witness deterministic `GapP` with `{0, 1}`
output) relative to `ℬ`. -/
def InDetP (ℬ : GapPBasis) (L : Word → Prop) : Prop :=
  ∃ M : SignedNTM, ℬ.PolySigned M ∧ (∀ n, M.wLen n = 0) ∧
    ∀ x : Word, (L x → M.gap x = 1) ∧ (¬ L x → M.gap x = 0)

/-- A language `L : Word → Prop` belongs to `SPP` (Stoic `PP`) iff there is a `GapP` function
taking value `1` on `L` and `0` off `L`. -/
def InSPP (ℬ : GapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP ℬ f ∧ ∀ x : Word, (L x → f x = 1) ∧ (¬ L x → f x = 0)

/-- A language `L : Word → Prop` belongs to `LWPP` (Length-Dependent Weakly `PP`) iff there is a
`GapP` function `f` and a strictly positive length-only `PolyTarget` `h : ℕ → ℕ` such that
`f x = h |x|` when `x ∈ L` and `f x = 0` when `x ∉ L`. -/
def InLWPP (ℬ : GapPBasis) (L : Word → Prop) : Prop :=
  ∃ (f : Word → ℤ) (h : ℕ → ℕ),
    InGapP ℬ f ∧ ℬ.PolyTarget h ∧ (∀ ℓ, 0 < h ℓ) ∧
      ∀ x : Word, (L x → f x = (h x.length : ℤ)) ∧ (¬ L x → f x = 0)

/-- A language `L : Word → Prop` belongs to `PP` iff there is a `GapP` function `f` with
`L x ↔ 0 < f x`. -/
def InPP (ℬ : GapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP ℬ f ∧ ∀ x : Word, L x ↔ 0 < f x

/-- A language `L : Word → Prop` belongs to `C=P` iff there is a `GapP` function `f` with
`L x ↔ f x = 0`. -/
def InCEqP (ℬ : GapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP ℬ f ∧ ∀ x : Word, L x ↔ f x = 0

/-- A language `L : Word → Prop` belongs to `⊕P` (`ParityP`) iff there is a `GapP` function `f`
with `L x ↔ f x % 2 ≠ 0`. -/
def InParityP (ℬ : GapPBasis) (L : Word → Prop) : Prop :=
  ∃ f : Word → ℤ, InGapP ℬ f ∧ ∀ x : Word, L x ↔ f x % 2 ≠ 0

/-! ### Closure Properties of `GapP`, `SPP`, `LWPP`, `PP`, `C=P`, and `⊕P` -/

/-- `GapP` contains the constant `0` function. -/
theorem inGapP_zero (ℬ : GapPBasis) : InGapP ℬ (fun _ => 0) :=
  ⟨SignedNTM.zero, ℬ.poly_zero, SignedNTM.gap_zero⟩

/-- `GapP` contains the constant `1` function. -/
theorem inGapP_one (ℬ : GapPBasis) : InGapP ℬ (fun _ => 1) :=
  ⟨SignedNTM.one, ℬ.poly_one, SignedNTM.gap_one⟩

/-- `GapP` is closed under negation. -/
theorem inGapP_neg {ℬ : GapPBasis} {f : Word → ℤ} (hf : InGapP ℬ f) :
    InGapP ℬ (fun x => -f x) := by
  obtain ⟨M, hM, hEq⟩ := hf
  exact ⟨M.neg, ℬ.poly_neg hM, fun x => by rw [SignedNTM.gap_neg, hEq x]⟩

/-- `GapP` is closed under pointwise addition. -/
theorem inGapP_add {ℬ : GapPBasis} {f g : Word → ℤ} (hf : InGapP ℬ f) (hg : InGapP ℬ g) :
    InGapP ℬ (fun x => f x + g x) := by
  obtain ⟨M₁, hM₁, hEq₁⟩ := hf
  obtain ⟨M₂, hM₂, hEq₂⟩ := hg
  exact ⟨M₁.add M₂, ℬ.poly_add hM₁ hM₂, fun x => by rw [SignedNTM.gap_add, hEq₁ x, hEq₂ x]⟩

/-- `GapP` is closed under pointwise subtraction. -/
theorem inGapP_sub {ℬ : GapPBasis} {f g : Word → ℤ} (hf : InGapP ℬ f) (hg : InGapP ℬ g) :
    InGapP ℬ (fun x => f x - g x) := by
  obtain ⟨M₁, hM₁, hEq₁⟩ := hf
  obtain ⟨M₂, hM₂, hEq₂⟩ := hg
  exact ⟨M₁.sub M₂, ℬ.poly_add hM₁ (ℬ.poly_neg hM₂),
    fun x => by rw [SignedNTM.gap_sub, hEq₁ x, hEq₂ x]⟩

/-- `GapP` is closed under pointwise multiplication. -/
theorem inGapP_mul {ℬ : GapPBasis} {f g : Word → ℤ} (hf : InGapP ℬ f) (hg : InGapP ℬ g) :
    InGapP ℬ (fun x => f x * g x) := by
  obtain ⟨M₁, hM₁, hEq₁⟩ := hf
  obtain ⟨M₂, hM₂, hEq₂⟩ := hg
  exact ⟨M₁.mul M₂, ℬ.poly_mul hM₁ hM₂, fun x => by rw [SignedNTM.gap_mul, hEq₁ x, hEq₂ x]⟩

/-- `P ⊆ SPP`: every zero-witness deterministic `GapP` language lies in `SPP`. -/
theorem inDetP_subset_inSPP {ℬ : GapPBasis} {L : Word → Prop} (hL : InDetP ℬ L) :
    InSPP ℬ L := by
  obtain ⟨M, hM, _, hSpec⟩ := hL
  exact ⟨M.gap, ⟨M, hM, fun _ => rfl⟩, hSpec⟩

/-- `SPP ⊆ LWPP` (via constant target `h ℓ = 1`). -/
theorem inSPP_subset_inLWPP {ℬ : GapPBasis} {L : Word → Prop} (hL : InSPP ℬ L) :
    InLWPP ℬ L := by
  obtain ⟨f, hf, hSpec⟩ := hL
  exact ⟨f, fun _ => 1, hf, ℬ.polyTarget_one, fun _ => Nat.one_pos, hSpec⟩

/-- `LWPP ⊆ PP`: since `h(|x|) > 0`, `L x ↔ 0 < f x`. -/
theorem inLWPP_subset_inPP {ℬ : GapPBasis} {L : Word → Prop} (hL : InLWPP ℬ L) :
    InPP ℬ L := by
  obtain ⟨f, h, hf, _, hpos, hSpec⟩ := hL
  refine ⟨f, hf, fun x => ?_⟩
  by_cases hx : L x
  · have hfx := (hSpec x).1 hx
    have hgt : (0 : ℤ) < (h x.length : ℤ) := Int.natCast_pos.mpr (hpos x.length)
    exact ⟨fun _ => hfx ▸ hgt, fun _ => hx⟩
  · have hfx := (hSpec x).2 hx
    exact ⟨fun h1 => absurd h1 hx, fun hgt => by rw [hfx] at hgt; exact absurd hgt (lt_irrefl 0)⟩

/-- `LWPP` is closed under complement via `h(|x|) - f(x)`. -/
theorem inLWPP_compl {ℬ : GapPBasis} {L : Word → Prop} (hL : InLWPP ℬ L) :
    InLWPP ℬ (fun x => ¬ L x) := by
  obtain ⟨f, h, hf, hT, hpos, hSpec⟩ := hL
  obtain ⟨Mh, hMh, hMhGap⟩ := ℬ.polyTarget_inGapP hT
  refine ⟨fun x => (h x.length : ℤ) - f x, h, inGapP_sub ⟨Mh, hMh, hMhGap⟩ hf, hT, hpos, ?_⟩
  intro x
  dsimp only
  constructor
  · intro hNot
    rw [(hSpec x).2 hNot, sub_zero]
  · intro hNotNot
    have hx : L x := Classical.byContradiction hNotNot
    rw [(hSpec x).1 hx, sub_self]

/-- `SPP` is unconditionally closed under complement via `1 - f(x)`. -/
theorem inSPP_compl {ℬ : GapPBasis} {L : Word → Prop} (hL : InSPP ℬ L) :
    InSPP ℬ (fun x => ¬ L x) := by
  obtain ⟨f, hf, hSpec⟩ := hL
  refine ⟨fun x => 1 - f x, inGapP_sub (inGapP_one ℬ) hf, fun x => ?_⟩
  dsimp only
  constructor
  · intro hNot
    rw [(hSpec x).2 hNot, sub_zero]
  · intro hNotNot
    have hx : L x := Classical.byContradiction hNotNot
    rw [(hSpec x).1 hx, sub_self]

/-- `SPP ⊆ C=P` (via `1 - f(x) = 0 ↔ L x`). -/
theorem inSPP_subset_inCEqP {ℬ : GapPBasis} {L : Word → Prop} (hL : InSPP ℬ L) :
    InCEqP ℬ L := by
  obtain ⟨f, hf, hSpec⟩ := hL
  refine ⟨fun x => 1 - f x, inGapP_sub (inGapP_one ℬ) hf, fun x => ?_⟩
  dsimp only
  by_cases hx : L x
  · rw [(hSpec x).1 hx]; simp [hx]
  · rw [(hSpec x).2 hx]; simp [hx]

/-- `LWPP ⊆ C=P` (via `h(|x|) - f(x) = 0 ↔ L x`). -/
theorem inLWPP_subset_inCEqP {ℬ : GapPBasis} {L : Word → Prop} (hL : InLWPP ℬ L) :
    InCEqP ℬ L := by
  obtain ⟨f, h, hf, hT, hpos, hSpec⟩ := hL
  obtain ⟨Mh, hMh, hMhGap⟩ := ℬ.polyTarget_inGapP hT
  refine ⟨fun x => (h x.length : ℤ) - f x, inGapP_sub ⟨Mh, hMh, hMhGap⟩ hf, fun x => ?_⟩
  dsimp only
  by_cases hx : L x
  · rw [(hSpec x).1 hx]; simp [hx]
  · rw [(hSpec x).2 hx, sub_zero]
    have hne : (h x.length : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (hpos x.length))
    exact ⟨fun h1 => absurd h1 hx, fun h0 => absurd h0 hne⟩

/-- `SPP ⊆ ⊕P` (since `1 % 2 = 1 ≠ 0` and `0 % 2 = 0`). -/
theorem inSPP_subset_inParityP {ℬ : GapPBasis} {L : Word → Prop} (hL : InSPP ℬ L) :
    InParityP ℬ L := by
  obtain ⟨f, hf, hSpec⟩ := hL
  refine ⟨f, hf, fun x => ?_⟩
  by_cases hx : L x
  · rw [(hSpec x).1 hx]; simp [hx]
  · rw [(hSpec x).2 hx]; simp [hx]

/-- `SPP ⊆ PP`. -/
theorem inSPP_subset_inPP {ℬ : GapPBasis} {L : Word → Prop} (hL : InSPP ℬ L) :
    InPP ℬ L :=
  inLWPP_subset_inPP (inSPP_subset_inLWPP hL)

end PNP.KST92

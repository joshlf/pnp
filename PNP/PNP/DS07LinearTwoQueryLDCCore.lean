/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dvir–Shpilka (2007): 2-Query Linear Locally Decodable Codes & Exponential Length Bound

This module formalizes the coding-theoretic foundation of Zeev Dvir and Amir Shpilka,
*Locally Decodable Codes with Two Queries and Polynomial Identity Testing for Depth 3 Circuits*,
*SIAM Journal on Computing* **36**(5):1404–1434 (January 2007), `doi:10.1137/05063605x`
(preliminary version in *STOC '05*, pp. 592–601, `doi:10.1145/1060590.1060678`),
specifically the exponential length lower bound for 2-query linear locally decodable codes
(`2`-LDCs) over an arbitrary field `𝔽`.

## Mathematical Architecture

1. **Concrete 2-Query Linear LDCs (`LinearTwoLDC`, Section 1):**
   A `LinearTwoLDC 𝔽 n m` consists of `m` encoding vectors `v : Fin m → (Fin n → 𝔽)` together with,
   for every message coordinate `i : Fin n`, a matching `matching i : Finset (Fin m × Fin m)` of
   vertex-disjoint pairs `(a, b)` (`a ≠ b`) such that the `i`-th standard basis vector `e_i` lies
   in `span {v a, v b}` (`∃ α β : 𝔽, α • v a + β • v b = Pi.single i 1`). We also define the
   abstract **generalized `2`-query span matching system (`GenTwoSpanSystem`)** over an arbitrary
   vector space `V` with `r` linearly independent target vectors `target : Fin r → V`, which is
   the exact interface invoked by the `ΣΠΣ(3)` and `ΣΠΣ(k)` rank-bound reductions in
   `PNP.DS07Depth3RankBoundCore`.

2. **Projective-Quotient Potential Proof (Sections 2–4):**
   Over **any** field `𝔽` (arbitrary characteristic, finite or infinite; no Fourier analysis and no
   quantum information theory), we track the evolving subspace `prefixSpan S t := span {target j | j < t}`
   and the projective-line equivalence relation
   `ProjRel S t u w := ∃ c : 𝔽, c ≠ 0 ∧ S.vec w - c • S.vec u ∈ prefixSpan S t`:
   - `ProjRel S t` is a monotone equivalence relation whose classes `projClass S t u` satisfy
     `1 ≤ |projClass S t u| ≤ m` and `projClass S t u ⊆ projClass S (t + 1) u`.
   - At step `t : Fin r`, no edge `(a, b) ∈ S.matching t` can connect two dead vertices
     (`S.vec a, S.vec b ∈ prefixSpan S t`), because `S.target t ∉ prefixSpan S t`.
   - Every edge `(a, b) ∈ S.matching t` therefore charges at least one endpoint `u ∈ {a, b}` to
     either **die at step `t`** (entering `prefixSpan S (t + 1)` for the first time, at most once
     per vertex) or **double its projective class size** (`2 * |projClass S t u| ≤ |projClass S (t + 1) u|`,
     at most `Nat.log 2 m` times per vertex).
   - Because `S.matching t` is a vertex-disjoint matching, distinct edges charge distinct endpoints,
     yielding the sharp integer double-counting bound
     `∑ t : Fin r, (S.matching t).card ≤ m * (Nat.log 2 m + 1)` (`ds07_gen_two_span_edge_bound`).
   - For any rational matching density `p / q` (`p * m ≤ q * |matching t|`), canceling `m > 0`
     gives `p * r ≤ q * (Nat.log 2 m + 1)` and the exponential length lower bound
     `2 ^ ((p * r + q - 1) / q - 1) ≤ m` (`ds07_gen_two_span_exp_lb`, `ds07_two_query_ldc_exp_lb`).
-/

set_option autoImplicit false

namespace PNP.DS07LinearTwoQueryLDCCore

open Finset Submodule

/-! ## Section 1: Generalized 2-Query Span Systems and Linear 2-LDCs -/

/-- A set of pairs `M : Finset (Fin m × Fin m)` is a **matching** if every edge connects distinct
vertices and no vertex appears as an endpoint of two distinct edges (in either slot). -/
def IsMatching {m : ℕ} (M : Finset (Fin m × Fin m)) : Prop :=
  (∀ e ∈ M, e.1 ≠ e.2) ∧
  (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

/-- Abstract **2-query linear span matching system** over an arbitrary field `𝔽` and `𝔽`-vector
space `V`: `m` query vectors `vec : Fin m → V`, `r` linearly independent target vectors
`target : Fin r → V`, and for each `t : Fin r` a matching `matching t` of pairs `(a, b)` such that
`target t ∈ span 𝔽 {vec a, vec b}`. -/
structure GenTwoSpanSystem (𝔽 : Type*) [Field 𝔽] (V : Type*) [AddCommGroup V] [Module 𝔽 V]
    (r m : ℕ) where
  -- The `m` codeword/query vectors in `V`.
  vec : Fin m → V
  -- The `r` linearly independent target vectors to be recovered.
  target : Fin r → V
  -- Linear independence of the `r` target vectors.
  target_indep : LinearIndependent 𝔽 target
  -- For each target `t`, a matching of 2-query recovery pairs `(a, b)`.
  matching : Fin r → Finset (Fin m × Fin m)
  -- Every `matching t` is a genuine vertex-disjoint matching.
  isMatching : ∀ t : Fin r, IsMatching (matching t)
  -- Every edge `(a, b) ∈ matching t` linearly spans `target t`.
  edge_spans : ∀ t : Fin r, ∀ e ∈ matching t,
    ∃ α β : 𝔽, α • vec e.1 + β • vec e.2 = target t

/-- Concrete **2-query linear Locally Decodable Code (`LinearTwoLDC`)** of message dimension `n`
and codeword length `m` over a field `𝔽`: `m` encoding vectors in `𝔽^n` with a vertex-disjoint
2-query recovery matching `matching i` for every standard basis coordinate `e_i`. -/
structure LinearTwoLDC (𝔽 : Type*) [Field 𝔽] (n m : ℕ) where
  -- The `m` encoding vectors (rows of the generator matrix) in `𝔽^n`.
  vec : Fin m → (Fin n → 𝔽)
  -- For each message coordinate `i : Fin n`, a matching of 2-query decoding pairs.
  matching : Fin n → Finset (Fin m × Fin m)
  -- Every `matching i` is a genuine vertex-disjoint matching.
  isMatching : ∀ i : Fin n, IsMatching (matching i)
  -- Every pair `(a, b) ∈ matching i` recovers the `i`-th standard basis vector `e_i`.
  edge_spans : ∀ i : Fin n, ∀ e ∈ matching i,
    ∃ α β : 𝔽, α • vec e.1 + β • vec e.2 = Pi.single i (1 : 𝔽)

/-- Every `LinearTwoLDC 𝔽 n m` is a `GenTwoSpanSystem 𝔽 (Fin n → 𝔽) n m` targeting the standard
basis `Pi.single i 1`. -/
def LinearTwoLDC.toGenTwoSpanSystem {𝔽 : Type*} [Field 𝔽] {n m : ℕ}
    (C : LinearTwoLDC 𝔽 n m) : GenTwoSpanSystem 𝔽 (Fin n → 𝔽) n m where
  vec := C.vec
  target := fun i => Pi.single i (1 : 𝔽)
  target_indep := by
    have h := (Pi.basisFun 𝔽 (Fin n)).linearIndependent
    convert h using 1
    ext i j
    simp [Pi.basisFun_apply]
  matching := C.matching
  isMatching := C.isMatching
  edge_spans := C.edge_spans

/-- A `LinearTwoLDC` has rational matching density at least `p / q` (encoded cleanly in `ℕ` as
`p * m ≤ q * |matching i|` with `0 < q`) for every coordinate `i : Fin n`. -/
def LinearTwoLDC.HasDensity {𝔽 : Type*} [Field 𝔽] {n m : ℕ}
    (C : LinearTwoLDC 𝔽 n m) (p q : ℕ) : Prop :=
  0 < q ∧ ∀ i : Fin n, p * m ≤ q * (C.matching i).card

/-- A `GenTwoSpanSystem` has rational matching density at least `p / q` (`p * m ≤ q * |matching t|`
for every target `t : Fin r`). -/
def GenTwoSpanSystem.HasDensity {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {r m : ℕ} (S : GenTwoSpanSystem 𝔽 V r m) (p q : ℕ) : Prop :=
  0 < q ∧ ∀ t : Fin r, p * m ≤ q * (S.matching t).card

/-! ## Section 2: Prefix Subspaces, Alive/Dead Vertices, and Projective Equivalence Classes -/

section PotentialProof

variable {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {r m : ℕ} (S : GenTwoSpanSystem 𝔽 V r m)

/-- The prefix subspace `W_t := span {target j | j < t}` for `0 ≤ t ≤ r`. -/
noncomputable def prefixSpan (t : ℕ) : Submodule 𝔽 V :=
  Submodule.span 𝔽 { v : V | ∃ j : Fin r, j.1 < t ∧ S.target j = v }

/-- Prefix subspaces are monotone in `t`: `prefixSpan S t ≤ prefixSpan S (t + 1)`. -/
theorem prefixSpan_mono (t : ℕ) : prefixSpan S t ≤ prefixSpan S (t + 1) := by
  apply Submodule.span_mono
  intro v ⟨j, hj, hEq⟩
  exact ⟨j, Nat.lt_succ_of_lt hj, hEq⟩

/-- The `t`-th target vector belongs to `prefixSpan S (t.1 + 1)`. -/
theorem target_mem_prefixSpan_succ (t : Fin r) : S.target t ∈ prefixSpan S (t.1 + 1) :=
  Submodule.subset_span ⟨t, Nat.lt_succ_self t.1, rfl⟩

/-- By linear independence of `S.target`, `S.target t ∉ prefixSpan S t.1`. -/
theorem target_not_mem_prefixSpan (t : Fin r) : S.target t ∉ prefixSpan S t.1 := by
  intro hmem
  have hsub : prefixSpan S t.1 ≤
      Submodule.span 𝔽 (S.target '' { j : Fin r | j ≠ t }) := by
    apply Submodule.span_mono
    rintro v ⟨j, hj, rfl⟩
    exact ⟨j, fun hjt => by subst hjt; exact Nat.lt_irrefl _ hj, rfl⟩
  have hmem' : S.target t ∈ Submodule.span 𝔽 (S.target '' { j : Fin r | j ≠ t }) := hsub hmem
  exact S.target_indep.notMem_span_image (by simp : t ∉ { j : Fin r | j ≠ t }) hmem'

/-- Adding `S.target t` to `prefixSpan S t.1` yields `prefixSpan S (t.1 + 1)`. -/
theorem prefixSpan_succ_eq_sup (t : Fin r) :
    prefixSpan S (t.1 + 1) = prefixSpan S t.1 ⊔ Submodule.span 𝔽 {S.target t} := by
  apply le_antisymm
  · rw [prefixSpan, Submodule.span_le]
    rintro v ⟨j, hj, rfl⟩
    by_cases hlt : j.1 < t.1
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨j, hlt, rfl⟩)
    · have hEq : j = t := Fin.ext (by omega)
      subst hEq
      exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  · refine sup_le (prefixSpan_mono S t.1) ?_
    rw [Submodule.span_singleton_le_iff_mem]
    exact target_mem_prefixSpan_succ S t

/-- A vertex `u : Fin m` is **dead at step `t`** if `S.vec u ∈ prefixSpan S t`. -/
def IsDead (t : ℕ) (u : Fin m) : Prop :=
  S.vec u ∈ prefixSpan S t

/-- Once a vertex is dead at step `t`, it remains dead at step `t + 1`. -/
theorem isDead_mono {t : ℕ} {u : Fin m} (h : IsDead S t u) : IsDead S (t + 1) u :=
  prefixSpan_mono S t h

/-- General monotonicity of `IsDead` across arbitrary steps `t₁ ≤ t₂`. -/
theorem isDead_mono_le {t₁ t₂ : ℕ} {u : Fin m} (hle : t₁ ≤ t₂) (h : IsDead S t₁ u) :
    IsDead S t₂ u := by
  induction hle with
  | refl => exact h
  | step _ ih => exact isDead_mono S ih

/-- Projective equivalence relation modulo `prefixSpan S t`: vertices `u` and `w` lie on the same
nonzero scalar line modulo `prefixSpan S t`. -/
def ProjRel (t : ℕ) (u w : Fin m) : Prop :=
  ∃ c : 𝔽, c ≠ 0 ∧ S.vec w - c • S.vec u ∈ prefixSpan S t

/-- `ProjRel S t` is reflexive. -/
theorem projRel_refl (t : ℕ) (u : Fin m) : ProjRel S t u u :=
  ⟨1, one_ne_zero, by simp⟩

/-- `ProjRel S t` is symmetric. -/
theorem projRel_symm {t : ℕ} {u w : Fin m} (h : ProjRel S t u w) : ProjRel S t w u := by
  rcases h with ⟨c, hc, hmem⟩
  refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
  have hsmul := (prefixSpan S t).smul_mem (-c⁻¹) hmem
  convert hsmul using 1
  rw [smul_sub, smul_smul, neg_mul, inv_mul_cancel₀ hc, neg_smul, neg_smul, one_smul]
  abel

/-- `ProjRel S t` is transitive. -/
theorem projRel_trans {t : ℕ} {u v w : Fin m} (h₁ : ProjRel S t u v) (h₂ : ProjRel S t v w) :
    ProjRel S t u w := by
  rcases h₁ with ⟨c₁, hc₁, hmem₁⟩
  rcases h₂ with ⟨c₂, hc₂, hmem₂⟩
  refine ⟨c₂ * c₁, mul_ne_zero hc₂ hc₁, ?_⟩
  have hadd := (prefixSpan S t).add_mem hmem₂ ((prefixSpan S t).smul_mem c₂ hmem₁)
  convert hadd using 1
  rw [smul_sub, smul_smul]
  abel

/-- `ProjRel` is monotone in the step index `t`. -/
theorem projRel_mono {t : ℕ} {u w : Fin m} (h : ProjRel S t u w) : ProjRel S (t + 1) u w := by
  rcases h with ⟨c, hc, hmem⟩
  exact ⟨c, hc, prefixSpan_mono S t hmem⟩

/-- The `ProjRel S t` equivalence class of vertex `u : Fin m`. -/
noncomputable def projClass (t : ℕ) (u : Fin m) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun w => ProjRel S t u w)

/-- Membership characterization for `projClass S t u`. -/
theorem mem_projClass_iff (t : ℕ) (u w : Fin m) :
    w ∈ projClass S t u ↔ ProjRel S t u w := by
  classical
  simp [projClass]

/-- Every vertex belongs to its own projective equivalence class. -/
theorem mem_projClass_self (t : ℕ) (u : Fin m) : u ∈ projClass S t u :=
  (mem_projClass_iff S t u u).2 (projRel_refl S t u)

/-- Every projective equivalence class has size at least `1`. -/
theorem card_projClass_pos (t : ℕ) (u : Fin m) : 1 ≤ (projClass S t u).card :=
  Finset.card_pos.2 ⟨u, mem_projClass_self S t u⟩

/-- Projective equivalence classes grow monotonically with `t`. -/
theorem projClass_mono (t : ℕ) (u : Fin m) : projClass S t u ⊆ projClass S (t + 1) u := by
  intro w hw
  rw [mem_projClass_iff] at hw ⊢
  exact projRel_mono S hw

/-- Cardinalities of projective equivalence classes are monotone in `t`. -/
theorem card_projClass_mono (t : ℕ) (u : Fin m) :
    (projClass S t u).card ≤ (projClass S (t + 1) u).card :=
  Finset.card_le_card (projClass_mono S t u)

/-- Equivalent vertices share the same projective class. -/
theorem projClass_eq_of_projRel {t : ℕ} {a b : Fin m} (h : ProjRel S t a b) :
    projClass S t a = projClass S t b := by
  ext w
  simp only [mem_projClass_iff]
  exact ⟨fun haw => projRel_trans S (projRel_symm S h) haw, fun hbw => projRel_trans S h hbw⟩

/-- Non-equivalent vertices have disjoint projective classes. -/
theorem projClass_disjoint_of_not_projRel {t : ℕ} {a b : Fin m} (h : ¬ ProjRel S t a b) :
    Disjoint (projClass S t a) (projClass S t b) := by
  rw [Finset.disjoint_left]
  intro w hwa hwb
  rw [mem_projClass_iff] at hwa hwb
  exact h (projRel_trans S hwa (projRel_symm S hwb))

/-- Merging two distinct projective classes at step `t` into a single class at step `t + 1` forces
the sum of their old sizes to be bounded by the new class size. -/
theorem projClass_merge_card_le {t : ℕ} {a b : Fin m} (hneq : ¬ ProjRel S t a b)
    (heq : ProjRel S (t + 1) a b) :
    (projClass S t a).card + (projClass S t b).card ≤ (projClass S (t + 1) a).card := by
  have hdisj := projClass_disjoint_of_not_projRel S hneq
  have hsub : projClass S t a ∪ projClass S t b ⊆ projClass S (t + 1) a := by
    refine Finset.union_subset (projClass_mono S t a) ?_
    rw [projClass_eq_of_projRel S heq]
    exact projClass_mono S t b
  rw [← Finset.card_union_of_disjoint hdisj]
  exact Finset.card_le_card hsub

/-! ## Section 3: Death and Doubling Events & Per-Edge Charging -/

/-- Vertex `u` **dies at step `t`** if it is alive at `t` and dead at `t + 1`. -/
def Dies (t : Fin r) (u : Fin m) : Prop :=
  ¬ IsDead S t.1 u ∧ IsDead S (t.1 + 1) u

/-- A vertex can die at most once across all `r` steps. -/
theorem dies_unique {t₁ t₂ : Fin r} {u : Fin m} (h₁ : Dies S t₁ u) (h₂ : Dies S t₂ u) :
    t₁ = t₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact h₂.1 (isDead_mono_le S (Nat.succ_le_of_lt hlt) h₁.2)
  · exact h₁.1 (isDead_mono_le S (Nat.succ_le_of_lt hgt) h₂.2)

/-- The number of steps at which a fixed vertex `u` dies is at most `1`. -/
theorem card_dies_le_one (u : Fin m) :
    (by classical exact (Finset.univ.filter (fun t : Fin r => Dies S t u)).card) ≤ 1 := by
  classical
  refine Finset.card_le_one.2 ?_
  intro t₁ ht₁ t₂ ht₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
  exact dies_unique S ht₁ ht₂

/-- Vertex `u` **doubles at step `t`** if its projective class size at least doubles from `t` to
`t + 1`. -/
def Doubles (t : Fin r) (u : Fin m) : Prop :=
  2 * (projClass S t.1 u).card ≤ (projClass S (t.1 + 1) u).card

/-- Induction invariant: `2 ^ (# doublings of u before step k) ≤ |projClass S k u|`. -/
theorem pow_card_doubles_prefix_le (u : Fin m) (k : ℕ) :
    2 ^ (by classical exact
      (Finset.univ.filter (fun t : Fin r => t.1 < k ∧ Doubles S t u)).card) ≤
      (projClass S k u).card := by
  classical
  induction k with
  | zero =>
    have hempty : (Finset.univ.filter (fun t : Fin r => t.1 < 0 ∧ Doubles S t u)) = ∅ := by
      ext t; simp
    rw [hempty, Finset.card_empty, pow_zero]
    exact card_projClass_pos S 0 u
  | succ k ih =>
    by_cases hkr : k < r
    · let t₀ : Fin r := ⟨k, hkr⟩
      by_cases hD : Doubles S t₀ u
      · have hfilt : Finset.univ.filter (fun t : Fin r => t.1 < k + 1 ∧ Doubles S t u) =
            insert t₀ (Finset.univ.filter (fun t : Fin r => t.1 < k ∧ Doubles S t u)) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · rintro ⟨hlt, hdt⟩
            by_cases heq : t.1 = k
            · left; exact Fin.ext heq
            · right; exact ⟨by omega, hdt⟩
          · rintro (rfl | ⟨hlt, hdt⟩)
            · exact ⟨Nat.lt_succ_self k, hD⟩
            · exact ⟨Nat.lt_succ_of_lt hlt, hdt⟩
        have hnotmem : t₀ ∉ Finset.univ.filter (fun t : Fin r => t.1 < k ∧ Doubles S t u) := by
          simp [t₀]
        rw [hfilt, Finset.card_insert_of_notMem hnotmem, pow_succ']
        calc 2 * 2 ^ (Finset.univ.filter (fun t : Fin r => t.1 < k ∧ Doubles S t u)).card
            ≤ 2 * (projClass S k u).card := Nat.mul_le_mul_left 2 ih
          _ ≤ (projClass S (k + 1) u).card := hD
      · have hfilt : Finset.univ.filter (fun t : Fin r => t.1 < k + 1 ∧ Doubles S t u) =
            Finset.univ.filter (fun t : Fin r => t.1 < k ∧ Doubles S t u) := by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hlt, hdt⟩
            refine ⟨?_, hdt⟩
            by_contra hge
            have htk : t.1 = k := by omega
            have heq : t = t₀ := Fin.ext htk
            subst heq
            exact hD hdt
          · rintro ⟨hlt, hdt⟩
            exact ⟨Nat.lt_succ_of_lt hlt, hdt⟩
        rw [hfilt]
        exact le_trans ih (card_projClass_mono S k u)
    · have hfilt : Finset.univ.filter (fun t : Fin r => t.1 < k + 1 ∧ Doubles S t u) =
          Finset.univ.filter (fun t : Fin r => t.1 < k ∧ Doubles S t u) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have ht : t.1 < r := t.2
        constructor
        · rintro ⟨_, hdt⟩; exact ⟨by omega, hdt⟩
        · rintro ⟨hlt, hdt⟩; exact ⟨Nat.lt_succ_of_lt hlt, hdt⟩
      rw [hfilt]
      exact le_trans ih (card_projClass_mono S k u)

/-- A fixed vertex `u` can double its projective class size at most `Nat.log 2 m` times. -/
theorem card_doubles_le_log (u : Fin m) :
    (by classical exact (Finset.univ.filter (fun t : Fin r => Doubles S t u)).card) ≤
      Nat.log 2 m := by
  classical
  have hpow := pow_card_doubles_prefix_le S u r
  have hfilt : Finset.univ.filter (fun t : Fin r => t.1 < r ∧ Doubles S t u) =
      Finset.univ.filter (fun t : Fin r => Doubles S t u) := by
    ext t
    simp
  rw [hfilt] at hpow
  have hle_m : 2 ^ (Finset.univ.filter (fun t : Fin r => Doubles S t u)).card ≤ m :=
    le_trans hpow (by simpa using Finset.card_le_univ (projClass S r u))
  exact Nat.le_log_of_pow_le (by norm_num) hle_m

/-- Vertex `u` is **charged at step `t`** if it either dies or doubles at step `t`. -/
def Charged (t : Fin r) (u : Fin m) : Prop :=
  Dies S t u ∨ Doubles S t u

/-- **Per-Edge Charging Lemma:** Every edge `e = (a, b) ∈ S.matching t` charges at least one of its
two endpoints `e.1` or `e.2` at step `t`. -/
theorem matching_edge_charged (t : Fin r) {e : Fin m × Fin m} (he : e ∈ S.matching t) :
    Charged S t e.1 ∨ Charged S t e.2 := by
  rcases S.edge_spans t e he with ⟨α, β, hlin⟩
  have hnotmem := target_not_mem_prefixSpan S t
  have hmem_succ := target_mem_prefixSpan_succ S t
  by_cases ha : IsDead S t.1 e.1
  · by_cases hb : IsDead S t.1 e.2
    · exfalso
      apply hnotmem
      rw [← hlin]
      exact (prefixSpan S t.1).add_mem
        ((prefixSpan S t.1).smul_mem α ha) ((prefixSpan S t.1).smul_mem β hb)
    · right
      left
      refine ⟨hb, ?_⟩
      have hβ : β ≠ 0 := by
        intro h0
        apply hnotmem
        rw [← hlin, h0, zero_smul, add_zero]
        exact (prefixSpan S t.1).smul_mem α ha
      have hsub : S.target t - α • S.vec e.1 ∈ prefixSpan S (t.1 + 1) :=
        (prefixSpan S (t.1 + 1)).sub_mem hmem_succ
          ((prefixSpan S (t.1 + 1)).smul_mem α (isDead_mono S ha))
      have hsmul := (prefixSpan S (t.1 + 1)).smul_mem β⁻¹ hsub
      change S.vec e.2 ∈ prefixSpan S (t.1 + 1)
      convert hsmul using 1
      rw [← hlin, add_sub_cancel_left, inv_smul_smul₀ hβ]
  · by_cases hb : IsDead S t.1 e.2
    · left
      left
      refine ⟨ha, ?_⟩
      have hα : α ≠ 0 := by
        intro h0
        apply hnotmem
        rw [← hlin, h0, zero_smul, zero_add]
        exact (prefixSpan S t.1).smul_mem β hb
      have hsub : S.target t - β • S.vec e.2 ∈ prefixSpan S (t.1 + 1) :=
        (prefixSpan S (t.1 + 1)).sub_mem hmem_succ
          ((prefixSpan S (t.1 + 1)).smul_mem β (isDead_mono S hb))
      have hsmul := (prefixSpan S (t.1 + 1)).smul_mem α⁻¹ hsub
      change S.vec e.1 ∈ prefixSpan S (t.1 + 1)
      convert hsmul using 1
      rw [← hlin, add_sub_cancel_right, inv_smul_smul₀ hα]
    · by_cases hrel : ProjRel S t.1 e.1 e.2
      · left
        left
        refine ⟨ha, ?_⟩
        rcases hrel with ⟨c, hc, hw⟩
        set w : V := S.vec e.2 - c • S.vec e.1 with hw_def
        have hvb : S.vec e.2 = c • S.vec e.1 + w := by
          rw [hw_def]; abel
        have hcomb : S.target t = (α + β * c) • S.vec e.1 + β • w := by
          rw [← hlin, hvb, smul_add, smul_smul, add_smul, add_assoc]
        have hcoeff : α + β * c ≠ 0 := by
          intro h0
          apply hnotmem
          rw [hcomb, h0, zero_smul, zero_add]
          exact (prefixSpan S t.1).smul_mem β hw
        have hsub : S.target t - β • w ∈ prefixSpan S (t.1 + 1) :=
          (prefixSpan S (t.1 + 1)).sub_mem hmem_succ
            ((prefixSpan S (t.1 + 1)).smul_mem β (prefixSpan_mono S t.1 hw))
        have hsmul := (prefixSpan S (t.1 + 1)).smul_mem (α + β * c)⁻¹ hsub
        change S.vec e.1 ∈ prefixSpan S (t.1 + 1)
        convert hsmul using 1
        rw [hcomb, add_sub_cancel_right, inv_smul_smul₀ hcoeff]
      · by_cases hα : α = 0
        · right
          left
          refine ⟨hb, ?_⟩
          have hβ : β ≠ 0 := by
            intro h0
            apply hnotmem
            rw [← hlin, hα, h0, zero_smul, zero_smul, add_zero]
            exact (prefixSpan S t.1).zero_mem
          have hsmul := (prefixSpan S (t.1 + 1)).smul_mem β⁻¹ hmem_succ
          change S.vec e.2 ∈ prefixSpan S (t.1 + 1)
          convert hsmul using 1
          rw [← hlin, hα, zero_smul, zero_add, inv_smul_smul₀ hβ]
        · by_cases hβ : β = 0
          · left
            left
            refine ⟨ha, ?_⟩
            have hsmul := (prefixSpan S (t.1 + 1)).smul_mem α⁻¹ hmem_succ
            change S.vec e.1 ∈ prefixSpan S (t.1 + 1)
            convert hsmul using 1
            rw [← hlin, hβ, zero_smul, add_zero, inv_smul_smul₀ hα]
          · have hrel_succ : ProjRel S (t.1 + 1) e.1 e.2 := by
              refine ⟨-(β⁻¹ * α), neg_ne_zero.2 (mul_ne_zero (inv_ne_zero hβ) hα), ?_⟩
              have hsmul := (prefixSpan S (t.1 + 1)).smul_mem β⁻¹ hmem_succ
              convert hsmul using 1
              rw [← hlin, smul_add, smul_smul, inv_smul_smul₀ hβ, neg_smul, sub_neg_eq_add,
                add_comm]
            have hmerge := projClass_merge_card_le S hrel hrel_succ
            have heq_card : (projClass S (t.1 + 1) e.1).card =
                (projClass S (t.1 + 1) e.2).card := by
              rw [projClass_eq_of_projRel S hrel_succ]
            by_cases hle : 2 * (projClass S t.1 e.1).card ≤ (projClass S (t.1 + 1) e.1).card
            · exact Or.inl (Or.inr hle)
            · right
              right
              change 2 * (projClass S t.1 e.2).card ≤ (projClass S (t.1 + 1) e.2).card
              omega

/-- Because `S.matching t` is a vertex-disjoint matching, the number of edges in `S.matching t` is
bounded by the number of vertices charged at step `t`. -/
theorem card_matching_le_charged (t : Fin r) :
    (S.matching t).card ≤
      (by classical exact (Finset.univ.filter (fun u : Fin m => Charged S t u)).card) := by
  classical
  let f : Fin m × Fin m → Fin m := fun e => if Charged S t e.1 then e.1 else e.2
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f]
    rcases matching_edge_charged S t he with h1 | h2
    · simp [h1]
    · by_cases h1 : Charged S t e.1
      · simp [h1]
      · simp [h1, h2]
  · intro e₁ he₁ e₂ he₂ hf
    by_contra hne
    have hdisj := (S.isMatching t).2 e₁ he₁ e₂ he₂ hne
    simp only [f] at hf
    split_ifs at hf with h1 h2 h2
    · exact hdisj.1 hf
    · exact hdisj.2.1 hf
    · exact hdisj.2.2.1 hf
    · exact hdisj.2.2.2 hf

/-! ## Section 4: Double-Counting & Exponential 2-LDC Length Lower Bounds -/

/-- **Flagship Edge-Sum Bound (`ds07_gen_two_span_edge_bound`):**
In any generalized `2`-query linear span matching system over any field `𝔽`, the total number of
matching edges across all `r` linearly independent targets satisfies
`∑ t : Fin r, (S.matching t).card ≤ m * (Nat.log 2 m + 1)`. -/
theorem ds07_gen_two_span_edge_bound :
    ∑ t : Fin r, (S.matching t).card ≤ m * (Nat.log 2 m + 1) := by
  classical
  by_cases hm : m = 0
  · subst hm
    have hzero : ∀ t : Fin r, (S.matching t).card = 0 := by
      intro t
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e
      exact Fin.elim0 e.1
    simp [hzero]
  · have hstep : ∀ t : Fin r, (S.matching t).card ≤
        (Finset.univ.filter (fun u : Fin m => Dies S t u)).card +
        (Finset.univ.filter (fun u : Fin m => Doubles S t u)).card := by
      intro t
      calc (S.matching t).card
          ≤ (Finset.univ.filter (fun u : Fin m => Charged S t u)).card :=
            card_matching_le_charged S t
        _ ≤ (Finset.univ.filter (fun u : Fin m => Dies S t u) ∪
              Finset.univ.filter (fun u : Fin m => Doubles S t u)).card := by
            apply Finset.card_le_card
            intro u hu
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hu ⊢
            exact hu
        _ ≤ (Finset.univ.filter (fun u : Fin m => Dies S t u)).card +
            (Finset.univ.filter (fun u : Fin m => Doubles S t u)).card :=
            Finset.card_union_le _ _
    have hsum1 : ∑ t : Fin r, (Finset.univ.filter (fun u : Fin m => Dies S t u)).card =
        ∑ u : Fin m, (Finset.univ.filter (fun t : Fin r => Dies S t u)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have hsum2 : ∑ t : Fin r, (Finset.univ.filter (fun u : Fin m => Doubles S t u)).card =
        ∑ u : Fin m, (Finset.univ.filter (fun t : Fin r => Doubles S t u)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    calc ∑ t : Fin r, (S.matching t).card
        ≤ ∑ t : Fin r, ((Finset.univ.filter (fun u : Fin m => Dies S t u)).card +
            (Finset.univ.filter (fun u : Fin m => Doubles S t u)).card) :=
          Finset.sum_le_sum (fun t _ => hstep t)
      _ = (∑ t : Fin r, (Finset.univ.filter (fun u : Fin m => Dies S t u)).card) +
          (∑ t : Fin r, (Finset.univ.filter (fun u : Fin m => Doubles S t u)).card) :=
          Finset.sum_add_distrib
      _ = (∑ u : Fin m, (Finset.univ.filter (fun t : Fin r => Dies S t u)).card) +
          (∑ u : Fin m, (Finset.univ.filter (fun t : Fin r => Doubles S t u)).card) := by
          rw [hsum1, hsum2]
      _ ≤ (∑ _u : Fin m, 1) + (∑ _u : Fin m, Nat.log 2 m) :=
          Nat.add_le_add
            (Finset.sum_le_sum (fun u _ => card_dies_le_one S u))
            (Finset.sum_le_sum (fun u _ => card_doubles_le_log S u))
      _ = m * (Nat.log 2 m + 1) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring

/-- **Logarithmic Rank Bound for Dense Generalized 2-Span Systems (`ds07_gen_two_span_log_bound`):**
If `0 < m` and `S` has matching density at least `p / q` (`p * m ≤ q * |matching t|` for all `t`),
then `p * r ≤ q * (Nat.log 2 m + 1)`. -/
theorem ds07_gen_two_span_log_bound (hm : 0 < m) {p q : ℕ} (hd : S.HasDensity p q) :
    p * r ≤ q * (Nat.log 2 m + 1) := by
  have h1 : r * (p * m) ≤ q * ∑ t : Fin r, (S.matching t).card := by
    calc r * (p * m)
        = ∑ _t : Fin r, p * m := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∑ t : Fin r, q * (S.matching t).card :=
          Finset.sum_le_sum (fun t _ => hd.2 t)
      _ = q * ∑ t : Fin r, (S.matching t).card := by
          rw [← Finset.mul_sum]
  have h2 : r * (p * m) ≤ q * (m * (Nat.log 2 m + 1)) :=
    le_trans h1 (Nat.mul_le_mul_left q (ds07_gen_two_span_edge_bound S))
  have h3 : (p * r) * m ≤ (q * (Nat.log 2 m + 1)) * m := by
    linarith [h2]
  exact Nat.le_of_mul_le_mul_right h3 hm

/-- **Exponential Length Lower Bound for Generalized 2-Span Systems (`ds07_gen_two_span_exp_lb`):**
If `0 < m` and `S` has matching density at least `p / q`, then
`2 ^ ((p * r + q - 1) / q - 1) ≤ m` (matching `m ≥ 2 ^ (⌈(p / q) * r⌉ - 1)`). -/
theorem ds07_gen_two_span_exp_lb (hm : 0 < m) {p q : ℕ} (hd : S.HasDensity p q) :
    2 ^ ((p * r + q - 1) / q - 1) ≤ m := by
  have hlog := ds07_gen_two_span_log_bound S hm hd
  have hq : 0 < q := hd.1
  have hdiv : (p * r + q - 1) / q ≤ Nat.log 2 m + 1 := by
    have hnum : p * r + q - 1 < q * (Nat.log 2 m + 2) := by
      have : q * (Nat.log 2 m + 2) = q * (Nat.log 2 m + 1) + q := by ring
      omega
    have hlt : (p * r + q - 1) / q < Nat.log 2 m + 2 :=
      (Nat.div_lt_iff_lt_mul hq).2 (by rw [mul_comm (Nat.log 2 m + 2) q]; exact hnum)
    omega
  have hexp : (p * r + q - 1) / q - 1 ≤ Nat.log 2 m := by omega
  calc 2 ^ ((p * r + q - 1) / q - 1)
      ≤ 2 ^ (Nat.log 2 m) := Nat.pow_le_pow_right (by norm_num) hexp
    _ ≤ m := Nat.pow_log_le_self 2 (Nat.ne_of_gt hm)

end PotentialProof

/-! ## Section 5: Concrete 2-Query Linear LDC Corollaries -/

/-- **Concrete 2-LDC Edge-Sum Bound (`ds07_two_query_ldc_edge_bound`):**
For any `LinearTwoLDC 𝔽 n m` over any field `𝔽`,
`∑ i : Fin n, (C.matching i).card ≤ m * (Nat.log 2 m + 1)`. -/
theorem ds07_two_query_ldc_edge_bound {𝔽 : Type*} [Field 𝔽] {n m : ℕ}
    (C : LinearTwoLDC 𝔽 n m) :
    ∑ i : Fin n, (C.matching i).card ≤ m * (Nat.log 2 m + 1) :=
  ds07_gen_two_span_edge_bound C.toGenTwoSpanSystem

/-- **Concrete 2-LDC Logarithmic Dimension Bound (`ds07_two_query_ldc_log_bound`):**
For any `LinearTwoLDC 𝔽 n m` with `0 < m` and density at least `p / q`,
`p * n ≤ q * (Nat.log 2 m + 1)`. -/
theorem ds07_two_query_ldc_log_bound {𝔽 : Type*} [Field 𝔽] {n m p q : ℕ}
    (C : LinearTwoLDC 𝔽 n m) (hm : 0 < m) (hd : C.HasDensity p q) :
    p * n ≤ q * (Nat.log 2 m + 1) :=
  ds07_gen_two_span_log_bound C.toGenTwoSpanSystem hm hd

/-- **Dvir–Shpilka (2007) Theorem 1.1 — Exponential Length Lower Bound for 2-Query Linear LDCs
(`ds07_two_query_ldc_exp_lb`):**
For any field `𝔽`, message dimension `n`, codeword length `m > 0`, and `2`-query linear locally
decodable code `C : LinearTwoLDC 𝔽 n m` of rational matching density at least `p / q`
(`p * m ≤ q * |C.matching i|` for every `i : Fin n`), the codeword length satisfies
`2 ^ ((p * n + q - 1) / q - 1) ≤ m`. -/
theorem ds07_two_query_ldc_exp_lb {𝔽 : Type*} [Field 𝔽] {n m p q : ℕ}
    (C : LinearTwoLDC 𝔽 n m) (hm : 0 < m) (hd : C.HasDensity p q) :
    2 ^ ((p * n + q - 1) / q - 1) ≤ m :=
  ds07_gen_two_span_exp_lb C.toGenTwoSpanSystem hm hd

end PNP.DS07LinearTwoQueryLDCCore

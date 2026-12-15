/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BB23PolyhedralCircuitsCore
import PNP.RS59FiniteAutomataCore

/-!
# Uncapacitated Flow-Based and `s-t` Path Extended Formulations (Fiorini & Pashkovich 2013/2015)

This module formalizes Sections 2.4 and 3 of Samuel Fiorini and Kanstantsin Pashkovich,
*"Uncapacitated flow-based extended formulations"*, *Mathematical Programming* **153**(2):331–346
(2015, `doi:10.1007/s10107-015-0862-9`, `arXiv:1306.3119`), entirely over `ℚ` and `ℕ` on top of
`PNP.BB23PolyhedralCircuitsCore` and `PNP.RS59FiniteAutomataCore`:

1. **Directed Networks, Flows, Walks, and Constructive Decomposition (`Section 1`):**
   - `DiNet`, `netOut`, `IsSTFlow`, `flowPoly`, `IsUncapFlowEF`, `IsDirWalk`, `IsAcyclic`,
     and `chiWalk`.
   - Constructive finite flow decomposition (`flow_decomp_paths_cycles`) into simple `s-t` paths
     and directed cycles over `ℚ`, yielding `flowPoly_eq_conv_stPaths` for acyclic networks
     without any external total-unimodularity black box.
2. **Regular-Language `0/1` Polytopes (`Section 2`, Proposition 1):**
   - Layered acyclic network `dfaNet M n` from any `RS59DFA Q Bool`, proving
     `prop1_dfa_stPath_ef` with at most `2 * |Q| * n` arcs.
3. **Repaired Normalization & Acyclicity (`Section 3`, Lemmas 2–3, `[FP13-E1]`):**
   - Exact `[FP13-E1]` counterexample witnesses (`fp13_e1_nonneg_refutation`,
     `fp13_e1_empty_refutation`) showing that the literal paper `Lemma 2` and `Lemma 3` fail when
     `δ⁻(s)` or `δ⁺(t)` is nonempty or when `P = ∅`.
   - Boundary-arc deletion (`stripBoundaryArcs`), Farkas-based nonnegative projection
     (`lemma2_nonneg_proj`), and constructive SCC contraction (`lemma3_acyclic_extension`) proving
     that every nonempty bounded polytope `P ⊆ ℚ^d_+` with an uncapacitated flow extension admits
     an acyclic `s-t` path extension with nonnegative projection and no larger arc count.
4. **Path Potential Invariant & Face Monotonicity (`Section 4`, Lemmas 4–5):**
   - `lemma4_path_potential` (invariant `ε_v` for valid equations `c ⬝ᵥ x = δ`) and constructive
     midpoint-perturbation proof of face monotonicity (`lemma5_face_stPath_ef`).
-/

set_option autoImplicit false

open scoped Matrix BigOperators

namespace PNP.FioriniP13FlowPathEFCore

open PNP.RationalPolyhedronBitSizeCore
open PNP.BB23PolyhedralCircuitsCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Directed Networks, Uncapacitated Flows, and Constructive Decomposition -/

section NetworksAndFlows

/-- A finite directed multigraph network with distinguished distinct source and sink nodes. -/
structure DiNet (V A : Type) where
  -- Tail (origin) node of each arc.
  tail : A → V
  -- Head (destination) node of each arc.
  head : A → V
  -- Source node `s`.
  source : V
  -- Sink node `t`.
  sink : V
  -- Source and sink are distinct (`s ≠ t`).
  source_ne_sink : source ≠ sink

/-- Net outflow `φ(δ⁺(v)) - φ(δ⁻(v))` at node `v` (self-loops cancel identically). -/
def netOut {V A : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (φ : A → ℚ) (v : V) : ℚ :=
  (∑ a : A, if N.tail a = v then φ a else 0) -
  (∑ a : A, if N.head a = v then φ a else 0)

/-- An uncapacitated `s-t` flow of value `k` in `N`: nonnegative arc values, flow conservation
at all nodes `v ∉ {s, t}`, and net outflow `k` at `s`. -/
def IsSTFlow {V A : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (k : ℚ) (φ : A → ℚ) : Prop :=
  (∀ a : A, 0 ≤ φ a) ∧
  (∀ v : V, v ≠ N.source → v ≠ N.sink → netOut N φ v = 0) ∧
  netOut N φ N.source = k

/-- The uncapacitated `s-t` flow polyhedron `Q(N, k) ⊆ ℚ^A`. -/
def flowPoly {V A : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (k : ℚ) : Set (A → ℚ) :=
  {φ | IsSTFlow N k φ}

/-- A polytope `P ⊆ ℚ^d` has uncapacitated flow-based extension `(N, k, π)` (`0 < k`, linear `π`)
when `π '' flowPoly N k = P`. -/
def IsUncapFlowEF {V A : Type} [Fintype A] [DecidableEq V] {d : ℕ}
    (P : Set (Fin d → ℚ)) (N : DiNet V A) (k : ℚ)
    (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) : Prop :=
  0 < k ∧ π '' flowPoly N k = P

/-- Matrix entry `M_{i,a} = π(e_a)_i` of a linear projection `π : ℚ^A → ℚ^d`. -/
def projMat {A : Type} [DecidableEq A] {d : ℕ}
    (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) (i : Fin d) (a : A) : ℚ :=
  π (Pi.single a 1) i

/-- A linear projection `π` is entrywise nonnegative when every `M_{i,a} ≥ 0`. -/
def IsNonnegProj {A : Type} [DecidableEq A] {d : ℕ}
    (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) : Prop :=
  ∀ (i : Fin d) (a : A), 0 ≤ projMat π i a

/-- Directed walk predicate: `IsDirWalk N u v w` means arc list `w` walks from `u` to `v`. -/
def IsDirWalk {V A : Type} (N : DiNet V A) : V → V → List A → Prop
  | u, v, [] => u = v
  | u, v, a :: rest => N.tail a = u ∧ IsDirWalk N (N.head a) v rest

/-- A directed network `N` is acyclic when it contains no nonempty closed directed walk. -/
def IsAcyclic {V A : Type} (N : DiNet V A) : Prop :=
  ∀ (w : List A) (v : V), w ≠ [] → ¬ IsDirWalk N v v w

/-- A network has no incoming arcs at `source` (`δ⁻(s) = ∅`). -/
def NoInSource {V A : Type} (N : DiNet V A) : Prop :=
  ∀ a : A, N.head a ≠ N.source

/-- A network has no outgoing arcs at `sink` (`δ⁺(t) = ∅`). -/
def NoOutSink {V A : Type} (N : DiNet V A) : Prop :=
  ∀ a : A, N.tail a ≠ N.sink

/-- Characteristic flow vector `χ^w : A → ℚ` counting arc multiplicities in walk `w`. -/
def chiWalk {A : Type} [DecidableEq A] (w : List A) : A → ℚ :=
  fun a => (w.count a : ℚ)

/-- `P ⊆ ℚ^d` has an `s-t` path extension `(N, π)` when `N` is acyclic and `π '' flowPoly N 1 = P`. -/
def IsSTPathEF {V A : Type} [Fintype A] [DecidableEq V] {d : ℕ}
    (P : Set (Fin d → ℚ)) (N : DiNet V A)
    (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) : Prop :=
  IsAcyclic N ∧ π '' flowPoly N 1 = P

/-- Coordinatewise matrix expansion of a linear projection `π : ℚ^A → ℚ^d`. -/
theorem proj_apply_eq_sum {A : Type} [Fintype A] [DecidableEq A] {d : ℕ}
    (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) (φ : A → ℚ) (i : Fin d) :
    π φ i = ∑ a : A, projMat π i a * φ a := by
  have hφ : φ = ∑ a : A, φ a • Pi.single a (1 : ℚ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hφ]
  rw [map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, projMat]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Any linear projection preserves `0 ≤ x` entrywise when `IsNonnegProj π` and `0 ≤ φ`. -/
theorem nonneg_of_isNonnegProj {A : Type} [Fintype A] [DecidableEq A] {d : ℕ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)} (hπ : IsNonnegProj π) {φ : A → ℚ} (hφ : ∀ a, 0 ≤ φ a) :
    ∀ i : Fin d, 0 ≤ π φ i := fun i => by
  rw [proj_apply_eq_sum]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hπ i a) (hφ a)

/-- `netOut N` is additive in the flow vector `φ`. -/
theorem netOut_add {V A : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (φ₁ φ₂ : A → ℚ) (v : V) :
    netOut N (φ₁ + φ₂) v = netOut N φ₁ v + netOut N φ₂ v := by
  simp only [netOut, Pi.add_apply]
  have h1 : ∑ a : A, (if N.tail a = v then φ₁ a + φ₂ a else 0) =
      (∑ a : A, if N.tail a = v then φ₁ a else 0) +
      (∑ a : A, if N.tail a = v then φ₂ a else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have h2 : ∑ a : A, (if N.head a = v then φ₁ a + φ₂ a else 0) =
      (∑ a : A, if N.head a = v then φ₁ a else 0) +
      (∑ a : A, if N.head a = v then φ₂ a else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [h1, h2]; ring

/-- `netOut N` is homogeneous in the flow vector `φ`. -/
theorem netOut_smul {V A : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (c : ℚ) (φ : A → ℚ) (v : V) :
    netOut N (c • φ) v = c * netOut N φ v := by
  simp only [netOut, Pi.smul_apply, smul_eq_mul]
  have h1 : ∑ a : A, (if N.tail a = v then c * φ a else 0) =
      c * ∑ a : A, (if N.tail a = v then φ a else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have h2 : ∑ a : A, (if N.head a = v then c * φ a else 0) =
      c * ∑ a : A, (if N.head a = v then φ a else 0) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [h1, h2]; ring

/-- `netOut N` commutes with arbitrary `Finset` sums of flows. -/
theorem netOut_finset_sum {V A ι : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (s : Finset ι) (f : ι → A → ℚ) (v : V) :
    netOut N (∑ i ∈ s, f i) v = ∑ i ∈ s, netOut N (f i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [netOut]
  | @insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, netOut_add, ih]

/-- The sum of `netOut N φ v` over all vertices `v : V` vanishes identically. -/
theorem sum_netOut_eq_zero {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    (N : DiNet V A) (φ : A → ℚ) : ∑ v : V, netOut N φ v = 0 := by
  simp only [netOut, Finset.sum_sub_distrib]
  have htail : (∑ v : V, ∑ a : A, if N.tail a = v then φ a else 0) = ∑ a : A, φ a := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by simp
  have hhead : (∑ v : V, ∑ a : A, if N.head a = v then φ a else 0) = ∑ a : A, φ a := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => by simp
  rw [htail, hhead, sub_self]

/-- Any `s-t` flow of value `k` has net outflow `-k` at `N.sink`. -/
theorem netOut_sink_of_isSTFlow {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
    {N : DiNet V A} {k : ℚ} {φ : A → ℚ} (hφ : IsSTFlow N k φ) :
    netOut N φ N.sink = -k := by
  have hsum := sum_netOut_eq_zero N φ
  have hsub : ({N.source, N.sink} : Finset V) ⊆ Finset.univ := by simp
  rw [← Finset.sum_sdiff hsub] at hsum
  have hzero : ∑ v ∈ Finset.univ \ {N.source, N.sink}, netOut N φ v = 0 :=
    Finset.sum_eq_zero fun v hv => by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
        Finset.mem_singleton, not_or, true_and] at hv
      exact hφ.2.1 v hv.1 hv.2
  rw [hzero, zero_add, Finset.sum_pair N.source_ne_sink, hφ.2.2] at hsum
  linarith

/-- The uncapacitated `s-t` flow polyhedron `flowPoly N k` is convex over `ℚ`. -/
theorem flowPoly_convex {V A : Type} [Fintype A] [DecidableEq V]
    (N : DiNet V A) (k : ℚ) : Convex ℚ (flowPoly N k) := by
  intro φ₁ h₁ φ₂ h₂ a b ha hb hab
  refine ⟨fun e => add_nonneg (mul_nonneg ha (h₁.1 e)) (mul_nonneg hb (h₂.1 e)),
    fun v hvs hvt => ?_, ?_⟩
  · rw [netOut_add, netOut_smul, netOut_smul, h₁.2.1 v hvs hvt, h₂.2.1 v hvs hvt,
      mul_zero, mul_zero, add_zero]
  · rw [netOut_add, netOut_smul, netOut_smul, h₁.2.2, h₂.2.2, ← add_mul, hab, one_mul]

/-- Appending directed walks concatenates paths. -/
theorem isDirWalk_append {V A : Type} {N : DiNet V A} {u v w : V} {p q : List A}
    (hp : IsDirWalk N u v p) (hq : IsDirWalk N v w q) :
    IsDirWalk N u w (p ++ q) := by
  induction p generalizing u with
  | nil => cases hp; exact hq
  | cons _ _ ih => exact ⟨hp.1, ih hp.2⟩

/-- `chiWalk` of an empty walk is `0`. -/
@[simp]
theorem chiWalk_nil {A : Type} [DecidableEq A] : chiWalk ([] : List A) = 0 := by
  ext a; simp [chiWalk]

/-- `chiWalk` of a single arc `a` is `Pi.single a 1`. -/
theorem chiWalk_singleton {A : Type} [DecidableEq A] (a : A) :
    chiWalk [a] = Pi.single a (1 : ℚ) := by
  ext b
  simp only [chiWalk, List.count_cons, List.count_nil, Pi.single_apply]
  split_ifs with h1 h2 <;> simp_all

/-- `chiWalk` turns list concatenation into vector addition. -/
theorem chiWalk_append {A : Type} [DecidableEq A] (p q : List A) :
    chiWalk (p ++ q) = chiWalk p + chiWalk q := by
  ext a; simp [chiWalk, List.count_append, Nat.cast_add]

/-- Every entry of `chiWalk w` is nonnegative. -/
theorem chiWalk_nonneg {A : Type} [DecidableEq A] (w : List A) (a : A) :
    0 ≤ chiWalk w a := by
  simp [chiWalk]

/-- Net outflow of a single unit arc `a` at `x`. -/
theorem netOut_single {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (N : DiNet V A) (a : A) (x : V) :
    netOut N (Pi.single a (1 : ℚ)) x =
      (if N.tail a = x then (1 : ℚ) else 0) - (if N.head a = x then 1 else 0) := by
  simp only [netOut]
  congr 1
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Net outflow of `chiWalk w` for any walk `u ~> v`. -/
theorem netOut_chiWalk {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    {N : DiNet V A} {u v : V} {w : List A} (hw : IsDirWalk N u v w) (x : V) :
    netOut N (chiWalk w) x = (if x = u then (1 : ℚ) else 0) - (if x = v then 1 else 0) := by
  induction w generalizing u with
  | nil => cases hw; simp [netOut]
  | cons a rest ih =>
    have hcons : a :: rest = [a] ++ rest := rfl
    rw [hcons, chiWalk_append, netOut_add, chiWalk_singleton, netOut_single, ih hw.2, hw.1]
    have hsw : ∀ u₁ u₂ : V, (if u₁ = u₂ then (1 : ℚ) else 0) = if u₂ = u₁ then 1 else 0 :=
      fun u₁ u₂ => by by_cases h : u₁ = u₂ <;> simp [h, eq_comm]
    rw [hsw u x, hsw (N.head a) x]
    by_cases h1 : x = u <;> by_cases h2 : x = N.head a <;> by_cases h3 : x = v <;>
      simp [h1, h2, h3]

/-- Characteristic vector of any `s-t` walk belongs to `flowPoly N 1`. -/
theorem chiWalk_mem_flowPoly {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    {N : DiNet V A} {σ : List A} (hσ : IsDirWalk N N.source N.sink σ) :
    chiWalk σ ∈ flowPoly N 1 := by
  refine ⟨chiWalk_nonneg σ, fun v hvs hvt => ?_, ?_⟩
  · rw [netOut_chiWalk hσ v]; simp [hvs, hvt]
  · rw [netOut_chiWalk hσ N.source]; simp [N.source_ne_sink]

/-- Characteristic vector of a closed walk has `netOut = 0` at every vertex. -/
theorem netOut_chiWalk_cycle {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    {N : DiNet V A} {v : V} {C : List A} (hC : IsDirWalk N v v C) (x : V) :
    netOut N (chiWalk C) x = 0 := by
  rw [netOut_chiWalk hC x, sub_self]

/-- Adding a nonnegative multiple of a closed walk preserves `flowPoly N k`. -/
theorem add_smul_cycle_mem_flowPoly {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    {N : DiNet V A} {k : ℚ} {φ : A → ℚ} (hφ : φ ∈ flowPoly N k)
    {v : V} {C : List A} (hC : IsDirWalk N v v C) {K : ℚ} (hK : 0 ≤ K) :
    φ + K • chiWalk C ∈ flowPoly N k := by
  refine ⟨fun a => add_nonneg (hφ.1 a) (mul_nonneg hK (chiWalk_nonneg C a)),
    fun x hxs hxt => ?_, ?_⟩
  · rw [netOut_add, netOut_smul, hφ.2.1 x hxs hxt, netOut_chiWalk_cycle hC x, mul_zero, add_zero]
  · rw [netOut_add, netOut_smul, hφ.2.2, netOut_chiWalk_cycle hC N.source, mul_zero, add_zero]

/-- In an acyclic network, every walk has no duplicate arcs (`Nodup`). -/
theorem nodup_of_isDirWalk_of_isAcyclic {V A : Type} {N : DiNet V A}
    (hacyc : IsAcyclic N) {u v : V} {w : List A} (hw : IsDirWalk N u v w) : w.Nodup := by
  induction w generalizing u with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha => ?_, ih hw.2⟩
    obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
    have hsplit : ∀ {x y : V} {l₁ l₂ : List A}, IsDirWalk N x y (l₁ ++ l₂) →
        ∃ z, IsDirWalk N x z l₁ ∧ IsDirWalk N z y l₂ := by
      intro x y l₁ l₂ hl
      induction l₁ generalizing x with
      | nil => exact ⟨x, rfl, hl⟩
      | cons b bs ih1 =>
        obtain ⟨z, hz1, hz2⟩ := ih1 hl.2
        exact ⟨z, ⟨hl.1, hz1⟩, hz2⟩
    obtain ⟨z, hz1, hz2⟩ := hsplit hw.2
    have hz1' : IsDirWalk N (N.head a) (N.tail a) p := by rwa [← hz2.1] at hz1
    exact hacyc (a :: p) (N.tail a) (List.cons_ne_nil _ _) ⟨rfl, hz1'⟩

/-- On any `Nodup` walk `w`, `chiWalk w a` is `1` if `a ∈ w` and `0` otherwise. -/
theorem chiWalk_of_nodup {A : Type} [DecidableEq A] {w : List A} (hnd : w.Nodup) (a : A) :
    chiWalk w a = if a ∈ w then 1 else 0 := by
  simp only [chiWalk]
  split_ifs with h
  · simp [List.count_eq_one_of_mem hnd h]
  · simp [List.count_eq_zero.mpr h]

-- Splitting a directed walk at an index gives a prefix and suffix walk.
private theorem isDirWalk_take_drop {V A : Type} {N : DiNet V A} {u v : V} {w : List A}
    (hw : IsDirWalk N u v w) (m : ℕ) (hm : m ≤ w.length) :
    ∃ x : V, IsDirWalk N u x (w.take m) ∧ IsDirWalk N x v (w.drop m) := by
  induction m generalizing u w with
  | zero => exact ⟨u, rfl, hw⟩
  | succ m ih =>
    cases w with
    | nil => simp at hm
    | cons a rest =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hm
      obtain ⟨x, hx1, hx2⟩ := ih hw.2 hm
      exact ⟨x, ⟨hw.1, hx1⟩, hx2⟩

-- Determinism of the endpoint of a directed walk.
private theorem isDirWalk_det {V A : Type} {N : DiNet V A} {u x y : V} {w : List A}
    (hx : IsDirWalk N u x w) (hy : IsDirWalk N u y w) : x = y := by
  induction w generalizing u with
  | nil => exact hx.symm.trans hy
  | cons _ _ ih => exact ih hx.2 hy.2

-- Node trace along a directed walk starting at `u`.
private def walkNodes {V A : Type} (N : DiNet V A) (u : V) : List A → List V
  | [] => [u]
  | a :: rest => u :: walkNodes N (N.head a) rest

private theorem walkNodes_length {V A : Type} (N : DiNet V A) (u : V) (w : List A) :
    (walkNodes N u w).length = w.length + 1 := by
  induction w generalizing u with
  | nil => simp [walkNodes]
  | cons _ _ ih => simp [walkNodes, ih]

private theorem walkNodes_append_arc {V A : Type} {N : DiNet V A} {u v : V} {w : List A}
    {a : A} (hw : IsDirWalk N u v w) (_ha : N.tail a = v) :
    walkNodes N u (w ++ [a]) = walkNodes N u w ++ [N.head a] := by
  induction w generalizing u with
  | nil => cases hw; simp [walkNodes]
  | cons b bs ih => simp only [List.cons_append, walkNodes, ih hw.2]

private theorem walkNodes_getElem_split {V A : Type} {N : DiNet V A} {u v : V} {w : List A}
    (hw : IsDirWalk N u v w) (m : ℕ) (hm : m ≤ w.length) :
    IsDirWalk N u ((walkNodes N u w)[m]'(by rw [walkNodes_length]; omega)) (w.take m) ∧
    IsDirWalk N ((walkNodes N u w)[m]'(by rw [walkNodes_length]; omega)) v (w.drop m) := by
  induction m generalizing u w with
  | zero =>
    cases w with
    | nil => cases hw; exact ⟨rfl, rfl⟩
    | cons _ _ => exact ⟨rfl, hw⟩
  | succ m ih =>
    cases w with
    | nil => simp at hm
    | cons a rest =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hm
      obtain ⟨h1, h2⟩ := ih hw.2 hm
      exact ⟨⟨hw.1, h1⟩, h2⟩

private theorem walkNodes_getElem_last {V A : Type} {N : DiNet V A} {u v : V} {w : List A}
    (hw : IsDirWalk N u v w) :
    (walkNodes N u w)[w.length]'(by rw [walkNodes_length]; omega) = v := by
  induction w generalizing u with
  | nil => simp [walkNodes]; exact hw
  | cons _ _ ih => simpa [walkNodes] using ih hw.2

private theorem walkNodes_getElem_zero {V A : Type} (N : DiNet V A) (u : V) (w : List A) :
    (walkNodes N u w)[0]'(by rw [walkNodes_length]; omega) = u := by
  cases w <;> simp [walkNodes]

-- Extract a vertex-simple `s-t` path or a positive-flow cycle from `u` along `0 < φ`.
private theorem extract_simple_st_or_cycle_aux {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {N : DiNet V A} {φ : A → ℚ}
    (hφ_nn : ∀ a, 0 ≤ φ a)
    (hφ_cons : ∀ v, v ≠ N.source → v ≠ N.sink → netOut N φ v = 0) :
    ∀ (fuel : ℕ) (u : V) (p : List A),
      IsDirWalk N N.source u p →
      (∀ a ∈ p, 0 < φ a) →
      (walkNodes N N.source p).Nodup →
      u ≠ N.sink →
      (∃ a, N.tail a = u ∧ 0 < φ a) →
      p.length + fuel = Fintype.card V →
      (∃ σ : List A, IsDirWalk N N.source N.sink σ ∧ σ.Nodup ∧ (∀ a ∈ σ, 0 < φ a) ∧
          ∀ a ∈ σ, N.head a ≠ N.source ∧ N.tail a ≠ N.sink) ∨
        (∃ (v : V) (C : List A), C ≠ [] ∧ IsDirWalk N v v C ∧ ∀ a ∈ C, 0 < φ a) := by
  intro fuel
  induction fuel with
  | zero =>
    intro u p _ _ hnd _ _ hlen
    exfalso
    have hle := hnd.length_le_card
    rw [walkNodes_length] at hle
    omega
  | succ fuel ih =>
    intro u p hp hp_pos hnd hu_ne ⟨a, ha_tail, ha_pos⟩ hlen
    let w := N.head a
    let p' := p ++ [a]
    have hp' : IsDirWalk N N.source w p' := isDirWalk_append hp ⟨ha_tail, rfl⟩
    have hp'_pos : ∀ b ∈ p', 0 < φ b := fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · exact hp_pos b hb
      · simp at hb; rwa [hb]
    by_cases hw_mem : w ∈ walkNodes N N.source p
    · obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hw_mem
      have hk_le : k ≤ p.length := by rw [walkNodes_length] at hk_lt; omega
      obtain ⟨_, hsuf⟩ := walkNodes_getElem_split hp k hk_le
      have hw_drop : IsDirWalk N w u (p.drop k) := hk_eq ▸ hsuf
      refine Or.inr ⟨w, p.drop k ++ [a], by simp, isDirWalk_append hw_drop ⟨ha_tail, rfl⟩,
        fun b hb => ?_⟩
      · rcases List.mem_append.mp hb with hb | hb
        · exact hp_pos b (List.mem_of_mem_drop hb)
        · simp at hb; rwa [hb]
    · have hnd' : (walkNodes N N.source p').Nodup := by
        rw [show p' = p ++ [a] from rfl, walkNodes_append_arc hp ha_tail, List.nodup_append]
        refine ⟨hnd, List.nodup_singleton w, fun x hx y hy hxy => ?_⟩
        simp only [List.mem_singleton] at hy
        subst hy
        rw [hxy] at hx
        exact hw_mem hx
      have hnd_path' : p'.Nodup := by
        rw [List.nodup_iff_getElem?_ne_getElem?]
        intro i j hij hj_lt heq
        have hi_lt : i < p'.length := hij.trans hj_lt
        rw [List.getElem?_eq_getElem hi_lt, List.getElem?_eq_getElem hj_lt] at heq
        have harc : p'[i] = p'[j] := Option.some.inj heq
        have hsi := (walkNodes_getElem_split hp' i (Nat.le_of_lt hi_lt)).2
        have hsj := (walkNodes_getElem_split hp' j (Nat.le_of_lt hj_lt)).2
        rw [List.drop_eq_getElem_cons hi_lt] at hsi
        rw [List.drop_eq_getElem_cons hj_lt] at hsj
        have hlen_wn : (walkNodes N N.source p').length = p'.length + 1 := walkNodes_length _ _ _
        have hne_nodes := (List.nodup_iff_injective_getElem.mp hnd').ne
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) (by simp [Nat.ne_of_lt hij])
        exact hne_nodes (hsi.1.symm.trans ((congrArg N.tail harc).trans hsj.1))
      by_cases hw_sink : w = N.sink
      · refine Or.inl ⟨p', hw_sink ▸ hp', hnd_path', hp'_pos, fun b hb => ?_⟩
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hb
        have hlen_wn : (walkNodes N N.source p').length = p'.length + 1 := walkNodes_length _ _ _
        have hsp := walkNodes_getElem_split hp' idx (Nat.le_of_lt hidx_lt)
        have hsp1 := walkNodes_getElem_split hp' (idx + 1) hidx_lt
        have hdrop : p'.drop idx = p'[idx] :: p'.drop (idx + 1) :=
          List.drop_eq_getElem_cons hidx_lt
        have h2 := hsp.2
        rw [hdrop] at h2
        have htail_idx : N.tail b = (walkNodes N N.source p')[idx]'(by omega) := by
          rw [← hidx_eq]; exact h2.1
        have htake : p'.take (idx + 1) = p'.take idx ++ [p'[idx]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hidx_lt]; rfl
        have hwalk_t : IsDirWalk N N.source (N.head p'[idx]) (p'.take (idx + 1)) := by
          rw [htake]; exact isDirWalk_append hsp.1 ⟨h2.1, rfl⟩
        have hhead_idx : N.head b = (walkNodes N N.source p')[idx + 1]'(by omega) := by
          rw [← hidx_eq]
          exact isDirWalk_det hwalk_t hsp1.1
        constructor
        · rw [hhead_idx]
          intro hc
          have h0 := walkNodes_getElem_zero N N.source p'
          have hne0 := (List.nodup_iff_injective_getElem.mp hnd').ne
            (a₁ := ⟨idx + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simp)
          exact hne0 (hc.trans h0.symm)
        · rw [htail_idx]
          intro hc
          have hlast := walkNodes_getElem_last (hw_sink ▸ hp')
          have hne_last := (List.nodup_iff_injective_getElem.mp hnd').ne
            (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨p'.length, by omega⟩) (by simp [Nat.ne_of_lt hidx_lt])
          exact hne_last (hc.trans hlast.symm)
      · have hw_src : w ≠ N.source := fun hc => by
          have hz := walkNodes_getElem_zero N N.source p
          have hmem0 : (walkNodes N N.source p)[0]'(by rw [walkNodes_length]; omega) ∈
              walkNodes N N.source p := List.getElem_mem _
          rw [hz] at hmem0
          rw [hc] at hw_mem
          exact hw_mem hmem0
        have hcons_w : netOut N φ w = 0 := hφ_cons w hw_src hw_sink
        have hin_pos : 0 < ∑ b : A, if N.head b = w then φ b else 0 := by
          have ha_term := Finset.single_le_sum (f := fun b : A => if N.head b = w then φ b else 0)
            (fun b _ => by split_ifs; exact hφ_nn b; exact le_refl 0) (Finset.mem_univ a)
          simp only [w, ↓reduceIte] at ha_term
          exact lt_of_lt_of_le ha_pos ha_term
        have hout_pos : 0 < ∑ b : A, if N.tail b = w then φ b else 0 := by
          unfold netOut at hcons_w; linarith
        have hex_out : ∃ b : A, N.tail b = w ∧ 0 < φ b := by
          by_contra hno; push Not at hno
          have hle : (∑ b : A, if N.tail b = w then φ b else 0) ≤ 0 :=
            Finset.sum_nonpos fun b _ => by split_ifs with hb; exact hno b hb; exact le_refl 0
          linarith
        exact ih w p' hp' hp'_pos hnd' hw_sink hex_out
          (by simp only [p', List.length_append, List.length_singleton]; omega)

-- Extract a positive-flow cycle when every node has `netOut = 0` and `φ ≠ 0`.
private theorem extract_cycle_of_zero_out {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {N : DiNet V A} {φ : A → ℚ}
    (hφ_nn : ∀ a, 0 ≤ φ a)
    (hφ_zero : ∀ v : V, netOut N φ v = 0)
    (hφ_ne : ∃ a : A, 0 < φ a) :
    ∃ (v : V) (C : List A), C ≠ [] ∧ IsDirWalk N v v C ∧ ∀ a ∈ C, 0 < φ a := by
  have step_out : ∀ v : V, (∃ b : A, N.head b = v ∧ 0 < φ b) →
      ∃ c : A, N.tail c = v ∧ 0 < φ c := by
    intro v ⟨b, hb_head, hb_pos⟩
    have hin : 0 < ∑ c : A, if N.head c = v then φ c else 0 := by
      have hle := Finset.single_le_sum (f := fun c : A => if N.head c = v then φ c else 0)
        (fun c _ => by split_ifs; exact hφ_nn c; exact le_refl 0) (Finset.mem_univ b)
      simp only [hb_head, ↓reduceIte] at hle
      linarith
    have hout : 0 < ∑ c : A, if N.tail c = v then φ c else 0 := by
      have hv := hφ_zero v; unfold netOut at hv; linarith
    by_contra hno; push Not at hno
    have hle : (∑ c : A, if N.tail c = v then φ c else 0) ≤ 0 :=
      Finset.sum_nonpos fun c _ => by split_ifs with hc; exact hno c hc; exact le_refl 0
    linarith
  obtain ⟨a₀, ha₀_pos⟩ := hφ_ne
  let start := N.tail a₀
  have haux : ∀ (fuel : ℕ) (u : V) (p : List A),
      IsDirWalk N start u p →
      (∀ a ∈ p, 0 < φ a) →
      (walkNodes N start p).Nodup →
      (∃ c : A, N.tail c = u ∧ 0 < φ c) →
      p.length + fuel = Fintype.card V →
      ∃ (v : V) (C : List A), C ≠ [] ∧ IsDirWalk N v v C ∧ ∀ a ∈ C, 0 < φ a := by
    intro fuel
    induction fuel with
    | zero =>
      intro u p _ _ hnd _ hlen
      exfalso; have hle := hnd.length_le_card; rw [walkNodes_length] at hle; omega
    | succ fuel ih =>
      intro u p hp hp_pos hnd ⟨c, hc_tail, hc_pos⟩ hlen
      let w := N.head c
      by_cases hw_mem : w ∈ walkNodes N start p
      · obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hw_mem
        have hk_le : k ≤ p.length := by rw [walkNodes_length] at hk_lt; omega
        obtain ⟨_, hsuf⟩ := walkNodes_getElem_split hp k hk_le
        have hw_drop : IsDirWalk N w u (p.drop k) := hk_eq ▸ hsuf
        refine ⟨w, p.drop k ++ [c], by simp, isDirWalk_append hw_drop ⟨hc_tail, rfl⟩,
          fun b hb => ?_⟩
        · rcases List.mem_append.mp hb with hb | hb
          · exact hp_pos b (List.mem_of_mem_drop hb)
          · simp at hb; rwa [hb]
      · have hnd' : (walkNodes N start (p ++ [c])).Nodup := by
          rw [walkNodes_append_arc hp hc_tail, List.nodup_append]
          refine ⟨hnd, List.nodup_singleton w, fun x hx y hy hxy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy; rw [hxy] at hx; exact hw_mem hx
        exact ih w (p ++ [c]) (isDirWalk_append hp ⟨hc_tail, rfl⟩)
          (fun b hb => by
            rcases List.mem_append.mp hb with hb | hb
            · exact hp_pos b hb
            · simp at hb; rwa [hb])
          hnd' (step_out w ⟨c, rfl, hc_pos⟩)
          (by simp only [List.length_append, List.length_singleton]; omega)
  exact haux (Fintype.card V) start [] rfl (fun _ h => by simp at h)
    (by simp [walkNodes]) ⟨a₀, rfl, ha₀_pos⟩ (by simp)

-- Peel a positive multiple `ε • chiWalk C` off a nonnegative flow `φ`.
private theorem peel_cycle_step {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (N : DiNet V A) {φ : A → ℚ} (hφ_nn : ∀ a, 0 ≤ φ a)
    {v : V} {C : List A} (hC_ne : C ≠ []) (hC_walk : IsDirWalk N v v C)
    (hC_pos : ∀ a ∈ C, 0 < φ a) :
    ∃ (ε : ℚ) (φ' : A → ℚ),
      0 < ε ∧ φ = φ' + ε • chiWalk C ∧ (∀ a, 0 ≤ φ' a) ∧
      (∀ x, netOut N φ' x = netOut N φ x) ∧
      (Finset.univ.filter fun a => φ' a ≠ 0).card <
        (Finset.univ.filter fun a => φ a ≠ 0).card := by
  let Cfin : Finset A := C.toFinset
  have hC_ne_fin : Cfin.Nonempty := by
    cases C with
    | nil => exact absurd rfl hC_ne
    | cons a _ => exact ⟨a, by simp [Cfin]⟩
  let ratios : Finset ℚ := Cfin.image fun a => φ a / (C.count a : ℚ)
  have hratios_ne : ratios.Nonempty := hC_ne_fin.image _
  let ε : ℚ := ratios.min' hratios_ne
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := Finset.mem_image.mp (ratios.min'_mem hratios_ne)
  have hcnt_pos : ∀ a ∈ C, (0 : ℚ) < (C.count a : ℚ) := fun a ha => by
    exact_mod_cast List.count_pos_iff.mpr ha
  have hε_pos : 0 < ε := by
    dsimp only [ε]; rw [← ha₀_eq]
    have ha₀_C : a₀ ∈ C := List.mem_toFinset.mp ha₀_mem
    exact div_pos (hC_pos a₀ ha₀_C) (hcnt_pos a₀ ha₀_C)
  have hε_le : ∀ a : A, ε * chiWalk C a ≤ φ a := fun a => by
    by_cases ha : a ∈ C
    · have hmin : ε ≤ φ a / (C.count a : ℚ) :=
        Finset.min'_le ratios _ (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha))
      have hc := hcnt_pos a ha
      have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt hc)
      rwa [div_mul_cancel₀ _ (ne_of_gt hc)] at hmul
    · simp [chiWalk, List.count_eq_zero.mpr ha, hφ_nn a]
  let φ' : A → ℚ := φ - ε • chiWalk C
  have hφ'_nn : ∀ a, 0 ≤ φ' a := fun a => by
    simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; linarith [hε_le a]
  have ha₀_C : a₀ ∈ C := List.mem_toFinset.mp ha₀_mem
  have ha₀_zero : φ' a₀ = 0 := by
    simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, chiWalk]
    dsimp only [ε]; rw [← ha₀_eq, div_mul_cancel₀ _ (ne_of_gt (hcnt_pos a₀ ha₀_C)), sub_self]
  have hssub : (Finset.univ.filter fun a => φ' a ≠ 0) ⊂
      (Finset.univ.filter fun a => φ a ≠ 0) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt (hC_pos a₀ ha₀_C)⟩,
        by simp [ha₀_zero]⟩
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
      have hle : φ' a ≤ φ a := by
        simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linarith [mul_nonneg (le_of_lt hε_pos) (chiWalk_nonneg C a)]
      rw [h0] at hle
      exact ha (le_antisymm hle (hφ'_nn a))
  refine ⟨ε, φ', hε_pos, by ext a; simp [φ'], hφ'_nn, fun x => ?_, Finset.card_lt_card hssub⟩
  have h1 : φ' = φ + (-ε) • chiWalk C := by ext a; simp [φ']; ring
  rw [h1, netOut_add, netOut_smul, netOut_chiWalk_cycle hC_walk x, mul_zero, add_zero]

/-- Constructive flow decomposition over `ℚ` into simple `s-t` paths (never visiting `δ⁻(s)`
or `δ⁺(t)`) and directed cycles, without total-unimodularity black boxes. -/
theorem flow_decomp_paths_cycles {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (N : DiNet V A) :
    ∀ (m : ℕ) (φ : A → ℚ),
      (∀ a, 0 ≤ φ a) →
      (∀ v, v ≠ N.source → v ≠ N.sink → netOut N φ v = 0) →
      0 ≤ netOut N φ N.source →
      2 * (Finset.univ.filter fun a => φ a ≠ 0).card +
          (if 0 < netOut N φ N.source then 1 else 0) ≤ m →
      ∃ (pCount cCount : ℕ)
        (paths : Fin pCount → List A) (lam : Fin pCount → ℚ)
        (cycles : Fin cCount → List A) (mu : Fin cCount → ℚ),
        (∀ j, IsDirWalk N N.source N.sink (paths j) ∧ (paths j).Nodup ∧
          (∀ a ∈ paths j, N.head a ≠ N.source ∧ N.tail a ≠ N.sink)) ∧
        (∀ j, 0 < lam j) ∧
        (∑ j, lam j) = netOut N φ N.source ∧
        (∀ r, ∃ v, (cycles r) ≠ [] ∧ IsDirWalk N v v (cycles r)) ∧
        (∀ r, 0 < mu r) ∧
        φ = (∑ j, lam j • chiWalk (paths j)) + (∑ r, mu r • chiWalk (cycles r)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro φ hφ_nn hφ_cons hφ_src hmeasure
    let supp := Finset.univ.filter fun a : A => φ a ≠ 0
    by_cases hsupp : supp = ∅
    · have hφ0 : φ = 0 := by
        ext a; by_contra hne
        exact Finset.notMem_empty a (hsupp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩)
      subst hφ0
      refine ⟨0, 0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
        fun j => j.elim0, fun j => j.elim0, ?_, fun r => r.elim0, fun r => r.elim0, ?_⟩
      · simp [netOut]
      · simp
    · have hex_pos : ∃ a : A, 0 < φ a := by
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hsupp
        exact ⟨a, lt_of_le_of_ne (hφ_nn a) (Ne.symm (Finset.mem_filter.mp ha).2)⟩
      have use_cycle : ∀ (v : V) (C : List A),
          C ≠ [] → IsDirWalk N v v C → (∀ a ∈ C, 0 < φ a) →
          ∃ (pCount cCount : ℕ) (paths : Fin pCount → List A) (lam : Fin pCount → ℚ)
            (cycles : Fin cCount → List A) (mu : Fin cCount → ℚ),
            (∀ j, IsDirWalk N N.source N.sink (paths j) ∧ (paths j).Nodup ∧
              (∀ a ∈ paths j, N.head a ≠ N.source ∧ N.tail a ≠ N.sink)) ∧
            (∀ j, 0 < lam j) ∧ (∑ j, lam j) = netOut N φ N.source ∧
            (∀ r, ∃ v, (cycles r) ≠ [] ∧ IsDirWalk N v v (cycles r)) ∧
            (∀ r, 0 < mu r) ∧
            φ = (∑ j, lam j • chiWalk (paths j)) + (∑ r, mu r • chiWalk (cycles r)) := by
        intro v C hC_ne hC_walk hC_pos
        obtain ⟨ε, φ', hε_pos, hφ_eq, hφ'_nn, hφ'_net, hcard_lt⟩ :=
          peel_cycle_step N hφ_nn hC_ne hC_walk hC_pos
        have hm'_lt : 2 * (Finset.univ.filter fun a => φ' a ≠ 0).card +
            (if 0 < netOut N φ' N.source then 1 else 0) < m := by
          rw [hφ'_net]
          split_ifs at hmeasure ⊢ <;> omega
        obtain ⟨pc, cc, ps, lam, cs, mu, hps, hlam, hlsum, hcs, hmu, hdecomp⟩ :=
          ih _ hm'_lt φ' hφ'_nn
            (fun x hxs hxt => by rw [hφ'_net]; exact hφ_cons x hxs hxt)
            (by rw [hφ'_net]; exact hφ_src) (le_refl _)
        refine ⟨pc, cc + 1, ps, lam,
          (fun r => if h : r.val < cc then cs ⟨r.val, h⟩ else C),
          (fun r => if h : r.val < cc then mu ⟨r.val, h⟩ else ε),
          hps, hlam, by rw [hlsum, hφ'_net], fun r => ?_, fun r => ?_, ?_⟩
        · dsimp only; split_ifs with hr; exact hcs ⟨r.val, hr⟩; exact ⟨v, hC_ne, hC_walk⟩
        · dsimp only; split_ifs with hr; exact hmu ⟨r.val, hr⟩; exact hε_pos
        · have hsnoc : (∑ r : Fin (cc + 1),
              (if h : r.val < cc then mu ⟨r.val, h⟩ else ε) •
                chiWalk (if h : r.val < cc then cs ⟨r.val, h⟩ else C)) =
              (∑ r : Fin cc, mu r • chiWalk (cs r)) + ε • chiWalk C := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun r _ => by simp [r.isLt]
            · simp
          rw [hsnoc, ← add_assoc, ← hdecomp, ← hφ_eq]
      rcases eq_or_lt_of_le hφ_src with hsrc0 | hsrc_pos
      · have hzero_all : ∀ v : V, netOut N φ v = 0 := fun v => by
          by_cases hvs : v = N.source
          · rw [hvs, ← hsrc0]
          · by_cases hvt : v = N.sink
            · have hsum := sum_netOut_eq_zero N φ
              have hsub : ({N.source, N.sink} : Finset V) ⊆ Finset.univ := by simp
              rw [← Finset.sum_sdiff hsub] at hsum
              have hmid : ∑ x ∈ Finset.univ \ {N.source, N.sink}, netOut N φ x = 0 :=
                Finset.sum_eq_zero fun x hx => by
                  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                    Finset.mem_singleton, not_or, true_and] at hx
                  exact hφ_cons x hx.1 hx.2
              rw [hmid, zero_add, Finset.sum_pair N.source_ne_sink, ← hsrc0, zero_add] at hsum
              rwa [hvt]
            · exact hφ_cons v hvs hvt
        obtain ⟨v, C, hC_ne, hC_walk, hC_pos⟩ := extract_cycle_of_zero_out hφ_nn hzero_all hex_pos
        exact use_cycle v C hC_ne hC_walk hC_pos
      · have hex_s : ∃ a : A, N.tail a = N.source ∧ 0 < φ a := by
          have hout : 0 < ∑ a : A, if N.tail a = N.source then φ a else 0 := by
            have h1 : (0 : ℚ) ≤ ∑ a : A, if N.head a = N.source then φ a else 0 :=
              Finset.sum_nonneg fun a _ => by split_ifs; exact hφ_nn a; exact le_refl 0
            unfold netOut at hsrc_pos; linarith
          by_contra hno; push Not at hno
          have hle : (∑ a : A, if N.tail a = N.source then φ a else 0) ≤ 0 :=
            Finset.sum_nonpos fun a _ => by split_ifs with ha; exact hno a ha; exact le_refl 0
          linarith
        rcases extract_simple_st_or_cycle_aux hφ_nn hφ_cons (Fintype.card V) N.source [] rfl
            (fun _ h => by simp at h) (by simp [walkNodes]) N.source_ne_sink hex_s
            (by simp) with
          ⟨σ, hσ_walk, hσ_nd, hσ_pos, hσ_int⟩ | ⟨v, C, hC_ne, hC_walk, hC_pos⟩
        · let σfin : Finset A := σ.toFinset
          let mins : Finset ℚ := insert (netOut N φ N.source) (σfin.image φ)
          have hmins_ne : mins.Nonempty := ⟨netOut N φ N.source, Finset.mem_insert_self _ _⟩
          let ε : ℚ := mins.min' hmins_ne
          have hε_pos : 0 < ε := by
            dsimp only [ε]
            rcases Finset.mem_insert.mp (mins.min'_mem hmins_ne) with heq | himg
            · rwa [heq]
            · obtain ⟨a₀, ha₀, heq⟩ := Finset.mem_image.mp himg
              rw [← heq]; exact hσ_pos a₀ (List.mem_toFinset.mp ha₀)
          have hε_le_src : ε ≤ netOut N φ N.source :=
            Finset.min'_le mins _ (Finset.mem_insert_self _ _)
          have hε_le_arc : ∀ a ∈ σ, ε ≤ φ a := fun a ha =>
            Finset.min'_le mins _ (Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr ha)))
          let φ' : A → ℚ := φ - ε • chiWalk σ
          have hφ'_nn : ∀ a, 0 ≤ φ' a := fun a => by
            simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, chiWalk_of_nodup hσ_nd]
            split_ifs with ha; linarith [hε_le_arc a ha]; linarith [hφ_nn a]
          have hφ'_cons : ∀ x, x ≠ N.source → x ≠ N.sink → netOut N φ' x = 0 := fun x hxs hxt => by
            have h1 : φ' = φ + (-ε) • chiWalk σ := by ext a; simp [φ']; ring
            rw [h1, netOut_add, netOut_smul, hφ_cons x hxs hxt, netOut_chiWalk hσ_walk x]
            simp [hxs, hxt]
          have hφ'_src_eq : netOut N φ' N.source = netOut N φ N.source - ε := by
            have h1 : φ' = φ + (-ε) • chiWalk σ := by ext a; simp [φ']; ring
            rw [h1, netOut_add, netOut_smul, netOut_chiWalk hσ_walk N.source]
            simp [N.source_ne_sink]; ring
          have hsupp_sub : (Finset.univ.filter fun a => φ' a ≠ 0) ⊆ supp := by
            intro a ha
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 => ?_⟩
            have hle : φ' a ≤ φ a := by
              simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              linarith [mul_nonneg (le_of_lt hε_pos) (chiWalk_nonneg σ a)]
            rw [h0] at hle
            exact ha (le_antisymm hle (hφ'_nn a))
          have hmeas_lt : 2 * (Finset.univ.filter fun a => φ' a ≠ 0).card +
              (if 0 < netOut N φ' N.source then 1 else 0) < m := by
            dsimp only [supp] at hsupp_sub hmeasure
            rcases Finset.mem_insert.mp (mins.min'_mem hmins_ne) with heq | himg
            · have hsrc0' : netOut N φ' N.source = 0 := by
                rw [hφ'_src_eq]; dsimp only [ε]; rw [← heq, sub_self]
              have hcard_le := Finset.card_le_card hsupp_sub
              split_ifs at hmeasure ⊢ <;> linarith
            · obtain ⟨a₀, ha₀, heq⟩ := Finset.mem_image.mp himg
              have ha₀_σ : a₀ ∈ σ := List.mem_toFinset.mp ha₀
              have ha₀_zero : φ' a₀ = 0 := by
                simp only [φ', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, chiWalk_of_nodup hσ_nd]
                rw [ite_eq_left_iff.mpr (fun hn => absurd ha₀_σ hn), mul_one]
                dsimp only [ε]; rw [← heq, sub_self]
              have hssub : (Finset.univ.filter fun a => φ' a ≠ 0) ⊂
                  (Finset.univ.filter fun a => φ a ≠ 0) :=
                Finset.ssubset_iff_of_subset hsupp_sub |>.mpr
                  ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne_of_gt (hσ_pos a₀ ha₀_σ)⟩,
                   by simp [ha₀_zero]⟩
              have hcard_lt := Finset.card_lt_card hssub
              split_ifs at hmeasure ⊢ <;> omega
          obtain ⟨pc, cc, ps, lam, cs, mu, hps, hlam, hlsum, hcs, hmu, hdecomp⟩ :=
            ih _ hmeas_lt φ' hφ'_nn hφ'_cons (by linarith) (le_refl _)
          refine ⟨pc + 1, cc,
            (fun j => if h : j.val < pc then ps ⟨j.val, h⟩ else σ),
            (fun j => if h : j.val < pc then lam ⟨j.val, h⟩ else ε),
            cs, mu, fun j => ?_, fun j => ?_, ?_, hcs, hmu, ?_⟩
          · dsimp only; split_ifs with hj; exact hps ⟨j.val, hj⟩; exact ⟨hσ_walk, hσ_nd, hσ_int⟩
          · dsimp only; split_ifs with hj; exact hlam ⟨j.val, hj⟩; exact hε_pos
          · rw [Fin.sum_univ_castSucc]
            have hs : ∑ j : Fin pc,
                (if h : j.castSucc.val < pc then lam ⟨j.castSucc.val, h⟩ else ε) =
                ∑ j : Fin pc, lam j :=
              Finset.sum_congr rfl fun j _ => by simp [j.isLt]
            have hl : (if h : (Fin.last pc).val < pc then lam ⟨(Fin.last pc).val, h⟩ else ε) =
                ε := by simp
            rw [hs, hl, hlsum, hφ'_src_eq]
            ring
          · have hsnoc : (∑ j : Fin (pc + 1),
                (if h : j.val < pc then lam ⟨j.val, h⟩ else ε) •
                  chiWalk (if h : j.val < pc then ps ⟨j.val, h⟩ else σ)) =
                (∑ j : Fin pc, lam j • chiWalk (ps j)) + ε • chiWalk σ := by
              rw [Fin.sum_univ_castSucc]
              congr 1
              · refine Finset.sum_congr rfl fun j _ => by simp [j.isLt]
              · simp
            rw [hsnoc, add_right_comm, ← hdecomp]
            ext a; simp [φ']
        · exact use_cycle v C hC_ne hC_walk hC_pos

/-- In an acyclic network `N`, `flowPoly N 1` equals the convex hull of `s-t` path
characteristic vectors (zero total-unimodularity black-box). -/
theorem flowPoly_eq_conv_stPaths {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {N : DiNet V A} (hacyc : IsAcyclic N) :
    flowPoly N 1 = convexHull ℚ (chiWalk '' {σ : List A | IsDirWalk N N.source N.sink σ}) := by
  apply Set.Subset.antisymm
  · intro φ hφ
    obtain ⟨pc, cc, ps, lam, cs, _, hps, hlam, hlsum, hcs, _, hdecomp⟩ :=
      flow_decomp_paths_cycles N (2 * Fintype.card A + 1) φ hφ.1 hφ.2.1
        (by rw [hφ.2.2]; norm_num)
        (by have := Finset.card_le_univ (Finset.univ.filter fun a => φ a ≠ 0)
            split_ifs <;> omega)
    have hcc0 : cc = 0 := by
      by_contra hne
      obtain ⟨v, hv_ne, hv_walk⟩ := hcs ⟨0, Nat.pos_of_ne_zero hne⟩
      exact hacyc (cs ⟨0, Nat.pos_of_ne_zero hne⟩) v hv_ne hv_walk
    subst hcc0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hdecomp
    rw [hdecomp]
    rw [hφ.2.2] at hlsum
    exact (convex_convexHull ℚ _).sum_mem (fun j _ => le_of_lt (hlam j)) hlsum
      (fun j _ => subset_convexHull ℚ _ ⟨ps j, (hps j).1, rfl⟩)
  · refine convexHull_min ?_ (flowPoly_convex N 1)
    rintro _ ⟨σ, hσ, rfl⟩
    exact chiWalk_mem_flowPoly hσ

/-- Scaling `flowPoly N k` (`0 < k`) to `flowPoly N 1` via linear rescaling of `π`. -/
theorem rescale_uncapFlowEF {V A : Type} [Fintype A] [DecidableEq V] {d : ℕ}
    {P : Set (Fin d → ℚ)} {N : DiNet V A} {k : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)} (hEF : IsUncapFlowEF P N k π) :
    IsUncapFlowEF P N 1 (k • π) := by
  refine ⟨zero_lt_one, ?_⟩
  ext x
  simp only [Set.mem_image, LinearMap.smul_apply]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    have hmem : k • φ ∈ flowPoly N k :=
      ⟨fun a => mul_nonneg (le_of_lt hEF.1) (hφ.1 a),
       fun v hvs hvt => by rw [netOut_smul, hφ.2.1 v hvs hvt, mul_zero],
       by rw [netOut_smul, hφ.2.2, mul_one]⟩
    rw [← hEF.2]
    exact ⟨k • φ, hmem, by rw [map_smul]⟩
  · intro hx
    rw [← hEF.2] at hx
    rcases hx with ⟨φ, hφ, rfl⟩
    refine ⟨k⁻¹ • φ, ⟨fun a => mul_nonneg (inv_nonneg.mpr (le_of_lt hEF.1)) (hφ.1 a),
      fun v hvs hvt => by rw [netOut_smul, hφ.2.1 v hvs hvt, mul_zero],
      by rw [netOut_smul, hφ.2.2, inv_mul_cancel₀ (ne_of_gt hEF.1)]⟩,
      by rw [map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hEF.1), one_smul]⟩

end NetworksAndFlows

/-! ## Section 2: Regular-Language `0/1` Polytopes (Proposition 1) -/

section Proposition1

/-- `0/1` rational vector encoded by a length-`n` Boolean word `w : Fin n → Bool`. -/
def boolWordVec {n : ℕ} (w : Fin n → Bool) : Fin n → ℚ :=
  fun i => if w i then 1 else 0

/-- The `0/1` regular-language polytope `P_n(L(M))` for `M : RS59DFA Q Bool`. -/
def dfaPolytope {Q : Type} (M : RS59DFA Q Bool) (n : ℕ) : Set (Fin n → ℚ) :=
  convexHull ℚ {x : Fin n → ℚ | ∃ w : Fin n → Bool,
    M.accepts (List.ofFn w) ∧ x = boolWordVec w}

/-- Node type of the layered DFA network: `none` = source, `some (none)` = sink,
`some (some (q, i))` = state `q` at layer `i + 1` (`0 ≤ i < n - 1`). -/
abbrev DFANode (Q : Type) (n : ℕ) : Type :=
  Option (Option (Q × Fin (n - 1)))

/-- Valid transitions in `dfaNet M n` indexed as a subtype of `Fin n × Q × Bool`. -/
def DFAArcPred {Q : Type} (M : RS59DFA Q Bool) (n : ℕ) (p : Fin n × Q × Bool) : Prop :=
  (p.1.val = 0 → p.2.1 = M.start) ∧
  (p.1.val + 1 = n → M.accept (M.step p.2.1 p.2.2) = true)

instance {Q : Type} [DecidableEq Q] (M : RS59DFA Q Bool) (n : ℕ) :
    DecidablePred (DFAArcPred M n) :=
  fun _ => inferInstanceAs (Decidable ((_ → _) ∧ (_ → _)))

/-- Arc type of `dfaNet M n`, having cardinality at most `2 * |Q| * n`. -/
abbrev DFAArc {Q : Type} (M : RS59DFA Q Bool) (n : ℕ) : Type :=
  {p : Fin n × Q × Bool // DFAArcPred M n p}

/-- Layered acyclic DFA network `N(M, n)` (`1 ≤ n`). -/
def dfaNet {Q : Type} (M : RS59DFA Q Bool) (n : ℕ) (_hn : 1 ≤ n) :
    DiNet (DFANode Q n) (DFAArc M n) where
  tail a :=
    if h0 : a.1.1.val = 0 then none
    else some (some (a.1.2.1, ⟨a.1.1.val - 1, by omega⟩))
  head a :=
    if hlast : a.1.1.val + 1 = n then some none
    else some (some (M.step a.1.2.1 a.1.2.2, ⟨a.1.1.val, by omega⟩))
  source := none
  sink := some none
  source_ne_sink := by simp

/-- Linear projection from `dfaNet M n` flows to `ℚ^n`, reading the label `b` at step `i`. -/
def dfaProj {Q : Type} [Fintype Q] [DecidableEq Q] (M : RS59DFA Q Bool) (n : ℕ) :
    (DFAArc M n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun φ i := ∑ a : DFAArc M n, if a.1.1 = i ∧ a.1.2.2 = true then φ a else 0
  map_add' φ₁ φ₂ := by
    ext i; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  map_smul' c φ := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

-- Layer potential of a node in `dfaNet M n` (`0` at source, `i+1` at layer `i`, `n` at sink).
private def dfaLayer {Q : Type} (n : ℕ) : DFANode Q n → ℕ
  | none => 0
  | some none => n
  | some (some (_, i)) => i.val + 1

private theorem dfaNet_layer_step {Q : Type} (M : RS59DFA Q Bool) (n : ℕ) (hn : 1 ≤ n)
    (a : DFAArc M n) :
    dfaLayer n ((dfaNet M n hn).tail a) = a.1.1.val ∧
    dfaLayer n ((dfaNet M n hn).head a) = a.1.1.val + 1 := by
  constructor
  · dsimp [dfaNet]; split_ifs with h0; simp [dfaLayer, h0]; simp [dfaLayer]; omega
  · dsimp [dfaNet]; split_ifs with hl; simp [dfaLayer, hl]; simp [dfaLayer]

/-- `dfaNet M n` is strictly acyclic by monotone layer index. -/
theorem dfaNet_isAcyclic {Q : Type} (M : RS59DFA Q Bool) (n : ℕ) (hn : 1 ≤ n) :
    IsAcyclic (dfaNet M n hn) := by
  have hwalk_le : ∀ {u v : DFANode Q n} {w : List (DFAArc M n)},
      IsDirWalk (dfaNet M n hn) u v w → dfaLayer n u + w.length = dfaLayer n v := by
    intro u v w hw
    induction w generalizing u with
    | nil => cases hw; simp
    | cons a rest ih =>
      have hstep := dfaNet_layer_step M n hn a
      have h1 : dfaLayer n u = a.1.1.val := by rw [← hw.1, hstep.1]
      have h2 := ih hw.2
      rw [hstep.2] at h2
      simp only [List.length_cons]; omega
  intro w v hw_ne hw
  have h := hwalk_le hw
  cases w with
  | nil => exact absurd rfl hw_ne
  | cons _ _ => simp at h

/-- **Proposition 1 (Fiorini–Pashkovich 2013/2015, `§3.2`):** For any DFA `M` over `{0, 1}` and
any `n ≥ 1`, `dfaPolytope M n` admits an `s-t` path extended formulation of size at most
`2 * |Q| * n`. -/
theorem prop1_dfa_stPath_ef {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RS59DFA Q Bool) (n : ℕ) (hn : 1 ≤ n) :
    IsSTPathEF (dfaPolytope M n) (dfaNet M n hn) (dfaProj M n) ∧
    Fintype.card (DFAArc M n) ≤ 2 * Fintype.card Q * n := by
  have hcard : Fintype.card (DFAArc M n) ≤ 2 * Fintype.card Q * n := by
    calc Fintype.card (DFAArc M n)
        ≤ Fintype.card (Fin n × Q × Bool) := Fintype.card_subtype_le _
      _ = n * (Fintype.card Q * 2) := by simp [Fintype.card_prod]
      _ = 2 * Fintype.card Q * n := by ring
  refine ⟨⟨dfaNet_isAcyclic M n hn, ?_⟩, hcard⟩
  rw [flowPoly_eq_conv_stPaths (dfaNet_isAcyclic M n hn)]
  have hconv_img : (dfaProj M n) '' convexHull ℚ
        (chiWalk '' {σ : List (DFAArc M n) |
          IsDirWalk (dfaNet M n hn) (dfaNet M n hn).source (dfaNet M n hn).sink σ}) =
      convexHull ℚ ((dfaProj M n ∘ chiWalk) ''
        {σ : List (DFAArc M n) |
          IsDirWalk (dfaNet M n hn) (dfaNet M n hn).source (dfaNet M n hn).sink σ}) := by
    rw [LinearMap.image_convexHull, Set.image_image]; rfl
  rw [hconv_img]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    have hlayer : ∀ {u v : DFANode Q n} {w : List (DFAArc M n)},
        IsDirWalk (dfaNet M n hn) u v w →
        ∀ k (hk : k < w.length), (w[k]).1.1.val = dfaLayer n u + k := by
      intro u v w hw
      induction w generalizing u with
      | nil => intro k hk; simp at hk
      | cons a rest ih =>
        intro k hk
        have hst := dfaNet_layer_step M n hn a
        cases k with
        | zero => simp [← hw.1, hst.1]
        | succ k =>
          have h2 := ih hw.2 k (by simpa using hk)
          have hu : dfaLayer n u = a.1.1.val := by rw [← hw.1, hst.1]
          rw [hst.2] at h2
          rw [hu]
          simp only [List.getElem_cons_succ]
          omega
    have hlen_σ : σ.length = n := by
      have hwl : ∀ {u v : DFANode Q n} {w : List (DFAArc M n)},
          IsDirWalk (dfaNet M n hn) u v w → dfaLayer n u + w.length = dfaLayer n v := by
        intro u v w hw
        induction w generalizing u with
        | nil => cases hw; simp
        | cons a _ ih =>
          have hst := dfaNet_layer_step M n hn a
          have hu : dfaLayer n u = a.1.1.val := by rw [← hw.1, hst.1]
          have h2 := ih hw.2; rw [hst.2] at h2; simp only [List.length_cons]; omega
      simpa [dfaNet, dfaLayer] using hwl hσ
    let w : Fin n → Bool := fun i => (σ[i.val]'(by rw [hlen_σ]; exact i.isLt)).1.2.2
    have hw_idx : ∀ i : Fin n, (σ[i.val]'(by rw [hlen_σ]; exact i.isLt)).1.1 = i := fun i => by
      ext; simpa [dfaNet, dfaLayer] using hlayer hσ i.val (by rw [hlen_σ]; exact i.isLt)
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (dfaNet_isAcyclic M n hn) hσ
    have hw_len : (List.ofFn w).length = n := List.length_ofFn
    have hstate : ∀ k (hk : k ≤ n),
        ∃ u : DFANode Q n,
          IsDirWalk (dfaNet M n hn) (dfaNet M n hn).source u (σ.take k) ∧
          (∀ h0 : k = 0, u = none) ∧
          (∀ (hpos : 0 < k) (hlt : k < n),
            u = some (some (M.evalFrom M.start ((List.ofFn w).take k), ⟨k - 1, by omega⟩))) ∧
          (∀ hfull : k = n, u = some none ∧ M.accepts (List.ofFn w)) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨none, rfl, fun _ => rfl, fun h _ => by omega, fun h => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨u_prev, hp_prev, _, hmid_prev, _⟩ := ih (by omega)
        have hlt_len : k < σ.length := by rw [hlen_σ]; omega
        let a_k : DFAArc M n := σ[k]'hlt_len
        have ha_idx : a_k.1.1 = ⟨k, hk⟩ := hw_idx ⟨k, hk⟩
        have htake_succ : σ.take (k + 1) = σ.take k ++ [a_k] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlt_len]; rfl
        obtain ⟨u', hu'_1, hu'_2⟩ := isDirWalk_take_drop hσ k (by omega)
        have hu'_eq : u' = u_prev := isDirWalk_det hu'_1 hp_prev
        rw [hu'_eq, List.drop_eq_getElem_cons hlt_len] at hu'_2
        have htail_k : (dfaNet M n hn).tail a_k = u_prev := hu'_2.1
        have hq_eq : a_k.1.2.1 = M.evalFrom M.start ((List.ofFn w).take k) := by
          cases k with
          | zero =>
            simp only [List.take_zero, RS59DFA.evalFrom_nil]
            exact a_k.2.1 (by simp [ha_idx])
          | succ m =>
            rw [hmid_prev (by omega) (by omega)] at htail_k
            have hne0 : a_k.1.1.val ≠ 0 := by simp [ha_idx]
            have htail_eq : (dfaNet M n hn).tail a_k =
                some (some (a_k.1.2.1, ⟨a_k.1.1.val - 1, by omega⟩)) := by
              dsimp [dfaNet]; simp only [hne0, ↓reduceDIte]
            rw [htail_eq] at htail_k
            injection htail_k with h1
            injection h1 with h2
            exact (Prod.ext_iff.mp h2).1
        have heval_succ : M.evalFrom M.start ((List.ofFn w).take (k + 1)) =
            M.step a_k.1.2.1 a_k.1.2.2 := by
          have hlt_of : k < (List.ofFn w).length := by rw [hw_len]; omega
          have htk : (List.ofFn w).take (k + 1) =
              (List.ofFn w).take k ++ [(List.ofFn w)[k]'hlt_of] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hlt_of]; rfl
          rw [htk, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil, ← hq_eq]
          simp [w, a_k]
        refine ⟨(dfaNet M n hn).head a_k, ?_, fun h => by omega, fun _ hlt => ?_, fun hfull => ?_⟩
        · rw [htake_succ]; exact isDirWalk_append hp_prev ⟨htail_k, rfl⟩
        · have hne_last : a_k.1.1.val + 1 ≠ n := by simp [ha_idx]; omega
          dsimp [dfaNet]
          split_ifs with hl
          · exact absurd hl hne_last
          · rw [heval_succ]
            have hidx_v : a_k.1.1.val = k := by simp [ha_idx]
            simp [hidx_v]
        · have hlast : a_k.1.1.val + 1 = n := by simp [ha_idx]; exact hfull
          have hhead_sink : (dfaNet M n hn).head a_k = some none := by
            dsimp [dfaNet]; simp only [hlast, ↓reduceDIte]
          refine ⟨hhead_sink, ?_⟩
          have htake_full : (List.ofFn w).take (k + 1) = List.ofFn w :=
            List.take_of_length_le (by rw [hw_len, hfull])
          unfold RS59DFA.accepts RS59DFA.eval
          rw [← htake_full, heval_succ]
          exact a_k.2.2 hlast
    obtain ⟨_, _, _, _, hfull⟩ := hstate n (le_refl n)
    refine ⟨w, (hfull rfl).2, ?_⟩
    ext i
    simp only [dfaProj, LinearMap.coe_mk, AddHom.coe_mk, boolWordVec]
    have hin : σ[i.val]'(by rw [hlen_σ]; exact i.isLt) ∈ σ := List.getElem_mem _
    rw [Finset.sum_eq_single (σ[i.val]'(by rw [hlen_σ]; exact i.isLt))]
    · simp only [hw_idx i, true_and, chiWalk_of_nodup hnd_σ, hin, ↓reduceIte]
      cases hb : (σ[i.val]'(by rw [hlen_σ]; exact i.isLt)).1.2.2 <;> simp [w, hb]
    · intro a _ hne
      split_ifs with hcond
      · by_cases ha_mem : a ∈ σ
        · exfalso
          obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem ha_mem
          have hk_i : k = i.val := by
            have heq := hw_idx ⟨k, by rw [← hlen_σ]; exact hk_lt⟩
            rw [hk_eq, hcond.1] at heq
            exact (congrArg Fin.val heq).symm
          subst hk_i; exact hne hk_eq.symm
        · rw [chiWalk_of_nodup hnd_σ]; simp [ha_mem]
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · rintro ⟨w, hw_acc, rfl⟩
    have hw_len : (List.ofFn w).length = n := List.length_ofFn
    let harcs : ∀ (k : ℕ) (hk : k < n), DFAArc M n := fun k hk =>
      ⟨(⟨k, hk⟩, M.evalFrom M.start ((List.ofFn w).take k), w ⟨k, hk⟩),
        fun h0 => by subst h0; simp,
        fun hlast => by
          have hk1 : k + 1 = n := hlast
          have hk_lt : k < (List.ofFn w).length := by rw [hw_len]; exact hk
          have h1 : (List.ofFn w).take (k + 1) =
              (List.ofFn w).take k ++ [(List.ofFn w)[k]'hk_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]; rfl
          have h2 : (List.ofFn w)[k]'hk_lt = w ⟨k, hk⟩ := by simp
          have htk : (List.ofFn w).take k ++ [w ⟨k, hk⟩] = List.ofFn w := by
            rw [← h2, ← h1, List.take_of_length_le (by rw [hw_len, hk1])]
          have hev_lhs : M.step (M.evalFrom M.start ((List.ofFn w).take k)) (w ⟨k, hk⟩) =
              M.evalFrom M.start ((List.ofFn w).take k ++ [w ⟨k, hk⟩]) := by
            rw [RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
          rw [hev_lhs, htk]
          exact hw_acc⟩
    let σ : List (DFAArc M n) := List.ofFn fun i : Fin n => harcs i.val i.isLt
    have hwalk : ∀ (m k : ℕ) (hk : k ≤ n), k + m = n →
        IsDirWalk (dfaNet M n hn)
          (if h0 : k = 0 then none
           else if hk_lt : k < n then
             some (some (M.evalFrom M.start ((List.ofFn w).take k), ⟨k - 1, by omega⟩))
           else some none)
          (dfaNet M n hn).sink (σ.drop k) := by
      intro m
      induction m with
      | zero =>
        intro k hk hsum
        have hkn : k = n := by omega
        have hne0 : k ≠ 0 := by omega
        have hnlt : ¬ (k < n) := by omega
        rw [List.drop_of_length_le (by simp [σ, hkn])]
        simp only [hne0, hnlt, ↓reduceDIte]
        rfl
      | succ m ih =>
        intro k hk hsum
        have hk_lt : k < n := by omega
        have hdrop : σ.drop k = harcs k hk_lt :: σ.drop (k + 1) := by
          have hlen : k < σ.length := by simp [σ]; exact hk_lt
          simpa [σ] using List.drop_eq_getElem_cons hlen
        rw [hdrop]
        refine ⟨?_, ?_⟩
        · dsimp [dfaNet, harcs]
          by_cases h0 : k = 0
          · simp [h0]
          · simp [h0, hk_lt]
        · by_cases hk1 : k + 1 = n
          · have hhead : (dfaNet M n hn).head (harcs k hk_lt) = some none := by
              dsimp [dfaNet, harcs]; simp [hk1]
            rw [hhead, List.drop_of_length_le (by simp [σ, hk1])]
            rfl
          · have hk1_lt : k + 1 < n := by omega
            have hhead : (dfaNet M n hn).head (harcs k hk_lt) =
                some (some (M.evalFrom M.start ((List.ofFn w).take (k + 1)), ⟨k, by omega⟩)) := by
              dsimp [dfaNet, harcs]
              simp only [hk1, ↓reduceDIte]
              congr 3
              have hlt_of : k < (List.ofFn w).length := by rw [hw_len]; exact hk_lt
              have htk : (List.ofFn w).take (k + 1) =
                  (List.ofFn w).take k ++ [(List.ofFn w)[k]'hlt_of] := by
                rw [List.take_add_one, List.getElem?_eq_getElem hlt_of]; rfl
              rw [htk, RS59DFA.evalFrom_append, RS59DFA.evalFrom_cons, RS59DFA.evalFrom_nil]
              simp
            rw [hhead]
            have hih := ih (k + 1) (by omega) (by omega)
            have hne0 : k + 1 ≠ 0 := by omega
            simpa [hne0, hk1_lt] using hih
    have hσ_walk : IsDirWalk (dfaNet M n hn) (dfaNet M n hn).source (dfaNet M n hn).sink σ := by
      simpa [dfaNet] using hwalk n 0 (Nat.zero_le n) (zero_add n)
    have hnd_σ := nodup_of_isDirWalk_of_isAcyclic (dfaNet_isAcyclic M n hn) hσ_walk
    refine ⟨σ, hσ_walk, ?_⟩
    ext i
    simp only [dfaProj, LinearMap.coe_mk, AddHom.coe_mk, boolWordVec]
    have hi_mem : harcs i.val i.isLt ∈ σ := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [Finset.sum_eq_single (harcs i.val i.isLt)]
    · simp only [harcs, true_and, chiWalk_of_nodup hnd_σ, hi_mem, ↓reduceIte]
    · intro a _ hne
      split_ifs with hcond
      · by_cases ha_mem : a ∈ σ
        · exfalso
          obtain ⟨j, hj⟩ := List.mem_ofFn.mp ha_mem
          have hij : j = i := by
            have heq := congrArg (fun x : DFAArc M n => x.1.1) hj
            rw [hcond.1] at heq; exact heq
          subst hij; exact hne hj.symm
        · rw [chiWalk_of_nodup hnd_σ]; simp [ha_mem]
      · rfl
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

end Proposition1

/-! ## Section 3: `[FP13-E1]` Erratum Witnesses and Repaired Lemmas 2 & 3 -/

section Lemmas2And3

/-- **`[FP13-E1]` Counterexample Witness #1 (Nonnegative Projection & SCC Refutation):**
With `N = ({s, t}, {(s,t), (t,s)})`, `k = 1`, and `π(φ₁, φ₂) = φ₁ - φ₂`, we have
`P = π(Q) = {1} ⊆ ℚ^1_+` (nonempty, bounded, `P ≠ {0}`), yet:
1. `s` and `t` lie in the same strongly connected component despite `P ≠ {0}`;
2. `ψ = (0, 1)` satisfies `F ψ = 0, ψ ≥ 0, M ψ < 0` with negative flow value `-1 < 0` (cannot scale);
3. NO nonnegative linear projection `π' : ℚ^2 → ℚ^1` satisfies `π'(Q) = {1}`. -/
theorem fp13_e1_nonneg_refutation :
    let N : DiNet Bool Bool :=
      { tail := fun a => a, head := fun a => !a, source := false, sink := true,
        source_ne_sink := by decide }
    let π : (Bool → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
      { toFun := fun φ _ => φ false - φ true
        map_add' := fun φ₁ φ₂ => by ext; simp; ring
        map_smul' := fun c φ => by ext; simp; ring }
    let Q := flowPoly N 1
    let P : Set (Fin 1 → ℚ) := {fun _ => 1}
    let ψ : Bool → ℚ := fun b => if b then 1 else 0
    (∀ x ∈ P, ∀ i, 0 ≤ x i) ∧
    IsBounded P ∧
    P ≠ {0} ∧
    π '' Q = P ∧
    (∃ w₁ w₂ : List Bool, w₁ ≠ [] ∧ w₂ ≠ [] ∧
      IsDirWalk N N.source N.sink w₁ ∧ IsDirWalk N N.sink N.source w₂) ∧
    ((∀ a, 0 ≤ ψ a) ∧ (∀ v, v ≠ N.source → v ≠ N.sink → netOut N ψ v = 0) ∧
      π ψ 0 < 0 ∧ netOut N ψ N.source < 0) ∧
    (∀ π' : (Bool → ℚ) →ₗ[ℚ] (Fin 1 → ℚ), IsNonnegProj π' → π' '' Q ≠ P) := by
  intro N π Q P ψ
  refine ⟨fun _ hx _ => by simp only [P, Set.mem_singleton_iff] at hx; rw [hx]; norm_num,
    ⟨1, fun x hx _ => by simp only [P, Set.mem_singleton_iff] at hx; rw [hx]; norm_num⟩,
    fun h => by
      have h1 : (fun _ : Fin 1 => (1 : ℚ)) ∈ ({0} : Set (Fin 1 → ℚ)) := by rw [← h]; rfl
      have := congrFun h1 0; norm_num at this,
    ?_,
    ⟨[false], [true], by decide, by decide, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩,
    ⟨fun a => by cases a <;> norm_num [ψ],
      fun v hs ht => by cases v; exact absurd rfl hs; exact absurd rfl ht,
      by norm_num [π, ψ], by norm_num [N, netOut, ψ]⟩,
    ?_⟩
  · ext x
    simp only [Set.mem_image, P, Set.mem_singleton_iff]
    constructor
    · rintro ⟨φ, hφ, rfl⟩; ext _
      have hs := hφ.2.2
      simp only [N, netOut, Fintype.sum_bool] at hs
      simpa [π] using hs
    · intro hx
      refine ⟨fun b => if b then 0 else 1, ⟨fun a => by cases a <;> norm_num,
        fun v hs ht => by cases v; exact absurd rfl hs; exact absurd rfl ht,
        by simp [N, netOut]⟩, by ext _; rw [hx]; simp [π]⟩
  · intro π' hnn hEq
    have hmem : ∀ r : ℚ, 0 ≤ r → (fun b : Bool => if b then r else 1 + r) ∈ Q := fun r hr =>
      ⟨fun a => by cases a <;> simp <;> linarith,
       fun v hs ht => by cases v; exact absurd rfl hs; exact absurd rfl ht,
       by simp [N, netOut]⟩
    have h0 : π' (fun b => if b then 0 else 1) 0 = 1 := by
      have hm : π' (fun b => if b then 0 else 1) ∈ P := by
        rw [← hEq]
        exact ⟨fun b => if b then 0 else 1 + 0, hmem 0 (le_refl 0),
          congrArg π' (funext fun b => by cases b <;> norm_num)⟩
      exact congrFun (Set.mem_singleton_iff.mp hm) 0
    have h1 : π' (fun b => if b then 1 else 2) 0 = 1 := by
      have hm : π' (fun b => if b then 1 else 2) ∈ P := by
        rw [← hEq]
        exact ⟨fun b => if b then 1 else 1 + 1, hmem 1 zero_le_one,
          congrArg π' (funext fun b => by cases b <;> norm_num)⟩
      exact congrFun (Set.mem_singleton_iff.mp hm) 0
    rw [proj_apply_eq_sum] at h0 h1
    simp only [Fintype.sum_bool] at h0 h1
    have hp0 := hnn 0 false
    have hp1 := hnn 0 true
    norm_num at h0 h1
    linarith

/-- **`[FP13-E1]` Counterexample Witness #2 (Empty Polytope):** When `N` has no `s-t` path
(`A = {(t, s)}`), `Q = ∅` and `P = ∅ ⊆ ℚ^1_+`, yet `ψ = (1)` satisfies `F ψ = 0, ψ ≥ 0, M ψ < 0`
while `netOut N ψ s = -1 < 0`. -/
theorem fp13_e1_empty_refutation :
    let N : DiNet Bool Unit :=
      { tail := fun _ => true, head := fun _ => false, source := false, sink := true,
        source_ne_sink := by decide }
    let π : (Unit → ℚ) →ₗ[ℚ] (Fin 1 → ℚ) :=
      { toFun := fun φ _ => -φ (), map_add' := fun _ _ => by ext; simp; ring,
        map_smul' := fun _ _ => by ext; simp }
    let Q := flowPoly N 1
    let ψ : Unit → ℚ := fun _ => 1
    Q = ∅ ∧ (∀ a, 0 ≤ ψ a) ∧ (∀ v, v ≠ N.source → v ≠ N.sink → netOut N ψ v = 0) ∧
      π ψ 0 < 0 ∧ netOut N ψ N.source < 0 := by
  intro N π Q ψ
  refine ⟨Set.eq_empty_of_forall_notMem fun φ hφ => ?_,
    fun _ => zero_le_one, fun v hs ht => by cases v; exact absurd rfl hs; exact absurd rfl ht,
    by norm_num [π, ψ], by norm_num [N, netOut, ψ]⟩
  have h1 := hφ.1 ()
  have h2 := hφ.2.2
  simp [N, netOut] at h2
  linarith

-- Shared helper: any recession direction with `netOut = 0` everywhere projects to `0` when
-- `π '' flowPoly N k = P` is bounded.
private theorem proj_rec_eq_zero_of_isBounded {V A : Type} [Fintype A] [DecidableEq V] {d : ℕ}
    {P : Set (Fin d → ℚ)} (hbnd : IsBounded P) {N : DiNet V A} {k : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)} (hImg : π '' flowPoly N k = P)
    {φ₀ c : A → ℚ} (hφ₀ : φ₀ ∈ flowPoly N k) (hc_nn : ∀ a, 0 ≤ c a)
    (hc_zero : ∀ v, netOut N c v = 0) : π c = 0 := by
  rcases hbnd with ⟨M, hM⟩
  ext i
  by_contra hne
  let u := π c i
  let K : ℚ := (M + |π φ₀ i| + 1) / |u|
  have hK_nn : 0 ≤ K := by
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (π φ₀ i)) (hM (π φ₀) (hImg ▸ ⟨φ₀, hφ₀, rfl⟩) i)
    exact div_nonneg (by positivity) (abs_nonneg u)
  have hmem_flow : φ₀ + K • c ∈ flowPoly N k :=
    ⟨fun a => add_nonneg (hφ₀.1 a) (mul_nonneg hK_nn (hc_nn a)),
     fun v hvs hvt => by
       rw [netOut_add, netOut_smul, hφ₀.2.1 v hvs hvt, hc_zero v, mul_zero, add_zero],
     by rw [netOut_add, netOut_smul, hφ₀.2.2, hc_zero N.source, mul_zero, add_zero]⟩
  have hmemP : π (φ₀ + K • c) ∈ P := by rw [← hImg]; exact ⟨φ₀ + K • c, hmem_flow, rfl⟩
  have hbi := hM _ hmemP i
  rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hbi
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hku : K * u = -(M + |π φ₀ i| + 1) := by
      have hne0 : u ≠ 0 := hne
      dsimp only [K, u] at *; rw [abs_of_neg hlt]; field_simp [hne0]
    have htri := neg_le_abs (π φ₀ i + K * u)
    have hle_abs : π φ₀ i ≤ |π φ₀ i| := le_abs_self _
    linarith
  · have hku : K * u = M + |π φ₀ i| + 1 := by
      dsimp only [K, u]; rw [abs_of_pos hgt, div_mul_cancel₀ _ (ne_of_gt hgt)]
    have htri := le_abs_self (π φ₀ i + K * u)
    have hle_abs : -π φ₀ i ≤ |π φ₀ i| := neg_le_abs _
    linarith

private theorem sum_subtype_ite {A : Type} [Fintype A] [DecidableEq A] (p : A → Prop)
    [DecidablePred p] (f : {a : A // p a} → ℚ) :
    (∑ a : {a : A // p a}, f a) = ∑ a : A, if h : p a then f ⟨a, h⟩ else 0 := by
  have hbij : (∑ a : {a : A // p a}, f a) =
      ∑ a ∈ Finset.univ.filter p, if h : p a then f ⟨a, h⟩ else 0 :=
    Finset.sum_bij (fun a _ => a.1)
      (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun a ha => ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
      (fun a _ => by simp [a.2])
  rw [hbij, Finset.sum_filter]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : p a <;> simp [h]

private theorem netOut_subtype_ext {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (tail head : A → V) (p : A → Prop) [DecidablePred p]
    (φ' : {a : A // p a} → ℚ) (v : V) :
    (∑ a : A, if tail a = v then (if h : p a then φ' ⟨a, h⟩ else 0) else 0) -
      (∑ a : A, if head a = v then (if h : p a then φ' ⟨a, h⟩ else 0) else 0) =
    (∑ a : {a : A // p a}, if tail a.1 = v then φ' a else 0) -
      (∑ a : {a : A // p a}, if head a.1 = v then φ' a else 0) := by
  congr 1 <;>
  · rw [sum_subtype_ite p]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> rfl

private theorem extend_single_subtype {B : Type} [DecidableEq B] (p : B → Prop)
    [DecidablePred p] (a : {b : B // p b}) :
    (fun b => if h : p b then (Pi.single a (1 : ℚ) : {b : B // p b} → ℚ) ⟨b, h⟩ else 0) =
      Pi.single a.1 (1 : ℚ) := by
  ext b
  by_cases hb : p b
  · split_ifs
    simp only [Pi.single_apply]
    by_cases h2 : b = a.1
    · simp [h2]
    · have h1 : (⟨b, hb⟩ : {b : B // p b}) ≠ a := fun hc => h2 (congrArg Subtype.val hc)
      simp [h1, h2]
  · split_ifs
    simp only [Pi.single_apply]
    split_ifs with heqb
    · exact absurd (heqb ▸ a.2) hb
    · rfl

/-- Interior arc predicate excluding `δ⁻(s)` (`head a = s`) and `δ⁺(t)` (`tail a = t`). -/
def ValidIntArc {V A : Type} (N : DiNet V A) (a : A) : Prop :=
  N.head a ≠ N.source ∧ N.tail a ≠ N.sink

instance {V A : Type} [DecidableEq V] (N : DiNet V A) : DecidablePred (ValidIntArc N) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Network obtained by deleting all arcs entering `s` or leaving `t`. -/
def stripBoundaryArcs {V A : Type} (N : DiNet V A) :
    DiNet V {a : A // ValidIntArc N a} where
  tail a := N.tail a.1
  head a := N.head a.1
  source := N.source
  sink := N.sink
  source_ne_sink := N.source_ne_sink

/-- Restriction of a linear projection `π` to `stripBoundaryArcs N`. -/
def stripProj {V A : Type} [DecidableEq V] {d : ℕ}
    (N : DiNet V A) (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) :
    ({a : A // ValidIntArc N a} → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun φ := π fun a => if h : ValidIntArc N a then φ ⟨a, h⟩ else 0
  map_add' φ₁ φ₂ := by
    have heq : (fun a => if h : ValidIntArc N a then (φ₁ + φ₂) ⟨a, h⟩ else 0) =
        (fun a => if h : ValidIntArc N a then φ₁ ⟨a, h⟩ else 0) +
        (fun a => if h : ValidIntArc N a then φ₂ ⟨a, h⟩ else 0) := by
      ext a; by_cases h : ValidIntArc N a <;> simp [h]
    rw [heq, map_add]
  map_smul' c φ := by
    have heq : (fun a => if h : ValidIntArc N a then (c • φ) ⟨a, h⟩ else 0) =
        c • (fun a => if h : ValidIntArc N a then φ ⟨a, h⟩ else 0) := by
      ext a; by_cases h : ValidIntArc N a <;> simp [h]
    rw [heq, map_smul]; rfl

private theorem netOut_extendByZero {V A : Type} [Fintype A] [DecidableEq V] [DecidableEq A]
    (N : DiNet V A) (φ' : {a : A // ValidIntArc N a} → ℚ) (v : V) :
    netOut N (fun a => if h : ValidIntArc N a then φ' ⟨a, h⟩ else 0) v =
      netOut (stripBoundaryArcs N) φ' v := by
  change (∑ a : A, if N.tail a = v then (if h : ValidIntArc N a then φ' ⟨a, h⟩ else 0) else 0) -
      (∑ a : A, if N.head a = v then (if h : ValidIntArc N a then φ' ⟨a, h⟩ else 0) else 0) =
    (∑ a : {a : A // ValidIntArc N a}, if N.tail a.1 = v then φ' a else 0) -
      (∑ a : {a : A // ValidIntArc N a}, if N.head a.1 = v then φ' a else 0)
  exact netOut_subtype_ext N.tail N.head (ValidIntArc N) φ' v

/-- Deleting `δ⁻(s)` and `δ⁺(t)` preserves `IsUncapFlowEF` for every nonempty bounded polytope
`P`, yielding `NoInSource`, `NoOutSink`, and at most as many arcs. -/
theorem stripBoundaryArcs_preserves_ef {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {d : ℕ} {P : Set (Fin d → ℚ)}
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (hEF : IsUncapFlowEF P N k π) (hbnd : IsBounded P) :
    IsUncapFlowEF P (stripBoundaryArcs N) k (stripProj N π) ∧
    NoInSource (stripBoundaryArcs N) ∧ NoOutSink (stripBoundaryArcs N) ∧
    Fintype.card {a : A // ValidIntArc N a} ≤ Fintype.card A := by
  refine ⟨⟨hEF.1, ?_⟩, fun a => a.2.1, fun a => a.2.2, Fintype.card_subtype_le _⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨φ', hφ', rfl⟩
    let φ : A → ℚ := fun a => if h : ValidIntArc N a then φ' ⟨a, h⟩ else 0
    have hφ : φ ∈ flowPoly N k :=
      ⟨fun a => by dsimp [φ]; split_ifs; exact hφ'.1 _; exact le_refl 0,
       fun v hvs hvt => by rw [netOut_extendByZero]; exact hφ'.2.1 v hvs hvt,
       by rw [netOut_extendByZero]; exact hφ'.2.2⟩
    rw [← hEF.2]; exact ⟨φ, hφ, rfl⟩
  · intro hx
    rw [← hEF.2] at hx
    rcases hx with ⟨φ, hφ, rfl⟩
    obtain ⟨pc, cc, ps, lam, cs, mu, hps, hlam, hlsum, hcs, hmu, hdecomp⟩ :=
      flow_decomp_paths_cycles N (2 * Fintype.card A + 1) φ hφ.1 hφ.2.1
        (by rw [hφ.2.2]; exact le_of_lt hEF.1)
        (by have := Finset.card_le_univ (Finset.univ.filter fun a => φ a ≠ 0); split_ifs <;> omega)
    let φ_path : A → ℚ := ∑ j : Fin pc, lam j • chiWalk (ps j)
    let φ_cyc : A → ℚ := ∑ r : Fin cc, mu r • chiWalk (cs r)
    have hpath_nn : ∀ a, 0 ≤ φ_path a := fun a => by
      simp only [φ_path, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (le_of_lt (hlam j)) (chiWalk_nonneg _ a)
    have hpath_cons : ∀ v, v ≠ N.source → v ≠ N.sink → netOut N φ_path v = 0 := fun v hvs hvt => by
      rw [netOut_finset_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [netOut_smul, netOut_chiWalk (hps j).1 v]; simp [hvs, hvt]
    have hpath_src : netOut N φ_path N.source = k := by
      rw [netOut_finset_sum]
      have hterms : ∑ j : Fin pc, netOut N (lam j • chiWalk (ps j)) N.source =
          ∑ j : Fin pc, lam j := Finset.sum_congr rfl fun j _ => by
        rw [netOut_smul, netOut_chiWalk (hps j).1 N.source]; simp [N.source_ne_sink]
      rw [hterms, hlsum, hφ.2.2]
    have hcyc_nn : ∀ a, 0 ≤ φ_cyc a := fun a => by
      simp only [φ_cyc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun r _ => mul_nonneg (le_of_lt (hmu r)) (chiWalk_nonneg _ a)
    have hcyc_zero : ∀ v, netOut N φ_cyc v = 0 := fun v => by
      rw [netOut_finset_sum]
      exact Finset.sum_eq_zero fun r _ => by
        obtain ⟨_, _, hcw⟩ := hcs r
        rw [netOut_smul, netOut_chiWalk_cycle hcw v, mul_zero]
    have hπ_cyc := proj_rec_eq_zero_of_isBounded hbnd hEF.2 hφ hcyc_nn hcyc_zero
    have hπ_eq : π φ = π φ_path := by
      rw [hdecomp, map_add]; change π φ_path + π φ_cyc = π φ_path; rw [hπ_cyc, add_zero]
    have hsupp_int : ∀ a, ¬ ValidIntArc N a → φ_path a = 0 := fun a hna => by
      simp only [φ_path, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_eq_zero fun j _ => by
        have hnot : a ∉ ps j := fun ha => hna ((hps j).2.2 a ha)
        simp [chiWalk, List.count_eq_zero.mpr hnot]
    let φ' : {a : A // ValidIntArc N a} → ℚ := fun a => φ_path a.1
    have hφ'_ext : (fun a => if h : ValidIntArc N a then φ' ⟨a, h⟩ else 0) = φ_path := by
      ext a; split_ifs with ha; rfl; exact (hsupp_int a ha).symm
    refine ⟨φ', ⟨fun a => hpath_nn a.1,
      fun v hvs hvt => by rw [← netOut_extendByZero, hφ'_ext]; exact hpath_cons v hvs hvt,
      by rw [← netOut_extendByZero, hφ'_ext]; exact hpath_src⟩,
      by change π (fun a => if h : ValidIntArc N a then φ' ⟨a, h⟩ else 0) = π φ; rw [hφ'_ext, hπ_eq]⟩

-- Farkas corollary for equality-plus-nonnegativity systems.
private theorem farkas_eq_nonneg_of_imply {m d : ℕ} (F : Matrix (Fin m) (Fin d) ℚ)
    (c : Fin d → ℚ) (himp : ∀ ψ : Fin d → ℚ, F *ᵥ ψ = 0 → (∀ a, 0 ≤ ψ a) → 0 ≤ c ⬝ᵥ ψ) :
    ∃ Λ : Fin m → ℚ, ∀ a : Fin d, 0 ≤ c a + (Fᵀ *ᵥ Λ) a := by
  let A_big : Matrix (Fin (m + m + d)) (Fin d) ℚ := Matrix.of fun r a =>
    if h1 : r.val < m then F ⟨r.val, h1⟩ a
    else if h2 : r.val < m + m then -F ⟨r.val - m, by omega⟩ a
    else if r.val - (m + m) = a.val then (-1) else 0
  have hhom : ∀ ψ : Fin d → ℚ, A_big *ᵥ ψ ≤ 0 → (-c) ⬝ᵥ ψ ≤ 0 := by
    intro ψ hψ
    have hF0 : F *ᵥ ψ = 0 := by
      ext i
      have h1 := hψ ⟨i.val, by omega⟩
      have h2 := hψ ⟨m + i.val, by omega⟩
      change (A_big *ᵥ ψ) ⟨i.val, by omega⟩ ≤ (0 : ℚ) at h1
      change (A_big *ᵥ ψ) ⟨m + i.val, by omega⟩ ≤ (0 : ℚ) at h2
      have hs1 : (A_big *ᵥ ψ) ⟨i.val, by omega⟩ = (F *ᵥ ψ) i := by
        change (∑ a : Fin d, A_big ⟨i.val, by omega⟩ a * ψ a) = ∑ a : Fin d, F i a * ψ a
        exact Finset.sum_congr rfl fun a _ => by simp [A_big, i.isLt]
      have hs2 : (A_big *ᵥ ψ) ⟨m + i.val, by omega⟩ = -(F *ᵥ ψ) i := by
        have hnot : ¬ (m + i.val < m) := by omega
        have hlt2 : m + i.val < m + m := by omega
        have hsub : (⟨m + i.val - m, by omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
        change (∑ a : Fin d, A_big ⟨m + i.val, by omega⟩ a * ψ a) = -(F *ᵥ ψ) i
        simp only [A_big, Matrix.of_apply, hnot, ↓reduceDIte, hlt2, hsub, neg_mul,
          Finset.sum_neg_distrib]
        rfl
      rw [hs1] at h1; rw [hs2] at h2
      change (F *ᵥ ψ) i = (0 : ℚ); linarith
    have hnn : ∀ a : Fin d, 0 ≤ ψ a := fun a => by
      have ha := hψ ⟨m + m + a.val, by omega⟩
      change (A_big *ᵥ ψ) ⟨m + m + a.val, by omega⟩ ≤ (0 : ℚ) at ha
      have hnot1 : ¬ (m + m + a.val < m) := by omega
      have hnot2 : ¬ (m + m + a.val < m + m) := by omega
      have hs : (A_big *ᵥ ψ) ⟨m + m + a.val, by omega⟩ = -ψ a := by
        change (∑ b : Fin d, A_big ⟨m + m + a.val, by omega⟩ b * ψ b) = -ψ a
        rw [Finset.sum_eq_single a]
        · simp [A_big, hnot1, hnot2]
        · intro b _ hba
          have hne : a.val ≠ b.val := fun h => hba (Fin.ext h.symm)
          simp [A_big, hnot1, hnot2, hne]
        · intro hm; exact absurd (Finset.mem_univ a) hm
      rw [hs] at ha; linarith
    rw [neg_dotProduct]; linarith [himp ψ hF0 hnn]
  obtain ⟨y, hy, hAy⟩ := (farkas_homogeneous_iff A_big (-c)).mp hhom
  let Λ : Fin m → ℚ := fun i => y ⟨i.val, by omega⟩ - y ⟨m + i.val, by omega⟩
  refine ⟨Λ, fun a => ?_⟩
  have ha := congrFun hAy a
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply] at ha
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at ha
  have hs1 : (∑ i : Fin m, A_big (Fin.castAdd d (Fin.castAdd m i)) a *
      y (Fin.castAdd d (Fin.castAdd m i))) =
      ∑ i : Fin m, F i a * y ⟨i.val, by omega⟩ := Finset.sum_congr rfl fun i _ => by
    have hfin : (Fin.castAdd d (Fin.castAdd m i) : Fin (m + m + d)) = ⟨i.val, by omega⟩ := rfl
    rw [hfin]; simp [A_big, i.isLt]
  have hs2 : (∑ i : Fin m, A_big (Fin.castAdd d (Fin.natAdd m i)) a *
      y (Fin.castAdd d (Fin.natAdd m i))) =
      ∑ i : Fin m, (-F i a) * y ⟨m + i.val, by omega⟩ := Finset.sum_congr rfl fun i _ => by
    have hfin : (Fin.castAdd d (Fin.natAdd m i) : Fin (m + m + d)) = ⟨m + i.val, by omega⟩ := rfl
    have hnot : ¬ (m + i.val < m) := by omega
    have hlt2 : m + i.val < m + m := by omega
    rw [hfin]; simp [A_big, hnot, hlt2]
  have hs3 : (∑ b : Fin d, A_big (Fin.natAdd (m + m) b) a * y (Fin.natAdd (m + m) b)) =
      -y ⟨m + m + a.val, by omega⟩ := by
    rw [Finset.sum_eq_single a]
    · have hnot1 : ¬ (m + m + a.val < m) := by omega
      have hnot2 : ¬ (m + m + a.val < m + m) := by omega
      have hfin : (Fin.natAdd (m + m) a : Fin (m + m + d)) = ⟨m + m + a.val, by omega⟩ := rfl
      rw [hfin]; simp [A_big, hnot1, hnot2]
    · intro b _ hba
      have hnot1 : ¬ (m + m + b.val < m) := by omega
      have hnot2 : ¬ (m + m + b.val < m + m) := by omega
      have hne : b.val ≠ a.val := fun h => hba (Fin.ext h)
      have hfin : (Fin.natAdd (m + m) b : Fin (m + m + d)) = ⟨m + m + b.val, by omega⟩ := rfl
      rw [hfin]; simp [A_big, hnot1, hnot2, hne]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  rw [hs1, hs2, hs3] at ha
  have hFL : (Fᵀ *ᵥ Λ) a =
      (∑ i : Fin m, F i a * y ⟨i.val, by omega⟩) +
      (∑ i : Fin m, (-F i a) * y ⟨m + i.val, by omega⟩) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Λ]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hFL]
  linarith [hy ⟨m + m + a.val, by omega⟩]

/-- Direct nonnegative-projection theorem on any network with `NoInSource N` and nonempty
`P ⊆ ℚ^d_+`. -/
theorem lemma2_nonneg_proj_of_noInSource {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP_nn : ∀ x ∈ P, ∀ i : Fin d, 0 ≤ x i) (hP_ne : P.Nonempty)
    {N : DiNet V A} (hno_in : NoInSource N) {k : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)} (hEF : IsUncapFlowEF P N k π) :
    ∃ π' : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ), IsNonnegProj π' ∧ π' '' flowPoly N k = P := by
  let Vint := {v : V // v ≠ N.source ∧ v ≠ N.sink}
  let eV := Fintype.equivFin Vint
  let eA := Fintype.equivFin A
  let nv := Fintype.card Vint
  let na := Fintype.card A
  let F : Matrix (Fin nv) (Fin na) ℚ := Matrix.of fun u j =>
    let v := (eV.symm u).1
    let a := eA.symm j
    (if N.tail a = v then (1 : ℚ) else 0) - (if N.head a = v then 1 else 0)
  have hF_eval : ∀ (ψ : Fin na → ℚ) (u : Fin nv),
      (F *ᵥ ψ) u = netOut N (fun a => ψ (eA a)) (eV.symm u).1 := by
    intro ψ u
    simp only [F, Matrix.mulVec, dotProduct, Matrix.of_apply, netOut]
    rw [← Equiv.sum_comp eA]
    simp only [Equiv.symm_apply_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hF_zero : ∀ (φ : A → ℚ),
      (∀ v, v ≠ N.source → v ≠ N.sink → netOut N φ v = 0) ↔ F *ᵥ (fun j => φ (eA.symm j)) = 0 := by
    intro φ
    constructor
    · intro hcons; ext u; rw [hF_eval]
      have heq : (fun a => φ (eA.symm (eA a))) = φ := by ext a; simp
      rw [heq]; exact hcons (eV.symm u).1 (eV.symm u).2.1 (eV.symm u).2.2
    · intro hF0 v hvs hvt
      have hu := congrFun hF0 (eV ⟨v, hvs, hvt⟩)
      rw [hF_eval] at hu
      have heq : (fun a => φ (eA.symm (eA a))) = φ := by ext a; simp
      rw [heq] at hu; simpa using hu
  have hΛ : ∀ i : Fin d, ∃ Λ : Fin nv → ℚ,
      ∀ j : Fin na, 0 ≤ projMat π i (eA.symm j) + (Fᵀ *ᵥ Λ) j := by
    intro i
    let c : Fin na → ℚ := fun j => projMat π i (eA.symm j)
    refine farkas_eq_nonneg_of_imply F c fun ψ hFψ hψ_nn => ?_
    let φ : A → ℚ := fun a => ψ (eA a)
    have hφ_nn : ∀ a, 0 ≤ φ a := fun a => hψ_nn (eA a)
    have hφ_cons : ∀ v, v ≠ N.source → v ≠ N.sink → netOut N φ v = 0 := by
      rw [hF_zero]
      have heq : (fun j => φ (eA.symm j)) = ψ := by ext j; simp [φ]
      rwa [heq]
    have hval_nn : 0 ≤ netOut N φ N.source := by
      unfold netOut
      have hhead0 : ∑ a : A, (if N.head a = N.source then φ a else 0) = 0 :=
        Finset.sum_eq_zero fun a _ => by simp [hno_in a]
      rw [hhead0, sub_zero]
      exact Finset.sum_nonneg fun a _ => by split_ifs; exact hφ_nn a; exact le_refl 0
    have hdot_eq : c ⬝ᵥ ψ = π φ i := by
      rw [proj_apply_eq_sum]; simp only [c, dotProduct]
      rw [← Equiv.sum_comp eA]; simp [φ]
    rw [hdot_eq]
    rcases eq_or_lt_of_le hval_nn with hval0 | hval_pos
    · rcases hP_ne with ⟨x0, hx0⟩
      rw [← hEF.2] at hx0
      rcases hx0 with ⟨φ₀, hφ₀, rfl⟩
      by_contra hneg; push Not at hneg
      let K : ℚ := (π φ₀ i + 1) / (-(π φ i))
      have hK_nn : 0 ≤ K := div_nonneg
        (by linarith [hP_nn (π φ₀) (hEF.2 ▸ ⟨φ₀, hφ₀, rfl⟩) i]) (by linarith)
      have hmem : φ₀ + K • φ ∈ flowPoly N k :=
        ⟨fun a => add_nonneg (hφ₀.1 a) (mul_nonneg hK_nn (hφ_nn a)),
         fun v hvs hvt => by
           rw [netOut_add, netOut_smul, hφ₀.2.1 v hvs hvt, hφ_cons v hvs hvt, mul_zero, add_zero],
         by rw [netOut_add, netOut_smul, hφ₀.2.2, ← hval0, mul_zero, add_zero]⟩
      have hnonneg := hP_nn (π (φ₀ + K • φ)) (hEF.2 ▸ ⟨φ₀ + K • φ, hmem, rfl⟩) i
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hnonneg
      have hcancel : K * π φ i = -(π φ₀ i + 1) := by
        dsimp only [K]; field_simp [show π φ i ≠ 0 by linarith]
      linarith
    · let φ' : A → ℚ := (k / netOut N φ N.source) • φ
      have hsc_pos : 0 < k / netOut N φ N.source := div_pos hEF.1 hval_pos
      have hmem : φ' ∈ flowPoly N k :=
        ⟨fun a => mul_nonneg (le_of_lt hsc_pos) (hφ_nn a),
         fun v hvs hvt => by rw [netOut_smul, hφ_cons v hvs hvt, mul_zero],
         by rw [netOut_smul, div_mul_cancel₀ _ (ne_of_gt hval_pos)]⟩
      have hnonneg := hP_nn (π φ') (hEF.2 ▸ ⟨φ', hmem, rfl⟩) i
      rw [map_smul, Pi.smul_apply, smul_eq_mul] at hnonneg
      exact nonneg_of_mul_nonneg_right hnonneg hsc_pos
  choose Λ hΛ_spec using hΛ
  let π' : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun φ i => π φ i + ∑ u : Fin nv, Λ i u * netOut N φ (eV.symm u).1
      map_add' := fun φ₁ φ₂ => by
        ext i; simp only [map_add, Pi.add_apply]
        have hlin : ∑ u : Fin nv, Λ i u * netOut N (φ₁ + φ₂) (eV.symm u).1 =
            (∑ u : Fin nv, Λ i u * netOut N φ₁ (eV.symm u).1) +
            (∑ u : Fin nv, Λ i u * netOut N φ₂ (eV.symm u).1) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by rw [netOut_add]; ring
        rw [hlin]; ring
      map_smul' := fun c φ => by
        ext i; simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hlin : ∑ u : Fin nv, Λ i u * netOut N (c • φ) (eV.symm u).1 =
            c * ∑ u : Fin nv, Λ i u * netOut N φ (eV.symm u).1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by rw [netOut_smul]; ring
        rw [hlin]; ring }
  refine ⟨π', fun i a => ?_, ?_⟩
  · have hspec := hΛ_spec i (eA a)
    simp only [Equiv.symm_apply_apply] at hspec
    have hproj : projMat π' i a = projMat π i a + (Fᵀ *ᵥ Λ i) (eA a) := by
      simp only [projMat, π', LinearMap.coe_mk, AddHom.coe_mk]
      congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, F, Matrix.of_apply,
        Equiv.symm_apply_apply]
      exact Finset.sum_congr rfl fun u _ => by rw [netOut_single, mul_comm]
    rwa [hproj]
  · rw [← hEF.2]
    ext x
    simp only [Set.mem_image]
    constructor <;> rintro ⟨φ, hφ, rfl⟩ <;> refine ⟨φ, hφ, ?_⟩ <;> ext i <;>
    · have hz : ∑ u : Fin nv, Λ i u * netOut N φ (eV.symm u).1 = 0 :=
        Finset.sum_eq_zero fun u _ => by
          rw [hφ.2.1 (eV.symm u).1 (eV.symm u).2.1 (eV.symm u).2.2, mul_zero]
      simp [π', hz]

/-- **Repaired Lemma 2 (Fiorini–Pashkovich 2013/2015, `§3.3.1`, `[FP13-E1]`):** Every
uncapacitated flow-based extension of a nonempty bounded polytope `P ⊆ ℚ^d_+` trims `δ⁻(s)` and
`δ⁺(t)` to a nonnegative linear projection on `stripBoundaryArcs N` with no larger arc count. -/
theorem lemma2_nonneg_proj {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    {d : ℕ} {P : Set (Fin d → ℚ)} (hP_nn : ∀ x ∈ P, ∀ i : Fin d, 0 ≤ x i)
    (hP_ne : P.Nonempty) (hbnd : IsBounded P) {N : DiNet V A} {k : ℚ}
    {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)} (hEF : IsUncapFlowEF P N k π) :
    ∃ π' : ({a : A // ValidIntArc N a} → ℚ) →ₗ[ℚ] (Fin d → ℚ),
      IsNonnegProj π' ∧ IsUncapFlowEF P (stripBoundaryArcs N) k π' := by
  obtain ⟨hEF_s, hno_in, _, _⟩ := stripBoundaryArcs_preserves_ef hEF hbnd
  obtain ⟨π', hnn, himg⟩ := lemma2_nonneg_proj_of_noInSource hP_nn hP_ne hno_in hEF_s
  exact ⟨π', hnn, hEF_s.1, himg⟩

/-- Directed reachability in `N`. -/
def Reach {V A : Type} (N : DiNet V A) (u v : V) : Prop :=
  ∃ w : List A, IsDirWalk N u v w

/-- Mutual reachability equivalence (`SCC`) on `V`. -/
def sccSetoid {V A : Type} (N : DiNet V A) : Setoid V where
  r u v := Reach N u v ∧ Reach N v u
  iseqv :=
    { refl := fun _ => ⟨⟨[], rfl⟩, ⟨[], rfl⟩⟩
      symm := fun h => ⟨h.2, h.1⟩
      trans := fun h1 h2 =>
        ⟨let ⟨w1, hw1⟩ := h1.1; let ⟨w2, hw2⟩ := h2.1; ⟨w1 ++ w2, isDirWalk_append hw1 hw2⟩,
         let ⟨w1, hw1⟩ := h2.2; let ⟨w2, hw2⟩ := h1.2; ⟨w1 ++ w2, isDirWalk_append hw1 hw2⟩⟩ }

private theorem reach_source_eq_of_noInSource {V A : Type} {N : DiNet V A}
    (hno_in : NoInSource N) {u : V} (h : Reach N u N.source) : u = N.source := by
  obtain ⟨w, hw⟩ := h
  induction w generalizing u with
  | nil => exact hw
  | cons a rest ih =>
    have h1 := ih hw.2
    cases rest with
    | nil => exact absurd hw.2 (h1 ▸ hno_in a)
    | cons _ _ =>
      have : ∀ {x : V} {l : List A}, l ≠ [] → IsDirWalk N x N.source l → False := by
        intro x l hl hwl
        induction l generalizing x with
        | nil => exact absurd rfl hl
        | cons c cs ihc =>
          cases cs with
          | nil => exact hno_in c hwl.2
          | cons _ _ => exact ihc (List.cons_ne_nil _ _) hwl.2
      exact absurd hw.2 (this (List.cons_ne_nil _ _))

private theorem reach_sink_eq_of_noOutSink {V A : Type} {N : DiNet V A}
    (hno_out : NoOutSink N) {v : V} (h : Reach N N.sink v) : v = N.sink := by
  obtain ⟨w, hw⟩ := h
  cases w with
  | nil => exact hw.symm
  | cons a _ => exact absurd hw.1 (hno_out a)

private theorem sum_fiber_ite_sum {V V' B : Type} [Fintype V] [Fintype B]
    [DecidableEq V] [DecidableEq V'] (f : V → V') (g : B → V) (φ : B → ℚ) (y : V') :
    (∑ v : V, if f v = y then ∑ a : B, if g a = v then φ a else 0 else 0) =
      ∑ a : B, if f (g a) = y then φ a else 0 := by
  have h1 : ∀ v : V, (if f v = y then ∑ a : B, if g a = v then φ a else 0 else 0) =
      ∑ a : B, if g a = v ∧ f v = y then φ a else 0 := fun v => by
    split_ifs with hv
    · exact Finset.sum_congr rfl fun a _ => by simp [hv]
    · simp [hv]
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro v _ hv; simp [hv.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- **Repaired Lemma 3 (Fiorini–Pashkovich 2013/2015, `§3.3.2`, `[FP13-E1]`):** Every
uncapacitated flow-based extension `(N, k, π)` of a nonempty bounded polytope `P ⊆ ℚ^d_+`
reduces (via boundary deletion, rescaling, nonnegative projection, and SCC contraction) to an
acyclic `s-t` path extension `(N', π')` with `IsNonnegProj π'`, `NoInSource N'`, `NoOutSink N'`,
and at most `|A|` arcs. -/
theorem lemma3_acyclic_extension {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {d : ℕ} {P : Set (Fin d → ℚ)}
    (hP_nn : ∀ x ∈ P, ∀ i : Fin d, 0 ≤ x i) (hP_ne : P.Nonempty) (hbnd : IsBounded P)
    {N : DiNet V A} {k : ℚ} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (hEF : IsUncapFlowEF P N k π) :
    ∃ (V' A' : Type) (_ : Fintype V') (_ : Fintype A')
      (_ : DecidableEq V') (_ : DecidableEq A')
      (N' : DiNet V' A') (π' : (A' → ℚ) →ₗ[ℚ] (Fin d → ℚ)),
      IsSTPathEF P N' π' ∧ IsNonnegProj π' ∧ NoInSource N' ∧ NoOutSink N' ∧
      Fintype.card A' ≤ Fintype.card A := by
  classical
  obtain ⟨hEF_s, hno_in, hno_out, hcard_s⟩ := stripBoundaryArcs_preserves_ef hEF hbnd
  let Ns := stripBoundaryArcs N
  obtain ⟨πs, hπs_nn, hImg_s1⟩ := lemma2_nonneg_proj_of_noInSource hP_nn hP_ne hno_in
    (rescale_uncapFlowEF hEF_s)
  let V' := Quotient (sccSetoid Ns)
  let A' := {a : {a : A // ValidIntArc N a} // (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧}
  have hsrc_sink : (⟦Ns.source⟧ : V') ≠ ⟦Ns.sink⟧ := by
    intro heq
    have hrel : (sccSetoid Ns).r Ns.source Ns.sink := Quotient.exact heq
    exact Ns.source_ne_sink (reach_source_eq_of_noInSource hno_in hrel.2).symm
  let N' : DiNet V' A' :=
    { tail := fun a => ⟦Ns.tail a.1⟧, head := fun a => ⟦Ns.head a.1⟧,
      source := ⟦Ns.source⟧, sink := ⟦Ns.sink⟧, source_ne_sink := hsrc_sink }
  have hno_in' : NoInSource N' := fun a heq =>
    hno_in a.1 (reach_source_eq_of_noInSource hno_in (Quotient.exact heq).1)
  have hno_out' : NoOutSink N' := fun a heq =>
    hno_out a.1 (reach_sink_eq_of_noOutSink hno_out (Quotient.exact heq).2)
  have hreach_lift : ∀ {w : List A'} {x y : V'}, IsDirWalk N' x y w →
      ∀ u v, ⟦u⟧ = x → ⟦v⟧ = y → Reach Ns u v := by
    intro w
    induction w with
    | nil =>
      intro x y hw u v hu hv; cases hw
      exact (Quotient.exact (hu.trans hv.symm)).1
    | cons a rest ih =>
      intro x y hw u v hu hv
      have h1 : Reach Ns u (Ns.tail a.1) := (Quotient.exact (hu.trans hw.1.symm)).1
      have h2 : Reach Ns (Ns.tail a.1) (Ns.head a.1) := ⟨[a.1], rfl, rfl⟩
      have h3 : Reach Ns (Ns.head a.1) v := ih hw.2 (Ns.head a.1) v rfl hv
      obtain ⟨w1, hw1⟩ := h1; obtain ⟨w2, hw2⟩ := h2; obtain ⟨w3, hw3⟩ := h3
      exact ⟨w1 ++ w2 ++ w3, isDirWalk_append (isDirWalk_append hw1 hw2) hw3⟩
  have hacyc' : IsAcyclic N' := by
    intro w x hw_ne hw
    cases w with
    | nil => exact absurd rfl hw_ne
    | cons a rest =>
      have hback : Reach Ns (Ns.head a.1) (Ns.tail a.1) :=
        hreach_lift hw.2 (Ns.head a.1) (Ns.tail a.1) rfl hw.1
      exact a.2 (Quotient.sound ⟨⟨[a.1], rfl, rfl⟩, hback⟩)
  have hintra_zero : ∀ (a : {a : A // ValidIntArc N a}),
      (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧ → ∀ i : Fin d, projMat πs i a = 0 := by
    intro a heq i
    obtain ⟨w, hw⟩ := (Quotient.exact heq).2
    let C : List {a : A // ValidIntArc N a} := a :: w
    have hC_walk : IsDirWalk Ns (Ns.tail a) (Ns.tail a) C := ⟨rfl, hw⟩
    obtain ⟨x0, hx0⟩ := hP_ne
    rw [← hImg_s1] at hx0
    rcases hx0 with ⟨φ₀, hφ₀, _⟩
    have hπC := proj_rec_eq_zero_of_isBounded hbnd hImg_s1 hφ₀ (chiWalk_nonneg C)
      (netOut_chiWalk_cycle hC_walk)
    have hle_C : projMat πs i a ≤ πs (chiWalk C) i := by
      rw [proj_apply_eq_sum]
      have hca : (1 : ℚ) ≤ chiWalk C a := by
        have hc : 1 ≤ C.count a := List.count_pos_iff.mpr List.mem_cons_self
        simpa [chiWalk] using (Nat.cast_le (α := ℚ)).mpr hc
      have hterm : projMat πs i a ≤ projMat πs i a * chiWalk C a :=
        calc projMat πs i a = projMat πs i a * 1 := (mul_one _).symm
          _ ≤ projMat πs i a * chiWalk C a := mul_le_mul_of_nonneg_left hca (hπs_nn i a)
      have hsingle := Finset.single_le_sum
        (f := fun b => projMat πs i b * chiWalk C b)
        (fun b _ => mul_nonneg (hπs_nn i b) (chiWalk_nonneg C b)) (Finset.mem_univ a)
      linarith
    have hpi_C0 : πs (chiWalk C) i = 0 := congrFun hπC i
    linarith [hπs_nn i a]
  let π' : (A' → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
    { toFun := fun φ' => πs fun a => if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ' ⟨a, h⟩ else 0
      map_add' := fun φ₁ φ₂ => by
        have heq : (fun a => if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧
              then (φ₁ + φ₂) ⟨a, h⟩ else 0) =
            (fun a => if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ₁ ⟨a, h⟩ else 0) +
            (fun a => if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ₂ ⟨a, h⟩ else 0) := by
          ext a; by_cases h : (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧ <;> simp [h]
        rw [heq, map_add]
      map_smul' := fun c φ => by
        have heq : (fun a => if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧
              then (c • φ) ⟨a, h⟩ else 0) =
            c • (fun a => if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ ⟨a, h⟩ else 0) := by
          ext a; by_cases h : (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧ <;> simp [h]
        rw [heq, map_smul]; rfl }
  have hπ'_nn : IsNonnegProj π' := fun i a => by
    change 0 ≤ πs (fun b => if h : (⟦Ns.tail b⟧ : V') ≠ ⟦Ns.head b⟧
      then (Pi.single a (1 : ℚ) : A' → ℚ) ⟨b, h⟩ else 0) i
    rw [extend_single_subtype _ a]
    exact hπs_nn i a.1
  refine ⟨V', A', inferInstance, inferInstance, inferInstance, inferInstance, N', π',
    ⟨hacyc', ?_⟩, hπ'_nn, hno_in', hno_out',
    le_trans (Fintype.card_subtype_le _) hcard_s⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨φ', hφ', rfl⟩
    have hout_ex : ∃ outOf : V → V,
        (∀ u v : V, (⟦u⟧ : V') = ⟦v⟧ → outOf u = outOf v) ∧
        (∀ v : V, (⟦v⟧ : V') = ⟦outOf v⟧) ∧
        ∀ v : V, Reach Ns v (outOf v) ∧ Reach Ns (outOf v) v :=
      ⟨fun v => Quotient.out (⟦v⟧ : V'),
       fun _ _ heq => by dsimp only; rw [heq],
       fun v => (Quotient.out_eq (⟦v⟧ : V')).symm,
       fun v => Quotient.exact (Quotient.out_eq (⟦v⟧ : V')).symm⟩
    obtain ⟨outOf, hout_const, hout_q, hout_scc⟩ := hout_ex
    have hp_ex : ∃ p : V → List {a : A // ValidIntArc N a},
        ∀ v, IsDirWalk Ns v (outOf v) (p v) :=
      ⟨fun v => (hout_scc v).1.choose, fun v => (hout_scc v).1.choose_spec⟩
    have hq_ex : ∃ q : V → List {a : A // ValidIntArc N a},
        ∀ v, IsDirWalk Ns (outOf v) v (q v) :=
      ⟨fun v => (hout_scc v).2.choose, fun v => (hout_scc v).2.choose_spec⟩
    obtain ⟨p, hp_w⟩ := hp_ex
    obtain ⟨q, hq_w⟩ := hq_ex
    let inAt : V → ℚ := fun v => ∑ a : A', if Ns.head a.1 = v then φ' a else 0
    let outAt : V → ℚ := fun v => ∑ a : A', if Ns.tail a.1 = v then φ' a else 0
    let φ_ext : {a : A // ValidIntArc N a} → ℚ := fun a =>
      if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ' ⟨a, h⟩ else 0
    let φ : {a : A // ValidIntArc N a} → ℚ :=
      φ_ext + ∑ v : V, (inAt v • chiWalk (p v) + outAt v • chiWalk (q v))
    have hφ_nn : ∀ a, 0 ≤ φ a := fun a => by
      simp only [φ, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg ?_ (Finset.sum_nonneg fun v _ => add_nonneg
        (mul_nonneg (Finset.sum_nonneg fun b _ => by split_ifs; exact hφ'.1 b; exact le_refl 0)
          (chiWalk_nonneg _ a))
        (mul_nonneg (Finset.sum_nonneg fun b _ => by split_ifs; exact hφ'.1 b; exact le_refl 0)
          (chiWalk_nonneg _ a)))
      by_cases h : (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧
      · simp [φ_ext, h]
      · simp [φ_ext, h]; exact hφ'.1 ⟨a, h⟩
    have hnet_ext : ∀ v : V, netOut Ns φ_ext v = outAt v - inAt v := fun v => by
      change (∑ a : {a : A // ValidIntArc N a},
          if Ns.tail a = v then (if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ' ⟨a, h⟩ else 0)
          else 0) -
        (∑ a : {a : A // ValidIntArc N a},
          if Ns.head a = v then (if h : (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧ then φ' ⟨a, h⟩ else 0)
          else 0) =
        (∑ a : A', if Ns.tail a.1 = v then φ' a else 0) -
        (∑ a : A', if Ns.head a.1 = v then φ' a else 0)
      exact netOut_subtype_ext Ns.tail Ns.head (fun a => (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧) φ' v
    have hnet_sum : ∀ x : V, netOut Ns φ x =
        ∑ v : V, if outOf v = x then outAt v - inAt v else 0 := fun x => by
      dsimp only [φ]
      rw [netOut_add, hnet_ext, netOut_finset_sum]
      have heach : ∀ v : V, netOut Ns (inAt v • chiWalk (p v) + outAt v • chiWalk (q v)) x =
          ((if x = v then inAt v - outAt v else 0) +
           (if outOf v = x then outAt v - inAt v else 0)) := fun v => by
        rw [netOut_add, netOut_smul, netOut_smul, netOut_chiWalk (hp_w v) x,
          netOut_chiWalk (hq_w v) x]
        by_cases h1 : x = v <;> by_cases h2 : outOf v = x
        · rw [h1] at h2 ⊢; rw [h2]; simp only [↓reduceIte]; ring
        · rw [h1] at h2 ⊢; simp only [h2, Ne.symm h2, ↓reduceIte]; ring
        · rw [h2]; simp only [h1, ↓reduceIte]; ring
        · simp only [h1, h2, Ne.symm h2, ↓reduceIte]; ring
      simp_rw [heach, Finset.sum_add_distrib]
      have hite : (∑ v : V, if x = v then inAt v - outAt v else 0) = inAt x - outAt x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro v _ hv; simp [Ne.symm hv]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hite]; ring
    have hnet_scc : ∀ y : V', (∑ v : V, if (⟦v⟧ : V') = y then outAt v - inAt v else 0) =
        netOut N' φ' y := fun y => by
      have hsum_sub : (∑ v : V, if (⟦v⟧ : V') = y then outAt v - inAt v else 0) =
          (∑ v : V, if (⟦v⟧ : V') = y then outAt v else 0) -
          (∑ v : V, if (⟦v⟧ : V') = y then inAt v else 0) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hsum_sub,
        sum_fiber_ite_sum (fun v : V => (⟦v⟧ : V')) (fun a : A' => Ns.tail a.1) φ' y,
        sum_fiber_ite_sum (fun v : V => (⟦v⟧ : V')) (fun a : A' => Ns.head a.1) φ' y]
      rfl
    have hφ_mem : φ ∈ flowPoly Ns 1 := by
      refine ⟨hφ_nn, fun x hxs hxt => ?_, ?_⟩
      · rw [hnet_sum x]
        by_cases hrx : outOf x = x
        · have hxs' : (⟦x⟧ : V') ≠ N'.source := fun heq =>
            hxs (reach_source_eq_of_noInSource hno_in (Quotient.exact heq).1)
          have hxt' : (⟦x⟧ : V') ≠ N'.sink := fun heq =>
            hxt (reach_sink_eq_of_noOutSink hno_out (Quotient.exact heq).2)
          have hcond : ∀ v : V, (outOf v = x) ↔ (⟦v⟧ : V') = ⟦x⟧ := fun v =>
            ⟨fun hv => by rw [hout_q v, hv], fun hv => (hout_const v x hv).trans hrx⟩
          simp_rw [hcond]; rw [hnet_scc ⟦x⟧]; exact hφ'.2.1 ⟦x⟧ hxs' hxt'
        · exact Finset.sum_eq_zero fun v _ => by
            split_ifs with hv
            · have := (hout_const v x (by rw [hout_q v, hv])).symm.trans hv
              exact absurd this hrx
            · rfl
      · rw [hnet_sum Ns.source]
        have hsrc_out : outOf Ns.source = Ns.source :=
          reach_source_eq_of_noInSource hno_in (hout_scc Ns.source).2
        have hcond : ∀ v : V, (outOf v = Ns.source) ↔ (⟦v⟧ : V') = N'.source := fun v =>
          ⟨fun hv => by rw [hout_q v, hv],
           fun hv => (hout_const v Ns.source hv).trans hsrc_out⟩
        simp_rw [hcond]; rw [hnet_scc N'.source]; exact hφ'.2.2
    have hπ_pq : ∀ v : V, πs (chiWalk (p v)) = 0 ∧ πs (chiWalk (q v)) = 0 := fun v => by
      have hwalk_zero : ∀ {u w : V} {l : List {a : A // ValidIntArc N a}},
          IsDirWalk Ns u w l → Reach Ns w u → πs (chiWalk l) = 0 := by
        intro u w l hl hback
        induction l generalizing u with
        | nil => simp
        | cons a rest ih =>
          obtain ⟨wb, hwb⟩ := hback
          have h1 : Reach Ns w (Ns.head a) := ⟨wb ++ [a], isDirWalk_append hwb ⟨hl.1, rfl⟩⟩
          have h3 : Reach Ns (Ns.head a) (Ns.tail a) :=
            ⟨rest ++ wb, isDirWalk_append hl.2 (hl.1 ▸ hwb)⟩
          have heq_scc : (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧ :=
            Quotient.sound ⟨⟨[a], rfl, rfl⟩, h3⟩
          have hcons : a :: rest = [a] ++ rest := rfl
          rw [hcons, chiWalk_append, map_add, chiWalk_singleton]
          have ha0 : πs (Pi.single a 1) = 0 := by ext j; exact hintra_zero a heq_scc j
          rw [ha0, ih hl.2 h1, zero_add]
      exact ⟨hwalk_zero (hp_w v) (hout_scc v).2, hwalk_zero (hq_w v) (hout_scc v).1⟩
    have hπ_eq : πs φ = π' φ' := by
      simp only [φ, map_add, map_sum, map_smul]
      have h0 : ∑ v : V, (inAt v • πs (chiWalk (p v)) + outAt v • πs (chiWalk (q v))) = 0 :=
        Finset.sum_eq_zero fun v _ => by rw [(hπ_pq v).1, (hπ_pq v).2, smul_zero, smul_zero, add_zero]
      rw [h0, add_zero]; rfl
    rw [← hπ_eq, ← hImg_s1]; exact ⟨φ, hφ_mem, rfl⟩
  · intro hx
    rw [← hImg_s1] at hx
    rcases hx with ⟨φ, hφ, rfl⟩
    let φ' : A' → ℚ := fun a => φ a.1
    have hnet' : ∀ y : V', netOut N' φ' y =
        ∑ v : V, if (⟦v⟧ : V') = y then netOut Ns φ v else 0 := fun y => by
      have hsum_sub : (∑ v : V, if (⟦v⟧ : V') = y then netOut Ns φ v else 0) =
          (∑ v : V, if (⟦v⟧ : V') = y then ∑ a : {a : A // ValidIntArc N a},
            if Ns.tail a = v then φ a else 0 else 0) -
          (∑ v : V, if (⟦v⟧ : V') = y then ∑ a : {a : A // ValidIntArc N a},
            if Ns.head a = v then φ a else 0 else 0) := by
        simp only [netOut]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
      rw [hsum_sub,
        sum_fiber_ite_sum (fun v : V => (⟦v⟧ : V')) Ns.tail φ y,
        sum_fiber_ite_sum (fun v : V => (⟦v⟧ : V')) Ns.head φ y]
      have hsub := netOut_subtype_ext (fun a => (⟦Ns.tail a⟧ : V')) (fun a => (⟦Ns.head a⟧ : V'))
        (fun a => (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧) φ' y
      simp only [netOut, N']
      rw [← hsub, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by
        by_cases hdiff : (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧
        · simp only [hdiff, ne_eq, not_true_eq_false, ↓reduceDIte]; ring
        · simp [hdiff, φ']
    have hφ'_mem : φ' ∈ flowPoly N' 1 := by
      refine ⟨fun a => hφ.1 a.1, fun y hys hyt => ?_, ?_⟩
      · rw [hnet' y]
        exact Finset.sum_eq_zero fun v _ => by
          split_ifs with hv
          · exact hφ.2.1 v (fun heq => hys (by rw [← hv, heq]))
              (fun heq => hyt (by rw [← hv, heq]))
          · rfl
      · rw [hnet' N'.source]
        rw [Finset.sum_eq_single Ns.source]
        · simp only [N', ↓reduceIte]; exact hφ.2.2
        · intro v _ hv
          split_ifs with heq
          · exact absurd (reach_source_eq_of_noInSource hno_in (Quotient.exact heq).1) hv
          · rfl
        · intro hm; exact absurd (Finset.mem_univ _) hm
    refine ⟨φ', hφ'_mem, ?_⟩
    ext i
    have hproj_sub : ∀ a : A', projMat π' i a = projMat πs i a.1 := fun a => by
      simp only [projMat, π', LinearMap.coe_mk, AddHom.coe_mk]
      rw [extend_single_subtype _ a]
    rw [proj_apply_eq_sum, proj_apply_eq_sum]
    have hsum1 : (∑ a : A', projMat π' i a * φ' a) =
        ∑ a : A', projMat πs i a.1 * φ a.1 :=
      Finset.sum_congr rfl fun a _ => by rw [hproj_sub a]
    rw [hsum1, sum_subtype_ite (fun a => (⟦Ns.tail a⟧ : V') ≠ ⟦Ns.head a⟧)]
    exact Finset.sum_congr rfl fun a _ => by
      by_cases hdiff : (⟦Ns.tail a⟧ : V') = ⟦Ns.head a⟧
      · simp [hdiff, hintra_zero a hdiff i]
      · simp [hdiff]

end Lemmas2And3

/-! ## Section 4: Path Potential Invariant (`Lemma 4`) and Face Inheritance (`Lemma 5`) -/

section Lemmas4And5

/-- **Lemma 4 (Fiorini–Pashkovich 2013/2015, `§3.3.3`):** If `c ⬝ᵥ x = δ` is valid for
`P = π '' flowPoly N 1` in an acyclic network `N`, then at every node `v` that can reach `t`,
there is a path-independent value `ε_v` such that `c ⬝ᵥ π(χ^σ) = ε_v` for every `s-v` walk `σ`. -/
theorem lemma4_path_potential {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {d : ℕ} {P : Set (Fin d → ℚ)}
    {N : DiNet V A} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (hEF : IsSTPathEF P N π) {c : Fin d → ℚ} {δ : ℚ}
    (hvalid : ∀ x ∈ P, c ⬝ᵥ x = δ) {v : V}
    (hv_t : ∃ σ₃ : List A, IsDirWalk N v N.sink σ₃) :
    ∃ ε : ℚ, ∀ σ : List A, IsDirWalk N N.source v σ → c ⬝ᵥ π (chiWalk σ) = ε := by
  classical
  obtain ⟨σ₃, hσ₃⟩ := hv_t
  by_cases hreach : ∃ σ₀ : List A, IsDirWalk N N.source v σ₀
  · obtain ⟨σ₀, hσ₀⟩ := hreach
    refine ⟨c ⬝ᵥ π (chiWalk σ₀), fun σ hσ => ?_⟩
    have hv1 := hvalid _ (by
      rw [← hEF.2]; exact ⟨chiWalk (σ ++ σ₃), chiWalk_mem_flowPoly (isDirWalk_append hσ hσ₃), rfl⟩)
    have hv2 := hvalid _ (by
      rw [← hEF.2]; exact ⟨chiWalk (σ₀ ++ σ₃), chiWalk_mem_flowPoly (isDirWalk_append hσ₀ hσ₃), rfl⟩)
    rw [chiWalk_append, map_add, dotProduct_add] at hv1 hv2
    linarith
  · exact ⟨0, fun σ hσ => absurd ⟨σ, hσ⟩ hreach⟩

/-- Subnetwork obtained by retaining only arcs satisfying predicate `Keep`. -/
def restrictNet {V A : Type} (N : DiNet V A) (Keep : A → Prop) :
    DiNet V {a : A // Keep a} where
  tail a := N.tail a.1
  head a := N.head a.1
  source := N.source
  sink := N.sink
  source_ne_sink := N.source_ne_sink

/-- Linear projection restricted to `{a : A // Keep a}`. -/
def restrictProj {A : Type} (Keep : A → Prop) [DecidablePred Keep] {d : ℕ}
    (π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)) :
    ({a : A // Keep a} → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun φ := π fun a => if h : Keep a then φ ⟨a, h⟩ else 0
  map_add' φ₁ φ₂ := by
    have heq : (fun a => if h : Keep a then (φ₁ + φ₂) ⟨a, h⟩ else 0) =
        (fun a => if h : Keep a then φ₁ ⟨a, h⟩ else 0) +
        (fun a => if h : Keep a then φ₂ ⟨a, h⟩ else 0) := by
      ext a; by_cases h : Keep a <;> simp [h]
    rw [heq, map_add]
  map_smul' c φ := by
    have heq : (fun a => if h : Keep a then (c • φ) ⟨a, h⟩ else 0) =
        c • (fun a => if h : Keep a then φ ⟨a, h⟩ else 0) := by
      ext a; by_cases h : Keep a <;> simp [h]
    rw [heq, map_smul]; rfl

/-- Restricting an acyclic network preserves acyclicity. -/
theorem restrictNet_isAcyclic {V A : Type} {N : DiNet V A} (hacyc : IsAcyclic N)
    (Keep : A → Prop) : IsAcyclic (restrictNet N Keep) := by
  intro w v hw_ne hw
  have hwalk : ∀ {u x : V} {l : List {a : A // Keep a}},
      IsDirWalk (restrictNet N Keep) u x l → IsDirWalk N u x (l.map Subtype.val) := by
    intro u x l hl
    induction l generalizing u with
    | nil => exact hl
    | cons _ _ ih => exact ⟨hl.1, ih hl.2⟩
  exact hacyc (w.map Subtype.val) v (by cases w <;> simp_all) (hwalk hw)

/-- **Lemma 5 (Fiorini–Pashkovich 2013/2015, `§3.3.4`):** Every nonempty face `F` of a polytope
`P` with an `s-t` path extension `(N, π)` admits an `s-t` path extension obtained by deleting a
subset of arcs of `N` (preserving `IsNonnegProj`, `NoInSource`, `NoOutSink`, and `|A'| ≤ |A|`). -/
theorem lemma5_face_stPath_ef {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] {d : ℕ} {P F : Set (Fin d → ℚ)}
    {N : DiNet V A} {π : (A → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (hEF : IsSTPathEF P N π) (hface : IsFace P F) (hF_ne : F.Nonempty) :
    ∃ Keep : A → Prop,
      (∀ (_dec : DecidablePred Keep),
        IsSTPathEF F (restrictNet N Keep) (restrictProj Keep π)) ∧
      (IsNonnegProj π → ∀ (_dec : DecidablePred Keep), IsNonnegProj (restrictProj Keep π)) ∧
      (NoInSource N → NoInSource (restrictNet N Keep)) ∧
      (NoOutSink N → NoOutSink (restrictNet N Keep)) ∧
      (∀ (_dec : DecidablePred Keep), Fintype.card {a : A // Keep a} ≤ Fintype.card A) := by
  rcases hface with ⟨hFP, rfl | ⟨c, δ, hvalid, hF_eq⟩⟩
  · exfalso; exact hF_ne.ne_empty rfl
  let Keep : A → Prop := fun a => ∃ φ ∈ flowPoly N 1, c ⬝ᵥ π φ = δ ∧ 0 < φ a
  refine ⟨Keep, ?_, ?_, fun h a => h a.1, fun h a => h a.1,
    fun dec => Fintype.card_subtype_le _⟩
  · intro dec
    refine ⟨restrictNet_isAcyclic hEF.1 Keep, ?_⟩
    have hnet_ext : ∀ (φ' : {a : A // Keep a} → ℚ) (v : V),
        netOut N (fun a => if h : Keep a then φ' ⟨a, h⟩ else 0) v =
          netOut (restrictNet N Keep) φ' v := fun φ' v => by
      change (∑ a : A, if N.tail a = v then (if h : Keep a then φ' ⟨a, h⟩ else 0) else 0) -
          (∑ a : A, if N.head a = v then (if h : Keep a then φ' ⟨a, h⟩ else 0) else 0) =
        (∑ a : {a : A // Keep a}, if N.tail a.1 = v then φ' a else 0) -
          (∑ a : {a : A // Keep a}, if N.head a.1 = v then φ' a else 0)
      exact netOut_subtype_ext N.tail N.head Keep φ' v
    have hkeep_supp : ∀ φ ∈ flowPoly N 1, c ⬝ᵥ π φ = δ → ∀ a, ¬ Keep a → φ a = 0 := by
      intro φ hφ hcδ a hna; by_contra hne
      exact hna ⟨φ, hφ, hcδ, lt_of_le_of_ne (hφ.1 a) (Ne.symm hne)⟩
    let Skeep : Finset A := Finset.univ.filter Keep
    have hS_ne : Skeep.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hF_ne
      rw [hF_eq] at hx₀
      have hx₀P := hx₀.1
      rw [← hEF.2] at hx₀P
      rcases hx₀P with ⟨φ₀, hφ₀, hπ₀⟩
      have hne0 : ∃ a : A, 0 < φ₀ a := by
        by_contra hno; push Not at hno
        have hall0 : ∀ a, φ₀ a = 0 := fun a => le_antisymm (hno a) (hφ₀.1 a)
        have hsrc0 : netOut N φ₀ N.source = 0 := by simp [netOut, hall0]
        rw [hφ₀.2.2] at hsrc0; norm_num at hsrc0
      obtain ⟨a₀, ha₀⟩ := hne0
      exact ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, φ₀, hφ₀, hπ₀ ▸ hx₀.2, ha₀⟩⟩
    have hbar_exists : ∃ φ_bar ∈ flowPoly N 1,
        c ⬝ᵥ π φ_bar = δ ∧ ∀ a : A, Keep a → 0 < φ_bar a := by
      choose Φ hΦ_mem hΦ_val hΦ_pos using fun a : {a : A // Keep a} => a.2
      let m : ℕ := Fintype.card {a : A // Keep a}
      have hm_pos : 0 < m := by
        obtain ⟨a₀, ha₀⟩ := hS_ne
        exact Fintype.card_pos_iff.mpr ⟨⟨a₀, (Finset.mem_filter.mp ha₀).2⟩⟩
      let φ_bar : A → ℚ := ((m : ℚ)⁻¹) • ∑ a : {a : A // Keep a}, Φ a
      have hm_q_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm_pos
      refine ⟨φ_bar, ⟨fun b => ?_, fun v hvs hvt => ?_, ?_⟩, ?_, fun a ha => ?_⟩
      · simp only [φ_bar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hm_q_pos))
          (Finset.sum_nonneg fun a _ => (hΦ_mem a).1 b)
      · simp only [φ_bar, netOut_smul, netOut_finset_sum]
        have hz : ∑ a : {a : A // Keep a}, netOut N (Φ a) v = 0 :=
          Finset.sum_eq_zero fun a _ => (hΦ_mem a).2.1 v hvs hvt
        rw [hz, mul_zero]
      · simp only [φ_bar, netOut_smul, netOut_finset_sum]
        have hone : ∑ a : {a : A // Keep a}, netOut N (Φ a) N.source = (m : ℚ) := by
          have : ∑ a : {a : A // Keep a}, netOut N (Φ a) N.source =
              ∑ _a : {a : A // Keep a}, (1 : ℚ) := Finset.sum_congr rfl fun a _ => (hΦ_mem a).2.2
          rw [this]; simp [m]
        rw [hone, inv_mul_cancel₀ (ne_of_gt hm_q_pos)]
      · simp only [φ_bar, map_smul, map_sum, dotProduct_smul, dotProduct_sum, smul_eq_mul]
        have hsum_δ : ∑ a : {a : A // Keep a}, c ⬝ᵥ π (Φ a) = (m : ℚ) * δ := by
          have : ∑ a : {a : A // Keep a}, c ⬝ᵥ π (Φ a) = ∑ _a : {a : A // Keep a}, δ :=
            Finset.sum_congr rfl fun a _ => hΦ_val a
          rw [this]; simp [m]
        rw [hsum_δ, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hm_q_pos), one_mul]
      · simp only [φ_bar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        refine mul_pos (inv_pos.mpr hm_q_pos) ?_
        have hsingle := Finset.single_le_sum (f := fun b : {x : A // Keep x} => Φ b a)
          (fun b _ => (hΦ_mem b).1 a) (Finset.mem_univ ⟨a, ha⟩)
        linarith [hΦ_pos ⟨a, ha⟩]
    obtain ⟨φ_bar, hbar_mem, hbar_val, hbar_pos⟩ := hbar_exists
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨φ', hφ', rfl⟩
      let φ : A → ℚ := fun a => if h : Keep a then φ' ⟨a, h⟩ else 0
      have hφ_mem : φ ∈ flowPoly N 1 :=
        ⟨fun a => by dsimp [φ]; split_ifs; exact hφ'.1 _; exact le_refl 0,
         fun v hvs hvt => by rw [hnet_ext]; exact hφ'.2.1 v hvs hvt,
         by rw [hnet_ext]; exact hφ'.2.2⟩
      have hxP : π φ ∈ P := hEF.2 ▸ ⟨φ, hφ_mem, rfl⟩
      have hle : c ⬝ᵥ π φ ≤ δ := hvalid _ hxP
      have hge : δ ≤ c ⬝ᵥ π φ := by
        let ratios : Finset ℚ := insert (1 : ℚ) (Skeep.image fun a =>
          if φ a = 0 then 1 else φ_bar a / (2 * φ a))
        have hratios_ne : ratios.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
        let ε : ℚ := ratios.min' hratios_ne
        have hε_pos : 0 < ε := by
          dsimp only [ε]
          rcases Finset.mem_insert.mp (ratios.min'_mem hratios_ne) with heq | himg
          · rw [heq]; norm_num
          · obtain ⟨a, ha, heq⟩ := Finset.mem_image.mp himg
            rw [← heq]; split_ifs with ha0
            · norm_num
            · exact div_pos (hbar_pos a (Finset.mem_filter.mp ha).2)
                (by linarith [lt_of_le_of_ne (hφ_mem.1 a) (Ne.symm ha0)])
        have hε_le : ∀ a : A, ε * φ a ≤ φ_bar a := fun a => by
          by_cases ha : Keep a
          · by_cases ha0 : φ a = 0
            · rw [ha0, mul_zero]; exact le_of_lt (hbar_pos a ha)
            · have ha_pos : 0 < φ a := lt_of_le_of_ne (hφ_mem.1 a) (Ne.symm ha0)
              have hmem_r : φ_bar a / (2 * φ a) ∈ ratios :=
                Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩, by simp [ha0]⟩)
              have hmin : ε ≤ φ_bar a / (2 * φ a) := Finset.min'_le ratios _ hmem_r
              have hmul := mul_le_mul_of_nonneg_right hmin (le_of_lt (by linarith : 0 < 2 * φ a))
              rw [div_mul_cancel₀ _ (by linarith : 2 * φ a ≠ 0)] at hmul
              linarith [hbar_pos a ha]
          · have hφa0 : φ a = 0 := by simp [φ, ha]
            rw [hφa0, mul_zero]; exact hbar_mem.1 a
        let ψ : A → ℚ := (1 + ε) • φ_bar - ε • φ
        have hψ_mem : ψ ∈ flowPoly N 1 :=
          ⟨fun a => by
             simp only [ψ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
             linarith [hε_le a, mul_nonneg (le_of_lt hε_pos) (hbar_mem.1 a)],
           fun v hvs hvt => by
             have h1 : ψ = (1 + ε) • φ_bar + (-ε) • φ := by ext a; simp [ψ]; ring
             rw [h1, netOut_add, netOut_smul, netOut_smul, hbar_mem.2.1 v hvs hvt,
               hφ_mem.2.1 v hvs hvt, mul_zero, mul_zero, add_zero],
           by have h1 : ψ = (1 + ε) • φ_bar + (-ε) • φ := by ext a; simp [ψ]; ring
              rw [h1, netOut_add, netOut_smul, netOut_smul, hbar_mem.2.2, hφ_mem.2.2]; ring⟩
        have hψ_le := hvalid (π ψ) (hEF.2 ▸ ⟨ψ, hψ_mem, rfl⟩)
        have hdot : c ⬝ᵥ π ψ = (1 + ε) * δ - ε * (c ⬝ᵥ π φ) := by
          have h1 : ψ = (1 + ε) • φ_bar + (-ε) • φ := by ext a; simp [ψ]; ring
          rw [h1, map_add, map_smul, map_smul, dotProduct_add, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, hbar_val]; ring
        rw [hdot] at hψ_le
        exact le_of_mul_le_mul_left (by linarith : ε * δ ≤ ε * (c ⬝ᵥ π φ)) hε_pos
      rw [hF_eq]; exact ⟨hxP, le_antisymm hle hge⟩
    · intro hxF
      rw [hF_eq] at hxF
      have hxP := hxF.1
      rw [← hEF.2] at hxP
      rcases hxP with ⟨φ, hφ, rfl⟩
      let φ' : {a : A // Keep a} → ℚ := fun a => φ a.1
      have hφ_ext : (fun a => if h : Keep a then φ' ⟨a, h⟩ else 0) = φ := by
        ext a; split_ifs with ha; rfl; exact (hkeep_supp φ hφ hxF.2 a ha).symm
      refine ⟨φ', ⟨fun a => hφ.1 a.1,
        fun v hvs hvt => by rw [← hnet_ext, hφ_ext]; exact hφ.2.1 v hvs hvt,
        by rw [← hnet_ext, hφ_ext]; exact hφ.2.2⟩,
        by change π (fun a => if h : Keep a then φ' ⟨a, h⟩ else 0) = π φ; rw [hφ_ext]⟩
  · intro hnn dec i a
    change 0 ≤ π (fun b => if h : Keep b then (Pi.single a (1 : ℚ) : {a : A // Keep a} → ℚ) ⟨b, h⟩
      else 0) i
    rw [extend_single_subtype Keep a]
    exact hnn i a.1

end Lemmas4And5

/-! ## Section 5: Anchor Bridges to `LinSys` and `IsRationalPolyhedron` -/

section AnchorBridges

/-- Flow polyhedron `flowPoly N k` expressed explicitly as a `BB23PolyhedralCircuitsCore.LinSys`
in `ℚ^{|A|}`. -/
noncomputable def flowLinSys {V A : Type} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (N : DiNet V A) (k : ℚ) :
    LinSys (Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink} + 1)
      (Fintype.card A) (Fintype.card A) :=
  let Vint := {v : V // v ≠ N.source ∧ v ≠ N.sink}
  let eV := Fintype.equivFin Vint
  let eA := Fintype.equivFin A
  let nv := Fintype.card Vint
  { A := Matrix.of fun r j =>
      if hr : r.val < nv then
        let v := (eV.symm ⟨r.val, hr⟩).1
        let a := eA.symm j
        (if N.tail a = v then (1 : ℚ) else 0) - (if N.head a = v then 1 else 0)
      else
        let a := eA.symm j
        (if N.tail a = N.source then (1 : ℚ) else 0) - (if N.head a = N.source then 1 else 0)
    b := fun r => if r.val < nv then 0 else k
    B := -1
    d := 0 }

/-- Exact equivalence between `flowPoly N k` and `(flowLinSys N k).poly`. -/
theorem mem_flowPoly_iff_mem_flowLinSys {V A : Type} [Fintype V] [Fintype A]
    [DecidableEq V] [DecidableEq A] (N : DiNet V A) (k : ℚ) (φ : A → ℚ) :
    φ ∈ flowPoly N k ↔ (fun j => φ ((Fintype.equivFin A).symm j)) ∈ (flowLinSys N k).poly := by
  let eV := Fintype.equivFin {v : V // v ≠ N.source ∧ v ≠ N.sink}
  let eA := Fintype.equivFin A
  have hrow : ∀ r : Fin (Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink} + 1),
      ((flowLinSys N k).A *ᵥ fun j => φ ((Fintype.equivFin A).symm j)) r =
      netOut N φ (if hr : r.val < Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink}
        then (eV.symm ⟨r.val, hr⟩).1 else N.source) :=
    fun r => by
    simp only [flowLinSys, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← Equiv.sum_comp (Fintype.equivFin A)]
    simp only [Equiv.symm_apply_apply, netOut, ← Finset.sum_sub_distrib]
    by_cases hr : r.val < Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink}
    · simp only [hr, ↓reduceDIte]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
    · simp only [hr, ↓reduceDIte]
      exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  constructor
  · intro hφ
    refine ⟨funext fun r => ?_, fun j => ?_⟩
    · rw [hrow r]
      by_cases hr : r.val < Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink}
      · simp only [hr, ↓reduceDIte, flowLinSys]
        exact hφ.2.1 (eV.symm ⟨r.val, hr⟩).1 (eV.symm ⟨r.val, hr⟩).2.1 (eV.symm ⟨r.val, hr⟩).2.2
      · simp only [hr, ↓reduceDIte, flowLinSys]
        exact hφ.2.2
    · simp only [flowLinSys, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
        neg_nonpos]
      exact hφ.1 ((Fintype.equivFin A).symm j)
  · intro ⟨hA, hB⟩
    refine ⟨fun a => ?_, fun v hvs hvt => ?_, ?_⟩
    · have hj := hB (eA a)
      simp only [flowLinSys, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply, Pi.zero_apply,
        neg_nonpos] at hj
      simpa [eA] using hj
    · let r : Fin (Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink} + 1) :=
        ⟨(eV ⟨v, hvs, hvt⟩).val, by omega⟩
      have hr : r.val < Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink} :=
        (eV ⟨v, hvs, hvt⟩).isLt
      have hAr := congrFun hA r
      rw [hrow r] at hAr
      simp only [hr, ↓reduceDIte, flowLinSys] at hAr
      have hev : (eV.symm ⟨r.val, hr⟩).1 = v := by simp [r, eV]
      rwa [hev] at hAr
    · let r : Fin (Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink} + 1) :=
        ⟨Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink}, by omega⟩
      have hnot : ¬ (r.val < Fintype.card {v : V // v ≠ N.source ∧ v ≠ N.sink}) := by simp [r]
      have hAr := congrFun hA r
      rw [hrow r] at hAr
      simp only [hnot, ↓reduceDIte, flowLinSys] at hAr
      exact hAr

end AnchorBridges

end PNP.FioriniP13FlowPathEFCore

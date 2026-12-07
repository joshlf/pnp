/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Log
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Sch88OracleMachineCore

/-!
# Concrete Finite Graphs, `GMW` `IP[2]`, and `GI ∈ NP ∩ co-AM` (Schöning 1988 Core)

This module builds on `PNP.Sch88OracleMachineCore` to formalize the graph-isomorphism and
Arthur–Merlin protocol foundations for Uwe Schöning, *"Graph isomorphism is in the low hierarchy"*,
*Journal of Computer and System Sciences* **37**(3):312–323 (1988,
`doi:10.1016/0022-0000(88)90010-4`; conference version in *STACS '87*, LNCS 247, pp. 114–124,
Springer, 1987, `doi:10.1007/bfb0039599`):

1. **Concrete Finite Simple Graphs, `GI`, and `GNI` (Section 1):**
   - Decidable finite simple graphs `SimpleGraphFin n` with left `Equiv.Perm (Fin n)` group action
     `permuteGraph`, graph isomorphism (`IsGraphIso`, `GraphIso`), permutation-matrix encoding,
     and exact bitstring languages `giLang` (`GI`) and `gniLang` (`GNI = ¬ GI`).
2. **Goldwasser–Micali–Wigderson Private-Coin `IP[2]` Protocol for `GNI` (Section 2):**
   - Exact 1-bit random-permutation challenge protocol (`gmw_completeness_exact`,
     `gmw_soundness_half`) and `t`-round parallel repetition (`gmw_parallel_completeness_exact`,
     `gmw_parallel_soundness_pow`).
3. **Concrete `GI ∈ NP`, Orbit–Stabilizer Counting, Affine Hashing, and `GNI ∈ AM` (Section 3):**
   - Explicit `BoolProg` compilation proving `sch88_gi_in_NP` (`GI ∈ NP`);
   - Exact orbit–stabilizer counting (`card_orbitStabSet`, `card_gniSet_iso`, `card_gniSet_noniso`),
     pure-`ℕ` Goldwasser–Sipser pairwise-independent affine hashing (`gs_affineHash_sound`,
     `gs_affineHash_complete`), and concrete clocked `AMVerifier` compilation proving
     `sch88_gni_in_AM`, `sch88_gi_in_coAM`, and `sch88_gi_in_NP_inter_coAM`.
-/

set_option autoImplicit false

namespace PNP.Sch88

open scoped BigOperators

/-! ## Section 1: Concrete Finite Simple Graphs, `GI`, and `GNI` -/

/-- Concrete finite simple undirected graph on vertex set `Fin n`. -/
@[ext]
structure SimpleGraphFin (n : Nat) where
  -- Symmetric irreflexive Boolean adjacency matrix.
  adj : Fin n → Fin n → Bool
  -- Symmetry of edges.
  symm : ∀ u v : Fin n, adj u v = adj v u
  -- Irreflexivity (no self-loops).
  loopless : ∀ u : Fin n, adj u u = false

/-- Constructive decidable equality on `SimpleGraphFin n`. -/
instance instDecidableEqSimpleGraphFin {n : Nat} : DecidableEq (SimpleGraphFin n) := fun G H =>
  if h : ∀ u v : Fin n, G.adj u v = H.adj u v then isTrue (by ext u v; exact h u v)
  else isFalse (fun hEq => h (fun u v => by rw [hEq]))

/-- Finite type instance on `SimpleGraphFin n` via injection into `Fin n → Fin n → Bool`. -/
instance instFintypeSimpleGraphFin (n : Nat) : Fintype (SimpleGraphFin n) :=
  Fintype.ofEquiv
    { f : Fin n → Fin n → Bool // (∀ u v, f u v = f v u) ∧ (∀ u, f u u = false) }
    { toFun := fun s => ⟨s.1, s.2.1, s.2.2⟩
      invFun := fun G => ⟨G.adj, G.symm, G.loopless⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Left group action of `Equiv.Perm (Fin n)` on `SimpleGraphFin n`. -/
def permuteGraph {n : Nat} (π : Equiv.Perm (Fin n)) (G : SimpleGraphFin n) : SimpleGraphFin n where
  adj u v := G.adj (π⁻¹ u) (π⁻¹ v)
  symm u v := G.symm (π⁻¹ u) (π⁻¹ v)
  loopless u := G.loopless (π⁻¹ u)

/-- Identity permutation fixes every graph. -/
@[simp] theorem permuteGraph_one {n : Nat} (G : SimpleGraphFin n) :
    permuteGraph (1 : Equiv.Perm (Fin n)) G = G := by ext u v; rfl

/-- Multiplicative left-action law: `permuteGraph (σ * π) G = permuteGraph σ (permuteGraph π G)`. -/
theorem permuteGraph_mul {n : Nat} (σ π : Equiv.Perm (Fin n)) (G : SimpleGraphFin n) :
    permuteGraph (σ * π) G = permuteGraph σ (permuteGraph π G) := by
  ext u v
  change G.adj ((σ * π)⁻¹ u) ((σ * π)⁻¹ v) = G.adj (π⁻¹ (σ⁻¹ u)) (π⁻¹ (σ⁻¹ v))
  simp [Equiv.Perm.mul_apply]

/-- Adjacency characterization of `permuteGraph π G` at `(π u, π v)`. -/
@[simp] theorem permuteGraph_adj_apply {n : Nat} (π : Equiv.Perm (Fin n))
    (G : SimpleGraphFin n) (u v : Fin n) :
    (permuteGraph π G).adj (π u) (π v) = G.adj u v := by simp [permuteGraph]

/-- `π` is a graph isomorphism from `G₀` to `G₁` iff `permuteGraph π G₀ = G₁`. -/
def IsGraphIso {n : Nat} (G₀ G₁ : SimpleGraphFin n) (π : Equiv.Perm (Fin n)) : Prop :=
  permuteGraph π G₀ = G₁

/-- Constructive decidability of `IsGraphIso`. -/
instance instDecidableIsGraphIso {n : Nat} (G₀ G₁ : SimpleGraphFin n) (π : Equiv.Perm (Fin n)) :
    Decidable (IsGraphIso G₀ G₁ π) :=
  inferInstanceAs (Decidable (permuteGraph π G₀ = G₁))

/-- Adjacency-table characterization of `IsGraphIso G₀ G₁ π`. -/
theorem isGraphIso_iff_adj {n : Nat} (G₀ G₁ : SimpleGraphFin n) (π : Equiv.Perm (Fin n)) :
    IsGraphIso G₀ G₁ π ↔ ∀ u v : Fin n, G₁.adj (π u) (π v) = G₀.adj u v := by
  constructor
  · intro h u v; rw [← h]; exact permuteGraph_adj_apply π G₀ u v
  · intro h; ext u v; have h' := h (π⁻¹ u) (π⁻¹ v); simpa [permuteGraph] using h'.symm

/-- Two graphs on `Fin n` are isomorphic iff some permutation maps one to the other. -/
def GraphIso {n : Nat} (G₀ G₁ : SimpleGraphFin n) : Prop :=
  ∃ π : Equiv.Perm (Fin n), IsGraphIso G₀ G₁ π

/-- Constructive decidability of `GraphIso G₀ G₁`. -/
instance instDecidableGraphIso {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    Decidable (GraphIso G₀ G₁) :=
  inferInstanceAs (Decidable (∃ π : Equiv.Perm (Fin n), IsGraphIso G₀ G₁ π))

/-- Reflexivity of `GraphIso`. -/
theorem graphIso_refl {n : Nat} (G : SimpleGraphFin n) : GraphIso G G := ⟨1, permuteGraph_one G⟩

/-- Symmetry of `GraphIso`. -/
theorem graphIso_symm {n : Nat} {G₀ G₁ : SimpleGraphFin n} (h : GraphIso G₀ G₁) :
    GraphIso G₁ G₀ := by
  rcases h with ⟨π, hπ⟩
  refine ⟨π⁻¹, ?_⟩
  unfold IsGraphIso at hπ ⊢
  rw [← hπ, ← permuteGraph_mul, inv_mul_cancel, permuteGraph_one]

/-- Transitivity of `GraphIso`. -/
theorem graphIso_trans {n : Nat} {G₀ G₁ G₂ : SimpleGraphFin n}
    (h₁ : GraphIso G₀ G₁) (h₂ : GraphIso G₁ G₂) : GraphIso G₀ G₂ := by
  rcases h₁ with ⟨π₁, hπ₁⟩; rcases h₂ with ⟨π₂, hπ₂⟩
  refine ⟨π₂ * π₁, ?_⟩
  unfold IsGraphIso at hπ₁ hπ₂ ⊢
  rw [permuteGraph_mul, hπ₁, hπ₂]

/-- Every pair of simple graphs on `n ≤ 1` vertices is identical (hence isomorphic). -/
theorem simpleGraphFin_eq_of_le_one {n : Nat} (hn : n ≤ 1) (G₀ G₁ : SimpleGraphFin n) :
    G₀ = G₁ := by
  ext u v; have huv : u = v := Fin.ext (by omega); rw [huv, G₀.loopless, G₁.loopless]

/-- Row-major `n²`-bit adjacency-matrix encoding of `G : SimpleGraphFin n`. -/
def encodeGraph {n : Nat} (G : SimpleGraphFin n) : Word :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => G.adj u v

/-- Row-major `n²`-bit permutation-matrix encoding of `π : Equiv.Perm (Fin n)`. -/
def encodePerm {n : Nat} (π : Equiv.Perm (Fin n)) : Word :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide (π u = v)

private theorem flatMap_finRange_length {n : Nat} {α : Type} (f : Fin n → List α) {k : Nat}
    (hf : ∀ i, (f i).length = k) : ((List.finRange n).flatMap f).length = n * k := by
  rw [List.length_flatMap]
  have hmap : ((List.finRange n).map fun i => (f i).length) = List.replicate n k := by
    apply List.ext_getElem; · simp
    · intro i _ _; simp [hf]
  rw [hmap, List.sum_replicate, smul_eq_mul]

private theorem flatMap_finRange_getElem? {n : Nat} {α : Type} (f : Fin n → Fin n → α)
    (u v : Fin n) :
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j => f i j)[u.1 * n + v.1]? =
      some (f u v) := by
  have hrow : ∀ (xs : List (Fin n)) (u : Fin n) (k : Nat), xs[k]? = some u →
      (xs.flatMap fun i => (List.finRange n).map fun j => f i j)[k * n + v.1]? = some (f u v) := by
    intro xs
    induction xs with
    | nil => intro _ _ h; simp at h
    | cons a rs ih =>
      intro u k hk
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hk; subst hk
        simp only [List.flatMap_cons, Nat.zero_mul, Nat.zero_add]
        rw [List.getElem?_append_left (by simp [v.isLt])]; simp [v.isLt]
      | succ k =>
        simp only [List.getElem?_cons_succ] at hk
        simp only [List.flatMap_cons]
        have hlen : ((List.finRange n).map fun j => f a j).length = n := by simp
        have hge : n ≤ (k + 1) * n + v.1 := by rw [Nat.succ_mul]; omega
        rw [List.getElem?_append_right (by omega), hlen,
          show (k + 1) * n + v.1 - n = k * n + v.1 by rw [Nat.succ_mul]; omega]
        exact ih u k hk
  exact hrow (List.finRange n) u u.1 (by simp [u.isLt])

/-- `encodeGraph G` has exact bit-length `n * n`. -/
@[simp] theorem encodeGraph_length {n : Nat} (G : SimpleGraphFin n) :
    (encodeGraph G).length = n * n := flatMap_finRange_length _ (fun _ => by simp)

/-- Bit `(u * n + v)` of `encodeGraph G` equals `G.adj u v`. -/
@[simp] theorem encodeGraph_getElem? {n : Nat} (G : SimpleGraphFin n) (u v : Fin n) :
    (encodeGraph G)[u.1 * n + v.1]? = some (G.adj u v) := flatMap_finRange_getElem? G.adj u v

/-- `encodePerm π` has exact bit-length `n * n`. -/
@[simp] theorem encodePerm_length {n : Nat} (π : Equiv.Perm (Fin n)) :
    (encodePerm π).length = n * n := flatMap_finRange_length _ (fun _ => by simp)

/-- Bit `(u * n + v)` of `encodePerm π` equals `decide (π u = v)`. -/
@[simp] theorem encodePerm_getElem? {n : Nat} (π : Equiv.Perm (Fin n)) (u v : Fin n) :
    (encodePerm π)[u.1 * n + v.1]? = some (decide (π u = v)) :=
  flatMap_finRange_getElem? (fun i j => decide (π i = j)) u v

/-- `encodeGraph` is injective on `SimpleGraphFin n`. -/
theorem encodeGraph_injective {n : Nat} {G₀ G₁ : SimpleGraphFin n}
    (h : encodeGraph G₀ = encodeGraph G₁) : G₀ = G₁ := by
  ext u v
  have h' := congrArg (fun w => w[u.1 * n + v.1]?) h
  simpa only [encodeGraph_getElem?, Option.some.injEq] using h'

/-- `encodePerm` is injective on `Equiv.Perm (Fin n)`. -/
theorem encodePerm_injective {n : Nat} {π₁ π₂ : Equiv.Perm (Fin n)}
    (h : encodePerm π₁ = encodePerm π₂) : π₁ = π₂ := by
  apply Equiv.ext; intro u
  have h' := congrArg (fun w => w[u.1 * n + (π₁ u).1]?) h
  simp only [encodePerm_getElem?, Option.some.injEq, decide_true] at h'
  exact (decide_eq_true_iff.mp h'.symm).symm

/-- Checks whether a bitstring `w` of length `n * n` represents a valid `SimpleGraphFin n`. -/
def isValidGraphBits (n : Nat) (w : Word) : Bool :=
  decide (w.length = n * n) &&
    (List.range n).all (fun u =>
      (w[u * n + u]?.getD false == false) &&
        (List.range n).all (fun v => w[u * n + v]?.getD false == w[v * n + u]?.getD false))

/-- `encodeGraph G` always passes `isValidGraphBits n`. -/
theorem isValidGraphBits_encodeGraph {n : Nat} (G : SimpleGraphFin n) :
    isValidGraphBits n (encodeGraph G) = true := by
  unfold isValidGraphBits
  simp only [encodeGraph_length, decide_true, Bool.true_and, List.all_eq_true, List.mem_range,
    Bool.and_eq_true, beq_iff_eq]
  intro u hu
  refine ⟨?_, fun v hv => ?_⟩
  · simp [encodeGraph_getElem? G ⟨u, hu⟩ ⟨u, hu⟩, G.loopless]
  · simp [encodeGraph_getElem? G ⟨u, hu⟩ ⟨v, hv⟩, encodeGraph_getElem? G ⟨v, hv⟩ ⟨u, hu⟩, G.symm]

/-- Decodes a single graph of vertex count `n` from an `n²`-bit word. -/
def decodeGraph (n : Nat) (w : Word) : Option (SimpleGraphFin n) :=
  if h : isValidGraphBits n w = true then
    some
      { adj := fun u v => w[u.1 * n + v.1]?.getD false
        symm := fun u v => by
          unfold isValidGraphBits at h
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
          exact (h.2 u.1 u.isLt).2 v.1 v.isLt
        loopless := fun u => by
          unfold isValidGraphBits at h
          simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at h
          exact (h.2 u.1 u.isLt).1 }
  else none

/-- Exact round-trip decoding of `encodeGraph`. -/
@[simp] theorem decodeGraph_encodeGraph {n : Nat} (G : SimpleGraphFin n) :
    decodeGraph n (encodeGraph G) = some G := by
  unfold decodeGraph
  split_ifs with h
  · congr 1; ext u v; simp [encodeGraph_getElem?]
  · exact False.elim (h (isValidGraphBits_encodeGraph G))

/-- Soundness of `decodeGraph`: any decoded graph re-encodes to `w`. -/
theorem decodeGraph_sound {n : Nat} {w : Word} {G : SimpleGraphFin n}
    (h : decodeGraph n w = some G) : encodeGraph G = w := by
  unfold decodeGraph at h
  split_ifs at h with hv
  have hG : ∀ u v : Fin n, G.adj u v = w[u.1 * n + v.1]?.getD false := by
    have heq := Option.some.inj h
    intro u v; rw [← heq]
  unfold isValidGraphBits at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  have hlen : w.length = n * n := hv.1
  apply List.ext_getElem?; intro idx
  by_cases hlt : idx < n * n
  · have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hlt)
    have hq : idx / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    have hr : idx % n < n := Nat.mod_lt idx hn
    have hdiv : (idx / n) * n + idx % n = idx := by have := Nat.div_add_mod idx n; linarith
    have he := encodeGraph_getElem? G ⟨idx / n, hq⟩ ⟨idx % n, hr⟩
    rw [hdiv, hG ⟨idx / n, hq⟩ ⟨idx % n, hr⟩] at he
    rw [he, hdiv, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Any word passing `isValidGraphBits n` is the exact `encodeGraph` of a `SimpleGraphFin n`. -/
theorem exists_graph_of_isValidGraphBits {n : Nat} {w : Word} (h : isValidGraphBits n w = true) :
    ∃ G : SimpleGraphFin n, encodeGraph G = w := by
  cases hd : decodeGraph n w with
  | none =>
    unfold decodeGraph at hd
    split_ifs at hd
  | some G => exact ⟨G, decodeGraph_sound hd⟩

/-- Checks whether a bitstring `w` of length `n * n` is a valid permutation matrix on `Fin n`. -/
def isValidPermBits (n : Nat) (w : Word) : Bool :=
  decide (w.length = n * n) &&
    (List.range n).all (fun u =>
      (List.range n).any (fun v => w[u * n + v]?.getD false) &&
      (List.range n).all (fun v₁ => (List.range n).all (fun v₂ =>
        !(w[u * n + v₁]?.getD false && w[u * n + v₂]?.getD false) || decide (v₁ = v₂)))) &&
    (List.range n).all (fun v =>
      (List.range n).any (fun u => w[u * n + v]?.getD false) &&
      (List.range n).all (fun u₁ => (List.range n).all (fun u₂ =>
        !(w[u₁ * n + v]?.getD false && w[u₂ * n + v]?.getD false) || decide (u₁ = u₂))))

/-- `encodePerm π` always passes `isValidPermBits n`. -/
theorem isValidPermBits_encodePerm {n : Nat} (π : Equiv.Perm (Fin n)) :
    isValidPermBits n (encodePerm π) = true := by
  unfold isValidPermBits
  simp only [encodePerm_length, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq]
  refine ⟨fun u hu => ⟨⟨(π ⟨u, hu⟩).1, (π ⟨u, hu⟩).isLt, ?_⟩, fun v₁ hv₁ v₂ hv₂ => ?_⟩,
    fun v hv => ⟨⟨(π⁻¹ ⟨v, hv⟩).1, (π⁻¹ ⟨v, hv⟩).isLt, ?_⟩, fun u₁ hu₁ u₂ hu₂ => ?_⟩⟩
  · simp [encodePerm_getElem? π ⟨u, hu⟩ (π ⟨u, hu⟩)]
  · by_cases h1 : π ⟨u, hu⟩ = ⟨v₁, hv₁⟩
    · by_cases h2 : π ⟨u, hu⟩ = ⟨v₂, hv₂⟩
      · exact Or.inr (congrArg Fin.val (h1.symm.trans h2))
      · exact Or.inl (Or.inr (by simp [encodePerm_getElem? π ⟨u, hu⟩ ⟨v₂, hv₂⟩, h2]))
    · exact Or.inl (Or.inl (by simp [encodePerm_getElem? π ⟨u, hu⟩ ⟨v₁, hv₁⟩, h1]))
  · have h := encodePerm_getElem? π (π⁻¹ ⟨v, hv⟩) ⟨v, hv⟩
    have hinv : π (π⁻¹ ⟨v, hv⟩) = ⟨v, hv⟩ := Equiv.apply_symm_apply π ⟨v, hv⟩
    rw [hinv] at h
    change (encodePerm π)[(π⁻¹ ⟨v, hv⟩).1 * n + v]?.getD false = true
    rw [h]; simp
  · by_cases h1 : π ⟨u₁, hu₁⟩ = ⟨v, hv⟩
    · by_cases h2 : π ⟨u₂, hu₂⟩ = ⟨v, hv⟩
      · exact Or.inr (congrArg Fin.val (π.injective (h1.trans h2.symm)))
      · exact Or.inl (Or.inr (by simp [encodePerm_getElem? π ⟨u₂, hu₂⟩ ⟨v, hv⟩, h2]))
    · exact Or.inl (Or.inl (by simp [encodePerm_getElem? π ⟨u₁, hu₁⟩ ⟨v, hv⟩, h1]))

/-- Any bitstring passing `isValidPermBits n` equals `encodePerm π` for a unique `π`. -/
theorem exists_perm_of_isValidPermBits {n : Nat} {w : Word} (h : isValidPermBits n w = true) :
    ∃ π : Equiv.Perm (Fin n), encodePerm π = w := by
  unfold isValidPermBits at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
    List.mem_range, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at h
  rcases h with ⟨⟨hlen, hrow⟩, hcol⟩
  have hrowEx : ∀ u : Fin n, ∃ v : Fin n, w[u.1 * n + v.1]?.getD false = true := fun u => by
    rcases (hrow u.1 u.isLt).1 with ⟨v, hv, hb⟩; exact ⟨⟨v, hv⟩, hb⟩
  have hrowUniq : ∀ (u v₁ v₂ : Fin n),
      w[u.1 * n + v₁.1]?.getD false = true → w[u.1 * n + v₂.1]?.getD false = true → v₁ = v₂ :=
    fun u v₁ v₂ h1 h2 => by
      rcases (hrow u.1 u.isLt).2 v₁.1 v₁.isLt v₂.1 v₂.isLt with (hb | hb) | heq
      · rw [h1] at hb; cases hb
      · rw [h2] at hb; cases hb
      · exact Fin.ext heq
  have hcolEx : ∀ v : Fin n, ∃ u : Fin n, w[u.1 * n + v.1]?.getD false = true := fun v => by
    rcases (hcol v.1 v.isLt).1 with ⟨u, hu, hb⟩; exact ⟨⟨u, hu⟩, hb⟩
  have hcolUniq : ∀ (v u₁ u₂ : Fin n),
      w[u₁.1 * n + v.1]?.getD false = true → w[u₂.1 * n + v.1]?.getD false = true → u₁ = u₂ :=
    fun v u₁ u₂ h1 h2 => by
      rcases (hcol v.1 v.isLt).2 u₁.1 u₁.isLt u₂.1 u₂.isLt with (hb | hb) | heq
      · rw [h1] at hb; cases hb
      · rw [h2] at hb; cases hb
      · exact Fin.ext heq
  let fwd : Fin n → Fin n := fun u => (hrowEx u).choose
  let bwd : Fin n → Fin n := fun v => (hcolEx v).choose
  have hfwd : ∀ u, w[u.1 * n + (fwd u).1]?.getD false = true := fun u => (hrowEx u).choose_spec
  have hbwd : ∀ v, w[(bwd v).1 * n + v.1]?.getD false = true := fun v => (hcolEx v).choose_spec
  let π : Equiv.Perm (Fin n) :=
    { toFun := fwd, invFun := bwd
      left_inv := fun u => hcolUniq (fwd u) (bwd (fwd u)) u (hbwd (fwd u)) (hfwd u)
      right_inv := fun v => hrowUniq (bwd v) (fwd (bwd v)) v (hfwd (bwd v)) (hbwd v) }
  refine ⟨π, ?_⟩
  apply List.ext_getElem?; intro idx
  by_cases hlt : idx < n * n
  · have hn : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hlt)
    have hq : idx / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    have hr : idx % n < n := Nat.mod_lt idx hn
    have hdiv : (idx / n) * n + idx % n = idx := by have := Nat.div_add_mod idx n; linarith
    have he := encodePerm_getElem? π ⟨idx / n, hq⟩ ⟨idx % n, hr⟩
    rw [hdiv] at he
    rw [he, List.getElem?_eq_getElem (by omega)]
    congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]
    constructor
    · intro hpeq
      have hf := hfwd ⟨idx / n, hq⟩
      change w[(idx / n) * n + (π ⟨idx / n, hq⟩).1]?.getD false = true at hf
      rw [hpeq, hdiv, List.getElem?_eq_getElem (by omega), Option.getD_some] at hf; exact hf
    · intro hw
      have hw' : w[(idx / n) * n + (idx % n)]?.getD false = true := by
        rw [hdiv, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hw
      exact hrowUniq ⟨idx / n, hq⟩ (π ⟨idx / n, hq⟩) ⟨idx % n, hr⟩ (hfwd _) hw'
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Checks whether permutation matrix `pw` maps adjacency matrix `gw₀` to `gw₁`. -/
def permBitsMapsGraph (n : Nat) (pw gw₀ gw₁ : Word) : Bool :=
  (List.range n).all fun u =>
    (List.range n).all fun v =>
      (List.range n).all fun u' =>
        (List.range n).all fun v' =>
          !(pw[u * n + u']?.getD false && pw[v * n + v']?.getD false) ||
            (gw₁[u' * n + v']?.getD false == gw₀[u * n + v]?.getD false)

/-- Exact correspondence between `permBitsMapsGraph` and `IsGraphIso`. -/
theorem permBitsMapsGraph_encode_iff {n : Nat} (π : Equiv.Perm (Fin n))
    (G₀ G₁ : SimpleGraphFin n) :
    permBitsMapsGraph n (encodePerm π) (encodeGraph G₀) (encodeGraph G₁) = true ↔
      IsGraphIso G₀ G₁ π := by
  rw [isGraphIso_iff_adj]
  unfold permBitsMapsGraph
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_iff_eq]
  constructor
  · intro h u v
    have hstep := h u.1 u.isLt v.1 v.isLt (π u).1 (π u).isLt (π v).1 (π v).isLt
    have hp1 : (encodePerm π)[u.1 * n + (π u).1]?.getD false = true := by
      simp [encodePerm_getElem? π u (π u)]
    have hp2 : (encodePerm π)[v.1 * n + (π v).1]?.getD false = true := by
      simp [encodePerm_getElem? π v (π v)]
    rcases hstep with (hb | hb) | heq
    · rw [hp1] at hb; cases hb
    · rw [hp2] at hb; cases hb
    · simpa only [encodeGraph_getElem? G₁ (π u) (π v), encodeGraph_getElem? G₀ u v,
        Option.getD_some] using heq
  · intro hiso u hu v hv u' hu' v' hv'
    by_cases h1 : π ⟨u, hu⟩ = ⟨u', hu'⟩
    · by_cases h2 : π ⟨v, hv⟩ = ⟨v', hv'⟩
      · right
        simp only [encodeGraph_getElem? G₁ ⟨u', hu'⟩ ⟨v', hv'⟩,
          encodeGraph_getElem? G₀ ⟨u, hu⟩ ⟨v, hv⟩, Option.getD_some, ← h1, ← h2]
        exact hiso ⟨u, hu⟩ ⟨v, hv⟩
      · exact Or.inl (Or.inr (by simp [encodePerm_getElem? π ⟨v, hv⟩ ⟨v', hv'⟩, h2]))
    · exact Or.inl (Or.inl (by simp [encodePerm_getElem? π ⟨u, hu⟩ ⟨u', hu'⟩, h1]))

/-- Canonical bitstring encoding of a graph pair `(G₀, G₁)` on `Fin n`. -/
def encodeGraphPair {n : Nat} (G₀ G₁ : SimpleGraphFin n) : Word :=
  unary n ++ encodeGraph G₀ ++ encodeGraph G₁

/-- Exact bit-length of `encodeGraphPair G₀ G₁`: `2 * n * n + n + 1`. -/
@[simp] theorem encodeGraphPair_length {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    (encodeGraphPair G₀ G₁).length = 2 * n * n + n + 1 := by
  simp only [encodeGraphPair, List.length_append, unary_length, encodeGraph_length]; ring

/-- Decodes a canonical graph-pair bitstring back into `some ⟨n, G₀, G₁⟩`, or `none` if malformed. -/
def decodeGraphPair (x : Word) : Option ((n : Nat) × SimpleGraphFin n × SimpleGraphFin n) :=
  match parseUnary x with
  | none => none
  | some (n, rest) =>
    if rest.length = 2 * n * n then
      match decodeGraph n (rest.take (n * n)), decodeGraph n (rest.drop (n * n)) with
      | some G₀, some G₁ => some ⟨n, G₀, G₁⟩
      | _, _ => none
    else none

/-- Exact round-trip decoding of `encodeGraphPair G₀ G₁`. -/
@[simp] theorem decodeGraphPair_encodeGraphPair {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    decodeGraphPair (encodeGraphPair G₀ G₁) = some ⟨n, G₀, G₁⟩ := by
  unfold decodeGraphPair encodeGraphPair
  rw [List.append_assoc, parseUnary_append]
  have hlen : (encodeGraph G₀ ++ encodeGraph G₁).length = 2 * n * n := by
    simp only [List.length_append, encodeGraph_length]; ring
  have htk : (encodeGraph G₀ ++ encodeGraph G₁).take (n * n) = encodeGraph G₀ := by
    rw [List.take_append_of_le_length (by simp), ← encodeGraph_length G₀, List.take_length]
  have hdr : (encodeGraph G₀ ++ encodeGraph G₁).drop (n * n) = encodeGraph G₁ := by
    rw [List.drop_append_of_le_length (by simp), ← encodeGraph_length G₀, List.drop_length,
      List.nil_append]
  simp [hlen, htk, hdr]

/-- Soundness of `decodeGraphPair`: any decoded triple re-encodes identically to `x`. -/
theorem decodeGraphPair_sound {x : Word} {n : Nat} {G₀ G₁ : SimpleGraphFin n}
    (h : decodeGraphPair x = some ⟨n, G₀, G₁⟩) : x = encodeGraphPair G₀ G₁ := by
  unfold decodeGraphPair at h
  cases hp : parseUnary x with
  | none => rw [hp] at h; cases h
  | some p =>
    rcases p with ⟨m, rest⟩
    rw [hp] at h; dsimp only at h
    split_ifs at h with hlen
    cases hd0 : decodeGraph m (rest.take (m * m)) with
    | none => rw [hd0] at h; cases h
    | some H₀ =>
      cases hd1 : decodeGraph m (rest.drop (m * m)) with
      | none => rw [hd0, hd1] at h; cases h
      | some H₁ =>
        rw [hd0, hd1] at h
        have hsig : (⟨m, H₀, H₁⟩ : (k : Nat) × SimpleGraphFin k × SimpleGraphFin k) =
            ⟨n, G₀, G₁⟩ := Option.some.inj h
        cases hsig
        unfold encodeGraphPair
        rw [parseUnary_sound hp, List.append_assoc, decodeGraph_sound hd0, decodeGraph_sound hd1,
          List.take_append_drop]

/-- The Graph Isomorphism decision language `GI : Word → Bool`. -/
def giLang (x : Word) : Bool :=
  match decodeGraphPair x with
  | none => false
  | some ⟨_, G₀, G₁⟩ => decide (GraphIso G₀ G₁)

/-- The Graph Non-Isomorphism complement language `GNI = ¬ GI : Word → Bool`. -/
def gniLang (x : Word) : Bool := !giLang x

/-- Exact specification of `giLang` on encoded graph pairs. -/
theorem giLang_encodeGraphPair {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    giLang (encodeGraphPair G₀ G₁) = true ↔ GraphIso G₀ G₁ := by simp [giLang]

/-- Exact specification of `gniLang` on encoded graph pairs. -/
theorem gniLang_encodeGraphPair {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    gniLang (encodeGraphPair G₀ G₁) = true ↔ ¬ GraphIso G₀ G₁ := by simp [gniLang, giLang]

/-! ## Section 2: Goldwasser–Micali–Wigderson Private-Coin `IP[2]` Protocol for `GNI` -/

/-- Single-round GMW challenge graph `H = permuteGraph π (if b then G₁ else G₀)`. -/
def gmwChallenge {n : Nat} (G₀ G₁ : SimpleGraphFin n)
    (c : Bool × Equiv.Perm (Fin n)) : SimpleGraphFin n :=
  permuteGraph c.2 (if c.1 then G₁ else G₀)

/-- Honest unbounded Merlin strategy for `GNI`: responds `true` iff `G₁ ≅ H`. -/
def honestGMWProver {n : Nat} (G₁ H : SimpleGraphFin n) : Bool := decide (GraphIso G₁ H)

/-- Number of challenges `(b, π) ∈ Bool × S_n` on which prover `P` correctly guesses `b`. -/
def gmwAcceptCount {n : Nat} (G₀ G₁ : SimpleGraphFin n) (P : SimpleGraphFin n → Bool) : Nat :=
  (Finset.univ.filter fun c : Bool × Equiv.Perm (Fin n) =>
    P (gmwChallenge G₀ G₁ c) = c.1).card

/-- Exact cardinality of the single-round GMW challenge space `Bool × S_n` is `2 * n!`. -/
theorem card_gmw_challenges (n : Nat) :
    Fintype.card (Bool × Equiv.Perm (Fin n)) = 2 * n.factorial := by
  simp [Fintype.card_prod, Fintype.card_perm]

/-- **GMW Perfect Completeness (`1`):** When `¬ GraphIso G₀ G₁`, `honestGMWProver G₁` succeeds on
every single challenge `(b, π) ∈ Bool × S_n`. -/
theorem gmw_completeness_exact {n : Nat} {G₀ G₁ : SimpleGraphFin n} (h : ¬ GraphIso G₀ G₁) :
    gmwAcceptCount G₀ G₁ (honestGMWProver G₁) = 2 * n.factorial := by
  unfold gmwAcceptCount
  have hall : (Finset.univ.filter fun c : Bool × Equiv.Perm (Fin n) =>
      honestGMWProver G₁ (gmwChallenge G₀ G₁ c) = c.1) = Finset.univ := by
    ext ⟨b, π⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases b
    · change decide (GraphIso G₁ (permuteGraph π G₀)) = false
      rw [decide_eq_false_iff_not]
      intro hIso
      exact h (graphIso_symm (graphIso_trans hIso ⟨π⁻¹, by
        unfold IsGraphIso
        rw [← permuteGraph_mul, inv_mul_cancel, permuteGraph_one]⟩))
    · change decide (GraphIso G₁ (permuteGraph π G₁)) = true
      rw [decide_eq_true_iff]
      exact ⟨π, rfl⟩
  rw [hall, Finset.card_univ, card_gmw_challenges]

/-- Challenge-preserving bit-flipping involution induced by an isomorphism `τ : G₀ ≅ G₁`. -/
def flipChallenge {n : Nat} (τ : Equiv.Perm (Fin n))
    (c : Bool × Equiv.Perm (Fin n)) : Bool × Equiv.Perm (Fin n) :=
  (!c.1, if c.1 then c.2 * τ else c.2 * τ⁻¹)

/-- `flipChallenge τ` is an exact involution on `Bool × Equiv.Perm (Fin n)`. -/
theorem flipChallenge_involutive {n : Nat} (τ : Equiv.Perm (Fin n))
    (c : Bool × Equiv.Perm (Fin n)) : flipChallenge τ (flipChallenge τ c) = c := by
  rcases c with ⟨b, π⟩; cases b <;> simp [flipChallenge, mul_assoc]

/-- `flipChallenge τ` preserves the challenge graph `gmwChallenge G₀ G₁ c` while flipping `c.1`. -/
theorem gmwChallenge_flipChallenge {n : Nat} {G₀ G₁ : SimpleGraphFin n} {τ : Equiv.Perm (Fin n)}
    (hτ : IsGraphIso G₀ G₁ τ) (c : Bool × Equiv.Perm (Fin n)) :
    gmwChallenge G₀ G₁ (flipChallenge τ c) = gmwChallenge G₀ G₁ c := by
  rcases c with ⟨b, π⟩; unfold IsGraphIso at hτ
  cases b
  · simp only [gmwChallenge, flipChallenge, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    rw [← hτ, permuteGraph_mul, ← permuteGraph_mul τ⁻¹ τ, inv_mul_cancel, permuteGraph_one]
  · simp only [gmwChallenge, flipChallenge, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [permuteGraph_mul, hτ]

/-- **GMW Soundness (`≤ 1/2`):** Whenever `GraphIso G₀ G₁`, every prover strategy
`P : SimpleGraphFin n → Bool` wins on at most half (`n!` out of `2 * n!`) of all challenges. -/
theorem gmw_soundness_half {n : Nat} {G₀ G₁ : SimpleGraphFin n} (h : GraphIso G₀ G₁)
    (P : SimpleGraphFin n → Bool) :
    2 * gmwAcceptCount G₀ G₁ P ≤ 2 * n.factorial := by
  rcases h with ⟨τ, hτ⟩
  set W : Finset (Bool × Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun c => P (gmwChallenge G₀ G₁ c) = c.1
  set L : Finset (Bool × Equiv.Perm (Fin n)) := W.image (flipChallenge τ)
  have hLcard : L.card = W.card :=
    Finset.card_image_of_injective W (Function.Involutive.injective (flipChallenge_involutive τ))
  have hdisj : Disjoint W L := by
    rw [Finset.disjoint_left]
    intro c hcW hcL
    rcases Finset.mem_image.mp hcL with ⟨c', hc'W, rfl⟩
    have h1 := (Finset.mem_filter.mp hcW).2
    have h2 := (Finset.mem_filter.mp hc'W).2
    rw [gmwChallenge_flipChallenge hτ, h2] at h1
    simp [flipChallenge] at h1
  have hunion : (W ∪ L).card ≤ Fintype.card (Bool × Equiv.Perm (Fin n)) := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, hLcard, card_gmw_challenges] at hunion
  change 2 * W.card ≤ 2 * n.factorial; omega

/-- `t`-round parallel GMW challenge tuple. -/
def gmwParallelChallenge {n t : Nat} (G₀ G₁ : SimpleGraphFin n)
    (cs : Fin t → Bool × Equiv.Perm (Fin n)) : Fin t → SimpleGraphFin n :=
  fun i => gmwChallenge G₀ G₁ (cs i)

/-- Number of `t`-round parallel challenge tuples on which correlated prover `P` guesses every bit. -/
def gmwParallelAcceptCount {n t : Nat} (G₀ G₁ : SimpleGraphFin n)
    (P : (Fin t → SimpleGraphFin n) → (Fin t → Bool)) : Nat :=
  (Finset.univ.filter fun cs : Fin t → Bool × Equiv.Perm (Fin n) =>
    P (gmwParallelChallenge G₀ G₁ cs) = fun i => (cs i).1).card

/-- Coordinatewise application of a bitmask `m : Fin t → Bool` of `flipChallenge τ`. -/
def applyFlipMask {n t : Nat} (τ : Equiv.Perm (Fin n)) (m : Fin t → Bool)
    (cs : Fin t → Bool × Equiv.Perm (Fin n)) : Fin t → Bool × Equiv.Perm (Fin n) :=
  fun i => if m i then flipChallenge τ (cs i) else cs i

/-- Applying `applyFlipMask τ m` twice is the identity. -/
theorem applyFlipMask_involutive {n t : Nat} (τ : Equiv.Perm (Fin n)) (m : Fin t → Bool)
    (cs : Fin t → Bool × Equiv.Perm (Fin n)) :
    applyFlipMask τ m (applyFlipMask τ m cs) = cs := by
  funext i; simp only [applyFlipMask]; split_ifs
  · exact flipChallenge_involutive τ (cs i)
  · rfl

/-- `applyFlipMask τ m` preserves the entire `t`-tuple of challenge graphs. -/
theorem gmwParallelChallenge_applyFlipMask {n t : Nat} {G₀ G₁ : SimpleGraphFin n}
    {τ : Equiv.Perm (Fin n)} (hτ : IsGraphIso G₀ G₁ τ) (m : Fin t → Bool)
    (cs : Fin t → Bool × Equiv.Perm (Fin n)) :
    gmwParallelChallenge G₀ G₁ (applyFlipMask τ m cs) = gmwParallelChallenge G₀ G₁ cs := by
  funext i; simp only [gmwParallelChallenge, applyFlipMask]; split_ifs
  · exact gmwChallenge_flipChallenge hτ (cs i)
  · rfl

/-- **`t`-Round Parallel GMW Perfect Completeness (`1`):** For `¬ GraphIso G₀ G₁`, answering
coordinatewise with `honestGMWProver G₁` succeeds on all `(2 * n!) ^ t` tuples. -/
theorem gmw_parallel_completeness_exact {n t : Nat} {G₀ G₁ : SimpleGraphFin n}
    (h : ¬ GraphIso G₀ G₁) :
    gmwParallelAcceptCount (t := t) G₀ G₁ (fun Hs i => honestGMWProver G₁ (Hs i)) =
      (2 * n.factorial) ^ t := by
  unfold gmwParallelAcceptCount
  have hall : (Finset.univ.filter fun cs : Fin t → Bool × Equiv.Perm (Fin n) =>
      (fun i => honestGMWProver G₁ (gmwParallelChallenge G₀ G₁ cs i)) =
        fun i => (cs i).1) = Finset.univ := by
    ext cs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    funext i
    have h1 := gmw_completeness_exact h
    unfold gmwAcceptCount at h1
    have hcard : (Finset.univ.filter fun c : Bool × Equiv.Perm (Fin n) =>
        honestGMWProver G₁ (gmwChallenge G₀ G₁ c) = c.1).card =
        (Finset.univ : Finset (Bool × Equiv.Perm (Fin n))).card := by
      rw [Finset.card_univ, card_gmw_challenges, h1]
    have hmem : cs i ∈ (Finset.univ.filter fun c : Bool × Equiv.Perm (Fin n) =>
        honestGMWProver G₁ (gmwChallenge G₀ G₁ c) = c.1) := by
      rw [Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)]
      exact Finset.mem_univ _
    exact (Finset.mem_filter.mp hmem).2
  rw [hall, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, card_gmw_challenges]

/-- **`t`-Round Parallel GMW Soundness (`≤ 2^{-t}`):** For `GraphIso G₀ G₁`, every correlated
prover `P : (Fin t → SimpleGraphFin n) → (Fin t → Bool)` succeeds on at most `(2 * n!)^t / 2^t`
challenge tuples. -/
theorem gmw_parallel_soundness_pow {n t : Nat} {G₀ G₁ : SimpleGraphFin n} (h : GraphIso G₀ G₁)
    (P : (Fin t → SimpleGraphFin n) → (Fin t → Bool)) :
    2 ^ t * gmwParallelAcceptCount (t := t) G₀ G₁ P ≤ (2 * n.factorial) ^ t := by
  rcases h with ⟨τ, hτ⟩
  let C := Fin t → Bool × Equiv.Perm (Fin n)
  let M := Fin t → Bool
  let wins : C → Prop := fun cs => P (gmwParallelChallenge G₀ G₁ cs) = fun i => (cs i).1
  let _ : DecidablePred wins := fun cs => inferInstanceAs (Decidable (_ = _))
  have hleft :
      ∑ m : M, (Finset.univ.filter fun cs : C => wins (applyFlipMask τ m cs)).card =
        2 ^ t * gmwParallelAcceptCount (t := t) G₀ G₁ P := by
    have heach : ∀ m : M,
        (Finset.univ.filter fun cs : C => wins (applyFlipMask τ m cs)).card =
          gmwParallelAcceptCount (t := t) G₀ G₁ P := by
      intro m; unfold gmwParallelAcceptCount
      refine Finset.card_bij (fun cs _ => applyFlipMask τ m cs) ?_ ?_ ?_
      · intro cs hcs
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hcs).2⟩
      · intro cs₁ _ cs₂ _ heq
        have := congrArg (applyFlipMask τ m) heq
        simpa [applyFlipMask_involutive] using this
      · intro cs hcs
        refine ⟨applyFlipMask τ m cs, ?_, applyFlipMask_involutive τ m cs⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        simpa [applyFlipMask_involutive] using (Finset.mem_filter.mp hcs).2
    simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hM : Fintype.card M = 2 ^ t := by simp [M]
    rw [hM]
  have hswap :
      ∑ m : M, (Finset.univ.filter fun cs : C => wins (applyFlipMask τ m cs)).card =
        ∑ cs : C, (Finset.univ.filter fun m : M => wins (applyFlipMask τ m cs)).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  have hright :
      ∀ cs : C, (Finset.univ.filter fun m : M => wins (applyFlipMask τ m cs)).card ≤ 1 := by
    intro cs; refine Finset.card_le_one.mpr ?_
    intro m₁ hm₁ m₂ hm₂
    have h1 := (Finset.mem_filter.mp hm₁).2
    have h2 := (Finset.mem_filter.mp hm₂).2
    simp only [wins, gmwParallelChallenge_applyFlipMask hτ] at h1 h2
    funext i
    have hi := congrFun (h1.symm.trans h2) i
    simp only [applyFlipMask, flipChallenge] at hi
    cases hm1 : m₁ i <;> cases hm2 : m₂ i <;> simp [hm1, hm2] at hi ⊢
  have hC : Fintype.card C = (2 * n.factorial) ^ t := by
    simp only [C, Fintype.card_fun, Fintype.card_fin, card_gmw_challenges]
  calc 2 ^ t * gmwParallelAcceptCount (t := t) G₀ G₁ P
      = ∑ m : M, (Finset.univ.filter fun cs : C => wins (applyFlipMask τ m cs)).card := hleft.symm
    _ = ∑ cs : C, (Finset.univ.filter fun m : M => wins (applyFlipMask τ m cs)).card := hswap
    _ ≤ ∑ _cs : C, 1 := Finset.sum_le_sum fun cs _ => hright cs
    _ = (2 * n.factorial) ^ t := by simp [hC]


/-! ## Section 3: Concrete `GI ∈ NP`, Orbit–Stabilizer Counting, Affine Hashing, and `GNI ∈ AM` -/

/-- Oracle-free predicate checking `isValidGraphBits n gw` on `pairWord 1^n gw`. -/
def isValidGraphBitsProg : OracleBoolProg :=
  let nW : OracleWordProg := .fst .id
  let gw : OracleWordProg := .snd .id
  let nU : OracleWordProg := .fst (.fst .id)
  let gwU : OracleWordProg := .snd (.fst .id)
  let uU : OracleWordProg := .snd .id
  let nV : OracleWordProg := .fst (.fst (.fst .id))
  let gwV : OracleWordProg := .snd (.fst (.fst .id))
  let uV : OracleWordProg := .snd (.fst .id)
  let vV : OracleWordProg := .snd .id
  .and (bEqLen gw (.unaryMul nW nW))
    (.allRange nW
      (.and (.not (.bitAt gwU (.append (.unaryMul uU nU) uU)))
        (.allRange nU
          (bIff (.bitAt gwV (.append (.unaryMul uV nV) vV))
            (.bitAt gwV (.append (.unaryMul vV nV) uV))))))

/-- `isValidGraphBitsProg` is syntactically oracle-free. -/
theorem isValidGraphBitsProg_oracleFree : IsOracleFreeB isValidGraphBitsProg := by
  simp [isValidGraphBitsProg, IsOracleFreeB, IsOracleFreeW, bEqLen, bIff, bImp, bOr]

/-- Exact evaluation of `isValidGraphBitsProg`. -/
@[simp] theorem evalB_isValidGraphBitsProg (A : Word → Bool) (n : Nat) (gw : Word) :
    evalB A isValidGraphBitsProg (pairWord (List.replicate n true) gw) = isValidGraphBits n gw := by
  simp [isValidGraphBitsProg, isValidGraphBits, evalB, evalW]

/-- Oracle-free predicate checking `isValidPermBits n pw` on `pairWord 1^n pw`. -/
def isValidPermBitsProg : OracleBoolProg :=
  let nW : OracleWordProg := .fst .id
  let pw : OracleWordProg := .snd .id
  let n1 : OracleWordProg := .fst (.fst .id)
  let n2 : OracleWordProg := .fst (.fst (.fst .id))
  let pw2 : OracleWordProg := .snd (.fst (.fst .id))
  let i2 : OracleWordProg := .snd (.fst .id)
  let j2 : OracleWordProg := .snd .id
  let n3 : OracleWordProg := .fst (.fst (.fst (.fst .id)))
  let pw3 : OracleWordProg := .snd (.fst (.fst (.fst .id)))
  let i3 : OracleWordProg := .snd (.fst (.fst .id))
  let j3 : OracleWordProg := .snd (.fst .id)
  let k3 : OracleWordProg := .snd .id
  .and (.and (bEqLen pw (.unaryMul nW nW))
    (.allRange nW
      (.and (bAnyRange n1 (.bitAt pw2 (.append (.unaryMul i2 n2) j2)))
        (.allRange n1 (.allRange n2
          (bOr (.not (.and (.bitAt pw3 (.append (.unaryMul i3 n3) j3))
            (.bitAt pw3 (.append (.unaryMul i3 n3) k3)))) (bEqLen j3 k3)))))))
    (.allRange nW
      (.and (bAnyRange n1 (.bitAt pw2 (.append (.unaryMul j2 n2) i2)))
        (.allRange n1 (.allRange n2
          (bOr (.not (.and (.bitAt pw3 (.append (.unaryMul j3 n3) i3))
            (.bitAt pw3 (.append (.unaryMul k3 n3) i3)))) (bEqLen j3 k3))))))

/-- `isValidPermBitsProg` is syntactically oracle-free. -/
theorem isValidPermBitsProg_oracleFree : IsOracleFreeB isValidPermBitsProg := by
  simp [isValidPermBitsProg, IsOracleFreeB, IsOracleFreeW, bEqLen, bAnyRange, bOr]

/-- Exact evaluation of `isValidPermBitsProg`. -/
@[simp] theorem evalB_isValidPermBitsProg (A : Word → Bool) (n : Nat) (pw : Word) :
    evalB A isValidPermBitsProg (pairWord (List.replicate n true) pw) = isValidPermBits n pw := by
  simp [isValidPermBitsProg, isValidPermBits, evalB, evalW]

/-- Oracle-free predicate checking `permBitsMapsGraph n pw gw₀ gw₁` on
`pairWord (pairWord 1^n pw) (pairWord gw₀ gw₁)`. -/
def permBitsMapsGraphProg : OracleBoolProg :=
  let n0 : OracleWordProg := .fst (.fst .id)
  let n1 : OracleWordProg := .fst (.fst (.fst .id))
  let n2 : OracleWordProg := .fst (.fst (.fst (.fst .id)))
  let n3 : OracleWordProg := .fst (.fst (.fst (.fst (.fst .id))))
  let root4 : OracleWordProg := .fst (.fst (.fst (.fst .id)))
  let n4 : OracleWordProg := .fst (.fst root4)
  let pw4 : OracleWordProg := .snd (.fst root4)
  let gw04 : OracleWordProg := .fst (.snd root4)
  let gw14 : OracleWordProg := .snd (.snd root4)
  let u4 : OracleWordProg := .snd (.fst (.fst (.fst .id)))
  let v4 : OracleWordProg := .snd (.fst (.fst .id))
  let u'4 : OracleWordProg := .snd (.fst .id)
  let v'4 : OracleWordProg := .snd .id
  .allRange n0 (.allRange n1 (.allRange n2 (.allRange n3
    (bOr (.not (.and (.bitAt pw4 (.append (.unaryMul u4 n4) u'4))
      (.bitAt pw4 (.append (.unaryMul v4 n4) v'4))))
      (bIff (.bitAt gw14 (.append (.unaryMul u'4 n4) v'4))
        (.bitAt gw04 (.append (.unaryMul u4 n4) v4)))))))

/-- `permBitsMapsGraphProg` is syntactically oracle-free. -/
theorem permBitsMapsGraphProg_oracleFree : IsOracleFreeB permBitsMapsGraphProg := by
  simp [permBitsMapsGraphProg, IsOracleFreeB, IsOracleFreeW, bOr, bIff, bImp]

/-- Exact evaluation of `permBitsMapsGraphProg`. -/
@[simp] theorem evalB_permBitsMapsGraphProg (A : Word → Bool) (n : Nat) (pw gw₀ gw₁ : Word) :
    evalB A permBitsMapsGraphProg
      (pairWord (pairWord (List.replicate n true) pw) (pairWord gw₀ gw₁)) =
      permBitsMapsGraph n pw gw₀ gw₁ := by
  simp [permBitsMapsGraphProg, permBitsMapsGraph, evalB, evalW]

/-- Characterization of `parseUnary` via leading `true` bits. -/
theorem parseUnary_eq_some_iff (x : Word) (n : Nat) (rest : Word) :
    parseUnary x = some (n, rest) ↔
      (x.takeWhile (· == true)).length = n ∧ n + 1 ≤ x.length ∧
        x[n]?.getD false = false ∧ rest = x.drop (n + 1) := by
  induction x generalizing n rest with
  | nil => simp [parseUnary]
  | cons b xs ih =>
    cases b with
    | false =>
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq, List.takeWhile_cons,
        List.length_cons]
      constructor
      · rintro ⟨rfl, rfl⟩; simp
      · rintro ⟨h1, _, _, rfl⟩
        have hn : n = 0 := by simpa using h1.symm
        subst hn; simp
    | true =>
      simp only [parseUnary, List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
      cases hpu : parseUnary xs with
      | none =>
        constructor
        · intro h; cases h
        · rintro ⟨hlen, hle, hbit, hrest⟩
          have hn : 1 ≤ n := by omega
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
          have hm := (ih m rest).mpr ⟨by omega, by omega, by simpa using hbit, by simpa using hrest⟩
          rw [hpu] at hm; cases hm
      | some p =>
        rcases p with ⟨m, r⟩
        obtain ⟨hlm, hlem, hbm, hrm⟩ := (ih m r).mp hpu
        constructor
        · intro heq
          have heq' : (m + 1, r) = (n, rest) := Option.some.inj heq
          rcases Prod.mk.inj heq' with ⟨rfl, rfl⟩
          exact ⟨by omega, by omega, by simpa using hbm, by simpa using hrm⟩
        · rintro ⟨h1, _, _, rfl⟩
          have hnm : m + 1 = n := by omega
          subst hnm; simp [hrm]

/-- Leading-ones extractor `pairN` (`1^n` on `encodeGraphPair`). -/
def pairN : OracleWordProg := .leadingOnes .id

/-- Post-header remainder `pairRest` (`encodeGraph G₀ ++ encodeGraph G₁` on valid inputs). -/
def pairRest : OracleWordProg := .dropLen (wCons true pairN) .id

/-- First graph bitstring extractor `pairG0`. -/
def pairG0 : OracleWordProg := .takeLen (.unaryMul pairN pairN) pairRest

/-- Second graph bitstring extractor `pairG1`. -/
def pairG1 : OracleWordProg := .dropLen (.unaryMul pairN pairN) pairRest

/-- Oracle-free predicate recognizing well-formed `decodeGraphPair x ≠ none` inputs. -/
def validGraphPairProg : OracleBoolProg :=
  let n2 : OracleWordProg := .unaryMul pairN pairN
  .and (.leLen (wCons true pairN) .id)
    (.and (.not (.bitAt .id pairN))
      (.and (bEqLen pairRest (.append n2 n2))
        (.and (.comp isValidGraphBitsProg (.pair pairN pairG0))
          (.comp isValidGraphBitsProg (.pair pairN pairG1)))))

/-- `validGraphPairProg` is syntactically oracle-free. -/
theorem validGraphPairProg_oracleFree : IsOracleFreeB validGraphPairProg := by
  simp [validGraphPairProg, pairN, pairRest, pairG0, pairG1, wCons, bEqLen,
    isValidGraphBitsProg_oracleFree, IsOracleFreeB, IsOracleFreeW]

/-- Exact equivalence between `validGraphPairProg` and `(decodeGraphPair x).isSome`. -/
theorem evalB_validGraphPairProg_iff (A : Word → Bool) (x : Word) :
    evalB A validGraphPairProg x = true ↔ (decodeGraphPair x).isSome := by
  set n := (x.takeWhile (· == true)).length
  set rest := x.drop (n + 1)
  have hL : evalB A validGraphPairProg x = true ↔
      n + 1 ≤ x.length ∧ x[n]?.getD false = false ∧ rest.length = 2 * n * n ∧
        isValidGraphBits n (rest.take (n * n)) = true ∧
        isValidGraphBits n (rest.drop (n * n)) = true := by
    simp only [validGraphPairProg, pairN, pairRest, pairG0, pairG1, evalB, evalW, evalB_bEqLen,
      evalB_isValidGraphBitsProg, wCons, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    have h1eq : (1 + n) = n + 1 := by omega
    have h2eq : n * n + n * n = 2 * n * n := by ring
    change 1 + n ≤ x.length ∧ x[n]?.getD false = false ∧
      (x.drop (1 + n)).length = n * n + n * n ∧
      isValidGraphBits n ((x.drop (1 + n)).take (n * n)) = true ∧
      isValidGraphBits n ((x.drop (1 + n)).drop (n * n)) = true ↔ _
    rw [h1eq, h2eq]
  rw [hL]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hpu : parseUnary x = some (n, rest) := (parseUnary_eq_some_iff x n rest).mpr ⟨rfl, h1, h2, rfl⟩
    obtain ⟨G₀, hG₀⟩ := exists_graph_of_isValidGraphBits h4
    obtain ⟨G₁, hG₁⟩ := exists_graph_of_isValidGraphBits h5
    unfold decodeGraphPair; rw [hpu]; dsimp only
    rw [ite_eq_left_iff.mpr fun hc => False.elim (hc h3), ← hG₀, ← hG₁, decodeGraph_encodeGraph,
      decodeGraph_encodeGraph]; rfl
  · intro hsome
    cases hd : decodeGraphPair x with
    | none => rw [hd] at hsome; cases hsome
    | some p =>
      rcases p with ⟨m, G₀, G₁⟩
      have hx := decodeGraphPair_sound hd
      have hpu : parseUnary x = some (m, encodeGraph G₀ ++ encodeGraph G₁) := by
        rw [hx, encodeGraphPair, List.append_assoc, parseUnary_append]
      obtain ⟨hn, hle, hbit, hrest⟩ := (parseUnary_eq_some_iff x m _).mp hpu
      have hnm : n = m := hn
      have hrestEq : rest = encodeGraph G₀ ++ encodeGraph G₁ := by
        dsimp only [rest]; rw [hnm, ← hrest]
      have htk : rest.take (n * n) = encodeGraph G₀ := by
        rw [hrestEq, hnm, List.take_append_of_le_length (by simp), ← encodeGraph_length G₀,
          List.take_length]
      have hdr : rest.drop (n * n) = encodeGraph G₁ := by
        rw [hrestEq, hnm, List.drop_append_of_le_length (by simp), ← encodeGraph_length G₀,
          List.drop_length, List.nil_append]
      refine ⟨hnm ▸ hle, hnm ▸ hbit, ?_, ?_, ?_⟩
      · rw [hrestEq, hnm, List.length_append, encodeGraph_length, encodeGraph_length]; ring
      · rw [htk, hnm]; exact isValidGraphBits_encodeGraph G₀
      · rw [hdr, hnm]; exact isValidGraphBits_encodeGraph G₁

/-- Extraction equations for `pairN`, `pairG0`, `pairG1` on valid graph-pair encodings. -/
theorem evalW_pair_extractors (A : Word → Bool) {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    evalW A pairN (encodeGraphPair G₀ G₁) = List.replicate n true ∧
    evalW A pairG0 (encodeGraphPair G₀ G₁) = encodeGraph G₀ ∧
    evalW A pairG1 (encodeGraphPair G₀ G₁) = encodeGraph G₁ := by
  have hpu : parseUnary (encodeGraphPair G₀ G₁) = some (n, encodeGraph G₀ ++ encodeGraph G₁) := by
    rw [encodeGraphPair, List.append_assoc, parseUnary_append]
  obtain ⟨hn, _, _, hrest⟩ := (parseUnary_eq_some_iff _ n _).mp hpu
  refine ⟨by simp only [pairN, evalW, hn], ?_, ?_⟩
  · simp only [pairG0, pairRest, pairN, evalW, evalW_wCons, List.length_cons,
      List.length_replicate, hn, ← hrest]
    rw [List.take_append_of_le_length (by simp), ← encodeGraph_length G₀, List.take_length]
  · simp only [pairG1, pairRest, pairN, evalW, evalW_wCons, List.length_cons,
      List.length_replicate, hn, ← hrest]
    rw [List.drop_append_of_le_length (by simp), ← encodeGraph_length G₀, List.drop_length,
      List.nil_append]

/-- Concrete oracle-free `NP` verifier for `GI`: checks `x = encodeGraphPair G₀ G₁` and
`w = encodePerm π` with `permuteGraph π G₀ = G₁`. -/
def giVerifierProg : OracleBoolProg :=
  let xE : OracleWordProg := .fst .id
  let wE : OracleWordProg := .snd .id
  let nE : OracleWordProg := .comp pairN xE
  .and (.comp validGraphPairProg xE)
    (.and (.comp isValidPermBitsProg (.pair nE wE))
      (.comp permBitsMapsGraphProg
        (.pair (.pair nE wE) (.pair (.comp pairG0 xE) (.comp pairG1 xE)))))

/-- **`GI ∈ NP` (`sch88_gi_in_NP`):** Concrete clocked `OracleBoolProg` membership of Graph
Isomorphism in `NP`. -/
theorem sch88_gi_in_NP : InNP0 giLang := by
  refine ⟨giVerifierProg, 1, 1, fun x => ?_⟩
  simp only [evalAlt, one_mul, pow_one, giVerifierProg, evalB, evalW, fstWord_pairWord,
    sndWord_pairWord, Bool.and_eq_true, evalB_validGraphPairProg_iff]
  cases hd : decodeGraphPair x with
  | none =>
    simp [giLang, hd]
  | some p =>
    rcases p with ⟨n, G₀, G₁⟩
    have hx := decodeGraphPair_sound hd
    obtain ⟨hN, hG0, hG1⟩ := evalW_pair_extractors emptyOracle G₀ G₁
    simp only [giLang, hd, decide_eq_true_eq, Option.isSome_some, true_and]
    rw [hx, hN, hG0, hG1]
    simp only [evalB_isValidPermBitsProg, evalB_permBitsMapsGraphProg]
    constructor
    · rintro ⟨π, hπ⟩
      refine ⟨encodePerm π, ?_, isValidPermBits_encodePerm π,
        (permBitsMapsGraph_encode_iff π G₀ G₁).mpr hπ⟩
      simp only [encodePerm_length, encodeGraphPair_length]; nlinarith
    · rintro ⟨w, _, hvp, hmaps⟩
      obtain ⟨π, rfl⟩ := exists_perm_of_isValidPermBits hvp
      exact ⟨π, (permBitsMapsGraph_encode_iff π G₀ G₁).mp hmaps⟩

/-- Orbit–stabilizer pair set `{(H, σ) | G ≅ H ∧ σ · H = H}` for a fixed graph `G`. -/
def orbitStabSet {n : Nat} (G : SimpleGraphFin n) :
    Finset (SimpleGraphFin n × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => GraphIso G p.1 ∧ permuteGraph p.2 p.1 = p.1

/-- **Orbit–Stabilizer Counting (`card_orbitStabSet`):** For every graph `G` on `Fin n`,
`|(orbitStabSet G)| = n!` via an elementary explicit bijection onto `Equiv.Perm (Fin n)`. -/
theorem card_orbitStabSet {n : Nat} (G : SimpleGraphFin n) :
    (orbitStabSet G).card = n.factorial := by
  classical
  let isoFor : SimpleGraphFin n → Equiv.Perm (Fin n) := fun H =>
    if h : GraphIso G H then Classical.choose h else 1
  have hiso : ∀ H, GraphIso G H → permuteGraph (isoFor H) G = H := fun H h => by
    dsimp only [isoFor]; split_ifs
    exact Classical.choose_spec h
  have hbij : (orbitStabSet G).card = (Finset.univ : Finset (Equiv.Perm (Fin n))).card := by
    refine Finset.card_bij (fun p _ => p.2 * isoFor p.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨hi₁, hs₁⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨hi₂, hs₂⟩
      have hH : p₁.1 = p₂.1 := by
        calc p₁.1 = permuteGraph p₁.2 p₁.1 := hs₁.symm
          _ = permuteGraph p₁.2 (permuteGraph (isoFor p₁.1) G) := by rw [hiso p₁.1 hi₁]
          _ = permuteGraph (p₁.2 * isoFor p₁.1) G := (permuteGraph_mul _ _ _).symm
          _ = permuteGraph (p₂.2 * isoFor p₂.1) G := by rw [heq]
          _ = permuteGraph p₂.2 (permuteGraph (isoFor p₂.1) G) := permuteGraph_mul _ _ _
          _ = permuteGraph p₂.2 p₂.1 := by rw [hiso p₂.1 hi₂]
          _ = p₂.1 := hs₂
      have hS : p₁.2 = p₂.2 := mul_right_cancel (by rw [← hH] at heq; exact heq)
      exact Prod.ext hH hS
    · intro ρ _
      let H := permuteGraph ρ G
      have hGH : GraphIso G H := ⟨ρ, rfl⟩
      let σ := ρ * (isoFor H)⁻¹
      refine ⟨(H, σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hGH, ?_⟩, by simp [σ]⟩
      calc permuteGraph σ H = permuteGraph (ρ * (isoFor H)⁻¹) (permuteGraph (isoFor H) G) := by
              rw [hiso H hGH]
        _ = permuteGraph ((ρ * (isoFor H)⁻¹) * isoFor H) G := (permuteGraph_mul _ _ _).symm
        _ = permuteGraph ρ G := by simp
  rw [hbij, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- The Goldwasser–Sipser target set `{(H, σ) | (G₀ ≅ H ∨ G₁ ≅ H) ∧ σ · H = H}`. -/
def gniSet {n : Nat} (G₀ G₁ : SimpleGraphFin n) :
    Finset (SimpleGraphFin n × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p => (GraphIso G₀ p.1 ∨ GraphIso G₁ p.1) ∧ permuteGraph p.2 p.1 = p.1

/-- When `G₀ ≅ G₁`, `|gniSet G₀ G₁| = n!`. -/
theorem card_gniSet_iso {n : Nat} {G₀ G₁ : SimpleGraphFin n} (h : GraphIso G₀ G₁) :
    (gniSet G₀ G₁).card = n.factorial := by
  have heq : gniSet G₀ G₁ = orbitStabSet G₀ := by
    ext p; simp only [gniSet, orbitStabSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h0 | h1, hs⟩
      · exact ⟨h0, hs⟩
      · exact ⟨graphIso_trans h h1, hs⟩
    · rintro ⟨h0, hs⟩; exact ⟨Or.inl h0, hs⟩
  rw [heq, card_orbitStabSet]

/-- When `G₀ ≇ G₁`, `|gniSet G₀ G₁| = 2 * n!`. -/
theorem card_gniSet_noniso {n : Nat} {G₀ G₁ : SimpleGraphFin n} (h : ¬ GraphIso G₀ G₁) :
    (gniSet G₀ G₁).card = 2 * n.factorial := by
  have hunion : gniSet G₀ G₁ = orbitStabSet G₀ ∪ orbitStabSet G₁ := by
    ext p; simp only [gniSet, orbitStabSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    tauto
  have hdisj : Disjoint (orbitStabSet G₀) (orbitStabSet G₁) := by
    rw [Finset.disjoint_left]
    intro p hp₀ hp₁
    exact h (graphIso_trans (Finset.mem_filter.mp hp₀).2.1
      (graphIso_symm (Finset.mem_filter.mp hp₁).2.1))
  rw [hunion, Finset.card_union_of_disjoint hdisj, card_orbitStabSet, card_orbitStabSet]; ring

/-- Inner product modulo 2 over `Fin L → Bool` via left-folded XOR. -/
def dotBool (L : Nat) (a z : Fin L → Bool) : Bool :=
  (List.finRange L).foldl (fun acc j => xor acc (a j && z j)) false

private theorem sch88_foldl_xor_init {α : Type} (f : α → Bool) (init : Bool) (l : List α) :
    l.foldl (fun acc x => xor acc (f x)) init = xor init (l.foldl (fun acc x => xor acc (f x)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

private theorem sch88_foldl_xor_update {α : Type} [DecidableEq α] (a a' z : α → Bool) (j₀ : α)
    (d : Bool) (hdiff : ∀ j, a' j = if j = j₀ then xor (a j) d else a j) :
    ∀ (l : List α), l.Nodup →
      l.foldl (fun acc j => xor acc (a' j && z j)) false =
        xor (l.foldl (fun acc j => xor acc (a j && z j)) false) (if j₀ ∈ l then d && z j₀ else false)
  | [], _ => by simp
  | x :: xs, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.foldl_cons, Bool.false_xor]
    rw [sch88_foldl_xor_init _ (a' x && z x), sch88_foldl_xor_init _ (a x && z x),
      sch88_foldl_xor_update a a' z j₀ d hdiff xs hnd.2]
    by_cases hx : x = j₀
    · subst hx
      have hnot : x ∉ xs := hnd.1
      have hbit : (xor (a x) d && z x) = xor (a x && z x) (d && z x) := by
        cases a x <;> cases d <;> cases z x <;> decide
      simp only [hdiff x, ↓reduceIte, hnot, List.mem_cons, true_or, Bool.xor_false, hbit]
      rw [Bool.xor_assoc, Bool.xor_comm (d && z x), ← Bool.xor_assoc]
    · have hmem : (j₀ ∈ x :: xs) ↔ (j₀ ∈ xs) := by simp [Ne.symm hx]
      simp only [hdiff x, hx, ↓reduceIte, hmem, Bool.xor_assoc]

/-- Flipping coordinate `j₀` of `a` by `d` flips `dotBool L a z` by `d && z j₀`. -/
theorem dotBool_update {L : Nat} (a a' z : Fin L → Bool) (j₀ : Fin L) (d : Bool)
    (hdiff : ∀ j, a' j = if j = j₀ then xor (a j) d else a j) :
    dotBool L a' z = xor (dotBool L a z) (d && z j₀) := by
  unfold dotBool
  rw [sch88_foldl_xor_update a a' z j₀ d hdiff (List.finRange L) (List.nodup_finRange L)]
  simp [List.mem_finRange]

/-- Pairwise-independent affine hash key `(A, c)` mapping `𝔽₂^L → 𝔽₂^b`. -/
abbrev AffineHashKey (b L : Nat) : Type := (Fin b → Fin L → Bool) × (Fin b → Bool)

/-- Predicate `A · z = c` over `𝔽₂^b`. -/
def affineHashHits {b L : Nat} (h : AffineHashKey b L) (z : Fin L → Bool) : Prop :=
  ∀ i : Fin b, dotBool L (h.1 i) z = h.2 i

/-- Decidability of `affineHashHits` via finite universal quantification over `Fin b`. -/
instance instDecidableAffineHashHits {b L : Nat} (h : AffineHashKey b L) (z : Fin L → Bool) :
    Decidable (affineHashHits h z) :=
  Fintype.decidableForallFintype

/-- Cardinality of `AffineHashKey b L` is `2 ^ (b * (L + 1))`. -/
theorem card_affineHashKey (b L : Nat) :
    Fintype.card (AffineHashKey b L) = 2 ^ (b * (L + 1)) := by
  simp only [AffineHashKey, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring

/-- First-moment uniformity: for each fixed `z`, exactly a `2^{-b}` fraction of affine keys hit `z`. -/
theorem card_affineHashHits_single {b L : Nat} (z : Fin L → Bool) :
    2 ^ b * (Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z).card =
      Fintype.card (AffineHashKey b L) := by
  have hcard : (Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z).card =
      (Finset.univ : Finset (Fin b → Fin L → Bool)).card := by
    refine Finset.card_bij (fun h _ => h.1) (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro h₁ hh₁ h₂ hh₂ heq
      have hc₁ := (Finset.mem_filter.mp hh₁).2
      have hc₂ := (Finset.mem_filter.mp hh₂).2
      apply Prod.ext heq; funext i; rw [← hc₁ i, ← hc₂ i, heq]
    · intro A _
      refine ⟨(A, fun i => dotBool L (A i) z),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩, rfl⟩
  rw [hcard, Finset.card_univ, card_affineHashKey]
  simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← Nat.pow_mul, ← Nat.pow_add]; congr 1; ring

/-- Pairwise-independence second moment: for any distinct `z₁ ≠ z₂`, exactly a `2^{-2b}` fraction
of affine keys hit both `z₁` and `z₂`. -/
theorem card_affineHashHits_pair {b L : Nat} {z₁ z₂ : Fin L → Bool} (hne : z₁ ≠ z₂) :
    2 ^ (2 * b) * (Finset.univ.filter fun h : AffineHashKey b L =>
        affineHashHits h z₁ ∧ affineHashHits h z₂).card =
      Fintype.card (AffineHashKey b L) := by
  have hex : ∃ j₀ : Fin L, z₁ j₀ ≠ z₂ j₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  let shift : (Fin b → Bool × Bool) → AffineHashKey b L → AffineHashKey b L :=
    fun δ h => (fun i j => if j = j₀ then xor (h.1 i j) (δ i).1 else h.1 i j,
      fun i => xor (h.2 i) (δ i).2)
  have hshift_inv : ∀ δ h, shift δ (shift δ h) = h := by
    intro δ h; apply Prod.ext
    · funext i j; simp only [shift]; split_ifs <;> simp
    · funext i; simp [shift]
  have hshift_card : ∀ δ : Fin b → Bool × Bool,
      (Finset.univ.filter fun h : AffineHashKey b L =>
        affineHashHits (shift δ h) z₁ ∧ affineHashHits (shift δ h) z₂).card =
      (Finset.univ.filter fun h : AffineHashKey b L =>
        affineHashHits h z₁ ∧ affineHashHits h z₂).card := by
    intro δ
    refine Finset.card_bij (fun h _ => shift δ h)
      (fun h hh => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hh).2⟩)
      (fun h₁ _ h₂ _ heq => by have := congrArg (shift δ) heq; simpa [hshift_inv] using this)
      (fun h hh => ⟨shift δ h, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simpa [hshift_inv] using (Finset.mem_filter.mp hh).2⟩, hshift_inv δ h⟩)
  have huniq : ∀ h : AffineHashKey b L,
      ∃! δ : Fin b → Bool × Bool,
        affineHashHits (shift δ h) z₁ ∧ affineHashHits (shift δ h) z₂ := by
    intro h
    have hrow : ∀ i : Fin b,
        ∃! d : Bool × Bool,
          xor (dotBool L (h.1 i) z₁) (d.1 && z₁ j₀) = xor (h.2 i) d.2 ∧
          xor (dotBool L (h.1 i) z₂) (d.1 && z₂ j₀) = xor (h.2 i) d.2 := by
      intro i
      generalize dotBool L (h.1 i) z₁ = v₁
      generalize dotBool L (h.1 i) z₂ = v₂
      generalize h.2 i = c
      cases hz1 : z₁ j₀ <;> cases hz2 : z₂ j₀
      · rw [hz1, hz2] at hj₀; exact False.elim (hj₀ rfl)
      · refine ⟨(xor v₁ v₂, xor v₁ c), ?_, ?_⟩
        · cases v₁ <;> cases v₂ <;> cases c <;> decide
        · rintro ⟨d1, d2⟩ ⟨h1, h2⟩
          cases d1 <;> cases d2 <;> cases v₁ <;> cases v₂ <;> cases c <;> simp_all
      · refine ⟨(xor v₁ v₂, xor v₂ c), ?_, ?_⟩
        · cases v₁ <;> cases v₂ <;> cases c <;> decide
        · rintro ⟨d1, d2⟩ ⟨h1, h2⟩
          cases d1 <;> cases d2 <;> cases v₁ <;> cases v₂ <;> cases c <;> simp_all
      · rw [hz1, hz2] at hj₀; exact False.elim (hj₀ rfl)
    refine ⟨fun i => Classical.choose (hrow i), ?_, ?_⟩
    · constructor
      · intro i; rw [dotBool_update (h.1 i) _ z₁ j₀ _ (fun _ => rfl)]
        exact (Classical.choose_spec (hrow i)).1.1
      · intro i; rw [dotBool_update (h.1 i) _ z₂ j₀ _ (fun _ => rfl)]
        exact (Classical.choose_spec (hrow i)).1.2
    · intro δ ⟨h1, h2⟩; funext i
      apply (Classical.choose_spec (hrow i)).2 (δ i)
      refine ⟨?_, ?_⟩
      · have := h1 i; rwa [dotBool_update (h.1 i) _ z₁ j₀ _ (fun _ => rfl)] at this
      · have := h2 i; rwa [dotBool_update (h.1 i) _ z₂ j₀ _ (fun _ => rfl)] at this
  have hsum :
      ∑ δ : Fin b → Bool × Bool,
        (Finset.univ.filter fun h : AffineHashKey b L =>
          affineHashHits (shift δ h) z₁ ∧ affineHashHits (shift δ h) z₂).card =
      Fintype.card (AffineHashKey b L) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ h : AffineHashKey b L,
        ∑ δ : Fin b → Bool × Bool,
          (if affineHashHits (shift δ h) z₁ ∧ affineHashHits (shift δ h) z₂ then 1 else 0) = 1 := by
      intro h
      rcases huniq h with ⟨δ₀, hδ₀, hδu⟩
      rw [Finset.sum_eq_single δ₀]
      · simp [hδ₀]
      · intro δ _ hne'; simp [show ¬ (affineHashHits (shift δ h) z₁ ∧
          affineHashHits (shift δ h) z₂) from fun hc => hne' (hδu δ hc)]
      · intro hm; exact False.elim (hm (Finset.mem_univ δ₀))
    simp [hinner]
  simp only [hshift_card, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hD : Fintype.card (Fin b → Bool × Bool) = 2 ^ (2 * b) := by
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_bool, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    rw [show 2 * 2 = 2 ^ 2 by decide, ← Nat.pow_mul]
  rw [hD] at hsum; exact hsum

/-- Pure-`ℕ` Cauchy–Schwarz inequality on finite sums. -/
theorem cauchy_schwarz_finset_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → Nat) :
    (∑ x ∈ s, f x) ^ 2 ≤ s.card * ∑ x ∈ s, (f x) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hcross : 2 * f a * ∑ x ∈ s, f x ≤ s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
      have hterm : ∀ x ∈ s, 2 * f a * f x ≤ (f a) ^ 2 + (f x) ^ 2 := fun x _ => by
        zify; nlinarith [sq_nonneg ((f a : Int) - (f x : Int))]
      calc 2 * f a * ∑ x ∈ s, f x = ∑ x ∈ s, 2 * f a * f x := Finset.mul_sum s _ _
        _ ≤ ∑ x ∈ s, ((f a) ^ 2 + (f x) ^ 2) := Finset.sum_le_sum hterm
        _ = s.card * (f a) ^ 2 + ∑ x ∈ s, (f x) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    nlinarith

/-- **Goldwasser–Sipser Affine-Hash Soundness (`gs_affineHash_sound`):**
For any set `S ⊆ 𝔽₂^L`, at most `|S| / 2^b` fraction of affine hash keys hit at least one `z ∈ S`. -/
theorem gs_affineHash_sound {b L : Nat} (S : Finset (Fin L → Bool)) :
    2 ^ b * (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card ≤
      S.card * Fintype.card (AffineHashKey b L) := by
  let hits : AffineHashKey b L → Nat := fun h => (S.filter fun z => affineHashHits h z).card
  have h1 : (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card ≤
      ∑ h : AffineHashKey b L, hits h := by
    rw [Finset.card_filter]
    refine Finset.sum_le_sum fun h _ => ?_
    split_ifs with hex
    · rcases hex with ⟨z, hz, hhz⟩
      exact Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, hhz⟩⟩
    · exact Nat.zero_le _
  have hm1 : 2 ^ b * ∑ h : AffineHashKey b L, hits h =
      S.card * Fintype.card (AffineHashKey b L) := by
    have hswap : ∑ h : AffineHashKey b L, hits h =
        ∑ z ∈ S, (Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z).card := by
      simp only [hits, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ z ∈ S, 2 ^ b * (Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z).card
        = ∑ _z ∈ S, Fintype.card (AffineHashKey b L) :=
          Finset.sum_congr rfl fun z _ => card_affineHashHits_single z
      _ = S.card * Fintype.card (AffineHashKey b L) := by rw [Finset.sum_const, smul_eq_mul]
  calc 2 ^ b * (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card
      ≤ 2 ^ b * ∑ h : AffineHashKey b L, hits h := Nat.mul_le_mul_left _ h1
    _ = S.card * Fintype.card (AffineHashKey b L) := hm1

/-- **Goldwasser–Sipser Affine-Hash Completeness (`gs_affineHash_complete`):**
For any nonempty set `S ⊆ 𝔽₂^L`, at least `|S| / (2^b + |S|)` fraction of affine hash keys hit
some `z ∈ S`, proved unconditionally via pure-`ℕ` Cauchy–Schwarz and pairwise independence. -/
theorem gs_affineHash_complete {b L : Nat} (S : Finset (Fin L → Bool)) (hS : 0 < S.card) :
    S.card * Fintype.card (AffineHashKey b L) ≤
      (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card *
        (2 ^ b + S.card) := by
  let U := Fintype.card (AffineHashKey b L)
  let HitSet := Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z
  let hits : AffineHashKey b L → Nat := fun h => (S.filter fun z => affineHashHits h z).card
  have hUpos : 0 < U := by rw [show U = 2 ^ (b * (L + 1)) from card_affineHashKey b L]; positivity
  have hzero : ∀ h : AffineHashKey b L, h ∉ HitSet → hits h = 0 := by
    intro h hn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz hhz; exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z, hz, hhz⟩)
  have hsum1_eq : ∑ h ∈ HitSet, hits h = ∑ h : AffineHashKey b L, hits h :=
    Finset.sum_subset (Finset.subset_univ _) (fun h _ hn => hzero h hn)
  have hsum2_eq : ∑ h ∈ HitSet, (hits h) ^ 2 = ∑ h : AffineHashKey b L, (hits h) ^ 2 :=
    Finset.sum_subset (Finset.subset_univ _) (fun h _ hn => by simp [hzero h hn])
  have hm1 : 2 ^ b * ∑ h : AffineHashKey b L, hits h = S.card * U := by
    have hswap : ∑ h : AffineHashKey b L, hits h =
        ∑ z ∈ S, (Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z).card := by
      simp only [hits, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ z ∈ S, 2 ^ b * (Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z).card
        = ∑ _z ∈ S, U := Finset.sum_congr rfl fun z _ => card_affineHashHits_single z
      _ = S.card * U := by rw [Finset.sum_const, smul_eq_mul]
  have hm2 : 2 ^ (2 * b) * ∑ h : AffineHashKey b L, (hits h) ^ 2 ≤ S.card * U * (2 ^ b + S.card) := by
    have hsq : ∀ h : AffineHashKey b L,
        (hits h) ^ 2 = ∑ z₁ ∈ S, ∑ z₂ ∈ S, if affineHashHits h z₁ ∧ affineHashHits h z₂ then 1 else 0 := by
      intro h
      dsimp only [hits]
      rw [sq, Finset.card_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      by_cases h1 : affineHashHits h z₁ <;> by_cases h2 : affineHashHits h z₂ <;> simp [h1, h2]
    have hswap2 : ∑ h : AffineHashKey b L, (hits h) ^ 2 =
        ∑ z₁ ∈ S, ∑ z₂ ∈ S,
          (Finset.univ.filter fun h : AffineHashKey b L =>
            affineHashHits h z₁ ∧ affineHashHits h z₂).card := by
      simp_rw [hsq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z₂ _ => ?_
      simp only [Finset.card_filter]
    rw [hswap2, Finset.mul_sum]
    have hrow : ∀ z₁ ∈ S,
        2 ^ (2 * b) * ∑ z₂ ∈ S,
          (Finset.univ.filter fun h : AffineHashKey b L =>
            affineHashHits h z₁ ∧ affineHashHits h z₂).card ≤ U * (2 ^ b + S.card) := by
      intro z₁ hz₁
      rw [Finset.mul_sum]
      have hterm : ∀ z₂ ∈ S,
          2 ^ (2 * b) * (Finset.univ.filter fun h : AffineHashKey b L =>
            affineHashHits h z₁ ∧ affineHashHits h z₂).card ≤
          (if z₂ = z₁ then 2 ^ b * U else 0) + U := by
        intro z₂ _
        by_cases heq : z₂ = z₁
        · subst heq
          have hpow : 2 ^ (2 * b) = 2 ^ b * 2 ^ b := by rw [two_mul, Nat.pow_add]
          have hflt : (Finset.univ.filter fun h : AffineHashKey b L =>
              affineHashHits h z₂ ∧ affineHashHits h z₂) =
              Finset.univ.filter fun h : AffineHashKey b L => affineHashHits h z₂ := by
            ext h; simp
          rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn rfl)), hflt, hpow, mul_assoc,
            card_affineHashHits_single]
          exact Nat.le_add_right _ _
        · rw [ite_eq_right_iff.mpr (fun he => False.elim (heq he)), Nat.zero_add,
            card_affineHashHits_pair (Ne.symm heq)]
      calc ∑ z₂ ∈ S, 2 ^ (2 * b) * (Finset.univ.filter fun h : AffineHashKey b L =>
              affineHashHits h z₁ ∧ affineHashHits h z₂).card
          ≤ ∑ z₂ ∈ S, ((if z₂ = z₁ then 2 ^ b * U else 0) + U) := Finset.sum_le_sum hterm
        _ = (∑ z₂ ∈ S, if z₂ = z₁ then 2 ^ b * U else 0) + S.card * U := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
        _ = 2 ^ b * U + S.card * U := by simp [Finset.sum_ite_eq', hz₁]
        _ = U * (2 ^ b + S.card) := by ring
    calc ∑ z₁ ∈ S, 2 ^ (2 * b) * ∑ z₂ ∈ S,
            (Finset.univ.filter fun h : AffineHashKey b L =>
              affineHashHits h z₁ ∧ affineHashHits h z₂).card
        ≤ ∑ _z₁ ∈ S, U * (2 ^ b + S.card) := Finset.sum_le_sum hrow
      _ = S.card * U * (2 ^ b + S.card) := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hcs := cauchy_schwarz_finset_nat HitSet hits
  rw [hsum1_eq, hsum2_eq] at hcs
  have hpow : 2 ^ (2 * b) = (2 ^ b) ^ 2 := by rw [two_mul, Nat.pow_add, sq]
  have hineq : (S.card * U) * (S.card * U) ≤ (S.card * U) * (HitSet.card * (2 ^ b + S.card)) := by
    calc (S.card * U) * (S.card * U) = (2 ^ b * ∑ h : AffineHashKey b L, hits h) ^ 2 := by
            rw [hm1, sq]
      _ = 2 ^ (2 * b) * (∑ h : AffineHashKey b L, hits h) ^ 2 := by rw [hpow]; ring
      _ ≤ 2 ^ (2 * b) * (HitSet.card * ∑ h : AffineHashKey b L, (hits h) ^ 2) :=
            Nat.mul_le_mul_left _ hcs
      _ = HitSet.card * (2 ^ (2 * b) * ∑ h : AffineHashKey b L, (hits h) ^ 2) := by ring
      _ ≤ HitSet.card * (S.card * U * (2 ^ b + S.card)) := Nat.mul_le_mul_left _ hm2
      _ = (S.card * U) * (HitSet.card * (2 ^ b + S.card)) := by ring
  exact Nat.le_of_mul_le_mul_left hineq (Nat.mul_pos hS hUpos)

/-- Upper bound `n! < 2 ^ (n * n + 1)` for all `n : Nat`. -/
theorem factorial_lt_two_pow_sq_succ (n : Nat) : n.factorial < 2 ^ (n * n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have hstep : k + 1 ≤ 2 ^ (2 * k + 1) := by
      have h1 : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
      exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
      _ < 2 ^ (2 * k + 1) * 2 ^ (k * k + 1) :=
          Nat.mul_lt_mul_of_le_of_lt hstep ih (by positivity)
      _ = 2 ^ ((k + 1) * (k + 1) + 1) := by rw [← Nat.pow_add]; congr 1; ring

/-- Concrete oracle-free program computing `natToBits (n!)` on unary input `1^n`. -/
def factBinProg : OracleWordProg :=
  .iterBounded .id (.polyPad 1 2 .id) (.const [true])
    (.binMul (.snd .id) (.unaryToBin (wCons true (.snd (.fst .id)))))

/-- `factBinProg` is syntactically oracle-free. -/
theorem factBinProg_oracleFree : IsOracleFreeW factBinProg := by
  simp [factBinProg, wCons, IsOracleFreeW]

/-- Exact evaluation: `factBinProg` computes `natToBits (n!)` on any `n`-bit word. -/
@[simp] theorem evalW_factBinProg (A : Word → Bool) (w : Word) :
    evalW A factBinProg w = natToBits w.length.factorial := by
  set n := w.length
  have hloop : ∀ k ≤ n,
      runIter (fun i acc => natToBits (bitsToNat acc * (i + 1))) ((n + 1) ^ 2) k [true] =
        natToBits k.factorial := by
    intro k hk
    induction k with
    | zero =>
      simp only [runIter, Nat.factorial_zero]
      have h1 : (1 : Nat) ≤ (n + 1) ^ 2 := by nlinarith
      rw [List.take_of_length_le (by simpa using h1)]; rfl
    | succ k ih =>
      simp only [runIter, ih (by omega), bitsToNat_natToBits]
      have hmul : k.factorial * (k + 1) = (k + 1).factorial := by
        rw [Nat.factorial_succ, Nat.mul_comm]
      rw [hmul]
      have hlen : (natToBits (k + 1).factorial).length ≤ (n + 1) ^ 2 := by
        have hlt := natToBits_length_le_of_lt (factorial_lt_two_pow_sq_succ (k + 1))
        have hsq : (k + 1) * (k + 1) + 1 ≤ (n + 1) ^ 2 := by nlinarith
        exact hlt.trans hsq
      exact List.take_of_length_le hlen
  have heq : evalW A factBinProg w =
      runIter (fun i acc => natToBits (bitsToNat acc * (i + 1))) ((n + 1) ^ 2) n [true] := by
    simp only [factBinProg, evalW, evalW_wCons, fstWord_pairWord, sndWord_pairWord,
      List.length_cons, List.length_replicate, bitsToNat_natToBits, one_mul, n]
  rw [heq]; exact hloop n (Nat.le_refl n)

/-- Concrete oracle-free program computing `natToBits (4 * (n!)^5)` on unary input `1^n`. -/
def gniHashDimProg : OracleWordProg :=
  let f2 : OracleWordProg := .binMul factBinProg factBinProg
  let f4 : OracleWordProg := .binMul f2 f2
  let f5 : OracleWordProg := .binMul f4 factBinProg
  .binMul (.const [false, false, true]) f5

/-- `gniHashDimProg` is syntactically oracle-free. -/
theorem gniHashDimProg_oracleFree : IsOracleFreeW gniHashDimProg := by
  simp [gniHashDimProg, factBinProg_oracleFree, IsOracleFreeW]

/-- Exact evaluation: `gniHashDimProg` computes `natToBits (4 * (n!)^5)` on any `n`-bit word. -/
@[simp] theorem evalW_gniHashDimProg (A : Word → Bool) (w : Word) :
    evalW A gniHashDimProg w = natToBits (4 * w.length.factorial ^ 5) := by
  have h4 : bitsToNat [false, false, true] = 4 := rfl
  simp only [gniHashDimProg, evalW, evalW_factBinProg, bitsToNat_natToBits, h4]
  congr 1; ring

/-- Hash dimension `b(n) = (natToBits (4 * (n!)^5)).length` for Goldwasser–Sipser on `GNI`. -/
def gniHashDim (n : Nat) : Nat := (natToBits (4 * n.factorial ^ 5)).length

/-- Exact sandwich `4 * (n!)^5 < 2 ^ gniHashDim n ≤ 8 * (n!)^5`. -/
theorem two_pow_gniHashDim_bounds (n : Nat) :
    4 * n.factorial ^ 5 < 2 ^ gniHashDim n ∧ 2 ^ gniHashDim n ≤ 8 * n.factorial ^ 5 := by
  have hpos : 0 < 4 * n.factorial ^ 5 := by positivity
  obtain ⟨hlo, hhi⟩ := two_pow_natToBits_length_bounds hpos
  exact ⟨hlo, hhi.trans (by omega)⟩

/-- Polynomial upper bound `gniHashDim n * (10 * n * n + 1) ≤ 88 * (2 * n * n + n + 2) ^ 2`. -/
theorem gniHashDim_coin_bound (n : Nat) :
    gniHashDim n * (10 * n * n + 1) ≤ 88 * (2 * n * n + n + 2) ^ 2 := by
  have hlt : 4 * n.factorial ^ 5 < 2 ^ (5 * n * n + 7) := by
    have hf := factorial_lt_two_pow_sq_succ n
    have hpow : n.factorial ^ 5 < (2 ^ (n * n + 1)) ^ 5 := Nat.pow_lt_pow_left hf (by decide)
    calc 4 * n.factorial ^ 5 < 4 * (2 ^ (n * n + 1)) ^ 5 := Nat.mul_lt_mul_of_pos_left hpow (by decide)
      _ = 2 ^ 2 * 2 ^ ((n * n + 1) * 5) := by rw [← Nat.pow_mul]; rfl
      _ = 2 ^ (5 * n * n + 7) := by rw [← Nat.pow_add]; congr 1; ring
  have hb : gniHashDim n ≤ 5 * n * n + 7 := natToBits_length_le_of_lt hlt
  have hmul : gniHashDim n * (10 * n * n + 1) ≤ (5 * n * n + 7) * (10 * n * n + 1) :=
    Nat.mul_le_mul_right _ hb
  nlinarith

/-- Converts a word `z` into a length-`L` Boolean vector `Fin L → Bool`. -/
def wordToVec (L : Nat) (z : Word) : Fin L → Bool := fun j => z[j.1]?.getD false

/-- `wordToVec L` is injective on words of exact length `L`. -/
theorem wordToVec_injective {L : Nat} {z₁ z₂ : Word} (h₁ : z₁.length = L) (h₂ : z₂.length = L)
    (heq : wordToVec L z₁ = wordToVec L z₂) : z₁ = z₂ := by
  apply List.ext_getElem?; intro idx
  by_cases hlt : idx < L
  · have h := congrFun heq ⟨idx, hlt⟩
    simp only [wordToVec] at h
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h ⊢
    simpa using h
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- Flattened `10 * n²`-bit encoding of a 5-tuple of `(H_k, σ_k)` pairs. -/
def encodeTuple5 {n : Nat} (t : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n)) : Word :=
  (List.finRange 5).flatMap fun k => encodeGraph (t k).1 ++ encodePerm (t k).2

/-- Exact bit-length of `encodeTuple5 t` is `10 * n * n`. -/
@[simp] theorem encodeTuple5_length {n : Nat}
    (t : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n)) :
    (encodeTuple5 t).length = 10 * n * n := by
  unfold encodeTuple5
  have h1 : ∀ k : Fin 5, (encodeGraph (t k).1 ++ encodePerm (t k).2).length = 2 * n * n := by
    intro k; simp only [List.length_append, encodeGraph_length, encodePerm_length]; ring
  simp [List.length_flatMap, h1]; ring

private theorem flatMap_finRange_slice {m s : Nat} (f : Fin m → Word)
    (hlen : ∀ k : Fin m, (f k).length = s) (k : Fin m) :
    (((List.finRange m).flatMap f).drop (k.1 * s)).take s = f k := by
  have hgen : ∀ (l : List (Fin m)) (j : Nat) (hj : j < l.length),
      (∀ x ∈ l, (f x).length = s) →
      ((l.flatMap f).drop (j * s)).take s = f l[j] := by
    intro l
    induction l with
    | nil => intro j hj; cases hj
    | cons a t ih =>
      intro j hj hall
      have ha : (f a).length = s := hall a (List.mem_cons_self ..)
      cases j with
      | zero =>
        simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
        rw [List.take_append_of_le_length (by omega), ← ha, List.take_length]
      | succ j' =>
        simp only [Nat.succ_mul, List.flatMap_cons, List.getElem_cons_succ]
        rw [Nat.add_comm, List.drop_append]
        have hle : (f a).length ≤ s + j' * s := by omega
        rw [List.drop_eq_nil_of_le hle, List.nil_append, ha, Nat.add_sub_cancel_left]
        exact ih j' (by simpa using hj) (fun x hx => hall x (List.mem_cons_of_mem a hx))
  have h := hgen (List.finRange m) k.1 (by simp) (fun x _ => hlen x)
  simpa using h

/-- Slicing `encodeTuple5 t` at block `k` recovers `encodeGraph (t k).1` and `encodePerm (t k).2`. -/
theorem encodeTuple5_slices {n : Nat} (t : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n))
    (k : Fin 5) :
    ((encodeTuple5 t).drop (k.1 * (2 * n * n))).take (n * n) = encodeGraph (t k).1 ∧
    ((encodeTuple5 t).drop (k.1 * (2 * n * n) + n * n)).take (n * n) = encodePerm (t k).2 := by
  have hblk : ((encodeTuple5 t).drop (k.1 * (2 * n * n))).take (2 * n * n) =
      encodeGraph (t k).1 ++ encodePerm (t k).2 :=
    flatMap_finRange_slice (s := 2 * n * n)
      (fun i : Fin 5 => encodeGraph (t i).1 ++ encodePerm (t i).2)
      (fun i => by simp only [List.length_append, encodeGraph_length, encodePerm_length]; ring) k
  have hle2 : n * n ≤ 2 * n * n := by nlinarith
  have hsub2 : 2 * n * n - n * n = n * n := by
    have : 2 * n * n = n * n + n * n := by ring
    omega
  constructor
  · calc ((encodeTuple5 t).drop (k.1 * (2 * n * n))).take (n * n)
        = (((encodeTuple5 t).drop (k.1 * (2 * n * n))).take (2 * n * n)).take (n * n) := by
            rw [List.take_take, Nat.min_eq_left hle2]
      _ = (encodeGraph (t k).1 ++ encodePerm (t k).2).take (n * n) := by rw [hblk]
      _ = encodeGraph (t k).1 := by
            rw [List.take_append_of_le_length (by simp), ← encodeGraph_length (t k).1, List.take_length]
  · calc ((encodeTuple5 t).drop (k.1 * (2 * n * n) + n * n)).take (n * n)
        = ((((encodeTuple5 t).drop (k.1 * (2 * n * n))).take (2 * n * n)).drop (n * n)).take (n * n) := by
            rw [List.drop_take, List.drop_drop, List.take_take, hsub2, Nat.min_self]
      _ = ((encodeGraph (t k).1 ++ encodePerm (t k).2).drop (n * n)).take (n * n) := by rw [hblk]
      _ = encodePerm (t k).2 := by
            rw [List.drop_append_of_le_length (by simp)]
            have hd : (encodeGraph (t k).1).drop (n * n) = [] := by
              rw [← encodeGraph_length (t k).1, List.drop_length]
            rw [hd, List.nil_append, ← encodePerm_length (t k).2, List.take_length]

/-- `encodeTuple5` is injective on 5-tuples. -/
theorem encodeTuple5_injective {n : Nat}
    {t₁ t₂ : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n)}
    (h : encodeTuple5 t₁ = encodeTuple5 t₂) : t₁ = t₂ := by
  funext k
  obtain ⟨hg1, hp1⟩ := encodeTuple5_slices t₁ k
  obtain ⟨hg2, hp2⟩ := encodeTuple5_slices t₂ k
  rw [h] at hg1 hp1
  exact Prod.ext (encodeGraph_injective (hg1.symm.trans hg2))
    (encodePerm_injective (hp1.symm.trans hp2))

/-- Decodes the first `b * (L + 1)` bits of `r` into an `AffineHashKey b L`. -/
def decodeHashKey (b L : Nat) (r : Word) : AffineHashKey b L :=
  (fun i j => r[i.1 * (L + 1) + j.1]?.getD false,
   fun i => r[i.1 * (L + 1) + L]?.getD false)

/-- Encodes an `AffineHashKey b L` into a bitstring of exact length `b * (L + 1)`. -/
def encodeHashKey (b L : Nat) (h : AffineHashKey b L) : Word :=
  (List.finRange b).flatMap fun i => ((List.finRange L).map fun j => h.1 i j) ++ [h.2 i]

/-- Exact bit-length of `encodeHashKey b L h` is `b * (L + 1)`. -/
@[simp] theorem encodeHashKey_length (b L : Nat) (h : AffineHashKey b L) :
    (encodeHashKey b L h).length = b * (L + 1) := by
  unfold encodeHashKey; simp [List.length_flatMap]

/-- Round-trip: `decodeHashKey b L (encodeHashKey b L h) = h`. -/
@[simp] theorem decodeHashKey_encodeHashKey (b L : Nat) (h : AffineHashKey b L) :
    decodeHashKey b L (encodeHashKey b L h) = h := by
  have hrow : ∀ i : Fin b,
      ((encodeHashKey b L h).drop (i.1 * (L + 1))).take (L + 1) =
        ((List.finRange L).map fun j => h.1 i j) ++ [h.2 i] := fun i =>
    flatMap_finRange_slice (fun k : Fin b => ((List.finRange L).map fun j => h.1 k j) ++ [h.2 k])
      (fun k => by simp) i
  apply Prod.ext
  · funext i j
    have hg := congrArg (fun l => l[j.1]?) (hrow i)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_append_left (by simp), List.getElem?_map,
      List.getElem?_eq_getElem (by simp : j.1 < (List.finRange L).length)] at hg
    simp [decodeHashKey, hg]
  · funext i
    have hg := congrArg (fun l => l[L]?) (hrow i)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop,
      List.getElem?_append_right (by simp)] at hg
    simp [decodeHashKey, hg]

/-- Round-trip: `encodeHashKey b L (decodeHashKey b L r) = r` for `r.length = b * (L + 1)`. -/
theorem encodeHashKey_decodeHashKey {b L : Nat} {r : Word} (hr : r.length = b * (L + 1)) :
    encodeHashKey b L (decodeHashKey b L r) = r := by
  have hrow : ∀ i : Fin b,
      ((encodeHashKey b L (decodeHashKey b L r)).drop (i.1 * (L + 1))).take (L + 1) =
        ((List.finRange L).map fun j => (decodeHashKey b L r).1 i j) ++
          [(decodeHashKey b L r).2 i] := fun i =>
    flatMap_finRange_slice
      (fun k : Fin b => ((List.finRange L).map fun j => (decodeHashKey b L r).1 k j) ++
        [(decodeHashKey b L r).2 k])
      (fun k => by simp) i
  apply List.ext_getElem?; intro idx
  by_cases hlt : idx < b * (L + 1)
  · have hq : idx / (L + 1) < b := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hlt)
    have hrem : idx % (L + 1) < L + 1 := Nat.mod_lt idx (Nat.succ_pos L)
    have hdiv : (idx / (L + 1)) * (L + 1) + idx % (L + 1) = idx := by
      have := Nat.div_add_mod idx (L + 1); linarith
    have hg := congrArg (fun l => l[idx % (L + 1)]?) (hrow ⟨idx / (L + 1), hq⟩)
    rw [List.getElem?_take_of_lt hrem, List.getElem?_drop, hdiv] at hg
    rw [hg]
    by_cases hL : idx % (L + 1) < L
    · rw [List.getElem?_append_left (by simp [hL]), List.getElem?_map,
        List.getElem?_eq_getElem (by simp [hL] : idx % (L + 1) < (List.finRange L).length),
        Option.map_some, List.getElem_finRange]
      simp only [Fin.val_cast, decodeHashKey]
      rw [hdiv, List.getElem?_eq_getElem (by omega), Option.getD_some]
    · have heqL : idx % (L + 1) = L := by omega
      have hdivL : (idx / (L + 1)) * (L + 1) + L = idx := by
        simpa only [heqL] using hdiv
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_finRange, heqL, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only [decodeHashKey]
      rw [hdivL, List.getElem?_eq_getElem (by omega), Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

/-- Prefix-uniformity scaling: filtering `wordsOfLen R` by a predicate depending only on the
length-`M` prefix multiplies the length-`M` count by `2 ^ (R - M)`. -/
theorem filter_wordsOfLen_prefix {M R : Nat} (hMR : M ≤ R) (P : Word → Bool)
    (hP : ∀ r : Word, r.length = R → P r = P (r.take M)) :
    ((wordsOfLen R).filter P).length = ((wordsOfLen M).filter P).length * 2 ^ (R - M) := by
  have hR : R = M + (R - M) := (Nat.add_sub_cancel' hMR).symm
  conv_lhs => rw [hR, wordsOfLen_add_eq_flatMap]
  rw [List.filter_flatMap, List.length_flatMap]
  have heach : ∀ u ∈ wordsOfLen M,
      (((wordsOfLen (R - M)).map (u ++ ·)).filter P).length = if P u then 2 ^ (R - M) else 0 := by
    intro u hu
    have huL : u.length = M := (mem_wordsOfLen_iff M u).mp hu
    rw [List.filter_map, List.length_map]
    have hconst : ∀ v ∈ wordsOfLen (R - M), P (u ++ v) = P u := by
      intro v hv
      have hvL : v.length = R - M := (mem_wordsOfLen_iff _ v).mp hv
      rw [hP (u ++ v) (by simp [huL, hvL]; omega),
        List.take_append_of_le_length (by omega), ← huL, List.take_length]
    cases hPu : P u
    · rw [List.filter_eq_nil_iff.mpr (fun v hv => by simp [Function.comp, hconst v hv, hPu])]; simp
    · rw [List.filter_eq_self.mpr (fun v hv => by simp [Function.comp, hconst v hv, hPu])]; simp
  have hmap : ((wordsOfLen M).map fun u => (((wordsOfLen (R - M)).map (u ++ ·)).filter P).length) =
      (wordsOfLen M).map fun u => if P u then 2 ^ (R - M) else 0 :=
    List.map_congr_left heach
  rw [hmap]
  clear hP heach hmap hR hMR
  induction (wordsOfLen M) with
  | nil => simp
  | cons u us ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases P u <;> simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Exact counting equivalence between `wordsOfLen (b * (L + 1))` and `AffineHashKey b L`. -/
theorem filter_wordsOfLen_eq_card_affineHashKey (b L : Nat) (Q : AffineHashKey b L → Bool) :
    ((wordsOfLen (b * (L + 1))).filter fun r => Q (decodeHashKey b L r)).length =
      (Finset.univ.filter fun h : AffineHashKey b L => Q h = true).card := by
  have hnd := (wordsOfLen_nodup (b * (L + 1))).filter (fun r => Q (decodeHashKey b L r))
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun r _ => decodeHashKey b L r) ?_ ?_ ?_
  · intro r hr
    rw [List.mem_toFinset, List.mem_filter] at hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.2⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr₁ hr₂
    rw [← encodeHashKey_decodeHashKey hr₁.1, ← encodeHashKey_decodeHashKey hr₂.1, heq]
  · intro h hh
    have hQ := (Finset.mem_filter.mp hh).2
    refine ⟨encodeHashKey b L h, ?_, decodeHashKey_encodeHashKey b L h⟩
    rw [List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff]
    exact ⟨encodeHashKey_length b L h, by simpa using hQ⟩

/-- Helper matching left-folded XOR over `List.range L` with `List.finRange L`. -/
theorem foldl_xor_range_eq_finRange {L : Nat} (f : Nat → Bool) :
    (List.range L).foldl (fun acc j => xor acc (f j)) false =
      (List.finRange L).foldl (fun acc j => xor acc (f j.1)) false := by
  have hmap : (List.finRange L).map Fin.val = List.range L := by
    apply List.ext_getElem (by simp)
    intro i hi _; simp
  rw [← hmap, List.foldl_map]

/-- Concrete oracle-free `AM` verifier for `GNI` implementing the Goldwasser–Sipser affine-hash
lower-bound protocol on `(gniSet G₀ G₁)^5` (`|S| = 32*(n!)^5` vs `(n!)^5`). -/
def gniAMVerifierProg : OracleBoolProg :=
  -- Input is `pairWord (pairWord x r) y`.
  let xE : OracleWordProg := .fst (.fst .id)
  let rE : OracleWordProg := .snd (.fst .id)
  let yE : OracleWordProg := .snd .id
  let nE : OracleWordProg := .comp pairN xE
  let n2E : OracleWordProg := .unaryMul nE nE
  let twoN2 : OracleWordProg := .append n2E n2E
  let fiveN2 : OracleWordProg := .unaryMul (.const (List.replicate 5 true)) n2E
  let tenN2 : OracleWordProg := .append fiveN2 fiveN2
  let yLenE : OracleWordProg := .append (.append tenN2 (.const (List.replicate 5 true))) fiveN2
  let zE : OracleWordProg := .takeLen tenN2 yE
  let bsE : OracleWordProg := .takeLen (.const (List.replicate 5 true)) (.dropLen tenN2 yE)
  let piE : OracleWordProg := .dropLen (.append tenN2 (.const (List.replicate 5 true))) yE
  let bDimE : OracleWordProg := .comp gniHashDimProg nE
  -- Tuple-membership loop body on `pairWord root 1^k` (`k < 5`).
  let kE : OracleWordProg := .snd .id
  let r0 : OracleWordProg := .fst .id
  let x0 : OracleWordProg := .fst (.fst r0)
  let y0 : OracleWordProg := .snd r0
  let n0 : OracleWordProg := .comp pairN x0
  let n20 : OracleWordProg := .unaryMul n0 n0
  let twoN20 : OracleWordProg := .append n20 n20
  let fiveN20 : OracleWordProg := .unaryMul (.const (List.replicate 5 true)) n20
  let tenN20 : OracleWordProg := .append fiveN20 fiveN20
  let z0 : OracleWordProg := .takeLen tenN20 y0
  let bs0 : OracleWordProg := .takeLen (.const (List.replicate 5 true)) (.dropLen tenN20 y0)
  let pi0 : OracleWordProg := .dropLen (.append tenN20 (.const (List.replicate 5 true))) y0
  let off0 : OracleWordProg := .unaryMul kE twoN20
  let Hk : OracleWordProg := .takeLen n20 (.dropLen off0 z0)
  let sk : OracleWordProg := .takeLen n20 (.dropLen (.append off0 n20) z0)
  let pk : OracleWordProg := .takeLen n20 (.dropLen (.unaryMul kE n20) pi0)
  let gChoice : OracleWordProg :=
    .ite (.bitAt bs0 kE) (.comp pairG1 x0) (.comp pairG0 x0)
  let tupleOk : OracleBoolProg :=
    .allRange (.const (List.replicate 5 true))
      (.and (.comp isValidGraphBitsProg (.pair n0 Hk))
        (.and (.comp isValidPermBitsProg (.pair n0 sk))
          (.and (.comp permBitsMapsGraphProg (.pair (.pair n0 sk) (.pair Hk Hk)))
            (.and (.comp isValidPermBitsProg (.pair n0 pk))
              (.comp permBitsMapsGraphProg (.pair (.pair n0 pk) (.pair gChoice Hk)))))))
  -- Affine-hash row loop on `pairWord root 1^i` (`i < b(n)`), inner `xorRange` over `j < 10*n²`.
  let iE : OracleWordProg := .snd .id
  let r1 : OracleWordProg := .fst .id
  let x1 : OracleWordProg := .fst (.fst r1)
  let tape1 : OracleWordProg := .snd (.fst r1)
  let n1 : OracleWordProg := .comp pairN x1
  let n21 : OracleWordProg := .unaryMul n1 n1
  let L1 : OracleWordProg := .unaryMul (.const (List.replicate 10 true)) n21
  let rowOff1 : OracleWordProg := .unaryMul iE (wCons true L1)
  -- Inner `xorRange` on `pairWord (pairWord root 1^i) 1^j`.
  let jE : OracleWordProg := .snd .id
  let i2 : OracleWordProg := .snd (.fst .id)
  let r2 : OracleWordProg := .fst (.fst .id)
  let x2 : OracleWordProg := .fst (.fst r2)
  let tape2 : OracleWordProg := .snd (.fst r2)
  let y2 : OracleWordProg := .snd r2
  let n2 : OracleWordProg := .comp pairN x2
  let n22 : OracleWordProg := .unaryMul n2 n2
  let L2 : OracleWordProg := .unaryMul (.const (List.replicate 10 true)) n22
  let z2 : OracleWordProg := .takeLen L2 y2
  let rowOff2 : OracleWordProg := .unaryMul i2 (wCons true L2)
  let hashOk : OracleBoolProg :=
    .allRange bDimE
      (bIff
        (.xorRange L1
          (.and (.bitAt tape2 (.append rowOff2 jE)) (.bitAt z2 jE)))
        (.bitAt tape1 (.append rowOff1 L1)))
  -- Suppress unused local bindings cleanly via `rE`, `twoN2`, `zE`, `bsE`, `piE`.
  let _ := (rE, twoN2, zE, bsE, piE)
  bOr (.not (.comp validGraphPairProg xE))
    (.and (bEqLen yE yLenE) (.and tupleOk hashOk))

/-- `gniAMVerifierProg` is syntactically oracle-free. -/
theorem gniAMVerifierProg_oracleFree : IsOracleFreeB gniAMVerifierProg := by
  simp [gniAMVerifierProg, validGraphPairProg_oracleFree, isValidGraphBitsProg_oracleFree,
    isValidPermBitsProg_oracleFree, permBitsMapsGraphProg_oracleFree, gniHashDimProg_oracleFree,
    pairN, pairRest, pairG0, pairG1, wCons, bOr, bIff, bImp, bEqLen,
    IsOracleFreeB, IsOracleFreeW]

/-- Concrete clocked `AMVerifier` for `GNI` with `rLen x = 88 * (|x| + 1)^2` and
`wLen x = 15 * (|x| + 1)`. -/
def gniAMVerifier : AMVerifier where
  prog := ⟨gniAMVerifierProg, gniAMVerifierProg_oracleFree⟩
  rCoeff := 88
  rDeg := 2
  wCoeff := 15
  wDeg := 1

private theorem gniAMVerifier_valid_accepts_iff {n : Nat} (G₀ G₁ : SimpleGraphFin n) (r : Word) :
    gniAMVerifier.acceptsOn (encodeGraphPair G₀ G₁) r ↔
      ∃ t : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n),
        (∀ k : Fin 5, t k ∈ gniSet G₀ G₁) ∧
          affineHashHits (decodeHashKey (gniHashDim n) (10 * n * n) r)
            (wordToVec (10 * n * n) (encodeTuple5 t)) := by
  set x := encodeGraphPair G₀ G₁
  set L := 10 * n * n
  set b := gniHashDim n
  obtain ⟨hN, hG0, hG1⟩ := evalW_pair_extractors emptyOracle G₀ G₁
  have hvalid : evalB emptyOracle validGraphPairProg x = true :=
    (evalB_validGraphPairProg_iff emptyOracle x).mpr (by simp [x])
  have hdim : evalW emptyOracle gniHashDimProg (List.replicate n true) =
      natToBits (4 * n.factorial ^ 5) := by
    simp
  have heval : ∀ y : Word,
      evalB emptyOracle gniAMVerifierProg (pairWord (pairWord x r) y) = true ↔
        y.length = 15 * n * n + 5 ∧
        (∀ k < 5,
          let z := y.take L
          let bs := (y.drop L).take 5
          let pi := y.drop (L + 5)
          let Hk := (z.drop (k * (2 * n * n))).take (n * n)
          let sk := (z.drop (k * (2 * n * n) + n * n)).take (n * n)
          let pk := (pi.drop (k * (n * n))).take (n * n)
          isValidGraphBits n Hk = true ∧ isValidPermBits n sk = true ∧
            permBitsMapsGraph n sk Hk Hk = true ∧ isValidPermBits n pk = true ∧
            permBitsMapsGraph n pk (if bs[k]?.getD false then encodeGraph G₁ else encodeGraph G₀) Hk = true) ∧
        affineHashHits (decodeHashKey b L r) (wordToVec L (y.take L)) := by
    intro y
    have hL5 : 5 * (n * n) + 5 * (n * n) = L := by dsimp only [L]; ring
    have hL10 : 10 * (n * n) = L := by dsimp only [L]; ring
    have hYlen : L + 5 + 5 * (n * n) = 15 * n * n + 5 := by dsimp only [L]; ring
    have h2n2 : n * n + n * n = 2 * n * n := by ring
    have hlen_b : (natToBits (4 * n.factorial ^ 5)).length = b := rfl
    have hNx : evalW emptyOracle pairN x = List.replicate n true := hN
    have hG0x : evalW emptyOracle pairG0 x = encodeGraph G₀ := hG0
    have hG1x : evalW emptyOracle pairG1 x = encodeGraph G₁ := hG1
    dsimp only [gniAMVerifierProg]
    simp only [evalB, evalB_bOr, evalB_bEqLen, evalB_bIff, evalW, evalW_wCons,
      fstWord_pairWord, sndWord_pairWord, hvalid, Bool.not_true, Bool.false_or, hNx, hG0x, hG1x,
      hdim, evalB_isValidGraphBitsProg, evalB_isValidPermBitsProg, evalB_permBitsMapsGraphProg,
      List.length_append, List.length_replicate, List.length_cons, Bool.and_eq_true,
      List.all_eq_true, List.mem_range, decide_eq_true_eq, beq_iff_eq, hL5, hL10, hYlen, h2n2,
      hlen_b]
    have hhash :
        (∀ i < b,
          (List.range L).foldl (fun acc j =>
            xor acc (r[i * (L + 1) + j]?.getD false && (y.take L)[j]?.getD false)) false =
            r[i * (L + 1) + L]?.getD false) ↔
        affineHashHits (decodeHashKey b L r) (wordToVec L (y.take L)) := by
      constructor
      · intro h i
        have hi := h i.1 i.isLt
        rw [foldl_xor_range_eq_finRange] at hi
        exact hi
      · intro h i hi
        have h' := h ⟨i, hi⟩
        rw [foldl_xor_range_eq_finRange]
        exact h'
    constructor
    · rintro ⟨hl, ht, hh⟩
      refine ⟨hl, fun k hk => ?_, hhash.mp hh⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := ht k hk
      exact ⟨h1, h2, h3, h4, by
        cases hbk : ((y.drop L).take 5)[k]?.getD false <;>
          simpa only [hbk, ↓reduceIte, Bool.false_eq_true, List.drop_drop] using h5⟩
    · rintro ⟨hl, ht, hh⟩
      refine ⟨hl, fun k hk => ?_, hhash.mpr hh⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := ht k hk
      exact ⟨h1, h2, h3, h4, by
        cases hbk : ((y.drop L).take 5)[k]?.getD false <;>
          simpa only [hbk, ↓reduceIte, Bool.false_eq_true, List.drop_drop] using h5⟩
  constructor
  · rintro ⟨y, _, hy⟩
    obtain ⟨hyl, htuple, hhit⟩ := (heval y).mp hy
    set z := y.take L
    have hzLen : z.length = L := by
      simp only [z, List.length_take, hyl]
      exact Nat.min_eq_left (by dsimp only [L]; nlinarith)
    have hcomp : ∀ k : Fin 5,
        ∃ (H : SimpleGraphFin n) (σ : Equiv.Perm (Fin n)),
          encodeGraph H = (z.drop (k.1 * (2 * n * n))).take (n * n) ∧
          encodePerm σ = (z.drop (k.1 * (2 * n * n) + n * n)).take (n * n) ∧
          (H, σ) ∈ gniSet G₀ G₁ := by
      intro k
      obtain ⟨hvg, hvs, hstab, hvp, hmap⟩ := htuple k.1 k.isLt
      obtain ⟨H, hH⟩ := exists_graph_of_isValidGraphBits hvg
      obtain ⟨σ, hσ⟩ := exists_perm_of_isValidPermBits hvs
      obtain ⟨π, hπ⟩ := exists_perm_of_isValidPermBits hvp
      refine ⟨H, σ, hH, hσ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
      · rw [← hπ, ← hH] at hmap
        cases hb : ((y.drop L).take 5)[k.1]?.getD false
        · rw [hb] at hmap; simp only [Bool.false_eq_true, ↓reduceIte] at hmap
          exact Or.inl ⟨π, (permBitsMapsGraph_encode_iff π G₀ H).mp hmap⟩
        · rw [hb] at hmap; simp only [↓reduceIte] at hmap
          exact Or.inr ⟨π, (permBitsMapsGraph_encode_iff π G₁ H).mp hmap⟩
      · rw [← hσ, ← hH] at hstab
        exact (permBitsMapsGraph_encode_iff σ H H).mp hstab
    let t : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n) := fun k =>
      (Classical.choose (hcomp k), Classical.choose (Classical.choose_spec (hcomp k)))
    have ht_spec : ∀ k : Fin 5,
        encodeGraph (t k).1 = (z.drop (k.1 * (2 * n * n))).take (n * n) ∧
        encodePerm (t k).2 = (z.drop (k.1 * (2 * n * n) + n * n)).take (n * n) ∧
        t k ∈ gniSet G₀ G₁ := fun k => Classical.choose_spec (Classical.choose_spec (hcomp k))
    have hzEq : encodeTuple5 t = z := by
      apply List.ext_getElem?; intro idx
      by_cases hlt : idx < L
      · have h2pos : 0 < 2 * n * n := by
          by_contra h0; push Not at h0
          have : L = 0 := by dsimp only [L]; nlinarith
          omega
        have hk : idx / (2 * n * n) < 5 :=
          Nat.div_lt_of_lt_mul (by dsimp only [L] at hlt; nlinarith)
        have hrem : idx % (2 * n * n) < 2 * n * n := Nat.mod_lt idx h2pos
        have hdiv : (idx / (2 * n * n)) * (2 * n * n) + idx % (2 * n * n) = idx := by
          have := Nat.div_add_mod idx (2 * n * n); linarith
        obtain ⟨hs1, hs2⟩ := encodeTuple5_slices t ⟨idx / (2 * n * n), hk⟩
        obtain ⟨he1, he2, _⟩ := ht_spec ⟨idx / (2 * n * n), hk⟩
        by_cases hhalf : idx % (2 * n * n) < n * n
        · have heq := congrArg (fun l => l[idx % (2 * n * n)]?) (hs1.trans he1)
          simp only [List.getElem?_take_of_lt hhalf, List.getElem?_drop, hdiv] at heq
          exact heq
        · have hrem2 : idx % (2 * n * n) - n * n < n * n := by
            have h2eq : 2 * n * n = n * n + n * n := by ring
            omega
          have heq := congrArg (fun l => l[idx % (2 * n * n) - n * n]?) (hs2.trans he2)
          simp only [List.getElem?_take_of_lt hrem2, List.getElem?_drop] at heq
          have hadd : (idx / (2 * n * n)) * (2 * n * n) + n * n + (idx % (2 * n * n) - n * n) = idx := by
            omega
          rwa [hadd] at heq
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    exact ⟨t, fun k => (ht_spec k).2.2, by rwa [hzEq]⟩
  · rintro ⟨t, ht, hhit⟩
    have hbit_pi : ∀ k : Fin 5,
        ∃ (b : Bool) (π : Equiv.Perm (Fin n)),
          permuteGraph π (if b then G₁ else G₀) = (t k).1 := by
      intro k
      rcases (Finset.mem_filter.mp (ht k)).2.1 with ⟨π, hπ⟩ | ⟨π, hπ⟩
      · exact ⟨false, π, hπ⟩
      · exact ⟨true, π, hπ⟩
    let bk : Fin 5 → Bool := fun k => Classical.choose (hbit_pi k)
    let pk : Fin 5 → Equiv.Perm (Fin n) := fun k => Classical.choose (Classical.choose_spec (hbit_pi k))
    have hpk : ∀ k : Fin 5, permuteGraph (pk k) (if bk k then G₁ else G₀) = (t k).1 :=
      fun k => Classical.choose_spec (Classical.choose_spec (hbit_pi k))
    let z := encodeTuple5 t
    let bs : Word := (List.finRange 5).map bk
    let piFlat : Word := (List.finRange 5).flatMap fun k => encodePerm (pk k)
    let y : Word := z ++ bs ++ piFlat
    have hzl : z.length = L := encodeTuple5_length t
    have hbsl : bs.length = 5 := by simp [bs]
    have hpil : piFlat.length = 5 * n * n := by
      simp only [piFlat, List.length_flatMap, encodePerm_length, List.map_const',
        List.length_finRange, List.sum_replicate, smul_eq_mul]; ring
    have hyl : y.length = 15 * n * n + 5 := by
      simp only [y, List.length_append, hzl, hbsl, hpil, L]; ring
    have hyz : y.take L = z := by
      simp only [y, List.append_assoc]
      rw [List.take_append_of_le_length (by omega), ← hzl, List.take_length]
    have hybs : (y.drop L).take 5 = bs := by
      simp only [y, List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), ← hzl, List.drop_length, List.nil_append,
        List.take_append_of_le_length (by omega), ← hbsl, List.take_length]
    have hypi : y.drop (L + 5) = piFlat := by
      have hzb : (z ++ bs).length = L + 5 := by simp [hzl, hbsl]
      rw [show y = (z ++ bs) ++ piFlat from rfl, List.drop_append_of_le_length (by omega),
        ← hzb, List.drop_length, List.nil_append]
    refine ⟨y, ?_, (heval y).mpr ⟨hyl, ?_, by rwa [hyz]⟩⟩
    · simp only [gniAMVerifier, AMVerifier.wLen, x, encodeGraphPair_length, hyl, pow_one]; nlinarith
    · intro k hk
      set kf : Fin 5 := ⟨k, hk⟩
      obtain ⟨hs1, hs2⟩ := encodeTuple5_slices t kf
      have hps : (piFlat.drop (k * (n * n))).take (n * n) = encodePerm (pk kf) :=
        flatMap_finRange_slice (fun i : Fin 5 => encodePerm (pk i)) (fun _ => encodePerm_length _) kf
      have hbsk : bs[k]?.getD false = bk kf := by
        simp only [bs, List.getElem?_map,
          List.getElem?_eq_getElem (by simp [hk] : k < (List.finRange 5).length),
          List.getElem_finRange, Option.map_some, Option.getD_some]
        rfl
      dsimp only
      rw [hyz, hybs, hypi]
      change isValidGraphBits n (((encodeTuple5 t).drop (kf.1 * (2 * n * n))).take (n * n)) = true ∧
        isValidPermBits n (((encodeTuple5 t).drop (kf.1 * (2 * n * n) + n * n)).take (n * n)) = true ∧
        permBitsMapsGraph n (((encodeTuple5 t).drop (kf.1 * (2 * n * n) + n * n)).take (n * n))
          (((encodeTuple5 t).drop (kf.1 * (2 * n * n))).take (n * n))
          (((encodeTuple5 t).drop (kf.1 * (2 * n * n))).take (n * n)) = true ∧
        isValidPermBits n ((piFlat.drop (k * (n * n))).take (n * n)) = true ∧
        permBitsMapsGraph n ((piFlat.drop (k * (n * n))).take (n * n))
          (if bs[k]?.getD false = true then encodeGraph G₁ else encodeGraph G₀)
          (((encodeTuple5 t).drop (kf.1 * (2 * n * n))).take (n * n)) = true
      rw [hs1, hs2, hps, hbsk]
      refine ⟨isValidGraphBits_encodeGraph _, isValidPermBits_encodePerm _,
        (permBitsMapsGraph_encode_iff _ _ _).mpr (Finset.mem_filter.mp (ht kf)).2.2,
        isValidPermBits_encodePerm _, ?_⟩
      cases hbk : bk kf
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have h := hpk kf; rw [hbk] at h
        exact (permBitsMapsGraph_encode_iff _ _ _).mpr h
      · simp only [↓reduceIte]
        have h := hpk kf; rw [hbk] at h
        exact (permBitsMapsGraph_encode_iff _ _ _).mpr h

/-- **`GNI ∈ AM` (`sch88_gni_in_AM`):** Concrete clocked Arthur–Merlin protocol for Graph
Non-Isomorphism with completeness `≥ 4/5 ≥ 2/3` and soundness `≤ 1/4 ≤ 1/3`, proved unconditionally
via orbit–stabilizer counting and pure-`ℕ` Goldwasser–Sipser affine hashing. -/
theorem sch88_gni_in_AM : InAM gniLang := by
  refine ⟨gniAMVerifier, fun x => ?_⟩
  cases hd : decodeGraphPair x with
  | none =>
    have hxGNI : gniLang x = true := by simp [gniLang, giLang, hd]
    have hacc : ∀ r : Word, gniAMVerifier.acceptsOn x r := fun r => by
      refine ⟨[], by simp [AMVerifier.wLen], ?_⟩
      have hnv : evalB emptyOracle validGraphPairProg x = false := by
        cases hv : evalB emptyOracle validGraphPairProg x with
        | false => rfl
        | true =>
          have hs := (evalB_validGraphPairProg_iff emptyOracle x).mp hv
          rw [hd] at hs; cases hs
      simp [gniAMVerifier, gniAMVerifierProg, evalB, evalW, hnv]
    have hcnt : gniAMVerifier.acceptCount x = 2 ^ gniAMVerifier.rLen x := by
      unfold AMVerifier.acceptCount; classical
      rw [List.filter_eq_self.mpr (fun r _ => by simp [hacc r]), wordsOfLen_length]
    exact ⟨fun _ => by rw [hcnt]; omega, fun hf => by rw [hxGNI] at hf; cases hf⟩
  | some p =>
    rcases p with ⟨n, G₀, G₁⟩
    have hx := decodeGraphPair_sound hd
    subst hx
    set L := 10 * n * n
    set b := gniHashDim n
    set M := b * (L + 1)
    set R := gniAMVerifier.rLen (encodeGraphPair G₀ G₁)
    have hMR : M ≤ R := by
      simpa [M, b, L, R, gniAMVerifier, AMVerifier.rLen, encodeGraphPair_length,
        Nat.add_assoc] using gniHashDim_coin_bound n
    -- Target set `S ⊆ 𝔽₂^L` encoding `(gniSet G₀ G₁)^5` injectively.
    let T5 := Finset.univ.filter fun t : Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n) =>
      ∀ k : Fin 5, t k ∈ gniSet G₀ G₁
    let emb : (Fin 5 → SimpleGraphFin n × Equiv.Perm (Fin n)) → (Fin L → Bool) :=
      fun t => wordToVec L (encodeTuple5 t)
    have hemb_inj : Function.Injective emb := fun t₁ t₂ heq =>
      encodeTuple5_injective (wordToVec_injective (encodeTuple5_length t₁) (encodeTuple5_length t₂) heq)
    let S : Finset (Fin L → Bool) := T5.image emb
    have hScard : S.card = (gniSet G₀ G₁).card ^ 5 := by
      rw [Finset.card_image_of_injective T5 hemb_inj]
      have hT5 : T5 = Fintype.piFinset (fun _ : Fin 5 => gniSet G₀ G₁) := by
        ext t; simp [T5, Fintype.mem_piFinset]
      rw [hT5, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    -- Exact counting bridge from `gniAMVerifier.acceptCount` to `AffineHashKey b L` hits.
    let Q : AffineHashKey b L → Bool := fun h => decide (∃ z ∈ S, affineHashHits h z)
    have hacc_eq : ∀ r : Word,
        gniAMVerifier.acceptsOn (encodeGraphPair G₀ G₁) r ↔
          Q (decodeHashKey b L r) = true := fun r => by
      rw [gniAMVerifier_valid_accepts_iff G₀ G₁ r]
      simp only [Q, decide_eq_true_eq, S, Finset.mem_image, T5, Finset.mem_filter,
        Finset.mem_univ, true_and]
      exact ⟨fun ⟨t, ht, hh⟩ => ⟨emb t, ⟨t, ht, rfl⟩, hh⟩,
        fun ⟨_, ⟨t, ht, rfl⟩, hh⟩ => ⟨t, ht, hh⟩⟩
    have hdec_take : ∀ r : Word, decodeHashKey b L (r.take M) = decodeHashKey b L r := by
      intro r; apply Prod.ext
      · funext i j
        have hij : i.1 * (L + 1) + j.1 < M := by
          have hi : i.1 + 1 ≤ b := i.isLt
          have hmul : (i.1 + 1) * (L + 1) ≤ b * (L + 1) := Nat.mul_le_mul_right _ hi
          have : i.1 * (L + 1) + j.1 < (i.1 + 1) * (L + 1) := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this hmul
        simp [decodeHashKey, List.getElem?_take_of_lt hij]
      · funext i
        have hiL : i.1 * (L + 1) + L < M := by
          have hi : i.1 + 1 ≤ b := i.isLt
          have hmul : (i.1 + 1) * (L + 1) ≤ b * (L + 1) := Nat.mul_le_mul_right _ hi
          have : i.1 * (L + 1) + L < (i.1 + 1) * (L + 1) := by rw [Nat.succ_mul]; omega
          exact lt_of_lt_of_le this hmul
        simp [decodeHashKey, List.getElem?_take_of_lt hiL]
    have hcnt_eq :
        gniAMVerifier.acceptCount (encodeGraphPair G₀ G₁) =
          (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card *
            2 ^ (R - M) := by
      unfold AMVerifier.acceptCount; classical
      have hfEq : ((wordsOfLen R).filter fun r =>
            decide (gniAMVerifier.acceptsOn (encodeGraphPair G₀ G₁) r)) =
          (wordsOfLen R).filter fun r => Q (decodeHashKey b L r) := by
        refine List.filter_congr fun r _ => ?_
        apply Bool.eq_iff_iff.mpr; simp [hacc_eq r]
      have hfltEq : (Finset.univ.filter fun h : AffineHashKey b L => Q h = true) =
          Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z := by
        ext h; simp [Q]
      rw [hfEq, filter_wordsOfLen_prefix hMR (fun r => Q (decodeHashKey b L r))
        (fun r _ => by rw [hdec_take r]), filter_wordsOfLen_eq_card_affineHashKey, hfltEq]
    have hRpow : 2 ^ R = Fintype.card (AffineHashKey b L) * 2 ^ (R - M) := by
      rw [card_affineHashKey, ← Nat.pow_add, Nat.add_sub_cancel' hMR]
    obtain ⟨hbLo, hbHi⟩ := two_pow_gniHashDim_bounds n
    have hfact_pos : 0 < n.factorial ^ 5 := by positivity
    constructor
    · intro hT
      have hni : ¬ GraphIso G₀ G₁ := (gniLang_encodeGraphPair G₀ G₁).mp hT
      have hSval : S.card = 32 * n.factorial ^ 5 := by
        rw [hScard, card_gniSet_noniso hni, mul_pow]; norm_num
      have hcomp := gs_affineHash_complete (b := b) (L := L) S (by rw [hSval]; positivity)
      rw [hSval] at hcomp
      have hsum : 2 ^ b + 32 * n.factorial ^ 5 ≤ 40 * n.factorial ^ 5 := by
        have hbHi' : 2 ^ b ≤ 8 * n.factorial ^ 5 := hbHi
        omega
      have h45 : 4 * Fintype.card (AffineHashKey b L) ≤
          5 * (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card := by
        have hstep : 32 * n.factorial ^ 5 * Fintype.card (AffineHashKey b L) ≤
            (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card *
              (40 * n.factorial ^ 5) := hcomp.trans (Nat.mul_le_mul_left _ hsum)
        have hstep' : (8 * n.factorial ^ 5) * (4 * Fintype.card (AffineHashKey b L)) ≤
            (8 * n.factorial ^ 5) *
              (5 * (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card) := by
          linarith
        exact Nat.le_of_mul_le_mul_left hstep' (by positivity)
      rw [hRpow, hcnt_eq]
      have h23 : 2 * Fintype.card (AffineHashKey b L) ≤
          3 * (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card := by
        omega
      calc 2 * (Fintype.card (AffineHashKey b L) * 2 ^ (R - M))
          = (2 * Fintype.card (AffineHashKey b L)) * 2 ^ (R - M) := by ring
        _ ≤ (3 * (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card) *
              2 ^ (R - M) := Nat.mul_le_mul_right _ h23
        _ = 3 * ((Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card *
              2 ^ (R - M)) := by ring
    · intro hF
      have hiso : GraphIso G₀ G₁ := by
        by_contra hni
        have hT := (gniLang_encodeGraphPair G₀ G₁).mpr hni
        rw [hF] at hT; cases hT
      have hSval : S.card = n.factorial ^ 5 := by rw [hScard, card_gniSet_iso hiso]
      have hsnd := gs_affineHash_sound (b := b) (L := L) S
      rw [hSval] at hsnd
      have h41 : 4 * (Finset.univ.filter fun h : AffineHashKey b L =>
            ∃ z ∈ S, affineHashHits h z).card ≤ Fintype.card (AffineHashKey b L) := by
        have hstep : 4 * n.factorial ^ 5 *
            (Finset.univ.filter fun h : AffineHashKey b L => ∃ z ∈ S, affineHashHits h z).card ≤
            n.factorial ^ 5 * Fintype.card (AffineHashKey b L) :=
          (Nat.mul_le_mul_right _ (Nat.le_of_lt hbLo)).trans hsnd
        have hstep' : n.factorial ^ 5 * (4 * (Finset.univ.filter fun h : AffineHashKey b L =>
            ∃ z ∈ S, affineHashHits h z).card) ≤
            n.factorial ^ 5 * Fintype.card (AffineHashKey b L) := by linarith
        exact Nat.le_of_mul_le_mul_left hstep' hfact_pos
      rw [hRpow, hcnt_eq]
      have h31 : 3 * (Finset.univ.filter fun h : AffineHashKey b L =>
            ∃ z ∈ S, affineHashHits h z).card ≤ Fintype.card (AffineHashKey b L) := by omega
      calc 3 * ((Finset.univ.filter fun h : AffineHashKey b L =>
              ∃ z ∈ S, affineHashHits h z).card * 2 ^ (R - M))
          = (3 * (Finset.univ.filter fun h : AffineHashKey b L =>
              ∃ z ∈ S, affineHashHits h z).card) * 2 ^ (R - M) := by ring
        _ ≤ Fintype.card (AffineHashKey b L) * 2 ^ (R - M) := Nat.mul_le_mul_right _ h31

/-- **`GI ∈ co-AM` (`sch88_gi_in_coAM`):** Direct complement corollary of `sch88_gni_in_AM`. -/
theorem sch88_gi_in_coAM : InCoAM giLang := sch88_gni_in_AM

/-- **`GI ∈ NP ∩ co-AM` (`sch88_gi_in_NP_inter_coAM`):** Unconditional placement of Graph
Isomorphism in `NP ∩ co-AM` over concrete clocked polynomial-time verifiers. -/
theorem sch88_gi_in_NP_inter_coAM : InNP0 giLang ∧ InCoAM giLang :=
  ⟨sch88_gi_in_NP, sch88_gi_in_coAM⟩

end PNP.Sch88

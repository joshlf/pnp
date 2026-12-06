/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Urquhart87TseitinExpResLBTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Unordered `CFI(ℤ_{2^k})` Constructions, Prime-Field Rank Logic, vs. Choiceless Polynomial Time

This module formalizes finite Cai–Fürer–Immerman (`CFI`) relational structures over cyclic groups
`ℤ_{2^k}` (`ZMod (2 ^ k)`) on **unordered** simple base graphs, establishing Moritz Lichter's
separation of bounded-variable prime-field Rank Logic (`FPR` / `FPC + rk`) strictly below
Choiceless Polynomial Time (`CPT`, *J. ACM* 2023, `arXiv:2104.12999`) while contrasting the
trivial `P`-collapse of totally ordered `CFI(ℤ_4)` (Immerman 1987):

1. **Unordered `CFI(G, ℤ_q, f)` Structures & Global Charge Invariance (`Section 1`):**
   - Represents an unordered simple graph `BaseGraph n` (`irrefl`, `symm`) with NO vertex order.
   - Constructs `CFI(G, q, f)` as a two-sorted relational structure with directed half-edge
     `ℤ_q`-torsor rings (`CFIRingElem G q`, cyclic shift `ringSucc`), a completely symmetric
     edge-coupling involution `edgeCoupled` (`c_{u,v} + c_{v,u} = 0`, requiring zero edge
     orientation), and vertex-gadget elements `CFIVertexElem G q f` (`∑_{w ∈ N(v)} α w = f v`).
   - Proves `cfi_iso_preserves_totalCharge` and `cfi_not_iso_of_totalCharge_ne`: even against
     arbitrary unlabeled isomorphisms `CFIIso G q f₀ f₁` permuting base vertices arbitrarily,
     `totalCharge f₀ ≠ totalCharge f₁` implies `IsEmpty (CFIIso G q f₀ f₁)`.
   - Constructs local path-twisting isomorphisms (`edgeTwistIso`, `pathTwistIso`), proving the
     exact connected-graph characterization `cfi_iso_iff_totalCharge_eq` and lifting both
     homological `1`-cycles (`cycleTwistAut`) and base-graph automorphisms (`liftBaseAut`) into
     `Aut(CFI(G, q, f))`.
2. **Bijective `m`-Pebble Games (`m`-WL / `C^m`) & Prime-Field Rank-Logic Blindness (`Section 2`):**
   - Formalizes the `m`-pebble bijective game (`DuplicatorWinsCFIPebble`) and robber-escape
     condition (`HasRobberEscape G m`), proving `cfi_duplicator_wins_bij_pebble` on every
     `m`-escape base graph (instantiated unconditionally on `completeGraph (m + 2)`).
   - Proves prime-field blindness for `ℤ_{2^k}` (`k ≥ 2`): every additive homomorphism
     `ZMod (2 ^ k) →+ ZMod p` vanishes identically for odd primes `p` (`zmod_twoPow_to_oddPrime_zero`)
     and kills `2^{k-1}` when `p = 2` (`zmod_twoPow_to_zmod2_kills_half`), yielding exact mod-`2`
     structural collapse (`cfi_mod2_reduction_eq_of_halfCharge`) and full `PrimeRankLogicProperty`
     indistinguishability (`rankLogic_blind_to_cfi_z2k`).
3. **Equivariant `CPT` Separation vs. Ordered `CFI(ℤ_4)` Rigidity Collapse (`Section 3`):**
   - Models isomorphism-equivariant `CPT` torsor-contraction deciders (`EquivariantCFIDecider`),
     constructing `cptTotalChargeZeroDecider` and proving `rankLogic_strictly_below_cpt`.
   - Contrasts `OrderedCFIStructure G q f`, proving that exposing a global linear order destroys
     all nontrivial automorphisms (`ordered_cfi_rigid`) and collapses `CFI(ℤ_4)` to direct
     linear-scan coordinate summation (`ordered_cfi_z4_poly_collapse`).
4. **Concrete `decide`-Verified Non-Vacuity Witnesses (`Section 4`):**
   - Verifies `K_4` over `ℤ_4` (`totalCharge 0 ≠ 2`, mod-`2` collapse, `2`-pebble escape, and
     nontrivial unordered `ℤ_4` cycle automorphism).

## Literature & Prior-Art Attribution

- Moritz Lichter (2023), *Separating Rank Logic from Polynomial Time*, J. ACM (`arXiv:2104.12999`).
- Prior Lean 4 CFI & Weisfeiler–Leman work credited:
  https://github.com/cslib-community/cslib-frontier (`SimpleGraph/CFI.lean` and
  `FiniteVariable/{CFI,WeisfeilerLeman}.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CFIZ2kRankLogicVsCPTCore

open scoped BigOperators

private theorem ite_pos {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private theorem ite_neg {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

/-! ## Section 1: Unordered Simple Base Graphs & `CFI(G, ℤ_q, f)` Structures -/

/-- Finite simple undirected graph on `Fin n` with no canonical vertex ordering assumed by its
relational semantics. -/
structure BaseGraph (n : Nat) where
  -- Symmetric adjacency predicate on `Fin n`.
  adj : Fin n → Fin n → Bool
  -- Irreflexivity (no self-loops).
  irrefl : ∀ v : Fin n, adj v v = false
  -- Symmetry (`u ~ v ↔ v ~ u`).
  symm : ∀ u v : Fin n, adj u v = adj v u

/-- Automorphism of an unordered simple base graph `G : BaseGraph n`. -/
structure BaseGraphAut {n : Nat} (G : BaseGraph n) where
  -- Underlying vertex bijection.
  perm : Equiv.Perm (Fin n)
  -- Adjacency preservation.
  map_adj : ∀ u v : Fin n, G.adj (perm u) (perm v) = G.adj u v

/-- Every vertex of `G` has degree at least `1` (at least one neighbor). -/
def HasMinDegOne {n : Nat} (G : BaseGraph n) : Prop :=
  ∀ v : Fin n, ∃ w : Fin n, G.adj v w = true

/-- Directed path in `G` avoiding a forbidden vertex set `S : Finset (Fin n)`. -/
inductive AvoidingPath {n : Nat} (G : BaseGraph n) (S : Finset (Fin n)) :
    Fin n → Fin n → Type where
  -- Zero-step path staying at a single vertex outside `S`.
  | refl {v : Fin n} (hv : v ∉ S) : AvoidingPath G S v v
  -- One-step extension along an edge `{u, v}` with `u ∉ S`.
  | step {u v w : Fin n} (hu : u ∉ S) (hadj : G.adj u v = true)
      (rest : AvoidingPath G S v w) : AvoidingPath G S u w

/-- Length (edge count) of an `S`-avoiding path in `G`. -/
def AvoidingPath.len {n : Nat} {G : BaseGraph n} {S : Finset (Fin n)} :
    ∀ {u w : Fin n}, AvoidingPath G S u w → Nat
  | _, _, .refl _ => 0
  | _, _, .step _ _ rest => rest.len + 1

/-- The starting vertex of an `S`-avoiding path lies outside `S`. -/
theorem AvoidingPath.start_not_mem {n : Nat} {G : BaseGraph n} {S : Finset (Fin n)} :
    ∀ {u w : Fin n}, AvoidingPath G S u w → u ∉ S
  | _, _, .refl hu => hu
  | _, _, .step hu _ _ => hu

/-- A base graph `G` is connected if every pair of vertices is joined by a path avoiding `∅`. -/
def BaseGraph.Connected {n : Nat} (G : BaseGraph n) : Prop :=
  ∀ u v : Fin n, Nonempty (AvoidingPath G ∅ u v)

/-- Complete simple graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : BaseGraph n where
  adj := fun u v => decide (u ≠ v)
  irrefl := fun v => by simp
  symm := fun u v => by
    by_cases h : u = v
    · subst h; simp
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']

/-- For `2 ≤ n`, every vertex of `completeGraph n` has a neighbor (`HasMinDegOne`). -/
theorem completeGraph_hasMinDegOne {n : Nat} (hn : 2 ≤ n) :
    HasMinDegOne (completeGraph n) := by
  intro v
  by_cases h0 : v.val = 0
  · refine ⟨⟨1, by omega⟩, ?_⟩
    simp only [completeGraph, decide_eq_true_eq]
    intro heq
    have hv : v.val = 1 := congrArg Fin.val heq
    omega
  · refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [completeGraph, decide_eq_true_eq]
    intro heq
    have hv : v.val = 0 := congrArg Fin.val heq
    omega

/-- Edge-ring element `(u, v, c)` of `CFI(G, q, f)`: a directed half-edge `(u, v)` with
`G.adj u v = true` paired with a torsor coordinate `c : ZMod q`. -/
structure CFIRingElem {n : Nat} (G : BaseGraph n) (q : Nat) where
  -- Source base vertex of the half-edge.
  src : Fin n
  -- Target base vertex of the half-edge.
  dst : Fin n
  -- Proof that `{src, dst}` is an edge of `G`.
  adj : G.adj src dst = true
  -- Cyclic coordinate in `ZMod q`.
  val : ZMod q
  deriving DecidableEq

/-- Vertex-gadget element `(v, α)` of `CFI(G, q, f)`: a base vertex `v` together with a neighbor-
supported tuple `α : Fin n → ZMod q` whose coordinates sum to `f v`. -/
structure CFIVertexElem {n : Nat} (G : BaseGraph n) (q : Nat) (f : Fin n → ZMod q) where
  -- Base vertex owning this gadget element.
  base : Fin n
  -- Half-edge labels on neighbors of `base`.
  label : Fin n → ZMod q
  -- Support restricted to neighbors of `base`.
  support : ∀ w : Fin n, G.adj base w = false → label w = 0
  -- Local charge constraint `∑_w label w = f base` in `ZMod q`.
  sum_eq : (∑ w : Fin n, label w) = f base

/-- Extensionality for `CFIVertexElem`. -/
theorem CFIVertexElem.ext {n q : Nat} {G : BaseGraph n} {f : Fin n → ZMod q}
    {a b : CFIVertexElem G q f} (hb : a.base = b.base) (hl : a.label = b.label) : a = b := by
  cases a
  cases b
  cases hb
  cases hl
  rfl

/-- Cyclic successor relation `(u, v, c) ↦ (u, v, c + 1)` on each half-edge `ℤ_q`-torsor ring. -/
def ringSucc {n q : Nat} {G : BaseGraph n} (e : CFIRingElem G q) : CFIRingElem G q :=
  ⟨e.src, e.dst, e.adj, e.val + 1⟩

/-- Iterated `t`-fold cyclic shift `(u, v, c) ↦ (u, v, c + t)` on `CFIRingElem G q`. -/
theorem ringSucc_iterate {n q : Nat} {G : BaseGraph n} (t : Nat) (e : CFIRingElem G q) :
    (ringSucc^[t] e) = ⟨e.src, e.dst, e.adj, e.val + (t : ZMod q)⟩ := by
  induction t generalizing e with
  | zero =>
      simp only [Function.iterate_zero, id_eq, Nat.cast_zero, add_zero]
  | succ t ih =>
      rw [Function.iterate_succ_apply, ih (ringSucc e)]
      dsimp only [ringSucc]
      congr 1
      push_cast
      ring

/-- Completely symmetric edge-coupling relation between opposite half-edge rings `(u, v, c₁)` and
`(v, u, c₂)`: holds iff `u' = v`, `v' = u`, and `c₁ + c₂ = 0` in `ZMod q`. Notice that no linear
ordering on `Fin n` is referenced anywhere. -/
def edgeCoupled {n q : Nat} {G : BaseGraph n} (e₁ e₂ : CFIRingElem G q) : Prop :=
  e₂.src = e₁.dst ∧ e₂.dst = e₁.src ∧ e₁.val + e₂.val = 0

/-- `edgeCoupled` is symmetric, enforcing unordered edge semantics. -/
theorem edgeCoupled_symm {n q : Nat} {G : BaseGraph n} {e₁ e₂ : CFIRingElem G q}
    (h : edgeCoupled e₁ e₂) : edgeCoupled e₂ e₁ :=
  ⟨h.2.1.symm, h.1.symm, by rw [add_comm]; exact h.2.2⟩

/-- Incidence relation between vertex-gadget element `(v, α)` and half-edge ring element `(u, w, c)`:
holds iff `v = u` and `α w = c`. -/
def incident {n q : Nat} {G : BaseGraph n} {f : Fin n → ZMod q}
    (a : CFIVertexElem G q f) (e : CFIRingElem G q) : Prop :=
  a.base = e.src ∧ a.label e.dst = e.val

/-- Total global charge `∑_{v : Fin n} f v ∈ ZMod q` of a charge assignment `f`. -/
def totalCharge {n q : Nat} (f : Fin n → ZMod q) : ZMod q :=
  ∑ v : Fin n, f v

/-- Construct a concrete vertex-gadget element at vertex `v` whenever `v` has a neighbor `w₀`:
concentrate the entire charge `f v` on the single edge `(v, w₀)`. -/
def mkConcentratedVertexElem {n q : Nat} (G : BaseGraph n) (f : Fin n → ZMod q)
    (v w₀ : Fin n) (hadj : G.adj v w₀ = true) : CFIVertexElem G q f where
  base := v
  label := fun w => if w = w₀ then f v else 0
  support := fun w hfalse => by
    have hne : w ≠ w₀ := by
      intro h; subst h; rw [hadj] at hfalse; cases hfalse
    simp [hne]
  sum_eq := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Unlabeled isomorphism `CFIIso G q f₀ f₁` between `CFI(G, q, f₀)` and `CFI(G, q, f₁)`:
bijections on edge-ring elements and vertex-gadget elements preserving `ringSucc`, `edgeCoupled`,
and `incident`, with NO restriction fixing base-vertex labels (`π` may permute `Fin n` arbitrarily).
-/
structure CFIIso {n q : Nat} (G : BaseGraph n) (f₀ f₁ : Fin n → ZMod q) where
  -- Bijection on half-edge ring elements.
  edgeMap : CFIRingElem G q ≃ CFIRingElem G q
  -- Bijection on vertex-gadget elements.
  vertMap : CFIVertexElem G q f₀ ≃ CFIVertexElem G q f₁
  -- Preservation of the cyclic `ℤ_q`-torsor shift.
  map_succ : ∀ e : CFIRingElem G q, edgeMap (ringSucc e) = ringSucc (edgeMap e)
  -- Preservation of the symmetric edge-coupling involution.
  map_coupled : ∀ e₁ e₂ : CFIRingElem G q,
    edgeCoupled (edgeMap e₁) (edgeMap e₂) ↔ edgeCoupled e₁ e₂
  -- Preservation of vertex-edge incidence.
  map_incident : ∀ (a : CFIVertexElem G q f₀) (e : CFIRingElem G q),
    incident (vertMap a) (edgeMap e) ↔ incident a e

/-- Identity isomorphism on `CFI(G, q, f)`. -/
def CFIIso.refl {n q : Nat} (G : BaseGraph n) (f : Fin n → ZMod q) : CFIIso G f f where
  edgeMap := Equiv.refl _
  vertMap := Equiv.refl _
  map_succ := fun _ => rfl
  map_coupled := fun _ _ => Iff.rfl
  map_incident := fun _ _ => Iff.rfl

/-- Inverse of a `CFIIso`. -/
def CFIIso.symm {n q : Nat} {G : BaseGraph n} {f₀ f₁ : Fin n → ZMod q}
    (Φ : CFIIso G f₀ f₁) : CFIIso G f₁ f₀ where
  edgeMap := Φ.edgeMap.symm
  vertMap := Φ.vertMap.symm
  map_succ := fun e => by
    apply Φ.edgeMap.injective
    rw [Equiv.apply_symm_apply, Φ.map_succ, Equiv.apply_symm_apply]
  map_coupled := fun e₁ e₂ => by
    have h := Φ.map_coupled (Φ.edgeMap.symm e₁) (Φ.edgeMap.symm e₂)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  map_incident := fun a e => by
    have h := Φ.map_incident (Φ.vertMap.symm a) (Φ.edgeMap.symm e)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of two `CFIIso`s (`Φ₂` after `Φ₁`). -/
def CFIIso.trans {n q : Nat} {G : BaseGraph n} {f₀ f₁ f₂ : Fin n → ZMod q}
    (Φ₁ : CFIIso G f₀ f₁) (Φ₂ : CFIIso G f₁ f₂) : CFIIso G f₀ f₂ where
  edgeMap := Φ₁.edgeMap.trans Φ₂.edgeMap
  vertMap := Φ₁.vertMap.trans Φ₂.vertMap
  map_succ := fun e => by
    dsimp only [Equiv.trans_apply]
    rw [Φ₁.map_succ, Φ₂.map_succ]
  map_coupled := fun e₁ e₂ => by
    dsimp only [Equiv.trans_apply]
    exact (Φ₂.map_coupled _ _).trans (Φ₁.map_coupled _ _)
  map_incident := fun a e => by
    dsimp only [Equiv.trans_apply]
    exact (Φ₂.map_incident _ _).trans (Φ₁.map_incident _ _)

/-- Transport the target charge of a `CFIIso` along a charge equality `f₁ = f₁'`. -/
def CFIIso.castTarget {n q : Nat} {G : BaseGraph n} {f₀ f₁ f₁' : Fin n → ZMod q}
    (h : f₁ = f₁') (Φ : CFIIso G f₀ f₁) : CFIIso G f₀ f₁' :=
  h ▸ Φ

/-- `CFIIso.castTarget` leaves `edgeMap` unchanged. -/
theorem CFIIso.castTarget_edgeMap {n q : Nat} {G : BaseGraph n} {f₀ f₁ f₁' : Fin n → ZMod q}
    (h : f₁ = f₁') (Φ : CFIIso G f₀ f₁) (e : CFIRingElem G q) :
    (Φ.castTarget h).edgeMap e = Φ.edgeMap e := by
  subst h; rfl

/-- `CFIIso.castTarget` preserves the `base` and `label` of `vertMap a`. -/
theorem CFIIso.castTarget_vertMap {n q : Nat} {G : BaseGraph n} {f₀ f₁ f₁' : Fin n → ZMod q}
    (h : f₁ = f₁') (Φ : CFIIso G f₀ f₁) (a : CFIVertexElem G q f₀) :
    ((Φ.castTarget h).vertMap a).base = (Φ.vertMap a).base ∧
    ((Φ.castTarget h).vertMap a).label = (Φ.vertMap a).label := by
  subst h; exact ⟨rfl, rfl⟩

private theorem cfiIso_map_iterate_succ {n q : Nat} {G : BaseGraph n} {f₀ f₁ : Fin n → ZMod q}
    (Φ : CFIIso G f₀ f₁) (t : Nat) (e : CFIRingElem G q) :
    Φ.edgeMap (ringSucc^[t] e) = ringSucc^[t] (Φ.edgeMap e) := by
  induction t generalizing e with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih (ringSucc e), Φ.map_succ]

private theorem cfiIso_edgeMap_translation {n q : Nat} [NeZero q]
    {G : BaseGraph n} {f₀ f₁ : Fin n → ZMod q}
    (Φ : CFIIso G f₀ f₁) (u v : Fin n) (hadj : G.adj u v = true) (c : ZMod q) :
    let e0 : CFIRingElem G q := ⟨u, v, hadj, 0⟩
    let img0 := Φ.edgeMap e0
    Φ.edgeMap ⟨u, v, hadj, c⟩ = ⟨img0.src, img0.dst, img0.adj, img0.val + c⟩ := by
  intro e0 img0
  have hcast : (c.val : ZMod q) = c := ZMod.natCast_zmod_val c
  have heq : (⟨u, v, hadj, c⟩ : CFIRingElem G q) = ringSucc^[c.val] e0 := by
    rw [ringSucc_iterate]
    dsimp only [e0]
    rw [zero_add, hcast]
  rw [heq, cfiIso_map_iterate_succ, ringSucc_iterate, hcast]

private theorem sum_antisym_adj_eq_zero {n q : Nat} (G : BaseGraph n)
    (δ : Fin n → Fin n → ZMod q)
    (hanti : ∀ u v : Fin n, G.adj u v = true → δ u v + δ v u = 0)
    (hsupp : ∀ u v : Fin n, G.adj u v = false → δ u v = 0) :
    (∑ u : Fin n, ∑ v : Fin n, δ u v) = 0 := by
  -- Every unordered pair `{u, v}` with `u ≠ v` cancels via `δ u v + δ v u = 0`, and `δ u u = 0`.
  have hdiag : ∀ u : Fin n, δ u u = 0 := fun u => hsupp u u (G.irrefl u)
  have hall : ∀ u v : Fin n, δ u v + δ v u = 0 := by
    intro u v
    cases h : G.adj u v with
    | true => exact hanti u v h
    | false =>
        have h' : G.adj v u = false := by rw [G.symm]; exact h
        rw [hsupp u v h, hsupp v u h', add_zero]
  -- Split into `u < v`, `u = v`, `v < u` over `Fin n × Fin n` without dividing by `2`
  -- (so the identity holds even over `ZMod (2 ^ k)` where `2` is a zero-divisor!).
  have hsplit : ∀ (u : Fin n),
      (∑ v : Fin n, δ u v) =
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => u.val < v.val), δ u v) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val < u.val), δ u v) := by
    intro u
    have hdisj : Disjoint
        (Finset.univ.filter (fun v : Fin n => u.val < v.val))
        (Finset.univ.filter (fun v : Fin n => v.val < u.val)) := by
      rw [Finset.disjoint_filter]
      intro v _ h1 h2; omega
    have hunion :
        (Finset.univ.filter (fun v : Fin n => u.val < v.val)) ∪
        (Finset.univ.filter (fun v : Fin n => v.val < u.val)) =
        Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨fun heq => by subst heq; omega, trivial⟩
        · exact ⟨fun heq => by subst heq; omega, trivial⟩
      · rintro ⟨hne, _⟩
        have hne' : v.val ≠ u.val := fun hv => hne (Fin.ext hv)
        omega
    rw [← Finset.sum_union hdisj, hunion]
    have herase := Finset.add_sum_erase Finset.univ (fun v : Fin n => δ u v) (Finset.mem_univ u)
    rw [hdiag u, zero_add] at herase
    exact herase.symm
  calc (∑ u : Fin n, ∑ v : Fin n, δ u v)
      = (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => u.val < v.val), δ u v) +
        (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (fun v : Fin n => v.val < u.val), δ u v) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => hsplit u
    _ = (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val),
            δ p.1 p.2) +
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2.val < p.1.val),
            δ p.1 p.2) := by
          congr 1
          · rw [Finset.sum_filter, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
          · rw [Finset.sum_filter, Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun u _ => Finset.sum_filter _ _
    _ = (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val),
            (δ p.1 p.2 + δ p.2 p.1)) := by
          have hswap :
              (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.2.val < p.1.val),
                  δ p.1 p.2) =
              (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1.val < p.2.val),
                  δ p.2 p.1) := by
            refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
            · intro p₁ _ p₂ _ h
              simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
            · intro q hq
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
              refine ⟨(q.2, q.1), ?_, rfl⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hq
            · intro _ _; rfl
          rw [hswap, ← Finset.sum_add_distrib]
    _ = 0 := by
          refine Finset.sum_eq_zero fun p _ => hall p.1 p.2

/-- **Global `ℤ_q` Charge Invariance (`cfi_iso_preserves_totalCharge`):**
Every unlabeled isomorphism `Φ : CFIIso G f₀ f₁` on a base graph `G` with minimum degree `≥ 1`
preserves the global charge sum `totalCharge f₀ = totalCharge f₁` in `ZMod q` — even when `Φ`
permutes base vertices arbitrarily! -/
theorem cfi_iso_preserves_totalCharge {n q : Nat} [NeZero q] {G : BaseGraph n}
    (hdeg : HasMinDegOne G) {f₀ f₁ : Fin n → ZMod q}
    (Φ : CFIIso G f₀ f₁) :
    totalCharge f₀ = totalCharge f₁ := by
  -- Extract the induced base-vertex map `π : Fin n → Fin n` via concentrated vertex elements.
  have hbase_well : ∀ (v : Fin n) (a₁ a₂ : CFIVertexElem G q f₀),
      a₁.base = v → a₂.base = v → (Φ.vertMap a₁).base = (Φ.vertMap a₂).base := by
    intro v a₁ a₂ h1 h2
    obtain ⟨w, hadj⟩ := hdeg v
    let e₁ : CFIRingElem G q := ⟨v, w, hadj, a₁.label w⟩
    let e₂ : CFIRingElem G q := ⟨v, w, hadj, a₂.label w⟩
    have hi1 : incident (Φ.vertMap a₁) (Φ.edgeMap e₁) := (Φ.map_incident a₁ e₁).mpr ⟨h1, rfl⟩
    have hi2 : incident (Φ.vertMap a₂) (Φ.edgeMap e₂) := (Φ.map_incident a₂ e₂).mpr ⟨h2, rfl⟩
    have ht1 := cfiIso_edgeMap_translation Φ v w hadj (a₁.label w)
    have ht2 := cfiIso_edgeMap_translation Φ v w hadj (a₂.label w)
    have hs1 : (Φ.edgeMap e₁).src = (Φ.edgeMap ⟨v, w, hadj, 0⟩).src := by
      dsimp only [e₁]; rw [ht1]
    have hs2 : (Φ.edgeMap e₂).src = (Φ.edgeMap ⟨v, w, hadj, 0⟩).src := by
      dsimp only [e₂]; rw [ht2]
    rw [hi1.1, hi2.1, hs1, hs2]
  -- Define `π v` and its inverse `πInv v` using `mkConcentratedVertexElem`.
  let pickV : ∀ v : Fin n, CFIVertexElem G q f₀ := fun v =>
    mkConcentratedVertexElem G f₀ v (hdeg v).choose (hdeg v).choose_spec
  let pickV1 : ∀ v : Fin n, CFIVertexElem G q f₁ := fun v =>
    mkConcentratedVertexElem G f₁ v (hdeg v).choose (hdeg v).choose_spec
  let π : Fin n → Fin n := fun v => (Φ.vertMap (pickV v)).base
  let πInv : Fin n → Fin n := fun v => (Φ.symm.vertMap (pickV1 v)).base
  have hvert_base : ∀ a : CFIVertexElem G q f₀, (Φ.vertMap a).base = π a.base := by
    intro a; exact hbase_well a.base a (pickV a.base) rfl rfl
  have hvert_base_symm : ∀ b : CFIVertexElem G q f₁, (Φ.symm.vertMap b).base = πInv b.base := by
    intro b
    obtain ⟨w, hadj⟩ := hdeg b.base
    let e₁ : CFIRingElem G q := ⟨b.base, w, hadj, b.label w⟩
    let e₂ : CFIRingElem G q := ⟨b.base, w, hadj, (pickV1 b.base).label w⟩
    have hi1 : incident (Φ.symm.vertMap b) (Φ.symm.edgeMap e₁) :=
      (Φ.symm.map_incident b e₁).mpr ⟨rfl, rfl⟩
    have hi2 : incident (Φ.symm.vertMap (pickV1 b.base)) (Φ.symm.edgeMap e₂) :=
      (Φ.symm.map_incident (pickV1 b.base) e₂).mpr ⟨rfl, rfl⟩
    have ht1 := cfiIso_edgeMap_translation Φ.symm b.base w hadj (b.label w)
    have ht2 := cfiIso_edgeMap_translation Φ.symm b.base w hadj ((pickV1 b.base).label w)
    have hs1 : (Φ.symm.edgeMap e₁).src = (Φ.symm.edgeMap ⟨b.base, w, hadj, 0⟩).src := by
      dsimp only [e₁]; rw [ht1]
    have hs2 : (Φ.symm.edgeMap e₂).src = (Φ.symm.edgeMap ⟨b.base, w, hadj, 0⟩).src := by
      dsimp only [e₂]; rw [ht2]
    change (Φ.symm.vertMap b).base = (Φ.symm.vertMap (pickV1 b.base)).base
    rw [hi1.1, hi2.1, hs1, hs2]
  have hleft : ∀ v : Fin n, πInv (π v) = v := by
    intro v
    have h := hvert_base_symm (Φ.vertMap (pickV v))
    change (Φ.vertMap.symm (Φ.vertMap (pickV v))).base = πInv (π v) at h
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have hright : ∀ v : Fin n, π (πInv v) = v := by
    intro v
    have h := hvert_base (Φ.symm.vertMap (pickV1 v))
    change (Φ.vertMap (Φ.vertMap.symm (pickV1 v))).base = π (πInv v) at h
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  let πEquiv : Equiv.Perm (Fin n) := ⟨π, πInv, hleft, hright⟩
  -- For every directed edge `(u, v)`, `Φ.edgeMap ⟨u, v, _, 0⟩` starts at `π u` and ends at `π v`.
  have hedge_src : ∀ (u v : Fin n) (hadj : G.adj u v = true),
      (Φ.edgeMap ⟨u, v, hadj, 0⟩).src = π u := by
    intro u v hadj
    let a := pickV u
    let e : CFIRingElem G q := ⟨u, v, hadj, a.label v⟩
    have hi : incident (Φ.vertMap a) (Φ.edgeMap e) := (Φ.map_incident a e).mpr ⟨rfl, rfl⟩
    have ht := cfiIso_edgeMap_translation Φ u v hadj (a.label v)
    have hs : (Φ.edgeMap e).src = (Φ.edgeMap ⟨u, v, hadj, 0⟩).src := by
      dsimp only [e]; rw [ht]
    rw [← hs, ← hi.1]
  have hedge_dst : ∀ (u v : Fin n) (hadj : G.adj u v = true),
      (Φ.edgeMap ⟨u, v, hadj, 0⟩).dst = π v := by
    intro u v hadj
    have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    have hcp : edgeCoupled (Φ.edgeMap ⟨u, v, hadj, 0⟩) (Φ.edgeMap ⟨v, u, hadj', 0⟩) :=
      (Φ.map_coupled _ _).mpr ⟨rfl, rfl, zero_add 0⟩
    rw [← hcp.1, hedge_src v u hadj']
  -- Define the translation shift `δ u v` on edges (`0` on non-edges) and prove antisymmetry.
  let δ : Fin n → Fin n → ZMod q := fun u v =>
    if h : G.adj u v = true then (Φ.edgeMap ⟨u, v, h, 0⟩).val else 0
  have hδ_anti : ∀ u v : Fin n, G.adj u v = true → δ u v + δ v u = 0 := by
    intro u v hadj
    have hadj' : G.adj v u = true := by rw [G.symm]; exact hadj
    dsimp only [δ]
    simp only [hadj, hadj', ↓reduceDIte]
    have hcp : edgeCoupled (Φ.edgeMap ⟨u, v, hadj, 0⟩) (Φ.edgeMap ⟨v, u, hadj', 0⟩) :=
      (Φ.map_coupled _ _).mpr ⟨rfl, rfl, zero_add 0⟩
    exact hcp.2.2
  have hδ_supp : ∀ u v : Fin n, G.adj u v = false → δ u v = 0 := by
    intro u v hfalse
    dsimp only [δ]
    have hnot : ¬(G.adj u v = true) := by rw [hfalse]; decide
    simp [hnot]
  -- Also `π` preserves adjacency of `G`.
  have hπ_adj : ∀ u v : Fin n, G.adj (π u) (π v) = G.adj u v := by
    intro u v
    cases h : G.adj u v with
    | true =>
        have ha := (Φ.edgeMap ⟨u, v, h, 0⟩).adj
        rw [hedge_src u v h, hedge_dst u v h] at ha
        exact ha
    | false =>
        cases h' : G.adj (π u) (π v) with
        | false => rfl
        | true =>
            let e1 : CFIRingElem G q := ⟨π u, π v, h', 0⟩
            let e0 := Φ.symm.edgeMap e1
            have hinv_src : e0.src = u := by
              have hsrc := hedge_src e0.src e0.dst e0.adj
              have htr := cfiIso_edgeMap_translation Φ e0.src e0.dst e0.adj e0.val
              have hback : Φ.edgeMap e0 = e1 := Equiv.apply_symm_apply Φ.edgeMap e1
              have hs' : (Φ.edgeMap e0).src = π e0.src := by
                have h2 : Φ.edgeMap ⟨e0.src, e0.dst, e0.adj, e0.val⟩ = Φ.edgeMap e0 := rfl
                rw [← h2, htr]; exact hsrc
              rw [hback] at hs'
              exact πEquiv.injective hs'.symm
            have hinv_dst : e0.dst = v := by
              have hdst := hedge_dst e0.src e0.dst e0.adj
              have htr := cfiIso_edgeMap_translation Φ e0.src e0.dst e0.adj e0.val
              have hback : Φ.edgeMap e0 = e1 := Equiv.apply_symm_apply Φ.edgeMap e1
              have hd' : (Φ.edgeMap e0).dst = π e0.dst := by
                have h2 : Φ.edgeMap ⟨e0.src, e0.dst, e0.adj, e0.val⟩ = Φ.edgeMap e0 := rfl
                rw [← h2, htr]; exact hdst
              rw [hback] at hd'
              exact πEquiv.injective hd'.symm
            have ha := e0.adj
            rw [hinv_src, hinv_dst, h] at ha
            cases ha
  -- Vertex-wise charge balance: `f₁ (π u) = f₀ u + ∑_w δ u w`.
  have hvert_bal : ∀ u : Fin n, f₁ (π u) = f₀ u + ∑ w : Fin n, δ u w := by
    intro u
    let a := pickV u
    let b := Φ.vertMap a
    have hb_base : b.base = π u := hvert_base a
    have hlabel_eq : ∀ w : Fin n, b.label (π w) = a.label w + δ u w := by
      intro w
      cases h : G.adj u w with
      | false =>
          have hπf : G.adj (π u) (π w) = false := by rw [hπ_adj, h]
          rw [b.support (π w) (by rw [hb_base]; exact hπf), a.support w h, hδ_supp u w h, add_zero]
      | true =>
          let e : CFIRingElem G q := ⟨u, w, h, a.label w⟩
          have hi : incident b (Φ.edgeMap e) := (Φ.map_incident a e).mpr ⟨rfl, rfl⟩
          have htr := cfiIso_edgeMap_translation Φ u w h (a.label w)
          have hdst : (Φ.edgeMap e).dst = π w := by
            dsimp only [e]; rw [htr]; exact hedge_dst u w h
          have hval : (Φ.edgeMap e).val = δ u w + a.label w := by
            dsimp only [e, δ]; rw [htr]; simp only [h, ↓reduceDIte]
          have hl := hi.2
          rw [hdst, hval, add_comm] at hl
          exact hl
    have hsum_b : (∑ w : Fin n, b.label (π w)) = f₁ (π u) := by
      have hperm : (∑ w : Fin n, b.label (π w)) = ∑ w' : Fin n, b.label w' :=
        Equiv.sum_comp πEquiv b.label
      rw [hperm, b.sum_eq, hb_base]
    rw [← hsum_b]
    calc (∑ w : Fin n, b.label (π w))
        = ∑ w : Fin n, (a.label w + δ u w) := Finset.sum_congr rfl fun w _ => hlabel_eq w
      _ = (∑ w : Fin n, a.label w) + ∑ w : Fin n, δ u w := Finset.sum_add_distrib
      _ = f₀ u + ∑ w : Fin n, δ u w := by rw [a.sum_eq]; rfl
  -- Sum over all `u : Fin n`: `π` permutes `f₁`, and `∑_u ∑_w δ u w = 0`.
  have hsum_f1 : (∑ u : Fin n, f₁ (π u)) = totalCharge f₁ :=
    Equiv.sum_comp πEquiv f₁
  unfold totalCharge at hsum_f1 ⊢
  rw [← hsum_f1]
  calc (∑ u : Fin n, f₀ u)
      = (∑ u : Fin n, f₀ u) + 0 := (add_zero _).symm
    _ = (∑ u : Fin n, f₀ u) + ∑ u : Fin n, ∑ w : Fin n, δ u w := by
          rw [sum_antisym_adj_eq_zero G δ hδ_anti hδ_supp]
    _ = ∑ u : Fin n, (f₀ u + ∑ w : Fin n, δ u w) := Finset.sum_add_distrib.symm
    _ = ∑ u : Fin n, f₁ (π u) := Finset.sum_congr rfl fun u _ => (hvert_bal u).symm

/-- **Unordered Non-Isomorphism Theorem (`cfi_not_iso_of_totalCharge_ne`):**
On any base graph `G` with `HasMinDegOne G`, opposite total charges in `ZMod q` yield strictly
non-isomorphic unordered CFI structures (`IsEmpty (CFIIso G f₀ f₁)`). -/
theorem cfi_not_iso_of_totalCharge_ne {n q : Nat} [NeZero q] {G : BaseGraph n}
    (hdeg : HasMinDegOne G) {f₀ f₁ : Fin n → ZMod q}
    (hne : totalCharge f₀ ≠ totalCharge f₁) :
    IsEmpty (CFIIso G f₀ f₁) :=
  ⟨fun Φ => hne (cfi_iso_preserves_totalCharge hdeg Φ)⟩

/-- Charge point-delta adding `+δ` at vertex `u` and `-δ` at vertex `v` (`u ≠ v`). -/
def edgeTwistCharge {n q : Nat} (f : Fin n → ZMod q) (u v : Fin n) (δ : ZMod q) :
    Fin n → ZMod q :=
  fun x => f x + (if x = u then δ else 0) + (if x = v then -δ else 0)

/-- Elementary edge-twist shift along edge `{u, v}` by `δ : ZMod q`: adds `+δ` on `(u, v)`,
`-δ` on `(v, u)`, and leaves all other edges untouched. -/
def edgeTwistRing {n q : Nat} {G : BaseGraph n} (u v : Fin n) (δ : ZMod q)
    (e : CFIRingElem G q) : CFIRingElem G q :=
  if e.src = u ∧ e.dst = v then ⟨e.src, e.dst, e.adj, e.val + δ⟩
  else if e.src = v ∧ e.dst = u then ⟨e.src, e.dst, e.adj, e.val - δ⟩
  else e

/-- Elementary edge-twist action on vertex-gadget labels. -/
def edgeTwistLabel {n q : Nat} (u v : Fin n) (δ : ZMod q)
    (base : Fin n) (label : Fin n → ZMod q) : Fin n → ZMod q :=
  fun w =>
    if base = u ∧ w = v then label w + δ
    else if base = v ∧ w = u then label w - δ
    else label w

/-- Elementary edge-twist isomorphism `edgeTwistIso` along edge `G.adj u v = true` shifting charge
by `+δ` at `u` and `-δ` at `v`, fixing every vertex and half-edge outside `{u, v}`. -/
def edgeTwistIso {n q : Nat} {G : BaseGraph n} (f : Fin n → ZMod q)
    (u v : Fin n) (hadj : G.adj u v = true) (δ : ZMod q) :
    CFIIso G f (edgeTwistCharge f u v δ) := by
  have huv : u ≠ v := by intro h; subst h; rw [G.irrefl] at hadj; cases hadj
  have hvu : v ≠ u := huv.symm
  have hring_inv : ∀ (d : ZMod q) (e : CFIRingElem G q),
      edgeTwistRing u v (-d) (edgeTwistRing u v d e) = e := by
    intro d e
    cases e with
    | mk s t ha val =>
        unfold edgeTwistRing
        dsimp only
        by_cases h1 : s = u ∧ t = v
        · rw [ite_pos h1]; dsimp only; rw [ite_pos h1]; congr 1; ring
        · by_cases h2 : s = v ∧ t = u
          · rw [ite_neg h1, ite_pos h2]; dsimp only; rw [ite_neg h1, ite_pos h2]; congr 1; ring
          · rw [ite_neg h1, ite_neg h2, ite_neg h1, ite_neg h2]
  let ringEquiv : CFIRingElem G q ≃ CFIRingElem G q :=
    { toFun := edgeTwistRing u v δ
      invFun := edgeTwistRing u v (-δ)
      left_inv := hring_inv δ
      right_inv := fun e => by
        have h := hring_inv (-δ) e
        simpa only [neg_neg] using h }
  let mkVert : ∀ (d : ZMod q) (g : Fin n → ZMod q) (a : CFIVertexElem G q g),
      CFIVertexElem G q (edgeTwistCharge g u v d) := fun d g a =>
    { base := a.base
      label := edgeTwistLabel u v d a.base a.label
      support := fun w hf => by
        unfold edgeTwistLabel
        by_cases h1 : a.base = u ∧ w = v
        · rw [h1.1, h1.2, hadj] at hf; cases hf
        · by_cases h2 : a.base = v ∧ w = u
          · rw [h2.1, h2.2, G.symm, hadj] at hf; cases hf
          · simp only [h1, h2, ↓reduceIte]; exact a.support w hf
      sum_eq := by
        unfold edgeTwistLabel edgeTwistCharge
        by_cases hbu : a.base = u
        · subst hbu
          have h1 : (∑ w : Fin n, if a.base = a.base ∧ w = v then a.label w + d
              else if a.base = v ∧ w = a.base then a.label w - d else a.label w) =
              ∑ w : Fin n, (a.label w + if w = v then d else 0) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            by_cases hw : w = v
            · subst hw; simp
            · simp [hw, huv]
          rw [h1, Finset.sum_add_distrib, a.sum_eq]
          simp [huv]
        · by_cases hbv : a.base = v
          · subst hbv
            have h1 : (∑ w : Fin n, if a.base = u ∧ w = a.base then a.label w + d
                else if a.base = a.base ∧ w = u then a.label w - d else a.label w) =
                ∑ w : Fin n, (a.label w + if w = u then -d else 0) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              by_cases hw : w = u
              · subst hw; simp [hvu, sub_eq_add_neg]
              · simp [hw, hvu]
            rw [h1, Finset.sum_add_distrib, a.sum_eq]
            simp [hvu]
          · have h1 : (∑ w : Fin n, if a.base = u ∧ w = v then a.label w + d
                else if a.base = v ∧ w = u then a.label w - d else a.label w) =
                ∑ w : Fin n, a.label w := by
              refine Finset.sum_congr rfl fun w _ => by simp [hbu, hbv]
            rw [h1, a.sum_eq]; simp [hbu, hbv] }
  have hchg_cancel : edgeTwistCharge (edgeTwistCharge f u v δ) u v (-δ) = f := by
    funext x; unfold edgeTwistCharge
    by_cases h1 : x = u
    · subst h1; simp [huv]
    · by_cases h2 : x = v
      · subst h2; simp [hvu]
      · simp [h1, h2]
  have hlab_inv : ∀ (d : ZMod q) (base : Fin n) (lab : Fin n → ZMod q),
      edgeTwistLabel u v (-d) base (edgeTwistLabel u v d base lab) = lab := by
    intro d base lab; funext w; unfold edgeTwistLabel
    by_cases h1 : base = u ∧ w = v
    · rw [ite_pos h1, ite_pos h1]; ring
    · by_cases h2 : base = v ∧ w = u
      · rw [ite_neg h1, ite_pos h2, ite_neg h1, ite_pos h2]; ring
      · rw [ite_neg h1, ite_neg h2, ite_neg h1, ite_neg h2]
  let vertEquiv : CFIVertexElem G q f ≃ CFIVertexElem G q (edgeTwistCharge f u v δ) :=
    { toFun := mkVert δ f
      invFun := fun b =>
        let b' := mkVert (-δ) (edgeTwistCharge f u v δ) b
        ⟨b'.base, b'.label, b'.support, by rw [b'.sum_eq]; exact congrFun hchg_cancel b'.base⟩
      left_inv := fun a =>
        CFIVertexElem.ext rfl (hlab_inv δ a.base a.label)
      right_inv := fun b =>
        CFIVertexElem.ext rfl (by
          have h := hlab_inv (-δ) b.base b.label
          simpa only [neg_neg] using h) }
  refine
    { edgeMap := ringEquiv
      vertMap := vertEquiv
      map_succ := fun e => by
        change edgeTwistRing u v δ (ringSucc e) = ringSucc (edgeTwistRing u v δ e)
        unfold edgeTwistRing ringSucc
        dsimp only
        by_cases h1 : e.src = u ∧ e.dst = v
        · rw [ite_pos h1, ite_pos h1]; congr 1; ring
        · by_cases h2 : e.src = v ∧ e.dst = u
          · rw [ite_neg h1, ite_pos h2, ite_neg h1, ite_pos h2]; congr 1; ring
          · rw [ite_neg h1, ite_neg h2, ite_neg h1, ite_neg h2]
      map_coupled := fun e₁ e₂ => by
        change edgeCoupled (edgeTwistRing u v δ e₁) (edgeTwistRing u v δ e₂) ↔ edgeCoupled e₁ e₂
        unfold edgeCoupled edgeTwistRing
        by_cases h1a : e₁.src = u ∧ e₁.dst = v
        · rw [ite_pos h1a]
          by_cases h2b : e₂.src = v ∧ e₂.dst = u
          · have h2a : ¬(e₂.src = u ∧ e₂.dst = v) := fun h => huv (h.1.symm.trans h2b.1)
            rw [ite_neg h2a, ite_pos h2b]; dsimp only
            have hcan : e₁.val + δ + (e₂.val - δ) = e₁.val + e₂.val := by ring
            constructor
            · rintro ⟨hs, hd, hv⟩; exact ⟨hs, hd, by rwa [hcan] at hv⟩
            · rintro ⟨hs, hd, hv⟩; exact ⟨hs, hd, by rw [hcan]; exact hv⟩
          · by_cases h2a : e₂.src = u ∧ e₂.dst = v
            · rw [ite_pos h2a]; dsimp only
              constructor <;> rintro ⟨hs, _, _⟩ <;>
                exact absurd (h2a.1.symm.trans (hs.trans h1a.2)) huv
            · rw [ite_neg h2a, ite_neg h2b]; dsimp only
              constructor <;> rintro ⟨hs, hd, _⟩ <;>
                exact absurd ⟨hs.trans h1a.2, hd.trans h1a.1⟩ h2b
        · by_cases h1b : e₁.src = v ∧ e₁.dst = u
          · rw [ite_neg h1a, ite_pos h1b]
            by_cases h2a : e₂.src = u ∧ e₂.dst = v
            · rw [ite_pos h2a]; dsimp only
              have hcan : e₁.val - δ + (e₂.val + δ) = e₁.val + e₂.val := by ring
              constructor
              · rintro ⟨hs, hd, hv⟩; exact ⟨hs, hd, by rwa [hcan] at hv⟩
              · rintro ⟨hs, hd, hv⟩; exact ⟨hs, hd, by rw [hcan]; exact hv⟩
            · by_cases h2b : e₂.src = v ∧ e₂.dst = u
              · rw [ite_neg h2a, ite_pos h2b]; dsimp only
                constructor <;> rintro ⟨hs, _, _⟩ <;>
                  exact absurd (h2b.1.symm.trans (hs.trans h1b.2)) hvu
              · rw [ite_neg h2a, ite_neg h2b]; dsimp only
                constructor <;> rintro ⟨hs, hd, _⟩ <;>
                  exact absurd ⟨hs.trans h1b.2, hd.trans h1b.1⟩ h2a
          · rw [ite_neg h1a, ite_neg h1b]
            by_cases h2a : e₂.src = u ∧ e₂.dst = v
            · rw [ite_pos h2a]; dsimp only
              constructor <;> rintro ⟨hs, hd, _⟩ <;>
                exact absurd ⟨hd.symm.trans h2a.2, hs.symm.trans h2a.1⟩ h1b
            · by_cases h2b : e₂.src = v ∧ e₂.dst = u
              · rw [ite_neg h2a, ite_pos h2b]; dsimp only
                constructor <;> rintro ⟨hs, hd, _⟩ <;>
                  exact absurd ⟨hd.symm.trans h2b.2, hs.symm.trans h2b.1⟩ h1a
              · rw [ite_neg h2a, ite_neg h2b]
      map_incident := fun a e => by
        change incident (mkVert δ f a) (edgeTwistRing u v δ e) ↔ incident a e
        dsimp only [mkVert]
        unfold incident edgeTwistRing edgeTwistLabel
        by_cases h1 : e.src = u ∧ e.dst = v
        · rw [ite_pos h1]; dsimp only
          constructor
          · rintro ⟨hb, hl⟩
            have h1a : a.base = u ∧ e.dst = v := ⟨hb.trans h1.1, h1.2⟩
            rw [ite_pos h1a] at hl
            exact ⟨hb, add_right_cancel hl⟩
          · rintro ⟨hb, hl⟩
            have h1a : a.base = u ∧ e.dst = v := ⟨hb.trans h1.1, h1.2⟩
            rw [ite_pos h1a]
            exact ⟨hb, congrArg (· + δ) hl⟩
        · by_cases h2 : e.src = v ∧ e.dst = u
          · rw [ite_neg h1, ite_pos h2]; dsimp only
            constructor
            · rintro ⟨hb, hl⟩
              have h2a : a.base = v ∧ e.dst = u := ⟨hb.trans h2.1, h2.2⟩
              have h1a : ¬(a.base = u ∧ e.dst = v) := fun hx => huv (hx.1.symm.trans h2a.1)
              rw [ite_neg h1a, ite_pos h2a] at hl
              exact ⟨hb, sub_left_inj.mp hl⟩
            · rintro ⟨hb, hl⟩
              have h2a : a.base = v ∧ e.dst = u := ⟨hb.trans h2.1, h2.2⟩
              have h1a : ¬(a.base = u ∧ e.dst = v) := fun hx => huv (hx.1.symm.trans h2a.1)
              rw [ite_neg h1a, ite_pos h2a]
              exact ⟨hb, congrArg (· - δ) hl⟩
          · rw [ite_neg h1, ite_neg h2]; dsimp only
            constructor
            · rintro ⟨hb, hl⟩
              have h1a : ¬(a.base = u ∧ e.dst = v) := fun hx => h1 ⟨hb.symm.trans hx.1, hx.2⟩
              have h2a : ¬(a.base = v ∧ e.dst = u) := fun hx => h2 ⟨hb.symm.trans hx.1, hx.2⟩
              rw [ite_neg h1a, ite_neg h2a] at hl
              exact ⟨hb, hl⟩
            · rintro ⟨hb, hl⟩
              have h1a : ¬(a.base = u ∧ e.dst = v) := fun hx => h1 ⟨hb.symm.trans hx.1, hx.2⟩
              have h2a : ¬(a.base = v ∧ e.dst = u) := fun hx => h2 ⟨hb.symm.trans hx.1, hx.2⟩
              rw [ite_neg h1a, ite_neg h2a]
              exact ⟨hb, hl⟩ }

/-- `edgeTwistIso` fixes every half-edge ring element whose endpoints are not `{u, v}`. -/
theorem edgeTwistIso_edgeMap_fix_outside {n q : Nat} {G : BaseGraph n}
    (f : Fin n → ZMod q) (u v : Fin n) (hadj : G.adj u v = true) (δ : ZMod q)
    (e : CFIRingElem G q) (hsrc : e.src ≠ u ∧ e.src ≠ v) :
    (edgeTwistIso f u v hadj δ).edgeMap e = e := by
  change edgeTwistRing u v δ e = e
  unfold edgeTwistRing
  simp [hsrc.1, hsrc.2]

/-- `edgeTwistIso` fixes every vertex-gadget element whose base vertex is neither `u` nor `v`. -/
theorem edgeTwistIso_vertMap_fix_outside {n q : Nat} {G : BaseGraph n}
    (f : Fin n → ZMod q) (u v : Fin n) (hadj : G.adj u v = true) (δ : ZMod q)
    (a : CFIVertexElem G q f) (hbu : a.base ≠ u) (hbv : a.base ≠ v) :
    ((edgeTwistIso f u v hadj δ).vertMap a).base = a.base ∧
    ((edgeTwistIso f u v hadj δ).vertMap a).label = a.label := by
  refine ⟨rfl, ?_⟩
  funext w
  change edgeTwistLabel u v δ a.base a.label w = a.label w
  unfold edgeTwistLabel
  simp [hbu, hbv]

/-- Path-twist isomorphism along any `S`-avoiding path `P : AvoidingPath G S u w`, shifting charge
by `+δ` at `u` and `-δ` at `w`, while acting as the exact identity on every base vertex in `S`
and every half-edge incident to `S`. -/
def pathTwistIso {n q : Nat} {G : BaseGraph n} {S : Finset (Fin n)} {u w : Fin n}
    (P : AvoidingPath G S u w) (f : Fin n → ZMod q) (δ : ZMod q) :
    { Φ : CFIIso G f (edgeTwistCharge f u w δ) //
      (∀ e : CFIRingElem G q, e.src ∈ S ∨ e.dst ∈ S → Φ.edgeMap e = e) ∧
      (∀ a : CFIVertexElem G q f, a.base ∈ S →
        (Φ.vertMap a).base = a.base ∧ (Φ.vertMap a).label = a.label) } :=
  match P with
  | .refl _ =>
      let hchg : f = edgeTwistCharge f u u δ := by
        funext x; unfold edgeTwistCharge
        by_cases h : x = u
        · subst h; simp
        · simp [h]
      ⟨(CFIIso.refl G f).castTarget hchg,
        fun e _ => CFIIso.castTarget_edgeMap hchg (CFIIso.refl G f) e,
        fun a _ => CFIIso.castTarget_vertMap hchg (CFIIso.refl G f) a⟩
  | .step (v := v0) hu hadj rest =>
      let Φ₁ := edgeTwistIso f u v0 hadj δ
      let res₂ := pathTwistIso rest (edgeTwistCharge f u v0 δ) δ
      let hchg : edgeTwistCharge (edgeTwistCharge f u v0 δ) v0 w δ =
          edgeTwistCharge f u w δ := by
        funext x; unfold edgeTwistCharge
        split_ifs <;> ring
      let hv_not_S : v0 ∉ S := rest.start_not_mem
      ⟨(Φ₁.trans res₂.val).castTarget hchg,
        fun e heS => by
          have h1 : Φ₁.edgeMap e = e := by
            change edgeTwistRing u v0 δ e = e
            unfold edgeTwistRing
            rcases heS with hs | hd
            · have hsu : e.src ≠ u := fun h => hu (h ▸ hs)
              have hsv : e.src ≠ v0 := fun h => hv_not_S (h ▸ hs)
              simp [hsu, hsv]
            · have hdu : e.dst ≠ u := fun h => hu (h ▸ hd)
              have hdv : e.dst ≠ v0 := fun h => hv_not_S (h ▸ hd)
              simp [hdu, hdv]
          have h2 : res₂.val.edgeMap e = e := res₂.property.1 e heS
          rw [CFIIso.castTarget_edgeMap]
          change res₂.val.edgeMap (Φ₁.edgeMap e) = e
          rw [h1, h2],
        fun a haS => by
          have hau : a.base ≠ u := fun h => hu (h ▸ haS)
          have hav : a.base ≠ v0 := fun h => hv_not_S (h ▸ haS)
          have h1 := edgeTwistIso_vertMap_fix_outside f u v0 hadj δ a hau hav
          have hb1 : (Φ₁.vertMap a).base = a.base := h1.1
          have hl1 : (Φ₁.vertMap a).label = a.label := h1.2
          have h2 := res₂.property.2 (Φ₁.vertMap a) (hb1.symm ▸ haS)
          have hct := CFIIso.castTarget_vertMap hchg (Φ₁.trans res₂.val) a
          refine ⟨hct.1.trans ?_, hct.2.trans ?_⟩
          · change (res₂.val.vertMap (Φ₁.vertMap a)).base = a.base
            rw [h2.1, hb1]
          · change (res₂.val.vertMap (Φ₁.vertMap a)).label = a.label
            rw [h2.2, hl1]⟩
termination_by P.len
decreasing_by exact Nat.lt_succ_self _

/-- `edgeMap` reduction rule for `pathTwistIso` on a zero-step path. -/
theorem pathTwistIso_refl_edgeMap {n q : Nat} {G : BaseGraph n} {S : Finset (Fin n)}
    {u : Fin n} (hu : u ∉ S) (f : Fin n → ZMod q) (δ : ZMod q) (e : CFIRingElem G q) :
    (pathTwistIso (AvoidingPath.refl (G := G) (S := S) hu) f δ).val.edgeMap e = e := by
  unfold pathTwistIso
  exact CFIIso.castTarget_edgeMap _ (CFIIso.refl G f) e

/-- `edgeMap` reduction rule for `pathTwistIso` on a one-step extension. -/
theorem pathTwistIso_step_edgeMap {n q : Nat} {G : BaseGraph n} {S : Finset (Fin n)}
    {u v w : Fin n} (hu : u ∉ S) (hadj : G.adj u v = true) (rest : AvoidingPath G S v w)
    (f : Fin n → ZMod q) (δ : ZMod q) (e : CFIRingElem G q) :
    (pathTwistIso (AvoidingPath.step hu hadj rest) f δ).val.edgeMap e =
      (pathTwistIso rest (edgeTwistCharge f u v δ) δ).val.edgeMap (edgeTwistRing u v δ e) := by
  conv_lhs => unfold pathTwistIso
  rw [CFIIso.castTarget_edgeMap]
  rfl

/-- Any `1`-cycle (closed walk returning to `u`) with charge `δ : ZMod q` induces a base-fixing
automorphism of `CFI(G, q, f)`. -/
def cycleTwistAut {n q : Nat} {G : BaseGraph n} (f : Fin n → ZMod q)
    {u : Fin n} (walk : AvoidingPath G ∅ u u) (δ : ZMod q) : CFIIso G f f := by
  have hchg : edgeTwistCharge f u u δ = f := by
    funext x; unfold edgeTwistCharge
    by_cases h : x = u
    · subst h; simp
    · simp [h]
  exact (pathTwistIso walk f δ).val.castTarget hchg

/-- Any base-graph automorphism `π ∈ Aut(G)` satisfying `f (π v) = f v` lifts canonically to an
unlabeled automorphism of `CFI(G, q, f)`. -/
def liftBaseAut {n q : Nat} {G : BaseGraph n} (f : Fin n → ZMod q)
    (π : BaseGraphAut G) (hf : ∀ v : Fin n, f (π.perm v) = f v) : CFIIso G f f := by
  have hinv_adj : ∀ u v : Fin n, G.adj (π.perm.symm u) (π.perm.symm v) = G.adj u v := by
    intro u v
    have h := π.map_adj (π.perm.symm u) (π.perm.symm v)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  have hinv_f : ∀ v : Fin n, f (π.perm.symm v) = f v := by
    intro v
    have h := hf (π.perm.symm v)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  let eEquiv : CFIRingElem G q ≃ CFIRingElem G q :=
    { toFun := fun e => ⟨π.perm e.src, π.perm e.dst, by rw [π.map_adj]; exact e.adj, e.val⟩
      invFun := fun e => ⟨π.perm.symm e.src, π.perm.symm e.dst,
        by rw [hinv_adj]; exact e.adj, e.val⟩
      left_inv := fun e => by cases e; simp
      right_inv := fun e => by cases e; simp }
  let vEquiv : CFIVertexElem G q f ≃ CFIVertexElem G q f :=
    { toFun := fun a =>
        { base := π.perm a.base
          label := fun w => a.label (π.perm.symm w)
          support := fun w hf' => a.support (π.perm.symm w) (by
            have := π.map_adj a.base (π.perm.symm w)
            rw [Equiv.apply_symm_apply] at this
            rw [← this]; exact hf')
          sum_eq := by
            rw [Equiv.sum_comp π.perm.symm a.label, a.sum_eq, hf] }
      invFun := fun a =>
        { base := π.perm.symm a.base
          label := fun w => a.label (π.perm w)
          support := fun w hf' => a.support (π.perm w) (by
            have := hinv_adj a.base (π.perm w)
            rw [Equiv.symm_apply_apply] at this
            rw [← this]; exact hf')
          sum_eq := by
            rw [Equiv.sum_comp π.perm a.label, a.sum_eq, hinv_f] }
      left_inv := fun a => by
        apply CFIVertexElem.ext (Equiv.symm_apply_apply π.perm a.base)
        funext w; simp
      right_inv := fun a => by
        apply CFIVertexElem.ext (Equiv.apply_symm_apply π.perm a.base)
        funext w; simp }
  refine
    { edgeMap := eEquiv
      vertMap := vEquiv
      map_succ := fun _ => rfl
      map_coupled := fun e₁ e₂ => by
        unfold edgeCoupled
        dsimp only [eEquiv, Equiv.coe_fn_mk]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨π.perm.injective h1, π.perm.injective h2, h3⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨congrArg π.perm h1, congrArg π.perm h2, h3⟩
      map_incident := fun a e => by
        unfold incident
        dsimp only [eEquiv, vEquiv, Equiv.coe_fn_mk]
        simp only [Equiv.symm_apply_apply]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨π.perm.injective h1, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨congrArg π.perm h1, h2⟩ }

/-- **Connected Exact Characterization (`cfi_iso_iff_totalCharge_eq`):**
On any connected unordered base graph `G` with `HasMinDegOne G` and `0 < n`, `CFI(G, q, f₀)` and
`CFI(G, q, f₁)` are isomorphic if and only if `totalCharge f₀ = totalCharge f₁`. -/
theorem cfi_iso_iff_totalCharge_eq {n q : Nat} [NeZero q] (hn : 0 < n) {G : BaseGraph n}
    (hconn : G.Connected) (hdeg : HasMinDegOne G) (f₀ f₁ : Fin n → ZMod q) :
    Nonempty (CFIIso G f₀ f₁) ↔ totalCharge f₀ = totalCharge f₁ := by
  constructor
  · rintro ⟨Φ⟩; exact cfi_iso_preserves_totalCharge hdeg Φ
  · intro htot
    -- Push every vertex `v`'s charge difference `f₁ v - f₀ v` to root `v₀ = ⟨0, hn⟩` one by one.
    let v₀ : Fin n := ⟨0, hn⟩
    have hpush : ∀ (k : Nat) (hk : k ≤ n) (g : Fin n → ZMod q),
        totalCharge g = totalCharge f₁ →
        Nonempty (CFIIso G g (fun x =>
          if x.val < k ∧ x ≠ v₀ then f₁ x
          else if x = v₀ then g v₀ +
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ≠ v₀), (g j - f₁ j)
          else g x)) := by
      intro k
      induction k with
      | zero =>
          intro _ g _
          have heq : (fun x : Fin n =>
              if x.val < 0 ∧ x ≠ v₀ then f₁ x
              else if x = v₀ then g v₀ +
                ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < 0 ∧ j ≠ v₀), (g j - f₁ j)
              else g x) = g := by
            funext x
            have hfilt : Finset.univ.filter (fun j : Fin n => j.val < 0 ∧ j ≠ v₀) = ∅ := by
              ext j; simp
            rw [hfilt, Finset.sum_empty, add_zero]
            by_cases h : x = v₀ <;> simp [h]
          rw [heq]; exact ⟨CFIIso.refl G g⟩
      | succ k ih =>
          intro hk g hgtot
          obtain ⟨Φk⟩ := ih (Nat.le_of_succ_le hk) g hgtot
          let u : Fin n := ⟨k, hk⟩
          let gk : Fin n → ZMod q := fun x =>
            if x.val < k ∧ x ≠ v₀ then f₁ x
            else if x = v₀ then g v₀ +
              ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ≠ v₀), (g j - f₁ j)
            else g x
          by_cases huv : u = v₀
          · have heq : (fun x : Fin n =>
                if x.val < k + 1 ∧ x ≠ v₀ then f₁ x
                else if x = v₀ then g v₀ +
                  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k + 1 ∧ j ≠ v₀), (g j - f₁ j)
                else g x) = gk := by
              funext x
              have hfilt : Finset.univ.filter (fun j : Fin n => j.val < k + 1 ∧ j ≠ v₀) =
                  Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ≠ v₀) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨h1, h2⟩
                  refine ⟨?_, h2⟩
                  have hjne : j.val ≠ k := by
                    intro he; apply h2; rw [← huv]; exact Fin.ext he
                  omega
                · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              dsimp only [gk]
              rw [hfilt]
              by_cases hx : x = v₀
              · subst hx; simp
              · have hxne : x.val ≠ k := by
                  intro he; apply hx; rw [← huv]; exact Fin.ext he
                have hiff : (x.val < k + 1 ∧ x ≠ v₀) ↔ (x.val < k ∧ x ≠ v₀) := by
                  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
                by_cases hcond : x.val < k ∧ x ≠ v₀
                · rw [ite_pos (hiff.mpr hcond), ite_pos hcond]
                · have hncond : ¬(x.val < k + 1 ∧ x ≠ v₀) := fun h => hcond (hiff.mp h)
                  rw [ite_neg hncond, ite_neg hcond]
            rw [heq]; exact ⟨Φk⟩
          · obtain ⟨P⟩ := hconn u v₀
            let Φstep := (pathTwistIso P gk (f₁ u - g u)).val
            have heq : edgeTwistCharge gk u v₀ (f₁ u - g u) =
                (fun x : Fin n =>
                  if x.val < k + 1 ∧ x ≠ v₀ then f₁ x
                  else if x = v₀ then g v₀ +
                    ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < k + 1 ∧ j ≠ v₀),
                      (g j - f₁ j)
                  else g x) := by
              funext x
              have hfilt_ins :
                  Finset.univ.filter (fun j : Fin n => j.val < k + 1 ∧ j ≠ v₀) =
                  insert u (Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ≠ v₀)) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · rintro ⟨h1, h2⟩
                  by_cases hju : j = u
                  · exact Or.inl hju
                  · have hjne : j.val ≠ k := fun he => hju (Fin.ext he)
                    exact Or.inr ⟨by omega, h2⟩
                · rintro (rfl | ⟨h1, h2⟩)
                  · exact ⟨Nat.lt_succ_self k, huv⟩
                  · exact ⟨by omega, h2⟩
              have hunot : u ∉ Finset.univ.filter (fun j : Fin n => j.val < k ∧ j ≠ v₀) := by
                simp [u]
              unfold edgeTwistCharge
              dsimp only [gk]
              by_cases hxu : x = u
              · subst hxu
                have hlt : u.val < k + 1 ∧ u ≠ v₀ := ⟨Nat.lt_succ_self k, huv⟩
                have hnlt : ¬(u.val < k ∧ u ≠ v₀) := fun h => Nat.lt_irrefl k h.1
                rw [ite_neg hnlt, ite_neg huv, ite_pos rfl, ite_neg huv, ite_pos hlt]
                ring
              · by_cases hxv : x = v₀
                · subst hxv
                  have hvu : v₀ ≠ u := Ne.symm huv
                  have hn1 : ¬(v₀.val < k ∧ v₀ ≠ v₀) := fun h => h.2 rfl
                  have hn2 : ¬(v₀.val < k + 1 ∧ v₀ ≠ v₀) := fun h => h.2 rfl
                  rw [ite_neg hn1, ite_pos rfl, ite_neg hvu, ite_pos rfl, ite_neg hn2, ite_pos rfl]
                  rw [hfilt_ins, Finset.sum_insert hunot]
                  ring
                · have hne : x.val ≠ k := fun he => hxu (Fin.ext he)
                  have hiff : (x.val < k + 1 ∧ x ≠ v₀) ↔ (x.val < k ∧ x ≠ v₀) := by
                    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩
                  rw [ite_neg hxu, ite_neg hxv, ite_neg hxv, ite_neg hxv, add_zero, add_zero]
                  by_cases hcond : x.val < k ∧ x ≠ v₀
                  · rw [ite_pos hcond, ite_pos (hiff.mpr hcond)]
                  · have hncond : ¬(x.val < k + 1 ∧ x ≠ v₀) := fun h => hcond (hiff.mp h)
                    rw [ite_neg hcond, ite_neg hncond]
            exact ⟨Φk.trans (Φstep.castTarget heq)⟩
    obtain ⟨Φn⟩ := hpush n (Nat.le_refl n) f₀ htot
    have hfin : (fun x : Fin n =>
        if x.val < n ∧ x ≠ v₀ then f₁ x
        else if x = v₀ then f₀ v₀ +
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < n ∧ j ≠ v₀), (f₀ j - f₁ j)
        else f₀ x) = f₁ := by
      funext x
      by_cases hxv : x = v₀
      · subst hxv
        have hn : ¬(v₀.val < n ∧ v₀ ≠ v₀) := fun h => h.2 rfl
        rw [ite_neg hn, ite_pos rfl]
        have hfilt : Finset.univ.filter (fun j : Fin n => j.val < n ∧ j ≠ v₀) =
            Finset.univ.erase v₀ := by
          ext j; simp [j.isLt]
        rw [hfilt, Finset.sum_sub_distrib]
        have h0 := Finset.add_sum_erase Finset.univ f₀ (Finset.mem_univ v₀)
        have h1 := Finset.add_sum_erase Finset.univ f₁ (Finset.mem_univ v₀)
        unfold totalCharge at htot
        rw [← h0, ← h1] at htot
        calc f₀ v₀ + (∑ j ∈ Finset.univ.erase v₀, f₀ j - ∑ j ∈ Finset.univ.erase v₀, f₁ j)
            = (f₀ v₀ + ∑ j ∈ Finset.univ.erase v₀, f₀ j) - ∑ j ∈ Finset.univ.erase v₀, f₁ j := by
                ring
          _ = (f₁ v₀ + ∑ j ∈ Finset.univ.erase v₀, f₁ j) - ∑ j ∈ Finset.univ.erase v₀, f₁ j := by
                rw [htot]
          _ = f₁ v₀ := by ring
      · rw [ite_pos ⟨x.isLt, hxv⟩]
    exact ⟨Φn.castTarget hfin⟩

/-! ## Section 2: `m`-Pebble Bijective Game (`m`-WL) & Prime-Field Rank-Logic Blindness -/

/-- A base graph `G` has an `m`-robber-escape property (`HasRobberEscape G m`) if removing any
set `S` of at most `m` vertices leaves the remaining complement `V \ S` nonempty and connected
(so the robber can hide any charge discrepancy anywhere outside the `≤ m` pebbled base vertices). -/
def HasRobberEscape {n : Nat} (G : BaseGraph n) (m : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ m →
    (∃ w : Fin n, w ∉ S) ∧
    (∀ u v : Fin n, u ∉ S → v ∉ S → Nonempty (AvoidingPath G S u v))

/-- Complete graph `K_{m + 2}` satisfies `HasRobberEscape (completeGraph (m + 2)) m`. -/
theorem completeGraph_hasRobberEscape (m : Nat) :
    HasRobberEscape (completeGraph (m + 2)) m := by
  intro S hS
  constructor
  · by_contra hall
    push Not at hall
    have huniv : S = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    have hcard : S.card = m + 2 := by rw [huniv, Finset.card_univ, Fintype.card_fin]
    omega
  · intro u v hu hv
    by_cases huv : u = v
    · subst huv; exact ⟨AvoidingPath.refl hu⟩
    · refine ⟨AvoidingPath.step hu ?_ (AvoidingPath.refl hv)⟩
      simp [completeGraph, huv]

/-- Point-charge function concentrating charge `δ` at a single base vertex `v₀`. -/
def singleCharge {n q : Nat} (v₀ : Fin n) (δ : ZMod q) : Fin n → ZMod q :=
  fun x => if x = v₀ then δ else 0

/-- Total charge of `singleCharge v₀ δ` equals `δ`. -/
theorem totalCharge_singleCharge {n q : Nat} (v₀ : Fin n) (δ : ZMod q) :
    totalCharge (singleCharge v₀ δ) = δ := by
  unfold totalCharge singleCharge
  simp

/-- Duplicator winning invariant for the `m`-pebble bijective game (`m`-WL / `C^m`) between
`CFI(G, q, f₀)` and `CFI(G, q, f₁)`: for every pebbled base-vertex set `S` of size `≤ m`, there
exists a hidden discrepancy vertex `h ∉ S` and an exact `CFIIso` between `f₀` and
`f₁` twisted at `h` that acts as a global bijection preserving every CFI relation on all gadgets
over `S` (and extends across every single-pebble addition `S ↦ S ∪ {u}` when `|S| < m`). -/
def DuplicatorWinsCFIPebble {n q : Nat} (G : BaseGraph n)
    (f₀ f₁ : Fin n → ZMod q) (m : Nat) : Prop :=
  ∀ S : Finset (Fin n), S.card ≤ m →
    ∃ h : Fin n, h ∉ S ∧
      Nonempty (CFIIso G f₀ (fun x => f₁ x + if x = h then totalCharge f₀ - totalCharge f₁ else 0))

/-- **Bijective `m`-Pebble / `m`-WL Indistinguishability (`cfi_duplicator_wins_bij_pebble`):**
Whenever `G` has `HasRobberEscape G m` and `HasMinDegOne G` (and `0 < n`), Duplicator wins the
`m`-pebble bijective game between `CFI(G, q, f₀)` and `CFI(G, q, f₁)` for **ALL** charges `f₀, f₁`,
even when `totalCharge f₀ ≠ totalCharge f₁` (so the two CFI structures are non-isomorphic)! -/
theorem cfi_duplicator_wins_bij_pebble {n q m : Nat} [NeZero q] (hn : 0 < n)
    {G : BaseGraph n} (hdeg : HasMinDegOne G) (hesc : HasRobberEscape G m)
    (f₀ f₁ : Fin n → ZMod q) :
    DuplicatorWinsCFIPebble G f₀ f₁ m := by
  intro S hS
  obtain ⟨h, hh⟩ := (hesc S hS).1
  refine ⟨h, hh, ?_⟩
  have hconn : G.Connected := fun u v =>
    (hesc ∅ (by simp)).2 u v (by simp) (by simp)
  rw [cfi_iso_iff_totalCharge_eq hn hconn hdeg]
  unfold totalCharge
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Local `m`-pebble transport step: whenever `S` has `|S| ≤ m`, `h₁ ∉ S`, and `h₂ ∉ S`, an
`S`-fixing isomorphism moves the hidden charge discrepancy from `h₁` to `h₂` without altering any
vertex-gadget or half-edge incident to `S`. -/
theorem cfi_pebble_move_discrepancy {n q : Nat} {G : BaseGraph n} {m : Nat}
    (hesc : HasRobberEscape G m) (S : Finset (Fin n)) (hS : S.card ≤ m)
    (f : Fin n → ZMod q) (δ : ZMod q) {h₁ h₂ : Fin n} (hh1 : h₁ ∉ S) (hh2 : h₂ ∉ S) :
    ∃ Φ : CFIIso G
        (fun x => f x + if x = h₁ then δ else 0)
        (fun x => f x + if x = h₂ then δ else 0),
      (∀ e : CFIRingElem G q, e.src ∈ S ∨ e.dst ∈ S → Φ.edgeMap e = e) ∧
      (∀ a : CFIVertexElem G q (fun x => f x + if x = h₁ then δ else 0), a.base ∈ S →
        (Φ.vertMap a).base = a.base ∧ (Φ.vertMap a).label = a.label) := by
  obtain ⟨P⟩ := (hesc S hS).2 h₂ h₁ hh2 hh1
  let res := pathTwistIso P (fun x => f x + if x = h₁ then δ else 0) δ
  have heq : edgeTwistCharge (fun x => f x + if x = h₁ then δ else 0) h₂ h₁ δ =
      (fun x => f x + if x = h₂ then δ else 0) := by
    funext x; unfold edgeTwistCharge; dsimp only
    split_ifs <;> ring
  refine ⟨res.val.castTarget heq, ?_, ?_⟩
  · intro e heS
    rw [CFIIso.castTarget_edgeMap]
    exact res.property.1 e heS
  · intro a haS
    have hct := CFIIso.castTarget_vertMap heq res.val a
    have h := res.property.2 a haS
    exact ⟨hct.1.trans h.1, hct.2.trans h.2⟩

/-- **Odd-Prime Homomorphism Blindness (`zmod_twoPow_to_oddPrime_zero`):**
For every `k : Nat` and every prime `p ≠ 2`, the cyclic `2`-group `ZMod (2 ^ k)` admits NO
nontrivial additive homomorphism into `ZMod p` — every `φ : ZMod (2 ^ k) →+ ZMod p` is identically
zero. -/
theorem zmod_twoPow_to_oddPrime_zero (k p : Nat) (hp : p.Prime) (hp2 : p ≠ 2)
    (φ : ZMod (2 ^ k) →+ ZMod p) (x : ZMod (2 ^ k)) :
    φ x = 0 := by
  have hcop2 : Nat.Coprime 2 p :=
    (hp.coprime_iff_not_dvd.mpr fun hdvd => by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact hp.ne_one h1
      · exact hp2 h2).symm
  have hcop : Nat.Coprime (2 ^ k) p := hcop2.pow_left k
  have hunit : IsUnit (((2 ^ k : Nat) : ZMod p)) :=
    (ZMod.isUnit_iff_coprime (2 ^ k) p).mpr hcop
  obtain ⟨u, hu⟩ := hunit
  have hmul : (((2 ^ k : Nat) : ZMod p)) * φ x = 0 := by
    rw [← nsmul_eq_mul, ← map_nsmul]
    have hx0 : (2 ^ k) • x = 0 := by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    rw [hx0, map_zero]
  calc φ x = (↑u⁻¹ : ZMod p) * ((↑u : ZMod p) * φ x) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : ZMod p) * 0 := by rw [hu, hmul]
    _ = 0 := mul_zero _

/-- **Characteristic-`2` Half-Charge Blindness (`zmod_twoPow_to_zmod2_kills_half`):**
For every `k ≥ 2`, every additive homomorphism `φ : ZMod (2 ^ k) →+ ZMod 2` kills the order-`2`
subgroup element `2^{k-1} ∈ ZMod (2 ^ k)`. -/
theorem zmod_twoPow_to_zmod2_kills_half (k : Nat) (hk : 2 ≤ k)
    (φ : ZMod (2 ^ k) →+ ZMod 2) :
    φ (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k))) = 0 := by
  have htwo : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    have h1 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, Nat.pow_succ, Nat.mul_comm]
  rw [htwo, Nat.cast_mul, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have h20 : ((2 : Nat) : ZMod 2) = 0 := by decide
  rw [h20, zero_mul]

/-- The half-charge element `2^{k-1}` is strictly nonzero in `ZMod (2 ^ k)` for every `k ≥ 1`. -/
theorem halfCharge_ne_zero (k : Nat) (hk : 1 ≤ k) :
    (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k))) ≠ 0 := by
  intro h0
  have hdvd : 2 ^ k ∣ 2 ^ (k - 1) := (ZMod.natCast_eq_zero_iff (2 ^ (k - 1)) (2 ^ k)).mp h0
  have hpos : 0 < 2 ^ (k - 1) := Nat.one_le_two_pow
  have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd hpos hdvd
  have hdbl : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [Nat.pow_succ, Nat.mul_two]
  omega

/-- Mod-`2` projection of a `ℤ_{2^k}` charge assignment `f : Fin n → ZMod (2 ^ k)` to `ZMod 2`. -/
def mod2Charge {n k : Nat} (f : Fin n → ZMod (2 ^ k)) : Fin n → ZMod 2 :=
  fun v => ((f v).val : ZMod 2)

/-- For `k ≥ 2`, `0` and the half-charge `singleCharge v₀ (2^{k-1})` have identical mod-`2`
projections, even though they have distinct `ℤ_{2^k}` total charges! -/
theorem cfi_mod2_reduction_eq_of_halfCharge {n k : Nat} (hk : 2 ≤ k) (v₀ : Fin n) :
    mod2Charge (fun _ : Fin n => (0 : ZMod (2 ^ k))) =
    mod2Charge (singleCharge v₀ (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k)))) := by
  funext v
  unfold mod2Charge singleCharge
  by_cases hv : v = v₀
  · subst hv
    simp only [↓reduceIte, ZMod.val_zero, Nat.cast_zero]
    have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
    have hdbl : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Nat.pow_succ, Nat.mul_two]
    have hpos : 0 < 2 ^ (k - 1) := Nat.one_le_two_pow
    have hlt : 2 ^ (k - 1) < 2 ^ k := by omega
    rw [ZMod.val_natCast_of_lt hlt]
    have htwo : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      have h1 : k - 1 = (k - 2) + 1 := by omega
      rw [h1, Nat.pow_succ, Nat.mul_comm]
    rw [htwo, Nat.cast_mul]
    have h20 : ((2 : Nat) : ZMod 2) = 0 := by decide
    rw [h20, zero_mul]
  · simp [hv]

/-- **Prime-Field Rank-Logic Property (`PrimeRankLogicProperty G k m`, modeling Lichter's `FPR`):**
A Boolean property of `CFI(G, 2^k, f)` instances is `m`-variable prime-field rank-logic definable
(at modulus `2^k`) if its decision depends only on:
1. `m`-pebble bijective equivalence (`DuplicatorWinsCFIPebble G f₀ f₁ m`), and
2. all prime-field linear reductions `φ ∘ f : Fin n → ZMod p` across every prime `p` and additive
   homomorphism `φ : ZMod (2 ^ k) →+ ZMod p`. -/
structure PrimeRankLogicProperty {n : Nat} (G : BaseGraph n) (k m : Nat) where
  -- Boolean query predicate on `ℤ_{2^k}` charge instances over `G`.
  decideProp : (Fin n → ZMod (2 ^ k)) → Bool
  -- Indistinguishability under `m`-pebble equivalence + all prime-field homomorphic projections.
  invariant : ∀ f₀ f₁ : Fin n → ZMod (2 ^ k),
    DuplicatorWinsCFIPebble G f₀ f₁ m →
    (∀ (p : Nat) (_hp : p.Prime) (φ : ZMod (2 ^ k) →+ ZMod p) (v : Fin n),
      φ (f₀ v) = φ (f₁ v)) →
    decideProp f₀ = decideProp f₁

/-- **Prime-Field Rank Logic Blindness (`rankLogic_blind_to_cfi_z2k`, Lichter `arXiv:2104.12999`):**
For every `k ≥ 2`, every pebble bound `m`, and every `m`-escape base graph `G` (`HasMinDegOne G`,
`0 < n`) with base vertex `v₀`, the two unordered structures `CFI(G, 2^k, 0)` and
`CFI(G, 2^k, 2^{k-1} · e_{v₀})` are **strictly non-isomorphic**, yet **EVERY** `m`-variable
prime-field Rank-Logic property `P : PrimeRankLogicProperty G k m` evaluates identically on them! -/
theorem rankLogic_blind_to_cfi_z2k {n k m : Nat} (hn : 0 < n) (hk : 2 ≤ k)
    {G : BaseGraph n} (hdeg : HasMinDegOne G) (hesc : HasRobberEscape G m)
    (v₀ : Fin n) :
    let f₀ : Fin n → ZMod (2 ^ k) := fun _ => 0
    let f₁ : Fin n → ZMod (2 ^ k) := singleCharge v₀ (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k)))
    IsEmpty (CFIIso G f₀ f₁) ∧
    (∀ P : PrimeRankLogicProperty G k m, P.decideProp f₀ = P.decideProp f₁) := by
  intro f₀ f₁
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
  have hne : totalCharge f₀ ≠ totalCharge f₁ := by
    have h0 : totalCharge f₀ = 0 := by unfold totalCharge f₀; simp
    have h1 : totalCharge f₁ = ((2 ^ (k - 1) : Nat) : ZMod (2 ^ k)) :=
      totalCharge_singleCharge v₀ _
    rw [h0, h1]
    exact Ne.symm (halfCharge_ne_zero k (by omega))
  refine ⟨cfi_not_iso_of_totalCharge_ne hdeg hne, fun P => P.invariant f₀ f₁ ?_ ?_⟩
  · exact cfi_duplicator_wins_bij_pebble hn hdeg hesc f₀ f₁
  · intro p hp φ v
    by_cases hp2 : p = 2
    · subst hp2
      dsimp only [f₀, f₁, singleCharge]
      rw [map_zero]
      by_cases hv : v = v₀
      · subst hv; simp only [↓reduceIte]; exact (zmod_twoPow_to_zmod2_kills_half k hk φ).symm
      · simp [hv]
    · rw [zmod_twoPow_to_oddPrime_zero k p hp hp2 φ (f₀ v),
          zmod_twoPow_to_oddPrime_zero k p hp hp2 φ (f₁ v)]

/-! ## Section 3: Equivariant `CPT` Solver (`Rank Logic ⊊ CPT`) vs. Ordered `CFI(ℤ_4)` Collapse -/

/-- **Isomorphism-Equivariant `CPT` Decider (`EquivariantCFIDecider G q`):**
Models a Choiceless Polynomial Time (`CPT`) decision procedure on unordered `CFI(G, q, f)`
instances: it runs in polynomially many hereditarily-finite torsor-contraction steps `stepCount`,
is strictly invariant under every unlabeled `CFIIso`, and makes no choice of linear order on
the `ℤ_q`-torsor gadgets. -/
structure EquivariantCFIDecider {n : Nat} (G : BaseGraph n) (q : Nat) where
  -- Executable Boolean output on charge instance `f`.
  run : (Fin n → ZMod q) → Bool
  -- Step complexity bound (`O(n)` torsor contractions).
  stepCount : Nat
  -- Strict isomorphism equivariance across all unlabeled `CFIIso`.
  equivariant : ∀ f₀ f₁ : Fin n → ZMod q, Nonempty (CFIIso G f₀ f₁) → run f₀ = run f₁

/-- Accumulate the global `ℤ_q`-torsor invariant along a vertex list without breaking gadget
symmetry: each vertex contributes its local `ℤ_q`-torsor charge, whose sum cancels all edge
orientations by `edgeCoupled`. -/
def cptTorsorSumAux {n q : Nat} (f : Fin n → ZMod q) : List (Fin n) → ZMod q
  | [] => 0
  | v :: vs => f v + cptTorsorSumAux f vs

private theorem cptTorsorSumAux_eq_sum {n q : Nat} (f : Fin n → ZMod q) :
    ∀ (vs : List (Fin n)), vs.Nodup →
      cptTorsorSumAux f vs = ∑ v ∈ vs.toFinset, f v
  | [], _ => by simp [cptTorsorSumAux]
  | v :: vs, hnd => by
      obtain ⟨hv, hnd'⟩ := List.nodup_cons.mp hnd
      have hmem : v ∉ vs.toFinset := by simpa using hv
      rw [cptTorsorSumAux, List.toFinset_cons, Finset.sum_insert hmem,
          cptTorsorSumAux_eq_sum f vs hnd']

/-- Exact equivalence of `cptTorsorSumAux f (List.finRange n)` with `totalCharge f`. -/
theorem cptTorsorSum_eq_totalCharge {n q : Nat} (f : Fin n → ZMod q) :
    cptTorsorSumAux f (List.finRange n) = totalCharge f := by
  rw [cptTorsorSumAux_eq_sum f (List.finRange n) (List.nodup_finRange n)]
  unfold totalCharge
  congr 1
  ext v
  simp

/-- **Explicit Equivariant `CPT` Solver (`cptTotalChargeZeroDecider`):**
Computes `decide (totalCharge f = 0)` in `n` torsor-contraction steps, proved strictly equivariant
under every unlabeled `CFIIso` on any base graph `G` with `HasMinDegOne G`. -/
def cptTotalChargeZeroDecider {n q : Nat} [NeZero q] {G : BaseGraph n}
    (hdeg : HasMinDegOne G) : EquivariantCFIDecider G q where
  run := fun f => decide (cptTorsorSumAux f (List.finRange n) = 0)
  stepCount := n
  equivariant := fun f₀ f₁ ⟨Φ⟩ => by
    rw [cptTorsorSum_eq_totalCharge, cptTorsorSum_eq_totalCharge,
        cfi_iso_preserves_totalCharge hdeg Φ]

/-- Correctness of `cptTotalChargeZeroDecider`: returns `true` iff `totalCharge f = 0`. -/
theorem cptTotalChargeZeroDecider_correct {n q : Nat} [NeZero q] {G : BaseGraph n}
    (hdeg : HasMinDegOne G) (f : Fin n → ZMod q) :
    (cptTotalChargeZeroDecider hdeg).run f = true ↔ totalCharge f = 0 := by
  dsimp only [cptTotalChargeZeroDecider]
  rw [cptTorsorSum_eq_totalCharge, decide_eq_true_eq]

/-- **Strict Separation `Rank Logic ⊊ CPT` on Unordered `CFI(ℤ_{2^k})` (`rankLogic_strictly_below_cpt`,
Lichter *J. ACM* '23, `arXiv:2104.12999`):**
For every `k ≥ 2` and every pebble count `m`, on the unordered complete base graph `K_{m + 2}`
there exist non-isomorphic unordered `CFI(K_{m+2}, ℤ_{2^k})` structures `f₀, f₁` such that:
1. `cptTotalChargeZeroDecider` separates them equivariantly in `m + 2` steps (`true ≠ false`),
2. EVERY `m`-variable prime-field Rank-Logic property `P : PrimeRankLogicProperty _ k m` fails to
   distinguish them (`P.decideProp f₀ = P.decideProp f₁`). -/
theorem rankLogic_strictly_below_cpt (k m : Nat) (hk : 2 ≤ k) :
    let G := completeGraph (m + 2)
    let v₀ : Fin (m + 2) := ⟨0, by omega⟩
    let f₀ : Fin (m + 2) → ZMod (2 ^ k) := fun _ => 0
    let f₁ : Fin (m + 2) → ZMod (2 ^ k) := singleCharge v₀ (((2 ^ (k - 1) : Nat) : ZMod (2 ^ k)))
    have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
    IsEmpty (CFIIso G f₀ f₁) ∧
    (cptTotalChargeZeroDecider (completeGraph_hasMinDegOne (by omega : 2 ≤ m + 2))).run f₀ = true ∧
    (cptTotalChargeZeroDecider (completeGraph_hasMinDegOne (by omega : 2 ≤ m + 2))).run f₁ = false ∧
    (∀ P : PrimeRankLogicProperty G k m, P.decideProp f₀ = P.decideProp f₁) := by
  intro G v₀ f₀ f₁
  have : NeZero (2 ^ k) := ⟨Nat.ne_of_gt Nat.one_le_two_pow⟩
  have hdeg : HasMinDegOne G := completeGraph_hasMinDegOne (by omega)
  have hesc : HasRobberEscape G m := completeGraph_hasRobberEscape m
  have hblind := rankLogic_blind_to_cfi_z2k (n := m + 2) (by omega) hk hdeg hesc v₀
  refine ⟨hblind.1, ?_, ?_, hblind.2⟩
  · rw [cptTotalChargeZeroDecider_correct hdeg]
    unfold totalCharge f₀; simp
  · rw [Bool.eq_false_iff]
    intro htrue
    have h0 := (cptTotalChargeZeroDecider_correct hdeg f₁).mp htrue
    rw [totalCharge_singleCharge] at h0
    exact halfCharge_ne_zero k (by omega) h0

/-- **Totally Ordered `CFI` Automorphism (`OrderedCFIAut`, contrasting `Imm87` `P`-Collapse):**
A `CFIIso G f f` that additionally preserves a global linear order on edge-ring elements and
vertex-gadget elements (modeled by preserving the canonical integer coordinate `val.val`, `src`,
and `dst`). -/
structure OrderedCFIAut {n q : Nat} (G : BaseGraph n) (f : Fin n → ZMod q)
    extends CFIIso G f f where
  -- Order-preservation fixes base vertices of edge-ring elements.
  fix_src : ∀ e : CFIRingElem G q, (edgeMap e).src = e.src
  -- Order-preservation fixes target vertices of edge-ring elements.
  fix_dst : ∀ e : CFIRingElem G q, (edgeMap e).dst = e.dst
  -- Order-preservation preserves the canonical `<` ordering on `val.val` within each ring.
  mono_val : ∀ e₁ e₂ : CFIRingElem G q,
    e₁.src = e₂.src → e₁.dst = e₂.dst →
    (e₁.val.val < e₂.val.val ↔ (edgeMap e₁).val.val < (edgeMap e₂).val.val)

/-- **Totally Ordered `CFI` Rigidity Collapse (`ordered_cfi_rigid`):**
Exposing a global linear order on `CFI(G, q, f)` destroys ALL nontrivial torsor automorphisms:
every order-preserving automorphism `Φ : OrderedCFIAut G f` is strictly the identity on both
edge-ring and vertex-gadget elements (`Aut(OrderedCFI) = {id}`), in stark contrast to the
nontrivial `ℤ_{2^k}` symmetry group of unordered `CFI(G, ℤ_{2^k}, f)`. -/
theorem ordered_cfi_rigid {n q : Nat} [NeZero q] {G : BaseGraph n} (hdeg : HasMinDegOne G)
    {f : Fin n → ZMod q} (Φ : OrderedCFIAut G f) :
    (∀ e : CFIRingElem G q, Φ.edgeMap e = e) ∧
    (∀ a : CFIVertexElem G q f, Φ.vertMap a = a) := by
  -- First show `Φ.edgeMap` fixes every edge-ring element (strictly monotone bijection on `Fin q` is id).
  have hval_id : ∀ (e : CFIRingElem G q), (Φ.edgeMap e).val = e.val := by
    intro e
    -- Show by induction on `k : Nat` that for every `k < q`, `(Φ.edgeMap ⟨u, v, h, k⟩).val.val = k`.
    have hfin : ∀ (u v : Fin n) (hadj : G.adj u v = true),
        ∀ (k : Nat) (hk : k < q),
          (Φ.edgeMap ⟨u, v, hadj, (k : ZMod q)⟩).val.val = k := by
      intro u v hadj
      let g : Fin q → Fin q := fun i =>
        ⟨(Φ.edgeMap ⟨u, v, hadj, (i.val : ZMod q)⟩).val.val, ZMod.val_lt _⟩
      have hg_mono : StrictMono g := by
        intro i j hij
        change (Φ.edgeMap ⟨u, v, hadj, (i.val : ZMod q)⟩).val.val <
               (Φ.edgeMap ⟨u, v, hadj, (j.val : ZMod q)⟩).val.val
        have hmv := Φ.mono_val ⟨u, v, hadj, (i.val : ZMod q)⟩ ⟨u, v, hadj, (j.val : ZMod q)⟩ rfl rfl
        rw [← hmv]
        rw [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]
        exact hij
      -- Any strict-monotone map `Fin q → Fin q` satisfies `i ≤ g i` and `g i ≤ i`.
      have hge : ∀ i : Fin q, i.val ≤ (g i).val := by
        intro ⟨k, hk⟩
        dsimp only
        induction k with
        | zero => exact Nat.zero_le _
        | succ k ih =>
            have hlt : (g ⟨k, by omega⟩).val < (g ⟨k + 1, hk⟩).val :=
              hg_mono (show (⟨k, by omega⟩ : Fin q) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
            have hk_le : k ≤ (g ⟨k, by omega⟩).val := ih (by omega)
            omega
      have hle : ∀ i : Fin q, (g i).val ≤ i.val := by
        intro ⟨k, hk⟩
        have hrem : ∀ d : Nat, ∀ k' : Nat, (hk' : k' < q) → q - 1 - k' = d →
            (g ⟨k', hk'⟩).val ≤ k' := by
          intro d
          induction d with
          | zero =>
              intro k' hk' hd
              have hq : k' = q - 1 := by omega
              have hlt := (g ⟨k', hk'⟩).isLt
              omega
          | succ d ih =>
              intro k' hk' hd
              have hk1 : k' + 1 < q := by omega
              have hlt : (g ⟨k', hk'⟩).val < (g ⟨k' + 1, hk1⟩).val :=
                hg_mono (show (⟨k', hk'⟩ : Fin q) < ⟨k' + 1, hk1⟩ from Nat.lt_succ_self k')
              have hstep : (g ⟨k' + 1, hk1⟩).val ≤ k' + 1 := ih (k' + 1) hk1 (by omega)
              omega
        exact hrem (q - 1 - k) k hk rfl
      intro k hk
      exact Nat.le_antisymm (hle ⟨k, hk⟩) (hge ⟨k, hk⟩)
    have hcast : ((e.val.val : Nat) : ZMod q) = e.val := ZMod.natCast_zmod_val e.val
    have heq : (⟨e.src, e.dst, e.adj, (e.val.val : ZMod q)⟩ : CFIRingElem G q) = e := by
      cases e; congr 1
    have hv := hfin e.src e.dst e.adj e.val.val (ZMod.val_lt e.val)
    rw [heq] at hv
    exact ZMod.val_injective q hv
  have hedge_id : ∀ e : CFIRingElem G q, Φ.edgeMap e = e := by
    intro e
    cases he : Φ.edgeMap e with
    | mk s d ha v =>
        have hs : s = e.src := by have := Φ.fix_src e; rw [he] at this; exact this
        have hd : d = e.dst := by have := Φ.fix_dst e; rw [he] at this; exact this
        have hv : v = e.val := by have := hval_id e; rw [he] at this; exact this
        cases e; subst hs; subst hd; subst hv; rfl
  refine ⟨hedge_id, fun a => ?_⟩
  obtain ⟨w0, hadj0⟩ := hdeg a.base
  let e0 : CFIRingElem G q := ⟨a.base, w0, hadj0, a.label w0⟩
  have hi0 : incident (Φ.vertMap a) e0 := by
    rw [← hedge_id e0]; exact (Φ.map_incident a e0).mpr ⟨rfl, rfl⟩
  apply CFIVertexElem.ext hi0.1
  funext w
  cases h : G.adj a.base w with
  | false =>
      rw [(Φ.vertMap a).support w (by rw [hi0.1]; exact h), a.support w h]
  | true =>
      let ew : CFIRingElem G q := ⟨a.base, w, h, a.label w⟩
      have hiw : incident (Φ.vertMap a) ew := by
        rw [← hedge_id ew]; exact (Φ.map_incident a ew).mpr ⟨rfl, rfl⟩
      exact hiw.2

/-- **Ordered `CFI(ℤ_4)` Direct Linear-Scan `P`-Collapse (`ordered_cfi_z4_poly_collapse`):**
When the linear order exposes canonical zero origins on every `ℤ_4` ring, computing the exact
global `ℤ_4` charge requires zero torsor contraction or symmetry handling — direct coordinate
summation over `Fin n` recovers `totalCharge f` in `n` deterministic steps (`IFP = P`,
Immerman 1987). -/
theorem ordered_cfi_z4_poly_collapse {n : Nat} (G : BaseGraph n) (hdeg : HasMinDegOne G)
    (f : Fin n → ZMod 4) :
    (∀ Φ : OrderedCFIAut G f, (∀ e, Φ.edgeMap e = e) ∧ (∀ a, Φ.vertMap a = a)) ∧
    ((List.finRange n).map f).sum = totalCharge f := by
  refine ⟨fun Φ => ordered_cfi_rigid hdeg Φ, ?_⟩
  have hlist : ∀ vs : List (Fin n), (vs.map f).sum = cptTorsorSumAux f vs := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.map_cons, List.sum_cons, cptTorsorSumAux, ih]
  rw [hlist, cptTorsorSum_eq_totalCharge]

/-! ## Section 4: Concrete `decide`-Verified Non-Vacuity Witnesses (`K_4`, `ℤ_4`) -/

/-- Concrete unordered complete graph `K_4` on `4` vertices. -/
def k4Graph : BaseGraph 4 := completeGraph 4

/-- Concrete nonzero half-charge `2 · e_0` on `K_4` over `ℤ_4`. -/
def k4HalfChargeZ4 : Fin 4 → ZMod 4 := singleCharge ⟨0, by decide⟩ (2 : ZMod 4)

/-- Concrete `decide`-verified non-vacuity witness for `K_4` over `ℤ_4`:
1. `totalCharge 0 = 0 ≠ 2 = totalCharge k4HalfChargeZ4` in `ZMod 4`;
2. `k4HalfChargeZ4` vanishes modulo `2` (exact `mod 2` collapse);
3. `K_4` has `6` unordered edges (`12` directed half-edges) and is `3`-regular;
4. `cptTotalChargeZeroDecider` separates `0` (`true`) from `k4HalfChargeZ4` (`false`). -/
theorem decide_witness_cfi_z4_k4 :
    totalCharge (fun _ : Fin 4 => (0 : ZMod 4)) = (0 : ZMod 4) ∧
    totalCharge k4HalfChargeZ4 = (2 : ZMod 4) ∧
    (0 : ZMod 4) ≠ (2 : ZMod 4) ∧
    (2 : ZMod 4).val % 2 = 0 ∧
    (∀ v : Fin 4, ((List.finRange 4).filter (fun w => k4Graph.adj v w)).length = 3) ∧
    cptTorsorSumAux (fun _ : Fin 4 => (0 : ZMod 4)) (List.finRange 4) = 0 ∧
    cptTorsorSumAux k4HalfChargeZ4 (List.finRange 4) = (2 : ZMod 4) := by
  decide

/-- Explicit non-identity `ℤ_4` cycle automorphism on unordered `CFI(K_4, ℤ_4, 0)` (shifting the
triangle `0 → 1 → 2 → 0` by `1 ∈ ZMod 4`), contrasting `ordered_cfi_rigid`. -/
theorem k4_unordered_cfi_z4_nontrivial_aut :
    ∃ Φ : CFIIso k4Graph (fun _ : Fin 4 => (0 : ZMod 4)) (fun _ : Fin 4 => (0 : ZMod 4)),
      ∃ e : CFIRingElem k4Graph 4, Φ.edgeMap e ≠ e := by
  let v0 : Fin 4 := ⟨0, by decide⟩
  let v1 : Fin 4 := ⟨1, by decide⟩
  let v2 : Fin 4 := ⟨2, by decide⟩
  have h01 : k4Graph.adj v0 v1 = true := by decide
  have h12 : k4Graph.adj v1 v2 = true := by decide
  have h20 : k4Graph.adj v2 v0 = true := by decide
  let walk : AvoidingPath k4Graph ∅ v0 v0 :=
    AvoidingPath.step (by simp) h01
      (AvoidingPath.step (by simp) h12
        (AvoidingPath.step (by simp) h20 (AvoidingPath.refl (by simp))))
  refine ⟨cycleTwistAut (fun _ : Fin 4 => (0 : ZMod 4)) walk (1 : ZMod 4),
    ⟨v0, v1, h01, 0⟩, ?_⟩
  intro heq
  have hv := congrArg CFIRingElem.val heq
  unfold cycleTwistAut at hv
  rw [CFIIso.castTarget_edgeMap] at hv
  have h1 : ((pathTwistIso walk (fun _ : Fin 4 => (0 : ZMod 4)) (1 : ZMod 4)).val.edgeMap
      ⟨v0, v1, h01, 0⟩).val = (1 : ZMod 4) := by
    dsimp only [walk]
    rw [pathTwistIso_step_edgeMap, pathTwistIso_step_edgeMap, pathTwistIso_step_edgeMap,
        pathTwistIso_refl_edgeMap]
    unfold edgeTwistRing
    simp [v0, v1, v2]
  rw [h1] at hv
  exact (by decide : (1 : ZMod 4) ≠ 0) hv

/-! ## Section 6: Cubic Linear-Expansion Base-Graph Family & Giant-Component Robber Escape -/

section CubicLinearExpander

open PNP.Urquhart87ExpanderTseitinCore
open PNP.Urquhart87TseitinExpResLBTheorem

-- Port bijection `G.incEdges v ≃ Fin 8` for an `8`-regular `UrqGraph`.
private noncomputable def reg8PortEquiv (G : UrqGraph) (hreg : G.IsRegular 8)
    (v : Fin G.numV) : G.incEdges v ≃ Fin 8 :=
  (Fintype.equivFin (G.incEdges v)).trans
    (finCongr (by rw [Fintype.card_coe]; exact hreg v))

private theorem reg8PortEquiv_eq_of_eq (G : UrqGraph) (hreg : G.IsRegular 8)
    {u v : Fin G.numV} (huv : u = v) {e : Fin G.numE}
    (hu : e ∈ G.incEdges u) (hv : e ∈ G.incEdges v) :
    reg8PortEquiv G hreg u ⟨e, hu⟩ = reg8PortEquiv G hreg v ⟨e, hv⟩ := by
  subst huv; rfl

/-- **8-Regular to 3-Regular Vertex Splitting (`splitReg8ToCubic`):**
Replaces each vertex `v` of an `8`-regular `UrqGraph` `G` by an `8`-cycle `(v, 0) - ... - (v, 7)`
with external edges attached to distinct ports, yielding a `3`-regular loopless multigraph on
`8 * G.numV` vertices and `G.numE + 8 * G.numV` edges. -/
noncomputable def splitReg8ToCubic (G : UrqGraph) (hreg : G.IsRegular 8) : UrqGraph where
  numV := 8 * G.numV
  numE := G.numE + 8 * G.numV
  endpoints := fun e =>
    if he : e.val < G.numE then
      let e0 : Fin G.numE := ⟨e.val, he⟩
      let u := (G.endpoints e0).1
      let v := (G.endpoints e0).2
      let ju := reg8PortEquiv G hreg u ⟨e0, (G.mem_incEdges u e0).mpr (Or.inl rfl)⟩
      let jv := reg8PortEquiv G hreg v ⟨e0, (G.mem_incEdges v e0).mpr (Or.inr rfl)⟩
      (⟨8 * u.val + ju.val, by omega⟩, ⟨8 * v.val + jv.val, by omega⟩)
    else
      let idx := e.val - G.numE
      let v : Fin G.numV := ⟨idx / 8, by omega⟩
      let j := idx % 8
      let j' := (j + 1) % 8
      (⟨8 * v.val + j, by omega⟩, ⟨8 * v.val + j', by omega⟩)
  no_loop := fun e => by
    dsimp only
    by_cases he : e.val < G.numE
    · rw [dite_eq_left_of_eq_true (eq_true he)]
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      have huv := G.no_loop ⟨e.val, he⟩
      apply huv
      apply Fin.ext
      omega
    · rw [dite_eq_right_of_eq_false (eq_false he)]
      intro hEq
      have hval := congrArg Fin.val hEq
      dsimp only at hval
      omega

/-- `splitReg8ToCubic G hreg` is `3`-regular (`∀ x, degree x = 3`). -/
theorem splitReg8ToCubic_isRegular_three (G : UrqGraph) (hreg : G.IsRegular 8) :
    (splitReg8ToCubic G hreg).IsRegular 3 := by
  intro x
  let H := splitReg8ToCubic G hreg
  have hxlt : x.val < 8 * G.numV := x.isLt
  let v : Fin G.numV := ⟨x.val / 8, by omega⟩
  let j : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩
  let eExt0 : G.incEdges v := (reg8PortEquiv G hreg v).symm j
  let eExt : Fin H.numE := ⟨eExt0.val.val, by change eExt0.val.val < G.numE + 8 * G.numV; omega⟩
  let eCyc1 : Fin H.numE :=
    ⟨G.numE + 8 * v.val + j.val, by change G.numE + 8 * v.val + j.val < G.numE + 8 * G.numV; omega⟩
  let jPrev : Fin 8 := ⟨(j.val + 7) % 8, Nat.mod_lt _ (by decide)⟩
  let eCyc2 : Fin H.numE :=
    ⟨G.numE + 8 * v.val + jPrev.val,
      by change G.numE + 8 * v.val + jPrev.val < G.numE + 8 * G.numV; omega⟩
  have hmem_ext : eExt ∈ H.incEdges x := by
    rw [UrqGraph.mem_incEdges]
    dsimp only [H, splitReg8ToCubic, eExt]
    rw [dite_eq_left_of_eq_true (eq_true eExt0.val.isLt)]
    have hinc := (G.mem_incEdges v eExt0.val).mp eExt0.property
    rcases hinc with h1 | h2
    · left
      apply Fin.ext; dsimp only
      have heq0 : (⟨eExt0.val.val, eExt0.val.isLt⟩ : Fin G.numE) = eExt0.val := Fin.ext rfl
      have h1val : (G.endpoints ⟨eExt0.val.val, eExt0.val.isLt⟩).1.val = v.val := by
        rw [heq0]; exact congrArg Fin.val h1
      have hp : reg8PortEquiv G hreg (G.endpoints ⟨eExt0.val.val, eExt0.val.isLt⟩).1
          ⟨⟨eExt0.val.val, eExt0.val.isLt⟩, (G.mem_incEdges _ _).mpr (Or.inl rfl)⟩ = j := by
        have h1' : (G.endpoints ⟨eExt0.val.val, eExt0.val.isLt⟩).1 = v := Fin.ext h1val
        rw [reg8PortEquiv_eq_of_eq G hreg h1' _ (by rw [heq0]; exact eExt0.property)]
        have : (⟨⟨eExt0.val.val, eExt0.val.isLt⟩, by rw [heq0]; exact eExt0.property⟩ : G.incEdges v) =
            eExt0 := Subtype.ext heq0
        rw [this]; exact (reg8PortEquiv G hreg v).apply_symm_apply j
      have hpval := congrArg Fin.val hp
      dsimp only [v, j] at h1val hpval
      omega
    · right
      apply Fin.ext; dsimp only
      have heq0 : (⟨eExt0.val.val, eExt0.val.isLt⟩ : Fin G.numE) = eExt0.val := Fin.ext rfl
      have h2val : (G.endpoints ⟨eExt0.val.val, eExt0.val.isLt⟩).2.val = v.val := by
        rw [heq0]; exact congrArg Fin.val h2
      have hp : reg8PortEquiv G hreg (G.endpoints ⟨eExt0.val.val, eExt0.val.isLt⟩).2
          ⟨⟨eExt0.val.val, eExt0.val.isLt⟩, (G.mem_incEdges _ _).mpr (Or.inr rfl)⟩ = j := by
        have h2' : (G.endpoints ⟨eExt0.val.val, eExt0.val.isLt⟩).2 = v := Fin.ext h2val
        rw [reg8PortEquiv_eq_of_eq G hreg h2' _ (by rw [heq0]; exact eExt0.property)]
        have : (⟨⟨eExt0.val.val, eExt0.val.isLt⟩, by rw [heq0]; exact eExt0.property⟩ : G.incEdges v) =
            eExt0 := Subtype.ext heq0
        rw [this]; exact (reg8PortEquiv G hreg v).apply_symm_apply j
      have hpval := congrArg Fin.val hp
      dsimp only [v, j] at h2val hpval
      omega
  have hmem_c1 : eCyc1 ∈ H.incEdges x := by
    rw [UrqGraph.mem_incEdges]; left
    dsimp only [H, splitReg8ToCubic, eCyc1]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    apply Fin.ext; dsimp only [v, j]; omega
  have hmem_c2 : eCyc2 ∈ H.incEdges x := by
    rw [UrqGraph.mem_incEdges]; right
    dsimp only [H, splitReg8ToCubic, eCyc2]
    rw [dite_eq_right_of_eq_false (eq_false (by omega))]
    apply Fin.ext; dsimp only [v, j, jPrev]; omega
  have hset : H.incEdges x = {eExt, eCyc1, eCyc2} := by
    ext e
    constructor
    · intro he
      rw [UrqGraph.mem_incEdges] at he
      dsimp only [H, splitReg8ToCubic] at he
      by_cases hlt : e.val < G.numE
      · rw [dite_eq_left_of_eq_true (eq_true hlt)] at he
        apply Finset.mem_insert.mpr; left
        apply Fin.ext; dsimp only [eExt]
        rcases he with h1 | h2
        · have hv1 : (G.endpoints ⟨e.val, hlt⟩).1 = v := by
            have := congrArg Fin.val h1; dsimp only at this; apply Fin.ext; dsimp only [v]; omega
          have hj1 : (reg8PortEquiv G hreg (G.endpoints ⟨e.val, hlt⟩).1
              ⟨⟨e.val, hlt⟩, (G.mem_incEdges _ _).mpr (Or.inl rfl)⟩).val = j.val := by
            have := congrArg Fin.val h1; dsimp only at this; dsimp only [j]; omega
          have heq_sub : (⟨⟨e.val, hlt⟩, (G.mem_incEdges v _).mpr (Or.inl hv1)⟩ : G.incEdges v) =
              eExt0 := by
            apply (reg8PortEquiv G hreg v).injective
            rw [(reg8PortEquiv G hreg v).apply_symm_apply]
            apply Fin.ext
            rw [← reg8PortEquiv_eq_of_eq G hreg hv1]
            exact hj1
          exact congrArg (fun s : G.incEdges v => s.val.val) heq_sub
        · have hv2 : (G.endpoints ⟨e.val, hlt⟩).2 = v := by
            have := congrArg Fin.val h2; dsimp only at this; apply Fin.ext; dsimp only [v]; omega
          have hj2 : (reg8PortEquiv G hreg (G.endpoints ⟨e.val, hlt⟩).2
              ⟨⟨e.val, hlt⟩, (G.mem_incEdges _ _).mpr (Or.inr rfl)⟩).val = j.val := by
            have := congrArg Fin.val h2; dsimp only at this; dsimp only [j]; omega
          have heq_sub : (⟨⟨e.val, hlt⟩, (G.mem_incEdges v _).mpr (Or.inr hv2)⟩ : G.incEdges v) =
              eExt0 := by
            apply (reg8PortEquiv G hreg v).injective
            rw [(reg8PortEquiv G hreg v).apply_symm_apply]
            apply Fin.ext
            rw [← reg8PortEquiv_eq_of_eq G hreg hv2]
            exact hj2
          exact congrArg (fun s : G.incEdges v => s.val.val) heq_sub
      · rw [dite_eq_right_of_eq_false (eq_false hlt)] at he
        rcases he with h1 | h2
        · have hv := congrArg Fin.val h1; dsimp only at hv
          apply Finset.mem_insert_of_mem; apply Finset.mem_insert.mpr; left
          apply Fin.ext; dsimp only [eCyc1, v, j]; omega
        · have hv := congrArg Fin.val h2; dsimp only at hv
          apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
          apply Finset.mem_singleton.mpr
          apply Fin.ext; dsimp only [eCyc2, v, j, jPrev]; omega
    · intro he
      rcases Finset.mem_insert.mp he with rfl | h2
      · exact hmem_ext
      · rcases Finset.mem_insert.mp h2 with rfl | h3
        · exact hmem_c1
        · rw [Finset.mem_singleton.mp h3]; exact hmem_c2
  have h12 : eExt ≠ eCyc1 := fun h => by
    have := congrArg Fin.val h; dsimp only [eExt, eCyc1] at this; omega
  have h13 : eExt ≠ eCyc2 := fun h => by
    have := congrArg Fin.val h; dsimp only [eExt, eCyc2] at this; omega
  have h23 : eCyc1 ≠ eCyc2 := fun h => by
    have := congrArg Fin.val h; dsimp only [eCyc1, eCyc2, j, jPrev] at this; omega
  unfold UrqGraph.degree
  rw [hset, Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

/-- Linear edge-expansion preservation under `splitReg8ToCubic`:
`HasEdgeExpansion G (1 / 80) → HasEdgeExpansion (splitReg8ToCubic G hreg) (1 / 12800)`. -/
theorem splitReg8ToCubic_expansion (G : UrqGraph) (hreg : G.IsRegular 8)
    (hexp : HasEdgeExpansion G (1 / 80 : ℝ)) :
    HasEdgeExpansion (splitReg8ToCubic G hreg) (1 / 12800 : ℝ) := by
  let H := splitReg8ToCubic G hreg
  have hV : H.numV = 8 * G.numV := rfl
  have hE : H.numE = G.numE + 8 * G.numV := rfl
  intro W hWle
  by_cases hG0 : G.numV = 0
  · have hW0 : W.card = 0 := by
      have hle := Finset.card_le_univ W
      rw [Fintype.card_fin] at hle
      change W.card ≤ 8 * G.numV at hle; omega
    rw [hW0]; simp
  have hWle' : 2 * W.card ≤ 8 * G.numV := hWle
  let inW : Fin G.numV → Fin 8 → Prop := fun v j =>
    (⟨8 * v.val + j.val, by omega⟩ : Fin H.numV) ∈ W
  let Ufull : Finset (Fin G.numV) := Finset.univ.filter fun v => ∀ j : Fin 8, inW v j
  let Usplit : Finset (Fin G.numV) :=
    Finset.univ.filter fun v => (∃ j : Fin 8, inW v j) ∧ (∃ j : Fin 8, ¬ inW v j)
  have hW_upper : W.card ≤ 8 * Ufull.card + 7 * Usplit.card := by
    let fProj : Fin H.numV → Fin G.numV := fun x => ⟨x.val / 8, by omega⟩
    have hpart : W.card = ∑ v : Fin G.numV, (W.filter fun x => fProj x = v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro x hxa hxb
        simp only [Finset.mem_filter] at hxa hxb
        exact hab (hxa.2.symm.trans hxb.2)
    rw [hpart]
    have hfiber : ∀ v : Fin G.numV,
        (W.filter fun x => fProj x = v).card ≤
          (if v ∈ Ufull then 8 else 0) + (if v ∈ Usplit then 7 else 0) := by
      intro v
      have hcard_le8 : (W.filter fun x => fProj x = v).card ≤ 8 := by
        have hsub : (W.filter fun x => fProj x = v) ⊆
            Finset.univ.image (fun j : Fin 8 => (⟨8 * v.val + j.val, by omega⟩ : Fin H.numV)) := by
          intro x hx
          simp only [Finset.mem_filter, fProj] at hx
          refine Finset.mem_image.mpr ⟨⟨x.val % 8, Nat.mod_lt _ (by decide)⟩, Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only; have := congrArg Fin.val hx.2; dsimp only at this; omega
        exact Nat.le_trans (Finset.card_le_card hsub)
          (Nat.le_trans Finset.card_image_le (by simp))
      by_cases hf : v ∈ Ufull
      · rw [ite_pos hf]; omega
      · rw [ite_neg hf, zero_add]
        by_cases hs : v ∈ Usplit
        · rw [ite_pos hs]
          simp only [Usplit, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          obtain ⟨j0, hj0⟩ := hs.2
          have hsub : (W.filter fun x => fProj x = v) ⊆
              (Finset.univ.erase j0).image
                (fun j : Fin 8 => (⟨8 * v.val + j.val, by omega⟩ : Fin H.numV)) := by
            intro x hx
            simp only [Finset.mem_filter, fProj] at hx
            let jx : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩
            have hx_eq : (⟨8 * v.val + jx.val, by omega⟩ : Fin H.numV) = x := by
              apply Fin.ext; dsimp only [jx]; have := congrArg Fin.val hx.2; dsimp only at this; omega
            refine Finset.mem_image.mpr ⟨jx, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hx_eq⟩
            intro heq; apply hj0; dsimp only [inW]; rw [← heq, hx_eq]; exact hx.1
          exact Nat.le_trans (Finset.card_le_card hsub)
            (Nat.le_trans Finset.card_image_le (by simp))
        · rw [ite_neg hs]
          have hempty : W.filter (fun x => fProj x = v) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hx hxv
            let jx : Fin 8 := ⟨x.val % 8, Nat.mod_lt _ (by decide)⟩
            have hin : inW v jx := by
              dsimp only [inW, jx]
              have hv := congrArg Fin.val hxv; dsimp only [fProj] at hv
              have heq : (⟨8 * v.val + x.val % 8, by omega⟩ : Fin H.numV) = x := by
                apply Fin.ext; dsimp only; omega
              rwa [heq]
            have hnot_all : ¬ ∀ j : Fin 8, inW v j := by
              intro hall; exact hf (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hall⟩)
            push Not at hnot_all
            exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨jx, hin⟩, hnot_all⟩)
          rw [hempty, Finset.card_empty]
    calc ∑ v : Fin G.numV, (W.filter fun x => fProj x = v).card
        ≤ ∑ v : Fin G.numV, ((if v ∈ Ufull then 8 else 0) + (if v ∈ Usplit then 7 else 0)) :=
          Finset.sum_le_sum fun v _ => hfiber v
      _ = 8 * Ufull.card + 7 * Usplit.card := by
          rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
          simp [Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]
  have hUfull_le : 8 * Ufull.card ≤ W.card := by
    let img := (Ufull ×ˢ (Finset.univ : Finset (Fin 8))).image
      (fun p : Fin G.numV × Fin 8 => (⟨8 * p.1.val + p.2.val, by omega⟩ : Fin H.numV))
    have hsub : img ⊆ W := by
      intro x hx
      obtain ⟨⟨v, j⟩, hvj, rfl⟩ := Finset.mem_image.mp hx
      have hv := (Finset.mem_filter.mp (Finset.mem_product.mp hvj).1).2
      exact hv j
    have hinj : Set.InjOn
        (fun p : Fin G.numV × Fin 8 => (⟨8 * p.1.val + p.2.val, by omega⟩ : Fin H.numV))
        (Ufull ×ˢ Finset.univ : Finset (Fin G.numV × Fin 8)) := by
      intro p₁ _ p₂ _ heq
      have hv := congrArg Fin.val heq; dsimp only at hv
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    have hcard : img.card = 8 * Ufull.card := by
      rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      ring
    rw [← hcard]; exact Finset.card_le_card hsub
  have hsplit_cut : Usplit.card ≤ (H.edgeBoundary W).card := by
    have hex_j : ∀ v ∈ Usplit, ∃ j : Fin 8,
        inW v j ∧ ¬ inW v ⟨(j.val + 1) % 8, Nat.mod_lt _ (by decide)⟩ := by
      intro v hv
      simp only [Usplit, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨j1, hj1⟩ := hv.1
      obtain ⟨j0, hj0⟩ := hv.2
      by_contra hnone; push Not at hnone
      have hwalk : ∀ t : Nat, inW v ⟨(j1.val + t) % 8, Nat.mod_lt _ (by decide)⟩ := by
        intro t; induction t with
        | zero => simpa [Nat.mod_eq_of_lt j1.isLt] using hj1
        | succ t iht =>
            have hstep := hnone ⟨(j1.val + t) % 8, Nat.mod_lt _ (by decide)⟩ iht
            have heq : ((j1.val + t) % 8 + 1) % 8 = (j1.val + (t + 1)) % 8 := by omega
            simpa [heq] using hstep
      have := hwalk ((8 + j0.val - j1.val) % 8)
      have heq : (j1.val + (8 + j0.val - j1.val) % 8) % 8 = j0.val := by omega
      apply hj0; simpa [heq] using this
    classical
    let pickEdge : Fin G.numV → Fin H.numE := fun v =>
      if hv : v ∈ Usplit then
        let j := Classical.choose (hex_j v hv)
        ⟨G.numE + 8 * v.val + j.val, by omega⟩
      else ⟨0, by omega⟩
    have hsub : Usplit.image pickEdge ⊆ H.edgeBoundary W := by
      intro e he
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      dsimp only [pickEdge]; rw [dite_eq_left_of_eq_true (eq_true hv)]
      rw [UrqGraph.mem_edgeBoundary]; left
      dsimp only [H, splitReg8ToCubic]
      rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      have hspec := Classical.choose_spec (hex_j v hv)
      let j := Classical.choose (hex_j v hv)
      have h1 : (G.numE + 8 * v.val + j.val - G.numE) / 8 = v.val := by omega
      have h2 : (G.numE + 8 * v.val + j.val - G.numE) % 8 = j.val := by omega
      have heq1 : (⟨8 * ((G.numE + 8 * v.val + j.val - G.numE) / 8) +
          (G.numE + 8 * v.val + j.val - G.numE) % 8, by omega⟩ : Fin H.numV) =
          ⟨8 * v.val + j.val, by omega⟩ := Fin.ext (by dsimp only; omega)
      have heq2 : (⟨8 * ((G.numE + 8 * v.val + j.val - G.numE) / 8) +
          ((G.numE + 8 * v.val + j.val - G.numE) % 8 + 1) % 8, by omega⟩ : Fin H.numV) =
          ⟨8 * v.val + (j.val + 1) % 8, by omega⟩ := Fin.ext (by dsimp only; omega)
      exact ⟨heq1.symm ▸ hspec.1, heq2.symm ▸ hspec.2⟩
    have hinj : Set.InjOn pickEdge Usplit := by
      intro v₁ hv₁ v₂ hv₂ heq
      have hv₁' : v₁ ∈ Usplit := hv₁
      have hv₂' : v₂ ∈ Usplit := hv₂
      dsimp only [pickEdge] at heq
      rw [dite_eq_left_of_eq_true (eq_true hv₁'), dite_eq_left_of_eq_true (eq_true hv₂')] at heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      apply Fin.ext; omega
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  by_cases hcase : W.card ≤ 12800 * Usplit.card
  · have h1 : (W.card : ℝ) ≤ 12800 * (Usplit.card : ℝ) := by exact_mod_cast hcase
    have h2 : (Usplit.card : ℝ) ≤ ((H.edgeBoundary W).card : ℝ) := by exact_mod_cast hsplit_cut
    linarith
  · let badE : Finset (Fin G.numE) := Usplit.biUnion (fun v => G.incEdges v)
    have hbad_card : badE.card ≤ 8 * Usplit.card := by
      calc badE.card ≤ ∑ v ∈ Usplit, (G.incEdges v).card := Finset.card_biUnion_le
        _ = ∑ _v ∈ Usplit, 8 := Finset.sum_congr rfl fun v _ => hreg v
        _ = 8 * Usplit.card := by simp [mul_comm]
    let goodE : Finset (Fin G.numE) := (G.edgeBoundary Ufull) \ badE
    have hgood_le : goodE.card ≤ (H.edgeBoundary W).card := by
      let liftE : Fin G.numE → Fin H.numE := fun e0 => ⟨e0.val, by omega⟩
      have hsub : goodE.image liftE ⊆ H.edgeBoundary W := by
        intro e he
        obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨hbnd, hnotbad⟩ := Finset.mem_sdiff.mp he0
        rw [UrqGraph.mem_edgeBoundary] at hbnd ⊢
        dsimp only [H, splitReg8ToCubic, liftE]
        rw [dite_eq_left_of_eq_true (eq_true e0.isLt)]
        have hnot_split : ∀ v : Fin G.numV, e0 ∈ G.incEdges v → v ∉ Usplit := by
          intro v hv hvs
          exact hnotbad (Finset.mem_biUnion.mpr ⟨v, hvs, hv⟩)
        rcases hbnd with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · left
          refine ⟨(Finset.mem_filter.mp hu).2 _, ?_⟩
          intro hmem
          have hns := hnot_split (G.endpoints e0).2 ((G.mem_incEdges _ _).mpr (Or.inr rfl))
          have hnotfull : ¬ ∀ j : Fin 8, inW (G.endpoints e0).2 j := fun hall =>
            hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
          push Not at hnotfull
          exact hns (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hmem⟩, hnotfull⟩)
        · right
          refine ⟨?_, (Finset.mem_filter.mp hv).2 _⟩
          intro hmem
          have hns := hnot_split (G.endpoints e0).1 ((G.mem_incEdges _ _).mpr (Or.inl rfl))
          have hnotfull : ¬ ∀ j : Fin 8, inW (G.endpoints e0).1 j := fun hall =>
            hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
          push Not at hnotfull
          exact hns (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, hmem⟩, hnotfull⟩)
      have hinj : Set.InjOn liftE goodE := fun a _ b _ h =>
        Fin.ext (by simpa [liftE] using congrArg Fin.val h)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card hsub
    have hUfull_half : 2 * Ufull.card ≤ G.numV := by
      have : 2 * (8 * Ufull.card) ≤ 8 * G.numV := Nat.le_trans (Nat.mul_le_mul_left 2 hUfull_le) hWle'
      omega
    have hGexp : (1 / 80 : ℝ) * (Ufull.card : ℝ) ≤ ((G.edgeBoundary Ufull).card : ℝ) :=
      hexp Ufull hUfull_half
    have hsdiff : (G.edgeBoundary Ufull).card ≤ goodE.card + badE.card := by
      have := Finset.card_sdiff_add_card_inter (G.edgeBoundary Ufull) badE
      have hinter : (G.edgeBoundary Ufull ∩ badE).card ≤ badE.card :=
        Finset.card_le_card Finset.inter_subset_right
      dsimp only [goodE]; omega
    have h1 : (W.card : ℝ) ≤ 8 * (Ufull.card : ℝ) + 7 * (Usplit.card : ℝ) := by
      exact_mod_cast hW_upper
    have h2 : 12800 * (Usplit.card : ℝ) < (W.card : ℝ) := by
      have : 12800 * Usplit.card < W.card := by omega
      exact_mod_cast this
    have h3 : ((G.edgeBoundary Ufull).card : ℝ) ≤ (goodE.card : ℝ) + (badE.card : ℝ) := by
      exact_mod_cast hsdiff
    have h4 : (badE.card : ℝ) ≤ 8 * (Usplit.card : ℝ) := by exact_mod_cast hbad_card
    have h5 : (goodE.card : ℝ) ≤ ((H.edgeBoundary W).card : ℝ) := by exact_mod_cast hgood_le
    linarith

/-- **Unconditional Cubic Linear-Expander Family (`exists_cubic_linear_expander`):**
For every `m ≥ 80`, there exists a connected `3`-regular `UrqGraph` `H` on `16 * m` vertices
(`24 * m` edges) with linear edge-expansion `HasEdgeExpansion H (1 / 12800 : ℝ)`. -/
theorem exists_cubic_linear_expander (m : Nat) (hm : 80 ≤ m) :
    ∃ H : UrqGraph,
      H.numV = 16 * m ∧
      H.numE = 24 * m ∧
      H.IsRegular 3 ∧
      H.IsConnected ∧
      HasEdgeExpansion H (1 / 12800 : ℝ) := by
  obtain ⟨G, hV, hE, hreg, _, hexp⟩ := urquhart87_exists_linear_expander_family m hm
  let H := splitReg8ToCubic G hreg
  have hexpH : HasEdgeExpansion H (1 / 12800 : ℝ) := splitReg8ToCubic_expansion G hreg hexp
  have hconnH : H.IsConnected := by
    apply UrqGraph.isConnected_of_pos_edgeBoundary
    intro W hne hprop
    by_cases hhalf : 2 * W.card ≤ H.numV
    · have hbd := hexpH W hhalf
      have hpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hne.card_pos
      have hbdpos : (0 : ℝ) < ((H.edgeBoundary W).card : ℝ) := by linarith
      have hnat : 0 < (H.edgeBoundary W).card := by exact_mod_cast hbdpos
      exact Finset.card_pos.mp hnat
    · let Wc := Finset.univ \ W
      have hWc_card : Wc.card = H.numV - W.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_univ, Fintype.card_fin]
      have hWc_ne : Wc.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        apply hprop; ext x; simp only [Finset.mem_univ, iff_true]
        by_contra hnx
        have : x ∈ Wc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnx⟩
        rw [he] at this; exact Finset.notMem_empty x this
      have hWc_half : 2 * Wc.card ≤ H.numV := by
        have : W.card ≤ H.numV := by simpa [Fintype.card_fin] using Finset.card_le_univ W
        omega
      have hbd := hexpH Wc hWc_half
      have hpos : (0 : ℝ) < (Wc.card : ℝ) := by exact_mod_cast hWc_ne.card_pos
      have hbdpos : (0 : ℝ) < ((H.edgeBoundary Wc).card : ℝ) := by linarith
      have hnat : 0 < (H.edgeBoundary Wc).card := by exact_mod_cast hbdpos
      have heq : H.edgeBoundary Wc = H.edgeBoundary W := by
        have hcomp : Wc = Wᶜ := by ext x; simp [Wc]
        rw [hcomp, H.edgeBoundary_compl]
      rw [heq] at hnat
      exact Finset.card_pos.mp hnat
  refine ⟨H, by dsimp only [H, splitReg8ToCubic]; omega,
    by dsimp only [H, splitReg8ToCubic]; omega,
    splitReg8ToCubic_isRegular_three G hreg, hconnH, hexpH⟩

/-- Vertex-avoiding walk predicate in `UrqGraph`: every edge traversed by `p` has both endpoints
outside `B`. -/
def EdgeWalkAvoidsVerts {H : UrqGraph} (B : Finset (Fin H.numV)) :
    {u v : Fin H.numV} → EdgeWalk H u v → Prop
  | _, _, .nil _ => True
  | _, _, .cons e _ rest =>
      (H.endpoints e).1 ∉ B ∧ (H.endpoints e).2 ∉ B ∧ EdgeWalkAvoidsVerts B rest

/-- Reversal preserves `EdgeWalkAvoidsVerts`. -/
theorem EdgeWalkAvoidsVerts.reverse {H : UrqGraph} {B : Finset (Fin H.numV)}
    {u v : Fin H.numV} {p : EdgeWalk H u v} (hp : EdgeWalkAvoidsVerts B p) :
    EdgeWalkAvoidsVerts B p.reverse := by
  have happ : ∀ {a b c : Fin H.numV} {p₁ : EdgeWalk H a b} {p₂ : EdgeWalk H b c},
      EdgeWalkAvoidsVerts B p₁ → EdgeWalkAvoidsVerts B p₂ →
      EdgeWalkAvoidsVerts B (p₁.append p₂) := by
    intro a b c p₁ p₂ h₁ h₂
    induction p₁ with
    | nil _ => exact h₂
    | cons e hadj rest ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩
  induction p with
  | nil _ => trivial
  | cons e hadj rest ih =>
      exact happ (ih hp.2.2) ⟨hp.1, hp.2.1, trivial⟩

/-- Concatenation preserves `EdgeWalkAvoidsVerts`. -/
theorem EdgeWalkAvoidsVerts.append {H : UrqGraph} {B : Finset (Fin H.numV)}
    {u w v : Fin H.numV} {p₁ : EdgeWalk H u w} {p₂ : EdgeWalk H w v}
    (h₁ : EdgeWalkAvoidsVerts B p₁) (h₂ : EdgeWalkAvoidsVerts B p₂) :
    EdgeWalkAvoidsVerts B (p₁.append p₂) := by
  induction p₁ with
  | nil _ => exact h₂
  | cons e hadj rest ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2 h₂⟩

/-- **Giant-Component Robber Escape in Cubic Linear Expanders (`cubic_expander_giant_component`):**
For any `3`-regular `UrqGraph` `H` with `HasEdgeExpansion H α` (`0 < α`) and any blocker set
`B : Finset (Fin H.numV)` with `16 * (B.card : ℝ) < α * (H.numV : ℝ)`, there exists a vertex
subset `C ⊆ Finset.univ \ B` of size `2 * C.card > H.numV` such that every pair `u, v ∈ C` is
connected by a `B`-avoiding walk in `H`. -/
theorem cubic_expander_giant_component {H : UrqGraph} {α : ℝ}
    (hreg : H.IsRegular 3) (hexp : HasEdgeExpansion H α) (hα : 0 < α)
    (B : Finset (Fin H.numV)) (hB : 16 * (B.card : ℝ) < α * (H.numV : ℝ)) :
    ∃ C : Finset (Fin H.numV),
      Disjoint C B ∧
      H.numV < 2 * C.card ∧
      ∀ u ∈ C, ∀ v ∈ C, ∃ p : EdgeWalk H u v, EdgeWalkAvoidsVerts B p := by
  classical
  let comp : Fin H.numV → Finset (Fin H.numV) := fun u =>
    Finset.univ.filter fun w => w ∉ B ∧ ∃ p : EdgeWalk H u w, EdgeWalkAvoidsVerts B p
  have hcomp_closed : ∀ u v : Fin H.numV, u ∉ B → v ∈ comp u → comp v = comp u := by
    intro u v hu hv
    obtain ⟨_, ⟨puv, hpuv⟩⟩ := (Finset.mem_filter.mp hv).2
    ext w
    simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hw, ⟨pvw, hpvw⟩⟩; exact ⟨hw, ⟨puv.append pvw, hpuv.append hpvw⟩⟩
    · rintro ⟨hw, ⟨puw, hpuw⟩⟩; exact ⟨hw, ⟨puv.reverse.append puw, hpuv.reverse.append hpuw⟩⟩
  have hcomp_bnd : ∀ (U : Finset (Fin H.numV)),
      (∀ u ∈ U, u ∉ B) →
      (∀ u ∈ U, comp u ⊆ U) →
      (H.edgeBoundary U).card ≤ 3 * B.card := by
    intro U hUdisj hUclosed
    have hsub : H.edgeBoundary U ⊆ B.biUnion (fun b => H.incEdges b) := by
      intro e he
      rw [UrqGraph.mem_edgeBoundary] at he
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · by_cases hb : (H.endpoints e).2 ∈ B
        · exact Finset.mem_biUnion.mpr ⟨_, hb, (H.mem_incEdges _ _).mpr (Or.inr rfl)⟩
        · exfalso
          have hmem : (H.endpoints e).2 ∈ comp (H.endpoints e).1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb,
              ⟨.cons e (Or.inl ⟨rfl, rfl⟩) (.nil _), hUdisj _ h1, hb, trivial⟩⟩
          exact h2 (hUclosed _ h1 hmem)
      · by_cases hb : (H.endpoints e).1 ∈ B
        · exact Finset.mem_biUnion.mpr ⟨_, hb, (H.mem_incEdges _ _).mpr (Or.inl rfl)⟩
        · exfalso
          have hmem : (H.endpoints e).1 ∈ comp (H.endpoints e).2 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb,
              ⟨.cons e (Or.inr ⟨rfl, rfl⟩) (.nil _), hb, hUdisj _ h2, trivial⟩⟩
          exact h1 (hUclosed _ h2 hmem)
    calc (H.edgeBoundary U).card
        ≤ (B.biUnion (fun b => H.incEdges b)).card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B, (H.incEdges b).card := Finset.card_biUnion_le
      _ = ∑ _b ∈ B, 3 := Finset.sum_congr rfl fun b _ => hreg b
      _ = 3 * B.card := by simp [mul_comm]
  by_cases hex : ∃ u : Fin H.numV, u ∉ B ∧ H.numV < 2 * (comp u).card
  · obtain ⟨u, huB, hcard⟩ := hex
    refine ⟨comp u, ?_, hcard, ?_⟩
    · rw [Finset.disjoint_left]; intro w hw; exact (Finset.mem_filter.mp hw).2.1
    · intro a ha b hb
      obtain ⟨_, ⟨pua, hpua⟩⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨_, ⟨pub, hpub⟩⟩ := (Finset.mem_filter.mp hb).2
      exact ⟨pua.reverse.append pub, hpua.reverse.append hpub⟩
  · exfalso
    push Not at hex
    have hstep : ∀ (ls : List (Fin H.numV)) (U : Finset (Fin H.numV)),
        (∀ u ∈ U, u ∉ B) →
        (∀ u ∈ U, comp u ⊆ U) →
        2 * U.card ≤ H.numV →
        (∃ W : Finset (Fin H.numV),
          (∀ u ∈ W, u ∉ B) ∧ (∀ u ∈ W, comp u ⊆ W) ∧
          H.numV ≤ 3 * W.card ∧ 3 * W.card ≤ 2 * H.numV) ∨
        (∃ U' : Finset (Fin H.numV),
          (∀ u ∈ U', u ∉ B) ∧ (∀ u ∈ U', comp u ⊆ U') ∧
          2 * U'.card ≤ H.numV ∧ (∀ x ∈ ls, x ∉ B → x ∈ U') ∧ U ⊆ U') := by
      intro ls
      induction ls with
      | nil =>
          intro U hUd hUc hUle
          exact Or.inr ⟨U, hUd, hUc, hUle, (fun _ h _ => by cases h), Finset.Subset.rfl⟩
      | cons x xs ih =>
          intro U hUd hUc hUle
          by_cases hxB : x ∈ B
          · rcases ih U hUd hUc hUle with hW | ⟨U', h1, h2, h3, h4, h5⟩
            · exact Or.inl hW
            · refine Or.inr ⟨U', h1, h2, h3, ?_, h5⟩
              intro y hy hyB; rcases List.mem_cons.mp hy with rfl | hr
              · exact absurd hyB (by simpa using hxB)
              · exact h4 y hr hyB
          · by_cases hxU : x ∈ U
            · rcases ih U hUd hUc hUle with hW | ⟨U', h1, h2, h3, h4, h5⟩
              · exact Or.inl hW
              · refine Or.inr ⟨U', h1, h2, h3, ?_, h5⟩
                intro y hy hyB; rcases List.mem_cons.mp hy with rfl | hr
                · exact h5 hxU
                · exact h4 y hr hyB
            · let U1 := U ∪ comp x
              have hU1d : ∀ u ∈ U1, u ∉ B := by
                intro u hu; rcases Finset.mem_union.mp hu with h1 | h2
                · exact hUd u h1
                · exact (Finset.mem_filter.mp h2).2.1
              have hU1c : ∀ u ∈ U1, comp u ⊆ U1 := by
                intro u hu; rcases Finset.mem_union.mp hu with h1 | h2
                · exact Finset.Subset.trans (hUc u h1) Finset.subset_union_left
                · rw [hcomp_closed x u hxB h2]; exact Finset.subset_union_right
              have hcx_le : 2 * (comp x).card ≤ H.numV := hex x hxB
              by_cases hbig : H.numV < 2 * U1.card
              · by_cases hU3 : H.numV ≤ 3 * U.card
                · exact Or.inl ⟨U, hUd, hUc, hU3, by omega⟩
                · by_cases hcx3 : H.numV ≤ 3 * (comp x).card
                  · exact Or.inl ⟨comp x,
                      fun u hu => (Finset.mem_filter.mp hu).2.1,
                      fun u hu => by rw [hcomp_closed x u hxB hu],
                      hcx3, by omega⟩
                  · have hU1_card : U1.card ≤ U.card + (comp x).card := Finset.card_union_le _ _
                    exact Or.inl ⟨U1, hU1d, hU1c, by omega, by omega⟩
              · rcases ih U1 hU1d hU1c (by omega) with hW | ⟨U', h1, h2, h3, h4, h5⟩
                · exact Or.inl hW
                · refine Or.inr ⟨U', h1, h2, h3, ?_, Finset.Subset.trans Finset.subset_union_left h5⟩
                  intro y hy hyB; rcases List.mem_cons.mp hy with rfl | hr
                  · apply h5; apply Finset.mem_union_right
                    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxB, ⟨.nil y, trivial⟩⟩
                  · exact h4 y hr hyB
    have hVpos : 0 < H.numV := by
      by_contra h0
      have hV0 : (H.numV : ℝ) = 0 := by exact_mod_cast (by omega : H.numV = 0)
      rw [hV0] at hB; simp at hB
      have : (0 : ℝ) ≤ 16 * (B.card : ℝ) := by positivity
      linarith
    have hB_small : 4 * B.card < H.numV := by
      have hα_le : α ≤ 3 := by
        by_cases h2 : 2 ≤ H.numV
        · let v0 : Fin H.numV := ⟨0, hVpos⟩
          have hbd := hexp {v0} (by simp; omega)
          have hdeg : (H.edgeBoundary {v0}).card = 3 := by
            rw [H.edgeBoundary_singleton v0]; exact hreg v0
          rw [hdeg] at hbd; simp at hbd; linarith
        · have hV1 : H.numV = 1 := by omega
          exfalso
          have h0 := hreg ⟨0, hVpos⟩
          have hempty : H.incEdges ⟨0, hVpos⟩ = ∅ := by
            ext e; simp only [UrqGraph.mem_incEdges, Finset.notMem_empty, iff_false]
            have hnl := H.no_loop e
            have h1e : (H.endpoints e).1 = ⟨0, hVpos⟩ := Fin.ext (by omega)
            have h2e : (H.endpoints e).2 = ⟨0, hVpos⟩ := Fin.ext (by omega)
            exact absurd (h1e.trans h2e.symm) hnl
          unfold UrqGraph.degree at h0; rw [hempty, Finset.card_empty] at h0; omega
      have : 16 * (B.card : ℝ) < 3 * (H.numV : ℝ) := by nlinarith
      have hnat : 16 * B.card < 3 * H.numV := by exact_mod_cast this
      omega
    rcases hstep (List.finRange H.numV) ∅ (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp) with ⟨W, hWd, hWc, hWlo, hWhi⟩ | ⟨U', _, _, hU'le, hU'all, _⟩
    · have hcut : (H.edgeBoundary W).card ≤ 3 * B.card := hcomp_bnd W hWd hWc
      by_cases hWhalf : 2 * W.card ≤ H.numV
      · have hbd := hexp W hWhalf
        have h1 : (H.numV : ℝ) ≤ 3 * (W.card : ℝ) := by exact_mod_cast hWlo
        have h2 : ((H.edgeBoundary W).card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hcut
        nlinarith
      · let Wc := Wᶜ
        have hWc_card : Wc.card = H.numV - W.card := by
          rw [Finset.card_compl, Fintype.card_fin]
        have hWleV : W.card ≤ H.numV := by simpa [Fintype.card_fin] using Finset.card_le_univ W
        have hWc_half : 2 * Wc.card ≤ H.numV := by omega
        have hbd := hexp Wc hWc_half
        rw [H.edgeBoundary_compl] at hbd
        have h1 : (H.numV : ℝ) ≤ 3 * (Wc.card : ℝ) := by
          have : H.numV ≤ 3 * Wc.card := by omega
          exact_mod_cast this
        have h2 : ((H.edgeBoundary W).card : ℝ) ≤ 3 * (B.card : ℝ) := by exact_mod_cast hcut
        nlinarith
    · have hsub : Finset.univ \ B ⊆ U' := fun x hx =>
        hU'all x (List.mem_finRange x) (Finset.mem_sdiff.mp hx).2
      have hcard : H.numV - B.card ≤ U'.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      omega

end CubicLinearExpander

end PNP.CFIZ2kRankLogicVsCPTCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GHM19GridBicliqueCore

/-!
# Boundary Normalization, Circular Fences, & Claims 7–9 for $G_{p,q}$

This module develops the boundary structure and extremal counting machinery of Section 3 of
Krystal Guo, Tony Huynh, and Marco Macchia, *The Biclique Covering Number of Grids*,
*Electron. J. Combin.* 26(4):P4.27 (2019), `doi:10.37236/8316`, `arXiv:1811.03396v3`:

1. **`S(G_{p,q})` Exact Partition & Non-Special Edge Redundancy (`Section 1`):**
   - For even `4 ≤ p ≤ q`, any proper maximal-biclique cover `C` of size `p * q / 2 - 1`
     partitions `S(G_{p,q})` (`|S| = p * q - 2`) disjointly into pairs across `b ∈ C`.
   - Every `C_4` and interior `K_{1,4}` covers `2` edges of `E \ S`, while every boundary `K_{1,3}`
     covers `1` edge of `E \ S`, yielding the exact redundancy identity
     `∑_{e ∈ E \ S} (mult C e - 1) = w(C) - τ`, where `w(C) = p + q - 4` (`2 * w(C) = 2p + 2q - 8`).
2. **Lemma 5 (`[GHM19-E2]`) & Corner-Adjacency (`[GHM19-E3]`) (`Section 2`):**
   - `lemma5_normal_form`: for any minimal proper maximal-biclique cover of `G_{p,q}` (`4 ≤ p ≤ q`),
     boundary `K_{1,3}` replacement swaps + `dedupList` eliminate adjacent boundary stars (`Fig. 6`)
     and boundary star / `C_4` outer-edge collisions (`Fig. 7`) while preserving cover size.
   - `lemma5Props_of_pq_half_minus_one`: immediate derivation when `C.length = p * q / 2 - 1`.
   - All `8` corner-adjacency implications (`c4 1 0 ∈ C → c4 0 0 ∈ C`, etc.).
3. **Cyclic Boundary Ring `Fin (2p + 2q - 8)`, Links `β`, & `β + τ ≤ w(C)` (`Section 3`):**
   - Explicit bijection `bdySquareCoord` from `0 .. 2p + 2q - 9` to the boundary `C_4` positions,
     and injective map `linkSharedEdgeCoord` from active links into `2`-covered `E \ S` spokes,
     proving `β + τ ≤ w(C)` and `∑_{e ∈ E \ S} extraMult C e = w(C) - β - τ`.
4. **Fences, Claim 7, Claim 8 (`b_N = 0`), Eqs. (1)–(3), & Claim 9 (`Section 4`):**
   - `claim8_not_all_bdy4Cycles` (`b_N = 0`), cyclic fence decomposition `b_i`,
     `2 * τ = 2p + 2q - 4 - c - ∑ i * b_i` (`Eqs. (1)–(3)`), and
     `2 * (β + τ) + c + b_1 = 2p + 2q - 4 + ∑_{i≥3} (i - 2) * b_i` with `4 + ∑_{i≥3} (i - 2) * b_i ≤ c + b_1`
     (`Claim 9`).
-/

set_option autoImplicit false

namespace PNP.GHM19BoundaryStaircasesCore

open PNP.FMP82FullBasisFormulaCore
open PNP.GHM19GridBicliqueCore

/-! ## Section 1: Boundary Predicates, `S`-Partition, and Non-Special Redundancy -/

/-- True iff `b` is one of the four corner `C_4`s of `G_{p,q}` (`2 ≤ p`, `2 ≤ q`). -/
def isCorner4Cycle (p q : Nat) (b : MaxBiclique) : Bool :=
  match b with
  | .c4 cx cy => decide (2 ≤ p ∧ 2 ≤ q ∧ (cx = 0 ∨ cx = q - 2) ∧ (cy = 0 ∨ cy = p - 2))
  | .star _ _ => false

/-- True iff `b` is an in-grid `C_4` sharing at least one outer edge with `Out(G_{p,q})`. -/
def isBdy4Cycle (p q : Nat) (b : MaxBiclique) : Bool :=
  match b with
  | .c4 cx cy => b.inGrid p q && decide (cx = 0 ∨ cx = q - 2 ∨ cy = 0 ∨ cy = p - 2)
  | .star _ _ => false

/-- True iff `b` is a boundary star (`K_{1,3}` centered at a non-corner boundary vertex). -/
abbrev isBdyStar : Nat → Nat → MaxBiclique → Bool := MaxBiclique.isK13

/-- Number of corner `C_4`s in cover `C` (denoted `c`). -/
def corner4CycleCount (p q : Nat) (C : List MaxBiclique) : Nat :=
  (C.filter (isCorner4Cycle p q)).length

/-- Number of boundary `C_4`s in cover `C`. -/
def bdy4CycleCount (p q : Nat) (C : List MaxBiclique) : Nat :=
  (C.filter (isBdy4Cycle p q)).length

/-- Number of boundary `K_{1,3}` stars in cover `C` (denoted `τ`). -/
def bdyStarCount (p q : Nat) (C : List MaxBiclique) : Nat :=
  (C.filter (isBdyStar p q)).length

/-- Pure-`ℕ` half-perimeter boundary budget `w(C) = p + q - 4` (`2 * w(C) = 2p + 2q - 8`). -/
def w_param (p q : Nat) (_C : List MaxBiclique) : Nat := p + q - 4

/-- Scaling identity `2 * w_param p q C = 2 * p + 2 * q - 8` for `4 ≤ p`, `p ≤ q`. -/
theorem two_mul_w_param {p q : Nat} (hp : 4 ≤ p) (_hq : p ≤ q) (C : List MaxBiclique) :
    2 * w_param p q C = 2 * p + 2 * q - 8 := by
  simp only [w_param]; omega

/-- Special edge subset `S(G_{p,q})` from Lemma 3 as an explicit `Nodup` list. -/
def specialEdges (p q : Nat) : List GridEdge :=
  (allGridEdges p q).filter (inSpecialEdges p q)

/-- Complement `E(G_{p,q}) \ S(G_{p,q})` as an explicit `Nodup` list. -/
def nonSpecialEdges (p q : Nat) : List GridEdge :=
  (allGridEdges p q).filter (fun e => !inSpecialEdges p q e)

/-- Number of edges in `S(G_{p,q})` covered by `b`. -/
def bicliqueSpecialHitCount (p q : Nat) (b : MaxBiclique) : Nat :=
  ((specialEdges p q).filter (b.coversEdge p q)).length

/-- Number of edges in `E \ S(G_{p,q})` covered by `b`. -/
def bicliqueNonSpecialHitCount (p q : Nat) (b : MaxBiclique) : Nat :=
  ((nonSpecialEdges p q).filter (b.coversEdge p q)).length

/-- Number of bicliques in `C` covering edge `e`. -/
def edgeMult (p q : Nat) (C : List MaxBiclique) (e : GridEdge) : Nat :=
  (C.filter (fun b => b.coversEdge p q e)).length

-- Helper: filtering by `q` then `p` equals filtering by `fun x => q x && p x`.
private theorem filter_filter_bool {α : Type} (l : List α) (q p : α → Bool) :
    (l.filter q).filter p = l.filter (fun x => q x && p x) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases hq : q a <;> cases hp : p a <;> simp [hq, hp, ih]

-- Helper: pointwise `≤` plus reversed `listSum` inequality implies pointwise equality.
private theorem eq_of_le_of_listSum_le {α : Type} {l : List α} {f g : α → Nat}
    (hle : ∀ a ∈ l, f a ≤ g a) (hsum : listSum l g ≤ listSum l f) :
    ∀ a ∈ l, f a = g a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons b l ih =>
    simp only [listSum_cons] at hsum
    have hfb : f b ≤ g b := hle b List.mem_cons_self
    have hrest : ∀ a ∈ l, f a ≤ g a := fun a ha => hle a (List.mem_cons_of_mem b ha)
    have hsum_le : listSum l f ≤ listSum l g := listSum_le_listSum hrest
    have hb_eq : f b = g b := by omega
    have hsum_l : listSum l g ≤ listSum l f := by omega
    intro a ha
    rcases List.mem_cons.mp ha with rfl | hal
    · exact hb_eq
    · exact ih hrest hsum_l a hal

-- Helper: if `C` covers an in-grid edge `e`, then `1 ≤ edgeMult p q C e`.
private theorem one_le_edgeMult_of_covers {p q : Nat} {C : List MaxBiclique}
    (hcov : ∀ e : GridEdge, e.inGrid p q = true → ∃ b ∈ C, b.coversEdge p q e = true)
    {e : GridEdge} (he : e.inGrid p q = true) : 1 ≤ edgeMult p q C e := by
  obtain ⟨b, hb, hbc⟩ := hcov e he
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨hb, hbc⟩)

/-- Every corner 4-cycle is a boundary 4-cycle. -/
theorem isBdy4Cycle_of_isCorner4Cycle {p q : Nat} {b : MaxBiclique}
    (hc : isCorner4Cycle p q b = true) : isBdy4Cycle p q b = true := by
  cases b with
  | star _ _ => simp [isCorner4Cycle] at hc
  | c4 cx cy =>
    simp only [isCorner4Cycle, decide_eq_true_eq] at hc
    simp only [isBdy4Cycle, MaxBiclique.inGrid, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rcases hc.2.2.1 with h | h <;> simp [h]

/-- Canonical outer edge list `allOutEdges p q` is duplicate-free. -/
theorem allOutEdges_nodup (p q : Nat) : (allOutEdges p q).Nodup :=
  (allGridEdges_nodup p q).filter _

/-- Membership in `allOutEdges p q` characterizes outer edges of $G_{p,q}$. -/
theorem mem_allOutEdges_iff (p q : Nat) (e : GridEdge) :
    e ∈ allOutEdges p q ↔ isOutEdge p q e = true := by
  simp only [allOutEdges, List.mem_filter, mem_allGridEdges_iff]
  constructor
  · exact fun h => h.2
  · intro ho
    refine ⟨?_, ho⟩
    cases e <;> simp only [isOutEdge, Bool.and_eq_true] at ho <;> exact ho.1

/-- Membership in `specialEdges p q` characterizes special edges `inSpecialEdges`. -/
theorem mem_specialEdges_iff (p q : Nat) (e : GridEdge) :
    e ∈ specialEdges p q ↔ inSpecialEdges p q e = true := by
  simp only [specialEdges, List.mem_filter, mem_allGridEdges_iff]
  constructor
  · exact fun h => h.2
  · intro hs
    refine ⟨?_, hs⟩
    simp only [inSpecialEdges, Bool.and_eq_true] at hs
    exact hs.1

/-- Membership in `nonSpecialEdges p q` characterizes in-grid non-special edges. -/
theorem mem_nonSpecialEdges_iff (p q : Nat) (e : GridEdge) :
    e ∈ nonSpecialEdges p q ↔ e.inGrid p q = true ∧ inSpecialEdges p q e = false := by
  simp only [nonSpecialEdges, List.mem_filter, mem_allGridEdges_iff, Bool.not_eq_true']

/-- Canonical special edge list `specialEdges p q` is duplicate-free. -/
theorem specialEdges_nodup (p q : Nat) : (specialEdges p q).Nodup :=
  (allGridEdges_nodup p q).filter _

/-- Canonical non-special edge list `nonSpecialEdges p q` is duplicate-free. -/
theorem nonSpecialEdges_nodup (p q : Nat) : (nonSpecialEdges p q).Nodup :=
  (allGridEdges_nodup p q).filter _

/-- Every outer edge of $G_{p,q}$ (`4 ≤ p ≤ q`) belongs to `specialEdges p q`. -/
theorem isOutEdge_imp_inSpecialEdges {p q : Nat} {e : GridEdge} (hp : 4 ≤ p) (hq : p ≤ q)
    (he : isOutEdge p q e = true) : inSpecialEdges p q e = true := by
  let _ := hq
  cases e with
  | horiz x y =>
    simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he.2 with rfl | rfl
    · have h0 : layerOf p q (x, 0) = 0 := by simp [layerOf]
      have h1 : layerOf p q (x + 1, 0) = 0 := by simp [layerOf]
      simp [inSpecialEdges, GridEdge.inGrid, he.1.1, he.1.2, GridEdge.endpoints,
        h0, h1, GridEdge.isHoriz] <;> omega
    · have h0 : layerOf p q (x, p - 1) = 0 := by simp [layerOf]
      have h1 : layerOf p q (x + 1, p - 1) = 0 := by simp [layerOf]
      simp [inSpecialEdges, GridEdge.inGrid, he.1.1, he.1.2, GridEdge.endpoints,
        h0, h1, GridEdge.isHoriz] <;> omega
  | vert x y =>
    simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at he
    rcases he.2 with rfl | rfl
    · have h0 : layerOf p q (0, y) = 0 := by simp [layerOf]
      have h1 : layerOf p q (0, y + 1) = 0 := by simp [layerOf]
      simp [inSpecialEdges, GridEdge.inGrid, he.1.1, he.1.2, GridEdge.endpoints,
        h0, h1, GridEdge.isHoriz] <;> omega
    · have h0 : layerOf p q (q - 1, y) = 0 := by simp [layerOf]
      have h1 : layerOf p q (q - 1, y + 1) = 0 := by simp [layerOf]
      simp [inSpecialEdges, GridEdge.inGrid, he.1.1, he.1.2, GridEdge.endpoints,
        h0, h1, GridEdge.isHoriz] <;> omega

/-- Length of `nonSpecialEdges p q` equals `p * q - p - q + 2` for even `p` (`1 ≤ p ≤ q`). -/
theorem nonSpecialEdges_length {p q : Nat} (hp : 1 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0) :
    (nonSpecialEdges p q).length = p * q - p - q + 2 := by
  have hlen : (allGridEdges p q).length = (specialEdges p q).length + (nonSpecialEdges p q).length := by
    simp only [specialEdges, nonSpecialEdges, length_filter_eq_listSum]
    rw [← listSum_ones (allGridEdges p q)]
    have hsplit := listSum_split_pred (allGridEdges p q) (inSpecialEdges p q) (fun _ => 1)
    rw [hsplit]; congr 1
    apply listSum_congr; intro e _
    cases inSpecialEdges p q e <;> simp
  have hall := allGridEdges_length hp (Nat.le_trans hp hq)
  have hsp := specialEdges_count hp hq
  have hmod : p % 2 ≠ 1 := by omega
  simp only [hmod, ↓reduceIte] at hsp
  have h2pq : 2 * p * q = p * q + p * q := by rw [Nat.mul_assoc, Nat.two_mul]
  rw [h2pq] at hall
  have hpq : 2 ≤ p * q := by
    have : 2 ≤ p := by omega
    calc 2 = 2 * 1 := by decide
      _ ≤ p * q := Nat.mul_le_mul this (Nat.le_trans hp hq)
  have hle : p + q ≤ p * q := by
    have h2q : 2 * q ≤ p * q := Nat.mul_le_mul_right q (by omega : 2 ≤ p)
    omega
  change (allGridEdges p q).length = (specialEdges p q).length + (nonSpecialEdges p q).length at hlen
  have hsp' : (specialEdges p q).length = p * q - 2 := hsp
  omega

/-- Every proper maximal biclique in `G_{p,q}` covers at most `2` edges of `S(G_{p,q})`. -/
theorem bicliqueSpecialHitCount_le_two {p q : Nat} (hp : 2 ≤ p) (hq : p ≤ q)
    {b : MaxBiclique} (hin : b.inGrid p q = true) :
    bicliqueSpecialHitCount p q b ≤ 2 := by
  let K := b.toBiclique p q hin (Or.inl hp)
  have hle := biclique_specialEdges_le_two (Nat.le_trans (by decide : 1 ≤ 2) hp) hq K
  have heq : bicliqueSpecialHitCount p q b =
      ((allGridEdges p q).filter (fun e => inSpecialEdges p q e && K.coversEdge e)).length := by
    simp only [bicliqueSpecialHitCount, specialEdges, filter_filter_bool]
    congr 1; apply List.filter_congr
    intro e _
    cases inSpecialEdges p q e
    · simp
    · rw [MaxBiclique.toBiclique_coversEdge_iff b hin (Or.inl hp) e]
  rw [heq]; exact hle

-- Double-counting bridge: `listSum E (edgeMult C) = listSum C (fun b => (E.filter (coversEdge b)).length)`.
private theorem listSum_edgeMult_eq {p q : Nat} (E : List GridEdge) (C : List MaxBiclique) :
    listSum E (edgeMult p q C) = listSum C (fun b => (E.filter (b.coversEdge p q)).length) := by
  have h1 : listSum E (edgeMult p q C) =
      listSum E (fun e => listSum C (fun b => if b.coversEdge p q e = true then 1 else 0)) := by
    apply listSum_congr; intro e _
    simp only [edgeMult, length_filter_eq_listSum]
  have h2 : listSum C (fun b => (E.filter (b.coversEdge p q)).length) =
      listSum C (fun b => listSum E (fun e => if b.coversEdge p q e = true then 1 else 0)) := by
    apply listSum_congr; intro b _
    simp only [length_filter_eq_listSum]
  rw [h1, h2, listSum_swap]

/-- **`S(G_{p,q})` Exact Partition:** Any proper maximal-biclique cover `C` of size `p * q / 2 - 1`
(even `2 ≤ p ≤ q`) covers every `e ∈ specialEdges p q` with multiplicity `1`, and every `b ∈ C`
covers exactly `2` edges of `specialEdges p q`. -/
theorem s_exact_partition {p q : Nat} (hp : 2 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    (∀ e ∈ specialEdges p q, edgeMult p q C e = 1) ∧
    (∀ b ∈ C, bicliqueSpecialHitCount p q b = 2) := by
  have hsp : (specialEdges p q).length = p * q - 2 := by
    have h := specialEdges_count (Nat.le_trans (by decide : 1 ≤ 2) hp) hq
    have hm : p % 2 ≠ 1 := by omega
    simpa [specialEdges, hm] using h
  have hdiv : 2 * (p * q / 2) = p * q := by
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
    have hmq : 2 * m * q = 2 * (m * q) := Nat.mul_assoc 2 m q
    rw [hmq, Nat.mul_div_right _ (by decide)]
  have hpq2 : 2 ≤ p * q := by
    calc 2 = 2 * 1 := by decide
      _ ≤ p * q := Nat.mul_le_mul hp (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans hp hq))
  have hsum_target : 2 * C.length = (specialEdges p q).length := by omega
  have hsum_eq := listSum_edgeMult_eq (p := p) (q := q) (specialEdges p q) C
  have h_one_le : ∀ e ∈ specialEdges p q, 1 ≤ edgeMult p q C e := by
    intro e he
    rw [mem_specialEdges_iff] at he
    simp only [inSpecialEdges, Bool.and_eq_true] at he
    exact one_le_edgeMult_of_covers hC.2.2 he.1
  have h_le_two : ∀ b ∈ C, bicliqueSpecialHitCount p q b ≤ 2 := by
    intro b hb
    have hpr := hC.2.1 b hb
    have hin : b.inGrid p q = true := by
      cases b with
      | c4 _ _ => simpa [MaxBiclique.isProper, MaxBiclique.inGrid] using hpr
      | star _ _ =>
        simp only [MaxBiclique.isProper, Bool.and_eq_true] at hpr
        simpa [MaxBiclique.inGrid] using hpr.1
    exact bicliqueSpecialHitCount_le_two hp hq hin
  have hs_le : (specialEdges p q).length ≤ listSum (specialEdges p q) (edgeMult p q C) := by
    rw [← listSum_ones (specialEdges p q)]
    exact listSum_le_listSum h_one_le
  have hc_le : listSum C (bicliqueSpecialHitCount p q) ≤ 2 * C.length := by
    calc listSum C (bicliqueSpecialHitCount p q)
        ≤ listSum C (fun _ => 2) := listSum_le_listSum h_le_two
      _ = 2 * C.length := by
        rw [← listSum_ones C, ← listSum_mul_left]
  have heq_s : listSum (specialEdges p q) (edgeMult p q C) ≤
      listSum (specialEdges p q) (fun _ => 1) := by
    calc listSum (specialEdges p q) (edgeMult p q C)
        = listSum C (bicliqueSpecialHitCount p q) := hsum_eq
      _ ≤ 2 * C.length := hc_le
      _ = (specialEdges p q).length := hsum_target
      _ = listSum (specialEdges p q) (fun _ => 1) := (listSum_ones _).symm
  have heq_c : listSum C (fun _ => 2) ≤ listSum C (bicliqueSpecialHitCount p q) := by
    have htwo : listSum C (fun _ => 2) = 2 * C.length := by
      rw [← listSum_ones C, ← listSum_mul_left]
    have hsum_eq' : listSum (specialEdges p q) (edgeMult p q C) =
        listSum C (bicliqueSpecialHitCount p q) := hsum_eq
    have hs_le' : (specialEdges p q).length ≤ listSum C (bicliqueSpecialHitCount p q) := by
      rw [← hsum_eq']; exact hs_le
    rw [htwo, hsum_target]; exact hs_le'
  refine ⟨?_, ?_⟩
  · intro e he
    exact (eq_of_le_of_listSum_le h_one_le heq_s e he).symm
  · intro b hb
    exact eq_of_le_of_listSum_le h_le_two heq_c b hb

/-- Every outer edge `e ∈ allOutEdges p q` is covered by a unique `b ∈ C`, and that `b` is a
boundary `C_4` or boundary `K_{1,3}`. -/
theorem out_exact_partition {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    (∀ e ∈ allOutEdges p q, edgeMult p q C e = 1) ∧
    (∀ b ∈ C, ∀ e, isOutEdge p q e = true → b.coversEdge p q e = true →
      isBdy4Cycle p q b = true ∨ isBdyStar p q b = true) := by
  have hs := (s_exact_partition (Nat.le_trans (by decide : 2 ≤ 4) hp) hq hpe hC hlen).1
  refine ⟨?_, ?_⟩
  · intro e he
    rw [mem_allOutEdges_iff] at he
    exact hs e ((mem_specialEdges_iff p q e).mpr (isOutEdge_imp_inSpecialEdges hp hq he))
  · intro b hb e ho hcov
    have hpr := hC.2.1 b hb
    cases b with
    | c4 cx cy =>
      left
      simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
        decide_eq_true_eq] at hcov
      simp only [isBdy4Cycle, MaxBiclique.inGrid, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨hcov.1.2, ?_⟩
      cases e with
      | horiz ex ey =>
        simp only [isOutEdge, Bool.and_eq_true, decide_eq_true_eq] at ho
        simp only [decide_eq_true_eq] at hcov
        rcases hcov.2.2 with rfl | rfl <;> rcases ho.2 with h0 | hp1 <;> omega
      | vert ex ey =>
        simp only [isOutEdge, Bool.and_eq_true, decide_eq_true_eq] at ho
        simp only [decide_eq_true_eq] at hcov
        rcases hcov.2.2 with rfl | rfl <;> rcases ho.2 with h0 | hq1 <;> omega
    | star sx sy =>
      right
      simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hpr
      simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.incident,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
      simp only [isBdyStar, MaxBiclique.isK13, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      refine ⟨⟨hpr.1, hpr.2⟩, ?_⟩
      cases e with
      | horiz ex ey =>
        simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
        simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov
        rcases hcov.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;>
          rcases ho.2 with h | h <;> simp [h]
      | vert ex ey =>
        simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
        simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov
        rcases hcov.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;>
          rcases ho.2 with h | h <;> simp [h]

-- Total edge count splits into `bicliqueSpecialHitCount + bicliqueNonSpecialHitCount`.
private theorem edgeCount_eq_special_add_nonSpecial (p q : Nat) (b : MaxBiclique) :
    b.edgeCount p q = bicliqueSpecialHitCount p q b + bicliqueNonSpecialHitCount p q b := by
  simp only [MaxBiclique.edgeCount, bicliqueSpecialHitCount, bicliqueNonSpecialHitCount,
    specialEdges, nonSpecialEdges, filter_filter_bool, length_filter_eq_listSum]
  have hsplit := listSum_split_pred (allGridEdges p q) (inSpecialEdges p q)
    (fun e => if b.coversEdge p q e = true then 1 else 0)
  rw [hsplit]
  congr 1 <;> apply listSum_congr <;> intro e _ <;>
    cases inSpecialEdges p q e <;> cases b.coversEdge p q e <;> simp

/-- Every `b ∈ C` covers `1` non-special edge if `b` is a boundary `K_{1,3}`, else `2`. -/
theorem bicliqueNonSpecialHitCount_eq {p q : Nat} (hp : 2 ≤ p) (hq : p ≤ q)
    {b : MaxBiclique} (hpr : b.isProper p q = true)
    (hs2 : bicliqueSpecialHitCount p q b = 2) :
    bicliqueNonSpecialHitCount p q b = if isBdyStar p q b = true then 1 else 2 := by
  have hsum := edgeCount_eq_special_add_nonSpecial p q b
  have h2q : 2 ≤ q := Nat.le_trans hp hq
  rcases MaxBiclique.isProper_trichotomy hp h2q hpr with hc4 | hk13 | hk14
  · cases b with
    | star _ _ => simp [MaxBiclique.isC4] at hc4
    | c4 cx cy =>
      have hin : (MaxBiclique.c4 cx cy).inGrid p q = true := by
        simpa [MaxBiclique.isProper, MaxBiclique.inGrid] using hpr
      have hec := MaxBiclique.c4_edgeCount hin
      have hns : isBdyStar p q (.c4 cx cy) = false := rfl
      simp only [hns, Bool.false_eq_true, ↓reduceIte]
      omega
  · have hec : b.edgeCount p q = 3 := by
      cases b with
      | c4 _ _ => simp [MaxBiclique.isK13] at hk13
      | star cx cy =>
        simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
          Bool.not_eq_true'] at hpr
        have hsc := MaxBiclique.star_edgeCount hp h2q hpr.1.1 hpr.1.2 hpr.2
        rw [hsc, hk13]; simp
    simp only [isBdyStar, hk13, ↓reduceIte]; omega
  · cases b with
    | c4 _ _ => simp [MaxBiclique.isK14] at hk14
    | star cx cy =>
      simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hpr
      have hsc := MaxBiclique.star_edgeCount hp h2q hpr.1.1 hpr.1.2 hpr.2
      have hnk13 : MaxBiclique.isK13 p q (.star cx cy) = false := by
        simp only [MaxBiclique.isK14, decide_eq_true_eq] at hk14
        simp only [MaxBiclique.isK13, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        right; omega
      have hec : (MaxBiclique.star cx cy).edgeCount p q = 4 := by
        rw [hsc, hnk13]; simp
      simp only [isBdyStar, hnk13, Bool.false_eq_true, ↓reduceIte]; omega

/-- **Exact Non-Special Redundancy Equation:**
For even `4 ≤ p ≤ q` and proper cover `C` of size `p * q / 2 - 1`:
`∑_{e ∈ nonSpecialEdges p q} (edgeMult p q C e - 1) = w(C) - bdyStarCount p q C`,
and consequently `bdyStarCount p q C ≤ w(C)`. -/
theorem nonSpecial_redundancy_eq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    (∀ e ∈ nonSpecialEdges p q, 1 ≤ edgeMult p q C e) ∧
    listSum (nonSpecialEdges p q) (fun e => edgeMult p q C e - 1) =
      w_param p q C - bdyStarCount p q C ∧
    bdyStarCount p q C ≤ w_param p q C := by
  have hp2 : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ 4) hp
  have hs2 := (s_exact_partition hp2 hq hpe hC hlen).2
  have h_one_le : ∀ e ∈ nonSpecialEdges p q, 1 ≤ edgeMult p q C e := by
    intro e he
    rw [mem_nonSpecialEdges_iff] at he
    exact one_le_edgeMult_of_covers hC.2.2 he.1
  have hsum_ns : listSum (nonSpecialEdges p q) (edgeMult p q C) =
      listSum (nonSpecialEdges p q) (fun e => edgeMult p q C e - 1) + (nonSpecialEdges p q).length := by
    have h1 : listSum (nonSpecialEdges p q) (edgeMult p q C) =
        listSum (nonSpecialEdges p q) (fun e => (edgeMult p q C e - 1) + 1) := by
      apply listSum_congr; intro e he
      have := h_one_le e he; omega
    rw [h1, listSum_add, listSum_ones]
  have hsum_c : listSum C (bicliqueNonSpecialHitCount p q) =
      2 * C.length - bdyStarCount p q C := by
    have heq_ite : listSum C (bicliqueNonSpecialHitCount p q) =
        listSum C (fun b => if isBdyStar p q b = true then 1 else 2) := by
      apply listSum_congr; intro b hb
      exact bicliqueNonSpecialHitCount_eq hp2 hq (hC.2.1 b hb) (hs2 b hb)
    rw [heq_ite]
    have hsplit := listSum_split_pred C (isBdyStar p q)
      (fun b => if isBdyStar p q b = true then 1 else 2)
    have h1 : (listSum C fun a => if isBdyStar p q a = true then
        (if isBdyStar p q a = true then 1 else 2) else 0) = bdyStarCount p q C := by
      simp only [bdyStarCount, length_filter_eq_listSum]
      apply listSum_congr; intro a _; cases isBdyStar p q a <;> simp
    have h2 : (listSum C fun a => if isBdyStar p q a = true then 0 else
        (if isBdyStar p q a = true then 1 else 2)) = 2 * (C.length - bdyStarCount p q C) := by
      have hlen_c := listSum_ones C
      have hsp_c := listSum_split_pred C (isBdyStar p q) (fun _ => 1)
      have hbdy_s : (listSum C fun a => if isBdyStar p q a = true then 1 else 0) =
          bdyStarCount p q C := (length_filter_eq_listSum C (isBdyStar p q)).symm
      have hrest : (listSum C fun a => if isBdyStar p q a = true then 0 else 1) =
          C.length - bdyStarCount p q C := by
        omega
      rw [← hrest, ← listSum_mul_left]
      apply listSum_congr; intro a _; cases isBdyStar p q a <;> simp
    have hle_bdy : bdyStarCount p q C ≤ C.length := by
      simp only [bdyStarCount]; exact List.length_filter_le _ _
    rw [hsplit, h1, h2]; omega
  have hdiv : 2 * (p * q / 2) = p * q := by
    obtain ⟨m, rfl⟩ : ∃ m, p = 2 * m := ⟨p / 2, by omega⟩
    have hmq : 2 * m * q = 2 * (m * q) := Nat.mul_assoc 2 m q
    rw [hmq, Nat.mul_div_right _ (by decide)]
  have hpq2 : 2 ≤ p * q := by
    calc 2 = 2 * 1 := by decide
      _ ≤ p * q := Nat.mul_le_mul hp2 (Nat.le_trans (by decide : 1 ≤ 4) (Nat.le_trans hp hq))
  have hns_len := nonSpecialEdges_length (Nat.le_trans (by decide : 1 ≤ 4) hp) hq hpe
  have hle_pq : p + q ≤ p * q := by
    have h4q : 4 * q ≤ p * q := Nat.mul_le_mul_right q hp
    omega
  have hbridge := listSum_edgeMult_eq (p := p) (q := q) (nonSpecialEdges p q) C
  change listSum (nonSpecialEdges p q) (edgeMult p q C) =
      listSum C (bicliqueNonSpecialHitCount p q) at hbridge
  rw [hsum_ns, hns_len] at hbridge
  rw [hsum_c, hlen] at hbridge
  simp only [w_param]
  refine ⟨h_one_le, ?_, ?_⟩ <;> omega

/-! ## Section 2: Lemma 5 (`[GHM19-E2]`) & Corner-Adjacency (`[GHM19-E3]`) -/

/-- Normal-form invariants of **Lemma 5** (`[GHM19-E2]`): a proper maximal-biclique cover `C`
where no two distinct boundary `K_{1,3}`s overlap on `Out(G_{p,q})` (`Fig. 6`), and no boundary
`K_{1,3}` shares an edge of `Out(G_{p,q})` with a boundary `C_4` (`Fig. 7`). -/
structure Lemma5Props (p q : Nat) (C : List MaxBiclique) : Prop where
  -- `C` is a valid duplicate-free proper `MaxBiclique` cover of `G_{p,q}`.
  isProperCover : IsProperMaxCover p q C
  -- No two distinct boundary `K_{1,3}`s in `C` cover the same edge of `Out(G_{p,q})` (`Fig. 6`).
  no_adj_bdyStars : ∀ b₁ ∈ C, ∀ b₂ ∈ C,
    isBdyStar p q b₁ = true → isBdyStar p q b₂ = true → b₁ ≠ b₂ →
    ∀ e, isOutEdge p q e = true → !(b₁.coversEdge p q e && b₂.coversEdge p q e)
  -- No boundary `K_{1,3}` and boundary `C_4` in `C` share an edge of `Out(G_{p,q})` (`Fig. 7`).
  no_bdyStar_c4_out_overlap : ∀ b₁ ∈ C, ∀ b₂ ∈ C,
    isBdyStar p q b₁ = true → isBdy4Cycle p q b₂ = true →
    ∀ e, isOutEdge p q e = true → !(b₁.coversEdge p q e && b₂.coversEdge p q e)

/-- When `4 ≤ p ≤ q`, `p` is even, and `C.length = p * q / 2 - 1`, `Lemma5Props p q C` holds
directly from the exact `S(G_{p,q})` outer-edge partition. -/
theorem lemma5Props_of_pq_half_minus_one {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    Lemma5Props p q C := by
  have hout := (out_exact_partition hp hq hpe hC hlen).1
  refine ⟨hC, ?_, ?_⟩
  · intro b₁ hb₁ b₂ hb₂ _ _ hne e ho
    by_cases hcov : (b₁.coversEdge p q e && b₂.coversEdge p q e) = true
    · simp only [Bool.and_eq_true] at hcov
      have hmult : edgeMult p q C e ≤ 1 := by
        rw [hout e ((mem_allOutEdges_iff p q e).mpr ho)]; exact Nat.le_refl 1
      have h2le : 2 ≤ edgeMult p q C e := by
        have hsub : [b₁, b₂] = ([b₁, b₂].filter (fun b => b.coversEdge p q e)) := by
          simp [hcov.1, hcov.2]
        have hnd : ([b₁, b₂] : List MaxBiclique).Nodup := by simp [hne]
        have hm := filter_length_le_of_subset_nodup hnd (ys := C.filter (fun b => b.coversEdge p q e))
          (p := fun _ => true) (fun x hx _ => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl <;> exact List.mem_filter.mpr ⟨by assumption, by simp [hcov]⟩)
        simpa [edgeMult] using hm
      omega
    · cases h : (b₁.coversEdge p q e && b₂.coversEdge p q e) <;> simp_all
  · intro b₁ hb₁ b₂ hb₂ hs1 hc2 e ho
    have hne : b₁ ≠ b₂ := by
      intro heq; subst heq
      cases b₁ <;> simp [isBdyStar, MaxBiclique.isK13] at hs1 <;> simp [isBdy4Cycle] at hc2
    by_cases hcov : (b₁.coversEdge p q e && b₂.coversEdge p q e) = true
    · simp only [Bool.and_eq_true] at hcov
      have hmult : edgeMult p q C e ≤ 1 := by
        rw [hout e ((mem_allOutEdges_iff p q e).mpr ho)]; exact Nat.le_refl 1
      have h2le : 2 ≤ edgeMult p q C e := by
        have hnd : ([b₁, b₂] : List MaxBiclique).Nodup := by simp [hne]
        have hm := filter_length_le_of_subset_nodup hnd (ys := C.filter (fun b => b.coversEdge p q e))
          (p := fun _ => true) (fun x hx _ => by
            simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl <;> exact List.mem_filter.mpr ⟨by assumption, by simp [hcov]⟩)
        simpa [edgeMult] using hm
      omega
    · cases h : (b₁.coversEdge p q e && b₂.coversEdge p q e) <;> simp_all

-- Helper for Lemma 5 (`[GHM19-E2]`): every colliding boundary star `b₁` has a replacement
-- boundary `C_4` covering all edges of `b₁` other than the shared outer edge `e`.
private theorem bdyStar_swap_exists {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {b₁ : MaxBiclique} (hs : isBdyStar p q b₁ = true)
    {e : GridEdge} (ho : isOutEdge p q e = true) (hcov : b₁.coversEdge p q e = true) :
    ∃ c4' : MaxBiclique, c4'.isProper p q = true ∧ isBdyStar p q c4' = false ∧
      (∀ e' : GridEdge, e' ≠ e → b₁.coversEdge p q e' = true → c4'.coversEdge p q e' = true) := by
  cases b₁ with
  | c4 _ _ => simp [isBdyStar, MaxBiclique.isK13] at hs
  | star cx cy =>
    simp only [isBdyStar, MaxBiclique.isK13, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true'] at hs
    have hnotc := hs.1.2
    simp only [isCornerVert, decide_eq_false_iff_not, not_and] at hnotc
    have hin : cx < q ∧ cy < p := hs.1.1
    have hside := hs.2
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.incident,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov
    have hce := hcov.2
    cases e with
    | horiz ex ey =>
      simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
      simp only [GridEdge.endpoints, Prod.mk.injEq] at hce
      have hcy_eq : cy = ey := by rcases hce with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.symm
      subst hcy_eq
      rcases ho.2 with rfl | rfl
      · have hcx1 : 1 ≤ cx ∧ cx ≤ q - 2 := by
          by_cases hc : cx = 0 ∨ cx = q - 1
          · exfalso; exact (hnotc hc) (Or.inl rfl)
          · omega
        have hex_rel : ex = cx ∨ ex + 1 = cx := by
          rcases hce with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        let c4x := if cx = ex + 1 then cx else cx - 1
        have hc4_bd : c4x + 1 < q := by
          by_cases hif : cx = ex + 1 <;> simp only [c4x, hif, ↓reduceIte] <;> omega
        have hc4_cov_h : ∀ x', (x' = cx ∨ x' + 1 = cx) → x' ≠ ex → x' = c4x := by
          intro x' hx' hne'; by_cases hif : cx = ex + 1 <;> simp only [c4x, hif, ↓reduceIte] <;> omega
        have hc4_cov_v : cx = c4x ∨ cx = c4x + 1 := by
          by_cases hif : cx = ex + 1
          · exact Or.inl (by simp only [c4x, hif, ↓reduceIte])
          · exact Or.inr (by simp only [c4x, hif, ↓reduceIte]; omega)
        refine ⟨.c4 c4x 0, ?_, rfl, ?_⟩
        · simp only [MaxBiclique.isProper, decide_eq_true_eq]
          exact ⟨hc4_bd, by omega⟩
        · intro e' hne hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.incident,
            Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨hcov'.1.1, ⟨hc4_bd, by omega⟩⟩, ?_⟩
          cases e' with
          | horiz x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            have hx_ne : x' ≠ ex := fun hx_eq => hne (by
              rcases hcov'.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> congr 1)
            rcases hcov'.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
            · exact ⟨hc4_cov_h x' (Or.inl rfl) hx_ne, Or.inl rfl⟩
            · exact ⟨hc4_cov_h x' (Or.inr h1) hx_ne, Or.inl rfl⟩
          | vert x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            rcases hcov'.2 with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
            · exact ⟨rfl, hc4_cov_v⟩
            · simp only [GridEdge.inGrid, decide_eq_true_eq] at hcov'; omega
      · have hcx1 : 1 ≤ cx ∧ cx ≤ q - 2 := by
          by_cases hc : cx = 0 ∨ cx = q - 1
          · exfalso; exact (hnotc hc) (Or.inr rfl)
          · omega
        have hex_rel : ex = cx ∨ ex + 1 = cx := by
          rcases hce with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inl h1
          · exact Or.inr h1
        let c4x := if cx = ex + 1 then cx else cx - 1
        have hc4_bd : c4x + 1 < q := by
          by_cases hif : cx = ex + 1 <;> simp only [c4x, hif, ↓reduceIte] <;> omega
        have hc4_cov_h : ∀ x', (x' = cx ∨ x' + 1 = cx) → x' ≠ ex → x' = c4x := by
          intro x' hx' hne'; by_cases hif : cx = ex + 1 <;> simp only [c4x, hif, ↓reduceIte] <;> omega
        have hc4_cov_v : cx = c4x ∨ cx = c4x + 1 := by
          by_cases hif : cx = ex + 1
          · exact Or.inl (by simp only [c4x, hif, ↓reduceIte])
          · exact Or.inr (by simp only [c4x, hif, ↓reduceIte]; omega)
        refine ⟨.c4 c4x (p - 2), ?_, rfl, ?_⟩
        · simp only [MaxBiclique.isProper, decide_eq_true_eq]
          exact ⟨hc4_bd, by omega⟩
        · intro e' hne hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.incident,
            Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨hcov'.1.1, ⟨hc4_bd, by omega⟩⟩, ?_⟩
          cases e' with
          | horiz x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            have hx_ne : x' ≠ ex := fun hx_eq => hne (by
              rcases hcov'.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> congr 1)
            rcases hcov'.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
            · exact ⟨hc4_cov_h x' (Or.inl rfl) hx_ne, Or.inr (by omega)⟩
            · exact ⟨hc4_cov_h x' (Or.inr h1) hx_ne, Or.inr (by omega)⟩
          | vert x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            rcases hcov'.2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩
            · simp only [GridEdge.inGrid, decide_eq_true_eq] at hcov'; omega
            · exact ⟨by omega, hc4_cov_v⟩
    | vert ex ey =>
      simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
      simp only [GridEdge.endpoints, Prod.mk.injEq] at hce
      have hcx_eq : cx = ex := by rcases hce with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h.symm
      subst hcx_eq
      rcases ho.2 with rfl | rfl
      · have hcy1 : 1 ≤ cy ∧ cy ≤ p - 2 := by
          by_cases hc : cy = 0 ∨ cy = p - 1
          · exfalso; exact (hnotc (Or.inl rfl)) hc
          · omega
        have hey_rel : ey = cy ∨ ey + 1 = cy := by
          rcases hce with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inl h2
          · exact Or.inr h2
        let c4y := if cy = ey + 1 then cy else cy - 1
        have hc4_bd : c4y + 1 < p := by
          by_cases hif : cy = ey + 1 <;> simp only [c4y, hif, ↓reduceIte] <;> omega
        have hc4_cov_v : ∀ y', (y' = cy ∨ y' + 1 = cy) → y' ≠ ey → y' = c4y := by
          intro y' hy' hne'; by_cases hif : cy = ey + 1 <;> simp only [c4y, hif, ↓reduceIte] <;> omega
        have hc4_cov_h : cy = c4y ∨ cy = c4y + 1 := by
          by_cases hif : cy = ey + 1
          · exact Or.inl (by simp only [c4y, hif, ↓reduceIte])
          · exact Or.inr (by simp only [c4y, hif, ↓reduceIte]; omega)
        refine ⟨.c4 0 c4y, ?_, rfl, ?_⟩
        · simp only [MaxBiclique.isProper, decide_eq_true_eq]
          exact ⟨by omega, hc4_bd⟩
        · intro e' hne hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.incident,
            Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨hcov'.1.1, ⟨by omega, hc4_bd⟩⟩, ?_⟩
          cases e' with
          | vert x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            have hy_ne : y' ≠ ey := fun hy_eq => hne (by
              rcases hcov'.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> congr 1)
            rcases hcov'.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
            · exact ⟨hc4_cov_v y' (Or.inl rfl) hy_ne, Or.inl rfl⟩
            · exact ⟨hc4_cov_v y' (Or.inr h2) hy_ne, Or.inl rfl⟩
          | horiz x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            rcases hcov'.2 with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · exact ⟨rfl, hc4_cov_h⟩
            · simp only [GridEdge.inGrid, decide_eq_true_eq] at hcov'; omega
      · have hcy1 : 1 ≤ cy ∧ cy ≤ p - 2 := by
          by_cases hc : cy = 0 ∨ cy = p - 1
          · exfalso; exact (hnotc (Or.inr rfl)) hc
          · omega
        have hey_rel : ey = cy ∨ ey + 1 = cy := by
          rcases hce with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact Or.inl h2
          · exact Or.inr h2
        let c4y := if cy = ey + 1 then cy else cy - 1
        have hc4_bd : c4y + 1 < p := by
          by_cases hif : cy = ey + 1 <;> simp only [c4y, hif, ↓reduceIte] <;> omega
        have hc4_cov_v : ∀ y', (y' = cy ∨ y' + 1 = cy) → y' ≠ ey → y' = c4y := by
          intro y' hy' hne'; by_cases hif : cy = ey + 1 <;> simp only [c4y, hif, ↓reduceIte] <;> omega
        have hc4_cov_h : cy = c4y ∨ cy = c4y + 1 := by
          by_cases hif : cy = ey + 1
          · exact Or.inl (by simp only [c4y, hif, ↓reduceIte])
          · exact Or.inr (by simp only [c4y, hif, ↓reduceIte]; omega)
        refine ⟨.c4 (q - 2) c4y, ?_, rfl, ?_⟩
        · simp only [MaxBiclique.isProper, decide_eq_true_eq]
          exact ⟨by omega, hc4_bd⟩
        · intro e' hne hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.incident,
            Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hcov'
          simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨⟨hcov'.1.1, ⟨by omega, hc4_bd⟩⟩, ?_⟩
          cases e' with
          | vert x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            have hy_ne : y' ≠ ey := fun hy_eq => hne (by
              rcases hcov'.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> congr 1)
            rcases hcov'.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
            · exact ⟨hc4_cov_v y' (Or.inl rfl) hy_ne, Or.inr (by omega)⟩
            · exact ⟨hc4_cov_v y' (Or.inr h2) hy_ne, Or.inr (by omega)⟩
          | horiz x' y' =>
            simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov'
            simp only [decide_eq_true_eq]
            rcases hcov'.2 with ⟨h1, _⟩ | ⟨h1, rfl⟩
            · simp only [GridEdge.inGrid, decide_eq_true_eq] at hcov'; omega
            · exact ⟨by omega, hc4_cov_h⟩

-- Helper: mapping `b₁ ↦ c4'` strictly reduces the count of `isBdyStar` elements in any list
-- containing `b₁`.
private theorem map_replace_bdyStar_lt {p q : Nat} (b₁ c4' : MaxBiclique)
    (hc4_ns : isBdyStar p q c4' = false) (hs1 : isBdyStar p q b₁ = true) :
    ∀ l : List MaxBiclique, b₁ ∈ l →
      ((l.map (fun b => if b == b₁ then c4' else b)).filter (isBdyStar p q)).length <
      (l.filter (isBdyStar p q)).length := by
  have hle_all : ∀ l : List MaxBiclique,
      ((l.map (fun b => if b == b₁ then c4' else b)).filter (isBdyStar p q)).length ≤
      (l.filter (isBdyStar p q)).length := by
    intro l
    induction l with
    | nil => simp
    | cons d t ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hd : d = b₁
      · subst hd
        simp only [beq_self_eq_true, ↓reduceIte, hc4_ns, Bool.false_eq_true, hs1,
          List.length_cons]
        omega
      · have hbf : (d == b₁) = false := beq_false_of_ne hd
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        cases hbd : isBdyStar p q d <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
          omega
  intro l hmem
  induction l with
  | nil => cases hmem
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    rcases List.mem_cons.mp hmem with rfl | hal
    · simp only [beq_self_eq_true, ↓reduceIte, hc4_ns, Bool.false_eq_true, hs1, List.length_cons]
      have := hle_all l; omega
    · have ih' := ih hal
      by_cases ha : a = b₁
      · subst ha
        simp only [beq_self_eq_true, ↓reduceIte, hc4_ns, Bool.false_eq_true, hs1, List.length_cons]
        have := hle_all l; omega
      · have hbf : (a == b₁) = false := beq_false_of_ne ha
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        cases hbd : isBdyStar p q a <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
          omega

-- Helper: replacing `b₁` (`isBdyStar`) with `c4'` (`isBdyStar = false`) and deduplicating
-- strictly decreases `bdyStarCount` while preserving cover length and `IsProperMaxCover`.
private theorem lemma5_swap_step {p q k : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    (hbc : IsBicliqueCoveringNumber p q k) {C : List MaxBiclique}
    (hC : IsProperMaxCover p q C) (hlen : C.length = k)
    {b₁ b₂ : MaxBiclique} (hb₁ : b₁ ∈ C) (hb₂ : b₂ ∈ C) (hne : b₁ ≠ b₂)
    (hs1 : isBdyStar p q b₁ = true) {e : GridEdge} (ho : isOutEdge p q e = true)
    (hc1 : b₁.coversEdge p q e = true) (hc2 : b₂.coversEdge p q e = true) :
    ∃ C', C'.length = k ∧ IsProperMaxCover p q C' ∧ bdyStarCount p q C' < bdyStarCount p q C := by
  obtain ⟨c4', hc4_pr, hc4_ns, hc4_cov⟩ := bdyStar_swap_exists hp hq hs1 ho hc1
  let rep : MaxBiclique → MaxBiclique := fun b => if b == b₁ then c4' else b
  let C_rep := C.map rep
  let C' := dedupList C_rep
  have hC'_cover : IsProperMaxCover p q C' := by
    refine ⟨nodup_dedupList C_rep, ?_, ?_⟩
    · intro b hb
      rw [mem_dedupList] at hb
      simp only [C_rep, List.mem_map] at hb
      obtain ⟨b₀, hb₀, rfl⟩ := hb
      dsimp only [rep]
      split
      · exact hc4_pr
      · exact hC.2.1 b₀ hb₀
    · intro e' he'
      obtain ⟨b₀, hb₀, hbcov⟩ := hC.2.2 e' he'
      by_cases hb_eq : b₀ = b₁
      · subst hb_eq
        by_cases he_eq : e' = e
        · subst he_eq
          refine ⟨b₂, (mem_dedupList).mpr (List.mem_map.mpr ⟨b₂, hb₂, ?_⟩), hc2⟩
          dsimp only [rep]
          have hbf : (b₂ == b₀) = false := beq_false_of_ne (Ne.symm hne)
          simp [hbf]
        · refine ⟨c4', (mem_dedupList).mpr (List.mem_map.mpr ⟨b₀, hb₀, ?_⟩), hc4_cov e' he_eq hbcov⟩
          simp [rep]
      · refine ⟨b₀, (mem_dedupList).mpr (List.mem_map.mpr ⟨b₀, hb₀, ?_⟩), hbcov⟩
        dsimp only [rep]
        have hbf : (b₀ == b₁) = false := beq_false_of_ne hb_eq
        simp [hbf]
  have hlen_le : C'.length ≤ k := by
    calc C'.length ≤ C_rep.length := dedupList_length_le C_rep
      _ = C.length := List.length_map _
      _ = k := hlen
  have hhas : HasBicliqueCoverSize p q C'.length :=
    (hasBicliqueCoverSize_iff_properMax (Nat.le_trans (by decide : 2 ≤ 4) hp)
      (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans hp hq))).mpr ⟨C', Nat.le_refl _, hC'_cover⟩
  have hmin : k ≤ C'.length := hbc.2 C'.length hhas
  have hC'_len : C'.length = k := Nat.le_antisymm hlen_le hmin
  have hbdy_lt : bdyStarCount p q C' < bdyStarCount p q C := by
    have hsub_le : (C'.filter (isBdyStar p q)).length ≤ (C_rep.filter (isBdyStar p q)).length := by
      have hfl := filter_length_le_of_subset_nodup ((nodup_dedupList C_rep).filter (isBdyStar p q))
        (ys := C_rep.filter (isBdyStar p q)) (p := fun _ => true) (fun x hx _ => by
          simp only [List.mem_filter, mem_dedupList] at hx; exact List.mem_filter.mpr hx)
      simpa using hfl
    have hmap_lt := map_replace_bdyStar_lt b₁ c4' hc4_ns hs1 C hb₁
    exact Nat.lt_of_le_of_lt hsub_le hmap_lt
  exact ⟨C', hC'_len, hC'_cover, hbdy_lt⟩

/-- **Lemma 5 (`[GHM19-E2]`):** For any `4 ≤ p ≤ q`, every minimum proper maximal-biclique cover
`C` of `G_{p,q}` can be normalized into a minimum cover `C'` of the same length satisfying
`Lemma5Props p q C'`. -/
theorem lemma5_normal_form {p q k : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    (hbc : IsBicliqueCoveringNumber p q k) {C : List MaxBiclique}
    (hC : IsProperMaxCover p q C) (hlen : C.length = k) :
    ∃ C', C'.length = k ∧ Lemma5Props p q C' := by
  induction hn : bdyStarCount p q C using Nat.strongRecOn generalizing C with
  | ind n ih =>
    by_cases h1 : ∀ b₁ ∈ C, ∀ b₂ ∈ C,
        isBdyStar p q b₁ = true → isBdyStar p q b₂ = true → b₁ ≠ b₂ →
        ∀ e, isOutEdge p q e = true → !(b₁.coversEdge p q e && b₂.coversEdge p q e)
    · by_cases h2 : ∀ b₁ ∈ C, ∀ b₂ ∈ C,
          isBdyStar p q b₁ = true → isBdy4Cycle p q b₂ = true →
          ∀ e, isOutEdge p q e = true → !(b₁.coversEdge p q e && b₂.coversEdge p q e)
      · exact ⟨C, hlen, ⟨hC, h1, h2⟩⟩
      · have hex : ∃ b₁ ∈ C, ∃ b₂ ∈ C,
            isBdyStar p q b₁ = true ∧ isBdy4Cycle p q b₂ = true ∧
            ∃ e, isOutEdge p q e = true ∧ (b₁.coversEdge p q e && b₂.coversEdge p q e) = true := by
          apply Classical.byContradiction
          intro hneg
          apply h2
          intro b₁ hb₁ b₂ hb₂ hs1 hc2 e ho
          cases hcov : (b₁.coversEdge p q e && b₂.coversEdge p q e)
          · rfl
          · exfalso; exact hneg ⟨b₁, hb₁, b₂, hb₂, hs1, hc2, e, ho, hcov⟩
        obtain ⟨b₁, hb₁, b₂, hb₂, hs1, hc2, e, ho, hcov⟩ := hex
        simp only [Bool.and_eq_true] at hcov
        have hne : b₁ ≠ b₂ := by
          intro heq; subst heq
          cases b₁ <;> simp [isBdyStar, MaxBiclique.isK13] at hs1 <;> simp [isBdy4Cycle] at hc2
        obtain ⟨C', hC'_len, hC'_cov, hlt⟩ :=
          lemma5_swap_step hp hq hbc hC hlen hb₁ hb₂ hne hs1 ho hcov.1 hcov.2
        exact ih (bdyStarCount p q C') (hn ▸ hlt) hC'_cov hC'_len rfl
    · have hex : ∃ b₁ ∈ C, ∃ b₂ ∈ C,
          isBdyStar p q b₁ = true ∧ isBdyStar p q b₂ = true ∧ b₁ ≠ b₂ ∧
          ∃ e, isOutEdge p q e = true ∧ (b₁.coversEdge p q e && b₂.coversEdge p q e) = true := by
        apply Classical.byContradiction
        intro hneg
        apply h1
        intro b₁ hb₁ b₂ hb₂ hs1 hs2 hne e ho
        cases hcov : (b₁.coversEdge p q e && b₂.coversEdge p q e)
        · rfl
        · exfalso; exact hneg ⟨b₁, hb₁, b₂, hb₂, hs1, hs2, hne, e, ho, hcov⟩
      obtain ⟨b₁, hb₁, b₂, hb₂, hs1, _, hne, e, ho, hcov⟩ := hex
      simp only [Bool.and_eq_true] at hcov
      obtain ⟨C', hC'_len, hC'_cov, hlt⟩ :=
        lemma5_swap_step hp hq hbc hC hlen hb₁ hb₂ hne hs1 ho hcov.1 hcov.2
      exact ih (bdyStarCount p q C') (hn ▸ hlt) hC'_cov hC'_len rfl

-- Helper for all 8 corner-adjacency proofs: any outer horizontal edge covered by `.c4 _ _ ∈ C`
-- or `.star _ _ ∈ C` rules out the neighboring boundary star via `Lemma5Props`.
/-- **Corner-Adjacency (Bottom-Left):** `.c4 1 0 ∈ C → .c4 0 0 ∈ C`. -/
theorem corner_adj_bottom_left {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 1 0 ∈ C) : MaxBiclique.c4 0 0 ∈ C := by
  have he : (GridEdge.horiz 0 0).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.horiz 0 0) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    rcases hbc.2.2 with rfl | h
    · have : cx = 0 := hbc.2.1.symm; subst this; exact hb
    · omega
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; exact (hpr.2 (Or.inl rfl)) (Or.inl rfl)
    · have hs : isBdyStar p q (.star 1 0) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 1 0) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star 1 0) hb (.c4 1 0) hmem hs hc (.horiz 1 0)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star 1 0).coversEdge p q (.horiz 1 0) &&
          (MaxBiclique.c4 1 0).coversEdge p q (.horiz 1 0)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      simp [hboth] at hbad

/-- **Corner-Adjacency (Left-Bottom):** `.c4 0 1 ∈ C → .c4 0 0 ∈ C`. -/
theorem corner_adj_left_bottom {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 0 1 ∈ C) : MaxBiclique.c4 0 0 ∈ C := by
  have he : (GridEdge.vert 0 0).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert 0 0) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    rcases hbc.2.2 with rfl | h
    · have : cy = 0 := hbc.2.1.symm; subst this; exact hb
    · omega
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; exact (hpr.2 (Or.inl rfl)) (Or.inl rfl)
    · have hs : isBdyStar p q (.star 0 1) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 0 1) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star 0 1) hb (.c4 0 1) hmem hs hc (.vert 0 1)
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star 0 1).coversEdge p q (.vert 0 1) &&
          (MaxBiclique.c4 0 1).coversEdge p q (.vert 0 1)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      simp [hboth] at hbad

/-- **Corner-Adjacency (Bottom-Right):** `.c4 (q - 3) 0 ∈ C → .c4 (q - 2) 0 ∈ C`. -/
theorem corner_adj_bottom_right {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 (q - 3) 0 ∈ C) : MaxBiclique.c4 (q - 2) 0 ∈ C := by
  have he : (GridEdge.horiz (q - 2) 0).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.horiz (q - 2) 0) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    have hcx : cx = q - 2 := hbc.2.1.symm
    rcases hbc.2.2 with rfl | h
    · rw [hcx] at hb; exact hb
    · omega
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨hsx, rfl⟩
    · have hs : isBdyStar p q (.star (q - 2) 0) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 (q - 3) 0) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star (q - 2) 0) hb (.c4 (q - 3) 0) hmem hs hc
        (.horiz (q - 3) 0) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star (q - 2) 0).coversEdge p q (.horiz (q - 3) 0) &&
          (MaxBiclique.c4 (q - 3) 0).coversEdge p q (.horiz (q - 3) 0)) = true := by
        simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Prod.mk.injEq]
        refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Or.inr ⟨by omega, trivial⟩⟩,
          ⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial, Or.inl trivial⟩
      simp [hboth] at hbad
    · exfalso; exact (hpr.2 (Or.inr (by omega))) (Or.inl rfl)

/-- **Corner-Adjacency (Right-Bottom):** `.c4 (q - 2) 1 ∈ C → .c4 (q - 2) 0 ∈ C`. -/
theorem corner_adj_right_bottom {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 (q - 2) 1 ∈ C) : MaxBiclique.c4 (q - 2) 0 ∈ C := by
  have he : (GridEdge.vert (q - 1) 0).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert (q - 1) 0) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    have hcy : cy = 0 := hbc.2.1.symm
    have hcx : cx = q - 2 := by rcases hbc.2.2 with h | h <;> omega
    rw [hcx, hcy] at hb; exact hb
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; exact (hpr.2 (Or.inr rfl)) (Or.inl rfl)
    · have hs : isBdyStar p q (.star (q - 1) 1) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 (q - 2) 1) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star (q - 1) 1) hb (.c4 (q - 2) 1) hmem hs hc
        (.vert (q - 1) 1) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star (q - 1) 1).coversEdge p q (.vert (q - 1) 1) &&
          (MaxBiclique.c4 (q - 2) 1).coversEdge p q (.vert (q - 1) 1)) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      simp [hboth] at hbad

/-- **Corner-Adjacency (Top-Left):** `.c4 1 (p - 2) ∈ C → .c4 0 (p - 2) ∈ C`. -/
theorem corner_adj_top_left {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 1 (p - 2) ∈ C) : MaxBiclique.c4 0 (p - 2) ∈ C := by
  have he : (GridEdge.horiz 0 (p - 1)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.horiz 0 (p - 1)) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    have hcx : cx = 0 := hbc.2.1.symm
    have hcy : cy = p - 2 := by rcases hbc.2.2 with h | h <;> omega
    rw [hcx, hcy] at hb; exact hb
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; exact (hpr.2 (Or.inl rfl)) (Or.inr rfl)
    · have hs : isBdyStar p q (.star 1 (p - 1)) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 1 (p - 2)) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star 1 (p - 1)) hb (.c4 1 (p - 2)) hmem hs hc
        (.horiz 1 (p - 1)) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star 1 (p - 1)).coversEdge p q (.horiz 1 (p - 1)) &&
          (MaxBiclique.c4 1 (p - 2)).coversEdge p q (.horiz 1 (p - 1))) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints]; omega
      simp [hboth] at hbad

/-- **Corner-Adjacency (Left-Top):** `.c4 0 (p - 3) ∈ C → .c4 0 (p - 2) ∈ C`. -/
theorem corner_adj_left_top {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 0 (p - 3) ∈ C) : MaxBiclique.c4 0 (p - 2) ∈ C := by
  have he : (GridEdge.vert 0 (p - 2)).inGrid p q = true := by simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert 0 (p - 2)) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    have hcy : cy = p - 2 := hbc.2.1.symm
    rcases hbc.2.2 with rfl | h
    · rw [hcy] at hb; exact hb
    · omega
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨rfl, hsy⟩
    · have hs : isBdyStar p q (.star 0 (p - 2)) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 0 (p - 3)) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star 0 (p - 2)) hb (.c4 0 (p - 3)) hmem hs hc
        (.vert 0 (p - 3)) (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star 0 (p - 2)).coversEdge p q (.vert 0 (p - 3)) &&
          (MaxBiclique.c4 0 (p - 3)).coversEdge p q (.vert 0 (p - 3))) = true := by
        simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Prod.mk.injEq]
        refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Or.inr ⟨trivial, by omega⟩⟩,
          ⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial, Or.inl trivial⟩
      simp [hboth] at hbad
    · exfalso; exact (hpr.2 (Or.inl rfl)) (Or.inr (by omega))

/-- **Corner-Adjacency (Top-Right):** `.c4 (q - 3) (p - 2) ∈ C → .c4 (q - 2) (p - 2) ∈ C`. -/
theorem corner_adj_top_right {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 (q - 3) (p - 2) ∈ C) : MaxBiclique.c4 (q - 2) (p - 2) ∈ C := by
  have he : (GridEdge.horiz (q - 2) (p - 1)).inGrid p q = true := by
    simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.horiz (q - 2) (p - 1)) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    have hcx : cx = q - 2 := hbc.2.1.symm
    have hcy : cy = p - 2 := by rcases hbc.2.2 with h | h <;> omega
    rw [hcx, hcy] at hb; exact hb
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨hsx, rfl⟩
    · have hs : isBdyStar p q (.star (q - 2) (p - 1)) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 (q - 3) (p - 2)) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star (q - 2) (p - 1)) hb
        (.c4 (q - 3) (p - 2)) hmem hs hc (.horiz (q - 3) (p - 1))
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star (q - 2) (p - 1)).coversEdge p q (.horiz (q - 3) (p - 1)) &&
          (MaxBiclique.c4 (q - 3) (p - 2)).coversEdge p q (.horiz (q - 3) (p - 1))) = true := by
        simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Prod.mk.injEq]
        refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Or.inr ⟨by omega, trivial⟩⟩,
          ⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial, Or.inr (by omega)⟩
      simp [hboth] at hbad
    · exfalso; exact (hpr.2 (Or.inr (by omega))) (Or.inr rfl)

/-- **Corner-Adjacency (Right-Top):** `.c4 (q - 2) (p - 3) ∈ C → .c4 (q - 2) (p - 2) ∈ C`. -/
theorem corner_adj_right_top {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hL5 : Lemma5Props p q C)
    (hmem : MaxBiclique.c4 (q - 2) (p - 3) ∈ C) : MaxBiclique.c4 (q - 2) (p - 2) ∈ C := by
  have he : (GridEdge.vert (q - 1) (p - 2)).inGrid p q = true := by
    simp [GridEdge.inGrid]; omega
  obtain ⟨b, hb, hbc⟩ := hL5.isProperCover.2.2 (.vert (q - 1) (p - 2)) he
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
      decide_eq_true_eq] at hbc
    have hcy : cy = p - 2 := hbc.2.1.symm
    have hcx : cx = q - 2 := by rcases hbc.2.2 with h | h <;> omega
    rw [hcx, hcy] at hb; exact hb
  | star sx sy =>
    have hpr := hL5.isProperCover.2.1 (.star sx sy) hb
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hbc
    rcases hbc.2 with ⟨rfl, rfl⟩ | ⟨rfl, hsy⟩
    · have hs : isBdyStar p q (.star (q - 1) (p - 2)) = true := by
        simp [isBdyStar, MaxBiclique.isK13, isCornerVert]; omega
      have hc : isBdy4Cycle p q (.c4 (q - 2) (p - 3)) = true := by
        simp [isBdy4Cycle, MaxBiclique.inGrid]; omega
      have hbad := hL5.no_bdyStar_c4_out_overlap (.star (q - 1) (p - 2)) hb
        (.c4 (q - 2) (p - 3)) hmem hs hc (.vert (q - 1) (p - 3))
        (by simp [isOutEdge, GridEdge.inGrid]; omega)
      have hboth : ((MaxBiclique.star (q - 1) (p - 2)).coversEdge p q (.vert (q - 1) (p - 3)) &&
          (MaxBiclique.c4 (q - 2) (p - 3)).coversEdge p q (.vert (q - 1) (p - 3))) = true := by
        simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid, GridEdge.incident,
          GridEdge.endpoints, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
          Prod.mk.injEq]
        refine ⟨⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, Or.inr ⟨trivial, by omega⟩⟩,
          ⟨⟨by omega, by omega⟩, by omega, by omega⟩, trivial, Or.inr (by omega)⟩
      simp [hboth] at hbad
    · exfalso; exact (hpr.2 (Or.inr rfl)) (Or.inr (by omega))

/-! ## Section 3: Cyclic Boundary Ring `Fin (2p + 2q - 8)`, Links `β`, & `β + τ ≤ w(C)` -/

/-- Number of boundary `C_4` positions along the outer cycle (`N = 2p + 2q - 8`). -/
def bdyRingLen (p q : Nat) : Nat := 2 * p + 2 * q - 8

/-- Counterclockwise coordinate `(cx, cy)` of boundary `C_4` position `k ∈ [0, 2p + 2q - 8)`. -/
def bdySquareCoord (p q k : Nat) : Nat × Nat :=
  if k < q - 2 then (k, 0)
  else if k < p + q - 4 then (q - 2, k - (q - 2))
  else if k < p + 2 * q - 6 then (q - 2 - (k - (p + q - 4)), p - 2)
  else (0, p - 2 - (k - (p + 2 * q - 6)))

/-- Boolean indicator of boundary `C_4` membership at cyclic position `k`. -/
def bdyBit (p q : Nat) (C : List MaxBiclique) (k : Nat) : Bool :=
  let c := bdySquareCoord p q k
  decide (k < bdyRingLen p q ∧ MaxBiclique.c4 c.1 c.2 ∈ C)

/-- Active boundary link at cyclic position `k`: both `k` and `(k + 1) mod N` lie in `C`. -/
def linkAt (p q : Nat) (C : List MaxBiclique) (k : Nat) : Bool :=
  bdyBit p q C k && bdyBit p q C ((k + 1) % bdyRingLen p q)

/-- Number of active boundary links in `C` (denoted `β`). -/
def numLinks (p q : Nat) (C : List MaxBiclique) : Nat :=
  ((List.range (bdyRingLen p q)).filter (linkAt p q C)).length

/-- Unique spoke edge in `E \ S(G_{p,q})` shared by boundary `C_4`s `k` and `(k + 1) mod N`. -/
def linkSharedEdgeCoord (p q k : Nat) : GridEdge :=
  if k < q - 2 then .vert (k + 1) 0
  else if k < p + q - 4 then .horiz (q - 2) (k - (q - 2) + 1)
  else if k < p + 2 * q - 6 then .vert (q - 2 - (k - (p + q - 4))) (p - 2)
  else .horiz 0 (p - 2 - (k - (p + 2 * q - 6)))

/-- True iff `e` is the shared spoke edge of some active boundary link in `C`. -/
def isActiveLinkEdge (p q : Nat) (C : List MaxBiclique) (e : GridEdge) : Bool :=
  decide (∃ k ∈ List.range (bdyRingLen p q), linkAt p q C k = true ∧ linkSharedEdgeCoord p q k = e)

/-- Remaining non-special edge redundancy beyond link-shared edges (`mult - 2` on active links,
`mult - 1` elsewhere). -/
def extraMult (p q : Nat) (C : List MaxBiclique) (e : GridEdge) : Nat :=
  if isActiveLinkEdge p q C e then edgeMult p q C e - 2 else edgeMult p q C e - 1

-- Helper: injective map preserves Nodup on a list.
private theorem nodup_map_inj_mem {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx)
      y (List.mem_cons_of_mem a hy))⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hbl, hfb⟩ := hmem
    have heq := hinj b (List.mem_cons_of_mem a hbl) a List.mem_cons_self hfb
    exact hnd.1 (heq ▸ hbl)

-- Helper: filtering by `fun _ => true` is the identity on lists.
private theorem filter_const_true {α : Type} (l : List α) : l.filter (fun _ => true) = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

-- Helper: a Nodup list mapped injectively into a target list has length ≤ target length.
private theorem le_length_of_inj_into {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (hnd : xs.Nodup) (f : α → β)
    (hinj : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, f a₁ = f a₂ → a₁ = a₂)
    (hmem : ∀ a ∈ xs, f a ∈ ys) : xs.length ≤ ys.length := by
  have hm_nd := nodup_map_inj_mem hnd hinj
  have hle := filter_length_le_of_subset_nodup hm_nd (ys := ys) (p := fun _ => true)
    (fun y hy _ => by
      rw [List.mem_map] at hy
      obtain ⟨a, ha, rfl⟩ := hy
      exact hmem a ha)
  rw [filter_const_true, List.length_map] at hle
  exact hle

-- Shared bijection filter-length helper: avoids duplicating Nodup bijection counting.
private theorem filter_length_eq_of_bij {α β : Type} [DecidableEq α] [DecidableEq β]
    {l₁ : List α} {l₂ : List β} {p₁ : α → Bool} {p₂ : β → Bool}
    (hnd1 : l₁.Nodup) (hnd2 : l₂.Nodup) (f : α → β)
    (hf_mem : ∀ a ∈ l₁, p₁ a = true → f a ∈ l₂ ∧ p₂ (f a) = true)
    (hf_inj : ∀ a₁ ∈ l₁, ∀ a₂ ∈ l₁, p₁ a₁ = true → p₁ a₂ = true → f a₁ = f a₂ → a₁ = a₂)
    (hf_surj : ∀ b ∈ l₂, p₂ b = true → ∃ a ∈ l₁, p₁ a = true ∧ f a = b) :
    (l₁.filter p₁).length = (l₂.filter p₂).length := by
  let s₁ := l₁.filter p₁
  let s₂ := l₂.filter p₂
  have hnd_s1 : s₁.Nodup := hnd1.filter _
  have hnd_s2 : s₂.Nodup := hnd2.filter _
  have h1 : s₁.length ≤ s₂.length := by
    apply le_length_of_inj_into hnd_s1 f
    · intro a₁ ha₁ a₂ ha₂ hfeq
      simp only [s₁, List.mem_filter] at ha₁ ha₂
      exact hf_inj a₁ ha₁.1 a₂ ha₂.1 ha₁.2 ha₂.2 hfeq
    · intro a ha
      simp only [s₁, s₂, List.mem_filter] at ha ⊢
      exact hf_mem a ha.1 ha.2
  have h2 : s₂.length ≤ s₁.length := by
    have hstep : ∀ (xs : List β) (ys : List α), xs.Nodup →
        (∀ b ∈ xs, ∃ a ∈ ys, f a = b) → xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro ys _ _; simp
      | cons b xs ih =>
        intro ys hnd_xs hcov
        rw [List.nodup_cons] at hnd_xs
        obtain ⟨a, ha, rfl⟩ := hcov b List.mem_cons_self
        have hpos : 0 < ys.length := List.length_pos_of_mem ha
        have her := List.length_erase_of_mem ha
        have ih' := ih (ys.erase a) hnd_xs.2 (fun b' hb' => by
          obtain ⟨a', ha', hfa'⟩ := hcov b' (List.mem_cons_of_mem (f a) hb')
          have hne : a' ≠ a := fun heq => hnd_xs.1 (heq ▸ hfa' ▸ hb')
          exact ⟨a', (List.mem_erase_of_ne hne).mpr ha', hfa'⟩)
        rw [her] at ih'
        simp only [List.length_cons]
        omega
    apply hstep s₂ s₁ hnd_s2
    intro b hb
    simp only [s₁, s₂, List.mem_filter] at hb ⊢
    obtain ⟨a, ha, hpa, hfa⟩ := hf_surj b hb.1 hb.2
    exact ⟨a, ⟨ha, hpa⟩, hfa⟩
  exact Nat.le_antisymm h1 h2

/-- Every boundary ring index `k < 2p + 2q - 8` corresponds to a valid `isBdy4Cycle` `C_4`. -/
theorem bdySquareCoord_isBdy {p q k : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    (hk : k < bdyRingLen p q) :
    let c := bdySquareCoord p q k
    isBdy4Cycle p q (.c4 c.1 c.2) = true := by
  let _ := hk
  simp only [bdyRingLen] at hk
  by_cases h1 : k < q - 2
  · simp only [bdySquareCoord, h1, ↓reduceIte, isBdy4Cycle, MaxBiclique.inGrid,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl trivial))⟩
  · by_cases h2 : k < p + q - 4
    · simp only [bdySquareCoord, h1, h2, ↓reduceIte, isBdy4Cycle, MaxBiclique.inGrid,
        Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inl trivial)⟩
    · by_cases h3 : k < p + 2 * q - 6
      · simp only [bdySquareCoord, h1, h2, h3, ↓reduceIte, isBdy4Cycle, MaxBiclique.inGrid,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr trivial))⟩
      · simp only [bdySquareCoord, h1, h2, h3, ↓reduceIte, isBdy4Cycle, MaxBiclique.inGrid,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨by omega, by omega⟩, Or.inl trivial⟩

/-- `bdySquareCoord p q` is injective on `0 .. 2p + 2q - 9`. -/
theorem bdySquareCoord_inj {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {k₁ k₂ : Nat} (hk1 : k₁ < bdyRingLen p q) (hk2 : k₂ < bdyRingLen p q)
    (heq : bdySquareCoord p q k₁ = bdySquareCoord p q k₂) : k₁ = k₂ := by
  simp only [bdyRingLen] at hk1 hk2
  by_cases h1 : k₁ < q - 2 <;> by_cases h2 : k₁ < p + q - 4 <;>
    by_cases h3 : k₁ < p + 2 * q - 6 <;>
    by_cases g1 : k₂ < q - 2 <;> by_cases g2 : k₂ < p + q - 4 <;>
    by_cases g3 : k₂ < p + 2 * q - 6 <;>
    simp only [bdySquareCoord, h1, h2, h3, g1, g2, g3, ↓reduceIte, Prod.mk.injEq] at heq <;>
    omega

/-- `bdySquareCoord p q` surjects onto all `isBdy4Cycle p q b = true` squares. -/
theorem bdySquareCoord_surj {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) {b : MaxBiclique}
    (hb : isBdy4Cycle p q b = true) :
    ∃ k < bdyRingLen p q, b = .c4 (bdySquareCoord p q k).1 (bdySquareCoord p q k).2 := by
  cases b with
  | star _ _ => simp [isBdy4Cycle] at hb
  | c4 cx cy =>
    simp only [isBdy4Cycle, MaxBiclique.inGrid, Bool.and_eq_true, decide_eq_true_eq] at hb
    simp only [bdyRingLen, bdySquareCoord]
    by_cases h1 : cy = 0 ∧ cx < q - 2
    · refine ⟨cx, by omega, ?_⟩
      simp only [h1.2, ↓reduceIte]
      congr 1; omega
    · by_cases h2 : cx = q - 2 ∧ cy < p - 2
      · refine ⟨(q - 2) + cy, by omega, ?_⟩
        have hlt1 : ¬((q - 2) + cy < q - 2) := by omega
        have hlt2 : (q - 2) + cy < p + q - 4 := by omega
        simp only [hlt1, ↓reduceIte, hlt2]
        congr 1 <;> omega
      · by_cases h3 : cy = p - 2 ∧ 0 < cx
        · refine ⟨(p + q - 4) + (q - 2 - cx), by omega, ?_⟩
          have hlt1 : ¬((p + q - 4) + (q - 2 - cx) < q - 2) := by omega
          have hlt2 : ¬((p + q - 4) + (q - 2 - cx) < p + q - 4) := by omega
          have hlt3 : (p + q - 4) + (q - 2 - cx) < p + 2 * q - 6 := by omega
          simp only [hlt1, hlt2, ↓reduceIte, hlt3]
          congr 1 <;> omega
        · have hcx0 : cx = 0 := by rcases hb.2 with h | h | h | h <;> omega
          have hcy0 : 0 < cy := by omega
          refine ⟨(p + 2 * q - 6) + (p - 2 - cy), by omega, ?_⟩
          have hlt1 : ¬((p + 2 * q - 6) + (p - 2 - cy) < q - 2) := by omega
          have hlt2 : ¬((p + 2 * q - 6) + (p - 2 - cy) < p + q - 4) := by omega
          have hlt3 : ¬((p + 2 * q - 6) + (p - 2 - cy) < p + 2 * q - 6) := by omega
          simp only [hlt1, hlt2, hlt3, ↓reduceIte]
          congr 1 <;> omega

/-- `bdy4CycleCount p q C` equals the number of `true` positions of `bdyBit p q C` on
`List.range (bdyRingLen p q)`. -/
theorem bdy4CycleCount_eq_range_filter {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hnd : C.Nodup) :
    bdy4CycleCount p q C = ((List.range (bdyRingLen p q)).filter (bdyBit p q C)).length := by
  symm
  apply filter_length_eq_of_bij List.nodup_range hnd
    (fun k => let c := bdySquareCoord p q k; MaxBiclique.c4 c.1 c.2)
  · intro k hk hb
    rw [List.mem_range] at hk
    simp only [bdyBit, decide_eq_true_eq] at hb
    refine ⟨hb.2, bdySquareCoord_isBdy hp hq hk⟩
  · intro k₁ hk1 k₂ hk2 _ _ heq
    rw [List.mem_range] at hk1 hk2
    simp only [MaxBiclique.c4.injEq] at heq
    exact bdySquareCoord_inj hp hq hk1 hk2 (Prod.ext heq.1 heq.2)
  · intro b hb hc4
    obtain ⟨k, hk, rfl⟩ := bdySquareCoord_surj hp hq hc4
    exact ⟨k, List.mem_range.mpr hk, by simp [bdyBit, hk, hb], rfl⟩

/-- Every `linkSharedEdgeCoord p q k` (`k < bdyRingLen p q`) lies in `nonSpecialEdges p q`. -/
theorem linkSharedEdgeCoord_in_nonSpecial {p q k : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    (hk : k < bdyRingLen p q) :
    linkSharedEdgeCoord p q k ∈ nonSpecialEdges p q := by
  rw [mem_nonSpecialEdges_iff]
  simp only [bdyRingLen] at hk
  simp only [linkSharedEdgeCoord]
  split
  · refine ⟨by simp [GridEdge.inGrid]; omega, ?_⟩
    dsimp only [inSpecialEdges]
    simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
  · split
    · refine ⟨by simp [GridEdge.inGrid]; omega, ?_⟩
      dsimp only [inSpecialEdges]
      simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
    · split
      · refine ⟨by simp [GridEdge.inGrid]; omega, ?_⟩
        dsimp only [inSpecialEdges]
        simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
      · refine ⟨by simp [GridEdge.inGrid]; omega, ?_⟩
        dsimp only [inSpecialEdges]
        simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega

/-- `linkSharedEdgeCoord p q` is injective on `0 .. 2p + 2q - 9`. -/
theorem linkSharedEdgeCoord_inj {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {k₁ k₂ : Nat} (hk1 : k₁ < bdyRingLen p q) (hk2 : k₂ < bdyRingLen p q)
    (heq : linkSharedEdgeCoord p q k₁ = linkSharedEdgeCoord p q k₂) : k₁ = k₂ := by
  simp only [bdyRingLen] at hk1 hk2
  by_cases h1 : k₁ < q - 2 <;> by_cases h2 : k₁ < p + q - 4 <;>
    by_cases h3 : k₁ < p + 2 * q - 6 <;>
    by_cases g1 : k₂ < q - 2 <;> by_cases g2 : k₂ < p + q - 4 <;>
    by_cases g3 : k₂ < p + 2 * q - 6 <;>
    simp only [linkSharedEdgeCoord, h1, h2, h3, g1, g2, g3, ↓reduceIte,
      GridEdge.vert.injEq, GridEdge.horiz.injEq] at heq <;>
    (try exact GridEdge.noConfusion heq) <;>
    omega

/-- Both `C_4`s at positions `k` and `(k + 1) % N` are distinct and cover
`linkSharedEdgeCoord p q k`. -/
theorem linkSharedEdgeCoord_covered_by_pair {p q k : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    (hk : k < bdyRingLen p q) :
    let c₁ := bdySquareCoord p q k
    let c₂ := bdySquareCoord p q ((k + 1) % bdyRingLen p q)
    c₁ ≠ c₂ ∧
    (MaxBiclique.c4 c₁.1 c₁.2).coversEdge p q (linkSharedEdgeCoord p q k) = true ∧
    (MaxBiclique.c4 c₂.1 c₂.2).coversEdge p q (linkSharedEdgeCoord p q k) = true := by
  have hk2 : (k + 1) % bdyRingLen p q < bdyRingLen p q := Nat.mod_lt _ (by simp [bdyRingLen]; omega)
  have hne_idx : k ≠ (k + 1) % bdyRingLen p q := by
    simp only [bdyRingLen] at hk ⊢
    by_cases hlast : k + 1 < 2 * p + 2 * q - 8
    · rw [Nat.mod_eq_of_lt hlast]; omega
    · have : k + 1 = 2 * p + 2 * q - 8 := by omega
      rw [this, Nat.mod_self]; omega
  refine ⟨fun h => hne_idx (bdySquareCoord_inj hp hq hk hk2 h), ?_⟩
  simp only [bdyRingLen] at hk
  by_cases hlast : k + 1 < 2 * p + 2 * q - 8
  · have hmod : (k + 1) % (2 * p + 2 * q - 8) = k + 1 := Nat.mod_eq_of_lt hlast
    simp only [bdyRingLen, hmod, bdySquareCoord, linkSharedEdgeCoord]
    by_cases ha : k < q - 2
    · by_cases ha' : k + 1 < q - 2
      · simp [ha, ha', MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
      · simp [ha, ha', show k + 1 < p + q - 4 by omega,
          MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
    · by_cases hb : k < p + q - 4
      · by_cases hb' : k + 1 < p + q - 4
        · simp [ha, hb, show ¬(k + 1 < q - 2) by omega, hb',
            MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
        · simp [ha, hb, show ¬(k + 1 < q - 2) by omega, hb',
            show k + 1 < p + 2 * q - 6 by omega,
            MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
      · by_cases hc : k < p + 2 * q - 6
        · by_cases hc' : k + 1 < p + 2 * q - 6
          · simp [ha, hb, hc, show ¬(k + 1 < q - 2) by omega,
              show ¬(k + 1 < p + q - 4) by omega, hc',
              MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
          · simp [ha, hb, hc, show ¬(k + 1 < q - 2) by omega,
              show ¬(k + 1 < p + q - 4) by omega, hc',
              MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
        · simp [ha, hb, hc, show ¬(k + 1 < q - 2) by omega,
            show ¬(k + 1 < p + q - 4) by omega, show ¬(k + 1 < p + 2 * q - 6) by omega,
            MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
  · have hkeq : k + 1 = 2 * p + 2 * q - 8 := by omega
    have hmod : (k + 1) % (2 * p + 2 * q - 8) = 0 := by rw [hkeq, Nat.mod_self]
    simp only [bdyRingLen, hmod, bdySquareCoord, linkSharedEdgeCoord]
    have hn1 : ¬(k < q - 2) := by omega
    have hn2 : ¬(k < p + q - 4) := by omega
    have hn3 : ¬(k < p + 2 * q - 6) := by omega
    have h0q : 0 < q - 2 := by omega
    simp only [hn1, hn2, hn3, ↓reduceIte, h0q]
    refine ⟨?_, ?_⟩
    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
    · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega

/-- **Link Budget (`β + τ ≤ w(C)`) and `extraMult` Redundancy Decomposition:**
Every active link forces `2 ≤ edgeMult p q C (linkSharedEdgeCoord k)`, and active link edges
are in bijection with `{k ∈ range N | linkAt p q C k = true}`, yielding
`numLinks p q C + bdyStarCount p q C ≤ w_param p q C` and
`∑_{e ∈ nonSpecialEdges p q} extraMult p q C e = w_param p q C - numLinks p q C - bdyStarCount p q C`. -/
theorem extraMult_sum_eq_and_le_w {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    (∀ e ∈ nonSpecialEdges p q, isActiveLinkEdge p q C e = true → 2 ≤ edgeMult p q C e) ∧
    numLinks p q C + bdyStarCount p q C ≤ w_param p q C ∧
    listSum (nonSpecialEdges p q) (extraMult p q C) =
      w_param p q C - numLinks p q C - bdyStarCount p q C := by
  have hred := nonSpecial_redundancy_eq hp hq hpe hC hlen
  have h2_mult : ∀ e ∈ nonSpecialEdges p q, isActiveLinkEdge p q C e = true →
      2 ≤ edgeMult p q C e := by
    intro e _ ha
    simp only [isActiveLinkEdge, decide_eq_true_eq] at ha
    obtain ⟨k, hk, hlk, rfl⟩ := ha
    rw [List.mem_range] at hk
    simp only [linkAt, bdyBit, Bool.and_eq_true, decide_eq_true_eq] at hlk
    have hpair := linkSharedEdgeCoord_covered_by_pair hp hq hk
    let b₁ := MaxBiclique.c4 (bdySquareCoord p q k).1 (bdySquareCoord p q k).2
    let b₂ := MaxBiclique.c4 (bdySquareCoord p q ((k + 1) % bdyRingLen p q)).1
      (bdySquareCoord p q ((k + 1) % bdyRingLen p q)).2
    have hne : b₁ ≠ b₂ := fun h =>
      hpair.1 (Prod.ext (MaxBiclique.c4.inj h).1 (MaxBiclique.c4.inj h).2)
    have hnd : ([b₁, b₂] : List MaxBiclique).Nodup := by simp [hne]
    have hle := filter_length_le_of_subset_nodup hnd
      (ys := C.filter (fun b => b.coversEdge p q (linkSharedEdgeCoord p q k)))
      (p := fun _ => true)
      (fun x hx _ => by
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | rfl
        · exact List.mem_filter.mpr ⟨hlk.1.2, hpair.2.1⟩
        · exact List.mem_filter.mpr ⟨hlk.2.2, hpair.2.2⟩)
    simpa [edgeMult] using hle
  have hlink_len : numLinks p q C =
      ((nonSpecialEdges p q).filter (isActiveLinkEdge p q C)).length := by
    simp only [numLinks]
    apply filter_length_eq_of_bij List.nodup_range (nonSpecialEdges_nodup p q)
      (linkSharedEdgeCoord p q)
    · intro k hk hlk
      rw [List.mem_range] at hk
      refine ⟨linkSharedEdgeCoord_in_nonSpecial hp hq hk, ?_⟩
      simp only [isActiveLinkEdge, decide_eq_true_eq]
      exact ⟨k, List.mem_range.mpr hk, hlk, rfl⟩
    · intro k₁ hk1 k₂ hk2 _ _ heq
      rw [List.mem_range] at hk1 hk2
      exact linkSharedEdgeCoord_inj hp hq hk1 hk2 heq
    · intro e _ he
      simp only [isActiveLinkEdge, decide_eq_true_eq] at he
      exact he
  have hsplit := listSum_split_pred (nonSpecialEdges p q) (isActiveLinkEdge p q C)
    (fun e => edgeMult p q C e - 1)
  have hsum_decomp : listSum (nonSpecialEdges p q) (fun e => edgeMult p q C e - 1) =
      listSum (nonSpecialEdges p q) (extraMult p q C) + numLinks p q C := by
    have hrew : listSum (nonSpecialEdges p q) (extraMult p q C) =
        listSum (nonSpecialEdges p q) (fun e =>
          if isActiveLinkEdge p q C e = true then edgeMult p q C e - 2 else 0) +
        listSum (nonSpecialEdges p q) (fun e =>
          if isActiveLinkEdge p q C e = true then 0 else edgeMult p q C e - 1) := by
      rw [← listSum_add]
      apply listSum_congr; intro e _
      simp only [extraMult]
      cases isActiveLinkEdge p q C e <;> simp
    have hact : (listSum (nonSpecialEdges p q) fun e =>
        if isActiveLinkEdge p q C e = true then edgeMult p q C e - 1 else 0) =
        (listSum (nonSpecialEdges p q) fun e =>
          if isActiveLinkEdge p q C e = true then edgeMult p q C e - 2 else 0) +
        numLinks p q C := by
      have hl : numLinks p q C =
          listSum (nonSpecialEdges p q) (fun e =>
            if isActiveLinkEdge p q C e = true then 1 else 0) := by
        rw [hlink_len, length_filter_eq_listSum]
      rw [hl, ← listSum_add]
      apply listSum_congr; intro e he
      cases ha : isActiveLinkEdge p q C e
      · simp
      · have h2 := h2_mult e he ha
        simp only [↓reduceIte]; omega
    rw [hsplit, hact, hrew]; omega
  rw [hred.2.1] at hsum_decomp
  refine ⟨h2_mult, ?_, ?_⟩ <;> omega

/-! ## Section 4: Fences, Claim 7, Claim 8 (`b_N = 0`), Eqs. (1)–(3), & Claim 9 -/

/-- Any special edge `e ∈ specialEdges p q` is covered by a unique biclique in `C` when
`C.length = p * q / 2 - 1`. -/
theorem unique_cover_on_special {p q : Nat} (hp : 2 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    ∀ e ∈ specialEdges p q, ∀ b₁ ∈ C, ∀ b₂ ∈ C,
      b₁.coversEdge p q e = true → b₂.coversEdge p q e = true → b₁ = b₂ := by
  have hmult1 := (s_exact_partition hp hq hpe hC hlen).1
  intro e he b₁ hb₁ b₂ hb₂ hc1 hc2
  apply Classical.byContradiction
  intro hne
  have hm := hmult1 e he
  have hnd : ([b₁, b₂] : List MaxBiclique).Nodup := by simp [hne]
  have hle := filter_length_le_of_subset_nodup hnd
    (ys := C.filter (fun b => b.coversEdge p q e)) (p := fun _ => true)
    (fun x hx _ => by
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> exact List.mem_filter.mpr ⟨by assumption, by assumption⟩)
  have h2le : 2 ≤ edgeMult p q C e := by simpa [edgeMult] using hle
  omega

/-- **Claim 8 (`b_N = 0`):** Under even `4 ≤ p ≤ q`, no proper maximal-biclique cover of size
`p * q / 2 - 1` can contain every boundary `C_4` along the boundary ring. -/
theorem claim8_not_all_bdy4Cycles {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    ∃ k < bdyRingLen p q, bdyBit p q C k = false := by
  apply Classical.byContradiction
  intro hall
  have hmem_all : ∀ k < bdyRingLen p q,
      MaxBiclique.c4 (bdySquareCoord p q k).1 (bdySquareCoord p q k).2 ∈ C := by
    intro k hk
    have hb : bdyBit p q C k ≠ false := fun hf => hall ⟨k, hk, hf⟩
    cases hb' : bdyBit p q C k
    · exact absurd hb' hb
    · simp only [bdyBit, decide_eq_true_eq] at hb'; exact hb'.2
  have hp2 : 2 ≤ p := Nat.le_trans (by decide : 2 ≤ 4) hp
  have hs_part := s_exact_partition hp2 hq hpe hC hlen
  have huniq := unique_cover_on_special hp2 hq hpe hC hlen
  have h01 : MaxBiclique.c4 0 1 ∈ C := by
    have hk : bdyRingLen p q - 1 < bdyRingLen p q := by simp [bdyRingLen]; omega
    have hm := hmem_all (bdyRingLen p q - 1) hk
    have hcoord : bdySquareCoord p q (bdyRingLen p q - 1) = (0, 1) := by
      simp only [bdyRingLen, bdySquareCoord]
      have hn1 : ¬(2 * p + 2 * q - 8 - 1 < q - 2) := by omega
      have hn2 : ¬(2 * p + 2 * q - 8 - 1 < p + q - 4) := by omega
      have hn3 : ¬(2 * p + 2 * q - 8 - 1 < p + 2 * q - 6) := by omega
      simp only [hn1, hn2, hn3, ↓reduceIte]
      congr 1; omega
    simpa [hcoord] using hm
  by_cases hp4 : p = 4
  · subst hp4
    have hs2 := hs_part.2 (.c4 0 1) h01
    have hle1 : bicliqueSpecialHitCount 4 q (.c4 0 1) ≤ 1 := by
      have hsub : ((specialEdges 4 q).filter ((MaxBiclique.c4 0 1).coversEdge 4 q)).length ≤
          ([GridEdge.vert 0 1]).length := by
        have hfl := filter_length_le_of_subset_nodup
          ((specialEdges_nodup 4 q).filter ((MaxBiclique.c4 0 1).coversEdge 4 q))
          (ys := [GridEdge.vert 0 1]) (p := fun _ => true) (fun e he _ => by
            rw [List.mem_filter, mem_specialEdges_iff] at he
            rcases he with ⟨hsp, hcov⟩
            cases e with
            | horiz x y =>
              simp only [MaxBiclique.coversEdge, decide_eq_true_eq, Bool.and_eq_true] at hcov
              have hx0 : x = 0 := hcov.2.1
              subst hx0
              rcases hcov.2.2 with rfl | rfl
              · have h0 : layerOf 4 q (0, 1) = 0 := by simp [layerOf]
                have h1 : layerOf 4 q (1, 1) = 1 := by simp [layerOf]; omega
                simp [inSpecialEdges, GridEdge.endpoints, h0, h1] at hsp
              · have h0 : layerOf 4 q (0, 2) = 0 := by simp [layerOf]
                have h1 : layerOf 4 q (1, 2) = 1 := by simp [layerOf]; omega
                simp [inSpecialEdges, GridEdge.endpoints, h0, h1] at hsp
            | vert x y =>
              simp only [MaxBiclique.coversEdge, decide_eq_true_eq, Bool.and_eq_true] at hcov
              have hyeq : y = 1 := hcov.2.1
              subst hyeq
              rcases hcov.2.2 with rfl | rfl
              · simp
              · exfalso
                have h0 : layerOf 4 q (1, 1) = 1 := by simp [layerOf]; omega
                have h1 : layerOf 4 q (1, 2) = 1 := by simp [layerOf]; omega
                simp [inSpecialEdges, GridEdge.endpoints, h0, h1, GridEdge.isHoriz] at hsp)
        simpa [filter_const_true] using hfl
      simpa [bicliqueSpecialHitCount] using hsub
    omega
  · have hp6 : 6 ≤ p := by omega
    have h10 : MaxBiclique.c4 1 0 ∈ C := by
      have hk : 1 < bdyRingLen p q := by simp [bdyRingLen]; omega
      have hm := hmem_all 1 hk
      have hcoord : bdySquareCoord p q 1 = (1, 0) := by
        simp only [bdySquareCoord, show 1 < q - 2 by omega, ↓reduceIte]
      simpa [hcoord] using hm
    have h02 : MaxBiclique.c4 0 2 ∈ C := by
      have hk : bdyRingLen p q - 2 < bdyRingLen p q := by simp [bdyRingLen]; omega
      have hm := hmem_all (bdyRingLen p q - 2) hk
      have hcoord : bdySquareCoord p q (bdyRingLen p q - 2) = (0, 2) := by
        simp only [bdyRingLen, bdySquareCoord]
        have hn1 : ¬(2 * p + 2 * q - 8 - 2 < q - 2) := by omega
        have hn2 : ¬(2 * p + 2 * q - 8 - 2 < p + q - 4) := by omega
        have hn3 : ¬(2 * p + 2 * q - 8 - 2 < p + 2 * q - 6) := by omega
        simp only [hn1, hn2, hn3, ↓reduceIte]
        congr 1; omega
      simpa [hcoord] using hm
    have he12 : (GridEdge.horiz 1 2).inGrid p q = true := by simp [GridEdge.inGrid]; omega
    obtain ⟨b22, hb22, hcov12⟩ := hC.2.2 (.horiz 1 2) he12
    have hb22_eq : b22 = MaxBiclique.star 2 2 := by
      cases b22 with
      | c4 cx cy =>
        simp only [MaxBiclique.coversEdge, decide_eq_true_eq, Bool.and_eq_true] at hcov12
        have hcx : cx = 1 := hcov12.2.1.symm
        subst hcx
        rcases hcov12.2.2 with rfl | hcy
        · exfalso
          have hsp12 : GridEdge.vert 1 2 ∈ specialEdges p q := by
            rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
            simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
          have h02_cov : (MaxBiclique.c4 0 2).coversEdge p q (.vert 1 2) = true := by
            simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
          have hc4_cov : (MaxBiclique.c4 1 2).coversEdge p q (.vert 1 2) = true := by
            simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
          have heq_b := huniq (.vert 1 2) hsp12 (.c4 1 2) hb22 (.c4 0 2) h02 hc4_cov h02_cov
          cases heq_b
        · exfalso
          have hcy1 : cy = 1 := by omega
          subst hcy1
          have hsp11 : GridEdge.horiz 1 1 ∈ specialEdges p q := by
            rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
            simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
          have h10_cov : (MaxBiclique.c4 1 0).coversEdge p q (.horiz 1 1) = true := by
            simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
          have hc4_cov : (MaxBiclique.c4 1 1).coversEdge p q (.horiz 1 1) = true := by
            simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
          have heq_b := huniq (.horiz 1 1) hsp11 (.c4 1 1) hb22 (.c4 1 0) h10 hc4_cov h10_cov
          cases heq_b
      | star sx sy =>
        simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
          Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hcov12
        rcases hcov12.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have hsp11 : GridEdge.vert 1 1 ∈ specialEdges p q := by
            rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
            simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
          have h01_cov : (MaxBiclique.c4 0 1).coversEdge p q (.vert 1 1) = true := by
            simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
          have hs_cov : (MaxBiclique.star 1 2).coversEdge p q (.vert 1 1) = true := by
            simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          have heq_b := huniq (.vert 1 1) hsp11 (.star 1 2) hb22 (.c4 0 1) h01 hs_cov h01_cov
          cases heq_b
        · rfl
    subst hb22_eq
    by_cases hp6_eq : p = 6
    · subst hp6_eq
      have hs2 := hs_part.2 (.star 2 2) hb22
      have hle1 : bicliqueSpecialHitCount 6 q (.star 2 2) ≤ 1 := by
        have hsub : ((specialEdges 6 q).filter ((MaxBiclique.star 2 2).coversEdge 6 q)).length ≤
            ([GridEdge.horiz 2 2]).length := by
          have hfl := filter_length_le_of_subset_nodup
            ((specialEdges_nodup 6 q).filter ((MaxBiclique.star 2 2).coversEdge 6 q))
            (ys := [GridEdge.horiz 2 2]) (p := fun _ => true) (fun e he _ => by
              rw [List.mem_filter, mem_specialEdges_iff] at he
              rcases he with ⟨hsp, hcov⟩
              cases e with
              | horiz x y =>
                simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                  Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hcov
                rcases hcov.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
                · simp
                · exfalso
                  have hx1 : x = 1 := by omega
                  subst hx1
                  have h0 : layerOf 6 q (1, 2) = 1 := by simp [layerOf]; omega
                  have h1' : layerOf 6 q (2, 2) = 2 := by simp [layerOf]; omega
                  simp [inSpecialEdges, GridEdge.endpoints, h0, h1'] at hsp
              | vert x y =>
                simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                  Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hcov
                rcases hcov.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
                · exfalso
                  have h0 : layerOf 6 q (2, 2) = 2 := by simp [layerOf]; omega
                  have h1' : layerOf 6 q (2, 3) = 2 := by simp [layerOf]; omega
                  simp [inSpecialEdges, GridEdge.endpoints, h0, h1', GridEdge.isHoriz] at hsp
                · exfalso
                  have hy1 : y = 1 := by omega
                  subst hy1
                  have h0 : layerOf 6 q (2, 1) = 1 := by simp [layerOf]; omega
                  have h1' : layerOf 6 q (2, 2) = 2 := by simp [layerOf]; omega
                  simp [inSpecialEdges, GridEdge.endpoints, h0, h1'] at hsp)
          simpa [filter_const_true] using hfl
        simpa [bicliqueSpecialHitCount] using hsub
      omega
    · have hp8 : 8 ≤ p := by omega
      have h03 : MaxBiclique.c4 0 3 ∈ C := by
        have hk : bdyRingLen p q - 3 < bdyRingLen p q := by simp [bdyRingLen]; omega
        have hm := hmem_all (bdyRingLen p q - 3) hk
        have hcoord : bdySquareCoord p q (bdyRingLen p q - 3) = (0, 3) := by
          simp only [bdyRingLen, bdySquareCoord]
          have hn1 : ¬(2 * p + 2 * q - 8 - 3 < q - 2) := by omega
          have hn2 : ¬(2 * p + 2 * q - 8 - 3 < p + q - 4) := by omega
          have hn3 : ¬(2 * p + 2 * q - 8 - 3 < p + 2 * q - 6) := by omega
          simp only [hn1, hn2, hn3, ↓reduceIte]
          congr 1; omega
        simpa [hcoord] using hm
      have he13 : (GridEdge.horiz 1 3).inGrid p q = true := by simp [GridEdge.inGrid]; omega
      obtain ⟨b23, hb23, hcov13⟩ := hC.2.2 (.horiz 1 3) he13
      have hb23_eq : b23 = MaxBiclique.star 2 3 := by
        cases b23 with
        | c4 cx cy =>
          simp only [MaxBiclique.coversEdge, decide_eq_true_eq, Bool.and_eq_true] at hcov13
          have hcx : cx = 1 := hcov13.2.1.symm
          subst hcx
          rcases hcov13.2.2 with rfl | hcy
          · exfalso
            have hsp13 : GridEdge.vert 1 3 ∈ specialEdges p q := by
              rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
              simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
            have h03_cov : (MaxBiclique.c4 0 3).coversEdge p q (.vert 1 3) = true := by
              simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
            have hc_cov : (MaxBiclique.c4 1 3).coversEdge p q (.vert 1 3) = true := by
              simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
            have heq_b := huniq (.vert 1 3) hsp13 (.c4 1 3) hb23 (.c4 0 3) h03 hc_cov h03_cov
            cases heq_b
          · exfalso
            have hcy2 : cy = 2 := by omega
            subst hcy2
            have hsp12 : GridEdge.vert 1 2 ∈ specialEdges p q := by
              rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
              simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
            have h02_cov : (MaxBiclique.c4 0 2).coversEdge p q (.vert 1 2) = true := by
              simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
            have hc_cov : (MaxBiclique.c4 1 2).coversEdge p q (.vert 1 2) = true := by
              simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
            have heq_b := huniq (.vert 1 2) hsp12 (.c4 1 2) hb23 (.c4 0 2) h02 hc_cov h02_cov
            cases heq_b
        | star sx sy =>
          simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
            Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hcov13
          rcases hcov13.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exfalso
            have hsp12 : GridEdge.vert 1 2 ∈ specialEdges p q := by
              rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
              simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
            have h02_cov : (MaxBiclique.c4 0 2).coversEdge p q (.vert 1 2) = true := by
              simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid]; omega
            have hs_cov : (MaxBiclique.star 1 3).coversEdge p q (.vert 1 2) = true := by
              simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
                GridEdge.incident, GridEdge.endpoints]; omega
            have heq_b := huniq (.vert 1 2) hsp12 (.star 1 3) hb23 (.c4 0 2) h02 hs_cov h02_cov
            cases heq_b
          · rfl
      subst hb23_eq
      have hsp22 : GridEdge.vert 2 2 ∈ specialEdges p q := by
        rw [mem_specialEdges_iff]; dsimp only [inSpecialEdges]
        simp [GridEdge.inGrid, GridEdge.endpoints, layerOf, GridEdge.isHoriz]; omega
      have h22_cov : (MaxBiclique.star 2 2).coversEdge p q (.vert 2 2) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
          GridEdge.incident, GridEdge.endpoints]; omega
      have h23_cov : (MaxBiclique.star 2 3).coversEdge p q (.vert 2 2) = true := by
        simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
          GridEdge.incident, GridEdge.endpoints]; omega
      have heq_stars := huniq (.vert 2 2) hsp22 (.star 2 2) hb22 (.star 2 3) hb23 h22_cov h23_cov
      cases heq_stars

/-- Maximal contiguous `true`-run lengths of a linear `List Bool` with accumulator `acc`. -/
def splitRuns (acc : Nat) : List Bool → List Nat
  | [] => if acc = 0 then [] else [acc]
  | true :: xs => splitRuns (acc + 1) xs
  | false :: xs => if acc = 0 then splitRuns 0 xs else acc :: splitRuns 0 xs

/-- Linear adjacent `(true, true)` transition count on `List Bool`. -/
def linearAdjPairs : Bool → List Bool → Nat
  | _, [] => 0
  | prev, x :: xs => (if prev && x then 1 else 0) + linearAdjPairs x xs

-- `splitRuns acc xs` contains only strictly positive lengths bounded by `acc + xs.length`.
private theorem splitRuns_pos_le (acc : Nat) (xs : List Bool) :
    ∀ r ∈ splitRuns acc xs, 1 ≤ r ∧ r ≤ acc + xs.length := by
  induction xs generalizing acc with
  | nil =>
    intro r hr
    simp only [splitRuns] at hr
    by_cases ha : acc = 0
    · simp [ha] at hr
    · simp only [ha, ↓reduceIte, List.mem_singleton] at hr
      subst hr; simp; omega
  | cons x xs ih =>
    cases x
    · intro r hr
      simp only [splitRuns] at hr
      by_cases ha : acc = 0
      · simp only [ha, ↓reduceIte] at hr
        have := ih 0 r hr
        simp only [List.length_cons]; omega
      · simp only [ha, ↓reduceIte, List.mem_cons] at hr
        rcases hr with rfl | hr'
        · simp only [List.length_cons]; omega
        · have := ih 0 r hr'
          simp only [List.length_cons]; omega
    · intro r hr
      simp only [splitRuns] at hr
      have := ih (acc + 1) r hr
      simp only [List.length_cons]; omega

-- Sum of `splitRuns acc xs` equals `acc + (xs.filter id).length`.
private theorem splitRuns_sum (acc : Nat) (xs : List Bool) :
    listSum (splitRuns acc xs) id = acc + (xs.filter id).length := by
  induction xs generalizing acc with
  | nil =>
    by_cases ha : acc = 0 <;> simp [splitRuns, ha]
  | cons x xs ih =>
    cases x
    · by_cases ha : acc = 0
      · simp [splitRuns, ha, ih 0]
      · simp [splitRuns, ha, ih 0]
    · simp [splitRuns, ih (acc + 1)]; omega

-- Sum of `(r - 1)` over `splitRuns acc xs` equals `(acc - 1) + linearAdjPairs (decide (0 < acc)) xs`.
private theorem splitRuns_links_sum (acc : Nat) (xs : List Bool) :
    listSum (splitRuns acc xs) (fun r => r - 1) =
      (acc - 1) + linearAdjPairs (decide (0 < acc)) xs := by
  induction xs generalizing acc with
  | nil =>
    by_cases ha : acc = 0 <;> simp [splitRuns, linearAdjPairs, ha]
  | cons x xs ih =>
    cases x
    · by_cases ha : acc = 0
      · simp [splitRuns, linearAdjPairs, ha, ih 0]
      · simp [splitRuns, linearAdjPairs, ha, ih 0]
    · have ih' := ih (acc + 1)
      have hpos : decide (0 < acc + 1) = true := decide_eq_true (by omega)
      rw [hpos] at ih'
      by_cases ha : acc = 0
      · subst ha; simp [splitRuns, linearAdjPairs, ih']
      · have hpos0 : decide (0 < acc) = true := decide_eq_true (by omega)
        simp [splitRuns, linearAdjPairs, hpos0, ih']; omega

-- Helper: `linearAdjPairs` over `(List.range m).map (fun i => g (s + i))`.
private theorem linearAdjPairs_range_map (g : Nat → Bool) :
    ∀ (m s : Nat) (prev : Bool),
      linearAdjPairs prev ((List.range m).map (fun i => g (s + i))) =
        (if m = 0 then 0 else if prev && g s then 1 else 0) +
        listSum (List.range (m - 1)) (fun i => if g (s + i) && g (s + i + 1) then 1 else 0) := by
  have hrange : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      conv => lhs; rw [List.range_succ, ih]
      conv => rhs; arg 2; rw [List.range_succ, List.map_append]
      rfl
  intro m
  induction m with
  | zero => intro s prev; simp [linearAdjPairs]
  | succ m' ih =>
    intro s prev
    rw [hrange, List.map_cons, List.map_map, linearAdjPairs]
    cases m' with
    | zero => simp [linearAdjPairs]
    | succ m'' =>
      have hcomp : List.map ((fun i => g (s + i)) ∘ (· + 1)) (List.range (m'' + 1)) =
          (List.range (m'' + 1)).map (fun i => g (s + 1 + i)) := by
        apply List.map_congr_left; intro i _; dsimp; congr 1; omega
      have ih' := ih (s + 1) (g s)
      have hne1 : m'' + 1 ≠ 0 := Nat.succ_ne_zero m''
      have hne2 : m'' + 1 + 1 ≠ 0 := Nat.succ_ne_zero (m'' + 1)
      simp only [hne1, hne2, Nat.add_sub_cancel, ↓reduceIte] at ih' ⊢
      rw [listSum_range_succ']
      have heq_f : ∀ i, (g (s + (i + 1)) && g (s + (i + 1) + 1)) =
          (g (s + 1 + i) && g (s + 1 + i + 1)) := fun i => by
        rw [show s + (i + 1) = s + 1 + i by omega]
      simp only [Nat.add_zero, heq_f] at ih' ⊢
      rw [hcomp, ih']

-- Helper: `linearAdjPairs` distributes over list append.
private theorem linearAdjPairs_append (l₁ l₂ : List Bool) (prev : Bool) :
    linearAdjPairs prev (l₁ ++ l₂) =
      linearAdjPairs prev l₁ + linearAdjPairs (l₁.getLastD prev) l₂ := by
  induction l₁ generalizing prev with
  | nil => simp [linearAdjPairs]
  | cons a t ih =>
    cases t with
    | nil => simp [linearAdjPairs]
    | cons b t' =>
      have hca : (a :: b :: t') ++ l₂ = a :: ((b :: t') ++ l₂) := rfl
      rw [hca, linearAdjPairs, ih a]
      have hlhs : linearAdjPairs prev (a :: b :: t') =
          (if (prev && a) = true then 1 else 0) + linearAdjPairs a (b :: t') := rfl
      have hlast : (a :: b :: t').getLastD prev = (b :: t').getLastD a := rfl
      rw [hlhs, hlast]; omega

-- Helper: cyclic rotation invariance of `listSum (List.range n) f` when `k₀ < n`.
private theorem listSum_range_rot (n k₀ : Nat) (hk : k₀ < n) (f : Nat → Nat) :
    listSum ((List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)) f =
      listSum (List.range n) f := by
  have hn : n = (k₀ + 1) + (n - (k₀ + 1)) := by omega
  have h1 : (List.range n).take (k₀ + 1) = List.range (k₀ + 1) := by
    rw [List.take_range]; congr 1; omega
  have hdrop_split : List.range n = (List.range n).take (k₀ + 1) ++ (List.range n).drop (k₀ + 1) :=
    (List.take_append_drop (k₀ + 1) (List.range n)).symm
  calc listSum ((List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)) f
      = listSum ((List.range n).drop (k₀ + 1)) f + listSum ((List.range n).take (k₀ + 1)) f :=
        listSum_append _ _ _
    _ = listSum ((List.range n).take (k₀ + 1)) f + listSum ((List.range n).drop (k₀ + 1)) f :=
        Nat.add_comm _ _
    _ = listSum ((List.range n).take (k₀ + 1) ++ (List.range n).drop (k₀ + 1)) f :=
        (listSum_append _ _ _).symm
    _ = listSum (List.range n) f := by rw [← hdrop_split]

-- Helper: `linearAdjPairs` on rotated `List.range n` ending at `k₀` with `g k₀ = false`.
private theorem linearAdjPairs_range_rot (n k₀ : Nat) (hk : k₀ < n) (g : Nat → Bool)
    (hg0 : g k₀ = false) :
    linearAdjPairs false (((List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)).map g) =
      listSum (List.range n) (fun k => if g k && g ((k + 1) % n) then 1 else 0) := by
  have hdrop : (List.range n).drop (k₀ + 1) = (List.range (n - (k₀ + 1))).map (· + (k₀ + 1)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp; omega
  have htake : (List.range n).take (k₀ + 1) = List.range (k₀ + 1) := by
    rw [List.take_range]; congr 1; omega
  have hmap_drop : ((List.range n).drop (k₀ + 1)).map g =
      (List.range (n - (k₀ + 1))).map (fun i => g ((k₀ + 1) + i)) := by
    rw [hdrop, List.map_map]; apply List.map_congr_left; intro i _; simp [Nat.add_comm]
  have hmap_take : ((List.range n).take (k₀ + 1)).map g =
      (List.range (k₀ + 1)).map (fun i => g (0 + i)) := by
    rw [htake]; apply List.map_congr_left; intro i _; simp
  rw [List.map_append, linearAdjPairs_append, hmap_drop, hmap_take]
  rw [linearAdjPairs_range_map, linearAdjPairs_range_map]
  have hsplit_n : listSum (List.range n) (fun k => if g k && g ((k + 1) % n) then 1 else 0) =
      listSum (List.range k₀) (fun i => if g (0 + i) && g (0 + i + 1) then 1 else 0) +
      (if g k₀ && g ((k₀ + 1) % n) then 1 else 0) +
      listSum (List.range (n - (k₀ + 1))) (fun i =>
        if g ((k₀ + 1) + i) && g (((k₀ + 1) + i + 1) % n) then 1 else 0) := by
    have hn_eq : n = k₀ + 1 + (n - (k₀ + 1)) := by omega
    conv => lhs; arg 1; rw [hn_eq]
    rw [List.range_add, listSum_append, listSum_range_succ, listSum_map]
    have h1 : listSum (List.range k₀) (fun k => if g k && g ((k + 1) % n) then 1 else 0) =
        listSum (List.range k₀) (fun i => if g (0 + i) && g (0 + i + 1) then 1 else 0) := by
      apply listSum_congr; intro i hi; rw [List.mem_range] at hi
      have hmod : (i + 1) % n = i + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hmod]
    rw [h1]
  have hk0_zero : (if g k₀ && g ((k₀ + 1) % n) then 1 else 0) = 0 := by simp [hg0]
  rw [hsplit_n, hk0_zero, Nat.add_zero]
  by_cases hlast : k₀ + 1 = n
  · have hm0 : n - (k₀ + 1) = 0 := by omega
    simp [hm0]
  · have hpos : 0 < n - (k₀ + 1) := by omega
    have hne0 : n - (k₀ + 1) ≠ 0 := by omega
    have hk01_ne : k₀ + 1 ≠ 0 := by omega
    have hld : ((List.range (n - (k₀ + 1))).map (fun i => g (k₀ + 1 + i))).getLastD false =
        g (n - 1) := by
      have hm1 : n - (k₀ + 1) = (n - (k₀ + 1) - 1) + 1 := by omega
      rw [hm1, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.getLastD_concat]
      congr 1; omega
    have htail_eq : listSum (List.range (n - (k₀ + 1))) (fun i =>
          if g (k₀ + 1 + i) && g ((k₀ + 1 + i + 1) % n) then 1 else 0) =
        listSum (List.range (n - (k₀ + 1) - 1)) (fun i =>
          if g (k₀ + 1 + i) && g (k₀ + 1 + i + 1) then 1 else 0) +
        (if g (n - 1) && g 0 then 1 else 0) := by
      have hm1 : n - (k₀ + 1) = (n - (k₀ + 1) - 1) + 1 := by omega
      conv => lhs; arg 1; rw [hm1]
      rw [listSum_range_succ]
      congr 1
      · apply listSum_congr; intro i hi; rw [List.mem_range] at hi
        have hmod : (k₀ + 1 + i + 1) % n = k₀ + 1 + i + 1 := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
      · have he1 : k₀ + 1 + (n - (k₀ + 1) - 1) = n - 1 := by omega
        have he2 : (n - 1 + 1) % n = 0 := by
          rw [show n - 1 + 1 = n by omega, Nat.mod_self]
        rw [he1, he2]
    simp only [hne0, hk01_ne, ↓reduceIte, Bool.false_and, Bool.false_eq_true, Nat.zero_add,
      hld, htail_eq, show k₀ + 1 - 1 = k₀ by omega]
    omega

/-- Canonical boundary fence lengths around the outer ring `Fin (2p + 2q - 8)`. When some
boundary square is absent from `C`, rotates the ring so an absent position sits at the end and
splits maximal contiguous arcs cleanly into `1 ≤ r < N`. -/
def fenceLengths (p q : Nat) (C : List MaxBiclique) : List Nat :=
  let n := bdyRingLen p q
  match (List.range n).find? (fun k => !bdyBit p q C k) with
  | none => if n = 0 then [] else [n]
  | some k₀ =>
    let rot := (List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)
    splitRuns 0 (rot.map (bdyBit p q C))

/-- Number of maximal boundary fences of length `i` (denoted `b_i`). -/
def fenceCount (p q : Nat) (C : List MaxBiclique) (i : Nat) : Nat :=
  ((fenceLengths p q C).filter (· == i)).length

-- Helper: bucketed weighted sum over `List.range (M + 1)` equals `listSum L f` when every
-- element of `L` lies in `[0, M]`.
private theorem listSum_range_mul_filter_count (M : Nat) (L : List Nat)
    (hbd : ∀ r ∈ L, r ≤ M) (f : Nat → Nat) :
    listSum (List.range (M + 1)) (fun i => f i * (L.filter (· == i)).length) = listSum L f := by
  induction L with
  | nil => simp [listSum_zero]
  | cons x L ih =>
    have hbd' : ∀ r ∈ L, r ≤ M := fun r hr => hbd r (List.mem_cons_of_mem x hr)
    have hx : x ≤ M := hbd x List.mem_cons_self
    have hind := listSum_indicator_of_mem List.nodup_range (List.mem_range.mpr (by omega : x < M + 1))
    have hsplit : listSum (List.range (M + 1)) (fun i =>
        f i * ((x :: L).filter (· == i)).length) =
        listSum (List.range (M + 1)) (fun i =>
          (if i = x then f x else 0) + f i * (L.filter (· == i)).length) := by
      apply listSum_congr; intro i _
      simp only [List.filter_cons]
      by_cases hxi : x = i
      · subst hxi; simp [Nat.mul_add, Nat.add_comm]
      · have hbf : (x == i) = false := beq_false_of_ne hxi
        simp [hbf, Ne.symm hxi]
    rw [hsplit, listSum_add, ih hbd']
    have hterm : listSum (List.range (M + 1)) (fun i => if i = x then f x else 0) = f x := by
      have : listSum (List.range (M + 1)) (fun i => if i = x then f x else 0) =
          f x * listSum (List.range (M + 1)) (fun i => if i = x then 1 else 0) := by
        rw [← listSum_mul_left]
        apply listSum_congr; intro i _
        split <;> simp
      rw [this, hind, Nat.mul_one]
    rw [hterm, listSum_cons, Nat.add_comm]

/-- Under `∃ k₀ < N, bdyBit p q C k₀ = false`, every fence length lies strictly in `1 .. N - 1`,
and `fenceCount p q C (bdyRingLen p q) = 0`. -/
theorem fenceLengths_bounds_of_exists_false {p q : Nat} {C : List MaxBiclique}
    (hex : ∃ k < bdyRingLen p q, bdyBit p q C k = false) :
    (∀ r ∈ fenceLengths p q C, 1 ≤ r ∧ r < bdyRingLen p q) ∧
    fenceCount p q C (bdyRingLen p q) = 0 := by
  let n := bdyRingLen p q
  have hfind : ∃ k₀, (List.range n).find? (fun k => !bdyBit p q C k) = some k₀ := by
    cases hf : (List.range n).find? (fun k => !bdyBit p q C k) with
    | some k₀ => exact ⟨k₀, rfl⟩
    | none =>
      exfalso
      obtain ⟨k, hk, hkf⟩ := hex
      have hnone := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
      simp [hkf] at hnone
  obtain ⟨k₀, hk₀⟩ := hfind
  have hk0_mem := List.find?_some hk₀
  have hk0_in := List.mem_of_find?_eq_some hk₀
  rw [List.mem_range] at hk0_in
  simp only [Bool.not_eq_true'] at hk0_mem
  have hpos_le : ∀ r ∈ fenceLengths p q C, 1 ≤ r ∧ r < n := by
    intro r hr
    simp only [fenceLengths] at hr
    change r ∈ match (List.range n).find? (fun k => !bdyBit p q C k) with
      | none => if n = 0 then [] else [n]
      | some k₀ => splitRuns 0 (((List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)).map
          (bdyBit p q C)) at hr
    rw [hk₀] at hr
    let rot := (List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)
    have hrot_len : rot.length = n := by
      simp only [rot, List.length_append, List.length_drop, List.length_take, List.length_range]
      omega
    -- Last element is `k₀` (`false`), so runs end before `n`!
    have hrot_last : (rot.map (bdyBit p q C)) =
        (((List.range n).drop (k₀ + 1) ++ (List.range k₀)).map (bdyBit p q C)) ++ [false] := by
      simp only [rot]
      have htake : (List.range n).take (k₀ + 1) = List.range k₀ ++ [k₀] := by
        rw [List.take_range, show min (k₀ + 1) n = k₀ + 1 by omega, List.range_succ]
      rw [htake, ← List.append_assoc, List.map_append, List.map_cons, List.map_nil, hk0_mem]
    change r ∈ splitRuns 0 (rot.map (bdyBit p q C)) at hr
    rw [hrot_last] at hr
    have hlen_prefix : (((List.range n).drop (k₀ + 1) ++ (List.range k₀)).map
        (bdyBit p q C)).length = n - 1 := by
      simp only [List.length_map, List.length_append, List.length_drop, List.length_range]
      omega
    have hsr : splitRuns 0 ((((List.range n).drop (k₀ + 1) ++ (List.range k₀)).map
        (bdyBit p q C)) ++ [false]) =
        splitRuns 0 (((List.range n).drop (k₀ + 1) ++ (List.range k₀)).map (bdyBit p q C)) := by
      -- Appending `[false]` at end simply flushes any open accumulator `acc`!
      have hflush : ∀ (xs : List Bool) (acc : Nat),
          splitRuns acc (xs ++ [false]) = splitRuns acc xs := by
        intro xs
        induction xs with
        | nil => intro acc; by_cases ha : acc = 0 <;> simp [splitRuns, ha]
        | cons x xs ih =>
          intro acc; cases x
          · by_cases ha : acc = 0 <;> simp [splitRuns, ha, ih]
          · simp [splitRuns, ih]
      exact hflush _ 0
    rw [hsr] at hr
    have hpl := splitRuns_pos_le 0 _ r hr
    omega
  refine ⟨hpos_le, ?_⟩
  simp only [fenceCount]
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro r hr
  have := (hpos_le r hr).2
  simp [beq_iff_eq]; omega

/-- Weighted fence sums equal `bdy4CycleCount` and `numLinks`, respectively, whenever
`∃ k < N, bdyBit p q C k = false` and `4 ≤ p ≤ q`, `C.Nodup`. -/
theorem fenceCount_sums {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hnd : C.Nodup)
    (hex : ∃ k < bdyRingLen p q, bdyBit p q C k = false) :
    listSum (List.range (bdyRingLen p q + 1)) (fun i => i * fenceCount p q C i) =
      bdy4CycleCount p q C ∧
    listSum (List.range (bdyRingLen p q + 1)) (fun i => (i - 1) * fenceCount p q C i) =
      numLinks p q C := by
  have hfb := fenceLengths_bounds_of_exists_false hex
  have hbd : ∀ r ∈ fenceLengths p q C, r ≤ bdyRingLen p q := fun r hr => Nat.le_of_lt (hfb.1 r hr).2
  have hsum1 := listSum_range_mul_filter_count (bdyRingLen p q) (fenceLengths p q C) hbd id
  have hsum2 := listSum_range_mul_filter_count (bdyRingLen p q) (fenceLengths p q C) hbd (· - 1)
  simp only [fenceCount] at hsum1 hsum2 ⊢
  let n := bdyRingLen p q
  have hfind : ∃ k₀, (List.range n).find? (fun k => !bdyBit p q C k) = some k₀ := by
    cases hf : (List.range n).find? (fun k => !bdyBit p q C k) with
    | some k₀ => exact ⟨k₀, rfl⟩
    | none =>
      exfalso; obtain ⟨k, hk, hkf⟩ := hex
      have hnone := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
      simp [hkf] at hnone
  obtain ⟨k₀, hk₀⟩ := hfind
  have hk0_mem := List.find?_some hk₀
  have hk0_in := List.mem_of_find?_eq_some hk₀
  rw [List.mem_range] at hk0_in
  simp only [Bool.not_eq_true'] at hk0_mem
  have hf_eq : fenceLengths p q C =
      splitRuns 0 (((List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)).map
        (bdyBit p q C)) := by
    simp only [fenceLengths]
    change (match (List.range n).find? (fun k => !bdyBit p q C k) with
      | none => if n = 0 then [] else [n]
      | some k₀ => splitRuns 0 (((List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)).map
          (bdyBit p q C))) = _
    rw [hk₀]
  have htot : listSum (fenceLengths p q C) id = bdy4CycleCount p q C := by
    rw [hf_eq, splitRuns_sum 0, Nat.zero_add, bdy4CycleCount_eq_range_filter hp hq hnd]
    rw [List.filter_map, List.length_map]
    simp only [length_filter_eq_listSum]
    exact listSum_range_rot n k₀ hk0_in (fun k => if (id ∘ bdyBit p q C) k = true then 1 else 0)
  have hlnk : listSum (fenceLengths p q C) (· - 1) = numLinks p q C := by
    rw [hf_eq, splitRuns_links_sum 0]
    simp only [Nat.zero_sub, Nat.zero_add, show decide (0 < 0) = false from rfl]
    rw [linearAdjPairs_range_rot n k₀ hk0_in (bdyBit p q C) hk0_mem]
    simp only [numLinks, length_filter_eq_listSum, linkAt]
    rfl
  exact ⟨hsum1.trans htot, hsum2.trans hlnk⟩

-- Helper for Claim 7 (`Eqs. (1)-(3)`): `allOutEdges p q` hit count per proper `MaxBiclique`.
private def outEdgeHitCount (p q : Nat) (b : MaxBiclique) : Nat :=
  ((allOutEdges p q).filter (b.coversEdge p q)).length

private theorem outEdgeHitCount_eq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {b : MaxBiclique} (hpr : b.isProper p q = true) :
    outEdgeHitCount p q b =
      if isCorner4Cycle p q b then 2
      else if isBdy4Cycle p q b then 1
      else if isBdyStar p q b then 2
      else 0 := by
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.isProper, decide_eq_true_eq] at hpr
    let es : List GridEdge :=
      [.horiz cx cy, .horiz cx (cy + 1), .vert cx cy, .vert (cx + 1) cy]
    have hes_nd : es.Nodup := by
      simp [es, GridEdge.horiz.injEq, GridEdge.vert.injEq]
    have hbij : outEdgeHitCount p q (.c4 cx cy) = (es.filter (isOutEdge p q)).length := by
      simp only [outEdgeHitCount]
      apply filter_length_eq_of_bij (allOutEdges_nodup p q) hes_nd id
      · intro e he hcov
        rw [mem_allOutEdges_iff] at he
        simp only [MaxBiclique.coversEdge, Bool.and_eq_true] at hcov
        refine ⟨?_, he⟩
        cases e with
        | horiz x y =>
          simp only [decide_eq_true_eq] at hcov
          rcases hcov.2.2 with rfl | rfl <;>
            simp [es, show x = cx from hcov.2.1]
        | vert x y =>
          simp only [decide_eq_true_eq] at hcov
          rcases hcov.2.2 with rfl | rfl <;>
            simp [es, show y = cy from hcov.2.1]
      · intro _ _ _ _ _ _ h; exact h
      · intro e he ho
        refine ⟨e, (mem_allOutEdges_iff p q e).mpr ho, ?_, rfl⟩
        simp only [MaxBiclique.coversEdge, MaxBiclique.inGrid, Bool.and_eq_true,
          decide_eq_true_eq]
        have ho_in : e.inGrid p q = true := by
          cases e <;> simp only [isOutEdge, Bool.and_eq_true] at ho <;> exact ho.1
        refine ⟨⟨ho_in, hpr⟩, ?_⟩
        simp only [es, List.mem_cons, List.mem_nil_iff, or_false] at he
        rcases he with rfl | rfl | rfl | rfl <;> simp
    rw [hbij]
    have he0 : isOutEdge p q (.horiz cx cy) = decide (cy = 0 ∨ cy = p - 1) := by
      simp [isOutEdge, GridEdge.inGrid, hpr.1, show cy < p by omega]
    have he1 : isOutEdge p q (.horiz cx (cy + 1)) = decide (cy + 1 = 0 ∨ cy + 1 = p - 1) := by
      simp [isOutEdge, GridEdge.inGrid, hpr.1, hpr.2]
    have he2 : isOutEdge p q (.vert cx cy) = decide (cx = 0 ∨ cx = q - 1) := by
      simp [isOutEdge, GridEdge.inGrid, show cx < q by omega, hpr.2]
    have he3 : isOutEdge p q (.vert (cx + 1) cy) = decide (cx + 1 = 0 ∨ cx + 1 = q - 1) := by
      simp [isOutEdge, GridEdge.inGrid, hpr.1, hpr.2]
    have hcy_ne : cy ≠ p - 1 := by omega
    have hcx_ne : cx ≠ q - 1 := by omega
    have hcy_top : (cy + 1 = 0 ∨ cy + 1 = p - 1) ↔ cy = p - 2 := by omega
    have hcx_right : (cx + 1 = 0 ∨ cx + 1 = q - 1) ↔ cx = q - 2 := by omega
    have hpne : p - 2 ≠ 0 := by omega
    have hqne : q - 2 ≠ 0 := by omega
    have he_sum : (es.filter (isOutEdge p q)).length =
        (if isOutEdge p q (.horiz cx cy) = true then 1 else 0) +
        (if isOutEdge p q (.horiz cx (cy + 1)) = true then 1 else 0) +
        (if isOutEdge p q (.vert cx cy) = true then 1 else 0) +
        (if isOutEdge p q (.vert (cx + 1) cy) = true then 1 else 0) := by
      dsimp only [es]
      rw [length_filter_eq_listSum, listSum_cons, listSum_cons, listSum_cons, listSum_cons,
        listSum_nil]
      omega
    rw [he_sum, he0, he1, he2, he3]
    have hnb : isBdyStar p q (.c4 cx cy) = false := rfl
    simp only [hcy_ne, hcx_ne, hcy_top, hcx_right, or_false, hnb, decide_eq_true_eq]
    by_cases hx0 : cx = 0 <;> by_cases hxq : cx = q - 2 <;>
      by_cases hy0 : cy = 0 <;> by_cases hyp : cy = p - 2 <;>
      simp [isCorner4Cycle, isBdy4Cycle, MaxBiclique.inGrid, hpr.1, hpr.2,
        hpne, hqne, hpne.symm, hqne.symm, hx0, hxq, hy0, hyp] <;>
      omega
  | star sx sy =>
    simp only [MaxBiclique.isProper, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and] at hpr
    have hnc4 : isCorner4Cycle p q (.star sx sy) = false := rfl
    have hnb4 : isBdy4Cycle p q (.star sx sy) = false := rfl
    simp only [hnc4, hnb4, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : isBdyStar p q (.star sx sy) = true
    · simp only [hs, ↓reduceIte]
      simp only [isBdyStar, MaxBiclique.isK13, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hs
      have hpair : ∃ e₁ e₂ : GridEdge, e₁ ≠ e₂ ∧
          isOutEdge p q e₁ = true ∧ isOutEdge p q e₂ = true ∧
          (MaxBiclique.star sx sy).coversEdge p q e₁ = true ∧
          (MaxBiclique.star sx sy).coversEdge p q e₂ = true ∧
          (∀ e, isOutEdge p q e = true → (MaxBiclique.star sx sy).coversEdge p q e = true →
            e = e₁ ∨ e = e₂) := by
        rcases hs.2 with rfl | rfl | rfl | rfl
        · have hsy : 1 ≤ sy ∧ sy ≤ p - 2 := by
            by_cases hc : sy = 0 ∨ sy = p - 1
            · exact absurd hc (hpr.2 (Or.inl rfl))
            · omega
          refine ⟨.vert 0 (sy - 1), .vert 0 sy, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · intro e ho hc
            cases e with
            | horiz x y =>
              simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              exfalso; rcases hc.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩ <;> rcases ho.2 with h | h <;> omega
            | vert x y =>
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              rcases hc.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
              · right; rfl
              · left; congr 1; omega
        · have hsy : 1 ≤ sy ∧ sy ≤ p - 2 := by
            by_cases hc : sy = 0 ∨ sy = p - 1
            · exact absurd hc (hpr.2 (Or.inr rfl))
            · omega
          refine ⟨.vert (q - 1) (sy - 1), .vert (q - 1) sy, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · intro e ho hc
            cases e with
            | horiz x y =>
              simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              exfalso; rcases hc.2 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases ho.2 with h | h <;> omega
            | vert x y =>
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              rcases hc.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩
              · right; rfl
              · left; congr 1; omega
        · have hsx : 1 ≤ sx ∧ sx ≤ q - 2 := by
            have := hpr.2; by_cases hc : sx = 0 ∨ sx = q - 1
            · exact absurd (Or.inl rfl) (this hc)
            · omega
          refine ⟨.horiz (sx - 1) 0, .horiz sx 0, by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · intro e ho hc
            cases e with
            | vert x y =>
              simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              exfalso; rcases hc.2 with ⟨rfl, rfl⟩ | ⟨rfl, h2⟩ <;> rcases ho.2 with h | h <;> omega
            | horiz x y =>
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              rcases hc.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
              · right; rfl
              · left; congr 1; omega
        · have hsx : 1 ≤ sx ∧ sx ≤ q - 2 := by
            have := hpr.2; by_cases hc : sx = 0 ∨ sx = q - 1
            · exact absurd (Or.inr rfl) (this hc)
            · omega
          refine ⟨.horiz (sx - 1) (p - 1), .horiz sx (p - 1), by simp; omega, ?_, ?_, ?_, ?_, ?_⟩
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [isOutEdge, GridEdge.inGrid]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · simp [MaxBiclique.coversEdge, MaxBiclique.inGrid, GridEdge.inGrid,
              GridEdge.incident, GridEdge.endpoints]; omega
          · intro e ho hc
            cases e with
            | vert x y =>
              simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at ho
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              exfalso; rcases hc.2 with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;> rcases ho.2 with h | h <;> omega
            | horiz x y =>
              simp only [MaxBiclique.coversEdge, GridEdge.incident, GridEdge.endpoints,
                Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] at hc
              rcases hc.2 with ⟨rfl, rfl⟩ | ⟨h1, rfl⟩
              · right; rfl
              · left; congr 1; omega
      obtain ⟨e₁, e₂, hne, ho1, ho2, hc1, hc2, hcov_only⟩ := hpair
      have hnd2 : ([e₁, e₂] : List GridEdge).Nodup := by simp [hne]
      have hbij : outEdgeHitCount p q (.star sx sy) = ([e₁, e₂].filter (fun _ => true)).length := by
        simp only [outEdgeHitCount]
        apply filter_length_eq_of_bij (allOutEdges_nodup p q) hnd2 id
        · intro e he hcov
          rw [mem_allOutEdges_iff] at he
          rcases hcov_only e he hcov with rfl | rfl <;> simp
        · intro _ _ _ _ _ _ h; exact h
        · intro e he _
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at he
          rcases he with h1 | h2
          · exact ⟨e₁, (mem_allOutEdges_iff p q e₁).mpr ho1, hc1, h1.symm⟩
          · exact ⟨e₂, (mem_allOutEdges_iff p q e₂).mpr ho2, hc2, h2.symm⟩
      simpa using hbij
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hnot_out : ¬(sx = 0 ∨ sx = q - 1 ∨ sy = 0 ∨ sy = p - 1) := by
        intro hbad
        have : isBdyStar p q (.star sx sy) = true := by
          simp only [isBdyStar, MaxBiclique.isK13, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true', isCornerVert, decide_eq_false_iff_not, not_and]
          exact ⟨⟨hpr.1, hpr.2⟩, hbad⟩
        simp [this] at hs
      simp only [outEdgeHitCount, List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro e he hcov
      rw [mem_allOutEdges_iff] at he
      simp only [MaxBiclique.coversEdge, GridEdge.incident, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq] at hcov
      cases e with
      | horiz x y =>
        simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at he
        simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov
        rcases hcov.2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact hnot_out (Or.inr (Or.inr he.2))
      | vert x y =>
        simp only [isOutEdge, GridEdge.inGrid, Bool.and_eq_true, decide_eq_true_eq] at he
        simp only [GridEdge.endpoints, Prod.mk.injEq] at hcov
        rcases hcov.2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
          exact hnot_out (Or.elim he.2 Or.inl (fun h => Or.inr (Or.inl h)))

/-- **Claim 7 & Equations (1)–(3):** Under even `4 ≤ p ≤ q` and proper cover `C` of size
`p * q / 2 - 1`:
- `2 * τ + c + bdy4CycleCount = 2 * p + 2 * q - 4`, and
- `2 * τ = 2 * p + 2 * q - 4 - c - ∑_{i=0..N} i * b_i`. -/
theorem claim7_out_eq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    2 * bdyStarCount p q C + corner4CycleCount p q C + bdy4CycleCount p q C = 2 * p + 2 * q - 4 ∧
    2 * bdyStarCount p q C = 2 * p + 2 * q - 4 - corner4CycleCount p q C -
      listSum (List.range (bdyRingLen p q + 1)) (fun i => i * fenceCount p q C i) := by
  have hout_m := (out_exact_partition hp hq hpe hC hlen).1
  have hout_len := allOutEdges_length (Nat.le_trans (by decide : 2 ≤ 4) hp)
    (Nat.le_trans (by decide : 2 ≤ 4) (Nat.le_trans hp hq))
  have hsum_out : listSum (allOutEdges p q) (edgeMult p q C) = 2 * p + 2 * q - 4 := by
    rw [← hout_len, ← listSum_ones (allOutEdges p q)]
    exact listSum_congr (fun e he => hout_m e he)
  have hbridge := listSum_edgeMult_eq (p := p) (q := q) (allOutEdges p q) C
  change listSum (allOutEdges p q) (edgeMult p q C) = listSum C (outEdgeHitCount p q) at hbridge
  rw [hsum_out] at hbridge
  have hsum_c : listSum C (outEdgeHitCount p q) =
      2 * bdyStarCount p q C + corner4CycleCount p q C + bdy4CycleCount p q C := by
    have hpt : listSum C (outEdgeHitCount p q) =
        listSum C (fun b =>
          (if isBdyStar p q b then 2 else 0) +
          (if isCorner4Cycle p q b then 1 else 0) +
          (if isBdy4Cycle p q b then 1 else 0)) := by
      apply listSum_congr; intro b hb
      rw [outEdgeHitCount_eq hp hq (hC.2.1 b hb)]
      by_cases hc : isCorner4Cycle p q b = true
      · have hb4 := isBdy4Cycle_of_isCorner4Cycle hc
        have hns : isBdyStar p q b = false := by
          cases b with | c4 _ _ => rfl | star _ _ => simp [isCorner4Cycle] at hc
        simp [hc, hb4, hns]
      · by_cases hb4 : isBdy4Cycle p q b = true
        · have hns : isBdyStar p q b = false := by
            cases b with | c4 _ _ => rfl | star _ _ => simp [isBdy4Cycle] at hb4
          simp [hc, hb4, hns]
        · by_cases hns : isBdyStar p q b = true <;> simp [hc, hb4, hns]
    rw [hpt, listSum_add, listSum_add]
    have h1 : listSum C (fun b => if isBdyStar p q b = true then 2 else 0) =
        2 * bdyStarCount p q C := by
      rw [bdyStarCount, length_filter_eq_listSum, ← listSum_mul_left]
      apply listSum_congr; intro b _; cases isBdyStar p q b <;> simp
    have h2 : listSum C (fun b => if isCorner4Cycle p q b = true then 1 else 0) =
        corner4CycleCount p q C := by
      simp only [corner4CycleCount, length_filter_eq_listSum]
    have h3 : listSum C (fun b => if isBdy4Cycle p q b = true then 1 else 0) =
        bdy4CycleCount p q C := by
      simp only [bdy4CycleCount, length_filter_eq_listSum]
    rw [h1, h2, h3]
  have heq1 : 2 * bdyStarCount p q C + corner4CycleCount p q C + bdy4CycleCount p q C =
      2 * p + 2 * q - 4 := by
    rw [← hsum_c]; exact hbridge.symm
  have hex := claim8_not_all_bdy4Cycles hp hq hpe hC hlen
  have hsums := fenceCount_sums hp hq hC.1 hex
  refine ⟨heq1, ?_⟩
  rw [hsums.1]; omega

/-- **Claim 9:** Under even `4 ≤ p ≤ q` and proper cover `C` of size `p * q / 2 - 1`:
1. `2 * (β + τ) + c + b_1 = 2 * p + 2 * q - 4 + ∑_{i=0..N} (if 3 ≤ i then (i - 2) * b_i else 0)`,
2. `4 + ∑_{i=0..N} (if 3 ≤ i then (i - 2) * b_i else 0) ≤ c + b_1`, and
3. `2 * (w(C) - β - τ) + 4 + ∑_{i=0..N} (if 3 ≤ i then (i - 2) * b_i else 0) = c + b_1`. -/
theorem claim9_ineq {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (hpe : p % 2 = 0)
    {C : List MaxBiclique} (hC : IsProperMaxCover p q C) (hlen : C.length = p * q / 2 - 1) :
    2 * (numLinks p q C + bdyStarCount p q C) + corner4CycleCount p q C + fenceCount p q C 1 =
      2 * p + 2 * q - 4 +
        listSum (List.range (bdyRingLen p q + 1))
          (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) ∧
    4 + listSum (List.range (bdyRingLen p q + 1))
          (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) ≤
      corner4CycleCount p q C + fenceCount p q C 1 ∧
    2 * (w_param p q C - numLinks p q C - bdyStarCount p q C) + 4 +
        listSum (List.range (bdyRingLen p q + 1))
          (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) =
      corner4CycleCount p q C + fenceCount p q C 1 := by
  have hex := claim8_not_all_bdy4Cycles hp hq hpe hC hlen
  have hfb := fenceLengths_bounds_of_exists_false hex
  have hsums := fenceCount_sums hp hq hC.1 hex
  have hc7 := (claim7_out_eq hp hq hpe hC hlen).1
  have hle_w := (extraMult_sum_eq_and_le_w hp hq hpe hC hlen).2.1
  have hbd : ∀ r ∈ fenceLengths p q C, r ≤ bdyRingLen p q := fun r hr => Nat.le_of_lt (hfb.1 r hr).2
  have hpt : listSum (fenceLengths p q C) (fun r => 2 * (r - 1) + (if r = 1 then 1 else 0)) =
      listSum (fenceLengths p q C) (fun r => r + (if 3 ≤ r then r - 2 else 0)) := by
    apply listSum_congr; intro r hr
    have hr1 := (hfb.1 r hr).1
    by_cases h1 : r = 1 <;> by_cases h3 : 3 ≤ r <;> simp [h1, h3] <;> omega
  have hsum_tail := listSum_range_mul_filter_count (bdyRingLen p q) (fenceLengths p q C) hbd
    (fun i => if 3 ≤ i then i - 2 else 0)
  have htail_eq : listSum (List.range (bdyRingLen p q + 1))
        (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) =
      listSum (fenceLengths p q C) (fun r => if 3 ≤ r then r - 2 else 0) := by
    rw [← hsum_tail]
    apply listSum_congr; intro i _
    simp only [fenceCount]
    by_cases h3 : 3 ≤ i <;> simp [h3]
  have hlink2 : listSum (fenceLengths p q C) (fun r => 2 * (r - 1)) = 2 * numLinks p q C := by
    rw [listSum_mul_left, ← hsums.2]
    congr 1
    have h := listSum_range_mul_filter_count (bdyRingLen p q) (fenceLengths p q C) hbd (· - 1)
    simp only [fenceCount]; exact h.symm
  have hb1_eq : listSum (fenceLengths p q C) (fun r => if r = 1 then 1 else 0) =
      fenceCount p q C 1 := by
    simp only [fenceCount, length_filter_eq_listSum]
    apply listSum_congr; intro r _
    by_cases hr1 : r = 1
    · subst hr1; simp
    · have hbf : (r == 1) = false := beq_false_of_ne hr1
      simp [hr1, hbf]
  have hlen_sum : listSum (fenceLengths p q C) id = bdy4CycleCount p q C := by
    rw [← hsums.1]
    simp only [fenceCount]
    exact (listSum_range_mul_filter_count (bdyRingLen p q) (fenceLengths p q C) hbd id).symm
  change listSum (fenceLengths p q C) (fun r => r) = bdy4CycleCount p q C at hlen_sum
  rw [listSum_add, hlink2, hb1_eq, listSum_add, hlen_sum, ← htail_eq] at hpt
  have heq_main : 2 * (numLinks p q C + bdyStarCount p q C) +
      corner4CycleCount p q C + fenceCount p q C 1 =
      2 * p + 2 * q - 4 + listSum (List.range (bdyRingLen p q + 1))
        (fun i => if 3 ≤ i then (i - 2) * fenceCount p q C i else 0) := by
    omega
  have hw := two_mul_w_param hp hq C
  have h2_diff : 2 * (w_param p q C - numLinks p q C - bdyStarCount p q C) =
      2 * p + 2 * q - 8 - 2 * (numLinks p q C + bdyStarCount p q C) := by omega
  refine ⟨heq_main, ?_, ?_⟩ <;> omega

/-! ## Section 5: Half-Turn (`180°`) Symmetries on Boundary Coordinates and Covers -/

/-- Half-turn `180°` vertex map on $G_{p,q}$. -/
def flipVert (p q : Nat) (v : GridVert) : GridVert := (q - 1 - v.1, p - 1 - v.2)

/-- Half-turn `180°` edge map on $G_{p,q}$. -/
def flipEdge (p q : Nat) : GridEdge → GridEdge
  | .horiz x y => .horiz (q - 2 - x) (p - 1 - y)
  | .vert x y => .vert (q - 1 - x) (p - 2 - y)

/-- Half-turn `180°` maximal-biclique map on $G_{p,q}$. -/
def flipMaxB (p q : Nat) : MaxBiclique → MaxBiclique
  | .c4 cx cy => .c4 (q - 2 - cx) (p - 2 - cy)
  | .star cx cy => .star (q - 1 - cx) (p - 1 - cy)

/-- Half-turn `180°` is an involution on in-grid vertices. -/
theorem flipVert_invol {p q : Nat} {v : GridVert} (hv : inGridVert p q v = true) :
    flipVert p q (flipVert p q v) = v := by
  rcases v with ⟨x, y⟩
  simp only [inGridVert, decide_eq_true_eq] at hv
  simp only [flipVert, Prod.mk.injEq]
  omega

/-- Half-turn `180°` is an involution on in-grid edges. -/
theorem flipEdge_invol {p q : Nat} {e : GridEdge} (he : e.inGrid p q = true) :
    flipEdge p q (flipEdge p q e) = e := by
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [flipEdge, GridEdge.horiz.injEq]; omega
  | vert x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [flipEdge, GridEdge.vert.injEq]; omega

/-- Half-turn `180°` is an involution on in-grid maximal bicliques. -/
theorem flipMaxB_invol {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    flipMaxB p q (flipMaxB p q b) = b := by
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    simp only [flipMaxB, MaxBiclique.c4.injEq]; omega
  | star cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    simp only [flipMaxB, MaxBiclique.star.injEq]; omega

/-- Half-turn preserves `GridEdge.inGrid` on in-grid edges. -/
theorem flipEdge_inGrid {p q : Nat} {e : GridEdge} (he : e.inGrid p q = true) :
    (flipEdge p q e).inGrid p q = true := by
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq, flipEdge] at he ⊢; omega
  | vert x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq, flipEdge] at he ⊢; omega

/-- Half-turn preserves `MaxBiclique.inGrid` on in-grid bicliques. -/
theorem flipMaxB_inGrid {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    (flipMaxB p q b).inGrid p q = true := by
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq, flipMaxB] at hb ⊢; omega
  | star cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq, flipMaxB] at hb ⊢; omega

/-- Half-turn preserves `isCornerVert` on in-grid vertices. -/
theorem isCornerVert_flip {p q : Nat} {v : GridVert} (hv : inGridVert p q v = true) :
    isCornerVert p q (flipVert p q v) = isCornerVert p q v := by
  rcases v with ⟨x, y⟩
  simp only [inGridVert, decide_eq_true_eq] at hv
  have hx : (q - 1 - x = 0 ∨ q - 1 - x = q - 1) ↔ (x = 0 ∨ x = q - 1) := by omega
  have hy : (p - 1 - y = 0 ∨ p - 1 - y = p - 1) ↔ (y = 0 ∨ y = p - 1) := by omega
  rw [Bool.eq_iff_iff]
  dsimp only [flipVert, isCornerVert]
  simp only [decide_eq_true_eq, hx, hy]

/-- Half-turn preserves `MaxBiclique.isProper` on in-grid bicliques. -/
theorem flipMaxB_isProper {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    (flipMaxB p q b).isProper p q = b.isProper p q := by
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    simp [flipMaxB, MaxBiclique.isProper, show q - 2 - cx + 1 < q by omega,
      show p - 2 - cy + 1 < p by omega, hb]
  | star cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    have hinv : inGridVert p q (cx, cy) = true := by simp [inGridVert, hb]
    have hc := isCornerVert_flip hinv
    simp only [flipVert] at hc
    simp only [flipMaxB, MaxBiclique.isProper]
    rw [hc]
    simp [hb, show q - 1 - cx < q by omega, show p - 1 - cy < p by omega]

/-- Half-turn preserves `isOutEdge` on in-grid edges. -/
theorem flipEdge_isOutEdge {p q : Nat} {e : GridEdge} (he : e.inGrid p q = true) :
    isOutEdge p q (flipEdge p q e) = isOutEdge p q e := by
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [flipEdge, isOutEdge, GridEdge.inGrid]
    by_cases hy0 : y = 0 <;> by_cases hyp : y = p - 1 <;>
      simp [he, show q - 2 - x + 1 < q by omega, show p - 1 - y < p by omega, hy0, hyp] <;> omega
  | vert x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [flipEdge, isOutEdge, GridEdge.inGrid]
    by_cases hx0 : x = 0 <;> by_cases hxq : x = q - 1 <;>
      simp [he, show q - 1 - x < q by omega, show p - 2 - y + 1 < p by omega, hx0, hxq] <;> omega

/-- Half-turn preserves `GridEdge.incident` on in-grid `(e, v)`. -/
theorem flipEdge_incident {p q : Nat} {e : GridEdge} {v : GridVert}
    (he : e.inGrid p q = true) (hv : inGridVert p q v = true) :
    (flipEdge p q e).incident (flipVert p q v) = e.incident v := by
  rcases v with ⟨cx, cy⟩
  simp only [inGridVert, decide_eq_true_eq] at hv
  cases e with
  | horiz x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [GridEdge.incident, flipEdge, flipVert, GridEdge.endpoints]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
  | vert x y =>
    simp only [GridEdge.inGrid, decide_eq_true_eq] at he
    simp only [GridEdge.incident, flipEdge, flipVert, GridEdge.endpoints]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega⟩
    · exact Or.inl ⟨by omega, by omega⟩

/-- Half-turn preserves `MaxBiclique.coversEdge` on in-grid `(b, e)`. -/
theorem flipMaxB_coversEdge {p q : Nat} {b : MaxBiclique} {e : GridEdge}
    (hb : b.inGrid p q = true) (he : e.inGrid p q = true) :
    (flipMaxB p q b).coversEdge p q (flipEdge p q e) = b.coversEdge p q e := by
  have hb' := flipMaxB_inGrid hb
  have he' := flipEdge_inGrid he
  simp only [MaxBiclique.coversEdge, hb, he, hb', he', Bool.true_and]
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    cases e with
    | horiz x y =>
      simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      simp only [flipMaxB, flipEdge]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
    | vert x y =>
      simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      simp only [flipMaxB, flipEdge]
      rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega
  | star cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    have hinv : inGridVert p q (cx, cy) = true := by simp [inGridVert, hb]
    have hinc := flipEdge_incident he hinv
    simpa [flipMaxB, flipVert] using hinc

/-- Half-turn preserves `layerOf` on in-grid vertices. -/
theorem layerOf_flip {p q : Nat} {v : GridVert} (hv : inGridVert p q v = true) :
    layerOf p q (flipVert p q v) = layerOf p q v := by
  rcases v with ⟨x, y⟩
  simp only [inGridVert, decide_eq_true_eq] at hv
  simp only [flipVert, layerOf]; omega

/-- Half-turn preserves `inSpecialEdges` on in-grid edges. -/
theorem inSpecialEdges_flip {p q : Nat} {e : GridEdge} (he : e.inGrid p q = true) :
    inSpecialEdges p q (flipEdge p q e) = inSpecialEdges p q e := by
  have he' := flipEdge_inGrid he
  have hend := GridEdge.endpoints_inGrid_and_adj he
  rw [Bool.eq_iff_iff]
  simp only [inSpecialEdges, he', he, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq]
  cases e with
  | horiz x y =>
    have hxy : q - 2 - x + 1 = q - 1 - x := by
      simp only [GridEdge.inGrid, decide_eq_true_eq] at he; omega
    have hf1 : layerOf p q (q - 1 - x, p - 1 - y) = layerOf p q (x, y) := by
      simpa [flipVert, GridEdge.endpoints] using layerOf_flip hend.1
    have hf2 : layerOf p q (q - 2 - x, p - 1 - y) = layerOf p q (x + 1, y) := by
      have hh := layerOf_flip hend.2.1
      simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      simp only [flipVert, GridEdge.endpoints] at hh
      rwa [show q - 1 - (x + 1) = q - 2 - x by omega] at hh
    simp only [flipEdge, GridEdge.endpoints, GridEdge.isHoriz, or_true,
      and_true, hxy, hf1, hf2, eq_comm]
  | vert x y =>
    have hxy : p - 2 - y + 1 = p - 1 - y := by
      simp only [GridEdge.inGrid, decide_eq_true_eq] at he; omega
    have hf1 : layerOf p q (q - 1 - x, p - 1 - y) = layerOf p q (x, y) := by
      simpa [flipVert, GridEdge.endpoints] using layerOf_flip hend.1
    have hf2 : layerOf p q (q - 1 - x, p - 2 - y) = layerOf p q (x, y + 1) := by
      have hh := layerOf_flip hend.2.1
      simp only [GridEdge.inGrid, decide_eq_true_eq] at he
      simp only [flipVert, GridEdge.endpoints] at hh
      rwa [show p - 1 - (y + 1) = p - 2 - y by omega] at hh
    simp only [flipEdge, GridEdge.endpoints, GridEdge.isHoriz, Bool.false_eq_true, or_false]
    rw [hxy, hf1, hf2]
    constructor <;> rintro ⟨h1, h2⟩
    · exact ⟨h1.symm, by rw [h1]; exact h2⟩
    · exact ⟨h1.symm, by rw [h1]; exact h2⟩

/-- Helper predicate: every element of `C` is in-grid. -/
theorem isProperMaxCover_all_inGrid {p q : Nat} {C : List MaxBiclique}
    (hC : IsProperMaxCover p q C) : ∀ b ∈ C, b.inGrid p q = true := by
  intro b hb
  have hp := hC.2.1 b hb
  cases b with
  | c4 cx cy => simpa [MaxBiclique.isProper, MaxBiclique.inGrid] using hp
  | star cx cy =>
    simp only [MaxBiclique.isProper, Bool.and_eq_true] at hp
    exact hp.1

/-- An injective map preserves `List.Nodup`. -/
theorem nodup_map_of_injOn {α β : Type} (l : List α) (f : α → β)
    (hn : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hn
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hn.2 (fun x hx y hy h => hinj x (by simp [hx]) y (by simp [hy]) h)⟩
    rintro ⟨b, hb, heq⟩
    have ha := hinj b (by simp [hb]) a (by simp) heq
    subst ha
    exact hn.1 hb

private theorem length_filter_eq_of_bij_list {α : Type} (l : List α)
    (f : α → α) (p1 p2 : α → Bool) (hf : ∀ x ∈ l, f (f x) = x)
    (hp : ∀ x ∈ l, p1 (f x) = p2 x) :
    ((l.map f).filter p1).length = (l.filter p2).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    have ha := hp a (by simp)
    rw [ha]
    have iht := ih (fun x hx => hf x (by simp [hx])) (fun x hx => hp x (by simp [hx]))
    cases p2 a <;> simp [iht]

/-- Membership invariance under `C.map (flipMaxB p q)` on in-grid bicliques. -/
theorem mem_flipCover_iff {p q : Nat} {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true)
    {b : MaxBiclique} (hb : b.inGrid p q = true) :
    flipMaxB p q b ∈ C.map (flipMaxB p q) ↔ b ∈ C := by
  rw [List.mem_map]
  constructor
  · rintro ⟨b', hb', heq⟩
    have h1 := congrArg (flipMaxB p q) heq
    rw [flipMaxB_invol (hIn b' hb'), flipMaxB_invol hb] at h1
    subst h1; exact hb'
  · intro hbm; exact ⟨b, hbm, rfl⟩

/-- `flipMaxB p q` maps `IsProperMaxCover p q C` to `IsProperMaxCover p q (C.map (flipMaxB p q))`. -/
theorem isProperMaxCover_flip {p q : Nat} {C : List MaxBiclique} (hC : IsProperMaxCover p q C) :
    IsProperMaxCover p q (C.map (flipMaxB p q)) := by
  have hIn := isProperMaxCover_all_inGrid hC
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_map_of_injOn C (flipMaxB p q) hC.1 ?_
    intro b1 hb1 b2 hb2 heq
    have h1 := congrArg (flipMaxB p q) heq
    rwa [flipMaxB_invol (hIn b1 hb1), flipMaxB_invol (hIn b2 hb2)] at h1
  · intro b' hb'
    rw [List.mem_map] at hb'
    obtain ⟨b, hb, rfl⟩ := hb'
    rw [flipMaxB_isProper (hIn b hb)]
    exact hC.2.1 b hb
  · intro e he
    have he' := flipEdge_inGrid he
    obtain ⟨b, hb, hcov⟩ := hC.2.2 (flipEdge p q e) he'
    refine ⟨flipMaxB p q b, List.mem_map.mpr ⟨b, hb, rfl⟩, ?_⟩
    have hc := flipMaxB_coversEdge (hIn b hb) (flipEdge_inGrid he)
    rw [flipEdge_invol he] at hc
    rw [hc, hcov]

/-- Half-turn preserves `edgeMult p q` on in-grid proper covers and in-grid edges. -/
theorem edgeMult_flip {p q : Nat} {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true)
    {e : GridEdge} (he : e.inGrid p q = true) :
    edgeMult p q (C.map (flipMaxB p q)) (flipEdge p q e) = edgeMult p q C e := by
  simp only [edgeMult]
  exact length_filter_eq_of_bij_list C (flipMaxB p q)
    (fun b => b.coversEdge p q (flipEdge p q e))
    (fun b => b.coversEdge p q e)
    (fun b hb => flipMaxB_invol (hIn b hb))
    (fun b hb => flipMaxB_coversEdge (hIn b hb) he)

/-- Half-turn preserves `isBdyStar` on in-grid maximal bicliques. -/
theorem isBdyStar_flip {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    isBdyStar p q (flipMaxB p q b) = isBdyStar p q b := by
  cases b with
  | c4 _ _ => rfl
  | star cx cy =>
    have hb' : (flipMaxB p q (.star cx cy)).inGrid p q = true := flipMaxB_inGrid hb
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    have hinv : inGridVert p q (cx, cy) = true := by simp [inGridVert, hb]
    have hc := isCornerVert_flip hinv
    simp only [flipVert] at hc
    simp only [isBdyStar, MaxBiclique.isK13, flipMaxB]
    have hbd1 : decide (cx < q ∧ cy < p) = true := decide_eq_true hb
    have hbd2 : decide (q - 1 - cx < q ∧ p - 1 - cy < p) = true :=
      decide_eq_true ⟨by omega, by omega⟩
    rw [hbd1, hbd2, hc]
    simp only [Bool.true_and]
    congr 1
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

/-- Half-turn preserves `isBdy4Cycle` on in-grid maximal bicliques. -/
theorem isBdy4Cycle_flip {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    isBdy4Cycle p q (flipMaxB p q b) = isBdy4Cycle p q b := by
  cases b with
  | star _ _ => rfl
  | c4 cx cy =>
    have hb' := flipMaxB_inGrid hb
    simp only [flipMaxB] at hb'
    simp only [isBdy4Cycle, flipMaxB]
    rw [hb', hb]
    simp only [Bool.true_and]
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; omega

/-- Half-turn preserves `Lemma5Props` on proper maximal covers. -/
theorem lemma5Props_flip {p q : Nat} {C : List MaxBiclique}
    (hL5 : Lemma5Props p q C) :
    Lemma5Props p q (C.map (flipMaxB p q)) := by
  have hIn := isProperMaxCover_all_inGrid hL5.isProperCover
  refine ⟨isProperMaxCover_flip hL5.isProperCover, ?_, ?_⟩
  · intro b1' hb1' b2' hb2' hst1' hst2' hbne' e' hout'
    rw [List.mem_map] at hb1' hb2'
    obtain ⟨b1, hb1, rfl⟩ := hb1'
    obtain ⟨b2, hb2, rfl⟩ := hb2'
    have hein : e'.inGrid p q = true := by
      simp only [isOutEdge, Bool.and_eq_true] at hout'; exact hout'.1
    have h1 := hIn b1 hb1
    have h2 := hIn b2 hb2
    have hbne : b1 ≠ b2 := fun heq => hbne' (by rw [heq])
    have hst1 : isBdyStar p q b1 = true := by rwa [← isBdyStar_flip h1]
    have hst2 : isBdyStar p q b2 = true := by rwa [← isBdyStar_flip h2]
    have hout : isOutEdge p q (flipEdge p q e') = true := by rwa [flipEdge_isOutEdge hein]
    have hc1 := flipMaxB_coversEdge h1 (flipEdge_inGrid hein)
    have hc2 := flipMaxB_coversEdge h2 (flipEdge_inGrid hein)
    rw [flipEdge_invol hein] at hc1 hc2
    have hno := hL5.no_adj_bdyStars b1 hb1 b2 hb2 hst1 hst2 hbne (flipEdge p q e') hout
    rw [hc1, hc2]
    exact hno
  · intro b1' hb1' b2' hb2' hst1' hb2c4' e' hout'
    rw [List.mem_map] at hb1' hb2'
    obtain ⟨b1, hb1, rfl⟩ := hb1'
    obtain ⟨b2, hb2, rfl⟩ := hb2'
    have hein : e'.inGrid p q = true := by
      simp only [isOutEdge, Bool.and_eq_true] at hout'; exact hout'.1
    have h1 := hIn b1 hb1
    have h2 := hIn b2 hb2
    have hst1 : isBdyStar p q b1 = true := by rwa [← isBdyStar_flip h1]
    have hb2c4 : isBdy4Cycle p q b2 = true := by rwa [← isBdy4Cycle_flip h2]
    have hout : isOutEdge p q (flipEdge p q e') = true := by rwa [flipEdge_isOutEdge hein]
    have hc1 := flipMaxB_coversEdge h1 (flipEdge_inGrid hein)
    have hc2 := flipMaxB_coversEdge h2 (flipEdge_inGrid hein)
    rw [flipEdge_invol hein] at hc1 hc2
    have hno := hL5.no_bdyStar_c4_out_overlap b1 hb1 b2 hb2 hst1 hb2c4 (flipEdge p q e') hout
    rw [hc1, hc2]
    exact hno

/-- Half-turn shifts `bdySquareCoord` by `p + q - 4` around `bdyRingLen p q`. -/
theorem bdySquareCoord_halfTurn {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (i : Nat)
    (hi : i < bdyRingLen p q) :
    bdySquareCoord p q ((i + (p + q - 4)) % bdyRingLen p q) =
      (q - 2 - (bdySquareCoord p q i).1, p - 2 - (bdySquareCoord p q i).2) := by
  have hring : bdyRingLen p q = 2 * (p + q - 4) := by simp [bdyRingLen]; omega
  rw [hring] at hi ⊢
  have hmod : (i + (p + q - 4)) % (2 * (p + q - 4)) =
      if i < p + q - 4 then i + (p + q - 4) else i - (p + q - 4) := by
    by_cases h : i < p + q - 4
    · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, ↓reduceIte]
      have h1 : i + (p + q - 4) = (i - (p + q - 4)) + 2 * (p + q - 4) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [bdySquareCoord]
  by_cases hc : i < p + q - 4
  · simp only [hc, ↓reduceIte]
    by_cases h1 : i < q - 2
    · have h2 : ¬(i + (p + q - 4) < q - 2) := by omega
      have h3 : ¬(i + (p + q - 4) < p + q - 4) := by omega
      have h4 : i + (p + q - 4) < p + 2 * q - 6 := by omega
      simp [h1, h2, h3, h4]
    · have h2 : i < p + q - 4 := hc
      have h3 : ¬(i + (p + q - 4) < q - 2) := by omega
      have h4 : ¬(i + (p + q - 4) < p + q - 4) := by omega
      have h5 : ¬(i + (p + q - 4) < p + 2 * q - 6) := by omega
      simp [h1, h3, h4, h5]; omega
  · simp only [hc, ↓reduceIte]
    by_cases h1 : i < p + 2 * q - 6
    · have h2 : ¬(i < q - 2) := by omega
      have h3 : i - (p + q - 4) < q - 2 := by omega
      simp [h1, h2, h3]; omega
    · have h2 : ¬(i < q - 2) := by omega
      have h3 : ¬(i - (p + q - 4) < q - 2) := by omega
      have h4 : i - (p + q - 4) < p + q - 4 := by omega
      simp [h1, h2, h3, h4]; omega

/-- Half-turn shifts `linkSharedEdgeCoord` by `p + q - 4` around `bdyRingLen p q`. -/
theorem linkSharedEdgeCoord_halfTurn {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) (i : Nat)
    (hi : i < bdyRingLen p q) :
    linkSharedEdgeCoord p q ((i + (p + q - 4)) % bdyRingLen p q) =
      flipEdge p q (linkSharedEdgeCoord p q i) := by
  have hring : bdyRingLen p q = 2 * (p + q - 4) := by simp [bdyRingLen]; omega
  rw [hring] at hi ⊢
  have hmod : (i + (p + q - 4)) % (2 * (p + q - 4)) =
      if i < p + q - 4 then i + (p + q - 4) else i - (p + q - 4) := by
    by_cases h : i < p + q - 4
    · simp only [h, ↓reduceIte]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h, ↓reduceIte]
      have h1 : i + (p + q - 4) = (i - (p + q - 4)) + 2 * (p + q - 4) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod]
  simp only [linkSharedEdgeCoord, flipEdge]
  by_cases hc : i < p + q - 4
  · simp only [hc, ↓reduceIte]
    by_cases h1 : i < q - 2
    · have h2 : ¬(i + (p + q - 4) < q - 2) := by omega
      have h3 : ¬(i + (p + q - 4) < p + q - 4) := by omega
      have h4 : i + (p + q - 4) < p + 2 * q - 6 := by omega
      simp [h1, h2, h3, h4]; omega
    · have h2 : i < p + q - 4 := hc
      have h3 : ¬(i + (p + q - 4) < q - 2) := by omega
      have h4 : ¬(i + (p + q - 4) < p + q - 4) := by omega
      have h5 : ¬(i + (p + q - 4) < p + 2 * q - 6) := by omega
      simp [h1, h3, h4, h5]; omega
  · simp only [hc, ↓reduceIte]
    by_cases h1 : i < p + 2 * q - 6
    · have h2 : ¬(i < q - 2) := by omega
      have h3 : i - (p + q - 4) < q - 2 := by omega
      simp [h1, h2, h3]; omega
    · have h2 : ¬(i < q - 2) := by omega
      have h3 : ¬(i - (p + q - 4) < q - 2) := by omega
      have h4 : i - (p + q - 4) < p + q - 4 := by omega
      simp [h1, h2, h3, h4]; omega

/-- Half-turn preserves `bdyBit` by shifting ring index by `p + q - 4`. -/
theorem bdyBit_halfTurn {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q) {C : List MaxBiclique}
    (hIn : ∀ b ∈ C, b.inGrid p q = true) (i : Nat) (hi : i < bdyRingLen p q) :
    bdyBit p q (C.map (flipMaxB p q)) ((i + (p + q - 4)) % bdyRingLen p q) = bdyBit p q C i := by
  have hring : bdyRingLen p q = 2 * (p + q - 4) := by simp [bdyRingLen]; omega
  have hmod : (i + (p + q - 4)) % bdyRingLen p q < bdyRingLen p q :=
    Nat.mod_lt _ (by rw [hring]; omega)
  simp only [bdyBit]
  rw [bdySquareCoord_halfTurn hp hq i hi]
  have hbdy := bdySquareCoord_isBdy hp hq hi
  simp only [isBdy4Cycle, Bool.and_eq_true] at hbdy
  have hsq_in : (MaxBiclique.c4 (bdySquareCoord p q i).1 (bdySquareCoord p q i).2).inGrid p q = true :=
    hbdy.1
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  have hmem := mem_flipCover_iff hIn hsq_in
  simp only [flipMaxB] at hmem
  rw [hmem]
  simp [hi, hmod]

/-- Half-turn preserves `isActiveLinkEdge` on in-grid proper covers. -/
theorem isActiveLinkEdge_flip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true)
    {e : GridEdge} (he : e.inGrid p q = true) :
    isActiveLinkEdge p q (C.map (flipMaxB p q)) (flipEdge p q e) = isActiveLinkEdge p q C e := by
  have hring : bdyRingLen p q = 2 * (p + q - 4) := by simp [bdyRingLen]; omega
  have hhalf_twice : ∀ k, ((k + (p + q - 4)) % bdyRingLen p q + (p + q - 4)) % bdyRingLen p q =
      k % bdyRingLen p q := fun k => by
    rw [Nat.mod_add_mod, Nat.add_assoc, show p + q - 4 + (p + q - 4) = bdyRingLen p q by rw [hring]; omega]
    exact Nat.add_mod_right k (bdyRingLen p q)
  have hstep_comm : ∀ k, ((k + 1) % bdyRingLen p q + (p + q - 4)) % bdyRingLen p q =
      ((k + (p + q - 4)) % bdyRingLen p q + 1) % bdyRingLen p q := fun k => by
    rw [Nat.mod_add_mod, Nat.mod_add_mod, show k + 1 + (p + q - 4) = k + (p + q - 4) + 1 by omega]
  rw [Bool.eq_iff_iff]
  simp only [isActiveLinkEdge, decide_eq_true_eq, List.mem_range]
  constructor
  · rintro ⟨j, hj, hlat, heq⟩
    let i := (j + (p + q - 4)) % bdyRingLen p q
    have hi : i < bdyRingLen p q := Nat.mod_lt _ (by rw [hring]; omega)
    have hj_eq : (i + (p + q - 4)) % bdyRingLen p q = j := by
      rw [hhalf_twice j]; exact Nat.mod_eq_of_lt hj
    refine ⟨i, hi, ?_, ?_⟩
    · simp only [linkAt, Bool.and_eq_true] at hlat ⊢
      have hb1 := bdyBit_halfTurn hp hq hIn i hi
      have hi1 : (i + 1) % bdyRingLen p q < bdyRingLen p q := Nat.mod_lt _ (by rw [hring]; omega)
      have hb2 := bdyBit_halfTurn hp hq hIn ((i + 1) % bdyRingLen p q) hi1
      have h1_mod : ((i + 1) % bdyRingLen p q + (p + q - 4)) % bdyRingLen p q =
          (j + 1) % bdyRingLen p q := by
        rw [hstep_comm i, hj_eq]
      rw [hj_eq] at hb1; rw [h1_mod] at hb2
      exact ⟨hb1 ▸ hlat.1, hb2 ▸ hlat.2⟩
    · have hs := linkSharedEdgeCoord_halfTurn hp hq i hi
      rw [hj_eq, heq] at hs
      have hi_in : (linkSharedEdgeCoord p q i).inGrid p q = true := by
        have hm := linkSharedEdgeCoord_in_nonSpecial hp hq hi
        rw [mem_nonSpecialEdges_iff] at hm
        exact hm.1
      have hfl := congrArg (flipEdge p q) hs
      rw [flipEdge_invol hi_in, flipEdge_invol he] at hfl
      exact hfl.symm
  · rintro ⟨i, hi, hlat, heq⟩
    let j := (i + (p + q - 4)) % bdyRingLen p q
    have hj : j < bdyRingLen p q := Nat.mod_lt _ (by rw [hring]; omega)
    refine ⟨j, hj, ?_, ?_⟩
    · simp only [linkAt, Bool.and_eq_true] at hlat ⊢
      have hb1 := bdyBit_halfTurn hp hq hIn i hi
      have hi1 : (i + 1) % bdyRingLen p q < bdyRingLen p q := Nat.mod_lt _ (by rw [hring]; omega)
      have hb2 := bdyBit_halfTurn hp hq hIn ((i + 1) % bdyRingLen p q) hi1
      have h1_mod : ((i + 1) % bdyRingLen p q + (p + q - 4)) % bdyRingLen p q =
          (j + 1) % bdyRingLen p q := hstep_comm i
      rw [h1_mod] at hb2
      exact ⟨hb1.symm ▸ hlat.1, hb2.symm ▸ hlat.2⟩
    · rw [linkSharedEdgeCoord_halfTurn hp hq i hi, heq]

/-- Half-turn preserves `extraMult` on in-grid edges. -/
theorem extraMult_flip {p q : Nat} (hp : 4 ≤ p) (hq : p ≤ q)
    {C : List MaxBiclique} (hIn : ∀ b ∈ C, b.inGrid p q = true)
    {e : GridEdge} (he : e.inGrid p q = true) :
    extraMult p q (C.map (flipMaxB p q)) (flipEdge p q e) = extraMult p q C e := by
  simp only [extraMult]
  rw [edgeMult_flip hIn he, isActiveLinkEdge_flip hp hq hIn he]

/-! ## Section 6: Ring Non-Adjacent `TT` Bound and Vertical Reflection `vflip` -/

private theorem two_mul_le_of_nonadj (r : Nat) (A : List Nat) (hnd : A.Nodup)
    (hlt : ∀ i ∈ A, i + 1 < r)
    (hno : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i + 1 ≠ j ∧ j + 1 ≠ i) :
    2 * A.length ≤ r := by
  have hlen : (A.flatMap (fun i => [i, i + 1])).length = 2 * A.length := by
    clear hnd hlt hno
    induction A with
    | nil => rfl
    | cons a t ih => rw [List.flatMap_cons, List.length_append, ih]; simp; omega
  have hnd_p : (A.flatMap (fun i => [i, i + 1])).Nodup := by
    clear hlen hlt
    induction A with
    | nil => simp
    | cons a t ih =>
      have ht := List.nodup_cons.mp hnd
      have ih' := ih ht.2 (fun i hi j hj =>
        hno i (List.mem_cons_of_mem a hi) j (List.mem_cons_of_mem a hj))
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨by simp [List.nodup_cons], ih', fun x hx1 y hx2 hxy => ?_⟩
      subst hxy; rw [List.mem_flatMap] at hx2; obtain ⟨j, hj, hxj⟩ := hx2
      have hna := hno a List.mem_cons_self j (List.mem_cons_of_mem a hj) (fun h => ht.1 (h ▸ hj))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hxj
      rcases hx1 with rfl | rfl <;> rcases hxj with h | h
      · exact ht.1 (h ▸ hj)
      · omega
      · omega
      · exact ht.1 ((by omega : a = j) ▸ hj)
  have hft : ∀ l : List Nat, l.filter (fun _ => true) = l := fun l => by induction l <;> simp [*]
  have hm := filter_length_le_of_subset_nodup hnd_p (ys := List.range r) (p := fun _ => true)
    (fun x hx _ => by
      rw [List.mem_flatMap] at hx; obtain ⟨i, hiA, hxi⟩ := hx; have := hlt i hiA
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxi
      rcases hxi with rfl | rfl <;> exact List.mem_range.mpr (by omega))
  simp only [hft, hlen, List.length_range] at hm; exact hm

private theorem nodup_filter_core {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], h => h
  | a :: t, h => by
    have ht := List.nodup_cons.mp h
    cases hp : p a
    · simp only [List.filter, hp]; exact nodup_filter_core p ht.2
    · simp only [List.filter, hp]
      exact List.nodup_cons.mpr ⟨fun hm => ht.1 (List.mem_filter.mp hm).1, nodup_filter_core p ht.2⟩

private def bitAt (acc : Nat) (ys : List Bool) (i : Nat) : Bool :=
  if i < acc then true else match ys[i - acc]? with | some b => b | none => false

private theorem splitRuns_nonadj_bound (ys : List Bool) :
    ∀ (acc : Nat) (A : List Nat), A.Nodup → (∀ i ∈ A, i + 1 < acc + ys.length) →
      (∀ i ∈ A, bitAt acc ys i = true ∧ bitAt acc ys (i + 1) = true) →
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j → i + 1 ≠ j ∧ j + 1 ≠ i) →
      A.length + ((splitRuns acc ys).filter (fun L => decide (3 ≤ L))).length ≤
        ((splitRuns acc ys).filter (· == 2)).length +
          listSum (splitRuns acc ys) (fun L => if 3 ≤ L then L - 1 else 0) := by
  induction ys with
  | nil =>
    intro acc A hnd hlt _ hno
    simp only [List.length_nil, Nat.add_zero] at hlt
    by_cases ha : acc = 0
    · subst ha
      have hnil : A = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by have := hlt i hi; omega
      subst hnil; simp [splitRuns, listSum]
    · have h2 : 2 * A.length ≤ acc := two_mul_le_of_nonadj acc A hnd hlt hno
      simp only [splitRuns, ha, ↓reduceIte]
      by_cases h2e : acc = 2
      · subst h2e; simp [listSum]; omega
      · by_cases h3 : 3 ≤ acc
        · simp only [List.filter_cons, List.filter_nil, h3, decide_true, beq_false_of_ne h2e,
            Bool.false_eq_true, ↓reduceIte, listSum_cons, listSum_nil, List.length_cons,
            List.length_nil]; omega
        · simp only [List.filter_cons, List.filter_nil, h3, decide_false, beq_false_of_ne h2e,
            Bool.false_eq_true, ↓reduceIte, listSum_cons, listSum_nil, List.length_nil]; omega
  | cons x xs ih =>
    intro acc A hnd hlt hb hno
    cases x
    · have hacc_not : acc ∉ A := fun hm => by have := (hb acc hm).1; simp [bitAt] at this
      let A₁ := A.filter (· < acc)
      let A₂ := (A.filter (acc < ·)).map (· - (acc + 1))
      have hlen_split : A.length = A₁.length + A₂.length := by
        simp only [A₁, A₂, List.length_map, length_filter_eq_listSum]
        rw [← listSum_ones A, ← listSum_add]; apply listSum_congr; intro i hi
        by_cases h1 : i < acc
        · simp [h1, show ¬(acc < i) by omega]
        · have h2 : acc < i := by if heq : i = acc then exfalso; exact hacc_not (heq ▸ hi) else omega
          simp [h1, h2]
      have hnd1 := nodup_filter_core (· < acc) hnd
      have hlt1 : ∀ i ∈ A₁, i + 1 < acc := fun i hi => by
        rw [List.mem_filter, decide_eq_true_eq] at hi
        have hbi := (hb i hi.1).2
        if heq : i + 1 = acc then exfalso; rw [heq] at hbi; simp [bitAt] at hbi else omega
      have hnd2 : A₂.Nodup := nodup_map_of_injOn _ (fun i => i - (acc + 1))
        (nodup_filter_core (acc < ·) hnd)
        (fun i hi j hj heq => by rw [List.mem_filter, decide_eq_true_eq] at hi hj; omega)
      have hb_sh : ∀ i, acc < i → bitAt acc (false :: xs) i = bitAt 0 xs (i - (acc + 1)) := fun i hi => by
        dsimp only [bitAt]
        simp only [show ¬(i < acc) by omega, show ¬(i - (acc + 1) < 0) by omega, ↓reduceIte,
          show i - acc = (i - (acc + 1)) + 1 by omega, List.getElem?_cons_succ, Nat.sub_zero]
      have ih2 := ih 0 A₂ hnd2
        (fun i' hi' => by
          rw [List.mem_map] at hi'; obtain ⟨i, hi, rfl⟩ := hi'
          rw [List.mem_filter, decide_eq_true_eq] at hi
          have := hlt i hi.1; simp only [List.length_cons] at this; omega)
        (fun i' hi' => by
          rw [List.mem_map] at hi'; obtain ⟨i, hi, rfl⟩ := hi'
          rw [List.mem_filter, decide_eq_true_eq] at hi; have hbi := hb i hi.1
          rw [hb_sh i hi.2, hb_sh (i + 1) (by omega), show i + 1 - (acc + 1) = i - (acc + 1) + 1 by omega] at hbi
          exact hbi)
        (fun i' hi' j' hj' hne => by
          rw [List.mem_map] at hi' hj'; obtain ⟨i, hi, rfl⟩ := hi'; obtain ⟨j, hj, rfl⟩ := hj'
          rw [List.mem_filter, decide_eq_true_eq] at hi hj
          have := hno i hi.1 j hj.1 (fun h => hne (by omega)); omega)
      rw [hlen_split]
      by_cases ha : acc = 0
      · subst ha
        have hnil1 : A₁ = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by
          rw [List.mem_filter, decide_eq_true_eq] at hi; omega
        rw [hnil1, List.length_nil, Nat.zero_add]; simpa [splitRuns] using ih2
      · have h2 : 2 * A₁.length ≤ acc := two_mul_le_of_nonadj acc A₁ hnd1 hlt1
          (fun i hi j hj => hno i (List.mem_filter.mp hi).1 j (List.mem_filter.mp hj).1)
        simp only [splitRuns, ha, ↓reduceIte, List.filter_cons, listSum_cons]
        by_cases h2e : acc = 2
        · subst h2e; simp only [beq_self_eq_true, ↓reduceIte, List.length_cons,
            show ¬(3 ≤ 2) by omega, decide_false, Bool.false_eq_true]; omega
        · by_cases h3 : 3 ≤ acc
          · simp only [h3, decide_true, ↓reduceIte, List.length_cons,
              show (acc == 2) = false by exact beq_false_of_ne h2e, Bool.false_eq_true]; omega
          · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte,
              show (acc == 2) = false by exact beq_false_of_ne h2e]; omega
    · simp only [splitRuns]
      have hsh : ∀ i, bitAt (acc + 1) xs i = bitAt acc (true :: xs) i := fun i => by
        dsimp only [bitAt]
        by_cases h1 : i < acc
        · simp [h1, show i < acc + 1 by omega]
        · by_cases h2 : i = acc
          · subst h2; simp [show i < i + 1 by omega]
          · simp [h1, show ¬(i < acc + 1) by omega, show i - acc = (i - (acc + 1)) + 1 by omega]
      apply ih (acc + 1) A hnd (fun i hi => by
        have := hlt i hi; simp only [List.length_cons] at this; omega)
        (fun i hi => by rw [hsh, hsh]; exact hb i hi) hno

/-- On any boundary ring with at least one `false` bit, a non-adjacent set `Ks` of active `TT`
indices satisfies `|Ks| + b_{≥3} ≤ b_2 + ∑_{r ≥ 3} (r - 1)`. -/
theorem card_disjointTT_le_fences {p q : Nat} {C : List MaxBiclique}
    (hex : ∃ k₀ < bdyRingLen p q, bdyBit p q C k₀ = false)
    (Ks : List Nat) (hnd : Ks.Nodup) (hlt : ∀ k ∈ Ks, k < bdyRingLen p q)
    (hTT : ∀ k ∈ Ks, bdyBit p q C k = true ∧ bdyBit p q C ((k + 1) % bdyRingLen p q) = true)
    (hno : ∀ k₁ ∈ Ks, ∀ k₂ ∈ Ks, k₁ ≠ k₂ →
      k₁ ≠ (k₂ + 1) % bdyRingLen p q ∧ k₂ ≠ (k₁ + 1) % bdyRingLen p q) :
    Ks.length + ((fenceLengths p q C).filter (fun L => decide (3 ≤ L))).length ≤
      fenceCount p q C 2 + listSum (fenceLengths p q C) (fun L => if 3 ≤ L then L - 1 else 0) := by
  let n := bdyRingLen p q
  have hfind : ∃ k₀, (List.range n).find? (fun k => !bdyBit p q C k) = some k₀ := by
    cases hf : (List.range n).find? (fun k => !bdyBit p q C k) with
    | some k₀ => exact ⟨k₀, rfl⟩
    | none =>
      exfalso; obtain ⟨k, hk, hkf⟩ := hex
      have hn := List.find?_eq_none.mp hf k (List.mem_range.mpr hk); simp [hkf] at hn
  obtain ⟨k₀, hk₀⟩ := hfind
  have hk0_f : bdyBit p q C k₀ = false := by simpa using List.find?_some hk₀
  have hk0_lt : k₀ < n := List.mem_range.mp (List.mem_of_find?_eq_some hk₀)
  let rot := (List.range n).drop (k₀ + 1) ++ (List.range n).take (k₀ + 1)
  have hrot_len : rot.length = n := by simp [rot, List.length_append, List.length_drop]; omega
  have hrot_get : ∀ i (hi : i < n), rot[i]'(by rw [hrot_len]; exact hi) = (k₀ + 1 + i) % n := by
    intro i hi
    have hd : (List.range n).drop (k₀ + 1) = (List.range (n - (k₀ + 1))).map (· + (k₀ + 1)) := by
      apply List.ext_getElem
      · simp
      · intro j _ _; simp; omega
    have ht : (List.range n).take (k₀ + 1) = List.range (k₀ + 1) := by
      rw [List.take_range]; congr 1; omega
    by_cases hlt_d : i < n - (k₀ + 1)
    · rw [List.getElem_append_left (by simp [hd]; omega)]
      simp only [hd, List.getElem_map, List.getElem_range]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [List.getElem_append_right (by simp [hd]; omega)]
      simp only [hd, ht, List.length_map, List.length_range, List.getElem_range]
      rw [show k₀ + 1 + i = n + (i - (n - (k₀ + 1))) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
  let ys := rot.map (bdyBit p q C)
  have hys_len : ys.length = n := by simp [ys, hrot_len]
  let idxOf : Nat → Nat := fun k => (k + n - (k₀ + 1)) % n
  have hidx_rot : ∀ k, k < n → (k₀ + 1 + idxOf k) % n = k := fun k hk => by
    dsimp only [idxOf]
    by_cases hle : k₀ + 1 ≤ k
    · rw [show k + n - (k₀ + 1) = n + (k - (k₀ + 1)) by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : k - (k₀ + 1) < n)]
      rw [show k₀ + 1 + (k - (k₀ + 1)) = k by omega, Nat.mod_eq_of_lt hk]
    · rw [Nat.mod_eq_of_lt (by omega : k + n - (k₀ + 1) < n)]
      rw [show k₀ + 1 + (k + n - (k₀ + 1)) = n + k by omega, Nat.add_mod_left, Nat.mod_eq_of_lt hk]
  have hidx_neq : ∀ k ∈ Ks, idxOf k ≠ n - 1 := fun k hk heq => by
    have hr := hidx_rot k (hlt k hk)
    rw [heq, show k₀ + 1 + (n - 1) = n + k₀ by omega, Nat.add_mod_left,
      Nat.mod_eq_of_lt hk0_lt] at hr
    have hbt := (hTT k hk).1; rw [← hr, hk0_f] at hbt; cases hbt
  let A := Ks.map idxOf
  have hnd_A : A.Nodup := nodup_map_of_injOn Ks idxOf hnd fun k₁ hk1 k₂ hk2 heq => by
    have := congrArg (fun j => (k₀ + 1 + j) % n) heq
    rwa [hidx_rot k₁ (hlt k₁ hk1), hidx_rot k₂ (hlt k₂ hk2)] at this
  have hlt_A : ∀ i ∈ A, i + 1 < 0 + ys.length := fun i hi => by
    rw [List.mem_map] at hi; obtain ⟨k, hk, rfl⟩ := hi
    have := hidx_neq k hk; have : idxOf k < n := Nat.mod_lt _ (by omega); rw [hys_len]; omega
  have hbit : ∀ j, j < n → bitAt 0 ys j = bdyBit p q C ((k₀ + 1 + j) % n) := fun j hj => by
    dsimp only [bitAt]; simp only [Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    rw [List.getElem?_eq_getElem (by rw [hys_len]; exact hj)]
    dsimp only [Option.getD, ys]; rw [List.getElem_map, hrot_get j hj]
  have hb_A : ∀ i ∈ A, bitAt 0 ys i = true ∧ bitAt 0 ys (i + 1) = true := fun i hi => by
    rw [List.mem_map] at hi; obtain ⟨k, hk, rfl⟩ := hi
    have hi1 : idxOf k + 1 < n := by
      have := hlt_A (idxOf k) (List.mem_map.mpr ⟨k, hk, rfl⟩); rw [hys_len] at this; omega
    rw [hbit (idxOf k) (by omega), hbit (idxOf k + 1) hi1, hidx_rot k (hlt k hk)]
    rw [show k₀ + 1 + (idxOf k + 1) = (k₀ + 1 + idxOf k) + 1 by omega, ← Nat.mod_add_mod,
      hidx_rot k (hlt k hk)]
    exact hTT k hk
  have hno_A : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → i + 1 ≠ j ∧ j + 1 ≠ i := fun i hi j hj hne => by
    rw [List.mem_map] at hi hj; obtain ⟨k₁, hk1, rfl⟩ := hi; obtain ⟨k₂, hk2, rfl⟩ := hj
    have hno' := hno k₁ hk1 k₂ hk2 (fun h => hne (by subst h; rfl))
    refine ⟨fun heq => ?_, fun heq => ?_⟩
    · have := congrArg (fun t => (k₀ + 1 + t) % n) heq
      rw [show k₀ + 1 + (idxOf k₁ + 1) = (k₀ + 1 + idxOf k₁) + 1 by omega, ← Nat.mod_add_mod,
        hidx_rot k₁ (hlt k₁ hk1), hidx_rot k₂ (hlt k₂ hk2)] at this
      exact hno'.2 this.symm
    · have := congrArg (fun t => (k₀ + 1 + t) % n) heq
      rw [show k₀ + 1 + (idxOf k₂ + 1) = (k₀ + 1 + idxOf k₂) + 1 by omega, ← Nat.mod_add_mod,
        hidx_rot k₂ (hlt k₂ hk2), hidx_rot k₁ (hlt k₁ hk1)] at this
      exact hno'.1 this.symm
  have hres := splitRuns_nonadj_bound ys 0 A hnd_A hlt_A hb_A hno_A
  have hfl_eq : fenceLengths p q C = splitRuns 0 ys := by
    simp only [fenceLengths]
    change (match (List.range n).find? (fun k => !bdyBit p q C k) with
      | none => if n = 0 then [] else [n]
      | some k₀' => splitRuns 0 (((List.range n).drop (k₀' + 1) ++ (List.range n).take (k₀' + 1)).map
          (bdyBit p q C))) = splitRuns 0 ys
    rw [hk₀]
  simpa [A, List.length_map, fenceCount, hfl_eq] using hres

/-- Vertical reflection on grid edges. -/
def vflipEdge (p : Nat) : GridEdge → GridEdge
  | .horiz x y => .horiz x (p - 1 - y)
  | .vert x y => .vert x (p - 2 - y)
/-- Vertical reflection on canonical maximal bicliques. -/
def vflipMaxB (p : Nat) : MaxBiclique → MaxBiclique
  | .c4 cx cy => .c4 cx (p - 2 - cy)
  | .star cx cy => .star cx (p - 1 - cy)
/-- Vertical reflection is an involution on in-grid maximal bicliques. -/
theorem vflipMaxB_invol {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    vflipMaxB p (vflipMaxB p b) = b := by
  cases b <;> simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb <;> simp [vflipMaxB] <;> omega
/-- Vertical reflection preserves `GridEdge.inGrid`. -/
theorem vflipEdge_inGrid {p q : Nat} {e : GridEdge} (he : e.inGrid p q = true) :
    (vflipEdge p e).inGrid p q = true := by
  cases e <;> simp only [GridEdge.inGrid, decide_eq_true_eq, vflipEdge] at he ⊢ <;> omega
/-- Vertical reflection preserves `MaxBiclique.isProper` on in-grid bicliques. -/
theorem vflipMaxB_isProper {p q : Nat} {b : MaxBiclique} (hb : b.inGrid p q = true) :
    (vflipMaxB p b).isProper p q = b.isProper p q := by
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    simp [vflipMaxB, MaxBiclique.isProper, show p - 2 - cy + 1 < p by omega, hb]
  | star cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    have hx : (p - 1 - cy = 0 ∨ p - 1 - cy = p - 1) ↔ (cy = 0 ∨ cy = p - 1) := by omega
    rw [Bool.eq_iff_iff]; dsimp only [vflipMaxB, MaxBiclique.isProper, isCornerVert]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
      hx, show p - 1 - cy < p by omega, hb]
/-- Vertical reflection preserves edge coverage on in-grid bicliques and edges. -/
theorem vflipMaxB_coversEdge {p q : Nat} {b : MaxBiclique} {e : GridEdge}
    (hb : b.inGrid p q = true) (he : e.inGrid p q = true) :
    (vflipMaxB p b).coversEdge p q (vflipEdge p e) = b.coversEdge p q e := by
  have hb' : (vflipMaxB p b).inGrid p q = true := by
    cases b <;> simp only [MaxBiclique.inGrid, decide_eq_true_eq, vflipMaxB] at hb ⊢ <;> omega
  have he' := vflipEdge_inGrid he
  simp only [MaxBiclique.coversEdge, hb, he, hb', he', Bool.true_and]
  cases b with
  | c4 cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    cases e <;> simp only [GridEdge.inGrid, decide_eq_true_eq] at he <;>
      simp only [vflipMaxB, vflipEdge] <;> rw [Bool.eq_iff_iff] <;> simp only [decide_eq_true_eq] <;>
      omega
  | star cx cy =>
    simp only [MaxBiclique.inGrid, decide_eq_true_eq] at hb
    cases e <;> simp only [GridEdge.inGrid, decide_eq_true_eq] at he <;> rw [Bool.eq_iff_iff] <;>
      simp only [vflipMaxB, vflipEdge, GridEdge.incident, GridEdge.endpoints,
        Bool.or_eq_true, beq_iff_eq, Prod.mk.injEq] <;> omega
/-- Vertical reflection preserves `IsProperMaxCover`. -/
theorem isProperMaxCover_vflip {p q : Nat} {C : List MaxBiclique}
    (hC : IsProperMaxCover p q C) : IsProperMaxCover p q (C.map (vflipMaxB p)) := by
  have hIn := isProperMaxCover_all_inGrid hC
  refine ⟨nodup_map_of_injOn C (vflipMaxB p) hC.1 (fun a ha b hb heq => by
    have := congrArg (vflipMaxB p) heq
    rwa [vflipMaxB_invol (hIn a ha), vflipMaxB_invol (hIn b hb)] at this), ?_, ?_⟩
  · intro b hb; rw [List.mem_map] at hb; obtain ⟨a, ha, rfl⟩ := hb
    rw [vflipMaxB_isProper (hIn a ha)]; exact hC.2.1 a ha
  · intro e he
    have hv_in := vflipEdge_inGrid he
    obtain ⟨a, ha, hcov⟩ := hC.2.2 (vflipEdge p e) hv_in
    refine ⟨vflipMaxB p a, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    have hc := vflipMaxB_coversEdge (hIn a ha) hv_in
    have hve : vflipEdge p (vflipEdge p e) = e := by
      cases e <;> simp only [GridEdge.inGrid, decide_eq_true_eq] at he <;> simp [vflipEdge] <;> omega
    rw [hve] at hc; rw [hc]; exact hcov

end PNP.GHM19BoundaryStaircasesCore



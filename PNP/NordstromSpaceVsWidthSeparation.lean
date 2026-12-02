/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NarrowSpaciousPebblingCore
import PNP.NordstromClauseSpaceProjectionEngine
import PNP.BCIPPebblingNSVsPCExponentialSep
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# Nordström Space-vs-Width and Space-vs-Length Separations in Resolution

This module establishes the headline Resolution clause-space separations of Nordström (2009) and
Ben-Sasson–Nordström (2008) by instantiating the universal clause-space-to-black–white-pebbling
projection engine (`NordstromClauseSpaceProjectionEngine`) on explicit pyramid and binary-tree DAG
families, and contrasting the result with both Atserias–Dalmau and unsubstituted pebbling CNFs:

1. **Klawe's Pyramid Black–White Pebbling Lower Bound (`bwPeb_pyramid_lower_bound`):**
   Using a self-contained combinatorial Klawe-measure / Limited-Hiding-Cardinality (LHC) argument on
   `pyrPebDAG h hh` (`N = tri h = h * (h + 1) / 2` vertices), we prove unconditionally that every
   complete black–white pebbling trace of the height-`h` pyramid DAG satisfies
   `h ≤ 6 * tr.peak + 7`, and hence `h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7` (`Ω(h) = Ω(√N)`).
2. **Pyramid `Ω(√N)` and Binary-Tree `Ω(log N)` Clause-Space Separations:**
   - **Pyramids (`pebXorCNF_pyramid_space_vs_width_and_length`):** `pebXorCNF (pyrPebDAG h hh)` is
     an explicit `6`-CNF over `2 * tri h` variables with `O(N)` length (`≤ 26 * tri h + 5`) and
     `O(1)` width (`≤ 6`), yet EVERY blackboard Resolution refutation (`ResConfigProof` or
     `ResSpaceProof`) requires clause space `Ω(√N)` (`h ≤ 6 * clauseSpace + 25`, where
     `h ^ 2 ≤ 2 * (pyrPebDAG h hh).numVerts`).
   - **Complete Binary Trees (`pebXorCNF_tree_space_vs_width_via_bwPeb`):** instantiating the
     general BW-pebbling projection engine directly with `bwPeb_tree_lower_bound` yields
     `h / 2 ≤ clauseSpace + 1` (`Ω(log N)`) alongside `O(1)` width (`≤ 6`) and `O(N)` length.
3. **Strict Non-Reversibility of Atserias–Dalmau (`atserias_dalmau_not_reversible`):**
   Packages side-by-side: (a) the universal Atserias–Dalmau lower bound
   `w - k ≤ resClauseSpace π`, (b) the explicit infinite `6`-CNF pyramid family with constant width
   `≤ 6` and linear `DAGRes` size `≤ 26 * N + 6` yet `Ω(√N)` clause space, and (c) the explicit
   `4`-CNF `pebOR2CNF (pyrPebDAG h hh)` family with `cnfWidth ≤ 4`, `DAGRes` width `≤ 4`, and linear
   size `≤ 10 * N + 5`.
4. **Why Substitution Is Essential (`pebCNF_const_clauseSpace`):**
   For EVERY fan-in-`2` DAG `G : PebDAG` (including arbitrarily tall pyramids and binary trees),
   the unsubstituted pebbling formula `pebCNF G` admits a `ResConfigProof` (and `ResSpaceProof`) of
   clause space at most `3` and length at most `3 * G.numVerts + 1` via a single shrinking
   all-negative frontier clause in reverse topological order.

## References

- Maria M. Klawe (1985), *A Tight Bound for Black and White Pebbles on the Pyramid*,
  J. ACM 32(1):218–228 (`doi:10.1145/2455.214115`).
- Albert Atserias and Víctor Dalmau (2008), *A Combinatorial Characterization of Resolution Width*,
  J. Comput. System Sci. 74(3):323–334.
- Eli Ben-Sasson and Jakob Nordström (2008), *Short Proofs May Be Spacious: An Optimal Separation
  of Space and Length in Resolution*, FOCS 2008, 709–718 (J. ACM 58(6), 2011).
- Jakob Nordström (2009), *Narrow Proofs May Be Spacious: Separating Space and Width in
  Resolution*, SIAM J. Comput. 39(1):59–121 (`doi:10.1137/060668250`; STOC 2006).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.NordstromSpaceVsWidthSeparation

open PNP
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.TreeCPDensityCore (tri tri_pos tri_succ tri_mono)
open PNP.NarrowSpaciousPebblingCore
open PNP.NordstromClauseSpaceProjectionEngine
open PNP.BCIPPebblingNSVsPCExponentialSep
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-! ## Section 1: Klawe's Pyramid Black–White Pebbling Lower Bound (`Ω(h) = Ω(√N)`) -/

private theorem tri_lt_of_lt {a b : Nat} (hab : a < b) : tri a + a < tri b := by
  have h1 : tri (a + 1) ≤ tri b := tri_mono hab
  have h2 : tri (a + 1) = tri a + (a + 1) := tri_succ a
  omega

private theorem pyrCoords_unique {r₁ c₁ r₂ c₂ : Nat}
    (hc₁ : c₁ ≤ r₁) (hc₂ : c₂ ≤ r₂) (heq : tri r₁ + c₁ = tri r₂ + c₂) :
    r₁ = r₂ ∧ c₁ = c₂ := by
  by_cases hlt : r₁ < r₂
  · exfalso; have := tri_lt_of_lt hlt; omega
  · by_cases hgt : r₂ < r₁
    · exfalso; have := tri_lt_of_lt hgt; omega
    · have hr : r₁ = r₂ := by omega
      subst hr
      exact ⟨rfl, by omega⟩

/-- Row index `0 ≤ r < h` of vertex `v` in `pyrPebDAG h hh` (apex is `r = 0`, base is `r = h - 1`). -/
def pyrRow (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : Nat :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).val.1

/-- Column index `0 ≤ c ≤ pyrRow h hh v` of vertex `v` in `pyrPebDAG h hh`. -/
def pyrCol (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : Nat :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).val.2

/-- Level `1 ≤ lvl ≤ h` of vertex `v` in `pyrPebDAG h hh` (base is `1`, apex is `h`). -/
def pyrLevel (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : Nat :=
  h - pyrRow h hh v

private theorem pyrRow_lt (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) : pyrRow h hh v < h :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.1

private theorem pyrCol_le_row (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    pyrCol h hh v ≤ pyrRow h hh v :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.2.1

private theorem pyrCoords_sum (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    tri (pyrRow h hh v) + pyrCol h hh v = tri h - 1 - v.val :=
  (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.2.2

private theorem pyrLevel_bounds (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    1 ≤ pyrLevel h hh v ∧ pyrLevel h hh v ≤ h := by
  have hr := pyrRow_lt h hh v
  unfold pyrLevel
  omega

private theorem pyrVert_eq_of_level_col {h : Nat} {hh : 1 ≤ h} {u v : Fin (tri h)}
    (hl : pyrLevel h hh u = pyrLevel h hh v) (hc : pyrCol h hh u = pyrCol h hh v) :
    u = v := by
  have hru := pyrRow_lt h hh u
  have hrv := pyrRow_lt h hh v
  have hr : pyrRow h hh u = pyrRow h hh v := by unfold pyrLevel at hl; omega
  have hsu := pyrCoords_sum h hh u
  have hsv := pyrCoords_sum h hh v
  have hpos := tri_pos hh
  have hult := u.isLt
  have hvlt := v.isLt
  rw [hr, hc] at hsu
  apply Fin.ext
  omega

private theorem pyrLevel_sink (h : Nat) (hh : 1 ≤ h) :
    pyrLevel h hh (pyrPebDAG h hh).sink = h := by
  have hsum := pyrCoords_sum h hh (pyrPebDAG h hh).sink
  have hpos := tri_pos hh
  have hsval : (pyrPebDAG h hh).sink.val = tri h - 1 := rfl
  rw [hsval] at hsum
  have h0 : tri (pyrRow h hh (pyrPebDAG h hh).sink) + pyrCol h hh (pyrPebDAG h hh).sink = 0 := by
    omega
  have hu := pyrCoords_unique (pyrCol_le_row h hh (pyrPebDAG h hh).sink) (le_refl 0)
    (by simpa [tri] using h0)
  unfold pyrLevel
  rw [hu.1]
  omega

private theorem pyrParents_none_iff (h : Nat) (hh : 1 ≤ h) (v : Fin (tri h)) :
    pyrParents h hh v = none ↔ pyrLevel h hh v = 1 := by
  unfold pyrParents pyrLevel pyrRow
  dsimp only
  have hr := (pyrCoords h (tri h - 1 - v.val) (by have := tri_pos hh; omega)).2.1
  split_ifs with hlt
  · constructor
    · intro h'; cases h'
    · intro h1; omega
  · constructor
    · intro _; omega
    · intro _; rfl

private theorem pyrParents_some_coords (h : Nat) (hh : 1 ≤ h) {v u w : Fin (tri h)}
    (hp : pyrParents h hh v = some (u, w)) :
    pyrLevel h hh u = pyrLevel h hh v - 1 ∧
    pyrLevel h hh w = pyrLevel h hh v - 1 ∧
    pyrCol h hh u = pyrCol h hh v ∧
    pyrCol h hh w = pyrCol h hh v + 1 ∧
    2 ≤ pyrLevel h hh v := by
  unfold pyrParents at hp
  dsimp only at hp
  have hpos := tri_pos hh
  have hvlt := v.isLt
  set dec := pyrCoords h (tri h - 1 - v.val) (by omega)
  have hrv : pyrRow h hh v = dec.val.1 := rfl
  have hcv : pyrCol h hh v = dec.val.2 := rfl
  have hrl : dec.val.1 < h := dec.2.1
  have hcl : dec.val.2 ≤ dec.val.1 := dec.2.2.1
  split at hp
  · next hlt =>
    injection hp with hpair
    have hlt' : dec.val.1 + 1 < h := hlt
    have htri2 : tri (dec.val.1 + 2) = tri (dec.val.1 + 1) + (dec.val.1 + 2) :=
      tri_succ (dec.val.1 + 1)
    have hmono : tri (dec.val.1 + 2) ≤ tri h := tri_mono (by omega)
    have huval : u.val = tri h - 1 - (tri (dec.val.1 + 1) + dec.val.2) :=
      (congrArg (fun x => x.1.val) hpair).symm
    have hwval : w.val = tri h - 1 - (tri (dec.val.1 + 1) + (dec.val.2 + 1)) :=
      (congrArg (fun x => x.2.val) hpair).symm
    have hsu := pyrCoords_sum h hh u
    have hsw := pyrCoords_sum h hh w
    have hqu : tri (pyrRow h hh u) + pyrCol h hh u = tri (dec.val.1 + 1) + dec.val.2 := by
      rw [hsu, huval]; omega
    have hqw : tri (pyrRow h hh w) + pyrCol h hh w = tri (dec.val.1 + 1) + (dec.val.2 + 1) := by
      rw [hsw, hwval]; omega
    have hcu := pyrCoords_unique (pyrCol_le_row h hh u) (by omega) hqu
    have hcw := pyrCoords_unique (pyrCol_le_row h hh w) (by omega) hqw
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold pyrLevel; rw [hcu.1, hrv]; omega
    · unfold pyrLevel; rw [hcw.1, hrv]; omega
    · rw [hcu.2, hcv]
    · rw [hcw.2, hcv]
    · unfold pyrLevel; rw [hrv]; omega
  · cases hp

/-- Fuel-indexed bottom-up pyramid closure predicate for `X : Finset (Fin (tri h))`. -/
private def pyrClosedAt (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    Nat → Fin (tri h) → Bool
  | 0, _ => false
  | k + 1, v =>
      decide (v ∈ X) ||
      match pyrParents h hh v with
      | none => false
      | some (u, w) => pyrClosedAt h hh X k u && pyrClosedAt h hh X k w

private theorem pyrClosedAt_eq_of_ge (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    ∀ (lvl : Nat) (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      ∀ k₁ k₂, pyrLevel h hh v ≤ k₁ → pyrLevel h hh v ≤ k₂ →
        pyrClosedAt h hh X k₁ v = pyrClosedAt h hh X k₂ v := by
  intro lvl
  induction lvl with
  | zero =>
    intro v hv
    have := (pyrLevel_bounds h hh v).1
    omega
  | succ l ih =>
    intro v hv k₁ k₂ hk₁ hk₂
    have h1 := (pyrLevel_bounds h hh v).1
    cases k₁ with
    | zero => omega
    | succ m₁ =>
      cases k₂ with
      | zero => omega
      | succ m₂ =>
        simp only [pyrClosedAt]
        cases hp : pyrParents h hh v with
        | none => rfl
        | some uw =>
          rcases uw with ⟨u, w⟩
          obtain ⟨hlu, hlw, _, _, hge2⟩ := pyrParents_some_coords h hh hp
          have hu_eq := ih u (by omega) m₁ m₂ (by omega) (by omega)
          have hw_eq := ih w (by omega) m₁ m₂ (by omega) (by omega)
          dsimp only
          rw [hu_eq, hw_eq]

/-- Bottom-up pyramid closure of a vertex set `X ⊆ V(Π_h)`: every vertex `v` all of whose paths from
the base intersect `X`. -/
def pyrClosed (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) : Finset (Fin (tri h)) :=
  Finset.univ.filter (fun v => pyrClosedAt h hh X h v = true)

private theorem mem_pyrClosed_iff (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h)))
    (v : Fin (tri h)) :
    v ∈ pyrClosed h hh X ↔
      v ∈ X ∨
      ∃ u w, pyrParents h hh v = some (u, w) ∧ u ∈ pyrClosed h hh X ∧ w ∈ pyrClosed h hh X := by
  have hb := pyrLevel_bounds h hh v
  have h1 : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  obtain ⟨m, hm⟩ := h1
  simp only [pyrClosed, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show pyrClosedAt h hh X h v = pyrClosedAt h hh X (m + 1) v from
    congrArg (fun k => pyrClosedAt h hh X k v) hm]
  simp only [pyrClosedAt, Bool.or_eq_true, decide_eq_true_eq]
  cases hp : pyrParents h hh v with
  | none =>
    simp
  | some uw =>
    obtain ⟨hlu, hlw, _, _, hge2⟩ := pyrParents_some_coords h hh hp
    have hu_eq := pyrClosedAt_eq_of_ge h hh X (pyrLevel h hh uw.1) uw.1 le_rfl m h
      (by omega) (by omega)
    have hw_eq := pyrClosedAt_eq_of_ge h hh X (pyrLevel h hh uw.2) uw.2 le_rfl m h
      (by omega) (by omega)
    simp only [Bool.and_eq_true, hu_eq, hw_eq]
    constructor
    · rintro (hvX | ⟨hu, hw⟩)
      · exact Or.inl hvX
      · exact Or.inr ⟨uw.1, uw.2, rfl, hu, hw⟩
    · rintro (hvX | ⟨u, w, heq, hu, hw⟩)
      · exact Or.inl hvX
      · injection heq with hp'; cases hp'; exact Or.inr ⟨hu, hw⟩

private theorem subset_pyrClosed (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    X ⊆ pyrClosed h hh X := fun v hv => (mem_pyrClosed_iff h hh X v).mpr (Or.inl hv)

private theorem pyrClosed_mono (h : Nat) (hh : 1 ≤ h) {X Y : Finset (Fin (tri h))} (hXY : X ⊆ Y) :
    pyrClosed h hh X ⊆ pyrClosed h hh Y := by
  have aux : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      v ∈ pyrClosed h hh X → v ∈ pyrClosed h hh Y := by
    intro lvl
    induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hmem
      rw [mem_pyrClosed_iff] at hmem ⊢
      rcases hmem with hvX | ⟨u, w, hp, hu, hw⟩
      · exact Or.inl (hXY hvX)
      · obtain ⟨hlu, hlw, _, _, hge2⟩ := pyrParents_some_coords h hh hp
        exact Or.inr ⟨u, w, hp, ih u (by omega) hu, ih w (by omega) hw⟩
  exact fun v hv => aux h v (pyrLevel_bounds h hh v).2 hv

/-- Vertex subset filtered to a single pyramid level `i`. -/
private def atLvl (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) (i : Nat) :
    Finset (Fin (tri h)) :=
  X.filter (fun v => pyrLevel h hh v = i)

/-- Vertex subset filtered to levels in the half-open band `[a, b)`. -/
private def inBand (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) (a b : Nat) :
    Finset (Fin (tri h)) :=
  X.filter (fun v => a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b)

/-- Vertex subset filtered to levels `≥ j`. -/
private def aboveLvl (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) (j : Nat) :
    Finset (Fin (tri h)) :=
  X.filter (fun v => j ≤ pyrLevel h hh v)

/-- **Klawe's Measure `m₂(U)` on `Π_h`:**
`max_{1 ≤ j ≤ h, U^{≥ j} ≠ ∅} (j + 2 · |U^{≥ j}|)`, or `0` when `U = ∅`. -/
def klaweMeasure (h : Nat) (hh : 1 ≤ h) (U : Finset (Fin (tri h))) : Nat :=
  (Finset.Icc 1 h).sup fun j =>
    if (aboveLvl h hh U j).Nonempty then j + 2 * (aboveLvl h hh U j).card else 0

/-- Hiding predicate on `Π_h`: `U` hides `(W, B)` iff `B ⊆ pyrClosed (U ∪ W)`. -/
def PyrHides (h : Nat) (hh : 1 ≤ h) (U W B : Finset (Fin (tri h))) : Prop :=
  B ⊆ pyrClosed h hh (U ∪ W)

private theorem klaweMeasure_le_iff (h : Nat) (hh : 1 ≤ h) (U : Finset (Fin (tri h))) (m : Nat) :
    klaweMeasure h hh U ≤ m ↔
      ∀ j, 1 ≤ j → j ≤ h → (aboveLvl h hh U j).Nonempty →
        j + 2 * (aboveLvl h hh U j).card ≤ m := by
  unfold klaweMeasure
  rw [Finset.sup_le_iff]
  constructor
  · intro hle j hj1 hjh hne
    have hmem := hle j (Finset.mem_Icc.mpr ⟨hj1, hjh⟩)
    simpa [hne] using hmem
  · intro hle j hj
    obtain ⟨hj1, hjh⟩ := Finset.mem_Icc.mp hj
    split_ifs with hne
    · exact hle j hj1 hjh hne
    · exact Nat.zero_le _

private theorem le_klaweMeasure_of_level (h : Nat) (hh : 1 ≤ h) (U : Finset (Fin (tri h)))
    (j : Nat) (hj1 : 1 ≤ j) (hjh : j ≤ h) (hne : (aboveLvl h hh U j).Nonempty) :
    j + 2 * (aboveLvl h hh U j).card ≤ klaweMeasure h hh U :=
  (klaweMeasure_le_iff h hh U _).mp le_rfl j hj1 hjh hne

private theorem klaweMeasure_empty (h : Nat) (hh : 1 ≤ h) :
    klaweMeasure h hh ∅ = 0 := by
  apply Nat.le_zero.mp
  rw [klaweMeasure_le_iff]
  intro j _ _ hne
  obtain ⟨v, hv⟩ := hne
  simp [aboveLvl] at hv

private theorem klaweMeasure_insert_base (h : Nat) (hh : 1 ≤ h)
    (U : Finset (Fin (tri h))) (v : Fin (tri h)) (hv1 : pyrLevel h hh v = 1) :
    klaweMeasure h hh (insert v U) ≤ max (klaweMeasure h hh U) (1 + 2 * (U.card + 1)) := by
  rw [klaweMeasure_le_iff]
  intro j hj1 hjh hne
  by_cases hj : j = 1
  · subst hj
    apply le_max_of_le_right
    have h1 : (aboveLvl h hh (insert v U) 1).card ≤ (insert v U).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (insert v U).card ≤ U.card + 1 := Finset.card_insert_le v U
    omega
  · apply le_max_of_le_left
    have heq : aboveLvl h hh (insert v U) j = aboveLvl h hh U j := by
      ext x
      simp only [aboveLvl, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hxU, hxj⟩
        · omega
        · exact ⟨hxU, hxj⟩
      · rintro ⟨hxU, hxj⟩
        exact ⟨Or.inr hxU, hxj⟩
    rw [heq] at hne ⊢
    exact le_klaweMeasure_of_level h hh U j hj1 hjh hne

private theorem atLvl_sdiff_one_empty (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h))) :
    atLvl h hh (pyrClosed h hh X \ X) 1 = ∅ := by
  ext v
  simp only [atLvl, Finset.mem_filter, Finset.mem_sdiff, Finset.notMem_empty, iff_false, not_and]
  intro hmem hv1
  have hnone := (pyrParents_none_iff h hh v).mpr hv1
  rcases (mem_pyrClosed_iff h hh X v).mp hmem.1 with hvX | ⟨u, w, hp, _, _⟩
  · exact hmem.2 hvX
  · rw [hnone] at hp; cases hp

private theorem atLvl_gt_h_empty (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h)))
    {i : Nat} (hi : h < i) : atLvl h hh X i = ∅ := by
  ext v
  simp only [atLvl, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ heq
  have := (pyrLevel_bounds h hh v).2
  omega

/-- **Pyramid Row-Spreading Inequality:**
for `2 ≤ i ≤ h`, if `S_i = (pyrClosed X \ X)_i` is nonempty, then `|S_i| + 1 ≤ |(pyrClosed X)_{i-1}|`. -/
private theorem pyramid_row_spread (h : Nat) (hh : 1 ≤ h) (X : Finset (Fin (tri h)))
    (i : Nat) (_hi2 : 2 ≤ i) (_hih : i ≤ h)
    (hne : (atLvl h hh (pyrClosed h hh X \ X) i).Nonempty) :
    (atLvl h hh (pyrClosed h hh X \ X) i).card + 1 ≤
      (atLvl h hh (pyrClosed h hh X) (i - 1)).card := by
  let A := pyrClosed h hh X
  let S := A \ X
  let Si := atLvl h hh S i
  let Aprev := atLvl h hh A (i - 1)
  let C : Finset Nat := Si.image (pyrCol h hh)
  let D : Finset Nat := Aprev.image (pyrCol h hh)
  have hC_card : C.card = Si.card := by
    apply Finset.card_image_of_injOn
    intro u hu v hv heq
    have hlu := (Finset.mem_filter.mp hu).2
    have hlv := (Finset.mem_filter.mp hv).2
    exact pyrVert_eq_of_level_col (hlu.trans hlv.symm) heq
  have hC_ne : C.Nonempty := hne.image _
  let cMax := C.max' hC_ne
  have hcMax_mem : cMax ∈ C := Finset.max'_mem C hC_ne
  obtain ⟨vMax, hvMax_Si, hvMax_col⟩ := Finset.mem_image.mp hcMax_mem
  have hparent_mem : ∀ v ∈ Si, ∃ u w, pyrParents h hh v = some (u, w) ∧
      u ∈ Aprev ∧ w ∈ Aprev ∧ pyrCol h hh u = pyrCol h hh v ∧
      pyrCol h hh w = pyrCol h hh v + 1 := by
    intro v hv
    obtain ⟨hvS, hlv⟩ := Finset.mem_filter.mp hv
    obtain ⟨hvA, hvnotX⟩ := Finset.mem_sdiff.mp hvS
    rcases (mem_pyrClosed_iff h hh X v).mp hvA with hvX | ⟨u, w, hp, huA, hwA⟩
    · exact absurd hvX hvnotX
    · obtain ⟨hlu, hlw, hcu, hcw, _⟩ := pyrParents_some_coords h hh hp
      exact ⟨u, w, hp,
        Finset.mem_filter.mpr ⟨huA, by omega⟩,
        Finset.mem_filter.mpr ⟨hwA, by omega⟩, hcu, hcw⟩
  have hsub : insert (cMax + 1) C ⊆ D := by
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hcC
    · obtain ⟨_, wMax, _, _, hwMax, _, hcw⟩ := hparent_mem vMax hvMax_Si
      exact Finset.mem_image.mpr ⟨wMax, hwMax, by omega⟩
    · obtain ⟨v, hvSi, rfl⟩ := Finset.mem_image.mp hcC
      obtain ⟨u, _, _, hu, _, hcu, _⟩ := hparent_mem v hvSi
      exact Finset.mem_image.mpr ⟨u, hu, hcu⟩
  have hnotmem : cMax + 1 ∉ C := by
    intro hm
    have hle := Finset.le_max' C (cMax + 1) hm
    omega
  have h1 : (insert (cMax + 1) C).card = C.card + 1 := Finset.card_insert_of_notMem hnotmem
  have h2 : (insert (cMax + 1) C).card ≤ D.card := Finset.card_le_card hsub
  have h3 : D.card ≤ Aprev.card := Finset.card_image_le
  change Si.card + 1 ≤ Aprev.card
  omega

/-- **Segment Telescoping Lemma on `Π_h`:**
if `S_a = ∅` and `S_i ≠ ∅` for all `a < i < b` (`1 ≤ a`, `a + 2 ≤ b ≤ h + 1`), then
`b - a ≤ |U_{[a, b)}| + |W_{[a, b)}|`. -/
private theorem pyramid_segment_telescope (h : Nat) (hh : 1 ≤ h)
    (U W : Finset (Fin (tri h))) (a b : Nat)
    (ha1 : 1 ≤ a) (hab : a + 2 ≤ b) (hbh : b ≤ h + 1)
    (hSa : atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) a = ∅)
    (hSne : ∀ i, a < i → i < b → (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) i).Nonempty) :
    b - a ≤ (inBand h hh U a b).card + (inBand h hh W a b).card := by
  let X := U ∪ W
  let A := pyrClosed h hh X
  let S := A \ X
  have hstep : ∀ i, 2 ≤ i → i ≤ h → (atLvl h hh S i).Nonempty →
      (atLvl h hh S i).card + 1 ≤
        (atLvl h hh S (i - 1)).card + (atLvl h hh U (i - 1)).card + (atLvl h hh W (i - 1)).card := by
    intro i hi2 hih hne
    have hsp : (atLvl h hh S i).card + 1 ≤ (atLvl h hh A (i - 1)).card :=
      pyramid_row_spread h hh X i hi2 hih hne
    have hcov : atLvl h hh A (i - 1) ⊆
        (atLvl h hh S (i - 1) ∪ atLvl h hh U (i - 1)) ∪ atLvl h hh W (i - 1) := by
      intro v hv
      obtain ⟨hvA, hlv⟩ := Finset.mem_filter.mp hv
      by_cases hvX : v ∈ X
      · rcases Finset.mem_union.mp hvX with hvU | hvW
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvU, hlv⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, hlv⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA, hvX⟩, hlv⟩))
    have hc1 := Finset.card_le_card hcov
    have hc2 := Finset.card_union_le (atLvl h hh S (i - 1) ∪ atLvl h hh U (i - 1)) (atLvl h hh W (i - 1))
    have hc3 := Finset.card_union_le (atLvl h hh S (i - 1)) (atLvl h hh U (i - 1))
    omega
  have hband_step : ∀ (Y : Finset (Fin (tri h))) (k : Nat), a ≤ k →
      (inBand h hh Y a (k + 1)).card = (inBand h hh Y a k).card + (atLvl h hh Y k).card := by
    intro Y k hak
    have hunion : inBand h hh Y a (k + 1) = inBand h hh Y a k ∪ atLvl h hh Y k := by
      ext v
      simp only [inBand, atLvl, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hv, ha, hk⟩
        by_cases heq : pyrLevel h hh v = k
        · exact Or.inr ⟨hv, heq⟩
        · exact Or.inl ⟨hv, ha, by omega⟩
      · rintro (⟨hv, ha, hk⟩ | ⟨hv, rfl⟩)
        · exact ⟨hv, ha, by omega⟩
        · exact ⟨hv, hak, by omega⟩
    have hdisj : Disjoint (inBand h hh Y a k) (atLvl h hh Y k) := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      have h1 := (Finset.mem_filter.mp hv1).2.2
      have h2 := (Finset.mem_filter.mp hv2).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hind : ∀ d, a + 1 + d < b →
      (atLvl h hh S (a + 1 + d)).card + (d + 1) ≤
        (inBand h hh U a (a + 1 + d)).card + (inBand h hh W a (a + 1 + d)).card := by
    intro d
    induction d with
    | zero =>
      intro hlt
      have h1 := hstep (a + 1) (by omega) (by omega) (hSne (a + 1) (by omega) hlt)
      have hSa0 : (atLvl h hh S a).card = 0 := by rw [hSa]; rfl
      have hU0 : (inBand h hh U a a).card = 0 := by
        have : inBand h hh U a a = ∅ := by
          ext v; simp only [inBand, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega
        rw [this]; rfl
      have hW0 : (inBand h hh W a a).card = 0 := by
        have : inBand h hh W a a = ∅ := by
          ext v; simp only [inBand, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega
        rw [this]; rfl
      have hUb := hband_step U a le_rfl
      have hWb := hband_step W a le_rfl
      simp only [Nat.add_zero, Nat.add_sub_cancel] at h1 ⊢
      omega
    | succ d ih =>
      intro hlt
      have ih' := ih (by omega)
      have h1 := hstep (a + 1 + (d + 1)) (by omega) (by omega)
        (hSne (a + 1 + (d + 1)) (by omega) hlt)
      have hUb := hband_step U (a + 1 + d) (by omega)
      have hWb := hband_step W (a + 1 + d) (by omega)
      have hsub : a + 1 + (d + 1) - 1 = a + 1 + d := by omega
      have hadd : a + 1 + (d + 1) = a + 1 + d + 1 := by omega
      rw [hsub] at h1
      rw [← hadd] at hUb hWb
      omega
  have hfin := hind (b - a - 2) (by omega)
  have heq : a + 1 + (b - a - 2) = b - 1 := by omega
  rw [heq] at hfin
  have hne_last := hSne (b - 1) (by omega) (by omega)
  have hpos_last : 1 ≤ (atLvl h hh S (b - 1)).card := Finset.card_pos.mpr hne_last
  have hUmono : (inBand h hh U a (b - 1)).card ≤ (inBand h hh U a b).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvU, ha, hb⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvU, ha, by omega⟩
  have hWmono : (inBand h hh W a (b - 1)).card ≤ (inBand h hh W a b).card := by
    apply Finset.card_le_card
    intro v hv
    obtain ⟨hvW, ha, hb⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_filter.mpr ⟨hvW, ha, by omega⟩
  omega

/-- Band-replacement preservation of `PyrHides`: replacing `U` by `B` on `[a, b)` where `S_b = ∅`
preserves `B ⊆ pyrClosed (U' ∪ W)`. -/
private theorem pyrHides_replace_band (h : Nat) (hh : 1 ≤ h)
    {U W B : Finset (Fin (tri h))} (hhide : PyrHides h hh U W B)
    (a b : Nat) (_hab : a ≤ b)
    (hSb : atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) b = ∅) :
    let U' := (U.filter (fun v => ¬ (a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b))) ∪
      inBand h hh B a b
    PyrHides h hh U' W B := by
  intro U'
  let A := pyrClosed h hh (U ∪ W)
  let A' := pyrClosed h hh (U' ∪ W)
  have hlow : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      pyrLevel h hh v < a → v ∈ A → v ∈ A' := by
    intro lvl
    induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hlt hvA
      rw [mem_pyrClosed_iff] at hvA ⊢
      rcases hvA with hvUW | ⟨u, w, hp, huA, hwA⟩
      · left
        rcases Finset.mem_union.mp hvUW with hvU | hvW
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, by omega⟩))
        · exact Finset.mem_union_right _ hvW
      · obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
        exact Or.inr ⟨u, w, hp, ih u (by omega) (by omega) huA, ih w (by omega) (by omega) hwA⟩
  have hhigh : ∀ lvl (v : Fin (tri h)), pyrLevel h hh v ≤ lvl →
      b ≤ pyrLevel h hh v → v ∈ A → v ∈ A' := by
    intro lvl
    induction lvl with
    | zero => intro v hv; have := (pyrLevel_bounds h hh v).1; omega
    | succ l ih =>
      intro v hv hge hvA
      by_cases heq : pyrLevel h hh v = b
      · have hnotS : v ∉ atLvl h hh (A \ (U ∪ W)) b := by rw [hSb]; exact Finset.notMem_empty v
        have hvUW : v ∈ U ∪ W := by
          by_contra hnot
          exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvA, hnot⟩, heq⟩)
        apply subset_pyrClosed
        rcases Finset.mem_union.mp hvUW with hvU | hvW
        · exact Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, by omega⟩))
        · exact Finset.mem_union_right _ hvW
      · rw [mem_pyrClosed_iff] at hvA ⊢
        rcases hvA with hvUW | ⟨u, w, hp, huA, hwA⟩
        · left
          rcases Finset.mem_union.mp hvUW with hvU | hvW
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, by omega⟩))
          · exact Finset.mem_union_right _ hvW
        · obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hp
          exact Or.inr ⟨u, w, hp, ih u (by omega) (by omega) huA, ih w (by omega) (by omega) hwA⟩
  intro v hvB
  have hvA : v ∈ A := hhide hvB
  by_cases h1 : pyrLevel h hh v < a
  · exact hlow h v (pyrLevel_bounds h hh v).2 h1 hvA
  · by_cases h2 : pyrLevel h hh v < b
    · apply subset_pyrClosed
      exact Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvB, by omega, h2⟩))
    · exact hhigh h v (pyrLevel_bounds h hh v).2 (by omega) hvA

private theorem exists_heavy_segment (h : Nat) (hh : 1 ≤ h)
    (U W B : Finset (Fin (tri h))) :
    ∀ b, 1 ≤ b → b ≤ h + 1 →
      atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) b = ∅ →
      2 * (inBand h hh B 1 b).card + (inBand h hh W 1 b).card < (inBand h hh U 1 b).card →
      ∃ a b', 1 ≤ a ∧ a < b' ∧ b' ≤ b ∧
        atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) a = ∅ ∧
        atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) b' = ∅ ∧
        (∀ i, a < i → i < b' → (atLvl h hh (pyrClosed h hh (U ∪ W) \ (U ∪ W)) i).Nonempty) ∧
        2 * (inBand h hh B a b').card + (inBand h hh W a b').card <
          (inBand h hh U a b').card := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb1 hbh hSb hlt
    let S := pyrClosed h hh (U ∪ W) \ (U ∪ W)
    have hb2 : 2 ≤ b := by
      by_contra hnot
      have hb_eq : b = 1 := by omega
      subst hb_eq
      have : inBand h hh U 1 1 = ∅ := by
        ext v; simp only [inBand, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]; omega
      rw [this, Finset.card_empty] at hlt
      omega
    let cuts : Finset Nat := (Finset.Ico 1 b).filter (fun i => atLvl h hh S i = ∅)
    have h1_mem : 1 ∈ cuts := by
      simp only [cuts, Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨le_rfl, by omega⟩, atLvl_sdiff_one_empty h hh (U ∪ W)⟩
    have hcuts_ne : cuts.Nonempty := ⟨1, h1_mem⟩
    let a := cuts.max' hcuts_ne
    have ha_mem : a ∈ cuts := Finset.max'_mem cuts hcuts_ne
    obtain ⟨⟨ha1, hab⟩, hSa⟩ := by
      simpa only [cuts, Finset.mem_filter, Finset.mem_Ico] using ha_mem
    have hmid : ∀ i, a < i → i < b → (atLvl h hh S i).Nonempty := by
      intro i hai hib
      by_contra hnot
      have hemp : atLvl h hh S i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have hi_mem : i ∈ cuts := by
        simp only [cuts, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨by omega, hib⟩, hemp⟩
      have hle := Finset.le_max' cuts i hi_mem
      omega
    by_cases hseg : 2 * (inBand h hh B a b).card + (inBand h hh W a b).card <
        (inBand h hh U a b).card
    · exact ⟨a, b, ha1, hab, le_rfl, hSa, hSb, hmid, hseg⟩
    · have hsplit : ∀ (Y : Finset (Fin (tri h))),
          (inBand h hh Y 1 b).card = (inBand h hh Y 1 a).card + (inBand h hh Y a b).card := by
        intro Y
        have hunion : inBand h hh Y 1 b = inBand h hh Y 1 a ∪ inBand h hh Y a b := by
          ext v; simp only [inBand, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hv, h1, h2⟩
            by_cases hlt' : pyrLevel h hh v < a
            · exact Or.inl ⟨hv, h1, hlt'⟩
            · exact Or.inr ⟨hv, by omega, h2⟩
          · rintro (⟨hv, h1, h2⟩ | ⟨hv, h1, h2⟩)
            · exact ⟨hv, h1, by omega⟩
            · exact ⟨hv, by omega, h2⟩
        have hdisj : Disjoint (inBand h hh Y 1 a) (inBand h hh Y a b) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          have := (Finset.mem_filter.mp hv1).2.2
          have := (Finset.mem_filter.mp hv2).2.1
          omega
        rw [hunion, Finset.card_union_of_disjoint hdisj]
      have hB := hsplit B
      have hW := hsplit W
      have hU := hsplit U
      have hlt_a : 2 * (inBand h hh B 1 a).card + (inBand h hh W 1 a).card <
          (inBand h hh U 1 a).card := by omega
      obtain ⟨a0, b0, ha01, ha0b0, hb0a, hSa0, hSb0, hmid0, hlt0⟩ :=
        ih a hab ha1 (by omega) hSa hlt_a
      exact ⟨a0, b0, ha01, ha0b0, le_trans hb0a (Nat.le_of_lt hab), hSa0, hSb0, hmid0, hlt0⟩

/-- **Pyramid Potential `pyrPot h hh W B`:**
the minimum Klawe measure `m₂(U)` over all sets `U` hiding `(W, B)`. -/
noncomputable def pyrPot (h : Nat) (hh : 1 ≤ h) (W B : Finset (Fin (tri h))) : Nat :=
  sInf { m : Nat | ∃ U : Finset (Fin (tri h)), PyrHides h hh U W B ∧ klaweMeasure h hh U = m }

/-- **Limited Hiding-Cardinality (LHC) Theorem on `Π_h`:**
for any black–white configuration `(B, W)` on `Π_h`, there exists an optimal hiding set `U`
achieving `klaweMeasure h hh U = pyrPot h hh W B` with `U.card ≤ 2 * B.card + W.card`. -/
private theorem exists_lhc_hiding (h : Nat) (hh : 1 ≤ h) (W B : Finset (Fin (tri h))) :
    ∃ U : Finset (Fin (tri h)),
      PyrHides h hh U W B ∧
      klaweMeasure h hh U = pyrPot h hh W B ∧
      U.card ≤ 2 * B.card + W.card := by
  classical
  let valid : Finset (Finset (Fin (tri h))) :=
    Finset.univ.filter (fun U => PyrHides h hh U W B)
  have hB_mem : B ∈ valid := by
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.subset_union_left.trans (subset_pyrClosed h hh (B ∪ W))
  let score : Finset (Fin (tri h)) → Nat := fun U => klaweMeasure h hh U * (tri h + 1) + U.card
  obtain ⟨U, hUmem, hUmin⟩ := Finset.exists_min_image valid score ⟨B, hB_mem⟩
  have hUhide : PyrHides h hh U W B := (Finset.mem_filter.mp hUmem).2
  have hUopt : ∀ U', PyrHides h hh U' W B → klaweMeasure h hh U ≤ klaweMeasure h hh U' := by
    intro U' hU'hide
    have hsc := hUmin U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'hide⟩)
    have hcU : U.card ≤ tri h := by simpa [Fintype.card_fin] using Finset.card_le_univ U
    have hcU' : U'.card ≤ tri h := by simpa [Fintype.card_fin] using Finset.card_le_univ U'
    dsimp only [score] at hsc
    by_contra hgt
    have h1 : klaweMeasure h hh U' + 1 ≤ klaweMeasure h hh U := by omega
    have h2 : (klaweMeasure h hh U' + 1) * (tri h + 1) ≤ klaweMeasure h hh U * (tri h + 1) :=
      Nat.mul_le_mul_right _ h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have hpot_eq : klaweMeasure h hh U = pyrPot h hh W B := by
    apply le_antisymm
    · apply le_csInf
      · exact ⟨klaweMeasure h hh U, U, hUhide, rfl⟩
      · rintro m ⟨U', hU'hide, rfl⟩
        exact hUopt U' hU'hide
    · exact Nat.sInf_le ⟨U, hUhide, rfl⟩
  refine ⟨U, hUhide, hpot_eq, ?_⟩
  by_contra hbig
  have hlt_all : 2 * B.card + W.card < U.card := by omega
  have hband_eq : ∀ Y : Finset (Fin (tri h)), inBand h hh Y 1 (h + 1) = Y := by
    intro Y
    ext v
    have hb := pyrLevel_bounds h hh v
    simp only [inBand, Finset.mem_filter, and_iff_left_iff_imp]
    intro _; omega
  have hlt_band : 2 * (inBand h hh B 1 (h + 1)).card + (inBand h hh W 1 (h + 1)).card <
      (inBand h hh U 1 (h + 1)).card := by
    rw [hband_eq B, hband_eq W, hband_eq U]; exact hlt_all
  obtain ⟨a, b, ha1, hab, hbh, hSa, hSb, hmid, hseg⟩ :=
    exists_heavy_segment h hh U W B (h + 1) (by omega) le_rfl
      (atLvl_gt_h_empty h hh _ (Nat.lt_succ_self h)) hlt_band
  let Uout := U.filter (fun v => ¬ (a ≤ pyrLevel h hh v ∧ pyrLevel h hh v < b))
  let U' := Uout ∪ inBand h hh B a b
  have hU'_hide : PyrHides h hh U' W B := pyrHides_replace_band h hh hUhide a b (Nat.le_of_lt hab) hSb
  have hU_split : U = Uout ∪ inBand h hh U a b := by
    ext v; simp only [Uout, inBand, Finset.mem_union, Finset.mem_filter]; tauto
  have hU_disj : Disjoint Uout (inBand h hh U a b) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    exact (Finset.mem_filter.mp hv1).2 (Finset.mem_filter.mp hv2).2
  have hU_card : U.card = Uout.card + (inBand h hh U a b).card := by
    conv_lhs => rw [hU_split]
    exact Finset.card_union_of_disjoint hU_disj
  have hU'_card_lt : U'.card < U.card := by
    have h1 : U'.card ≤ Uout.card + (inBand h hh B a b).card :=
      Finset.card_union_le Uout (inBand h hh B a b)
    omega
  have hU'_m2 : klaweMeasure h hh U' ≤ klaweMeasure h hh U := by
    rw [klaweMeasure_le_iff]
    intro j hj1 hjh hne
    by_cases hjb : b ≤ j
    · have heq : aboveLvl h hh U' j = aboveLvl h hh U j := by
        ext v
        simp only [aboveLvl, U', Uout, inBand, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨(⟨hvU, _⟩ | ⟨_, _, hlt⟩), hjv⟩
          · exact ⟨hvU, hjv⟩
          · omega
        · rintro ⟨hvU, hjv⟩
          exact ⟨Or.inl ⟨hvU, by omega⟩, hjv⟩
      rw [heq] at hne ⊢
      exact le_klaweMeasure_of_level h hh U j hj1 hjh hne
    · by_cases hja : j ≤ a
      · have hsub : aboveLvl h hh U' j ⊆
            (aboveLvl h hh U j \ inBand h hh U a b) ∪ inBand h hh B a b := by
          intro v hv
          obtain ⟨hvU', hjv⟩ := Finset.mem_filter.mp hv
          rcases Finset.mem_union.mp hvU' with hvOut | hvB
          · obtain ⟨hvU, hnot⟩ := Finset.mem_filter.mp hvOut
            refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hvU, hjv⟩, ?_⟩)
            intro hm; exact hnot (Finset.mem_filter.mp hm).2
          · exact Finset.mem_union_right _ hvB
        have hband_sub : inBand h hh U a b ⊆ aboveLvl h hh U j := by
          intro v hv
          obtain ⟨hvU, ha, _⟩ := Finset.mem_filter.mp hv
          exact Finset.mem_filter.mpr ⟨hvU, by omega⟩
        have hU_ne : (aboveLvl h hh U j).Nonempty := by
          have hpos : 0 < (inBand h hh U a b).card := by omega
          obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
          exact ⟨v, hband_sub hv⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_union_le (aboveLvl h hh U j \ inBand h hh U a b) (inBand h hh B a b)
        have hc3 := Finset.card_sdiff_add_card_eq_card hband_sub
        have hle_card : (aboveLvl h hh U' j).card ≤ (aboveLvl h hh U j).card := by omega
        have hle_m := le_klaweMeasure_of_level h hh U j hj1 hjh hU_ne
        omega
      · -- Middle band `a < j < b`, so `a + 2 ≤ b` and `pyramid_segment_telescope` applies!
        have hab2 : a + 2 ≤ b := by omega
        have htel := pyramid_segment_telescope h hh U W a b ha1 hab2 hbh hSa hmid
        have hsub : aboveLvl h hh U' j ⊆ aboveLvl h hh U b ∪ inBand h hh B a b := by
          intro v hv
          obtain ⟨hvU', hjv⟩ := Finset.mem_filter.mp hv
          rcases Finset.mem_union.mp hvU' with hvOut | hvB
          · obtain ⟨hvU, hnot⟩ := Finset.mem_filter.mp hvOut
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvU, by omega⟩)
          · exact Finset.mem_union_right _ hvB
        have hUa_split : (aboveLvl h hh U a).card =
            (inBand h hh U a b).card + (aboveLvl h hh U b).card := by
          have hun : aboveLvl h hh U a = inBand h hh U a b ∪ aboveLvl h hh U b := by
            ext v; simp only [aboveLvl, inBand, Finset.mem_union, Finset.mem_filter]
            constructor
            · rintro ⟨hv, ha⟩
              by_cases hlt' : pyrLevel h hh v < b
              · exact Or.inl ⟨hv, ha, hlt'⟩
              · exact Or.inr ⟨hv, by omega⟩
            · rintro (⟨hv, ha, _⟩ | ⟨hv, hb⟩)
              · exact ⟨hv, ha⟩
              · exact ⟨hv, by omega⟩
          have hdj : Disjoint (inBand h hh U a b) (aboveLvl h hh U b) := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            have := (Finset.mem_filter.mp hv1).2.2
            have := (Finset.mem_filter.mp hv2).2
            omega
          rw [hun, Finset.card_union_of_disjoint hdj]
        have hUa_ne : (aboveLvl h hh U a).Nonempty := by
          have hpos : 0 < (aboveLvl h hh U a).card := by omega
          exact Finset.card_pos.mp hpos
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_union_le (aboveLvl h hh U b) (inBand h hh B a b)
        have hle_m := le_klaweMeasure_of_level h hh U a ha1 (by omega) hUa_ne
        omega
  have hsc := hUmin U' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU'_hide⟩)
  dsimp only [score] at hsc
  have hmul : klaweMeasure h hh U' * (tri h + 1) ≤ klaweMeasure h hh U * (tri h + 1) :=
    Nat.mul_le_mul_right _ hU'_m2
  omega

/-- **Apex Potential Lower Bound on `Π_h`:**
`h + 2 ≤ pyrPot h hh ∅ {(pyrPebDAG h hh).sink}`. -/
private theorem apex_pyrPot_ge (h : Nat) (hh : 1 ≤ h) :
    h + 2 ≤ pyrPot h hh ∅ {(pyrPebDAG h hh).sink} := by
  let sink : Fin (tri h) := (pyrPebDAG h hh).sink
  apply le_csInf
  · exact ⟨klaweMeasure h hh {sink}, {sink},
      by simp only [PyrHides, Finset.union_empty]; exact subset_pyrClosed h hh {sink}, rfl⟩
  · rintro m ⟨U, hhide, rfl⟩
    have hsinkA : sink ∈ pyrClosed h hh U := by
      have h0 : sink ∈ pyrClosed h hh (U ∪ ∅) := hhide (Finset.mem_singleton_self sink)
      simpa only [Finset.union_empty] using h0
    by_cases hsinkU : sink ∈ U
    · have hmem : sink ∈ aboveLvl h hh U h :=
        Finset.mem_filter.mpr ⟨hsinkU, by rw [pyrLevel_sink]⟩
      have hne : (aboveLvl h hh U h).Nonempty := ⟨sink, hmem⟩
      have hpos : 1 ≤ (aboveLvl h hh U h).card := Finset.card_pos.mpr hne
      have hle := le_klaweMeasure_of_level h hh U h hh le_rfl hne
      omega
    · let S := pyrClosed h hh U \ U
      have hsinkS : sink ∈ atLvl h hh S h :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hsinkA, hsinkU⟩, pyrLevel_sink h hh⟩
      have hh2 : 2 ≤ h := by
        by_contra hnot
        have hh1 : h = 1 := by omega
        subst hh1
        have hemp := atLvl_sdiff_one_empty 1 hh U
        rw [hemp] at hsinkS
        cases hsinkS
      let cuts : Finset Nat := (Finset.Ico 1 h).filter (fun i => atLvl h hh S i = ∅)
      have h1_mem : 1 ∈ cuts := by
        simp only [cuts, Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨le_rfl, by omega⟩, atLvl_sdiff_one_empty h hh U⟩
      let a := cuts.max' ⟨1, h1_mem⟩
      have ha_mem : a ∈ cuts := Finset.max'_mem cuts ⟨1, h1_mem⟩
      obtain ⟨⟨ha1, hah⟩, hSa⟩ := by
        simpa only [cuts, Finset.mem_filter, Finset.mem_Ico] using ha_mem
      have hmid : ∀ i, a < i → i < h + 1 → (atLvl h hh S i).Nonempty := by
        intro i hai hih
        by_cases heq : i = h
        · subst heq; exact ⟨sink, hsinkS⟩
        · by_contra hnot
          have hemp : atLvl h hh S i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
          have hi_mem : i ∈ cuts := by
            simp only [cuts, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨by omega, by omega⟩, hemp⟩
          have hle := Finset.le_max' cuts i hi_mem
          omega
      have hSa' : atLvl h hh (pyrClosed h hh (U ∪ ∅) \ (U ∪ ∅)) a = ∅ := by
        simpa only [Finset.union_empty] using hSa
      have hmid' : ∀ i, a < i → i < h + 1 →
          (atLvl h hh (pyrClosed h hh (U ∪ ∅) \ (U ∪ ∅)) i).Nonempty := by
        simpa only [Finset.union_empty] using hmid
      have htel := pyramid_segment_telescope h hh U ∅ a (h + 1) ha1 (by omega) le_rfl hSa' hmid'
      have hW0 : (inBand h hh ∅ a (h + 1)).card = 0 := by simp [inBand]
      have hUeq : inBand h hh U a (h + 1) = aboveLvl h hh U a := by
        ext v
        have hb := pyrLevel_bounds h hh v
        simp only [inBand, aboveLvl, Finset.mem_filter]
        exact ⟨fun ⟨hv, ha, _⟩ => ⟨hv, ha⟩, fun ⟨hv, ha⟩ => ⟨hv, ha, by omega⟩⟩
      rw [hW0, hUeq] at htel
      have hne : (aboveLvl h hh U a).Nonempty := Finset.card_pos.mp (by omega)
      have hle := le_klaweMeasure_of_level h hh U a ha1 (Nat.le_of_lt hah) hne
      omega

private theorem pyrPot_le_of_hides (h : Nat) (hh : 1 ≤ h)
    {U W B : Finset (Fin (tri h))} (hhide : PyrHides h hh U W B) :
    pyrPot h hh W B ≤ klaweMeasure h hh U :=
  Nat.sInf_le ⟨U, hhide, rfl⟩

/-- **Single-Step Potential Bound for `BWPebStep` on `Π_h`:**
any `BWPebStep` from `c` to `c'` with `c.card ≤ p` satisfies
`pyrPot h hh c'.white c'.black ≤ max (pyrPot h hh c.white c.black) (6 * p + 3)`. -/
private theorem pyrPot_step_le (h : Nat) (hh : 1 ≤ h) {c c' : BWPebConfig (pyrPebDAG h hh)}
    {p : Nat} (hcard : c.card ≤ p) (hstep : BWPebStep (pyrPebDAG h hh) c c') :
    pyrPot h hh c'.white c'.black ≤ max (pyrPot h hh c.white c.black) (6 * p + 3) := by
  obtain ⟨U, hUhide, hUm2, hUcard⟩ := exists_lhc_hiding h hh c.white c.black
  have hBcard : c.black.card ≤ p :=
    le_trans (Finset.card_le_card Finset.subset_union_left) hcard
  have hWcard : c.white.card ≤ p :=
    le_trans (Finset.card_le_card Finset.subset_union_right) hcard
  have hU3p : U.card ≤ 3 * p := by
    change U.card ≤ 2 * c.black.card + c.white.card at hUcard
    omega
  cases hstep with
  | removeBlack v =>
    apply le_max_of_le_left
    rw [← hUm2]
    exact pyrPot_le_of_hides h hh ((Finset.erase_subset v c.black).trans hUhide)
  | placeWhite v =>
    apply le_max_of_le_left
    rw [← hUm2]
    have hsub : U ∪ c.white ⊆ U ∪ insert v c.white :=
      Finset.union_subset_union_right (Finset.subset_insert v c.white)
    exact pyrPot_le_of_hides h hh (hUhide.trans (pyrClosed_mono h hh hsub))
  | placeBlack v hp =>
    cases hpar : pyrParents h hh v with
    | some uw =>
      apply le_max_of_le_left
      rw [← hUm2]
      have ⟨hu, hw⟩ := hp uw.1 uw.2 hpar
      have hpeb_sub : c.pebbles ⊆ pyrClosed h hh (U ∪ c.white) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxB | hxW
        · exact hUhide hxB
        · exact subset_pyrClosed h hh _ (Finset.mem_union_right _ hxW)
      have hv_cl : v ∈ pyrClosed h hh (U ∪ c.white) :=
        (mem_pyrClosed_iff h hh _ v).mpr (Or.inr ⟨uw.1, uw.2, hpar, hpeb_sub hu, hpeb_sub hw⟩)
      apply pyrPot_le_of_hides h hh
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact hv_cl
      · exact hUhide hxB
    | none =>
      have hv1 : pyrLevel h hh v = 1 := (pyrParents_none_iff h hh v).mp hpar
      have hhide' : PyrHides h hh (insert v U) c.white (insert v c.black) := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxB
        · exact subset_pyrClosed h hh _ (Finset.mem_union_left _ (Finset.mem_insert_self x U))
        · exact pyrClosed_mono h hh
            (Finset.union_subset_union_left (Finset.subset_insert v U)) (hUhide hxB)
      have hm := klaweMeasure_insert_base h hh U v hv1
      have hpot := pyrPot_le_of_hides h hh hhide'
      rw [hUm2] at hm
      exact le_trans hpot (le_trans hm (max_le (le_max_left _ _) (le_max_of_le_right (by omega))))
  | removeWhite v hp =>
    cases hpar : pyrParents h hh v with
    | some uw =>
      apply le_max_of_le_left
      rw [← hUm2]
      have ⟨hu, hw⟩ := hp uw.1 uw.2 hpar
      obtain ⟨hlu, hlw, _, _, _⟩ := pyrParents_some_coords h hh hpar
      have hpeb_sub : c.pebbles ⊆ pyrClosed h hh (U ∪ c.white) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxB | hxW
        · exact hUhide hxB
        · exact subset_pyrClosed h hh _ (Finset.mem_union_right _ hxW)
      have hcl_eq : ∀ lvl (x : Fin (tri h)), pyrLevel h hh x ≤ lvl →
          x ∈ pyrClosed h hh (U ∪ c.white) → x ∈ pyrClosed h hh (U ∪ c.white.erase v) := by
        intro lvl
        induction lvl with
        | zero => intro x hx; have := (pyrLevel_bounds h hh x).1; omega
        | succ l ih =>
          intro x hx hmem
          by_cases hxv : x = v
          · subst hxv
            exact (mem_pyrClosed_iff h hh _ x).mpr
              (Or.inr ⟨uw.1, uw.2, hpar, ih uw.1 (by omega) (hpeb_sub hu),
                ih uw.2 (by omega) (hpeb_sub hw)⟩)
          · rcases (mem_pyrClosed_iff h hh _ x).mp hmem with hxUW | ⟨a, b, hpx, ha, hb⟩
            · apply subset_pyrClosed
              rcases Finset.mem_union.mp hxUW with hxU | hxW
              · exact Finset.mem_union_left _ hxU
              · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxW⟩)
            · obtain ⟨hla, hlb, _, _, _⟩ := pyrParents_some_coords h hh hpx
              exact (mem_pyrClosed_iff h hh _ x).mpr
                (Or.inr ⟨a, b, hpx, ih a (by omega) ha, ih b (by omega) hb⟩)
      apply pyrPot_le_of_hides h hh
      exact fun x hx => hcl_eq h x (pyrLevel_bounds h hh x).2 (hUhide hx)
    | none =>
      have hv1 : pyrLevel h hh v = 1 := (pyrParents_none_iff h hh v).mp hpar
      have hsub : U ∪ c.white ⊆ insert v U ∪ c.white.erase v := by
        intro x hx
        by_cases hxv : x = v
        · subst hxv; exact Finset.mem_union_left _ (Finset.mem_insert_self x U)
        · rcases Finset.mem_union.mp hx with hxU | hxW
          · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hxU)
          · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxv, hxW⟩)
      have hhide' : PyrHides h hh (insert v U) (c.white.erase v) c.black :=
        hUhide.trans (pyrClosed_mono h hh hsub)
      have hm := klaweMeasure_insert_base h hh U v hv1
      have hpot := pyrPot_le_of_hides h hh hhide'
      rw [hUm2] at hm
      exact le_trans hpot (le_trans hm (max_le (le_max_left _ _) (le_max_of_le_right (by omega))))

/-- Stuttering black–white pebbling step (`c = c'` or a valid `BWPebStep`). -/
private def BWPebStutterStep (G : PebDAG) (c c' : BWPebConfig G) : Prop :=
  c = c' ∨ BWPebStep G c c'

private def bwSwap {G : PebDAG} (c : BWPebConfig G) : BWPebConfig G :=
  ⟨c.white, c.black⟩

private theorem bwSwap_card {G : PebDAG} (c : BWPebConfig G) : (bwSwap c).card = c.card := by
  simp only [BWPebConfig.card, BWPebConfig.pebbles, bwSwap, Finset.union_comm]

private theorem bwStep_rev_swap {G : PebDAG} {c c' : BWPebConfig G} (hstep : BWPebStep G c c') :
    BWPebStutterStep G (bwSwap c') (bwSwap c) := by
  cases hstep with
  | placeBlack v hp =>
    by_cases hv : v ∈ c.black
    · left; ext x <;> simp [bwSwap, Finset.insert_eq_of_mem hv]
    · right
      have hpar : (bwSwap ⟨insert v c.black, c.white⟩).ParentsPebbled v := by
        intro u w hpuw
        obtain ⟨hu, hw⟩ := hp u w hpuw
        have hsub : c.pebbles ⊆ (bwSwap ⟨insert v c.black, c.white⟩).pebbles := by
          intro x hx
          simp only [BWPebConfig.pebbles, bwSwap, Finset.mem_union, Finset.mem_insert] at hx ⊢
          tauto
        exact ⟨hsub hu, hsub hw⟩
      have hst := BWPebStep.removeWhite v hpar
      have heq : (⟨(bwSwap ⟨insert v c.black, c.white⟩).black,
          (bwSwap ⟨insert v c.black, c.white⟩).white.erase v⟩ : BWPebConfig G) = bwSwap c := by
        ext x <;> simp [bwSwap, Finset.erase_insert hv]
      rw [← heq]; exact hst
  | removeBlack v =>
    by_cases hv : v ∈ c.black
    · right
      have hst := BWPebStep.placeWhite (c := bwSwap ⟨c.black.erase v, c.white⟩) v
      have heq : (⟨(bwSwap ⟨c.black.erase v, c.white⟩).black,
          insert v (bwSwap ⟨c.black.erase v, c.white⟩).white⟩ : BWPebConfig G) = bwSwap c := by
        ext x <;> simp [bwSwap, Finset.insert_erase hv]
      rw [← heq]; exact hst
    · left; ext x <;> simp [bwSwap, Finset.erase_eq_of_notMem hv]
  | placeWhite v =>
    by_cases hv : v ∈ c.white
    · left; ext x <;> simp [bwSwap, Finset.insert_eq_of_mem hv]
    · right
      have hst := BWPebStep.removeBlack (c := bwSwap ⟨c.black, insert v c.white⟩) v
      have heq : (⟨(bwSwap ⟨c.black, insert v c.white⟩).black.erase v,
          (bwSwap ⟨c.black, insert v c.white⟩).white⟩ : BWPebConfig G) = bwSwap c := by
        ext x <;> simp [bwSwap, Finset.erase_insert hv]
      rw [← heq]; exact hst
  | removeWhite v hp =>
    by_cases hv : v ∈ c.white
    · right
      have hpar : (bwSwap ⟨c.black, c.white.erase v⟩).ParentsPebbled v := by
        intro u w hpuw
        obtain ⟨hu, hw⟩ := hp u w hpuw
        obtain ⟨huv, hwv⟩ := G.acyclic v u w hpuw
        have hune : u ≠ v := fun heq => Nat.lt_irrefl v.val (heq ▸ huv)
        have hwne : w ≠ v := fun heq => Nat.lt_irrefl v.val (heq ▸ hwv)
        simp only [BWPebConfig.pebbles, bwSwap, Finset.mem_union, Finset.mem_erase] at hu hw ⊢
        exact ⟨by rcases hu with h | h; exact Or.inr h; exact Or.inl ⟨hune, h⟩,
          by rcases hw with h | h; exact Or.inr h; exact Or.inl ⟨hwne, h⟩⟩
      have hst := BWPebStep.placeBlack v hpar
      have heq : (⟨insert v (bwSwap ⟨c.black, c.white.erase v⟩).black,
          (bwSwap ⟨c.black, c.white.erase v⟩).white⟩ : BWPebConfig G) = bwSwap c := by
        ext x <;> simp [bwSwap, Finset.insert_erase hv]
      rw [← heq]; exact hst
    · left; ext x <;> simp [bwSwap, Finset.erase_eq_of_notMem hv]

private theorem bwStep_insert_sink_black {G : PebDAG} {c c' : BWPebConfig G}
    (hstep : BWPebStutterStep G c c') :
    BWPebStutterStep G ⟨insert G.sink c.black, c.white⟩ ⟨insert G.sink c'.black, c'.white⟩ := by
  rcases hstep with rfl | hst
  · exact Or.inl rfl
  · cases hst with
    | placeBlack v hp =>
      right
      have hp' : (⟨insert G.sink c.black, c.white⟩ : BWPebConfig G).ParentsPebbled v := by
        intro u w hpuw
        obtain ⟨hu, hw⟩ := hp u w hpuw
        have hsub : c.pebbles ⊆ (⟨insert G.sink c.black, c.white⟩ : BWPebConfig G).pebbles := by
          intro x hx
          simp only [BWPebConfig.pebbles, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
        exact ⟨hsub hu, hsub hw⟩
      have h1 := BWPebStep.placeBlack v hp'
      have heq : insert v (insert G.sink c.black) = insert G.sink (insert v c.black) :=
        Finset.insert_comm v G.sink c.black
      simpa only [heq] using h1
    | removeBlack v =>
      by_cases hvs : v = G.sink
      · subst hvs
        left
        ext x <;> simp only [Finset.mem_insert, Finset.mem_erase]
        tauto
      · right
        have h1 := BWPebStep.removeBlack (c := ⟨insert G.sink c.black, c.white⟩) v
        have heq : (insert G.sink c.black).erase v = insert G.sink (c.black.erase v) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxv, rfl | hx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxv, hx⟩
          · rintro (rfl | ⟨hxv, hx⟩)
            · exact ⟨Ne.symm hvs, Or.inl rfl⟩
            · exact ⟨hxv, Or.inr hx⟩
        simpa only [heq] using h1
    | placeWhite v =>
      exact Or.inr (BWPebStep.placeWhite v)
    | removeWhite v hp =>
      right
      have hp' : (⟨insert G.sink c.black, c.white⟩ : BWPebConfig G).ParentsPebbled v := by
        intro u w hpuw
        obtain ⟨hu, hw⟩ := hp u w hpuw
        have hsub : c.pebbles ⊆ (⟨insert G.sink c.black, c.white⟩ : BWPebConfig G).pebbles := by
          intro x hx
          simp only [BWPebConfig.pebbles, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
        exact ⟨hsub hu, hsub hw⟩
      exact BWPebStep.removeWhite v hp'

private theorem bwPebTrace_card_le_peak {G : PebDAG} (tr : BWPebTrace G)
    (i : Nat) (hi : i < tr.cfgs.length) : (tr.cfgs[i]'hi).card ≤ tr.peak := by
  unfold BWPebTrace.peak
  have hfold : ∀ (l : List (BWPebConfig G)) (acc : Nat),
      acc ≤ l.foldl (fun a x => max a x.card) acc ∧
      ∀ x ∈ l, x.card ≤ l.foldl (fun a y => max a y.card) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_rfl, fun _ h => by cases h⟩
    | cons y ys ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (max acc y.card)
      refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact le_trans (le_max_right _ _) h1
      · exact h2 x hxs
  exact (hfold tr.cfgs 0).2 _ (List.getElem_mem hi)

/-- **Klawe's Pyramid Black–White Pebbling Lower Bound (`bwPeb_pyramid_lower_bound`):**
for every pyramid height `h ≥ 1` and every complete black–white pebbling trace
`tr : BWPebTrace (pyrPebDAG h hh)`, `h ≤ 6 * tr.peak + 7`, and hence
`h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7` (`Ω(h) = Ω(√N)`). -/
theorem bwPeb_pyramid_trace_lb (h : Nat) (hh : 1 ≤ h) (tr : BWPebTrace (pyrPebDAG h hh)) :
    h ≤ 6 * tr.peak + 7 := by
  let G := pyrPebDAG h hh
  have hne : 0 < tr.cfgs.length := tr.hnonempty
  -- First orient the trace so that `G.sink` appears in `.black` at some index `tStar`.
  have horient : ∃ (seq : List (BWPebConfig G)) (hseq_ne : 0 < seq.length),
      seq[0]'hseq_ne = ⟨∅, ∅⟩ ∧
      seq[seq.length - 1]'(Nat.sub_lt hseq_ne Nat.zero_lt_one) = ⟨∅, ∅⟩ ∧
      (∀ (i : Nat) (hi : i + 1 < seq.length),
        BWPebStutterStep G (seq[i]'(Nat.lt_of_succ_lt hi)) (seq[i + 1]'hi)) ∧
      (∀ (i : Nat) (hi : i < seq.length), (seq[i]'hi).card ≤ tr.peak) ∧
      ∃ (tStar : Nat) (ht : tStar < seq.length), G.sink ∈ (seq[tStar]'ht).black := by
    obtain ⟨t0, ht0, hsink0⟩ := tr.hsink
    rcases Finset.mem_union.mp hsink0 with hblk | hwht
    · exact ⟨tr.cfgs, hne, tr.hstart, tr.hend,
        fun i hi => Or.inr (tr.hsteps i hi),
        fun i hi => bwPebTrace_card_le_peak tr i hi,
        t0, ht0, hblk⟩
    · let revSeq : List (BWPebConfig G) := (tr.cfgs.reverse).map bwSwap
      have hlen : revSeq.length = tr.cfgs.length := by simp [revSeq]
      have hrne : 0 < revSeq.length := hlen ▸ hne
      have hget : ∀ (i : Nat) (hi : i < revSeq.length),
          revSeq[i]'hi = bwSwap (tr.cfgs[tr.cfgs.length - 1 - i]'(by omega)) := by
        intro i hi
        simp only [revSeq, List.getElem_map, List.getElem_reverse]
      refine ⟨revSeq, hrne, ?_, ?_, ?_, ?_, tr.cfgs.length - 1 - t0, by omega, ?_⟩
      · rw [hget 0 hrne]
        have hidx : tr.cfgs.length - 1 - 0 = tr.cfgs.length - 1 := by omega
        simp only [hidx, tr.hend, bwSwap]
      · rw [hget (revSeq.length - 1) (Nat.sub_lt hrne Nat.zero_lt_one)]
        have hidx : tr.cfgs.length - 1 - (revSeq.length - 1) = 0 := by omega
        simp only [hidx, tr.hstart, bwSwap]
      · intro i hi
        rw [hget i (Nat.lt_of_succ_lt hi), hget (i + 1) hi]
        have hstep := tr.hsteps (tr.cfgs.length - 1 - (i + 1)) (by omega)
        have hidx : tr.cfgs.length - 1 - (i + 1) + 1 = tr.cfgs.length - 1 - i := by omega
        simp only [hidx] at hstep
        exact bwStep_rev_swap hstep
      · intro i hi
        rw [hget i hi, bwSwap_card]
        exact bwPebTrace_card_le_peak tr _ (by omega)
      · rw [hget (tr.cfgs.length - 1 - t0) (by omega)]
        have hidx : tr.cfgs.length - 1 - (tr.cfgs.length - 1 - t0) = t0 := by omega
        simpa only [hidx, bwSwap] using hwht
  obtain ⟨seq, hseq_ne, hstart, hend, hsteps, hcards, tStar, htStar, hsink_blk⟩ := horient
  -- Freeze `G.sink` in `.black` from `tStar` onward.
  let cf : Nat → BWPebConfig G := fun t =>
    if ht : t < seq.length then
      if t < tStar then seq[t]'ht else ⟨insert G.sink (seq[t]'ht).black, (seq[t]'ht).white⟩
    else ⟨{G.sink}, ∅⟩
  have hcf_card : ∀ t, t < seq.length → (cf t).card ≤ tr.peak + 1 := by
    intro t ht
    simp only [cf, ht, ↓reduceDIte]
    split_ifs
    · exact Nat.le_succ_of_le (hcards t ht)
    · have h1 := hcards t ht
      have hsub : (⟨insert G.sink (seq[t]'ht).black, (seq[t]'ht).white⟩ : BWPebConfig G).pebbles ⊆
          insert G.sink (seq[t]'ht).pebbles := by
        intro x hx
        simp only [BWPebConfig.pebbles, Finset.mem_union, Finset.mem_insert] at hx ⊢; tauto
      have h2 := Finset.card_le_card hsub
      have h3 := Finset.card_insert_le G.sink (seq[t]'ht).pebbles
      unfold BWPebConfig.card at h1 ⊢
      omega
  have hcf_step : ∀ t, t + 1 < seq.length → BWPebStutterStep G (cf t) (cf (t + 1)) := by
    intro t ht
    have ht0 : t < seq.length := Nat.lt_of_succ_lt ht
    simp only [cf, ht0, ht, ↓reduceDIte]
    by_cases h1 : t + 1 < tStar
    · have h1' : t < tStar := by omega
      simp only [h1, h1', ↓reduceIte]; exact hsteps t ht
    · by_cases h2 : t < tStar
      · have heq : t + 1 = tStar := by omega
        simp only [h1, h2, ↓reduceIte]
        have hfix : (⟨insert G.sink (seq[t + 1]'ht).black, (seq[t + 1]'ht).white⟩ : BWPebConfig G) =
            seq[t + 1]'ht := by
          have hs : G.sink ∈ (seq[t + 1]'ht).black := by simpa only [heq] using hsink_blk
          ext x <;> simp [Finset.insert_eq_of_mem hs]
        rw [hfix]
        exact hsteps t ht
      · simp only [h1, h2, ↓reduceIte]
        exact bwStep_insert_sink_black (hsteps t ht)
  have hcf_zero : cf 0 = ⟨∅, ∅⟩ := by
    simp only [cf, hseq_ne, ↓reduceDIte]
    by_cases h0 : 0 < tStar
    · simp only [h0, ↓reduceIte]; exact hstart
    · have ht0 : tStar = 0 := by omega
      subst ht0
      rw [hstart] at hsink_blk
      cases hsink_blk
  have hcf_end : cf (seq.length - 1) = ⟨{G.sink}, ∅⟩ := by
    have hlt : seq.length - 1 < seq.length := Nat.sub_lt hseq_ne Nat.zero_lt_one
    have hnot : ¬ (seq.length - 1 < tStar) := by omega
    simp only [cf, hlt, hnot, ↓reduceDIte, ↓reduceIte, hend]
    ext x <;> simp
  have hpot_le : ∀ t, t < seq.length →
      pyrPot h hh (cf t).white (cf t).black ≤ 6 * (tr.peak + 1) + 3 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [hcf_zero]
      have h0 : pyrPot h hh ∅ ∅ ≤ 0 := by
        have hhide : PyrHides h hh ∅ ∅ ∅ := Finset.empty_subset _
        exact le_trans (pyrPot_le_of_hides h hh hhide) (by rw [klaweMeasure_empty])
      exact le_trans h0 (Nat.zero_le _)
    | succ t ih =>
      intro ht
      have iht := ih (Nat.lt_of_succ_lt ht)
      rcases hcf_step t ht with heq | hst
      · rw [← heq]; exact iht
      · have hstep_le := pyrPot_step_le h hh (hcf_card t (Nat.lt_of_succ_lt ht)) hst
        omega
  have hfin := hpot_le (seq.length - 1) (Nat.sub_lt hseq_ne Nat.zero_lt_one)
  rw [hcf_end] at hfin
  dsimp only at hfin
  have hapex : h + 2 ≤ pyrPot h hh ∅ {G.sink} := apex_pyrPot_ge h hh
  have hcomb : h + 2 ≤ 6 * (tr.peak + 1) + 3 := le_trans hapex hfin
  omega

/-- **Klawe's Pyramid `bwPebCost` Lower Bound (`bwPeb_pyramid_lower_bound`):**
for every height `h ≥ 1`, `h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7`. -/
theorem bwPeb_pyramid_lower_bound (h : Nat) (hh : 1 ≤ h) :
    h ≤ 6 * bwPebCost (pyrPebDAG h hh) + 7 := by
  have hne : ({ s : Nat | ∃ tr : BWPebTrace (pyrPebDAG h hh), tr.peak ≤ s }).Nonempty := by
    obtain ⟨π, _⟩ := pebXorCNF_linear_length_const_width (pyrPebDAG h hh)
    obtain ⟨⟨tr, htr⟩, _⟩ := pebXorCNF_clauseSpace_to_bwPebble π
    exact ⟨π.clauseSpace + 3, tr, htr⟩
  obtain ⟨tr, htr⟩ := Nat.sInf_mem hne
  have hlb := bwPeb_pyramid_trace_lb h hh tr
  change tr.peak ≤ bwPebCost (pyrPebDAG h hh) at htr
  omega

/-! ## Section 2: Pyramid `Ω(√N)` & Tree `Ω(log N)` Separations + Atserias–Dalmau Non-Reversibility -/

/-- Exact quadratic vertex count bound for `pyrPebDAG h hh`: `h ^ 2 ≤ 2 * (pyrPebDAG h hh).numVerts`
and `(pyrPebDAG h hh).numVerts ≤ h ^ 2` for every `h ≥ 1`. -/
theorem pyrPebDAG_numVerts_theta_sq (h : Nat) (hh : 1 ≤ h) :
    h ^ 2 ≤ 2 * (pyrPebDAG h hh).numVerts ∧ (pyrPebDAG h hh).numVerts ≤ h ^ 2 := by
  change h ^ 2 ≤ 2 * tri h ∧ tri h ≤ h ^ 2
  have h2tri : ∀ n, 2 * tri n = n * (n + 1) := by
    intro n
    induction n with
    | zero => simp [tri]
    | succ k ih => rw [tri_succ]; nlinarith
  have h := h2tri h
  constructor <;> nlinarith

/-- **Nordström / Ben-Sasson–Nordström Pyramid `Ω(√N)` Clause-Space Separation (`ResConfigProof`):**
for every pyramid height `h ≥ 1` (`N = tri h = Θ(h²)` vertices, `2 * N` variables):
1. `pebXorCNF (pyrPebDAG h hh)` is an unsatisfiable `6`-CNF (`cnfWidth ≤ 6`),
2. it admits a linear-length, constant-width `ResConfigProof` (`length ≤ 26 * N + 5`,
   `maxWidth ≤ 6`) and linear-size `DAGResProof` (`size ≤ 26 * N + 6`, `width ≤ 6`),
3. yet EVERY `π : ResConfigProof (pebXorCNF (pyrPebDAG h hh))` requires clause space `Ω(h) = Ω(√N)`:
   `h ≤ 6 * π.clauseSpace + 25` (so `N ≤ (6 * π.clauseSpace + 25) ^ 2`). -/
theorem pebXorCNF_pyramid_space_vs_width_and_length (h : Nat) (hh : 1 ≤ h) :
    CNF.Unsatisfiable (pebXorCNF (pyrPebDAG h hh)) ∧
    cnfWidth (pebXorCNF (pyrPebDAG h hh)) ≤ 6 ∧
    (∃ π₀ : ResConfigProof (pebXorCNF (pyrPebDAG h hh)),
      π₀.length ≤ 26 * tri h + 5 ∧ π₀.maxWidth ≤ 6) ∧
    (∃ π_dag : DAGResProof (pebXorCNF (pyrPebDAG h hh)),
      π_dag.size ≤ 26 * tri h + 6 ∧ π_dag.width ≤ 6) ∧
    (∀ π : ResConfigProof (pebXorCNF (pyrPebDAG h hh)),
      h ≤ 6 * π.clauseSpace + 25 ∧ tri h ≤ (6 * π.clauseSpace + 25) ^ 2) := by
  obtain ⟨π₀, hlen0, hwid0⟩ := pebXorCNF_linear_length_const_width (pyrPebDAG h hh)
  have hdag := resConfig_to_dagRes_spec π₀
  have hlen0' : π₀.length ≤ 26 * tri h + 5 := hlen0
  have hdag_sz : (resConfig_to_dagRes π₀).size ≤ 26 * tri h + 6 :=
    le_trans hdag.1 (Nat.add_le_add_right hlen0' 1)
  refine ⟨pebXorCNF_unsat _, cnfWidth_pebXorCNF_le_6 _, ⟨π₀, hlen0', hwid0⟩,
    ⟨resConfig_to_dagRes π₀, hdag_sz, le_trans hdag.2 hwid0⟩, fun π => ?_⟩
  have hbw := (pebXorCNF_clauseSpace_to_bwPebble π).2
  have hlb := bwPeb_pyramid_lower_bound h hh
  have hsq := (pyrPebDAG_numVerts_theta_sq h hh).2
  have hh_le : h ≤ 6 * π.clauseSpace + 25 := by omega
  refine ⟨hh_le, le_trans hsq ?_⟩
  exact Nat.pow_le_pow_left hh_le 2

/-- **`ResSpaceProof` Pyramid `Ω(√N)` Clause-Space Lower Bound:**
every `π : ResSpaceProof (pebXorCNF (pyrPebDAG h hh))` satisfies `h ≤ 6 * resClauseSpace π + 25`
and `tri h ≤ (6 * resClauseSpace π + 25) ^ 2`. -/
theorem pebXorCNF_pyramid_resSpace_clauseSpace_lb (h : Nat) (hh : 1 ≤ h)
    (π : ResSpaceProof (pebXorCNF (pyrPebDAG h hh))) :
    h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2 := by
  have hpres := resSpace_to_resConfig_preserves π
  have hcfg := (pebXorCNF_pyramid_space_vs_width_and_length h hh).2.2.2.2 (resSpace_to_resConfig π)
  have hh_le : h ≤ 6 * resClauseSpace π + 25 := by omega
  exact ⟨hh_le, le_trans (pyrPebDAG_numVerts_theta_sq h hh).2 (Nat.pow_le_pow_left hh_le 2)⟩

/-- **Complete Binary Tree `Ω(log N)` Clause-Space Separation via the General BW-Pebbling Engine:**
for every binary tree height `h ≥ 2` (`N = 2^h - 1` vertices):
1. `pebXorCNF (treePebDAG h hh)` has `cnfWidth ≤ 6`, linear `ResConfigProof` length
   `≤ 26 * (2^h - 1) + 5`, and width `≤ 6`,
2. yet EVERY `π : ResConfigProof (pebXorCNF (treePebDAG h hh))` satisfies
   `h / 2 ≤ π.clauseSpace + 1` (and every `ResSpaceProof` satisfies `h / 2 ≤ resClauseSpace π + 1`),
   proved directly by combining `pebXorCNF_clauseSpace_to_bwPebble` with `bwPeb_tree_lower_bound`. -/
theorem pebXorCNF_tree_space_vs_width_via_bwPeb (h : Nat) (hh : 1 ≤ h) (hh2 : 2 ≤ h) :
    CNF.Unsatisfiable (pebXorCNF (treePebDAG h hh)) ∧
    cnfWidth (pebXorCNF (treePebDAG h hh)) ≤ 6 ∧
    (∃ π₀ : ResConfigProof (pebXorCNF (treePebDAG h hh)),
      π₀.length ≤ 26 * (2 ^ h - 1) + 5 ∧ π₀.maxWidth ≤ 6) ∧
    (∀ π : ResConfigProof (pebXorCNF (treePebDAG h hh)), h / 2 ≤ π.clauseSpace + 1) ∧
    (∀ π : ResSpaceProof (pebXorCNF (treePebDAG h hh)), h / 2 ≤ resClauseSpace π + 1) := by
  refine ⟨pebXorCNF_unsat _, cnfWidth_pebXorCNF_le_6 _,
    pebXorCNF_linear_length_const_width (treePebDAG h hh), ?_, ?_⟩
  · intro π
    have h1 := (pebXorCNF_clauseSpace_to_bwPebble π).2
    have h2 := bwPeb_tree_lower_bound h hh hh2
    omega
  · intro π
    have h1 := (pebXorCNF_resSpace_clauseSpace_to_bwPebble π).2
    have h2 := bwPeb_tree_lower_bound h hh hh2
    omega

/-- **Strict Non-Reversibility of Atserias–Dalmau (`atserias_dalmau_not_reversible`):**
while Atserias–Dalmau proves `w - k ≤ resClauseSpace π` universally for every CNF of width `≤ k`,
the converse fails polynomially (`Ω(√N)` vs `O(1)`):
1. **Universal Atserias–Dalmau Direction:** for every `cnf`, `cnfWidth cnf ≤ k` and
   `∀ π_dag, w ≤ π_dag.width` implies `w - k ≤ resClauseSpace π` for every `ResSpaceProof cnf`.
2. **Explicit `Ω(√N)` Space-vs-Width & Space-vs-Length Counterexample Family:** for every `h ≥ 1`,
   `pebXorCNF (pyrPebDAG h hh)` (`N = tri h = Θ(h²)` vertices) has `cnfWidth ≤ 6`, `DAGRes` width
   `≤ 6`, and linear `DAGRes` size `≤ 26 * N + 6`, yet every `ResSpaceProof` requires
   `h ≤ 6 * resClauseSpace π + 25` (`Ω(√N)` clause space).
3. **Explicit `4`-CNF `OR₂` Family:** for every `h ≥ 1`, `pebOR2CNF (pyrPebDAG h hh)` is an
   unsatisfiable `4`-CNF (`cnfWidth ≤ 4`) with `DAGRes` width `≤ 4` and linear size `≤ 10 * N + 5`.
4. **Arbitrary Gap:** for every target space `S`, there exists an explicit unsatisfiable `6`-CNF
   with a `DAGResProof` of width `≤ 6` and linear size `≤ 26 * N + 6` whose EVERY `ResSpaceProof`
   has `S < resClauseSpace π`. -/
theorem atserias_dalmau_not_reversible :
    (∀ {n : Nat} {cnf : CNF n} (k w : Nat),
      cnfWidth cnf ≤ k → (∀ π_dag : DAGResProof cnf, w ≤ π_dag.width) →
      ∀ π : ResSpaceProof cnf, w - k ≤ resClauseSpace π) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      cnfWidth (pebXorCNF (pyrPebDAG h hh)) ≤ 6 ∧
      (∃ π_dag : DAGResProof (pebXorCNF (pyrPebDAG h hh)),
        π_dag.size ≤ 26 * tri h + 6 ∧ π_dag.width ≤ 6) ∧
      (∀ π : ResSpaceProof (pebXorCNF (pyrPebDAG h hh)),
        h ≤ 6 * resClauseSpace π + 25 ∧ tri h ≤ (6 * resClauseSpace π + 25) ^ 2)) ∧
    (∀ (h : Nat) (hh : 1 ≤ h),
      CNF.Unsatisfiable (pebOR2CNF (pyrPebDAG h hh)) ∧
      cnfWidth (pebOR2CNF (pyrPebDAG h hh)) ≤ 4 ∧
      (∃ π_dag : DAGResProof (pebOR2CNF (pyrPebDAG h hh)),
        π_dag.size ≤ 10 * tri h + 5 ∧ π_dag.width ≤ 4)) ∧
    (∀ S : Nat, ∃ (n : Nat) (cnf : CNF n),
      CNF.Unsatisfiable cnf ∧ cnfWidth cnf ≤ 6 ∧
      (∃ π_dag : DAGResProof cnf, π_dag.width ≤ 6) ∧
      (∀ π : ResSpaceProof cnf, S < resClauseSpace π)) := by
  refine ⟨fun k w hk hw π => resClauseSpace_ge_width_minus_cnfWidth k w hk hw π, ?_, ?_, ?_⟩
  · intro h hh
    have hp := pebXorCNF_pyramid_space_vs_width_and_length h hh
    exact ⟨hp.2.1, hp.2.2.2.1, fun π => pebXorCNF_pyramid_resSpace_clauseSpace_lb h hh π⟩
  · intro h hh
    exact ⟨pebOR2CNF_unsat _, cnfWidth_pebOR2CNF_le_4 _,
      pebOR2CNF_dagRes_linear_const_width (pyrPebDAG h hh)⟩
  · intro S
    let h := 6 * S + 26
    have hh : 1 ≤ h := by omega
    have hp := pebXorCNF_pyramid_space_vs_width_and_length h hh
    obtain ⟨π_dag, _, hwid⟩ := hp.2.2.2.1
    refine ⟨2 * tri h, pebXorCNF (pyrPebDAG h hh), hp.1, hp.2.1, ⟨π_dag, hwid⟩, fun π => ?_⟩
    have hlb : h ≤ 6 * resClauseSpace π + 25 :=
      (pebXorCNF_pyramid_resSpace_clauseSpace_lb h hh π).1
    dsimp only [h] at hlb
    omega

/-! ## Section 3: Contrast with Unsubstituted `pebCNF G` (`clauseSpace ≤ 3` on EVERY DAG) -/

private theorem cfgResClauseSpace_le_length {n : Nat} (cfg : List (Clause n)) :
    cfgResClauseSpace cfg ≤ cfg.length := by
  unfold cfgResClauseSpace
  exact le_trans (List.toFinset_card_le _) (by simp)

private theorem mem_pebCNF_vertex {G : PebDAG} (v : Fin G.numVerts) :
    pebVertexClause G v ∈ pebCNF G := by
  unfold pebCNF
  exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

private theorem mem_pebCNF_sink (G : PebDAG) : pebSinkClause G ∈ pebCNF G := by
  unfold pebCNF
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Top-down single-frontier step eliminating all literals at indices `< k` from a single
all-negative clause `c` on `pebCNF G`, using at most `3` clauses of blackboard space. -/
private theorem pebCNF_shrink_frontier (G : PebDAG) :
    ∀ (k : Nat), k ≤ G.numVerts →
      ∀ (c : Clause G.numVerts),
        (∀ lt ∈ c, lt.sign = false ∧ lt.var.val < k) →
        ∃ ss : List (ResConfigStep G.numVerts),
          ss.length ≤ 3 * k ∧
          resConfigValid (pebCNF G) [c] ss = true ∧
          resConfigTraceClauseSpace [c] ss ≤ 3 ∧
          resConfigRun [c] ss = [[]] := by
  intro k
  induction k with
  | zero =>
    intro _ c hc
    have hc_nil : c = [] := by
      cases c with
      | nil => rfl
      | cons lt _ => exfalso; have := (hc lt (List.mem_cons_self ..)).2; omega
    subst hc_nil
    refine ⟨[], Nat.zero_le _, rfl, ?_, rfl⟩
    simp only [resConfigTraceClauseSpace, resConfigTrace, List.foldl]
    have h1 := cfgResClauseSpace_le_length ([[]] : List (Clause G.numVerts))
    simp only [List.length_singleton] at h1
    omega
  | succ k ih =>
    intro hkle c hc
    let v : Fin G.numVerts := ⟨k, Nat.lt_of_succ_le hkle⟩
    by_cases hmem : (⟨v, false⟩ : Lit G.numVerts) ∈ c
    · let vc := pebVertexClause G v
      let c' := exactResolvent vc c v
      have hv_pos : (⟨v, true⟩ : Lit G.numVerts) ∈ vc := by
        unfold vc pebVertexClause
        cases G.parents v <;> simp
      have hc'_lt : ∀ lt ∈ c', lt.sign = false ∧ lt.var.val < k := by
        intro lt hlt
        rcases (mem_exactResolvent vc c v lt).mp hlt with ⟨hvc, hne⟩ | ⟨hc_m, hne⟩
        · unfold vc pebVertexClause at hvc
          cases hpar : G.parents v with
          | none =>
            rw [hpar] at hvc
            simp only [List.mem_singleton] at hvc
            exact absurd hvc hne
          | some uw =>
            rw [hpar] at hvc
            obtain ⟨hu, hw⟩ := G.acyclic v uw.1 uw.2 hpar
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvc
            rcases hvc with rfl | rfl | rfl
            · exact ⟨rfl, hu⟩
            · exact ⟨rfl, hw⟩
            · exact absurd rfl hne
        · obtain ⟨hpol, hval⟩ := hc lt hc_m
          refine ⟨hpol, ?_⟩
          by_contra hge
          have heq_val : lt.var.val = k := by omega
          have heq_var : lt.var = v := Fin.ext heq_val
          have heq_lt : lt = ⟨v, false⟩ := by
            cases lt; simp only at hpol heq_var; subst hpol; subst heq_var; rfl
          exact hne heq_lt
      obtain ⟨ss2, hlen2, hval2, hsp2, hrun2⟩ := ih (Nat.le_of_lt hkle) c' hc'_lt
      let ss1 : List (ResConfigStep G.numVerts) := [.download vc, .resolve v 1 0, .erase [2]]
      have hrun1 : resConfigRun [c] ss1 = [c'] := by
        simp [ss1, resConfigRun, ResConfigStep.next, c']
      have hval1 : resConfigValid (pebCNF G) [c] ss1 = true := by
        simp only [ss1, resConfigValid, ResConfigStep.isValid, ResConfigStep.next,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
        refine ⟨mem_pebCNF_vertex v, ?_, ?_, trivial⟩
        · simp [hv_pos, hmem]
        · exact ⟨List.nodup_singleton _, fun x hx => by
            simp only [List.mem_singleton] at hx; subst hx; simp⟩
      have hsp1 : resConfigTraceClauseSpace [c] ss1 ≤ 3 := by
        apply resConfigTraceClauseSpace_le
        intro cfg hcfg
        simp only [ss1, resConfigTrace, ResConfigStep.next, List.mem_cons, List.not_mem_nil,
          or_false] at hcfg
        rcases hcfg with rfl | rfl | rfl | rfl <;>
          exact le_trans (cfgResClauseSpace_le_length _) (by simp)
      refine ⟨ss1 ++ ss2,
        by simp only [ss1, List.length_append, List.length_cons, List.length_nil]; omega,
        ?_, ?_, ?_⟩
      · rw [resConfigValid_append, hrun1]; simp [hval1, hval2]
      · exact resConfigTraceClauseSpace_append_le [c] ss1 ss2 hsp1 (hrun1 ▸ hsp2)
      · rw [resConfigRun_append, hrun1, hrun2]
    · have hc_lt : ∀ lt ∈ c, lt.sign = false ∧ lt.var.val < k := by
        intro lt hlt
        obtain ⟨hpol, hval⟩ := hc lt hlt
        refine ⟨hpol, ?_⟩
        by_contra hge
        have heq_val : lt.var.val = k := by omega
        have heq_var : lt.var = v := Fin.ext heq_val
        have heq_lt : lt = ⟨v, false⟩ := by
          cases lt; simp only at hpol heq_var; subst hpol; subst heq_var; rfl
        exact hmem (heq_lt ▸ hlt)
      obtain ⟨ss, hlen, hval, hsp, hrun⟩ := ih (Nat.le_of_lt hkle) c hc_lt
      exact ⟨ss, by omega, hval, hsp, hrun⟩

/-- **Constant Clause Space for Unsubstituted `pebCNF G` (`pebCNF_const_clauseSpace`):**
for EVERY fan-in-`2` DAG `G : PebDAG` (including arbitrarily tall pyramids and complete binary
trees!), the unsubstituted pebbling formula `pebCNF G` admits:
1. a weakening-free `ResConfigProof (pebCNF G)` with `π.clauseSpace ≤ 3` and
   `π.length ≤ 3 * G.numVerts + 1`, and
2. a `ResSpaceProof (pebCNF G)` with `resClauseSpace π' ≤ 3` and
   `π'.steps.length ≤ 3 * G.numVerts + 1`.

This proves why `2`-copy substitution (`pebXorCNF` / `pebOR2CNF`) is strictly necessary for
super-constant Resolution clause-space lower bounds on pebbling DAGs. -/
theorem pebCNF_const_clauseSpace (G : PebDAG) :
    (∃ π : ResConfigProof (pebCNF G), π.clauseSpace ≤ 3 ∧ π.length ≤ 3 * G.numVerts + 1) ∧
    (∃ π' : ResSpaceProof (pebCNF G), resClauseSpace π' ≤ 3 ∧
      π'.steps.length ≤ 3 * G.numVerts + 1) := by
  have hsink_lt : ∀ lt ∈ pebSinkClause G, lt.sign = false ∧ lt.var.val < G.numVerts := by
    intro lt hlt
    simp only [pebSinkClause, List.mem_singleton] at hlt
    subst hlt
    exact ⟨rfl, G.sink.isLt⟩
  obtain ⟨ss, hlen, hval, hsp, hrun⟩ :=
    pebCNF_shrink_frontier G G.numVerts le_rfl (pebSinkClause G) hsink_lt
  let steps : List (ResConfigStep G.numVerts) := .download (pebSinkClause G) :: ss
  let π : ResConfigProof (pebCNF G) := {
    steps := steps
    valid := by
      simp only [steps, resConfigValid, ResConfigStep.isValid, ResConfigStep.next,
        Bool.and_eq_true, decide_eq_true_eq, List.nil_append]
      exact ⟨mem_pebCNF_sink G, hval⟩
    derives_nil := by
      simp only [steps, resConfigRun, ResConfigStep.next, List.nil_append, hrun]
      exact List.mem_singleton_self []
  }
  have hπ_sp : π.clauseSpace ≤ 3 := by
    unfold ResConfigProof.clauseSpace
    have hsteps_eq : π.steps = [.download (pebSinkClause G)] ++ ss := rfl
    rw [hsteps_eq]
    apply resConfigTraceClauseSpace_append_le [] [.download (pebSinkClause G)] ss
    · apply resConfigTraceClauseSpace_le
      intro cfg hcfg
      simp only [resConfigTrace, ResConfigStep.next, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hcfg
      rcases hcfg with rfl | rfl <;> exact le_trans (cfgResClauseSpace_le_length _) (by simp)
    · simpa [resConfigRun, ResConfigStep.next] using hsp
  have hπ_len : π.length ≤ 3 * G.numVerts + 1 := by
    simp only [ResConfigProof.length, π, steps, List.length_cons]
    omega
  have hpres := resConfig_toResSpace_preserves π
  have hπ_steps : π.steps.length ≤ 3 * G.numVerts + 1 := hπ_len
  exact ⟨⟨π, hπ_sp, hπ_len⟩,
    ⟨π.toResSpace, by omega, by omega⟩⟩

end PNP.NordstromSpaceVsWidthSeparation

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.KaibelPP11PartitioningFixingCore
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Repaired `O(pq)` Orbitopal Fixing, Packing Reduction, and Covering Orbitope `NP`-Completeness

This module completes Sections 4.3 and 5 of Volker Kaibel, Matthias Peinhardt, and Marc E. Pfetsch,
*"Orbitopal Fixing"*, *Discrete Optimization* **8**(4):595–610 (2011)
(`doi:10.1016/j.disopt.2011.07.001`; IPCO XII, *LNCS* **4513**, pp. 86–100, 2007,
`doi:10.1007/978-3-540-72792-7_7`; `arXiv:math/0611531v5`), strictly over `ℚ`/`ℤ`/`ℕ`:

1. **Repaired `O(pq)` Orbitopal Fixing & `Theorem 4` (`Section 1`):**
   - Formalizes the computable red/green DAG-memoized algorithm `orbitopalFixMemo` with all three
     Algorithm-1/Theorem-4 repairs: `(1, 1)` initialization (`KaibelPP11-E1`), `I₀⋆` union at
     line 21 (`KaibelPP11-E2`), and checking both `red` and `green` memo flags (`KaibelPP11-E3`).
   - Proves exact soundness, completeness, order-independence across any scan order of `Γ \ {1}`
     (avoiding the refuted `β_i ≤ β'_i` claim `KaibelPP11-P2-1`), and single-visit transition
     bound `≤ |I_{p,q}| = p q - q (q - 1) / 2` (`orbitopalFixMemo_correct`).
2. **`Corollary 1`: Packing Orbitope Reduction (`Section 2`):**
   - Exhibits the exact projection/lifting bijection `packing_part_vertex_bijection` between
     `IsPackingMatrix p q` and `IsPartitioningMatrix (p + 1) (q + 1)` and derives
     `packingOrbitope_fix_via_part` reducing `FixFace (PackingOrbitope p q) F` to `O^{=}_{p+1,q+1}`.
3. **Full-Grid Covering Orbitope & `Theorem 5` `NP`-Completeness (`Section 3`):**
   - Defines `IsCoveringMatrix` and `CoveringOrbitope` on full `Fin p × Fin q` (`KaibelPP11-P2-2`),
     including `q > p` and above-diagonal `1` entries.
   - Proves the `2^{i-1}` per-row alibi bound (`coveringMatrix_row_alibi_card_le`), total alibi
     bound `≤ 2^κ - 1`, and exact polynomial-time `VertexCover(G, k) ↔ CoveringOrbitopeFixing`
     reduction (`coveringOrbitope_vc_reduction_iff`) using strictly increasing columns and binary
     block codes (`KaibelPP11-E4`, including the `k = 0` boundary guard).
4. **Published Errata Refutations (`Section 4`):**
   - Machine-checked counterexamples refuting `KaibelPP11-E1` (`p = 2, q = 2`), `KaibelPP11-E2`
     (`p = 4, q = 3`), `KaibelPP11-P2-1` (`p = 4, q = 3, I₀ = {(3, 3)}`), and `KaibelPP11-E3`
     (`6x` revisit blowup on `p = 25, q = 13` and parametric `Ω(q · p)` blowup).
-/

set_option autoImplicit false

open scoped BigOperators
open PNP.FaenzaK08OrbitopeDigraphCore
open PNP.KaibelPP11FixingGeometryCore
open PNP.KaibelPP11PartitioningFixingCore

namespace PNP.KaibelPP11AlgAndCoveringNPTheorem

/-! ## Section 1: Repaired `O(pq)` Orbitopal Fixing (`orbitopalFixMemo`) and Theorem 4 -/

section RepairedAlgorithm1

/-- Three-color memoization state used in Theorem 4 (`red` = positive Step 20 test reached,
`green` = row `p` reached without positive Step 20 test, `white` = unvisited). -/
inductive MemoColor
  | white
  | red
  | green
  deriving DecidableEq, Repr

/-- Mutable state threaded through the Phase-2 memoized DAG sweep: cell colors and the number of
`white -> {red, green}` transition steps performed. -/
structure MemoState (p q : ℕ) where
  color : Idx p q → MemoColor
  steps : ℕ

/-- Initial blank memoization state with every cell `white` and `0` transitions. -/
def MemoState.init (p q : ℕ) : MemoState p q :=
  ⟨fun _ => MemoColor.white, 0⟩

/-- Single deterministic row-advance rule for `β` from row `i` column `j` to row `i + 1`:
advances to `j + 1` iff `j < q(i + 1)` and `(i + 1, j + 1) ∉ I₀`. -/
def nextCol (p q : ℕ) (I₀ : Finset (Idx p q)) (i j : ℕ) : ℕ :=
  if j = qBound q (i + 1) ∨ idxMem p q I₀ (i + 1) (j + 1) then j else j + 1

/-- Iterated deterministic column trajectory starting at `(i₀, j₀)` after `d` rows. -/
def iterCol (p q : ℕ) (I₀ : Finset (Idx p q)) (i₀ j₀ : ℕ) : ℕ → ℕ
  | 0 => j₀
  | d + 1 => nextCol p q I₀ (i₀ + d) (iterCol p q I₀ i₀ j₀ d)

/-- Shifting `iterCol` by one step from `(i₀, j₀)` to `(i₀ + 1, nextCol I₀ i₀ j₀)`. -/
theorem iterCol_succ_start (p q : ℕ) (I₀ : Finset (Idx p q)) (i₀ j₀ : ℕ) :
    ∀ t : ℕ, iterCol p q I₀ i₀ j₀ (t + 1) =
      iterCol p q I₀ (i₀ + 1) (nextCol p q I₀ i₀ j₀) t
  | 0 => rfl
  | t + 1 => by
    have ih := iterCol_succ_start p q I₀ i₀ j₀ t
    change nextCol p q I₀ (i₀ + (t + 1)) (iterCol p q I₀ i₀ j₀ (t + 1)) =
      nextCol p q I₀ (i₀ + 1 + t) (iterCol p q I₀ (i₀ + 1) (nextCol p q I₀ i₀ j₀) t)
    rw [ih, show i₀ + (t + 1) = i₀ + 1 + t from by omega]

/-- `nextCol` preserves index bounds `1 ≤ j' ≤ qBound q (i + 1)` and `j' ≤ i + 1`. -/
theorem nextCol_bounds {p q : ℕ} (I₀ : Finset (Idx p q)) {i j : ℕ}
    (hj1 : 1 ≤ j) (hjr : j ≤ i) (hjq : j ≤ q) :
    1 ≤ nextCol p q I₀ i j ∧ nextCol p q I₀ i j ≤ i + 1 ∧
      nextCol p q I₀ i j ≤ qBound q (i + 1) := by
  have hqb : j ≤ qBound q (i + 1) := by unfold qBound; exact le_min (by omega) hjq
  unfold nextCol
  split_ifs with h
  · exact ⟨hj1, by omega, hqb⟩
  · have hlt : j < qBound q (i + 1) := lt_of_le_of_ne hqb (fun heq => h (Or.inl heq))
    have hqb_le : qBound q (i + 1) ≤ i + 1 := Nat.min_le_left _ _
    exact ⟨by omega, by omega, by omega⟩

/-- Iterated `nextCol` preserves index bounds `1 ≤ j' ≤ i + t` and `j' ≤ qBound q (i + t)`. -/
private theorem iterCol_bounds {p q : ℕ} (I₀ : Finset (Idx p q)) {i j : ℕ}
    (h1 : 1 ≤ i) (hj1 : 1 ≤ j) (hjr : j ≤ i) (hjq : j ≤ q) :
    ∀ t : ℕ, 1 ≤ iterCol p q I₀ i j t ∧ iterCol p q I₀ i j t ≤ i + t ∧
      iterCol p q I₀ i j t ≤ qBound q (i + t)
  | 0 => ⟨hj1, hjr, by unfold qBound; exact le_min hjr hjq⟩
  | t + 1 => by
    have ih := iterCol_bounds I₀ h1 hj1 hjr hjq t
    have hq_le : iterCol p q I₀ i j t ≤ q := le_trans ih.2.2 (Nat.min_le_right _ _)
    have hb := nextCol_bounds I₀ ih.1 ih.2.1 hq_le
    change 1 ≤ nextCol p q I₀ (i + t) (iterCol p q I₀ i j t) ∧
      nextCol p q I₀ (i + t) (iterCol p q I₀ i j t) ≤ i + (t + 1) ∧
      nextCol p q I₀ (i + t) (iterCol p q I₀ i j t) ≤ qBound q (i + (t + 1))
    rw [show i + (t + 1) = i + t + 1 from by omega]
    exact hb

/-- When `s ∈ Γ(I₀)` (`2 ≤ s ≤ p`), `α_{s + d}(insert (s, α_s) I₀)` coincides with `iterCol`
on `I₀` starting from `(s, α_s - 1)`. -/
theorem alphaVal_insert_eq_iterCol {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)}
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p) (hsG : s ∈ gammaSet p q I₀) :
    let eS : Idx p q := ⟨s, alphaVal p q I₀ s, by omega, hsp,
      alphaVal_pos p q I₀ (by omega), alphaVal_le_row p q I₀ hq (by omega),
      alphaVal_le_q p q I₀ hq (by omega)⟩
    ∀ d : ℕ, alphaVal p q (insert eS I₀) (s + d) =
      iterCol p q I₀ s (alphaVal p q I₀ s - 1) d := by
  intro eS d
  induction d with
  | zero =>
    simpa only [Nat.add_zero, iterCol] using
      (alphaVal_insert_alpha hq hs2 hsp hsG).2.1
  | succ k ih =>
    have hpred : 1 ≤ s + k := by omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hpred
    have hrow_eq : s + (k + 1) = m + 2 := by omega
    have hprev_eq : s + k = m + 1 := by omega
    have hagree : idxMem p q (insert eS I₀) (s + k + 1)
        (alphaVal p q (insert eS I₀) (s + k) + 1) =
        idxMem p q I₀ (s + k + 1) (alphaVal p q (insert eS I₀) (s + k) + 1) := by
      apply Bool.eq_iff_iff.mpr
      constructor <;> intro h
      · rcases idxMem_spec.mp h with ⟨hc, hm_mem⟩
        rcases Finset.mem_insert.mp hm_mem with heq | hold
        · have hr := congrArg Idx.row heq
          dsimp [eS] at hr; omega
        · exact idxMem_spec.mpr ⟨hc, hold⟩
      · rcases idxMem_spec.mp h with ⟨hc, hold⟩
        exact idxMem_spec.mpr ⟨hc, Finset.mem_insert_of_mem hold⟩
    have hstep_lhs : alphaVal p q (insert eS I₀) (s + (k + 1)) =
        if alphaVal p q (insert eS I₀) (s + k) = qBound q (s + k + 1) ∨
            idxMem p q (insert eS I₀) (s + k + 1)
              (alphaVal p q (insert eS I₀) (s + k) + 1) = true
        then alphaVal p q (insert eS I₀) (s + k)
        else alphaVal p q (insert eS I₀) (s + k) + 1 := by
      rw [hrow_eq]
      dsimp only [alphaVal]
      rw [← hprev_eq, show s + k + 1 = m + 2 from by omega]
    rw [hstep_lhs, hagree, ih]
    rfl

/-- Pure boolean specification of Step 20 reachability along at most `d` remaining rows:
`reachesRedAux p q I₀ d i j = true` iff some `t ≤ d` has `iterCol p q I₀ i j t < μ_{i + t}(I₀)`. -/
def reachesRedAux (p q : ℕ) (I₀ : Finset (Idx p q)) : ℕ → ℕ → ℕ → Bool
  | 0, i, j => decide (j < muVal p q I₀ i)
  | d + 1, i, j =>
    decide (j < muVal p q I₀ i) || reachesRedAux p q I₀ d (i + 1) (nextCol p q I₀ i j)

/-- Exact reachability equivalence for `reachesRedAux`. -/
theorem reachesRedAux_iff (p q : ℕ) (I₀ : Finset (Idx p q)) :
    ∀ d i j : ℕ, reachesRedAux p q I₀ d i j = true ↔
      ∃ t ≤ d, iterCol p q I₀ i j t < muVal p q I₀ (i + t)
  | 0, i, j => by
    simp [reachesRedAux, iterCol]
  | d + 1, i, j => by
    simp only [reachesRedAux, Bool.or_eq_true, decide_eq_true_eq,
      reachesRedAux_iff p q I₀ d (i + 1) (nextCol p q I₀ i j)]
    constructor
    · rintro (h0 | ⟨t, ht, hlt⟩)
      · exact ⟨0, Nat.zero_le _, by simpa [iterCol] using h0⟩
      · refine ⟨t + 1, Nat.succ_le_succ ht, ?_⟩
        rw [iterCol_succ_start, show i + (t + 1) = i + 1 + t from by omega]
        exact hlt
    · rintro ⟨t, ht, hlt⟩
      cases t with
      | zero => exact Or.inl (by simpa [iterCol] using hlt)
      | succ t' =>
        right
        refine ⟨t', Nat.le_of_succ_le_succ ht, ?_⟩
        rw [iterCol_succ_start, show i + (t' + 1) = i + 1 + t' from by omega] at hlt
        exact hlt

/-- Reachability from `(i, j)` to row `p` (`reachesRedAux` with `d = p - i`). -/
def reachesRed (p q : ℕ) (I₀ : Finset (Idx p q)) (i j : ℕ) : Bool :=
  reachesRedAux p q I₀ (p - i) i j

/-- Bridge between `reachesRed p q I₀ s (α_s - 1)` and Proposition 1's failure existential. -/
theorem reachesRed_iff_prop1 {p q : ℕ} (hq : 1 ≤ q) {I₀ : Finset (Idx p q)}
    {s : ℕ} (hs2 : 2 ≤ s) (hsp : s ≤ p) (hsG : s ∈ gammaSet p q I₀) :
    let eS : Idx p q := ⟨s, alphaVal p q I₀ s, by omega, hsp,
      alphaVal_pos p q I₀ (by omega), alphaVal_le_row p q I₀ hq (by omega),
      alphaVal_le_q p q I₀ hq (by omega)⟩
    reachesRed p q I₀ s (alphaVal p q I₀ s - 1) = true ↔
      ∃ i, s ≤ i ∧ i ≤ p ∧ alphaVal p q (insert eS I₀) i < muVal p q I₀ i := by
  intro eS
  unfold reachesRed
  rw [reachesRedAux_iff]
  constructor
  · rintro ⟨t, ht, hlt⟩
    refine ⟨s + t, by omega, by omega, ?_⟩
    rw [alphaVal_insert_eq_iterCol hq hs2 hsp hsG t]
    exact hlt
  · rintro ⟨i, hsi, hip, hlt⟩
    refine ⟨i - s, by omega, ?_⟩
    rw [show s + (i - s) = i from by omega]
    rw [← alphaVal_insert_eq_iterCol hq hs2 hsp hsG (i - s), show s + (i - s) = i from by omega]
    exact hlt

/-- Soundness invariant on memoization coloring: every `red` cell satisfies `reachesRed = true`,
and every `green` cell satisfies `reachesRed = false`. -/
def ColorSound (p q : ℕ) (I₀ : Finset (Idx p q)) (color : Idx p q → MemoColor) : Prop :=
  ∀ e : Idx p q,
    (color e = MemoColor.red → reachesRed p q I₀ e.row e.col = true) ∧
    (color e = MemoColor.green → reachesRed p q I₀ e.row e.col = false)

/-- Initial blank state is trivially `ColorSound`. -/
theorem colorSound_init (p q : ℕ) (I₀ : Finset (Idx p q)) :
    ColorSound p q I₀ (MemoState.init p q).color := by
  intro e; constructor <;> intro h <;> cases h

/-- Number of remaining `white` cells in `I_{p,q}`. -/
def whiteCount {p q : ℕ} (color : Idx p q → MemoColor) : ℕ :=
  (Finset.univ.filter fun e => color e = MemoColor.white).card

/-- Initially all `|I_{p,q}|` cells are `white`. -/
theorem whiteCount_init {p q : ℕ} (hpq : q ≤ p) :
    whiteCount (MemoState.init p q).color = idxCard p q := by
  unfold whiteCount MemoState.init
  simp [card_idx_eq hpq]

/-- Painting a single `white` cell `e` to `red` or `green` preserves `ColorSound` when its color
matches `reachesRed` and decrements `whiteCount` by `1`. -/
theorem whiteCount_paint_nonwhite {p q : ℕ} (color : Idx p q → MemoColor)
    {e : Idx p q} (hw : color e = MemoColor.white) {c : MemoColor} (hc : c ≠ MemoColor.white) :
    whiteCount (fun u => if u = e then c else color u) + 1 = whiteCount color := by
  let S := Finset.univ.filter fun u : Idx p q => color u = MemoColor.white
  let S' := Finset.univ.filter fun u : Idx p q =>
    (if u = e then c else color u) = MemoColor.white
  have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
  have hS' : S' = S.erase e := by
    ext u
    simp only [S', S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
    by_cases hu : u = e
    · subst hu; simp [hc]
    · simp [hu]
  change S'.card + 1 = S.card
  rw [hS', Finset.card_erase_add_one heS]

/-- Repaired deterministic-DAG memoized walk (`[KaibelPP11-E3]`, `[KaibelPP11-P2-1]`):
checks BOTH `red` and `green` memo flags before recursing along `nextCol`, painting visited `white`
vertices on return without assuming `β_i ≤ β'_i` or any ordering on `Γ`. -/
def memoProbe (p q : ℕ) (I₀ : Finset (Idx p q)) :
    (d i j : ℕ) → (h1 : 1 ≤ i) → (hip : i ≤ p) → (hj1 : 1 ≤ j) → (hjr : j ≤ i) →
    (hjq : j ≤ q) → MemoState p q → Bool × MemoState p q
  | 0, i, j, h1, hip, hj1, hjr, hjq, st =>
    let e : Idx p q := ⟨i, j, h1, hip, hj1, hjr, hjq⟩
    match st.color e with
    | MemoColor.red => (true, st)
    | MemoColor.green => (false, st)
    | MemoColor.white =>
      let res := decide (j < muVal p q I₀ i)
      let c := if res then MemoColor.red else MemoColor.green
      (res, ⟨fun u => if u = e then c else st.color u, st.steps + 1⟩)
  | d + 1, i, j, h1, hip, hj1, hjr, hjq, st =>
    let e : Idx p q := ⟨i, j, h1, hip, hj1, hjr, hjq⟩
    match st.color e with
    | MemoColor.red => (true, st)
    | MemoColor.green => (false, st)
    | MemoColor.white =>
      if decide (j < muVal p q I₀ i) then
        (true, ⟨fun u => if u = e then MemoColor.red else st.color u, st.steps + 1⟩)
      else if hilt : i < p then
        let j' := nextCol p q I₀ i j
        have hb := nextCol_bounds I₀ hj1 hjr hjq
        let resSt := memoProbe p q I₀ d (i + 1) j' (by omega) hilt hb.1 hb.2.1
          (le_trans hb.2.2 (Nat.min_le_right _ _)) st
        let c := if resSt.1 then MemoColor.red else MemoColor.green
        (resSt.1, ⟨fun u => if u = e then c else resSt.2.color u, resSt.2.steps + 1⟩)
      else
        (false, ⟨fun u => if u = e then MemoColor.green else st.color u, st.steps + 1⟩)

/-- Complete invariant for `memoProbe` when called with `d = p - i`:
1. Return boolean equals `reachesRed p q I₀ i j`.
2. `ColorSound` is preserved.
3. Cells strictly above row `i` (and any cell already `red`/`green`) are untouched; hence
   `steps + whiteCount` is conserved (`st'.steps + whiteCount st'.color = st.steps + whiteCount st.color`). -/
theorem memoProbe_spec {p q : ℕ} (I₀ : Finset (Idx p q)) :
    ∀ (d i j : ℕ) (h1 : 1 ≤ i) (hip : i ≤ p) (hj1 : 1 ≤ j) (hjr : j ≤ i) (hjq : j ≤ q)
      (_hd : d = p - i) (st : MemoState p q),
      ColorSound p q I₀ st.color →
      let res := memoProbe p q I₀ d i j h1 hip hj1 hjr hjq st
      res.1 = reachesRed p q I₀ i j ∧
      ColorSound p q I₀ res.2.color ∧
      (∀ u : Idx p q, u.row < i → res.2.color u = st.color u) ∧
      res.2.steps + whiteCount res.2.color = st.steps + whiteCount st.color
  | 0, i, j, h1, hip, hj1, hjr, hjq, hd, st, hsound => by
    have hip_eq : i = p := by omega
    let e : Idx p q := ⟨i, j, h1, hip, hj1, hjr, hjq⟩
    have hre_eq : reachesRed p q I₀ i j = decide (j < muVal p q I₀ i) := by
      unfold reachesRed; rw [← hd]; rfl
    dsimp only [memoProbe]
    cases hc : st.color e
    · simp only
      have hw : st.color e = MemoColor.white := hc
      refine ⟨hre_eq.symm, ?_, ?_, ?_⟩
      · intro u
        by_cases hue : u = e
        · subst hue
          by_cases hlt : decide (j < muVal p q I₀ i) = true
          · simp [e, hlt, hre_eq]
          · have hfalse : decide (j < muVal p q I₀ i) = false := Bool.eq_false_iff.mpr hlt
            simp [e, hfalse, hre_eq]
        · simp [e, hue]; exact hsound u
      · intro u hul
        have hne : u ≠ e := fun h => by subst h; dsimp [e] at hul; omega
        simp [e, hne]
      · have hc_nw : (if decide (j < muVal p q I₀ i) then MemoColor.red else MemoColor.green) ≠
            MemoColor.white := by split_ifs <;> intro h <;> cases h
        have hw' := whiteCount_paint_nonwhite st.color hw hc_nw
        dsimp only [e] at hw'
        omega
    · have hs_e := hsound e; dsimp only [e] at hs_e
      exact ⟨(hs_e.1 hc).symm, hsound, fun _ _ => rfl, rfl⟩
    · have hs_e := hsound e; dsimp only [e] at hs_e
      exact ⟨(hs_e.2 hc).symm, hsound, fun _ _ => rfl, rfl⟩
  | d + 1, i, j, h1, hip, hj1, hjr, hjq, _hd, st, hsound => by
    have hilt : i < p := by omega
    let e : Idx p q := ⟨i, j, h1, hip, hj1, hjr, hjq⟩
    have hre_unfold : reachesRed p q I₀ i j =
        (decide (j < muVal p q I₀ i) || reachesRed p q I₀ (i + 1) (nextCol p q I₀ i j)) := by
      unfold reachesRed
      have hsub : p - i = (p - (i + 1)) + 1 := by omega
      rw [hsub]
      rfl
    dsimp only [memoProbe]
    cases hc : st.color e
    · simp only
      by_cases hlt : decide (j < muVal p q I₀ i) = true
      · simp only [hlt, ↓reduceIte]
        have hre_true : reachesRed p q I₀ i j = true := by rw [hre_unfold, hlt]; rfl
        refine ⟨hre_true.symm, ?_, ?_, ?_⟩
        · intro u
          by_cases hue : u = e
          · subst hue; simp [e, hre_true]
          · simp [e, hue]; exact hsound u
        · intro u hul
          have hne : u ≠ e := fun h => by subst h; dsimp [e] at hul; omega
          simp [e, hne]
        · have hw' := whiteCount_paint_nonwhite st.color hc (c := MemoColor.red) (by intro h; cases h)
          dsimp only [e] at hw'
          omega
      · have hfalse : decide (j < muVal p q I₀ i) = false := Bool.eq_false_iff.mpr hlt
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, hilt, ↓reduceDIte]
        have hb := nextCol_bounds I₀ hj1 hjr hjq
        have ih := memoProbe_spec I₀ d (i + 1) (nextCol p q I₀ i j) (by omega) hilt hb.1 hb.2.1
          (le_trans hb.2.2 (Nat.min_le_right _ _)) (by omega) st hsound
        rcases ih with ⟨ih_res, ih_sound, ih_above, ih_wc⟩
        have hre_eq : reachesRed p q I₀ i j = (memoProbe p q I₀ d (i + 1) (nextCol p q I₀ i j)
            (by omega) hilt hb.1 hb.2.1 (le_trans hb.2.2 (Nat.min_le_right _ _)) st).1 := by
          rw [ih_res, hre_unfold, hfalse, Bool.false_or]
        have he_white_after : (memoProbe p q I₀ d (i + 1) (nextCol p q I₀ i j)
            (by omega) hilt hb.1 hb.2.1 (le_trans hb.2.2 (Nat.min_le_right _ _)) st).2.color e =
            MemoColor.white := by
          rw [ih_above e (by dsimp [e]; omega), hc]
        have hc_nw : (if (memoProbe p q I₀ d (i + 1) (nextCol p q I₀ i j)
            (by omega) hilt hb.1 hb.2.1 (le_trans hb.2.2 (Nat.min_le_right _ _)) st).1
            then MemoColor.red else MemoColor.green) ≠ MemoColor.white := by
          split_ifs <;> intro h <;> cases h
        have hw' := whiteCount_paint_nonwhite _ he_white_after hc_nw
        dsimp only [e] at hw'
        refine ⟨hre_eq.symm, ?_, ?_, ?_⟩
        · intro u
          by_cases hue : u = e
          · subst hue
            by_cases hres : (memoProbe p q I₀ d (i + 1) (nextCol p q I₀ i j)
                (by omega) hilt hb.1 hb.2.1 (le_trans hb.2.2 (Nat.min_le_right _ _)) st).1 = true
            · simp [e, hres, hre_eq]
            · have hf : _ = false := Bool.eq_false_iff.mpr hres
              simp [e, hf, hre_eq]
          · simp [e, hue]; exact ih_sound u
        · intro u hul
          have hne : u ≠ e := fun h => by subst h; dsimp [e] at hul; omega
          simp [e, hne]
          exact ih_above u (by omega)
        · omega
    · have hs_e := hsound e; dsimp only [e] at hs_e
      exact ⟨(hs_e.1 hc).symm, hsound, fun _ _ => rfl, rfl⟩
    · have hs_e := hsound e; dsimp only [e] at hs_e
      exact ⟨(hs_e.2 hc).symm, hsound, fun _ _ => rfl, rfl⟩

/-- Phase 1 of Algorithm 1 (with `[KaibelPP11-E1]` `(1, 1)` repair):
returns `none` when `∃ i ∈ [p], α_i < μ_i` (`FixFace = ∅`), and otherwise `some (I₀₁, I₁₁)`
setting `(i, j)` with `j > α_i` to `0` and `1`-fixing `(1, 1)` plus every row with `|I₀₁ ∩ row_i| = q(i) - 1`. -/
def orbitopalPhase1 {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) : Option (Finset (Idx p q) × Finset (Idx p q)) :=
  if ((Finset.Icc 1 p).filter fun i => alphaVal p q I₀ i < muVal p q I₀ i).Nonempty then none
  else
    let I0' := I₀ ∪ Finset.univ.filter fun e : Idx p q => alphaVal p q I₀ e.row < e.col
    let I1_forced := ((Finset.Icc 1 p).filter fun i =>
      (I0' ∩ rowSet p q i).card = qBound q i - 1).biUnion fun i => rowSet p q i \ I0'
    let e11 : Idx p q := ⟨1, 1, le_rfl, le_trans hq hpq, le_rfl, le_rfl, hq⟩
    some (I0', insert e11 (I₁ ∪ I1_forced))

/-- Single Phase-2 loop body for `s` (`2 ≤ s ≤ p`): skips if `s ∉ Γ(I₀)` or `μ_s = α_s`,
otherwise calls `memoProbe` and performs the repaired union update (`[KaibelPP11-E2]`), checking
`2 ≤ α_s` directly without relying on `ValidPartFix` inside the computable step function. -/
def memoStep (p q : ℕ) (hq : 1 ≤ q) (I₀ : Finset (Idx p q))
    (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q) (s : ℕ) :
    Finset (Idx p q) × Finset (Idx p q) × MemoState p q :=
  if hcond : 2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q I₀ ∧ 2 ≤ alphaVal p q I₀ s ∧
      muVal p q I₀ s < alphaVal p q I₀ s then
    let αs := alphaVal p q I₀ s
    have hα_le_s : αs ≤ s := alphaVal_le_row p q I₀ hq (by omega)
    have hα_le_q : αs ≤ q := alphaVal_le_q p q I₀ hq (by omega)
    let res := memoProbe p q I₀ (p - s) s (αs - 1) (by omega) hcond.2.1 (by omega)
      (by omega) (by omega) acc.2.2
    if res.1 then
      let eS : Idx p q := ⟨s, αs, by omega, hcond.2.1, by omega, hα_le_s, hα_le_q⟩
      (acc.1 ∪ (rowSet p q s).erase eS, insert eS acc.2.1, res.2)
    else (acc.1, acc.2.1, res.2)
  else acc

/-- **Repaired Orbitopal Fixing Algorithm (`Algorithm 1` + `Theorem 4`, `[KaibelPP11-E1..E3]`):**
runs `orbitopalPhase1` and then folds `memoStep` over any scan order `order : List ℕ` (defaulting
to `[2, 3, ..., p]`), returning `none` if infeasible or `some (I₀⋆, I₁⋆, steps)`. -/
def orbitopalFixMemoWithOrder {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) (order : List ℕ) :
    Option (Finset (Idx p q) × Finset (Idx p q) × ℕ) :=
  match orbitopalPhase1 hpq hq I₀ I₁ with
  | none => none
  | some (I0p1, I1p1) =>
    let finalAcc := order.foldl (memoStep p q hq I₀) (I0p1, I1p1, MemoState.init p q)
    some (finalAcc.1, finalAcc.2.1, finalAcc.2.2.steps)

/-- Standard canonical `O(pq)` Orbitopal Fixing entrypoint scanning `[2..p]`. -/
def orbitopalFixMemo {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) : Option (Finset (Idx p q) × Finset (Idx p q) × ℕ) :=
  orbitopalFixMemoWithOrder hpq hq I₀ I₁ (List.range' 2 (p - 1))

/-- **Exact fold invariant for `memoStep`:** tracks `ColorSound`, `steps + whiteCount`, and exact
membership in `I₀⋆` and `I₁⋆` for rows `s` in `processed ⊆ [2..p]` vs remaining rows. -/
theorem orbitopalFixMemoWithOrder_correct {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁)
    (order : List ℕ)
    (hcover : ∀ s, 2 ≤ s → s ≤ p → s ∈ gammaSet p q I₀ →
      muVal p q I₀ s < alphaVal p q I₀ s → s ∈ order) :
    (orbitopalFixMemoWithOrder hpq hq I₀ I₁ order = none ↔
      FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅) ∧
    (∀ I₀Star I₁Star steps,
      orbitopalFixMemoWithOrder hpq hq I₀ I₁ order = some (I₀Star, I₁Star, steps) →
      FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = cubeFace I₀Star I₁Star ∧
      Disjoint I₀Star I₁Star ∧
      steps ≤ idxCard p q) := by
  have hemp_iff := (prop1_empty_iff hpq hq hvalid).2
  unfold orbitopalFixMemoWithOrder
  by_cases hemp : ((Finset.Icc 1 p).filter fun i => alphaVal p q I₀ i < muVal p q I₀ i).Nonempty
  · have hph : orbitopalPhase1 hpq hq I₀ I₁ = none := by
      unfold orbitopalPhase1; simp only [hemp, ↓reduceIte]
    rw [hph]
    dsimp only
    have hempF : FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅ := by
      rw [hemp_iff]
      rcases hemp with ⟨i, hi⟩
      rcases Finset.mem_filter.mp hi with ⟨hi_icc, hlt⟩
      rcases Finset.mem_Icc.mp hi_icc with ⟨hi1, hip⟩
      exact ⟨i, hi1, hip, hlt⟩
    exact ⟨⟨fun _ => hempF, fun _ => rfl⟩, fun _ _ _ h => by cases h⟩
  · let I0' := I₀ ∪ Finset.univ.filter fun e : Idx p q => alphaVal p q I₀ e.row < e.col
    let I1_forced := ((Finset.Icc 1 p).filter fun i =>
      (I0' ∩ rowSet p q i).card = qBound q i - 1).biUnion fun i => rowSet p q i \ I0'
    let e11 : Idx p q := ⟨1, 1, le_rfl, le_trans hq hpq, le_rfl, le_rfl, hq⟩
    let I1' := insert e11 (I₁ ∪ I1_forced)
    have hph : orbitopalPhase1 hpq hq I₀ I₁ = some (I0', I1') := by
      unfold orbitopalPhase1; simp only [hemp, ↓reduceIte]; rfl
    rw [hph]
    dsimp only
    have hle : ∀ i, 1 ≤ i → i ≤ p → muVal p q I₀ i ≤ alphaVal p q I₀ i := by
      intro i hi1 hip
      by_contra hlt
      exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hip⟩, by omega⟩⟩
    have hne_O : (PartitioningOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q)).Nonempty := by
      by_contra hnot
      have h1 : FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅ :=
        fixFace_empty_iff.mpr (Set.not_nonempty_iff_eq_empty.mp hnot)
      have ⟨i, hi1, hip, hlt⟩ := hemp_iff.mp h1
      exact hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hip⟩, hlt⟩⟩
    have hfix_ne : FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) ≠ ∅ := by
      rw [ne_eq, fixFace_empty_iff]
      exact Set.nonempty_iff_ne_empty.mp hne_O
    refine ⟨⟨(fun h => by cases h), fun h => False.elim (hfix_ne h)⟩, ?_⟩
    intro I₀Star I₁Star steps hsome
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    rcases hsome with ⟨rfl, rfl, rfl⟩
    have hp1 := prop1_exact_fix hpq hq hvalid hle
    let fZero := fixZero (PartitioningOrbitope p q) (cubeFace I₀ I₁)
    let fOne := fixOne (PartitioningOrbitope p q) (cubeFace I₀ I₁)
    have step_inv : ∀ (L : List ℕ) (seen : Finset ℕ)
        (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q),
        ColorSound p q I₀ acc.2.2.color →
        acc.2.2.steps + whiteCount acc.2.2.color = idxCard p q →
        (∀ e : Idx p q, e ∈ acc.1 ↔
          (e ∈ I0' ∨ (e.row ∈ seen ∧ 2 ≤ e.row ∧ e.row ∈ gammaSet p q I₀ ∧
            muVal p q I₀ e.row < alphaVal p q I₀ e.row ∧
            reachesRed p q I₀ e.row (alphaVal p q I₀ e.row - 1) = true ∧
            e.col ≠ alphaVal p q I₀ e.row))) →
        (∀ e : Idx p q, e ∈ acc.2.1 ↔
          (e ∈ I1' ∨ (e.row ∈ seen ∧ 2 ≤ e.row ∧ e.row ∈ gammaSet p q I₀ ∧
            muVal p q I₀ e.row < alphaVal p q I₀ e.row ∧
            reachesRed p q I₀ e.row (alphaVal p q I₀ e.row - 1) = true ∧
            e.col = alphaVal p q I₀ e.row))) →
        let final := L.foldl (memoStep p q hq I₀) acc
        ColorSound p q I₀ final.2.2.color ∧
        final.2.2.steps + whiteCount final.2.2.color = idxCard p q ∧
        (∀ e : Idx p q, e ∈ final.1 ↔
          (e ∈ I0' ∨ (e.row ∈ (seen ∪ L.toFinset) ∧ 2 ≤ e.row ∧ e.row ∈ gammaSet p q I₀ ∧
            muVal p q I₀ e.row < alphaVal p q I₀ e.row ∧
            reachesRed p q I₀ e.row (alphaVal p q I₀ e.row - 1) = true ∧
            e.col ≠ alphaVal p q I₀ e.row))) ∧
        (∀ e : Idx p q, e ∈ final.2.1 ↔
          (e ∈ I1' ∨ (e.row ∈ (seen ∪ L.toFinset) ∧ 2 ≤ e.row ∧ e.row ∈ gammaSet p q I₀ ∧
            muVal p q I₀ e.row < alphaVal p q I₀ e.row ∧
            reachesRed p q I₀ e.row (alphaVal p q I₀ e.row - 1) = true ∧
            e.col = alphaVal p q I₀ e.row))) := by
      intro L
      induction L with
      | nil =>
        intro seen acc hs hwc h0 h1
        simpa using ⟨hs, hwc, h0, h1⟩
      | cons s ss ih =>
        intro seen acc hs hwc h0 h1
        simp only [List.foldl_cons, List.toFinset_cons]
        have hseen_eq : seen ∪ insert s ss.toFinset = insert s seen ∪ ss.toFinset := by
          ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [hseen_eq]
        dsimp only [memoStep]
        by_cases hcond : 2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q I₀ ∧ 2 ≤ alphaVal p q I₀ s ∧
            muVal p q I₀ s < alphaVal p q I₀ s
        · rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have hspec := memoProbe_spec I₀ (p - s) s (alphaVal p q I₀ s - 1) (by omega) hcond.2.1
            (by omega) (le_trans (Nat.sub_le _ _) (alphaVal_le_row p q I₀ hq (by omega)))
            (le_trans (Nat.sub_le _ _) (alphaVal_le_q p q I₀ hq (by omega))) rfl acc.2.2 hs
          rcases hspec with ⟨hres, hs', _, hwc'⟩
          split_ifs with hred
          · have hred' : reachesRed p q I₀ s (alphaVal p q I₀ s - 1) = true := hres ▸ hred
            refine ih (insert s seen) _ hs' (by dsimp only; omega) (fun e => ?_) (fun e => ?_)
            · simp only [Finset.mem_union, Finset.mem_erase, mem_rowSet, Finset.mem_insert]
              rw [h0 e]
              constructor
              · rintro ((he0 | ⟨hs0, h20, hG0, hlt0, hred0, hcol0⟩) | ⟨hne, hsr⟩)
                · exact Or.inl he0
                · exact Or.inr ⟨Or.inr hs0, h20, hG0, hlt0, hred0, hcol0⟩
                · subst hsr
                  refine Or.inr ⟨Or.inl rfl, hcond.1, hcond.2.2.1, hcond.2.2.2.2, hred', ?_⟩
                  intro hc; apply hne; exact Idx.ext rfl hc
              · rintro (he0 | ⟨hs0 | hs0, h20, hG0, hlt0, hred0, hcol0⟩)
                · exact Or.inl (Or.inl he0)
                · right; refine ⟨fun h => hcol0 ((congrArg Idx.col h).trans
                    (congrArg (alphaVal p q I₀) hs0.symm)), hs0⟩
                · exact Or.inl (Or.inr ⟨hs0, h20, hG0, hlt0, hred0, hcol0⟩)
            · simp only [Finset.mem_insert]
              rw [h1 e]
              constructor
              · rintro (heq | he1 | ⟨hs1, h21, hG1, hlt1, hred1, hcol1⟩)
                · subst heq
                  exact Or.inr ⟨Or.inl rfl, hcond.1, hcond.2.2.1, hcond.2.2.2.2, hred', rfl⟩
                · exact Or.inl he1
                · exact Or.inr ⟨Or.inr hs1, h21, hG1, hlt1, hred1, hcol1⟩
              · rintro (he1 | ⟨hs1 | hs1, h21, hG1, hlt1, hred1, hcol1⟩)
                · exact Or.inr (Or.inl he1)
                · left; exact Idx.ext hs1 (hcol1.trans (by rw [hs1]))
                · exact Or.inr (Or.inr ⟨hs1, h21, hG1, hlt1, hred1, hcol1⟩)
          · have hfalse : (memoProbe p q I₀ (p - s) s (alphaVal p q I₀ s - 1) (by omega) hcond.2.1
                (by omega) (le_trans (Nat.sub_le _ _) (alphaVal_le_row p q I₀ hq (by omega)))
                (le_trans (Nat.sub_le _ _) (alphaVal_le_q p q I₀ hq (by omega))) acc.2.2).1 =
                false := Bool.eq_false_iff.mpr hred
            have hred_f : reachesRed p q I₀ s (alphaVal p q I₀ s - 1) = false := hres ▸ hfalse
            refine ih (insert s seen) _ hs' (by dsimp only; omega) (fun e => ?_) (fun e => ?_)
            · rw [h0 e]
              constructor
              · rintro (he0 | ⟨hs0, h20, hG0, hlt0, hred0, hcol0⟩)
                · exact Or.inl he0
                · exact Or.inr ⟨Finset.mem_insert_of_mem hs0, h20, hG0, hlt0, hred0, hcol0⟩
              · rintro (he0 | ⟨hs0, h20, hG0, hlt0, hred0, hcol0⟩)
                · exact Or.inl he0
                · rcases Finset.mem_insert.mp hs0 with rfl | hmem
                  · rw [hred_f] at hred0; cases hred0
                  · exact Or.inr ⟨hmem, h20, hG0, hlt0, hred0, hcol0⟩
            · rw [h1 e]
              constructor
              · rintro (he1 | ⟨hs1, h21, hG1, hlt1, hred1, hcol1⟩)
                · exact Or.inl he1
                · exact Or.inr ⟨Finset.mem_insert_of_mem hs1, h21, hG1, hlt1, hred1, hcol1⟩
              · rintro (he1 | ⟨hs1, h21, hG1, hlt1, hred1, hcol1⟩)
                · exact Or.inl he1
                · rcases Finset.mem_insert.mp hs1 with rfl | hmem
                  · rw [hred_f] at hred1; cases hred1
                  · exact Or.inr ⟨hmem, h21, hG1, hlt1, hred1, hcol1⟩
        · rw [dite_eq_right_of_eq_false (eq_false hcond)]
          have hno : ¬ (2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q I₀ ∧ muVal p q I₀ s < alphaVal p q I₀ s) := by
            rintro ⟨hs2, hsp, hsG, hlt⟩
            have hms := (muVal_spec hq (by omega) hsp (hvalid.1 s (by omega) hsp)).2.1
            exact hcond ⟨hs2, hsp, hsG, by omega, hlt⟩
          refine ih (insert s seen) _ hs hwc (fun e => ?_) (fun e => ?_)
          · rw [h0 e]
            constructor
            · rintro (he0 | ⟨hs0, a, b, c, d, e'⟩)
              · exact Or.inl he0
              · exact Or.inr ⟨Finset.mem_insert_of_mem hs0, a, b, c, d, e'⟩
            · rintro (he0 | ⟨hs0, a, b, c, d, e'⟩)
              · exact Or.inl he0
              · rcases Finset.mem_insert.mp hs0 with rfl | hmem
                · exact False.elim (hno ⟨a, e.row_le, b, c⟩)
                · exact Or.inr ⟨hmem, a, b, c, d, e'⟩
          · rw [h1 e]
            constructor
            · rintro (he1 | ⟨hs1, a, b, c, d, e'⟩)
              · exact Or.inl he1
              · exact Or.inr ⟨Finset.mem_insert_of_mem hs1, a, b, c, d, e'⟩
            · rintro (he1 | ⟨hs1, a, b, c, d, e'⟩)
              · exact Or.inl he1
              · rcases Finset.mem_insert.mp hs1 with rfl | hmem
                · exact False.elim (hno ⟨a, e.row_le, b, c⟩)
                · exact Or.inr ⟨hmem, a, b, c, d, e'⟩
    have hrun := step_inv order ∅ (I0', I1', MemoState.init p q) (colorSound_init p q I₀)
      (by rw [whiteCount_init hpq]; exact Nat.zero_add _) (fun e => by simp) (fun e => by simp)
    rcases hrun with ⟨_, hwc_final, hf0_eq, hf1_eq⟩
    have hsteps_le : (order.foldl (memoStep p q hq I₀) (I0', I1', MemoState.init p q)).2.2.steps ≤
        idxCard p q := by omega
    have hI0_eq : fZero = (order.foldl (memoStep p q hq I₀) (I0', I1', MemoState.init p q)).1 := by
      ext e
      rw [hf0_eq e]
      have her1 : 1 ≤ e.row := e.row_pos
      have herp : e.row ≤ p := e.row_le
      have hmem_row : e ∈ rowSet p q e.row := mem_rowSet.mpr rfl
      by_cases hg : e.row ∈ gammaSet p q I₀
      · by_cases hmu_eq : muVal p q I₀ e.row = alphaVal p q I₀ e.row
        · have hrow_iff := hp1.2.1 e.row her1 herp hmu_eq e hmem_row
          rw [hrow_iff]
          have hne_lt : ¬ (muVal p q I₀ e.row < alphaVal p q I₀ e.row) := by omega
          simp only [hne_lt, false_and, and_false, or_false, I0', Finset.mem_union,
            Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hne_a
            by_cases hlt_c : e.col < muVal p q I₀ e.row
            · left; exact idxMem_eq_true_iff.mp
                ((muVal_spec hq her1 herp (hvalid.1 e.row her1 herp)).2.2.2.2 e.col e.col_pos hlt_c)
            · right; omega
          · rintro (he0 | hgt_a)
            · intro hc
              have hm := (muVal_spec hq her1 herp (hvalid.1 e.row her1 herp)).2.2.2.1
              have ht := idxMem_eq_true_iff.mpr he0
              rw [hc, ← hmu_eq] at ht; rw [hm] at ht; cases ht
            · omega
        · have hlt_mu : muVal p q I₀ e.row < alphaVal p q I₀ e.row :=
            lt_of_le_of_ne (hle e.row her1 herp) hmu_eq
          have h2 : 2 ≤ e.row := by
            by_contra hlt2
            have hr1 : e.row = 1 := by omega
            have ha1 : alphaVal p q I₀ 1 = 1 := rfl
            have hm1 := (muVal_spec hq le_rfl (le_trans hq hpq)
              (hvalid.1 1 le_rfl (le_trans hq hpq))).2.1
            rw [hr1] at hlt_mu; omega
          let eS : Idx p q := ⟨e.row, alphaVal p q I₀ e.row, her1, herp,
            alphaVal_pos p q I₀ her1, alphaVal_le_row p q I₀ hq her1,
            alphaVal_le_q p q I₀ hq her1⟩
          have hprop := hp1.2.2 e.row her1 herp hg hlt_mu
          have hred_iff := reachesRed_iff_prop1 hq h2 herp hg
          by_cases hrr : reachesRed p q I₀ e.row (alphaVal p q I₀ e.row - 1) = true
          · have hex_p1 : ∃ i, e.row ≤ i ∧ i ≤ p ∧
                alphaVal p q (insert eS I₀) i < muVal p q I₀ i := hred_iff.mp hrr
            rw [hprop.1 hex_p1 e hmem_row]
            have hmem_ord : e.row ∈ order := hcover e.row h2 herp hg hlt_mu
            simp only [Finset.mem_union, List.mem_toFinset, hmem_ord, or_true, true_and, h2,
              hg, hlt_mu, hrr, I0', Finset.mem_filter, Finset.mem_univ]
            constructor
            · intro hne_a
              right; exact hne_a
            · rintro ((he0 | hgt_a) | hne_a)
              · intro hc
                have hxF := (witnessXStar_mem hpq hq hvalid hle).2.2.2
                have hx_e0 := hxF.2.1 e he0
                have hxw : witnessXStar p q I₀ e = 1 := by
                  unfold witnessXStar; simp [hg, hc]
                linarith
              · omega
              · exact hne_a
          · have hrr_f : reachesRed p q I₀ e.row (alphaVal p q I₀ e.row - 1) = false :=
              Bool.eq_false_iff.mpr hrr
            have hall_p1 : ∀ i, e.row ≤ i → i ≤ p →
                muVal p q I₀ i ≤ alphaVal p q (insert eS I₀) i := by
              intro i hri hip
              by_contra hlt_i
              exact hrr (hred_iff.mpr ⟨i, hri, hip, Nat.lt_of_not_ge hlt_i⟩)
            rw [hprop.2 hall_p1 e hmem_row]
            simp only [I0', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
              hrr_f, Bool.false_eq_true, and_false, false_and, or_false]
      · rw [hp1.1 e.row her1 herp hg e hmem_row]
        simp only [I0', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          hg, false_and, and_false, or_false]
    have hI1_eq : fOne = (order.foldl (memoStep p q hq I₀) (I0', I1', MemoState.init p q)).2.1 := by
      ext e
      rw [hf1_eq e, fixOne_mem_iff_row_setminus hne_O e]
      have her1 : 1 ≤ e.row := e.row_pos
      have herp : e.row ≤ p := e.row_le
      constructor
      · intro hall_zero
        have he_not0 : e ∉ fZero := fun h0 => by
          have he_in1 := (fixOne_mem_iff_row_setminus hne_O e).mpr hall_zero
          obtain ⟨w, hw⟩ := id hne_O
          linarith [mem_fixZero.mp h0 w hw, mem_fixOne.mp he_in1 w hw]
        by_cases he11 : e = e11
        · left; simp [I1', he11]
        · have he_row_not_1 : e.row ≠ 1 := fun hr1 => by
            apply he11; apply Idx.ext hr1
            have := e.col_pos; have := e.col_le_row; change e.col = 1; omega
          have h2 : 2 ≤ e.row := by omega
          by_cases hcase2b : (∀ e' ∈ rowSet p q e.row, e' ≠ e → e' ∈ I0')
          · left; apply Finset.mem_insert_of_mem; apply Finset.mem_union_right
            rw [Finset.mem_biUnion]
            refine ⟨e.row, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨her1, herp⟩, ?_⟩,
              Finset.mem_sdiff.mpr ⟨mem_rowSet.mpr rfl, fun he0 => he_not0 (by
                rw [hI0_eq]; exact (hf0_eq e).mpr (Or.inl he0))⟩⟩
            have hnot_I0' : e ∉ I0' := fun he0 => he_not0 (by
              rw [hI0_eq]; exact (hf0_eq e).mpr (Or.inl he0))
            have hsdiff_eq : rowSet p q e.row \ I0' = {e} := by
              ext u; rw [Finset.mem_sdiff, Finset.mem_singleton]
              constructor
              · rintro ⟨hu_r, hu_n⟩
                by_contra hne_u; exact hu_n (hcase2b u hu_r hne_u)
              · rintro rfl; exact ⟨mem_rowSet.mpr rfl, hnot_I0'⟩
            have hsdiff_card : (rowSet p q e.row \ I0').card = 1 := by rw [hsdiff_eq]; rfl
            have hadd := Finset.card_sdiff_add_card_inter (rowSet p q e.row) I0'
            rw [hsdiff_card, card_rowSet her1 herp, Finset.inter_comm] at hadd
            have hqb_pos : 1 ≤ qBound q e.row := by unfold qBound; exact le_min her1 hq
            omega
          · push Not at hcase2b
            rcases hcase2b with ⟨e', he'r, hne', he'0⟩
            have he'0_star : e' ∈ fZero := hall_zero e' he'r hne'
            rw [hI0_eq, hf0_eq e'] at he'0_star
            rcases he'0_star with he'0_bad | ⟨hs_mem, _, hg', hlt', hrr', _⟩
            · exact False.elim (he'0 he'0_bad)
            · rw [mem_rowSet.mp he'r] at hs_mem hg' hlt' hrr'
              right; refine ⟨hs_mem, h2, hg', hlt', hrr', ?_⟩
              by_contra hne_a
              have he_in0 : e ∈ fZero := by
                rw [hI0_eq, hf0_eq e]
                right; exact ⟨hs_mem, h2, hg', hlt', hrr', hne_a⟩
              exact he_not0 he_in0
      · rintro (he1' | ⟨_, h2, hg, hlt, hrr, hcol_a⟩)
        · rcases Finset.mem_insert.mp he1' with rfl | he_u
          · intro e' he'r hne'
            exfalso; apply hne'
            have he'1 := mem_rowSet.mp he'r
            exact Idx.ext he'1 (by
              change e'.row = 1 at he'1
              have := e'.col_pos; have := e'.col_le_row; change e'.col = 1; omega)
          · rcases Finset.mem_union.mp he_u with he1 | he_forc
            · intro e' he'r hne'
              exact mem_fixZero.mpr fun x hx =>
                ((partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩).1.1
                  |> fun hbin => row_unique_one hbin
                    ((partitioningOrbitope_binary_eq p q).subset ⟨hx.1.1, hx.2⟩).1.2.1
                    (mem_rowSet.mp he'r).symm (Ne.symm hne') (hx.1.2.2.2 e he1)
            · rcases Finset.mem_biUnion.mp he_forc with ⟨i, hi_f, he_diff⟩
              have he_r := mem_rowSet.mp (Finset.mem_sdiff.mp he_diff).1
              have he_n0 := (Finset.mem_sdiff.mp he_diff).2
              have hcard := (Finset.mem_filter.mp hi_f).2
              have hsdiff_c : (rowSet p q i \ I0').card = 1 := by
                have hadd := Finset.card_sdiff_add_card_inter (rowSet p q i) I0'
                have hi_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hi_f).1
                rw [card_rowSet hi_icc.1 hi_icc.2, Finset.inter_comm, hcard] at hadd
                have hqb_pos : 1 ≤ qBound q i := by unfold qBound; exact le_min hi_icc.1 hq
                omega
              rcases Finset.card_eq_one.mp hsdiff_c with ⟨u, hu_eq⟩
              have heu : e = u := by
                have : e ∈ ({u} : Finset (Idx p q)) := hu_eq ▸ he_diff
                exact Finset.mem_singleton.mp this
              intro e' he'r hne'
              change e' ∈ fZero
              rw [hI0_eq, hf0_eq e']
              left
              by_contra he'n0
              have he'diff : e' ∈ rowSet p q i \ I0' :=
                Finset.mem_sdiff.mpr ⟨he_r ▸ he'r, he'n0⟩
              rw [hu_eq, Finset.mem_singleton] at he'diff
              exact hne' (he'diff.trans heu.symm)
        · intro e' he'r hne'
          change e' ∈ fZero
          rw [hI0_eq, hf0_eq e']
          right
          have hr_eq := mem_rowSet.mp he'r
          refine ⟨Finset.mem_union_right _ (hr_eq ▸ List.mem_toFinset.mpr (hcover e.row h2 herp hg hlt)),
            hr_eq ▸ h2, hr_eq ▸ hg, hr_eq ▸ hlt, hr_eq ▸ hrr, ?_⟩
          intro hc
          apply hne'
          exact Idx.ext hr_eq (hc.trans (by rw [hr_eq, hcol_a]))
    refine ⟨?_, ?_, hsteps_le⟩
    · rw [fixFace_eq_cubeFace hne_O]
      change cubeFace fZero fOne = _
      rw [hI0_eq, hI1_eq]
    · rw [← hI0_eq, ← hI1_eq]
      exact fixZero_disjoint_fixOne hne_O

/-- **Theorem 4 (Kaibel–Peinhardt–Pfetsch 2011, Section 4.3, p. 12–13):** `orbitopalFixMemo`
decides emptiness and computes the exact simultaneous fixing `(I₀⋆, I₁⋆)` of `O^{=}_{p,q}` on
`(I₀, I₁)` using at most `|I_{p,q}| = p q - q (q - 1) / 2` memoized transition steps. -/
theorem orbitopalFixMemo_correct {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁) :
    (orbitopalFixMemo hpq hq I₀ I₁ = none ↔
      FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = ∅) ∧
    (∀ I₀Star I₁Star steps,
      orbitopalFixMemo hpq hq I₀ I₁ = some (I₀Star, I₁Star, steps) →
      FixFace (PartitioningOrbitope p q) (cubeFace I₀ I₁) = cubeFace I₀Star I₁Star ∧
      Disjoint I₀Star I₁Star ∧
      steps ≤ idxCard p q) := by
  refine orbitopalFixMemoWithOrder_correct hpq hq hvalid (List.range' 2 (p - 1)) ?_
  intro s hs2 hsp _ _
  rw [List.mem_range']
  exact ⟨s - 2, by omega, by omega⟩

end RepairedAlgorithm1

/-! ## Section 2: Corollary 1 — Packing Orbitope Variable Fixing via `O^{=}_{p+1,q+1}` -/

section Corollary1Packing

/-- Embed `(i, j) ∈ I_{p,q}` into `(i + 1, j + 1) ∈ I_{p+1, q+1}`. -/
def packLiftIdx {p q : ℕ} (e : Idx p q) : Idx (p + 1) (q + 1) :=
  ⟨e.row + 1, e.col + 1, by omega, by have := e.row_le; omega,
    by omega, by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩

/-- Injectivity of `packLiftIdx`. -/
theorem packLiftIdx_inj {p q : ℕ} : Function.Injective (packLiftIdx (p := p) (q := q)) := by
  intro a b h
  have hr := congrArg Idx.row h
  have hc := congrArg Idx.col h
  dsimp [packLiftIdx] at hr hc
  exact Idx.ext (by omega) (by omega)

/-- Lift a vector `x : Idx p q → ℚ` to `Idx (p + 1) (q + 1) → ℚ` by placing `1` at `(1, 1)`,
placing row-`i` slack `1 - ∑_{e ∈ row_i} x_e` at `(i + 1, 1)`, and shifting `x` to `(i + 1, j + 1)`. -/
def packLift {p q : ℕ} (x : Idx p q → ℚ) (e : Idx (p + 1) (q + 1)) : ℚ :=
  if h1 : e.row = 1 then 1
  else if hc1 : e.col = 1 then 1 - ∑ u ∈ rowSet p q (e.row - 1), x u
  else x ⟨e.row - 1, e.col - 1,
    by have := e.row_pos; omega, by have := e.row_le; omega,
    by have := e.col_pos; omega, by have := e.col_le_row; omega, by have := e.col_le_q; omega⟩

/-- Orthogonal projection `π` from `Idx (p + 1) (q + 1) → ℚ` to `Idx p q → ℚ` dropping row 1 and
column 1 (`Corollary 1`, Section 5, p. 13). -/
def packProj {p q : ℕ} (y : Idx (p + 1) (q + 1) → ℚ) (e : Idx p q) : ℚ :=
  y (packLiftIdx e)

/-- `packProj ∘ packLift = id`. -/
theorem packProj_packLift {p q : ℕ} (x : Idx p q → ℚ) : packProj (packLift x) = x := by
  ext e
  unfold packProj packLift packLiftIdx
  have hr := e.row_pos; have hc := e.col_pos
  simp only [↓reduceDIte, show ¬ (e.row + 1 = 1) from by omega,
    show ¬ (e.col + 1 = 1) from by omega, Nat.add_sub_cancel]

/-- For every partitioning matrix `y` in `(p + 1, q + 1)`, `packLift (packProj y) = y`. -/
theorem packLift_packProj_of_part {p q : ℕ} {y : Idx (p + 1) (q + 1) → ℚ}
    (hy : IsPartitioningMatrix (p + 1) (q + 1) y) :
    packLift (packProj y) = y := by
  ext e
  unfold packLift packProj packLiftIdx
  by_cases hr1 : e.row = 1
  · simp only [hr1, ↓reduceDIte]
    have hrow1 := hy.2 1 le_rfl (by omega)
    have hset : rowSet (p + 1) (q + 1) 1 = {e} := by
      ext u; rw [mem_rowSet, Finset.mem_singleton]
      constructor
      · intro hu; exact Idx.ext (hu.trans hr1.symm)
          (by have := u.col_pos; have := u.col_le_row; have := e.col_pos; have := e.col_le_row; omega)
      · rintro rfl; exact hr1
    rw [hset, Finset.sum_singleton] at hrow1
    exact hrow1.symm
  · simp only [hr1, ↓reduceDIte]
    by_cases hc1 : e.col = 1
    · simp only [hc1, ↓reduceDIte]
      have hrow_s := hy.2 e.row e.row_pos e.row_le
      let e1 : Idx (p + 1) (q + 1) := ⟨e.row, 1, e.row_pos, e.row_le, le_rfl, e.row_pos, by omega⟩
      have he1_eq : e = e1 := Idx.ext rfl hc1
      have he1_mem : e1 ∈ rowSet (p + 1) (q + 1) e.row := mem_rowSet.mpr rfl
      rw [← Finset.add_sum_erase _ _ he1_mem] at hrow_s
      have hsum_eq : ∑ u ∈ (rowSet (p + 1) (q + 1) e.row).erase e1, y u =
          ∑ u ∈ rowSet p q (e.row - 1), y ⟨u.row + 1, u.col + 1, by omega,
            by have := u.row_le; omega, by omega, by have := u.col_le_row; omega,
            by have := u.col_le_q; omega⟩ := by
        refine Finset.sum_bij (fun u hu =>
          have hmem := mem_rowSet.mp (Finset.mem_erase.mp hu).2
          have hne : u.col ≠ 1 := fun hc => (Finset.mem_erase.mp hu).1 (Idx.ext hmem hc)
          have hup := u.row_le; have huc := u.col_pos; have hucr := u.col_le_row
          have hucq := u.col_le_q; have her := e.row_pos
          ⟨u.row - 1, u.col - 1, by omega, by omega, by omega, by omega, by omega⟩)
          ?_ ?_ ?_ ?_
        · intro u hu; rw [mem_rowSet]; rw [Finset.mem_erase, mem_rowSet] at hu; exact congrArg (· - 1) hu.2
        · intro u₁ hu₁ u₂ hu₂ heq
          rw [Finset.mem_erase, mem_rowSet] at hu₁ hu₂
          have hc1_1 : 1 ≤ u₁.col := u₁.col_pos
          have hc1_2 : 1 ≤ u₂.col := u₂.col_pos
          have hne₁ : u₁.col ≠ 1 := fun h => hu₁.1 (Idx.ext hu₁.2 h)
          have hne₂ : u₂.col ≠ 1 := fun h => hu₂.1 (Idx.ext hu₂.2 h)
          have hr_eq := congrArg Idx.row heq; have hc_eq := congrArg Idx.col heq
          dsimp at hr_eq hc_eq
          exact Idx.ext (by omega) (by omega)
        · intro v hv
          have hvr := mem_rowSet.mp hv
          have hvr_ge : 1 ≤ v.row := v.row_pos
          let u : Idx (p + 1) (q + 1) := ⟨v.row + 1, v.col + 1, by omega,
            by have := v.row_le; omega, by omega, by have := v.col_le_row; omega,
            by have := v.col_le_q; omega⟩
          refine ⟨u, Finset.mem_erase.mpr ⟨fun h => ?_, mem_rowSet.mpr ?_⟩, Idx.ext rfl rfl⟩
          · have hc := congrArg Idx.col h; dsimp [u, e1] at hc; have := v.col_pos; omega
          · dsimp [u]; omega
        · intro u hu
          rw [Finset.mem_erase, mem_rowSet] at hu
          have hne : u.col ≠ 1 := fun h => hu.1 (Idx.ext hu.2 h)
          have := u.col_pos; have := u.row_pos
          exact congrArg y (Idx.ext (by dsimp; omega) (by dsimp; omega))
      rw [he1_eq]
      dsimp [e1] at hrow_s ⊢
      linarith
    · simp only [hc1, ↓reduceDIte]
      have her := e.row_pos; have hec := e.col_pos
      exact congrArg y (Idx.ext (by dsimp; omega) (by dsimp; omega))

/-- **Exact vertex bijection for Corollary 1 (`packing_part_vertex_bijection`):**
`x` is a `p × q` packing matrix iff `packLift x` is a `(p + 1) × (q + 1)` partitioning matrix. -/
theorem packing_part_vertex_bijection {p q : ℕ} (hq : 0 ≤ q) (x : Idx p q → ℚ) :
    IsPackingMatrix p q x ↔ IsPartitioningMatrix (p + 1) (q + 1) (packLift x) := by
  constructor
  · intro hx
    have hpx := (isPackingMatrix_iff_prevCol x).mp hx
    have hbin : ∀ e : Idx (p + 1) (q + 1), packLift x e = 0 ∨ packLift x e = 1 := by
      intro e; unfold packLift
      split_ifs with h1 h2
      · right; rfl
      · have hsum_bin : ∑ u ∈ rowSet p q (e.row - 1), x u = 0 ∨
            ∑ u ∈ rowSet p q (e.row - 1), x u = 1 := by
          by_cases hex : ∃ u ∈ rowSet p q (e.row - 1), x u = 1
          · right
            rcases hex with ⟨u0, hu0, hu0_1⟩
            rw [← Finset.add_sum_erase _ _ hu0]
            have hrest : ∑ u ∈ (rowSet p q (e.row - 1)).erase u0, x u = 0 := by
              refine Finset.sum_eq_zero fun u hu => ?_
              rw [Finset.mem_erase] at hu
              exact row_unique_one hpx.1 hpx.2.1
                ((mem_rowSet.mp hu0).trans (mem_rowSet.mp hu.2).symm) (Ne.symm hu.1) hu0_1
            linarith
          · left
            refine Finset.sum_eq_zero fun u hu => ?_
            rcases hpx.1 u with h0 | h1u
            · exact h0
            · exact False.elim (hex ⟨u, hu, h1u⟩)
        rcases hsum_bin with h0 | h1s <;> [right; left] <;> linarith
      · exact hpx.1 _
    have hrow_eq : ∀ i, 1 ≤ i → i ≤ p + 1 →
        ∑ u ∈ rowSet (p + 1) (q + 1) i, packLift x u = 1 := by
      intro i hi1 hip
      by_cases hir1 : i = 1
      · subst hir1
        have hs : rowSet (p + 1) (q + 1) 1 = {⟨1, 1, le_rfl, hip, le_rfl, le_rfl, by omega⟩} := by
          ext u; rw [mem_rowSet, Finset.mem_singleton]
          constructor
          · intro hu; exact Idx.ext hu
              (by have := u.col_pos; have := u.col_le_row; dsimp; omega)
          · rintro rfl; rfl
        rw [hs, Finset.sum_singleton]
        simp [packLift]
      · let e1 : Idx (p + 1) (q + 1) := ⟨i, 1, hi1, hip, le_rfl, hi1, by omega⟩
        have he1 : e1 ∈ rowSet (p + 1) (q + 1) i := mem_rowSet.mpr rfl
        rw [← Finset.add_sum_erase _ _ he1]
        have he1_val : packLift x e1 = 1 - ∑ u ∈ rowSet p q (i - 1), x u := by
          unfold packLift; simp [e1, hir1]
        have hrest_eq : ∑ u ∈ (rowSet (p + 1) (q + 1) i).erase e1, packLift x u =
            ∑ u ∈ rowSet p q (i - 1), x u := by
          refine Finset.sum_bij (fun u hu =>
            have hmem := mem_rowSet.mp (Finset.mem_erase.mp hu).2
            have hne : u.col ≠ 1 := fun hc => (Finset.mem_erase.mp hu).1 (Idx.ext hmem hc)
            have hup := u.row_le; have huc := u.col_pos; have hucr := u.col_le_row
            have hucq := u.col_le_q
            ⟨u.row - 1, u.col - 1, by omega, by omega, by omega, by omega, by omega⟩)
            ?_ ?_ ?_ ?_
          · intro u hu; rw [mem_rowSet]; rw [Finset.mem_erase, mem_rowSet] at hu; exact congrArg (· - 1) hu.2
          · intro u₁ hu₁ u₂ hu₂ heq
            rw [Finset.mem_erase, mem_rowSet] at hu₁ hu₂
            have := u₁.col_pos; have := u₂.col_pos
            have hr_eq := congrArg Idx.row heq; have hc_eq := congrArg Idx.col heq
            dsimp at hr_eq hc_eq
            exact Idx.ext (by omega) (by omega)
          · intro v hv
            have hvr := mem_rowSet.mp hv
            let u : Idx (p + 1) (q + 1) := ⟨v.row + 1, v.col + 1, by omega,
              by have := v.row_le; omega, by omega, by have := v.col_le_row; omega,
              by have := v.col_le_q; omega⟩
            refine ⟨u, Finset.mem_erase.mpr ⟨fun h => ?_, mem_rowSet.mpr ?_⟩, Idx.ext rfl rfl⟩
            · have hc := congrArg Idx.col h; dsimp [u, e1] at hc; have := v.col_pos; omega
            · dsimp [u]; omega
          · intro u hu
            rw [Finset.mem_erase, mem_rowSet] at hu
            have hne : u.col ≠ 1 := fun h => hu.1 (Idx.ext hu.2 h)
            have hur1 : u.row ≠ 1 := fun h => hir1 (hu.2.symm.trans h)
            unfold packLift; simp [hur1, hne]
        linarith
    have hrow_le : ∀ i, ∑ u ∈ rowSet (p + 1) (q + 1) i, packLift x u ≤ 1 := by
      intro i
      by_cases hi : 1 ≤ i ∧ i ≤ p + 1
      · exact le_of_eq (hrow_eq i hi.1 hi.2)
      · have hemp : rowSet (p + 1) (q + 1) i = ∅ := by
          ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
          intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
        simp [hemp]
    have hprev : ∀ u : Idx (p + 1) (q + 1), 2 ≤ u.col → packLift x u = 1 →
        ∃ u' : Idx (p + 1) (q + 1), u'.col = u.col - 1 ∧ u'.row < u.row ∧ packLift x u' = 1 := by
      intro u hc2 hu1
      have hur1 : u.row ≠ 1 := by have := u.col_le_row; omega
      have huc1 : u.col ≠ 1 := by omega
      let v : Idx p q := ⟨u.row - 1, u.col - 1,
        by have := u.col_le_row; omega, by have := u.row_le; omega,
        by omega, by have := u.col_le_row; omega, by have := u.col_le_q; omega⟩
      have hv1 : x v = 1 := by
        unfold packLift at hu1; simp [hur1, huc1] at hu1; exact hu1
      by_cases huc2 : u.col = 2
      · let e11 : Idx (p + 1) (q + 1) := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, by omega⟩
        have hur_pos : 2 ≤ u.row := by have := u.col_le_row; omega
        refine ⟨e11, by dsimp [e11]; omega, by dsimp [e11]; omega, ?_⟩
        unfold packLift; simp [e11]
      · obtain ⟨v', hv'c, hv'r, hv'1⟩ := hpx.2.2 v (by dsimp [v]; omega) hv1
        let u' := packLiftIdx v'
        refine ⟨u', by dsimp [u', packLiftIdx, v] at hv'c ⊢; omega,
          by dsimp [u', packLiftIdx, v] at hv'r ⊢; omega, ?_⟩
        have hback : packLift x u' = x v' := by
          have := packProj_packLift x
          exact congrFun this v'
        rw [hback]; exact hv'1
    exact ⟨(isPackingMatrix_iff_prevCol _).mpr ⟨hbin, hrow_le, hprev⟩, hrow_eq⟩
  · intro hy
    have hpy := (isPackingMatrix_iff_prevCol (packLift x)).mp hy.1
    rw [isPackingMatrix_iff_prevCol]
    refine ⟨fun e => ?_, fun i => ?_, fun e hc2 he1 => ?_⟩
    · have := hpy.1 (packLiftIdx e)
      rw [← show packProj (packLift x) e = x e from congrFun (packProj_packLift x) e]
      exact this
    · by_cases hi : 1 ≤ i ∧ i ≤ p
      · have hrow_s := hy.2 (i + 1) (by omega) (by omega)
        let e1 : Idx (p + 1) (q + 1) := ⟨i + 1, 1, by omega, by omega, le_rfl, by omega, by omega⟩
        have he1 : e1 ∈ rowSet (p + 1) (q + 1) (i + 1) := mem_rowSet.mpr rfl
        rw [← Finset.add_sum_erase _ _ he1] at hrow_s
        have hnn : 0 ≤ packLift x e1 := by
          rcases hpy.1 e1 with h0 | h1 <;> linarith
        have hsum_eq : ∑ u ∈ rowSet p q i, x u =
            ∑ u ∈ (rowSet (p + 1) (q + 1) (i + 1)).erase e1, packLift x u := by
          refine Finset.sum_bij (fun v _ => packLiftIdx v) ?_ ?_ ?_ ?_
          · intro v hv
            rw [Finset.mem_erase, mem_rowSet]
            refine ⟨fun h => ?_, by dsimp [packLiftIdx]; rw [mem_rowSet.mp hv]⟩
            have hc := congrArg Idx.col h; dsimp [packLiftIdx, e1] at hc; have := v.col_pos; omega
          · intro v₁ _ v₂ _ heq; exact packLiftIdx_inj heq
          · intro u hu
            rw [Finset.mem_erase, mem_rowSet] at hu
            have hne : u.col ≠ 1 := fun hc => hu.1 (Idx.ext hu.2 hc)
            have := u.col_pos; have := u.col_le_row; have := u.col_le_q; have hur := hu.2
            refine ⟨⟨u.row - 1, u.col - 1, by omega, by omega, by omega, by omega, by omega⟩,
              mem_rowSet.mpr (by change u.row - 1 = i; omega),
              Idx.ext (by change u.row - 1 + 1 = u.row; omega)
                (by change u.col - 1 + 1 = u.col; omega)⟩
          · intro v _
            exact (congrFun (packProj_packLift x) v).symm
        linarith
      · have hemp : rowSet p q i = ∅ := by
          ext u; simp only [mem_rowSet, Finset.notMem_empty, iff_false]
          intro hr; exact hi ⟨hr ▸ u.row_pos, hr ▸ u.row_le⟩
        simp [hemp]
    · have hlift1 : packLift x (packLiftIdx e) = 1 := by
        rw [show packLift x (packLiftIdx e) = packProj (packLift x) e from rfl, packProj_packLift]; exact he1
      obtain ⟨u', hu'c, hu'r, hu'1⟩ := hpy.2.2 (packLiftIdx e) (by dsimp [packLiftIdx]; omega) hlift1
      have hu'c_ge2 : 2 ≤ u'.col := by dsimp [packLiftIdx] at hu'c; omega
      have hu'r_ge2 : 2 ≤ u'.row := by have := u'.col_le_row; omega
      let e' : Idx p q := ⟨u'.row - 1, u'.col - 1, by omega, by have := u'.row_le; omega, by omega,
        by have := u'.col_le_row; omega, by have := u'.col_le_q; omega⟩
      refine ⟨e', by dsimp [e', packLiftIdx] at hu'c ⊢; omega,
        by dsimp [e', packLiftIdx] at hu'r ⊢; omega, ?_⟩
      have heq' : packLiftIdx e' = u' := Idx.ext (by dsimp [packLiftIdx, e']; omega)
        (by dsimp [packLiftIdx, e']; omega)
      rw [← congrFun (packProj_packLift x) e', packProj, heq']
      exact hu'1

/-- Every `0/1`-point in `PackingOrbitope p q` is an `IsPackingMatrix p q`. -/
private theorem packingOrbitope_binary_eq (p q : ℕ) :
    PackingOrbitope p q ∩ binaryPoints (Idx p q) =
      {x : Idx p q → ℚ | IsPackingMatrix p q x} := by
  ext x
  constructor
  · rintro ⟨hxP, hxbin⟩
    exact (mem_convexHull_binary_eq (fun z hz e => isPackingMatrix_bounds hz e) hxbin).mp hxP
  · intro hx
    refine ⟨subset_convexHull ℚ _ hx, fun e => hx.1 e⟩

/-- **Corollary 1 (Kaibel–Peinhardt–Pfetsch 2011, Section 5, p. 13):**
Variable fixing on `PackingOrbitope p q` reduces directly to `orbitopalFixMemo` on
`PartitioningOrbitope (p + 1) (q + 1)` via `packLiftIdx` (`I₀'`, `I₁' = insert (1, 1) (I₁^+)`,
and forcing all other row entries zero whenever an `I₁` entry is present), preserving
emptiness and exact fixings (`O(pq)` complexity). -/
def liftPackFix {p q : ℕ} (_hpq : q ≤ p) (_hq : 0 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) :
    Finset (Idx (p + 1) (q + 1)) × Finset (Idx (p + 1) (q + 1)) :=
  let I0_mapped := I₀.image packLiftIdx
  let I0_forced := I₁.biUnion fun e => (rowSet (p + 1) (q + 1) (e.row + 1)).erase (packLiftIdx e)
  let e11 : Idx (p + 1) (q + 1) := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, by omega⟩
  (I0_mapped ∪ I0_forced, insert e11 (I₁.image packLiftIdx))

/-- Exact `PackingOrbitope` simultaneous-fixing reduction (`Corollary 1`). -/
theorem packingOrbitope_fix_via_part {p q : ℕ} (hpq : q ≤ p) (hq : 0 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (_hvalid : ValidPartFix p q I₀ I₁) :
    let lifted := liftPackFix hpq hq I₀ I₁
    (FixFace (PackingOrbitope p q) (cubeFace I₀ I₁) = ∅ ↔
      FixFace (PartitioningOrbitope (p + 1) (q + 1)) (cubeFace lifted.1 lifted.2) = ∅) ∧
    (∀ e : Idx p q,
      (e ∈ fixZero (PackingOrbitope p q) (cubeFace I₀ I₁) ↔
        packLiftIdx e ∈ fixZero (PartitioningOrbitope (p + 1) (q + 1)) (cubeFace lifted.1 lifted.2)) ∧
      (e ∈ fixOne (PackingOrbitope p q) (cubeFace I₀ I₁) ↔
        packLiftIdx e ∈ fixOne (PartitioningOrbitope (p + 1) (q + 1)) (cubeFace lifted.1 lifted.2))) := by
  intro lifted
  have hbij : ∀ x : Idx p q → ℚ,
      x ∈ PackingOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q) ↔
      packLift x ∈ PartitioningOrbitope (p + 1) (q + 1) ∩
        cubeFace lifted.1 lifted.2 ∩ binaryPoints (Idx (p + 1) (q + 1)) := by
    intro x
    constructor
    · rintro ⟨⟨hxP, hxF⟩, hxbin⟩
      have hxMat : IsPackingMatrix p q x :=
        (packingOrbitope_binary_eq p q).subset ⟨hxP, hxbin⟩
      have hyMat : IsPartitioningMatrix (p + 1) (q + 1) (packLift x) :=
        (packing_part_vertex_bijection hq x).mp hxMat
      refine ⟨⟨subset_convexHull ℚ _ hyMat, ⟨fun u => ?_, fun u hu => ?_, fun u hu => ?_⟩⟩,
        fun u => hyMat.1.1 u⟩
      · rcases hyMat.1.1 u with h0 | h1 <;> [exact ⟨by linarith, by linarith⟩; exact ⟨by linarith, by linarith⟩]
      · rcases Finset.mem_union.mp hu with hu0 | hu_f
        · rcases Finset.mem_image.mp hu0 with ⟨v, hv0, rfl⟩
          rw [show packLift x (packLiftIdx v) = x v from congrFun (packProj_packLift x) v]
          exact hxF.2.1 v hv0
        · rcases Finset.mem_biUnion.mp hu_f with ⟨v, hv1, hu_er⟩
          rw [Finset.mem_erase, mem_rowSet] at hu_er
          have hv_val : packLift x (packLiftIdx v) = 1 := by
            rw [show packLift x (packLiftIdx v) = x v from congrFun (packProj_packLift x) v]
            exact hxF.2.2 v hv1
          exact row_unique_one hyMat.1.1 hyMat.1.2.1
            (by dsimp [packLiftIdx]; rw [hu_er.2]) (Ne.symm hu_er.1) hv_val
      · rcases Finset.mem_insert.mp hu with rfl | hu1
        · unfold packLift; simp
        · rcases Finset.mem_image.mp hu1 with ⟨v, hv1, rfl⟩
          rw [show packLift x (packLiftIdx v) = x v from congrFun (packProj_packLift x) v]
          exact hxF.2.2 v hv1
    · rintro ⟨⟨hyP, hyF⟩, hybin⟩
      have hyMat : IsPartitioningMatrix (p + 1) (q + 1) (packLift x) :=
        (partitioningOrbitope_binary_eq (p + 1) (q + 1)).subset ⟨hyP, hybin⟩
      have hxMat : IsPackingMatrix p q x := (packing_part_vertex_bijection hq x).mpr hyMat
      refine ⟨⟨subset_convexHull ℚ _ hxMat, ⟨fun v => ?_, fun v hv => ?_, fun v hv => ?_⟩⟩,
        fun v => hxMat.1 v⟩
      · rcases hxMat.1 v with h0 | h1 <;> constructor <;> linarith
      · rw [← show packProj (packLift x) v = x v from congrFun (packProj_packLift x) v]
        exact hyF.2.1 (packLiftIdx v) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hv))
      · rw [← show packProj (packLift x) v = x v from congrFun (packProj_packLift x) v]
        exact hyF.2.2 (packLiftIdx v) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hv))
  have hbij_y : ∀ y : Idx (p + 1) (q + 1) → ℚ,
      y ∈ PartitioningOrbitope (p + 1) (q + 1) ∩ cubeFace lifted.1 lifted.2 ∩
        binaryPoints (Idx (p + 1) (q + 1)) →
      packProj y ∈ PackingOrbitope p q ∩ cubeFace I₀ I₁ ∩ binaryPoints (Idx p q) ∧
      packLift (packProj y) = y := by
    intro y hy
    have hyMat : IsPartitioningMatrix (p + 1) (q + 1) y :=
      (partitioningOrbitope_binary_eq (p + 1) (q + 1)).subset ⟨hy.1.1, hy.2⟩
    have hback := packLift_packProj_of_part hyMat
    rw [← hback] at hy
    exact ⟨(hbij (packProj y)).mpr hy, hback⟩
  constructor
  · rw [fixFace_empty_iff, fixFace_empty_iff, ← Set.not_nonempty_iff_eq_empty,
      ← Set.not_nonempty_iff_eq_empty]
    constructor <;> intro h ⟨z, hz⟩ <;> apply h
    · exact ⟨packProj z, (hbij_y z hz).1⟩
    · exact ⟨packLift z, (hbij z).mp hz⟩
  · intro e
    rw [mem_fixZero, mem_fixZero, mem_fixOne, mem_fixOne]
    constructor
    · constructor <;> intro h z hz
      · rcases hbij_y z hz with ⟨hz', _⟩
        exact h (packProj z) hz'
      · rw [← show packProj (packLift z) e = z e from congrFun (packProj_packLift z) e]
        exact h (packLift z) ((hbij z).mp hz)
    · constructor <;> intro h z hz
      · rcases hbij_y z hz with ⟨hz', _⟩
        exact h (packProj z) hz'
      · rw [← show packProj (packLift z) e = z e from congrFun (packProj_packLift z) e]
        exact h (packLift z) ((hbij z).mp hz)

/-- Moreover, `liftPackFix hpq hq I₀ I₁` always satisfies `ValidPartFix (p + 1) (q + 1)` whenever
`I₀, I₁` satisfy `ValidPartFix p q` (`q ≤ p`, `0 ≤ q`). -/
theorem liftPackFix_valid {p q : ℕ} (hpq : q ≤ p) (hq : 0 ≤ q)
    {I₀ I₁ : Finset (Idx p q)} (hvalid : ValidPartFix p q I₀ I₁) :
    ValidPartFix (p + 1) (q + 1) (liftPackFix hpq hq I₀ I₁).1 (liftPackFix hpq hq I₀ I₁).2 := by
  refine ⟨fun i hi1 hip => ?_, fun e he e' he' hne => ?_⟩
  · by_cases hi_one : i = 1
    · subst hi_one
      have hemp : (liftPackFix hpq hq I₀ I₁).1 ∩ rowSet (p + 1) (q + 1) 1 = ∅ := by
        ext u; simp only [Finset.mem_inter, mem_rowSet, Finset.notMem_empty, iff_false]
        rintro ⟨hu, hu1⟩
        rcases Finset.mem_union.mp hu with hu0 | huf
        · rcases Finset.mem_image.mp hu0 with ⟨v, _, rfl⟩
          have := v.row_pos; dsimp [packLiftIdx] at hu1; omega
        · rcases Finset.mem_biUnion.mp huf with ⟨v, _, hue⟩
          have hu_row := mem_rowSet.mp (Finset.mem_erase.mp hue).2
          have := v.row_pos; omega
      rw [hemp, Finset.card_empty]
      exact Nat.zero_le _
    · have hi_ge2 : 2 ≤ i := by omega
      by_cases hex1 : ∃ v ∈ I₁, v.row = i - 1
      · rcases hex1 with ⟨v, hv1, hvr⟩
        have hsub : (liftPackFix hpq hq I₀ I₁).1 ∩ rowSet (p + 1) (q + 1) i ⊆
            (rowSet (p + 1) (q + 1) i).erase (packLiftIdx v) := by
          intro u hu
          rcases Finset.mem_inter.mp hu with ⟨hu0, hur⟩
          refine Finset.mem_erase.mpr ⟨fun heq => ?_, hur⟩
          rcases Finset.mem_union.mp hu0 with hu_m | hu_f
          · rcases Finset.mem_image.mp hu_m with ⟨w, hw0, hwe⟩
            have hvw : w = v := packLiftIdx_inj (hwe.trans heq)
            rw [hvw] at hw0
            have hdisj := hvalid.1 v.row v.row_pos v.row_le
            have hrow_sub : rowSet p q v.row ⊆ I₀ := fun z hz => by
              by_cases hzv : z = v
              · exact hzv ▸ hw0
              · exact hvalid.2 v hv1 z (mem_rowSet.mpr (mem_rowSet.mp hz)) hzv
            have hcard_le : (rowSet p q v.row).card ≤ (I₀ ∩ rowSet p q v.row).card :=
              Finset.card_le_card (Finset.subset_inter hrow_sub Finset.Subset.rfl)
            rw [card_rowSet v.row_pos v.row_le] at hcard_le
            have hqb_pos : 1 ≤ qBound q v.row := by
              have hq_pos : 1 ≤ q := le_trans v.col_pos v.col_le_q
              unfold qBound; exact le_min v.row_pos hq_pos
            omega
          · rcases Finset.mem_biUnion.mp hu_f with ⟨w, hw1, hue⟩
            rw [Finset.mem_erase, mem_rowSet] at hue
            by_cases hvw : w = v
            · subst hvw; exact hue.1 heq
            · have hwr : w.row = v.row := by
                have := mem_rowSet.mp hur
                dsimp [packLiftIdx] at heq; omega
              have hv_in0 : v ∈ I₀ := hvalid.2 w hw1 v (mem_rowSet.mpr hwr.symm) (Ne.symm hvw)
              exact False.elim (by
                have hdisj := hvalid.1 v.row v.row_pos v.row_le
                exact absurd hv_in0 fun hv0 => by
                  have : rowSet p q v.row ⊆ I₀ := fun z hz => by
                    by_cases hzv : z = v
                    · exact hzv ▸ hv0
                    · exact hvalid.2 v hv1 z (mem_rowSet.mpr (mem_rowSet.mp hz)) hzv
                  have hcard_le : (rowSet p q v.row).card ≤ (I₀ ∩ rowSet p q v.row).card :=
                    Finset.card_le_card (Finset.subset_inter this Finset.Subset.rfl)
                  rw [card_rowSet v.row_pos v.row_le] at hcard_le
                  have hqb_pos : 1 ≤ qBound q v.row := by
                    have hq_pos : 1 ≤ q := by
                      have := v.col_pos; exact le_trans this v.col_le_q
                    unfold qBound; exact le_min v.row_pos hq_pos
                  omega)
        have hle := Finset.card_le_card hsub
        have hmem_v : packLiftIdx v ∈ rowSet (p + 1) (q + 1) i := by
          rw [mem_rowSet]; dsimp [packLiftIdx]; omega
        rw [Finset.card_erase_of_mem hmem_v, card_rowSet hi1 hip] at hle
        exact hle
      · push Not at hex1
        have hsub : (liftPackFix hpq hq I₀ I₁).1 ∩ rowSet (p + 1) (q + 1) i ⊆
            (I₀ ∩ rowSet p q (i - 1)).image packLiftIdx := by
          intro u hu
          rcases Finset.mem_inter.mp hu with ⟨hu0, hur⟩
          have hur_eq := mem_rowSet.mp hur
          rcases Finset.mem_union.mp hu0 with hu_m | hu_f
          · rcases Finset.mem_image.mp hu_m with ⟨v, hv0, rfl⟩
            dsimp [packLiftIdx] at hur_eq
            exact Finset.mem_image_of_mem _ (Finset.mem_inter.mpr ⟨hv0, mem_rowSet.mpr (by omega)⟩)
          · rcases Finset.mem_biUnion.mp hu_f with ⟨v, hv1, hue⟩
            have hvr := mem_rowSet.mp (Finset.mem_erase.mp hue).2
            exact False.elim (hex1 v hv1 (by omega))
        have hle := le_trans (Finset.card_le_card hsub) Finset.card_image_le
        have hP1 := hvalid.1 (i - 1) (by omega) (by omega)
        have hqb_le : qBound q (i - 1) ≤ qBound (q + 1) i - 1 := by
          unfold qBound; omega
        omega
  · rcases Finset.mem_insert.mp he with rfl | he1
    · exfalso; apply hne
      have hr1 : e'.row = 1 := mem_rowSet.mp he'
      have := e'.col_pos; have := e'.col_le_row
      exact Idx.ext hr1 (by change e'.col = 1; omega)
    · rcases Finset.mem_image.mp he1 with ⟨v, hv1, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, hv1,
        Finset.mem_erase.mpr ⟨hne, by dsimp [packLiftIdx] at he' ⊢; exact he'⟩⟩)

end Corollary1Packing

/-! ## Section 3: Full-Grid `CoveringOrbitope` (`[KaibelPP11-P2-2]`) and Theorem 5 (`[KaibelPP11-E4]`) -/

section CoveringOrbitopeAndTheorem5

/-- Full rectangular grid coordinate type `Fin p × Fin q` (`[KaibelPP11-P2-2]`), permitting
non-zero above-diagonal entries and `q > p` unlike `FaenzaK08.Idx p q`. -/
abbrev FullIdx (p q : ℕ) := Fin p × Fin q

/-- Embed a `Fin p × Fin q → ℚ` matrix into 1-indexed `ℕ → ℕ → ℚ` for `FaenzaK08.ColLexGe`. -/
def toOneBased {p q : ℕ} (x : FullIdx p q → ℚ) (i j : ℕ) : ℚ :=
  if h : 1 ≤ i ∧ i ≤ p ∧ 1 ≤ j ∧ j ≤ q then
    x (⟨i - 1, by omega⟩, ⟨j - 1, by omega⟩)
  else 0

/-- Evaluating `toOneBased x` at 1-indexed `(a.val + 1, b.val + 1)`. -/
theorem toOneBased_eq {p q : ℕ} (x : FullIdx p q → ℚ) (a : Fin p) (b : Fin q) :
    toOneBased x (a.val + 1) (b.val + 1) = x (a, b) := by
  unfold toOneBased
  have ha := a.isLt; have hb := b.isLt
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨by omega, by omega, by omega, by omega⟩)

/-- **Covering orbitope vertex predicate (`IsCoveringMatrix`):** a `0/1`-matrix on `Fin p × Fin q`
with at least one `1`-entry per row and lexicographically non-increasing columns (`ColLexGe`). -/
def IsCoveringMatrix (p q : ℕ) (x : FullIdx p q → ℚ) : Prop :=
  (∀ e : FullIdx p q, x e = 0 ∨ x e = 1) ∧
  (∀ i : Fin p, 1 ≤ ∑ j : Fin q, x (i, j)) ∧
  (∀ j₁ j₂, 1 ≤ j₁ → j₁ < j₂ → j₂ ≤ q → ColLexGe p (toOneBased x) j₁ j₂)

/-- **Covering orbitope `O^{\ge}_{p,q}` (Kaibel–Peinhardt–Pfetsch 2011, Section 5, p. 13):**
rational convex hull of all covering matrices on the full `Fin p × Fin q` grid. -/
def CoveringOrbitope (p q : ℕ) : Set (FullIdx p q → ℚ) :=
  convexHull ℚ {x : FullIdx p q → ℚ | IsCoveringMatrix p q x}

/-- Binary points in `CoveringOrbitope p q` are exactly `IsCoveringMatrix p q`. -/
theorem coveringOrbitope_binary_eq (p q : ℕ) :
    CoveringOrbitope p q ∩ binaryPoints (FullIdx p q) =
      {x : FullIdx p q → ℚ | IsCoveringMatrix p q x} := by
  ext x
  constructor
  · rintro ⟨hxC, hxbin⟩
    have hsub : {z : FullIdx p q → ℚ | IsCoveringMatrix p q z} ⊆ Cube (FullIdx p q) :=
      fun z hz e => by rcases hz.1 e with h0 | h1 <;> constructor <;> linarith
    exact (mem_convexHull_binary_eq hsub hxbin).mp hxC
  · intro hx
    exact ⟨subset_convexHull ℚ _ hx, fun e => hx.1 e⟩

/-- Row-wise alibi predicate (Section 5, p. 14): `j` (`1 ≤ j.val`) has an alibi at row `i`
if `x (i, j - 1) = 1` and `x (i, j) = 0`. -/
def IsAlibi {p q : ℕ} (x : FullIdx p q → ℚ) (i : Fin p) (j : Fin q) : Prop :=
  ∃ _ : 1 ≤ j.val, x (i, ⟨j.val - 1, by omega⟩) = 1 ∧ x (i, j) = 0

/-- Computable `Decidable` instance for `IsAlibi`. -/
instance instDecidableIsAlibi {p q : ℕ} (x : FullIdx p q → ℚ) (i : Fin p) (j : Fin q) :
    Decidable (IsAlibi x i j) :=
  if h : 1 ≤ j.val then
    if hc : x (i, ⟨j.val - 1, by omega⟩) = 1 ∧ x (i, j) = 0 then isTrue ⟨h, hc⟩
    else isFalse fun ⟨_, hc'⟩ => hc hc'
  else isFalse fun ⟨h', _⟩ => h h'

/-- Helper: `ColLexGe p (toOneBased x)` implies that if two columns `c₁ ≤ c₂` agree on all
rows `< i`, then `x (i, c₂) ≤ x (i, c₁)`. -/
theorem colLexGe_row_le {p q : ℕ} {x : FullIdx p q → ℚ}
    (hcov : IsCoveringMatrix p q x) {c₁ c₂ : Fin q} (hc : c₁ ≤ c₂)
    (i : Fin p) (hpref : ∀ r : Fin p, r < i → x (r, c₁) = x (r, c₂)) :
    x (i, c₂) ≤ x (i, c₁) := by
  by_cases heq : c₁ = c₂
  · subst heq; exact le_rfl
  · have hlt : c₁.val + 1 < c₂.val + 1 := Nat.succ_lt_succ (Fin.lt_def.mp (lt_of_le_of_ne hc heq))
    rcases hcov.2.2 (c₁.val + 1) (c₂.val + 1) (by omega) hlt c₂.isLt with
        hall | ⟨i0, hi01, hi0p, hp, hlt0⟩
    · have := hall (i.val + 1) (by omega) i.isLt
      rw [toOneBased_eq, toOneBased_eq] at this
      exact le_of_eq this.symm
    · by_cases hcmp : i0 - 1 < i.val
      · exfalso
        have hpe := hpref ⟨i0 - 1, by omega⟩ (Fin.lt_def.mpr hcmp)
        rw [← toOneBased_eq x ⟨i0 - 1, by omega⟩ c₁, ← toOneBased_eq x ⟨i0 - 1, by omega⟩ c₂,
          show i0 - 1 + 1 = i0 from by omega] at hpe
        linarith
      · by_cases heqi : i0 - 1 = i.val
        · have heq' : (⟨i0 - 1, by omega⟩ : Fin p) = i := Fin.ext heqi
          rw [← toOneBased_eq x i c₁, ← toOneBased_eq x i c₂, show i.val + 1 = i0 from by omega]
          exact le_of_lt hlt0
        · have hilt : i.val + 1 < i0 := by omega
          have he := hp (i.val + 1) (by omega) hilt
          rw [toOneBased_eq, toOneBased_eq] at he
          exact le_of_eq he.symm

/-- **Prefix-ordering transitivity on `Fin p` columns:** if `c₁ ≤ c₂` and columns of `x` are
lex-nonincreasing, then either `c₁` and `c₂` agree on all rows `< i`, or at the first row `r < i`
where they differ we have `x (r, c₂) < x (r, c₁)`. -/
theorem colLexGe_prefix_cmp {p q : ℕ} {x : FullIdx p q → ℚ}
    (hcov : IsCoveringMatrix p q x) {c₁ c₂ : Fin q} (hc : c₁ ≤ c₂) (i : ℕ) (hip : i ≤ p) :
    (∀ r : Fin p, r.val < i → x (r, c₁) = x (r, c₂)) ∨
    (∃ r : Fin p, r.val < i ∧
      (∀ r' : Fin p, r' < r → x (r', c₁) = x (r', c₂)) ∧ x (r, c₂) < x (r, c₁)) := by
  by_cases heq : c₁ = c₂
  · subst heq; left; intro _ _; rfl
  · have hlt : c₁.val + 1 < c₂.val + 1 := Nat.succ_lt_succ (Fin.lt_def.mp (lt_of_le_of_ne hc heq))
    rcases hcov.2.2 (c₁.val + 1) (c₂.val + 1) (by omega) hlt c₂.isLt with
        hall | ⟨i0, hi01, hi0p, hp, hlt0⟩
    · left; intro r hr
      have := hall (r.val + 1) (by omega) r.isLt
      rwa [toOneBased_eq, toOneBased_eq] at this
    · by_cases hlt_i : i0 - 1 < i
      · right
        refine ⟨⟨i0 - 1, by omega⟩, hlt_i, fun r' hr' => ?_, ?_⟩
        · have he := hp (r'.val + 1) (by omega) (by have hlt' := Fin.lt_def.mp hr'; dsimp at hlt'; omega)
          rwa [toOneBased_eq, toOneBased_eq] at he
        · rw [← toOneBased_eq x ⟨i0 - 1, by omega⟩ c₁, ← toOneBased_eq x ⟨i0 - 1, by omega⟩ c₂,
            show i0 - 1 + 1 = i0 from by omega]
          exact hlt0
      · left; intro r hr
        have he := hp (r.val + 1) (by omega) (by omega)
        rwa [toOneBased_eq, toOneBased_eq] at he

/-- **Per-row `2^{i-1}` alibi bound (Kaibel–Peinhardt–Pfetsch 2011, Theorem 5, p. 14):**
for every row `i : Fin p` (representing 1-indexed row `i.val + 1`), any covering matrix `x` has
at most `2 ^ i.val` alibis in row `i`. -/
theorem coveringMatrix_row_alibi_card_le {p q : ℕ} {x : FullIdx p q → ℚ}
    (hcov : IsCoveringMatrix p q x) (i : Fin p) :
    (Finset.univ.filter fun j : Fin q => IsAlibi x i j).card ≤ 2 ^ i.val := by
  classical
  let pref : Fin q → (Fin i.val → Bool) := fun j r =>
    decide (x (⟨r.val, by omega⟩, j) = 1)
  have hinj : Set.InjOn pref (Finset.univ.filter fun j : Fin q => IsAlibi x i j) := by
    intro j₁ hj₁ j₂ hj₂ hpref_eq
    by_contra hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact this hj₂ hj₁ hpref_eq.symm (Ne.symm hne)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
    rcases (Finset.mem_filter.mp hj₁).2 with ⟨_, _, hj1_0⟩
    rcases (Finset.mem_filter.mp hj₂).2 with ⟨hj2_1, hj2_prev1, _⟩
    let j2_prev : Fin q := ⟨j₂.val - 1, by omega⟩
    have hle1 : j₁ ≤ j2_prev := Fin.le_def.mpr (Nat.le_pred_of_lt (Fin.lt_def.mp hlt))
    have hle2 : j2_prev ≤ j₂ := Fin.le_def.mpr (Nat.sub_le _ _)
    have hagree : ∀ r : Fin p, r.val < i.val → x (r, j₁) = x (r, j₂) := by
      intro r hr
      have hb1 := congrFun hpref_eq ⟨r.val, hr⟩
      dsimp [pref] at hb1
      rcases hcov.1 (r, j₁) with h0a | h1a <;> rcases hcov.1 (r, j₂) with h0b | h1b
      · linarith
      · simp [h0a, h1b] at hb1
      · simp [h1a, h0b] at hb1
      · linarith
    have hcmp1 : ∀ r : ℕ, r < i.val → ∀ hr : r < p,
        x (⟨r, hr⟩, j₁) = x (⟨r, hr⟩, j2_prev) := by
      intro r
      induction r using Nat.strong_induction_on with
      | _ r ih =>
        intro hri hrp
        have hpref1 : ∀ r' : Fin p, r' < ⟨r, hrp⟩ → x (r', j₁) = x (r', j2_prev) :=
          fun r' hr' => ih r'.val (Fin.lt_def.mp hr') (lt_trans (Fin.lt_def.mp hr') hri) r'.isLt
        have hpref2 : ∀ r' : Fin p, r' < ⟨r, hrp⟩ → x (r', j2_prev) = x (r', j₂) := by
          intro r' hr'
          have h1 := hpref1 r' hr'
          have h2 := hagree r' (lt_trans (Fin.lt_def.mp hr') hri)
          linarith
        have h1le := colLexGe_row_le hcov hle1 ⟨r, hrp⟩ hpref1
        have h2le := colLexGe_row_le hcov hle2 ⟨r, hrp⟩ hpref2
        have hag := hagree ⟨r, hrp⟩ hri
        linarith
    have hprev_eq : ∀ r : Fin p, r < i → x (r, j₁) = x (r, j2_prev) := fun r hr =>
      hcmp1 r.val (Fin.lt_def.mp hr) r.isLt
    have hrow_le := colLexGe_row_le hcov hle1 i hprev_eq
    change x (i, j2_prev) ≤ x (i, j₁) at hrow_le
    dsimp [j2_prev] at hrow_le
    linarith
  have hcard := Finset.card_le_card_of_injOn pref (fun _ _ => Finset.mem_univ _) hinj
  simpa using le_trans hcard (by simp)

/-- Geometric series `∑ r : Fin κ, 2 ^ r.val = 2 ^ κ - 1`. -/
theorem sum_two_pow_fin (κ : ℕ) : (∑ r : Fin κ, 2 ^ r.val) = 2 ^ κ - 1 := by
  induction κ with
  | zero => simp
  | succ κ ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, pow_succ]
    have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    omega

/-- **Total top-`κ` alibi bound (Kaibel–Peinhardt–Pfetsch 2011, Theorem 5, p. 14):**
across the first `κ ≤ p` rows, any covering matrix `x` has at most `2 ^ κ - 1` alibis total. -/
theorem coveringMatrix_top_alibi_sum_le {p q κ : ℕ} (hκ : κ ≤ p) {x : FullIdx p q → ℚ}
    (hcov : IsCoveringMatrix p q x) :
    (∑ r : Fin κ, (Finset.univ.filter fun j : Fin q =>
      IsAlibi x ⟨r.val, Nat.lt_of_lt_of_le r.isLt hκ⟩ j).card) ≤ 2 ^ κ - 1 := by
  calc (∑ r : Fin κ, (Finset.univ.filter fun j : Fin q =>
          IsAlibi x ⟨r.val, Nat.lt_of_lt_of_le r.isLt hκ⟩ j).card)
      ≤ ∑ r : Fin κ, 2 ^ r.val := Finset.sum_le_sum fun r _ =>
          coveringMatrix_row_alibi_card_le hcov ⟨r.val, Nat.lt_of_lt_of_le r.isLt hκ⟩
    _ = 2 ^ κ - 1 := sum_two_pow_fin κ

/-- Finite undirected graph vertex-cover instance `(G, k)` (`k ≤ n`, irreflexive edge list). -/
structure VCInstance where
  n : ℕ
  edges : List (Fin n × Fin n)
  irrefl : ∀ e ∈ edges, e.1 ≠ e.2
  k : ℕ
  hk : k ≤ n

/-- Vertex cover predicate: `C.card ≤ G.k` and every edge in `G.edges` has an endpoint in `C`. -/
def HasVertexCover (G : VCInstance) : Prop :=
  ∃ C : Finset (Fin G.n), C.card ≤ G.k ∧ ∀ e ∈ G.edges, e.1 ∈ C ∨ e.2 ∈ C

/-- Binary code width `κ = ⌈log₂(k + 1)⌉` (`0` when `k = 0`). -/
def vcKappa (G : VCInstance) : ℕ := Nat.clog 2 (G.k + 1)

/-- Padded cover size `k̃ = 2 ^ κ - 1`. -/
def vcKTilde (G : VCInstance) : ℕ := 2 ^ vcKappa G - 1

/-- `G.k ≤ vcKTilde G` unconditionally (including `G.k = 0`, where `κ = 0` and `k̃ = 0`). -/
theorem vcK_le_kTilde (G : VCInstance) : G.k ≤ vcKTilde G := by
  unfold vcKTilde vcKappa
  have h : G.k + 1 ≤ 2 ^ Nat.clog 2 (G.k + 1) := Nat.le_pow_clog (by decide) (G.k + 1)
  omega

/-- Number of isolated padding vertices `k̃ - k`. -/
def vcExtra (G : VCInstance) : ℕ := vcKTilde G - G.k

/-- Padded vertex count `ñ = G.n + (k̃ - k)`. -/
def vcNTilde (G : VCInstance) : ℕ := G.n + vcExtra G

/-- Row count `p = κ + |E| + (k̃ - k)` for Theorem 5's `CoveringOrbitope` instance. -/
def vcRows (G : VCInstance) : ℕ := vcKappa G + G.edges.length + vcExtra G

/-- Column count `q = 2 * ñ` for Theorem 5's `CoveringOrbitope` instance. -/
def vcCols (G : VCInstance) : ℕ := 2 * vcNTilde G

/-- Fixed-zero coordinate predicate `I₀(G, k)` for Theorem 5: top `κ` rows are unfixed,
edge row `κ + idx` fixes all columns except `2 * u + 1` and `2 * v + 1`, and padding row
`κ + |E| + t` fixes all columns except `2 * (n + t) + 1`. -/
def vcIsFixedZero (G : VCInstance) (e : FullIdx (vcRows G) (vcCols G)) : Bool :=
  if hκ : e.1.val < vcKappa G then false
  else if he : e.1.val < vcKappa G + G.edges.length then
    let ed := G.edges[e.1.val - vcKappa G]'(by omega)
    decide (e.2.val ≠ 2 * ed.1.val + 1 ∧ e.2.val ≠ 2 * ed.2.val + 1)
  else
    let t := e.1.val - (vcKappa G + G.edges.length)
    decide (e.2.val ≠ 2 * (G.n + t) + 1)

/-- Finite set `I₀(G, k)` of `0`-fixed entries for the Theorem 5 reduction. -/
def vcFixZero (G : VCInstance) : Finset (FullIdx (vcRows G) (vcCols G)) :=
  Finset.univ.filter fun e => vcIsFixedZero G e = true

private theorem nat_testBit_two_pow_sub_one : ∀ (κ m : ℕ),
    m < κ → Nat.testBit (2 ^ κ - 1) m = true
  | 0, _, hm => by omega
  | κ + 1, 0, _ => by
    have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    have heq : 2 ^ (κ + 1) - 1 = 2 * (2 ^ κ - 1) + 1 := by rw [pow_succ']; omega
    rw [heq, Nat.testBit_zero]
    simp
  | κ + 1, m + 1, hm => by
    have hpos : 1 ≤ 2 ^ κ := Nat.one_le_two_pow
    have heq : 2 ^ (κ + 1) - 1 = 2 * (2 ^ κ - 1) + 1 := by rw [pow_succ']; omega
    rw [heq, Nat.testBit_succ]
    have hdiv : (2 * (2 ^ κ - 1) + 1) / 2 = 2 ^ κ - 1 := by omega
    rw [hdiv]
    exact nat_testBit_two_pow_sub_one κ m (by omega)

private theorem nat_lt_msb_diff : ∀ (κ n₁ n₂ : ℕ),
    n₂ < n₁ → n₁ < 2 ^ κ →
    ∃ b < κ, (∀ b', b < b' → b' < κ → n₁.testBit b' = n₂.testBit b') ∧
      n₁.testBit b = true ∧ n₂.testBit b = false
  | 0, n₁, n₂, hlt, hbound => by omega
  | κ + 1, n₁, n₂, hlt, hbound => by
    by_cases hdiv : n₂ / 2 < n₁ / 2
    · have hbd' : n₁ / 2 < 2 ^ κ := by rw [pow_succ'] at hbound; omega
      obtain ⟨b, hb, hagree, h1, h0⟩ := nat_lt_msb_diff κ (n₁ / 2) (n₂ / 2) hdiv hbd'
      refine ⟨b + 1, by omega, fun b' hbb' hb'k => ?_, ?_, ?_⟩
      · obtain ⟨c, rfl⟩ : ∃ c, b' = c + 1 := ⟨b' - 1, by omega⟩
        rw [Nat.testBit_succ, Nat.testBit_succ]
        exact hagree c (by omega) (by omega)
      · rw [Nat.testBit_succ]; exact h1
      · rw [Nat.testBit_succ]; exact h0
    · have hdiv_eq : n₁ / 2 = n₂ / 2 := by omega
      have hmod1 : n₁ % 2 = 1 := by omega
      have hmod2 : n₂ % 2 = 0 := by omega
      refine ⟨0, by omega, fun b' h0b' _ => ?_, ?_, ?_⟩
      · obtain ⟨c, rfl⟩ : ∃ c, b' = c + 1 := ⟨b' - 1, by omega⟩
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv_eq]
      · rw [Nat.testBit_zero, hmod1]; rfl
      · rw [Nat.testBit_zero, hmod2]; rfl

private theorem toOneBased_sub {p q : ℕ} (x : FullIdx p q → ℚ) {r j : ℕ}
    (hr1 : 1 ≤ r) (hrp : r ≤ p) (hj1 : 1 ≤ j) (hjq : j ≤ q) :
    toOneBased x r j = x (⟨r - 1, by omega⟩, ⟨j - 1, by omega⟩) := by
  unfold toOneBased
  simp only [hr1, hrp, hj1, hjq, and_self, ↓reduceDIte]

private theorem finset_pad_card {n : ℕ} (k : ℕ) (_hk : k ≤ n) (C : Finset (Fin n))
    (hC : C.card ≤ k) :
    ∃ C' : Finset (Fin n), C ⊆ C' ∧ C'.card = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hC
  have hbound : C.card + d ≤ n := by omega
  clear hC
  induction d generalizing C with
  | zero => exact ⟨C, Finset.Subset.rfl, by omega⟩
  | succ d ih =>
    have hdiff : (Finset.univ \ C).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    rcases hdiff with ⟨v, hv⟩
    have hvC : v ∉ C := (Finset.mem_sdiff.mp hv).2
    have hcard_ins : (insert v C).card + d ≤ n := by
      rw [Finset.card_insert_of_notMem hvC]; omega
    have hd_ins : (insert v C).card + d = k := by
      rw [Finset.card_insert_of_notMem hvC]; omega
    obtain ⟨C', hsub, hcard'⟩ := ih (insert v C) hd_ins.symm hcard_ins
    exact ⟨C', Finset.Subset.trans (Finset.subset_insert v C) hsub, hcard'⟩

/-- **Theorem 5 (Kaibel–Peinhardt–Pfetsch 2011, Section 5, pp. 13–15, `[KaibelPP11-E4]`):**
`VertexCover(G, k)` reduces in polynomial time to deciding nonemptiness of `FixFace` on
`CoveringOrbitope (vcRows G) (vcCols G)` subject to `cubeFace (vcFixZero G) ∅` (including the
`k = 0`, `κ = 0` boundary guard). -/
theorem coveringOrbitope_vc_reduction_iff (G : VCInstance) :
    FixFace (CoveringOrbitope (vcRows G) (vcCols G)) (cubeFace (vcFixZero G) ∅) ≠ ∅ ↔
      HasVertexCover G := by
  rw [ne_eq, fixFace_empty_iff, ← Set.not_nonempty_iff_eq_empty, not_not]
  constructor
  · rintro ⟨x, ⟨hxC, hxF⟩, hxbin⟩
    have hcov : IsCoveringMatrix (vcRows G) (vcCols G) x :=
      (coveringOrbitope_binary_eq (vcRows G) (vcCols G)).subset ⟨hxC, hxbin⟩
    let S_alibi : Finset (Fin (vcKappa G) × Fin (vcCols G)) :=
      Finset.univ.filter fun p =>
        IsAlibi x ⟨p.1.val, by unfold vcRows; omega⟩ p.2
    have hS_card : S_alibi.card ≤ vcKTilde G := by
      have hpart : S_alibi = Finset.univ.biUnion fun r : Fin (vcKappa G) =>
          (Finset.univ.filter fun j : Fin (vcCols G) =>
            IsAlibi x ⟨r.val, by unfold vcRows; omega⟩ j).image (r, ·) := by
        ext ⟨r, j⟩
        simp only [S_alibi, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · intro h; exact ⟨r, j, h, rfl, rfl⟩
        · rintro ⟨r', j', hj', rfl, rfl⟩; exact hj'
      rw [hpart]
      refine le_trans Finset.card_biUnion_le ?_
      refine le_trans (Finset.sum_le_sum fun r _ => Finset.card_image_le) ?_
      exact coveringMatrix_top_alibi_sum_le (by unfold vcRows; omega) hcov
    let topAlibiCols : Finset (Fin (vcNTilde G)) :=
      Finset.univ.filter fun v => ∃ r : Fin (vcKappa G),
        IsAlibi x ⟨r.val, by unfold vcRows; omega⟩ ⟨2 * v.val + 1, by unfold vcCols; omega⟩
    have htop_card : topAlibiCols.card ≤ vcKTilde G := by
      classical
      rcases Finset.eq_empty_or_nonempty topAlibiCols with hemp | ⟨v0, hv0⟩
      · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨r0, _⟩ := (Finset.mem_filter.mp hv0).2
        choose r hr using fun v : {v : Fin (vcNTilde G) // v ∈ topAlibiCols} =>
          (Finset.mem_filter.mp v.2).2
        let f : Fin (vcNTilde G) → Fin (vcKappa G) × Fin (vcCols G) := fun v =>
          if hv : v ∈ topAlibiCols then
            (r ⟨v, hv⟩, ⟨2 * v.val + 1, by show 2 * v.val + 1 < vcCols G; unfold vcCols; omega⟩)
          else (r0, ⟨0, by have := v0.isLt; show 0 < vcCols G; unfold vcCols; omega⟩)
        have hmaps : ∀ v ∈ topAlibiCols, f v ∈ S_alibi := by
          intro v hv
          dsimp only [f]; split_ifs
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr ⟨v, hv⟩⟩
        have hinj : Set.InjOn f (topAlibiCols : Set (Fin (vcNTilde G))) := by
          intro v₁ hv₁ v₂ hv₂ heq
          dsimp only [f] at heq
          split_ifs at heq with h1 h2
          · have hc := congrArg (fun p : Fin (vcKappa G) × Fin (vcCols G) => p.2.val) heq
            dsimp at hc
            exact Fin.ext (by omega)
          · exact False.elim (h2 hv₂)
          · exact False.elim (h1 hv₁)
          · exact False.elim (h1 hv₁)
        exact le_trans (Finset.card_le_card_of_injOn f hmaps hinj) hS_card
    have halibi_of_one : ∀ (i : Fin (vcRows G)) (v : Fin (vcNTilde G)),
        vcKappa G ≤ i.val →
        x (i, ⟨2 * v.val + 1, by unfold vcCols; omega⟩) = 1 →
        v ∈ topAlibiCols := by
      intro i v hi_ge hx1
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      let c1 : Fin (vcCols G) := ⟨2 * v.val, by unfold vcCols; omega⟩
      let c2 : Fin (vcCols G) := ⟨2 * v.val + 1, by unfold vcCols; omega⟩
      have hc_lt : c1.val + 1 < c2.val + 1 := by dsimp [c1, c2]; omega
      have hlex := hcov.2.2 (c1.val + 1) (c2.val + 1) (by omega) hc_lt c2.isLt
      have heven0 : ∀ r : Fin (vcRows G), vcKappa G ≤ r.val → x (r, c1) = 0 := by
        intro r hr_ge
        refine hxF.2.1 (r, c1) ?_
        unfold vcFixZero
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold vcIsFixedZero
        have hr_nlt : ¬ r.val < vcKappa G := by omega
        simp only [hr_nlt, ↓reduceDIte]
        split_ifs <;> simp [c1] <;> omega
      rcases hlex with hall | ⟨i0, hi01, hi0p, hp, hlt0⟩
      · have hsame := hall (i.val + 1) (by omega) i.isLt
        rw [toOneBased_eq, toOneBased_eq] at hsame
        have h0 : x (i, c1) = 0 := heven0 i hi_ge
        linarith
      · let hi0_fin : Fin (vcRows G) := ⟨i0 - 1, by omega⟩
        have hlt_i : i0 - 1 < i.val := by
          by_contra hge
          by_cases heq : i0 - 1 = i.val
          · have hi_eq : i.val + 1 = i0 := by omega
            rw [← hi_eq, toOneBased_eq x i c1, toOneBased_eq x i c2] at hlt0
            have h0 : x (i, c1) = 0 := heven0 i hi_ge
            linarith
          · have hilt : i.val + 1 < i0 := by omega
            have he := hp (i.val + 1) (by omega) hilt
            rw [toOneBased_eq, toOneBased_eq] at he
            have h0 : x (i, c1) = 0 := heven0 i hi_ge
            linarith
        have hbin1 := hcov.1 (hi0_fin, c1)
        have hbin2 := hcov.1 (hi0_fin, c2)
        have h1eq : toOneBased x i0 (c1.val + 1) = x (hi0_fin, c1) := by
          rw [← toOneBased_eq x hi0_fin c1, show hi0_fin.val + 1 = i0 from by dsimp [hi0_fin]; omega]
        have h2eq : toOneBased x i0 (c2.val + 1) = x (hi0_fin, c2) := by
          rw [← toOneBased_eq x hi0_fin c2, show hi0_fin.val + 1 = i0 from by dsimp [hi0_fin]; omega]
        rw [h1eq, h2eq] at hlt0
        have hx_i0_c1 : x (hi0_fin, c1) = 1 := by
          rcases hbin1 with h | h <;> rcases hbin2 with h' | h' <;> linarith
        have hx_i0_c2 : x (hi0_fin, c2) = 0 := by
          rcases hbin1 with h | h <;> rcases hbin2 with h' | h' <;> linarith
        have hi0_lt_k : hi0_fin.val < vcKappa G := by
          by_contra hge
          have := heven0 hi0_fin (by omega)
          linarith
        refine ⟨⟨hi0_fin.val, hi0_lt_k⟩, ⟨by dsimp [c2]; omega, ?_, hx_i0_c2⟩⟩
        convert hx_i0_c1 using 2
        exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    have hdummy_mem : ∀ t : Fin (vcExtra G), ⟨G.n + t.val, by unfold vcNTilde; omega⟩ ∈ topAlibiCols := by
      intro t
      let i : Fin (vcRows G) := ⟨vcKappa G + G.edges.length + t.val, by unfold vcRows; omega⟩
      have hsum := hcov.2.1 i
      have hex : ∃ c : Fin (vcCols G), x (i, c) = 1 := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ c : Fin (vcCols G), x (i, c) = 0 := fun c => by
          rcases hcov.1 (i, c) with h0 | h1
          · exact h0
          · exact False.elim (hnone c h1)
        have : ∑ c : Fin (vcCols G), x (i, c) = 0 := Finset.sum_eq_zero fun c _ => hall0 c
        linarith
      rcases hex with ⟨c, hc1⟩
      have hc_not0 : (i, c) ∉ vcFixZero G := fun hmem => by
        have := hxF.2.1 (i, c) hmem; linarith
      have hc_eq : c.val = 2 * (G.n + t.val) + 1 := by
        by_contra hne
        apply hc_not0
        unfold vcFixZero
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold vcIsFixedZero
        have h1 : ¬ i.val < vcKappa G := by dsimp [i]; omega
        have h2 : ¬ i.val < vcKappa G + G.edges.length := by dsimp [i]; omega
        simp only [h1, h2, ↓reduceDIte, decide_eq_true_eq]
        rw [show i.val - (vcKappa G + G.edges.length) = t.val from by dsimp [i]; omega]
        exact hne
      have hx1 : x (i, ⟨2 * (G.n + t.val) + 1, by unfold vcCols vcNTilde; omega⟩) = 1 := by
        convert hc1 using 2; exact Prod.ext rfl (Fin.ext hc_eq.symm)
      exact halibi_of_one i ⟨G.n + t.val, by unfold vcNTilde; omega⟩ (by dsimp [i]; omega) hx1
    let C : Finset (Fin G.n) := Finset.univ.filter fun u =>
      ⟨u.val, by unfold vcNTilde; omega⟩ ∈ topAlibiCols
    refine ⟨C, ?_, ?_⟩
    · let embL : Fin G.n → Fin (vcNTilde G) := fun u => ⟨u.val, by unfold vcNTilde; omega⟩
      let embR : Fin (vcExtra G) → Fin (vcNTilde G) := fun t => ⟨G.n + t.val, by unfold vcNTilde; omega⟩
      have hL_card : (C.image embL).card = C.card :=
        Finset.card_image_of_injective C fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)
      have hR_card : (Finset.univ.image embR).card = (Finset.univ : Finset (Fin (vcExtra G))).card :=
        Finset.card_image_of_injective _ fun a b h => Fin.ext (by
          have := congrArg Fin.val h; dsimp [embR] at this; omega)
      have hdisj : Disjoint (C.image embL) (Finset.univ.image embR) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨t, _, heq⟩
        have hv := congrArg Fin.val heq
        dsimp [embL, embR] at hv
        omega
      have hsub : C.image embL ∪ Finset.univ.image embR ⊆ topAlibiCols := by
        intro a ha
        rcases Finset.mem_union.mp ha with ha1 | ha2
        · rcases Finset.mem_image.mp ha1 with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
        · rcases Finset.mem_image.mp ha2 with ⟨t, _, rfl⟩
          exact hdummy_mem t
      have hcard_sum : C.card + vcExtra G ≤ topAlibiCols.card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hL_card, hR_card,
          Finset.card_univ, Fintype.card_fin] at h1
        exact h1
      have hk_eq : vcKTilde G = G.k + vcExtra G := by
        unfold vcExtra; have := vcK_le_kTilde G; omega
      omega
    · intro ed hed
      obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hed
      let i : Fin (vcRows G) := ⟨vcKappa G + idx, by unfold vcRows; omega⟩
      have hsum := hcov.2.1 i
      have hex : ∃ c : Fin (vcCols G), x (i, c) = 1 := by
        by_contra hnone
        push Not at hnone
        have hall0 : ∀ c : Fin (vcCols G), x (i, c) = 0 := fun c => by
          rcases hcov.1 (i, c) with h0 | h1
          · exact h0
          · exact False.elim (hnone c h1)
        have : ∑ c : Fin (vcCols G), x (i, c) = 0 := Finset.sum_eq_zero fun c _ => hall0 c
        linarith
      rcases hex with ⟨c, hc1⟩
      have hc_not0 : (i, c) ∉ vcFixZero G := fun hmem => by
        have := hxF.2.1 (i, c) hmem; linarith
      have hc_disj : c.val = 2 * G.edges[idx].1.val + 1 ∨ c.val = 2 * G.edges[idx].2.val + 1 := by
        by_contra hne
        push Not at hne
        apply hc_not0
        unfold vcFixZero
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold vcIsFixedZero
        have h1 : ¬ i.val < vcKappa G := by dsimp [i]; omega
        have h2 : i.val < vcKappa G + G.edges.length := by dsimp [i]; omega
        simp only [h1, ↓reduceDIte, h2, decide_eq_true_eq]
        change ↑c ≠ 2 * (G.edges[i.val - vcKappa G]'(by omega)).1.val + 1 ∧
          ↑c ≠ 2 * (G.edges[i.val - vcKappa G]'(by omega)).2.val + 1
        have hge : G.edges[i.val - vcKappa G]'(by omega) = G.edges[idx] := by
          congr 1; dsimp [i]; omega
        rw [hge]
        exact hne
      rcases hc_disj with hc1_eq | hc2_eq
      · left; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, halibi_of_one i ⟨G.edges[idx].1.val, by unfold vcNTilde; omega⟩
          (by dsimp [i]; omega) (by convert hc1 using 2; exact Prod.ext rfl (Fin.ext hc1_eq.symm))⟩
      · right; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, halibi_of_one i ⟨G.edges[idx].2.val, by unfold vcNTilde; omega⟩
          (by dsimp [i]; omega) (by convert hc1 using 2; exact Prod.ext rfl (Fin.ext hc2_eq.symm))⟩
  · rintro ⟨C0, hC0_card, hC0_cov⟩
    obtain ⟨C, hC0_sub, hC_card⟩ := finset_pad_card G.k G.hk C0 hC0_card
    let embL : Fin G.n → Fin (vcNTilde G) := fun u => ⟨u.val, by unfold vcNTilde; omega⟩
    let embR : Fin (vcExtra G) → Fin (vcNTilde G) := fun t => ⟨G.n + t.val, by unfold vcNTilde; omega⟩
    let A : Finset (Fin (vcNTilde G)) := C.image embL ∪ Finset.univ.image embR
    have hL_card : (C.image embL).card = C.card :=
      Finset.card_image_of_injective C fun a b h => Fin.ext (by have := congrArg Fin.val h; exact this)
    have hR_card : (Finset.univ.image embR).card = (Finset.univ : Finset (Fin (vcExtra G))).card :=
      Finset.card_image_of_injective _ fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp [embR] at this; omega)
    have hA_disj : Disjoint (C.image embL) (Finset.univ.image embR) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t, _, heq⟩
      have := congrArg Fin.val heq; dsimp [embL, embR] at this; omega
    have hA_card : A.card = vcKTilde G := by
      rw [Finset.card_union_of_disjoint hA_disj, hL_card, hR_card,
        Finset.card_univ, Fintype.card_fin, hC_card]
      unfold vcExtra; have := vcK_le_kTilde G; omega
    let blockIdx : Fin (vcCols G) → ℕ := fun c =>
      (A.filter fun a : Fin (vcNTilde G) => 2 * a.val + 1 ≤ c.val).card
    have hblock_le : ∀ c : Fin (vcCols G), blockIdx c ≤ vcKTilde G := fun c =>
      hA_card ▸ Finset.card_filter_le A _
    have hblock_mono : ∀ {c₁ c₂ : Fin (vcCols G)}, c₁ ≤ c₂ → blockIdx c₁ ≤ blockIdx c₂ := by
      intro c₁ c₂ hc
      refine Finset.card_le_card fun a ha => ?_
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, le_trans ha.2 (Fin.le_def.mp hc)⟩
    have hblock_step_one : ∀ v ∈ A, ∀ c₁ : Fin (vcCols G), c₁.val < 2 * v.val + 1 →
        blockIdx c₁ < blockIdx ⟨2 * v.val + 1, by have := v.isLt; unfold vcCols; omega⟩ := by
      intro v hvA c₁ hc₁
      refine Finset.card_lt_card ⟨fun a ha => ?_, ?_⟩
      · rw [Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, le_trans ha.2 (le_of_lt hc₁)⟩
      · intro hsub
        have hmem : v ∈ A.filter fun a => 2 * a.val + 1 ≤ 2 * v.val + 1 :=
          Finset.mem_filter.mpr ⟨hvA, le_rfl⟩
        have h2 := (Finset.mem_filter.mp (hsub hmem)).2
        omega
    let x : FullIdx (vcRows G) (vcCols G) → ℚ := fun e =>
      if e.1.val < vcKappa G then
        if Nat.testBit (vcKTilde G - blockIdx e.2) (vcKappa G - 1 - e.1.val) then 1 else 0
      else if vcIsFixedZero G e then 0
      else if ∃ v ∈ A, e.2.val = 2 * v.val + 1 then 1 else 0
    refine ⟨x, ⟨subset_convexHull ℚ _ ?_, ⟨fun e => ?_, fun e he => ?_, fun e he => by cases he⟩⟩, ?_⟩
    · refine ⟨fun e => ?_, fun i => ?_, fun j₁ j₂ hj1 hj12 hj2q => ?_⟩
      · dsimp [x]; split_ifs <;> simp
      · by_cases hi_k : i.val < vcKappa G
        · have hk_pos : 1 ≤ vcKappa G := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_k
          have hnt_pos : 1 ≤ vcNTilde G := by
            unfold vcNTilde vcExtra vcKTilde
            have hpow : 2 ≤ 2 ^ vcKappa G := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ vcKappa G := Nat.pow_le_pow_right (by decide) hk_pos
            by_cases hkn : G.k = 0
            · unfold vcKappa at hk_pos; rw [hkn] at hk_pos; simp at hk_pos
            · have := G.hk; omega
          let c0 : Fin (vcCols G) := ⟨0, by unfold vcCols; omega⟩
          have hb0 : blockIdx c0 = 0 := by
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro a _; dsimp [c0]; omega
          have hbit1 : Nat.testBit (vcKTilde G - blockIdx c0) (vcKappa G - 1 - i.val) = true := by
            rw [hb0, Nat.sub_zero]
            exact nat_testBit_two_pow_sub_one (vcKappa G) (vcKappa G - 1 - i.val) (by omega)
          have hxc0 : x (i, c0) = 1 := by dsimp [x]; simp [hi_k, hbit1]
          have hnn : ∀ c : Fin (vcCols G), 0 ≤ x (i, c) := fun c => by
            dsimp [x]; split_ifs <;> norm_num
          calc (1 : ℚ) = x (i, c0) := hxc0.symm
            _ ≤ ∑ c : Fin (vcCols G), x (i, c) :=
                Finset.single_le_sum (fun c _ => hnn c) (Finset.mem_univ c0)
        · by_cases hi_e : i.val < vcKappa G + G.edges.length
          · let ed := G.edges[i.val - vcKappa G]'(by omega)
            have hed_mem : ed ∈ G.edges := List.getElem_mem _
            have hcov_e : ed.1 ∈ C ∨ ed.2 ∈ C := by
              rcases hC0_cov ed hed_mem with h1 | h2
              · exact Or.inl (hC0_sub h1)
              · exact Or.inr (hC0_sub h2)
            have hnn : ∀ c : Fin (vcCols G), 0 ≤ x (i, c) := fun c => by
              dsimp [x]; split_ifs <;> norm_num
            rcases hcov_e with huC | hwC
            · let c : Fin (vcCols G) := ⟨2 * ed.1.val + 1, by unfold vcCols vcNTilde; omega⟩
              have hnot0 : vcIsFixedZero G (i, c) = false := by
                unfold vcIsFixedZero
                simp only [hi_k, ↓reduceDIte, hi_e, decide_eq_false_iff_not]
                exact fun hne => hne.1 rfl
              have huA : embL ed.1 ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ huC)
              have hxc : x (i, c) = 1 := by
                dsimp [x]
                simp only [hi_k, ↓reduceIte, hnot0, Bool.false_eq_true]
                exact ite_eq_left_iff.mpr fun hno => False.elim (hno ⟨embL ed.1, huA, rfl⟩)
              calc (1 : ℚ) = x (i, c) := hxc.symm
                _ ≤ ∑ c' : Fin (vcCols G), x (i, c') :=
                    Finset.single_le_sum (fun c' _ => hnn c') (Finset.mem_univ c)
            · let c : Fin (vcCols G) := ⟨2 * ed.2.val + 1, by unfold vcCols vcNTilde; omega⟩
              have hnot0 : vcIsFixedZero G (i, c) = false := by
                unfold vcIsFixedZero
                simp only [hi_k, ↓reduceDIte, hi_e, decide_eq_false_iff_not]
                exact fun hne => hne.2 rfl
              have hwA : embL ed.2 ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hwC)
              have hxc : x (i, c) = 1 := by
                dsimp [x]
                simp only [hi_k, ↓reduceIte, hnot0, Bool.false_eq_true]
                exact ite_eq_left_iff.mpr fun hno => False.elim (hno ⟨embL ed.2, hwA, rfl⟩)
              calc (1 : ℚ) = x (i, c) := hxc.symm
                _ ≤ ∑ c' : Fin (vcCols G), x (i, c') :=
                    Finset.single_le_sum (fun c' _ => hnn c') (Finset.mem_univ c)
          · let t := i.val - (vcKappa G + G.edges.length)
            have ht_lt : t < vcExtra G := by dsimp [t]; have := i.isLt; unfold vcRows at this; omega
            let c : Fin (vcCols G) := ⟨2 * (G.n + t) + 1, by unfold vcCols vcNTilde; omega⟩
            have hnot0 : vcIsFixedZero G (i, c) = false := by
              unfold vcIsFixedZero
              simp only [hi_k, ↓reduceDIte, hi_e, decide_eq_false_iff_not, not_not]; rfl
            have htA : embR ⟨t, ht_lt⟩ ∈ A :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            have hxc : x (i, c) = 1 := by
              dsimp [x]
              simp only [hi_k, ↓reduceIte, hnot0, Bool.false_eq_true]
              exact ite_eq_left_iff.mpr fun hno => False.elim (hno ⟨embR ⟨t, ht_lt⟩, htA, rfl⟩)
            have hnn : ∀ c' : Fin (vcCols G), 0 ≤ x (i, c') := fun c' => by
              dsimp [x]; split_ifs <;> norm_num
            calc (1 : ℚ) = x (i, c) := hxc.symm
              _ ≤ ∑ c' : Fin (vcCols G), x (i, c') :=
                  Finset.single_le_sum (fun c' _ => hnn c') (Finset.mem_univ c)
      · let c₁ : Fin (vcCols G) := ⟨j₁ - 1, by omega⟩
        let c₂ : Fin (vcCols G) := ⟨j₂ - 1, by omega⟩
        have hc12 : c₁ < c₂ := Fin.lt_def.mpr (by dsimp [c₁, c₂]; omega)
        have hble : blockIdx c₁ ≤ blockIdx c₂ := hblock_mono (le_of_lt hc12)
        by_cases hblt : blockIdx c₁ < blockIdx c₂
        · have hn_lt : vcKTilde G - blockIdx c₂ < vcKTilde G - blockIdx c₁ := by
            have := hblock_le c₁; have := hblock_le c₂; omega
          have hn_bd : vcKTilde G - blockIdx c₁ < 2 ^ vcKappa G := by
            unfold vcKTilde; have := Nat.two_pow_pos (vcKappa G); omega
          obtain ⟨b, hb_lt, hbagree, hb1, hb0⟩ :=
            nat_lt_msb_diff (vcKappa G) (vcKTilde G - blockIdx c₁) (vcKTilde G - blockIdx c₂) hn_lt hn_bd
          let i0 : ℕ := vcKappa G - b
          have hi0_1 : 1 ≤ i0 := by omega
          have hi0_p : i0 ≤ vcRows G := by unfold vcRows; omega
          refine Or.inr ⟨i0, hi0_1, hi0_p, ?_, ?_⟩
          · intro r hr1 hrlt
            have hr_k : r - 1 < vcKappa G := by omega
            have hbr : b < vcKappa G - 1 - (r - 1) := by omega
            have hlt_k : vcKappa G - 1 - (r - 1) < vcKappa G := by omega
            have heq_bit := hbagree (vcKappa G - 1 - (r - 1)) hbr hlt_k
            rw [toOneBased_sub x hr1 (by unfold vcRows; omega) hj1 (by omega),
              toOneBased_sub x hr1 (by unfold vcRows; omega) (by omega) hj2q]
            change x (⟨r - 1, _⟩, c₁) = x (⟨r - 1, _⟩, c₂)
            dsimp [x]
            simp only [hr_k, ↓reduceIte, heq_bit]
          · rw [toOneBased_sub x hi0_1 hi0_p hj1 (by omega),
              toOneBased_sub x hi0_1 hi0_p (by omega) hj2q]
            change x (⟨i0 - 1, _⟩, c₂) < x (⟨i0 - 1, _⟩, c₁)
            dsimp [x]
            have hi0_k : i0 - 1 < vcKappa G := by omega
            have hib : vcKappa G - 1 - (i0 - 1) = b := by omega
            simp only [hi0_k, ↓reduceIte, hib, hb1, hb0]
            norm_num
        · have hbeq : blockIdx c₁ = blockIdx c₂ := by omega
          have hc2_0 : ∀ r : Fin (vcRows G), vcKappa G ≤ r.val → x (r, c₂) = 0 := by
            intro r hrk
            dsimp [x]
            have hrn : ¬ r.val < vcKappa G := by omega
            simp only [hrn, ↓reduceIte]
            split_ifs with hz hex
            · rfl
            · exfalso
              rcases hex with ⟨v, hvA, hvc2⟩
              have hc1_lt : c₁.val < 2 * v.val + 1 := by have := Fin.lt_def.mp hc12; omega
              have hlt_b := hblock_step_one v hvA c₁ hc1_lt
              have hc2_eq : ⟨2 * v.val + 1, by have := v.isLt; unfold vcCols; omega⟩ = c₂ := Fin.ext hvc2.symm
              rw [hc2_eq] at hlt_b
              omega
            · rfl
          by_cases hex1 : ∃ r : Fin (vcRows G), vcKappa G ≤ r.val ∧ x (r, c₁) = 1
          · obtain ⟨r_min, hr_min_ge, hr_min_1⟩ :=
              Nat.find_spec (p := fun r => ∃ hr : r < vcRows G, vcKappa G ≤ r ∧
                x (⟨r, hr⟩, c₁) = 1) (by
                  rcases hex1 with ⟨r, hr1, hr2⟩
                  exact ⟨r.val, r.isLt, hr1, hr2⟩)
            let r0 := Nat.find (p := fun r => ∃ hr : r < vcRows G, vcKappa G ≤ r ∧
              x (⟨r, hr⟩, c₁) = 1) (by
                rcases hex1 with ⟨r, hr1, hr2⟩
                exact ⟨r.val, r.isLt, hr1, hr2⟩)
            refine Or.inr ⟨r0 + 1, by omega, by omega, ?_, ?_⟩
            · intro r hr1 hrlt
              have hr_lt : r - 1 < vcRows G := by omega
              rw [toOneBased_sub x hr1 (by omega) hj1 (by omega),
                toOneBased_sub x hr1 (by omega) (by omega) hj2q]
              change x (⟨r - 1, hr_lt⟩, c₁) = x (⟨r - 1, hr_lt⟩, c₂)
              by_cases hr_k : r - 1 < vcKappa G
              · dsimp [x]; simp only [hr_k, ↓reduceIte, hbeq]
              · have h0_1 : x (⟨r - 1, hr_lt⟩, c₁) = 0 := by
                  have hnot1 : x (⟨r - 1, hr_lt⟩, c₁) ≠ 1 := fun h1 =>
                    Nat.find_min (p := fun r => ∃ hr : r < vcRows G, vcKappa G ≤ r ∧
                      x (⟨r, hr⟩, c₁) = 1) _ (by omega) ⟨hr_lt, by omega, h1⟩
                  dsimp [x] at hnot1 ⊢; split_ifs at hnot1 ⊢ <;> simp_all
                have h0_2 := hc2_0 ⟨r - 1, hr_lt⟩ (show vcKappa G ≤ r - 1 by omega)
                linarith
            · rw [toOneBased_sub x (by omega) (by omega) hj1 (by omega),
                toOneBased_sub x (by omega) (by omega) (by omega) hj2q]
              change x (⟨r0, r_min⟩, c₂) < x (⟨r0, r_min⟩, c₁)
              rw [hr_min_1, hc2_0 ⟨r0, r_min⟩ hr_min_ge]
              norm_num
          · push Not at hex1
            left
            intro r hr1 hrp
            have hr_lt : r - 1 < vcRows G := by omega
            rw [toOneBased_sub x hr1 hrp hj1 (by omega),
              toOneBased_sub x hr1 hrp (by omega) hj2q]
            change x (⟨r - 1, hr_lt⟩, c₁) = x (⟨r - 1, hr_lt⟩, c₂)
            by_cases hr_k : r - 1 < vcKappa G
            · dsimp [x]; simp only [hr_k, ↓reduceIte, hbeq]
            · have h0_1 : x (⟨r - 1, hr_lt⟩, c₁) = 0 := by
                have := hex1 ⟨r - 1, hr_lt⟩ (show vcKappa G ≤ r - 1 by omega)
                dsimp [x] at this ⊢; split_ifs at this ⊢ <;> simp_all
              have h0_2 := hc2_0 ⟨r - 1, hr_lt⟩ (show vcKappa G ≤ r - 1 by omega)
              linarith
    · dsimp [x]; split_ifs <;> constructor <;> norm_num
    · unfold vcFixZero at he
      rw [Finset.mem_filter] at he
      dsimp [x]
      have hnk : ¬ e.1.val < vcKappa G := by
        intro hk; unfold vcIsFixedZero at he; simp [hk] at he
      simp only [hnk, ↓reduceIte, he.2, ↓reduceIte]
    · intro e; dsimp [x]; split_ifs <;> simp

end CoveringOrbitopeAndTheorem5

/-! ## Section 4: Machine-Checked Errata Refutations (`[KaibelPP11-E1..E3, P2-1]`) -/

section ErrataRefutations

/-- Buggy Phase-1 `1`-fixing helper skipping row `1` (`2 ≤ i ≤ p`, omitting explicit `(1, 1)`
initialization, `[KaibelPP11-E1]`, raw Algorithm 1). -/
def rawPhase1I1 {p q : ℕ} (_hpq : q ≤ p) (_hq : 1 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) : Finset (Idx p q) :=
  let I0' := I₀ ∪ Finset.univ.filter fun e : Idx p q => alphaVal p q I₀ e.row < e.col
  let I1_forced := ((Finset.Icc 2 p).filter fun i =>
    (I0' ∩ rowSet p q i).card = qBound q i - 1).biUnion fun i => rowSet p q i \ I0'
  I₁ ∪ I1_forced

/-- **`[KaibelPP11-E1]` Refutation:** On `p = 2, q = 2, I₀ = ∅, I₁ = ∅`, raw Algorithm 1 omits
`(1, 1)` from `I₁⋆`, whereas every partitioning matrix satisfies `x (1, 1) = 1` and
`orbitopalFixMemo` includes `(1, 1)` in `I₁⋆`. -/
theorem erratum_E1_rawAlg1_misses_1_1 :
    let e11 : Idx 2 2 := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, by omega⟩
    e11 ∉ rawPhase1I1 (p := 2) (q := 2) le_rfl (by omega) ∅ ∅ ∧
    e11 ∈ fixOne (PartitioningOrbitope 2 2) (cubeFace (∅ : Finset (Idx 2 2)) ∅) ∧
    (∃ I₀S I₁S st, orbitopalFixMemo (p := 2) (q := 2) le_rfl (by omega) ∅ ∅ =
      some (I₀S, I₁S, st) ∧ e11 ∈ I₁S) := by
  let e11 : Idx 2 2 := ⟨1, 1, le_rfl, by omega, le_rfl, le_rfl, by omega⟩
  refine ⟨by decide, ?_, ?_⟩
  · rw [mem_fixOne]
    intro x hx
    have hxMat := (partitioningOrbitope_binary_eq 2 2).subset ⟨hx.1.1, hx.2⟩
    have hrow := hxMat.2 1 le_rfl (by omega)
    have hset : rowSet 2 2 1 = {e11} := by
      ext u; rw [mem_rowSet, Finset.mem_singleton]
      constructor
      · intro hu; exact Idx.ext hu
          (by have := u.col_pos; have := u.col_le_row; dsimp [e11]; omega)
      · rintro rfl; rfl
    rw [hset, Finset.sum_singleton] at hrow
    exact hrow
  · have hvalid : ValidPartFix 2 2 (∅ : Finset (Idx 2 2)) ∅ := by
      refine ⟨fun i hi1 hip => ?_, fun e he => by cases he⟩
      rw [Finset.empty_inter, Finset.card_empty]
      exact Nat.zero_le _
    obtain ⟨I₀S, I₁S, st, hsome⟩ : ∃ I₀S I₁S st,
        orbitopalFixMemo (p := 2) (q := 2) le_rfl (by omega) ∅ ∅ = some (I₀S, I₁S, st) := by
      have hne_fix : FixFace (PartitioningOrbitope 2 2) (cubeFace (∅ : Finset (Idx 2 2)) ∅) ≠ ∅ := by
        rw [ne_eq, fixFace_empty_iff, (prop1_empty_iff le_rfl (by omega) hvalid).1]
        rintro ⟨i, hi1, hip, hlt⟩
        have h1 : i = 1 ∨ i = 2 := by omega
        rcases h1 with rfl | rfl <;> revert hlt <;> decide
      rcases hopt : orbitopalFixMemo (p := 2) (q := 2) le_rfl (by omega) ∅ ∅ with _ | ⟨a, b, c⟩
      · exact absurd ((orbitopalFixMemo_correct le_rfl (by omega) hvalid).1.mp hopt) hne_fix
      · exact ⟨a, b, c, rfl⟩
    refine ⟨I₀S, I₁S, st, hsome, ?_⟩
    have hcorr := (orbitopalFixMemo_correct le_rfl (by omega) hvalid).2 I₀S I₁S st hsome
    have he11_fix : e11 ∈ fixOne (PartitioningOrbitope 2 2) (cubeFace (∅ : Finset (Idx 2 2)) ∅) := by
      rw [mem_fixOne]
      intro x hx
      have hxMat := (partitioningOrbitope_binary_eq 2 2).subset ⟨hx.1.1, hx.2⟩
      have hrow := hxMat.2 1 le_rfl (by omega)
      have hset : rowSet 2 2 1 = {e11} := by
        ext u; rw [mem_rowSet, Finset.mem_singleton]
        constructor
        · intro hu; exact Idx.ext hu
            (by have := u.col_pos; have := u.col_le_row; dsimp [e11]; omega)
        · rintro rfl; rfl
      rw [hset, Finset.sum_singleton] at hrow
      exact hrow
    have hnonempty : (PartitioningOrbitope 2 2 ∩ cubeFace (∅ : Finset (Idx 2 2)) ∅ ∩
        binaryPoints (Idx 2 2)).Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, ← fixFace_empty_iff]
      intro h
      rw [← (orbitopalFixMemo_correct le_rfl (by omega) hvalid).1, hsome] at h
      cases h
    rw [fixFace_eq_cubeFace hnonempty] at hcorr
    have heq1 := ((cubeFace_eq_iff (fixZero_disjoint_fixOne hnonempty) hcorr.2.1).mp hcorr.1).2
    rw [← heq1]
    exact he11_fix

/-- **`[KaibelPP11-P2-1]` Refutation:** On `p = 4, q = 3, I₀ = {(3, 3)}`, both `2` and `4` lie
in `Γ(I₀)` (`2 < 4`), yet `α_4(insert (2, 2) I₀) = 3 > 2 = α_4(insert (4, 3) I₀)`, refuting
Theorem 4's published monotonicity claim `β_i ≤ β'_i` across scan iterations. -/
theorem erratum_P2_1_beta_monotone_refuted :
    let I₀ : Finset (Idx 4 3) := {⟨3, 3, by omega, by omega, by omega, by omega, by omega⟩}
    let e22 : Idx 4 3 := ⟨2, 2, by omega, by omega, by omega, by omega, by omega⟩
    let e43 : Idx 4 3 := ⟨4, 3, by omega, by omega, by omega, by omega, by omega⟩
    2 ∈ gammaSet 4 3 I₀ ∧
    4 ∈ gammaSet 4 3 I₀ ∧
    alphaVal 4 3 (insert e22 I₀) 4 = 3 ∧
    alphaVal 4 3 (insert e43 I₀) 4 = 2 := by
  decide

/-- Buggy Phase-2 loop step overwriting `acc.1` instead of taking union (`[KaibelPP11-E2]`,
Algorithm 1 Line 21 bug). -/
def rawLine21Step (p q : ℕ) (hq : 1 ≤ q) (I₀ : Finset (Idx p q))
    (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q) (s : ℕ) :
    Finset (Idx p q) × Finset (Idx p q) × MemoState p q :=
  if hcond : 2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q I₀ ∧ 2 ≤ alphaVal p q I₀ s ∧
      muVal p q I₀ s < alphaVal p q I₀ s then
    let αs := alphaVal p q I₀ s
    have hα_le_s : αs ≤ s := alphaVal_le_row p q I₀ hq (by omega)
    have hα_le_q : αs ≤ q := alphaVal_le_q p q I₀ hq (by omega)
    let res := memoProbe p q I₀ (p - s) s (αs - 1) (by omega) hcond.2.1 (by omega)
      (by omega) (by omega) acc.2.2
    if res.1 then
      let eS : Idx p q := ⟨s, αs, by omega, hcond.2.1, by omega, hα_le_s, hα_le_q⟩
      ((rowSet p q s).erase eS, insert eS acc.2.1, res.2)
    else (acc.1, acc.2.1, res.2)
  else acc

/-- Buggy Algorithm 1 with Line-21 overwrite (`[KaibelPP11-E2]`). -/
def rawLine21Fix {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) : Option (Finset (Idx p q) × Finset (Idx p q) × ℕ) :=
  match orbitopalPhase1 hpq hq I₀ I₁ with
  | none => none
  | some (I0p1, I1p1) =>
    let finalAcc := (List.range' 2 (p - 1)).foldl (rawLine21Step p q hq I₀)
      (I0p1, I1p1, MemoState.init p q)
    some (finalAcc.1, finalAcc.2.1, finalAcc.2.2.steps)

/-- **`[KaibelPP11-E2]` Refutation:** On `p = 3, q = 3`, `I₀ = {(3, 1), (3, 2)}`, `I₁ = ∅`,
Step 20 succeeds at `s = 2`, so overwriting `I₀⋆` at Line 21 drops `(3, 1) ∈ I₀ ⊆ fixZero`,
whereas repaired `orbitopalFixMemo` retains `(3, 1) ∈ I₀⋆`. -/
theorem erratum_E2_line21_overwrite_refuted :
    let e31 : Idx 3 3 := ⟨3, 1, by omega, by omega, by omega, by omega, by omega⟩
    let e32 : Idx 3 3 := ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩
    let I₀ : Finset (Idx 3 3) := {e31, e32}
    (∃ I₀R I₁R stR, rawLine21Fix (p := 3) (q := 3) le_rfl (by omega) I₀ ∅ =
        some (I₀R, I₁R, stR) ∧ e31 ∉ I₀R) ∧
    (∃ I₀S I₁S stS, orbitopalFixMemo (p := 3) (q := 3) le_rfl (by omega) I₀ ∅ =
        some (I₀S, I₁S, stS) ∧ e31 ∈ I₀S) := by
  let e31 : Idx 3 3 := ⟨3, 1, by omega, by omega, by omega, by omega, by omega⟩
  let e32 : Idx 3 3 := ⟨3, 2, by omega, by omega, by omega, by omega, by omega⟩
  let I₀ : Finset (Idx 3 3) := {e31, e32}
  have h1 : (rawLine21Fix (p := 3) (q := 3) le_rfl (by omega) I₀ ∅).map
      (fun r => decide (e31 ∉ r.1)) = some true := by decide
  have h2 : (orbitopalFixMemo (p := 3) (q := 3) le_rfl (by omega) I₀ ∅).map
      (fun r => decide (e31 ∈ r.1)) = some true := by decide
  constructor
  · rcases hraw : rawLine21Fix (p := 3) (q := 3) le_rfl (by omega) I₀ ∅ with
        _ | ⟨I₀R, I₁R, stR⟩
    · rw [hraw] at h1; cases h1
    · rw [hraw] at h1; simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h1
      exact ⟨I₀R, I₁R, stR, rfl, h1⟩
  · rcases hmem : orbitopalFixMemo (p := 3) (q := 3) le_rfl (by omega) I₀ ∅ with
        _ | ⟨I₀S, I₁S, stS⟩
    · rw [hmem] at h2; cases h2
    · rw [hmem] at h2; simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h2
      exact ⟨I₀S, I₁S, stS, rfl, h2⟩

/-- Buggy Theorem-4 memoization caching ONLY `red` cells and leaving `green` cells `white`
(`[KaibelPP11-E3]`). -/
def greenOnlyProbe (p q : ℕ) (I₀ : Finset (Idx p q)) :
    (d i j : ℕ) → (h1 : 1 ≤ i) → (hip : i ≤ p) → (hj1 : 1 ≤ j) → (hjr : j ≤ i) →
    (hjq : j ≤ q) → MemoState p q → Bool × MemoState p q
  | 0, i, j, h1, hip, hj1, hjr, hjq, st =>
    let e : Idx p q := ⟨i, j, h1, hip, hj1, hjr, hjq⟩
    match st.color e with
    | MemoColor.red => (true, st)
    | _ =>
      let res := decide (j < muVal p q I₀ i)
      let c := if res then MemoColor.red else st.color e
      (res, ⟨fun u => if u = e then c else st.color u, st.steps + 1⟩)
  | d + 1, i, j, h1, hip, hj1, hjr, hjq, st =>
    let e : Idx p q := ⟨i, j, h1, hip, hj1, hjr, hjq⟩
    match st.color e with
    | MemoColor.red => (true, st)
    | _ =>
      if decide (j < muVal p q I₀ i) then
        (true, ⟨fun u => if u = e then MemoColor.red else st.color u, st.steps + 1⟩)
      else if hilt : i < p then
        let j' := nextCol p q I₀ i j
        have hb := nextCol_bounds I₀ hj1 hjr hjq
        let resSt := greenOnlyProbe p q I₀ d (i + 1) j' (by omega) hilt hb.1 hb.2.1
          (le_trans hb.2.2 (Nat.min_le_right _ _)) st
        let c := if resSt.1 then MemoColor.red else resSt.2.color e
        (resSt.1, ⟨fun u => if u = e then c else resSt.2.color u, resSt.2.steps + 1⟩)
      else
        (false, ⟨st.color, st.steps + 1⟩)

/-- Buggy single-row step using `greenOnlyProbe`. -/
def greenOnlyStep (p q : ℕ) (hq : 1 ≤ q) (I₀ : Finset (Idx p q))
    (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q) (s : ℕ) :
    Finset (Idx p q) × Finset (Idx p q) × MemoState p q :=
  if hcond : 2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q I₀ ∧ 2 ≤ alphaVal p q I₀ s ∧
      muVal p q I₀ s < alphaVal p q I₀ s then
    let αs := alphaVal p q I₀ s
    have hα_le_s : αs ≤ s := alphaVal_le_row p q I₀ hq (by omega)
    have hα_le_q : αs ≤ q := alphaVal_le_q p q I₀ hq (by omega)
    let res := greenOnlyProbe p q I₀ (p - s) s (αs - 1) (by omega) hcond.2.1 (by omega)
      (by omega) (by omega) acc.2.2
    if res.1 then
      let eS : Idx p q := ⟨s, αs, by omega, hcond.2.1, by omega, hα_le_s, hα_le_q⟩
      (acc.1 ∪ (rowSet p q s).erase eS, insert eS acc.2.1, res.2)
    else (acc.1, acc.2.1, res.2)
  else acc

/-- Buggy red-only memoized fixing (`[KaibelPP11-E3]`). -/
def greenOnlyFixMemo {p q : ℕ} (hpq : q ≤ p) (hq : 1 ≤ q)
    (I₀ I₁ : Finset (Idx p q)) : Option (Finset (Idx p q) × Finset (Idx p q) × ℕ) :=
  match orbitopalPhase1 hpq hq I₀ I₁ with
  | none => none
  | some (I0p1, I1p1) =>
    let finalAcc := (List.range' 2 (p - 1)).foldl (greenOnlyStep p q hq I₀)
      (I0p1, I1p1, MemoState.init p q)
    some (finalAcc.1, finalAcc.2.1, finalAcc.2.2.steps)

private theorem empty_idxMem_false {p q i j : ℕ} :
    idxMem p q (∅ : Finset (Idx p q)) i j = false := by
  unfold idxMem; split_ifs <;> simp

private theorem empty_muVal_eq_one {p q i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hip : i ≤ p) :
    muVal p q (∅ : Finset (Idx p q)) i = 1 := by
  have hP1 : ((∅ : Finset (Idx p q)) ∩ rowSet p q i).card ≤ qBound q i - 1 := by
    rw [Finset.empty_inter, Finset.card_empty]; exact Nat.zero_le _
  have hms := muVal_spec hq hi1 hip hP1
  have hle : muVal p q (∅ : Finset (Idx p q)) i ≤ 1 := by
    by_contra hgt
    have ht := hms.2.2.2.2 1 le_rfl (by omega)
    rw [empty_idxMem_false] at ht
    cases ht
  have hge := hms.2.1
  omega

private theorem empty_alphaVal_eq {p q : ℕ} (hq : 1 ≤ q) :
    ∀ {i : ℕ}, 1 ≤ i → alphaVal p q (∅ : Finset (Idx p q)) i = qBound q i
  | 0, hi => by omega
  | 1, _ => by unfold qBound alphaVal; omega
  | m + 2, _ => by
    have ih' := empty_alphaVal_eq (p := p) hq (i := m + 1) (by omega)
    change (if alphaVal p q ∅ (m + 1) = qBound q (m + 2) ∨
        idxMem p q ∅ (m + 2) (alphaVal p q ∅ (m + 1) + 1) = true then
      alphaVal p q ∅ (m + 1) else alphaVal p q ∅ (m + 1) + 1) = qBound q (m + 2)
    rw [ih', empty_idxMem_false]
    simp only [Bool.false_eq_true, or_false]
    by_cases hmq : m + 1 < q
    · have h1 : qBound q (m + 1) = m + 1 := by unfold qBound; exact min_eq_left (by omega)
      have h2 : qBound q (m + 2) = m + 2 := by unfold qBound; exact min_eq_left (by omega)
      rw [h1, h2]
      exact ite_eq_right_iff.mpr fun h => by omega
    · have h1 : qBound q (m + 1) = q := by unfold qBound; exact min_eq_right (by omega)
      have h2 : qBound q (m + 2) = q := by unfold qBound; exact min_eq_right (by omega)
      rw [h1, h2]
      exact ite_eq_left_iff.mpr fun h => False.elim (h rfl)

private theorem empty_mem_gamma_iff {p q i : ℕ} (hq : 1 ≤ q) (hi1 : 1 ≤ i) (hip : i ≤ p) :
    i ∈ gammaSet p q (∅ : Finset (Idx p q)) ↔ i ≤ q := by
  rw [mem_gammaSet]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, rfl | ⟨hi2, hinc⟩⟩
    · exact hq
    · rw [empty_alphaVal_eq hq (by omega), empty_alphaVal_eq hq (by omega)] at hinc
      unfold qBound at hinc; omega
  · intro hiq
    refine ⟨hi1, hip, ?_⟩
    by_cases hi1' : i = 1
    · exact Or.inl hi1'
    · right; refine ⟨by omega, ?_⟩
      rw [empty_alphaVal_eq hq (by omega), empty_alphaVal_eq hq (by omega)]
      unfold qBound; omega

private theorem greenOnlyProbe_empty_chain {p q : ℕ} (hq : 2 ≤ q) (hpq : q ≤ p) :
    ∀ (d i j : ℕ) (h1 : 1 ≤ i) (hip : i ≤ p) (hj1 : 1 ≤ j) (hjr : j ≤ i) (hjq : j ≤ q)
      (_hd : d = p - i) (st : MemoState p q),
    (∀ u : Idx p q, st.color u = MemoColor.white) →
    greenOnlyProbe p q (∅ : Finset (Idx p q)) d i j h1 hip hj1 hjr hjq st =
      (false, ⟨fun _ => MemoColor.white, st.steps + d + 1⟩)
  | 0, i, j, h1, hip, hj1, hjr, hjq, hd, st, hw => by
    have hm1 := empty_muVal_eq_one (p := p) (q := q) (by omega) h1 hip
    dsimp only [greenOnlyProbe]
    rw [hw]
    simp only [hm1, show decide (j < 1) = false from by rw [decide_eq_false_iff_not]; omega,
      Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, MemoState.mk.injEq, true_and, and_true]
    ext u; split_ifs <;> simp [hw u]
  | d + 1, i, j, h1, hip, hj1, hjr, hjq, hd, st, hw => by
    have hilt : i < p := by omega
    have hm1 := empty_muVal_eq_one (p := p) (q := q) (by omega) h1 hip
    dsimp only [greenOnlyProbe]
    rw [hw]
    simp only [hm1, show decide (j < 1) = false from by rw [decide_eq_false_iff_not]; omega,
      Bool.false_eq_true, ↓reduceIte, hilt, ↓reduceDIte]
    have hb := nextCol_bounds (∅ : Finset (Idx p q)) hj1 hjr hjq
    have ih := greenOnlyProbe_empty_chain hq hpq d (i + 1) (nextCol p q ∅ i j) (by omega) hilt
      hb.1 hb.2.1 (le_trans hb.2.2 (Nat.min_le_right _ _)) (by omega) st hw
    rw [ih]
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, MemoState.mk.injEq, true_and]
    refine ⟨?_, by omega⟩
    ext u; split_ifs <;> rfl

/-- **`[KaibelPP11-E3]` Parametric & Concrete Refutation:**
For EVERY `2 ≤ q ≤ p` on `I₀ = ∅, I₁ = ∅`, red-only memoization (`greenOnlyFixMemo`) performs
`(q - 1) * (2 * p - q) / 2` transitions (`Ω(q · p)`), whereas repaired `orbitopalFixMemo`
performs `p - 1` transitions (`222` vs `24` steps on `p = 25, q = 13`, over `6x` the `37` budget). -/
theorem erratum_E3_greenOnly_blowup {p q : ℕ} (hq : 2 ≤ q) (hpq : q ≤ p) :
    (∃ I₀G I₁G stepsG,
      greenOnlyFixMemo hpq (by omega) (∅ : Finset (Idx p q)) ∅ = some (I₀G, I₁G, stepsG) ∧
      stepsG = (q - 1) * (2 * p - q) / 2) ∧
    (∃ I₀S I₁S stepsS,
      orbitopalFixMemo hpq (by omega) (∅ : Finset (Idx p q)) ∅ = some (I₀S, I₁S, stepsS) ∧
      stepsS = p - 1) := by
  have hvalid : ValidPartFix p q (∅ : Finset (Idx p q)) ∅ := by
    refine ⟨fun i hi1 hip => ?_, fun e he => by cases he⟩
    rw [Finset.empty_inter, Finset.card_empty]; exact Nat.zero_le _
  have hno_empty : ¬ ((Finset.Icc 1 p).filter fun i =>
      alphaVal p q (∅ : Finset (Idx p q)) i < muVal p q (∅ : Finset (Idx p q)) i).Nonempty := by
    rintro ⟨i, hi⟩
    rcases Finset.mem_filter.mp hi with ⟨hicc, hlt⟩
    rcases Finset.mem_Icc.mp hicc with ⟨hi1, hip⟩
    rw [empty_alphaVal_eq (by omega) hi1, empty_muVal_eq_one (by omega) hi1 hip] at hlt
    unfold qBound at hlt; omega
  obtain ⟨I0p1, I1p1, hph⟩ : ∃ I0p1 I1p1,
      orbitopalPhase1 hpq (by omega) (∅ : Finset (Idx p q)) ∅ = some (I0p1, I1p1) := by
    unfold orbitopalPhase1; simp only [hno_empty, ↓reduceIte]; exact ⟨_, _, rfl⟩
  constructor
  · unfold greenOnlyFixMemo; rw [hph]; dsimp only
    refine ⟨_, _, _, rfl, ?_⟩
    have hfold : ∀ (L : List ℕ) (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q),
        (∀ s ∈ L, 2 ≤ s ∧ s ≤ p) →
        (∀ u : Idx p q, acc.2.2.color u = MemoColor.white) →
        (L.foldl (greenOnlyStep p q (by omega) ∅) acc).2.2.steps =
          acc.2.2.steps + (L.map fun s => if s ≤ q then p - s + 1 else 0).sum := by
      intro L
      induction L with
      | nil => intro acc _ _; simp
      | cons s ss ih =>
        intro acc hL hw
        rcases hL s (by simp) with ⟨hs2, hsp⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hsq : s ≤ q
        · have hal : alphaVal p q (∅ : Finset (Idx p q)) s = s := by
            rw [empty_alphaVal_eq (by omega) (by omega)]; unfold qBound; omega
          have hm1 : muVal p q (∅ : Finset (Idx p q)) s = 1 :=
            empty_muVal_eq_one (by omega) (by omega) hsp
          have hg : s ∈ gammaSet p q (∅ : Finset (Idx p q)) :=
            (empty_mem_gamma_iff (by omega) (by omega) hsp).mpr hsq
          have hcond : 2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q ∅ ∧ 2 ≤ alphaVal p q ∅ s ∧
              muVal p q ∅ s < alphaVal p q ∅ s :=
            ⟨hs2, hsp, hg, by omega, by omega⟩
          dsimp only [greenOnlyStep]
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have hch := greenOnlyProbe_empty_chain hq hpq (p - s) s (alphaVal p q ∅ s - 1)
            (by omega) hsp (by omega) (by omega) (by omega) rfl acc.2.2 hw
          rw [hch]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih _ (fun t ht => hL t (by simp [ht])) (fun _ => rfl)]
          simp [hsq]; omega
        · have hnot : ¬ (2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q ∅ ∧ 2 ≤ alphaVal p q ∅ s ∧
              muVal p q ∅ s < alphaVal p q ∅ s) := by
            rintro ⟨_, _, hg, _, _⟩
            exact hsq ((empty_mem_gamma_iff (by omega) (by omega) hsp).mp hg)
          dsimp only [greenOnlyStep]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          rw [ih _ (fun t ht => hL t (by simp [ht])) hw]
          simp [hsq]
    rw [hfold (List.range' 2 (p - 1)) _ (fun s hs => by
        rw [List.mem_range'] at hs; rcases hs with ⟨i, hi, rfl⟩; omega) (fun _ => rfl)]
    dsimp [MemoState.init]
    clear hfold hph hno_empty hvalid
    have hsplit : (List.map (fun s => if s ≤ q then p - s + 1 else 0) (List.range' 2 (p - 1))).sum =
        (List.map (fun s => p - s + 1) (List.range' 2 (q - 1))).sum := by
      have hrange_app : ∀ a b s : ℕ,
          List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
        intro a; induction a with
        | zero => intro b s; simp [List.range']
        | succ a ih_r =>
          intro b s
          rw [Nat.add_right_comm, List.range'_succ, List.range'_succ, List.cons_append,
            ih_r b (s + 1), show s + 1 + a = s + (a + 1) from by omega]
      have happ : List.range' 2 (p - 1) = List.range' 2 (q - 1) ++ List.range' (q + 1) (p - q) := by
        rw [show p - 1 = (q - 1) + (p - q) from by omega, hrange_app]
        congr 2; omega
      rw [happ, List.map_append, List.sum_append]
      have hz : (List.map (fun s => if s ≤ q then p - s + 1 else 0) (List.range' (q + 1) (p - q))).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨s, hs, rfl⟩
        rw [List.mem_range'] at hs; rcases hs with ⟨i, _, rfl⟩
        simp [show ¬ (q + 1 + i ≤ q) from by omega]
      rw [hz, add_zero]
      congr 1
      refine List.map_congr_left fun s hs => ?_
      rw [List.mem_range'] at hs; rcases hs with ⟨i, hi, rfl⟩
      simp [show 2 + i ≤ q from by omega]
    rw [hsplit]
    clear hsplit
    have hsum_q : ∀ m : ℕ, 2 ≤ m → m ≤ p →
        (List.map (fun s => p - s + 1) (List.range' 2 (m - 1))).sum = (m - 1) * (2 * p - m) / 2 := by
      intro m hm2 hmp
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm2
      induction k with
      | zero =>
        simp
        omega
      | succ k ih =>
        have hkm : 2 + k ≤ p := by omega
        have ih' := ih (by omega) hkm
        rw [show 2 + (k + 1) - 1 = (2 + k - 1) + 1 from by omega, List.range'_concat,
          List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ih']
        simp only [one_mul]
        rw [show 2 + (2 + k - 1) = 2 + k + 1 from by omega]
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmp
        have halg : (2 + k - 1) * (2 * p - (2 + k)) / 2 + (p - (2 + k + 1) + 1) =
            (2 * (p - (2 + k + 1) + 1) + (2 + k - 1) * (2 * p - (2 + k))) / 2 := by
          rw [add_comm]
          exact (Nat.mul_add_div (by decide : 0 < 2) _ _).symm
        rw [halg]
        congr 1
        rw [show 2 + k - 1 = k + 1 from by omega,
          show p = k + 3 + d from by omega,
          show k + 3 + d - (2 + k + 1) + 1 = d + 1 from by omega,
          show 2 * (k + 3 + d) - (2 + k) = k + 4 + 2 * d from by omega,
          show 2 * (k + 3 + d) - (2 + (k + 1)) = k + 3 + 2 * d from by omega]
        ring
    rw [zero_add]
    exact hsum_q q hq hpq
  · unfold orbitopalFixMemo orbitopalFixMemoWithOrder
    rw [hph]; dsimp only
    refine ⟨_, _, _, rfl, ?_⟩
    have hfirst_run : ∀ (d i j : ℕ) (h1 : 1 ≤ i) (hip : i ≤ p) (hj1 : 1 ≤ j) (hjr : j ≤ i)
        (hjq : j ≤ q) (hd : d = p - i) (st : MemoState p q),
        (∀ u : Idx p q, st.color u = MemoColor.white) →
        let res := memoProbe p q (∅ : Finset (Idx p q)) d i j h1 hip hj1 hjr hjq st
        res.1 = false ∧
        res.2.steps = st.steps + d + 1 ∧
        (∀ t (ht : t ≤ d), res.2.color ⟨i + t, iterCol p q ∅ i j t, by omega, by omega,
          (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq t).1,
          (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq t).2.1,
          le_trans (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq t).2.2
            (Nat.min_le_right _ _)⟩ =
          MemoColor.green) ∧
        (∀ u : Idx p q, u.row < i → res.2.color u = MemoColor.white) := by
      intro d
      induction d with
      | zero =>
        intro i j h1 hip hj1 hjr hjq hd st hw
        have hm1 := empty_muVal_eq_one (p := p) (q := q) (by omega) h1 hip
        dsimp only [memoProbe]
        rw [hw]
        simp only [hm1, show decide (j < 1) = false from by rw [decide_eq_false_iff_not]; omega,
          ↓reduceIte, Bool.false_eq_true]
        refine ⟨trivial, trivial, fun t ht => ?_, fun u hul => ?_⟩
        · have ht0 : t = 0 := by omega
          subst ht0; simp [iterCol]
        · have hne : u ≠ ⟨i, j, h1, hip, hj1, hjr, hjq⟩ := fun h => by subst h; dsimp at hul; omega
          simp [hne, hw u]
      | succ d ih =>
        intro i j h1 hip hj1 hjr hjq hd st hw
        have hilt : i < p := by omega
        have hm1 := empty_muVal_eq_one (p := p) (q := q) (by omega) h1 hip
        dsimp only [memoProbe]
        rw [hw]
        simp only [hm1, show decide (j < 1) = false from by rw [decide_eq_false_iff_not]; omega,
          Bool.false_eq_true, ↓reduceIte, hilt, ↓reduceDIte]
        have hb := nextCol_bounds (∅ : Finset (Idx p q)) hj1 hjr hjq
        have ih' := ih (i + 1) (nextCol p q ∅ i j) (by omega) hilt hb.1 hb.2.1
          (le_trans hb.2.2 (Nat.min_le_right _ _)) (by omega) st hw
        rcases ih' with ⟨ih_res, ih_st, ih_gr, ih_wh⟩
        simp only [ih_res, Bool.false_eq_true, ↓reduceIte]
        refine ⟨trivial, by omega, fun t ht => ?_, fun u hul => ?_⟩
        · cases t with
          | zero => simp [iterCol]
          | succ t' =>
            have hne : (⟨i + (t' + 1), iterCol p q ∅ i j (t' + 1), by omega, by omega,
                (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq (t' + 1)).1,
                (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq (t' + 1)).2.1,
                le_trans (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq (t' + 1)).2.2
                  (Nat.min_le_right _ _)⟩ : Idx p q) ≠
                ⟨i, j, h1, hip, hj1, hjr, hjq⟩ := fun h => by
              have hr := congrArg Idx.row h; dsimp at hr; omega
            rw [ite_eq_right_iff.mpr fun h => absurd h hne]
            have hgr := ih_gr t' (by omega)
            have hidx_step : (⟨i + (t' + 1), iterCol p q ∅ i j (t' + 1), by omega, by omega,
                (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq (t' + 1)).1,
                (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq (t' + 1)).2.1,
                le_trans (iterCol_bounds (p := p) (q := q) ∅ h1 hj1 hjr hjq (t' + 1)).2.2
                  (Nat.min_le_right _ _)⟩ : Idx p q) =
                ⟨(i + 1) + t', iterCol p q ∅ (i + 1) (nextCol p q ∅ i j) t', by omega, by omega,
                  (iterCol_bounds (p := p) (q := q) ∅ (by omega) hb.1 hb.2.1
                    (le_trans hb.2.2 (Nat.min_le_right _ _)) t').1,
                  (iterCol_bounds (p := p) (q := q) ∅ (by omega) hb.1 hb.2.1
                    (le_trans hb.2.2 (Nat.min_le_right _ _)) t').2.1,
                  le_trans (iterCol_bounds (p := p) (q := q) ∅ (by omega) hb.1 hb.2.1
                    (le_trans hb.2.2 (Nat.min_le_right _ _)) t').2.2
                    (Nat.min_le_right _ _)⟩ :=
              Idx.ext (by dsimp only; omega) (iterCol_succ_start p q ∅ i j t')
            rw [hidx_step]
            exact hgr
        · have hne : u ≠ ⟨i, j, h1, hip, hj1, hjr, hjq⟩ := fun h => by subst h; dsimp at hul; omega
          rw [ite_eq_right_iff.mpr fun h => absurd h hne]
          exact ih_wh u (by omega)
    have hfirst_step : ∀ (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q),
        (∀ u : Idx p q, acc.2.2.color u = MemoColor.white) →
        let acc1 := memoStep p q (by omega) (∅ : Finset (Idx p q)) acc 2
        acc1.2.2.steps = acc.2.2.steps + (p - 1) ∧
        ∀ s (hs3 : 3 ≤ s) (hsq : s ≤ q),
          acc1.2.2.color ⟨s, s - 1, by omega, by omega, by omega, by omega, by omega⟩ =
            MemoColor.green := by
      intro acc hw
      have hal2 : alphaVal p q (∅ : Finset (Idx p q)) 2 = 2 := by
        rw [empty_alphaVal_eq (by omega) (by omega)]; unfold qBound; omega
      have hm2 : muVal p q (∅ : Finset (Idx p q)) 2 = 1 :=
        empty_muVal_eq_one (by omega) (by omega) (by omega)
      have hg2 : 2 ∈ gammaSet p q (∅ : Finset (Idx p q)) :=
        (empty_mem_gamma_iff (by omega) (by omega) (by omega)).mpr hq
      have hcond2 : 2 ≤ 2 ∧ 2 ≤ p ∧ 2 ∈ gammaSet p q ∅ ∧ 2 ≤ alphaVal p q ∅ 2 ∧
          muVal p q ∅ 2 < alphaVal p q ∅ 2 := ⟨le_rfl, by omega, hg2, by omega, by omega⟩
      dsimp only [memoStep]
      rw [dite_eq_left_of_eq_true (eq_true hcond2)]
      have hf := hfirst_run (p - 2) 2 (alphaVal p q ∅ 2 - 1) (by omega) (by omega) (by omega)
        (by omega) (by omega) rfl acc.2.2 hw
      rcases hf with ⟨hf_res, hf_st, hf_gr, _⟩
      simp only [hf_res, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, fun s hs3 hsq => ?_⟩
      have hit_eq : ∀ t, 2 + t ≤ q → iterCol p q ∅ 2 1 t = 1 + t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t' ih_t =>
          intro hlt
          change nextCol p q ∅ (2 + t') (iterCol p q ∅ 2 1 t') = 1 + (t' + 1)
          rw [ih_t (by omega)]
          unfold nextCol
          have hqb : 1 + t' ≠ qBound q (2 + t' + 1) := by unfold qBound; omega
          simp [hqb, empty_idxMem_false]
          omega
      have hgr := hf_gr (s - 2) (by omega)
      have hcol_val : iterCol p q ∅ 2 (alphaVal p q ∅ 2 - 1) (s - 2) = s - 1 := by
        rw [show alphaVal p q ∅ 2 - 1 = 1 from by omega, hit_eq (s - 2) (by omega)]; omega
      have heq_idx : (⟨2 + (s - 2), iterCol p q ∅ 2 (alphaVal p q ∅ 2 - 1) (s - 2),
          by omega, by omega, by rw [hcol_val]; omega, by rw [hcol_val]; omega,
          by rw [hcol_val]; omega⟩ : Idx p q) =
          ⟨s, s - 1, by omega, by omega, by omega, by omega, by omega⟩ :=
        Idx.ext (by dsimp only; omega) (by dsimp only; exact hcol_val)
      rw [← heq_idx]
      exact hgr
    have hrest_noop : ∀ (L : List ℕ) (acc : Finset (Idx p q) × Finset (Idx p q) × MemoState p q),
        (∀ s ∈ L, 3 ≤ s ∧ s ≤ p) →
        (∀ s (hs3 : 3 ≤ s) (hsq : s ≤ q),
          acc.2.2.color ⟨s, s - 1, by omega, by omega, by omega, by omega, by omega⟩ =
            MemoColor.green) →
        (L.foldl (memoStep p q (by omega) (∅ : Finset (Idx p q))) acc).2.2.steps =
          acc.2.2.steps := by
      intro L
      induction L with
      | nil => intro acc _ _; rfl
      | cons s ss ih =>
        intro acc hL hgr
        rcases hL s (by simp) with ⟨hs3, hsp⟩
        simp only [List.foldl_cons]
        by_cases hsq : s ≤ q
        · have hal : alphaVal p q (∅ : Finset (Idx p q)) s = s := by
            rw [empty_alphaVal_eq (by omega) (by omega)]; unfold qBound; omega
          have hm1 : muVal p q (∅ : Finset (Idx p q)) s = 1 :=
            empty_muVal_eq_one (by omega) (by omega) hsp
          have hg : s ∈ gammaSet p q (∅ : Finset (Idx p q)) :=
            (empty_mem_gamma_iff (by omega) (by omega) hsp).mpr hsq
          have hcond : 2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q ∅ ∧ 2 ≤ alphaVal p q ∅ s ∧
              muVal p q ∅ s < alphaVal p q ∅ s :=
            ⟨by omega, hsp, hg, by omega, by omega⟩
          dsimp only [memoStep]
          rw [dite_eq_left_of_eq_true (eq_true hcond)]
          have hprobe_gr : (memoProbe p q ∅ (p - s) s (alphaVal p q ∅ s - 1) (by omega) hsp
              (by omega) (by omega) (by omega) acc.2.2) = (false, acc.2.2) := by
            cases hd : p - s with
            | zero =>
              dsimp only [memoProbe]
              have hcol := hgr s hs3 hsq
              have he_eq : (⟨s, alphaVal p q ∅ s - 1, by omega, hsp, by omega, by omega,
                  by omega⟩ : Idx p q) = ⟨s, s - 1, by omega, by omega, by omega, by omega, by omega⟩ :=
                Idx.ext rfl (by dsimp; omega)
              rw [he_eq, hcol]
            | succ d' =>
              dsimp only [memoProbe]
              have hcol := hgr s hs3 hsq
              have he_eq : (⟨s, alphaVal p q ∅ s - 1, by omega, hsp, by omega, by omega,
                  by omega⟩ : Idx p q) = ⟨s, s - 1, by omega, by omega, by omega, by omega, by omega⟩ :=
                Idx.ext rfl (by dsimp; omega)
              rw [he_eq, hcol]
          rw [hprobe_gr]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ih _ (fun t ht => hL t (by simp [ht])) hgr
        · have hnot : ¬ (2 ≤ s ∧ s ≤ p ∧ s ∈ gammaSet p q ∅ ∧ 2 ≤ alphaVal p q ∅ s ∧
              muVal p q ∅ s < alphaVal p q ∅ s) := by
            rintro ⟨_, _, hg, _, _⟩
            exact hsq ((empty_mem_gamma_iff (by omega) (by omega) hsp).mp hg)
          dsimp only [memoStep]
          rw [dite_eq_right_of_eq_false (eq_false hnot)]
          exact ih _ (fun t ht => hL t (by simp [ht])) hgr
    have hrange_split : List.range' 2 (p - 1) = 2 :: List.range' 3 (p - 2) := by
      rw [show p - 1 = (p - 2) + 1 from by omega, List.range'_succ]
    rw [hrange_split, List.foldl_cons]
    have h1 := hfirst_step (I0p1, I1p1, MemoState.init p q) (fun _ => rfl)
    rw [hrest_noop (List.range' 3 (p - 2)) _ (fun s hs => by
        rw [List.mem_range'] at hs; rcases hs with ⟨i, hi, rfl⟩; omega) h1.2]
    rw [h1.1]; dsimp [MemoState.init]; omega

/-- **Concrete `[KaibelPP11-E3]` Receipt on `p = 25, q = 13`:** red-only memoization performs
`222` transition steps (`≥ 6 * 37`, and `9x` over the `24` steps of repaired `orbitopalFixMemo`). -/
theorem erratum_E3_concrete_25_13 :
    (∃ I₀G I₁G stepsG,
      greenOnlyFixMemo (p := 25) (q := 13) (by omega) (by omega) ∅ ∅ = some (I₀G, I₁G, stepsG) ∧
      stepsG = 222) ∧
    (∃ I₀S I₁S stepsS,
      orbitopalFixMemo (p := 25) (q := 13) (by omega) (by omega) ∅ ∅ = some (I₀S, I₁S, stepsS) ∧
      stepsS = 24) := by
  rcases erratum_E3_greenOnly_blowup (p := 25) (q := 13) (by omega) (by omega) with
    ⟨⟨I₀G, I₁G, sG, hG, hsG⟩, ⟨I₀S, I₁S, sS, hS, hsS⟩⟩
  refine ⟨⟨I₀G, I₁G, sG, hG, ?_⟩, ⟨I₀S, I₁S, sS, hS, ?_⟩⟩
  · norm_num at hsG; exact hsG
  · norm_num at hsS; exact hsS

end ErrataRefutations

end PNP.KaibelPP11AlgAndCoveringNPTheorem
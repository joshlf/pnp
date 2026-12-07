/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import PNP.Earley70ChartItemsCore

/-!
# Earley (1970) Completeness, Exact Equivalence, and Chart-Space Bounds

This module proves **Flagship Theorem 1** (soundness and completeness of Earley's algorithm for
**all** context-free grammars without Chomsky Normal Form conversion) and the exact quadratic
chart-space bound for Jay Earley, *"An efficient context-free parsing algorithm"*,
*Communications of the ACM* 13(2):94–102 (February 1970, `doi:10.1145/362007.362035`):

1. **Sized Parse Forests & Top-Down Reachability (`ForestSize`, `TopReach`):**
   - `ForestSize G syms u n` witnesses a valid parse forest for `syms` yielding `u` with exact
     internal-node count `n`.
   - `TopReach G w i A n` witnesses top-down reachability of `A` after prefix `w[0..i)` with
     exact ancestor-plus-left-context internal-node count `n`.
2. **Well-Founded Lexicographic Item Completeness (`earleyCol_complete_of_topReach_forestSize`):**
   - Proved by triple lexicographic induction on `(nTop + bottom, bottom, d)`:
     - **Predictor (`d = 0`):** strictly decreases `total = nTop + bottom`,
     - **Scanner (`sym = term a`):** keeps `(total, bottom)` fixed and strictly decreases `d`,
     - **Completer — waiting item (`sym = nt A`):** strictly decreases `total`,
     - **Completer — completed item (`sym = nt A`):** preserves `total` and strictly decreases
       `bottom` (since the child node contributes `+1` to `bottom`).
   - Handles left recursion, `ε`-productions, unit cycles, mutual recursion, and arbitrary
     ambiguity uniformly with zero preprocessing.
3. **Flagship Theorem 1 (`earley70_sound_and_complete`):**
   `earleyAccepts G w = true ↔ G.Derives [Symbol.nt G.start] (w.map Symbol.term)` for every
   context-free grammar `G` and every input word `w`.
4. **Exact Chart-Size & Total Space Bounds (`earley_chart_card_le`,
   `earley_total_chart_space_le`):**
   - Each column `Chart[j]` contains at most `templateCount G * (j + 1)` distinct items, where
     `templateCount G = ∑_{r ∈ G.rules} (|r.rhs| + 1)`.
   - Total chart space across columns `0..|w|` satisfies both the exact triangular bound
     `2 * totalChartItems G w ≤ templateCount G * (|w| + 1) * (|w| + 2)` and the quadratic
     bound `totalChartItems G w ≤ templateCount G * (|w| + 1) ^ 2`.
-/

namespace PNP.Earley70CompletenessAndSoundnessCore

open PNP.Earley70ChartItemsCore

section Completeness

variable {N T : Type}

/-! ## Section 1: Sized Parse Forests and Top-Down Reachability -/

/-- `ForestSize G syms u n` holds when `syms` has a valid parse forest yielding `u` with exact
internal-node count `n`. -/
def ForestSize (G : EarleyCFG N T) (syms : List (Symbol N T)) (u : List T) (n : Nat) : Prop :=
  ∃ cs : List (ParseTree N T), ValidForest G cs syms ∧ forestYield cs = u ∧ forestSize cs = n

/-- `ForestSize G [] u n` holds iff `u = []` and `n = 0`. -/
theorem forestSize_nil_iff {G : EarleyCFG N T} {u : List T} {n : Nat} :
    ForestSize G [] u n ↔ u = [] ∧ n = 0 := by
  constructor
  · rintro ⟨cs, hval, hy, hsz⟩
    cases hval
    exact ⟨hy.symm, hsz.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], .nil, rfl, rfl⟩

/-- Splitting `ForestSize G (syms ++ [sym]) u n` into a prefix forest and a trailing parse tree. -/
theorem forestSize_append_singleton_elim {G : EarleyCFG N T}
    {syms : List (Symbol N T)} {sym : Symbol N T} {u : List T} {n : Nat}
    (h : ForestSize G (syms ++ [sym]) u n) :
    ∃ (u₁ u₂ : List T) (b₁ b₂ : Nat) (t : ParseTree N T),
      u = u₁ ++ u₂ ∧ n = b₁ + b₂ ∧
      ForestSize G syms u₁ b₁ ∧
      ValidTree G t sym ∧ t.yield = u₂ ∧ t.size = b₂ := by
  obtain ⟨cs, hval, hy, hsz⟩ := h
  obtain ⟨cs₁, cs₂, rfl, hval₁, hval₂⟩ := validForest_split_append hval
  cases hval₂ with
  | cons ht hnil =>
      cases hnil
      refine ⟨forestYield cs₁, _, forestSize cs₁, _, _, ?_, ?_, ⟨cs₁, hval₁, rfl, rfl⟩,
        ht, rfl, rfl⟩
      · rw [← hy, forestYield_append, forestYield_cons, forestYield_nil, List.append_nil]
      · rw [← hsz, forestSize_append, forestSize_cons, forestSize_nil, Nat.add_zero]

/-- Sized top-down reachability: `TopReach G w i A n` witnesses that `A` is reachable from
`G.start` immediately after scanning prefix `w[0..i)`, using `n` ancestor-plus-left-context
internal rule nodes. -/
inductive TopReach (G : EarleyCFG N T) (w : List T) : Nat → N → Nat → Prop where
  | start : TopReach G w 0 G.start 0
  | step {k i d n₁ n₂ : Nat} {r : ProdRule N T} {A : N} :
      k ≤ i → i ≤ w.length →
      TopReach G w k r.lhs n₁ →
      r ∈ G.rules →
      r.rhs[d]? = some (Symbol.nt A) →
      ForestSize G (r.rhs.take d) (slice w k i) n₂ →
      TopReach G w i A (n₁ + 1 + n₂)

/-- Every `TopReach G w i A n` witness yields a genuine sentential derivation
`S ⇒* w[0..i) · A · γ`. -/
theorem topReach_implies_derives {G : EarleyCFG N T} {w : List T} {i : Nat} {A : N} {n : Nat}
    (h : TopReach G w i A n) :
    ∃ γ : List (Symbol N T),
      G.Derives [Symbol.nt G.start]
        ((w.take i).map Symbol.term ++ [Symbol.nt A] ++ γ) := by
  induction h with
  | start =>
      exact ⟨[], by simpa using EarleyCFG.Derives.refl G [Symbol.nt G.start]⟩
  | @step k i d n₁ n₂ r A hki _ _ hr hnext hfor ih =>
      obtain ⟨γ, hγ⟩ := ih
      obtain ⟨cs, hval, hy, _⟩ := hfor
      have hpref : G.Derives (r.rhs.take d) ((slice w k i).map Symbol.term) := by
        simpa [hy] using validForest_derives hval
      have hitem : EarleyItem.nextSym ⟨r, d, k⟩ = some (Symbol.nt A) := hnext
      have hrhs : r.rhs = r.rhs.take d ++ [Symbol.nt A] ++ r.rhs.drop (d + 1) :=
        EarleyItem.rhs_eq_beforeDot_nextSym_drop hitem
      have hrule : G.Derives [Symbol.nt r.lhs]
          (r.rhs.take d ++ [Symbol.nt A] ++ r.rhs.drop (d + 1)) := by
        rw [← hrhs]
        exact EarleyCFG.Derives.of_rule hr
      refine ⟨r.rhs.drop (d + 1) ++ γ, ?_⟩
      have h1 : G.Derives
          ((w.take k).map Symbol.term ++ [Symbol.nt r.lhs] ++ γ)
          ((w.take k).map Symbol.term ++
            (r.rhs.take d ++ [Symbol.nt A] ++ r.rhs.drop (d + 1)) ++ γ) :=
        (hrule.append_left _).append_right γ
      have h2 : G.Derives
          ((w.take k).map Symbol.term ++ r.rhs.take d ++ [Symbol.nt A] ++
            (r.rhs.drop (d + 1) ++ γ))
          ((w.take k).map Symbol.term ++ (slice w k i).map Symbol.term ++
            [Symbol.nt A] ++ (r.rhs.drop (d + 1) ++ γ)) :=
        ((hpref.append_left _).append_right _).append_right _
      have hcomb := hγ.trans (by simpa [List.append_assoc] using h1)
      have hcomb2 : G.Derives [Symbol.nt G.start]
          (((w.take k).map (Symbol.term : T → Symbol N T) ++
            (slice w k i).map (Symbol.term : T → Symbol N T)) ++
            [Symbol.nt A] ++ (r.rhs.drop (d + 1) ++ γ)) := by
        have := hcomb.trans (by simpa [List.append_assoc] using h2)
        simpa [List.append_assoc, List.map_take] using this
      have htake : (w.take k).map (Symbol.term : T → Symbol N T) ++
          (slice w k i).map (Symbol.term : T → Symbol N T) =
          (w.take i).map (Symbol.term : T → Symbol N T) := by
        rw [← List.map_append, take_append_slice w hki]
      rw [htake] at hcomb2
      exact hcomb2

/-! ## Section 2: Lexicographic Well-Founded Completeness and Flagship Theorem 1 -/

variable [DecidableEq N] [DecidableEq T]

/-- **Core Item Completeness Lemma (Triple Lexicographic Induction on `(total, bottom, d)`):**
Every top-down reachable rule prefix `(A → α • β, i)` whose prefix `α = r.rhs.take d` has a valid
parse forest yielding `w[i..j)` belongs to `earleyCol G w j`. -/
theorem earleyCol_complete_of_topReach_forestSize (G : EarleyCFG N T) (w : List T) :
    ∀ (total bottom d : Nat) {i j nTop : Nat} {r : ProdRule N T},
      i ≤ j → j ≤ w.length →
      r ∈ G.rules → d ≤ r.rhs.length →
      nTop + bottom = total →
      TopReach G w i r.lhs nTop →
      ForestSize G (r.rhs.take d) (slice w i j) bottom →
      ⟨r, d, i⟩ ∈ earleyCol G w j := by
  intro total
  induction total using Nat.strong_induction_on with
  | h total ihTotal =>
      intro bottom
      induction bottom using Nat.strong_induction_on with
      | h bottom ihBottom =>
          intro d
          induction d with
          | zero =>
              intro i j nTop r hij hjw hr _ hsum htop hfor
              rw [List.take_zero, forestSize_nil_iff] at hfor
              obtain ⟨hnil, rfl⟩ := hfor
              have heq : i = j := (slice_eq_nil_iff w hij hjw).mp hnil
              subst heq
              generalize hA : r.lhs = A at htop
              cases htop with
              | start =>
                  exact earleyCol_init G w hr hA
              | @step k _ d' n₁ n₂ r' _ hki' hi'w htop' hr' hnext' hfor' =>
                  have hlt_total : n₁ + n₂ < total := by omega
                  have hlt_d' : d' < r'.rhs.length :=
                    EarleyItem.dot_lt_of_nextSym (it := ⟨r', d', k⟩) hnext'
                  have hparent : ⟨r', d', k⟩ ∈ earleyCol G w i :=
                    ihTotal (n₁ + n₂) hlt_total n₂ d' hki' hi'w hr' (Nat.le_of_lt hlt_d')
                      rfl htop' hfor'
                  exact earleyCol_predict G w hparent hnext' hr hA
          | succ d' ihD =>
              intro i j nTop r hij hjw hr hd hsum htop hfor
              have hlt_d' : d' < r.rhs.length := Nat.lt_of_succ_le hd
              have hget0 : r.rhs[d']? = some (r.rhs[d']) := List.getElem?_eq_getElem hlt_d'
              generalize hsym_eq : r.rhs[d'] = sym at hget0
              have htake : r.rhs.take (d' + 1) = r.rhs.take d' ++ [sym] := by
                rw [List.take_add_one, hget0]; rfl
              rw [htake] at hfor
              obtain ⟨u₁, u₂, b₁, b₂, t, hsplit, hbsum, hfor₁, htval, hty, htsz⟩ :=
                forestSize_append_singleton_elim hfor
              obtain ⟨him, hmj, hsu₁, hsu₂⟩ := slice_split_append w hij hjw hsplit
              set m := i + u₁.length
              have hmw : m ≤ w.length := Nat.le_trans hmj hjw
              rw [← hsu₁] at hfor₁
              cases htval with
              | leaf a =>
                  have hb₂ : b₂ = 0 := by simpa using htsz.symm
                  have hb₁ : b₁ = bottom := by omega
                  have hu₂ : slice w m j = [a] := by rw [hsu₂, ← hty]; rfl
                  obtain ⟨hj_eq, hwa⟩ := slice_eq_singleton_elim w hmj hjw hu₂
                  have hwait : ⟨r, d', i⟩ ∈ earleyCol G w m :=
                    ihD him hmw hr (Nat.le_of_lt hlt_d') hsum htop (hb₁ ▸ hfor₁)
                  rw [hj_eq]
                  exact earleyCol_scan G w hwait hget0 hwa
              | @node rA csA hrA hcsA =>
                  set bA := forestSize csA
                  have hb₂ : b₂ = 1 + bA := by simpa [ParseTree.size_node] using htsz.symm
                  have hforA : ForestSize G rA.rhs (slice w m j) bA :=
                    ⟨csA, hcsA, by rw [hsu₂, ← hty]; rfl, rfl⟩
                  -- Waiting item `(r, d', i) ∈ earleyCol G w m` (strictly smaller `total`).
                  have hlt_total : nTop + b₁ < total := by omega
                  have hwait : ⟨r, d', i⟩ ∈ earleyCol G w m :=
                    ihTotal (nTop + b₁) hlt_total b₁ d' him hmw hr (Nat.le_of_lt hlt_d')
                      rfl htop hfor₁
                  -- Completed item `(rA, |rA.rhs|, m) ∈ earleyCol G w j`
                  -- (same `total`, strictly smaller `bottom`).
                  have htopA : TopReach G w m rA.lhs (nTop + 1 + b₁) :=
                    TopReach.step him hmw htop hr hget0 hfor₁
                  have hlt_bottom : bA < bottom := by omega
                  have hsumA : (nTop + 1 + b₁) + bA = total := by omega
                  have hforA' : ForestSize G (rA.rhs.take rA.rhs.length) (slice w m j) bA := by
                    simpa using hforA
                  have hcomp : ⟨rA, rA.rhs.length, m⟩ ∈ earleyCol G w j :=
                    ihBottom bA hlt_bottom rA.rhs.length hmj hjw hrA (Nat.le_refl _)
                      hsumA htopA hforA'
                  exact earleyCol_complete G w hcomp (by simp [EarleyItem.isComplete])
                    hmj hwait hget0

/-- Convenience wrapper for item completeness directly from `TopReach` and `G.Derives`. -/
theorem earleyCol_mem_of_topReach_derives (G : EarleyCFG N T) (w : List T)
    {i j d nTop : Nat} {r : ProdRule N T}
    (hij : i ≤ j) (hjw : j ≤ w.length) (hr : r ∈ G.rules) (hd : d ≤ r.rhs.length)
    (htop : TopReach G w i r.lhs nTop)
    (hder : G.Derives (r.rhs.take d) ((slice w i j).map Symbol.term)) :
    ⟨r, d, i⟩ ∈ earleyCol G w j := by
  obtain ⟨cs, hval, hy⟩ := derives_to_validForest hder
  exact earleyCol_complete_of_topReach_forestSize G w (nTop + forestSize cs) (forestSize cs) d
    hij hjw hr hd rfl htop ⟨cs, hval, hy, rfl⟩

/-- **Completeness of Earley Acceptance:** Every word derived from `G.start` is accepted by
`earleyAccepts G w`. -/
theorem earleyAccepts_complete (G : EarleyCFG N T) (w : List T)
    (hder : G.Derives [Symbol.nt G.start] (w.map Symbol.term)) :
    earleyAccepts G w = true := by
  obtain ⟨t, htval, hty⟩ := derives_single_iff_validTree.mp hder
  generalize hS : Symbol.nt G.start = sym0 at htval
  cases htval with
  | leaf _ => cases hS
  | @node r cs hr hcs =>
      have hlhs : r.lhs = G.start := Symbol.nt.inj hS.symm
      have hfor : ForestSize G (r.rhs.take r.rhs.length) (slice w 0 w.length) (forestSize cs) := by
        rw [List.take_length, slice_full]
        exact ⟨cs, hcs, by simpa [ParseTree.yield_node] using hty, rfl⟩
      have htop : TopReach G w 0 r.lhs 0 := hlhs ▸ TopReach.start
      have hmem : ⟨r, r.rhs.length, 0⟩ ∈ earleyCol G w w.length :=
        earleyCol_complete_of_topReach_forestSize G w (0 + forestSize cs) (forestSize cs)
          r.rhs.length (Nat.zero_le _) (Nat.le_refl _) hr (Nat.le_refl _) rfl htop hfor
      unfold earleyAccepts
      rw [List.any_eq_true]
      exact ⟨⟨r, r.rhs.length, 0⟩, hmem, by simp [EarleyItem.isComplete, hlhs]⟩

/-- **Flagship Theorem 1 (`earley70_sound_and_complete`):**
For EVERY context-free grammar `G` (including left-recursive, `ε`-producing, unit-cyclic, and
ambiguous grammars) and EVERY input word `w`, Earley's executable algorithm accepts `w` if and
only if `G` derives `w` from `G.start`. -/
theorem earley70_sound_and_complete (G : EarleyCFG N T) (w : List T) :
    earleyAccepts G w = true ↔ G.Derives [Symbol.nt G.start] (w.map Symbol.term) :=
  ⟨earleyAccepts_sound G w, earleyAccepts_complete G w⟩

/-- Equivalent parse-tree formulation of Flagship Theorem 1. -/
theorem earleyAccepts_iff_validTree (G : EarleyCFG N T) (w : List T) :
    earleyAccepts G w = true ↔
      ∃ t : ParseTree N T, ValidTree G t (Symbol.nt G.start) ∧ t.yield = w :=
  (earley70_sound_and_complete G w).trans derives_single_iff_validTree

/-! ## Section 3: Exact Chart-Size and Total `O(|G| · n²)` Space Bounds -/

omit [DecidableEq N] [DecidableEq T] in
/-- Exact grammar-size formula for `templateCount G = ∑_{r ∈ G.rules} (|r.rhs| + 1)`. -/
theorem templateCount_eq_sum (G : EarleyCFG N T) :
    templateCount G = (G.rules.map fun r => r.rhs.length + 1).sum := by
  unfold templateCount itemTemplates
  induction G.rules with
  | nil => rfl
  | cons r rs ih =>
      simp [List.flatMap_cons, List.length_append, ih]

/-- **Per-Column Chart-Size Bound (`earley_col_length_le`):**
Every column `earleyCol G w j` contains at most `templateCount G * (j + 1)` distinct items. -/
theorem earley_col_length_le (G : EarleyCFG N T) (w : List T) (j : Nat) :
    (earleyCol G w j).length ≤ templateCount G * (j + 1) :=
  nodup_validColItem_length_le G j (earleyCol_nodup G w j) (earleyCol_validColItem G w j)

/-- **Per-Column Chart-Cardinality Bound (`earley_chart_card_le`):**
`(earleyChart G w j).card ≤ templateCount G * (j + 1)` for every column `j`. -/
theorem earley_chart_card_le (G : EarleyCFG N T) (w : List T) (j : Nat) :
    (earleyChart G w j).card ≤ templateCount G * (j + 1) := by
  rw [earleyChart_card_eq_length]
  exact earley_col_length_le G w j

/-- Total number of distinct items stored across all `|w| + 1` columns of the Earley chart. -/
def totalChartItems (G : EarleyCFG N T) (w : List T) : Nat :=
  ∑ j ∈ Finset.range (w.length + 1), (earleyChart G w j).card

private theorem two_mul_sum_range_succ (n : Nat) :
    2 * ∑ j ∈ Finset.range (n + 1), (j + 1) = (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih]
      ring

/-- **Exact Triangular Chart-Space Bound:**
`2 * totalChartItems G w ≤ templateCount G * (|w| + 1) * (|w| + 2)`. -/
theorem earley_total_chart_space_triangular (G : EarleyCFG N T) (w : List T) :
    2 * totalChartItems G w ≤ templateCount G * (w.length + 1) * (w.length + 2) := by
  unfold totalChartItems
  have hsum : ∑ j ∈ Finset.range (w.length + 1), (earleyChart G w j).card ≤
      ∑ j ∈ Finset.range (w.length + 1), templateCount G * (j + 1) :=
    Finset.sum_le_sum fun j _ => earley_chart_card_le G w j
  have hfac : ∑ j ∈ Finset.range (w.length + 1), templateCount G * (j + 1) =
      templateCount G * ∑ j ∈ Finset.range (w.length + 1), (j + 1) :=
    (Finset.mul_sum ..).symm
  calc 2 * ∑ j ∈ Finset.range (w.length + 1), (earleyChart G w j).card
      ≤ 2 * (templateCount G * ∑ j ∈ Finset.range (w.length + 1), (j + 1)) := by
          rw [← hfac]; exact Nat.mul_le_mul_left 2 hsum
    _ = templateCount G * (2 * ∑ j ∈ Finset.range (w.length + 1), (j + 1)) := by ring
    _ = templateCount G * ((w.length + 1) * (w.length + 2)) := by
          rw [two_mul_sum_range_succ]
    _ = templateCount G * (w.length + 1) * (w.length + 2) := by ring

/-- **Quadratic Chart-Space Bound (`earley_total_chart_space_le`):**
`totalChartItems G w ≤ templateCount G * (|w| + 1) ^ 2` (`O(|G| · n²)` chart space). -/
theorem earley_total_chart_space_le (G : EarleyCFG N T) (w : List T) :
    totalChartItems G w ≤ templateCount G * (w.length + 1) ^ 2 := by
  unfold totalChartItems
  have hsum : ∑ j ∈ Finset.range (w.length + 1), (earleyChart G w j).card ≤
      ∑ _j ∈ Finset.range (w.length + 1), templateCount G * (w.length + 1) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjlt : j < w.length + 1 := Finset.mem_range.mp hj
    exact Nat.le_trans (earley_chart_card_le G w j)
      (Nat.mul_le_mul_left _ (by omega))
  simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul] at hsum
  calc ∑ j ∈ Finset.range (w.length + 1), (earleyChart G w j).card
      ≤ (w.length + 1) * (templateCount G * (w.length + 1)) := hsum
    _ = templateCount G * (w.length + 1) ^ 2 := by ring

end Completeness

end PNP.Earley70CompletenessAndSoundnessCore

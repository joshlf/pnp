/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BHPLiftingTreeResToThKRank

/-!
# A Strict Rank Hierarchy `Th(k - 1) ⊊ Th(k)` and Rank-Closure Gaps

Beame, Huynh, and Pitassi (STOC 2010) separate the threshold systems `Th(k)` by composing
hard formulas with `k`-party gadgets that degree-`k` lines evaluate in one step but that
`k`-party number-on-forehead protocols cannot. This module formalizes a self-contained instance
of that phenomenon with the `k`-party AND gadget.

1. **The family `H_{k,n}` (`hForm k n`):** over variables `x_{j,i}` (`j < k` party, `i < n`),
   the `n` degree-`1` axioms `U_i : ⋁_j ¬x_{j,i}` and one degree-`k` axiom
   `B : ∑_i ∏_j x_{j,i} ≥ 1`; it is the AND-lifted constraint form of
   `{z_1 ∨ … ∨ z_n, ¬z_1, …, ¬z_n}`.
2. **Low `Th(k)` rank (`hForm_thK_refutation`):** `H_{k,n}` has a tree-like `Th(k)` refutation of
   weight `n`, depth `⌈log₂ n⌉ + 1`, and size `2 ^ (⌈log₂ n⌉ + 1) + 1`: degree-`k` lines sum
   the gadget values over dyadic blocks.
3. **High `Th(1)` rank for `k = 2`, unconditionally (`hForm_th1_bounds`):** with Alice holding
   `x_{0,·}` and Bob `x_{1,·}`, a fooling-set argument (`fooling_card_le`) shows that every
   protocol for the falsified-axiom search problem costs `≥ n`
   (`hForm_search_lb`); hence every `Th(1)` refutation with weights `3 ≤ W`, `2 W < 2 ^ b` has
   rank `d` with `n ≤ (b + 1) d`, and every tree-like one has `3 ^ t < 2 ^ t * L` axiom leaves
   whenever `(b + 1)(t + 3) < n`. `th1_th2_rank_gap` specializes to `n = W = 2 ^ s`:
   `Th(2)` rank `s + 1` versus `Th(1)` rank `≥ 2 ^ s / (s + 3)`.
4. **General `k` under an explicit number-on-forehead hypothesis
   (`hForm_thK_pred_bounds_of_nof_hyp`):** if every `k`-party NOF protocol solving the search
   problem of `H_{k,n}` costs `≥ L` (the multiparty disjointness-type bound that the general
   case requires; it is an assumption here, not a proof), every `Th(k - 1)` refutation has rank
   `≥ L / (k b)`. `bhp_thk_strict_hierarchy` bundles items 2–4.
5. **Rank-closure gaps (`th1_rank_gap`, `rank_gap_closure_consistent`):** a rank lower bound
   means that the rank-`ρ` semantic `Th(k)` closure of the axioms contains no contradiction:
   every line derived in rank `≤ ρ` is satisfiable. This is the proof-system analogue of an
   integrality gap for rank-based relaxations; the module does not formalize the passage from
   semantic `Th(k)` closures to specific Sherali–Adams or Lovász–Schrijver polytopes.

## References

- Paul Beame, Trinh Huynh, and Toniann Pitassi, *Hardness amplification in proof complexity*,
  STOC 2010, pp. 87–96, `doi:10.1145/1806689.1806703`.
- Toniann Pitassi and Nathan Segerlind, *Exponential lower bounds and integrality gaps for
  tree-like Lovász–Schrijver procedures*, SIAM J. Comput. 41(1):128–159, 2012.
- Eyal Kushilevitz and Noam Nisan, *Communication Complexity*, Cambridge University Press,
  1997 (fooling sets).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BHPThKStrictHierarchyAndGaps

open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr)
open PNP.DeterministicQueryLiftingCore (DetCommProtocol)
open PNP.DegreeKThresholdAndCCProofCore
open PNP.BHPLiftingTreeResToThKRank (bhp_nof_thK_bounds_of_search_lb)

/-! ## Section 1: Counting Lemmas -/

/-- Number of list entries satisfying a Boolean predicate, as an integer. -/
def cnt {α : Type} (l : List α) (p : α → Bool) : Int :=
  intSum l (fun a => if p a then 1 else 0)

/-- Counts are non-negative. -/
theorem cnt_nonneg {α : Type} (l : List α) (p : α → Bool) : 0 ≤ cnt l p := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
      simp only [cnt, intSum_cons] at ih ⊢
      split <;> omega

/-- A count is positive iff some entry satisfies the predicate. -/
theorem one_le_cnt_iff {α : Type} (l : List α) (p : α → Bool) :
    1 ≤ cnt l p ↔ ∃ a ∈ l, p a = true := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
      have h0 := cnt_nonneg l p
      simp only [cnt, intSum_cons] at ih h0 ⊢
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih, List.mem_cons]
        constructor
        · rintro ⟨b, hb, hpb⟩; exact ⟨b, Or.inr hb, hpb⟩
        · rintro ⟨b, rfl | hb, hpb⟩
          · rw [hpa] at hpb; cases hpb
          · exact ⟨b, hb, hpb⟩
      · simp only [↓reduceIte]
        exact ⟨fun _ => ⟨a, List.mem_cons_self, hpa⟩, fun _ => by omega⟩

/-- A count is at most the length, with equality iff every entry satisfies the predicate. -/
theorem cnt_le_length {α : Type} (l : List α) (p : α → Bool) :
    cnt l p ≤ l.length ∧ (cnt l p = l.length ↔ ∀ a ∈ l, p a = true) := by
  induction l with
  | nil => simp [cnt]
  | cons a l ih =>
      simp only [cnt, intSum_cons, List.length_cons, Int.natCast_add, Int.natCast_one] at ih ⊢
      obtain ⟨h1, h2⟩ := ih
      cases hpa : p a
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add]
        refine ⟨by omega, fun h => by omega, fun h => ?_⟩
        have := h a List.mem_cons_self
        rw [hpa] at this; cases this
      · simp only [↓reduceIte]
        refine ⟨by omega, fun h => ?_, fun h => ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hpa
          · exact (h2.mp (by omega)) b hb
        · have := h2.mpr (fun b hb => h b (List.mem_cons_of_mem a hb))
          omega

/-! ## Section 2: The Family `H_{k,n}` -/

/-- Variables `x_{j,i}`: party `j < k` holds the `j`-th input bit of every gadget `i < n`. -/
abbrev HVar (k n : Nat) := NOFVar (fun (_ : Fin k) => Fin n)

/-- The degree-`k` gadget monomial `∏_j x_{j,i}`. -/
def andMono (k : Nat) {n : Nat} (i : Fin n) : Monomial (HVar k n) :=
  (List.finRange k).map (fun j => ⟨j, i⟩)

/-- The `k`-party AND gadget at position `i`. -/
def allOn {k n : Nat} (σ : HVar k n → Bool) (i : Fin n) : Bool :=
  (List.finRange k).all (fun j => σ ⟨j, i⟩)

/-- The gadget monomial evaluates to the AND gadget. -/
theorem monoEval_andMono {k n : Nat} (σ : HVar k n → Bool) (i : Fin n) :
    monoEval (andMono k i) σ = if allOn σ i then 1 else 0 := by
  simp [monoEval, andMono, allOn, List.all_map]

/-- The degree-`1` axiom `U_i : ∑_j (1 - x_{j,i}) ≥ 1`, i.e. `(k - 1) - ∑_j x_{j,i} ≥ 0`. -/
def unitPoly (k : Nat) {n : Nat} (i : Fin n) : Poly (HVar k n) :=
  ((k : Int) - 1, []) :: (List.finRange k).map (fun j => (-1, [⟨j, i⟩]))

/-- The degree-`k` axiom `B : ∑_i ∏_j x_{j,i} - 1 ≥ 0`. -/
def bigPoly (k n : Nat) : Poly (HVar k n) :=
  (-1, []) :: (List.finRange n).map (fun i => (1, andMono k i))

/-- The block sum `-∑_{base ≤ i < base + len} ∏_j x_{j,i} ≥ 0`. -/
def rangePoly (k n base len : Nat) : Poly (HVar k n) :=
  ((List.finRange n).filter (fun i => decide (base ≤ i.val) && decide (i.val < base + len))).map
    (fun i => (-1, andMono k i))

/-- `U_i` holds iff the gadget at `i` is off. -/
theorem unitPoly_line {k n : Nat} (i : Fin n) (σ : HVar k n → Bool) :
    polyLine (unitPoly k i) σ = !allOn σ i := by
  have hsum : polyEval (unitPoly k i) σ =
      ((k : Int) - 1) - cnt (List.finRange k) (fun j => σ ⟨j, i⟩) := by
    simp only [polyEval, unitPoly, intSum_cons, intSum_map, cnt, monoEval]
    have : intSum (List.finRange k)
        (fun j => -1 * (if ([⟨j, i⟩] : Monomial (HVar k n)).all σ then (1 : Int) else 0)) =
        -intSum (List.finRange k) (fun j => if σ ⟨j, i⟩ then (1 : Int) else 0) := by
      rw [← PNP.ThresholdAndNaturalProofsFrontier.intSum_neg]
      exact intSum_congr (fun j _ => by cases h : σ ⟨j, i⟩ <;> simp [h])
    simp only [List.all_nil, ↓reduceIte, Int.mul_one] at this ⊢
    rw [this]; omega
  obtain ⟨hle, heq⟩ := cnt_le_length (List.finRange k) (fun j => σ ⟨j, i⟩)
  simp only [List.length_finRange] at hle heq
  simp only [polyLine, hsum, allOn]
  cases hall : (List.finRange k).all (fun j => σ ⟨j, i⟩)
  · have hne : cnt (List.finRange k) (fun j => σ ⟨j, i⟩) ≠ k := by
      intro h
      have := heq.mp h
      rw [List.all_eq_true.mpr this] at hall; cases hall
    simp only [Bool.not_false, decide_eq_true_eq]
    omega
  · have := heq.mpr (List.all_eq_true.mp hall)
    simp only [Bool.not_true, decide_eq_false_iff_not, not_le]
    omega

/-- `B` holds iff some gadget is on. -/
theorem bigPoly_line {k n : Nat} (σ : HVar k n → Bool) :
    polyLine (bigPoly k n) σ = decide (∃ i : Fin n, allOn σ i = true) := by
  have hsum : polyEval (bigPoly k n) σ = -1 + cnt (List.finRange n) (allOn σ) := by
    simp only [polyEval, bigPoly, intSum_cons, intSum_map, cnt, monoEval_andMono]
    simp [monoEval]
  have := one_le_cnt_iff (List.finRange n) (allOn σ)
  simp only [polyLine, hsum]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    obtain ⟨i, _, hi⟩ := this.mp (by omega)
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have := this.mpr ⟨i, List.mem_finRange i, hi⟩
    omega

/-- A block sum holds iff every gadget in the block is off. -/
theorem rangePoly_line {k n : Nat} (base len : Nat) (σ : HVar k n → Bool) :
    polyLine (rangePoly k n base len) σ = true ↔
      ∀ i : Fin n, base ≤ i.val → i.val < base + len → allOn σ i = false := by
  let L := (List.finRange n).filter (fun i => decide (base ≤ i.val) && decide (i.val < base + len))
  have hsum : polyEval (rangePoly k n base len) σ = -cnt L (allOn σ) := by
    simp only [polyEval, rangePoly, intSum_map, monoEval_andMono, cnt]
    rw [← PNP.ThresholdAndNaturalProofsFrontier.intSum_neg]
    exact intSum_congr (fun i _ => by split <;> simp)
  have hpos := one_le_cnt_iff L (allOn σ)
  have hnn := cnt_nonneg L (allOn σ)
  simp only [polyLine, hsum, decide_eq_true_eq]
  constructor
  · intro h i hb hl
    cases hon : allOn σ i
    · rfl
    · have := hpos.mpr ⟨i, by simp [L, hb, hl], hon⟩
      omega
  · intro h
    by_contra hcon
    obtain ⟨i, hi, hon⟩ := hpos.mp (by omega)
    simp only [L, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hi
    rw [h i hi.2.1 hi.2.2] at hon; cases hon

/-- Block sums are degree-`k` threshold lines of weight `≤ n`. -/
theorem rangePoly_isThLine {k n : Nat} (base len : Nat) :
    IsThLine k n (polyLine (rangePoly k n base len)) := by
  refine ⟨rangePoly k n base len, fun t ht => ?_, ?_, fun _ => rfl⟩
  · simp only [rangePoly, List.mem_map] at ht
    obtain ⟨i, _, rfl⟩ := ht
    simp [andMono]
  · have hw : ∀ l : List (Fin n), polyWeight (l.map (fun i => ((-1 : Int), andMono k i))) =
        l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, polyWeight, ih, List.length_cons]; omega
    simp only [rangePoly, hw]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- The `U_i` axioms are degree-`1` threshold lines of weight `2 k - 1`. -/
theorem unitPoly_isThLine {k n : Nat} (hk : 1 ≤ k) (i : Fin n) :
    IsThLine 1 (2 * k - 1) (polyLine (unitPoly k i)) := by
  refine ⟨unitPoly k i, fun t ht => ?_, ?_, fun _ => rfl⟩
  · simp only [unitPoly, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨j, _, rfl⟩ <;> simp
  · have hw : ∀ l : List (Fin k),
        polyWeight (l.map (fun j => ((-1 : Int), ([⟨j, i⟩] : Monomial (HVar k n))))) = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => simp only [List.map_cons, polyWeight, ih, List.length_cons]; omega
    simp only [unitPoly, polyWeight, hw, List.length_finRange]
    omega

/-- **The family `H_{k,n}` (`hForm`):** the axioms `U_0, …, U_{n-1}` followed by `B`. -/
def hForm (k n : Nat) : List ((HVar k n → Bool) → Bool) :=
  (List.finRange n).map (fun i => polyLine (unitPoly k i)) ++ [polyLine (bigPoly k n)]

/-- `H_{k,n}` has `n + 1` axioms. -/
theorem hForm_length (k n : Nat) : (hForm k n).length = n + 1 := by simp [hForm]

/-- Axiom `i < n` of `H_{k,n}` is `U_i`. -/
theorem axLine_hForm_unit {k n : Nat} (i : Nat) (hi : i < n) :
    axLine (hForm k n) i = polyLine (unitPoly k ⟨i, hi⟩) := by
  have hlen : i < ((List.finRange n).map (fun i => polyLine (unitPoly k i))).length := by
    simpa using hi
  simp only [axLine, hForm]
  rw [List.getElem?_append_left hlen, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- Axiom `n` of `H_{k,n}` is `B`. -/
theorem axLine_hForm_big (k n : Nat) : axLine (hForm k n) n = polyLine (bigPoly k n) := by
  simp [axLine, hForm, List.getElem?_append_right]

/-! ## Section 3: Low `Th(k)` Rank -/

/-- The dyadic block-summing tree over positions `[base, base + 2 ^ t)`. -/
def rangeTree (k n : Nat) : Nat → Nat → SemTree (HVar k n → Bool)
  | 0, base =>
      if h : base < n then .leaf (some base) (polyLine (unitPoly k ⟨base, h⟩))
      else .leaf none (polyLine (rangePoly k n base 1))
  | t + 1, base =>
      .node2 (polyLine (rangePoly k n base (2 ^ (t + 1)))) (rangeTree k n t base)
        (rangeTree k n t (base + 2 ^ t))

/-- Specification of the dyadic tree. -/
theorem rangeTree_spec {k n : Nat} (hk : 1 ≤ k) :
    ∀ (t base : Nat),
      (rangeTree k n t base).Valid (hForm k n) ∧ (∀ σ, (rangeTree k n t base).HypsTrue σ) ∧
      (∀ σ, (rangeTree k n t base).line σ = true ↔
        ∀ i : Fin n, base ≤ i.val → i.val < base + 2 ^ t → allOn σ i = false) ∧
      (rangeTree k n t base).NonAxLines (IsThLine k n) ∧ (rangeTree k n t base).depth = t ∧
      (rangeTree k n t base).size + 1 = 2 ^ (t + 1)
  | 0, base => by
      by_cases h : base < n
      · simp only [rangeTree, h, ↓reduceDIte]
        refine ⟨⟨by rw [hForm_length]; omega, fun σ => by rw [axLine_hForm_unit base h]⟩,
          fun _ => trivial, fun σ => ?_, trivial, rfl, rfl⟩
        simp only [SemTree.line, unitPoly_line, Bool.not_eq_true', Nat.pow_zero]
        constructor
        · intro hoff i hb hl
          have : i = ⟨base, h⟩ := Fin.ext (show i.val = base by omega)
          rw [this]; exact hoff
        · intro hall
          exact hall ⟨base, h⟩ (Nat.le_refl _) (show base < base + 1 by omega)
      · simp only [rangeTree, h, ↓reduceDIte]
        refine ⟨trivial, fun σ => ?_, fun σ => ?_, rangePoly_isThLine base 1, rfl, rfl⟩
        · show polyLine (rangePoly k n base 1) σ = true
          exact (rangePoly_line base 1 σ).mpr (fun i hb _ => absurd (Nat.lt_of_le_of_lt hb i.isLt) h)
        · simp only [SemTree.line, Nat.pow_zero]
          exact rangePoly_line base 1 σ
  | t + 1, base => by
      obtain ⟨vl, hl, ll, nl, dl, sl⟩ := rangeTree_spec hk t base
      obtain ⟨vr, hr, lr, nr, dr, sr⟩ := rangeTree_spec hk t (base + 2 ^ t)
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [Nat.pow_succ]; omega
      refine ⟨⟨vl, vr, fun σ hσl hσr => ?_⟩, fun σ => ⟨hl σ, hr σ⟩, fun σ => ?_,
        ⟨rangePoly_isThLine base _, nl, nr⟩, ?_, ?_⟩
      · rw [rangePoly_line]
        intro i hb hlt
        by_cases hi : i.val < base + 2 ^ t
        · exact (ll σ).mp hσl i hb hi
        · exact (lr σ).mp hσr i (by omega) (by omega)
      · simp only [rangeTree, SemTree.line]
        exact rangePoly_line base _ σ
      · simp only [rangeTree, SemTree.depth, dl, dr, Nat.max_self]
      · simp only [rangeTree, SemTree.size]
        rw [hpow] at *
        rw [Nat.pow_succ]
        omega

/-- **Low-rank `Th(k)` refutation of `H_{k,n}` (`hForm_thK_refutation`):** for `k ≥ 1` and
`n ≥ 1`, `H_{k,n}` has a tree-like `Th(k)` refutation of weight `n`, depth `⌈log₂ n⌉ + 1`, and
size `2 ^ (⌈log₂ n⌉ + 1) + 1`. -/
theorem hForm_thK_refutation (k n : Nat) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∃ T : SemTree (HVar k n → Bool), ThKRefutation k n (hForm k n) T ∧
      T.depth = Nat.clog 2 n + 1 ∧ T.size = 2 ^ (Nat.clog 2 n + 1) + 1 := by
  obtain ⟨v, hh, hline, hlines, hdep, hsize⟩ := rangeTree_spec (n := n) hk (Nat.clog 2 n) 0
  have hcover : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  refine ⟨.node2 (fun _ => false) (rangeTree k n (Nat.clog 2 n) 0)
    (.leaf (some n) (polyLine (bigPoly k n))), ⟨⟨⟨v, ⟨by rw [hForm_length]; omega,
      fun σ => by rw [axLine_hForm_big]⟩, fun σ hσ hb => ?_⟩, fun σ => ⟨hh σ, trivial⟩,
      fun _ => rfl⟩, ⟨isThLine_mono (Nat.le_refl k) hn (isThLine_false k), hlines, trivial⟩⟩,
    by simp [SemTree.depth, hdep], by simp [SemTree.size]; omega⟩
  exfalso
  simp only [SemTree.line, bigPoly_line, decide_eq_true_eq] at hb
  obtain ⟨i, hi⟩ := hb
  have := (hline σ).mp hσ i (Nat.zero_le _) (by have := i.isLt; omega)
  rw [this] at hi; cases hi

/-! ## Section 4: Fooling Sets and High `Th(1)` Rank (Two Parties) -/

/-- **Fooling-set bound (`fooling_card_le`):** if a two-party protocol outputs `o` on every pair
`(x, g x)` with `x ∈ S`, and for distinct `x, x' ∈ S` it cannot output `o` on both crossed pairs,
then `|S| ≤ 2 ^ cost`. -/
theorem fooling_card_le {X Y α : Type} [DecidableEq X] (g : X → Y) (o : α) :
    ∀ (π : DetCommProtocol X Y α) (S : Finset X), (∀ x ∈ S, π.eval x (g x) = o) →
      (∀ x ∈ S, ∀ x' ∈ S, π.eval x (g x') = o → π.eval x' (g x) = o → x = x') →
      S.card ≤ 2 ^ π.ccCost
  | .leaf a, S, h1, h2 => by
      simp only [DetCommProtocol.ccCost, Nat.pow_zero]
      refine Finset.card_le_one.mpr (fun x hx x' hx' => h2 x hx x' hx' ?_ ?_)
      · simpa [DetCommProtocol.eval] using h1 x hx
      · simpa [DetCommProtocol.eval] using h1 x hx
  | .alice f l r, S, h1, h2 => by
      have hr := fooling_card_le g o r (S.filter (fun x => f x = true))
        (fun x hx => by
          have hfx := (Finset.mem_filter.mp hx).2
          have := h1 x (Finset.mem_filter.mp hx).1
          simpa [DetCommProtocol.eval, hfx] using this)
        (fun x hx x' hx' e1 e2 => by
          have hfx := (Finset.mem_filter.mp hx).2
          have hfx' := (Finset.mem_filter.mp hx').2
          exact h2 x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1
            (by simpa [DetCommProtocol.eval, hfx] using e1)
            (by simpa [DetCommProtocol.eval, hfx'] using e2))
      have hl := fooling_card_le g o l (S.filter (fun x => ¬ f x = true))
        (fun x hx => by
          have hfx : f x = false := by simpa using (Finset.mem_filter.mp hx).2
          have := h1 x (Finset.mem_filter.mp hx).1
          simpa [DetCommProtocol.eval, hfx] using this)
        (fun x hx x' hx' e1 e2 => by
          have hfx : f x = false := by simpa using (Finset.mem_filter.mp hx).2
          have hfx' : f x' = false := by simpa using (Finset.mem_filter.mp hx').2
          exact h2 x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1
            (by simpa [DetCommProtocol.eval, hfx] using e1)
            (by simpa [DetCommProtocol.eval, hfx'] using e2))
      have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun x => f x = true)
      have h1' : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      have h2' : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      simp only [DetCommProtocol.ccCost, Nat.pow_succ]
      omega
  | .bob g' l r, S, h1, h2 => by
      have hr := fooling_card_le g o r (S.filter (fun x => g' (g x) = true))
        (fun x hx => by
          have hgx := (Finset.mem_filter.mp hx).2
          have := h1 x (Finset.mem_filter.mp hx).1
          simpa [DetCommProtocol.eval, hgx] using this)
        (fun x hx x' hx' e1 e2 => by
          have hgx := (Finset.mem_filter.mp hx).2
          have hgx' := (Finset.mem_filter.mp hx').2
          exact h2 x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1
            (by simpa [DetCommProtocol.eval, hgx'] using e1)
            (by simpa [DetCommProtocol.eval, hgx] using e2))
      have hl := fooling_card_le g o l (S.filter (fun x => ¬ g' (g x) = true))
        (fun x hx => by
          have hgx : g' (g x) = false := by simpa using (Finset.mem_filter.mp hx).2
          have := h1 x (Finset.mem_filter.mp hx).1
          simpa [DetCommProtocol.eval, hgx] using this)
        (fun x hx x' hx' e1 e2 => by
          have hgx : g' (g x) = false := by simpa using (Finset.mem_filter.mp hx).2
          have hgx' : g' (g x') = false := by simpa using (Finset.mem_filter.mp hx').2
          exact h2 x (Finset.mem_filter.mp hx).1 x' (Finset.mem_filter.mp hx').1
            (by simpa [DetCommProtocol.eval, hgx'] using e1)
            (by simpa [DetCommProtocol.eval, hgx] using e2))
      have hsplit :=
        Finset.card_filter_add_card_filter_not (s := S) (fun x => g' (g x) = true)
      have h1' : 2 ^ r.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      have h2' : 2 ^ l.ccCost ≤ 2 ^ max l.ccCost r.ccCost :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      simp only [DetCommProtocol.ccCost, Nat.pow_succ]
      omega

/-- Alice owns party `0`'s bits, Bob party `1`'s. -/
def owner2 {n : Nat} (v : HVar 2 n) : Bool := decide (v.1.val = 0)

/-- Alice's encoding. -/
def ea2 {n : Nat} (x : Fin n → Bool) (v : HVar 2 n) : Bool := x v.2

/-- Bob's encoding. -/
def eb2 {n : Nat} (y : Fin n → Bool) (v : HVar 2 n) : Bool := y v.2

/-- The two-party encoding of `(x, y)`. -/
def enc2 {n : Nat} (i : (Fin n → Bool) × (Fin n → Bool)) : HVar 2 n → Bool :=
  splitEnc owner2 ea2 eb2 i.1 i.2

/-- On the encoding, the gadget at `i` is `x i && y i`. -/
theorem allOn_enc2 {n : Nat} (x y : Fin n → Bool) (i : Fin n) :
    allOn (enc2 (x, y)) i = (x i && y i) := by
  simp [allOn, enc2, splitEnc, owner2, ea2, eb2, List.finRange_succ]

/-- The pulled-back axioms of `H_{2,n}`. -/
def hForm2 (n : Nat) : List ((Fin n → Bool) × (Fin n → Bool) → Bool) :=
  (hForm 2 n).map (fun ℓ i => ℓ (enc2 i))

/-- Axiom lines of `H_{2,n}` at two-party inputs. -/
theorem axLine_hForm2 {n : Nat} (idx : Nat) (i : (Fin n → Bool) × (Fin n → Bool)) :
    axLine (hForm2 n) idx i = axLine (hForm 2 n) idx (enc2 i) :=
  SemTree.axLine_map_pull enc2 (hForm 2 n) idx i

/-- If no gadget is on, the only falsified axiom is `B`. -/
theorem axFalse_hForm2_eq {n : Nat} (x y : Fin n → Bool) (idx : Nat)
    (hoff : ∀ i, (x i && y i) = false) (h : AxFalse (hForm2 n) (x, y) idx) : idx = n := by
  obtain ⟨hlt, hf⟩ := h
  have hlt' : idx < n + 1 := by simpa [hForm2, hForm_length] using hlt
  by_contra hne
  have hi : idx < n := by omega
  rw [axLine_hForm2, axLine_hForm_unit idx hi, unitPoly_line, allOn_enc2,
    hoff] at hf
  cases hf

/-- If `B` is falsified, no gadget is on. -/
theorem gadgets_off_of_big_false {n : Nat} (x y : Fin n → Bool)
    (h : axLine (hForm2 n) n (x, y) = false) : ∀ i, (x i && y i) = false := by
  intro i
  rw [axLine_hForm2, axLine_hForm_big, bigPoly_line, decide_eq_false_iff_not] at h
  cases hxy : (x i && y i)
  · rfl
  · exact absurd ⟨i, by rw [allOn_enc2]; exact hxy⟩ h

/-- **Two-party search lower bound for `H_{2,n}` (`hForm_search_lb`):** every deterministic
protocol finding a falsified axiom of `H_{2,n}` (Alice: `x_{0,·}`, Bob: `x_{1,·}`) costs `≥ n`.
The fooling set is `{(x, ¬x)}`. -/
theorem hForm_search_lb (n : Nat) (π : DetCommProtocol (Fin n → Bool) (Fin n → Bool) Nat)
    (hπ : SolvesSearch (detModel _ _) (hForm2 n) π) : n ≤ π.ccCost := by
  let g : (Fin n → Bool) → (Fin n → Bool) := fun x i => !x i
  have hdiag : ∀ x, π.eval x (g x) = n := fun x =>
    axFalse_hForm2_eq x (g x) _ (fun i => by simp [g]) (hπ (x, g x))
  have hcard := fooling_card_le g n π Finset.univ (fun x _ => hdiag x)
    (fun x _ x' _ e1 e2 => by
      have h1 := hπ (x, g x')
      have h2 := hπ (x', g x)
      change AxFalse (hForm2 n) (x, g x') (π.eval x (g x')) at h1
      change AxFalse (hForm2 n) (x', g x) (π.eval x' (g x)) at h2
      rw [e1] at h1
      rw [e2] at h2
      have o1 := gadgets_off_of_big_false x (g x') h1.2
      have o2 := gadgets_off_of_big_false x' (g x) h2.2
      funext i
      have a := o1 i
      have b := o2 i
      simp only [g] at a b
      cases hx : x i <;> cases hx' : x' i <;> simp_all)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  by_contra hlt
  have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show π.ccCost < n by omega)
  omega

/-- `Th(1)` refutations of `H_{2,n}` are two-party `T^{cc}(b + 1)` refutations with expensive
axiom `B`. -/
theorem th1_hForm_to_tcc (n : Nat) {W b : Nat} (hW : 3 ≤ W) (hb : 2 * W < 2 ^ b)
    {T : SemTree (HVar 2 n → Bool)} (h : ThKRefutation 1 W (hForm 2 n) T) :
    TccRefutation (detModel (Fin n → Bool) (Fin n → Bool)) (b + 1) n (hForm2 n) (T.pull enc2) := by
  have hcost : ∀ ℓ, IsThLine 1 W ℓ →
      (detModel (Fin n → Bool) (Fin n → Bool)).HasCost (fun i => ℓ (enc2 i)) (b + 1) := by
    intro ℓ hℓ
    obtain ⟨p, hdeg, hw, hsem⟩ := hℓ
    exact (th1_detComm_hasCost owner2 ea2 eb2 (splitPure_of_degLe_one _ hdeg) hw hb).congr
      (fun i => (hsem _).symm) (Nat.le_refl _)
  refine ⟨⟨SemTree.pull_valid enc2 T h.refutes.valid,
    fun i => (SemTree.pull_hypsTrue enc2 i T).mpr (h.refutes.hyps _),
    fun i => by rw [SemTree.pull_line]; exact h.refutes.root _⟩,
    SemTree.pull_nonAxLines enc2 hcost T h.lines, fun idx hne hlt => ?_⟩
  have hlt' : idx < n := by
    have : idx < n + 1 := by simpa [hForm2, hForm_length] using hlt
    omega
  refine (hcost _ (isThLine_mono (Nat.le_refl 1) (by omega)
    (unitPoly_isThLine (by decide) ⟨idx, hlt'⟩))).congr (fun i => ?_) (Nat.le_refl _)
  rw [axLine_hForm2, axLine_hForm_unit idx hlt']

/-- **High `Th(1)` rank and tree size for `H_{2,n}` (`hForm_th1_bounds`):** every `Th(1)`
refutation of `H_{2,n}` with weights `3 ≤ W`, `2 W < 2 ^ b` has rank `d` with `n ≤ (b + 1) d`,
and every tree-like one has `L` axiom leaves with `3 ^ t < 2 ^ t * L` whenever
`(b + 1)(t + 3) < n`. -/
theorem hForm_th1_bounds (n : Nat) {W b : Nat} (hW : 3 ≤ W) (hb : 2 * W < 2 ^ b)
    {T : SemTree (HVar 2 n → Bool)} (h : ThKRefutation 1 W (hForm 2 n) T) :
    n ≤ (b + 1) * T.depth ∧ ∀ t, (b + 1) * (t + 3) < n → 3 ^ t < 2 ^ t * T.axLeaves := by
  have htcc := th1_hForm_to_tcc n hW hb h
  refine ⟨?_, fun t ht => ?_⟩
  · have := rcc_rank_lb_of_search_lb (tcc_embeds_into_rcc htcc) n (fun π hπ => hForm_search_lb n π hπ)
    rwa [SemTree.pull_depth] at this
  · have := tcc_size_lb_of_search_lb htcc t (fun π hπ => by
      have := hForm_search_lb n π hπ
      show (b + 1) * (t + 3) < π.ccCost
      omega)
    rwa [SemTree.pull_axLeaves] at this

/-- **Exponential rank gap `Th(1) ⊊ Th(2)` at equal weight (`th1_th2_rank_gap`):** for `s ≥ 2`
and `n = W = 2 ^ s`, `H_{2,n}` has a tree-like `Th(2)` refutation of weight `W`, rank `s + 1`,
and size `2 ^ (s + 1) + 1`, while every `Th(1)` refutation of weight `≤ W` has rank `d` with
`2 ^ s ≤ (s + 3) d`, and every tree-like one has `3 ^ t < 2 ^ t * L` axiom leaves whenever
`(s + 3)(t + 3) < 2 ^ s`. -/
theorem th1_th2_rank_gap (s : Nat) (hs : 2 ≤ s) :
    (∃ T : SemTree (HVar 2 (2 ^ s) → Bool), ThKRefutation 2 (2 ^ s) (hForm 2 (2 ^ s)) T ∧
      T.depth = s + 1 ∧ T.size = 2 ^ (s + 1) + 1) ∧
    ∀ T : SemTree (HVar 2 (2 ^ s) → Bool), ThKRefutation 1 (2 ^ s) (hForm 2 (2 ^ s)) T →
      2 ^ s ≤ (s + 3) * T.depth ∧
        ∀ t, (s + 3) * (t + 3) < 2 ^ s → 3 ^ t < 2 ^ t * T.axLeaves := by
  have hclog : Nat.clog 2 (2 ^ s) = s := Nat.clog_pow 2 s (by decide)
  have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  refine ⟨?_, fun T hT => ?_⟩
  · obtain ⟨T, hT, hd, hsz⟩ := hForm_thK_refutation 2 (2 ^ s) (by decide) hpos
    exact ⟨T, hT, by rw [hd, hclog], by rw [hsz, hclog]⟩
  · have h4 : 4 ≤ 2 ^ s := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hs
    have hb : 2 * 2 ^ s < 2 ^ (s + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    exact hForm_th1_bounds (2 ^ s) (by omega) hb hT

/-! ## Section 5: General `k` Under an Explicit NOF Hypothesis, and the Hierarchy -/

/-- The NOF communication hypothesis for `H_{k,n}`: every `k`-party number-on-forehead protocol
solving its falsified-axiom search problem costs at least `L`. -/
def NOFSearchLB (k n L : Nat) : Prop :=
  ∀ π : NOFProtocol k (fun _ => Fin n → Bool) Nat,
    SolvesSearch (nofModel k (fun _ => Fin n → Bool)) ((hForm k n).map (fun ℓ x => ℓ (nofEnc x)))
      π → L ≤ π.cost

/-- **`Th(k - 1)` rank under the NOF hypothesis (`hForm_thK_pred_bounds_of_nof_hyp`):** for
`k ≥ 2`, if `NOFSearchLB k n L`, every `Th(k - 1)` refutation of `H_{k,n}` with weights
`2 k - 1 ≤ W`, `2 W < 2 ^ b` has rank `d` with `L ≤ k b d`, and every tree-like one has
`3 ^ t < 2 ^ t * L'` axiom leaves whenever `k b (t + 3) < L`. -/
theorem hForm_thK_pred_bounds_of_nof_hyp (k n : Nat) (hk : 2 ≤ k) {L W b : Nat}
    (hW : 2 * k - 1 ≤ W) (hb : 2 * W < 2 ^ b) (hyp : NOFSearchLB k n L)
    {T : SemTree (HVar k n → Bool)} (h : ThKRefutation (k - 1) W (hForm k n) T) :
    L ≤ (k * b) * T.depth ∧ ∀ t, (k * b) * (t + 3) < L → 3 ^ t < 2 ^ t * T.axLeaves := by
  refine bhp_nof_thK_bounds_of_search_lb (by omega) hyp hb (e := n) (fun i hne hlt => ?_) h
  have hlt' : i < n := by
    have : i < n + 1 := by simpa [hForm_length] using hlt
    omega
  rw [axLine_hForm_unit i hlt']
  exact isThLine_mono (by omega) hW (unitPoly_isThLine (by omega) ⟨i, hlt'⟩)

/-- **Strict `Th(k)` rank hierarchy (`bhp_thk_strict_hierarchy`):**
1. (monotonicity) `Th(k - 1, W) ⊆ Th(k, W)` on the same trees;
2. (upper bound) for `k ≥ 1`, `n ≥ 1`, `H_{k,n}` has a tree-like `Th(k)` refutation of weight `n`
   and rank `⌈log₂ n⌉ + 1`;
3. (lower bound, `k = 2`, unconditional) every `Th(1)` refutation of `H_{2,n}` with weights
   `3 ≤ W`, `2 W < 2 ^ b` has rank `≥ n / (b + 1)`;
4. (lower bound, general `k ≥ 2`, under `NOFSearchLB k n L`) every `Th(k - 1)` refutation with
   weights `2 k - 1 ≤ W`, `2 W < 2 ^ b` has rank `≥ L / (k b)`. -/
theorem bhp_thk_strict_hierarchy :
    (∀ {V : Type} (k W : Nat) (Φ : List ((V → Bool) → Bool)) (T : SemTree (V → Bool)),
      ThKRefutation (k - 1) W Φ T → ThKRefutation k W Φ T) ∧
    (∀ k n : Nat, 1 ≤ k → 1 ≤ n → ∃ T : SemTree (HVar k n → Bool),
      ThKRefutation k n (hForm k n) T ∧ T.depth = Nat.clog 2 n + 1) ∧
    (∀ n W b : Nat, 3 ≤ W → 2 * W < 2 ^ b → ∀ T : SemTree (HVar 2 n → Bool),
      ThKRefutation 1 W (hForm 2 n) T → n ≤ (b + 1) * T.depth) ∧
    (∀ k n L W b : Nat, 2 ≤ k → 2 * k - 1 ≤ W → 2 * W < 2 ^ b → NOFSearchLB k n L →
      ∀ T : SemTree (HVar k n → Bool), ThKRefutation (k - 1) W (hForm k n) T →
        L ≤ (k * b) * T.depth) := by
  refine ⟨fun k W Φ T h => thKRefutation_mono (Nat.sub_le k 1) (Nat.le_refl W) h,
    fun k n hk hn => ?_, fun n W b hW hb T h => (hForm_th1_bounds n hW hb h).1,
    fun k n L W b hk hW hb hyp T h => (hForm_thK_pred_bounds_of_nof_hyp k n hk hW hb hyp h).1⟩
  obtain ⟨T, hT, hd, _⟩ := hForm_thK_refutation k n hk hn
  exact ⟨T, hT, hd⟩

/-! ## Section 6: Rank-Closure Gaps -/

/-- No tree-like `Th(k)` refutation of `Φ` with weight `≤ W` has rank `≤ ρ`. -/
def NoLowRankRefutation {V : Type} (k W ρ : Nat) (Φ : List ((V → Bool) → Bool)) : Prop :=
  ∀ T : SemTree (V → Bool), ThKRefutation k W Φ T → ρ < T.depth

/-- **Gap transfer for `H_{2,n}` (`th1_rank_gap`):** for weights `3 ≤ W`, `2 W < 2 ^ b` and every
`ρ` with `(b + 1) ρ < n`, `H_{2,n}` has no `Th(1)` refutation of rank `≤ ρ`, although it has a
`Th(2)` refutation of rank `⌈log₂ n⌉ + 1` (`hForm_thK_refutation`). -/
theorem th1_rank_gap (n : Nat) {W b ρ : Nat} (hW : 3 ≤ W) (hb : 2 * W < 2 ^ b)
    (hρ : (b + 1) * ρ < n) : NoLowRankRefutation 1 W ρ (hForm 2 n) := by
  intro T hT
  have := (hForm_th1_bounds n hW hb hT).1
  by_contra hle
  have : (b + 1) * T.depth ≤ (b + 1) * ρ := Nat.mul_le_mul_left _ (by omega)
  omega

/-- **Rank-closure consistency (`rank_gap_closure_consistent`):** if `Φ` has no `Th(k)`
refutation of rank `≤ ρ`, then every line derived from `Φ` by a valid tree-like `Th(k)`
derivation of rank `≤ ρ` (tautological hypotheses, degree-`≤ k` weight-`≤ W` lines) is
satisfiable. In other words the rank-`ρ` semantic `Th(k)` closure of `Φ` is consistent even
though `Φ` itself is unsatisfiable: the proof-system form of an integrality gap. -/
theorem rank_gap_closure_consistent {V : Type} {k W ρ : Nat} {Φ : List ((V → Bool) → Bool)}
    (hgap : NoLowRankRefutation k W ρ Φ) (T : SemTree (V → Bool)) (hv : T.Valid Φ)
    (hh : ∀ σ, T.HypsTrue σ) (hl : T.NonAxLines (IsThLine k W)) (hd : T.depth ≤ ρ) :
    ∃ σ, T.line σ = true := by
  by_contra hcon
  have hroot : ∀ σ, T.line σ = false := fun σ => by
    cases h : T.line σ with
    | false => rfl
    | true => exact absurd ⟨σ, h⟩ hcon
  have := hgap T ⟨⟨hv, hh, hroot⟩, hl⟩
  omega

end PNP.BHPThKStrictHierarchyAndGaps

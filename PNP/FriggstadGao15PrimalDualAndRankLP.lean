/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FriggstadGao15TreeUnsplittableFlowLPCore

/-!
# Primal-Dual `Compact-LP` Analysis, `Rank-LP` Dominance, & General Reductions (`Friggstad & Gao 2015`)

Formalizes Sections 2, 3, Appendix A, and Appendix B (upper bounds) of Zachary Friggstad and
Zhihan Gao, *"On Linear Programming Relaxations for Unsplittable Flow in Trees"*
(*APPROX/RANDOM 2015*, LIPIcs Vol. 40, pp. 265-283,
`doi:10.4230/LIPIcs.APPROX-RANDOM.2015.265`), using strictly zero-Mathlib Lean 4 core `Rat`:

1. **Relaxed Complementary Slackness & `Algorithm 1` (`Section 1`):**
   - Generalized `Lemma 11` (`lemma11_relaxed_cs`): `lpObj I x ≤ (4k + 1) * |S|` (`≤ 9 * |S|` for
     `UFP-tree`).
   - Computable demand-sorted greedy algorithm (`sortByDemand`, `greedyRun`) with blocking-edge
     monotonicity invariant.
2. **Subtree Path Decomposition (`K ∪ B`) & `Lemma 12` (`Section 2`):**
   - Arbitrary-root orientation lemmas (`distVert`, `distEdge`, `exists_farEnd_eq`) and
     terminal/branch partition of `T'` into at most `2 * k * |S|` constant-load paths covering
     `D_u` by blocking sets (`lemma12_blocking_cover`).
3. **Minimal Hitting Set `F`, `Lemmas 13-15`, & Intersecting `Theorems 4, 7, 20` (`Section 3`):**
   - Computable minimal hitting set `F ⊆ F'`, telescoping dual `y_e ≥ 0` (`lemma13_dual_y`),
     parameterized-endpoint `lemma14_ds_covered` (repaired `[FG15-E3]`), `lemma15_rcs_verified`,
     and unit-weight intersecting integrality gaps `≤ 4k + 1` (`≤ 9` for `UFP-tree`).
4. **`Lemma 16`, `Theorem 5`, & Repaired `Lemma 10` (`Section 4`):**
   - General nonnegative packing dominance (`lemma16_packing_rank_dominance`) and `Rank-LP`
     approximation (`theorem5_compactLP_to_rankLP`, `x / 9 ∈ Rank-LP` for `UFP-tree`).
   - Repaired `Lemma 10` (`App. A.1-A.3`, `[FG15-E1]` subtraction-free `phiLog2` weighted centroid
     decomposition and `[FG15-E2]` `W = 0` + singleton-vs-bucket guard without LP optimality),
     yielding the general `O(k * log n * min(log m, log(k * n)))` and `UFP-tree`
     `O(log n * min(log m, log n))` integrality gap upper bounds (`Theorems 4, 7, 20`).
-/

set_option autoImplicit false

namespace PNP.FriggstadGao15PrimalDualAndRankLP

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

open PNP.FriggstadGao15TreeUnsplittableFlowLPCore

/-! ## Section 1: Generalized `Lemma 11` (RCS), List Extrema, & `Algorithm 1` -/

private theorem rat_zero_cast : ((0 : Nat) : Rat) = 0 := rfl
private theorem rat_one_cast : ((1 : Nat) : Rat) = 1 := rfl
private theorem rat_two_cast : ((2 : Nat) : Rat) = 2 := rfl
private theorem rat_lt_trans {a b c : Rat} (h1 : a < b) (h2 : b < c) : a < c :=
  rat_lt_of_lt_of_le h1 (Rat.le_of_lt h2)

/-- Generic computable list extremum under a Boolean comparator `better`. -/
def argOptBy {α : Type} (better : α → α → Bool) : List α → Option α
  | [] => none
  | a :: l => some (l.foldl (fun best x => if better x best then x else best) a)

/-- Specification of `argOptBy` for any reflexive, transitive, total preorder `R`. -/
theorem argOptBy_spec {α : Type} {better : α → α → Bool} {R : α → α → Prop}
    (hR : ∀ x y, better x y = true ↔ R x y) (hrefl : ∀ x, R x x)
    (htrans : ∀ x y z, R x y → R y z → R x z) (htot : ∀ x y, ¬ R x y → R y x)
    {l : List α} {x0 : α} (hx0 : x0 ∈ l) :
    ∃ m, argOptBy better l = some m ∧ m ∈ l ∧ ∀ x ∈ l, R m x := by
  cases l with
  | nil => cases hx0
  | cons a l =>
      have hfold : ∀ (acc : α) (xs : List α),
          let m := xs.foldl (fun b x => if better x b then x else b) acc
          m ∈ acc :: xs ∧ ∀ x ∈ acc :: xs, R m x := by
        intro acc xs; induction xs generalizing acc with
        | nil => exact ⟨List.mem_cons_self, fun x hx =>
            (List.mem_cons.mp hx).elim (fun h => h ▸ hrefl acc) (fun h => nomatch h)⟩
        | cons b xs ih =>
            dsimp only [List.foldl_cons]; cases hb : better b acc
            · simp only [Bool.false_eq_true, ↓reduceIte]; obtain ⟨hm, hle⟩ := ih acc
              have hba := htot b acc (fun h => by rw [(hR b acc).mpr h] at hb; cases hb)
              refine ⟨?_, fun x hx => ?_⟩
              · rcases List.mem_cons.mp hm with h | hl
                · rw [h]; exact List.mem_cons_self
                · exact List.mem_cons_of_mem acc (List.mem_cons_of_mem b hl)
              · rcases List.mem_cons.mp hx with h | hx'
                · rw [h]; exact hle acc List.mem_cons_self
                · rcases List.mem_cons.mp hx' with h | hl
                  · rw [h]; exact htrans _ acc b (hle acc List.mem_cons_self) hba
                  · exact hle x (List.mem_cons_of_mem acc hl)
            · simp only [↓reduceIte]; obtain ⟨hm, hle⟩ := ih b
              refine ⟨List.mem_cons_of_mem acc hm, fun x hx => ?_⟩
              rcases List.mem_cons.mp hx with h | hx'
              · rw [h]; exact htrans _ b acc (hle b List.mem_cons_self) ((hR b acc).mp hb)
              · exact hle x hx'
      obtain ⟨hm, hle⟩ := hfold a l; exact ⟨_, rfl, hm, hle⟩

private theorem argMinRat_spec {α : Type} (f : α → Rat) {l : List α} {x0 : α} (hx0 : x0 ∈ l) :
    ∃ m, argOptBy (fun x y => decide (f x ≤ f y)) l = some m ∧ m ∈ l ∧ ∀ x ∈ l, f m ≤ f x :=
  argOptBy_spec (R := fun x y => f x ≤ f y) (fun _ _ => decide_eq_true_iff)
    (fun _ => Rat.le_refl) (fun _ _ _ => Rat.le_trans) (fun _ _ h => Rat.le_of_lt (Rat.not_le.mp h)) hx0

private theorem argMaxNat_spec {α : Type} (f : α → Nat) {l : List α} {x0 : α} (hx0 : x0 ∈ l) :
    ∃ m, argOptBy (fun x y => decide (f y ≤ f x)) l = some m ∧ m ∈ l ∧ ∀ x ∈ l, f x ≤ f m :=
  argOptBy_spec (R := fun x y => f y ≤ f x) (fun _ _ => decide_eq_true_iff)
    (fun _ => Nat.le_refl _) (fun _ _ _ h1 h2 => Nat.le_trans h2 h1) (fun _ _ h => by omega) hx0

/-- **Lemma 11 (Generalized to `k-TreePacking`):** Relaxed complementary slackness implies
`lpObj I x ≤ (4 * I.k + 1) * totalWeight I S`. -/
theorem lemma11_relaxed_cs (I : TreePackingInst) (hu : I.IsUnitWeight)
    {S : Fin I.n → Bool} {x : Fin I.n → Rat} {y : Fin I.m → Rat}
    {z : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1) → Rat} {z' : Fin I.n → Rat}
    (hx : CompactLPFeasible I x) (hd : DualLPFeasible I y z z')
    (hrcs2 : ∀ i, S i = true → ratListSum (List.finRange I.m)
      (fun e => if I.span i e then I.demand i * y e else 0) ≤ (I.k : Rat))
    (hrcs3 : ∀ e, 0 < y e → I.cap e / 2 ≤ I.subsetLoad S e)
    (hrcs4 : ratListSum I.validBlockingTriples z + ratListSum (List.finRange I.n) z' ≤
      ((2 * I.k + 1 : Nat) : Rat) * (maskCard S : Rat)) :
    I.lpObj x ≤ ((4 * I.k + 1 : Nat) : Rat) * I.totalWeight S := by
  have hcy : ratListSum (List.finRange I.m) (fun e => I.cap e * y e) ≤
      2 * ratListSum (List.finRange I.m) (fun e => I.subsetLoad S e * y e) := by
    rw [ratListSum_mul_left]; refine ratListSum_le_ratListSum fun e _ => ?_
    by_cases hy : 0 < y e
    · have hcap : I.cap e ≤ 2 * I.subsetLoad S e := by
        have h1 := (rat_div_le_iff rat_two_pos).mp (hrcs3 e hy); rwa [Rat.mul_comm] at h1
      simpa [Rat.mul_assoc] using Rat.mul_le_mul_of_nonneg_right hcap (Rat.le_of_lt hy)
    · simp [Rat.le_antisymm (Rat.not_lt.mp hy) (hd.y_nonneg e)]
  have hload : ratListSum (List.finRange I.m) (fun e => I.subsetLoad S e * y e) ≤
      (I.k : Rat) * (maskCard S : Rat) := by
    have h1 : ratListSum (List.finRange I.m) (fun e => I.subsetLoad S e * y e) =
        ratListSum (List.finRange I.m) (fun e => ratListSum (List.finRange I.n)
          (fun i => if S i && I.span i e then I.demand i * y e else 0)) :=
      ratListSum_congr fun e _ => by
        unfold TreePackingInst.subsetLoad; rw [ratListSum_mul_right]
        exact ratListSum_congr fun i _ => by cases S i && I.span i e <;> simp
    rw [h1, ratListSum_swap, maskCard_ratCast, ratListSum_mul_left]
    refine ratListSum_le_ratListSum fun i _ => ?_
    cases hSi : S i
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]
      rw [ratListSum_eq_zero_of_forall fun _ _ => rfl]; exact Rat.le_refl
    · simp only [Bool.true_and, ↓reduceIte, Rat.mul_one]; exact hrcs2 i hSi
  have hterm1 : ratListSum (List.finRange I.m) (fun e => I.cap e * y e) ≤
      ((2 * I.k : Nat) : Rat) * (maskCard S : Rat) := by
    have h1 := Rat.le_trans hcy (Rat.mul_le_mul_of_nonneg_left hload (Rat.le_of_lt rat_two_pos))
    rwa [← Rat.mul_assoc, ← rat_two_cast, ← Rat.natCast_mul] at h1
  have hdual : I.dualObj y z z' ≤ ((4 * I.k + 1 : Nat) : Rat) * (maskCard S : Rat) := by
    unfold TreePackingInst.dualObj; rw [Rat.add_assoc]
    have hsum := rat_add_le_add hterm1 hrcs4; rw [← Rat.add_mul, ← Rat.natCast_add] at hsum
    have hnat : 2 * I.k + (2 * I.k + 1) = 4 * I.k + 1 := by omega
    rwa [hnat] at hsum
  rw [I.totalWeight_unit hu S]; exact Rat.le_trans (I.compactLP_weak_duality hu hx hd) hdual

/-- Insert a task index into a list ordered by nondecreasing demand. -/
def insertByDemand {n : Nat} (d : Fin n → Rat) (a : Fin n) : List (Fin n) → List (Fin n)
  | [] => [a]
  | b :: l => if d a ≤ d b then a :: b :: l else b :: insertByDemand d a l

/-- Computable sorting of `Fin n` by nondecreasing demand `d`. -/
def sortByDemand {n : Nat} (d : Fin n → Rat) : List (Fin n) :=
  (List.finRange n).foldr (insertByDemand d) []

/-- `sortByDemand d` is a duplicate-free permutation of `Fin n` sorted by nondecreasing `d`. -/
theorem sortByDemand_spec {n : Nat} (d : Fin n → Rat) :
    (∀ i, i ∈ sortByDemand d) ∧ (sortByDemand d).Nodup ∧
    (sortByDemand d).Pairwise (fun x y => d x ≤ d y) := by
  have hmem : ∀ a x l, x ∈ insertByDemand d a l ↔ x = a ∨ x ∈ l := by
    intro a x l; induction l with
    | nil => simp [insertByDemand]
    | cons b l ih =>
        unfold insertByDemand; by_cases h : d a ≤ d b
        · simp [h]
        · simp only [h, ↓reduceIte, List.mem_cons, ih]
          exact ⟨fun h1 => h1.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
            fun h1 => h1.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr))⟩
  have hfold : ∀ l : List (Fin n), l.Nodup →
      (∀ x, x ∈ l.foldr (insertByDemand d) [] ↔ x ∈ l) ∧ (l.foldr (insertByDemand d) []).Nodup ∧
      (l.foldr (insertByDemand d) []).Pairwise (fun x y => d x ≤ d y) := by
    intro l; induction l with
    | nil => intro _; exact ⟨fun _ => by simp, by simp, by simp⟩
    | cons a l ih =>
        intro hl; rw [List.nodup_cons] at hl; obtain ⟨hm, hn, hp⟩ := ih hl.2
        have hnd : ∀ xs, a ∉ xs → xs.Nodup → (insertByDemand d a xs).Nodup := by
          intro xs; induction xs with
          | nil => intros; simp [insertByDemand]
          | cons b xs ihx =>
              intro ha hxs; rw [List.nodup_cons] at hxs; unfold insertByDemand; by_cases h : d a ≤ d b
              · simp only [h, ↓reduceIte, List.nodup_cons]; exact ⟨ha, hxs.1, hxs.2⟩
              · simp only [h, ↓reduceIte, List.nodup_cons]
                exact ⟨fun hx => ((hmem a b xs).mp hx).elim (fun e => ha (e ▸ List.mem_cons_self)) hxs.1,
                  ihx (fun hc => ha (List.mem_cons_of_mem b hc)) hxs.2⟩
        have hpw : ∀ xs, xs.Pairwise (fun x y => d x ≤ d y) →
            (insertByDemand d a xs).Pairwise (fun x y => d x ≤ d y) := by
          intro xs; induction xs with
          | nil => intros; simp [insertByDemand]
          | cons b xs ihx =>
              intro hpx; rw [List.pairwise_cons] at hpx; unfold insertByDemand; by_cases h : d a ≤ d b
              · simp only [h, ↓reduceIte, List.pairwise_cons]
                exact ⟨fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ h) (fun h1 => Rat.le_trans h (hpx.1 x h1)),
                  hpx.1, hpx.2⟩
              · simp only [h, ↓reduceIte, List.pairwise_cons]
                exact ⟨fun x hx => ((hmem a x xs).mp hx).elim (fun e => e ▸ Rat.le_of_lt (Rat.not_le.mp h)) (hpx.1 x),
                  ihx hpx.2⟩
        exact ⟨fun x => by simp [List.foldr_cons, hmem, hm],
          hnd _ (fun hc => hl.1 ((hm a).mp hc)) hn, hpw _ hp⟩
  obtain ⟨hm, hn, hp⟩ := hfold (List.finRange n) (List.nodup_finRange n)
  exact ⟨fun i => (hm i).mpr (List.mem_finRange i), hn, hp⟩

/-- State maintained by `Algorithm 1` (`Section 2.2`). -/
structure GreedyState (I : TreePackingInst) where
  -- Current selected feasible subset `S`.
  S : Fin I.n → Bool
  -- Current set `D_u` of tasks blocked by at least one undersaturated edge.
  Du : Fin I.n → Bool
  -- Current set `D_s` of tasks blocked only by mostly saturated edges.
  Ds : Fin I.n → Bool
  -- Blocking edges `B(i)` recorded when rejected task `i` was processed.
  B : Fin I.n → Fin I.m → Bool

/-- Initial empty state of `Algorithm 1`. -/
def greedyInit (I : TreePackingInst) : GreedyState I where
  S _ := false; Du _ := false; Ds _ := false; B _ _ := false

/-- Single step of `Algorithm 1` processing task `i`. -/
def greedyStep (I : TreePackingInst) (st : GreedyState I) (i : Fin I.n) : GreedyState I :=
  let viol : Fin I.m → Bool := fun e =>
    I.span i e && decide (I.cap e < I.subsetLoad st.S e + I.demand i)
  if (List.finRange I.m).any viol then
    let hasUnder := (List.finRange I.m).any
      (fun e => viol e && decide (I.subsetLoad st.S e < I.cap e / 2))
    { S := st.S, Du := fun j => if j == i then hasUnder else st.Du j
      Ds := fun j => if j == i then !hasUnder else st.Ds j
      B := fun j e => if j == i then viol e else st.B j e }
  else { S := fun j => if j == i then true else st.S j, Du := st.Du, Ds := st.Ds, B := st.B }

/-- Full execution of `Algorithm 1` over `sortByDemand I.demand`. -/
def greedyRun (I : TreePackingInst) : GreedyState I :=
  (sortByDemand I.demand).foldl (greedyStep I) (greedyInit I)

private theorem subsetLoad_insert_eq (I : TreePackingInst) (S : Fin I.n → Bool)
    {i : Fin I.n} (hnot : S i = false) (e : Fin I.m) :
    I.subsetLoad (fun j => if j == i then true else S j) e =
      I.subsetLoad S e + (if I.span i e then I.demand i else 0) := by
  unfold TreePackingInst.subsetLoad
  rw [ratListSum_split_mem (List.nodup_finRange I.n) _ (List.mem_finRange i),
    ratListSum_split_mem (List.nodup_finRange I.n)
      (fun j => if S j && I.span j e then I.demand j else 0) (List.mem_finRange i)]
  simp only [beq_self_eq_true, ↓reduceIte, Bool.true_and, hnot, Bool.false_and,
    Bool.false_eq_true, Rat.zero_add]; rw [Rat.add_comm]; congr 1
  refine ratListSum_congr fun j _ => ?_
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, beq_false_of_ne hji]

private structure GreedyInv (I : TreePackingInst) (seen : List (Fin I.n))
    (st : GreedyState I) : Prop where
  feas : I.FeasibleSubset st.S
  fresh : ∀ j, j ∉ seen → st.S j = false ∧ st.Du j = false ∧ st.Ds j = false ∧ ∀ e, st.B j e = false
  part : ∀ j ∈ seen, (st.S j = true ∧ st.Du j = false ∧ st.Ds j = false) ∨
    (st.S j = false ∧ st.Du j = true ∧ st.Ds j = false) ∨
    (st.S j = false ∧ st.Du j = false ∧ st.Ds j = true)
  B_spec : ∀ j e, st.B j e = true → I.span j e = true ∧ I.cap e < I.subsetLoad st.S e + I.demand j
  Du_spec : ∀ j, st.Du j = true → ∃ e, st.B j e = true ∧ I.subsetLoad st.S e < I.cap e / 2
  Ds_spec : ∀ j, st.Ds j = true → (∃ e, st.B j e = true) ∧
    ∀ e, st.B j e = true → I.cap e / 2 ≤ I.subsetLoad st.S e
  mono : ∀ j₁ j₂ e, st.B j₁ e = true → j₂ ∈ seen → I.demand j₁ < I.demand j₂ →
    I.span j₂ e = true → st.S j₂ = false ∧ st.B j₂ e = true

private theorem greedyInv_step (I : TreePackingInst) {seen : List (Fin I.n)} {i : Fin I.n}
    {st : GreedyState I} (hinv : GreedyInv I seen st) (hfresh : i ∉ seen)
    (hord : ∀ j ∈ seen, I.demand j ≤ I.demand i) :
    GreedyInv I (i :: seen) (greedyStep I st i) := by
  obtain ⟨hSi, hDui, hDsi, _⟩ := hinv.fresh i hfresh
  have hne_of_seen : ∀ {j}, j ∈ seen → (j == i) = false := fun {j} hm =>
    beq_false_of_ne (fun h => hfresh (h ▸ hm))
  let viol : Fin I.m → Bool := fun e =>
    I.span i e && decide (I.cap e < I.subsetLoad st.S e + I.demand i)
  unfold greedyStep; dsimp only; cases hviol : (List.finRange I.m).any viol
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hno_viol : ∀ e, I.span i e = true → I.subsetLoad st.S e + I.demand i ≤ I.cap e := fun e hs => by
      have hf : viol e = false := by
        cases hv : viol e
        · rfl
        · rw [List.any_eq_true.mpr ⟨e, List.mem_finRange e, hv⟩] at hviol; cases hviol
      simp only [viol, hs, Bool.true_and, decide_eq_false_iff_not] at hf; exact Rat.not_lt.mp hf
    have hno_prev : ∀ j e, st.B j e = true → I.span i e = false := fun j e hB => by
      cases hs : I.span i e
      · rfl
      · exfalso; have hjseen : j ∈ seen := Classical.byContradiction fun hn => by
          rw [(hinv.fresh j hn).2.2.2 e] at hB; cases hB
        exact Rat.not_le.mpr (rat_lt_of_lt_of_le (hinv.B_spec j e hB).2
          (Rat.add_le_add_left.mpr (hord j hjseen))) (hno_viol e hs)
    have hsame : ∀ j e, st.B j e = true →
        I.subsetLoad (fun k => if k == i then true else st.S k) e = I.subsetLoad st.S e := fun j e hB => by
      rw [subsetLoad_insert_eq I st.S hSi e, hno_prev j e hB]; simp [Rat.add_zero]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; rw [subsetLoad_insert_eq I st.S hSi e]; cases hs : I.span i e
      · simp [Rat.add_zero, hinv.feas e]
      · simpa using hno_viol e hs
    · intro j hj
      have hb : (j == i) = false := beq_false_of_ne (fun h => hj (h ▸ List.mem_cons_self))
      simpa [hb] using hinv.fresh j (fun h => hj (List.mem_cons_of_mem i h))
    · intro j hj; rcases List.mem_cons.mp hj with rfl | hm
      · exact Or.inl ⟨by simp, hDui, hDsi⟩
      · simpa [hne_of_seen hm] using hinv.part j hm
    · intro j e hB; rw [hsame j e hB]; exact hinv.B_spec j e hB
    · intro j hj; obtain ⟨e, hB, hl⟩ := hinv.Du_spec j hj; exact ⟨e, hB, by rwa [hsame j e hB]⟩
    · intro j hj; obtain ⟨hx, ha⟩ := hinv.Ds_spec j hj
      exact ⟨hx, fun e hB => by rw [hsame j e hB]; exact ha e hB⟩
    · intro j₁ j₂ e hB hj₂ hlt hsp; rcases List.mem_cons.mp hj₂ with rfl | hm
      · rw [hno_prev j₁ e hB] at hsp; cases hsp
      · simpa [hne_of_seen hm] using hinv.mono j₁ j₂ e hB hm hlt hsp
  · simp only [↓reduceIte]
    have hvi : ∀ e, viol e = true ↔ I.span i e = true ∧ I.cap e < I.subsetLoad st.S e + I.demand i :=
      fun e => by simp [viol]
    refine GreedyInv.mk hinv.feas ?_ ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have hb : (j == i) = false := beq_false_of_ne (fun h => hj (h ▸ List.mem_cons_self))
      simpa [hb] using hinv.fresh j (fun h => hj (List.mem_cons_of_mem i h))
    · intro j hj; rcases List.mem_cons.mp hj with rfl | hm
      · simp only [beq_self_eq_true, ↓reduceIte, hSi]
        cases (List.finRange I.m).any (fun e => viol e && decide (I.subsetLoad st.S e < I.cap e / 2))
        · exact Or.inr (Or.inr ⟨trivial, rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨trivial, rfl, rfl⟩)
      · simpa [hne_of_seen hm] using hinv.part j hm
    · intro j e hB; by_cases hji : j = i
      · subst hji; simp only [beq_self_eq_true, ↓reduceIte] at hB; exact (hvi e).mp hB
      · simp only [beq_false_of_ne hji, Bool.false_eq_true, ↓reduceIte] at hB; exact hinv.B_spec j e hB
    · intro j hj; by_cases hji : j = i
      · subst hji; simp only [beq_self_eq_true, ↓reduceIte] at hj ⊢
        rcases List.any_eq_true.mp hj with ⟨e, _, he⟩
        rw [Bool.and_eq_true, decide_eq_true_eq] at he; exact ⟨e, he.1, he.2⟩
      · simp only [beq_false_of_ne hji, Bool.false_eq_true, ↓reduceIte] at hj ⊢; exact hinv.Du_spec j hj
    · intro j hj; by_cases hji : j = i
      · subst hji; simp only [beq_self_eq_true, ↓reduceIte] at hj ⊢
        have huf : (List.finRange I.m).any
            (fun e => viol e && decide (I.subsetLoad st.S e < I.cap e / 2)) = false := by
          cases hc : (List.finRange I.m).any
            (fun e => viol e && decide (I.subsetLoad st.S e < I.cap e / 2))
          · rfl
          · rw [hc] at hj; cases hj
        refine ⟨let ⟨e, _, he⟩ := List.any_eq_true.mp hviol; ⟨e, he⟩, fun e he => ?_⟩
        have hne : (viol e && decide (I.subsetLoad st.S e < I.cap e / 2)) = false := by
          cases hc : (viol e && decide (I.subsetLoad st.S e < I.cap e / 2))
          · rfl
          · exfalso
            have ht : (List.finRange I.m).any (fun e => viol e && decide (I.subsetLoad st.S e < I.cap e / 2)) = true :=
              List.any_eq_true.mpr ⟨e, List.mem_finRange e, hc⟩
            rw [ht] at huf; cases huf
        have he' : viol e = true := he
        rw [he', Bool.true_and, decide_eq_false_iff_not] at hne; exact Rat.not_lt.mp hne
      · simp only [beq_false_of_ne hji, Bool.false_eq_true, ↓reduceIte] at hj ⊢; exact hinv.Ds_spec j hj
    · intro j₁ j₂ e hB hj₂ hlt hsp; by_cases h1 : j₁ = i
      · subst h1; rcases List.mem_cons.mp hj₂ with rfl | hm
        · exact absurd hlt Rat.lt_irrefl
        · exact absurd (hord j₂ hm) (Rat.not_le.mpr hlt)
      · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte] at hB
        rcases List.mem_cons.mp hj₂ with rfl | hm
        · simp only [hSi, beq_self_eq_true, ↓reduceIte, true_and]
          exact (hvi e).mpr ⟨hsp, rat_lt_of_lt_of_le (hinv.B_spec j₁ e hB).2
            (Rat.add_le_add_left.mpr (Rat.le_of_lt hlt))⟩
        · simpa [hne_of_seen hm] using hinv.mono j₁ j₂ e hB hm hlt hsp

/-- Summary specification of `greedyRun I`: feasibility, `(S, D_u, D_s)` partition, blocking
capacities, saturation split, and strict-demand monotonicity. -/
theorem greedyRun_spec (I : TreePackingInst) :
    let st := greedyRun I
    I.FeasibleSubset st.S ∧
    (∀ i, (st.S i = true ∧ st.Du i = false ∧ st.Ds i = false) ∨
          (st.S i = false ∧ st.Du i = true ∧ st.Ds i = false) ∨
          (st.S i = false ∧ st.Du i = false ∧ st.Ds i = true)) ∧
    (∀ i e, st.B i e = true → I.span i e = true ∧ I.cap e < I.subsetLoad st.S e + I.demand i) ∧
    (∀ i, st.Du i = true → ∃ e, st.B i e = true ∧ I.subsetLoad st.S e < I.cap e / 2) ∧
    (∀ i, st.Ds i = true → (∃ e, st.B i e = true) ∧
      ∀ e, st.B i e = true → I.cap e / 2 ≤ I.subsetLoad st.S e) ∧
    (∀ i j e, st.B i e = true → I.demand i < I.demand j → I.span j e = true →
      st.S j = false ∧ st.B j e = true) := by
  have hinit : GreedyInv I [] (greedyInit I) := by
    refine GreedyInv.mk ?_ (fun _ _ => ⟨rfl, rfl, rfl, fun _ => rfl⟩) (fun _ h => nomatch h)
      (fun _ _ h => Bool.noConfusion h) (fun _ h => Bool.noConfusion h)
      (fun _ h => Bool.noConfusion h) (fun _ _ _ h => Bool.noConfusion h)
    intro e
    have hz : I.subsetLoad (greedyInit I).S e = 0 := ratListSum_eq_zero_of_forall fun _ _ => rfl
    rw [hz]; exact I.cap_nonneg e
  have haux : ∀ (l seen : List (Fin I.n)) (st : GreedyState I),
      GreedyInv I seen st → l.Nodup → (∀ x ∈ l, x ∉ seen) →
      l.Pairwise (fun a b => I.demand a ≤ I.demand b) →
      (∀ y ∈ seen, ∀ x ∈ l, I.demand y ≤ I.demand x) →
      GreedyInv I (l.reverse ++ seen) (l.foldl (greedyStep I) st) := by
    intro l; induction l with
    | nil => intro seen st h _ _ _ _; simpa using h
    | cons a l ih =>
        intro seen st h hnd hdisj hpw hcr
        rw [List.nodup_cons] at hnd; rw [List.pairwise_cons] at hpw
        have hs := greedyInv_step I h (hdisj a List.mem_cons_self) (fun y hy => hcr y hy a List.mem_cons_self)
        simpa [List.foldl_cons, List.reverse_cons, List.append_assoc] using
          ih (a :: seen) _ hs hnd.2
            (fun x hx hm => (List.mem_cons.mp hm).elim (fun e => hnd.1 (e ▸ hx))
              (hdisj x (List.mem_cons_of_mem a hx))) hpw.2
            (fun y hy x hx => (List.mem_cons.mp hy).elim (fun e => e ▸ hpw.1 x hx)
              (fun hys => hcr y hys x (List.mem_cons_of_mem a hx)))
  obtain ⟨hmem, hnd, hpw⟩ := sortByDemand_spec I.demand
  have h := haux (sortByDemand I.demand) [] (greedyInit I) hinit hnd (fun _ _ => by simp) hpw
    (fun _ hy => nomatch hy)
  have hall : ∀ i, i ∈ (sortByDemand I.demand).reverse ++ [] := fun i => by simp [hmem i]
  exact ⟨h.feas, fun i => h.part i (hall i), h.B_spec, h.Du_spec, h.Ds_spec,
    fun i j e hB hlt hsp => h.mono i j e hB (hall j) hlt hsp⟩

/-- Every blocking edge `e ∈ B(i)` implies `0 < I.demand i`, and under `IsSingletonFeasible I`
also implies `0 < I.subsetLoad (greedyRun I).S e`. -/
theorem greedyRun_B_pos (I : TreePackingInst) {i : Fin I.n} {e : Fin I.m}
    (hB : (greedyRun I).B i e = true) :
    0 < I.demand i ∧ (I.IsSingletonFeasible → 0 < I.subsetLoad (greedyRun I).S e) := by
  obtain ⟨hfeas, _, hBspec, _, _, _⟩ := greedyRun_spec I; obtain ⟨hsp, hlt⟩ := hBspec i e hB
  constructor
  · have h2 := (Rat.add_lt_add_left (c := -I.cap e)).mpr
      (rat_lt_of_lt_of_le hlt (Rat.add_le_add_right.mpr (hfeas e)))
    rw [← Rat.add_assoc, Rat.add_comm (-I.cap e), Rat.add_neg_cancel, Rat.zero_add] at h2
    simpa [Rat.add_comm, Rat.add_neg_cancel] using h2
  · intro hsf
    have h2 := (Rat.add_lt_add_right (c := -I.demand i)).mpr (rat_lt_of_le_of_lt (hsf i e hsp) hlt)
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h2; simpa [Rat.add_neg_cancel] using h2

/-! ## Section 2: Arbitrary-Root Orientation, `K ∪ B` Path Decomposition, & `Lemma 12` -/

/-- Exact edge-path distance from vertex `v` to arbitrary root `r`. -/
def distVert {m : Nat} (T : RootedTree m) (r v : Fin (m + 1)) : Nat := maskCard (T.edgeInPath v r)

/-- Exact edge-path distance from edge `e` (including `e`) to arbitrary root `r`. -/
def distEdge {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e : Fin m) : Nat :=
  maskCard (T.edgeInEdgePath e r)

/-- `distEdge T r e` equals `distVert T r (T.farEnd r e)`. -/
theorem distEdge_eq_distVert_farEnd {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e : Fin m) :
    distEdge T r e = distVert T r (T.farEnd r e) :=
  Rat.natCast_inj.mp (by
    unfold distEdge distVert; rw [maskCard_ratCast, maskCard_ratCast]
    exact ratListSum_congr fun e' _ => by rw [T.edgeInEdgePath_eq_edgeInPath_farEnd])

/-- Path from `nearEnd T r e` to `r` removes strictly edge `e` from `P(e, r)`. -/
theorem edgeInPath_nearEnd_eq {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e e' : Fin m) :
    T.edgeInPath (T.nearEnd r e) r e' = (if e' = e then false else T.edgeInEdgePath e r e') := by
  by_cases heq : e' = e
  · subst heq; simp only [↓reduceIte]; unfold RootedTree.edgeInPath RootedTree.nearEnd
    cases T.isAnc e'.succ r
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hf : T.isAnc e'.succ (T.parent e') = false := by
        cases hc : T.isAnc e'.succ (T.parent e')
        · rfl
        · exfalso; have := T.isAnc_le hc; have := T.parent_lt e'; simp at *; omega
      rw [hf]; rfl
    · simp [T.isAnc_refl]
  · simp only [heq, ↓reduceIte]; rw [T.edgeInEdgePath_eq_edgeInPath_farEnd]
    unfold RootedTree.edgeInPath RootedTree.nearEnd RootedTree.farEnd
    cases T.isAnc e.succ r <;> simp [T.isAnc_succ_eq_parent heq]

/-- `distEdge T r e = distVert T r (T.nearEnd r e) + 1`. -/
theorem distEdge_eq_succ_nearEnd {m : Nat} (T : RootedTree m) (r : Fin (m + 1)) (e : Fin m) :
    distEdge T r e = distVert T r (T.nearEnd r e) + 1 := by
  apply Rat.natCast_inj.mp; unfold distEdge distVert
  rw [Rat.natCast_add, rat_one_cast, maskCard_ratCast, maskCard_ratCast,
    ratListSum_split_mem (List.nodup_finRange m) _ (List.mem_finRange e),
    ratListSum_split_mem (List.nodup_finRange m)
      (fun e' => if T.edgeInPath (T.nearEnd r e) r e' then (1 : Rat) else 0) (List.mem_finRange e)]
  have hs : T.edgeInEdgePath e r e = true := by simp [RootedTree.edgeInEdgePath]
  have hn : T.edgeInPath (T.nearEnd r e) r e = false := by rw [edgeInPath_nearEnd_eq]; simp
  simp only [hs, hn, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]; rw [Rat.add_comm]; congr 1
  refine ratListSum_congr fun e' _ => ?_
  by_cases h : e' = e
  · subst h; simp
  · simp [h, edgeInPath_nearEnd_eq]

/-- Strict `distEdge` decrease along `P(e₁, r)`. -/
theorem distEdge_lt_of_edgeInEdgePath {m : Nat} (T : RootedTree m) {r : Fin (m + 1)}
    {e₁ e₂ : Fin m} (h12 : T.edgeInEdgePath e₁ r e₂ = true) (hne : e₁ ≠ e₂) :
    distEdge T r e₂ < distEdge T r e₁ := by
  have hnot : T.edgeInEdgePath e₂ r e₁ = false := by
    cases hc : T.edgeInEdgePath e₂ r e₁
    · rfl
    · exact absurd (T.edgeInEdgePath_antisymm h12 hc) hne
  have hrat : ((distEdge T r e₂ + 1 : Nat) : Rat) ≤ ((distEdge T r e₁ : Nat) : Rat) := by
    unfold distEdge; rw [Rat.natCast_add, rat_one_cast, maskCard_ratCast, maskCard_ratCast,
      ratListSum_split_mem (List.nodup_finRange m)
        (fun e => if T.edgeInEdgePath e₁ r e then (1 : Rat) else 0) (List.mem_finRange e₁),
      ratListSum_split_mem (List.nodup_finRange m)
        (fun e => if T.edgeInEdgePath e₂ r e then (1 : Rat) else 0) (List.mem_finRange e₁)]
    have hs1 : T.edgeInEdgePath e₁ r e₁ = true := by simp [RootedTree.edgeInEdgePath]
    simp only [hs1, hnot, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]; rw [Rat.add_comm]
    apply Rat.add_le_add_left.mpr; refine ratListSum_le_ratListSum fun e _ => ?_
    by_cases he : e = e₁
    · subst he; simp
    · simp only [he, ↓reduceIte]; cases h2 : T.edgeInEdgePath e₂ r e
      · cases T.edgeInEdgePath e₁ r e <;> decide
      · rw [T.edgeInEdgePath_trans h12 h2]; exact Rat.le_refl
  have := Rat.natCast_le_natCast.mp hrat; omega

/-- Every non-root vertex `v ≠ r` is `farEnd T r e` for a unique edge `e`. -/
theorem exists_farEnd_eq {m : Nat} (T : RootedTree m) (r v : Fin (m + 1)) (hne : v ≠ r) :
    ∃ e : Fin m, T.farEnd r e = v := by
  cases hanc : T.isAnc v r
  · have hpos : 0 < v.val := by
      by_cases h0 : v.val = 0
      · exfalso; have hv0 : v = 0 := Fin.ext h0; rw [hv0, T.isAnc_zero_left] at hanc; cases hanc
      · omega
    let e : Fin m := ⟨v.val - 1, by have := v.isLt; omega⟩
    exact ⟨e, by unfold RootedTree.farEnd; rw [show e.succ = v from Fin.ext (by simp [e]; omega), hanc]; rfl⟩
  · induction hr : r.val using Nat.strongRecOn generalizing r with
    | ind k ih =>
        have hpos : 0 < r.val := by
          by_cases h0 : r.val = 0
          · exfalso; have hr0 : r = 0 := Fin.ext h0; rw [hr0] at hanc
            exact hne (hr0 ▸ (T.isAnc_zero_right v).mp hanc)
          · omega
        let er : Fin m := ⟨r.val - 1, by have := r.isLt; omega⟩
        have hers : er.succ = r := Fin.ext (by simp [er]; omega)
        rw [T.isAnc_ne_pos hne hpos] at hanc
        by_cases hpar : v = T.parent er
        · exact ⟨er, by unfold RootedTree.farEnd; rw [hers, T.isAnc_refl]; exact hpar.symm⟩
        · obtain ⟨e, he⟩ := ih (T.parent er).val (hr ▸ T.parent_up_lt r hpos) (T.parent er) hpar hanc rfl
          have h1 : T.isAnc e.succ (T.parent er) = true := by
            unfold RootedTree.farEnd at he; cases hc : T.isAnc e.succ (T.parent er)
            · simp only [hc, Bool.false_eq_true, ↓reduceIte] at he; subst he; rw [hanc] at hc; cases hc
            · rfl
          have h2 := T.isAnc_trans h1 (hers ▸ T.isAnc_parent er)
          refine ⟨e, ?_⟩; unfold RootedTree.farEnd at he ⊢; simp only [h1, h2, ↓reduceIte] at he ⊢; exact he

/-- Edge-chaining lemma: if `nearEnd T r e₂ = farEnd T r e₁`, then
`P(e₂, r) = {e₂} ∪ P(e₁, r)`. -/
theorem edgeInEdgePath_of_near_eq_far {m : Nat} (T : RootedTree m) {r : Fin (m + 1)}
    {e₁ e₂ : Fin m} (hlink : T.nearEnd r e₂ = T.farEnd r e₁) (e' : Fin m) :
    T.edgeInEdgePath e₂ r e' = ((e' == e₂) || T.edgeInEdgePath e₁ r e') := by
  by_cases heq : e' = e₂
  · subst heq; simp [RootedTree.edgeInEdgePath]
  · rw [beq_false_of_ne heq, Bool.false_or]
    have h1 := edgeInPath_nearEnd_eq T r e₂ e'; simp only [heq, ↓reduceIte] at h1
    rw [← h1, hlink, T.edgeInEdgePath_eq_edgeInPath_farEnd]

/-- If `e ∈ P(a, r)` and `a ≠ farEnd T r e`, then some outgoing child edge `e'` of
`farEnd T r e` lies on `P(a, r)`. -/
theorem exists_child_edge_on_path {m : Nat} (T : RootedTree m) {a r : Fin (m + 1)} {e : Fin m}
    (hp : T.edgeInPath a r e = true) (hne : a ≠ T.farEnd r e) :
    ∃ e' : Fin m, T.nearEnd r e' = T.farEnd r e ∧ T.edgeInPath a r e' = true := by
  have har : a ≠ r := fun h => by
    subst h; unfold RootedTree.edgeInPath at hp; cases T.isAnc e.succ a <;> simp at hp
  obtain ⟨ea, hea⟩ := exists_farEnd_eq T r a har
  have hea_p : T.edgeInPath a r ea = true := by
    rw [← hea, ← T.edgeInEdgePath_eq_edgeInPath_farEnd]; simp [RootedTree.edgeInEdgePath]
  have hstep : ∀ d ec, distEdge T r ec = d → T.edgeInPath a r ec = true →
      T.edgeInEdgePath ec r e = true → ec ≠ e →
      ∃ e' : Fin m, T.nearEnd r e' = T.farEnd r e ∧ T.edgeInPath a r e' = true := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
        intro ec hd hpc hce hne_ec; by_cases hlink : T.nearEnd r ec = T.farEnd r e
        · exact ⟨ec, hlink, hpc⟩
        · have hnr : T.nearEnd r ec ≠ r := fun h0 => by
            have h1 := edgeInPath_nearEnd_eq T r ec e; simp only [Ne.symm hne_ec, ↓reduceIte, hce] at h1
            rw [h0] at h1; unfold RootedTree.edgeInPath at h1; cases T.isAnc e.succ r <;> simp at h1
          obtain ⟨ep, hep⟩ := exists_farEnd_eq T r (T.nearEnd r ec) hnr
          have hch := edgeInEdgePath_of_near_eq_far T hep.symm
          have hep_in : T.edgeInEdgePath ec r ep = true := by rw [hch ep]; simp [RootedTree.edgeInEdgePath]
          have hep_ne : ec ≠ ep := fun h => by
            subst h; have h1 := edgeInPath_nearEnd_eq T r ec ec
            rw [← hep, ← T.edgeInEdgePath_eq_edgeInPath_farEnd] at h1; simp [RootedTree.edgeInEdgePath] at h1
          have hpe : T.edgeInEdgePath ep r e = true := by
            have hc := hch e; rw [hce, beq_false_of_ne (Ne.symm hne_ec), Bool.false_or] at hc; exact hc.symm
          exact ih (distEdge T r ep) (hd ▸ distEdge_lt_of_edgeInEdgePath T hep_in hep_ne) ep rfl
            (T.edgeInPath_of_edgeInEdgePath hpc hep_in) hpe (fun h => hlink (h ▸ hep.symm))
  exact hstep (distEdge T r ea) ea rfl hea_p
    (by rw [T.edgeInEdgePath_eq_edgeInPath_farEnd, hea]; exact hp) (fun h => hne (h ▸ hea.symm))

/-- Length bound for a `Nodup` subset of a list. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {A L : List α}
    (hnd : A.Nodup) (hsub : ∀ x ∈ A, x ∈ L) : A.length ≤ L.length := by
  induction A generalizing L with
  | nil => exact Nat.zero_le _
  | cons a A ih =>
      rw [List.nodup_cons] at hnd; have haL := hsub a List.mem_cons_self
      have hlen : (L.erase a).length + 1 = L.length := by
        rw [List.length_erase_of_mem haL]; have := List.length_pos_of_mem haL; omega
      have hih := ih hnd.2 fun x hx =>
        (List.mem_erase_of_ne (a := x) (b := a) (fun h => hnd.1 (h ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons]; omega

/-- Double-counting unit cover weight: assigns `1 / L.count x` to each `x ∈ chosen`. -/
def unitCoverWeight {α : Type} [DecidableEq α] (L chosen : List α) (x : α) : Rat :=
  if x ∈ chosen then (1 : Rat) / ((L.count x : Nat) : Rat) else 0

private theorem ratListSum_eq_count_mul {α : Type} [DecidableEq α] (L : List α) (a : α) (c : Rat) :
    ratListSum L (fun x => if x = a then c else 0) = ((L.count a : Nat) : Rat) * c := by
  induction L with
  | nil => simp
  | cons b L ih =>
      rw [ratListSum_cons, ih, List.count_cons]; by_cases hba : b = a
      · subst hba; simp only [beq_self_eq_true, ↓reduceIte, Rat.natCast_add, rat_one_cast,
          Rat.add_mul, Rat.one_mul, Rat.add_comm]
      · simp [hba, beq_false_of_ne hba, Rat.zero_add]

/-- Total sum of `unitCoverWeight L chosen` over `L` is at most `chosen.length`. -/
theorem ratListSum_unitCoverWeight_le {α : Type} [DecidableEq α] (L chosen : List α) :
    ratListSum L (unitCoverWeight L chosen) ≤ (chosen.length : Rat) := by
  induction chosen with
  | nil => rw [ratListSum_eq_zero_of_forall fun _ _ => by simp [unitCoverWeight]]; exact Rat.le_refl
  | cons a rest ih =>
      have hpt : ratListSum L (unitCoverWeight L (a :: rest)) ≤
          ratListSum L (fun x => if x = a then (1 : Rat) / ((L.count a : Nat) : Rat) else 0) +
          ratListSum L (unitCoverWeight L rest) := by
        rw [← ratListSum_add]; refine ratListSum_le_ratListSum fun x _ => ?_
        unfold unitCoverWeight; by_cases hxa : x = a
        · subst hxa; simp only [List.mem_cons_self, ↓reduceIte]
          by_cases hr : x ∈ rest
          · simp only [hr, ↓reduceIte]
            simpa [Rat.add_zero] using Rat.add_le_add_left.mpr
              (rat_div_nonneg (a := (1 : Rat)) (b := ((L.count x : Nat) : Rat))
                (by decide) Rat.natCast_nonneg)
          · simp [hr, Rat.add_zero]
        · simp [hxa, Rat.zero_add]
      have h1 : ratListSum L (fun x => if x = a then (1 : Rat) / ((L.count a : Nat) : Rat) else 0) ≤ 1 := by
        rw [ratListSum_eq_count_mul]; by_cases hc : L.count a = 0
        · simp only [hc, rat_zero_cast, Rat.zero_mul]; decide
        · have hne : ((L.count a : Nat) : Rat) ≠ 0 := fun h => hc (Rat.natCast_eq_zero_iff.mp h)
          rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hne]; exact Rat.le_refl
      have htot := Rat.le_trans hpt (rat_add_le_add h1 ih)
      simp only [List.length_cons, Rat.natCast_add, rat_one_cast]; rwa [Rat.add_comm] at htot

/-- Any chosen member `a ∈ L` satisfying `p a = true` gives gated sum at least `1`. -/
theorem one_le_ratListSum_unitCoverWeight {α : Type} [DecidableEq α] {L chosen : List α}
    {p : α → Bool} {a : α} (hch : a ∈ chosen) (haL : a ∈ L) (hp : p a = true) :
    1 ≤ ratListSum L (fun x => if p x then unitCoverWeight L chosen x else 0) := by
  have h1 : ratListSum L (fun x => if x = a then (1 : Rat) / ((L.count a : Nat) : Rat) else 0) ≤
      ratListSum L (fun x => if p x then unitCoverWeight L chosen x else 0) := by
    refine ratListSum_le_ratListSum fun x _ => ?_
    by_cases hxa : x = a
    · subst hxa; simp [hp, unitCoverWeight, hch]
    · simp only [hxa, ↓reduceIte]; cases p x
      · exact Rat.le_refl
      · simp only [↓reduceIte]; unfold unitCoverWeight; split
        · exact rat_div_nonneg (a := (1 : Rat)) (b := ((L.count x : Nat) : Rat)) (by decide) Rat.natCast_nonneg
        · exact Rat.le_refl
  rw [ratListSum_eq_count_mul] at h1
  have hne : ((L.count a : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (List.count_pos_iff.mpr haL))
  rwa [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hne] at h1

/-- Edge membership in the subtree `T'` spanned by `S`. -/
def inActiveTree (I : TreePackingInst) (S : Fin I.n → Bool) (e : Fin I.m) : Bool :=
  (List.finRange I.n).any (fun i => S i && I.span i e)

/-- Vertex membership in `T'` (always includes `r`). -/
def inActiveVert (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (v : Fin (I.m + 1)) : Bool :=
  (v == r) || (List.finRange I.m).any (fun e => inActiveTree I S e && (I.tree.farEnd r e == v))

/-- Outgoing edges of `v` in `T'` directed away from `r`. -/
def activeOutEdges (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (v : Fin (I.m + 1)) : List (Fin I.m) :=
  (List.finRange I.m).filter (fun e => inActiveTree I S e && (I.tree.nearEnd r e == v))

/-- Non-root terminal vertices `K` of tasks in `S`. -/
def isActiveTerm (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (v : Fin (I.m + 1)) : Bool :=
  !(v == r) && (List.finRange I.n).any (fun i => S i && (I.terminals i).any (fun a => a == v))

/-- Non-root branching vertices `B` (`deg_out ≥ 2`) in `T'`. -/
def isActiveBranch (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (v : Fin (I.m + 1)) : Bool :=
  !(v == r) && decide (2 ≤ (activeOutEdges I r S v).length)

/-- Special path-bottom vertices `K ∪ B` of `T'`. -/
def isSpecialBottom (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (v : Fin (I.m + 1)) : Bool :=
  isActiveTerm I r S v || isActiveBranch I r S v

private theorem inActiveVert_of_outEdge (I : TreePackingInst) {r : Fin (I.m + 1)}
    (hint : I.IsIntersectingAt r) (S : Fin I.n → Bool) {v : Fin (I.m + 1)} {e : Fin I.m}
    (hm : e ∈ activeOutEdges I r S v) : inActiveVert I r S v = true := by
  rw [activeOutEdges, List.mem_filter, Bool.and_eq_true] at hm
  unfold inActiveVert; rw [Bool.or_eq_true]; by_cases hvr : v = r
  · left; simp [hvr]
  · right; obtain ⟨ep, hep⟩ := exists_farEnd_eq I.tree r v hvr
    have hep_in : I.tree.edgeInEdgePath e r ep = true := by
      rw [edgeInEdgePath_of_near_eq_far I.tree ((eq_of_beq hm.2.2).trans hep.symm)]; simp [RootedTree.edgeInEdgePath]
    rcases List.any_eq_true.mp hm.2.1 with ⟨i, _, hi⟩; rw [Bool.and_eq_true] at hi
    have hinp : inActiveTree I S ep = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, by
      rw [Bool.and_eq_true]; exact ⟨hi.1, I.tree.edgeInSubtree_of_edgeInEdgePath hi.2 (hint i) hep_in⟩⟩
    exact List.any_eq_true.mpr ⟨ep, List.mem_finRange ep, by simp [hinp, hep]⟩

/-- Every non-root leaf of `T'` is a terminal of some task in `S`. -/
theorem activeLeaf_is_term (I : TreePackingInst) {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r)
    (S : Fin I.n → Bool) {v : Fin (I.m + 1)} (hne : v ≠ r)
    (hv : inActiveVert I r S v = true) (hdeg : (activeOutEdges I r S v).length = 0) :
    isActiveTerm I r S v = true := by
  unfold inActiveVert at hv; rw [beq_false_of_ne hne, Bool.false_or] at hv
  rcases List.any_eq_true.mp hv with ⟨e, _, he⟩; rw [Bool.and_eq_true] at he
  have hfar := eq_of_beq he.2
  rcases List.any_eq_true.mp he.1 with ⟨i, _, hi⟩; rw [Bool.and_eq_true] at hi
  obtain ⟨a, ha, hpath⟩ := (I.tree.edgeInSubtree_iff_of_vert (hint i) e).mp hi.2
  by_cases hav : a = v
  · subst hav; unfold isActiveTerm; rw [beq_false_of_ne hne]; simp only [Bool.not_false, Bool.true_and]
    exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by
      rw [Bool.and_eq_true]; exact ⟨hi.1, List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩⟩
  · exfalso; obtain ⟨e', hnear, hpath'⟩ := exists_child_edge_on_path I.tree hpath (hfar.symm ▸ hav)
    have hsp' : I.span i e' = true := (I.tree.edgeInSubtree_iff_of_vert (hint i) e').mpr ⟨a, ha, hpath'⟩
    have hin' : inActiveTree I S e' = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hi.1, hsp']⟩
    have hmem : e' ∈ activeOutEdges I r S v :=
      List.mem_filter.mpr ⟨List.mem_finRange e', by simp [hin', hnear, hfar]⟩
    have := List.length_pos_of_mem hmem; omega

private theorem ratListSum_edge_map_eq {m : Nat} (p : Fin m → Bool) (f : Fin m → Fin (m + 1)) :
    ratListSum (List.finRange (m + 1)) (fun v => ratListSum (List.finRange m)
      (fun e => if p e && (f e == v) then (1 : Rat) else 0)) =
    ratListSum (List.finRange m) (fun e => if p e then (1 : Rat) else 0) := by
  rw [ratListSum_swap]; refine ratListSum_congr fun e _ => ?_
  cases p e
  · exact ratListSum_eq_zero_of_forall fun _ _ => by simp
  · rw [ratListSum_eq_single (List.nodup_finRange _) (List.mem_finRange (f e))]
    · simp
    · intro v _ hne; simp [beq_false_of_ne (Ne.symm hne)]

/-- Bound `|K ∪ B| ≤ 2 * I.k * |S|`. -/
theorem maskCard_isSpecialBottom_le (I : TreePackingInst) {r : Fin (I.m + 1)}
    (hint : I.IsIntersectingAt r) (S : Fin I.n → Bool) :
    maskCard (isSpecialBottom I r S) ≤ 2 * I.k * maskCard S := by
  have hK : maskCard (isActiveTerm I r S) ≤ I.k * maskCard S := by
    let L := ((List.finRange I.n).filter S).flatMap I.terminals
    have hsub : ∀ v ∈ (List.finRange (I.m + 1)).filter (isActiveTerm I r S), v ∈ L := fun v hv => by
      have ht := (List.mem_filter.mp hv).2; unfold isActiveTerm at ht
      rw [Bool.and_eq_true, List.any_eq_true] at ht
      rcases ht.2 with ⟨i, _, hi⟩; rw [Bool.and_eq_true, List.any_eq_true] at hi
      rcases hi.2 with ⟨a, ha, hav⟩; rw [← eq_of_beq hav]
      exact List.mem_flatMap.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, hi.1⟩, ha⟩
    have h1 := nodup_length_le_of_subset ((List.nodup_finRange _).filter _) hsub
    have hflat : ∀ xs : List (Fin I.n), (xs.flatMap I.terminals).length ≤ xs.length * I.k := by
      intro xs; induction xs with
      | nil => simp
      | cons a xs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * I.k) I.k]
          exact Nat.add_le_add (I.terminals_le_k a) ih
    have h2 := hflat ((List.finRange I.n).filter S)
    unfold maskCard; rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
    rw [Nat.mul_comm] at h2; exact Nat.le_trans h1 h2
  have hB : maskCard (isActiveBranch I r S) ≤ maskCard (isActiveTerm I r S) := by
    have hdeg : ratListSum (List.finRange (I.m + 1)) (fun v => ((activeOutEdges I r S v).length : Rat)) =
        ratListSum (List.finRange I.m) (fun e => if inActiveTree I S e then (1 : Rat) else 0) := by
      rw [← ratListSum_edge_map_eq (inActiveTree I S) (I.tree.nearEnd r)]
      exact ratListSum_congr fun v _ => by
        unfold activeOutEdges; rw [← List.countP_eq_length_filter, ← ratListSum_countP]
    have hvert : ratListSum (List.finRange (I.m + 1))
        (fun v => if !(v == r) && inActiveVert I r S v then (1 : Rat) else 0) =
        ratListSum (List.finRange I.m) (fun e => if inActiveTree I S e then (1 : Rat) else 0) := by
      rw [← ratListSum_edge_map_eq (inActiveTree I S) (I.tree.farEnd r)]
      refine ratListSum_congr fun v _ => ?_; by_cases hvr : v = r
      · rw [hvr]; simp only [beq_self_eq_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        symm; exact ratListSum_eq_zero_of_forall fun e _ => by simp [beq_false_of_ne (I.tree.farEnd_ne_root r e)]
      · obtain ⟨e₀, he₀⟩ := exists_farEnd_eq I.tree r v hvr
        have huniq : ∀ e, I.tree.farEnd r e = v ↔ e = e₀ := fun e =>
          ⟨fun h => I.tree.farEnd_inj r (h.trans he₀.symm), fun h => h ▸ he₀⟩
        rw [ratListSum_eq_single (List.nodup_finRange I.m) (List.mem_finRange e₀)]
        · simp only [beq_false_of_ne hvr, Bool.not_false, Bool.true_and, he₀, beq_self_eq_true, Bool.and_true]
          unfold inActiveVert; rw [beq_false_of_ne hvr, Bool.false_or]
          cases hin : inActiveTree I S e₀
          · have hn : (List.finRange I.m).any (fun e => inActiveTree I S e && (I.tree.farEnd r e == v)) = false := by
              cases ha : (List.finRange I.m).any (fun e => inActiveTree I S e && (I.tree.farEnd r e == v))
              · rfl
              · rcases List.any_eq_true.mp ha with ⟨e, _, he⟩; rw [Bool.and_eq_true] at he
                have := (huniq e).mp (eq_of_beq he.2); subst this; rw [hin] at he; cases he.1
            simp [hn]
          · have hs : (List.finRange I.m).any (fun e => inActiveTree I S e && (I.tree.farEnd r e == v)) = true :=
              List.any_eq_true.mpr ⟨e₀, List.mem_finRange e₀, by simp [hin, he₀]⟩
            simp [hs]
        · intro e _ hne; simp [beq_false_of_ne (fun h => hne ((huniq e).mp h))]
    have hpt : ratListSum (List.finRange (I.m + 1)) (fun v =>
        (if isActiveBranch I r S v then (1 : Rat) else 0) +
        (if !(v == r) && inActiveVert I r S v then (1 : Rat) else 0)) ≤
      ratListSum (List.finRange (I.m + 1)) (fun v =>
        ((activeOutEdges I r S v).length : Rat) + (if isActiveTerm I r S v then (1 : Rat) else 0)) := by
      refine ratListSum_le_ratListSum fun v _ => ?_
      have hnat : (if isActiveBranch I r S v then 1 else 0) +
          (if !(v == r) && inActiveVert I r S v then 1 else 0) ≤
          (activeOutEdges I r S v).length + (if isActiveTerm I r S v then 1 else 0) := by
        by_cases hvr : v = r
        · rw [hvr]; simp [isActiveBranch]
        · have hbr := beq_false_of_ne hvr; cases hv : inActiveVert I r S v
          · have hd0 : (activeOutEdges I r S v).length = 0 := by
              cases hl : (activeOutEdges I r S v).length
              · rfl
              · exfalso
                obtain ⟨e, he⟩ := List.exists_mem_of_length_pos
                  (by omega : 0 < (activeOutEdges I r S v).length)
                rw [inActiveVert_of_outEdge I hint S he] at hv; cases hv
            simp [isActiveBranch, hd0, hbr]
          · match hd : (activeOutEdges I r S v).length with
            | 0 => have ht := activeLeaf_is_term I hint S hvr hv hd; simp [isActiveBranch, hd, ht, hbr]
            | 1 => simp [isActiveBranch, hd, hbr]
            | d + 2 => simp [isActiveBranch, hd, hbr]; omega
      have hrc := Rat.natCast_le_natCast.mpr hnat
      simp only [Rat.natCast_add] at hrc
      have hcast : ∀ b : Bool, ((if b then (1 : Nat) else 0 : Nat) : Rat) = if b then (1 : Rat) else 0 := by
        intro b; cases b <;> rfl
      simpa only [hcast] using hrc
    rw [ratListSum_add, ratListSum_add, hdeg, hvert] at hpt
    have hsub := (Rat.add_le_add_right (c := -ratListSum (List.finRange I.m)
      (fun e => if inActiveTree I S e then (1 : Rat) else 0))).mpr hpt
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, Rat.add_comm (ratListSum (List.finRange I.m) _),
      Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← maskCard_ratCast, ← maskCard_ratCast] at hsub
    exact Rat.natCast_le_natCast.mp hsub
  have hu : maskCard (isSpecialBottom I r S) ≤
      maskCard (isActiveTerm I r S) + maskCard (isActiveBranch I r S) := by
    apply Rat.natCast_le_natCast.mp
    rw [Rat.natCast_add, maskCard_ratCast, maskCard_ratCast, maskCard_ratCast, ← ratListSum_add]
    refine ratListSum_le_ratListSum fun v _ => ?_
    unfold isSpecialBottom; cases isActiveTerm I r S v <;> cases isActiveBranch I r S v
    · simp only [Bool.or_false, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
    · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]; exact Rat.le_refl
    · simp only [Bool.true_or, Bool.false_eq_true, ↓reduceIte, Rat.add_zero]; exact Rat.le_refl
    · simp only [Bool.true_or, ↓reduceIte]; rw [rat_one_add_one]; exact (by decide : (1 : Rat) ≤ 2)
  rw [Nat.mul_assoc]; omega

/-- Walk downward from edge `e ∈ T'` along unique outgoing edges to a vertex in `K ∪ B`. -/
def pathBottomAux (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (e : Fin I.m) (fuel : Nat) : Fin (I.m + 1) :=
  let v := I.tree.farEnd r e
  if isSpecialBottom I r S v then v
  else match fuel, activeOutEdges I r S v with
    | fuel' + 1, [eNext] => pathBottomAux I r S eNext fuel'
    | _, _ => v

/-- Canonical path-bottom vertex `v_bot(e) ∈ K ∪ B` for any edge `e ∈ T'`. -/
def pathBottom (I : TreePackingInst) (r : Fin (I.m + 1)) (S : Fin I.n → Bool)
    (e : Fin I.m) : Fin (I.m + 1) :=
  pathBottomAux I r S e (I.m - distEdge I.tree r e)

/-- Core properties of `pathBottom`: `v_bot(e) ∈ K ∪ B`, `e ∈ P(v_bot(e), r)`, and constant
load along the path to `v_bot(e)`. -/
theorem pathBottom_spec (I : TreePackingInst) {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r)
    (S : Fin I.n → Bool) {e : Fin I.m} (he : inActiveTree I S e = true) :
    isSpecialBottom I r S (pathBottom I r S e) = true ∧
    I.tree.edgeInPath (pathBottom I r S e) r e = true ∧
    (∃ eBot : Fin I.m, I.tree.farEnd r eBot = pathBottom I r S e ∧
      I.subsetLoad S e = I.subsetLoad S eBot) := by
  have hdm : ∀ x, distEdge I.tree r x ≤ I.m := fun x => by
    unfold distEdge maskCard
    simpa [List.length_finRange] using List.countP_le_length (p := I.tree.edgeInEdgePath x r) (l := List.finRange I.m)
  have huniq_out : ∀ {x}, inActiveTree I S x = true → isSpecialBottom I r S (I.tree.farEnd r x) = false →
      ∃ y, activeOutEdges I r S (I.tree.farEnd r x) = [y] := fun {x} hin hsp => by
    have hv : inActiveVert I r S (I.tree.farEnd r x) = true := by
      unfold inActiveVert; rw [Bool.or_eq_true]; right
      exact List.any_eq_true.mpr ⟨x, List.mem_finRange x, by simp [hin]⟩
    match hout : activeOutEdges I r S (I.tree.farEnd r x) with
    | [] =>
        exfalso; have ht := activeLeaf_is_term I hint S (I.tree.farEnd_ne_root r x) hv (by simp [hout])
        unfold isSpecialBottom at hsp; rw [ht] at hsp; cases hsp
    | [y] => exact ⟨y, rfl⟩
    | _ :: _ :: _ =>
        exfalso; have hb : isActiveBranch I r S (I.tree.farEnd r x) = true := by
          simp [isActiveBranch, beq_false_of_ne (I.tree.farEnd_ne_root r x), hout]
        unfold isSpecialBottom at hsp; rw [hb, Bool.or_true] at hsp; cases hsp
  have haux : ∀ fuel x, I.m - distEdge I.tree r x ≤ fuel → inActiveTree I S x = true →
      isSpecialBottom I r S (pathBottomAux I r S x fuel) = true ∧
      I.tree.edgeInPath (pathBottomAux I r S x fuel) r x = true ∧
      (∃ eBot : Fin I.m, I.tree.farEnd r eBot = pathBottomAux I r S x fuel ∧
        I.subsetLoad S x = I.subsetLoad S eBot) := by
    intro fuel; induction fuel with
    | zero =>
        intro x hle hin; unfold pathBottomAux; dsimp only
        cases hsp : isSpecialBottom I r S (I.tree.farEnd r x)
        · exfalso; obtain ⟨y, hout⟩ := huniq_out hin hsp
          have hm : y ∈ activeOutEdges I r S (I.tree.farEnd r x) := by rw [hout]; simp
          rw [activeOutEdges, List.mem_filter, Bool.and_eq_true] at hm
          have hd1 := distEdge_eq_succ_nearEnd I.tree r y
          rw [eq_of_beq hm.2.2, ← distEdge_eq_distVert_farEnd] at hd1
          have := hdm x; have := hdm y; omega
        · simp only [↓reduceIte]; exact ⟨hsp, by
            rw [← I.tree.edgeInEdgePath_eq_edgeInPath_farEnd]; simp [RootedTree.edgeInEdgePath], x, rfl, rfl⟩
    | succ fuel ih =>
        intro x hle hin; unfold pathBottomAux; dsimp only
        cases hsp : isSpecialBottom I r S (I.tree.farEnd r x)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨y, hout⟩ := huniq_out hin hsp; rw [hout]
          have hm : y ∈ activeOutEdges I r S (I.tree.farEnd r x) := by rw [hout]; simp
          rw [activeOutEdges, List.mem_filter, Bool.and_eq_true] at hm; have hlink := eq_of_beq hm.2.2
          have hspanEq : ∀ i, S i = true → I.span i x = I.span i y := fun i hSi =>
            Bool.eq_iff_iff.mpr ⟨fun hx => by
              obtain ⟨a, ha, hpath⟩ := (I.tree.edgeInSubtree_iff_of_vert (hint i) x).mp hx
              have hav : a ≠ I.tree.farEnd r x := fun heq => by
                have ht : isActiveTerm I r S (I.tree.farEnd r x) = true := by
                  unfold isActiveTerm; rw [beq_false_of_ne (I.tree.farEnd_ne_root r x)]
                  simp only [Bool.not_false, Bool.true_and]
                  exact List.any_eq_true.mpr ⟨i, List.mem_finRange i, by
                    rw [Bool.and_eq_true]; exact ⟨hSi, List.any_eq_true.mpr ⟨a, ha, by simp [heq]⟩⟩⟩
                unfold isSpecialBottom at hsp; rw [ht] at hsp; cases hsp
              obtain ⟨e', hnear', hpath'⟩ := exists_child_edge_on_path I.tree hpath hav
              have hsp' : I.span i e' = true := (I.tree.edgeInSubtree_iff_of_vert (hint i) e').mpr ⟨a, ha, hpath'⟩
              have hin' : inActiveTree I S e' = true :=
                List.any_eq_true.mpr ⟨i, List.mem_finRange i, by simp [hSi, hsp']⟩
              have hm' : e' ∈ activeOutEdges I r S (I.tree.farEnd r x) :=
                List.mem_filter.mpr ⟨List.mem_finRange e', by simp [hin', hnear']⟩
              rw [hout, List.mem_singleton] at hm'; rwa [← hm'],
            fun hy => I.tree.edgeInSubtree_of_edgeInEdgePath hy (hint i)
              (by rw [edgeInEdgePath_of_near_eq_far I.tree hlink]; simp [RootedTree.edgeInEdgePath])⟩
          have hd1 := distEdge_eq_succ_nearEnd I.tree r y
          rw [hlink, ← distEdge_eq_distVert_farEnd] at hd1; have := hdm y
          obtain ⟨hb, hp, eBot, hfar, hld⟩ := ih y (by omega) hm.2.1
          refine ⟨hb, I.tree.edgeInPath_of_edgeInEdgePath hp
            (by rw [edgeInEdgePath_of_near_eq_far I.tree hlink]; simp [RootedTree.edgeInEdgePath]),
            eBot, hfar, ?_⟩
          rw [← hld]; exact ratListSum_congr fun i _ => by cases hSi : S i <;> simp [hspanEq, hSi]
        · simp only [↓reduceIte]; exact ⟨hsp, by
            rw [← I.tree.edgeInEdgePath_eq_edgeInPath_farEnd]; simp [RootedTree.edgeInEdgePath], x, rfl, rfl⟩
  exact haux (I.m - distEdge I.tree r e) e (Nat.le_refl _) he

private theorem rat_lt_of_half_lt {a c d : Rat} (h1 : a < c / 2) (h2 : c < a + d) : a < d := by
  have hm := Rat.mul_lt_mul_of_pos_right h1 rat_two_pos
  rw [Rat.div_mul_cancel rat_two_ne_zero, ← rat_one_add_one, Rat.mul_add, Rat.mul_one] at hm
  have h3 := (Rat.add_lt_add_left (c := -a)).mpr (rat_lt_trans hm h2)
  rw [← Rat.add_assoc, Rat.add_comm (-a) a, Rat.add_neg_cancel, Rat.zero_add,
    ← Rat.add_assoc, Rat.add_comm (-a) a, Rat.add_neg_cancel, Rat.zero_add] at h3
  exact h3

/-- **Lemma 12 (`Section 2.4` & `Appendix B`):** On an intersecting, singleton-feasible instance,
there exists a list of at most `2 * I.k * |S|` valid blocking-set triples covering `D_u`. -/
theorem lemma12_blocking_cover (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r) :
    let st := greedyRun I
    ∃ chosen : List (Fin I.n × Fin (I.m + 1) × Fin (I.m + 1)),
      chosen.length ≤ 2 * I.k * maskCard st.S ∧
      (∀ t ∈ chosen, t ∈ I.validBlockingTriples) ∧
      (∀ j, st.Du j = true → ∃ t ∈ chosen, I.inBlockingSet t.1 t.2.1 t.2.2 j = true) := by
  intro st; obtain ⟨_, _, hBspec, hDu, _, _⟩ := greedyRun_spec I
  have hinT' : ∀ {j e}, st.B j e = true → inActiveTree I st.S e = true := fun {j e} hB => by
    have hpos := (greedyRun_B_pos I hB).2 hsf; cases hall : inActiveTree I st.S e
    · exfalso
      have hz : I.subsetLoad st.S e = 0 := ratListSum_eq_zero_of_forall fun i _ => by
        cases hc : st.S i && I.span i e
        · simp
        · exfalso
          have ht : inActiveTree I st.S e = true := List.any_eq_true.mpr ⟨i, List.mem_finRange i, hc⟩
          rw [ht] at hall; cases hall
      rw [hz] at hpos; exact Rat.lt_irrefl hpos
    · rfl
  let underEdge : Fin I.n → Option (Fin I.m) := fun j =>
    (List.finRange I.m).find? (fun e => st.B j e && decide (I.subsetLoad st.S e < I.cap e / 2))
  have hunder : ∀ j, st.Du j = true →
      ∃ e, underEdge j = some e ∧ st.B j e = true ∧ I.subsetLoad st.S e < I.cap e / 2 := fun j hj => by
    obtain ⟨e₀, hB0, hlt0⟩ := hDu j hj; cases hf : underEdge j with
    | none =>
        exfalso
        have h1 : (st.B j e₀ && decide (I.subsetLoad st.S e₀ < I.cap e₀ / 2)) = true := by
          rw [Bool.and_eq_true]; exact ⟨hB0, decide_eq_true hlt0⟩
        exact (List.find?_eq_none.mp hf) e₀ (List.mem_finRange e₀) h1
    | some e =>
        have hp := List.find?_some hf; rw [Bool.and_eq_true, decide_eq_true_eq] at hp
        exact ⟨e, rfl, hp.1, hp.2⟩
  let bucket (v : Fin (I.m + 1)) := (List.finRange I.n).filter fun j =>
    st.Du j && match underEdge j with | some e => pathBottom I r st.S e == v | none => false
  let pickTriple (v : Fin (I.m + 1)) : Option (Fin I.n × Fin (I.m + 1) × Fin (I.m + 1)) :=
    match argOptBy (fun x y => decide (I.demand x ≤ I.demand y)) (bucket v) with
    | none => none
    | some iP => match underEdge iP with
      | none => none
      | some eP => match (I.terminals iP).find? (fun a => I.tree.edgeInPath a r eP) with
        | none => none
        | some aP => some (iP, r, aP)
  let specials := (List.finRange (I.m + 1)).filter (isSpecialBottom I r st.S)
  let chosen := specials.filterMap pickTriple
  refine ⟨chosen, ?_, ?_, ?_⟩
  · have h1 := List.length_filterMap_le pickTriple specials
    have h2 : specials.length = maskCard (isSpecialBottom I r st.S) := by
      unfold specials maskCard; rw [List.countP_eq_length_filter]
    rw [h2] at h1; exact Nat.le_trans h1 (maskCard_isSpecialBottom_le I hint st.S)
  · intro t ht; rcases List.mem_filterMap.mp ht with ⟨v, _, htv⟩; unfold pickTriple at htv
    cases hm : argOptBy (fun x y => decide (I.demand x ≤ I.demand y)) (bucket v) with
    | none => simp [hm] at htv
    | some iP =>
        simp only [hm] at htv; cases he : underEdge iP with
        | none => simp [he] at htv
        | some eP =>
            simp only [he] at htv; cases ha : (I.terminals iP).find? (fun a => I.tree.edgeInPath a r eP) with
            | none => simp [ha] at htv
            | some aP =>
                simp only [ha, Option.some.injEq] at htv; subst htv
                exact (I.mem_validBlockingTriples _).mpr ⟨hint _, List.mem_of_find?_eq_some ha⟩
  · intro j hj; obtain ⟨ej, hej_eq, hBj, hunderj⟩ := hunder j hj
    have hinj := hinT' hBj; let v := pathBottom I r st.S ej
    have hv_mem : v ∈ specials := List.mem_filter.mpr ⟨List.mem_finRange v, (pathBottom_spec I hint st.S hinj).1⟩
    have hj_mem : j ∈ bucket v := List.mem_filter.mpr ⟨List.mem_finRange j, by simp [hj, hej_eq, v]⟩
    obtain ⟨iP, hiP_eq, hiP_mem, hiP_min⟩ := argMinRat_spec I.demand hj_mem
    have hiP_f := (List.mem_filter.mp hiP_mem).2; rw [Bool.and_eq_true] at hiP_f
    obtain ⟨eP, heP_eq, hBP, hunderP⟩ := hunder iP hiP_f.1
    have heP_bot : pathBottom I r st.S eP = v := by have h2 := hiP_f.2; rw [heP_eq] at h2; exact eq_of_beq h2
    have hinP := hinT' hBP
    obtain ⟨a0, ha0, hpath0⟩ := (I.tree.edgeInSubtree_iff_of_vert (hint iP) eP).mp (hBspec iP eP hBP).1
    cases hfindA : (I.terminals iP).find? (fun a => I.tree.edgeInPath a r eP) with
    | none => exfalso; have hf := (List.find?_eq_none.mp hfindA) a0 ha0; rw [hpath0] at hf; exact hf rfl
    | some aP =>
        have haP_path : I.tree.edgeInPath aP r eP = true := by simpa using List.find?_some hfindA
        have ht_mem : (iP, r, aP) ∈ chosen := List.mem_filterMap.mpr
          ⟨v, hv_mem, by unfold pickTriple; simp [hiP_eq, heP_eq, hfindA]⟩
        refine ⟨(iP, r, aP), ht_mem, ?_⟩; by_cases hjiP : j = iP
        · subst hjiP; simp [TreePackingInst.inBlockingSet]
        · unfold TreePackingInst.inBlockingSet
          simp only [hjiP, decide_false, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
            List.any_eq_true, List.mem_finRange, true_and]
          refine ⟨⟨hint j, hiP_min j hj_mem⟩, ?_⟩
          obtain ⟨_, hpj_v, eb1, hfar1, hld1⟩ := pathBottom_spec I hint st.S hinj
          obtain ⟨_, hpP_v, eb2, hfar2, hld2⟩ := pathBottom_spec I hint st.S hinP
          have hDelta : I.subsetLoad st.S ej = I.subsetLoad st.S eP := by
            rw [hld1, hld2, I.tree.farEnd_inj r (hfar1.trans (heP_bot.symm.trans hfar2.symm))]
          have hcap_j := (hBspec j ej hBj).2; have hcap_P := (hBspec iP eP hBP).2
          have hd_j := rat_lt_of_half_lt hunderj hcap_j; have hd_P := rat_lt_of_half_lt hunderP hcap_P
          rw [heP_bot] at hpP_v
          rcases I.tree.edgeInPath_pair_ordered hpj_v hpP_v with hord1 | hord2
          · refine ⟨eP, ⟨haP_path, I.tree.edgeInSubtree_of_edgeInEdgePath (hBspec j ej hBj).1 (hint j) hord1⟩, ?_⟩
            have hs := rat_add_lt_add_of_lt_of_le (hDelta ▸ hd_j) (Rat.le_refl (a := I.demand iP))
            rw [Rat.add_comm (I.demand j)] at hs; exact rat_lt_trans hcap_P hs
          · refine ⟨ej, ⟨I.tree.edgeInPath_of_edgeInEdgePath haP_path hord2, (hBspec j ej hBj).1⟩, ?_⟩
            exact rat_lt_trans hcap_j (rat_add_lt_add_of_lt_of_le (hDelta.symm ▸ hd_P) (Rat.le_refl (a := I.demand j)))

/-! ## Section 3: Minimal Hitting Set `F`, `Lemmas 13-15`, & Intersecting `Theorems 4, 7, 20` -/

/-- Set `F'` of edges at least half-saturated by greedy solution `S`. -/
def halfSatEdges (I : TreePackingInst) (st : GreedyState I) (e : Fin I.m) : Bool :=
  decide (I.cap e / 2 ≤ I.subsetLoad st.S e)

/-- Boolean check that `F` hits every nonempty `P(a, r) ∩ B(i) ∩ F'` for `i ∈ D_s`. -/
def hitsDsBool (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I)
    (F : Fin I.m → Bool) : Bool :=
  (List.finRange I.n).all fun i => !st.Ds i || (I.terminals i).all fun a =>
    !((List.finRange I.m).any fun e => halfSatEdges I st e && st.B i e && I.tree.edgeInPath a r e) ||
    ((List.finRange I.m).any fun e => F e && st.B i e && I.tree.edgeInPath a r e)

/-- Computable minimal hitting subset `F ⊆ F'` obtained by pruning redundant edges. -/
def minimalF (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I) : Fin I.m → Bool :=
  (List.finRange I.m).foldl (fun F e =>
    let F' := fun x => if x == e then false else F x
    if hitsDsBool I r st F' then F' else F) (halfSatEdges I st)

/-- Criticality predicate: `e ∈ F` is the unique edge in `F ∩ B(i) ∩ P(a, r)` for some
terminal `a ∈ terminals i` of task `i ∈ D_s`. -/
def isCriticalEdge (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I)
    (F : Fin I.m → Bool) (e : Fin I.m) (i : Fin I.n) : Bool :=
  F e && st.Ds i && (I.terminals i).any fun a => st.B i e && I.tree.edgeInPath a r e &&
    (List.finRange I.m).all fun e' => !(F e' && st.B i e' && I.tree.edgeInPath a r e') || (e' == e)

/-- Minimum-demand task `i(e) ∈ D_s` for which `e ∈ F` is critical. -/
def critTask (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I)
    (F : Fin I.m → Bool) (e : Fin I.m) : Option (Fin I.n) :=
  argOptBy (fun x y => decide (I.demand x ≤ I.demand y))
    ((List.finRange I.n).filter (isCriticalEdge I r st F e))

/-- Specification of `minimalF`: `F ⊆ F'`, `hitsDsBool F = true`, and every `e ∈ F` is critical
for `critTask e`. -/
theorem minimalF_spec (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I) :
    let F := minimalF I r st
    (∀ e, F e = true → halfSatEdges I st e = true) ∧
    hitsDsBool I r st F = true ∧
    (∀ e, F e = true → ∃ ie, critTask I r st F e = some ie ∧
      isCriticalEdge I r st F e ie = true ∧
      ∀ j, isCriticalEdge I r st F e j = true → I.demand ie ≤ I.demand j) := by
  have hmono : ∀ {G₁ G₂ : Fin I.m → Bool}, (∀ x, G₁ x = true → G₂ x = true) →
      hitsDsBool I r st G₁ = true → hitsDsBool I r st G₂ = true := by
    intro G₁ G₂ hsub h1; unfold hitsDsBool at h1 ⊢; rw [List.all_eq_true] at h1 ⊢
    intro i hi; have h2 := h1 i hi; rw [Bool.or_eq_true] at h2 ⊢
    rcases h2 with hnd | ha
    · exact Or.inl hnd
    · right; rw [List.all_eq_true] at ha ⊢; intro a ha'
      have h3 := ha a ha'; rw [Bool.or_eq_true] at h3 ⊢
      rcases h3 with hn | hex
      · exact Or.inl hn
      · right; rcases List.any_eq_true.mp hex with ⟨e, he, hp⟩; rw [Bool.and_eq_true, Bool.and_eq_true] at hp
        exact List.any_eq_true.mpr ⟨e, he, by simp [hsub e hp.1.1, hp.1.2, hp.2]⟩
  have hinit : hitsDsBool I r st (halfSatEdges I st) = true := by
    unfold hitsDsBool; rw [List.all_eq_true]; intro i _; rw [Bool.or_eq_true]; right
    rw [List.all_eq_true]; intro a _; cases ((List.finRange I.m).any
      fun e => halfSatEdges I st e && st.B i e && I.tree.edgeInPath a r e) <;> rfl
  have hfold : ∀ (l seen : List (Fin I.m)) (F : Fin I.m → Bool),
      (∀ e, F e = true → halfSatEdges I st e = true) → hitsDsBool I r st F = true →
      (∀ e ∈ seen, F e = true → hitsDsBool I r st (fun x => if x == e then false else F x) = false) →
      let F' := l.foldl (fun G e => let G' := fun x => if x == e then false else G x
        if hitsDsBool I r st G' then G' else G) F
      (∀ e, F' e = true → halfSatEdges I st e = true) ∧ hitsDsBool I r st F' = true ∧
      (∀ e ∈ l ++ seen, F' e = true → hitsDsBool I r st (fun x => if x == e then false else F' x) = false) := by
    intro l; induction l with
    | nil => intro seen F h1 h2 h3; exact ⟨h1, h2, h3⟩
    | cons a l ih =>
        intro seen F h1 h2 h3; dsimp only [List.foldl_cons]
        let Fdel : Fin I.m → Bool := fun x => if x == a then false else F x
        have hsh : ∀ e, e ∈ (a :: l) ++ seen → e ∈ l ++ a :: seen := fun e hm => by
          rcases List.mem_append.mp hm with hl | hs
          · rcases List.mem_cons.mp hl with rfl | hl'
            · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
            · exact List.mem_append.mpr (Or.inl hl')
          · exact List.mem_append.mpr (Or.inr (List.mem_cons_of_mem a hs))
        cases hd : hitsDsBool I r st Fdel
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨a1, a2, a3⟩ := ih (a :: seen) F h1 h2
            (fun e he hFe => (List.mem_cons.mp he).elim (fun eq => eq ▸ hd) (fun hs => h3 e hs hFe))
          exact ⟨a1, a2, fun e hm => a3 e (hsh e hm)⟩
        · simp only [↓reduceIte]
          have hsub : ∀ x, Fdel x = true → F x = true := fun x hx => by
            unfold Fdel at hx; by_cases hxa : x = a
            · subst hxa; simp at hx
            · simpa [beq_false_of_ne hxa] using hx
          have h3' : ∀ e ∈ a :: seen, Fdel e = true →
              hitsDsBool I r st (fun x => if x == e then false else Fdel x) = false := fun e he hFe => by
            rcases List.mem_cons.mp he with rfl | hs
            · simp [Fdel] at hFe
            · cases hc : hitsDsBool I r st (fun x => if x == e then false else Fdel x)
              · rfl
              · exfalso
                have hle : ∀ x, (if x == e then false else Fdel x) = true →
                    (if x == e then false else F x) = true := fun x hx => by
                  by_cases hxe : x = e
                  · subst hxe; simp at hx
                  · simp only [beq_false_of_ne hxe, Bool.false_eq_true, ↓reduceIte] at hx ⊢; exact hsub x hx
                have hfalse := h3 e hs (hsub e hFe)
                rw [hmono hle hc] at hfalse; cases hfalse
          obtain ⟨a1, a2, a3⟩ := ih (a :: seen) Fdel (fun e he => h1 e (hsub e he)) hd h3'
          exact ⟨a1, a2, fun e hm => a3 e (hsh e hm)⟩
  obtain ⟨hsub, hhits, hmin⟩ := hfold (List.finRange I.m) [] (halfSatEdges I st)
    (fun _ h => h) hinit (fun _ h => nomatch h)
  refine ⟨hsub, hhits, fun e hFe => ?_⟩
  have hfail := hmin e (by simp) hFe
  have hex : ∃ i, isCriticalEdge I r st (minimalF I r st) e i = true := by
    unfold hitsDsBool at hfail; rcases List.all_eq_false.mp hfail with ⟨i, _, hi⟩
    have hi' := Bool.eq_false_iff.mpr hi; rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at hi'
    rcases List.all_eq_false.mp hi'.2 with ⟨a, ha, ha_f⟩
    have ha_f' := Bool.eq_false_iff.mpr ha_f; rw [Bool.or_eq_false_iff, Bool.not_eq_false'] at ha_f'
    have hhit_F : (List.finRange I.m).any
        (fun e' => minimalF I r st e' && st.B i e' && I.tree.edgeInPath a r e') = true := by
      unfold hitsDsBool at hhits; have hi'' := List.all_eq_true.mp hhits i (List.mem_finRange i)
      simp only [hi'.1, Bool.not_true, Bool.false_or] at hi''
      have ha'' := List.all_eq_true.mp hi'' a ha; simp only [ha_f'.1, Bool.not_true, Bool.false_or] at ha''; exact ha''
    rcases List.any_eq_true.mp hhit_F with ⟨e0, _, he0⟩; rw [Bool.and_eq_true, Bool.and_eq_true] at he0
    have huniq : ∀ e', minimalF I r st e' = true → st.B i e' = true →
        I.tree.edgeInPath a r e' = true → e' = e := fun e' h1 h2 h3 => by
      by_cases hne : e' = e
      · exact hne
      · exfalso
        have ht : (List.finRange I.m).any
            (fun x => (if x == e then false else minimalF I r st x) && st.B i x && I.tree.edgeInPath a r x) = true :=
          List.any_eq_true.mpr ⟨e', List.mem_finRange e', by simp [beq_false_of_ne hne, h1, h2, h3]⟩
        exact Bool.noConfusion (ht.symm.trans ha_f'.2)
    have := huniq e0 he0.1.1 he0.1.2 he0.2; subst this
    refine ⟨i, ?_⟩; unfold isCriticalEdge; simp only [hFe, hi'.1, Bool.and_self, Bool.true_and]
    refine List.any_eq_true.mpr ⟨a, ha, ?_⟩
    simp only [he0.1.2, he0.2, Bool.and_self, Bool.true_and, List.all_eq_true]
    intro e' _; by_cases hne : e' = e0
    · simp [hne]
    · cases h1 : minimalF I r st e' <;> cases h2 : st.B i e' <;> cases h3 : I.tree.edgeInPath a r e'
      all_goals try rfl
      exact absurd (huniq e' h1 h2 h3) hne
  rcases hex with ⟨i0, hi0⟩
  obtain ⟨ie, hie_eq, hie_mem, hie_min⟩ := argMinRat_spec I.demand
    (List.mem_filter.mpr ⟨List.mem_finRange i0, hi0⟩)
  exact ⟨ie, hie_eq, (List.mem_filter.mp hie_mem).2,
    fun j hj => hie_min j (List.mem_filter.mpr ⟨List.mem_finRange j, hj⟩)⟩

/-- Strict ancestor edges of `e` in `F` along `P(e, r)`. -/
def aboveF (I : TreePackingInst) (r : Fin (I.m + 1)) (F : Fin I.m → Bool) (e : Fin I.m) : List (Fin I.m) :=
  (List.finRange I.m).filter (fun e' => F e' && I.tree.edgeInEdgePath e r e' && !(e' == e))

/-- Telescoping dual edge variables `y_e` (`Lemma 13`, non-recursive closed form). -/
def dualY (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I)
    (F : Fin I.m → Bool) (e : Fin I.m) : Rat :=
  if F e then
    match critTask I r st F e with
    | none => 0
    | some ie =>
        match argOptBy (fun x y => decide (distEdge I.tree r y ≤ distEdge I.tree r x)) (aboveF I r F e) with
        | none => (1 : Rat) / I.demand ie
        | some ep => match critTask I r st F ep with
          | none => (1 : Rat) / I.demand ie
          | some iep => (1 : Rat) / I.demand ie - (1 : Rat) / I.demand iep
  else 0

private theorem crit_unpack (I : TreePackingInst) (r : Fin (I.m + 1)) (st : GreedyState I)
    (F : Fin I.m → Bool) {e : Fin I.m} {i : Fin I.n} (hc : isCriticalEdge I r st F e i = true) :
    F e = true ∧ st.Ds i = true ∧ ∃ a ∈ I.terminals i, st.B i e = true ∧ I.tree.edgeInPath a r e = true ∧
      ∀ e', F e' = true → st.B i e' = true → I.tree.edgeInPath a r e' = true → e' = e := by
  unfold isCriticalEdge at hc; rw [Bool.and_eq_true, Bool.and_eq_true, List.any_eq_true] at hc
  rcases hc with ⟨⟨hFe, hDs⟩, ⟨a, ha, hp⟩⟩; rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hp
  refine ⟨hFe, hDs, a, ha, hp.1.1, hp.1.2, fun e' h1 h2 h3 => ?_⟩
  have h := hp.2 e' (List.mem_finRange e')
  simp only [h1, h2, h3, Bool.and_self, Bool.not_true, Bool.false_or] at h; exact eq_of_beq h

private theorem dualY_cases (I : TreePackingInst) (r : Fin (I.m + 1))
    (st : GreedyState I) (e0 : Fin I.m) (ie0 : Fin I.n)
    (hFe : minimalF I r st e0 = true) (hie : critTask I r st (minimalF I r st) e0 = some ie0) :
    (aboveF I r (minimalF I r st) e0 = [] ∧
      dualY I r st (minimalF I r st) e0 = (1 : Rat) / I.demand ie0) ∨
    (∃ ep iep, ep ∈ aboveF I r (minimalF I r st) e0 ∧
      (∀ x ∈ aboveF I r (minimalF I r st) e0, distEdge I.tree r x ≤ distEdge I.tree r ep) ∧
      critTask I r st (minimalF I r st) ep = some iep ∧
      isCriticalEdge I r st (minimalF I r st) ep iep = true ∧
      dualY I r st (minimalF I r st) e0 = (1 : Rat) / I.demand ie0 - (1 : Rat) / I.demand iep) := by
  obtain ⟨_, _, hFcrit⟩ := minimalF_spec I r st
  cases hab : aboveF I r (minimalF I r st) e0 with
  | nil =>
      left; refine ⟨rfl, ?_⟩; unfold dualY; simp [hFe, hie, hab, argOptBy]
  | cons x xs =>
      right
      obtain ⟨ep, hep_eq, hep_mem, hep_max⟩ := argMaxNat_spec (distEdge I.tree r)
        (hab ▸ List.mem_cons_self : x ∈ aboveF I r (minimalF I r st) e0)
      have hep_f := (List.mem_filter.mp hep_mem).2; rw [Bool.and_eq_true, Bool.and_eq_true] at hep_f
      obtain ⟨iep, hiep_eq, hiep_crit, _⟩ := hFcrit ep hep_f.1.1
      refine ⟨ep, iep, hab ▸ hep_mem, fun y hy => hep_max y (hab.symm ▸ hy), hiep_eq, hiep_crit, ?_⟩
      unfold dualY; simp only [hFe, ↓reduceIte, hie, hep_eq, hiep_eq]

/-- **Lemma 13 (`Section 2.5`):** `y := dualY I r (greedyRun I) F` satisfies `y ≥ 0`,
`y_e = 0` off `F`, and `∑_{e' ∈ P(e, r)} d_{i(e)} y_{e'} = 1` for every `e ∈ F`. -/
theorem lemma13_dual_y (I : TreePackingInst) {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r) :
    let st := greedyRun I
    let F := minimalF I r st
    let y := dualY I r st F
    (∀ e, 0 ≤ y e) ∧
    (∀ e, F e = false → y e = 0) ∧
    (∀ e ie, F e = true → critTask I r st F e = some ie →
      ratListSum (List.finRange I.m)
        (fun e' => if I.tree.edgeInEdgePath e r e' then y e' else 0) = (1 : Rat) / I.demand ie ∧
      ratListSum (List.finRange I.m)
        (fun e' => if I.tree.edgeInEdgePath e r e' then I.demand ie * y e' else 0) = 1) := by
  obtain ⟨_, _, _, _, _, hmono⟩ := greedyRun_spec I
  obtain ⟨_, _, hFcrit⟩ := minimalF_spec I r (greedyRun I)
  have hzero : ∀ e, minimalF I r (greedyRun I) e = false →
      dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e = 0 := fun e h => by unfold dualY; simp [h]
  have hnn : ∀ e, 0 ≤ dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e := fun e => by
    cases hFe : minimalF I r (greedyRun I) e
    · rw [hzero e hFe]; exact Rat.le_refl
    · obtain ⟨ie, hie_eq, hie_crit, _⟩ := hFcrit e hFe
      obtain ⟨_, _, a, ha, hB_ie, hp_ie, huniq_ie⟩ := crit_unpack I r _ _ hie_crit
      have hd_pos := (greedyRun_B_pos I hB_ie).1
      rcases dualY_cases I r (greedyRun I) e ie hFe hie_eq with ⟨_, hy⟩ |
        ⟨ep, iep, hep_mem, _, _, hiep_crit, hy⟩
      · rw [hy]; exact rat_div_nonneg (by decide) (Rat.le_of_lt hd_pos)
      · rw [hy]; have hep_f := (List.mem_filter.mp hep_mem).2; rw [Bool.and_eq_true, Bool.and_eq_true] at hep_f
        have hep_ne : ep ≠ e := fun eq => by subst eq; simp at hep_f
        obtain ⟨_, _, _, _, hB_iep, _, _⟩ := crit_unpack I r _ _ hiep_crit
        have hd_le : I.demand ie ≤ I.demand iep := by
          apply Rat.not_lt.mp; intro hlt
          have hp_ep := I.tree.edgeInPath_of_edgeInEdgePath hp_ie hep_f.1.2
          have hsp_ep := (I.tree.edgeInSubtree_iff_of_vert (hint ie) ep).mpr ⟨a, ha, hp_ep⟩
          exact hep_ne (huniq_ie ep hep_f.1.1 (hmono iep ie ep hB_iep hlt hsp_ep).2 hp_ep)
        simp only [Rat.div_def, Rat.one_mul]
        have h1 := (Rat.add_le_add_right (c := -(I.demand iep)⁻¹)).mpr (rat_inv_le_inv hd_pos hd_le)
        rwa [Rat.add_neg_cancel, ← Rat.sub_eq_add_neg] at h1
  have htel : ∀ d e ie, distEdge I.tree r e = d → minimalF I r (greedyRun I) e = true →
      critTask I r (greedyRun I) (minimalF I r (greedyRun I)) e = some ie →
      ratListSum (List.finRange I.m) (fun e' => if I.tree.edgeInEdgePath e r e'
        then dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e' else 0) = (1 : Rat) / I.demand ie := by
    intro d; induction d using Nat.strongRecOn with
    | ind d ih =>
        intro e ie hd hFe hie_eq
        rw [ratListSum_split_mem (List.nodup_finRange I.m) _ (List.mem_finRange e)]
        have hself : I.tree.edgeInEdgePath e r e = true := by simp [RootedTree.edgeInEdgePath]
        simp only [hself, ↓reduceIte]
        rcases dualY_cases I r (greedyRun I) e ie hFe hie_eq with ⟨hab, hy_e⟩ |
          ⟨ep, iep, hep_mem, hep_max, hiep_eq, _, hy_e⟩
        · have hrest : ratListSum (List.finRange I.m) (fun e' => if e' = e then 0
              else if I.tree.edgeInEdgePath e r e' then
                dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e' else 0) = 0 :=
            ratListSum_eq_zero_of_forall fun e' _ => by
              by_cases he' : e' = e
              · simp [he']
              · simp only [he', ↓reduceIte]; cases hp : I.tree.edgeInEdgePath e r e'
                · rfl
                · cases hFe' : minimalF I r (greedyRun I) e'
                  · exact hzero e' hFe'
                  · exfalso; have hm : e' ∈ aboveF I r (minimalF I r (greedyRun I)) e :=
                      List.mem_filter.mpr ⟨List.mem_finRange e', by simp [hFe', hp, beq_false_of_ne he']⟩
                    rw [hab] at hm; cases hm
          rw [hy_e, hrest, Rat.add_zero]
        · have hep_f := (List.mem_filter.mp hep_mem).2; rw [Bool.and_eq_true, Bool.and_eq_true] at hep_f
          have hep_ne : ep ≠ e := fun eq => by subst eq; simp at hep_f
          have hrest : ratListSum (List.finRange I.m) (fun e' => if e' = e then 0
                else if I.tree.edgeInEdgePath e r e' then
                  dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e' else 0) =
              ratListSum (List.finRange I.m) (fun e' => if I.tree.edgeInEdgePath ep r e'
                then dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e' else 0) := by
            refine ratListSum_congr fun e' _ => ?_
            cases hFe' : minimalF I r (greedyRun I) e'
            · have hz := hzero e' hFe'
              simp only [hz]
              by_cases h1 : e' = e <;> cases I.tree.edgeInEdgePath e r e' <;>
                cases I.tree.edgeInEdgePath ep r e' <;> simp [h1]
            · have hiff : (e' ≠ e ∧ I.tree.edgeInEdgePath e r e' = true) ↔ I.tree.edgeInEdgePath ep r e' = true :=
                ⟨fun ⟨hne, hpe⟩ => by
                  have h1 : I.tree.edgeInPath (I.tree.farEnd r e) r e' = true := by
                    rwa [← I.tree.edgeInEdgePath_eq_edgeInPath_farEnd]
                  have h2 : I.tree.edgeInPath (I.tree.farEnd r e) r ep = true := by
                    rw [← I.tree.edgeInEdgePath_eq_edgeInPath_farEnd]; exact hep_f.1.2
                  rcases I.tree.edgeInPath_pair_ordered h1 h2 with ho1 | ho2
                  · by_cases heq : e' = ep
                    · subst heq; simp [RootedTree.edgeInEdgePath]
                    · exfalso; have := distEdge_lt_of_edgeInEdgePath I.tree ho1 heq
                      have := hep_max e' (List.mem_filter.mpr
                        ⟨List.mem_finRange e', by simp [hFe', hpe, beq_false_of_ne hne]⟩); omega
                  · exact ho2,
                 fun hpep => ⟨fun eq => hep_ne (I.tree.edgeInEdgePath_antisymm (eq ▸ hpep) hep_f.1.2),
                    I.tree.edgeInEdgePath_trans hep_f.1.2 hpep⟩⟩
              by_cases h1 : e' = e
              · subst h1
                have hf : I.tree.edgeInEdgePath ep r e' = false := by
                  cases hc : I.tree.edgeInEdgePath ep r e'
                  · rfl
                  · exact absurd rfl (hiff.mpr hc).1
                simp [hf]
              · cases h2 : I.tree.edgeInEdgePath e r e' <;> cases h3 : I.tree.edgeInEdgePath ep r e'
                · simp [h1]
                · exact absurd (hiff.mpr h3).2 (by simp [h2])
                · exact absurd (hiff.mp ⟨h1, h2⟩) (by simp [h3])
                · simp [h1]
          rw [hy_e, hrest, ih (distEdge I.tree r ep)
            (hd ▸ distEdge_lt_of_edgeInEdgePath I.tree hep_f.1.2 (Ne.symm hep_ne))
            ep iep rfl hep_f.1.1 hiep_eq, Rat.sub_add_cancel]
  refine ⟨hnn, hzero, fun e ie hFe hie_eq => ?_⟩
  have hs := htel (distEdge I.tree r e) e ie rfl hFe hie_eq
  refine ⟨hs, ?_⟩
  have hmul : ratListSum (List.finRange I.m) (fun e' => if I.tree.edgeInEdgePath e r e'
      then I.demand ie * dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e' else 0) =
      I.demand ie * ratListSum (List.finRange I.m) (fun e' => if I.tree.edgeInEdgePath e r e'
        then dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e' else 0) := by
    rw [ratListSum_mul_left]; exact ratListSum_congr fun e' _ => by cases I.tree.edgeInEdgePath e r e' <;> simp
  rw [hmul, hs]
  obtain ⟨ie', hie'_eq, hie'_crit, _⟩ := hFcrit e hFe; rw [hie_eq] at hie'_eq; cases hie'_eq
  obtain ⟨_, _, _, _, hB_ie, _, _⟩ := crit_unpack I r _ _ hie'_crit
  rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ (Rat.ne_of_gt (greedyRun_B_pos I hB_ie).1)]

/-- **Repaired Lemma 14 (`Section 2.5`, `[FG15-E3]`):** Parameterizing by the blocked terminal
`a ∈ terminals i` (rather than a hardcoded endpoint `s_i`), every `i ∈ D_s` satisfies
`∑_{e ∈ span(i)} d_i y_e ≥ 1`. -/
theorem lemma14_ds_covered (I : TreePackingInst) {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r)
    {i : Fin I.n} (hDs : (greedyRun I).Ds i = true) :
    1 ≤ ratListSum (List.finRange I.m) (fun e =>
      if I.span i e then I.demand i * dualY I r (greedyRun I) (minimalF I r (greedyRun I)) e else 0) := by
  obtain ⟨_, _, hBspec, _, hDs_spec, hmono⟩ := greedyRun_spec I
  obtain ⟨_, hhits, hFcrit⟩ := minimalF_spec I r (greedyRun I)
  obtain ⟨hy_nn, _, hy_tel⟩ := lemma13_dual_y I hint
  obtain ⟨⟨e0, hB0⟩, hF0_all⟩ := hDs_spec i hDs
  obtain ⟨a, ha, hpath0⟩ := (I.tree.edgeInSubtree_iff_of_vert (hint i) e0).mp (hBspec i e0 hB0).1
  have hF0_e0 : halfSatEdges I (greedyRun I) e0 = true := decide_eq_true (hF0_all e0 hB0)
  have hhit_F : (List.finRange I.m).any
      (fun e => minimalF I r (greedyRun I) e && (greedyRun I).B i e && I.tree.edgeInPath a r e) = true := by
    unfold hitsDsBool at hhits; have hi := List.all_eq_true.mp hhits i (List.mem_finRange i)
    simp only [hDs, Bool.not_true, Bool.false_or] at hi
    have ha' := List.all_eq_true.mp hi a ha
    have hpre : (List.finRange I.m).any
        (fun e => halfSatEdges I (greedyRun I) e && (greedyRun I).B i e && I.tree.edgeInPath a r e) = true :=
      List.any_eq_true.mpr ⟨e0, List.mem_finRange e0, by simp [hF0_e0, hB0, hpath0]⟩
    simp only [hpre, Bool.not_true, Bool.false_or] at ha'; exact ha'
  let cand := (List.finRange I.m).filter
    (fun e => minimalF I r (greedyRun I) e && (greedyRun I).B i e && I.tree.edgeInPath a r e)
  rcases List.any_eq_true.mp hhit_F with ⟨ec, _, hec⟩
  obtain ⟨e, _, he_mem, he_max⟩ := argMaxNat_spec (distEdge I.tree r)
    (List.mem_filter.mpr ⟨List.mem_finRange ec, hec⟩ : ec ∈ cand)
  have he_f := (List.mem_filter.mp he_mem).2; rw [Bool.and_eq_true, Bool.and_eq_true] at he_f
  obtain ⟨ie, hie_eq, hie_crit, hie_min⟩ := hFcrit e he_f.1.1
  have hd_le : I.demand ie ≤ I.demand i := by
    by_cases hother : ∃ e', e' ∈ cand ∧ e' ≠ e
    · rcases hother with ⟨e', he'_mem, hne⟩
      have he'_f := (List.mem_filter.mp he'_mem).2; rw [Bool.and_eq_true, Bool.and_eq_true] at he'_f
      have hord : I.tree.edgeInEdgePath e r e' = true := by
        rcases I.tree.edgeInPath_pair_ordered he_f.2 he'_f.2 with h1 | h2
        · exact h1
        · exfalso; have := distEdge_lt_of_edgeInEdgePath I.tree h2 hne; have := he_max e' he'_mem; omega
      apply Rat.not_lt.mp; intro hlt
      obtain ⟨_, _, aStar, haStar, _, hpStar, huniqStar⟩ := crit_unpack I r _ _ hie_crit
      have hp' := I.tree.edgeInPath_of_edgeInEdgePath hpStar hord
      have hsp' := (I.tree.edgeInSubtree_iff_of_vert (hint ie) e').mpr ⟨aStar, haStar, hp'⟩
      exact hne (huniqStar e' he'_f.1.1 (hmono i ie e' he'_f.1.2 hlt hsp').2 hp')
    · refine hie_min i ?_; unfold isCriticalEdge; simp only [he_f.1.1, hDs, Bool.and_self, Bool.true_and]
      refine List.any_eq_true.mpr ⟨a, ha, ?_⟩
      simp only [he_f.1.2, he_f.2, Bool.and_self, Bool.true_and, List.all_eq_true]
      intro e' _; by_cases heq : e' = e
      · simp [heq]
      · cases h1 : minimalF I r (greedyRun I) e' <;> cases h2 : (greedyRun I).B i e' <;>
          cases h3 : I.tree.edgeInPath a r e'
        all_goals try rfl
        exact absurd ⟨e', List.mem_filter.mpr ⟨List.mem_finRange e', by simp [h1, h2, h3]⟩, heq⟩ hother
  rw [← (hy_tel e ie he_f.1.1 hie_eq).2]; refine ratListSum_le_ratListSum fun e' _ => ?_
  cases hep : I.tree.edgeInEdgePath e r e'
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases I.span i e'
    · exact Rat.le_refl
    · exact Rat.mul_nonneg (I.demand_nonneg i) (hy_nn e')
  · have hsp : I.span i e' = true := (I.tree.edgeInSubtree_iff_of_vert (hint i) e').mpr
      ⟨a, ha, I.tree.edgeInPath_of_edgeInEdgePath he_f.2 hep⟩
    simp only [hsp, ↓reduceIte]; exact Rat.mul_le_mul_of_nonneg_right hd_le (hy_nn e')

/-- **Lemma 15 (`Section 2.6` & `Appendix B`):** Complete verification that greedy `S` and
dual `(y, z, z')` satisfy `DualLPFeasible` and all relaxed complementary slackness conditions. -/
theorem lemma15_rcs_verified (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r) :
    let st := greedyRun I
    ∃ (y : Fin I.m → Rat) (z : Fin I.n × Fin (I.m + 1) × Fin (I.m + 1) → Rat) (z' : Fin I.n → Rat),
      DualLPFeasible I y z z' ∧
      (∀ i, st.S i = true → ratListSum (List.finRange I.m)
        (fun e => if I.span i e then I.demand i * y e else 0) ≤ (I.k : Rat)) ∧
      (∀ e, 0 < y e → I.cap e / 2 ≤ I.subsetLoad st.S e) ∧
      ratListSum I.validBlockingTriples z + ratListSum (List.finRange I.n) z' ≤
        ((2 * I.k + 1 : Nat) : Rat) * (maskCard st.S : Rat) := by
  obtain ⟨_, hpart, _, _, _, hmono⟩ := greedyRun_spec I
  obtain ⟨chosen, hch_len, hch_val, hch_cov⟩ := lemma12_blocking_cover I hsf hint
  obtain ⟨hFsub, _, hFcrit⟩ := minimalF_spec I r (greedyRun I)
  obtain ⟨hy_nn, hy_zero, hy_tel⟩ := lemma13_dual_y I hint
  let y := dualY I r (greedyRun I) (minimalF I r (greedyRun I))
  let z := unitCoverWeight I.validBlockingTriples chosen
  let z' := indVec (greedyRun I).S
  have hz_nn : ∀ t, 0 ≤ z t := fun t => by
    unfold z unitCoverWeight; split; exact rat_div_nonneg (by decide) Rat.natCast_nonneg; exact Rat.le_refl
  have hz'_nn : ∀ i, 0 ≤ z' i := fun i => by unfold z' indVec; cases (greedyRun I).S i <;> decide
  refine ⟨y, z, z', ⟨hy_nn, hz_nn, hz'_nn, ?_⟩, ?_, ?_, ?_⟩
  · intro i
    have hnn1 : 0 ≤ ratListSum (List.finRange I.m) (fun e => if I.span i e then I.demand i * y e else 0) :=
      ratListSum_nonneg fun e _ => by
        cases I.span i e
        · exact Rat.le_refl
        · exact Rat.mul_nonneg (I.demand_nonneg i) (hy_nn e)
    have hnn2 : 0 ≤ ratListSum I.validBlockingTriples
        (fun t => if I.inBlockingSet t.1 t.2.1 t.2.2 i then z t else 0) :=
      ratListSum_nonneg fun t _ => by
        cases I.inBlockingSet t.1 t.2.1 t.2.2 i
        · exact Rat.le_refl
        · exact hz_nn t
    rcases hpart i with ⟨hS, _, _⟩ | ⟨_, hDu, _⟩ | ⟨_, _, hDs⟩
    · have hz1 : z' i = 1 := by simp [z', indVec, hS]
      rw [hz1]; simpa [Rat.zero_add] using rat_add_le_add (rat_add_le_add hnn1 hnn2) (Rat.le_refl (a := (1 : Rat)))
    · obtain ⟨t, ht_ch, hcov⟩ := hch_cov i hDu
      have h1 := one_le_ratListSum_unitCoverWeight (p := fun t => I.inBlockingSet t.1 t.2.1 t.2.2 i)
        ht_ch (hch_val t ht_ch) hcov
      simpa [Rat.zero_add, Rat.add_zero] using rat_add_le_add (rat_add_le_add hnn1 h1) (hz'_nn i)
    · have h1 := lemma14_ds_covered I hint hDs
      simpa [Rat.add_zero] using rat_add_le_add (rat_add_le_add h1 hnn2) (hz'_nn i)
  · intro i hSi
    have hpath_le : ∀ a ∈ I.terminals i,
        ratListSum (List.finRange I.m) (fun e => if I.tree.edgeInPath a r e then I.demand i * y e else 0) ≤ 1 := by
      intro a ha
      let PF := (List.finRange I.m).filter (fun e => minimalF I r (greedyRun I) e && I.tree.edgeInPath a r e)
      cases hPF : PF with
      | nil =>
          have hz : ratListSum (List.finRange I.m)
              (fun e => if I.tree.edgeInPath a r e then I.demand i * y e else 0) = 0 :=
            ratListSum_eq_zero_of_forall fun e _ => by
              cases hp : I.tree.edgeInPath a r e
              · rfl
              · cases hFe : minimalF I r (greedyRun I) e
                · simp [y, hy_zero e hFe]
                · exfalso; have hm : e ∈ PF := List.mem_filter.mpr ⟨List.mem_finRange e, by simp [hFe, hp]⟩
                  rw [hPF] at hm; cases hm
          rw [hz]; decide
      | cons x xs =>
          obtain ⟨e, _, he_mem, he_max⟩ := argMaxNat_spec (distEdge I.tree r) (hPF ▸ List.mem_cons_self : x ∈ PF)
          have he_f := (List.mem_filter.mp he_mem).2; rw [Bool.and_eq_true] at he_f
          obtain ⟨ie, hie_eq, hie_crit, _⟩ := hFcrit e he_f.1
          obtain ⟨_, _, _, _, hB_ie, _, _⟩ := crit_unpack I r _ _ hie_crit
          have hd_le : I.demand i ≤ I.demand ie := by
            apply Rat.not_lt.mp; intro hlt
            have hsp := (I.tree.edgeInSubtree_iff_of_vert (hint i) e).mpr ⟨a, ha, he_f.2⟩
            rw [(hmono ie i e hB_ie hlt hsp).1] at hSi; cases hSi
          rw [← (hy_tel e ie he_f.1 hie_eq).2]; refine ratListSum_le_ratListSum fun e' _ => ?_
          cases hFe' : minimalF I r (greedyRun I) e'
          · simp [y, hy_zero e' hFe']
          · cases hp' : I.tree.edgeInPath a r e'
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases I.tree.edgeInEdgePath e r e'
              · exact Rat.le_refl
              · exact Rat.mul_nonneg (I.demand_nonneg ie) (hy_nn e')
            · have hep : I.tree.edgeInEdgePath e r e' = true := by
                rcases I.tree.edgeInPath_pair_ordered he_f.2 hp' with h1 | h2
                · exact h1
                · by_cases heq : e' = e
                  · subst heq; simp [RootedTree.edgeInEdgePath]
                  · exfalso; have := distEdge_lt_of_edgeInEdgePath I.tree h2 heq
                    have := he_max e' (List.mem_filter.mpr ⟨List.mem_finRange e', by simp [hFe', hp']⟩); omega
              simp only [hep, ↓reduceIte]; exact Rat.mul_le_mul_of_nonneg_right hd_le (hy_nn e')
    have hcov : ratListSum (List.finRange I.m) (fun e => if I.span i e then I.demand i * y e else 0) ≤
        ratListSum (I.terminals i) (fun a => ratListSum (List.finRange I.m)
          (fun e => if I.tree.edgeInPath a r e then I.demand i * y e else 0)) := by
      rw [ratListSum_swap]; refine ratListSum_le_ratListSum fun e _ => ?_
      cases hsp : I.span i e
      · exact ratListSum_nonneg fun a _ => by
          cases I.tree.edgeInPath a r e
          · exact Rat.le_refl
          · exact Rat.mul_nonneg (I.demand_nonneg i) (hy_nn e)
      · obtain ⟨a, ha, hp⟩ := (I.tree.edgeInSubtree_iff_of_vert (hint i) e).mp hsp
        simpa [hp] using single_le_ratListSum
          (f := fun a => if I.tree.edgeInPath a r e then I.demand i * y e else 0)
          (fun a _ => by
            cases I.tree.edgeInPath a r e
            · exact Rat.le_refl
            · exact Rat.mul_nonneg (I.demand_nonneg i) (hy_nn e)) ha
    have hsum_a : ratListSum (I.terminals i) (fun a => ratListSum (List.finRange I.m)
        (fun e => if I.tree.edgeInPath a r e then I.demand i * y e else 0)) ≤ ((I.terminals i).length : Rat) := by
      have h1 := ratListSum_le_ratListSum (l := I.terminals i) (g := fun _ => (1 : Rat)) hpath_le
      rwa [ratListSum_const, Rat.mul_one] at h1
    exact Rat.le_trans (Rat.le_trans hcov hsum_a) (Rat.natCast_le_natCast.mpr (I.terminals_le_k i))
  · intro e hy; cases hFe : minimalF I r (greedyRun I) e
    · have hz : y e = 0 := hy_zero e hFe; rw [hz] at hy; exact absurd hy Rat.lt_irrefl
    · exact of_decide_eq_true (hFsub e hFe)
  · have hz_le : ratListSum I.validBlockingTriples z ≤ ((2 * I.k : Nat) : Rat) * (maskCard (greedyRun I).S : Rat) := by
      have h1 := Rat.le_trans (ratListSum_unitCoverWeight_le I.validBlockingTriples chosen)
        (Rat.natCast_le_natCast.mpr hch_len)
      rwa [Rat.natCast_mul] at h1
    have hz'_eq : ratListSum (List.finRange I.n) z' = (maskCard (greedyRun I).S : Rat) := by
      rw [maskCard_ratCast]; rfl
    rw [hz'_eq]
    have hsum := rat_add_le_add hz_le (Rat.le_refl (a := (maskCard (greedyRun I).S : Rat)))
    have hrhs : ((2 * I.k : Nat) : Rat) * (maskCard (greedyRun I).S : Rat) + (maskCard (greedyRun I).S : Rat) =
        ((2 * I.k + 1 : Nat) : Rat) * (maskCard (greedyRun I).S : Rat) := by
      rw [Rat.natCast_add, rat_one_cast, Rat.add_mul, Rat.one_mul]
    rwa [hrhs] at hsum

/-- **Theorem 20 (Intersecting Unit-Weight `k-TreePacking`):** On any singleton-feasible,
unit-weight, intersecting `k-TreePacking` instance, `greedyRun I` yields a feasible `S` with
`lpObj I x ≤ (4 * I.k + 1) * totalWeight I S ≤ (4 * I.k + 1) * optIntWeight I`. -/
theorem theorem20_kTreePacking_intersecting_unit (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    (hu : I.IsUnitWeight) {r : Fin (I.m + 1)} (hint : I.IsIntersectingAt r)
    {x : Fin I.n → Rat} (hx : CompactLPFeasible I x) :
    I.FeasibleSubset (greedyRun I).S ∧
    I.lpObj x ≤ ((4 * I.k + 1 : Nat) : Rat) * I.totalWeight (greedyRun I).S ∧
    I.lpObj x ≤ ((4 * I.k + 1 : Nat) : Rat) * I.optIntWeight := by
  have hfeas := (greedyRun_spec I).1
  obtain ⟨y, z, z', hd, h2, h3, h4⟩ := lemma15_rcs_verified I hsf hint
  have hle := lemma11_relaxed_cs I hu hx hd h2 h3 h4
  exact ⟨hfeas, hle, Rat.le_trans hle
    (Rat.mul_le_mul_of_nonneg_left (I.totalWeight_le_optIntWeight hfeas) Rat.natCast_nonneg)⟩

/-- **Theorem 4 (Intersecting Unit-Weight `UFP-tree`):** On any singleton-feasible, unit-weight,
intersecting `UFP-tree` instance, `lpObj x ≤ 9 * optIntWeight`. -/
theorem theorem4_ufp_intersecting_unit (U : UFPTreeInst)
    (hsf : U.toTreePacking.IsSingletonFeasible) (hu : U.toTreePacking.IsUnitWeight)
    {r : Fin (U.m + 1)} (hint : U.toTreePacking.IsIntersectingAt r)
    {x : Fin U.n → Rat} (hx : CompactLPFeasible U.toTreePacking x) :
    U.toTreePacking.FeasibleSubset (greedyRun U.toTreePacking).S ∧
    U.toTreePacking.lpObj x ≤ 9 * U.toTreePacking.totalWeight (greedyRun U.toTreePacking).S ∧
    U.toTreePacking.lpObj x ≤ 9 * U.toTreePacking.optIntWeight := by
  have h := theorem20_kTreePacking_intersecting_unit U.toTreePacking hsf hu hint hx
  have h9 : ((4 * U.toTreePacking.k + 1 : Nat) : Rat) = 9 := rfl
  rwa [h9] at h

/-! ## Section 4: `Lemma 16`, `Theorem 5` (`Rank-LP`), & Repaired `Lemma 10` (`App. A.1-A.3`) -/

/-- **Lemma 16 (`Section 3`):** For any nonnegative packing system `A x ≤ b`, restricting `x`
to a subset `S` preserves feasibility, so any unit-weight integrality gap bound `α` on `S`
yields `∑_{i ∈ S} x_i ≤ α * |M|` for some feasible `M ⊆ S`. -/
theorem lemma16_packing_rank_dominance {p n : Nat} (A : Fin p → Fin n → Rat) (b : Fin p → Rat)
    (hA : ∀ r j, 0 ≤ A r j) (x : Fin n → Rat) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j ≤ 1)
    (hAx : ∀ r, ratListSum (List.finRange n) (fun j => A r j * x j) ≤ b r)
    (S : Fin n → Bool) (α : Rat)
    (hgap : ∀ y : Fin n → Rat, (∀ j, 0 ≤ y j) → (∀ j, y j ≤ 1) →
      (∀ j, S j = false → y j = 0) →
      (∀ r, ratListSum (List.finRange n) (fun j => A r j * y j) ≤ b r) →
      ∃ M : Fin n → Bool, (∀ j, M j = true → S j = true) ∧
        (∀ r, ratListSum (List.finRange n) (fun j => if M j then A r j else 0) ≤ b r) ∧
        ratListSum (List.finRange n) y ≤ α * (maskCard M : Rat)) :
    ∃ M : Fin n → Bool, (∀ j, M j = true → S j = true) ∧
      (∀ r, ratListSum (List.finRange n) (fun j => if M j then A r j else 0) ≤ b r) ∧
      ratListSum (List.finRange n) (fun j => if S j then x j else 0) ≤ α * (maskCard M : Rat) := by
  let y : Fin n → Rat := fun j => if S j then x j else 0
  refine hgap y (fun j => by dsimp [y]; cases S j; exact Rat.le_refl; exact hx0 j)
    (fun j => by dsimp [y]; cases S j; simp only [Bool.false_eq_true, ↓reduceIte]; decide; exact hx1 j)
    (fun j hj => by simp [y, hj]) (fun r => Rat.le_trans (ratListSum_le_ratListSum fun j _ => ?_) (hAx r))
  dsimp [y]; cases S j
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.mul_zero]; exact Rat.mul_nonneg (hA r j) (hx0 j)
  · exact Rat.le_refl

private theorem ratListSum_finRange_get {α : Type} (l : List α) (f : α → Rat) :
    ratListSum (List.finRange l.length) (fun t => f l[t]) = ratListSum l f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.length_cons]
      rw [List.finRange_succ, ratListSum_cons, ratListSum_map, ratListSum_cons]
      exact congrArg (f a + ·) ih

/-- Unit-weight task-subset restriction `I|_S` keeping only tasks with `S i = true`. -/
def restrictTasks (I : TreePackingInst) (S : Fin I.n → Bool) : TreePackingInst where
  m := I.m
  n := ((List.finRange I.n).filter S).length
  k := I.k
  tree := I.tree
  cap := I.cap
  cap_nonneg := I.cap_nonneg
  terminals t := I.terminals (((List.finRange I.n).filter S)[t])
  terminals_nonempty t := I.terminals_nonempty _
  terminals_le_k t := I.terminals_le_k _
  demand t := I.demand (((List.finRange I.n).filter S)[t])
  demand_nonneg t := I.demand_nonneg _
  weight _ := 1
  weight_nonneg _ := by decide

private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : Fin l.length} (heq : l[i] = l[j]) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a l ih =>
      rw [List.nodup_cons] at hnd
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => rfl
          | succ j' =>
              exfalso; simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exact hnd.1 (heq ▸ List.getElem_mem j'.isLt)
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              exfalso; simp only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
                List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exact hnd.1 (heq.symm ▸ List.getElem_mem i'.isLt)
          | succ j' => exact congrArg Fin.succ (ih hnd.2 heq)

private theorem restrictTasks_intersecting_unit_gap (I : TreePackingInst)
    (hsf : I.IsSingletonFeasible) {x : Fin I.n → Rat} (hx : CompactLPFeasible I x)
    {S : Fin I.n → Bool} {r : Fin (I.m + 1)} (hint : ∀ i, S i = true → I.spansVert i r = true) :
    ∃ M : Fin I.n → Bool, (∀ i, M i = true → S i = true) ∧ I.FeasibleSubset M ∧
      ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) ≤
        ((4 * I.k + 1 : Nat) : Rat) * (maskCard M : Rat) := by
  let L := (List.finRange I.n).filter S
  let IS := restrictTasks I S
  let emb : Fin IS.n → Fin I.n := fun t => L[t.val]'(t.isLt)
  have hLnd : L.Nodup := (List.nodup_finRange I.n).filter S
  have hLmem : ∀ t : Fin IS.n, S (emb t) = true := fun t => (List.mem_filter.mp (List.getElem_mem t.isLt)).2
  have hemb_inj : ∀ {t₁ t₂ : Fin IS.n}, emb t₁ = emb t₂ → t₁ = t₂ := fun {t₁ t₂} h =>
    nodup_getElem_inj hLnd h
  have hSum : ∀ f : Fin I.n → Rat,
      ratListSum (List.finRange IS.n) (fun t => f (emb t)) =
        ratListSum (List.finRange I.n) (fun i => if S i then f i else 0) := fun f => by
    change ratListSum (List.finRange L.length) (fun t => f L[t]) = _
    rw [ratListSum_finRange_get, ratListSum_filter]
  let xS : Fin IS.n → Rat := fun t => x (emb t)
  have hxS : CompactLPFeasible IS xS :=
    { x_nonneg := fun t => hx.x_nonneg (emb t)
      x_le_one := fun t => hx.x_le_one (emb t)
      cap_le := fun e => by
        have h1 := hSum (fun i => if I.span i e then I.demand i * x i else 0)
        change ratListSum (List.finRange IS.n)
          (fun t => if I.span (emb t) e then I.demand (emb t) * x (emb t) else 0) ≤ I.cap e
        rw [h1]
        exact Rat.le_trans (ratListSum_le_ratListSum fun i _ => by
          cases S i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases I.span i e
            · exact Rat.le_refl
            · exact Rat.mul_nonneg (I.demand_nonneg i) (hx.x_nonneg i)
          · exact Rat.le_refl) (hx.cap_le e)
      blocking_le := fun t0 v a hv ha => by
        have hblk : ∀ t : Fin IS.n, IS.inBlockingSet t0 v a t = I.inBlockingSet (emb t0) v a (emb t) := fun t => by
          unfold TreePackingInst.inBlockingSet
          have hdec : decide (t = t0) = decide (emb t = emb t0) := by
            by_cases h : t = t0
            · simp [h]
            · have hne : emb t ≠ emb t0 := fun h' => h (hemb_inj h')
              simp [h, hne]
          rw [hdec]; rfl
        have heq : ratListSum (List.finRange IS.n) (fun t => if IS.inBlockingSet t0 v a t then xS t else 0) =
            ratListSum (List.finRange I.n) (fun i =>
              if S i then (if I.inBlockingSet (emb t0) v a i then x i else 0) else 0) := by
          rw [← hSum]; exact ratListSum_congr fun t _ => by rw [hblk t]
        rw [heq]
        exact Rat.le_trans (ratListSum_le_ratListSum fun i _ => by
          cases S i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases I.inBlockingSet (emb t0) v a i
            · exact Rat.le_refl
            · exact hx.x_nonneg i
          · exact Rat.le_refl) (hx.blocking_le (emb t0) v a hv ha) }
  have hres := theorem20_kTreePacking_intersecting_unit IS
    (fun t e hsp => hsf (emb t) e hsp) (fun _ => rfl) (fun t => hint (emb t) (hLmem t)) hxS
  let M' := (greedyRun IS).S
  let M : Fin I.n → Bool := fun i => (List.finRange IS.n).any (fun t => M' t && (emb t == i))
  have hM_sub : ∀ i, M i = true → S i = true := fun i hi => by
    rcases List.any_eq_true.mp hi with ⟨t, _, ht⟩; rw [Bool.and_eq_true] at ht
    rw [← eq_of_beq ht.2]; exact hLmem t
  have hM_get : ∀ t : Fin IS.n, M (emb t) = M' t := fun t => by
    apply Bool.eq_iff_iff.mpr; constructor
    · intro h; rcases List.any_eq_true.mp h with ⟨t', _, ht'⟩; rw [Bool.and_eq_true] at ht'
      exact (hemb_inj (eq_of_beq ht'.2)) ▸ ht'.1
    · intro h; exact List.any_eq_true.mpr ⟨t, List.mem_finRange t, by simp [h]⟩
  have hM_feas : I.FeasibleSubset M := fun e => by
    have hload : I.subsetLoad M e = IS.subsetLoad M' e := by
      unfold TreePackingInst.subsetLoad
      have h1 := hSum (fun i => if M i && I.span i e then I.demand i else 0)
      have h2 : ratListSum (List.finRange I.n) (fun i => if M i && I.span i e then I.demand i else 0) =
          ratListSum (List.finRange I.n) (fun i => if S i then (if M i && I.span i e then I.demand i else 0) else 0) :=
        ratListSum_congr fun i _ => by
          cases hMi : M i
          · cases S i <;> simp
          · simp [hM_sub i hMi]
      rw [h2, ← h1]; exact ratListSum_congr fun t _ => by
        change _ = (if M' t && I.span (emb t) e then I.demand (emb t) else 0); rw [hM_get t]
    rw [hload]; exact hres.1 e
  have hM_card : (maskCard M : Rat) = (maskCard M' : Rat) := by
    rw [maskCard_ratCast, maskCard_ratCast]
    have h2 : ratListSum (List.finRange I.n) (fun i => if M i then (1 : Rat) else 0) =
        ratListSum (List.finRange I.n) (fun i => if S i then (if M i then (1 : Rat) else 0) else 0) :=
      ratListSum_congr fun i _ => by cases hMi : M i; cases S i <;> simp; simp [hM_sub i hMi]
    rw [h2, ← hSum]; exact ratListSum_congr fun t _ => by rw [hM_get t]
  refine ⟨M, hM_sub, hM_feas, ?_⟩
  have hobj : IS.lpObj xS = ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) := by
    rw [IS.lpObj_unit (fun _ => rfl)]; exact hSum x
  have htot : IS.totalWeight M' = (maskCard M : Rat) := by rw [IS.totalWeight_unit (fun _ => rfl), hM_card]
  have hle := hres.2.1; rw [hobj, htot] at hle; exact hle

/-- **Theorem 5 (Generalized to `k-TreePacking`):** If `I` is singleton-feasible and `x` is
`Compact-LP`-feasible, then `x / (4 * I.k + 1)` is `Rank-LP`-feasible. -/
theorem theorem5_compactLP_to_rankLP (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {x : Fin I.n → Rat} (hx : CompactLPFeasible I x) :
    RankLPFeasible I (fun i => x i / ((4 * I.k + 1 : Nat) : Rat)) := by
  let α : Rat := ((4 * I.k + 1 : Nat) : Rat)
  have hα_pos : 0 < α := Rat.natCast_pos.mpr (by omega)
  have h1_le_α : (1 : Rat) ≤ α := by rw [← rat_one_cast]; exact Rat.natCast_le_natCast.mpr (by omega)
  refine { x_nonneg := fun i => rat_div_nonneg (hx.x_nonneg i) (Rat.le_of_lt hα_pos)
           x_le_one := fun i => (rat_div_le_iff hα_pos).mpr
             (by rw [Rat.one_mul]; exact Rat.le_trans (hx.x_le_one i) h1_le_α)
           cap_le := fun e => ?_
           rank_le := fun S ⟨r, hr⟩ => ?_ }
  · refine Rat.le_trans (ratListSum_le_ratListSum fun i _ => ?_) (hx.cap_le e)
    cases I.span i e
    · exact Rat.le_refl
    · exact Rat.mul_le_mul_of_nonneg_left
        ((rat_div_le_iff hα_pos).mpr (by
          simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left h1_le_α (hx.x_nonneg i)))
        (I.demand_nonneg i)
  · obtain ⟨M, hsub, hfeas, hle⟩ := restrictTasks_intersecting_unit_gap I hsf hx hr
    have hdiv : ratListSum (List.finRange I.n) (fun i => if S i then x i / α else 0) =
        ratListSum (List.finRange I.n) (fun i => if S i then x i else 0) / α := by
      simp only [Rat.div_def]; rw [ratListSum_mul_right]
      exact ratListSum_congr fun i _ => by cases S i <;> simp
    rw [hdiv, rat_div_le_iff hα_pos, Rat.mul_comm]
    exact Rat.le_trans hle (Rat.mul_le_mul_of_nonneg_left
      (Rat.natCast_le_natCast.mpr (I.le_rank_of_feasible hsub hfeas)) (Rat.le_of_lt hα_pos))

/-- **Theorem 5 (`Section 3`, `UFP-tree`):** Every `Compact-LP`-feasible `x` on a
singleton-feasible `UFP-tree` instance satisfies `x / 9 ∈ Rank-LP`. -/
theorem theorem5_ufp_compactLP_to_rankLP (U : UFPTreeInst)
    (hsf : U.toTreePacking.IsSingletonFeasible) {x : Fin U.n → Rat}
    (hx : CompactLPFeasible U.toTreePacking x) :
    RankLPFeasible U.toTreePacking (fun i => x i / 9) :=
  theorem5_compactLP_to_rankLP U.toTreePacking hsf hx

/-- A convex rooted subtree `V` of `T` with top ancestor root `r0`. -/
def IsConvexSubtree {m : Nat} (T : RootedTree m) (V : Fin (m + 1) → Bool) (r0 : Fin (m + 1)) : Prop :=
  V r0 = true ∧ (∀ v, V v = true → T.isAnc r0 v = true) ∧
  ∀ u v, V u = true → V v = true → ∀ e, T.edgeInPath u v e = true →
    V (T.parent e) = true ∧ V e.succ = true

private theorem exists_child_anc {m : Nat} (T : RootedTree m) {u w : Fin (m + 1)}
    (hanc : T.isAnc u w = true) (hne : w ≠ u) :
    ∃ e : Fin m, T.parent e = u ∧ T.isAnc e.succ w = true := by
  induction hw : w.val using Nat.strongRecOn generalizing w with
  | ind k ih =>
      have hpos : 0 < w.val := by
        have hle := T.isAnc_le hanc
        by_cases h0 : w.val = 0
        · exfalso; exact hne (Fin.ext (by omega))
        · omega
      let ew : Fin m := ⟨w.val - 1, by have := w.isLt; omega⟩
      have hews : ew.succ = w := Fin.ext (by simp [ew]; omega)
      rw [T.isAnc_ne_pos (Ne.symm hne) hpos] at hanc
      change T.isAnc u (T.parent ew) = true at hanc
      by_cases hpar : T.parent ew = u
      · exact ⟨ew, hpar, hews ▸ T.isAnc_refl w⟩
      · obtain ⟨e, hp, ha⟩ := ih (T.parent ew).val (hw ▸ T.parent_up_lt w hpos) (w := T.parent ew) hanc hpar rfl
        exact ⟨e, hp, T.isAnc_trans ha (hews ▸ T.isAnc_parent ew)⟩

private theorem maskCard_split_bool {n : Nat} (p q : Fin n → Bool) :
    maskCard p = maskCard (fun i => p i && q i) + maskCard (fun i => p i && !q i) := by
  apply Rat.natCast_inj.mp; rw [Rat.natCast_add, maskCard_ratCast, maskCard_ratCast, maskCard_ratCast, ← ratListSum_add]
  exact ratListSum_congr fun i _ => by cases p i <;> cases q i <;> simp [Rat.add_zero, Rat.zero_add]

private theorem exists_weighted_centroid {m : Nat} (T : RootedTree m) (V W : Fin (m + 1) → Bool)
    {r0 : Fin (m + 1)} (hconv : IsConvexSubtree T V r0)
    (hN : 3 ≤ maskCard (fun v => V v && W v)) :
    let s := maskCard (fun v => V v && W v) - 1
    ∃ vStar : Fin (m + 1), V vStar = true ∧
      (∀ e : Fin m, T.parent e = vStar → V e.succ = true →
        maskCard (fun v => V v && T.isAnc e.succ v && W v) ≤ (s + 1) / 2) ∧
      (vStar ≠ r0 → maskCard (fun v => V v && !T.isAnc vStar v && W v) ≤ s / 2) := by
  intro s
  let subWt (u : Fin (m + 1)) : Nat := maskCard (fun v => V v && T.isAnc u v && W v)
  have hwalk : ∀ d u, (m + 1) - u.val ≤ d → V u = true → (u ≠ r0 → (s + 1) / 2 < subWt u) →
      ∃ vStar, V vStar = true ∧
        (∀ e : Fin m, T.parent e = vStar → V e.succ = true → subWt e.succ ≤ (s + 1) / 2) ∧
        (vStar ≠ r0 → maskCard (fun v => V v && !T.isAnc vStar v && W v) ≤ s / 2) := by
    intro d; induction d with
    | zero => intro u hd _ _; have := u.isLt; omega
    | succ d ih =>
        intro u hd hVu hgt
        by_cases hch : ∃ e : Fin m, T.parent e = u ∧ V e.succ = true ∧ (s + 1) / 2 < subWt e.succ
        · rcases hch with ⟨e, hpe, hVe, hlt⟩
          have hult : u.val < e.succ.val := by rw [← hpe]; exact T.parent_lt e
          have := e.succ.isLt
          exact ih e.succ (by omega) hVe (fun _ => hlt)
        · refine ⟨u, hVu, fun e hpe hVe => by
            by_cases h : (s + 1) / 2 < subWt e.succ
            · exact absurd ⟨e, hpe, hVe, h⟩ hch
            · omega, fun hne => ?_⟩
          have hsp := maskCard_split_bool (fun v => V v && W v) (T.isAnc u)
          have h1 : maskCard (fun v => V v && W v && T.isAnc u v) = subWt u := by
            apply Rat.natCast_inj.mp; rw [maskCard_ratCast, maskCard_ratCast]
            exact ratListSum_congr fun v _ => by cases V v <;> cases W v <;> cases T.isAnc u v <;> rfl
          have h2 : maskCard (fun v => V v && W v && !T.isAnc u v) =
              maskCard (fun v => V v && !T.isAnc u v && W v) := by
            apply Rat.natCast_inj.mp; rw [maskCard_ratCast, maskCard_ratCast]
            exact ratListSum_congr fun v _ => by cases V v <;> cases W v <;> cases T.isAnc u v <;> rfl
          have hgtu := hgt hne; omega
  exact hwalk (m + 1) r0 (by omega) hconv.1 (fun h => absurd rfl h)

/-- **Repaired Appendix A.2 + A.3 (`[FG15-E1]`):** For any vertex weight mask `W` covering all
task terminals, every unit-weight subset `Act` satisfies `∑_{i ∈ Act} x_i ≤ (4k+1) * phiLog2(|W|-1) * |M|`. -/
theorem unit_weighted_centroid_gap (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {x : Fin I.n → Rat} (hx : CompactLPFeasible I x) (W : Fin (I.m + 1) → Bool)
    (hW : ∀ i a, a ∈ I.terminals i → W a = true) (B : Fin I.n → Bool) :
    ∃ M : Fin I.n → Bool, (∀ i, M i = true → B i = true) ∧ I.FeasibleSubset M ∧
      ratListSum (List.finRange I.n) (fun i => if B i then x i else 0) ≤
        ((4 * I.k + 1 : Nat) : Rat) * (phiLog2 (maskCard W - 1) : Rat) * (maskCard M : Rat) := by
  let α : Rat := ((4 * I.k + 1 : Nat) : Rat)
  have hα_ge1 : (1 : Rat) ≤ α := by rw [← rat_one_cast]; exact Rat.natCast_le_natCast.mpr (by omega)
  have hα_nn : 0 ≤ α := Rat.natCast_nonneg
  have hrec : ∀ s : Nat, ∀ (V : Fin (I.m + 1) → Bool) (r0 : Fin (I.m + 1)) (Act : Fin I.n → Bool),
      IsConvexSubtree I.tree V r0 →
      maskCard (fun v => V v && W v) - 1 ≤ s →
      (∀ i, Act i = true → ∀ a ∈ I.terminals i, V a = true) →
      ∃ M : Fin I.n → Bool, (∀ i, M i = true → Act i = true) ∧ I.FeasibleSubset M ∧
        ratListSum (List.finRange I.n) (fun i => if Act i then x i else 0) ≤
          α * (phiLog2 s : Rat) * (maskCard M : Rat) := by
    intro s; induction s using Nat.strongRecOn with
    | ind s ih =>
        intro V r0 Act hconv hwt hActV
        let VW : Fin (I.m + 1) → Bool := fun v => V v && W v
        have hphi_pos : (1 : Rat) ≤ (phiLog2 s : Rat) := Rat.natCast_le_natCast.mpr (phiLog2_pos s)
        by_cases hN2 : maskCard VW ≤ 2
        · match hlist : (List.finRange (I.m + 1)).filter VW with
          | [] =>
              refine ⟨fun _ => false, fun _ h => Bool.noConfusion h, fun e => by
                have hz : I.subsetLoad (fun _ => false) e = 0 := ratListSum_eq_zero_of_forall fun _ _ => rfl
                rw [hz]; exact I.cap_nonneg e, ?_⟩
              have hz : ratListSum (List.finRange I.n) (fun i => if Act i then x i else 0) = 0 :=
                ratListSum_eq_zero_of_forall fun i _ => by
                  cases hAi : Act i
                  · rfl
                  · exfalso
                    cases ht : I.terminals i with
                    | nil => exact I.terminals_nonempty i ht
                    | cons a _ =>
                        have ha : a ∈ I.terminals i := by rw [ht]; exact List.mem_cons_self
                        have hm : a ∈ (List.finRange (I.m + 1)).filter VW :=
                          List.mem_filter.mpr ⟨List.mem_finRange a, by simp [VW, hActV i hAi a ha, hW i a ha]⟩
                        rw [hlist] at hm; cases hm
              rw [hz, maskCard_empty, rat_zero_cast, Rat.mul_zero]; exact Rat.le_refl
          | [w1] =>
              have hall_w1 : ∀ i, Act i = true → I.spansVert i w1 = true := fun i hAi => by
                cases ht : I.terminals i with
                | nil => exact absurd ht (I.terminals_nonempty i)
                | cons a _ =>
                    have ha : a ∈ I.terminals i := by rw [ht]; exact List.mem_cons_self
                    have hm : a ∈ (List.finRange (I.m + 1)).filter VW :=
                      List.mem_filter.mpr ⟨List.mem_finRange a, by simp [VW, hActV i hAi a ha, hW i a ha]⟩
                    rw [hlist, List.mem_singleton] at hm; subst hm
                    exact I.tree.vertInSubtree_of_mem ha
              obtain ⟨M, hsub, hfeas, hle⟩ := restrictTasks_intersecting_unit_gap I hsf hx hall_w1
              refine ⟨M, hsub, hfeas, Rat.le_trans hle ?_⟩
              rw [Rat.mul_assoc]; refine Rat.mul_le_mul_of_nonneg_left ?_ hα_nn
              simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hphi_pos Rat.natCast_nonneg
          | [w1, w2] =>
              let Act1 : Fin I.n → Bool := fun i => Act i && I.spansVert i w1
              let Act2 : Fin I.n → Bool := fun i => Act i && !I.spansVert i w1
              obtain ⟨M1, hM1_sub, hM1_feas, hM1_le⟩ := restrictTasks_intersecting_unit_gap I hsf hx
                (S := Act1) (r := w1) (fun i hi => (Bool.and_eq_true _ _ |>.mp hi).2)
              have hAct2_empty : ∀ i, Act2 i = true → ∀ e, I.span i e = false := fun i h2 e => by
                rw [Bool.and_eq_true, Bool.not_eq_true'] at h2
                cases hsp : I.span i e
                · rfl
                · exfalso; unfold TreePackingInst.span RootedTree.edgeInSubtree at hsp
                  rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hsp
                  rcases hsp with ⟨⟨a, ha, haT⟩, ⟨b, hb, hbF⟩⟩
                  have honly : ∀ t ∈ I.terminals i, t = w2 := fun t ht => by
                    have hm : t ∈ (List.finRange (I.m + 1)).filter VW :=
                      List.mem_filter.mpr ⟨List.mem_finRange t, by simp [VW, hActV i h2.1 t ht, hW i t ht]⟩
                    rw [hlist] at hm; rcases List.mem_cons.mp hm with rfl | hm2
                    · have hvw : I.spansVert i t = true := I.tree.vertInSubtree_of_mem ht
                      rw [hvw] at h2; cases h2.2
                    · exact List.mem_singleton.mp hm2
                  rw [honly a ha] at haT; rw [honly b hb] at hbF; rw [haT] at hbF; cases hbF
              let M : Fin I.n → Bool := fun i => M1 i || Act2 i
              have hM_sub : ∀ i, M i = true → Act i = true := fun i hi => by
                rcases Bool.or_eq_true _ _ |>.mp hi with h1 | h2
                · exact (Bool.and_eq_true _ _ |>.mp (hM1_sub i h1)).1
                · exact (Bool.and_eq_true _ _ |>.mp h2).1
              have hM_feas : I.FeasibleSubset M := fun e => by
                have heq : I.subsetLoad M e = I.subsetLoad M1 e :=
                  ratListSum_congr fun i _ => by
                    cases h2 : Act2 i
                    · simp [M, h2]
                    · simp [M, hAct2_empty i h2 e]
                rw [heq]; exact hM1_feas e
              have hM_card : (maskCard M : Rat) = (maskCard M1 : Rat) + (maskCard Act2 : Rat) := by
                rw [maskCard_ratCast, maskCard_ratCast, maskCard_ratCast, ← ratListSum_add]
                refine ratListSum_congr fun i _ => ?_
                cases h1 : M1 i <;> cases h2 : Act2 i
                · simp [M, h1, h2, Rat.add_zero]
                · simp [M, h1, h2, Rat.zero_add]
                · simp [M, h1, h2, Rat.add_zero]
                · exfalso
                  have h1' := (Bool.and_eq_true _ _ |>.mp (hM1_sub i h1)).2
                  have h2' := (Bool.and_eq_true _ _ |>.mp h2).2
                  rw [h1'] at h2'; cases h2'
              have hAct_split : ratListSum (List.finRange I.n) (fun i => if Act i then x i else 0) =
                  ratListSum (List.finRange I.n) (fun i => if Act1 i then x i else 0) +
                  ratListSum (List.finRange I.n) (fun i => if Act2 i then x i else 0) := by
                rw [← ratListSum_add]; refine ratListSum_congr fun i _ => ?_
                cases hA : Act i <;> cases hS : I.spansVert i w1
                · simp [Act1, Act2, hA, hS, Rat.add_zero]
                · simp [Act1, Act2, hA, hS, Rat.add_zero]
                · simp [Act1, Act2, hA, hS, Rat.zero_add]
                · simp [Act1, Act2, hA, hS, Rat.add_zero]
              have h2_le : ratListSum (List.finRange I.n) (fun i => if Act2 i then x i else 0) ≤
                  α * (maskCard Act2 : Rat) := by
                have h1 : ratListSum (List.finRange I.n) (fun i => if Act2 i then x i else 0) ≤
                    (maskCard Act2 : Rat) := by
                  rw [maskCard_ratCast]; exact ratListSum_le_ratListSum fun i _ => by
                    cases Act2 i
                    · exact Rat.le_refl
                    · exact hx.x_le_one i
                exact Rat.le_trans h1 (by
                  simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hα_ge1 Rat.natCast_nonneg)
              refine ⟨M, hM_sub, hM_feas, ?_⟩
              rw [hAct_split]; have hsum := rat_add_le_add hM1_le h2_le
              rw [← Rat.mul_add, ← hM_card] at hsum
              exact Rat.le_trans hsum (by
                rw [Rat.mul_assoc]; refine Rat.mul_le_mul_of_nonneg_left ?_ hα_nn
                simpa [Rat.one_mul] using Rat.mul_le_mul_of_nonneg_right hphi_pos Rat.natCast_nonneg)
          | _ :: _ :: _ :: _ =>
              exfalso; have hlen : ((List.finRange (I.m + 1)).filter VW).length = maskCard VW := by
                unfold maskCard; rw [List.countP_eq_length_filter]
              rw [hlist] at hlen; simp at hlen; omega
        · have hVW : maskCard VW = maskCard (fun v => V v && W v) := rfl
          have hN3 : 3 ≤ maskCard (fun v => V v && W v) := by omega
          have hs2 : 2 ≤ s := by omega
          obtain ⟨vStar, hVv, hch_wt, hup_wt⟩ := exists_weighted_centroid I.tree V W hconv hN3
          let ActV : Fin I.n → Bool := fun i => Act i && I.spansVert i vStar
          obtain ⟨Mv, hMv_sub, hMv_feas, hMv_le⟩ := restrictTasks_intersecting_unit_gap I hsf hx
            (S := ActV) (r := vStar) (fun i hi => (Bool.and_eq_true _ _ |>.mp hi).2)
          let childEdges := (List.finRange I.m).filter (fun e => (I.tree.parent e == vStar) && V e.succ)
          have hconv_child : ∀ e ∈ childEdges,
              IsConvexSubtree I.tree (fun w => V w && I.tree.isAnc e.succ w) e.succ := by
            intro e he; have hef := (List.mem_filter.mp he).2; rw [Bool.and_eq_true] at hef
            refine ⟨by simp [hef.2, I.tree.isAnc_refl], fun v hv => (Bool.and_eq_true _ _ |>.mp hv).2,
              fun u v hu hv e' hp => ?_⟩
            rw [Bool.and_eq_true] at hu hv
            obtain ⟨hVp, hVs⟩ := hconv.2.2 u v hu.1 hv.1 e' hp
            have hanc_both : ∀ a b, I.tree.isAnc e.succ a = true → I.tree.isAnc e.succ b = true →
                I.tree.isAnc e'.succ a = true → I.tree.isAnc e'.succ b = false →
                I.tree.isAnc e.succ (I.tree.parent e') = true ∧ I.tree.isAnc e.succ e'.succ = true := by
              intro a b ha hb hpa hpb
              rcases I.tree.isAnc_total_of_common ha hpa with h1 | h2
              · have hne : e.succ ≠ e'.succ := fun eq => by rw [eq] at hb; rw [hb] at hpb; cases hpb
                exact ⟨((I.tree.isAnc_succ_iff e.succ e').mp h1).resolve_left hne, h1⟩
              · exfalso; rw [I.tree.isAnc_trans h2 hb] at hpb; cases hpb
            unfold RootedTree.edgeInPath at hp
            cases h1 : I.tree.isAnc e'.succ u <;> cases h2 : I.tree.isAnc e'.succ v
            all_goals simp [h1, h2] at hp
            · obtain ⟨a1, a2⟩ := hanc_both v u hv.2 hu.2 h2 h1; exact ⟨by simp [hVp, a1], by simp [hVs, a2]⟩
            · obtain ⟨a1, a2⟩ := hanc_both u v hu.2 hv.2 h1 h2; exact ⟨by simp [hVp, a1], by simp [hVs, a2]⟩
          have hchild_rec : ∀ e ∈ childEdges, ∃ Me : Fin I.n → Bool,
              (∀ i, Me i = true → Act i = true ∧ (!I.spansVert i vStar) = true ∧
                ∀ a ∈ I.terminals i, I.tree.isAnc e.succ a = true) ∧
              I.FeasibleSubset Me ∧
              ratListSum (List.finRange I.n) (fun i =>
                if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
                then x i else 0) ≤ α * (phiLog2 (s / 2) : Rat) * (maskCard Me : Rat) := by
            intro e he; have hef := (List.mem_filter.mp he).2; rw [Bool.and_eq_true] at hef
            let Ve := fun w => V w && I.tree.isAnc e.succ w
            let Acte := fun i => Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
            have hwt_e : maskCard (fun w => Ve w && W w) - 1 ≤ s / 2 := by
              have hle := hch_wt e (eq_of_beq hef.1) hef.2
              have heq_e : maskCard (fun w => Ve w && W w) =
                  maskCard (fun w => V w && I.tree.isAnc e.succ w && W w) := rfl
              omega
            obtain ⟨Me, hsub, hfeas, hle⟩ := ih (s / 2) (by omega) Ve e.succ Acte (hconv_child e he) hwt_e
              (fun i hi a ha => by
                rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hi
                simp [Ve, hActV i hi.1.1 a ha, hi.2 a ha])
            refine ⟨Me, ?_, hfeas, hle⟩
            intro i hi; have h := hsub i hi; dsimp only [Acte] at h
            rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
            exact ⟨h.1.1, h.1.2, h.2⟩
          have hup_rec : ∃ Mup : Fin I.n → Bool,
              (∀ i, Mup i = true → Act i = true ∧ (!I.spansVert i vStar) = true ∧
                ∀ a ∈ I.terminals i, (!I.tree.isAnc vStar a) = true) ∧
              I.FeasibleSubset Mup ∧
              ratListSum (List.finRange I.n) (fun i =>
                if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => !I.tree.isAnc vStar a)
                then x i else 0) ≤ α * (phiLog2 (s / 2) : Rat) * (maskCard Mup : Rat) := by
            by_cases hvr : vStar = r0
            · refine ⟨fun _ => false, fun _ h => Bool.noConfusion h, fun e => by
                have hz : I.subsetLoad (fun _ => false) e = 0 := ratListSum_eq_zero_of_forall fun _ _ => rfl
                rw [hz]; exact I.cap_nonneg e, ?_⟩
              have hz : ratListSum (List.finRange I.n) (fun i =>
                  if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => !I.tree.isAnc vStar a)
                  then x i else 0) = 0 := ratListSum_eq_zero_of_forall fun i _ => by
                cases hAi : Act i
                · rfl
                · obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (I.terminals_nonempty i)
                  have hanc : I.tree.isAnc vStar a = true := by rw [hvr]; exact hconv.2.1 a (hActV i hAi a ha)
                  have hfalse : (I.terminals i).all (fun t => !I.tree.isAnc vStar t) = false := by
                    cases hc : (I.terminals i).all (fun t => !I.tree.isAnc vStar t)
                    · rfl
                    · have := List.all_eq_true.mp hc a ha; rw [hanc] at this; cases this
                  simp only [hfalse, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
              rw [hz, maskCard_empty, rat_zero_cast, Rat.mul_zero]; exact Rat.le_refl
            · let Vup := fun w => V w && !I.tree.isAnc vStar w
              have hconv_up : IsConvexSubtree I.tree Vup r0 := by
                have hnr : I.tree.isAnc vStar r0 = false := by
                  cases hc : I.tree.isAnc vStar r0
                  · rfl
                  · exact absurd (I.tree.isAnc_antisymm hc (hconv.2.1 vStar hVv)) hvr
                refine ⟨by simp [Vup, hconv.1, hnr], fun v hv => hconv.2.1 v (Bool.and_eq_true _ _ |>.mp hv).1,
                  fun u v hu hv e' hp => ?_⟩
                rw [Bool.and_eq_true, Bool.not_eq_true'] at hu hv
                obtain ⟨hVp, hVs⟩ := hconv.2.2 u v hu.1 hv.1 e' hp
                have hnf : I.tree.isAnc vStar e'.succ = false := by
                  cases hc : I.tree.isAnc vStar e'.succ
                  · rfl
                  · exfalso; unfold RootedTree.edgeInPath at hp
                    cases h1 : I.tree.isAnc e'.succ u <;> cases h2 : I.tree.isAnc e'.succ v
                    all_goals simp [h1, h2] at hp
                    · rw [I.tree.isAnc_trans hc h2] at hv; cases hv.2
                    · rw [I.tree.isAnc_trans hc h1] at hu; cases hu.2
                have hnp : I.tree.isAnc vStar (I.tree.parent e') = false := by
                  cases hc : I.tree.isAnc vStar (I.tree.parent e')
                  · rfl
                  · rw [I.tree.isAnc_trans hc (I.tree.isAnc_parent e')] at hnf; cases hnf
                exact ⟨by simp [Vup, hVp, hnp], by simp [Vup, hVs, hnf]⟩
              let Actup := fun i =>
                Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => !I.tree.isAnc vStar a)
              have hwt_up : maskCard (fun w => Vup w && W w) - 1 ≤ s / 2 := by
                have hle := hup_wt hvr
                have heq_u : maskCard (fun w => Vup w && W w) =
                    maskCard (fun w => V w && !I.tree.isAnc vStar w && W w) := rfl
                omega
              obtain ⟨Mup, hsub, hfeas, hle⟩ := ih (s / 2) (by omega) Vup r0 Actup hconv_up hwt_up
                (fun i hi a ha => by
                  rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at hi
                  simp [Vup, hActV i hi.1.1 a ha, hi.2 a ha])
              refine ⟨Mup, ?_, hfeas, hle⟩
              intro i hi; have h := hsub i hi; dsimp only [Actup] at h
              rw [Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
              exact ⟨h.1.1, h.1.2, h.2⟩
          obtain ⟨Mup, hMup_sub, hMup_feas, hMup_le⟩ := hup_rec
          let getMe : Fin I.m → (Fin I.n → Bool) := fun e =>
            if he : e ∈ childEdges then Classical.choose (hchild_rec e he) else fun _ => false
          have hgetMe : ∀ e (he : e ∈ childEdges),
              (∀ i, getMe e i = true → Act i = true ∧ (!I.spansVert i vStar) = true ∧
                ∀ a ∈ I.terminals i, I.tree.isAnc e.succ a = true) ∧
              I.FeasibleSubset (getMe e) ∧
              ratListSum (List.finRange I.n) (fun i =>
                if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
                then x i else 0) ≤ α * (phiLog2 (s / 2) : Rat) * (maskCard (getMe e) : Rat) := fun e he => by
            simp only [getMe, he, ↓reduceDIte]; exact Classical.choose_spec (hchild_rec e he)
          have hdisj_ch : ∀ {e1 e2 : Fin I.m}, e1 ∈ childEdges → e2 ∈ childEdges → e1 ≠ e2 →
              ∀ w, I.tree.isAnc e1.succ w = true → I.tree.isAnc e2.succ w = false := by
            intro e1 e2 h1 h2 hne w ha1; cases ha2 : I.tree.isAnc e2.succ w
            · rfl
            · exfalso
              have hp1 : I.tree.parent e1 = vStar :=
                eq_of_beq ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h1).2).1)
              have hp2 : I.tree.parent e2 = vStar :=
                eq_of_beq ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h2).2).1)
              rcases I.tree.isAnc_total_of_common ha1 ha2 with hc | hc
              · rw [I.tree.isAnc_succ_eq_parent hne, hp2, ← hp1] at hc
                have := I.tree.isAnc_le hc; have := I.tree.parent_lt e1; simp at *; omega
              · rw [I.tree.isAnc_succ_eq_parent (Ne.symm hne), hp1, ← hp2] at hc
                have := I.tree.isAnc_le hc; have := I.tree.parent_lt e2; simp at *; omega
          have hspan_in_sub : ∀ {i : Fin I.n} {u : Fin (I.m + 1)} {e' : Fin I.m},
              (∀ a ∈ I.terminals i, I.tree.isAnc u a = true) → I.span i e' = true →
              I.tree.isAnc u e'.succ = true := by
            intro i u e' hall hsp; unfold TreePackingInst.span RootedTree.edgeInSubtree at hsp
            rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true] at hsp
            rcases hsp with ⟨⟨a, ha, haT⟩, ⟨b, hb, hbF⟩⟩
            rcases I.tree.isAnc_total_of_common (hall a ha) haT with h1 | h2
            · exact h1
            · exfalso; rw [I.tree.isAnc_trans h2 (hall b hb)] at hbF; cases hbF
          have hspan_in_up : ∀ {i : Fin I.n} {e' : Fin I.m},
              (∀ a ∈ I.terminals i, (!I.tree.isAnc vStar a) = true) → I.span i e' = true →
              I.tree.isAnc vStar e'.succ = false := by
            intro i e' hall hsp; cases hc : I.tree.isAnc vStar e'.succ
            · rfl
            · exfalso; unfold TreePackingInst.span RootedTree.edgeInSubtree at hsp
              rw [Bool.and_eq_true, List.any_eq_true] at hsp
              rcases hsp.1 with ⟨a, ha, haT⟩
              have := hall a ha; rw [I.tree.isAnc_trans hc haT] at this; cases this
          let Mrest : Fin I.n → Bool := fun i => Mup i || childEdges.any (fun e => getMe e i)
          have hMrest_sub : ∀ i, Mrest i = true → Act i = true := fun i hi => by
            rcases Bool.or_eq_true _ _ |>.mp hi with h1 | h2
            · exact (hMup_sub i h1).1
            · rcases List.any_eq_true.mp h2 with ⟨e, he, hMe⟩; exact (hgetMe e he).1 i hMe |>.1
          have hMrest_feas : I.FeasibleSubset Mrest := fun e' => by
            cases hc : I.tree.isAnc vStar e'.succ
            · have heq : I.subsetLoad Mrest e' = I.subsetLoad Mup e' := ratListSum_congr fun i _ => by
                cases hsp : I.span i e'
                · simp
                · have hno : childEdges.any (fun e => getMe e i) = false := by
                    cases ha : childEdges.any (fun e => getMe e i)
                    · rfl
                    · exfalso; rcases List.any_eq_true.mp ha with ⟨e, he, hMe⟩
                      have hp : I.tree.parent e = vStar :=
                        eq_of_beq ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1)
                      have h1 := hspan_in_sub ((hgetMe e he).1 i hMe).2.2 hsp
                      rw [I.tree.isAnc_trans (hp ▸ I.tree.isAnc_parent e) h1] at hc; cases hc
                  simp [Mrest, hno]
              rw [heq]; exact hMup_feas e'
            · by_cases hve : e'.succ = vStar
              · have hz : I.subsetLoad Mrest e' = 0 := ratListSum_eq_zero_of_forall fun i _ => by
                  cases hM : Mrest i
                  · simp
                  · cases hsp : I.span i e'
                    · simp
                    · exfalso
                      have hnv : I.spansVert i vStar = false := by
                        rcases Bool.or_eq_true _ _ |>.mp hM with h1 | h2
                        · have h := (hMup_sub i h1).2.1; cases hc' : I.spansVert i vStar; rfl; rw [hc'] at h; cases h
                        · rcases List.any_eq_true.mp h2 with ⟨e, he, hMe⟩
                          have h := ((hgetMe e he).1 i hMe).2.1
                          cases hc' : I.spansVert i vStar
                          · rfl
                          · rw [hc'] at h; cases h
                      have hv1 : I.spansVert i vStar = true := by
                        unfold TreePackingInst.spansVert RootedTree.vertInSubtree; rw [Bool.or_eq_true]; right
                        have hsp' : I.tree.edgeInSubtree (I.terminals i) e' = true := hsp
                        exact List.any_eq_true.mpr ⟨e', List.mem_finRange e', by simp [hsp', hve]⟩
                      rw [hv1] at hnv; cases hnv
                rw [hz]; exact I.cap_nonneg e'
              · obtain ⟨e0, hp0, ha0⟩ := exists_child_anc I.tree hc hve
                by_cases he0 : e0 ∈ childEdges
                · have heq : I.subsetLoad Mrest e' = I.subsetLoad (getMe e0) e' := ratListSum_congr fun i _ => by
                    cases hsp : I.span i e'
                    · simp
                    · have hup0 : Mup i = false := by
                        cases hm : Mup i
                        · rfl
                        · exfalso; rw [hspan_in_up (hMup_sub i hm).2.2 hsp] at hc; cases hc
                      have hch_eq : childEdges.any (fun e => getMe e i) = getMe e0 i := by
                        apply Bool.eq_iff_iff.mpr; constructor
                        · intro h; rcases List.any_eq_true.mp h with ⟨e, he, hMe⟩
                          have h1 := hspan_in_sub ((hgetMe e he).1 i hMe).2.2 hsp
                          by_cases heq0 : e = e0
                          · exact heq0 ▸ hMe
                          · exfalso; rw [hdisj_ch he he0 heq0 e'.succ h1] at ha0; cases ha0
                        · intro h; exact List.any_eq_true.mpr ⟨e0, he0, h⟩
                      simp [Mrest, hup0, hch_eq]
                  rw [heq]; exact (hgetMe e0 he0).2.1 e'
                · have hz : I.subsetLoad Mrest e' = 0 := ratListSum_eq_zero_of_forall fun i _ => by
                    cases hsp : I.span i e'
                    · simp
                    · have hup0 : Mup i = false := by
                        cases hm : Mup i
                        · rfl
                        · exfalso; rw [hspan_in_up (hMup_sub i hm).2.2 hsp] at hc; cases hc
                      have hch0 : childEdges.any (fun e => getMe e i) = false := by
                        cases ha : childEdges.any (fun e => getMe e i)
                        · rfl
                        · exfalso; rcases List.any_eq_true.mp ha with ⟨e, he, hMe⟩
                          have h1 := hspan_in_sub ((hgetMe e he).1 i hMe).2.2 hsp
                          have hp : I.tree.parent e = vStar :=
                            eq_of_beq ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1)
                          have heq0 : e = e0 := by
                            by_cases hne : e = e0
                            · exact hne
                            · exfalso; rcases I.tree.isAnc_total_of_common h1 ha0 with hle | hle
                              · rw [I.tree.isAnc_succ_eq_parent hne, hp0, ← hp] at hle
                                have := I.tree.isAnc_le hle; have := I.tree.parent_lt e; simp at *; omega
                              · rw [I.tree.isAnc_succ_eq_parent (Ne.symm hne), hp, ← hp0] at hle
                                have := I.tree.isAnc_le hle; have := I.tree.parent_lt e0; simp at *; omega
                          exact he0 (heq0 ▸ he)
                      simp [Mrest, hup0, hch0]
                  rw [hz]; exact I.cap_nonneg e'
          have hMrest_card : (maskCard Mrest : Rat) = (maskCard Mup : Rat) +
              ratListSum childEdges (fun e => (maskCard (getMe e) : Rat)) := by
            rw [maskCard_ratCast, maskCard_ratCast]
            have hsw : ratListSum childEdges (fun e => (maskCard (getMe e) : Rat)) =
                ratListSum (List.finRange I.n) (fun i =>
                  ratListSum childEdges (fun e => if getMe e i then (1 : Rat) else 0)) := by
              rw [← ratListSum_swap]; exact ratListSum_congr fun e _ => maskCard_ratCast (getMe e)
            rw [hsw, ← ratListSum_add]; refine ratListSum_congr fun i _ => ?_
            have hch_ind : ratListSum childEdges (fun e => if getMe e i then (1 : Rat) else 0) =
                if childEdges.any (fun e => getMe e i) then (1 : Rat) else 0 := by
              cases ha : childEdges.any (fun e => getMe e i)
              · exact ratListSum_eq_zero_of_forall fun e he => by
                  cases hm : getMe e i
                  · rfl
                  · exfalso; rw [List.any_eq_true.mpr ⟨e, he, hm⟩] at ha; cases ha
              · rcases List.any_eq_true.mp ha with ⟨e0, he0, hMe0⟩
                rw [ratListSum_eq_single ((List.nodup_finRange I.m).filter _) he0]
                · simp [hMe0]
                · intro e he hne; cases hm : getMe e i
                  · rfl
                  · exfalso
                    cases ht : I.terminals i with
                    | nil => exact I.terminals_nonempty i ht
                    | cons a _ =>
                        have hmem_a : a ∈ I.terminals i := by rw [ht]; exact List.mem_cons_self
                        have h1 := ((hgetMe e he).1 i hm).2.2 a hmem_a
                        have h2 := ((hgetMe e0 he0).1 i hMe0).2.2 a hmem_a
                        rw [hdisj_ch he he0 hne a h1] at h2; cases h2
            rw [hch_ind]
            cases h1 : Mup i <;> cases h2 : childEdges.any (fun e => getMe e i)
            · simp [Mrest, h1, h2, Rat.add_zero]
            · simp [Mrest, h1, h2, Rat.zero_add]
            · simp [Mrest, h1, h2, Rat.add_zero]
            · exfalso; rcases List.any_eq_true.mp h2 with ⟨e, he, hMe⟩
              cases ht : I.terminals i with
              | nil => exact I.terminals_nonempty i ht
              | cons a _ =>
                  have hmem_a : a ∈ I.terminals i := by rw [ht]; exact List.mem_cons_self
                  have hp : I.tree.parent e = vStar :=
                    eq_of_beq ((Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp he).2).1)
                  have ha1 := I.tree.isAnc_trans (hp ▸ I.tree.isAnc_parent e) (((hgetMe e he).1 i hMe).2.2 a hmem_a)
                  have ha2 := (hMup_sub i h1).2.2 a hmem_a; rw [ha1] at ha2; cases ha2
          have hAct_rest_le : ratListSum (List.finRange I.n)
              (fun i => if Act i && !I.spansVert i vStar then x i else 0) ≤
              ratListSum (List.finRange I.n) (fun i =>
                if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => !I.tree.isAnc vStar a)
                then x i else 0) +
              ratListSum childEdges (fun e => ratListSum (List.finRange I.n) (fun i =>
                if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
                then x i else 0)) := by
            rw [ratListSum_swap, ← ratListSum_add]; refine ratListSum_le_ratListSum fun i _ => ?_
            cases hAi : Act i <;> cases hsv : I.spansVert i vStar
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
              exact ratListSum_nonneg fun _ _ => Rat.le_refl
            · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
              exact ratListSum_nonneg fun _ _ => Rat.le_refl
            · simp only [Bool.true_and, Bool.not_false, ↓reduceIte]
              obtain ⟨a0, ha0⟩ := List.exists_mem_of_ne_nil _ (I.terminals_nonempty i)
              have ha0_ne : a0 ≠ vStar := fun eq => by
                have hv0 : I.spansVert i vStar = true := eq ▸ I.tree.vertInSubtree_of_mem ha0
                rw [hv0] at hsv; cases hsv
              cases hanc0 : I.tree.isAnc vStar a0
              · have hall_up : (I.terminals i).all (fun a => !I.tree.isAnc vStar a) = true := by
                  rw [List.all_eq_true]; intro a ha; cases hca : I.tree.isAnc vStar a
                  · rfl
                  · exfalso
                    have hane : a ≠ vStar := fun eq => by
                      have hva : I.spansVert i vStar = true := eq ▸ I.tree.vertInSubtree_of_mem ha
                      rw [hva] at hsv; cases hsv
                    obtain ⟨e, hp, hae⟩ := exists_child_anc I.tree hca hane
                    have hne0 : I.tree.isAnc e.succ a0 = false := by
                      cases hc0 : I.tree.isAnc e.succ a0
                      · rfl
                      · rw [I.tree.isAnc_trans (hp ▸ I.tree.isAnc_parent e) hc0] at hanc0; cases hanc0
                    have hsp : I.span i e = true := by
                      unfold TreePackingInst.span RootedTree.edgeInSubtree
                      rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
                      exact ⟨⟨a, ha, hae⟩, ⟨a0, ha0, by simp [hne0]⟩⟩
                    have hv : I.spansVert i vStar = true := by
                      unfold TreePackingInst.spansVert RootedTree.vertInSubtree; rw [Bool.or_eq_true]; right
                      have hsp' : I.tree.edgeInSubtree (I.terminals i) e = true := hsp
                      exact List.any_eq_true.mpr ⟨e, List.mem_finRange e, by simp [hsp', hp]⟩
                    rw [hv] at hsv; cases hsv
                simp only [hall_up, ↓reduceIte]
                have hnn : 0 ≤ ratListSum childEdges (fun e =>
                    if (I.terminals i).all (fun a => I.tree.isAnc e.succ a) then x i else 0) :=
                  ratListSum_nonneg fun e _ => by
                    cases (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
                    · exact Rat.le_refl
                    · exact hx.x_nonneg i
                simpa [Rat.add_zero] using Rat.add_le_add_left.mpr hnn
              · obtain ⟨e0, hp0, hae0⟩ := exists_child_anc I.tree hanc0 ha0_ne
                have he0_V : V e0.succ = true := by
                  have hp_a0v : I.tree.edgeInPath a0 vStar e0 = true := by
                    unfold RootedTree.edgeInPath
                    have hnv : I.tree.isAnc e0.succ vStar = false := by
                      cases hcv : I.tree.isAnc e0.succ vStar
                      · rfl
                      · have := I.tree.isAnc_le hcv; have := I.tree.parent_lt e0; rw [← hp0] at *; simp at *; omega
                    simp [hae0, hnv]
                  exact (hconv.2.2 a0 vStar (hActV i hAi a0 ha0) hVv e0 hp_a0v).2
                have he0_mem : e0 ∈ childEdges := List.mem_filter.mpr ⟨List.mem_finRange e0, by simp [hp0, he0_V]⟩
                have hall_e0 : (I.terminals i).all (fun a => I.tree.isAnc e0.succ a) = true := by
                  rw [List.all_eq_true]; intro a ha; cases hca : I.tree.isAnc e0.succ a
                  · exfalso
                    have hsp : I.span i e0 = true := by
                      unfold TreePackingInst.span RootedTree.edgeInSubtree
                      rw [Bool.and_eq_true, List.any_eq_true, List.any_eq_true]
                      exact ⟨⟨a0, ha0, hae0⟩, ⟨a, ha, by simp [hca]⟩⟩
                    have hv : I.spansVert i vStar = true := by
                      unfold TreePackingInst.spansVert RootedTree.vertInSubtree; rw [Bool.or_eq_true]; right
                      have hsp' : I.tree.edgeInSubtree (I.terminals i) e0 = true := hsp
                      exact List.any_eq_true.mpr ⟨e0, List.mem_finRange e0, by simp [hsp', hp0]⟩
                    rw [hv] at hsv; cases hsv
                  · rfl
                have h1 : x i ≤ ratListSum childEdges (fun e =>
                    if (I.terminals i).all (fun a => I.tree.isAnc e.succ a) then x i else 0) := by
                  simpa [hall_e0] using single_le_ratListSum
                    (f := fun e => if (I.terminals i).all (fun a => I.tree.isAnc e.succ a) then x i else 0)
                    (fun e _ => by cases (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
                                   · exact Rat.le_refl
                                   · exact hx.x_nonneg i) he0_mem
                have hnn0 : 0 ≤ (if (I.terminals i).all (fun a => !I.tree.isAnc vStar a) then x i else 0) := by
                  cases (I.terminals i).all (fun a => !I.tree.isAnc vStar a)
                  · exact Rat.le_refl
                  · exact hx.x_nonneg i
                simpa [Rat.zero_add] using rat_add_le_add hnn0 h1
            · simp only [Bool.true_and, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Rat.zero_add]
              exact ratListSum_nonneg fun _ _ => Rat.le_refl
          have hMrest_bound : ratListSum (List.finRange I.n)
              (fun i => if Act i && !I.spansVert i vStar then x i else 0) ≤
              α * (phiLog2 (s / 2) : Rat) * (maskCard Mrest : Rat) := by
            have hch_sum : ratListSum childEdges (fun e => ratListSum (List.finRange I.n) (fun i =>
                if Act i && !I.spansVert i vStar && (I.terminals i).all (fun a => I.tree.isAnc e.succ a)
                then x i else 0)) ≤
                α * (phiLog2 (s / 2) : Rat) * ratListSum childEdges (fun e => (maskCard (getMe e) : Rat)) := by
              rw [ratListSum_mul_left]; exact ratListSum_le_ratListSum fun e he => (hgetMe e he).2.2
            have htot := Rat.le_trans hAct_rest_le (rat_add_le_add hMup_le hch_sum)
            rwa [← Rat.mul_add, ← hMrest_card] at htot
          have hAct_split : ratListSum (List.finRange I.n) (fun i => if Act i then x i else 0) =
              ratListSum (List.finRange I.n) (fun i => if ActV i then x i else 0) +
              ratListSum (List.finRange I.n) (fun i => if Act i && !I.spansVert i vStar then x i else 0) := by
            rw [← ratListSum_add]; refine ratListSum_congr fun i _ => ?_
            cases hA : Act i <;> cases hS : I.spansVert i vStar
            · simp [ActV, hA, hS, Rat.add_zero]
            · simp [ActV, hA, hS, Rat.add_zero]
            · simp [ActV, hA, hS, Rat.zero_add]
            · simp [ActV, hA, hS, Rat.add_zero]
          have hMv_sub' : ∀ i, Mv i = true → Act i = true := fun i hi => (Bool.and_eq_true _ _ |>.mp (hMv_sub i hi)).1
          have hcombine : ∀ (Mbest : Fin I.n → Bool),
              (maskCard Mv : Rat) ≤ (maskCard Mbest : Rat) → (maskCard Mrest : Rat) ≤ (maskCard Mbest : Rat) →
              ratListSum (List.finRange I.n) (fun i => if Act i then x i else 0) ≤
                α * (phiLog2 s : Rat) * (maskCard Mbest : Rat) := by
            intro Mbest h1 h2
            have ha := Rat.le_trans hMv_le (Rat.mul_le_mul_of_nonneg_left h1 hα_nn)
            have hb := Rat.le_trans hMrest_bound
              (Rat.mul_le_mul_of_nonneg_left h2 (Rat.mul_nonneg hα_nn Rat.natCast_nonneg))
            rw [hAct_split]; have hs := rat_add_le_add ha hb
            rw [← Rat.add_mul] at hs
            have hcoeff : α + α * (phiLog2 (s / 2) : Rat) = α * (phiLog2 s : Rat) := by
              rw [phiLog2_eq_succ_half hs2, Rat.natCast_add, rat_one_cast, Rat.mul_add, Rat.mul_one]
            rwa [hcoeff] at hs
          by_cases hcmp : maskCard Mv ≤ maskCard Mrest
          · exact ⟨Mrest, hMrest_sub, hMrest_feas,
              hcombine Mrest (Rat.natCast_le_natCast.mpr hcmp) Rat.le_refl⟩
          · exact ⟨Mv, hMv_sub', hMv_feas,
              hcombine Mv Rat.le_refl (Rat.natCast_le_natCast.mpr (by omega))⟩
  have hconv_all : IsConvexSubtree I.tree (fun _ => true) 0 :=
    ⟨rfl, fun v _ => I.tree.isAnc_zero_left v, fun _ _ _ _ _ _ => ⟨rfl, rfl⟩⟩
  have hwt_all : maskCard (fun v => true && W v) - 1 ≤ maskCard W - 1 := by
    have : maskCard (fun v => true && W v) = maskCard W := rfl; omega
  exact hrec (maskCard W - 1) (fun _ => true) 0 B hconv_all hwt_all (fun _ _ _ _ => rfl)

/-- **Repaired Appendix A.2 + A.3 Combined (`[FG15-E1]`):** For any subset `B` of a
singleton-feasible `k-TreePacking` instance, `∑_{i ∈ B} x_i ≤ (4k+1) * min(phiLog2 m, phiLog2(2kn)) * |M|`. -/
theorem lemma10_unit_subset_gap (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {x : Fin I.n → Rat} (hx : CompactLPFeasible I x) (B : Fin I.n → Bool) :
    ∃ M : Fin I.n → Bool, (∀ i, M i = true → B i = true) ∧ I.FeasibleSubset M ∧
      ratListSum (List.finRange I.n) (fun i => if B i then x i else 0) ≤
        ((4 * I.k + 1 : Nat) : Rat) *
          ((min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) * (maskCard M : Rat) := by
  by_cases hmin : phiLog2 I.m ≤ phiLog2 (2 * I.k * I.n)
  · rw [Nat.min_eq_left hmin]
    have hcard : maskCard (fun _ : Fin (I.m + 1) => true) = I.m + 1 := by
      unfold maskCard; simp [List.countP_true]
    obtain ⟨M, hsub, hfeas, hle⟩ := unit_weighted_centroid_gap I hsf hx (fun _ => true) (fun _ _ _ => rfl) B
    rw [hcard] at hle; exact ⟨M, hsub, hfeas, by simpa using hle⟩
  · rw [Nat.min_eq_right (by omega)]
    let W : Fin (I.m + 1) → Bool := fun v => (List.finRange I.n).any (fun i => (I.terminals i).any (fun a => a == v))
    have hW_card : maskCard W ≤ 2 * I.k * I.n := by
      let L := (List.finRange I.n).flatMap I.terminals
      have hsub : ∀ v ∈ (List.finRange (I.m + 1)).filter W, v ∈ L := fun v hv => by
        have hw := (List.mem_filter.mp hv).2; rcases List.any_eq_true.mp hw with ⟨i, _, hi⟩
        rcases List.any_eq_true.mp hi with ⟨a, ha, hav⟩; rw [← eq_of_beq hav]
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ha⟩
      have h1 := nodup_length_le_of_subset ((List.nodup_finRange _).filter W) hsub
      have hflat : ∀ xs : List (Fin I.n), (xs.flatMap I.terminals).length ≤ xs.length * I.k := by
        intro xs; induction xs with
        | nil => simp
        | cons a xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons]
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * I.k) I.k]
            exact Nat.add_le_add (I.terminals_le_k a) ih
      have h2 := hflat (List.finRange I.n); rw [List.length_finRange] at h2
      have h3 : ((List.finRange (I.m + 1)).filter W).length = maskCard W := by
        unfold maskCard; rw [List.countP_eq_length_filter]
      rw [h3] at h1; have h4 : I.n * I.k ≤ 2 * I.k * I.n := by
        rw [Nat.mul_comm (2 * I.k) I.n]; exact Nat.mul_le_mul_left I.n (by omega)
      exact Nat.le_trans (Nat.le_trans h1 h2) h4
    obtain ⟨M, hsub, hfeas, hle⟩ := unit_weighted_centroid_gap I hsf hx W (fun i a ha =>
      List.any_eq_true.mpr ⟨i, List.mem_finRange i, List.any_eq_true.mpr ⟨a, ha, by simp⟩⟩) B
    refine ⟨M, hsub, hfeas, Rat.le_trans hle ?_⟩
    have hm := Rat.natCast_le_natCast.mpr (phiLog2_mono (by omega : maskCard W - 1 ≤ 2 * I.k * I.n))
    exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left hm Rat.natCast_nonneg) Rat.natCast_nonneg

private theorem exists_dyadic_bucket {W w : Rat} :
    ∀ L : Nat, W / ((2 ^ L : Nat) : Rat) < w → w ≤ W →
      ∃ a : Fin L, W / ((2 ^ (a.val + 1) : Nat) : Rat) < w ∧ w ≤ W / ((2 ^ a.val : Nat) : Rat) := by
  intro L; induction L with
  | zero =>
      intro hlt hle
      have h1 : ((2 ^ 0 : Nat) : Rat) = 1 := rfl
      have hinv1 : (1 : Rat)⁻¹ = 1 := by simpa [Rat.one_mul] using Rat.mul_inv_cancel (1 : Rat) (by decide)
      rw [h1, Rat.div_def, hinv1, Rat.mul_one] at hlt
      exact absurd (rat_lt_of_lt_of_le hlt hle) Rat.lt_irrefl
  | succ L ih =>
      intro hlt hle
      by_cases hmid : W / ((2 ^ L : Nat) : Rat) < w
      · obtain ⟨a, ha1, ha2⟩ := ih hmid hle; exact ⟨a.castSucc, ha1, ha2⟩
      · exact ⟨Fin.last L, hlt, Rat.not_lt.mp hmid⟩

/-- **Repaired Lemma 10 (`Appendix A.1`, `[FG15-E2]`):** General weighted-to-unit-weight reduction
with explicit `W = 0` guard and singleton-vs-bucket split requiring NO LP optimality hypothesis
on `x`. -/
theorem lemma10_weighted_to_unit (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {x : Fin I.n → Rat} (hx : CompactLPFeasible I x) {β : Rat} (hβ : 1 ≤ β)
    (hunit : ∀ B : Fin I.n → Bool, ∃ M : Fin I.n → Bool,
      (∀ i, M i = true → B i = true) ∧ I.FeasibleSubset M ∧
      ratListSum (List.finRange I.n) (fun i => if B i then x i else 0) ≤ β * (maskCard M : Rat)) :
    I.lpObj x ≤ 4 * (ceilLog2 (2 * I.n) : Rat) * β * I.optIntWeight := by
  have hopt_nn : 0 ≤ I.optIntWeight := by
    have h0 : I.FeasibleSubset (fun _ => false) := fun e => by
      have hz : I.subsetLoad (fun _ => false) e = 0 := ratListSum_eq_zero_of_forall fun _ _ => rfl
      rw [hz]; exact I.cap_nonneg e
    have hz : I.totalWeight (fun _ => false) = 0 := ratListSum_eq_zero_of_forall fun _ _ => rfl
    rw [← hz]; exact I.totalWeight_le_optIntWeight h0
  by_cases hn : I.n = 0
  · have hz : I.lpObj x = 0 := ratListSum_eq_zero_of_forall fun i _ => absurd i.isLt (by omega)
    rw [hz]; exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      (Rat.le_trans (by decide : (0 : Rat) ≤ 1) hβ)) hopt_nn
  · have hmem0 : (⟨0, by omega⟩ : Fin I.n) ∈ List.finRange I.n := List.mem_finRange _
    obtain ⟨iMax, _, _, hMax⟩ := argOptBy_spec (R := fun a b => I.weight b ≤ I.weight a)
      (fun _ _ => decide_eq_true_iff) (fun _ => Rat.le_refl)
      (fun _ _ _ h1 h2 => Rat.le_trans h2 h1) (fun _ _ h => Rat.le_of_lt (Rat.not_le.mp h)) hmem0
    let W := I.weight iMax
    have hW_ge : ∀ i, I.weight i ≤ W := fun i => hMax i (List.mem_finRange i)
    have hL_pos : 1 ≤ ceilLog2 (2 * I.n) := ceilLog2_pos (by omega)
    have hfactor_ge1 : (1 : Rat) ≤ 4 * (ceilLog2 (2 * I.n) : Rat) * β := by
      have h4 : (1 : Rat) ≤ 4 * (ceilLog2 (2 * I.n) : Rat) := by
        have := rat_mul_le_mul (by decide : (1 : Rat) ≤ 4) (Rat.natCast_le_natCast.mpr hL_pos) (by decide) (by decide)
        rwa [rat_one_cast, Rat.one_mul] at this
      simpa [Rat.one_mul] using rat_mul_le_mul h4 hβ (by decide) (Rat.le_trans (by decide : (0 : Rat) ≤ 1) h4)
    by_cases hW0 : W = 0
    · have hz : I.lpObj x = 0 := ratListSum_eq_zero_of_forall fun i _ => by
        have hw0 : I.weight i = 0 := Rat.le_antisymm (hW0 ▸ hW_ge i) (I.weight_nonneg i)
        simp [hw0]
      rw [hz]; exact Rat.mul_nonneg (Rat.le_trans (by decide : (0 : Rat) ≤ 1) hfactor_ge1) hopt_nn
    · have hW_pos : 0 < W := Rat.lt_of_le_of_ne (I.weight_nonneg iMax) (Ne.symm hW0)
      have hsing_feas : I.FeasibleSubset (fun i => decide (i = iMax)) := fun e => by
        unfold TreePackingInst.subsetLoad
        rw [ratListSum_eq_single (List.nodup_finRange I.n) (List.mem_finRange iMax)]
        · simp only [decide_true, Bool.true_and]; cases hsp : I.span iMax e
          · simp [I.cap_nonneg e]
          · simp only [↓reduceIte]; exact hsf iMax e hsp
        · intro j _ hne; simp [hne]
      have hW_le_opt : W ≤ I.optIntWeight := by
        have htw : I.totalWeight (fun i => decide (i = iMax)) = W := by
          unfold TreePackingInst.totalWeight
          rw [ratListSum_eq_single (List.nodup_finRange I.n) (List.mem_finRange iMax)]
          · simp [W]
          · intro j _ hne; simp [hne]
        rw [← htw]; exact I.totalWeight_le_optIntWeight hsing_feas
      by_cases hlp_le : I.lpObj x ≤ W
      · have h1 := Rat.mul_le_mul_of_nonneg_right hfactor_ge1 hopt_nn
        rw [Rat.one_mul] at h1
        exact Rat.le_trans (Rat.le_trans hlp_le hW_le_opt) h1
      · have hW_lt : W < I.lpObj x := Rat.not_le.mp hlp_le
        let L := ceilLog2 (2 * I.n)
        let big : Fin I.n → Bool := fun i => decide (W / ((2 * I.n : Nat) : Rat) < I.weight i)
        have hsmall_le : ratListSum (List.finRange I.n) (fun i => if !big i then I.weight i * x i else 0) ≤ W / 2 := by
          have h1 : ratListSum (List.finRange I.n) (fun i => if !big i then I.weight i * x i else 0) ≤
              ratListSum (List.finRange I.n) (fun _ => W / ((2 * I.n : Nat) : Rat)) :=
            ratListSum_le_ratListSum fun i _ => by
              cases hb : big i
              · simp only [Bool.not_false, ↓reduceIte]
                have hw : I.weight i ≤ W / ((2 * I.n : Nat) : Rat) := by
                  simp only [big, decide_eq_false_iff_not] at hb; exact Rat.not_lt.mp hb
                exact Rat.le_trans (by
                  simpa [Rat.mul_one] using Rat.mul_le_mul_of_nonneg_left (hx.x_le_one i) (I.weight_nonneg i)) hw
              · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                exact rat_div_nonneg (Rat.le_of_lt hW_pos) Rat.natCast_nonneg
          rw [ratListSum_const, List.length_finRange] at h1
          have h2n_eq : (I.n : Rat) * (W / ((2 * I.n : Nat) : Rat)) = W / 2 := by
            have hn_ne : (I.n : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
            rw [Rat.natCast_mul, rat_two_cast, Rat.div_def, Rat.div_def, Rat.inv_mul_rev,
              ← Rat.mul_assoc, Rat.mul_comm (I.n : Rat) W, Rat.mul_assoc,
              ← Rat.mul_assoc (I.n : Rat), Rat.mul_inv_cancel _ hn_ne, Rat.one_mul]
          rwa [h2n_eq] at h1
        have hbig_ge : I.lpObj x / 2 ≤
            ratListSum (List.finRange I.n) (fun i => if big i then I.weight i * x i else 0) := by
          have hsplit : I.lpObj x = ratListSum (List.finRange I.n) (fun i => if big i then I.weight i * x i else 0) +
              ratListSum (List.finRange I.n) (fun i => if !big i then I.weight i * x i else 0) := by
            unfold TreePackingInst.lpObj; rw [← ratListSum_add]
            exact ratListSum_congr fun i _ => by cases big i <;> simp [Rat.add_zero, Rat.zero_add]
          have hw2 : W / 2 ≤ I.lpObj x / 2 :=
            (rat_div_le_iff rat_two_pos).mpr (by rw [Rat.div_mul_cancel rat_two_ne_zero]; exact Rat.le_of_lt hW_lt)
          have hsub := Rat.le_trans hsmall_le hw2
          have h2 := rat_add_le_add (Rat.le_refl (a := ratListSum (List.finRange I.n)
            (fun i => if big i then I.weight i * x i else 0))) hsub
          rw [← hsplit] at h2
          have h3 := (Rat.add_le_add_right (c := -(I.lpObj x / 2))).mpr h2
          rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at h3
          have h4 : I.lpObj x + -(I.lpObj x / 2) = I.lpObj x / 2 := by
            have hs : I.lpObj x / 2 + I.lpObj x / 2 = I.lpObj x := by
              rw [Rat.div_def, ← Rat.mul_add, ← Rat.one_mul (2 : Rat)⁻¹, ← Rat.add_mul,
                rat_one_add_one, Rat.mul_inv_cancel _ rat_two_ne_zero, Rat.mul_one]
            calc I.lpObj x + -(I.lpObj x / 2)
                = (I.lpObj x / 2 + I.lpObj x / 2) + -(I.lpObj x / 2) := congrArg (· + -(I.lpObj x / 2)) hs.symm
              _ = I.lpObj x / 2 := by rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
          rwa [h4] at h3
        let bucket (a : Fin L) : Fin I.n → Bool := fun i =>
          decide (W / ((2 ^ (a.val + 1) : Nat) : Rat) < I.weight i) &&
          decide (I.weight i ≤ W / ((2 ^ a.val : Nat) : Rat))
        have hbucket_le : ∀ a : Fin L,
            ratListSum (List.finRange I.n) (fun i => if bucket a i then I.weight i * x i else 0) ≤
              2 * β * I.optIntWeight := fun a => by
          obtain ⟨Ma, hMa_sub, hMa_feas, hMa_le⟩ := hunit (bucket a)
          have htop : ratListSum (List.finRange I.n) (fun i => if bucket a i then I.weight i * x i else 0) ≤
              (W / ((2 ^ a.val : Nat) : Rat)) *
                ratListSum (List.finRange I.n) (fun i => if bucket a i then x i else 0) := by
            rw [ratListSum_mul_left]; refine ratListSum_le_ratListSum fun i _ => ?_
            cases hba : bucket a i
            · simp
            · simp only [↓reduceIte]
              have hw := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hba).2
              exact Rat.mul_le_mul_of_nonneg_right hw (hx.x_nonneg i)
          have hbot : (W / ((2 ^ (a.val + 1) : Nat) : Rat)) * (maskCard Ma : Rat) ≤ I.optIntWeight := by
            refine Rat.le_trans ?_ (I.totalWeight_le_optIntWeight hMa_feas)
            rw [maskCard_ratCast, ratListSum_mul_left]; refine ratListSum_le_ratListSum fun i _ => ?_
            cases hM : Ma i
            · simp
            · simp only [↓reduceIte, Rat.mul_one]
              exact Rat.le_of_lt (of_decide_eq_true (Bool.and_eq_true _ _ |>.mp (hMa_sub i hM)).1)
          have hpow : W / ((2 ^ a.val : Nat) : Rat) = 2 * (W / ((2 ^ (a.val + 1) : Nat) : Rat)) := by
            have h2a : ((2 ^ (a.val + 1) : Nat) : Rat) = ((2 ^ a.val : Nat) : Rat) * 2 := by
              rw [Nat.pow_succ, Rat.natCast_mul, rat_two_cast]
            rw [h2a, Rat.div_def, Rat.div_def, Rat.inv_mul_rev, ← Rat.mul_assoc,
              Rat.mul_comm (2 : Rat) W, Rat.mul_assoc, ← Rat.mul_assoc (2 : Rat),
              Rat.mul_inv_cancel _ rat_two_ne_zero, Rat.one_mul]
          have h1 := Rat.le_trans htop (Rat.mul_le_mul_of_nonneg_left hMa_le
            (rat_div_nonneg (Rat.le_of_lt hW_pos) Rat.natCast_nonneg))
          have hrearr : (W / ((2 ^ a.val : Nat) : Rat)) * (β * (maskCard Ma : Rat)) =
              (2 * β) * ((W / ((2 ^ (a.val + 1) : Nat) : Rat)) * (maskCard Ma : Rat)) := by
            rw [hpow, Rat.mul_assoc, Rat.mul_comm (W / ((2 ^ (a.val + 1) : Nat) : Rat)),
              ← Rat.mul_assoc, ← Rat.mul_assoc, Rat.mul_assoc (2 * β), Rat.mul_comm (maskCard Ma : Rat)]
          rw [hrearr] at h1
          exact Rat.le_trans h1 (Rat.mul_le_mul_of_nonneg_left hbot
            (Rat.mul_nonneg (by decide) (Rat.le_trans (by decide : (0 : Rat) ≤ 1) hβ)))
        have hbig_cov : ratListSum (List.finRange I.n) (fun i => if big i then I.weight i * x i else 0) ≤
            ratListSum (List.finRange L) (fun a => ratListSum (List.finRange I.n)
              (fun i => if bucket a i then I.weight i * x i else 0)) := by
          rw [ratListSum_swap]; refine ratListSum_le_ratListSum fun i _ => ?_
          cases hbi : big i
          · exact ratListSum_nonneg fun a _ => by
              cases bucket a i
              · exact Rat.le_refl
              · exact Rat.mul_nonneg (I.weight_nonneg i) (hx.x_nonneg i)
          · simp only [↓reduceIte]
            have h2n_le : ((2 * I.n : Nat) : Rat) ≤ ((2 ^ L : Nat) : Rat) :=
              Rat.natCast_le_natCast.mpr (le_two_pow_ceilLog2 (by omega))
            have hdiv_le : W / ((2 ^ L : Nat) : Rat) ≤ W / ((2 * I.n : Nat) : Rat) := by
              simp only [Rat.div_def]
              exact Rat.mul_le_mul_of_nonneg_left
                (rat_inv_le_inv (Rat.natCast_pos.mpr (by omega)) h2n_le) (Rat.le_of_lt hW_pos)
            obtain ⟨a, ha1, ha2⟩ := exists_dyadic_bucket L
              (rat_lt_of_le_of_lt hdiv_le (of_decide_eq_true hbi)) (hW_ge i)
            have hba : bucket a i = true := by
              unfold bucket; rw [Bool.and_eq_true]; exact ⟨decide_eq_true ha1, decide_eq_true ha2⟩
            simpa [hba] using single_le_ratListSum
              (f := fun a => if bucket a i then I.weight i * x i else 0)
              (fun a _ => by
                cases bucket a i
                · exact Rat.le_refl
                · exact Rat.mul_nonneg (I.weight_nonneg i) (hx.x_nonneg i))
              (List.mem_finRange a)
        have hsum_L : ratListSum (List.finRange L) (fun a => ratListSum (List.finRange I.n)
            (fun i => if bucket a i then I.weight i * x i else 0)) ≤ (L : Rat) * (2 * β * I.optIntWeight) := by
          have h1 := ratListSum_le_ratListSum (l := List.finRange L) (g := fun _ => 2 * β * I.optIntWeight)
            (fun a _ => hbucket_le a)
          rwa [ratListSum_const, List.length_finRange] at h1
        have hhalf_le := Rat.le_trans hbig_ge (Rat.le_trans hbig_cov hsum_L)
        have hfin := (rat_div_le_iff rat_two_pos).mp hhalf_le
        have h4eq : (L : Rat) * (2 * β * I.optIntWeight) * 2 = 4 * (L : Rat) * β * I.optIntWeight := by
          have h22 : (2 : Rat) * 2 = 4 := by rw [← rat_two_cast, ← Rat.natCast_mul]; rfl
          rw [Rat.mul_comm _ (2 : Rat), ← Rat.mul_assoc, ← Rat.mul_assoc, ← Rat.mul_assoc,
            Rat.mul_comm (2 : Rat) (L : Rat), Rat.mul_assoc (L : Rat), h22, Rat.mul_comm (L : Rat) 4]
        rwa [h4eq] at hfin

/-- **Theorems 7 & 20 (`General k-TreePacking`):** On any singleton-feasible `k-TreePacking`
instance, every `Compact-LP`-feasible `x` satisfies
`lpObj I x ≤ 4 * ceilLog2(2n) * (4k+1) * min(phiLog2 m, phiLog2(2kn)) * optIntWeight I`. -/
theorem theorem20_kTreePacking_general (I : TreePackingInst) (hsf : I.IsSingletonFeasible)
    {x : Fin I.n → Rat} (hx : CompactLPFeasible I x) :
    I.lpObj x ≤ ((4 * ceilLog2 (2 * I.n) * (4 * I.k + 1) *
      min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) * I.optIntWeight := by
  let β : Rat := ((4 * I.k + 1 : Nat) : Rat) * ((min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat)
  have hmin_pos : 1 ≤ min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) := by
    have h1 := phiLog2_pos I.m; have h2 := phiLog2_pos (2 * I.k * I.n)
    by_cases h : phiLog2 I.m ≤ phiLog2 (2 * I.k * I.n)
    · rw [Nat.min_eq_left h]; exact h1
    · rw [Nat.min_eq_right (by omega)]; exact h2
  have hβ : 1 ≤ β := by
    have h1 := rat_mul_le_mul (Rat.natCast_le_natCast.mpr (by omega : 1 ≤ 4 * I.k + 1))
      (Rat.natCast_le_natCast.mpr hmin_pos) (by decide) Rat.natCast_nonneg
    rwa [rat_one_cast, Rat.one_mul] at h1
  have h := lemma10_weighted_to_unit I hsf hx hβ (lemma10_unit_subset_gap I hsf hx)
  have hcast : ((4 * ceilLog2 (2 * I.n) * (4 * I.k + 1) *
      min (phiLog2 I.m) (phiLog2 (2 * I.k * I.n)) : Nat) : Rat) =
      4 * (ceilLog2 (2 * I.n) : Rat) * β := by
    simp only [β, Rat.natCast_mul]; have h4 : ((4 : Nat) : Rat) = 4 := rfl
    rw [h4, Rat.mul_assoc]
  rwa [hcast]

/-- **Theorem 4 (`General UFP-tree`):** On any singleton-feasible `UFP-tree` instance, every
`Compact-LP`-feasible `x` satisfies
`lpObj x ≤ 36 * ceilLog2(2n) * min(phiLog2 m, phiLog2(4n)) * optIntWeight`. -/
theorem theorem4_ufp_general (U : UFPTreeInst) (hsf : U.toTreePacking.IsSingletonFeasible)
    {x : Fin U.n → Rat} (hx : CompactLPFeasible U.toTreePacking x) :
    U.toTreePacking.lpObj x ≤ ((36 * ceilLog2 (2 * U.n) *
      min (phiLog2 U.m) (phiLog2 (4 * U.n)) : Nat) : Rat) * U.toTreePacking.optIntWeight := by
  have h := theorem20_kTreePacking_general U.toTreePacking hsf hx
  have hcoef : 4 * ceilLog2 (2 * U.toTreePacking.n) * (4 * U.toTreePacking.k + 1) *
      min (phiLog2 U.toTreePacking.m) (phiLog2 (2 * U.toTreePacking.k * U.toTreePacking.n)) =
      36 * ceilLog2 (2 * U.n) * min (phiLog2 U.m) (phiLog2 (4 * U.n)) := by
    change 4 * ceilLog2 (2 * U.n) * 9 * min (phiLog2 U.m) (phiLog2 (4 * U.n)) = _
    have h1 : 4 * ceilLog2 (2 * U.n) * 9 = 36 * ceilLog2 (2 * U.n) := by rw [Nat.mul_right_comm]
    rw [h1]
  rwa [hcoef] at h

end PNP.FriggstadGao15PrimalDualAndRankLP

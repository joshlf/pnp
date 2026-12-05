/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GJS76ReducePlanarityCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Lemmas

/-!
# GJS (1976) Reduction Core, Lattice Bounds, & Constructive Brooks' Degree-`3` Theorem

Supporting reduction correctness, polynomial-bit lattice embedding certificates, and Brooks'
degree-`3` boundary theorem for Garey, Johnson, & Stockmeyer (1976), *"Some simplified NP-complete
graph problems"*, *Theoretical Computer Science* **1**(3):237–267:

1. **Bidirectional Reduction Correctness (`Section 1`):**
   - `max2SATToSimpleMaxCut_iff`: `HasMax2SAT φ k ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut φ)
     (max2SATToCutTarget φ k)` on unweighted simple graphs (`K_{B, B}` cores, `B = 5m + 1`).
   - `threeSATToCubicVC_iff` & `threeSATToCubicIndSet_iff`: `IsSat3SAT φ` iff `HasVertexCover`
     (resp. `HasIndSet`) on `threeSATToCubicVC φ` (`Δ ≤ 3`), plus edge-count bounds
     `edgeCount_graphFromEdges_le` and `edgeCount_le_maxDeg_mul`.
2. **Polynomial-Bit Lattice Embedding (`Section 2`):**
   - Proves denominator and magnitude bounds on `planarizePos` and `reducePosR`, certifying that
     `ratToGridPos (reducePosR (gjsPlanarize3Color G₀) (planarizePos G₀))` produces a valid
     crossing-free straight-line `GridPoint` drawing within `< 2 ^ (1024 * (N₂ + 1) ^ 2)`.
3. **Constructive Brooks' Degree-`3` Contrast & Concrete Witnesses (`Section 3`–`Section 4`):**
   - Proves `deg3_noK4_threeColorable`: every `K₄`-free finite simple graph of maximum degree
     at most `3` is properly `3`-colorable.
   - Packages kernel-checked witnesses for all `9` boundary colorings of `W₄` and `W₄₁`, the
     `10`-clause `MAX-2SAT` `7`-vs-`6` dichotomy, and the `C₄` vs. `K₄` degree-`3` threshold contrast.
-/

set_option autoImplicit false

namespace PNP.GJS76ReductionAndBrooksCore

open PNP.GraphOrderingPrincipleCore
open PNP.GraphKColoringCNFCore
open PNP.IndependentSetAndVertexCoverCNFCore
open PNP.GJS76PlanarAndDegreeGraphCore
open PNP.GJS76CrossoverAndDegreeGadgetCore
open PNP.GJS76DegreeReductionCore
open PNP.GJS76ReducePlanarityCore

/-! ## Section 1: `SIMPLE MAX-CUT`, Cubic `VC` / `IS` Correctness, & Edge-Count Bounds -/

private theorem filter_flatMap_length_sum {α β : Type} (g : α → List β) (p : β → Bool) :
    ∀ xs : List α, ((xs.flatMap g).filter p).length = (xs.map fun x => ((g x).filter p).length).sum
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.filter_append, List.length_append, List.map_cons,
        List.sum_cons, filter_flatMap_length_sum g p xs]

private def clauseCutBool (b1 b2 bt bu bv : Bool) : Nat :=
  (if b1 != bu then 1 else 0) + (if b2 != bv then 1 else 0) + (if bu != bv then 1 else 0) +
    (if bt != bu then 1 else 0) + (if bt != bv then 1 else 0)

private theorem clauseCutBool_le_four :
    ∀ b1 b2 bt bu bv : Bool,
      clauseCutBool b1 b2 bt bu bv ≤ 4 ∧
        (4 ≤ clauseCutBool b1 b2 bt bu bv → (b1 == bt || b2 == bt) = true) := by
  decide

private theorem clauseCutBool_witness (b1 b2 : Bool) :
    let u0 := !b1 && b2
    let v0 := !b2
    (b1 || b2) = true ∧ clauseCutBool b1 b2 true u0 v0 = 4 ∨
      (b1 || b2) = false ∧ clauseCutBool b1 b2 true u0 v0 = 3 := by
  revert b1 b2; decide

private theorem cutClauseEdges_filter_len {n : Nat} (φ : GJS2SAT n) (j : Fin φ.length)
    (f : Fin (max2SATToCutVerts φ) → Bool) :
    ((cutClauseEdges φ j).filter fun e => f e.1 != f e.2).length =
      clauseCutBool (f (cutLitPt φ φ[j.val].1)) (f (cutLitPt φ φ[j.val].2)) (f (cutT0 φ))
        (f (cutClV φ j 0)) (f (cutClV φ j 1)) := by
  unfold cutClauseEdges clauseCutBool
  dsimp only
  simp only [List.filter_cons, List.filter_nil]
  cases f (cutLitPt φ φ[j.val].1) <;> cases f (cutLitPt φ φ[j.val].2) <;>
    cases f (cutT0 φ) <;> cases f (cutClV φ j 0) <;> cases f (cutClV φ j 1) <;> rfl

/-- **Correctness of `MAX-2SAT → SIMPLE MAX-CUT` (`max2SATToSimpleMaxCut_iff`):**
`φ` admits an assignment satisfying at least `k` clauses iff the unweighted simple graph
`max2SATToSimpleMaxCut φ` admits a cut of size at least `max2SATToCutTarget φ k`. -/
theorem max2SATToSimpleMaxCut_iff {n : Nat} (φ : GJS2SAT n) (k : Nat) :
    HasMax2SAT φ k ↔ HasSimpleMaxCut (max2SATToSimpleMaxCut φ) (max2SATToCutTarget φ k) := by
  let B := max2SATCutBlock φ
  have hB : 1 ≤ B := by unfold B max2SATCutBlock; omega
  let bCut (f : Fin (max2SATToCutVerts φ) → Bool) (idx : Fin (n + 1)) : Nat :=
    ((cutBicliqueEdges φ idx).filter fun e => f e.1 != f e.2).length
  let cCut (f : Fin (max2SATToCutVerts φ) → Bool) (j : Fin φ.length) : Nat :=
    ((cutClauseEdges φ j).filter fun e => f e.1 != f e.2).length
  have hcut_eq : ∀ f : Fin (max2SATToCutVerts φ) → Bool,
      cutSize (max2SATToSimpleMaxCut φ) f =
        ((List.finRange (n + 1)).map (bCut f)).sum +
          ((List.finRange φ.length).map (cCut f)).sum := by
    intro f
    have hsn := max2SATCutEdges_sorted_nodup φ
    rw [max2SATToSimpleMaxCut, cutSize_of_sorted_nodup (max2SATCutEdges φ) hsn.1 hsn.2 f]
    unfold max2SATCutEdges
    rw [List.filter_append, List.length_append, filter_flatMap_length_sum, filter_flatMap_length_sum]
  have hbic_eq : ∀ (f : Fin (max2SATToCutVerts φ) → Bool) (idx : Fin (n + 1)),
      bCut f idx =
        (((List.finRange B).flatMap fun r => (List.finRange B).map fun s => (r, s)).filter
          (fun p => f (cutBlockL φ idx p.1) != f (cutBlockR φ idx p.2))).length := by
    intro f idx
    unfold bCut cutBicliqueEdges
    rw [filter_flatMap_length_sum, filter_flatMap_length_sum]
    congr 1; apply List.map_congr_left
    intro r _; rw [List.filter_map, List.length_map, List.filter_map, List.length_map]; rfl
  have hbic_spec : ∀ (f : Fin (max2SATToCutVerts φ) → Bool) (idx : Fin (n + 1)),
      bCut f idx ≤ B ^ 2 ∧
        ((∀ r s : Fin B, f (cutBlockL φ idx r) != f (cutBlockR φ idx s)) ∨
          bCut f idx + B ≤ B ^ 2) := by
    intro f idx
    have hb :=
      biclique_cut_spec B hB (fun r => f (cutBlockL φ idx r)) (fun s => f (cutBlockR φ idx s))
    rw [← hbic_eq f idx] at hb
    exact hb
  have hdiv_lt : ∀ {idx r : Nat}, idx < n + 1 → r < B →
      2 * idx * B + r < (2 + 2 * n) * B ∧
        (2 * idx * B + r) / (2 * B) = idx ∧ (2 * idx * B + r) % (2 * B) = r := by
    intro idx r hi hr
    have h2B : 0 < 2 * B := by omega
    have h1 : (2 * idx + 1) * B ≤ (2 + 2 * n) * B := Nat.mul_le_mul_right B (by omega)
    have h2 : 2 * idx * B + B = (2 * idx + 1) * B := by ring
    have heq : 2 * idx * B + r = (2 * B) * idx + r := by ring
    refine ⟨by omega, ?_, ?_⟩
    · rw [heq, Nat.mul_add_div h2B, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdivR : ∀ {idx s : Nat}, idx < n + 1 → s < B →
      2 * idx * B + B + s < (2 + 2 * n) * B ∧
        (2 * idx * B + B + s) / (2 * B) = idx ∧ (2 * idx * B + B + s) % (2 * B) = B + s := by
    intro idx s hi hs
    have h2B : 0 < 2 * B := by omega
    have h1 : (2 * idx + 2) * B ≤ (2 + 2 * n) * B := Nat.mul_le_mul_right B (by omega)
    have h2 : 2 * idx * B + B + B = (2 * idx + 2) * B := by ring
    have heq : 2 * idx * B + B + s = (2 * B) * idx + (B + s) := by ring
    refine ⟨by omega, ?_, ?_⟩
    · rw [heq, Nat.mul_add_div h2B, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    · rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hclv_ge : ∀ (j : Fin φ.length) (off : Fin 2),
      ¬((cutClV φ j off).val < (2 + 2 * n) * B) ∧
        ((cutClV φ j off).val - (2 + 2 * n) * B) / 2 = j.val ∧
        ((cutClV φ j off).val - (2 + 2 * n) * B) % 2 = off.val := by
    intro j off; unfold cutClV
    have hsub : (2 + 2 * n) * B + 2 * j.val + off.val - (2 + 2 * n) * B = 2 * j.val + off.val := by
      dsimp only [B]; omega
    refine ⟨by dsimp only [B]; omega, ?_, ?_⟩
    · dsimp only [B]; rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt off.isLt, Nat.add_zero]
    · dsimp only [B]; rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt off.isLt]
  constructor
  · rintro ⟨a, ha⟩
    let f : Fin (max2SATToCutVerts φ) → Bool := fun w =>
      if hw : w.val < (2 + 2 * n) * B then
        let idx := w.val / (2 * B)
        let off := w.val % (2 * B)
        if idx = 0 then (decide (off < B))
        else if hi : idx - 1 < n then
          let b := a ⟨idx - 1, hi⟩
          if off < B then b else !b
        else false
      else
        let rel := w.val - (2 + 2 * n) * B
        let j := rel / 2
        let off := rel % 2
        if hj : j < φ.length then
          let c := φ[j]
          let b1 := evalGJS2Lit a c.1
          let b2 := evalGJS2Lit a c.2
          if off = 0 then (!b1 && b2) else !b2
        else false
    have hft0 : f (cutT0 φ) = true := by
      have h0 : 0 < (2 + 2 * n) * B := Nat.mul_pos (by omega) hB
      change f ⟨0, _⟩ = true; dsimp only [f]; simp only [h0, ↓reduceDIte]
      have hd0 : (0 : Nat) / (2 * B) = 0 := Nat.zero_div _
      have hm0 : (0 : Nat) % (2 * B) = 0 := Nat.zero_mod _
      simp only [hd0, hm0, ↓reduceIte, decide_eq_true_eq]
      exact hB
    have hflit : ∀ ℓ : GJS2Lit n, f (cutLitPt φ ℓ) = evalGJS2Lit a ℓ := fun ℓ => by
      unfold cutLitPt
      cases hn : ℓ.neg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hlt := hdiv_lt (idx := ℓ.var.val + 1) (r := 0) (by omega) hB
        change f ⟨2 * (ℓ.var.val + 1) * B + 0, _⟩ = _
        dsimp only [f]; simp only [hlt.1, ↓reduceDIte, hlt.2.1, hlt.2.2]
        have hnz : ℓ.var.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hs : ℓ.var.val + 1 - 1 = ℓ.var.val := Nat.add_sub_cancel _ 1
        simp only [hnz, hs, ℓ.var.isLt, ↓reduceIte, ↓reduceDIte, show (0 : Nat) < B from hB]
        simp [evalGJS2Lit, hn]
      · simp only [↓reduceIte]
        have hlt := hdivR (idx := ℓ.var.val + 1) (s := 0) (by omega) hB
        change f ⟨2 * (ℓ.var.val + 1) * B + B + 0, _⟩ = _
        dsimp only [f]; simp only [hlt.1, ↓reduceDIte, hlt.2.1, hlt.2.2]
        have hnz : ℓ.var.val + 1 ≠ 0 := Nat.succ_ne_zero _
        have hs : ℓ.var.val + 1 - 1 = ℓ.var.val := Nat.add_sub_cancel _ 1
        simp only [hnz, hs, ℓ.var.isLt, ↓reduceIte, ↓reduceDIte,
          show ¬(B + 0 < B) by omega]
        simp [evalGJS2Lit, hn]
    have hbic_full : ∀ idx : Fin (n + 1), bCut f idx = B ^ 2 := fun idx => by
      have hne : ∀ r s : Fin B, f (cutBlockL φ idx r) != f (cutBlockR φ idx s) := fun r s => by
        have hL := hdiv_lt (idx := idx.val) (r := r.val) idx.isLt r.isLt
        have hR := hdivR (idx := idx.val) (s := s.val) idx.isLt s.isLt
        have hfL : f (cutBlockL φ idx r) =
            if _h0 : idx.val = 0 then true else a ⟨idx.val - 1, by have := idx.isLt; omega⟩ := by
          change f ⟨2 * idx.val * B + r.val, _⟩ = _; dsimp only [f]
          simp only [hL.1, ↓reduceDIte, hL.2.1, hL.2.2, r.isLt]
          by_cases h0 : idx.val = 0
          · simp [h0]
          · simp [h0, show idx.val - 1 < n by have := idx.isLt; omega]
        have hfR : f (cutBlockR φ idx s) =
            if _h0 : idx.val = 0 then false
            else !(a ⟨idx.val - 1, by have := idx.isLt; omega⟩) := by
          change f ⟨2 * idx.val * B + B + s.val, _⟩ = _; dsimp only [f]
          simp only [hR.1, ↓reduceDIte, hR.2.1, hR.2.2]
          by_cases h0 : idx.val = 0
          · simp [h0, show ¬(B + s.val < B) by omega]
          · simp [h0, show idx.val - 1 < n by have := idx.isLt; omega, show ¬(B + s.val < B) by omega]
        rw [hfL, hfR]; by_cases h0 : idx.val = 0
        · simp [h0]
        · simp only [h0, ↓reduceDIte]
          cases a ⟨idx.val - 1, by have := idx.isLt; omega⟩ <;> decide
      have hb := hbic_eq f idx
      have hlen : ((List.finRange B).flatMap fun r => (List.finRange B).map fun s => (r, s)).filter
          (fun p => f (cutBlockL φ idx p.1) != f (cutBlockR φ idx p.2)) =
          ((List.finRange B).flatMap fun r => (List.finRange B).map fun s => (r, s)) :=
        List.filter_eq_self.mpr fun p _ => hne p.1 p.2
      rw [hb, hlen, List.length_flatMap, List.map_congr_left (g := fun _ => B) (fun _ _ => by simp)]
      have hauxB : ∀ xs : List (Fin B), (xs.map fun _ => B).sum = xs.length * B := fun xs => by
        induction xs with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      rw [hauxB, List.length_finRange, Nat.pow_two]
    have hcls_val : ∀ j : Fin φ.length,
        cCut f j = if evalGJS2Clause a φ[j.val] then 4 else 3 := fun j => by
      dsimp only [cCut]; rw [cutClauseEdges_filter_len, hflit, hflit, hft0]
      have h0 := hclv_ge j 0; have h1 := hclv_ge j 1
      have hf0 : f (cutClV φ j 0) =
          ((!(evalGJS2Lit a φ[j.val].1)) && evalGJS2Lit a φ[j.val].2) := by
        have hm0 : (cutClV φ j 0).val - (2 + 2 * n) * B = 2 * j.val := by
          unfold cutClV; dsimp only [B]; omega
        have hd : ((cutClV φ j 0).val - (2 + 2 * n) * B) / 2 = j.val := by rw [hm0]; omega
        have hm : ((cutClV φ j 0).val - (2 + 2 * n) * B) % 2 = 0 := by rw [hm0]; omega
        dsimp only [f]
        simp only [h0.1, ↓reduceDIte, hd, hm, j.isLt, ↓reduceIte]
      have hf1 : f (cutClV φ j 1) = !(evalGJS2Lit a φ[j.val].2) := by
        have hm1 : (cutClV φ j 1).val - (2 + 2 * n) * B = 2 * j.val + 1 := by
          unfold cutClV; dsimp only [B]; omega
        have hd : ((cutClV φ j 1).val - (2 + 2 * n) * B) / 2 = j.val := by rw [hm1]; omega
        have hm : ((cutClV φ j 1).val - (2 + 2 * n) * B) % 2 = 1 := by rw [hm1]; omega
        dsimp only [f]
        simp only [h1.1, ↓reduceDIte, hd, hm, j.isLt, one_ne_zero, ↓reduceIte]
      rw [hf0, hf1]
      unfold evalGJS2Clause
      have hw := clauseCutBool_witness (evalGJS2Lit a φ[j.val].1) (evalGJS2Lit a φ[j.val].2)
      dsimp only at hw
      cases hcl : (evalGJS2Lit a φ[j.val].1 || evalGJS2Lit a φ[j.val].2) <;> simp_all
    refine ⟨f, ?_⟩
    rw [hcut_eq f, List.map_congr_left (g := fun _ => B ^ 2) (fun idx _ => hbic_full idx)]
    have hsum_bic : ((List.finRange (n + 1)).map fun _ : Fin (n + 1) => B ^ 2).sum = (n + 1) * B ^ 2 := by
      have haux : ∀ xs : List (Fin (n + 1)), (xs.map fun _ => B ^ 2).sum = xs.length * B ^ 2 := by
        intro xs; induction xs with
        | nil => simp
        | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; ring
      rw [haux, List.length_finRange]
    have hsum_cls : ((List.finRange φ.length).map (cCut f)).sum =
        3 * φ.length + sat2Count φ a := by
      rw [List.map_congr_left (g := fun j => if evalGJS2Clause a φ[j.val] then 4 else 3)
        (fun j _ => hcls_val j)]
      unfold sat2Count
      have hpart : ∀ (l : List (Fin φ.length)),
          (l.map fun j => if evalGJS2Clause a φ[j.val] then 4 else 3).sum =
            3 * l.length + (l.filter fun j => evalGJS2Clause a φ[j.val]).length := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
            cases evalGJS2Clause a φ[x.val] <;> simp <;> omega
      rw [hpart, List.length_finRange]
      have hlen_eq : ((List.finRange φ.length).filter fun j => evalGJS2Clause a φ[j.val]).length =
          (φ.filter (evalGJS2Clause a)).length := by
        have hm : φ = (List.finRange φ.length).map (fun j : Fin φ.length => φ[j.val]) := by
          apply List.ext_getElem <;> simp
        conv_rhs => rw [hm, List.filter_map, List.length_map]
        rfl
      rw [hlen_eq]
    rw [hsum_bic, hsum_cls]; unfold max2SATToCutTarget; dsimp only [B]; omega
  · rintro ⟨f, hge⟩
    rw [hcut_eq f] at hge
    have hcls_ub : ((List.finRange φ.length).map (cCut f)).sum ≤ 4 * φ.length := by
      have h1 : ∀ j ∈ List.finRange φ.length, cCut f j ≤ 4 := fun j _ => by
        dsimp only [cCut]; rw [cutClauseEdges_filter_len]; exact (clauseCutBool_le_four _ _ _ _ _).1
      have haux : ∀ l : List (Fin φ.length), (∀ x ∈ l, cCut f x ≤ 4) →
          (l.map (cCut f)).sum ≤ 4 * l.length := by
        intro l hl; induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have hx := hl x List.mem_cons_self
            have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
            omega
      simpa using haux (List.finRange φ.length) h1
    have hbic_all : ∀ idx : Fin (n + 1), ∀ r s : Fin B,
        f (cutBlockL φ idx r) != f (cutBlockR φ idx s) := by
      intro idx
      rcases (hbic_spec f idx).2 with h | hpen
      · exact h
      · exfalso
        have hsum_bic : ((List.finRange (n + 1)).map (bCut f)).sum + B ≤ (n + 1) * B ^ 2 := by
          have hmem : idx ∈ List.finRange (n + 1) := List.mem_finRange idx
          have haux : ∀ l : List (Fin (n + 1)),
              (∀ x ∈ l, bCut f x ≤ B ^ 2) →
              (l.map (bCut f)).sum ≤ l.length * B ^ 2 ∧
                (idx ∈ l → bCut f idx + B ≤ B ^ 2 → (l.map (bCut f)).sum + B ≤ l.length * B ^ 2) := by
            intro l hl; induction l with
            | nil => simp
            | cons x xs ih =>
                have hx := hl x List.mem_cons_self
                have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
                refine ⟨?_, ?_⟩
                · simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  omega
                · intro hxm hxp
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  rcases List.mem_cons.mp hxm with rfl | hxm'
                  · omega
                  · have := ih'.2 hxm' hxp; omega
          simpa using (haux (List.finRange (n + 1)) fun x _ => (hbic_spec f x).1).2 hmem hpen
        unfold max2SATToCutTarget at hge; dsimp only [B] at *; unfold max2SATCutBlock at hge hsum_bic
        omega
    let a : Fin n → Bool := fun i =>
      f (cutBlockL φ ⟨i.val + 1, by omega⟩ ⟨0, hB⟩) == f (cutT0 φ)
    refine ⟨a, ?_⟩
    have hbic_sum_ub : ((List.finRange (n + 1)).map (bCut f)).sum ≤ (n + 1) * B ^ 2 := by
      have haux : ∀ l : List (Fin (n + 1)), (∀ x ∈ l, bCut f x ≤ B ^ 2) →
          (l.map (bCut f)).sum ≤ l.length * B ^ 2 := by
        intro l hl; induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            have hx := hl x List.mem_cons_self
            have hxs := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
            omega
      simpa using haux (List.finRange (n + 1)) fun x _ => (hbic_spec f x).1
    have hcls_lb : 3 * φ.length + k ≤ ((List.finRange φ.length).map (cCut f)).sum := by
      unfold max2SATToCutTarget at hge; dsimp only [B] at *; omega
    have heq_lit : ∀ ℓ : GJS2Lit n,
        (f (cutLitPt φ ℓ) == f (cutT0 φ)) = evalGJS2Lit a ℓ := fun ℓ => by
      have hne := hbic_all ⟨ℓ.var.val + 1, by omega⟩ ⟨0, hB⟩ ⟨0, hB⟩
      unfold cutLitPt evalGJS2Lit a; dsimp only
      cases ℓ.neg
      · simp
      · simp only [↓reduceIte]
        cases hL : f (cutBlockL φ ⟨ℓ.var.val + 1, by omega⟩ ⟨0, hB⟩) <;>
          cases hR : f (cutBlockR φ ⟨ℓ.var.val + 1, by omega⟩ ⟨0, hB⟩) <;>
          cases h0 : f (cutT0 φ) <;> simp_all
    have hcls_sat_ub : ∀ j : Fin φ.length,
        cCut f j ≤ 3 + if evalGJS2Clause a φ[j.val] then 1 else 0 := fun j => by
      dsimp only [cCut]; rw [cutClauseEdges_filter_len]
      have hle := clauseCutBool_le_four (f (cutLitPt φ φ[j.val].1))
        (f (cutLitPt φ φ[j.val].2)) (f (cutT0 φ)) (f (cutClV φ j 0)) (f (cutClV φ j 1))
      unfold evalGJS2Clause; rw [← heq_lit, ← heq_lit]
      by_cases h4 : 4 ≤ clauseCutBool (f (cutLitPt φ φ[j.val].1)) (f (cutLitPt φ φ[j.val].2))
          (f (cutT0 φ)) (f (cutClV φ j 0)) (f (cutClV φ j 1))
      · have hs := hle.2 h4; simp [hs]; omega
      · omega
    have hsum_sat : ((List.finRange φ.length).map (cCut f)).sum ≤ 3 * φ.length + sat2Count φ a := by
      have haux : ∀ l : List (Fin φ.length),
          (l.map (cCut f)).sum ≤
            3 * l.length + (l.filter fun j => evalGJS2Clause a φ[j.val]).length := by
        intro l; induction l with
        | nil => simp
        | cons x xs ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
            have hx := hcls_sat_ub x
            cases hcl : evalGJS2Clause a φ[x.val] <;> simp [hcl] at hx ⊢ <;> omega
      have hlen_eq : ((List.finRange φ.length).filter fun j => evalGJS2Clause a φ[j.val]).length =
          (φ.filter (evalGJS2Clause a)).length := by
        have hm : φ = (List.finRange φ.length).map (fun j : Fin φ.length => φ[j.val]) := by
          apply List.ext_getElem <;> simp
        conv_rhs => rw [hm, List.filter_map, List.length_map]
        rfl
      have h := haux (List.finRange φ.length)
      rw [List.length_finRange, hlen_eq] at h
      exact h
    omega

private theorem cubicCycV_decode {n : Nat} (φ : GJS3SAT n) (i : Fin n) (r : Nat)
    (hr : r < 2 * cubicVCCycleHalf φ) :
    (cubicCycV φ i r hr).val < n * (2 * cubicVCCycleHalf φ) ∧
      (cubicCycV φ i r hr).val / (2 * cubicVCCycleHalf φ) = i.val ∧
      (cubicCycV φ i r hr).val % (2 * cubicVCCycleHalf φ) = r := by
  have hL2 : 2 ≤ cubicVCCycleHalf φ := le_max_right _ _
  have h2L : 0 < 2 * cubicVCCycleHalf φ := by omega
  have hv : (cubicCycV φ i r hr).val = i.val * (2 * cubicVCCycleHalf φ) + r := rfl
  have hmul : (i.val + 1) * (2 * cubicVCCycleHalf φ) ≤ n * (2 * cubicVCCycleHalf φ) :=
    Nat.mul_le_mul_right _ i.isLt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  refine ⟨by rw [hv]; omega, ?_, ?_⟩
  · rw [hv, Nat.mul_comm i.val (2 * cubicVCCycleHalf φ), Nat.mul_add_div h2L, Nat.div_eq_of_lt hr,
      Nat.add_zero]
  · rw [hv, Nat.mul_comm i.val (2 * cubicVCCycleHalf φ), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]

private theorem cubicCycV_inj {n : Nat} {φ : GJS3SAT n} {i₁ i₂ : Fin n} {r₁ r₂ : Nat}
    {hr1 : r₁ < 2 * cubicVCCycleHalf φ} {hr2 : r₂ < 2 * cubicVCCycleHalf φ}
    (heq : cubicCycV φ i₁ r₁ hr1 = cubicCycV φ i₂ r₂ hr2) : i₁ = i₂ ∧ r₁ = r₂ := by
  have h1 := cubicCycV_decode φ i₁ r₁ hr1
  have h2 := cubicCycV_decode φ i₂ r₂ hr2
  have hval := congrArg Fin.val heq
  exact ⟨Fin.ext (by rw [← h1.2.1, ← h2.2.1, hval]), by rw [← h1.2.2, ← h2.2.2, hval]⟩

private theorem cubicTriVert_inj {n : Nat} {φ : GJS3SAT n} {j₁ j₂ : Fin φ.length} {s₁ s₂ : Fin 3}
    (heq : cubicTriVert φ j₁ s₁ = cubicTriVert φ j₂ s₂) : j₁ = j₂ ∧ s₁ = s₂ := by
  have hv : n * (2 * cubicVCCycleHalf φ) + 3 * j₁.val + s₁.val =
      n * (2 * cubicVCCycleHalf φ) + 3 * j₂.val + s₂.val := congrArg Fin.val heq
  have hs1 := s₁.isLt; have hs2 := s₂.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩

private theorem cubicCycV_ne_triVert {n : Nat} (φ : GJS3SAT n) (i : Fin n) (r : Nat)
    (hr : r < 2 * cubicVCCycleHalf φ) (j : Fin φ.length) (s : Fin 3) :
    cubicCycV φ i r hr ≠ cubicTriVert φ j s := by
  intro heq
  have hlt := (cubicCycV_decode φ i r hr).1
  have hge : n * (2 * cubicVCCycleHalf φ) ≤ (cubicTriVert φ j s).val := by
    change n * (2 * cubicVCCycleHalf φ) ≤ n * (2 * cubicVCCycleHalf φ) + 3 * j.val + s.val; omega
  exact absurd (congrArg Fin.val heq ▸ hlt) (by omega)

private theorem cubicVCEdges_adj {n : Nat} (φ : GJS3SAT n)
    {e : Fin (threeSATToCubicVCVerts φ) × Fin (threeSATToCubicVCVerts φ)}
    (he : e ∈ cubicVCEdges φ) : (threeSATToCubicVC φ).adj e.1 e.2 = true := by
  refine (graphFromEdges_adj_true _ e.1 e.2).mpr
    ⟨?_, (e.1.val, e.2.val), List.mem_map.mpr ⟨e, he, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  unfold cubicVCEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
  rcases he with ⟨i, r, rfl⟩ | ⟨j, hj⟩
  · dsimp only
    intro hEq; have := (cubicCycV_inj hEq).2
    have hL2 : 2 ≤ cubicVCCycleHalf φ := le_max_right _ _
    split_ifs at this <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only
    · intro h; exact absurd (cubicTriVert_inj h).2 (by decide)
    · intro h; exact absurd (cubicTriVert_inj h).2 (by decide)
    · intro h; exact absurd (cubicTriVert_inj h).2 (by decide)
    · exact fun h => by unfold cubicLitPort at h; exact cubicCycV_ne_triVert φ _ _ _ _ _ h
    · exact fun h => by unfold cubicLitPort at h; exact cubicCycV_ne_triVert φ _ _ _ _ _ h
    · exact fun h => by unfold cubicLitPort at h; exact cubicCycV_ne_triVert φ _ _ _ _ _ h

private theorem threeSATToCubicVC_fwd {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ → HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ) := by
  rintro ⟨a, ha⟩
  have hL2 : 2 ≤ cubicVCCycleHalf φ := le_max_right _ _
  let pickPort (j : Fin φ.length) : Fin 3 :=
    if evalGJS2Lit a (gjs3LitAt φ[j.val] 0) then 0
    else if evalGJS2Lit a (gjs3LitAt φ[j.val] 1) then 1 else 2
  have hpick_sat : ∀ j : Fin φ.length,
      evalGJS2Lit a (gjs3LitAt φ[j.val] (pickPort j)) = true := fun j => by
    have hcl := ha φ[j.val] (List.getElem_mem j.isLt)
    unfold evalGJS3Clause at hcl; dsimp only [pickPort]
    split_ifs with g0 g1
    · exact g0
    · exact g1
    · unfold gjs3LitAt at g0 g1 ⊢
      cases h0 : evalGJS2Lit a φ[j.val].1 <;> cases h1 : evalGJS2Lit a φ[j.val].2.1 <;>
        cases h2 : evalGJS2Lit a φ[j.val].2.2 <;>
        simp_all only [Bool.or_true, Bool.or_false, Bool.false_eq_true]
  let cycSet : Finset (Fin (threeSATToCubicVCVerts φ)) :=
    (Finset.univ : Finset (Fin n)).biUnion fun i =>
      (Finset.univ : Finset (Fin (cubicVCCycleHalf φ))).image fun t =>
        cubicCycV φ i (2 * t.val + if a i then 0 else 1) (by
          have := t.isLt
          cases a i
          · simp only [Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [↓reduceIte]; omega)
  let triSet : Finset (Fin (threeSATToCubicVCVerts φ)) :=
    (Finset.univ : Finset (Fin φ.length)).biUnion fun j =>
      ((Finset.univ : Finset (Fin 3)).filter (· ≠ pickPort j)).image fun s => cubicTriVert φ j s
  let C := cycSet ∪ triSet
  have hC_card : C.card ≤ n * cubicVCCycleHalf φ + 2 * φ.length := by
    have hcy_le : cycSet.card ≤ n * cubicVCCycleHalf φ := by
      calc cycSet.card ≤ ∑ _i : Fin n,
            ((Finset.univ : Finset (Fin (cubicVCCycleHalf φ))).image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _i : Fin n, (Finset.univ : Finset (Fin (cubicVCCycleHalf φ))).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = n * cubicVCCycleHalf φ := by simp
    have htri_le : triSet.card ≤ 2 * φ.length := by
      have h2 : ∀ j : Fin φ.length,
          ((Finset.univ : Finset (Fin 3)).filter (· ≠ pickPort j)).card = 2 := fun j => by
        generalize pickPort j = pv; fin_cases pv <;> decide
      calc triSet.card ≤ ∑ j : Fin φ.length,
            (((Finset.univ : Finset (Fin 3)).filter (· ≠ pickPort j)).image _).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ j : Fin φ.length, ((Finset.univ : Finset (Fin 3)).filter (· ≠ pickPort j)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ = ∑ _j : Fin φ.length, 2 := Finset.sum_congr rfl fun j _ => h2 j
        _ = 2 * φ.length := by simp [Nat.mul_comm]
    exact Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add hcy_le htri_le)
  refine ⟨C, hC_card, fun u v hadj => ?_⟩
  obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true _ u v).mp hadj
  rcases List.mem_map.mp hp with ⟨e, he, rfl⟩
  suffices hcov : e.1 ∈ C ∨ e.2 ∈ C from
    hdir.elim (fun h => (Fin.ext h.1 : e.1 = u) ▸ (Fin.ext h.2 : e.2 = v) ▸ hcov)
              (fun h => ((Fin.ext h.1 : e.1 = v) ▸ (Fin.ext h.2 : e.2 = u) ▸ hcov).symm)
  have hcyc_mem : ∀ (i : Fin n) (r : Nat) (hr : r < 2 * cubicVCCycleHalf φ),
      r % 2 = (if a i then 0 else 1) → cubicCycV φ i r hr ∈ cycSet := fun i r hr hmod => by
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨⟨r / 2, by omega⟩,
      Finset.mem_univ _, Fin.ext ?_⟩⟩
    change i.val * (2 * cubicVCCycleHalf φ) + (2 * (r / 2) + if a i then 0 else 1) =
      i.val * (2 * cubicVCCycleHalf φ) + r
    omega
  have htri_mem : ∀ (j : Fin φ.length) (s : Fin 3), s ≠ pickPort j → cubicTriVert φ j s ∈ triSet :=
    fun j s hne => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, rfl⟩⟩
  unfold cubicVCEdges at he
  simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at he
  rcases he with ⟨i, r, rfl⟩ | ⟨j, hj⟩
  · dsimp only
    by_cases hp0 : r.val % 2 = (if a i then 0 else 1)
    · exact Or.inl (Finset.mem_union_left _ (hcyc_mem i r.val r.isLt hp0))
    · right
      by_cases hlt : r.val + 1 < 2 * cubicVCCycleHalf φ
      · have hmod : (r.val + 1) % 2 = (if a i then 0 else 1) := by
          cases ha_i : a i <;> simp only [ha_i, Bool.false_eq_true, ↓reduceIte] at hp0 ⊢ <;> omega
        simpa [C, hlt] using Finset.mem_union_left triSet (hcyc_mem i (r.val + 1) hlt hmod)
      · have hm : r.val = 2 * cubicVCCycleHalf φ - 1 := by have := r.isLt; omega
        have hpar : (0 : Nat) % 2 = if a i then 0 else 1 := by
          cases ha_i : a i
          · simp only [ha_i, Bool.false_eq_true, ↓reduceIte] at hp0 ⊢; omega
          · simp only [ha_i, ↓reduceIte] at hp0 ⊢
        simpa [C, hlt] using Finset.mem_union_left triSet (hcyc_mem i 0 (by omega) hpar)
  · have hpt_cov : ∀ s : Fin 3, cubicLitPort φ j s ∈ cycSet ∨ cubicTriVert φ j s ∈ triSet := fun s => by
      by_cases hs : s = pickPort j
      · subst hs; left
        let ℓ := gjs3LitAt φ[j.val] (pickPort j)
        have hsat : (if ℓ.neg then !(a ℓ.var) else a ℓ.var) = true := hpick_sat j
        have hj := j.isLt; have hs' := (pickPort j).isLt
        have hL : 3 * φ.length ≤ cubicVCCycleHalf φ := le_max_left _ _
        have hlt_if : 2 * (3 * j.val + (pickPort j).val) + (if ℓ.neg then 1 else 0) <
            2 * cubicVCCycleHalf φ := by cases ℓ.neg <;> simp <;> omega
        have hpar : (2 * (3 * j.val + (pickPort j).val) + (if ℓ.neg then 1 else 0)) % 2 =
            if a ℓ.var then 0 else 1 := by
          cases hn : ℓ.neg <;> simp only [hn, Bool.false_eq_true, ↓reduceIte] at hsat ⊢ <;>
            cases ha' : a ℓ.var <;> simp_all
        exact hcyc_mem ℓ.var _ hlt_if hpar
      · exact Or.inr (htri_mem j s hs)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases h0 : (0 : Fin 3) = pickPort j
      · right; exact Finset.mem_union_right _ (htri_mem j 1
          (by intro h; exact absurd (h0.trans h.symm) (by decide)))
      · left; exact Finset.mem_union_right _ (htri_mem j 0 h0)
    · by_cases h0 : (0 : Fin 3) = pickPort j
      · right; exact Finset.mem_union_right _ (htri_mem j 2
          (by intro h; exact absurd (h0.trans h.symm) (by decide)))
      · left; exact Finset.mem_union_right _ (htri_mem j 0 h0)
    · by_cases h1 : (1 : Fin 3) = pickPort j
      · right; exact Finset.mem_union_right _ (htri_mem j 2
          (by intro h; exact absurd (h1.trans h.symm) (by decide)))
      · left; exact Finset.mem_union_right _ (htri_mem j 1 h1)
    · rcases hpt_cov 0 with h | h <;>
        [exact Or.inl (Finset.mem_union_left _ h); exact Or.inr (Finset.mem_union_right _ h)]
    · rcases hpt_cov 1 with h | h <;>
        [exact Or.inl (Finset.mem_union_left _ h); exact Or.inr (Finset.mem_union_right _ h)]
    · rcases hpt_cov 2 with h | h <;>
        [exact Or.inl (Finset.mem_union_left _ h); exact Or.inr (Finset.mem_union_right _ h)]

private theorem threeSATToCubicVC_bwd {n : Nat} (φ : GJS3SAT n) :
    HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ) → IsSat3SAT φ := by
  rintro ⟨C, hC_card, hvc⟩
  let L := cubicVCCycleHalf φ
  have hL2 : 2 ≤ L := le_max_right _ _
  have h2L : 0 < 2 * L := by omega
  let hcyc_inj := @cubicCycV_inj n φ
  let htri_inj := @cubicTriVert_inj n φ
  let hdisj_ct := cubicCycV_ne_triVert φ
  have hedge_cyc : ∀ (i : Fin n) (r : Nat) (hr : r < 2 * L),
      cubicCycV φ i r hr ∈ C ∨
        cubicCycV φ i (if r + 1 < 2 * L then r + 1 else 0) (by split_ifs <;> omega) ∈ C :=
    fun i r hr => by
    refine hvc _ _ (cubicVCEdges_adj φ (e := (_, _)) ?_); unfold cubicVCEdges
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map]
    left; exact ⟨i, ⟨r, hr⟩, rfl⟩
  have hedge_tri : ∀ (j : Fin φ.length) (a b : Fin 3), a ≠ b →
      cubicTriVert φ j a ∈ C ∨ cubicTriVert φ j b ∈ C := fun j a b hab => by
    have hed : ∀ x y : Fin 3, (cubicTriVert φ j x, cubicTriVert φ j y) ∈ cubicVCEdges φ →
        cubicTriVert φ j x ∈ C ∨ cubicTriVert φ j y ∈ C :=
      fun x y hm => hvc _ _ (cubicVCEdges_adj φ (e := (_, _)) hm)
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hed 0 1 (by unfold cubicVCEdges; simp only [List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and]; right; exact ⟨j, by simp⟩)
    · exact hed 0 2 (by unfold cubicVCEdges; simp only [List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and]; right; exact ⟨j, by simp⟩)
    · exact (hed 0 1 (by unfold cubicVCEdges; simp only [List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and]; right; exact ⟨j, by simp⟩)).symm
    · exact absurd rfl hab
    · exact hed 1 2 (by unfold cubicVCEdges; simp only [List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and]; right; exact ⟨j, by simp⟩)
    · exact (hed 0 2 (by unfold cubicVCEdges; simp only [List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and]; right; exact ⟨j, by simp⟩)).symm
    · exact (hed 1 2 (by unfold cubicVCEdges; simp only [List.mem_append, List.mem_flatMap,
        List.mem_finRange, true_and]; right; exact ⟨j, by simp⟩)).symm
    · exact absurd rfl hab
  have hedge_port : ∀ (j : Fin φ.length) (s : Fin 3),
      cubicLitPort φ j s ∈ C ∨ cubicTriVert φ j s ∈ C := fun j s => by
    refine hvc _ _ (cubicVCEdges_adj φ (e := (_, _)) ?_); unfold cubicVCEdges
    simp only [List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    right; refine ⟨j, ?_⟩
    fin_cases s
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_self))))
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  let cycBlock (i : Fin n) : Finset (Fin (threeSATToCubicVCVerts φ)) :=
    (Finset.univ : Finset (Fin (2 * L))).image (fun r => cubicCycV φ i r.val r.isLt)
  let triBlock (j : Fin φ.length) : Finset (Fin (threeSATToCubicVCVerts φ)) :=
    (Finset.univ : Finset (Fin 3)).image (fun s => cubicTriVert φ j s)
  have hcyc_lb : ∀ i : Fin n, L ≤ (C ∩ cycBlock i).card := fun i => by
    let f : Fin L → Fin (threeSATToCubicVCVerts φ) := fun t =>
      if cubicCycV φ i (2 * t.val) (by have := t.isLt; omega) ∈ C then
        cubicCycV φ i (2 * t.val) (by have := t.isLt; omega)
      else cubicCycV φ i (2 * t.val + 1) (by have := t.isLt; omega)
    have hf_mem : ∀ t : Fin L, f t ∈ C ∩ cycBlock i := fun t => by
      dsimp only [f]
      by_cases h0 : cubicCycV φ i (2 * t.val) (by have := t.isLt; omega) ∈ C
      · simp only [h0, ↓reduceIte, Finset.mem_inter, true_and, cycBlock]
        exact Finset.mem_image.mpr ⟨⟨2 * t.val, by have := t.isLt; omega⟩, Finset.mem_univ _, rfl⟩
      · simp only [h0, ↓reduceIte, Finset.mem_inter, cycBlock]
        have h1 := hedge_cyc i (2 * t.val) (by have := t.isLt; omega)
        have hlt : 2 * t.val + 1 < 2 * L := by have := t.isLt; omega
        simp only [hlt, ↓reduceIte] at h1
        exact ⟨h1.resolve_left h0, Finset.mem_image.mpr ⟨⟨2 * t.val + 1, hlt⟩, Finset.mem_univ _, rfl⟩⟩
    have hf_inj : Function.Injective f := fun t₁ t₂ heq => by
      dsimp only [f] at heq; split_ifs at heq <;> have hm := (hcyc_inj heq).2 <;> exact Fin.ext (by omega)
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ = ((Finset.univ : Finset (Fin L)).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (C ∩ cycBlock i).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun t _ => hf_mem t)
  have htri_lb : ∀ j : Fin φ.length, 2 ≤ (C ∩ triBlock j).card := fun j => by
    have h01 := hedge_tri j 0 1 (by decide)
    have h02 := hedge_tri j 0 2 (by decide)
    have h12 := hedge_tri j 1 2 (by decide)
    let S : Finset (Fin (threeSATToCubicVCVerts φ)) := C ∩ triBlock j
    have hm : ∀ s : Fin 3, cubicTriVert φ j s ∈ C → cubicTriVert φ j s ∈ S := fun s hs =>
      Finset.mem_inter.mpr ⟨hs, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    by_cases h0 : cubicTriVert φ j 0 ∈ C
    · by_cases h1 : cubicTriVert φ j 1 ∈ C
      · have hne01 : cubicTriVert φ j 0 ≠ cubicTriVert φ j 1 := fun h => absurd (htri_inj h).2 (by decide)
        calc 2 = ({cubicTriVert φ j 0, cubicTriVert φ j 1} : Finset _).card := by
              rw [Finset.card_pair hne01]
          _ ≤ S.card := Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨hm 0 h0, Finset.singleton_subset_iff.mpr (hm 1 h1)⟩)
      · have h2 := h12.resolve_left h1
        have hne02 : cubicTriVert φ j 0 ≠ cubicTriVert φ j 2 := fun h => absurd (htri_inj h).2 (by decide)
        calc 2 = ({cubicTriVert φ j 0, cubicTriVert φ j 2} : Finset _).card := by
              rw [Finset.card_pair hne02]
          _ ≤ S.card := Finset.card_le_card (Finset.insert_subset_iff.mpr
              ⟨hm 0 h0, Finset.singleton_subset_iff.mpr (hm 2 h2)⟩)
    · have h1 := h01.resolve_left h0; have h2 := h02.resolve_left h0
      have hne12 : cubicTriVert φ j 1 ≠ cubicTriVert φ j 2 := fun h => absurd (htri_inj h).2 (by decide)
      calc 2 = ({cubicTriVert φ j 1, cubicTriVert φ j 2} : Finset _).card := by
            rw [Finset.card_pair hne12]
        _ ≤ S.card := Finset.card_le_card (Finset.insert_subset_iff.mpr
            ⟨hm 1 h1, Finset.singleton_subset_iff.mpr (hm 2 h2)⟩)
  let allCyc : Finset (Fin (threeSATToCubicVCVerts φ)) :=
    (Finset.univ : Finset (Fin n)).biUnion (fun i => C ∩ cycBlock i)
  let allTri : Finset (Fin (threeSATToCubicVCVerts φ)) :=
    (Finset.univ : Finset (Fin φ.length)).biUnion (fun j => C ∩ triBlock j)
  have hdisj_allCyc : ∀ i₁ ∈ (Finset.univ : Finset (Fin n)), ∀ i₂ ∈ (Finset.univ : Finset (Fin n)),
      i₁ ≠ i₂ → Disjoint (C ∩ cycBlock i₁) (C ∩ cycBlock i₂) := fun i₁ _ i₂ _ hi =>
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rw [Finset.mem_inter, Finset.mem_image] at hv1 hv2
      rcases hv1.2 with ⟨r₁, _, rfl⟩; rcases hv2.2 with ⟨r₂, _, hEq⟩
      exact hi (hcyc_inj hEq).1.symm
  have hdisj_allTri : ∀ j₁ ∈ (Finset.univ : Finset (Fin φ.length)),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin φ.length)),
      j₁ ≠ j₂ → Disjoint (C ∩ triBlock j₁) (C ∩ triBlock j₂) := fun j₁ _ j₂ _ hj =>
    Finset.disjoint_left.mpr fun v hv1 hv2 => by
      rw [Finset.mem_inter, Finset.mem_image] at hv1 hv2
      rcases hv1.2 with ⟨s₁, _, rfl⟩; rcases hv2.2 with ⟨s₂, _, hEq⟩
      exact hj (htri_inj hEq).1.symm
  have hdisj_CT : Disjoint allCyc allTri := Finset.disjoint_left.mpr fun v hv1 hv2 => by
    rw [Finset.mem_biUnion] at hv1 hv2
    rcases hv1 with ⟨i, _, hi⟩; rcases hv2 with ⟨j, _, hj⟩
    rw [Finset.mem_inter, Finset.mem_image] at hi hj
    rcases hi.2 with ⟨r, _, rfl⟩; rcases hj.2 with ⟨s, _, hEq⟩
    exact hdisj_ct i r.val r.isLt j s hEq.symm
  have hsub_C : allCyc ∪ allTri ⊆ C := Finset.union_subset
    (Finset.biUnion_subset.mpr fun i _ => Finset.inter_subset_left)
    (Finset.biUnion_subset.mpr fun j _ => Finset.inter_subset_left)
  have hcard_Cyc : allCyc.card = ∑ i : Fin n, (C ∩ cycBlock i).card := Finset.card_biUnion hdisj_allCyc
  have hcard_Tri : allTri.card = ∑ j : Fin φ.length, (C ∩ triBlock j).card := Finset.card_biUnion hdisj_allTri
  have hsum_Cyc : n * L ≤ allCyc.card := by
    rw [hcard_Cyc]; calc n * L = ∑ _i : Fin n, L := by simp
      _ ≤ ∑ i : Fin n, (C ∩ cycBlock i).card := Finset.sum_le_sum fun i _ => hcyc_lb i
  have hsum_Tri : 2 * φ.length ≤ allTri.card := by
    rw [hcard_Tri]; calc 2 * φ.length = ∑ _j : Fin φ.length, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ j : Fin φ.length, (C ∩ triBlock j).card := Finset.sum_le_sum fun j _ => htri_lb j
  have hle_total : allCyc.card + allTri.card ≤ n * L + 2 * φ.length := by
    have h1 : allCyc.card + allTri.card = (allCyc ∪ allTri).card := (Finset.card_union_of_disjoint hdisj_CT).symm
    have h2 := Finset.card_le_card hsub_C
    unfold threeSATToCubicVCTarget at hC_card; dsimp only [L] at *; omega
  have hcyc_eq : ∀ i : Fin n, (C ∩ cycBlock i).card = L := fun i => by
    by_contra hne
    have hgt : L + 1 ≤ (C ∩ cycBlock i).card := by have := hcyc_lb i; omega
    have hstrict : n * L + 1 ≤ allCyc.card := by
      rw [hcard_Cyc]
      calc n * L + 1 = (∑ i' : Fin n, (L + if i' = i then 1 else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i (fun _ => 1)]; simp
        _ ≤ ∑ i' : Fin n, (C ∩ cycBlock i').card := Finset.sum_le_sum fun i' _ => by
            split_ifs with heq
            · subst heq; exact hgt
            · have := hcyc_lb i'; omega
    omega
  have htri_eq : ∀ j : Fin φ.length, (C ∩ triBlock j).card = 2 := fun j => by
    by_contra hne
    have hgt : 3 ≤ (C ∩ triBlock j).card := by have := htri_lb j; omega
    have hstrict : 2 * φ.length + 1 ≤ allTri.card := by
      rw [hcard_Tri]
      calc 2 * φ.length + 1 = (∑ j' : Fin φ.length, (2 + if j' = j then 1 else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j (fun _ => 1)]
            simp [Nat.mul_comm]
        _ ≤ ∑ j' : Fin φ.length, (C ∩ triBlock j').card := Finset.sum_le_sum fun j' _ => by
            split_ifs with heq
            · subst heq; exact hgt
            · have := htri_lb j'; omega
    omega
  have hcyc_pair_exact : ∀ (i : Fin n) (t : Fin L),
      (cubicCycV φ i (2 * t.val) (by have := t.isLt; omega) ∈ C ∧
        cubicCycV φ i (2 * t.val + 1) (by have := t.isLt; omega) ∉ C) ∨
      (cubicCycV φ i (2 * t.val) (by have := t.isLt; omega) ∉ C ∧
        cubicCycV φ i (2 * t.val + 1) (by have := t.isLt; omega) ∈ C) := by
    intro i t
    have hmem_pair : ∀ t' : Fin L,
        cubicCycV φ i (2 * t'.val) (by have := t'.isLt; omega) ∈ C ∨
        cubicCycV φ i (2 * t'.val + 1) (by have := t'.isLt; omega) ∈ C := fun t' => by
      have h := hedge_cyc i (2 * t'.val) (by have := t'.isLt; omega)
      simp only [show 2 * t'.val + 1 < 2 * L by have := t'.isLt; omega, ↓reduceIte] at h
      exact h
    by_cases hb : cubicCycV φ i (2 * t.val) (by have := t.isLt; omega) ∈ C ∧
        cubicCycV φ i (2 * t.val + 1) (by have := t.isLt; omega) ∈ C
    · exfalso
      let g : Fin L → Fin (threeSATToCubicVCVerts φ) := fun t' =>
        if cubicCycV φ i (2 * t'.val) (by have := t'.isLt; omega) ∈ C then
          cubicCycV φ i (2 * t'.val) (by have := t'.isLt; omega)
        else cubicCycV φ i (2 * t'.val + 1) (by have := t'.isLt; omega)
      have hg_inj : Function.Injective g := fun a b hab => by
        dsimp only [g] at hab; split_ifs at hab <;> exact Fin.ext (by have := (hcyc_inj hab).2; omega)
      let extra := cubicCycV φ i (2 * t.val + 1) (by have := t.isLt; omega)
      have hex_not : extra ∉ Finset.univ.image g := fun hx => by
        rcases Finset.mem_image.mp hx with ⟨t', _, ht'⟩
        dsimp only [g, extra] at ht'; split_ifs at ht' with hc
        · exact absurd (hcyc_inj ht').2 (by omega)
        · have : t' = t := Fin.ext (by have := (hcyc_inj ht').2; omega)
          subst this; exact hc hb.1
      have hsub : insert extra (Finset.univ.image g) ⊆ C ∩ cycBlock i := by
        refine Finset.insert_subset_iff.mpr ⟨Finset.mem_inter.mpr ⟨hb.2, Finset.mem_image.mpr
          ⟨⟨2 * t.val + 1, by have := t.isLt; omega⟩, Finset.mem_univ _, rfl⟩⟩,
          Finset.image_subset_iff.mpr fun t' _ => ?_⟩
        dsimp only [g]; split_ifs with hc
        · exact Finset.mem_inter.mpr ⟨hc, Finset.mem_image.mpr
            ⟨⟨2 * t'.val, by have := t'.isLt; omega⟩, Finset.mem_univ _, rfl⟩⟩
        · exact Finset.mem_inter.mpr ⟨(hmem_pair t').resolve_left hc, Finset.mem_image.mpr
            ⟨⟨2 * t'.val + 1, by have := t'.isLt; omega⟩, Finset.mem_univ _, rfl⟩⟩
      have hc_ge : L + 1 ≤ (C ∩ cycBlock i).card := by
        calc L + 1 = (insert extra (Finset.univ.image g)).card := by
              rw [Finset.card_insert_of_notMem hex_not, Finset.card_image_of_injective _ hg_inj]; simp
          _ ≤ (C ∩ cycBlock i).card := Finset.card_le_card hsub
      have := hcyc_eq i; omega
    · rcases hmem_pair t with h0 | h1
      · left; exact ⟨h0, fun h1 => hb ⟨h0, h1⟩⟩
      · right; exact ⟨fun h0 => hb ⟨h0, h1⟩, h1⟩
  let a : Fin n → Bool := fun i =>
    decide (cubicCycV φ i 0 (by omega) ∈ C)
  have hcyc_step : ∀ (i : Fin n) (t : Nat) (ht : t + 1 < L),
      cubicCycV φ i (2 * t) (by omega) ∈ C →
        cubicCycV φ i (2 * (t + 1)) (by omega) ∈ C := fun i t ht hev => by
    have hne1 : cubicCycV φ i (2 * t + 1) (by omega) ∉ C :=
      (hcyc_pair_exact i ⟨t, by omega⟩).elim (fun h => h.2) (fun h => absurd hev h.1)
    have hlink := hedge_cyc i (2 * t + 1) (by omega)
    simp only [show 2 * t + 1 + 1 < 2 * L by omega, ↓reduceIte] at hlink
    simpa [show 2 * t + 1 + 1 = 2 * (t + 1) by omega] using hlink.resolve_left hne1
  have hcyc_reach_end : ∀ (i : Fin n) (t₀ t₁ : Nat) (hle : t₀ ≤ t₁) (ht₁ : t₁ < L),
      cubicCycV φ i (2 * t₀)
          (Nat.mul_lt_mul_of_pos_left (Nat.lt_of_le_of_lt hle ht₁) (by omega)) ∈ C →
        cubicCycV φ i (2 * t₁) (Nat.mul_lt_mul_of_pos_left ht₁ (by omega)) ∈ C := by
    intro i t₀ t₁ hle ht₁ h0
    have hdiff : ∀ d : Nat, ∀ hd : t₀ + d < L,
        cubicCycV φ i (2 * (t₀ + d)) (Nat.mul_lt_mul_of_pos_left hd (by omega)) ∈ C := by
      intro d; induction d with
      | zero => intro hd; simpa using h0
      | succ d' ih => intro hd; exact hcyc_step i (t₀ + d') hd (ih (by omega))
    have := hdiff (t₁ - t₀) (by omega)
    simpa [show t₀ + (t₁ - t₀) = t₁ by omega] using this
  have hcyc_wrap : ∀ i : Fin n,
      cubicCycV φ i (2 * (L - 1)) (by omega) ∈ C →
        cubicCycV φ i 0 (by omega) ∈ C := fun i hlast => by
    have hne1 : cubicCycV φ i (2 * (L - 1) + 1) (by omega) ∉ C :=
      (hcyc_pair_exact i ⟨L - 1, by omega⟩).elim (fun h => h.2) (fun h => absurd hlast h.1)
    have hlink := hedge_cyc i (2 * (L - 1) + 1) (by omega)
    simp only [show ¬(2 * (L - 1) + 1 + 1 < 2 * L) by omega, ↓reduceIte] at hlink
    exact hlink.resolve_left hne1
  have hcyc_all : ∀ (i : Fin n) (t : Nat) (ht : t < L),
      (cubicCycV φ i (2 * t) (by omega) ∈ C ↔ a i = true) ∧
        (cubicCycV φ i (2 * t + 1) (by omega) ∈ C ↔ a i = false) := fun i t ht => by
    have hiff : cubicCycV φ i (2 * t) (by omega) ∈ C ↔ a i = true := by
      constructor
      · intro ht_in
        have hlast := hcyc_reach_end i t (L - 1) (by omega) (by omega) ht_in
        have h0 := hcyc_wrap i hlast
        simp [a, h0]
      · intro ha_true
        have h0 : cubicCycV φ i 0 (by omega) ∈ C := by simpa [a] using ha_true
        exact hcyc_reach_end i 0 t (Nat.zero_le t) ht h0
    refine ⟨hiff, ?_⟩
    rcases hcyc_pair_exact i ⟨t, ht⟩ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have ha : a i = true := hiff.mp h0
      simp [ha, h1]
    · have ha : a i = false := Bool.eq_false_iff.mpr fun ht_t => absurd (hiff.mpr ht_t) h0
      simp [ha, h1]
  refine ⟨a, fun c hc => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  let jF : Fin φ.length := ⟨j, hj⟩
  have hmiss : ∃ s : Fin 3, cubicTriVert φ jF s ∉ C := by
    by_contra hall; push Not at hall
    have h3 : (Finset.univ : Finset (Fin 3)).image (fun s => cubicTriVert φ jF s) ⊆ C ∩ triBlock jF := by
      refine Finset.image_subset_iff.mpr fun s _ =>
        Finset.mem_inter.mpr ⟨hall s, Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩⟩
    have hcard3 : 3 ≤ (C ∩ triBlock jF).card := by
      calc 3 = (Finset.univ : Finset (Fin 3)).card := by simp
        _ = ((Finset.univ : Finset (Fin 3)).image (fun s => cubicTriVert φ jF s)).card :=
            (Finset.card_image_of_injective _ fun s₁ s₂ h => (htri_inj h).2).symm
        _ ≤ (C ∩ triBlock jF).card := Finset.card_le_card h3
    have := htri_eq jF; omega
  obtain ⟨s, hs_not⟩ := hmiss
  have hpt_mem : cubicLitPort φ jF s ∈ C := (hedge_port jF s).resolve_right hs_not
  have h3 : 3 * j + s.val < L := by unfold L cubicVCCycleHalf; omega
  have hsat_lit : evalGJS2Lit a (gjs3LitAt φ[j] s) = true := by
    let ℓ := gjs3LitAt φ[j] s
    have hpt_mem' : cubicCycV φ ℓ.var (2 * (3 * j + s.val) + if ℓ.neg then 1 else 0) (by
        have h2 : 2 * (3 * j + s.val) + (if ℓ.neg then 1 else 0) < 2 * L := by
          cases ℓ.neg <;> simp <;> dsimp only [L] at * <;> omega
        exact h2) ∈ C := hpt_mem
    have ha_eq := hcyc_all ℓ.var (3 * j + s.val) h3
    unfold evalGJS2Lit
    cases hn : ℓ.neg
    · rw [hn] at hpt_mem'; simp only [Bool.false_eq_true, ↓reduceIte] at hpt_mem' ⊢
      exact ha_eq.1.mp (by simpa [Nat.add_zero] using hpt_mem')
    · rw [hn] at hpt_mem'; simp only [↓reduceIte] at hpt_mem' ⊢
      have hf := ha_eq.2.mp hpt_mem'
      rw [hf]; rfl
  unfold evalGJS3Clause
  fin_cases s <;> simp only [gjs3LitAt] at hsat_lit <;> simp [hsat_lit]

/-- **Correctness of `3-SAT → Cubic (Δ ≤ 3) Vertex Cover` (`threeSATToCubicVC_iff`):**
`φ` is satisfiable iff `threeSATToCubicVC φ` admits a vertex cover of cardinality at most
`threeSATToCubicVCTarget φ = n * L + 2 * φ.length`. -/
theorem threeSATToCubicVC_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ HasVertexCover (threeSATToCubicVC φ) (threeSATToCubicVCTarget φ) :=
  ⟨threeSATToCubicVC_fwd φ, threeSATToCubicVC_bwd φ⟩

/-- **Correctness of `3-SAT → Cubic (Δ ≤ 3) Independent Set` (`threeSATToCubicIndSet_iff`):**
`φ` is satisfiable iff `threeSATToCubicVC φ` admits an independent set of size
`threeSATToCubicISTarget φ = n * L + φ.length`. -/
theorem threeSATToCubicIndSet_iff {n : Nat} (φ : GJS3SAT n) :
    IsSat3SAT φ ↔ HasIndSet (threeSATToCubicVC φ) (threeSATToCubicISTarget φ) := by
  rw [threeSATToCubicVC_iff φ, hasVertexCover_iff_hasIndSet_sub]
  have hdiff : threeSATToCubicVCVerts φ - threeSATToCubicVCTarget φ = threeSATToCubicISTarget φ := by
    unfold threeSATToCubicVCVerts threeSATToCubicVCTarget threeSATToCubicISTarget
    have hm : n * (2 * cubicVCCycleHalf φ) = 2 * (n * cubicVCCycleHalf φ) := by ring
    omega
  rw [hdiff]

private def toFinEdgeList (V : Nat) (p : Nat × Nat) : List (Fin V × Fin V) :=
  if h : p.1 < p.2 ∧ p.2 < V then [(⟨p.1, by omega⟩, ⟨p.2, h.2⟩)]
  else if h' : p.2 < p.1 ∧ p.1 < V then [(⟨p.2, by omega⟩, ⟨p.1, h'.2⟩)]
  else []

private theorem toFinEdgeList_length_le (V : Nat) (p : Nat × Nat) : (toFinEdgeList V p).length ≤ 1 := by
  unfold toFinEdgeList; split_ifs <;> simp

private theorem flatMap_length_le_len {α β : Type} (f : α → List β) (hf : ∀ x, (f x).length ≤ 1) :
    ∀ xs : List α, (xs.flatMap f).length ≤ xs.length
  | [] => by simp
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := hf x; have h2 := flatMap_length_le_len f hf xs; omega

/-- Any `graphFromEdges V es` has at most `es.length` undirected edges. -/
theorem edgeCount_graphFromEdges_le (V : Nat) (es : List (Nat × Nat)) :
    edgeCount (graphFromEdges V es) ≤ es.length := by
  unfold edgeCount
  refine Nat.le_trans ((orderedEdges_nodup _).length_le_of_subset fun e he => ?_)
    (flatMap_length_le_len (toFinEdgeList V) (toFinEdgeList_length_le V) es)
  have hmem := (mem_orderedEdges_iff (graphFromEdges V es) e.1 e.2).mp he
  obtain ⟨_, p, hp, hdir⟩ := (graphFromEdges_adj_true es e.1 e.2).mp hmem.2
  refine List.mem_flatMap.mpr ⟨p, hp, ?_⟩
  unfold toFinEdgeList
  rcases hdir with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hcond : p.1 < p.2 ∧ p.2 < V := ⟨h1 ▸ h2 ▸ hmem.1, h2 ▸ e.2.isLt⟩
    simp only [eq_true hcond, ↓reduceDIte, List.mem_singleton]
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · have hlt : p.2 < p.1 := h1 ▸ h2 ▸ hmem.1
    have hnot : ¬(p.1 < p.2 ∧ p.2 < V) := fun h => by omega
    have hcond : p.2 < p.1 ∧ p.1 < V := ⟨hlt, h1 ▸ e.2.isLt⟩
    simp only [eq_false hnot, ↓reduceDIte, eq_true hcond, List.mem_singleton]
    exact Prod.ext (Fin.ext h2.symm) (Fin.ext h1.symm)

/-- For any graph `G : GJSGraph n` with `HasMaxDeg G Δ`, `edgeCount G ≤ Δ * n`. -/
theorem edgeCount_le_maxDeg_mul {n : Nat} (G : GJSGraph n) (Δ : Nat)
    (hΔ : HasMaxDeg G Δ) : edgeCount G ≤ Δ * n := by
  have hsub : ∀ e ∈ orderedEdges G, e ∈ (List.finRange n).flatMap fun u => (nbrs G u).map (u, ·) :=
    fun e he => List.mem_flatMap.mpr ⟨e.1, List.mem_finRange _, List.mem_map.mpr
      ⟨e.2, (mem_nbrs_iff G e.1 e.2).mpr ((mem_orderedEdges_iff G e.1 e.2).mp he).2, rfl⟩⟩
  have hlen : ∀ xs : List (Fin n),
      (xs.flatMap fun u => (nbrs G u).map (u, ·)).length ≤ Δ * xs.length := fun xs => by
    induction xs with
    | nil => simp
    | cons u us ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
          Nat.mul_add, Nat.mul_one]
        have hd : (nbrs G u).length ≤ Δ := hΔ u
        omega
  exact Nat.le_trans ((orderedEdges_nodup G).length_le_of_subset hsub)
    (by simpa [List.length_finRange] using hlen (List.finRange n))

/-! ## Section 2: Polynomial-Bit Lattice Bounds for Planarization & Degree-`4` Reduction -/

/-- Any integer lattice placement `pos` bounded by `B` satisfies `maxAbsPos pos ≤ B + 1`. -/
theorem maxAbsPos_le_of {n : Nat} (pos : Fin n → GridPoint) {B : Nat}
    (hB : ∀ w : Fin n, (pos w).x.natAbs ≤ B ∧ (pos w).y.natAbs ≤ B) :
    maxAbsPos pos ≤ B + 1 := by
  unfold maxAbsPos
  suffices h : ∀ (xs : List (Fin n)) (init : Nat), init ≤ B →
      xs.foldl (fun acc v => max acc (max (pos v).x.natAbs (pos v).y.natAbs)) init ≤ B by
    have := h (List.finRange n) 0 (Nat.zero_le B); omega
  intro xs
  induction xs with
  | nil => intro init hi; exact hi
  | cons x xs ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, Nat.max_le.mpr (hB x)⟩)

/-- Every `n ≥ 0` satisfies `n + 1 ≤ 2 ^ n`. -/
theorem nat_add_one_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Nat.pow_succ]; omega

/-- Upper bound `maxDeg G ≤ n` for any `G : GJSGraph n`. -/
theorem maxDeg_le_verts {n : Nat} (G : GJSGraph n) : maxDeg G ≤ n := by
  rw [maxDeg_le_iff]
  intro u
  have hsub : nbrs G u ⊆ List.finRange n := fun v _ => List.mem_finRange v
  simpa using (nodup_nbrs G u).length_le_of_subset hsub

/-- Upper bound `gjsReduceDegVerts G pos ≤ 8 * (n + 4) ^ 2` together with `n ≤ gjsReduceDegVerts G pos`. -/
theorem gjsReduceDegVerts_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint) :
    n ≤ gjsReduceDegVerts G pos ∧ gjsReduceDegVerts G pos ≤ 8 * (n + 4) ^ 2 := by
  unfold gjsReduceDegVerts reduceDegBlock
  have hm := maxDeg_le_verts G
  have h1 : n * (7 * (maxDeg G + 4)) ≤ n * (7 * (n + 4)) :=
    Nat.mul_le_mul_left n (by omega)
  refine ⟨by omega, ?_⟩
  have h2 : n + n * (7 * (n + 4)) ≤ 8 * (n + 4) ^ 2 := by nlinarith
  omega

private theorem maxAbsPos_ge_one' {n : Nat} (pos : Fin n → GridPoint) : 1 ≤ maxAbsPos pos := by
  unfold maxAbsPos; omega

private theorem abs_intCast_rat (z : Int) : |(z : Rat)| = ((z.natAbs : Nat) : Rat) := by
  rcases Int.natAbs_eq z with h | h
  · have hz : (z : Rat) = ((z.natAbs : Nat) : Rat) := by
      conv_lhs => rw [h]
      simp only [Int.cast_natCast]
    rw [hz, abs_of_nonneg (Nat.cast_nonneg _)]
  · have hz : (z : Rat) = -((z.natAbs : Nat) : Rat) := by
      conv_lhs => rw [h]
      simp only [Int.cast_neg, Int.cast_natCast]
    rw [hz, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

private theorem abs_div_le_one {x y : Rat} (hy : 0 < y) (hxy : |x| ≤ y) : |x / y| ≤ 1 := by
  have hb := abs_le.mp hxy
  exact abs_le.mpr ⟨(le_div_iff₀ hy).mpr (by linarith), (div_le_iff₀ hy).mpr (by linarith)⟩

private theorem cellKindPos_box_bounds (k : PlanarizeCellKind) (i : Fin 41) :
    -2400 ≤ (cellKindPos k i).x ∧ (cellKindPos k i).x ≤ 2400 ∧
      -2400 ≤ (cellKindPos k i).y ∧ (cellKindPos k i).y ≤ 2400 := by
  cases k <;> revert i <;> decide

private theorem coord_natAbs_le (c : Nat) (delta : Int) {B : Nat} (hc : c ≤ B)
    (h1 : -5000 ≤ delta) (h2 : delta ≤ 5000) :
    (10000 * (c : Int) + delta).natAbs ≤ 10000 * B + 10000 := by
  have hc0 : (0 : Int) ≤ (c : Int) := Int.natCast_nonneg c
  have hcb : (c : Int) ≤ (B : Int) := Int.ofNat_le.mpr hc
  omega

private theorem coord0_natAbs_le (c : Nat) {B : Nat} (hc : c ≤ B) :
    (10000 * (c : Int)).natAbs ≤ 10000 * B + 10000 := by
  simpa using coord_natAbs_le c 0 hc (by omega) (by omega)

/-- Coordinate magnitude bound `(10000 * N₁ + 10000)` for `planarizePos`. -/
theorem planarizePos_bounds {n : Nat} (G : GJSGraph n) (w : Fin (gjsPlanarizeVerts G)) :
    (planarizePos G w).x.natAbs ≤ 10000 * gjsPlanarizeVerts G + 10000 ∧
      (planarizePos G w).y.natAbs ≤ 10000 * gjsPlanarizeVerts G + 10000 := by
  unfold planarizePos
  set m := (orderedEdges G).length
  by_cases hw : w.val < n
  · simp only [hw, ↓reduceIte]
    have hn : n ≤ gjsPlanarizeVerts G := by unfold gjsPlanarizeVerts; omega
    constructor <;> omega
  · have hw_lt : w.val < gjsPlanarizeVerts G := w.isLt
    have hm_ne : m ≠ 0 := by
      intro hm0
      have hg : gjsPlanarizeVerts G = n := by unfold gjsPlanarizeVerts; simp [m, hm0]
      omega
    have hm_ne' : (orderedEdges G).length ≠ 0 := hm_ne
    simp only [hw, hm_ne', ↓reduceIte]
    have hm_pos : 0 < (orderedEdges G).length := Nat.pos_of_ne_zero hm_ne
    have hact_le : (activeVerts G).length ≤ gjsPlanarizeVerts G := by
      unfold gjsPlanarizeVerts
      have h45 : (activeVerts G).length ≤ 45 * (activeVerts G).length * (orderedEdges G).length := by
        have h1 : 1 * (45 * (activeVerts G).length) ≤
            (orderedEdges G).length * (45 * (activeVerts G).length) :=
          Nat.mul_le_mul_right _ hm_pos
        nlinarith
      omega
    have hm_le : m ≤ gjsPlanarizeVerts G := by
      unfold gjsPlanarizeVerts
      have ha1 : 1 ≤ (activeVerts G).length := by
        cases hedges : orderedEdges G with
        | nil => simp [hedges] at hm_pos
        | cons e0 es =>
            have he0 : e0.1 ∈ activeVerts G := by
              unfold activeVerts; rw [List.mem_dedup, List.mem_flatMap]
              exact ⟨e0, by simp [hedges], by simp⟩
            exact List.length_pos_of_mem he0
      have h45 : (orderedEdges G).length ≤ 45 * (activeVerts G).length * (orderedEdges G).length := by
        nlinarith
      change (orderedEdges G).length ≤ n + 45 * (activeVerts G).length * (orderedEdges G).length
      omega
    have hc_le : (w.val - n) / 45 / (orderedEdges G).length ≤ gjsPlanarizeVerts G :=
      le_trans (Nat.div_le_self _ _) (le_trans (Nat.div_le_self _ _) (by omega))
    have hj_lt : (w.val - n) / 45 % (orderedEdges G).length < (orderedEdges G).length :=
      Nat.mod_lt _ hm_pos
    have hj_le : (w.val - n) / 45 % (orderedEdges G).length ≤ gjsPlanarizeVerts G :=
      le_of_lt (lt_of_lt_of_le hj_lt hm_le)
    have h0 : 0 ≤ (10000 : Int) * (gjsPlanarizeVerts G : Int) := by omega
    by_cases hc : (w.val - n) / 45 / (orderedEdges G).length < (activeVerts G).length
    · by_cases hloc : (w.val - n) % 45 < 41
      · have hkb := cellKindPos_box_bounds
          (planarizeCellKind G ⟨(w.val - n) / 45 / (orderedEdges G).length, hc⟩
            ⟨(w.val - n) / 45 % (orderedEdges G).length, hj_lt⟩)
          ⟨(w.val - n) % 45, hloc⟩
        simp only [hc, hj_lt, hloc, ↓reduceDIte]
        refine ⟨coord_natAbs_le _ _ hc_le ?_ ?_, coord_natAbs_le _ _ hj_le ?_ ?_⟩ <;> omega
      · simp only [hc, hj_lt, hloc, ↓reduceDIte]
        split_ifs
        all_goals
          dsimp only
          try simp only [sub_eq_add_neg]
          refine ⟨coord_natAbs_le _ _ hc_le ?_ ?_, coord_natAbs_le _ _ hj_le ?_ ?_⟩ <;> omega
    · simp only [hc, ↓reduceDIte]
      exact ⟨coord0_natAbs_le _ hc_le, coord0_natAbs_le _ hj_le⟩

private theorem rat_div_nat_den_le (a : Int) {b : Nat} (hb : 1 ≤ b) :
    ((a : Rat) / (b : Rat)).den ≤ b := by
  have h : (a : Rat) / (b : Rat) = Rat.divInt a (b : Int) := by
    rw [Rat.divInt_eq_div]; push_cast; rfl
  rw [h]
  exact Int.ofNat_le.mp (Int.le_of_dvd (Int.natCast_pos.mpr hb) (Rat.den_dvd a (b : Int)))

private theorem rat_add_den_le (p q : Rat) : (p + q).den ≤ p.den * q.den :=
  Nat.le_of_dvd (Nat.mul_pos p.den_nz.bot_lt q.den_nz.bot_lt) (Rat.add_den_dvd p q)

private theorem rat_mul_den_le (p q : Rat) : (p * q).den ≤ p.den * q.den :=
  Nat.le_of_dvd (Nat.mul_pos p.den_nz.bot_lt q.den_nz.bot_lt) (Rat.mul_den_dvd p q)

private theorem rat_sub_den_le (p q : Rat) : (p - q).den ≤ p.den * q.den :=
  Nat.le_of_dvd (Nat.mul_pos p.den_nz.bot_lt q.den_nz.bot_lt) (Rat.sub_den_dvd p q)

private theorem h3AffinePos_weights_bounds (i : Fin 8) :
    let p := gjsDegSplitter3Pos i
    let w₂ : Rat := (p.y : Rat) / 20
    let w₁ : Rat := (2 * (p.x : Rat) - (p.y : Rat)) / 40
    w₁.den ≤ 40 ∧ w₂.den ≤ 20 ∧ |w₁| ≤ 1 ∧ |w₂| ≤ 1 := by
  intro p w₂ w₁
  have hdw1 : w₁.den ≤ 40 := by
    have hnum : (2 * (p.x : Rat) - (p.y : Rat)) = ((2 * p.x - p.y : Int) : Rat) := by push_cast; rfl
    change ((2 * (p.x : Rat) - (p.y : Rat)) / ((40 : Nat) : Rat)).den ≤ 40
    rw [hnum]; exact rat_div_nat_den_le (2 * p.x - p.y) (by omega)
  have hdw2 : w₂.den ≤ 20 := by
    change ((p.y : Rat) / ((20 : Nat) : Rat)).den ≤ 20
    exact rat_div_nat_den_le p.y (by omega)
  refine ⟨hdw1, hdw2, ?_, ?_⟩ <;>
    (fin_cases i <;> dsimp only [w₁, w₂, p, gjsDegSplitter3Pos, gjsDegSplitter3PosArr] <;> norm_num)

private theorem unitL1_abs_le_one (gp : GridPoint) :
    |(unitL1 gp).x| ≤ 1 ∧ |(unitL1 gp).y| ≤ 1 := by
  unfold unitL1 l1NormGP
  have hx : |(gp.x : Rat)| ≤ ((gp.x.natAbs + gp.y.natAbs : Nat) : Rat) := by
    rw [abs_intCast_rat]; exact_mod_cast Nat.le_add_right gp.x.natAbs gp.y.natAbs
  have hy : |(gp.y : Rat)| ≤ ((gp.x.natAbs + gp.y.natAbs : Nat) : Rat) := by
    rw [abs_intCast_rat]; exact_mod_cast Nat.le_add_left gp.y.natAbs gp.x.natAbs
  by_cases h0 : (gp.x.natAbs + gp.y.natAbs : Nat) = 0
  · simp [h0]
  · have hpos : (0 : Rat) < ((gp.x.natAbs + gp.y.natAbs : Nat) : Rat) := by
      exact_mod_cast Nat.pos_of_ne_zero h0
    exact ⟨abs_div_le_one hpos hx, abs_div_le_one hpos hy⟩

private theorem l1NormGP_vSlots_le {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) {s : GridPoint × Option (Fin n)} (hs : s ∈ vSlots G pos v) :
    l1NormGP s.1 ≤ 4 * maxAbsPos pos := by
  unfold vSlots at hs
  rw [mem_sortByBool, List.mem_append] at hs
  rcases hs with hn | ha
  · rcases List.mem_map.mp hn with ⟨u, _, hu⟩
    have hvec : s.1 = vecGP (pos v) (pos u) := (congrArg Prod.fst hu).symm
    rw [hvec]; dsimp only [vecGP, l1NormGP]
    have hv := natAbs_lt_maxAbsPos pos v
    have hu' := natAbs_lt_maxAbsPos pos u
    have hvx := hv.1; have hvy := hv.2; have hux := hu'.1; have huy := hu'.2
    omega
  · rcases List.mem_map.mp ha with ⟨ax, hax, hax_eq⟩
    have hax_val : s.1 = ax := (congrArg Prod.fst hax_eq).symm
    rw [hax_val]
    have hm := maxAbsPos_ge_one' pos
    have hax_mem := (List.mem_filter.mp hax).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hax_mem
    rcases hax_mem with rfl | rfl | rfl | rfl <;> (dsimp only [l1NormGP]; omega)

private theorem gpToRat_bounds {n : Nat} (pos : Fin n → GridPoint) (u : Fin n) :
    let M := maxAbsPos pos
    (gpToRat (pos u)).x.den = 1 ∧ (gpToRat (pos u)).y.den = 1 ∧
      |(gpToRat (pos u)).x| ≤ (M : Rat) ∧ |(gpToRat (pos u)).y| ≤ (M : Rat) := by
  intro M
  have hlt := natAbs_lt_maxAbsPos pos u
  have hx : |((pos u).x : Rat)| ≤ (M : Rat) := by
    rw [abs_intCast_rat]; exact_mod_cast le_of_lt hlt.1
  have hy : |((pos u).y : Rat)| ≤ (M : Rat) := by
    rw [abs_intCast_rat]; exact_mod_cast le_of_lt hlt.2
  exact ⟨by simp [gpToRat], by simp [gpToRat], hx, hy⟩

private theorem unitL1_slot_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (j : Nat) (hj : j < (vSlots G pos v).length) :
    let M := maxAbsPos pos
    let sl := vSlots G pos v
    let u := unitL1 (sl[j]'hj).1
    u.x.den ≤ 4 * M ∧ u.y.den ≤ 4 * M ∧ |u.x| ≤ 1 ∧ |u.y| ≤ 1 := by
  intro M sl u
  have hl1 := l1NormGP_vSlots_le G pos v (List.getElem_mem hj)
  set d := (sl[j]'hj).1
  have hu := unitL1_abs_le_one d
  refine ⟨?_, ?_, hu.1, hu.2⟩
  · by_cases h0 : l1NormGP d = 0
    · change (unitL1 d).x.den ≤ 4 * M; unfold unitL1; simp [h0]
      have := maxAbsPos_ge_one' pos; omega
    · exact le_trans (rat_div_nat_den_le d.x (Nat.pos_of_ne_zero h0)) hl1
  · by_cases h0 : l1NormGP d = 0
    · change (unitL1 d).y.den ≤ 4 * M; unfold unitL1; simp [h0]
      have := maxAbsPos_ge_one' pos; omega
    · exact le_trans (rat_div_nat_den_le d.y (Nat.pos_of_ne_zero h0)) hl1

private theorem inv_scale_bounds {n : Nat} (pos : Fin n → GridPoint) (k : Nat) (hk : 1 ≤ k) :
    let M := maxAbsPos pos
    let r : Rat := 1 / ((k : Rat) * (M : Rat))
    r.den ≤ k * M ∧ |r| ≤ 1 := by
  intro M r
  have hm : 1 ≤ k * M := Nat.mul_pos hk (maxAbsPos_ge_one' pos)
  have hden : r.den ≤ k * M := by
    simpa [r, Nat.cast_mul] using rat_div_nat_den_le 1 hm
  have hpos : (0 : Rat) < (k : Rat) * (M : Rat) := by
    rw [← Nat.cast_mul]; exact_mod_cast hm
  have habs : |r| ≤ 1 :=
    abs_div_le_one hpos (by rw [abs_of_nonneg (by positivity), ← Nat.cast_mul]; exact_mod_cast hm)
  exact ⟨hden, habs⟩

private theorem portPosR_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (j : Nat) :
    let M := maxAbsPos pos
    (portPosR G pos v j).x.den ≤ 4096 * M ^ 3 ∧
      (portPosR G pos v j).y.den ≤ 4096 * M ^ 3 ∧
      |(portPosR G pos v j).x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(portPosR G pos v j).y| ≤ ((M + 1 : Nat) : Rat) := by
  intro M
  have hm1 : 1 ≤ M := maxAbsPos_ge_one' pos
  have hm_pow : M ^ 2 ≤ M ^ 3 := Nat.pow_le_pow_right hm1 (by omega)
  have hrad := inv_scale_bounds pos 32 (by omega)
  change (reduceRadR pos).den ≤ 32 * M ∧ |reduceRadR pos| ≤ 1 at hrad
  have ho := gpToRat_bounds pos v
  unfold portPosR; dsimp only; split_ifs with hj
  · have hu := unitL1_slot_bounds G pos v j hj
    let sl := vSlots G pos v
    let ux := (unitL1 (sl[j]'hj).1).x
    let uy := (unitL1 (sl[j]'hj).1).y
    have hdx : ((gpToRat (pos v)).x + reduceRadR pos * ux).den ≤ 4096 * M ^ 3 := by
      rw [gpToRat]; dsimp only; rw [Rat.intCast_add_den]
      have hm := rat_mul_den_le (reduceRadR pos) ux
      have h128 : (reduceRadR pos).den * ux.den ≤ 128 * M ^ 2 := by nlinarith [hu.1, hrad.1]
      have h3 : 128 * M ^ 2 ≤ 4096 * M ^ 3 := by nlinarith
      omega
    have hdy : ((gpToRat (pos v)).y + reduceRadR pos * uy).den ≤ 4096 * M ^ 3 := by
      rw [gpToRat]; dsimp only; rw [Rat.intCast_add_den]
      have hm := rat_mul_den_le (reduceRadR pos) uy
      have h128 : (reduceRadR pos).den * uy.den ≤ 128 * M ^ 2 := by nlinarith [hu.2.1, hrad.1]
      have h3 : 128 * M ^ 2 ≤ 4096 * M ^ 3 := by nlinarith
      omega
    have hax : |(gpToRat (pos v)).x + reduceRadR pos * ux| ≤ ((M + 1 : Nat) : Rat) := by
      have hm := abs_mul (reduceRadR pos) ux
      have hle : |reduceRadR pos * ux| ≤ 1 := by
        rw [hm]
        exact le_trans (mul_le_mul_of_nonneg_left hu.2.2.1 (abs_nonneg _)) (by linarith [hrad.2])
      have := abs_add_le (gpToRat (pos v)).x (reduceRadR pos * ux)
      push_cast; linarith [ho.2.2.1]
    have hay : |(gpToRat (pos v)).y + reduceRadR pos * uy| ≤ ((M + 1 : Nat) : Rat) := by
      have hm := abs_mul (reduceRadR pos) uy
      have hle : |reduceRadR pos * uy| ≤ 1 := by
        rw [hm]
        exact le_trans (mul_le_mul_of_nonneg_left hu.2.2.2 (abs_nonneg _)) (by linarith [hrad.2])
      have := abs_add_le (gpToRat (pos v)).y (reduceRadR pos * uy)
      push_cast; linarith [ho.2.2.2]
    exact ⟨hdx, hdy, hax, hay⟩
  · have hm3 : 1 ≤ 4096 * M ^ 3 := by
      have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hm1; omega
    exact ⟨by omega, by omega, by push_cast; linarith [ho.2.2.1],
      by push_cast; linarith [ho.2.2.2]⟩

private theorem hubPosR_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (c : Nat) :
    let M := maxAbsPos pos
    (hubPosR G pos v c).x.den ≤ 4096 * M ^ 3 ∧
      (hubPosR G pos v c).y.den ≤ 4096 * M ^ 3 ∧
      |(hubPosR G pos v c).x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(hubPosR G pos v c).y| ≤ ((M + 1 : Nat) : Rat) := by
  intro M
  have hm1 : 1 ≤ M := maxAbsPos_ge_one' pos
  have hhub := inv_scale_bounds pos 128 (by omega)
  change (reduceHubR pos).den ≤ 128 * M ∧ |reduceHubR pos| ≤ 1 at hhub
  have ho := gpToRat_bounds pos v
  unfold hubPosR; dsimp only; split_ifs with hc
  · have hc1 : c + 1 < (vSlots G pos v).length := Nat.lt_of_succ_lt hc
    have hu1 := unitL1_slot_bounds G pos v (c + 1) hc1
    have hu2 := unitL1_slot_bounds G pos v (c + 2) hc
    have hdiv2_den : ∀ a b : Rat, a.den ≤ 4 * M → b.den ≤ 4 * M →
        ((a + b) / 2).den ≤ 32 * M ^ 2 := fun a b ha hb => by
      have hhalf : (a + b) / 2 = (a + b) * ((1 : Int) / ((2 : Nat) : Rat)) := by ring
      rw [hhalf]
      have hm := rat_mul_den_le (a + b) ((1 : Int) / ((2 : Nat) : Rat))
      have hadd := rat_add_den_le a b
      have h2d : ((1 : Int) / ((2 : Nat) : Rat)).den ≤ 2 := rat_div_nat_den_le 1 (by omega)
      have : a.den * b.den ≤ 16 * M ^ 2 := by nlinarith
      nlinarith
    let sl := vSlots G pos v
    let ux1 := (unitL1 (sl[c + 1]'hc1).1).x
    let ux2 := (unitL1 (sl[c + 2]'hc).1).x
    let uy1 := (unitL1 (sl[c + 1]'hc1).1).y
    let uy2 := (unitL1 (sl[c + 2]'hc).1).y
    have hdx : ((gpToRat (pos v)).x + reduceHubR pos * ((ux1 + ux2) / 2)).den ≤ 4096 * M ^ 3 := by
      rw [gpToRat]; dsimp only; rw [Rat.intCast_add_den]
      have hm := rat_mul_den_le (reduceHubR pos) ((ux1 + ux2) / 2)
      have hd2 := hdiv2_den _ _ hu1.1 hu2.1
      have hmul : (reduceHubR pos).den * ((ux1 + ux2) / 2).den ≤ (128 * M) * (32 * M ^ 2) :=
        Nat.mul_le_mul hhub.1 hd2
      nlinarith
    have hdy : ((gpToRat (pos v)).y + reduceHubR pos * ((uy1 + uy2) / 2)).den ≤ 4096 * M ^ 3 := by
      rw [gpToRat]; dsimp only; rw [Rat.intCast_add_den]
      have hm := rat_mul_den_le (reduceHubR pos) ((uy1 + uy2) / 2)
      have hd2 := hdiv2_den _ _ hu1.2.1 hu2.2.1
      have hmul : (reduceHubR pos).den * ((uy1 + uy2) / 2).den ≤ (128 * M) * (32 * M ^ 2) :=
        Nat.mul_le_mul hhub.1 hd2
      nlinarith
    have havg_abs : ∀ x y : Rat, |x| ≤ 1 → |y| ≤ 1 → |(x + y) / 2| ≤ 1 := fun x y hx hy =>
      abs_div_le_one (by norm_num) (le_trans (abs_add_le x y) (by linarith))
    have hax : |(gpToRat (pos v)).x + reduceHubR pos * ((ux1 + ux2) / 2)| ≤ ((M + 1 : Nat) : Rat) := by
      have hm := abs_mul (reduceHubR pos) ((ux1 + ux2) / 2)
      have hle : |reduceHubR pos * ((ux1 + ux2) / 2)| ≤ 1 := by
        rw [hm]
        exact le_trans (mul_le_mul_of_nonneg_left (havg_abs _ _ hu1.2.2.1 hu2.2.2.1) (abs_nonneg _))
          (by linarith [hhub.2])
      have := abs_add_le (gpToRat (pos v)).x (reduceHubR pos * ((ux1 + ux2) / 2))
      push_cast; linarith [ho.2.2.1]
    have hay : |(gpToRat (pos v)).y + reduceHubR pos * ((uy1 + uy2) / 2)| ≤ ((M + 1 : Nat) : Rat) := by
      have hm := abs_mul (reduceHubR pos) ((uy1 + uy2) / 2)
      have hle : |reduceHubR pos * ((uy1 + uy2) / 2)| ≤ 1 := by
        rw [hm]
        exact le_trans (mul_le_mul_of_nonneg_left (havg_abs _ _ hu1.2.2.2 hu2.2.2.2) (abs_nonneg _))
          (by linarith [hhub.2])
      have := abs_add_le (gpToRat (pos v)).y (reduceHubR pos * ((uy1 + uy2) / 2))
      push_cast; linarith [ho.2.2.2]
    exact ⟨hdx, hdy, hax, hay⟩
  · have hm3 : 1 ≤ 4096 * M ^ 3 := by
      have : 1 ≤ M ^ 3 := Nat.one_le_pow 3 M hm1; omega
    exact ⟨by omega, by omega, by push_cast; linarith [ho.2.2.1],
      by push_cast; linarith [ho.2.2.2]⟩

private theorem h3AffinePos_bounds (M N₂ : Nat) (P₀ P₁ P₂ : RatPoint) (i : Fin 8)
    (hd0x : P₀.x.den ≤ 4096 * M ^ 3) (hd0y : P₀.y.den ≤ 4096 * M ^ 3)
    (hd1x : P₁.x.den ≤ 4096 * M ^ 3) (hd1y : P₁.y.den ≤ 4096 * M ^ 3)
    (hd2x : P₂.x.den ≤ 4096 * M ^ 3) (hd2y : P₂.y.den ≤ 4096 * M ^ 3)
    (ha0x : |P₀.x| ≤ ((M + 1 : Nat) : Rat)) (ha0y : |P₀.y| ≤ ((M + 1 : Nat) : Rat))
    (ha1x : |P₁.x| ≤ ((M + 1 : Nat) : Rat)) (ha1y : |P₁.y| ≤ ((M + 1 : Nat) : Rat))
    (ha2x : |P₂.x| ≤ ((M + 1 : Nat) : Rat)) (ha2y : |P₂.y| ≤ ((M + 1 : Nat) : Rat)) :
    (h3AffinePos P₀ P₁ P₂ i).x.den ≤ 2 ^ 70 * M ^ 15 ∧
      (h3AffinePos P₀ P₁ P₂ i).y.den ≤ 2 ^ 70 * M ^ 15 ∧
      |(h3AffinePos P₀ P₁ P₂ i).x| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) ∧
      |(h3AffinePos P₀ P₁ P₂ i).y| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) := by
  obtain ⟨hw1_d, hw2_d, hw1_a, hw2_a⟩ := h3AffinePos_weights_bounds i
  set w₂ : Rat := ((gjsDegSplitter3Pos i).y : Rat) / 20
  set w₁ : Rat := (2 * ((gjsDegSplitter3Pos i).x : Rat) - ((gjsDegSplitter3Pos i).y : Rat)) / 40
  have hd_comb : ∀ a b c : Rat, a.den ≤ 4096 * M ^ 3 → b.den ≤ 4096 * M ^ 3 →
      c.den ≤ 4096 * M ^ 3 →
      (a + w₁ * (b - a) + w₂ * (c - a)).den ≤ 2 ^ 70 * M ^ 15 := fun a b c ha hb hc => by
    have hba : (b - a).den ≤ 4096 ^ 2 * M ^ 6 := by
      calc (b - a).den ≤ b.den * a.den := rat_sub_den_le b a
        _ ≤ (4096 * M ^ 3) * (4096 * M ^ 3) := Nat.mul_le_mul hb ha
        _ = 4096 ^ 2 * M ^ 6 := by ring
    have hca : (c - a).den ≤ 4096 ^ 2 * M ^ 6 := by
      calc (c - a).den ≤ c.den * a.den := rat_sub_den_le c a
        _ ≤ (4096 * M ^ 3) * (4096 * M ^ 3) := Nat.mul_le_mul hc ha
        _ = 4096 ^ 2 * M ^ 6 := by ring
    have ht1 : (w₁ * (b - a)).den ≤ 40 * 4096 ^ 2 * M ^ 6 := by
      calc (w₁ * (b - a)).den ≤ w₁.den * (b - a).den := rat_mul_den_le w₁ (b - a)
        _ ≤ 40 * (4096 ^ 2 * M ^ 6) := Nat.mul_le_mul hw1_d hba
        _ = 40 * 4096 ^ 2 * M ^ 6 := by ring
    have ht2 : (w₂ * (c - a)).den ≤ 20 * 4096 ^ 2 * M ^ 6 := by
      calc (w₂ * (c - a)).den ≤ w₂.den * (c - a).den := rat_mul_den_le w₂ (c - a)
        _ ≤ 20 * (4096 ^ 2 * M ^ 6) := Nat.mul_le_mul hw2_d hca
        _ = 20 * 4096 ^ 2 * M ^ 6 := by ring
    have hs1 : (a + w₁ * (b - a)).den ≤ 40 * 4096 ^ 3 * M ^ 9 := by
      calc (a + w₁ * (b - a)).den ≤ a.den * (w₁ * (b - a)).den := rat_add_den_le a (w₁ * (b - a))
        _ ≤ (4096 * M ^ 3) * (40 * 4096 ^ 2 * M ^ 6) := Nat.mul_le_mul ha ht1
        _ = 40 * 4096 ^ 3 * M ^ 9 := by ring
    have hs2 : (a + w₁ * (b - a) + w₂ * (c - a)).den ≤ 800 * 4096 ^ 5 * M ^ 15 := by
      calc (a + w₁ * (b - a) + w₂ * (c - a)).den ≤
          (a + w₁ * (b - a)).den * (w₂ * (c - a)).den :=
            rat_add_den_le (a + w₁ * (b - a)) (w₂ * (c - a))
        _ ≤ (40 * 4096 ^ 3 * M ^ 9) * (20 * 4096 ^ 2 * M ^ 6) := Nat.mul_le_mul hs1 ht2
        _ = 800 * 4096 ^ 5 * M ^ 15 := by ring
    have hconst : 800 * 4096 ^ 5 ≤ 2 ^ 70 := by decide
    exact le_trans hs2 (Nat.mul_le_mul_right (M ^ 15) hconst)
  have ha_comb : ∀ a b c : Rat, |a| ≤ ((M + 1 : Nat) : Rat) →
      |b| ≤ ((M + 1 : Nat) : Rat) → |c| ≤ ((M + 1 : Nat) : Rat) →
      |a + w₁ * (b - a) + w₂ * (c - a)| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) := fun a b c ha hb hc => by
    have hba : |b - a| ≤ 2 * ((M + 1 : Nat) : Rat) := by
      have := abs_sub_le b 0 a; simp at this; linarith
    have hca : |c - a| ≤ 2 * ((M + 1 : Nat) : Rat) := by
      have := abs_sub_le c 0 a; simp at this; linarith
    have ht1 : |w₁ * (b - a)| ≤ 2 * ((M + 1 : Nat) : Rat) := by
      rw [abs_mul]; exact le_trans (mul_le_mul hw1_a hba (abs_nonneg _) (by positivity)) (by linarith)
    have ht2 : |w₂ * (c - a)| ≤ 2 * ((M + 1 : Nat) : Rat) := by
      rw [abs_mul]; exact le_trans (mul_le_mul hw2_a hca (abs_nonneg _) (by positivity)) (by linarith)
    have hall : |a + w₁ * (b - a) + w₂ * (c - a)| ≤ 5 * ((M + 1 : Nat) : Rat) := by
      have h1 := abs_add_le (a + w₁ * (b - a)) (w₂ * (c - a))
      have h2 := abs_add_le a (w₁ * (b - a))
      linarith
    have h5 : 5 * (M + 1) ≤ 6 * (M + 10 + N₂) := by omega
    exact le_trans hall (by exact_mod_cast h5)
  exact ⟨hd_comb _ _ _ hd0x hd1x hd2x, hd_comb _ _ _ hd0y hd1y hd2y,
    ha_comb _ _ _ ha0x ha1x ha2x, ha_comb _ _ _ ha0y ha1y ha2y⟩

private theorem h3CopyTri_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (v : Fin n) (k t : Nat) :
    let M := maxAbsPos pos
    (h3CopyTri G pos v k t).1.x.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).1.y.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).2.1.x.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).2.1.y.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).2.2.x.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).2.2.y.den ≤ 4096 * M ^ 3 ∧
      |(h3CopyTri G pos v k t).1.x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).1.y| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).2.1.x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).2.1.y| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).2.2.x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).2.2.y| ≤ ((M + 1 : Nat) : Rat) := by
  intro M
  have hP0 : (h3CopyTri G pos v k t).1.x.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).1.y.den ≤ 4096 * M ^ 3 ∧
      |(h3CopyTri G pos v k t).1.x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).1.y| ≤ ((M + 1 : Nat) : Rat) := by
    unfold h3CopyTri; dsimp only
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]; exact portPosR_bounds G pos v 0
    · simp only [ht0, ↓reduceIte]; exact hubPosR_bounds G pos v (t - 1)
  have hP1 : (h3CopyTri G pos v k t).2.1.x.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).2.1.y.den ≤ 4096 * M ^ 3 ∧
      |(h3CopyTri G pos v k t).2.1.x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).2.1.y| ≤ ((M + 1 : Nat) : Rat) := by
    unfold h3CopyTri; dsimp only
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]; exact portPosR_bounds G pos v 1
    · by_cases htk : t + 1 < k - 2
      · simp only [ht0, htk, ↓reduceIte]; exact portPosR_bounds G pos v (t + 1)
      · simp only [ht0, htk, ↓reduceIte]; exact portPosR_bounds G pos v (k - 2)
  have hP2 : (h3CopyTri G pos v k t).2.2.x.den ≤ 4096 * M ^ 3 ∧
      (h3CopyTri G pos v k t).2.2.y.den ≤ 4096 * M ^ 3 ∧
      |(h3CopyTri G pos v k t).2.2.x| ≤ ((M + 1 : Nat) : Rat) ∧
      |(h3CopyTri G pos v k t).2.2.y| ≤ ((M + 1 : Nat) : Rat) := by
    unfold h3CopyTri; dsimp only
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]; exact hubPosR_bounds G pos v 0
    · by_cases htk : t + 1 < k - 2
      · simp only [ht0, htk, ↓reduceIte]; exact hubPosR_bounds G pos v t
      · simp only [ht0, htk, ↓reduceIte]; exact portPosR_bounds G pos v (k - 1)
  exact ⟨hP0.1, hP0.2.1, hP1.1, hP1.2.1, hP2.1, hP2.2.1,
    hP0.2.2.1, hP0.2.2.2, hP1.2.2.1, hP1.2.2.2, hP2.2.2.1, hP2.2.2.2⟩

private theorem reducePosR_entry_bounds {n : Nat} (G : GJSGraph n) (pos : Fin n → GridPoint)
    (w : Fin (gjsReduceDegVerts G pos)) :
    let M := maxAbsPos pos
    let N₂ := gjsReduceDegVerts G pos
    (reducePosR G pos w).x.den ≤ 2 ^ 70 * M ^ 15 ∧
      (reducePosR G pos w).y.den ≤ 2 ^ 70 * M ^ 15 ∧
      |(reducePosR G pos w).x| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) ∧
      |(reducePosR G pos w).y| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) := by
  intro M N₂
  have hm1 : 1 ≤ M := maxAbsPos_ge_one' pos
  have hm_pow : ∀ a b : Nat, a ≤ b → M ^ a ≤ M ^ b := fun a b hab => Nat.pow_le_pow_right hm1 hab
  have htriv_den : 1 ≤ 2 ^ 70 * M ^ 15 := Nat.mul_pos (by positivity) (Nat.pow_pos hm1)
  have htriv_abs : ∀ z : Rat, |z| ≤ ((M + 10 + N₂ : Nat) : Rat) →
      |z| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) := fun z hz => by
    have h16 : M + 10 + N₂ ≤ 6 * (M + 10 + N₂) := by omega
    exact le_trans hz (by exact_mod_cast h16)
  have hlift_p : ∀ r : Rat, r.den ≤ 4096 * M ^ 3 → r.den ≤ 2 ^ 70 * M ^ 15 := fun r hr => by
    have h4096 : 4096 ≤ 2 ^ 70 := by decide
    have hmp : M ^ 3 ≤ M ^ 15 := hm_pow 3 15 (by omega)
    exact le_trans hr (Nat.mul_le_mul h4096 hmp)
  have hpad : (⟨(M : Rat) + 10 + (w.val : Rat), (0 : Rat)⟩ : RatPoint).x.den ≤ 2 ^ 70 * M ^ 15 ∧
      (⟨(M : Rat) + 10 + (w.val : Rat), (0 : Rat)⟩ : RatPoint).y.den ≤ 2 ^ 70 * M ^ 15 ∧
      |(⟨(M : Rat) + 10 + (w.val : Rat), (0 : Rat)⟩ : RatPoint).x| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) ∧
      |(⟨(M : Rat) + 10 + (w.val : Rat), (0 : Rat)⟩ : RatPoint).y| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) := by
    dsimp only
    have hw_lt : w.val ≤ N₂ := le_of_lt w.isLt
    have hsum_eq : (M : Rat) + 10 + (w.val : Rat) = ((M + 10 + w.val : Nat) : Rat) := by
      push_cast; rfl
    have hx_den : ((M : Rat) + 10 + (w.val : Rat)).den = 1 := by rw [hsum_eq]; simp
    have hx : |(M : Rat) + 10 + (w.val : Rat)| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat) := by
      rw [hsum_eq, abs_of_nonneg (by positivity)]
      exact_mod_cast (by omega : M + 10 + w.val ≤ 6 * (M + 10 + N₂))
    have hy_den : ((0 : Rat).den) = 1 := rfl
    exact ⟨by rw [hx_den]; exact htriv_den, by rw [hy_den]; exact htriv_den, hx,
      by rw [abs_zero]; exact Nat.cast_nonneg _⟩
  unfold reducePosR; dsimp only
  by_cases hw : w.val < n
  · simp only [hw, ↓reduceDIte]
    by_cases h5 : 5 ≤ deg G ⟨w.val, hw⟩
    · simp only [h5, ↓reduceIte]; exact hpad
    · simp only [h5, ↓reduceIte]
      have ho := gpToRat_bounds pos ⟨w.val, hw⟩
      exact ⟨by rw [ho.1]; exact htriv_den, by rw [ho.2.1]; exact htriv_den,
        htriv_abs _ (le_trans ho.2.2.1 (by exact_mod_cast (by omega : M ≤ M + 10 + N₂))),
        htriv_abs _ (le_trans ho.2.2.2 (by exact_mod_cast (by omega : M ≤ M + 10 + N₂)))⟩
  · simp only [hw, ↓reduceDIte]
    split_ifs
    · have hp := portPosR_bounds G pos ⟨(w.val - n) / (7 * reduceDegBlock G), by assumption⟩
        ((w.val - n) % (7 * reduceDegBlock G))
      exact ⟨hlift_p _ hp.1, hlift_p _ hp.2.1,
        htriv_abs _ (le_trans hp.2.2.1 (by exact_mod_cast (by omega : M + 1 ≤ M + 10 + N₂))),
        htriv_abs _ (le_trans hp.2.2.2 (by exact_mod_cast (by omega : M + 1 ≤ M + 10 + N₂)))⟩
    · have hh := hubPosR_bounds G pos ⟨(w.val - n) / (7 * reduceDegBlock G), by assumption⟩
        ((w.val - n) % (7 * reduceDegBlock G) - reduceDegBlock G)
      exact ⟨hlift_p _ hh.1, hlift_p _ hh.2.1,
        htriv_abs _ (le_trans hh.2.2.1 (by exact_mod_cast (by omega : M + 1 ≤ M + 10 + N₂))),
        htriv_abs _ (le_trans hh.2.2.2 (by exact_mod_cast (by omega : M + 1 ≤ M + 10 + N₂)))⟩
    · have ht := h3CopyTri_bounds G pos ⟨(w.val - n) / (7 * reduceDegBlock G), by assumption⟩
        (vSlots G pos ⟨(w.val - n) / (7 * reduceDegBlock G), by assumption⟩).length
        (((w.val - n) % (7 * reduceDegBlock G) - 2 * reduceDegBlock G) / 5)
      exact h3AffinePos_bounds M N₂ _ _ _ _ ht.1 ht.2.1 ht.2.2.1 ht.2.2.2.1 ht.2.2.2.2.1 ht.2.2.2.2.2.1
        ht.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2.2.1
        ht.2.2.2.2.2.2.2.2.2.2.1 ht.2.2.2.2.2.2.2.2.2.2.2
    all_goals exact hpad

private theorem ratCommonDenom_le_pow (rs : List Rat) (B : Nat) (hB : ∀ r ∈ rs, r.den ≤ B) :
    ratCommonDenom rs ≤ B ^ rs.length := by
  unfold ratCommonDenom
  suffices h : ∀ (l : List Rat) (acc A : Nat),
      acc ≤ A → (∀ r ∈ l, r.den ≤ B) →
      l.foldl (fun a q => a * q.den) acc ≤ A * B ^ l.length by
    simpa using h rs 1 1 (le_refl 1) hB
  intro l
  induction l with
  | nil => intro acc A ha _; simpa using ha
  | cons x xs ih =>
      intro acc A ha hmem
      simp only [List.foldl_cons, List.length_cons]
      have hx : x.den ≤ B := hmem x List.mem_cons_self
      have hmul : acc * x.den ≤ A * B := Nat.mul_le_mul ha hx
      have hrec := ih (acc * x.den) (A * B) hmul fun y hy => hmem y (List.mem_cons_of_mem _ hy)
      rw [Nat.pow_succ', ← Nat.mul_assoc]
      exact hrec

private theorem coords_ratPair_length {n : Nat} (posR : Fin n → RatPoint) :
    ((List.finRange n).flatMap fun w => [(posR w).x, (posR w).y]).length = 2 * n := by
  have hf : ∀ xs : List (Fin n), (xs.flatMap fun w => [(posR w).x, (posR w).y]).length =
      2 * xs.length := fun xs => by
    induction xs with
    | nil => simp
    | cons _ _ ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
  rw [hf, List.length_finRange]

private theorem scaleRatInt_bound_helper (D N₂ M : Nat) (r : Rat)
    (hD_le : D ≤ 2 ^ (30 * N₂ ^ 2 + 560 * N₂))
    (hbound_mag : 6 * (M + 10 + N₂) ≤ 2 ^ (N₂ + 16))
    (hdvd : r.den ∣ D) (hmag : |r| ≤ ((6 * (M + 10 + N₂) : Nat) : Rat)) :
    (scaleRatInt D r).natAbs < 2 ^ (1024 * (N₂ + 1) ^ 2) := by
  have hcoe := scaleRatInt_coe hdvd
  have hnat : ((scaleRatInt D r).natAbs : Rat) = (D : Rat) * |r| := by
    rw [← abs_intCast_rat (scaleRatInt D r), hcoe, abs_mul, abs_of_nonneg (Nat.cast_nonneg D)]
  have hmul : (D : Rat) * |r| ≤
      ((2 ^ (30 * N₂ ^ 2 + 560 * N₂) : Nat) : Rat) * ((2 ^ (N₂ + 16) : Nat) : Rat) := by
    have hDr : (D : Rat) ≤ ((2 ^ (30 * N₂ ^ 2 + 560 * N₂) : Nat) : Rat) := by exact_mod_cast hD_le
    have hmr : |r| ≤ ((2 ^ (N₂ + 16) : Nat) : Rat) := le_trans hmag (by exact_mod_cast hbound_mag)
    exact mul_le_mul hDr hmr (abs_nonneg r) (Nat.cast_nonneg _)
  have hle_nat : (scaleRatInt D r).natAbs ≤ 2 ^ (30 * N₂ ^ 2 + 560 * N₂) * 2 ^ (N₂ + 16) := by
    have hle_r : ((scaleRatInt D r).natAbs : Rat) ≤
        ((2 ^ (30 * N₂ ^ 2 + 560 * N₂) * 2 ^ (N₂ + 16) : Nat) : Rat) := by
      rw [hnat, Nat.cast_mul]
      exact hmul
    exact_mod_cast hle_r
  rw [← Nat.pow_add] at hle_nat
  have hexp_lt : (30 * N₂ ^ 2 + 560 * N₂) + (N₂ + 16) < 1024 * (N₂ + 1) ^ 2 := by
    clear * -
    nlinarith
  exact lt_of_le_of_lt hle_nat (Nat.pow_lt_pow_right (by omega) hexp_lt)

/-- Certifies that `ratToGridPos (reducePosR (gjsPlanarize3Color G₀) (planarizePos G₀)).2` is a
valid crossing-free straight-line `GridPoint` embedding whose coordinates stay strictly below
`2 ^ (1024 * (N₂ + 1) ^ 2)`. -/
theorem planarBounded_of_gjsPlanarizeReduce {n₀ : Nat} (G₀ : GJSGraph n₀) :
    let G₁ := gjsPlanarize3Color G₀
    let pos₁ := planarizePos G₀
    let G₂ := gjsReduceDegTo4 G₁ pos₁
    let N₂ := gjsReduceDegVerts G₁ pos₁
    ∃ pos₂ : Fin N₂ → GridPoint,
      ValidDrawing G₂ pos₂ ∧ crossingCount G₂ pos₂ = 0 ∧
        ∀ v : Fin N₂, (pos₂ v).x.natAbs < 2 ^ (1024 * (N₂ + 1) ^ 2) ∧
          (pos₂ v).y.natAbs < 2 ^ (1024 * (N₂ + 1) ^ 2) := by
  intro G₁ pos₁ G₂ N₂
  have hvd1 := gjsPlanarize3Color_validDrawing G₀
  have hvrat := gjsReduceDegTo4_validRatDrawing G₁ pos₁ hvd1.1 hvd1.2
  have hzrat := gjsReduceDegTo4_ratCrossingZero G₁ pos₁ hvd1.1 hvd1.2
  let posR := reducePosR G₁ pos₁
  have hv2 := ratToGridPos_validDrawing G₂ posR hvrat hzrat
  let pos₂ := (ratToGridPos posR).2
  refine ⟨pos₂, hv2.1, hv2.2, fun v => ?_⟩
  let N₁ := gjsPlanarizeVerts G₀
  have hN12 : N₁ ≤ N₂ := (gjsReduceDegVerts_bounds G₁ pos₁).1
  have hM_le_B : maxAbsPos pos₁ ≤ 10000 * N₁ + 10001 :=
    maxAbsPos_le_of pos₁ (planarizePos_bounds G₀)
  have hM_le_N2 : maxAbsPos pos₁ ≤ 10001 * (N₂ + 1) := by
    have : 10000 * N₁ + 10001 ≤ 10001 * (N₁ + 1) := by omega
    exact le_trans hM_le_B (le_trans this (Nat.mul_le_mul_left 10001 (by omega)))
  have hN2_pow : N₂ + 1 ≤ 2 ^ N₂ := nat_add_one_le_two_pow N₂
  have hM_pow : maxAbsPos pos₁ ≤ 2 ^ (N₂ + 14) := by
    have h14 : 10001 ≤ 2 ^ 14 := by decide
    have hmul : 10001 * (N₂ + 1) ≤ 2 ^ 14 * 2 ^ N₂ := Nat.mul_le_mul h14 hN2_pow
    rw [← Nat.pow_add, Nat.add_comm 14 N₂] at hmul
    exact le_trans hM_le_N2 hmul
  have hden_each : ∀ r ∈ (List.finRange N₂).flatMap (fun w => [(posR w).x, (posR w).y]),
      r.den ≤ 2 ^ (15 * N₂ + 280) := by
    intro r hr
    rcases List.mem_flatMap.mp hr with ⟨w, _, hw⟩
    have hbd := reducePosR_entry_bounds G₁ pos₁ w
    have hden_w : r.den ≤ 2 ^ 70 * (maxAbsPos pos₁) ^ 15 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hbd.1
      · exact hbd.2.1
    have hM15 : (maxAbsPos pos₁) ^ 15 ≤ 2 ^ (15 * N₂ + 210) := by
      have hp := Nat.pow_le_pow_left hM_pow 15
      rw [← Nat.pow_mul, show (N₂ + 14) * 15 = 15 * N₂ + 210 by ring] at hp
      exact hp
    have htot := Nat.mul_le_mul_left (2 ^ 70) hM15
    rw [← Nat.pow_add, show 70 + (15 * N₂ + 210) = 15 * N₂ + 280 by omega] at htot
    exact le_trans hden_w htot
  let coords : List Rat := (List.finRange N₂).flatMap fun w => [(posR w).x, (posR w).y]
  let D := ratCommonDenom coords
  have hclen : coords.length = 2 * N₂ := coords_ratPair_length posR
  have hD_le : D ≤ 2 ^ (30 * N₂ ^ 2 + 560 * N₂) := by
    have hr := ratCommonDenom_le_pow coords (2 ^ (15 * N₂ + 280)) hden_each
    rw [hclen, ← Nat.pow_mul] at hr
    have hexp : (15 * N₂ + 280) * (2 * N₂) = 30 * N₂ ^ 2 + 560 * N₂ := by ring
    rwa [hexp] at hr
  have hbd_v := reducePosR_entry_bounds G₁ pos₁ v
  have hbound_mag : 6 * (maxAbsPos pos₁ + 10 + N₂) ≤ 2 ^ (N₂ + 16) := by
    have h6_1 : 6 * (maxAbsPos pos₁ + 10 + N₂) ≤ 2 ^ 16 * (N₂ + 1) := by nlinarith
    have h16 : 2 ^ 16 * (N₂ + 1) ≤ 2 ^ 16 * 2 ^ N₂ := Nat.mul_le_mul_left _ hN2_pow
    rw [← Nat.pow_add, Nat.add_comm 16 N₂] at h16
    exact le_trans h6_1 h16
  have hx_mem : (posR v).x ∈ coords :=
    List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩
  have hy_mem : (posR v).y ∈ coords :=
    List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by simp⟩
  exact ⟨scaleRatInt_bound_helper D N₂ (maxAbsPos pos₁) (posR v).x hD_le hbound_mag
      (den_dvd_ratCommonDenom coords hx_mem) hbd_v.2.2.1,
    scaleRatInt_bound_helper D N₂ (maxAbsPos pos₁) (posR v).y hD_le hbound_mag
      (den_dvd_ratCommonDenom coords hy_mem) hbd_v.2.2.2⟩

/-! ## Section 3: Constructive Brooks' Degree-`3` Boundary Contrast (`deg3_noK4_threeColorable`) -/

/-- Proper `3`-coloring restricted to a vertex subset `S : Finset (Fin n)`. -/
def IsProperOn {n : Nat} (G : GJSGraph n) (S : Finset (Fin n)) (χ : Fin n → Fin 3) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.adj u v = true → χ u ≠ χ v

/-- Existence of a proper `3`-coloring on induced subgraph `G[S]`. -/
def IsKColorableOn {n : Nat} (G : GJSGraph n) (S : Finset (Fin n)) : Prop :=
  ∃ χ : Fin n → Fin 3, IsProperOn G S χ

/-- Neighbors of `u` inside vertex subset `S`. -/
def nbrsIn {n : Nat} (G : GJSGraph n) (S : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  S.filter fun v => G.adj u v = true

private theorem mem_nbrsIn {n : Nat} (G : GJSGraph n) (S : Finset (Fin n)) (u v : Fin n) :
    v ∈ nbrsIn G S u ↔ v ∈ S ∧ G.adj u v = true := by
  simp [nbrsIn]

private theorem nbrsIn_card_le {n : Nat} (G : GJSGraph n) (h3 : DegAtMost3 G)
    (S : Finset (Fin n)) (u : Fin n) : (nbrsIn G S u).card ≤ 3 := by
  have hsub : nbrsIn G S u ⊆ (nbrs G u).toFinset := fun v hv =>
    List.mem_toFinset.mpr ((mem_nbrs_iff G u v).mpr ((mem_nbrsIn G S u v).mp hv).2)
  calc (nbrsIn G S u).card ≤ (nbrs G u).toFinset.card := Finset.card_le_card hsub
    _ = (nbrs G u).length := List.toFinset_card_of_nodup (nodup_nbrs G u)
    _ ≤ 3 := h3 u

private theorem exists_fin3_not_mem (F : Finset (Fin 3)) (hF : F.card ≤ 2) :
    ∃ c : Fin 3, c ∉ F := by
  by_cases h0 : (0 : Fin 3) ∈ F
  · by_cases h1 : (1 : Fin 3) ∈ F
    · by_cases h2 : (2 : Fin 3) ∈ F
      · exfalso
        have hsub : Finset.univ ⊆ F := fun x _ => by fin_cases x <;> assumption
        have h3 : 3 ≤ F.card := by simpa [Fintype.card_fin] using Finset.card_le_card hsub
        omega
      · exact ⟨2, h2⟩
    · exact ⟨1, h1⟩
  · exact ⟨0, h0⟩

private theorem color_extend_step {n : Nat} (G : GJSGraph n) (S : Finset (Fin n))
    (x : Fin n) (hx : x ∈ S) (χ : Fin n → Fin 3) (hχ : IsProperOn G (S.erase x) χ)
    (hpick : ∃ c : Fin 3, ∀ v ∈ nbrsIn G (S.erase x) x, χ v ≠ c) :
    ∃ χ' : Fin n → Fin 3, IsProperOn G S χ' ∧ ∀ v ∈ S.erase x, χ' v = χ v := by
  rcases hpick with ⟨c, hc⟩
  let χ' : Fin n → Fin 3 := fun v => if v = x then c else χ v
  refine ⟨χ', fun u hu v hv hadj => ?_, fun v hv => by
    have hne : v ≠ x := (Finset.mem_erase.mp hv).1
    simp [χ', hne]⟩
  have huv : u ≠ v := fun heq => by subst heq; rw [G.irrefl] at hadj; cases hadj
  by_cases hux : u = x
  · subst hux
    have hv' : v ∈ nbrsIn G (S.erase u) u :=
      (mem_nbrsIn G (S.erase u) u v).mpr ⟨Finset.mem_erase.mpr ⟨huv.symm, hv⟩, hadj⟩
    simpa [χ', huv.symm] using (hc v hv').symm
  · by_cases hvx : v = x
    · subst hvx
      have hu' : u ∈ nbrsIn G (S.erase v) v :=
        (mem_nbrsIn G (S.erase v) v u).mpr
          ⟨Finset.mem_erase.mpr ⟨hux, hu⟩, G.symm u v ▸ hadj⟩
      simpa [χ', hux] using hc u hu'
    · have hu' := Finset.mem_erase.mpr ⟨hux, hu⟩
      have hv' := Finset.mem_erase.mpr ⟨hvx, hv⟩
      simpa [χ', hux, hvx] using hχ u hu' v hv' hadj

private theorem pick_avoid_le2 {n : Nat} {U : Finset (Fin n)} (hU : U.card ≤ 2)
    (χ : Fin n → Fin 3) : ∃ c : Fin 3, ∀ v ∈ U, χ v ≠ c := by
  have himg : (U.image χ).card ≤ 2 := le_trans Finset.card_image_le hU
  obtain ⟨c, hc⟩ := exists_fin3_not_mem (U.image χ) himg
  exact ⟨c, fun v hv heq => hc (Finset.mem_image.mpr ⟨v, hv, heq⟩)⟩

private theorem pick_avoid_rep {n : Nat} {U : Finset (Fin n)} (hU : U.card ≤ 3)
    (χ : Fin n → Fin 3) {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (heq : χ a = χ b) : ∃ c : Fin 3, ∀ v ∈ U, χ v ≠ c := by
  have himg_eq : U.image χ = (U.erase b).image χ := by
    ext c; simp only [Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro ⟨v, hv, rfl⟩
      by_cases hvb : v = b
      · subst hvb; exact ⟨a, ⟨hab, ha⟩, heq⟩
      · exact ⟨v, ⟨hvb, hv⟩, rfl⟩
    · rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact ⟨v, hv, rfl⟩
  have hle2 : (U.erase b).card ≤ 2 := by
    have := Finset.card_erase_of_mem hb; omega
  have himg : (U.image χ).card ≤ 2 := by
    rw [himg_eq]; exact le_trans Finset.card_image_le hle2
  obtain ⟨c, hc⟩ := exists_fin3_not_mem (U.image χ) himg
  exact ⟨c, fun v hv heqv => hc (Finset.mem_image.mpr ⟨v, hv, heqv⟩)⟩

private theorem isKColorableOn_of_card_le_3 {n : Nat} (G : GJSGraph n) (S : Finset (Fin n))
    (hS : S.card ≤ 3) : IsKColorableOn G S := by
  suffices h : ∀ k : Nat, ∀ T : Finset (Fin n), T.card = k → k ≤ 3 → IsKColorableOn G T from
    h S.card S rfl hS
  intro k
  induction k with
  | zero =>
      intro T hT _
      rw [Finset.card_eq_zero.mp hT]
      exact ⟨fun _ => 0, fun u hu => by cases hu⟩
  | succ k' ih =>
      intro T hT hk
      have hne : T.Nonempty := Finset.card_pos.mp (by omega)
      rcases hne with ⟨x, hx⟩
      have hTe : (T.erase x).card = k' := by rw [Finset.card_erase_of_mem hx, hT]; omega
      obtain ⟨χ, hχ⟩ := ih (T.erase x) hTe (by omega)
      have hU : (nbrsIn G (T.erase x) x).card ≤ 2 := by
        have hsub : nbrsIn G (T.erase x) x ⊆ T.erase x := Finset.filter_subset _ _
        exact le_trans (Finset.card_le_card hsub) (by omega)
      obtain ⟨χ', hχ', _⟩ := color_extend_step G T x hx χ hχ (pick_avoid_le2 hU χ)
      exact ⟨χ', hχ'⟩

/-- Reachability inside `S : Finset (Fin n)`. -/
private inductive ReachIn {n : Nat} (G : GJSGraph n) (S : Finset (Fin n)) (u : Fin n) :
    Fin n → Prop where
  | refl (hu : u ∈ S) : ReachIn G S u u
  | step {v w : Fin n} : ReachIn G S u v → w ∈ S → G.adj v w = true → ReachIn G S u w

private theorem reachIn_mem_right {n : Nat} {G : GJSGraph n} {S : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn G S u v) : v ∈ S := by
  induction h with
  | refl hu => exact hu
  | step _ hw _ => exact hw

private theorem reachIn_trans {n : Nat} {G : GJSGraph n} {S : Finset (Fin n)} {u v w : Fin n}
    (h1 : ReachIn G S u v) (h2 : ReachIn G S v w) : ReachIn G S u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hw hadj ih => exact ReachIn.step ih hw hadj

private theorem reachIn_symm_clean {n : Nat} {G : GJSGraph n} {S : Finset (Fin n)} {u v : Fin n}
    (h : ReachIn G S u v) : ReachIn G S v u := by
  induction h with
  | refl hu => exact ReachIn.refl hu
  | step hr hw hadj ih =>
      exact reachIn_trans (ReachIn.step (ReachIn.refl hw) (reachIn_mem_right hr)
        (G.symm _ _ ▸ hadj)) ih

private theorem reachIn_mono {n : Nat} {G : GJSGraph n} {S₁ S₂ : Finset (Fin n)}
    (hsub : S₁ ⊆ S₂) {u v : Fin n} (h : ReachIn G S₁ u v) : ReachIn G S₂ u v := by
  induction h with
  | refl hu => exact ReachIn.refl (hsub hu)
  | step _ hw hadj ih => exact ReachIn.step ih (hsub hw) hadj

private theorem reachIn_closed_cut {n : Nat} {G : GJSGraph n} {S A : Finset (Fin n)}
    (_hAS : A ⊆ S) (hno : ∀ u ∈ A, ∀ v ∈ S \ A, G.adj u v = false)
    {u v : Fin n} (hu : u ∈ A) (hr : ReachIn G S u v) : v ∈ A := by
  induction hr with
  | refl _ => exact hu
  | step _ hw hadj ih =>
      by_contra hnot
      have hfalse := hno _ ih _ (Finset.mem_sdiff.mpr ⟨hw, hnot⟩)
      rw [hfalse] at hadj; cases hadj

-- BFS reachability frontier layers inside `T` from root `r`.
private noncomputable def bfsLayer {n : Nat} (G : GJSGraph n) (T : Finset (Fin n)) (r : Fin n) :
    Nat → Finset (Fin n)
  | 0 => if r ∈ T then {r} else ∅
  | k + 1 => by
      classical
      exact bfsLayer G T r k ∪ T.filter fun w => ∃ v ∈ bfsLayer G T r k, G.adj v w = true

private theorem bfsLayer_subset {n : Nat} (G : GJSGraph n) (T : Finset (Fin n)) (r : Fin n) :
    ∀ k : Nat, bfsLayer G T r k ⊆ T
  | 0 => fun x hx => by
      unfold bfsLayer at hx; split_ifs at hx with hr
      · rw [Finset.mem_singleton] at hx; subst hx; exact hr
      · cases hx
  | k + 1 => fun x hx => by
      classical
      unfold bfsLayer at hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact bfsLayer_subset G T r k h1
      · exact (Finset.mem_filter.mp h2).1

private theorem bfsLayer_mono {n : Nat} (G : GJSGraph n) (T : Finset (Fin n)) (r : Fin n)
    {k₁ k₂ : Nat} (h : k₁ ≤ k₂) : bfsLayer G T r k₁ ⊆ bfsLayer G T r k₂ := by
  classical
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
      intro x hx
      unfold bfsLayer
      exact Finset.mem_union_left _ (ih hx)

private theorem reachIn_iff_bfsLayer {n : Nat} (G : GJSGraph n) (T : Finset (Fin n)) (r x : Fin n) :
    ReachIn G T r x ↔ ∃ k : Nat, x ∈ bfsLayer G T r k := by
  classical
  constructor
  · intro hr
    induction hr with
    | refl hr => exact ⟨0, by simp [bfsLayer, hr]⟩
    | step _ hw hadj ih =>
        rcases ih with ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        unfold bfsLayer
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, _, hk, hadj⟩)
  · rintro ⟨k, hk⟩
    induction k generalizing x with
    | zero =>
        unfold bfsLayer at hk; split_ifs at hk with hr
        · rw [Finset.mem_singleton] at hk; subst hk; exact ReachIn.refl hr
        · cases hk
    | succ k ih =>
        unfold bfsLayer at hk
        rcases Finset.mem_union.mp hk with h1 | h2
        · exact ih x h1
        · rcases Finset.mem_filter.mp h2 with ⟨hw, v, hv, hadj⟩
          exact ReachIn.step (ih v hv) hw hadj

private theorem extend_color_to_root {n : Nat} (G : GJSGraph n) (hΔ : DegAtMost3 G)
    (S : Finset (Fin n)) :
    ∀ (k : Nat) (T : Finset (Fin n)) (r : Fin n) (χ : Fin n → Fin 3),
      T.card = k → T ⊆ S → r ∈ T → (∀ x ∈ T, ReachIn G T r x) →
      IsProperOn G (S \ T) χ →
      ((nbrsIn G S r).card ≤ 2 ∨
        ∃ a ∈ nbrsIn G S r ∩ (S \ T), ∃ b ∈ nbrsIn G S r ∩ (S \ T), a ≠ b ∧ χ a = χ b) →
      IsKColorableOn G S := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro T r χ hTk hTS hr hconn hχ hroot
      by_cases h1 : k ≤ 1
      · have hTr : T = {r} := by
          ext z; simp only [Finset.mem_singleton]
          refine ⟨fun hz => ?_, fun hz => hz ▸ hr⟩
          by_contra hne
          have h2 : 2 ≤ T.card := by
            have hsub : {r, z} ⊆ T := Finset.insert_subset_iff.mpr
              ⟨hr, Finset.singleton_subset_iff.mpr hz⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_pair (Ne.symm hne)] at hc; omega
          omega
        have hsub : S.erase r = S \ T := by
          ext z; simp only [Finset.mem_erase, Finset.mem_sdiff, hTr, Finset.mem_singleton]
          exact and_comm
        have hχ' : IsProperOn G (S.erase r) χ := hsub ▸ hχ
        have hpick : ∃ c : Fin 3, ∀ v ∈ nbrsIn G (S.erase r) r, χ v ≠ c := by
          have hr_not : r ∉ nbrsIn G S r := fun h => by
            have := ((mem_nbrsIn G S r r).mp h).2; rw [G.irrefl] at this; cases this
          have hnr_eq : nbrsIn G (S.erase r) r = nbrsIn G S r := by
            ext v; simp only [mem_nbrsIn, Finset.mem_erase]
            exact ⟨fun ⟨⟨_, hvS⟩, ha⟩ => ⟨hvS, ha⟩,
              fun ⟨hvS, ha⟩ => ⟨⟨fun heq => by subst heq; exact hr_not ((mem_nbrsIn G S v v).mpr ⟨hvS, ha⟩),
                hvS⟩, ha⟩⟩
          rw [hnr_eq]
          rcases hroot with h2 | ⟨a, ha, b, hb, hab, heq⟩
          · exact pick_avoid_le2 h2 χ
          · exact pick_avoid_rep (nbrsIn_card_le G hΔ S r) χ
              (Finset.mem_inter.mp ha).1 (Finset.mem_inter.mp hb).1 hab heq
        obtain ⟨χ', hχ', _⟩ := color_extend_step G S r (hTS hr) χ hχ' hpick
        exact ⟨χ', hχ'⟩
      · have hk2 : 2 ≤ k := by omega
        have hd_ex : ∀ x ∈ T, ∃ m : Nat, x ∈ bfsLayer G T r m :=
          fun x hx => (reachIn_iff_bfsLayer G T r x).mp (hconn x hx)
        let depth (x : Fin n) : Nat :=
          if hx : x ∈ T then Nat.find (hd_ex x hx) else 0
        have hTne : T.Nonempty := ⟨r, hr⟩
        obtain ⟨x, hxT, hxmax⟩ := Finset.exists_max_image T depth hTne
        have hxr : x ≠ r := by
          have hex : ∃ y ∈ T, y ≠ r := by
            by_contra hno; push Not at hno
            have hsub : T ⊆ {r} := fun z hz => Finset.mem_singleton.mpr (hno z hz)
            have : T.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
            omega
          rcases hex with ⟨y, hyT, hyr⟩
          have hy_pos : 1 ≤ depth y := by
            unfold depth; simp only [hyT, ↓reduceDIte]
            by_contra hy0
            have hz : Nat.find (hd_ex y hyT) = 0 := by omega
            have hm0 := Nat.find_spec (hd_ex y hyT)
            rw [hz] at hm0; unfold bfsLayer at hm0
            simp only [hr, ↓reduceIte, Finset.mem_singleton] at hm0
            exact hyr hm0
          have hx_pos : 1 ≤ depth x := le_trans hy_pos (hxmax y hyT)
          intro heq
          have hr0 : depth r = 0 := by
            unfold depth; simp only [hr, ↓reduceDIte]
            exact Nat.eq_zero_of_le_zero (Nat.find_min' (hd_ex r hr) (by simp [bfsLayer, hr]))
          rw [heq, hr0] at hx_pos
          omega
        let d := depth x
        have hd_pos : 1 ≤ d := by
          have hex : ∃ y ∈ T, y ≠ r := by
            by_contra hno; push Not at hno
            have hsub : T ⊆ {r} := fun z hz => Finset.mem_singleton.mpr (hno z hz)
            have : T.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
            omega
          rcases hex with ⟨y, hyT, hyr⟩
          have hy1 : 1 ≤ depth y := by
            unfold depth; simp only [hyT, ↓reduceDIte]
            by_contra hy0
            have hz : Nat.find (hd_ex y hyT) = 0 := by omega
            have hm0 := Nat.find_spec (hd_ex y hyT)
            rw [hz] at hm0; unfold bfsLayer at hm0
            simp only [hr, ↓reduceIte, Finset.mem_singleton] at hm0
            exact hyr hm0
          exact le_trans hy1 (hxmax y hyT)
        have hx_in_d : x ∈ bfsLayer G T r d := by
          change x ∈ bfsLayer G T r (depth x)
          unfold depth; simp only [hxT, ↓reduceDIte]
          exact Nat.find_spec (hd_ex x hxT)
        have hx_not_prev : x ∉ bfsLayer G T r (d - 1) := by
          intro hm
          have hle : depth x ≤ d - 1 := by
            unfold depth; simp only [hxT, ↓reduceDIte]
            exact Nat.find_min' (hd_ex x hxT) hm
          change d ≤ d - 1 at hle; omega
        have hex_pred : ∃ p ∈ bfsLayer G T r (d - 1), G.adj p x = true := by
          have heq : d = (d - 1) + 1 := by omega
          rw [heq] at hx_in_d
          unfold bfsLayer at hx_in_d
          rcases Finset.mem_union.mp hx_in_d with hm | hf
          · exact absurd hm hx_not_prev
          · rcases Finset.mem_filter.mp hf with ⟨_, p, hp, hadj⟩
            exact ⟨p, hp, hadj⟩
        rcases hex_pred with ⟨p, hp_lay, hadj_px⟩
        have hpT : p ∈ T := bfsLayer_subset G T r (d - 1) hp_lay
        have hpx_ne : p ≠ x := fun heq => by subst heq; exact hx_not_prev hp_lay
        let T' := T.erase x
        let U' := S \ T'
        have hU'_eq : U' = insert x (S \ T) := by
          ext z; simp only [U', T', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
          by_cases hzx : z = x
          · subst hzx; simp [hTS hxT, hxT]
          · simp [hzx]
        have hT'U' : U'.erase x = S \ T := by
          ext z; simp only [hU'_eq, Finset.mem_erase, Finset.mem_insert, Finset.mem_sdiff]
          by_cases hzx : z = x
          · subst hzx; simp [hxT]
          · simp [hzx]
        have hUx_le2 : (nbrsIn G (S \ T) x).card ≤ 2 := by
          have hsub : nbrsIn G (S \ T) x ⊆ (nbrsIn G S x).erase p := by
            intro v hv
            rcases (mem_nbrsIn G (S \ T) x v).mp hv with ⟨hvST, hadj⟩
            have hvS := (Finset.mem_sdiff.mp hvST).1
            have hvT := (Finset.mem_sdiff.mp hvST).2
            refine Finset.mem_erase.mpr ⟨fun hvp => hvT (hvp ▸ hpT),
              (mem_nbrsIn G S x v).mpr ⟨hvS, hadj⟩⟩
          have hp_nbr : p ∈ nbrsIn G S x :=
            (mem_nbrsIn G S x p).mpr ⟨hTS hpT, G.symm p x ▸ hadj_px⟩
          have hc3 := nbrsIn_card_le G hΔ S x
          have hc_er := Finset.card_erase_of_mem hp_nbr
          exact le_trans (Finset.card_le_card hsub) (by omega)
        have hU'_col : ∃ χ' : Fin n → Fin 3, IsProperOn G U' χ' ∧ ∀ v ∈ S \ T, χ' v = χ v := by
          have hsub' : U'.erase x = S \ T := hT'U'
          have hχ_er : IsProperOn G (U'.erase x) χ := hsub' ▸ hχ
          have hnr_eq : nbrsIn G (U'.erase x) x = nbrsIn G (S \ T) x := by rw [hsub']
          have hpick : ∃ c : Fin 3, ∀ v ∈ nbrsIn G (U'.erase x) x, χ v ≠ c := by
            rw [hnr_eq]; exact pick_avoid_le2 hUx_le2 χ
          obtain ⟨χ', hχ', hχ'_sub⟩ := color_extend_step G U' x
            (by rw [hU'_eq]; exact Finset.mem_insert_self _ _) χ hχ_er hpick
          exact ⟨χ', hχ', fun v hv => hχ'_sub v (hsub'.symm ▸ hv)⟩
        rcases hU'_col with ⟨χ', hχ', hχ'_eq⟩
        have hlay_reach : ∀ m ≤ d - 1, ∀ z ∈ bfsLayer G T r m, ReachIn G T' r z := by
          intro m hm
          induction m with
          | zero =>
              intro z hz; simp only [bfsLayer, hr, ↓reduceIte, Finset.mem_singleton] at hz
              subst hz
              exact ReachIn.refl (Finset.mem_erase.mpr ⟨hxr.symm, hr⟩)
          | succ m' ihm =>
              intro z hz; unfold bfsLayer at hz
              rcases Finset.mem_union.mp hz with hz1 | hz2
              · exact ihm (by omega) z hz1
              · rcases Finset.mem_filter.mp hz2 with ⟨hzT, q, hq, hadj_qz⟩
                have hzx : z ≠ x := fun heq => by
                  subst heq
                  have hm_le : bfsLayer G T r (m' + 1) ⊆ bfsLayer G T r (d - 1) :=
                    bfsLayer_mono G T r hm
                  exact hx_not_prev (hm_le (Finset.mem_union_right _
                    (Finset.mem_filter.mpr ⟨hzT, q, hq, hadj_qz⟩)))
                exact ReachIn.step (ihm (by omega) q hq) (Finset.mem_erase.mpr ⟨hzx, hzT⟩) hadj_qz
        have hconn' : ∀ y ∈ T', ReachIn G T' r y := by
          intro y hy
          have hyT : y ∈ T := (Finset.mem_erase.mp hy).2
          have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
          have hdy_le : depth y ≤ d := hxmax y hyT
          have hy_lay : y ∈ bfsLayer G T r (depth y) := by
            unfold depth; simp only [hyT, ↓reduceDIte]; exact Nat.find_spec (hd_ex y hyT)
          by_cases hdy_lt : depth y ≤ d - 1
          · exact hlay_reach (depth y) hdy_lt y hy_lay
          · have hdy_eq : depth y = d := by omega
            have heq : depth y = (d - 1) + 1 := by omega
            rw [heq] at hy_lay; unfold bfsLayer at hy_lay
            rcases Finset.mem_union.mp hy_lay with hy_prev | hy_filt
            · exact hlay_reach (d - 1) (le_refl _) y hy_prev
            · rcases Finset.mem_filter.mp hy_filt with ⟨_, q, hq, hadj_qy⟩
              exact ReachIn.step (hlay_reach (d - 1) (le_refl _) q hq) hy hadj_qy
        have hroot' : (nbrsIn G S r).card ≤ 2 ∨
            ∃ a ∈ nbrsIn G S r ∩ U', ∃ b ∈ nbrsIn G S r ∩ U', a ≠ b ∧ χ' a = χ' b := by
          rcases hroot with h2 | ⟨a, ha, b, hb, hab, heq⟩
          · exact Or.inl h2
          · right
            have ha' : a ∈ nbrsIn G S r ∧ a ∈ S \ T := Finset.mem_inter.mp ha
            have hb' : b ∈ nbrsIn G S r ∧ b ∈ S \ T := Finset.mem_inter.mp hb
            have haU' : a ∈ U' := by rw [hU'_eq]; exact Finset.mem_insert_of_mem ha'.2
            have hbU' : b ∈ U' := by rw [hU'_eq]; exact Finset.mem_insert_of_mem hb'.2
            refine ⟨a, Finset.mem_inter.mpr ⟨ha'.1, haU'⟩,
              b, Finset.mem_inter.mpr ⟨hb'.1, hbU'⟩, hab, ?_⟩
            rw [hχ'_eq a ha'.2, hχ'_eq b hb'.2, heq]
        have hT'card : T'.card = k - 1 := by rw [Finset.card_erase_of_mem hxT, hTk]
        exact ih (k - 1) (by omega) T' r χ' hT'card
          (Finset.Subset.trans (Finset.erase_subset x T) hTS)
          (Finset.mem_erase.mpr ⟨hxr.symm, hr⟩) hconn' hχ' hroot'

private theorem reachIn_avoid_component {n : Nat} (G : GJSGraph n) (T : Finset (Fin n))
    (y : Fin n) (hy : y ∈ T) (K : Finset (Fin n)) (hK : K ⊆ T.erase y)
    (hsep : ∀ p ∈ K, ∀ q ∈ (T.erase y) \ K, G.adj p q = false)
    (hconn : ∀ u v : Fin n, u ∈ T → v ∈ T → ReachIn G T u v)
    {u v : Fin n} (hu : u ∈ T \ K) (hv : v ∈ T \ K) :
    ReachIn G (T \ K) u v := by
  classical
  let Q : Finset (Fin n) := (T \ K).filter fun w => ReachIn G (T \ K) u w
  have huQ : u ∈ Q := Finset.mem_filter.mpr ⟨hu, ReachIn.refl hu⟩
  by_contra hnot
  have hv_not : v ∉ Q := fun h => hnot (Finset.mem_filter.mp h).2
  have hQ_closed : ∀ a ∈ Q, ∀ w ∈ (T \ K) \ Q, G.adj a w = false := by
    intro a ha w hw
    cases hadj : G.adj a w with
    | false => rfl
    | true =>
        exfalso
        have hwTK := (Finset.mem_sdiff.mp hw).1
        have hwQ := (Finset.mem_sdiff.mp hw).2
        exact hwQ (Finset.mem_filter.mpr
          ⟨hwTK, ReachIn.step (Finset.mem_filter.mp ha).2 hwTK hadj⟩)
  by_cases hyQ : y ∈ Q
  · have hno : ∀ a ∈ Q ∪ K, ∀ w ∈ T \ (Q ∪ K), G.adj a w = false := by
      intro a ha w hw
      have hwT := (Finset.mem_sdiff.mp hw).1
      have hwQK := (Finset.mem_sdiff.mp hw).2
      have hwK : w ∉ K := fun h => hwQK (Finset.mem_union_right _ h)
      have hwQ : w ∉ Q := fun h => hwQK (Finset.mem_union_left _ h)
      have hwTK : w ∈ T \ K := Finset.mem_sdiff.mpr ⟨hwT, hwK⟩
      rcases Finset.mem_union.mp ha with haQ | haK
      · exact hQ_closed a haQ w (Finset.mem_sdiff.mpr ⟨hwTK, hwQ⟩)
      · have hwy : w ≠ y := fun heq => hwQ (heq ▸ hyQ)
        exact hsep a haK w (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwy, hwT⟩, hwK⟩)
    have hv' : v ∈ T \ (Q ∪ K) := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp hv).1, fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hv_not h1
        · exact (Finset.mem_sdiff.mp hv).2 h2⟩
    have hv_in := reachIn_closed_cut (Finset.union_subset
      (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset)
      (Finset.Subset.trans hK (Finset.erase_subset _ _))) hno
      (Finset.mem_union_left _ huQ) (hconn u v (Finset.mem_sdiff.mp hu).1 (Finset.mem_sdiff.mp hv).1)
    exact (Finset.mem_sdiff.mp hv').2 hv_in
  · have hno : ∀ a ∈ Q, ∀ w ∈ T \ Q, G.adj a w = false := by
      intro a ha w hw
      have hwT := (Finset.mem_sdiff.mp hw).1
      have hwQ := (Finset.mem_sdiff.mp hw).2
      by_cases hwK : w ∈ K
      · have haTK := (Finset.mem_filter.mp ha).1
        have hay : a ≠ y := fun heq => hyQ (heq ▸ ha)
        rw [G.symm]
        exact hsep w hwK a (Finset.mem_sdiff.mpr
          ⟨Finset.mem_erase.mpr ⟨hay, (Finset.mem_sdiff.mp haTK).1⟩,
            (Finset.mem_sdiff.mp haTK).2⟩)
      · exact hQ_closed a ha w (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwT, hwK⟩, hwQ⟩)
    have hyT : y ∈ T \ Q := Finset.mem_sdiff.mpr ⟨hy, hyQ⟩
    have hy_in := reachIn_closed_cut
      (Finset.Subset.trans (Finset.filter_subset _ _) Finset.sdiff_subset) hno
      huQ (hconn u y (Finset.mem_sdiff.mp hu).1 hy)
    exact hyQ hy_in

private theorem exists_min_of_exists {α : Type} {f : α → Nat} {P : α → Prop}
    (hex : ∃ a : α, P a) : ∃ a : α, P a ∧ ∀ b : α, P b → f a ≤ f b := by
  classical
  have hm : ∃ m : Nat, ∃ a : α, P a ∧ f a = m := by
    rcases hex with ⟨a, ha⟩; exact ⟨f a, a, ha, rfl⟩
  let m0 := Nat.find hm
  obtain ⟨a, ha, hfa⟩ := Nat.find_spec hm
  exact ⟨a, ha, fun b hb => by rw [hfa]; exact Nat.find_min' hm ⟨b, hb, rfl⟩⟩

private theorem deg3_noK4_threeColorableOn {n : Nat} (G : GJSGraph n)
    (hΔ : DegAtMost3 G) (hK4 : NoK4 G) :
    ∀ (k : Nat) (S : Finset (Fin n)), S.card = k → IsKColorableOn G S := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro S hSk
      by_cases hk3 : S.card ≤ 3
      · exact isKColorableOn_of_card_le_3 G S hk3
      · have hS4 : 4 ≤ S.card := by omega
        have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
        rcases hSne with ⟨x0, hx0⟩
        let C0 : Finset (Fin n) := S.filter fun v => ReachIn G S x0 v
        by_cases hC0 : C0 = S
        · have hconnS : ∀ u v : Fin n, u ∈ S → v ∈ S → ReachIn G S u v := by
            intro u v hu hv
            have hu' : ReachIn G S x0 u := (Finset.mem_filter.mp (hC0 ▸ hu)).2
            have hv' : ReachIn G S x0 v := (Finset.mem_filter.mp (hC0 ▸ hv)).2
            exact reachIn_trans (reachIn_symm_clean hu') hv'
          by_cases hdeg2 : ∃ r ∈ S, (nbrsIn G S r).card ≤ 2
          · rcases hdeg2 with ⟨r, hrS, hr2⟩
            exact extend_color_to_root G hΔ S k S r (fun _ => 0) hSk (Finset.Subset.refl _) hrS
              (fun z hz => hconnS r z hrS hz) (fun u hu => by simp at hu) (Or.inl hr2)
          · push Not at hdeg2
            have hreg3 : ∀ v ∈ S, (nbrsIn G S v).card = 3 := fun v hv =>
              le_antisymm (nbrsIn_card_le G hΔ S v) (hdeg2 v hv)
            by_cases hcut : ∃ x ∈ S, ¬ ∀ u ∈ S.erase x, ∀ v ∈ S.erase x,
                ReachIn G (S.erase x) u v
            · rcases hcut with ⟨x, hxS, hncut⟩
              push Not at hncut
              rcases hncut with ⟨u0, hu0, v0, hv0, hnuv⟩
              let Ax : Finset (Fin n) := (S.erase x).filter fun w => ReachIn G (S.erase x) u0 w
              let Bx : Finset (Fin n) := (S.erase x) \ Ax
              have hu0A : u0 ∈ Ax := Finset.mem_filter.mpr ⟨hu0, ReachIn.refl hu0⟩
              have hv0B : v0 ∈ Bx := Finset.mem_sdiff.mpr
                ⟨hv0, fun h => hnuv (Finset.mem_filter.mp h).2⟩
              have hAx_sub : Ax ⊆ S.erase x := Finset.filter_subset _ _
              have hBx_sub : Bx ⊆ S.erase x := Finset.sdiff_subset
              let S₁ := insert x Ax
              let S₂ := insert x Bx
              have hAx_no : ∀ a ∈ Ax, ∀ b ∈ Bx, G.adj a b = false := fun a ha b hb => by
                cases hadj : G.adj a b with
                | false => rfl
                | true =>
                    exfalso
                    have hbB := Finset.mem_sdiff.mp hb
                    exact hbB.2 (Finset.mem_filter.mpr
                      ⟨hbB.1, ReachIn.step (Finset.mem_filter.mp ha).2 hbB.1 hadj⟩)
              have hx_notA : x ∉ Ax := fun h => (Finset.mem_erase.mp (hAx_sub h)).1 rfl
              have hx_notB : x ∉ Bx := fun h => (Finset.mem_erase.mp (hBx_sub h)).1 rfl
              have hcardA : S₁.card < k := by
                have hsub : S₁ ⊆ S.erase v0 := fun z hz => by
                  rcases Finset.mem_insert.mp hz with rfl | hzA
                  · exact Finset.mem_erase.mpr
                      ⟨fun h => (Finset.mem_erase.mp hv0).1 h.symm, hxS⟩
                  · exact Finset.mem_erase.mpr
                      ⟨fun h => (Finset.mem_sdiff.mp hv0B).2 (h ▸ hzA),
                        (Finset.mem_erase.mp (hAx_sub hzA)).2⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hv0).2] at hc
                omega
              have hcardB : S₂.card < k := by
                have hsub : S₂ ⊆ S.erase u0 := fun z hz => by
                  rcases Finset.mem_insert.mp hz with rfl | hzB
                  · exact Finset.mem_erase.mpr
                      ⟨fun h => (Finset.mem_erase.mp hu0).1 h.symm, hxS⟩
                  · exact Finset.mem_erase.mpr
                      ⟨fun h => (Finset.mem_sdiff.mp hzB).2 (h ▸ hu0A),
                        (Finset.mem_erase.mp (hBx_sub hzB)).2⟩
                have hc := Finset.card_le_card hsub
                rw [Finset.card_erase_of_mem (Finset.mem_erase.mp hu0).2] at hc
                omega
              obtain ⟨χ₁, hχ₁⟩ := ih S₁.card hcardA S₁ rfl
              obtain ⟨χ₂, hχ₂⟩ := ih S₂.card hcardB S₂ rfl
              let Δc : Fin 3 := χ₁ x - χ₂ x
              let χ : Fin n → Fin 3 := fun v => if v ∈ Ax then χ₁ v else χ₂ v + Δc
              refine ⟨χ, fun a ha b hb hadj => ?_⟩
              have h2col : ∀ p q : Fin 3, p ≠ q → p + Δc ≠ q + Δc := fun p q hpq hEq =>
                hpq (add_right_cancel hEq)
              have hS_part : ∀ w ∈ S, w = x ∨ w ∈ Ax ∨ w ∈ Bx := fun w hw => by
                by_cases hwx : w = x
                · exact Or.inl hwx
                · by_cases hwA : w ∈ Ax
                  · exact Or.inr (Or.inl hwA)
                  · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwx, hw⟩, hwA⟩))
              have hx_eq : χ₁ x = χ₂ x + Δc := by simp [Δc]
              rcases hS_part a ha with rfl | haA | haB <;>
                rcases hS_part b hb with rfl | hbA | hbB
              · rw [G.irrefl] at hadj; cases hadj
              · simp only [χ, hx_notA, ↓reduceIte, hbA, ← hx_eq]
                exact hχ₁ _ (Finset.mem_insert_self _ _) _ (Finset.mem_insert_of_mem hbA) hadj
              · simp only [χ, hx_notA, ↓reduceIte, show b ∉ Ax from (Finset.mem_sdiff.mp hbB).2]
                exact h2col _ _ (hχ₂ _ (Finset.mem_insert_self _ _) _
                  (Finset.mem_insert_of_mem hbB) hadj)
              · simp only [χ, haA, hx_notA, ↓reduceIte, ← hx_eq]
                exact hχ₁ _ (Finset.mem_insert_of_mem haA) _ (Finset.mem_insert_self _ _) hadj
              · simp only [χ, haA, hbA, ↓reduceIte]
                exact hχ₁ _ (Finset.mem_insert_of_mem haA) _ (Finset.mem_insert_of_mem hbA) hadj
              · rw [hAx_no a haA b hbB] at hadj; cases hadj
              · simp only [χ, show a ∉ Ax from (Finset.mem_sdiff.mp haB).2, hx_notA, ↓reduceIte]
                exact h2col _ _ (hχ₂ _ (Finset.mem_insert_of_mem haB) _
                  (Finset.mem_insert_self _ _) hadj)
              · rw [G.symm] at hadj; rw [hAx_no b hbA a haB] at hadj; cases hadj
              · simp only [χ, show a ∉ Ax from (Finset.mem_sdiff.mp haB).2,
                  show b ∉ Ax from (Finset.mem_sdiff.mp hbB).2, ↓reduceIte]
                exact h2col _ _ (hχ₂ _ (Finset.mem_insert_of_mem haB) _
                  (Finset.mem_insert_of_mem hbB) hadj)
            · push Not at hcut
              let x := x0
              have hxS : x ∈ S := hx0
              let T₀ := S.erase x
              have hconnT0 : ∀ u ∈ T₀, ∀ v ∈ T₀, ReachIn G T₀ u v := hcut x hxS
              let Sep (y : Fin n) (K : Finset (Fin n)) : Prop :=
                y ∈ T₀ ∧ K ⊆ T₀.erase y ∧ K.Nonempty ∧ ((T₀.erase y) \ K).Nonempty ∧
                  ∀ p ∈ K, ∀ q ∈ (T₀.erase y) \ K, G.adj p q = false
              have hbuild : ∃ a b r : Fin n,
                  a ∈ S ∧ b ∈ S ∧ r ∈ S ∧ a ≠ b ∧ G.adj a b = false ∧
                    G.adj a r = true ∧ G.adj b r = true ∧
                    ∀ z ∈ (S.erase a).erase b, ReachIn G ((S.erase a).erase b) r z := by
                by_cases hsep0 : ∃ yK : Fin n × Finset (Fin n), Sep yK.1 yK.2
                · obtain ⟨⟨y₁, K₁⟩, hsep1, hmin1⟩ := exists_min_of_exists (f := fun p => p.2.card) hsep0
                  have hy₁T0 : y₁ ∈ T₀ := hsep1.1
                  have hK₁sub : K₁ ⊆ T₀.erase y₁ := hsep1.2.1
                  have hK₁ne : K₁.Nonempty := hsep1.2.2.1
                  have hR₁ne : ((T₀.erase y₁) \ K₁).Nonempty := hsep1.2.2.2.1
                  have hK₁sep : ∀ p ∈ K₁, ∀ q ∈ (T₀.erase y₁) \ K₁, G.adj p q = false := hsep1.2.2.2.2
                  let R₁ := (T₀.erase y₁) \ K₁
                  have hsep_R1 : Sep y₁ R₁ := by
                    have hsubR1 : R₁ ⊆ T₀.erase y₁ := Finset.sdiff_subset
                    have hsdiff : (T₀.erase y₁) \ R₁ = K₁ := by
                      ext z; simp only [R₁, Finset.mem_sdiff]
                      exact ⟨fun ⟨hz, hnot⟩ => by by_contra hK; exact hnot ⟨hz, hK⟩,
                        fun hzK => ⟨hK₁sub hzK, fun ⟨_, hn⟩ => hn hzK⟩⟩
                    refine ⟨hy₁T0, hsubR1, hR₁ne, hsdiff ▸ hK₁ne, fun p hp q hq => ?_⟩
                    rw [hsdiff] at hq
                    exact G.symm q p ▸ hK₁sep q hq p hp
                  have hex2 : ∃ yK : Fin n × Finset (Fin n),
                      Sep yK.1 yK.2 ∧ yK.1 ∈ T₀ \ K₁ ∧ yK.2 ⊆ R₁ :=
                    ⟨(y₁, R₁), hsep_R1,
                      Finset.mem_sdiff.mpr ⟨hy₁T0, fun h => (Finset.mem_erase.mp (hK₁sub h)).1 rfl⟩,
                      Finset.Subset.refl _⟩
                  obtain ⟨⟨y₂, K₂⟩, ⟨hsep2, hy₂_nK1, hK₂_subR1⟩, hmin2⟩ :=
                    exists_min_of_exists (f := fun p => p.2.card) hex2
                  have hy₂T0 : y₂ ∈ T₀ := hsep2.1
                  have hK₂sub : K₂ ⊆ T₀.erase y₂ := hsep2.2.1
                  have hK₂ne : K₂.Nonempty := hsep2.2.2.1
                  have hR₂ne : ((T₀.erase y₂) \ K₂).Nonempty := hsep2.2.2.2.1
                  have hK₂sep : ∀ p ∈ K₂, ∀ q ∈ (T₀.erase y₂) \ K₂, G.adj p q = false := hsep2.2.2.2.2
                  have hx_adj_K : ∀ K : Finset (Fin n), ∀ y : Fin n, Sep y K →
                      ∃ w ∈ K, G.adj x w = true := by
                    intro K y hsepK
                    by_contra hno; push Not at hno
                    have hyS : y ∈ S := (Finset.mem_erase.mp hsepK.1).2
                    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hsepK.1).1
                    have hKS_sub : K ⊆ S.erase y := fun z hz =>
                      Finset.mem_erase.mpr
                        ⟨(Finset.mem_erase.mp (hsepK.2.1 hz)).1,
                          (Finset.mem_erase.mp (Finset.erase_subset y T₀ (hsepK.2.1 hz))).2⟩
                    have hnoS : ∀ p ∈ K, ∀ q ∈ (S.erase y) \ K, G.adj p q = false := by
                      intro p hp q hq
                      have hqS := (Finset.mem_sdiff.mp hq).1
                      have hqK := (Finset.mem_sdiff.mp hq).2
                      by_cases hqx : q = x
                      · subst hqx; exact G.symm _ _ ▸ Bool.eq_false_iff.mpr (hno p hp)
                      · exact hsepK.2.2.2.2 p hp q (Finset.mem_sdiff.mpr
                          ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hqS).1,
                            Finset.mem_erase.mpr ⟨hqx, (Finset.mem_erase.mp hqS).2⟩⟩, hqK⟩)
                    rcases hsepK.2.2.1 with ⟨k0, hk0⟩
                    have hk0_in : k0 ∈ S.erase y := hKS_sub hk0
                    have hx_in : x ∈ (S.erase y) \ K := Finset.mem_sdiff.mpr
                      ⟨Finset.mem_erase.mpr ⟨hy_ne_x.symm, hxS⟩,
                        fun h => (Finset.mem_erase.mp (Finset.erase_subset y T₀ (hsepK.2.1 h))).1 rfl⟩
                    have hc_in := reachIn_closed_cut hKS_sub hnoS hk0
                      (hcut y hyS k0 hk0_in x (Finset.mem_sdiff.mp hx_in).1)
                    exact (Finset.mem_sdiff.mp hx_in).2 hc_in
                  obtain ⟨a, haK1, hadj_xa⟩ := hx_adj_K K₁ y₁ hsep1
                  obtain ⟨b, hbK2, hadj_xb⟩ := hx_adj_K K₂ y₂ hsep2
                  have hbR1 : b ∈ R₁ := hK₂_subR1 hbK2
                  have hadj_ab : G.adj a b = false := hK₁sep a haK1 b hbR1
                  have hab : a ≠ b := fun heq => by
                    subst heq; exact (Finset.mem_sdiff.mp hbR1).2 haK1
                  have haS : a ∈ S := (Finset.mem_erase.mp (Finset.erase_subset y₁ T₀ (hK₁sub haK1))).2
                  have hbS : b ∈ S := (Finset.mem_erase.mp (Finset.erase_subset y₂ T₀ (hK₂sub hbK2))).2
                  have hax : a ≠ x := (Finset.mem_erase.mp (Finset.erase_subset y₁ T₀ (hK₁sub haK1))).1
                  have hbx : b ≠ x := (Finset.mem_erase.mp (Finset.erase_subset y₂ T₀ (hK₂sub hbK2))).1
                  have ha_nK2 : a ∉ K₂ := fun h => (Finset.mem_sdiff.mp (hK₂_subR1 h)).2 haK1
                  have hb_nK1 : b ∉ K₁ := (Finset.mem_sdiff.mp hbR1).2
                  have hy₁_nK2 : y₁ ∉ K₂ := fun h =>
                    (Finset.mem_erase.mp (Finset.mem_sdiff.mp (hK₂_subR1 h)).1).1 rfl
                  have hy₁_nK1 : y₁ ∉ K₁ := fun h => (Finset.mem_erase.mp (hK₁sub h)).1 rfl
                  have hy₂_nK2 : y₂ ∉ K₂ := fun h => (Finset.mem_erase.mp (hK₂sub h)).1 rfl
                  have hy₁_ne_a : y₁ ≠ a := fun h => hy₁_nK1 (h ▸ haK1)
                  have hy₁_ne_b : y₁ ≠ b := fun h => hy₁_nK2 (h ▸ hbK2)
                  have hy₂_ne_a : y₂ ≠ a := fun h => (Finset.mem_sdiff.mp hy₂_nK1).2 (h ▸ haK1)
                  have hy₂_ne_b : y₂ ≠ b := fun h => hy₂_nK2 (h ▸ hbK2)
                  let U := (S.erase a).erase b
                  have hxU : x ∈ U := Finset.mem_erase.mpr ⟨hbx.symm, Finset.mem_erase.mpr ⟨hax.symm, hxS⟩⟩
                  have hy₁U : y₁ ∈ U := Finset.mem_erase.mpr
                    ⟨hy₁_ne_b, Finset.mem_erase.mpr ⟨hy₁_ne_a, (Finset.mem_erase.mp hy₁T0).2⟩⟩
                  have hy₂U : y₂ ∈ U := Finset.mem_erase.mpr
                    ⟨hy₂_ne_b, Finset.mem_erase.mpr ⟨hy₂_ne_a, (Finset.mem_erase.mp hy₂T0).2⟩⟩
                  have hK₁_adj_y1 : ∀ z ∈ K₁.erase a, ReachIn G ((K₁.erase a) ∪ {y₁}) z y₁ := by
                    intro z hz
                    let Cz := (K₁.erase a).filter fun q => ReachIn G (K₁.erase a) z q
                    have hzCz : z ∈ Cz := Finset.mem_filter.mpr ⟨hz, ReachIn.refl hz⟩
                    have hCz_sub : Cz ⊆ K₁.erase a := Finset.filter_subset _ _
                    have hCz_reach : ∀ q ∈ Cz, ReachIn G ((K₁.erase a) ∪ {y₁}) z q := fun q hq =>
                      reachIn_mono Finset.subset_union_left (Finset.mem_filter.mp hq).2
                    have hex_y1 : ∃ q ∈ Cz, G.adj q y₁ = true := by
                      by_contra hnoy; push Not at hnoy
                      have haT0 : a ∈ T₀ := Finset.erase_subset y₁ T₀ (hK₁sub haK1)
                      have hCz_sub_a : Cz ⊆ T₀.erase a := fun q hq =>
                        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hCz_sub hq)).1,
                          Finset.erase_subset y₁ T₀ (hK₁sub (Finset.erase_subset a K₁ (hCz_sub hq)))⟩
                      have hy1_notCz : y₁ ∉ Cz := fun h =>
                        hy₁_nK1 (Finset.erase_subset a K₁ (hCz_sub h))
                      have hy1_R : y₁ ∈ (T₀.erase a) \ Cz := Finset.mem_sdiff.mpr
                        ⟨Finset.mem_erase.mpr ⟨hy₁_ne_a, hy₁T0⟩, hy1_notCz⟩
                      have hno_sep : ∀ p ∈ Cz, ∀ q ∈ (T₀.erase a) \ Cz, G.adj p q = false := by
                        intro p hp q hq
                        have hqT := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
                        have hqCz := (Finset.mem_sdiff.mp hq).2
                        have hpK1 := Finset.erase_subset a K₁ (hCz_sub hp)
                        by_cases hqy : q = y₁
                        · subst hqy; exact Bool.eq_false_iff.mpr (hnoy p hp)
                        · by_cases hqK1 : q ∈ K₁
                          · cases hadj : G.adj p q with
                            | false => rfl
                            | true =>
                                exfalso
                                have hqKe : q ∈ K₁.erase a := Finset.mem_erase.mpr ⟨hqT.1, hqK1⟩
                                exact hqCz (Finset.mem_filter.mpr
                                  ⟨hqKe, ReachIn.step (Finset.mem_filter.mp hp).2 hqKe hadj⟩)
                          · exact hK₁sep p hpK1 q (Finset.mem_sdiff.mpr
                              ⟨Finset.mem_erase.mpr ⟨hqy, hqT.2⟩, hqK1⟩)
                      have hmin_le := hmin1 (a, Cz) ⟨haT0, hCz_sub_a, ⟨z, hzCz⟩, ⟨y₁, hy1_R⟩, hno_sep⟩
                      have hcard_lt : Cz.card < K₁.card :=
                        lt_of_le_of_lt (Finset.card_le_card hCz_sub)
                          (by rw [Finset.card_erase_of_mem haK1]; have := hK₁ne.card_pos; omega)
                      exact Nat.not_le.mpr hcard_lt hmin_le
                    rcases hex_y1 with ⟨q, hqCz, hadj_qy⟩
                    exact ReachIn.step (hCz_reach q hqCz) (Finset.mem_union_right _
                      (Finset.mem_singleton_self _)) hadj_qy
                  have hK₂_adj_y2 : ∀ z ∈ K₂.erase b, ReachIn G ((K₂.erase b) ∪ {y₂}) z y₂ := by
                    intro z hz
                    let Cz := (K₂.erase b).filter fun q => ReachIn G (K₂.erase b) z q
                    have hzCz : z ∈ Cz := Finset.mem_filter.mpr ⟨hz, ReachIn.refl hz⟩
                    have hCz_sub : Cz ⊆ K₂.erase b := Finset.filter_subset _ _
                    have hCz_reach : ∀ q ∈ Cz, ReachIn G ((K₂.erase b) ∪ {y₂}) z q := fun q hq =>
                      reachIn_mono Finset.subset_union_left (Finset.mem_filter.mp hq).2
                    have hex_y2 : ∃ q ∈ Cz, G.adj q y₂ = true := by
                      by_contra hnoy; push Not at hnoy
                      have hbT0 : b ∈ T₀ := Finset.erase_subset y₂ T₀ (hK₂sub hbK2)
                      have hCz_sub_b : Cz ⊆ T₀.erase b := fun q hq =>
                        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hCz_sub hq)).1,
                          Finset.erase_subset y₂ T₀ (hK₂sub (Finset.erase_subset b K₂ (hCz_sub hq)))⟩
                      have hy2_notCz : y₂ ∉ Cz := fun h =>
                        hy₂_nK2 (Finset.erase_subset b K₂ (hCz_sub h))
                      have hy2_R : y₂ ∈ (T₀.erase b) \ Cz := Finset.mem_sdiff.mpr
                        ⟨Finset.mem_erase.mpr ⟨hy₂_ne_b, hy₂T0⟩, hy2_notCz⟩
                      have hno_sep : ∀ p ∈ Cz, ∀ q ∈ (T₀.erase b) \ Cz, G.adj p q = false := by
                        intro p hp q hq
                        have hqT := Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1
                        have hqCz := (Finset.mem_sdiff.mp hq).2
                        have hpK2 := Finset.erase_subset b K₂ (hCz_sub hp)
                        by_cases hqy : q = y₂
                        · subst hqy; exact Bool.eq_false_iff.mpr (hnoy p hp)
                        · by_cases hqK2 : q ∈ K₂
                          · cases hadj : G.adj p q with
                            | false => rfl
                            | true =>
                                exfalso
                                have hqKe : q ∈ K₂.erase b := Finset.mem_erase.mpr ⟨hqT.1, hqK2⟩
                                exact hqCz (Finset.mem_filter.mpr
                                  ⟨hqKe, ReachIn.step (Finset.mem_filter.mp hp).2 hqKe hadj⟩)
                          · exact hK₂sep p hpK2 q (Finset.mem_sdiff.mpr
                              ⟨Finset.mem_erase.mpr ⟨hqy, hqT.2⟩, hqK2⟩)
                      have hb_nK1' : b ∈ T₀ \ K₁ := Finset.mem_sdiff.mpr ⟨hbT0, hb_nK1⟩
                      have hCz_R1 : Cz ⊆ R₁ := fun q hq =>
                        hK₂_subR1 (Finset.erase_subset b K₂ (hCz_sub hq))
                      have hmin_le := hmin2 (b, Cz)
                        ⟨⟨hbT0, hCz_sub_b, ⟨z, hzCz⟩, ⟨y₂, hy2_R⟩, hno_sep⟩, hb_nK1', hCz_R1⟩
                      have hcard_lt : Cz.card < K₂.card :=
                        lt_of_le_of_lt (Finset.card_le_card hCz_sub)
                          (by rw [Finset.card_erase_of_mem hbK2]; have := hK₂ne.card_pos; omega)
                      exact Nat.not_le.mpr hcard_lt hmin_le
                    rcases hex_y2 with ⟨q, hqCz, hadj_qy⟩
                    exact ReachIn.step (hCz_reach q hqCz) (Finset.mem_union_right _
                      (Finset.mem_singleton_self _)) hadj_qy
                  have hmid_conn : ∀ u ∈ T₀ \ (K₁ ∪ K₂), ∀ v ∈ T₀ \ (K₁ ∪ K₂),
                      ReachIn G (T₀ \ (K₁ ∪ K₂)) u v := by
                    have hT0_nK1 : ∀ u ∈ T₀ \ K₁, ∀ v ∈ T₀ \ K₁, ReachIn G (T₀ \ K₁) u v :=
                      fun u hu v hv => reachIn_avoid_component G T₀ y₁ hy₁T0 K₁ hK₁sub hK₁sep
                        (fun a b ha hb => hconnT0 a ha b hb) hu hv
                    have hy₂_in_T0nK1 : y₂ ∈ T₀ \ K₁ := hy₂_nK1
                    have hK₂_sub_er : K₂ ⊆ (T₀ \ K₁).erase y₂ := fun z hz =>
                      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (hK₂sub hz)).1,
                        Finset.mem_sdiff.mpr
                          ⟨(Finset.mem_erase.mp (hK₂sub hz)).2, fun h => (Finset.mem_sdiff.mp (hK₂_subR1 hz)).2 h⟩⟩
                    have hsep2' : ∀ p ∈ K₂, ∀ q ∈ ((T₀ \ K₁).erase y₂) \ K₂, G.adj p q = false :=
                      fun p hp q hq => hK₂sep p hp q (Finset.mem_sdiff.mpr
                        ⟨Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).1,
                          (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hq).1).2).1⟩,
                          (Finset.mem_sdiff.mp hq).2⟩)
                    have h_eq : (T₀ \ K₁) \ K₂ = T₀ \ (K₁ ∪ K₂) := by
                      ext z; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
                    intro u hu v hv
                    rw [← h_eq]
                    exact reachIn_avoid_component G (T₀ \ K₁) y₂ hy₂_in_T0nK1 K₂ hK₂_sub_er
                      hsep2' (fun a b ha hb => hT0_nK1 a ha b hb) (h_eq.symm ▸ hu) (h_eq.symm ▸ hv)
                  have hmid_sub_U : T₀ \ (K₁ ∪ K₂) ⊆ U := fun z hz => by
                    have hz' := Finset.mem_sdiff.mp hz
                    have hzx : z ≠ x := (Finset.mem_erase.mp hz'.1).1
                    have hzS : z ∈ S := (Finset.mem_erase.mp hz'.1).2
                    have hza : z ≠ a := fun h => hz'.2 (Finset.mem_union_left _ (h ▸ haK1))
                    have hzb : z ≠ b := fun h => hz'.2 (Finset.mem_union_right _ (h ▸ hbK2))
                    exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr ⟨hza, hzS⟩⟩
                  have hK1_sub_U : (K₁.erase a) ∪ {y₁} ⊆ U := fun z hz => by
                    rcases Finset.mem_union.mp hz with h1 | h2
                    · have hza := (Finset.mem_erase.mp h1).1
                      have hzK1 := (Finset.mem_erase.mp h1).2
                      have hzb : z ≠ b := fun h => hb_nK1 (h ▸ hzK1)
                      have hzT0 := Finset.erase_subset y₁ T₀ (hK₁sub hzK1)
                      exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr
                        ⟨hza, (Finset.mem_erase.mp hzT0).2⟩⟩
                    · rw [Finset.mem_singleton.mp h2]; exact hy₁U
                  have hK2_sub_U : (K₂.erase b) ∪ {y₂} ⊆ U := fun z hz => by
                    rcases Finset.mem_union.mp hz with h1 | h2
                    · have hzb := (Finset.mem_erase.mp h1).1
                      have hzK2 := (Finset.mem_erase.mp h1).2
                      have hza : z ≠ a := fun h => ha_nK2 (h ▸ hzK2)
                      have hzT0 := Finset.erase_subset y₂ T₀ (hK₂sub hzK2)
                      exact Finset.mem_erase.mpr ⟨hzb, Finset.mem_erase.mpr
                        ⟨hza, (Finset.mem_erase.mp hzT0).2⟩⟩
                    · rw [Finset.mem_singleton.mp h2]; exact hy₂U
                  have hx_third : ∃ w ∈ U, G.adj x w = true := by
                    have h3x : (nbrsIn G S x).card = 3 := hreg3 x hxS
                    have hsub : nbrsIn G S x \ {a, b} ⊆ nbrsIn G U x := fun z hz => by
                      have hzs := Finset.mem_sdiff.mp hz
                      have hz_nbr := (mem_nbrsIn G S x z).mp hzs.1
                      have hz_nab : z ≠ a ∧ z ≠ b := by
                        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hzs.2
                      exact (mem_nbrsIn G U x z).mpr
                        ⟨Finset.mem_erase.mpr ⟨hz_nab.2, Finset.mem_erase.mpr ⟨hz_nab.1, hz_nbr.1⟩⟩,
                          hz_nbr.2⟩
                    have hc_diff : 1 ≤ (nbrsIn G S x \ {a, b}).card := by
                      have h1 : (nbrsIn G S x).card ≤
                          (nbrsIn G S x \ {a, b}).card + ({a, b} : Finset (Fin n)).card := by
                        have hsub_u : nbrsIn G S x ⊆ (nbrsIn G S x \ {a, b}) ∪ {a, b} := by
                          intro z hz; by_cases h : z ∈ ({a, b} : Finset (Fin n))
                          · exact Finset.mem_union_right _ h
                          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, h⟩)
                        exact le_trans (Finset.card_le_card hsub_u) (Finset.card_union_le _ _)
                      have h2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
                      omega
                    obtain ⟨w, hw⟩ := Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one hc_diff)
                    rcases (mem_nbrsIn G U x w).mp (hsub hw) with ⟨hwU, hadj_xw⟩
                    exact ⟨w, hwU, hadj_xw⟩
                  rcases hx_third with ⟨w, hwU, hadj_xw⟩
                  have hy1_in_mid : y₁ ∈ T₀ \ (K₁ ∪ K₂) :=
                    Finset.mem_sdiff.mpr ⟨hy₁T0, fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      · exact hy₁_nK1 h1
                      · exact hy₁_nK2 h2⟩
                  have hy2_in_mid : y₂ ∈ T₀ \ (K₁ ∪ K₂) :=
                    Finset.mem_sdiff.mpr ⟨hy₂T0, fun h => by
                      rcases Finset.mem_union.mp h with h1 | h2
                      · exact (Finset.mem_sdiff.mp hy₂_nK1).2 h1
                      · exact hy₂_nK2 h2⟩
                  have h_y1_y2 : ReachIn G U y₁ y₂ :=
                    reachIn_mono hmid_sub_U (hmid_conn y₁ hy1_in_mid y₂ hy2_in_mid)
                  have hx_y1 : ReachIn G U x y₁ := by
                    have hwS : w ∈ S :=
                      Finset.erase_subset a S (Finset.erase_subset b (S.erase a) hwU |> fun _ =>
                        Finset.mem_erase.mp hwU |>.2)
                    have hwx : w ≠ x := fun heq => by subst heq; rw [G.irrefl] at hadj_xw; cases hadj_xw
                    have hwa : w ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hwU).2).1
                    have hwb : w ≠ b := (Finset.mem_erase.mp hwU).1
                    have hwT0 : w ∈ T₀ := Finset.mem_erase.mpr ⟨hwx, hwS⟩
                    by_cases hwK1 : w ∈ K₁
                    · have hr1 := reachIn_mono hK1_sub_U
                        (hK₁_adj_y1 w (Finset.mem_erase.mpr ⟨hwa, hwK1⟩))
                      exact ReachIn.step (ReachIn.refl hxU) hwU hadj_xw |> fun h => reachIn_trans h hr1
                    · by_cases hwK2 : w ∈ K₂
                      · have hr2 := reachIn_mono hK2_sub_U
                          (hK₂_adj_y2 w (Finset.mem_erase.mpr ⟨hwb, hwK2⟩))
                        exact reachIn_trans (ReachIn.step (ReachIn.refl hxU) hwU hadj_xw)
                          (reachIn_trans hr2 (reachIn_symm_clean h_y1_y2))
                      · have hwm : w ∈ T₀ \ (K₁ ∪ K₂) := Finset.mem_sdiff.mpr
                          ⟨hwT0, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩
                        exact reachIn_trans (ReachIn.step (ReachIn.refl hxU) hwU hadj_xw)
                          (reachIn_mono hmid_sub_U (hmid_conn w hwm y₁ hy1_in_mid))
                  refine ⟨a, b, x, haS, hbS, hxS, hab, hadj_ab,
                    G.symm x a ▸ hadj_xa, G.symm x b ▸ hadj_xb, fun z hz => ?_⟩
                  by_cases hzx : z = x
                  · subst hzx; exact ReachIn.refl hxU
                  · have hzS : z ∈ S :=
                      (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
                    have hza : z ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
                    have hzb : z ≠ b := (Finset.mem_erase.mp hz).1
                    have hzT0 : z ∈ T₀ := Finset.mem_erase.mpr ⟨hzx, hzS⟩
                    by_cases hzK1 : z ∈ K₁
                    · exact reachIn_trans hx_y1
                        (reachIn_symm_clean (reachIn_mono hK1_sub_U
                          (hK₁_adj_y1 z (Finset.mem_erase.mpr ⟨hza, hzK1⟩))))
                    · by_cases hzK2 : z ∈ K₂
                      · exact reachIn_trans (reachIn_trans hx_y1 h_y1_y2)
                          (reachIn_symm_clean (reachIn_mono hK2_sub_U
                            (hK₂_adj_y2 z (Finset.mem_erase.mpr ⟨hzb, hzK2⟩))))
                      · have hzm : z ∈ T₀ \ (K₁ ∪ K₂) := Finset.mem_sdiff.mpr
                          ⟨hzT0, fun h => by rcases Finset.mem_union.mp h with h1 | h2 <;> contradiction⟩
                        exact reachIn_trans hx_y1
                          (reachIn_mono hmid_sub_U (hmid_conn y₁ hy1_in_mid z hzm))
                · push Not at hsep0
                  have h2connT0 : ∀ y ∈ T₀, ∀ u ∈ T₀.erase y, ∀ v ∈ T₀.erase y,
                      ReachIn G (T₀.erase y) u v := by
                    intro y hy u hu v hv
                    by_contra hnuv
                    let Ky := (T₀.erase y).filter fun w => ReachIn G (T₀.erase y) u w
                    have hno_sep : ∀ p ∈ Ky, ∀ q ∈ (T₀.erase y) \ Ky, G.adj p q = false := by
                      intro p hp q hq
                      cases hadj : G.adj p q with
                      | false => rfl
                      | true =>
                          exfalso
                          have hq' := Finset.mem_sdiff.mp hq
                          exact hq'.2 (Finset.mem_filter.mpr
                            ⟨hq'.1, ReachIn.step (Finset.mem_filter.mp hp).2 hq'.1 hadj⟩)
                    exact hsep0 (y, Ky) ⟨hy, Finset.filter_subset _ _,
                      ⟨u, Finset.mem_filter.mpr ⟨hu, ReachIn.refl hu⟩⟩,
                      ⟨v, Finset.mem_sdiff.mpr ⟨hv, fun h => hnuv (Finset.mem_filter.mp h).2⟩⟩,
                      hno_sep⟩
                  let Nx := nbrsIn G S x
                  have hNx3 : Nx.card = 3 := hreg3 x hxS
                  have hex_nonadj : ∃ u ∈ Nx, ∃ v ∈ Nx, u ≠ v ∧ G.adj u v = false := by
                    by_contra hcliq; push Not at hcliq
                    have h3 : Nx.card = 3 := hNx3
                    have hne1 : Nx.Nonempty := Finset.card_pos.mp (by omega)
                    rcases hne1 with ⟨w0, hw0⟩
                    have hne2 : (Nx.erase w0).Nonempty := Finset.card_pos.mp
                      (by rw [Finset.card_erase_of_mem hw0]; omega)
                    rcases hne2 with ⟨w1, hw1'⟩
                    have hw1 := (Finset.mem_erase.mp hw1').2
                    have hw01 : w0 ≠ w1 := (Finset.mem_erase.mp hw1').1.symm
                    have hne3 : ((Nx.erase w0).erase w1).Nonempty := Finset.card_pos.mp
                      (by rw [Finset.card_erase_of_mem hw1', Finset.card_erase_of_mem hw0]; omega)
                    rcases hne3 with ⟨w2, hw2'⟩
                    have hw12 : w1 ≠ w2 := (Finset.mem_erase.mp hw2').1.symm
                    have hw02 : w0 ≠ w2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2').2).1.symm
                    have hw2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hw2').2).2
                    have h_all : ∀ a ∈ Nx, ∀ b ∈ Nx, a ≠ b → G.adj a b = true := fun a ha b hb hab => by
                      cases hadj : G.adj a b with
                      | true => rfl
                      | false => exact absurd hadj (hcliq a ha b hb hab)
                    exact hK4 x w0 w1 w2
                      ((mem_nbrsIn G S x w0).mp hw0).2 ((mem_nbrsIn G S x w1).mp hw1).2
                      ((mem_nbrsIn G S x w2).mp hw2).2 (h_all w0 hw0 w1 hw1 hw01)
                      (h_all w0 hw0 w2 hw2 hw02) (h_all w1 hw1 w2 hw2 hw12)
                  rcases hex_nonadj with ⟨u, huNx, v, hvNx, huv, hadj_uv⟩
                  have huS := ((mem_nbrsIn G S x u).mp huNx).1
                  have hadj_xu := ((mem_nbrsIn G S x u).mp huNx).2
                  have hvS := ((mem_nbrsIn G S x v).mp hvNx).1
                  have hadj_xv := ((mem_nbrsIn G S x v).mp hvNx).2
                  have hux : u ≠ x := fun heq => by subst heq; rw [G.irrefl] at hadj_xu; cases hadj_xu
                  let B4 := insert x Nx
                  have hB4_sub : (B4.erase u).erase v ⊆ B4 := fun z hz =>
                    Finset.erase_subset _ _ (Finset.erase_subset _ _ hz)
                  have huB4 : u ∈ B4 := Finset.mem_insert_of_mem huNx
                  have hvB4 : v ∈ B4.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_insert_of_mem hvNx⟩
                  have hB4_card : ((B4.erase u).erase v).card ≤ 2 := by
                    have h0 : B4.card ≤ 4 := le_trans (Finset.card_insert_le x Nx) (by omega)
                    have h1 : (B4.erase u).card = B4.card - 1 := Finset.card_erase_of_mem huB4
                    have h2 : ((B4.erase u).erase v).card = (B4.erase u).card - 1 :=
                      Finset.card_erase_of_mem hvB4
                    have hu_pos : 1 ≤ B4.card := Finset.card_pos.mpr ⟨u, huB4⟩
                    omega
                  let Nu := nbrsIn G S u
                  have hNu3 : Nu.card = 3 := hreg3 u huS
                  have hex_b : ∃ b ∈ Nu, b ∉ B4 := by
                    by_contra hsub; push Not at hsub
                    have hsub' : Nu ⊆ (B4.erase u).erase v := fun b hb => by
                      have hb_u : b ≠ u := fun heq => by
                        subst heq; have := ((mem_nbrsIn G S b b).mp hb).2; rw [G.irrefl] at this; cases this
                      have hb_v : b ≠ v := fun heq => by
                        subst heq; have := ((mem_nbrsIn G S u b).mp hb).2; rw [hadj_uv] at this; cases this
                      exact Finset.mem_erase.mpr ⟨hb_v, Finset.mem_erase.mpr ⟨hb_u, hsub b hb⟩⟩
                    have := Finset.card_le_card hsub'
                    omega
                  rcases hex_b with ⟨b, hbNu, hbnB4⟩
                  have hbS := ((mem_nbrsIn G S u b).mp hbNu).1
                  have hadj_ub := ((mem_nbrsIn G S u b).mp hbNu).2
                  have hbx : b ≠ x := fun h => hbnB4 (h ▸ Finset.mem_insert_self _ _)
                  have hadj_xb : G.adj x b = false := by
                    cases hadj : G.adj x b with
                    | false => rfl
                    | true =>
                        exact False.elim (hbnB4 (Finset.mem_insert_of_mem
                          ((mem_nbrsIn G S x b).mpr ⟨hbS, hadj⟩)))
                  have hbu : b ≠ u := fun h => by subst h; rw [G.irrefl] at hadj_ub; cases hadj_ub
                  have hbT0 : b ∈ T₀ := Finset.mem_erase.mpr ⟨hbx, hbS⟩
                  have huT0b : u ∈ T₀.erase b := Finset.mem_erase.mpr
                    ⟨hbu.symm, Finset.mem_erase.mpr ⟨hux, huS⟩⟩
                  have hU_eq : (S.erase x).erase b = T₀.erase b := rfl
                  refine ⟨x, b, u, hxS, hbS, huS, hbx.symm, hadj_xb, hadj_xu, G.symm u b ▸ hadj_ub,
                    fun z hz => ?_⟩
                  rw [hU_eq] at hz ⊢
                  exact h2connT0 b hbT0 u huT0b z hz
              rcases hbuild with ⟨a, b, r, haS, hbS, hrS, hab, hadj_ab, hadj_ar, hadj_br, hconnU⟩
              let T := (S.erase a).erase b
              have hTS : T ⊆ S := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
              have hra : r ≠ a := fun h => by subst h; rw [G.irrefl] at hadj_ar; cases hadj_ar
              have hrb : r ≠ b := fun h => by subst h; rw [G.irrefl] at hadj_br; cases hadj_br
              have hrT : r ∈ T := Finset.mem_erase.mpr ⟨hrb, Finset.mem_erase.mpr ⟨hra, hrS⟩⟩
              have hST_eq : S \ T = {a, b} := by
                ext z; simp only [T, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert,
                  Finset.mem_singleton]
                constructor
                · rintro ⟨hzS, hnot⟩
                  by_cases hzb : z = b
                  · exact Or.inr hzb
                  · by_cases hza : z = a
                    · exact Or.inl hza
                    · exact absurd ⟨hzb, hza, hzS⟩ hnot
                · rintro (rfl | rfl)
                  · exact ⟨haS, fun h => h.2.1 rfl⟩
                  · exact ⟨hbS, fun h => h.1 rfl⟩
              have hχ0 : IsProperOn G (S \ T) (fun _ => 0) := by
                rw [hST_eq]; intro p hp q hq hadj
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                · rw [G.irrefl] at hadj; cases hadj
                · rw [hadj_ab] at hadj; cases hadj
                · rw [G.symm] at hadj; rw [hadj_ab] at hadj; cases hadj
                · rw [G.irrefl] at hadj; cases hadj
              have ha_in : a ∈ nbrsIn G S r ∩ (S \ T) :=
                Finset.mem_inter.mpr ⟨(mem_nbrsIn G S r a).mpr ⟨haS, G.symm a r ▸ hadj_ar⟩,
                  by rw [hST_eq]; exact Finset.mem_insert_self _ _⟩
              have hb_in : b ∈ nbrsIn G S r ∩ (S \ T) :=
                Finset.mem_inter.mpr ⟨(mem_nbrsIn G S r b).mpr ⟨hbS, G.symm b r ▸ hadj_br⟩,
                  by rw [hST_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              exact extend_color_to_root G hΔ S T.card T r (fun _ => 0) rfl hTS hrT
                hconnU hχ0 (Or.inr ⟨a, ha_in, b, hb_in, hab, rfl⟩)
        · have hC0_sub : C0 ⊆ S := Finset.filter_subset _ _
          have hC0_lt : C0.card < k := by
            have hne : (S \ C0).Nonempty := by
              by_contra he; rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at he
              exact hC0 (Finset.Subset.antisymm hC0_sub he)
            rcases hne with ⟨z, hz⟩
            have hzS := (Finset.mem_sdiff.mp hz).1
            have hzC := (Finset.mem_sdiff.mp hz).2
            have hsub : C0 ⊆ S.erase z := fun w hw =>
              Finset.mem_erase.mpr ⟨fun h => hzC (h ▸ hw), hC0_sub hw⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hzS] at hc; omega
          have hS0_lt : (S \ C0).card < k := by
            have hx0C : x0 ∈ C0 := Finset.mem_filter.mpr ⟨hx0, ReachIn.refl hx0⟩
            have hsub : S \ C0 ⊆ S.erase x0 := fun w hw =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hx0C),
                (Finset.mem_sdiff.mp hw).1⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hx0] at hc; omega
          obtain ⟨χ₁, hχ₁⟩ := ih C0.card hC0_lt C0 rfl
          obtain ⟨χ₂, hχ₂⟩ := ih (S \ C0).card hS0_lt (S \ C0) rfl
          have hno : ∀ u ∈ C0, ∀ v ∈ S \ C0, G.adj u v = false := fun u hu v hv => by
            cases hadj : G.adj u v with
            | false => rfl
            | true =>
                exfalso
                have hv' := Finset.mem_sdiff.mp hv
                exact hv'.2 (Finset.mem_filter.mpr
                  ⟨hv'.1, ReachIn.step (Finset.mem_filter.mp hu).2 hv'.1 hadj⟩)
          refine ⟨fun v => if v ∈ C0 then χ₁ v else χ₂ v, fun u hu v hv hadj => ?_⟩
          by_cases huC : u ∈ C0 <;> by_cases hvC : v ∈ C0
          · simpa [huC, hvC] using hχ₁ u huC v hvC hadj
          · rw [hno u huC v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩)] at hadj; cases hadj
          · rw [G.symm] at hadj; rw [hno v hvC u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)] at hadj; cases hadj
          · simpa [huC, hvC] using hχ₂ u (Finset.mem_sdiff.mpr ⟨hu, huC⟩)
              v (Finset.mem_sdiff.mpr ⟨hv, hvC⟩) hadj

/-- **Constructive Brooks' Degree-`3` Boundary Contrast (`deg3_noK4_threeColorable`):**
every finite simple graph `G` with `DegAtMost3 G` (`Δ ≤ 3`) and `NoK4 G` (`K₄`-free) is properly
`3`-colorable, showing that GJS's `Δ = 4` bound for `NP`-complete `Planar-3-COLOR(Δ ≤ 4)` is
strictly optimal. -/
theorem deg3_noK4_threeColorable {n : Nat} (G : GJSGraph n)
    (hΔ : DegAtMost3 G) (hK4 : NoK4 G) : IsKColorable G 3 := by
  obtain ⟨χ, hχ⟩ := deg3_noK4_threeColorableOn G hΔ hK4 n Finset.univ (by simp)
  exact ⟨χ, fun u v hadj => hχ u (Finset.mem_univ u) v (Finset.mem_univ v) hadj⟩

/-! ## Section 4: Kernel-Checked Concrete Gadget & Brooks Contrast Witnesses -/

/-- Explicit `3 × 3` table of all `9` boundary colorings of `gjsCrossoverGadget` (`W₄`, `13`
vertices) and `gjsCrossoverGadgetDeg4` (`W₄₁`, `41` vertices, `Δ ≤ 4`), certifying both
`gjsCrossoverWitness a b` and `liftG24ToDeg4 (gjsCrossoverWitness a b)` simultaneously. -/
theorem w4_and_w41_all_9_boundary_colorings :
    ∀ a b : Fin 3,
      IsProperKColoring gjsCrossoverGadget 3 (gjsCrossoverWitness a b) ∧
      gjsCrossoverWitness a b 0 = a ∧ gjsCrossoverWitness a b 1 = b ∧
      gjsCrossoverWitness a b 2 = a ∧ gjsCrossoverWitness a b 3 = b ∧
      IsProperKColoring gjsCrossoverGadgetDeg4 3 (liftG24ToDeg4 (gjsCrossoverWitness a b)) ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 0 = a ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 1 = b ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 2 = a ∧
      liftG24ToDeg4 (gjsCrossoverWitness a b) 3 = b := by
  intro a b
  have h1 := gjsCrossoverWitness_spec a b
  have h2 := liftG24ToDeg4_isProper (gjsCrossoverWitness a b) h1.1
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2,
    h2.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1,
    h2.2.2.2.1.trans h1.2.2.2.1, h2.2.2.2.2.trans h1.2.2.2.2⟩

/-- Canonical `4`-variable `10`-clause `MAX-2SAT` gadget block `[(x₀ ∨ x₁ ∨ x₂)]` with auxiliary
variable `x₃`. -/
def gjs10ClauseSampleBlock : GJS2SAT 4 :=
  gjs10ClauseBlock ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩ ⟨3, false⟩

/-- Explicit satisfying (`(true, false, false, false)` -> `7` clauses) and falsifying
(`(false, false, false, z)` -> `≤ 6` clauses, matching `z = false` at `6`) kernel-checked
witnesses for the GJS (1976) `10`-clause `MAX-2SAT` gadget. -/
theorem max2sat_10clause_7_vs_6 :
    sat2Count gjs10ClauseSampleBlock (fun i => i == 0) = 7 ∧
    sat2Count gjs10ClauseSampleBlock (fun _ => false) = 6 ∧
    ∀ fn : Fin 4 → Bool, fn 0 = false → fn 1 = false → fn 2 = false →
      sat2Count gjs10ClauseSampleBlock fn ≤ 6 := by
  refine ⟨by decide, by decide, fun fn h0 h1 h2 => ?_⟩
  have hbound := (sat2Count_gjs10ClauseBlock fn ⟨0, false⟩ ⟨1, false⟩ ⟨2, false⟩ ⟨3, false⟩).2
  apply hbound
  unfold evalGJS2Lit
  simp [h0, h1, h2]

/-- The `4`-cycle graph `C₄` (`Δ = 2 ≤ 3`, `K₄`-free, properly `3`-colorable). -/
def c4Graph : GJSGraph 4 :=
  graphFromEdges 4 [(0, 1), (1, 2), (2, 3), (3, 0)]

/-- The `4`-clique graph `K₄` (`Δ = 3`, contains a `K₄`, NOT `3`-colorable). -/
def k4Graph : GJSGraph 4 :=
  graphFromEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- **Kernel-Checked Degree-`3` Contrast Witnesses (`C₄` vs. `K₄`):**
- `c4Graph` satisfies `DegAtMost3 c4Graph ∧ NoK4 c4Graph`, hence `IsKColorable c4Graph 3` both
  via `deg3_noK4_threeColorable` and via an explicit coloring witness.
- `k4Graph` satisfies `DegAtMost3 k4Graph`, fails `NoK4 k4Graph`, and is not `3`-colorable. -/
theorem c4_k4_deg3_contrast_witness :
    (DegAtMost3 c4Graph ∧ NoK4 c4Graph ∧ IsKColorable c4Graph 3) ∧
    (DegAtMost3 k4Graph ∧ ¬ NoK4 k4Graph ∧ ¬ IsKColorable k4Graph 3) := by
  have hc4_deg : DegAtMost3 c4Graph := (hasMaxDegBool_eq_true_iff c4Graph 3).mp (by decide)
  have hc4_noK4 : NoK4 c4Graph := (noK4Bool_eq_true_iff c4Graph).mp (by decide)
  have hc4_col : IsKColorable c4Graph 3 := deg3_noK4_threeColorable c4Graph hc4_deg hc4_noK4
  have hk4_deg : DegAtMost3 k4Graph := (hasMaxDegBool_eq_true_iff k4Graph 3).mp (by decide)
  have hk4_not_noK4 : ¬ NoK4 k4Graph := fun h => h 0 1 2 3 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have hk4_not_col : ¬ IsKColorable k4Graph 3 := by
    rintro ⟨χ, hχ⟩
    have hp : ∀ c0 c1 c2 c3 : Fin 3,
        !(c0 != c1 && c0 != c2 && c0 != c3 && c1 != c2 && c1 != c3 && c2 != c3) = true := by
      decide
    have hnp := hp (χ 0) (χ 1) (χ 2) (χ 3)
    have h01 := hχ 0 1 (by decide)
    have h02 := hχ 0 2 (by decide)
    have h03 := hχ 0 3 (by decide)
    have h12 := hχ 1 2 (by decide)
    have h13 := hχ 1 3 (by decide)
    have h23 := hχ 2 3 (by decide)
    simp [h01, h02, h03, h12, h13, h23] at hnp
  exact ⟨⟨hc4_deg, hc4_noK4, hc4_col⟩, ⟨hk4_deg, hk4_not_noK4, hk4_not_col⟩⟩

end PNP.GJS76ReductionAndBrooksCore

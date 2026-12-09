/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BDK20DecisionTreeSequentCore

/-!
# Buss–Das–Knop (2020): `LDT ≡_p 1-LK` and `Tree-1-LK ≤_p Tree-LDT ≤_{qp} Tree-1-LK`

This module proves all polynomial and quasipolynomial simulation theorems between the
decision-tree sequent calculi (`LDT`, `Tree-LDT`) and depth-1 Gentzen sequent calculi
(`1-LK`, `Tree-1-LK`) from Section 3 of Sam Buss, Anupam Das, and Alexander Knop (*CSL 2020*,
LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`):

1. **Section 1 — Theorem 3.9 (`1-LK ≤_p LDT` and `Tree-1-LK ≤_p Tree-LDT`):**
   Constructive translation `depth1ToDT` mapping depth-1 terms and clauses to `DTForm` via `dtConj`
   and `dtDisj`, cut-free `Tree-LDT` simulation gadgets from Proposition 3.4, and polynomial
   simulators `tree1LK_to_treeLDT` and `dag1LK_to_dagLDT`.
2. **Section 2 — Theorem 3.10 (`LDT ≤_p 1-LK` and `Tree-LDT ≤_{qp} Tree-1-LK`):**
   Boolean sequent translation `dtSeqTo1LK` (`dtCls` on the left, `dtTms` on the right), `orL` /
   `andR` decision-rule gadgets (Equations (14)–(15)), symmetric cut elimination against
   Proposition 3.6(a) (`prop3_6_tms_to_cls`), balanced smaller-subtree cut recursion giving
   quasipolynomial `treeLDT_to_tree1LK`, and DAG cut-matrix elimination giving polynomial
   `dagLDT_to_dag1LK`.
3. **Section 3 — `CNFProofSystem` Packaging & `PSimulates` / `QPSimulates` Master Theorems:**
   Packages `LDT`, `Tree-LDT`, `1-LK`, `Tree-1-LK`, and unrestricted `LK` as sound `CNFProofSystem`
   instances, proves the clause-expansion bridge `tree1LK_clause_to_dtCls`, and derives the full
   `PSimulates` / `QPSimulates` equivalences over CNF refutations.

## Literature Reference

- S. Buss, A. Das, & A. Knop, *Proof Complexity of Systems of (Non-Deterministic) Decision Trees
  and Branching Programs*, *28th EACSL Annual Conference on Computer Science Logic (CSL 2020)*,
  LIPIcs Vol. 152, pp. 12:1–12:17, `doi:10.4230/LIPIcs.CSL.2020.12`.
-/

set_option autoImplicit false

namespace PNP.BDK20Depth1LKSimTheorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates length_lt_cnfSize)
open PNP.BussPudlakLiarGame (ceilLog2 le_two_pow_ceilLog2 two_pow_ceilLog2_le ceilLog2_mono)
open PNP.KrajicekRLogWPHPUpperBounds (QPSimulates qpsimulates_of_psimulates)
open PNP.BDK20DecisionTreeSequentCore

local macro "ldt_sub" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeLDT.sequent] at h ⊢
             first | (simp only [List.mem_cons] at h ⊢; tauto) | tauto))

local macro "lk_sub" : tactic =>
  `(tactic| (intro _ h
             dsimp only [TreeBDKLK.sequent] at h ⊢
             first | (simp only [List.mem_cons] at h ⊢; tauto) | tauto))

/-! ## Section 1: `1-LK ≤_p LDT` and `Tree-1-LK ≤_p Tree-LDT` (Theorem 3.9) -/

/-- Extract the literal list of a `BDKLKForm` term (`none` represents constant `false`). -/
def termLits {n : Nat} : BDKLKForm n → Option (List (Lit n))
  | .const true => some []
  | .const false => none
  | .atom p => some [p]
  | .and A B =>
      match termLits A, termLits B with
      | some ps, some qs => some (ps ++ qs)
      | _, _ => none
  | .or _ _ => none

/-- Decision-tree translation of a term formula via `dtConj`. -/
def termDT {n : Nat} (A : BDKLKForm n) : DTForm n :=
  match termLits A with | some ps => dtConj ps | none => .const false

/-- Extract the literal list of a `BDKLKForm` clause (`none` represents constant `true`). -/
def clauseLits {n : Nat} : BDKLKForm n → Option (List (Lit n))
  | .const false => some []
  | .const true => none
  | .atom p => some [p]
  | .or A B =>
      match clauseLits A, clauseLits B with
      | some ps, some qs => some (ps ++ qs)
      | _, _ => none
  | .and _ _ => none

/-- Decision-tree translation of a clause formula via `dtDisj`. -/
def clauseDT {n : Nat} (A : BDKLKForm n) : DTForm n :=
  match clauseLits A with | some ps => dtDisj ps | none => .const true

/-- Canonical translation from depth-1 `BDKLKForm` formulas to `DTForm` (Buss–Das–Knop §3). -/
def depth1ToDT {n : Nat} (A : BDKLKForm n) : DTForm n :=
  if A.isTerm then termDT A else clauseDT A

/-- `depth1ToDT` preserves atomic literals. -/
theorem depth1ToDT_atom {n : Nat} (p : Lit n) : depth1ToDT (.atom p) = .atom p := rfl

/-- `depth1ToDT` preserves constant `false`. -/
theorem depth1ToDT_const_false {n : Nat} : depth1ToDT (.const false : BDKLKForm n) = .const false :=
  rfl

/-- `depth1ToDT` preserves constant `true`. -/
theorem depth1ToDT_const_true {n : Nat} : depth1ToDT (.const true : BDKLKForm n) = .const true :=
  rfl

/-- `termLits` length is bounded by formula size. -/
theorem termLits_length_le {n : Nat} :
    ∀ (A : BDKLKForm n) (ps : List (Lit n)), termLits A = some ps → ps.length ≤ A.size
  | .const true, _, h => by cases h; simp [BDKLKForm.size]
  | .const false, _, h => by cases h
  | .atom _, _, h => by cases h; simp [BDKLKForm.size]
  | .and A B, ps, h => by
      dsimp only [termLits] at h
      cases hA : termLits A <;> cases hB : termLits B <;> simp [hA, hB] at h
      subst h; have := termLits_length_le A _ hA; have := termLits_length_le B _ hB
      simp only [List.length_append, BDKLKForm.size]; omega
  | .or _ _, _, h => by cases h

/-- `clauseLits` length is bounded by formula size. -/
theorem clauseLits_length_le {n : Nat} :
    ∀ (A : BDKLKForm n) (ps : List (Lit n)), clauseLits A = some ps → ps.length ≤ A.size
  | .const false, _, h => by cases h; simp [BDKLKForm.size]
  | .const true, _, h => by cases h
  | .atom _, _, h => by cases h; simp [BDKLKForm.size]
  | .or A B, ps, h => by
      dsimp only [clauseLits] at h
      cases hA : clauseLits A <;> cases hB : clauseLits B <;> simp [hA, hB] at h
      subst h; have := clauseLits_length_le A _ hA; have := clauseLits_length_le B _ hB
      simp only [List.length_append, BDKLKForm.size]; omega
  | .and _ _, _, h => by cases h

/-- On every clause formula, `depth1ToDT` agrees with `clauseDT`. -/
theorem depth1ToDT_eq_clauseDT {n : Nat} :
    ∀ A : BDKLKForm n, A.isClause = true → depth1ToDT A = clauseDT A
  | .const false, _ => rfl | .const true, _ => rfl | .atom _, _ => rfl
  | .or _ _, _ => rfl | .and _ _, h => by cases h

/-- Linear size bound `(depth1ToDT A).size ≤ 2 * A.size + 1`. -/
theorem depth1ToDT_size_le {n : Nat} (A : BDKLKForm n) : (depth1ToDT A).size ≤ 2 * A.size + 1 := by
  dsimp only [depth1ToDT]; split
  · dsimp only [termDT]; cases h : termLits A with
    | none => simp [DTForm.size]
    | some ps => dsimp only; have := dtConj_size_le ps; have := termLits_length_le A ps h; omega
  · dsimp only [clauseDT]; cases h : clauseLits A with
    | none => simp [DTForm.size]
    | some ps => dsimp only; have := dtDisj_size_le ps; have := clauseLits_length_le A ps h; omega

/-- `depth1ToDT` maps `clauseToBDKLK c` identically to `dtDisj c`. -/
theorem depth1ToDT_clauseToBDKLK {n : Nat} (c : Clause n) :
    depth1ToDT (clauseToBDKLK c) = dtDisj c := by
  rw [depth1ToDT_eq_clauseDT _ (isClause_clauseToBDKLK c)]
  have hcl : clauseLits (clauseToBDKLK c) = some c := by
    induction c with
    | nil => rfl
    | cons p ps ih =>
        cases ps with
        | nil => rfl
        | cons q qs =>
            change (match clauseLits (.atom p), clauseLits (clauseToBDKLK (q :: qs)) with
              | some p₁, some p₂ => some (p₁ ++ p₂) | _, _ => none) = some (p :: q :: qs)
            rw [ih]; rfl
  simp [clauseDT, hcl]

/-- Translate a depth-1 `BDKSeq` to a `DTForm` sequent via `depth1ToDT`. -/
def seqDepth1ToDT {n : Nat} (S : BDKSeq (BDKLKForm n)) : BDKSeq (DTForm n) :=
  ⟨S.ant.map depth1ToDT, S.suc.map depth1ToDT⟩

/-- Size bound on `seqDepth1ToDT`: `(seqDepth1ToDT S).size ≤ 3 * S.size`. -/
theorem seqDepth1ToDT_size_le {n : Nat} (S : BDKSeq (BDKLKForm n)) :
    (seqDepth1ToDT S).size DTForm.size ≤ 3 * S.size BDKLKForm.size := by
  have hmap : ∀ xs : List (BDKLKForm n),
      ((xs.map depth1ToDT).map DTForm.size).sum ≤ 3 * (xs.map BDKLKForm.size).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons A As ih =>
        have := depth1ToDT_size_le A; have := A.size_pos
        simp only [List.map_cons, List.sum_cons] at ih ⊢; omega
  have := hmap S.ant; have := hmap S.suc; simp only [seqDepth1ToDT, BDKSeq.size]; omega

/-- Cut-free `Tree-LDT` gadgets for simulating `1-LK` conjunction and disjunction rules. -/
theorem depth1ToDT_gadgets {n : Nat} (A B : BDKLKForm n) :
    (A.isTerm = true → B.isTerm = true →
      (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[depth1ToDT (.and A B)], [depth1ToDT A]⟩ ∧
        t.size ≤ 50 * (A.size + B.size + 2) ^ 2) ∧
      (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[depth1ToDT (.and A B)], [depth1ToDT B]⟩ ∧
        t.size ≤ 50 * (A.size + B.size + 2) ^ 2) ∧
      (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[depth1ToDT A, depth1ToDT B], [depth1ToDT (.and A B)]⟩ ∧
        t.size ≤ 50 * (A.size + B.size + 2) ^ 2)) ∧
    (A.isClause = true → B.isClause = true →
      (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[depth1ToDT A], [depth1ToDT (.or A B)]⟩ ∧
        t.size ≤ 50 * (A.size + B.size + 2) ^ 2) ∧
      (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[depth1ToDT B], [depth1ToDT (.or A B)]⟩ ∧
        t.size ≤ 50 * (A.size + B.size + 2) ^ 2) ∧
      (∃ t : TreeLDT n, t.isValid = true ∧ t.cutFree = true ∧
        t.sequent = ⟨[depth1ToDT (.or A B)], [depth1ToDT A, depth1ToDT B]⟩ ∧
        t.size ≤ 50 * (A.size + B.size + 2) ^ 2)) := by
  have hAsz := depth1ToDT_size_le A; have hBsz := depth1ToDT_size_le B
  constructor
  · intro hA hB
    have hAB : (BDKLKForm.and A B).isTerm = true := by simp [BDKLKForm.isTerm, hA, hB]
    simp only [depth1ToDT, hA, hB, hAB, ite_true] at hAsz hBsz ⊢
    cases htA : termLits A with
    | none =>
        have h1 : termDT A = .const false := by simp [termDT, htA]
        have h2 : termDT (.and A B) = .const false := by simp [termDT, termLits, htA]
        rw [h1, h2]
        refine ⟨⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeLDT.isValid], rfl, rfl,
            by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
          ⟨.axFalse ⟨[.const false], [termDT B]⟩, by simp [TreeLDT.isValid], rfl, rfl,
            by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
          ⟨.axFalse ⟨[.const false, termDT B], [.const false]⟩, by simp [TreeLDT.isValid], rfl, rfl,
            by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩⟩
    | some ps =>
        cases htB : termLits B with
        | none =>
            have h1 : termDT B = .const false := by simp [termDT, htB]
            have h2 : termDT (.and A B) = .const false := by simp [termDT, termLits, htA, htB]
            rw [h1, h2]
            refine ⟨⟨.axFalse ⟨[.const false], [termDT A]⟩, by simp [TreeLDT.isValid], rfl, rfl,
                by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
              ⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeLDT.isValid], rfl, rfl,
                by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
              ⟨.axFalse ⟨[termDT A, .const false], [.const false]⟩, by simp [TreeLDT.isValid], rfl,
                rfl, by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩⟩
        | some qs =>
            have hp := termLits_length_le A ps htA; have hq := termLits_length_le B qs htB
            simp only [termDT, termLits, htA, htB]
            obtain ⟨t₁, hv₁, hcf₁, hseq₁, hs₁⟩ := prop3_4_conj_left ps qs
            obtain ⟨t₂, hv₂, hcf₂, hseq₂, hs₂⟩ := prop3_4_conj_right ps qs
            obtain ⟨t₃, hv₃, hcf₃, hseq₃, hs₃⟩ := prop3_4_conj_join ps qs
            exact ⟨⟨t₁, hv₁, hcf₁, hseq₁, by nlinarith⟩,
              ⟨t₂, hv₂, hcf₂, hseq₂, by nlinarith⟩, ⟨t₃, hv₃, hcf₃, hseq₃, by nlinarith⟩⟩
  · intro hA hB
    have hAB : (BDKLKForm.or A B).isClause = true := by simp [BDKLKForm.isClause, hA, hB]
    rw [depth1ToDT_eq_clauseDT A hA] at hAsz ⊢
    rw [depth1ToDT_eq_clauseDT B hB] at hBsz ⊢
    rw [depth1ToDT_eq_clauseDT (.or A B) hAB]
    cases hcA : clauseLits A with
    | none =>
        have h1 : clauseDT A = .const true := by simp [clauseDT, hcA]
        have h2 : clauseDT (.or A B) = .const true := by simp [clauseDT, clauseLits, hcA]
        rw [h1, h2]
        refine ⟨⟨.axTrue ⟨[.const true], [.const true]⟩, by simp [TreeLDT.isValid], rfl, rfl,
            by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
          ⟨.axTrue ⟨[clauseDT B], [.const true]⟩, by simp [TreeLDT.isValid], rfl, rfl,
            by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
          ⟨.axTrue ⟨[.const true], [.const true, clauseDT B]⟩, by simp [TreeLDT.isValid], rfl, rfl,
            by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩⟩
    | some ps =>
        cases hcB : clauseLits B with
        | none =>
            have h1 : clauseDT B = .const true := by simp [clauseDT, hcB]
            have h2 : clauseDT (.or A B) = .const true := by simp [clauseDT, clauseLits, hcA, hcB]
            rw [h1, h2]
            refine ⟨⟨.axTrue ⟨[clauseDT A], [.const true]⟩, by simp [TreeLDT.isValid], rfl, rfl,
                by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
              ⟨.axTrue ⟨[.const true], [.const true]⟩, by simp [TreeLDT.isValid], rfl, rfl,
                by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩,
              ⟨.axTrue ⟨[.const true], [clauseDT A, .const true]⟩, by simp [TreeLDT.isValid], rfl,
                rfl, by simp [TreeLDT.size, BDKSeq.size, DTForm.size]; nlinarith⟩⟩
        | some qs =>
            have hp := clauseLits_length_le A ps hcA; have hq := clauseLits_length_le B qs hcB
            simp only [clauseDT, clauseLits, hcA, hcB]
            obtain ⟨t₁, hv₁, hcf₁, hseq₁, hs₁⟩ := prop3_4_disj_left ps qs
            obtain ⟨t₂, hv₂, hcf₂, hseq₂, hs₂⟩ := prop3_4_disj_right ps qs
            obtain ⟨t₃, hv₃, hcf₃, hseq₃, hs₃⟩ := prop3_4_disj_split ps qs
            exact ⟨⟨t₁, hv₁, hcf₁, hseq₁, by nlinarith⟩,
              ⟨t₂, hv₂, hcf₂, hseq₂, by nlinarith⟩, ⟨t₃, hv₃, hcf₃, hseq₃, by nlinarith⟩⟩

private theorem list_mem_size_le_sum {α : Type} (f : α → Nat) :
    ∀ {xs : List α} {x : α}, x ∈ xs → f x ≤ (xs.map f).sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      rcases List.mem_cons.mp h with rfl | ht
      · simp only [List.map_cons, List.sum_cons]; omega
      · have := list_mem_size_le_sum f ht; simp only [List.map_cons, List.sum_cons]; omega

private theorem extendIdxMap {α β : Type} (prev : List α) (a : α) (idxMap : Nat → Nat)
    (idxNew : Nat) (get : Nat → Option β) (tr : α → β)
    (hOld : ∀ i x, prev[i]? = some x → get (idxMap i) = some (tr x))
    (hNew : get idxNew = some (tr a)) :
    ∀ i x, getElem? (prev ++ [a]) i = some x →
      get (if i = prev.length then idxNew else idxMap i) = some (tr x) := by
  intro i x hi
  by_cases heq : i = prev.length
  · subst heq; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hi
    cases hi; simp only [ite_true]; exact hNew
  · have hlt : i < prev.length := by
      by_contra hge
      rw [List.getElem?_append_right (by omega),
        List.getElem?_eq_none (show [a].length ≤ i - prev.length by simp; omega)] at hi
      cases hi
    rw [List.getElem?_append_left hlt] at hi; simp only [heq, ite_false]; exact hOld i x hi

private theorem map_or_size_sum {n : Nat} (q : Lit n) :
    ∀ ls : List (BDKLKForm n),
      ((ls.map (fun X => BDKLKForm.or (.atom q) X)).map BDKLKForm.size).sum =
      (ls.map BDKLKForm.size).sum + 2 * ls.length
  | [] => by simp
  | X :: Xs => by
      have ih := map_or_size_sum q Xs
      simp only [List.map_cons, List.sum_cons, BDKLKForm.size, List.length_cons, ih]; omega

private theorem map_and_size_sum {n : Nat} (q : Lit n) :
    ∀ ls : List (BDKLKForm n),
      ((ls.map (fun X => BDKLKForm.and (.atom q) X)).map BDKLKForm.size).sum =
      (ls.map BDKLKForm.size).sum + 2 * ls.length
  | [] => by simp
  | X :: Xs => by
      have ih := map_and_size_sum q Xs
      simp only [List.map_cons, List.sum_cons, BDKLKForm.size, List.length_cons, ih]; omega

private theorem mem_size_le_seq {α : Type} (sz : α → Nat) {S : BDKSeq α} {X : α}
    (h : X ∈ S.ant ∨ X ∈ S.suc) : sz X ≤ S.size sz := by
  rcases h with ha | hs
  · have := list_mem_size_le_sum sz ha; simp only [BDKSeq.size]; omega
  · have := list_mem_size_le_sum sz hs; simp only [BDKSeq.size]; omega

private theorem poly120_base {a b : Nat} (h : a ≤ 3 * b) :
    a ≤ 120 * b * (b + 2) ^ 2 := by
  have h1 : 1 ≤ (b + 2) ^ 2 := Nat.one_le_pow 2 (b + 2) (by omega)
  have h2 : 120 * b ≤ 120 * b * (b + 2) ^ 2 := Nat.le_mul_of_pos_right _ h1
  omega

private theorem poly120_step1 {u t x s : Nat} (hu : u ≤ 120 * t * (t + 2) ^ 2)
    (hx : x ≤ 3 * s) : u + x ≤ 120 * (t + s) * (t + s + 2) ^ 2 := by
  have h1 : 120 * t * (t + 2) ^ 2 ≤ 120 * t * (t + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 120 * s ≤ 120 * s * (t + s + 2) ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ (by omega))
  have heq : 120 * t * (t + s + 2) ^ 2 + 120 * s * (t + s + 2) ^ 2 =
      120 * (t + s) * (t + s + 2) ^ 2 := by ring
  omega

private theorem poly120_step2 {u1 u2 t1 t2 x s : Nat}
    (hu1 : u1 ≤ 120 * t1 * (t1 + 2) ^ 2) (hu2 : u2 ≤ 120 * t2 * (t2 + 2) ^ 2)
    (hx : x ≤ 3 * s) : u1 + u2 + x ≤ 120 * (t1 + t2 + s) * (t1 + t2 + s + 2) ^ 2 := by
  have h1 : 120 * t1 * (t1 + 2) ^ 2 ≤ 120 * t1 * (t1 + t2 + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 120 * t2 * (t2 + 2) ^ 2 ≤ 120 * t2 * (t1 + t2 + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h3 : 120 * s ≤ 120 * s * (t1 + t2 + s + 2) ^ 2 :=
    Nat.le_mul_of_pos_right _ (Nat.one_le_pow 2 _ (by omega))
  have heq : 120 * t1 * (t1 + t2 + s + 2) ^ 2 + 120 * t2 * (t1 + t2 + s + 2) ^ 2 +
      120 * s * (t1 + t2 + s + 2) ^ 2 = 120 * (t1 + t2 + s) * (t1 + t2 + s + 2) ^ 2 := by ring
  omega

private theorem poly120_gadget {g1 g2 a b bsz x s : Nat}
    (hg1 : g1 ≤ 50 * (a + b + 2) ^ 2) (hg2 : g2 ≤ 50 * (a + b + 2) ^ 2)
    (hab : a + b + 1 ≤ s) (hbsz : bsz ≤ 2 * b + 1) (hx : x ≤ 3 * s) (hs : 1 ≤ s) :
    g1 + g2 + bsz + 2 * x ≤ 120 * s * (s + 2) ^ 2 := by
  have hsq : (a + b + 2) ^ 2 ≤ (s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hsle : s ≤ (s + 2) ^ 2 := by
    have : s + 2 ≤ (s + 2) ^ 2 := by nlinarith
    omega
  have hmul : 120 * (s + 2) ^ 2 ≤ 120 * s * (s + 2) ^ 2 := by
    calc 120 * (s + 2) ^ 2 = 120 * 1 * (s + 2) ^ 2 := by ring
      _ ≤ 120 * s * (s + 2) ^ 2 := Nat.mul_le_mul_right _ (by omega)
  omega

private theorem poly120_gadget_u1 {u t g1 g2 a b bsz x s : Nat}
    (hu : u ≤ 120 * t * (t + 2) ^ 2)
    (hg1 : g1 ≤ 50 * (a + b + 2) ^ 2) (hg2 : g2 ≤ 50 * (a + b + 2) ^ 2)
    (hab : a + b + 1 ≤ s) (hbsz : bsz ≤ 2 * b + 1) (hx : x ≤ 3 * s) (hs : 1 ≤ s) :
    u + g1 + g2 + bsz + 2 * x ≤ 120 * (t + s) * (t + s + 2) ^ 2 := by
  have hg := poly120_gadget hg1 hg2 hab hbsz hx hs
  have h1 : 120 * t * (t + 2) ^ 2 ≤ 120 * t * (t + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 120 * s * (s + 2) ^ 2 ≤ 120 * s * (t + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have heq : 120 * t * (t + s + 2) ^ 2 + 120 * s * (t + s + 2) ^ 2 =
      120 * (t + s) * (t + s + 2) ^ 2 := by ring
  omega

private theorem poly120_gadget_u2 {u1 u2 t1 t2 g3 a b bsz x s : Nat}
    (hu1 : u1 ≤ 120 * t1 * (t1 + 2) ^ 2) (hu2 : u2 ≤ 120 * t2 * (t2 + 2) ^ 2)
    (hg3 : g3 ≤ 50 * (a + b + 2) ^ 2) (hab : a + b + 1 ≤ s)
    (hbsz : bsz ≤ 2 * b + 1) (hx : x ≤ 3 * s) (hs : 1 ≤ s) :
    u1 + u2 + g3 + bsz + 2 * x ≤ 120 * (t1 + t2 + s) * (t1 + t2 + s + 2) ^ 2 := by
  have hg := poly120_gadget hg3 (Nat.zero_le _) hab hbsz hx hs
  have h1 : 120 * t1 * (t1 + 2) ^ 2 ≤ 120 * t1 * (t1 + t2 + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h2 : 120 * t2 * (t2 + 2) ^ 2 ≤ 120 * t2 * (t1 + t2 + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have h3 : 120 * s * (s + 2) ^ 2 ≤ 120 * s * (t1 + t2 + s + 2) ^ 2 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have heq : 120 * t1 * (t1 + t2 + s + 2) ^ 2 + 120 * t2 * (t1 + t2 + s + 2) ^ 2 +
      120 * s * (t1 + t2 + s + 2) ^ 2 = 120 * (t1 + t2 + s) * (t1 + t2 + s + 2) ^ 2 := by ring
  omega

/-- **Theorem 3.9(a) (Buss–Das–Knop 2020): `Tree-1-LK ≤_p Tree-LDT`.** -/
theorem tree1LK_to_treeLDT {n : Nat} :
    ∀ (t : TreeBDKLK n), t.isValid = true → t.allForm BDKLKForm.isDepth1 = true →
      ∃ u : TreeLDT n, u.isValid = true ∧ u.sequent = seqDepth1ToDT t.sequent ∧
        u.size ≤ 120 * t.size * (t.size + 2) ^ 2 := by
  intro t; induction t with
  | axId p S =>
      intro hv _; simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨.axId p (seqDepth1ToDT S), by
        simp only [TreeLDT.isValid, seqDepth1ToDT, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.1, rfl⟩),
          decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.2, rfl⟩)⟩, rfl, ?_⟩
      exact poly120_base (seqDepth1ToDT_size_le S)
  | axEM p S =>
      intro hv _; simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨.axEM p (seqDepth1ToDT S), by
        simp only [TreeLDT.isValid, seqDepth1ToDT, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.1, rfl⟩),
          decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom (negLit p), hv.2, rfl⟩)⟩, rfl, ?_⟩
      exact poly120_base (seqDepth1ToDT_size_le S)
  | axContra p S =>
      intro hv _; simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      refine ⟨.axContra p (seqDepth1ToDT S), by
        simp only [TreeLDT.isValid, seqDepth1ToDT, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.1, rfl⟩),
          decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom (negLit p), hv.2, rfl⟩)⟩, rfl, ?_⟩
      exact poly120_base (seqDepth1ToDT_size_le S)
  | axFalse S =>
      intro hv _; simp only [TreeBDKLK.isValid, decide_eq_true_eq] at hv
      refine ⟨.axFalse (seqDepth1ToDT S), by
        simp only [TreeLDT.isValid, seqDepth1ToDT]
        exact decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.const false, hv, rfl⟩), rfl, ?_⟩
      exact poly120_base (seqDepth1ToDT_size_le S)
  | axTrue S =>
      intro hv _; simp only [TreeBDKLK.isValid, decide_eq_true_eq] at hv
      refine ⟨.axTrue (seqDepth1ToDT S), by
        simp only [TreeLDT.isValid, seqDepth1ToDT]
        exact decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.const true, hv, rfl⟩), rfl, ?_⟩
      exact poly120_base (seqDepth1ToDT_size_le S)
  | struct t S ih =>
      intro hv ha
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u, hvu, hsequ, hszu⟩ := ih hv.1.1 ha.1
      refine ⟨.struct u (seqDepth1ToDT S), ?_, rfl, ?_⟩
      · apply TreeLDT.isValid_struct hvu
        · rw [hsequ]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_map_of_mem (hv.1.2 Y hY)
        · rw [hsequ]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_map_of_mem (hv.2 Y hY)
      · exact poly120_step1 hszu (seqDepth1ToDT_size_le S)
  | cut t₁ t₂ A S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      obtain ⟨u₁, hvu₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.2 ha.1.2
      refine ⟨.cut u₁ u₂ (depth1ToDT A) (seqDepth1ToDT S), ?_, rfl, ?_⟩
      · apply TreeLDT.isValid_cut hvu₁ hvu₂
        · rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_map_of_mem (hv.1.1.1.2 Y hY)
        · rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)
        · rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.1.2 Y hY) with rfl | hYa
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)
        · rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_map_of_mem (hv.2 Y hY)
      · exact poly120_step2 hszu₁ hszu₂ (seqDepth1ToDT_size_le S)
  | andL t A B S ih =>
      intro hv ha
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq,
        listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      have hABd : (BDKLKForm.and A B).isDepth1 = true := by
        simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at ha
        exact ha.2.1 _ hv.1.1.2
      have hABt : A.isTerm = true ∧ B.isTerm = true := by
        simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
      obtain ⟨u, hvu, hsequ, hszu⟩ := ih hv.1.1.1 ha.1
      obtain ⟨⟨g₁, hvg₁, _, hseqg₁, hszg₁⟩, ⟨g₂, hvg₂, _, hseqg₂, hszg₂⟩, _⟩ :=
        (depth1ToDT_gadgets A B).1 hABt.1 hABt.2
      let S' := seqDepth1ToDT S; let S₁ : BDKSeq (DTForm n) := ⟨depth1ToDT B :: S'.ant, S'.suc⟩
      refine ⟨.cut g₂ (.cut g₁ u (depth1ToDT A) S₁) (depth1ToDT B) S', ?_, rfl, ?_⟩
      · apply TreeLDT.isValid_cut hvg₂
        · apply TreeLDT.isValid_cut hvg₁ hvu
          · rw [hseqg₁]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1.2)
          · rw [hseqg₁]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_cons_self
          · rw [hsequ]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            rcases List.mem_cons.mp (hv.1.2 Y hY) with rfl | hY'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hY' with rfl | hYa
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYa))
          · rw [hsequ]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            exact List.mem_map_of_mem (hv.2 Y hY)
        · rw [hseqg₂]; intro X hX; obtain rfl := List.mem_singleton.mp hX
          exact List.mem_map_of_mem hv.1.1.2
        · rw [hseqg₂]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
        all_goals ldt_sub
      · have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
          mem_size_le_seq BDKLKForm.size (Or.inl hv.1.1.2)
        have hSsz := seqDepth1ToDT_size_le S; have hBsz := depth1ToDT_size_le B
        have hSpos : 1 ≤ S.size BDKLKForm.size := by simp [BDKSeq.size]
        have h := poly120_gadget_u1 hszu hszg₁ hszg₂ hABsz hBsz hSsz hSpos
        simp only [S₁, S', TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          TreeBDKLK.size] at h ⊢; omega
  | andR t₁ t₂ A B S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq,
        listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      have hABd : (BDKLKForm.and A B).isDepth1 = true := by
        simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at ha
        exact ha.2.2 _ hv.1.1.1.1.2
      have hABt : A.isTerm = true ∧ B.isTerm = true := by
        simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
      obtain ⟨u₁, hvu₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2 ha.1.2
      obtain ⟨_, _, ⟨g₃, hvg₃, _, hseqg₃, hszg₃⟩⟩ := (depth1ToDT_gadgets A B).1 hABt.1 hABt.2
      let S' := seqDepth1ToDT S; let S₁ : BDKSeq (DTForm n) := ⟨depth1ToDT B :: S'.ant, S'.suc⟩
      refine ⟨.cut u₂ (.cut u₁ g₃ (depth1ToDT A) S₁) (depth1ToDT B) S', ?_, rfl, ?_⟩
      · apply TreeLDT.isValid_cut hvu₂
        · apply TreeLDT.isValid_cut hvu₁ hvg₃
          · rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hv.1.1.1.2 Y hY))
          · rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)
          · rw [hseqg₃]; intro X hX; dsimp only [S₁]; simp only [List.mem_cons] at hX ⊢; tauto
          · rw [hseqg₃]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_map_of_mem hv.1.1.1.1.2
        · rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_map_of_mem (hv.1.2 Y hY)
        · rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hYs
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)
        all_goals ldt_sub
      · have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
          mem_size_le_seq BDKLKForm.size (Or.inr hv.1.1.1.1.2)
        have hSsz := seqDepth1ToDT_size_le S; have hBsz := depth1ToDT_size_le B
        have hSpos : 1 ≤ S.size BDKLKForm.size := by simp [BDKSeq.size]
        have h := poly120_gadget_u2 hszu₁ hszu₂ hszg₃ hABsz hBsz hSsz hSpos
        simp only [S₁, S', TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          TreeBDKLK.size] at h ⊢; omega
  | orL t₁ t₂ A B S ih₁ ih₂ =>
      intro hv ha
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq,
        listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      have hABd : (BDKLKForm.or A B).isDepth1 = true := by
        simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at ha
        exact ha.2.1 _ hv.1.1.1.1.2
      have hABc : A.isClause = true ∧ B.isClause = true := by
        simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
      obtain ⟨u₁, hvu₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1 ha.1.1
      obtain ⟨u₂, hvu₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2 ha.1.2
      obtain ⟨_, _, ⟨g₃, hvg₃, _, hseqg₃, hszg₃⟩⟩ := (depth1ToDT_gadgets A B).2 hABc.1 hABc.2
      let S' := seqDepth1ToDT S; let S₁ : BDKSeq (DTForm n) := ⟨S'.ant, depth1ToDT B :: S'.suc⟩
      refine ⟨.cut (.cut g₃ u₁ (depth1ToDT A) S₁) u₂ (depth1ToDT B) S', ?_, rfl, ?_⟩
      · apply TreeLDT.isValid_cut
        · apply TreeLDT.isValid_cut hvg₃ hvu₁
          · rw [hseqg₃]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_map_of_mem hv.1.1.1.1.2
          · rw [hseqg₃]; intro X hX; dsimp only [S₁]; simp only [List.mem_cons] at hX ⊢; tauto
          · rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            rcases List.mem_cons.mp (hv.1.1.1.2 Y hY) with rfl | hYa
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)
          · rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem (hv.1.1.2 Y hY))
        · exact hvu₂
        · ldt_sub
        · ldt_sub
        · rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          rcases List.mem_cons.mp (hv.1.2 Y hY) with rfl | hYa
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)
        · rw [hsequ₂]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
          exact List.mem_map_of_mem (hv.2 Y hY)
      · have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
          mem_size_le_seq BDKLKForm.size (Or.inl hv.1.1.1.1.2)
        have hSsz := seqDepth1ToDT_size_le S; have hBsz := depth1ToDT_size_le B
        have hSpos : 1 ≤ S.size BDKLKForm.size := by simp [BDKSeq.size]
        have h := poly120_gadget_u2 hszu₁ hszu₂ hszg₃ hABsz hBsz hSsz hSpos
        simp only [S₁, S', TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          TreeBDKLK.size] at h ⊢; omega
  | orR t A B S ih =>
      intro hv ha
      simp only [TreeBDKLK.isValid, Bool.and_eq_true, decide_eq_true_eq,
        listSubBool_eq_true_iff] at hv
      simp only [TreeBDKLK.allForm, Bool.and_eq_true] at ha
      have hABd : (BDKLKForm.or A B).isDepth1 = true := by
        simp only [BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true] at ha
        exact ha.2.2 _ hv.1.1.2
      have hABc : A.isClause = true ∧ B.isClause = true := by
        simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
      obtain ⟨u, hvu, hsequ, hszu⟩ := ih hv.1.1.1 ha.1
      obtain ⟨⟨g₁, hvg₁, _, hseqg₁, hszg₁⟩, ⟨g₂, hvg₂, _, hseqg₂, hszg₂⟩, _⟩ :=
        (depth1ToDT_gadgets A B).2 hABc.1 hABc.2
      let S' := seqDepth1ToDT S; let S₁ : BDKSeq (DTForm n) := ⟨S'.ant, depth1ToDT B :: S'.suc⟩
      refine ⟨.cut (.cut u g₁ (depth1ToDT A) S₁) g₂ (depth1ToDT B) S', ?_, rfl, ?_⟩
      · apply TreeLDT.isValid_cut
        · apply TreeLDT.isValid_cut hvu hvg₁
          · rw [hsequ]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            exact List.mem_map_of_mem (hv.1.2 Y hY)
          · rw [hsequ]; intro X hX; obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
            rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hY'
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hY' with rfl | hYs
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYs))
          · rw [hseqg₁]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_cons_self
          · rw [hseqg₁]; intro X hX; obtain rfl := List.mem_singleton.mp hX
            exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1.2)
        · exact hvg₂
        · ldt_sub
        · ldt_sub
        · rw [hseqg₂]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
        · rw [hseqg₂]; intro X hX; obtain rfl := List.mem_singleton.mp hX
          exact List.mem_map_of_mem hv.1.1.2
      · have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
          mem_size_le_seq BDKLKForm.size (Or.inr hv.1.1.2)
        have hSsz := seqDepth1ToDT_size_le S; have hBsz := depth1ToDT_size_le B
        have hSpos : 1 ≤ S.size BDKLKForm.size := by simp [BDKSeq.size]
        have h := poly120_gadget_u1 hszu hszg₁ hszg₂ hABsz hBsz hSsz hSpos
        simp only [S₁, S', TreeLDT.size, BDKSeq.size, List.map_cons, List.sum_cons,
          TreeBDKLK.size] at h ⊢; omega

/-- **Theorem 3.9(b) (Buss–Das–Knop 2020): `1-LK ≤_p LDT`.** -/
theorem dag1LK_to_dagLDT {n : Nat} {goal : BDKSeq (BDKLKForm n)}
    (π : BDKSepLKProof goal)
    (hd1 : π.steps.all (fun s => s.sequent.allForm BDKLKForm.isDepth1) = true) :
    ∃ π' : LDTProof (seqDepth1ToDT goal), π'.size ≤ 120 * π.size * (π.size + 2) ^ 2 := by
  have hstep : ∀ (prev : List (BDKSeq (BDKLKForm n))) (b : LDTBuf n)
      (idxMap : Nat → Nat) (s : BDKSepLKStep n),
      s.isValid prev = true → s.sequent.allForm BDKLKForm.isDepth1 = true →
      (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqDepth1ToDT S)) →
      ∃ b' : LDTBuf n, ∃ idxNew : Nat,
        (∀ i S, prev[i]? = some S → b'.seqAt (idxMap i) = some (seqDepth1ToDT S)) ∧
        b'.seqAt idxNew = some (seqDepth1ToDT s.sequent) ∧
        (∃ hne : b'.steps ≠ [], (b'.steps.getLast hne).sequent = seqDepth1ToDT s.sequent) ∧
        b'.size ≤ b.size + 120 * s.sequent.size BDKLKForm.size *
          (s.sequent.size BDKLKForm.size + 2) ^ 2 := by
    intro prev b idxMap s hv hd1s hmap
    have hSsz := seqDepth1ToDT_size_le s.sequent
    have hSpos : 1 ≤ s.sequent.size BDKLKForm.size := by simp [BDKSeq.size]
    have hpush : ∀ (st : LDTStep n) (hst : st.isValid (b.steps.map LDTStep.sequent) = true),
        st.sequent = seqDepth1ToDT s.sequent →
        ∃ b' : LDTBuf n, ∃ idxNew : Nat,
          (∀ i S, prev[i]? = some S → b'.seqAt (idxMap i) = some (seqDepth1ToDT S)) ∧
          b'.seqAt idxNew = some (seqDepth1ToDT s.sequent) ∧
          (∃ hne : b'.steps ≠ [], (b'.steps.getLast hne).sequent = seqDepth1ToDT s.sequent) ∧
          b'.size ≤ b.size + 120 * s.sequent.size BDKLKForm.size *
            (s.sequent.size BDKLKForm.size + 2) ^ 2 := by
      intro st hst heq
      let b' := b.push st hst
      refine ⟨b', b.steps.length, fun i S hi => b.push_old st hst (hmap i S hi),
        by rw [← heq]; exact b.push_new st hst,
        ⟨by simp [b', LDTBuf.push], by simp [b', LDTBuf.push, heq]⟩, ?_⟩
      rw [b.push_size, heq]; exact Nat.add_le_add_left (poly120_base hSsz) _
    cases s with
    | axId p S =>
        simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        refine hpush (.axId p (seqDepth1ToDT S)) ?_ rfl
        simp only [LDTStep.isValid, seqDepth1ToDT, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.1, rfl⟩),
          decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.2, rfl⟩)⟩
    | axEM p S =>
        simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        refine hpush (.axEM p (seqDepth1ToDT S)) ?_ rfl
        simp only [LDTStep.isValid, seqDepth1ToDT, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.1, rfl⟩),
          decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom (negLit p), hv.2, rfl⟩)⟩
    | axContra p S =>
        simp only [BDKSepLKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        refine hpush (.axContra p (seqDepth1ToDT S)) ?_ rfl
        simp only [LDTStep.isValid, seqDepth1ToDT, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom p, hv.1, rfl⟩),
          decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.atom (negLit p), hv.2, rfl⟩)⟩
    | axFalse S =>
        simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
        refine hpush (.axFalse (seqDepth1ToDT S)) ?_ rfl
        simp only [LDTStep.isValid, seqDepth1ToDT]
        exact decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.const false, hv, rfl⟩)
    | axTrue S =>
        simp only [BDKSepLKStep.isValid, decide_eq_true_eq] at hv
        refine hpush (.axTrue (seqDepth1ToDT S)) ?_ rfl
        simp only [LDTStep.isValid, seqDepth1ToDT]
        exact decide_eq_true (List.mem_map.mpr ⟨BDKLKForm.const true, hv, rfl⟩)
    | struct i S =>
        dsimp only [BDKSepLKStep.isValid] at hv
        cases h1 : prev[i]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
            refine hpush (.struct (idxMap i) (seqDepth1ToDT S)) ?_ rfl
            have hm1 := hmap i S₁ h1; dsimp only [LDTBuf.seqAt] at hm1
            simp only [LDTStep.isValid, hm1, Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT]
            exact ⟨fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                  exact List.mem_map_of_mem (hv.1 Y hY),
              fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                             exact List.mem_map_of_mem (hv.2 Y hY)⟩
    | cut i₁ i₂ A S =>
        dsimp only [BDKSepLKStep.isValid] at hv
        cases h1 : prev[i₁]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            cases h2 : prev[i₂]? with
            | none => rw [h1, h2] at hv; cases hv
            | some S₂ =>
                rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
                refine hpush (.cut (idxMap i₁) (idxMap i₂) (depth1ToDT A) (seqDepth1ToDT S)) ?_ rfl
                have hm1 := hmap i₁ S₁ h1; have hm2 := hmap i₂ S₂ h2
                dsimp only [LDTBuf.seqAt] at hm1 hm2
                simp only [LDTStep.isValid, hm1, hm2, Bool.and_eq_true, listSubBool_eq_true_iff,
                  seqDepth1ToDT]
                refine ⟨⟨⟨fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                         exact List.mem_map_of_mem (hv.1.1.1 Y hY),
                  fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                 rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                                 · exact List.mem_cons_self
                                 · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)⟩,
                  fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                 rcases List.mem_cons.mp (hv.1.2 Y hY) with rfl | hYa
                                 · exact List.mem_cons_self
                                 · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)⟩,
                  fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                 exact List.mem_map_of_mem (hv.2 Y hY)⟩
    | andL i A B S =>
        dsimp only [BDKSepLKStep.isValid] at hv
        cases h1 : prev[i]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            rw [h1] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
            have hABd : (BDKLKForm.and A B).isDepth1 = true := by
              simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                List.all_eq_true] at hd1s; exact hd1s.1 _ hv.1.1
            have hABt : A.isTerm = true ∧ B.isTerm = true := by
              simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
            obtain ⟨⟨g₁, hvg₁, _, hseqg₁, hszg₁⟩, ⟨g₂, hvg₂, _, hseqg₂, hszg₂⟩, _⟩ :=
              (depth1ToDT_gadgets A B).1 hABt.1 hABt.2
            let b₁ := b.pushTree g₁ hvg₁; let ig₁ := b₁.steps.length - 1
            let b₂ := b₁.pushTree g₂ hvg₂; let ig₂ := b₂.steps.length - 1
            let S' := seqDepth1ToDT S
            let S₁' : BDKSeq (DTForm n) := ⟨depth1ToDT B :: S'.ant, S'.suc⟩
            have hgi1 : b₂.seqAt ig₁ = some g₁.sequent :=
              b₁.pushTree_old g₂ hvg₂ (b.pushTree_new g₁ hvg₁)
            have hgi2 : b₂.seqAt ig₂ = some g₂.sequent := b₁.pushTree_new g₂ hvg₂
            have hgi : b₂.seqAt (idxMap i) = some (seqDepth1ToDT S₁) :=
              b₁.pushTree_old g₂ hvg₂ (b.pushTree_old g₁ hvg₁ (hmap i S₁ h1))
            have hc1v : (LDTStep.cut ig₁ (idxMap i) (depth1ToDT A) S₁').isValid
                (b₂.steps.map LDTStep.sequent) = true := by
              dsimp only [LDTBuf.seqAt] at hgi1 hgi
              simp only [LDTStep.isValid, hgi1, hgi, hseqg₁, Bool.and_eq_true,
                listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
              refine ⟨⟨⟨fun X hX => by obtain rfl := List.mem_singleton.mp hX
                                       exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1),
                fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
                fun X hX => by
                  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                  rcases List.mem_cons.mp (hv.1.2 Y hY) with rfl | hY'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hY' with rfl | hYa
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYa))⟩,
                fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                               exact List.mem_map_of_mem (hv.2 Y hY)⟩
            let b₃ := b₂.push (.cut ig₁ (idxMap i) (depth1ToDT A) S₁') hc1v
            have hc2v : (LDTStep.cut ig₂ b₂.steps.length (depth1ToDT B) S').isValid
                (b₃.steps.map LDTStep.sequent) = true := by
              have h2' := b₂.push_old _ hc1v hgi2; have hn' := b₂.push_new _ hc1v
              dsimp only [LDTBuf.seqAt, LDTStep.sequent] at h2' hn'
              simp only [b₃, LDTStep.isValid, h2', hn', hseqg₂]
              simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
              refine ⟨⟨⟨fun X hX => by obtain rfl := List.mem_singleton.mp hX
                                       exact List.mem_map_of_mem hv.1.1,
                fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
                fun _ hX => hX⟩, fun _ hX => hX⟩
            let b₄ := b₃.push (.cut ig₂ b₂.steps.length (depth1ToDT B) S') hc2v
            refine ⟨b₄, b₃.steps.length, fun j T hj => b₃.push_old _ hc2v (b₂.push_old _ hc1v
                (b₁.pushTree_old g₂ hvg₂ (b.pushTree_old g₁ hvg₁ (hmap j T hj)))),
              b₃.push_new _ hc2v,
              ⟨by simp [b₄, LDTBuf.push],
                by simp [b₄, LDTBuf.push, LDTStep.sequent, BDKSepLKStep.sequent, S']⟩, ?_⟩
            have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
              mem_size_le_seq BDKLKForm.size (Or.inl hv.1.1)
            have hBsz := depth1ToDT_size_le B
            have hs4 : b₄.size =
                b.size + g₁.size + g₂.size + S₁'.size DTForm.size + S'.size DTForm.size := by
              simp only [b₄, b₃, b₂, b₁, LDTBuf.push_size, LDTBuf.pushTree_size, LDTStep.sequent]
            have h := poly120_gadget hszg₁ hszg₂ hABsz hBsz hSsz hSpos
            rw [hs4]; simp only [S₁', S', BDKSeq.size, List.map_cons, List.sum_cons,
              BDKSepLKStep.sequent] at h ⊢; omega
    | andR i₁ i₂ A B S =>
        dsimp only [BDKSepLKStep.isValid] at hv
        cases h1 : prev[i₁]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            cases h2 : prev[i₂]? with
            | none => rw [h1, h2] at hv; cases hv
            | some S₂ =>
                rw [h1, h2] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
                have hABd : (BDKLKForm.and A B).isDepth1 = true := by
                  simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                    List.all_eq_true] at hd1s; exact hd1s.2 _ hv.1.1.1.1
                have hABt : A.isTerm = true ∧ B.isTerm = true := by
                  simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
                obtain ⟨_, _, ⟨g₃, hvg₃, _, hseqg₃, hszg₃⟩⟩ :=
                  (depth1ToDT_gadgets A B).1 hABt.1 hABt.2
                let b₁ := b.pushTree g₃ hvg₃; let ig₃ := b₁.steps.length - 1
                let S' := seqDepth1ToDT S
                let S₁' : BDKSeq (DTForm n) := ⟨depth1ToDT B :: S'.ant, S'.suc⟩
                have hc1v : (LDTStep.cut (idxMap i₁) ig₃ (depth1ToDT A) S₁').isValid
                    (b₁.steps.map LDTStep.sequent) = true := by
                  have hm1 := b.pushTree_old g₃ hvg₃ (hmap i₁ S₁ h1)
                  have hmg := b.pushTree_new g₃ hvg₃
                  dsimp only [LDTBuf.seqAt] at hm1 hmg
                  simp only [b₁, ig₃, LDTStep.isValid, hm1, hmg, hseqg₃]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
                  refine ⟨⟨⟨fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                           exact List.mem_cons_of_mem _
                                             (List.mem_map_of_mem (hv.1.1.1.2 Y hY)),
                    fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                   rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                                   · exact List.mem_cons_self
                                   · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)⟩,
                    fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto⟩,
                    fun X hX => by obtain rfl := List.mem_singleton.mp hX
                                   exact List.mem_map_of_mem hv.1.1.1.1⟩
                let b₂ := b₁.push (.cut (idxMap i₁) ig₃ (depth1ToDT A) S₁') hc1v
                have hc2v : (LDTStep.cut (idxMap i₂) b₁.steps.length (depth1ToDT B) S').isValid
                    (b₂.steps.map LDTStep.sequent) = true := by
                  have hm2 := b₁.push_old _ hc1v (b.pushTree_old g₃ hvg₃ (hmap i₂ S₂ h2))
                  have hn1 := b₁.push_new _ hc1v
                  dsimp only [LDTBuf.seqAt, LDTStep.sequent] at hm2 hn1
                  simp only [b₂, LDTStep.isValid, hm2, hn1]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
                  refine ⟨⟨⟨fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                           exact List.mem_map_of_mem (hv.1.2 Y hY),
                    fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                   rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hYs
                                   · exact List.mem_cons_self
                                   · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYs)⟩,
                    fun _ hX => hX⟩, fun _ hX => hX⟩
                let b₃ := b₂.push (.cut (idxMap i₂) b₁.steps.length (depth1ToDT B) S') hc2v
                refine ⟨b₃, b₂.steps.length, fun j T hj =>
                    b₂.push_old _ hc2v (b₁.push_old _ hc1v (b.pushTree_old g₃ hvg₃ (hmap j T hj))),
                  b₂.push_new _ hc2v,
                  ⟨by simp [b₃, LDTBuf.push],
                    by simp [b₃, LDTBuf.push, LDTStep.sequent, BDKSepLKStep.sequent, S']⟩, ?_⟩
                have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
                  mem_size_le_seq BDKLKForm.size (Or.inr hv.1.1.1.1)
                have hBsz := depth1ToDT_size_le B
                have hs3 : b₃.size =
                    b.size + g₃.size + S₁'.size DTForm.size + S'.size DTForm.size := by
                  simp only [b₃, b₂, b₁, LDTBuf.push_size, LDTBuf.pushTree_size, LDTStep.sequent]
                have h := poly120_gadget hszg₃ (Nat.zero_le _) hABsz hBsz hSsz hSpos
                rw [hs3]; simp only [S₁', S', BDKSeq.size, List.map_cons, List.sum_cons,
                  BDKSepLKStep.sequent] at h ⊢; omega
    | orL i₁ i₂ A B S =>
        dsimp only [BDKSepLKStep.isValid] at hv
        cases h1 : prev[i₁]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            cases h2 : prev[i₂]? with
            | none => rw [h1, h2] at hv; cases hv
            | some S₂ =>
                rw [h1, h2] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
                have hABd : (BDKLKForm.or A B).isDepth1 = true := by
                  simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                    List.all_eq_true] at hd1s; exact hd1s.1 _ hv.1.1.1.1
                have hABc : A.isClause = true ∧ B.isClause = true := by
                  simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
                obtain ⟨_, _, ⟨g₃, hvg₃, _, hseqg₃, hszg₃⟩⟩ :=
                  (depth1ToDT_gadgets A B).2 hABc.1 hABc.2
                let b₁ := b.pushTree g₃ hvg₃; let ig₃ := b₁.steps.length - 1
                let S' := seqDepth1ToDT S
                let S₁' : BDKSeq (DTForm n) := ⟨S'.ant, depth1ToDT B :: S'.suc⟩
                have hc1v : (LDTStep.cut ig₃ (idxMap i₁) (depth1ToDT A) S₁').isValid
                    (b₁.steps.map LDTStep.sequent) = true := by
                  have hmg := b.pushTree_new g₃ hvg₃
                  have hm1 := b.pushTree_old g₃ hvg₃ (hmap i₁ S₁ h1)
                  dsimp only [LDTBuf.seqAt] at hmg hm1
                  simp only [b₁, ig₃, LDTStep.isValid, hmg, hm1, hseqg₃]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
                  refine ⟨⟨⟨fun X hX => by obtain rfl := List.mem_singleton.mp hX
                                           exact List.mem_map_of_mem hv.1.1.1.1,
                    fun X hX => by simp only [List.mem_cons] at hX ⊢; tauto⟩,
                    fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                   rcases List.mem_cons.mp (hv.1.1.1.2 Y hY) with rfl | hYa
                                   · exact List.mem_cons_self
                                   · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)⟩,
                    fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                   exact List.mem_cons_of_mem _
                                     (List.mem_map_of_mem (hv.1.1.2 Y hY))⟩
                let b₂ := b₁.push (.cut ig₃ (idxMap i₁) (depth1ToDT A) S₁') hc1v
                have hc2v : (LDTStep.cut b₁.steps.length (idxMap i₂) (depth1ToDT B) S').isValid
                    (b₂.steps.map LDTStep.sequent) = true := by
                  have hn1 := b₁.push_new _ hc1v
                  have hm2 := b₁.push_old _ hc1v (b.pushTree_old g₃ hvg₃ (hmap i₂ S₂ h2))
                  dsimp only [LDTBuf.seqAt, LDTStep.sequent] at hn1 hm2
                  simp only [b₂, LDTStep.isValid, hn1, hm2]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
                  refine ⟨⟨⟨fun _ hX => hX, fun _ hX => hX⟩,
                    fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                   rcases List.mem_cons.mp (hv.1.2 Y hY) with rfl | hYa
                                   · exact List.mem_cons_self
                                   · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hYa)⟩,
                    fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                   exact List.mem_map_of_mem (hv.2 Y hY)⟩
                let b₃ := b₂.push (.cut b₁.steps.length (idxMap i₂) (depth1ToDT B) S') hc2v
                refine ⟨b₃, b₂.steps.length, fun j T hj =>
                    b₂.push_old _ hc2v (b₁.push_old _ hc1v (b.pushTree_old g₃ hvg₃ (hmap j T hj))),
                  b₂.push_new _ hc2v,
                  ⟨by simp [b₃, LDTBuf.push],
                    by simp [b₃, LDTBuf.push, LDTStep.sequent, BDKSepLKStep.sequent, S']⟩, ?_⟩
                have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
                  mem_size_le_seq BDKLKForm.size (Or.inl hv.1.1.1.1)
                have hBsz := depth1ToDT_size_le B
                have hs3 : b₃.size =
                    b.size + g₃.size + S₁'.size DTForm.size + S'.size DTForm.size := by
                  simp only [b₃, b₂, b₁, LDTBuf.push_size, LDTBuf.pushTree_size, LDTStep.sequent]
                have h := poly120_gadget hszg₃ (Nat.zero_le _) hABsz hBsz hSsz hSpos
                rw [hs3]; simp only [S₁', S', BDKSeq.size, List.map_cons, List.sum_cons,
                  BDKSepLKStep.sequent] at h ⊢; omega
    | orR i A B S =>
        dsimp only [BDKSepLKStep.isValid] at hv
        cases h1 : prev[i]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            rw [h1] at hv
            simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
            have hABd : (BDKLKForm.or A B).isDepth1 = true := by
              simp only [BDKSepLKStep.sequent, BDKSeq.allForm, Bool.and_eq_true,
                List.all_eq_true] at hd1s; exact hd1s.2 _ hv.1.1
            have hABc : A.isClause = true ∧ B.isClause = true := by
              simpa [BDKLKForm.isDepth1, BDKLKForm.isClause, BDKLKForm.isTerm] using hABd
            obtain ⟨⟨g₁, hvg₁, _, hseqg₁, hszg₁⟩, ⟨g₂, hvg₂, _, hseqg₂, hszg₂⟩, _⟩ :=
              (depth1ToDT_gadgets A B).2 hABc.1 hABc.2
            let b₁ := b.pushTree g₁ hvg₁; let ig₁ := b₁.steps.length - 1
            let b₂ := b₁.pushTree g₂ hvg₂; let ig₂ := b₂.steps.length - 1
            let S' := seqDepth1ToDT S
            let S₁' : BDKSeq (DTForm n) := ⟨S'.ant, depth1ToDT B :: S'.suc⟩
            have hgi1 : b₂.seqAt ig₁ = some g₁.sequent :=
              b₁.pushTree_old g₂ hvg₂ (b.pushTree_new g₁ hvg₁)
            have hgi2 : b₂.seqAt ig₂ = some g₂.sequent := b₁.pushTree_new g₂ hvg₂
            have hgi : b₂.seqAt (idxMap i) = some (seqDepth1ToDT S₁) :=
              b₁.pushTree_old g₂ hvg₂ (b.pushTree_old g₁ hvg₁ (hmap i S₁ h1))
            have hc1v : (LDTStep.cut (idxMap i) ig₁ (depth1ToDT A) S₁').isValid
                (b₂.steps.map LDTStep.sequent) = true := by
              dsimp only [LDTBuf.seqAt] at hgi hgi1
              simp only [LDTStep.isValid, hgi, hgi1, hseqg₁]
              simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
              refine ⟨⟨⟨fun X hX => by obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                                       exact List.mem_map_of_mem (hv.1.2 Y hY),
                fun X hX => by
                  obtain ⟨Y, hY, rfl⟩ := List.mem_map.mp hX
                  rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hY'
                  · exact List.mem_cons_self
                  · rcases List.mem_cons.mp hY' with rfl | hYs
                    · exact List.mem_cons_of_mem _ List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hYs))⟩,
                fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
                fun X hX => by obtain rfl := List.mem_singleton.mp hX
                               exact List.mem_cons_of_mem _ (List.mem_map_of_mem hv.1.1)⟩
            let b₃ := b₂.push (.cut (idxMap i) ig₁ (depth1ToDT A) S₁') hc1v
            have hc2v : (LDTStep.cut b₂.steps.length ig₂ (depth1ToDT B) S').isValid
                (b₃.steps.map LDTStep.sequent) = true := by
              have hn1 := b₂.push_new _ hc1v; have h2' := b₂.push_old _ hc1v hgi2
              dsimp only [LDTBuf.seqAt, LDTStep.sequent] at hn1 h2'
              simp only [b₃, LDTStep.isValid, hn1, h2', hseqg₂]
              simp only [Bool.and_eq_true, listSubBool_eq_true_iff, seqDepth1ToDT, S₁', S']
              refine ⟨⟨⟨fun _ hX => hX, fun _ hX => hX⟩,
                fun X hX => by obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self⟩,
                fun X hX => by obtain rfl := List.mem_singleton.mp hX
                               exact List.mem_map_of_mem hv.1.1⟩
            let b₄ := b₃.push (.cut b₂.steps.length ig₂ (depth1ToDT B) S') hc2v
            refine ⟨b₄, b₃.steps.length, fun j T hj => b₃.push_old _ hc2v (b₂.push_old _ hc1v
                (b₁.pushTree_old g₂ hvg₂ (b.pushTree_old g₁ hvg₁ (hmap j T hj)))),
              b₃.push_new _ hc2v,
              ⟨by simp [b₄, LDTBuf.push],
                by simp [b₄, LDTBuf.push, LDTStep.sequent, BDKSepLKStep.sequent, S']⟩, ?_⟩
            have hABsz : A.size + B.size + 1 ≤ S.size BDKLKForm.size :=
              mem_size_le_seq BDKLKForm.size (Or.inr hv.1.1)
            have hBsz := depth1ToDT_size_le B
            have hs4 : b₄.size =
                b.size + g₁.size + g₂.size + S₁'.size DTForm.size + S'.size DTForm.size := by
              simp only [b₄, b₃, b₂, b₁, LDTBuf.push_size, LDTBuf.pushTree_size, LDTStep.sequent]
            have h := poly120_gadget hszg₁ hszg₂ hABsz hBsz hSsz hSpos
            rw [hs4]; simp only [S₁', S', BDKSeq.size, List.map_cons, List.sum_cons,
              BDKSepLKStep.sequent] at h ⊢; omega
  have hloop : ∀ (ss : List (BDKSepLKStep n)) (prev : List (BDKSeq (BDKLKForm n)))
      (b : LDTBuf n) (idxMap : Nat → Nat) (M : Nat),
      bdkLKStepsValid prev ss = true →
      ss.all (fun s => s.sequent.allForm BDKLKForm.isDepth1) = true →
      (∀ s ∈ ss, s.sequent.size BDKLKForm.size ≤ M) →
      (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (seqDepth1ToDT S)) →
      ∀ (hne : ss ≠ []),
      ∃ b' : LDTBuf n, ∃ hne' : b'.steps ≠ [],
        (b'.steps.getLast hne').sequent = seqDepth1ToDT (ss.getLast hne).sequent ∧
        b'.size ≤ b.size + 120 * (ss.map (fun s => s.sequent.size BDKLKForm.size)).sum *
          (M + 2) ^ 2 := by
    intro ss; induction ss with
    | nil => intro _ _ _ _ _ _ _ _ hne; exact absurd rfl hne
    | cons s rest ih =>
        intro prev b idxMap M hv hd1s hM hmap _
        simp only [bdkLKStepsValid, List.all_cons, Bool.and_eq_true] at hv hd1s
        obtain ⟨b₁, idxNew, hmapOld, hnew, ⟨hne₁, hlast₁⟩, hsz₁⟩ :=
          hstep prev b idxMap s hv.1 hd1s.1 hmap
        have hsM := hM s List.mem_cons_self
        cases rest with
        | nil =>
            refine ⟨b₁, hne₁, hlast₁, ?_⟩
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            have hsq : (s.sequent.size BDKLKForm.size + 2) ^ 2 ≤ (M + 2) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hm := Nat.mul_le_mul_left (120 * s.sequent.size BDKLKForm.size) hsq
            omega
        | cons r rs =>
            let idxMap₁ : Nat → Nat := fun j => if j = prev.length then idxNew else idxMap j
            have hmap₁ := extendIdxMap prev s.sequent idxMap idxNew b₁.seqAt seqDepth1ToDT
              hmapOld hnew
            obtain ⟨b₂, hne₂, hlast₂, hsz₂⟩ := ih (prev ++ [s.sequent]) b₁ idxMap₁ M hv.2 hd1s.2
              (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hmap₁ (List.cons_ne_nil r rs)
            refine ⟨b₂, hne₂, by simpa using hlast₂, ?_⟩
            simp only [List.map_cons, List.sum_cons] at hsz₂ ⊢
            have hsq : (s.sequent.size BDKLKForm.size + 2) ^ 2 ≤ (M + 2) ^ 2 :=
              Nat.pow_le_pow_left (by omega) 2
            have hm := Nat.mul_le_mul_left (120 * s.sequent.size BDKLKForm.size) hsq
            have heq : 120 * s.sequent.size BDKLKForm.size * (M + 2) ^ 2 +
                120 * (r.sequent.size BDKLKForm.size +
                  (rs.map (fun s => s.sequent.size BDKLKForm.size)).sum) * (M + 2) ^ 2 =
                120 * (s.sequent.size BDKLKForm.size + (r.sequent.size BDKLKForm.size +
                  (rs.map (fun s => s.sequent.size BDKLKForm.size)).sum)) * (M + 2) ^ 2 := by
              ring
            omega
  have hM : ∀ s ∈ π.steps, s.sequent.size BDKLKForm.size ≤ π.size :=
    fun _ hs => list_mem_size_le_sum (fun x : BDKSepLKStep n => x.sequent.size BDKLKForm.size) hs
  obtain ⟨b', hne', hlast', hsz'⟩ := hloop π.steps [] ⟨[], rfl⟩ (fun _ => 0) π.size π.valid hd1 hM
    (fun _ _ h => by cases h) π.nonempty
  refine ⟨{ steps := b'.steps, valid := b'.valid, nonempty := hne',
            last_eq := by rw [hlast', π.last_eq] }, ?_⟩
  simpa [LDTBuf.size, LDTProof.size, BDKSepLKProof.size] using hsz'

/-! ## Section 2: `LDT ≤_p 1-LK` and `Tree-LDT ≤_{qp} Tree-1-LK` (Theorem 3.10) -/

/-- Boolean translation of a `DTForm` sequent into a `1-LK` sequent (Buss–Das–Knop Eq. (7)):
each antecedent `A` expands to `dtCls A` and each succedent `A` expands to `dtTms A`. -/
def dtSeqTo1LK {n : Nat} (S : BDKSeq (DTForm n)) : BDKSeq (BDKLKForm n) :=
  ⟨S.ant.flatMap dtCls, S.suc.flatMap dtTms⟩

/-- Every formula in `dtSeqTo1LK S` is a depth-1 formula (`isDepth1 = true`). -/
theorem dtSeqTo1LK_isDepth1 {n : Nat} (S : BDKSeq (DTForm n)) :
    (dtSeqTo1LK S).allForm BDKLKForm.isDepth1 = true := by
  simp only [dtSeqTo1LK, BDKSeq.allForm, Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro D hD; obtain ⟨A, _, hDA⟩ := List.mem_flatMap.mp hD
    simp [BDKLKForm.isDepth1, dtCls_isClause A D hDA]
  · intro C hC; obtain ⟨A, _, hCA⟩ := List.mem_flatMap.mp hC
    simp [BDKLKForm.isDepth1, dtTms_isTerm A C hCA]

private theorem sum_map_le_mul {α : Type} (f : α → Nat) (B : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ B) → (xs.map f).sum ≤ xs.length * B
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      have h1 := h x List.mem_cons_self
      have h2 := sum_map_le_mul f B xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Quadratic symbol-size bound for `dtCls A`. -/
theorem dtCls_sum_le {n : Nat} (A : DTForm n) :
    ((dtCls A).map BDKLKForm.size).sum ≤ 2 * A.size ^ 2 := by
  have ⟨hl, hs⟩ := dtCls_bounds A
  have h1 := sum_map_le_mul BDKLKForm.size (2 * A.size) (dtCls A) hs
  have h2 : (dtCls A).length * (2 * A.size) ≤ A.size * (2 * A.size) :=
    Nat.mul_le_mul_right _ hl
  nlinarith

/-- Quadratic symbol-size bound for `dtTms A`. -/
theorem dtTms_sum_le {n : Nat} (A : DTForm n) :
    ((dtTms A).map BDKLKForm.size).sum ≤ 2 * A.size ^ 2 := by
  have ⟨hl, hs⟩ := dtTms_bounds A
  have h1 := sum_map_le_mul BDKLKForm.size (2 * A.size) (dtTms A) hs
  have h2 : (dtTms A).length * (2 * A.size) ≤ A.size * (2 * A.size) :=
    Nat.mul_le_mul_right _ hl
  nlinarith

/-- Quadratic symbol-size bound for `dtSeqTo1LK S`. -/
theorem dtSeqTo1LK_size_le {n : Nat} (S : BDKSeq (DTForm n)) :
    (dtSeqTo1LK S).size BDKLKForm.size ≤ 2 * (S.size DTForm.size) ^ 2 := by
  have hfl : ∀ (f : DTForm n → List (BDKLKForm n)),
      (∀ A, ((f A).map BDKLKForm.size).sum ≤ 2 * A.size ^ 2) →
      ∀ xs : List (DTForm n),
        ((xs.flatMap f).map BDKLKForm.size).sum ≤ 2 * ((xs.map DTForm.size).sum) ^ 2 := by
    intro f hf xs; induction xs with
    | nil => simp
    | cons A As ih =>
        have hA := hf A
        simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons] at ih ⊢
        have hexp : (A.size + (As.map DTForm.size).sum) ^ 2 =
            A.size ^ 2 + 2 * A.size * (As.map DTForm.size).sum + (As.map DTForm.size).sum ^ 2 := by
          ring
        omega
  have h1 := hfl dtCls dtCls_sum_le S.ant
  have h2 := hfl dtTms dtTms_sum_le S.suc
  simp only [dtSeqTo1LK, BDKSeq.size]
  have hexp : ((S.ant.map DTForm.size).sum + (S.suc.map DTForm.size).sum + 1) ^ 2 =
      (S.ant.map DTForm.size).sum ^ 2 + (S.suc.map DTForm.size).sum ^ 2 +
      2 * (S.ant.map DTForm.size).sum * (S.suc.map DTForm.size).sum +
      2 * ((S.ant.map DTForm.size).sum + (S.suc.map DTForm.size).sum) + 1 := by ring
  omega

/-- **Equations (14)–(15) (`orL` prefix-mapping gadget in `Tree-1-LK`):**
Given a `Tree-1-LK` derivation of `Ds ++ Γ ⟹ Δ` with either `q ∈ Δ` or `¬q ∈ Γ`, prepend `q ∨ ·`
to every clause in `Ds` using the premise derivation **once**. -/
theorem tree1LK_orL_map {n : Nat} (q : Lit n) :
    ∀ (Ds Γ Δ : List (BDKLKForm n)) (t : TreeBDKLK n),
      t.isValid = true → t.allForm BDKLKForm.isDepth1 = true →
      (∀ D ∈ Ds, D.isClause = true) →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      t.sequent = ⟨Ds ++ Γ, Δ⟩ → (.atom q ∈ Δ ∨ .atom (negLit q) ∈ Γ) →
      ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
        t'.sequent = ⟨Ds.map (fun D => .or (.atom q) D) ++ Γ, Δ⟩ ∧
        t'.size ≤ t.size + 4 * Ds.length * (2 * Ds.length + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by
  intro Ds; induction Ds with
  | nil =>
      intro Γ Δ t hv ha _ _ _ hseq _
      exact ⟨t, hv, ha, by simpa using hseq, by omega⟩
  | cons D Ds ih =>
      intro Γ Δ t hv ha hDs hΓ hΔ hseq hq
      have hDc : D.isClause = true := hDs D List.mem_cons_self
      have hDd1 : D.isDepth1 = true := by simp [BDKLKForm.isDepth1, hDc]
      have hΓ' : (D :: Γ).all BDKLKForm.isDepth1 = true := by simp [hDd1, hΓ]
      have hq' : .atom q ∈ Δ ∨ .atom (negLit q) ∈ D :: Γ :=
        hq.imp id (List.mem_cons_of_mem D)
      have hseq0 : (TreeBDKLK.struct t ⟨Ds ++ (D :: Γ), Δ⟩).isValid = true :=
        TreeBDKLK.isValid_struct hv
          (by rw [hseq]; intro X hX; simp only [List.cons_append, List.mem_cons,
                List.mem_append] at hX ⊢; tauto)
          (by rw [hseq]; intro _ h; exact h)
      have ha0 : (TreeBDKLK.struct t ⟨Ds ++ (D :: Γ), Δ⟩).allForm BDKLKForm.isDepth1 = true := by
        simp only [TreeBDKLK.allForm, ha, BDKSeq.allForm, List.all_append, hΓ', hΔ,
          Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; simp [BDKLKForm.isDepth1, hDs X (List.mem_cons_of_mem _ hX)]
      obtain ⟨t₁, hv₁, ha₁, hseq₁, hs₁⟩ :=
        ih (D :: Γ) Δ (.struct t ⟨Ds ++ (D :: Γ), Δ⟩) hseq0 ha0
          (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) hΓ' hΔ rfl hq'
      let Sfin : BDKSeq (BDKLKForm n) :=
        ⟨.or (.atom q) D :: (Ds.map (fun X => .or (.atom q) X) ++ Γ), Δ⟩
      let tax : TreeBDKLK n :=
        if _ : .atom q ∈ Δ then .axId q ⟨[.atom q], [.atom q]⟩
        else .axContra (negLit q) ⟨[.atom (negLit q), .atom q], []⟩
      have htax_v : tax.isValid = true := by
        dsimp only [tax]; split
        · simp [TreeBDKLK.isValid]
        · simp [TreeBDKLK.isValid, negLit_negLit]
      have htax_a : tax.allForm BDKLKForm.isDepth1 = true := by
        dsimp only [tax]; split <;> simp [TreeBDKLK.allForm, BDKSeq.allForm,
          BDKLKForm.isDepth1, BDKLKForm.isClause]
      let tFin := TreeBDKLK.orL tax t₁ (.atom q) D Sfin
      refine ⟨tFin, ?_, ?_, rfl, ?_⟩
      · dsimp only [tFin]
        apply TreeBDKLK.isValid_orL htax_v hv₁ List.mem_cons_self
        · dsimp only [tax]; split
          · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
          · rename_i hnd
            have hng : .atom (negLit q) ∈ Γ := hq.resolve_left hnd
            intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_append_right _ hng))
            · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self
        · dsimp only [tax]; split
          · rename_i hd; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact hd
          · intro _ hY; cases hY
        · rw [hseq₁]; intro X hX
          simp only [Sfin, List.mem_cons, List.mem_append] at hX ⊢; tauto
        · rw [hseq₁]; intro _ hY; exact hY
      · simp only [tFin, TreeBDKLK.allForm, htax_a, ha₁, BDKSeq.allForm, Bool.true_and,
          Bool.and_true, Sfin, List.all_cons, List.all_append, hΓ, hΔ, BDKLKForm.isDepth1,
          BDKLKForm.isClause, hDc, Bool.true_or, List.all_eq_true]
        intro X hX; obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hX
        simp [BDKLKForm.isClause, hDs E (List.mem_cons_of_mem _ hE)]
      · have hmap_sz := map_or_size_sum q Ds
        have htax_sz : tax.size ≤ 4 := by
          dsimp only [tax]; split <;> simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]
        simp only [tFin, Sfin, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append,
          List.sum_cons, List.sum_append, BDKLKForm.size, List.length_cons, hmap_sz] at hs₁ ⊢
        have hexp : 4 * (Ds.length + 1) * (2 * (Ds.length + 1) + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) =
            4 * Ds.length * (2 * Ds.length + (Ds.map BDKLKForm.size).sum +
              (D.size + (Γ.map BDKLKForm.size).sum) + (Δ.map BDKLKForm.size).sum + 3) +
            8 * Ds.length + 4 * (2 * (Ds.length + 1) + (D.size + (Ds.map BDKLKForm.size).sum) +
              (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by ring
        omega

/-- **Dual of Equations (14)–(15) (`andR` prefix-mapping gadget in `Tree-1-LK`):**
Given a `Tree-1-LK` derivation of `Γ ⟹ Ts ++ Δ` with either `q ∈ Γ` or `¬q ∈ Δ`, prepend `q ∧ ·`
to every term in `Ts` using the premise derivation **once**. -/
theorem tree1LK_andR_map {n : Nat} (q : Lit n) :
    ∀ (Ts Γ Δ : List (BDKLKForm n)) (t : TreeBDKLK n),
      t.isValid = true → t.allForm BDKLKForm.isDepth1 = true →
      (∀ T ∈ Ts, T.isTerm = true) →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      t.sequent = ⟨Γ, Ts ++ Δ⟩ → (.atom q ∈ Γ ∨ .atom (negLit q) ∈ Δ) →
      ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
        t'.sequent = ⟨Γ, Ts.map (fun T => .and (.atom q) T) ++ Δ⟩ ∧
        t'.size ≤ t.size + 4 * Ts.length * (2 * Ts.length + (Ts.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by
  intro Ts; induction Ts with
  | nil =>
      intro Γ Δ t hv ha _ _ _ hseq _
      exact ⟨t, hv, ha, by simpa using hseq, by omega⟩
  | cons T Ts ih =>
      intro Γ Δ t hv ha hTs hΓ hΔ hseq hq
      have hTt : T.isTerm = true := hTs T List.mem_cons_self
      have hTd1 : T.isDepth1 = true := by simp [BDKLKForm.isDepth1, hTt]
      have hΔ' : (T :: Δ).all BDKLKForm.isDepth1 = true := by simp [hTd1, hΔ]
      have hq' : .atom q ∈ Γ ∨ .atom (negLit q) ∈ T :: Δ :=
        hq.imp id (List.mem_cons_of_mem T)
      have hseq0 : (TreeBDKLK.struct t ⟨Γ, Ts ++ (T :: Δ)⟩).isValid = true :=
        TreeBDKLK.isValid_struct hv (by rw [hseq]; intro _ h; exact h)
          (by rw [hseq]; intro X hX; simp only [List.cons_append, List.mem_cons,
                List.mem_append] at hX ⊢; tauto)
      have ha0 : (TreeBDKLK.struct t ⟨Γ, Ts ++ (T :: Δ)⟩).allForm BDKLKForm.isDepth1 = true := by
        simp only [TreeBDKLK.allForm, ha, BDKSeq.allForm, List.all_append, hΓ, hΔ',
          Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; simp [BDKLKForm.isDepth1, hTs X (List.mem_cons_of_mem _ hX)]
      obtain ⟨t₁, hv₁, ha₁, hseq₁, hs₁⟩ :=
        ih Γ (T :: Δ) (.struct t ⟨Γ, Ts ++ (T :: Δ)⟩) hseq0 ha0
          (fun X hX => hTs X (List.mem_cons_of_mem _ hX)) hΓ hΔ' rfl hq'
      let Sfin : BDKSeq (BDKLKForm n) :=
        ⟨Γ, .and (.atom q) T :: (Ts.map (fun X => .and (.atom q) X) ++ Δ)⟩
      let tax : TreeBDKLK n :=
        if _ : .atom q ∈ Γ then .axId q ⟨[.atom q], [.atom q]⟩
        else .axEM (negLit q) ⟨[], [.atom (negLit q), .atom q]⟩
      have htax_v : tax.isValid = true := by
        dsimp only [tax]; split
        · simp [TreeBDKLK.isValid]
        · simp [TreeBDKLK.isValid, negLit_negLit]
      have htax_a : tax.allForm BDKLKForm.isDepth1 = true := by
        dsimp only [tax]; split <;> simp [TreeBDKLK.allForm, BDKSeq.allForm,
          BDKLKForm.isDepth1, BDKLKForm.isClause]
      let tFin := TreeBDKLK.andR tax t₁ (.atom q) T Sfin
      refine ⟨tFin, ?_, ?_, rfl, ?_⟩
      · dsimp only [tFin]
        apply TreeBDKLK.isValid_andR htax_v hv₁ List.mem_cons_self
        · dsimp only [tax]; split
          · rename_i hg; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hg
          · intro _ hX; cases hX
        · dsimp only [tax]; split
          · intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self
          · rename_i hng
            have hnd : .atom (negLit q) ∈ Δ := hq.resolve_left hng
            intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hnd))
            · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self
        · rw [hseq₁]; intro _ hX; exact hX
        · rw [hseq₁]; intro Y hY
          simp only [Sfin, List.mem_cons, List.mem_append] at hY ⊢; tauto
      · simp only [tFin, TreeBDKLK.allForm, htax_a, ha₁, BDKSeq.allForm, Bool.true_and,
          Bool.and_true, Sfin, List.all_cons, List.all_append, hΓ, hΔ, BDKLKForm.isDepth1,
          BDKLKForm.isTerm, hTt, Bool.or_true, List.all_eq_true]
        intro X hX; obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hX
        simp [BDKLKForm.isTerm, hTs E (List.mem_cons_of_mem _ hE)]
      · have hmap_sz := map_and_size_sum q Ts
        have htax_sz : tax.size ≤ 4 := by
          dsimp only [tax]; split <;> simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]
        simp only [tFin, Sfin, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append,
          List.sum_cons, List.sum_append, BDKLKForm.size, List.length_cons, hmap_sz] at hs₁ ⊢
        have hexp : 4 * (Ts.length + 1) * (2 * (Ts.length + 1) + (T.size + (Ts.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) =
            4 * Ts.length * (2 * Ts.length + (Ts.map BDKLKForm.size).sum +
              (Γ.map BDKLKForm.size).sum + (T.size + (Δ.map BDKLKForm.size).sum) + 3) +
            8 * Ts.length + 4 * (2 * (Ts.length + 1) + (T.size + (Ts.map BDKLKForm.size).sum) +
              (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by ring
        omega

/-- Cut a list of antecedent formulas `Ds` out of `Ds ++ Γ ⟹ Δ` when each `D ∈ Ds` is implied
by some formula `F ∈ Γ` via a `Tree-1-LK` derivation of size `≤ B`, using `t₂` **once**. -/
theorem tree1LK_cutList_mem {n : Nat} {B : Nat} :
    ∀ (Ds Γ Δ : List (BDKLKForm n)) (t₂ : TreeBDKLK n),
      t₂.isValid = true → t₂.allForm BDKLKForm.isDepth1 = true →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      (∀ D ∈ Ds, D.isDepth1 = true) → t₂.sequent = ⟨Ds ++ Γ, Δ⟩ →
      (∀ D ∈ Ds, ∃ F ∈ Γ, ∃ g : TreeBDKLK n, g.isValid = true ∧
        g.allForm BDKLKForm.isDepth1 = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
        t'.sequent = ⟨Γ, Δ⟩ ∧
        t'.size ≤ t₂.size + Ds.length * (B + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by
  intro Ds; induction Ds with
  | nil => intro Γ Δ t₂ hv ha _ _ _ hseq _; exact ⟨t₂, hv, ha, hseq, by omega⟩
  | cons D Ds ih =>
      intro Γ Δ t₂ hv ha hΓ hΔ hDs hseq hG
      obtain ⟨F, hF, g, hvg, hag, hseqg, hszg⟩ := hG D List.mem_cons_self
      let t₁ := TreeBDKLK.cut g t₂ D ⟨Ds ++ Γ, Δ⟩
      have hv₁ : t₁.isValid = true :=
        TreeBDKLK.isValid_cut hvg hv
          (by rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX
              exact List.mem_append_right _ hF)
          (by rw [hseqg]; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self)
          (by rw [hseq]; intro _ h; exact h) (by rw [hseq]; intro _ h; exact h)
      have ha₁ : t₁.allForm BDKLKForm.isDepth1 = true := by
        simp only [t₁, TreeBDKLK.allForm, hag, ha, BDKSeq.allForm, List.all_append, hΓ, hΔ,
          Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      obtain ⟨t', hv', ha', hseq', hs'⟩ :=
        ih Γ Δ t₁ hv₁ ha₁ hΓ hΔ (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) rfl
          (fun X hX => hG X (List.mem_cons_of_mem _ hX))
      refine ⟨t', hv', ha', hseq', ?_⟩
      simp only [t₁, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, List.length_cons] at hs' ⊢
      nlinarith

/-- Cut a list of antecedent formulas `Ds` against derivations of `F ⟹ D` (with `F ∈ Γ`), using
the base derivation `t₂` of `Ds ++ Γ ⟹ Δ` **once**. -/
theorem tree1LK_cutList_left {n : Nat} {F : BDKLKForm n} {B : Nat}
    (Ds Γ Δ : List (BDKLKForm n)) (t₂ : TreeBDKLK n)
    (hv : t₂.isValid = true) (ha : t₂.allForm BDKLKForm.isDepth1 = true)
    (hΓ : Γ.all BDKLKForm.isDepth1 = true) (hΔ : Δ.all BDKLKForm.isDepth1 = true)
    (hDs : ∀ D ∈ Ds, D.isDepth1 = true) (hF : F ∈ Γ) (hseq : t₂.sequent = ⟨Ds ++ Γ, Δ⟩)
    (hG : ∀ D ∈ Ds, ∃ g : TreeBDKLK n, g.isValid = true ∧ g.allForm BDKLKForm.isDepth1 = true ∧
      g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) :
    ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
      t'.sequent = ⟨Γ, Δ⟩ ∧
      t'.size ≤ t₂.size + Ds.length * (B + (Ds.map BDKLKForm.size).sum +
        (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) :=
  tree1LK_cutList_mem Ds Γ Δ t₂ hv ha hΓ hΔ hDs hseq (fun D hD => ⟨F, hF, hG D hD⟩)

/-- Dual of `tree1LK_cutList_left`: cut a list of succedent formulas `Fs` against derivations of
`F ⟹ D` (with `D ∈ Δ`), using the base derivation `t₁` of `Γ ⟹ Fs ++ Δ` **once**. -/
theorem tree1LK_cutList_right {n : Nat} {D : BDKLKForm n} {B : Nat} :
    ∀ (Fs Γ Δ : List (BDKLKForm n)) (t₁ : TreeBDKLK n),
      t₁.isValid = true → t₁.allForm BDKLKForm.isDepth1 = true →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      (∀ F ∈ Fs, F.isDepth1 = true) →
      D ∈ Δ → t₁.sequent = ⟨Γ, Fs ++ Δ⟩ →
      (∀ F ∈ Fs, ∃ g : TreeBDKLK n, g.isValid = true ∧ g.allForm BDKLKForm.isDepth1 = true ∧
        g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
        t'.sequent = ⟨Γ, Δ⟩ ∧
        t'.size ≤ t₁.size + Fs.length * (B + (Γ.map BDKLKForm.size).sum +
          (Fs.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by
  intro Fs; induction Fs with
  | nil =>
      intro Γ Δ t₁ hv ha _ _ _ _ hseq _
      exact ⟨t₁, hv, ha, hseq, by omega⟩
  | cons F Fs ih =>
      intro Γ Δ t₁ hv ha hΓ hΔ hFs hD hseq hG
      obtain ⟨g, hvg, hag, hseqg, hszg⟩ := hG F List.mem_cons_self
      let t₂ := TreeBDKLK.cut t₁ g F ⟨Γ, Fs ++ Δ⟩
      have hv₂ : t₂.isValid = true :=
        TreeBDKLK.isValid_cut hv hvg
          (by rw [hseq]; intro X hX; exact hX)
          (by rw [hseq]; intro Y hY; exact hY)
          (by rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self)
          (by rw [hseqg]; intro Y hY; obtain rfl := List.mem_singleton.mp hY
              exact List.mem_append_right _ hD)
      have ha₂ : t₂.allForm BDKLKForm.isDepth1 = true := by
        simp only [t₂, TreeBDKLK.allForm, hag, ha, BDKSeq.allForm, List.all_append, hΓ, hΔ,
          Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; exact hFs X (List.mem_cons_of_mem _ hX)
      obtain ⟨t', hv', ha', hseq', hs'⟩ :=
        ih Γ Δ t₂ hv₂ ha₂ hΓ hΔ (fun X hX => hFs X (List.mem_cons_of_mem _ hX)) hD rfl
          (fun X hX => hG X (List.mem_cons_of_mem _ hX))
      refine ⟨t', hv', ha', hseq', ?_⟩
      simp only [t₂, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, List.length_cons] at hs' ⊢
      nlinarith

/-- Cut all `F ∈ Fs` out of `Γ ⟹ Fs ++ Δ` against derivations `F :: Γ ⟹ Δ` of size `≤ U`. -/
theorem tree1LK_cutMany_left {n : Nat} {U : Nat} :
    ∀ (Fs Γ Δ : List (BDKLKForm n)) (t₁ : TreeBDKLK n),
      t₁.isValid = true → t₁.allForm BDKLKForm.isDepth1 = true →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      (∀ F ∈ Fs, F.isDepth1 = true) →
      t₁.sequent = ⟨Γ, Fs ++ Δ⟩ →
      (∀ F ∈ Fs, ∃ u : TreeBDKLK n, u.isValid = true ∧ u.allForm BDKLKForm.isDepth1 = true ∧
        u.sequent = ⟨F :: Γ, Δ⟩ ∧ u.size ≤ U) →
      ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
        t'.sequent = ⟨Γ, Δ⟩ ∧
        t'.size ≤ t₁.size + Fs.length * (U + (Γ.map BDKLKForm.size).sum +
          (Fs.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by
  intro Fs; induction Fs with
  | nil => intro Γ Δ t₁ hv ha _ _ _ hseq _; exact ⟨t₁, hv, ha, hseq, by omega⟩
  | cons F Fs ih =>
      intro Γ Δ t₁ hv ha hΓ hΔ hFs hseq hU
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := hU F List.mem_cons_self
      let t₂ := TreeBDKLK.cut t₁ u F ⟨Γ, Fs ++ Δ⟩
      have hv₂ : t₂.isValid = true :=
        TreeBDKLK.isValid_cut hv hvu (by rw [hseq]; intro _ h; exact h)
          (by rw [hseq]; intro _ h; exact h) (by rw [hsequ]; intro _ h; exact h)
          (by rw [hsequ]; intro Y hY; exact List.mem_append_right _ hY)
      have ha₂ : t₂.allForm BDKLKForm.isDepth1 = true := by
        simp only [t₂, TreeBDKLK.allForm, ha, hau, BDKSeq.allForm, List.all_append, hΓ, hΔ,
          Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; exact hFs X (List.mem_cons_of_mem _ hX)
      obtain ⟨t', hv', ha', hseq', hs'⟩ :=
        ih Γ Δ t₂ hv₂ ha₂ hΓ hΔ (fun X hX => hFs X (List.mem_cons_of_mem _ hX)) rfl
          (fun X hX => hU X (List.mem_cons_of_mem _ hX))
      refine ⟨t', hv', ha', hseq', ?_⟩
      simp only [t₂, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, List.length_cons] at hs' ⊢
      nlinarith

/-- Cut all `D ∈ Ds` out of `Ds ++ Γ ⟹ Δ` against derivations `Γ ⟹ D :: Δ` of size `≤ U`. -/
theorem tree1LK_cutMany_right {n : Nat} {U : Nat} :
    ∀ (Ds Γ Δ : List (BDKLKForm n)) (t₂ : TreeBDKLK n),
      t₂.isValid = true → t₂.allForm BDKLKForm.isDepth1 = true →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      (∀ D ∈ Ds, D.isDepth1 = true) →
      t₂.sequent = ⟨Ds ++ Γ, Δ⟩ →
      (∀ D ∈ Ds, ∃ u : TreeBDKLK n, u.isValid = true ∧ u.allForm BDKLKForm.isDepth1 = true ∧
        u.sequent = ⟨Γ, D :: Δ⟩ ∧ u.size ≤ U) →
      ∃ t' : TreeBDKLK n, t'.isValid = true ∧ t'.allForm BDKLKForm.isDepth1 = true ∧
        t'.sequent = ⟨Γ, Δ⟩ ∧
        t'.size ≤ t₂.size + Ds.length * (U + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by
  intro Ds; induction Ds with
  | nil => intro Γ Δ t₂ hv ha _ _ _ hseq _; exact ⟨t₂, hv, ha, hseq, by omega⟩
  | cons D Ds ih =>
      intro Γ Δ t₂ hv ha hΓ hΔ hDs hseq hU
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := hU D List.mem_cons_self
      let t₁ := TreeBDKLK.cut u t₂ D ⟨Ds ++ Γ, Δ⟩
      have hv₁ : t₁.isValid = true :=
        TreeBDKLK.isValid_cut hvu hv (by rw [hsequ]; intro X hX; exact List.mem_append_right _ hX)
          (by rw [hsequ]; intro _ h; exact h) (by rw [hseq]; intro _ h; exact h)
          (by rw [hseq]; intro _ h; exact h)
      have ha₁ : t₁.allForm BDKLKForm.isDepth1 = true := by
        simp only [t₁, TreeBDKLK.allForm, ha, hau, BDKSeq.allForm, List.all_append, hΓ, hΔ,
          Bool.true_and, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      obtain ⟨t', hv', ha', hseq', hs'⟩ :=
        ih Γ Δ t₁ hv₁ ha₁ hΓ hΔ (fun X hX => hDs X (List.mem_cons_of_mem _ hX)) rfl
          (fun X hX => hU X (List.mem_cons_of_mem _ hX))
      refine ⟨t', hv', ha', hseq', ?_⟩
      simp only [t₁, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, List.length_cons] at hs' ⊢
      nlinarith

private theorem ceilLog2_one : ceilLog2 1 = 0 := by rw [ceilLog2]

private theorem ceilLog2_half_step {a b : Nat} (ha : 1 ≤ a) (hab : 2 * a ≤ b) :
    ceilLog2 a + 1 ≤ ceilLog2 b := by
  have heq : 2 * a = (2 * a - 2) + 2 := by omega
  have hhalf : ((2 * a - 2) + 3) / 2 = a := by omega
  have h2a : ceilLog2 (2 * a) = 1 + ceilLog2 a := by rw [heq, ceilLog2, hhalf]
  have hm := ceilLog2_mono (2 * a) b hab
  omega

private theorem dec_align_size {u w al as_ sa sb : Nat}
    (h : w ≤ u + (as_ + sa + sb + 2) + 4 * al * (2 * al + as_ + sa + sb + 4)) :
    w ≤ u + (as_ + (sa + sb + 1) + 2) + 4 * al * (2 * al + as_ + (sa + sb + 1) + 4) := by
  have hm := Nat.mul_le_mul_left (4 * al) (show 2 * al + as_ + sa + sb + 4 ≤
    2 * al + as_ + (sa + sb + 1) + 4 by omega)
  omega

private theorem dec_local_arith {M u1 u2 w1 w2 al as_ bl bs ss : Nat}
    (h1 : w1 ≤ u1 + (as_ + ss + 2) + 4 * al * (2 * al + as_ + ss + 4))
    (h2 : w2 ≤ u2 + (bs + ss + 2) + 4 * bl * (2 * bl + bs + ss + 4))
    (hal : al ≤ M) (hbl : bl ≤ M) (has : as_ ≤ 2 * M ^ 2) (hbs : bs ≤ 2 * M ^ 2)
    (hss : ss ≤ 2 * M ^ 2) :
    w1 + w2 + ss ≤ u1 + u2 + 80 * (M + 2) ^ 4 := by
  have h1a : 2 * al + as_ + ss + 4 ≤ 4 * (M + 2) ^ 2 := by nlinarith
  have h2a : 2 * bl + bs + ss + 4 ≤ 4 * (M + 2) ^ 2 := by nlinarith
  have hp1 : 4 * al * (2 * al + as_ + ss + 4) ≤ 16 * (M + 2) ^ 3 := by
    calc 4 * al * (2 * al + as_ + ss + 4)
        ≤ 4 * (M + 2) * (4 * (M + 2) ^ 2) := Nat.mul_le_mul (by omega) h1a
      _ = 16 * (M + 2) ^ 3 := by ring
  have hp2 : 4 * bl * (2 * bl + bs + ss + 4) ≤ 16 * (M + 2) ^ 3 := by
    calc 4 * bl * (2 * bl + bs + ss + 4)
        ≤ 4 * (M + 2) * (4 * (M + 2) ^ 2) := Nat.mul_le_mul (by omega) h2a
      _ = 16 * (M + 2) ^ 3 := by ring
  have h3 : (as_ + ss + 2) + (bs + ss + 2) + ss + 32 * (M + 2) ^ 3 ≤ 80 * (M + 2) ^ 4 := by
    have h4 : (M + 2) ^ 3 ≤ (M + 2) ^ 4 := by
      calc (M + 2) ^ 3 = (M + 2) ^ 3 * 1 := (Nat.mul_one _).symm
        _ ≤ (M + 2) ^ 3 * (M + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (M + 2) ^ 4 := rfl
    have h2' : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by
      calc (M + 2) ^ 2 = (M + 2) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (M + 2) ^ 2 * (M + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (M + 2) ^ 3 := rfl
    have hM2 : M ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  omega

private theorem cut_branch_arith {M u al as_ fs ss B : Nat}
    (h1 : B ≤ 12 * M ^ 2) (hal : al ≤ M) (has : as_ ≤ 2 * M ^ 2)
    (hfs : fs ≤ 2 * M) (hss : ss ≤ 2 * M ^ 2) :
    (u + (as_ + fs + ss)) + al * (B + as_ + fs + ss) ≤ u + 24 * (M + 2) ^ 3 := by
  have hb : B + as_ + fs + ss ≤ 18 * (M + 2) ^ 2 := by nlinarith
  have hp : al * (B + as_ + fs + ss) ≤ 18 * (M + 2) ^ 3 := by
    calc al * (B + as_ + fs + ss)
        ≤ (M + 2) * (18 * (M + 2) ^ 2) := Nat.mul_le_mul (by omega) hb
      _ = 18 * (M + 2) ^ 3 := by ring
  have h2 : as_ + fs + ss ≤ 6 * (M + 2) ^ 3 := by
    have hM1 : M ≤ (M + 2) ^ 2 := by nlinarith
    have hM2 : M ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2' : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by
      calc (M + 2) ^ 2 = (M + 2) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ (M + 2) ^ 2 * (M + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (M + 2) ^ 3 := rfl
    omega
  omega

private theorem cut_merge_arith {M u1 u2 fl fs ss : Nat}
    (hfl : fl ≤ M) (hfs : fs ≤ 2 * M ^ 2) (hss : ss ≤ 2 * M ^ 2) :
    (u1 + (fs + ss)) + fl * ((u2 + 24 * (M + 2) ^ 3) + fs + ss) ≤
      u1 + M * u2 + 80 * (M + 2) ^ 4 := by
  have h1 : fl * ((u2 + 24 * (M + 2) ^ 3) + fs + ss) =
      fl * u2 + fl * (24 * (M + 2) ^ 3 + fs + ss) := by ring
  have h2 : fl * u2 ≤ M * u2 := Nat.mul_le_mul_right u2 hfl
  have hM2 : M ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h23 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := by
    calc (M + 2) ^ 2 = (M + 2) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ (M + 2) ^ 2 * (M + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (M + 2) ^ 3 := rfl
  have h34 : (M + 2) ^ 3 ≤ (M + 2) ^ 4 := by
    calc (M + 2) ^ 3 = (M + 2) ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ (M + 2) ^ 3 * (M + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = (M + 2) ^ 4 := rfl
  have h3 : 24 * (M + 2) ^ 3 + fs + ss ≤ 30 * (M + 2) ^ 3 := by omega
  have h4 : fl * (24 * (M + 2) ^ 3 + fs + ss) ≤ 30 * (M + 2) ^ 4 := by
    calc fl * (24 * (M + 2) ^ 3 + fs + ss)
        ≤ (M + 2) * (30 * (M + 2) ^ 3) := Nat.mul_le_mul (by omega) h3
      _ = 30 * (M + 2) ^ 4 := by ring
  omega

private theorem pow4_pos (M : Nat) : 1 ≤ 80 * (M + 2) ^ 4 := by
  have h : 1 ≤ (M + 2) ^ 4 := Nat.one_le_pow 4 (M + 2) (by omega)
  omega

private theorem pow4_ge_id (M : Nat) : M ≤ 80 * (M + 2) ^ 4 := by
  have h1 : M + 2 ≤ (M + 2) ^ 4 := by
    calc M + 2 = (M + 2) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (M + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

private theorem pow4_ge_sq {M d s : Nat} (hd : d ≤ 2 * s ^ 2) (hs : s ≤ M) :
    d ≤ 80 * (M + 2) ^ 4 := by
  have h1 : s ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : (M + 2) ^ 2 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- **Theorem 3.10(a) (Buss–Das–Knop 2020): `Tree-LDT ≤_{qp} Tree-1-LK`.**
Via smaller-subtree balanced cut recursion, every valid `Tree-LDT` proof `t` with `t.size ≤ M`
compiles constructively to a valid `Tree-1-LK` proof of `dtSeqTo1LK t.sequent` of quasipolynomial
size `≤ t.nodes * (80 * (M + 2) ^ 4) ^ (ceilLog2 t.nodes + 1)`. -/
theorem treeLDT_to_tree1LK {n : Nat} (M : Nat) :
    ∀ (t : TreeLDT n), t.isValid = true → t.size ≤ M →
      ∃ u : TreeBDKLK n, u.isValid = true ∧ u.allForm BDKLKForm.isDepth1 = true ∧
        u.sequent = dtSeqTo1LK t.sequent ∧
        u.size ≤ t.nodes * (80 * (M + 2) ^ 4) ^ (ceilLog2 t.nodes + 1) := by
  set K := 80 * (M + 2) ^ 4
  have hK_pos : 1 ≤ K := pow4_pos M
  intro t; induction t with
  | axId p S =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hS := dtSeqTo1LK_size_le S
      refine ⟨.axId p (dtSeqTo1LK S), ?_, dtSeqTo1LK_isDepth1 S, rfl, ?_⟩
      · simp only [TreeBDKLK.isValid, dtSeqTo1LK, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.1, List.mem_singleton_self _⟩),
          decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.2, List.mem_singleton_self _⟩)⟩
      · simp only [TreeBDKLK.size, TreeLDT.nodes, TreeLDT.size, ceilLog2_one, Nat.zero_add,
          Nat.one_mul, Nat.pow_one] at hM ⊢
        exact pow4_ge_sq hS hM
  | axEM p S =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hS := dtSeqTo1LK_size_le S
      refine ⟨.axEM p (dtSeqTo1LK S), ?_, dtSeqTo1LK_isDepth1 S, rfl, ?_⟩
      · simp only [TreeBDKLK.isValid, dtSeqTo1LK, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.1, List.mem_singleton_self _⟩),
          decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom (negLit p), hv.2,
            List.mem_singleton_self _⟩)⟩
      · simp only [TreeBDKLK.size, TreeLDT.nodes, TreeLDT.size, ceilLog2_one, Nat.zero_add,
          Nat.one_mul, Nat.pow_one] at hM ⊢
        exact pow4_ge_sq hS hM
  | axContra p S =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hS := dtSeqTo1LK_size_le S
      refine ⟨.axContra p (dtSeqTo1LK S), ?_, dtSeqTo1LK_isDepth1 S, rfl, ?_⟩
      · simp only [TreeBDKLK.isValid, dtSeqTo1LK, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.1, List.mem_singleton_self _⟩),
          decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom (negLit p), hv.2,
            List.mem_singleton_self _⟩)⟩
      · simp only [TreeBDKLK.size, TreeLDT.nodes, TreeLDT.size, ceilLog2_one, Nat.zero_add,
          Nat.one_mul, Nat.pow_one] at hM ⊢
        exact pow4_ge_sq hS hM
  | axFalse S =>
      intro hv hM
      simp only [TreeLDT.isValid, decide_eq_true_eq] at hv
      have hS := dtSeqTo1LK_size_le S
      refine ⟨.axFalse (dtSeqTo1LK S), ?_, dtSeqTo1LK_isDepth1 S, rfl, ?_⟩
      · simp only [TreeBDKLK.isValid, dtSeqTo1LK]
        exact decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.const false, hv,
          List.mem_singleton_self _⟩)
      · simp only [TreeBDKLK.size, TreeLDT.nodes, TreeLDT.size, ceilLog2_one, Nat.zero_add,
          Nat.one_mul, Nat.pow_one] at hM ⊢
        exact pow4_ge_sq hS hM
  | axTrue S =>
      intro hv hM
      simp only [TreeLDT.isValid, decide_eq_true_eq] at hv
      have hS := dtSeqTo1LK_size_le S
      refine ⟨.axTrue (dtSeqTo1LK S), ?_, dtSeqTo1LK_isDepth1 S, rfl, ?_⟩
      · simp only [TreeBDKLK.isValid, dtSeqTo1LK]
        exact decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.const true, hv,
          List.mem_singleton_self _⟩)
      · simp only [TreeBDKLK.size, TreeLDT.nodes, TreeLDT.size, ceilLog2_one, Nat.zero_add,
          Nat.one_mul, Nat.pow_one] at hM ⊢
        exact pow4_ge_sq hS hM
  | struct t S ih =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeLDT.size] at hM
      obtain ⟨u, hvu, hau, hsequ, hszu⟩ := ih hv.1.1 (by omega)
      refine ⟨.struct u (dtSeqTo1LK S), ?_, by simp [TreeBDKLK.allForm, hau, dtSeqTo1LK_isDepth1],
        rfl, ?_⟩
      · apply TreeBDKLK.isValid_struct hvu
        · rw [hsequ]; intro D hD; obtain ⟨A, hA, hDA⟩ := List.mem_flatMap.mp hD
          exact List.mem_flatMap.mpr ⟨A, hv.1.2 A hA, hDA⟩
        · rw [hsequ]; intro C hC; obtain ⟨A, hA, hCA⟩ := List.mem_flatMap.mp hC
          exact List.mem_flatMap.mpr ⟨A, hv.2 A hA, hCA⟩
      · have hS := dtSeqTo1LK_size_le S
        have hlog : ceilLog2 t.nodes ≤ ceilLog2 (t.nodes + 1) :=
          ceilLog2_mono t.nodes (t.nodes + 1) (Nat.le_succ _)
        have hpow : K ^ (ceilLog2 t.nodes + 1) ≤ K ^ (ceilLog2 (t.nodes + 1) + 1) :=
          Nat.pow_le_pow_right hK_pos (by omega)
        have hK1 : K ≤ K ^ (ceilLog2 (t.nodes + 1) + 1) := by
          calc K = K ^ 1 := (Nat.pow_one K).symm
            _ ≤ K ^ (ceilLog2 (t.nodes + 1) + 1) := Nat.pow_le_pow_right hK_pos (by omega)
        have hSK : (dtSeqTo1LK S).size BDKLKForm.size ≤ K := pow4_ge_sq hS (by omega)
        have hmul := Nat.mul_le_mul_left t.nodes hpow
        simp only [TreeBDKLK.size, TreeLDT.nodes]
        calc u.size + (dtSeqTo1LK S).size BDKLKForm.size
            ≤ t.nodes * K ^ (ceilLog2 (t.nodes + 1) + 1) + K ^ (ceilLog2 (t.nodes + 1) + 1) := by
              omega
          _ = (t.nodes + 1) * K ^ (ceilLog2 (t.nodes + 1) + 1) := by ring
  | decL t₁ t₂ A B p S ih₁ ih₂ =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq,
        listSubBool_eq_true_iff] at hv
      simp only [TreeLDT.size] at hM
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1 (by omega)
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2 (by omega)
      let Sstar := dtSeqTo1LK S
      have hSd1 : Sstar.ant.all BDKLKForm.isDepth1 = true ∧
          Sstar.suc.all BDKLKForm.isDepth1 = true := by
        simpa [Sstar, BDKSeq.allForm] using dtSeqTo1LK_isDepth1 S
      have hA_d1 : (dtCls A).all BDKLKForm.isDepth1 = true :=
        List.all_eq_true.mpr (fun D hD => by simp [BDKLKForm.isDepth1, dtCls_isClause A D hD])
      have hB_d1 : (dtCls B).all BDKLKForm.isDepth1 = true :=
        List.all_eq_true.mpr (fun D hD => by simp [BDKLKForm.isDepth1, dtCls_isClause B D hD])
      have hp_d1 : (BDKLKForm.atom p).isDepth1 = true := rfl
      -- Prepare u₁' : dtCls A ++ Sstar.ant ⟹ .atom p :: Sstar.suc
      let u₁' := TreeBDKLK.struct u₁ ⟨dtCls A ++ Sstar.ant, .atom p :: Sstar.suc⟩
      have hvu₁' : u₁'.isValid = true := TreeBDKLK.isValid_struct hvu₁
        (by rw [hsequ₁]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
            rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with rfl | hXa
            · exact List.mem_append_left _ hDX
            · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩))
        (by rw [hsequ₁]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
            rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
            · obtain rfl := List.mem_singleton.mp hCY; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩))
      have hau₁' : u₁'.allForm BDKLKForm.isDepth1 = true := by
        simp only [u₁', TreeBDKLK.allForm, hau₁, BDKSeq.allForm, List.all_cons, List.all_append,
          hA_d1, hSd1.1, hSd1.2, hp_d1, Bool.and_self]
      obtain ⟨w₁, hvw₁, haw₁, hseqw₁, hszw₁⟩ :=
        tree1LK_orL_map p (dtCls A) Sstar.ant (.atom p :: Sstar.suc) u₁' hvu₁' hau₁'
          (dtCls_isClause A) hSd1.1 (by simp only [List.all_cons, hp_d1, hSd1.2, Bool.and_self])
          rfl (Or.inl List.mem_cons_self)
      -- Prepare u₂' : dtCls B ++ (.atom p :: Sstar.ant) ⟹ Sstar.suc
      let u₂' := TreeBDKLK.struct u₂ ⟨dtCls B ++ (.atom p :: Sstar.ant), Sstar.suc⟩
      have hvu₂' : u₂'.isValid = true := TreeBDKLK.isValid_struct hvu₂
        (by rw [hsequ₂]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
            rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hX'
            · obtain rfl := List.mem_singleton.mp hDX
              exact List.mem_append_right _ List.mem_cons_self
            · rcases List.mem_cons.mp hX' with rfl | hXa
              · exact List.mem_append_left _ hDX
              · exact List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩)))
        (by rw [hsequ₂]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
            exact List.mem_flatMap.mpr ⟨Y, hv.2 Y hY, hCY⟩)
      have hau₂' : u₂'.allForm BDKLKForm.isDepth1 = true := by
        simp only [u₂', TreeBDKLK.allForm, hau₂, BDKSeq.allForm, List.all_cons, List.all_append,
          hB_d1, hSd1.1, hSd1.2, hp_d1, Bool.and_self]
      obtain ⟨w₂, hvw₂, haw₂, hseqw₂, hszw₂⟩ :=
        tree1LK_orL_map (negLit p) (dtCls B) (.atom p :: Sstar.ant) Sstar.suc u₂' hvu₂' hau₂'
          (dtCls_isClause B) (by simp only [List.all_cons, hp_d1, hSd1.1, Bool.and_self]) hSd1.2 rfl
          (Or.inr (by rw [negLit_negLit]; exact List.mem_cons_self))
      let wFin := TreeBDKLK.cut w₁ w₂ (.atom p) Sstar
      refine ⟨wFin, ?_, by simp [wFin, Sstar, TreeBDKLK.allForm, haw₁, haw₂, dtSeqTo1LK_isDepth1],
        rfl, ?_⟩
      · apply TreeBDKLK.isValid_cut hvw₁ hvw₂
        · rw [hseqw₁]; intro D hD
          rcases List.mem_append.mp hD with h1 | h2
          · exact List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1.2, List.mem_append_left _ h1⟩
          · exact h2
        · rw [hseqw₁]; intro _ hY; exact hY
        · rw [hseqw₂]; intro D hD
          rcases List.mem_append.mp hD with h1 | h2
          · exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1.2, List.mem_append_right _ h1⟩)
          · exact h2
        · rw [hseqw₂]; intro _ hY; exact hY
      · have hABsz : A.size + B.size + 1 ≤ S.size DTForm.size :=
          mem_size_le_seq DTForm.size (Or.inl hv.1.1.1.1.2)
        have hSsz := dtSeqTo1LK_size_le S
        have hAl := (dtCls_bounds A).1; have hAs := dtCls_sum_le A
        have hBl := (dtCls_bounds B).1; have hBs := dtCls_sum_le B
        have hN : (TreeLDT.decL t₁ t₂ A B p S).nodes = t₁.nodes + t₂.nodes + 1 := rfl
        have hlog1 : ceilLog2 t₁.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
          ceilLog2_mono t₁.nodes _ (by omega)
        have hlog2 : ceilLog2 t₂.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
          ceilLog2_mono t₂.nodes _ (by omega)
        have hp1 : K ^ (ceilLog2 t₁.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
          Nat.pow_le_pow_right hK_pos (by omega)
        have hp2 : K ^ (ceilLog2 t₂.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
          Nat.pow_le_pow_right hK_pos (by omega)
        have hK1 : K ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
          calc K = K ^ 1 := (Nat.pow_one K).symm
            _ ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := Nat.pow_le_pow_right hK_pos (by omega)
        have hm1 := Nat.mul_le_mul_left t₁.nodes hp1
        have hm2 := Nat.mul_le_mul_left t₂.nodes hp2
        have hloc : wFin.size ≤ u₁.size + u₂.size + K := by
          have hAM : A.size ≤ M := by omega
          have hBM : B.size ≤ M := by omega
          have hSM : S.size DTForm.size ≤ M := by omega
          have hw1 : w₁.size ≤ u₁.size + (((dtCls A).map BDKLKForm.size).sum +
              (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtCls A).length *
              (2 * (dtCls A).length + ((dtCls A).map BDKLKForm.size).sum +
                (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
            simp only [u₁', Sstar, TreeBDKLK.size, BDKSeq.size, List.map_cons,
              List.map_append, List.sum_cons, List.sum_append, BDKLKForm.size] at hszw₁ ⊢
            exact dec_align_size (by
              have hm := Nat.mul_le_mul_left (4 * (dtCls A).length) (show
                2 * (dtCls A).length + ((dtCls A).map BDKLKForm.size).sum +
                  ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                  (1 + ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum) + 3 ≤
                2 * (dtCls A).length + ((dtCls A).map BDKLKForm.size).sum +
                  ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                  ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 4 by omega)
              omega)
          have hw2 : w₂.size ≤ u₂.size + (((dtCls B).map BDKLKForm.size).sum +
              (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtCls B).length *
              (2 * (dtCls B).length + ((dtCls B).map BDKLKForm.size).sum +
                (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
            simp only [u₂', Sstar, TreeBDKLK.size, BDKSeq.size, List.map_cons,
              List.map_append, List.sum_cons, List.sum_append, BDKLKForm.size] at hszw₂ ⊢
            have hm := Nat.mul_le_mul_left (4 * (dtCls B).length) (show
              2 * (dtCls B).length + ((dtCls B).map BDKLKForm.size).sum +
                (1 + ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum) +
                ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 3 ≤
              2 * (dtCls B).length + ((dtCls B).map BDKLKForm.size).sum +
                (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                  ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
            omega
          simpa only [wFin, Sstar, TreeBDKLK.size] using dec_local_arith hw1 hw2
            (by omega) (by omega)
            (Nat.le_trans hAs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAM 2)))
            (Nat.le_trans hBs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hBM 2)))
            (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
        rw [hN]
        calc wFin.size ≤ u₁.size + u₂.size + K := hloc
          _ ≤ t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
              t₂.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
              K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by omega
          _ = (t₁.nodes + t₂.nodes + 1) * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by ring
  | decR t₁ t₂ A B p S ih₁ ih₂ =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, decide_eq_true_eq,
        listSubBool_eq_true_iff] at hv
      simp only [TreeLDT.size] at hM
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1.1 (by omega)
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.1.2 (by omega)
      let Sstar := dtSeqTo1LK S
      have hSd1 : Sstar.ant.all BDKLKForm.isDepth1 = true ∧
          Sstar.suc.all BDKLKForm.isDepth1 = true := by
        simpa [Sstar, BDKSeq.allForm] using dtSeqTo1LK_isDepth1 S
      have hA_d1 : (dtTms A).all BDKLKForm.isDepth1 = true :=
        List.all_eq_true.mpr (fun C hC => by simp [BDKLKForm.isDepth1, dtTms_isTerm A C hC])
      have hB_d1 : (dtTms B).all BDKLKForm.isDepth1 = true :=
        List.all_eq_true.mpr (fun C hC => by simp [BDKLKForm.isDepth1, dtTms_isTerm B C hC])
      have hp_d1 : (BDKLKForm.atom p).isDepth1 = true := rfl
      let u₁' := TreeBDKLK.struct u₁ ⟨Sstar.ant, dtTms A ++ (.atom p :: Sstar.suc)⟩
      have hvu₁' : u₁'.isValid = true := TreeBDKLK.isValid_struct hvu₁
        (by rw [hsequ₁]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
            exact List.mem_flatMap.mpr ⟨X, hv.1.1.1.2 X hX, hDX⟩)
        (by rw [hsequ₁]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
            rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hY'
            · exact List.mem_append_left _ hCY
            · rcases List.mem_cons.mp hY' with rfl | hYs
              · obtain rfl := List.mem_singleton.mp hCY
                exact List.mem_append_right _ List.mem_cons_self
              · exact List.mem_append_right _
                  (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩)))
      have hau₁' : u₁'.allForm BDKLKForm.isDepth1 = true := by
        simp only [u₁', TreeBDKLK.allForm, hau₁, BDKSeq.allForm, List.all_cons, List.all_append,
          hA_d1, hSd1.1, hSd1.2, hp_d1, Bool.and_self]
      obtain ⟨w₁, hvw₁, haw₁, hseqw₁, hszw₁⟩ :=
        tree1LK_andR_map (negLit p) (dtTms A) Sstar.ant (.atom p :: Sstar.suc) u₁' hvu₁' hau₁'
          (dtTms_isTerm A) hSd1.1 (by simp only [List.all_cons, hp_d1, hSd1.2, Bool.and_self]) rfl
          (Or.inr (by rw [negLit_negLit]; exact List.mem_cons_self))
      let u₂' := TreeBDKLK.struct u₂ ⟨.atom p :: Sstar.ant, dtTms B ++ Sstar.suc⟩
      have hvu₂' : u₂'.isValid = true := TreeBDKLK.isValid_struct hvu₂
        (by rw [hsequ₂]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
            rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
            · obtain rfl := List.mem_singleton.mp hDX; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩))
        (by rw [hsequ₂]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
            rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hYs
            · exact List.mem_append_left _ hCY
            · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩))
      have hau₂' : u₂'.allForm BDKLKForm.isDepth1 = true := by
        simp only [u₂', TreeBDKLK.allForm, hau₂, BDKSeq.allForm, List.all_cons, List.all_append,
          hB_d1, hSd1.1, hSd1.2, hp_d1, Bool.and_self]
      obtain ⟨w₂, hvw₂, haw₂, hseqw₂, hszw₂⟩ :=
        tree1LK_andR_map p (dtTms B) (.atom p :: Sstar.ant) Sstar.suc u₂' hvu₂' hau₂'
          (dtTms_isTerm B) (by simp only [List.all_cons, hp_d1, hSd1.1, Bool.and_self]) hSd1.2 rfl
          (Or.inl List.mem_cons_self)
      let wFin := TreeBDKLK.cut w₁ w₂ (.atom p) Sstar
      refine ⟨wFin, ?_, by simp [wFin, Sstar, TreeBDKLK.allForm, haw₁, haw₂, dtSeqTo1LK_isDepth1],
        rfl, ?_⟩
      · apply TreeBDKLK.isValid_cut hvw₁ hvw₂
        · rw [hseqw₁]; intro _ hX; exact hX
        · rw [hseqw₁]; intro C hC
          rcases List.mem_append.mp hC with h1 | h2
          · exact List.mem_cons_of_mem _
              (List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1.2, List.mem_append_left _ h1⟩)
          · exact h2
        · rw [hseqw₂]; intro _ hX; exact hX
        · rw [hseqw₂]; intro C hC
          rcases List.mem_append.mp hC with h1 | h2
          · exact List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1.2, List.mem_append_right _ h1⟩
          · exact h2
      · have hABsz : A.size + B.size + 1 ≤ S.size DTForm.size :=
          mem_size_le_seq DTForm.size (Or.inr hv.1.1.1.1.2)
        have hSsz := dtSeqTo1LK_size_le S
        have hAl := (dtTms_bounds A).1; have hAs := dtTms_sum_le A
        have hBl := (dtTms_bounds B).1; have hBs := dtTms_sum_le B
        have hN : (TreeLDT.decR t₁ t₂ A B p S).nodes = t₁.nodes + t₂.nodes + 1 := rfl
        have hlog1 : ceilLog2 t₁.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
          ceilLog2_mono t₁.nodes _ (by omega)
        have hlog2 : ceilLog2 t₂.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
          ceilLog2_mono t₂.nodes _ (by omega)
        have hp1 : K ^ (ceilLog2 t₁.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
          Nat.pow_le_pow_right hK_pos (by omega)
        have hp2 : K ^ (ceilLog2 t₂.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
          Nat.pow_le_pow_right hK_pos (by omega)
        have hK1 : K ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
          calc K = K ^ 1 := (Nat.pow_one K).symm
            _ ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := Nat.pow_le_pow_right hK_pos (by omega)
        have hm1 := Nat.mul_le_mul_left t₁.nodes hp1
        have hm2 := Nat.mul_le_mul_left t₂.nodes hp2
        have hloc : wFin.size ≤ u₁.size + u₂.size + K := by
          have hAM : A.size ≤ M := by omega
          have hBM : B.size ≤ M := by omega
          have hSM : S.size DTForm.size ≤ M := by omega
          have hw1 : w₁.size ≤ u₁.size + (((dtTms A).map BDKLKForm.size).sum +
              (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtTms A).length *
              (2 * (dtTms A).length + ((dtTms A).map BDKLKForm.size).sum +
                (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
            simp only [u₁', Sstar, TreeBDKLK.size, BDKSeq.size, List.map_cons,
              List.map_append, List.sum_cons, List.sum_append, BDKLKForm.size] at hszw₁ ⊢
            have hm := Nat.mul_le_mul_left (4 * (dtTms A).length) (show
              2 * (dtTms A).length + ((dtTms A).map BDKLKForm.size).sum +
                ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                (1 + ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum) + 3 ≤
              2 * (dtTms A).length + ((dtTms A).map BDKLKForm.size).sum +
                (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                  ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
            omega
          have hw2 : w₂.size ≤ u₂.size + (((dtTms B).map BDKLKForm.size).sum +
              (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtTms B).length *
              (2 * (dtTms B).length + ((dtTms B).map BDKLKForm.size).sum +
                (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
            simp only [u₂', Sstar, TreeBDKLK.size, BDKSeq.size, List.map_cons,
              List.map_append, List.sum_cons, List.sum_append, BDKLKForm.size] at hszw₂ ⊢
            have hm := Nat.mul_le_mul_left (4 * (dtTms B).length) (show
              2 * (dtTms B).length + ((dtTms B).map BDKLKForm.size).sum +
                (1 + ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum) +
                ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 3 ≤
              2 * (dtTms B).length + ((dtTms B).map BDKLKForm.size).sum +
                (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                  ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
            omega
          simpa only [wFin, Sstar, TreeBDKLK.size] using dec_local_arith hw1 hw2
            (by omega) (by omega)
            (Nat.le_trans hAs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAM 2)))
            (Nat.le_trans hBs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hBM 2)))
            (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
        rw [hN]
        calc wFin.size ≤ u₁.size + u₂.size + K := hloc
          _ ≤ t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
              t₂.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
              K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by omega
          _ = (t₁.nodes + t₂.nodes + 1) * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by ring
  | cut t₁ t₂ A S ih₁ ih₂ =>
      intro hv hM
      simp only [TreeLDT.isValid, Bool.and_eq_true, listSubBool_eq_true_iff] at hv
      simp only [TreeLDT.size] at hM
      obtain ⟨u₁, hvu₁, hau₁, hsequ₁, hszu₁⟩ := ih₁ hv.1.1.1.1.1 (by omega)
      obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ := ih₂ hv.1.1.1.1.2 (by omega)
      let Sstar := dtSeqTo1LK S
      have hSd1 : Sstar.ant.all BDKLKForm.isDepth1 = true ∧
          Sstar.suc.all BDKLKForm.isDepth1 = true := by
        simpa [Sstar, BDKSeq.allForm] using dtSeqTo1LK_isDepth1 S
      have hSsz := dtSeqTo1LK_size_le S
      have hN : (TreeLDT.cut t₁ t₂ A S).nodes = t₁.nodes + t₂.nodes + 1 := rfl
      have hnodes1 : 1 ≤ t₁.nodes := by cases t₁ <;> simp [TreeLDT.nodes]
      have hnodes2 : 1 ≤ t₂.nodes := by cases t₂ <;> simp [TreeLDT.nodes]
      have hK1 : K ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
        calc K = K ^ 1 := (Nat.pow_one K).symm
          _ ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := Nat.pow_le_pow_right hK_pos (by omega)
      have hseq_le_sz : ∀ u : TreeLDT n, u.sequent.size DTForm.size ≤ u.size := by
        intro u; cases u <;> simp only [TreeLDT.size, TreeLDT.sequent] <;> omega
      by_cases hA1 : A ∈ t₁.sequent.suc
      · have hAsz_le : A.size ≤ M := by
          have h1 := mem_size_le_seq DTForm.size (Or.inr hA1)
          have h2 := hseq_le_sz t₁; omega
        have hAcls_d1 : ∀ D ∈ dtCls A, D.isDepth1 = true :=
          fun D hD => by simp [BDKLKForm.isDepth1, dtCls_isClause A D hD]
        have hAtms_d1 : ∀ F ∈ dtTms A, F.isDepth1 = true :=
          fun F hF => by simp [BDKLKForm.isDepth1, dtTms_isTerm A F hF]
        have hClsl := (dtCls_bounds A).1; have hClss := dtCls_sum_le A
        have hTmsl := (dtTms_bounds A).1; have hTmss := dtTms_sum_le A
        by_cases hle : t₂.nodes ≤ t₁.nodes
        · let u₁' := TreeBDKLK.struct u₁ ⟨Sstar.ant, dtTms A ++ Sstar.suc⟩
          have hvu₁' : u₁'.isValid = true := TreeBDKLK.isValid_struct hvu₁
            (by rw [hsequ₁]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                exact List.mem_flatMap.mpr ⟨X, hv.1.1.1.2 X hX, hDX⟩)
            (by rw [hsequ₁]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                · exact List.mem_append_left _ hCY
                · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩))
          have hau₁' : u₁'.allForm BDKLKForm.isDepth1 = true := by
            simp only [u₁', TreeBDKLK.allForm, hau₁, BDKSeq.allForm, List.all_append,
              hSd1.1, hSd1.2, List.all_eq_true.mpr hAtms_d1, Bool.and_self]
          have hU : ∀ F ∈ dtTms A, ∃ w : TreeBDKLK n, w.isValid = true ∧
              w.allForm BDKLKForm.isDepth1 = true ∧ w.sequent = ⟨F :: Sstar.ant, Sstar.suc⟩ ∧
              w.size ≤ u₂.size + 24 * (M + 2) ^ 3 := by
            intro F hF
            have hFd1 := hAtms_d1 F hF
            have hFsz := (dtTms_bounds A).2 F hF
            let u₂F := TreeBDKLK.struct u₂ ⟨dtCls A ++ (F :: Sstar.ant), Sstar.suc⟩
            have hvu₂F : u₂F.isValid = true := TreeBDKLK.isValid_struct hvu₂
              (by rw [hsequ₂]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                  rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
                  · exact List.mem_append_left _ hDX
                  · exact List.mem_append_right _
                      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩)))
              (by rw [hsequ₂]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                  exact List.mem_flatMap.mpr ⟨Y, hv.2 Y hY, hCY⟩)
            have hau₂F : u₂F.allForm BDKLKForm.isDepth1 = true := by
              simp only [u₂F, TreeBDKLK.allForm, hau₂, BDKSeq.allForm, List.all_cons,
                List.all_append, hSd1.1, hSd1.2, hFd1, List.all_eq_true.mpr hAcls_d1,
                Bool.and_self]
            obtain ⟨w, hvw, haw, hseqw, hszw⟩ :=
              tree1LK_cutList_left (F := F) (B := 12 * A.size ^ 2) (dtCls A) (F :: Sstar.ant)
                Sstar.suc u₂F hvu₂F hau₂F (by simp only [List.all_cons, hFd1, hSd1.1, Bool.and_self])
                hSd1.2 hAcls_d1 List.mem_cons_self rfl
                (fun D hD => by
                  obtain ⟨g, hvg, _, hag, hseqg, hszg⟩ := prop3_6_tms_to_cls A F D hF hD
                  exact ⟨g, hvg, hag, hseqg, hszg⟩)
            refine ⟨w, hvw, haw, hseqw, ?_⟩
            have hSM : S.size DTForm.size ≤ M := by omega
            have h1 := cut_branch_arith (M := M) (u := u₂.size)
              (al := (dtCls A).length) (as_ := ((dtCls A).map BDKLKForm.size).sum)
              (fs := F.size) (ss := (dtSeqTo1LK S).size BDKLKForm.size) (B := 12 * A.size ^ 2)
              (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hAsz_le 2)) (by omega)
              (Nat.le_trans hClss (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAsz_le 2)))
              (by omega) (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
            simp only [u₂F, Sstar, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append,
              List.sum_cons, List.sum_append] at hszw h1 ⊢
            calc w.size ≤ _ := hszw
              _ = _ := by ring
              _ ≤ _ := h1
          obtain ⟨wFin, hvw, haw, hseqw, hszw⟩ :=
            tree1LK_cutMany_left (U := u₂.size + 24 * (M + 2) ^ 3) (dtTms A) Sstar.ant Sstar.suc
              u₁' hvu₁' hau₁' hSd1.1 hSd1.2 hAtms_d1 rfl hU
          refine ⟨wFin, hvw, haw, hseqw, ?_⟩
          have hlog1 : ceilLog2 t₁.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            ceilLog2_mono t₁.nodes _ (by omega)
          have hlog2 : ceilLog2 t₂.nodes + 1 ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            ceilLog2_half_step hnodes2 (by omega)
          have hp1 : K ^ (ceilLog2 t₁.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
            Nat.pow_le_pow_right hK_pos (by omega)
          have hp2 : K ^ (ceilLog2 t₂.nodes + 1) ≤ K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            Nat.pow_le_pow_right hK_pos hlog2
          have hm1 := Nat.mul_le_mul_left t₁.nodes hp1
          have hm2 := Nat.mul_le_mul_left t₂.nodes hp2
          have hMK : M * (t₂.nodes * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) ≤
              t₂.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
            have hMleK : M ≤ K := pow4_ge_id M
            calc M * (t₂.nodes * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1))
                = t₂.nodes * (M * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) := by ring
              _ ≤ t₂.nodes * (K * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMleK)
              _ = t₂.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
                  rw [Nat.pow_succ, Nat.mul_comm K]
          have hloc : wFin.size ≤ u₁.size + M * u₂.size + K := by
            have hSM : S.size DTForm.size ≤ M := by omega
            have h1 := cut_merge_arith (M := M) (u1 := u₁.size) (u2 := u₂.size)
              (fl := (dtTms A).length) (fs := ((dtTms A).map BDKLKForm.size).sum)
              (ss := (dtSeqTo1LK S).size BDKLKForm.size) (by omega)
              (Nat.le_trans hTmss (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAsz_le 2)))
              (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
            simp only [u₁', Sstar, TreeBDKLK.size, BDKSeq.size, List.map_append, List.sum_append]
              at hszw h1 ⊢
            calc wFin.size ≤ _ := hszw
              _ = _ := by ring
              _ ≤ _ := h1
          have hMu2 : M * u₂.size ≤ M * (t₂.nodes * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) :=
            Nat.mul_le_mul_left M (Nat.le_trans hszu₂ hm2)
          rw [hN]
          calc wFin.size ≤ u₁.size + M * u₂.size + K := hloc
            _ ≤ t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
                t₂.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
                K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by omega
            _ = (t₁.nodes + t₂.nodes + 1) * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by ring
        · let u₂' := TreeBDKLK.struct u₂ ⟨dtCls A ++ Sstar.ant, Sstar.suc⟩
          have hvu₂' : u₂'.isValid = true := TreeBDKLK.isValid_struct hvu₂
            (by rw [hsequ₂]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
                · exact List.mem_append_left _ hDX
                · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩))
            (by rw [hsequ₂]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                exact List.mem_flatMap.mpr ⟨Y, hv.2 Y hY, hCY⟩)
          have hau₂' : u₂'.allForm BDKLKForm.isDepth1 = true := by
            simp only [u₂', TreeBDKLK.allForm, hau₂, BDKSeq.allForm, List.all_append,
              hSd1.1, hSd1.2, List.all_eq_true.mpr hAcls_d1, Bool.and_self]
          have hU : ∀ D ∈ dtCls A, ∃ w : TreeBDKLK n, w.isValid = true ∧
              w.allForm BDKLKForm.isDepth1 = true ∧ w.sequent = ⟨Sstar.ant, D :: Sstar.suc⟩ ∧
              w.size ≤ u₁.size + 24 * (M + 2) ^ 3 := by
            intro D hD
            have hDd1 := hAcls_d1 D hD
            have hDsz := (dtCls_bounds A).2 D hD
            let u₁D := TreeBDKLK.struct u₁ ⟨Sstar.ant, dtTms A ++ (D :: Sstar.suc)⟩
            have hvu₁D : u₁D.isValid = true := TreeBDKLK.isValid_struct hvu₁
              (by rw [hsequ₁]; intro X hX; obtain ⟨Y, hY, hXY⟩ := List.mem_flatMap.mp hX
                  exact List.mem_flatMap.mpr ⟨Y, hv.1.1.1.2 Y hY, hXY⟩)
              (by rw [hsequ₁]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                  rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                  · exact List.mem_append_left _ hCY
                  · exact List.mem_append_right _
                      (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩)))
            have hau₁D : u₁D.allForm BDKLKForm.isDepth1 = true := by
              simp only [u₁D, TreeBDKLK.allForm, hau₁, BDKSeq.allForm, List.all_cons,
                List.all_append, hSd1.1, hSd1.2, hDd1, List.all_eq_true.mpr hAtms_d1,
                Bool.and_self]
            obtain ⟨w, hvw, haw, hseqw, hszw⟩ :=
              tree1LK_cutList_right (D := D) (B := 12 * A.size ^ 2) (dtTms A) Sstar.ant
                (D :: Sstar.suc) u₁D hvu₁D hau₁D hSd1.1
                (by simp only [List.all_cons, hDd1, hSd1.2, Bool.and_self]) hAtms_d1
                List.mem_cons_self rfl
                (fun F hF => by
                  obtain ⟨g, hvg, _, hag, hseqg, hszg⟩ := prop3_6_tms_to_cls A F D hF hD
                  exact ⟨g, hvg, hag, hseqg, hszg⟩)
            refine ⟨w, hvw, haw, hseqw, ?_⟩
            have hSM : S.size DTForm.size ≤ M := by omega
            have h1 := cut_branch_arith (M := M) (u := u₁.size)
              (al := (dtTms A).length) (as_ := ((dtTms A).map BDKLKForm.size).sum)
              (fs := D.size) (ss := (dtSeqTo1LK S).size BDKLKForm.size) (B := 12 * A.size ^ 2)
              (Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left hAsz_le 2)) (by omega)
              (Nat.le_trans hTmss (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAsz_le 2)))
              (by omega) (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
            simp only [u₁D, Sstar, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_append,
              List.sum_cons, List.sum_append] at hszw h1 ⊢
            calc w.size ≤ _ := hszw
              _ = _ := by ring
              _ ≤ _ := h1
          obtain ⟨wFin, hvw, haw, hseqw, hszw⟩ :=
            tree1LK_cutMany_right (U := u₁.size + 24 * (M + 2) ^ 3) (dtCls A) Sstar.ant Sstar.suc
              u₂' hvu₂' hau₂' hSd1.1 hSd1.2 hAcls_d1 rfl hU
          refine ⟨wFin, hvw, haw, hseqw, ?_⟩
          have hlog1 : ceilLog2 t₁.nodes + 1 ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            ceilLog2_half_step hnodes1 (by omega)
          have hlog2 : ceilLog2 t₂.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            ceilLog2_mono t₂.nodes _ (by omega)
          have hp1 : K ^ (ceilLog2 t₁.nodes + 1) ≤ K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            Nat.pow_le_pow_right hK_pos hlog1
          have hp2 : K ^ (ceilLog2 t₂.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
            Nat.pow_le_pow_right hK_pos (by omega)
          have hm1 := Nat.mul_le_mul_left t₁.nodes hp1
          have hm2 := Nat.mul_le_mul_left t₂.nodes hp2
          have hMK : M * (t₁.nodes * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) ≤
              t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
            have hMleK : M ≤ K := pow4_ge_id M
            calc M * (t₁.nodes * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1))
                = t₁.nodes * (M * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) := by ring
              _ ≤ t₁.nodes * (K * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hMleK)
              _ = t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by
                  rw [Nat.pow_succ, Nat.mul_comm K]
          have hloc : wFin.size ≤ u₂.size + M * u₁.size + K := by
            have hSM : S.size DTForm.size ≤ M := by omega
            have h1 := cut_merge_arith (M := M) (u1 := u₂.size) (u2 := u₁.size)
              (fl := (dtCls A).length) (fs := ((dtCls A).map BDKLKForm.size).sum)
              (ss := (dtSeqTo1LK S).size BDKLKForm.size) (by omega)
              (Nat.le_trans hClss (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAsz_le 2)))
              (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
            simp only [u₂', Sstar, TreeBDKLK.size, BDKSeq.size, List.map_append, List.sum_append]
              at hszw h1 ⊢
            calc wFin.size ≤ _ := hszw
              _ = _ := by ring
              _ ≤ _ := h1
          have hMu1 : M * u₁.size ≤ M * (t₁.nodes * K ^ ceilLog2 (t₁.nodes + t₂.nodes + 1)) :=
            Nat.mul_le_mul_left M (Nat.le_trans hszu₁ hm1)
          rw [hN]
          calc wFin.size ≤ u₂.size + M * u₁.size + K := hloc
            _ ≤ t₂.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
                t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
                K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by omega
            _ = (t₁.nodes + t₂.nodes + 1) * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by ring
      · -- Vacuous cut: `A ∉ t₁.sequent.suc`, so `u₁` weakens directly to `dtSeqTo1LK S`.
        refine ⟨.struct u₁ Sstar, ?_,
          by simp [Sstar, TreeBDKLK.allForm, hau₁, dtSeqTo1LK_isDepth1], rfl, ?_⟩
        · apply TreeBDKLK.isValid_struct hvu₁
          · rw [hsequ₁]; intro D hD; obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
            exact List.mem_flatMap.mpr ⟨X, hv.1.1.1.2 X hX, hDX⟩
          · rw [hsequ₁]; intro C hC; obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
            rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
            · exact absurd hY hA1
            · exact List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩
        · have hlog1 : ceilLog2 t₁.nodes ≤ ceilLog2 (t₁.nodes + t₂.nodes + 1) :=
            ceilLog2_mono t₁.nodes _ (by omega)
          have hp1 : K ^ (ceilLog2 t₁.nodes + 1) ≤ K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
            Nat.pow_le_pow_right hK_pos (by omega)
          have hm1 := Nat.mul_le_mul_left t₁.nodes hp1
          have hSK : Sstar.size BDKLKForm.size ≤ K := pow4_ge_sq hSsz (by omega)
          have hle1 : t₁.nodes + 1 ≤ t₁.nodes + t₂.nodes + 1 := by omega
          simp only [TreeBDKLK.size, hN]
          calc u₁.size + Sstar.size BDKLKForm.size
              ≤ t₁.nodes * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) +
                K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by omega
            _ = (t₁.nodes + 1) * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) := by ring
            _ ≤ (t₁.nodes + t₂.nodes + 1) * K ^ (ceilLog2 (t₁.nodes + t₂.nodes + 1) + 1) :=
                Nat.mul_le_mul_right _ hle1

/-- DAG `LKBuf` version of `tree1LK_orL_map`: prepend `q ∨ ·` to every clause in `Ds` inside a
depth-1 DAG buffer without duplicating prior lines. -/
theorem lkBuf_orL_map {n : Nat} (q : Lit n) :
    ∀ (Ds Γ Δ : List (BDKLKForm n)) (b : LKBuf n BDKLKForm.isDepth1) (idx : Nat),
      (∀ D ∈ Ds, D.isClause = true) →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      b.seqAt idx = some ⟨Ds ++ Γ, Δ⟩ → (.atom q ∈ Δ ∨ .atom (negLit q) ∈ Γ) →
      ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idx' : Nat,
        (∀ i S, b.seqAt i = some S → b'.seqAt i = some S) ∧
        b'.seqAt idx' = some ⟨Ds.map (fun D => .or (.atom q) D) ++ Γ, Δ⟩ ∧
        b'.size ≤ b.size + 4 * Ds.length * (2 * Ds.length + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by
  intro Ds; induction Ds with
  | nil =>
      intro Γ Δ b idx _ _ _ hseq _
      exact ⟨b, idx, fun _ _ h => h, by simpa using hseq, by omega⟩
  | cons D Ds ih =>
      intro Γ Δ b idx hDs hΓ hΔ hseq hq
      have hDc : D.isClause = true := hDs D List.mem_cons_self
      have hDd1 : D.isDepth1 = true := by simp [BDKLKForm.isDepth1, hDc]
      have hΓ' : (D :: Γ).all BDKLKForm.isDepth1 = true := by
        simp only [List.all_cons, hDd1, hΓ, Bool.and_self]
      have hDsp : Ds.all BDKLKForm.isDepth1 = true :=
        List.all_eq_true.mpr (fun X hX => by
          simp [BDKLKForm.isDepth1, hDs X (List.mem_cons_of_mem _ hX)])
      have hq' : .atom q ∈ Δ ∨ .atom (negLit q) ∈ D :: Γ :=
        hq.imp id (List.mem_cons_of_mem D)
      let S₀ : BDKSeq (BDKLKForm n) := ⟨Ds ++ (D :: Γ), Δ⟩
      have hv0 : (BDKSepLKStep.struct idx S₀).isValid
          (b.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at hseq
        simp only [BDKSepLKStep.isValid, hseq]
        simp only [Bool.and_eq_true, listSubBool_eq_true_iff, S₀]
        exact ⟨fun X hX => by simp only [List.cons_append, List.mem_cons,
            List.mem_append] at hX ⊢; tauto, fun _ h => h⟩
      have hp0 : S₀.allForm BDKLKForm.isDepth1 = true := by
        simp only [S₀, BDKSeq.allForm, List.all_append, hDsp, hΓ', hΔ, Bool.and_self]
      let b₁ := b.push (.struct idx S₀) hv0 hp0
      have hseq₁ : b₁.seqAt b.steps.length = some S₀ := b.push_new _ hv0 hp0
      obtain ⟨b₂, idx₂, hpres₂, hseq₂, hsz₂⟩ :=
        ih (D :: Γ) Δ b₁ b.steps.length (fun X hX => hDs X (List.mem_cons_of_mem _ hX))
          hΓ' hΔ hseq₁ hq'
      let axStep : BDKSepLKStep n :=
        if _ : .atom q ∈ Δ then .axId q ⟨[.atom q], [.atom q]⟩
        else .axContra (negLit q) ⟨[.atom (negLit q), .atom q], []⟩
      have haxv : axStep.isValid (b₂.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [axStep]; split
        · simp [BDKSepLKStep.isValid]
        · simp [BDKSepLKStep.isValid, negLit_negLit]
      have haxp : axStep.sequent.allForm BDKLKForm.isDepth1 = true := by
        dsimp only [axStep]; split <;> simp [BDKSepLKStep.sequent, BDKSeq.allForm,
          BDKLKForm.isDepth1, BDKLKForm.isClause]
      let b₃ := b₂.push axStep haxv haxp
      have hseq₃_ax : b₃.seqAt b₂.steps.length = some axStep.sequent := b₂.push_new _ haxv haxp
      have hseq₃_2 : b₃.seqAt idx₂ =
          some ⟨Ds.map (fun X => .or (.atom q) X) ++ (D :: Γ), Δ⟩ := b₂.push_old _ haxv haxp hseq₂
      let Sfin : BDKSeq (BDKLKForm n) :=
        ⟨.or (.atom q) D :: (Ds.map (fun X => .or (.atom q) X) ++ Γ), Δ⟩
      have hfinv : (BDKSepLKStep.orL b₂.steps.length idx₂ (.atom q) D Sfin).isValid
          (b₃.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at hseq₃_ax hseq₃_2
        simp only [BDKSepLKStep.isValid, hseq₃_ax, hseq₃_2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
        refine ⟨⟨⟨⟨List.mem_cons_self, ?_⟩, ?_⟩, fun X hX => by
          simp only [Sfin, List.mem_cons, List.mem_append] at hX ⊢; tauto⟩, fun _ h => h⟩
        · dsimp only [axStep]; split
          · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
          · rename_i hnq
            have hng : .atom (negLit q) ∈ Γ := hq.resolve_left hnq
            intro X hX; rcases List.mem_cons.mp hX with rfl | hX'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hng))
            · obtain rfl := List.mem_singleton.mp hX'; exact List.mem_cons_self
        · dsimp only [axStep]; split
          · rename_i hqd; intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact hqd
          · intro _ hY; cases hY
      have hfinp : Sfin.allForm BDKLKForm.isDepth1 = true := by
        simp only [Sfin, BDKSeq.allForm, List.all_cons, List.all_append, hΓ, hΔ,
          BDKLKForm.isDepth1, BDKLKForm.isClause, hDc, Bool.true_or, Bool.true_and,
          Bool.and_true, List.all_eq_true]
        intro X hX; obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hX
        simp [BDKLKForm.isClause, hDs E (List.mem_cons_of_mem _ hE)]
      let b₄ := b₃.push (.orL b₂.steps.length idx₂ (.atom q) D Sfin) hfinv hfinp
      refine ⟨b₄, b₃.steps.length,
        fun i S hi => b₃.push_old _ hfinv hfinp
          (b₂.push_old _ haxv haxp (hpres₂ i S (b.push_old _ hv0 hp0 hi))),
        b₃.push_new _ hfinv hfinp, ?_⟩
      have hmap_sz := map_or_size_sum q Ds
      have haxsz : axStep.sequent.size BDKLKForm.size ≤ 4 := by
        dsimp only [axStep]; split <;> simp [BDKSepLKStep.sequent, BDKSeq.size, BDKLKForm.size]
      have hsz4 : b₄.size = b₂.size + axStep.sequent.size BDKLKForm.size +
          Sfin.size BDKLKForm.size := by
        dsimp only [b₄]; rw [b₃.push_size _ hfinv hfinp]
        dsimp only [b₃]; rw [b₂.push_size _ haxv haxp]; rfl
      have hsz1 : b₁.size = b.size + S₀.size BDKLKForm.size := b.push_size _ hv0 hp0
      rw [hsz4]; simp only [Sfin, S₀, BDKSeq.size, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append, BDKLKForm.size, List.length_cons, hmap_sz]
        at hsz1 hsz₂ haxsz ⊢
      have hexp : 4 * (Ds.length + 1) * (2 * (Ds.length + 1) + (D.size + (Ds.map BDKLKForm.size).sum) +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) =
          4 * Ds.length * (2 * Ds.length + (Ds.map BDKLKForm.size).sum +
            (D.size + (Γ.map BDKLKForm.size).sum) + (Δ.map BDKLKForm.size).sum + 3) +
          8 * Ds.length + 4 * (2 * (Ds.length + 1) + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by ring
      omega

/-- DAG `LKBuf` version of `tree1LK_andR_map`: prepend `q ∧ ·` to every term in `Ts` inside a
depth-1 DAG buffer without duplicating prior lines. -/
theorem lkBuf_andR_map {n : Nat} (q : Lit n) :
    ∀ (Ts Γ Δ : List (BDKLKForm n)) (b : LKBuf n BDKLKForm.isDepth1) (idx : Nat),
      (∀ T ∈ Ts, T.isTerm = true) →
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      b.seqAt idx = some ⟨Γ, Ts ++ Δ⟩ → (.atom q ∈ Γ ∨ .atom (negLit q) ∈ Δ) →
      ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idx' : Nat,
        (∀ i S, b.seqAt i = some S → b'.seqAt i = some S) ∧
        b'.seqAt idx' = some ⟨Γ, Ts.map (fun T => .and (.atom q) T) ++ Δ⟩ ∧
        b'.size ≤ b.size + 4 * Ts.length * (2 * Ts.length + (Ts.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by
  intro Ts; induction Ts with
  | nil =>
      intro Γ Δ b idx _ _ _ hseq _
      exact ⟨b, idx, fun _ _ h => h, by simpa using hseq, by omega⟩
  | cons T Ts ih =>
      intro Γ Δ b idx hTs hΓ hΔ hseq hq
      have hTt : T.isTerm = true := hTs T List.mem_cons_self
      have hTd1 : T.isDepth1 = true := by simp [BDKLKForm.isDepth1, hTt]
      have hΔ' : (T :: Δ).all BDKLKForm.isDepth1 = true := by
        simp only [List.all_cons, hTd1, hΔ, Bool.and_self]
      have hTsp : Ts.all BDKLKForm.isDepth1 = true :=
        List.all_eq_true.mpr (fun X hX => by
          simp [BDKLKForm.isDepth1, hTs X (List.mem_cons_of_mem _ hX)])
      have hq' : .atom q ∈ Γ ∨ .atom (negLit q) ∈ T :: Δ :=
        hq.imp id (List.mem_cons_of_mem T)
      let S₀ : BDKSeq (BDKLKForm n) := ⟨Γ, Ts ++ (T :: Δ)⟩
      have hv0 : (BDKSepLKStep.struct idx S₀).isValid
          (b.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at hseq
        simp only [BDKSepLKStep.isValid, hseq]
        simp only [Bool.and_eq_true, listSubBool_eq_true_iff, S₀]
        exact ⟨fun _ h => h, fun X hX => by
          simp only [List.cons_append, List.mem_cons, List.mem_append] at hX ⊢; tauto⟩
      have hp0 : S₀.allForm BDKLKForm.isDepth1 = true := by
        simp only [S₀, BDKSeq.allForm, List.all_append, hTsp, hΓ, hΔ', Bool.and_self]
      let b₁ := b.push (.struct idx S₀) hv0 hp0
      have hseq₁ : b₁.seqAt b.steps.length = some S₀ := b.push_new _ hv0 hp0
      obtain ⟨b₂, idx₂, hpres₂, hseq₂, hsz₂⟩ :=
        ih Γ (T :: Δ) b₁ b.steps.length (fun X hX => hTs X (List.mem_cons_of_mem _ hX))
          hΓ hΔ' hseq₁ hq'
      let axStep : BDKSepLKStep n :=
        if _ : .atom q ∈ Γ then .axId q ⟨[.atom q], [.atom q]⟩
        else .axEM (negLit q) ⟨[], [.atom (negLit q), .atom q]⟩
      have haxv : axStep.isValid (b₂.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [axStep]; split
        · simp [BDKSepLKStep.isValid]
        · simp [BDKSepLKStep.isValid, negLit_negLit]
      have haxp : axStep.sequent.allForm BDKLKForm.isDepth1 = true := by
        dsimp only [axStep]; split <;> simp [BDKSepLKStep.sequent, BDKSeq.allForm,
          BDKLKForm.isDepth1, BDKLKForm.isClause]
      let b₃ := b₂.push axStep haxv haxp
      have hseq₃_ax : b₃.seqAt b₂.steps.length = some axStep.sequent := b₂.push_new _ haxv haxp
      have hseq₃_2 : b₃.seqAt idx₂ =
          some ⟨Γ, Ts.map (fun X => .and (.atom q) X) ++ (T :: Δ)⟩ := b₂.push_old _ haxv haxp hseq₂
      let Sfin : BDKSeq (BDKLKForm n) :=
        ⟨Γ, .and (.atom q) T :: (Ts.map (fun X => .and (.atom q) X) ++ Δ)⟩
      have hfinv : (BDKSepLKStep.andR b₂.steps.length idx₂ (.atom q) T Sfin).isValid
          (b₃.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at hseq₃_ax hseq₃_2
        simp only [BDKSepLKStep.isValid, hseq₃_ax, hseq₃_2]
        simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff]
        refine ⟨⟨⟨⟨List.mem_cons_self, ?_⟩, ?_⟩, fun _ h => h⟩, fun Y hY => by
          simp only [Sfin, List.mem_cons, List.mem_append] at hY ⊢; tauto⟩
        · dsimp only [axStep]; split
          · rename_i hg; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact hg
          · intro _ hX; cases hX
        · dsimp only [axStep]; split
          · intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self
          · rename_i hng
            have hnd : .atom (negLit q) ∈ Δ := hq.resolve_left hng
            intro Y hY; rcases List.mem_cons.mp hY with rfl | hY'
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hnd))
            · obtain rfl := List.mem_singleton.mp hY'; exact List.mem_cons_self
      have hfinp : Sfin.allForm BDKLKForm.isDepth1 = true := by
        simp only [Sfin, BDKSeq.allForm, List.all_cons, List.all_append, hΓ, hΔ,
          BDKLKForm.isDepth1, BDKLKForm.isTerm, hTt, Bool.or_true, Bool.true_and,
          Bool.and_true, List.all_eq_true]
        intro X hX; obtain ⟨E, hE, rfl⟩ := List.mem_map.mp hX
        simp [BDKLKForm.isTerm, hTs E (List.mem_cons_of_mem _ hE)]
      let b₄ := b₃.push (.andR b₂.steps.length idx₂ (.atom q) T Sfin) hfinv hfinp
      refine ⟨b₄, b₃.steps.length,
        fun i S hi => b₃.push_old _ hfinv hfinp
          (b₂.push_old _ haxv haxp (hpres₂ i S (b.push_old _ hv0 hp0 hi))),
        b₃.push_new _ hfinv hfinp, ?_⟩
      have hmap_sz := map_and_size_sum q Ts
      have haxsz : axStep.sequent.size BDKLKForm.size ≤ 4 := by
        dsimp only [axStep]; split <;> simp [BDKSepLKStep.sequent, BDKSeq.size, BDKLKForm.size]
      have hsz4 : b₄.size = b₂.size + axStep.sequent.size BDKLKForm.size +
          Sfin.size BDKLKForm.size := by
        dsimp only [b₄]; rw [b₃.push_size _ hfinv hfinp]
        dsimp only [b₃]; rw [b₂.push_size _ haxv haxp]; rfl
      have hsz1 : b₁.size = b.size + S₀.size BDKLKForm.size := b.push_size _ hv0 hp0
      rw [hsz4]; simp only [Sfin, S₀, BDKSeq.size, List.map_cons, List.map_append,
        List.sum_cons, List.sum_append, BDKLKForm.size, List.length_cons, hmap_sz]
        at hsz1 hsz₂ haxsz ⊢
      have hexp : 4 * (Ts.length + 1) * (2 * (Ts.length + 1) + (T.size + (Ts.map BDKLKForm.size).sum) +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) =
          4 * Ts.length * (2 * Ts.length + (Ts.map BDKLKForm.size).sum +
            (Γ.map BDKLKForm.size).sum + (T.size + (Δ.map BDKLKForm.size).sum) + 3) +
          8 * Ts.length + 4 * (2 * (Ts.length + 1) + (T.size + (Ts.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 3) := by ring
      omega

/-- DAG `LKBuf` version of `tree1LK_cutList_mem`: cut every `D ∈ Ds` out of `Ds ++ Γ ⟹ Δ`
against bounded-size `Tree-1-LK` proofs of `F ⟹ D` for some `F ∈ Γ`. -/
theorem lkBuf_cutList_mem {n : Nat} {B : Nat} :
    ∀ (Ds Γ Δ : List (BDKLKForm n)) (b : LKBuf n BDKLKForm.isDepth1) (idx : Nat),
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      (∀ D ∈ Ds, D.isDepth1 = true) → b.seqAt idx = some ⟨Ds ++ Γ, Δ⟩ →
      (∀ D ∈ Ds, ∃ F ∈ Γ, ∃ g : TreeBDKLK n, g.isValid = true ∧
        g.allForm BDKLKForm.isDepth1 = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idx' : Nat,
        (∀ i S, b.seqAt i = some S → b'.seqAt i = some S) ∧
        b'.seqAt idx' = some ⟨Γ, Δ⟩ ∧
        b'.size ≤ b.size + Ds.length * (B + (Ds.map BDKLKForm.size).sum +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by
  intro Ds; induction Ds with
  | nil => intro Γ Δ b idx _ _ _ hseq _; exact ⟨b, idx, fun _ _ h => h, hseq, by omega⟩
  | cons D Ds ih =>
      intro Γ Δ b idx hΓ hΔ hDs hseq hG
      obtain ⟨F, hF, g, hvg, hag, hseqg, hszg⟩ := hG D List.mem_cons_self
      let b₁ := b.pushTree g hvg hag; let ig := b₁.steps.length - 1
      have hgi : b₁.seqAt ig = some g.sequent := b.pushTree_new g hvg hag
      have hbi : b₁.seqAt idx = some ⟨(D :: Ds) ++ Γ, Δ⟩ := b.pushTree_old g hvg hag hseq
      let S₁ : BDKSeq (BDKLKForm n) := ⟨Ds ++ Γ, Δ⟩
      have hcv : (BDKSepLKStep.cut ig idx D S₁).isValid
          (b₁.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at hgi hbi
        simp only [BDKSepLKStep.isValid, hgi, hbi, hseqg]
        simp only [Bool.and_eq_true, listSubBool_eq_true_iff, S₁]
        refine ⟨⟨⟨fun X hX => by obtain rfl := List.mem_singleton.mp hX
                                 exact List.mem_append_right _ hF,
          fun Y hY => by obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self⟩,
          fun _ h => h⟩, fun _ h => h⟩
      have hcp : S₁.allForm BDKLKForm.isDepth1 = true := by
        simp only [S₁, BDKSeq.allForm, List.all_append, hΓ, hΔ, Bool.and_true, List.all_eq_true]
        intro X hX; exact hDs X (List.mem_cons_of_mem _ hX)
      let b₂ := b₁.push (.cut ig idx D S₁) hcv hcp
      obtain ⟨b', idx', hpres, hseq', hsz'⟩ :=
        ih Γ Δ b₂ b₁.steps.length hΓ hΔ (fun X hX => hDs X (List.mem_cons_of_mem _ hX))
          (b₁.push_new _ hcv hcp) (fun X hX => hG X (List.mem_cons_of_mem _ hX))
      refine ⟨b', idx',
        fun i S hi => hpres i S (b₁.push_old _ hcv hcp (b.pushTree_old g hvg hag hi)),
        hseq', ?_⟩
      have hsz2 : b₂.size = b.size + g.size + S₁.size BDKLKForm.size := by
        dsimp only [b₂]; rw [b₁.push_size _ hcv hcp]
        dsimp only [b₁]; rw [b.pushTree_size g hvg hag]; rfl
      simp only [S₁, BDKSeq.size, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
        List.length_cons] at hsz2 hsz' ⊢
      have hexp : (Ds.length + 1) * (B + (D.size + (Ds.map BDKLKForm.size).sum) +
          (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) =
          Ds.length * (B + (Ds.map BDKLKForm.size).sum +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) +
          Ds.length * D.size + (B + (D.size + (Ds.map BDKLKForm.size).sum) +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) := by ring
      omega

/-- DAG `LKBuf` version of `tree1LK_cutList_left` for a fixed antecedent formula `F ∈ Γ`. -/
theorem lkBuf_cutList_left {n : Nat} {F : BDKLKForm n} {B : Nat}
    (Ds Γ Δ : List (BDKLKForm n)) (b : LKBuf n BDKLKForm.isDepth1) (idx : Nat)
    (hΓ : Γ.all BDKLKForm.isDepth1 = true) (hΔ : Δ.all BDKLKForm.isDepth1 = true)
    (hDs : ∀ D ∈ Ds, D.isDepth1 = true) (hF : F ∈ Γ) (hseq : b.seqAt idx = some ⟨Ds ++ Γ, Δ⟩)
    (hG : ∀ D ∈ Ds, ∃ g : TreeBDKLK n, g.isValid = true ∧ g.allForm BDKLKForm.isDepth1 = true ∧
      g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) :
    ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idx' : Nat,
      (∀ i S, b.seqAt i = some S → b'.seqAt i = some S) ∧ b'.seqAt idx' = some ⟨Γ, Δ⟩ ∧
      b'.size ≤ b.size + Ds.length * (B + (Ds.map BDKLKForm.size).sum +
        (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) :=
  lkBuf_cutList_mem Ds Γ Δ b idx hΓ hΔ hDs hseq (fun D hD => ⟨F, hF, hG D hD⟩)

/-- DAG cut-matrix elimination: given `Γ ⟹ Fs ++ Δ` at `idx₁` and `Ds ++ Γ ⟹ Δ` at `idx₂` with
pairwise derivations `F ⟹ D` of size `≤ B`, derive `Γ ⟹ Δ` in `LKBuf` referencing `idx₂` without
duplicating its derivation. -/
theorem lkBuf_cutMatrix {n : Nat} {B : Nat} :
    ∀ (Fs Ds Γ Δ : List (BDKLKForm n)) (b : LKBuf n BDKLKForm.isDepth1) (idx₁ idx₂ : Nat),
      (Γ.all BDKLKForm.isDepth1 = true) → (Δ.all BDKLKForm.isDepth1 = true) →
      (∀ F ∈ Fs, F.isDepth1 = true) → (∀ D ∈ Ds, D.isDepth1 = true) →
      b.seqAt idx₁ = some ⟨Γ, Fs ++ Δ⟩ → b.seqAt idx₂ = some ⟨Ds ++ Γ, Δ⟩ →
      (∀ F ∈ Fs, ∀ D ∈ Ds, ∃ g : TreeBDKLK n, g.isValid = true ∧
        g.allForm BDKLKForm.isDepth1 = true ∧ g.sequent = ⟨[F], [D]⟩ ∧ g.size ≤ B) →
      ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idx' : Nat,
        (∀ i S, b.seqAt i = some S → b'.seqAt i = some S) ∧
        b'.seqAt idx' = some ⟨Γ, Δ⟩ ∧
        b'.size ≤ b.size + Fs.length * ((Ds.length + 1) *
          (B + (Ds.map BDKLKForm.size).sum + (Fs.map BDKLKForm.size).sum +
            (Γ.map BDKLKForm.size).sum + (Δ.map BDKLKForm.size).sum + 1) +
          ((Fs.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum +
            (Δ.map BDKLKForm.size).sum + 1)) := by
  intro Fs; induction Fs with
  | nil =>
      intro Ds Γ Δ b idx₁ _ _ _ _ _ h1 _ _
      exact ⟨b, idx₁, fun _ _ h => h, h1, by omega⟩
  | cons F Fs ih =>
      intro Ds Γ Δ b idx₁ idx₂ hΓ hΔ hFs hDs h1 h2 hG
      have hFd1 := hFs F List.mem_cons_self
      have hFΓ : (F :: Γ).all BDKLKForm.isDepth1 = true := by
        simp only [List.all_cons, hFd1, hΓ, Bool.and_self]
      let S₂F : BDKSeq (BDKLKForm n) := ⟨Ds ++ (F :: Γ), Δ⟩
      have hv0 : (BDKSepLKStep.struct idx₂ S₂F).isValid
          (b.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at h2
        simp only [BDKSepLKStep.isValid, h2]
        simp only [Bool.and_eq_true, listSubBool_eq_true_iff, S₂F]
        exact ⟨fun X hX => by rcases List.mem_append.mp hX with ha | hb
                              · exact List.mem_append_left _ ha
                              · exact List.mem_append_right _ (List.mem_cons_of_mem _ hb),
          fun _ h => h⟩
      have hp0 : S₂F.allForm BDKLKForm.isDepth1 = true := by
        simp only [S₂F, BDKSeq.allForm, List.all_append, hFΓ, hΔ, Bool.and_true, List.all_eq_true]
        exact hDs
      let b₁ := b.push (.struct idx₂ S₂F) hv0 hp0
      obtain ⟨b₂, idxF, hpres₂, hseqF, hsz₂⟩ :=
        lkBuf_cutList_left (F := F) (B := B) Ds (F :: Γ) Δ b₁ b.steps.length hFΓ hΔ hDs
          List.mem_cons_self (b.push_new _ hv0 hp0) (hG F List.mem_cons_self)
      let S₁' : BDKSeq (BDKLKForm n) := ⟨Γ, Fs ++ Δ⟩
      have h1₂ : b₂.seqAt idx₁ = some ⟨Γ, (F :: Fs) ++ Δ⟩ :=
        hpres₂ idx₁ _ (b.push_old _ hv0 hp0 h1)
      have hcv : (BDKSepLKStep.cut idx₁ idxF F S₁').isValid
          (b₂.steps.map BDKSepLKStep.sequent) = true := by
        dsimp only [LKBuf.seqAt] at h1₂ hseqF
        simp only [BDKSepLKStep.isValid, h1₂, hseqF]
        simp only [Bool.and_eq_true, listSubBool_eq_true_iff, S₁']
        refine ⟨⟨⟨fun _ h => h, fun _ h => h⟩, fun _ h => h⟩,
          fun Y hY => List.mem_append_right _ hY⟩
      have hcp : S₁'.allForm BDKLKForm.isDepth1 = true := by
        simp only [S₁', BDKSeq.allForm, List.all_append, hΓ, hΔ, Bool.true_and, Bool.and_true,
          List.all_eq_true]
        intro X hX; exact hFs X (List.mem_cons_of_mem _ hX)
      let b₃ := b₂.push (.cut idx₁ idxF F S₁') hcv hcp
      have h2₃ : b₃.seqAt idx₂ = some ⟨Ds ++ Γ, Δ⟩ :=
        b₂.push_old _ hcv hcp (hpres₂ idx₂ _ (b.push_old _ hv0 hp0 h2))
      obtain ⟨b', idx', hpres', hseq', hsz'⟩ :=
        ih Ds Γ Δ b₃ b₂.steps.length idx₂ hΓ hΔ (fun X hX => hFs X (List.mem_cons_of_mem _ hX))
          hDs (b₂.push_new _ hcv hcp) h2₃ (fun X hX => hG X (List.mem_cons_of_mem _ hX))
      refine ⟨b', idx',
        fun i S hi => hpres' i S (b₂.push_old _ hcv hcp (hpres₂ i S (b.push_old _ hv0 hp0 hi))),
        hseq', ?_⟩
      have hsz3 : b₃.size = b₂.size + S₁'.size BDKLKForm.size := b₂.push_size _ hcv hcp
      have hsz1 : b₁.size = b.size + S₂F.size BDKLKForm.size := b.push_size _ hv0 hp0
      simp only [S₁', S₂F, BDKSeq.size, List.map_cons, List.map_append, List.sum_cons,
        List.sum_append, List.length_cons] at hsz1 hsz₂ hsz3 hsz' ⊢
      set ds := (Ds.map BDKLKForm.size).sum; set fs := (Fs.map BDKLKForm.size).sum
      set gs := (Γ.map BDKLKForm.size).sum; set hs := (Δ.map BDKLKForm.size).sum
      have h1' := Nat.mul_le_mul_left Ds.length (show B + ds + (F.size + gs) + hs + 1 ≤
        B + ds + (F.size + fs) + gs + hs + 1 by omega)
      have h2' := Nat.mul_le_mul_left (Ds.length + 1) (show B + ds + fs + gs + hs + 1 ≤
        B + ds + (F.size + fs) + gs + hs + 1 by omega)
      have h3' := Nat.mul_le_mul_left Fs.length (show
        (Ds.length + 1) * (B + ds + fs + gs + hs + 1) + (fs + gs + hs + 1) ≤
        (Ds.length + 1) * (B + ds + (F.size + fs) + gs + hs + 1) + ((F.size + fs) + gs + hs + 1)
        by omega)
      have hr1 : (Ds.length + 1) * (B + ds + (F.size + fs) + gs + hs + 1) =
          Ds.length * (B + ds + (F.size + fs) + gs + hs + 1) +
          (B + ds + (F.size + fs) + gs + hs + 1) := by ring
      have hr2 : (Fs.length + 1) * ((Ds.length + 1) * (B + ds + (F.size + fs) + gs + hs + 1) +
            ((F.size + fs) + gs + hs + 1)) =
          Fs.length * ((Ds.length + 1) * (B + ds + (F.size + fs) + gs + hs + 1) +
            ((F.size + fs) + gs + hs + 1)) +
          ((Ds.length + 1) * (B + ds + (F.size + fs) + gs + hs + 1) +
            ((F.size + fs) + gs + hs + 1)) := by ring
      omega

/-- **Theorem 3.10(b) (Buss–Das–Knop 2020): `LDT ≤_p 1-LK`.**
Every DAG-like `LDT` proof `π` of `goal` compiles constructively to a DAG-like `1-LK` proof of
`dtSeqTo1LK goal` of polynomial size `≤ 80 * π.steps.length * (π.size + 2) ^ 4`. -/
theorem dagLDT_to_dag1LK {n : Nat} {goal : BDKSeq (DTForm n)} (π : LDTProof goal) :
    ∃ π' : BDKSepLKProof (dtSeqTo1LK goal),
      π'.steps.all (fun s => s.sequent.allForm BDKLKForm.isDepth1) = true ∧
      π'.size ≤ 80 * π.steps.length * (π.size + 2) ^ 4 := by
  let M := π.size
  have hstep : ∀ (prev : List (BDKSeq (DTForm n))) (b : LKBuf n BDKLKForm.isDepth1)
      (idxMap : Nat → Nat) (s : LDTStep n),
      s.isValid prev = true →
      (∀ S ∈ prev, S.size DTForm.size ≤ M) → s.sequent.size DTForm.size ≤ M →
      (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (dtSeqTo1LK S)) →
      ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idxNew : Nat,
        (∀ i S, prev[i]? = some S → b'.seqAt (idxMap i) = some (dtSeqTo1LK S)) ∧
        b'.seqAt idxNew = some (dtSeqTo1LK s.sequent) ∧
        (∃ hne : b'.steps ≠ [], (b'.steps.getLast hne).sequent = dtSeqTo1LK s.sequent) ∧
        b'.size ≤ b.size + 80 * (M + 2) ^ 4 := by
    intro prev b idxMap s hv hprevM hsM hmap
    have hSsz := dtSeqTo1LK_size_le s.sequent
    have hpush : ∀ (st : BDKSepLKStep n) (hst : st.isValid (b.steps.map BDKSepLKStep.sequent) = true),
        st.sequent = dtSeqTo1LK s.sequent →
        ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ idxNew : Nat,
          (∀ i S, prev[i]? = some S → b'.seqAt (idxMap i) = some (dtSeqTo1LK S)) ∧
          b'.seqAt idxNew = some (dtSeqTo1LK s.sequent) ∧
          (∃ hne : b'.steps ≠ [], (b'.steps.getLast hne).sequent = dtSeqTo1LK s.sequent) ∧
          b'.size ≤ b.size + 80 * (M + 2) ^ 4 := by
      intro st hst heq
      have hstp : st.sequent.allForm BDKLKForm.isDepth1 = true := by
        rw [heq]; exact dtSeqTo1LK_isDepth1 _
      let b' := b.push st hst hstp
      refine ⟨b', b.steps.length, fun i S hi => b.push_old st hst hstp (hmap i S hi),
        by rw [← heq]; exact b.push_new st hst hstp,
        ⟨by simp [b', LKBuf.push], by simp [b', LKBuf.push, heq]⟩, ?_⟩
      rw [b.push_size, heq]; have := pow4_ge_sq hSsz hsM; omega
    cases s with
    | axId p S =>
        simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        refine hpush (.axId p (dtSeqTo1LK S)) ?_ rfl
        simp only [BDKSepLKStep.isValid, dtSeqTo1LK, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.1, List.mem_singleton_self _⟩),
          decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.2, List.mem_singleton_self _⟩)⟩
    | axEM p S =>
        simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        refine hpush (.axEM p (dtSeqTo1LK S)) ?_ rfl
        simp only [BDKSepLKStep.isValid, dtSeqTo1LK, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.1, List.mem_singleton_self _⟩),
          decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom (negLit p), hv.2,
            List.mem_singleton_self _⟩)⟩
    | axContra p S =>
        simp only [LDTStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
        refine hpush (.axContra p (dtSeqTo1LK S)) ?_ rfl
        simp only [BDKSepLKStep.isValid, dtSeqTo1LK, Bool.and_eq_true]
        exact ⟨decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom p, hv.1, List.mem_singleton_self _⟩),
          decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.atom (negLit p), hv.2,
            List.mem_singleton_self _⟩)⟩
    | axFalse S =>
        simp only [LDTStep.isValid, decide_eq_true_eq] at hv
        refine hpush (.axFalse (dtSeqTo1LK S)) ?_ rfl
        simp only [BDKSepLKStep.isValid, dtSeqTo1LK]
        exact decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.const false, hv,
          List.mem_singleton_self _⟩)
    | axTrue S =>
        simp only [LDTStep.isValid, decide_eq_true_eq] at hv
        refine hpush (.axTrue (dtSeqTo1LK S)) ?_ rfl
        simp only [BDKSepLKStep.isValid, dtSeqTo1LK]
        exact decide_eq_true (List.mem_flatMap.mpr ⟨DTForm.const true, hv,
          List.mem_singleton_self _⟩)
    | struct i S =>
        dsimp only [LDTStep.isValid] at hv
        cases h1 : prev[i]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            rw [h1] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
            refine hpush (.struct (idxMap i) (dtSeqTo1LK S)) ?_ rfl
            have hm1 := hmap i S₁ h1; dsimp only [LKBuf.seqAt] at hm1
            simp only [BDKSepLKStep.isValid, hm1]
            simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK]
            exact ⟨fun D hD => by obtain ⟨A, hA, hDA⟩ := List.mem_flatMap.mp hD
                                  exact List.mem_flatMap.mpr ⟨A, hv.1 A hA, hDA⟩,
              fun C hC => by obtain ⟨A, hA, hCA⟩ := List.mem_flatMap.mp hC
                             exact List.mem_flatMap.mpr ⟨A, hv.2 A hA, hCA⟩⟩
    | decL i₁ i₂ A B p S =>
        dsimp only [LDTStep.isValid] at hv
        cases h1 : prev[i₁]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            cases h2 : prev[i₂]? with
            | none => rw [h1, h2] at hv; cases hv
            | some S₂ =>
                rw [h1, h2] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
                let Sstar := dtSeqTo1LK S
                have hSd1 : Sstar.ant.all BDKLKForm.isDepth1 = true ∧
                    Sstar.suc.all BDKLKForm.isDepth1 = true := by
                  simpa [Sstar, BDKSeq.allForm] using dtSeqTo1LK_isDepth1 S
                have hA_d1 : (dtCls A).all BDKLKForm.isDepth1 = true :=
                  List.all_eq_true.mpr (fun D hD => by
                    simp [BDKLKForm.isDepth1, dtCls_isClause A D hD])
                have hB_d1 : (dtCls B).all BDKLKForm.isDepth1 = true :=
                  List.all_eq_true.mpr (fun D hD => by
                    simp [BDKLKForm.isDepth1, dtCls_isClause B D hD])
                have hp_d1 : (BDKLKForm.atom p).isDepth1 = true := rfl
                let S₁' : BDKSeq (BDKLKForm n) := ⟨dtCls A ++ Sstar.ant, .atom p :: Sstar.suc⟩
                have hv1 : (BDKSepLKStep.struct (idxMap i₁) S₁').isValid
                    (b.steps.map BDKSepLKStep.sequent) = true := by
                  have hm1 := hmap i₁ S₁ h1; dsimp only [LKBuf.seqAt] at hm1
                  simp only [BDKSepLKStep.isValid, hm1]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, S₁', Sstar]
                  exact ⟨fun D hD => by
                      obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                      rcases List.mem_cons.mp (hv.1.1.1.2 X hX) with rfl | hXa
                      · exact List.mem_append_left _ hDX
                      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩),
                    fun C hC => by
                      obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                      rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                      · obtain rfl := List.mem_singleton.mp hCY; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩)⟩
                have hp1 : S₁'.allForm BDKLKForm.isDepth1 = true := by
                  simp only [S₁', BDKSeq.allForm, List.all_cons, List.all_append, hA_d1,
                    hSd1.1, hSd1.2, hp_d1, Bool.and_self]
                let b₁ := b.push (.struct (idxMap i₁) S₁') hv1 hp1
                obtain ⟨b₂, iw₁, hpres₂, hseqw₁, hszw₁⟩ :=
                  lkBuf_orL_map p (dtCls A) Sstar.ant (.atom p :: Sstar.suc) b₁ b.steps.length
                    (dtCls_isClause A) hSd1.1
                    (by simp only [List.all_cons, hp_d1, hSd1.2, Bool.and_self])
                    (b.push_new _ hv1 hp1) (Or.inl List.mem_cons_self)
                let S₂' : BDKSeq (BDKLKForm n) := ⟨dtCls B ++ (.atom p :: Sstar.ant), Sstar.suc⟩
                have hv2 : (BDKSepLKStep.struct (idxMap i₂) S₂').isValid
                    (b₂.steps.map BDKSepLKStep.sequent) = true := by
                  have hm2 := hpres₂ _ _ (b.push_old _ hv1 hp1 (hmap i₂ S₂ h2))
                  dsimp only [LKBuf.seqAt] at hm2
                  simp only [BDKSepLKStep.isValid, hm2]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, S₂', Sstar]
                  exact ⟨fun D hD => by
                      obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                      rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hX'
                      · obtain rfl := List.mem_singleton.mp hDX
                        exact List.mem_append_right _ List.mem_cons_self
                      · rcases List.mem_cons.mp hX' with rfl | hXa
                        · exact List.mem_append_left _ hDX
                        · exact List.mem_append_right _
                            (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩)),
                    fun C hC => by
                      obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                      exact List.mem_flatMap.mpr ⟨Y, hv.2 Y hY, hCY⟩⟩
                have hp2 : S₂'.allForm BDKLKForm.isDepth1 = true := by
                  simp only [S₂', BDKSeq.allForm, List.all_cons, List.all_append, hB_d1,
                    hSd1.1, hSd1.2, hp_d1, Bool.and_self]
                let b₃ := b₂.push (.struct (idxMap i₂) S₂') hv2 hp2
                obtain ⟨b₄, iw₂, hpres₄, hseqw₂, hszw₂⟩ :=
                  lkBuf_orL_map (negLit p) (dtCls B) (.atom p :: Sstar.ant) Sstar.suc b₃
                    b₂.steps.length (dtCls_isClause B)
                    (by simp only [List.all_cons, hp_d1, hSd1.1, Bool.and_self]) hSd1.2
                    (b₂.push_new _ hv2 hp2)
                    (Or.inr (by rw [negLit_negLit]; exact List.mem_cons_self))
                have hseqw₁' : b₄.seqAt iw₁ = some ⟨(dtCls A).map (fun D => .or (.atom p) D) ++
                    Sstar.ant, .atom p :: Sstar.suc⟩ :=
                  hpres₄ iw₁ _ (b₂.push_old _ hv2 hp2 hseqw₁)
                have hcv : (BDKSepLKStep.cut iw₁ iw₂ (.atom p) Sstar).isValid
                    (b₄.steps.map BDKSepLKStep.sequent) = true := by
                  dsimp only [LKBuf.seqAt] at hseqw₁' hseqw₂
                  simp only [BDKSepLKStep.isValid, hseqw₁', hseqw₂]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, Sstar, dtSeqTo1LK]
                  refine ⟨⟨⟨fun D hD => by
                      rcases List.mem_append.mp hD with ha | hb
                      · exact List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1, List.mem_append_left _ ha⟩
                      · exact hb,
                    fun _ hY => hY⟩, fun D hD => by
                      rcases List.mem_append.mp hD with ha | hb
                      · exact List.mem_cons_of_mem _
                          (List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1, List.mem_append_right _ ha⟩)
                      · exact hb⟩, fun _ hY => hY⟩
                let b₅ := b₄.push (.cut iw₁ iw₂ (.atom p) Sstar) hcv (dtSeqTo1LK_isDepth1 S)
                refine ⟨b₅, b₄.steps.length,
                  fun j T hj => b₄.push_old _ hcv _ (hpres₄ _ _ (b₂.push_old _ hv2 hp2
                    (hpres₂ _ _ (b.push_old _ hv1 hp1 (hmap j T hj))))),
                  b₄.push_new _ hcv _,
                  ⟨by simp [b₅, LKBuf.push],
                    by simp [b₅, LKBuf.push, BDKSepLKStep.sequent, LDTStep.sequent, Sstar]⟩, ?_⟩
                have hABsz : A.size + B.size + 1 ≤ S.size DTForm.size :=
                  mem_size_le_seq DTForm.size (Or.inl hv.1.1.1.1)
                have hAl := (dtCls_bounds A).1; have hAs := dtCls_sum_le A
                have hBl := (dtCls_bounds B).1; have hBs := dtCls_sum_le B
                have hAM : A.size ≤ M := by simp only [LDTStep.sequent] at hsM; omega
                have hBM : B.size ≤ M := by simp only [LDTStep.sequent] at hsM; omega
                have hSM : S.size DTForm.size ≤ M := by simpa [LDTStep.sequent] using hsM
                have hsz1 : b₁.size = b.size + S₁'.size BDKLKForm.size := b.push_size _ hv1 hp1
                have hsz3 : b₃.size = b₂.size + S₂'.size BDKLKForm.size := b₂.push_size _ hv2 hp2
                have hsz5 : b₅.size = b₄.size + Sstar.size BDKLKForm.size := b₄.push_size _ hcv _
                have h1' : b₂.size ≤ b.size + (((dtCls A).map BDKLKForm.size).sum +
                    (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtCls A).length *
                    (2 * (dtCls A).length + ((dtCls A).map BDKLKForm.size).sum +
                      (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
                  simp only [S₁', Sstar, BDKSeq.size, List.map_cons, List.map_append,
                    List.sum_cons, List.sum_append, BDKLKForm.size] at hsz1 hszw₁ ⊢
                  have hm := Nat.mul_le_mul_left (4 * (dtCls A).length) (show
                    2 * (dtCls A).length + ((dtCls A).map BDKLKForm.size).sum +
                      ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                      (1 + ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum) + 3 ≤
                    2 * (dtCls A).length + ((dtCls A).map BDKLKForm.size).sum +
                      (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                        ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
                  omega
                have h2' : b₄.size ≤ b₂.size + (((dtCls B).map BDKLKForm.size).sum +
                    (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtCls B).length *
                    (2 * (dtCls B).length + ((dtCls B).map BDKLKForm.size).sum +
                      (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
                  simp only [S₂', Sstar, BDKSeq.size, List.map_cons, List.map_append,
                    List.sum_cons, List.sum_append, BDKLKForm.size] at hsz3 hszw₂ ⊢
                  have hm := Nat.mul_le_mul_left (4 * (dtCls B).length) (show
                    2 * (dtCls B).length + ((dtCls B).map BDKLKForm.size).sum +
                      (1 + ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum) +
                      ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 3 ≤
                    2 * (dtCls B).length + ((dtCls B).map BDKLKForm.size).sum +
                      (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                        ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
                  omega
                have hdec := dec_local_arith (u1 := b.size) (u2 := b₂.size)
                  (w1 := b₂.size) (w2 := b₄.size) h1' h2' (by omega) (by omega)
                  (Nat.le_trans hAs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAM 2)))
                  (Nat.le_trans hBs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hBM 2)))
                  (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
                dsimp only [Sstar] at hsz5; omega
    | decR i₁ i₂ A B p S =>
        dsimp only [LDTStep.isValid] at hv
        cases h1 : prev[i₁]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            cases h2 : prev[i₂]? with
            | none => rw [h1, h2] at hv; cases hv
            | some S₂ =>
                rw [h1, h2] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, listSubBool_eq_true_iff] at hv
                let Sstar := dtSeqTo1LK S
                have hSd1 : Sstar.ant.all BDKLKForm.isDepth1 = true ∧
                    Sstar.suc.all BDKLKForm.isDepth1 = true := by
                  simpa [Sstar, BDKSeq.allForm] using dtSeqTo1LK_isDepth1 S
                have hA_d1 : (dtTms A).all BDKLKForm.isDepth1 = true :=
                  List.all_eq_true.mpr (fun C hC => by
                    simp [BDKLKForm.isDepth1, dtTms_isTerm A C hC])
                have hB_d1 : (dtTms B).all BDKLKForm.isDepth1 = true :=
                  List.all_eq_true.mpr (fun C hC => by
                    simp [BDKLKForm.isDepth1, dtTms_isTerm B C hC])
                have hp_d1 : (BDKLKForm.atom p).isDepth1 = true := rfl
                let S₁' : BDKSeq (BDKLKForm n) := ⟨Sstar.ant, dtTms A ++ (.atom p :: Sstar.suc)⟩
                have hv1 : (BDKSepLKStep.struct (idxMap i₁) S₁').isValid
                    (b.steps.map BDKSepLKStep.sequent) = true := by
                  have hm1 := hmap i₁ S₁ h1; dsimp only [LKBuf.seqAt] at hm1
                  simp only [BDKSepLKStep.isValid, hm1]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, S₁', Sstar]
                  exact ⟨fun D hD => by
                      obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                      exact List.mem_flatMap.mpr ⟨X, hv.1.1.1.2 X hX, hDX⟩,
                    fun C hC => by
                      obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                      rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hY'
                      · exact List.mem_append_left _ hCY
                      · rcases List.mem_cons.mp hY' with rfl | hYs
                        · obtain rfl := List.mem_singleton.mp hCY
                          exact List.mem_append_right _ List.mem_cons_self
                        · exact List.mem_append_right _
                            (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩))⟩
                have hp1 : S₁'.allForm BDKLKForm.isDepth1 = true := by
                  simp only [S₁', BDKSeq.allForm, List.all_cons, List.all_append, hA_d1,
                    hSd1.1, hSd1.2, hp_d1, Bool.and_self]
                let b₁ := b.push (.struct (idxMap i₁) S₁') hv1 hp1
                obtain ⟨b₂, iw₁, hpres₂, hseqw₁, hszw₁⟩ :=
                  lkBuf_andR_map (negLit p) (dtTms A) Sstar.ant (.atom p :: Sstar.suc) b₁
                    b.steps.length (dtTms_isTerm A) hSd1.1
                    (by simp only [List.all_cons, hp_d1, hSd1.2, Bool.and_self])
                    (b.push_new _ hv1 hp1)
                    (Or.inr (by rw [negLit_negLit]; exact List.mem_cons_self))
                let S₂' : BDKSeq (BDKLKForm n) := ⟨.atom p :: Sstar.ant, dtTms B ++ Sstar.suc⟩
                have hv2 : (BDKSepLKStep.struct (idxMap i₂) S₂').isValid
                    (b₂.steps.map BDKSepLKStep.sequent) = true := by
                  have hm2 := hpres₂ _ _ (b.push_old _ hv1 hp1 (hmap i₂ S₂ h2))
                  dsimp only [LKBuf.seqAt] at hm2
                  simp only [BDKSepLKStep.isValid, hm2]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, S₂', Sstar]
                  exact ⟨fun D hD => by
                      obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                      rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
                      · obtain rfl := List.mem_singleton.mp hDX; exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩),
                    fun C hC => by
                      obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                      rcases List.mem_cons.mp (hv.2 Y hY) with rfl | hYs
                      · exact List.mem_append_left _ hCY
                      · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩)⟩
                have hp2 : S₂'.allForm BDKLKForm.isDepth1 = true := by
                  simp only [S₂', BDKSeq.allForm, List.all_cons, List.all_append, hB_d1,
                    hSd1.1, hSd1.2, hp_d1, Bool.and_self]
                let b₃ := b₂.push (.struct (idxMap i₂) S₂') hv2 hp2
                obtain ⟨b₄, iw₂, hpres₄, hseqw₂, hszw₂⟩ :=
                  lkBuf_andR_map p (dtTms B) (.atom p :: Sstar.ant) Sstar.suc b₃
                    b₂.steps.length (dtTms_isTerm B)
                    (by simp only [List.all_cons, hp_d1, hSd1.1, Bool.and_self]) hSd1.2
                    (b₂.push_new _ hv2 hp2) (Or.inl List.mem_cons_self)
                have hseqw₁' : b₄.seqAt iw₁ = some ⟨Sstar.ant,
                    (dtTms A).map (fun C => .and (.atom (negLit p)) C) ++
                    (.atom p :: Sstar.suc)⟩ :=
                  hpres₄ iw₁ _ (b₂.push_old _ hv2 hp2 hseqw₁)
                have hcv : (BDKSepLKStep.cut iw₁ iw₂ (.atom p) Sstar).isValid
                    (b₄.steps.map BDKSepLKStep.sequent) = true := by
                  dsimp only [LKBuf.seqAt] at hseqw₁' hseqw₂
                  simp only [BDKSepLKStep.isValid, hseqw₁', hseqw₂]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, Sstar, dtSeqTo1LK]
                  refine ⟨⟨⟨fun _ hX => hX, fun C hC => by
                      rcases List.mem_append.mp hC with ha | hb
                      · exact List.mem_cons_of_mem _
                          (List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1, List.mem_append_left _ ha⟩)
                      · exact hb⟩, fun _ hX => hX⟩, fun C hC => by
                      rcases List.mem_append.mp hC with ha | hb
                      · exact List.mem_flatMap.mpr ⟨.ite A p B, hv.1.1.1.1, List.mem_append_right _ ha⟩
                      · exact hb⟩
                let b₅ := b₄.push (.cut iw₁ iw₂ (.atom p) Sstar) hcv (dtSeqTo1LK_isDepth1 S)
                refine ⟨b₅, b₄.steps.length,
                  fun j T hj => b₄.push_old _ hcv _ (hpres₄ _ _ (b₂.push_old _ hv2 hp2
                    (hpres₂ _ _ (b.push_old _ hv1 hp1 (hmap j T hj))))),
                  b₄.push_new _ hcv _,
                  ⟨by simp [b₅, LKBuf.push],
                    by simp [b₅, LKBuf.push, BDKSepLKStep.sequent, LDTStep.sequent, Sstar]⟩, ?_⟩
                have hABsz : A.size + B.size + 1 ≤ S.size DTForm.size :=
                  mem_size_le_seq DTForm.size (Or.inr hv.1.1.1.1)
                have hAl := (dtTms_bounds A).1; have hAs := dtTms_sum_le A
                have hBl := (dtTms_bounds B).1; have hBs := dtTms_sum_le B
                have hAM : A.size ≤ M := by simp only [LDTStep.sequent] at hsM; omega
                have hBM : B.size ≤ M := by simp only [LDTStep.sequent] at hsM; omega
                have hSM : S.size DTForm.size ≤ M := by simpa [LDTStep.sequent] using hsM
                have hsz1 : b₁.size = b.size + S₁'.size BDKLKForm.size := b.push_size _ hv1 hp1
                have hsz3 : b₃.size = b₂.size + S₂'.size BDKLKForm.size := b₂.push_size _ hv2 hp2
                have hsz5 : b₅.size = b₄.size + Sstar.size BDKLKForm.size := b₄.push_size _ hcv _
                have h1' : b₂.size ≤ b.size + (((dtTms A).map BDKLKForm.size).sum +
                    (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtTms A).length *
                    (2 * (dtTms A).length + ((dtTms A).map BDKLKForm.size).sum +
                      (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
                  simp only [S₁', Sstar, BDKSeq.size, List.map_cons, List.map_append,
                    List.sum_cons, List.sum_append, BDKLKForm.size] at hsz1 hszw₁ ⊢
                  have hm := Nat.mul_le_mul_left (4 * (dtTms A).length) (show
                    2 * (dtTms A).length + ((dtTms A).map BDKLKForm.size).sum +
                      ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                      (1 + ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum) + 3 ≤
                    2 * (dtTms A).length + ((dtTms A).map BDKLKForm.size).sum +
                      (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                        ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
                  omega
                have h2' : b₄.size ≤ b₂.size + (((dtTms B).map BDKLKForm.size).sum +
                    (dtSeqTo1LK S).size BDKLKForm.size + 2) + 4 * (dtTms B).length *
                    (2 * (dtTms B).length + ((dtTms B).map BDKLKForm.size).sum +
                      (dtSeqTo1LK S).size BDKLKForm.size + 4) := by
                  simp only [S₂', Sstar, BDKSeq.size, List.map_cons, List.map_append,
                    List.sum_cons, List.sum_append, BDKLKForm.size] at hsz3 hszw₂ ⊢
                  have hm := Nat.mul_le_mul_left (4 * (dtTms B).length) (show
                    2 * (dtTms B).length + ((dtTms B).map BDKLKForm.size).sum +
                      (1 + ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum) +
                      ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 3 ≤
                    2 * (dtTms B).length + ((dtTms B).map BDKLKForm.size).sum +
                      (((dtSeqTo1LK S).ant.map BDKLKForm.size).sum +
                        ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum + 1) + 4 by omega)
                  omega
                have hdec := dec_local_arith (u1 := b.size) (u2 := b₂.size)
                  (w1 := b₂.size) (w2 := b₄.size) h1' h2' (by omega) (by omega)
                  (Nat.le_trans hAs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hAM 2)))
                  (Nat.le_trans hBs (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hBM 2)))
                  (Nat.le_trans hSsz (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hSM 2)))
                dsimp only [Sstar] at hsz5; omega
    | cut i₁ i₂ A S =>
        dsimp only [LDTStep.isValid] at hv
        cases h1 : prev[i₁]? with
        | none => rw [h1] at hv; cases hv
        | some S₁ =>
            cases h2 : prev[i₂]? with
            | none => rw [h1, h2] at hv; cases hv
            | some S₂ =>
                rw [h1, h2] at hv; simp only [Bool.and_eq_true, listSubBool_eq_true_iff] at hv
                by_cases hA1 : A ∈ S₁.suc
                · have hS1M : S₁.size DTForm.size ≤ M := hprevM S₁ (List.mem_of_getElem? h1)
                  have hAsz_le : A.size ≤ M := by
                    have := mem_size_le_seq DTForm.size (Or.inr hA1); omega
                  let Sstar := dtSeqTo1LK S
                  have hSd1 : Sstar.ant.all BDKLKForm.isDepth1 = true ∧
                      Sstar.suc.all BDKLKForm.isDepth1 = true := by
                    simpa [Sstar, BDKSeq.allForm] using dtSeqTo1LK_isDepth1 S
                  have hAcls_d1 : ∀ D ∈ dtCls A, D.isDepth1 = true :=
                    fun D hD => by simp [BDKLKForm.isDepth1, dtCls_isClause A D hD]
                  have hAtms_d1 : ∀ F ∈ dtTms A, F.isDepth1 = true :=
                    fun F hF => by simp [BDKLKForm.isDepth1, dtTms_isTerm A F hF]
                  let S₁' : BDKSeq (BDKLKForm n) := ⟨Sstar.ant, dtTms A ++ Sstar.suc⟩
                  have hv1 : (BDKSepLKStep.struct (idxMap i₁) S₁').isValid
                      (b.steps.map BDKSepLKStep.sequent) = true := by
                    have hm1 := hmap i₁ S₁ h1; dsimp only [LKBuf.seqAt] at hm1
                    simp only [BDKSepLKStep.isValid, hm1]
                    simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, S₁', Sstar]
                    exact ⟨fun D hD => by obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                                          exact List.mem_flatMap.mpr ⟨X, hv.1.1.1 X hX, hDX⟩,
                      fun C hC => by obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                                     rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                                     · exact List.mem_append_left _ hCY
                                     · exact List.mem_append_right _
                                         (List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩)⟩
                  have hp1 : S₁'.allForm BDKLKForm.isDepth1 = true := by
                    simp only [S₁', BDKSeq.allForm, List.all_append, hSd1.1, hSd1.2,
                      List.all_eq_true.mpr hAtms_d1, Bool.and_self]
                  let b₁ := b.push (.struct (idxMap i₁) S₁') hv1 hp1
                  let S₂' : BDKSeq (BDKLKForm n) := ⟨dtCls A ++ Sstar.ant, Sstar.suc⟩
                  have hv2 : (BDKSepLKStep.struct (idxMap i₂) S₂').isValid
                      (b₁.steps.map BDKSepLKStep.sequent) = true := by
                    have hm2 := b.push_old _ hv1 hp1 (hmap i₂ S₂ h2)
                    dsimp only [LKBuf.seqAt] at hm2
                    simp only [b₁, BDKSepLKStep.isValid, hm2]
                    simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, S₂', Sstar]
                    exact ⟨fun D hD => by obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                                          rcases List.mem_cons.mp (hv.1.2 X hX) with rfl | hXa
                                          · exact List.mem_append_left _ hDX
                                          · exact List.mem_append_right _
                                              (List.mem_flatMap.mpr ⟨X, hXa, hDX⟩),
                      fun C hC => by obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                                     exact List.mem_flatMap.mpr ⟨Y, hv.2 Y hY, hCY⟩⟩
                  have hp2 : S₂'.allForm BDKLKForm.isDepth1 = true := by
                    simp only [S₂', BDKSeq.allForm, List.all_append, hSd1.1, hSd1.2,
                      List.all_eq_true.mpr hAcls_d1, Bool.and_self]
                  let b₂ := b₁.push (.struct (idxMap i₂) S₂') hv2 hp2
                  obtain ⟨b₃, idxFin, hpres₃, hseqFin, hsz₃⟩ :=
                    lkBuf_cutMatrix (B := 12 * A.size ^ 2) (dtTms A) (dtCls A) Sstar.ant Sstar.suc
                      b₂ b.steps.length b₁.steps.length hSd1.1 hSd1.2 hAtms_d1 hAcls_d1
                      (b₁.push_old _ hv2 hp2 (b.push_new _ hv1 hp1)) (b₁.push_new _ hv2 hp2)
                      (fun F hF D hD => by
                        obtain ⟨g, hvg, _, hag, hseqg, hszg⟩ := prop3_6_tms_to_cls A F D hF hD
                        exact ⟨g, hvg, hag, hseqg, hszg⟩)
                  have hfinv : (BDKSepLKStep.struct idxFin Sstar).isValid
                      (b₃.steps.map BDKSepLKStep.sequent) = true := by
                    dsimp only [LKBuf.seqAt] at hseqFin
                    simp only [BDKSepLKStep.isValid, hseqFin]
                    simp only [Bool.and_eq_true, listSubBool_eq_true_iff]
                    exact ⟨fun _ h => h, fun _ h => h⟩
                  let b₄ := b₃.push (.struct idxFin Sstar) hfinv (dtSeqTo1LK_isDepth1 S)
                  refine ⟨b₄, b₃.steps.length,
                    fun j T hj => b₃.push_old _ hfinv _ (hpres₃ _ _ (b₁.push_old _ hv2 hp2
                      (b.push_old _ hv1 hp1 (hmap j T hj)))),
                    b₃.push_new _ hfinv _,
                    ⟨by simp [b₄, LKBuf.push],
                      by simp [b₄, LKBuf.push, BDKSepLKStep.sequent, LDTStep.sequent, Sstar]⟩, ?_⟩
                  have hSM : S.size DTForm.size ≤ M := by simpa [LDTStep.sequent] using hsM
                  have hSszS : (dtSeqTo1LK S).size BDKLKForm.size ≤ 2 * (S.size DTForm.size) ^ 2 :=
                    by simpa [LDTStep.sequent] using hSsz
                  have hClsl := (dtCls_bounds A).1; have hClss := dtCls_sum_le A
                  have hTmsl := (dtTms_bounds A).1; have hTmss := dtTms_sum_le A
                  have hsz4 : b₄.size = b₃.size + Sstar.size BDKLKForm.size :=
                    b₃.push_size _ hfinv _
                  have hsz2 : b₂.size = b.size + S₁'.size BDKLKForm.size +
                      S₂'.size BDKLKForm.size := by
                    dsimp only [b₂]; rw [b₁.push_size _ hv2 hp2]
                    dsimp only [b₁]; rw [b.push_size _ hv1 hp1]; rfl
                  set sa := ((dtSeqTo1LK S).ant.map BDKLKForm.size).sum
                  set sb := ((dtSeqTo1LK S).suc.map BDKLKForm.size).sum
                  set st := ((dtTms A).map BDKLKForm.size).sum
                  set sc := ((dtCls A).map BDKLKForm.size).sum
                  have hS4 : (sa + sb + 1) + (st + (sa + sb + 1)) + (sc + (sa + sb + 1)) +
                      (dtTms A).length * (((dtCls A).length + 1) *
                        (12 * A.size ^ 2 + sc + st + (sa + sb + 1)) + (st + (sa + sb + 1))) ≤
                      80 * (M + 2) ^ 4 := by
                    have hM2 : M ^ 2 ≤ (M + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
                    have hA2 : A.size ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hAsz_le 2
                    have hS2 : (S.size DTForm.size) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left hSM 2
                    have hss' : sa + sb + 1 ≤ 2 * (S.size DTForm.size) ^ 2 := by
                      simpa [BDKSeq.size, sa, sb] using hSszS
                    have h23 : (M + 2) ^ 2 ≤ (M + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
                    have h34 : (M + 2) ^ 3 ≤ (M + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
                    have h2 : ((dtCls A).length + 1) * (12 * A.size ^ 2 + sc + st + (sa + sb + 1)) ≤
                        18 * (M + 2) ^ 3 := by
                      calc _ ≤ (M + 2) * (18 * (M + 2) ^ 2) := Nat.mul_le_mul (by omega) (by omega)
                        _ = 18 * (M + 2) ^ 3 := by ring
                    have h4 : (dtTms A).length * (((dtCls A).length + 1) *
                        (12 * A.size ^ 2 + sc + st + (sa + sb + 1)) + (st + (sa + sb + 1))) ≤
                        24 * (M + 2) ^ 4 := by
                      calc _ ≤ (M + 2) * (24 * (M + 2) ^ 3) := Nat.mul_le_mul (by omega) (by omega)
                        _ = 24 * (M + 2) ^ 4 := by ring
                    omega
                  simp only [S₁', S₂', Sstar, BDKSeq.size, List.map_append, List.sum_append]
                    at hsz2 hsz₃ hsz4
                  change b₄.size ≤ b.size + 80 * (M + 2) ^ 4
                  have hring : b.size + (sa + (st + sb) + 1) + ((sc + sa) + sb + 1) +
                      (dtTms A).length * (((dtCls A).length + 1) *
                        (12 * A.size ^ 2 + sc + st + sa + sb + 1) + (st + sa + sb + 1)) +
                      (sa + sb + 1) =
                      b.size + ((sa + sb + 1) + (st + (sa + sb + 1)) + (sc + (sa + sb + 1)) +
                        (dtTms A).length * (((dtCls A).length + 1) *
                          (12 * A.size ^ 2 + sc + st + (sa + sb + 1)) + (st + (sa + sb + 1)))) := by
                    ring
                  omega
                · refine hpush (.struct (idxMap i₁) (dtSeqTo1LK S)) ?_ rfl
                  have hm1 := hmap i₁ S₁ h1; dsimp only [LKBuf.seqAt] at hm1
                  simp only [BDKSepLKStep.isValid, hm1]
                  simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK]
                  exact ⟨fun D hD => by obtain ⟨X, hX, hDX⟩ := List.mem_flatMap.mp hD
                                        exact List.mem_flatMap.mpr ⟨X, hv.1.1.1 X hX, hDX⟩,
                    fun C hC => by obtain ⟨Y, hY, hCY⟩ := List.mem_flatMap.mp hC
                                   rcases List.mem_cons.mp (hv.1.1.2 Y hY) with rfl | hYs
                                   · exact absurd hY hA1
                                   · exact List.mem_flatMap.mpr ⟨Y, hYs, hCY⟩⟩
  have hloop : ∀ (ss : List (LDTStep n)) (prev : List (BDKSeq (DTForm n)))
      (b : LKBuf n BDKLKForm.isDepth1) (idxMap : Nat → Nat),
      ldtStepsValid prev ss = true →
      (∀ S ∈ prev, S.size DTForm.size ≤ M) →
      (∀ s ∈ ss, s.sequent.size DTForm.size ≤ M) →
      (∀ i S, prev[i]? = some S → b.seqAt (idxMap i) = some (dtSeqTo1LK S)) →
      ∀ (hne : ss ≠ []),
      ∃ b' : LKBuf n BDKLKForm.isDepth1, ∃ hne' : b'.steps ≠ [],
        (b'.steps.getLast hne').sequent = dtSeqTo1LK (ss.getLast hne).sequent ∧
        b'.size ≤ b.size + 80 * ss.length * (M + 2) ^ 4 := by
    intro ss; induction ss with
    | nil => intro _ _ _ _ _ _ _ hne; exact absurd rfl hne
    | cons s rest ih =>
        intro prev b idxMap hv hprevM hssM hmap _
        simp only [ldtStepsValid, Bool.and_eq_true] at hv
        obtain ⟨b₁, idxNew, hmapOld, hnew, ⟨hne₁, hlast₁⟩, hsz₁⟩ :=
          hstep prev b idxMap s hv.1 hprevM (hssM s List.mem_cons_self) hmap
        cases rest with
        | nil =>
            refine ⟨b₁, hne₁, hlast₁, ?_⟩
            simp only [List.length_singleton, Nat.mul_one]; exact hsz₁
        | cons r rs =>
            let idxMap₁ : Nat → Nat := fun j => if j = prev.length then idxNew else idxMap j
            have hmap₁ := extendIdxMap prev s.sequent idxMap idxNew b₁.seqAt dtSeqTo1LK hmapOld hnew
            obtain ⟨b₂, hne₂, hlast₂, hsz₂⟩ :=
              ih (prev ++ [s.sequent]) b₁ idxMap₁ hv.2
                (fun S hS => by
                  rcases List.mem_append.mp hS with h1 | h2
                  · exact hprevM S h1
                  · obtain rfl := List.mem_singleton.mp h2; exact hssM s List.mem_cons_self)
                (fun x hx => hssM x (List.mem_cons_of_mem _ hx)) hmap₁ (List.cons_ne_nil r rs)
            refine ⟨b₂, hne₂, by simpa using hlast₂, ?_⟩
            simp only [List.length_cons] at hsz₂ ⊢
            have hring : 80 * (rs.length + 1 + 1) * (M + 2) ^ 4 =
                80 * (M + 2) ^ 4 + 80 * (rs.length + 1) * (M + 2) ^ 4 := by ring
            omega
  have hM : ∀ s ∈ π.steps, s.sequent.size DTForm.size ≤ M :=
    fun _ hs => list_mem_size_le_sum (fun x : LDTStep n => x.sequent.size DTForm.size) hs
  obtain ⟨b', hne', hlast', hsz'⟩ := hloop π.steps [] ⟨[], rfl, rfl⟩ (fun _ => 0) π.valid
    (fun _ h => nomatch h) hM (fun _ _ h => by cases h) π.nonempty
  refine ⟨{ steps := b'.steps, valid := b'.valid, nonempty := hne',
            last_eq := by rw [hlast', π.last_eq] }, b'.allP, ?_⟩
  simpa [LKBuf.size, BDKSepLKProof.size] using hsz'

/-! ## Section 3: `CNFProofSystem` Packaging & `PSimulates` / `QPSimulates` Theorems -/

/-- Sequent encoding of a CNF in `BDKSepLK` / `1-LK` / `2-LK` / `LK`: `C₁, …, Cₘ ⟹`. -/
def cnfLKSeq {n : Nat} (cnf : CNF n) : BDKSeq (BDKLKForm n) :=
  ⟨cnf.map clauseToBDKLK, []⟩

/-- Sequent encoding of a CNF in `LDT` / `Tree-LDT`: `Disj(C₁), …, Disj(Cₘ) ⟹`. -/
def cnfDTSeq {n : Nat} (cnf : CNF n) : BDKSeq (DTForm n) :=
  ⟨cnf.map dtDisj, []⟩

/-- `seqDepth1ToDT` maps `cnfLKSeq cnf` identically to `cnfDTSeq cnf`. -/
theorem seqDepth1ToDT_cnfLKSeq {n : Nat} (cnf : CNF n) :
    seqDepth1ToDT (cnfLKSeq cnf) = cnfDTSeq cnf := by
  simp only [seqDepth1ToDT, cnfLKSeq, cnfDTSeq, List.map_map, List.map_nil, BDKSeq.mk.injEq,
    and_true]
  exact List.map_congr_left (fun C _ => depth1ToDT_clauseToBDKLK C)

/-- Semantic soundness of `cnfLKSeq`: validity implies CNF unsatisfiability. -/
theorem unsat_of_cnfLKSeq_valid {n : Nat} {cnf : CNF n}
    (h : (cnfLKSeq cnf).Valid BDKLKForm.eval) : cnf.Unsatisfiable := by
  intro ρ; cases hsat : cnf.eval ρ with
  | false => rfl
  | true =>
      have hρ := h ρ
      simp only [BDKSeq.eval, cnfLKSeq, List.any_nil, Bool.or_false, List.any_eq_true,
        Bool.not_eq_true'] at hρ
      obtain ⟨F, hF, hFf⟩ := hρ; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hF
      rw [eval_clauseToBDKLK] at hFf
      have hCt := (List.all_eq_true.mp hsat) C hC; rw [hFf] at hCt; cases hCt

/-- Semantic soundness of `cnfDTSeq`: validity implies CNF unsatisfiability. -/
theorem unsat_of_cnfDTSeq_valid {n : Nat} {cnf : CNF n}
    (h : (cnfDTSeq cnf).Valid DTForm.eval) : cnf.Unsatisfiable := by
  intro ρ; cases hsat : cnf.eval ρ with
  | false => rfl
  | true =>
      have hρ := h ρ
      simp only [BDKSeq.eval, cnfDTSeq, List.any_nil, Bool.or_false, List.any_eq_true,
        Bool.not_eq_true'] at hρ
      obtain ⟨A, hA, hAf⟩ := hρ; obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
      rw [eval_dtDisj] at hAf
      have hCt := (List.all_eq_true.mp hsat) C hC
      simp only [Clause.eval] at hCt; rw [hAf] at hCt; cases hCt

/-- Every formula in `cnfLKSeq cnf` is depth-1 (`isDepth1 = true`). -/
theorem cnfLKSeq_isDepth1 {n : Nat} (cnf : CNF n) :
    (cnfLKSeq cnf).allForm BDKLKForm.isDepth1 = true := by
  simp only [cnfLKSeq, BDKSeq.allForm, List.all_nil, Bool.and_true, List.all_eq_true]
  intro F hF; obtain ⟨C, _, rfl⟩ := List.mem_map.mp hF
  simp [BDKLKForm.isDepth1, isClause_clauseToBDKLK]

/-- Linear size bound on `cnfLKSeq cnf` in terms of `cnfSize cnf`. -/
theorem cnfLKSeq_size_le {n : Nat} : ∀ (cnf : CNF n),
    (cnfLKSeq cnf).size BDKLKForm.size ≤ 2 * cnfSize cnf + 1
  | [] => by simp [cnfLKSeq, BDKSeq.size, cnfSize]
  | C :: cs => by
      have ih := cnfLKSeq_size_le cs; have hC := size_clauseToBDKLK_le C
      simp only [cnfLKSeq, BDKSeq.size, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, cnfSize] at ih ⊢; omega

/-- Linear size bound on `cnfDTSeq cnf` in terms of `cnfSize cnf`. -/
theorem cnfDTSeq_size_le {n : Nat} : ∀ (cnf : CNF n),
    (cnfDTSeq cnf).size DTForm.size ≤ 2 * cnfSize cnf + 1
  | [] => by simp [cnfDTSeq, BDKSeq.size, cnfSize]
  | C :: cs => by
      have ih := cnfDTSeq_size_le cs; have hC := dtDisj_size_le C
      simp only [cnfDTSeq, BDKSeq.size, List.map_cons, List.sum_cons, List.map_nil,
        List.sum_nil, cnfSize] at ih ⊢; omega

/-- Every clause `D ∈ dtCls (dtDisj C)` is derivable from `clauseToBDKLK C` by a small cut-free
`Tree-1-LK` proof of size `≤ 12 * (C.length + 1) ^ 2`. -/
theorem tree1LK_clause_to_dtCls {n : Nat} :
    ∀ (C : Clause n) (D : BDKLKForm n), D ∈ dtCls (dtDisj C) →
      ∃ g : TreeBDKLK n, g.isValid = true ∧ g.allForm BDKLKForm.isDepth1 = true ∧
        g.sequent = ⟨[clauseToBDKLK C], [D]⟩ ∧ g.size ≤ 12 * (C.length + 1) ^ 2
  | [], D, hD => by
      simp only [dtDisj, dtCls, List.mem_singleton] at hD; subst hD
      exact ⟨.axFalse ⟨[.const false], [.const false]⟩, by simp [TreeBDKLK.isValid],
        by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth1, BDKLKForm.isClause], rfl,
        by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | [p], D, hD => by
      simp only [dtDisj, dtCls, List.mem_singleton] at hD; subst hD
      exact ⟨.axId p ⟨[.atom p], [.atom p]⟩, by simp [TreeBDKLK.isValid],
        by simp [TreeBDKLK.allForm, BDKSeq.allForm, BDKLKForm.isDepth1, BDKLKForm.isClause], rfl,
        by simp [TreeBDKLK.size, BDKSeq.size, BDKLKForm.size]⟩
  | p :: q :: ps, D, hD => by
      simp only [dtDisj, dtCls, List.map_cons, List.map_nil, List.mem_append, List.mem_map,
        List.mem_singleton] at hD
      have hCp : (clauseToBDKLK (p :: q :: ps)).isDepth1 = true := by
        simp [BDKLKForm.isDepth1, isClause_clauseToBDKLK]
      have hCeq : clauseToBDKLK (p :: q :: ps) = .or (.atom p) (clauseToBDKLK (q :: ps)) := by
        simp [clauseToBDKLK, lkOrList]
      have hCsz := size_clauseToBDKLK_le (p :: q :: ps)
      rcases hD with ⟨D', hD', rfl⟩ | rfl
      · obtain ⟨g, hvg, hag, hseqg, hszg⟩ := tree1LK_clause_to_dtCls (q :: ps) D' hD'
        have hD'c := dtCls_isClause (dtDisj (q :: ps)) D' hD'
        have hD'sz : D'.size ≤ 2 * (dtDisj (q :: ps)).size := (dtCls_bounds _).2 D' hD'
        have hdtps := dtDisj_size_le (q :: ps)
        let S₁ : BDKSeq (BDKLKForm n) := ⟨[clauseToBDKLK (p :: q :: ps)], [.atom p, D']⟩
        let t₁ := TreeBDKLK.orL (.axId p ⟨[.atom p], [.atom p]⟩) g (.atom p)
          (clauseToBDKLK (q :: ps)) S₁
        let t₂ := TreeBDKLK.orR t₁ (.atom p) D' ⟨[clauseToBDKLK (p :: q :: ps)], [.or (.atom p) D']⟩
        refine ⟨t₂, ?_, ?_, rfl, ?_⟩
        · apply TreeBDKLK.isValid_orR
          · apply TreeBDKLK.isValid_orL (by simp [TreeBDKLK.isValid]) hvg
              (by dsimp only [S₁]; rw [hCeq]; exact List.mem_cons_self)
            · intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
            · intro Y hY; obtain rfl := List.mem_singleton.mp hY; exact List.mem_cons_self
            · rw [hseqg]; intro X hX; obtain rfl := List.mem_singleton.mp hX; exact List.mem_cons_self
            · rw [hseqg]; intro Y hY; obtain rfl := List.mem_singleton.mp hY
              exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self
          · intro _ h; exact h
          · intro Y hY; simp only [t₁, TreeBDKLK.sequent, S₁, List.mem_cons] at hY ⊢; tauto
        · simp only [t₂, t₁, S₁, TreeBDKLK.allForm, hag, BDKSeq.allForm, List.all_cons,
            List.all_nil, BDKLKForm.isDepth1, BDKLKForm.isClause, isClause_clauseToBDKLK, hD'c,
            Bool.true_or, Bool.and_self]
        · simp only [t₂, t₁, S₁, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, BDKLKForm.size, List.length_cons] at hCsz hdtps hszg ⊢
          have hexp : 12 * (ps.length + 1 + 1 + 1) ^ 2 =
              12 * (ps.length + 1 + 1) ^ 2 + 24 * (ps.length + 1 + 1) + 12 := by ring
          omega
      · let S₁ : BDKSeq (BDKLKForm n) :=
          ⟨[clauseToBDKLK (p :: q :: ps)], [.atom (negLit p), .atom p]⟩
        let t := TreeBDKLK.orR (.axEM (negLit p) S₁) (.atom (negLit p)) (.atom p)
          ⟨[clauseToBDKLK (p :: q :: ps)], [.or (.atom (negLit p)) (.atom p)]⟩
        refine ⟨t, ?_, ?_, rfl, ?_⟩
        · dsimp only [t]
          apply TreeBDKLK.isValid_orR (by simp [TreeBDKLK.isValid, S₁, negLit_negLit])
            List.mem_cons_self
          · intro _ h; exact h
          · intro Y hY; simp only [TreeBDKLK.sequent, S₁, List.mem_cons] at hY ⊢; tauto
        · simp only [t, S₁, TreeBDKLK.allForm, BDKSeq.allForm, List.all_cons, List.all_nil,
            BDKLKForm.isDepth1, BDKLKForm.isClause, isClause_clauseToBDKLK, Bool.true_or,
            Bool.and_self]
        · simp only [t, S₁, TreeBDKLK.size, BDKSeq.size, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, BDKLKForm.size, List.length_cons] at hCsz ⊢
          have hsq : ps.length + 2 ≤ (ps.length + 1 + 1 + 1) ^ 2 := by nlinarith
          omega

/-- DAG-like `LDT` packaged as a sound `CNFProofSystem`. -/
def ldtCNFSystem : CNFProofSystem where
  Proof := fun cnf => LDTProof (cnfDTSeq cnf)
  size := fun π => π.size
  sound := fun π => unsat_of_cnfDTSeq_valid (ldt_sound π)

/-- Valid tree-like `LDT` proof bundled with its validity witness. -/
structure ValidTreeLDT {n : Nat} (goal : BDKSeq (DTForm n)) where
  tree : TreeLDT n
  valid : tree.isValid = true
  sequent_eq : tree.sequent = goal

/-- Tree-like `Tree-LDT` packaged as a sound `CNFProofSystem`. -/
def treeLDTCNFSystem : CNFProofSystem where
  Proof := fun cnf => ValidTreeLDT (cnfDTSeq cnf)
  size := fun π => π.tree.size
  sound := fun π => unsat_of_cnfDTSeq_valid (by rw [← π.sequent_eq]; exact π.tree.sound π.valid)

/-- Valid depth-restricted DAG `BDKSepLK` proof bundled with its formula-class invariant. -/
structure RestrictedBDKLKProof {n : Nat} (P : BDKLKForm n → Bool) (goal : BDKSeq (BDKLKForm n)) where
  proof : BDKSepLKProof goal
  allP : proof.steps.all (fun s => s.sequent.allForm P) = true

/-- Valid depth-restricted tree-like `TreeBDKLK` proof. -/
structure RestrictedTreeBDKLK {n : Nat} (P : BDKLKForm n → Bool) (goal : BDKSeq (BDKLKForm n)) where
  tree : TreeBDKLK n
  valid : tree.isValid = true
  allP : tree.allForm P = true
  sequent_eq : tree.sequent = goal

/-- DAG-like `1-LK` packaged as a sound `CNFProofSystem`. -/
def lk1CNFSystem : CNFProofSystem where
  Proof := fun cnf => RestrictedBDKLKProof BDKLKForm.isDepth1 (cnfLKSeq cnf)
  size := fun π => π.proof.size
  sound := fun π => unsat_of_cnfLKSeq_valid (bdkLK_sound π.proof)

/-- Tree-like `Tree-1-LK` packaged as a sound `CNFProofSystem`. -/
def treeLK1CNFSystem : CNFProofSystem where
  Proof := fun cnf => RestrictedTreeBDKLK BDKLKForm.isDepth1 (cnfLKSeq cnf)
  size := fun π => π.tree.size
  sound := fun π => unsat_of_cnfLKSeq_valid (by rw [← π.sequent_eq]; exact π.tree.sound π.valid)

/-- Unrestricted DAG-like Gentzen `LK` packaged as a sound `CNFProofSystem`. -/
def lkCNFSystem : CNFProofSystem where
  Proof := fun cnf => BDKSepLKProof (cnfLKSeq cnf)
  size := fun π => π.size
  sound := fun π => unsat_of_cnfLKSeq_valid (bdkLK_sound π)

/-- **Theorem 3.9(a) (`CNFProofSystem` form): `Tree-1-LK ≤_p Tree-LDT`.** -/
theorem treeLDT_p_simulates_treeLK1 : PSimulates treeLDTCNFSystem treeLK1CNFSystem := by
  refine ⟨120, 3, fun {n cnf} π => ?_⟩
  obtain ⟨u, hvu, hsequ, hszu⟩ := tree1LK_to_treeLDT π.tree π.valid π.allP
  refine ⟨⟨u, hvu, by rw [hsequ, π.sequent_eq, seqDepth1ToDT_cnfLKSeq]⟩, ?_⟩
  dsimp only [treeLDTCNFSystem, treeLK1CNFSystem]
  calc u.size ≤ 120 * π.tree.size * (π.tree.size + 2) ^ 2 := hszu
    _ ≤ 120 * (π.tree.size + cnfSize cnf + n + 2) *
        (π.tree.size + cnfSize cnf + n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 120 (by omega)) (Nat.pow_le_pow_left (by omega) 2)
    _ = 120 * (π.tree.size + cnfSize cnf + n + 2) ^ 3 := by ring

/-- **Theorem 3.9(b) (`CNFProofSystem` form): `1-LK ≤_p LDT`.** -/
theorem ldt_p_simulates_lk1 : PSimulates ldtCNFSystem lk1CNFSystem := by
  refine ⟨120, 3, fun {n cnf} π => ?_⟩
  obtain ⟨p', hsz'⟩ := dag1LK_to_dagLDT π.proof π.allP
  refine ⟨{ steps := p'.steps, valid := p'.valid, nonempty := p'.nonempty,
            last_eq := by rw [p'.last_eq, seqDepth1ToDT_cnfLKSeq] }, ?_⟩
  dsimp only [ldtCNFSystem, lk1CNFSystem, LDTProof.size] at hsz' ⊢
  calc (p'.steps.map (fun s => s.sequent.size DTForm.size)).sum
      ≤ 120 * π.proof.size * (π.proof.size + 2) ^ 2 := hsz'
    _ ≤ 120 * (π.proof.size + cnfSize cnf + n + 2) *
        (π.proof.size + cnfSize cnf + n + 2) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 120 (by omega)) (Nat.pow_le_pow_left (by omega) 2)
    _ = 120 * (π.proof.size + cnfSize cnf + n + 2) ^ 3 := by ring

private theorem cnf_bridge_bounds {n : Nat} (cnf : CNF n) (S : Nat) (hS : cnfSize cnf + 2 ≤ S) :
    let Ds := (cnf.map dtDisj).flatMap dtCls
    let Γ := cnf.map clauseToBDKLK
    Ds.length ≤ (Ds.map BDKLKForm.size).sum ∧
    (Ds.map BDKLKForm.size).sum ≤ 8 * S ^ 2 ∧
    (Γ.map BDKLKForm.size).sum ≤ 2 * S ∧
    Ds.length * (12 * (cnfSize cnf + 1) ^ 2 + (Ds.map BDKLKForm.size).sum +
      (Γ.map BDKLKForm.size).sum + 1) ≤ 184 * S ^ 4 := by
  intro Ds Γ
  have hDs_len : Ds.length ≤ (Ds.map BDKLKForm.size).sum := by
    have : ∀ xs : List (BDKLKForm n), xs.length ≤ (xs.map BDKLKForm.size).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons x xs ih =>
          have hx : 1 ≤ x.size := by cases x <;> simp [BDKLKForm.size]
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact this Ds
  have hDs_sum : (Ds.map BDKLKForm.size).sum ≤ 8 * S ^ 2 := by
    have h1 := Nat.le_trans (dtSeqTo1LK_size_le (cnfDTSeq cnf))
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (cnfDTSeq_size_le cnf) 2))
    simp only [dtSeqTo1LK, cnfDTSeq, BDKSeq.size, List.flatMap_nil, List.map_nil, List.sum_nil] at h1
    have h2 : (2 * cnfSize cnf + 1) ^ 2 ≤ (2 * S) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : 2 * (2 * S) ^ 2 = 8 * S ^ 2 := by ring
    dsimp only [Ds]; omega
  have hΓ_sum : (Γ.map BDKLKForm.size).sum ≤ 2 * S := by
    have h1 := cnfLKSeq_size_le cnf
    simp only [cnfLKSeq, BDKSeq.size, List.map_nil, List.sum_nil] at h1; dsimp only [Γ]; omega
  refine ⟨hDs_len, hDs_sum, hΓ_sum, ?_⟩
  have h1 : 12 * (cnfSize cnf + 1) ^ 2 + (Ds.map BDKLKForm.size).sum +
      (Γ.map BDKLKForm.size).sum + 1 ≤ 23 * S ^ 2 := by
    have := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (show cnfSize cnf + 1 ≤ S by omega) 2)
    have : S ≤ S ^ 2 := by nlinarith
    omega
  calc Ds.length * (12 * (cnfSize cnf + 1) ^ 2 + (Ds.map BDKLKForm.size).sum +
        (Γ.map BDKLKForm.size).sum + 1)
      ≤ (8 * S ^ 2) * (23 * S ^ 2) := Nat.mul_le_mul (by omega) h1
    _ = 184 * S ^ 4 := by ring

private theorem ldtSteps_length_le_size {n : Nat} :
    ∀ (ss : List (LDTStep n)), ss.length ≤ (ss.map (fun s => s.sequent.size DTForm.size)).sum
  | [] => by simp
  | s :: rest => by
      have ih := ldtSteps_length_le_size rest
      have hs : 1 ≤ s.sequent.size DTForm.size := by simp [BDKSeq.size]
      simp only [List.length_cons, List.map_cons, List.sum_cons]; omega

private theorem treeLDT_nodes_le_size {n : Nat} : ∀ (t : TreeLDT n), t.nodes ≤ t.size
  | .axId _ S | .axEM _ S | .axContra _ S | .axFalse S | .axTrue S => by
      simp [TreeLDT.nodes, TreeLDT.size, BDKSeq.size]
  | .struct t S => by
      have := treeLDT_nodes_le_size t; have : 1 ≤ S.size DTForm.size := by simp [BDKSeq.size]
      simp [TreeLDT.nodes, TreeLDT.size]; omega
  | .cut t₁ t₂ _ S | .decL t₁ t₂ _ _ _ S | .decR t₁ t₂ _ _ _ S => by
      have := treeLDT_nodes_le_size t₁; have := treeLDT_nodes_le_size t₂
      have : 1 ≤ S.size DTForm.size := by simp [BDKSeq.size]
      simp [TreeLDT.nodes, TreeLDT.size]; omega

/-- **Theorem 3.10(b) (`CNFProofSystem` form): `LDT ≤_p 1-LK`.** -/
theorem lk1_p_simulates_ldt : PSimulates lk1CNFSystem ldtCNFSystem := by
  refine ⟨200, 5, fun {n cnf} π => ?_⟩
  obtain ⟨p1, hd1, hsz₁⟩ := dagLDT_to_dag1LK π
  let b₀ : LKBuf n BDKLKForm.isDepth1 := ⟨p1.steps, p1.valid, hd1⟩
  have hlast0 : b₀.seqAt (b₀.steps.length - 1) = some (dtSeqTo1LK (cnfDTSeq cnf)) := by
    dsimp only [LKBuf.seqAt, b₀]
    rw [List.getElem?_map, List.getElem?_eq_getElem (by
      have := List.length_pos_of_ne_nil p1.nonempty; omega)]
    rw [Option.map_some, ← List.getLast_eq_getElem p1.nonempty, p1.last_eq]
  let Ds := (cnf.map dtDisj).flatMap dtCls; let Γ := cnf.map clauseToBDKLK
  have hΓd1 : Γ.all BDKLKForm.isDepth1 = true := by
    simpa [cnfLKSeq, BDKSeq.allForm, Γ] using cnfLKSeq_isDepth1 cnf
  have hDsd1 : ∀ D ∈ Ds, D.isDepth1 = true := by
    intro D hD; obtain ⟨A, _, hDA⟩ := List.mem_flatMap.mp hD
    simp [BDKLKForm.isDepth1, dtCls_isClause A D hDA]
  have hweakv : (BDKSepLKStep.struct (b₀.steps.length - 1) ⟨Ds ++ Γ, []⟩).isValid
      (b₀.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hlast0
    simp only [BDKSepLKStep.isValid, hlast0]
    simp only [Bool.and_eq_true, listSubBool_eq_true_iff, dtSeqTo1LK, cnfDTSeq, Ds]
    exact ⟨fun D hD => List.mem_append_left _ hD, fun _ h => by cases h⟩
  have hweakp : (BDKSeq.mk (Ds ++ Γ) []).allForm BDKLKForm.isDepth1 = true := by
    simp only [BDKSeq.allForm, List.all_append, List.all_nil, hΓd1, Bool.and_true, List.all_eq_true]
    exact hDsd1
  let b₁ := b₀.push (.struct (b₀.steps.length - 1) ⟨Ds ++ Γ, []⟩) hweakv hweakp
  obtain ⟨b₂, idx₂, _, hseq₂, hsz₂⟩ :=
    lkBuf_cutList_mem (B := 12 * (cnfSize cnf + 1) ^ 2) Ds Γ [] b₁ b₀.steps.length hΓd1 rfl
      hDsd1 (b₀.push_new _ hweakv hweakp) (fun D hD => by
        obtain ⟨A, hA, hDA⟩ := List.mem_flatMap.mp hD
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
        obtain ⟨g, hvg, hag, hseqg, hszg⟩ := tree1LK_clause_to_dtCls C D hDA
        have hClen : C.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hC
        have hsq := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (show C.length + 1 ≤ cnfSize cnf + 1
          by omega) 2)
        exact ⟨clauseToBDKLK C, List.mem_map_of_mem hC, g, hvg, hag, hseqg, by omega⟩)
  have hfinv : (BDKSepLKStep.struct idx₂ (cnfLKSeq cnf)).isValid
      (b₂.steps.map BDKSepLKStep.sequent) = true := by
    dsimp only [LKBuf.seqAt] at hseq₂
    simp only [BDKSepLKStep.isValid, hseq₂]
    simp only [Bool.and_eq_true, listSubBool_eq_true_iff, cnfLKSeq, Γ]
    exact ⟨fun _ h => h, fun _ h => h⟩
  let b₃ := b₂.push (.struct idx₂ (cnfLKSeq cnf)) hfinv (cnfLKSeq_isDepth1 cnf)
  refine ⟨⟨{ steps := b₃.steps, valid := b₃.valid, nonempty := by simp [b₃, LKBuf.push],
             last_eq := by simp [b₃, LKBuf.push, BDKSepLKStep.sequent] }, b₃.allP⟩, ?_⟩
  dsimp only [lk1CNFSystem, ldtCNFSystem]
  set S := π.size + cnfSize cnf + n + 2
  have hlen : π.steps.length ≤ S := by
    have : π.steps.length ≤ π.size := ldtSteps_length_le_size π.steps
    omega
  have hπ1 : p1.size ≤ 80 * S ^ 5 := by
    calc p1.size ≤ 80 * π.steps.length * (π.size + 2) ^ 4 := hsz₁
      _ ≤ 80 * S * S ^ 4 := Nat.mul_le_mul (Nat.mul_le_mul_left 80 hlen)
          (Nat.pow_le_pow_left (by omega) 4)
      _ = 80 * S ^ 5 := by ring
  obtain ⟨_, hDs_sum, hΓ_sum, hprod⟩ := cnf_bridge_bounds cnf S (by omega)
  have hS25 : S ^ 2 ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hS15 : S ≤ S ^ 5 := by
    calc S = S ^ 1 := (Nat.pow_one S).symm
      _ ≤ S ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have h45 : 184 * S ^ 4 ≤ 92 * S ^ 5 := by
    calc 184 * S ^ 4 = 92 * 2 * S ^ 4 := by ring
      _ ≤ 92 * S * S ^ 4 := Nat.mul_le_mul_right _ (by omega)
      _ = 92 * S ^ 5 := by ring
  have hb3sz : b₃.size = b₂.size + (cnfLKSeq cnf).size BDKLKForm.size :=
    b₂.push_size _ hfinv _
  have hb1sz : b₁.size = b₀.size + ((Ds.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum + 1) := by
    dsimp only [b₁]; rw [b₀.push_size _ hweakv hweakp]
    simp only [BDKSepLKStep.sequent, BDKSeq.size, List.map_append, List.sum_append, List.map_nil,
      List.sum_nil, Nat.add_zero]
  have hcsz := cnfLKSeq_size_le cnf
  change b₃.size ≤ 200 * S ^ 5
  simp only [LKBuf.size, b₀, List.map_nil, List.sum_nil, Nat.add_zero] at hb1sz hb3sz hsz₂ ⊢
  dsimp only [BDKSepLKProof.size] at hπ1; dsimp only [Ds, Γ] at hb1sz hsz₂
  omega

/-- **Theorem 3.10(a) (`CNFProofSystem` form): `Tree-LDT ≤_{qp} Tree-1-LK`.** -/
theorem treeLK1_qp_simulates_treeLDT : QPSimulates treeLK1CNFSystem treeLDTCNFSystem := by
  refine ⟨2, 12, 2, by omega, fun {n cnf} π => ?_⟩
  obtain ⟨u, hvu, hau, hsequ, hszu⟩ := treeLDT_to_tree1LK π.tree.size π.tree π.valid (Nat.le_refl _)
  let Ds := (cnf.map dtDisj).flatMap dtCls; let Γ := cnf.map clauseToBDKLK
  have hΓd1 : Γ.all BDKLKForm.isDepth1 = true := by
    simpa [cnfLKSeq, BDKSeq.allForm, Γ] using cnfLKSeq_isDepth1 cnf
  have hDsd1 : ∀ D ∈ Ds, D.isDepth1 = true := by
    intro D hD; obtain ⟨A, _, hDA⟩ := List.mem_flatMap.mp hD
    simp [BDKLKForm.isDepth1, dtCls_isClause A D hDA]
  let u₁ := TreeBDKLK.struct u ⟨Ds ++ Γ, []⟩
  have hvu₁ : u₁.isValid = true := TreeBDKLK.isValid_struct hvu
    (by rw [hsequ, π.sequent_eq]; intro D hD; exact List.mem_append_left _ hD)
    (by rw [hsequ, π.sequent_eq]; intro C hC; simp [dtSeqTo1LK, cnfDTSeq] at hC)
  have hau₁ : u₁.allForm BDKLKForm.isDepth1 = true := by
    simp only [u₁, TreeBDKLK.allForm, hau, BDKSeq.allForm, List.all_append, List.all_nil, hΓd1,
      Bool.and_true, Bool.true_and, List.all_eq_true]
    exact hDsd1
  obtain ⟨u₂, hvu₂, hau₂, hsequ₂, hszu₂⟩ :=
    tree1LK_cutList_mem (B := 12 * (cnfSize cnf + 1) ^ 2) Ds Γ [] u₁ hvu₁ hau₁ hΓd1 rfl hDsd1 rfl
      (fun D hD => by
        obtain ⟨A, hA, hDA⟩ := List.mem_flatMap.mp hD
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hA
        obtain ⟨g, hvg, hag, hseqg, hszg⟩ := tree1LK_clause_to_dtCls C D hDA
        have hClen : C.length + 1 ≤ cnfSize cnf := length_lt_cnfSize hC
        have hsq := Nat.mul_le_mul_left 12 (Nat.pow_le_pow_left (show C.length + 1 ≤ cnfSize cnf + 1
          by omega) 2)
        exact ⟨clauseToBDKLK C, List.mem_map_of_mem hC, g, hvg, hag, hseqg, by omega⟩)
  refine ⟨⟨u₂, hvu₂, hau₂, hsequ₂⟩, ?_⟩
  dsimp only [treeLK1CNFSystem, treeLDTCNFSystem]
  set S := π.tree.size + cnfSize cnf + n + 2; set L := ceilLog2 S + 2
  have hS_pow : S ≤ 2 ^ ceilLog2 S := le_two_pow_ceilLog2 S (by omega)
  have hS_powL : S ≤ 2 ^ L := Nat.le_trans hS_pow (Nat.pow_le_pow_right (by omega) (by omega))
  have hnodes : π.tree.nodes ≤ S := by have := treeLDT_nodes_le_size π.tree; omega
  have hlog : ceilLog2 π.tree.nodes + 1 ≤ L := by have := ceilLog2_mono π.tree.nodes S hnodes; omega
  have hbase : 80 * (π.tree.size + 2) ^ 4 ≤ 2 ^ (11 * L) := by
    have h2 : (π.tree.size + 2) ^ 4 ≤ (2 ^ ceilLog2 S) ^ 4 :=
      Nat.pow_le_pow_left (Nat.le_trans (by omega) hS_pow) 4
    have h3 : (2 ^ ceilLog2 S) ^ 4 = 2 ^ (4 * ceilLog2 S) := by rw [← Nat.pow_mul, Nat.mul_comm]
    have h4 : 80 * (π.tree.size + 2) ^ 4 ≤ 2 ^ 7 * 2 ^ (4 * ceilLog2 S) :=
      Nat.mul_le_mul (by decide : 80 ≤ 2 ^ 7) (by rw [← h3]; exact h2)
    have h5 : 2 ^ 7 * 2 ^ (4 * ceilLog2 S) = 2 ^ (7 + 4 * ceilLog2 S) := (Nat.pow_add 2 _ _).symm
    exact Nat.le_trans h4 (by rw [h5]; exact Nat.pow_le_pow_right (by omega) (by dsimp [L]; omega))
  have hu_bound : u.size ≤ 2 ^ (12 * L ^ 2) := by
    have h1 : (80 * (π.tree.size + 2) ^ 4) ^ (ceilLog2 π.tree.nodes + 1) ≤ (2 ^ (11 * L)) ^ L :=
      Nat.le_trans (Nat.pow_le_pow_left hbase _)
        (Nat.pow_le_pow_right (Nat.one_le_pow _ 2 (by omega)) hlog)
    have h2 : (2 ^ (11 * L)) ^ L = 2 ^ (11 * L ^ 2) := by rw [← Nat.pow_mul]; congr 1; ring
    have h3 : u.size ≤ 2 ^ L * 2 ^ (11 * L ^ 2) :=
      Nat.le_trans hszu (Nat.mul_le_mul (Nat.le_trans hnodes hS_powL) (by rw [← h2]; exact h1))
    have h4 : 2 ^ L * 2 ^ (11 * L ^ 2) = 2 ^ (L + 11 * L ^ 2) := (Nat.pow_add 2 _ _).symm
    have h5 : L + 11 * L ^ 2 ≤ 12 * L ^ 2 := by
      have : L ≤ L ^ 2 := by nlinarith
      omega
    exact Nat.le_trans h3 (by rw [h4]; exact Nat.pow_le_pow_right (by omega) h5)
  obtain ⟨_, hDs_sum, hΓ_sum, hprod⟩ := cnf_bridge_bounds cnf S (by omega)
  have hbridge : u₁.size - u.size + Ds.length * (12 * (cnfSize cnf + 1) ^ 2 +
      (Ds.map BDKLKForm.size).sum + (Γ.map BDKLKForm.size).sum + 1) ≤ 2 ^ (12 * L ^ 2) := by
    have hS4 : S ^ 4 ≤ 2 ^ (4 * L) := by
      have := Nat.pow_le_pow_left hS_powL 4; rwa [← Nat.pow_mul, Nat.mul_comm] at this
    have hu1 : u₁.size - u.size ≤ 12 * S ^ 2 := by
      simp only [u₁, Ds, Γ, TreeBDKLK.size, BDKSeq.size, List.map_append, List.sum_append,
        List.map_nil, List.sum_nil, Nat.add_zero]
      have : S ≤ S ^ 2 := by nlinarith
      omega
    have hS24 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    have h256 : 196 * S ^ 4 ≤ 2 ^ (8 + 4 * L) := by
      rw [Nat.pow_add]; exact Nat.mul_le_mul (by decide : 196 ≤ 2 ^ 8) hS4
    have hle : 8 + 4 * L ≤ 12 * L ^ 2 := by
      have : 2 ≤ L := by dsimp [L]; omega
      nlinarith
    have := Nat.le_trans h256 (Nat.pow_le_pow_right (by omega) hle)
    dsimp only [Ds, Γ]; omega
  have hu1_ge : u.size ≤ u₁.size := by simp [u₁, TreeBDKLK.size]
  simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hszu₂
  omega

end PNP.BDK20Depth1LKSimTheorem

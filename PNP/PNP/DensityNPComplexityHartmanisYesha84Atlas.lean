/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under the Apache 2.0 or MIT license; see LICENSE for details.

Hartmanis & Yesha (1984), "Computation times of NP sets of different densities",
Theoretical Computer Science 34(1–2):17–32, doi:10.1016/0304-3975(84)90111-7.

Unified atlas module:
1. `P`-printable union closure and polynomial-time isomorphism (`P`-isomorphism) from every
   `P`-printable language to a tally language in `P`;
2. Five concrete bridges to live public `PNP` modules:
   - `PNP.FiniteAutomata` (finite support `P`-printability and compiled prefix DFAs),
   - `PNP.ComputablePeanoProof` (bounded Peano proof-existence tally languages),
   - `PNP.CKSAPTimeEqPSPACETheorem` (`APTIME = PSPACE`, `ALOGSPACE = P`, `APSPACE = EXPTIME`
     simulation bridges alongside `E = NE` density collapse),
   - `PNP.SelfReduciblePSPACE` (self-reducible `QBF` oracle non-uniformity vs. sparse census
     self-reduction),
   - `PNP.GrandBarrierSynthesis` (unconditional separations and four-barrier synthesis);
3. Unified master synthesis `hy84_complete_atlas_synthesis`.
-/

import PNP.HY84DensityAndPPrintableCore
import PNP.HY84SparseNPAndEEquivCore
import PNP.HY84SparsePPrintabilityAndSharpnessTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

namespace PNP.HY84

/-! ## Section 1: `P`-Printable Union Closure and `P`-Isomorphism to a Tally Language -/

/-- One merge step for two shortlex-sorted encoded word lists, storing state
`pairWord (pairWord rem₁ rem₂) revOut` and eliminating duplicates. -/
def progMergeStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .fstW (.var 0))
      (.letE (.unary .sndW (.var 1))
        (.letE (.unary .sndW (.var 4))
          (.ite (.unary .isNil (.var 2))
            (.ite (.unary .isNil (.var 1))
              (.var 5)
              (.binary .pairW (.binary .pairW (.const []) (.unary .sndW (.var 1)))
                (.binary .pairW (.unary .fstW (.var 1)) (.var 0))))
            (.ite (.unary .isNil (.var 1))
              (.binary .pairW (.binary .pairW (.unary .sndW (.var 2)) (.const []))
                (.binary .pairW (.unary .fstW (.var 2)) (.var 0)))
              (.letE (.unary .fstW (.var 2))
                (.letE (.unary .fstW (.var 2))
                  (.ite (.binary .eqWord (.var 1) (.var 0))
                    (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
                      (.binary .pairW (.var 1) (.var 2)))
                    (.ite (.binary .shortlexLt (.var 1) (.var 0))
                      (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
                        (.binary .pairW (.var 1) (.var 2)))
                      (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
                        (.binary .pairW (.var 0) (.var 2))))))))))))

/-- Helper: one-step length conservation when popping a word from an encoded word list. -/
theorem encodeWordList_cons_len (hd : Word) (tl : List Word) :
    (encodeWordList (hd :: tl)).length = 2 * hd.length + (encodeWordList tl).length + 1 := by
  simp [encodeWordList, pairWord_length]

/-- Nonempty-pair step of `progMergeStep` on `h₁ :: t₁` and `h₂ :: t₂`. -/
theorem evalTo_progMergeStep_cons (b : Bool) (env : List Word) (B : Nat)
    (h₁ : Word) (t₁ : List Word) (h₂ : Word) (t₂ rev : List Word)
    (hlen : (encodeWordList (h₁ :: t₁)).length + (encodeWordList (h₂ :: t₂)).length +
      (encodeWordList rev).length ≤ B)
    (hr₁p : (h₁ :: t₁).Pairwise shortlexLt) (hr₂p : (h₂ :: t₂).Pairwise shortlexLt)
    (hrevp : rev.reverse.Pairwise shortlexLt)
    (hord₁ : ∀ u ∈ rev, ∀ v ∈ h₁ :: t₁, shortlexLt u v)
    (hord₂ : ∀ u ∈ rev, ∀ v ∈ h₂ :: t₂, shortlexLt u v) :
    ∃ (r₁' r₂' rev' : List Word) (u : Nat),
      u ≤ 80 * B + 120 ∧
      r₁'.length + r₂'.length ≤ ((h₁ :: t₁).length + (h₂ :: t₂).length) - 1 ∧
      (encodeWordList r₁').length + (encodeWordList r₂').length + (encodeWordList rev').length ≤ B ∧
      r₁'.Pairwise shortlexLt ∧ r₂'.Pairwise shortlexLt ∧ rev'.reverse.Pairwise shortlexLt ∧
      (∀ u ∈ rev', ∀ v ∈ r₁', shortlexLt u v) ∧
      (∀ u ∈ rev', ∀ v ∈ r₂', shortlexLt u v) ∧
      (∀ w : Word, (w ∈ rev' ∨ w ∈ r₁' ∨ w ∈ r₂') ↔ (w ∈ rev ∨ w ∈ h₁ :: t₁ ∨ w ∈ h₂ :: t₂)) ∧
      EvalTo progMergeStep
        ([b] :: pairWord (pairWord (encodeWordList (h₁ :: t₁)) (encodeWordList (h₂ :: t₂)))
          (encodeWordList rev) :: env)
        (pairWord (pairWord (encodeWordList r₁') (encodeWordList r₂')) (encodeWordList rev')) u := by
  set er₁ := encodeWordList (h₁ :: t₁)
  set er₂ := encodeWordList (h₂ :: t₂)
  set erev := encodeWordList rev
  set p12 := pairWord er₁ er₂
  set acc := pairWord p12 erev
  set e0 := [b] :: acc :: env
  have he1 : er₁.length = 2 * h₁.length + (encodeWordList t₁).length + 1 := encodeWordList_cons_len h₁ t₁
  have he2 : er₂.length = 2 * h₂.length + (encodeWordList t₂).length + 1 := encodeWordList_cons_len h₂ t₂
  have hp12_le : p12.length ≤ 2 * B + 1 := by simp only [p12, pairWord_length]; omega
  have hacc_le : acc.length ≤ 5 * B + 3 := by simp only [acc, pairWord_length]; omega
  have hfst0 : EvalTo (.unary .fstW (.var 1)) e0 p12 (1 + (acc.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
  set e1 := p12 :: e0
  have hfst1 : EvalTo (.unary .fstW (.var 0)) e1 er₁ (1 + (p12.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e1, p12] using evalTo_unary (op := .fstW) (evalTo_var 0 e1)
  set e2 := er₁ :: e1
  have hsnd1 : EvalTo (.unary .sndW (.var 1)) e2 er₂ (1 + (p12.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e2, e1, p12] using evalTo_unary (op := .sndW) (evalTo_var 1 e2)
  set e3 := er₂ :: e2
  have hsnd0 : EvalTo (.unary .sndW (.var 4)) e3 erev (1 + (acc.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 4 e3)
  set e4 := erev :: e3
  have hne1 : er₁.isEmpty = false := by simp [er₁, encodeWordList, pairWord]
  have hne2 : er₂.isEmpty = false := by simp [er₂, encodeWordList, pairWord]
  have hnil1 : EvalTo (.unary .isNil (.var 2)) e4 [false] (1 + 1) := by
    simpa [evalWUnOp, wUnOpCost, e4, e3, e2, hne1] using evalTo_unary (op := .isNil) (evalTo_var 2 e4)
  have hnil2 : EvalTo (.unary .isNil (.var 1)) e4 [false] (1 + 1) := by
    simpa [evalWUnOp, wUnOpCost, e4, e3, hne2] using evalTo_unary (op := .isNil) (evalTo_var 1 e4)
  have hhd1 : EvalTo (.unary .fstW (.var 2)) e4 h₁ (1 + (er₁.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e4, e3, e2, er₁, encodeWordList] using
      evalTo_unary (op := .fstW) (evalTo_var 2 e4)
  set e5 := h₁ :: e4
  have hhd2 : EvalTo (.unary .fstW (.var 2)) e5 h₂ (1 + (er₂.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e5, e4, e3, er₂, encodeWordList] using
      evalTo_unary (op := .fstW) (evalTo_var 2 e5)
  set e6 := h₂ :: e5
  have heqE := evalTo_binary (op := .eqWord) (evalTo_var 1 e6) (evalTo_var 0 e6)
  have htl1 : EvalTo (.unary .sndW (.var 4)) e6 (encodeWordList t₁) (1 + (er₁.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e6, e5, e4, e3, e2, er₁, encodeWordList] using
      evalTo_unary (op := .sndW) (evalTo_var 4 e6)
  have htl2 : EvalTo (.unary .sndW (.var 3)) e6 (encodeWordList t₂) (1 + (er₂.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e6, e5, e4, e3, er₂, encodeWordList] using
      evalTo_unary (op := .sndW) (evalTo_var 3 e6)
  have hpush_pw : ∀ (x : Word), (∀ u ∈ rev, shortlexLt u x) →
      (x :: rev).reverse.Pairwise shortlexLt := by
    intro x hx
    rw [List.reverse_cons, List.pairwise_append]
    refine ⟨hrevp, by simp, fun a ha c hc => ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    exact hx a (List.mem_reverse.mp ha)
  have wrap : ∀ (res : Word) (ub : Nat),
      EvalTo
        (.ite (.binary .eqWord (.var 1) (.var 0))
          (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
            (.binary .pairW (.var 1) (.var 2)))
          (.ite (.binary .shortlexLt (.var 1) (.var 0))
            (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
              (.binary .pairW (.var 1) (.var 2)))
            (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
              (.binary .pairW (.var 0) (.var 2)))))
        e6 res ub →
      EvalTo progMergeStep e0 res
        ((1 + (acc.length + 1)) + ((1 + (p12.length + 1)) +
          ((1 + (p12.length + 1)) + ((1 + (acc.length + 1)) +
            ((1 + 1) + ((1 + 1) + ((1 + (er₁.length + 1)) +
              ((1 + (er₂.length + 1)) + ub + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1) := by
    intro res ub hb
    have hi2 := evalTo_ite_false
      (t := .binary .pairW (.binary .pairW (.unary .sndW (.var 2)) (.const []))
        (.binary .pairW (.unary .fstW (.var 2)) (.var 0)))
      hnil2 rfl (evalTo_letE hhd1 (evalTo_letE hhd2 hb))
    have hi1 := evalTo_ite_false
      (t := .ite (.unary .isNil (.var 1))
        (.var 5)
        (.binary .pairW (.binary .pairW (.const []) (.unary .sndW (.var 1)))
          (.binary .pairW (.unary .fstW (.var 1)) (.var 0))))
      hnil1 rfl hi2
    exact evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0 hi1)))
  rcases List.pairwise_cons.mp hr₁p with ⟨hh₁t₁, ht₁p⟩
  rcases List.pairwise_cons.mp hr₂p with ⟨hh₂t₂, ht₂p⟩
  by_cases heq12 : h₁ = h₂
  · subst heq12
    have hpA := evalTo_binary (op := .pairW) htl1 htl2
    have hpB := evalTo_binary (op := .pairW) (evalTo_var 1 e6) (evalTo_var 2 e6)
    have hpOut := evalTo_binary (op := .pairW) hpA hpB
    have hite3 := evalTo_ite_true
      (f := .ite (.binary .shortlexLt (.var 1) (.var 0))
        (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
          (.binary .pairW (.var 1) (.var 2)))
        (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
          (.binary .pairW (.var 0) (.var 2))))
      heqE (by simp [evalWBinOp, e6, e5]) hpOut
    have hrev' := encodeWordList_cons_len h₁ rev
    have herev_rfl : (encodeWordList rev).length = erev.length := rfl
    have hmem_eq : ∀ w : Word, (w ∈ h₁ :: rev ∨ w ∈ t₁ ∨ w ∈ t₂) ↔
        (w ∈ rev ∨ w ∈ h₁ :: t₁ ∨ w ∈ h₁ :: t₂) := by
      intro w; simp only [List.mem_cons]
      constructor
      · rintro ((rfl | h) | h | h)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inl h
        · exact Or.inr (Or.inl (Or.inr h))
        · exact Or.inr (Or.inr (Or.inr h))
      · rintro (h | (rfl | h) | (rfl | h))
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr h)
    refine ⟨t₁, t₂, h₁ :: rev, _, ?_, by simp, by omega, ht₁p, ht₂p,
      hpush_pw h₁ (fun u hu => hord₁ u hu h₁ List.mem_cons_self),
      fun u hu v hv => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hh₁t₁ v hv
        · exact hord₁ u hu' v (List.mem_cons_of_mem h₁ hv),
      fun u hu v hv => by
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact hh₂t₂ v hv
        · exact hord₂ u hu' v (List.mem_cons_of_mem h₁ hv),
      hmem_eq,
      wrap _ _ (by simpa [evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p12, er₁, er₂, erev,
        encodeWordList] using hite3)⟩
    simp only [wBinOpCost, pairWord_length] at *; omega
  · have hltE := evalTo_binary (op := .shortlexLt) (evalTo_var 1 e6) (evalTo_var 0 e6)
    by_cases hlt12 : shortlexLt h₁ h₂
    · have hpA := evalTo_binary (op := .pairW) htl1 (evalTo_var 3 e6)
      have hpB := evalTo_binary (op := .pairW) (evalTo_var 1 e6) (evalTo_var 2 e6)
      have hpOut := evalTo_binary (op := .pairW) hpA hpB
      have hite4 := evalTo_ite_true
        (f := .binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
          (.binary .pairW (.var 0) (.var 2)))
        hltE (by simp [evalWBinOp, e6, e5, shortlexLtBool, shortlexLt] at hlt12 ⊢; exact hlt12) hpOut
      have hite3 := evalTo_ite_false
        (t := .binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
          (.binary .pairW (.var 1) (.var 2)))
        heqE (by simp [evalWBinOp, e6, e5, beq_false_of_ne heq12]) hite4
      have hrev' := encodeWordList_cons_len h₁ rev
      have herev_rfl : (encodeWordList rev).length = erev.length := rfl
      have her2_rfl : (encodeWordList (h₂ :: t₂)).length = er₂.length := rfl
      have hmem_eq : ∀ w : Word, (w ∈ h₁ :: rev ∨ w ∈ t₁ ∨ w ∈ h₂ :: t₂) ↔
          (w ∈ rev ∨ w ∈ h₁ :: t₁ ∨ w ∈ h₂ :: t₂) := by
        intro w; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | h) | h | h)
          · exact Or.inr (Or.inl (Or.inl rfl))
          · exact Or.inl h
          · exact Or.inr (Or.inl (Or.inr h))
          · exact Or.inr (Or.inr h)
        · rintro (h | (rfl | h) | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      refine ⟨t₁, h₂ :: t₂, h₁ :: rev, _, ?_, by simp; omega, by omega, ht₁p,
        List.pairwise_cons.mpr ⟨hh₂t₂, ht₂p⟩,
        hpush_pw h₁ (fun u hu => hord₁ u hu h₁ List.mem_cons_self),
        fun u hu v hv => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hh₁t₁ v hv
          · exact hord₁ u hu' v (List.mem_cons_of_mem h₁ hv),
        fun u hu v hv => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact hlt12
            · exact Nat.lt_trans hlt12 (hh₂t₂ v hv')
          · exact hord₂ u hu' v hv,
        hmem_eq,
        wrap _ _ (by simpa [evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p12, er₁, er₂, erev,
          encodeWordList] using hite3)⟩
      simp only [wBinOpCost, pairWord_length] at *; omega
    · have hlt21 : shortlexLt h₂ h₁ := by
        unfold shortlexLt at hlt12 ⊢
        have hne_d : dyadic h₁ ≠ dyadic h₂ := fun hd => heq12 (dyadic_injective hd)
        omega
      have hpA := evalTo_binary (op := .pairW) (evalTo_var 4 e6) htl2
      have hpB := evalTo_binary (op := .pairW) (evalTo_var 0 e6) (evalTo_var 2 e6)
      have hpOut := evalTo_binary (op := .pairW) hpA hpB
      have hite4 := evalTo_ite_false
        (t := .binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
          (.binary .pairW (.var 1) (.var 2)))
        hltE (by simp [evalWBinOp, e6, e5, shortlexLtBool, shortlexLt] at hlt12 ⊢; exact hlt12) hpOut
      have hite3 := evalTo_ite_false
        (t := .binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
          (.binary .pairW (.var 1) (.var 2)))
        heqE (by simp [evalWBinOp, e6, e5, beq_false_of_ne heq12]) hite4
      have hrev' := encodeWordList_cons_len h₂ rev
      have herev_rfl : (encodeWordList rev).length = erev.length := rfl
      have her1_rfl : (encodeWordList (h₁ :: t₁)).length = er₁.length := rfl
      have hmem_eq : ∀ w : Word, (w ∈ h₂ :: rev ∨ w ∈ h₁ :: t₁ ∨ w ∈ t₂) ↔
          (w ∈ rev ∨ w ∈ h₁ :: t₁ ∨ w ∈ h₂ :: t₂) := by
        intro w; simp only [List.mem_cons]
        constructor
        · rintro ((rfl | h) | h | h)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inr h))
        · rintro (h | h | (rfl | h))
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inl h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inr h)
      refine ⟨h₁ :: t₁, t₂, h₂ :: rev, _, ?_, by simp, by omega,
        List.pairwise_cons.mpr ⟨hh₁t₁, ht₁p⟩, ht₂p,
        hpush_pw h₂ (fun u hu => hord₂ u hu h₂ List.mem_cons_self),
        fun u hu v hv => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · rcases List.mem_cons.mp hv with rfl | hv'
            · exact hlt21
            · exact Nat.lt_trans hlt21 (hh₁t₁ v hv')
          · exact hord₁ u hu' v hv,
        fun u hu v hv => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hh₂t₂ v hv
          · exact hord₂ u hu' v (List.mem_cons_of_mem h₂ hv),
        hmem_eq,
        wrap _ _ (by simpa [evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p12, er₁, er₂, erev,
          encodeWordList] using hite3)⟩
      simp only [wBinOpCost, pairWord_length] at *; omega

/-- One step of `progMergeStep` on two shortlex-sorted word lists `r₁, r₂` and reversed output
accumulator `rev` preserves the sortedness, membership, and total-length invariants. -/
theorem evalTo_progMergeStep_one (b : Bool) (env : List Word) (B : Nat)
    (r₁ r₂ rev : List Word)
    (hlen : (encodeWordList r₁).length + (encodeWordList r₂).length + (encodeWordList rev).length ≤ B)
    (hr₁p : r₁.Pairwise shortlexLt) (hr₂p : r₂.Pairwise shortlexLt)
    (hrevp : rev.reverse.Pairwise shortlexLt)
    (hord₁ : ∀ u ∈ rev, ∀ v ∈ r₁, shortlexLt u v)
    (hord₂ : ∀ u ∈ rev, ∀ v ∈ r₂, shortlexLt u v) :
    ∃ (r₁' r₂' rev' : List Word) (u : Nat),
      u ≤ 80 * B + 120 ∧
      r₁'.length + r₂'.length ≤ (r₁.length + r₂.length) - 1 ∧
      (encodeWordList r₁').length + (encodeWordList r₂').length + (encodeWordList rev').length ≤ B ∧
      r₁'.Pairwise shortlexLt ∧ r₂'.Pairwise shortlexLt ∧ rev'.reverse.Pairwise shortlexLt ∧
      (∀ u ∈ rev', ∀ v ∈ r₁', shortlexLt u v) ∧
      (∀ u ∈ rev', ∀ v ∈ r₂', shortlexLt u v) ∧
      (∀ w : Word, (w ∈ rev' ∨ w ∈ r₁' ∨ w ∈ r₂') ↔ (w ∈ rev ∨ w ∈ r₁ ∨ w ∈ r₂)) ∧
      EvalTo progMergeStep
        ([b] :: pairWord (pairWord (encodeWordList r₁) (encodeWordList r₂)) (encodeWordList rev) :: env)
        (pairWord (pairWord (encodeWordList r₁') (encodeWordList r₂')) (encodeWordList rev')) u := by
  set er₁ := encodeWordList r₁
  set er₂ := encodeWordList r₂
  set erev := encodeWordList rev
  set p12 := pairWord er₁ er₂
  set acc := pairWord p12 erev
  set e0 := [b] :: acc :: env
  have hnilL : (encodeWordList []).length = 0 := rfl
  have hp12_le : p12.length ≤ 2 * B + 1 := by simp only [p12, pairWord_length]; omega
  have hacc_le : acc.length ≤ 5 * B + 3 := by simp only [acc, pairWord_length]; omega
  have hfst0 : EvalTo (.unary .fstW (.var 1)) e0 p12 (1 + (acc.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
  set e1 := p12 :: e0
  have hfst1 : EvalTo (.unary .fstW (.var 0)) e1 er₁ (1 + (p12.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e1, p12] using evalTo_unary (op := .fstW) (evalTo_var 0 e1)
  set e2 := er₁ :: e1
  have hsnd1 : EvalTo (.unary .sndW (.var 1)) e2 er₂ (1 + (p12.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e2, e1, p12] using evalTo_unary (op := .sndW) (evalTo_var 1 e2)
  set e3 := er₂ :: e2
  have hsnd0 : EvalTo (.unary .sndW (.var 4)) e3 erev (1 + (acc.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 4 e3)
  set e4 := erev :: e3
  have hnil1 : EvalTo (.unary .isNil (.var 2)) e4 [er₁.isEmpty] (1 + 1) := by
    simpa [evalWUnOp, wUnOpCost, e4, e3, e2] using evalTo_unary (op := .isNil) (evalTo_var 2 e4)
  have hnil2 : EvalTo (.unary .isNil (.var 1)) e4 [er₂.isEmpty] (1 + 1) := by
    simpa [evalWUnOp, wUnOpCost, e4, e3] using evalTo_unary (op := .isNil) (evalTo_var 1 e4)
  have hpush_pw : ∀ (x : Word), (∀ u ∈ rev, shortlexLt u x) →
      (x :: rev).reverse.Pairwise shortlexLt := by
    intro x hx
    rw [List.reverse_cons, List.pairwise_append]
    refine ⟨hrevp, by simp, fun a ha c hc => ?_⟩
    simp only [List.mem_singleton] at hc; subst hc
    exact hx a (List.mem_reverse.mp ha)
  have wrap : ∀ (res : Word) (ub : Nat),
      EvalTo
        (.ite (.unary .isNil (.var 2))
          (.ite (.unary .isNil (.var 1))
            (.var 5)
            (.binary .pairW (.binary .pairW (.const []) (.unary .sndW (.var 1)))
              (.binary .pairW (.unary .fstW (.var 1)) (.var 0))))
          (.ite (.unary .isNil (.var 1))
            (.binary .pairW (.binary .pairW (.unary .sndW (.var 2)) (.const []))
              (.binary .pairW (.unary .fstW (.var 2)) (.var 0)))
            (.letE (.unary .fstW (.var 2))
              (.letE (.unary .fstW (.var 2))
                (.ite (.binary .eqWord (.var 1) (.var 0))
                  (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
                    (.binary .pairW (.var 1) (.var 2)))
                  (.ite (.binary .shortlexLt (.var 1) (.var 0))
                    (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
                      (.binary .pairW (.var 1) (.var 2)))
                    (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
                      (.binary .pairW (.var 0) (.var 2)))))))))
        e4 res ub →
      EvalTo progMergeStep e0 res
        ((1 + (acc.length + 1)) + ((1 + (p12.length + 1)) +
          ((1 + (p12.length + 1)) + ((1 + (acc.length + 1)) + ub + 1) + 1) + 1) + 1) := by
    intro res ub hb
    exact evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0 hb)))
  cases r₁ with
  | nil =>
    cases r₂ with
    | nil =>
      have hite2 := evalTo_ite_true
        (f := .binary .pairW (.binary .pairW (.const []) (.unary .sndW (.var 1)))
          (.binary .pairW (.unary .fstW (.var 1)) (.var 0)))
        hnil2 rfl (evalTo_var 5 e4)
      have hite1 := evalTo_ite_true
        (f := .ite (.unary .isNil (.var 1))
          (.binary .pairW (.binary .pairW (.unary .sndW (.var 2)) (.const []))
            (.binary .pairW (.unary .fstW (.var 2)) (.var 0)))
          (.letE (.unary .fstW (.var 2))
            (.letE (.unary .fstW (.var 2))
              (.ite (.binary .eqWord (.var 1) (.var 0))
                (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
                  (.binary .pairW (.var 1) (.var 2)))
                (.ite (.binary .shortlexLt (.var 1) (.var 0))
                  (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
                    (.binary .pairW (.var 1) (.var 2)))
                  (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
                    (.binary .pairW (.var 0) (.var 2))))))))
        hnil1 rfl hite2
      refine ⟨[], [], rev, _, ?_, by simp, hlen, hr₁p, hr₂p, hrevp, hord₁, hord₂, fun _ => Iff.rfl,
        wrap _ _ (by simpa [e4, e3, e2, e1, e0, acc, p12, er₁, er₂, erev] using hite1)⟩
      omega
    | cons h₂ t₂ =>
      have hne2 : er₂.isEmpty = false := by simp [er₂, encodeWordList, pairWord]
      have he2 : er₂.length = 2 * h₂.length + (encodeWordList t₂).length + 1 := encodeWordList_cons_len h₂ t₂
      have htl2 : EvalTo (.unary .sndW (.var 1)) e4 (encodeWordList t₂) (1 + (er₂.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e4, e3, er₂, encodeWordList] using
          evalTo_unary (op := .sndW) (evalTo_var 1 e4)
      have hhd2 : EvalTo (.unary .fstW (.var 1)) e4 h₂ (1 + (er₂.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e4, e3, er₂, encodeWordList] using
          evalTo_unary (op := .fstW) (evalTo_var 1 e4)
      have hpA := evalTo_binary (op := .pairW) (evalTo_const [] e4) htl2
      have hpB := evalTo_binary (op := .pairW) hhd2 (evalTo_var 0 e4)
      have hpOut := evalTo_binary (op := .pairW) hpA hpB
      have hite2 := evalTo_ite_false (t := .var 5) hnil2 (by simp [hne2]) hpOut
      have hite1 := evalTo_ite_true
        (f := .ite (.unary .isNil (.var 1))
          (.binary .pairW (.binary .pairW (.unary .sndW (.var 2)) (.const []))
            (.binary .pairW (.unary .fstW (.var 2)) (.var 0)))
          (.letE (.unary .fstW (.var 2))
            (.letE (.unary .fstW (.var 2))
              (.ite (.binary .eqWord (.var 1) (.var 0))
                (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
                  (.binary .pairW (.var 1) (.var 2)))
                (.ite (.binary .shortlexLt (.var 1) (.var 0))
                  (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
                    (.binary .pairW (.var 1) (.var 2)))
                  (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
                    (.binary .pairW (.var 0) (.var 2))))))))
        hnil1 rfl hite2
      rcases List.pairwise_cons.mp hr₂p with ⟨hh₂t₂, ht₂p⟩
      have hrev' := encodeWordList_cons_len h₂ rev
      have herev_rfl : (encodeWordList rev).length = erev.length := rfl
      have hmem_eq : ∀ w : Word, (w ∈ h₂ :: rev ∨ w ∈ ([] : List Word) ∨ w ∈ t₂) ↔
          (w ∈ rev ∨ w ∈ ([] : List Word) ∨ w ∈ h₂ :: t₂) := by
        intro w; simp only [List.mem_cons, List.not_mem_nil, false_or]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
      refine ⟨[], t₂, h₂ :: rev, _, ?_, by simp, by omega, hr₁p, ht₂p,
        hpush_pw h₂ (fun u hu => hord₂ u hu h₂ List.mem_cons_self), by simp,
        fun u hu v hv => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hh₂t₂ v hv
          · exact hord₂ u hu' v (List.mem_cons_of_mem h₂ hv),
        hmem_eq,
        wrap _ _ (by simpa [evalWBinOp, e4, e3, e2, e1, e0, acc, p12, er₁, er₂, erev, encodeWordList]
          using hite1)⟩
      simp only [wBinOpCost, pairWord_length, List.length_nil] at *; omega
  | cons h₁ t₁ =>
    have hne1 : er₁.isEmpty = false := by simp [er₁, encodeWordList, pairWord]
    have he1 : er₁.length = 2 * h₁.length + (encodeWordList t₁).length + 1 := encodeWordList_cons_len h₁ t₁
    cases r₂ with
    | nil =>
      have htl1 : EvalTo (.unary .sndW (.var 2)) e4 (encodeWordList t₁) (1 + (er₁.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e4, e3, e2, er₁, encodeWordList] using
          evalTo_unary (op := .sndW) (evalTo_var 2 e4)
      have hhd1 : EvalTo (.unary .fstW (.var 2)) e4 h₁ (1 + (er₁.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e4, e3, e2, er₁, encodeWordList] using
          evalTo_unary (op := .fstW) (evalTo_var 2 e4)
      have hpA := evalTo_binary (op := .pairW) htl1 (evalTo_const [] e4)
      have hpB := evalTo_binary (op := .pairW) hhd1 (evalTo_var 0 e4)
      have hpOut := evalTo_binary (op := .pairW) hpA hpB
      have hite2 := evalTo_ite_true
        (f := .letE (.unary .fstW (.var 2))
          (.letE (.unary .fstW (.var 2))
            (.ite (.binary .eqWord (.var 1) (.var 0))
              (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.unary .sndW (.var 3)))
                (.binary .pairW (.var 1) (.var 2)))
              (.ite (.binary .shortlexLt (.var 1) (.var 0))
                (.binary .pairW (.binary .pairW (.unary .sndW (.var 4)) (.var 3))
                  (.binary .pairW (.var 1) (.var 2)))
                (.binary .pairW (.binary .pairW (.var 4) (.unary .sndW (.var 3)))
                  (.binary .pairW (.var 0) (.var 2)))))))
        hnil2 rfl hpOut
      have hite1 := evalTo_ite_false
        (t := .ite (.unary .isNil (.var 1))
          (.var 5)
          (.binary .pairW (.binary .pairW (.const []) (.unary .sndW (.var 1)))
            (.binary .pairW (.unary .fstW (.var 1)) (.var 0))))
        hnil1 (by simp [hne1]) hite2
      rcases List.pairwise_cons.mp hr₁p with ⟨hh₁t₁, ht₁p⟩
      have hrev' := encodeWordList_cons_len h₁ rev
      have herev_rfl : (encodeWordList rev).length = erev.length := rfl
      have hmem_eq : ∀ w : Word, (w ∈ h₁ :: rev ∨ w ∈ t₁ ∨ w ∈ ([] : List Word)) ↔
          (w ∈ rev ∨ w ∈ h₁ :: t₁ ∨ w ∈ ([] : List Word)) := by
        intro w; simp only [List.mem_cons, List.not_mem_nil, or_false]
        constructor
        · rintro ((rfl | h) | h)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr h
      refine ⟨t₁, [], h₁ :: rev, _, ?_, by simp, by omega, ht₁p, hr₂p,
        hpush_pw h₁ (fun u hu => hord₁ u hu h₁ List.mem_cons_self),
        fun u hu v hv => by
          rcases List.mem_cons.mp hu with rfl | hu'
          · exact hh₁t₁ v hv
          · exact hord₁ u hu' v (List.mem_cons_of_mem h₁ hv),
        by simp,
        hmem_eq,
        wrap _ _ (by simpa [evalWBinOp, e4, e3, e2, e1, e0, acc, p12, er₁, er₂, erev, encodeWordList]
          using hite1)⟩
      simp only [wBinOpCost, pairWord_length, List.length_nil] at *; omega
    | cons h₂ t₂ =>
      exact evalTo_progMergeStep_cons b env B h₁ t₁ h₂ t₂ rev hlen hr₁p hr₂p hrevp hord₁ hord₂

/-- Multi-step merge loop invariant for `progMergeStep`. -/
theorem evalLoop_progMergeStep (bs : Word) (env : List Word) (B : Nat) :
    ∀ (r₁ r₂ rev : List Word),
      r₁.length + r₂.length ≤ bs.length →
      (encodeWordList r₁).length + (encodeWordList r₂).length + (encodeWordList rev).length ≤ B →
      r₁.Pairwise shortlexLt → r₂.Pairwise shortlexLt → rev.reverse.Pairwise shortlexLt →
      (∀ u ∈ rev, ∀ v ∈ r₁, shortlexLt u v) →
      (∀ u ∈ rev, ∀ v ∈ r₂, shortlexLt u v) →
      ∃ (res : List Word) (u : Nat),
        u ≤ bs.length * (80 * B + 125) ∧
        res.Pairwise shortlexLt ∧
        (∀ w : Word, w ∈ res ↔ w ∈ rev ∨ w ∈ r₁ ∨ w ∈ r₂) ∧
        (encodeWordList res.reverse).length ≤ B ∧
        EvalLoopTo bs progMergeStep env
          (pairWord (pairWord (encodeWordList r₁) (encodeWordList r₂)) (encodeWordList rev))
          (pairWord (pairWord [] []) (encodeWordList res.reverse)) u := by
  induction bs with
  | nil =>
    intro r₁ r₂ rev hge hlen _ _ hrev _ _
    have ⟨hr₁, hr₂⟩ : r₁ = [] ∧ r₂ = [] := by simpa using hge
    subst hr₁; subst hr₂
    refine ⟨rev.reverse, 0, by simp, hrev, fun w => by simp, by simpa [encodeWordList] using hlen, ?_⟩
    simpa [encodeWordList] using evalLoopTo_nil progMergeStep env
      (pairWord (pairWord [] []) (encodeWordList rev))
  | cons b bs ih =>
    intro r₁ r₂ rev hge hlen hr₁p hr₂p hrevp hord₁ hord₂
    rcases evalTo_progMergeStep_one b env B r₁ r₂ rev hlen hr₁p hr₂p hrevp hord₁ hord₂ with
      ⟨r₁', r₂', rev', u₁, hu₁, hdec, hlen', hr₁p', hr₂p', hrevp', hord₁', hord₂', hmem', hstep⟩
    rcases ih r₁' r₂' rev' (by simp at hge; omega) hlen' hr₁p' hr₂p' hrevp' hord₁' hord₂' with
      ⟨res, u₂, hu₂, hresP, hresM, hresL, hrest⟩
    refine ⟨res, _, ?_, hresP, fun w => (hresM w).trans (hmem' w), hresL,
      evalLoopTo_cons hstep hrest⟩
    rw [List.length_cons, Nat.succ_mul]; omega

/-- `P`-printable languages are closed under union. -/
theorem isPPrintable_union {S₁ S₂ : Lang} (h₁ : IsPPrintable S₁) (h₂ : IsPPrintable S₂) :
    IsPPrintable (fun w => S₁ w || S₂ w) := by
  rcases h₁ with ⟨p₁, c₁, d₁, hp₁⟩
  rcases h₂ with ⟨p₂, c₂, d₂, hp₂⟩
  let pOut : WProg :=
    .letE (call1 p₁ (.var 0))
      (.letE (call1 p₂ (.var 1))
        (call1 progRevWordList
          (.unary .sndW
            (.loopBits (.binary .appendW (.var 1) (.var 0))
              (.binary .pairW (.binary .pairW (.var 1) (.var 0)) (.const []))
              progMergeStep))))
  set D := 2 * max d₁ d₂ + 6
  set C := 300 * (c₁ + c₂ + 4) ^ 2 + 200
  refine ⟨pOut, C, D, fun n => ?_⟩
  rcases hp₁ n with ⟨u₁, hu₁, he₁⟩
  rcases hp₂ n with ⟨u₂, hu₂, he₂⟩
  set ws₁ := sliceLe S₁ n
  set ws₂ := sliceLe S₂ n
  set L₁ := encodeWordList ws₁
  set L₂ := encodeWordList ws₂
  set B := L₁.length + L₂.length
  have hcall1 := evalTo_call1 (evalTo_var 0 [tally n]) he₁
  have hcall2 := evalTo_call1 (evalTo_var 1 [L₁, tally n]) he₂
  set env2 := [L₂, L₁, tally n]
  have happ := evalTo_binary (op := .appendW) (evalTo_var 1 env2) (evalTo_var 0 env2)
  have hinitP := evalTo_binary (op := .pairW) (evalTo_var 1 env2) (evalTo_var 0 env2)
  have hinit := evalTo_binary (op := .pairW) hinitP (evalTo_const [] env2)
  have hlen_ws : ws₁.length + ws₂.length ≤ (L₁ ++ L₂).length := by
    rw [List.length_append]
    exact Nat.add_le_add (length_le_encodeWordList_length ws₁) (length_le_encodeWordList_length ws₂)
  rcases evalLoop_progMergeStep (L₁ ++ L₂) env2 B ws₁ ws₂ [] hlen_ws
    (by simp [B, L₁, L₂, encodeWordList])
    (sliceLe_pairwise_shortlexLt S₁ n) (sliceLe_pairwise_shortlexLt S₂ n)
    (by simp) (by simp) (by simp) with ⟨res, uL, huL, hresP, hresM, hresL, hlp⟩
  have hres_eq : res = sliceLe (fun w => S₁ w || S₂ w) n := by
    apply eq_of_pairwise_shortlexLt_of_mem_iff hresP (sliceLe_pairwise_shortlexLt _ n)
    intro w
    rw [hresM, mem_sliceLe]
    simp only [List.not_mem_nil, false_or, mem_sliceLe, ws₂, Bool.or_eq_true]
    tauto
  subst hres_eq
  have hlp' := evalTo_loopBits (by simpa [evalWBinOp, env2] using happ)
    (by simpa [evalWBinOp, env2, encodeWordList] using hinit) hlp
  have hsnd := evalTo_unary (op := .sndW) hlp'
  rcases evalTo_progRevWordList (sliceLe (fun w => S₁ w || S₂ w) n).reverse with ⟨uRv, huRv, heRv⟩
  have hcallRv := evalTo_call1 (by simpa [evalWUnOp, wUnOpCost] using hsnd) heRv
  have hfull := evalTo_letE hcall1 (evalTo_letE hcall2 hcallRv)
  rw [List.reverse_reverse] at hfull
  refine ⟨_, ?_, hfull⟩
  have hL₁_le : L₁.length ≤ n + u₁ := by
    simpa [tally_length, L₁, ws₁] using evalW_singleton_length_le (he₁ u₁ le_rfl)
  have hL₂_le : L₂.length ≤ n + u₂ := by
    simpa [tally_length, L₂, ws₂] using evalW_singleton_length_le (he₂ u₂ le_rfl)
  set M := (n + 1) ^ D
  have h1p : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hB_poly : B ≤ (c₁ + c₂ + 4) * (n + 1) ^ (max d₁ d₂ + 1) := by
    have h1 : n ≤ (n + 1) ^ (max d₁ d₂ + 1) := le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) _)
    have hd1 : (n + 1) ^ d₁ ≤ (n + 1) ^ (max d₁ d₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hd2 : (n + 1) ^ d₂ ≤ (n + 1) ^ (max d₁ d₂ + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    have hu1' : u₁ ≤ c₁ * (n + 1) ^ (max d₁ d₂ + 1) := le_trans hu₁ (Nat.mul_le_mul_left c₁ hd1)
    have hu2' : u₂ ≤ c₂ * (n + 1) ^ (max d₁ d₂ + 1) := le_trans hu₂ (Nat.mul_le_mul_left c₂ hd2)
    have hdist : (c₁ + c₂ + 4) * (n + 1) ^ (max d₁ d₂ + 1) =
        c₁ * (n + 1) ^ (max d₁ d₂ + 1) + c₂ * (n + 1) ^ (max d₁ d₂ + 1) +
          4 * (n + 1) ^ (max d₁ d₂ + 1) := by ring
    simp only [B]; omega
  set Pbig := (c₁ + c₂ + 4) ^ 2 * M
  have hB_sq : B * B ≤ Pbig := by
    have hsq : B * B = B ^ 2 := by ring
    rw [hsq]
    have h1 : ((c₁ + c₂ + 4) * (n + 1) ^ (max d₁ d₂ + 1)) ^ 2 =
        (c₁ + c₂ + 4) ^ 2 * (n + 1) ^ (2 * max d₁ d₂ + 2) := by
      rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
    exact le_trans (Nat.pow_le_pow_left hB_poly 2)
      (by rw [h1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)))
  have hB_P : B ≤ Pbig := by
    have h1 : c₁ + c₂ + 4 ≤ (c₁ + c₂ + 4) ^ 2 := Nat.le_self_pow (by omega) _
    have h2 : (n + 1) ^ (max d₁ d₂ + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans hB_poly (Nat.mul_le_mul h1 h2)
  have hu1_P : u₁ ≤ Pbig := by
    have h1 : c₁ ≤ (c₁ + c₂ + 4) ^ 2 := by nlinarith
    have h2 : (n + 1) ^ d₁ ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans hu₁ (Nat.mul_le_mul h1 h2)
  have hu2_P : u₂ ≤ Pbig := by
    have h1 : c₂ ≤ (c₁ + c₂ + 4) ^ 2 := by nlinarith
    have h2 : (n + 1) ^ d₂ ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans hu₂ (Nat.mul_le_mul h1 h2)
  have hmul1 : (L₁ ++ L₂).length * (80 * B + 125) = 80 * (B * B) + 125 * B := by
    rw [List.length_append]; simp only [B]; ring
  have hmul2 : (encodeWordList (sliceLe (fun w => S₁ w || S₂ w) n).reverse).length *
      (30 * (encodeWordList (sliceLe (fun w => S₁ w || S₂ w) n).reverse).length + 24) ≤
      30 * (B * B) + 24 * B := by
    have h1 := Nat.mul_le_mul hresL (Nat.add_le_add_right (Nat.mul_le_mul_left 30 hresL) 24)
    have h2 : B * (30 * B + 24) = 30 * (B * B) + 24 * B := by ring
    omega
  have hdistC : C * M = 300 * Pbig + 200 * M := by simp only [C, Pbig]; ring
  simp only [wBinOpCost, pairWord_length, List.length_nil] at *
  omega

/-- Branching closure for polynomial-time word functions: if `A ∈ P` and `f₁, f₂ ∈ PolyTimeFn`,
then `fun x => if A x then f₁ x else f₂ x` belongs to `PolyTimeFn`. -/
theorem polyTimeFn_ite {A : Lang} {f₁ f₂ : Word → Word}
    (hA : InP A) (hf₁ : PolyTimeFn f₁) (hf₂ : PolyTimeFn f₂) :
    PolyTimeFn (fun x => if A x then f₁ x else f₂ x) := by
  rcases hA with ⟨cA, dA, pA, hpA⟩
  rcases hf₁ with ⟨p₁, c₁, d₁, hp₁⟩
  rcases hf₂ with ⟨p₂, c₂, d₂, hp₂⟩
  let pOut : WProg := .ite (call1 pA (.var 0)) (call1 p₁ (.var 0)) (call1 p₂ (.var 0))
  set D := max dA (max d₁ d₂)
  refine ⟨pOut, cA + c₁ + c₂ + 10, D, fun x => ?_⟩
  rcases hpA x with ⟨uA, huA, heA⟩
  dsimp only at huA heA
  have hcallA := evalTo_call1 (evalTo_var 0 [x]) heA
  have h1p : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have huA_D : uA ≤ cA * (x.length + 1) ^ D :=
    le_trans huA (Nat.mul_le_mul_left cA (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  have hdist : (cA + c₁ + c₂ + 10) * (x.length + 1) ^ D =
      cA * (x.length + 1) ^ D + c₁ * (x.length + 1) ^ D +
        c₂ * (x.length + 1) ^ D + 10 * (x.length + 1) ^ D := by ring
  cases hAx : A x with
  | true =>
    rw [hAx] at hcallA
    rcases hp₁ x with ⟨u₁, hu₁, he₁⟩
    have hcall1 := evalTo_call1 (evalTo_var 0 [x]) he₁
    have hu1_D : u₁ ≤ c₁ * (x.length + 1) ^ D :=
      le_trans hu₁ (Nat.mul_le_mul_left c₁
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))))
    have hite := evalTo_ite_true (f := call1 p₂ (.var 0)) hcallA rfl hcall1
    refine ⟨_, ?_, by simpa [pOut, hAx] using hite⟩
    dsimp only; omega
  | false =>
    rw [hAx] at hcallA
    rcases hp₂ x with ⟨u₂, hu₂, he₂⟩
    have hcall2 := evalTo_call1 (evalTo_var 0 [x]) he₂
    have hu2_D : u₂ ≤ c₂ * (x.length + 1) ^ D :=
      le_trans hu₂ (Nat.mul_le_mul_left c₂
        (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))))
    have hite := evalTo_ite_false (t := call1 p₁ (.var 0)) hcallA rfl hcall2
    refine ⟨_, ?_, by simpa [pOut, hAx] using hite⟩
    dsimp only; omega

/-- Exact MSB binary value of a tally word: `valMSB (tally n) = 2 ^ n - 1`. -/
@[simp] theorem valMSB_tally (n : Nat) : valMSB (tally n) = 2 ^ n - 1 := by
  induction n with
  | zero => simp [tally]
  | succ n ih =>
    have htl : tally (n + 1) = true :: tally n := rfl
    rw [htl, valMSB_cons]
    simp only [↓reduceIte, tally_length, ih]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    rw [pow_succ]; omega

/-- Canonical binary representation of `2 ^ n - 1` is `tally n`. -/
@[simp] theorem natToBin_two_pow_sub_one (n : Nat) : natToBin (2 ^ n - 1) = tally n := by
  have hc : IsCanonicalBin (tally n) := by
    cases n with
    | zero => simp [tally, IsCanonicalBin]
    | succ n =>
      have : tally (n + 1) = true :: tally n := rfl
      rw [this]; trivial
  have h := natToBin_valMSB_of_canonical hc
  simpa [valMSB_tally] using h

/-- Zero-based shortlex position of `w` inside the length-`|w|` slice `sliceEq S |w|`. -/
def posInSlice (S : Lang) (w : Word) : Nat :=
  ((sliceEq S w.length).filter (fun u => shortlexLtBool u w)).length

/-- In any strictly shortlex-sorted list `l`, the number of entries strictly preceding `l[i]` is `i`. -/
theorem filter_shortlexLt_length_of_pairwise {l : List Word} (hp : l.Pairwise shortlexLt)
    {i : Nat} (hi : i < l.length) :
    (l.filter (fun u => shortlexLtBool u (l.getD i []))).length = i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    rcases List.pairwise_cons.mp hp with ⟨ha, htl⟩
    cases i with
    | zero =>
      simp only [List.getD_cons_zero, List.filter_cons]
      have hself : shortlexLtBool a a = false := by simp [shortlexLtBool]
      rw [hself]
      have hnil : tl.filter (fun u => shortlexLtBool u a) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu
        have hlt : dyadic a < dyadic u := ha u hu
        simp only [shortlexLtBool, decide_eq_true_eq]; omega
      simp [hnil]
    | succ i =>
      simp only [List.getD_cons_succ, List.filter_cons]
      have hi' : i < tl.length := by simp at hi; omega
      have hmem : tl.getD i [] ∈ tl := by
        rw [List.getD_eq_getElem _ _ hi']
        exact List.getElem_mem hi'
      have hlt : shortlexLtBool a (tl.getD i []) = true :=
        (shortlexLtBool_eq_true _ _).mpr (ha _ hmem)
      rw [hlt]
      change (a :: tl.filter (fun u => shortlexLtBool u (tl.getD i []))).length = i + 1
      rw [List.length_cons, ih htl hi']

/-- Exact round-trip specification of `posInSlice`: for `w ∈ S`, `posInSlice S w < censusEq S |w|`
and `(sliceEq S |w|).getD (posInSlice S w) [] = w`. -/
theorem posInSlice_spec {S : Lang} {w : Word} (hS : S w = true) :
    posInSlice S w < censusEq S w.length ∧
      (sliceEq S w.length).getD (posInSlice S w) [] = w := by
  have hm : w ∈ sliceEq S w.length := (mem_sliceEq S w.length w).mpr ⟨rfl, hS⟩
  rcases List.mem_iff_getElem.mp hm with ⟨i, hi, heq⟩
  have hget : (sliceEq S w.length).getD i [] = w := by
    rw [List.getD_eq_getElem _ _ hi]; exact heq
  have hpos : posInSlice S w = i := by
    have h := filter_shortlexLt_length_of_pairwise (sliceEq_pairwise_shortlexLt S w.length) hi
    rwa [hget] at h
  refine ⟨?_, ?_⟩
  · simp only [censusEq, hpos]; exact hi
  · rw [hpos]; exact hget

/-- Filtering `sliceLe S n` to words of exact length `n` yields `sliceEq S n`. -/
theorem sliceLe_filter_length (S : Lang) (n : Nat) :
    (sliceLe S n).filter (fun u => u.length == n) = sliceEq S n := by
  apply eq_of_pairwise_shortlexLt_of_mem_iff
    ((sliceLe_pairwise_shortlexLt S n).filter _) (sliceEq_pairwise_shortlexLt S n)
  intro u
  simp only [List.mem_filter, mem_sliceLe, mem_sliceEq, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, hS⟩, hlen⟩; exact ⟨hlen, hS⟩
  · rintro ⟨hlen, hS⟩; exact ⟨⟨le_of_eq hlen, hS⟩, hlen⟩

/-- Canonical tally counterpart of a `P`-printable language `S`:
`1^{enc2 n idx} ∈ isoTally S ↔ idx < censusEq S n`. -/
def isoTally (S : Lang) : Lang :=
  fun y => isTallyWord y && decide ((dec2 y.length).2 < censusEq S (dec2 y.length).1)

/-- `isoTally S` is always a tally language. -/
theorem isTally_isoTally (S : Lang) : IsTally (isoTally S) := by
  intro y hy; simp [isoTally] at hy; exact hy.1

/-- Loop body counting entries of an encoded word list that have exact length `|w|` and
strictly precede `w` in shortlex order, accumulating the count in unary. -/
def progPosInSliceStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.ite (.unary .isNil (.var 0))
      (.var 2)
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .sndW (.var 1))
          (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.unary .toUnaryLen (.var 6)))
            (.ite (.binary .shortlexLt (.var 1) (.var 6))
              (.binary .pairW (.var 0) (.unary (.consBit true) (.unary .sndW (.var 4))))
              (.binary .pairW (.var 0) (.unary .sndW (.var 4))))
            (.binary .pairW (.var 0) (.unary .sndW (.var 4)))))))

/-- Concrete `WProg` computing `tally ((ws.filter (fun u => u.length == w.length && shortlexLtBool u w)).length)`
given `[encodeWordList ws, w]`. -/
def progPosInSlice : WProg :=
  .unary .sndW (.loopBits (.var 0) (.binary .pairW (.var 0) (.const [])) progPosInSliceStep)

/-- Exact evaluation and quadratic step bound for `progPosInSlice`. -/
theorem evalTo_progPosInSlice (ws : List Word) (w : Word) :
    ∃ u ≤ (encodeWordList ws).length * (24 * (encodeWordList ws).length + 4 * w.length + 40) +
        4 * (encodeWordList ws).length + 20,
      EvalTo progPosInSlice [encodeWordList ws, w]
        (tally ((ws.filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length)) u := by
  set L := encodeWordList ws
  have hloop : ∀ (bs : Word) (rem : List Word) (cnt : Nat),
      rem.length ≤ bs.length →
      (encodeWordList rem).length + cnt ≤ L.length →
      ∃ u ≤ bs.length * (24 * L.length + 4 * w.length + 40),
        EvalLoopTo bs progPosInSliceStep [L, w]
          (pairWord (encodeWordList rem) (tally cnt))
          (pairWord [] (tally (cnt + (rem.filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length)))
          u := by
    intro bs
    induction bs with
    | nil =>
      intro rem cnt hge _
      have hrem : rem = [] := by simpa using hge
      subst hrem
      exact ⟨0, by simp, evalLoopTo_nil _ _ _⟩
    | cons b bs ih =>
      intro rem cnt hge hlen
      set acc := pairWord (encodeWordList rem) (tally cnt)
      set e0 := [[b], acc, L, w]
      have hacc_le : acc.length ≤ 2 * L.length + 2 := by
        simp only [acc, pairWord_length, tally_length]; omega
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 (encodeWordList rem) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := encodeWordList rem :: e0
      have hisNil : EvalTo (.unary .isNil (.var 0)) e1 [(encodeWordList rem).isEmpty] (1 + 1) := by
        simpa [evalWUnOp, wUnOpCost, e1] using evalTo_unary (op := .isNil) (evalTo_var 0 e1)
      cases rem with
      | nil =>
        have hite := evalTo_ite_true
          (f := .letE (.unary .fstW (.var 0))
            (.letE (.unary .sndW (.var 1))
              (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.unary .toUnaryLen (.var 6)))
                (.ite (.binary .shortlexLt (.var 1) (.var 6))
                  (.binary .pairW (.var 0) (.unary (.consBit true) (.unary .sndW (.var 4))))
                  (.binary .pairW (.var 0) (.unary .sndW (.var 4))))
                (.binary .pairW (.var 0) (.unary .sndW (.var 4))))))
          hisNil rfl (evalTo_var 2 e1)
        have hstep := evalTo_letE hfst hite
        rcases ih [] cnt (by simp) (by simpa using hlen) with ⟨u₂, hu₂, hrest⟩
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progPosInSliceStep, e1, e0, acc] using hstep) hrest⟩
        simp only [List.length_cons, Nat.succ_mul] at *; omega
      | cons hd tl =>
        have hne_enc : (encodeWordList (hd :: tl)).isEmpty = false := by
          simp [encodeWordList, pairWord]
        have hhdR : EvalTo (.unary .fstW (.var 0)) e1 hd
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e1, encodeWordList] using
            evalTo_unary (op := .fstW) (evalTo_var 0 e1)
        set e2 := hd :: e1
        have htlR : EvalTo (.unary .sndW (.var 1)) e2 (encodeWordList tl)
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e2, e1, encodeWordList] using
            evalTo_unary (op := .sndW) (evalTo_var 1 e2)
        set e3 := encodeWordList tl :: e2
        have htoHd : EvalTo (.unary .toUnaryLen (.var 1)) e3 (tally hd.length) (1 + (hd.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, e2] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 e3)
        have htoW : EvalTo (.unary .toUnaryLen (.var 6)) e3 (tally w.length) (1 + (w.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0] using
            evalTo_unary (op := .toUnaryLen) (evalTo_var 6 e3)
        have heqL := evalTo_binary (op := .eqWord) htoHd htoW
        have hsndA : EvalTo (.unary .sndW (.var 4)) e3 (tally cnt) (1 + (acc.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0, acc] using
            evalTo_unary (op := .sndW) (evalTo_var 4 e3)
        have he_eq : (encodeWordList (hd :: tl)).length =
            2 * hd.length + (encodeWordList tl).length + 1 := by
          simp [encodeWordList, pairWord_length]
        have hlen_next1 : (encodeWordList tl).length + (cnt + 1) ≤ L.length := by omega
        have hlen_next0 : (encodeWordList tl).length + cnt ≤ L.length := by omega
        have heq_iff : (tally hd.length == tally w.length) = (hd.length == w.length) := by
          by_cases h : hd.length = w.length
          · simp [h]
          · have hne : tally hd.length ≠ tally w.length := fun he => h (by simpa using congrArg List.length he)
            simp [beq_false_of_ne h, beq_false_of_ne hne]
        by_cases hwl : hd.length = w.length
        · have hltE := evalTo_binary (op := .shortlexLt) (evalTo_var 1 e3) (evalTo_var 6 e3)
          cases hltB : shortlexLtBool hd w with
          | true =>
            have hcons : EvalTo (.unary (.consBit true) (.unary .sndW (.var 4))) e3 (tally (cnt + 1))
                ((1 + (acc.length + 1)) + 1) := by
              have : true :: tally cnt = tally (cnt + 1) := rfl
              simpa [evalWUnOp, wUnOpCost, this] using evalTo_unary (op := .consBit true) hsndA
            have hpT := evalTo_binary (op := .pairW) (evalTo_var 0 e3) hcons
            have hi2 := evalTo_ite_true (f := .binary .pairW (.var 0) (.unary .sndW (.var 4)))
              hltE (by simp [evalWBinOp, e3, e2, e1, e0, hltB]) hpT
            have hi1 := evalTo_ite_true (f := .binary .pairW (.var 0) (.unary .sndW (.var 4)))
              heqL (by simp [evalWBinOp, hwl]) hi2
            have hstep := evalTo_letE hfst (evalTo_ite_false (t := .var 2) hisNil (by simp [hne_enc])
              (evalTo_letE hhdR (evalTo_letE htlR hi1)))
            rcases ih tl (cnt + 1) (by simp at hge; omega) hlen_next1 with ⟨u₂, hu₂, hrest⟩
            have hadd : cnt + ((hd :: tl).filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length =
                cnt + 1 + (tl.filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length := by
              simp [hwl, hltB]; omega
            rw [hadd]
            refine ⟨_, ?_, evalLoopTo_cons
              (by simpa [progPosInSliceStep, evalWBinOp, e3, e2, e1, e0, acc, encodeWordList] using hstep) hrest⟩
            simp only [wBinOpCost, tally_length, List.length_cons, Nat.succ_mul] at *
            omega
          | false =>
            have hpF := evalTo_binary (op := .pairW) (evalTo_var 0 e3) hsndA
            have hi2 := evalTo_ite_false
              (t := .binary .pairW (.var 0) (.unary (.consBit true) (.unary .sndW (.var 4))))
              hltE (by simp [evalWBinOp, e3, e2, e1, e0, hltB]) hpF
            have hi1 := evalTo_ite_true (f := .binary .pairW (.var 0) (.unary .sndW (.var 4)))
              heqL (by simp [evalWBinOp, hwl]) hi2
            have hstep := evalTo_letE hfst (evalTo_ite_false (t := .var 2) hisNil (by simp [hne_enc])
              (evalTo_letE hhdR (evalTo_letE htlR hi1)))
            rcases ih tl cnt (by simp at hge; omega) hlen_next0 with ⟨u₂, hu₂, hrest⟩
            have hadd : cnt + ((hd :: tl).filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length =
                cnt + (tl.filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length := by
              simp [hwl, hltB]
            rw [hadd]
            refine ⟨_, ?_, evalLoopTo_cons
              (by simpa [progPosInSliceStep, evalWBinOp, e3, e2, e1, e0, acc, encodeWordList] using hstep) hrest⟩
            simp only [wBinOpCost, tally_length, List.length_cons, Nat.succ_mul] at *
            omega
        · have hpF := evalTo_binary (op := .pairW) (evalTo_var 0 e3) hsndA
          have hi1 := evalTo_ite_false
            (t := .ite (.binary .shortlexLt (.var 1) (.var 6))
              (.binary .pairW (.var 0) (.unary (.consBit true) (.unary .sndW (.var 4))))
              (.binary .pairW (.var 0) (.unary .sndW (.var 4))))
            heqL (by simp [evalWBinOp, heq_iff, beq_false_of_ne hwl]) hpF
          have hstep := evalTo_letE hfst (evalTo_ite_false (t := .var 2) hisNil (by simp [hne_enc])
            (evalTo_letE hhdR (evalTo_letE htlR hi1)))
          rcases ih tl cnt (by simp at hge; omega) hlen_next0 with ⟨u₂, hu₂, hrest⟩
          have hadd : cnt + ((hd :: tl).filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length =
              cnt + (tl.filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length := by
            simp [beq_false_of_ne hwl]
          rw [hadd]
          refine ⟨_, ?_, evalLoopTo_cons
            (by simpa [progPosInSliceStep, evalWBinOp, e3, e2, e1, e0, acc, encodeWordList] using hstep) hrest⟩
          simp only [wBinOpCost, tally_length, List.length_cons, Nat.succ_mul] at *
          omega
  have hinit := evalTo_binary (op := .pairW) (evalTo_var 0 [L, w]) (evalTo_const [] [L, w])
  rcases hloop L ws 0 (length_le_encodeWordList_length ws) (by simp [L]) with ⟨uL, huL, hlp⟩
  have hzero : tally 0 = [] := rfl
  have hlp' := evalTo_loopBits (evalTo_var 0 [L, w])
    (by simpa [evalWBinOp] using hinit) (by simpa [Nat.zero_add, hzero] using hlp)
  have hout := evalTo_unary (op := .sndW) hlp'
  refine ⟨_, ?_, by simpa [progPosInSlice, evalWUnOp, wUnOpCost] using hout⟩
  have hfilt_le : (ws.filter (fun u => (u.length == w.length) && shortlexLtBool u w)).length ≤ L.length :=
    le_trans (List.length_filter_le _ _) (length_le_encodeWordList_length ws)
  simp only [wBinOpCost, List.length_nil] at *
  omega

/-- Loop body locating the `idx`-th word of length `n` inside an encoded word list.
State is `pairWord (pairWord rem curIdx) (pairWord found res)` in environment `[bit, acc, tIdx, tN, L, pNI]`. -/
def progNthOfLenStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .fstW (.var 0))
      (.letE (.unary .sndW (.var 1))
        (.letE (.unary .sndW (.var 4))
          (.ite (.unary .isNil (.var 2))
            (.var 5)
            (.letE (.unary .fstW (.var 2))
              (.letE (.unary .sndW (.var 3))
                (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 9))
                  (.ite (.unary .fstW (.var 2))
                    (.binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
                    (.ite (.unary .isNil (.var 3))
                      (.binary .pairW (.binary .pairW (.var 0) (.const []))
                        (.binary .pairW (.const [true]) (.var 1)))
                      (.binary .pairW (.binary .pairW (.var 0) (.unary .tailW (.var 3))) (.var 2))))
                  (.binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2)))))))))

/-- Concrete `WProg` extracting both existence (`fstW`) and value (`sndW`) of the `idx`-th
length-`n` word from `[encodeWordList ws, pairWord (tally n) (tally idx)]`. -/
def progNthOfLen : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .sndW (.var 2))
      (.unary .sndW
        (.loopBits (.var 2)
          (.binary .pairW (.binary .pairW (.var 2) (.var 0)) (.binary .pairW (.const [false]) (.const [])))
          progNthOfLenStep)))

/-- Exact evaluation and polynomial step bound for `progNthOfLen`. -/
theorem evalTo_progNthOfLen (ws : List Word) (n idx : Nat) :
    ∃ u ≤ (encodeWordList ws).length * (50 * (encodeWordList ws).length + 30 * idx + 4 * n + 80) +
        16 * (encodeWordList ws).length + 12 * idx + 4 * n + 40,
      EvalTo progNthOfLen [encodeWordList ws, pairWord (tally n) (tally idx)]
        (pairWord
          [decide (idx < (ws.filter (fun w => w.length == n)).length)]
          ((ws.filter (fun w => w.length == n)).getD idx [])) u := by
  set L := encodeWordList ws
  set env := [tally idx, tally n, L, pairWord (tally n) (tally idx)]
  have hloop : ∀ (bs : Word) (rem : List Word) (k : Nat) (found : Bool) (res : Word),
      rem.length ≤ bs.length →
      (encodeWordList rem).length ≤ L.length →
      k ≤ idx →
      res.length ≤ L.length →
      (found = false → res = []) →
      ∃ u ≤ bs.length * (50 * L.length + 30 * idx + 4 * n + 80),
        EvalLoopTo bs progNthOfLenStep env
          (pairWord (pairWord (encodeWordList rem) (tally k)) (pairWord [found] res))
          (pairWord (pairWord [] (if found then tally k else tally (k - (rem.filter (fun w => w.length == n)).length)))
            (pairWord
              [if found then true else decide (k < (rem.filter (fun w => w.length == n)).length)]
              (if found then res else (rem.filter (fun w => w.length == n)).getD k []))) u := by
    intro bs
    induction bs with
    | nil =>
      intro rem k found res hge _ _ _ hres0
      have hrem : rem = [] := by simpa using hge
      subst hrem
      refine ⟨0, by simp, ?_⟩
      cases found with
      | true => simpa [encodeWordList] using evalLoopTo_nil progNthOfLenStep env _
      | false =>
        have hr0 : res = [] := hres0 rfl
        subst hr0
        simpa [encodeWordList] using evalLoopTo_nil progNthOfLenStep env _
    | cons b bs ih =>
      intro rem k found res hge hremL hk hresL hres0
      set p1 := pairWord (encodeWordList rem) (tally k)
      set p2 := pairWord [found] res
      set acc := pairWord p1 p2
      set e0 := [b] :: acc :: env
      have hp1_le : p1.length ≤ 2 * L.length + idx + 1 := by
        simp only [p1, pairWord_length, tally_length]; omega
      have hp2_le : p2.length ≤ L.length + 3 := by
        simp only [p2, pairWord_length, List.length_singleton]; omega
      have hacc_le : acc.length ≤ 5 * L.length + 2 * idx + 6 := by
        simp only [acc, pairWord_length]; omega
      have hfst0 : EvalTo (.unary .fstW (.var 1)) e0 p1 (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := p1 :: e0
      have hfst1 : EvalTo (.unary .fstW (.var 0)) e1 (encodeWordList rem) (1 + (p1.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1, p1] using evalTo_unary (op := .fstW) (evalTo_var 0 e1)
      set e2 := encodeWordList rem :: e1
      have hsnd1 : EvalTo (.unary .sndW (.var 1)) e2 (tally k) (1 + (p1.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e2, e1, p1] using evalTo_unary (op := .sndW) (evalTo_var 1 e2)
      set e3 := tally k :: e2
      have hsnd0 : EvalTo (.unary .sndW (.var 4)) e3 p2 (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e3, e2, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 4 e3)
      set e4 := p2 :: e3
      have hnil : EvalTo (.unary .isNil (.var 2)) e4 [(encodeWordList rem).isEmpty] (1 + 1) := by
        simpa [evalWUnOp, wUnOpCost, e4, e3, e2] using evalTo_unary (op := .isNil) (evalTo_var 2 e4)
      cases rem with
      | nil =>
        have hite := evalTo_ite_true
          (f := .letE (.unary .fstW (.var 2))
            (.letE (.unary .sndW (.var 3))
              (.ite (.binary .eqWord (.unary .toUnaryLen (.var 1)) (.var 9))
                (.ite (.unary .fstW (.var 2))
                  (.binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
                  (.ite (.unary .isNil (.var 3))
                    (.binary .pairW (.binary .pairW (.var 0) (.const []))
                      (.binary .pairW (.const [true]) (.var 1)))
                    (.binary .pairW (.binary .pairW (.var 0) (.unary .tailW (.var 3))) (.var 2))))
                (.binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2)))))
          hnil rfl (evalTo_var 5 e4)
        have hstep := evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0 hite)))
        rcases ih [] k found res (by simp) (by simp [encodeWordList]) hk hresL hres0 with ⟨u₂, hu₂, hrest⟩
        refine ⟨_, ?_, evalLoopTo_cons
          (by simpa [progNthOfLenStep, e4, e3, e2, e1, e0, acc, p1, p2] using hstep) hrest⟩
        simp only [List.length_cons, Nat.succ_mul] at *; omega
      | cons hd tl =>
        have hne_enc : (encodeWordList (hd :: tl)).isEmpty = false := by
          simp [encodeWordList, pairWord]
        have he_eq : (encodeWordList (hd :: tl)).length =
            2 * hd.length + (encodeWordList tl).length + 1 := by
          simp [encodeWordList, pairWord_length]
        have hhdR : EvalTo (.unary .fstW (.var 2)) e4 hd
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e4, e3, e2, encodeWordList] using
            evalTo_unary (op := .fstW) (evalTo_var 2 e4)
        set e5 := hd :: e4
        have htlR : EvalTo (.unary .sndW (.var 3)) e5 (encodeWordList tl)
            (1 + ((encodeWordList (hd :: tl)).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e5, e4, e3, e2, encodeWordList] using
            evalTo_unary (op := .sndW) (evalTo_var 3 e5)
        set e6 := encodeWordList tl :: e5
        have htoHd : EvalTo (.unary .toUnaryLen (.var 1)) e6 (tally hd.length) (1 + (hd.length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, e6, e5] using evalTo_unary (op := .toUnaryLen) (evalTo_var 1 e6)
        have hvar9 : EvalTo (.var 9) e6 (tally n) 1 := by
          simpa [e6, e5, e4, e3, e2, e1, e0, env] using evalTo_var 9 e6
        have heqN := evalTo_binary (op := .eqWord) htoHd hvar9
        have heq_iff : (tally hd.length == tally n) = (hd.length == n) := by
          by_cases h : hd.length = n
          · simp [h]
          · have hne : tally hd.length ≠ tally n := fun he => h (by simpa using congrArg List.length he)
            simp [beq_false_of_ne h, beq_false_of_ne hne]
        by_cases hlenN : hd.length = n
        · have hfstP2 : EvalTo (.unary .fstW (.var 2)) e6 [found] (1 + (p2.length + 1)) := by
            simpa [evalWUnOp, wUnOpCost, e6, e5, e4, p2] using evalTo_unary (op := .fstW) (evalTo_var 2 e6)
          cases found with
          | true =>
            have hpA := evalTo_binary (op := .pairW) (evalTo_var 0 e6) (evalTo_var 3 e6)
            have hpO := evalTo_binary (op := .pairW) hpA (evalTo_var 2 e6)
            have hi2 := evalTo_ite_true
              (f := .ite (.unary .isNil (.var 3))
                (.binary .pairW (.binary .pairW (.var 0) (.const []))
                  (.binary .pairW (.const [true]) (.var 1)))
                (.binary .pairW (.binary .pairW (.var 0) (.unary .tailW (.var 3))) (.var 2)))
              hfstP2 rfl hpO
            have hi1 := evalTo_ite_true
              (f := .binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
              heqN (by simp [evalWBinOp, hlenN]) hi2
            have hstep := evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0
              (evalTo_ite_false (t := .var 5) hnil (by simp [hne_enc])
                (evalTo_letE hhdR (evalTo_letE htlR hi1))))))
            rcases ih tl k true res (by simp at hge; omega) (by omega) hk hresL (by simp) with ⟨u₂, hu₂, hrest⟩
            refine ⟨_, ?_, evalLoopTo_cons
              (by simpa [progNthOfLenStep, evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p1, p2] using hstep)
              hrest⟩
            simp only [wBinOpCost, pairWord_length, tally_length, List.length_nil, List.length_cons,
              Nat.succ_mul] at *
            omega
          | false =>
            have hnilK : EvalTo (.unary .isNil (.var 3)) e6 [(tally k).isEmpty] (1 + 1) := by
              simpa [evalWUnOp, wUnOpCost, e6, e5, e4, e3] using evalTo_unary (op := .isNil) (evalTo_var 3 e6)
            cases k with
            | zero =>
              have hpA := evalTo_binary (op := .pairW) (evalTo_var 0 e6) (evalTo_const [] e6)
              have hpB := evalTo_binary (op := .pairW) (evalTo_const [true] e6) (evalTo_var 1 e6)
              have hpO := evalTo_binary (op := .pairW) hpA hpB
              have hi3 := evalTo_ite_true
                (f := .binary .pairW (.binary .pairW (.var 0) (.unary .tailW (.var 3))) (.var 2))
                hnilK (by simp [tally]) hpO
              have hi2 := evalTo_ite_false
                (t := .binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
                hfstP2 rfl hi3
              have hi1 := evalTo_ite_true
                (f := .binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
                heqN (by simp [evalWBinOp, hlenN]) hi2
              have hstep := evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0
                (evalTo_ite_false (t := .var 5) hnil (by simp [hne_enc])
                  (evalTo_letE hhdR (evalTo_letE htlR hi1))))))
              rcases ih tl 0 true hd (by simp at hge; omega) (by omega) (by omega) (by omega) (by simp) with
                ⟨u₂, hu₂, hrest⟩
              have hgoal_eq : (0 - ((hd :: tl).filter (fun w => w.length == n)).length = 0) ∧
                  (decide (0 < ((hd :: tl).filter (fun w => w.length == n)).length) = true) ∧
                  (((hd :: tl).filter (fun w => w.length == n)).getD 0 [] = hd) := by
                simp [hlenN]
              have hrest' := hrest
              have hzero : tally 0 = [] := rfl
              rw [hzero] at hrest'
              have hcons := evalLoopTo_cons
                (by simpa [progNthOfLenStep, evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p1, p2] using hstep)
                hrest'
              rw [hgoal_eq.1, hgoal_eq.2.1, hgoal_eq.2.2]
              refine ⟨_, ?_, by simpa [acc, p1, p2, tally] using hcons⟩
              simp only [wBinOpCost, pairWord_length, tally_length, List.length_replicate,
                List.length_nil, List.length_cons, Nat.succ_mul] at *
              omega
            | succ k =>
              have htlK : EvalTo (.unary .tailW (.var 3)) e6 (tally k) (1 + 1) := by
                have : (tally (k + 1)).tail = tally k := rfl
                simpa [evalWUnOp, wUnOpCost, e6, e5, e4, e3, this] using
                  evalTo_unary (op := .tailW) (evalTo_var 3 e6)
              have hpA := evalTo_binary (op := .pairW) (evalTo_var 0 e6) htlK
              have hpO := evalTo_binary (op := .pairW) hpA (evalTo_var 2 e6)
              have hi3 := evalTo_ite_false
                (t := .binary .pairW (.binary .pairW (.var 0) (.const []))
                  (.binary .pairW (.const [true]) (.var 1)))
                hnilK (by simp [tally]) hpO
              have hi2 := evalTo_ite_false
                (t := .binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
                hfstP2 rfl hi3
              have hi1 := evalTo_ite_true
                (f := .binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
                heqN (by simp [evalWBinOp, hlenN]) hi2
              have hstep := evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0
                (evalTo_ite_false (t := .var 5) hnil (by simp [hne_enc])
                  (evalTo_letE hhdR (evalTo_letE htlR hi1))))))
              rcases ih tl k false res (by simp at hge; omega) (by omega) (by omega) hresL hres0 with
                ⟨u₂, hu₂, hrest⟩
              have hfilt : (hd :: tl).filter (fun w => w.length == n) =
                  hd :: tl.filter (fun w => w.length == n) := by simp [hlenN]
              refine ⟨_, ?_, by
                simpa [hfilt, List.getD_cons_succ, Nat.succ_sub_succ] using evalLoopTo_cons
                  (by simpa [progNthOfLenStep, evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p1, p2]
                    using hstep) hrest⟩
              simp only [wBinOpCost, pairWord_length, tally_length, List.length_nil,
                List.length_cons, Nat.succ_mul] at *
              omega
        · have hpA := evalTo_binary (op := .pairW) (evalTo_var 0 e6) (evalTo_var 3 e6)
          have hpO := evalTo_binary (op := .pairW) hpA (evalTo_var 2 e6)
          have hi1 := evalTo_ite_false
            (t := .ite (.unary .fstW (.var 2))
              (.binary .pairW (.binary .pairW (.var 0) (.var 3)) (.var 2))
              (.ite (.unary .isNil (.var 3))
                (.binary .pairW (.binary .pairW (.var 0) (.const []))
                  (.binary .pairW (.const [true]) (.var 1)))
                (.binary .pairW (.binary .pairW (.var 0) (.unary .tailW (.var 3))) (.var 2))))
            heqN (by simp [evalWBinOp, heq_iff, beq_false_of_ne hlenN]) hpO
          have hstep := evalTo_letE hfst0 (evalTo_letE hfst1 (evalTo_letE hsnd1 (evalTo_letE hsnd0
            (evalTo_ite_false (t := .var 5) hnil (by simp [hne_enc])
              (evalTo_letE hhdR (evalTo_letE htlR hi1))))))
          rcases ih tl k found res (by simp at hge; omega) (by omega) hk hresL hres0 with ⟨u₂, hu₂, hrest⟩
          have hfilt : (hd :: tl).filter (fun w => w.length == n) =
              tl.filter (fun w => w.length == n) := by simp [beq_false_of_ne hlenN]
          refine ⟨_, ?_, by
            simpa [hfilt] using evalLoopTo_cons
              (by simpa [progNthOfLenStep, evalWBinOp, e6, e5, e4, e3, e2, e1, e0, acc, p1, p2]
                using hstep) hrest⟩
          simp only [wBinOpCost, pairWord_length, tally_length, List.length_nil,
            List.length_cons, Nat.succ_mul] at *
          omega
  have h1 : EvalTo (.unary .fstW (.var 1)) [L, pairWord (tally n) (tally idx)] (tally n)
      (1 + ((pairWord (tally n) (tally idx)).length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using
      evalTo_unary (op := .fstW) (evalTo_var 1 [L, pairWord (tally n) (tally idx)])
  have h2 : EvalTo (.unary .sndW (.var 2)) [tally n, L, pairWord (tally n) (tally idx)] (tally idx)
      (1 + ((pairWord (tally n) (tally idx)).length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using
      evalTo_unary (op := .sndW) (evalTo_var 2 [tally n, L, pairWord (tally n) (tally idx)])
  have hinitA := evalTo_binary (op := .pairW) (evalTo_var 2 env) (evalTo_var 0 env)
  have hinitB := evalTo_binary (op := .pairW) (evalTo_const [false] env) (evalTo_const [] env)
  have hinit := evalTo_binary (op := .pairW) hinitA hinitB
  rcases hloop L ws idx false [] (length_le_encodeWordList_length ws) le_rfl le_rfl (by simp) (by simp) with
    ⟨uL, huL, hlp⟩
  have hlp' := evalTo_loopBits (evalTo_var 2 env) (by simpa [evalWBinOp, env] using hinit)
    (by simpa [L, env] using hlp)
  have hsnd := evalTo_unary (op := .sndW) hlp'
  have hfull := evalTo_letE h1 (evalTo_letE h2 hsnd)
  refine ⟨_, ?_, by simpa [progNthOfLen, evalWUnOp, wUnOpCost] using hfull⟩
  have hres_le : ((ws.filter (fun w => w.length == n)).getD idx []).length ≤ L.length := by
    set fl := ws.filter (fun w => w.length == n)
    by_cases hi : idx < fl.length
    · rw [List.getD_eq_getElem _ _ hi]
      have hmem : fl[idx] ∈ ws := (List.mem_filter.mp (List.getElem_mem hi)).1
      have haux : ∀ (l : List Word) (x : Word), x ∈ l → x.length ≤ (encodeWordList l).length := by
        intro l x hx
        induction l with
        | nil => simp at hx
        | cons a tl ih =>
          simp only [encodeWordList, pairWord_length]
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · have := ih hx'; omega
      exact haux ws _ hmem
    · rw [List.getD_eq_default _ _ (by omega)]; simp
  rw [List.getD_eq_getElem?_getD] at hres_le
  simp only [wBinOpCost, pairWord_length, tally_length, List.length_nil, List.length_singleton] at *
  omega

/-- For any `P`-printable language `S`, its tally counterpart `isoTally S` belongs to `InP`. -/
theorem isoTally_inP {S : Lang} (hS : IsPPrintable S) : InP (isoTally S) := by
  rcases hS with ⟨pPr, cP, dP, hpPr⟩
  let decT : WProg :=
    .ite (.unary .isTally (.var 0))
      (.letE (call1 progDec2 (.var 0))
        (.unary .fstW (call2 progNthOfLen (call1 pPr (.unary .fstW (.var 0))) (.var 0))))
      (.const [false])
  set D := 2 * dP + 6
  set C := 200 * (cP + 2) ^ 2 + 200
  refine ⟨C, D, decT, fun y => ?_⟩
  set m := y.length
  have hisT : EvalTo (.unary .isTally (.var 0)) [y] [isTallyWord y] (1 + (m + 1)) := by
    simpa [evalWUnOp, wUnOpCost, m] using evalTo_unary (op := .isTally) (evalTo_var 0 [y])
  set M := (m + 1) ^ D
  have h1p : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
  have hlin : m + 1 ≤ M := Nat.le_self_pow (by simp only [D]; omega) _
  have hdistC : C * M = 200 * ((cP + 2) ^ 2 * M) + 200 * M := by simp only [C]; ring
  cases hty : isTallyWord y with
  | false =>
    have hite := evalTo_ite_false
      (t := .letE (call1 progDec2 (.var 0))
        (.unary .fstW (call2 progNthOfLen (call1 pPr (.unary .fstW (.var 0))) (.var 0))))
      hisT (by simp [hty]) (evalTo_const [false] [y])
    refine ⟨_, ?_, by simpa [decT, isoTally, hty] using hite⟩
    have hM_def : (y.length + 1) ^ D = M := rfl
    dsimp only; rw [hM_def]; omega
  | true =>
    set n := (dec2 m).1
    set idx := (dec2 m).2
    have hn_le : n ≤ m := dec2_fst_le m
    have hidx_le : idx ≤ m := dec2_snd_le m
    rcases evalTo_progDec2 y with ⟨uD, huD, heD⟩
    have hcallD := evalTo_call1 (evalTo_var 0 [y]) heD
    set pNI := pairWord (tally n) (tally idx)
    set e1 := [pNI, y]
    have hfstP : EvalTo (.unary .fstW (.var 0)) e1 (tally n) (1 + (pNI.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost, e1, pNI] using evalTo_unary (op := .fstW) (evalTo_var 0 e1)
    rcases hpPr n with ⟨uPr, huPr, hePr⟩
    have hcallPr := evalTo_call1 hfstP hePr
    rcases evalTo_progNthOfLen (sliceLe S n) n idx with ⟨uNth, huNth, heNth⟩
    have hcallNth := evalTo_call2 hcallPr (evalTo_var 0 e1) heNth
    have hfstOut := evalTo_unary (op := .fstW) hcallNth
    have hlet := evalTo_letE hcallD hfstOut
    have hite := evalTo_ite_true (f := .const [false]) hisT (by simp [hty]) hlet
    have hout_eq : evalWUnOp .fstW
        (pairWord [decide (idx < ((sliceLe S n).filter (fun w => w.length == n)).length)]
          (((sliceLe S n).filter (fun w => w.length == n)).getD idx [])) = [isoTally S y] := by
      simp only [evalWUnOp, fstWord_pairWord, isoTally, hty, Bool.true_and, sliceLe_filter_length,
        censusEq, n, idx, m]
      rfl
    rw [List.getD_eq_getElem?_getD] at hout_eq
    refine ⟨_, ?_, by simpa [decT, hout_eq] using hite⟩
    set L := encodeWordList (sliceLe S n)
    have hL_le : L.length ≤ n + uPr := by
      simpa [tally_length, L] using evalW_singleton_length_le (hePr uPr le_rfl)
    have hL_B : L.length ≤ (cP + 2) * (m + 1) ^ (dP + 1) := by
      have h1 : n ≤ (m + 1) ^ (dP + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have h2 : (n + 1) ^ dP ≤ (m + 1) ^ (dP + 1) :=
        le_trans (Nat.pow_le_pow_left (by omega) dP) (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : uPr ≤ cP * (m + 1) ^ (dP + 1) := le_trans huPr (Nat.mul_le_mul_left cP h2)
      have h4 : (cP + 2) * (m + 1) ^ (dP + 1) = cP * (m + 1) ^ (dP + 1) + 2 * (m + 1) ^ (dP + 1) := by ring
      omega
    set Pbig := (cP + 2) ^ 2 * M
    have hL_sq : L.length * L.length ≤ Pbig := by
      have hsq : L.length * L.length = L.length ^ 2 := by ring
      rw [hsq]
      have h1 : ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 = (cP + 2) ^ 2 * (m + 1) ^ (2 * dP + 2) := by
        rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
      exact le_trans (Nat.pow_le_pow_left hL_B 2)
        (by rw [h1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)))
    have hL_m : L.length * m ≤ Pbig := by
      have hm_le : m ≤ (cP + 2) * (m + 1) ^ (dP + 1) := by
        have h1 : 1 ≤ cP + 2 := by omega
        have h2 : m ≤ (m + 1) ^ (dP + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) _)
        exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
      have hsq : ((cP + 2) * (m + 1) ^ (dP + 1)) * ((cP + 2) * (m + 1) ^ (dP + 1)) =
          ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 := by ring
      have h1 : ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 ≤ Pbig := by
        have h2 : ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 = (cP + 2) ^ 2 * (m + 1) ^ (2 * dP + 2) := by
          rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
        rw [h2]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega))
      exact le_trans (Nat.mul_le_mul hL_B hm_le) (by rw [hsq]; exact h1)
    have hL_P : L.length ≤ Pbig := by
      have h1 : cP + 2 ≤ (cP + 2) ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : (m + 1) ^ (dP + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
      exact le_trans hL_B (Nat.mul_le_mul h1 h2)
    have huPr_P : uPr ≤ Pbig := by
      have h1 : cP ≤ (cP + 2) ^ 2 := by nlinarith
      have h2 : (n + 1) ^ dP ≤ M :=
        le_trans (Nat.pow_le_pow_left (by omega) dP) (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega))
      exact le_trans huPr (Nat.mul_le_mul h1 h2)
    have hsq_M : (m + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    have huD_M : uD ≤ 40 * M := by nlinarith
    have hmulN : L.length * (50 * L.length + 30 * idx + 4 * n + 80) ≤ 170 * Pbig := by
      have h1 : L.length * (50 * L.length + 30 * idx + 4 * n + 80) ≤
          L.length * (50 * L.length + 34 * m + 80) := Nat.mul_le_mul_left _ (by omega)
      have h2 : L.length * (50 * L.length + 34 * m + 80) =
          50 * (L.length * L.length) + 34 * (L.length * m) + 80 * L.length := by ring
      omega
    have hget_le : (((sliceLe S n).filter (fun w => w.length == n)).getD idx []).length ≤ n := by
      set fl := (sliceLe S n).filter (fun w => w.length == n)
      by_cases hi : idx < fl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hmem := List.mem_filter.mp (List.getElem_mem hi)
        simp only [beq_iff_eq] at hmem; omega
      · rw [List.getD_eq_default _ _ (by omega)]; simp
    rw [List.getD_eq_getElem?_getD] at hget_le
    simp only [wUnOpCost, pairWord_length, tally_length, List.length_singleton, pNI, e1,
      List.getElem?_cons_zero, Option.getD_some] at *
    have hM_def : (y.length + 1) ^ D = M := rfl
    rw [hM_def]
    omega

/-- Executable binary search for the smallest dyadic index `d ∈ [lo, hi]` with
`r ≤ rankOf A (invDyadic d)`. -/
def bsearchCompl (A : Lang) (r : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | k + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if r ≤ rankOf A (invDyadic mid) then bsearchCompl A r k lo mid
    else bsearchCompl A r k (mid + 1) hi

/-- Loop invariant for `bsearchCompl`: after `k` halving steps with `hi - lo < 2 ^ k`, returns the
unique minimal dyadic index `d` satisfying `r ≤ rankOf A (invDyadic d)`. -/
theorem bsearchCompl_spec (A : Lang) (r : Nat) :
    ∀ (k lo hi : Nat),
      lo ≤ hi → hi - lo < 2 ^ k →
      (∀ d < lo, rankOf A (invDyadic d) < r) →
      r ≤ rankOf A (invDyadic hi) →
      (∀ d < bsearchCompl A r k lo hi, rankOf A (invDyadic d) < r) ∧
        r ≤ rankOf A (invDyadic (bsearchCompl A r k lo hi)) := by
  intro k
  induction k with
  | zero =>
    intro lo hi hle hspan hlo hhi
    have heq : lo = hi := by simp at hspan; omega
    subst heq
    exact ⟨hlo, hhi⟩
  | succ k ih =>
    intro lo hi hle hspan hlo hhi
    simp only [bsearchCompl]
    set mid := (lo + hi) / 2
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
    split_ifs with hmid
    · exact ih lo mid (by omega) (by omega) hlo hmid
    · have hmid_lt : mid < hi := by
        by_contra hge
        have heq : mid = hi := by omega
        rw [heq] at hmid; exact hmid hhi
      refine ih (mid + 1) hi (by omega) (by omega) (fun d hd => ?_) hhi
      exact lt_of_le_of_lt (rankOf_invDyadic_mono A (by omega : d ≤ mid)) (by omega)

/-- For `1 ≤ r`, any minimal `d` with `r ≤ rankOf A (invDyadic d)` satisfies `A (invDyadic d) = true`
and `rankOf A (invDyadic d) = r`, and is uniquely determined by these two properties. -/
theorem minimal_rank_characterization {A : Lang} {r d : Nat} (hr : 1 ≤ r)
    (hmin : ∀ x < d, rankOf A (invDyadic x) < r) (hge : r ≤ rankOf A (invDyadic d)) :
    A (invDyadic d) = true ∧ rankOf A (invDyadic d) = r ∧
      (∀ w : Word, A w = true → rankOf A w = r → invDyadic d = w) := by
  have hmem_eq : A (invDyadic d) = true ∧ rankOf A (invDyadic d) = r := by
    cases d with
    | zero =>
      have h0 := rankOf_invDyadic_zero A
      rw [invDyadic_zero] at h0 hge ⊢
      cases hA : A [] with
      | false => simp [hA] at h0; omega
      | true => simp [hA] at h0; exact ⟨rfl, by omega⟩
    | succ d' =>
      have hlt := hmin d' (Nat.lt_succ_self d')
      have hrec := rankOf_invDyadic_succ A d'
      cases hA : A (invDyadic (d' + 1)) with
      | false => simp [hA] at hrec; omega
      | true => simp [hA] at hrec; exact ⟨rfl, by omega⟩
  refine ⟨hmem_eq.1, hmem_eq.2, fun w hAw hrw => ?_⟩
  by_contra hne
  have hdy_ne : d ≠ dyadic w := fun heq => hne (by rw [heq, invDyadic_dyadic])
  rcases Nat.lt_or_gt_of_ne hdy_ne with hlt | hgt
  · have hpos_w : w ≠ [] := by
      intro hnil; subst hnil; simp [dyadic] at hlt
    have hrec := rankOf_prevShortlex A hpos_w
    rw [hAw] at hrec
    simp only [↓reduceIte] at hrec
    have hle : rankOf A (invDyadic d) ≤ rankOf A (invDyadic (dyadic w - 1)) :=
      rankOf_invDyadic_mono A (by omega)
    omega
  · have hlt' := hmin (dyadic w) hgt
    rw [invDyadic_dyadic] at hlt'
    omega

/-- For any sparse language `B`, there is a constant `K ≥ 1` such that for all `m ≥ K`,
`2 ^ (m - 1) ≤ rankOf (complLang B) (invDyadic (2 ^ m - 1))`. -/
theorem exists_compl_rank_lower_bound {B : Lang} (hSp : IsSparse B) :
    ∃ K : Nat, 1 ≤ K ∧ ∀ m : Nat, K ≤ m → 2 ^ (m - 1) ≤ rankOf (complLang B) (invDyadic (2 ^ m - 1)) := by
  rcases hSp with ⟨c, d, hB⟩
  rcases exists_forall_poly_le_two_pow (2 * c) d with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, le_max_right _ _, fun m hm => ?_⟩
  set w := invDyadic (2 ^ m - 1)
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hdy : dyadic w + 1 = 2 ^ m := by simp only [w, dyadic_invDyadic]; omega
  have hwlen : w.length = m := by
    rw [length_eq_log_dyadic, hdy]
    exact Nat.log_pow (by omega) m
  have hsum := rankOf_add_compl B w
  have hdy_eq : 2 ^ w.length + valMSB w = 2 ^ m := by
    have := dyadic_add_one w; omega
  have hrB : rankOf B w ≤ censusLe B m := by
    unfold rankOf censusLe
    rw [hwlen]
    exact List.length_filter_le _ _
  have h2c : 2 * censusLe B m ≤ 2 ^ m := by
    have h1' := hB m
    have h2' := hN₀ m (le_trans (le_max_left _ _) hm)
    nlinarith
  have hpow_half : 2 ^ m = 2 * 2 ^ (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ, mul_comm]
  omega

/-- Constructive binary-search unranking function on `complLang B`, parametrized by the
sparsity threshold `K` and input binary word length `L`. -/
def unrankComplWord (B : Lang) (K : Nat) (x : Word) : Word :=
  invDyadic (bsearchCompl (complLang B) (valMSB x) (x.length + K + 1) 0 (2 ^ (x.length + K + 1) - 1))

/-- Loop body for `progUnrankCompl`: performs one binary-search halving step on
`acc = pairWord (natToBin lo) (natToBin hi)` in environment `[bit, acc, tally M, x]`. -/
def progUnrankComplStep (pRk : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .sndW (.var 2))
      (.letE (.unary .halfBin (.binary .addBin (.var 1) (.var 0)))
        (.ite (.binary .leBin (.var 6) (call1 pRk (.unary .tailW (.unary .incBin (.var 0)))))
          (.binary .pairW (.var 2) (.var 0))
          (.binary .pairW (.unary .incBin (.var 0)) (.var 1)))))

/-- Concrete `WProg` implementing `unrankComplWord B K` given a `P`-ranker `pRk` for `complLang B`. -/
def progUnrankCompl (pRk : WProg) (K : Nat) : WProg :=
  .letE (.binary .appendW (.const (tally (K + 1))) (.unary .toUnaryLen (.var 0)))
    (.unary .tailW
      (.unary .incBin
        (.unary .fstW
          (.loopBits (.var 0) (.binary .pairW (.const []) (.var 0)) (progUnrankComplStep pRk)))))

/-- `unrankComplWord B K` is polynomial-time computable whenever `complLang B` is `P`-rankable. -/
theorem unrankComplWord_polyTimeFn {B : Lang} (K : Nat) (hRk : IsPRankable (complLang B)) :
    PolyTimeFn (unrankComplWord B K) := by
  rcases hRk with ⟨pRk, cR, dR, hpRk⟩
  set D := dR + 3
  set C := (K + 4) ^ (dR + 2) * (cR + 200) + 200
  refine ⟨progUnrankCompl pRk K, C, D, fun x => ?_⟩
  set M := x.length + K + 1
  have h1M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hloop : ∀ (bs : Word) (lo hi : Nat),
      lo ≤ 2 ^ M → hi ≤ 2 ^ M - 1 →
      ∃ (hi' u : Nat), hi' ≤ 2 ^ M - 1 ∧
        u ≤ bs.length * (cR * (M + 1) ^ dR + 40 * M + 80) ∧
        EvalLoopTo bs (progUnrankComplStep pRk) [tally M, x]
          (pairWord (natToBin lo) (natToBin hi))
          (pairWord (natToBin (bsearchCompl (complLang B) (valMSB x) bs.length lo hi))
            (natToBin hi')) u := by
    intro bs
    induction bs with
    | nil =>
      intro lo hi _ hhi
      exact ⟨hi, 0, hhi, by simp, evalLoopTo_nil _ _ _⟩
    | cons b bs ih =>
      intro lo hi hlo hhi
      set loW := natToBin lo
      set hiW := natToBin hi
      set acc := pairWord loW hiW
      set e0 := [[b], acc, tally M, x]
      have hloW_le : loW.length ≤ M + 1 := natToBin_length_le_of_lt_pow (by rw [pow_succ]; omega)
      have hhiW_le : hiW.length ≤ M := natToBin_length_le_of_lt_pow (by omega)
      have hacc_le : acc.length ≤ 3 * M + 3 := by simp only [acc, pairWord_length]; omega
      have hfst : EvalTo (.unary .fstW (.var 1)) e0 loW (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e0, acc] using evalTo_unary (op := .fstW) (evalTo_var 1 e0)
      set e1 := loW :: e0
      have hsnd : EvalTo (.unary .sndW (.var 2)) e1 hiW (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e1, e0, acc] using evalTo_unary (op := .sndW) (evalTo_var 2 e1)
      set e2 := hiW :: e1
      have hadd := evalTo_binary (op := .addBin) (evalTo_var 1 e2) (evalTo_var 0 e2)
      have hhalf := evalTo_unary (op := .halfBin) hadd
      set mid := (lo + hi) / 2
      set midW := natToBin mid
      have hmid_le : mid ≤ 2 ^ M - 1 := by omega
      have hmidW_le : midW.length ≤ M := natToBin_length_le_of_lt_pow (by omega)
      have hhalf_val : evalWUnOp .halfBin (evalWBinOp .addBin loW hiW) = midW := by
        simp [evalWUnOp, evalWBinOp, loW, hiW, midW, mid]
      have hmidE : EvalTo (.unary .halfBin (.binary .addBin (.var 1) (.var 0))) e2 midW
          (1 + 1 + wBinOpCost .addBin loW hiW + wUnOpCost .halfBin (natToBin (lo + hi))) := by
        simpa [evalWUnOp, evalWBinOp, e2, e1, loW, hiW, midW, mid] using hhalf
      set e3 := midW :: e2
      have hincM : EvalTo (.unary .incBin (.var 0)) e3 (natToBin (mid + 1)) (1 + (midW.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, e3, midW] using evalTo_unary (op := .incBin) (evalTo_var 0 e3)
      have hinvM : EvalTo (.unary .tailW (.unary .incBin (.var 0))) e3 (invDyadic mid)
          (1 + (midW.length + 1) + 1) := by
        simpa [evalWUnOp, wUnOpCost, invDyadic] using evalTo_unary (op := .tailW) hincM
      have hinv_len : (invDyadic mid).length ≤ M := by
        rw [invDyadic_length]
        have hlt : mid + 1 < 2 ^ (M + 1) := by rw [pow_succ]; omega
        have := Nat.log_lt_of_lt_pow (by omega) hlt
        omega
      rcases hpRk (invDyadic mid) with ⟨uR, huR, heR⟩
      have huR_M : uR ≤ cR * (M + 1) ^ dR :=
        le_trans huR (Nat.mul_le_mul_left cR (Nat.pow_le_pow_left (by omega) dR))
      have hcallR := evalTo_call1 hinvM heR
      have hvar6 : EvalTo (.var 6) e3 x 1 := by
        simpa [e3, e2, e1, e0] using evalTo_var 6 e3
      have hleE := evalTo_binary (op := .leBin) hvar6 hcallR
      have hrk_len : (natToBin (rankOf (complLang B) (invDyadic mid))).length ≤ M + 1 := by
        apply natToBin_length_le_of_lt_pow
        have hsum := rankOf_add_compl B (invDyadic mid)
        have hdy : 2 ^ (invDyadic mid).length + valMSB (invDyadic mid) = mid + 1 := by
          have h1 : mid + 1 = 2 ^ (invDyadic mid).length + valMSB (invDyadic mid) := by
            simpa using dyadic_add_one (invDyadic mid)
          exact h1.symm
        have h2 : 2 ^ M ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hadd_len : (natToBin (lo + hi)).length ≤ M + 1 := by
        apply natToBin_length_le_of_lt_pow
        rw [pow_succ]; omega
      by_cases hcond : valMSB x ≤ rankOf (complLang B) (invDyadic mid)
      · have hpT := evalTo_binary (op := .pairW) (evalTo_var 2 e3) (evalTo_var 0 e3)
        have hite := evalTo_ite_true (f := .binary .pairW (.unary .incBin (.var 0)) (.var 1))
          hleE (by simp [evalWBinOp, hcond]) hpT
        have hstep := evalTo_letE hfst (evalTo_letE hsnd (evalTo_letE hmidE hite))
        rcases ih lo mid hlo hmid_le with ⟨hi', u₂, hhi', hu₂, hrest⟩
        have hb : bsearchCompl (complLang B) (valMSB x) (b :: bs).length lo hi =
            bsearchCompl (complLang B) (valMSB x) bs.length lo mid := by
          simp [bsearchCompl, mid, hcond]
        rw [hb]
        refine ⟨hi', _, hhi', ?_, evalLoopTo_cons
          (by simpa [progUnrankComplStep, evalWBinOp, e3, e2, e1, e0, acc, loW, hiW, midW] using hstep)
          hrest⟩
        have hlo_rfl : (natToBin lo).length = loW.length := rfl
        have hhi_rfl : (natToBin hi).length = hiW.length := rfl
        have hmid_rfl : (natToBin mid).length = midW.length := rfl
        have hmul_s : (b :: bs).length * (cR * (M + 1) ^ dR + 40 * M + 80) =
            bs.length * (cR * (M + 1) ^ dR + 40 * M + 80) + (cR * (M + 1) ^ dR + 40 * M + 80) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        simp only [wUnOpCost, wBinOpCost, e3, e2, e1,
          List.getD_cons_zero, List.getD_cons_succ, hlo_rfl, hhi_rfl, hmid_rfl] at *
        have hmx1 : max loW.length hiW.length ≤ M + 1 := by omega
        have hmx2 : max x.length (natToBin (rankOf (complLang B) (invDyadic mid))).length ≤ M + 1 := by
          simp only [M]; omega
        omega
      · have hpF := evalTo_binary (op := .pairW) hincM (evalTo_var 1 e3)
        have hite := evalTo_ite_false (t := .binary .pairW (.var 2) (.var 0))
          hleE (by simp [evalWBinOp, hcond]) hpF
        have hstep := evalTo_letE hfst (evalTo_letE hsnd (evalTo_letE hmidE hite))
        rcases ih (mid + 1) hi (by omega) hhi with ⟨hi', u₂, hhi', hu₂, hrest⟩
        have hb : bsearchCompl (complLang B) (valMSB x) (b :: bs).length lo hi =
            bsearchCompl (complLang B) (valMSB x) bs.length (mid + 1) hi := by
          simp [bsearchCompl, mid, hcond]
        rw [hb]
        refine ⟨hi', _, hhi', ?_, evalLoopTo_cons
          (by simpa [progUnrankComplStep, evalWBinOp, e3, e2, e1, e0, acc, loW, hiW, midW] using hstep)
          hrest⟩
        have hinc_len : (natToBin (mid + 1)).length ≤ M + 1 :=
          natToBin_length_le_of_lt_pow (by rw [pow_succ]; omega)
        have hlo_rfl : (natToBin lo).length = loW.length := rfl
        have hhi_rfl : (natToBin hi).length = hiW.length := rfl
        have hmid_rfl : (natToBin mid).length = midW.length := rfl
        have hmul_s : (b :: bs).length * (cR * (M + 1) ^ dR + 40 * M + 80) =
            bs.length * (cR * (M + 1) ^ dR + 40 * M + 80) + (cR * (M + 1) ^ dR + 40 * M + 80) := by
          rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        simp only [wUnOpCost, wBinOpCost, e3, e2, e1,
          List.getD_cons_zero, List.getD_cons_succ, hlo_rfl, hhi_rfl, hmid_rfl] at *
        have hmx1 : max loW.length hiW.length ≤ M + 1 := by omega
        have hmx2 : max x.length (natToBin (rankOf (complLang B) (invDyadic mid))).length ≤ M + 1 := by
          simp only [M]; omega
        omega
  have htoU : EvalTo (.unary .toUnaryLen (.var 0)) [x] (tally x.length) (1 + (x.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 [x])
  have hM_E : EvalTo (.binary .appendW (.const (tally (K + 1))) (.unary .toUnaryLen (.var 0))) [x]
      (tally M) (((tally (K + 1)).length + 1) + (1 + (x.length + 1)) +
        wBinOpCost .appendW (tally (K + 1)) (tally x.length)) := by
    have happ : tally (K + 1) ++ tally x.length = tally M := by
      simp only [tally, ← List.replicate_add, M]; congr 1; omega
    simpa [evalWBinOp, happ] using evalTo_binary (op := .appendW) (evalTo_const (tally (K + 1)) [x]) htoU
  have hinit := evalTo_binary (op := .pairW) (evalTo_const [] [tally M, x]) (evalTo_var 0 [tally M, x])
  rcases hloop (tally M) 0 (2 ^ M - 1) (by omega) le_rfl with ⟨hi', uL, hhi', huL, hlp⟩
  set dRes := bsearchCompl (complLang B) (valMSB x) M 0 (2 ^ M - 1)
  have hlp' := evalTo_loopBits (evalTo_var 0 [tally M, x])
    (by simpa [evalWBinOp, natToBin_zero, natToBin_two_pow_sub_one] using hinit)
    (by simpa [tally_length, dRes] using hlp)
  have hfstOut := evalTo_unary (op := .fstW) hlp'
  have hincOut := evalTo_unary (op := .incBin) hfstOut
  have htailOut := evalTo_unary (op := .tailW) hincOut
  have hfull := evalTo_letE hM_E htailOut
  have hout_eq : evalWUnOp .tailW (evalWUnOp .incBin (evalWUnOp .fstW
      (pairWord (natToBin dRes) (natToBin hi')))) = unrankComplWord B K x := by
    simp [evalWUnOp, invDyadic, unrankComplWord, dRes, M]
  rw [hout_eq] at hfull
  refine ⟨_, ?_, hfull⟩
  have hdRes_le : dRes ≤ 2 ^ M := by
    have haux : ∀ (k lo hi : Nat), lo ≤ 2 ^ M → hi ≤ 2 ^ M - 1 →
        bsearchCompl (complLang B) (valMSB x) k lo hi ≤ 2 ^ M := by
      intro k
      induction k with
      | zero => intro lo _ hlo _; exact hlo
      | succ k ih =>
        intro lo hi hlo hhi
        simp only [bsearchCompl]
        split_ifs
        · exact ih lo ((lo + hi) / 2) hlo (by omega)
        · exact ih ((lo + hi) / 2 + 1) hi (by omega) hhi
    exact haux M 0 (2 ^ M - 1) (by omega) le_rfl
  have hdW_le : (natToBin dRes).length ≤ M + 1 := natToBin_length_le_of_lt_pow (by rw [pow_succ]; omega)
  have hhiW_le : (natToBin hi').length ≤ M := natToBin_length_le_of_lt_pow (by omega)
  set Pbig := (K + 4) ^ (dR + 2) * (x.length + 1) ^ D
  have hM_poly : M + 1 ≤ (K + 4) * (x.length + 1) := by simp only [M]; nlinarith
  have hM_pow : (M + 1) ^ (dR + 1) ≤ Pbig := by
    have h1 : (M + 1) ^ (dR + 1) ≤ ((K + 4) * (x.length + 1)) ^ (dR + 1) :=
      Nat.pow_le_pow_left hM_poly (dR + 1)
    have h2 : ((K + 4) * (x.length + 1)) ^ (dR + 1) =
        (K + 4) ^ (dR + 1) * (x.length + 1) ^ (dR + 1) := Nat.mul_pow _ _ _
    have h3 : (K + 4) ^ (dR + 1) ≤ (K + 4) ^ (dR + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (x.length + 1) ^ (dR + 1) ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul h3 h4)
  have hM_sq : (M + 1) ^ 2 ≤ Pbig := by
    have h1 : (M + 1) ^ 2 ≤ ((K + 4) * (x.length + 1)) ^ 2 := Nat.pow_le_pow_left hM_poly 2
    have h2 : ((K + 4) * (x.length + 1)) ^ 2 = (K + 4) ^ 2 * (x.length + 1) ^ 2 := Nat.mul_pow _ _ _
    have h3 : (K + 4) ^ 2 ≤ (K + 4) ^ (dR + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ D :=
      Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    exact le_trans h1 (by rw [h2]; exact Nat.mul_le_mul h3 h4)
  have hM_lin : M + 1 ≤ Pbig := le_trans (Nat.le_self_pow (by omega) _) hM_sq
  have h1p : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (by omega)
  have hC_dist : C * (x.length + 1) ^ D =
      cR * Pbig + 200 * Pbig + 200 * (x.length + 1) ^ D := by
    simp only [C, Pbig]; ring
  have hsum_step : uL ≤ cR * Pbig + 120 * Pbig := by
    have hm1 : M * (cR * (M + 1) ^ dR) ≤ cR * (M + 1) ^ (dR + 1) := by
      rw [pow_succ]
      have : M * (cR * (M + 1) ^ dR) = cR * ((M + 1) ^ dR * M) := by ring
      rw [this]
      exact Nat.mul_le_mul_left cR (Nat.mul_le_mul_left _ (by omega))
    have hm2 : M * (40 * M + 80) ≤ 120 * (M + 1) ^ 2 := by
      have : M * (40 * M + 80) ≤ (M + 1) * (120 * (M + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hsq : (M + 1) * (120 * (M + 1)) = 120 * (M + 1) ^ 2 := by ring
      omega
    have hdist : M * (cR * (M + 1) ^ dR + 40 * M + 80) =
        M * (cR * (M + 1) ^ dR) + M * (40 * M + 80) := by ring
    have hcR_le : cR * (M + 1) ^ (dR + 1) ≤ cR * Pbig := Nat.mul_le_mul_left cR hM_pow
    simp only [tally_length] at huL
    omega
  have hK_le : K + 1 ≤ M := by simp only [M]; omega
  have hx_le : x.length ≤ M := by simp only [M]; omega
  dsimp only
  simp only [wUnOpCost, wBinOpCost, pairWord_length, tally_length, List.length_nil, evalWUnOp,
    fstWord_pairWord, dRes] at *
  omega

/-- Elementary cubic upper bound `(a + b + 1) ^ 3 ≤ 8 * c ^ 3 + 8 * (a + 1) ^ 3` when `b ≤ c`. -/
theorem cube_add_le_eight_cube (a b c : Nat) (h : b ≤ c) :
    (a + b + 1) ^ 3 ≤ 8 * c ^ 3 + 8 * (a + 1) ^ 3 := by
  have hle : a + b + 1 ≤ 2 * max c (a + 1) := by omega
  have h1 : (a + b + 1) ^ 3 ≤ (2 * max c (a + 1)) ^ 3 := Nat.pow_le_pow_left hle 3
  have h2 : (2 * max c (a + 1)) ^ 3 = 8 * (max c (a + 1)) ^ 3 := by ring
  rcases le_total c (a + 1) with hca | hac
  · rw [max_eq_right hca] at h1 h2; omega
  · rw [max_eq_left hac] at h1 h2; omega

/-- **Hartmanis–Yesha `P`-Isomorphism Theorem:**
Every `P`-printable language `S` is `P`-isomorphic (`PIsomorphic S T`) to a tally language
`T` in `P` (specifically `T = isoTally S`). -/
theorem isPPrintable_implies_pIsomorphic_tally {S : Lang} (hS : IsPPrintable S) :
    ∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic S T := by
  set T := isoTally S
  have hT : IsTally T := isTally_isoTally S
  have hTP : InP T := isoTally_inP hS
  have hTPr : IsPPrintable T := isTally_and_inP_implies_isPPrintable hT hTP
  have hSpS : IsSparse S := isPPrintable_implies_isSparse hS
  have hSpT : IsSparse T := isTally_implies_isSparse hT
  rcases exists_compl_rank_lower_bound hSpS with ⟨KS, hKS1, hKS⟩
  rcases exists_compl_rank_lower_bound hSpT with ⟨KT, hKT1, hKT⟩
  -- Helper: `unrankComplWord` is an exact two-sided inverse to `rankOf (complLang _)` on complements.
  have hunrank_char : ∀ (B : Lang) (K : Nat), 1 ≤ K →
      (∀ m, K ≤ m → 2 ^ (m - 1) ≤ rankOf (complLang B) (invDyadic (2 ^ m - 1))) →
      ∀ r : Nat, 1 ≤ r →
        complLang B (unrankComplWord B K (natToBin r)) = true ∧
        rankOf (complLang B) (unrankComplWord B K (natToBin r)) = r ∧
        (∀ w : Word, complLang B w = true → rankOf (complLang B) w = r →
          unrankComplWord B K (natToBin r) = w) := by
    intro B K hK1 hK r hr
    set M := (natToBin r).length + K + 1
    have hM_ge : K ≤ M := by omega
    have h1M : 1 ≤ 2 ^ M := Nat.one_le_two_pow
    have hr_lt : r < 2 ^ (M - 1) := by
      have h1 : r < 2 ^ (natToBin r).length := by
        simpa [valMSB_natToBin] using valMSB_lt_two_pow (natToBin r)
      have h2 : 2 ^ (natToBin r).length ≤ 2 ^ (M - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hhi : r ≤ rankOf (complLang B) (invDyadic (2 ^ M - 1)) := le_trans (le_of_lt hr_lt) (hK M hM_ge)
    have hspec := bsearchCompl_spec (complLang B) r M 0 (2 ^ M - 1) (by omega) (by omega)
      (fun d hd => by omega) hhi
    simpa [unrankComplWord, valMSB_natToBin, M] using
      minimal_rank_characterization hr hspec.1 hspec.2
  -- Define `f` and `g`.
  let fOnS : Word → Word := fun x => tally (enc2 x.length (posInSlice S x))
  let gOnT : Word → Word := fun y => (sliceEq S (dec2 y.length).1).getD (dec2 y.length).2 []
  let f : Word → Word := fun x =>
    if S x then fOnS x else unrankComplWord T KT (natToBin (rankOf (complLang S) x))
  let g : Word → Word := fun y =>
    if T y then gOnT y else unrankComplWord S KS (natToBin (rankOf (complLang T) y))
  -- 1. `PolyTimeFn fOnS`
  have hfOnS : PolyTimeFn fOnS := by
    rcases hS with ⟨pPr, cP, dP, hpPr⟩
    let pFwd : WProg :=
      call1 progEnc2
        (.binary .pairW (.unary .toUnaryLen (.var 0))
          (call2 progPosInSlice (call1 pPr (.unary .toUnaryLen (.var 0))) (.var 0)))
    set D := 3 * dP + 8
    set C := 400 * (cP + 2) ^ 3 + 400
    refine ⟨pFwd, C, D, fun x => ?_⟩
    set n := x.length
    have htoU : EvalTo (.unary .toUnaryLen (.var 0)) [x] (tally n) (1 + (n + 1)) := by
      simpa [evalWUnOp, wUnOpCost, n] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 [x])
    rcases hpPr n with ⟨uPr, huPr, hePr⟩
    have hcallPr := evalTo_call1 htoU hePr
    rcases evalTo_progPosInSlice (sliceLe S n) x with ⟨uPos, huPos, hePos⟩
    have hcallPos := evalTo_call2 hcallPr (evalTo_var 0 [x]) hePos
    have hpos_eq : ((sliceLe S n).filter (fun u => (u.length == n) && shortlexLtBool u x)).length =
        posInSlice S x := by
      have h1 : (sliceLe S n).filter (fun u => (u.length == n) && shortlexLtBool u x) =
          (sliceEq S n).filter (fun u => shortlexLtBool u x) := by
        rw [← sliceLe_filter_length S n, List.filter_filter]
        congr 1; funext u; exact Bool.and_comm _ _
      simp [posInSlice, n, h1]
    have hpair := evalTo_binary (op := .pairW) htoU (by simpa [n, hpos_eq] using hcallPos)
    rcases evalTo_progEnc2 n (posInSlice S x) with ⟨uEnc, huEnc, heEnc⟩
    have hcallEnc := evalTo_call1 (by simpa [evalWBinOp] using hpair) heEnc
    refine ⟨_, ?_, by simpa [pFwd, fOnS, n] using hcallEnc⟩
    set L := encodeWordList (sliceLe S n)
    set M := (n + 1) ^ D
    have h1p : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hL_le : L.length ≤ n + uPr := by
      simpa [tally_length, L] using evalW_singleton_length_le (hePr uPr le_rfl)
    have hpos_le : posInSlice S x ≤ L.length := by
      unfold posInSlice
      calc ((sliceEq S n).filter _).length ≤ (sliceEq S n).length := List.length_filter_le _ _
        _ ≤ (sliceLe S n).length := censusEq_le_censusLe S n
        _ ≤ L.length := length_le_encodeWordList_length _
    have hL_B : L.length ≤ (cP + 2) * (n + 1) ^ (dP + 1) := by
      have h1 : n ≤ (n + 1) ^ (dP + 1) := le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) _)
      have h2 : (n + 1) ^ dP ≤ (n + 1) ^ (dP + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h3 : uPr ≤ cP * (n + 1) ^ (dP + 1) := le_trans huPr (Nat.mul_le_mul_left cP h2)
      have h4 : (cP + 2) * (n + 1) ^ (dP + 1) = cP * (n + 1) ^ (dP + 1) + 2 * (n + 1) ^ (dP + 1) := by ring
      omega
    set Pbig := (cP + 2) ^ 3 * M
    have hL_cube : L.length ^ 3 ≤ Pbig := by
      have h1 : ((cP + 2) * (n + 1) ^ (dP + 1)) ^ 3 = (cP + 2) ^ 3 * (n + 1) ^ (3 * dP + 3) := by
        rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
      exact le_trans (Nat.pow_le_pow_left hL_B 3)
        (by rw [h1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)))
    have hL_sq : L.length * L.length ≤ Pbig := by
      by_cases hL0 : L.length = 0
      · simp [hL0]
      · exact le_trans (by rw [pow_succ, pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)) hL_cube
    have hn_le_B : n ≤ (cP + 2) * (n + 1) ^ (dP + 1) := by
      have h1 : 1 ≤ cP + 2 := by omega
      have h2 : n ≤ (n + 1) ^ (dP + 1) := le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) _)
      exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
    have hL_n : L.length * n ≤ Pbig := by
      have hB2 : ((cP + 2) * (n + 1) ^ (dP + 1)) * ((cP + 2) * (n + 1) ^ (dP + 1)) ≤ Pbig := by
        have h1 : ((cP + 2) * (n + 1) ^ (dP + 1)) * ((cP + 2) * (n + 1) ^ (dP + 1)) =
            (cP + 2) ^ 2 * (n + 1) ^ (2 * dP + 2) := by
          rw [← pow_two, Nat.mul_pow, ← pow_mul]; congr 2; omega
        rw [h1]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
          (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega))
      exact le_trans (Nat.mul_le_mul hL_B hn_le_B) hB2
    have hL_P : L.length ≤ Pbig := by
      have h1 : cP + 2 ≤ (cP + 2) ^ 3 := Nat.le_self_pow (by omega) _
      have h2 : (n + 1) ^ (dP + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
      exact le_trans hL_B (Nat.mul_le_mul h1 h2)
    have huPr_P : uPr ≤ Pbig := by
      have h1 : cP ≤ (cP + 2) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by omega) (cP + 2))
      have h2 : (n + 1) ^ dP ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
      exact le_trans huPr (Nat.mul_le_mul h1 h2)
    have hlin : n + 1 ≤ M := Nat.le_self_pow (by simp only [D]; omega) _
    have hcube_M : (n + 1) ^ 3 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    have huPos_P : uPos ≤ 80 * Pbig + 20 := by
      have hmul : L.length * (24 * L.length + 4 * x.length + 40) =
          24 * (L.length * L.length) + 4 * (L.length * n) + 40 * L.length := by simp only [n]; ring
      omega
    have huEnc_P : uEnc ≤ 240 * Pbig + 240 * M + 30 := by
      have hsum_cube : (n + posInSlice S x + 1) ^ 3 ≤ 8 * L.length ^ 3 + 8 * (n + 1) ^ 3 :=
        cube_add_le_eight_cube n (posInSlice S x) L.length hpos_le
      omega
    have hdistC : C * M = 400 * Pbig + 400 * M := by simp only [C, Pbig]; ring
    dsimp only
    have hM_def : (x.length + 1) ^ D = M := rfl
    rw [hM_def]
    simp only [wBinOpCost, tally_length] at *
    omega
  -- 2. `PolyTimeFn gOnT`
  have hgOnT : PolyTimeFn gOnT := by
    rcases hS with ⟨pPr, cP, dP, hpPr⟩
    let pInv : WProg :=
      .letE (call1 progDec2 (.var 0))
        (.unary .sndW (call2 progNthOfLen (call1 pPr (.unary .fstW (.var 0))) (.var 0)))
    set D := 2 * dP + 6
    set C := 200 * (cP + 2) ^ 2 + 200
    refine ⟨pInv, C, D, fun y => ?_⟩
    set m := y.length
    set n := (dec2 m).1
    set idx := (dec2 m).2
    have hn_le : n ≤ m := dec2_fst_le m
    have hidx_le : idx ≤ m := dec2_snd_le m
    rcases evalTo_progDec2 y with ⟨uD, huD, heD⟩
    have hcallD := evalTo_call1 (evalTo_var 0 [y]) heD
    set pNI := pairWord (tally n) (tally idx)
    set e1 := [pNI, y]
    have hfstP : EvalTo (.unary .fstW (.var 0)) e1 (tally n) (1 + (pNI.length + 1)) := by
      simpa [evalWUnOp, wUnOpCost, e1, pNI] using evalTo_unary (op := .fstW) (evalTo_var 0 e1)
    rcases hpPr n with ⟨uPr, huPr, hePr⟩
    have hcallPr := evalTo_call1 hfstP hePr
    rcases evalTo_progNthOfLen (sliceLe S n) n idx with ⟨uNth, huNth, heNth⟩
    have hcallNth := evalTo_call2 hcallPr (evalTo_var 0 e1) heNth
    have hsndOut := evalTo_unary (op := .sndW) hcallNth
    have hlet := evalTo_letE hcallD hsndOut
    have hout_eq : evalWUnOp .sndW
        (pairWord [decide (idx < ((sliceLe S n).filter (fun w => w.length == n)).length)]
          (((sliceLe S n).filter (fun w => w.length == n)).getD idx [])) = gOnT y := by
      simp only [evalWUnOp, sndWord_pairWord, sliceLe_filter_length, gOnT, n, idx, m]
    rw [List.getD_eq_getElem?_getD] at hout_eq
    refine ⟨_, ?_, by simpa [pInv, hout_eq] using hlet⟩
    set L := encodeWordList (sliceLe S n)
    set M := (m + 1) ^ D
    have h1p : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
    have hlin : m + 1 ≤ M := Nat.le_self_pow (by simp only [D]; omega) _
    have hL_le : L.length ≤ n + uPr := by
      simpa [tally_length, L] using evalW_singleton_length_le (hePr uPr le_rfl)
    have hL_B : L.length ≤ (cP + 2) * (m + 1) ^ (dP + 1) := by
      have h1 : n ≤ (m + 1) ^ (dP + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) _)
      have h2 : (n + 1) ^ dP ≤ (m + 1) ^ (dP + 1) :=
        le_trans (Nat.pow_le_pow_left (by omega) dP) (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : uPr ≤ cP * (m + 1) ^ (dP + 1) := le_trans huPr (Nat.mul_le_mul_left cP h2)
      have h4 : (cP + 2) * (m + 1) ^ (dP + 1) = cP * (m + 1) ^ (dP + 1) + 2 * (m + 1) ^ (dP + 1) := by ring
      omega
    set Pbig := (cP + 2) ^ 2 * M
    have hL_sq : L.length * L.length ≤ Pbig := by
      have hsq : L.length * L.length = L.length ^ 2 := by ring
      rw [hsq]
      have h1 : ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 = (cP + 2) ^ 2 * (m + 1) ^ (2 * dP + 2) := by
        rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
      exact le_trans (Nat.pow_le_pow_left hL_B 2)
        (by rw [h1]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)))
    have hL_m : L.length * m ≤ Pbig := by
      have hm_le : m ≤ (cP + 2) * (m + 1) ^ (dP + 1) := by
        have h1 : 1 ≤ cP + 2 := by omega
        have h2 : m ≤ (m + 1) ^ (dP + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) _)
        exact le_trans h2 (Nat.le_mul_of_pos_left _ h1)
      have hsq : ((cP + 2) * (m + 1) ^ (dP + 1)) * ((cP + 2) * (m + 1) ^ (dP + 1)) =
          ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 := by ring
      have h1 : ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 ≤ Pbig := by
        have h2 : ((cP + 2) * (m + 1) ^ (dP + 1)) ^ 2 = (cP + 2) ^ 2 * (m + 1) ^ (2 * dP + 2) := by
          rw [Nat.mul_pow, ← pow_mul]; congr 2; omega
        rw [h2]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega))
      exact le_trans (Nat.mul_le_mul hL_B hm_le) (by rw [hsq]; exact h1)
    have hL_P : L.length ≤ Pbig := by
      have h1 : cP + 2 ≤ (cP + 2) ^ 2 := Nat.le_self_pow (by omega) _
      have h2 : (m + 1) ^ (dP + 1) ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
      exact le_trans hL_B (Nat.mul_le_mul h1 h2)
    have huPr_P : uPr ≤ Pbig := by
      have h1 : cP ≤ (cP + 2) ^ 2 := by nlinarith
      have h2 : (n + 1) ^ dP ≤ M :=
        le_trans (Nat.pow_le_pow_left (by omega) dP) (Nat.pow_le_pow_right (by omega) (by simp only [D]; omega))
      exact le_trans huPr (Nat.mul_le_mul h1 h2)
    have hsq_M : (m + 1) ^ 2 ≤ M := Nat.pow_le_pow_right (by omega) (by simp only [D]; omega)
    have huD_M : uD ≤ 40 * M := by nlinarith
    have hmulN : L.length * (50 * L.length + 30 * idx + 4 * n + 80) ≤ 170 * Pbig := by
      have h1 : L.length * (50 * L.length + 30 * idx + 4 * n + 80) ≤
          L.length * (50 * L.length + 34 * m + 80) := Nat.mul_le_mul_left _ (by omega)
      have h2 : L.length * (50 * L.length + 34 * m + 80) =
          50 * (L.length * L.length) + 34 * (L.length * m) + 80 * L.length := by ring
      omega
    have hget_le : (((sliceLe S n).filter (fun w => w.length == n)).getD idx []).length ≤ n := by
      set fl := (sliceLe S n).filter (fun w => w.length == n)
      by_cases hi : idx < fl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hmem := List.mem_filter.mp (List.getElem_mem hi)
        simp only [beq_iff_eq] at hmem; omega
      · rw [List.getD_eq_default _ _ (by omega)]; simp
    have hdistC : C * M = 200 * Pbig + 200 * M := by simp only [C, Pbig]; ring
    rw [List.getD_eq_getElem?_getD] at hget_le
    dsimp only
    have hM_def : (y.length + 1) ^ D = M := rfl
    rw [hM_def]
    simp only [wUnOpCost, pairWord_length, tally_length, List.length_singleton, pNI, e1,
      List.getElem?_cons_zero, Option.getD_some] at *
    omega
  -- 3. Combine into `PolyTimeFn f`, `PolyTimeFn g`, and exact bijection.
  have hf_poly : PolyTimeFn f :=
    polyTimeFn_ite (isPPrintable_implies_inP hS) hfOnS
      (polyTimeFn_comp (isPRankable_compl (isPPrintable_implies_isPRankable hS))
        (unrankComplWord_polyTimeFn KT (isPRankable_compl (isPPrintable_implies_isPRankable hTPr))))
  have hg_poly : PolyTimeFn g :=
    polyTimeFn_ite hTP hgOnT
      (polyTimeFn_comp (isPRankable_compl (isPPrintable_implies_isPRankable hTPr))
        (unrankComplWord_polyTimeFn KS (isPRankable_compl (isPPrintable_implies_isPRankable hS))))
  refine ⟨T, hT, hTP, f, g, hf_poly, hg_poly, ?_, ?_, ?_⟩
  · intro x
    cases hSx : S x with
    | true =>
      have hspec := posInSlice_spec hSx
      have hTf : T (fOnS x) = true := by
        simp [T, isoTally, fOnS, hspec.1]
      simp only [f, g, hSx, ↓reduceIte, hTf, gOnT, fOnS, tally_length, dec2_enc2, hspec.2]
    | false =>
      have hCSx : complLang S x = true := by simp [complLang, hSx]
      have hr_pos : 1 ≤ rankOf (complLang S) x := rankOf_pos_of_mem hCSx
      rcases hunrank_char T KT hKT1 hKT (rankOf (complLang S) x) hr_pos with ⟨hCTy, hrTy, _⟩
      have hTy : T (unrankComplWord T KT (natToBin (rankOf (complLang S) x))) = false := by
        simp [complLang] at hCTy; exact hCTy
      rcases hunrank_char S KS hKS1 hKS (rankOf (complLang S) x) hr_pos with ⟨_, _, huniqS⟩
      simp only [f, g, hSx, Bool.false_eq_true, ↓reduceIte, hTy, hrTy]
      exact huniqS x hCSx rfl
  · intro y
    cases hTy : T y with
    | true =>
      have hty_w : isTallyWord y = true := hT y hTy
      have hy_eq : y = tally y.length := eq_tally_of_isTallyWord hty_w
      have hidx_lt : (dec2 y.length).2 < censusEq S (dec2 y.length).1 := by
        simp [T, isoTally, hty_w] at hTy; exact hTy
      have hget_mem : gOnT y ∈ sliceEq S (dec2 y.length).1 := by
        simp only [gOnT]
        rw [List.getD_eq_getElem _ _ hidx_lt]
        exact List.getElem_mem hidx_lt
      have ⟨hglen, hgS⟩ := (mem_sliceEq S (dec2 y.length).1 (gOnT y)).mp hget_mem
      have hpos_g : posInSlice S (gOnT y) = (dec2 y.length).2 := by
        unfold posInSlice
        rw [hglen]
        exact filter_shortlexLt_length_of_pairwise (sliceEq_pairwise_shortlexLt S (dec2 y.length).1) hidx_lt
      simp only [f, g, hTy, ↓reduceIte, hgS, fOnS, hglen, hpos_g, enc2_dec2]
      exact hy_eq.symm
    | false =>
      have hCTy : complLang T y = true := by simp [complLang, hTy]
      have hr_pos : 1 ≤ rankOf (complLang T) y := rankOf_pos_of_mem hCTy
      rcases hunrank_char S KS hKS1 hKS (rankOf (complLang T) y) hr_pos with ⟨hCSx, hrSx, _⟩
      have hSx : S (unrankComplWord S KS (natToBin (rankOf (complLang T) y))) = false := by
        simp [complLang] at hCSx; exact hCSx
      rcases hunrank_char T KT hKT1 hKT (rankOf (complLang T) y) hr_pos with ⟨_, _, huniqT⟩
      simp only [f, g, hTy, Bool.false_eq_true, ↓reduceIte, hSx, hrSx]
      exact huniqT y hCTy rfl
  · intro x
    cases hSx : S x with
    | true =>
      have hspec := posInSlice_spec hSx
      simp [f, hSx, T, isoTally, fOnS, hspec.1]
    | false =>
      have hCSx : complLang S x = true := by simp [complLang, hSx]
      have hr_pos : 1 ≤ rankOf (complLang S) x := rankOf_pos_of_mem hCSx
      rcases hunrank_char T KT hKT1 hKT (rankOf (complLang S) x) hr_pos with ⟨hCTy, _, _⟩
      have hTy : T (unrankComplWord T KT (natToBin (rankOf (complLang S) x))) = false := by
        simp [complLang] at hCTy; exact hCTy
      simp [f, hSx, hTy]


/-! ## Section 2: Five Live Public `PNP` Bridges -/

/-- Finite-table `WProg` printer outputting `encodeWordList (sliceLe S (min n k))` on input `tally n`. -/
def progFinitePrint (S : Lang) : Nat → WProg
  | 0 => .const (encodeWordList (sliceLe S 0))
  | k + 1 =>
    .ite (call2 progLenLe (.var 0) (.const (tally k)))
      (progFinitePrint S k)
      (.const (encodeWordList (sliceLe S (k + 1))))

/-- Exact evaluation and linear-in-`n` step bound for `progFinitePrint S k`. -/
theorem evalTo_progFinitePrint (S : Lang) (k : Nat) :
    ∃ B : Nat, ∀ n : Nat,
      ∃ u ≤ B * (n + 1),
        EvalTo (progFinitePrint S k) [tally n] (encodeWordList (sliceLe S (min n k))) u := by
  induction k with
  | zero =>
    refine ⟨(encodeWordList (sliceLe S 0)).length + 2, fun n => ?_⟩
    refine ⟨(encodeWordList (sliceLe S 0)).length + 1, by nlinarith,
      by simpa [progFinitePrint, Nat.min_zero] using evalTo_const (encodeWordList (sliceLe S 0)) [tally n]⟩
  | succ k ih =>
    rcases ih with ⟨Bk, hBk⟩
    set L := (encodeWordList (sliceLe S (k + 1))).length
    refine ⟨Bk + L + 20 * k + 40, fun n => ?_⟩
    have heL := evalTo_progLenLe_exact (tally n) (tally k)
    have hcall := evalTo_call2 (evalTo_var 0 [tally n]) (evalTo_const (tally k) [tally n]) heL
    simp only [tally_length] at heL hcall
    by_cases hle : n ≤ k
    · rcases hBk n with ⟨uR, huR, heR⟩
      have hite := evalTo_ite_true (f := .const (encodeWordList (sliceLe S (k + 1))))
        hcall (by simp [hle]) heR
      have hmin : min n (k + 1) = min n k := by omega
      rw [hmin]
      refine ⟨_, ?_, hite⟩
      simp only [List.getD_cons_zero, tally_length]
      nlinarith
    · have hite := evalTo_ite_false (t := progFinitePrint S k)
        hcall (by simp [hle]) (evalTo_const (encodeWordList (sliceLe S (k + 1))) [tally n])
      have hmin : min n (k + 1) = k + 1 := by omega
      rw [hmin]
      refine ⟨_, ?_, hite⟩
      simp only [List.getD_cons_zero, tally_length]
      nlinarith

/-- Helper: maximum word length in a finite list of binary words. -/
def maxWordLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxWordLen ws)

/-- Every member of `ws` has length at most `maxWordLen ws`. -/
theorem length_le_maxWordLen {ws : List Word} {w : Word} (h : w ∈ ws) :
    w.length ≤ maxWordLen ws := by
  induction ws with
  | nil => simp at h
  | cons a tl ih =>
    simp only [maxWordLen]
    rcases List.mem_cons.mp h with rfl | h'
    · exact le_max_left _ _
    · exact le_trans (ih h') (le_max_right _ _)

/-- **Bridge 1a (`PNP.FiniteAutomata` — Finite Support `P`-Printability & Regularity):**
Every finite binary word list `ws : List Word` defines a language `PNP.FiniteAutomata.decideWord ws`
that is simultaneously `P`-printable, polynomially sparse, in `P`, `P`-rankable, `P`-isomorphic to
a tally set in `P`, and regular via the compiled automaton `PNP.FiniteAutomata.compile ws`. -/
theorem finite_support_isPPrintable_and_regular (ws : List Word) :
    let L : Lang := PNP.FiniteAutomata.decideWord ws
    IsPPrintable L ∧ IsSparse L ∧ InP L ∧ IsPRankable L ∧
      (∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic L T) ∧
      Language.IsRegular ({x : Word | L x = true} : Language Bool) ∧
      (∀ x : Word, x ∈ (PNP.FiniteAutomata.compile ws).accepts ↔ L x = true) := by
  intro L
  have hPrint : IsPPrintable L := by
    set M := maxWordLen ws
    rcases evalTo_progFinitePrint L M with ⟨B, hB⟩
    refine ⟨progFinitePrint L M, B, 1, fun n => ?_⟩
    rcases hB n with ⟨u, hu, he⟩
    have hsl : sliceLe L (min n M) = sliceLe L n := by
      apply eq_of_pairwise_shortlexLt_of_mem_iff
        (sliceLe_pairwise_shortlexLt L (min n M)) (sliceLe_pairwise_shortlexLt L n)
      intro x
      simp only [mem_sliceLe]
      constructor
      · rintro ⟨hlen, hL⟩; exact ⟨le_trans hlen (Nat.min_le_left n M), hL⟩
      · rintro ⟨hlen, hL⟩
        have hmem : x ∈ ws := (PNP.FiniteAutomata.decideWord_iff ws x).mp hL
        have hM : x.length ≤ M := length_le_maxWordLen hmem
        exact ⟨Nat.le_min.mpr ⟨hlen, hM⟩, hL⟩
    rw [hsl] at he
    exact ⟨u, by simpa using hu, he⟩
  have hReg : Language.IsRegular ({x : Word | L x = true} : Language Bool) := by
    have hset : ({x : Word | L x = true} : Language Bool) = ({x : Word | x ∈ ws} : Language Bool) := by
      ext x; exact PNP.FiniteAutomata.decideWord_iff ws x
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular ws
  have hAcc : ∀ x : Word, x ∈ (PNP.FiniteAutomata.compile ws).accepts ↔ L x = true := by
    intro x
    exact (PNP.FiniteAutomata.compile_accepts ws x).trans (PNP.FiniteAutomata.decideWord_iff ws x).symm
  exact ⟨hPrint, isPPrintable_implies_isSparse hPrint, isPPrintable_implies_inP hPrint,
    isPPrintable_implies_isPRankable hPrint, isPPrintable_implies_pIsomorphic_tally hPrint, hReg, hAcc⟩

/-- **Bridge 1b (`PNP.FiniteAutomata` — Compiled Prefix DFAs for `P`-Printable Sets):**
For any language `S` and length bound `n`, `PNP.FiniteAutomata.compile (sliceLe S n)` is a concrete
DFA recognizing `S^{≤n}` whose support list is regular and matches the polynomial-time printer's
output whenever `IsPPrintable S`. -/
theorem pPrintable_prefix_dfa_bridge (S : Lang) (n : Nat) :
    (∀ x : Word, x ∈ (PNP.FiniteAutomata.compile (sliceLe S n)).accepts ↔
      x.length ≤ n ∧ S x = true) ∧
    Language.IsRegular ({x : Word | x.length ≤ n ∧ S x = true} : Language Bool) := by
  have h1 : ∀ x : Word, x ∈ (PNP.FiniteAutomata.compile (sliceLe S n)).accepts ↔
      x.length ≤ n ∧ S x = true := by
    intro x
    exact (PNP.FiniteAutomata.compile_accepts (sliceLe S n) x).trans (mem_sliceLe S n x)
  have h2 : Language.IsRegular ({x : Word | x.length ≤ n ∧ S x = true} : Language Bool) := by
    have hset : ({x : Word | x.length ≤ n ∧ S x = true} : Language Bool) =
        ({x : Word | x ∈ sliceLe S n} : Language Bool) := by
      ext x; exact (mem_sliceLe S n x).symm
    rw [hset]
    exact PNP.FiniteAutomata.list_language_regular (sliceLe S n)
  exact ⟨h1, h2⟩

/-- Bounded Peano proof-existence tally language for a fixed sentence code `φ`:
`1^n ∈ peanoProofTally φ ↔ ∃ d ≤ n, checkProofPeanoNat d φ = true`. -/
def peanoProofTally (φ : Nat) : Lang :=
  fun y => isTallyWord y && (List.range (y.length + 1)).any
    (fun d => PNP.ComputablePeanoProof.checkProofPeanoNat d φ)

/-- **Bridge 2 (`PNP.ComputablePeanoProof` — Bounded Peano Proof Tally Languages):**
For every Peano sentence code `φ`, `peanoProofTally φ` is a `1`-sparse tally language whose
membership on `1^n` is equivalent to the existence of a Peano proof of `φ` with Gödel code
`d ≤ n`; proof checking is primitive recursive (`primrecPred_proof_peano`); and under `E = NE`,
if `peanoProofTally φ ∈ NP` then it lies in `P` and is `P`-printable. -/
theorem peano_bounded_proof_tally_bridge (φ : Nat) :
    IsTally (peanoProofTally φ) ∧
    IsOneSparse (peanoProofTally φ) ∧
    IsSparse (peanoProofTally φ) ∧
    (∀ n : Nat, peanoProofTally φ (tally n) = true ↔
      ∃ d ≤ n, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ) ∧
    PrimrecPred (fun p : Nat × Nat =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    ((∀ L : Lang, InNE L → InE L) → InNP (peanoProofTally φ) →
      InP (peanoProofTally φ) ∧ IsPPrintable (peanoProofTally φ)) := by
  have hTally : IsTally (peanoProofTally φ) := by
    intro y hy; simp [peanoProofTally] at hy; exact hy.1
  have hOne : IsOneSparse (peanoProofTally φ) := isTally_implies_isOneSparse hTally
  have hSp : IsSparse (peanoProofTally φ) := isTally_implies_isSparse hTally
  have hIff : ∀ n : Nat, peanoProofTally φ (tally n) = true ↔
      ∃ d ≤ n, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ := by
    intro n
    simp only [peanoProofTally, isTallyWord_tally, Bool.true_and, tally_length,
      List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨d, hd, hchk⟩
      exact ⟨d, by omega, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mp hchk⟩
    · rintro ⟨d, hd, hpf⟩
      exact ⟨d, by omega, (PNP.ComputablePeanoProof.checkProofPeanoNat_iff d φ).mpr hpf⟩
  have hCollapse : (∀ L : Lang, InNE L → InE L) → InNP (peanoProofTally φ) →
      InP (peanoProofTally φ) ∧ IsPPrintable (peanoProofTally φ) := by
    intro hENE hNP
    have hP : InP (peanoProofTally φ) :=
      hy84_four_way_collapse.1.mp hENE (peanoProofTally φ) hTally hNP
    exact ⟨hP, isTally_and_inP_implies_isPPrintable hTally hP⟩
  exact ⟨hTally, hOne, hSp, hIff, PNP.ComputablePeanoProof.primrecPred_proof_peano, hCollapse⟩

/-- **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem` — Alternation/Space Simulations & Density Collapse):**
Pairs the Chandra–Kozen–Stockmeyer `APTIME = PSPACE`, `ALOGSPACE = P`, and `APSPACE = EXPTIME`
two-way simulation theorems with Hartmanis–Yesha's `E = NE ↔ SPARSE ∩ NP ⊆ P` collapse, the
upward `E = NE → EXP = NEXP` padding translation, and the unconditional `TALLY ∩ E ⊄ P` separation. -/
theorem hy84_cks_alternation_density_bridge :
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] = L x ∧
          ∀ t' q, PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init
              (x.length ^ k + k) [] t' q →
            q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
              ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    ((∀ L : Lang, InNE L → InE L) ↔ (∀ S : Lang, IsSparse S → InNP S → InP S)) ∧
    ((∀ L : Lang, InNE L → InE L) → (∀ L : Lang, InNEXP L → InEXP L)) ∧
    (∃ T : Lang, IsTally T ∧ InE T ∧ ¬ InP T) := by
  rcases exists_tally_inE_outside_P with ⟨T, hT, _, _, hE, hNotP, _, _⟩
  exact ⟨PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
    ⟨fun h => hy84_four_way_collapse.2.2.1.mp (hy84_four_way_collapse.2.1.mp
      (hy84_four_way_collapse.1.mp h)),
     hy84_four_way_collapse.2.2.2.mp⟩,
    hy84_E_eq_NE_implies_EXP_eq_NEXP,
    ⟨T, hT, hE, hNotP⟩⟩

/-- **Bridge 4 (`PNP.SelfReduciblePSPACE` — QBF Oracle Non-Uniformity vs. Sparse Census Reduction):**
Contrasts the unconditional impossibility of a single uniform solver for self-reducible `TQBF^A`
across `QBFCollapsingOracle`s (even with unbounded fuel off `bstarQBF`) against Hartmanis–Yesha's
uniform census-and-bit-extraction collapse for sparse `NP` sets, its `1`-sparse `UP`/`UE`
counterpart, and the `n = 2` non-unique-census sharpness witness. -/
theorem hy84_selfReducible_qbf_bridge :
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (¬ ∃ e : Nat, ∀ A : Word → Bool, PNP.SelfReduciblePSPACE.QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ PNP.SelfReduciblePSPACE.OracleQBF.Sat A x)) ∧
    ((∀ L : Lang, InNE L → InE L) ↔ (∀ S : Lang, IsSparse S → InNP S → IsPPrintable S)) ∧
    ((∀ L : Lang, InUE L → InE L) ↔ (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S)) ∧
    (censusEq demoAmbig 2 = 2 ∧ tallyBitLang demoAmbig (tally (enc4 2 1 0 0)) = true ∧
      ((sliceEq demoAmbig 2).getD 0 []).getD 0 false = false) := by
  exact ⟨PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.SelfReduciblePSPACE.no_uniform_qbf_collapsing_solver,
    ⟨fun h => hy84_four_way_collapse.2.1.mp (hy84_four_way_collapse.1.mp h),
     fun h => hy84_four_way_collapse.2.2.2.mp (hy84_four_way_collapse.2.2.1.mp h)⟩,
    ⟨fun h => hy84_oneSparse_P_pPrintable_iff_E_eq_UE.2.1.mp
      (hy84_oneSparse_P_pPrintable_iff_E_eq_UE.1.mp h),
     hy84_oneSparse_P_pPrintable_iff_E_eq_UE.2.2.mp⟩,
    ⟨non_unique_census_sharpness_n2.1, non_unique_census_sharpness_n2.2.2.2.2.2.1,
     non_unique_census_sharpness_n2.2.2.2.2.2.2.1⟩⟩

/-- **Bridge 5 (`PNP.GrandBarrierSynthesis` — Unconditional Separations & Four-Barrier Context):**
Unites the choice-free active-variable SAT equivalence and constructive Shannon non-uniform lower
bound, the full four-barrier synthesis (relativization vs. white-box non-extensionality, natural
proofs vs. anti-largeness, quartic tableau ceiling, and Williams/meta-complexity polarity), and
Hartmanis–Yesha's unconditional density separations and conditional collapse characterizations. -/
theorem hy84_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (InP univLang ∧ IsPRankable univLang ∧ ¬ IsPPrintable univLang) ∧
    (∃ T : Lang, IsTally T ∧ IsOneSparse T ∧ InE T ∧ ¬ InP T ∧ ¬ IsPPrintable T ∧ ¬ IsPRankable T) ∧
    ((∀ L : Lang, InNE L → InE L) ↔ (∀ S : Lang, IsSparse S → InNP S → IsPPrintable S)) ∧
    ((∀ L : Lang, InUE L → InE L) ↔ (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have _ : PNP.OracleComplexityClasses.InPA
      PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) := hbar.1.1.1
  rcases exists_tally_inE_outside_P with ⟨T, hT, h1, _, hE, hNotP, hNotPr, hNotRk⟩
  exact ⟨hcf.1, hcf.2.1,
    ⟨univ_inP_isPRankable_not_pPrintable.1, univ_inP_isPRankable_not_pPrintable.2.2.1,
     univ_inP_isPRankable_not_pPrintable.2.2.2.2⟩,
    ⟨T, hT, h1, hE, hNotP, hNotPr, hNotRk⟩,
    ⟨fun h => hy84_four_way_collapse.2.1.mp (hy84_four_way_collapse.1.mp h),
     fun h => hy84_four_way_collapse.2.2.2.mp (hy84_four_way_collapse.2.2.1.mp h)⟩,
    ⟨fun h => hy84_oneSparse_P_pPrintable_iff_E_eq_UE.2.1.mp
      (hy84_oneSparse_P_pPrintable_iff_E_eq_UE.1.mp h),
     hy84_oneSparse_P_pPrintable_iff_E_eq_UE.2.2.mp⟩⟩

/-! ## Section 3: Unified Hartmanis–Yesha (1984) Master Atlas Synthesis -/

/-- **Complete Hartmanis–Yesha (1984) Atlas Synthesis:**
Unifies all core results formalized across the four modules:
1. Flagship Theorem 1 (Four-Way Collapse: `E = NE ↔ TALLY ∩ NP ⊆ P ↔ SPARSE ∩ NP ⊆ P ↔ SPARSE ∩ NP ⊆ PPrintable`),
2. Flagship Theorem 2 (`1`-Sparse `P`-Printability Equivalence: `E = UE ↔ TALLY ∩ UP ⊆ P ↔ 1-SPARSE ∩ P ⊆ PPrintable`),
3. Upward Padding Translation (`E = NE → EXP = NEXP`),
4. `P`-Printable / `P`-Rankable Closure & `P`-Isomorphism Lattice (intersection with `P`, union,
   complement of `P`-rankable, `P`-rankable ⊆ `P`, and `P`-isomorphism to a tally set in `P`),
5. All four unconditional separations & sharpness witnesses (`{0,1}^*`, `diagTally ∈ E \ P`,
   `n = 2` non-unique-census sharpness, and `n = 3` kernel-checked `decide` witnesses),
6. All five live public `PNP` bridges (`FiniteAutomata`, `ComputablePeanoProof`,
   `CKSAPTimeEqPSPACETheorem`, `SelfReduciblePSPACE`, `GrandBarrierSynthesis`). -/
theorem hy84_complete_atlas_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (((∀ L : Lang, InNE L → InE L) ↔ (∀ T : Lang, IsTally T → InNP T → InP T)) ∧
      ((∀ T : Lang, IsTally T → InNP T → InP T) ↔
        (∀ S : Lang, IsSparse S → InNP S → IsPPrintable S)) ∧
      ((∀ S : Lang, IsSparse S → InNP S → IsPPrintable S) ↔
        (∀ S : Lang, IsSparse S → InNP S → InP S)) ∧
      ((∀ S : Lang, IsSparse S → InNP S → InP S) ↔ (∀ L : Lang, InNE L → InE L))) ∧
    (((∀ L : Lang, InUE L → InE L) ↔ (∀ T : Lang, IsTally T → InUP T → InP T)) ∧
      ((∀ T : Lang, IsTally T → InUP T → InP T) ↔
        (∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S)) ∧
      ((∀ S : Lang, IsOneSparse S → InP S → IsPPrintable S) ↔ (∀ L : Lang, InUE L → InE L))) ∧
    ((∀ L : Lang, InNE L → InE L) → (∀ L : Lang, InNEXP L → InEXP L)) ∧
    ((∀ S A : Lang, IsPPrintable S → InP A → IsPPrintable (fun w => S w && A w)) ∧
      (∀ S₁ S₂ : Lang, IsPPrintable S₁ → IsPPrintable S₂ → IsPPrintable (fun w => S₁ w || S₂ w)) ∧
      (∀ S : Lang, IsPRankable S → IsPRankable (complLang S)) ∧
      (∀ S : Lang, IsPRankable S → InP S) ∧
      (∀ S : Lang, IsPPrintable S → ∃ T : Lang, IsTally T ∧ InP T ∧ PIsomorphic S T)) ∧
    ((InP univLang ∧ IsExpDense univLang ∧ IsPRankable univLang ∧
        ¬ IsSparse univLang ∧ ¬ IsPPrintable univLang) ∧
      (∃ T : Lang, IsTally T ∧ IsOneSparse T ∧ IsSparse T ∧ InE T ∧
        ¬ InP T ∧ ¬ IsPPrintable T ∧ ¬ IsPRankable T) ∧
      (censusEq demoAmbig 2 = 2 ∧ tallyBitLang demoAmbig (tally (enc4 2 1 0 0)) = true ∧
        ((sliceEq demoAmbig 2).getD 0 []).getD 0 false = false) ∧
      (censusEq demoSparse3 3 = 3 ∧
        reconstructSliceExec
          (fun n c => tallyCountLang demoSparse3 (tally (enc2 n c)))
          (fun n c i j => tallyBitLang demoSparse3 (tally (enc4 n c i j))) 5 3 =
          sliceEq demoSparse3 3)) ∧
    ((∀ ws : List Word, IsPPrintable (PNP.FiniteAutomata.decideWord ws) ∧
        Language.IsRegular ({x : Word | PNP.FiniteAutomata.decideWord ws x = true} : Language Bool)) ∧
      (∀ φ : Nat, IsTally (peanoProofTally φ) ∧
        (∀ n : Nat, peanoProofTally φ (tally n) = true ↔
          ∃ d ≤ n, FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano d φ)) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang)) := by
  have hbar := hy84_grand_barrier_bridge
  exact ⟨hy84_four_way_collapse,
    hy84_oneSparse_P_pPrintable_iff_E_eq_UE,
    hy84_E_eq_NE_implies_EXP_eq_NEXP,
    ⟨fun _ _ hS hA => isPPrintable_inter_inP hS hA,
     fun _ _ h₁ h₂ => isPPrintable_union h₁ h₂,
     fun _ hS => isPRankable_compl hS,
     fun _ hS => isPRankable_implies_inP hS,
     fun _ hS => isPPrintable_implies_pIsomorphic_tally hS⟩,
    ⟨univ_inP_isPRankable_not_pPrintable,
     exists_tally_inE_outside_P,
     ⟨non_unique_census_sharpness_n2.1, non_unique_census_sharpness_n2.2.2.2.2.2.1,
      non_unique_census_sharpness_n2.2.2.2.2.2.2.1⟩,
     ⟨demoSparse3_decide_witnesses.1, demoSparse3_decide_witnesses.2.2.2.2.1⟩⟩,
    ⟨fun ws => ⟨(finite_support_isPPrintable_and_regular ws).1,
       (finite_support_isPPrintable_and_regular ws).2.2.2.2.2.1⟩,
     fun φ => ⟨(peano_bounded_proof_tally_bridge φ).1, (peano_bounded_proof_tally_bridge φ).2.2.2.1⟩,
     hy84_cks_alternation_density_bridge.1.2.1,
     hy84_selfReducible_qbf_bridge.1,
     hbar.2.1⟩⟩

end PNP.HY84

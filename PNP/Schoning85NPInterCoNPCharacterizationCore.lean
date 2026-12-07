/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Schoning85RobustOracleMachineCore

/-!
# Schöning (1985): Universal `NP ∩ co-NP` & `NP` Upper Bounds via Transcript Verification

This module proves the universal upper-bound half of Uwe Schöning,
*"Robust algorithms: A different approach to oracles"*, *Theoretical Computer Science*,
Vol. 40, pp. 57–66 (1985), `doi:10.1016/0304-3975(85)90158-6`, over the concrete
deterministic multi-stack oracle machine model defined in
`PNP.Schoning85RobustOracleMachineCore`:

1. **Reusable Query-Free `Prog` Primitives (`eqWordProg`, `encWordProg`, `decWordProg`):**
   - Non-destructive word equality, self-delimiting pair encoding, and prefix-time pair
     decoding (`≤ 9 * x.length + 13` steps independent of the trailing payload length).

2. **Universal Upper Bounds (Even for Arbitrary / Undecidable Oracles):**
   - `schoning85_p1help_subset_np`: `∀ H L, InP1Help H L → InNP L`.
   - `schoning85_phelp_subset_np_inter_conp`: `∀ H L, InPHelp H L → InNP L ∧ InCoNP L`.
   Proven via a concrete polynomial-time query-free transcript verifier `transcriptVerifier M c d`
   that simulates `M` while tracking previously queried strings in a self-delimiting history
   stack and drawing answers for fresh queries from a polynomial-length bitstring witness `w`.

The matching completeness theorems (`NP ∩ co-NP ⊆ P_help(U_NP)`, `NP ⊆ P_{1-help}(U_NP)`),
Turing closure, structural equivalences, and sharpness theorems are formalized in
`PNP.Schoning85ClosureEquivalencesAndSharpnessTheorem`.
-/

namespace Schoning85

/-! ### Section 1: Reusable Query-Free `Prog` Primitives (Equality, Encoding, Decoding) -/

/-- Invertibility characterization of `decPairAux`: `decPairAux acc z = some (x, rest)` iff
    `∃ w, z = encWord w ++ rest ∧ x = acc.reverse ++ w`. -/
theorem decPairAux_eq_some_iff (acc z : Word) (x rest : Word) :
    decPairAux acc z = some (x, rest) ↔ ∃ w, z = encWord w ++ rest ∧ x = acc.reverse ++ w := by
  constructor
  · intro h
    match z with
    | [] => simp [decPairAux] at h
    | [_] => simp [decPairAux] at h
    | false :: false :: tl =>
      simp only [decPairAux] at h
      obtain ⟨w, htl, hx⟩ := (decPairAux_eq_some_iff (false :: acc) tl x rest).mp h
      refine ⟨false :: w, by simp [encWord, htl], by simpa [List.reverse_cons, List.append_assoc] using hx⟩
    | false :: true :: tl =>
      simp only [decPairAux] at h
      obtain ⟨w, htl, hx⟩ := (decPairAux_eq_some_iff (true :: acc) tl x rest).mp h
      refine ⟨true :: w, by simp [encWord, htl], by simpa [List.reverse_cons, List.append_assoc] using hx⟩
    | true :: false :: tl =>
      simp only [decPairAux, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨[], by simp [encWord, h.2], by simp [h.1]⟩
    | true :: true :: _ => simp [decPairAux] at h
  · rintro ⟨w, rfl, rfl⟩
    induction w generalizing acc with
    | nil => simp [encWord, decPairAux]
    | cons b tl ih =>
      cases b <;> simp [encWord, decPairAux, ih, List.append_assoc]

/-- `decPair z = some (x, rest)` iff `z = encPair x rest`. -/
theorem decPair_eq_some_iff (z x rest : Word) :
    decPair z = some (x, rest) ↔ z = encPair x rest := by
  constructor
  · intro h
    obtain ⟨w, hz, hx⟩ := (decPairAux_eq_some_iff [] z x rest).mp h
    simp only [List.reverse_nil, List.nil_append] at hx
    subst hx; exact hz
  · rintro rfl; exact decPair_encPair x rest

/-- Helper: `list_getD_set_self` and `list_getD_set_ne` specializations for clean `Prog` proofs. -/
private theorem getD_set_self' {l : List Word} {r : Nat} {w : Word} (hr : r < l.length) :
    (l.set r w).getD r [] = w := by
  simp [List.getD_eq_getElem?_getD, hr]

private theorem getD_set_ne' {l : List Word} {r₁ r₂ : Nat} {w : Word} (hne : r₁ ≠ r₂) :
    (l.set r₁ w).getD r₂ [] = l.getD r₂ [] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem regs_eq_of_getD' {l₁ l₂ : List Word} (hlen : l₁.length = l₂.length)
    (hget : ∀ i, l₁.getD i [] = l₂.getD i []) : l₁ = l₂ := by
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := hget i
  simpa [List.getD_eq_getElem?_getD, hi₁, hi₂] using h

private theorem getD_set_ite (l : List Word) (r i : Nat) (w : Word) :
    (l.set r w).getD i [] = if i = r ∧ r < l.length then w else l.getD i [] := by
  by_cases hir : i = r
  · subst hir
    by_cases hr : i < l.length
    · rw [getD_set_self' hr]; simp [hr]
    · rw [List.set_eq_of_length_le (Nat.le_of_not_lt hr)]; simp [hr]
  · rw [getD_set_ne' (Ne.symm hir)]; simp [hir]

/-- Non-destructive equality test between registers `rA` and `rB`.
    Assuming `rFlag`, `rTmpA`, `rTmpB` start empty and all 5 registers are distinct, restores `rA`
    and `rB` verbatim, clears `rTmpA` and `rTmpB`, and sets `rFlag` to `[true]` iff `wA = wB`. -/
def eqWordProg (rA rB rFlag rTmpA rTmpB : Nat) : Prog :=
  .seq (.push rFlag true)
    (.seq
      (.whileNonEmpty rA
        (.popBranch rA .skip
          (.seq (.push rTmpA false)
            (.popBranch rB (clearReg rFlag)
              (.push rTmpB false)
              (.seq (.push rTmpB true) (clearReg rFlag))))
          (.seq (.push rTmpA true)
            (.popBranch rB (clearReg rFlag)
              (.seq (.push rTmpB false) (clearReg rFlag))
              (.push rTmpB true)))))
      (.seq
        (.popBranch rB .skip
          (.seq (.push rTmpB false) (clearReg rFlag))
          (.seq (.push rTmpB true) (clearReg rFlag)))
        (.seq (revMove rTmpA rA) (revMove rTmpB rB))))

/-- `eqWordProg` is query-free. -/
theorem eqWordProg_queryFree (rA rB rFlag rTmpA rTmpB : Nat) :
    (eqWordProg rA rB rFlag rTmpA rTmpB).IsQueryFree := by
  simp [eqWordProg, Prog.IsQueryFree, clearReg_queryFree, revMove_queryFree]

private theorem eqWordProg_loop_exec (A : Word → Bool) (rA rB rFlag rTmpA rTmpB : Nat)
    (hAB : rA ≠ rB) (hAF : rA ≠ rFlag) (hATA : rA ≠ rTmpA) (hATB : rA ≠ rTmpB)
    (hBF : rB ≠ rFlag) (hBTA : rB ≠ rTmpA) (hBTB : rB ≠ rTmpB)
    (hFTA : rFlag ≠ rTmpA) (hFTB : rFlag ≠ rTmpB) (hTT : rTmpA ≠ rTmpB) :
    ∀ (wA wB wTmpA wTmpB : Word) (eqSoFar : Bool) (regs : List Word),
      rA < regs.length → rB < regs.length → rFlag < regs.length →
      rTmpA < regs.length → rTmpB < regs.length →
      regs.getD rA [] = wA → regs.getD rB [] = wB →
      regs.getD rFlag [] = (if eqSoFar then [true] else []) →
      regs.getD rTmpA [] = wTmpA → regs.getD rTmpB [] = wTmpB →
      ∃ t, t ≤ 12 * wA.length + 1 ∧
        ProgExec A
          (.whileNonEmpty rA
            (.popBranch rA .skip
              (.seq (.push rTmpA false)
                (.popBranch rB (clearReg rFlag)
                  (.push rTmpB false)
                  (.seq (.push rTmpB true) (clearReg rFlag))))
              (.seq (.push rTmpA true)
                (.popBranch rB (clearReg rFlag)
                  (.seq (.push rTmpB false) (clearReg rFlag))
                  (.push rTmpB true)))))
          regs
          (((((regs.set rA []).set rB (wB.drop wA.length)).set rFlag
            (if eqSoFar && wA.length ≤ wB.length && wA == wB.take wA.length then [true] else [])).set
              rTmpA (wA.reverse ++ wTmpA)).set rTmpB ((wB.take wA.length).reverse ++ wTmpB))
          t [] := by
  intro wA; induction wA with
  | nil =>
    intro wB wTmpA wTmpB eqSoFar regs hrA hrB hrF hrTA hrTB hA hB hF hTA hTB
    refine ⟨1, by simp, ?_⟩
    have hEq : (((((regs.set rA []).set rB (wB.drop 0)).set rFlag
        (if eqSoFar && 0 ≤ wB.length && [] == wB.take 0 then [true] else [])).set
          rTmpA ([].reverse ++ wTmpA)).set rTmpB ((wB.take 0).reverse ++ wTmpB)) = regs := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      simp only [getD_set_ite, List.length_set, List.drop_zero, List.take_zero, List.reverse_nil,
        List.nil_append, Nat.zero_le, decide_true, beq_self_eq_true, Bool.and_true]
      by_cases h5 : i = rTmpB
      · subst h5; simp only [hrTB, and_self, ↓reduceIte, hTB]
      · by_cases h4 : i = rTmpA
        · subst h4; simp only [hrTA, h5, and_self, false_and, ↓reduceIte, hTA]
        · by_cases h3 : i = rFlag
          · subst h3; simp only [hrF, h5, h4, and_self, false_and, ↓reduceIte, hF]
          · by_cases h2 : i = rB
            · subst h2; simp only [hrB, h5, h4, h3, and_self, false_and, ↓reduceIte, hB]
            · by_cases h1 : i = rA
              · subst h1; simp only [hrA, h5, h4, h3, h2, and_self, false_and, ↓reduceIte, hA]
              · simp only [h5, h4, h3, h2, h1, false_and, ↓reduceIte]
    simp only [List.length_nil]; rw [hEq]; exact ProgExec.whileEmpty hA
  | cons a restA ih =>
    intro wB wTmpA wTmpB eqSoFar regs hrA hrB hrF hrTA hrTB hA hB hF hTA hTB
    have hclr : ∀ (r : List Word), rFlag < r.length →
        r.getD rFlag [] = (if eqSoFar then [true] else []) →
        ∃ tC, tC ≤ 5 ∧ ProgExec A (clearReg rFlag) r (r.set rFlag []) tC [] := fun r hr hrf =>
      ⟨4 * (r.getD rFlag []).length + 1, by rw [hrf]; cases eqSoFar <;> simp, clearReg_exec A rFlag r hr⟩
    cases wB with
    | nil =>
      let regs1 := regs.set rA restA
      let regs2 := regs1.set rTmpA (a :: wTmpA)
      have hF2 : regs2.getD rFlag [] = (if eqSoFar then [true] else []) := by
        dsimp only [regs2, regs1]; rw [getD_set_ne' hFTA.symm, getD_set_ne' hAF, hF]
      have hB2 : regs2.getD rB [] = [] := by
        dsimp only [regs2, regs1]; rw [getD_set_ne' hBTA.symm, getD_set_ne' hAB, hB]
      obtain ⟨tC, htC, hclrExec⟩ := hclr regs2 (by simp [regs2, regs1, hrF]) hF2
      let regs3 := regs2.set rFlag []
      have hpA : ProgExec A (.push rTmpA a) regs1 regs2 1 [] := by
        have h := ProgExec.push (A := A) rTmpA a regs1
        rwa [show regs1.getD rTmpA [] = wTmpA by dsimp only [regs1]; rw [getD_set_ne' hATA, hTA]] at h
      have hbody : ProgExec A
          (.popBranch rA .skip
            (.seq (.push rTmpA false) (.popBranch rB (clearReg rFlag) (.push rTmpB false) (.seq (.push rTmpB true)
              (clearReg rFlag))))
            (.seq (.push rTmpA true) (.popBranch rB (clearReg rFlag) (.seq (.push rTmpB false) (clearReg rFlag))
              (.push rTmpB true))))
          regs regs3 (1 + (tC + 1) + 1) [] := by
        cases a
        · exact ProgExec.popFalse hA (ProgExec.seq hpA (ProgExec.popEmpty hB2 hclrExec))
        · exact ProgExec.popTrue hA (ProgExec.seq hpA (ProgExec.popEmpty hB2 hclrExec))
      obtain ⟨tRec, htRec, hrec⟩ := ih [] (a :: wTmpA) wTmpB false regs3
        (by simp [regs3, regs2, regs1, hrA]) (by simp [regs3, regs2, regs1, hrB])
        (by simp [regs3, regs2, regs1, hrF]) (by simp [regs3, regs2, regs1, hrTA]) (by simp [regs3, regs2, regs1,
          hrTB])
        (by dsimp only [regs3, regs2, regs1]; rw [getD_set_ne' hAF.symm, getD_set_ne' hATA.symm, getD_set_self' hrA])
        (by dsimp only [regs3, regs2, regs1]; rw [getD_set_ne' hBF.symm, getD_set_ne' hBTA.symm, getD_set_ne' hAB,
          hB])
        (by dsimp only [regs3, regs2, regs1]; rw [getD_set_self' (by simp [hrF])]; rfl)
        (by dsimp only [regs3, regs2, regs1]; rw [getD_set_ne' hFTA, getD_set_self' (by simp [hrTA])])
        (by dsimp only [regs3, regs2, regs1]; rw [getD_set_ne' hFTB, getD_set_ne' hTT, getD_set_ne' hATB, hTB])
      have hfin : ((((regs3.set rA []).set rB ([].drop restA.length)).set rFlag
          (if false && restA.length ≤ ([] : Word).length && restA == [].take restA.length then [true] else [])).set
            rTmpA (restA.reverse ++ (a :: wTmpA))).set rTmpB (([].take restA.length).reverse ++ wTmpB) =
          ((((regs.set rA []).set rB ([].drop (a :: restA).length)).set rFlag
            (if eqSoFar && (a :: restA).length ≤ ([] : Word).length && (a :: restA) == [].take (a :: restA).length
              then [true] else [])).set rTmpA ((a :: restA).reverse ++ wTmpA)).set
              rTmpB (([].take (a :: restA).length).reverse ++ wTmpB) := by
        refine regs_eq_of_getD' (by simp [regs3, regs2, regs1]) fun i => ?_
        simp only [regs3, regs2, regs1, getD_set_ite, List.length_set, List.drop_nil, List.take_nil,
          List.length_nil, List.length_cons, Bool.false_and, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        by_cases h5 : i = rTmpB
        · subst h5; simp only [hrTB, and_self, ↓reduceIte]
        · by_cases h4 : i = rTmpA
          · subst h4; simp only [hrTA, h5, and_self, false_and, ↓reduceIte]
          · by_cases h3 : i = rFlag
            · subst h3; simp [hrF, h5, h4]
            · by_cases h2 : i = rB
              · subst h2; simp only [hrB, h5, h4, h3, and_self, false_and, ↓reduceIte]
              · by_cases h1 : i = rA
                · subst h1; simp only [hrA, h5, h4, h3, h2, and_self, false_and, ↓reduceIte]
                · simp only [h5, h4, h3, h2, h1, false_and, ↓reduceIte]
      rw [hfin] at hrec
      exact ⟨(1 + (tC + 1) + 1) + tRec + 2, by simp; omega, by simpa using ProgExec.whileStep hrA hA hbody hrec⟩
    | cons b restB =>
      let regs1 := regs.set rA restA; let regs2 := regs1.set rTmpA (a :: wTmpA)
      let regs3 := regs2.set rB restB; let regs4 := regs3.set rTmpB (b :: wTmpB)
      have hB2 : regs2.getD rB [] = b :: restB := by dsimp only [regs2, regs1]; rw [getD_set_ne' hBTA.symm,
        getD_set_ne' hAB, hB]
      have hF4 : regs4.getD rFlag [] = (if eqSoFar then [true] else []) := by
        dsimp only [regs4, regs3, regs2, regs1]
        rw [getD_set_ne' hFTB.symm, getD_set_ne' hBF, getD_set_ne' hFTA.symm, getD_set_ne' hAF, hF]
      let nextEq := eqSoFar && (a == b)
      have hpA : ProgExec A (.push rTmpA a) regs1 regs2 1 [] := by
        have h := ProgExec.push (A := A) rTmpA a regs1
        rwa [show regs1.getD rTmpA [] = wTmpA by dsimp only [regs1]; rw [getD_set_ne' hATA, hTA]] at h
      have hpB : ProgExec A (.push rTmpB b) regs3 regs4 1 [] := by
        have h := ProgExec.push (A := A) rTmpB b regs3
        rwa [show regs3.getD rTmpB [] = wTmpB by dsimp only [regs3, regs2, regs1]; rw [getD_set_ne' hBTB,
          getD_set_ne' hTT, getD_set_ne' hATB, hTB]] at h
      have hsetSame : (a == b) = true → regs4.set rFlag (if nextEq then [true] else []) = regs4 := fun hab => by
        refine regs_eq_of_getD' (by simp) fun i => ?_
        by_cases hi : i = rFlag
        · subst hi; rw [getD_set_self' (by simp [regs4, regs3, regs2, regs1, hrF]), hF4]; simp [nextEq, hab]
        · rw [getD_set_ne' (Ne.symm hi)]
      have hstep_body : ∃ tB, tB ≤ 10 ∧
          ProgExec A
            (.popBranch rA .skip
              (.seq (.push rTmpA false) (.popBranch rB (clearReg rFlag) (.push rTmpB false) (.seq (.push rTmpB true)
                (clearReg rFlag))))
              (.seq (.push rTmpA true) (.popBranch rB (clearReg rFlag) (.seq (.push rTmpB false) (clearReg rFlag))
                (.push rTmpB true))))
            regs (regs4.set rFlag (if nextEq then [true] else [])) tB [] := by
        cases a <;> cases b
        · exact ⟨4, by omega,
          by rw [hsetSame rfl]; exact ProgExec.popFalse hA (ProgExec.seq hpA (ProgExec.popFalse hB2 hpB))⟩
        · obtain ⟨tC, htC, hclrExec⟩ := hclr regs4 (by simp [regs4, regs3, regs2, regs1, hrF]) hF4
          exact ⟨1 + ((1 + tC) + 1) + 1, by omega,
            by simpa [nextEq] using ProgExec.popFalse hA (ProgExec.seq hpA (ProgExec.popTrue hB2
            (ProgExec.seq hpB hclrExec)))⟩
        · obtain ⟨tC, htC, hclrExec⟩ := hclr regs4 (by simp [regs4, regs3, regs2, regs1, hrF]) hF4
          exact ⟨1 + ((1 + tC) + 1) + 1, by omega,
            by simpa [nextEq] using ProgExec.popTrue hA (ProgExec.seq hpA (ProgExec.popFalse hB2
            (ProgExec.seq hpB hclrExec)))⟩
        · exact ⟨4, by omega,
          by rw [hsetSame rfl]; exact ProgExec.popTrue hA (ProgExec.seq hpA (ProgExec.popTrue hB2 hpB))⟩
      obtain ⟨tB, htB, hbody⟩ := hstep_body
      let regs5 := regs4.set rFlag (if nextEq then [true] else [])
      obtain ⟨tRec, htRec, hrec⟩ := ih restB (a :: wTmpA) (b :: wTmpB) nextEq regs5
        (by simp [regs5, regs4, regs3, regs2, regs1, hrA]) (by simp [regs5, regs4, regs3, regs2, regs1, hrB])
        (by simp [regs5, regs4, regs3, regs2, regs1, hrF]) (by simp [regs5, regs4, regs3, regs2, regs1, hrTA])
        (by simp [regs5, regs4, regs3, regs2, regs1, hrTB])
        (by dsimp only [regs5, regs4, regs3, regs2, regs1]; rw [getD_set_ne' hAF.symm, getD_set_ne' hATB.symm,
          getD_set_ne' hAB.symm, getD_set_ne' hATA.symm, getD_set_self' hrA])
        (by dsimp only [regs5, regs4, regs3, regs2, regs1]; rw [getD_set_ne' hBF.symm, getD_set_ne' hBTB.symm,
          getD_set_self' (by simp [hrB])])
        (by dsimp only [regs5, regs4, regs3, regs2, regs1]; rw [getD_set_self' (by simp [hrF])])
        (by dsimp only [regs5, regs4, regs3, regs2, regs1]; rw [getD_set_ne' hFTA, getD_set_ne' hTT.symm,
          getD_set_ne' hBTA, getD_set_self' (by simp [hrTA])])
        (by dsimp only [regs5, regs4, regs3, regs2, regs1]; rw [getD_set_ne' hFTB, getD_set_self' (by simp [hrTB])])
      have hflag_eq :
          (nextEq && restA.length ≤ restB.length && (restA == restB.take restA.length)) =
          (eqSoFar && (a :: restA).length ≤ (b :: restB).length &&
            ((a :: restA) == (b :: restB).take (a :: restA).length)) := by
        simp only [nextEq, List.length_cons, Nat.succ_le_succ_iff, List.take_succ_cons, Bool.and_assoc]
        cases eqSoFar <;> cases a <;> cases b <;> simp
      have hfin : ((((regs5.set rA []).set rB (restB.drop restA.length)).set rFlag
          (if nextEq && restA.length ≤ restB.length && (restA == restB.take restA.length)
            then [true] else [])).set rTmpA (restA.reverse ++ (a :: wTmpA))).set
            rTmpB ((restB.take restA.length).reverse ++ (b :: wTmpB)) =
          ((((regs.set rA []).set rB ((b :: restB).drop (a :: restA).length)).set rFlag
            (if eqSoFar && (a :: restA).length ≤ (b :: restB).length &&
              ((a :: restA) == (b :: restB).take (a :: restA).length) then [true] else [])).set
                rTmpA ((a :: restA).reverse ++ wTmpA)).set
                rTmpB (((b :: restB).take (a :: restA).length).reverse ++ wTmpB) := by
        refine regs_eq_of_getD' (by simp [regs5, regs4, regs3, regs2, regs1]) fun i => ?_
        rw [hflag_eq]
        simp only [regs5, regs4, regs3, regs2, regs1, getD_set_ite, List.length_set, List.length_cons,
          List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        by_cases h5 : i = rTmpB
        · subst h5; simp only [hrTB, and_self, ↓reduceIte]
        · by_cases h4 : i = rTmpA
          · subst h4; simp only [hrTA, h5, and_self, false_and, ↓reduceIte]
          · by_cases h3 : i = rFlag
            · subst h3; simp only [hrF, h5, h4, and_self, false_and, ↓reduceIte]
            · by_cases h2 : i = rB
              · subst h2; simp only [hrB, h5, h4, h3, and_self, false_and, ↓reduceIte]
              · by_cases h1 : i = rA
                · subst h1; simp only [hrA, h5, h4, h3, h2, and_self, false_and, ↓reduceIte]
                · simp only [h5, h4, h3, h2, h1, false_and, ↓reduceIte]
      rw [hfin] at hrec
      exact ⟨tB + tRec + 2, by simp; omega, by simpa using ProgExec.whileStep hrA hA hbody hrec⟩

/-- Exact execution specification for `eqWordProg`: non-destructively compares `rA` and `rB`,
    storing `[true]` in `rFlag` iff they are equal (and `[]` otherwise) in linear time. -/
theorem eqWordProg_exec (A : Word → Bool) (rA rB rFlag rTmpA rTmpB : Nat)
    (hAB : rA ≠ rB) (hAF : rA ≠ rFlag) (hATA : rA ≠ rTmpA) (hATB : rA ≠ rTmpB)
    (hBF : rB ≠ rFlag) (hBTA : rB ≠ rTmpA) (hBTB : rB ≠ rTmpB)
    (hFTA : rFlag ≠ rTmpA) (hFTB : rFlag ≠ rTmpB) (hTT : rTmpA ≠ rTmpB)
    (regs : List Word)
    (hrA : rA < regs.length) (hrB : rB < regs.length) (hrF : rFlag < regs.length)
    (hrTA : rTmpA < regs.length) (hrTB : rTmpB < regs.length)
    (hF : regs.getD rFlag [] = []) (hTA : regs.getD rTmpA [] = []) (hTB : regs.getD rTmpB [] = []) :
    ∃ t, t ≤ 20 * (regs.getD rA []).length + 5 * (regs.getD rB []).length + 16 ∧
      ProgExec A (eqWordProg rA rB rFlag rTmpA rTmpB) regs
        (regs.set rFlag (if regs.getD rA [] == regs.getD rB [] then [true] else [])) t [] := by
  set wA := regs.getD rA []; set wB := regs.getD rB []
  let r1 := regs.set rFlag [true]
  have hp1 : ProgExec A (.push rFlag true) regs r1 1 [] := by
    have h := ProgExec.push (A := A) rFlag true regs; rwa [hF] at h
  obtain ⟨tL, htL, hloop⟩ := eqWordProg_loop_exec A rA rB rFlag rTmpA rTmpB
    hAB hAF hATA hATB hBF hBTA hBTB hFTA hFTB hTT wA wB [] [] true r1
    (by simp [r1, hrA]) (by simp [r1, hrB]) (by simp [r1, hrF]) (by simp [r1, hrTA]) (by simp [r1, hrTB])
    (by dsimp only [r1]; rw [getD_set_ne' hAF.symm]) (by dsimp only [r1]; rw [getD_set_ne' hBF.symm])
    (by dsimp only [r1]; rw [getD_set_self' hrF]; rfl)
    (by dsimp only [r1]; rw [getD_set_ne' hFTA, hTA]) (by dsimp only [r1]; rw [getD_set_ne' hFTB, hTB])
  let eq1 := wA.length ≤ wB.length && (wA == wB.take wA.length)
  let r2 := ((((r1.set rA []).set rB (wB.drop wA.length)).set rFlag
    (if eq1 then [true] else [])).set rTmpA (wA.reverse ++ [])).set rTmpB ((wB.take wA.length).reverse ++ [])
  simp only [Bool.true_and] at hloop
  have hB2 : r2.getD rB [] = wB.drop wA.length := by
    dsimp only [r2]; rw [getD_set_ne' hBTB.symm, getD_set_ne' hBTA.symm, getD_set_ne' hBF.symm,
      getD_set_self' (by simp [r1, hrB])]
  have hF2 : r2.getD rFlag [] = (if eq1 then [true] else []) := by
    dsimp only [r2]; rw [getD_set_ne' hFTB.symm, getD_set_ne' hFTA.symm, getD_set_self' (by simp [r1, hrF])]
  have hTA2 : r2.getD rTmpA [] = wA.reverse := by
    dsimp only [r2]; rw [getD_set_ne' hTT.symm, getD_set_self' (by simp [r1, hrTA])]; simp
  have hTB2 : r2.getD rTmpB [] = (wB.take wA.length).reverse := by
    dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrTB])]; simp
  have hA2 : r2.getD rA [] = [] := by
    dsimp only [r2]; rw [getD_set_ne' hATB.symm, getD_set_ne' hATA.symm, getD_set_ne' hAF.symm,
      getD_set_ne' hAB.symm, getD_set_self' (by simp [r1, hrA])]
  have htail_check : ∃ tT r3, tT ≤ 8 ∧ r3.length = regs.length ∧
      r3.getD rFlag [] = (if wA == wB then [true] else []) ∧
      r3.getD rA [] = [] ∧ r3.getD rTmpA [] = wA.reverse ∧
      (r3.getD rTmpB []).reverse ++ r3.getD rB [] = wB ∧ (r3.getD rTmpB []).length ≤ wB.length ∧
      (∀ i, i ≠ rA → i ≠ rB → i ≠ rFlag → i ≠ rTmpA → i ≠ rTmpB → r3.getD i [] = regs.getD i []) ∧
      ProgExec A (.popBranch rB .skip (.seq (.push rTmpB false) (clearReg rFlag))
        (.seq (.push rTmpB true) (clearReg rFlag))) r2 r3 tT [] := by
    cases hdrop : wB.drop wA.length with
    | nil =>
      rw [hdrop] at hB2
      have hlen_le : wB.length ≤ wA.length := List.drop_eq_nil_iff.mp hdrop
      have heq_iff : eq1 = (wA == wB) := by
        dsimp only [eq1]
        by_cases hle : wA.length ≤ wB.length
        · have htake : wB.take wA.length = wB := by rw [show wA.length = wB.length by omega, List.take_length]
          simp [hle, htake]
        · simp [hle, show wA ≠ wB from fun h => hle (by rw [h])]
      refine ⟨2, r2, by omega, by simp [r2, r1], by rw [hF2, heq_iff], hA2, hTA2,
        by rw [hTB2, hB2, List.reverse_reverse, List.append_nil, List.take_of_length_le hlen_le],
        by rw [hTB2, List.length_reverse, List.length_take]; exact Nat.min_le_right _ _,
        fun i hiA hiB hiF hiTA hiTB => by
          dsimp only [r2, r1]; rw [getD_set_ne' (Ne.symm hiTB), getD_set_ne' (Ne.symm hiTA),
            getD_set_ne' (Ne.symm hiF), getD_set_ne' (Ne.symm hiB), getD_set_ne' (Ne.symm hiA),
              getD_set_ne' (Ne.symm hiF)],
        ProgExec.popEmpty hB2 (ProgExec.skip r2)⟩
    | cons d restDrop =>
      rw [hdrop] at hB2
      have hlt : wA.length < wB.length := by
        by_contra hge; rw [List.drop_eq_nil_iff.mpr (by omega)] at hdrop; cases hdrop
      have hne : (wA == wB) = false := beq_eq_false_iff_ne.mpr (fun h => by rw [h] at hlt; omega)
      let r2a := r2.set rB restDrop; let r2b := r2a.set rTmpB (d :: (wB.take wA.length).reverse)
      let r3 := r2b.set rFlag []
      have hF2b : r2b.getD rFlag [] = (if eq1 then [true] else []) := by
        dsimp only [r2b, r2a]; rw [getD_set_ne' hFTB.symm, getD_set_ne' hBF, hF2]
      have hclr := clearReg_exec A rFlag r2b (by simp [r2b, r2a, r2, r1, hrF])
      have htC : 4 * (r2b.getD rFlag []).length + 1 ≤ 5 := by rw [hF2b]; cases eq1 <;> simp
      have hpush : ProgExec A (.push rTmpB d) r2a r2b 1 [] := by
        have h := ProgExec.push (A := A) rTmpB d r2a
        rwa [show r2a.getD rTmpB [] = (wB.take wA.length).reverse by dsimp only [r2a]; rw [getD_set_ne' hBTB,
          hTB2]] at h
      have hTB3 : r3.getD rTmpB [] = d :: (wB.take wA.length).reverse := by
        dsimp only [r3, r2b]; rw [getD_set_ne' hFTB, getD_set_self' (by simp [r2a, r2, r1, hrTB])]
      have hB3 : r3.getD rB [] = restDrop := by
        dsimp only [r3, r2b, r2a]; rw [getD_set_ne' hBF.symm, getD_set_ne' hBTB.symm, getD_set_self' (by simp [r2,
          r1, hrB])]
      refine ⟨1 + (4 * (r2b.getD rFlag []).length + 1) + 1, r3, by omega, by simp [r3, r2b, r2a, r2, r1],
        by dsimp only [r3]; rw [getD_set_self' (by simp [r2b, r2a, r2, r1, hrF]), hne]; rfl,
        by dsimp only [r3, r2b, r2a]; rw [getD_set_ne' hAF.symm, getD_set_ne' hATB.symm, getD_set_ne' hAB.symm, hA2],
        by dsimp only [r3, r2b, r2a]; rw [getD_set_ne' hFTA, getD_set_ne' hTT.symm, getD_set_ne' hBTA, hTA2],
        by rw [hTB3, hB3, List.reverse_cons, List.reverse_reverse, List.append_assoc, List.singleton_append, ← hdrop,
          List.take_append_drop],
        by rw [hTB3, List.length_cons, List.length_reverse, List.length_take]; omega,
        fun i hiA hiB hiF hiTA hiTB => by
          dsimp only [r3, r2b, r2a, r2, r1]
          rw [getD_set_ne' (Ne.symm hiF), getD_set_ne' (Ne.symm hiTB), getD_set_ne' (Ne.symm hiB),
              getD_set_ne' (Ne.symm hiTB), getD_set_ne' (Ne.symm hiTA), getD_set_ne' (Ne.symm hiF),
              getD_set_ne' (Ne.symm hiB), getD_set_ne' (Ne.symm hiA), getD_set_ne' (Ne.symm hiF)],
        by cases d
           · exact ProgExec.popFalse hB2 (ProgExec.seq hpush hclr)
           · exact ProgExec.popTrue hB2 (ProgExec.seq hpush hclr)⟩
  obtain ⟨tT, r3, htT, hr3Len, hr3F, hr3A, hr3TA, hr3TB_B, hr3TB_len, hr3Other, hexTail⟩ := htail_check
  have hrevA := revMove_exec A rTmpA rA hATA.symm r3 (by omega) (by omega)
  let r4 := (r3.set rTmpA []).set rA ((r3.getD rTmpA []).reverse ++ r3.getD rA [])
  have hrevB := revMove_exec A rTmpB rB hBTB.symm r4 (by simp [r4]; omega) (by simp [r4]; omega)
  let r5 := (r4.set rTmpB []).set rB ((r4.getD rTmpB []).reverse ++ r4.getD rB [])
  have hr4TB : r4.getD rTmpB [] = r3.getD rTmpB [] := by dsimp only [r4]; rw [getD_set_ne' hATB, getD_set_ne' hTT]
  have hr4B : r4.getD rB [] = r3.getD rB [] := by dsimp only [r4]; rw [getD_set_ne' hAB, getD_set_ne' hBTA.symm]
  have hr5_eq : r5 = regs.set rFlag (if wA == wB then [true] else []) := by
    refine regs_eq_of_getD' (by simp [r5, r4, hr3Len]) fun i => ?_
    simp only [r5, getD_set_ite, List.length_set, show r4.length = regs.length by simp [r4, hr3Len]]
    by_cases hiB : i = rB
    · subst hiB; simp only [hrB, hBF, and_self, false_and, ↓reduceIte, hr4TB, hr4B, hr3TB_B]; rfl
    · by_cases hiTB : i = rTmpB
      · subst hiTB; simp only [hrTB, hiB, hFTB.symm, and_self, false_and, ↓reduceIte, hTB]
      · simp only [hiB, hiTB, false_and, ↓reduceIte, r4, getD_set_ite, List.length_set, hr3Len]
        by_cases hiA : i = rA
        · subst hiA; simp only [hrA, hAF, and_self, false_and, ↓reduceIte, hr3TA, hr3A, List.reverse_reverse,
          List.append_nil]; rfl
        · by_cases hiTA : i = rTmpA
          · subst hiTA; simp only [hrTA, hiA, hFTA.symm, and_self, false_and, ↓reduceIte, hTA]
          · by_cases hiF : i = rFlag
            · subst hiF; simp only [hrF, hiA, hiTA, and_self, false_and, ↓reduceIte, hr3F]
            · simp only [hiA, hiTA, hiF, false_and, ↓reduceIte, hr3Other i hiA hiB hiF hiTA hiTB]
  refine ⟨1 + (tL + (tT + ((4 * (r3.getD rTmpA []).length + 1) + (4 * (r4.getD rTmpB []).length + 1)))),
    by rw [hr3TA, hr4TB, List.length_reverse]; omega, ?_⟩
  rw [← hr5_eq]; exact ProgExec.seq hp1 (ProgExec.seq hloop (ProgExec.seq hexTail (ProgExec.seq hrevA hrevB)))

/-- Non-destructively prepend `encWord (regs.getD rSrc [])` onto `rDst` using empty scratch `rTmp`.
    Restores `rSrc` verbatim and leaves `rTmp = []`. -/
def encWordProg (rSrc rDst rTmp : Nat) : Prog :=
  .seq (revMove rSrc rTmp)
    (.seq (.push rDst false)
      (.seq (.push rDst true)
        (.whileNonEmpty rTmp
          (.popBranch rTmp .skip
            (.seq (.push rSrc false) (.seq (.push rDst false) (.push rDst false)))
            (.seq (.push rSrc true) (.seq (.push rDst true) (.push rDst false)))))))

/-- `encWordProg` is query-free. -/
theorem encWordProg_queryFree (rSrc rDst rTmp : Nat) : (encWordProg rSrc rDst rTmp).IsQueryFree := by
  simp [encWordProg, Prog.IsQueryFree, revMove_queryFree]

private theorem encWordProg_loop_exec (A : Word → Bool) (rSrc rDst rTmp : Nat)
    (hSD : rSrc ≠ rDst) (hST : rSrc ≠ rTmp) (hDT : rDst ≠ rTmp) :
    ∀ (wTmp wSrc wDst : Word) (regs : List Word),
      rSrc < regs.length → rDst < regs.length → rTmp < regs.length →
      regs.getD rTmp [] = wTmp → regs.getD rSrc [] = wSrc → regs.getD rDst [] = wDst →
      ProgExec A
        (.whileNonEmpty rTmp
          (.popBranch rTmp .skip
            (.seq (.push rSrc false) (.seq (.push rDst false) (.push rDst false)))
            (.seq (.push rSrc true) (.seq (.push rDst true) (.push rDst false)))))
        regs
        (((regs.set rTmp []).set rSrc (wTmp.reverse ++ wSrc)).set rDst
          (wTmp.foldl (fun acc b => false :: b :: acc) wDst))
        (6 * wTmp.length + 1) [] := by
  intro wTmp
  induction wTmp with
  | nil =>
    intro wSrc wDst regs hrS hrD hrT hT hS hD
    have heq : (((regs.set rTmp []).set rSrc ([].reverse ++ wSrc)).set rDst wDst) = regs := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      by_cases hiD : i = rDst
      · subst hiD; rw [getD_set_self' (by simp [hrD]), hD]
      · rw [getD_set_ne' (Ne.symm hiD)]
        by_cases hiS : i = rSrc
        · subst hiS; rw [getD_set_self' (by simp [hrS])]; simpa using hS.symm
        · rw [getD_set_ne' (Ne.symm hiS)]
          by_cases hiT : i = rTmp
          · subst hiT; rw [getD_set_self' (by simp [hrT]), hT]
          · rw [getD_set_ne' (Ne.symm hiT)]
    simp only [List.foldl_nil, List.length_nil]
    rw [heq]; exact ProgExec.whileEmpty hT
  | cons b rest ih =>
    intro wSrc wDst regs hrS hrD hrT hT hS hD
    let r1 := regs.set rTmp rest
    let r2 := r1.set rSrc (b :: wSrc)
    let r3 := r2.set rDst (b :: wDst)
    let r4 := r3.set rDst (false :: b :: wDst)
    have hS1 : r1.getD rSrc [] = wSrc := by dsimp only [r1]; rw [getD_set_ne' hST.symm, hS]
    have hD2 : r2.getD rDst [] = wDst := by dsimp only [r2, r1]; rw [getD_set_ne' hSD, getD_set_ne' hDT.symm, hD]
    have hD3 : r3.getD rDst [] = b :: wDst := by dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hrD])]
    have hbody : ProgExec A
        (.popBranch rTmp .skip
          (.seq (.push rSrc false) (.seq (.push rDst false) (.push rDst false)))
          (.seq (.push rSrc true) (.seq (.push rDst true) (.push rDst false))))
        regs r4 4 [] := by
      have hp1 : ProgExec A (.push rSrc b) r1 r2 1 [] := by
        have h := ProgExec.push (A := A) rSrc b r1; rwa [hS1] at h
      have hp2 : ProgExec A (.push rDst b) r2 r3 1 [] := by
        have h := ProgExec.push (A := A) rDst b r2; rwa [hD2] at h
      have hp3 : ProgExec A (.push rDst false) r3 r4 1 [] := by
        have h := ProgExec.push (A := A) rDst false r3; rwa [hD3] at h
      cases b
      · exact ProgExec.popFalse hT (ProgExec.seq hp1 (ProgExec.seq hp2 hp3))
      · exact ProgExec.popTrue hT (ProgExec.seq hp1 (ProgExec.seq hp2 hp3))
    have hrec := ih (b :: wSrc) (false :: b :: wDst) r4
      (by simp [r4, r3, r2, r1, hrS]) (by simp [r4, r3, r2, r1, hrD]) (by simp [r4, r3, r2, r1, hrT])
      (by dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' hDT, getD_set_ne' hDT, getD_set_ne' hST, getD_set_self' hrT])
      (by dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' hSD.symm, getD_set_ne' hSD.symm,
        getD_set_self' (by simp [hrS])])
      (by dsimp only [r4, r3, r2, r1]; rw [getD_set_self' (by simp [hrD])])
    have hfin : (((r4.set rTmp []).set rSrc (rest.reverse ++ (b :: wSrc))).set rDst
        (rest.foldl (fun acc b' => false :: b' :: acc) (false :: b :: wDst))) =
        (((regs.set rTmp []).set rSrc ((b :: rest).reverse ++ wSrc)).set rDst
          ((b :: rest).foldl (fun acc b' => false :: b' :: acc) wDst)) := by
      refine regs_eq_of_getD' (by simp [r4, r3, r2, r1]) fun i => ?_
      by_cases hiD : i = rDst
      · subst hiD; simp [hrD, r4, r3, r2, r1]
      · rw [getD_set_ne' (Ne.symm hiD), getD_set_ne' (Ne.symm hiD)]
        by_cases hiS : i = rSrc
        · subst hiS; simp [hrS, r4, r3, r2, r1, List.reverse_cons, List.append_assoc]
        · rw [getD_set_ne' (Ne.symm hiS), getD_set_ne' (Ne.symm hiS)]
          by_cases hiT : i = rTmp
          · subst hiT; simp [hrT, r4, r3, r2, r1]
          · rw [getD_set_ne' (Ne.symm hiT), getD_set_ne' (Ne.symm hiT)]
            dsimp only [r4, r3, r2, r1]
            rw [getD_set_ne' (Ne.symm hiD), getD_set_ne' (Ne.symm hiD),
                getD_set_ne' (Ne.symm hiS), getD_set_ne' (Ne.symm hiT)]
    rw [hfin] at hrec
    have htm : 4 + (6 * rest.length + 1) + 2 = 6 * (b :: rest).length + 1 := by simp; omega
    simpa [htm] using ProgExec.whileStep hrT hT hbody hrec

private theorem foldl_encWord (w tail : Word) :
    w.reverse.foldl (fun acc b => false :: b :: acc) (true :: false :: tail) = encWord w ++ tail := by
  induction w generalizing tail with
  | nil => simp [encWord]
  | cons b rest ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    cases b <;> rfl

/-- Exact execution specification for `encWordProg`: prepends `encWord (regs.getD rSrc [])` onto
    `rDst`, restores `rSrc` verbatim, and clears `rTmp` in `10 * |w| + 4` steps. -/
theorem encWordProg_exec (A : Word → Bool) (rSrc rDst rTmp : Nat)
    (hSD : rSrc ≠ rDst) (hST : rSrc ≠ rTmp) (hDT : rDst ≠ rTmp)
    (regs : List Word) (hrS : rSrc < regs.length) (hrD : rDst < regs.length) (hrT : rTmp < regs.length)
    (hT : regs.getD rTmp [] = []) :
    ProgExec A (encWordProg rSrc rDst rTmp) regs
      (regs.set rDst (encWord (regs.getD rSrc []) ++ regs.getD rDst []))
      (10 * (regs.getD rSrc []).length + 4) [] := by
  set w := regs.getD rSrc []
  set wD := regs.getD rDst []
  have hrev := revMove_exec A rSrc rTmp hST regs hrS hrT
  let r1 := (regs.set rSrc []).set rTmp (w.reverse ++ [])
  have hrev' : ProgExec A (revMove rSrc rTmp) regs r1 (4 * w.length + 1) [] := by
    rwa [hT] at hrev
  have hD1 : r1.getD rDst [] = wD := by
    dsimp only [r1]; rw [getD_set_ne' hDT.symm, getD_set_ne' hSD]
  let r2 := r1.set rDst (false :: wD)
  let r3 := r2.set rDst (true :: false :: wD)
  have hp1 : ProgExec A (.push rDst false) r1 r2 1 [] := by
    have h := ProgExec.push (A := A) rDst false r1; rwa [hD1] at h
  have hp2 : ProgExec A (.push rDst true) r2 r3 1 [] := by
    have hD2 : r2.getD rDst [] = false :: wD := by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrD])]
    have h := ProgExec.push (A := A) rDst true r2; rwa [hD2] at h
  have hloop := encWordProg_loop_exec A rSrc rDst rTmp hSD hST hDT w.reverse [] (true :: false :: wD) r3
    (by simp [r3, r2, r1, hrS]) (by simp [r3, r2, r1, hrD]) (by simp [r3, r2, r1, hrT])
    (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hDT, getD_set_ne' hDT, getD_set_self' (by simp [hrT])]; simp)
    (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hSD.symm, getD_set_ne' hSD.symm,
      getD_set_ne' hST.symm, getD_set_self' hrS])
    (by dsimp only [r3, r2, r1]; rw [getD_set_self' (by simp [hrD])])
  have hfin : (((r3.set rTmp []).set rSrc (w.reverse.reverse ++ [])).set rDst
      (w.reverse.foldl (fun acc b => false :: b :: acc) (true :: false :: wD))) =
      regs.set rDst (encWord w ++ wD) := by
    refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
    by_cases hiD : i = rDst
    · subst hiD; rw [getD_set_self' (by simp [r3, r2, r1, hrD]), getD_set_self' hrD, foldl_encWord]
    · rw [getD_set_ne' (Ne.symm hiD), getD_set_ne' (Ne.symm hiD)]
      by_cases hiS : i = rSrc
      · subst hiS; rw [getD_set_self' (by simp [r3, r2, r1, hrS])]; simp [w]
      · rw [getD_set_ne' (Ne.symm hiS)]
        by_cases hiT : i = rTmp
        · subst hiT; rw [getD_set_self' (by simp [r3, r2, r1, hrT]), hT]
        · rw [getD_set_ne' (Ne.symm hiT)]
          dsimp only [r3, r2, r1]
          rw [getD_set_ne' (Ne.symm hiD), getD_set_ne' (Ne.symm hiD),
              getD_set_ne' (Ne.symm hiT), getD_set_ne' (Ne.symm hiS)]
  rw [hfin] at hloop
  have htm : (4 * w.length + 1) + (1 + (1 + (6 * w.reverse.length + 1))) = 10 * w.length + 4 := by
    simp; omega
  have hall := ProgExec.seq hrev' (ProgExec.seq hp1 (ProgExec.seq hp2 hloop))
  rw [htm] at hall; exact hall

/-- Self-delimiting decoder `decWordProg rIn rOut rOk rTmp rGo`: decodes the leading `encWord x`
    from `rIn` (leaving the suffix in `rIn`, `x` in `rOut`, `[true]` in `rOk`, and `rTmp = rGo = []`)
    when `decPair (regs.getD rIn []) = some (x, rest)`, and sets `rOk = []` (leaving `rTmp = rGo = []`)
    when malformed. Always terminates in linear time. -/
def decWordProg (rIn rOut rOk rTmp rGo : Nat) : Prog :=
  .seq (.push rGo true)
    (.seq
      (.whileNonEmpty rGo
        (.popBranch rIn (clearReg rGo)
          (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
          (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo))))
      (revMove rTmp rOut))

/-- `decWordProg` is query-free. -/
theorem decWordProg_queryFree (rIn rOut rOk rTmp rGo : Nat) :
    (decWordProg rIn rOut rOk rTmp rGo).IsQueryFree := by
  simp [decWordProg, Prog.IsQueryFree, clearReg_queryFree, revMove_queryFree]

private theorem decWordProg_loop_exec (A : Word → Bool) (rIn rOk rTmp rGo : Nat)
    (hIOk : rIn ≠ rOk) (hIT : rIn ≠ rTmp) (hIG : rIn ≠ rGo)
    (hOkT : rOk ≠ rTmp) (hOkG : rOk ≠ rGo) (hTG : rTmp ≠ rGo) :
    ∀ (z acc : Word) (regs : List Word),
      rIn < regs.length → rOk < regs.length → rTmp < regs.length → rGo < regs.length →
      regs.getD rIn [] = z → regs.getD rOk [] = [] → regs.getD rTmp [] = acc →
      regs.getD rGo [] = [true] →
      match decPairAux acc z with
      | some (x, rest) =>
        ∃ t, t ≤ 5 * (x.length - acc.length) + 11 ∧
          ProgExec A
            (.whileNonEmpty rGo
              (.popBranch rIn (clearReg rGo)
                (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
                (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo))))
            regs
            ((((regs.set rIn rest).set rOk [true]).set rTmp x.reverse).set rGo []) t []
      | none =>
        ∃ t rFin, t ≤ 4 * z.length + 12 ∧ rFin.length = regs.length ∧
          rFin.getD rOk [] = [] ∧ rFin.getD rGo [] = [] ∧
          (rFin.getD rTmp []).length ≤ acc.length + z.length ∧
          (∀ i, i ≠ rIn → i ≠ rOk → i ≠ rTmp → i ≠ rGo → rFin.getD i [] = regs.getD i []) ∧
          ProgExec A
            (.whileNonEmpty rGo
              (.popBranch rIn (clearReg rGo)
                (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
                (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo))))
            regs rFin t [] := by
  intro z
  suffices h : ∀ n z acc regs, z.length ≤ n →
      rIn < regs.length → rOk < regs.length → rTmp < regs.length → rGo < regs.length →
      regs.getD rIn [] = z → regs.getD rOk [] = [] → regs.getD rTmp [] = acc →
      regs.getD rGo [] = [true] →
      match decPairAux acc z with
      | some (x, rest) =>
        ∃ t, t ≤ 5 * (x.length - acc.length) + 11 ∧
          ProgExec A
            (.whileNonEmpty rGo
              (.popBranch rIn (clearReg rGo)
                (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
                (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo))))
            regs
            ((((regs.set rIn rest).set rOk [true]).set rTmp x.reverse).set rGo []) t []
      | none =>
        ∃ t rFin, t ≤ 4 * z.length + 12 ∧ rFin.length = regs.length ∧
          rFin.getD rOk [] = [] ∧ rFin.getD rGo [] = [] ∧
          (rFin.getD rTmp []).length ≤ acc.length + z.length ∧
          (∀ i, i ≠ rIn → i ≠ rOk → i ≠ rTmp → i ≠ rGo → rFin.getD i [] = regs.getD i []) ∧
          ProgExec A
            (.whileNonEmpty rGo
              (.popBranch rIn (clearReg rGo)
                (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
                (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo))))
            regs rFin t [] by
    intro acc regs h1 h2 h3 h4 h5 h6 h7 h8
    exact h z.length z acc regs (le_refl _) h1 h2 h3 h4 h5 h6 h7 h8
  intro n
  induction n with
  | zero =>
    intro z acc regs hlen hrI hrO hrT hrG hI hO hT hG
    have hnil : z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hnil; simp only [decPairAux]
    have hclr : ProgExec A (clearReg rGo) regs (regs.set rGo []) 5 [] := by
      have h := clearReg_exec A rGo regs hrG; rw [hG] at h; exact h
    exact ⟨9, regs.set rGo [], by omega, by simp,
      by rw [getD_set_ne' hOkG.symm, hO], by rw [getD_set_self' hrG],
      by rw [getD_set_ne' hTG.symm, hT]; simp,
      fun i _ _ _ hiG => getD_set_ne' (Ne.symm hiG),
      by simpa using (ProgExec.whileStep hrG hG (ProgExec.popEmpty hI hclr)
        (ProgExec.whileEmpty (getD_set_self' hrG)))⟩
  | succ k ih =>
    intro z acc regs hlen hrI hrO hrT hrG hI hO hT hG
    have hclr_at : ∀ (r : List Word), rGo < r.length → r.getD rGo [] = [true] →
        ProgExec A (clearReg rGo) r (r.set rGo []) 5 [] := fun r hr hrg => by
      have h := clearReg_exec A rGo r hr; rw [hrg] at h; exact h
    match z with
    | [] =>
      simp only [decPairAux]
      exact ⟨9, regs.set rGo [], by omega, by simp,
        by rw [getD_set_ne' hOkG.symm, hO], by rw [getD_set_self' hrG],
        by rw [getD_set_ne' hTG.symm, hT]; simp,
        fun i _ _ _ hiG => getD_set_ne' (Ne.symm hiG),
        by simpa using (ProgExec.whileStep hrG hG (ProgExec.popEmpty hI (hclr_at regs hrG hG))
          (ProgExec.whileEmpty (getD_set_self' hrG)))⟩
    | [b] =>
      simp only [decPairAux]
      let r1 := regs.set rIn []
      have hG1 : r1.getD rGo [] = [true] := by dsimp only [r1]; rw [getD_set_ne' hIG, hG]
      have hI1 : r1.getD rIn [] = [] := by dsimp only [r1]; rw [getD_set_self' hrI]
      have hclr1 := hclr_at r1 (by simp [r1, hrG]) hG1
      have hbody : ProgExec A
          (.popBranch rIn (clearReg rGo)
            (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
            (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo)))
          regs (r1.set rGo []) 7 [] := by
        cases b
        · exact ProgExec.popFalse hI (ProgExec.popEmpty hI1 hclr1)
        · exact ProgExec.popTrue hI (ProgExec.popEmpty hI1 hclr1)
      have hloop := ProgExec.whileStep hrG hG hbody (ProgExec.whileEmpty (getD_set_self' (by simp [r1, hrG])))
      exact ⟨10, r1.set rGo [], by simp, by simp [r1],
        by dsimp only [r1]; rw [getD_set_ne' hOkG.symm, getD_set_ne' hIOk, hO],
        by rw [getD_set_self' (by simp [r1, hrG])],
        by dsimp only [r1]; rw [getD_set_ne' hTG.symm, getD_set_ne' hIT, hT]; simp,
        fun i hiI _ _ hiG => by dsimp only [r1]; rw [getD_set_ne' (Ne.symm hiG), getD_set_ne' (Ne.symm hiI)],
        by simpa using hloop⟩
    | false :: b :: rest =>
      have hdec_step : decPairAux acc (false :: b :: rest) = decPairAux (b :: acc) rest := by
        cases b <;> rfl
      rw [hdec_step]
      let r1 := regs.set rIn (b :: rest)
      let r2 := r1.set rIn rest
      let r3 := r2.set rTmp (b :: acc)
      have hI1 : r1.getD rIn [] = b :: rest := by dsimp only [r1]; rw [getD_set_self' hrI]
      have hT2 : r2.getD rTmp [] = acc := by dsimp only [r2, r1]; rw [getD_set_ne' hIT, getD_set_ne' hIT, hT]
      have hp : ProgExec A (.push rTmp b) r2 r3 1 [] := by
        have h := ProgExec.push (A := A) rTmp b r2; rwa [hT2] at h
      have hbody : ProgExec A
          (.popBranch rIn (clearReg rGo)
            (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
            (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo)))
          regs r3 3 [] := by
        cases b
        · exact ProgExec.popFalse hI (ProgExec.popFalse hI1 hp)
        · exact ProgExec.popFalse hI (ProgExec.popTrue hI1 hp)
      have hrec := ih rest (b :: acc) r3 (by simp at hlen; omega)
        (by simp [r3, r2, r1, hrI]) (by simp [r3, r2, r1, hrO])
        (by simp [r3, r2, r1, hrT]) (by simp [r3, r2, r1, hrG])
        (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hIT.symm, getD_set_self' (by simp [hrI])])
        (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hOkT.symm, getD_set_ne' hIOk, getD_set_ne' hIOk, hO])
        (by dsimp only [r3, r2, r1]; rw [getD_set_self' (by simp [hrT])])
        (by dsimp only [r3, r2, r1]; rw [getD_set_ne' hTG, getD_set_ne' hIG, getD_set_ne' hIG, hG])
      cases hdec : decPairAux (b :: acc) rest with
      | some p =>
        rcases p with ⟨x, tl⟩
        rw [hdec] at hrec; obtain ⟨tRec, htRec, hex⟩ := hrec
        have hfin : ((((r3.set rIn tl).set rOk [true]).set rTmp x.reverse).set rGo []) =
            ((((regs.set rIn tl).set rOk [true]).set rTmp x.reverse).set rGo []) := by
          refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
          by_cases hiG : i = rGo
          · subst hiG; simp [hrG, r3, r2, r1]
          · rw [getD_set_ne' (Ne.symm hiG), getD_set_ne' (Ne.symm hiG)]
            by_cases hiT : i = rTmp
            · subst hiT; simp [hrT, r3, r2, r1]
            · rw [getD_set_ne' (Ne.symm hiT), getD_set_ne' (Ne.symm hiT)]
              by_cases hiO : i = rOk
              · subst hiO; simp [hrO, r3, r2, r1]
              · rw [getD_set_ne' (Ne.symm hiO), getD_set_ne' (Ne.symm hiO)]
                by_cases hiI : i = rIn
                · subst hiI; simp [hrI, r3, r2, r1]
                · rw [getD_set_ne' (Ne.symm hiI), getD_set_ne' (Ne.symm hiI)]
                  dsimp only [r3, r2, r1]
                  rw [getD_set_ne' (Ne.symm hiT), getD_set_ne' (Ne.symm hiI), getD_set_ne' (Ne.symm hiI)]
        rw [hfin] at hex
        have hstep := ProgExec.whileStep hrG hG hbody hex
        have hacc_le : (b :: acc).length ≤ x.length := by
          obtain ⟨w, _, hxw⟩ := (decPairAux_eq_some_iff (b :: acc) rest x tl).mp hdec
          rw [hxw, List.length_append, List.length_reverse]; omega
        simp only [List.length_cons] at hacc_le htRec
        exact ⟨3 + tRec + 2, by omega, by simpa using hstep⟩
      | none =>
        rw [hdec] at hrec; obtain ⟨tRec, rFin, htRec, hlenF, hOF, hGF, hTF, hOth, hex⟩ := hrec
        have hstep := ProgExec.whileStep hrG hG hbody hex
        refine ⟨3 + tRec + 2, rFin, by simp; omega, by simpa [r3, r2, r1] using hlenF,
          hOF, hGF, by simp at hTF ⊢; omega, fun i hiI hiO hiT hiG => ?_, by simpa using hstep⟩
        rw [hOth i hiI hiO hiT hiG]
        dsimp only [r3, r2, r1]
        rw [getD_set_ne' (Ne.symm hiT), getD_set_ne' (Ne.symm hiI), getD_set_ne' (Ne.symm hiI)]
    | true :: false :: rest =>
      simp only [decPairAux]
      let r1 := regs.set rIn (false :: rest)
      let r2 := r1.set rIn rest
      let r3 := r2.set rGo []
      let r4 := r3.set rOk [true]
      have hI1 : r1.getD rIn [] = false :: rest := by dsimp only [r1]; rw [getD_set_self' hrI]
      have hG2 : r2.getD rGo [] = [true] := by dsimp only [r2, r1]; rw [getD_set_ne' hIG, getD_set_ne' hIG, hG]
      have hO3 : r3.getD rOk [] = [] := by
        dsimp only [r3, r2, r1]; rw [getD_set_ne' hOkG.symm, getD_set_ne' hIOk, getD_set_ne' hIOk, hO]
      have hpO : ProgExec A (.push rOk true) r3 r4 1 [] := by
        have h := ProgExec.push (A := A) rOk true r3; rwa [hO3] at h
      have hbody : ProgExec A
          (.popBranch rIn (clearReg rGo)
            (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
            (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo)))
          regs r4 8 [] :=
        ProgExec.popTrue hI (ProgExec.popFalse hI1
          (ProgExec.seq (hclr_at r2 (by simp [r2, r1, hrG]) hG2) hpO))
      have hG4 : r4.getD rGo [] = [] := by
        dsimp only [r4, r3]; rw [getD_set_ne' hOkG, getD_set_self' (by simp [r2, r1, hrG])]
      have hloop := ProgExec.whileStep hrG hG hbody (ProgExec.whileEmpty hG4)
      have hfin : r4 = ((((regs.set rIn rest).set rOk [true]).set rTmp acc.reverse.reverse).set rGo []) := by
        refine regs_eq_of_getD' (by simp [r4, r3, r2, r1]) fun i => ?_
        by_cases hiG : i = rGo
        · subst hiG; rw [hG4, getD_set_self' (by simp [hrG])]
        · rw [getD_set_ne' (Ne.symm hiG)]
          by_cases hiT : i = rTmp
          · subst hiT; rw [getD_set_self' (by simp [hrT]), List.reverse_reverse]
            dsimp only [r4, r3, r2, r1]
            rw [getD_set_ne' hOkT, getD_set_ne' hTG.symm, getD_set_ne' hIT, getD_set_ne' hIT, hT]
          · rw [getD_set_ne' (Ne.symm hiT)]
            by_cases hiO : i = rOk
            · subst hiO; dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hrO]),
              getD_set_self' (by simp [hrO])]
            · rw [getD_set_ne' (Ne.symm hiO)]
              by_cases hiI : i = rIn
              · subst hiI; dsimp only [r4, r3, r2]
                rw [getD_set_ne' hIOk.symm, getD_set_ne' hIG.symm, getD_set_self' (by simp [r1, hrI]),
                  getD_set_self' hrI]
              · dsimp only [r3, r2, r1]
                rw [getD_set_ne' (Ne.symm hiG), getD_set_ne' (Ne.symm hiI), getD_set_ne' (Ne.symm hiI),
                    getD_set_ne' (Ne.symm hiO), getD_set_ne' (Ne.symm hiI)]
      rw [hfin] at hloop
      exact ⟨11, by simp, by simpa using hloop⟩
    | true :: true :: rest =>
      simp only [decPairAux]
      let r1 := regs.set rIn (true :: rest)
      let r2 := r1.set rIn rest
      have hI1 : r1.getD rIn [] = true :: rest := by dsimp only [r1]; rw [getD_set_self' hrI]
      have hG2 : r2.getD rGo [] = [true] := by dsimp only [r2, r1]; rw [getD_set_ne' hIG, getD_set_ne' hIG, hG]
      have hbody : ProgExec A
          (.popBranch rIn (clearReg rGo)
            (.popBranch rIn (clearReg rGo) (.push rTmp false) (.push rTmp true))
            (.popBranch rIn (clearReg rGo) (.seq (clearReg rGo) (.push rOk true)) (clearReg rGo)))
          regs (r2.set rGo []) 7 [] :=
        ProgExec.popTrue hI (ProgExec.popTrue hI1 (hclr_at r2 (by simp [r2, r1, hrG]) hG2))
      have hloop := ProgExec.whileStep hrG hG hbody (ProgExec.whileEmpty (getD_set_self' (by simp [r2, r1, hrG])))
      exact ⟨10, r2.set rGo [], by simp, by simp [r2, r1],
        by dsimp only [r2, r1]; rw [getD_set_ne' hOkG.symm, getD_set_ne' hIOk, getD_set_ne' hIOk, hO],
        by rw [getD_set_self' (by simp [r2, r1, hrG])],
        by dsimp only [r2, r1]; rw [getD_set_ne' hTG.symm, getD_set_ne' hIT, getD_set_ne' hIT, hT]; simp,
        fun i hiI _ _ hiG => by
          dsimp only [r2, r1]; rw [getD_set_ne' (Ne.symm hiG), getD_set_ne' (Ne.symm hiI),
            getD_set_ne' (Ne.symm hiI)],
        by simpa using hloop⟩

/-- Exact execution specification for `decWordProg`: decodes the leading self-delimiting word
    from `rIn` when valid (leaving the suffix in `rIn`, the decoded word in `rOut`, `[true]` in
    `rOk`, and `rTmp = rGo = []`), and always halts in linear time with `rOk = []` when malformed. -/
theorem decWordProg_exec (A : Word → Bool) (rIn rOut rOk rTmp rGo : Nat)
    (hIO : rIn ≠ rOut) (hIOk : rIn ≠ rOk) (hIT : rIn ≠ rTmp) (hIG : rIn ≠ rGo)
    (hOOk : rOut ≠ rOk) (hOT : rOut ≠ rTmp) (hOG : rOut ≠ rGo)
    (hOkT : rOk ≠ rTmp) (hOkG : rOk ≠ rGo) (hTG : rTmp ≠ rGo)
    (regs : List Word)
    (hrI : rIn < regs.length) (hrO : rOut < regs.length) (hrOk : rOk < regs.length)
    (hrT : rTmp < regs.length) (hrG : rGo < regs.length)
    (hOut : regs.getD rOut [] = []) (hOk : regs.getD rOk [] = [])
    (hT : regs.getD rTmp [] = []) (hG : regs.getD rGo [] = []) :
    match decPair (regs.getD rIn []) with
    | some (x, rest) =>
      ∃ t, t ≤ 9 * x.length + 13 ∧
        ProgExec A (decWordProg rIn rOut rOk rTmp rGo) regs
          (((regs.set rIn rest).set rOut x).set rOk [true]) t []
    | none =>
      ∃ t rFin, t ≤ 8 * (regs.getD rIn []).length + 16 ∧ rFin.length = regs.length ∧
        rFin.getD rOk [] = [] ∧ rFin.getD rTmp [] = [] ∧ rFin.getD rGo [] = [] ∧
        (∀ i, i ≠ rIn → i ≠ rOut → i ≠ rOk → i ≠ rTmp → i ≠ rGo → rFin.getD i [] = regs.getD i []) ∧
        ProgExec A (decWordProg rIn rOut rOk rTmp rGo) regs rFin t [] := by
  set z := regs.getD rIn []
  let r1 := regs.set rGo [true]
  have hp1 : ProgExec A (.push rGo true) regs r1 1 [] := by
    have h := ProgExec.push (A := A) rGo true regs; rwa [hG] at h
  have hloop := decWordProg_loop_exec A rIn rOk rTmp rGo hIOk hIT hIG hOkT hOkG hTG z [] r1
    (by simp [r1, hrI]) (by simp [r1, hrOk]) (by simp [r1, hrT]) (by simp [r1, hrG])
    (by dsimp only [r1]; rw [getD_set_ne' hIG.symm])
    (by dsimp only [r1]; rw [getD_set_ne' hOkG.symm, hOk])
    (by dsimp only [r1]; rw [getD_set_ne' hTG.symm, hT])
    (by dsimp only [r1]; rw [getD_set_self' hrG])
  unfold decPair
  cases hdec : decPairAux [] z with
  | some p =>
    rcases p with ⟨x, rest⟩
    rw [hdec] at hloop; obtain ⟨tL, htL, hexL⟩ := hloop
    let r2 := ((((r1.set rIn rest).set rOk [true]).set rTmp x.reverse).set rGo [])
    have hrev := revMove_exec A rTmp rOut hOT.symm r2 (by simp [r2, r1, hrT]) (by simp [r2, r1, hrO])
    have hT2 : r2.getD rTmp [] = x.reverse := by
      dsimp only [r2]; rw [getD_set_ne' hTG.symm, getD_set_self' (by simp [r1, hrT])]
    have hO2 : r2.getD rOut [] = [] := by
      dsimp only [r2, r1]
      rw [getD_set_ne' hOG.symm, getD_set_ne' hOT.symm, getD_set_ne' hOOk.symm,
          getD_set_ne' hIO, getD_set_ne' hOG.symm, hOut]
    have hfin : ((r2.set rTmp []).set rOut ((r2.getD rTmp []).reverse ++ r2.getD rOut [])) =
        (((regs.set rIn rest).set rOut x).set rOk [true]) := by
      refine regs_eq_of_getD' (by simp [r2, r1]) fun i => ?_
      by_cases hiO : i = rOut
      · subst hiO; rw [getD_set_self' (by simp [r2, r1, hrO]), hT2, hO2, List.reverse_reverse, List.append_nil,
          getD_set_ne' hOOk.symm, getD_set_self' (by simp [hrO])]
      · rw [getD_set_ne' (Ne.symm hiO)]
        by_cases hiT : i = rTmp
        · subst hiT; rw [getD_set_self' (by simp [r2, r1, hrT]),
            getD_set_ne' hOkT, getD_set_ne' hOT, getD_set_ne' hIT, hT]
        · rw [getD_set_ne' (Ne.symm hiT)]
          by_cases hiG : i = rGo
          · subst hiG; dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrG]),
              getD_set_ne' hOkG, getD_set_ne' hOG, getD_set_ne' hIG, hG]
          · dsimp only [r2, r1]; rw [getD_set_ne' (Ne.symm hiG), getD_set_ne' (Ne.symm hiT)]
            by_cases hiOk : i = rOk
            · subst hiOk; rw [getD_set_self' (by simp [hrOk]), getD_set_self' (by simp [hrOk])]
            · rw [getD_set_ne' (Ne.symm hiOk), getD_set_ne' (Ne.symm hiOk), getD_set_ne' (Ne.symm hiO)]
              by_cases hiI : i = rIn
              · subst hiI; rw [getD_set_self' (by simp [hrI]), getD_set_self' hrI]
              · rw [getD_set_ne' (Ne.symm hiI), getD_set_ne' (Ne.symm hiI), getD_set_ne' (Ne.symm hiG)]
    rw [hfin] at hrev
    refine ⟨1 + (tL + (4 * (r2.getD rTmp []).length + 1)), ?_, ?_⟩
    · rw [hT2, List.length_reverse]; simp only [List.length_nil, Nat.sub_zero] at htL; omega
    · exact ProgExec.seq hp1 (ProgExec.seq hexL hrev)
  | none =>
    rw [hdec] at hloop; obtain ⟨tL, r2, htL, hr2Len, hOk2, hG2, hT2Len, hOth2, hexL⟩ := hloop
    have hrev := revMove_exec A rTmp rOut hOT.symm r2 (by simp [hr2Len, r1, hrT]) (by simp [hr2Len, r1, hrO])
    let r3 := (r2.set rTmp []).set rOut ((r2.getD rTmp []).reverse ++ r2.getD rOut [])
    refine ⟨1 + (tL + (4 * (r2.getD rTmp []).length + 1)), r3, ?_, by simp [r3, hr2Len, r1],
      by dsimp only [r3]; rw [getD_set_ne' hOOk, getD_set_ne' hOkT.symm, hOk2],
      by dsimp only [r3]; rw [getD_set_ne' hOT, getD_set_self' (by simp [hr2Len, r1, hrT])],
      by dsimp only [r3]; rw [getD_set_ne' hOG, getD_set_ne' hTG, hG2],
      fun i hiI hiO hiOk hiT hiG => ?_,
      ProgExec.seq hp1 (ProgExec.seq hexL hrev)⟩
    · simp only [List.length_nil, Nat.zero_add] at hT2Len; omega
    · dsimp only [r3]; rw [getD_set_ne' (Ne.symm hiO), getD_set_ne' (Ne.symm hiT), hOth2 i hiI hiOk hiT hiG]
      dsimp only [r1]; rw [getD_set_ne' (Ne.symm hiG)]


/-! ### Section 2: Flagship Theorems 1A & 2A — Universal Upper Bounds (`P_{1-help}(H) ⊆ NP`, `P_help -/

/-- Encode a query-answer history `tr : Trace` onto a single bit-stack as `b :: encWord q ++ ...`. -/
def encHist : Trace → Word
  | [] => []
  | (q, b) :: rest => b :: encWord q ++ encHist rest

/-- Pure functional lookup of query `q` in a history `tr`. -/
def histLookup (q : Word) : Trace → Option Bool
  | [] => none
  | (q', b) :: rest => if q == q' then some b else histLookup q rest

/-- If `histLookup q tr = some b`, then `(q, b) ∈ tr`. -/
theorem histLookup_some_mem {q : Word} {tr : Trace} {b : Bool} (h : histLookup q tr = some b) :
    (q, b) ∈ tr := by
  induction tr with
  | nil => simp [histLookup] at h
  | cons hd tl ih =>
    rcases hd with ⟨q', b'⟩
    simp only [histLookup] at h
    by_cases hq : q == q'
    · simp only [hq, ↓reduceIte, Option.some.injEq] at h
      have hqe : q = q' := beq_iff_eq.mp hq
      subst hqe; subst h; exact List.mem_cons_self
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- If `histLookup q tr = none`, then `q` does not appear anywhere in `tr`. -/
theorem histLookup_none_not_mem {q : Word} {tr : Trace} (h : histLookup q tr = none) (b : Bool) :
    (q, b) ∉ tr := by
  induction tr with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨q', b'⟩
    simp only [histLookup] at h
    by_cases hq : q == q'
    · simp [hq] at h
    · simp only [hq, Bool.false_eq_true, ↓reduceIte] at h
      intro hm
      rcases List.mem_cons.mp hm with hEq | htl
      · exact hq (beq_iff_eq.mpr (Prod.mk.inj hEq).1)
      · exact ih h htl

/-- In a consistent trace, every membership `(q, b) ∈ tr` is returned by `histLookup q tr`. -/
theorem histLookup_mem_of_consistent {tr : Trace} (hc : TraceConsistent tr) {q : Word} {b : Bool}
    (hm : (q, b) ∈ tr) : histLookup q tr = some b := by
  cases hl : histLookup q tr with
  | none => exact False.elim (histLookup_none_not_mem hl b hm)
  | some b' =>
    have hm' := histLookup_some_mem hl
    have heq := hc q b' b hm' hm
    subst heq; rfl

/-- Prepending a fresh query `(q, b)` preserves `TraceConsistent`. -/
theorem traceConsistent_cons_of_none {tr : Trace} (hc : TraceConsistent tr) {q : Word}
    (hnone : histLookup q tr = none) (b : Bool) : TraceConsistent ((q, b) :: tr) := by
  intro q' b₁ b₂ h₁ h₂
  rcases List.mem_cons.mp h₁ with h1 | h1 <;> rcases List.mem_cons.mp h₂ with h2 | h2
  · rw [(Prod.mk.inj h1).2, (Prod.mk.inj h2).2]
  · have hq : q' = q := (Prod.mk.inj h1).1; subst hq
    exact False.elim (histLookup_none_not_mem hnone b₂ h2)
  · have hq : q' = q := (Prod.mk.inj h2).1; subst hq
    exact False.elim (histLookup_none_not_mem hnone b₁ h1)
  · exact hc q' b₁ b₂ h1 h2

/-- Scan all entries of `rHist = encHist entries` into `rHist2 = encHist entries.reverse`,
    recording in `rFound`/`rAns` whether `q = regs.getD rQ []` matched an entry. -/
def scanHistProg (rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3 : Nat) : Prog :=
  .whileNonEmpty rHist
    (.seq (.popBranch rHist .skip (.push rCurB false) (.push rCurB true))
      (.seq (decWordProg rHist rEntryQ rT1 rT2 rT3)
        (.seq (clearReg rT1)
          (.seq (eqWordProg rQ rEntryQ rT1 rT2 rT3)
            (.seq
              (.popBranch rT1 .skip .skip
                (.seq (clearReg rFound)
                  (.seq (.push rFound true)
                    (.seq (clearReg rAns)
                      (.popBranch rCurB .skip (.push rCurB false)
                        (.seq (.push rCurB true) (.push rAns true)))))))
              (.seq (encWordProg rEntryQ rHist2 rT1)
                (.seq (clearReg rEntryQ)
                  (.popBranch rCurB .skip (.push rHist2 false) (.push rHist2 true)))))))))

/-- `scanHistProg` is query-free. -/
theorem scanHistProg_queryFree (rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3 : Nat) :
    (scanHistProg rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3).IsQueryFree := by
  simp [scanHistProg, Prog.IsQueryFree, decWordProg_queryFree, clearReg_queryFree,
    eqWordProg_queryFree, encWordProg_queryFree]

/-- `encHist` bit length is bounded by `entries.length * (2 * B + 3)` when every query has length `≤ B`. -/
theorem encHist_length_le {entries : Trace} {B : Nat} (hB : ∀ p ∈ entries, p.1.length ≤ B) :
    (encHist entries).length ≤ entries.length * (2 * B + 3) := by
  induction entries with
  | nil => simp [encHist]
  | cons hd tl ih =>
    rcases hd with ⟨q, b⟩
    have hq : q.length ≤ B := hB (q, b) List.mem_cons_self
    have htl := ih (fun p hp => hB p (List.mem_cons_of_mem _ hp))
    have hlen : (b :: encWord q ++ encHist tl).length = 2 * q.length + 3 + (encHist tl).length := by
      simp [encWord_length]; omega
    change (b :: encWord q ++ encHist tl).length ≤ (tl.length + 1) * (2 * B + 3)
    rw [hlen, Nat.add_mul, Nat.one_mul]; omega

/-- Reversing a consistent trace preserves `TraceConsistent`. -/
theorem traceConsistent_reverse {tr : Trace} (h : TraceConsistent tr) : TraceConsistent tr.reverse :=
  fun q b₁ b₂ h₁ h₂ => h q b₁ b₂ (List.mem_reverse.mp h₁) (List.mem_reverse.mp h₂)

/-- Full query-simulation subroutine for register `rQ`: scans `rHist` into `rHist2`, moves `rHist2`
    back into `rHist` via two `revMove`s (preserving all entries in reverse order), reuses the
    cached answer if present, otherwise pops the next witness bit from `rWit` and prepends `(q, b)`. -/
def querySimProg (rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3 : Nat) : Prog :=
  .seq (scanHistProg rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3)
    (.seq (revMove rHist2 rT1)
      (.seq (revMove rT1 rHist)
        (.popBranch rFound
          (.popBranch rWit .skip
            (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist false) (.push rBranch false)))
            (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist true) (.push rBranch true))))
          (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true))
          (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true)))))

/-- `querySimProg` is query-free. -/
theorem querySimProg_queryFree (rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3 : Nat) :
    (querySimProg rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3).IsQueryFree := by
  simp [querySimProg, Prog.IsQueryFree, scanHistProg_queryFree, revMove_queryFree, encWordProg_queryFree]

/-- Exact code length of `querySimProg` (independent of register indices). -/
def querySimLen : Nat :=
  progCodeLen (querySimProg 0 1 2 3 4 5 6 7 8 9 10 11)

private theorem progCodeLen_clearReg (r : Nat) : progCodeLen (clearReg r) = progCodeLen (clearReg 0) := rfl
private theorem progCodeLen_revMove (a b : Nat) : progCodeLen (revMove a b) = progCodeLen (revMove 0 1) := rfl
private theorem progCodeLen_decWord (a b c d e : Nat) :
    progCodeLen (decWordProg a b c d e) = progCodeLen (decWordProg 0 1 2 3 4) := rfl
private theorem progCodeLen_encWord (a b c : Nat) :
    progCodeLen (encWordProg a b c) = progCodeLen (encWordProg 0 1 2) := rfl
private theorem progCodeLen_eqWord (a b c d e : Nat) :
    progCodeLen (eqWordProg a b c d e) = progCodeLen (eqWordProg 0 1 2 3 4) := rfl

/-- `progCodeLen (querySimProg ...)` equals the constant `querySimLen`. -/
theorem progCodeLen_querySim (rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3 : Nat) :
    progCodeLen (querySimProg rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3) =
      querySimLen := rfl

private theorem scanHistProg_exec (A : Word → Bool)
    (rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3 : Nat)
    (hdist : [rQ, rHist, rHist2, rEntryQ, rFound, rAns, rCurB, rT1, rT2, rT3].Nodup) :
    ∀ (entries revAcc : Trace) (B : Nat) (foundAcc ansAcc : Bool) (regs : List Word),
      (∀ r ∈ [rQ, rHist, rHist2, rEntryQ, rFound, rAns, rCurB, rT1, rT2, rT3], r < regs.length) →
      (∀ p ∈ entries, p.1.length ≤ B) →
      TraceConsistent (entries ++ revAcc) →
      (foundAcc = true → (regs.getD rQ [], ansAcc) ∈ revAcc) →
      (foundAcc = false → ansAcc = false ∧ ∀ b, (regs.getD rQ [], b) ∉ revAcc) →
      regs.getD rHist [] = encHist entries →
      regs.getD rHist2 [] = encHist revAcc →
      regs.getD rEntryQ [] = [] →
      regs.getD rFound [] = (if foundAcc then [true] else []) →
      regs.getD rAns [] = (if ansAcc then [true] else []) →
      regs.getD rCurB [] = [] →
      regs.getD rT1 [] = [] → regs.getD rT2 [] = [] → regs.getD rT3 [] = [] →
      ∃ t, t ≤ entries.length * (22 * (regs.getD rQ []).length + 40 * B + 80) + 1 ∧
        let res := histLookup (regs.getD rQ []) (entries ++ revAcc)
        ProgExec A (scanHistProg rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3) regs
          ((((regs.set rHist []).set rHist2 (encHist (entries.reverse ++ revAcc))).set rFound
            (if res.isSome then [true] else [])).set rAns
              (match res with | some true => [true] | _ => [])) t [] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hdist
  rcases hdist with ⟨⟨hQH, hQH2, hQE, hQF, hQA, hQB, hQ1, hQ2, hQ3⟩,
    ⟨hHH2, hHE, hHF, hHA, hHB, hH1, hH2, hH3⟩, ⟨hH2E, hH2F, hH2A, hH2B, hH21, hH22, hH23⟩,
    ⟨hEF, hEA, hEB, hE1, hE2, hE3⟩, ⟨hFA, hFB, hF1, hF2, hF3⟩,
    ⟨hAB, hA1, hA2, hA3⟩, ⟨hB1, hB2, hB3⟩, ⟨h12, h13⟩, h23⟩
  intro entries; induction entries with
  | nil =>
    intro revAcc B foundAcc ansAcc regs hlt _ hcons hft hff hH hH2r _ hFr hAr _ _ _ _
    have hltH := hlt rHist (by simp); have hltH2 := hlt rHist2 (by simp)
    have hltF := hlt rFound (by simp); have hltA := hlt rAns (by simp)
    have hres : histLookup (regs.getD rQ []) ([] ++ revAcc) = if foundAcc then some ansAcc else none := by
      simp only [List.nil_append]
      cases foundAcc
      · cases hl : histLookup (regs.getD rQ []) revAcc with
        | none => rfl
        | some b => exact False.elim ((hff rfl).2 b (histLookup_some_mem hl))
      · exact histLookup_mem_of_consistent (by simpa using hcons) (hft rfl)
    refine ⟨1, by simp, ?_⟩
    dsimp only
    have heq : ((((regs.set rHist []).set rHist2 (encHist ([].reverse ++ revAcc))).set rFound
        (if (histLookup (regs.getD rQ []) ([] ++ revAcc)).isSome then [true] else [])).set rAns
          (match histLookup (regs.getD rQ []) ([] ++ revAcc) with | some true => [true] | _ => [])) = regs := by
      rw [hres]; refine regs_eq_of_getD' (by simp) fun i => ?_
      simp only [getD_set_ite, List.length_set, List.reverse_nil, List.nil_append]
      by_cases hiA : i = rAns
      · subst hiA; simp only [hltA, and_self, ↓reduceIte, hAr]
        cases foundAcc
        · simp [(hff rfl).1]
        · cases ansAcc <;> simp
      · by_cases hiF : i = rFound
        · subst hiF; simp only [hltF, hiA, and_self, false_and, ↓reduceIte, hFr]; cases foundAcc <;> simp
        · by_cases hiH2 : i = rHist2
          · subst hiH2; simp only [hltH2, hiA, hiF, and_self, false_and, ↓reduceIte, hH2r]
          · by_cases hiH : i = rHist
            · subst hiH; simp only [hltH, hiA, hiF, hiH2, and_self, false_and, ↓reduceIte, hH, encHist]
            · simp only [hiA, hiF, hiH2, hiH, false_and, ↓reduceIte]
    rw [heq]; exact ProgExec.whileEmpty (by simpa [encHist] using hH)
  | cons hd tl ih =>
    rcases hd with ⟨q', b'⟩
    intro revAcc B foundAcc ansAcc regs hlt hB hcons hft hff hH hH2r hEr hFr hAr hBr h1r h2r h3r
    set q := regs.getD rQ []
    have hltQ := hlt rQ (by simp); have hltH := hlt rHist (by simp)
    have hltH2 := hlt rHist2 (by simp); have hltE := hlt rEntryQ (by simp)
    have hltF := hlt rFound (by simp); have hltA := hlt rAns (by simp)
    have hltB := hlt rCurB (by simp); have hlt1 := hlt rT1 (by simp)
    have hlt2 := hlt rT2 (by simp); have hlt3 := hlt rT3 (by simp)
    have hq'B : q'.length ≤ B := hB (q', b') List.mem_cons_self
    let r1 := regs.set rHist (encWord q' ++ encHist tl); let r2 := r1.set rCurB [b']
    have hs1 : ProgExec A (.popBranch rHist .skip (.push rCurB false) (.push rCurB true)) regs r2 2 [] := by
      have hp : ProgExec A (.push rCurB b') r1 r2 1 [] := by
        have h := ProgExec.push (A := A) rCurB b' r1
        rwa [show r1.getD rCurB [] = [] by dsimp only [r1]; rw [getD_set_ne' hHB, hBr]] at h
      cases b'
      · exact ProgExec.popFalse hH hp
      · exact ProgExec.popTrue hH hp
    have hH_r2 : r2.getD rHist [] = encPair q' (encHist tl) := by
      dsimp only [r2, r1]; rw [getD_set_ne' hHB.symm, getD_set_self' hltH]; rfl
    have hdec := decWordProg_exec A rHist rEntryQ rT1 rT2 rT3 hHE hH1 hH2 hH3 hE1 hE2 hE3 h12 h13 h23 r2
      (by simp [r2, r1, hltH]) (by simp [r2, r1, hltE]) (by simp [r2, r1, hlt1])
      (by simp [r2, r1, hlt2]) (by simp [r2, r1, hlt3])
      (by dsimp only [r2, r1]; rw [getD_set_ne' hEB.symm, getD_set_ne' hHE, hEr])
      (by dsimp only [r2, r1]; rw [getD_set_ne' hB1, getD_set_ne' hH1, h1r])
      (by dsimp only [r2, r1]; rw [getD_set_ne' hB2, getD_set_ne' hH2, h2r])
      (by dsimp only [r2, r1]; rw [getD_set_ne' hB3, getD_set_ne' hH3, h3r])
    rw [hH_r2, decPair_encPair] at hdec; obtain ⟨tDec, htDec, hs2⟩ := hdec
    let r3 := (((r2.set rHist (encHist tl)).set rEntryQ q').set rT1 [true])
    have hs3 : ProgExec A (clearReg rT1) r3 (r3.set rT1 []) 5 [] := by
      have h := clearReg_exec A rT1 r3 (by simp [r3, r2, r1, hlt1])
      rwa [show r3.getD rT1 [] = [true] by dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hlt1])]] at h
    let r4 := r3.set rT1 []
    have hQ4 : r4.getD rQ [] = q := by
      dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' hQ1.symm, getD_set_ne' hQ1.symm, getD_set_ne' hQE.symm,
        getD_set_ne' hQH.symm, getD_set_ne' hQB.symm, getD_set_ne' hQH.symm]
    have hE4 : r4.getD rEntryQ [] = q' := by
      dsimp only [r4, r3]; rw [getD_set_ne' hE1.symm, getD_set_ne' hE1.symm, getD_set_self' (by simp [r2, r1, hltE])]
    obtain ⟨tEq, htEq, hs4⟩ := eqWordProg_exec A rQ rEntryQ rT1 rT2 rT3 hQE hQ1 hQ2 hQ3 hE1 hE2 hE3 h12 h13 h23 r4
      (by simp [r4, r3, r2, r1, hltQ]) (by simp [r4, r3, r2, r1, hltE]) (by simp [r4, r3, r2, r1, hlt1])
      (by simp [r4, r3, r2, r1, hlt2]) (by simp [r4, r3, r2, r1, hlt3])
      (by dsimp only [r4]; rw [getD_set_self' (by simp [r3, r2, r1, hlt1])])
      (by dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' h12, getD_set_ne' h12, getD_set_ne' hE2, getD_set_ne' hH2,
        getD_set_ne' hB2, getD_set_ne' hH2, h2r])
      (by dsimp only [r4, r3, r2, r1]; rw [getD_set_ne' h13, getD_set_ne' h13, getD_set_ne' hE3, getD_set_ne' hH3,
        getD_set_ne' hB3, getD_set_ne' hH3, h3r])
    rw [hQ4, hE4] at hs4 htEq
    let r5 := r4.set rT1 (if q == q' then [true] else [])
    let nextFound := foundAcc || (q == q'); let nextAns := if q == q' then b' else ansAcc
    have hF5 : r5.getD rFound [] = (if foundAcc then [true] else []) := by
      dsimp only [r5, r4, r3, r2, r1]; rw [getD_set_ne' hF1.symm, getD_set_ne' hF1.symm, getD_set_ne' hF1.symm,
        getD_set_ne' hEF, getD_set_ne' hHF, getD_set_ne' hFB.symm, getD_set_ne' hHF, hFr]
    have hA5 : r5.getD rAns [] = (if ansAcc then [true] else []) := by
      dsimp only [r5, r4, r3, r2, r1]; rw [getD_set_ne' hA1.symm, getD_set_ne' hA1.symm, getD_set_ne' hA1.symm,
        getD_set_ne' hEA, getD_set_ne' hHA, getD_set_ne' hAB.symm, getD_set_ne' hHA, hAr]
    have hB5 : r5.getD rCurB [] = [b'] := by
      dsimp only [r5, r4, r3, r2]; rw [getD_set_ne' hB1.symm, getD_set_ne' hB1.symm, getD_set_ne' hB1.symm,
        getD_set_ne' hEB, getD_set_ne' hHB, getD_set_self' (by simp [r1, hltB])]
    let r6 := (((r5.set rT1 []).set rFound (if nextFound then [true] else [])).set rAns
      (if nextAns then [true] else []))
    have hstep5 : ∃ t5, t5 ≤ 20 ∧
        ProgExec A (.popBranch rT1 .skip .skip (.seq (clearReg rFound) (.seq (.push rFound true)
          (.seq (clearReg rAns) (.popBranch rCurB .skip (.push rCurB false) (.seq (.push rCurB true)
            (.push rAns true)))))))
          r5 r6 t5 [] := by
      have hr5len : r5.length = regs.length := by simp [r5, r4, r3, r2, r1]
      cases hqq : (q == q')
      · have h15 : r5.getD rT1 [] = [] := by
          dsimp only [r5]; rw [getD_set_self' (by simp [r4, r3, r2, r1, hlt1]), hqq]; rfl
        have hr6_eq : r6 = r5 := by
          refine regs_eq_of_getD' (by simp [r6]) fun i => ?_
          simp only [r6, nextAns, nextFound, hqq, Bool.false_eq_true, ↓reduceIte, Bool.or_false,
            getD_set_ite, List.length_set, hr5len]
          by_cases hiA : i = rAns
          · subst hiA; simp only [hltA, and_self, ↓reduceIte]; exact hA5.symm
          · by_cases hiF : i = rFound
            · subst hiF; simp only [hltF, hiA, and_self, false_and, ↓reduceIte]; exact hF5.symm
            · by_cases hi1 : i = rT1
              · subst hi1; simp only [hlt1, hiA, hiF, and_self, false_and, ↓reduceIte]; exact h15.symm
              · simp only [hiA, hiF, hi1, false_and, ↓reduceIte]
        exact ⟨2, by omega, by rw [hr6_eq]; exact ProgExec.popEmpty h15 (ProgExec.skip r5)⟩
      · have h15 : r5.getD rT1 [] = [true] := by
          dsimp only [r5]; rw [getD_set_self' (by simp [r4, r3, r2, r1, hlt1]), hqq]; rfl
        let r5a := r5.set rT1 []; let r5b := r5a.set rFound []; let r5c := r5b.set rFound [true]
        let r5d := r5c.set rAns []; let r5e := r5d.set rCurB []
        have hclrF := clearReg_exec A rFound r5a (by simp [r5a, hr5len, hltF])
        have htCF : 4 * (r5a.getD rFound []).length + 1 ≤ 5 := by
          have h : r5a.getD rFound [] = (if foundAcc then [true] else []) := by
            dsimp only [r5a]; rw [getD_set_ne' hF1.symm, hF5]
          rw [h]; cases foundAcc <;> simp
        have hpF : ProgExec A (.push rFound true) r5b r5c 1 [] := by
          have h := ProgExec.push (A := A) rFound true r5b; rwa [getD_set_self' (by simp [r5a, hr5len, hltF])] at h
        have hclrA := clearReg_exec A rAns r5c (by simp [r5c, r5b, r5a, hr5len, hltA])
        have htCA : 4 * (r5c.getD rAns []).length + 1 ≤ 5 := by
          have h : r5c.getD rAns [] = (if ansAcc then [true] else []) := by
            dsimp only [r5c, r5b, r5a]; rw [getD_set_ne' hFA, getD_set_ne' hFA, getD_set_ne' hA1.symm, hA5]
          rw [h]; cases ansAcc <;> simp
        have hB5d : r5d.getD rCurB [] = [b'] := by
          dsimp only [r5d, r5c, r5b, r5a]; rw [getD_set_ne' hAB, getD_set_ne' hFB, getD_set_ne' hFB,
            getD_set_ne' hB1.symm, hB5]
        have hpB : ProgExec A (.push rCurB b') r5e (r5e.set rCurB [b']) 1 [] := by
          have h := ProgExec.push (A := A) rCurB b' r5e; rwa [getD_set_self' (by simp [r5d, r5c, r5b, r5a, hr5len,
            hltB])] at h
        have hfinB : ∃ tB,
          tB ≤ 3 ∧ ProgExec A (.popBranch rCurB .skip (.push rCurB false) (.seq (.push rCurB true)
          (.push rAns true))) r5d r6 tB [] := by
          cases b'
          · refine ⟨2, by omega, ?_⟩
            have heq : r5e.set rCurB [false] = r6 := by
              refine regs_eq_of_getD' (by simp [r6, r5e, r5d, r5c, r5b, r5a]) fun i => ?_
              simp only [r6, r5e, r5d, r5c, r5b, r5a, nextAns, nextFound, hqq, Bool.or_true, Bool.false_eq_true,
                ↓reduceIte, getD_set_ite, List.length_set, hr5len]
              by_cases hiB : i = rCurB
              · subst hiB; simp only [hltB, hAB.symm, hFB.symm, hB1, and_self, false_and, ↓reduceIte]; exact hB5.symm
              · by_cases hiA : i = rAns
                · subst hiA; simp only [hltA, hiB, and_self, false_and, ↓reduceIte]
                · by_cases hiF : i = rFound
                  · subst hiF; simp only [hltF, hiB, hiA, and_self, false_and, ↓reduceIte]
                  · simp only [hiB, hiA, hiF, false_and, ↓reduceIte]
            rw [← heq]; exact ProgExec.popFalse hB5d hpB
          · let r5f := r5e.set rCurB [true]
            have hpA : ProgExec A (.push rAns true) r5f (r5f.set rAns [true]) 1 [] := by
              have h := ProgExec.push (A := A) rAns true r5f
              have hA5f : r5f.getD rAns [] = [] := by
                dsimp only [r5f, r5e, r5d]
                rw [getD_set_ne' hAB.symm, getD_set_ne' hAB.symm,
                  getD_set_self' (by simp [r5c, r5b, r5a, hr5len, hltA])]
              rwa [hA5f] at h
            have heq : r5f.set rAns [true] = r6 := by
              refine regs_eq_of_getD' (by simp [r6, r5f, r5e, r5d, r5c, r5b, r5a]) fun i => ?_
              simp only [r6, r5f, r5e, r5d, r5c, r5b, r5a, nextAns, nextFound, hqq, Bool.or_true, ↓reduceIte,
                getD_set_ite, List.length_set, hr5len]
              by_cases hiA : i = rAns
              · subst hiA; simp only [hltA, and_self, ↓reduceIte]
              · by_cases hiB : i = rCurB
                · subst hiB; simp only [hltB, hiA, hFB.symm, hB1, and_self, false_and, ↓reduceIte]; exact hB5.symm
                · by_cases hiF : i = rFound
                  · subst hiF; simp only [hltF, hiA, hiB, and_self, false_and, ↓reduceIte]
                  · simp only [hiA, hiB, hiF, false_and, ↓reduceIte]
            exact ⟨3, by omega, by rw [← heq]; exact ProgExec.popTrue hB5d (ProgExec.seq hpB hpA)⟩
        obtain ⟨tB, htB, hsB⟩ := hfinB
        exact ⟨(4 * (r5a.getD rFound []).length + 1) + (1 + ((4 * (r5c.getD rAns []).length + 1) + tB)) + 1,
          by omega, ProgExec.popTrue h15 (ProgExec.seq hclrF (ProgExec.seq hpF (ProgExec.seq hclrA hsB)))⟩
    obtain ⟨t5, ht5, hs5⟩ := hstep5
    have hE6 : r6.getD rEntryQ [] = q' := by
      dsimp only [r6, r5]; rw [getD_set_ne' hEA.symm, getD_set_ne' hEF.symm, getD_set_ne' hE1.symm,
        getD_set_ne' hE1.symm, hE4]
    have hH26 : r6.getD rHist2 [] = encHist revAcc := by
      dsimp only [r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' hH2A.symm, getD_set_ne' hH2F.symm, getD_set_ne' hH21.symm,
        getD_set_ne' hH21.symm, getD_set_ne' hH21.symm, getD_set_ne' hH21.symm, getD_set_ne' hH2E.symm,
        getD_set_ne' hHH2, getD_set_ne' hH2B.symm, getD_set_ne' hHH2, hH2r]
    have hs6 := encWordProg_exec A rEntryQ rHist2 rT1 hH2E.symm hE1 hH21 r6
      (by simp [r6, r5, r4, r3, r2, r1, hltE]) (by simp [r6, r5, r4, r3, r2, r1, hltH2]) (by simp [r6, r5, r4, r3,
        r2, r1, hlt1])
      (by dsimp only [r6]; rw [getD_set_ne' hA1, getD_set_ne' hF1, getD_set_self' (by simp [r5, r4, r3, r2, r1,
        hlt1])])
    rw [hE6, hH26] at hs6
    let r7 := r6.set rHist2 (encWord q' ++ encHist revAcc)
    have hs7 := clearReg_exec A rEntryQ r7 (by simp [r7, r6, r5, r4, r3, r2, r1, hltE])
    rw [show r7.getD rEntryQ [] = q' by dsimp only [r7]; rw [getD_set_ne' hH2E, hE6]] at hs7
    let r8 := r7.set rEntryQ []; let r8a := r8.set rCurB [];
      let r9 := r8a.set rHist2 (b' :: encWord q' ++ encHist revAcc)
    have hB8 : r8.getD rCurB [] = [b'] := by
      dsimp only [r8, r7, r6]; rw [getD_set_ne' hEB, getD_set_ne' hH2B, getD_set_ne' hAB, getD_set_ne' hFB,
        getD_set_ne' hB1.symm, hB5]
    have hs8 : ProgExec A (.popBranch rCurB .skip (.push rHist2 false) (.push rHist2 true)) r8 r9 2 [] := by
      have hp : ProgExec A (.push rHist2 b') r8a r9 1 [] := by
        have h := ProgExec.push (A := A) rHist2 b' r8a
        have hH8a : r8a.getD rHist2 [] = encWord q' ++ encHist revAcc := by
          dsimp only [r8a, r8, r7]
          rw [getD_set_ne' hH2B.symm, getD_set_ne' hH2E.symm,
            getD_set_self' (by simp [r6, r5, r4, r3, r2, r1, hltH2])]
        rwa [hH8a] at h
      cases b'
      · exact ProgExec.popFalse hB8 hp
      · exact ProgExec.popTrue hB8 hp
    have hbody := ProgExec.seq hs1 (ProgExec.seq hs2 (ProgExec.seq hs3 (ProgExec.seq hs4
      (ProgExec.seq hs5 (ProgExec.seq hs6 (ProgExec.seq hs7 hs8))))))
    have hcons' : TraceConsistent (tl ++ (q', b') :: revAcc) := fun q0 b1 b2 h1 h2 => by
      have hmem : ∀ x, x ∈ tl ++ (q', b') :: revAcc → x ∈ (q', b') :: tl ++ revAcc := fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
        · rcases List.mem_cons.mp h with rfl | h'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_append_right _ h')
      exact hcons q0 b1 b2 (hmem _ h1) (hmem _ h2)
    have hQ9 : r9.getD rQ [] = q := by
      dsimp only [r9, r8a, r8, r7, r6, r5]; rw [getD_set_ne' hQH2.symm, getD_set_ne' hQB.symm, getD_set_ne' hQE.symm,
        getD_set_ne' hQH2.symm, getD_set_ne' hQA.symm, getD_set_ne' hQF.symm, getD_set_ne' hQ1.symm,
          getD_set_ne' hQ1.symm, hQ4]
    have hft' : nextFound = true → (r9.getD rQ [], nextAns) ∈ (q', b') :: revAcc := by
      rw [hQ9]; intro hnf; cases hqq : (q == q')
      · simp only [nextFound, nextAns, hqq, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hnf ⊢
        exact List.mem_cons_of_mem _ (hft hnf)
      · have hqe : q = q' := beq_iff_eq.mp hqq; subst hqe; simp only [nextAns, hqq,
        ↓reduceIte]; exact List.mem_cons_self
    have hff' : nextFound = false → nextAns = false ∧ ∀ b, (r9.getD rQ [], b) ∉ (q', b') :: revAcc := by
      rw [hQ9]; intro hnf
      have ⟨hfa, hqq⟩ : foundAcc = false ∧ (q == q') = false := by simpa [nextFound, Bool.or_eq_false_iff] using hnf
      refine ⟨by simp [nextAns, hqq, (hff hfa).1], fun b hm => ?_⟩
      rcases List.mem_cons.mp hm with hEq | htl
      · exact (beq_eq_false_iff_ne.mp hqq) (Prod.mk.inj hEq).1
      · exact (hff hfa).2 b htl
    obtain ⟨tRec, htRec, hrec⟩ := ih ((q', b') :: revAcc) B nextFound nextAns r9
      (fun r hr => by simp [r9, r8a, r8, r7, r6, r5, r4, r3, r2, r1, hlt r hr])
      (fun p hp => hB p (List.mem_cons_of_mem _ hp)) hcons' hft' hff'
      (by dsimp only [r9, r8a, r8, r7, r6, r5, r4, r3]; rw [getD_set_ne' hHH2.symm, getD_set_ne' hHB.symm,
        getD_set_ne' hHE.symm, getD_set_ne' hHH2.symm, getD_set_ne' hHA.symm, getD_set_ne' hHF.symm,
        getD_set_ne' hH1.symm, getD_set_ne' hH1.symm, getD_set_ne' hH1.symm, getD_set_ne' hH1.symm,
        getD_set_ne' hHE.symm, getD_set_self' (by simp [r2, r1, hltH])])
      (by dsimp only [r9]; rw [getD_set_self' (by simp [r8a, r8, r7, r6, r5, r4, r3, r2, r1, hltH2])]; rfl)
      (by dsimp only [r9, r8a, r8]; rw [getD_set_ne' hH2E, getD_set_ne' hEB.symm, getD_set_self' (by simp [r7, r6,
        r5, r4, r3, r2, r1, hltE])])
      (by dsimp only [r9, r8a, r8, r7, r6]; rw [getD_set_ne' hH2F, getD_set_ne' hFB.symm, getD_set_ne' hEF,
        getD_set_ne' hH2F, getD_set_ne' hFA.symm, getD_set_self' (by simp [r5, r4, r3, r2, r1, hltF])])
      (by dsimp only [r9, r8a, r8, r7, r6]; rw [getD_set_ne' hH2A, getD_set_ne' hAB.symm, getD_set_ne' hEA,
        getD_set_ne' hH2A, getD_set_self' (by simp [r5, r4, r3, r2, r1, hltA])])
      (by dsimp only [r9, r8a]; rw [getD_set_ne' hH2B, getD_set_self' (by simp [r8, r7, r6, r5, r4, r3, r2, r1,
        hltB])])
      (by dsimp only [r9, r8a, r8, r7, r6]; rw [getD_set_ne' hH21, getD_set_ne' hB1, getD_set_ne' hE1,
        getD_set_ne' hH21, getD_set_ne' hA1, getD_set_ne' hF1, getD_set_self' (by simp [r5, r4, r3, r2, r1, hlt1])])
      (by dsimp only [r9, r8a, r8, r7, r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' hH22, getD_set_ne' hB2,
        getD_set_ne' hE2, getD_set_ne' hH22, getD_set_ne' hA2, getD_set_ne' hF2, getD_set_ne' h12, getD_set_ne' h12,
        getD_set_ne' h12, getD_set_ne' h12, getD_set_ne' hE2, getD_set_ne' hH2, getD_set_ne' hB2, getD_set_ne' hH2,
        h2r])
      (by dsimp only [r9, r8a, r8, r7, r6, r5, r4, r3, r2, r1]; rw [getD_set_ne' hH23, getD_set_ne' hB3,
        getD_set_ne' hE3, getD_set_ne' hH23, getD_set_ne' hA3, getD_set_ne' hF3, getD_set_ne' h13, getD_set_ne' h13,
        getD_set_ne' h13, getD_set_ne' h13, getD_set_ne' hE3, getD_set_ne' hH3, getD_set_ne' hB3, getD_set_ne' hH3,
        h3r])
    have hres_eq : histLookup (r9.getD rQ []) (tl ++ (q', b') :: revAcc) =
        histLookup q (((q', b') :: tl) ++ revAcc) := by
      rw [hQ9]; cases hl : histLookup q (((q', b') :: tl) ++ revAcc) with
      | none =>
        cases hl2 : histLookup q (tl ++ (q', b') :: revAcc) with
        | none => rfl
        | some b =>
          have hm := histLookup_some_mem hl2
          exact False.elim (histLookup_none_not_mem hl b (by
            rcases List.mem_append.mp hm with h | h
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
            · rcases List.mem_cons.mp h with hEq | h'
              · exact hEq ▸ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ h')))
      | some b =>
        have hm := histLookup_some_mem hl
        exact histLookup_mem_of_consistent hcons' (by
          rcases List.mem_cons.mp hm with hEq | h
          · exact List.mem_append_right _ (hEq ▸ List.mem_cons_self)
          · rcases List.mem_append.mp h with h1 | h2
            · exact List.mem_append_left _ h1
            · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    have hfin : ((((r9.set rHist []).set rHist2 (encHist (tl.reverse ++ (q', b') :: revAcc))).set rFound
        (if (histLookup (r9.getD rQ []) (tl ++ (q', b') :: revAcc)).isSome then [true] else [])).set rAns
          (match histLookup (r9.getD rQ []) (tl ++ (q', b') :: revAcc) with | some true => [true] | _ => [])) =
        ((((regs.set rHist []).set rHist2 (encHist (((q', b') :: tl).reverse ++ revAcc))).set rFound
          (if (histLookup q (((q', b') :: tl) ++ revAcc)).isSome then [true] else [])).set rAns
            (match histLookup q (((q', b') :: tl) ++ revAcc) with | some true => [true] | _ => [])) := by
      rw [hres_eq]; refine regs_eq_of_getD' (by simp [r9, r8a, r8, r7, r6, r5, r4, r3, r2, r1]) fun i => ?_
      simp only [r9, r8a, r8, r7, r6, r5, r4, r3, r2, r1, getD_set_ite, List.length_set, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      by_cases hiA : i = rAns
      · subst hiA; simp only [hltA, and_self, ↓reduceIte]
      · by_cases hiF : i = rFound
        · subst hiF; simp only [hltF, hiA, and_self, false_and, ↓reduceIte]
        · by_cases hiH2 : i = rHist2
          · subst hiH2; simp only [hltH2, hiA, hiF, and_self, false_and, ↓reduceIte]
          · by_cases hiH : i = rHist
            · subst hiH; simp only [hltH, hiA, hiF, hiH2, and_self, false_and, ↓reduceIte]
            · by_cases hiB : i = rCurB
              · subst hiB; simp only [hltB, hiA, hiF, hiH2, hiH, and_self, false_and, ↓reduceIte, hBr]
              · by_cases hiE : i = rEntryQ
                · subst hiE; simp only [hltE, hiA, hiF, hiH2, hiH, hiB, and_self, false_and, ↓reduceIte, hEr]
                · by_cases hi1 : i = rT1
                  · subst hi1; simp only [hlt1, hiA, hiF, hiH2, hiH, hiB, hiE, and_self, false_and, ↓reduceIte, h1r]
                  · simp only [hiA, hiF, hiH2, hiH, hiB, hiE, hi1, false_and, ↓reduceIte]
    dsimp only at hrec; rw [hfin] at hrec; rw [hQ9] at htRec
    refine ⟨(2 + (tDec + (5 + (tEq + (t5 + ((10 * q'.length + 4) + ((4 * q'.length + 1) + 2))))))) + tRec + 2,
      by rw [List.length_cons, Nat.add_mul, Nat.one_mul]; omega,
      ProgExec.whileStep hltH (by simpa [encHist] using hH) hbody hrec⟩

/-- Combined execution specification for `querySimProg`: scans `rHist`, restores it via two
    `revMove`s (leaving `entries.reverse`), and either returns cached `b` in `rBranch` or consumes
    the head bit of `rWit` and prepends `(q, b)` onto `rHist`. -/
private theorem querySimProg_exec (A : Word → Bool)
    (rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3 : Nat)
    (hdist : [rQ, rWit, rHist, rHist2, rEntryQ, rFound, rAns, rCurB, rBranch, rT1, rT2, rT3].Nodup)
    (entries : Trace) (B : Nat) (regs : List Word)
    (hlt : ∀ r ∈ [rQ, rWit, rHist, rHist2, rEntryQ, rFound, rAns, rCurB, rBranch, rT1, rT2, rT3], r < regs.length)
    (hB : ∀ p ∈ entries, p.1.length ≤ B) (hcons : TraceConsistent entries)
    (hH : regs.getD rHist [] = encHist entries)
    (hH2 : regs.getD rHist2 [] = []) (hE : regs.getD rEntryQ [] = [])
    (hF : regs.getD rFound [] = []) (hA : regs.getD rAns [] = [])
    (hCb : regs.getD rCurB [] = []) (hBr : regs.getD rBranch [] = [])
    (h1 : regs.getD rT1 [] = []) (h2 : regs.getD rT2 [] = []) (h3 : regs.getD rT3 [] = []) :
    let q := regs.getD rQ []
    ∃ t, t ≤ (entries.length + 1) * (22 * q.length + 64 * B + 130) + 20 ∧
      match histLookup q entries with
      | some b =>
        ProgExec A (querySimProg rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3)
          regs ((regs.set rHist (encHist entries.reverse)).set rBranch [b]) t []
      | none =>
        match regs.getD rWit [] with
        | [] =>
          ProgExec A (querySimProg rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3)
            regs (regs.set rHist (encHist entries.reverse)) t []
        | b :: restW =>
          ProgExec A (querySimProg rQ rWit rHist rHist2 rEntryQ rFound rAns rCurB rBranch rT1 rT2 rT3)
            regs (((regs.set rWit restW).set rHist (encHist ((q, b) :: entries.reverse))).set rBranch [b]) t [] := by
  have hsub_scan : [rQ, rHist, rHist2, rEntryQ, rFound, rAns, rCurB, rT1, rT2, rT3].Sublist
      [rQ, rWit, rHist, rHist2, rEntryQ, rFound, rAns, rCurB, rBranch, rT1, rT2, rT3] :=
    .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _
      (.cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ .slnil)))))))))))
  have hdist' := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true, ← ne_eq] at hdist'
  rcases hdist' with ⟨⟨hQW, hQH, _, _, _, _, _, _, hQ1, _, _⟩, ⟨hWH, _, _, _, _, _, hWBr, hW1, _, _⟩,
    ⟨hHH2, _, hHF, hHA, _, hHBr, hH1, _, _⟩, ⟨_, hH2F, hH2A, _, _, hH21, _, _⟩, _,
    ⟨hFA, _, hFBr, hF1, _, _⟩, ⟨_, hABr, hA1, _, _⟩, _, _, _, _⟩
  have hWQ := hQW.symm; have hAH2 := hH2A.symm; have hFH2 := hH2F.symm
  have hAH := hHA.symm; have hFH := hHF.symm; have hH2H := hHH2.symm; have hAF := hFA.symm
  set q := regs.getD rQ []
  have hltQ := hlt rQ (by simp); have hltW := hlt rWit (by simp)
  have hltH := hlt rHist (by simp); have hltH2 := hlt rHist2 (by simp)
  have hltF := hlt rFound (by simp); have hltA := hlt rAns (by simp)
  have hltBr := hlt rBranch (by simp); have hlt1 := hlt rT1 (by simp)
  obtain ⟨t1, ht1, hs1⟩ := scanHistProg_exec A rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3
    (hsub_scan.nodup hdist) entries [] B false false regs
    (fun r hr => hlt r (hsub_scan.subset hr)) hB (by simpa using hcons)
    (by simp) (by simp) hH (by simpa [encHist] using hH2) hE (by simpa using hF) (by simpa using hA)
    hCb h1 h2 h3
  dsimp only at hs1; rw [List.append_nil] at hs1
  let wRev := encHist entries.reverse
  let res := histLookup q entries
  let r1 := ((((regs.set rHist []).set rHist2 wRev).set rFound
    (if res.isSome then [true] else [])).set rAns (match res with | some true => [true] | _ => []))
  have hs1' : ProgExec A (scanHistProg rQ rHist rHist2 rEntryQ rFound rAns rCurB rT1 rT2 rT3) regs r1 t1 [] := by
    simpa [r1, res, wRev, q] using hs1
  have hm1 := revMove_exec A rHist2 rT1 hH21 r1 (by simp [r1, hltH2]) (by simp [r1, hlt1])
  have hH2_1 : r1.getD rHist2 [] = wRev := by
    dsimp only [r1]; rw [getD_set_ne' hAH2, getD_set_ne' hFH2, getD_set_self' (by simp [hltH2])]
  have h1_1 : r1.getD rT1 [] = [] := by
    dsimp only [r1]; rw [getD_set_ne' hA1, getD_set_ne' hF1, getD_set_ne' hH21, getD_set_ne' hH1, h1]
  let r1a := (r1.set rHist2 []).set rT1 wRev.reverse
  have hm1' : ProgExec A (revMove rHist2 rT1) r1 r1a (4 * wRev.length + 1) [] := by
    rw [hH2_1, h1_1, List.append_nil] at hm1; exact hm1
  have hm2 := revMove_exec A rT1 rHist hH1.symm r1a (by simp [r1a, r1, hlt1]) (by simp [r1a, r1, hltH])
  have h1_1a : r1a.getD rT1 [] = wRev.reverse := by
    dsimp only [r1a]; rw [getD_set_self' (by simp [r1, hlt1])]
  have hH_1a : r1a.getD rHist [] = [] := by
    dsimp only [r1a, r1]; rw [getD_set_ne' hH1.symm, getD_set_ne' hH2H, getD_set_ne' hAH, getD_set_ne' hFH,
      getD_set_ne' hH2H, getD_set_self' hltH]
  let r2 := ((regs.set rHist wRev).set rFound (if res.isSome then [true] else [])).set rAns
    (match res with | some true => [true] | _ => [])
  have hr2_eq : (r1a.set rT1 []).set rHist (wRev.reverse.reverse ++ []) = r2 := by
    refine regs_eq_of_getD' (by simp [r2, r1a, r1]) fun i => ?_
    simp only [r2, r1a, r1, getD_set_ite, List.length_set, List.reverse_reverse, List.append_nil]
    by_cases hiH : i = rHist
    · subst hiH; simp only [hltH, hAH.symm, hFH.symm, and_self, false_and, ↓reduceIte]
    · by_cases hi1 : i = rT1
      · subst hi1; simp only [hlt1, hH1.symm, hA1.symm, hF1.symm, and_self, false_and, ↓reduceIte, h1]
      · by_cases hiH2 : i = rHist2
        · subst hiH2; simp only [hltH2, hH2H, hH21, hAH2.symm, hFH2.symm, and_self, false_and, ↓reduceIte, hH2]
        · simp only [hiH, hi1, hiH2, false_and, ↓reduceIte]
  have hm2' : ProgExec A (revMove rT1 rHist) r1a r2 (4 * wRev.length + 1) [] := by
    rw [h1_1a, hH_1a, List.length_reverse, hr2_eq] at hm2; exact hm2
  have hwRev_len : wRev.length ≤ entries.length * (2 * B + 3) := by
    have h := encHist_length_le (entries := entries.reverse) (B := B) (fun p hp => hB p (List.mem_reverse.mp hp))
    simpa [wRev] using h
  have ht1' : t1 ≤ entries.length * (22 * q.length + 40 * B + 80) + 1 := ht1
  have hsum_le : entries.length * (22 * q.length + 40 * B + 80) + 8 * (entries.length * (2 * B + 3)) ≤
      entries.length * (22 * q.length + 64 * B + 130) := by
    have h8 : 8 * (entries.length * (2 * B + 3)) = entries.length * (16 * B + 24) := by ring
    have hm := Nat.mul_le_mul_left entries.length (show (22 * q.length + 40 * B + 80) + (16 * B + 24) ≤
      22 * q.length + 64 * B + 130 by omega)
    rw [Nat.mul_add] at hm; omega
  dsimp only
  cases hlu : histLookup q entries with
  | some b =>
    let regsH := regs.set rHist wRev
    have hm2'' : ProgExec A (revMove rT1 rHist) r1a ((regsH.set rFound [true]).set rAns (if b then [true] else []))
        (4 * wRev.length + 1) [] := by
      have hEq : r2 = (regsH.set rFound [true]).set rAns (if b then [true] else []) := by
        cases b <;> simp [r2, regsH, res, hlu]
      rwa [hEq] at hm2'
    let r2' := (regsH.set rFound [true]).set rAns (if b then [true] else [])
    have hF2' : r2'.getD rFound [] = [true] := by
      dsimp only [r2']; rw [getD_set_ne' hAF, getD_set_self' (by simp [regsH, hltF])]
    let r3 := r2'.set rFound []
    have hA3' : r3.getD rAns [] = (if b then [true] else []) := by
      dsimp only [r3, r2']; rw [getD_set_ne' hAF.symm, getD_set_self' (by simp [regsH, hltA])]
    have hs3 : ProgExec A
        (.popBranch rFound
          (.popBranch rWit .skip
            (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist false) (.push rBranch false)))
            (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist true) (.push rBranch true))))
          (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true))
          (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true)))
        r2' (regsH.set rBranch [b]) 3 [] := by
      cases b
      · have hp : ProgExec A (.push rBranch false) r3 (regsH.set rBranch [false]) 1 [] := by
          have h := ProgExec.push (A := A) rBranch false r3
          have hBr3 : r3.getD rBranch [] = [] := by
            dsimp only [r3, r2', regsH]
            rw [getD_set_ne' hFBr, getD_set_ne' hABr, getD_set_ne' hFBr, getD_set_ne' hHBr, hBr]
          have hset : r3.set rBranch [false] = regsH.set rBranch [false] := by
            refine regs_eq_of_getD' (by simp [r3, r2', regsH]) fun i => ?_
            simp only [r3, r2', regsH, getD_set_ite, List.length_set]
            by_cases hiBr : i = rBranch
            · subst hiBr; simp only [hltBr, and_self, ↓reduceIte]
            · by_cases hiF : i = rFound
              · subst hiF; simp only [hltF, hFBr, hFH, and_self, false_and, ↓reduceIte, hF]
              · by_cases hiA : i = rAns
                · subst hiA; simp only [hltA, hABr, hAF, hAH, and_self, false_and, Bool.false_eq_true, ↓reduceIte, hA]
                · simp only [hiBr, hiF, hiA, false_and, ↓reduceIte]
          rw [hBr3, hset] at h; exact h
        exact ProgExec.popTrue hF2' (ProgExec.popEmpty (by simpa using hA3') hp)
      · let r4 := r3.set rAns []
        have hp : ProgExec A (.push rBranch true) r4 (regsH.set rBranch [true]) 1 [] := by
          have h := ProgExec.push (A := A) rBranch true r4
          have hBr4 : r4.getD rBranch [] = [] := by
            dsimp only [r4, r3, r2', regsH]
            rw [getD_set_ne' hABr, getD_set_ne' hFBr, getD_set_ne' hABr, getD_set_ne' hFBr, getD_set_ne' hHBr, hBr]
          have hset : r4.set rBranch [true] = regsH.set rBranch [true] := by
            refine regs_eq_of_getD' (by simp [r4, r3, r2', regsH]) fun i => ?_
            simp only [r4, r3, r2', regsH, getD_set_ite, List.length_set]
            by_cases hiBr : i = rBranch
            · subst hiBr; simp only [hltBr, and_self, ↓reduceIte]
            · by_cases hiA : i = rAns
              · subst hiA; simp only [hltA, hABr, hAH, and_self, false_and, ↓reduceIte, hA]
              · by_cases hiF : i = rFound
                · subst hiF; simp only [hltF, hFBr, hAF.symm, hFH, and_self, false_and, ↓reduceIte, hF]
                · simp only [hiBr, hiA, hiF, false_and, ↓reduceIte]
          rw [hBr4, hset] at h; exact h
        exact ProgExec.popTrue hF2' (ProgExec.popTrue (by simpa using hA3') hp)
    refine ⟨t1 + ((4 * wRev.length + 1) + ((4 * wRev.length + 1) + 3)), ?_,
      ProgExec.seq hs1' (ProgExec.seq hm1' (ProgExec.seq hm2'' hs3))⟩
    rw [Nat.add_mul, Nat.one_mul]; omega
  | none =>
    let regsH := regs.set rHist wRev
    have hr2_simp : r2 = regsH := by
      refine regs_eq_of_getD' (by simp [r2, regsH]) fun i => ?_
      simp only [r2, regsH, res, hlu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        getD_set_ite, List.length_set]
      by_cases hiA : i = rAns
      · subst hiA; simp only [hltA, hAH, and_self, false_and, ↓reduceIte, hA]
      · by_cases hiF : i = rFound
        · subst hiF; simp only [hltF, hAF.symm, hFH, and_self, false_and, ↓reduceIte, hF]
        · simp only [hiA, hiF, false_and, ↓reduceIte]
    rw [hr2_simp] at hm2'
    have hFH' : regsH.getD rFound [] = [] := by dsimp only [regsH]; rw [getD_set_ne' hFH.symm, hF]
    have hWH' : regsH.getD rWit [] = regs.getD rWit [] := by dsimp only [regsH]; rw [getD_set_ne' hWH.symm]
    cases hW : regs.getD rWit [] with
    | nil =>
      rw [hW] at hWH'
      have hs3 : ProgExec A
          (.popBranch rFound
            (.popBranch rWit .skip
              (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist false) (.push rBranch false)))
              (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist true) (.push rBranch true))))
            (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true))
            (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true)))
          regsH regsH 3 [] :=
        ProgExec.popEmpty hFH' (ProgExec.popEmpty hWH' (ProgExec.skip regsH))
      refine ⟨t1 + ((4 * wRev.length + 1) + ((4 * wRev.length + 1) + 3)), ?_,
        ProgExec.seq hs1' (ProgExec.seq hm1' (ProgExec.seq hm2' hs3))⟩
      rw [Nat.add_mul, Nat.one_mul]; omega
    | cons b restW =>
      rw [hW] at hWH'
      let r3 := regsH.set rWit restW
      have hQ3 : r3.getD rQ [] = q := by dsimp only [r3, regsH]; rw [getD_set_ne' hWQ, getD_set_ne' hQH.symm]
      have hH3 : r3.getD rHist [] = wRev := by dsimp only [r3, regsH]; rw [getD_set_ne' hWH, getD_set_self' hltH]
      have h13 : r3.getD rT1 [] = [] := by dsimp only [r3, regsH]; rw [getD_set_ne' hW1, getD_set_ne' hH1, h1]
      have henc := encWordProg_exec A rQ rHist rT1 hQH hQ1 hH1 r3
        (by simp [r3, regsH, hltQ]) (by simp [r3, regsH, hltH]) (by simp [r3, regsH, hlt1]) h13
      rw [hQ3, hH3] at henc
      let r4 := r3.set rHist (encWord q ++ wRev)
      let r5 := r4.set rHist (encHist ((q, b) :: entries.reverse))
      have hpH : ProgExec A (.push rHist b) r4 r5 1 [] := by
        have h := ProgExec.push (A := A) rHist b r4; rwa [getD_set_self' (by simp [r3, regsH, hltH])] at h
      have hBr5 : r5.getD rBranch [] = [] := by
        dsimp only [r5, r4, r3, regsH]; rw [getD_set_ne' hHBr, getD_set_ne' hHBr, getD_set_ne' hWBr,
          getD_set_ne' hHBr, hBr]
      let r6 := r5.set rBranch [b]
      have hpBr : ProgExec A (.push rBranch b) r5 r6 1 [] := by
        have h := ProgExec.push (A := A) rBranch b r5; rwa [hBr5] at h
      have hr6_eq : r6 = ((regs.set rWit restW).set rHist (encHist ((q, b) :: entries.reverse))).set rBranch [b] := by
        refine regs_eq_of_getD' (by simp [r6, r5, r4, r3, regsH]) fun i => ?_
        simp only [r6, r5, r4, r3, regsH, getD_set_ite, List.length_set]
        by_cases hiBr : i = rBranch
        · subst hiBr; simp only [hltBr, and_self, ↓reduceIte]
        · by_cases hiH : i = rHist
          · subst hiH; simp only [hltH, hHBr, and_self, false_and, ↓reduceIte]
          · simp only [hiBr, hiH, false_and, ↓reduceIte]
      rw [hr6_eq] at hpBr
      have hs3 : ProgExec A
          (.popBranch rFound
            (.popBranch rWit .skip
              (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist false) (.push rBranch false)))
              (.seq (encWordProg rQ rHist rT1) (.seq (.push rHist true) (.push rBranch true))))
            (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true))
            (.popBranch rAns (.push rBranch false) (.push rBranch false) (.push rBranch true)))
          regsH (((regs.set rWit restW).set rHist (encHist ((q, b) :: entries.reverse))).set rBranch [b])
          (10 * q.length + 4 + (1 + 1) + 1 + 1) [] := by
        cases b
        · exact ProgExec.popEmpty hFH' (ProgExec.popFalse hWH' (ProgExec.seq henc (ProgExec.seq hpH hpBr)))
        · exact ProgExec.popEmpty hFH' (ProgExec.popTrue hWH' (ProgExec.seq henc (ProgExec.seq hpH hpBr)))
      refine ⟨t1 + ((4 * wRev.length + 1) + ((4 * wRev.length + 1) + (10 * q.length + 4 + (1 + 1) + 1 + 1))), ?_,
        ProgExec.seq hs1' (ProgExec.seq hm1' (ProgExec.seq hm2' hs3))⟩
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Map target instruction index `n` of `M` into `transcriptVerifier M c d`. -/
def verifTarget (bodyPC lenM rejectPC n : Nat) : Nat :=
  if n < lenM then bodyPC + 2 * n else rejectPC

/-- Preamble part 1 of `transcriptVerifier`: decode `encPair x w` from reg `0` into `1 := x`, `0 := w`. -/
def verifInit1 (M : OracleMachine) : Prog :=
  decWordProg 0 1 (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)

/-- Preamble part 2 of `transcriptVerifier`: compute unary clock `polyBound c d |x|` into `M.numRegs + 2`. -/
def verifInit2 (M : OracleMachine) (c d : Nat) : Prog :=
  polyUnaryProg c d 1 (M.numRegs + 2) (M.numRegs + 10) (M.numRegs + 11)
    (M.numRegs + 12) (M.numRegs + 13) (M.numRegs + 14)

/-- Build the 2-instruction-per-step clocked body of `transcriptVerifier M c d`.
    Register `0` holds remaining witness bits; `1 .. M.numRegs + 1` hold `M`'s registers `0 .. M.numRegs`. -/
def buildVerifBody (M : OracleMachine) (bodyPC rejectPC subBase : Nat) : Nat → List Instr → List Instr
  | _, [] => []
  | j, instr :: rest =>
    let rClk := M.numRegs + 2
    let tgt := verifTarget bodyPC M.code.length rejectPC
    let checkClk := Instr.popBranch rClk rejectPC (bodyPC + 2 * j + 1) (bodyPC + 2 * j + 1)
    let simInstr := match instr with
      | .halt b => .halt b
      | .jump n => .jump (tgt n)
      | .push r b n => if r ≤ M.numRegs then .push (r + 1) b (tgt n) else .jump (tgt n)
      | .popBranch r e f t =>
        if r ≤ M.numRegs then .popBranch (r + 1) (tgt e) (tgt f) (tgt t) else .jump (tgt e)
      | .query _ _ _ => .jump (subBase + j * (querySimLen + 1))
    checkClk :: simInstr :: buildVerifBody M bodyPC rejectPC subBase (j + 1) rest

/-- Build the fixed-stride query-simulation subroutine blocks of `transcriptVerifier M c d`. -/
def buildVerifSubs (M : OracleMachine) (bodyPC rejectPC subBase : Nat) : Nat → List Instr → List Instr
  | _, [] => []
  | j, instr :: rest =>
    let subPC := subBase + j * (querySimLen + 1)
    let tgt := verifTarget bodyPC M.code.length rejectPC
    let blk := match instr with
      | .query r f t =>
        let r' := if r ≤ M.numRegs then r + 1 else M.numRegs + 14
        compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
          (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
          (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) subPC (subPC + querySimLen) ++
          [Instr.popBranch (M.numRegs + 9) rejectPC (tgt f) (tgt t)]
      | _ => List.replicate (querySimLen + 1) (Instr.halt false)
    blk ++ buildVerifSubs M bodyPC rejectPC subBase (j + 1) rest

/-- Concrete query-free polynomial-time transcript verifier for `M` under time bound `polyBound c d`.
    On input `encPair x w`, simulates `M` for up to `polyBound c d |x|` steps, serving repeated
    oracle queries from a consistent history stack and fresh queries from witness bits `w`. -/
def transcriptVerifier (M : OracleMachine) (c d : Nat) : OracleMachine :=
  let init1Len := progCodeLen (verifInit1 M)
  let init2Len := progCodeLen (verifInit2 M c d)
  let bodyPC := init1Len + 1 + init2Len
  let rejectPC := bodyPC + 2 * M.code.length
  let subBase := rejectPC + 1
  { numRegs := M.numRegs + 14
    code :=
      compileProg (verifInit1 M) 0 init1Len ++
      [Instr.popBranch (M.numRegs + 10) rejectPC (init1Len + 1) (init1Len + 1)] ++
      compileProg (verifInit2 M c d) (init1Len + 1) bodyPC ++
      buildVerifBody M bodyPC rejectPC subBase 0 M.code ++
      [Instr.halt false] ++
      buildVerifSubs M bodyPC rejectPC subBase 0 M.code }

private theorem buildVerifBody_length (M : OracleMachine) (b r s : Nat) (j : Nat) (l : List Instr) :
    (buildVerifBody M b r s j l).length = 2 * l.length := by
  induction l generalizing j with
  | nil => rfl
  | cons _ tl ih => simp [buildVerifBody, ih]; omega

private theorem buildVerifBody_get (M : OracleMachine) (b r s : Nat) :
    ∀ (j : Nat) (l : List Instr) (k : Nat) (hk : k < l.length),
      (buildVerifBody M b r s j l)[2 * k]? =
        some (Instr.popBranch (M.numRegs + 2) r (b + 2 * (j + k) + 1) (b + 2 * (j + k) + 1)) ∧
      (buildVerifBody M b r s j l)[2 * k + 1]? = some (match l[k] with
        | .halt ans => .halt ans
        | .jump n => .jump (verifTarget b M.code.length r n)
        | .push reg bv n => if reg ≤ M.numRegs then .push (reg + 1) bv (verifTarget b M.code.length r n)
            else .jump (verifTarget b M.code.length r n)
        | .popBranch reg e f t => if reg ≤ M.numRegs then
            .popBranch (reg + 1) (verifTarget b M.code.length r e) (verifTarget b M.code.length r f)
              (verifTarget b M.code.length r t) else .jump (verifTarget b M.code.length r e)
        | .query _ _ _ => .jump (s + (j + k) * (querySimLen + 1))) := by
  intro j l
  induction l generalizing j with
  | nil => intro k hk; simp at hk
  | cons hd tl ih =>
    intro k hk
    cases k with
    | zero => simp [buildVerifBody]
    | succ m =>
      have hm : m < tl.length := by simpa using hk
      have hrec := ih (j + 1) m hm
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have h2 : j + (m + 1) = j + 1 + m := by omega
      simpa [buildVerifBody, h1, h2] using hrec

private theorem buildVerifSubs_block_len (M : OracleMachine) (b r s j : Nat) (instr : Instr) :
    (match instr with
      | .query reg f t =>
        let r' := if reg ≤ M.numRegs then reg + 1 else M.numRegs + 14
        compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
          (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
          (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) (s + j * (querySimLen + 1))
          (s + j * (querySimLen + 1) + querySimLen) ++
          [Instr.popBranch (M.numRegs + 9) r (verifTarget b M.code.length r f) (verifTarget b M.code.length r t)]
      | _ => List.replicate (querySimLen + 1) (Instr.halt false)).length = querySimLen + 1 := by
  cases instr <;> simp [compileProg_length, progCodeLen_querySim]

private theorem buildVerifSubs_get (M : OracleMachine) (b r s : Nat) :
    ∀ (j : Nat) (l : List Instr) (k : Nat) (hk : k < l.length) (i : Nat) (hi : i < querySimLen + 1),
      (buildVerifSubs M b r s j l)[k * (querySimLen + 1) + i]? =
        (match l[k] with
          | .query reg f t =>
            let r' := if reg ≤ M.numRegs then reg + 1 else M.numRegs + 14
            compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
              (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
              (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) (s + (j + k) * (querySimLen + 1))
              (s + (j + k) * (querySimLen + 1) + querySimLen) ++
              [Instr.popBranch (M.numRegs + 9) r (verifTarget b M.code.length r f) (verifTarget b M.code.length r t)]
          | _ => List.replicate (querySimLen + 1) (Instr.halt false))[i]? := by
  intro j l
  induction l generalizing j with
  | nil => intro k hk; simp at hk
  | cons hd tl ih =>
    intro k hk i hi
    cases k with
    | zero =>
      simp only [buildVerifSubs, Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [buildVerifSubs_block_len]; exact hi)]
    | succ m =>
      have hm : m < tl.length := by simpa using hk
      have hbl := buildVerifSubs_block_len M b r s j hd
      simp only [buildVerifSubs, List.getElem_cons_succ]
      rw [List.getElem?_append_right (by rw [hbl, Nat.add_mul, Nat.one_mul]; omega)]
      have hidx : (m + 1) * (querySimLen + 1) + i -
          (match hd with
            | .query reg f t =>
              let r' := if reg ≤ M.numRegs then reg + 1 else M.numRegs + 14
              compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
                (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
                (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) (s + j * (querySimLen + 1))
                (s + j * (querySimLen + 1) + querySimLen) ++
                [Instr.popBranch (M.numRegs + 9) r (verifTarget b M.code.length r f)
                  (verifTarget b M.code.length r t)]
            | _ => List.replicate (querySimLen + 1) (Instr.halt false)).length = m * (querySimLen + 1) + i := by
        rw [hbl, Nat.add_mul, Nat.one_mul]; omega
      rw [hidx]
      have hj : j + (m + 1) = j + 1 + m := by omega
      simpa [hj] using ih (j + 1) m hm i hi

private theorem buildVerifBody_queryFree (M : OracleMachine) (b r s j : Nat) (l : List Instr) :
    ∀ instr ∈ buildVerifBody M b r s j l, match instr with | .query _ _ _ => False | _ => True := by
  induction l generalizing j with
  | nil => simp [buildVerifBody]
  | cons hd tl ih =>
    intro instr hmem
    simp only [buildVerifBody, List.mem_cons] at hmem
    rcases hmem with rfl | rfl | htl
    · trivial
    · cases hd with
      | push r _ _ => by_cases h : r ≤ M.numRegs <;> simp [h]
      | popBranch r _ _ _ => by_cases h : r ≤ M.numRegs <;> simp [h]
      | _ => trivial
    · exact ih (j + 1) instr htl

private theorem buildVerifSubs_queryFree (M : OracleMachine) (b r s j : Nat) (l : List Instr) :
    ∀ instr ∈ buildVerifSubs M b r s j l, match instr with | .query _ _ _ => False | _ => True := by
  induction l generalizing j with
  | nil => simp [buildVerifSubs]
  | cons hd tl ih =>
    intro instr hmem
    simp only [buildVerifSubs, List.mem_append] at hmem
    rcases hmem with hblk | htl
    · cases hd with
      | query reg f t =>
        simp only [List.mem_append, List.mem_singleton] at hblk
        rcases hblk with hc | rfl
        · exact compileProg_queryFree (querySimProg_queryFree ..) _ _ instr hc
        · trivial
      | halt _ | jump _ | push _ _ _ | popBranch _ _ _ _ =>
        have heq := (List.mem_replicate.mp hblk).2; subst heq; trivial
    · exact ih (j + 1) instr htl

/-- `transcriptVerifier M c d` never executes any `.query` instruction. -/
theorem transcriptVerifier_queryFree (M : OracleMachine) (c d : Nat) :
    QueryFree (transcriptVerifier M c d) := by
  intro instr hmem
  unfold transcriptVerifier at hmem
  simp only [List.mem_append, List.mem_singleton] at hmem
  rcases hmem with (((((h1 | rfl) | h2) | h3) | rfl) | h4)
  · exact compileProg_queryFree (decWordProg_queryFree ..) _ _ instr h1
  · trivial
  · exact compileProg_queryFree (polyUnaryProg_queryFree ..) _ _ instr h2
  · exact buildVerifBody_queryFree M _ _ _ 0 M.code instr h3
  · trivial
  · exact buildVerifSubs_queryFree M _ _ _ 0 M.code instr h4

/-- Register-state invariant for `transcriptVerifier M c d` between simulated instructions of `M`. -/
private def VerifInv (M : OracleMachine) (mRegs vRegs : List Word) (entries : Trace) : Prop :=
  mRegs.length = M.numRegs + 1 ∧
  vRegs.length = M.numRegs + 15 ∧
  (∀ r ≤ M.numRegs, vRegs.getD (r + 1) [] = mRegs.getD r []) ∧
  vRegs.getD (M.numRegs + 3) [] = encHist entries ∧
  (∀ k, 4 ≤ k → k ≤ 14 → vRegs.getD (M.numRegs + k) [] = [])

private theorem verifInv_set_m {M : OracleMachine} {mRegs vRegs : List Word} {entries : Trace}
    (h : VerifInv M mRegs vRegs entries) {r : Nat} (hr : r ≤ M.numRegs) (w : Word) :
    VerifInv M (mRegs.set r w) (vRegs.set (r + 1) w) entries := by
  refine ⟨by simp [h.1], by simp [h.2.1], fun i hi => ?_,
    by rw [getD_set_ne' (by omega), h.2.2.2.1],
    fun k hk1 hk2 => by rw [getD_set_ne' (by omega)]; exact h.2.2.2.2 k hk1 hk2⟩
  by_cases hir : i = r
  · subst hir; rw [getD_set_self' (by have := h.2.1; omega), getD_set_self' (by have := h.1; omega)]
  · rw [getD_set_ne' (by omega), getD_set_ne' (Ne.symm hir)]; exact h.2.2.1 i hi

private theorem verifInv_set_clk {M : OracleMachine} {mRegs vRegs : List Word} {entries : Trace}
    (h : VerifInv M mRegs vRegs entries) (w : Word) :
    VerifInv M mRegs (vRegs.set (M.numRegs + 2) w) entries :=
  ⟨h.1, by simp [h.2.1], fun i hi => by rw [getD_set_ne' (by omega)]; exact h.2.2.1 i hi,
    by rw [getD_set_ne' (by omega), h.2.2.2.1],
    fun k hk1 hk2 => by rw [getD_set_ne' (by omega)]; exact h.2.2.2.2 k hk1 hk2⟩

/-- Extract the sequence of first-appearance oracle answers from a chronological query trace. -/
def firstAnswers (seen : List Word) : Trace → Word
  | [] => []
  | (q, b) :: rest => if q ∈ seen then firstAnswers seen rest else b :: firstAnswers (q :: seen) rest

/-- `firstAnswers` has length at most the trace length. -/
theorem firstAnswers_length_le (seen : List Word) (tr : Trace) :
    (firstAnswers seen tr).length ≤ tr.length := by
  induction tr generalizing seen with
  | nil => simp [firstAnswers]
  | cons hd tl ih =>
    rcases hd with ⟨q, b⟩
    simp only [firstAnswers, List.length_cons]
    split
    · exact Nat.le_trans (ih seen) (Nat.le_succ _)
    · simp only [List.length_cons]; exact Nat.succ_le_succ (ih (q :: seen))

private theorem runFrom_trace_prefix (M : OracleMachine) (A : Word → Bool) :
    ∀ (t : Nat) (pc : Nat) (regs : List Word) (tr1 tr2 : Trace),
      runFrom M A t ⟨pc, regs, tr1 ++ tr2⟩ =
        (runFrom M A t ⟨pc, regs, tr1⟩).map (fun p => (p.1, tr2.reverse ++ p.2)) := by
  intro t
  induction t with
  | zero => intro _ _ _ _; rfl
  | succ k ih =>
    intro pc regs tr1 tr2
    simp only [runFrom, stepConfig]
    cases M.code[pc]? with
    | none => simp [List.reverse_append]
    | some instr =>
      cases instr with
      | halt _ => simp [List.reverse_append]
      | jump n => exact ih n regs tr1 tr2
      | push r b n => exact ih n (regs.set r (b :: regs.getD r [])) tr1 tr2
      | popBranch r e f t =>
        dsimp only
        cases regs.getD r [] with
        | nil => exact ih e regs tr1 tr2
        | cons bv rest =>
          cases bv
          · exact ih f (regs.set r rest) tr1 tr2
          · exact ih t (regs.set r rest) tr1 tr2
      | query r f t =>
        exact ih (if A (regs.getD r []) then t else f) regs ((regs.getD r [], A (regs.getD r [])) :: tr1) tr2

private theorem runFrom_query_tail {M : OracleMachine} {A : Word → Bool} {k next : Nat}
    {regs : List Word} {q : Word} {b ans : Bool} {tr : Trace}
    (h : runFrom M A k ⟨next, regs, [(q, b)]⟩ = some (ans, tr)) :
    ∃ trTail, tr = (q, b) :: trTail ∧ runFrom M A k ⟨next, regs, []⟩ = some (ans, trTail) := by
  have hpref := runFrom_trace_prefix M A k next regs [] [(q, b)]
  simp only [List.nil_append] at hpref
  rw [hpref] at h
  cases h0 : runFrom M A k ⟨next, regs, []⟩ with
  | none => rw [h0] at h; simp at h
  | some p =>
    rw [h0] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    rcases p with ⟨a', td'⟩
    have ha : a' = ans := h.1; subst ha
    exact ⟨td', by simpa using h.2.symm, rfl⟩

private theorem mem_le_list_sum {x : Nat} {l : List Nat} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons a tl ih =>
    rcases List.mem_cons.mp hx with rfl | htl
    · simp
    · have := ih htl; simp; omega

private theorem transcriptVerifier_slices (M : OracleMachine) (c d : Nat) :
    let V := transcriptVerifier M c d
    let init1Len := progCodeLen (verifInit1 M)
    let init2Len := progCodeLen (verifInit2 M c d)
    let bodyPC := init1Len + 1 + init2Len
    let rejectPC := bodyPC + 2 * M.code.length
    let subBase := rejectPC + 1
    CodeSlice V 0 (compileProg (verifInit1 M) 0 init1Len) ∧
    V.code[init1Len]? = some (Instr.popBranch (M.numRegs + 10) rejectPC (init1Len + 1) (init1Len + 1)) ∧
    CodeSlice V (init1Len + 1) (compileProg (verifInit2 M c d) (init1Len + 1) bodyPC) ∧
    V.code[rejectPC]? = some (Instr.halt false) ∧
    (∀ j (hj : j < M.code.length),
      V.code[bodyPC + 2 * j]? = some (Instr.popBranch (M.numRegs + 2) rejectPC
        (bodyPC + 2 * j + 1) (bodyPC + 2 * j + 1)) ∧
      V.code[bodyPC + 2 * j + 1]? = some (match M.code[j] with
        | .halt ans => .halt ans
        | .jump n => .jump (verifTarget bodyPC M.code.length rejectPC n)
        | .push reg bv n => if reg ≤ M.numRegs then .push (reg + 1) bv (verifTarget bodyPC M.code.length rejectPC n)
            else .jump (verifTarget bodyPC M.code.length rejectPC n)
        | .popBranch reg e f t => if reg ≤ M.numRegs then
            .popBranch (reg + 1) (verifTarget bodyPC M.code.length rejectPC e)
              (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t)
            else .jump (verifTarget bodyPC M.code.length rejectPC e)
        | .query _ _ _ => .jump (subBase + j * (querySimLen + 1)))) ∧
    (∀ j (hj : j < M.code.length) reg f t, M.code[j] = .query reg f t →
      let subPC := subBase + j * (querySimLen + 1)
      let r' := if reg ≤ M.numRegs then reg + 1 else M.numRegs + 14
      CodeSlice V subPC (compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
        (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
        (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) subPC (subPC + querySimLen)) ∧
      V.code[subPC + querySimLen]? = some (Instr.popBranch (M.numRegs + 9) rejectPC
        (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t))) := by
  intro V init1Len init2Len bodyPC rejectPC subBase
  have hs : CodeSlice V 0 (compileProg (verifInit1 M) 0 init1Len ++
      [Instr.popBranch (M.numRegs + 10) rejectPC (init1Len + 1) (init1Len + 1)] ++
      compileProg (verifInit2 M c d) (init1Len + 1) bodyPC ++
      buildVerifBody M bodyPC rejectPC subBase 0 M.code ++
      [Instr.halt false] ++
      buildVerifSubs M bodyPC rejectPC subBase 0 M.code) := codeSlice_self V
  have h1 : CodeSlice V 0 (compileProg (verifInit1 M) 0 init1Len) := hs.left.left.left.left.left
  have hbr : CodeSlice V init1Len [Instr.popBranch (M.numRegs + 10) rejectPC (init1Len + 1) (init1Len + 1)] := by
    have h := hs.left.left.left.left.right
    rwa [Nat.zero_add, compileProg_length] at h
  have h2 : CodeSlice V (init1Len + 1) (compileProg (verifInit2 M c d) (init1Len + 1) bodyPC) := by
    have h := hs.left.left.left.right
    rwa [Nat.zero_add, List.length_append, compileProg_length, List.length_singleton] at h
  have h3 : CodeSlice V bodyPC (buildVerifBody M bodyPC rejectPC subBase 0 M.code) := by
    have h := hs.left.left.right
    rwa [Nat.zero_add, List.length_append, List.length_append, compileProg_length, compileProg_length,
      List.length_singleton] at h
  have h4 : CodeSlice V rejectPC [Instr.halt false] := by
    have h := hs.left.right
    rwa [Nat.zero_add, List.length_append, List.length_append, List.length_append,
      compileProg_length, compileProg_length, List.length_singleton, buildVerifBody_length] at h
  have h5 : CodeSlice V subBase (buildVerifSubs M bodyPC rejectPC subBase 0 M.code) := by
    have h := hs.right
    rwa [Nat.zero_add, List.length_append, List.length_append, List.length_append, List.length_append,
      compileProg_length, compileProg_length, List.length_singleton, List.length_singleton,
      buildVerifBody_length] at h
  refine ⟨h1, hbr.head, h2, h4.head, fun j hj => ?_, fun j hj reg f t hq => ?_⟩
  · have ⟨hg0, hg1⟩ := buildVerifBody_get M bodyPC rejectPC subBase 0 M.code j hj
    simp only [Nat.zero_add] at hg0 hg1
    have hlen : (buildVerifBody M bodyPC rejectPC subBase 0 M.code).length = 2 * M.code.length :=
      buildVerifBody_length ..
    have he0 := h3 (2 * j) (by omega); have he1 := h3 (2 * j + 1) (by omega)
    rw [List.getElem?_eq_getElem (by omega)] at hg0 hg1
    injection hg0 with hg0'; injection hg1 with hg1'
    exact ⟨by rw [he0, hg0'], by simpa [Nat.add_assoc] using (by rw [he1, hg1'] : _)⟩
  · intro subPC r'
    have hsub := buildVerifSubs_get M bodyPC rejectPC subBase 0 M.code j hj
    have hlenS : ∀ i < querySimLen + 1, j * (querySimLen + 1) + i <
        (buildVerifSubs M bodyPC rejectPC subBase 0 M.code).length := by
      intro i hi
      by_contra hge
      have hn := List.getElem?_eq_none (Nat.le_of_not_lt hge)
      have hs0 := hsub i hi; simp only [Nat.zero_add] at hs0
      rw [hs0, hq] at hn
      have hi' : i < (compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
          (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
          (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) subPC (subPC + querySimLen) ++
          [Instr.popBranch (M.numRegs + 9) rejectPC
            (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t)]).length := by
        simp [compileProg_length, progCodeLen_querySim]; exact hi
      rw [List.getElem?_eq_getElem hi'] at hn; cases hn
    constructor
    · intro i hi
      have hi1 : i < querySimLen + 1 := by simp [compileProg_length, progCodeLen_querySim] at hi; omega
      have he := h5 (j * (querySimLen + 1) + i) (hlenS i hi1)
      have hidx : subBase + (j * (querySimLen + 1) + i) = subPC + i := by dsimp only [subPC]; omega
      rw [hidx] at he
      have hs' := hsub i hi1; simp only [Nat.zero_add] at hs'; rw [hq] at hs'
      rw [List.getElem?_eq_getElem (hlenS i hi1)] at hs'
      rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hs'
      injection hs' with hs''; simpa [subPC, r'] using (by rw [he, hs''] : _)
    · have hi1 : querySimLen < querySimLen + 1 := by omega
      have he := h5 (j * (querySimLen + 1) + querySimLen) (hlenS querySimLen hi1)
      have hidx : subBase + (j * (querySimLen + 1) + querySimLen) = subPC + querySimLen := by
        dsimp only [subPC]; omega
      rw [hidx] at he
      have hs' := hsub querySimLen hi1; simp only [Nat.zero_add] at hs'; rw [hq] at hs'
      rw [List.getElem?_eq_getElem (hlenS querySimLen hi1)] at hs'
      rw [List.getElem?_append_right (by simp [compileProg_length, progCodeLen_querySim])] at hs'
      simp only [compileProg_length, progCodeLen_querySim, Nat.sub_self, List.getElem?_cons_zero] at hs'
      injection hs' with hs''; rw [he, hs'']

private theorem verif_nodup (M : OracleMachine) (r' : Nat)
    (hr' : (1 ≤ r' ∧ r' ≤ M.numRegs + 1) ∨ r' = M.numRegs + 14) :
    [r', 0, M.numRegs + 3, M.numRegs + 4, M.numRegs + 5, M.numRegs + 6,
      M.numRegs + 7, M.numRegs + 8, M.numRegs + 9, M.numRegs + 10, M.numRegs + 11, M.numRegs + 12].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true]
  repeat (first | constructor | omega | decide)

private theorem set_clear_eq {l : List Word} {r : Nat} {w : Word}
    (hr : r < l.length) (h0 : l.getD r [] = []) : (l.set r w).set r [] = l := by
  refine regs_eq_of_getD' (by simp) fun i => ?_
  by_cases hi : i = r
  · subst hi; rw [getD_set_self' (by simp [hr]), h0]
  · rw [getD_set_ne' (Ne.symm hi), getD_set_ne' (Ne.symm hi)]

private theorem getD_length_le_totalBits' (regs : List Word) (r : Nat) :
    (regs.getD r []).length ≤ totalBits regs := by
  induction regs generalizing r with
  | nil => simp [totalBits]
  | cons w rest ih =>
    cases r with
    | zero => simp [totalBits]
    | succ k => have := ih k; simp only [List.getD_cons_succ, totalBits, List.map_cons, List.sum_cons] at *; omega

private theorem totalBits_set_push' (regs : List Word) (r : Nat) (b : Bool) :
    totalBits (regs.set r (b :: regs.getD r [])) ≤ totalBits regs + 1 := by
  induction regs generalizing r with
  | nil => simp [totalBits]
  | cons w rest ih =>
    cases r with
    | zero => simp [totalBits]; omega
    | succ k => have := ih k; simp only [List.set_cons_succ, List.getD_cons_succ, totalBits, List.map_cons,
      List.sum_cons] at *; omega

private theorem totalBits_set_pop' (regs : List Word) (r : Nat) {b : Bool} {tl : Word}
    (h : regs.getD r [] = b :: tl) : totalBits (regs.set r tl) ≤ totalBits regs := by
  induction regs generalizing r with
  | nil => simp at h
  | cons w rest ih =>
    cases r with
    | zero => simp only [List.getD_cons_zero] at h; subst h; simp [totalBits]
    | succ k =>
      simp only [List.getD_cons_succ] at h
      have := ih k h; simp only [List.set_cons_succ, totalBits, List.map_cons, List.sum_cons] at *; omega

private theorem totalBits_initConfig' (M : OracleMachine) (x : Word) :
    totalBits (initConfig M x).regs = x.length := by
  simp [initConfig, totalBits]

private theorem verif_bud_simple (E k B B' : Nat) (hB' : B' ≤ B + 1) :
    2 + ((k + 1) * ((E + k + 1) * (86 * (B' + k) + 130) + 30) + 2) ≤
      (k + 1 + 1) * ((E + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30) + 2 := by
  have h1 : (E + k + 1) * (86 * (B' + k) + 130) + 30 ≤
      (E + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30 := by
    have hm := Nat.mul_le_mul (show E + k + 1 ≤ E + (k + 1) + 1 by omega)
      (show 86 * (B' + k) + 130 ≤ 86 * (B + (k + 1)) + 130 by omega)
    linarith
  have h2 := Nat.mul_le_mul_left (k + 1) h1
  have hpos : 30 ≤ (E + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30 := Nat.le_add_left _ _
  rw [Nat.add_mul (k + 1) 1, Nat.one_mul]; linarith

private theorem verif_bud_q (E k B qLen tQ extra : Nat) (hqB : qLen ≤ B) (hex : extra ≤ 1)
    (htQ : tQ ≤ (E + 1) * (22 * qLen + 64 * B + 130) + 20) :
    (2 + tQ + 1) + ((k + 1) * ((E + extra + k + 1) * (86 * (B + k) + 130) + 30) + 2) ≤
      (k + 1 + 1) * ((E + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30) + 2 := by
  set sc := (E + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30
  have h1 : 2 + tQ + 1 ≤ sc := by
    dsimp only [sc]
    have hm := Nat.mul_le_mul (show E + 1 ≤ E + (k + 1) + 1 by omega)
      (show 22 * qLen + 64 * B + 130 ≤ 86 * (B + (k + 1)) + 130 by omega)
    linarith
  have h2 : (E + extra + k + 1) * (86 * (B + k) + 130) + 30 ≤ sc := by
    dsimp only [sc]
    have hm := Nat.mul_le_mul (show E + extra + k + 1 ≤ E + (k + 1) + 1 by omega)
      (show 86 * (B + k) + 130 ≤ 86 * (B + (k + 1)) + 130 by omega)
    linarith
  have h3 := Nat.mul_le_mul_left (k + 1) h2
  rw [Nat.add_mul (k + 1) 1, Nat.one_mul]; linarith

private theorem transcriptVerifier_body_halts_sound (M V : OracleMachine) (bodyPC rejectPC : Nat)
    (hrej : V.code[rejectPC]? = some (Instr.halt false))
    (hbody : ∀ j (hj : j < M.code.length),
      V.code[bodyPC + 2 * j]? = some (Instr.popBranch (M.numRegs + 2) rejectPC
        (bodyPC + 2 * j + 1) (bodyPC + 2 * j + 1)) ∧
      V.code[bodyPC + 2 * j + 1]? = some (match M.code[j] with
        | .halt ans => .halt ans
        | .jump n => .jump (verifTarget bodyPC M.code.length rejectPC n)
        | .push reg bv n => if reg ≤ M.numRegs then .push (reg + 1) bv (verifTarget bodyPC M.code.length rejectPC n)
            else .jump (verifTarget bodyPC M.code.length rejectPC n)
        | .popBranch reg e f t => if reg ≤ M.numRegs then
            .popBranch (reg + 1) (verifTarget bodyPC M.code.length rejectPC e)
              (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t)
            else .jump (verifTarget bodyPC M.code.length rejectPC e)
        | .query _ _ _ => .jump ((rejectPC + 1) + j * (querySimLen + 1))))
    (hsubs : ∀ j (hj : j < M.code.length) reg f t, M.code[j] = .query reg f t →
      let subPC := (rejectPC + 1) + j * (querySimLen + 1)
      let r' := if reg ≤ M.numRegs then reg + 1 else M.numRegs + 14
      CodeSlice V subPC (compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
        (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
        (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) subPC (subPC + querySimLen)) ∧
      V.code[subPC + querySimLen]? = some (Instr.popBranch (M.numRegs + 9) rejectPC
        (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t))) :
    ∀ (m : Nat) (pcM : Nat) (mRegs vRegs : List Word) (entries : Trace) (B : Nat),
      VerifInv M mRegs vRegs entries →
      (vRegs.getD (M.numRegs + 2) []).length = m →
      TraceConsistent entries →
      totalBits mRegs ≤ B →
      (∀ p ∈ entries, p.1.length ≤ B) →
      ∃ ans,
        runFrom V (fun _ => false)
          ((m + 1) * ((entries.length + m + 1) * (86 * (B + m) + 130) + 30) + 2)
          ⟨verifTarget bodyPC M.code.length rejectPC pcM, vRegs, []⟩ = some (ans, []) ∧
        (ans = true → ∃ entriesFinal trM,
          TraceConsistent entriesFinal ∧
          (∀ p ∈ entries, p ∈ entriesFinal) ∧
          runFrom M (extendTrace entriesFinal) (m + 1) ⟨pcM, mRegs, []⟩ = some (true, trM)) := by
  intro m
  induction m with
  | zero =>
    intro pcM mRegs vRegs entries B hinv hclk _ _ _
    have hclkNil : vRegs.getD (M.numRegs + 2) [] = [] := List.eq_nil_of_length_eq_zero hclk
    refine ⟨false, ?_, by simp⟩
    by_cases hpc : pcM < M.code.length
    · rw [show verifTarget bodyPC M.code.length rejectPC pcM = bodyPC + 2 * pcM by simp [verifTarget, hpc]]
      have ⟨hp0, _⟩ := hbody pcM hpc
      have hs : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM, vRegs, []⟩ = .running ⟨rejectPC, vRegs, []⟩ := by
        unfold stepConfig; rw [hp0]; dsimp only; rw [hclkNil]
      refine runFrom_mono V (fun _ => false) (by omega : 2 ≤ _) ?_
      change runFrom V (fun _ => false) 2 ⟨bodyPC + 2 * pcM, vRegs, []⟩ = some (false, [])
      simp only [runFrom, hs]; simp [stepConfig, hrej]
    · rw [show verifTarget bodyPC M.code.length rejectPC pcM = rejectPC by simp [verifTarget, hpc]]
      exact runFrom_mono V (fun _ => false) (by omega : 1 ≤ _) (by simp [runFrom, stepConfig, hrej])
  | succ k ih =>
    intro pcM mRegs vRegs entries B hinv hclk hcons hB hEB
    by_cases hpc : pcM < M.code.length
    · rw [show verifTarget bodyPC M.code.length rejectPC pcM = bodyPC + 2 * pcM by simp [verifTarget, hpc]]
      cases hclkW : vRegs.getD (M.numRegs + 2) [] with
      | nil => rw [hclkW] at hclk; simp at hclk
      | cons bClk restClk =>
        rw [hclkW, List.length_cons] at hclk
        have ⟨hp0, hp1⟩ := hbody pcM hpc
        let vRegs1 := vRegs.set (M.numRegs + 2) restClk
        have hstep0 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM, vRegs, []⟩ =
            .running ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ := by
          cases bClk <;> (unfold stepConfig; rw [hp0]; dsimp only; rw [hclkW])
        have hinv1 := verifInv_set_clk hinv restClk
        have hlen1 : vRegs1.length = M.numRegs + 15 := hinv1.2.1
        have hclk1 : (vRegs1.getD (M.numRegs + 2) []).length = k := by
          dsimp only [vRegs1]; rw [getD_set_self' (by have := hinv.2.1; omega)]; omega
        have hbud_simple : ∀ B', B' ≤ B + 1 →
            2 + ((k + 1) * ((entries.length + k + 1) * (86 * (B' + k) + 130) + 30) + 2) ≤
              (k + 1 + 1) * ((entries.length + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30) + 2 :=
          fun B' hB' => verif_bud_simple entries.length k B B' hB'
        cases hinstr : M.code[pcM] with
        | halt ans =>
          refine ⟨ans, ?_, fun hans => ?_⟩
          · refine runFrom_mono V (fun _ => false) (by omega : 2 ≤ _) ?_
            change runFrom V (fun _ => false) 2 ⟨bodyPC + 2 * pcM, vRegs, []⟩ = some (ans, [])
            simp only [runFrom, hstep0]; simp [stepConfig, hp1, hinstr]
          · subst hans
            exact ⟨entries, [], hcons, fun _ h => h, by simp [runFrom, stepConfig, List.getElem?_eq_getElem hpc,
              hinstr]⟩
        | jump n =>
          have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
              .running ⟨verifTarget bodyPC M.code.length rejectPC n, vRegs1, []⟩ := by
            simp [stepConfig, hp1, hinstr]
          obtain ⟨ans, hrec, hsound⟩ := ih n mRegs vRegs1 entries B hinv1 hclk1 hcons hB hEB
          refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_simple B (by omega))
            (by rw [Nat.add_comm 2]; simp only [runFrom, hstep0, hstep1]; exact hrec), fun hans => ?_⟩
          obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
          exact ⟨ef, trM, hcef, hsub, by
            simp [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]; exact hrunM⟩
        | push r bv n =>
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : vRegs1.getD (r + 1) [] = mRegs.getD r [] := hinv1.2.2.1 r hrm
            let mRegs2 := mRegs.set r (bv :: mRegs.getD r [])
            let vRegs2 := vRegs1.set (r + 1) (bv :: mRegs.getD r [])
            have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC n, vRegs2, []⟩ := by
              unfold stepConfig; rw [hp1, hinstr]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
            have hinv2 := verifInv_set_m hinv1 hrm (bv :: mRegs.getD r [])
            have hclk2 : (vRegs2.getD (M.numRegs + 2) []).length = k := by
              dsimp only [vRegs2]; rw [getD_set_ne' (by omega), hclk1]
            obtain ⟨ans, hrec, hsound⟩ := ih n mRegs2 vRegs2 entries (B + 1) hinv2 hclk2 hcons
              (Nat.le_trans (totalBits_set_push' mRegs r bv) (by omega))
              (fun p hp => Nat.le_trans (hEB p hp) (Nat.le_succ B))
            refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_simple (B + 1) (le_refl _))
              (by rw [Nat.add_comm 2]; simp only [runFrom, hstep0, hstep1]; exact hrec), fun hans => ?_⟩
            obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
            exact ⟨ef, trM, hcef, hsub, by
              simp [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]; exact hrunM⟩
          · have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC n, vRegs1, []⟩ := by
              simp [stepConfig, hp1, hinstr, hrm]
            obtain ⟨ans, hrec, hsound⟩ := ih n mRegs vRegs1 entries B hinv1 hclk1 hcons hB hEB
            refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_simple B (by omega))
              (by rw [Nat.add_comm 2]; simp only [runFrom, hstep0, hstep1]; exact hrec), fun hans => ?_⟩
            obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
            refine ⟨ef, trM, hcef, hsub, ?_⟩
            simp [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]
            rw [List.set_eq_of_length_le (by have := hinv.1; omega)]; exact hrunM
        | popBranch r e f t =>
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : vRegs1.getD (r + 1) [] = mRegs.getD r [] := hinv1.2.2.1 r hrm
            cases hrg : mRegs.getD r [] with
            | nil =>
              rw [hrg] at hget_eq
              have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                  .running ⟨verifTarget bodyPC M.code.length rejectPC e, vRegs1, []⟩ := by
                unfold stepConfig; rw [hp1, hinstr]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
              obtain ⟨ans, hrec, hsound⟩ := ih e mRegs vRegs1 entries B hinv1 hclk1 hcons hB hEB
              refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_simple B (by omega))
                (by rw [Nat.add_comm 2]; simp only [runFrom, hstep0, hstep1]; exact hrec), fun hans => ?_⟩
              obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
              refine ⟨ef, trM, hcef, hsub, ?_⟩
              rw [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]; dsimp only; rw [hrg]; exact hrunM
            | cons bv restR =>
              rw [hrg] at hget_eq
              let mRegs2 := mRegs.set r restR
              let vRegs2 := vRegs1.set (r + 1) restR
              have hinv2 := verifInv_set_m hinv1 hrm restR
              have hclk2 : (vRegs2.getD (M.numRegs + 2) []).length = k := by
                dsimp only [vRegs2]; rw [getD_set_ne' (by omega), hclk1]
              have htb2 : totalBits mRegs2 ≤ B := Nat.le_trans (totalBits_set_pop' mRegs r hrg) hB
              have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                  .running ⟨verifTarget bodyPC M.code.length rejectPC (if bv then t else f), vRegs2, []⟩ := by
                cases bv <;> (unfold stepConfig; rw [hp1, hinstr]; simp only [hrm,
                  ↓reduceIte]; rw [hget_eq]; try (simp; rfl))
              obtain ⟨ans, hrec,
                hsound⟩ := ih (if bv then t else f) mRegs2 vRegs2 entries B hinv2 hclk2 hcons htb2 hEB
              refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_simple B (by omega))
                (by rw [Nat.add_comm 2]; simp only [runFrom, hstep0, hstep1]; exact hrec), fun hans => ?_⟩
              obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
              refine ⟨ef, trM, hcef, hsub, ?_⟩
              rw [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]; dsimp only; rw [hrg]
              cases bv <;> exact hrunM
          · have hnil : mRegs.getD r [] = [] := by
              have hl := hinv.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mRegs.length ≤ r)]
            have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC e, vRegs1, []⟩ := by
              simp [stepConfig, hp1, hinstr, hrm]
            obtain ⟨ans, hrec, hsound⟩ := ih e mRegs vRegs1 entries B hinv1 hclk1 hcons hB hEB
            refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_simple B (by omega))
              (by rw [Nat.add_comm 2]; simp only [runFrom, hstep0, hstep1]; exact hrec), fun hans => ?_⟩
            obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
            refine ⟨ef, trM, hcef, hsub, ?_⟩
            rw [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]; dsimp only; rw [hnil]; exact hrunM
        | query r f t =>
          let subPC := (rejectPC + 1) + pcM * (querySimLen + 1)
          let r' := if r ≤ M.numRegs then r + 1 else M.numRegs + 14
          have ⟨hsSub, hbrSub⟩ := hsubs pcM hpc r f t hinstr
          have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
              .running ⟨subPC, vRegs1, []⟩ := by
            simp [stepConfig, hp1, hinstr, subPC]
          have hq_eq : vRegs1.getD r' [] = mRegs.getD r [] := by
            by_cases hrm : r ≤ M.numRegs
            · simp only [r', hrm, ↓reduceIte]; exact hinv1.2.2.1 r hrm
            · simp only [r', hrm, ↓reduceIte]; rw [hinv1.2.2.2.2 14 (by omega) (by omega)]
              have hl := hinv.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mRegs.length ≤ r)]
          have hr'_or : (1 ≤ r' ∧ r' ≤ M.numRegs + 1) ∨ r' = M.numRegs + 14 := by
            dsimp only [r']; split <;> [left; right] <;> omega
          have hlt_all : ∀ reg ∈ [r', 0, M.numRegs + 3, M.numRegs + 4, M.numRegs + 5,
              M.numRegs + 6, M.numRegs + 7, M.numRegs + 8, M.numRegs + 9, M.numRegs + 10,
              M.numRegs + 11, M.numRegs + 12], reg < vRegs1.length := by
            intro reg hmem; rw [hinv1.2.1]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hqsim := querySimProg_exec (fun _ => false) r' 0 (M.numRegs + 3)
            (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8)
            (M.numRegs + 9) (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)
            (verif_nodup M r' hr'_or) entries B vRegs1 hlt_all hEB hcons hinv1.2.2.2.1
            (hinv1.2.2.2.2 4 (by omega) (by omega)) (hinv1.2.2.2.2 5 (by omega) (by omega))
            (hinv1.2.2.2.2 6 (by omega) (by omega)) (hinv1.2.2.2.2 7 (by omega) (by omega))
            (hinv1.2.2.2.2 8 (by omega) (by omega)) (hinv1.2.2.2.2 9 (by omega) (by omega))
            (hinv1.2.2.2.2 10 (by omega) (by omega)) (hinv1.2.2.2.2 11 (by omega) (by omega))
            (hinv1.2.2.2.2 12 (by omega) (by omega))
          dsimp only at hqsim; rw [hq_eq] at hqsim
          set q := mRegs.getD r []
          have hqB : q.length ≤ B := Nat.le_trans (getD_length_le_totalBits' mRegs r) hB
          obtain ⟨tQ, htQ, hqExec⟩ := hqsim
          have hbud_q : ∀ extra, extra ≤ 1 →
              (2 + tQ + 1) + ((k + 1) * ((entries.length + extra + k + 1) * (86 * (B + k) + 130) + 30) + 2) ≤
                (k + 1 + 1) * ((entries.length + (k + 1) + 1) * (86 * (B + (k + 1)) + 130) + 30) + 2 :=
            fun extra hex => verif_bud_q entries.length k B q.length tQ extra hqB hex htQ
          cases hlu : histLookup q entries with
          | some b =>
            rw [hlu] at hqExec
            have hreachQ := compileProg_sound (M := V) (tr₀ := []) hsSub hqExec
            let vRegsH := vRegs1.set (M.numRegs + 3) (encHist entries.reverse)
            let vRegs2 := vRegsH.set (M.numRegs + 9) [b]
            have hbr_get : vRegs2.getD (M.numRegs + 9) [] = [b] :=
              getD_set_self' (by simp [vRegsH, hlen1])
            have hv2_back : vRegs2.set (M.numRegs + 9) [] = vRegsH :=
              set_clear_eq (by simp [vRegsH, hlen1])
                (by dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 9 (by omega) (by omega))
            have hstepBr : stepConfig V (fun _ => false) ⟨subPC + querySimLen, vRegs2, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC (if b then t else f), vRegsH, []⟩ := by
              rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                (unfold stepConfig; rw [hbrSub]; dsimp only; rw [hbr_get, hb]; dsimp only; rw [hv2_back]; simp)
            have hinvH : VerifInv M mRegs vRegsH entries.reverse :=
              ⟨hinv1.1, by simp [vRegsH, hlen1],
                fun i hi => by dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hinv1.2.2.1 i hi,
                by dsimp only [vRegsH]; rw [getD_set_self' (by omega)],
                fun j hj1 hj2 => by dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 j hj1 hj2⟩
            have hclkH : (vRegsH.getD (M.numRegs + 2) []).length = k := by
              dsimp only [vRegsH]; rw [getD_set_ne' (by omega), hclk1]
            obtain ⟨ans, hrec, hsound⟩ := ih (if b then t else f) mRegs vRegsH entries.reverse B
              hinvH hclkH (traceConsistent_reverse hcons) hB (fun p hp => hEB p (List.mem_reverse.mp hp))
            rw [List.length_reverse] at hrec
            have hreachAll : Reaches V (fun _ => false) ⟨bodyPC + 2 * pcM, vRegs, []⟩
                ⟨verifTarget bodyPC M.code.length rejectPC (if b then t else f), vRegsH, []⟩ (2 + tQ + 1) := by
              simpa [show tQ + 1 + 1 + 1 = 2 + tQ + 1 by omega] using
                Reaches.step hstep0 (Reaches.step hstep1 (hreachQ.trans (Reaches.step hstepBr (Reaches.refl _))))
            refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_q 0 (by omega))
              (hreachAll.runFrom_of_runFrom hrec), fun hans => ?_⟩
            obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
            have hExt : extendTrace ef q = b :=
              extendTrace_agrees hcef q b (hsub (q, b) (List.mem_reverse.mpr (histLookup_some_mem hlu)))
            refine ⟨ef, (q, b) :: trM, hcef, fun p hp => hsub p (List.mem_reverse.mpr hp), ?_⟩
            rw [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]
            dsimp only; rw [show extendTrace ef (mRegs.getD r []) = b from hExt]
            have hpref := runFrom_trace_prefix M (extendTrace ef) (k + 1) (if b then t else f) mRegs [] [(q, b)]
            simp only [List.nil_append, List.reverse_cons, List.reverse_nil, List.singleton_append] at hpref
            rw [hpref, hrunM]; rfl
          | none =>
            rw [hlu] at hqExec
            cases hW : vRegs1.getD 0 [] with
            | nil =>
              rw [hW] at hqExec
              have hreachQ := compileProg_sound (M := V) (tr₀ := []) hsSub hqExec
              let vRegsH := vRegs1.set (M.numRegs + 3) (encHist entries.reverse)
              have hstepBr : stepConfig V (fun _ => false) ⟨subPC + querySimLen, vRegsH, []⟩ =
                  .running ⟨rejectPC, vRegsH, []⟩ := by
                unfold stepConfig; rw [hbrSub]; dsimp only
                rw [getD_set_ne' (by omega), hinv1.2.2.2.2 9 (by omega) (by omega)]
              have hreachAll : Reaches V (fun _ => false) ⟨bodyPC + 2 * pcM, vRegs, []⟩
                  ⟨rejectPC, vRegsH, []⟩ (2 + tQ + 1) := by
                simpa [show tQ + 1 + 1 + 1 = 2 + tQ + 1 by omega] using
                  Reaches.step hstep0 (Reaches.step hstep1 (hreachQ.trans (Reaches.step hstepBr (Reaches.refl _))))
              refine ⟨false, runFrom_mono V (fun _ => false) (by have := hbud_q 0 (by omega); omega)
                (hreachAll.runFrom_of_halt hrej), by simp⟩
            | cons b restW =>
              rw [hW] at hqExec
              have hreachQ := compileProg_sound (M := V) (tr₀ := []) hsSub hqExec
              let vRegs2 := (vRegs1.set 0 restW).set (M.numRegs + 3) (encHist ((q, b) :: entries.reverse))
              let vRegs2Br := vRegs2.set (M.numRegs + 9) [b]
              have hbr_get : vRegs2Br.getD (M.numRegs + 9) [] = [b] :=
                getD_set_self' (by simp [vRegs2, hlen1])
              have hv2_back : vRegs2Br.set (M.numRegs + 9) [] = vRegs2 :=
                set_clear_eq (by simp [vRegs2, hlen1])
                  (by dsimp only [vRegs2]; rw [getD_set_ne' (by omega),
                    getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 9 (by omega) (by omega))
              have hstepBr : stepConfig V (fun _ => false) ⟨subPC + querySimLen, vRegs2Br, []⟩ =
                  .running ⟨verifTarget bodyPC M.code.length rejectPC (if b then t else f), vRegs2, []⟩ := by
                rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                  (unfold stepConfig; rw [hbrSub]; dsimp only; rw [hbr_get, hb]; dsimp only; rw [hv2_back]; simp)
              have hinv2 : VerifInv M mRegs vRegs2 ((q, b) :: entries.reverse) :=
                ⟨hinv1.1, by simp [vRegs2, hlen1],
                  fun i hi => by dsimp only [vRegs2]; rw [getD_set_ne' (by omega),
                    getD_set_ne' (by omega)]; exact hinv1.2.2.1 i hi,
                  by dsimp only [vRegs2]; rw [getD_set_self' (by simp [hlen1])],
                  fun j hj1 hj2 => by dsimp only [vRegs2]; rw [getD_set_ne' (by omega),
                    getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 j hj1 hj2⟩
              have hclk2 : (vRegs2.getD (M.numRegs + 2) []).length = k := by
                dsimp only [vRegs2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hclk1]
              have hlu_rev : histLookup q entries.reverse = none := by
                cases hl : histLookup q entries.reverse with
                | none => rfl
                | some b' => exact False.elim (histLookup_none_not_mem hlu b' (List.mem_reverse.mp
                  (histLookup_some_mem hl)))
              have hcons2 := traceConsistent_cons_of_none (traceConsistent_reverse hcons) hlu_rev b
              have hEB2 : ∀ p ∈ (q, b) :: entries.reverse, p.1.length ≤ B := fun p hp => by
                rcases List.mem_cons.mp hp with rfl | htl
                · exact hqB
                · exact hEB p (List.mem_reverse.mp htl)
              obtain ⟨ans, hrec, hsound⟩ := ih (if b then t else f) mRegs vRegs2 ((q, b) :: entries.reverse) B
                hinv2 hclk2 hcons2 hB hEB2
              simp only [List.length_cons, List.length_reverse] at hrec
              have hreachAll : Reaches V (fun _ => false) ⟨bodyPC + 2 * pcM, vRegs, []⟩
                  ⟨verifTarget bodyPC M.code.length rejectPC (if b then t else f), vRegs2, []⟩ (2 + tQ + 1) := by
                simpa [show tQ + 1 + 1 + 1 = 2 + tQ + 1 by omega] using
                  Reaches.step hstep0 (Reaches.step hstep1 (hreachQ.trans (Reaches.step hstepBr (Reaches.refl _))))
              refine ⟨ans, runFrom_mono V (fun _ => false) (hbud_q 1 (le_refl _))
                (hreachAll.runFrom_of_runFrom hrec), fun hans => ?_⟩
              obtain ⟨ef, trM, hcef, hsub, hrunM⟩ := hsound hans
              have hExt : extendTrace ef q = b :=
                extendTrace_agrees hcef q b (hsub (q, b) List.mem_cons_self)
              refine ⟨ef, (q, b) :: trM, hcef, fun p hp => hsub p (List.mem_cons_of_mem _ (List.mem_reverse.mpr hp)),
                ?_⟩
              rw [runFrom, stepConfig, List.getElem?_eq_getElem hpc, hinstr]
              dsimp only; rw [show extendTrace ef (mRegs.getD r []) = b from hExt]
              have hpref := runFrom_trace_prefix M (extendTrace ef) (k + 1) (if b then t else f) mRegs [] [(q, b)]
              simp only [List.nil_append, List.reverse_cons, List.reverse_nil, List.singleton_append] at hpref
              rw [hpref, hrunM]; rfl
    · rw [show verifTarget bodyPC M.code.length rejectPC pcM = rejectPC by simp [verifTarget, hpc]]
      refine ⟨false, runFrom_mono V (fun _ => false) (by omega : 1 ≤ _) (by simp [runFrom, stepConfig, hrej]),
        by simp⟩

private theorem firstAnswers_congr {s₁ s₂ : List Word} (h : ∀ w, w ∈ s₁ ↔ w ∈ s₂) (tr : Trace) :
    firstAnswers s₁ tr = firstAnswers s₂ tr := by
  induction tr generalizing s₁ s₂ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨q, b⟩
    simp only [firstAnswers]
    by_cases h1 : q ∈ s₁
    · have h2 : q ∈ s₂ := (h q).mp h1
      simp only [h1, h2, ↓reduceIte]; exact ih h
    · have h2 : q ∉ s₂ := fun hm => h1 ((h q).mpr hm)
      simp only [h1, h2, ↓reduceIte]
      exact congrArg (b :: ·) (ih fun w => by simp [h w])

private theorem transcriptVerifier_body_complete (M V : OracleMachine) (bodyPC rejectPC : Nat) (H : Word → Bool)
    (hbody : ∀ j (hj : j < M.code.length),
      V.code[bodyPC + 2 * j]? = some (Instr.popBranch (M.numRegs + 2) rejectPC
        (bodyPC + 2 * j + 1) (bodyPC + 2 * j + 1)) ∧
      V.code[bodyPC + 2 * j + 1]? = some (match M.code[j] with
        | .halt ans => .halt ans
        | .jump n => .jump (verifTarget bodyPC M.code.length rejectPC n)
        | .push reg bv n => if reg ≤ M.numRegs then .push (reg + 1) bv (verifTarget bodyPC M.code.length rejectPC n)
            else .jump (verifTarget bodyPC M.code.length rejectPC n)
        | .popBranch reg e f t => if reg ≤ M.numRegs then
            .popBranch (reg + 1) (verifTarget bodyPC M.code.length rejectPC e)
              (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t)
            else .jump (verifTarget bodyPC M.code.length rejectPC e)
        | .query _ _ _ => .jump ((rejectPC + 1) + j * (querySimLen + 1))))
    (hsubs : ∀ j (hj : j < M.code.length) reg f t, M.code[j] = .query reg f t →
      let subPC := (rejectPC + 1) + j * (querySimLen + 1)
      let r' := if reg ≤ M.numRegs then reg + 1 else M.numRegs + 14
      CodeSlice V subPC (compileProg (querySimProg r' 0 (M.numRegs + 3) (M.numRegs + 4)
        (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8) (M.numRegs + 9)
        (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)) subPC (subPC + querySimLen)) ∧
      V.code[subPC + querySimLen]? = some (Instr.popBranch (M.numRegs + 9) rejectPC
        (verifTarget bodyPC M.code.length rejectPC f) (verifTarget bodyPC M.code.length rejectPC t))) :
    ∀ (t : Nat) (pcM : Nat) (mRegs vRegs : List Word) (entries trDelta : Trace),
      VerifInv M mRegs vRegs entries →
      t ≤ (vRegs.getD (M.numRegs + 2) []).length →
      (∀ p ∈ entries, H p.1 = p.2) →
      vRegs.getD 0 [] = firstAnswers (entries.map Prod.fst) trDelta →
      runFrom M H t ⟨pcM, mRegs, []⟩ = some (true, trDelta) →
      ∃ tV, runFrom V (fun _ => false) tV ⟨verifTarget bodyPC M.code.length rejectPC pcM, vRegs, []⟩ = some (true,
        []) := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [runFrom] at h
  | succ k ih =>
    intro pcM mRegs vRegs entries trDelta hinv hclkLen hHent hWit hrun
    by_cases hpc : pcM < M.code.length
    · rw [show verifTarget bodyPC M.code.length rejectPC pcM = bodyPC + 2 * pcM by simp [verifTarget, hpc]]
      cases hclkW : vRegs.getD (M.numRegs + 2) [] with
      | nil => rw [hclkW] at hclkLen; simp at hclkLen
      | cons bClk restClk =>
        rw [hclkW, List.length_cons] at hclkLen
        have ⟨hp0, hp1⟩ := hbody pcM hpc
        let vRegs1 := vRegs.set (M.numRegs + 2) restClk
        have hstep0 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM, vRegs, []⟩ =
            .running ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ := by
          cases bClk <;> (unfold stepConfig; rw [hp0]; dsimp only; rw [hclkW])
        have hinv1 := verifInv_set_clk hinv restClk
        have hlen1 : vRegs1.length = M.numRegs + 15 := hinv1.2.1
        have hclk1 : k ≤ (vRegs1.getD (M.numRegs + 2) []).length := by
          dsimp only [vRegs1]; rw [getD_set_self' (by have := hinv.2.1; omega)]; omega
        have hWit1 : vRegs1.getD 0 [] = firstAnswers (entries.map Prod.fst) trDelta := by
          dsimp only [vRegs1]; rw [getD_set_ne' (by omega), hWit]
        have hcons : TraceConsistent entries := fun q b1 b2 h1 h2 => by
          have e1 : H q = b1 := hHent (q, b1) h1
          have e2 : H q = b2 := hHent (q, b2) h2
          rw [← e1, ← e2]
        simp only [runFrom, stepConfig, List.getElem?_eq_getElem hpc] at hrun
        cases hinstr : M.code[pcM] with
        | halt ans =>
          rw [hinstr] at hrun; simp at hrun
          have hans : ans = true := hrun.1; subst hans
          exact ⟨2, by simp only [runFrom, hstep0]; simp [stepConfig, hp1, hinstr]⟩
        | jump n =>
          rw [hinstr] at hrun; dsimp only at hrun
          have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
              .running ⟨verifTarget bodyPC M.code.length rejectPC n, vRegs1, []⟩ := by
            simp [stepConfig, hp1, hinstr]
          obtain ⟨tV, htV⟩ := ih n mRegs vRegs1 entries trDelta hinv1 hclk1 hHent hWit1 hrun
          exact ⟨tV + 2, by simp only [runFrom, hstep0, hstep1]; exact htV⟩
        | push r bv n =>
          rw [hinstr] at hrun; dsimp only at hrun
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : vRegs1.getD (r + 1) [] = mRegs.getD r [] := hinv1.2.2.1 r hrm
            let mRegs2 := mRegs.set r (bv :: mRegs.getD r [])
            let vRegs2 := vRegs1.set (r + 1) (bv :: mRegs.getD r [])
            have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC n, vRegs2, []⟩ := by
              unfold stepConfig; rw [hp1, hinstr]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
            obtain ⟨tV, htV⟩ := ih n mRegs2 vRegs2 entries trDelta (verifInv_set_m hinv1 hrm _)
              (by dsimp only [vRegs2]; rw [getD_set_ne' (by omega)]; exact hclk1) hHent
              (by dsimp only [vRegs2]; rw [getD_set_ne' (by omega), hWit1]) hrun
            exact ⟨tV + 2, by simp only [runFrom, hstep0, hstep1]; exact htV⟩
          · rw [List.set_eq_of_length_le (by have := hinv.1; omega)] at hrun
            have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC n, vRegs1, []⟩ := by
              simp [stepConfig, hp1, hinstr, hrm]
            obtain ⟨tV, htV⟩ := ih n mRegs vRegs1 entries trDelta hinv1 hclk1 hHent hWit1 hrun
            exact ⟨tV + 2, by simp only [runFrom, hstep0, hstep1]; exact htV⟩
        | popBranch r e f t =>
          rw [hinstr] at hrun; dsimp only at hrun
          by_cases hrm : r ≤ M.numRegs
          · have hget_eq : vRegs1.getD (r + 1) [] = mRegs.getD r [] := hinv1.2.2.1 r hrm
            cases hrg : mRegs.getD r [] with
            | nil =>
              rw [hrg] at hrun hget_eq; dsimp only at hrun
              have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                  .running ⟨verifTarget bodyPC M.code.length rejectPC e, vRegs1, []⟩ := by
                unfold stepConfig; rw [hp1, hinstr]; simp only [hrm, ↓reduceIte]; rw [hget_eq]
              obtain ⟨tV, htV⟩ := ih e mRegs vRegs1 entries trDelta hinv1 hclk1 hHent hWit1 hrun
              exact ⟨tV + 2, by simp only [runFrom, hstep0, hstep1]; exact htV⟩
            | cons bv restR =>
              rw [hrg] at hrun hget_eq
              let mRegs2 := mRegs.set r restR; let vRegs2 := vRegs1.set (r + 1) restR
              have hinv2 := verifInv_set_m hinv1 hrm restR
              have hclk2 : k ≤ (vRegs2.getD (M.numRegs + 2) []).length := by
                dsimp only [vRegs2]; rw [getD_set_ne' (by omega)]; exact hclk1
              have hWit2 : vRegs2.getD 0 [] = firstAnswers (entries.map Prod.fst) trDelta := by
                dsimp only [vRegs2]; rw [getD_set_ne' (by omega), hWit1]
              have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                  .running ⟨verifTarget bodyPC M.code.length rejectPC (if bv then t else f), vRegs2, []⟩ := by
                cases bv <;> (unfold stepConfig; rw [hp1, hinstr]; simp only [hrm,
                  ↓reduceIte]; rw [hget_eq]; try (simp; rfl))
              have hrun' : runFrom M H k ⟨if bv then t else f, mRegs2, []⟩ = some (true, trDelta) := by
                cases bv <;> exact hrun
              obtain ⟨tV, htV⟩ := ih (if bv then t else f) mRegs2 vRegs2 entries trDelta hinv2 hclk2 hHent hWit2 hrun'
              exact ⟨tV + 2, by simp only [runFrom, hstep0, hstep1]; exact htV⟩
          · have hnil : mRegs.getD r [] = [] := by
              have hl := hinv.1
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mRegs.length ≤ r)]
            rw [hnil] at hrun; dsimp only at hrun
            have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC e, vRegs1, []⟩ := by
              simp [stepConfig, hp1, hinstr, hrm]
            obtain ⟨tV, htV⟩ := ih e mRegs vRegs1 entries trDelta hinv1 hclk1 hHent hWit1 hrun
            exact ⟨tV + 2, by simp only [runFrom, hstep0, hstep1]; exact htV⟩
        | query r f t =>
          rw [hinstr] at hrun; dsimp only at hrun
          set q := mRegs.getD r []
          set b := H q
          obtain ⟨trTail, htrEq, hrunTail⟩ := runFrom_query_tail hrun
          subst htrEq
          let subPC := (rejectPC + 1) + pcM * (querySimLen + 1)
          let r' := if r ≤ M.numRegs then r + 1 else M.numRegs + 14
          have ⟨hsSub, hbrSub⟩ := hsubs pcM hpc r f t hinstr
          have hstep1 : stepConfig V (fun _ => false) ⟨bodyPC + 2 * pcM + 1, vRegs1, []⟩ =
              .running ⟨subPC, vRegs1, []⟩ := by simp [stepConfig, hp1, hinstr, subPC]
          have hq_eq : vRegs1.getD r' [] = q := by
            by_cases hrm : r ≤ M.numRegs
            · simp only [r', hrm, ↓reduceIte]; exact hinv1.2.2.1 r hrm
            · simp only [r', hrm, ↓reduceIte]; rw [hinv1.2.2.2.2 14 (by omega) (by omega)]
              have hl := hinv.1
              simp [q, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : mRegs.length ≤ r)]
          have hr'_or : (1 ≤ r' ∧ r' ≤ M.numRegs + 1) ∨ r' = M.numRegs + 14 := by
            dsimp only [r']; split <;> [left; right] <;> omega
          have hlt_all : ∀ reg ∈ [r', 0, M.numRegs + 3, M.numRegs + 4, M.numRegs + 5,
              M.numRegs + 6, M.numRegs + 7, M.numRegs + 8, M.numRegs + 9, M.numRegs + 10,
              M.numRegs + 11, M.numRegs + 12], reg < vRegs1.length := by
            intro reg hmem; rw [hinv1.2.1]
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          let B := (entries.map (fun p => p.1.length)).sum
          have hEB : ∀ p ∈ entries, p.1.length ≤ B := fun p hp =>
            mem_le_list_sum (List.mem_map.mpr ⟨p, hp, rfl⟩)
          have hqsim := querySimProg_exec (fun _ => false) r' 0 (M.numRegs + 3)
            (M.numRegs + 4) (M.numRegs + 5) (M.numRegs + 6) (M.numRegs + 7) (M.numRegs + 8)
            (M.numRegs + 9) (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12)
            (verif_nodup M r' hr'_or) entries B vRegs1 hlt_all hEB hcons hinv1.2.2.2.1
            (hinv1.2.2.2.2 4 (by omega) (by omega)) (hinv1.2.2.2.2 5 (by omega) (by omega))
            (hinv1.2.2.2.2 6 (by omega) (by omega)) (hinv1.2.2.2.2 7 (by omega) (by omega))
            (hinv1.2.2.2.2 8 (by omega) (by omega)) (hinv1.2.2.2.2 9 (by omega) (by omega))
            (hinv1.2.2.2.2 10 (by omega) (by omega)) (hinv1.2.2.2.2 11 (by omega) (by omega))
            (hinv1.2.2.2.2 12 (by omega) (by omega))
          dsimp only at hqsim; rw [hq_eq] at hqsim
          obtain ⟨tQ, _, hqExec⟩ := hqsim
          cases hlu : histLookup q entries with
          | some b' =>
            have hbe : b' = b := (hHent (q, b') (histLookup_some_mem hlu)).symm
            subst hbe; rw [hlu] at hqExec
            have hseen : q ∈ entries.map Prod.fst := List.mem_map.mpr ⟨(q, b), histLookup_some_mem hlu, rfl⟩
            simp only [firstAnswers, hseen, ↓reduceIte] at hWit1
            have hreachQ := compileProg_sound (M := V) (tr₀ := []) hsSub hqExec
            let vRegsH := vRegs1.set (M.numRegs + 3) (encHist entries.reverse)
            let vRegs2 := vRegsH.set (M.numRegs + 9) [b]
            have hbr_get : vRegs2.getD (M.numRegs + 9) [] = [b] :=
              getD_set_self' (by simp [vRegsH, hlen1])
            have hv2_back : vRegs2.set (M.numRegs + 9) [] = vRegsH :=
              set_clear_eq (by simp [vRegsH, hlen1])
                (by dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 9 (by omega) (by omega))
            have hstepBr : stepConfig V (fun _ => false) ⟨subPC + querySimLen, vRegs2, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC (if b then t else f), vRegsH, []⟩ := by
              rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                (unfold stepConfig; rw [hbrSub]; dsimp only; rw [hbr_get, hb]; dsimp only; rw [hv2_back]; simp)
            have hinvH : VerifInv M mRegs vRegsH entries.reverse :=
              ⟨hinv1.1, by simp [vRegsH, hlen1],
                fun i hi => by dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hinv1.2.2.1 i hi,
                by dsimp only [vRegsH]; rw [getD_set_self' (by omega)],
                fun j hj1 hj2 => by dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 j hj1 hj2⟩
            have hclkH : k ≤ (vRegsH.getD (M.numRegs + 2) []).length := by
              dsimp only [vRegsH]; rw [getD_set_ne' (by omega)]; exact hclk1
            have hWitH : vRegsH.getD 0 [] = firstAnswers (entries.reverse.map Prod.fst) trTail := by
              dsimp only [vRegsH]; rw [getD_set_ne' (by omega), hWit1]
              exact firstAnswers_congr (fun w => by simp [List.map_reverse]) trTail
            obtain ⟨tV, htV⟩ := ih (if b then t else f) mRegs vRegsH entries.reverse trTail
              hinvH hclkH (fun p hp => hHent p (List.mem_reverse.mp hp)) hWitH hrunTail
            have hreachAll :=
              Reaches.step hstep0 (Reaches.step hstep1 (hreachQ.trans (Reaches.step hstepBr (Reaches.refl _))))
            exact ⟨_, hreachAll.runFrom_of_runFrom htV⟩
          | none =>
            have hnotseen : q ∉ entries.map Prod.fst := by
              intro hm; obtain ⟨⟨q0, b0⟩, hmem, hqe⟩ := List.mem_map.mp hm
              dsimp only at hqe; subst hqe; exact histLookup_none_not_mem hlu b0 hmem
            simp only [firstAnswers, hnotseen, ↓reduceIte] at hWit1
            rw [hlu, hWit1] at hqExec
            have hreachQ := compileProg_sound (M := V) (tr₀ := []) hsSub hqExec
            let vRegs2 := (vRegs1.set 0 (firstAnswers (q :: entries.map Prod.fst) trTail)).set
              (M.numRegs + 3) (encHist ((q, b) :: entries.reverse))
            let vRegs2Br := vRegs2.set (M.numRegs + 9) [b]
            have hbr_get : vRegs2Br.getD (M.numRegs + 9) [] = [b] :=
              getD_set_self' (by simp [vRegs2, hlen1])
            have hv2_back : vRegs2Br.set (M.numRegs + 9) [] = vRegs2 :=
              set_clear_eq (by simp [vRegs2, hlen1])
                (by dsimp only [vRegs2]; rw [getD_set_ne' (by omega),
                  getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 9 (by omega) (by omega))
            have hstepBr : stepConfig V (fun _ => false) ⟨subPC + querySimLen, vRegs2Br, []⟩ =
                .running ⟨verifTarget bodyPC M.code.length rejectPC (if b then t else f), vRegs2, []⟩ := by
              rcases Bool.eq_false_or_eq_true b with hb | hb <;>
                (unfold stepConfig; rw [hbrSub]; dsimp only; rw [hbr_get, hb]; dsimp only; rw [hv2_back]; simp)
            have hinv2 : VerifInv M mRegs vRegs2 ((q, b) :: entries.reverse) :=
              ⟨hinv1.1, by simp [vRegs2, hlen1],
                fun i hi => by dsimp only [vRegs2]; rw [getD_set_ne' (by omega),
                  getD_set_ne' (by omega)]; exact hinv1.2.2.1 i hi,
                by dsimp only [vRegs2]; rw [getD_set_self' (by simp [hlen1])],
                fun j hj1 hj2 => by dsimp only [vRegs2]; rw [getD_set_ne' (by omega),
                  getD_set_ne' (by omega)]; exact hinv1.2.2.2.2 j hj1 hj2⟩
            have hclk2 : k ≤ (vRegs2.getD (M.numRegs + 2) []).length := by
              dsimp only [vRegs2]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]; exact hclk1
            have hHent2 : ∀ p ∈ (q, b) :: entries.reverse, H p.1 = p.2 := fun p hp => by
              rcases List.mem_cons.mp hp with rfl | htl
              · rfl
              · exact hHent p (List.mem_reverse.mp htl)
            have hWit2 : vRegs2.getD 0 [] = firstAnswers (((q, b) :: entries.reverse).map Prod.fst) trTail := by
              dsimp only [vRegs2]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]
              exact firstAnswers_congr (fun w => by simp [List.map_reverse]) trTail
            obtain ⟨tV, htV⟩ := ih (if b then t else f) mRegs vRegs2 ((q, b) :: entries.reverse) trTail
              hinv2 hclk2 hHent2 hWit2 hrunTail
            have hreachAll :=
              Reaches.step hstep0 (Reaches.step hstep1 (hreachQ.trans (Reaches.step hstepBr (Reaches.refl _))))
            exact ⟨_, hreachAll.runFrom_of_runFrom htV⟩
    · simp [runFrom, stepConfig, List.getElem?_eq_none (Nat.le_of_not_lt hpc)] at hrun

/-- **Schöning (1985), Flagship Theorem 2A (`P_{1-help}(H) ⊆ NP`):**
    For EVERY oracle `H : Word → Bool` (even arbitrary / undecidable!), every language `L`
    one-sided helped by `H` lies in `NP`. -/
theorem schoning85_p1help_subset_np {H L : Word → Bool} (hL : InP1Help H L) : InNP L := by
  obtain ⟨M, c, d, hrob, hfast⟩ := hL
  let V := transcriptVerifier M c d
  let init1Len := progCodeLen (verifInit1 M)
  let init2Len := progCodeLen (verifInit2 M c d)
  let bodyPC := init1Len + 1 + init2Len
  let rejectPC := bodyPC + 2 * M.code.length
  have ⟨hs1, hbr1, hs2, hrej, hbody, hsubs⟩ := transcriptVerifier_slices M c d
  obtain ⟨cInit, dInit, hInit⟩ := polyUnaryProg_exec (fun _ => false) c d 1 (M.numRegs + 2)
    (M.numRegs + 10) (M.numRegs + 11) (M.numRegs + 12) (M.numRegs + 13) (M.numRegs + 14)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  obtain ⟨c1, d1, h1⟩ := polyBound_add_exists c d 1 1
  obtain ⟨c2, d2, h2⟩ := polyBound_mul_exists (86 * c1 + 130) d1 (c + 1) d
  obtain ⟨c3, d3, h3⟩ := polyBound_mul_exists (c + 1) d (c2 + 30) d2
  obtain ⟨c4, d4, h4⟩ := polyBound_add_exists cInit dInit (c3 + 40) d3
  obtain ⟨c5, d5, h5⟩ := polyBound_add_exists c4 d4 20 1
  obtain ⟨cF, dF, hF⟩ := polyBound_add_exists c5 d5 c d
  have hpreamble : ∀ (x w : Word),
      ∃ tPre rStart,
        tPre ≤ 9 * x.length + polyBound cInit dInit x.length + 15 ∧
        Reaches V (fun _ => false) (initConfig V (encPair x w)) ⟨bodyPC, rStart, []⟩ tPre ∧
        VerifInv M (initConfig M x).regs rStart [] ∧
        (rStart.getD (M.numRegs + 2) []).length = polyBound c d x.length ∧
        rStart.getD 0 [] = w := by
    intro x w
    let z := encPair x w
    have hregs0 : (initConfig V z).regs.length = M.numRegs + 15 := by simp [initConfig, V, transcriptVerifier]
    have hget0 : (initConfig V z).regs.getD 0 [] = z := by simp [initConfig]
    have hget_zero : ∀ r, 1 ≤ r → (initConfig V z).regs.getD r [] = [] := by
      intro r hr; cases r with
      | zero => omega
      | succ m =>
        simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hm : m < V.numRegs
        · simp [hm]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
    have hdec := decWordProg_exec (fun _ => false) 0 1 (M.numRegs + 10)
      (M.numRegs + 11) (M.numRegs + 12) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (initConfig V z).regs
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (hget_zero _ (by omega)) (hget_zero _ (by omega)) (hget_zero _ (by omega)) (hget_zero _ (by omega))
    rw [hget0, decPair_encPair] at hdec
    obtain ⟨tDec, htDec, hexDec⟩ := hdec
    have hreach1 := compileProg_sound (M := V) (tr₀ := []) hs1 hexDec
    let rA := (((initConfig V z).regs.set 0 w).set 1 x).set (M.numRegs + 10) [true]
    let rB := rA.set (M.numRegs + 10) []
    have hstepBr : stepConfig V (fun _ => false) ⟨init1Len, rA, []⟩ = .running ⟨init1Len + 1, rB, []⟩ := by
      unfold stepConfig; rw [hbr1]; dsimp only; rw [getD_set_self' (by simp [hregs0])]
    have hrB_len : rB.length = M.numRegs + 15 := by simp [rB, rA, hregs0]
    have hrB_0 : rB.getD 0 [] = w := by
      dsimp only [rB, rA]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_ne' (by omega), getD_set_self' (by omega)]
    have hrB_1 : rB.getD 1 [] = x := by
      dsimp only [rB, rA]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega),
        getD_set_self' (by simp [hregs0])]
    have hrB_other : ∀ r, 2 ≤ r → rB.getD r [] = [] := by
      intro r hr2
      by_cases h10 : r = M.numRegs + 10
      · subst h10; dsimp only [rB]; rw [getD_set_self' (by simp [rA, hregs0])]
      · dsimp only [rB, rA]; rw [getD_set_ne' (Ne.symm h10), getD_set_ne' (Ne.symm h10),
          getD_set_ne' (by omega), getD_set_ne' (by omega)]; exact hget_zero r (by omega)
    obtain ⟨wClk, tPoly, hwClk, htPoly, hexPoly⟩ := hInit rB
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hrB_other _ (by omega)) (hrB_other _ (by omega)) (hrB_other _ (by omega))
      (hrB_other _ (by omega)) (hrB_other _ (by omega)) (hrB_other _ (by omega))
    rw [hrB_1] at hwClk htPoly
    have hreach2 := compileProg_sound (M := V) (tr₀ := []) hs2 hexPoly
    let rStart := rB.set (M.numRegs + 2) wClk
    have hinvStart : VerifInv M (initConfig M x).regs rStart [] := by
      refine ⟨by simp [initConfig], by simp [rStart, hrB_len], fun r hr => ?_,
        by dsimp only [rStart]; rw [getD_set_ne' (by omega)]; exact hrB_other _ (by omega),
        fun k hk1 hk2 => by dsimp only [rStart]; rw [getD_set_ne' (by omega)]; exact hrB_other _ (by omega)⟩
      dsimp only [rStart]; rw [getD_set_ne' (by omega)]
      cases r with
      | zero => simpa [initConfig] using hrB_1
      | succ m =>
        rw [hrB_other (m + 2) (by omega)]
        simp only [initConfig, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
        by_cases hm : m < M.numRegs
        · simp [hm]
        · rw [List.getElem?_eq_none (by rw [List.length_replicate]; omega)]; rfl
    refine ⟨_, rStart, by omega, hreach1.trans (Reaches.step hstepBr hreach2), hinvStart,
      by dsimp only [rStart]; rw [getD_set_self' (by omega), hwClk],
      by dsimp only [rStart]; rw [getD_set_ne' (by omega), hrB_0]⟩
  have htot_sound : ∀ (x w : Word),
      ∃ ans, runWithTrace V (fun _ => false) (encPair x w) (polyBound cF dF x.length) = some (ans, []) ∧
        (ans = true → L x = true) := by
    intro x w
    obtain ⟨tPre, rStart, htPre, hreachPre, hinvStart, hclkStart, _⟩ := hpreamble x w
    obtain ⟨ans, hbodyRun, hsound⟩ := transcriptVerifier_body_halts_sound M V bodyPC rejectPC hrej hbody hsubs
      (polyBound c d x.length) 0 (initConfig M x).regs rStart [] x.length
      hinvStart hclkStart (fun _ _ _ h => by simp at h) (by rw [totalBits_initConfig']) (by simp)
    have hrunTotal : runWithTrace V (fun _ => false) (encPair x w)
        (tPre + ((polyBound c d x.length + 1) * ((0 + polyBound c d x.length + 1) *
          (86 * (x.length + polyBound c d x.length) + 130) + 30) + 2)) = some (ans, []) := by
      by_cases h0 : 0 < M.code.length
      · rw [show verifTarget bodyPC M.code.length rejectPC 0 = bodyPC by simp [verifTarget, h0]] at hbodyRun
        exact hreachPre.runFrom_of_runFrom hbodyRun
      · have heqPC : bodyPC = rejectPC := by dsimp only [rejectPC]; omega
        rw [show verifTarget bodyPC M.code.length rejectPC 0 = rejectPC by simp [verifTarget, h0],
          ← heqPC] at hbodyRun
        exact hreachPre.runFrom_of_runFrom hbodyRun
    set n := x.length
    have htime : tPre + ((polyBound c d n + 1) * ((0 + polyBound c d n + 1) *
        (86 * (n + polyBound c d n) + 130) + 30) + 2) ≤ polyBound cF dF n := by
      have hn1 : n ≤ polyBound 1 1 n := by unfold polyBound; simp; omega
      have hxp : n + polyBound c d n ≤ polyBound c1 d1 n := by have := h1 n; omega
      have hlin : 86 * (n + polyBound c d n) + 130 ≤ polyBound (86 * c1 + 130) d1 n := by
        unfold polyBound at hxp ⊢; have hpow := Nat.one_le_pow d1 (n + 1) (Nat.succ_pos _); nlinarith
      have hp1 : polyBound c d n + 1 ≤ polyBound (c + 1) d n := by
        unfold polyBound; have hpow := Nat.one_le_pow d (n + 1) (Nat.succ_pos _); nlinarith
      have hinner : (0 + polyBound c d n + 1) * (86 * (n + polyBound c d n) + 130) + 30 ≤
          polyBound (c2 + 30) d2 n := by
        have hm := Nat.le_trans (Nat.mul_le_mul hlin hp1) (h2 n); rw [Nat.mul_comm] at hm
        unfold polyBound at hm ⊢; have hpow := Nat.one_le_pow d2 (n + 1) (Nat.succ_pos _); nlinarith
      have hprod : (polyBound c d n + 1) *
          ((0 + polyBound c d n + 1) * (86 * (n + polyBound c d n) + 130) + 30) ≤
          polyBound c3 d3 n := Nat.le_trans (Nat.mul_le_mul hp1 hinner) (h3 n)
      have h4' : polyBound cInit dInit n + (polyBound c d n + 1) *
          ((0 + polyBound c d n + 1) * (86 * (n + polyBound c d n) + 130) + 30) + 22 ≤
          polyBound c4 d4 n := by
        have hs4 := h4 n
        have h34 : polyBound c3 d3 n + 40 ≤ polyBound (c3 + 40) d3 n := by
          unfold polyBound; have hpow := Nat.one_le_pow d3 (n + 1) (Nat.succ_pos _); nlinarith
        omega
      have hlin2 : 9 * n + 15 ≤ polyBound 20 1 n := by unfold polyBound; simp; omega
      have hs5 := h5 n; have hsF := hF n; omega
    refine ⟨ans, runWithTrace_mono V (fun _ => false) (encPair x w) htime hrunTotal, fun hans => ?_⟩
    obtain ⟨ef, trM, _, _, hrunM⟩ := hsound hans
    obtain ⟨tRob, trRob, hrobRun⟩ := hrob (extendTrace ef) x
    have hEq := runWithTrace_unique M (extendTrace ef) x hrunM hrobRun
    exact (Prod.mk.inj hEq).1.symm
  refine ⟨V, cF, dF, transcriptVerifier_queryFree M c d, fun x w _ => ?_, fun x => ⟨?_, ?_⟩⟩
  · obtain ⟨ans, hrun, _⟩ := htot_sound x w
    exact ⟨ans, [], hrun⟩
  · intro hLx
    obtain ⟨tr, hMrun⟩ := hfast x hLx
    let w := firstAnswers [] tr
    have htr_len : tr.length ≤ polyBound c d x.length :=
      (runWithTrace_resource_bounds M H x hMrun).1
    have hw_len : w.length ≤ polyBound cF dF x.length := by
      have h1' : w.length ≤ tr.length := firstAnswers_length_le [] tr
      have h2' := hF x.length; omega
    refine ⟨w, hw_len, [], ?_⟩
    obtain ⟨tPre, rStart, _, hreachPre, hinvStart, hclkStart, hWitStart⟩ := hpreamble x w
    obtain ⟨tV, htV⟩ := transcriptVerifier_body_complete M V bodyPC rejectPC H hbody hsubs (polyBound c d x.length) 0
      (initConfig M x).regs rStart [] tr hinvStart (by omega) (by simp) (by simpa [w] using hWitStart) hMrun
    have hVtrue : runWithTrace V (fun _ => false) (encPair x w) (tPre + tV) = some (true, []) := by
      by_cases h0 : 0 < M.code.length
      · rw [show verifTarget bodyPC M.code.length rejectPC 0 = bodyPC by simp [verifTarget, h0]] at htV
        exact hreachPre.runFrom_of_runFrom htV
      · have heqPC : bodyPC = rejectPC := by dsimp only [rejectPC]; omega
        rw [show verifTarget bodyPC M.code.length rejectPC 0 = rejectPC by simp [verifTarget, h0], ← heqPC] at htV
        exact hreachPre.runFrom_of_runFrom htV
    obtain ⟨ans, htot, _⟩ := htot_sound x w
    have hEq := runWithTrace_unique V (fun _ => false) (encPair x w) htot hVtrue
    rwa [(Prod.mk.inj hEq).1] at htot
  · rintro ⟨w, _, tr, hAcc⟩
    obtain ⟨ans, htot, hsound⟩ := htot_sound x w
    have hEq := runWithTrace_unique V (fun _ => false) (encPair x w) htot hAcc
    exact hsound (Prod.mk.inj hEq).1

/-- **Schöning (1985), Flagship Theorem 1A (`P_help(H) ⊆ NP ∩ co-NP`):**
    For EVERY oracle `H : Word → Bool` (even arbitrary / undecidable!), every language `L`
    two-sided helped by `H` lies in `NP ∩ co-NP`. -/
theorem schoning85_phelp_subset_np_inter_conp {H L : Word → Bool} (hL : InPHelp H L) :
    InNP L ∧ InCoNP L :=
  ⟨schoning85_p1help_subset_np (inPHelp_subset_inP1Help H hL),
   schoning85_p1help_subset_np (inPHelp_subset_inP1Help H ((inPHelp_compl H L).mp hL))⟩

/-! ### Section 3: Sharpness Theorem 2 — Liar-Oracle Exponential Fallback Lower Bound -/

private theorem reaches_runFrom_none_of_lt' {M : OracleMachine} {A : Word → Bool}
    {c₁ c₂ : Config} {t : Nat} (hreach : Reaches M A c₁ c₂ t) :
    ∀ t' < t, runFrom M A t' c₁ = none := by
  induction hreach with
  | refl _ => intro _ hlt; omega
  | step hstep _ ih =>
    intro t' hlt
    cases t' with
    | zero => rfl
    | succ k => rw [runFrom, hstep]; exact ih k (by omega)

private def isAllTrueProg (rIn rOk rTmp : Nat) : Prog :=
  .seq (.push rOk true)
    (.seq (.whileNonEmpty rIn
      (.popBranch rIn .skip (.seq (.push rTmp false) (clearReg rOk)) (.push rTmp true)))
      (revMove rTmp rIn))

private theorem isAllTrueProg_loop_exec (A : Word → Bool) (rIn rOk rTmp : Nat)
    (h1 : rIn ≠ rOk) (h2 : rIn ≠ rTmp) (h3 : rOk ≠ rTmp) :
    ∀ (w acc : Word) (ok : Bool) (regs : List Word),
      rIn < regs.length → rOk < regs.length → rTmp < regs.length →
      regs.getD rIn [] = w → regs.getD rOk [] = (if ok then [true] else []) →
      regs.getD rTmp [] = acc →
      ∃ t, t ≤ 10 * w.length + 1 ∧
        ProgExec A (.whileNonEmpty rIn
          (.popBranch rIn .skip (.seq (.push rTmp false) (clearReg rOk)) (.push rTmp true)))
          regs (((regs.set rIn []).set rOk (if ok && w.all id then [true] else [])).set rTmp
            (w.reverse ++ acc)) t [] := by
  intro w; induction w with
  | nil =>
    intro acc ok regs hrI hrO hrT hI hO hT
    have heq : (((regs.set rIn []).set rOk (if ok && [].all id then [true] else [])).set rTmp
        ([].reverse ++ acc)) = regs := by
      refine regs_eq_of_getD' (by simp) fun i => ?_
      simp only [List.all_nil, Bool.and_true, List.reverse_nil, List.nil_append,
        getD_set_ite, List.length_set]
      by_cases hiT : i = rTmp
      · subst hiT; simp only [hrT, and_self, ↓reduceIte]; exact hT.symm
      · by_cases hiO : i = rOk
        · subst hiO; simp only [hiT, false_and, ↓reduceIte, hrO, and_self]; exact hO.symm
        · by_cases hiI : i = rIn
          · subst hiI; simp only [hiT, hiO, false_and, ↓reduceIte, hrI, and_self]; exact hI.symm
          · simp [hiT, hiO, hiI]
    exact ⟨1, by simp, by rw [heq]; exact ProgExec.whileEmpty hI⟩
  | cons b tl ih =>
    intro acc ok regs hrI hrO hrT hI hO hT
    let r1 := regs.set rIn tl
    cases b with
    | false =>
      let r2 := r1.set rTmp (false :: acc)
      let r3 := r2.set rOk []
      have hpT : ProgExec A (.push rTmp false) r1 r2 1 [] := by
        have h := ProgExec.push (A := A) rTmp false r1
        rwa [show r1.getD rTmp [] = acc by dsimp only [r1]; rw [getD_set_ne' h2, hT]] at h
      have hclr := clearReg_exec A rOk r2 (by simp [r2, r1, hrO])
      have hlenO : (r2.getD rOk []).length ≤ 1 := by
        rw [show r2.getD rOk [] = (if ok then [true] else []) by
          dsimp only [r2, r1]; rw [getD_set_ne' h3.symm, getD_set_ne' h1, hO]]
        cases ok <;> simp
      obtain ⟨tR, htR, hR⟩ := ih (false :: acc) false r3
        (by simp [r3, r2, r1, hrI]) (by simp [r3, r2, r1, hrO]) (by simp [r3, r2, r1, hrT])
        (by dsimp only [r3, r2, r1]; rw [getD_set_ne' h1.symm, getD_set_ne' h2.symm, getD_set_self' hrI])
        (by dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hrO])]; rfl)
        (by dsimp only [r3, r2]; rw [getD_set_ne' h3, getD_set_self' (by simp [r1, hrT])])
      have hfin : (((r3.set rIn []).set rOk (if false && tl.all id then [true] else [])).set rTmp
          (tl.reverse ++ false :: acc)) =
          (((regs.set rIn []).set rOk (if ok && (false :: tl).all id then [true] else [])).set rTmp
            ((false :: tl).reverse ++ acc)) := by
        refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
        simp only [r3, r2, r1, Bool.false_and, List.all_cons, id_eq, Bool.and_false, List.reverse_cons,
          List.append_assoc, List.singleton_append, getD_set_ite, List.length_set]
        by_cases hiT : i = rTmp <;> by_cases hiO : i = rOk <;> by_cases hiI : i = rIn <;>
          simp [hiT, hiO, hiI, hrI, hrO, hrT]
      rw [hfin] at hR
      exact ⟨(1 + (4 * (r2.getD rOk []).length + 1) + 1) + tR + 2, by simp only [List.length_cons]; omega,
        ProgExec.whileStep hrI hI (ProgExec.popFalse hI (ProgExec.seq hpT hclr)) hR⟩
    | true =>
      let r2 := r1.set rTmp (true :: acc)
      have hpT : ProgExec A (.push rTmp true) r1 r2 1 [] := by
        have h := ProgExec.push (A := A) rTmp true r1
        rwa [show r1.getD rTmp [] = acc by dsimp only [r1]; rw [getD_set_ne' h2, hT]] at h
      obtain ⟨tR, htR, hR⟩ := ih (true :: acc) ok r2
        (by simp [r2, r1, hrI]) (by simp [r2, r1, hrO]) (by simp [r2, r1, hrT])
        (by dsimp only [r2, r1]; rw [getD_set_ne' h2.symm, getD_set_self' hrI])
        (by dsimp only [r2, r1]; rw [getD_set_ne' h3.symm, getD_set_ne' h1, hO])
        (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrT])])
      have hfin : (((r2.set rIn []).set rOk (if ok && tl.all id then [true] else [])).set rTmp
          (tl.reverse ++ true :: acc)) =
          (((regs.set rIn []).set rOk (if ok && (true :: tl).all id then [true] else [])).set rTmp
            ((true :: tl).reverse ++ acc)) := by
        refine regs_eq_of_getD' (by simp [r2, r1]) fun i => ?_
        simp only [r2, r1, List.all_cons, id_eq, Bool.true_and, List.reverse_cons, List.append_assoc,
          List.singleton_append, getD_set_ite, List.length_set]
        by_cases hiT : i = rTmp <;> by_cases hiO : i = rOk <;> by_cases hiI : i = rIn <;>
          simp [hiT, hiO, hiI, hrI, hrO, hrT]
      rw [hfin] at hR
      exact ⟨(1 + 1) + tR + 2, by simp only [List.length_cons]; omega,
        ProgExec.whileStep hrI hI (ProgExec.popTrue hI hpT) hR⟩

private theorem isAllTrueProg_exec (A : Word → Bool) (rIn rOk rTmp : Nat)
    (h1 : rIn ≠ rOk) (h2 : rIn ≠ rTmp) (h3 : rOk ≠ rTmp)
    (regs : List Word) (hrI : rIn < regs.length) (hrO : rOk < regs.length) (hrT : rTmp < regs.length)
    (hO : regs.getD rOk [] = []) (hT : regs.getD rTmp [] = []) :
    ∃ t, t ≤ 14 * (regs.getD rIn []).length + 3 ∧
      ProgExec A (isAllTrueProg rIn rOk rTmp) regs
        (regs.set rOk (if (regs.getD rIn []).all id then [true] else [])) t [] := by
  set w := regs.getD rIn []
  let r1 := regs.set rOk [true]
  have hp1 : ProgExec A (.push rOk true) regs r1 1 [] := by
    have h := ProgExec.push (A := A) rOk true regs; rwa [hO] at h
  obtain ⟨tL, htL, hL⟩ := isAllTrueProg_loop_exec A rIn rOk rTmp h1 h2 h3 w [] true r1
    (by simp [r1, hrI]) (by simp [r1, hrO]) (by simp [r1, hrT])
    (by dsimp only [r1]; rw [getD_set_ne' h1.symm])
    (by dsimp only [r1]; rw [getD_set_self' hrO]; rfl)
    (by dsimp only [r1]; rw [getD_set_ne' h3, hT])
  let r2 := ((r1.set rIn []).set rOk (if true && w.all id then [true] else [])).set rTmp
    (w.reverse ++ [])
  have hmv := revMove_exec A rTmp rIn h2.symm r2 (by simp [r2, r1, hrT]) (by simp [r2, r1, hrI])
  have hr2T : r2.getD rTmp [] = w.reverse := by
    dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrT]), List.append_nil]
  have hr2I : r2.getD rIn [] = [] := by
    dsimp only [r2]; rw [getD_set_ne' h2.symm, getD_set_ne' h1.symm, getD_set_self' (by simp [r1, hrI])]
  rw [hr2T, hr2I, List.reverse_reverse, List.append_nil, List.length_reverse] at hmv
  have hfin : (r2.set rTmp []).set rIn w = regs.set rOk (if w.all id then [true] else []) := by
    refine regs_eq_of_getD' (by simp [r2, r1]) fun i => ?_
    simp only [r2, r1, Bool.true_and, getD_set_ite, List.length_set]
    by_cases hiI : i = rIn
    · subst hiI; simp only [hrI, and_self, ↓reduceIte, h1, false_and]; rfl
    · by_cases hiT : i = rTmp
      · subst hiT; simp only [hiI, false_and, ↓reduceIte, hrT, and_self, h3.symm]; exact hT.symm
      · by_cases hiO : i = rOk
        · subst hiO; simp [hiI, hiT, hrO]
        · simp [hiI, hiT, hiO]
  rw [hfin] at hmv
  exact ⟨1 + (tL + (4 * w.length + 1)), by omega, ProgExec.seq hp1 (ProgExec.seq hL hmv)⟩

private def binValSharp : Word → Nat
  | [] => 0
  | false :: tl => 2 * binValSharp tl
  | true :: tl => 2 * binValSharp tl + 1

private theorem binValSharp_lt_pow (w : Word) : binValSharp w < 2 ^ w.length := by
  induction w with
  | nil => simp [binValSharp]
  | cons b tl ih => cases b <;> simp [binValSharp, Nat.pow_succ] <;> omega

private theorem binValSharp_replicate_false (n : Nat) : binValSharp (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, binValSharp, ih]

private theorem binValSharp_eq_max_of_all_true (w : Word) (h : w.all id = true) :
    binValSharp w + 1 = 2 ^ w.length := by
  induction w with
  | nil => simp [binValSharp]
  | cons b tl ih =>
    cases b with
    | false => simp at h
    | true =>
      simp only [List.all_cons, id_eq, Bool.true_and] at h
      have h1 := ih h; simp only [binValSharp, List.length_cons, Nat.pow_succ]; linarith

private def binIncProg (rW rTmp : Nat) : Prog :=
  .seq (.whileNonEmpty rW
    (.popBranch rW .skip (.seq (.push rTmp true) (revMove rW rTmp)) (.push rTmp false)))
    (revMove rTmp rW)

private def binIncWord : Word → Word
  | [] => []
  | false :: tl => true :: tl
  | true :: tl => false :: binIncWord tl

private theorem binValSharp_binIncWord (w : Word) (hnot : w.all id = false) :
    binValSharp (binIncWord w) = binValSharp w + 1 ∧ (binIncWord w).length = w.length := by
  induction w with
  | nil => simp at hnot
  | cons b tl ih =>
    cases b with
    | false => simp [binIncWord, binValSharp]
    | true =>
      simp only [List.all_cons, id_eq, Bool.true_and] at hnot
      obtain ⟨hv, hl⟩ := ih hnot
      simp only [binIncWord, binValSharp, List.length_cons, hv, hl]; exact ⟨by omega, trivial⟩

private theorem binIncProg_exec (A : Word → Bool) (rW rTmp : Nat) (hne : rW ≠ rTmp) :
    ∀ (w : Word) (regs : List Word), rW < regs.length → rTmp < regs.length →
      regs.getD rW [] = w → regs.getD rTmp [] = [] →
      ∃ t, 1 ≤ t ∧ ProgExec A (binIncProg rW rTmp) regs (regs.set rW (binIncWord w)) t [] := by
  have hloop : ∀ (w acc : Word) (regs : List Word), rW < regs.length → rTmp < regs.length →
      regs.getD rW [] = w → regs.getD rTmp [] = acc →
      ∃ t, 1 ≤ t ∧ ProgExec A (.whileNonEmpty rW
        (.popBranch rW .skip (.seq (.push rTmp true) (revMove rW rTmp)) (.push rTmp false)))
        regs ((regs.set rW []).set rTmp ((binIncWord w).reverse ++ acc)) t [] := by
    intro w; induction w with
    | nil =>
      intro acc regs hrW hrT hW hT
      have heq : (regs.set rW []).set rTmp ((binIncWord []).reverse ++ acc) = regs := by
        refine regs_eq_of_getD' (by simp) fun i => ?_
        simp only [binIncWord, List.reverse_nil, List.nil_append, getD_set_ite, List.length_set]
        by_cases hiT : i = rTmp
        · subst hiT; simp only [hrT, and_self, ↓reduceIte]; exact hT.symm
        · by_cases hiW : i = rW
          · subst hiW; simp only [hiT, false_and, ↓reduceIte, hrW, and_self]; exact hW.symm
          · simp [hiT, hiW]
      exact ⟨1, le_refl 1, by rw [heq]; exact ProgExec.whileEmpty hW⟩
    | cons b tl ih =>
      intro acc regs hrW hrT hW hT
      let r1 := regs.set rW tl
      cases b with
      | false =>
        let r2 := r1.set rTmp (true :: acc)
        have hpT : ProgExec A (.push rTmp true) r1 r2 1 [] := by
          have h := ProgExec.push (A := A) rTmp true r1
          rwa [show r1.getD rTmp [] = acc by dsimp only [r1]; rw [getD_set_ne' hne, hT]] at h
        have hmv := revMove_exec A rW rTmp hne r2 (by simp [r2, r1, hrW]) (by simp [r2, r1, hrT])
        rw [show r2.getD rW [] = tl by dsimp only [r2, r1]; rw [getD_set_ne' hne.symm, getD_set_self' hrW],
          show r2.getD rTmp [] = true :: acc by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrT])]] at hmv
        let r3 := (r2.set rW []).set rTmp (tl.reverse ++ true :: acc)
        have hW3 : r3.getD rW [] = [] := by
          dsimp only [r3]; rw [getD_set_ne' hne.symm, getD_set_self' (by simp [r2, r1, hrW])]
        have hfin : r3 = (regs.set rW []).set rTmp ((binIncWord (false :: tl)).reverse ++ acc) := by
          refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
          simp only [r3, r2, r1, binIncWord, List.reverse_cons, List.append_assoc,
            List.singleton_append, getD_set_ite, List.length_set]
          by_cases hiT : i = rTmp <;> by_cases hiW : i = rW <;> simp [hiT, hiW, hrW, hrT]
        rw [← hfin]
        exact ⟨_, by omega, ProgExec.whileStep hrW hW
          (ProgExec.popFalse hW (ProgExec.seq hpT hmv)) (ProgExec.whileEmpty hW3)⟩
      | true =>
        let r2 := r1.set rTmp (false :: acc)
        have hpT : ProgExec A (.push rTmp false) r1 r2 1 [] := by
          have h := ProgExec.push (A := A) rTmp false r1
          rwa [show r1.getD rTmp [] = acc by dsimp only [r1]; rw [getD_set_ne' hne, hT]] at h
        obtain ⟨tR, htR, hR⟩ := ih (false :: acc) r2 (by simp [r2, r1, hrW]) (by simp [r2, r1, hrT])
          (by dsimp only [r2, r1]; rw [getD_set_ne' hne.symm, getD_set_self' hrW])
          (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hrT])])
        have hfin : (r2.set rW []).set rTmp ((binIncWord tl).reverse ++ false :: acc) =
            (regs.set rW []).set rTmp ((binIncWord (true :: tl)).reverse ++ acc) := by
          refine regs_eq_of_getD' (by simp [r2, r1]) fun i => ?_
          simp only [r2, r1, binIncWord, List.reverse_cons, List.append_assoc,
            List.singleton_append, getD_set_ite, List.length_set]
          by_cases hiT : i = rTmp <;> by_cases hiW : i = rW <;> simp [hiT, hiW, hrW, hrT]
        rw [hfin] at hR
        exact ⟨_, by omega, ProgExec.whileStep hrW hW (ProgExec.popTrue hW hpT) hR⟩
  intro w regs hrW hrT hW hT
  obtain ⟨tL, htL, hL⟩ := hloop w [] regs hrW hrT hW hT
  let r1 := (regs.set rW []).set rTmp ((binIncWord w).reverse ++ [])
  have hmv := revMove_exec A rTmp rW hne.symm r1 (by simp [r1, hrT]) (by simp [r1, hrW])
  rw [show r1.getD rTmp [] = (binIncWord w).reverse by
      dsimp only [r1]; rw [getD_set_self' (by simp [hrT]), List.append_nil],
    show r1.getD rW [] = [] by dsimp only [r1]; rw [getD_set_ne' hne.symm, getD_set_self' hrW],
    List.reverse_reverse, List.append_nil] at hmv
  have hfin : (r1.set rTmp []).set rW (binIncWord w) = regs.set rW (binIncWord w) := by
    refine regs_eq_of_getD' (by simp [r1]) fun i => ?_
    simp only [r1, getD_set_ite, List.length_set]
    by_cases hiW : i = rW
    · subst hiW; simp [hrW]
    · by_cases hiT : i = rTmp
      · subst hiT; simp only [hiW, false_and, ↓reduceIte, hrT, and_self]; exact hT.symm
      · simp [hiW, hiT]
  rw [hfin] at hmv
  exact ⟨tL + (4 * (binIncWord w).reverse.length + 1), by omega, ProgExec.seq hL hmv⟩

/-- Concrete self-checking robust machine program for the unique-witness family
    `w* = List.replicate |x| true`: reconstructs a candidate witness `w` via `|x|` prefix queries
    to its oracle `A`, verifies `w.all id`, and on verification failure (lying oracle) exhaustively
    enumerates all `2^|x|` words via `binIncProg` until finding the verified witness. -/
def fallbackSharpProg : Prog :=
  .seq (copyAppend 0 2 5)
    (.seq (.whileNonEmpty 2
      (.seq (.popBranch 2 .skip .skip .skip)
        (.seq (.push 1 true)
          (.query 1 (.seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) .skip))))
      (.seq (isAllTrueProg 1 3 5)
        (.popBranch 3
          (.seq (clearReg 1)
            (.seq (copyAppend 0 2 5)
              (.seq (.whileNonEmpty 2 (.seq (.popBranch 2 .skip .skip .skip) (.push 1 false)))
                (.seq (isAllTrueProg 1 3 5)
                  (.seq (.push 4 true)
                    (.whileNonEmpty 4
                      (.popBranch 3
                        (.seq (binIncProg 1 5) (isAllTrueProg 1 3 5))
                        (.seq (clearReg 4) (.push 3 true))
                        (.seq (clearReg 4) (.push 3 true)))))))))
          (.push 3 true) (.push 3 true))))

/-- Concrete `OracleMachine` compiled from `fallbackSharpProg` (robustly returns `true` on every
    input and every oracle). -/
def fallbackSharpMachine : OracleMachine :=
  progToMachine 5 3 fallbackSharpProg

/-- **Sharpness Theorem 2 (Liar-Oracle Exponential Fallback Lower Bound):**
    `fallbackSharpMachine` is strictly robust (`IsRobust fallbackSharpMachine (fun _ => true)`),
    decides every input `x` in linear time `≤ 34 * |x| + 20` under the truthful prefix helper
    `H_true w := w.all id`, yet under the all-false lying oracle `fun _ => false` requires at
    least `2 ^ |x|` steps before halting. -/
theorem lying_oracle_forces_fallback_steps :
    IsRobust fallbackSharpMachine (fun _ => true) ∧
    (∀ x, AcceptsIn fallbackSharpMachine (fun w => w.all id) x (34 * x.length + 20) true) ∧
    (∀ x t, t < 2 ^ x.length → runWithTrace fallbackSharpMachine (fun _ => false) x t = none) := by
  have hp1 : ∀ (A : Word → Bool) (k : Nat) (regs : List Word),
      regs.length = 6 → (regs.getD 2 []).length = k →
      ∃ t tr w1, t ≤ 9 * k + 1 ∧ w1.length = (regs.getD 1 []).length + k ∧
        ((∀ w, A w = w.all id) → (regs.getD 1 []).all id = true → w1.all id = true) ∧
        ((∀ w, A w = false) → w1 = List.replicate k false ++ regs.getD 1 []) ∧
        ProgExec A (.whileNonEmpty 2 (.seq (.popBranch 2 .skip .skip .skip)
          (.seq (.push 1 true) (.query 1 (.seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) .skip))))
          regs ((regs.set 2 []).set 1 w1) t tr := by
    intro A k; induction k with
    | zero =>
      intro regs hlen h2
      have h2e : regs.getD 2 [] = [] := List.eq_nil_of_length_eq_zero h2
      have heq : (regs.set 2 []).set 1 (regs.getD 1 []) = regs := by
        refine regs_eq_of_getD' (by simp) fun i => ?_
        simp only [getD_set_ite, List.length_set, hlen, Nat.reduceLT, and_true]
        by_cases h1 : i = 1
        · subst h1; simp
        · by_cases h2' : i = 2
          · subst h2'; simp only [h1, ↓reduceIte]; exact h2e.symm
          · simp [h1, h2']
      exact ⟨1, [], regs.getD 1 [], by simp, by simp, fun _ h => h, fun _ => rfl,
        by rw [heq]; exact ProgExec.whileEmpty h2e⟩
    | succ k ih =>
      intro regs hlen h2
      cases h2c : regs.getD 2 [] with
      | nil => rw [h2c] at h2; simp at h2
      | cons b2 t2 =>
        have ht2 : t2.length = k := by rw [h2c] at h2; simp at h2; omega
        let r1 := regs.set 2 t2
        have hp2 : ProgExec A (.popBranch 2 .skip .skip .skip) regs r1 2 [] := by
          cases b2
          · exact ProgExec.popFalse h2c (ProgExec.skip _)
          · exact ProgExec.popTrue h2c (ProgExec.skip _)
        let w0 := regs.getD 1 []
        let r2 := r1.set 1 (true :: w0)
        have hpu : ProgExec A (.push 1 true) r1 r2 1 [] := by
          have h := ProgExec.push (A := A) 1 true r1
          rwa [show r1.getD 1 [] = w0 by dsimp only [r1]; rw [getD_set_ne' (by omega)]] at h
        let bNext := A (true :: w0)
        let r3 := r1.set 1 (bNext :: w0)
        have hq : ∃ tq trq, tq ≤ 4 ∧
            ProgExec A (.query 1 (.seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) .skip) r2 r3 tq trq := by
          have hr2_1 : r2.getD 1 [] = true :: w0 := by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hlen])]
          cases hA : A (true :: w0)
          · have hpop : ProgExec A (.popBranch 1 .skip .skip .skip) r2 (r2.set 1 w0) 2 [] :=
              ProgExec.popTrue hr2_1 (ProgExec.skip _)
            have hpf : ProgExec A (.push 1 false) (r2.set 1 w0) r3 1 [] := by
              have h := ProgExec.push (A := A) 1 false (r2.set 1 w0)
              have heq : (r2.set 1 w0).set 1 (false :: w0) = r3 := by
                refine regs_eq_of_getD' (by simp [r3, r2, r1]) fun i => ?_
                simp only [r3, r2, bNext, hA, getD_set_ite, List.length_set, r1, hlen, Nat.reduceLT, and_true]
                by_cases h1 : i = 1 <;> simp [h1]
              rwa [getD_set_self' (by simp [r2, r1, hlen]), heq] at h
            refine ⟨4, [(true :: w0, false)], le_refl 4, ?_⟩
            have hbr : ProgExec A (if A (r2.getD 1 []) then .skip
                else .seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) r2 r3 3 [] := by
              rw [hr2_1, hA]; exact ProgExec.seq hpop hpf
            have hqe := ProgExec.query (A := A) (r := 1)
              (f := .seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) (t := .skip) (regs := r2) hbr
            rwa [hr2_1, hA] at hqe
          · have heq : r2 = r3 := by simp [r2, r3, bNext, hA]
            refine ⟨2, [(true :: w0, true)], by omega, ?_⟩
            have hbr : ProgExec A (if A (r2.getD 1 []) then .skip
                else .seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) r2 r3 1 [] := by
              rw [hr2_1, hA, ← heq]; exact ProgExec.skip r2
            have hqe := ProgExec.query (A := A) (r := 1)
              (f := .seq (.popBranch 1 .skip .skip .skip) (.push 1 false)) (t := .skip) (regs := r2) hbr
            rwa [hr2_1, hA] at hqe
        obtain ⟨tq, trq, htq, hexQ⟩ := hq
        obtain ⟨tR, trR, w1, htR, hw1len, hw1T, hw1F, hR⟩ := ih r3 (by simp [r3, r1, hlen])
          (by dsimp only [r3, r1]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]; exact ht2)
        have hr3_1 : r3.getD 1 [] = bNext :: w0 := by dsimp only [r3]; rw [getD_set_self' (by simp [r1, hlen])]
        rw [hr3_1] at hw1len hw1T hw1F
        have hfin : (r3.set 2 []).set 1 w1 = (regs.set 2 []).set 1 w1 := by
          refine regs_eq_of_getD' (by simp [r3, r1]) fun i => ?_
          simp only [r3, r1, getD_set_ite, List.length_set, hlen, Nat.reduceLT, and_true]
          by_cases h1 : i = 1 <;> by_cases h2' : i = 2 <;> simp [h1, h2']
        rw [hfin] at hR
        refine ⟨(2 + (1 + tq)) + tR + 2, _, w1, by omega,
          by dsimp only [w0] at hw1len; simp only [List.length_cons] at hw1len; omega,
          fun hAT hw0T => hw1T hAT (by
            dsimp only [bNext, w0]; rw [hAT]; simp only [List.all_cons, id_eq, Bool.true_and, hw0T]),
          fun hAF => by
            rw [hw1F hAF, show bNext = false from hAF _, List.replicate_succ', List.append_assoc]; rfl,
          ProgExec.whileStep (by omega) h2c (ProgExec.seq hp2 (ProgExec.seq hpu hexQ)) hR⟩
  have hinitZero : ∀ (A : Word → Bool) (k : Nat) (regs : List Word),
      regs.length = 6 → (regs.getD 2 []).length = k →
      ∃ t, ProgExec A (.whileNonEmpty 2 (.seq (.popBranch 2 .skip .skip .skip) (.push 1 false)))
        regs ((regs.set 2 []).set 1 (List.replicate k false ++ regs.getD 1 [])) t [] := by
    intro A k; induction k with
    | zero =>
      intro regs hlen h2
      have h2e : regs.getD 2 [] = [] := List.eq_nil_of_length_eq_zero h2
      have heq : (regs.set 2 []).set 1 (List.replicate 0 false ++ regs.getD 1 []) = regs := by
        refine regs_eq_of_getD' (by simp) fun i => ?_
        simp only [List.replicate_zero, List.nil_append, getD_set_ite, List.length_set, hlen, Nat.reduceLT, and_true]
        by_cases h1 : i = 1
        · subst h1; simp
        · by_cases h2' : i = 2
          · subst h2'; simp only [h1, ↓reduceIte]; exact h2e.symm
          · simp [h1, h2']
      exact ⟨1, by rw [heq]; exact ProgExec.whileEmpty h2e⟩
    | succ k ih =>
      intro regs hlen h2
      cases h2c : regs.getD 2 [] with
      | nil => rw [h2c] at h2; simp at h2
      | cons b2 t2 =>
        have ht2 : t2.length = k := by rw [h2c] at h2; simp at h2; omega
        let r1 := regs.set 2 t2
        have hp2 : ProgExec A (.popBranch 2 .skip .skip .skip) regs r1 2 [] := by
          cases b2
          · exact ProgExec.popFalse h2c (ProgExec.skip _)
          · exact ProgExec.popTrue h2c (ProgExec.skip _)
        let r2 := r1.set 1 (false :: regs.getD 1 [])
        have hpf : ProgExec A (.push 1 false) r1 r2 1 [] := by
          have h := ProgExec.push (A := A) 1 false r1
          rwa [show r1.getD 1 [] = regs.getD 1 [] by dsimp only [r1]; rw [getD_set_ne' (by omega)]] at h
        obtain ⟨tR, hR⟩ := ih r2 (by simp [r2, r1, hlen])
          (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]; exact ht2)
        have hfin : (r2.set 2 []).set 1 (List.replicate k false ++ r2.getD 1 []) =
            (regs.set 2 []).set 1 (List.replicate (k + 1) false ++ regs.getD 1 []) := by
          have hr2_1 : r2.getD 1 [] = false :: regs.getD 1 [] := by
            dsimp only [r2]; rw [getD_set_self' (by simp [r1, hlen])]
          rw [hr2_1, List.replicate_succ', List.append_assoc]; simp only [List.singleton_append]
          refine regs_eq_of_getD' (by simp [r2, r1]) fun i => ?_
          simp only [r2, r1, getD_set_ite, List.length_set, hlen, Nat.reduceLT, and_true]
          by_cases h1 : i = 1 <;> by_cases h2' : i = 2 <;> simp [h1, h2']
        rw [hfin] at hR
        exact ⟨_, ProgExec.whileStep (by omega) h2c (ProgExec.seq hp2 hpf) hR⟩
  have hfbLoop : ∀ (A : Word → Bool) (rem : Nat) (w : Word) (regs : List Word),
      regs.length = 6 → regs.getD 1 [] = w →
      regs.getD 3 [] = (if w.all id then [true] else []) →
      regs.getD 4 [] = [true] → regs.getD 5 [] = [] →
      2 ^ w.length - 1 - binValSharp w = rem →
      ∃ t rFin, rem + 1 ≤ t ∧ rFin.length = 6 ∧ rFin.getD 3 [] = [true] ∧
        ProgExec A (.whileNonEmpty 4 (.popBranch 3 (.seq (binIncProg 1 5) (isAllTrueProg 1 3 5))
          (.seq (clearReg 4) (.push 3 true)) (.seq (clearReg 4) (.push 3 true)))) regs rFin t [] := by
    intro A rem; induction rem with
    | zero =>
      intro w regs hlen h1 h3 h4 h5 hrem
      have hlt := binValSharp_lt_pow w
      have hall : w.all id = true := by
        cases hwa : w.all id with
        | true => rfl
        | false =>
          obtain ⟨hv, hl⟩ := binValSharp_binIncWord w hwa
          have hlt2 := binValSharp_lt_pow (binIncWord w); rw [hv, hl] at hlt2; omega
      rw [hall] at h3; simp only [↓reduceIte] at h3
      let r1 := regs.set 3 []
      have hc4 := clearReg_exec A 4 r1 (by simp [r1, hlen])
      let r2 := r1.set 4 []
      let rFin := r2.set 3 [true]
      have hp3 : ProgExec A (.push 3 true) r2 rFin 1 [] := by
        have h := ProgExec.push (A := A) 3 true r2
        rwa [show r2.getD 3 [] = [] by
          dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_self' (by omega)]] at h
      have h4fin : rFin.getD 4 [] = [] := by
        dsimp only [rFin, r2]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r1, hlen])]
      refine ⟨_, rFin, by omega, by simp [rFin, r2, r1, hlen],
        by dsimp only [rFin]; rw [getD_set_self' (by simp [r2, r1, hlen])],
        ProgExec.whileStep (by omega) h4 (ProgExec.popTrue h3 (ProgExec.seq hc4 hp3)) (ProgExec.whileEmpty h4fin)⟩
    | succ rem ih =>
      intro w regs hlen h1 h3 h4 h5 hrem
      have hnot : w.all id = false := by
        cases hwa : w.all id with
        | false => rfl
        | true => have hmax := binValSharp_eq_max_of_all_true w hwa; omega
      rw [hnot] at h3; simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨tI, htI, hexI⟩ := binIncProg_exec A 1 5 (by omega) w regs (by omega) (by omega) h1 h5
      let r1 := regs.set 1 (binIncWord w)
      obtain ⟨tA, _, hexA⟩ := isAllTrueProg_exec A 1 3 5 (by omega) (by omega) (by omega) r1
        (by simp [r1, hlen]) (by simp [r1, hlen]) (by simp [r1, hlen])
        (by dsimp only [r1]; rw [getD_set_ne' (by omega), h3])
        (by dsimp only [r1]; rw [getD_set_ne' (by omega), h5])
      have hr1_1 : r1.getD 1 [] = binIncWord w := by dsimp only [r1]; rw [getD_set_self' (by omega)]
      rw [hr1_1] at hexA
      let r2 := r1.set 3 (if (binIncWord w).all id then [true] else [])
      obtain ⟨hv, hl⟩ := binValSharp_binIncWord w hnot
      obtain ⟨tR, rFin, htR, hrFL, hF3, hexR⟩ := ih (binIncWord w) r2 (by simp [r2, r1, hlen])
        (by dsimp only [r2]; rw [getD_set_ne' (by omega), hr1_1])
        (by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hlen])])
        (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h4])
        (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), h5])
        (by rw [hv, hl]; omega)
      refine ⟨_, rFin, by omega, hrFL, hF3,
        ProgExec.whileStep (by omega) h4 (ProgExec.popEmpty h3 (ProgExec.seq hexI hexA)) hexR⟩
  have hmain : ∀ (A : Word → Bool) (x : Word),
      ∃ t tr rFin,
        ((∀ w, A w = w.all id) → t + 2 ≤ 34 * x.length + 20) ∧
        ((∀ w, A w = false) → 2 ^ x.length ≤ t) ∧
        rFin.getD 3 [] = [true] ∧
        ProgExec A fallbackSharpProg (x :: List.replicate 5 []) rFin t tr := by
    intro A x
    let r0 : List Word := x :: List.replicate 5 []
    have hr0L : r0.length = 6 := rfl
    have hcp1 := copyAppend_exec A 0 2 5 (by omega) (by omega) (by omega) r0 (by omega) (by omega) (by omega) rfl
    rw [show r0.getD 0 [] = x from rfl, show r0.getD 2 [] = [] from rfl, List.append_nil] at hcp1
    let r1 := r0.set 2 x
    obtain ⟨t1, tr1, w1, ht1, hw1len, hw1T, hw1F, hex1⟩ := hp1 A x.length r1 (by simp [r1, hr0L])
      (by dsimp only [r1]; rw [getD_set_self' (by omega)])
    have hr1_1 : r1.getD 1 [] = [] := by dsimp only [r1]; rw [getD_set_ne' (by omega)]; rfl
    rw [hr1_1] at hw1len hw1T hw1F
    let r2 := (r1.set 2 []).set 1 w1
    obtain ⟨tA1, htA1, hexA1⟩ := isAllTrueProg_exec A 1 3 5 (by omega) (by omega) (by omega) r2
      (by simp [r2, r1, hr0L]) (by simp [r2, r1, hr0L]) (by simp [r2, r1, hr0L])
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]; rfl)
      (by dsimp only [r2, r1]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega)]; rfl)
    have hr2_1 : r2.getD 1 [] = w1 := by dsimp only [r2]; rw [getD_set_self' (by simp [r1, hr0L])]
    rw [hr2_1] at htA1 hexA1
    let r3 := r2.set 3 (if w1.all id then [true] else [])
    cases hwa : w1.all id with
    | true =>
      have hr3_3 : r3.getD 3 [] = [true] := by
        dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hr0L]), hwa]; rfl
      let rFin := (r3.set 3 []).set 3 [true]
      refine ⟨9 * x.length + 2 + (t1 + (tA1 + 2)), _, rFin,
        fun _ => by simp only [List.length_nil, Nat.zero_add] at hw1len; omega,
        fun hAF => ?_, by dsimp only [rFin]; rw [getD_set_self' (by simp [r3, r2, r1, hr0L])],
        ProgExec.seq hcp1 (ProgExec.seq hex1 (ProgExec.seq hexA1 (ProgExec.popTrue hr3_3 (by
          have h := ProgExec.push (A := A) 3 true (r3.set 3 [])
          rwa [getD_set_self' (by simp [r3, r2, r1, hr0L])] at h))))⟩
      · have hw1f := hw1F hAF; rw [List.append_nil] at hw1f
        cases hxlen : x.length with
        | zero => omega
        | succ m => rw [hw1f, hxlen, List.replicate_succ] at hwa; simp at hwa
    | false =>
      have hr3_3 : r3.getD 3 [] = [] := by
        dsimp only [r3]; rw [getD_set_self' (by simp [r2, r1, hr0L]), hwa]; rfl
      have hc1 := clearReg_exec A 1 r3 (by simp [r3, r2, r1, hr0L])
      let r4 := r3.set 1 []
      have hcp2 := copyAppend_exec A 0 2 5 (by omega) (by omega) (by omega) r4
        (by simp [r4, r3, r2, r1, hr0L]) (by simp [r4, r3, r2, r1, hr0L]) (by simp [r4, r3, r2, r1, hr0L])
        (by
          dsimp only [r4, r3, r2, r1]
          simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl)
      rw [show r4.getD 0 [] = x by
          dsimp only [r4, r3, r2, r1]
          simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl,
        show r4.getD 2 [] = [] by
          dsimp only [r4, r3, r2]
          simp only [getD_set_ite, List.length_set, r1, hr0L, Nat.reduceEqDiff, Nat.reduceLT,
            and_self, false_and, ↓reduceIte],
        List.append_nil] at hcp2
      let r5 := r4.set 2 x
      obtain ⟨tZ, hexZ⟩ := hinitZero A x.length r5 (by simp [r5, r4, r3, r2, r1, hr0L])
        (by dsimp only [r5]; rw [getD_set_self' (by simp [r4, r3, r2, r1, hr0L])])
      have hr5_1 : r5.getD 1 [] = [] := by
        dsimp only [r5, r4]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r3, r2, r1, hr0L])]
      rw [hr5_1, List.append_nil] at hexZ
      let r6 := (r5.set 2 []).set 1 (List.replicate x.length false)
      obtain ⟨tA2, _, hexA2⟩ := isAllTrueProg_exec A 1 3 5 (by omega) (by omega) (by omega) r6
        (by simp [r6, r5, r4, r3, r2, r1, hr0L]) (by simp [r6, r5, r4, r3, r2, r1, hr0L])
        (by simp [r6, r5, r4, r3, r2, r1, hr0L])
        (by
          dsimp only [r6, r5, r4]
          simp only [getD_set_ite, List.length_set, r3, r2, r1, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]
          exact hr3_3)
        (by
          dsimp only [r6, r5, r4, r3, r2, r1]
          simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl)
      have hr6_1 : r6.getD 1 [] = List.replicate x.length false := by
        dsimp only [r6]; rw [getD_set_self' (by simp [r5, r4, r3, r2, r1, hr0L])]
      rw [hr6_1] at hexA2
      let r7 := r6.set 3 (if (List.replicate x.length false).all id then [true] else [])
      let r8 := r7.set 4 [true]
      have hp4 : ProgExec A (.push 4 true) r7 r8 1 [] := by
        have h := ProgExec.push (A := A) 4 true r7
        rwa [show r7.getD 4 [] = [] by
          dsimp only [r7, r6, r5, r4, r3, r2, r1]
          simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl] at h
      obtain ⟨tFB, rFin, htFB, _, hF3, hexFB⟩ := hfbLoop A (2 ^ x.length - 1) (List.replicate x.length false) r8
        (by simp [r8, r7, r6, r5, r4, r3, r2, r1, hr0L])
        (by dsimp only [r8, r7]; rw [getD_set_ne' (by omega), getD_set_ne' (by omega), hr6_1])
        (by dsimp only [r8, r7]; rw [getD_set_ne' (by omega), getD_set_self' (by simp [r6, r5, r4, r3, r2, r1, hr0L])])
        (by dsimp only [r8]; rw [getD_set_self' (by simp [r7, r6, r5, r4, r3, r2, r1, hr0L])])
        (by
          dsimp only [r8, r7, r6, r5, r4, r3, r2, r1]
          simp only [getD_set_ite, List.length_set, hr0L, Nat.reduceEqDiff, false_and, ↓reduceIte]; rfl)
        (by rw [List.length_replicate, binValSharp_replicate_false, Nat.sub_zero])
      have hpowpos : 1 ≤ 2 ^ x.length := Nat.one_le_pow _ _ (by omega)
      refine ⟨_, _, rFin, fun hAT => False.elim (by have := hw1T hAT rfl; rw [hwa] at this; cases this),
        fun _ => by omega, hF3,
        ProgExec.seq hcp1 (ProgExec.seq hex1 (ProgExec.seq hexA1 (ProgExec.popEmpty hr3_3
          (ProgExec.seq hc1 (ProgExec.seq hcp2 (ProgExec.seq hexZ (ProgExec.seq hexA2 (ProgExec.seq hp4 hexFB))))))))⟩
  refine ⟨fun A x => ?_, fun x => ?_, fun x t hlt => ?_⟩
  · obtain ⟨t, tr, rFin, _, _, hF3, hex⟩ := hmain A x
    have hrun := progToMachine_runWithTrace (numRegs := 5) (outReg := 3) (p := fallbackSharpProg) hex
    rw [hF3] at hrun; exact ⟨t + 2, tr.reverse, hrun⟩
  · obtain ⟨t, tr, rFin, hfast, _, hF3, hex⟩ := hmain (fun w => w.all id) x
    have hrun := progToMachine_runWithTrace (numRegs := 5) (outReg := 3) (p := fallbackSharpProg) hex
    rw [hF3] at hrun
    exact ⟨tr.reverse, runWithTrace_mono fallbackSharpMachine (fun w => w.all id) x (hfast fun _ => rfl) hrun⟩
  · obtain ⟨t0, tr, rFin, _, hslow, _, hex⟩ := hmain (fun _ => false) x
    have hge : 2 ^ x.length ≤ t0 := hslow fun _ => rfl
    have hsliceP : CodeSlice fallbackSharpMachine 0
        (compileProg fallbackSharpProg 0 (progCodeLen fallbackSharpProg)) :=
      (codeSlice_self fallbackSharpMachine).left
    have hreach : Reaches fallbackSharpMachine (fun _ => false) (initConfig fallbackSharpMachine x)
        ⟨progCodeLen fallbackSharpProg, rFin, tr⟩ t0 := by
      simpa [initConfig, fallbackSharpMachine, progToMachine] using
        compileProg_sound (M := fallbackSharpMachine) (tr₀ := []) hsliceP hex
    exact reaches_runFrom_none_of_lt' hreach t (by omega)

end Schoning85

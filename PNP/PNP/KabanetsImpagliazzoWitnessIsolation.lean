import PNP.UniformEPrMANearMaxBounds
import PNP.WilliamsBinaryInstantiation
import PNP.BinaryBlock
import PNP.BinaryTapeCongruence

/-!
# Witness-Length Tape Isolation for Bounded `ValPolyComp` Verifiers (`NE` & `NEXP`)

This module compiles any `ValPolyComp` predicate accepting `bmPairWord x y` with witness length
`y.length < 2 ^ W(|x|)` into a genuine clocked `InBM_NE` or `InBM_NEXP` `BinaryMachine.Program`
that always halts (early-rejecting via `scanInputLoop` once `y.length ≥ 2 ^ W(|x|)`):

* `valPolyComp_with_witness_to_bm_ne`: exponential witness cap `W(n) = K * (n + 1)`.
* `valPolyComp_with_witness_to_bm_nexp`: superpolynomial witness cap `W(n) = (n + 1) ^ kw`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoWitnessIsolation

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.UniformEPrMANearMaxBounds

section WitnessTapeIsolation

open PNP.BinaryMachine
open PNP.ClockedSearch
open PNP.BinaryBlock
open PNP.BinaryTapeCongruence
open PNP.WilliamsBinaryInstantiation

private def reg0 : Fin 5 := 0
private def reg1 : Fin 5 := 1
private def reg2 : Fin 5 := 2
private def reg3 : Fin 5 := 3
private def reg4 : Fin 5 := 4

private theorem reg01 : reg0 ≠ reg1 := by decide
private theorem reg02 : reg0 ≠ reg2 := by decide
private theorem reg03 : reg0 ≠ reg3 := by decide
private theorem reg04 : reg0 ≠ reg4 := by decide
private theorem reg12 : reg1 ≠ reg2 := by decide
private theorem reg13 : reg1 ≠ reg3 := by decide
private theorem reg14 : reg1 ≠ reg4 := by decide
private theorem reg23 : reg2 ≠ reg3 := by decide
private theorem reg24 : reg2 ≠ reg4 := by decide
private theorem reg34 : reg3 ≠ reg4 := by decide

private theorem list_set_set {α : Type*} (xs : List α) (i : Nat) (a b : α) :
    (xs.set i a).set i b = xs.set i b := by
  induction xs generalizing i with
  | nil => simp [List.set]
  | cons x xs ih => cases i with | zero => simp [List.set] | succ i => simp [List.set, ih]

private theorem list_set_comm {α : Type*} (xs : List α) {i j : Nat} (hij : i ≠ j) (a b : α) :
    (xs.set i a).set j b = (xs.set j b).set i a := by
  induction xs generalizing i j with
  | nil => simp [List.set]
  | cons x xs ih =>
      cases i with
      | zero => cases j with | zero => exact absurd rfl hij | succ j => simp [List.set]
      | succ i => cases j with | zero => simp [List.set] | succ j => simp only [List.set]; congr 1; exact ih (by omega)

private theorem regsTotalLen_set_eq (regs : List (List Bool)) (i : Nat) (hi : i < regs.length)
    (w : List Bool) :
    regsTotalLen (regs.set i w) + regs[i].length = regsTotalLen regs + w.length := by
  induction regs generalizing i with
  | nil => cases hi
  | cons r rs ih =>
      cases i with
      | zero => simp [List.set, regsTotalLen]; omega
      | succ i =>
          have ih' := ih i (Nat.lt_of_succ_lt_succ hi)
          simp only [List.set, regsTotalLen, List.getElem_cons_succ] at ih' ⊢
          omega

private theorem regsTotalLen_set_cons (regs : List (List Bool)) (i : Fin 5) (hi : regs.length = 5)
    (b : Bool) :
    regsTotalLen (regs.set i.val (b :: regs[i.val]'(hi.symm ▸ i.isLt))) = regsTotalLen regs + 1 := by
  have h := regsTotalLen_set_eq regs i.val (hi.symm ▸ i.isLt) (b :: regs[i.val]'(hi.symm ▸ i.isLt))
  simp only [List.length_cons] at h; omega

private theorem regsTotalLen_set_tail (regs : List (List Bool)) (i : Fin 5) (hi : regs.length = 5) :
    regsTotalLen (regs.set i.val (regs[i.val]'(hi.symm ▸ i.isLt)).tail) ≤ regsTotalLen regs := by
  have h := regsTotalLen_set_eq regs i.val (hi.symm ▸ i.isLt) (regs[i.val]'(hi.symm ▸ i.isLt)).tail
  have hl : (regs[i.val]'(hi.symm ▸ i.isLt)).tail.length ≤ (regs[i.val]'(hi.symm ▸ i.isLt)).length := by
    cases regs[i.val]'(hi.symm ▸ i.isLt) <;> simp
  omega

/-- Push `K` `false` bits onto stack register `r`. -/
private def pushFalseK (r : Fin 5) : Nat → LStackBlock 5 1
  | 0 => .jump 0
  | K + 1 => .seq (.push r false) (pushFalseK r K)

private theorem pushFalseK_exec (r : Fin 5) (K : Nat) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (pushFalseK r K)) p base exits)
    (regs : List (List Bool)) (hlen : regs.length = 5) (M : Nat) (hM : 2 ≤ M) (R : List Symbol) :
    ∃ t ≤ K * (5 * regsTotalLen regs + 5 * K + 65) + 1, ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs M R) t
        (exits 0, stLeftTape (regs.set r.val (List.replicate K false ++ regs[r.val]'(hlen.symm ▸ r.isLt))) M' R) := by
  induction K generalizing base regs M with
  | zero =>
      refine ⟨1, by omega, M, hM, ?_⟩
      simpa only [List.replicate_zero, List.nil_append, List.set_getElem_self] using
        lstack_jump_exec (0 : Fin 1) hinst (stLeftTape regs M R)
  | succ K ih =>
      dsimp only [pushFalseK] at hinst
      have hk_pos := compileLStackBlock_pos (pushFalseK r K)
      have h1 : Installed (compileLStackBlock (.push r false : LStackBlock 5 1)) p base
          (exits1 (base + (compileLStackBlock (.push r false : LStackBlock 5 1)).len)) := by
        have := hinst.seq_left (Or.inr hk_pos)
        rwa [entry_of_pos hk_pos] at this
      have h2 := hinst.seq_right
      obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_push_exec r false h1 regs hlen M hM R
      let regs1 := regs.set r.val (false :: regs[r.val]'(hlen.symm ▸ r.isLt))
      have hlen1 : regs1.length = 5 := by simp [regs1, hlen]
      have hrt1 : regsTotalLen regs1 = regsTotalLen regs + 1 := regsTotalLen_set_cons regs r hlen false
      obtain ⟨t2, ht2, M', hM', s2⟩ := ih h2 regs1 hlen1 M1 hM1
      have hset : regs1.set r.val (List.replicate K false ++ regs1[r.val]'(hlen1.symm ▸ r.isLt)) =
          regs.set r.val (List.replicate (K + 1) false ++ regs[r.val]'(hlen.symm ▸ r.isLt)) := by
        dsimp only [regs1]
        rw [List.getElem_set_self, list_set_set, List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hset] at s2
      refine ⟨t1 + t2, ?_, M', hM', execComp s1 s2⟩
      rw [hrt1] at ht2
      have hmul : (K + 1) * (5 * regsTotalLen regs + 5 * (K + 1) + 65) =
          K * (5 * (regsTotalLen regs + 1) + 5 * K + 65) + (5 * regsTotalLen regs + 5 * (K + 1) + 65) := by
        ring
      omega

/-- Pop and discard all elements from register `r`. -/
private def drainReg (r : Fin 5) : LStackBlock 5 1 :=
  .loop (.seq3 (.pop r) (.jump 0) (.jump 1) (.jump 1))

private theorem regGetD_eq (xs : List (List Bool)) (h : xs.length = 5) (i : Fin 5) :
    xs.getD i.val [] = xs[i.val]'(by omega) := by
  have hi : i.val < xs.length := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl

private theorem drainReg_exec (r : Fin 5) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (drainReg r)) p base exits)
    (regs0 : List (List Bool)) (hlen0 : regs0.length = 5) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    ∃ t ≤ (regs0[r.val]'(hlen0.symm ▸ r.isLt)).length * (4 * regsTotalLen regs0 + 110) +
        (4 * regsTotalLen regs0 + 110), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs0 M0 R) t
        (exits 0, stLeftTape (regs0.set r.val []) M' R) := by
  let body : LStackBlock 5 2 := .seq3 (.pop r) (.jump 0) (.jump 1) (.jump 1)
  let stepB : Nat := 4 * regsTotalLen regs0 + 110
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ regs M, ∃ hlen : regs.length = 5, 2 ≤ M ∧ (regs.getD r.val []).length = k ∧
      regs.set r.val [] = regs0.set r.val [] ∧ regsTotalLen regs ≤ regsTotalLen regs0 ∧
      td = stLeftTape regs M R
  let post : TapeData → Prop := fun td => ∃ M ≥ 2, td = stLeftTape (regs0.set r.val []) M R
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨regs, M, hlen, hM, hkn, hset, hrt, htd⟩
    subst htd
    obtain ⟨hpop, _, hj1, hj2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec r hpop regs hlen M hM R
    let wr := regs[r.val]'(hlen.symm ▸ r.isLt)
    have hkn' : wr.length = n + 1 := by
      dsimp only [wr]; rw [← regGetD_eq regs hlen r]; exact hkn
    have hrt1 : regsTotalLen (regs.set r.val wr.tail) ≤ regsTotalLen regs0 :=
      le_trans (regsTotalLen_set_tail regs r hlen) hrt
    have hset1 : (regs.set r.val wr.tail).set r.val [] = regs0.set r.val [] := by
      rw [list_set_set, hset]
    have hlen1 : (regs.set r.val wr.tail).length = 5 := by simp [hlen]
    have hkn1 : ((regs.set r.val wr.tail).getD r.val []).length = n := by
      rw [regGetD_eq _ hlen1 r, List.getElem_set_self]
      cases hwr : wr with
      | nil => simp [hwr] at hkn'
      | cons _ tl => simp [hwr] at hkn'; simp [hkn']
    cases hwr : wr with
    | nil => simp [hwr] at hkn'
    | cons b tl =>
        cases b
        · simp only [wr, hwr, List.tail_cons, exits3_one] at s1
          have s2 := lstack_jump_exec (1 : Fin 2) hj1 (stLeftTape (regs.set r.val tl) M1 R)
          simp only [exits2_one] at s2
          refine ⟨t1 + 1, by omega, _, execComp (by simpa [wr, hwr] using s1) s2,
            ⟨regs.set r.val tl, M1, by simpa [hwr] using hlen1, hM1, by simpa [hwr] using hkn1,
              by simpa [hwr] using hset1, by simpa [hwr] using hrt1, rfl⟩⟩
        · simp only [wr, hwr, List.tail_cons, exits3_two] at s1
          have s2 := lstack_jump_exec (1 : Fin 2) hj2 (stLeftTape (regs.set r.val tl) M1 R)
          simp only [exits2_one] at s2
          refine ⟨t1 + 1, by omega, _, execComp (by simpa [wr, hwr] using s1) s2,
            ⟨regs.set r.val tl, M1, by simpa [hwr] using hlen1, hM1, by simpa [hwr] using hkn1,
              by simpa [hwr] using hset1, by simpa [hwr] using hrt1, rfl⟩⟩
  have hzero : ∀ t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (exits 0, t') ∧ post t' := by
    intro t hb ⟨regs, M, hlen, hM, hk0, hset, hrt, htd⟩
    subst htd
    obtain ⟨hpop, hj0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec r hpop regs hlen M hM R
    have hk0' : (regs[r.val]'(hlen.symm ▸ r.isLt)).length = 0 := by
      rw [← regGetD_eq regs hlen r]; exact hk0
    have hnil : regs[r.val]'(hlen.symm ▸ r.isLt) = [] := List.eq_nil_of_length_eq_zero hk0'
    simp only [hnil, List.tail_nil, exits3_zero] at s1
    rw [hset] at s1
    have s2 := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape (regs0.set r.val []) M1 R)
    simp only [exits2_zero] at s2
    exact ⟨t1 + 1, by omega, _, execComp s1 s2, ⟨M1, hM1, rfl⟩⟩
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tot, htot, t_end, hex, M', hM', ht_end⟩ := lstack_loop_exec body hinst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    (regs0[r.val]'(hlen0.symm ▸ r.isLt)).length (stLeftTape regs0 M0 R)
    ⟨regs0, M0, hlen0, hM0, by rw [regGetD_eq regs0 hlen0 r], rfl, Nat.le_refl _, rfl⟩
  subst ht_end
  exact ⟨tot, htot, M', hM', hex⟩

/-- Move all bits from `rSrc` onto `rDst` (`rSrc ≠ rDst`), reversing order (`regsTotalLen` constant). -/
private def moveReg (rSrc rDst : Fin 5) : LStackBlock 5 1 :=
  .loop (.seq3 (.pop rSrc) (.jump 0)
    (.seq (.push rDst false) (.jump 1))
    (.seq (.push rDst true) (.jump 1)))

private theorem moveReg_exec (rSrc rDst : Fin 5) (hne : rSrc ≠ rDst) {p : Program} {base : Nat}
    {exits : Fin 1 → Nat} (hinst : Installed (compileLStackBlock (moveReg rSrc rDst)) p base exits)
    (regs0 : List (List Bool)) (hlen0 : regs0.length = 5) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    ∃ t ≤ (regs0[rSrc.val]'(hlen0.symm ▸ rSrc.isLt)).length * (9 * regsTotalLen regs0 + 210) +
        (9 * regsTotalLen regs0 + 210), ∃ M' ≥ 2,
      let wSrc := regs0[rSrc.val]'(hlen0.symm ▸ rSrc.isLt)
      let wDst := regs0[rDst.val]'(hlen0.symm ▸ rDst.isLt)
      Executes (step p) (base, stLeftTape regs0 M0 R) t
        (exits 0, stLeftTape ((regs0.set rSrc.val []).set rDst.val (wSrc.reverse ++ wDst)) M' R) := by
  let wSrc0 := regs0[rSrc.val]'(hlen0.symm ▸ rSrc.isLt)
  let wDst0 := regs0[rDst.val]'(hlen0.symm ▸ rDst.isLt)
  let body : LStackBlock 5 2 := .seq3 (.pop rSrc) (.jump 0)
    (.seq (.push rDst false) (.jump 1)) (.seq (.push rDst true) (.jump 1))
  let stepB : Nat := 9 * regsTotalLen regs0 + 210
  have hneV : rSrc.val ≠ rDst.val := fun h => hne (Fin.ext h)
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ regs M, regs.length = 5 ∧ 2 ≤ M ∧ (regs.getD rSrc.val []).length = k ∧
      regsTotalLen regs ≤ regsTotalLen regs0 ∧
      ((regs.set rSrc.val []).set rDst.val
        ((regs.getD rSrc.val []).reverse ++ regs.getD rDst.val []) =
        (regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0)) ∧
      td = stLeftTape regs M R
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2, td = stLeftTape ((regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0)) M R
  have stepBranch : ∀ (b : Bool) (regs : List (List Bool)) (M : Nat) (hlen : regs.length = 5) (hM : 2 ≤ M)
      {tl : List Bool} (hrw : regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt) = b :: tl) (baseB : Nat)
      (hb : Installed (compileLStackBlock (.seq (.push rDst b) (.jump 1))) p baseB (exits2 (exits 0) base))
      (hrt : regsTotalLen regs ≤ regsTotalLen regs0)
      (heq : ((regs.set rSrc.val []).set rDst.val
          ((regs.getD rSrc.val []).reverse ++ regs.getD rDst.val [])) =
          (regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0)),
      ∃ t2 ≤ 5 * regsTotalLen regs0 + 100, ∃ M2 ≥ 2,
        let regs1 := regs.set rSrc.val tl
        let regs2 := regs1.set rDst.val (b :: regs1[rDst.val]'(by simp [regs1, hlen]))
        Executes (step p) (baseB, stLeftTape regs1 M R) t2 (base, stLeftTape regs2 M2 R) ∧
          regs2.length = 5 ∧ regsTotalLen regs2 ≤ regsTotalLen regs0 ∧
          (regs2.getD rSrc.val []).length = tl.length ∧
          ((regs2.set rSrc.val []).set rDst.val
            ((regs2.getD rSrc.val []).reverse ++ regs2.getD rDst.val []) =
            (regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0)) := by
    intro b regs M hlen hM tl hrw baseB hb hrt heq
    have h1 := hb.seq_left (Or.inr (compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)))
    rw [entry_of_pos (compileLStackBlock_pos (.jump 1 : LStackBlock 5 2))] at h1
    let regs1 := regs.set rSrc.val tl
    have hlen1 : regs1.length = 5 := by simp [regs1, hlen]
    have hrt1 : regsTotalLen regs1 + 1 = regsTotalLen regs := by
      have htmp := regsTotalLen_set_eq regs rSrc.val (hlen.symm ▸ rSrc.isLt) tl
      rw [hrw] at htmp; simp only [List.length_cons] at htmp
      dsimp only [regs1]; omega
    obtain ⟨tPush, htPush, M2, hM2, sPush⟩ := lstack_push_exec rDst b h1 regs1 hlen1 M hM R
    let regs2 := regs1.set rDst.val (b :: regs1[rDst.val]'(hlen1.symm ▸ rDst.isLt))
    have sJmp := lstack_jump_exec (1 : Fin 2) hb.seq_right (stLeftTape regs2 M2 R)
    simp only [exits2_one] at sJmp
    have hrt2 : regsTotalLen regs2 ≤ regsTotalLen regs0 := by
      have htmp := regsTotalLen_set_cons regs1 rDst hlen1 b
      dsimp only [regs2]; omega
    have hlen2 : regs2.length = 5 := by simp [regs2, regs1, hlen]
    have hsrc2 : regs2.getD rSrc.val [] = tl := by
      rw [regGetD_eq _ hlen2 rSrc]; dsimp only [regs2, regs1]
      rw [List.getElem_set_ne (h := hneV.symm) (hj := by simp [regs1, hlen]),
        List.getElem_set_self (h := by simp [hlen])]
    have hdst2 : regs2.getD rDst.val [] = b :: regs.getD rDst.val [] := by
      rw [regGetD_eq _ hlen2 rDst, regGetD_eq _ hlen rDst]; dsimp only [regs2, regs1]
      rw [List.getElem_set_self (h := by simp [regs1, hlen]),
        List.getElem_set_ne (h := hneV) (hj := by simp [hlen])]
    have hset2 : (regs2.set rSrc.val []).set rDst.val
        ((regs2.getD rSrc.val []).reverse ++ regs2.getD rDst.val []) =
        (regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0) := by
      rw [hsrc2, hdst2]
      have hcomm1 : (regs2.set rSrc.val []) = ((regs.set rSrc.val []).set rDst.val
          (b :: regs.getD rDst.val [])) := by
        dsimp only [regs2, regs1]
        rw [list_set_comm _ hneV.symm, list_set_set,
          List.getElem_set_ne (h := hneV) (hj := by simp [hlen]), ← regGetD_eq regs hlen rDst]
      rw [hcomm1, list_set_set, ← heq, regGetD_eq regs hlen rSrc, hrw,
        List.reverse_cons, List.append_assoc, List.singleton_append]
    have hrt1' : regsTotalLen regs1 ≤ regsTotalLen regs0 := by omega
    exact ⟨tPush + 1, by omega, M2, hM2, execComp sPush sJmp, hlen2, hrt2, by rw [hsrc2], hset2⟩
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨regs, M, hlen, hM, hkn, hrt, heq, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec rSrc hpop regs hlen M hM R
    have hkn' : (regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt)).length = n + 1 := by
      rw [← regGetD_eq regs hlen rSrc]; exact hkn
    cases hrw : regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt) with
    | nil => simp [hrw] at hkn'
    | cons b tl =>
        have htl : tl.length = n := by simp [hrw] at hkn'; omega
        cases b
        · simp only [hrw, List.tail_cons, exits3_one] at s1
          obtain ⟨t2, ht2, M2, hM2, s2, hl2, hrt2, hs2, hset2⟩ :=
            stepBranch false regs M1 hlen hM1 hrw _ hc1 hrt heq
          exact ⟨t1 + t2, by omega, _, execComp (by simpa [hrw] using s1) s2,
            ⟨_, M2, hl2, hM2, by rw [hs2, htl], hrt2, hset2, rfl⟩⟩
        · simp only [hrw, List.tail_cons, exits3_two] at s1
          obtain ⟨t2, ht2, M2, hM2, s2, hl2, hrt2, hs2, hset2⟩ :=
            stepBranch true regs M1 hlen hM1 hrw _ hc2 hrt heq
          exact ⟨t1 + t2, by omega, _, execComp (by simpa [hrw] using s1) s2,
            ⟨_, M2, hl2, hM2, by rw [hs2, htl], hrt2, hset2, rfl⟩⟩
  have hzero : ∀ t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (exits 0, t') ∧ post t' := by
    intro t hb ⟨regs, M, hlen, hM, hk0, hrt, heq, htd⟩
    subst htd
    obtain ⟨hpop, hj0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec rSrc hpop regs hlen M hM R
    have hk0' : (regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt)).length = 0 := by
      rw [← regGetD_eq regs hlen rSrc]; exact hk0
    have hnil : regs[rSrc.val]'(hlen.symm ▸ rSrc.isLt) = [] := List.eq_nil_of_length_eq_zero hk0'
    simp only [hnil, List.tail_nil, exits3_zero] at s1
    have hdone : regs.set rSrc.val [] =
        (regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0) := by
      have hself : (regs.set rSrc.val []).set rDst.val (regs.getD rDst.val []) = regs.set rSrc.val [] := by
        rw [regGetD_eq regs hlen rDst, ← List.getElem_set_ne (h := hneV) (hj := by simp [hlen]),
          List.set_getElem_self]
      rw [← hself, ← heq, regGetD_eq regs hlen rSrc, hnil, List.reverse_nil, List.nil_append]
    rw [hdone] at s1
    have s2 := lstack_jump_exec (0 : Fin 2) hj0
      (stLeftTape ((regs0.set rSrc.val []).set rDst.val (wSrc0.reverse ++ wDst0)) M1 R)
    simp only [exits2_zero] at s2
    exact ⟨t1 + 1, by omega, _, execComp s1 s2, ⟨M1, hM1, rfl⟩⟩
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tot, htot, t_end, hex, M', hM', ht_end⟩ := lstack_loop_exec body hinst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    wSrc0.length (stLeftTape regs0 M0 R)
    ⟨regs0, M0, hlen0, hM0, by rw [regGetD_eq regs0 hlen0 rSrc],
      Nat.le_refl _, by rw [regGetD_eq regs0 hlen0 rSrc, regGetD_eq regs0 hlen0 rDst], rfl⟩
  subst ht_end
  exact ⟨tot, htot, M', hM', hex⟩

/-- Copy unary `false`s from `reg1` into `reg4`, preserving `reg1` via `reg3`. -/
private def copyReg1ToReg4 : LStackBlock 5 1 :=
  .seq
    (.loop (.seq3 (.pop reg1) (.jump 0)
      (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1)))
      (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1)))))
    (moveReg reg3 reg1)

private theorem copyReg1ToReg4_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock copyReg1ToReg4) p base exits)
    (w0 w1 w2 w4 : List Bool) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    let regs0 : List (List Bool) := [w0, w1, w2, [], w4]
    ∃ t ≤ (w1.length + 1) * (24 * (regsTotalLen regs0 + w1.length) + 460), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape regs0 M0 R) t
        (exits 0, stLeftTape [w0, List.replicate w1.length false, w2, [],
          List.replicate w1.length false ++ w4] M' R) := by
  intro regs0
  let loopB : LStackBlock 5 1 := .loop (.seq3 (.pop reg1) (.jump 0)
    (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1)))
    (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1))))
  let body : LStackBlock 5 2 := .seq3 (.pop reg1) (.jump 0)
    (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1)))
    (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1)))
  let L0 := regsTotalLen regs0 + w1.length
  let stepB : Nat := 14 * L0 + 250
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ (u1 u3 u4 : List Bool) (M : Nat), 2 ≤ M ∧ u1.length = k ∧
      u1.length + u3.length = w1.length ∧ u4 = List.replicate u3.length false ++ w4 ∧
      u3 = List.replicate u3.length false ∧
      td = stLeftTape [w0, u1, w2, u3, u4] M R
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2, td = stLeftTape [w0, [], w2, List.replicate w1.length false,
      List.replicate w1.length false ++ w4] M R
  have hL_lt : ∀ (u1 u3 u4 : List Bool), u1.length + u3.length = w1.length →
      u4 = List.replicate u3.length false ++ w4 →
      regsTotalLen [w0, u1, w2, u3, u4] ≤ L0 := by
    intro u1 u3 u4 hu13 hu4
    have hu4l : u4.length = u3.length + w4.length := by rw [hu4, List.length_append, List.length_replicate]
    simp only [L0, regs0, regsTotalLen, List.length_nil] at *
    omega
  have stepArm : ∀ (u1 u3 u4 : List Bool) (M : Nat) (b : Bool) (tl : List Bool) (baseB : Nat),
      2 ≤ M → u1 = b :: tl → u1.length + u3.length = w1.length →
      u4 = List.replicate u3.length false ++ w4 → u3 = List.replicate u3.length false →
      Installed (compileLStackBlock (.seq (.push reg3 false) (.seq (.push reg4 false) (.jump 1))))
        p baseB (exits2 (base + (compileLStackBlock loopB).len) base) →
      ∃ t2 ≤ 10 * L0 + 140, ∃ M2 ≥ 2,
        Executes (step p) (baseB, stLeftTape [w0, tl, w2, u3, u4] M R) t2
          (base, stLeftTape [w0, tl, w2, false :: u3, false :: u4] M2 R) := by
    intro u1 u3 u4 M b tl baseB hM hu1 hu13 hu4 hu3 hb
    have hPos1 := compileLStackBlock_pos (.seq (.push reg4 false) (.jump 1) : LStackBlock 5 2)
    have hPos2 := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
    have h1 := hb.seq_left (Or.inr hPos1); rw [entry_of_pos hPos1] at h1
    have h2 := hb.seq_right.seq_left (Or.inr hPos2); rw [entry_of_pos hPos2] at h2
    have h3 := hb.seq_right.seq_right
    let regsA : List (List Bool) := [w0, tl, w2, u3, u4]
    have hlA : regsA.length = 5 := rfl
    have hrtA : regsTotalLen regsA ≤ L0 := by
      have := hL_lt u1 u3 u4 hu13 hu4
      have : tl.length ≤ u1.length := by rw [hu1]; simp
      simp only [regsA, regsTotalLen] at *; omega
    obtain ⟨tA, htA, MA, hMA, sA⟩ := lstack_push_exec reg3 false h1 regsA hlA M hM R
    let regsB : List (List Bool) := [w0, tl, w2, false :: u3, u4]
    have hsetA : regsA.set reg3.val (false :: regsA[reg3.val]'(hlA.symm ▸ reg3.isLt)) = regsB := rfl
    rw [hsetA] at sA
    have hlB : regsB.length = 5 := rfl
    have hrtB : regsTotalLen regsB ≤ L0 := by
      have h13 : tl.length + (u3.length + 1) = w1.length := by rw [hu1] at hu13; simp at hu13; omega
      have : regsTotalLen [w0, tl, w2, false :: u3, u4] ≤ L0 := by
        have := hL_lt u1 u3 u4 hu13 hu4
        have hu1l : u1.length = tl.length + 1 := by rw [hu1]; simp
        simp only [regsTotalLen, List.length_cons] at *; omega
      exact this
    obtain ⟨tB, htB, M2, hM2, sB⟩ := lstack_push_exec reg4 false h2 regsB hlB MA hMA R
    have hsetB : regsB.set reg4.val (false :: regsB[reg4.val]'(hlB.symm ▸ reg4.isLt)) =
        [w0, tl, w2, false :: u3, false :: u4] := rfl
    rw [hsetB] at sB
    have sJ := lstack_jump_exec (1 : Fin 2) h3 (stLeftTape [w0, tl, w2, false :: u3, false :: u4] M2 R)
    simp only [exits2_one] at sJ
    rw [exits1_app] at sA sB
    exact ⟨tA + (tB + 1), by omega, M2, hM2, execComp sA (execComp sB sJ)⟩
  have hloop_inst := hinst.seq_left (Or.inr (compileLStackBlock_pos (moveReg reg3 reg1)))
  rw [entry_of_pos (compileLStackBlock_pos (moveReg reg3 reg1))] at hloop_inst
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨u1, u3, u4, M, hM, hk, hu13, hu4, hu3, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    let regsA : List (List Bool) := [w0, u1, w2, u3, u4]
    have hlA : regsA.length = 5 := rfl
    have hrtA : regsTotalLen regsA ≤ L0 := hL_lt u1 u3 u4 hu13 hu4
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg1 hpop regsA hlA M hM R
    cases hu1 : u1 with
    | nil => simp [hu1] at hk
    | cons b tl =>
        have htl : tl.length = n := by simp [hu1] at hk; omega
        have hu13' : tl.length + (false :: u3).length = w1.length := by
          rw [hu1] at hu13; simp at hu13 ⊢; omega
        have hu3' : false :: u3 = List.replicate (false :: u3).length false := by
          simp only [List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) hu3
        have hu4' : false :: u4 = List.replicate (false :: u3).length false ++ w4 := by
          simp only [List.length_cons, List.replicate_succ, List.cons_append]; exact congrArg (false :: ·) hu4
        cases b
        · simp only [regsA, reg1, hu1, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_one] at s1
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := stepArm u1 u3 u4 M1 false tl _ hM1 hu1 hu13 hu4 hu3 hc1
          exact ⟨t1 + t2, by omega, _, execComp s1 s2,
            ⟨tl, false :: u3, false :: u4, M2, hM2, htl, hu13', hu4', hu3', rfl⟩⟩
        · simp only [regsA, reg1, hu1, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_two] at s1
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := stepArm u1 u3 u4 M1 true tl _ hM1 hu1 hu13 hu4 hu3 hc2
          exact ⟨t1 + t2, by omega, _, execComp s1 s2,
            ⟨tl, false :: u3, false :: u4, M2, hM2, htl, hu13', hu4', hu3', rfl⟩⟩
  have hzero : ∀ t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT
        (base + (compileLStackBlock loopB).len, t') ∧ post t' := by
    intro t hb ⟨u1, u3, u4, M, hM, hk0, hu13, hu4, hu3, htd⟩
    subst htd
    obtain ⟨hpop, hj0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hnil : u1 = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    let regsA : List (List Bool) := [w0, [], w2, u3, u4]
    have hlA : regsA.length = 5 := rfl
    have hrtA : regsTotalLen regsA ≤ L0 := hL_lt [] u3 u4 hu13 hu4
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg1 hpop regsA hlA M hM R
    have hu3l : u3.length = w1.length := by simp at hu13; exact hu13
    have hu3eq : u3 = List.replicate w1.length false := by rw [← hu3l]; exact hu3
    have hu4eq : u4 = List.replicate w1.length false ++ w4 := by rw [← hu3l]; exact hu4
    simp only [regsA, reg1, List.getElem_cons_succ, List.getElem_cons_zero,
      List.tail_nil, List.set, exits3_zero] at s1
    have s2 := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape [w0, [], w2, u3, u4] M1 R)
    simp only [exits2_zero] at s2
    exact ⟨t1 + 1, by omega, _, execComp s1 s2, ⟨M1, hM1, by rw [hu3eq, hu4eq]⟩⟩
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tL, htL, t_mid, hexL, M1, hM1, ht_mid⟩ := lstack_loop_exec body hloop_inst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    w1.length (stLeftTape regs0 M0 R)
    ⟨w1, [], w4, M0, hM0, rfl, by simp, rfl, rfl, rfl⟩
  subst ht_mid
  let regsMid : List (List Bool) :=
    [w0, [], w2, List.replicate w1.length false, List.replicate w1.length false ++ w4]
  have hM_right := hinst.seq_right
  obtain ⟨tM, htM, M', hM', sM⟩ := moveReg_exec reg3 reg1 reg13.symm hM_right regsMid rfl M1 hM1 R
  have sM' : Executes (step p)
      (base + (compileLStackBlock loopB).len, stLeftTape regsMid M1 R) tM
      (exits 0, stLeftTape ((regsMid.set reg3.val []).set reg1.val
        ((regsMid[reg3.val]'(by simp [regsMid, reg3])).reverse ++
          regsMid[reg1.val]'(by simp [regsMid, reg1]))) M' R) := sM
  have hregsOut :
      ((regsMid.set reg3.val []).set reg1.val
        ((regsMid[reg3.val]'(by simp [regsMid, reg3])).reverse ++
          regsMid[reg1.val]'(by simp [regsMid, reg1]))) =
      [w0, List.replicate w1.length false, w2, [], List.replicate w1.length false ++ w4] := by
    simp [regsMid, reg1, reg3, List.reverse_replicate]
  rw [hregsOut] at sM'
  have hrtMid : regsTotalLen regsMid ≤ L0 := by
    simp only [regsMid, regsTotalLen, regs0, L0, List.length_nil, List.length_append,
      List.length_replicate]; omega
  refine ⟨tL + tM, ?_, M', hM', execComp hexL sM'⟩
  have htL' : tL ≤ (w1.length + 1) * (14 * L0 + 250) := by
    simpa only [stepB, Nat.succ_mul] using htL
  have htM' : tM ≤ (w1.length + 1) * (9 * L0 + 210) := by
    have htM0 : tM ≤ w1.length * (9 * regsTotalLen regsMid + 210) + (9 * regsTotalLen regsMid + 210) := by
      simpa [regsMid, reg3] using htM
    have hmul : w1.length * (9 * regsTotalLen regsMid + 210) + (9 * regsTotalLen regsMid + 210) ≤
        (w1.length + 1) * (9 * L0 + 210) := by nlinarith
    exact le_trans htM0 hmul
  calc tL + tM ≤ (w1.length + 1) * (14 * L0 + 250) + (w1.length + 1) * (9 * L0 + 210) :=
        Nat.add_le_add htL' htM'
    _ = (w1.length + 1) * (23 * L0 + 460) := by ring
    _ ≤ (w1.length + 1) * (24 * L0 + 460) := Nat.mul_le_mul_left _ (by omega)

/-- Multiply unary `reg2` by unary `reg1` using `reg3, reg4`, leaving `reg1` unchanged. -/
private def mulReg2ByReg1 : LStackBlock 5 1 :=
  .seq
    (.loop (.seq3 (.pop reg2) (.jump 0)
      (.seq copyReg1ToReg4 (.jump 1))
      (.seq copyReg1ToReg4 (.jump 1))))
    (moveReg reg4 reg2)

private theorem mulReg2ByReg1_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock mulReg2ByReg1) p base exits)
    (w0 : List Bool) (m a : Nat) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    let w1 := List.replicate m false
    let w2 := List.replicate a false
    let L0 := regsTotalLen [w0, w1, w2, [], []] + a * m + m
    ∃ t ≤ (a + 1) * (m + 1) * (38 * L0 + 790), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape [w0, w1, w2, [], []] M0 R) t
        (exits 0, stLeftTape [w0, w1, List.replicate (a * m) false, [], []] M' R) := by
  intro w1 w2 L0
  let loopB : LStackBlock 5 1 := .loop (.seq3 (.pop reg2) (.jump 0)
    (.seq copyReg1ToReg4 (.jump 1))
    (.seq copyReg1ToReg4 (.jump 1)))
  let body : LStackBlock 5 2 := .seq3 (.pop reg2) (.jump 0)
    (.seq copyReg1ToReg4 (.jump 1)) (.seq copyReg1ToReg4 (.jump 1))
  let stepB : Nat := (m + 1) * (29 * L0 + 580)
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ u2 u4 M, 2 ≤ M ∧ u2.length = k ∧ u2.length ≤ a ∧ u2.length * m + u4.length = a * m ∧
      u4 = List.replicate u4.length false ∧ td = stLeftTape [w0, w1, u2, [], u4] M R
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2, td = stLeftTape [w0, w1, [], [], List.replicate (a * m) false] M R
  have hL_lt : ∀ (u2 u4 : List Bool), u2.length * m + u4.length ≤ a * m → u2.length ≤ a →
      regsTotalLen [w0, w1, u2, [], u4] + m ≤ L0 := by
    intro u2 u4 hm hu
    simp only [regsTotalLen, w1, w2, L0, List.length_nil, List.length_replicate]; omega
  have stepArm : ∀ (u2 u4 : List Bool) (M : Nat) (b : Bool) (tl : List Bool) (baseB : Nat),
      2 ≤ M → u2 = b :: tl → u2.length * m + u4.length = a * m → u2.length ≤ a →
      u4 = List.replicate u4.length false →
      Installed (compileLStackBlock (.seq copyReg1ToReg4 (.jump 1))) p baseB
        (exits2 (base + (compileLStackBlock loopB).len) base) →
      ∃ t2 ≤ (m + 1) * (24 * L0 + 462), ∃ M2 ≥ 2,
        Executes (step p) (baseB, stLeftTape [w0, w1, tl, [], u4] M R) t2
          (base, stLeftTape [w0, w1, tl, [], List.replicate m false ++ u4] M2 R) := by
    intro u2 u4 M b tl baseB hM hu2 hprod hua hu4 hb
    have hPos := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
    have h1 := hb.seq_left (Or.inr hPos); rw [entry_of_pos hPos] at h1
    have h2 := hb.seq_right
    have hrt : regsTotalLen [w0, List.replicate m false, tl, [], u4] + m ≤ L0 := by
      have : tl.length * m + u4.length ≤ a * m := by
        rw [hu2, List.length_cons] at hprod; nlinarith
      have : tl.length ≤ a := by rw [hu2] at hua; simp at hua; omega
      simpa only [w1] using hL_lt tl u4 ‹_› ‹_›
    obtain ⟨tC, htC, M2, hM2, sC⟩ := copyReg1ToReg4_exec h1 w0 w1 tl u4 M hM R
    simp only [w1, List.length_replicate] at htC sC
    have sJ := lstack_jump_exec (1 : Fin 2) h2
      (stLeftTape [w0, List.replicate m false, tl, [], List.replicate m false ++ u4] M2 R)
    simp only [exits2_one, exits1_app] at sC sJ
    have hbdC : tC ≤ (m + 1) * (24 * L0 + 460) := by
      have hsub : 24 * (regsTotalLen [w0, List.replicate m false, tl, [], u4] + m) + 460 ≤
          24 * L0 + 460 := by omega
      exact le_trans htC (Nat.mul_le_mul_left _ hsub)
    exact ⟨tC + 1, by nlinarith, M2, hM2, execComp sC sJ⟩
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨u2, u4, M, hM, hk, hua, hprod, hu4, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    let regsA : List (List Bool) := [w0, w1, u2, [], u4]
    have hrtA : regsTotalLen regsA ≤ L0 := by
      have := hL_lt u2 u4 (by omega) hua
      simp only [regsA] at *; omega
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg2 hpop regsA rfl M hM R
    have ht1' : t1 ≤ 4 * L0 + 115 := by omega
    cases hu2 : u2 with
    | nil => simp [hu2] at hk
    | cons b tl =>
        have htl : tl.length = n := by simp [hu2] at hk; omega
        have htl_a : tl.length ≤ a := by rw [hu2] at hua; simp at hua; omega
        have hprod' : tl.length * m + (List.replicate m false ++ u4).length = a * m := by
          rw [hu2, List.length_cons] at hprod
          simp only [List.length_append, List.length_replicate]; nlinarith
        have hu4' : List.replicate m false ++ u4 =
            List.replicate (List.replicate m false ++ u4).length false := by
          rw [hu4]; simp [← List.replicate_add]
        have ht1m : t1 ≤ (m + 1) * (4 * L0 + 115) := by nlinarith
        cases b
        · simp only [regsA, reg2, hu2, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_one] at s1
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := stepArm u2 u4 M1 false tl _ hM1 hu2 hprod hua hu4 hc1
          refine ⟨t1 + t2, ?_, _, execComp s1 s2, ⟨tl, _, M2, hM2, htl, htl_a, hprod', hu4', rfl⟩⟩
          calc t1 + t2 ≤ (m + 1) * (4 * L0 + 115) + (m + 1) * (24 * L0 + 462) := Nat.add_le_add ht1m ht2
            _ = (m + 1) * (28 * L0 + 577) := by ring
            _ ≤ stepB := Nat.mul_le_mul_left _ (by omega)
        · simp only [regsA, reg2, hu2, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_two] at s1
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := stepArm u2 u4 M1 true tl _ hM1 hu2 hprod hua hu4 hc2
          refine ⟨t1 + t2, ?_, _, execComp s1 s2, ⟨tl, _, M2, hM2, htl, htl_a, hprod', hu4', rfl⟩⟩
          calc t1 + t2 ≤ (m + 1) * (4 * L0 + 115) + (m + 1) * (24 * L0 + 462) := Nat.add_le_add ht1m ht2
            _ = (m + 1) * (28 * L0 + 577) := by ring
            _ ≤ stepB := Nat.mul_le_mul_left _ (by omega)
  have hzero : ∀ t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT
        (base + (compileLStackBlock loopB).len, t') ∧ post t' := by
    intro t hb ⟨u2, u4, M, hM, hk0, _hua, hprod, hu4, htd⟩
    subst htd
    obtain ⟨hpop, hj0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hnil : u2 = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    let regsA : List (List Bool) := [w0, w1, [], [], u4]
    have hrtA : regsTotalLen regsA ≤ L0 := by
      have := hL_lt [] u4 (by simpa using hprod.le) (Nat.zero_le _)
      simp only [regsA] at *; omega
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg2 hpop regsA rfl M hM R
    simp only [regsA, reg2, List.getElem_cons_succ, List.getElem_cons_zero,
      List.tail_nil, List.set, exits3_zero] at s1
    have s2 := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape [w0, w1, [], [], u4] M1 R)
    simp only [exits2_zero] at s2
    have hu4eq : u4 = List.replicate (a * m) false := by
      have hu4len : u4.length = a * m := by simp at hprod; exact hprod
      rw [← hu4len]; exact hu4
    have h4L : 4 * L0 + 115 + 1 ≤ (m + 1) * (29 * L0 + 580) := by
      calc 4 * L0 + 116 ≤ 29 * L0 + 580 := by omega
        _ = 1 * (29 * L0 + 580) := (Nat.one_mul _).symm
        _ ≤ (m + 1) * (29 * L0 + 580) := Nat.mul_le_mul_right _ (by omega)
    exact ⟨t1 + 1, by omega, _, execComp s1 s2, ⟨M1, hM1, by rw [hu4eq]⟩⟩
  have hloop_inst := hinst.seq_left (Or.inr (compileLStackBlock_pos (moveReg reg4 reg2)))
  rw [entry_of_pos (compileLStackBlock_pos (moveReg reg4 reg2))] at hloop_inst
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tL, htL, t_mid, hexL, M1, hM1, ht_mid⟩ := lstack_loop_exec body hloop_inst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    a (stLeftTape [w0, w1, w2, [], []] M0 R)
    ⟨w2, [], M0, hM0, by simp [w2], by simp [w2], by simp [w2], rfl, rfl⟩
  subst ht_mid
  let regsMid : List (List Bool) := [w0, w1, [], [], List.replicate (a * m) false]
  obtain ⟨tM, htM, M', hM', sM⟩ := moveReg_exec reg4 reg2 reg24.symm hinst.seq_right regsMid rfl M1 hM1 R
  have sM' : Executes (step p) (base + (compileLStackBlock loopB).len, stLeftTape regsMid M1 R) tM
      (exits 0, stLeftTape ((regsMid.set reg4.val []).set reg2.val
        ((regsMid[reg4.val]'(by simp [regsMid, reg4])).reverse ++
          regsMid[reg2.val]'(by simp [regsMid, reg2]))) M' R) := sM
  have hregsOut :
      ((regsMid.set reg4.val []).set reg2.val
        ((regsMid[reg4.val]'(by simp [regsMid, reg4])).reverse ++
          regsMid[reg2.val]'(by simp [regsMid, reg2]))) =
      [w0, w1, List.replicate (a * m) false, [], []] := by
    simp [regsMid, reg2, reg4, List.reverse_replicate]
  rw [hregsOut] at sM'
  have hrtMid : regsTotalLen regsMid ≤ L0 := by
    simp only [regsMid, regsTotalLen, w1, w2, L0, List.length_nil, List.length_replicate]; omega
  have htM0 : tM ≤ (a * m) * (9 * regsTotalLen regsMid + 210) + (9 * regsTotalLen regsMid + 210) := by
    simpa [regsMid, reg4] using htM
  refine ⟨tL + tM, ?_, M', hM', execComp hexL sM'⟩
  have htL' : tL ≤ (a + 1) * stepB := by simpa only [Nat.succ_mul] using htL
  have htM' : tM ≤ (a * m + 1) * (9 * L0 + 210) := by
    have h9 : (a * m) * (9 * regsTotalLen regsMid + 210) ≤ (a * m) * (9 * L0 + 210) :=
      Nat.mul_le_mul_left _ (by omega)
    have h9b : 9 * regsTotalLen regsMid + 210 ≤ 9 * L0 + 210 := by omega
    calc tM ≤ (a * m) * (9 * regsTotalLen regsMid + 210) + (9 * regsTotalLen regsMid + 210) := htM0
      _ ≤ (a * m) * (9 * L0 + 210) + (9 * L0 + 210) := Nat.add_le_add h9 h9b
      _ = (a * m + 1) * (9 * L0 + 210) := by ring
  have ham : a * m + 1 ≤ (a + 1) * (m + 1) := by
    calc a * m + 1 ≤ a * m + a + m + 1 := by omega
      _ = (a + 1) * (m + 1) := by ring
  have htM'' : tM ≤ (a + 1) * (m + 1) * (9 * L0 + 210) :=
    le_trans htM' (Nat.mul_le_mul_right _ ham)
  calc tL + tM ≤ (a + 1) * ((m + 1) * (29 * L0 + 580)) + (a + 1) * (m + 1) * (9 * L0 + 210) :=
        Nat.add_le_add htL' htM''
    _ = (a + 1) * (m + 1) * (38 * L0 + 790) := by ring

/-- Helper loop block for `powUnaryCtr`. -/
private def powUnaryLoop : Nat → LStackBlock 5 1
  | 0 => drainReg reg1
  | k + 1 => .seq mulReg2ByReg1 (powUnaryLoop k)

private theorem powUnaryLoop_exec (k : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (powUnaryLoop k)) p base exits)
    (w0 : List Bool) (m a : Nat) (hm : 1 ≤ m) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    let L := w0.length + 2 * m + 2 * (a * m ^ k)
    ∃ t ≤ (k + 1) * (a * m ^ k + 1) * (m + 1) * (38 * L + 790), ∃ M' ≥ 2,
      Executes (step p)
        (base, stLeftTape [w0, List.replicate m false, List.replicate a false, [], []] M0 R) t
        (exits 0, stLeftTape [w0, [], List.replicate (a * m ^ k) false, [], []] M' R) := by
  induction k generalizing base a M0 with
  | zero =>
      intro L
      obtain ⟨t, ht, M', hM', s⟩ := drainReg_exec reg1 hinst
        [w0, List.replicate m false, List.replicate a false, [], []] rfl M0 hM0 R
      simp only [reg1, List.getElem_cons_succ, List.getElem_cons_zero, List.length_replicate,
        List.set, regsTotalLen, List.length_nil] at ht s
      refine ⟨t, ?_, M', hM', by simpa only [Nat.pow_zero, Nat.mul_one] using s⟩
      have ht' : t ≤ (m + 1) * (4 * (w0.length + m + a) + 110) := by
        have ht0 : t ≤ m * (4 * (w0.length + (m + (a + (0 + (0 + 0))))) + 110) +
              (4 * (w0.length + (m + (a + (0 + (0 + 0))))) + 110) := by simpa using ht
        calc t ≤ m * (4 * (w0.length + (m + (a + (0 + (0 + 0))))) + 110) +
              (4 * (w0.length + (m + (a + (0 + (0 + 0))))) + 110) := ht0
          _ = (m + 1) * (4 * (w0.length + m + a) + 110) := by ring
      have hL_eq : L = w0.length + 2 * m + 2 * a := by simp [L]
      have h4L : 4 * (w0.length + m + a) + 110 ≤ 38 * L + 790 := by omega
      have h1a : 1 ≤ (0 + 1) * (a * m ^ 0 + 1) := by simp
      calc t ≤ 1 * (m + 1) * (4 * (w0.length + m + a) + 110) := by simpa only [Nat.one_mul] using ht'
        _ ≤ (0 + 1) * (a * m ^ 0 + 1) * (m + 1) * (38 * L + 790) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1a) h4L
  | succ k ih =>
      intro L
      dsimp only [powUnaryLoop] at hinst
      have hpos := compileLStackBlock_pos (powUnaryLoop k)
      have h1 := hinst.seq_left (Or.inr hpos); rw [entry_of_pos hpos] at h1
      have h2 := hinst.seq_right
      obtain ⟨t1, ht1, M1, hM1, s1⟩ := mulReg2ByReg1_exec h1 w0 m a M0 hM0 R
      obtain ⟨t2, ht2, M', hM', s2⟩ := ih h2 (a * m) M1 hM1
      simp only [exits1_app] at s1
      have hpow : (a * m) * m ^ k = a * m ^ (k + 1) := by rw [Nat.pow_succ]; ring
      rw [hpow] at s2 ht2
      refine ⟨t1 + t2, ?_, M', hM', execComp s1 s2⟩
      have hmk : 1 ≤ m ^ k := Nat.one_le_pow k m hm
      have ha_le : a ≤ a * m ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith [Nat.mul_le_mul_left a (show 1 ≤ m ^ k * m by nlinarith)]
      have ham_le : a * m ≤ a * m ^ (k + 1) := by
        rw [Nat.pow_succ]; nlinarith [Nat.mul_le_mul_left (a * m) hmk]
      have hL1 : regsTotalLen [w0, List.replicate m false, List.replicate a false, [], []] + a * m + m ≤ L := by
        simp only [regsTotalLen, List.length_replicate, List.length_nil, L]; omega
      have hL2 : w0.length + 2 * m + 2 * (a * m ^ (k + 1)) = L := rfl
      have ht1' : t1 ≤ (a * m ^ (k + 1) + 1) * (m + 1) * (38 * L + 790) := by
        have h1a : a + 1 ≤ a * m ^ (k + 1) + 1 := Nat.add_le_add_right ha_le 1
        have h1b : 38 * (regsTotalLen [w0, List.replicate m false, List.replicate a false, [], []] + a * m + m) + 790 ≤
            38 * L + 790 := by omega
        calc t1 ≤ (a + 1) * (m + 1) *
              (38 * (regsTotalLen [w0, List.replicate m false, List.replicate a false, [], []] +
                a * m + m) + 790) := ht1
          _ ≤ (a * m ^ (k + 1) + 1) * (m + 1) * (38 * L + 790) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1a) h1b
      rw [hL2] at ht2
      calc t1 + t2 ≤ (a * m ^ (k + 1) + 1) * (m + 1) * (38 * L + 790) +
            (k + 1) * (a * m ^ (k + 1) + 1) * (m + 1) * (38 * L + 790) := Nat.add_le_add ht1' ht2
        _ = (k + 2) * (a * m ^ (k + 1) + 1) * (m + 1) * (38 * L + 790) := by ring

/-- Compute `reg2 := false ^ ((reg1.length) ^ k)` (and clear `reg1`) from `reg1 = false ^ (n + 1)`, `reg2 = []`. -/
private def powUnaryCtr (k : Nat) : LStackBlock 5 1 :=
  .seq (.push reg2 false) (powUnaryLoop k)

private theorem powUnaryCtr_exec (k : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (powUnaryCtr k)) p base exits)
    (w0 : List Bool) (m : Nat) (hm : 1 ≤ m) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    let L := w0.length + 2 * m + 2 * m ^ k
    ∃ t ≤ (k + 2) * (m ^ k + 1) * (m + 1) * (38 * L + 790), ∃ M' ≥ 2,
      Executes (step p)
        (base, stLeftTape [w0, List.replicate m false, [], [], []] M0 R) t
        (exits 0, stLeftTape [w0, [], List.replicate (m ^ k) false, [], []] M' R) := by
  intro L
  dsimp only [powUnaryCtr] at hinst
  have hpos := compileLStackBlock_pos (powUnaryLoop k)
  have h1 := hinst.seq_left (Or.inr hpos); rw [entry_of_pos hpos] at h1
  have h2 := hinst.seq_right
  obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_push_exec reg2 false h1
    [w0, List.replicate m false, [], [], []] rfl M0 hM0 R
  simp only [reg2, List.getElem_cons_succ, List.getElem_cons_zero, List.set, exits1_app] at s1
  obtain ⟨t2, ht2, M', hM', s2⟩ := powUnaryLoop_exec k h2 w0 m 1 hm M1 hM1 R
  simp only [Nat.one_mul, List.replicate_one] at s2 ht2
  refine ⟨t1 + t2, ?_, M', hM', execComp s1 s2⟩
  have ht1' : t1 ≤ 1 * (m ^ k + 1) * (m + 1) * (38 * L + 790) := by
    have ht1_le : t1 ≤ 38 * L + 790 := by
      have : regsTotalLen [w0, List.replicate m false, [], [], []] ≤ L := by
        simp only [regsTotalLen, List.length_replicate, List.length_nil, L]; omega
      omega
    have hmul1 : 1 ≤ 1 * (m ^ k + 1) * (m + 1) := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul (Nat.succ_pos _) (Nat.succ_pos _)
    calc t1 ≤ 1 * (38 * L + 790) := by simpa only [Nat.one_mul] using ht1_le
      _ ≤ 1 * (m ^ k + 1) * (m + 1) * (38 * L + 790) := Nat.mul_le_mul_right _ hmul1
  have ht2' : t2 ≤ (k + 1) * (m ^ k + 1) * (m + 1) * (38 * L + 790) := ht2
  calc t1 + t2 ≤ 1 * (m ^ k + 1) * (m + 1) * (38 * L + 790) +
        (k + 1) * (m ^ k + 1) * (m + 1) * (38 * L + 790) := Nat.add_le_add ht1' ht2'
    _ = (k + 2) * (m ^ k + 1) * (m + 1) * (38 * L + 790) := by ring

/-- Multiply unary `reg1` by constant `K ≥ 1` into `reg2`, clearing `reg1`. -/
private def mulConstCtr (K : Nat) : LStackBlock 5 1 :=
  .loop (.seq3 (.pop reg1) (.jump 0)
    (.seq (pushFalseK reg2 K) (.jump 1))
    (.seq (pushFalseK reg2 K) (.jump 1)))

private theorem mulConstCtr_exec (K : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock (mulConstCtr K)) p base exits)
    (w0 w1 : List Bool) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    let L0 := regsTotalLen [w0, w1, [], [], []] + K * w1.length + K
    ∃ t ≤ (w1.length + 1) * (K * (5 * L0 + 65) + 4 * L0 + 120), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape [w0, w1, [], [], []] M0 R) t
        (exits 0, stLeftTape [w0, [], List.replicate (K * w1.length) false, [], []] M' R) := by
  intro L0
  let body : LStackBlock 5 2 := .seq3 (.pop reg1) (.jump 0)
    (.seq (pushFalseK reg2 K) (.jump 1)) (.seq (pushFalseK reg2 K) (.jump 1))
  let stepB : Nat := K * (5 * L0 + 65) + 4 * L0 + 120
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ u1 u2 M, 2 ≤ M ∧ u1.length = k ∧ u1.length ≤ w1.length ∧
      u2.length + K * u1.length = K * w1.length ∧
      u2 = List.replicate u2.length false ∧ td = stLeftTape [w0, u1, u2, [], []] M R
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2, td = stLeftTape [w0, [], List.replicate (K * w1.length) false, [], []] M R
  have hL_lt : ∀ (u1 u2 : List Bool), u1.length ≤ w1.length → u2.length + K * u1.length = K * w1.length →
      regsTotalLen [w0, u1, u2, [], []] + K ≤ L0 := by
    intro u1 u2 hu1 hu2
    simp only [regsTotalLen, L0, List.length_nil]; omega
  have stepArm : ∀ (u1 u2 : List Bool) (M : Nat) (b : Bool) (tl : List Bool) (baseB : Nat),
      2 ≤ M → u1 = b :: tl → u1.length ≤ w1.length → u2.length + K * u1.length = K * w1.length →
      u2 = List.replicate u2.length false →
      Installed (compileLStackBlock (.seq (pushFalseK reg2 K) (.jump 1))) p baseB
        (exits2 (exits 0) base) →
      ∃ t2 ≤ K * (5 * L0 + 65) + 2, ∃ M2 ≥ 2,
        Executes (step p) (baseB, stLeftTape [w0, tl, u2, [], []] M R) t2
          (base, stLeftTape [w0, tl, List.replicate K false ++ u2, [], []] M2 R) := by
    intro u1 u2 M b tl baseB hM hu1 hum hsum hu2 hb
    have hPos := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
    have h1 := hb.seq_left (Or.inr hPos); rw [entry_of_pos hPos] at h1
    have h2 := hb.seq_right
    have hrt : regsTotalLen [w0, tl, u2, [], []] + K ≤ L0 := by
      have : tl.length ≤ w1.length := by rw [hu1] at hum; simp at hum; omega
      have : u2.length + K * tl.length ≤ K * w1.length := by
        rw [hu1, List.length_cons, Nat.mul_succ] at hsum; omega
      simp only [regsTotalLen, L0, List.length_nil] at *; omega
    obtain ⟨tK, htK, M2, hM2, sK⟩ := pushFalseK_exec reg2 K h1 [w0, tl, u2, [], []] rfl M hM R
    simp only [reg2, List.getElem_cons_succ, List.getElem_cons_zero, List.set, exits1_app] at sK
    have sJ := lstack_jump_exec (1 : Fin 2) h2
      (stLeftTape [w0, tl, List.replicate K false ++ u2, [], []] M2 R)
    simp only [exits2_one] at sJ
    have : 5 * regsTotalLen [w0, tl, u2, [], []] + 5 * K + 65 ≤ 5 * L0 + 65 := by omega
    have : K * (5 * regsTotalLen [w0, tl, u2, [], []] + 5 * K + 65) ≤ K * (5 * L0 + 65) :=
      Nat.mul_le_mul_left K this
    exact ⟨tK + 1, by omega, M2, hM2, execComp sK sJ⟩
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) →
      inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨u1, u2, M, hM, hk, hum, hsum, hu2, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    let regsA : List (List Bool) := [w0, u1, u2, [], []]
    have hrtA : regsTotalLen regsA ≤ L0 := by
      have := hL_lt u1 u2 hum hsum
      simp only [regsA] at *; omega
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg1 hpop regsA rfl M hM R
    have ht1' : t1 ≤ 4 * L0 + 115 := by omega
    have hrtA_check := hrtA
    cases hu1 : u1 with
    | nil => simp [hu1] at hk
    | cons b tl =>
        have htl : tl.length = n := by simp [hu1] at hk; omega
        have htl_le : tl.length ≤ w1.length := by rw [hu1] at hum; simp at hum; omega
        have hsum' : (List.replicate K false ++ u2).length + K * tl.length = K * w1.length := by
          rw [hu1, List.length_cons, Nat.mul_succ] at hsum
          simp only [List.length_append, List.length_replicate]; omega
        have hu2' : List.replicate K false ++ u2 =
            List.replicate (List.replicate K false ++ u2).length false := by
          rw [hu2]; simp [← List.replicate_add]
        cases b
        · simp only [regsA, reg1, hu1, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_one] at s1
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := stepArm u1 u2 M1 false tl _ hM1 hu1 hum hsum hu2 hc1
          refine ⟨t1 + t2, ?_, _, execComp s1 s2, ⟨tl, _, M2, hM2, htl, htl_le, hsum', hu2', rfl⟩⟩
          exact le_trans (Nat.add_le_add ht1' ht2) (by simp only [stepB]; omega)
        · simp only [regsA, reg1, hu1, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_two] at s1
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := stepArm u1 u2 M1 true tl _ hM1 hu1 hum hsum hu2 hc2
          refine ⟨t1 + t2, ?_, _, execComp s1 s2, ⟨tl, _, M2, hM2, htl, htl_le, hsum', hu2', rfl⟩⟩
          exact le_trans (Nat.add_le_add ht1' ht2) (by simp only [stepB]; omega)
  have hzero : ∀ t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (exits 0, t') ∧ post t' := by
    intro t hb ⟨u1, u2, M, hM, hk0, hum, hsum, hu2, htd⟩
    subst htd
    obtain ⟨hpop, hj0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hnil : u1 = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    let regsA : List (List Bool) := [w0, [], u2, [], []]
    have hrtA : regsTotalLen regsA ≤ L0 := by
      have := hL_lt [] u2 hum hsum
      simp only [regsA] at *; omega
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg1 hpop regsA rfl M hM R
    simp only [regsA, reg1, List.getElem_cons_succ, List.getElem_cons_zero,
      List.tail_nil, List.set, exits3_zero] at s1
    have s2 := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape [w0, [], u2, [], []] M1 R)
    simp only [exits2_zero] at s2
    have hu2eq : u2 = List.replicate (K * w1.length) false := by
      have : u2.length = K * w1.length := by simp at hsum; exact hsum
      rw [← this]; exact hu2
    exact ⟨t1 + 1, by omega, _, execComp s1 s2, ⟨M1, hM1, by rw [hu2eq]⟩⟩
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tot, htot, t_end, hex, M', hM', ht_end⟩ := lstack_loop_exec body hinst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    w1.length (stLeftTape [w0, w1, [], [], []] M0 R)
    ⟨w1, [], M0, hM0, rfl, le_rfl, by simp, rfl, rfl⟩
  subst ht_end
  have htot' : tot ≤ (w1.length + 1) * stepB := by simpa only [Nat.succ_mul] using htot
  exact ⟨tot, htot', M', hM', hex⟩

/-- Auxiliary 2-exit combinator over `LStackBlock k 2` built from `seq3` and `retarget`. -/
private def seq2 {k m : Nat} (B : LStackBlock k 2) (C0 C1 : LStackBlock k m) : LStackBlock k m :=
  .seq3 (.retarget B (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) C0 C1 C1

private theorem lstack_seq2_parts {k m : Nat} (hm : 0 < m) {B : LStackBlock k 2}
    {C0 C1 : LStackBlock k m} {p : Program} {base : Nat} {exits : Fin m → Nat}
    (hinst : Installed (compileLStackBlock (seq2 B C0 C1)) p base exits) :
    Installed (compileLStackBlock B) p base
      (exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C0).len)) ∧
    Installed (compileLStackBlock C0) p (base + (compileLStackBlock B).len) exits ∧
    Installed (compileLStackBlock C1) p
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len) exits := by
  obtain ⟨hB, h0, h1, _⟩ := lstack_seq3_parts hm hinst
  refine ⟨?_, h0, h1⟩
  have hret := lstack_retarget_exec B (fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin 3)) hB
  have hlenR : (compileLStackBlock (B.retarget fun i => (⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ : Fin 3))).len =
      (compileLStackBlock B).len := by simp [compileLStackBlock]
  have hC0 : entry (compileLStackBlock C0) (base + (compileLStackBlock B).len) exits =
      base + (compileLStackBlock B).len := entry_of_pos (compileLStackBlock_pos C0) _ _
  have hC1 : entry (compileLStackBlock C1) (base + (compileLStackBlock B).len + (compileLStackBlock C0).len) exits =
      base + (compileLStackBlock B).len + (compileLStackBlock C0).len :=
    entry_of_pos (compileLStackBlock_pos C1) _ _
  have hC2 : entry (compileLStackBlock C1)
        (base + (compileLStackBlock B).len + (compileLStackBlock C0).len + (compileLStackBlock C1).len) exits =
      base + (compileLStackBlock B).len + (compileLStackBlock C0).len + (compileLStackBlock C1).len :=
    entry_of_pos (compileLStackBlock_pos C1) _ _
  let f : Fin 2 → Fin 3 := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
  have hret0 := hret.1
  have hret2 := hret.2.2
  simp only [hlenR, hC0, hC1, hC2] at hret0 hret2
  have hfn : (fun i : Fin 2 => exits3
      (base + (compileLStackBlock B).len)
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len)
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len + (compileLStackBlock C1).len)
      (f i)) =
      exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C0).len) := by
    funext i
    fin_cases i
    · change exits3 _ _ _ (0 : Fin 3) = exits2 _ _ (0 : Fin 2)
      rw [exits3_zero, exits2_zero]
    · change exits3 _ _ _ (1 : Fin 3) = exits2 _ _ (1 : Fin 2)
      rw [exits3_one, exits2_one]
  refine ⟨fun i => ?_, hret.2.1, fun j hj => ?_⟩
  · have hi := hret0 i
    change exits3 (base + (compileLStackBlock B).len)
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len)
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len + (compileLStackBlock C1).len)
      (f i) < p.length at hi
    rwa [congrFun hfn i] at hi
  · have hr := hret2 j hj
    let rhsList := (compileLStackBlock B).rows base (fun i => exits3
      (base + (compileLStackBlock B).len)
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len)
      (base + (compileLStackBlock B).len + (compileLStackBlock C0).len + (compileLStackBlock C1).len)
      (f i))
    have hreq : p[base + j]? = rhsList[j]? := hr
    rw [show rhsList = (compileLStackBlock B).rows base
      (exits2 (base + (compileLStackBlock B).len)
        (base + (compileLStackBlock B).len + (compileLStackBlock C0).len)) from congrArg _ hfn] at hreq
    exact hreq

/-- Decode `encodeDelimX x` from the right tape onto `reg0` (reversed), leaving `|x| + 1` `false`s in
`reg1` and leaving `y.map some` on the right tape. -/
private def measureXBlock : LStackBlock 5 1 :=
  .loop (.seq3 (.popInput reg0) (.jump 0)
    (.seq (.retarget (.popInput reg0) (fun _ => 0)) (.seq (.push reg1 false) (.jump 0)))
    (.seq (.retarget (.popInput reg0) (fun _ => 0)) (.seq (.push reg1 false) (.jump 1))))

private theorem encodeDelimX_append_cons (b : Bool) (x : List Bool) :
    encodeDelimX (b :: x) = true :: b :: encodeDelimX x := rfl

private theorem measureXBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock measureXBlock) p base exits)
    (x y : List Bool) (M0 : Nat) (hM0 : 2 ≤ M0) :
    ∃ t ≤ (x.length + 1) * (60 * (x.length + 1) + 350), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape [[], [], [], [], []] M0 ((bmPairWord x y).map some)) t
        (exits 0, stLeftTape [(encodeDelimX x).reverse, List.replicate (x.length + 1) false, [], [], []] M'
          (y.map some)) := by
  let body : LStackBlock 5 2 := .seq3 (.popInput reg0) (.jump 0)
    (.seq (.retarget (.popInput reg0) (fun _ => 0)) (.seq (.push reg1 false) (.jump 0)))
    (.seq (.retarget (.popInput reg0) (fun _ => 0)) (.seq (.push reg1 false) (.jump 1)))
  let L0 := 3 * x.length + 3
  let stepB : Nat := 60 * (x.length + 1) + 350
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ pref x1 M, 2 ≤ M ∧ x1.length = k ∧ pref ++ encodeDelimX x1 = encodeDelimX x ∧
      x1.length ≤ x.length ∧ pref.length = 2 * (x.length - x1.length) ∧
      td = stLeftTape [pref.reverse, List.replicate (x.length - x1.length) false, [], [], []] M
        ((encodeDelimX x1 ++ y).map some)
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2, td = stLeftTape [(encodeDelimX x).reverse, List.replicate (x.length + 1) false, [], [], []] M
      (y.map some)
  have hpop2 : ∀ (baseP : Nat) (exitsP : Fin 1 → Nat)
      (hP : Installed (compileLStackBlock (.retarget (.popInput reg0) (fun _ => 0) : LStackBlock 5 1))
        p baseP exitsP)
      (regs : List (List Bool)) (hlen : regs.length = 5) (M : Nat) (hM : 2 ≤ M)
      (b : Bool) (suf : List Bool),
      ∃ t ≤ 7 * regsTotalLen regs + 115, ∃ M' ≥ 2,
        Executes (step p) (baseP, stLeftTape regs M ((b :: suf).map some)) t
          (exitsP 0, stLeftTape (regs.set reg0.val (b :: regs[reg0.val]'(hlen.symm ▸ reg0.isLt))) M'
            (suf.map some)) := by
    intro baseP exitsP hP regs hlen M hM b suf
    have hP' := lstack_retarget_exec (.popInput reg0 : LStackBlock 5 3) (fun _ => (0 : Fin 1)) hP
    obtain ⟨_, hSome⟩ := lstack_popInput_exec reg0 hP' regs hlen M hM (b :: suf)
    obtain ⟨t, ht, M', hM', s⟩ := hSome b suf rfl
    refine ⟨t, by omega, M', hM', ?_⟩
    cases b <;> simpa only [↓reduceIte] using s
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) →
      inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨pref, x1, M, hM, hk, heq, hxle, hprefL, htd⟩
    subst htd
    obtain ⟨hpop, _, _, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    cases hx1 : x1 with
    | nil => simp [hx1] at hk
    | cons b x1' =>
        have hlen1' : x1'.length = n := by simp [hx1] at hk; omega
        have hx1'_le : x1'.length + 1 ≤ x.length := by rw [hx1, List.length_cons] at hxle; exact hxle
        have henc : encodeDelimX x1 ++ y = true :: b :: (encodeDelimX x1' ++ y) := by
          rw [hx1, encodeDelimX_append_cons]; rfl
        let regsA : List (List Bool) :=
          [pref.reverse, List.replicate (x.length - x1.length) false, [], [], []]
        have hrtA : regsTotalLen regsA ≤ L0 := by
          simp only [regsA, regsTotalLen, List.length_reverse, List.length_replicate,
            List.length_nil, L0]
          rw [hx1, List.length_cons] at hprefL ⊢; omega
        obtain ⟨_, hSome1⟩ := lstack_popInput_exec reg0 hpop regsA rfl M hM
          (true :: b :: (encodeDelimX x1' ++ y))
        obtain ⟨t1, ht1, M1, hM1, s1⟩ := hSome1 true (b :: (encodeDelimX x1' ++ y)) rfl
        simp only [↓reduceIte, regsA, reg0, List.getElem_cons_zero, List.set, exits3_two] at s1
        rw [← henc, hx1] at s1
        have hPosJ := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
        have hPosPJ := compileLStackBlock_pos (.seq (.push reg1 false) (.jump 1) : LStackBlock 5 2)
        have hP2 := hc2.seq_left (Or.inr hPosPJ); rw [entry_of_pos hPosPJ] at hP2
        have hPush := hc2.seq_right.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at hPush
        have hJump := hc2.seq_right.seq_right
        let regsB : List (List Bool) :=
          [true :: pref.reverse, List.replicate (x.length - x1.length) false, [], [], []]
        obtain ⟨t2, ht2, M2, hM2, s2⟩ := hpop2 _ _ hP2 regsB rfl M1 hM1 b (encodeDelimX x1' ++ y)
        simp only [regsB, reg0, List.getElem_cons_zero, List.set, exits1_app] at s2
        rw [hx1] at s2
        let regsC : List (List Bool) :=
          [b :: true :: pref.reverse, List.replicate (x.length - x1.length) false, [], [], []]
        obtain ⟨t3, ht3, M3, hM3, s3⟩ := lstack_push_exec reg1 false hPush regsC rfl M2 hM2
          ((encodeDelimX x1' ++ y).map some)
        have hrep_eq : false :: List.replicate (x.length - x1.length) false =
            List.replicate (x.length - x1'.length) false := by
          rw [← List.replicate_succ, hx1, List.length_cons]
          congr 1; omega
        simp only [regsC, show reg1.val = 1 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
          List.set, hrep_eq, exits1_app] at s3
        rw [hx1] at s3
        have sJ := lstack_jump_exec (1 : Fin 2) hJump
          (stLeftTape [b :: true :: pref.reverse, List.replicate (x.length - x1'.length) false, [], [], []]
            M3 ((encodeDelimX x1' ++ y).map some))
        rw [exits2_one] at sJ
        have hpref_rev : (b :: true :: pref.reverse) = (pref ++ [true, b]).reverse := by
          simp [List.reverse_append]
        have hcomp := execComp s1 (execComp s2 (execComp s3 sJ))
        rw [hpref_rev] at hcomp
        have heq' : (pref ++ [true, b]) ++ encodeDelimX x1' = encodeDelimX x := by
          have heq0 := heq
          rw [hx1, encodeDelimX_append_cons] at heq0
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using heq0
        have hprefL' : (pref ++ [true, b]).length = 2 * (x.length - x1'.length) := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          rw [hx1, List.length_cons] at hprefL; omega
        refine ⟨t1 + (t2 + (t3 + 1)), ?_, _, hcomp,
          ⟨pref ++ [true, b], x1', M3, hM3, hlen1', heq', by omega, hprefL', rfl⟩⟩
        have hrtB : regsTotalLen regsB ≤ L0 := by
          simp only [regsB, regsTotalLen, List.length_cons, List.length_reverse,
            List.length_replicate, List.length_nil, L0]
          rw [hx1, List.length_cons] at hprefL ⊢; omega
        have hrtC : regsTotalLen regsC ≤ L0 := by
          simp only [regsC, regsTotalLen, List.length_cons, List.length_reverse,
            List.length_replicate, List.length_nil, L0]
          rw [hx1, List.length_cons] at hprefL ⊢; omega
        have h1 : t1 ≤ 7 * L0 + 110 := by omega
        have h2 : t2 ≤ 7 * L0 + 115 := by omega
        have h3 : t3 ≤ 5 * L0 + 65 := by omega
        simp only [L0, stepB] at *; omega
  have hzero : ∀ t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (exits 0, t') ∧ post t' := by
    intro t hb ⟨pref, x1, M, hM, hk0, heq, _hxle, hprefL, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hnil : x1 = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    have henc : encodeDelimX [] ++ y = false :: false :: y := rfl
    let regsA : List (List Bool) :=
      [pref.reverse, List.replicate (x.length - 0) false, [], [], []]
    have hrtA : regsTotalLen regsA ≤ L0 := by
      simp only [regsA, regsTotalLen, List.length_reverse, List.length_replicate,
        List.length_nil, L0] at *; omega
    obtain ⟨_, hSome1⟩ := lstack_popInput_exec reg0 hpop regsA rfl M hM (false :: false :: y)
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := hSome1 false (false :: y) rfl
    simp only [Bool.false_eq_true, ↓reduceIte, regsA, reg0, List.getElem_cons_zero, List.set,
      exits3_one] at s1
    rw [← henc] at s1
    have hPosJ := compileLStackBlock_pos (.jump 0 : LStackBlock 5 2)
    have hPosPJ := compileLStackBlock_pos (.seq (.push reg1 false) (.jump 0) : LStackBlock 5 2)
    have hP2 := hc1.seq_left (Or.inr hPosPJ); rw [entry_of_pos hPosPJ] at hP2
    have hPush := hc1.seq_right.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at hPush
    have hJump := hc1.seq_right.seq_right
    let regsB : List (List Bool) :=
      [false :: pref.reverse, List.replicate x.length false, [], [], []]
    obtain ⟨t2, ht2, M2, hM2, s2⟩ := hpop2 _ _ hP2 regsB rfl M1 hM1 false y
    simp only [regsB, reg0, List.getElem_cons_zero, List.set, exits1_app] at s2
    let regsC : List (List Bool) :=
      [false :: false :: pref.reverse, List.replicate x.length false, [], [], []]
    obtain ⟨t3, ht3, M3, hM3, s3⟩ := lstack_push_exec reg1 false hPush regsC rfl M2 hM2 (y.map some)
    simp only [regsC, reg1, List.getElem_cons_succ, List.getElem_cons_zero, List.set,
      ← List.replicate_succ', exits1_app] at s3
    have sJ := lstack_jump_exec (0 : Fin 2) hJump
      (stLeftTape [false :: false :: pref.reverse, List.replicate (x.length + 1) false, [], [], []]
        M3 (y.map some))
    simp only [exits2_zero] at sJ
    have hpref_rev : (false :: false :: pref.reverse) = (encodeDelimX x).reverse := by
      have hpe : pref ++ [false, false] = encodeDelimX x := by simpa [encodeDelimX] using heq
      rw [← hpe]; simp [List.reverse_append]
    have hcomp := execComp s1 (execComp s2 (execComp s3 sJ))
    rw [hpref_rev] at hcomp
    refine ⟨t1 + (t2 + (t3 + 1)), ?_, _, hcomp, ⟨M3, hM3, rfl⟩⟩
    have hrtB : regsTotalLen regsB ≤ L0 := by
      simp only [regsB, regsTotalLen, List.length_cons, List.length_reverse,
        List.length_replicate, List.length_nil, L0] at *; omega
    have hrtC : regsTotalLen regsC ≤ L0 := by
      simp only [regsC, regsTotalLen, List.length_cons, List.length_reverse,
        List.length_replicate, List.length_nil, L0] at *; omega
    have h1 : t1 ≤ 7 * L0 + 110 := by omega
    have h2 : t2 ≤ 7 * L0 + 115 := by omega
    have h3 : t3 ≤ 5 * L0 + 65 := by omega
    simp only [L0, stepB] at *; omega
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tot, htot, t_end, hex, M', hM', ht_end⟩ := lstack_loop_exec body hinst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    x.length (stLeftTape [[], [], [], [], []] M0 ((bmPairWord x y).map some))
    ⟨[], x, M0, hM0, rfl, rfl, le_rfl, by simp, by simp [bmPairWord]⟩
  subst ht_end
  have htot' : tot ≤ (x.length + 1) * stepB := by simpa only [Nat.succ_mul] using htot
  exact ⟨tot, htot', M', hM', hex⟩

/-- Little-endian binary natural value of a `Bool` list (LSB at list head). -/
private def lsbVal : List Bool → Nat
  | [] => 0
  | b :: tl => (if b then 1 else 0) + 2 * lsbVal tl

private theorem lsbVal_replicate_false (n : Nat) : lsbVal (List.replicate n false) = 0 := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, lsbVal, ih]

private theorem lsbVal_replicate_true (n : Nat) : lsbVal (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih => simp [List.replicate_succ, lsbVal, Nat.pow_succ]; omega

private theorem lsbVal_lt (bs : List Bool) : lsbVal bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b tl ih => cases b <;> simp [lsbVal, Nat.pow_succ] <;> omega

private theorem lsbVal_inc_carry (m : Nat) (tl : List Bool) :
    lsbVal (List.replicate m false ++ true :: tl) =
    lsbVal (List.replicate m true ++ false :: tl) + 1 := by
  induction m with
  | zero =>
      dsimp only [List.replicate_zero, List.nil_append, lsbVal]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      omega
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, lsbVal, ite_true, Bool.false_eq_true, ite_false] at ih ⊢
      omega

/-- Increment a `B`-bit little-endian counter stored in `reg2` (`reg3 = []`, `reg4 = []`): exits `0`
on carry-absorbed increment, or exits `1` on overflow (`reg2 = List.replicate B true`). -/
private def lstackIncR2 : LStackBlock 5 2 :=
  .seq
    (.loop (.seq3 (.pop reg2)
      (.seq (.push reg4 true) (.jump 0))
      (.seq (.push reg2 true) (.jump 0))
      (.seq (.push reg3 false) (.jump 1))))
    (.seq3 (.pop reg4)
      (.seq (moveReg reg3 reg2) (.jump 0))
      (.jump 1)
      (.jump 1))

/-- Number of leading `true` bits before the first `false` or end of list. -/
private def leadTrues : List Bool → Nat
  | true :: tl => leadTrues tl + 1
  | _ => 0

private theorem leadTrues_le (bs : List Bool) : leadTrues bs ≤ bs.length := by
  induction bs with
  | nil => decide
  | cons b tl ih => cases b <;> simp [leadTrues]; omega

private theorem lstackIncR2_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (compileLStackBlock lstackIncR2) p base exits)
    (w0 u2 : List Bool) (M0 : Nat) (hM0 : 2 ≤ M0) (R : List Symbol) :
    let L0 := w0.length + u2.length + 1
    ∃ t ≤ (u2.length + 1) * (23 * L0 + 550), ∃ M' ≥ 2,
      if lsbVal u2 + 1 < 2 ^ u2.length then
        ∃ u2', u2'.length = u2.length ∧ lsbVal u2' = lsbVal u2 + 1 ∧
          Executes (step p) (base, stLeftTape [w0, [], u2, [], []] M0 R) t
            (exits 0, stLeftTape [w0, [], u2', [], []] M' R)
      else
        ∃ u2' u3' u4', u2'.length + u3'.length ≤ u2.length ∧ u4'.length ≤ 1 ∧
          Executes (step p) (base, stLeftTape [w0, [], u2, [], []] M0 R) t
            (exits 1, stLeftTape [w0, [], u2', u3', u4'] M' R) := by
  intro L0
  let B := u2.length
  let loopB : LStackBlock 5 1 := .loop (.seq3 (.pop reg2)
    (.seq (.push reg4 true) (.jump 0))
    (.seq (.push reg2 true) (.jump 0))
    (.seq (.push reg3 false) (.jump 1)))
  let postPop : LStackBlock 5 2 := .seq3 (.pop reg4)
    (.seq (moveReg reg3 reg2) (.jump 0)) (.jump 1) (.jump 1)
  let body : LStackBlock 5 2 := .seq3 (.pop reg2)
    (.seq (.push reg4 true) (.jump 0))
    (.seq (.push reg2 true) (.jump 0))
    (.seq (.push reg3 false) (.jump 1))
  let stepB : Nat := 9 * L0 + 210
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ pref suf M, 2 ≤ M ∧ leadTrues suf = k ∧ u2 = List.replicate pref.length true ++ suf ∧
      pref = List.replicate pref.length false ∧ pref.length + suf.length = B ∧
      td = stLeftTape [w0, [], suf, pref, []] M R
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2,
      (lsbVal u2 + 1 < 2 ^ B ∧ ∃ p suf', p + 1 + suf'.length = B ∧
        u2 = List.replicate p true ++ false :: suf' ∧
        td = stLeftTape [w0, [], true :: suf', List.replicate p false, []] M R) ∨
      (¬ (lsbVal u2 + 1 < 2 ^ B) ∧
        td = stLeftTape [w0, [], [], List.replicate B false, [true]] M R)
  have hloop_inst := hinst.seq_left (Or.inr (compileLStackBlock_pos postPop))
  rw [entry_of_pos (compileLStackBlock_pos postPop)] at hloop_inst
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨pref, suf, M, hM, hk, hu2, hpref, hsum, htd⟩
    subst htd
    have hrtA : regsTotalLen [w0, [], suf, pref, []] ≤ L0 := by
      simp only [regsTotalLen, L0, B, List.length_nil]; omega
    obtain ⟨hpop, _, _, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    cases hsuf : suf with
    | nil => simp [hsuf, leadTrues] at hk
    | cons b suf' =>
        cases b
        · simp [hsuf, leadTrues] at hk
        · have hk' : leadTrues suf' = n := by simp [hsuf, leadTrues] at hk; omega
          obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg2 hpop [w0, [], true :: suf', pref, []] rfl M hM R
          simp only [show reg2.val = 2 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_two, entry_of_pos (compileLStackBlock_pos _)] at s1
          have hPosJ := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
          have h1 := hc2.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at h1
          have h2 := hc2.seq_right
          let regsB : List (List Bool) := [w0, [], suf', pref, []]
          have hrtB : regsTotalLen regsB ≤ L0 := by
            simp only [regsB, regsTotalLen, L0, List.length_nil]
            rw [hsuf, List.length_cons] at hsum; omega
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := lstack_push_exec reg3 false h1 regsB rfl M1 hM1 R
          simp only [regsB, reg3, List.getElem_cons_succ, List.getElem_cons_zero, List.set, exits1_app] at s2
          have sJ := lstack_jump_exec (1 : Fin 2) h2 (stLeftTape [w0, [], suf', false :: pref, []] M2 R)
          simp only [exits2_one] at sJ
          have hu2' : u2 = List.replicate (false :: pref).length true ++ suf' := by
            rw [hu2, hsuf, List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
          have hpref' : false :: pref = List.replicate (false :: pref).length false := by
            simp only [List.length_cons, List.replicate_succ]; exact congrArg (false :: ·) hpref
          have hsum' : (false :: pref).length + suf'.length = B := by
            rw [hsuf, List.length_cons] at hsum; simp only [List.length_cons]; omega
          refine ⟨t1 + (t2 + 1), ?_, _, execComp s1 (execComp s2 sJ),
            ⟨false :: pref, suf', M2, hM2, hk', hu2', hpref', hsum', rfl⟩⟩
          have hrt1 : regsTotalLen [w0, [], true :: suf', pref, []] ≤ L0 := by
            simp only [regsTotalLen, L0, List.length_cons, List.length_nil]
            rw [hsuf, List.length_cons] at hsum; omega
          have ht1' : t1 ≤ 4 * L0 + 105 := by omega
          have ht2' : t2 ≤ 5 * L0 + 65 := by omega
          exact Nat.le_trans (by omega : t1 + (t2 + 1) ≤ 9 * L0 + 171) (by simp only [stepB]; omega)
  have hzero : ∀ t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT
        (base + (compileLStackBlock loopB).len, t') ∧ post t' := by
    intro t hb ⟨pref, suf, M, hM, hk0, hu2, hpref, hsum, htd⟩
    subst htd
    have hrtA : regsTotalLen [w0, [], suf, pref, []] ≤ L0 := by
      simp only [regsTotalLen, L0, B, List.length_nil]; omega
    obtain ⟨hpop, hj0, hj1, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    cases hsuf : suf with
    | cons b suf' =>
        cases b with
        | true => simp [hsuf, leadTrues] at hk0
        | false =>
            have hlt : lsbVal u2 + 1 < 2 ^ B := by
              rw [hu2, hsuf, ← lsbVal_inc_carry pref.length suf']
              have hl := lsbVal_lt (List.replicate pref.length false ++ true :: suf')
              simp only [List.length_append, List.length_replicate, List.length_cons] at hl
              simpa only [← hsum, hsuf, List.length_cons] using hl
            obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg2 hpop [w0, [], false :: suf', pref, []] rfl M hM R
            simp only [show reg2.val = 2 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
              List.tail_cons, List.set, exits3_one, entry_of_pos (compileLStackBlock_pos _)] at s1
            have hPosJ := compileLStackBlock_pos (.jump 0 : LStackBlock 5 2)
            have h1 := hj1.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at h1
            have h2 := hj1.seq_right
            let regsB : List (List Bool) := [w0, [], suf', pref, []]
            have hrtB : regsTotalLen regsB ≤ L0 := by
              simp only [regsB, regsTotalLen, L0, List.length_nil]
              rw [hsuf, List.length_cons] at hsum; omega
            obtain ⟨t2, ht2, M2, hM2, s2⟩ := lstack_push_exec reg2 true h1 regsB rfl M1 hM1 R
            simp only [regsB, reg2, List.getElem_cons_succ, List.getElem_cons_zero, List.set, exits1_app] at s2
            have sJ := lstack_jump_exec (0 : Fin 2) h2 (stLeftTape [w0, [], true :: suf', pref, []] M2 R)
            simp only [exits2_zero] at sJ
            have hsum' : pref.length + 1 + suf'.length = B := by
              rw [hsuf, List.length_cons] at hsum; omega
            have hu2' : u2 = List.replicate pref.length true ++ false :: suf' := by
              rw [hu2, hsuf]
            refine ⟨t1 + (t2 + 1), ?_, _, execComp s1 (execComp s2 sJ),
              ⟨M2, hM2, Or.inl ⟨hlt, pref.length, suf', hsum', hu2', by rw [← hpref]⟩⟩⟩
            have hrt1 : regsTotalLen [w0, [], false :: suf', pref, []] ≤ L0 := by
              simp only [regsTotalLen, L0, List.length_cons, List.length_nil]
              rw [hsuf, List.length_cons] at hsum; omega
            have ht1' : t1 ≤ 4 * L0 + 105 := by omega
            have ht2' : t2 ≤ 5 * L0 + 65 := by omega
            exact Nat.le_trans (by omega : t1 + (t2 + 1) ≤ 9 * L0 + 171) (by simp only [stepB]; omega)
    | nil =>
        have hpB : pref.length = B := by rw [hsuf, List.length_nil] at hsum; omega
        have hu2T : u2 = List.replicate B true := by rw [hu2, hsuf, List.append_nil, hpB]
        have hnot : ¬ (lsbVal u2 + 1 < 2 ^ B) := by
          rw [hu2T, lsbVal_replicate_true]; exact Nat.lt_irrefl _
        obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg2 hpop [w0, [], [], pref, []] rfl M hM R
        simp only [reg2, List.getElem_cons_succ, List.getElem_cons_zero, List.tail_nil, List.set, exits3_zero] at s1
        have hPosJ := compileLStackBlock_pos (.jump 0 : LStackBlock 5 2)
        have h1 := hj0.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at h1
        have h2 := hj0.seq_right
        let regsB : List (List Bool) := [w0, [], [], pref, []]
        have hrtB : regsTotalLen regsB ≤ L0 := by simp only [regsB, regsTotalLen, L0, List.length_nil]; omega
        obtain ⟨t2, ht2, M2, hM2, s2⟩ := lstack_push_exec reg4 true h1 regsB rfl M1 hM1 R
        simp only [regsB, reg4, List.getElem_cons_succ, List.getElem_cons_zero, List.set, exits1_app] at s2
        have sJ := lstack_jump_exec (0 : Fin 2) h2 (stLeftTape [w0, [], [], pref, [true]] M2 R)
        simp only [exits2_zero] at sJ
        have hprefB : pref = List.replicate B false := by rw [← hpB]; exact hpref
        refine ⟨t1 + (t2 + 1), ?_, _, execComp s1 (execComp s2 sJ),
          ⟨M2, hM2, Or.inr ⟨hnot, by rw [hprefB]⟩⟩⟩
        have hrt1 : regsTotalLen [w0, [], [], pref, []] ≤ L0 := by
          simp only [regsTotalLen, L0, List.length_nil]; omega
        have ht1' : t1 ≤ 4 * L0 + 105 := by omega
        have ht2' : t2 ≤ 5 * L0 + 65 := by omega
        exact Nat.le_trans (by omega : t1 + (t2 + 1) ≤ 9 * L0 + 171) (by simp only [stepB]; omega)
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tL, htL, t_mid, hexL, M1, hM1, hpost⟩ := lstack_loop_exec body hloop_inst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    (leadTrues u2) (stLeftTape [w0, [], u2, [], []] M0 R)
    ⟨[], u2, M0, hM0, rfl, rfl, rfl, by simp [B], rfl⟩
  have hle_B : leadTrues u2 ≤ B := leadTrues_le u2
  have htL_le : tL ≤ (B + 1) * (9 * L0 + 210) := by
    calc tL ≤ leadTrues u2 * stepB + stepB := htL
      _ = (leadTrues u2 + 1) * (9 * L0 + 210) := by simp only [stepB, Nat.succ_mul]
      _ ≤ (B + 1) * (9 * L0 + 210) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨hpop4, hMv, _, hJ2⟩ := lstack_seq3_parts (by decide : 0 < 2) hinst.seq_right
  rcases hpost with ⟨hlt, p0, suf', hsum', hu2', ht_mid⟩ | ⟨hnot, ht_mid⟩
  · subst ht_mid
    let regsP : List (List Bool) := [w0, [], true :: suf', List.replicate p0 false, []]
    have hrtP : regsTotalLen regsP ≤ L0 := by
      simp only [regsP, regsTotalLen, List.length_cons, List.length_replicate, List.length_nil, L0, B]
      omega
    obtain ⟨tP, htP, M2, hM2, sP⟩ := lstack_pop_exec reg4 hpop4 regsP rfl M1 hM1 R
    simp only [regsP, reg4, List.getElem_cons_succ, List.getElem_cons_zero, List.tail_nil, List.set,
      exits3_zero] at sP
    have hPosJ := compileLStackBlock_pos (.jump 0 : LStackBlock 5 2)
    have h1 := hMv.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at h1
    have h2 := hMv.seq_right
    obtain ⟨tM, htM, M', hM', sM⟩ := moveReg_exec reg3 reg2 reg23.symm h1 regsP rfl M2 hM2 R
    have sM' : Executes (step p) _ tM
        (base + (compileLStackBlock loopB).len + (compileLStackBlock (.pop reg4)).len +
            (compileLStackBlock (moveReg reg3 reg2)).len,
          stLeftTape ((regsP.set reg3.val []).set reg2.val
            ((regsP[reg3.val]'(by simp [regsP, reg3])).reverse ++
              regsP[reg2.val]'(by simp [regsP, reg2]))) M' R) := sM
    have hregsOut :
        ((regsP.set reg3.val []).set reg2.val
          ((regsP[reg3.val]'(by simp [regsP, reg3])).reverse ++
            regsP[reg2.val]'(by simp [regsP, reg2]))) =
        [w0, [], List.replicate p0 false ++ true :: suf', [], []] := by
      simp [regsP, reg2, reg3, List.reverse_replicate]
    rw [hregsOut] at sM'
    have sJ := lstack_jump_exec (0 : Fin 2) h2
      (stLeftTape [w0, [], List.replicate p0 false ++ true :: suf', [], []] M' R)
    let u2' := List.replicate p0 false ++ true :: suf'
    have hu2'_len : u2'.length = B := by
      simp only [u2', List.length_append, List.length_replicate, List.length_cons]; omega
    have hu2'_val : lsbVal u2' = lsbVal u2 + 1 := by
      calc lsbVal u2' = lsbVal (List.replicate p0 true ++ false :: suf') + 1 := by
            simpa only [u2'] using lsbVal_inc_carry p0 suf'
        _ = lsbVal u2 + 1 := by rw [← hu2']
    have htP' : tP ≤ 4 * L0 + 105 := by omega
    have htM' : tM ≤ (B + 1) * (9 * L0 + 210) := by
      have hp0 : (regsP[reg3.val]'(by simp [regsP, reg3])).length = p0 := by simp [regsP, reg3]
      have htM0 : tM ≤ (regsP[reg3.val]'(by simp [regsP, reg3])).length *
          (9 * regsTotalLen regsP + 210) + (9 * regsTotalLen regsP + 210) := htM
      rw [hp0] at htM0
      nlinarith
    have htot : tL + (tP + (tM + 1)) ≤ (B + 1) * (23 * L0 + 550) := by
      have : 4 * L0 + 106 ≤ (B + 1) * (5 * L0 + 130) := by nlinarith
      nlinarith
    refine ⟨tL + (tP + (tM + 1)), htot, M', hM', ?_⟩
    dsimp only [B] at hlt
    simp only [hlt, ↓reduceIte]
    exact ⟨u2', hu2'_len, hu2'_val, execComp hexL (execComp sP (execComp sM' sJ))⟩
  · subst ht_mid
    let regsP : List (List Bool) := [w0, [], [], List.replicate B false, [true]]
    have hrtP : regsTotalLen regsP ≤ L0 := by
      simp only [regsP, regsTotalLen, List.length_nil, List.length_replicate, List.length_cons, L0, B]
      omega
    obtain ⟨tP, htP, M2, hM2, sP⟩ := lstack_pop_exec reg4 hpop4 regsP rfl M1 hM1 R
    simp only [regsP, show reg4.val = 4 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
      List.tail_cons, List.set, exits3_two, entry_of_pos (compileLStackBlock_pos _)] at sP
    have sJ := lstack_jump_exec (1 : Fin 2) hJ2 (stLeftTape [w0, [], [], List.replicate B false, []] M2 R)
    have htP' : tP ≤ 4 * L0 + 105 := by omega
    have htot : tL + (tP + 1) ≤ (B + 1) * (23 * L0 + 550) := by nlinarith
    refine ⟨tL + (tP + 1), htot, M2, hM2, ?_⟩
    dsimp only [B] at hnot
    simp only [hnot, ↓reduceIte]
    exact ⟨[], List.replicate B false, [], by simp [B], by simp, execComp hexL (execComp sP sJ)⟩

/-- Scan remaining right-tape bits into `reg0` while incrementing `reg2` (width `B`). Exits `0` if
`|suf| < 2 ^ B` with `suf` pushed reversed onto `reg0`, or exits `1` as soon as `2 ^ B ≤ |suf|`. -/
private def scanInputLoop : LStackBlock 5 2 :=
  .seq
    (.loop (.seq3 (.popInput reg0) (.jump 0)
      (seq2 lstackIncR2 (.jump 1) (.seq (.push reg4 true) (.jump 0)))
      (seq2 lstackIncR2 (.jump 1) (.seq (.push reg4 true) (.jump 0)))))
    (.seq3 (.pop reg4) (.jump 0) (.jump 1) (.jump 1))

private theorem scanInputLoop_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (hinst : Installed (compileLStackBlock scanInputLoop) p base exits)
    (w0 : List Bool) (B : Nat) (y : List Bool) (M0 : Nat) (hM0 : 2 ≤ M0) :
    let L0 := w0.length + min y.length (2 ^ B) + B + 2
    ∃ t ≤ (min y.length (2 ^ B) + 1) * ((B + 1) * (23 * L0 + 550) + 18 * L0 + 340),
      if y.length < 2 ^ B then
        ∃ M' ≥ 2, ∃ u2, u2.length = B ∧
          Executes (step p)
            (base, stLeftTape [w0, [], List.replicate B false, [], []] M0 (y.map some)) t
            (exits 0, stLeftTape [y.reverse ++ w0, [], u2, [], []] M' [])
      else
        ∃ td : TapeData, Executes (step p)
          (base, stLeftTape [w0, [], List.replicate B false, [], []] M0 (y.map some)) t
          (exits 1, td) := by
  intro L0
  let Rlim := min y.length (2 ^ B)
  let armBlock : LStackBlock 5 2 := seq2 lstackIncR2 (.jump 1) (.seq (.push reg4 true) (.jump 0))
  let body : LStackBlock 5 2 := .seq3 (.popInput reg0) (.jump 0) armBlock armBlock
  let loopB : LStackBlock 5 1 := .loop body
  let postB : LStackBlock 5 2 := .seq3 (.pop reg4) (.jump 0) (.jump 1) (.jump 1)
  let stepB : Nat := (B + 1) * (23 * L0 + 550) + 12 * L0 + 205
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ pref suf u2 M, 2 ≤ M ∧ pref ++ suf = y ∧ u2.length = B ∧ lsbVal u2 = pref.length ∧
      pref.length < 2 ^ B ∧
      k = (if y.length < 2 ^ B then suf.length else 2 ^ B - 1 - pref.length) ∧
      td = stLeftTape [pref.reverse ++ w0, [], u2, [], []] M (suf.map some)
  let post : TapeData → Prop := fun td =>
    if y.length < 2 ^ B then
      ∃ M ≥ 2, ∃ u2, u2.length = B ∧ td = stLeftTape [y.reverse ++ w0, [], u2, [], []] M []
    else
      ∃ w0' u2 u3 u4 M, 2 ≤ M ∧ w0'.length ≤ w0.length + 2 ^ B ∧
        u2.length + u3.length ≤ B ∧ u4.length ≤ 1 ∧
        td = stLeftTape [w0', [], u2, u3, true :: u4] M (y.drop (2 ^ B) |>.map some)
  have hloop_inst := hinst.seq_left (Or.inr (compileLStackBlock_pos postB))
  rw [entry_of_pos (compileLStackBlock_pos postB)] at hloop_inst
  have stepArm : ∀ (pref suf u2 : List Bool) (M : Nat) (b : Bool) (suf' : List Bool) (baseB : Nat),
      2 ≤ M → suf = b :: suf' → pref ++ suf = y → u2.length = B → lsbVal u2 = pref.length →
      pref.length + 1 < 2 ^ B →
      Installed (compileLStackBlock armBlock) p baseB
        (exits2 (base + (compileLStackBlock loopB).len) base) →
      ∃ t2 ≤ (B + 1) * (23 * L0 + 550) + 1, ∃ M2 ≥ 2, ∃ u2',
        u2'.length = B ∧ lsbVal u2' = (pref ++ [b]).length ∧
        Executes (step p) (baseB, stLeftTape [b :: pref.reverse ++ w0, [], u2, [], []] M (suf'.map some)) t2
          (base, stLeftTape [(pref ++ [b]).reverse ++ w0, [], u2', [], []] M2 (suf'.map some)) := by
    intro pref suf u2 M b suf' baseB hM hsuf hps hu2 hlsb hlt hb
    obtain ⟨hInc, hJ1, _⟩ := lstack_seq2_parts (by decide : 0 < 2) hb
    have hlt_u2 : lsbVal u2 + 1 < 2 ^ u2.length := by rw [hu2, hlsb]; exact hlt
    obtain ⟨tI, htI, M2, hM2, hres⟩ := lstackIncR2_exec hInc (b :: pref.reverse ++ w0) u2 M hM (suf'.map some)
    simp only [hlt_u2, ↓reduceIte] at hres
    obtain ⟨u2', hu2'L, hu2'V, sI⟩ := hres
    have sJ := lstack_jump_exec (1 : Fin 2) hJ1
      (stLeftTape [b :: pref.reverse ++ w0, [], u2', [], []] M2 (suf'.map some))
    simp only [exits2_one] at sJ
    have hL_le : (b :: pref.reverse ++ w0).length + u2.length + 1 ≤ L0 := by
      have : pref.length + 1 ≤ y.length := by
        rw [← hps, hsuf, List.length_append, List.length_cons]; omega
      simp only [List.length_cons, List.length_append, List.length_reverse, hu2, L0]
      omega
    have hbdI : tI ≤ (B + 1) * (23 * L0 + 550) := by
      rw [hu2] at htI
      exact le_trans htI (Nat.mul_le_mul_left _ (by omega))
    have hprev : b :: pref.reverse ++ w0 = (pref ++ [b]).reverse ++ w0 := by
      simp [List.reverse_append, List.cons_append]
    have sJ' : Executes (step p)
        (baseB + (compileLStackBlock lstackIncR2).len,
          stLeftTape [b :: pref.reverse ++ w0, [], u2', [], []] M2 (suf'.map some))
        1
        (base, stLeftTape [(pref ++ [b]).reverse ++ w0, [], u2', [], []] M2 (suf'.map some)) := by
      rw [← hprev]; exact sJ
    refine ⟨tI + 1, by omega, M2, hM2, u2', hu2'L.trans hu2, ?_, execComp sI sJ'⟩
    rw [hu2'V, hlsb]; simp
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨pref, suf, u2, M, hM, hps, hu2, hlsb, hltB, hk, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hrtA : regsTotalLen [pref.reverse ++ w0, [], u2, [], []] ≤ L0 := by
      have hpl : pref.length ≤ y.length := by rw [← hps, List.length_append]; omega
      simp only [regsTotalLen, List.length_append, List.length_reverse, List.length_nil, hu2, L0]
      omega
    cases hsuf : suf with
    | nil =>
        have hylt : y.length < 2 ^ B := by
          have : pref.length = y.length := by rw [← hps, hsuf, List.append_nil]
          omega
        simp only [hylt, ↓reduceIte, hsuf, List.length_nil] at hk
        omega
    | cons b suf' =>
        have hlt1 : pref.length + 1 < 2 ^ B := by
          by_cases hylt : y.length < 2 ^ B
          · have hyl : pref.length + suf'.length + 1 = y.length := by
              have hl := congrArg List.length hps
              rw [hsuf] at hl
              simp only [List.length_append, List.length_cons] at hl
              omega
            omega
          · simp only [hylt, ↓reduceIte] at hk
            omega
        have hk' : (if y.length < 2 ^ B then suf'.length else 2 ^ B - 1 - (pref ++ [b]).length) = n := by
          by_cases hylt : y.length < 2 ^ B
          · simp only [hylt, ↓reduceIte, hsuf, List.length_cons] at hk ⊢; omega
          · simp only [hylt, ↓reduceIte] at hk ⊢
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
        obtain ⟨_, hSome⟩ := lstack_popInput_exec reg0 hpop
          [pref.reverse ++ w0, [], u2, [], []] rfl M hM (b :: suf')
        obtain ⟨t1, ht1, M1, hM1, s1⟩ := hSome b suf' rfl
        have hht : t1 ≤ 7 * L0 + 110 := by omega
        have hps' : (pref ++ [b]) ++ suf' = y := by
          rw [List.append_assoc, List.singleton_append, ← hsuf]; exact hps
        cases hb : b
        · rw [hb] at s1 hps' hk'
          simp only [Bool.false_eq_true, ↓reduceIte, show reg0.val = 0 from rfl,
            List.getElem_cons_zero, List.set, exits3_one, hsuf] at s1
          obtain ⟨t2, ht2, M2, hM2, u2', hu2'L, hu2'V, s2⟩ :=
            stepArm pref suf u2 M1 false suf' _ hM1 (by rw [hsuf, hb]) hps hu2 hlsb hlt1 hc1
          refine ⟨t1 + t2, by simp only [stepB]; omega, _, execComp s1 s2,
            ⟨pref ++ [false], suf', u2', M2, hM2, hps', hu2'L, hu2'V,
              by simp only [List.length_append, List.length_cons, List.length_nil]; exact hlt1,
              hk'.symm, rfl⟩⟩
        · rw [hb] at s1 hps' hk'
          simp only [↓reduceIte, show reg0.val = 0 from rfl,
            List.getElem_cons_zero, List.set, exits3_two, hsuf] at s1
          obtain ⟨t2, ht2, M2, hM2, u2', hu2'L, hu2'V, s2⟩ :=
            stepArm pref suf u2 M1 true suf' _ hM1 (by rw [hsuf, hb]) hps hu2 hlsb hlt1 hc2
          refine ⟨t1 + t2, by simp only [stepB]; omega, _, execComp s1 s2,
            ⟨pref ++ [true], suf', u2', M2, hM2, hps', hu2'L, hu2'V,
              by simp only [List.length_append, List.length_cons, List.length_nil]; exact hlt1,
              hk'.symm, rfl⟩⟩
  have hzero : ∀ t, Installed (compileLStackBlock body) p base
      (exits2 (base + (compileLStackBlock loopB).len) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT
        (base + (compileLStackBlock loopB).len, t') ∧ post t' := by
    intro t hb ⟨pref, suf, u2, M, hM, hps, hu2, hlsb, hltB, hk0, htd⟩
    subst htd
    obtain ⟨hpop, hj0, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hrtA : regsTotalLen [pref.reverse ++ w0, [], u2, [], []] ≤ L0 := by
      have hpl : pref.length ≤ y.length := by rw [← hps, List.length_append]; omega
      simp only [regsTotalLen, List.length_append, List.length_reverse, List.length_nil, hu2, L0]
      omega
    by_cases hylt : y.length < 2 ^ B
    · simp only [hylt, ↓reduceIte] at hk0
      have hsuf : suf = [] := List.eq_nil_of_length_eq_zero hk0.symm
      subst hsuf
      obtain ⟨hNil, _⟩ := lstack_popInput_exec reg0 hpop [pref.reverse ++ w0, [], u2, [], []] rfl M hM []
      obtain ⟨t1, ht1, M1, hM1, s1⟩ := hNil rfl
      simp only [List.map_nil, exits3_zero] at s1
      have sJ := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape [pref.reverse ++ w0, [], u2, [], []] M1 [])
      simp only [exits2_zero] at sJ
      have hpy : pref = y := by simpa using hps
      have ht1' : t1 ≤ 3 * L0 + 50 := by omega
      refine ⟨t1 + 1, by simp only [stepB]; omega, _, execComp s1 sJ, ?_⟩
      dsimp only [post]
      simp only [hylt, ↓reduceIte]
      exact ⟨M1, hM1, u2, hu2, by rw [hpy]⟩
    · simp only [hylt, ↓reduceIte] at hk0
      have hprefL : pref.length = 2 ^ B - 1 := by
        have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
        omega
      have hsuf_ne : suf ≠ [] := by
        intro hn; rw [hn, List.append_nil] at hps; rw [← hps] at hylt; omega
      cases hsuf : suf with
      | nil => exact absurd hsuf hsuf_ne
      | cons b suf' =>
          have hnot_lt : ¬ (lsbVal u2 + 1 < 2 ^ u2.length) := by
            rw [hu2, hlsb, hprefL]
            have : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
            omega
          obtain ⟨_, hSome⟩ := lstack_popInput_exec reg0 hpop
            [pref.reverse ++ w0, [], u2, [], []] rfl M hM (b :: suf')
          obtain ⟨t1, ht1, M1, hM1, s1⟩ := hSome b suf' rfl
          have ht1' : t1 ≤ 7 * L0 + 110 := by omega
          have hL_le : (b :: pref.reverse ++ w0).length + u2.length + 1 ≤ L0 := by
            simp only [List.length_cons, List.length_append, List.length_reverse, hu2, hprefL, L0]
            have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
            have h2 : 2 ^ B ≤ y.length := Nat.le_of_not_lt hylt
            have h3 : 2 ^ B - 1 + 1 = 2 ^ B := Nat.sub_add_cancel h1
            have : 2 ^ B - 1 + 1 ≤ min y.length (2 ^ B) := by omega
            omega
          have hsuf'_drop : suf' = y.drop (2 ^ B) := by
            have hd := congrArg (List.drop (pref.length + 1)) hps
            rw [hsuf, List.drop_append] at hd
            have h1d : pref.drop (pref.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
            have h2d : pref.length + 1 - pref.length = 1 := by omega
            rw [h1d, h2d, List.nil_append, List.drop_succ_cons, List.drop_zero] at hd
            simpa only [hprefL, Nat.sub_add_cancel (Nat.one_le_pow B 2 (by decide))] using hd
          have hrunArm : ∀ (c : Bool) {baseB : Nat}, b = c →
              Installed (compileLStackBlock armBlock) p baseB
                (exits2 (base + (compileLStackBlock loopB).len) base) →
              ∃ t2 ≤ (B + 1) * (23 * L0 + 550) + 5 * L0 + 70, ∃ td,
                Executes (step p) (baseB, stLeftTape [c :: pref.reverse ++ w0, [], u2, [], []] M1 (suf'.map some)) t2
                  (base + (compileLStackBlock loopB).len, td) ∧ post td := by
            intro c baseB hc hbA
            obtain ⟨hInc, _, hC1⟩ := lstack_seq2_parts (by decide : 0 < 2) hbA
            obtain ⟨tI, htI, M2, hM2, hres⟩ :=
              lstackIncR2_exec hInc (c :: pref.reverse ++ w0) u2 M1 hM1 (suf'.map some)
            simp only [hnot_lt, ↓reduceIte] at hres
            obtain ⟨u2', u3', u4', hu23, hu4, sI⟩ := hres
            have hPosJ := compileLStackBlock_pos (.jump 0 : LStackBlock 5 2)
            have hPush := hC1.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at hPush
            have hJ0 := hC1.seq_right
            let regsP : List (List Bool) := [c :: pref.reverse ++ w0, [], u2', u3', u4']
            have hrtP : regsTotalLen regsP ≤ L0 := by
              simp only [regsP, regsTotalLen, List.length_cons, List.length_append, List.length_reverse,
                List.length_nil]
              have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
              have h2 : 2 ^ B ≤ y.length := Nat.le_of_not_lt hylt
              rw [hu2] at hu23
              omega
            obtain ⟨tP, htP, M3, hM3, sP⟩ := lstack_push_exec reg4 true hPush regsP rfl M2 hM2 (suf'.map some)
            simp only [regsP, show reg4.val = 4 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
              List.set, exits1_app] at sP
            have sJ := lstack_jump_exec (0 : Fin 2) hJ0
              (stLeftTape [c :: pref.reverse ++ w0, [], u2', u3', true :: u4'] M3 (suf'.map some))
            simp only [exits2_zero] at sJ
            have htI' : tI ≤ (B + 1) * (23 * L0 + 550) := by
              rw [hu2] at htI
              have hle : (c :: pref.reverse ++ w0).length + B + 1 ≤ L0 := by
                simp only [List.length_cons, List.length_append, List.length_reverse, L0]
                have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
                have h2 : 2 ^ B ≤ y.length := Nat.le_of_not_lt hylt
                omega
              exact le_trans htI (Nat.mul_le_mul_left _ (by omega))
            have htP' : tP ≤ 5 * L0 + 65 := by omega
            refine ⟨tI + (tP + 1), by omega, _, execComp sI (execComp sP sJ), ?_⟩
            dsimp only [post]
            simp only [hylt, ↓reduceIte]
            refine ⟨c :: pref.reverse ++ w0, u2', u3', u4', M3, hM3, ?_, by rw [hu2] at hu23; exact hu23,
              hu4, by rw [hsuf'_drop]⟩
            simp only [List.length_cons, List.length_append, List.length_reverse]
            have h1 : 1 ≤ 2 ^ B := Nat.one_le_pow B 2 (by decide)
            have h2 : 2 ^ B ≤ y.length := Nat.le_of_not_lt hylt
            omega
          cases hb : b
          · simp only [hb, Bool.false_eq_true, ↓reduceIte, show reg0.val = 0 from rfl,
              List.getElem_cons_zero, List.set, exits3_one, hsuf] at s1
            obtain ⟨t2, ht2, td, s2, hp⟩ := hrunArm false hb hc1
            exact ⟨t1 + t2, by simp only [stepB]; omega, td, execComp s1 s2, hp⟩
          · simp only [hb, ↓reduceIte, show reg0.val = 0 from rfl,
              List.getElem_cons_zero, List.set, exits3_two, hsuf] at s1
            obtain ⟨t2, ht2, td, s2, hp⟩ := hrunArm true hb hc2
            exact ⟨t1 + t2, by simp only [stepB]; omega, td, execComp s1 s2, hp⟩
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  let k0 : Nat := if y.length < 2 ^ B then y.length else 2 ^ B - 1
  have hk0_le : k0 ≤ Rlim := by
    dsimp only [k0, Rlim]
    by_cases h : y.length < 2 ^ B
    · simp only [h, ↓reduceIte, Nat.le_min]; exact ⟨le_rfl, le_of_lt h⟩
    · have h2le : 2 ^ B ≤ y.length := Nat.le_of_not_lt h
      simp only [h, ↓reduceIte, Nat.le_min]
      exact ⟨Nat.le_trans (Nat.sub_le _ 1) h2le, Nat.sub_le _ 1⟩
  obtain ⟨tL, htL, t_mid, hexL, hpost⟩ := lstack_loop_exec body hloop_inst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    k0 (stLeftTape [w0, [], List.replicate B false, [], []] M0 (y.map some))
    ⟨[], y, List.replicate B false, M0, hM0, rfl, List.length_replicate, lsbVal_replicate_false B,
      Nat.one_le_pow B 2 (by decide), rfl, by simp⟩
  obtain ⟨hpop4, hJ0, hJ1, hJ2⟩ := lstack_seq3_parts (by decide : 0 < 2) hinst.seq_right
  have htL' : tL ≤ (Rlim + 1) * stepB := by
    calc tL ≤ k0 * stepB + stepB := htL
      _ = (k0 + 1) * stepB := (Nat.succ_mul _ _).symm
      _ ≤ (Rlim + 1) * stepB := Nat.mul_le_mul_right _ (by omega)
  by_cases hylt : y.length < 2 ^ B
  · dsimp only [post] at hpost
    simp only [hylt, ↓reduceIte] at hpost ⊢
    obtain ⟨M1, hM1, u2, hu2, ht_mid⟩ := hpost
    subst ht_mid
    let regsP : List (List Bool) := [y.reverse ++ w0, [], u2, [], []]
    have hrtP : regsTotalLen regsP ≤ L0 := by
      simp only [regsP, regsTotalLen, List.length_append, List.length_reverse, List.length_nil, hu2, L0]
      omega
    obtain ⟨tP, htP, M', hM', sP⟩ := lstack_pop_exec reg4 hpop4 regsP rfl M1 hM1 []
    simp only [regsP, show reg4.val = 4 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
      List.tail_nil, List.set, exits3_zero] at sP
    have sJ := lstack_jump_exec (0 : Fin 2) hJ0 (stLeftTape regsP M' [])
    have htP' : tP ≤ 4 * L0 + 105 := by omega
    have htot : tL + (tP + 1) ≤ (Rlim + 1) * ((B + 1) * (23 * L0 + 550) + 18 * L0 + 340) := by
      have : tP + 1 ≤ (Rlim + 1) * (4 * L0 + 106) := by nlinarith
      simp only [stepB] at htL'; nlinarith
    exact ⟨tL + (tP + 1), htot, M', hM', u2, hu2, execComp hexL (execComp sP sJ)⟩
  · dsimp only [post] at hpost
    simp only [hylt, ↓reduceIte] at hpost ⊢
    obtain ⟨w0', u2, u3, u4, M1, hM1, hw0', hu23, hu4, ht_mid⟩ := hpost
    subst ht_mid
    let regsP : List (List Bool) := [w0', [], u2, u3, true :: u4]
    have hrtP : regsTotalLen regsP ≤ L0 := by
      have hmin : min y.length (2 ^ B) = 2 ^ B := Nat.min_eq_right (Nat.le_of_not_lt hylt)
      simp only [regsP, regsTotalLen, List.length_nil, List.length_append, List.length_cons,
        L0, hmin] at *
      omega
    obtain ⟨tP, htP, M', hM', sP⟩ := lstack_pop_exec reg4 hpop4 regsP rfl M1 hM1 (y.drop (2 ^ B) |>.map some)
    have htP' : tP ≤ 4 * L0 + 105 := by omega
    have htot : tL + (tP + 1) ≤ (Rlim + 1) * ((B + 1) * (23 * L0 + 550) + 18 * L0 + 340) := by
      have : tP + 1 ≤ (Rlim + 1) * (4 * L0 + 116) := by nlinarith
      simp only [stepB] at htL'; nlinarith
    simp only [regsP, show reg4.val = 4 from rfl, List.getElem_cons_succ, List.getElem_cons_zero,
      List.tail_cons, List.set, exits3_two] at sP
    have sJ := lstack_jump_exec (1 : Fin 2) hJ2
      (stLeftTape [w0', [], u2, u3, u4] M' (y.drop (2 ^ B) |>.map some))
    exact ⟨tL + (tP + 1), htot, _, execComp hexL (execComp sP sJ)⟩

/-- Restore `w` onto the right tape by popping `reg0` (`w.reverse`) via `pushRight`. -/
private def restoreInputBlock : LStackBlock 5 1 :=
  .loop (.seq3 (.pop reg0) (.jump 0)
    (.seq (.pushRight false) (.jump 1))
    (.seq (.pushRight true) (.jump 1)))

private theorem restoreInputBlock_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (compileLStackBlock restoreInputBlock) p base exits)
    (w : List Bool) (M0 : Nat) (hM0 : 2 ≤ M0) :
    ∃ t ≤ (w.length + 1) * (11 * w.length + 215), ∃ M' ≥ 2,
      Executes (step p) (base, stLeftTape [w.reverse, [], [], [], []] M0 []) t
        (exits 0, stLeftTape [[], [], [], [], []] M' (w.map some)) := by
  let body : LStackBlock 5 2 := .seq3 (.pop reg0) (.jump 0)
    (.seq (.pushRight false) (.jump 1)) (.seq (.pushRight true) (.jump 1))
  let L0 := w.length
  let stepB : Nat := 11 * L0 + 215
  let inv : Nat → TapeData → Prop := fun k td =>
    ∃ u v M, 2 ≤ M ∧ u.length = k ∧ u.reverse ++ v = w ∧
      td = stLeftTape [u, [], [], [], []] M (v.map some)
  let post : TapeData → Prop := fun td =>
    ∃ M ≥ 2, td = stLeftTape [[], [], [], [], []] M (w.map some)
  have hstep : ∀ n t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) →
      inv (n + 1) t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (base, t') ∧ inv n t' := by
    intro n t hb ⟨u, v, M, hM, hk, huv, htd⟩
    subst htd
    obtain ⟨hpop, _, hc1, hc2⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hrtA : regsTotalLen [u, [], [], [], []] ≤ L0 := by
      have : u.length ≤ w.length := by rw [← huv, List.length_append, List.length_reverse]; omega
      simp only [regsTotalLen, List.length_nil, L0]; omega
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg0 hpop [u, [], [], [], []] rfl M hM (v.map some)
    cases hu : u with
    | nil => simp [hu] at hk
    | cons b u' =>
        have hk' : u'.length = n := by simp [hu] at hk; omega
        have hrtB : regsTotalLen [u', [], [], [], []] ≤ L0 := by
          have : u.length ≤ w.length := by rw [← huv, List.length_append, List.length_reverse]; omega
          rw [hu, List.length_cons] at this
          simp only [regsTotalLen, List.length_nil, L0]; omega
        have huv' : u'.reverse ++ (b :: v) = w := by
          simpa only [hu, List.reverse_cons, List.append_assoc, List.singleton_append] using huv
        cases hb : b
        · simp only [hb, show reg0.val = 0 from rfl, hu, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_one] at s1
          have hPosJ := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
          have h1 := hc1.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at h1
          have h2 := hc1.seq_right
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := lstack_pushRight_exec false h1 [u', [], [], [], []] rfl M1 hM1 (v.map some)
          simp only [exits1_app] at s2
          have sJ := lstack_jump_exec (1 : Fin 2) h2 (stLeftTape [u', [], [], [], []] M2 (some false :: v.map some))
          simp only [exits2_one] at sJ
          have ht1' : t1 ≤ 4 * L0 + 105 := by omega
          have ht2' : t2 ≤ 7 * L0 + 95 := by omega
          exact ⟨t1 + (t2 + 1), by simp only [stepB]; omega, _, execComp s1 (execComp s2 sJ),
            ⟨u', false :: v, M2, hM2, hk', by rw [← hb]; exact huv', rfl⟩⟩
        · simp only [hb, show reg0.val = 0 from rfl, hu, List.getElem_cons_zero,
            List.tail_cons, List.set, exits3_two] at s1
          have hPosJ := compileLStackBlock_pos (.jump 1 : LStackBlock 5 2)
          have h1 := hc2.seq_left (Or.inr hPosJ); rw [entry_of_pos hPosJ] at h1
          have h2 := hc2.seq_right
          obtain ⟨t2, ht2, M2, hM2, s2⟩ := lstack_pushRight_exec true h1 [u', [], [], [], []] rfl M1 hM1 (v.map some)
          simp only [exits1_app] at s2
          have sJ := lstack_jump_exec (1 : Fin 2) h2 (stLeftTape [u', [], [], [], []] M2 (some true :: v.map some))
          simp only [exits2_one] at sJ
          have ht1' : t1 ≤ 4 * L0 + 105 := by omega
          have ht2' : t2 ≤ 7 * L0 + 95 := by omega
          exact ⟨t1 + (t2 + 1), by simp only [stepB]; omega, _, execComp s1 (execComp s2 sJ),
            ⟨u', true :: v, M2, hM2, hk', by rw [← hb]; exact huv', rfl⟩⟩
  have hzero : ∀ t, Installed (compileLStackBlock body) p base (exits2 (exits 0) base) → inv 0 t →
      ∃ stepT ≤ stepB, ∃ t', Executes (step p) (base, t) stepT (exits 0, t') ∧ post t' := by
    intro t hb ⟨u, v, M, hM, hk0, huv, htd⟩
    subst htd
    obtain ⟨hpop, hj0, _, _⟩ := lstack_seq3_parts (by decide : 0 < 2) hb
    have hnil : u = [] := List.eq_nil_of_length_eq_zero hk0
    subst hnil
    have hvw : v = w := by simpa using huv
    subst hvw
    have hrtA : regsTotalLen [[], [], [], [], []] ≤ L0 := by simp [regsTotalLen]
    obtain ⟨t1, ht1, M1, hM1, s1⟩ := lstack_pop_exec reg0 hpop [[], [], [], [], []] rfl M hM (v.map some)
    simp only [show reg0.val = 0 from rfl, List.getElem_cons_zero, List.tail_nil, List.set, exits3_zero] at s1
    have sJ := lstack_jump_exec (0 : Fin 2) hj0 (stLeftTape [[], [], [], [], []] M1 (v.map some))
    simp only [exits2_zero] at sJ
    have ht1' : t1 ≤ 4 * L0 + 105 := by omega
    exact ⟨t1 + 1, by simp only [stepB]; omega, _, execComp s1 sJ, ⟨M1, hM1, rfl⟩⟩
  have hbd : ∀ n, (n + 1) * stepB + stepB - (n * stepB + stepB) = stepB := fun n => by
    rw [Nat.succ_mul]; omega
  obtain ⟨tot, htot, t_end, hex, M', hM', ht_end⟩ := lstack_loop_exec body hinst inv post
    (fun n => n * stepB + stepB)
    (fun n t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hstep n t hb hinv
      exact ⟨st, by rw [hbd n]; exact hst, t', hs, hi, by rw [Nat.succ_mul]; omega⟩)
    (fun t hb hinv => by
      obtain ⟨st, hst, t', hs, hi⟩ := hzero t hb hinv
      exact ⟨st, by simpa only [Nat.zero_mul, Nat.zero_add] using hst, t', hs, hi⟩)
    w.length (stLeftTape [w.reverse, [], [], [], []] M0 [])
    ⟨w.reverse, [], M0, hM0, List.length_reverse, by simp, rfl⟩
  subst ht_end
  have htot' : tot ≤ (w.length + 1) * stepB := by simpa only [List.length_reverse, Nat.succ_mul] using htot
  exact ⟨tot, htot', M', hM', hex⟩

/-- Erase `n` cells left of `head = none` by stepping left and writing `none`. -/
private def repEraseLeft : Nat → Block 1
  | 0 => Block.nop
  | n + 1 => ((Block.atom 1).seq (Block.atom 3)).seq (repEraseLeft n)

private theorem repEraseLeft_len (n : Nat) : (repEraseLeft n).len = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repEraseLeft, Block.seq_len, Block.atom_len, ih]; omega

private theorem repEraseLeft_exec (n : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (repEraseLeft n) p base exits) (xs L R : List Symbol) (hxs : xs.length = n) :
    Executes (step p) (entry (repEraseLeft n) base exits, (xs ++ L, none, R)) (2 * n)
      (exits 0, (L, none, List.replicate n none ++ R)) := by
  induction n generalizing base xs R with
  | zero =>
      obtain rfl : xs = [] := List.eq_nil_of_length_eq_zero hxs
      simpa [repEraseLeft] using Executes.refl (exits 0, (L, none, R))
  | succ n ih =>
      cases xs with
      | nil => simp at hxs
      | cons hd xs' =>
          have hxs' : xs'.length = n := by simp at hxs; omega
          dsimp only [repEraseLeft] at hinst ⊢
          have hpos2 : 0 < ((Block.atom 1).seq (Block.atom 3)).len := by simp [Block.atom_len]
          have hleft : Installed ((Block.atom 1).seq (Block.atom 3)) p base
              (exits1 (entry (repEraseLeft n) (base + 2) exits)) := by
            by_cases hn : n = 0
            · subst hn; exact hinst.seq_left (Or.inl (by decide))
            · have hp : 0 < (repEraseLeft n).len := by rw [repEraseLeft_len]; omega
              exact hinst.seq_left (Or.inr hp)
          have hright := hinst.seq_right
          rw [entry_seq, entry_of_pos hpos2]
          have h1 := hleft.seq_left (Or.inl (by decide : 0 < (Block.atom 3).len))
          have h2 := hleft.seq_right
          have s1 := Block.atom_exec h1 (rfl : action 1 (hd :: (xs' ++ L), none, R) =
            some (xs' ++ L, hd, none :: R))
          rw [exits1_app, entry_of_pos (by decide : 0 < (Block.atom 3).len)] at s1
          have s2 := Block.atom_exec h2 (rfl : action 3 (xs' ++ L, hd, none :: R) =
            some (xs' ++ L, none, none :: R))
          rw [exits1_app] at s2
          have sTail := ih hright xs' (none :: R) hxs'
          have hrep : List.replicate n none ++ none :: R = List.replicate (n + 1) none ++ R := by
            rw [List.replicate_succ', List.append_assoc, List.singleton_append]
          rw [hrep] at sTail
          have s12Tail := execComp (execComp s1 s2) sTail
          simpa only [List.cons_append, show 1 + 1 + 2 * n = 2 * (n + 1) by omega] using s12Tail

/-- Step right across `n` blank cells (`none`) onto `none`. -/
private def repStepRightNone : Nat → Block 1
  | 0 => Block.nop
  | n + 1 => (Block.atom 2).seq (repStepRightNone n)

private theorem repStepRightNone_len (n : Nat) : (repStepRightNone n).len = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [repStepRightNone, Block.seq_len, Block.atom_len, ih]; omega

private theorem repStepRightNone_exec (n : Nat) {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed (repStepRightNone n) p base exits) (M : Nat) (R : List Symbol) :
    Executes (step p)
      (entry (repStepRightNone n) base exits,
        (List.replicate M none, none, List.replicate n none ++ R)) n
      (exits 0, (List.replicate (M + n) none, none, R)) := by
  induction n generalizing base M with
  | zero => simpa [repStepRightNone] using Executes.refl (exits 0, (List.replicate M none, none, R))
  | succ n ih =>
      dsimp only [repStepRightNone] at hinst ⊢
      have hleft : Installed (Block.atom 2) p base
          (exits1 (entry (repStepRightNone n) (base + 1) exits)) := by
        by_cases hn : n = 0
        · subst hn; exact hinst.seq_left (Or.inl (by decide))
        · have hp : 0 < (repStepRightNone n).len := by rw [repStepRightNone_len]; omega
          exact hinst.seq_left (Or.inr hp)
      have hright := hinst.seq_right
      rw [entry_seq, entry_of_pos (by decide : 0 < (Block.atom 2).len)]
      have hact : action 2 (List.replicate M none, none, List.replicate (n + 1) none ++ R) =
          some (List.replicate (M + 1) none, none, List.replicate n none ++ R) := by
        rw [List.replicate_succ (n := M), List.replicate_succ (n := n), List.cons_append]
        rfl
      have s1 := Block.atom_exec hleft hact
      rw [exits1_app] at s1
      have sTail := ih hright (M + 1)
      have hm : M + 1 + n = M + (n + 1) := by omega
      rw [hm] at sTail
      simpa only [Nat.add_comm 1 n] using execComp s1 sTail

/-- Erase the `5` empty-register sentinel cells from `stLeftTape [[], [], [], [], []] M ((b :: w').map some)`
and step right onto `(List.replicate (M + 10) none, some b, w'.map some)`. -/
private def wipeLeft5Block : Block 1 :=
  (repEraseLeft 9).seq ((repStepRightNone 9).seq (Block.atom 2))

private theorem wipeLeft5Block_pos : 0 < wipeLeft5Block.len := by
  simp only [wipeLeft5Block, Block.seq_len, repEraseLeft_len]; omega

private theorem wipeLeft5Block_exec {p : Program} {base : Nat} {exits : Fin 1 → Nat}
    (hinst : Installed wipeLeft5Block p base exits)
    (b : Bool) (w' : List Bool) (M : Nat) :
    Executes (step p)
      (base, stLeftTape [[], [], [], [], []] M ((b :: w').map some)) 28
      (exits 0, (List.replicate (M + 10) none, some b, w'.map some)) := by
  dsimp only [wipeLeft5Block] at hinst
  have h5pos : 0 < ((repStepRightNone 9).seq (Block.atom 2)).len := by
    simp only [Block.seq_len, Block.atom_len]; omega
  have hA := hinst.seq_left (Or.inr h5pos); rw [entry_of_pos h5pos] at hA
  have hB := hinst.seq_right.seq_left (Or.inl (by decide : 0 < (Block.atom 2).len))
  have hC := hinst.seq_right.seq_right
  have stEq : stLeftTape [[], [], [], [], []] M ((b :: w').map some) =
      ([some true, none, some true, none, some true, none, some true, none, some true] ++
        List.replicate M none, none, (b :: w').map some) := rfl
  rw [stEq]
  have sA := repEraseLeft_exec 9 hA
    [some true, none, some true, none, some true, none, some true, none, some true]
    (List.replicate M none) ((b :: w').map some) rfl
  rw [entry_of_pos (by rw [repEraseLeft_len]; omega), exits1_app] at sA
  have sB := repStepRightNone_exec 9 hB M ((b :: w').map some)
  rw [entry_of_pos (by rw [repStepRightNone_len]; omega), exits1_app] at sB
  have hactC : action 2 (List.replicate (M + 9) none, none, (b :: w').map some) =
      some (List.replicate (M + 10) none, some b, w'.map some) := by
    rw [List.map_cons, List.replicate_succ (n := M + 9)]
    rfl
  have sC := Block.atom_exec hC hactC
  have stot := execComp sA (execComp sB sC)
  simpa only [show 2 * 9 + 9 + 1 = 28 by decide, repEraseLeft_len, repStepRightNone_len] using stot

/-- Core left-stack prefix around a counter generator `ctrBlock` (`reg1 = false^(|x|+1) -> reg2 = false^B`),
exiting `0` with the original tape restored iff `|y| < 2^B`, or exiting `1` early once `2^B ≤ |y|`. -/
private def isolatePrefixLStack (ctrBlock : LStackBlock 5 1) : LStackBlock 5 2 :=
  .seq measureXBlock
    (.seq ctrBlock
      (seq2 scanInputLoop
        (.seq (drainReg reg2) (.seq restoreInputBlock (.jump 0)))
        (.jump 1)))

/-- Complete 2-exit `Block 2` witness-length-isolating prefix around `ctrBlock`. -/
private def witnessIsoPrefix (ctrBlock : LStackBlock 5 1) : Block 2 :=
  (Block.atom 1).seq
    ((stInitLeftRegs 5).seq
      ((compileLStackBlock (isolatePrefixLStack ctrBlock)).seq2
        (wipeLeft5Block.retarget (fun _ => (0 : Fin 2)))
        ((Block.atom 3).retarget (fun _ => (1 : Fin 2)))))

private theorem atom3_retarget_exec (f : Fin 1 → Fin 2) {p : Program} {base : Nat}
    {exits : Fin 2 → Nat}
    (hinst : Installed ((Block.atom 3).retarget f) p base exits) (td : TapeData) :
    Executes (step p) (base, td) 1 (exits (f 0), (td.1, none, td.2.2)) := by
  have h0 : action 3 td = some (td.1, none, td.2.2) := by rcases td with ⟨l, s, r⟩; rfl
  simpa only [exits1_app] using Block.atom_exec hinst.retarget h0

private theorem entry_pos_retarget {B : Block 1} (hpos : 0 < B.len) (f : Fin 1 → Fin 2)
    (base : Nat) (exits : Fin 2 → Nat) :
    entry (B.retarget f) base exits = base := by
  simp only [entry, Block.retarget_len, Nat.ne_of_gt hpos, ↓reduceIte]

private theorem witnessIsoPrefix_pos (ctrBlock : LStackBlock 5 1) :
    0 < (witnessIsoPrefix ctrBlock).len := by
  simp only [witnessIsoPrefix, Block.seq_len, Block.atom_len]; omega

private theorem bm_evaluate_mono {p : Program} {w : List Bool} {t1 t2 : Nat} {b : Bool}
    (hle : t1 ≤ t2) (he : evaluate p w t1 = some b) : evaluate p w t2 = some b := by
  obtain ⟨t, ht, f, hex, ho⟩ := (evaluate_spec p w t1 b).mp he
  exact (evaluate_spec p w t2 b).mpr ⟨t, le_trans ht hle, f, hex, ho⟩

private theorem valPolyComp_with_witness_to_bm_gen
    {f : Val → Val} (hf : ValPolyComp f) (L : List Bool → Bool)
    (W : Nat → Nat) (_hW : ∀ n, 1 ≤ W n)
    (ctrBlock : LStackBlock 5 1) (ctrTime : Nat → Nat)
    (hctr : ∀ {p : Program} {base : Nat} {exits : Fin 1 → Nat}
      (_hinst : Installed (compileLStackBlock ctrBlock) p base exits)
      (w0 : List Bool) (xLen : Nat) (M0 : Nat) (_hM0 : 2 ≤ M0) (R : List Symbol),
      w0.length ≤ 2 * xLen + 2 →
      ∃ t ≤ ctrTime xLen, ∃ M' ≥ 2,
        Executes (step p)
          (base, stLeftTape [w0, List.replicate (xLen + 1) false, [], [], []] M0 R) t
          (exits 0, stLeftTape [w0, [], List.replicate (W xLen) false, [], []] M' R))
    (hspec : ∀ x y : List Bool, ∃ b : Bool, f (wordToVal (bmPairWord x y)) = boolToVal b)
    (hiff : ∀ x : List Bool, L x = true ↔
      ∃ y : List Bool, y.length < 2 ^ W x.length ∧ f (wordToVal (bmPairWord x y)) = boolToVal true) :
    ∃ (p : Program) (c kp : Nat),
      (∀ x y : List Bool, ∃ b : Bool,
        evaluate p (bmPairWord x y)
          (c * ((x.length + 1) * (x.length + 1) + ctrTime x.length +
            (2 ^ W x.length + 1) * ((W x.length + 1) * (x.length + 2 ^ W x.length + W x.length + 1) +
              W x.length + 1) +
            (2 * x.length + 2 ^ W x.length + 3) ^ kp + 1)) = some b) ∧
      (∀ x : List Bool, L x = true ↔
        ∃ y : List Bool,
          evaluate p (bmPairWord x y)
            (c * ((x.length + 1) * (x.length + 1) + ctrTime x.length +
              (2 ^ W x.length + 1) * ((W x.length + 1) * (x.length + 2 ^ W x.length + W x.length + 1) +
                W x.length + 1) +
              (2 * x.length + 2 ^ W x.length + 3) ^ kp + 1)) = some true) := by
  let g : Val → Val := fun v => match f v with | .nil => .nil | .cons _ _ => .cons .nil .nil
  have hg : ValPolyComp g :=
    vp_ite hf (vp_const (.cons .nil .nil)) (vp_const .nil)
  let Pg : List Bool → Bool := fun w => match f (wordToVal w) with | .nil => false | .cons _ _ => true
  have hg_eq : ∀ w : List Bool, g (wordToVal w) = boolToVal (Pg w) := by
    intro w; dsimp only [g, Pg]
    cases f (wordToVal w) <;> rfl
  obtain ⟨p_bm, cp, kp, hp_bm⟩ := valPolyComp_to_bm hg hg_eq
  let prefB := witnessIsoPrefix ctrBlock
  let prog := prefB.branchProgram p_bm false
  have hB := (branchProgram_installed prefB p_bm false).1
  have hSeq2Pos : 0 < ((compileLStackBlock (isolatePrefixLStack ctrBlock)).seq2
      (wipeLeft5Block.retarget (fun _ => (0 : Fin 2)))
      ((Block.atom 3).retarget (fun _ => (1 : Fin 2)))).len := by
    have hpos := compileLStackBlock_pos (isolatePrefixLStack ctrBlock)
    simp only [Block.seq2, Block.seq_len, Block.retarget_len]
    omega
  have hAtom := hB.seq_left (Or.inr (by
    simp only [Block.seq_len]; exact Nat.add_pos_left (stInitLeftRegs_pos 5) _))
  have hInit := hB.seq_right.seq_left (Or.inr hSeq2Pos)
  obtain ⟨hIso, hWipeR, hNopR⟩ := hB.seq_right.seq_right.seq2_parts
    (Or.inr wipeLeft5Block_pos) (Or.inr (by simp only [Block.retarget_len, Block.atom_len]; omega))
  have hWipe := hWipeR.retarget
  let C := max (cp + 10000) 1000000
  have hrun : ∀ x y : List Bool,
        let F := C * ((x.length + 1) * (x.length + 1) + ctrTime x.length +
          (2 ^ W x.length + 1) * ((W x.length + 1) * (x.length + 2 ^ W x.length + W x.length + 1) +
            W x.length + 1) +
          (2 * x.length + 2 ^ W x.length + 3) ^ (kp + 2) + 1)
        (y.length < 2 ^ W x.length →
          evaluate prog (bmPairWord x y) F = some (Pg (bmPairWord x y))) ∧
        (¬ (y.length < 2 ^ W x.length) →
          evaluate prog (bmPairWord x y) F = some false) := by
      intro x y F
      let w := bmPairWord x y
      have hw_len : 2 ≤ w.length := by simp only [w, bmPairWord_length]; omega
      cases hpw : w with
      | nil => simp [hpw] at hw_len
      | cons b0 w' =>
          have sAtom := Block.atom_exec hAtom (rfl : action 1 ([], some b0, w'.map some) =
            some ([], none, (b0 :: w').map some))
          rw [exits1_app, entry_seq, entry_of_pos (stInitLeftRegs_pos 5)] at sAtom
          have sAtom0 : Executes (step prog) (initial w) 1
              (1, ([], none, w.map some)) := by
            rw [hpw]; exact sAtom
          obtain ⟨tInit, htInit, sInit⟩ := stInitLeftRegs_exec 5 hInit (w.map some)
          rw [entry_of_pos (stInitLeftRegs_pos 5), exits1_app,
            entry_of_pos hSeq2Pos] at sInit
          have sIso1 := hIso.seq_left (Or.inr (compileLStackBlock_pos _))
          rw [entry_of_pos (compileLStackBlock_pos _)] at sIso1
          obtain ⟨tMeas, htMeas, M1, hM1, sMeas⟩ := measureXBlock_exec sIso1 x y 2 le_rfl
          rw [exits1_app] at sMeas
          have sIso2 := hIso.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
          rw [entry_of_pos (compileLStackBlock_pos _)] at sIso2
          have hxenc_len : (encodeDelimX x).reverse.length ≤ 2 * x.length + 2 := by
            simp [encodeDelimX_length]
          obtain ⟨tCtr, htCtr, M2, hM2, sCtr⟩ :=
            hctr sIso2 (encodeDelimX x).reverse x.length M1 hM1 (y.map some) hxenc_len
          rw [exits1_app] at sCtr
          obtain ⟨hScan, hC0, hC1⟩ := lstack_seq2_parts (by decide : 0 < 2) hIso.seq_right.seq_right
          obtain ⟨tScan, htScan, hscanRes⟩ :=
            scanInputLoop_exec hScan (encodeDelimX x).reverse (W x.length) y M2 hM2
          let n := x.length
          let B := W n
          let L2 := (encodeDelimX x).reverse.length + min y.length (2 ^ B) + B + 2
          have hL2 : L2 ≤ 2 * (n + 2 ^ B + B + 3) := by
            have hmin : min y.length (2 ^ B) ≤ 2 ^ B := Nat.min_le_right _ _
            have hxlen : (encodeDelimX x).reverse.length = 2 * n + 2 := by
              simp [List.length_reverse, encodeDelimX_length, n]
            have hstep1 : 2 * n + 2 + min y.length (2 ^ B) + B + 2 ≤ 2 * n + 2 + 2 ^ B + B + 2 :=
              Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left hmin _) _) 2
            dsimp only [L2]
            rw [hxlen]
            calc 2 * n + 2 + min y.length (2 ^ B) + B + 2
                ≤ 2 * n + 2 + 2 ^ B + B + 2 := hstep1
              _ ≤ 2 * n + 2 * 2 ^ B + 2 * B + 6 := by
                  have h2p : 2 ^ B ≤ 2 * 2 ^ B := by
                    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 ^ B) (by decide : 1 ≤ 2)
                  omega
              _ = 2 * (n + 2 ^ B + B + 3) := by ring
          have htInit' : tInit ≤ 31 := by omega
          have htMeas' : tMeas ≤ 410 * (n + 1) * (n + 1) := by
            have : 60 * (n + 1) + 350 ≤ 410 * (n + 1) := by omega
            have : tMeas ≤ (n + 1) * (60 * (n + 1) + 350) := htMeas
            nlinarith
          have htScan' : tScan ≤ (2 ^ B + 1) * ((B + 1) * (46 * (n + 2 ^ B + B + 3) + 550) +
              36 * (n + 2 ^ B + B + 3) + 340) := by
            have hmin : min y.length (2 ^ B) ≤ 2 ^ B := Nat.min_le_right _ _
            have hb1 : (B + 1) * (23 * L2 + 550) + 18 * L2 + 340 ≤
                (B + 1) * (46 * (n + 2 ^ B + B + 3) + 550) + 36 * (n + 2 ^ B + B + 3) + 340 := by
              have ha : 23 * L2 + 550 ≤ 46 * (n + 2 ^ B + B + 3) + 550 := by linarith [hL2]
              have hb : 18 * L2 + 340 ≤ 36 * (n + 2 ^ B + B + 3) + 340 := by linarith [hL2]
              exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ ha) (by omega)) (by omega)
            have : (min y.length (2 ^ B) + 1) * ((B + 1) * (23 * L2 + 550) + 18 * L2 + 340) ≤
                (2 ^ B + 1) * ((B + 1) * (46 * (n + 2 ^ B + B + 3) + 550) +
                  36 * (n + 2 ^ B + B + 3) + 340) :=
              Nat.mul_le_mul (Nat.add_le_add_right hmin 1) hb1
            exact le_trans htScan this
          have hPolyScan : (2 ^ B + 1) * ((B + 1) * (46 * (n + 2 ^ B + B + 3) + 550) +
                36 * (n + 2 ^ B + B + 3) + 340) ≤
              5000 * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) := by
            have hge1 : 1 ≤ n + 2 ^ B + B + 1 := Nat.succ_pos _
            have hge2 : 1 ≤ 2 ^ B + 1 := Nat.succ_pos _
            have hge3 : 1 ≤ B + 1 := Nat.succ_pos _
            have hinner : (B + 1) * (46 * (n + 2 ^ B + B + 3) + 550) +
                  36 * (n + 2 ^ B + B + 3) + 340 ≤
                5000 * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1) := by
              nlinarith
            have := Nat.mul_le_mul_left (2 ^ B + 1) hinner
            linarith
          constructor
          · intro hylt
            simp only [hylt, ↓reduceIte] at hscanRes
            obtain ⟨M3, hM3, u2, hu2, sScan⟩ := hscanRes
            rw [exits2_zero] at sScan
            have hDrain := hC0.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hDrain
            let regsD : List (List Bool) := [y.reverse ++ (encodeDelimX x).reverse, [], u2, [], []]
            obtain ⟨tDrain, htDrain, M4, hM4, sDrain⟩ :=
              drainReg_exec reg2 hDrain regsD rfl M3 hM3 []
            simp only [regsD, show reg2.val = 2 from rfl, List.getElem_cons_succ,
              List.getElem_cons_zero, List.set, exits1_app,
              entry_seq, entry_of_pos (compileLStackBlock_pos _)] at sDrain
            simp only [regsD, show reg2.val = 2 from rfl, List.getElem_cons_succ,
              List.getElem_cons_zero, hu2] at htDrain
            have hRest := hC0.seq_right.seq_left (Or.inr (compileLStackBlock_pos _))
            rw [entry_of_pos (compileLStackBlock_pos _)] at hRest
            have hrevApp : y.reverse ++ (encodeDelimX x).reverse = w.reverse := by
              simp [w, bmPairWord, List.reverse_append]
            obtain ⟨tRest, htRest, M5, hM5, sRest⟩ := restoreInputBlock_exec hRest w M4 hM4
            rw [exits1_app, ← hrevApp] at sRest
            have sJ := lstack_jump_exec (0 : Fin 2) hC0.seq_right.seq_right
              (stLeftTape [[], [], [], [], []] M5 (w.map some))
            rw [exits2_zero, entry_pos_retarget wipeLeft5Block_pos] at sJ
            have sWipe := wipeLeft5Block_exec hWipe b0 w' M5
            rw [exits2_zero, ← hpw] at sWipe
            have s01 := execComp sAtom0 sInit
            have s02 := execComp s01 sMeas
            have s03 := execComp s02 sCtr
            have s04 := execComp s03 sScan
            have s05 := execComp s04 sDrain
            have s06 := execComp s05 sRest
            have s07 := execComp s06 sJ
            have htot0 := execComp s07 sWipe
            have hw_ub : w.length ≤ 2 * n + 2 ^ B + 2 := by
              simp only [w, bmPairWord_length, n, B]; omega
            have htDrain' : tDrain ≤ 1000 * ((B + 1) * (n + 2 ^ B + B + 1)) := by
              have hrtD : regsTotalLen regsD ≤ 2 * n + 2 ^ B + B + 2 := by
                simp only [regsD, regsTotalLen, List.length_append, List.length_reverse,
                  encodeDelimX_length, List.length_nil, hu2, n, B]; omega
              nlinarith
            have htRest' : tRest ≤ 5000 * ((2 * n + 2 ^ B + 3) ^ 2) := by
              have h1 : w.length + 1 ≤ 2 * n + 2 ^ B + 3 := by omega
              have h2 : 11 * w.length + 215 ≤ 5000 * (2 * n + 2 ^ B + 3) := by omega
              calc tRest ≤ (w.length + 1) * (11 * w.length + 215) := htRest
                _ ≤ (2 * n + 2 ^ B + 3) * (5000 * (2 * n + 2 ^ B + 3)) := Nat.mul_le_mul h1 h2
                _ = 5000 * (2 * n + 2 ^ B + 3) ^ 2 := by ring
            have hbm_t : cp * (w.length + 1) ^ kp ≤ cp * (2 * n + 2 ^ B + 3) ^ (kp + 2) := by
              have hle : w.length + 1 ≤ 2 * n + 2 ^ B + 3 := by omega
              have hpow1 : (w.length + 1) ^ kp ≤ (2 * n + 2 ^ B + 3) ^ kp :=
                Nat.pow_le_pow_left hle kp
              have hpow2 : (2 * n + 2 ^ B + 3) ^ kp ≤ (2 * n + 2 ^ B + 3) ^ (kp + 2) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              exact Nat.mul_le_mul_left cp (le_trans hpow1 hpow2)
            have ht0_le : 1 + tInit + tMeas + tCtr + tScan + tDrain + tRest + 1 + 28 +
                cp * (w.length + 1) ^ kp ≤ F := by
              have hrest_pow : (2 * n + 2 ^ B + 3) ^ 2 ≤ (2 * n + 2 ^ B + 3) ^ (kp + 2) :=
                Nat.pow_le_pow_right (Nat.le_trans (by decide : 1 ≤ 3) (Nat.le_add_left 3 _))
                  (Nat.le_add_left 2 kp)
              have hC_ge : 1000000 ≤ C := le_max_right _ _
              have hC_cp1 : cp + 10000 ≤ C := le_max_left (cp + 10000) 1000000
              have hC_cp : cp + 5000 ≤ C :=
                le_trans (Nat.add_le_add_left (by decide : 5000 ≤ 10000) cp) hC_cp1
              have h410 : 410 ≤ C := le_trans (by decide) hC_ge
              have h1C : 1 ≤ C := le_trans (by decide) hC_ge
              have h6000 : 6000 ≤ C := le_trans (by decide) hC_ge
              have hpow_sum : tRest + cp * (w.length + 1) ^ kp ≤
                  C * (2 * n + 2 ^ B + 3) ^ (kp + 2) := by
                have hR : tRest ≤ 5000 * (2 * n + 2 ^ B + 3) ^ (kp + 2) :=
                  le_trans htRest' (Nat.mul_le_mul_left 5000 hrest_pow)
                have hadd : tRest + cp * (w.length + 1) ^ kp ≤
                    (5000 + cp) * (2 * n + 2 ^ B + 3) ^ (kp + 2) := by
                  rw [Nat.add_mul]; exact Nat.add_le_add hR hbm_t
                exact le_trans hadd (Nat.mul_le_mul_right _ (Nat.add_comm 5000 cp ▸ hC_cp))
              have hscan_all : tScan + tDrain ≤
                  C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) := by
                have htS : tScan ≤ 5000 * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) :=
                  le_trans htScan' hPolyScan
                have htD : tDrain ≤ 1000 * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) := by
                  refine le_trans htDrain' (Nat.mul_le_mul_left 1000 ?_)
                  have hge : 1 ≤ 2 ^ B + 1 := Nat.succ_pos _
                  exact le_trans (Nat.le_add_right _ (B + 1))
                    (Nat.le_mul_of_pos_left ((B + 1) * (n + 2 ^ B + B + 1) + B + 1) hge)
                have h6 : tScan + tDrain ≤
                    (5000 + 1000) * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) := by
                  rw [Nat.add_mul]; exact Nat.add_le_add htS htD
                exact le_trans h6 (Nat.mul_le_mul_right _ h6000)
              have hm410 : 410 * (n + 1) * (n + 1) = 410 * ((n + 1) * (n + 1)) := Nat.mul_assoc 410 _ _
              have hmeas_le : tMeas ≤ C * ((n + 1) * (n + 1)) :=
                le_trans (hm410 ▸ htMeas') (Nat.mul_le_mul_right ((n + 1) * (n + 1)) h410)
              have hctr_le : tCtr ≤ C * ctrTime n :=
                le_trans htCtr (Nat.le_mul_of_pos_left (ctrTime n) h1C)
              have hconst : 1 + tInit + 1 + 28 ≤ C :=
                le_trans (Nat.add_le_add_right (Nat.add_le_add_right
                  (Nat.add_le_add_left htInit' 1) 1) 28) (le_trans (by decide) hC_ge)
              have hsum : tMeas + tCtr + (tScan + tDrain) + (tRest + cp * (w.length + 1) ^ kp) +
                  (1 + tInit + 1 + 28) ≤ F := by
                have hF_eq : F = C * ((n + 1) * (n + 1)) + C * ctrTime n +
                    C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) +
                    C * (2 * n + 2 ^ B + 3) ^ (kp + 2) + C := by
                  dsimp only [F, n, B]; ring
                rw [hF_eq]
                exact Nat.add_le_add
                  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmeas_le hctr_le) hscan_all) hpow_sum)
                  hconst
              have hrearr : 1 + tInit + tMeas + tCtr + tScan + tDrain + tRest + 1 + 28 +
                  cp * (w.length + 1) ^ kp =
                  tMeas + tCtr + (tScan + tDrain) + (tRest + cp * (w.length + 1) ^ kp) +
                  (1 + tInit + 1 + 28) := by ring
              rw [hrearr]; exact hsum
            have hcfg : toConfig (prefB.len + 2, (List.replicate (M5 + 10) none, some b0, w'.map some)) =
                toConfig (BinarySubroutineComposition.shiftConfig (prefB.len + 2) (initial w)) := by
              rw [hpw]
              generalize prefB.len + 2 = q_ex0
              have hsh : BinarySubroutineComposition.shiftConfig q_ex0 (initial (b0 :: w')) =
                  (q_ex0, ([], some b0, w'.map some)) := rfl
              rw [hsh]
              exact BinaryTapeCongruence.left_blanks q_ex0 (M5 + 10) (some b0) (w'.map some)
            have htot0' : Executes (step (prefB.branchProgram p_bm false)) (initial w)
                (1 + tInit + tMeas + tCtr + tScan + tDrain + tRest + 1 + 28)
                (prefB.len + 2, (List.replicate (M5 + 10) none, some b0, w'.map some)) := by
              simpa only [Nat.add_assoc] using htot0
            exact branchProgram_exit0_eval ht0_le htot0' hcfg (hp_bm w)
          · intro hynlt
            simp only [hynlt, ↓reduceIte] at hscanRes
            obtain ⟨td, sScan⟩ := hscanRes
            have sJ1 := lstack_jump_exec (1 : Fin 2) hC1 td
            rw [exits2_one, entry_pos_retarget (by decide : 0 < (Block.atom 3).len)] at sJ1
            have sAtom1 := atom3_retarget_exec (fun _ => (1 : Fin 2)) hNopR td
            rw [exits2_one] at sAtom1
            have hBaseAtom :
                0 + (Block.atom 1).len + (stInitLeftRegs 5).len +
                  (compileLStackBlock (isolatePrefixLStack ctrBlock)).len +
                  (wipeLeft5Block.retarget (fun _ : Fin 1 => (0 : Fin 2))).len =
                1 + (stInitLeftRegs 5).len + (compileLStackBlock (isolatePrefixLStack ctrBlock)).len +
                  wipeLeft5Block.len := by
              simp only [Block.retarget_len, Block.atom_len, Nat.zero_add]
            rw [hBaseAtom] at sAtom1
            have s01 := execComp sAtom0 sInit
            have s02 := execComp s01 sMeas
            have s03 := execComp s02 sCtr
            have s04 := execComp s03 sScan
            have s05 := execComp s04 sJ1
            have s06 := execComp s05 sAtom1
            have sScan' : Executes (step (prefB.branchProgram p_bm false)) (initial (bmPairWord x y))
                (1 + tInit + tMeas + tCtr + tScan + 1 + 1) (prefB.len, (td.1, none, td.2.2)) := by
              simpa only [Nat.add_assoc] using s06
            have htot_le : (1 + tInit + tMeas + tCtr + tScan + 1 + 1) + 1 ≤ F := by
              have hC_ge : 1000000 ≤ C := le_max_right _ _
              have h410 : 410 ≤ C := le_trans (by decide) hC_ge
              have h1C : 1 ≤ C := le_trans (by decide) hC_ge
              have h5000 : 5000 ≤ C := le_trans (by decide) hC_ge
              have htS : tScan ≤ 5000 * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) :=
                le_trans htScan' hPolyScan
              have hm410 : 410 * (n + 1) * (n + 1) = 410 * ((n + 1) * (n + 1)) := Nat.mul_assoc 410 _ _
              have hmeas_le : tMeas ≤ C * ((n + 1) * (n + 1)) :=
                le_trans (hm410 ▸ htMeas') (Nat.mul_le_mul_right ((n + 1) * (n + 1)) h410)
              have hctr_le : tCtr ≤ C * ctrTime n :=
                le_trans htCtr (Nat.le_mul_of_pos_left (ctrTime n) h1C)
              have hscan_le : tScan ≤ C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) :=
                le_trans htS (Nat.mul_le_mul_right ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) h5000)
              have h1_le : 1 + tInit + 1 + 1 + 1 ≤ C :=
                le_trans (Nat.add_le_add_right (Nat.add_le_add_right
                  (Nat.add_le_add_right (Nat.add_le_add_left htInit' 1) 1) 1) 1)
                  (le_trans (by decide : 1 + 31 + 1 + 1 + 1 ≤ 1000000) hC_ge)
              have hsum1 : tMeas + tCtr + tScan + (1 + tInit + 1 + 1 + 1) ≤
                  C * ((n + 1) * (n + 1)) + C * ctrTime n +
                    C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) + C :=
                Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmeas_le hctr_le) hscan_le) h1_le
              have hsum2 : C * ((n + 1) * (n + 1)) + C * ctrTime n +
                    C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) + C ≤
                  C * ((n + 1) * (n + 1)) + C * ctrTime n +
                    C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) +
                    C * (2 * n + 2 ^ B + 3) ^ (kp + 2) + C :=
                Nat.add_le_add_right (Nat.le_add_right _ _) C
              have hF_eq : F = C * ((n + 1) * (n + 1)) + C * ctrTime n +
                  C * ((2 ^ B + 1) * ((B + 1) * (n + 2 ^ B + B + 1) + B + 1)) +
                  C * (2 * n + 2 ^ B + 3) ^ (kp + 2) + C := by
                dsimp only [F, n, B]; ring
              rw [hF_eq]
              have hrearr : (1 + tInit + tMeas + tCtr + tScan + 1 + 1) + 1 =
                  tMeas + tCtr + tScan + (1 + tInit + 1 + 1 + 1) := by ring
              rw [hrearr]
              exact le_trans hsum1 hsum2
            exact branchProgram_exit1_eval htot_le sScan'
  refine ⟨prog, C, kp + 2, ?_, ?_⟩
  · intro x y
    by_cases hylt : y.length < 2 ^ W x.length
    · exact ⟨Pg (bmPairWord x y), (hrun x y).1 hylt⟩
    · exact ⟨false, (hrun x y).2 hylt⟩
  · intro x
    rw [hiff x]
    constructor
    · rintro ⟨y, hylt, hft⟩
      refine ⟨y, ?_⟩
      rw [(hrun x y).1 hylt]
      dsimp only [Pg]; rw [hft]; rfl
    · rintro ⟨y, hev⟩
      by_cases hylt : y.length < 2 ^ W x.length
      · rw [(hrun x y).1 hylt] at hev
        have hPg : Pg (bmPairWord x y) = true := Option.some.inj hev
        obtain ⟨b, hb⟩ := hspec x y
        refine ⟨y, hylt, ?_⟩
        dsimp only [Pg] at hPg
        rw [hb] at hPg ⊢
        cases b <;> simp_all [boolToVal]
      · rw [(hrun x y).2 hylt] at hev
        exact absurd hev (by decide)

/-- Witness-capped `ValPolyComp` verifier whose witness length is `≤ 2 ^ (K * (n + 1)) - 1` compiles
into a clocked `InBM_NE` `BinaryMachine` verifier. -/
theorem valPolyComp_with_witness_to_bm_ne {f : Val → Val} (hf : ValPolyComp f) (K : Nat) (hK : 1 ≤ K)
    (L : List Bool → Bool)
    (hspec : ∀ x y : List Bool, ∃ b : Bool, f (wordToVal (bmPairWord x y)) = boolToVal b)
    (hiff : ∀ x : List Bool, L x = true ↔
      ∃ y : List Bool, y.length < 2 ^ (K * (x.length + 1)) ∧ f (wordToVal (bmPairWord x y)) = boolToVal true) :
    WilliamsBinaryInstantiation.InBM_NE L := by
  let W : Nat → Nat := fun n => K * (n + 1)
  have hW : ∀ n, 1 ≤ W n := fun n => Nat.le_trans hK (Nat.le_mul_of_pos_right K (Nat.succ_pos n))
  let Lc : Nat → Nat := fun n => 4 * (n + 1) + K * (n + 1) + K
  let ctrTime : Nat → Nat := fun n => (n + 2) * (K * (5 * Lc n + 65) + 4 * Lc n + 120)
  obtain ⟨p, c, kp, hEval, hAcc⟩ := valPolyComp_with_witness_to_bm_gen hf L W hW (mulConstCtr K) ctrTime
    (fun hinst w0 xLen M0 hM0 R hw0 => by
      obtain ⟨t, ht, M', hM', s⟩ := mulConstCtr_exec K hinst w0 (List.replicate (xLen + 1) false) M0 hM0 R
      simp only [List.length_replicate] at ht s
      refine ⟨t, le_trans ht (Nat.mul_le_mul_left _ ?_), M', hM', s⟩
      have hrt : regsTotalLen [w0, List.replicate (xLen + 1) false, [], [], []] + K * (xLen + 1) + K ≤ Lc xLen := by
        simp only [regsTotalLen, List.length_replicate, List.length_nil, Lc]; omega
      nlinarith)
    hspec hiff
  let k_ne := 4 * K + 2 * kp + 4 + K * kp
  let C_ne := c * (1000 * (K + 1) ^ 2 + 10 ^ (kp + 4) + 100)
  refine ⟨k_ne, p, C_ne, ?_⟩
  have hbound : ∀ n,
      c * ((n + 1) * (n + 1) + ctrTime n +
        (2 ^ W n + 1) * ((W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1) +
        (2 * n + 2 ^ W n + 3) ^ kp + 1) ≤
      C_ne * (2 ^ (k_ne * (n + 1)) + n + 1) := by
    intro n
    have hn_pow : n + 1 ≤ 2 ^ (n + 1) := by
      have := Nat.lt_two_pow_self (n := n + 1); omega
    have hW_pow : W n ≤ K * 2 ^ (n + 1) := by
      dsimp only [W]; exact Nat.mul_le_mul_left K hn_pow
    have h2W : 2 ^ W n = (2 ^ (n + 1)) ^ K := by
      dsimp only [W]; rw [Nat.mul_comm, Nat.pow_mul]
    have hpow_le : ∀ a, a ≤ k_ne → 2 ^ (a * (n + 1)) ≤ 2 ^ (k_ne * (n + 1)) := fun a ha =>
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right (n + 1) ha)
    have hB_le_2W : W n ≤ K * 2 ^ (n + 1) := by dsimp only [W]; nlinarith
    have hW1_le : W n + 1 ≤ (K + 1) * 2 ^ (n + 1) := by nlinarith [Nat.one_le_pow (n + 1) 2 (by decide)]
    have h2n3_le : 2 * n + 2 ^ W n + 3 ≤ 4 * 2 ^ ((K + 1) * (n + 1)) := by
      have h1 : 2 * n + 3 ≤ 3 * 2 ^ (n + 1) := by nlinarith
      have h2 : 2 ^ (n + 1) ≤ 2 ^ ((K + 1) * (n + 1)) :=
        Nat.pow_le_pow_right (by decide) (by nlinarith)
      have h3 : 2 ^ W n ≤ 2 ^ ((K + 1) * (n + 1)) := by
        dsimp only [W]; exact Nat.pow_le_pow_right (by decide) (by nlinarith)
      omega
    have hpowkp : (2 * n + 2 ^ W n + 3) ^ kp ≤ 4 ^ kp * 2 ^ ((K * kp + kp) * (n + 1)) := by
      calc (2 * n + 2 ^ W n + 3) ^ kp ≤ (4 * 2 ^ ((K + 1) * (n + 1))) ^ kp := Nat.pow_le_pow_left h2n3_le kp
        _ = 4 ^ kp * (2 ^ ((K + 1) * (n + 1))) ^ kp := Nat.mul_pow _ _ _
        _ = 4 ^ kp * 2 ^ (((K + 1) * kp) * (n + 1)) := by rw [← Nat.pow_mul]; ring_nf
        _ = 4 ^ kp * 2 ^ ((K * kp + kp) * (n + 1)) := by ring_nf
    have h4kp : 4 ^ kp ≤ 10 ^ (kp + 4) := Nat.le_trans (Nat.pow_le_pow_left (by decide : 4 ≤ 10) kp)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have h2pow_k : 2 ^ (k_ne * (n + 1)) ≥ 1 := Nat.one_le_pow _ 2 (by decide)
    have h_e1 : (n + 1) * (n + 1) ≤ 2 ^ (k_ne * (n + 1)) := by
      calc (n + 1) * (n + 1) ≤ 2 ^ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul hn_pow hn_pow
        _ = 2 ^ (2 * (n + 1)) := by rw [← Nat.pow_add]; ring_nf
        _ ≤ 2 ^ (k_ne * (n + 1)) := hpow_le 2 (by simp [k_ne]; omega)
    have h_e2 : ctrTime n ≤ 200 * (K + 1) ^ 2 * 2 ^ (k_ne * (n + 1)) := by
      have h2pow_n1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow (n + 1) 2 (by decide)
      have hc1 : n + 2 ≤ 2 * 2 ^ (n + 1) := by omega
      have hc2 : Lc n ≤ (2 * K + 4) * 2 ^ (n + 1) := by simp only [Lc]; nlinarith
      have hc3 : K * (5 * Lc n + 65) + 4 * Lc n + 120 ≤ 100 * (K + 1) ^ 2 * 2 ^ (n + 1) := by
        nlinarith
      calc ctrTime n ≤ (2 * 2 ^ (n + 1)) * (100 * (K + 1) ^ 2 * 2 ^ (n + 1)) := Nat.mul_le_mul hc1 hc3
        _ = 200 * (K + 1) ^ 2 * (2 ^ (n + 1) * 2 ^ (n + 1)) := by ring
        _ = 200 * (K + 1) ^ 2 * 2 ^ (2 * (n + 1)) := by rw [← Nat.pow_add]; ring_nf
        _ ≤ 200 * (K + 1) ^ 2 * 2 ^ (k_ne * (n + 1)) := Nat.mul_le_mul_left _ (hpow_le 2 (by simp [k_ne]; omega))
    have h_e3 : (2 ^ W n + 1) * ((W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1) ≤
        500 * (K + 1) ^ 2 * 2 ^ (k_ne * (n + 1)) := by
      have ha : 2 ^ W n + 1 ≤ 2 * 2 ^ (K * (n + 1)) := by
        have : 1 ≤ 2 ^ W n := Nat.one_le_pow _ 2 (by decide)
        dsimp only [W] at *; omega
      have hb1 : n + 2 ^ W n + W n + 1 ≤ (K + 3) * 2 ^ (K * (n + 1)) := by
        have h1 : 2 ^ (n + 1) ≤ 2 ^ (K * (n + 1)) :=
          Nat.pow_le_pow_right (by decide) (by nlinarith)
        nlinarith
      have hb2 : (W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1 ≤
          10 * (K + 1) ^ 2 * 2 ^ ((K + 1) * (n + 1)) := by
        have h2 : 2 ^ (n + 1) * 2 ^ (K * (n + 1)) = 2 ^ ((K + 1) * (n + 1)) := by
          rw [← Nat.pow_add]; ring_nf
        have h1 : (W n + 1) * (n + 2 ^ W n + W n + 1) ≤
            (K + 1) * (K + 3) * 2 ^ ((K + 1) * (n + 1)) := by
          calc (W n + 1) * (n + 2 ^ W n + W n + 1)
              ≤ ((K + 1) * 2 ^ (n + 1)) * ((K + 3) * 2 ^ (K * (n + 1))) := Nat.mul_le_mul hW1_le hb1
            _ = (K + 1) * (K + 3) * (2 ^ (n + 1) * 2 ^ (K * (n + 1))) := by ring
            _ = (K + 1) * (K + 3) * 2 ^ ((K + 1) * (n + 1)) := by rw [h2]
        have h3 : W n + 1 ≤ (K + 1) ^ 2 * 2 ^ ((K + 1) * (n + 1)) := by
          have : 2 ^ (n + 1) ≤ 2 ^ ((K + 1) * (n + 1)) :=
            Nat.pow_le_pow_right (by decide) (by nlinarith)
          nlinarith
        have h4 : (K + 1) * (K + 3) + (K + 1) ^ 2 ≤ 10 * (K + 1) ^ 2 := by nlinarith
        have h5 := Nat.mul_le_mul_right (2 ^ ((K + 1) * (n + 1))) h4
        linarith
      have hprod : (2 * 2 ^ (K * (n + 1))) * (10 * (K + 1) ^ 2 * 2 ^ ((K + 1) * (n + 1))) =
          20 * (K + 1) ^ 2 * 2 ^ ((2 * K + 1) * (n + 1)) := by
        calc (2 * 2 ^ (K * (n + 1))) * (10 * (K + 1) ^ 2 * 2 ^ ((K + 1) * (n + 1)))
            = 20 * (K + 1) ^ 2 * (2 ^ (K * (n + 1)) * 2 ^ ((K + 1) * (n + 1))) := by ring
          _ = 20 * (K + 1) ^ 2 * 2 ^ ((2 * K + 1) * (n + 1)) := by rw [← Nat.pow_add]; ring_nf
      calc (2 ^ W n + 1) * ((W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1)
          ≤ (2 * 2 ^ (K * (n + 1))) * (10 * (K + 1) ^ 2 * 2 ^ ((K + 1) * (n + 1))) := Nat.mul_le_mul ha hb2
        _ = 20 * (K + 1) ^ 2 * 2 ^ ((2 * K + 1) * (n + 1)) := hprod
        _ ≤ 500 * (K + 1) ^ 2 * 2 ^ (k_ne * (n + 1)) := by
            have := hpow_le (2 * K + 1) (by simp [k_ne]; omega)
            nlinarith
    have h_e4 : (2 * n + 2 ^ W n + 3) ^ kp ≤ 10 ^ (kp + 4) * 2 ^ (k_ne * (n + 1)) := by
      have := hpow_le (K * kp + kp) (by simp [k_ne]; omega)
      calc (2 * n + 2 ^ W n + 3) ^ kp ≤ 4 ^ kp * 2 ^ ((K * kp + kp) * (n + 1)) := hpowkp
        _ ≤ 10 ^ (kp + 4) * 2 ^ (k_ne * (n + 1)) := Nat.mul_le_mul h4kp this
    have hsum_all : (n + 1) * (n + 1) + ctrTime n +
        (2 ^ W n + 1) * ((W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1) +
        (2 * n + 2 ^ W n + 3) ^ kp + 1 ≤
        (1000 * (K + 1) ^ 2 + 10 ^ (kp + 4) + 100) * 2 ^ (k_ne * (n + 1)) := by
      nlinarith
    calc c * ((n + 1) * (n + 1) + ctrTime n +
          (2 ^ W n + 1) * ((W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1) +
          (2 * n + 2 ^ W n + 3) ^ kp + 1)
        ≤ c * ((1000 * (K + 1) ^ 2 + 10 ^ (kp + 4) + 100) * 2 ^ (k_ne * (n + 1))) :=
          Nat.mul_le_mul_left c hsum_all
      _ = C_ne * 2 ^ (k_ne * (n + 1)) := by ring
      _ ≤ C_ne * (2 ^ (k_ne * (n + 1)) + n + 1) := Nat.mul_le_mul_left C_ne (by omega)
  refine fun x => ⟨fun y => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hEval x y
    exact ⟨b, bm_evaluate_mono (hbound x.length) hb⟩
  · rw [hAcc x]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, bm_evaluate_mono (hbound x.length) hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := hEval x y
      have hs := bm_evaluate_mono (hbound x.length) hb
      rw [hy] at hs
      cases hs
      exact ⟨y, hb⟩

/-- Witness-capped `ValPolyComp` verifier whose witness length is `≤ 2 ^ ((n + 1) ^ kw) - 1` compiles
into a clocked `InBM_NEXP` `BinaryMachine` verifier. -/
theorem valPolyComp_with_witness_to_bm_nexp {f : Val → Val} (hf : ValPolyComp f) (kw : Nat)
    (L : List Bool → Bool)
    (hspec : ∀ x y : List Bool, ∃ b : Bool, f (wordToVal (bmPairWord x y)) = boolToVal b)
    (hiff : ∀ x : List Bool, L x = true ↔
      ∃ y : List Bool, y.length < 2 ^ ((x.length + 1) ^ kw) ∧
        f (wordToVal (bmPairWord x y)) = boolToVal true) :
    WilliamsBinaryInstantiation.InBM_NEXP L := by
  let kw' := max kw 1
  let W : Nat → Nat := fun n => (n + 1) ^ kw
  have hW : ∀ n, 1 ≤ W n := fun n => Nat.one_le_pow kw (n + 1) (Nat.succ_pos n)
  let Lc : Nat → Nat := fun n => (2 * n + 2) + 2 * (n + 1) + 2 * (n + 1) ^ kw
  let ctrTime : Nat → Nat := fun n =>
    (kw + 2) * ((n + 1) ^ kw + 1) * (n + 2) * (38 * Lc n + 790)
  obtain ⟨p, c, kp, hEval, hAcc⟩ := valPolyComp_with_witness_to_bm_gen hf L W hW (powUnaryCtr kw) ctrTime
    (fun hinst w0 xLen M0 hM0 R hw0 => by
      obtain ⟨t, ht, M', hM', s⟩ := powUnaryCtr_exec kw hinst w0 (xLen + 1) (Nat.succ_pos _) M0 hM0 R
      refine ⟨t, le_trans ht ?_, M', hM', s⟩
      have hL : w0.length + 2 * (xLen + 1) + 2 * (xLen + 1) ^ kw ≤ Lc xLen := by
        simp only [Lc]; omega
      exact Nat.mul_le_mul_left _ (by omega))
    hspec hiff
  let B0 := c * ((0 + 1) * (0 + 1) + ctrTime 0 +
    (2 ^ W 0 + 1) * ((W 0 + 1) * (0 + 2 ^ W 0 + W 0 + 1) + W 0 + 1) +
    (2 * 0 + 2 ^ W 0 + 3) ^ kp + 1)
  let k_nexp := kw' + kp + 6
  let C_nexp := B0 + c * (100000 + 8000 * (kw + 2) + 10 ^ (kp + 4))
  refine ⟨k_nexp, p, C_nexp, ?_⟩
  have hbound : ∀ n,
      c * ((n + 1) * (n + 1) + ctrTime n +
        (2 ^ W n + 1) * ((W n + 1) * (n + 2 ^ W n + W n + 1) + W n + 1) +
        (2 * n + 2 ^ W n + 3) ^ kp + 1) ≤
      C_nexp * (2 ^ ((n + 1) ^ k_nexp) + n + 1) := by
    intro n
    rcases n with _ | n'
    · have : 1 ≤ 2 ^ ((0 + 1) ^ k_nexp) := Nat.one_le_pow _ 2 (by decide)
      have hB0 : B0 ≤ C_nexp := by dsimp only [C_nexp]; omega
      change B0 ≤ C_nexp * (2 ^ ((0 + 1) ^ k_nexp) + 0 + 1)
      nlinarith
    · let m := n' + 2
      have hm2 : 2 ≤ m := by omega
      have hpow_mono : ∀ e₁ e₂ : Nat, e₁ ≤ e₂ → 2 ^ e₁ ≤ 2 ^ e₂ := fun _ _ h =>
        Nat.pow_le_pow_right (by decide) h
      have hm_le_pow : m ≤ 2 ^ m := by
        have := Nat.lt_two_pow_self (n := m); omega
      have h2m_sq : m ≤ 2 ^ (m ^ 1) := by simpa only [Nat.pow_one] using hm_le_pow
      have hmkw : m ^ kw ≤ m ^ kw' := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hm1_mkw : m ≤ m ^ kw' := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega) (le_max_right kw 1)
      have hW_le : W (n' + 1) ≤ m ^ kw' := hmkw
      have hW_pow : m ^ kw' ≤ 2 ^ (m ^ kw') := by
        have := Nat.lt_two_pow_self (n := m ^ kw'); omega
      have hm_2pow : m ≤ 2 ^ (m ^ kw') := le_trans hm1_mkw hW_pow
      have h2W : 2 ^ W (n' + 1) ≤ 2 ^ (m ^ kw') := hpow_mono _ _ hmkw
      have hmul_exp : ∀ a b : Nat, 1 ≤ a → 1 ≤ b →
          a * m ^ b ≤ m ^ (a + b) := by
        intro a b _ _
        have ha : a ≤ m ^ a := le_trans (by have := Nat.lt_two_pow_self (n := a); omega)
          (Nat.pow_le_pow_left hm2 a)
        calc a * m ^ b ≤ m ^ a * m ^ b := Nat.mul_le_mul_right _ ha
          _ = m ^ (a + b) := (Nat.pow_add _ _ _).symm
      have hmul_4kp : 4 * m ^ kw' + kp * m ^ kw' ≤ m ^ k_nexp := by
        have h1 : (4 + kp) * m ^ kw' ≤ m ^ ((4 + kp) + kw') :=
          hmul_exp (4 + kp) kw' (by omega) (by simp only [kw']; omega)
        have h2 : m ^ ((4 + kp) + kw') ≤ m ^ k_nexp :=
          Nat.pow_le_pow_right (by omega) (by simp [k_nexp]; omega)
        nlinarith
      have h2n3_kp : (2 * (n' + 1) + 2 ^ W (n' + 1) + 3) ^ kp ≤
          4 ^ kp * 2 ^ (kp * m ^ kw') := by
        have h1 : 2 * (n' + 1) + 2 ^ W (n' + 1) + 3 ≤ 4 * 2 ^ (m ^ kw') := by
          have : 2 * (n' + 1) + 3 ≤ 3 * m := by simp only [m]; omega
          have : 3 * m ≤ 3 * 2 ^ (m ^ kw') := Nat.mul_le_mul_left 3 hm_2pow
          omega
        calc (2 * (n' + 1) + 2 ^ W (n' + 1) + 3) ^ kp ≤ (4 * 2 ^ (m ^ kw')) ^ kp :=
              Nat.pow_le_pow_left h1 kp
          _ = 4 ^ kp * 2 ^ (kp * m ^ kw') := by
              rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (m ^ kw') kp]
      have h4kp : 4 ^ kp ≤ 10 ^ (kp + 4) := Nat.le_trans (Nat.pow_le_pow_left (by decide : 4 ≤ 10) kp)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have h2k_ge1 : 1 ≤ 2 ^ (m ^ k_nexp) := Nat.one_le_pow _ 2 (by decide)
      have h2m_kn : 2 * m ^ kw' ≤ m ^ k_nexp :=
        le_trans (Nat.mul_le_mul_right _ (by decide : 2 ≤ 4)) (le_trans (Nat.le_add_right _ _) hmul_4kp)
      have h3m_kn : 3 * m ^ kw' ≤ m ^ k_nexp :=
        le_trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 4)) (le_trans (Nat.le_add_right _ _) hmul_4kp)
      have hkpm_kn : kp * m ^ kw' ≤ m ^ k_nexp :=
        le_trans (Nat.le_add_left _ _) hmul_4kp
      have he1 : m * m ≤ 2 ^ (2 * m ^ kw') := by
        calc m * m ≤ 2 ^ (m ^ kw') * 2 ^ (m ^ kw') := Nat.mul_le_mul hm_2pow hm_2pow
          _ = 2 ^ (2 * m ^ kw') := by rw [← Nat.pow_add]; ring_nf
      have he2 : ctrTime (n' + 1) ≤ 8000 * (kw + 2) * 2 ^ (m ^ k_nexp) := by
        have h1 : (n' + 1 + 1) ^ kw + 1 ≤ 2 * m ^ kw' := by
          have : 1 ≤ m ^ kw' := Nat.one_le_pow _ _ (by omega)
          simpa only [m] using (by omega : m ^ kw + 1 ≤ 2 * m ^ kw')
        have h2 : Lc (n' + 1) ≤ 6 * m ^ kw' := by
          have hm_eq : n' + 1 + 1 = m := rfl
          dsimp only [Lc]
          rw [hm_eq]
          have h1a : 2 * (n' + 1) + 2 ≤ 2 * m := by simp only [m]; omega
          linarith [hmkw, hm1_mkw]
        have h3 : (n' + 1 + 2) * (38 * Lc (n' + 1) + 790) ≤ 1000 * (2 * m ^ kw') * (2 * m ^ kw') := by
          have ha : n' + 1 + 2 ≤ 2 * m := by simp only [m]; omega
          have hb : 38 * Lc (n' + 1) + 790 ≤ 1000 * m ^ kw' := by
            have : 1 ≤ m ^ kw' := Nat.one_le_pow _ _ (by omega)
            nlinarith
          nlinarith [hm1_mkw]
        have hmk : 2 * m ^ kw' ≤ 2 * 2 ^ (m ^ kw') := Nat.mul_le_mul_left 2 hW_pow
        have hm2_2 : (2 * m ^ kw') ^ 2 ≤ 4 * 2 ^ (2 * m ^ kw') := by
          calc (2 * m ^ kw') ^ 2 ≤ (2 * 2 ^ (m ^ kw')) ^ 2 := Nat.pow_le_pow_left hmk 2
            _ = 4 * 2 ^ (2 * m ^ kw') := by rw [Nat.mul_pow, ← Nat.pow_mul]; ring_nf
        have h8 : (2 * 2 ^ (m ^ kw')) * (4 * 2 ^ (2 * m ^ kw')) = 8 * 2 ^ (3 * m ^ kw') := by
          calc (2 * 2 ^ (m ^ kw')) * (4 * 2 ^ (2 * m ^ kw'))
              = 8 * (2 ^ (m ^ kw') * 2 ^ (2 * m ^ kw')) := by ring
            _ = 8 * 2 ^ (3 * m ^ kw') := by rw [← Nat.pow_add]; ring_nf
        calc ctrTime (n' + 1)
            = ((kw + 2) * ((n' + 1 + 1) ^ kw + 1)) * ((n' + 1 + 2) * (38 * Lc (n' + 1) + 790)) := by
                dsimp only [ctrTime]; ring
          _ ≤ ((kw + 2) * (2 * m ^ kw')) * (1000 * (2 * m ^ kw') * (2 * m ^ kw')) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h3
          _ = 1000 * (kw + 2) * ((2 * m ^ kw') * (2 * m ^ kw') ^ 2) := by ring
          _ ≤ 1000 * (kw + 2) * ((2 * 2 ^ (m ^ kw')) * (4 * 2 ^ (2 * m ^ kw'))) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hmk hm2_2)
          _ = 8000 * (kw + 2) * 2 ^ (3 * m ^ kw') := by rw [h8]; ring
          _ ≤ 8000 * (kw + 2) * 2 ^ (m ^ k_nexp) :=
              Nat.mul_le_mul_left _ (hpow_mono _ _ h3m_kn)
      have he3 : (2 ^ W (n' + 1) + 1) *
            ((W (n' + 1) + 1) * (n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1) + W (n' + 1) + 1) ≤
          16 * 2 ^ (m ^ k_nexp) := by
        have h2mkw_ge1 : 1 ≤ 2 ^ (m ^ kw') := Nat.one_le_pow _ 2 (by decide)
        have ha : 2 ^ W (n' + 1) + 1 ≤ 2 * 2 ^ (m ^ kw') := by omega
        have hb1 : n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1 ≤ 3 * 2 ^ (m ^ kw') := by
          have : W (n' + 1) ≤ 2 ^ (m ^ kw') := le_trans hW_le hW_pow
          dsimp only [m] at hm_2pow
          omega
        have hW1 : W (n' + 1) + 1 ≤ 2 * 2 ^ (m ^ kw') := by
          have : W (n' + 1) ≤ 2 ^ (m ^ kw') := le_trans hW_le hW_pow
          omega
        have hb2 : (W (n' + 1) + 1) * (n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1) + W (n' + 1) + 1 ≤
            8 * 2 ^ (2 * m ^ kw') := by
          calc (W (n' + 1) + 1) * (n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1) + W (n' + 1) + 1
              ≤ (2 * 2 ^ (m ^ kw')) * (3 * 2 ^ (m ^ kw')) + 2 * 2 ^ (m ^ kw') := by
                  nlinarith
            _ = 6 * 2 ^ (2 * m ^ kw') + 2 * 2 ^ (m ^ kw') := by
                  calc (2 * 2 ^ (m ^ kw')) * (3 * 2 ^ (m ^ kw')) + 2 * 2 ^ (m ^ kw')
                      = 6 * (2 ^ (m ^ kw') * 2 ^ (m ^ kw')) + 2 * 2 ^ (m ^ kw') := by ring
                    _ = 6 * 2 ^ (2 * m ^ kw') + 2 * 2 ^ (m ^ kw') := by rw [← Nat.pow_add]; ring_nf
            _ ≤ 8 * 2 ^ (2 * m ^ kw') := by
                  have := hpow_mono (m ^ kw') (2 * m ^ kw') (by omega)
                  omega
        have h16 : (2 * 2 ^ (m ^ kw')) * (8 * 2 ^ (2 * m ^ kw')) = 16 * 2 ^ (3 * m ^ kw') := by
          calc (2 * 2 ^ (m ^ kw')) * (8 * 2 ^ (2 * m ^ kw'))
              = 16 * (2 ^ (m ^ kw') * 2 ^ (2 * m ^ kw')) := by ring
            _ = 16 * 2 ^ (3 * m ^ kw') := by rw [← Nat.pow_add]; ring_nf
        calc (2 ^ W (n' + 1) + 1) *
              ((W (n' + 1) + 1) * (n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1) + W (n' + 1) + 1)
            ≤ (2 * 2 ^ (m ^ kw')) * (8 * 2 ^ (2 * m ^ kw')) := Nat.mul_le_mul ha hb2
          _ = 16 * 2 ^ (3 * m ^ kw') := h16
          _ ≤ 16 * 2 ^ (m ^ k_nexp) := Nat.mul_le_mul_left _ (hpow_mono _ _ h3m_kn)
      have he4 : (2 * (n' + 1) + 2 ^ W (n' + 1) + 3) ^ kp ≤ 10 ^ (kp + 4) * 2 ^ (m ^ k_nexp) := by
        calc (2 * (n' + 1) + 2 ^ W (n' + 1) + 3) ^ kp
            ≤ 4 ^ kp * 2 ^ (kp * m ^ kw') := h2n3_kp
          _ ≤ 10 ^ (kp + 4) * 2 ^ (m ^ k_nexp) :=
              Nat.mul_le_mul h4kp (hpow_mono _ _ hkpm_kn)
      have he1' : (n' + 1 + 1) * (n' + 1 + 1) ≤ 2 ^ (m ^ k_nexp) :=
        le_trans (by simpa only [m] using he1) (hpow_mono _ _ h2m_kn)
      have hsum : (n' + 1 + 1) * (n' + 1 + 1) + ctrTime (n' + 1) +
            (2 ^ W (n' + 1) + 1) *
              ((W (n' + 1) + 1) * (n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1) + W (n' + 1) + 1) +
            (2 * (n' + 1) + 2 ^ W (n' + 1) + 3) ^ kp + 1 ≤
          (100000 + 8000 * (kw + 2) + 10 ^ (kp + 4)) * 2 ^ (m ^ k_nexp) := by
        have hlin : (1 + 8000 * (kw + 2)) * 2 ^ (m ^ k_nexp) +
              16 * 2 ^ (m ^ k_nexp) + 10 ^ (kp + 4) * 2 ^ (m ^ k_nexp) + 2 ^ (m ^ k_nexp) ≤
            (100000 + 8000 * (kw + 2) + 10 ^ (kp + 4)) * 2 ^ (m ^ k_nexp) := by
          have heq : (1 + 8000 * (kw + 2)) * 2 ^ (m ^ k_nexp) +
                16 * 2 ^ (m ^ k_nexp) + 10 ^ (kp + 4) * 2 ^ (m ^ k_nexp) + 2 ^ (m ^ k_nexp) =
              (18 + 8000 * (kw + 2) + 10 ^ (kp + 4)) * 2 ^ (m ^ k_nexp) := by ring
          rw [heq]
          exact Nat.mul_le_mul_right _ (by omega)
        linarith [he1', he2, he3, he4, h2k_ge1, hlin]
      calc c * ((n' + 1 + 1) * (n' + 1 + 1) + ctrTime (n' + 1) +
            (2 ^ W (n' + 1) + 1) *
              ((W (n' + 1) + 1) * (n' + 1 + 2 ^ W (n' + 1) + W (n' + 1) + 1) + W (n' + 1) + 1) +
            (2 * (n' + 1) + 2 ^ W (n' + 1) + 3) ^ kp + 1)
          ≤ c * ((100000 + 8000 * (kw + 2) + 10 ^ (kp + 4)) * 2 ^ (m ^ k_nexp)) :=
            Nat.mul_le_mul_left c hsum
        _ ≤ C_nexp * (2 ^ ((n' + 1 + 1) ^ k_nexp) + (n' + 1) + 1) := by
            have hpow_eq : (n' + 1 + 1) ^ k_nexp = m ^ k_nexp := rfl
            rw [hpow_eq]
            have hc_le : c * (100000 + 8000 * (kw + 2) + 10 ^ (kp + 4)) ≤ C_nexp := by
              dsimp only [C_nexp]; omega
            nlinarith
  refine fun x => ⟨fun y => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hEval x y
    exact ⟨b, bm_evaluate_mono (hbound x.length) hb⟩
  · rw [hAcc x]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, bm_evaluate_mono (hbound x.length) hy⟩
    · rintro ⟨y, hy⟩
      obtain ⟨b, hb⟩ := hEval x y
      have hs := bm_evaluate_mono (hbound x.length) hb
      rw [hy] at hs
      cases hs
      exact ⟨y, hb⟩

end WitnessTapeIsolation

end PNP.KabanetsImpagliazzoWitnessIsolation

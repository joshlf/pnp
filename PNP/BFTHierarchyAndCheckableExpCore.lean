/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFTNonrelativizingMAExpCore
import PNP.SelfReduciblePSPACE
import PNP.BFNWPublishableProofsCollapse
import PNP.PublishableProofsBFNWAtlas
import PNP.UniformEPrMANearMaxSynth

/-!
# Exponential Hierarchy Diagonalization, Translational Padding, and Self-Checkable `PSPACE` Collapse
This module proves the translational padding collapse `PSPACE ⊆ MA → EXPSPACE ⊆ MA_EXP`,
diagonalizes `EXPSPACE` against `P/poly`, derives `PSPACE ⊆ P/poly → PSPACE ⊆ MA`, and
compiles polynomial-time `ValPolyComp` word transformers into `RProg 10` (`evalWordR`).
-/

set_option autoImplicit false

namespace PNP.BFTHierarchyAndCheckableExpCore
open PNP.BFTNonrelativizingMAExpCore
open PNP.BinaryMachine hiding Word
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.HeytingFPBinaryBridge
open PNP.SATTimeSpaceTradeoff hiding Word
open PNP.LeivantMarionTieredPSpace hiding Word

/-! ## Section 1: Translational Padding (`PSPACE ⊆ MA → EXPSPACE ⊆ MA_EXP`) -/

section TranslationalPadding
private def ir9_0 : Fin 9 := 0
private def ir9_1 : Fin 9 := 1
private def ir9_2 : Fin 9 := 2
private def ir9_4 : Fin 9 := 4
private def ir9_5 : Fin 9 := 5
private def ir9_6 : Fin 9 := 6
private def ir9_7 : Fin 9 := 7
private def ir9_8 : Fin 9 := 8
private def setR9 (a b c d e f g h k : Word) : RState 9 := fun i =>
  match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h | _ => k
private theorem setR9_0 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_0 = a := rfl
private theorem setR9_1 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_1 = b := rfl
private theorem setR9_2 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_2 = c := rfl
private theorem setR9_4 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_4 = e := rfl
private theorem setR9_5 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_5 = f := rfl
private theorem setR9_6 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_6 = g := rfl
private theorem setR9_7 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_7 = h := rfl
private theorem setR9_8 (a b c d e f g h k : Word) : setR9 a b c d e f g h k ir9_8 = k := rfl
private theorem supd_setR9_0 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_0 x = setR9 x b c d e f g h k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_1 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_1 x = setR9 a x c d e f g h k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_2 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_2 x = setR9 a b x d e f g h k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_4 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_4 x = setR9 a b c d x f g h k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_5 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_5 x = setR9 a b c d e x g h k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_6 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_6 x = setR9 a b c d e f x h k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_7 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_7 x = setR9 a b c d e f g x k := by funext i; fin_cases i <;> rfl
private theorem supd_setR9_8 (a b c d e f g h k x : Word) :
    supd (setR9 a b c d e f g h k) ir9_8 x = setR9 a b c d e f g h x := by funext i; fin_cases i <;> rfl
private theorem rtotalLen_setR9 (a b c d e f g h k : Word) : rtotalLen (setR9 a b c d e f g h k) =
      a.length + b.length + c.length + d.length + e.length + f.length + g.length + h.length + k.length := by
  unfold rtotalLen totalLen stoList; change (List.map List.length [a, b, c, d, e, f, g, h, k]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
private theorem initRState8_eq (x : Word) : initRState 8 x = setR9 x [] [] [] [] [] [] [] [] := by
  funext i; fin_cases i <;> rfl
private def lift6to9 (P : RProg 6) : RProg 9 := liftRProg (offsetEmbed 0 (by omega)) P
private theorem lift6to9_run {P : RProg 6} {a b c d e f a' b' c' d' e' f' g h k : Word} {T M : Nat}
    (hr : RRun P (setR6 a b c d e f) (setR6 a' b' c' d' e' f') T M) :
    RRun (lift6to9 P) (setR9 a b c d e f g h k) (setR9 a' b' c' d' e' f' g h k)
      T (M + (g.length + h.length + k.length)) := by
  have hL : combineRState (offsetInv 6 9 0) (setR9 [] [] [] [] [] [] g h k) (setR6 a b c d e f) =
      setR9 a b c d e f g h k := by funext i; fin_cases i <;> rfl
  have hR : combineRState (offsetInv 6 9 0) (setR9 [] [] [] [] [] [] g h k) (setR6 a' b' c' d' e' f') =
      setR9 a' b' c' d' e' f' g h k := by funext i; fin_cases i <;> rfl
  have hO : offsetOuterLen (m := 6) 0 (setR9 [] [] [] [] [] [] g h k) = g.length + h.length + k.length := by
    unfold offsetOuterLen
    change ((List.finRange 9).map fun j : Fin 9 =>
      if 0 ≤ j.val ∧ j.val < 6 then 0 else ((setR9 [] [] [] [] [] [] g h k) j).length).sum = _
    simp [List.finRange, List.ofFn, Fin.foldr_succ, setR9]; omega
  have h := liftRProg_offset_run 0 (by omega : 0 + 6 ≤ 9) (setR9 [] [] [] [] [] [] g h k) hr
  rwa [hL, hR, hO] at h
private def computeExpR (c d : Nat) : RProg 6 := .seq initLenRevExpProg <|
  .seq (.clear ir1) <| .seq (.pushBit ir2 false) <| .seq (repeatSeqR d mulUnaryExpStepProg) <| .seq (.clear ir3) <|
  .seq (repeatSeqR c (.appendTo ir2 ir4)) <| .clear ir2
private theorem computeExpR_run (c d : Nat) (x : Word) : let N := x.length + 1
    let P := N ^ d
    RRun (computeExpR c d) (setR6 x [] [] [] [] [])
      (setR6 [] [] [] [] (List.replicate (c * P) false) [])
      (3 * x.length + 2 * d * P + 2 * d + c + 6)
      ((c + 2) * P + N + 2 * x.length) := by
  intro N P; have hN : 1 ≤ N := Nat.succ_pos _; have hP : 1 ≤ P := Nat.pow_pos hN
  have h1a := whilePop_revLenExp_run x [] []; simp only [List.append_nil, List.length_nil, Nat.add_zero] at h1a
  have h1b := RRun.pushBit ir3 false (setR6 [] x.reverse [] (List.replicate x.length false) [] [])
  rw [setR6_3, supd_setR6_3, rtotalLen_setR6, List.length_nil, List.length_reverse,
    List.length_replicate, ← List.replicate_succ] at h1b
  have h1 : RRun initLenRevExpProg (setR6 x [] [] [] [] [])
      (setR6 [] x.reverse [] (List.replicate N false) [] [])
      (3 * x.length + 2) (2 * x.length + 1) := (h1a.seq h1b).mono le_rfl (by omega)
  have h2 := RRun.clear ir1 (setR6 [] x.reverse [] (List.replicate N false) [] [])
  rw [supd_setR6_1, rtotalLen_setR6] at h2
  have h3 := RRun.pushBit ir2 false (setR6 [] [] [] (List.replicate N false) [] [])
  rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at h3; have h4 := repeatMulUnaryExp_run d 1 N hN []
  simp only [Nat.one_mul, List.length_nil, Nat.zero_add] at h4
  have h5 := RRun.clear ir3 (setR6 [] [] (List.replicate P false) (List.replicate N false) [] [])
  rw [supd_setR6_3, rtotalLen_setR6] at h5; have h6 := repeatAppend24Exp_run c P 0 []
  simp only [Nat.add_zero, List.length_nil, Nat.zero_add] at h6
  have h7 := RRun.clear ir2 (setR6 [] [] (List.replicate P false) [] (List.replicate (c * P) false) [])
  rw [supd_setR6_2, rtotalLen_setR6] at h7
  simp only [List.length_nil, List.length_reverse, List.length_replicate,
    show N ^ d = P from rfl] at h2 h3 h4 h5 h6 h7
  have hc1 : (c + 1) * P = c * P + P := by ring
  have hc2 : (c + 2) * P = (c + 1) * P + P := by ring
  refine (h1.seq (h2.seq (h3.seq (h4.seq (h5.seq (h6.seq h7)))))).mono (by omega) ?_
  repeat' apply max_le; all_goals omega
private def countPadFalse9 : RProg 9 := .whilePop ir9_0 (.pushBit ir9_6 false)
    (.seq (.clear ir9_0) (.seq (.clear ir9_6) (.pushBit ir9_5 true)))
private theorem countPadFalse9_run : ∀ (pad : Word) (k : Nat) (x : Word), if pad.all (fun b => !b) then
        RRun countPadFalse9 (setR9 pad [] [] [] [] [] (List.replicate k false) x [])
          (setR9 [] [] [] [] [] [] (List.replicate (k + pad.length) false) x [])
          (2 * pad.length + 1) (pad.length + k + x.length + 1)
      else
        RRun countPadFalse9 (setR9 pad [] [] [] [] [] (List.replicate k false) x [])
          (setR9 [] [] [] [] [] [true] [] x [])
          (2 * pad.length + 4) (pad.length + k + x.length + 2)
  | [], k, x => by
      simp only [List.all_nil, ↓reduceIte, List.length_nil, Nat.add_zero, Nat.mul_zero, Nat.zero_add]
      have hw := RRun.whileNil (p0 := .pushBit ir9_6 false)
        (p1 := .seq (.clear ir9_0) (.seq (.clear ir9_6) (.pushBit ir9_5 true)))
        (setR9_0 [] [] [] [] [] [] (List.replicate k false) x [])
      rw [rtotalLen_setR9] at hw; simp only [List.length_nil, List.length_replicate] at hw
      exact hw.mono le_rfl (by omega)
  | false :: rest, k, x => by
      have hp := RRun.pushBit ir9_6 false (setR9 rest [] [] [] [] [] (List.replicate k false) x [])
      rw [setR9_6, supd_setR9_6, ← List.replicate_succ, rtotalLen_setR9] at hp
      simp only [List.length_nil, List.length_replicate] at hp; have ih := countPadFalse9_run rest (k + 1) x
      simp only [List.all_cons, Bool.not_false, Bool.true_and, List.length_cons] at ih ⊢
      cases hall : rest.all (fun b => !b) with
      | true =>
          simp only [hall, ↓reduceIte] at ih ⊢
          have hw := RRun.whileCons (setR9_0 (false :: rest) [] [] [] [] [] (List.replicate k false) x [])
            (by rw [supd_setR9_0]; exact hp) ih
          rw [show k + 1 + rest.length = k + (rest.length + 1) by omega] at hw
          simp only [rtotalLen_setR9, List.length_nil, List.length_cons, List.length_replicate] at hw
          exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
      | false =>
          simp only [hall, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          have hw := RRun.whileCons (setR9_0 (false :: rest) [] [] [] [] [] (List.replicate k false) x [])
            (by rw [supd_setR9_0]; exact hp) ih
          simp only [rtotalLen_setR9, List.length_nil, List.length_cons, List.length_replicate] at hw
          exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | true :: rest, k, x => by
      simp only [List.all_cons, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      have h1 := RRun.clear ir9_0 (setR9 rest [] [] [] [] [] (List.replicate k false) x [])
      rw [supd_setR9_0, rtotalLen_setR9] at h1
      have h2 := RRun.clear ir9_6 (setR9 [] [] [] [] [] [] (List.replicate k false) x [])
      rw [supd_setR9_6, rtotalLen_setR9] at h2; have h3 := RRun.pushBit ir9_5 true (setR9 [] [] [] [] [] [] [] x [])
      rw [setR9_5, supd_setR9_5, rtotalLen_setR9] at h3
      simp only [List.length_nil, List.length_replicate] at h1 h2 h3
      have hnil := RRun.whileNil (r := ir9_0) (p0 := .pushBit ir9_6 false)
        (p1 := .seq (.clear ir9_0) (.seq (.clear ir9_6) (.pushBit ir9_5 true)))
        (setR9_0 [] [] [] [] [] [true] [] x [])
      rw [rtotalLen_setR9] at hnil; simp only [List.length_nil, List.length_singleton] at hnil
      have hw := RRun.whileCons (setR9_0 (true :: rest) [] [] [] [] [] (List.replicate k false) x [])
        (by rw [supd_setR9_0]; exact h1.seq (h2.seq h3)) hnil
      simp only [rtotalLen_setR9, List.length_nil, List.length_cons, List.length_replicate] at hw
      refine hw.mono (by omega) ?_
      repeat' apply max_le; all_goals omega
private def halveStep9 : RProg 9 := .seq (.whilePop ir9_6
    (.popBit ir9_6 (.pushBit ir9_5 true) (.pushBit ir9_2 false) (.pushBit ir9_2 false))
    (.pushBit ir9_5 true))
    (.revMove ir9_2 ir9_6)
private theorem halveStep9_while6_run : ∀ (n m : Nat) (f5 r4 r7 : Word), RRun (.whilePop ir9_6
        (.popBit ir9_6 (.pushBit ir9_5 true) (.pushBit ir9_2 false) (.pushBit ir9_2 false))
        (.pushBit ir9_5 true))
      (setR9 [] [] (List.replicate m false) [] r4 f5 (List.replicate n false) r7 [])
      (setR9 [] [] (List.replicate (m + n / 2) false) [] r4 (if n % 2 = 0 then f5 else true :: f5) [] r7 [])
      (2 * n + 2) (n + m + f5.length + r4.length + r7.length + 1)
  | 0, m, f5, r4, r7 => by
      simp only [Nat.zero_div, Nat.add_zero, Nat.zero_mod, ↓reduceIte, List.replicate_zero,
        Nat.mul_zero, Nat.zero_add]
      have hw := RRun.whileNil (p0 := .popBit ir9_6 (.pushBit ir9_5 true) (.pushBit ir9_2 false) (.pushBit ir9_2 false))
        (p1 := .pushBit ir9_5 true) (setR9_6 [] [] (List.replicate m false) [] r4 f5 [] r7 [])
      rw [rtotalLen_setR9] at hw; simp only [List.length_nil, List.length_replicate] at hw
      exact hw.mono (by omega) (by omega)
  | 1, m, f5, r4, r7 => by
      have hp := RRun.pushBit ir9_5 true (setR9 [] [] (List.replicate m false) [] r4 f5 [] r7 [])
      rw [setR9_5, supd_setR9_5, rtotalLen_setR9] at hp; simp only [List.length_nil, List.length_replicate] at hp
      have hpop := RRun.popBitNil (p0 := .pushBit ir9_2 false) (p1 := .pushBit ir9_2 false)
        (setR9_6 [] [] (List.replicate m false) [] r4 f5 [] r7 []) hp
      rw [rtotalLen_setR9] at hpop; simp only [List.length_nil, List.length_replicate] at hpop
      have hnil := RRun.whileNil (r := ir9_6)
        (p0 := .popBit ir9_6 (.pushBit ir9_5 true) (.pushBit ir9_2 false) (.pushBit ir9_2 false))
        (p1 := .pushBit ir9_5 true) (setR9_6 [] [] (List.replicate m false) [] r4 (true :: f5) [] r7 [])
      rw [rtotalLen_setR9] at hnil; simp only [List.length_nil, List.length_cons, List.length_replicate] at hnil
      have hw := RRun.whileCons
        (setR9_6 [] [] (List.replicate m false) [] r4 f5 (List.replicate 1 false) r7 [])
        (by rw [supd_setR9_6]; exact hpop) hnil
      rw [rtotalLen_setR9] at hw; simp only [List.length_nil, List.length_replicate] at hw
      simp only [show (1 : Nat) / 2 = 0 by rfl, Nat.add_zero, show (1 : Nat) % 2 ≠ 0 by omega, ↓reduceIte]
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | n + 2, m, f5, r4, r7 => by
      have hp := RRun.pushBit ir9_2 false
        (setR9 [] [] (List.replicate m false) [] r4 f5 (List.replicate n false) r7 [])
      rw [setR9_2, supd_setR9_2, ← List.replicate_succ, rtotalLen_setR9] at hp
      simp only [List.length_nil, List.length_replicate] at hp
      have hpop := RRun.popBitCons (pN := .pushBit ir9_5 true)
        (p0 := .pushBit ir9_2 false) (p1 := .pushBit ir9_2 false) (b := false)
        (bs := List.replicate n false)
        (setR9_6 [] [] (List.replicate m false) [] r4 f5 (List.replicate (n + 1) false) r7 [] |>.trans
          (List.replicate_succ))
        (by rw [supd_setR9_6]; exact hp)
      rw [rtotalLen_setR9] at hpop; simp only [List.length_nil, List.length_replicate] at hpop
      have ih := halveStep9_while6_run n (m + 1) f5 r4 r7; have hw := RRun.whileCons
        (setR9_6 [] [] (List.replicate m false) [] r4 f5 (List.replicate (n + 2) false) r7 [] |>.trans
          (List.replicate_succ))
        (by rw [supd_setR9_6]; exact hpop) ih
      rw [rtotalLen_setR9] at hw; simp only [List.length_nil, List.length_replicate] at hw
      have hdiv : m + 1 + n / 2 = m + (n + 2) / 2 := by omega
      have hmod : (n + 2) % 2 = n % 2 := by omega
      rw [hdiv, ← hmod] at hw; exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
private theorem halveStep9_run (N : Nat) (f5 r4 r7 : Word) : RRun halveStep9
      (setR9 [] [] [] [] r4 f5 (List.replicate N false) r7 [])
      (setR9 [] [] [] [] r4 (if N % 2 = 0 then f5 else true :: f5) (List.replicate (N / 2) false) r7 [])
      (2 * N + 3) (N + f5.length + r4.length + r7.length + 1) := by
  have h1 := halveStep9_while6_run N 0 f5 r4 r7; rw [Nat.zero_add] at h1
  have h2 := RRun.revMove (by decide : ir9_2 ≠ ir9_6)
    (setR9 [] [] (List.replicate (N / 2) false) [] r4 (if N % 2 = 0 then f5 else true :: f5) [] r7 [])
  rw [setR9_2, setR9_6, supd_setR9_6, supd_setR9_2, List.append_nil, List.reverse_replicate, rtotalLen_setR9] at h2
  have hf5 : (if N % 2 = 0 then f5 else true :: f5).length ≤ f5.length + 1 := by split_ifs <;> simp
  simp only [List.length_nil, List.length_replicate] at h2
  exact (h1.seq h2).mono (by omega) (max_le (by omega) (by omega))
private def halveLoop9 : RProg 9 := .whilePop ir9_4 halveStep9 halveStep9
private theorem halveLoop9_run : ∀ (e N : Nat) (f5 r7 : Word),
      ∃ f5' : Word, (f5' = [] ↔ f5 = [] ∧ 2 ^ e ∣ N) ∧ f5'.length ≤ f5.length + e ∧ RRun halveLoop9
          (setR9 [] [] [] [] (List.replicate e false) f5 (List.replicate N false) r7 [])
          (setR9 [] [] [] [] [] f5' (List.replicate (N / 2 ^ e) false) r7 [])
          (e * (2 * N + 4) + 1) (N + f5.length + e + r7.length + 2)
  | 0, N, f5, r7 => by
      refine ⟨f5, by simp, le_rfl, ?_⟩
      simp only [List.replicate_zero, Nat.pow_zero, Nat.div_one, Nat.zero_mul, Nat.zero_add]
      have hw := RRun.whileNil (p0 := halveStep9) (p1 := halveStep9)
        (setR9_4 [] [] [] [] [] f5 (List.replicate N false) r7 [])
      rw [rtotalLen_setR9] at hw; simp only [List.length_nil, List.length_replicate] at hw
      exact hw.mono le_rfl (by omega)
  | e + 1, N, f5, r7 => by
      have h1 := halveStep9_run N f5 (List.replicate e false) r7; simp only [List.length_replicate] at h1
      let f5_1 := if N % 2 = 0 then f5 else true :: f5
      obtain ⟨f5', hiff, hlen, h2⟩ := halveLoop9_run e (N / 2) f5_1 r7; have hw := RRun.whileCons
        (setR9_4 [] [] [] [] (List.replicate (e + 1) false) f5 (List.replicate N false) r7 [])
        (by rw [supd_setR9_4]; exact h1) h2
      rw [rtotalLen_setR9] at hw; simp only [List.length_nil, List.length_replicate] at hw
      have hf5_len : f5_1.length ≤ f5.length + 1 := by dsimp only [f5_1]; split_ifs <;> simp
      have hiff' : f5' = [] ↔ f5 = [] ∧ 2 ^ (e + 1) ∣ N := by
        rw [hiff]
        by_cases heven : N % 2 = 0
        · have hN2 : N = 2 * (N / 2) := by omega
          have h2d : 2 ^ (e + 1) ∣ N ↔ 2 ^ e ∣ N / 2 := by
            conv_lhs => rw [Nat.pow_succ', hN2]
            exact Nat.mul_dvd_mul_iff_left (by decide)
          simp [f5_1, heven, h2d]
        · have hndvd : ¬ 2 ^ (e + 1) ∣ N := fun hd =>
            heven (Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero e)) hd))
          simp [f5_1, heven, hndvd]
      have hdiv : (N / 2) / 2 ^ e = N / 2 ^ (e + 1) := by rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
      rw [hdiv] at hw; have htm : e * (2 * (N / 2) + 4) ≤ e * (2 * N + 4) := Nat.mul_le_mul_left e (by omega)
      have hmul : (e + 1) * (2 * N + 4) = e * (2 * N + 4) + (2 * N + 4) := by ring
      refine ⟨f5', hiff', by omega, hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))⟩
private def padCheckFinal9 (p : BinaryMachine.Program) : RProg 9 :=
  let clr := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7))
  .popBit ir9_5
    (.popBit ir9_6 clr (.popBit ir9_6
        (.seq (.copyTo ir9_7 ir9_0) (.seq (.clear ir9_7) (lift6to9 (bmSimProgR p true))))
        clr clr)
      clr)
    clr clr
private def padDeciderR (p : BinaryMachine.Program) (c d : Nat) : RProg 9 := .seq (lift6to9 unpairR) <| .popBit ir9_5
      (.seq (.copyTo ir9_1 ir9_7) <| .seq (.clear ir9_1) <| .seq countPadFalse9 <| .popBit ir9_5
           (.seq (.copyTo ir9_7 ir9_0) <| .seq (lift6to9 (computeExpR c d)) <| .seq halveLoop9 <| padCheckFinal9 p)
           (.clear ir9_7) (.clear ir9_7))
      .nop .nop

/-- Any `BMExpSpaceWitness L` whose space exponent parameters satisfy `w.spaceCoeff ≤ c` and
`w.spaceDeg ≤ d` compresses `padLang c d L` into `BFTNonrelativizingMAExpCore.InBM_PSPACE`. -/
theorem padLang_inBM_PSPACE_of_witness (c d : Nat) {L : Word → Bool}
    (w : BMExpSpaceWitness L) (hc : w.spaceCoeff ≤ c) (hd : w.spaceDeg ≤ d) :
    BFTNonrelativizingMAExpCore.InBM_PSPACE (padLang c d L) := by
  let dM := max d 1; let cM := 2 * c + 2 * d + 2 * w.prog.length + 25; let timeC := w.timeCoeff + c + d + 25
  refine bmPSpaceWitness_of_rprog (n := 8) (padDeciderR w.prog c d) cM dM timeC fun y => ?_; rw [initRState8_eq]
  have hy1 : 1 ≤ y.length + 1 := Nat.succ_pos _
  have h1y_P : y.length + 1 ≤ (y.length + 1) ^ dM := Nat.le_self_pow (by dsimp only [dM]; omega) (y.length + 1)
  have h1_P : 1 ≤ (y.length + 1) ^ dM := Nat.one_le_pow _ _ hy1
  have hcM_bd : 10 * y.length + 2 * c * (y.length + 1) ^ d + 4 * (y.length + 1) ^ d +
      w.prog.length + 20 ≤ cM * (y.length + 1) ^ dM := by
    have hpow_le : (y.length + 1) ^ d ≤ (y.length + 1) ^ dM := Nat.pow_le_pow_right hy1 (Nat.le_max_left _ _)
    have hcm_eq : cM * (y.length + 1) ^ dM = 2 * c * (y.length + 1) ^ dM + 2 * d * (y.length + 1) ^ dM +
          2 * w.prog.length * (y.length + 1) ^ dM + 25 * (y.length + 1) ^ dM := by
      dsimp only [cM]; ring
    have h1 : 2 * c * (y.length + 1) ^ d ≤ 2 * c * (y.length + 1) ^ dM := Nat.mul_le_mul_left (2 * c) hpow_le
    have h2 : w.prog.length ≤ 2 * w.prog.length * (y.length + 1) ^ dM := by
      have hw1 := Nat.le_mul_of_pos_right w.prog.length h1_P
      have hw2 : 2 * w.prog.length * (y.length + 1) ^ dM = 2 * (w.prog.length * (y.length + 1) ^ dM) := by ring
      omega
    have h3 : 4 * (y.length + 1) ^ d ≤ 4 * (y.length + 1) ^ dM := Nat.mul_le_mul_left 4 hpow_le
    have h4 : 10 * y.length + 20 ≤ 20 * (y.length + 1) ^ dM := by omega
    omega
  let S_bnd := cM * (y.length + 1) ^ dM + y.length + 1
  have hS_pos : 1 ≤ S_bnd := by dsimp only [S_bnd]; omega
  have hpoly_time : ∀ A B : Nat, A ≤ cM → B ≤ dM + 1 → A * (y.length + 1) ^ B ≤ 2 ^ (timeC * S_bnd) := by
    intro A B hA hB; have hp1 := poly_le_two_pow A B y.length
    have hAB : (A + B) * (y.length + 1) ≤ timeC * S_bnd := by
      have h1 : A + B ≤ 2 * cM := by dsimp only [cM, dM] at hA hB ⊢; omega
      have h2 : (A + B) * (y.length + 1) ≤ 2 * (cM * (y.length + 1) ^ dM) := by
        calc (A + B) * (y.length + 1) ≤ (2 * cM) * (y.length + 1) := Nat.mul_le_mul_right _ h1
          _ = 2 * (cM * (y.length + 1)) := by ring
          _ ≤ 2 * (cM * (y.length + 1) ^ dM) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left cM h1y_P)
      have h3 : 2 * S_bnd ≤ timeC * S_bnd := Nat.mul_le_mul_right S_bnd (by dsimp only [timeC]; omega)
      dsimp only [S_bnd] at h3 ⊢; omega
    exact le_trans hp1 (Nat.pow_le_pow_right (by decide) hAB)
  have hu_raw := unpairR_run y []
  cases hunp : unpairWord y with
  | none =>
      rw [hunp] at hu_raw; have hu := lift6to9_run (g := []) (h := []) (k := []) hu_raw
      simp only [List.length_nil, Nat.add_zero] at hu
      have hnop : RRun .nop (setR9 [] [] [] [] [] [] [] [] []) (setR9 [] [] [] [] [] [] [] [] []) 0 0 := by
        have h := RRun.nop (setR9 [] [] [] [] [] [] [] [] [])
        rw [rtotalLen_setR9] at h; simp only [List.length_nil] at h; exact h
      have hpop := RRun.popBitCons (pN := .seq (.copyTo ir9_1 ir9_7) (.seq (.clear ir9_1)
          (.seq countPadFalse9 (.popBit ir9_5 (.seq (.copyTo ir9_7 ir9_0)
            (.seq (lift6to9 (computeExpR c d)) (.seq halveLoop9 (padCheckFinal9 w.prog))))
            (.clear ir9_7) (.clear ir9_7)))))
        (p0 := .nop) (p1 := .nop) (b := true) (bs := [])
        (setR9_5 [] [] [] [] [] [true] [] [] []) (by rw [supd_setR9_5]; exact hnop)
      rw [rtotalLen_setR9] at hpop; simp only [List.length_nil, List.length_singleton] at hpop
      have hall := (hu.seq hpop).mono le_rfl (max_le le_rfl (by omega)); obtain ⟨t, m, ht, hm, hrr⟩ := hall
      have htm : 7 * y.length + 15 + (0 + 1) ≤ 2 ^ (timeC * S_bnd) := by
        have h1 : 7 * y.length + 15 + (0 + 1) ≤ 23 * (y.length + 1) ^ 1 := by simp; omega
        exact le_trans h1 (hpoly_time 23 1 (by dsimp only [cM]; omega) (by dsimp only [dM]; omega))
      refine ⟨t, m, setR9 [] [] [] [] [] [] [] [] [], le_trans ht htm, by omega, hrr, ?_⟩; simp [padLang, hunp, setR9]
  | some pxy =>
      rcases pxy with ⟨x, pad⟩
      have hy_eq : y = pairWord x pad := (unpairWord_eq_some_iff y x pad).mp hunp
      have hlen_y : y.length = 2 * x.length + pad.length + 1 := by rw [hy_eq, pairWord_length]
      rw [hunp] at hu_raw; have hu := lift6to9_run (g := []) (h := []) (k := []) hu_raw
      simp only [List.length_nil, Nat.add_zero] at hu
      have hcp := RRun.copyTo (by decide : ir9_1 ≠ ir9_7) (setR9 pad x [] [] [] [] [] [] [])
      rw [setR9_1, supd_setR9_7, rtotalLen_setR9] at hcp
      have hcl := RRun.clear ir9_1 (setR9 pad x [] [] [] [] [] x []); rw [supd_setR9_1, rtotalLen_setR9] at hcl
      have hcnt := countPadFalse9_run pad 0 x
      rw [Nat.zero_add, List.replicate_zero] at hcnt; simp only [List.length_nil] at hcp hcl
      cases hall : pad.all (fun b => !b) with
      | false =>
          simp only [hall, Bool.false_eq_true, ↓reduceIte] at hcnt
          have hcl7 := RRun.clear ir9_7 (setR9 [] [] [] [] [] [] [] x [])
          rw [supd_setR9_7, rtotalLen_setR9] at hcl7; simp only [List.length_nil] at hcl7
          have hpop2 := RRun.popBitCons
            (pN := .seq (.copyTo ir9_7 ir9_0) (.seq (lift6to9 (computeExpR c d))
              (.seq halveLoop9 (padCheckFinal9 w.prog))))
            (p0 := .clear ir9_7) (b := true) (bs := [])
            (setR9_5 [] [] [] [] [] [true] [] x [])
            (by rw [supd_setR9_5]; exact hcl7)
          rw [rtotalLen_setR9] at hpop2; simp only [List.length_nil, List.length_singleton] at hpop2
          have hnil := RRun.popBitNil (p0 := .nop) (p1 := .nop)
            (setR9_5 pad x [] [] [] [] [] [] [])
            (hcp.seq (hcl.seq (hcnt.seq hpop2)))
          rw [rtotalLen_setR9] at hnil; simp only [List.length_nil] at hnil
          have hrun : RRun (padDeciderR w.prog c d) (setR9 y [] [] [] [] [] [] [] [])
              (setR9 [] [] [] [] [] [] [] [] []) (9 * y.length + 22) (cM * (y.length + 1) ^ dM) := by
            refine (hu.seq hnil).mono (by omega) ?_
            repeat' apply max_le; all_goals omega
          obtain ⟨t, m, ht, hm, hrr⟩ := hrun
          have htm : 9 * y.length + 22 ≤ 2 ^ (timeC * S_bnd) := by
            have h1 : 9 * y.length + 22 ≤ 22 * (y.length + 1) ^ 1 := by simp; omega
            exact le_trans h1 (by
              have hA : 22 ≤ timeC := by dsimp only [timeC]; omega
              have hp1 := poly_le_two_pow 22 1 y.length
              exact le_trans hp1 (Nat.pow_le_pow_right (by decide)
                (Nat.mul_le_mul (by omega) (by dsimp only [S_bnd]; omega))))
          refine ⟨t, m, setR9 [] [] [] [] [] [] [] [] [], le_trans ht htm, by omega, hrr, ?_⟩
          simp [padLang, hunp, hall, setR9]
      | true =>
          simp only [hall, ↓reduceIte] at hcnt; have hcpx := RRun.copyTo (by decide : ir9_7 ≠ ir9_0)
            (setR9 [] [] [] [] [] [] (List.replicate pad.length false) x [])
          rw [setR9_7, supd_setR9_0, rtotalLen_setR9] at hcpx
          simp only [List.length_nil, List.length_replicate] at hcpx
          have hexp := lift6to9_run (g := List.replicate pad.length false) (h := x) (k := [])
            (computeExpR_run c d x)
          simp only [List.length_replicate, List.length_nil, Nat.add_zero] at hexp; let N := x.length + 1
          let P := N ^ d; let E := c * P; obtain ⟨f5', hiff, hfl, hhlv⟩ := halveLoop9_run E pad.length [] x
          simp only [List.length_nil, Nat.zero_add] at hhlv hfl hiff
          have hP_le : P ≤ (y.length + 1) ^ d := Nat.pow_le_pow_left (by omega) d
          have hN_le_y : N ≤ y.length := by dsimp only [N]; omega
          have hxP : 1 ≤ P := Nat.pow_pos (Nat.succ_pos _); have hhlv' : RRun halveLoop9
              (setR9 [] [] [] [] (List.replicate E false) [] (List.replicate pad.length false) x [])
              (setR9 [] [] [] [] [] f5' (List.replicate (pad.length / 2 ^ E) false) x [])
              (E * (2 * y.length + 4) + 1) (y.length + c * (y.length + 1) ^ d + x.length + 2) :=
            hhlv.mono (Nat.add_le_add_right (Nat.mul_le_mul_left E (by omega)) 1)
              (by have : E ≤ c * (y.length + 1) ^ d := Nat.mul_le_mul_left c hP_le; omega)
          let clr := RProg.seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)); have hclr : ∀ (r5 r6 r7 : Word),
              RRun clr (setR9 [] [] [] [] [] r5 r6 r7 []) (setR9 [] [] [] [] [] [] [] [] [])
                3 (r5.length + r6.length + r7.length) := fun r5 r6 r7 => by
            have a1 := RRun.clear ir9_5 (setR9 [] [] [] [] [] r5 r6 r7 []); rw [supd_setR9_5, rtotalLen_setR9] at a1
            have a2 := RRun.clear ir9_6 (setR9 [] [] [] [] [] [] r6 r7 []); rw [supd_setR9_6, rtotalLen_setR9] at a2
            have a3 := RRun.clear ir9_7 (setR9 [] [] [] [] [] [] [] r7 []); rw [supd_setR9_7, rtotalLen_setR9] at a3
            simp only [List.length_nil] at a1 a2 a3
            exact (a1.seq (a2.seq a3)).mono le_rfl (max_le (by omega) (max_le (by omega) (by omega)))
          have hfinal : ∃ tf mf sfin, tf ≤ (2 * w.prog.length + 10) *
                (2 ^ (w.timeCoeff * (2 * y.length + 1)) + 1) + 4 * y.length + w.prog.length + 30 ∧
              mf ≤ max (2 * y.length + c * (y.length + 1) ^ d + 5) (4 * y.length + w.prog.length + 10) ∧
              RRun (padCheckFinal9 w.prog)
                (setR9 [] [] [] [] [] f5' (List.replicate (pad.length / 2 ^ E) false) x [])
                sfin tf mf ∧
              (sfin 0).head?.getD false = (decide (pad.length = 2 ^ E) && L x) := by
            by_cases hpow : pad.length = 2 ^ E
            · have hf5 : f5' = [] := (hiff).mpr ⟨trivial, hpow ▸ dvd_refl _⟩
              have hdiv1 : pad.length / 2 ^ E = 1 := by rw [hpow, Nat.div_self Nat.one_le_two_pow]
              rw [hf5, hdiv1]; obtain ⟨t_w, ht_w, final, hex_w, _, hinv_w, ho_w⟩ := w.spec x
              let Sw := 2 ^ (w.spaceCoeff * (x.length + 1) ^ w.spaceDeg) + x.length + 1
              have hSw_le : Sw ≤ 2 * y.length + 1 := by
                have hexp_le : w.spaceCoeff * (x.length + 1) ^ w.spaceDeg ≤ E :=
                  Nat.mul_le_mul hc (Nat.pow_le_pow_right (Nat.succ_pos _) hd)
                have h2e_le : 2 ^ (w.spaceCoeff * (x.length + 1) ^ w.spaceDeg) ≤ pad.length :=
                  le_trans (Nat.pow_le_pow_right (by decide) hexp_le) hpow.symm.le
                dsimp only [Sw]; omega
              have hinv' : ∀ k ≤ t_w, ∀ mid, Executes (BinaryMachine.step w.prog)
                  (BinaryMachine.initial x) k mid →
                  mid.2.1.length + 1 + mid.2.2.2.length ≤ Sw ∧ mid.1 ≤ w.prog.length := by
                intro k hk mid hm; have hs := hinv_w k hk mid hm; unfold SpaceBounded at hs
                exact ⟨by omega, (bm_exec_tape_len_le_local w.prog x k mid hm).2⟩
              have hsim_6 := bmSimProgR_halting_run w.prog Sw t_w x final hex_w
                (BinaryMachine.haltOutput_halts w.prog final ho_w) hinv'
              rw [initRState5_eq, ho_w] at hsim_6; have hsim := lift6to9_run (g := []) (h := []) (k := []) hsim_6
              simp only [Option.getD_some, List.length_nil, Nat.add_zero] at hsim
              have hcp0 := RRun.copyTo (by decide : ir9_7 ≠ ir9_0) (setR9 [] [] [] [] [] [] [] x [])
              rw [setR9_7, supd_setR9_0, rtotalLen_setR9] at hcp0
              have hcl7 := RRun.clear ir9_7 (setR9 x [] [] [] [] [] [] x [])
              rw [supd_setR9_7, rtotalLen_setR9] at hcl7; simp only [List.length_nil] at hcp0 hcl7
              have hbr := hcp0.seq (hcl7.seq hsim); have hp6_1 := RRun.popBitNil
                (p0 := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)))
                (p1 := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)))
                (setR9_6 [] [] [] [] [] [] [] x []) hbr
              rw [rtotalLen_setR9] at hp6_1; simp only [List.length_nil] at hp6_1; have hp6_0 := RRun.popBitCons
                (pN := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)))
                (p1 := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)))
                (b := false) (bs := [])
                (setR9_6 [] [] [] [] [] [] (false :: []) x [])
                (by rw [supd_setR9_6]; exact hp6_1)
              rw [rtotalLen_setR9] at hp6_0; simp only [List.length_nil, List.length_cons] at hp6_0
              have hp5 := RRun.popBitNil
                (p0 := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)))
                (p1 := .seq (.clear ir9_5) (.seq (.clear ir9_6) (.clear ir9_7)))
                (setR9_5 [] [] [] [] [] [] (List.replicate 1 false) x []) hp6_0
              rw [rtotalLen_setR9] at hp5; simp only [List.length_nil, List.length_replicate] at hp5
              have htw_exp : t_w ≤ 2 ^ (w.timeCoeff * (2 * y.length + 1)) :=
                le_trans ht_w (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w.timeCoeff hSw_le))
              have ht_bd : (2 * w.prog.length + 10) * (t_w + 1) + 3 * x.length + w.prog.length + 25 ≤
                  (2 * w.prog.length + 10) * (2 ^ (w.timeCoeff * (2 * y.length + 1)) + 1) +
                    4 * y.length + w.prog.length + 30 := by
                have htm := Nat.mul_le_mul_left (2 * w.prog.length + 10) (Nat.succ_le_succ htw_exp)
                simp only [Nat.succ_eq_add_one] at htm; omega
              have hm_bd : max (2 * x.length + 1) (2 * max Sw x.length + w.prog.length + 8) ≤
                  max (2 * y.length + c * (y.length + 1) ^ d + 5) (4 * y.length + w.prog.length + 10) := by
                have h2s : 2 * max Sw x.length + w.prog.length + 8 ≤ 4 * y.length + w.prog.length + 10 := by omega
                exact le_trans (max_le (by omega) h2s) (le_max_right _ _)
              refine ⟨_, _, _, ht_bd, hm_bd, hp5.mono ?_ ?_, ?_⟩
              · omega
              · repeat' apply max_le; all_goals (dsimp only [Sw]; omega)
              rw [show (0 : Fin 9) = ir9_0 from rfl, setR9_0]
              simp only [List.head?_cons, Option.getD_some, hpow, decide_true, Bool.true_and]
            · have hndec : decide (pad.length = 2 ^ E) = false := decide_eq_false hpow
              simp only [hndec]; have hcl := hclr f5' (List.replicate (pad.length / 2 ^ E) false) x
              have hdiv_le : pad.length / 2 ^ E ≤ pad.length := Nat.div_le_self _ _
              have hf5_le : f5'.length ≤ c * (y.length + 1) ^ d := le_trans hfl (Nat.mul_le_mul_left c hP_le)
              have hclr_m : f5'.length + (List.replicate (pad.length / 2 ^ E) false).length + x.length ≤
                  2 * y.length + c * (y.length + 1) ^ d + 5 := by
                simp only [List.length_replicate]; omega
              let pRun := RProg.seq (.copyTo ir9_7 ir9_0)
                (.seq (.clear ir9_7) (lift6to9 (bmSimProgR w.prog true)))
              cases hf5 : f5' with
              | cons b5 bs5 =>
                  have hp5 := RRun.popBitCons
                    (pN := .popBit ir9_6 clr (.popBit ir9_6 pRun clr clr) clr)
                    (b := b5) (bs := bs5) (setR9_5 [] [] [] [] [] (b5 :: bs5)
                      (List.replicate (pad.length / 2 ^ E) false) x [])
                    (by rw [supd_setR9_5]; cases b5 <;> exact hclr bs5 _ x)
                  rw [rtotalLen_setR9] at hp5; simp only [List.length_nil, List.length_replicate,
                    List.length_cons] at hp5 ⊢
                  rw [hf5] at hf5_le hclr_m; simp only [List.length_cons] at hf5_le hclr_m
                  refine ⟨4, 2 * y.length + c * (y.length + 1) ^ d + 5, setR9 [] [] [] [] [] [] [] [] [], by omega,
                    le_max_left _ _, hp5.mono le_rfl (max_le (by omega) (by omega)), by simp [setR9]⟩
              | nil =>
                  have hdvd : 2 ^ E ∣ pad.length := (hiff.mp hf5).2
                  have hne1 : pad.length / 2 ^ E ≠ 1 := fun h1 => hpow (by
                    rcases hdvd with ⟨q, hq⟩
                    rw [hq, Nat.mul_div_cancel_left q Nat.one_le_two_pow] at h1
                    rw [hq, h1, Nat.mul_one])
                  cases hq : pad.length / 2 ^ E with
                  | zero =>
                      have hp6 := RRun.popBitNil
                        (p0 := .popBit ir9_6 pRun clr clr) (p1 := clr)
                        (setR9_6 [] [] [] [] [] [] [] x []) (hclr [] [] x)
                      rw [rtotalLen_setR9] at hp6; simp only [List.length_nil] at hp6
                      have hp5 := RRun.popBitNil (p0 := clr) (p1 := clr)
                        (setR9_5 [] [] [] [] [] [] [] x []) hp6
                      rw [rtotalLen_setR9] at hp5; simp only [List.length_nil] at hp5
                      refine ⟨5, 2 * y.length + c * (y.length + 1) ^ d + 5, setR9 [] [] [] [] [] [] [] [] [], by omega,
                        le_max_left _ _,
                        hp5.mono le_rfl (max_le (by omega) (max_le (by omega) (by omega))), by simp [setR9]⟩
                  | succ q' =>
                      cases q' with
                      | zero => exact absurd hq hne1
                      | succ q'' =>
                          have hp6_2 := RRun.popBitCons
                            (pN := pRun) (p0 := clr) (p1 := clr) (b := false)
                            (bs := List.replicate q'' false)
                            (setR9_6 [] [] [] [] [] [] (false :: List.replicate q'' false) x [])
                            (by rw [supd_setR9_6]; exact hclr [] (List.replicate q'' false) x)
                          rw [rtotalLen_setR9] at hp6_2
                          simp only [List.length_nil, List.length_cons, List.length_replicate] at hp6_2
                          have hrep_s : List.replicate (q'' + 1 + 1) false =
                              false :: false :: List.replicate q'' false := by
                            simp [List.replicate_succ]
                          have hp6_1 := RRun.popBitCons
                            (pN := clr) (p1 := clr) (b := false)
                            (bs := false :: List.replicate q'' false)
                            (setR9_6 [] [] [] [] [] [] (false :: false :: List.replicate q'' false) x [])
                            (by rw [supd_setR9_6]; exact hp6_2)
                          rw [← hrep_s] at hp6_1; rw [rtotalLen_setR9] at hp6_1
                          simp only [List.length_nil, List.length_replicate] at hp6_1
                          have hp5 := RRun.popBitNil (p0 := clr) (p1 := clr)
                            (setR9_5 [] [] [] [] [] [] (List.replicate (q'' + 1 + 1) false) x []) hp6_1
                          rw [rtotalLen_setR9] at hp5; simp only [List.length_nil, List.length_replicate] at hp5
                          have hq_le : q'' + 2 ≤ y.length := by omega
                          refine ⟨6, 2 * y.length + c * (y.length + 1) ^ d + 5,
                            setR9 [] [] [] [] [] [] [] [] [], by omega,
                            le_max_left _ _, hp5.mono le_rfl ?_, by simp [setR9]⟩
                          repeat' apply max_le; all_goals omega
          obtain ⟨tf, mf, sfin, htf, hmf, hfin, hsfin⟩ := hfinal
          have hnil5 := RRun.popBitNil (p0 := .clear ir9_7) (p1 := .clear ir9_7)
            (setR9_5 [] [] [] [] [] [] (List.replicate pad.length false) x [])
            (hcpx.seq (hexp.seq (hhlv'.seq hfin)))
          rw [rtotalLen_setR9] at hnil5; simp only [List.length_nil, List.length_replicate] at hnil5
          have hnil5_0 := RRun.popBitNil (p0 := .nop) (p1 := .nop)
            (setR9_5 pad x [] [] [] [] [] [] [])
            (hcp.seq (hcl.seq (hcnt.seq hnil5)))
          rw [rtotalLen_setR9] at hnil5_0; simp only [List.length_nil] at hnil5_0
          have hall5_0 : RRun (padDeciderR w.prog c d) (setR9 y [] [] [] [] [] [] [] []) sfin
              (7 * y.length + 15 + (1 + (1 + (2 * pad.length + 1 + (1 + (1 +
                (3 * x.length + 2 * d * (x.length + 1) ^ d + 2 * d + c + 6 +
                  (E * (2 * y.length + 4) + 1 + tf + 2))))))))
              (cM * (y.length + 1) ^ dM) := by
            have h2c : (2 * c) * (y.length + 1) ^ d = 2 * (c * (y.length + 1) ^ d) := by ring
            have hcmp : (c + 2) * P + N + 2 * x.length + (pad.length + x.length) ≤
                2 * c * (y.length + 1) ^ d + 3 * (y.length + 1) ^ d + 4 * y.length := by
              have hcP : c * P ≤ c * (y.length + 1) ^ d := Nat.mul_le_mul_left c hP_le
              have h2P : (c + 2) * P = c * P + 2 * P := by ring
              omega
            have hmf_le : mf ≤ cM * (y.length + 1) ^ dM := le_trans hmf (max_le (by omega) (by omega))
            have hP_def : P = (x.length + 1) ^ d := rfl; have hc2P : (c + 2) * P = (c + 2) * (x.length + 1) ^ d := rfl
            have hcP_2 : c * P = c * (x.length + 1) ^ d := rfl; refine (hu.seq hnil5_0).mono (by omega) ?_
            repeat' apply max_le; all_goals omega
          have hpre_t : 7 * y.length + 15 + (1 + (1 + (2 * pad.length + 1 +
              (1 + (1 + (3 * x.length + 2 * d * (x.length + 1) ^ d + 2 * d + c + 6 +
                (E * (2 * y.length + 4) + 1 + tf + 2))))))) ≤ 2 ^ (timeC * S_bnd) := by
            let B_w := 2 ^ (w.timeCoeff * (2 * y.length + 1))
            have h2w_bd : w.timeCoeff * (2 * y.length + 1) ≤ (timeC - 2) * S_bnd := by
              have h1 : w.timeCoeff ≤ timeC - 2 := by dsimp only [timeC]; omega
              have h2 : 2 * y.length + 1 ≤ S_bnd := by dsimp only [S_bnd]; omega
              exact Nat.mul_le_mul h1 h2
            have hBw_le : B_w ≤ 2 ^ ((timeC - 2) * S_bnd) := Nat.pow_le_pow_right (by decide) h2w_bd
            have hEP_bd : E * (2 * y.length + 4) ≤ 6 * c * (y.length + 1) ^ (d + 1) := by
              have h1 : E ≤ c * (y.length + 1) ^ d := Nat.mul_le_mul_left c hP_le
              have h2 : 2 * y.length + 4 ≤ 6 * (y.length + 1) := by omega
              calc E * (2 * y.length + 4)
                  ≤ (c * (y.length + 1) ^ d) * (6 * (y.length + 1)) := Nat.mul_le_mul h1 h2
                _ = 6 * c * (y.length + 1) ^ (d + 1) := by rw [Nat.pow_succ]; ring
            have hpoly_part : 7 * y.length + 15 + (1 + (1 + (2 * pad.length + 1 + (1 + (1 +
                (3 * x.length + 2 * d * (x.length + 1) ^ d + 2 * d + c + 6 + (E * (2 * y.length + 4) + 3))))))) +
                ((2 * w.prog.length + 10) + 4 * y.length + w.prog.length + 30) ≤ 2 ^ ((timeC - 1) * S_bnd) := by
              have hle_sum : 7 * y.length + 15 + (1 + (1 + (2 * pad.length + 1 + (1 + (1 +
                  (3 * x.length + 2 * d * (x.length + 1) ^ d + 2 * d + c + 6 + (E * (2 * y.length + 4) + 3))))))) +
                  ((2 * w.prog.length + 10) + 4 * y.length + w.prog.length + 30) ≤
                  (8 * c + 4 * d + 3 * w.prog.length + 80) * (y.length + 1) ^ (d + 1) := by
                have h1p : (y.length + 1) ^ d ≤ (y.length + 1) ^ (d + 1) := by
                  rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hy1
                have h1y : y.length + 1 ≤ (y.length + 1) ^ (d + 1) :=
                  Nat.le_self_pow (Nat.succ_ne_zero _) (y.length + 1)
                have h1_one : 1 ≤ (y.length + 1) ^ (d + 1) := Nat.pow_pos hy1
                have hmul : (8 * c + 4 * d + 3 * w.prog.length + 80) * (y.length + 1) ^ (d + 1) =
                    8 * c * (y.length + 1) ^ (d + 1) + 4 * d * (y.length + 1) ^ (d + 1) +
                      3 * w.prog.length * (y.length + 1) ^ (d + 1) + 80 * (y.length + 1) ^ (d + 1) := by ring
                have h2dP : 2 * d * (x.length + 1) ^ d ≤ 2 * d * (y.length + 1) ^ (d + 1) :=
                  Nat.mul_le_mul_left (2 * d) (le_trans hP_le h1p)
                have h4d_eq : 4 * d * (y.length + 1) ^ (d + 1) =
                    2 * d * (y.length + 1) ^ (d + 1) + 2 * d * (y.length + 1) ^ (d + 1) := by ring
                have hcP_1 : c * (y.length + 1) ^ d ≤ c * (y.length + 1) ^ (d + 1) := Nat.mul_le_mul_left c h1p
                have h6c_le : 6 * c * (y.length + 1) ^ (d + 1) + c + c * (y.length + 1) ^ d ≤
                    8 * c * (y.length + 1) ^ (d + 1) := by
                  have h1 : c ≤ c * (y.length + 1) ^ (d + 1) := Nat.le_mul_of_pos_right _ h1_one
                  have h8c : 8 * c * (y.length + 1) ^ (d + 1) =
                      6 * c * (y.length + 1) ^ (d + 1) + c * (y.length + 1) ^ (d + 1) +
                        c * (y.length + 1) ^ (d + 1) := by ring
                  omega
                have h2d1 : 2 * d ≤ 2 * d * (y.length + 1) ^ (d + 1) := Nat.le_mul_of_pos_right _ h1_one
                have h3w : 3 * w.prog.length ≤ 3 * w.prog.length * (y.length + 1) ^ (d + 1) :=
                  Nat.le_mul_of_pos_right _ h1_one
                have h80y : 80 * (y.length + 1) ≤ 80 * (y.length + 1) ^ (d + 1) := Nat.mul_le_mul_left 80 h1y; omega
              have hAB : ((8 * c + 4 * d + 3 * w.prog.length + 80) + (d + 1)) * (y.length + 1) ≤
                  (timeC - 1) * S_bnd := by
                have hA_cM : 8 * c + 4 * d + 3 * w.prog.length + 80 + (d + 1) ≤ 4 * cM := by dsimp only [cM]; omega
                have h2 : ((8 * c + 4 * d + 3 * w.prog.length + 80) + (d + 1)) * (y.length + 1) ≤
                    4 * (cM * (y.length + 1) ^ dM) := by
                  calc ((8 * c + 4 * d + 3 * w.prog.length + 80) + (d + 1)) * (y.length + 1)
                      ≤ (4 * cM) * (y.length + 1) := Nat.mul_le_mul_right _ hA_cM
                    _ = 4 * (cM * (y.length + 1)) := by ring
                    _ ≤ 4 * (cM * (y.length + 1) ^ dM) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left cM h1y_P)
                have h3 : 4 * S_bnd ≤ (timeC - 1) * S_bnd := Nat.mul_le_mul_right S_bnd (by dsimp only [timeC]; omega)
                dsimp only [S_bnd] at h3 ⊢; omega
              exact le_trans hle_sum (le_trans (poly_le_two_pow _ _ y.length) (Nat.pow_le_pow_right (by decide) hAB))
            have hpw_le : (2 * w.prog.length + 10) ≤ 2 ^ S_bnd := by
              have h1 : 2 * w.prog.length + 10 ≤ cM := by dsimp only [cM]; omega
              have h2 : cM ≤ S_bnd := by dsimp only [S_bnd]; have := Nat.le_mul_of_pos_right cM h1_P; omega
              exact le_trans (le_trans h1 h2) (nat_le_two_pow_local S_bnd)
            have hprod_bw : (2 * w.prog.length + 10) * B_w ≤ 2 ^ ((timeC - 1) * S_bnd) := by
              have h1 := Nat.mul_le_mul hpw_le hBw_le
              rw [← Nat.pow_add, show S_bnd + (timeC - 2) * S_bnd = (timeC - 1) * S_bnd by
                dsimp only [timeC]; rw [Nat.add_sub_assoc (by omega), Nat.add_sub_assoc (by omega)]; ring] at h1
              exact h1
            have hmul_tw : (2 * w.prog.length + 10) * (B_w + 1) =
                (2 * w.prog.length + 10) * B_w + (2 * w.prog.length + 10) := by ring
            have hsum_bd : 2 ^ ((timeC - 1) * S_bnd) + 2 ^ ((timeC - 1) * S_bnd) ≤ 2 ^ (timeC * S_bnd) := by
              rw [← Nat.two_mul, ← Nat.pow_succ']; refine Nat.pow_le_pow_right (by decide) ?_
              have htc : (timeC - 1) * S_bnd + S_bnd = timeC * S_bnd := by
                dsimp only [timeC]; rw [Nat.add_sub_assoc (by omega)]; ring
              omega
            have htf' : tf ≤ (2 * w.prog.length + 10) * B_w + (2 * w.prog.length + 10) +
                4 * y.length + w.prog.length + 30 := by
              dsimp only [B_w] at hmul_tw ⊢; omega
            omega
          obtain ⟨t, m, ht, hm, hrr⟩ := hall5_0; refine ⟨t, m, sfin, le_trans ht hpre_t, hm, hrr, ?_⟩
          have hE_eq : E = c * (x.length + 1) ^ d := rfl; simp only [padLang, hunp, hall, Bool.true_and, hsfin, hE_eq]
private def padVerStage1 : RProg 9 := .seq (lift6to9 unpairR) <| .seq (.copyTo ir9_0 ir9_6) <| .seq (.clear ir9_0) <|
  .seq (.copyTo ir9_1 ir9_0) <| .seq (.clear ir9_1) <| .seq (lift6to9 unpairR) <| .seq (.copyTo ir9_0 ir9_7) <|
  .seq (.clear ir9_0) <| .seq (.copyTo ir9_1 ir9_8) <| .seq (.copyTo ir9_1 ir9_0) <| .clear ir9_1
private def padVerStage2 (c d : Nat) : RProg 9 := .seq (lift6to9 (.seq (computeExpR c d)
    (.seq (.pushBit ir2 false) (.whilePop ir4 doubleR2ExpProg doubleR2ExpProg)))) <|
  .seq (.revMove ir9_2 ir9_1) <| .seq (.copyTo ir9_8 ir9_0) <| .seq (.clear ir9_8) <| .seq (lift6to9 makePairR) <|
  .seq (.copyTo ir9_7 ir9_1) <| .seq (.clear ir9_7) <| .seq (lift6to9 makePairR) <| .seq (.copyTo ir9_6 ir9_1) <|
  .seq (.clear ir9_6) <| lift6to9 makePairR
private def padVerifierR (p : BinaryMachine.Program) (c d : Nat) : RProg 9 :=
  .seq padVerStage1 (.seq (padVerStage2 c d) (lift6to9 (bmSimProgR p true)))

/-- Translational padding corollary (`BFT 1998`): `PSPACE ⊆ MA → EXPSPACE ⊆ MA_EXP`. -/
theorem padding_pspace_subset_ma_implies_expspace_subset_maexp
    (hCollapse : ∀ K : Word → Bool, BFTNonrelativizingMAExpCore.InBM_PSPACE K → InBM_MA K) :
    ∀ L : Word → Bool, InBM_EXPSPACE L → InBM_MAExp L := by
  intro L ⟨w⟩
  let c := w.spaceCoeff; let d := w.spaceDeg
  obtain ⟨M, cw, kw, hpb⟩ := hCollapse (padLang c d L) (padLang_inBM_PSPACE_of_witness c d w le_rfl le_rfl)
  let yp (n : Nat) : Nat := 2 * n + 1 + 2 ^ (c * (n + 1) ^ d); let mw (n : Nat) : Nat := cw * (yp n + 1) ^ kw
  let mr (n : Nat) : Nat := M.cr * (yp n + 1) ^ M.kr; let mz (n : Nat) : Nat := 4 * yp n + 2 * mw n + mr n + 3
  let mv (n : Nat) : Nat := M.c * (mz n + 1) ^ M.k
  let tv (n : Nat) : Nat := (2 * M.prog.length + 10) * (mv n + 1) + 3 * mz n + M.prog.length + 20
  let tpre (n : Nat) : Nat := 100 * mz n + 2 * d * (n + 1) ^ d + 2 * d + 5 * c * (n + 1) ^ d + 95
  let mpre (n : Nat) : Nat := 12 * mz n + 10 * (n + 1) ^ d + 40
  let mv_sp (n : Nat) : Nat := 2 * (mz n + 1 + mv n) + M.prog.length + 8
  let mt (n : Nat) : Nat := 1024 * (tpre n + tv n + 1) * (max (mpre n) (mv_sp n) + 1) * (max (mpre n) (mv_sp n) + 16)
  let D := max d 1; have hyp_le : ∀ n : Nat, yp n + 1 ≤ 4 * 2 ^ ((c + 1) * (n + 1) ^ D) := fun n => by
    have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have h1 : (n + 1) ^ d ≤ (n + 1) ^ D := Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
    have h2 : n + 1 ≤ (n + 1) ^ D := Nat.le_self_pow (by dsimp only [D]; omega) (n + 1)
    have h3 : n + 1 ≤ 2 ^ ((n + 1) ^ D) := le_trans (nat_le_two_pow_local (n + 1))
      (Nat.pow_le_pow_right (by decide) h2)
    have h4 : 2 ^ ((n + 1) ^ D) ≤ 2 ^ ((c + 1) * (n + 1) ^ D) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (Nat.succ_pos c))
    have h5 : 2 ^ (c * (n + 1) ^ d) ≤ 2 ^ ((c + 1) * (n + 1) ^ D) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.le_succ c) h1)
    dsimp only [yp]; omega
  have hyp_pow_le : ∀ A e n : Nat,
      A * (yp n + 1) ^ e ≤ (A * 4 ^ e) * 2 ^ ((e * (c + 1)) * (n + 1) ^ D) := fun A e n => by
    have h1 := Nat.pow_le_pow_left (hyp_le n) e
    rw [Nat.mul_pow, ← Nat.pow_mul, show (c + 1) * (n + 1) ^ D * e = e * (c + 1) * (n + 1) ^ D by ring] at h1
    exact (Nat.mul_le_mul_left A h1).trans_eq (by ring)
  let Kmax := max kw M.kr; let Kz := (Kmax + 1) * (c + 1); let Cz := 4 * 4 + 2 * (cw * 4 ^ kw) + M.cr * 4 ^ M.kr + 3
  have hmz_le : ∀ n : Nat, mz n ≤ Cz * 2 ^ (Kz * (n + 1) ^ D) := fun n => by
    let E := 2 ^ (Kz * (n + 1) ^ D); have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have h1 : yp n ≤ 4 * E := le_trans (Nat.le_succ (yp n)) (le_trans (hyp_le n)
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left (c + 1) (Nat.succ_pos Kmax))))))
    have h2 : mw n ≤ (cw * 4 ^ kw) * E := le_trans (hyp_pow_le cw kw n)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (Nat.le_max_left _ _) (Nat.le_succ _))))))
    have h3 : mr n ≤ (M.cr * 4 ^ M.kr) * E := le_trans (hyp_pow_le M.cr M.kr n)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_trans (Nat.le_max_right _ _) (Nat.le_succ _))))))
    have hcz : Cz * E = 16 * E + 2 * ((cw * 4 ^ kw) * E) + (M.cr * 4 ^ M.kr) * E + 3 * E := by dsimp only [Cz]; ring
    change 4 * yp n + 2 * mw n + mr n + 3 ≤ Cz * E; omega
  let Km := M.k * Kz; let Cm := M.c * (Cz + 1) ^ M.k
  have hmv_le : ∀ n : Nat, mv n ≤ Cm * 2 ^ (Km * (n + 1) ^ D) := fun n => by
    let E := 2 ^ (Kz * (n + 1) ^ D); have h1 : 1 ≤ E := Nat.one_le_two_pow; have hmz' : mz n ≤ Cz * E := hmz_le n
    have hm1 : mz n + 1 ≤ (Cz + 1) * E := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hp := Nat.pow_le_pow_left hm1 M.k
    rw [Nat.mul_pow, ← Nat.pow_mul, show Kz * (n + 1) ^ D * M.k = Km * (n + 1) ^ D by
      dsimp only [Km]; ring] at hp
    exact (Nat.mul_le_mul_left M.c hp).trans_eq (by dsimp only [Cm]; ring)
  let Ke := max (Km + 1) (Kz + 1)
  let A_t := (2 * M.prog.length + 10) * (Cm + 1) + 103 * Cz + 4 * d + 5 * c + M.prog.length + 115
  let A_m := 2 * (Cz + 1 + Cm) + 12 * Cz + 10 + M.prog.length + 48
  let ct := 1024 * (A_t + 1) * (max A_m A_t + 1) * (max A_m A_t + 16)
  refine ⟨compileRProgToBM (padVerifierR M.prog c d), mw, mr, mt,
    cw * 4 ^ kw, kw * (c + 1), D, M.cr * 4 ^ M.kr, M.kr * (c + 1), D, ct, 3 * Ke, D,
    fun n => hyp_pow_le cw kw n, fun n => hyp_pow_le M.cr M.kr n, fun n => ?_, fun x => ?_⟩
  · let E := 2 ^ (Ke * (n + 1) ^ D)
    have hE1 : 1 ≤ E := Nat.one_le_two_pow; have hn1 : 1 ≤ n + 1 := Nat.succ_pos n
    have hKz : 2 ^ (Kz * (n + 1) ^ D) ≤ E := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_trans (Nat.le_succ _) (Nat.le_max_right _ _)))
    have hKm : 2 ^ (Km * (n + 1) ^ D) ≤ E := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (le_trans (Nat.le_succ _) (Nat.le_max_left _ _)))
    have hnd : (n + 1) ^ d ≤ E := by
      have h1 : (n + 1) ^ d ≤ (n + 1) ^ D := Nat.pow_le_pow_right hn1 (Nat.le_max_left _ _)
      have h2 := nat_le_two_pow_local ((n + 1) ^ D)
      have h3 : (n + 1) ^ D ≤ Ke * (n + 1) ^ D := Nat.le_mul_of_pos_left _ (by dsimp only [Ke]; omega)
      exact le_trans (le_trans h1 h2) (Nat.pow_le_pow_right (by decide) h3)
    have hmz_E : mz n ≤ Cz * E := le_trans (hmz_le n) (Nat.mul_le_mul_left Cz hKz)
    have hmv_E : mv n ≤ Cm * E := le_trans (hmv_le n) (Nat.mul_le_mul_left Cm hKm)
    have htp : tpre n + tv n ≤ A_t * E := by
      have hmul_mv : (2 * M.prog.length + 10) * (mv n + 1) ≤ (2 * M.prog.length + 10) * (Cm + 1) * E := by
        have h1 : mv n + 1 ≤ (Cm + 1) * E := by rw [Nat.add_mul, Nat.one_mul]; omega
        exact (Nat.mul_le_mul_left _ h1).trans_eq (by ring)
      have hAeq : A_t * E = (2 * M.prog.length + 10) * (Cm + 1) * E + 103 * (Cz * E) +
          4 * d * E + 5 * c * E + M.prog.length * E + 115 * E := by dsimp only [A_t]; ring
      have h2d : 2 * d * (n + 1) ^ d ≤ 2 * d * E := Nat.mul_le_mul_left (2 * d) hnd
      have h5c : 5 * c * (n + 1) ^ d ≤ 5 * c * E := Nat.mul_le_mul_left (5 * c) hnd
      have hm_1 : (2 * d + M.prog.length + 115) * E = 2 * d * E + M.prog.length * E + 115 * E := by ring
      have hm1 : 2 * d + M.prog.length + 115 ≤ 2 * d * E + M.prog.length * E + 115 * E := by
        have := Nat.le_mul_of_pos_right (2 * d + M.prog.length + 115) hE1; omega
      have hm_mz : 103 * mz n ≤ 103 * (Cz * E) := Nat.mul_le_mul_left 103 hmz_E
      calc tpre n + tv n
          = (2 * M.prog.length + 10) * (mv n + 1) + 103 * mz n + 2 * d * (n + 1) ^ d +
              5 * c * (n + 1) ^ d + (2 * d + M.prog.length + 115) := by dsimp only [tpre, tv]; ring
        _ ≤ (2 * M.prog.length + 10) * (Cm + 1) * E + 103 * (Cz * E) + 2 * d * E + 5 * c * E +
              (2 * d * E + M.prog.length * E + 115 * E) := by omega
        _ = A_t * E := by rw [hAeq]; ring
    have hmp : max (mpre n) (mv_sp n) ≤ max A_m A_t * E := by
      have hAe : A_m * E ≤ max A_m A_t * E := Nat.mul_le_mul_right E (le_max_left _ _)
      have hme : A_m * E = 2 * (Cz * E + E + Cm * E) + 12 * (Cz * E) + 10 * E + M.prog.length * E + 48 * E := by
        dsimp only [A_m]; ring
      have hm10 : 10 * (n + 1) ^ d ≤ 10 * E := Nat.mul_le_mul_left 10 hnd
      have hm_prog : M.prog.length + 48 ≤ (M.prog.length + 48) * E := Nat.le_mul_of_pos_right _ hE1
      have hm_prog_eq : (M.prog.length + 48) * E = M.prog.length * E + 48 * E := by ring
      have hm12 : 12 * mz n ≤ 12 * (Cz * E) := Nat.mul_le_mul_left 12 hmz_E
      have hm2 : 2 * (mz n + 1 + mv n) ≤ 2 * (Cz * E + E + Cm * E) := by omega
      have hm_pre : mpre n ≤ A_m * E := by dsimp only [mpre]; omega
      have hm_sp : mv_sp n ≤ A_m * E := by dsimp only [mv_sp]; omega
      exact max_le (le_trans hm_pre hAe) (le_trans hm_sp hAe)
    have h1 : tpre n + tv n + 1 ≤ (A_t + 1) * E := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : max (mpre n) (mv_sp n) + 1 ≤ (max A_m A_t + 1) * E := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h3 : max (mpre n) (mv_sp n) + 16 ≤ (max A_m A_t + 16) * E := by rw [Nat.add_mul]; omega
    have hprod := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 h1) h2) h3
    have hmul_E : 1024 * ((A_t + 1) * E) * ((max A_m A_t + 1) * E) * ((max A_m A_t + 16) * E) =
        ct * E ^ 3 := by dsimp only [ct]; ring
    have hE3 : E ^ 3 = 2 ^ (3 * Ke * (n + 1) ^ D) := by
      dsimp only [E]; rw [← Nat.pow_mul, show Ke * (n + 1) ^ D * 3 = 3 * Ke * (n + 1) ^ D by ring]
    exact le_trans hprod (by rw [hmul_E, hE3])
  · have heval_v : ∀ u r : Word, u.length ≤ mw x.length → r.length = mr x.length →
        BinaryMachine.evaluate (compileRProgToBM (padVerifierR M.prog c d))
          (pairWord (pairWord x u) r) (mt x.length) =
        BinaryMachine.evaluate M.prog (pairWord (pairWord (padWord c d x) u) r)
          (M.c * ((pairWord (pairWord (padWord c d x) u) r).length + 1) ^ M.k) := by
      intro u r hu hr
      let y := padWord c d x; let Z := pairWord (pairWord x u) r; let Z' := pairWord (pairWord y u) r
      have hy_len : y.length = yp x.length := padWord_length c d x
      have hx_le_y : x.length ≤ y.length := by
        rw [hy_len]; dsimp only [yp]; exact le_trans (by omega) (Nat.le_add_right _ _)
      have hZ'_le : Z'.length ≤ mz x.length := by
        have hz : Z'.length = 2 * (2 * y.length + u.length + 1) + r.length + 1 := by simp only [Z', pairWord_length]
        have hm : mz x.length = 4 * yp x.length + 2 * mw x.length + mr x.length + 3 := rfl
        rw [hz, hy_len, hm, hr]; omega
      have hZ_le : Z.length ≤ mz x.length := by
        have hz : Z.length = 2 * (2 * x.length + u.length + 1) + r.length + 1 := by simp only [Z, pairWord_length]
        have hm : mz x.length = 4 * yp x.length + 2 * mw x.length + mr x.length + 3 := rfl
        have hxy : x.length ≤ yp x.length := hy_len ▸ hx_le_y; rw [hz, hm, hr]; omega
      have hu1_raw := unpairR_run Z []
      rw [show unpairWord Z = some (pairWord x u, r) from unpairWord_pairWord _ _] at hu1_raw
      have hu1 := lift6to9_run (g := []) (h := []) (k := []) hu1_raw
      have hcp_r := RRun.copyTo (by decide : ir9_0 ≠ ir9_6) (setR9 r (pairWord x u) [] [] [] [] [] [] [])
      rw [setR9_0, supd_setR9_6, rtotalLen_setR9] at hcp_r
      have hcl_0 := RRun.clear ir9_0 (setR9 r (pairWord x u) [] [] [] [] r [] [])
      rw [supd_setR9_0, rtotalLen_setR9] at hcl_0
      have hcp_p := RRun.copyTo (by decide : ir9_1 ≠ ir9_0) (setR9 [] (pairWord x u) [] [] [] [] r [] [])
      rw [setR9_1, supd_setR9_0, rtotalLen_setR9] at hcp_p
      have hcl_1 := RRun.clear ir9_1 (setR9 (pairWord x u) (pairWord x u) [] [] [] [] r [] [])
      rw [supd_setR9_1, rtotalLen_setR9] at hcl_1; have hu2_raw := unpairR_run (pairWord x u) []
      rw [unpairWord_pairWord] at hu2_raw; have hu2 := lift6to9_run (g := r) (h := []) (k := []) hu2_raw
      have hcp_u := RRun.copyTo (by decide : ir9_0 ≠ ir9_7) (setR9 u x [] [] [] [] r [] [])
      rw [setR9_0, supd_setR9_7, rtotalLen_setR9] at hcp_u
      have hcl_0b := RRun.clear ir9_0 (setR9 u x [] [] [] [] r u []); rw [supd_setR9_0, rtotalLen_setR9] at hcl_0b
      have hcp_x8 := RRun.copyTo (by decide : ir9_1 ≠ ir9_8) (setR9 [] x [] [] [] [] r u [])
      rw [setR9_1, supd_setR9_8, rtotalLen_setR9] at hcp_x8
      have hcp_x0 := RRun.copyTo (by decide : ir9_1 ≠ ir9_0) (setR9 [] x [] [] [] [] r u x)
      rw [setR9_1, supd_setR9_0, rtotalLen_setR9] at hcp_x0
      have hcl_1b := RRun.clear ir9_1 (setR9 x x [] [] [] [] r u x); rw [supd_setR9_1, rtotalLen_setR9] at hcl_1b
      have hexp := by
        have e1 := computeExpR_run c d x; have e2 := RRun.pushBit ir2 false
          (setR6 [] [] [] [] (List.replicate (c * (x.length + 1) ^ d) false) [])
        rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at e2; simp only [List.length_nil, List.length_replicate] at e2
        have e3 := whilePop_doubleR2Exp_run (c * (x.length + 1) ^ d) 1 []
        simp only [Nat.one_mul, List.length_nil, Nat.zero_add, List.replicate_one] at e3
        exact lift6to9_run (g := r) (h := u) (k := x) (e1.seq (e2.seq e3))
      have hrv_p := RRun.revMove (by decide : ir9_2 ≠ ir9_1)
        (setR9 [] [] (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false) [] [] [] r u x)
      rw [setR9_2, setR9_1, supd_setR9_1, supd_setR9_2, List.append_nil, List.reverse_replicate,
        rtotalLen_setR9] at hrv_p
      have hcp_x0b := RRun.copyTo (by decide : ir9_8 ≠ ir9_0)
        (setR9 [] (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false) [] [] [] [] r u x)
      rw [setR9_8, supd_setR9_0, rtotalLen_setR9] at hcp_x0b; have hcl_8 := RRun.clear ir9_8
        (setR9 x (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false) [] [] [] [] r u x)
      rw [supd_setR9_8, rtotalLen_setR9] at hcl_8; have hmp1 := lift6to9_run (g := r) (h := u) (k := [])
        (makePairR_run x (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false) [] [])
      rw [show pairWord x (List.replicate (2 ^ (c * (x.length + 1) ^ d)) false) = y from rfl] at hmp1
      have hcp_u1 := RRun.copyTo (by decide : ir9_7 ≠ ir9_1) (setR9 y [] [] [] [] [] r u [])
      rw [setR9_7, supd_setR9_1, rtotalLen_setR9] at hcp_u1
      have hcl_7 := RRun.clear ir9_7 (setR9 y u [] [] [] [] r u []); rw [supd_setR9_7, rtotalLen_setR9] at hcl_7
      have hmp2 := lift6to9_run (g := r) (h := []) (k := []) (makePairR_run y u [] [])
      have hcp_r1 := RRun.copyTo (by decide : ir9_6 ≠ ir9_1) (setR9 (pairWord y u) [] [] [] [] [] r [] [])
      rw [setR9_6, supd_setR9_1, rtotalLen_setR9] at hcp_r1
      have hcl_6 := RRun.clear ir9_6 (setR9 (pairWord y u) r [] [] [] [] r [] [])
      rw [supd_setR9_6, rtotalLen_setR9] at hcl_6
      have hmp3 := lift6to9_run (g := []) (h := []) (k := []) (makePairR_run (pairWord y u) r [] [])
      obtain ⟨b, hb⟩ := M.total Z'
      obtain ⟨t_m, ht_m, final, hex_m, hhalt_m⟩ := (BinaryMachine.evaluate_spec M.prog Z' _ b).mp hb
      have ht_m_le : t_m ≤ mv x.length := le_trans ht_m
        (Nat.mul_le_mul_left M.c (Nat.pow_le_pow_left (by omega) M.k))
      let Sm := mz x.length + 1 + mv x.length; have hinv_m : ∀ k' ≤ t_m, ∀ mid, Executes (BinaryMachine.step M.prog)
          (BinaryMachine.initial Z') k' mid → mid.2.1.length + 1 + mid.2.2.2.length ≤ Sm ∧ mid.1 ≤ M.prog.length := by
        intro k' hk' mid hm; obtain ⟨hm1, hm2⟩ := bm_exec_tape_len_le_local M.prog Z' k' mid hm
        exact ⟨by dsimp only [Sm]; omega, hm2⟩
      have hsim_raw := bmSimProgR_halting_run M.prog Sm t_m Z' final hex_m
        (BinaryMachine.haltOutput_halts M.prog final hhalt_m) hinv_m
      rw [initRState5_eq, hhalt_m] at hsim_raw; have hsim := lift6to9_run (g := []) (h := []) (k := []) hsim_raw
      simp only [Option.getD_some, List.length_nil, Nat.add_zero] at hsim
      simp only [List.length_nil, Nat.add_zero] at hu1 hcp_r hcl_0 hcp_p hcl_1 hu2
      simp only [List.length_nil, Nat.add_zero] at hcp_u hcl_0b hcp_x8 hcp_x0 hcl_1b
      simp only [List.length_nil, List.length_replicate, Nat.add_zero] at hexp hrv_p hcp_x0b
      simp only [List.length_nil, List.length_replicate, Nat.add_zero] at hcl_8 hmp1 hcp_u1 hcl_7
      simp only [List.length_nil, Nat.add_zero, pairWord_length] at hmp2 hcp_r1 hcl_6 hmp3
      have hP1 : 1 ≤ (x.length + 1) ^ d := Nat.pow_pos (Nat.succ_pos _)
      have hcm_eq : (c + 2) * (x.length + 1) ^ d = c * (x.length + 1) ^ d + 2 * (x.length + 1) ^ d := by ring
      have hyl_le_mz : y.length ≤ mz x.length := by rw [hy_len]; dsimp only [mz]; omega
      have hx_le_mz : x.length ≤ mz x.length := le_trans hx_le_y hyl_le_mz
      have hpxu_le_mz : (pairWord x u).length ≤ mz x.length := by
        simp only [pairWord_length]; dsimp only [mz]; have : x.length ≤ yp x.length := hy_len ▸ hx_le_y; omega
      have hpyu_le_mz : (pairWord y u).length ≤ mz x.length := by
        simp only [pairWord_length]; rw [hy_len]; dsimp only [mz]; omega
      have hE_le_y : 2 ^ (c * (x.length + 1) ^ d) ≤ mz x.length := by
        have h2y : 2 ^ (c * (x.length + 1) ^ d) ≤ yp x.length := by dsimp only [yp]; omega
        exact le_trans h2y (hy_len ▸ hyl_le_mz)
      have hcP_le_mz : c * (x.length + 1) ^ d ≤ mz x.length := le_trans (nat_le_two_pow_local _) hE_le_y
      have hu_le_mz : u.length ≤ mz x.length := by dsimp only [mz]; omega
      have hr_le_mz : r.length ≤ mz x.length := by rw [hr]; dsimp only [mz]; omega
      have hc_le_cP : c ≤ c * (x.length + 1) ^ d := Nat.le_mul_of_pos_right c hP1
      have hall : RRun (padVerifierR M.prog c d) (initRState 8 Z)
          (setR9 [b] [] [] [] [] [] [] [] []) (tpre x.length + tv x.length)
          (max (mpre x.length) (mv_sp x.length)) := by
        rw [initRState8_eq]
        have hstep1 : RRun padVerStage1 (setR9 Z [] [] [] [] [] [] [] []) (setR9 x [] [] [] [] [] r u x)
            (40 * mz x.length + 50) (mpre x.length) := by
          have hs := hu1.seq <| hcp_r.seq <| hcl_0.seq <| hcp_p.seq <| hcl_1.seq <| hu2.seq <| hcp_u.seq <|
            hcl_0b.seq <| hcp_x8.seq <| hcp_x0.seq hcl_1b
          refine hs.mono ?_ ?_
          · omega
          · repeat' apply max_le; all_goals (dsimp only [mpre]; omega)
        have hstep2 : RRun (padVerStage2 c d) (setR9 x [] [] [] [] [] r u x) (setR9 Z' [] [] [] [] [] [] [] [])
            (45 * mz x.length + 2 * d * (x.length + 1) ^ d + 2 * d + 5 * c * (x.length + 1) ^ d + 45)
            (mpre x.length) := by
          have hs := hexp.seq <| hrv_p.seq <| hcp_x0b.seq <| hcl_8.seq <| hmp1.seq <| hcp_u1.seq <|
            hcl_7.seq <| hmp2.seq <| hcp_r1.seq <| hcl_6.seq hmp3
          have hmp3_m : 4 * (2 * y.length + u.length + 1) + 2 * r.length + 2 ≤ 2 * mz x.length := by
            rw [hy_len]; dsimp only [mz]; omega
          refine hs.mono ?_ ?_
          · omega
          · repeat' apply max_le; all_goals (dsimp only [mpre]; omega)
        have hstep23 := hstep2.seq hsim
        have hSm : max Sm Z'.length ≤ mz x.length + 1 + mv x.length := max_le le_rfl (by omega)
        have hm1 : 2 * max Sm Z'.length + M.prog.length + 8 ≤ mv_sp x.length := by dsimp only [mv_sp]; omega
        have htm1 : (2 * M.prog.length + 10) * (t_m + 1) ≤ (2 * M.prog.length + 10) * (mv x.length + 1) :=
          Nat.mul_le_mul_left _ (Nat.succ_le_succ ht_m_le)
        refine (hstep1.seq hstep23).mono (by dsimp only [tpre, tv]; omega) ?_
        exact max_le (le_max_left _ _) (max_le (le_max_left _ _) (le_trans hm1 (le_max_right _ _)))
      obtain ⟨t_tot, m_tot, ht_tot, hm_tot, hrr⟩ := hall
      have hbm := bmEvaluate_of_rprog (padVerifierR M.prog c d) Z hrr rfl
      have hclk : 1024 * (t_tot + 1) * (m_tot + 1) * (m_tot + 8 + 8) ≤ mt x.length := by
        have h1' : t_tot + 1 ≤ tpre x.length + tv x.length + 1 := Nat.succ_le_succ ht_tot
        have h2' : m_tot + 1 ≤ max (mpre x.length) (mv_sp x.length) + 1 := Nat.succ_le_succ hm_tot
        have h3' : m_tot + 8 + 8 ≤ max (mpre x.length) (mv_sp x.length) + 16 := by omega
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 1024 h1') h2') h3'
      exact (bm_evaluate_mono_local (compileRProgToBM (padVerifierR M.prog c d)) Z hbm hclk).trans hb.symm
    have hmr_eq : M.rLen (padWord c d x) = mr x.length := by
      have hplen : (padWord c d x).length = yp x.length := padWord_length c d x
      simp only [MerlinArthurProofSystems.MAProofSystem.rLen, mr, hplen]
    have hm_rlen_eq : M.cr * ((padWord c d x).length + 1) ^ M.kr = mr x.length := by
      simpa only [MerlinArthurProofSystems.MAProofSystem.rLen] using hmr_eq
    constructor
    · intro hLt
      have hpad_t : padLang c d L (padWord c d x) = true := by rw [padLang_padWord]; exact hLt
      obtain ⟨u, hu, hcnt⟩ := hpb (padWord c d x) hpad_t; rw [hmr_eq] at hcnt
      have hu' : u.length ≤ mw x.length := by simpa only [mw, yp, padWord_length, add_assoc] using hu
      refine ⟨u, hu', ?_⟩
      have hflt : ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
            BinaryMachine.evaluate (compileRProgToBM (padVerifierR M.prog c d))
              (pairWord (pairWord x u) r) (mt x.length) == some true) =
          ((ConstructiveKarpLipton.wordsOfLen (M.rLen (padWord c d x))).filter fun r =>
            M.accepts (padWord c d x) u r) := by
        rw [hmr_eq]; refine List.filter_congr fun r hr => ?_
        have hrl : r.length = mr x.length := (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
        rw [heval_v u r hu' hrl]; rfl
      rw [hmr_eq] at hflt; simpa only [hflt] using hcnt
    · intro hLf u hu
      have hpad_f : padLang c d L (padWord c d x) = false := by rw [padLang_padWord]; exact hLf
      have hsnd := M.sound (padWord c d x) hpad_f; dsimp only at hsnd; rw [hm_rlen_eq] at hsnd
      have hsub : ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
            BinaryMachine.evaluate (compileRProgToBM (padVerifierR M.prog c d))
              (pairWord (pairWord x u) r) (mt x.length) == some true).length ≤
          ((ConstructiveKarpLipton.wordsOfLen (mr x.length)).filter fun r =>
            @decide (∃ π : Word, BinaryMachine.evaluate M.prog (PNP.HeytingRefutationLattice.pairWord
                (PNP.HeytingRefutationLattice.pairWord (padWord c d x) π) r)
              (M.c * ((PNP.HeytingRefutationLattice.pairWord
                (PNP.HeytingRefutationLattice.pairWord (padWord c d x) π) r).length + 1) ^ M.k) = some true)
              (Classical.propDecidable _)).length := by
        refine filter_length_le_of_imp_local _ _ _ fun r hr htrue => ?_
        have hrl : r.length = mr x.length := (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
        rw [heval_v u r hu hrl] at htrue; simp only [beq_iff_eq] at htrue
        exact @decide_eq_true _ (Classical.propDecidable _) ⟨u, by simpa only [← pairWord_eq_heytingPair] using htrue⟩
      exact le_trans (Nat.mul_le_mul_left 3 hsub) hsnd

end TranslationalPadding

/-! ## Section 2: Exponential Hierarchy (`Σ₃^E ⊆ EXPSPACE`) and `EXPSPACE ⊄ P/poly` -/

section ExpSpaceHierarchyAndDiagonalization
open PNP.UniformEPrMANearMaxBounds (InBM_Sigma3Exp diagonalHardLang_inBM_sigma3Exp_near_max
  b2NearMaxHardLang b2NearMaxHardLang_inBM_sigma3Exp_near_max)

/-- Self-delimiting `bmPairWord` equals `BFTNonrelativizingMAExpCore.pairWord`. -/
theorem bmPairWord_eq_pairWord (a b : Word) : NearMaxCircuitAndLinearBounds.bmPairWord a b = pairWord a b := rfl
private def succSameLen : Word → Option Word
  | [] => none
  | false :: tl => some (true :: tl)
  | true :: tl => (succSameLen tl).map (false :: ·)
private def nextWordOpt (B : Nat) (w : Word) : Option Word := match succSameLen w with
  | some w' => some w'
  | none => if w.length < B then some (List.replicate (w.length + 1) false) else none
private def wordRankUpTo (w : Word) : Nat := (2 ^ w.length - 1) + SanthanamMA1LowerBound.wordToNat w
private theorem succSameLen_spec : ∀ w : Word, (∀ w', succSameLen w = some w' → w'.length = w.length ∧
        SanthanamMA1LowerBound.wordToNat w' = SanthanamMA1LowerBound.wordToNat w + 1) ∧
      (succSameLen w = none → SanthanamMA1LowerBound.wordToNat w + 1 = 2 ^ w.length)
  | [] => ⟨fun _ h => by simp [succSameLen] at h, fun _ => rfl⟩
  | false :: tl => by
      constructor
      · intro w' h
        simp only [succSameLen, Option.some.injEq] at h; subst h
        exact ⟨rfl, by simp [SanthanamMA1LowerBound.wordToNat]; omega⟩
      · intro h; simp [succSameLen] at h
  | true :: tl => by
      have ih := succSameLen_spec tl; constructor
      · intro w' h
        simp only [succSameLen] at h
        cases hs : succSameLen tl with
        | none => rw [hs] at h; simp at h
        | some tl' =>
            rw [hs] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h; have h1 := ih.1 tl' hs
            exact ⟨congrArg (· + 1) h1.1, by
              simp only [SanthanamMA1LowerBound.wordToNat, ↓reduceIte, Bool.false_eq_true, h1.2]; ring⟩
      · intro h
        simp only [succSameLen] at h
        cases hs : succSameLen tl with
        | some _ => rw [hs] at h; simp at h
        | none =>
            have h2 := ih.2 hs
            simp only [List.length_cons, Nat.pow_succ, SanthanamMA1LowerBound.wordToNat, ↓reduceIte]; omega
private theorem nextWordOpt_spec (B : Nat) {w : Word} (hw : w.length ≤ B) :
    (∀ w', nextWordOpt B w = some w' → w'.length ≤ B ∧ wordRankUpTo w' = wordRankUpTo w + 1) ∧
    (nextWordOpt B w = none → wordRankUpTo w + 1 = 2 ^ (B + 1) - 1) := by
  have h1 := succSameLen_spec w; constructor
  · intro w' h
    unfold nextWordOpt at h
    cases hs : succSameLen w with
    | some tl' =>
        rw [hs] at h; simp only [Option.some.injEq] at h; subst h; have ⟨hl, hn⟩ := h1.1 tl' hs
        exact ⟨hl ▸ hw, by unfold wordRankUpTo; rw [hl, hn]; omega⟩
    | none =>
        rw [hs] at h
        by_cases hlt : w.length < B
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h; subst h
          have hn := h1.2 hs; have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
          have hz : SanthanamMA1LowerBound.wordToNat (List.replicate (w.length + 1) false) = 0 := by
            clear * -; induction (w.length + 1) with
            | zero => rfl
            | succ m ihm => simp [List.replicate_succ, SanthanamMA1LowerBound.wordToNat, ihm]
          refine ⟨by simp; omega, ?_⟩; unfold wordRankUpTo
          rw [List.length_replicate, hz, Nat.add_zero, Nat.pow_succ]; omega
        · simp only [hlt, ↓reduceIte] at h; simp at h
  · intro h
    unfold nextWordOpt at h
    cases hs : succSameLen w with
    | some _ => rw [hs] at h; simp at h
    | none =>
        rw [hs] at h; have hlt : ¬ w.length < B := fun hlt => by simp only [hlt, ↓reduceIte] at h; simp at h
        have hlen : w.length = B := by omega
        have hn := h1.2 hs; have hpos : 1 ≤ 2 ^ B := Nat.one_le_two_pow; unfold wordRankUpTo
        rw [hlen, Nat.pow_succ]; rw [hlen] at hn; omega
private theorem wordRankUpTo_lt (B : Nat) {w : Word} (hw : w.length ≤ B) : wordRankUpTo w + 1 ≤ 2 ^ (B + 1) - 1 := by
  have hlt := SanthanamMA1LowerBound.wordToNat_lt w
  have hpow : 2 ^ w.length ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hw
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow; unfold wordRankUpTo; rw [Nat.pow_succ]; omega
private theorem wordRankUpTo_inj : ∀ {u v : Word}, wordRankUpTo u = wordRankUpTo v → u = v := by
  intro u v h; have hu := SanthanamMA1LowerBound.wordToNat_lt u; have hv := SanthanamMA1LowerBound.wordToNat_lt v
  have hpu : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow; have hpv : 1 ≤ 2 ^ v.length := Nat.one_le_two_pow
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hp : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by decide) hlt
      rw [Nat.pow_succ] at hp; unfold wordRankUpTo at h; omega
    · have hp : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by decide) hgt
      rw [Nat.pow_succ] at hp; unfold wordRankUpTo at h; omega
  have hnat : SanthanamMA1LowerBound.wordToNat u = SanthanamMA1LowerBound.wordToNat v := by
    unfold wordRankUpTo at h; rw [hlen] at h; omega
  have h1 := SanthanamMA1LowerBound.natToWord_wordToNat u; have h2 := SanthanamMA1LowerBound.natToWord_wordToNat v
  rw [← h1, ← h2, hlen, hnat]
private def ir6_0 : Fin 6 := 0
private theorem setR6_0 (a b c d e f : Word) : setR6 a b c d e f ir6_0 = a := rfl
private theorem supd_setR6_0 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir6_0 x = setR6 x b c d e f := by funext i; fin_cases i <;> rfl
private theorem setR6_4 (a b c d e f : Word) : setR6 a b c d e f ir4 = e := rfl
private theorem supd_setR6_4 (a b c d e f x : Word) :
    supd (setR6 a b c d e f) ir4 x = setR6 a b c d x f := by funext i; fin_cases i <;> rfl
private def ir16_0 : Fin 16 := 0
private def ir16_1 : Fin 16 := 1
private def ir16_4 : Fin 16 := 4
private def ir16_6 : Fin 16 := 6
private def ir16_7 : Fin 16 := 7
private def ir16_8 : Fin 16 := 8
private def ir16_9 : Fin 16 := 9
private def ir16_10 : Fin 16 := 10
private def ir16_11 : Fin 16 := 11
private def ir16_12 : Fin 16 := 12
private def ir16_13 : Fin 16 := 13
private def ir16_14 : Fin 16 := 14
private def ir16_15 : Fin 16 := 15
private def st16 (s6 : RState 6) (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : Word) : RState 16 :=
  fun i => match i.val with
    | 0 => s6 ir6_0 | 1 => s6 ir1 | 2 => s6 ir2 | 3 => s6 ir3 | 4 => s6 ir4 | 5 => s6 5
    | 6 => r6 | 7 => r7 | 8 => r8 | 9 => r9 | 10 => r10
    | 11 => r11 | 12 => r12 | 13 => r13 | 14 => r14 | _ => r15
private def tailLen16 (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : Word) : Nat :=
  r6.length + r7.length + r8.length + r9.length + r10.length +
    r11.length + r12.length + r13.length + r14.length + r15.length
private theorem st16_6 (s6 : RState 6) (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : Word) :
    st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 ir16_6 = r6 := rfl
private theorem supd_st16_0 (s6 : RState 6) (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 x : Word) :
    supd (st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) ir16_0 x =
      st16 (supd s6 ir6_0 x) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 := by funext i; fin_cases i <;> rfl
private theorem supd_st16_1 (s6 : RState 6) (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 x : Word) :
    supd (st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) ir16_1 x =
      st16 (supd s6 ir1 x) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 := by funext i; fin_cases i <;> rfl
private theorem supd_st16_6 (s6 : RState 6) (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 x : Word) :
    supd (st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) ir16_6 x =
      st16 s6 x r7 r8 r9 r10 r11 r12 r13 r14 r15 := by funext i; fin_cases i <;> rfl
private theorem rtotalLen_st16 (s6 : RState 6) (r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : Word) :
    rtotalLen (st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) =
      rtotalLen s6 + tailLen16 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 := by
  unfold rtotalLen totalLen stoList tailLen16
  change ([s6 0, s6 1, s6 2, s6 3, s6 4, s6 5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15].map List.length).sum =
    ([s6 0, s6 1, s6 2, s6 3, s6 4, s6 5].map List.length).sum + _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
private def lift6to16 (P : RProg 6) : RProg 16 := liftRProg (offsetEmbed 0 (by omega)) P
private theorem lift6to16_run {P : RProg 6} {s6 s6' : RState 6} {T M : Nat}
    {r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 : Word}
    (hr : RRun P s6 s6' T M) :
    RRun (lift6to16 P) (st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15)
      (st16 s6' r6 r7 r8 r9 r10 r11 r12 r13 r14 r15)
      T (M + tailLen16 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) := by
  have hL : combineRState (offsetInv 6 16 0)
      (st16 (setR6 [] [] [] [] [] []) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) s6 =
      st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 := by funext i; fin_cases i <;> rfl
  have hR : combineRState (offsetInv 6 16 0)
      (st16 (setR6 [] [] [] [] [] []) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) s6' =
      st16 s6' r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 := by funext i; fin_cases i <;> rfl
  have hO : offsetOuterLen (m := 6) 0
      (st16 (setR6 [] [] [] [] [] []) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) =
      tailLen16 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 := by
    unfold offsetOuterLen tailLen16
    change ((List.finRange 16).map fun j : Fin 16 => if 0 ≤ j.val ∧ j.val < 6 then 0
      else ((st16 (setR6 [] [] [] [] [] []) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) j).length).sum = _
    simp [List.finRange, List.ofFn, Fin.foldr_succ, st16]; omega
  have h := liftRProg_offset_run 0 (by omega : 0 + 6 ≤ 16)
    (st16 (setR6 [] [] [] [] [] []) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) hr
  rwa [hL, hR, hO] at h
private def computePow2MulR (c k : Nat) : RProg 6 := .seq (repeatSeqR c (.pushBit ir2 false)) <|
  .seq (.whilePop ir6_0 (repeatSeqR k doubleR2ExpProg) (repeatSeqR k doubleR2ExpProg)) <| .revMove ir2 ir4
private theorem repeatPushR2_run : ∀ (c m : Nat) (x : Word), RRun (repeatSeqR c (.pushBit ir2 false))
        (setR6 x [] (List.replicate m false) [] [] [])
        (setR6 x [] (List.replicate (c + m) false) [] [] []) c (x.length + c + m)
  | 0, m, x => by
      have h0 := RRun.nop (setR6 x [] (List.replicate m false) [] [] [])
      rw [rtotalLen_setR6] at h0; simp only [List.length_nil, List.length_replicate, Nat.zero_add] at h0 ⊢
      exact h0.mono le_rfl (by omega)
  | c + 1, m, x => by
      have h1 := RRun.pushBit ir2 false (setR6 x [] (List.replicate m false) [] [] [])
      rw [setR6_2, supd_setR6_2, ← List.replicate_succ, rtotalLen_setR6] at h1
      simp only [List.length_nil, List.length_replicate] at h1; have h2 := repeatPushR2_run c (m + 1) x
      rw [show c + (m + 1) = c + 1 + m by omega] at h2
      exact (h1.seq h2).mono (by omega) (max_le (by omega) (by omega))
private theorem repeatDoubleR2_run : ∀ (k a : Nat) (x : Word), RRun (repeatSeqR k doubleR2ExpProg)
        (setR6 x [] (List.replicate a false) [] [] [])
        (setR6 x [] (List.replicate (a * 2 ^ k) false) [] [] [])
        (3 * k) (x.length + 2 * (a * 2 ^ k))
  | 0, a, x => by
      have h0 := RRun.nop (setR6 x [] (List.replicate a false) [] [] []); rw [rtotalLen_setR6] at h0
      simp only [List.length_nil, List.length_replicate, Nat.pow_zero, Nat.mul_one, Nat.mul_zero, repeatSeqR] at h0 ⊢
      exact h0.mono le_rfl (by omega)
  | k + 1, a, x => by
      have hcp := RRun.copyTo (by decide : ir2 ≠ ir3) (setR6 x [] (List.replicate a false) [] [] [])
      rw [setR6_2, supd_setR6_3, rtotalLen_setR6] at hcp; have hap := RRun.appendTo (by decide : ir3 ≠ ir2)
        (setR6 x [] (List.replicate a false) (List.replicate a false) [] [])
      rw [setR6_3, setR6_2, supd_setR6_2, ← List.replicate_add, rtotalLen_setR6] at hap
      have hcl := RRun.clear ir3 (setR6 x [] (List.replicate (a + a) false) (List.replicate a false) [] [])
      rw [supd_setR6_3, rtotalLen_setR6] at hcl; simp only [List.length_nil, List.length_replicate] at hcp hap hcl
      have hd : RRun doubleR2ExpProg (setR6 x [] (List.replicate a false) [] [] [])
          (setR6 x [] (List.replicate (2 * a) false) [] [] []) 3 (x.length + 3 * a) := by
        rw [show a + a = 2 * a by omega] at hap hcl
        exact (hcp.seq (hap.seq hcl)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
      have ih := repeatDoubleR2_run k (2 * a) x
      rw [show 2 * a * 2 ^ k = a * 2 ^ (k + 1) by rw [Nat.pow_succ]; ring] at ih
      have hle : a ≤ a * 2 ^ (k + 1) := Nat.le_mul_of_pos_right a Nat.one_le_two_pow
      have hle3 : 3 * a ≤ 2 * (a * 2 ^ (k + 1)) := by
        have hp : 2 ≤ 2 ^ (k + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left 2 Nat.one_le_two_pow
        have : 2 * a ≤ a * 2 ^ (k + 1) := by calc 2 * a = a * 2 := Nat.mul_comm 2 a
          _ ≤ a * 2 ^ (k + 1) := Nat.mul_le_mul_left a hp
        omega
      exact (hd.seq ih).mono (by omega) (max_le (by omega) (by omega))
private theorem whilePop_pow2Mul_run : ∀ (x : Word) (k a : Nat),
      RRun (.whilePop ir6_0 (repeatSeqR k doubleR2ExpProg) (repeatSeqR k doubleR2ExpProg))
        (setR6 x [] (List.replicate a false) [] [] [])
        (setR6 [] [] (List.replicate (a * 2 ^ (k * x.length)) false) [] [] [])
        ((3 * k + 1) * x.length + 1) (x.length + 2 * (a * 2 ^ (k * x.length)))
  | [], k, a => by
      simp only [List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
      have hw := RRun.whileNil (p0 := repeatSeqR k doubleR2ExpProg) (p1 := repeatSeqR k doubleR2ExpProg)
        (setR6_0 [] [] (List.replicate a false) [] [] [])
      rw [rtotalLen_setR6] at hw; simp only [List.length_nil, List.length_replicate] at hw
      exact hw.mono le_rfl (by omega)
  | b :: bs, k, a => by
      have hs := repeatDoubleR2_run k a bs
      have hbody : RRun (if b then repeatSeqR k doubleR2ExpProg else repeatSeqR k doubleR2ExpProg)
          (supd (setR6 (b :: bs) [] (List.replicate a false) [] [] []) ir6_0 bs)
          (setR6 bs [] (List.replicate (a * 2 ^ k) false) [] [] [])
          (3 * k) (bs.length + 2 * (a * 2 ^ k)) := by
        rw [supd_setR6_0]; cases b <;> exact hs
      have ih := whilePop_pow2Mul_run bs k (a * 2 ^ k)
      have hexp_eq : a * 2 ^ k * 2 ^ (k * bs.length) = a * 2 ^ (k * (bs.length + 1)) := by
        simp only [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ring
      rw [hexp_eq] at ih; have hw := RRun.whileCons (setR6_0 (b :: bs) [] (List.replicate a false) [] [] []) hbody ih
      have hl_eq : (b :: bs).length = bs.length + 1 := rfl
      rw [rtotalLen_setR6] at hw; simp only [List.length_nil, List.length_replicate, hl_eq] at hw ⊢
      have hle : a ≤ a * 2 ^ (k * (bs.length + 1)) := Nat.le_mul_of_pos_right a Nat.one_le_two_pow
      have hle2 : a * 2 ^ k ≤ a * 2 ^ (k * (bs.length + 1)) :=
        Nat.mul_le_mul_left a (Nat.pow_le_pow_right (by decide) (by simp only [Nat.mul_add]; omega))
      have htm : (3 * k + 1) * (bs.length + 1) = (3 * k + 1) * bs.length + (3 * k + 1) := by ring
      refine hw.mono (by rw [htm]; omega) (max_le (by omega) (max_le (by omega) (by omega)))
private theorem computePow2MulR_run (c k : Nat) (x : Word) : RRun (computePow2MulR c k) (setR6 x [] [] [] [] [])
      (setR6 [] [] [] [] (List.replicate (c * 2 ^ (k * x.length)) false) [])
      (c + (3 * k + 1) * x.length + 2) (x.length + c + 2 * (c * 2 ^ (k * x.length))) := by
  have h1 := repeatPushR2_run c 0 x; simp only [List.replicate_zero, Nat.add_zero] at h1
  have h2 := whilePop_pow2Mul_run x k c; have h3 := RRun.revMove (by decide : ir2 ≠ ir4)
    (setR6 [] [] (List.replicate (c * 2 ^ (k * x.length)) false) [] [] [])
  rw [setR6_2, show setR6 [] [] (List.replicate (c * 2 ^ (k * x.length)) false) [] [] [] ir4 = [] from rfl,
    supd_setR6_4, supd_setR6_2, List.reverse_replicate, List.append_nil, rtotalLen_setR6] at h3
  simp only [List.length_nil, List.length_replicate] at h3
  have hle : c ≤ c * 2 ^ (k * x.length) := Nat.le_mul_of_pos_right c Nat.one_le_two_pow
  refine (h1.seq (h2.seq h3)).mono ?_ ?_
  · omega
  · repeat' apply max_le; all_goals omega
private def nextWordR (rW rRem rFlag : Fin 16) : RProg 16 := .seq (.pushBit ir16_0 true) <| .seq (.whilePop ir16_0
    (.popBit rW (.popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
        (.seq (.pushBit rW false) (.pushBit rFlag true)))
      (.seq (.pushBit rW true) (.pushBit rFlag true))
      (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true)))
    (.popBit rW (.popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
        (.seq (.pushBit rW false) (.pushBit rFlag true)))
      (.seq (.pushBit rW true) (.pushBit rFlag true))
      (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true)))) <|
  .whilePop ir16_1 (.pushBit rW false) (.pushBit rW false)
private theorem rtotalLen_supd {n : Nat} (s : RState n) (r : Fin n) (v : Word) :
    rtotalLen (supd s r v) + (s r).length = rtotalLen s + v.length :=
  totalLen_supd s r v
private theorem rtotalLen_ge_entry {n : Nat} (s : RState n) (r : Fin n) : (s r).length ≤ rtotalLen s := by
  have h := rtotalLen_supd s r []; simp only [List.length_nil, Nat.add_zero] at h; omega
private theorem whilePop_restoreFalse_run (rW : Fin 16) (hr0 : rW ≠ ir16_0) (hr1 : rW ≠ ir16_1) :
    ∀ (m : Nat) (s : RState 16), s ir16_1 = List.replicate m false →
      RRun (.whilePop ir16_1 (.pushBit rW false) (.pushBit rW false)) s
        (supd (supd s ir16_1 []) rW (List.replicate m false ++ s rW))
        (2 * m + 1) (rtotalLen s + m)
  | 0, s, hd1 => by
      simp only [List.replicate_zero, List.nil_append, Nat.mul_zero, Nat.zero_add] at hd1 ⊢
      have hw := RRun.whileNil (p0 := .pushBit rW false) (p1 := .pushBit rW false) hd1
      have hup1 : supd s ir16_1 [] = s := by funext i; by_cases hi : i = ir16_1 <;> simp [supd, hi, hd1]
      have hup2 : supd s rW (s rW) = s := by funext i; by_cases hi : i = rW <;> simp [supd, hi]
      rw [hup1, hup2]; exact hw.mono le_rfl (Nat.le_add_right _ _)
  | m + 1, s, hd1 => by
      let s1 := supd s ir16_1 (List.replicate m false)
      have hs1_1 : s1 ir16_1 = List.replicate m false := by simp [s1, supd]
      have hs1_W : s1 rW = s rW := by simp [s1, supd, hr1]
      have hp := RRun.pushBit rW false s1
      have hlen1 : rtotalLen s = rtotalLen s1 + 1 := by
        have h : rtotalLen s1 + (s ir16_1).length = rtotalLen s + (List.replicate m false).length :=
          rtotalLen_supd s ir16_1 (List.replicate m false)
        rw [hd1, List.length_replicate, List.length_replicate] at h; omega
      have hlen2 : rtotalLen s1 + 1 = rtotalLen s := hlen1.symm
      have hp' : RRun (.pushBit rW false) s1 (supd s1 rW (false :: s1 rW)) 1 (rtotalLen s) := by
        simpa [hlen2] using hp
      have hbody : RRun (if false then .pushBit rW false else .pushBit rW false) s1
          (supd s1 rW (false :: s1 rW)) 1 (rtotalLen s) := by
        simpa using hp'
      have ih := whilePop_restoreFalse_run rW hr0 hr1 m (supd s1 rW (false :: s1 rW))
        (by simp [supd, hr1.symm, hs1_1])
      have hrew1 : supd (supd (supd s1 rW (false :: s1 rW)) ir16_1 []) rW
          (List.replicate m false ++ supd s1 rW (false :: s1 rW) rW) =
          supd (supd s ir16_1 []) rW (List.replicate (m + 1) false ++ s rW) := by
        funext i
        by_cases hiW : i = rW
        · subst hiW; simp only [supd, ↓reduceIte, hs1_W, List.replicate_succ', List.append_assoc]; rfl
        · by_cases hi1 : i = ir16_1
          · subst hi1; simp only [supd, ↓reduceIte, hr1.symm]
          · simp [supd, hiW, hi1, s1]
      rw [hrew1] at ih; have hw := RRun.whileCons (r := ir16_1) (by rw [hd1, List.replicate_succ]) hbody ih
      have hlen_sp : rtotalLen (supd s1 rW (false :: s1 rW)) = rtotalLen s := by
        have h := rtotalLen_supd s1 rW (false :: s1 rW); simp only [List.length_cons] at h; omega
      rw [hlen_sp] at hw; exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
private theorem succ_replicate_prefix (m : Nat) (w : Word) : succSameLen (List.replicate m true ++ w) =
      (succSameLen w).map (List.replicate m false ++ ·) := by
  induction m with
  | zero => simp [Option.map_id']
  | succ m ihm =>
      rw [List.replicate_succ, List.cons_append, succSameLen, ihm]
      cases succSameLen w with
      | none => simp
      | some v => simp only [Option.map_some, List.replicate_succ, List.cons_append]
private theorem nextWordOpt_replicate_prefix (m B : Nat) (w : Word) : nextWordOpt B (List.replicate m true ++ w) =
      match succSameLen w with
      | some tl' => some (List.replicate m false ++ tl')
      | none => if m + w.length < B then some (List.replicate (m + w.length + 1) false) else none := by
  unfold nextWordOpt; rw [succ_replicate_prefix]
  cases succSameLen w <;> simp [List.length_replicate]
private theorem nextWordR_scan_run (rW rRem rFlag : Fin 16)
    (h0W : ir16_0 ≠ rW) (h0R : ir16_0 ≠ rRem) (h0F : ir16_0 ≠ rFlag)
    (h1W : ir16_1 ≠ rW) (h1R : ir16_1 ≠ rRem) (h1F : ir16_1 ≠ rFlag)
    (hWR : rW ≠ rRem) (hWF : rW ≠ rFlag) (hRF : rRem ≠ rFlag) :
    ∀ (w : Word) (m B : Nat) (s : RState 16),
      m + w.length ≤ B → s ir16_0 = [true] → s ir16_1 = List.replicate m false → s rW = w →
      s rRem = List.replicate (B - (m + w.length)) false → s rFlag = [] →
      let loopBody : RProg 16 := .popBit rW
          (.popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
            (.seq (.pushBit rW false) (.pushBit rFlag true)))
          (.seq (.pushBit rW true) (.pushBit rFlag true))
          (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true))
      match nextWordOpt B (List.replicate m true ++ w) with
      | some w' =>
          ∃ k : Nat, k ≤ w'.length ∧ m ≤ k ∧ w'.take k = List.replicate k false ∧
            RRun (.whilePop ir16_0 loopBody loopBody) s
              (supd (supd (supd (supd (supd s ir16_0 []) ir16_1 (List.replicate k false))
                rW (w'.drop k)) rRem (List.replicate (B - w'.length) false)) rFlag [true])
              (4 * w.length + 6) (rtotalLen s + 3)
      | none =>
          RRun (.whilePop ir16_0 loopBody loopBody) s
            (supd (supd (supd s ir16_0 []) ir16_1 (List.replicate (m + w.length) false)) rW [])
            (4 * w.length + 4) (rtotalLen s + 2)
  | [], m, B, s, hw, hs0, hs1, hsW, hsR, hsF => by
      dsimp only
      rw [nextWordOpt_replicate_prefix]; simp only [succSameLen, List.length_nil, Nat.add_zero] at hw hsR ⊢
      let s0 := supd s ir16_0 []
      have hs0_len : rtotalLen s = rtotalLen s0 + 1 := by
        have h := rtotalLen_supd s ir16_0 []
        dsimp only [s0] at ⊢; rw [hs0, List.length_singleton, List.length_nil] at h; omega
      have hs0W : s0 rW = [] := by simp [s0, supd, h0W.symm, hsW]
      have hs0R : s0 rRem = List.replicate (B - m) false := by simp [s0, supd, h0R.symm, hsR]
      have hs0F : s0 rFlag = [] := by simp [s0, supd, h0F.symm, hsF]
      let loopBody : RProg 16 := .popBit rW
          (.popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
            (.seq (.pushBit rW false) (.pushBit rFlag true)))
          (.seq (.pushBit rW true) (.pushBit rFlag true))
          (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true))
      by_cases hlt : m < B
      · simp only [hlt, ↓reduceIte]
        have hBm : B - m = (B - (m + 1)) + 1 := by omega
        let s1 := supd s0 rRem (List.replicate (B - (m + 1)) false)
        have hlen1 : rtotalLen s0 = rtotalLen s1 + 1 := by
          have h := rtotalLen_supd s0 rRem (List.replicate (B - (m + 1)) false)
          dsimp only [s1] at ⊢; rw [hs0R, List.length_replicate, List.length_replicate] at h; omega
        have hs1W : s1 rW = [] := by simp [s1, supd, hWR, hs0W]
        have hs1F : s1 rFlag = [] := by simp [s1, supd, hRF.symm, hs0F]
        have hp1 : RRun (.pushBit rW false) s1 (supd s1 rW [false]) 1 (rtotalLen s0) := by
          have h := RRun.pushBit rW false s1; rw [hs1W] at h; have hl : rtotalLen s1 + 1 = rtotalLen s0 := hlen1.symm
          simpa [hl] using h
        have hp2 : RRun (.pushBit rFlag true) (supd s1 rW [false])
            (supd (supd s1 rW [false]) rFlag [true]) 1 (rtotalLen s0 + 1) := by
          have h := RRun.pushBit rFlag true (supd s1 rW [false])
          have h1WF : supd s1 rW [false] rFlag = [] := by simp [supd, hWF.symm, hs1F]
          have hs1rw_len : rtotalLen (supd s1 rW [false]) = rtotalLen s0 := by
            have hh := rtotalLen_supd s1 rW [false]; rw [hs1W, List.length_nil, List.length_singleton] at hh; omega
          rw [h1WF, hs1rw_len] at h; exact h
        have h12 : RRun (.seq (.pushBit rW false) (.pushBit rFlag true)) s1
            (supd (supd s1 rW [false]) rFlag [true]) 2 (rtotalLen s0 + 1) :=
          (hp1.seq hp2).mono le_rfl (max_le (by omega) le_rfl)
        have hrem := RRun.popBitCons (pN := .nop)
          (p1 := .seq (.pushBit rW false) (.pushBit rFlag true)) (b := false)
          (by rw [hs0R, hBm, List.replicate_succ]) h12
        have hpw := RRun.popBitNil
          (p0 := .seq (.pushBit rW true) (.pushBit rFlag true))
          (p1 := .seq (.pushBit ir16_1 false) (.pushBit ir16_0 true)) hs0W hrem
        have hfin_len : rtotalLen (supd (supd s1 rW [false]) rFlag [true]) = rtotalLen s := by
          have hh := rtotalLen_supd (supd s1 rW [false]) rFlag [true]
          have h1wf : supd s1 rW [false] rFlag = [] := by simp [supd, hWF.symm, hs1F]
          have hlen_w : rtotalLen (supd s1 rW [false]) = rtotalLen s0 := by
            have hhh := rtotalLen_supd s1 rW [false]; rw [hs1W, List.length_nil, List.length_singleton] at hhh; omega
          rw [h1wf, List.length_nil, List.length_singleton, hlen_w] at hh; omega
        have hnil := RRun.whileNil (r := ir16_0) (p0 := loopBody) (p1 := loopBody)
          (s := supd (supd s1 rW [false]) rFlag [true])
          (by simp [s1, s0, supd, h0F, h0W, h0R])
        rw [hfin_len] at hnil
        have hd1 : (List.replicate (m + 1) false).drop m = [false] := by
          clear * -; induction m with
          | zero => rfl
          | succ k ih => simpa [List.replicate_succ] using ih
        have hrew : supd (supd (supd (supd (supd s ir16_0 []) ir16_1 (List.replicate m false))
            rW ((List.replicate (m + 1) false).drop m))
            rRem (List.replicate (B - (List.replicate (m + 1) false).length) false)) rFlag [true] =
            supd (supd s1 rW [false]) rFlag [true] := by
          rw [hd1, List.length_replicate]; funext i
          by_cases hiF : i = rFlag
          · subst hiF; simp [supd]
          · by_cases hiR : i = rRem
            · subst hiR; simp [s1, supd, hRF, hWR.symm]
            · by_cases hiW : i = rW
              · subst hiW; simp [s1, supd, hWF, hWR]
              · by_cases hi1 : i = ir16_1
                · subst hi1; simp [s1, s0, supd, h1F, h1R, h1W, hs1, show (ir16_1 : Fin 16) ≠ ir16_0 by decide]
                · simp [s1, s0, supd, hiF, hiR, hiW, hi1]
        refine ⟨m, by simp, le_rfl, by simp [List.take_replicate], ?_⟩; rw [hrew]
        exact (RRun.whileCons hs0 hpw hnil).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
      · simp only [hlt, ↓reduceIte]
        have hBm : B - m = 0 := by omega
        rw [hBm, List.replicate_zero] at hs0R; have hrem : RRun .nop s0 s0 0 (rtotalLen s0) := RRun.nop s0
        have hpr := RRun.popBitNil
          (p0 := .seq (.pushBit rW false) (.pushBit rFlag true))
          (p1 := .seq (.pushBit rW false) (.pushBit rFlag true)) hs0R hrem
        have hpw := RRun.popBitNil
          (p0 := .seq (.pushBit rW true) (.pushBit rFlag true))
          (p1 := .seq (.pushBit ir16_1 false) (.pushBit ir16_0 true)) hs0W hpr
        have hnil := RRun.whileNil (r := ir16_0) (p0 := loopBody) (p1 := loopBody)
          (s := s0) (by simp [s0, supd])
        have hrew : supd (supd (supd s ir16_0 []) ir16_1 (List.replicate m false)) rW [] = s0 := by
          funext i
          by_cases hiW : i = rW
          · subst hiW; simp [s0, supd, h0W.symm, hsW]
          · by_cases hi1 : i = ir16_1
            · subst hi1; simp [s0, supd, h1W, hs1, show (ir16_1 : Fin 16) ≠ ir16_0 by decide]
            · simp [s0, supd, hiW, hi1]
        rw [hrew]
        exact (RRun.whileCons hs0 hpw hnil).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | false :: tl, m, B, s, hw, hs0, hs1, hsW, hsR, hsF => by
      dsimp only; rw [nextWordOpt_replicate_prefix]
      simp only [succSameLen, List.length_cons, List.length_append, List.length_replicate] at hw ⊢
      let s0 := supd s ir16_0 []; let s1 := supd s0 rW tl; let loopBody : RProg 16 := .popBit rW
          (.popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
            (.seq (.pushBit rW false) (.pushBit rFlag true)))
          (.seq (.pushBit rW true) (.pushBit rFlag true))
          (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true))
      have hs0_len : rtotalLen s = rtotalLen s0 + 1 := by
        have h : rtotalLen s0 + (s ir16_0).length = rtotalLen s + ([] : Word).length := rtotalLen_supd s ir16_0 []
        rw [hs0, List.length_singleton, List.length_nil] at h; omega
      have hs1_len : rtotalLen s0 = rtotalLen s1 + 1 := by
        have h : rtotalLen s1 + (s0 rW).length = rtotalLen s0 + tl.length := rtotalLen_supd s0 rW tl
        rw [show s0 rW = false :: tl by simp [s0, supd, h0W.symm, hsW], List.length_cons] at h; omega
      have hs1W : s1 rW = tl := by simp [s1, supd]
      have hs1F : s1 rFlag = [] := by simp [s1, s0, supd, hWF.symm, h0F.symm, hsF]
      have hp1t : RRun (.pushBit rW true) s1 (supd s1 rW (true :: tl)) 1 (rtotalLen s0) := by
        have h := RRun.pushBit rW true s1; rw [hs1W] at h
        have hs1rw : rtotalLen s1 + 1 = rtotalLen s0 := hs1_len.symm; simpa [hs1rw] using h
      have hp2 : RRun (.pushBit rFlag true) (supd s1 rW (true :: tl))
          (supd (supd s1 rW (true :: tl)) rFlag [true]) 1 (rtotalLen s0 + 1) := by
        have h := RRun.pushBit rFlag true (supd s1 rW (true :: tl))
        have h1WF : supd s1 rW (true :: tl) rFlag = [] := by simp [supd, hWF.symm, hs1F]
        have hs1rw_len : rtotalLen (supd s1 rW (true :: tl)) = rtotalLen s0 := by
          have hh : rtotalLen (supd s1 rW (true :: tl)) + (s1 rW).length =
              rtotalLen s1 + (true :: tl).length := rtotalLen_supd s1 rW (true :: tl)
          rw [hs1W, List.length_cons] at hh; omega
        rw [h1WF, hs1rw_len] at h; exact h
      have h12 : RRun (.seq (.pushBit rW true) (.pushBit rFlag true)) s1
          (supd (supd s1 rW (true :: tl)) rFlag [true]) 2 (rtotalLen s0 + 1) :=
        (hp1t.seq hp2).mono le_rfl (max_le (by omega) le_rfl)
      have hpop := RRun.popBitCons (pN := .popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
          (.seq (.pushBit rW false) (.pushBit rFlag true)))
        (p1 := .seq (.pushBit ir16_1 false) (.pushBit ir16_0 true)) (b := false)
        (by simp [s0, supd, h0W.symm, hsW]) h12
      have hfin_len : rtotalLen (supd (supd s1 rW (true :: tl)) rFlag [true]) = rtotalLen s := by
        have hh := rtotalLen_supd (supd s1 rW (true :: tl)) rFlag [true]
        have h1wf : supd s1 rW (true :: tl) rFlag = [] := by simp [supd, hWF.symm, hs1F]
        have hlen_w : rtotalLen (supd s1 rW (true :: tl)) = rtotalLen s0 := by
          have hhh := rtotalLen_supd s1 rW (true :: tl); rw [hs1W, List.length_cons] at hhh; omega
        rw [h1wf, List.length_nil, List.length_singleton, hlen_w] at hh; omega
      have hnil := RRun.whileNil (r := ir16_0) (p0 := loopBody) (p1 := loopBody)
        (s := supd (supd s1 rW (true :: tl)) rFlag [true])
        (by simp [s1, s0, supd, h0F, h0W])
      rw [hfin_len] at hnil
      have hdrop : (List.replicate m false ++ (true :: tl)).drop m = true :: tl := by
        rw [List.drop_left' (List.length_replicate)]
      have hrew : supd (supd (supd (supd (supd s ir16_0 []) ir16_1 (List.replicate m false))
          rW ((List.replicate m false ++ (true :: tl)).drop m))
          rRem (List.replicate (B - (m + (tl.length + 1))) false)) rFlag [true] =
          supd (supd s1 rW (true :: tl)) rFlag [true] := by
        rw [hdrop]; funext i
        by_cases hiF : i = rFlag
        · subst hiF; simp [supd]
        · by_cases hiR : i = rRem
          · subst hiR; simp [s1, s0, supd, hWR.symm, h0R.symm, hsR]
          · by_cases hiW : i = rW
            · subst hiW; simp [s1, supd, hWF, hWR]
            · by_cases hi1 : i = ir16_1
              · subst hi1; simp [s1, s0, supd, h1F, h1R, h1W, hs1, show (ir16_1 : Fin 16) ≠ ir16_0 by decide]
              · simp [s1, s0, supd, hiF, hiR, hiW, hi1]
      refine ⟨m, by simp, le_rfl, by simp [List.take_left' (List.length_replicate)], ?_⟩; rw [hrew]
      exact (RRun.whileCons hs0 hpop hnil).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | true :: tl, m, B, s, hw, hs0, hs1, hsW, hsR, hsF => by
      dsimp only; let loopBody : RProg 16 := .popBit rW
          (.popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
            (.seq (.pushBit rW false) (.pushBit rFlag true)))
          (.seq (.pushBit rW true) (.pushBit rFlag true))
          (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true))
      let s0 := supd s ir16_0 []; let s1 := supd s0 rW tl; let s2 := supd s1 ir16_1 (List.replicate (m + 1) false)
      let s3 := supd s2 ir16_0 [true]
      have hs0_len : rtotalLen s = rtotalLen s0 + 1 := by
        have h : rtotalLen s0 + (s ir16_0).length = rtotalLen s + ([] : Word).length := rtotalLen_supd s ir16_0 []
        rw [hs0, List.length_singleton, List.length_nil] at h; omega
      have hs1_len : rtotalLen s0 = rtotalLen s1 + 1 := by
        have h : rtotalLen s1 + (s0 rW).length = rtotalLen s0 + tl.length := rtotalLen_supd s0 rW tl
        rw [show s0 rW = true :: tl by simp [s0, supd, h0W.symm, hsW], List.length_cons] at h; omega
      have hs2_len : rtotalLen s2 = rtotalLen s1 + 1 := by
        have h : rtotalLen s2 + (s1 ir16_1).length = rtotalLen s1 + (List.replicate (m + 1) false).length :=
          rtotalLen_supd s1 ir16_1 (List.replicate (m + 1) false)
        rw [show s1 ir16_1 = List.replicate m false by
          simp [s1, s0, supd, h1W, show (ir16_1 : Fin 16) ≠ ir16_0 by decide, hs1],
          List.length_replicate, List.length_replicate] at h; omega
      have hs3_len : rtotalLen s3 = rtotalLen s2 + 1 := by
        have h : rtotalLen s3 + (s2 ir16_0).length = rtotalLen s2 + ([true] : Word).length :=
          rtotalLen_supd s2 ir16_0 [true]
        rw [show s2 ir16_0 = [] by
          simp [s2, s1, s0, supd, show (ir16_0 : Fin 16) ≠ ir16_1 by decide, h0W],
          List.length_nil, List.length_singleton] at h; omega
      have hp1 : RRun (.pushBit ir16_1 false) s1 s2 1 (rtotalLen s0) := by
        have h := RRun.pushBit ir16_1 false s1
        rw [show s1 ir16_1 = List.replicate m false by
          simp [s1, s0, supd, h1W, show (ir16_1 : Fin 16) ≠ ir16_0 by decide, hs1], ← List.replicate_succ] at h
        have hsl : rtotalLen s1 + 1 = rtotalLen s0 := hs1_len.symm; simpa [s2, hsl] using h
      have hp2 : RRun (.pushBit ir16_0 true) s2 s3 1 (rtotalLen s0 + 1) := by
        have h := RRun.pushBit ir16_0 true s2
        rw [show s2 ir16_0 = [] by
          simp [s2, s1, s0, supd, show (ir16_0 : Fin 16) ≠ ir16_1 by decide, h0W]] at h
        have hsl : rtotalLen s2 + 1 = rtotalLen s0 + 1 := by omega
        simpa [s3, hsl] using h
      have h12 : RRun (.seq (.pushBit ir16_1 false) (.pushBit ir16_0 true)) s1 s3 2 (rtotalLen s0 + 1) :=
        (hp1.seq hp2).mono le_rfl (max_le (by omega) le_rfl)
      have hpop := RRun.popBitCons (pN := .popBit rRem .nop (.seq (.pushBit rW false) (.pushBit rFlag true))
          (.seq (.pushBit rW false) (.pushBit rFlag true)))
        (p0 := .seq (.pushBit rW true) (.pushBit rFlag true)) (b := true)
        (by simp [s0, supd, h0W.symm, hsW]) h12
      have ih := nextWordR_scan_run rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF
        tl (m + 1) B s3 (by simp at hw; omega)
        (by simp [s3, s2, s1, s0, supd])
        (by simp [s3, s2, s1, s0, supd, show (ir16_1 : Fin 16) ≠ ir16_0 by decide])
        (by simp [s3, s2, s1, s0, supd, h0W.symm, h1W.symm])
        (by simp [s3, s2, s1, s0, supd, h0R.symm, hWR.symm, h1R.symm, hsR]; omega)
        (by simp [s3, s2, s1, s0, supd, h0F.symm, hWF.symm, h1F.symm, hsF])
      have heq_next : nextWordOpt B (List.replicate m true ++ true :: tl) =
          nextWordOpt B (List.replicate (m + 1) true ++ tl) := by
        rw [List.replicate_succ', List.append_assoc]; rfl
      rw [heq_next]
      cases hnw : nextWordOpt B (List.replicate (m + 1) true ++ tl) with
      | none =>
          rw [hnw] at ih; have hwc := RRun.whileCons hs0 hpop ih
          have hm : m + (true :: tl).length = m + 1 + tl.length := by simp; omega
          have hrew : supd (supd (supd s3 ir16_0 []) ir16_1 (List.replicate (m + 1 + tl.length) false)) rW [] =
              supd (supd (supd s ir16_0 []) ir16_1 (List.replicate (m + (true :: tl).length) false)) rW [] := by
            rw [hm]; funext i
            by_cases hiW : i = rW
            · rw [hiW]; simp [supd]
            · by_cases hi1 : i = ir16_1
              · rw [hi1]; simp [supd]
              · by_cases hi0 : i = ir16_0
                · rw [hi0]; simp [supd]
                · simp [s3, s2, s1, s0, supd, hiW, hi1, hi0]
          rw [hrew] at hwc; exact hwc.mono (by simp; omega) (max_le (by omega) (max_le (by omega) (by omega)))
      | some w' =>
          rw [hnw] at ih; obtain ⟨k, hk1, hk2, hk3, hih⟩ := ih; have hwc := RRun.whileCons hs0 hpop hih
          have hrew : supd (supd (supd (supd (supd s3 ir16_0 []) ir16_1 (List.replicate k false))
              rW (w'.drop k)) rRem (List.replicate (B - w'.length) false)) rFlag [true] =
              supd (supd (supd (supd (supd s ir16_0 []) ir16_1 (List.replicate k false))
              rW (w'.drop k)) rRem (List.replicate (B - w'.length) false)) rFlag [true] := by
            funext i
            by_cases hiF : i = rFlag
            · subst hiF; simp [supd]
            · by_cases hiR : i = rRem
              · subst hiR; simp [supd, hRF]
              · by_cases hiW : i = rW
                · subst hiW; simp [supd, hWF, hWR]
                · by_cases hi1 : i = ir16_1
                  · subst hi1; simp [supd, h1F, h1R, h1W]
                  · by_cases hi0 : i = ir16_0
                    · subst hi0; simp [supd, h0F, h0R, h0W]
                    · simp [s3, s2, s1, s0, supd, hiF, hiR, hiW, hi1, hi0]
          rw [hrew] at hwc
          exact ⟨k, hk1, by omega, hk3, hwc.mono (by simp; omega) (max_le (by omega) (max_le (by omega) (by omega)))⟩
private theorem nextWordR_run (rW rRem rFlag : Fin 16)
    (h0W : ir16_0 ≠ rW) (h0R : ir16_0 ≠ rRem) (h0F : ir16_0 ≠ rFlag)
    (h1W : ir16_1 ≠ rW) (h1R : ir16_1 ≠ rRem) (h1F : ir16_1 ≠ rFlag)
    (hWR : rW ≠ rRem) (hWF : rW ≠ rFlag) (hRF : rRem ≠ rFlag)
    (w : Word) (B : Nat) (s : RState 16)
    (hw : w.length ≤ B) (hs0 : s ir16_0 = []) (hs1 : s ir16_1 = []) (hsW : s rW = w)
    (hsR : s rRem = List.replicate (B - w.length) false) (hsF : s rFlag = []) :
    match nextWordOpt B w with
    | some w' =>
        RRun (nextWordR rW rRem rFlag) s
          (supd (supd (supd s rW w') rRem (List.replicate (B - w'.length) false)) rFlag [true])
          (6 * B + 10) (rtotalLen s + B + 4)
    | none =>
        RRun (nextWordR rW rRem rFlag) s (supd s rW (List.replicate w.length false))
          (6 * B + 10) (rtotalLen s + B + 4) := by
  have hp0 := RRun.pushBit ir16_0 true s; let s' := supd s ir16_0 [true]
  have hp0' : RRun (.pushBit ir16_0 true) s s' 1 (rtotalLen s + 1) := by simpa [s', hs0] using hp0
  have hs'_len : rtotalLen s' = rtotalLen s + 1 := by
    have := rtotalLen_supd s ir16_0 [true]; rw [hs0, List.length_nil, List.length_singleton] at this; omega
  have hscan := nextWordR_scan_run rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF
    w 0 B s' (by omega) (by simp [s', supd])
    (by simp [s', supd, show (ir16_1 : Fin 16) ≠ ir16_0 by decide, hs1])
    (by simp [s', supd, h0W.symm, hsW]) (by simp [s', supd, h0R.symm, hsR])
    (by simp [s', supd, h0F.symm, hsF])
  simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at hscan
  cases hnw : nextWordOpt B w with
  | none =>
      rw [hnw] at hscan; let s1 := supd (supd (supd s' ir16_0 []) ir16_1 (List.replicate w.length false)) rW []
      have hrest := whilePop_restoreFalse_run rW h0W.symm h1W.symm w.length s1 (by simp [s1, supd, h1W])
      have hs1_len : rtotalLen s1 ≤ rtotalLen s + 2 := by
        have hs0e : supd s' ir16_0 [] = s := by funext i; by_cases hi : i = ir16_0 <;> simp [s', supd, hi, hs0]
        have h1 := rtotalLen_supd s ir16_1 (List.replicate w.length false)
        have h2 := rtotalLen_supd (supd s ir16_1 (List.replicate w.length false)) rW []
        rw [hs1, List.length_nil, List.length_replicate] at h1
        have hs2W : (supd s ir16_1 (List.replicate w.length false)) rW = w := by simp [supd, h1W.symm, hsW]
        rw [hs2W, List.length_nil] at h2
        have hlen_w : w.length ≤ rtotalLen s := by rw [← hsW]; exact rtotalLen_ge_entry s rW
        have hs1_eq : s1 = supd (supd s ir16_1 (List.replicate w.length false)) rW [] := by simp [s1, hs0e]
        rw [hs1_eq]; omega
      have hrew : supd (supd s1 ir16_1 []) rW (List.replicate w.length false ++ s1 rW) =
          supd s rW (List.replicate w.length false) := by
        have hs1W : s1 rW = [] := by simp [s1, supd]
        rw [hs1W, List.append_nil]; funext i
        by_cases hiW : i = rW
        · rw [hiW]; simp [supd]
        · by_cases hi1 : i = ir16_1
          · rw [hi1]; simp [supd, h1W, hs1]
          · by_cases hi0 : i = ir16_0
            · rw [hi0]; simp [s1, s', supd, h0W, hs0, show (ir16_0 : Fin 16) ≠ ir16_1 by decide]
            · simp [s1, s', supd, hiW, hi1, hi0]
      rw [hrew] at hrest
      refine (hp0'.seq (hscan.seq hrest)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
  | some w' =>
      rw [hnw] at hscan; obtain ⟨k, hk1, _, hk3, hsrun⟩ := hscan
      have hw'len : w'.length ≤ B := (nextWordOpt_spec B hw).1 w' hnw |>.1
      let s1 := supd (supd (supd (supd (supd s' ir16_0 []) ir16_1 (List.replicate k false))
        rW (w'.drop k)) rRem (List.replicate (B - w'.length) false)) rFlag [true]
      have hrest := whilePop_restoreFalse_run rW h0W.symm h1W.symm k s1
        (by simp [s1, supd, h1F, h1R, h1W])
      have hs1W : s1 rW = w'.drop k := by simp [s1, supd, hWF, hWR]
      have hrew : supd (supd s1 ir16_1 []) rW (List.replicate k false ++ s1 rW) =
          supd (supd (supd s rW w') rRem (List.replicate (B - w'.length) false)) rFlag [true] := by
        rw [hs1W, ← hk3, List.take_append_drop]; funext i
        by_cases hiF : i = rFlag
        · rw [hiF]; simp [s1, supd, hWF.symm, h1F.symm]
        · by_cases hiR : i = rRem
          · rw [hiR]; simp [s1, supd, hRF, hWR.symm, h1R.symm]
          · by_cases hiW : i = rW
            · rw [hiW]; simp [supd, hWF, hWR]
            · by_cases hi1 : i = ir16_1
              · rw [hi1]; simp [s1, supd, h1F, h1R, h1W, hs1]
              · by_cases hi0 : i = ir16_0
                · rw [hi0]; simp [s1, s', supd, h0F, h0R, h0W, hs0, show (ir16_0 : Fin 16) ≠ ir16_1 by decide]
                · simp [s1, s', supd, hiF, hiR, hiW, hi1, hi0]
      rw [hrew] at hrest
      have hs1_len : rtotalLen s1 = rtotalLen s + 1 := by
        have hs0e : supd s' ir16_0 [] = s := by funext i; by_cases hi : i = ir16_0 <;> simp [s', supd, hi, hs0]
        let t1 := supd s ir16_1 (List.replicate k false); let t2 := supd t1 rW (w'.drop k)
        let t3 := supd t2 rRem (List.replicate (B - w'.length) false); let t4 := supd t3 rFlag [true]
        have hs1_eq : s1 = t4 := by simp [s1, t4, t3, t2, t1, hs0e]
        have ha : rtotalLen t1 + 0 = rtotalLen s + k := by
          have h := rtotalLen_supd s ir16_1 (List.replicate k false)
          simpa [t1, hs1, List.length_nil, List.length_replicate] using h
        have hb : rtotalLen t2 + w.length = rtotalLen t1 + (w'.length - k) := by
          have h := rtotalLen_supd t1 rW (w'.drop k)
          have ht1W : t1 rW = w := by simp [t1, supd, h1W.symm, hsW]
          simpa [t2, ht1W, List.length_drop] using h
        have hc : rtotalLen t3 + (B - w.length) = rtotalLen t2 + (B - w'.length) := by
          have h := rtotalLen_supd t2 rRem (List.replicate (B - w'.length) false)
          have ht2R : t2 rRem = List.replicate (B - w.length) false := by simp [t2, t1, supd, hWR.symm, h1R.symm, hsR]
          simpa [t3, ht2R, List.length_replicate] using h
        have hd : rtotalLen t4 + 0 = rtotalLen t3 + 1 := by
          have h := rtotalLen_supd t3 rFlag [true]
          have ht3F : t3 rFlag = [] := by simp [t3, t2, t1, supd, hRF.symm, hWF.symm, h1F.symm, hsF]
          simpa [t4, ht3F, List.length_nil, List.length_singleton] using h
        rw [hs1_eq]; omega
      have hkB : k ≤ B := le_trans hk1 hw'len
      refine (hp0'.seq (hsrun.seq hrest)).mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
private abbrev f16to18 (r : Fin 16) : Fin 18 := ⟨r.val, Nat.lt_trans r.isLt (by decide)⟩
private abbrev ir18_0 : Fin 18 := f16to18 ir16_0
private abbrev ir18_1 : Fin 18 := f16to18 ir16_1
private abbrev ir18_4 : Fin 18 := f16to18 ir16_4
private abbrev ir18_6 : Fin 18 := f16to18 ir16_6
private abbrev ir18_7 : Fin 18 := f16to18 ir16_7
private abbrev ir18_8 : Fin 18 := f16to18 ir16_8
private abbrev ir18_9 : Fin 18 := f16to18 ir16_9
private abbrev ir18_10 : Fin 18 := f16to18 ir16_10
private abbrev ir18_11 : Fin 18 := f16to18 ir16_11
private abbrev ir18_12 : Fin 18 := f16to18 ir16_12
private abbrev ir18_13 : Fin 18 := f16to18 ir16_13
private abbrev ir18_14 : Fin 18 := f16to18 ir16_14
private abbrev ir18_15 : Fin 18 := f16to18 ir16_15
private def ir18_16 : Fin 18 := 16
private def ir18_17 : Fin 18 := 17
private theorem fin6_ne_of_ge {r : Fin 16} (hr : 6 ≤ r.val) (i : Fin 6) :
    (⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ : Fin 16) ≠ r := by
  intro h; have := congrArg Fin.val h; simp at this; omega
private theorem f16to18_ne_low {r : Fin 16} (hr : 6 ≤ r.val) (j : Fin 18) (hj : j.val < 6) : f16to18 r ≠ j := by
  intro h; have := congrArg Fin.val h; simp only at this; omega
private def st18 (s16 : RState 16) (r16 r17 : Word) : RState 18 :=
  fun i => if h : i.val < 16 then s16 ⟨i.val, h⟩ else if i.val = 16 then r16 else r17
private theorem st18_f16 (s16 : RState 16) (r16 r17 : Word) (r : Fin 16) : st18 s16 r16 r17 (f16to18 r) = s16 r := by
  simp only [st18, r.isLt, ↓reduceDIte]
private theorem st18_16 (s16 : RState 16) (r16 r17 : Word) : st18 s16 r16 r17 ir18_16 = r16 := rfl
private theorem st18_17 (s16 : RState 16) (r16 r17 : Word) : st18 s16 r16 r17 ir18_17 = r17 := rfl
private theorem supd_st18_f16 (s16 : RState 16) (r16 r17 : Word) (r : Fin 16) (v : Word) :
    supd (st18 s16 r16 r17) (f16to18 r) v = st18 (supd s16 r v) r16 r17 := by
  funext i; fin_cases i <;> fin_cases r <;> rfl
private theorem supd_st18_16 (s16 : RState 16) (r16 r17 v : Word) :
    supd (st18 s16 r16 r17) ir18_16 v = st18 s16 v r17 := by
  funext i; fin_cases i <;> rfl
private theorem supd_st18_17 (s16 : RState 16) (r16 r17 v : Word) :
    supd (st18 s16 r16 r17) ir18_17 v = st18 s16 r16 v := by
  funext i; fin_cases i <;> rfl
private theorem rtotalLen_st18 (s16 : RState 16) (r16 r17 : Word) :
    rtotalLen (st18 s16 r16 r17) = rtotalLen s16 + r16.length + r17.length := by
  unfold rtotalLen totalLen stoList
  change ([s16 0, s16 1, s16 2, s16 3, s16 4, s16 5, s16 6, s16 7, s16 8, s16 9, s16 10,
      s16 11, s16 12, s16 13, s16 14, s16 15, r16, r17].map List.length).sum =
    ([s16 0, s16 1, s16 2, s16 3, s16 4, s16 5, s16 6, s16 7, s16 8, s16 9, s16 10,
      s16 11, s16 12, s16 13, s16 14, s16 15].map List.length).sum + r16.length + r17.length
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
private theorem initRState17_eq (x : Word) :
    initRState 17 x = st18 (st16 (setR6 x [] [] [] [] []) [] [] [] [] [] [] [] [] [] []) [] [] := by
  funext i; fin_cases i <;> rfl
private def lift16to18 (P : RProg 16) : RProg 18 := liftRProg (offsetEmbed 0 (by omega)) P
private theorem lift16to18_run {P : RProg 16} {s16 s16' : RState 16} {T M : Nat}
    {r16 r17 : Word} (hr : RRun P s16 s16' T M) :
    RRun (lift16to18 P) (st18 s16 r16 r17) (st18 s16' r16 r17)
      T (M + r16.length + r17.length) := by
  let empty16 : RState 16 := fun _ => []
  have hL : combineRState (offsetInv 16 18 0) (st18 empty16 r16 r17) s16 = st18 s16 r16 r17 := by
    funext i; fin_cases i <;> rfl
  have hR : combineRState (offsetInv 16 18 0) (st18 empty16 r16 r17) s16' = st18 s16' r16 r17 := by
    funext i; fin_cases i <;> rfl
  have hO : offsetOuterLen (m := 16) 0 (st18 empty16 r16 r17) = r16.length + r17.length := by
    unfold offsetOuterLen
    change ((List.finRange 18).map fun j : Fin 18 =>
      if 0 ≤ j.val ∧ j.val < 16 then 0 else (st18 empty16 r16 r17 j).length).sum = _
    simp [List.finRange, List.ofFn, Fin.foldr_succ, st18]
  have h := liftRProg_offset_run 0 (by omega : 0 + 16 ≤ 18) (st18 empty16 r16 r17) hr; rw [hL, hR, hO] at h
  exact h.mono le_rfl (by omega)
private def lift6to18 (P : RProg 6) : RProg 18 := lift16to18 (lift6to16 P)
private theorem lift6to18_run {P : RProg 6} {s6 s6' : RState 6} {T M : Nat}
    {r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 : Word} (hr : RRun P s6 s6' T M) :
    RRun (lift6to18 P) (st18 (st16 s6 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) r16 r17)
      (st18 (st16 s6' r6 r7 r8 r9 r10 r11 r12 r13 r14 r15) r16 r17)
      T (M + tailLen16 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 + r16.length + r17.length) :=
  (lift16to18_run (lift6to16_run hr)).mono le_rfl (by omega)
private def flipR4FalseToTrue : RProg 6 :=
  .seq (.whilePop ir4 (.pushBit ir2 true) (.pushBit ir2 true)) (.revMove ir2 ir4)
private theorem whilePop_flipR4_run : ∀ (n m : Nat), RRun (.whilePop ir4 (.pushBit ir2 true) (.pushBit ir2 true))
        (setR6 [] [] (List.replicate m true) [] (List.replicate n false) [])
        (setR6 [] [] (List.replicate (n + m) true) [] [] [])
        (2 * n + 1) (n + m)
  | 0, m => by
      simp only [List.replicate_zero, Nat.mul_zero, Nat.zero_add]
      have hw := RRun.whileNil (p0 := .pushBit ir2 true) (p1 := .pushBit ir2 true)
        (setR6_4 [] [] (List.replicate m true) [] [] [])
      rw [rtotalLen_setR6] at hw; simp only [List.length_nil, List.length_replicate] at hw
      exact hw.mono le_rfl (by omega)
  | n + 1, m => by
      have hp := RRun.pushBit ir2 true (setR6 [] [] (List.replicate m true) [] (List.replicate n false) [])
      rw [setR6_2, supd_setR6_2, rtotalLen_setR6] at hp; simp only [List.length_nil, List.length_replicate] at hp
      have ih := whilePop_flipR4_run n (m + 1); rw [show n + (m + 1) = n + 1 + m by omega, List.replicate_succ'] at ih
      have hrep : true :: List.replicate m true = List.replicate m true ++ [true] := by
        rw [← List.replicate_succ, List.replicate_succ']
      rw [hrep] at hp; have hsr : setR6 [] [] (List.replicate m true) [] (List.replicate (n + 1) false) [] ir4 =
          false :: List.replicate n false := by
        rw [setR6_4, List.replicate_succ]
      have hw := RRun.whileCons hsr (by rw [supd_setR6_4]; exact hp) ih
      rw [rtotalLen_setR6] at hw; simp only [List.length_nil, List.length_replicate] at hw
      exact hw.mono (by omega) (max_le (by omega) (max_le (by omega) (by omega)))
private theorem flipR4FalseToTrue_run (n : Nat) :
    RRun flipR4FalseToTrue (setR6 [] [] [] [] (List.replicate n false) [])
      (setR6 [] [] [] [] (List.replicate n true) []) (2 * n + 2) (2 * n) := by
  have h1 := whilePop_flipR4_run n 0; simp only [List.replicate_zero, Nat.add_zero] at h1
  have h2 := RRun.revMove (by decide : ir2 ≠ ir4) (setR6 [] [] (List.replicate n true) [] [] [])
  rw [setR6_2, show setR6 [] [] (List.replicate n true) [] [] [] ir4 = [] from rfl,
    supd_setR6_4, supd_setR6_2, List.reverse_replicate, List.append_nil, rtotalLen_setR6] at h2
  simp only [List.length_nil, List.length_replicate] at h2
  exact (h1.seq h2).mono (by omega) (max_le (by omega) (by omega))
private def evalSigma3LeafSeg1 : RProg 18 := .seq (.copyTo ir18_10 ir18_0) <|
  .seq (.copyTo ir18_13 ir18_1) <| .seq (lift6to18 makePairR) <| .seq (.copyTo ir18_0 ir18_1) (.clear ir18_0)
private def evalSigma3LeafSeg2 : RProg 18 := .seq (.copyTo ir18_7 ir18_0) <|
  .seq (lift6to18 makePairR) <| .seq (.copyTo ir18_0 ir18_1) <|
  .seq (.clear ir18_0) <| .seq (.copyTo ir18_6 ir18_0) (lift6to18 makePairR)
private def evalSigma3LeafSeg3 (ct kt : Nat) : RProg 18 := .seq (.copyTo ir18_0 ir18_16) <|
  .seq (.clear ir18_0) <| .seq (.copyTo ir18_6 ir18_0) <|
  .seq (lift6to18 (computePow2MulR ct kt)) <| .seq (lift6to18 flipR4FalseToTrue) <|
  .seq (.copyTo ir18_16 ir18_0) (.clear ir18_16)
private def evalSigma3LeafSeg4 (p : BinaryMachine.Program) : RProg 18 := .seq (lift6to18 (bmSimProgR p false)) <|
  .seq (.copyTo ir18_0 ir18_17) (.clear ir18_0)
private def evalSigma3LeafR (p : BinaryMachine.Program) (ct kt : Nat) : RProg 18 := .seq evalSigma3LeafSeg1 <|
  .seq evalSigma3LeafSeg2 <| .seq (evalSigma3LeafSeg3 ct kt) (evalSigma3LeafSeg4 p)
private theorem evalSigma3LeafR_run (p : BinaryMachine.Program) (ct kt : Nat) (x w1 rem1 w2 rem2 w3 rem3 : Word) :
    let wPair := pairWord x (pairWord w1 (pairWord w2 w3)); let T := ct * 2 ^ (kt * x.length)
    let L1 := tailLen16 x w1 rem1 [] w2 rem2 [] w3 rem3 []
    let base := st16 (setR6 [] [] [] [] [] []) x w1 rem1 [] w2 rem2 [] w3 rem3 []
    RRun (evalSigma3LeafR p ct kt) (st18 base [] [])
      (st18 base [] [(BinaryMachine.evaluate p wPair T == some true)])
      ((2 * p.length + 10) * (T + 1) + 4 * T + ct + (3 * kt + 20) * x.length + 22 * wPair.length + p.length + 115)
      (4 * wPair.length + 3 * T + ct + p.length + L1 + 25) := by
  intro wPair T L1 base
  let st (s6 : RState 6) (r16 r17 : Word) : RState 18 := st18 (st16 s6 x w1 rem1 [] w2 rem2 [] w3 rem3 []) r16 r17
  have hst_len : ∀ s6 r16 r17,
      rtotalLen (st s6 r16 r17) = rtotalLen s6 + L1 + r16.length + r17.length := fun s6 r16 r17 => by
    dsimp only [st, L1]; rw [rtotalLen_st18, rtotalLen_st16]
  have ha1 := RRun.copyTo (by decide : ir18_10 ≠ ir18_0) (st (setR6 [] [] [] [] [] []) [] [])
  rw [show st (setR6 [] [] [] [] [] []) [] [] ir18_10 = w2 from rfl,
    supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha1
  have ha2 := RRun.copyTo (by decide : ir18_13 ≠ ir18_1) (st (setR6 w2 [] [] [] [] []) [] [])
  rw [show st (setR6 w2 [] [] [] [] []) [] [] ir18_13 = w3 from rfl,
    supd_st18_f16, supd_st16_1, supd_setR6_1, hst_len, rtotalLen_setR6] at ha2
  have ha3 := lift6to18_run (r6 := x) (r7 := w1) (r8 := rem1) (r9 := []) (r10 := w2)
    (r11 := rem2) (r12 := []) (r13 := w3) (r14 := rem3) (r15 := []) (r16 := []) (r17 := [])
    (makePairR_run w2 w3 [] [])
  let p23 := pairWord w2 w3
  have ha4 := RRun.copyTo (by decide : ir18_0 ≠ ir18_1) (st (setR6 p23 [] [] [] [] []) [] [])
  rw [show st (setR6 p23 [] [] [] [] []) [] [] ir18_0 = p23 from rfl,
    supd_st18_f16, supd_st16_1, supd_setR6_1, hst_len, rtotalLen_setR6] at ha4
  have ha5 := RRun.clear ir18_0 (st (setR6 p23 p23 [] [] [] []) [] [])
  rw [supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha5
  have ha6 := RRun.copyTo (by decide : ir18_7 ≠ ir18_0) (st (setR6 [] p23 [] [] [] []) [] [])
  rw [show st (setR6 [] p23 [] [] [] []) [] [] ir18_7 = w1 from rfl,
    supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha6
  have ha7 := lift6to18_run (r6 := x) (r7 := w1) (r8 := rem1) (r9 := []) (r10 := w2)
    (r11 := rem2) (r12 := []) (r13 := w3) (r14 := rem3) (r15 := []) (r16 := []) (r17 := [])
    (makePairR_run w1 p23 [] [])
  let p123 := pairWord w1 p23
  have ha8 := RRun.copyTo (by decide : ir18_0 ≠ ir18_1) (st (setR6 p123 [] [] [] [] []) [] [])
  rw [show st (setR6 p123 [] [] [] [] []) [] [] ir18_0 = p123 from rfl,
    supd_st18_f16, supd_st16_1, supd_setR6_1, hst_len, rtotalLen_setR6] at ha8
  have ha9 := RRun.clear ir18_0 (st (setR6 p123 p123 [] [] [] []) [] [])
  rw [supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha9
  have ha10 := RRun.copyTo (by decide : ir18_6 ≠ ir18_0) (st (setR6 [] p123 [] [] [] []) [] [])
  rw [show st (setR6 [] p123 [] [] [] []) [] [] ir18_6 = x from rfl,
    supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha10
  have ha11 := lift6to18_run (r6 := x) (r7 := w1) (r8 := rem1) (r9 := []) (r10 := w2)
    (r11 := rem2) (r12 := []) (r13 := w3) (r14 := rem3) (r15 := []) (r16 := []) (r17 := [])
    (makePairR_run x p123 [] [])
  have ha12 := RRun.copyTo (by decide : ir18_0 ≠ ir18_16) (st (setR6 wPair [] [] [] [] []) [] [])
  rw [show st (setR6 wPair [] [] [] [] []) [] [] ir18_0 = wPair from rfl,
    supd_st18_16, hst_len, rtotalLen_setR6] at ha12
  have ha13 := RRun.clear ir18_0 (st (setR6 wPair [] [] [] [] []) wPair [])
  rw [supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha13
  have ha14 := RRun.copyTo (by decide : ir18_6 ≠ ir18_0) (st (setR6 [] [] [] [] [] []) wPair [])
  rw [show st (setR6 [] [] [] [] [] []) wPair [] ir18_6 = x from rfl,
    supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha14
  have ha15 := lift6to18_run (r6 := x) (r7 := w1) (r8 := rem1) (r9 := []) (r10 := w2)
    (r11 := rem2) (r12 := []) (r13 := w3) (r14 := rem3) (r15 := []) (r16 := wPair) (r17 := [])
    (computePow2MulR_run ct kt x)
  have ha16 := lift6to18_run (r6 := x) (r7 := w1) (r8 := rem1) (r9 := []) (r10 := w2)
    (r11 := rem2) (r12 := []) (r13 := w3) (r14 := rem3) (r15 := []) (r16 := wPair) (r17 := [])
    (flipR4FalseToTrue_run T)
  have ha17 := RRun.copyTo (by decide : ir18_16 ≠ ir18_0)
    (st (setR6 [] [] [] [] (List.replicate T true) []) wPair [])
  rw [show st (setR6 [] [] [] [] (List.replicate T true) []) wPair [] ir18_16 = wPair from rfl,
    supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha17
  have ha18 := RRun.clear ir18_16 (st (setR6 wPair [] [] [] (List.replicate T true) []) wPair [])
  rw [supd_st18_16, hst_len, rtotalLen_setR6] at ha18
  have ha19 := lift6to18_run (r6 := x) (r7 := w1) (r8 := rem1) (r9 := []) (r10 := w2)
    (r11 := rem2) (r12 := []) (r13 := w3) (r14 := rem3) (r15 := []) (r16 := []) (r17 := [])
    (bmSimProgR_clocked_run p T wPair)
  let ans := (BinaryMachine.evaluate p wPair T == some true)
  have ha20 := RRun.copyTo (by decide : ir18_0 ≠ ir18_17) (st (setR6 [ans] [] [] [] [] []) [] [])
  rw [show st (setR6 [ans] [] [] [] [] []) [] [] ir18_0 = [ans] from rfl,
    supd_st18_17, hst_len, rtotalLen_setR6] at ha20
  have ha21 := RRun.clear ir18_0 (st (setR6 [ans] [] [] [] [] []) [] [ans])
  rw [supd_st18_f16, supd_st16_0, supd_setR6_0, hst_len, rtotalLen_setR6] at ha21
  simp only [List.length_nil, List.length_replicate, List.length_singleton]
    at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10 ha11 ha12 ha13 ha14 ha15 ha16 ha17 ha18 ha19 ha20 ha21
  have hp23_len : p23.length = 2 * w2.length + w3.length + 1 := by dsimp only [p23]; simp [pairWord_length]
  have hp123_len : p123.length = 2 * w1.length + 2 * w2.length + w3.length + 2 := by
    dsimp only [p123]; simp [pairWord_length]; omega
  have hwPair_len : wPair.length = 2 * x.length + 2 * w1.length + 2 * w2.length + w3.length + 3 := by
    dsimp only [wPair]; rw [pairWord_length, hp123_len]; omega
  have hx_wp : x.length ≤ wPair.length := by omega
  have hw1_wp : w1.length ≤ wPair.length := by omega
  have hw2_wp : w2.length ≤ wPair.length := by omega
  have hw3_wp : w3.length ≤ wPair.length := by omega
  have hp23_wp : p23.length ≤ wPair.length := by omega
  have hp123_wp : p123.length ≤ wPair.length := by omega
  let capTot := 4 * wPair.length + 3 * T + ct + p.length + L1 + 25; have hseg1 : RRun evalSigma3LeafSeg1
      (st (setR6 [] [] [] [] [] []) [] [])
      (st (setR6 [] p23 [] [] [] []) [] [])
      (5 * wPair.length + 15) capTot := by
    refine (ha1.seq (ha2.seq (ha3.seq (ha4.seq ha5)))).mono (by omega) ?_
    repeat' apply max_le; all_goals omega
  have hseg2 : RRun evalSigma3LeafSeg2
      (st (setR6 [] p23 [] [] [] []) [] [])
      (st (setR6 wPair [] [] [] [] []) [] [])
      (11 * wPair.length + 25) capTot := by
    refine (ha6.seq (ha7.seq (ha8.seq (ha9.seq (ha10.seq ha11))))).mono (by omega) ?_
    repeat' apply max_le; all_goals omega
  have hseg3 : RRun (evalSigma3LeafSeg3 ct kt)
      (st (setR6 wPair [] [] [] [] []) [] [])
      (st (setR6 wPair [] [] [] (List.replicate T true) []) [] [])
      (2 * wPair.length + 2 * T + ct + (3 * kt + 2) * x.length + 15) capTot := by
    have h3kt : (3 * kt + 2) * x.length = (3 * kt + 1) * x.length + x.length := by ring
    dsimp only [T] at *
    refine (ha12.seq (ha13.seq (ha14.seq (ha15.seq (ha16.seq (ha17.seq ha18)))))).mono (by omega) ?_
    repeat' apply max_le; all_goals omega
  have hseg4 : RRun (evalSigma3LeafSeg4 p)
      (st (setR6 wPair [] [] [] (List.replicate T true) []) [] [])
      (st (setR6 [] [] [] [] [] []) [] [ans])
      ((2 * p.length + 10) * (T + 1) + 3 * wPair.length + p.length + 25) capTot := by
    dsimp only [T] at *
    refine (ha19.seq (ha20.seq ha21)).mono (by omega) ?_
    repeat' apply max_le; all_goals omega
  refine (hseg1.seq (hseg2.seq (hseg3.seq hseg4))).mono ?_
    (max_le le_rfl (max_le le_rfl (max_le le_rfl le_rfl)))
  have hkt_split : (3 * kt + 2) * x.length ≤ (3 * kt + 20) * x.length := Nat.mul_le_mul_right _ (by omega)
  dsimp only [T]; omega
private def computePow2ToRegR (c k : Nat) (rRem : Fin 18) : RProg 18 := .seq (.copyTo ir18_6 ir18_0) <|
  .seq (lift6to18 (computePow2MulR c k)) <| .seq (.copyTo ir18_4 rRem) (.clear ir18_4)
private theorem hOuter_computePow2 (s16 : RState 16)
    (hlow : ∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) :
    offsetOuterLen (m := 6) 0 s16 = rtotalLen s16 := by
  unfold offsetOuterLen rtotalLen totalLen stoList; have h0 := hlow 0; have h1 := hlow 1; have h2 := hlow 2
  have h3 := hlow 3; have h4 := hlow 4; have h5 := hlow 5
  change (List.map (fun j : Fin 16 => if 0 ≤ j.val ∧ j.val < 6 then 0 else (s16 j).length)
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).sum = (List.map (fun j : Fin 16 => (s16 j).length)
      [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]).sum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rw [show (0 : Fin 16) = ⟨(0 : Fin 6).val, by decide⟩ from rfl, h0]
  rw [show (1 : Fin 16) = ⟨(1 : Fin 6).val, by decide⟩ from rfl, h1]
  rw [show (2 : Fin 16) = ⟨(2 : Fin 6).val, by decide⟩ from rfl, h2]
  rw [show (3 : Fin 16) = ⟨(3 : Fin 6).val, by decide⟩ from rfl, h3]
  rw [show (4 : Fin 16) = ⟨(4 : Fin 6).val, by decide⟩ from rfl, h4]
  rw [show (5 : Fin 16) = ⟨(5 : Fin 6).val, by decide⟩ from rfl, h5]; simp
private theorem h16_cp_computePow2 (s16 : RState 16) (x : Word)
    (hlow : ∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) :
    supd s16 ir16_0 x = combineRState (offsetInv 6 16 0) s16 (setR6 x [] [] [] [] []) := by
  have hl1 : s16 1 = [] := hlow 1; have hl2 : s16 2 = [] := hlow 2; have hl3 : s16 3 = [] := hlow 3
  have hl4 : s16 4 = [] := hlow 4; have hl5 : s16 5 = [] := hlow 5; funext i; fin_cases i
  all_goals (try simp [supd, combineRState, offsetInv, setR6, ir16_0, hl1, hl2, hl3, hl4, hl5])
private theorem h16_fin_computePow2 (s16 : RState 16) (B : Nat)
    (hlow : ∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) :
    combineRState (offsetInv 6 16 0) s16 (setR6 [] [] [] [] (List.replicate B false) []) =
      supd s16 ir16_4 (List.replicate B false) := by
  have hl0 : s16 0 = [] := hlow 0; have hl1 : s16 1 = [] := hlow 1; have hl2 : s16 2 = [] := hlow 2
  have hl3 : s16 3 = [] := hlow 3; have hl5 : s16 5 = [] := hlow 5; funext i; fin_cases i
  all_goals (simp [supd, combineRState, offsetInv, setR6, ir16_4, hl0, hl1, hl2, hl3, hl5])
private theorem hsup_eq_computePow2 (s16 : RState 16) (rRem : Fin 16) (hr6 : 6 ≤ rRem.val)
    (hl4 : s16 ir16_4 = []) (B : Nat) :
    supd (supd (supd s16 ir16_4 (List.replicate B false)) rRem (List.replicate B false)) ir16_4 [] =
      supd s16 rRem (List.replicate B false) := by
  have hneq : rRem ≠ ir16_4 := by intro h; rw [h] at hr6; simp [ir16_4] at hr6
  funext i; by_cases h4 : i = ir16_4
  · subst h4; simp [supd, hneq.symm, hl4]
  · by_cases hR : i = rRem <;> simp [supd, h4, hR, hneq]
private theorem computePow2ToRegR_run (c k : Nat) (rRem : Fin 16) (hr6 : 6 ≤ rRem.val) (s16 : RState 16) (x : Word)
    (hlow : ∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = [])
    (hsx : s16 ir16_6 = x) (hsR : s16 rRem = []) :
    RRun (computePow2ToRegR c k (f16to18 rRem)) (st18 s16 [] [])
      (st18 (supd s16 rRem (List.replicate (c * 2 ^ (k * x.length)) false)) [] [])
      (c + (3 * k + 1) * x.length + 5)
      (rtotalLen s16 + x.length + c + 2 * (c * 2 ^ (k * x.length))) := by
  let B := c * 2 ^ (k * x.length)
  have hOuter : offsetOuterLen (m := 6) 0 s16 = rtotalLen s16 := hOuter_computePow2 s16 hlow
  have hl4 : s16 ir16_4 = [] := hlow 4; have hcp := RRun.copyTo (by decide : ir18_6 ≠ ir18_0) (st18 s16 [] [])
  rw [show st18 s16 [] [] ir18_6 = x from hsx, supd_st18_f16, rtotalLen_st18] at hcp
  have h16_cp := h16_cp_computePow2 s16 x hlow; rw [h16_cp] at hcp
  have hcp6_runs := liftRProg_offset_run 0 (by omega : 0 + 6 ≤ 16) s16 (computePow2MulR_run c k x)
  rw [hOuter] at hcp6_runs; have hpow := lift16to18_run (r16 := []) (r17 := []) hcp6_runs
  have h16_fin := h16_fin_computePow2 s16 B hlow; rw [h16_fin] at hpow
  have hcpR := RRun.copyTo (f16to18_ne_low hr6 ir18_4 (by decide)).symm
    (st18 (supd s16 ir16_4 (List.replicate B false)) [] [])
  rw [show st18 (supd s16 ir16_4 (List.replicate B false)) [] [] ir18_4 = List.replicate B false from rfl,
    supd_st18_f16, rtotalLen_st18] at hcpR
  have hs16_tot : rtotalLen (supd s16 ir16_4 (List.replicate B false)) = rtotalLen s16 + B := by
    have hh := rtotalLen_supd s16 ir16_4 (List.replicate B false)
    rw [hl4, List.length_nil, List.length_replicate] at hh; omega
  have hcl := RRun.clear ir18_4
    (st18 (supd (supd s16 ir16_4 (List.replicate B false)) rRem (List.replicate B false)) [] [])
  rw [supd_st18_f16, rtotalLen_st18] at hcl
  have hneq : rRem ≠ ir16_4 := by intro h; rw [h] at hr6; simp [ir16_4] at hr6
  have htot2 : rtotalLen (supd (supd s16 ir16_4 (List.replicate B false)) rRem (List.replicate B false)) =
      rtotalLen s16 + B + B := by
    have hh := rtotalLen_supd (supd s16 ir16_4 (List.replicate B false)) rRem (List.replicate B false)
    rw [show supd s16 ir16_4 (List.replicate B false) rRem = [] by simp [supd, hneq, hsR],
      List.length_nil, List.length_replicate, hs16_tot] at hh; omega
  rw [hsup_eq_computePow2 s16 rRem hr6 hl4 B] at hcl
  simp only [List.length_nil, List.length_replicate, Nat.add_zero] at hcp hpow hcpR hcl
  dsimp only [B] at hs16_tot htot2; rw [hs16_tot] at hcpR; rw [htot2] at hcl
  refine (hcp.seq (hpow.seq (hcpR.seq hcl))).mono ?_ ?_
  · omega
  · apply max_le
    · omega
    · apply max_le
      · omega
      · apply max_le <;> omega
private def quantWhileBodyR (isExists : Bool) (rW rRem rFlag : Fin 16) (bodyR : RProg 18) : RProg 18 :=
  let stepNext := lift16to18 (nextWordR rW rRem rFlag)
  .seq bodyR <| .popBit ir18_17 .nop
      (if isExists then stepNext else .pushBit ir18_17 false)
      (if isExists then .pushBit ir18_17 true else stepNext)
private def quantLoopR (isExists : Bool) (rW rRem rFlag : Fin 16) (boundR bodyR : RProg 18) : RProg 18 :=
  let fW := f16to18 rW; let fRem := f16to18 rRem; let fFlag := f16to18 rFlag
  .seq boundR <| .seq (.pushBit fFlag true) <| .seq (.whilePop fFlag (quantWhileBodyR isExists rW rRem rFlag bodyR)
          (quantWhileBodyR isExists rW rRem rFlag bodyR)) <|
  .seq (.clear fW) <| .seq (.clear fRem) <| .popBit ir18_17 (.pushBit ir18_17 (!isExists))
      (.pushBit ir18_17 false) (.pushBit ir18_17 true)
private theorem quantWhileLoop_early_run (isExists : Bool) (rW rRem rFlag : Fin 16)
    (_hWR : rW ≠ rRem) (hWF : rW ≠ rFlag) (hRF : rRem ≠ rFlag)
    (hF6 : 6 ≤ rFlag.val)
    (bodyR : RProg 18) (P : Word → Bool) (B T_b M_b steps cap : Nat) (sBase : RState 16)
    (w : Word) (s0 : RState 16)
    (hwB : w.length ≤ B) (hsW : s0 rW = w)
    (hsR : s0 rRem = List.replicate (B - w.length) false) (hsF : s0 rFlag = [true])
    (hAg : ∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s0 r = sBase r)
    (hlow : ∀ i : Fin 6, s0 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = [])
    (hPeq : P w = isExists)
    (hT : T_b + 5 ≤ steps) (hM : rtotalLen s0 + M_b + 1 ≤ cap)
    (hbody : ∀ (w' : Word) (s16 : RState 16),
      w'.length ≤ B → s16 rW = w' → s16 rRem = List.replicate (B - w'.length) false → s16 rFlag = [] →
      (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s16 r = sBase r) →
      (∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) →
      RRun bodyR (st18 s16 [] []) (st18 s16 [] [P w']) T_b (rtotalLen s16 + M_b)) :
    let s1 := supd s0 rFlag []
    RRun (.whilePop (f16to18 rFlag) (quantWhileBodyR isExists rW rRem rFlag bodyR)
            (quantWhileBodyR isExists rW rRem rFlag bodyR))
      (st18 s0 [] []) (st18 s1 [] [isExists]) steps cap := by
  let s1 := supd s0 rFlag []
  have hs1_len : rtotalLen s0 = rtotalLen s1 + 1 := by
    dsimp only [s1]
    have h := rtotalLen_supd s0 rFlag []; rw [hsF, List.length_singleton, List.length_nil] at h; omega
  have hb := hbody w s1 hwB (by simp [s1, supd, hWF, hsW])
    (by simp [s1, supd, hRF, hsR]) (by simp [s1, supd])
    (fun r h1 h2 h3 => by simpa [s1, supd, h3] using hAg r h1 h2 h3)
    (fun i => by simp [s1, supd, fin6_ne_of_ge hF6 i, hlow i])
  have hp := RRun.pushBit ir18_17 isExists (st18 s1 [] [])
  rw [st18_17, supd_st18_17, rtotalLen_st18] at hp; simp only [List.length_nil] at hp
  have hpop : RRun (.popBit ir18_17 .nop
      (if isExists then lift16to18 (nextWordR rW rRem rFlag) else .pushBit ir18_17 false)
      (if isExists then .pushBit ir18_17 true else lift16to18 (nextWordR rW rRem rFlag)))
      (st18 s1 [] [P w]) (st18 s1 [] [isExists]) 2 (rtotalLen s1 + 1) := by
    have hp_e : RRun (.pushBit ir18_17 isExists) (supd (st18 s1 [] [isExists]) ir18_17 [])
        (st18 s1 [] [isExists]) 1 (rtotalLen s1 + 1) := by
      rw [supd_st18_17]; exact hp
    rw [hPeq]
    have hmax : max (rtotalLen (st18 s1 [] [isExists])) (rtotalLen s1 + 1) ≤ rtotalLen s1 + 1 := by
      rw [rtotalLen_st18]; simp only [List.length_nil, List.length_singleton]; exact max_le le_rfl le_rfl
    cases hE : isExists
    · subst hE
      refine (RRun.popBitCons (b := false) (bs := []) (pN := .nop)
        (p0 := .pushBit ir18_17 false) (p1 := lift16to18 (nextWordR rW rRem rFlag))
        (by rfl) hp_e).mono le_rfl hmax
    · subst hE
      refine (RRun.popBitCons (b := true) (bs := []) (pN := .nop)
        (p0 := lift16to18 (nextWordR rW rRem rFlag)) (p1 := .pushBit ir18_17 true)
        (by rfl) hp_e).mono le_rfl hmax
  have hnil := RRun.whileNil (r := f16to18 rFlag)
    (p0 := quantWhileBodyR isExists rW rRem rFlag bodyR)
    (p1 := quantWhileBodyR isExists rW rRem rFlag bodyR) (s := st18 s1 [] [isExists])
    (by rw [st18_f16]; simp [s1, supd])
  rw [rtotalLen_st18, List.length_nil, List.length_singleton] at hnil
  have hstep : RRun (quantWhileBodyR isExists rW rRem rFlag bodyR) (st18 s1 [] [])
      (st18 s1 [] [isExists]) (T_b + 2) (max (rtotalLen s1 + M_b) (rtotalLen s1 + 1)) := by
    exact hb.seq hpop
  have hs1F : st18 s0 [] [] (f16to18 rFlag) = [true] := by rw [st18_f16]; exact hsF
  have hbody_if : RRun (if true then quantWhileBodyR isExists rW rRem rFlag bodyR
      else quantWhileBodyR isExists rW rRem rFlag bodyR)
      (supd (st18 s0 [] []) (f16to18 rFlag) []) (st18 s1 [] [isExists])
      (T_b + 2) (max (rtotalLen s1 + M_b) (rtotalLen s1 + 1)) := by
    rw [supd_st18_f16]; simpa using hstep
  have hw := RRun.whileCons hs1F hbody_if hnil; rw [rtotalLen_st18, List.length_nil] at hw
  exact hw.mono (by omega) (max_le (by omega) (max_le (max_le (by omega) (by omega)) (by omega)))
private theorem quantWhileLoop_zero_run (isExists : Bool) (rW rRem rFlag : Fin 16)
    (h0W : ir16_0 ≠ rW) (h0R : ir16_0 ≠ rRem) (h0F : ir16_0 ≠ rFlag)
    (h1W : ir16_1 ≠ rW) (h1R : ir16_1 ≠ rRem) (h1F : ir16_1 ≠ rFlag)
    (hWR : rW ≠ rRem) (hWF : rW ≠ rFlag) (hRF : rRem ≠ rFlag)
    (hF6 : 6 ≤ rFlag.val)
    (bodyR : RProg 18) (P : Word → Bool) (B T_b M_b : Nat) (sBase : RState 16)
    (hbody : ∀ (w : Word) (s16 : RState 16),
      w.length ≤ B → s16 rW = w → s16 rRem = List.replicate (B - w.length) false → s16 rFlag = [] →
      (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s16 r = sBase r) →
      (∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) →
      RRun bodyR (st18 s16 [] []) (st18 s16 [] [P w]) T_b (rtotalLen s16 + M_b))
    (w : Word) (s0 : RState 16)
    (hwB : w.length ≤ B)
    (hk0 : 2 ^ (B + 1) - 2 - wordRankUpTo w = 0)
    (hsW : s0 rW = w) (hsR : s0 rRem = List.replicate (B - w.length) false) (hsF : s0 rFlag = [true])
    (hAg : ∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s0 r = sBase r)
    (hlow : ∀ i : Fin 6, s0 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) :
    ∃ (sEnd : RState 16) (found : Bool),
      (found = true ↔ ∃ u : Word, u.length ≤ B ∧ wordRankUpTo w ≤ wordRankUpTo u ∧ P u = isExists) ∧
      (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → sEnd r = sBase r) ∧
      rtotalLen sEnd ≤ rtotalLen s0 ∧ sEnd rFlag = [] ∧
      RRun (.whilePop (f16to18 rFlag) (quantWhileBodyR isExists rW rRem rFlag bodyR)
              (quantWhileBodyR isExists rW rRem rFlag bodyR))
        (st18 s0 [] []) (st18 sEnd [] (if found then [isExists] else []))
        ((0 + 1) * (T_b + 6 * B + 14) + 1) (rtotalLen s0 + M_b + B + 5) := by
  have hw_max := wordRankUpTo_lt B hwB
  have hrank : wordRankUpTo w + 1 = 2 ^ (B + 1) - 1 := by omega
  have hnw : nextWordOpt B w = none := by
    cases h : nextWordOpt B w with
    | none => rfl
    | some w' => have := (nextWordOpt_spec B hwB).1 w' h; have := wordRankUpTo_lt B this.1; omega
  let s1 := supd s0 rFlag []
  have hs1_len : rtotalLen s0 = rtotalLen s1 + 1 := by
    dsimp only [s1]
    have h := rtotalLen_supd s0 rFlag []; rw [hsF, List.length_singleton, List.length_nil] at h; omega
  have hAg1 : ∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s1 r = sBase r := fun r h1 h2 h3 => by
    simpa [s1, supd, h3] using hAg r h1 h2 h3
  have hlow1 : ∀ i : Fin 6, s1 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = [] := fun i => by
    simp [s1, supd, fin6_ne_of_ge hF6 i, hlow i]
  cases hPw : P w == isExists with
  | true =>
      have hPeq : P w = isExists := eq_of_beq hPw
      refine ⟨s1, true, ⟨fun _ => ⟨w, hwB, le_rfl, hPeq⟩, fun _ => rfl⟩, hAg1, by omega, by simp [s1, supd], ?_⟩
      simpa only [↓reduceIte] using
        quantWhileLoop_early_run isExists rW rRem rFlag hWR hWF hRF hF6 bodyR P B T_b M_b
          ((0 + 1) * (T_b + 6 * B + 14) + 1) (rtotalLen s0 + M_b + B + 5) sBase w s0
          hwB hsW hsR hsF hAg hlow hPeq (by omega) (by omega) hbody
  | false =>
      have hPne : P w ≠ isExists := by simpa [beq_iff_eq] using hPw
      have hno : ¬ ∃ u : Word, u.length ≤ B ∧ wordRankUpTo w ≤ wordRankUpTo u ∧ P u = isExists := by
        rintro ⟨u, huB, hle, hPu⟩
        have hu_max := wordRankUpTo_lt B huB; have heq : u = w := wordRankUpTo_inj (by omega)
        rw [heq] at hPu; exact hPne hPu
      have hb := hbody w s1 hwB (by simp [s1, supd, hWF, hsW])
        (by simp [s1, supd, hRF, hsR]) (by simp [s1, supd]) hAg1 hlow1
      have hnxt := nextWordR_run rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF w B s1 hwB
        (hlow1 0) (hlow1 1)
        (by simp [s1, supd, hWF, hsW]) (by simp [s1, supd, hRF, hsR]) (by simp [s1, supd])
      rw [hnw] at hnxt; have hnxt18 := lift16to18_run (r16 := []) (r17 := []) hnxt
      simp only [List.length_nil, Nat.add_zero] at hnxt18
      have hpop : RRun (.popBit ir18_17 .nop
          (if isExists then lift16to18 (nextWordR rW rRem rFlag) else .pushBit ir18_17 false)
          (if isExists then .pushBit ir18_17 true else lift16to18 (nextWordR rW rRem rFlag)))
          (st18 s1 [] [P w]) (st18 (supd s1 rW (List.replicate w.length false)) [] [])
          (6 * B + 11) (rtotalLen s1 + B + 4) := by
        have hstep : RRun (lift16to18 (nextWordR rW rRem rFlag)) (supd (st18 s1 [] [P w]) ir18_17 [])
            (st18 (supd s1 rW (List.replicate w.length false)) [] []) (6 * B + 10) (rtotalLen s1 + B + 4) := by
          rw [supd_st18_17]; exact hnxt18
        have hPeq' : P w = !isExists := by
          cases hE : isExists <;> cases hPW' : P w <;> simp_all
        rw [hPeq'] at hstep ⊢
        have hmax : max (rtotalLen (st18 s1 [] [!isExists])) (rtotalLen s1 + B + 4) ≤ rtotalLen s1 + B + 4 := by
          rw [rtotalLen_st18]; simp only [List.length_nil, List.length_singleton]; exact max_le (by omega) le_rfl
        cases hE : isExists
        · subst hE
          refine (RRun.popBitCons (b := true) (bs := []) (pN := .nop)
            (p0 := .pushBit ir18_17 false) (p1 := lift16to18 (nextWordR rW rRem rFlag))
            (by rfl) hstep).mono le_rfl hmax
        · subst hE
          refine (RRun.popBitCons (b := false) (bs := []) (pN := .nop)
            (p0 := lift16to18 (nextWordR rW rRem rFlag)) (p1 := .pushBit ir18_17 true)
            (by rfl) hstep).mono le_rfl hmax
      let sEnd := supd s1 rW (List.replicate w.length false)
      have hsEnd_len : rtotalLen sEnd = rtotalLen s1 := by
        have h := rtotalLen_supd s1 rW (List.replicate w.length false)
        rw [show s1 rW = w by simp [s1, supd, hWF, hsW], List.length_replicate] at h; dsimp only [sEnd]; omega
      have hnil := RRun.whileNil (r := f16to18 rFlag)
        (p0 := quantWhileBodyR isExists rW rRem rFlag bodyR)
        (p1 := quantWhileBodyR isExists rW rRem rFlag bodyR) (s := st18 sEnd [] [])
        (by rw [st18_f16]; simp [sEnd, s1, supd, hWF.symm])
      rw [rtotalLen_st18, List.length_nil, hsEnd_len] at hnil
      have hstep : RRun (quantWhileBodyR isExists rW rRem rFlag bodyR) (st18 s1 [] [])
          (st18 sEnd [] []) (T_b + (6 * B + 11)) (max (rtotalLen s1 + M_b) (rtotalLen s1 + B + 4)) :=
        hb.seq hpop
      have hs0F : st18 s0 [] [] (f16to18 rFlag) = [true] := by rw [st18_f16]; exact hsF
      have hbody_if : RRun (if true then quantWhileBodyR isExists rW rRem rFlag bodyR
          else quantWhileBodyR isExists rW rRem rFlag bodyR)
          (supd (st18 s0 [] []) (f16to18 rFlag) []) (st18 sEnd [] [])
          (T_b + (6 * B + 11)) (max (rtotalLen s1 + M_b) (rtotalLen s1 + B + 4)) := by
        rw [supd_st18_f16]; simpa using hstep
      have hw := RRun.whileCons hs0F hbody_if hnil; rw [rtotalLen_st18, List.length_nil] at hw
      refine ⟨sEnd, false, ⟨fun h => Bool.noConfusion h, fun h => absurd h hno⟩,
        fun r hrW hrR hrF => by simp [sEnd, supd, hrW, hAg1 r hrW hrR hrF],
        by omega, by simp [sEnd, s1, supd, hWF.symm], ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]; exact hw.mono (by omega)
        (max_le (by omega) (max_le (max_le (by omega) (by omega)) (by omega)))
private theorem quantWhileLoop_run (isExists : Bool) (rW rRem rFlag : Fin 16)
    (h0W : ir16_0 ≠ rW) (h0R : ir16_0 ≠ rRem) (h0F : ir16_0 ≠ rFlag)
    (h1W : ir16_1 ≠ rW) (h1R : ir16_1 ≠ rRem) (h1F : ir16_1 ≠ rFlag)
    (hWR : rW ≠ rRem) (hWF : rW ≠ rFlag) (hRF : rRem ≠ rFlag)
    (hW6 : 6 ≤ rW.val) (hR6 : 6 ≤ rRem.val) (hF6 : 6 ≤ rFlag.val)
    (bodyR : RProg 18) (P : Word → Bool) (B T_b M_b : Nat) (sBase : RState 16)
    (hbody : ∀ (w : Word) (s16 : RState 16),
      w.length ≤ B → s16 rW = w → s16 rRem = List.replicate (B - w.length) false → s16 rFlag = [] →
      (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s16 r = sBase r) →
      (∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) →
      RRun bodyR (st18 s16 [] []) (st18 s16 [] [P w]) T_b (rtotalLen s16 + M_b)) :
    ∀ (k : Nat) (w : Word) (s0 : RState 16), w.length ≤ B → 2 ^ (B + 1) - 2 - wordRankUpTo w = k →
      s0 rW = w → s0 rRem = List.replicate (B - w.length) false → s0 rFlag = [true] →
      (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s0 r = sBase r) →
      (∀ i : Fin 6, s0 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) → ∃ (sEnd : RState 16) (found : Bool),
        (found = true ↔ ∃ u : Word, u.length ≤ B ∧ wordRankUpTo w ≤ wordRankUpTo u ∧ P u = isExists) ∧
        (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → sEnd r = sBase r) ∧
        rtotalLen sEnd ≤ rtotalLen s0 ∧ sEnd rFlag = [] ∧
        RRun (.whilePop (f16to18 rFlag) (quantWhileBodyR isExists rW rRem rFlag bodyR)
                (quantWhileBodyR isExists rW rRem rFlag bodyR))
          (st18 s0 [] []) (st18 sEnd [] (if found then [isExists] else []))
          ((k + 1) * (T_b + 6 * B + 14) + 1) (rtotalLen s0 + M_b + B + 5)
  | 0, w, s0, hwB, hk0, hsW, hsR, hsF, hAg, hlow =>
      quantWhileLoop_zero_run isExists rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF hF6
        bodyR P B T_b M_b sBase hbody w s0 hwB hk0 hsW hsR hsF hAg hlow
  | k + 1, w, s0, hwB, hkS, hsW, hsR, hsF, hAg, hlow => by
      let s1 := supd s0 rFlag []
      have hs1_len : rtotalLen s0 = rtotalLen s1 + 1 := by
        dsimp only [s1]
        have h := rtotalLen_supd s0 rFlag []; rw [hsF, List.length_singleton, List.length_nil] at h; omega
      have hAg1 : ∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s1 r = sBase r := fun r h1 h2 h3 => by
        simpa [s1, supd, h3] using hAg r h1 h2 h3
      have hlow1 : ∀ i : Fin 6, s1 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = [] := fun i => by
        simp [s1, supd, fin6_ne_of_ge hF6 i, hlow i]
      cases hPw : P w == isExists with
      | true =>
          have hPeq : P w = isExists := eq_of_beq hPw
          refine ⟨s1, true, ⟨fun _ => ⟨w, hwB, le_rfl, hPeq⟩, fun _ => rfl⟩, hAg1, by omega, by simp [s1, supd], ?_⟩
          have hT_early : T_b + 5 ≤ (k + 1 + 1) * (T_b + 6 * B + 14) + 1 := by
            have hk1 : 1 ≤ k + 1 + 1 := by omega
            have h1 : T_b + 6 * B + 14 ≤ (k + 1 + 1) * (T_b + 6 * B + 14) := Nat.le_mul_of_pos_left _ hk1; omega
          simpa only [↓reduceIte] using
            quantWhileLoop_early_run isExists rW rRem rFlag hWR hWF hRF hF6 bodyR P B T_b M_b
              ((k + 1 + 1) * (T_b + 6 * B + 14) + 1) (rtotalLen s0 + M_b + B + 5) sBase w s0
              hwB hsW hsR hsF hAg hlow hPeq hT_early (by omega) hbody
      | false =>
          have hPne : P w ≠ isExists := by simpa [beq_iff_eq] using hPw
          have hnw_ne : nextWordOpt B w ≠ none := fun hn => by
            have h_eq := (nextWordOpt_spec B hwB).2 hn; omega
          cases hnw : nextWordOpt B w with
          | none => exact absurd hnw hnw_ne
          | some w' =>
              obtain ⟨hw'B, hrank'⟩ := (nextWordOpt_spec B hwB).1 w' hnw
              have hb := hbody w s1 hwB (by simp [s1, supd, hWF, hsW])
                (by simp [s1, supd, hRF, hsR]) (by simp [s1, supd]) hAg1 hlow1
              have hnxt := nextWordR_run rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF w B s1 hwB
                (hlow1 0) (hlow1 1)
                (by simp [s1, supd, hWF, hsW]) (by simp [s1, supd, hRF, hsR]) (by simp [s1, supd])
              rw [hnw] at hnxt; have hnxt18 := lift16to18_run (r16 := []) (r17 := []) hnxt
              simp only [List.length_nil, Nat.add_zero] at hnxt18
              let sNext := supd (supd (supd s1 rW w') rRem (List.replicate (B - w'.length) false)) rFlag [true]
              have hsNext_len : rtotalLen sNext = rtotalLen s0 := by
                let t1 := supd s1 rW w'; let t2 := supd t1 rRem (List.replicate (B - w'.length) false)
                have ha := rtotalLen_supd s1 rW w'; rw [show s1 rW = w by simp [s1, supd, hWF, hsW]] at ha
                have htb := rtotalLen_supd t1 rRem (List.replicate (B - w'.length) false)
                rw [show t1 rRem = List.replicate (B - w.length) false by simp [t1, s1, supd, hWR.symm, hRF, hsR],
                  List.length_replicate, List.length_replicate] at htb
                have htc := rtotalLen_supd t2 rFlag [true]
                rw [show t2 rFlag = [] by simp [t2, t1, s1, supd, hRF.symm, hWF.symm],
                  List.length_nil, List.length_singleton] at htc
                dsimp only [sNext, t2, t1] at *; omega
              have hpop : RRun (.popBit ir18_17 .nop
                  (if isExists then lift16to18 (nextWordR rW rRem rFlag) else .pushBit ir18_17 false)
                  (if isExists then .pushBit ir18_17 true else lift16to18 (nextWordR rW rRem rFlag)))
                  (st18 s1 [] [P w]) (st18 sNext [] []) (6 * B + 11) (rtotalLen s1 + B + 4) := by
                have hstep : RRun (lift16to18 (nextWordR rW rRem rFlag)) (supd (st18 s1 [] [P w]) ir18_17 [])
                    (st18 sNext [] []) (6 * B + 10) (rtotalLen s1 + B + 4) := by
                  rw [supd_st18_17]; exact hnxt18
                have hPeq' : P w = !isExists := by
                  cases hE : isExists <;> cases hPW' : P w <;> simp_all
                rw [hPeq'] at hstep ⊢; have hmax : max (rtotalLen (st18 s1 [] [!isExists])) (rtotalLen s1 + B + 4) ≤
                    rtotalLen s1 + B + 4 := by
                  rw [rtotalLen_st18]; simp only [List.length_nil, List.length_singleton]
                  exact max_le (by omega) le_rfl
                cases hE : isExists
                · subst hE
                  refine (RRun.popBitCons (b := true) (bs := []) (pN := .nop)
                    (p0 := .pushBit ir18_17 false) (p1 := lift16to18 (nextWordR rW rRem rFlag))
                    (by rfl) hstep).mono le_rfl hmax
                · subst hE
                  refine (RRun.popBitCons (b := false) (bs := []) (pN := .nop)
                    (p0 := lift16to18 (nextWordR rW rRem rFlag)) (p1 := .pushBit ir18_17 true)
                    (by rfl) hstep).mono le_rfl hmax
              obtain ⟨sEnd, found, hfound, hsEnd_rest, hsEnd_len, hsEnd_F, hih⟩ :=
                quantWhileLoop_run isExists rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF
                  hW6 hR6 hF6 bodyR P B T_b M_b sBase hbody k w' sNext hw'B (by omega)
                  (by simp [sNext, supd, hWF, hWR]) (by simp [sNext, supd, hRF]) (by simp [sNext, supd])
                  (fun r h1 h2 h3 => by simpa [sNext, supd, h1, h2, h3] using hAg1 r h1 h2 h3)
                  (fun i => by simp [sNext, s1, supd, fin6_ne_of_ge hF6 i, fin6_ne_of_ge hR6 i,
                    fin6_ne_of_ge hW6 i, hlow i])
              have hex_iff : (∃ u : Word, u.length ≤ B ∧ wordRankUpTo w ≤ wordRankUpTo u ∧ P u = isExists) ↔
                  (∃ u : Word, u.length ≤ B ∧ wordRankUpTo w' ≤ wordRankUpTo u ∧ P u = isExists) := by
                constructor
                · rintro ⟨u, huB, hle, hPu⟩
                  by_cases huw : wordRankUpTo u = wordRankUpTo w
                  · rw [wordRankUpTo_inj huw] at hPu; exact absurd hPu hPne
                  · exact ⟨u, huB, by omega, hPu⟩
                · rintro ⟨u, huB, hle, hPu⟩; exact ⟨u, huB, by omega, hPu⟩
              have hstep : RRun (quantWhileBodyR isExists rW rRem rFlag bodyR) (st18 s1 [] [])
                  (st18 sNext [] []) (T_b + (6 * B + 11)) (max (rtotalLen s1 + M_b) (rtotalLen s1 + B + 4)) :=
                hb.seq hpop
              have hs0F : st18 s0 [] [] (f16to18 rFlag) = [true] := by rw [st18_f16]; exact hsF
              have hbody_if : RRun (if true then quantWhileBodyR isExists rW rRem rFlag bodyR
                  else quantWhileBodyR isExists rW rRem rFlag bodyR)
                  (supd (st18 s0 [] []) (f16to18 rFlag) []) (st18 sNext [] [])
                  (T_b + (6 * B + 11)) (max (rtotalLen s1 + M_b) (rtotalLen s1 + B + 4)) := by
                rw [supd_st18_f16]; simpa using hstep
              have hw := RRun.whileCons hs0F hbody_if hih; rw [rtotalLen_st18, List.length_nil, hsNext_len] at hw
              have hmul : (T_b + (6 * B + 11)) + ((k + 1) * (T_b + 6 * B + 14) + 1) + 1 ≤
                  (k + 1 + 1) * (T_b + 6 * B + 14) + 1 := by
                have hadd : (k + 1 + 1) * (T_b + 6 * B + 14) =
                    (k + 1) * (T_b + 6 * B + 14) + (T_b + 6 * B + 14) := by ring
                omega
              refine ⟨sEnd, found, hfound.trans hex_iff.symm, hsEnd_rest, by omega, hsEnd_F, ?_⟩; exact hw.mono hmul
                (max_le (by omega) (max_le (max_le (by omega) (by omega)) (by omega)))
private theorem quantLoopR_run (isExists : Bool) (rW rRem rFlag : Fin 16)
    (h0W : ir16_0 ≠ rW) (h0R : ir16_0 ≠ rRem) (h0F : ir16_0 ≠ rFlag)
    (h1W : ir16_1 ≠ rW) (h1R : ir16_1 ≠ rRem) (h1F : ir16_1 ≠ rFlag)
    (hWR : rW ≠ rRem) (hWF : rW ≠ rFlag) (hRF : rRem ≠ rFlag)
    (hW6 : 6 ≤ rW.val) (hR6 : 6 ≤ rRem.val) (hF6 : 6 ≤ rFlag.val)
    (boundR bodyR : RProg 18) (P : Word → Bool) (B : Nat) (outBit : Bool)
    (hout_iff : outBit = true ↔ if isExists then (∃ w : Word, w.length ≤ B ∧ P w = true)
      else (∀ w : Word, w.length ≤ B → P w = true))
    (T_bnd M_bnd T_b M_b : Nat)
    (sInit : RState 16)
    (hsW0 : sInit rW = []) (hsR0 : sInit rRem = []) (hsF0 : sInit rFlag = [])
    (hlow0 : ∀ i : Fin 6, sInit ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = [])
    (hbnd : RRun boundR (st18 sInit [] [])
      (st18 (supd sInit rRem (List.replicate B false)) [] []) T_bnd (rtotalLen sInit + M_bnd))
    (hbody : ∀ (w : Word) (s16 : RState 16),
      w.length ≤ B → s16 rW = w → s16 rRem = List.replicate (B - w.length) false → s16 rFlag = [] →
      (∀ r : Fin 16, r ≠ rW → r ≠ rRem → r ≠ rFlag → s16 r = sInit r) →
      (∀ i : Fin 6, s16 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ = []) →
      RRun bodyR (st18 s16 [] []) (st18 s16 [] [P w]) T_b (rtotalLen s16 + M_b)) :
    RRun (quantLoopR isExists rW rRem rFlag boundR bodyR) (st18 sInit [] [])
      (st18 sInit [] [outBit])
      (T_bnd + 2 ^ (B + 1) * (T_b + 6 * B + 14) + 8)
      (rtotalLen sInit + M_bnd + M_b + 2 * B + 10) := by
  let s1 := supd sInit rRem (List.replicate B false); let s2 := supd s1 rFlag [true]
  have hs1_len : rtotalLen s1 = rtotalLen sInit + B := by
    have h := rtotalLen_supd sInit rRem (List.replicate B false)
    rw [hsR0, List.length_nil, List.length_replicate] at h; omega
  have hs2_len : rtotalLen s2 = rtotalLen sInit + B + 1 := by
    dsimp only [s2]; have h := rtotalLen_supd s1 rFlag [true]
    rw [show s1 rFlag = [] by simp [s1, supd, hRF.symm, hsF0], List.length_nil, List.length_singleton] at h; omega
  have hpush := RRun.pushBit (f16to18 rFlag) true (st18 s1 [] [])
  rw [st18_f16, show s1 rFlag = [] by simp [s1, supd, hRF.symm, hsF0], supd_st18_f16, rtotalLen_st18] at hpush
  simp only [List.length_nil] at hpush; obtain ⟨sEnd, found, hfound, hsEnd_rest, hsEnd_len, hsEnd_F, hloop⟩ :=
    quantWhileLoop_run isExists rW rRem rFlag h0W h0R h0F h1W h1R h1F hWR hWF hRF
      hW6 hR6 hF6 bodyR P B T_b M_b sInit hbody (2 ^ (B + 1) - 2) [] s2 (Nat.zero_le B) rfl
      (by simp [s2, s1, supd, hWF, hWR, hsW0])
      (by simp [s2, s1, supd, hRF])
      (by simp [s2, supd])
      (fun r _ h2 h3 => by simp [s2, s1, supd, h2, h3])
      (fun i => by simp [s2, s1, supd, fin6_ne_of_ge hF6 i, fin6_ne_of_ge hR6 i, hlow0 i])
  have h0rk : ∀ u : Word, wordRankUpTo [] ≤ wordRankUpTo u := fun u => Nat.zero_le _
  simp only [h0rk, true_and] at hfound; let sEndW := supd sEnd rW []; let sEndR := supd sEndW rRem []
  have hsEndR_eq : sEndR = sInit := by
    funext r
    by_cases hrW : r = rW
    · subst hrW; simp [sEndR, sEndW, supd, hWR, hsW0]
    · by_cases hrR : r = rRem
      · subst hrR; simp [sEndR, supd, hsR0]
      · by_cases hrF : r = rFlag
        · subst hrF; simp [sEndR, sEndW, supd, hWF.symm, hRF.symm, hsEnd_F, hsF0]
        · simp [sEndR, sEndW, supd, hrW, hrR, hsEnd_rest r hrW hrR hrF]
  let ans := if found then [isExists] else []
  have hclW := RRun.clear (f16to18 rW) (st18 sEnd [] ans); rw [supd_st18_f16, rtotalLen_st18] at hclW
  have hclR := RRun.clear (f16to18 rRem) (st18 sEndW [] ans)
  dsimp only [sEndR] at hsEndR_eq; rw [supd_st18_f16, rtotalLen_st18, hsEndR_eq] at hclR
  simp only [List.length_nil, Nat.add_zero] at hclW hclR
  have hclW_len : rtotalLen sEndW ≤ rtotalLen sEnd := by
    dsimp only [sEndW]; have := rtotalLen_supd sEnd rW []; rw [List.length_nil] at this; omega
  have hclR_len : rtotalLen sInit ≤ rtotalLen sEndW := by
    dsimp only [sEndR, sEndW] at hsEndR_eq ⊢
    rw [← hsEndR_eq]; have := rtotalLen_supd (supd sEnd rW []) rRem []; rw [List.length_nil] at this; omega
  have hpopFin : RRun (.popBit ir18_17 (.pushBit ir18_17 (!isExists))
      (.pushBit ir18_17 false) (.pushBit ir18_17 true))
      (st18 sInit [] ans) (st18 sInit [] [outBit]) 2 (rtotalLen sInit + 1) := by
    have hp := RRun.pushBit ir18_17 outBit (st18 sInit [] [])
    rw [st18_17, supd_st18_17, rtotalLen_st18] at hp; simp only [List.length_nil] at hp
    cases hfd : found
    · have hans : ans = [] := by simp [ans, hfd]
      have hne : ¬ ∃ u : Word, u.length ≤ B ∧ P u = isExists := by
        intro h; exact Bool.false_ne_true (hfd ▸ hfound.mpr h)
      have hout : outBit = !isExists := by
        cases hE : isExists <;> simp only [hE, ↓reduceIte] at hout_iff hne
        · cases hO : outBit with
          | true => rfl
          | false =>
              exfalso
              have ha : ∀ w, w.length ≤ B → P w = true := fun w hw => by
                cases hp : P w with
                | true => rfl
                | false => exact absurd ⟨w, hw, hp⟩ hne
              have := hout_iff.mpr ha; rw [hO] at this; exact absurd this Bool.false_ne_true
        · cases hO : outBit with
          | false => rfl
          | true => exact absurd (hout_iff.mp hO) hne
      rw [hans, hout]; have hp_nil : RRun (.pushBit ir18_17 (!isExists)) (st18 sInit [] [])
          (st18 sInit [] [!isExists]) 1 (rtotalLen sInit + 1) := hout ▸ hp
      have hmax0 : max (rtotalLen (st18 sInit [] [])) (rtotalLen sInit + 1) ≤ rtotalLen sInit + 1 := by
        rw [rtotalLen_st18]; simp only [List.length_nil]; exact max_le (Nat.le_succ _) le_rfl
      exact (RRun.popBitNil (p0 := .pushBit ir18_17 false) (p1 := .pushBit ir18_17 true)
        (by rfl) hp_nil).mono (by omega) hmax0
    · have hans : ans = [isExists] := by simp [ans, hfd]
      have hex : ∃ u : Word, u.length ≤ B ∧ P u = isExists := hfound.mp hfd
      have hout : outBit = isExists := by
        cases hE : isExists <;> simp only [hE, ↓reduceIte] at hout_iff hex
        · cases hO : outBit with
          | false => rfl
          | true =>
              obtain ⟨u, huB, hPu⟩ := hex
              exact absurd ((hout_iff.mp hO) u huB) (by rw [hPu]; exact Bool.false_ne_true)
        · cases hO : outBit with
          | true => rfl
          | false => exact absurd (hout_iff.mpr hex) (by rw [hO]; exact Bool.false_ne_true)
      rw [hans, hout]; have hp' : RRun (.pushBit ir18_17 isExists) (supd (st18 sInit [] [isExists]) ir18_17 [])
          (st18 sInit [] [isExists]) 1 (rtotalLen sInit + 1) := by
        rw [supd_st18_17]; exact hout ▸ hp
      have hmax1 : max (rtotalLen (st18 sInit [] [isExists])) (rtotalLen sInit + 1) ≤ rtotalLen sInit + 1 := by
        rw [rtotalLen_st18]; simp only [List.length_nil, List.length_singleton]; exact max_le le_rfl le_rfl
      cases hE : isExists
      · subst hE
        refine (RRun.popBitCons (b := false) (bs := []) (pN := .pushBit ir18_17 true)
          (p0 := .pushBit ir18_17 false) (p1 := .pushBit ir18_17 true)
          (by rfl) hp').mono le_rfl hmax1
      · subst hE
        refine (RRun.popBitCons (b := true) (bs := []) (pN := .pushBit ir18_17 false)
          (p0 := .pushBit ir18_17 false) (p1 := .pushBit ir18_17 true)
          (by rfl) hp').mono le_rfl hmax1
  have h1 := Nat.one_le_two_pow (n := B + 1)
  have h2_le : 2 ≤ 2 ^ (B + 1) := by rw [Nat.pow_succ]; exact Nat.mul_le_mul_right 2 Nat.one_le_two_pow
  have hans_len : ans.length ≤ 1 := by dsimp only [ans]; split_ifs <;> simp
  have hpow_le : (2 ^ (B + 1) - 2 + 1) * (T_b + 6 * B + 14) + 1 ≤ 2 ^ (B + 1) * (T_b + 6 * B + 14) + 1 := by
    refine Nat.add_le_add_right (Nat.mul_le_mul_right _ ?_) 1; omega
  refine (hbnd.seq (hpush.seq (hloop.seq (hclW.seq (hclR.seq hpopFin))))).mono (by omega) ?_
  repeat' apply max_le; all_goals omega
private def sigma3ExpDeciderR (p : BinaryMachine.Program) (c1 k1 c2 k2 c3 k3 ct kt : Nat) : RProg 18 :=
  .seq (.copyTo ir18_0 ir18_6) <| .seq (.clear ir18_0) <|
  .seq (quantLoopR true ir16_7 ir16_8 ir16_9 (computePow2ToRegR c1 k1 ir18_8) <|
    quantLoopR false ir16_10 ir16_11 ir16_12 (computePow2ToRegR c2 k2 ir18_11) <|
      quantLoopR true ir16_13 ir16_14 ir16_15 (computePow2ToRegR c3 k3 ir18_14) <| evalSigma3LeafR p ct kt) <|
  .seq (.clear ir18_6) (.revMove ir18_17 ir18_0)

/-- Every uniform `Σ₃^E` language belongs to `EXPSPACE` (`InBM_EXPSPACE`) via brute-force
reusing witness registers over bounded lexicographic search in exponential space. -/
theorem inBM_Sigma3Exp_subset_inBM_EXPSPACE {L : Word → Bool} (h : InBM_Sigma3Exp L) : InBM_EXPSPACE L := by
  obtain ⟨p, c1, k1, c2, k2, c3, k3, ct, kt, hspec⟩ := h; let kM := max k1 (max k2 (max k3 (max kt 1)))
  let cM := (2 * p.length + 10) * (ct + 1) + 80 * (c1 + c2 + c3 + ct) + 10 * p.length + 800; let timeC := 6
  refine bmExpSpaceWitness_of_rprog (n := 17) (sigma3ExpDeciderR p c1 k1 c2 k2 c3 k3 ct kt)
    cM kM 1 timeC fun x => ?_
  rw [initRState17_eq]; let B1 := c1 * 2 ^ (k1 * x.length); let B2 := c2 * 2 ^ (k2 * x.length)
  let B3 := c3 * 2 ^ (k3 * x.length); let T := ct * 2 ^ (kt * x.length); let E := 2 ^ (kM * (x.length + 1) ^ 1)
  have hE1 : 1 ≤ E := Nat.one_le_two_pow
  have hxE : x.length + 1 ≤ E := by
    refine le_trans (nat_le_two_pow_local _) (Nat.pow_le_pow_right (by decide) ?_)
    have hkM1 : 1 ≤ kM := le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    simpa only [Nat.pow_one, Nat.one_mul] using Nat.mul_le_mul_right (x.length + 1) hkM1
  have hB1E : B1 ≤ c1 * E := Nat.mul_le_mul_left c1 (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.le_max_left _ _) (by simp only [Nat.pow_one]; omega)))
  have hB2E : B2 ≤ c2 * E := Nat.mul_le_mul_left c2 (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (by simp only [Nat.pow_one]; omega)))
  have hB3E : B3 ≤ c3 * E := Nat.mul_le_mul_left c3 (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (le_trans (Nat.le_max_left _ _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) (by simp only [Nat.pow_one]; omega)))
  have hTE : T ≤ ct * E := Nat.mul_le_mul_left ct (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _)
      (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) (by simp only [Nat.pow_one]; omega)))
  let sInit0 := st16 (setR6 x [] [] [] [] []) [] [] [] [] [] [] [] [] [] []
  let sInit1 := st16 (setR6 [] [] [] [] [] []) x [] [] [] [] [] [] [] [] []
  have hcp0 := RRun.copyTo (by decide : ir18_0 ≠ ir18_6) (st18 sInit0 [] [])
  rw [show st18 sInit0 [] [] ir18_0 = x from rfl, supd_st18_f16, supd_st16_6, rtotalLen_st18,
    rtotalLen_st16, rtotalLen_setR6, tailLen16] at hcp0
  have hcl0 := RRun.clear ir18_0 (st18 (st16 (setR6 x [] [] [] [] []) x [] [] [] [] [] [] [] [] []) [] [])
  rw [supd_st18_f16, rtotalLen_st18, rtotalLen_st16, rtotalLen_setR6, tailLen16] at hcl0
  have hs0_eq : st18 (supd (st16 (setR6 x [] [] [] [] []) x [] [] [] [] [] [] [] [] []) ir16_0 []) [] [] =
      st18 sInit1 [] [] := by
    funext i; fin_cases i <;> rfl
  rw [hs0_eq] at hcl0; let T_leaf := (2 * p.length + 10) * (T + 1) + 4 * T + ct + (3 * kt + 20) * x.length +
    44 * x.length + 44 * B1 + 44 * B2 + 22 * B3 + p.length + 185
  let M_leaf := 8 * x.length + 12 * B1 + 12 * B2 + 8 * B3 + 3 * T + ct + p.length + 120
  let P1 (w1 : Word) : Bool := @decide (∀ w2 : Word, w2.length ≤ B2 → ∃ w3 : Word, w3.length ≤ B3 ∧
    BinaryMachine.evaluate p (pairWord x (pairWord w1 (pairWord w2 w3))) T = some true)
    (Classical.propDecidable _)
  let T_b2 := c3 + (3 * k3 + 1) * x.length + 5; let T_b1 := c2 + (3 * k2 + 1) * x.length + 5
  let T_b0 := c1 + (3 * k1 + 1) * x.length + 5; let M_b3 := x.length + c3 + 2 * B3; let M_b2 := x.length + c2 + 2 * B2
  let M_b1 := x.length + c1 + 2 * B1; let T_q3 := T_b2 + 2 ^ (B3 + 1) * (T_leaf + 6 * B3 + 14) + 8
  let T_q2 := T_b1 + 2 ^ (B2 + 1) * (T_q3 + 6 * B2 + 14) + 8
  let T_q1 := T_b0 + 2 ^ (B1 + 1) * (T_q2 + 6 * B1 + 14) + 8
  have hP1_iff : ∀ w1 : Word, P1 w1 = true ↔ (∀ w2 : Word, w2.length ≤ B2 → ∃ w3 : Word, w3.length ≤ B3 ∧
        BinaryMachine.evaluate p (pairWord x (pairWord w1 (pairWord w2 w3))) T = some true) :=
    fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
  have hloop := quantLoopR_run true ir16_7 ir16_8 ir16_9
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (computePow2ToRegR c1 k1 ir18_8)
    (quantLoopR false ir16_10 ir16_11 ir16_12 (computePow2ToRegR c2 k2 ir18_11) <|
      quantLoopR true ir16_13 ir16_14 ir16_15 (computePow2ToRegR c3 k3 ir18_14) <| evalSigma3LeafR p ct kt)
    P1 B1 (L x) (by
      have hsp := hspec x; simp only [bmPairWord_eq_pairWord] at hsp; simp only [↓reduceIte, hsp]; constructor
      · rintro ⟨w1, hw1, h2⟩; exact ⟨w1, hw1, (hP1_iff w1).mpr h2⟩
      · rintro ⟨w1, hw1, h2⟩; exact ⟨w1, hw1, (hP1_iff w1).mp h2⟩)
    T_b0 M_b1 T_q2 (M_b2 + M_b3 + M_leaf + 2 * B2 + 2 * B3 + 20) sInit1
    rfl rfl rfl (fun i => by fin_cases i <;> rfl)
    (by
      have hb := computePow2ToRegR_run c1 k1 ir16_8 (by decide) sInit1 x
        (fun i => by fin_cases i <;> rfl) rfl rfl
      exact hb.mono le_rfl (by omega))
    (fun w1 sA hw1B hsAw hsAr hsAf hAgA hlowA => by
      let P2 (w2 : Word) : Bool := @decide (∃ w3 : Word, w3.length ≤ B3 ∧
        BinaryMachine.evaluate p (pairWord x (pairWord w1 (pairWord w2 w3))) T = some true)
        (Classical.propDecidable _)
      have hP2_iff : ∀ w2 : Word, P2 w2 = true ↔ (∃ w3 : Word, w3.length ≤ B3 ∧
            BinaryMachine.evaluate p (pairWord x (pairWord w1 (pairWord w2 w3))) T = some true) :=
        fun _ => @decide_eq_true_iff _ (Classical.propDecidable _)
      refine (quantLoopR_run false ir16_10 ir16_11 ir16_12
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (computePow2ToRegR c2 k2 ir18_11)
        (quantLoopR true ir16_13 ir16_14 ir16_15 (computePow2ToRegR c3 k3 ir18_14) <| evalSigma3LeafR p ct kt)
        P2 B2 (P1 w1) (by
          simp only [Bool.false_eq_true, ↓reduceIte, hP1_iff]; exact ⟨fun h w2 hw2 => (hP2_iff w2).mpr (h w2 hw2),
            fun h w2 hw2 => (hP2_iff w2).mp (h w2 hw2)⟩)
        T_b1 M_b2 T_q3 (M_b3 + M_leaf + 2 * B3 + 10) sA
        (hAgA ir16_10 (by decide) (by decide) (by decide))
        (hAgA ir16_11 (by decide) (by decide) (by decide))
        (hAgA ir16_12 (by decide) (by decide) (by decide)) hlowA
        (by
          have hb := computePow2ToRegR_run c2 k2 ir16_11 (by decide) sA x hlowA
            (hAgA ir16_6 (by decide) (by decide) (by decide))
            (hAgA ir16_11 (by decide) (by decide) (by decide))
          exact hb.mono le_rfl (by omega))
        (fun w2 sB hw2B hsBw hsBr hsBf hAgB hlowB => by
          let P3 (w3 : Word) : Bool :=
            (BinaryMachine.evaluate p (pairWord x (pairWord w1 (pairWord w2 w3))) T == some true)
          refine (quantLoopR_run true ir16_13 ir16_14 ir16_15
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            (computePow2ToRegR c3 k3 ir18_14) (evalSigma3LeafR p ct kt)
            P3 B3 (P2 w2) (by
              simp only [↓reduceIte, hP2_iff, P3, beq_iff_eq])
            T_b2 M_b3 T_leaf M_leaf sB
            ((hAgB ir16_13 (by decide) (by decide) (by decide)).trans
              (hAgA ir16_13 (by decide) (by decide) (by decide)))
            ((hAgB ir16_14 (by decide) (by decide) (by decide)).trans
              (hAgA ir16_14 (by decide) (by decide) (by decide)))
            ((hAgB ir16_15 (by decide) (by decide) (by decide)).trans
              (hAgA ir16_15 (by decide) (by decide) (by decide))) hlowB
            (by
              have hb := computePow2ToRegR_run c3 k3 ir16_14 (by decide) sB x hlowB
                ((hAgB ir16_6 (by decide) (by decide) (by decide)).trans
                  (hAgA ir16_6 (by decide) (by decide) (by decide)))
                ((hAgB ir16_14 (by decide) (by decide) (by decide)).trans
                  (hAgA ir16_14 (by decide) (by decide) (by decide)))
              exact hb.mono le_rfl (by omega))
            (fun w3 sC hw3B hsCw hsCr hsCf hAgC hlowC => by
              have hsC_eq : sC = st16 (setR6 [] [] [] [] [] []) x w1 (List.replicate (B1 - w1.length) false)
                  [] w2 (List.replicate (B2 - w2.length) false) [] w3 (List.replicate (B3 - w3.length) false) [] := by
                have h6 := (hAgC ir16_6 (by decide) (by decide) (by decide)).trans
                  ((hAgB ir16_6 (by decide) (by decide) (by decide)).trans
                    (hAgA ir16_6 (by decide) (by decide) (by decide)))
                have h7 := (hAgC ir16_7 (by decide) (by decide) (by decide)).trans
                  ((hAgB ir16_7 (by decide) (by decide) (by decide)).trans hsAw)
                have h8 := (hAgC ir16_8 (by decide) (by decide) (by decide)).trans
                  ((hAgB ir16_8 (by decide) (by decide) (by decide)).trans hsAr)
                have h9 := (hAgC ir16_9 (by decide) (by decide) (by decide)).trans
                  ((hAgB ir16_9 (by decide) (by decide) (by decide)).trans hsAf)
                have h10 := (hAgC ir16_10 (by decide) (by decide) (by decide)).trans hsBw
                have h11 := (hAgC ir16_11 (by decide) (by decide) (by decide)).trans hsBr
                have h12 := (hAgC ir16_12 (by decide) (by decide) (by decide)).trans hsBf; funext r; fin_cases r <;>
                  first | exact hlowC ⟨_, by decide⟩ | exact h6 | exact h7 | exact h8 | exact h9 |
                    exact h10 | exact h11 | exact h12 | exact hsCw | exact hsCr | exact hsCf
              rw [hsC_eq]; have hleaf := evalSigma3LeafR_run p ct kt x w1 (List.replicate (B1 - w1.length) false)
                w2 (List.replicate (B2 - w2.length) false) w3 (List.replicate (B3 - w3.length) false)
              rw [rtotalLen_st16, rtotalLen_setR6, tailLen16]
              simp only [List.length_nil, List.length_replicate, Nat.zero_add] at hleaf ⊢
              have hwP_len : (pairWord x (pairWord w1 (pairWord w2 w3))).length ≤
                  2 * x.length + 2 * B1 + 2 * B2 + B3 + 3 := by
                simp only [pairWord_length]; omega
              have hB1_add : w1.length + (B1 - w1.length) = B1 := by omega
              have hB2_add : w2.length + (B2 - w2.length) = B2 := by omega
              have hB3_add : w3.length + (B3 - w3.length) = B3 := by omega
              refine hleaf.mono (by dsimp only [T_leaf, T]; omega) ?_
              dsimp only [M_leaf, T, tailLen16]; simp only [List.length_nil, List.length_replicate]
              omega)).mono
            le_rfl (by omega))).mono
        le_rfl (by omega))
  have hcl6 := RRun.clear ir18_6 (st18 sInit1 [] [L x])
  rw [supd_st18_f16, show supd sInit1 ir16_6 [] = st16 (setR6 [] [] [] [] [] []) [] [] [] [] [] [] [] [] [] [] from by
    funext i; fin_cases i <;> rfl, rtotalLen_st18, rtotalLen_st16, rtotalLen_setR6, tailLen16] at hcl6
  let empty16 := st16 (setR6 [] [] [] [] [] []) [] [] [] [] [] [] [] [] [] []
  have hrv := RRun.revMove (by decide : ir18_17 ≠ ir18_0) (st18 empty16 [] [L x])
  rw [st18_17, show st18 empty16 [] [L x] ir18_0 = [] from rfl, List.reverse_singleton,
    List.append_nil, supd_st18_f16, supd_st18_17, rtotalLen_st18, rtotalLen_st16, rtotalLen_setR6, tailLen16] at hrv
  simp only [List.length_nil, List.length_singleton, Nat.add_zero] at hcp0 hcl0 hcl6 hrv
  have hsInit1_len : rtotalLen sInit1 = x.length := by
    dsimp only [sInit1]; rw [rtotalLen_st16, rtotalLen_setR6, tailLen16]; simp
  let S_bnd := cM * 2 ^ (kM * (x.length + 1) ^ 1) + x.length + 1
  have hm_bd : rtotalLen sInit1 + M_b1 + (M_b2 + M_b3 + M_leaf + 2 * B2 + 2 * B3 + 20) + 2 * B1 + 10 ≤
      cM * 2 ^ (kM * (x.length + 1) ^ 1) := by
    rw [hsInit1_len]
    have hx_le : x.length ≤ E := by omega
    dsimp only [M_b1, M_b2, M_b3, M_leaf]
    have hc123 : c1 + c2 + c3 + ct ≤ c1 * E + c2 * E + c3 * E + ct * E := by
      calc c1 + c2 + c3 + ct ≤ (c1 + c2 + c3 + ct) * E := Nat.le_mul_of_pos_right _ hE1
        _ = c1 * E + c2 * E + c3 * E + ct * E := by ring
    have hpE : p.length ≤ p.length * E := Nat.le_mul_of_pos_right _ hE1
    have hcM_eq : cM * E = (2 * p.length + 10) * (ct + 1) * E +
        (80 * (c1 * E) + 80 * (c2 * E) + 80 * (c3 * E) + 80 * (ct * E)) + 10 * (p.length * E) + 800 * E := by
      dsimp only [cM]; ring
    dsimp only [E] at hcM_eq hpE hc123 hx_le hB1E hB2E hB3E hTE; omega
  have hcM_E : (2 * p.length + 10) * (ct + 1) * E ≤ cM * E := Nat.mul_le_mul_right E (by dsimp only [cM]; omega)
  have hB1_S : B1 + 2 ≤ S_bnd := by
    have h80 := Nat.mul_le_mul_right E (by dsimp only [cM]; omega : 80 * c1 ≤ cM)
    rw [Nat.mul_assoc] at h80; dsimp only [S_bnd]; omega
  have hB2_S : B2 + 2 ≤ S_bnd := by
    have h80 := Nat.mul_le_mul_right E (by dsimp only [cM]; omega : 80 * c2 ≤ cM)
    rw [Nat.mul_assoc] at h80; dsimp only [S_bnd]; omega
  have hB3_S : B3 + 2 ≤ S_bnd := by
    have h80 := Nat.mul_le_mul_right E (by dsimp only [cM]; omega : 80 * c3 ≤ cM)
    rw [Nat.mul_assoc] at h80; dsimp only [S_bnd]; omega
  have hTleaf_S : T_leaf + 6 * B3 + 14 ≤ S_bnd := by
    have hp1 : p.length ≤ p.length * E := Nat.le_mul_of_pos_right _ hE1
    have hct1 : ct ≤ ct * E := Nat.le_mul_of_pos_right _ hE1
    have hxkt : kt * x.length ≤ E := by
      have hkt_le : kt ≤ kM := by dsimp only [kM]; omega
      exact le_trans (Nat.mul_le_mul_left kt (Nat.le_succ _))
        (le_trans (Nat.mul_le_mul_right _ hkt_le) (le_trans (nat_le_two_pow_local (kM * (x.length + 1)))
            (Nat.pow_le_pow_right (by decide) (by simp only [Nat.pow_one]; exact le_rfl))))
    have hxE' : (3 * kt + 64) * x.length ≤ 3 * E + 64 * E := by
      have : (3 * kt + 64) * x.length = 3 * (kt * x.length) + 64 * x.length := by ring
      omega
    have hmul1 : (2 * p.length + 10) * (T + 1) ≤ (2 * p.length + 10) * (ct + 1) * E := by
      calc (2 * p.length + 10) * (T + 1)
          ≤ (2 * p.length + 10) * ((ct + 1) * E) := Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
        _ = (2 * p.length + 10) * (ct + 1) * E := by rw [Nat.mul_assoc]
    have hrest_E : 4 * T + ct + (3 * kt + 20) * x.length + 44 * x.length + 44 * B1 + 44 * B2 + 28 * B3 +
        p.length + 199 ≤ 80 * (c1 * E) + 80 * (c2 * E) + 80 * (c3 * E) + 80 * (ct * E) +
          10 * (p.length * E) + 800 * E := by
      have hkt_split2 : (3 * kt + 20) * x.length + 44 * x.length = (3 * kt + 64) * x.length := by ring
      omega
    have hsum_cM : cM * E = (2 * p.length + 10) * (ct + 1) * E +
        (80 * (c1 * E) + 80 * (c2 * E) + 80 * (c3 * E) + 80 * (ct * E) + 10 * (p.length * E) + 800 * E) := by
      dsimp only [cM]; ring
    have hT_E : T_leaf + 6 * B3 + 14 ≤ cM * E := by dsimp only [T_leaf]; omega
    dsimp only [S_bnd]; dsimp only [E] at hT_E; omega
  have hTb_bd : ∀ k_i c_i : Nat, k_i ≤ kM → c_i ≤ c1 + c2 + c3 →
      c_i + (3 * k_i + 1) * x.length + 5 + 6 * (c1 * E + c2 * E + c3 * E) + 25 ≤ S_bnd := by
    intro k_i c_i hki hci; have hk_x : k_i * x.length ≤ E := le_trans (Nat.mul_le_mul_left k_i (Nat.le_succ _))
        (le_trans (Nat.mul_le_mul_right _ hki) (le_trans (nat_le_two_pow_local (kM * (x.length + 1)))
            (Nat.pow_le_pow_right (by decide) (by simp only [Nat.pow_one]; exact le_rfl))))
    have hciE : c_i ≤ c1 * E + c2 * E + c3 * E := by
      calc c_i ≤ c1 + c2 + c3 := hci
        _ ≤ (c1 + c2 + c3) * E := Nat.le_mul_of_pos_right _ hE1
        _ = c1 * E + c2 * E + c3 * E := by ring
    have hx3k : (3 * k_i + 1) * x.length ≤ 4 * E := by
      have : (3 * k_i + 1) * x.length = 3 * (k_i * x.length) + x.length := by ring
      omega
    have hc80 : 80 * (c1 * E) + 80 * (c2 * E) + 80 * (c3 * E) + 800 * E ≤ cM * E := by
      have : 80 * (c1 + c2 + c3) + 800 ≤ cM := by dsimp only [cM]; omega
      calc 80 * (c1 * E) + 80 * (c2 * E) + 80 * (c3 * E) + 800 * E
          = (80 * (c1 + c2 + c3) + 800) * E := by ring
        _ ≤ cM * E := Nat.mul_le_mul_right E this
    have h_E : c_i + (3 * k_i + 1) * x.length + 5 + 6 * (c1 * E + c2 * E + c3 * E) + 25 ≤ cM * E := by omega
    dsimp only [S_bnd, E] at h_E ⊢; omega
  have ht_q3 : T_q3 + 6 * B2 + 14 ≤ 2 ^ (2 * S_bnd) := by
    have h1 := nat_le_two_pow_local (T_leaf + 6 * B3 + 14)
    have h2 : T_leaf + 6 * B3 + 14 ≤ 2 ^ S_bnd := le_trans h1 (Nat.pow_le_pow_right (by decide) hTleaf_S)
    have h3 := Nat.mul_le_mul_left (2 ^ (B3 + 1)) h2; rw [← Nat.pow_add] at h3
    have h4 : T_b2 + 6 * B2 + 22 ≤ S_bnd := by
      have := hTb_bd k3 c3 (by dsimp only [kM]; omega) (by omega); dsimp only [T_b2] at *; omega
    have h5 : T_b2 + 6 * B2 + 22 ≤ 2 ^ (B3 + 1 + S_bnd) := le_trans (le_trans h4 (nat_le_two_pow_local S_bnd))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h6 : T_q3 + 6 * B2 + 14 ≤ 2 * 2 ^ (B3 + 1 + S_bnd) := by dsimp only [T_q3]; omega
    rw [← Nat.pow_succ'] at h6; exact le_trans h6 (Nat.pow_le_pow_right (by decide) (by omega))
  have ht_q2 : T_q2 + 6 * B1 + 14 ≤ 2 ^ (3 * S_bnd) := by
    have h3 := Nat.mul_le_mul_left (2 ^ (B2 + 1)) ht_q3; rw [← Nat.pow_add] at h3
    have h4 : T_b1 + 6 * B1 + 22 ≤ S_bnd := by
      have := hTb_bd k2 c2 (by dsimp only [kM]; omega) (by omega); dsimp only [T_b1] at *; omega
    have h5 : T_b1 + 6 * B1 + 22 ≤ 2 ^ (B2 + 1 + 2 * S_bnd) := le_trans (le_trans h4 (nat_le_two_pow_local S_bnd))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h6 : T_q2 + 6 * B1 + 14 ≤ 2 * 2 ^ (B2 + 1 + 2 * S_bnd) := by dsimp only [T_q2]; omega
    rw [← Nat.pow_succ'] at h6; exact le_trans h6 (Nat.pow_le_pow_right (by decide) (by omega))
  have ht_q1 : T_q1 + 4 ≤ 2 ^ (timeC * S_bnd) := by
    have h3 := Nat.mul_le_mul_left (2 ^ (B1 + 1)) ht_q2; rw [← Nat.pow_add] at h3
    have h4 : T_b0 + 12 ≤ S_bnd := by
      have := hTb_bd k1 c1 (by dsimp only [kM]; omega) (by omega); dsimp only [T_b0] at *; omega
    have h5 : T_b0 + 12 ≤ 2 ^ (B1 + 1 + 3 * S_bnd) := le_trans (le_trans h4 (nat_le_two_pow_local S_bnd))
        (Nat.pow_le_pow_right (by decide) (by omega))
    have h6 : T_q1 + 4 ≤ 2 * 2 ^ (B1 + 1 + 3 * S_bnd) := by dsimp only [T_q1]; omega
    rw [← Nat.pow_succ'] at h6; exact le_trans h6 (Nat.pow_le_pow_right (by decide) (by dsimp only [timeC]; omega))
  let sOut := st18 (st16 (setR6 [L x] [] [] [] [] []) [] [] [] [] [] [] [] [] [] []) [] []
  have hrv' : RRun (.revMove ir18_17 ir18_0) (st18 empty16 [] [L x]) sOut 1 1 := by
    have heq : st18 (supd (supd empty16 ir16_0 [L x]) ir16_0 [L x]) [] [] = sOut := by funext i; fin_cases i <;> rfl
    have heq2 : st18 (supd empty16 ir16_0 [L x]) [] [] = sOut := by funext i; fin_cases i <;> rfl
    simpa [heq2] using hrv
  have hfin_run : RRun (sigma3ExpDeciderR p c1 k1 c2 k2 c3 k3 ct kt) (st18 sInit0 [] []) sOut
      (T_q1 + 4) (cM * 2 ^ (kM * (x.length + 1) ^ 1)) := by
    refine (hcp0.seq (hcl0.seq (hloop.seq (hcl6.seq hrv')))).mono ?_ ?_
    · dsimp only [T_q1]; omega
    · repeat' apply max_le; all_goals omega
  obtain ⟨t_fin, m_fin, ht_fin, hm_fin, hrr_fin⟩ := hfin_run
  exact ⟨t_fin, m_fin, sOut, le_trans ht_fin ht_q1, hm_fin, hrr_fin, rfl⟩

/-- `ConstructiveKarpLipton.diagonalHardLang` belongs to uniform `InBM_EXPSPACE`. -/
theorem diagonalHardLang_inBM_EXPSPACE : InBM_EXPSPACE ConstructiveKarpLipton.diagonalHardLang :=
  inBM_Sigma3Exp_subset_inBM_EXPSPACE diagonalHardLang_inBM_sigma3Exp_near_max.1

/-- `b2NearMaxHardLang` belongs to uniform `InBM_EXPSPACE`. -/
theorem b2NearMaxHardLang_inBM_EXPSPACE : InBM_EXPSPACE b2NearMaxHardLang :=
  inBM_Sigma3Exp_subset_inBM_EXPSPACE b2NearMaxHardLang_inBM_sigma3Exp_near_max.1

/-- **Unconditional `EXPSPACE ⊄ P/poly` (`0` hypotheses):**
`diagonalHardLang` is decidable in uniform exponential space (`InBM_EXPSPACE`) yet has no
polynomial-size Boolean circuits (`¬ InPPoly`). -/
theorem expspace_not_subset_ppoly : ∃ L : Word → Bool, InBM_EXPSPACE L ∧ ¬ InPPoly L :=
  ⟨ConstructiveKarpLipton.diagonalHardLang, diagonalHardLang_inBM_EXPSPACE,
    ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-- **Fixed-polynomial `EXPSPACE ⊄ SIZE(O(n^k))` (`0` hypotheses):** -/
theorem expspace_not_subset_fixed_poly_size (k : Nat) : ∃ L : Word → Bool, InBM_EXPSPACE L ∧ ¬ InFixedPolySize L k :=
  ⟨ConstructiveKarpLipton.diagonalHardLang, diagonalHardLang_inBM_EXPSPACE, fun ⟨c, hc⟩ =>
    ConstructiveKarpLipton.not_hasCircuitOfBitSize_diagonalHardLang c k
      (hc (ConstructiveKarpLipton.polyDomWitness c k))⟩

end ExpSpaceHierarchyAndDiagonalization

/-! ## Section 3: Self-Checkable `PSPACE` Collapse and BFNW Bridges -/

section CheckableCollapseCore
open PNP.UniformEPrMANearMaxVM hiding Word
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxKannan
open PNP.UniformEPrMANearMaxSynth
open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff
  wordsUpTo mem_wordsUpTo_iff wordsUpTo_length_lt evalPure)
private theorem frameWord_append_eq_pairWord (x w : Word) :
    SanthanamMA1LowerBound.frameWord x ++ w = pairWord x w := rfl
private theorem unframeWord_pairWord (x w : Word) :
    SanthanamMA1LowerBound.unframeWord (pairWord x w) = some (x, w) := by
  rw [← frameWord_append_eq_pairWord]; exact SanthanamMA1LowerBound.unframeWord_frameWord x w
private theorem bmPairWord_pairWord_eq (x u s : Word) : pairWord x (pairWord u s) =
      NearMaxCircuitAndLinearBounds.bmPairWord x (NearMaxCircuitAndLinearBounds.bmPairWord u s) := rfl
private def ampStep (a : Val) : Val :=
  let acc := valFst (valSnd a)
  let ctx := valSnd (valSnd a)
  let r0 := valSnd (valSnd ctx)
  let pkg := valAppend (valFrameWord (valFst ctx))
    (valAppend (valFrameWord (valFst (valSnd ctx))) (valTakeBy r0 (valSnd acc)))
  .cons (valAnd (.cons (valFst acc) (valShamirCircuitVerifier pkg))) (valDropBy r0 (valSnd acc))
private theorem vp_ampStep : ValPolyComp ampStep := by
  have hr0 : ValPolyComp (fun a => valSnd (valSnd (valSnd (valSnd a)))) := vp_t4
  have hrRem : ValPolyComp (fun a => valSnd (valFst (valSnd a))) := vp_sndOf vp_p2
  have hpkg := vp_map2 vp_valAppend (vp_comp vp_valFrameWord (vp_fstOf vp_t2))
    (vp_map2 vp_valAppend (vp_comp vp_valFrameWord (vp_fstOf (vp_sndOf vp_t2))) (vp_map2 vp_valTakeBy hr0 hrRem))
  exact valPolyComp_congr (fun _ => rfl)
    (vp_pair (vp_map2 vp_valAnd (vp_fstOf vp_p2) (vp_comp shamirCircuitVerifier_valPolyComp hpkg))
      (vp_map2 vp_valDropBy hr0 hrRem))
private theorem encSize_ampStep_le (h acc ctx : Val) :
    encSize (ampStep (.cons h (.cons acc ctx))) ≤ encSize acc + 4 * (encSize h + encSize ctx) ^ 0 := by
  rw [Nat.pow_zero, Nat.mul_one]
  have hAnd := encSize_valAnd_le (.cons (valFst acc) (valShamirCircuitVerifier (valAppend (valFrameWord (valFst ctx))
      (valAppend (valFrameWord (valFst (valSnd ctx))) (valTakeBy (valSnd (valSnd ctx)) (valSnd acc))))))
  have hDrop := encSize_valDropBy_le (valSnd (valSnd ctx)) (valSnd acc)
  cases acc with
  | nil =>
      dsimp only [ampStep, valFst, valSnd] at hAnd ⊢
      simp only [valSnd] at hDrop; simp only [encSize] at hDrop ⊢; omega
  | cons hd tl =>
      dsimp only [ampStep, valFst, valSnd] at hAnd ⊢
      simp only [valSnd] at hDrop; have hhd := encSize_pos hd; simp only [encSize] at hDrop ⊢; omega
private def ampInner (c k : Nat) (a : Val) : Val :=
  let x := valFst (valFst a); let u := valSnd (valFst a)
  let r := valSnd (valFst (valSnd a))
  let xp := valUnaryPow k (.cons .nil (valReplicateBy x .nil))
  let mwU := valUnaryProd (unaryVal c) xp
  let r0U := valUnaryProd (unaryVal 20) (valUnaryPow 3 (.cons .nil (valReplicateBy x .nil)))
  let kRepU := valUnaryProd (unaryVal (2 * c + 10)) xp
  let okLen := match valDropBy mwU u with | .nil => valTrue | .cons _ _ => .nil
  valFst (valFoldAux ampStep (valReplicateBy kRepU .nil) (.cons okLen r) (.cons x (.cons u r0U)))
private def ampOuter (c k : Nat) (a : Val) : Val := match valUnframeWord (valFst (valFst a)) with
  | .nil => .nil
  | .cons _ p2 => ampInner c k (.cons p2 a)
private def valTVQBFAmpVerifier (c k : Nat) (w : Val) : Val :=
  match valUnframeWord w with | .nil => .nil | .cons _ p1 => ampOuter c k (.cons p1 w)
private theorem vp_ampInner (c k : Nat) : ValPolyComp (ampInner c k) := by
  have hx : ValPolyComp (fun a => valFst (valFst a)) := vp_fstOf vp_fst
  have hu : ValPolyComp (fun a => valSnd (valFst a)) := vp_sndOf vp_fst
  have hr : ValPolyComp (fun a => valSnd (valFst (valSnd a))) := vp_sndOf (vp_fstOf vp_snd)
  have hxP1 := vp_pair (vp_const .nil) (vp_map2 vp_valReplicateBy hx (vp_const .nil))
  have hxp := vp_comp (vp_valUnaryPow k) hxP1; have hmw := vp_map2 vp_valUnaryProd (vp_const (unaryVal c)) hxp
  have hr0 := vp_map2 vp_valUnaryProd (vp_const (unaryVal 20)) (vp_comp (vp_valUnaryPow 3) hxP1)
  have hkRep := vp_map2 vp_valUnaryProd (vp_const (unaryVal (2 * c + 10))) hxp
  have hok := vp_ite (vp_map2 vp_valDropBy hmw hu) (vp_const .nil) (vp_const valTrue)
  exact vp_fstOf (vp_fold_add vp_ampStep 4 0 encSize_ampStep_le
    (vp_map2 vp_valReplicateBy hkRep (vp_const .nil)) (vp_pair hok hr) (vp_pair hx (vp_pair hu hr0)))
private theorem vp_valTVQBFAmpVerifier (c k : Nat) : ValPolyComp (valTVQBFAmpVerifier c k) :=
  vp_opt_bind vp_valUnframeWord
    (vp_opt_bind (vp_comp vp_valUnframeWord (vp_fstOf vp_fst)) (vp_ampInner c k))
private def tvQBFChunkLoop (x u : Word) : Nat → Nat → Bool → Word → Bool
  | 0, _, ok, _ => ok
  | m + 1, r0, ok, rRem =>
      tvQBFChunkLoop x u m r0
        (ok && shamirCircuitVerifier (pairWord x (pairWord u (rRem.take r0)))) (rRem.drop r0)
private def tvQBFAmpSpec (c k : Nat) (z : Word) : Bool := match SanthanamMA1LowerBound.unframeWord z with
  | none => false
  | some (xu, r) =>
      match SanthanamMA1LowerBound.unframeWord xu with
      | none => false
      | some (x, u) =>
          tvQBFChunkLoop x u ((2 * c + 10) * (x.length + 1) ^ k) (20 * (x.length + 1) ^ 3)
            (decide (u.length ≤ c * (x.length + 1) ^ k)) r
private theorem ampStep_val (ok : Bool) (rRem x u : Word) (r0 : Nat) :
    ampStep (.cons .nil (.cons (.cons (boolToVal ok) (wordToVal rRem))
      (.cons (wordToVal x) (.cons (wordToVal u) (unaryVal r0))))) =
      .cons (boolToVal (ok && shamirCircuitVerifier (pairWord x (pairWord u (rRem.take r0)))))
        (wordToVal (rRem.drop r0)) := by
  dsimp only [ampStep, valFst, valSnd]
  rw [valTakeBy_word, valDropBy_word, valSpineLen_unaryVal, valFrameWord_word,
    valFrameWord_word, valAppend_word, valAppend_word, frameWord_append_eq_pairWord,
    frameWord_append_eq_pairWord, valShamirCircuitVerifier_word, valAnd_bool]
private theorem valFold_ampStep_word (x u : Word) : ∀ m r0 ok rRem,
      valFst (valFoldAux ampStep (unaryVal m) (.cons (boolToVal ok) (wordToVal rRem))
        (.cons (wordToVal x) (.cons (wordToVal u) (unaryVal r0)))) = boolToVal (tvQBFChunkLoop x u m r0 ok rRem)
  | 0, _, _, _ => rfl
  | m + 1, r0, ok, rRem => by
      dsimp only [unaryVal, valFoldAux, tvQBFChunkLoop]; rw [ampStep_val]
      exact valFold_ampStep_word x u m r0 _ (rRem.drop r0)
private theorem valTVQBFAmpVerifier_word (c k : Nat) (z : Word) :
    valTVQBFAmpVerifier c k (wordToVal z) = boolToVal (tvQBFAmpSpec c k z) := by
  dsimp only [valTVQBFAmpVerifier, ampOuter, tvQBFAmpSpec]; rw [valUnframeWord_word]
  cases SanthanamMA1LowerBound.unframeWord z with
  | none => rfl
  | some p1 =>
      rcases p1 with ⟨xu, r⟩
      dsimp only [optToVal, valFst, valSnd]; rw [valUnframeWord_word]
      cases SanthanamMA1LowerBound.unframeWord xu with
      | none => rfl
      | some p2 =>
          rcases p2 with ⟨x, u⟩
          dsimp only [optToVal, ampInner, valFst, valSnd]
          have hx : Val.cons .nil (valReplicateBy (wordToVal x) .nil) = unaryVal (x.length + 1) := by
            rw [valReplicateBy_nil, valSpineLen_wordToVal]; rfl
          rw [hx, valUnaryPow_unary, valUnaryPow_unary, valUnaryProd_unary, valUnaryProd_unary,
            valUnaryProd_unary, valReplicateBy_nil, valSpineLen_unaryVal, valDropBy_word, valSpineLen_unaryVal]
          have hok : (match wordToVal (u.drop (c * (x.length + 1) ^ k)) with
              | .nil => valTrue | .cons _ _ => .nil) =
              boolToVal (decide (u.length ≤ c * (x.length + 1) ^ k)) := by
            cases hdrop : u.drop (c * (x.length + 1) ^ k) with
            | nil =>
                have hle : u.length ≤ c * (x.length + 1) ^ k := List.drop_eq_nil_iff.mp hdrop
                simp [decide_eq_true hle, valTrue, boolToVal, wordToVal]
            | cons _ _ =>
                have hgt : ¬ u.length ≤ c * (x.length + 1) ^ k := by
                  intro hle; rw [List.drop_eq_nil_iff.mpr hle] at hdrop; cases hdrop
                simp [decide_eq_false hgt, boolToVal, wordToVal]
          rw [hok]; exact valFold_ampStep_word x u _ _ _ r
private theorem tvQBFChunkLoop_false (x u : Word) (m r0 : Nat) (r : Word) :
    tvQBFChunkLoop x u m r0 false r = false := by
  induction m generalizing r with
  | zero => rfl
  | succ m ih => simp only [tvQBFChunkLoop, Bool.false_and, ih]
private theorem tvQBFChunkLoop_and (x u : Word) (m r0 : Nat) (ok : Bool) (r : Word) :
    tvQBFChunkLoop x u m r0 ok r = (ok && tvQBFChunkLoop x u m r0 true r) := by
  cases ok <;> simp [tvQBFChunkLoop_false]
private theorem tvQBFChunkLoop_complete (x u : Word) (m r0 : Nat)
    (h1 : ∀ s ∈ wordsOfLen r0, shamirCircuitVerifier (pairWord x (pairWord u s)) = true) :
    ∀ r ∈ wordsOfLen (m * r0), tvQBFChunkLoop x u m r0 true r = true := by
  induction m with
  | zero => intro r _; rfl
  | succ m ih =>
      intro r hr; have hlen : r.length = (m + 1) * r0 := (mem_wordsOfLen_iff _ _).mp hr
      have hr0_le : r0 ≤ r.length := by rw [hlen, Nat.succ_mul]; omega
      have htake : r.take r0 ∈ wordsOfLen r0 :=
        (mem_wordsOfLen_iff _ _).mpr (by rw [List.length_take, Nat.min_eq_left hr0_le])
      have hdrop : r.drop r0 ∈ wordsOfLen (m * r0) :=
        (mem_wordsOfLen_iff _ _).mpr (by rw [List.length_drop, hlen, Nat.succ_mul]; omega)
      simp only [tvQBFChunkLoop, Bool.true_and, h1 _ htake, ih _ hdrop]
private theorem tvQBFChunkLoop_filter_le (x u : Word) (m r0 : Nat)
    (h1 : 3 * ((wordsOfLen r0).filter fun s => shamirCircuitVerifier (pairWord x (pairWord u s))).length ≤ 2 ^ r0) :
    ((wordsOfLen (m * r0)).filter fun r => tvQBFChunkLoop x u m r0 true r).length * 3 ^ m ≤ 2 ^ (m * r0) := by
  induction m with
  | zero =>
      simpa [wordsOfLen_length] using
        List.length_filter_le (fun r => tvQBFChunkLoop x u 0 r0 true r) (wordsOfLen (0 * r0))
  | succ m ih =>
      rw [Nat.succ_mul, Nat.add_comm (m * r0) r0]; rw [SanthanamMA1LowerBound.filter_wordsOfLen_add_sum r0 (m * r0)]
      have hrow : ∀ r1 ∈ wordsOfLen r0,
          ((wordsOfLen (m * r0)).filter fun r2 => tvQBFChunkLoop x u (m + 1) r0 true (r1 ++ r2)).length =
            if shamirCircuitVerifier (pairWord x (pairWord u r1)) then
              ((wordsOfLen (m * r0)).filter fun r2 => tvQBFChunkLoop x u m r0 true r2).length
            else 0 := by
        intro r1 hr1; have hr1_len : r1.length = r0 := (mem_wordsOfLen_iff _ _).mp hr1
        have hstep : ∀ r2, tvQBFChunkLoop x u (m + 1) r0 true (r1 ++ r2) =
            (shamirCircuitVerifier (pairWord x (pairWord u r1)) && tvQBFChunkLoop x u m r0 true r2) := by
          intro r2; dsimp only [tvQBFChunkLoop]
          rw [List.take_left' hr1_len, List.drop_left' hr1_len, Bool.true_and, tvQBFChunkLoop_and]
        by_cases hb : shamirCircuitVerifier (pairWord x (pairWord u r1)) = true
        · simp only [hb, ↓reduceIte]; congr 2; funext r2; simp [hstep, hb]
        · have hb' : shamirCircuitVerifier (pairWord x (pairWord u r1)) = false := by
            cases hv : shamirCircuitVerifier (pairWord x (pairWord u r1)) <;> simp_all
          simp only [hb', Bool.false_eq_true, ↓reduceIte, List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro r2 _; simp [hstep, hb']
      have hsum : ∀ (ls : List Word) (M : Nat), (∀ r1 ∈ ls, ((wordsOfLen (m * r0)).filter fun r2 =>
            tvQBFChunkLoop x u (m + 1) r0 true (r1 ++ r2)).length =
            if shamirCircuitVerifier (pairWord x (pairWord u r1)) then M else 0) →
          (ls.map fun r1 => ((wordsOfLen (m * r0)).filter fun r2 =>
            tvQBFChunkLoop x u (m + 1) r0 true (r1 ++ r2)).length).sum =
            (ls.filter fun r1 => shamirCircuitVerifier (pairWord x (pairWord u r1))).length * M := by
        intro ls M hls
        induction ls with
        | nil => simp
        | cons a as iha =>
            simp only [List.map_cons, List.sum_cons, List.filter_cons]
            rw [hls a List.mem_cons_self, iha fun y hy => hls y (List.mem_cons_of_mem a hy)]
            cases shamirCircuitVerifier (pairWord x (pairWord u a)) with
            | false => simp
            | true => simp; ring
      rw [hsum (wordsOfLen r0) _ hrow, Nat.pow_succ, ← Nat.mul_assoc,
        show ((wordsOfLen r0).filter _).length * _ * 3 ^ m * 3 = (((wordsOfLen r0).filter _).length * 3) *
            (((wordsOfLen (m * r0)).filter _).length * 3 ^ m) by ring,
        Nat.pow_add]
      exact Nat.mul_le_mul (by omega) ih
private theorem filter_exists_mem_le_sum {α : Type} (ls : List α) (us : List Word) (P : Word → α → Bool) :
    (ls.filter fun r => decide (∃ u ∈ us, P u r = true)).length ≤
      (us.map fun u => (ls.filter fun r => P u r).length).sum := by
  induction us with
  | nil => simp
  | cons u us ih =>
      have hsplit : ∀ ls' : List α, (ls'.filter fun r => P u r || decide (∃ v ∈ us, P v r = true)).length ≤
            (ls'.filter fun r => P u r).length + (ls'.filter fun r => decide (∃ v ∈ us, P v r = true)).length := by
        intro ls'; induction ls' with
        | nil => simp
        | cons r rs ihr =>
            simp only [List.filter_cons]
            cases P u r <;> cases decide (∃ v ∈ us, P v r = true) <;>
              simp [List.length_cons] <;> omega
      have heq : (ls.filter fun r => decide (∃ v ∈ u :: us, P v r = true)) =
          (ls.filter fun r => P u r || decide (∃ v ∈ us, P v r = true)) := by
        congr 1; funext r; simp
      rw [heq, List.map_cons, List.sum_cons]; exact le_trans (hsplit ls) (Nat.add_le_add_left ih _)
private theorem filter_length_le_of_imp {α : Type} (ls : List α) (p q : α → Bool)
    (h : ∀ a ∈ ls, p a = true → q a = true) : (ls.filter p).length ≤ (ls.filter q).length := by
  induction ls with
  | nil => simp
  | cons a as ih =>
      have hih := ih fun y hy => h y (List.mem_cons_of_mem a hy)
      by_cases hp : p a = true
      · have hq := h a List.mem_cons_self hp
        simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]; omega
      · have hp' : p a = false := Bool.eq_false_iff.mpr hp
        simp only [List.filter_cons, hp', Bool.false_eq_true, ↓reduceIte]
        cases hq : q a <;> simp [List.length_cons] <;> omega
private theorem list_map_sum_mul_le {α : Type} (xs : List α) (f : α → Nat) (K B : Nat)
    (h : ∀ a ∈ xs, f a * K ≤ B) : (xs.map f).sum * K ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.succ_mul]
      rw [Nat.add_comm (as.length * B) B]
      exact Nat.add_le_add (h a List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem a hy))

/-- **Unconditional Self-Checkable `PSPACE` Collapse (`tvQBF_inBM_MA_of_inPPoly`):**
If `tvQBF` has polynomial-size Boolean circuits (`InPPoly`), then `tvQBF` admits an
exponentially soundness-amplified uniform physical `MAProofSystem` with polynomial Merlin proofs
(`InBM_MA`). -/
theorem tvQBF_inBM_MA_of_inPPoly (hP : InPPoly SanthanamMA1LowerBound.tvQBF) :
    InBM_MA SanthanamMA1LowerBound.tvQBF := by
  obtain ⟨c, k, hC⟩ := hP
  obtain ⟨prog, cp, kp, hprog⟩ := valPolyComp_to_bm (vp_valTVQBFAmpVerifier c k) (valTVQBFAmpVerifier_word c k)
  let cr := (2 * c + 10) * 20; let kr := k + 3
  have hwitness : ∀ x : Word, SanthanamMA1LowerBound.tvQBF x = true → ∃ π : Word, π.length ≤ c * (x.length + 1) ^ k ∧
      2 * 2 ^ (cr * (x.length + 1) ^ kr) ≤ 3 * ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
        decide (BinaryMachine.evaluate prog
          (PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x π) r)
          (cp * ((PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x π)
            r).length + 1) ^ kp) = some true)).length := by
    intro x hx; obtain ⟨C, hsz, hwf, hvc, hev⟩ := hC x.length; refine ⟨OracleCircuit.encode C, hsz, ?_⟩
    have hall : ∀ r ∈ wordsOfLen (cr * (x.length + 1) ^ kr),
        tvQBFAmpSpec c k (pairWord (pairWord x (OracleCircuit.encode C)) r) = true := by
      intro r hr; dsimp only [tvQBFAmpSpec]; rw [unframeWord_pairWord]; dsimp only
      rw [unframeWord_pairWord]; dsimp only; rw [decide_eq_true hsz]
      refine tvQBFChunkLoop_complete x (OracleCircuit.encode C)
        ((2 * c + 10) * (x.length + 1) ^ k) (20 * (x.length + 1) ^ 3) ?_ r ?_
      · intro s hs
        rw [bmPairWord_pairWord_eq, shamirCircuitVerifier_bmPair, OracleCircuit.parse_encode C hwf]
        dsimp only; rw [hev x rfl, hx, Bool.true_and]
        exact (SanthanamMA1LowerBound.tvQBF_instanceCheckable x).1 hx C hwf hvc hev s hs
      · have hmul : cr * (x.length + 1) ^ kr = ((2 * c + 10) * (x.length + 1) ^ k) * (20 * (x.length + 1) ^ 3) := by
          dsimp only [cr, kr]; rw [Nat.pow_add]; ring
        simpa only [hmul] using hr
    have hfilt : ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r => decide (BinaryMachine.evaluate prog
            (PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x
              (OracleCircuit.encode C)) r)
            (cp * ((PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x
              (OracleCircuit.encode C)) r).length + 1) ^ kp) = some true)).length =
          2 ^ (cr * (x.length + 1) ^ kr) := by
      have hf : ((wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r => decide (BinaryMachine.evaluate prog
            (PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x
              (OracleCircuit.encode C)) r)
            (cp * ((PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x
              (OracleCircuit.encode C)) r).length + 1) ^ kp) = some true)) =
          wordsOfLen (cr * (x.length + 1) ^ kr) := by
        refine List.filter_eq_self.mpr fun r hr => ?_
        rw [← pairWord_eq_heytingPair, ← pairWord_eq_heytingPair, hprog]
        simp only [Option.some.injEq, decide_eq_true_eq]; exact hall r hr
      rw [hf, wordsOfLen_length]
    rw [hfilt]; omega
  refine ⟨⟨prog, cp, kp, cr, kr, fun z => ⟨tvQBFAmpSpec c k z, hprog z⟩, ?_, ?_⟩, c, k, ?_⟩
  · intro x hx; obtain ⟨π, _, hacc⟩ := hwitness x hx; exact ⟨π, hacc⟩
  · intro x hx
    let rLen := cr * (x.length + 1) ^ kr; let mw := c * (x.length + 1) ^ k
    let kRep := (2 * c + 10) * (x.length + 1) ^ k; let r0 := 20 * (x.length + 1) ^ 3
    have hrLen_eq : rLen = kRep * r0 := by dsimp only [rLen, cr, kr, kRep, r0]; rw [Nat.pow_add]; ring
    have h1 : ∀ u : Word,
        3 * ((wordsOfLen r0).filter fun s => shamirCircuitVerifier (pairWord x (pairWord u s))).length ≤ 2 ^ r0 := by
      intro u
      cases hu : OracleCircuit.parse u with
      | none =>
          have hfn : ((wordsOfLen r0).filter fun s => shamirCircuitVerifier (pairWord x (pairWord u s))) = [] :=
            List.filter_eq_nil_iff.mpr fun s _ => by
              rw [bmPairWord_pairWord_eq, shamirCircuitVerifier_bmPair, hu]; exact Bool.false_ne_true
          rw [hfn]; simp
      | some C =>
          have hle := filter_length_le_of_imp (wordsOfLen r0)
            (fun s => shamirCircuitVerifier (pairWord x (pairWord u s)))
            (SanthanamMA1LowerBound.shamirSelfCheck x C) fun s _ hs => by
              rw [bmPairWord_pairWord_eq, shamirCircuitVerifier_bmPair, hu, Bool.and_eq_true] at hs; exact hs.2
          exact le_trans (Nat.mul_le_mul_left 3 hle)
            ((SanthanamMA1LowerBound.tvQBF_instanceCheckable x).2 hx C)
    have hsum_bd : ((wordsUpTo mw).map fun u =>
          ((wordsOfLen rLen).filter fun r => tvQBFChunkLoop x u kRep r0 true r).length).sum * 3 ^ kRep ≤
        (wordsUpTo mw).length * 2 ^ rLen :=
      list_map_sum_mul_le (wordsUpTo mw) _ _ _ fun u _ =>
        hrLen_eq ▸ tvQBFChunkLoop_filter_le x u kRep r0 (h1 u)
    have hmw_le : mw + 2 ≤ kRep := by
      let P := (x.length + 1) ^ k
      have hx1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _); change c * P + 2 ≤ (2 * c + 10) * P
      have hmul : (2 * c + 10) * P = 2 * (c * P) + 10 * P := by ring
      rw [hmul]; omega
    have h3pow : 3 * (wordsUpTo mw).length ≤ 3 ^ kRep := by
      calc 3 * (wordsUpTo mw).length
          ≤ 3 * 2 ^ (mw + 1) := Nat.mul_le_mul_left 3 (wordsUpTo_length_lt mw).le
        _ ≤ 3 * 3 ^ (mw + 1) := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by decide) _)
        _ = 3 ^ (mw + 2) := by rw [← Nat.pow_succ']
        _ ≤ 3 ^ kRep := Nat.pow_le_pow_right (by decide) hmw_le
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.pow_pos (n := kRep) (by decide : 0 < 3))
    have hle_sum : ((wordsOfLen rLen).filter fun r => @decide (∃ u : Word, BinaryMachine.evaluate prog
          (PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x u) r)
          (cp * ((PNP.HeytingRefutationLattice.pairWord (PNP.HeytingRefutationLattice.pairWord x u)
            r).length + 1) ^ kp) = some true) (Classical.propDecidable _)).length ≤
        ((wordsUpTo mw).map fun u =>
          ((wordsOfLen rLen).filter fun r => tvQBFChunkLoop x u kRep r0 true r).length).sum := by
      refine le_trans (filter_length_le_of_imp _ _ _ fun r _ hr => ?_)
        (filter_exists_mem_le_sum (wordsOfLen rLen) (wordsUpTo mw) (fun u r => tvQBFChunkLoop x u kRep r0 true r))
      obtain ⟨u, hu⟩ := @of_decide_eq_true _ (Classical.propDecidable _) hr
      rw [← pairWord_eq_heytingPair, ← pairWord_eq_heytingPair, hprog, Option.some.injEq] at hu
      dsimp only [tvQBFAmpSpec] at hu; rw [unframeWord_pairWord] at hu; dsimp only at hu
      rw [unframeWord_pairWord] at hu; dsimp only at hu
      have hu_len : u.length ≤ mw := by
        by_contra hgt
        have hfd : decide (u.length ≤ mw) = false := decide_eq_false hgt
        change tvQBFChunkLoop x u kRep r0 (decide (u.length ≤ mw)) r = true at hu
        rw [hfd, tvQBFChunkLoop_false] at hu; cases hu
      change tvQBFChunkLoop x u kRep r0 (decide (u.length ≤ mw)) r = true at hu
      rw [decide_eq_true hu_len] at hu; exact decide_eq_true ⟨u, (mem_wordsUpTo_iff mw u).mpr hu_len, hu⟩
    calc 3 * ((wordsOfLen rLen).filter _).length * 3 ^ kRep
        ≤ 3 * (((wordsUpTo mw).map fun u =>
            ((wordsOfLen rLen).filter fun r => tvQBFChunkLoop x u kRep r0 true r).length).sum * 3 ^ kRep) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _ hle_sum)
      _ ≤ 3 * ((wordsUpTo mw).length * 2 ^ rLen) := Nat.mul_le_mul_left 3 hsum_bd
      _ = 3 * (wordsUpTo mw).length * 2 ^ rLen := by rw [← Nat.mul_assoc]
      _ ≤ 3 ^ kRep * 2 ^ rLen := Nat.mul_le_mul_right _ h3pow
      _ = 2 ^ rLen * 3 ^ kRep := Nat.mul_comm _ _
  · intro x hx
    obtain ⟨π, hsz, hacc⟩ := hwitness x hx; refine ⟨π, hsz, le_trans hacc (Nat.mul_le_mul_left 3 ?_)⟩
    refine filter_length_le_of_imp _ _ _ fun r _ hr => ?_
    simpa only [decide_eq_true_eq, PNP.MerlinArthurProofSystems.MAProofSystem.accepts, beq_iff_eq] using hr

/-- BFNW publishable-proofs collapse bridge: `InPPoly tvQBF` places `tvQBF` in `InPolyMA`. -/
theorem tvQBF_inPolyMA_of_inPPoly (hP : InPPoly SanthanamMA1LowerBound.tvQBF) :
    SanthanamMA1LowerBound.InPolyMA SanthanamMA1LowerBound.tvQBF :=
  PublishableProofsBFNWAtlas.inPPoly_tvQBF_implies_inPolyMA hP

/-- General BFNW instance-checker bridge (`PNP.BFNWPublishableProofsCollapse`). -/
theorem instanceChecker_inCircuitMA_of_hasB2Size {L : Word → Bool}
    (IC : BFNWPublishableProofsCollapse.InstanceChecker L)
    {S : Nat → Nat} {n₀ : Nat}
    (hS : ∀ m : Nat, n₀ ≤ m → NearMaxCircuitAndLinearBounds.HasB2Size L m (S m)) :
    ∃ M : BFNWPublishableProofsCollapse.CircuitMA L, M.coins = IC.coins ∧
      M.proofSize = (fun n => ∑ m ∈ Finset.range (IC.queryLen n + 1), S m) := by
  obtain ⟨M, h1, h2, _⟩ := BFNWPublishableProofsCollapse.instanceChecker_and_ppoly_implies_ma IC hS; exact ⟨M, h1, h2⟩

end CheckableCollapseCore

/-! ## Section 4: Polynomial-Time Word Transformer Compiler (`evalWordR`) -/

section EvalWordR
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir hiding valTrue
open PNP.UniformEPrMANearMaxSynth
private theorem encSize_le_encEnvLen : ∀ {env : List Val} {idx : Nat} {v : Val}, env[idx]? = some v → encSize v ≤
  encEnvLen env
  | [], _, _, h => by simp at h
  | a :: _, 0, v, h => by simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp [encEnvLen]
  | _ :: as, idx + 1, v, h => by
    simp only [List.getElem?_cons_succ] at h; exact le_trans (encSize_le_encEnvLen h) (by simp [encEnvLen])
private theorem encSize_le_of_evalExpr {fns : List Expr} {env : List Val} {e : Expr} {v : Val} {B : Nat}
    (h : EvalExpr fns env e v B) : encSize v ≤ B := by
  induction h with
  | var hget => exact le_trans (encSize_le_encEnvLen hget) (by omega)
  | nil => simp [encSize]
  | @cons _ _ _ _ _ hi hj =>
    have ha := encSize_le_encEnvLen hi; have hb := encSize_le_encEnvLen hj; simp only [encSize]; omega
  | letIn _ _ _ => omega
  | matchNil _ _ => omega
  | matchCons _ _ => omega
  | call _ _ _ => omega
  | mono hle _ ih => exact le_trans ih hle

/-- Every word-to-word function computable by a `ValPolyComp` value transformer has polynomial output length. -/
theorem valPolyComp_word_len_le {gVal : Val → Val} {g : Word → Word}
    (hg : ValPolyComp gVal) (hgw : ∀ w : Word, gVal (wordToVal w) = wordToVal (g w)) :
    ∃ C K : Nat, 1 ≤ C ∧ 1 ≤ K ∧ ∀ w : Word, (g w).length ≤ C * (w.length + 1) ^ K := by
  rcases hg with ⟨fns, body, c, k, hc, _, hev⟩
  refine ⟨c * 4 ^ k, max 1 k, Nat.mul_pos hc (Nat.pow_pos (by decide)), le_max_left _ _, fun w => ?_⟩
  have h1 := valSpineLen_le_encSize (gVal (wordToVal w)); rw [hgw w, valSpineLen_wordToVal] at h1
  have h2 := encSize_le_of_evalExpr (hev (wordToVal w)); rw [hgw w] at h2; have h3 := encSize_wordToVal w
  calc (g w).length ≤ encSize (wordToVal (g w)) := h1
    _ ≤ c * (encSize (wordToVal w)) ^ k := h2
    _ ≤ c * (4 * (w.length + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
    _ = c * 4 ^ k * (w.length + 1) ^ k := by rw [Nat.mul_pow, ← Nat.mul_assoc]
    _ ≤ c * 4 ^ k * (w.length + 1) ^ max 1 k :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))
private theorem parseUnary_sat_eq_oracle : ∀ xs : Word, SATCertificate.parseUnary xs = OracleCircuit.parseUnary xs
  | [] => rfl
  | false :: _ => rfl
  | true :: xs => by simp only [SATCertificate.parseUnary, OracleCircuit.parseUnary, parseUnary_sat_eq_oracle xs]

/-- Equality of `SanthanamMA1LowerBound.unframeWord` and `unpairWord`. -/
theorem unframeWord_eq_unpairWord (z : Word) : SanthanamMA1LowerBound.unframeWord z = unpairWord z := by
  simp only [SanthanamMA1LowerBound.unframeWord, unpairWord, parseUnary_sat_eq_oracle]
  cases OracleCircuit.parseUnary z <;> rfl
private def valIsCons : Val → Val | .nil => .nil | .cons _ _ => .cons .nil .nil
private theorem vp_valIsCons : ValPolyComp valIsCons := vp_ite vp_id (vp_const (.cons .nil .nil)) (vp_const .nil)
private def valWordHasBit (gVal : Val → Val) (z : Val) : Val :=
  match valUnframeWord z with | .nil => .nil | .cons _ p => valIsCons (valDropBy (valSnd p) (gVal (valFst p)))
private def wordHasBitPred (g : Word → Word) (z : Word) : Bool :=
  match unpairWord z with | none => false | some (w, u) => decide (u.length < (g w).length)
private theorem valWordHasBit_word {gVal : Val → Val} {g : Word → Word}
    (hgw : ∀ w : Word, gVal (wordToVal w) = wordToVal (g w)) (z : Word) :
    valWordHasBit gVal (wordToVal z) = boolToVal (wordHasBitPred g z) := by
  dsimp only [valWordHasBit, wordHasBitPred]; rw [valUnframeWord_word, unframeWord_eq_unpairWord]
  cases unpairWord z with
  | none => rfl
  | some p =>
    rcases p with ⟨w, u⟩; simp only [optToVal, valFst, valSnd, hgw w, valDropBy_word, valSpineLen_wordToVal]
    cases h : (g w).drop u.length with
    | nil =>
      have hle : (g w).length ≤ u.length := by simpa [List.drop_eq_nil_iff] using h
      simp [valIsCons, boolToVal, show ¬ u.length < (g w).length by omega, wordToVal]
    | cons _ _ =>
      have hne : (g w).drop u.length ≠ [] := by rw [h]; simp
      have hlt : u.length < (g w).length := by by_contra hge; exact hne (List.drop_eq_nil_iff.mpr (by omega))
      simp [valIsCons, boolToVal, hlt, wordToVal]
private theorem vp_valWordHasBit {gVal : Val → Val} (hg : ValPolyComp gVal) : ValPolyComp (valWordHasBit gVal) :=
  valPolyComp_match vp_valUnframeWord (vp_const .nil)
    (vp_comp vp_valIsCons (vp_map2 vp_valDropBy (vp_sndOf vp_p2) (vp_comp hg (vp_fstOf vp_p2))))
private def valWordGetBit (gVal : Val → Val) (z : Val) : Val :=
  match valUnframeWord z with | .nil => .nil | .cons _ p => valNot (valNot (valFst (valDropBy (valSnd p) (gVal
    (valFst p)))))
private def wordGetBitPred (g : Word → Word) (z : Word) : Bool :=
  match unpairWord z with | none => false | some (w, u) => (g w).getD u.length false
private theorem valWordGetBit_word {gVal : Val → Val} {g : Word → Word}
    (hgw : ∀ w : Word, gVal (wordToVal w) = wordToVal (g w)) (z : Word) :
    valWordGetBit gVal (wordToVal z) = boolToVal (wordGetBitPred g z) := by
  dsimp only [valWordGetBit, wordGetBitPred]; rw [valUnframeWord_word, unframeWord_eq_unpairWord]
  cases unpairWord z with
  | none => rfl
  | some p =>
    rcases p with ⟨w, u⟩; simp only [optToVal, valFst, valSnd, hgw w, valDropBy_word, valSpineLen_wordToVal]
    rw [List.getD_eq_getElem?_getD, ← List.head?_drop]
    cases (g w).drop u.length with | nil => rfl | cons b _ => cases b <;> rfl
private theorem vp_valWordGetBit {gVal : Val → Val} (hg : ValPolyComp gVal) : ValPolyComp (valWordGetBit gVal) :=
  valPolyComp_match vp_valUnframeWord (vp_const .nil)
    (vp_comp vp_valNot (vp_comp vp_valNot (vp_fstOf (vp_map2 vp_valDropBy (vp_sndOf vp_p2) (vp_comp hg (vp_fstOf
      vp_p2))))))
private def ir10_0 : Fin 10 := 0
private def ir10_1 : Fin 10 := 1
private def ir10_6 : Fin 10 := 6
private def ir10_7 : Fin 10 := 7
private def ir10_8 : Fin 10 := 8
private def ir10_9 : Fin 10 := 9

/-- Construct a 10-register `RState 10` from explicit words. -/
def setR10 (a b c d e f g h k l : Word) : RState 10 := fun i => match i.val with
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | 6 => g | 7 => h | 8 => k | _ => l
private theorem setR10_0 (a b c d e f g h k l : Word) : setR10 a b c d e f g h k l ir10_0 = a := rfl
private theorem setR10_6 (a b c d e f g h k l : Word) : setR10 a b c d e f g h k l ir10_6 = g := rfl
private theorem setR10_7 (a b c d e f g h k l : Word) : setR10 a b c d e f g h k l ir10_7 = h := rfl
private theorem setR10_8 (a b c d e f g h k l : Word) : setR10 a b c d e f g h k l ir10_8 = k := rfl
private theorem setR10_9 (a b c d e f g h k l : Word) : setR10 a b c d e f g h k l ir10_9 = l := rfl
private theorem supd_setR10_0 (a b c d e f g h k l x : Word) : supd (setR10 a b c d e f g h k l) ir10_0 x =
  setR10 x b c d e f g h k l := by funext i; fin_cases i <;> rfl
private theorem supd_setR10_1 (a b c d e f g h k l x : Word) : supd (setR10 a b c d e f g h k l) ir10_1 x =
  setR10 a x c d e f g h k l := by funext i; fin_cases i <;> rfl
private theorem supd_setR10_6 (a b c d e f g h k l x : Word) : supd (setR10 a b c d e f g h k l) ir10_6 x =
  setR10 a b c d e f x h k l := by funext i; fin_cases i <;> rfl
private theorem supd_setR10_7 (a b c d e f g h k l x : Word) : supd (setR10 a b c d e f g h k l) ir10_7 x =
  setR10 a b c d e f g x k l := by funext i; fin_cases i <;> rfl
private theorem supd_setR10_8 (a b c d e f g h k l x : Word) : supd (setR10 a b c d e f g h k l) ir10_8 x =
  setR10 a b c d e f g h x l := by funext i; fin_cases i <;> rfl
private theorem supd_setR10_9 (a b c d e f g h k l x : Word) : supd (setR10 a b c d e f g h k l) ir10_9 x =
  setR10 a b c d e f g h k x := by funext i; fin_cases i <;> rfl
private theorem rtotalLen_setR10 (a b c d e f g h k l : Word) : rtotalLen (setR10 a b c d e f g h k l) =
      a.length + b.length + c.length + d.length + e.length + f.length + g.length + h.length + k.length + l.length := by
  unfold rtotalLen totalLen stoList; change (List.map List.length [a, b, c, d, e, f, g, h, k, l]).sum = _
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
private def lift6to10 (P : RProg 6) : RProg 10 := liftRProg (offsetEmbed 0 (by omega)) P
private theorem lift6to10_run {P : RProg 6} {a b c d e f a' b' c' d' e' f' g h k l : Word} {T M : Nat}
    (hr : RRun P (setR6 a b c d e f) (setR6 a' b' c' d' e' f') T M) :
    RRun (lift6to10 P) (setR10 a b c d e f g h k l) (setR10 a' b' c' d' e' f' g h k l)
      T (M + (g.length + h.length + k.length + l.length)) := by
  have hL : combineRState (offsetInv 6 10 0) (setR10 [] [] [] [] [] [] g h k l) (setR6 a b c d e f) =
    setR10 a b c d e f g h k l := by funext i; fin_cases i <;> rfl
  have hR : combineRState (offsetInv 6 10 0) (setR10 [] [] [] [] [] [] g h k l) (setR6 a' b' c' d' e' f') =
    setR10 a' b' c' d' e' f' g h k l := by funext i; fin_cases i <;> rfl
  have hO : offsetOuterLen (m :=
    6) 0 (setR10 [] [] [] [] [] [] g h k l) = g.length + h.length + k.length + l.length := by
    unfold offsetOuterLen
    change ((List.finRange 10).map fun j : Fin 10 => if 0 ≤ j.val ∧
      j.val < 6 then 0 else ((setR10 [] [] [] [] [] [] g h k l) j).length).sum = _
    simp [List.finRange, List.ofFn, Fin.foldr_succ, setR10]; omega
  have h := liftRProg_offset_run 0 (by omega : 0 + 6 ≤ 10) (setR10 [] [] [] [] [] [] g h k l) hr
  rwa [hL, hR, hO] at h
private def evalWordBody (pHas pBit : BinaryMachine.Program) : RProg 10 :=
  .seq (.copyTo ir10_8 ir10_0) <| .seq (.copyTo ir10_7 ir10_1) <| .seq (lift6to10 makePairR) <|
  .seq (lift6to10 (bmSimProgR pHas true)) <| .popBit ir10_0 .nop .nop
    (.seq (.copyTo ir10_8 ir10_0) <| .seq (.copyTo ir10_7 ir10_1) <| .seq (lift6to10 makePairR) <|
     .seq (lift6to10 (bmSimProgR pBit true)) <|
     .seq (.popBit ir10_0 (.pushBit ir10_6 false) (.pushBit ir10_6 false) (.pushBit ir10_6 true)) <|
     .seq (.pushBit ir10_7 false) (.pushBit ir10_9 true))

/-- Compile any word-valued `ValPolyComp` function `g` into an `RProg 10` routine computing `g w`
in register `0` while clearing registers `1..9`, in polynomial steps and space. -/
def evalWordR (pHas pBit : BinaryMachine.Program) : RProg 10 :=
  .seq (.copyTo ir10_0 ir10_8) <| .seq (.clear ir10_0) <| .seq (.pushBit ir10_9 true) <|
  .seq (.whilePop ir10_9 (evalWordBody pHas pBit) (evalWordBody pHas pBit)) <|
  .seq (.clear ir10_8) <| .seq (.clear ir10_7) <| .revMove ir10_6 ir10_0
private theorem evalWord_sim_pair (p : BinaryMachine.Program) (rev idx w : Word) (out : Bool) (bnd : Nat)
    (hev : BinaryMachine.evaluate p (pairWord w idx) bnd = some out) :
    ∃ t ≤ bnd, RRun (lift6to10 (bmSimProgR p true)) (setR10 (pairWord w idx) [] [] [] [] [] rev idx w [])
      (setR10 [out] [] [] [] [] [] rev idx w [])
      ((2 * p.length + 10) * (t + 1) + 3 * (pairWord w idx).length + p.length + 20)
      (2 * ((pairWord w idx).length + 1 + t) + p.length + 8 + (rev.length + idx.length + w.length)) := by
  let Z := pairWord w idx; obtain ⟨t, ht, final, hex, hhalt⟩ := (BinaryMachine.evaluate_spec p Z bnd out).mp hev
  have hinv : ∀ k' ≤ t, ∀ mid, Executes (BinaryMachine.step p) (BinaryMachine.initial Z) k' mid →
      mid.2.1.length + 1 + mid.2.2.2.length ≤ Z.length + 1 + t ∧ mid.1 ≤ p.length := fun k' _ mid hm =>
    ⟨by have := (bm_exec_tape_len_le_local p Z k' mid hm).1; omega, (bm_exec_tape_len_le_local p Z k' mid hm).2⟩
  have hsim6 :=
    bmSimProgR_halting_run p (Z.length + 1 + t) t Z final hex (BinaryMachine.haltOutput_halts p final hhalt) hinv
  rw [initRState5_eq, hhalt] at hsim6; have hsim := lift6to10_run (g := rev) (h := idx) (k := w) (l := []) hsim6
  simp only [Option.getD_some, List.length_nil] at hsim
  have hmax : max (Z.length + 1 + t) Z.length = Z.length + 1 + t := max_eq_left (by omega); rw [hmax] at hsim
  exact ⟨t, ht, by dsimp only [Z] at hsim; exact hsim.mono le_rfl (by omega)⟩
private theorem evalWordBody_nil_run (pHas pBit : BinaryMachine.Program) (w rev idx : Word) (bH mp T M : Nat)
    (hev : BinaryMachine.evaluate pHas (pairWord w idx) bH = some false) (hZ : (pairWord w idx).length ≤ mp)
    (haux : rev.length + idx.length + w.length ≤ 3 * mp)
    (hT : (2 * pHas.length + 10) * (bH + 1) + 5 * mp + pHas.length + 32 ≤ T)
    (hM : 2 * (mp + 1 + bH) + pHas.length + 3 * mp + 12 ≤ M) :
    RRun (evalWordBody pHas pBit) (setR10 [] [] [] [] [] [] rev idx w []) (setR10 [] [] [] [] [] [] rev idx w []) T M
      := by
  obtain ⟨t, ht, hsim'⟩ := evalWord_sim_pair pHas rev idx w false bH hev
  have hZp : (pairWord w idx).length = 2 * w.length + idx.length + 1 := pairWord_length w idx
  have hcp8 := RRun.copyTo (by decide : ir10_8 ≠ ir10_0) (setR10 [] [] [] [] [] [] rev idx w [])
  rw [setR10_8, supd_setR10_0, rtotalLen_setR10] at hcp8
  have hcp7 := RRun.copyTo (by decide : ir10_7 ≠ ir10_1) (setR10 w [] [] [] [] [] rev idx w [])
  rw [setR10_7, supd_setR10_1, rtotalLen_setR10] at hcp7
  have hmp := lift6to10_run (g := rev) (h := idx) (k := w) (l := []) (makePairR_run w idx [] [])
  have hpop := RRun.popBitCons (setR10_0 [false] [] [] [] [] [] rev idx w [])
    (pN := .nop) (p0 := .nop) (p1 := (.seq (.copyTo ir10_8 ir10_0) <| .seq (.copyTo ir10_7 ir10_1) <|
      .seq (lift6to10 makePairR) <| .seq (lift6to10 (bmSimProgR pBit true)) <|
      .seq (.popBit ir10_0 (.pushBit ir10_6 false) (.pushBit ir10_6 false) (.pushBit ir10_6 true)) <|
      .seq (.pushBit ir10_7 false) (.pushBit ir10_9 true)))
    (by rw [supd_setR10_0]; simpa [rtotalLen_setR10] using RRun.nop (setR10 [] [] [] [] [] [] rev idx w []))
  simp only [List.length_nil, List.length_singleton, Nat.add_zero, Nat.zero_add, rtotalLen_setR10] at hcp8 hcp7 hmp hpop
  have hmul := Nat.mul_le_mul_left (2 * pHas.length + 10) (Nat.add_le_add_right ht 1)
  refine (hcp8.seq (hcp7.seq (hmp.seq (hsim'.seq hpop)))).mono (by omega) ?_
  repeat' (first | apply max_le | omega)
private theorem evalWordBody_cons_run (pHas pBit : BinaryMachine.Program) (w rev idx : Word) (b : Bool)
    (bH bB mp T M : Nat) (hevH : BinaryMachine.evaluate pHas (pairWord w idx) bH = some true)
    (hevB : BinaryMachine.evaluate pBit (pairWord w idx) bB = some b) (hZ : (pairWord w idx).length ≤ mp)
    (haux : rev.length + idx.length + w.length ≤ 3 * mp)
    (hT : (2 * pHas.length + 10) * (bH + 1) + (2 * pBit.length + 10) * (bB + 1) + 10 * mp + pHas.length +
      pBit.length + 70 ≤ T)
    (hM : 2 * (mp + 1 + max bH bB) + max pHas.length pBit.length + 3 * mp + 14 ≤ M) :
    RRun (evalWordBody pHas pBit) (setR10 [] [] [] [] [] [] rev idx w [])
      (setR10 [] [] [] [] [] [] (b :: rev) (false :: idx) w [true]) T M := by
  obtain ⟨tH, htH, hsimH'⟩ := evalWord_sim_pair pHas rev idx w true bH hevH
  obtain ⟨tB, htB, hsimB'⟩ := evalWord_sim_pair pBit rev idx w b bB hevB
  have hZp : (pairWord w idx).length = 2 * w.length + idx.length + 1 := pairWord_length w idx
  have hcp8a := RRun.copyTo (by decide : ir10_8 ≠ ir10_0) (setR10 [] [] [] [] [] [] rev idx w [])
  rw [setR10_8, supd_setR10_0, rtotalLen_setR10] at hcp8a
  have hcp7a := RRun.copyTo (by decide : ir10_7 ≠ ir10_1) (setR10 w [] [] [] [] [] rev idx w [])
  rw [setR10_7, supd_setR10_1, rtotalLen_setR10] at hcp7a
  have hmpa := lift6to10_run (g := rev) (h := idx) (k := w) (l := []) (makePairR_run w idx [] [])
  have hcp8b := RRun.copyTo (by decide : ir10_8 ≠ ir10_0) (setR10 [] [] [] [] [] [] rev idx w [])
  rw [setR10_8, supd_setR10_0, rtotalLen_setR10] at hcp8b
  have hcp7b := RRun.copyTo (by decide : ir10_7 ≠ ir10_1) (setR10 w [] [] [] [] [] rev idx w [])
  rw [setR10_7, supd_setR10_1, rtotalLen_setR10] at hcp7b
  have hmpb := lift6to10_run (g := rev) (h := idx) (k := w) (l := []) (makePairR_run w idx [] [])
  have hpopB : RRun (.popBit ir10_0 (.pushBit ir10_6 false) (.pushBit ir10_6 false) (.pushBit ir10_6 true))
      (setR10 [b] [] [] [] [] [] rev idx w []) (setR10 [] [] [] [] [] [] (b :: rev) idx w [])
      2 (rev.length + idx.length + w.length + 2) := by
    have hstep : ∀ c : Bool, RRun (.popBit ir10_0 (.pushBit ir10_6 false) (.pushBit ir10_6 false) (.pushBit ir10_6
      true))
        (setR10 [c] [] [] [] [] [] rev idx w []) (setR10 [] [] [] [] [] [] (c :: rev) idx w [])
        2 (rev.length + idx.length + w.length + 2) := by
      intro c; cases c
      · have hp := RRun.pushBit ir10_6 false (setR10 [] [] [] [] [] [] rev idx w [])
        rw [setR10_6, supd_setR10_6, rtotalLen_setR10] at hp
        have hc := RRun.popBitCons (setR10_0 [false] [] [] [] [] [] rev idx w [])
          (pN := .pushBit ir10_6 false) (p0 := .pushBit ir10_6 false) (p1 := .pushBit ir10_6 true)
          (by rw [supd_setR10_0]; simpa using hp)
        rw [rtotalLen_setR10] at hc; simp only [List.length_nil, List.length_singleton] at hc
        exact hc.mono (by omega) (max_le (by omega) (by omega))
      · have hp := RRun.pushBit ir10_6 true (setR10 [] [] [] [] [] [] rev idx w [])
        rw [setR10_6, supd_setR10_6, rtotalLen_setR10] at hp
        have hc := RRun.popBitCons (setR10_0 [true] [] [] [] [] [] rev idx w [])
          (pN := .pushBit ir10_6 false) (p0 := .pushBit ir10_6 false) (p1 := .pushBit ir10_6 true)
          (by rw [supd_setR10_0]; simpa using hp)
        rw [rtotalLen_setR10] at hc; simp only [List.length_nil, List.length_singleton] at hc
        exact hc.mono (by omega) (max_le (by omega) (by omega))
    exact hstep b
  have hpush7 := RRun.pushBit ir10_7 false (setR10 [] [] [] [] [] [] (b :: rev) idx w [])
  rw [setR10_7, supd_setR10_7, rtotalLen_setR10] at hpush7
  have hpush9 := RRun.pushBit ir10_9 true (setR10 [] [] [] [] [] [] (b :: rev) (false :: idx) w [])
  rw [setR10_9, supd_setR10_9, rtotalLen_setR10] at hpush9
  simp only [List.length_nil, Nat.zero_add, Nat.add_zero] at hcp8a hcp7a hmpa hcp8b hcp7b
  simp only [List.length_nil, List.length_cons, Nat.zero_add, Nat.add_zero] at hmpb hpush7 hpush9
  have hpopH := RRun.popBitCons (setR10_0 [true] [] [] [] [] [] rev idx w [])
    (pN := .nop) (p0 := .nop) (p1 := (.seq (.copyTo ir10_8 ir10_0) <| .seq (.copyTo ir10_7 ir10_1) <|
      .seq (lift6to10 makePairR) <| .seq (lift6to10 (bmSimProgR pBit true)) <|
      .seq (.popBit ir10_0 (.pushBit ir10_6 false) (.pushBit ir10_6 false) (.pushBit ir10_6 true)) <|
      .seq (.pushBit ir10_7 false) (.pushBit ir10_9 true)))
    (by rw [supd_setR10_0]; exact hcp8b.seq <| hcp7b.seq <| hmpb.seq <| hsimB'.seq <| hpopB.seq <| hpush7.seq hpush9)
  rw [rtotalLen_setR10] at hpopH; simp only [List.length_nil, List.length_singleton, Nat.add_zero] at hpopH
  have hmulH := Nat.mul_le_mul_left (2 * pHas.length + 10) (Nat.add_le_add_right htH 1)
  have hmulB := Nat.mul_le_mul_left (2 * pBit.length + 10) (Nat.add_le_add_right htB 1)
  have htH_m := le_trans htH (le_max_left bH bB); have htB_m := le_trans htB (le_max_right bH bB)
  have hpH_m := le_max_left pHas.length pBit.length; have hpB_m := le_max_right pHas.length pBit.length
  refine (hcp8a.seq (hcp7a.seq (hmpa.seq (hsimH'.seq hpopH)))).mono (by omega) ?_
  repeat' (first | apply max_le | omega)

/-- Compile any word-valued `ValPolyComp` transformer into a polynomial-time/space `RProg 10`. -/
theorem rprog_of_valPolyComp_word {gVal : Val → Val} {g : Word → Word}
    (hg : ValPolyComp gVal) (hgw : ∀ w : Word, gVal (wordToVal w) = wordToVal (g w)) :
    ∃ (P : RProg 10) (Ct Kt Cm Km : Nat), 1 ≤ Ct ∧ 1 ≤ Cm ∧ ∀ w : Word, RRun P (setR10 w [] [] [] [] [] [] [] [] [])
          (setR10 (g w) [] [] [] [] [] [] [] [] [])
          (Ct * (w.length + 1) ^ Kt) (Cm * (w.length + 1) ^ Km) := by
  obtain ⟨pHas, cHas, kHas, hpHas⟩ := valPolyComp_to_bm (vp_valWordHasBit hg) (valWordHasBit_word hgw)
  obtain ⟨pBit, cBit, kBit, hpBit⟩ := valPolyComp_to_bm (vp_valWordGetBit hg) (valWordGetBit_word hgw)
  obtain ⟨Cg, Kg, hCg1, hKg1, hGlen⟩ := valPolyComp_word_len_le hg hgw
  let mpFn := fun L : Nat => (2 + Cg + 1) * (L + 1) ^ Kg; let bHFn := fun L : Nat => cHas * (mpFn L + 1) ^ kHas
  let bBFn := fun L : Nat => cBit * (mpFn L + 1) ^ kBit; let T_body := fun L : Nat =>
    (2 * pHas.length + 10) * (bHFn L + 1) + (2 * pBit.length + 10) * (bBFn L + 1) +
      10 * mpFn L + pHas.length + pBit.length + 70
  let T_one := fun L : Nat => T_body L + 2; let M_one := fun L : Nat =>
    2 * (mpFn L + 1 + max (bHFn L) (bBFn L)) + max pHas.length pBit.length + 3 * mpFn L + 18
  have hloop : ∀ (w : Word) (n i : Nat), i + n = (g w).length →
      RRun (.whilePop ir10_9 (evalWordBody pHas pBit) (evalWordBody pHas pBit))
        (setR10 [] [] [] [] [] [] ((g w).take i).reverse (List.replicate i false) w [true])
        (setR10 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) w [])
        ((n + 1) * T_one w.length) (M_one w.length) := by
    intro w n
    have hZ_bound : ∀ i ≤ (g w).length, (pairWord w (List.replicate i false)).length ≤ mpFn w.length := by
      intro i hi; have hgl := hGlen w; have h1 : 1 ≤ (w.length + 1) ^ Kg := Nat.pow_pos (Nat.succ_pos _)
      have h2 : w.length ≤ (w.length + 1) ^ Kg := by have := Nat.le_self_pow (by omega : Kg ≠ 0) (w.length + 1); omega
      rw [pairWord_length, List.length_replicate]; dsimp only [mpFn]
      have hdist : (2 + Cg + 1) * (w.length + 1) ^ Kg =
          2 * (w.length + 1) ^ Kg + Cg * (w.length + 1) ^ Kg + (w.length + 1) ^ Kg := by ring
      omega
    have haux_bound : ∀ i ≤ (g w).length,
        ((g w).take i).reverse.length + (List.replicate i false).length + w.length ≤ 3 * mpFn w.length := by
      intro i hi; have hZ := hZ_bound i hi; rw [pairWord_length, List.length_replicate] at hZ
      rw [List.length_reverse, List.length_take, List.length_replicate]; omega
    induction n with
    | zero =>
      intro i hin
      have hi : i = (g w).length := by omega
      subst hi; have hev := hpHas (pairWord w (List.replicate (g w).length false))
      have hpred : wordHasBitPred g (pairWord w (List.replicate (g w).length false)) = false := by
        simp [wordHasBitPred, unpairWord_pairWord]
      rw [hpred] at hev
      have hev' : BinaryMachine.evaluate pHas (pairWord w (List.replicate (g w).length false)) (bHFn w.length) =
        some false :=
        bm_evaluate_mono_local pHas _ hev
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hZ_bound _ le_rfl)) kHas))
      have hbody := evalWordBody_nil_run pHas pBit w ((g w).take (g w).length).reverse
        (List.replicate (g w).length false) (bHFn w.length) (mpFn w.length) (T_body w.length) (M_one w.length)
        hev' (hZ_bound _ le_rfl) (haux_bound _ le_rfl)
        (by dsimp only [T_body]; omega)
        (by dsimp only [M_one]; have :=
          le_max_left (bHFn w.length) (bBFn w.length); have := le_max_left pHas.length pBit.length; omega)
      simp only [List.take_length] at hbody
      have hwn := RRun.whileNil (setR10_9 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) w [])
        (p0 := evalWordBody pHas pBit) (p1 := evalWordBody pHas pBit)
      rw [rtotalLen_setR10] at hwn
      simp only [List.length_nil, List.length_reverse, List.length_replicate, Nat.zero_add, Nat.add_zero] at hwn
      have hwn' : RRun (.whilePop ir10_9 (evalWordBody pHas pBit) (evalWordBody pHas pBit))
          (setR10 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) w [])
          (setR10 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) w [])
          1 (M_one w.length) := by
        have := haux_bound _ le_rfl
        simp only [List.length_take, List.length_reverse, List.length_replicate, Nat.min_self] at this
        exact hwn.mono le_rfl (by dsimp only [M_one]; omega)
      have hw := RRun.whileCons (p0 := evalWordBody pHas pBit) (p1 := evalWordBody pHas pBit)
        (setR10_9 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) w [true])
        (by rw [supd_setR10_9]; exact hbody) hwn'
      rw [rtotalLen_setR10] at hw
      simp only [List.length_nil, List.length_reverse, List.length_replicate, List.length_singleton,
        Nat.zero_add, Nat.one_mul] at hw ⊢
      have haux0 := haux_bound _ le_rfl
      simp only [List.length_take, List.length_reverse, List.length_replicate, Nat.min_self] at haux0
      simpa only [List.take_length] using hw.mono (T' := T_one w.length) (M' := M_one w.length)
        (by dsimp only [T_one, T_body]; omega)
        (max_le (by dsimp only [M_one]; omega) (max_le le_rfl (by dsimp only [M_one]; omega)))
    | succ n ih =>
      intro i hin
      have hi_lt : i < (g w).length := by omega
      let b : Bool := (g w).getD i false; have hevH := hpHas (pairWord w (List.replicate i false))
      have hpredH : wordHasBitPred g (pairWord w (List.replicate i false)) = true := by
        simp [wordHasBitPred, unpairWord_pairWord, hi_lt]
      rw [hpredH] at hevH; have hevH' := bm_evaluate_mono_local pHas _ hevH
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hZ_bound i hi_lt.le)) kHas))
      have hevB := hpBit (pairWord w (List.replicate i false))
      have hpredB : wordGetBitPred g (pairWord w (List.replicate i false)) = b := by
        simp [wordGetBitPred, unpairWord_pairWord, b]
      rw [hpredB] at hevB; have hevB' := bm_evaluate_mono_local pBit _ hevB
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (hZ_bound i hi_lt.le)) kBit))
      have hbody := evalWordBody_cons_run pHas pBit w ((g w).take i).reverse (List.replicate i false)
        b (bHFn w.length) (bBFn w.length) (mpFn w.length) (T_body w.length) (M_one w.length)
        hevH' hevB' (hZ_bound i hi_lt.le) (haux_bound i hi_lt.le)
        (by dsimp only [T_body]; omega) (by dsimp only [M_one]; omega)
      have htake_getD : b :: ((g w).take i).reverse = ((g w).take (i + 1)).reverse := by
        let gw := g w
        have hb : b = gw[i]'(by simpa [gw] using hi_lt) := by simp [b, gw, List.getD_eq_getElem?_getD, hi_lt]
        rw [hb]
        simpa [gw] using congrArg List.reverse (List.take_succ_eq_append_getElem (by simpa [gw] using hi_lt) :
          gw.take (i + 1) = gw.take i ++ [gw[i]'(by simpa [gw] using hi_lt)]).symm
      rw [htake_getD, ← List.replicate_succ] at hbody; have hrest := ih (i + 1) (by omega)
      have hw := RRun.whileCons (p0 := evalWordBody pHas pBit) (p1 := evalWordBody pHas pBit)
        (setR10_9 [] [] [] [] [] [] ((g w).take i).reverse (List.replicate i false) w [true])
        (by rw [supd_setR10_9]; exact hbody) hrest
      rw [rtotalLen_setR10] at hw
      simp only [List.length_nil, List.length_reverse, List.length_take, List.length_replicate,
        List.length_singleton, Nat.zero_add] at hw
      refine hw.mono ?_ (max_le ?_ (max_le le_rfl le_rfl))
      · rw [show (n + 1 + 1) * T_one w.length = T_one w.length + (n + 1) * T_one w.length by ring]
        dsimp only [T_one]; omega
      · have := haux_bound i hi_lt.le
        rw [List.length_reverse, List.length_take, List.length_replicate] at this; dsimp only [M_one]; omega
  -- Wrap `whilePop` with setup & teardown and bound polynomial factors
  let Km := max 1 (Kg * max 1 (max kHas kBit)); let Kt := Kg + Km; let Mbase := 2 + Cg + 2
  let At := (2 * pHas.length + 10) * (cHas * Mbase ^ kHas + 1) + (2 * pBit.length + 10) * (cBit * Mbase ^ kBit + 1) +
    10 * Mbase + pHas.length + pBit.length + 72
  let Ct := (Cg + 1) * At + 3 * Cg + 32; let Cm :=
    2 * (Mbase + 1 + max (cHas * Mbase ^ kHas) (cBit * Mbase ^ kBit)) + max pHas.length pBit.length + 3 * Mbase + 24
  refine ⟨evalWordR pHas pBit, Ct, Kt, Cm, Km, by dsimp only [Ct]; omega, by dsimp only [Cm]; omega, fun w => ?_⟩
  have h1 := RRun.copyTo (by decide : ir10_0 ≠ ir10_8) (setR10 w [] [] [] [] [] [] [] [] [])
  rw [setR10_0, supd_setR10_8, rtotalLen_setR10] at h1
  have h2 := RRun.clear ir10_0 (setR10 w [] [] [] [] [] [] [] w []); rw [supd_setR10_0, rtotalLen_setR10] at h2
  have h3 := RRun.pushBit ir10_9 true (setR10 [] [] [] [] [] [] [] [] w [])
  rw [setR10_9, supd_setR10_9, rtotalLen_setR10] at h3; have h4 := hloop w (g w).length 0 (by omega)
  have h5 := RRun.clear ir10_8 (setR10 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) w [])
  rw [supd_setR10_8, rtotalLen_setR10] at h5
  have h6 := RRun.clear ir10_7 (setR10 [] [] [] [] [] [] (g w).reverse (List.replicate (g w).length false) [] [])
  rw [supd_setR10_7, rtotalLen_setR10] at h6
  have h7 := RRun.revMove (by decide : ir10_6 ≠ ir10_0) (setR10 [] [] [] [] [] [] (g w).reverse [] [] [])
  rw [setR10_6, setR10_0, supd_setR10_0, supd_setR10_6, List.reverse_reverse, List.append_nil, rtotalLen_setR10] at h7
  simp only [List.length_nil, List.length_replicate, List.length_reverse, List.take_zero, List.reverse_nil,
    Nat.add_zero, Nat.zero_add] at h1 h2 h3 h4 h5 h6 h7
  have hall := h1.seq <| h2.seq <| h3.seq <| h4.seq <| h5.seq <| h6.seq h7; let N := w.length + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _; have hNg : 1 ≤ N ^ Kg := Nat.pow_pos hN1; have hNm : 1 ≤ N ^ Km := Nat.pow_pos hN1
  have hNt1 : 1 ≤ N ^ Kt := Nat.pow_pos hN1; have hK2 : N ^ Kg ≤ N ^ Km :=
    Nat.pow_le_pow_right hN1 (le_trans (Nat.le_mul_of_pos_right Kg (by omega)) (le_max_right 1 _))
  have hKt_Km : N ^ Km ≤ N ^ Kt := Nat.pow_le_pow_right hN1 (by dsimp only [Kt]; omega)
  have hmp1 : mpFn w.length + 1 ≤ Mbase * N ^ Kg := by
    dsimp only [mpFn, Mbase, N] at hNg ⊢; exact (Nat.add_le_add_left hNg _).trans_eq (by ring)
  have hmp_le : mpFn w.length ≤ Mbase * N ^ Km :=
    le_trans (le_trans (Nat.le_succ _) hmp1) (Nat.mul_le_mul_left Mbase hK2)
  have hpow : ∀ k ≤ max kHas kBit, (mpFn w.length + 1) ^ k ≤ Mbase ^ k * N ^ Km := fun k hk =>
    (Nat.pow_le_pow_left hmp1 k).trans_eq (by rw [Nat.mul_pow, ← Nat.pow_mul]) |>.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hN1 (le_trans (Nat.mul_le_mul_left Kg (le_trans hk (le_max_right 1 _))) (le_max_right 1
        _))))
  have hbH : bHFn w.length ≤ (cHas * Mbase ^ kHas) * N ^ Km := by
    dsimp only [bHFn]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cHas (hpow kHas (le_max_left _ _))
  have hbB : bBFn w.length ≤ (cBit * Mbase ^ kBit) * N ^ Km := by
    dsimp only [bBFn]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cBit (hpow kBit (le_max_right _ _))
  have hsc : ∀ k a b, b ≤ a * N ^ Km → k * (b + 1) ≤ (k * (a + 1)) * N ^ Km := fun k a b hb =>
    (Nat.mul_le_mul_left k (by rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hb hNm)).trans_eq (Nat.mul_assoc _
      _ _).symm
  have hTone : T_one w.length ≤ At * N ^ Km := by
    dsimp only [T_one, T_body, At]
    have h1' := hsc (2 * pHas.length + 10) _ _ hbH; have h2' := hsc (2 * pBit.length + 10) _ _ hbB
    have h3' : 10 * mpFn w.length ≤ (10 * Mbase) * N ^ Km :=
      (Nat.mul_le_mul_left 10 hmp_le).trans_eq (Nat.mul_assoc _ _ _).symm
    have h4' : pHas.length ≤ pHas.length * N ^ Km := Nat.le_mul_of_pos_right _ hNm
    have h5' : pBit.length ≤ pBit.length * N ^ Km := Nat.le_mul_of_pos_right _ hNm
    have h6' : 70 + 2 ≤ 72 * N ^ Km := le_trans (by omega) (Nat.le_mul_of_pos_right 72 hNm)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1' h2') h3') h4') h5')
      h6').trans_eq (by ring)
  have hMone : M_one w.length ≤ Cm * N ^ Km := by
    dsimp only [M_one, Cm]
    have hmaxB : max (bHFn w.length) (bBFn w.length) ≤ max (cHas * Mbase ^ kHas) (cBit * Mbase ^ kBit) * N ^ Km :=
      max_le (le_trans hbH (Nat.mul_le_mul_right _ (le_max_left _ _))) (le_trans hbB (Nat.mul_le_mul_right _
        (le_max_right _ _)))
    have h1' : 2 * (mpFn w.length + 1 + max (bHFn w.length) (bBFn w.length)) ≤
        (2 * (Mbase + 1 + max (cHas * Mbase ^ kHas) (cBit * Mbase ^ kBit))) * N ^ Km := by
      have ha : mpFn w.length + 1 + max (bHFn w.length) (bBFn w.length) ≤
          (Mbase + 1 + max (cHas * Mbase ^ kHas) (cBit * Mbase ^ kBit)) * N ^ Km := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (Nat.add_le_add hmp_le hNm) hmaxB
      exact (Nat.mul_le_mul_left 2 ha).trans_eq (Nat.mul_assoc _ _ _).symm
    have h2' : max pHas.length pBit.length ≤ (max pHas.length pBit.length) * N ^ Km := Nat.le_mul_of_pos_right _ hNm
    have h3' : 3 * mpFn w.length ≤ (3 * Mbase) * N ^ Km :=
      (Nat.mul_le_mul_left 3 hmp_le).trans_eq (Nat.mul_assoc _ _ _).symm
    have h4' : 18 ≤ 24 * N ^ Km := le_trans (by omega) (Nat.le_mul_of_pos_right 24 hNm)
    exact (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1' h2') h3') h4').trans_eq (by ring)
  have hwN : w.length ≤ N ^ Km := le_trans (Nat.le_succ _) (Nat.le_self_pow (by dsimp only [Km]; omega) N)
  have hgwK : (g w).length ≤ Cg * N ^ Km := le_trans (hGlen w) (Nat.mul_le_mul_left Cg hK2)
  have hgwKt : (g w).length ≤ Cg * N ^ Kt := le_trans hgwK (Nat.mul_le_mul_left Cg hKt_Km)
  have hwKt : w.length ≤ N ^ Kt := le_trans hwN hKt_Km
  have hloop_T : 3 * w.length + 3 * (g w).length + ((g w).length + 1) * T_one w.length + 24 ≤ Ct * N ^ Kt := by
    have hg1 : (g w).length + 1 ≤ (Cg + 1) * N ^ Kg := by
      dsimp only [N]; rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add (hGlen w) hNg
    have hNt : N ^ Kg * N ^ Km = N ^ Kt := by dsimp only [Kt]; rw [← Nat.pow_add]
    have hmul : ((g w).length + 1) * T_one w.length ≤ (Cg + 1) * At * N ^ Kt := by
      calc ((g w).length + 1) * T_one w.length
          ≤ ((Cg + 1) * N ^ Kg) * (At * N ^ Km) := Nat.mul_le_mul hg1 hTone
        _ = (Cg + 1) * At * (N ^ Kg * N ^ Km) := by ring
        _ = (Cg + 1) * At * N ^ Kt := by rw [hNt]
    calc 3 * w.length + 3 * (g w).length + ((g w).length + 1) * T_one w.length + 24
        ≤ 3 * N ^ Kt + 3 * (Cg * N ^ Kt) + (Cg + 1) * At * N ^ Kt + 29 * N ^ Kt := by have := hNt1; omega
      _ = Ct * N ^ Kt := by dsimp only [Ct]; ring
  have hCm_ge : 2 * Mbase + 4 ≤ Cm := by dsimp only [Cm, Mbase]; omega
  have hMbase_gt : Cg + 2 ≤ Mbase := by dsimp only [Mbase]; omega
  have hw_M : 2 * w.length + 1 ≤ Cm * N ^ Km :=
    le_trans (by omega : 2 * w.length + 1 ≤ 3 * N ^ Km) (Nat.mul_le_mul_right _ (by omega : 3 ≤ Cm))
  have hgl_M : (g w).length + (g w).length + w.length + 2 ≤ Cm * N ^ Km := by
    have hA : (g w).length + (g w).length + w.length + 2 ≤ (2 * Cg + 3) * N ^ Km := by
      rw [Nat.add_mul, Nat.mul_assoc]; have := hNm; omega
    exact le_trans hA (Nat.mul_le_mul_right _ (by omega))
  dsimp only [N] at hloop_T hMone hw_M hgl_M; refine hall.mono (by omega) ?_
  repeat' (first | apply max_le | omega)

end EvalWordR

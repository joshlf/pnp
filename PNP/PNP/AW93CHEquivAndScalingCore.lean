/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.AW93ThresholdCircuitAndCHEquivCore

/-!
# Allender–Wagner (1993): Exact Equivalence `CH = exp-TC^0` and Exponential `TC^0` Scaling

This module proves the first two flagship theorems of Allender & Wagner (1993),
*"Counting Hierarchies: Polynomial Time and Constant Depth Circuits"*
(`doi:10.1142/9789812794499_0035`), on top of `PNP.AW93ThresholdCircuitAndCHEquivCore`:

1. **Exact equivalence `CH = DLOGTIME-uniform exp-TC^0`**
   (`aw93_counting_hierarchy_eq_exp_tc0`): inductive oracle simulation
   `inPPWith_of_expTC0` (`D → D + 2`, uniform for all `D ≥ 0`) paired with
   `inUniformExpTC0_to_inCHLevel`, giving `InCH L ↔ InUniformExpTC0Any L`.
2. **Exponential scaling from polynomial-size `TC^0` to `CH`** (`aw93_tc0_scaled_to_ch`):
   `UniformTC0 ⊆ P ⊆ CH ⊆ PSPACE`, exact exponential padding `expPad` (`|expPad x| = 2^{|x|+1}`)
   scaling `UniformTC0 d (expPadLang L) → InLinExpTC0 d L ⊆ InCHLevel d L`, and
   `(∀ L, InCH L ↔ InPSPACE L) ↔ (∀ L, InUniformExpTC0Any L ↔ InPSPACE L)`.
-/

namespace PNP.AW93CHEquivAndScalingCore

open PNP.AW93CountingOperatorAndCHCore
open PNP.AW93ThresholdCircuitAndCHEquivCore

/-! ## Section 1: Oracle Simulation (`CH ⊆ exp-TC^0`) and `CH = exp-TC^0` -/

private theorem bitsOfFin_natOfBits_eq {m' : Nat} (v : Word) (hm : v.length = m') :
    bitsOfFin m' ⟨natOfBits v, hm ▸ natOfBits_lt v⟩ = v := by
  subst hm; exact bitsOfFin_natOfBits v

private theorem firstFalseIdx_replicate_true_false (k : Nat) (v : Word) :
    firstFalseIdx (List.replicate k true ++ false :: v) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, firstFalseIdx, ih]; omega

private theorem getD_append_left_of_lt {a b : Word} {i : Nat} (hi : i < a.length) (d : Bool) :
    (a ++ b).getD i d = a.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_right_of_le {a b : Word} {i : Nat} (hi : a.length ≤ i) (d : Bool) :
    (a ++ b).getD i d = b.getD (i - a.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

/-- Build `pairWord w (a.take j)` in the witness tape from input `g` whose slices starting at
`offW` and `offA` hold `w` (length `m n`) and `a` (length `≥ j`), with `env[nIdx] = n` and
`env[jIdx] = j`, then run `cont`. -/
def mkPairFromInProg (m qCount : PolyBound) (offW offA : NatExpr) (jIdx nIdx : Nat)
    (cont : WordProg) : WordProg :=
  let pwBnd : PolyBound := (m.mul (PolyBound.const 2)).add (PolyBound.idPlusOne.add qCount)
  let mN : NatExpr := .poly m (.var nIdx)
  let mN1 : NatExpr := .poly m (.var (nIdx + 1))
  let twoM1 : NatExpr := .add (.mul (.const 2) mN1) (.const 1)
  .buildWit pwBnd (.add (.mul (.const 2) mN) (.add (.const 1) (.var jIdx)))
    (.ite (.neg (.le mN1 (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) mN1)
        (.const false)
        (.ite (.neg (.le twoM1 (.var 0)))
          (.inBit (.add offW (.sub (.var 0) (.add mN1 (.const 1)))))
          (.inBit (.add offA (.sub (.var 0) twoM1))))))
    cont

/-- Exact semantics of `mkPairFromInProg`. -/
theorem eval_mkPairFromInProg (m qCount : PolyBound) (offW offA : NatExpr)
    (jIdx nIdx : Nat) (cont : WordProg) (g wit : Word) (env : List Nat)
    (n j : Nat) (hn : env.getD nIdx 0 = n) (hj : env.getD jIdx 0 = j)
    (hjLe : j ≤ qCount.eval n) (hgLen : n ≤ g.length)
    (ow oa : Nat)
    (how : ∀ k, offW.eval g wit (k :: env) = ow)
    (hoa : ∀ k, offA.eval g wit (k :: env) = oa)
    (hwLen : ow + m.eval n ≤ g.length) (haLen : oa + j ≤ g.length) :
    (mkPairFromInProg m qCount offW offA jIdx nIdx cont).eval g wit env =
      cont.eval g (pairWord ((g.drop ow).take (m.eval n)) ((g.drop oa).take j)) env := by
  set M := m.eval n
  set pwBnd : PolyBound := (m.mul (PolyBound.const 2)).add (PolyBound.idPlusOne.add qCount)
  have hBnd : 2 * M + 1 + j ≤ pwBnd.eval (g.length + wit.length) := by
    have h1 := pwBnd.eval_mono (show n ≤ g.length + wit.length by omega)
    have h2 := PolyBound.eval_add_ge (m.mul (PolyBound.const 2)) (PolyBound.idPlusOne.add qCount) n
    have h3 := PolyBound.eval_add_ge PolyBound.idPlusOne qCount n
    rw [PolyBound.eval_mul_eq, PolyBound.eval_const] at h2
    rw [PolyBound.eval_idPlusOne] at h3
    dsimp only [M, pwBnd] at h1 ⊢
    omega
  simp only [mkPairFromInProg, WordProg.eval, NatExpr.eval]
  apply congrArg (fun w' => cont.eval g w' env)
  have hlenW : ((g.drop ow).take M).length = M := by simp; omega
  have hlenA : ((g.drop oa).take j).length = j := by simp; omega
  apply List.ext_getElem
  · simp only [List.length_ofFn, pairWord, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil, hlenW, hlenA, hn, hj]
    dsimp only [M, pwBnd] at hBnd ⊢
    omega
  · intro k hk1 _
    simp only [List.length_ofFn, hn, hj] at hk1
    have hkLt : k < 2 * M + 1 + j := by
      dsimp only [M, pwBnd] at hBnd hk1 ⊢; omega
    rw [List.getElem_ofFn]
    change (if (!decide (m.eval ((k :: env).getD (nIdx + 1) 0) ≤ (k :: env).getD 0 0)) = true then true
      else if decide ((k :: env).getD 0 0 = m.eval ((k :: env).getD (nIdx + 1) 0)) = true then false
      else if (!decide (2 * m.eval ((k :: env).getD (nIdx + 1) 0) + 1 ≤ (k :: env).getD 0 0)) = true then
        g.getD (offW.eval g wit (k :: env) +
          ((k :: env).getD 0 0 - (m.eval ((k :: env).getD (nIdx + 1) 0) + 1))) false
      else
        g.getD (offA.eval g wit (k :: env) +
          ((k :: env).getD 0 0 - (2 * m.eval ((k :: env).getD (nIdx + 1) 0) + 1))) false) = _
    simp only [List.getD_cons_zero, List.getD_cons_succ, hn, how k, hoa k, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    have hget := getD_pairWord ((g.drop ow).take M) ((g.drop oa).take j) k
    have hkPair : k < (pairWord ((g.drop ow).take M) ((g.drop oa).take j)).length := by
      simp [pairWord, hlenW, hlenA]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkPair, Option.getD_some,
      hlenW] at hget
    rw [hget]
    change (if ¬M ≤ k then true
      else if k = M then false
      else if ¬2 * M + 1 ≤ k then g.getD (ow + (k - (M + 1))) false
      else g.getD (oa + (k - (2 * M + 1))) false) = _
    by_cases h1 : k < M
    · simp [h1, show ¬ M ≤ k by omega]
    · by_cases h2 : k = M
      · subst h2; simp
      · by_cases h3 : k < 2 * M + 1
        · have hlt : k - (M + 1) < M := by omega
          simp only [show M ≤ k by omega, not_true_eq_false, ↓reduceIte, h2,
            show ¬ (2 * M + 1 ≤ k) by omega, h1, h3]
          simp [List.getD_eq_getElem?_getD, hlt, List.getElem?_drop]
        · simp only [show M ≤ k by omega, not_true_eq_false, ↓reduceIte, h2,
            show 2 * M + 1 ≤ k by omega, h1, h3]
          have hlt : k - (2 * M + 1) < j := by omega
          simp [List.getD_eq_getElem?_getD, hlt, List.getElem?_drop]

/-- Extract `(z, w, a, j)` from prefix of `g` (offset `1`), compute `u_j = M.queryAt z w (a.take j)`,
and run `body` with `in = u_j`, `wit = g`, and `env = [u_j.length, j, n]`. -/
def withQueryWord (M : OracleWordProg) (m : PolyBound) (body : WordProg) : WordProg :=
  let offW1 : NatExpr := .add (.const 1) (.var 2)
  let offA1 : NatExpr := .add (.const 1) (.add (.var 2) (.poly m (.var 2)))
  let offW2 : NatExpr := .add (.const 1) (.var 3)
  let offA2 : NatExpr := .add (.const 1) (.add (.var 3) (.poly m (.var 3)))
  .withEnv1 .inLen
    (.swapWords
      (.buildWit M.queryCount (.poly M.queryCount (.var 0))
        (.inBit (.add (.const 1) (.add (.var 1) (.add (.poly m (.var 1))
          (.add (.poly M.queryCount (.var 1)) (.var 0))))))
        (.letNat (.firstFalseWit (.const 0))
          (mkPairFromInProg m M.queryCount offW1 offA1 0 1
            (.buildWit M.queryLen (.poly M.queryLen (.var 1))
              (.subSlice (.const 1) (.var 2) (.const 0) .witLen
                (.withEnv1 (.var 0) M.queryInBounds))
              (.letNat (.firstFalseWit (.const 0))
                (mkPairFromInProg m M.queryCount offW2 offA2 1 2
                  (.buildWit M.queryLen (.var 0)
                    (.subSlice (.const 1) (.var 3) (.const 0) .witLen
                      (.withEnv1 (.var 0) M.queryBit))
                    (.swapWords body)))))))))

/-- Exact semantics of `withQueryWord`. -/
theorem eval_withQueryWord (M : OracleWordProg) (m : PolyBound) (body : WordProg)
    (n : Nat) (g : Word) (env : List Nat)
    (hgLen : 1 + n + m.eval n + 2 * M.queryCount.eval n ≤ g.length) :
    let z := (g.drop 1).take n
    let w := (g.drop (1 + n)).take (m.eval n)
    let a := (g.drop (1 + n + m.eval n)).take (M.queryCount.eval n)
    let j := firstFalseIdx ((g.drop (1 + n + m.eval n + M.queryCount.eval n)).take
      (M.queryCount.eval n))
    let u := M.queryAt z w (a.take j)
    (withQueryWord M m body).eval (List.replicate n true) g env =
      body.eval u g [u.length, j, n] := by
  intro z w a j u
  set Mm := m.eval n
  set Q := M.queryCount.eval n
  set R := M.queryLen.eval n
  have hzLen : z.length = n := by simp [z]; omega
  have hffLe : ∀ l : Word, firstFalseIdx l ≤ l.length := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons b bs ih =>
        cases b with
        | false => simp [firstFalseIdx]
        | true => simp [firstFalseIdx]; omega
  have hjLe : j ≤ M.queryCount.eval n := by
    have h1 := hffLe ((g.drop (1 + n + Mm + Q)).take Q)
    simp only [List.length_take] at h1
    exact le_trans h1 (Nat.min_le_left _ _)
  have haTake : a.take j = (g.drop (1 + n + Mm)).take j := by
    simp [a, List.take_take, Nat.min_eq_left hjLe, Mm]
  unfold withQueryWord
  simp only [WordProg.eval, NatExpr.eval]
  have hlenRep : (List.replicate n true).length = n := List.length_replicate
  have hminQ : min (M.queryCount.eval (g.length + (List.replicate n true).length))
      (M.queryCount.eval ([((List.replicate n true).length)].getD 0 0)) = M.queryCount.eval n := by
    simp only [hlenRep, List.getD_cons_zero]
    have := M.queryCount.eval_mono (show n ≤ g.length + n by omega)
    omega
  have hjU : (List.ofFn fun k :
        Fin (min (M.queryCount.eval (g.length + (List.replicate n true).length))
          (M.queryCount.eval ([((List.replicate n true).length)].getD 0 0))) =>
      g.getD (1 + (([k.val, (List.replicate n true).length].getD 1 0) +
        (m.eval ([k.val, (List.replicate n true).length].getD 1 0) +
        (M.queryCount.eval ([k.val, (List.replicate n true).length].getD 1 0) +
          ([k.val, (List.replicate n true).length].getD 0 0))))) false) =
      (g.drop (1 + n + Mm + Q)).take Q := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hminQ]; simp [Q]; omega
    · intro k hk1 _
      have hkQ : k < Q := by rw [List.length_ofFn, hminQ] at hk1; exact hk1
      rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
      have hev : (1 + (([k, (List.replicate n true).length].getD 1 0) +
          (m.eval ([k, (List.replicate n true).length].getD 1 0) +
          (M.queryCount.eval ([k, (List.replicate n true).length].getD 1 0) +
            ([k, (List.replicate n true).length].getD 0 0))))) = 1 + n + Mm + Q + k := by
        simp only [hlenRep, List.getD_cons_succ, List.getD_cons_zero]
        dsimp only [Mm, Q]; omega
      change g.getD (1 + (([k, (List.replicate n true).length].getD 1 0) +
        (m.eval ([k, (List.replicate n true).length].getD 1 0) +
        (M.queryCount.eval ([k, (List.replicate n true).length].getD 1 0) +
          ([k, (List.replicate n true).length].getD 0 0))))) false = _
      rw [hev, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show 1 + n + Mm + Q + k < g.length by omega), Option.getD_some]
  rw [hjU, List.drop_zero, hlenRep]
  have hpw1 := eval_mkPairFromInProg m M.queryCount (.add (.const 1) (.var 2))
    (.add (.const 1) (.add (.var 2) (.poly m (.var 2)))) 0 1
    (.buildWit M.queryLen (.poly M.queryLen (.var 1))
      (.subSlice (.const 1) (.var 2) (.const 0) .witLen (.withEnv1 (.var 0) M.queryInBounds))
      (.letNat (.firstFalseWit (.const 0))
        (mkPairFromInProg m M.queryCount (.add (.const 1) (.var 3))
          (.add (.const 1) (.add (.var 3) (.poly m (.var 3)))) 1 2
          (.buildWit M.queryLen (.var 0)
            (.subSlice (.const 1) (.var 3) (.const 0) .witLen (.withEnv1 (.var 0) M.queryBit))
            (.swapWords body)))))
    g ((g.drop (1 + n + Mm + Q)).take Q) [j, n] n j rfl rfl hjLe (by omega)
    (1 + n) (1 + n + Mm) (fun _ => rfl)
    (fun _ => by simp only [NatExpr.eval, List.getD_cons_succ, List.getD_cons_zero, Mm]; omega)
    (by omega) (by omega)
  change (mkPairFromInProg m M.queryCount _ _ 0 1 _).eval g
    ((g.drop (1 + n + Mm + Q)).take Q) [j, n] = _
  rw [hpw1, ← haTake]
  simp only [WordProg.eval, NatExpr.eval]
  have hminR : min (M.queryLen.eval (g.length + (pairWord w (a.take j)).length))
      (M.queryLen.eval ([j, n].getD 1 0)) = R := by
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    have := M.queryLen.eval_mono (show n ≤ g.length + (pairWord w (a.take j)).length by omega)
    dsimp only [R]; omega
  have hqlenVec : (List.ofFn fun k :
        Fin (min (M.queryLen.eval (g.length + (pairWord w (a.take j)).length))
          (M.queryLen.eval ([j, n].getD 1 0))) =>
      M.queryInBounds.eval ((g.drop 1).take ([k.val, j, n].getD 2 0))
        (((pairWord w (a.take j)).drop 0).take (pairWord w (a.take j)).length)
        [[k.val, j, n].getD 0 0]) =
      List.ofFn fun k : Fin R => M.queryInBounds.eval z (pairWord w (a.take j)) [k.val] := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_ofFn, hminR]
    · intro k _ _
      rw [List.getElem_ofFn, List.getElem_ofFn]
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_zero, List.take_length, z]
  rw [hqlenVec, List.drop_zero]
  have hqlen : firstFalseIdx (List.ofFn fun k : Fin R =>
      M.queryInBounds.eval z (pairWord w (a.take j)) [k.val]) = u.length := by
    have h1 := length_takeWhile_range_eq_firstFalseIdx R
      (fun k => M.queryInBounds.eval z (pairWord w (a.take j)) [k])
    simp only [u, OracleWordProg.queryAt, hzLen, List.length_ofFn, R]
    exact h1.symm
  rw [hqlen]
  have hpw2 := eval_mkPairFromInProg m M.queryCount (.add (.const 1) (.var 3))
    (.add (.const 1) (.add (.var 3) (.poly m (.var 3)))) 1 2
    (.buildWit M.queryLen (.var 0)
      (.subSlice (.const 1) (.var 3) (.const 0) .witLen (.withEnv1 (.var 0) M.queryBit))
      (.swapWords body))
    g (List.ofFn fun k : Fin R =>
      M.queryInBounds.eval z (pairWord w (a.take j)) [k.val])
    [u.length, j, n] n j rfl rfl hjLe (by omega)
    (1 + n) (1 + n + Mm) (fun _ => rfl)
    (fun _ => by simp only [NatExpr.eval, List.getD_cons_succ, List.getD_cons_zero, Mm]; omega)
    (by omega) (by omega)
  rw [hpw2, ← haTake]
  simp only [WordProg.eval, NatExpr.eval]
  have huLe : u.length ≤ R := by
    have := M.queryAt_length_le z w (a.take j)
    simpa [u, hzLen, R] using this
  have hminU : min (M.queryLen.eval (g.length + (pairWord w (a.take j)).length))
      ([u.length, j, n].getD 0 0) = u.length := by
    simp only [List.getD_cons_zero]
    have := M.queryLen.eval_mono (show n ≤ g.length + (pairWord w (a.take j)).length by omega)
    dsimp only [R] at huLe; omega
  have huEq : (List.ofFn fun k :
        Fin (min (M.queryLen.eval (g.length + (pairWord w (a.take j)).length))
          ([u.length, j, n].getD 0 0)) =>
      M.queryBit.eval ((g.drop 1).take ([k.val, u.length, j, n].getD 3 0))
        (((pairWord w (a.take j)).drop 0).take (pairWord w (a.take j)).length)
        [[k.val, u.length, j, n].getD 0 0]) = u := by
    apply List.ext_getElem
    · rw [List.length_ofFn, hminU]
    · intro k hk1 _
      rw [List.length_ofFn, hminU] at hk1
      rw [List.getElem_ofFn]
      simp only [List.getD_cons_succ, List.getD_cons_zero, List.drop_zero, List.take_length]
      change M.queryBit.eval z (pairWord w (a.take j)) [k] = u[k]
      simp only [u, OracleWordProg.queryAt, List.getElem_ofFn]
  rw [huEq]

private def ppSimPpref (M : OracleWordProg) (m : PolyBound) : PolyBound :=
  ((PolyBound.idPlusOne.add (PolyBound.const 1)).add m).add (M.queryCount.add M.queryCount)

private def ppSimWlay {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg) (m : PolyBound) :
    Fin (D + 3) → PolyBound := fun ℓ =>
  if h : ℓ.val ≤ D then
    (ppSimPpref M m).add ((CA.width ⟨ℓ.val, Nat.lt_succ_of_le h⟩).comp M.queryLen)
  else if ℓ.val = D + 1 then ppSimPpref M m
  else PolyBound.const 0

private def ppSimPrefEqProg (M : OracleWordProg) (m : PolyBound) (lenE offH : NatExpr) :
    WordProg :=
  WordProg.allRange (ppSimPpref M m) lenE
    (.neg (.xor (.witBit (.var 0)) (.witBit (.add (offH.shift 1) (.var 0)))))

private def ppSimFlagFalseEdge {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg)
    (m : PolyBound) (ℓ : Fin D) : WordProg :=
  let wHi := ppSimWlay CA M m ⟨ℓ.val + 1, by omega⟩
  let wLo := ppSimWlay CA M m ⟨ℓ.val, by omega⟩
  .letNat (.poly wHi .inLen)
    (.conj (.neg (.witBit (.const 0)))
      (.conj (.neg (.witBit (.var 0)))
        (.conj
          (WordProg.allRange PolyBound.idPlusOne (.add .inLen (.const 2))
            (.neg (.xor (.witBit (.var 0)) (.witBit (.add (.var 1) (.var 0))))))
          (WordProg.witAllFalse wLo (.add (.var 0) (.add .inLen (.const 2)))
            (.sub (.poly wLo .inLen) (.add .inLen (.const 2)))))))

private def ppSimFlagTrueEdge {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg)
    (m : PolyBound) (ℓ : Fin D) : WordProg :=
  let Ppref := ppSimPpref M m
  let R := M.queryLen
  let wHi := ppSimWlay CA M m ⟨ℓ.val + 1, by omega⟩
  let wLo := ppSimWlay CA M m ⟨ℓ.val, by omega⟩
  let swHi := CA.width ⟨ℓ.val + 1, by omega⟩
  let swLo := CA.width ⟨ℓ.val, by omega⟩
  .letNat (.poly wHi .inLen)
    (.conj (.witBit (.const 0))
      (.conj (.witBit (.var 0))
        (.conj
          (ppSimPrefEqProg M m (.poly Ppref .inLen) (.var 0))
          (withQueryWord M m
            (.conj
              (WordProg.witAllFalse wLo
                (.add (.poly wHi (.var 2)) (.add (.poly Ppref (.var 2)) (.poly swLo .inLen)))
                (.sub (.poly wLo (.var 2)) (.add (.poly Ppref (.var 2)) (.poly swLo .inLen))))
              (.buildWit ((swHi.comp R).add (swLo.comp R))
                (.add (.poly swHi .inLen) (.poly swLo .inLen))
                (.ite (.neg (.le (.poly swHi .inLen) (.var 0)))
                  (.witBit (.add (.poly Ppref (.var 3)) (.var 0)))
                  (.witBit (.add (.poly wHi (.var 3))
                    (.add (.poly Ppref (.var 3)) (.sub (.var 0) (.poly swHi .inLen))))))
                (.withUnaryLen (.withEnv0 (CA.edge ℓ)))))))))

private def ppSimLayerDGateActive (M : OracleWordProg) (m : PolyBound) : WordProg :=
  let Ppref := ppSimPpref M m
  let Q := M.queryCount
  .withEnv0
    (.conj
      (WordProg.witAllFalse Ppref
        (.add .inLen (.add (.poly m .inLen) (.poly Q .inLen)))
        (.sub .witLen (.add .inLen (.add (.poly m .inLen) (.poly Q .inLen)))))
      (.withEnv1 .inLen
        (.swapWords
          (.letNat (.poly Q (.var 0))
            (mkPairFromInProg m Q (.var 2) (.add (.var 2) (.poly m (.var 2))) 0 1
              (.subSlice (.const 0) (.var 1) (.const 0) .witLen
                (.withEnv0 M.finalize)))))))

private def ppSimLayerDEdge {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg)
    (m : PolyBound) : WordProg :=
  let Ppref := ppSimPpref M m
  let Q := M.queryCount
  let wD := ppSimWlay CA M m ⟨D, by omega⟩
  .letNat (.poly Ppref .inLen)
    (.conj
      (.subSlice (.const 0) .inLen (.const 0) (.var 0) (ppSimLayerDGateActive M m))
      (.ite (.neg (.witBit (.var 0)))
        (.letNat (.firstFalseWit (.add (.var 0) (.const 2)))
          (.conj (.neg (.le .inLen (.var 0)))
            (.conj
              (WordProg.witAllFalse wD
                (.add (.add (.var 1) (.const 2)) (.var 0))
                (.sub (.poly wD .inLen) (.add (.const 2) (.var 0))))
              (.neg (.xor (.witBit (.add (.var 1) (.const 1))) (.witBit (.var 0)))))))
        (.conj
          (WordProg.allRange Ppref (.add .inLen (.add (.poly m .inLen) (.poly Q .inLen)))
            (.neg (.xor (.witBit (.var 0))
              (.witBit (.add (.add (.var 1) (.const 1)) (.var 0))))))
          (.letNat (.firstFalseWit (.add (.var 0)
              (.add (.const 1) (.add .inLen (.add (.poly m .inLen) (.poly Q .inLen))))))
            (.conj (.neg (.le (.poly Q .inLen) (.var 0)))
              (WordProg.witAllFalse wD
                (.add (.var 1) (.add (.const 1)
                  (.add .inLen (.add (.poly m .inLen) (.add (.poly Q .inLen) (.var 0))))))
                (.sub (.poly wD .inLen) (.add (.const 1)
                  (.add .inLen (.add (.poly m .inLen) (.add (.poly Q .inLen) (.var 0))))))))))))

private def ppOracleSimCircuit {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg)
    (m : PolyBound) : UniformExpTC0 (D + 2) :=
  let Ppref := ppSimPpref M m
  let R := M.queryLen
  let Wlay := ppSimWlay CA M m
  { width := Wlay
    leafKind := .neg (.witBit (.const 0))
    leafVal := .ite (.witBit (.const 0))
      (withQueryWord M m
        (let rawLeaf :=
          .subSlice (.const 0) .inLen (.poly Ppref (.var 2))
            (.poly (CA.width ⟨0, Nat.zero_lt_succ D⟩) .inLen)
            (.withEnv0 CA.evalLeafProgClean)
         if D = 0 then
           .xor (.witBit (.add (.const 1) (.add (.var 2) (.add (.poly m (.var 2)) (.var 1)))))
             rawLeaf
         else rawLeaf))
      (.witBit (.const 1))
    leafIdxBit := .witBit (.add (.const 2) (.sub .witLen (.poly (Wlay ⟨0, by omega⟩) .inLen)))
    edge := fun ℓ =>
      if h : ℓ.val < D then
        .ite (.witBit (.const 0))
          (ppSimFlagTrueEdge CA M m ⟨ℓ.val, h⟩)
          (ppSimFlagFalseEdge CA M m ⟨ℓ.val, h⟩)
      else if ℓ.val = D then ppSimLayerDEdge CA M m
      else .const true
    threshBit := fun ℓ =>
      if h : ℓ.val < D then
        let wHi := Wlay ⟨ℓ.val + 1, by omega⟩
        let wLo := Wlay ⟨ℓ.val, by omega⟩
        let swHi := CA.width ⟨ℓ.val + 1, by omega⟩
        let swLo := CA.width ⟨ℓ.val, by omega⟩
        .ite (.witBit (.const 0))
          (withQueryWord M m
            (.letNat (.sub .witLen (.poly wHi (.var 2)))
              (.letNat (.sub (.poly wLo (.var 3)) (.poly swLo .inLen))
                (.ite (.neg (.le (.var 0) (.var 1)))
                  (.const false)
                  (.buildWit ((swHi.comp R).add (Wlay ⟨ℓ.val, by omega⟩))
                    (.add (.poly swHi .inLen) (.sub (.var 1) (.var 0)))
                    (.ite (.neg (.le (.poly swHi .inLen) (.var 0)))
                      (.witBit (.add (.poly Ppref (.var 5)) (.var 0)))
                      (.const true))
                    (.withUnaryLen (.withEnv0 (CA.threshBit ⟨ℓ.val, h⟩))))))))
          (.eq (.sub .witLen (.poly wHi .inLen)) (.poly wLo .inLen))
      else if ℓ.val = D then
        .eq (.sub .witLen (.poly Ppref .inLen)) (.poly (Wlay ⟨D, by omega⟩) .inLen)
      else
        strictMajThreshProg (.poly Ppref .inLen) (.poly m .inLen) .witLen
    gateNeg := fun ℓ =>
      if h : ℓ.val < D then
        let swHi := CA.width ⟨ℓ.val + 1, by omega⟩
        .ite (.witBit (.const 0))
          (withQueryWord M m
            (let rawNeg :=
              .subSlice (.const 0) .inLen (.poly Ppref (.var 2)) (.poly swHi .inLen)
                (.withUnaryLen (.withEnv0 (CA.gateNeg ⟨ℓ.val, h⟩)))
             if ℓ.val + 1 = D then
               .xor (.witBit (.add (.const 1) (.add (.var 2) (.add (.poly m (.var 2)) (.var 1)))))
                 rawNeg
             else rawNeg))
          (.const false)
      else if ℓ.val = D then ppSimLayerDGateActive M m
      else .const false }

private theorem ppSimPpref_ge (M : OracleWordProg) (m : PolyBound) (n : Nat) :
    2 + n + m.eval n + 2 * M.queryCount.eval n ≤ (ppSimPpref M m).eval n := by
  have h1 := PolyBound.eval_add_ge ((PolyBound.idPlusOne.add (PolyBound.const 1)).add m)
    (M.queryCount.add M.queryCount) n
  have h2 := PolyBound.eval_add_ge (PolyBound.idPlusOne.add (PolyBound.const 1)) m n
  have h2' := PolyBound.eval_add_ge PolyBound.idPlusOne (PolyBound.const 1) n
  have h3 := PolyBound.eval_add_ge M.queryCount M.queryCount n
  rw [PolyBound.eval_idPlusOne, PolyBound.eval_const] at h2'
  dsimp only [ppSimPpref]
  omega

private theorem ppSimWlay_ge {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg) (m : PolyBound)
    (n : Nat) (ℓ : Nat) (hℓ : ℓ ≤ D) :
    (ppSimPpref M m).eval n + (CA.width ⟨ℓ, Nat.lt_succ_of_le hℓ⟩).eval (M.queryLen.eval n) ≤
      (ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n := by
  simp only [ppSimWlay, hℓ, ↓reduceDIte]
  have h1 := PolyBound.eval_add_ge (ppSimPpref M m)
    ((CA.width ⟨ℓ, Nat.lt_succ_of_le hℓ⟩).comp M.queryLen) n
  have h2 := PolyBound.eval_comp_ge (CA.width ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) M.queryLen n
  omega

private theorem ppSim_evalLayer_flagFalse {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg)
    (m : PolyBound) (x : Word) :
    let C := ppOracleSimCircuit CA M m
    let n := x.length
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ D) (g : Fin (2 ^ (ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n)),
      let gW := bitsOfFin ((ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n) g
      gW.getD 0 false = false →
      C.evalLayer x ℓ (by omega) g =
        let idx := firstFalseIdx ((gW.drop 2).take n)
        if gW.getD 1 false then !x.getD idx false else x.getD idx false := by
  intro C n ℓ
  let Ppref := ppSimPpref M m
  let Wlay := ppSimWlay CA M m
  let Kp := Ppref.eval n
  have hKp : 2 + n + m.eval n + 2 * M.queryCount.eval n ≤ Kp := ppSimPpref_ge M m n
  have hWlayLe : ∀ (k : Nat) (hk : k ≤ D),
      Kp + (CA.width ⟨k, Nat.lt_succ_of_le hk⟩).eval (M.queryLen.eval n) ≤
        (Wlay ⟨k, by omega⟩).eval n := ppSimWlay_ge CA M m n
  induction ℓ with
  | zero =>
      intro hℓ g gW hg0
      have hgLen : gW.length = (Wlay ⟨0, by omega⟩).eval n := bitsOfFin_length _ _
      have hgGe : n + 2 ≤ gW.length := by have := hWlayLe 0 (Nat.zero_le D); omega
      have hidx : (List.ofFn fun k : Fin n =>
          (gW ++ List.replicate k.val true).getD
            (2 + ((gW ++ List.replicate k.val true).length -
              (Wlay ⟨0, by omega⟩).eval (List.replicate n true).length)) false) =
          (gW.drop 2).take n := by
        apply List.ext_getElem
        · simp; omega
        · intro k hk1 _
          simp only [List.length_ofFn] at hk1
          rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop]
          have hpos : 2 + ((gW ++ List.replicate k true).length -
              (Wlay ⟨0, by omega⟩).eval (List.replicate n true).length) = 2 + k := by
            simp [hgLen]
          rw [hpos]
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show 2 + k < (gW ++ List.replicate k true).length by
              simp; omega),
            Option.getD_some, List.getElem_append_left (show 2 + k < gW.length by omega)]
      have hidx' := congrArg firstFalseIdx hidx
      change LeafLit.eval x (if (C.leafKind.eval0 (List.replicate n true) gW) then
        if (C.leafVal.eval0 (List.replicate n true) gW) then
          LeafLit.negInput (firstFalseIdx (List.ofFn fun k : Fin n =>
            C.leafIdxBit.eval0 (List.replicate n true) (gW ++ List.replicate k.val true)))
        else
          LeafLit.input (firstFalseIdx (List.ofFn fun k : Fin n =>
            C.leafIdxBit.eval0 (List.replicate n true) (gW ++ List.replicate k.val true)))
        else LeafLit.const (C.leafVal.eval0 (List.replicate n true) gW)) = _
      simp only [C, ppOracleSimCircuit, WordProg.eval0, WordProg.eval, NatExpr.eval, hg0,
        Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      change LeafLit.eval x (if gW.getD 1 false = true then
          LeafLit.negInput (firstFalseIdx (List.ofFn fun k : Fin n =>
            (gW ++ List.replicate k.val true).getD
              (2 + ((gW ++ List.replicate k.val true).length -
                (Wlay ⟨0, by omega⟩).eval (List.replicate n true).length)) false))
        else
          LeafLit.input (firstFalseIdx (List.ofFn fun k : Fin n =>
            (gW ++ List.replicate k.val true).getD
              (2 + ((gW ++ List.replicate k.val true).length -
                (Wlay ⟨0, by omega⟩).eval (List.replicate n true).length)) false))) = _
      rw [hidx']
      cases gW.getD 1 false <;> rfl
  | succ ℓ ih =>
      intro hℓ g gW hg0
      have hℓD : ℓ < D := by omega
      set KHi := (Wlay ⟨ℓ + 1, by omega⟩).eval n
      set KLo := (Wlay ⟨ℓ, by omega⟩).eval n
      have hgLen : gW.length = KHi := bitsOfFin_length _ _
      have hKLoGe : n + 2 ≤ KLo := by have := hWlayLe ℓ (by omega); omega
      have hKHiGe : n + 2 ≤ KHi := by have := hWlayLe (ℓ + 1) hℓ; omega
      have hgn : (C.gateNeg ⟨ℓ, by omega⟩).eval0 (List.replicate n true) gW = false := by
        dsimp only [C, ppOracleSimCircuit]
        simp only [hℓD, ↓reduceDIte, WordProg.eval0, WordProg.eval, NatExpr.eval, hg0,
          Bool.false_eq_true, ↓reduceIte]
      have hth1 : C.thresh ⟨ℓ, by omega⟩ n gW = 1 := by
        rw [← natOfBitsMSB_unit_one KLo]
        dsimp only [UniformExpTC0.thresh]
        congr 1
        apply List.ext_getElem
        · simp [C, ppOracleSimCircuit, KLo, Wlay]
        · intro k _ _
          have hg0' : (gW ++ List.replicate k true).getD 0 false = false := by
            rw [getD_append_left_of_lt (by omega), hg0]
          dsimp only [C, ppOracleSimCircuit]
          simp only [List.getElem_ofFn, hℓD, ↓reduceDIte, WordProg.eval0,
            WordProg.eval, NatExpr.eval, hg0', Bool.false_eq_true, ↓reduceIte, List.length_append,
            List.length_replicate, hgLen]
          have hsub : KHi + k - KHi = k := by omega
          exact congrArg (fun a => decide (a = KLo)) hsub
      let hTargetW : Word := gW.take (n + 2) ++ List.replicate (KLo - (n + 2)) false
      have hTargetLen : hTargetW.length = KLo := by simp [hTargetW, hgLen]; omega
      let hTarget : Fin (2 ^ KLo) := ⟨natOfBits hTargetW, hTargetLen ▸ natOfBits_lt hTargetW⟩
      have hbitsT : bitsOfFin KLo hTarget = hTargetW := bitsOfFin_natOfBits_eq hTargetW hTargetLen
      have hEdgeIff : ∀ h : Fin (2 ^ KLo),
          (C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) = true ↔
            h = hTarget := by
        intro h
        let hW := bitsOfFin KLo h
        have hhLen : hW.length = KLo := bitsOfFin_length _ _
        have hg0' : (gW ++ hW).getD 0 false = false := by
          rw [getD_append_left_of_lt (by omega), hg0]
        have hgh0 : (gW ++ hW).getD KHi false = hW.getD 0 false := by
          rw [getD_append_right_of_le (by omega), hgLen, Nat.sub_self]
        have hKHiEq : (ppSimWlay CA M m ⟨ℓ + 1, by omega⟩).eval n = KHi := rfl
        have hKLoEq : (ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n = KLo := rfl
        change (C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ hW) = true ↔ _
        simp only [C, ppOracleSimCircuit, hℓD, ↓reduceDIte, ppSimFlagFalseEdge, WordProg.eval0,
          WordProg.eval, NatExpr.eval, hg0', Bool.false_eq_true, ↓reduceIte, List.length_replicate,
          List.getD_cons_zero, hKHiEq, Bool.and_eq_true, Bool.not_eq_true', hgh0]
        have hAllBnd : n + 2 ≤ PolyBound.idPlusOne.eval (n + (gW ++ hW).length) := by
          rw [PolyBound.eval_idPlusOne]; simp [hgLen, hhLen]; omega
        have hWfBnd : KLo - (n + 2) ≤ (Wlay ⟨ℓ, by omega⟩).eval (n + (gW ++ hW).length) := by
          have := (Wlay ⟨ℓ, by omega⟩).eval_mono (show n ≤ n + (gW ++ hW).length by omega)
          dsimp only [KLo, Wlay] at this ⊢; omega
        rw [WordProg.eval_allRange,
          WordProg.eval_witAllFalse _ _ _ _ _ _
            (by simpa [NatExpr.eval, List.length_replicate, hKLoEq] using hWfBnd)]
        constructor
        · rintro ⟨_, _, hpref, htail⟩
          apply bitsOfFin_inj
          rw [hbitsT]
          apply List.ext_getElem
          · rw [hhLen, hTargetLen]
          · intro i hi1 _
            by_cases hi : i < n + 2
            · have hp := hpref i (by simpa [List.length_replicate] using lt_of_lt_of_le hi hAllBnd)
                (by simpa [NatExpr.eval, List.length_replicate] using hi)
              simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
                Bool.not_eq_true'] at hp
              have hl : (gW ++ hW).getD i false = gW.getD i false := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (show i < gW.length by omega)]
              have hr : (gW ++ hW).getD (KHi + i) false = hW.getD i false := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (show gW.length ≤ KHi + i by omega), hgLen]
              rw [hl, hr] at hp
              have heq : gW.getD i false = hW.getD i false := by
                simpa [List.getD_eq_getElem?_getD] using hp
              simp only [hTargetW, List.getElem_append_left (show i < (gW.take (n + 2)).length by
                simp [hgLen]; omega), List.getElem_take]
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show i < gW.length by omega),
                List.getElem?_eq_getElem (show i < hW.length by omega), Option.getD_some] at heq
              exact heq.symm
            · have ht := htail (i - (n + 2))
                (by simpa [NatExpr.eval, List.length_replicate, hKLoEq] using
                  show i - (n + 2) < KLo - (n + 2) by omega)
              simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero] at ht
              have hpos : KHi + (n + 2) + (i - (n + 2)) = KHi + i := by omega
              rw [hpos] at ht
              simp only [List.getD_eq_getElem?_getD,
                List.getElem?_append_right (show gW.length ≤ KHi + i by omega), hgLen,
                Nat.add_sub_cancel_left, List.getElem?_eq_getElem (show i < hW.length by omega),
                Option.getD_some] at ht
              simp only [hTargetW, List.getElem_append_right (show (gW.take (n + 2)).length ≤ i by
                simp [hgLen]; omega), List.getElem_replicate]
              exact ht
        · intro heq
          subst heq
          refine ⟨trivial, ?_, ?_, ?_⟩
          · change (bitsOfFin KLo hTarget).getD 0 false = false
            rw [hbitsT]
            rw [getD_append_left_of_lt (by simp [hgLen]; omega)]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
              show 0 < n + 2 by omega, ↓reduceIte]
            exact hg0
          · intro i _ hi
            simp only [NatExpr.eval, List.length_replicate] at hi
            simp only [WordProg.eval, NatExpr.eval, Bool.not_eq_true']
            change ((gW ++ bitsOfFin KLo hTarget).getD i false ^^
              (gW ++ bitsOfFin KLo hTarget).getD (KHi + i) false) = false
            rw [getD_append_left_of_lt (by omega), getD_append_right_of_le (by omega), hgLen,
              Nat.add_sub_cancel_left, hbitsT, getD_append_left_of_lt (by simp [hgLen]; omega)]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ↓reduceIte]
            cases gW[i]?.getD false <;> rfl
          · intro j hj
            simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero, hKLoEq] at hj ⊢
            rw [getD_append_right_of_le (by omega), hgLen]
            have hsub : KHi + (n + 2) + j - KHi = (n + 2) + j := by omega
            rw [hsub]
            dsimp only [hW]
            rw [hbitsT]
            dsimp only [hTargetW]
            rw [getD_append_right_of_le (by simp)]
            simp only [List.length_take, hgLen, Nat.min_eq_left hKHiGe, Nat.add_sub_cancel_left,
              List.getD_eq_getElem?_getD, List.getElem?_replicate, hj, ↓reduceIte, Option.getD_some]
      change Bool.xor ((C.gateNeg ⟨ℓ, by omega⟩).eval0 (List.replicate n true) gW)
        (decide (C.thresh ⟨ℓ, by omega⟩ n gW ≤
          (Finset.univ.filter fun h : Fin (2 ^ KLo) =>
            ((C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) &&
              C.evalLayer x ℓ (by omega) h) = true).card)) = _
      rw [hgn, hth1, Bool.false_xor]
      have hT0 : (bitsOfFin KLo hTarget).getD 0 false = false := by
        rw [hbitsT, getD_append_left_of_lt (by simp [hgLen]; omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
          show 0 < n + 2 by omega, ↓reduceIte]
        exact hg0
      have hTval := ih (by omega) hTarget hT0
      have hT1 : (bitsOfFin KLo hTarget).getD 1 false = gW.getD 1 false := by
        rw [hbitsT, getD_append_left_of_lt (by simp [hgLen]; omega)]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
          show 1 < n + 2 by omega, ↓reduceIte]
      have hT2 : ((bitsOfFin KLo hTarget).drop 2).take n = (gW.drop 2).take n := by
        apply List.ext_getElem
        · simp [hbitsT, hTargetLen, hgLen]; omega
        · intro k hk1 _
          simp only [List.length_take, List.length_drop, hbitsT, hTargetLen,
            Nat.min_eq_left (show n ≤ KLo - 2 by omega)] at hk1
          simp only [List.getElem_take, List.getElem_drop, hbitsT, hTargetW,
            List.getElem_append_left (show 2 + k < (gW.take (n + 2)).length by
              simp [hgLen]; omega), List.getElem_take]
      have hCard : (Finset.univ.filter fun h : Fin (2 ^ KLo) =>
          ((C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) &&
            C.evalLayer x ℓ (by omega) h) = true).card =
          if C.evalLayer x ℓ (by omega) hTarget = true then 1 else 0 := by
        cases hv : C.evalLayer x ℓ (by omega) hTarget with
        | false =>
            have hemp : (Finset.univ.filter fun h : Fin (2 ^ KLo) =>
                ((C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) &&
                  C.evalLayer x ℓ (by omega) h) = true) = ∅ := by
              ext h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                Finset.notMem_empty, iff_false]
              rintro ⟨he, hl⟩
              rw [(hEdgeIff h).mp he] at hl
              rw [hv] at hl; cases hl
            simp [hemp]
        | true =>
            have hsing : (Finset.univ.filter fun h : Fin (2 ^ KLo) =>
                ((C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) &&
                  C.evalLayer x ℓ (by omega) h) = true) = {hTarget} := by
              ext h
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
                Finset.mem_singleton]
              constructor
              · intro h1; exact (hEdgeIff h).mp h1.1
              · intro heq; subst heq; exact ⟨(hEdgeIff hTarget).mpr rfl, hv⟩
            simp [hsing]
      rw [hCard]
      dsimp only at hTval
      rw [hT1, hT2] at hTval
      rw [hTval]
      cases if gW.getD 1 false = true then !x.getD (firstFalseIdx ((gW.drop 2).take n)) false
        else x.getD (firstFalseIdx ((gW.drop 2).take n)) false <;> rfl

private theorem ppSim_evalLayer_flagTrue {D : Nat} (CA : UniformExpTC0 D) (M : OracleWordProg)
    (m : PolyBound) (x : Word) :
    let C := ppOracleSimCircuit CA M m
    let n := x.length
    let Mm := m.eval n
    let Qn := M.queryCount.eval n
    let Kp := (ppSimPpref M m).eval n
    ∀ (ℓ : Nat) (hℓ : ℓ ≤ D) (g : Fin (2 ^ (ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n))
      (z w a : Word) (j : Nat),
      let gW := bitsOfFin ((ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n) g
      let u := M.queryAt z w (a.take j)
      let sw := (CA.width ⟨ℓ, Nat.lt_succ_of_le hℓ⟩).eval u.length
      ∀ (subG : Fin (2 ^ sw)),
      (gW.drop 1).take n = z →
      (gW.drop (1 + n)).take Mm = w →
      (gW.drop (1 + n + Mm)).take Qn = a →
      firstFalseIdx ((gW.drop (1 + n + Mm + Qn)).take Qn) = j →
      gW.getD 0 false = true →
      j < Qn →
      bitsOfFin sw subG = (gW.drop Kp).take sw →
      gW.drop (Kp + sw) = List.replicate (gW.length - (Kp + sw)) false →
      C.evalLayer x ℓ (by omega) g =
        if ℓ = D then Bool.xor (a.getD j false) (CA.evalLayer u ℓ hℓ subG)
        else CA.evalLayer u ℓ hℓ subG := by
  intro C n Mm Qn Kp ℓ
  let Q := M.queryCount
  let R := M.queryLen
  let Rn := R.eval n
  let Ppref := ppSimPpref M m
  let Wlay := ppSimWlay CA M m
  have hKp : 2 + n + Mm + 2 * Qn ≤ Kp := ppSimPpref_ge M m n
  have hWlayLe : ∀ (k : Nat) (hk : k ≤ D),
      Kp + (CA.width ⟨k, Nat.lt_succ_of_le hk⟩).eval Rn ≤ (Wlay ⟨k, by omega⟩).eval n :=
    ppSimWlay_ge CA M m n
  induction ℓ with
  | zero =>
      intro hℓ g z w a j gW u sw subG hz hw ha hj hg0 hjLt hsub _
      have hgLen : gW.length = (Wlay ⟨0, by omega⟩).eval n := bitsOfFin_length _ _
      have hgGe : 1 + n + Mm + 2 * Qn ≤ gW.length := by have := hWlayLe 0 (Nat.zero_le D); omega
      have haj : gW.getD (1 + (n + (Mm + j))) false = a.getD j false := by
        rw [← ha]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hjLt, ↓reduceIte,
          List.getElem?_drop]
        congr 2; omega
      change LeafLit.eval x (if (C.leafKind.eval0 (List.replicate n true) gW) then
        if (C.leafVal.eval0 (List.replicate n true) gW) then
          LeafLit.negInput (firstFalseIdx (List.ofFn fun k : Fin n =>
            C.leafIdxBit.eval0 (List.replicate n true) (gW ++ List.replicate k.val true)))
        else
          LeafLit.input (firstFalseIdx (List.ofFn fun k : Fin n =>
            C.leafIdxBit.eval0 (List.replicate n true) (gW ++ List.replicate k.val true)))
        else LeafLit.const (C.leafVal.eval0 (List.replicate n true) gW)) = _
      simp only [C, ppOracleSimCircuit, WordProg.eval0, WordProg.eval, NatExpr.eval, hg0,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, LeafLit.eval]
      have hq := eval_withQueryWord M m
        (let rawLeaf :=
          .subSlice (.const 0) .inLen (.poly Ppref (.var 2))
            (.poly (CA.width ⟨0, Nat.zero_lt_succ D⟩) .inLen)
            (.withEnv0 CA.evalLeafProgClean)
         if D = 0 then
           .xor (.witBit (.add (.const 1) (.add (.var 2) (.add (.poly m (.var 2)) (.var 1)))))
             rawLeaf
         else rawLeaf)
        n gW [] hgGe
      dsimp only at hq
      rw [hz, hw, ha, hj] at hq
      rw [hq]
      by_cases hD0 : D = 0
      · simp only [hD0, ↓reduceIte, WordProg.eval, NatExpr.eval, List.drop_zero,
          List.take_length, List.getD_cons_succ, List.getD_cons_zero]
        have hleaf := CA.eval0_evalLeafProgClean u ((gW.drop Kp).take sw)
        change Bool.xor (gW.getD (1 + (n + (Mm + j))) false)
          (CA.evalLeafProgClean.eval0 u ((gW.drop Kp).take sw)) = _
        rw [haj, hleaf, ← hsub]; rfl
      · have h0neD : (0 : Nat) ≠ D := fun h => hD0 h.symm
        simp only [hD0, h0neD, ↓reduceIte, WordProg.eval, NatExpr.eval, List.drop_zero,
          List.take_length, List.getD_cons_succ, List.getD_cons_zero]
        have hleaf := CA.eval0_evalLeafProgClean u ((gW.drop Kp).take sw)
        change CA.evalLeafProgClean.eval0 u ((gW.drop Kp).take sw) = _
        rw [hleaf, ← hsub]; rfl
  | succ ℓ ih =>
      intro hℓ g z w a j gW u sw subG hz hw ha hj hg0 hjLt hsub _
      have hℓD : ℓ < D := by omega
      set KHi := (Wlay ⟨ℓ + 1, by omega⟩).eval n
      set KLo := (Wlay ⟨ℓ, by omega⟩).eval n
      set swLo := (CA.width ⟨ℓ, by omega⟩).eval u.length
      have hgLen : gW.length = KHi := bitsOfFin_length _ _
      have hgGe : 1 + n + Mm + 2 * Qn ≤ gW.length := by have := hWlayLe (ℓ + 1) hℓ; omega
      have hzL : z.length = n := by
        rw [← hz]; simp only [List.length_take, List.length_drop, hgLen]; omega
      have huLe : u.length ≤ Rn := by simpa [u, hzL, Rn] using M.queryAt_length_le z w (a.take j)
      have hswHiLe : sw ≤ (CA.width ⟨ℓ + 1, by omega⟩).eval Rn :=
        (CA.width ⟨ℓ + 1, by omega⟩).eval_mono huLe
      have hswLoLe : swLo ≤ (CA.width ⟨ℓ, by omega⟩).eval Rn :=
        (CA.width ⟨ℓ, by omega⟩).eval_mono huLe
      have hKHiGe : Kp + sw ≤ KHi := by have := hWlayLe (ℓ + 1) hℓ; omega
      have hKLoGe : Kp + swLo ≤ KLo := by have := hWlayLe ℓ (by omega); omega
      have hbitsSubG : bitsOfFin sw subG = (gW.drop Kp).take sw := hsub
      have hPrefSame : ∀ (ext : Word),
          ((gW ++ ext).drop 1).take n = z ∧
          ((gW ++ ext).drop (1 + n)).take Mm = w ∧
          ((gW ++ ext).drop (1 + n + Mm)).take Qn = a ∧
          firstFalseIdx (((gW ++ ext).drop (1 + n + Mm + Qn)).take Qn) = j := by
        intro ext
        have htk : ∀ d t, d + t ≤ gW.length → ((gW ++ ext).drop d).take t = (gW.drop d).take t := by
          intro d t hdt
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]
        exact ⟨(htk 1 n (by omega)).trans hz, (htk (1 + n) Mm (by omega)).trans hw,
          (htk (1 + n + Mm) Qn (by omega)).trans ha,
          (congrArg firstFalseIdx (htk (1 + n + Mm + Qn) Qn (by omega))).trans hj⟩
      have hgn : (C.gateNeg ⟨ℓ, by omega⟩).eval0 (List.replicate n true) gW =
          if ℓ + 1 = D then
            Bool.xor (a.getD j false)
              ((CA.gateNeg ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true) (bitsOfFin sw subG))
          else
            (CA.gateNeg ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true) (bitsOfFin sw subG) := by
        simp only [C, ppOracleSimCircuit, hℓD, ↓reduceDIte, WordProg.eval0, WordProg.eval,
          NatExpr.eval, hg0, ↓reduceIte]
        have hq := eval_withQueryWord M m
          (let rawNeg :=
            .subSlice (.const 0) .inLen (.poly Ppref (.var 2))
              (.poly (CA.width ⟨ℓ + 1, by omega⟩) .inLen)
              (.withUnaryLen (.withEnv0 (CA.gateNeg ⟨ℓ, hℓD⟩)))
           if ℓ + 1 = D then
             .xor (.witBit (.add (.const 1) (.add (.var 2) (.add (.poly m (.var 2)) (.var 1)))))
               rawNeg
           else rawNeg)
          n gW [] hgGe
        dsimp only at hq
        rw [hz, hw, ha, hj] at hq
        rw [hq]
        have haj : gW.getD (1 + (n + (Mm + j))) false = a.getD j false := by
          rw [← ha]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hjLt, ↓reduceIte,
            List.getElem?_drop]
          congr 2; omega
        split_ifs with htop
        · simp only [WordProg.eval, NatExpr.eval, List.drop_zero,
            List.take_length, List.getD_cons_zero, List.getD_cons_succ]
          change Bool.xor (gW.getD (1 + (n + (Mm + j))) false)
            ((CA.gateNeg ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true) ((gW.drop Kp).take sw)) = _
          rw [haj, ← hbitsSubG]; rfl
        · simp only [WordProg.eval, NatExpr.eval, List.drop_zero,
            List.take_length, List.getD_cons_zero, List.getD_cons_succ]
          change (CA.gateNeg ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true)
            ((gW.drop Kp).take sw) = _
          rw [← hbitsSubG]; rfl
      have hth : C.thresh ⟨ℓ, by omega⟩ n gW =
          CA.thresh ⟨ℓ, hℓD⟩ u.length (bitsOfFin sw subG) := by
        dsimp only [UniformExpTC0.thresh]
        rw [eq_comm, ← natOfBitsMSB_zeros_append (KLo - swLo), eq_comm]
        congr 1
        apply List.ext_getElem
        · simp only [List.length_ofFn, List.length_append, List.length_replicate,
            C, ppOracleSimCircuit, Fin.castSucc_mk]
          dsimp only [KLo, swLo, Wlay] at hKLoGe ⊢; omega
        · intro k hk1 _
          have hkLe : k ≤ KLo := by
            simp only [List.length_ofFn, C, ppOracleSimCircuit, Fin.castSucc_mk] at hk1
            dsimp only [KLo, Wlay] at hk1 ⊢; omega
          rw [List.getElem_ofFn]
          dsimp only
          have hg0' : (gW ++ List.replicate k true).getD 0 false = true := by
            rw [getD_append_left_of_lt (by omega), hg0]
          have hge' : 1 + n + Mm + 2 * Qn ≤ (gW ++ List.replicate k true).length := by simp; omega
          have hps := hPrefSame (List.replicate k true)
          change (C.threshBit ⟨ℓ, by omega⟩).eval0 (List.replicate n true)
            (gW ++ List.replicate k true) = _
          simp only [C, ppOracleSimCircuit, hℓD, ↓reduceDIte, WordProg.eval0, WordProg.eval,
            NatExpr.eval, hg0', ↓reduceIte]
          have hq := eval_withQueryWord M m
            (.letNat (.sub .witLen (.poly (Wlay ⟨ℓ + 1, by omega⟩) (.var 2)))
              (.letNat (.sub (.poly (Wlay ⟨ℓ, by omega⟩) (.var 3))
                  (.poly (CA.width ⟨ℓ, by omega⟩) .inLen))
                (.ite (.neg (.le (.var 0) (.var 1)))
                  (.const false)
                  (.buildWit (((CA.width ⟨ℓ + 1, by omega⟩).comp R).add (Wlay ⟨ℓ, by omega⟩))
                    (.add (.poly (CA.width ⟨ℓ + 1, by omega⟩) .inLen) (.sub (.var 1) (.var 0)))
                    (.ite (.neg (.le (.poly (CA.width ⟨ℓ + 1, by omega⟩) .inLen) (.var 0)))
                      (.witBit (.add (.poly Ppref (.var 5)) (.var 0)))
                      (.const true))
                    (.withUnaryLen (.withEnv0 (CA.threshBit ⟨ℓ, hℓD⟩)))))))
            n (gW ++ List.replicate k true) [] hge'
          dsimp only at hq
          rw [hps.1, hps.2.1, hps.2.2.1, hps.2.2.2] at hq
          change (withQueryWord M m _).eval (List.replicate n true)
            (gW ++ List.replicate k true) [] = _
          rw [hq]
          have hLk : (gW ++ List.replicate k true).length - KHi = k := by simp [hgLen]
          change (if (!decide (KLo - swLo ≤ (gW ++ List.replicate k true).length - KHi)) = true then
              false
            else
              (CA.threshBit ⟨ℓ, hℓD⟩).eval (List.replicate u.length true)
                (List.ofFn fun idx :
                  Fin (min ((((CA.width ⟨ℓ + 1, by omega⟩).comp R).add (Wlay ⟨ℓ, by omega⟩)).eval
                      (u.length + (gW ++ List.replicate k true).length))
                    (sw + ((gW ++ List.replicate k true).length - KHi - (KLo - swLo)))) =>
                  if (!decide (sw ≤ idx.val)) = true then
                    (gW ++ List.replicate k true).getD (Kp + idx.val) false
                  else true) []) = _
          by_cases hlt : k < KLo - swLo
          · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
            simp only [show ¬ KLo - swLo ≤ (gW ++ List.replicate k true).length - KHi by omega,
              decide_false, Bool.not_false, ↓reduceIte]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_replicate, List.getElem_ofFn,
              show KLo - swLo ≤ (gW ++ List.replicate k true).length - KHi by omega,
              decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hBndT : sw + ((gW ++ List.replicate k true).length - KHi - (KLo - swLo)) ≤
                (((CA.width ⟨ℓ + 1, by omega⟩).comp R).add (Wlay ⟨ℓ, by omega⟩)).eval
                  (u.length + (gW ++ List.replicate k true).length) := by
              have h1 := (((CA.width ⟨ℓ + 1, by omega⟩).comp R).add (Wlay ⟨ℓ, by omega⟩)).eval_mono
                (show n ≤ u.length + (gW ++ List.replicate k true).length by simp; omega)
              have h2 := PolyBound.eval_add_ge ((CA.width ⟨ℓ + 1, by omega⟩).comp R)
                (Wlay ⟨ℓ, by omega⟩) n
              have h3 := PolyBound.eval_comp_ge (CA.width ⟨ℓ + 1, by omega⟩) R n
              rw [hLk]; dsimp only [KLo, Rn] at hswHiLe h1 h2 h3 ⊢
              omega
            have hwEq : (List.ofFn fun idx :
                  Fin (min ((((CA.width ⟨ℓ + 1, by omega⟩).comp R).add (Wlay ⟨ℓ, by omega⟩)).eval
                      (u.length + (gW ++ List.replicate k true).length))
                    (sw + ((gW ++ List.replicate k true).length - KHi - (KLo - swLo)))) =>
                if (!decide (sw ≤ idx.val)) = true then
                  (gW ++ List.replicate k true).getD (Kp + idx.val) false
                else true) =
                bitsOfFin sw subG ++ List.replicate (k - (KLo - swLo)) true := by
              apply List.ext_getElem
              · rw [List.length_ofFn, Nat.min_eq_right hBndT, hLk]
                simp [bitsOfFin_length]
              · intro idx hidx1 _
                rw [List.length_ofFn, Nat.min_eq_right hBndT, hLk] at hidx1
                rw [List.getElem_ofFn]
                by_cases hlt2 : idx < sw
                · simp only [show ¬ sw ≤ idx by omega, decide_false, Bool.not_false, ↓reduceIte]
                  rw [getD_append_left_of_lt (by omega), List.getElem_append_left (by simp [hlt2])]
                  have hget : (bitsOfFin sw subG)[idx]'(by simp [hlt2]) = gW.getD (Kp + idx) false := by
                    have := congrArg (fun l => l.getD idx false) hbitsSubG
                    simp only [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show idx < (bitsOfFin sw subG).length by simp [hlt2]),
                      Option.getD_some, List.getElem?_take, hlt2, ↓reduceIte, List.getElem?_drop] at this
                    exact this
                  exact hget.symm
                · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
                  simp [show sw ≤ idx by omega]
            exact congrArg (fun ww => (CA.threshBit ⟨ℓ, hℓD⟩).eval (List.replicate u.length true) ww []) hwEq
      have hCard : (Finset.univ.filter fun h : Fin (2 ^ KLo) =>
          ((C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) &&
            C.evalLayer x ℓ (by omega) h) = true).card =
          (Finset.univ.filter fun sh : Fin (2 ^ swLo) =>
            ((CA.edge ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true)
              (bitsOfFin sw subG ++ bitsOfFin swLo sh) &&
              CA.evalLayer u ℓ (by omega) sh) = true).card := by
        have hEdgeChar : ∀ h : Fin (2 ^ KLo),
            let hW := bitsOfFin KLo h
            (C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ hW) = true ↔
              (hW.take Kp = gW.take Kp ∧
               hW.drop (Kp + swLo) = List.replicate (KLo - (Kp + swLo)) false ∧
               (CA.edge ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true)
                 (bitsOfFin sw subG ++ (hW.drop Kp).take swLo) = true) := by
          intro h hW
          have hhLen : hW.length = KLo := bitsOfFin_length _ _
          have hg0' : (gW ++ hW).getD 0 false = true := by
            rw [getD_append_left_of_lt (by omega), hg0]
          have hgh0 : (gW ++ hW).getD KHi false = hW.getD 0 false := by
            rw [getD_append_right_of_le (by omega), hgLen, Nat.sub_self]
          have hKHiEq : (ppSimWlay CA M m ⟨ℓ + 1, by omega⟩).eval n = KHi := rfl
          have hKLoEq : (ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n = KLo := rfl
          have hge' : 1 + n + Mm + 2 * Qn ≤ (gW ++ hW).length := by simp; omega
          have hps := hPrefSame hW
          change (C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ hW) = true ↔ _
          simp only [C, ppOracleSimCircuit, hℓD, ↓reduceDIte, ppSimFlagTrueEdge, ppSimPrefEqProg,
            NatExpr.shift, WordProg.eval0, WordProg.eval, NatExpr.eval, hg0', ↓reduceIte,
            List.length_replicate, List.getD_cons_zero, hKHiEq, Bool.and_eq_true, hgh0]
          have hPrefBnd : Kp ≤ Ppref.eval (n + (gW ++ hW).length) :=
            Ppref.eval_mono (show n ≤ n + (gW ++ hW).length by omega)
          have hPrefEq : (WordProg.allRange (ppSimPpref M m) (.poly (ppSimPpref M m) .inLen)
              (.neg (.xor (.witBit (.var 0)) (.witBit (.add (.var 1) (.var 0)))))).eval
              (List.replicate n true) (gW ++ hW) [KHi] = true ↔ hW.take Kp = gW.take Kp := by
            rw [WordProg.eval_allRange]
            simp only [WordProg.eval, NatExpr.eval, List.length_replicate, List.getD_cons_zero,
              List.getD_cons_succ, Bool.not_eq_true']
            constructor
            · intro hall
              apply List.ext_getElem
              · simp [hhLen, hgLen]; omega
              · intro i hi1 _
                simp only [List.length_take, hhLen, Nat.min_eq_left (show Kp ≤ KLo by omega)] at hi1
                have hi := hall i (lt_of_lt_of_le hi1 hPrefBnd) hi1
                have hl : (gW ++ hW).getD i false = gW.getD i false := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show i < gW.length by omega)]
                have hr : (gW ++ hW).getD (KHi + i) false = hW.getD i false := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (show gW.length ≤ KHi + i by omega), hgLen]
                rw [hl, hr] at hi
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show i < gW.length by omega),
                  List.getElem?_eq_getElem (show i < hW.length by omega), Option.getD_some] at hi
                simp only [List.getElem_take]
                exact (by simpa using hi : gW[i] = hW[i]).symm
            · intro heq i _ hi
              have hiKp : i < Kp := hi
              have hget := congrArg (fun l => l[i]?) heq
              simp only [List.getElem?_take, hiKp, ↓reduceIte,
                List.getElem?_eq_getElem (show i < gW.length by omega),
                List.getElem?_eq_getElem (show i < hW.length by omega)] at hget
              have hl : (gW ++ hW).getD i false = gW[i]'(by omega) := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (show i < gW.length by omega),
                  List.getElem?_eq_getElem (show i < gW.length by omega)]
              have hr : (gW ++ hW).getD (KHi + i) false = hW[i]'(by omega) := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (show gW.length ≤ KHi + i by omega), hgLen,
                  List.getElem?_eq_getElem (show i < hW.length by omega)]
              rw [hl, hr]
              have hval : hW[i]'(by omega) = gW[i]'(by omega) := Option.some.inj hget
              rw [hval]
              cases gW[i]'(by omega) <;> rfl
          rw [hPrefEq]
          have hq := eval_withQueryWord M m
            (.conj
              (WordProg.witAllFalse (Wlay ⟨ℓ, by omega⟩)
                (.add (.poly (Wlay ⟨ℓ + 1, by omega⟩) (.var 2))
                  (.add (.poly Ppref (.var 2)) (.poly (CA.width ⟨ℓ, by omega⟩) .inLen)))
                (.sub (.poly (Wlay ⟨ℓ, by omega⟩) (.var 2))
                  (.add (.poly Ppref (.var 2)) (.poly (CA.width ⟨ℓ, by omega⟩) .inLen))))
              (.buildWit (((CA.width ⟨ℓ + 1, by omega⟩).comp R).add
                  ((CA.width ⟨ℓ, by omega⟩).comp R))
                (.add (.poly (CA.width ⟨ℓ + 1, by omega⟩) .inLen)
                  (.poly (CA.width ⟨ℓ, by omega⟩) .inLen))
                (.ite (.neg (.le (.poly (CA.width ⟨ℓ + 1, by omega⟩) .inLen) (.var 0)))
                  (.witBit (.add (.poly Ppref (.var 3)) (.var 0)))
                  (.witBit (.add (.poly (Wlay ⟨ℓ + 1, by omega⟩) (.var 3))
                    (.add (.poly Ppref (.var 3))
                      (.sub (.var 0) (.poly (CA.width ⟨ℓ + 1, by omega⟩) .inLen))))))
                (.withUnaryLen (.withEnv0 (CA.edge ⟨ℓ, hℓD⟩)))))
            n (gW ++ hW) [KHi] hge'
          dsimp only at hq
          rw [hps.1, hps.2.1, hps.2.2.1, hps.2.2.2] at hq
          rw [hq]
          simp only [WordProg.eval, NatExpr.eval, Bool.and_eq_true]
          have hWfBnd : KLo - (Kp + swLo) ≤
              (Wlay ⟨ℓ, by omega⟩).eval (u.length + (gW ++ hW).length) := by
            have := (Wlay ⟨ℓ, by omega⟩).eval_mono (show n ≤ u.length + (gW ++ hW).length by simp; omega)
            dsimp only [KLo, Wlay] at this ⊢; omega
          have hTrailIff : (WordProg.witAllFalse (Wlay ⟨ℓ, by omega⟩)
              (.add (.poly (Wlay ⟨ℓ + 1, by omega⟩) (.var 2))
                (.add (.poly Ppref (.var 2)) (.poly (CA.width ⟨ℓ, by omega⟩) .inLen)))
              (.sub (.poly (Wlay ⟨ℓ, by omega⟩) (.var 2))
                (.add (.poly Ppref (.var 2)) (.poly (CA.width ⟨ℓ, by omega⟩) .inLen)))).eval
              u (gW ++ hW) [u.length, j, n] = true ↔
              hW.drop (Kp + swLo) = List.replicate (KLo - (Kp + swLo)) false := by
            rw [WordProg.eval_witAllFalse _ _ _ _ _ _
              (by simpa [NatExpr.eval, Wlay, hKLoEq, Kp, swLo] using hWfBnd)]
            simp only [NatExpr.eval, List.getD_cons_succ, List.getD_cons_zero, Wlay, Ppref,
              hKHiEq, hKLoEq]
            constructor
            · intro hall
              apply List.ext_getElem
              · simp [hhLen]
              · intro i _ hi2
                simp only [List.length_replicate] at hi2
                have hi := hall i hi2
                simp only [List.getElem_drop, List.getElem_replicate]
                rw [getD_append_right_of_le (by omega), hgLen] at hi
                have hsub : KHi + (Kp + swLo) + i - KHi = Kp + swLo + i := by omega
                rw [hsub, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show Kp + swLo + i < hW.length by omega),
                  Option.getD_some] at hi
                exact hi
            · intro heq i _
              have hget := congrArg (fun l => l[i]?) heq
              simp only [List.getElem?_drop, List.getElem?_replicate] at hget
              rw [getD_append_right_of_le (by omega), hgLen]
              have hsub : KHi + (Kp + swLo) + i - KHi = Kp + swLo + i := by omega
              rw [hsub, List.getD_eq_getElem?_getD, hget]
              split_ifs <;> rfl
          rw [hTrailIff]
          have hEdgeBnd : sw + swLo ≤
              (((CA.width ⟨ℓ + 1, by omega⟩).comp R).add ((CA.width ⟨ℓ, by omega⟩).comp R)).eval
                (u.length + (gW ++ hW).length) := by
            have h1 := (((CA.width ⟨ℓ + 1, by omega⟩).comp R).add
              ((CA.width ⟨ℓ, by omega⟩).comp R)).eval_mono
              (show n ≤ u.length + (gW ++ hW).length by simp; omega)
            have h2 := PolyBound.eval_add_ge ((CA.width ⟨ℓ + 1, by omega⟩).comp R)
              ((CA.width ⟨ℓ, by omega⟩).comp R) n
            have h3 := PolyBound.eval_comp_ge (CA.width ⟨ℓ + 1, by omega⟩) R n
            have h4 := PolyBound.eval_comp_ge (CA.width ⟨ℓ, by omega⟩) R n
            dsimp only [Rn] at hswHiLe hswLoLe
            omega
          have hPairW : (List.ofFn fun idx :
                Fin (min ((((CA.width ⟨ℓ + 1, by omega⟩).comp R).add
                    ((CA.width ⟨ℓ, by omega⟩).comp R)).eval (u.length + (gW ++ hW).length))
                  (sw + swLo)) =>
              if (!decide (sw ≤ idx.val)) = true then (gW ++ hW).getD (Kp + idx.val) false
              else (gW ++ hW).getD (KHi + (Kp + (idx.val - sw))) false) =
              bitsOfFin sw subG ++ (hW.drop Kp).take swLo := by
            apply List.ext_getElem
            · rw [List.length_ofFn, Nat.min_eq_right hEdgeBnd]
              simp [bitsOfFin_length, hhLen]; omega
            · intro idx hidx1 _
              rw [List.length_ofFn, Nat.min_eq_right hEdgeBnd] at hidx1
              rw [List.getElem_ofFn]
              by_cases hlt : idx < sw
              · simp only [show ¬ sw ≤ idx by omega, decide_false, Bool.not_false, ↓reduceIte]
                rw [getD_append_left_of_lt (by omega), List.getElem_append_left (by simp [hlt])]
                have hget : (bitsOfFin sw subG)[idx]'(by simp [hlt]) = gW.getD (Kp + idx) false := by
                  have := congrArg (fun l => l.getD idx false) hbitsSubG
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show idx < (bitsOfFin sw subG).length by simp [hlt]),
                    Option.getD_some, List.getElem?_take, hlt, ↓reduceIte, List.getElem?_drop] at this
                  exact this
                exact hget.symm
              · simp only [show sw ≤ idx by omega, decide_true, Bool.not_true,
                  Bool.false_eq_true, ↓reduceIte]
                rw [getD_append_right_of_le (by omega), hgLen, Nat.add_sub_cancel_left,
                  List.getElem_append_right (by simp; omega)]
                simp only [bitsOfFin_length, List.getElem_take, List.getElem_drop,
                  List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show Kp + (idx - sw) < hW.length by omega),
                  Option.getD_some]
          have hEdgeEvalEq : (CA.edge ⟨ℓ, hℓD⟩).eval (List.replicate u.length true)
              (List.ofFn fun idx :
                Fin (min ((((CA.width ⟨ℓ + 1, by omega⟩).comp R).add
                    ((CA.width ⟨ℓ, by omega⟩).comp R)).eval (u.length + (gW ++ hW).length))
                  (sw + swLo)) =>
              if (!decide (sw ≤ idx.val)) = true then (gW ++ hW).getD (Kp + idx.val) false
              else (gW ++ hW).getD (KHi + (Kp + (idx.val - sw))) false) [] =
              (CA.edge ⟨ℓ, hℓD⟩).eval0 (List.replicate u.length true)
                (bitsOfFin sw subG ++ (hW.drop Kp).take swLo) :=
            congrArg (fun ww => (CA.edge ⟨ℓ, hℓD⟩).eval (List.replicate u.length true) ww []) hPairW
          change (True ∧ hW.getD 0 false = true ∧ hW.take Kp = gW.take Kp ∧
            (hW.drop (Kp + swLo) = List.replicate (KLo - (Kp + swLo)) false ∧
             (CA.edge ⟨ℓ, hℓD⟩).eval (List.replicate u.length true)
              (List.ofFn fun idx :
                Fin (min ((((CA.width ⟨ℓ + 1, by omega⟩).comp R).add
                    ((CA.width ⟨ℓ, by omega⟩).comp R)).eval (u.length + (gW ++ hW).length))
                  (sw + swLo)) =>
              if (!decide (sw ≤ idx.val)) = true then (gW ++ hW).getD (Kp + idx.val) false
              else (gW ++ hW).getD (KHi + (Kp + (idx.val - sw))) false) [] = true)) ↔ _
          rw [hEdgeEvalEq]
          constructor
          · rintro ⟨_, _, hp, ht, he⟩; exact ⟨hp, ht, he⟩
          · rintro ⟨hp, ht, he⟩
            have hh0 : hW.getD 0 false = true := by
              have h0 := congrArg (fun l => l.getD 0 false) hp
              simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
                show 0 < Kp by omega, ↓reduceIte] at h0
              rw [List.getD_eq_getElem?_getD] at hg0 ⊢
              exact h0.trans hg0
            exact ⟨trivial, hh0, hp, ht, he⟩
        refine Finset.card_bij
          (fun h _ => ⟨natOfBits (((bitsOfFin KLo h).drop Kp).take swLo), by
            have hl : (((bitsOfFin KLo h).drop Kp).take swLo).length = swLo := by
              simp [bitsOfFin_length]; omega
            exact lt_of_lt_of_eq (natOfBits_lt _) (congrArg (2 ^ ·) hl)⟩)
          (fun h hh => ?_) (fun h₁ hh₁ h₂ hh₂ heq => ?_) (fun sh hsh => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hh ⊢
          rcases hh with ⟨hedge, hval⟩
          have hc := (hEdgeChar h).mp hedge
          let hW := bitsOfFin KLo h
          have hhLen : hW.length = KLo := bitsOfFin_length _ _
          have hshLen : ((hW.drop Kp).take swLo).length = swLo := by simp [hhLen]; omega
          let shFin : Fin (2 ^ swLo) :=
            ⟨natOfBits ((hW.drop Kp).take swLo),
              lt_of_lt_of_eq (natOfBits_lt _) (congrArg (2 ^ ·) hshLen)⟩
          have hbitsSh : bitsOfFin swLo shFin = (hW.drop Kp).take swLo :=
            bitsOfFin_natOfBits_eq _ hshLen
          have hSameSlice : ∀ d t, d + t ≤ Kp → (hW.drop d).take t = (gW.drop d).take t := by
            intro d t hdt
            have h1 := congrArg (fun l => (l.drop d).take t) hc.1
            have h2 : ∀ l : Word, ((l.take Kp).drop d).take t = (l.drop d).take t := fun l => by
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            simpa [h2] using h1
          have hh0 : hW.getD 0 false = true := by
            have h0 := congrArg (fun l => l.getD 0 false) hc.1
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
              show 0 < Kp by omega, ↓reduceIte] at h0
            rw [List.getD_eq_getElem?_getD] at hg0 ⊢
            exact h0.trans hg0
          have hih := ih (by omega) h z w a j shFin
            ((hSameSlice 1 n (by omega)).trans hz)
            ((hSameSlice (1 + n) Mm (by omega)).trans hw)
            ((hSameSlice (1 + n + Mm) Qn (by omega)).trans ha)
            ((congrArg firstFalseIdx (hSameSlice (1 + n + Mm + Qn) Qn (by omega))).trans hj)
            hh0 hjLt hbitsSh (by simpa [hhLen] using hc.2.1)
          have hℓneD : ℓ ≠ D := by omega
          simp only [hℓneD, ↓reduceIte] at hih
          rw [hbitsSh]
          exact ⟨hc.2.2, by rw [← hih]; exact hval⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hh₁ hh₂
          have hc₁ := (hEdgeChar h₁).mp hh₁.1
          have hc₂ := (hEdgeChar h₂).mp hh₂.1
          have hsubEq : ((bitsOfFin KLo h₁).drop Kp).take swLo =
              ((bitsOfFin KLo h₂).drop Kp).take swLo := by
            have hlen1 : (((bitsOfFin KLo h₁).drop Kp).take swLo).length = swLo := by
              simp [bitsOfFin_length]; omega
            have hlen2 : (((bitsOfFin KLo h₂).drop Kp).take swLo).length = swLo := by
              simp [bitsOfFin_length]; omega
            rw [← bitsOfFin_natOfBits_eq (((bitsOfFin KLo h₁).drop Kp).take swLo) hlen1,
              ← bitsOfFin_natOfBits_eq (((bitsOfFin KLo h₂).drop Kp).take swLo) hlen2]
            exact congrArg (bitsOfFin swLo) (Fin.ext (congrArg Fin.val heq))
          apply bitsOfFin_inj
          have hdecomp : ∀ l : Word, l.length = KLo →
              l = l.take Kp ++ (l.drop Kp).take swLo ++ l.drop (Kp + swLo) := fun l _ => by
            rw [← List.drop_drop, List.append_assoc,
              List.take_append_drop, List.take_append_drop]
          rw [hdecomp (bitsOfFin KLo h₁) (bitsOfFin_length _ _),
            hdecomp (bitsOfFin KLo h₂) (bitsOfFin_length _ _),
            hc₁.1, hc₂.1, hsubEq, hc₁.2.1, hc₂.2.1]
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hsh
          let hW : Word := gW.take Kp ++ bitsOfFin swLo sh ++ List.replicate (KLo - (Kp + swLo)) false
          have hhLen : hW.length = KLo := by simp [hW, hgLen, bitsOfFin_length]; omega
          let hFin : Fin (2 ^ KLo) := ⟨natOfBits hW, hhLen ▸ natOfBits_lt hW⟩
          have hbitsH : bitsOfFin KLo hFin = hW := bitsOfFin_natOfBits_eq hW hhLen
          have htkH : hW.take Kp = gW.take Kp := by
            rw [show hW = gW.take Kp ++ (bitsOfFin swLo sh ++ List.replicate (KLo - (Kp + swLo)) false)
              by simp [hW, List.append_assoc], List.take_left' (by simp [hgLen]; omega)]
          have hmidH : (hW.drop Kp).take swLo = bitsOfFin swLo sh := by
            rw [show hW = gW.take Kp ++ (bitsOfFin swLo sh ++ List.replicate (KLo - (Kp + swLo)) false)
              by simp [hW, List.append_assoc],
              List.drop_left' (by simp [hgLen]; omega), List.take_left' (by simp)]
          have htrH : hW.drop (Kp + swLo) = List.replicate (KLo - (Kp + swLo)) false := by
            rw [show hW = (gW.take Kp ++ bitsOfFin swLo sh) ++ List.replicate (KLo - (Kp + swLo)) false
              from rfl, List.drop_left' (by simp [hgLen, bitsOfFin_length]; omega)]
          refine ⟨hFin, ?_, Fin.ext (by simp only [hbitsH, hmidH, natOfBits_bitsOfFin])⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
          have hedgeT : (C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true)
              (gW ++ bitsOfFin KLo hFin) = true :=
            (hEdgeChar hFin).mpr (by rw [hbitsH, htkH, hmidH, htrH]; exact ⟨rfl, rfl, hsh.1⟩)
          have hh0 : hW.getD 0 false = true := by
            have h0 := congrArg (fun l => l.getD 0 false) htkH
            simp only [List.getD_eq_getElem?_getD, List.getElem?_take,
              show 0 < Kp by omega, ↓reduceIte] at h0
            rw [List.getD_eq_getElem?_getD] at hg0 ⊢
            exact h0.trans hg0
          have hSameSlice : ∀ d t, d + t ≤ Kp → (hW.drop d).take t = (gW.drop d).take t := by
            intro d t hdt
            have h1 := congrArg (fun l => (l.drop d).take t) htkH
            have h2 : ∀ l : Word, ((l.take Kp).drop d).take t = (l.drop d).take t := fun l => by
              rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            simpa [h2] using h1
          have hbitsH' : bitsOfFin ((ppSimWlay CA M m ⟨ℓ, by omega⟩).eval n) hFin = hW := hbitsH
          have hih := ih (by omega) hFin z w a j sh
            (by rw [hbitsH']; exact (hSameSlice 1 n (by omega)).trans hz)
            (by rw [hbitsH']; exact (hSameSlice (1 + n) Mm (by omega)).trans hw)
            (by rw [hbitsH']; exact (hSameSlice (1 + n + Mm) Qn (by omega)).trans ha)
            (by rw [hbitsH']; exact (congrArg firstFalseIdx (hSameSlice (1 + n + Mm + Qn) Qn (by omega))).trans hj)
            (by rw [hbitsH']; exact hh0) hjLt
            (by rw [hbitsH', hmidH]) (by rw [hbitsH', hhLen]; exact htrH)
          have hℓneD : ℓ ≠ D := by omega
          simp only [hℓneD, ↓reduceIte] at hih
          exact ⟨hedgeT, by rw [hih, hsh.2]⟩
      change Bool.xor ((C.gateNeg ⟨ℓ, by omega⟩).eval0 (List.replicate n true) gW)
        (decide (C.thresh ⟨ℓ, by omega⟩ n gW ≤
          (Finset.univ.filter fun h : Fin (2 ^ KLo) =>
            ((C.edge ⟨ℓ, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KLo h) &&
              C.evalLayer x ℓ (by omega) h) = true).card)) = _
      rw [hgn, hth, hCard]
      split_ifs with htop
      · rw [Bool.xor_assoc]; rfl
      · rfl

private theorem ppSim_layerDGateActive_eval (M : OracleWordProg) (m : PolyBound) (n : Nat)
    (gW : Word) (hgLen : gW.length = (ppSimPpref M m).eval n) :
    let Mm := m.eval n
    let Qn := M.queryCount.eval n
    let Kp := (ppSimPpref M m).eval n
    (ppSimLayerDGateActive M m).eval0 (List.replicate n true) gW =
      (decide (gW.drop (n + Mm + Qn) = List.replicate (Kp - (n + Mm + Qn)) false) &&
       M.finalize.eval0 (gW.take n)
         (pairWord ((gW.drop n).take Mm) ((gW.drop (n + Mm)).take Qn))) := by
  intro Mm Qn Kp
  let Q := M.queryCount
  let Ppref := ppSimPpref M m
  have hKp : 2 + n + Mm + 2 * Qn ≤ Kp := ppSimPpref_ge M m n
  simp only [ppSimLayerDGateActive, WordProg.eval0, WordProg.eval, NatExpr.eval,
    List.length_replicate, List.getD_cons_zero]
  have hWf : (WordProg.witAllFalse Ppref
      (.add .inLen (.add (.poly m .inLen) (.poly Q .inLen)))
      (.sub .witLen (.add .inLen (.add (.poly m .inLen) (.poly Q .inLen))))).eval
      (List.replicate n true) gW [] =
      decide (gW.drop (n + Mm + Qn) = List.replicate (Kp - (n + Mm + Qn)) false) := by
    rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse, decide_eq_true_eq]
    · simp only [NatExpr.eval, List.length_replicate, hgLen]
      constructor
      · intro hall
        apply List.ext_getElem
        · simp [hgLen, Kp]
        · intro i _ hi2
          simp only [List.length_replicate] at hi2
          have hi := hall i (by dsimp only [Q, Mm, Qn] at hi2 ⊢; omega)
          simp only [List.getElem_drop, List.getElem_replicate]
          simp only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (show n + (m.eval n + Q.eval n) + i < gW.length by
              dsimp only [Q, Mm, Qn] at hi2 ⊢; omega), Option.getD_some] at hi
          exact (by convert hi using 2; dsimp only [Q, Mm, Qn]; omega)
      · intro heq i hi
        have hget := congrArg (fun l => l[i]?) heq
        simp only [List.getElem?_drop, List.getElem?_replicate] at hget
        have hi' : i < Kp - (n + Mm + Qn) := by dsimp only [Q, Mm, Qn, Kp] at hi ⊢; omega
        simp only [hi', ↓reduceIte] at hget
        rw [List.getD_eq_getElem?_getD]
        have hidx : n + (m.eval n + Q.eval n) + i = n + Mm + Qn + i := by
          dsimp only [Q, Mm, Qn]; omega
        rw [hidx, hget]; rfl
    · simp only [NatExpr.eval, List.length_replicate, hgLen]
      have := Ppref.eval_mono (show n ≤ n + Kp by omega)
      dsimp only [Kp, Ppref] at this ⊢; omega
  rw [hWf]
  have hpw := eval_mkPairFromInProg m Q (.var 2) (.add (.var 2) (.poly m (.var 2))) 0 1
    (.subSlice (.const 0) (.var 1) (.const 0) .witLen (.withEnv0 M.finalize))
    gW (List.replicate n true) [Qn, n] n Qn rfl rfl (le_refl _) (by omega)
    n (n + Mm) (fun _ => rfl)
    (fun _ => by simp only [NatExpr.eval, List.getD_cons_succ, List.getD_cons_zero, Mm])
    (by omega) (by omega)
  change (decide _ && (mkPairFromInProg m Q _ _ 0 1 _).eval gW (List.replicate n true) [Qn, n]) = _
  rw [hpw]
  simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length]
  rfl

open Classical in
private theorem ppSim_evalLayer_layerD1 {D : Nat} {A : Lang} (CA : UniformExpTC0 D)
    (hCA : ∀ u : Word, CA.eval u = A u) (M : OracleWordProg) (m : PolyBound) (x : Word)
    (g : Fin (2 ^ ((ppOracleSimCircuit CA M m).width ⟨D + 1, by omega⟩).eval x.length)) :
    let C := ppOracleSimCircuit CA M m
    let n := x.length
    let Mm := m.eval n
    let Qn := M.queryCount.eval n
    let Kp := (ppSimPpref M m).eval n
    let gW := bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g
    let z := gW.take n
    let w := (gW.drop n).take Mm
    let a := (gW.drop (n + Mm)).take Qn
    C.evalLayer x (D + 1) (by omega) g =
      (decide (gW.drop (n + Mm + Qn) = List.replicate (Kp - (n + Mm + Qn)) false) &&
       M.finalize.eval0 z (pairWord w a) &&
       decide (x = z) &&
       decide (M.validAnswerVec A x w a)) := by
  intro C n Mm Qn Kp gW z w a
  let Q := M.queryCount
  let R := M.queryLen
  let Ppref := ppSimPpref M m
  let Wlay := ppSimWlay CA M m
  let Rn := R.eval n
  let KD := (Wlay ⟨D, by omega⟩).eval n
  have hWidthD1 : (C.width ⟨D + 1, by omega⟩).eval n = Kp := by
    simp [C, ppOracleSimCircuit, ppSimWlay, Kp]
  have hKp : 2 + n + Mm + 2 * Qn ≤ Kp := ppSimPpref_ge M m n
  have hWlayLe : ∀ (k : Nat) (hk : k ≤ D),
      Kp + (CA.width ⟨k, Nat.lt_succ_of_le hk⟩).eval Rn ≤ (Wlay ⟨k, by omega⟩).eval n :=
    ppSimWlay_ge CA M m n
  have hKDGe : Kp ≤ KD := by have := hWlayLe D (le_refl D); omega
  have hFlagFalse := ppSim_evalLayer_flagFalse CA M m x
  have hFlagTrue := ppSim_evalLayer_flagTrue CA M m x
  have hActiveD := ppSim_layerDGateActive_eval M m n
  have hgLen : gW.length = Kp := by rw [bitsOfFin_length, hWidthD1]
  have haLen : a.length = Qn := by simp [a, hgLen]; omega
  have hDnotLt : ¬ D < D := Nat.lt_irrefl D
  have hgn : (C.gateNeg ⟨D, by omega⟩).eval0 (List.replicate n true) gW =
      (ppSimLayerDGateActive M m).eval0 (List.replicate n true) gW := by
    simp [C, ppOracleSimCircuit]
  have hth1 : C.thresh ⟨D, by omega⟩ n gW = 1 := by
    rw [← natOfBitsMSB_unit_one KD]
    dsimp only [UniformExpTC0.thresh]
    congr 1
    apply List.ext_getElem
    · simp [C, ppOracleSimCircuit, Wlay, KD]
    · intro k _ _
      simp only [List.getElem_ofFn, C, ppOracleSimCircuit, hDnotLt, ↓reduceDIte, ↓reduceIte,
        WordProg.eval0, WordProg.eval, NatExpr.eval, List.length_append, List.length_replicate,
        hgLen]
      have hsub : Kp + k - Kp = k := by omega
      exact congrArg (fun b => decide (b = KD)) hsub
  change Bool.xor ((C.gateNeg ⟨D, by omega⟩).eval0 (List.replicate n true) gW)
    (decide (C.thresh ⟨D, by omega⟩ n gW ≤
      (Finset.univ.filter fun h : Fin (2 ^ KD) =>
        ((C.edge ⟨D, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KD h) &&
          C.evalLayer x D (by omega) h) = true).card)) = _
  rw [hgn, hth1, hActiveD gW hgLen]
  cases hAct : decide (gW.drop (n + Mm + Qn) = List.replicate (Kp - (n + Mm + Qn)) false) &&
      M.finalize.eval0 z (pairWord w a) with
  | false =>
      simp only [Bool.false_xor, Bool.false_and]
      have hemp : (Finset.univ.filter fun h : Fin (2 ^ KD) =>
          ((C.edge ⟨D, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KD h) &&
            C.evalLayer x D (by omega) h) = true) = ∅ := by
        ext h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          Finset.notMem_empty, iff_false]
        rintro ⟨hedge, _⟩
        have hKpEq : (ppSimPpref M m).eval n = Kp := rfl
        simp only [C, ppOracleSimCircuit, hDnotLt, ↓reduceDIte, ↓reduceIte, ppSimLayerDEdge,
          WordProg.eval0, WordProg.eval, NatExpr.eval, List.length_replicate, List.getD_cons_zero,
          hKpEq, List.drop_zero, List.take_replicate, min_self, Bool.and_eq_true] at hedge
        have htk : (gW ++ bitsOfFin KD h).take Kp = gW := List.take_left' hgLen
        rw [htk] at hedge
        have hactF : (ppSimLayerDGateActive M m).eval (List.replicate n true) gW [Kp] = false := by
          change (ppSimLayerDGateActive M m).eval0 (List.replicate n true) gW = false
          rw [hActiveD gW hgLen, hAct]
        rw [hactF] at hedge
        cases hedge.1
      rw [hemp, Finset.card_empty]; decide
  | true =>
      simp only [Bool.true_xor, Bool.true_and]
      have hpos : 1 ≤ (Finset.univ.filter fun h : Fin (2 ^ KD) =>
          ((C.edge ⟨D, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KD h) &&
            C.evalLayer x D (by omega) h) = true).card ↔
          ¬ (x = z ∧ M.validAnswerVec A x w a) := by
        rw [Nat.one_le_iff_ne_zero, Finset.card_ne_zero, Finset.Nonempty]
        constructor
        · rintro ⟨h, hh⟩ ⟨hxeq, hvalA⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hh
          rcases hh with ⟨hedge, hval⟩
          let hW := bitsOfFin KD h
          have hhLen : hW.length = KD := bitsOfFin_length _ _
          have hKpEq : (ppSimPpref M m).eval n = Kp := rfl
          have hKDEq : (ppSimWlay CA M m ⟨D, by omega⟩).eval n = KD := rfl
          have hgh0 : (gW ++ hW).getD Kp false = hW.getD 0 false := by
            rw [getD_append_right_of_le (by omega), hgLen, Nat.sub_self]
          change (C.edge ⟨D, by omega⟩).eval0 (List.replicate n true) (gW ++ hW) = true at hedge
          simp only [C, ppOracleSimCircuit, hDnotLt, ↓reduceDIte, ↓reduceIte, ppSimLayerDEdge,
            WordProg.eval0, WordProg.eval, NatExpr.eval, List.length_replicate, List.getD_cons_zero,
            hKpEq, hgh0, Bool.and_eq_true] at hedge
          cases hh0 : hW.getD 0 false with
          | false =>
              have hfl := hFlagFalse D (le_refl D) h hh0
              rw [hfl] at hval
              have hdrop2 : (gW ++ hW).drop (Kp + 2) = hW.drop 2 := by
                rw [← List.drop_drop, List.drop_left' hgLen]
              simp only [hh0, Bool.not_false, ↓reduceIte, hdrop2, List.getD_cons_zero,
                List.getD_cons_succ, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, not_le] at hedge
              rcases hedge.2 with ⟨hiLt, _, hbitEq⟩
              set i := firstFalseIdx (hW.drop 2)
              have hidxEq : firstFalseIdx ((hW.drop 2).take n) = i := firstFalseIdx_take_of_lt hiLt
              have hg1 : (gW ++ hW).getD (Kp + 1) false = hW.getD 1 false := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (show gW.length ≤ Kp + 1 by omega), hgLen]
              have hgi : (gW ++ hW).getD i false = gW.getD i false := by
                simp [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (show i < gW.length by omega)]
              rw [hg1, hgi] at hbitEq
              have hEqBit : hW.getD 1 false = gW.getD i false := by
                simpa [List.getD_eq_getElem?_getD] using hbitEq
              have hxi : x.getD i false = gW.getD i false := by
                have := congrArg (fun l => l.getD i false) hxeq
                simpa [z, List.getD_eq_getElem?_getD, List.getElem?_take, hiLt] using this
              dsimp only at hval
              rw [hidxEq, hEqBit] at hval
              cases hb : gW.getD i false with
              | false => rw [hb, hxi, hb] at hval; cases hval
              | true => rw [hb, hxi, hb] at hval; cases hval
          | true =>
              have hdropJ : (gW ++ hW).drop (Kp + (1 + (n + (Mm + Qn)))) =
                  hW.drop (1 + n + Mm + Qn) := by
                have : Kp + (1 + (n + (Mm + Qn))) = Kp + (1 + n + Mm + Qn) := by omega
                rw [this, ← List.drop_drop, List.drop_left' hgLen]
              simp only [hh0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hedge
              rcases hedge.2 with ⟨hpref, hjLt, hrest⟩
              have hPrefBnd : n + Mm + Qn ≤ Ppref.eval (n + (gW ++ hW).length) := by
                have := Ppref.eval_mono (show n ≤ n + (gW ++ hW).length by omega)
                dsimp only [Kp, Ppref, Mm, Qn] at hKp this ⊢; omega
              rw [WordProg.eval_allRange] at hpref
              have hEqZWA : ∀ k < n + Mm + Qn, hW.getD (1 + k) false = gW.getD k false := by
                intro k hk
                have hk' := hpref k (by simpa [List.length_replicate] using lt_of_lt_of_le hk hPrefBnd)
                  (by simp only [NatExpr.eval, List.length_replicate]; dsimp only [Mm, Qn] at hk; omega)
                simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
                  Bool.not_eq_true'] at hk'
                have hl : (gW ++ hW).getD k false = gW.getD k false := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show k < gW.length by omega)]
                have hr : (gW ++ hW).getD (Kp + 1 + k) false = hW.getD (1 + k) false := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (show gW.length ≤ Kp + 1 + k by omega), hgLen]
                  congr 2; omega
                rw [hl, hr] at hk'
                have heq : gW.getD k false = hW.getD (1 + k) false := by
                  simpa [List.getD_eq_getElem?_getD] using hk'
                exact heq.symm
              have hz' : (hW.drop 1).take n = z := by
                apply List.ext_getElem
                · simp [z, hhLen, hgLen]; omega
                · intro k hk1 _
                  simp only [List.length_take, List.length_drop, hhLen,
                    Nat.min_eq_left (show n ≤ KD - 1 by omega)] at hk1
                  have he := hEqZWA k (by omega)
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show 1 + k < hW.length by omega),
                    List.getElem?_eq_getElem (show k < gW.length by omega), Option.getD_some] at he
                  simp only [z, List.getElem_take, List.getElem_drop]
                  exact he
              have hw' : (hW.drop (1 + n)).take Mm = w := by
                apply List.ext_getElem
                · simp [w, hhLen, hgLen]; omega
                · intro k hk1 _
                  simp only [List.length_take, List.length_drop, hhLen,
                    Nat.min_eq_left (show Mm ≤ KD - (1 + n) by omega)] at hk1
                  have he := hEqZWA (n + k) (by omega)
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show 1 + (n + k) < hW.length by omega),
                    List.getElem?_eq_getElem (show n + k < gW.length by omega),
                    Option.getD_some] at he
                  simp only [w, List.getElem_take, List.getElem_drop]
                  convert he using 2; omega
              have ha' : (hW.drop (1 + n + Mm)).take Qn = a := by
                apply List.ext_getElem
                · simp [a, hhLen, hgLen]; omega
                · intro k hk1 _
                  simp only [List.length_take, List.length_drop, hhLen,
                    Nat.min_eq_left (show Qn ≤ KD - (1 + n + Mm) by omega)] at hk1
                  have he := hEqZWA (n + Mm + k) (by omega)
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show 1 + (n + Mm + k) < hW.length by omega),
                    List.getElem?_eq_getElem (show n + Mm + k < gW.length by omega),
                    Option.getD_some] at he
                  simp only [a, List.getElem_take, List.getElem_drop]
                  convert he using 2; omega
              set j := firstFalseIdx (hW.drop (1 + n + Mm + Qn))
              have hjLt' : j < Qn := by simpa [hdropJ, Mm, Qn] using hjLt
              have hj' : firstFalseIdx ((hW.drop (1 + n + Mm + Qn)).take Qn) = j :=
                firstFalseIdx_take_of_lt hjLt'
              have hWfBnd : KD - (1 + n + Mm + Qn + j) ≤
                  (Wlay ⟨D, by omega⟩).eval (n + (gW ++ hW).length) := by
                have := (Wlay ⟨D, by omega⟩).eval_mono (show n ≤ n + (gW ++ hW).length by omega)
                dsimp only [KD, Wlay] at this ⊢; omega
              rw [WordProg.eval_witAllFalse _ _ _ _ _ _ (by
                simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero, hKDEq, hdropJ,
                  Mm, Qn]
                dsimp only [KD, Wlay, Mm, Qn, j] at hWfBnd ⊢; omega)] at hrest
              have hAllZeroFrom : ∀ r, 1 + n + Mm + Qn + j ≤ r → r < KD → hW.getD r false = false := by
                intro r hr1 hr2
                have hr := hrest (r - (1 + n + Mm + Qn + j)) (by
                  simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero, hKDEq,
                    hdropJ, Mm, Qn]
                  dsimp only [Mm, Qn, j] at hr1 hr2 ⊢; omega)
                simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero,
                  List.getD_cons_succ, hdropJ, Mm, Qn] at hr
                have hpos : Kp + (1 + (n + (Mm + (Qn + j)))) + (r - (1 + n + Mm + Qn + j)) =
                    Kp + r := by omega
                rw [hpos] at hr
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (show gW.length ≤ Kp + r by omega), hgLen] using hr
              set u := M.queryAt z w (a.take j)
              set swD := (CA.width ⟨D, Nat.lt_succ_self D⟩).eval u.length
              have htr : hW.drop (Kp + swD) = List.replicate (hW.length - (Kp + swD)) false := by
                apply List.ext_getElem
                · simp
                · intro k _ hk2
                  simp only [List.length_replicate] at hk2
                  have hz0 := hAllZeroFrom (Kp + swD + k) (by omega) (by omega)
                  simp only [List.getElem_drop, List.getElem_replicate]
                  simpa [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show Kp + swD + k < hW.length by omega)] using hz0
              have hsub0 : (hW.drop Kp).take swD = List.replicate swD false := by
                apply List.ext_getElem
                · have huLe : u.length ≤ Rn := by
                    have hzL : z.length = n := by simp [z, hgLen]; omega
                    simpa [u, hzL, Rn] using M.queryAt_length_le z w (a.take j)
                  have hswLe : swD ≤ (CA.width ⟨D, Nat.lt_succ_self D⟩).eval Rn :=
                    (CA.width ⟨D, Nat.lt_succ_self D⟩).eval_mono huLe
                  have := hWlayLe D (le_refl D)
                  simp [hhLen]; omega
                · intro k hk1 _
                  simp only [List.length_take, List.length_drop, hhLen] at hk1
                  have hkS : k < swD := lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
                  have hz0 := hAllZeroFrom (Kp + k) (by omega) (by omega)
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
                  simpa [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show Kp + k < hW.length by omega)] using hz0
              have hft := hFlagTrue D (le_refl D) h z w a j ⟨0, Nat.two_pow_pos _⟩
                hz' hw' ha' hj' hh0 hjLt' (by rw [bitsOfFin_zero, hsub0]) htr
              simp only [↓reduceIte] at hft
              have hCAu : CA.evalLayer u D (le_refl D) ⟨0, Nat.two_pow_pos _⟩ = A u := hCA u
              rw [hCAu] at hft
              rw [hft] at hval
              have hvalidJ := hvalA.2 j (by omega)
              have hqEq : M.queryAt x w (a.take j) = u :=
                congrArg (fun v => M.queryAt v w (a.take j)) hxeq
              rw [hqEq] at hvalidJ
              have haj : a.getD j false = A u := by
                simpa [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (show j < a.length by omega)] using hvalidJ
              rw [haj] at hval
              simp at hval
        · intro hnot
          by_cases hxeq : x = z
          · have hnotVal : ¬ M.validAnswerVec A x w a := fun hv => hnot ⟨hxeq, hv⟩
            have hexJ : ∃ j < Qn, a.getD j false ≠ A (M.queryAt z w (a.take j)) := by
              by_contra hall
              push Not at hall
              apply hnotVal
              refine ⟨haLen, fun j hj => ?_⟩
              have hjQ : j < Qn := by omega
              have h1 := hall j hjQ
              rw [← hxeq] at h1
              simpa [List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem (show j < a.length by omega)] using h1
            obtain ⟨j, hjLt, hajNe⟩ := hexJ
            let hW : Word := true :: gW.take (n + Mm + Qn) ++ canonicalUnary Qn j ++
              List.replicate (KD - (1 + n + Mm + 2 * Qn)) false
            have hhLen : hW.length = KD := by
              simp [hW, hgLen, canonicalUnary_length hjLt]; omega
            let hFin : Fin (2 ^ KD) := ⟨natOfBits hW, hhLen ▸ natOfBits_lt hW⟩
            have hbitsH : bitsOfFin KD hFin = hW := bitsOfFin_natOfBits_eq hW hhLen
            have hh0 : hW.getD 0 false = true := rfl
            have htkPref : (gW.take (n + Mm + Qn)).length = n + Mm + Qn := by simp [hgLen]; omega
            have hz' : (hW.drop 1).take n = z := by
              simp only [hW, List.append_assoc, List.cons_append, List.drop_succ_cons,
                List.drop_zero, z]
              rw [List.take_append_of_le_length (by omega), List.take_take,
                Nat.min_eq_left (by omega)]
            have hw' : (hW.drop (1 + n)).take Mm = w := by
              simp only [hW, List.append_assoc, List.cons_append, w]
              rw [show 1 + n = n + 1 by omega, List.drop_succ_cons,
                List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp [htkPref]; omega),
                List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            have ha' : (hW.drop (1 + n + Mm)).take Qn = a := by
              simp only [hW, List.append_assoc, List.cons_append, a]
              rw [show 1 + n + Mm = (n + Mm) + 1 by omega, List.drop_succ_cons,
                List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp [htkPref]),
                List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
            have hdropJ : hW.drop (1 + n + Mm + Qn) =
                canonicalUnary Qn j ++ List.replicate (KD - (1 + n + Mm + 2 * Qn)) false := by
              simp only [hW, List.append_assoc, List.cons_append]
              rw [show 1 + n + Mm + Qn = (n + Mm + Qn) + 1 by omega, List.drop_succ_cons,
                List.drop_left' htkPref]
            have hffJ : firstFalseIdx (hW.drop (1 + n + Mm + Qn)) = j := by
              rw [hdropJ]
              have hne : Qn - j = (Qn - j - 1) + 1 := by omega
              rw [canonicalUnary, hne, List.replicate_succ]
              simp only [List.append_assoc, List.cons_append]
              exact firstFalseIdx_replicate_true_false j _
            refine ⟨hFin, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
            constructor
            · rw [hbitsH]
              have hKpEq : (ppSimPpref M m).eval n = Kp := rfl
              have hKDEq : (ppSimWlay CA M m ⟨D, by omega⟩).eval n = KD := rfl
              have hgh0 : (gW ++ hW).getD Kp false = true := by
                rw [getD_append_right_of_le (by omega), hgLen, Nat.sub_self]; rfl
              have hdropGG : (gW ++ hW).drop (Kp + (1 + (n + (Mm + Qn)))) =
                  hW.drop (1 + n + Mm + Qn) := by
                have : Kp + (1 + (n + (Mm + Qn))) = Kp + (1 + n + Mm + Qn) := by omega
                rw [this, ← List.drop_drop, List.drop_left' hgLen]
              simp only [C, ppOracleSimCircuit, hDnotLt, ↓reduceDIte, ↓reduceIte, ppSimLayerDEdge,
                WordProg.eval0, WordProg.eval, NatExpr.eval, List.length_replicate,
                List.getD_cons_zero, hKpEq, hgh0, Bool.not_true, Bool.false_eq_true, List.drop_zero,
                List.take_replicate, min_self, Bool.and_eq_true,
                Bool.not_eq_true', decide_eq_false_iff_not, not_le]
              refine ⟨?_, ?_, ?_, ?_⟩
              · have htk : (gW ++ hW).take Kp = gW := List.take_left' hgLen
                rw [htk]
                change (ppSimLayerDGateActive M m).eval0 (List.replicate n true) gW = true
                rw [hActiveD gW hgLen, hAct]
              · rw [WordProg.eval_allRange]
                intro k _ hk
                simp only [NatExpr.eval, List.length_replicate] at hk
                simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
                  Bool.not_eq_true']
                have hl : (gW ++ hW).getD k false = gW[k]'(by omega) := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show k < gW.length by omega),
                    List.getElem?_eq_getElem (show k < gW.length by omega)]
                have hr : (gW ++ hW).getD (Kp + 1 + k) false = gW[k]'(by omega) := by
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (show gW.length ≤ Kp + 1 + k by omega), hgLen]
                  have hsub : Kp + 1 + k - Kp = k + 1 := by omega
                  rw [hsub]
                  simp only [hW, List.append_assoc, List.cons_append, List.getElem?_cons_succ,
                    List.getElem?_append_left (show k < (gW.take (n + Mm + Qn)).length by omega),
                    List.getElem?_take, show k < n + Mm + Qn by omega, ↓reduceIte,
                    List.getElem?_eq_getElem (show k < gW.length by omega), Option.getD_some]
                rw [hl, hr]
                cases gW[k]'(by omega) <;> rfl
              · simpa [hdropGG, hffJ, Mm, Qn] using hjLt
              · rw [WordProg.eval_witAllFalse]
                · intro r hr
                  simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero,
                    List.getD_cons_succ, hKDEq, hdropGG, hffJ, Mm, Qn] at hr ⊢
                  have hsub : Kp + (1 + (n + (Mm + (Qn + j)))) + r - Kp =
                      (1 + n + Mm + Qn) + (j + r) := by omega
                  rw [getD_append_right_of_le (by omega), hgLen]
                  change hW.getD (Kp + (1 + (n + (Mm + (Qn + j)))) + r - Kp) false = false
                  rw [hsub, List.getD_eq_getElem?_getD, ← List.getElem?_drop, hdropJ,
                    canonicalUnary, List.append_assoc]
                  rw [List.getElem?_append_right (by simp), List.length_replicate,
                    Nat.add_sub_cancel_left]
                  by_cases hr1 : r < Qn - j
                  · rw [List.getElem?_append_left (by simp [hr1]), List.getElem?_replicate]
                    simp [hr1]
                  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
                      List.getElem?_replicate]
                    split_ifs <;> rfl
                · simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero, hKDEq]
                  have := (Wlay ⟨D, by omega⟩).eval_mono (show n ≤ n + (gW ++ hW).length by omega)
                  dsimp only [KD, Wlay] at this ⊢; omega
            · set u := M.queryAt z w (a.take j)
              set swD := (CA.width ⟨D, Nat.lt_succ_self D⟩).eval u.length
              have huLe : u.length ≤ Rn := by
                have hzL : z.length = n := by simp [z, hgLen]; omega
                simpa [u, hzL, Rn] using M.queryAt_length_le z w (a.take j)
              have hswLe : swD ≤ (CA.width ⟨D, Nat.lt_succ_self D⟩).eval Rn :=
                (CA.width ⟨D, Nat.lt_succ_self D⟩).eval_mono huLe
              have hAllZ : ∀ r, Kp ≤ r → r < KD → hW.getD r false = false := by
                intro r hr1 hr2
                simp only [List.getD_eq_getElem?_getD]
                have hpreLen : (true :: gW.take (n + Mm + Qn) ++ canonicalUnary Qn j).length =
                    1 + n + Mm + 2 * Qn := by
                  simp [htkPref, canonicalUnary_length hjLt]; omega
                rw [show hW = (true :: gW.take (n + Mm + Qn) ++ canonicalUnary Qn j) ++
                    List.replicate (KD - (1 + n + Mm + 2 * Qn)) false from rfl,
                  List.getElem?_append_right (by omega), hpreLen, List.getElem?_replicate]
                split_ifs <;> rfl
              have htr : hW.drop (Kp + swD) = List.replicate (hW.length - (Kp + swD)) false := by
                apply List.ext_getElem
                · simp
                · intro k _ hk2
                  simp only [List.length_replicate] at hk2
                  have hz0 := hAllZ (Kp + swD + k) (by omega) (by omega)
                  simp only [List.getElem_drop, List.getElem_replicate]
                  simpa [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show Kp + swD + k < hW.length by omega)] using hz0
              have hsub0 : (hW.drop Kp).take swD = List.replicate swD false := by
                apply List.ext_getElem
                · have := hWlayLe D (le_refl D); simp [hhLen]; omega
                · intro k hk1 _
                  simp only [List.length_take, List.length_drop, hhLen] at hk1
                  have hkS : k < swD := lt_of_lt_of_le hk1 (Nat.min_le_left _ _)
                  have hz0 := hAllZ (Kp + k) (by omega) (by omega)
                  simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
                  simpa [List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (show Kp + k < hW.length by omega)] using hz0
              have hbitsH' : bitsOfFin ((ppSimWlay CA M m ⟨D, by omega⟩).eval x.length) hFin = hW := hbitsH
              have hft := hFlagTrue D (le_refl D) hFin z w a j ⟨0, Nat.two_pow_pos _⟩
                (by rw [hbitsH']; exact hz') (by rw [hbitsH']; exact hw')
                (by rw [hbitsH']; exact ha')
                (by rw [hbitsH', firstFalseIdx_take_of_lt (by rw [hffJ]; exact hjLt), hffJ])
                (by simpa [hbitsH'] using hh0) hjLt
                (by rw [hbitsH', bitsOfFin_zero, hsub0])
                (by rw [hbitsH']; exact htr)
              simp only [↓reduceIte] at hft
              rw [hft, show CA.evalLayer u D (le_refl D) ⟨0, Nat.two_pow_pos _⟩ = A u from hCA u]
              cases ha1 : a.getD j false <;> cases hA1 : A u
              · exact (hajNe (ha1.trans hA1.symm)).elim
              · rfl
              · rfl
              · exact (hajNe (ha1.trans hA1.symm)).elim
          · have hexI : ∃ i < n, x.getD i false ≠ gW.getD i false := by
              by_contra hall
              push Not at hall
              apply hxeq
              apply List.ext_getElem
              · simp [z, hgLen]; omega
              · intro i hi1 _
                have hi := hall i hi1
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hi1,
                  List.getElem?_eq_getElem (show i < gW.length by omega), Option.getD_some] at hi
                simpa [z, List.getElem_take] using hi
            obtain ⟨i, hiLt, hxiNe⟩ := hexI
            let hW : Word := false :: gW.getD i false ::
              (List.replicate i true ++ List.replicate (KD - (2 + i)) false)
            have hhLen : hW.length = KD := by simp [hW]; omega
            let hFin : Fin (2 ^ KD) := ⟨natOfBits hW, hhLen ▸ natOfBits_lt hW⟩
            have hbitsH : bitsOfFin KD hFin = hW := bitsOfFin_natOfBits_eq hW hhLen
            have hffI : firstFalseIdx (hW.drop 2) = i := by
              simp only [hW, List.drop_succ_cons, List.drop_zero]
              have hne : KD - (2 + i) = (KD - (2 + i) - 1) + 1 := by omega
              rw [hne, List.replicate_succ]
              exact firstFalseIdx_replicate_true_false i _
            refine ⟨hFin, ?_⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
            constructor
            · rw [hbitsH]
              have hKpEq : (ppSimPpref M m).eval n = Kp := rfl
              have hKDEq : (ppSimWlay CA M m ⟨D, by omega⟩).eval n = KD := rfl
              have hgh0 : (gW ++ hW).getD Kp false = false := by
                rw [getD_append_right_of_le (by omega), hgLen, Nat.sub_self]; rfl
              have hdrop2 : (gW ++ hW).drop (Kp + 2) = hW.drop 2 := by
                rw [← List.drop_drop, List.drop_left' hgLen]
              simp only [C, ppOracleSimCircuit, hDnotLt, ↓reduceDIte, ↓reduceIte, ppSimLayerDEdge,
                WordProg.eval0, WordProg.eval, NatExpr.eval, List.length_replicate,
                List.getD_cons_zero, hKpEq, hgh0, Bool.not_false, hdrop2, hffI, List.drop_zero,
                List.take_replicate, min_self, Bool.and_eq_true, List.getD_cons_succ,
                Bool.not_eq_true', decide_eq_false_iff_not, not_le]
              refine ⟨?_, hiLt, ?_, ?_⟩
              · have htk : (gW ++ hW).take Kp = gW := List.take_left' hgLen
                rw [htk]
                change (ppSimLayerDGateActive M m).eval0 (List.replicate n true) gW = true
                rw [hActiveD gW hgLen, hAct]
              · rw [WordProg.eval_witAllFalse]
                · intro r hr
                  simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero,
                    List.getD_cons_succ, hKDEq] at hr ⊢
                  have hsub : Kp + 2 + i + r - Kp = (i + r) + 1 + 1 := by omega
                  simp only [List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (show gW.length ≤ Kp + 2 + i + r by omega),
                    hgLen, hsub, hW, List.getElem?_cons_succ]
                  rw [List.getElem?_append_right (by simp), List.length_replicate,
                    Nat.add_sub_cancel_left, List.getElem?_replicate]
                  split_ifs; rfl
                · simp only [NatExpr.eval, List.length_replicate, List.getD_cons_zero, hKDEq]
                  have := (Wlay ⟨D, by omega⟩).eval_mono (show n ≤ n + (gW ++ hW).length by omega)
                  dsimp only [KD, Wlay] at this ⊢; omega
              · have hg1 : (gW ++ hW).getD (Kp + 1) false = gW.getD i false := by
                  rw [getD_append_right_of_le (by omega), hgLen,
                    show Kp + 1 - Kp = 1 by omega]; rfl
                have hgi : (gW ++ hW).getD i false = gW.getD i false := by
                  simp [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show i < gW.length by omega)]
                rw [hg1, hgi]
                cases gW.getD i false <;> rfl
            · have hfl := hFlagFalse D (le_refl D) hFin
                (by change (bitsOfFin KD hFin).getD 0 false = false; rw [hbitsH]; rfl)
              rw [hfl]
              dsimp only
              change (if (bitsOfFin KD hFin).getD 1 false = true then
                !x.getD (firstFalseIdx (((bitsOfFin KD hFin).drop 2).take n)) false
                else x.getD (firstFalseIdx (((bitsOfFin KD hFin).drop 2).take n)) false) = true
              rw [hbitsH, firstFalseIdx_take_of_lt (by rw [hffI]; exact hiLt), hffI]
              have h1 : hW.getD 1 false = gW.getD i false := rfl
              rw [h1]
              cases hg : gW.getD i false <;> cases hx : x.getD i false
              · exact (hxiNe (hx.trans hg.symm)).elim
              · rfl
              · rfl
              · exact (hxiNe (hx.trans hg.symm)).elim
      have hdec : decide (1 ≤ (Finset.univ.filter fun h : Fin (2 ^ KD) =>
          ((C.edge ⟨D, by omega⟩).eval0 (List.replicate n true) (gW ++ bitsOfFin KD h) &&
            C.evalLayer x D (by omega) h) = true).card) =
          decide (¬ (x = z ∧ M.validAnswerVec A x w a)) := by
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; exact hpos
      rw [hdec]
      by_cases hx : x = z <;> by_cases hv : M.validAnswerVec A x w a <;> simp [hx, hv]

open Classical in
/-- Inductive oracle simulation: if oracle `A` has a `DLOGTIME`-uniform depth-`D` exponential-size
threshold circuit and `L ∈ PP^A`, then `L` has a `DLOGTIME`-uniform depth-`(D+2)` exponential-size
threshold circuit. Works uniformly for all `D ≥ 0` (including `D = 0`). -/
theorem inPPWith_of_expTC0 {D : Nat} {A L : Lang}
    (hA : InUniformExpTC0 D A) (hL : InPPWith A L) :
    InUniformExpTC0 (D + 2) L := by
  obtain ⟨CA, hCA⟩ := hA
  obtain ⟨M, m, hM⟩ := hL
  let C := ppOracleSimCircuit CA M m
  refine ⟨C, fun x => ?_⟩
  let Q := M.queryCount
  let Ppref := ppSimPpref M m
  let Wlay := ppSimWlay CA M m
  let n := x.length
  let Mm := m.eval n
  let Qn := Q.eval n
  let Kp := Ppref.eval n
  have hKp : 2 + n + Mm + 2 * Qn ≤ Kp := ppSimPpref_ge M m n
  have hWidthD1 : (C.width ⟨D + 1, by omega⟩).eval n = Kp := by
    simp [C, ppOracleSimCircuit, ppSimWlay, Kp, Ppref]
  have hD1notLt : ¬ D + 1 < D := by omega
  have hgnTop : (C.gateNeg ⟨D + 1, by omega⟩).eval0 (List.replicate n true)
      (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩) = false := by
    simp [C, ppOracleSimCircuit, hD1notLt, WordProg.eval0, WordProg.eval]
  have hthTop : C.thresh ⟨D + 1, by omega⟩ n
      (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩) =
      2 ^ Mm / 2 + 1 := by
    rw [← natOfBitsMSB_strictMajBit (W := Kp) (m := Mm) (by omega)]
    dsimp only [UniformExpTC0.thresh]
    congr 1
    apply List.ext_getElem
    · simp [C, ppOracleSimCircuit, ppSimWlay, Kp, Ppref]
    · intro k _ _
      simp only [List.getElem_ofFn, C, ppOracleSimCircuit, hD1notLt, ↓reduceDIte,
        show D + 1 ≠ D by omega, ↓reduceIte, WordProg.eval0, eval_strictMajThreshProg,
        NatExpr.eval, List.length_append, bitsOfFin_length, List.length_replicate, ppSimWlay,
        show ¬ D + 2 ≤ D by omega, show D + 2 ≠ D + 1 by omega, PolyBound.eval_const, Nat.zero_add]
      rfl
  have hCntTop : (Finset.univ.filter fun g : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n) =>
      ((C.edge ⟨D + 1, by omega⟩).eval0 (List.replicate n true)
        (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩ ++
          bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g) &&
        C.evalLayer x (D + 1) (by omega) g) = true).card = accCountOracle M A m x := by
    have hcongr : (Finset.univ.filter fun g : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n) =>
        ((C.edge ⟨D + 1, by omega⟩).eval0 (List.replicate n true)
          (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩ ++
            bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g) &&
          C.evalLayer x (D + 1) (by omega) g) = true) =
        (Finset.univ.filter fun g : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n) =>
          let gW := bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g
          let z := gW.take n
          let w := (gW.drop n).take Mm
          let a := (gW.drop (n + Mm)).take Qn
          (decide (gW.drop (n + Mm + Qn) = List.replicate (Kp - (n + Mm + Qn)) false) &&
           M.finalize.eval0 z (pairWord w a) &&
           decide (x = z) &&
           decide (M.validAnswerVec A x w a)) = true) := by
      refine Finset.filter_congr fun g _ => ?_
      have he : (C.edge ⟨D + 1, by omega⟩).eval0 (List.replicate n true)
          (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩ ++
            bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g) = true := by
        simp [C, ppOracleSimCircuit, hD1notLt, WordProg.eval0, WordProg.eval]
      rw [he, Bool.true_and, ppSim_evalLayer_layerD1 CA hCA M m x g]
    rw [hcongr]
    unfold accCountOracle
    let e0 : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n) ≃ Fin (2 ^ Kp) :=
      Equiv.cast (congrArg (fun k => Fin (2 ^ k)) hWidthD1)
    let e1 : Fin (2 ^ Kp) ≃ Fin (2 ^ n) × Fin (2 ^ (Mm + (Qn + (Kp - (n + Mm + Qn))))) :=
      (Equiv.cast (congrArg (fun k => Fin (2 ^ k))
        (show Kp = n + (Mm + (Qn + (Kp - (n + Mm + Qn)))) by omega))).trans
        (splitFinEquiv n (Mm + (Qn + (Kp - (n + Mm + Qn)))))
    let e2 : Fin (2 ^ (Mm + (Qn + (Kp - (n + Mm + Qn))))) ≃
        Fin (2 ^ Mm) × (Fin (2 ^ Qn) × Fin (2 ^ (Kp - (n + Mm + Qn)))) :=
      (splitFinEquiv Mm (Qn + (Kp - (n + Mm + Qn)))).trans
        (Equiv.prodCongr (Equiv.refl _) (splitFinEquiv Qn (Kp - (n + Mm + Qn))))
    let e : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n) ≃
        Fin (2 ^ n) × (Fin (2 ^ Mm) × (Fin (2 ^ Qn) × Fin (2 ^ (Kp - (n + Mm + Qn))))) :=
      e0.trans (e1.trans (Equiv.prodCongr (Equiv.refl _) e2))
    have hbitsE : ∀ g : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n),
        bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g =
          bitsOfFin n (e g).1 ++ bitsOfFin Mm (e g).2.1 ++
            bitsOfFin Qn (e g).2.2.1 ++ bitsOfFin (Kp - (n + Mm + Qn)) (e g).2.2.2 := by
      intro g
      have hsym := congrArg (bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n)) (e.symm_apply_apply g).symm
      rw [hsym]
      dsimp only [e, e0, e1, e2]
      rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
        Equiv.prodCongr_symm, Equiv.prodCongr_apply, Equiv.refl_symm, Prod.map_apply,
        Equiv.refl_apply, Equiv.symm_trans_apply, Equiv.prodCongr_symm, Equiv.prodCongr_apply,
        Equiv.refl_symm, Prod.map_apply, Equiv.refl_apply,
        bitsOfFin_equiv_cast_symm hWidthD1,
        bitsOfFin_equiv_cast_symm (show Kp = n + (Mm + (Qn + (Kp - (n + Mm + Qn)))) by omega),
        bitsOfFin_splitFinEquiv_symm, bitsOfFin_splitFinEquiv_symm,
        bitsOfFin_splitFinEquiv_symm, List.append_assoc, List.append_assoc]
    have hSlices : ∀ g : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n),
        (bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g).take n = bitsOfFin n (e g).1 ∧
        ((bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g).drop n).take Mm = bitsOfFin Mm (e g).2.1 ∧
        ((bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g).drop (n + Mm)).take Qn = bitsOfFin Qn (e g).2.2.1 ∧
        (bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g).drop (n + Mm + Qn) =
          bitsOfFin (Kp - (n + Mm + Qn)) (e g).2.2.2 := by
      intro g
      rw [hbitsE g]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc, List.append_assoc, List.take_left' (by simp)]
      · rw [List.append_assoc, List.append_assoc, List.drop_left' (by simp),
          List.take_left' (by simp)]
      · rw [List.append_assoc, List.drop_left' (by simp), List.take_left' (by simp)]
      · rw [List.drop_left' (by simp; omega)]
    let xFin : Fin (2 ^ n) := ⟨natOfBits x, natOfBits_lt x⟩
    have hxBits : bitsOfFin n xFin = x := bitsOfFin_natOfBits x
    refine Finset.card_bij (fun g _ => (e g).2.1) (fun g hg => ?_) (fun g₁ hg₁ g₂ hg₂ h => ?_)
      (fun w hw => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hg ⊢
      rcases hSlices g with ⟨hs1, hs2, hs3, _⟩
      rw [hs1, hs2, hs3] at hg
      have haEq : bitsOfFin Qn (e g).2.2.1 = M.evalAnswers A x (bitsOfFin Mm (e g).2.1) :=
        M.validAnswerVec_unique A x (bitsOfFin Mm (e g).2.1) _ hg.2
      have hfin := hg.1.1.2
      rw [← hg.1.2, haEq] at hfin
      exact hfin
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq] at hg₁ hg₂
      apply e.injective
      rcases hSlices g₁ with ⟨hs1₁, hs2₁, hs3₁, hs4₁⟩
      rcases hSlices g₂ with ⟨hs1₂, hs2₂, hs3₂, hs4₂⟩
      rw [hs1₁, hs2₁, hs3₁, hs4₁] at hg₁
      rw [hs1₂, hs2₂, hs3₂, hs4₂] at hg₂
      have h1 : (e g₁).1 = (e g₂).1 := bitsOfFin_inj (hg₁.1.2.symm.trans hg₂.1.2)
      have ha1 := M.validAnswerVec_unique A x (bitsOfFin Mm (e g₁).2.1) _ hg₁.2
      have ha2 := M.validAnswerVec_unique A x (bitsOfFin Mm (e g₂).2.1) _ hg₂.2
      have h3 : (e g₁).2.2.1 = (e g₂).2.2.1 := bitsOfFin_inj (by rw [ha1, ha2, h])
      have h4 : (e g₁).2.2.2 = (e g₂).2.2.2 :=
        bitsOfFin_inj (hg₁.1.1.1.trans hg₂.1.1.1.symm)
      exact Prod.ext h1 (Prod.ext h (Prod.ext h3 h4))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      have hv := M.evalAnswers_valid A x (bitsOfFin Mm w)
      have haLen' : (M.evalAnswers A x (bitsOfFin Mm w)).length = Qn := hv.1
      let aFin : Fin (2 ^ Qn) :=
        ⟨natOfBits (M.evalAnswers A x (bitsOfFin Mm w)), haLen' ▸ natOfBits_lt _⟩
      have haBits : bitsOfFin Qn aFin = M.evalAnswers A x (bitsOfFin Mm w) :=
        bitsOfFin_natOfBits_eq _ haLen'
      refine ⟨e.symm (xFin, (w, (aFin, ⟨0, Nat.two_pow_pos _⟩))), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
        decide_eq_true_eq]
      rcases hSlices (e.symm (xFin, (w, (aFin, ⟨0, Nat.two_pow_pos _⟩)))) with ⟨hs1, hs2, hs3, hs4⟩
      simp only [Equiv.apply_symm_apply, hxBits, haBits, bitsOfFin_zero] at hs1 hs2 hs3 hs4
      rw [hs1, hs2, hs3, hs4]
      exact ⟨⟨⟨rfl, hw⟩, rfl⟩, hv⟩
  change Bool.xor ((C.gateNeg ⟨D + 1, by omega⟩).eval0 (List.replicate n true)
      (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩))
    (decide (C.thresh ⟨D + 1, by omega⟩ n
      (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩) ≤
      (Finset.univ.filter fun g : Fin (2 ^ (C.width ⟨D + 1, by omega⟩).eval n) =>
        ((C.edge ⟨D + 1, by omega⟩).eval0 (List.replicate n true)
          (bitsOfFin ((C.width ⟨D + 2, by omega⟩).eval n) ⟨0, Nat.two_pow_pos _⟩ ++
            bitsOfFin ((C.width ⟨D + 1, by omega⟩).eval n) g) &&
          C.evalLayer x (D + 1) (by omega) g) = true).card)) = _
  rw [hgnTop, hthTop, hCntTop, Bool.false_xor, Bool.eq_iff_iff, decide_eq_true_eq,
    ← strict_maj_iff_ge_half_succ]
  exact (hM x).symm

/-- The empty language is decided by a `DLOGTIME`-uniform depth-`0` exponential-size threshold
circuit. -/
theorem emptyLang_inUniformExpTC0_zero : InUniformExpTC0 0 (fun _ => false) :=
  ⟨{ width := fun _ => PolyBound.const 0
     leafKind := .const false
     leafVal := .const false
     leafIdxBit := .const false
     edge := Fin.elim0
     threshBit := Fin.elim0
     gateNeg := Fin.elim0 }, fun _ => rfl⟩

/-- Every language in `PP = C_1^P` is decided by a `DLOGTIME`-uniform depth-`2` exponential-size
threshold circuit (`PP ⊆ exp-TC_2^0`). -/
theorem inCHLevel_one_to_expTC0 {L : Lang} (h : InPP L) : InUniformExpTC0 2 L :=
  inPPWith_of_expTC0 emptyLang_inUniformExpTC0_zero (inPP_subset_inPPWith (fun _ => false) h)

/-- Every language in `C_0^P = P` is decided by a `DLOGTIME`-uniform depth-`2` exponential-size
threshold circuit (`P ⊆ exp-TC_2^0`). -/
theorem inCHLevel_zero_to_expTC0 {L : Lang} (h : InCHLevel 0 L) : InUniformExpTC0 2 L :=
  inCHLevel_one_to_expTC0 (inP_subset_inPP h)

/-- Every language in `C_k^P` (`k ≥ 0`) is decided by a `DLOGTIME`-uniform depth-`(2 * k + 2)`
exponential-size threshold circuit (`C_k^P ⊆ exp-TC_{2k+2}^0`). -/
theorem inCHLevel_to_expTC0 : ∀ (k : Nat) {L : Lang},
    InCHLevel k L → InUniformExpTC0 (2 * k + 2) L
  | 0, _, h => inCHLevel_zero_to_expTC0 h
  | k + 1, _, ⟨A, hA, hL⟩ => by
      have hRec : InUniformExpTC0 (2 * k + 2) A := inCHLevel_to_expTC0 k hA
      have hStep : InUniformExpTC0 (2 * k + 2 + 2) _ := inPPWith_of_expTC0 hRec hL
      simpa [Nat.mul_add, Nat.add_assoc] using hStep

/-- Tight depth bound for positive levels of the Counting Hierarchy: every language in `C_k^P`
(`k ≥ 1`) is decided by a `DLOGTIME`-uniform depth-`(2 * k)` exponential-size threshold circuit. -/
theorem inCHLevel_pos_to_expTC0 : ∀ (k : Nat), 1 ≤ k → ∀ {L : Lang},
    InCHLevel k L → InUniformExpTC0 (2 * k) L
  | 0, hk, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _, h => inCHLevel_one_to_expTC0 ((chLevel_one_iff_pp _).mp h)
  | k + 2, _, _, ⟨A, hA, hL⟩ => by
      have hRec : InUniformExpTC0 (2 * (k + 1)) A :=
        inCHLevel_pos_to_expTC0 (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hA
      have hStep : InUniformExpTC0 (2 * (k + 1) + 2) _ := inPPWith_of_expTC0 hRec hL
      simpa [Nat.mul_add, Nat.add_assoc] using hStep

/-- **Allender–Wagner (1993) Flagship Theorem 1 (`CH = DLOGTIME-Uniform exp-TC^0`):**
A language belongs to the Counting Hierarchy `CH = ⋃_k C_k^P` if and only if it is decided by a
constant-depth `DLOGTIME`-uniform exponential-size threshold circuit family (`exp-TC^0`), with
explicit linear depth-level correspondence `exp-TC_d^0 ⊆ C_d^P` and `C_k^P ⊆ exp-TC_{2k+2}^0`. -/
theorem aw93_counting_hierarchy_eq_exp_tc0 (L : Lang) :
    InCH L ↔ InUniformExpTC0Any L := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨2 * k + 2, inCHLevel_to_expTC0 k hk⟩
  · rintro ⟨d, hd⟩
    exact ⟨d, inUniformExpTC0_to_inCHLevel d hd⟩

/-! ## Section 2: Exponential Padding and Scaling `TC^0` to `exp-TC^0 = CH` -/

/-- Exponential padding map `expPad x = x ++ [true] ++ 0^{2^{|x|+1} - (|x|+1)}` of exact length
`2 ^ (|x| + 1)` (Allender–Wagner 1993 scaling bridge between `TC^0` and linear-exponent `exp-TC^0`). -/
def expPad (x : Word) : Word :=
  x ++ [true] ++ List.replicate (2 ^ (x.length + 1) - (x.length + 1)) false

/-- Exact length of `expPad x`: `2 ^ (x.length + 1)`. -/
@[simp] theorem expPad_length (x : Word) : (expPad x).length = 2 ^ (x.length + 1) := by
  have hlt : x.length + 1 < 2 ^ (x.length + 1) := Nat.lt_two_pow_self
  simp [expPad]; omega

/-- `expPad` is injective on binary words. -/
theorem expPad_injective : Function.Injective expPad := by
  intro x y hxy
  have hlen : 2 ^ (x.length + 1) = 2 ^ (y.length + 1) := by
    rw [← expPad_length x, ← expPad_length y, hxy]
  have hxyLen : x.length = y.length := by
    have h1 := (Nat.pow_right_inj (show 1 < 2 by decide)).mp hlen
    omega
  have htk := congrArg (fun w => w.take x.length) hxy
  have htkX : (expPad x).take x.length = x := by
    simp only [expPad, List.append_assoc]
    rw [List.take_left' rfl]
  have htkY : (expPad y).take x.length = y := by
    simp only [expPad, List.append_assoc]
    rw [List.take_left' hxyLen.symm]
  rw [htkX, htkY] at htk
  exact htk

/-- Exponentially padded language `expPadLang L = { expPad x | x ∈ L }`. -/
noncomputable def expPadLang (L : Lang) : Lang :=
  fun y =>
    letI := Classical.propDecidable (∃ x : Word, expPad x = y)
    if h : ∃ x : Word, expPad x = y then L (Classical.choose h) else false

/-- `expPadLang L` agrees with `L` on every padded word `expPad x`. -/
@[simp] theorem expPadLang_expPad (L : Lang) (x : Word) : expPadLang L (expPad x) = L x := by
  unfold expPadLang
  have hex : ∃ z : Word, expPad z = expPad x := ⟨x, rfl⟩
  simp only [hex, ↓reduceDIte]
  exact congrArg L (expPad_injective (Classical.choose_spec hex))

/-- Exact `bitsOfNat` of `2 ^ (n + 1)`: `List.replicate (n + 1) false ++ [true]`. -/
theorem bitsOfNat_two_pow (n : Nat) :
    bitsOfNat (2 ^ (n + 1)) = List.replicate (n + 1) false ++ [true] := by
  unfold bitsOfNat
  have hlog : Nat.log 2 (2 ^ (n + 1)) = n + 1 := Nat.log_pow (by decide) (n + 1)
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n + 2
  · rw [bitsOfFin_getElem? _ _ (by omega)]
    by_cases hlt : k < n + 1
    · rw [List.getElem?_append_left (by simp [hlt]), List.getElem?_replicate]
      simp [hlt, show n + 1 ≠ k by omega]
    · have hkEq : k = n + 1 := by omega
      subst hkEq
      rw [List.getElem?_append_right (by simp), List.length_replicate]
      simp
  · rw [List.getElem?_eq_none (by simp [hlog]; omega),
      List.getElem?_eq_none (by simp; omega)]

/-- Run `p` with `in = bitsOfNat (2 ^ (n + 1)) = 0^{n+1} 1` (given `in = 1^n`, `wit = w`). -/
def WordProg.onExpPadBitsLen (p : WordProg) : WordProg :=
  .buildWit (PolyBound.mk 6 1)
    (.add (.mul (.const 2) (.add .inLen (.const 2))) (.add (.const 1) .witLen))
    (.ite (.neg (.le (.add .inLen (.const 2)) (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) (.add .inLen (.const 2)))
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) (.add .inLen (.const 2))) (.const 1)) (.var 0)))
          (.eq (.sub (.var 0) (.add .inLen (.const 3))) (.add .inLen (.const 1)))
          (.witBit (.sub (.var 0) (.add (.mul (.const 2) (.add .inLen (.const 2))) (.const 1)))))))
    (.swapWords
      (.subSlice (.const 0) .inLen (.const 0) (.const 0)
        (.withEnv0 (.unpackPairInClean p))))

/-- Exact semantics of `WordProg.onExpPadBitsLen`. -/
@[simp] theorem WordProg.eval_onExpPadBitsLen (p : WordProg) (x w : Word) (env : List Nat) :
    (WordProg.onExpPadBitsLen p).eval x w env = p.eval0 (bitsOfNat (2 ^ (x.length + 1))) w := by
  set n := x.length
  set bn := bitsOfNat (2 ^ (n + 1))
  have hbn : bn = List.replicate (n + 1) false ++ [true] := bitsOfNat_two_pow n
  have hbnLen : bn.length = n + 2 := by rw [hbn]; simp
  set bitP : WordProg :=
    .ite (.neg (.le (.add .inLen (.const 2)) (.var 0)))
      (.const true)
      (.ite (.eq (.var 0) (.add .inLen (.const 2)))
        (.const false)
        (.ite (.neg (.le (.add (.mul (.const 2) (.add .inLen (.const 2))) (.const 1)) (.var 0)))
          (.eq (.sub (.var 0) (.add .inLen (.const 3))) (.add .inLen (.const 1)))
          (.witBit (.sub (.var 0) (.add (.mul (.const 2) (.add .inLen (.const 2))) (.const 1))))))
  have hlenEq : min ((PolyBound.mk 6 1).eval (n + w.length))
      (2 * (n + 2) + (1 + w.length)) = 2 * (n + 2) + (1 + w.length) := by
    have h61 : (PolyBound.mk 6 1).eval (n + w.length) = 6 * (n + w.length + 1) := by
      simp [PolyBound.eval]
    omega
  have hbuilt : (List.ofFn fun k : Fin (min ((PolyBound.mk 6 1).eval (n + w.length))
      (2 * (n + 2) + (1 + w.length))) => bitP.eval x w (k.val :: env)) =
      pairWord bn w := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, hlenEq, pairWord_length, hbnLen]; omega
    · intro k _ hk2
      rw [List.getElem_ofFn]
      have hk_get : (pairWord bn w)[k]'hk2 = (pairWord bn w).getD k false := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk2]
      rw [hk_get, getD_pairWord, hbnLen]
      simp only [bitP, WordProg.eval, NatExpr.eval, List.getD_cons_zero]
      have hxlen : x.length = n := rfl
      rw [hxlen]
      by_cases h1 : k < n + 2
      · simp [h1, show ¬ n + 2 ≤ k by omega]
      · simp only [h1, show n + 2 ≤ k by omega, ↓reduceIte, decide_true, Bool.not_true,
          Bool.false_eq_true]
        by_cases h2 : k = n + 2
        · simp [h2]
        · simp only [h2, ↓reduceIte, decide_false, Bool.false_eq_true]
          by_cases h3 : k < 2 * (n + 2) + 1
          · simp only [h3, show ¬ 2 * (n + 2) + 1 ≤ k by omega, ↓reduceIte, decide_false,
              Bool.not_false]
            have hsubEq : k - (n + 2 + 1) = k - (n + 3) := by omega
            rw [hbn, hsubEq, List.getD_eq_getElem?_getD]
            by_cases h4 : k - (n + 3) < n + 1
            · rw [List.getElem?_append_left (by simp [h4]), List.getElem?_replicate]
              simp [h4, show k - (n + 3) ≠ n + 1 by omega]
            · have h4' : k - (n + 3) = n + 1 := by omega
              rw [h4', List.getElem?_append_right (by simp), List.length_replicate]
              simp
          · simp [h3, show 2 * (n + 2) + 1 ≤ k by omega]
  change (WordProg.unpackPairInClean p).eval
      (((List.ofFn fun k : Fin (min ((PolyBound.mk 6 1).eval (n + w.length))
        (2 * (n + 2) + (1 + w.length))) => bitP.eval x w (k.val :: env)).drop 0).take
        (List.ofFn fun k : Fin (min ((PolyBound.mk 6 1).eval (n + w.length))
        (2 * (n + 2) + (1 + w.length))) => bitP.eval x w (k.val :: env)).length)
      ((x.drop 0).take 0) [] = p.eval0 bn w
  rw [hbuilt, List.drop_zero, List.drop_zero, List.take_length, List.take_zero]
  exact WordProg.eval_unpackPairInClean p bn w [] []

private theorem testBit_top_of_lt_two_pow_succ {K a : Nat} (ha : a < 2 ^ (K + 1)) :
    a.testBit K = decide (2 ^ K ≤ a) := by
  have h2 : a < 2 ^ K + 2 ^ K := by rw [pow_succ, Nat.mul_two] at ha; exact ha
  rw [Nat.testBit_eq_decide_div_mod_eq]
  by_cases hge : 2 ^ K ≤ a
  · have hdiv : a / 2 ^ K = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    simp [hdiv, hge]
  · have hdiv : a / 2 ^ K = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv, hge]

private theorem mod_two_pow_of_lt_succ {K a : Nat} (ha : a < 2 ^ (K + 1)) :
    a % 2 ^ K = if 2 ^ K ≤ a then a - 2 ^ K else a := by
  have h2 : a < 2 ^ K + 2 ^ K := by rw [pow_succ, Nat.mul_two] at ha; exact ha
  by_cases hge : 2 ^ K ≤ a
  · simp only [hge, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
  · simp only [hge, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

private theorem lt_iff_exists_msb_diff : ∀ (K a b : Nat), a < 2 ^ K → b < 2 ^ K →
    (a < b ↔ ∃ j < K, a.testBit j = false ∧ b.testBit j = true ∧
      ∀ j' < K, j < j' → a.testBit j' = b.testBit j')
  | 0, a, b, ha, hb => by
      have ha0 : a = 0 := by simp at ha; omega
      have hb0 : b = 0 := by simp at hb; omega
      subst ha0; subst hb0
      simp
  | K + 1, a, b, ha, hb => by
      have haBit : a.testBit K = decide (2 ^ K ≤ a) := testBit_top_of_lt_two_pow_succ ha
      have hbBit : b.testBit K = decide (2 ^ K ≤ b) := testBit_top_of_lt_two_pow_succ hb
      by_cases hEq : a.testBit K = b.testBit K
      · have hModLt : a % 2 ^ K < b % 2 ^ K ↔ a < b := by
          rw [mod_two_pow_of_lt_succ ha, mod_two_pow_of_lt_succ hb]
          rw [haBit, hbBit] at hEq
          by_cases haGe : 2 ^ K ≤ a
          · have hbGe : 2 ^ K ≤ b := by
              have h1 := hEq.symm; simp [haGe] at h1; exact h1
            simp only [haGe, hbGe, ↓reduceIte]; omega
          · have hbGe : ¬ 2 ^ K ≤ b := by
              intro h; simp [haGe, h] at hEq
            simp only [haGe, hbGe, ↓reduceIte]
        rw [← hModLt, lt_iff_exists_msb_diff K (a % 2 ^ K) (b % 2 ^ K)
          (Nat.mod_lt _ (Nat.two_pow_pos K)) (Nat.mod_lt _ (Nat.two_pow_pos K))]
        constructor
        · rintro ⟨j, hjK, hja, hjb, hall⟩
          refine ⟨j, Nat.lt_succ_of_lt hjK, ?_, ?_, fun j' hj' hjj' => ?_⟩
          · rwa [Nat.testBit_mod_two_pow, decide_eq_true hjK, Bool.true_and] at hja
          · rwa [Nat.testBit_mod_two_pow, decide_eq_true hjK, Bool.true_and] at hjb
          · by_cases hj'K : j' < K
            · have h1 := hall j' hj'K hjj'
              rwa [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
                decide_eq_true hj'K, Bool.true_and, Bool.true_and] at h1
            · have : j' = K := by omega
              subst this; exact hEq
        · rintro ⟨j, hjK1, hja, hjb, hall⟩
          have hjK : j < K := by
            by_contra hge
            have hjEq : j = K := by omega
            subst hjEq
            rw [hja, hjb] at hEq
            exact Bool.noConfusion hEq
          refine ⟨j, hjK, ?_, ?_, fun j' hj'K hjj' => ?_⟩
          · rw [Nat.testBit_mod_two_pow, decide_eq_true hjK, Bool.true_and]; exact hja
          · rw [Nat.testBit_mod_two_pow, decide_eq_true hjK, Bool.true_and]; exact hjb
          · rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
              decide_eq_true hj'K, Bool.true_and, Bool.true_and]
            exact hall j' (Nat.lt_succ_of_lt hj'K) hjj'
      · cases haK : a.testBit K <;> cases hbK : b.testBit K
        · exact (hEq (haK.trans hbK.symm)).elim
        · have haLt : a < 2 ^ K := by
            rw [haBit] at haK; simp at haK; omega
          have hbGe : 2 ^ K ≤ b := by
            rw [hbBit] at hbK; simp at hbK; exact hbK
          constructor
          · intro _
            exact ⟨K, Nat.lt_succ_self K, haK, hbK, fun j' hj' hgt => by omega⟩
          · intro _; omega
        · have haGe : 2 ^ K ≤ a := by
            rw [haBit] at haK; simp at haK; exact haK
          have hbLt : b < 2 ^ K := by
            rw [hbBit] at hbK; simp at hbK; omega
          constructor
          · intro hlt; omega
          · rintro ⟨j, hj, hja, hjb, hall⟩
            by_cases hjK : j = K
            · subst hjK; rw [haK] at hja; exact Bool.noConfusion hja
            · have hK := hall K (Nat.lt_succ_self K) (by omega)
              exact (hEq hK).elim
        · exact (hEq (haK.trans hbK.symm)).elim

private theorem eq_iff_forall_testBit_lt (K a b : Nat) (ha : a < 2 ^ K) (hb : b < 2 ^ K) :
    a = b ↔ ∀ j < K, a.testBit j = b.testBit j := by
  constructor
  · rintro rfl _ _; rfl
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < K
    · exact hall j hj
    · have ha0 : a.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))
      have hb0 : b.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [ha0, hb0]

private theorem firstFalseIdx_ofFn_decide_lt (n idx : Nat) (h : idx < n) :
    firstFalseIdx (List.ofFn fun k : Fin n => decide (k.val < idx)) = idx := by
  have hsplit : (List.ofFn fun k : Fin n => decide (k.val < idx)) =
      List.replicate idx true ++ List.replicate (n - idx) false := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 _
      simp only [List.length_ofFn] at hi1
      simp only [List.getElem_ofFn]
      by_cases hlt : i < idx
      · rw [List.getElem_append_left (by simp [hlt]), List.getElem_replicate]
        simp [hlt]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        simp [hlt]
  rw [hsplit]
  have hcons : List.replicate (n - idx) false = false :: List.replicate (n - idx - 1) false := by
    cases hsub : n - idx with
    | zero => omega
    | succ m => simp [List.replicate_succ]
  rw [hcons]
  exact firstFalseIdx_replicate_true_false idx _

private def expTestBitTblBnd : PolyBound :=
  (PolyBound.mk 4 1).mul PolyBound.idPlusOne

private theorem expTestBitTblBnd_ge (n : Nat) :
    (n + 4) * (n + 1) ≤ expTestBitTblBnd.eval n := by
  rw [expTestBitTblBnd, PolyBound.eval_mul_eq, PolyBound.eval_idPlusOne]
  have h41 : (PolyBound.mk 4 1).eval n = 4 * (n + 1) := by simp [PolyBound.eval]
  rw [h41]
  exact Nat.mul_le_mul_right (n + 1) (by omega)

private def expIdxBitP (leafIdxBit : WordProg) (jE : NatExpr) : WordProg :=
  .buildWit (PolyBound.mk 2 1) (.add .witLen jE)
    (.ite (.neg (.le .witLen (.var 0))) (.witBit (.var 0)) (.const true))
    (WordProg.onExpPadBitsLen leafIdxBit)

private theorem eval_expIdxBitP (leafIdxBit : WordProg) (jE : NatExpr) (x w : Word)
    (env : List Nat) (hj : jE.eval x w env < x.length + 2) :
    (expIdxBitP leafIdxBit jE).eval x w env =
      leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1)))
        (w ++ List.replicate (jE.eval x w env) true) := by
  simp only [expIdxBitP, WordProg.eval, NatExpr.eval, WordProg.eval_onExpPadBitsLen]
  congr 1
  have hBnd : w.length + jE.eval x w env ≤ (PolyBound.mk 2 1).eval (x.length + w.length) := by
    have hp : (PolyBound.mk 2 1).eval (x.length + w.length) = 2 * (x.length + w.length + 1) := by
      simp [PolyBound.eval]
    omega
  have hmin : min ((PolyBound.mk 2 1).eval (x.length + w.length)) (w.length + jE.eval x w env) =
      w.length + jE.eval x w env := Nat.min_eq_right hBnd
  apply List.ext_getElem
  · rw [List.length_ofFn, hmin, List.length_append, List.length_replicate]
  · intro t ht1 _
    have ht : t < w.length + jE.eval x w env := by rw [List.length_ofFn, hmin] at ht1; exact ht1
    rw [List.getElem_ofFn]
    change (if (!decide (w.length ≤ t)) = true then w.getD t false else true) = _
    by_cases hlt : t < w.length
    · rw [List.getElem_append_left hlt]
      simp only [show ¬ w.length ≤ t by omega, decide_false, Bool.not_false, ↓reduceIte,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate]
      simp [show w.length ≤ t by omega]

private def expEqIdxP (leafIdxBit : WordProg) (aE : NatExpr) : WordProg :=
  WordProg.allRange (PolyBound.mk 2 1) (.add .inLen (.const 2))
    (.neg (.xor
      (testBitProg expTestBitTblBnd (aE.shift 1) (.add .inLen (.const 1))
        (.add .inLen (.const 4)) (.var 0))
      (expIdxBitP leafIdxBit (.var 0))))

private theorem bool_xor_eq_false_iff (a b : Bool) : (Bool.xor a b = false) ↔ a = b := by
  cases a <;> cases b <;> decide

private def expLtIdxP (leafIdxBit : WordProg) (aE : NatExpr) : WordProg :=
  WordProg.anyRange (PolyBound.mk 2 1) (.add .inLen (.const 2))
    (.conj
      (.neg (testBitProg expTestBitTblBnd (aE.shift 1) (.add .inLen (.const 1))
        (.add .inLen (.const 4)) (.var 0)))
      (.conj
        (expIdxBitP leafIdxBit (.var 0))
        (WordProg.allRange (PolyBound.mk 2 1) (.add .inLen (.const 2))
          (.disj (.le (.var 0) (.var 1))
            (.neg (.xor
              (testBitProg expTestBitTblBnd ((aE.shift 1).shift 1) (.add .inLen (.const 1))
                (.add .inLen (.const 4)) (.var 0))
              (expIdxBitP leafIdxBit (.var 0))))))))

private def expIdxLtP (leafIdxBit : WordProg) (aE : NatExpr) : WordProg :=
  WordProg.anyRange (PolyBound.mk 2 1) (.add .inLen (.const 2))
    (.conj
      (.neg (expIdxBitP leafIdxBit (.var 0)))
      (.conj
        (testBitProg expTestBitTblBnd (aE.shift 1) (.add .inLen (.const 1))
          (.add .inLen (.const 4)) (.var 0))
        (WordProg.allRange (PolyBound.mk 2 1) (.add .inLen (.const 2))
          (.disj (.le (.var 0) (.var 1))
            (.neg (.xor
              (expIdxBitP leafIdxBit (.var 0))
              (testBitProg expTestBitTblBnd ((aE.shift 1).shift 1) (.add .inLen (.const 1))
                (.add .inLen (.const 4)) (.var 0))))))))

private theorem natOfBits_testBit_ofFn (K : Nat) (f : Fin K → Bool) (j : Nat) (hj : j < K) :
    (natOfBits (List.ofFn f)).testBit j = f ⟨j, hj⟩ := by
  have h1 := bitsOfFin_natOfBits_eq (m' := K) (List.ofFn f) (by simp)
  have h2 := congrArg (fun l => l[j]?) h1
  rw [bitsOfFin_getElem? K _ hj] at h2
  simp [hj] at h2
  exact h2

private theorem eval_expEqIdxP (leafIdxBit : WordProg) (aE : NatExpr) (x w : Word)
    (env : List Nat) (ha : aE.eval x w env ≤ x.length) :
    (expEqIdxP leafIdxBit aE).eval x w env =
      decide (aE.eval x w env = natOfBits (List.ofFn fun j : Fin (x.length + 2) =>
        leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))) := by
  let idx := natOfBits (List.ofFn fun j : Fin (x.length + 2) =>
    leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))
  have haLt : aE.eval x w env < 2 ^ (x.length + 2) :=
    lt_of_le_of_lt ha (lt_trans (by omega) Nat.lt_two_pow_self)
  have hidxLt : idx < 2 ^ (x.length + 2) := by
    have h := natOfBits_lt (List.ofFn fun j : Fin (x.length + 2) =>
      leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))
    simpa [idx] using h
  have hBnd : x.length + 2 ≤ (PolyBound.mk 2 1).eval (x.length + w.length) := by
    have hp : (PolyBound.mk 2 1).eval (x.length + w.length) = 2 * (x.length + w.length + 1) := by
      simp [PolyBound.eval]
    omega
  rw [Bool.eq_iff_iff, expEqIdxP, WordProg.eval_allRange, decide_eq_true_eq,
    eq_iff_forall_testBit_lt (x.length + 2) _ idx haLt hidxLt]
  constructor
  · intro hall j hj
    have h1 := hall j (lt_of_lt_of_le hj hBnd) (by simpa [NatExpr.eval] using hj)
    simp only [WordProg.eval, Bool.not_eq_true', bool_xor_eq_false_iff] at h1
    rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
      (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
      (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length),
      eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj)] at h1
    simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero] at h1
    rw [h1]; dsimp only [idx]; rw [natOfBits_testBit_ofFn _ _ _ hj]
  · intro hall j _ hj
    simp only [NatExpr.eval] at hj
    simp only [WordProg.eval, Bool.not_eq_true', bool_xor_eq_false_iff]
    rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
      (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
      (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length),
      eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj)]
    simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero]
    rw [hall j hj, natOfBits_testBit_ofFn (x.length + 2) _ j hj]

private theorem eval_expLtIdxP (leafIdxBit : WordProg) (aE : NatExpr) (x w : Word)
    (env : List Nat) (ha : aE.eval x w env ≤ x.length) :
    (expLtIdxP leafIdxBit aE).eval x w env =
      decide (aE.eval x w env < natOfBits (List.ofFn fun j : Fin (x.length + 2) =>
        leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))) := by
  let idx := natOfBits (List.ofFn fun j : Fin (x.length + 2) =>
    leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))
  have haLt : aE.eval x w env < 2 ^ (x.length + 2) :=
    lt_of_le_of_lt ha (lt_trans (by omega) Nat.lt_two_pow_self)
  have hidxLt : idx < 2 ^ (x.length + 2) := by
    have h := natOfBits_lt (List.ofFn fun j : Fin (x.length + 2) =>
      leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))
    simpa [idx] using h
  have hBnd : x.length + 2 ≤ (PolyBound.mk 2 1).eval (x.length + w.length) := by
    have hp : (PolyBound.mk 2 1).eval (x.length + w.length) = 2 * (x.length + w.length + 1) := by
      simp [PolyBound.eval]
    omega
  rw [Bool.eq_iff_iff, expLtIdxP, WordProg.eval_anyRange, decide_eq_true_eq,
    lt_iff_exists_msb_diff (x.length + 2) _ idx haLt hidxLt]
  constructor
  · rintro ⟨j, _, hj, hbody⟩
    simp only [NatExpr.eval] at hj
    simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true'] at hbody
    obtain ⟨h1, h2, h3⟩ := hbody
    rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
      (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
      (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length)] at h1
    rw [eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj)] at h2
    simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero] at h1 h2
    rw [WordProg.eval_allRange] at h3
    refine ⟨j, hj, h1, ?_, fun j' hj' hjj' => ?_⟩
    · rw [natOfBits_testBit_ofFn (x.length + 2) _ j hj]; exact h2
    · have hstep := h3 j' (lt_of_lt_of_le hj' hBnd) (by simpa [NatExpr.eval] using hj')
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bool_xor_eq_false_iff] at hstep
      rcases hstep with hle | heq
      · omega
      · rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
          (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
          (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length),
          eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj')] at heq
        simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero] at heq
        rw [heq]; dsimp only [idx]; rw [natOfBits_testBit_ofFn _ _ _ hj']
  · rintro ⟨j, hj, h1, h2, h3⟩
    refine ⟨j, lt_of_lt_of_le hj hBnd, by simpa [NatExpr.eval] using hj, ?_⟩
    simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
        (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
        (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length)]
      simpa [NatExpr.eval] using h1
    · rw [eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj)]
      rw [natOfBits_testBit_ofFn (x.length + 2) _ j hj] at h2
      simpa [NatExpr.eval] using h2
    · rw [WordProg.eval_allRange]
      intro j' _ hj'
      simp only [NatExpr.eval] at hj'
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bool_xor_eq_false_iff]
      by_cases hle : j' ≤ j
      · exact Or.inl hle
      · right
        rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
          (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
          (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length),
          eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj')]
        simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero]
        rw [h3 j' hj' (by omega), natOfBits_testBit_ofFn (x.length + 2) _ j' hj']

private theorem eval_expIdxLtP (leafIdxBit : WordProg) (aE : NatExpr) (x w : Word)
    (env : List Nat) (ha : aE.eval x w env ≤ x.length) :
    (expIdxLtP leafIdxBit aE).eval x w env =
      decide (natOfBits (List.ofFn fun j : Fin (x.length + 2) =>
        leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true)) <
        aE.eval x w env) := by
  let idx := natOfBits (List.ofFn fun j : Fin (x.length + 2) =>
    leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))
  have haLt : aE.eval x w env < 2 ^ (x.length + 2) :=
    lt_of_le_of_lt ha (lt_trans (by omega) Nat.lt_two_pow_self)
  have hidxLt : idx < 2 ^ (x.length + 2) := by
    have h := natOfBits_lt (List.ofFn fun j : Fin (x.length + 2) =>
      leafIdxBit.eval0 (bitsOfNat (2 ^ (x.length + 1))) (w ++ List.replicate j.val true))
    simpa [idx] using h
  have hBnd : x.length + 2 ≤ (PolyBound.mk 2 1).eval (x.length + w.length) := by
    have hp : (PolyBound.mk 2 1).eval (x.length + w.length) = 2 * (x.length + w.length + 1) := by
      simp [PolyBound.eval]
    omega
  rw [Bool.eq_iff_iff, expIdxLtP, WordProg.eval_anyRange, decide_eq_true_eq,
    lt_iff_exists_msb_diff (x.length + 2) idx _ hidxLt haLt]
  constructor
  · rintro ⟨j, _, hj, hbody⟩
    simp only [NatExpr.eval] at hj
    simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true'] at hbody
    obtain ⟨h1, h2, h3⟩ := hbody
    rw [eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj)] at h1
    rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
      (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
      (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length)] at h2
    simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero] at h1 h2
    rw [WordProg.eval_allRange] at h3
    refine ⟨j, hj, ?_, h2, fun j' hj' hjj' => ?_⟩
    · rw [natOfBits_testBit_ofFn (x.length + 2) _ j hj]; exact h1
    · have hstep := h3 j' (lt_of_lt_of_le hj' hBnd) (by simpa [NatExpr.eval] using hj')
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bool_xor_eq_false_iff] at hstep
      rcases hstep with hle | heq
      · omega
      · rw [eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj'),
          eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
            (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
            (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length)] at heq
        simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero] at heq
        rw [natOfBits_testBit_ofFn (x.length + 2) _ j' hj', heq]
  · rintro ⟨j, hj, h1, h2, h3⟩
    refine ⟨j, lt_of_lt_of_le hj hBnd, by simpa [NatExpr.eval] using hj, ?_⟩
    simp only [WordProg.eval, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨?_, ?_, ?_⟩
    · rw [eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj)]
      rw [natOfBits_testBit_ofFn (x.length + 2) _ j hj] at h1
      simpa [NatExpr.eval] using h1
    · rw [eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
        (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
        (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length)]
      simpa [NatExpr.eval] using h2
    · rw [WordProg.eval_allRange]
      intro j' _ hj'
      simp only [NatExpr.eval] at hj'
      simp only [WordProg.eval, NatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', bool_xor_eq_false_iff]
      by_cases hle : j' ≤ j
      · exact Or.inl hle
      · right
        rw [eval_expIdxBitP _ _ _ _ _ (by simpa [NatExpr.eval] using hj'),
          eval_testBitProg expTestBitTblBnd _ _ _ _ _ _ _
            (by simp [NatExpr.eval]; omega) (by simp [NatExpr.eval]; omega)
            (by simpa [NatExpr.eval] using expTestBitTblBnd_ge x.length)]
        simp only [NatExpr.eval, NatExpr.eval_shift_one, List.getD_cons_zero]
        rw [← h3 j' hj' (by omega)]; dsimp only [idx]; rw [natOfBits_testBit_ofFn _ _ _ hj']

private def expScaleCircuit {d : Nat} (C : UniformTC0 d) : UniformExpTC0 d where
  width ℓ := PolyBound.mk (2 * C.widthMul ℓ) 1
  leafKind :=
    let c0 := C.widthMul ⟨0, Nat.zero_lt_succ d⟩
    .subSlice (.const 0) .inLen (.const 0) (.mul (.const c0) (.add .inLen (.const 2)))
      (.conj (WordProg.onExpPadBitsLen C.leafKind) (expIdxLtP C.leafIdxBit .inLen))
  leafVal :=
    let c0 := C.widthMul ⟨0, Nat.zero_lt_succ d⟩
    .subSlice (.const 0) .inLen (.const 0) (.mul (.const c0) (.add .inLen (.const 2)))
      (.ite (WordProg.onExpPadBitsLen C.leafKind)
        (.ite (expEqIdxP C.leafIdxBit .inLen)
          (.neg (WordProg.onExpPadBitsLen C.leafVal))
          (WordProg.onExpPadBitsLen C.leafVal))
        (WordProg.onExpPadBitsLen C.leafVal))
  leafIdxBit :=
    let c0 := C.widthMul ⟨0, Nat.zero_lt_succ d⟩
    .withEnv1 (.sub .witLen (.mul (.const (2 * c0)) (.add .inLen (.const 1))))
      (.subSlice (.const 0) .inLen (.const 0) (.mul (.const c0) (.add .inLen (.const 2)))
        (expLtIdxP C.leafIdxBit (.var 0)))
  edge ℓ :=
    let cHi := C.widthMul ℓ.succ
    let cLo := C.widthMul ℓ.castSucc
    let WHiE : NatExpr := .mul (.const (2 * cHi)) (.add .inLen (.const 1))
    let WLoE : NatExpr := .mul (.const (2 * cLo)) (.add .inLen (.const 1))
    let LHiE : NatExpr := .mul (.const cHi) (.add .inLen (.const 2))
    let LLoE : NatExpr := .mul (.const cLo) (.add .inLen (.const 2))
    .conj
      (WordProg.witAllFalse (PolyBound.mk (2 * cLo) 1) (.add WHiE LLoE) (.sub WLoE LLoE))
      (.buildWit (PolyBound.mk (2 * (cHi + cLo)) 1) (.add LHiE LLoE)
        (.ite (.neg (.le LHiE (.var 0)))
          (.witBit (.var 0))
          (.witBit (.add WHiE (.sub (.var 0) LHiE))))
        (WordProg.onExpPadBitsLen (C.edge ℓ)))
  threshBit ℓ :=
    let cHi := C.widthMul ℓ.succ
    let cLo := C.widthMul ℓ.castSucc
    let WHiE : NatExpr := .mul (.const (2 * cHi)) (.add .inLen (.const 1))
    let WLoE : NatExpr := .mul (.const (2 * cLo)) (.add .inLen (.const 1))
    let LHiE : NatExpr := .mul (.const cHi) (.add .inLen (.const 2))
    let LLoE : NatExpr := .mul (.const cLo) (.add .inLen (.const 2))
    let kE : NatExpr := .sub .witLen WHiE
    let padE : NatExpr := .sub WLoE LLoE
    .ite (.neg (.le padE kE))
      (.const false)
      (.buildWit (PolyBound.mk (2 * (cHi + cLo) + 2) 1) (.add LHiE (.sub kE padE))
        (.ite (.neg (.le LHiE (.var 0))) (.witBit (.var 0)) (.const true))
        (WordProg.onExpPadBitsLen (C.threshBit ℓ)))
  gateNeg ℓ :=
    let cHi := C.widthMul ℓ.succ
    .subSlice (.const 0) .inLen (.const 0) (.mul (.const cHi) (.add .inLen (.const 2)))
      (WordProg.onExpPadBitsLen (C.gateNeg ℓ))

private theorem bitsOfFin_take_emb {L W : Nat} (hLW : L ≤ W) (g : Fin (2 ^ L)) :
    (bitsOfFin W ⟨g.val, lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by decide) hLW)⟩).take L =
      bitsOfFin L g := by
  apply List.ext_getElem
  · simp [hLW]
  · intro i hi1 _
    simp only [List.length_take, bitsOfFin_length, Nat.min_eq_left hLW] at hi1
    simp [bitsOfFin]

private theorem bitsOfFin_drop_allFalse_iff {L W : Nat} (hLW : L ≤ W) (h : Fin (2 ^ W)) :
    (∀ t < W - L, (bitsOfFin W h).getD (L + t) false = false) ↔ h.val < 2 ^ L := by
  constructor
  · intro hall
    by_contra hge
    have hge' : 2 ^ L ≤ h.val := by omega
    have hpos : 0 < h.val := lt_of_lt_of_le (Nat.two_pow_pos L) hge'
    have hlogGe : L ≤ Nat.log 2 h.val := Nat.le_log_of_pow_le (by decide) hge'
    have hlogLt : Nat.log 2 h.val < W := by
      rw [Nat.log_lt_iff_lt_pow (by decide) (by omega)]
      exact h.isLt
    have hbitTrue : h.val.testBit (Nat.log 2 h.val) = true := by
      rw [testBit_top_of_lt_two_pow_succ (Nat.lt_pow_succ_log_self (by decide) h.val)]
      exact decide_eq_true (Nat.pow_log_le_self 2 (by omega))
    have hfalse := hall (Nat.log 2 h.val - L) (by omega)
    have hidx : L + (Nat.log 2 h.val - L) = Nat.log 2 h.val := by omega
    rw [hidx, List.getD_eq_getElem?_getD, bitsOfFin_getElem? W h hlogLt, Option.getD_some,
      hbitTrue] at hfalse
    exact Bool.noConfusion hfalse
  · intro hlt t ht
    rw [List.getD_eq_getElem?_getD, bitsOfFin_getElem? W h (by omega), Option.getD_some]
    exact Nat.testBit_eq_false_of_lt
      (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))

/-- Exponential padding scaling theorem (Allender–Wagner 1993): if the exponentially padded
language `expPadLang L` lies in `DLOGTIME`-uniform `TC_d^0`, then `L` lies in linear-exponent
`DLOGTIME`-uniform `exp-TC_d^0` at the exact same constant depth `d`. -/
theorem expPadLang_inUniformTC0_to_inLinExpTC0 {d : Nat} {L : Lang}
    (h : InUniformTC0 d (expPadLang L)) : InLinExpTC0 d L := by
  obtain ⟨C, hC⟩ := h
  refine ⟨expScaleCircuit C, fun _ => le_refl 1, fun x => ?_⟩
  let n := x.length
  let N := (expPad x).length
  have hN : N = 2 ^ (n + 1) := expPad_length x
  have hLogN : Nat.log 2 N = n + 1 := by rw [hN]; exact Nat.log_pow (by decide) (n + 1)
  have hLLeW : ∀ ℓ : Fin (d + 1), C.layerBits ℓ N ≤ ((expScaleCircuit C).width ℓ).eval n := by
    intro ℓ
    simp only [UniformTC0.layerBits, hLogN, expScaleCircuit, PolyBound.eval, pow_one]
    have h1 : 2 * C.widthMul ℓ * (n + 1) = C.widthMul ℓ * (2 * n + 2) := by ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (by omega)
  have hLayer : ∀ (k : Nat) (hk : k ≤ d)
      (g : Fin (2 ^ C.layerBits ⟨k, Nat.lt_succ_of_le hk⟩ N)),
      (expScaleCircuit C).evalLayer x k hk
        ⟨g.val, lt_of_lt_of_le g.isLt
          (Nat.pow_le_pow_right (by decide) (hLLeW ⟨k, Nat.lt_succ_of_le hk⟩))⟩ =
        C.evalLayer (expPad x) k hk g := by
    intro k
    induction k with
    | zero =>
        intro hk g
        let c0 := C.widthMul ⟨0, Nat.zero_lt_succ d⟩
        let L0 := C.layerBits ⟨0, Nat.zero_lt_succ d⟩ N
        let W0 := ((expScaleCircuit C).width ⟨0, Nat.zero_lt_succ d⟩).eval n
        have hL0eq : L0 = c0 * (n + 2) := by simp [L0, UniformTC0.layerBits, hLogN, c0]
        have hW0eq : W0 = 2 * c0 * (n + 1) := by simp [W0, expScaleCircuit, PolyBound.eval, c0]
        have hLW0 : L0 ≤ W0 := hLLeW ⟨0, Nat.zero_lt_succ d⟩
        let gBig : Fin (2 ^ W0) :=
          ⟨g.val, lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by decide) hLW0)⟩
        let gW := bitsOfFin W0 gBig
        let gLo := bitsOfFin L0 g
        have hgTake : gW.take L0 = gLo := bitsOfFin_take_emb hLW0 g
        let ones := List.replicate n true
        have honesLen : ones.length = n := List.length_replicate
        let bn := bitsOfNat (2 ^ (n + 1))
        let idx := natOfBits (List.ofFn fun j : Fin (n + 2) =>
          C.leafIdxBit.eval0 bn (gLo ++ List.replicate j.val true))
        have hL0C : C.widthMul ⟨0, Nat.zero_lt_succ d⟩ * (n + 2) = L0 := hL0eq.symm
        have hW0C : 2 * C.widthMul ⟨0, Nat.zero_lt_succ d⟩ * (n + 1) = W0 := hW0eq.symm
        have heqIdx : natOfBits (List.ofFn fun j : Fin (ones.length + 2) =>
            C.leafIdxBit.eval0 (bitsOfNat (2 ^ (ones.length + 1)))
              (gLo ++ List.replicate j.val true)) = idx := by
          congr 1
          apply List.ext_getElem
          · simp [honesLen]
          · intro j _ _
            simp [honesLen, bn]
        have hKind : (expScaleCircuit C).leafKind.eval0 ones gW =
            (C.leafKind.eval0 bn gLo && decide (idx < n)) := by
          simp only [expScaleCircuit, WordProg.eval0, WordProg.eval, NatExpr.eval, List.drop_zero,
            honesLen, hL0C, hgTake, WordProg.eval_onExpPadBitsLen]
          have hTakeOnes : ones.take n = ones := by rw [← honesLen, List.take_length]
          rw [hTakeOnes, eval_expIdxLtP _ _ _ _ _ (by simp [NatExpr.eval, honesLen]), heqIdx]
          simp only [NatExpr.eval, honesLen]
          rfl
        have hVal : (expScaleCircuit C).leafVal.eval0 ones gW =
            (if C.leafKind.eval0 bn gLo = true then
              if idx = n then !C.leafVal.eval0 bn gLo else C.leafVal.eval0 bn gLo
            else C.leafVal.eval0 bn gLo) := by
          simp only [expScaleCircuit, WordProg.eval0, WordProg.eval, NatExpr.eval, List.drop_zero,
            honesLen, hL0C, hgTake, WordProg.eval_onExpPadBitsLen]
          have hTakeOnes : ones.take n = ones := by rw [← honesLen, List.take_length]
          rw [hTakeOnes, eval_expEqIdxP _ _ _ _ _ (by simp [NatExpr.eval, honesLen]), heqIdx]
          simp only [NatExpr.eval, honesLen]
          change (if C.leafKind.eval0 bn gLo = true then
              if decide (n = idx) = true then !C.leafVal.eval0 bn gLo else C.leafVal.eval0 bn gLo
            else C.leafVal.eval0 bn gLo) =
            (if C.leafKind.eval0 bn gLo = true then
              if idx = n then !C.leafVal.eval0 bn gLo else C.leafVal.eval0 bn gLo
            else C.leafVal.eval0 bn gLo)
          cases C.leafKind.eval0 bn gLo <;> by_cases hEq : idx = n <;>
            simp [hEq, show n = idx ↔ idx = n from eq_comm]
        have hIdxBit : ∀ k' : Fin n,
            (expScaleCircuit C).leafIdxBit.eval0 ones (gW ++ List.replicate k'.val true) =
              decide (k'.val < idx) := by
          intro k'
          have htk : (gW ++ List.replicate k'.val true).take L0 = gLo := by
            rw [List.take_append_of_le_length (by rw [bitsOfFin_length]; exact hLW0)]
            exact hgTake
          have hsub : (gW ++ List.replicate k'.val true).length - W0 = k'.val := by
            simp [gW, bitsOfFin_length]
          simp only [expScaleCircuit, WordProg.eval0, WordProg.eval, NatExpr.eval, List.drop_zero,
            honesLen, hL0C, hW0C, hsub, htk]
          have hTakeOnes : ones.take n = ones := by rw [← honesLen, List.take_length]
          rw [hTakeOnes, eval_expLtIdxP _ _ _ _ _ (by simp [NatExpr.eval, honesLen])]
          simp only [NatExpr.eval, List.getD_cons_zero, heqIdx]
        change ((expScaleCircuit C).leafLit n gW).eval x = (C.leafLit N gLo).eval (expPad x)
        unfold UniformExpTC0.leafLit UniformTC0.leafLit
        have hidxC : natOfBits (List.ofFn fun j : Fin (Nat.log 2 N + 1) =>
            C.leafIdxBit.eval0 (bitsOfNat N) (gLo ++ List.replicate j.val true)) = idx := by
          congr 1
          apply List.ext_getElem
          · simp [hLogN]
          · intro j _ _
            simp [hN, bn]
        have hbnN : bitsOfNat N = bn := by simp [bn, hN]
        dsimp only
        rw [hKind, hVal, hidxC, hbnN]
        cases hck : C.leafKind.eval0 bn gLo with
        | false =>
            simp [LeafLit.eval]
        | true =>
            by_cases hlt : idx < n
            · have hne : idx ≠ n := by omega
              simp only [Bool.true_and, decide_eq_true hlt, hne, ↓reduceIte]
              have hff : firstFalseIdx (List.ofFn fun k' : Fin n =>
                  (expScaleCircuit C).leafIdxBit.eval0 ones (gW ++ List.replicate k'.val true)) =
                  idx := by
                have hfn : (List.ofFn fun k' : Fin n =>
                    (expScaleCircuit C).leafIdxBit.eval0 ones (gW ++ List.replicate k'.val true)) =
                    List.ofFn fun k' : Fin n => decide (k'.val < idx) := by
                  congr 1; funext k'; exact hIdxBit k'
                rw [hfn]
                exact firstFalseIdx_ofFn_decide_lt n idx hlt
              rw [hff]
              have hexpGet : (expPad x)[idx]?.getD false = x[idx]?.getD false := by
                simp only [expPad, List.append_assoc]
                rw [List.getElem?_append_left hlt]
              cases C.leafVal.eval0 bn gLo <;> simp [LeafLit.eval, hexpGet]
            · simp only [Bool.true_and, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte]
              by_cases heq : idx = n
              · have hexpGet : (expPad x)[n]?.getD false = true := by
                  simp only [expPad, List.append_assoc]
                  rw [List.getElem?_append_right (le_refl _)]
                  simp
                cases C.leafVal.eval0 bn gLo <;> simp [LeafLit.eval, heq, hexpGet]
              · have hgt : n < idx := by omega
                have hexpGet : (expPad x)[idx]?.getD false = false := by
                  simp only [expPad, List.append_assoc]
                  rw [List.getElem?_append_right (by omega)]
                  have hsub : idx - x.length = (idx - x.length - 1) + 1 := by omega
                  rw [hsub]
                  simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ]
                  by_cases hrep : idx - x.length - 1 < 2 ^ (x.length + 1) - (x.length + 1)
                  · rw [List.getElem?_replicate]; simp [hrep]
                  · rw [List.getElem?_eq_none (by simp; omega)]; rfl
                cases C.leafVal.eval0 bn gLo <;> simp [LeafLit.eval, heq, hexpGet]
    | succ k ih =>
        intro hk g
        let ℓ : Fin d := ⟨k, hk⟩
        let cHi := C.widthMul ℓ.succ
        let cLo := C.widthMul ℓ.castSucc
        let LHi := C.layerBits ℓ.succ N
        let LLo := C.layerBits ℓ.castSucc N
        let WHi := ((expScaleCircuit C).width ℓ.succ).eval n
        let WLo := ((expScaleCircuit C).width ℓ.castSucc).eval n
        have hLHiEq : LHi = cHi * (n + 2) := by simp [LHi, UniformTC0.layerBits, hLogN, cHi]
        have hLLoEq : LLo = cLo * (n + 2) := by simp [LLo, UniformTC0.layerBits, hLogN, cLo]
        have hWHiEq : WHi = 2 * cHi * (n + 1) := by simp [WHi, expScaleCircuit, PolyBound.eval, cHi]
        have hWLoEq : WLo = 2 * cLo * (n + 1) := by simp [WLo, expScaleCircuit, PolyBound.eval, cLo]
        have hLWHi : LHi ≤ WHi := hLLeW ℓ.succ
        have hLWLo : LLo ≤ WLo := hLLeW ℓ.castSucc
        let gBig : Fin (2 ^ WHi) :=
          ⟨g.val, lt_of_lt_of_le g.isLt (Nat.pow_le_pow_right (by decide) hLWHi)⟩
        let gW := bitsOfFin WHi gBig
        let gLo := bitsOfFin LHi g
        have hgTake : gW.take LHi = gLo := bitsOfFin_take_emb hLWHi g
        let ones := List.replicate n true
        have honesLen : ones.length = n := List.length_replicate
        let bn := bitsOfNat (2 ^ (n + 1))
        have hbnN : bitsOfNat N = bn := by simp [bn, hN]
        have hLHiC : C.widthMul ℓ.succ * (n + 2) = LHi := hLHiEq.symm
        have hLLoC : C.widthMul ℓ.castSucc * (n + 2) = LLo := hLLoEq.symm
        have hWHiC : 2 * C.widthMul ℓ.succ * (n + 1) = WHi := hWHiEq.symm
        have hWLoC : 2 * C.widthMul ℓ.castSucc * (n + 1) = WLo := hWLoEq.symm
        have hNeg : ((expScaleCircuit C).gateNeg ℓ).eval0 ones gW =
            (C.gateNeg ℓ).eval0 bn gLo := by
          have hTakeOnes : ones.take n = ones := by rw [← honesLen, List.take_length]
          simp only [expScaleCircuit, WordProg.eval0, WordProg.eval, NatExpr.eval, List.drop_zero,
            honesLen, hTakeOnes, hLHiC, hgTake, WordProg.eval_onExpPadBitsLen]
          rfl
        have hThresh : (expScaleCircuit C).thresh ℓ n gW = C.thresh ℓ N gLo := by
          unfold UniformExpTC0.thresh UniformTC0.thresh
          dsimp only
          rw [hbnN, eq_comm, ← natOfBitsMSB_zeros_append (WLo - LLo), eq_comm]
          congr 1
          apply List.ext_getElem
          · simp only [List.length_ofFn, List.length_append, List.length_replicate]
            change WLo + 1 = WLo - LLo + (LLo + 1)
            omega
          · intro i hi1 _
            have hi : i < WLo + 1 := by simpa [List.length_ofFn] using hi1
            rw [List.getElem_ofFn]
            have hsubI : (gW ++ List.replicate i true).length - WHi = i := by
              simp [gW, bitsOfFin_length]
            have hCond : (WordProg.neg (.le
                (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                  (.mul (.const cLo) (.add .inLen (.const 2))))
                (.sub .witLen (.mul (.const (2 * cHi)) (.add .inLen (.const 1)))))).eval
                ones (gW ++ List.replicate i true) [] = decide (i < WLo - LLo) := by
              simp only [WordProg.eval, NatExpr.eval, honesLen, ← hWHiEq, ← hWLoEq, ← hLLoEq, hsubI]
              by_cases h : i < WLo - LLo
              · simp [h, show ¬ WLo - LLo ≤ i by omega]
              · simp [h, show WLo - LLo ≤ i by omega]
            by_cases hpad : i < WLo - LLo
            · have hlenPad : i < (List.replicate (WLo - LLo) false).length := by simp [hpad]
              rw [List.getElem_append_left hlenPad, List.getElem_replicate]
              dsimp only [expScaleCircuit, WordProg.eval0]
              rw [WordProg.eval]
              change (if (WordProg.neg (.le
                  (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                    (.mul (.const cLo) (.add .inLen (.const 2))))
                  (.sub .witLen (.mul (.const (2 * cHi)) (.add .inLen (.const 1)))))).eval
                  ones (gW ++ List.replicate i true) [] = true then _ else _) = false
              rw [hCond]
              simp [hpad, WordProg.eval]
            · have hlenPad : (List.replicate (WLo - LLo) false).length ≤ i := by simp; omega
              rw [List.getElem_append_right hlenPad, List.getElem_ofFn]
              dsimp only
              rw [List.length_replicate]
              dsimp only [expScaleCircuit, WordProg.eval0]
              rw [WordProg.eval]
              change (if (WordProg.neg (.le
                  (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                    (.mul (.const cLo) (.add .inLen (.const 2))))
                  (.sub .witLen (.mul (.const (2 * cHi)) (.add .inLen (.const 1)))))).eval
                  ones (gW ++ List.replicate i true) [] = true then _ else _) =
                (C.threshBit ℓ).eval0 bn (gLo ++ List.replicate (i - (WLo - LLo)) true)
              rw [hCond]
              simp only [decide_eq_false hpad, Bool.false_eq_true, ↓reduceIte, WordProg.eval,
                WordProg.eval_onExpPadBitsLen, List.length_replicate]
              change (C.threshBit ℓ).eval0 bn _ = (C.threshBit ℓ).eval0 bn _
              congr 1
              have hLenT : (NatExpr.add (.mul (.const cHi) (.add .inLen (.const 2)))
                  (.sub (.sub .witLen (.mul (.const (2 * cHi)) (.add .inLen (.const 1))))
                    (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                      (.mul (.const cLo) (.add .inLen (.const 2)))))).eval
                  ones (gW ++ List.replicate i true) [] = LHi + (i - (WLo - LLo)) := by
                simp only [NatExpr.eval, honesLen, ← hLHiEq, ← hLLoEq, ← hWHiEq, ← hWLoEq, hsubI]
              have hBndT : LHi + (i - (WLo - LLo)) ≤
                  (PolyBound.mk (2 * (cHi + cLo) + 2) 1).eval
                    (n + (gW ++ List.replicate i true).length) := by
                have hp : (PolyBound.mk (2 * (cHi + cLo) + 2) 1).eval
                    (n + (gW ++ List.replicate i true).length) =
                    (2 * (cHi + cLo) + 2) * (n + (gW ++ List.replicate i true).length + 1) := by
                  simp [PolyBound.eval]
                rw [hp]
                have h1 : LHi + (i - (WLo - LLo)) ≤ LHi + LLo := by omega
                have h2 : LHi + LLo ≤ WHi + WLo := by omega
                have h3 : WHi + WLo = 2 * (cHi + cLo) * (n + 1) := by
                  rw [hWHiEq, hWLoEq]; ring
                have h4 : 2 * (cHi + cLo) * (n + 1) ≤
                    (2 * (cHi + cLo) + 2) * (n + (gW ++ List.replicate i true).length + 1) :=
                  Nat.mul_le_mul (by omega) (by omega)
                omega
              have hminT : min ((PolyBound.mk (2 * (cHi + cLo) + 2) 1).eval
                  (n + (gW ++ List.replicate i true).length)) (LHi + (i - (WLo - LLo))) =
                  LHi + (i - (WLo - LLo)) := Nat.min_eq_right hBndT
              apply List.ext_getElem
              · simp only [List.length_ofFn]
                change min ((PolyBound.mk (2 * (cHi + cLo) + 2) 1).eval
                    (n + (gW ++ List.replicate i true).length))
                    ((NatExpr.add (.mul (.const cHi) (.add .inLen (.const 2)))
                      (.sub (.sub .witLen (.mul (.const (2 * cHi)) (.add .inLen (.const 1))))
                        (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                          (.mul (.const cLo) (.add .inLen (.const 2)))))).eval
                      ones (gW ++ List.replicate i true) []) =
                  (gLo ++ List.replicate (i - (WLo - LLo)) true).length
                rw [hLenT, hminT, List.length_append, bitsOfFin_length, List.length_replicate]
              · intro t ht1 _
                have ht : t < LHi + (i - (WLo - LLo)) := by
                  rw [List.length_ofFn] at ht1
                  change t < min ((PolyBound.mk (2 * (cHi + cLo) + 2) 1).eval
                    (n + (gW ++ List.replicate i true).length))
                    ((NatExpr.add (.mul (.const cHi) (.add .inLen (.const 2)))
                      (.sub (.sub .witLen (.mul (.const (2 * cHi)) (.add .inLen (.const 1))))
                        (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                          (.mul (.const cLo) (.add .inLen (.const 2)))))).eval
                      ones (gW ++ List.replicate i true) []) at ht1
                  rwa [hLenT, hminT] at ht1
                rw [List.getElem_ofFn]
                simp only [NatExpr.eval, List.getD_cons_zero,
                  List.length_replicate, hLHiC]
                change (if (!decide (LHi ≤ t)) = true then
                    (gW ++ List.replicate i true).getD t false else true) = _
                by_cases hlt : t < LHi
                · rw [List.getElem_append_left (by simp [gLo, bitsOfFin_length, hlt])]
                  simp only [show ¬ LHi ≤ t by omega, decide_false, Bool.not_false, ↓reduceIte,
                    List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (show t < gW.length by simp [gW, bitsOfFin_length]; omega)]
                  have htg : gW[t]? = gLo[t]? := by
                    rw [← hgTake, List.getElem?_take_of_lt hlt]
                  rw [htg, List.getElem?_eq_getElem (by simp [gLo, bitsOfFin_length, hlt]),
                    Option.getD_some]
                · rw [List.getElem_append_right (by simp [gLo, bitsOfFin_length]; omega),
                    List.getElem_replicate]
                  simp [show LHi ≤ t by omega]
        have hEdgeEval : ∀ hBig : Fin (2 ^ WLo),
            ((expScaleCircuit C).edge ℓ).eval0 ones (gW ++ bitsOfFin WLo hBig) =
              (decide (hBig.val < 2 ^ LLo) &&
                (C.edge ℓ).eval0 bn (gLo ++ (bitsOfFin WLo hBig).take LLo)) := by
          intro hBig
          let hW := bitsOfFin WLo hBig
          have hAllF : (WordProg.witAllFalse (PolyBound.mk (2 * cLo) 1)
              (.add (.mul (.const (2 * cHi)) (.add .inLen (.const 1)))
                (.mul (.const cLo) (.add .inLen (.const 2))))
              (.sub (.mul (.const (2 * cLo)) (.add .inLen (.const 1)))
                (.mul (.const cLo) (.add .inLen (.const 2))))).eval ones (gW ++ hW) [] =
              decide (hBig.val < 2 ^ LLo) := by
            have hBndF : WLo - LLo ≤
                (PolyBound.mk (2 * cLo) 1).eval (n + (gW ++ hW).length) := by
              have hp : (PolyBound.mk (2 * cLo) 1).eval (n + (gW ++ hW).length) =
                  2 * cLo * (n + (gW ++ hW).length + 1) := by simp [PolyBound.eval]
              rw [hp]
              have h1 : WLo ≤ 2 * cLo * (n + (gW ++ hW).length + 1) := by
                rw [hWLoEq]
                exact Nat.mul_le_mul_left _ (by omega)
              omega
            rw [Bool.eq_iff_iff, WordProg.eval_witAllFalse _ _ _ _ _ _
              (by simp only [NatExpr.eval, honesLen, ← hWLoEq, ← hLLoEq]; exact hBndF),
              decide_eq_true_eq, ← bitsOfFin_drop_allFalse_iff hLWLo hBig]
            simp only [NatExpr.eval, honesLen, ← hWHiEq, ← hWLoEq, ← hLLoEq]
            constructor <;> intro hall t ht
            · have h1 := hall t ht
              have hget : (gW ++ hW).getD (WHi + LLo + t) false = hW.getD (LLo + t) false := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by simp [gW, bitsOfFin_length]; omega)]
                simp [gW, bitsOfFin_length, Nat.add_assoc]
              rwa [hget] at h1
            · have h1 := hall t ht
              have hget : (gW ++ hW).getD (WHi + LLo + t) false = hW.getD (LLo + t) false := by
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_right (by simp [gW, bitsOfFin_length]; omega)]
                simp [gW, bitsOfFin_length, Nat.add_assoc]
              rwa [hget]
          simp only [expScaleCircuit, WordProg.eval0, WordProg.eval]
          rw [hAllF]
          congr 1
          simp only [NatExpr.eval, honesLen, WordProg.eval_onExpPadBitsLen]
          congr 1
          have hBndE : LHi + LLo ≤
              (PolyBound.mk (2 * (cHi + cLo)) 1).eval (n + (gW ++ hW).length) := by
            have hp : (PolyBound.mk (2 * (cHi + cLo)) 1).eval (n + (gW ++ hW).length) =
                2 * (cHi + cLo) * (n + (gW ++ hW).length + 1) := by simp [PolyBound.eval]
            rw [hp]
            have h1 : LHi + LLo ≤ WHi + WLo := by omega
            have h2 : WHi + WLo = 2 * (cHi + cLo) * (n + 1) := by rw [hWHiEq, hWLoEq]; ring
            have h3 : 2 * (cHi + cLo) * (n + 1) ≤
                2 * (cHi + cLo) * (n + (gW ++ hW).length + 1) :=
              Nat.mul_le_mul_left _ (by omega)
            omega
          have hminE : min ((PolyBound.mk (2 * (cHi + cLo)) 1).eval (n + (gW ++ hW).length))
              (LHi + LLo) = LHi + LLo := Nat.min_eq_right hBndE
          apply List.ext_getElem
          · simp only [List.length_ofFn, hLHiC, hLLoC]
            change min ((PolyBound.mk (2 * (cHi + cLo)) 1).eval (n + (gW ++ hW).length))
                (LHi + LLo) = (gLo ++ hW.take LLo).length
            rw [hminE, List.length_append, bitsOfFin_length, List.length_take,
              bitsOfFin_length, Nat.min_eq_left hLWLo]
          · intro t ht1 _
            have ht : t < LHi + LLo := by
              rw [List.length_ofFn, hLHiC, hLLoC] at ht1
              change t < min ((PolyBound.mk (2 * (cHi + cLo)) 1).eval (n + (gW ++ hW).length))
                (LHi + LLo) at ht1
              rwa [hminE] at ht1
            rw [List.getElem_ofFn]
            simp only [List.getD_cons_zero, hLHiC, hWHiC]
            change (if (!decide (LHi ≤ t)) = true then (gW ++ hW).getD t false
              else (gW ++ hW).getD (WHi + (t - LHi)) false) = _
            by_cases hlt : t < LHi
            · rw [List.getElem_append_left (by simp [gLo, bitsOfFin_length, hlt])]
              simp only [show ¬ LHi ≤ t by omega, decide_false, Bool.not_false, ↓reduceIte,
                List.getD_eq_getElem?_getD,
                List.getElem?_append_left (show t < gW.length by simp [gW, bitsOfFin_length]; omega)]
              have htg : gW[t]? = gLo[t]? := by rw [← hgTake, List.getElem?_take_of_lt hlt]
              rw [htg, List.getElem?_eq_getElem (by simp [gLo, bitsOfFin_length, hlt]),
                Option.getD_some]
            · rw [List.getElem_append_right (by simp [gLo, bitsOfFin_length]; omega)]
              simp only [show LHi ≤ t by omega, decide_true, Bool.not_true, Bool.false_eq_true,
                ↓reduceIte, List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (by simp [gW, bitsOfFin_length])]
              simp only [gW, bitsOfFin_length, Nat.add_sub_cancel_left]
              rw [List.getElem?_eq_getElem (show t - LHi < hW.length by simp [hW, bitsOfFin_length]; omega),
                Option.getD_some]
              simp only [gLo, bitsOfFin_length, List.getElem_take]
              rfl
        have hCntEq : (Finset.univ.filter fun hBig : Fin (2 ^ WLo) =>
            (((expScaleCircuit C).edge ℓ).eval0 ones (gW ++ bitsOfFin WLo hBig) &&
              (expScaleCircuit C).evalLayer x k (Nat.le_of_succ_le hk) hBig) = true).card =
            (Finset.univ.filter fun h : Fin (2 ^ LLo) =>
              ((C.edge ℓ).eval0 bn (gLo ++ bitsOfFin LLo h) &&
                C.evalLayer (expPad x) k (Nat.le_of_succ_le hk) h) = true).card := by
          symm
          refine Finset.card_bij
            (fun h _ => ⟨h.val, lt_of_lt_of_le h.isLt (Nat.pow_le_pow_right (by decide) hLWLo)⟩)
            (fun h hh => ?_)
            (fun h₁ _ h₂ _ he => by ext; simpa using congrArg Fin.val he)
            (fun hBig hhBig => ?_)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
            rw [hEdgeEval, decide_eq_true h.isLt, Bool.true_and, bitsOfFin_take_emb hLWLo h,
              ih (Nat.le_of_succ_le hk) h]
            exact hh
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hhBig
            rw [hEdgeEval, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hhBig
            obtain ⟨⟨hLtBig, hEdgeBig⟩, hLayBig⟩ := hhBig
            refine ⟨⟨hBig.val, hLtBig⟩, ?_, by ext; rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true]
            have hEmbEq : (⟨hBig.val, lt_of_lt_of_le hLtBig
                (Nat.pow_le_pow_right (by decide) hLWLo)⟩ : Fin (2 ^ WLo)) = hBig := by
              ext; rfl
            have hTk := bitsOfFin_take_emb hLWLo ⟨hBig.val, hLtBig⟩
            rw [hEmbEq] at hTk
            have hIH := ih (Nat.le_of_succ_le hk) ⟨hBig.val, hLtBig⟩
            rw [hEmbEq] at hIH
            exact ⟨by rwa [hTk] at hEdgeBig, by rwa [hIH] at hLayBig⟩
        change Bool.xor (((expScaleCircuit C).gateNeg ℓ).eval0 ones gW)
            (decide ((expScaleCircuit C).thresh ℓ n gW ≤
              (Finset.univ.filter fun hBig : Fin (2 ^ WLo) =>
                (((expScaleCircuit C).edge ℓ).eval0 ones (gW ++ bitsOfFin WLo hBig) &&
                  (expScaleCircuit C).evalLayer x k (Nat.le_of_succ_le hk) hBig) = true).card)) =
          Bool.xor ((C.gateNeg ℓ).eval0 (bitsOfNat N) gLo)
            (decide (C.thresh ℓ N gLo ≤
              (Finset.univ.filter fun h : Fin (2 ^ LLo) =>
                ((C.edge ℓ).eval0 (bitsOfNat N) (gLo ++ bitsOfFin LLo h) &&
                  C.evalLayer (expPad x) k (Nat.le_of_succ_le hk) h) = true).card))
        rw [hNeg, hThresh, hbnN, hCntEq]
  have hOut := hLayer d (le_refl d) ⟨0, Nat.two_pow_pos _⟩
  calc (expScaleCircuit C).eval x = C.eval (expPad x) := hOut
    _ = expPadLang L (expPad x) := hC (expPad x)
    _ = L x := expPadLang_expPad L x

/-- **Allender–Wagner (1993) Flagship Theorem 2 (Scaling `TC^0` to `exp-TC^0 = CH`):**
Unifies the polynomial-size circuit containment `DLOGTIME`-uniform `TC^0 ⊆ P ⊆ CH ⊆ PSPACE`, the
exact exponential-padding scaling law `expPadLang L ∈ TC_d^0 → L ∈ lin-exp-TC_d^0 ⊆ C_d^P`, and
the exact collapse equivalence `(CH = PSPACE) ↔ (exp-TC^0 = PSPACE)`. -/
theorem aw93_tc0_scaled_to_ch :
    (∀ L, InUniformTC0Any L → InP L) ∧
    (∀ L, InP L → InCH L) ∧
    (∀ L, InCH L → InPSPACE L) ∧
    (∀ d L, InUniformTC0 d (expPadLang L) → InLinExpTC0 d L ∧ InCHLevel d L) ∧
    ((∀ L, InCH L ↔ InPSPACE L) ↔ (∀ L, InUniformExpTC0Any L ↔ InPSPACE L)) := by
  refine ⟨fun _ ⟨_, h⟩ => inUniformTC0_subset_inP h,
    fun _ h => ⟨0, h⟩,
    fun L ⟨k, hk⟩ => chLevel_subset_pspace k L hk,
    fun d L h => ?_, ?_⟩
  · rcases expPadLang_inUniformTC0_to_inLinExpTC0 h with ⟨C, hDeg, hEval⟩
    exact ⟨⟨C, hDeg, hEval⟩, inUniformExpTC0_to_inCHLevel d ⟨C, hEval⟩⟩
  · constructor
    · intro hEq L
      exact (aw93_counting_hierarchy_eq_exp_tc0 L).symm.trans (hEq L)
    · intro hEq L
      exact (aw93_counting_hierarchy_eq_exp_tc0 L).trans (hEq L)

end PNP.AW93CHEquivAndScalingCore

/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DF98UniformHardnessAndTallyModelCore

/-!
# Downey–Fortnow Uniformly Hard Languages: Equivalences & Separations

This module establishes the three flagship theorems of Downey & Fortnow (1998, 2003),
*"Uniformly hard languages"*, *Theoretical Computer Science* **298**(2):303–315
(`doi:10.1016/s0304-3975(02)00810-1`; CCC '98, pp. 228–234, `doi:10.1109/ccc.1998.694610`),
over the concrete clocked `WordProg` model from `PNP.DF98UniformHardnessAndTallyModelCore`:

1. **Unconditional `P`-Uniformly Hard Language in `E ⊆ EXP`** (`df98_exists_uniformly_hard_in_exp`,
   `df98_uniform_hard_infinitely_many_lengths`): an explicit language `uHard ∈ InE ⊆ InEXP`
   equipped with a polynomial-time (`PolyFn`) witness finder defeating every clocked `P`-machine
   at arbitrarily large lengths (`≥ m`), while admitting an infinite `InP` subset of its
   complement (`¬ IsPBiImmune uHard`).
2. **`NP` Uniform Hardness Equivalence & Self-Reducible `CNF-SAT`** (`df98_np_has_uniformly_hard_iff_p_ne_np`,
   `df98_sat_uniformly_hard_via_self_reducibility`, `df98_p_ne_np_implies_sat_effectively_refutable`):
   - `InNP L → InEXP L → ComputableLang L`, yielding `(∃ L, InNP L ∧ IsRecUniformlyHard L) ↔
     (∃ L, InNP L ∧ ¬ InP L)`;
   - bitmask-clause `CNFFormula` and `satCNFLang ∈ InNP` with exact Boolean self-reducibility,
     local consistency check `cnfLocalCheck`, prefix search dichotomy `prefixSearch_dichotomy`,
     and an effective local-defect refuter calling only `clockedPRunW`.
3. **Refuters / `P`-Printability & `P`-Finder vs Recursive-Finder Separation in `EXP`**
   (`df98_p_finder_for_sat_implies_refuter_and_p_printable`,
   `df98_exists_non_p_uniformly_hard_in_exp_not_in_p`): a delayed-diagonalization tally language
   `delayedDiagLang ∈ InE ⊆ InEXP` with `IsTally delayedDiagLang`, `¬ InP delayedDiagLang`,
   `IsRecUniformlyHard delayedDiagLang`, `IsRecInfUniformlyHard delayedDiagLang`, and
   `¬ IsPUniformlyHard delayedDiagLang`, unconditionally separating polynomial-time witness
   finders from computable witness finders inside `E ⊆ EXP`.
-/

namespace PNP.DF98UniformHardnessEquivAndSeparationCore

open PNP.DF98UniformHardnessAndTallyModelCore

/-! ## Section 1: Flagship Theorem 1 — Unconditional `P`-Uniformly Hard Language in `E ⊆ EXP` -/

/-- Eliminate an `EvalTo` derivation into the `∃ s ≤ B, evalWord ... B = some (v, s, [])` form. -/
theorem evalTo_bound_elim {O p env v s B} (h : EvalTo O p env v s []) (hle : s ≤ B) :
    ∃ s' ≤ B, evalWord O p env B = some (v, s', []) :=
  ⟨s, hle, h.2 B hle⟩

/-- Transport the output word of an `EvalTo` derivation along an equality `v = v'`. -/
theorem evalTo_congr_out {O p env v v' s qs} (h : EvalTo O p env v s qs) (heq : v = v') :
    EvalTo O p env v' s qs :=
  heq ▸ h

/-- Transport the query list of an `EvalTo` derivation along an equality `qs = qs'`. -/
theorem evalTo_congr_qs {O p env v s qs qs'} (h : EvalTo O p env v s qs) (heq : qs = qs') :
    EvalTo O p env v s qs' :=
  heq ▸ h

/-- Transport the output word of an `EvalLoopTo` derivation along an equality `v = v'`. -/
theorem evalLoopTo_congr_out {O step env ws acc v v' s qs}
    (h : EvalLoopTo O step env ws acc v s qs) (heq : v = v') :
    EvalLoopTo O step env ws acc v' s qs :=
  heq ▸ h

/-- Unary conversion program `toTallyProg e`: outputs `tallyWord w.length` in linear time. -/
def toTallyProg (e : WordProg) : WordProg :=
  .loopBits e (.const []) (.unary (.consBit true) (.var 1))

/-- `toTallyProg e` is oracle-free whenever `e` is. -/
theorem toTallyProg_oracleFree {e : WordProg} (he : OracleFree e) : OracleFree (toTallyProg e) := by
  unfold OracleFree at he ⊢
  simp [toTallyProg, isOracleFree, he]

/-- Appending `b :: rev` to `List.replicate n b` shifts one copy of `b` into the replicate prefix. -/
private theorem replicate_append_cons (n : Nat) (b : Bool) (rev : Word) :
    List.replicate n b ++ (b :: rev) = List.replicate (n + 1) b ++ rev := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append] at ih ⊢; rw [ih]

/-- Bit-loop specification for `toTallyProg`. -/
theorem evalLoopTo_toTally (env : List Word) (ws acc : Word) :
    EvalLoopTo emptyOracle (.unary (.consBit true) (.var 1)) env ws acc
      (tallyWord ws.length ++ acc) (2 * ws.length) [] := by
  induction ws generalizing acc with
  | nil => simpa [tallyWord] using evalLoopTo_nil emptyOracle (.unary (.consBit true) (.var 1)) env acc
  | cons b bs ih =>
      have hst := evalTo_unary (op := .consBit true) (evalTo_var emptyOracle ([b] :: acc :: env) 1)
      have hrec := ih (true :: acc)
      have hcat : tallyWord bs.length ++ (true :: acc) = tallyWord (b :: bs).length ++ acc :=
        replicate_append_cons bs.length true acc
      have hc := evalLoopTo_cons (by simpa [evalUnaryOp, unaryOpCost] using hst) hrec
      simpa [hcat, List.length_cons, Nat.mul_succ, Nat.add_comm] using hc

/-- Compositional `EvalTo` rule for `toTallyProg`. -/
theorem evalTo_toTally {e env v s} (he : EvalTo emptyOracle e env v s []) :
    EvalTo emptyOracle (toTallyProg e) env (tallyWord v.length) (s + 1 + 2 * v.length + 1) [] := by
  have hl := evalTo_loopBits he (evalTo_const emptyOracle env []) (evalLoopTo_toTally env v [])
  simpa [toTallyProg, List.append_nil] using hl

/-- Canonical diagonal witness word for clocked `P`-description `desc` and length floor `mW`:
`true :: pairWord desc (tallyWord (2 * (d + 1) ^ 2 + 6 * d + 2 + mW.length))` where
`d = (sndWord desc).length`. -/
def diagWord (desc mW : Word) : Word :=
  let d := (sndWord desc).length
  true :: pairWord desc (tallyWord (2 * (d + 1) ^ 2 + 6 * d + 2 + mW.length))

/-- `diagWord desc mW` has length at least `mW.length`. -/
theorem diagWord_length_ge_floor (desc mW : Word) : mW.length ≤ (diagWord desc mW).length := by
  simp only [diagWord, List.length_cons, pairWord_length, tallyWord_length]; omega

/-- `diagWord desc mW` satisfies the quadratic length threshold so `clockP d L ≤ 2 ^ (L + 1)`. -/
theorem diagWord_clockP_le_exp (desc mW : Word) :
    clockP (sndWord desc).length (diagWord desc mW).length ≤ 2 ^ ((diagWord desc mW).length + 1) := by
  apply clockP_le_two_pow_of_quad_len
  simp only [diagWord, List.length_cons, pairWord_length, tallyWord_length]
  set d := (sndWord desc).length
  have hsq : (d + 1) ^ 2 = d ^ 2 + 2 * d + 1 := by ring
  omega

/-- Auxiliary `WordProg` computing `diagWord (fstWord u) (sndWord u)` on `u`. -/
def diagWordProg : WordProg :=
  .letE (.unary .fstW (.var 0))
    (.letE (.unary .sndW (.var 0))
      (.letE (toTallyProg (powLenProg 2))
        (.unary (.consBit true)
          (.binary .pairW (.var 2)
            (.binary .appendW (.binary .appendW (.var 0) (.var 0))
              (.binary .appendW
                (.binary .appendW
                  (.binary .appendW (toTallyProg (.var 1)) (toTallyProg (.var 1)))
                  (.binary .appendW (toTallyProg (.var 1)) (toTallyProg (.var 1))))
                (.binary .appendW
                  (.binary .appendW (toTallyProg (.var 1)) (toTallyProg (.var 1)))
                  (.binary .appendW (.const [true, true])
                    (toTallyProg (.unary .sndW (.var 3)))))))))))

/-- `diagWordProg` is oracle-free. -/
theorem diagWordProg_oracleFree : OracleFree diagWordProg := by
  simp only [OracleFree, diagWordProg, toTallyProg, isOracleFree, Bool.and_eq_true]
  refine ⟨trivial, trivial, ⟨⟨powLenProg_oracleFree 2, trivial⟩, trivial⟩, trivial, ?_⟩
  exact ⟨⟨trivial, trivial⟩, ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩,
      ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩⟩

/-- The diagonal witness finder `u ↦ diagWord (fstWord u) (sndWord u)` is polynomial-time computable. -/
theorem diagWord_polyFn : PolyFn (fun u => diagWord (fstWord u) (sndWord u)) := by
  rcases powLenProg_spec 2 with ⟨Bp2, hBp2⟩
  let Btot : PolyBound :=
    (((Bp2.add ⟨1, 2⟩).scale 40).add (PolyBound.linear 80)).add (PolyBound.const 200)
  refine ⟨diagWordProg, Btot, diagWordProg_oracleFree, fun u => ?_⟩
  set desc := fstWord u
  set dW := sndWord desc
  set mW := sndWord u
  have hd_le : desc.length ≤ u.length := fstWord_length_le u
  have hdw_le : dW.length ≤ u.length := le_trans (sndWord_length_le desc) hd_le
  have hmw_le : mW.length ≤ u.length := sndWord_length_le u
  rcases hBp2 dW [desc, u] with ⟨pw, spw, hspw, hpwlen, hEtPw⟩
  have h1 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0)
  simp only [List.getD_cons_zero, evalUnaryOp] at h1
  have h2 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [desc, u] 0)
  simp only [List.getD_cons_zero, evalUnaryOp] at h2
  have h3 := evalTo_toTally hEtPw
  rw [hpwlen] at h3
  set env3 : List Word := [tallyWord ((dW.length + 1) ^ 2), dW, desc, u]
  have hTd := evalTo_toTally (evalTo_var emptyOracle env3 1)
  have hTm := evalTo_toTally (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env3 3))
  simp only [env3, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp] at hTd hTm
  have hP2 := evalTo_binary (op := .appendW)
    (evalTo_var emptyOracle env3 0) (evalTo_var emptyOracle env3 0)
  have hD2 := evalTo_binary (op := .appendW) hTd hTd
  have hD4 := evalTo_binary (op := .appendW) hD2 hD2
  have h2M := evalTo_binary (op := .appendW) (evalTo_const emptyOracle env3 [true, true]) hTm
  have hD6M := evalTo_binary (op := .appendW) hD2 h2M
  have hTail := evalTo_binary (op := .appendW) hD4 hD6M
  have hPad := evalTo_binary (op := .appendW) hP2 hTail
  have hPair := evalTo_binary (op := .pairW) (evalTo_var emptyOracle env3 2) hPad
  have hCons := evalTo_unary (op := .consBit true) hPair
  have hFull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 hCons))
  have hPadEq : evalBinOp .appendW (evalBinOp .appendW (env3.getD 0 []) (env3.getD 0 []))
      (evalBinOp .appendW
        (evalBinOp .appendW (evalBinOp .appendW (tallyWord dW.length) (tallyWord dW.length))
          (evalBinOp .appendW (tallyWord dW.length) (tallyWord dW.length)))
        (evalBinOp .appendW (evalBinOp .appendW (tallyWord dW.length) (tallyWord dW.length))
          (evalBinOp .appendW [true, true] (tallyWord mW.length)))) =
      tallyWord (2 * (dW.length + 1) ^ 2 + 6 * dW.length + 2 + mW.length) := by
    have hrep_app : ∀ a b : Nat, tallyWord a ++ tallyWord b = tallyWord (a + b) := by
      intro a b; induction a with
      | zero => simp [tallyWord]
      | succ k ih =>
          simp only [tallyWord] at ih ⊢
          rw [List.replicate_succ, List.cons_append, Nat.succ_add, List.replicate_succ, ih]
    have h2t : [true, true] = tallyWord 2 := rfl
    simp only [env3, List.getD_cons_zero, evalBinOp, h2t, hrep_app]
    congr 1; ring
  have hResEq : evalUnaryOp (.consBit true) (evalBinOp .pairW (env3.getD 2 [])
      (evalBinOp .appendW (evalBinOp .appendW (env3.getD 0 []) (env3.getD 0 []))
        (evalBinOp .appendW
          (evalBinOp .appendW (evalBinOp .appendW (tallyWord dW.length) (tallyWord dW.length))
            (evalBinOp .appendW (tallyWord dW.length) (tallyWord dW.length)))
          (evalBinOp .appendW (evalBinOp .appendW (tallyWord dW.length) (tallyWord dW.length))
            (evalBinOp .appendW [true, true] (tallyWord mW.length)))))) =
      diagWord desc mW := by
    rw [hPadEq]; rfl
  rw [hResEq] at hFull
  have hBp_mono : spw ≤ Bp2.eval u.length := le_trans hspw (Bp2.mono hdw_le)
  have hSq_le : (dW.length + 1) ^ 2 ≤ (⟨1, 2⟩ : PolyBound).eval u.length := by
    simp only [PolyBound.eval, Nat.one_mul]
    exact le_trans (Nat.pow_le_pow_left (by omega : dW.length + 1 ≤ u.length + 1) 2)
      (Nat.le_add_right _ _)
  have ha1 := PolyBound.add_le Bp2 ⟨1, 2⟩ u.length
  have hsc := PolyBound.scale_eval 40 (Bp2.add ⟨1, 2⟩) u.length
  have ha2 := PolyBound.add_le ((Bp2.add ⟨1, 2⟩).scale 40) (PolyBound.linear 80) u.length
  have ha3 := PolyBound.add_le (((Bp2.add ⟨1, 2⟩).scale 40).add (PolyBound.linear 80))
    (PolyBound.const 200) u.length
  have hlin : 80 * (u.length + 1) ≤ (PolyBound.linear 80).eval u.length := by
    simp [PolyBound.linear, PolyBound.eval]
  have hc := PolyBound.le_const 200 u.length
  have he0 : env3.getD 0 [] = tallyWord ((dW.length + 1) ^ 2) := rfl
  have he2 : env3.getD 2 [] = desc := rfl
  simp only [he0, he2, evalBinOp, unaryOpCost, binOpCost, List.length_append, tallyWord_length,
    List.length_cons, List.length_nil] at hFull
  exact evalTo_bound_elim (evalTo_congr_qs (qs' := []) hFull (by simp)) (by
    have hmw' : (sndWord u).length ≤ u.length := sndWord_length_le u
    have hdw' : (sndWord (fstWord u)).length ≤ u.length := le_trans (sndWord_length_le _) (fstWord_length_le u)
    dsimp only [desc, dW, mW, Btot] at *; omega)

/-- Explicit Downey–Fortnow diagonal language `uHard`:
rejects `[]` and `false :: _`; on `true :: rest`, extracts `desc = fstWord rest`, checks whether
`clockP (sndWord desc).length x.length ≤ 2 ^ (x.length + 1)`, and flips `clockedPRunW desc x`. -/
def uHard (x : Word) : Bool :=
  match x with
  | [] => false
  | false :: _ => false
  | true :: rest =>
      let desc := fstWord rest
      let d := (sndWord desc).length
      if clockP d x.length ≤ 2 ^ (x.length + 1) then
        !clockedPRunW desc x
      else false

/-- `WordProg` deciding `uHard` in `InE`. -/
def uHardProg : WordProg :=
  .ite (.unary .headBit (.var 0))
    (.letE (.unary .fstW (.unary .tailW (.var 0)))
      (.letE (.simClocked (.unary .fstW (.var 0)) (.unary .sndW (.var 0))
          (.var 1) (expLenProg (.unary (.consBit true) (.var 1))))
        (.ite (.unary .isNil (.var 0))
          (.const [false])
          (.ite (.unary .headBit (.var 0))
            (.unary .notBit (.unary .tailW (.var 0)))
            (.const [true])))))
    (.const [false])

/-- `uHardProg` is oracle-free. -/
theorem uHardProg_oracleFree : OracleFree uHardProg := by
  simp only [OracleFree, uHardProg, isOracleFree, Bool.and_eq_true]
  exact ⟨⟨trivial, trivial, ⟨⟨⟨trivial, trivial⟩, trivial⟩, expLenProg_oracleFree rfl⟩,
    ⟨⟨trivial, trivial⟩, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩, trivial⟩

/-- Arithmetic budget lemma for `uHard_inE`. -/
private theorem uHard_exp_budget (n : Nat) :
    16 * 2 ^ (n + 1) + 16 * n + 64 ≤ 2 ^ (4 * (n + 1) + 4) := by
  have h1 : 2 ^ (4 * (n + 1) + 4) = 16 * (2 ^ (n + 1)) ^ 4 := by
    rw [Nat.pow_add, Nat.mul_comm 4, Nat.pow_mul]; ring
  have hge2 : n + 1 ≤ 2 ^ (n + 1) := by
    have hlt := Nat.lt_two_pow_self (n := n + 1)
    omega
  have hp2 : 2 ≤ 2 ^ (n + 1) := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : 4 ≤ (2 ^ (n + 1)) ^ 2 := by nlinarith
  have hcb : 8 ≤ (2 ^ (n + 1)) ^ 3 := by
    rw [show (2 ^ (n + 1)) ^ 3 = (2 ^ (n + 1)) ^ 2 * 2 ^ (n + 1) by ring]; nlinarith
  have hpow4 : 8 * 2 ^ (n + 1) ≤ (2 ^ (n + 1)) ^ 4 := by
    rw [show (2 ^ (n + 1)) ^ 4 = (2 ^ (n + 1)) ^ 3 * 2 ^ (n + 1) by ring]; nlinarith
  rw [h1]; omega

/-- Helper for `uHard_inE` on non-empty words starting with `true`. -/
private theorem uHard_inE_cons_true (rest : Word) :
    ∃ s ≤ 2 ^ (4 * ((true :: rest).length + 1) + 4),
      evalWord emptyOracle uHardProg [true :: rest] (2 ^ (4 * ((true :: rest).length + 1) + 4)) =
        some ([uHard (true :: rest)], s, []) := by
  set x' : Word := true :: rest
  set desc := fstWord rest
  have hd_le : desc.length ≤ rest.length := fstWord_length_le rest
  have hcond := evalTo_unary (op := .headBit) (evalTo_var emptyOracle [x'] 0)
  have hdesc := evalTo_unary (op := .fstW)
    (evalTo_unary (op := .tailW) (evalTo_var emptyOracle [x'] 0))
  simp only [List.getD_cons_zero, evalUnaryOp, x', List.tail_cons] at hdesc
  rcases evalLoopTo_expLen [desc, x'] (true :: x') [true] with
    ⟨capW, scap, hscap, hcapLen, hEtCapL⟩
  have hcapLen' : capW.length = 2 ^ (x'.length + 1) := by simpa [x'] using hcapLen
  have hscap' : scap ≤ 5 * 2 ^ (x'.length + 1) := by
    simp only [List.length_cons, List.length_nil] at hscap; omega
  have hEtCap := evalTo_loopBits
    (evalTo_unary (op := .consBit true) (evalTo_var emptyOracle [desc, x'] 1))
    (evalTo_const emptyOracle [desc, x'] [true]) hEtCapL
  have hEtSim := evalTo_simClocked
    (evalTo_unary (op := .fstW) (evalTo_var emptyOracle [desc, x'] 0))
    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle [desc, x'] 0))
    (evalTo_var emptyOracle [desc, x'] 1) hEtCap
  simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp] at hEtSim
  have hbase : ∀ k ≤ 20,
      (1 + unaryOpCost .headBit x' + 1) +
      ((1 + unaryOpCost .tailW x' + 1 + unaryOpCost .fstW rest + 1) +
        (((1 + unaryOpCost .fstW desc + 1) + (1 + unaryOpCost .sndW desc + 1) + 1 +
          ((1 + unaryOpCost (.consBit true) x' + 1) + 2 + scap + 1) +
          (capW.length + x'.length + 1) + 1) + k + 1) + 1) + 1 ≤
        2 ^ (4 * ((true :: rest).length + 1) + 4) := by
    intro k hk
    have hbud_big := uHard_exp_budget (true :: rest).length
    have hxlen : x'.length = (true :: rest).length := rfl
    have hrest : rest.length + 1 = (true :: rest).length := rfl
    simp only [unaryOpCost, hcapLen', hxlen]
    rw [hxlen] at hscap'
    omega
  have hbr_false : ∀ (outW : Word),
      EvalTo emptyOracle
        (.simClocked (.unary .fstW (.var 0)) (.unary .sndW (.var 0))
          (.var 1) (.loopBits (.unary (.consBit true) (.var 1)) (.const [true])
            (.binary .appendW (.var 1) (.var 1))))
        [desc, x'] [false]
        ((1 + unaryOpCost .fstW desc + 1) + (1 + unaryOpCost .sndW desc + 1) + 1 +
          ((1 + unaryOpCost (.consBit true) x' + 1) + 2 + scap + 1) +
          (capW.length + x'.length + 1) + 1)
        ([] ++ [] ++ [] ++ ([] ++ [] ++ [])) →
      outW = [true] →
      ∃ s ≤ 2 ^ (4 * ((true :: rest).length + 1) + 4),
        evalWord emptyOracle uHardProg [true :: rest] (2 ^ (4 * ((true :: rest).length + 1) + 4)) =
          some (outW, s, []) := by
    intro outW hSimF hout
    subst hout
    have hbr := evalTo_ite_false (t := .const [false])
      (evalTo_unary (op := .isNil) (evalTo_var emptyOracle [[false], desc, x'] 0)) rfl
      (evalTo_ite_false (t := .unary .notBit (.unary .tailW (.var 0)))
        (evalTo_unary (op := .headBit) (evalTo_var emptyOracle [[false], desc, x'] 0))
        rfl (evalTo_const emptyOracle [[false], desc, x'] [true]))
    have hfull := evalTo_ite_true (f := .const [false]) hcond rfl
      (evalTo_letE hdesc (evalTo_letE hSimF hbr))
    have hle := hbase _ (by
      show (1 + unaryOpCost .isNil [false] + 1) +
        ((1 + unaryOpCost .headBit [false] + 1) + ([true].length + 1) + 1) + 1 ≤ 20
      simp only [unaryOpCost, List.length_singleton]; omega)
    exact ⟨_, hle, by simpa [uHardProg, expLenProg, x', List.append_nil] using hfull.2 _ hle⟩
  by_cases hbud : clockP (sndWord desc).length x'.length ≤ 2 ^ (x'.length + 1)
  · unfold uHard; simp only [hbud, ↓reduceIte, desc, x']
    by_cases hofp : isOracleFree (decodeProgW (fstWord desc)) = true
    · cases hevp : evalWord emptyOracle (decodeProgW (fstWord desc)) [x']
          (clockP (sndWord desc).length x'.length) with
      | none =>
          have hclk : clockedPRunW desc x' = false := by
            simp [clockedPRunW, clockedPPartialW, hofp, hevp]
          rw [hclk]
          exact hbr_false [true]
            (evalTo_congr_out (v' := [false]) hEtSim (by simp only [hcapLen', hbud, hofp, hevp, ↓reduceIte]))
            rfl
      | some r =>
          rcases r with ⟨vr, sr, qsr⟩
          have hEtSim' := evalTo_congr_out (v' := true :: vr) hEtSim
            (by simp only [hcapLen', hbud, hofp, hevp, ↓reduceIte])
          have hbr := evalTo_ite_false (t := .const [false])
            (evalTo_unary (op := .isNil) (evalTo_var emptyOracle [true :: vr, desc, x'] 0)) rfl
            (evalTo_ite_true (f := .const [true])
              (evalTo_unary (op := .headBit) (evalTo_var emptyOracle [true :: vr, desc, x'] 0))
              rfl (evalTo_unary (op := .notBit)
                (evalTo_unary (op := .tailW) (evalTo_var emptyOracle [true :: vr, desc, x'] 0))))
          have hfull := evalTo_ite_true (f := .const [false]) hcond rfl
            (evalTo_letE hdesc (evalTo_letE hEtSim' hbr))
          have hclk : clockedPRunW desc x' = headBool vr := by
            simp [clockedPRunW, clockedPPartialW, hofp, hevp]
          rw [hclk]
          have hle := hbase _ (by
            show (1 + unaryOpCost .isNil (true :: vr) + 1) +
              ((1 + unaryOpCost .headBit (true :: vr) + 1) +
                (1 + unaryOpCost .tailW (true :: vr) + 1 +
                  unaryOpCost .notBit (evalUnaryOp .tailW (true :: vr)) + 1) + 1) + 1 ≤ 20
            simp only [unaryOpCost]; omega)
          exact ⟨_, hle, by
            simpa [uHardProg, expLenProg, x', evalUnaryOp, List.append_nil] using hfull.2 _ hle⟩
    · have hclk : clockedPRunW desc x' = false := by
        simp [clockedPRunW, clockedPPartialW, hofp]
      rw [hclk]
      exact hbr_false [true]
        (evalTo_congr_out (v' := [false]) hEtSim (by simp [hcapLen', hbud, hofp]))
        rfl
  · unfold uHard; simp only [hbud, ↓reduceIte, desc, x']
    have hEtSim' := evalTo_congr_out (v' := []) hEtSim (by simp only [hcapLen', hbud, ↓reduceIte])
    have hbr := evalTo_ite_true
      (f := .ite (.unary .headBit (.var 0))
        (.unary .notBit (.unary .tailW (.var 0))) (.const [true]))
      (evalTo_unary (op := .isNil) (evalTo_var emptyOracle [[], desc, x'] 0)) rfl
      (evalTo_const emptyOracle [[], desc, x'] [false])
    have hfull := evalTo_ite_true (f := .const [false]) hcond rfl
      (evalTo_letE hdesc (evalTo_letE hEtSim' hbr))
    have hle := hbase _ (by
      show (1 + unaryOpCost .isNil [] + 1) + ([false].length + 1) + 1 ≤ 20
      simp only [unaryOpCost, List.length_singleton]; omega)
    exact ⟨_, hle, by simpa [uHardProg, expLenProg, x', List.append_nil] using hfull.2 _ hle⟩

/-- `uHard` belongs to `E = DTIME(2^{O(n)})`. -/
theorem uHard_inE : InE uHard := by
  refine ⟨uHardProg, 4, uHardProg_oracleFree, fun x => ?_⟩
  cases x with
  | nil =>
      have hite := evalTo_ite_false
        (t := .letE (.unary .fstW (.unary .tailW (.var 0)))
          (.letE (.simClocked (.unary .fstW (.var 0)) (.unary .sndW (.var 0))
              (.var 1) (expLenProg (.unary (.consBit true) (.var 1))))
            (.ite (.unary .isNil (.var 0)) (.const [false])
              (.ite (.unary .headBit (.var 0))
                (.unary .notBit (.unary .tailW (.var 0))) (.const [true])))))
        (evalTo_unary (op := .headBit) (evalTo_var emptyOracle [[]] 0)) rfl
        (evalTo_const emptyOracle [[]] [false])
      have hev := hite.2 (2 ^ (4 * (0 + 1) + 4)) (by simp [unaryOpCost])
      refine ⟨_, ?_, by simpa [uHardProg, uHard, List.append_nil] using hev⟩
      simp [unaryOpCost]
  | cons b rest =>
      cases b with
      | false =>
          have hite := evalTo_ite_false
            (t := .letE (.unary .fstW (.unary .tailW (.var 0)))
              (.letE (.simClocked (.unary .fstW (.var 0)) (.unary .sndW (.var 0))
                  (.var 1) (expLenProg (.unary (.consBit true) (.var 1))))
                (.ite (.unary .isNil (.var 0)) (.const [false])
                  (.ite (.unary .headBit (.var 0))
                    (.unary .notBit (.unary .tailW (.var 0))) (.const [true])))))
            (evalTo_unary (op := .headBit) (evalTo_var emptyOracle [false :: rest] 0)) rfl
            (evalTo_const emptyOracle [false :: rest] [false])
          have h2ge : 16 ≤ 2 ^ (4 * ((false :: rest).length + 1) + 4) := by
            have := Nat.pow_le_pow_right (by omega : 1 ≤ 2)
              (by omega : 4 ≤ 4 * ((false :: rest).length + 1) + 4)
            simpa using this
          simp only [List.length_cons] at h2ge
          have hev := hite.2 (2 ^ (4 * ((false :: rest).length + 1) + 4))
            (by simp [unaryOpCost]; omega)
          refine ⟨_, ?_, by simpa [uHardProg, uHard, List.append_nil] using hev⟩
          simp [unaryOpCost]; omega
      | true => exact uHard_inE_cons_true rest

/-- `uHard` belongs to `EXP`. -/
theorem uHard_inEXP : InEXP uHard := inE_sub_inEXP uHard_inE

/-- The simple regular language `prefixFalse` of all words starting with `false`. -/
def prefixFalse (x : Word) : Bool :=
  match x with
  | false :: _ => true
  | _ => false

/-- `prefixFalse` belongs to `InP`. -/
theorem prefixFalse_inP : InP prefixFalse := by
  let prog : WordProg := .ite (.unary .isNil (.var 0)) (.const [false]) (.unary .notBit (.var 0))
  refine ⟨prog, PolyBound.const 10, rfl, fun x => ?_⟩
  cases x with
  | nil =>
      have hite := evalTo_ite_true (f := .unary .notBit (.var 0))
        (evalTo_unary (op := .isNil) (evalTo_var emptyOracle [[]] 0)) rfl
        (evalTo_const emptyOracle [[]] [false])
      have hev := hite.2 ((PolyBound.const 10).eval 0) (by simp [PolyBound.const, PolyBound.eval, unaryOpCost])
      refine ⟨_, ?_, by simpa [prog, prefixFalse, List.append_nil] using hev⟩
      simp [PolyBound.const, PolyBound.eval, unaryOpCost]
  | cons b tl =>
      have hite := evalTo_ite_false (t := .const [false])
        (evalTo_unary (op := .isNil) (evalTo_var emptyOracle [b :: tl] 0)) rfl
        (evalTo_unary (op := .notBit) (evalTo_var emptyOracle [b :: tl] 0))
      have hres : evalUnaryOp .notBit ([b :: tl].getD 0 []) = [prefixFalse (b :: tl)] := by
        cases b <;> rfl
      exact evalTo_bound_elim (evalTo_congr_out (evalTo_congr_qs (qs' := []) hite (by simp)) hres)
        (by simp [PolyBound.const, PolyBound.eval, unaryOpCost])

/-- `prefixFalse` is infinite and contained in `complLang uHard`, so `uHard` is not `P`-bi-immune. -/
theorem uHard_not_p_bi_immune : ¬ IsPBiImmune uHard := by
  intro hBi
  have hInf : IsInfiniteLang prefixFalse := fun n => ⟨false :: tallyWord n, by simp, rfl⟩
  have hSub : ∀ x, prefixFalse x = true → complLang uHard x = true := by
    intro x hx; cases x with
    | nil => cases hx
    | cons b tl => cases b with
      | true => cases hx
      | false => rfl
  exact hBi.2.2 prefixFalse prefixFalse_inP hInf hSub

/-- **Downey–Fortnow Infinitely-Many-Lengths `P`-Uniform Hardness of `uHard`:**
`diagWord` defeats every clocked `P`-machine `i` at length `≥ m` in polynomial time. -/
theorem df98_uniform_hard_infinitely_many_lengths : IsPInfUniformlyHard uHard := by
  refine ⟨fun u => diagWord (fstWord u) (sndWord u), diagWord_polyFn, fun i m => ?_⟩
  simp only [fstWord_pairWord, sndWord_pairWord]
  refine ⟨by simpa using diagWord_length_ge_floor (ofDyadicIdx i) (tallyWord m), ?_⟩
  have hbud := diagWord_clockP_le_exp (ofDyadicIdx i) (tallyWord m)
  unfold uHard
  simp only [diagWord, fstWord_pairWord] at hbud ⊢
  simp only [hbud, ↓reduceIte, clockedPRun]
  cases clockedPRunW (ofDyadicIdx i)
      (true :: pairWord (ofDyadicIdx i)
        (tallyWord (2 * ((sndWord (ofDyadicIdx i)).length + 1) ^ 2 +
          6 * (sndWord (ofDyadicIdx i)).length + 2 + (tallyWord m).length))) <;>
    simp

/-- **Flagship Theorem 1 (Downey–Fortnow 1998/2003):**
There exists an explicit language `L ∈ InE ⊆ InEXP` that is `P`-uniformly hard across infinitely
many lengths yet NOT `P`-bi-immune. -/
theorem df98_exists_uniformly_hard_in_exp :
    ∃ L : Lang, InE L ∧ InEXP L ∧ IsPUniformlyHard L ∧ IsPInfUniformlyHard L ∧ ¬ IsPBiImmune L :=
  ⟨uHard, uHard_inE, uHard_inEXP,
    isPInfUniformlyHard_implies_p df98_uniform_hard_infinitely_many_lengths,
    df98_uniform_hard_infinitely_many_lengths, uHard_not_p_bi_immune⟩

/-! ## Section 2: `InP` Finite-Patch Invariance, `InNP ⊆ InEXP`, and Effective Witness Search -/

/-- `InP` is closed under finite disagreement (agreeing on all inputs of length `≥ m`). -/
theorem inP_finite_diff {A B : Lang} (hA : InP A) (m : Nat)
    (hagree : ∀ x : Word, m ≤ x.length → A x = B x) : InP B := by
  let smallWords : List Word := (List.range m).flatMap wordsOfLen
  let patchList : List Word := smallWords.filter fun x => B x
  have hgeP : InP (fun x => decide (m ≤ x.length)) := inP_length_ge m
  have hpatchP : InP (fun x => patchList.contains x) := inP_mem_list patchList
  have hcomb : InP (fun x =>
      if decide (m ≤ x.length) then A x else patchList.contains x) := by
    have h1 := inP_and hgeP hA
    have h2 := inP_and (inP_compl hgeP) hpatchP
    have hor : InP (fun x =>
        !(!((decide (m ≤ x.length)) && A x) && !((!(decide (m ≤ x.length))) && patchList.contains x))) :=
      inP_compl (inP_and (inP_compl h1) (inP_compl h2))
    convert hor using 1
    funext x; cases decide (m ≤ x.length) <;> cases A x <;> cases patchList.contains x <;> rfl
  convert hcomb using 1
  funext x
  by_cases hxm : m ≤ x.length
  · simp [hxm, hagree x hxm]
  · simp only [hxm, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hmemS : x ∈ smallWords := by
      simp only [smallWords, List.mem_flatMap, List.mem_range, mem_wordsOfLen]
      exact ⟨x.length, by omega, rfl⟩
    apply Bool.eq_iff_iff.mpr
    simp [patchList, List.mem_filter, hmemS]

/-- Any non-`P` language disagrees with every clocked `P`-machine on arbitrarily long words. -/
theorem not_inP_inf_errors {L : Lang} (hNotP : ¬ InP L) (desc : Word) (m : Nat) :
    ∃ x : Word, m ≤ x.length ∧ clockedPRunW desc x ≠ L x := by
  by_contra h; push Not at h
  have hclkP : InP (clockedPRunW desc) := (inP_iff_exists_clockedDesc _).mpr ⟨desc, fun _ => rfl⟩
  exact hNotP (inP_finite_diff hclkP m h)

/-- Upper bound `dyadicIdx w + 2 ≤ 2 ^ (w.length + 1)` showing all words of length `≤ L` have
dyadic index `< 2 ^ (L + 1)`. -/
theorem dyadicIdx_add_two_le (w : Word) : dyadicIdx w + 2 ≤ 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [dyadicIdx]
  | cons b tl ih =>
      cases b <;> simp [dyadicIdx, Nat.pow_succ] <;> omega

/-- Program building a word of exact length `B.eval v.length` on `v :: env`. -/
def polyLenProg (B : PolyBound) : WordProg :=
  let rec repAppend : Nat → WordProg → WordProg
    | 0, _ => .const []
    | k + 1, p => .binary .appendW p (repAppend k p)
  .binary .appendW (repAppend B.coeff (powLenProg B.deg)) (.const (tallyWord B.coeff))

/-- `polyLenProg B` is oracle-free. -/
theorem polyLenProg_oracleFree (B : PolyBound) : OracleFree (polyLenProg B) := by
  have hrep : ∀ k p, OracleFree p → OracleFree (polyLenProg.repAppend k p) := by
    intro k p hp; induction k with
    | zero => rfl
    | succ k ih =>
        unfold OracleFree at hp ih ⊢
        simp [polyLenProg.repAppend, isOracleFree, hp, ih]
  have h1 := hrep B.coeff (powLenProg B.deg) (powLenProg_oracleFree B.deg)
  unfold OracleFree at h1 ⊢
  simp [polyLenProg, isOracleFree, h1]

/-- Exact length and polynomial runtime specification of `polyLenProg B`. -/
theorem polyLenProg_spec (B : PolyBound) :
    ∃ Bp : PolyBound, ∀ (v : Word) (env : List Word),
      ∃ out s, s ≤ Bp.eval v.length ∧ out.length = B.eval v.length ∧
        EvalTo emptyOracle (polyLenProg B) (v :: env) out s [] := by
  rcases powLenProg_spec B.deg with ⟨Bd, hBd⟩
  have hrep : ∀ k, ∃ Bk : PolyBound, ∀ (v : Word) (env : List Word),
      ∃ out s, s ≤ Bk.eval v.length ∧ out.length = k * (v.length + 1) ^ B.deg ∧
        EvalTo emptyOracle (polyLenProg.repAppend k (powLenProg B.deg)) (v :: env) out s [] := by
    intro k; induction k with
    | zero =>
        exact ⟨PolyBound.const 2, fun v env => ⟨[], 1, by simp [PolyBound.const, PolyBound.eval],
          by simp, evalTo_const emptyOracle (v :: env) []⟩⟩
    | succ k ih =>
        rcases ih with ⟨Bk, hBk⟩
        refine ⟨((Bd.add Bk).add ((⟨1, B.deg⟩ : PolyBound).scale (k + 2))).add (PolyBound.const 10),
          fun v env => ?_⟩
        rcases hBd v env with ⟨w1, s1, hs1, hl1, hev1⟩
        rcases hBk v env with ⟨w2, s2, hs2, hl2, hev2⟩
        have hbin := evalTo_binary (op := .appendW) hev1 hev2
        refine ⟨w1 ++ w2, s1 + s2 + (w1.length + w2.length) + 1, ?_,
          by simp [hl1, hl2]; ring, by simpa [polyLenProg.repAppend, evalBinOp, binOpCost] using hbin⟩
        have ha1 := PolyBound.add_le Bd Bk v.length
        have ha2 := PolyBound.add_le (Bd.add Bk) ((⟨1, B.deg⟩ : PolyBound).scale (k + 2)) v.length
        have hsc := PolyBound.scale_eval (k + 2) (⟨1, B.deg⟩ : PolyBound) v.length
        have ha3 := PolyBound.add_le
          ((Bd.add Bk).add ((⟨1, B.deg⟩ : PolyBound).scale (k + 2))) (PolyBound.const 10) v.length
        have hc := PolyBound.le_const 10 v.length
        have hp : (v.length + 1) ^ B.deg ≤ (⟨1, B.deg⟩ : PolyBound).eval v.length := by
          simp [PolyBound.eval]
        have hmul : w1.length + w2.length ≤ (k + 2) * (⟨1, B.deg⟩ : PolyBound).eval v.length := by
          rw [hl1, hl2]
          calc (v.length + 1) ^ B.deg + k * (v.length + 1) ^ B.deg
              = (k + 1) * (v.length + 1) ^ B.deg := by ring
            _ ≤ (k + 2) * (v.length + 1) ^ B.deg := Nat.mul_le_mul_right _ (by omega)
            _ ≤ (k + 2) * (⟨1, B.deg⟩ : PolyBound).eval v.length := Nat.mul_le_mul_left _ hp
        omega
  rcases hrep B.coeff with ⟨Br, hBr⟩
  refine ⟨(Br.add B).add (PolyBound.const (3 * B.coeff + 10)), fun v env => ?_⟩
  rcases hBr v env with ⟨w, s, hs, hlen, hev⟩
  have hbin := evalTo_binary (op := .appendW) hev
    (evalTo_const emptyOracle (v :: env) (tallyWord B.coeff))
  refine ⟨w ++ tallyWord B.coeff, s + (B.coeff + 1) + (w.length + B.coeff) + 1, ?_,
    by simp [PolyBound.eval, hlen],
    by simpa [polyLenProg, evalBinOp, binOpCost, tallyWord_length] using hbin⟩
  have ha1 := PolyBound.add_le Br B v.length
  have ha2 := PolyBound.add_le (Br.add B) (PolyBound.const (3 * B.coeff + 10)) v.length
  have hc := PolyBound.le_const (3 * B.coeff + 10) v.length
  have hwl : w.length ≤ B.eval v.length := by simp [PolyBound.eval, hlen]
  omega

/-- `WordProg` computing `incDyadic w` in linear time `O(|w|)`.
State in `loopBits` over `w` is `pairWord carry revOut`, then reversed back by a second `loopBits`. -/
def incDyadicProg (e : WordProg) : WordProg :=
  .letE (.loopBits e (.binary .pairW (.const [true]) (.const []))
    (.ite (.unary .headBit (.unary .fstW (.var 1)))
      (.ite (.var 0)
        (.binary .pairW (.const [true])
          (.binary .appendW (.const [false]) (.unary .sndW (.var 1))))
        (.binary .pairW (.const [false])
          (.binary .appendW (.const [true]) (.unary .sndW (.var 1)))))
      (.binary .pairW (.const [false])
        (.binary .appendW (.var 0) (.unary .sndW (.var 1))))))
    (.letE (.ite (.unary .headBit (.unary .fstW (.var 0)))
        (.unary (.consBit false) (.unary .sndW (.var 0)))
        (.unary .sndW (.var 0)))
      (.loopBits (.var 0) (.const []) (.binary .appendW (.var 0) (.var 1))))

/-- `incDyadicProg e` is oracle-free whenever `e` is. -/
theorem incDyadicProg_oracleFree {e : WordProg} (he : OracleFree e) :
    OracleFree (incDyadicProg e) := by
  unfold OracleFree at he ⊢
  simp [incDyadicProg, isOracleFree, he]

/-- Helper loop invariant for the forward pass of `incDyadicProg`. -/
private theorem evalLoopTo_incDyadic_fwd (env : List Word) (ws : Word) (carry : Bool) (rev : Word) :
    ∃ s ≤ 16 * ws.length * (ws.length + rev.length + 4),
      EvalLoopTo emptyOracle
        (.ite (.unary .headBit (.unary .fstW (.var 1)))
          (.ite (.var 0)
            (.binary .pairW (.const [true])
              (.binary .appendW (.const [false]) (.unary .sndW (.var 1))))
            (.binary .pairW (.const [false])
              (.binary .appendW (.const [true]) (.unary .sndW (.var 1)))))
          (.binary .pairW (.const [false])
            (.binary .appendW (.var 0) (.unary .sndW (.var 1)))))
        env ws (pairWord [carry] rev)
        (pairWord [carry && ws.all (fun b => b)]
          ((if carry && ws.all (fun b => b) then List.replicate ws.length false
            else if carry then (incDyadic ws).reverse else ws.reverse) ++ rev)) s [] := by
  induction ws generalizing carry rev with
  | nil =>
      refine ⟨0, Nat.zero_le _, ?_⟩
      cases carry <;> simpa using evalLoopTo_nil emptyOracle _ env _
  | cons b bs ih =>
      set st := pairWord [carry] rev
      have hcond1 := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
        (evalTo_var emptyOracle ([b] :: st :: env) 1))
      simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, fstWord_pairWord] at hcond1
      have hsnd := evalTo_unary (op := .sndW) (evalTo_var emptyOracle ([b] :: st :: env) 1)
      simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, sndWord_pairWord] at hsnd
      cases carry with
      | false =>
          have hbr := evalTo_binary (op := .pairW) (evalTo_const emptyOracle ([b] :: st :: env) [false])
            (evalTo_binary (op := .appendW) (evalTo_var emptyOracle ([b] :: st :: env) 0) hsnd)
          simp only [List.getD_cons_zero, evalBinOp] at hbr
          have hstep := evalTo_ite_false
            (t := .ite (.var 0)
              (.binary .pairW (.const [true])
                (.binary .appendW (.const [false]) (.unary .sndW (.var 1))))
              (.binary .pairW (.const [false])
                (.binary .appendW (.const [true]) (.unary .sndW (.var 1)))))
            hcond1 rfl hbr
          rcases ih false (b :: rev) with ⟨s2, hs2, hev2⟩
          have hc := evalLoopTo_cons (by simpa [List.singleton_append] using hstep) hev2
          refine ⟨_, ?_, by
            simpa [List.reverse_cons, List.append_assoc, List.append_nil] using hc⟩
          simp only [List.length_cons, unaryOpCost, binOpCost, pairWord_length,
            List.length_nil] at hs2 ⊢
          have hmul : 16 * bs.length * (bs.length + (rev.length + 1) + 4) +
              (8 * rev.length + 24) ≤ 16 * (bs.length + 1) * (bs.length + 1 + rev.length + 4) := by
            nlinarith
          omega
      | true =>
          cases b with
          | false =>
              have hbr := evalTo_binary (op := .pairW)
                (evalTo_const emptyOracle ([false] :: st :: env) [false])
                (evalTo_binary (op := .appendW)
                  (evalTo_const emptyOracle ([false] :: st :: env) [true]) hsnd)
              have hinner := evalTo_ite_false
                (t := .binary .pairW (.const [true])
                  (.binary .appendW (.const [false]) (.unary .sndW (.var 1))))
                (evalTo_var emptyOracle ([false] :: st :: env) 0) rfl hbr
              have hstep := evalTo_ite_true
                (f := .binary .pairW (.const [false])
                  (.binary .appendW (.var 0) (.unary .sndW (.var 1))))
                hcond1 rfl hinner
              rcases ih false (true :: rev) with ⟨s2, hs2, hev2⟩
              have hc := evalLoopTo_cons (by simpa [evalBinOp] using hstep) hev2
              refine ⟨_, ?_, by
                simpa [incDyadic, List.reverse_cons, List.append_assoc, List.append_nil] using hc⟩
              simp only [List.length_cons, unaryOpCost, binOpCost, pairWord_length,
                List.length_nil] at hs2 ⊢
              have hmul : 16 * bs.length * (bs.length + (rev.length + 1) + 4) +
                  (8 * rev.length + 30) ≤ 16 * (bs.length + 1) * (bs.length + 1 + rev.length + 4) := by
                nlinarith
              omega
          | true =>
              have hbr := evalTo_binary (op := .pairW)
                (evalTo_const emptyOracle ([true] :: st :: env) [true])
                (evalTo_binary (op := .appendW)
                  (evalTo_const emptyOracle ([true] :: st :: env) [false]) hsnd)
              have hinner := evalTo_ite_true
                (f := .binary .pairW (.const [false])
                  (.binary .appendW (.const [true]) (.unary .sndW (.var 1))))
                (evalTo_var emptyOracle ([true] :: st :: env) 0) rfl hbr
              have hstep := evalTo_ite_true
                (f := .binary .pairW (.const [false])
                  (.binary .appendW (.var 0) (.unary .sndW (.var 1))))
                hcond1 rfl hinner
              rcases ih true (false :: rev) with ⟨s2, hs2, hev2⟩
              have hc := evalLoopTo_cons (by simpa [evalBinOp] using hstep) hev2
              have hev_out : EvalLoopTo emptyOracle _ env (true :: bs) (pairWord [true] rev)
                  (pairWord [true && (true :: bs).all (fun b => b)]
                    ((if true && (true :: bs).all (fun b => b) then
                        List.replicate (true :: bs).length false
                      else (incDyadic (true :: bs)).reverse) ++ rev)) _ [] :=
                evalLoopTo_congr_out (by simpa [List.append_nil] using hc) (by
                  cases hall : bs.all (fun b => b) with
                  | true =>
                      have hnf : ¬ false ∈ bs := fun hm => by
                        have := List.all_eq_true.mp hall false hm; cases this
                      have hrep := replicate_append_cons bs.length false rev
                      simp only [hnf, ↓reduceIte, List.all_cons, hall, Bool.true_and,
                        List.length_cons, hrep]
                  | false =>
                      have hmf : false ∈ bs := by
                        rcases List.all_eq_false.mp hall with ⟨b0, hb0, hb0f⟩
                        cases b0 with
                        | false => exact hb0
                        | true => exact absurd rfl hb0f
                      simp only [hmf, ↓reduceIte, List.all_cons, hall, Bool.true_and,
                        Bool.false_eq_true, incDyadic, List.reverse_cons, List.append_assoc,
                        List.singleton_append])
              refine ⟨_, ?_, hev_out⟩
              simp only [List.length_cons, unaryOpCost, binOpCost, pairWord_length,
                List.length_nil] at hs2 ⊢
              have hmul : 16 * bs.length * (bs.length + (rev.length + 1) + 4) +
                  (8 * rev.length + 30) ≤
                  16 * (bs.length + 1) * (bs.length + 1 + rev.length + 4) := by
                nlinarith
              omega

/-- Helper loop invariant for reversing a word via `loopBits`. -/
private theorem evalLoopTo_rev (env : List Word) (ws acc : Word) :
    ∃ s ≤ 4 * ws.length * (ws.length + acc.length + 4),
      EvalLoopTo emptyOracle (.binary .appendW (.var 0) (.var 1)) env ws acc
        (ws.reverse ++ acc) s [] := by
  induction ws generalizing acc with
  | nil => exact ⟨0, Nat.zero_le _, by simpa using evalLoopTo_nil emptyOracle _ env acc⟩
  | cons b bs ih =>
      have hst := evalTo_binary (op := .appendW)
        (evalTo_var emptyOracle ([b] :: acc :: env) 0)
        (evalTo_var emptyOracle ([b] :: acc :: env) 1)
      rcases ih (b :: acc) with ⟨s2, hs2, hev2⟩
      have hc := evalLoopTo_cons (by simpa [evalBinOp] using hst) hev2
      refine ⟨_, ?_, by simpa [List.reverse_cons, List.append_assoc, List.append_nil] using hc⟩
      simp only [List.length_cons, binOpCost, List.length_nil] at hs2 ⊢
      nlinarith

/-- Length bound for `incDyadic`: incrementing increases length by at most `1`. -/
theorem incDyadic_length_le (w : Word) : (incDyadic w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [incDyadic]
  | cons b tl ih =>
      cases b with
      | false => simp [incDyadic]
      | true => simp [incDyadic]; omega

/-- Exact specification of `incDyadicProg e`: computes `incDyadic v` in quadratic time `O(|v|^2)`. -/
theorem evalTo_incDyadic {e env v s} (he : EvalTo emptyOracle e env v s []) :
    ∃ s' ≤ s + 32 * (v.length + 2) ^ 2 + 40,
      EvalTo emptyOracle (incDyadicProg e) env (incDyadic v) s' [] := by
  have hinit := evalTo_binary (op := .pairW)
    (evalTo_const emptyOracle env [true]) (evalTo_const emptyOracle env [])
  rcases evalLoopTo_incDyadic_fwd env v true [] with ⟨sf, hsf, hEtF⟩
  have hloop1 := evalTo_loopBits he (by simpa [evalBinOp] using hinit) hEtF
  simp only [Bool.true_and] at hloop1
  set mid := pairWord [v.all (fun b => b)]
    ((if v.all (fun b => b) then List.replicate v.length false else (incDyadic v).reverse) ++ [])
  have hmid_eq : (if v.all (fun b => b) then false :: List.replicate v.length false
      else (incDyadic v).reverse) = (incDyadic v).reverse := by
    cases hall : v.all (fun b => b) with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        have hv : v = tallyWord v.length :=
          eq_tallyWord_of_isTallyWord ((isTallyWord_iff v).mpr (fun b hb => List.all_eq_true.mp hall b hb))
        have hinc_t : ∀ k : Nat, false :: List.replicate k false = (incDyadic (tallyWord k)).reverse := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
              simp only [tallyWord, List.replicate_succ, incDyadic, List.reverse_cons] at ihk ⊢
              rw [← ihk]; clear ihk
              induction k with
              | zero => rfl
              | succ m ihm => simp only [List.replicate_succ, List.cons_append] at ihm ⊢; rw [ihm]
        rw [hv, tallyWord_length, hinc_t]
  have hcond := evalTo_congr_out (v' := [v.all (fun b => b)])
    (evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW) (evalTo_var emptyOracle (mid :: env) 0)))
    (by simp [evalUnaryOp, mid])
  have hsnd := evalTo_congr_out
    (v' := if v.all (fun b => b) then List.replicate v.length false else (incDyadic v).reverse)
    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle (mid :: env) 0))
    (by simp [evalUnaryOp, mid])
  have hlen_inc : (incDyadic v).length ≤ v.length + 1 := incDyadic_length_le v
  have hmid_len : mid.length ≤ 2 * v.length + 10 := by
    simp only [mid, pairWord_length, List.length_singleton, List.append_nil]
    cases v.all (fun b => b) <;> simp <;> omega
  cases hall : v.all (fun b => b) with
  | true =>
      have hbr := evalTo_ite_true (f := .unary .sndW (.var 0)) hcond
        (by simp [hall]) (evalTo_unary (op := .consBit false) hsnd)
      have hbr' := evalTo_congr_out (v' := (incDyadic v).reverse) hbr (by
        have hrep_eq : false :: List.replicate v.length false = (incDyadic v).reverse := by
          simpa [hall] using hmid_eq
        simp only [evalUnaryOp, hall, ↓reduceIte]; exact hrep_eq)
      rcases evalLoopTo_rev ((incDyadic v).reverse :: mid :: env) (incDyadic v).reverse [] with
        ⟨sr, hsr, hEtR⟩
      have hloop2 := evalTo_loopBits (evalTo_var emptyOracle ((incDyadic v).reverse :: mid :: env) 0)
        (evalTo_const emptyOracle _ []) hEtR
      have hfull := evalTo_letE hloop1 (evalTo_letE hbr' hloop2)
      refine ⟨_, ?_, by
        simpa [incDyadicProg, List.getD_cons_zero, List.reverse_reverse, List.append_nil] using hfull⟩
      simp only [List.length_cons, List.length_nil, unaryOpCost, binOpCost, List.length_reverse] at hsf hsr ⊢
      nlinarith
  | false =>
      have hbr := evalTo_ite_false (t := .unary (.consBit false) (.unary .sndW (.var 0)))
        hcond (by simp [hall]) hsnd
      have hbr' := evalTo_congr_out (v' := (incDyadic v).reverse) hbr
        (by simp only [hall, Bool.false_eq_true, ↓reduceIte])
      rcases evalLoopTo_rev ((incDyadic v).reverse :: mid :: env) (incDyadic v).reverse [] with
        ⟨sr, hsr, hEtR⟩
      have hloop2 := evalTo_loopBits (evalTo_var emptyOracle ((incDyadic v).reverse :: mid :: env) 0)
        (evalTo_const emptyOracle _ []) hEtR
      have hfull := evalTo_letE hloop1 (evalTo_letE hbr' hloop2)
      refine ⟨_, ?_, by
        simpa [incDyadicProg, List.getD_cons_zero, List.reverse_reverse, List.append_nil] using hfull⟩
      simp only [List.length_cons, List.length_nil, unaryOpCost, binOpCost, List.length_reverse] at hsf hsr ⊢
      nlinarith

/-- Length comparison program `lenLeProg aE bE`: outputs `[decide (a.length ≤ b.length)]`. -/
def lenLeProg (aE bE : WordProg) : WordProg :=
  .unary .isNil (.loopBits bE aE (.unary .tailW (.var 1)))

/-- `lenLeProg` is oracle-free whenever both subprograms are. -/
theorem lenLeProg_oracleFree {aE bE : WordProg} (ha : OracleFree aE) (hb : OracleFree bE) :
    OracleFree (lenLeProg aE bE) := by
  unfold OracleFree at ha hb ⊢; simp [lenLeProg, isOracleFree, ha, hb]

/-- Exact specification of `lenLeProg`. -/
theorem evalTo_lenLe {aE bE env va sa vb sb}
    (ha : EvalTo emptyOracle aE env va sa []) (hb : EvalTo emptyOracle bE env vb sb []) :
    EvalTo emptyOracle (lenLeProg aE bE) env [decide (va.length ≤ vb.length)]
      (sb + sa + 2 * vb.length + 2) [] := by
  have hloop : ∀ (ws acc : Word),
      EvalLoopTo emptyOracle (.unary .tailW (.var 1)) env ws acc (acc.drop ws.length)
        (2 * ws.length) [] := by
    intro ws; induction ws with
    | nil => intro acc; simpa using evalLoopTo_nil emptyOracle _ env acc
    | cons b bs ih =>
        intro acc
        have hst := evalTo_unary (op := .tailW) (evalTo_var emptyOracle ([b] :: acc :: env) 1)
        have h2 := ih acc.tail
        have hdrop : acc.tail.drop bs.length = acc.drop (b :: bs).length := by cases acc <;> simp
        rw [hdrop] at h2
        have hc := evalLoopTo_cons (by simpa [evalUnaryOp, unaryOpCost] using hst) h2
        simpa [List.length_cons, Nat.mul_succ, Nat.add_comm] using hc
  have hEt := evalTo_unary (op := .isNil) (evalTo_loopBits hb ha (hloop vb va))
  have hisNil : (va.drop vb.length).isEmpty = decide (va.length ≤ vb.length) := by
    apply Bool.eq_iff_iff.mpr; simp
  simpa [lenLeProg, evalUnaryOp, unaryOpCost, hisNil, List.append_nil, Nat.add_assoc] using hEt

/-- Lower bound `2 ^ w.length ≤ dyadicIdx w + 1` bounding the length of `ofDyadicIdx k`. -/
theorem two_pow_le_dyadicIdx_add_one (w : Word) : 2 ^ w.length ≤ dyadicIdx w + 1 := by
  induction w with
  | nil => simp [dyadicIdx]
  | cons b tl ih =>
      cases b <;> simp [dyadicIdx, Nat.pow_succ] <;> omega

/-- Every dyadic index `k < 2 ^ (L + 1)` decodes to a word of length at most `L + 1`. -/
theorem ofDyadicIdx_length_le_of_lt_pow {k L : Nat} (hk : k < 2 ^ (L + 1)) :
    (ofDyadicIdx k).length ≤ L + 1 := by
  have h1 := two_pow_le_dyadicIdx_add_one (ofDyadicIdx k)
  rw [dyadicIdx_ofDyadicIdx] at h1
  have h2 : 2 ^ (ofDyadicIdx k).length ≤ 2 ^ (L + 1) := by omega
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp h2

/-- Every language in `NP` belongs to `EXP` (`InNP L → InEXP L`) via deterministic dyadic witness
enumeration up to length `q.eval x.length`. -/
theorem inNP_sub_inEXP {L : Lang} (hL : InNP L) : InEXP L := by
  rcases hL with ⟨V, q, B, hofV, hTotV, hSpec⟩
  rcases B.le_clockP with ⟨kB, hkB⟩
  rcases polyLenProg_spec q with ⟨Bq, hBq⟩
  rcases clockCapProg_spec kB with ⟨Bcap, hBcap⟩
  let pairLenB : PolyBound := ((PolyBound.linear 2).add q).add (PolyBound.const 4)
  -- Loop env: `[capQ, x]`; step env: `[bit] :: acc :: [capQ, x]`.
  -- `acc = pairWord [true] []` once found, or `pairWord [false] (ofDyadicIdx k)` while searching.
  let stepProg : WordProg :=
    .ite (.unary .headBit (.unary .fstW (.var 1)))
      (.var 1)
      (.letE (.unary .sndW (.var 1))
        (.ite (lenLeProg (.var 0) (.var 3))
          (.letE (.binary .pairW (.var 4) (.var 0))
            (.letE (.simClocked (.const (encodeProgW V)) (.const (tallyWord kB))
                (.var 0) (clockCapProg kB))
              (.ite (.unary .headBit (.unary .tailW (.var 0)))
                (.binary .pairW (.const [true]) (.const []))
                (.binary .pairW (.const [false]) (incDyadicProg (.var 2))))))
          (.binary .pairW (.const [false]) (incDyadicProg (.var 0)))))
  let prog : WordProg :=
    .letE (polyLenProg q)
      (.unary .headBit (.unary .fstW
        (.loopBits (expLenProg (.unary (.consBit true) (.var 0)))
          (.binary .pairW (.const [false]) (.const [])) stepProg)))
  have hofStep : OracleFree stepProg := by
    have h1 : isOracleFree (lenLeProg (.var 0) (.var 3)) = true := lenLeProg_oracleFree rfl rfl
    have h2 : isOracleFree (clockCapProg kB) = true := clockCapProg_oracleFree kB
    have h3 : isOracleFree (incDyadicProg (.var 2)) = true := incDyadicProg_oracleFree rfl
    have h4 : isOracleFree (incDyadicProg (.var 0)) = true := incDyadicProg_oracleFree rfl
    simp [OracleFree, stepProg, isOracleFree, h1, h2, h3, h4]
  have hofProg : OracleFree prog := by
    have h1 : isOracleFree (polyLenProg q) = true := polyLenProg_oracleFree q
    have h2 : isOracleFree (expLenProg (.unary (.consBit true) (.var 0))) = true :=
      expLenProg_oracleFree rfl
    have h3 : isOracleFree stepProg = true := hofStep
    simp [OracleFree, prog, isOracleFree, h1, h2, h3]
  let Biter1 : PolyBound := (Bcap.comp pairLenB).add ((⟨1, kB⟩ : PolyBound).comp pairLenB)
  let Biter2 : PolyBound := ((q.mul q).scale 64).add (q.scale 256)
  let Biter3 : PolyBound := (PolyBound.linear 128).add (PolyBound.const ((encodeProgW V).length + 4 * kB + 800))
  let Biter : PolyBound := (Biter1.add Biter2).add Biter3
  rcases (Bq.add Biter).le_exp with ⟨c0, hc0⟩
  let Bexp : PolyBound := (q.add (PolyBound.linear (c0 + 4))).add (PolyBound.const (c0 + 20))
  refine ⟨prog, Bexp, hofProg, fun x => ?_⟩
  rcases hBq x [] with ⟨capQ, scapQ, hscapQ, hcapQLen, hEtCapQ⟩
  rcases evalLoopTo_expLen [capQ, x] (true :: capQ) [true] with ⟨iterW, siter, hsiter, hiterLen, hEtIterL⟩
  have hiterLen' : iterW.length = 2 ^ (q.eval x.length + 1) := by simpa [hcapQLen] using hiterLen
  have hsiter' : siter ≤ 5 * 2 ^ (q.eval x.length + 1) := by
    simp only [List.length_cons, List.length_nil, hcapQLen] at hsiter; omega
  have hEtIter := evalTo_loopBits
    (evalTo_unary (op := .consBit true) (evalTo_var emptyOracle [capQ, x] 0))
    (evalTo_const emptyOracle [capQ, x] [true]) hEtIterL
  let isWit (w : Word) : Bool :=
    decide (w.length ≤ q.eval x.length) &&
      match evalWord emptyOracle V [pairWord x w] (B.eval (pairWord x w).length) with
      | some ([true], _, _) => true
      | _ => false
  let foundBefore (k : Nat) : Bool := (List.range k).any fun j => isWit (ofDyadicIdx j)
  let stateOf (k : Nat) : Word :=
    if foundBefore k then pairWord [true] [] else pairWord [false] (ofDyadicIdx k)
  have hfound_succ : ∀ k, foundBefore (k + 1) = (foundBefore k || isWit (ofDyadicIdx k)) := by
    intro k; simp [foundBefore, List.range_succ]
  have hBiter_parts :
      (Bcap.comp pairLenB).eval x.length + ((⟨1, kB⟩ : PolyBound).comp pairLenB).eval x.length +
        64 * (q.eval x.length * q.eval x.length) + 256 * q.eval x.length + 128 * (x.length + 1) +
        ((encodeProgW V).length + 4 * kB + 800) ≤ Biter.eval x.length := by
    have h1 : (Bcap.comp pairLenB).eval x.length + ((⟨1, kB⟩ : PolyBound).comp pairLenB).eval x.length ≤
        Biter1.eval x.length := PolyBound.add_le _ _ x.length
    have h2 : 64 * (q.eval x.length * q.eval x.length) + 256 * q.eval x.length ≤
        Biter2.eval x.length := by
      have ha := PolyBound.add_le ((q.mul q).scale 64) (q.scale 256) x.length
      have hs1 := PolyBound.scale_eval 64 (q.mul q) x.length
      have hs2 := PolyBound.scale_eval 256 q x.length
      have hm := PolyBound.mul_le q q x.length
      have heq : (((q.mul q).scale 64).add (q.scale 256)).eval x.length = Biter2.eval x.length := rfl
      omega
    have h3 : 128 * (x.length + 1) + ((encodeProgW V).length + 4 * kB + 800) ≤
        Biter3.eval x.length := by
      have ha := PolyBound.add_le (PolyBound.linear 128)
        (PolyBound.const ((encodeProgW V).length + 4 * kB + 800)) x.length
      have hlin : 128 * (x.length + 1) ≤ (PolyBound.linear 128).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hc := PolyBound.le_const ((encodeProgW V).length + 4 * kB + 800) x.length
      exact le_trans (Nat.add_le_add hlin hc) ha
    have h12 := PolyBound.add_le Biter1 Biter2 x.length
    have h123 := PolyBound.add_le (Biter1.add Biter2) Biter3 x.length
    have hcomb : Biter1.eval x.length + Biter2.eval x.length + Biter3.eval x.length ≤
        Biter.eval x.length := le_trans (Nat.add_le_add_right h12 _) h123
    linarith [h1, h2, h3, hcomb]
  have hq_le_q2 : q.eval x.length ≤ q.eval x.length * q.eval x.length := by
    cases h : q.eval x.length with
    | zero => simp
    | succ m => nlinarith
  have hstep_run : ∀ (b : Bool) (k : Nat), k < 2 ^ (q.eval x.length + 1) →
      ∃ s ≤ Biter.eval x.length,
        EvalTo emptyOracle stepProg ([b] :: stateOf k :: [capQ, x]) (stateOf (k + 1)) s [] := by
    intro b k hk
    have hcandLen : (ofDyadicIdx k).length ≤ q.eval x.length + 1 :=
      ofDyadicIdx_length_le_of_lt_pow hk
    cases hfb : foundBefore k with
    | true =>
        have hst : stateOf k = pairWord [true] [] := by simp [stateOf, hfb]
        have hnext : stateOf (k + 1) = pairWord [true] [] := by simp [stateOf, hfound_succ, hfb]
        rw [hst, hnext]
        have hcond1 := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
          (evalTo_var emptyOracle ([b] :: pairWord [true] [] :: [capQ, x]) 1))
        simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, fstWord_pairWord] at hcond1
        have hite := evalTo_ite_true
          (f := .letE (.unary .sndW (.var 1))
            (.ite (lenLeProg (.var 0) (.var 3))
              (.letE (.binary .pairW (.var 4) (.var 0))
                (.letE (.simClocked (.const (encodeProgW V)) (.const (tallyWord kB))
                    (.var 0) (clockCapProg kB))
                  (.ite (.unary .headBit (.unary .tailW (.var 0)))
                    (.binary .pairW (.const [true]) (.const []))
                    (.binary .pairW (.const [false]) (incDyadicProg (.var 2))))))
              (.binary .pairW (.const [false]) (incDyadicProg (.var 0)))))
          hcond1 rfl (evalTo_var emptyOracle ([b] :: pairWord [true] [] :: [capQ, x]) 1)
        refine ⟨_, ?_, by
          simpa [stepProg, List.getD_cons_succ, List.getD_cons_zero, List.append_nil] using hite⟩
        simp only [unaryOpCost, pairWord_length, List.length_singleton, List.length_nil]
        omega
    | false =>
        set w := ofDyadicIdx k
        have hst : stateOf k = pairWord [false] w := by simp [stateOf, hfb, w]
        rw [hst]
        have hcond1 := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
          (evalTo_var emptyOracle ([b] :: pairWord [false] w :: [capQ, x]) 1))
        simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, fstWord_pairWord] at hcond1
        have hsnd := evalTo_unary (op := .sndW)
          (evalTo_var emptyOracle ([b] :: pairWord [false] w :: [capQ, x]) 1)
        simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, sndWord_pairWord] at hsnd
        set env1 : List Word := [w, [b], pairWord [false] w, capQ, x]
        have hlenTest := evalTo_lenLe (evalTo_var emptyOracle env1 0) (evalTo_var emptyOracle env1 3)
        simp only [env1, List.getD_cons_zero, List.getD_cons_succ, hcapQLen] at hlenTest
        by_cases hwl : w.length ≤ q.eval x.length
        · set u := pairWord x w
          have huLen : u.length ≤ pairLenB.eval x.length := by
            have ha1 := PolyBound.add_le (PolyBound.linear 2) q x.length
            have ha2 := PolyBound.add_le ((PolyBound.linear 2).add q) (PolyBound.const 4) x.length
            have hlin : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
              simp [PolyBound.linear, PolyBound.eval]; omega
            have hc4 := PolyBound.le_const 4 x.length
            simp only [u, pairWord_length]; dsimp only [pairLenB]; omega
          rcases hTotV x w hwl with ⟨bv, sv, hsv, hevV⟩
          have hsimV : evalWord emptyOracle V [u] (clockP kB u.length) = some ([bv], sv, []) :=
            evalWord_mono (hkB u.length) hevV
          rcases hBcap u env1 with ⟨capB, scapB, hscapB, hcapBLen, hEtCapB⟩
          have hpair := evalTo_binary (op := .pairW)
            (evalTo_var emptyOracle env1 4) (evalTo_var emptyOracle env1 0)
          simp only [env1, List.getD_cons_zero, List.getD_cons_succ, evalBinOp] at hpair
          have hsim := evalTo_simClocked
            (evalTo_const emptyOracle (u :: env1) (encodeProgW V))
            (evalTo_const emptyOracle (u :: env1) (tallyWord kB))
            (evalTo_var emptyOracle (u :: env1) 0) hEtCapB
          simp only [List.getD_cons_zero, tallyWord_length, hcapBLen, le_refl, ↓reduceIte,
            decodeProgW_encodeProgW] at hsim
          have hofV' : isOracleFree V = true := hofV
          simp only [hofV', ↓reduceIte, hsimV] at hsim
          set simOut : Word := true :: [bv]
          have hchk := evalTo_unary (op := .headBit)
            (evalTo_unary (op := .tailW) (evalTo_var emptyOracle (simOut :: u :: env1) 0))
          simp only [List.getD_cons_zero, evalUnaryOp, simOut, List.tail_cons] at hchk
          have hBcap_le : scapB ≤ (Bcap.comp pairLenB).eval x.length :=
            le_trans hscapB (le_trans (Bcap.mono huLen) (PolyBound.comp_le Bcap pairLenB x.length))
          have hclk_le : clockP kB u.length ≤ ((⟨1, kB⟩ : PolyBound).comp pairLenB).eval x.length + kB := by
            have h1 : (u.length + 1) ^ kB ≤ (⟨1, kB⟩ : PolyBound).eval u.length := by
              simp [PolyBound.eval]
            have h2 := le_trans ((⟨1, kB⟩ : PolyBound).mono huLen)
              (PolyBound.comp_le ⟨1, kB⟩ pairLenB x.length)
            simp only [clockP]; omega
          cases bv with
          | true =>
              have hisW : isWit w = true := by dsimp only [isWit]; rw [hevV]; simp [hwl]
              have hnext : stateOf (k + 1) = pairWord [true] [] := by
                simp [stateOf, hfound_succ, hfb, hisW, w]
              have hret := evalTo_binary (op := .pairW)
                (evalTo_const emptyOracle (simOut :: u :: env1) [true])
                (evalTo_const emptyOracle (simOut :: u :: env1) [])
              have hite3 := evalTo_ite_true
                (f := .binary .pairW (.const [false]) (incDyadicProg (.var 2))) hchk rfl hret
              have hbody := evalTo_letE hpair (evalTo_letE hsim hite3)
              have hite2 := evalTo_ite_true
                (f := .binary .pairW (.const [false]) (incDyadicProg (.var 0)))
                hlenTest (by simp [hwl]) hbody
              have hite1 := evalTo_ite_false (t := .var 1) hcond1 rfl (evalTo_letE hsnd hite2)
              refine ⟨_, ?_, by
                rw [hnext]
                simpa [stepProg, evalBinOp, List.append_nil] using hite1⟩
              simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons, List.length_nil]
              have hu_len_eq : u.length = 2 * x.length + w.length + 1 := by simp [u]
              omega
          | false =>
              have hisW : isWit w = false := by dsimp only [isWit]; rw [hevV]; simp [hwl]
              have hnext : stateOf (k + 1) = pairWord [false] (incDyadic w) := by
                simp [stateOf, hfound_succ, hfb, hisW, w]
              rcases evalTo_incDyadic (evalTo_var emptyOracle (simOut :: u :: env1) 2) with
                ⟨sinc, hsinc, hEtInc⟩
              simp only [List.getD_cons_succ, List.getD_cons_zero, env1] at hsinc hEtInc
              have hret := evalTo_binary (op := .pairW)
                (evalTo_const emptyOracle (simOut :: u :: env1) [false]) hEtInc
              have hite3 := evalTo_ite_false
                (t := .binary .pairW (.const [true]) (.const [])) hchk rfl hret
              have hbody := evalTo_letE hpair (evalTo_letE hsim hite3)
              have hite2 := evalTo_ite_true
                (f := .binary .pairW (.const [false]) (incDyadicProg (.var 0)))
                hlenTest (by simp [hwl]) hbody
              have hite1 := evalTo_ite_false (t := .var 1) hcond1 rfl (evalTo_letE hsnd hite2)
              have hincLen : (incDyadic w).length ≤ w.length + 1 := incDyadic_length_le w
              refine ⟨_, ?_, by
                rw [hnext]
                simpa [stepProg, evalBinOp, List.append_nil] using hite1⟩
              simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                List.length_nil] at hsinc ⊢
              have hu_len_eq : u.length = 2 * x.length + w.length + 1 := by simp [u]
              have hwle : w.length ≤ q.eval x.length + 1 := hcandLen
              have hsq : (w.length + 2) ^ 2 ≤ (q.eval x.length + 2) ^ 2 :=
                Nat.pow_le_pow_left (by omega) 2
              have hq2 : 32 * (q.eval x.length + 2) ^ 2 ≤
                  64 * (q.eval x.length * q.eval x.length) + 128 * q.eval x.length + 128 := by
                have : (q.eval x.length + 2) ^ 2 = q.eval x.length * q.eval x.length + 4 * q.eval x.length + 4 := by
                  ring
                omega
              omega
        · have hisW : isWit w = false := by dsimp only [isWit]; simp [hwl]
          have hnext : stateOf (k + 1) = pairWord [false] (incDyadic w) := by
            simp [stateOf, hfound_succ, hfb, hisW, w]
          rcases evalTo_incDyadic (evalTo_var emptyOracle env1 0) with ⟨sinc, hsinc, hEtInc⟩
          simp only [List.getD_cons_zero, env1] at hsinc hEtInc
          have hret := evalTo_binary (op := .pairW)
            (evalTo_const emptyOracle env1 [false]) hEtInc
          have hite2 := evalTo_ite_false
            (t := .letE (.binary .pairW (.var 4) (.var 0))
              (.letE (.simClocked (.const (encodeProgW V)) (.const (tallyWord kB))
                  (.var 0) (clockCapProg kB))
                (.ite (.unary .headBit (.unary .tailW (.var 0)))
                  (.binary .pairW (.const [true]) (.const []))
                  (.binary .pairW (.const [false]) (incDyadicProg (.var 2))))))
            hlenTest (by simp [hwl]) hret
          have hite1 := evalTo_ite_false (t := .var 1) hcond1 rfl (evalTo_letE hsnd hite2)
          have hincLen : (incDyadic w).length ≤ w.length + 1 := incDyadic_length_le w
          refine ⟨_, ?_, by
            rw [hnext]
            simpa [stepProg, evalBinOp, List.append_nil] using hite1⟩
          simp only [unaryOpCost, binOpCost, pairWord_length, List.length_singleton] at hsinc ⊢
          have hwle : w.length ≤ q.eval x.length + 1 := hcandLen
          have hsq : (w.length + 2) ^ 2 ≤ (q.eval x.length + 3) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          have hq2 : 32 * (q.eval x.length + 3) ^ 2 ≤
              64 * (q.eval x.length * q.eval x.length) + 192 * q.eval x.length + 288 := by
            have : (q.eval x.length + 3) ^ 2 = q.eval x.length * q.eval x.length + 6 * q.eval x.length + 9 := by
              ring
            omega
          omega
  -- Fold `hstep_run` over any suffix `ws` starting from `stateOf k`.
  have hfold : ∀ (ws : List Bool) (k : Nat), k + ws.length ≤ 2 ^ (q.eval x.length + 1) →
      ∃ s ≤ ws.length * Biter.eval x.length,
        EvalLoopTo emptyOracle stepProg [capQ, x] ws (stateOf k) (stateOf (k + ws.length)) s [] := by
    intro ws; induction ws with
    | nil => intro k _; exact ⟨0, Nat.zero_le _, by simpa using evalLoopTo_nil emptyOracle _ _ _⟩
    | cons b bs ih =>
        intro k hk
        simp only [List.length_cons] at hk ⊢
        rcases hstep_run b k (by omega) with ⟨s1, hs1, hEt1⟩
        rcases ih (k + 1) (by omega) with ⟨s2, hs2, hEt2⟩
        refine ⟨s1 + s2, by rw [Nat.succ_mul]; omega, ?_⟩
        have hc := evalLoopTo_cons hEt1 hEt2
        simpa [Nat.add_assoc, Nat.add_comm 1, List.append_nil] using hc
  rcases hfold iterW 0 (by simp [hiterLen']) with ⟨sL, hsL, hEtL⟩
  have hst0 : stateOf 0 = pairWord [false] [] := by simp [stateOf, foundBefore, ofDyadicIdx]
  rw [hst0, Nat.zero_add, hiterLen'] at hEtL
  have hinit := evalTo_binary (op := .pairW)
    (evalTo_const emptyOracle [capQ, x] [false]) (evalTo_const emptyOracle [capQ, x] [])
  have hloop := evalTo_loopBits hEtIter (by simpa [evalBinOp] using hinit) hEtL
  have hextr := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW) hloop)
  have hfull := evalTo_letE hEtCapQ hextr
  -- Prove that `headBit (fstWord (stateOf (2 ^ (q.eval x.length + 1)))) = [L x]`.
  have hfb_eq : foundBefore (2 ^ (q.eval x.length + 1)) = L x := by
    apply Bool.eq_iff_iff.mpr
    rw [hSpec x]
    simp only [foundBefore, List.any_eq_true, List.mem_range, isWit, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨j, _, hjlen, hjv⟩
      cases hev : evalWord emptyOracle V [pairWord x (ofDyadicIdx j)]
          (B.eval (pairWord x (ofDyadicIdx j)).length) with
      | none => rw [hev] at hjv; simp at hjv
      | some rr =>
          rcases rr with ⟨vr, sr, qsr⟩
          cases vr with
          | nil => rw [hev] at hjv; simp at hjv
          | cons b0 tl0 =>
              cases tl0 with
              | cons _ _ => rw [hev] at hjv; simp at hjv
              | nil =>
                  cases b0 with
                  | false => rw [hev] at hjv; simp at hjv
                  | true =>
                      have hsb := evalWord_steps_bounds hev
                      have hqs := (evalWord_oracleFree_ext (O₂ := emptyOracle) hofV hev).1
                      rw [hqs] at hev
                      exact ⟨ofDyadicIdx j, hjlen, sr, hsb.2, hev⟩
    · rintro ⟨w, hwlen, sw, _, hevw⟩
      refine ⟨dyadicIdx w, ?_, by simpa using hwlen, by rw [ofDyadicIdx_dyadicIdx, hevw]⟩
      have h1 := dyadicIdx_add_two_le w
      have h2 : 2 ^ (w.length + 1) ≤ 2 ^ (q.eval x.length + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
  have hout_eq : evalUnaryOp .headBit (evalUnaryOp .fstW (stateOf (2 ^ (q.eval x.length + 1)))) =
      [L x] := by
    simp only [stateOf, hfb_eq, evalUnaryOp]
    cases L x <;> simp
  have hfull' := evalTo_congr_out (evalTo_congr_qs (qs' := []) hfull (by simp)) hout_eq
  have hst_len : (stateOf (2 ^ (q.eval x.length + 1))).length ≤ 2 * (q.eval x.length + 1) + 12 := by
    simp only [stateOf]
    cases foundBefore (2 ^ (q.eval x.length + 1)) with
    | true => simp [pairWord_length]
    | false =>
        have hl : (ofDyadicIdx (2 ^ (q.eval x.length + 1))).length ≤ q.eval x.length + 2 := by
          have h1 := two_pow_le_dyadicIdx_add_one (ofDyadicIdx (2 ^ (q.eval x.length + 1)))
          rw [dyadicIdx_ofDyadicIdx] at h1
          have h2 : 2 ^ (q.eval x.length + 1) + 1 ≤ 2 ^ (q.eval x.length + 2) := by
            simp [Nat.pow_succ]; have := Nat.one_le_pow (q.eval x.length + 1) 2 (by omega); omega
          exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (le_trans h1 h2)
        simp only [Bool.false_eq_true, ↓reduceIte, pairWord_length, List.length_singleton]; omega
  have hprog_eq : prog =
      .letE (polyLenProg q)
        (.unary .headBit (.unary .fstW
          (.loopBits (.loopBits (.unary (.consBit true) (.var 0)) (.const [true])
              (.binary .appendW (.var 1) (.var 1)))
            (.binary .pairW (.const [false]) (.const [])) stepProg))) := rfl
  rw [hprog_eq]
  exact evalTo_bound_elim hfull' (by
    have hadd_b := PolyBound.add_le Bq Biter x.length
    have hle_e := hc0 x.length
    have hBexp_ge : q.eval x.length + (c0 * (x.length + 1) + c0) + 10 ≤ Bexp.eval x.length := by
      have ha1 := PolyBound.add_le q (PolyBound.linear (c0 + 4)) x.length
      have ha2 := PolyBound.add_le (q.add (PolyBound.linear (c0 + 4))) (PolyBound.const (c0 + 20)) x.length
      have hlin : (c0 + 4) * (x.length + 1) ≤ (PolyBound.linear (c0 + 4)).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]
      have hlin_split : c0 * (x.length + 1) + 4 * (x.length + 1) = (c0 + 4) * (x.length + 1) := by ring
      have hc := PolyBound.le_const (c0 + 20) x.length
      dsimp only [Bexp]; omega
    have h2pow_split : 2 ^ (q.eval x.length + 1) * 2 ^ (c0 * (x.length + 1) + c0) * 64 ≤
        2 ^ Bexp.eval x.length := by
      have h64 : 64 = 2 ^ 6 := rfl
      rw [h64, ← Nat.pow_add, ← Nat.pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have hq_pow : q.eval x.length + 1 ≤ 2 ^ (q.eval x.length + 1) := by
      induction q.eval x.length with
      | zero => simp
      | succ m ih => simp [Nat.pow_succ]; omega
    have hp1 : 1 ≤ 2 ^ (q.eval x.length + 1) := Nat.one_le_pow _ _ (by omega)
    have hp2 : 1 ≤ 2 ^ (c0 * (x.length + 1) + c0) := Nat.one_le_pow _ _ (by omega)
    have hmul_iter : iterW.length * Biter.eval x.length ≤
        2 ^ (q.eval x.length + 1) * 2 ^ (c0 * (x.length + 1) + c0) := by
      rw [hiterLen']; exact Nat.mul_le_mul_left _ (by omega)
    have hsL' : sL ≤ 2 ^ (q.eval x.length + 1) * 2 ^ (c0 * (x.length + 1) + c0) :=
      le_trans hsL hmul_iter
    have hsiter' : siter ≤ 5 * 2 ^ (q.eval x.length + 1) := by
      simp only [List.length_cons, List.length_nil, hcapQLen] at hsiter; omega
    simp only [unaryOpCost, binOpCost, List.length_singleton, List.length_nil]
    nlinarith)

/-- Every language in `NP` is computable (`InNP L → ComputableLang L`). -/
theorem inNP_implies_computableLang {L : Lang} (hL : InNP L) : ComputableLang L :=
  inEXP_implies_computableLang (inNP_sub_inEXP hL)

/-- **Effective Search for Computable Non-`P` Languages:**
any computable language `L ∉ InP` is recursively uniformly hard for `P` across infinitely many
input lengths (`IsRecInfUniformlyHard L`). -/
theorem computable_not_inP_implies_rec_inf_uniformly_hard {L : Lang}
    (hComp : ComputableLang L) (hNotP : ¬ InP L) : IsRecInfUniformlyHard L := by
  classical
  rcases hComp with ⟨pL, hofL, hpL⟩
  -- Candidate `cand = pairWord x (pairWord budP (pairWord degL capL))`.
  -- Input `inp = pairWord desc mW`, passed as `u = pairWord inp cand`.
  let pred : WordProg :=
    .letE (.unary .fstW (.var 0))
      (.letE (.unary .sndW (.var 1))
        (.letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (lenLeProg (.unary .sndW (.var 3)) (.var 1))
              (.letE (.simClocked (.unary .fstW (.unary .fstW (.var 3)))
                  (.unary .sndW (.unary .fstW (.var 3))) (.var 1) (.unary .fstW (.var 0)))
                (.ite (.unary .isNil (.var 0))
                  (.const [false])
                  (.letE (.simClocked (.const (encodeProgW pL))
                      (.unary .fstW (.unary .sndW (.var 1))) (.var 2)
                      (.unary .sndW (.unary .sndW (.var 1))))
                    (.ite (.unary .headBit (.var 0))
                      (.letE (.ite (.unary .headBit (.var 1))
                          (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))) (.const [false]))
                        (.ite (.var 0)
                          (.unary .notBit (.unary .tailW (.var 1)))
                          (.unary .notBit (.unary .notBit (.unary .tailW (.var 1))))))
                      (.const [false])))))
              (.const [false])))))
  let ext : WordProg := .unary .fstW (.unary .sndW (.var 0))
  have hofPred : OracleFree pred := by
    have h1 : isOracleFree (lenLeProg (.unary .sndW (.var 3)) (.var 1)) = true :=
      lenLeProg_oracleFree rfl rfl
    simp [OracleFree, pred, isOracleFree, h1]
  have hofExt : OracleFree ext := rfl
  -- Pure specification of `pred` on `pairWord inp cand`.
  let okCand (inp cand : Word) : Bool :=
    let desc := fstWord inp
    let mW := sndWord inp
    let x := fstWord cand
    let rest := sndWord cand
    let budP := fstWord rest
    let degL := fstWord (sndWord rest)
    let capL := sndWord (sndWord rest)
    decide (mW.length ≤ x.length) &&
      decide (clockP (sndWord desc).length x.length ≤ budP.length) &&
      decide (clockP degL.length x.length ≤ capL.length) &&
      match evalWord emptyOracle pL [x] (clockP degL.length x.length) with
      | none => false
      | some (vr, _, _) => clockedPRunW desc x != headBool vr
  have hpred_eval : ∀ u : Word, ∃ fl s,
      evalWord emptyOracle pred [u] fl = some ([okCand (fstWord u) (sndWord u)], s, []) := by
    intro u
    set inp := fstWord u; set cand := sndWord u
    set x := fstWord cand; set rest := sndWord cand
    set desc := fstWord inp; set mW := sndWord inp
    set budP := fstWord rest; set degL := fstWord (sndWord rest); set capL := sndWord (sndWord rest)
    have h1 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0)
    have h2 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [inp, u] 1)
    have h3 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [cand, inp, u] 0)
    have h4 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [x, cand, inp, u] 1)
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp] at h1 h2 h3 h4
    set env4 : List Word := [rest, x, cand, inp, u]
    have hlen := evalTo_lenLe
      (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env4 3))
      (evalTo_var emptyOracle env4 1)
    simp only [env4, List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp] at hlen
    by_cases hmx : mW.length ≤ x.length
    · have hsim1 := evalTo_simClocked
        (evalTo_unary (op := .fstW) (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env4 3)))
        (evalTo_unary (op := .sndW) (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env4 3)))
        (evalTo_var emptyOracle env4 1)
        (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env4 0))
      simp only [env4, List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp] at hsim1
      by_cases hbp : clockP (sndWord desc).length x.length ≤ budP.length
      · set r1 :=
          if isOracleFree (decodeProgW (fstWord desc)) then
            match evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
                (clockP (sndWord desc).length x.length) with
            | none => [false]
            | some (vr, _, _) => true :: vr
          else [false]
        have hr1_eq : (if clockP (sndWord desc).length x.length ≤ budP.length then r1 else []) = r1 := by
          simp [hbp]
        have hr1_ne : r1.isEmpty = false := by
          dsimp only [r1]
          cases isOracleFree (decodeProgW (fstWord desc))
          · rfl
          · cases evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
              (clockP (sndWord desc).length x.length) <;> rfl
        have hr1_clk : (if headBool r1 then headBool r1.tail else false) = clockedPRunW desc x := by
          dsimp only [r1, clockedPRunW, clockedPPartialW]
          by_cases hofD : isOracleFree (decodeProgW (fstWord desc)) = true
          · simp only [hofD, ↓reduceIte]
            cases evalWord emptyOracle (decodeProgW (fstWord desc)) [x]
                (clockP (sndWord desc).length x.length) with
            | none => simp [headBool]
            | some rr => rcases rr with ⟨vr, _, _⟩; simp [headBool]
          · simp [hofD, headBool]
        have hsim1' := evalTo_congr_out (v' := r1) hsim1 (by
          dsimp only [r1, desc, budP] at hbp ⊢
          simp only [hbp, ↓reduceIte]; rfl)
        set env5 : List Word := r1 :: env4
        have hnil1 := evalTo_unary (op := .isNil) (evalTo_var emptyOracle env5 0)
        simp only [env5, List.getD_cons_zero, evalUnaryOp, hr1_ne] at hnil1
        have hsim2 := evalTo_simClocked
          (evalTo_const emptyOracle env5 (encodeProgW pL))
          (evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env5 1)))
          (evalTo_var emptyOracle env5 2)
          (evalTo_unary (op := .sndW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env5 1)))
        simp only [env5, env4, List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp,
          decodeProgW_encodeProgW] at hsim2
        have hofL' : isOracleFree pL = true := hofL
        simp only [hofL', ↓reduceIte] at hsim2
        by_cases hcl : clockP degL.length x.length ≤ capL.length
        · cases hevL : evalWord emptyOracle pL [x] (clockP degL.length x.length) with
          | none =>
              have hsim2' := evalTo_congr_out (v' := [false]) hsim2
                (by simp [degL, capL, hcl, hevL])
              have hbr2 := evalTo_ite_false
                (t := .letE (.ite (.unary .headBit (.var 1))
                    (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))) (.const [false]))
                  (.ite (.var 0)
                    (.unary .notBit (.unary .tailW (.var 1)))
                    (.unary .notBit (.unary .notBit (.unary .tailW (.var 1))))))
                (evalTo_unary (op := .headBit) (evalTo_var emptyOracle ([false] :: env5) 0)) rfl
                (evalTo_const emptyOracle ([false] :: env5) [false])
              have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
                (evalTo_ite_true (f := .const [false]) hlen (by simp [mW] at hmx; simp [hmx])
                  (evalTo_letE hsim1' (evalTo_ite_false (t := .const [false]) hnil1 rfl
                    (evalTo_letE hsim2' hbr2)))))))
              exact ⟨_, _, by
                simpa [pred, okCand, inp, cand, desc, mW, x, rest, budP, degL, capL,
                  hmx, hbp, hcl, hevL, List.append_nil] using hfull.2 _ (le_refl _)⟩
          | some rr =>
              rcases rr with ⟨vr, sr, qsr⟩
              have hsim2' := evalTo_congr_out (v' := true :: vr) hsim2
                (by simp [degL, capL, hcl, hevL])
              set env6 : List Word := (true :: vr) :: env5
              have hcbit_ev : ∃ sc, EvalTo emptyOracle
                  (.ite (.unary .headBit (.var 1))
                    (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))) (.const [false]))
                  env6 [clockedPRunW desc x] sc [] := by
                have hcnd := evalTo_congr_out (v' := [headBool r1])
                  (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env6 1))
                  (by
                    simp only [env6, env5, List.getD_cons_succ, List.getD_cons_zero]
                    cases hr1 : r1 with
                    | nil => simp [hr1] at hr1_ne
                    | cons b0 tl0 => cases b0 <;> simp [evalUnaryOp, headBool])
                cases hhr1 : headBool r1 with
                | true =>
                    have ht := evalTo_congr_out (v' := [headBool r1.tail])
                      (evalTo_unary (op := .notBit) (evalTo_unary (op := .notBit)
                        (evalTo_unary (op := .tailW) (evalTo_var emptyOracle env6 1))))
                      (by simp only [env6, env5, List.getD_cons_succ, List.getD_cons_zero,
                            evalUnaryOp, headBool_singleton, Bool.not_not])
                    have hi := evalTo_ite_true (f := .const [false]) hcnd (by simp [hhr1]) ht
                    rw [← hr1_clk]; simp only [hhr1, ↓reduceIte]
                    exact ⟨_, evalTo_congr_qs (qs' := []) hi (by simp)⟩
                | false =>
                    have hi := evalTo_ite_false
                      (t := .unary .notBit (.unary .notBit (.unary .tailW (.var 1))))
                      hcnd (by simp [hhr1]) (evalTo_const emptyOracle env6 [false])
                    rw [← hr1_clk]; simp only [hhr1, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨_, evalTo_congr_qs (qs' := []) hi (by simp)⟩
              rcases hcbit_ev with ⟨sc, hEtC⟩
              set env7 : List Word := [clockedPRunW desc x] :: env6
              have hxor_ev : ∃ sx, EvalTo emptyOracle
                  (.ite (.var 0)
                    (.unary .notBit (.unary .tailW (.var 1)))
                    (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))))
                  env7 [clockedPRunW desc x != headBool vr] sx [] := by
                cases hcb : clockedPRunW desc x with
                | true =>
                    have hbr := evalTo_congr_out (v' := [!headBool vr])
                      (evalTo_unary (op := .notBit)
                        (evalTo_unary (op := .tailW) (evalTo_var emptyOracle env7 1)))
                      (by simp only [env7, env6, List.getD_cons_succ, List.getD_cons_zero,
                            evalUnaryOp, List.tail_cons])
                    have hi := evalTo_ite_true
                      (f := .unary .notBit (.unary .notBit (.unary .tailW (.var 1))))
                      (evalTo_var emptyOracle env7 0) (by simp [env7, hcb]) hbr
                    exact ⟨_, evalTo_congr_out (v' := [true != headBool vr])
                      (evalTo_congr_qs (qs' := []) hi (by simp)) (by simp)⟩
                | false =>
                    have hbr := evalTo_congr_out (v' := [headBool vr])
                      (evalTo_unary (op := .notBit) (evalTo_unary (op := .notBit)
                        (evalTo_unary (op := .tailW) (evalTo_var emptyOracle env7 1))))
                      (by simp only [env7, env6, List.getD_cons_succ, List.getD_cons_zero,
                            evalUnaryOp, List.tail_cons, headBool_singleton, Bool.not_not])
                    have hi := evalTo_ite_false (t := .unary .notBit (.unary .tailW (.var 1)))
                      (evalTo_var emptyOracle env7 0) (by simp [env7, hcb]) hbr
                    exact ⟨_, evalTo_congr_out (v' := [false != headBool vr])
                      (evalTo_congr_qs (qs' := []) hi (by simp)) (by simp)⟩
              rcases hxor_ev with ⟨sx, hEtX⟩
              have hbr2 := evalTo_ite_true (f := .const [false])
                (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env6 0)) rfl
                (evalTo_letE hEtC hEtX)
              have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
                (evalTo_ite_true (f := .const [false]) hlen (by simp [mW] at hmx; simp [hmx])
                  (evalTo_letE hsim1' (evalTo_ite_false (t := .const [false]) hnil1 rfl
                    (evalTo_letE hsim2' hbr2)))))))
              exact ⟨_, _, by
                simpa [pred, okCand, inp, cand, desc, mW, x, rest, budP, degL, capL,
                  hmx, hbp, hcl, hevL, List.append_nil] using hfull.2 _ (le_refl _)⟩
        · have hsim2' := evalTo_congr_out (v' := []) hsim2 (by simp [degL, capL, hcl])
          have hbr2 := evalTo_ite_false
            (t := .letE (.ite (.unary .headBit (.var 1))
                (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))) (.const [false]))
              (.ite (.var 0)
                (.unary .notBit (.unary .tailW (.var 1)))
                (.unary .notBit (.unary .notBit (.unary .tailW (.var 1))))))
            (evalTo_unary (op := .headBit) (evalTo_var emptyOracle ([] :: env5) 0)) rfl
            (evalTo_const emptyOracle ([] :: env5) [false])
          have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
            (evalTo_ite_true (f := .const [false]) hlen (by simp [mW] at hmx; simp [hmx])
              (evalTo_letE hsim1' (evalTo_ite_false (t := .const [false]) hnil1 rfl
                (evalTo_letE hsim2' hbr2)))))))
          exact ⟨_, _, by
            simpa [pred, okCand, inp, cand, desc, mW, x, rest, budP, degL, capL,
              hmx, hbp, hcl, List.append_nil] using hfull.2 _ (le_refl _)⟩
      · have hsim1' := evalTo_congr_out (v' := []) hsim1 (by simp [desc, budP, hbp])
        have hite_nil := evalTo_ite_true
          (f := .letE (.simClocked (.const (encodeProgW pL))
              (.unary .fstW (.unary .sndW (.var 1))) (.var 2)
              (.unary .sndW (.unary .sndW (.var 1))))
            (.ite (.unary .headBit (.var 0))
              (.letE (.ite (.unary .headBit (.var 1))
                  (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))) (.const [false]))
                (.ite (.var 0)
                  (.unary .notBit (.unary .tailW (.var 1)))
                  (.unary .notBit (.unary .notBit (.unary .tailW (.var 1))))))
              (.const [false])))
          (evalTo_unary (op := .isNil) (evalTo_var emptyOracle ([] :: env4) 0)) rfl
          (evalTo_const emptyOracle ([] :: env4) [false])
        have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
          (evalTo_ite_true (f := .const [false]) hlen (by simp [mW] at hmx; simp [hmx])
            (evalTo_letE hsim1' hite_nil)))))
        exact ⟨_, _, by
          simpa [pred, okCand, inp, cand, desc, mW, x, rest, budP, degL, capL,
            hmx, hbp, List.append_nil] using hfull.2 _ (le_refl _)⟩
    · have hite_len := evalTo_ite_false
        (t := .letE (.simClocked (.unary .fstW (.unary .fstW (.var 3)))
            (.unary .sndW (.unary .fstW (.var 3))) (.var 1) (.unary .fstW (.var 0)))
          (.ite (.unary .isNil (.var 0)) (.const [false])
            (.letE (.simClocked (.const (encodeProgW pL))
                (.unary .fstW (.unary .sndW (.var 1))) (.var 2)
                (.unary .sndW (.unary .sndW (.var 1))))
              (.ite (.unary .headBit (.var 0))
                (.letE (.ite (.unary .headBit (.var 1))
                    (.unary .notBit (.unary .notBit (.unary .tailW (.var 1)))) (.const [false]))
                  (.ite (.var 0)
                    (.unary .notBit (.unary .tailW (.var 1)))
                    (.unary .notBit (.unary .notBit (.unary .tailW (.var 1))))))
                (.const [false])))))
        hlen (by dsimp only [mW] at hmx; simp [hmx]) (evalTo_const emptyOracle env4 [false])
      have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4 hite_len)))
      exact ⟨_, _, by
        simpa [pred, okCand, inp, cand, desc, mW, x, rest, budP, degL, capL,
          hmx, List.append_nil] using hfull.2 _ (le_refl _)⟩
  -- Inhabitation for every `inp`:
  have hinh : ∀ inp : Word, ∃ k : Nat, okCand inp (ofDyadicIdx k) = true := by
    intro inp
    rcases not_inP_inf_errors hNotP (fstWord inp) (sndWord inp).length with ⟨x, hmx, hne⟩
    rcases hpL x with ⟨flL, sL, hevL⟩
    have hfl_le : flL ≤ clockP flL x.length := by simp [clockP]
    have hevL' := evalWord_mono hfl_le hevL
    let cand := pairWord x (pairWord (tallyWord (clockP (sndWord (fstWord inp)).length x.length))
      (pairWord (tallyWord flL) (tallyWord (clockP flL x.length))))
    refine ⟨dyadicIdx cand, ?_⟩
    rw [ofDyadicIdx_dyadicIdx]
    simp only [okCand, cand, fstWord_pairWord, sndWord_pairWord, tallyWord_length,
      hmx, le_refl, decide_true, Bool.true_and, hevL', headBool_singleton]
    exact bne_iff_ne.mpr hne
  let g : Word → Word := fun inp => fstWord (ofDyadicIdx (Nat.find (hinh inp)))
  have hTotPred : TotalProg pred := ⟨hofPred, fun u =>
    let ⟨fl, s, h⟩ := hpred_eval u; ⟨fl, _, s, h⟩⟩
  have hTotExt : TotalProg ext := ⟨hofExt, fun u => by
    have hEt := evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle [u] 0))
    exact ⟨_, _, _, hEt.2 _ (le_refl _)⟩⟩
  refine ⟨g, ⟨pred, ext, hTotPred, hTotExt, fun inp => ?_⟩, fun i m => ?_⟩
  · set k := Nat.find (hinh inp)
    refine ⟨k, ?_, ?_, ?_⟩
    · rcases hpred_eval (pairWord inp (ofDyadicIdx k)) with ⟨fl, s, hev⟩
      simp only [fstWord_pairWord, sndWord_pairWord] at hev
      exact ⟨fl, _, s, hev, by simp [k, Nat.find_spec (hinh inp)]⟩
    · intro j hj f0 v0 s0 hev0
      rcases hpred_eval (pairWord inp (ofDyadicIdx j)) with ⟨fl, s, hev⟩
      simp only [fstWord_pairWord, sndWord_pairWord] at hev
      rcases evalWord_det hev0 hev with ⟨rfl, _, _⟩
      have hmin := Nat.find_min (hinh inp) hj
      cases hok : okCand inp (ofDyadicIdx j) with
      | false => rfl
      | true => exact absurd hok hmin
    · have hEt := evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW)
        (evalTo_var emptyOracle [pairWord inp (ofDyadicIdx k)] 0))
      exact ⟨_, _, by
        simpa [ext, g, k, List.getD_cons_zero, evalUnaryOp, fstWord_pairWord, sndWord_pairWord] using
          hEt.2 _ (le_refl _)⟩
  · have hspec_ok : ∀ (w0 : Word), okCand (pairWord (ofDyadicIdx i) (tallyWord m)) w0 = true →
        m ≤ (fstWord w0).length ∧ clockedPRun i (fstWord w0) ≠ L (fstWord w0) := by
      intro w0 hok
      simp only [okCand, fstWord_pairWord, sndWord_pairWord, tallyWord_length,
        Bool.and_eq_true, decide_eq_true_eq] at hok
      refine ⟨hok.1.1.1, ?_⟩
      have hmatch := hok.2
      cases hev : evalWord emptyOracle pL [fstWord w0]
          (clockP (fstWord (sndWord (sndWord w0))).length (fstWord w0).length) with
      | none => rw [hev] at hmatch; cases hmatch
      | some rr =>
          rcases rr with ⟨vr, sr, qsr⟩
          rw [hev] at hmatch
          rcases hpL (fstWord w0) with ⟨flL, sL, hevL⟩
          rcases evalWord_det hev hevL with ⟨rfl, _, _⟩
          simpa [clockedPRun, headBool_singleton] using bne_iff_ne.mp hmatch
    exact hspec_ok _ (Nat.find_spec (hinh (pairWord (ofDyadicIdx i) (tallyWord m))))

/-- Any computable language `L ∉ InP` is recursively uniformly hard for `P`. -/
theorem computable_not_inP_implies_rec_uniformly_hard {L : Lang}
    (hComp : ComputableLang L) (hNotP : ¬ InP L) : IsRecUniformlyHard L :=
  isRecInfUniformlyHard_implies_rec (computable_not_inP_implies_rec_inf_uniformly_hard hComp hNotP)

/-! ## Section 3: Downey–Fortnow `NP` Equivalence & `CNF-SAT` Self-Reducibility (Flagship Theorem 2) -/

/-- If `NP` contains a recursively uniformly hard language for `P`, then `P ≠ NP`. -/
theorem df98_uniform_hard_in_np_implies_p_ne_np {L : Lang}
    (hNP : InNP L) (hUH : IsRecUniformlyHard L) : ∃ A : Lang, InNP A ∧ ¬ InP A :=
  ⟨L, hNP, isRecUniformlyHard_not_inP hUH⟩

/-- **Downey–Fortnow Signature `NP` Equivalence (1998/2003):**
`NP` contains a recursively uniformly hard language for `P` if and only if `P ≠ NP`. -/
theorem df98_np_has_uniformly_hard_iff_p_ne_np :
    (∃ L : Lang, InNP L ∧ IsRecUniformlyHard L) ↔ (∃ A : Lang, InNP A ∧ ¬ InP A) :=
  ⟨fun ⟨_, hNP, hUH⟩ => df98_uniform_hard_in_np_implies_p_ne_np hNP hUH,
    fun ⟨A, hNP, hNotP⟩ =>
      ⟨A, hNP, computable_not_inP_implies_rec_uniformly_hard (inNP_implies_computableLang hNP) hNotP⟩⟩

/-- Strengthened infinitely-many-lengths `NP` equivalence:
`NP` contains an `IsRecInfUniformlyHard` language if and only if `P ≠ NP`. -/
theorem df98_np_has_inf_uniformly_hard_iff_p_ne_np :
    (∃ L : Lang, InNP L ∧ IsRecInfUniformlyHard L) ↔ (∃ A : Lang, InNP A ∧ ¬ InP A) :=
  ⟨fun ⟨L, hNP, hUH⟩ => ⟨L, hNP, isRecUniformlyHard_not_inP (isRecInfUniformlyHard_implies_rec hUH)⟩,
    fun ⟨A, hNP, hNotP⟩ =>
      ⟨A, hNP,
        computable_not_inP_implies_rec_inf_uniformly_hard (inNP_implies_computableLang hNP) hNotP⟩⟩

/-- Concrete CNF formula representation over `numVars` Boolean variables, where each clause `c : Word`
stores interleaved `(pos₀, neg₀, pos₁, neg₁, ...)` polarity bits. -/
structure CNFFormula where
  -- Number of Boolean variables `x₀, ..., x_{numVars - 1}`.
  numVars : Nat
  -- List of clauses encoded as interleaved positive/negative polarity masks.
  clauses : List Word
  deriving DecidableEq, Repr

/-- Evaluates a single interleaved polarity-mask clause `c` under truth assignment `a`. -/
def evalClause : Word → Word → Bool
  | [], _ => false
  | b :: bs, pos :: neg :: rest => (if b then pos else neg) || evalClause bs rest
  | _, _ => false

/-- Evaluates a CNF formula `φ` under truth assignment `a`. -/
def evalCNF (φ : CNFFormula) (a : Word) : Bool :=
  φ.clauses.all (evalClause a)

/-- Decides satisfiability of a CNF formula `φ` over all `2^{φ.numVars}` assignments. -/
def satCNF (φ : CNFFormula) : Bool :=
  (wordsOfLen φ.numVars).any (evalCNF φ)

/-- Semantic characterization of `satCNF`. -/
theorem satCNF_iff (φ : CNFFormula) :
    satCNF φ = true ↔ ∃ a : Word, a.length = φ.numVars ∧ evalCNF φ a = true := by
  unfold satCNF
  simp only [List.any_eq_true, mem_wordsOfLen]

/-- Restricts a single interleaved clause by fixing variable `x₀ := b`; returns `none` if the clause
is immediately satisfied, or `some c'` with the remaining clause over variables `x₁, ...`. -/
def restrictClause (b : Bool) : Word → Option Word
  | pos :: neg :: rest => if (if b then pos else neg) then none else some rest
  | _ => some []

/-- Downward self-reduction step fixing variable `x₀ := b` in a CNF formula `φ`. -/
def restrictCNF (b : Bool) (φ : CNFFormula) : CNFFormula :=
  ⟨φ.numVars - 1, φ.clauses.filterMap (restrictClause b)⟩

/-- Exact clause evaluation law under variable restriction. -/
theorem evalClause_cons (b : Bool) (bs c : Word) :
    evalClause (b :: bs) c =
      match restrictClause b c with
      | none => true
      | some c' => evalClause bs c' := by
  cases c with
  | nil => cases bs <;> simp [evalClause, restrictClause]
  | cons pos tl =>
      cases tl with
      | nil => cases bs <;> simp [evalClause, restrictClause]
      | cons neg rest =>
          cases b <;> cases pos <;> cases neg <;> simp [evalClause, restrictClause]

/-- Exact CNF evaluation law under variable restriction. -/
theorem evalCNF_cons (φ : CNFFormula) (b : Bool) (bs : Word) :
    evalCNF φ (b :: bs) = evalCNF (restrictCNF b φ) bs := by
  unfold evalCNF restrictCNF
  induction φ.clauses with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.all_cons, List.filterMap_cons, evalClause_cons]
      cases restrictClause b c with
      | none => simpa using ih
      | some c' => simp [ih]

/-- Base-case satisfiability law when `φ.numVars = 0`. -/
theorem satCNF_zero (φ : CNFFormula) (h0 : φ.numVars = 0) :
    satCNF φ = φ.clauses.isEmpty := by
  rcases φ with ⟨nv, cs⟩
  dsimp only at h0; subst h0
  cases cs with
  | nil => simp [satCNF, wordsOfLen, evalCNF]
  | cons c cs' => simp [satCNF, wordsOfLen, evalCNF, evalClause]

/-- Downward self-reducibility law for `satCNF` when `0 < φ.numVars`. -/
theorem satCNF_succ (φ : CNFFormula) (hpos : 0 < φ.numVars) :
    satCNF φ = (satCNF (restrictCNF false φ) || satCNF (restrictCNF true φ)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, satCNF_iff, restrictCNF]
  constructor
  · rintro ⟨a, hal, hev⟩
    cases a with
    | nil => simp at hal; omega
    | cons b bs =>
        have hbl : bs.length = φ.numVars - 1 := by simp at hal; omega
        have hev' : evalCNF (restrictCNF b φ) bs = true := by rw [← evalCNF_cons]; exact hev
        cases b
        · exact Or.inl ⟨bs, hbl, hev'⟩
        · exact Or.inr ⟨bs, hbl, hev'⟩
  · rintro (⟨bs, hbl, hev⟩ | ⟨bs, hbl, hev⟩)
    · refine ⟨false :: bs, by simp [hbl]; omega, ?_⟩
      rw [evalCNF_cons]; exact hev
    · refine ⟨true :: bs, by simp [hbl]; omega, ?_⟩
      rw [evalCNF_cons]; exact hev

/-- Encodes a list of clauses as a tagged `pairWord` chain. -/
def encodeClauses : List Word → Word
  | [] => []
  | c :: cs => true :: pairWord c (encodeClauses cs)

/-- Fuel-bounded total clause-list parser inverting `encodeClauses`. -/
def parseClausesAux : Nat → Word → List Word
  | 0, _ => []
  | f + 1, true :: rest => fstWord rest :: parseClausesAux f (sndWord rest)
  | _ + 1, _ => []

/-- Total clause-list parser inverting `encodeClauses`. -/
def parseClauses (w : Word) : List Word :=
  parseClausesAux w.length w

/-- Length upper bound on parsed clause lists. -/
theorem parseClausesAux_length_le (f : Nat) (w : Word) :
    (parseClausesAux f w).length ≤ f := by
  induction f generalizing w with
  | zero => simp [parseClausesAux]
  | succ f ih =>
      cases w with
      | nil => simp [parseClausesAux]
      | cons b rest =>
          cases b with
          | false => simp [parseClausesAux]
          | true =>
              simp only [parseClausesAux, List.length_cons]
              have := ih (sndWord rest); omega

/-- Exact recovery lemma for `parseClausesAux` on `encodeClauses`. -/
theorem parseClausesAux_encodeClauses (cs : List Word) (f : Nat)
    (hf : (encodeClauses cs).length ≤ f) : parseClausesAux f (encodeClauses cs) = cs := by
  induction cs generalizing f with
  | nil => cases f <;> simp [encodeClauses, parseClausesAux]
  | cons c cs ih =>
      cases f with
      | zero => simp [encodeClauses] at hf
      | succ f =>
          simp only [encodeClauses, parseClausesAux, fstWord_pairWord, sndWord_pairWord]
          congr 1
          apply ih
          simp only [encodeClauses, List.length_cons, pairWord_length] at hf; omega

/-- Round-trip clause decoding law: `parseClauses (encodeClauses cs) = cs`. -/
@[simp] theorem parseClauses_encodeClauses (cs : List Word) :
    parseClauses (encodeClauses cs) = cs :=
  parseClausesAux_encodeClauses cs _ (le_refl _)

/-- Encodes a `CNFFormula` as a canonical binary word `pairWord (tallyWord numVars) (encodeClauses cs)`. -/
def encodeCNF (φ : CNFFormula) : Word :=
  pairWord (tallyWord φ.numVars) (encodeClauses φ.clauses)

/-- Total word-to-`CNFFormula` decoder inverting `encodeCNF`. -/
def decodeCNF (x : Word) : CNFFormula :=
  ⟨(fstWord x).length, parseClauses (sndWord x)⟩

/-- Round-trip formula decoding law: `decodeCNF (encodeCNF φ) = φ`. -/
@[simp] theorem decodeCNF_encodeCNF (φ : CNFFormula) : decodeCNF (encodeCNF φ) = φ := by
  rcases φ with ⟨nv, cs⟩
  simp [decodeCNF, encodeCNF]

/-- The concrete binary language `SAT` over `CNFFormula` encodings. -/
def satCNFLang (x : Word) : Bool :=
  satCNF (decodeCNF x)

/-- Clause-evaluation `WordProg` computing `[evalClause a c]` from expressions `aE`, `cE`. -/
def evalClauseProg (aE cE : WordProg) : WordProg :=
  .unary .headBit (.unary .fstW
    (.loopBits aE (.binary .pairW (.const [false]) cE)
      (.ite (.unary .headBit (.unary .fstW (.var 1)))
        (.binary .pairW (.const [true]) (.const []))
        (.letE (.unary .sndW (.var 1))
          (.ite (.unary .isNil (.var 0))
            (.binary .pairW (.const [false]) (.const []))
            (.ite (.unary .isNil (.unary .tailW (.var 0)))
              (.binary .pairW (.const [false]) (.const []))
              (.binary .pairW
                (.ite (.var 1) (.unary .headBit (.var 0))
                  (.unary .headBit (.unary .tailW (.var 0))))
                (.unary .tailW (.unary .tailW (.var 0))))))))))

/-- `evalClauseProg` is oracle-free whenever both subexpressions are. -/
theorem evalClauseProg_oracleFree {aE cE : WordProg}
    (ha : OracleFree aE) (hc : OracleFree cE) : OracleFree (evalClauseProg aE cE) := by
  unfold OracleFree at ha hc ⊢
  simp [evalClauseProg, isOracleFree, ha, hc]

/-- Loop invariant for `evalClauseProg`. -/
private theorem evalLoopTo_evalClause (env : List Word) (a c : Word) (hit : Bool) :
    ∃ s ≤ 40 * (a.length + 1) * (c.length + 4),
      ∃ remF : Word, remF.length ≤ c.length ∧
        EvalLoopTo emptyOracle
          (.ite (.unary .headBit (.unary .fstW (.var 1)))
            (.binary .pairW (.const [true]) (.const []))
            (.letE (.unary .sndW (.var 1))
              (.ite (.unary .isNil (.var 0))
                (.binary .pairW (.const [false]) (.const []))
                (.ite (.unary .isNil (.unary .tailW (.var 0)))
                  (.binary .pairW (.const [false]) (.const []))
                  (.binary .pairW
                    (.ite (.var 1) (.unary .headBit (.var 0))
                      (.unary .headBit (.unary .tailW (.var 0))))
                    (.unary .tailW (.unary .tailW (.var 0))))))))
          env a (pairWord [hit] c) (pairWord [hit || evalClause a c] remF) s [] := by
  induction a generalizing c hit with
  | nil =>
      exact ⟨0, Nat.zero_le _, c, le_refl _,
        by simpa [evalClause] using evalLoopTo_nil emptyOracle _ env _⟩
  | cons b bs ih =>
      set st := pairWord [hit] c
      have hcond := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
        (evalTo_var emptyOracle ([b] :: st :: env) 1))
      simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, fstWord_pairWord] at hcond
      cases hit with
      | true =>
          have hstep := evalTo_ite_true
            (f := .letE (.unary .sndW (.var 1))
              (.ite (.unary .isNil (.var 0))
                (.binary .pairW (.const [false]) (.const []))
                (.ite (.unary .isNil (.unary .tailW (.var 0)))
                  (.binary .pairW (.const [false]) (.const []))
                  (.binary .pairW
                    (.ite (.var 1) (.unary .headBit (.var 0))
                      (.unary .headBit (.unary .tailW (.var 0))))
                    (.unary .tailW (.unary .tailW (.var 0)))))))
            hcond rfl
            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle ([b] :: st :: env) [true])
              (evalTo_const emptyOracle ([b] :: st :: env) []))
          rcases ih [] true with ⟨s2, hs2, remF, hrl, hL2⟩
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, remF, le_trans hrl (Nat.zero_le _),
            by simpa [evalBinOp, List.append_nil] using hLcomb⟩
          simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
            List.length_nil] at hs2 ⊢
          nlinarith
      | false =>
          have hsnd := evalTo_unary (op := .sndW) (evalTo_var emptyOracle ([b] :: st :: env) 1)
          simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, sndWord_pairWord] at hsnd
          set env1 : List Word := c :: [b] :: st :: env
          have hcl_nil : evalClause bs [] = false := by cases bs <;> rfl
          cases c with
          | nil =>
              have hbr := evalTo_ite_true
                (f := .ite (.unary .isNil (.unary .tailW (.var 0)))
                  (.binary .pairW (.const [false]) (.const []))
                  (.binary .pairW
                    (.ite (.var 1) (.unary .headBit (.var 0))
                      (.unary .headBit (.unary .tailW (.var 0))))
                    (.unary .tailW (.unary .tailW (.var 0)))))
                (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env1 0)) rfl
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env1 [false])
                  (evalTo_const emptyOracle env1 []))
              have hstep := evalTo_ite_false
                (t := .binary .pairW (.const [true]) (.const [])) hcond rfl (evalTo_letE hsnd hbr)
              rcases ih [] false with ⟨s2, hs2, remF, hrl, hL2⟩
              have hLcomb := evalLoopTo_cons hstep hL2
              refine ⟨_, ?_, remF, hrl,
                by simpa [evalClause, hcl_nil, evalBinOp, st, List.append_nil] using hLcomb⟩
              simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                List.length_nil] at hs2 ⊢
              nlinarith
          | cons pos tl =>
              cases tl with
              | nil =>
                  have hbr2 := evalTo_ite_true
                    (f := .binary .pairW
                      (.ite (.var 1) (.unary .headBit (.var 0))
                        (.unary .headBit (.unary .tailW (.var 0))))
                      (.unary .tailW (.unary .tailW (.var 0))))
                    (evalTo_unary (op := .isNil) (evalTo_unary (op := .tailW)
                      (evalTo_var emptyOracle env1 0))) rfl
                    (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env1 [false])
                      (evalTo_const emptyOracle env1 []))
                  have hbr1 := evalTo_ite_false
                    (t := .binary .pairW (.const [false]) (.const []))
                    (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env1 0)) rfl hbr2
                  have hstep := evalTo_ite_false
                    (t := .binary .pairW (.const [true]) (.const [])) hcond rfl
                    (evalTo_letE hsnd hbr1)
                  rcases ih [] false with ⟨s2, hs2, remF, hrl, hL2⟩
                  have hLcomb := evalLoopTo_cons hstep hL2
                  refine ⟨_, ?_, remF, le_trans hrl (Nat.zero_le _),
                    by simpa [evalClause, hcl_nil, evalBinOp, st, List.append_nil] using hLcomb⟩
                  simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                    List.length_nil] at hs2 ⊢
                  nlinarith
              | cons neg rest =>
                  have hlit : ∃ sl ≤ 8, EvalTo emptyOracle
                      (.ite (.var 1) (.unary .headBit (.var 0))
                        (.unary .headBit (.unary .tailW (.var 0))))
                      env1 [if b then pos else neg] sl [] := by
                    cases b with
                    | true =>
                        have h := evalTo_ite_true (f := .unary .headBit (.unary .tailW (.var 0)))
                          (evalTo_var emptyOracle env1 1) rfl
                          (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env1 0))
                        exact ⟨_, by simp [unaryOpCost],
                          evalTo_congr_out (v' := [pos]) (evalTo_congr_qs (qs' := []) h (by simp))
                            (by simp [env1, evalUnaryOp])⟩
                    | false =>
                        have h := evalTo_ite_false (t := .unary .headBit (.var 0))
                          (evalTo_var emptyOracle env1 1) rfl
                          (evalTo_unary (op := .headBit) (evalTo_unary (op := .tailW)
                            (evalTo_var emptyOracle env1 0)))
                        exact ⟨_, by simp [unaryOpCost],
                          evalTo_congr_out (v' := [neg]) (evalTo_congr_qs (qs' := []) h (by simp))
                            (by simp [env1, evalUnaryOp])⟩
                  rcases hlit with ⟨sl, hsl, hEtLit⟩
                  have hrest := evalTo_unary (op := .tailW) (evalTo_unary (op := .tailW)
                    (evalTo_var emptyOracle env1 0))
                  simp only [env1, List.getD_cons_zero, evalUnaryOp, List.tail_cons] at hrest
                  have hpair := evalTo_binary (op := .pairW) hEtLit hrest
                  have hbr2 := evalTo_ite_false
                    (t := .binary .pairW (.const [false]) (.const []))
                    (evalTo_unary (op := .isNil) (evalTo_unary (op := .tailW)
                      (evalTo_var emptyOracle env1 0))) rfl hpair
                  have hbr1 := evalTo_ite_false
                    (t := .binary .pairW (.const [false]) (.const []))
                    (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env1 0)) rfl hbr2
                  have hstep := evalTo_ite_false
                    (t := .binary .pairW (.const [true]) (.const [])) hcond rfl
                    (evalTo_letE hsnd hbr1)
                  rcases ih rest (if b then pos else neg) with ⟨s2, hs2, remF, hrl, hL2⟩
                  have hLcomb := evalLoopTo_cons hstep hL2
                  refine ⟨_, ?_, remF, by simp at hrl ⊢; omega,
                    by simpa [evalClause, evalBinOp, List.append_nil] using hLcomb⟩
                  simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                    List.length_nil] at hs2 ⊢
                  nlinarith

/-- Compositional evaluation theorem for `evalClauseProg`. -/
theorem evalTo_evalClause {aE cE : WordProg} {env : List Word} {a c : Word} {sa sc : Nat}
    (ha : EvalTo emptyOracle aE env a sa []) (hc : EvalTo emptyOracle cE env c sc []) :
    ∃ s ≤ sa + sc + 44 * (a.length + 1) * (c.length + 4) + 20,
      EvalTo emptyOracle (evalClauseProg aE cE) env [evalClause a c] s [] := by
  have hinit := evalTo_binary (op := .pairW) (evalTo_const emptyOracle env [false]) hc
  rcases evalLoopTo_evalClause env a c false with ⟨sl, hsl, remF, hrl, hL⟩
  have hloop := evalTo_loopBits ha hinit hL
  have hfin := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW) hloop)
  have hfin' := evalTo_congr_out (v' := [evalClause a c])
    (evalTo_congr_qs (qs' := []) hfin (by simp))
    (by simp [evalUnaryOp])
  refine ⟨_, ?_, hfin'⟩
  simp only [unaryOpCost, binOpCost, pairWord_length, List.length_singleton]
  nlinarith

/-- `satCNFLang` belongs to `NP` (`InNP satCNFLang`). -/
theorem inNP_satCNFLang : InNP satCNFLang := by
  let stepAll : WordProg :=
    .ite (.unary .headBit (.unary .fstW (.var 1)))
      (.letE (.unary .sndW (.var 1))
        (.ite (.unary .headBit (.var 0))
          (.letE (.unary .tailW (.var 0))
            (.ite (evalClauseProg (.var 4) (.unary .fstW (.var 0)))
              (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))
              (.binary .pairW (.const [false]) (.const []))))
          (.binary .pairW (.const [true]) (.const []))))
      (.binary .pairW (.const [false]) (.const []))
  let verProg : WordProg :=
    .letE (.unary .fstW (.var 0))
      (.letE (.unary .sndW (.var 1))
        (.ite (lenLeProg (.var 0) (.unary .fstW (.var 1)))
          (.ite (lenLeProg (.unary .fstW (.var 1)) (.var 0))
            (.unary .headBit (.unary .fstW
              (.loopBits (.unary .sndW (.var 1))
                (.binary .pairW (.const [true]) (.unary .sndW (.var 1))) stepAll)))
            (.const [false]))
          (.const [false])))
  have hofVer : OracleFree verProg := by
    have h1 := lenLeProg_oracleFree (aE := .var 0) (bE := .unary .fstW (.var 1)) rfl rfl
    have h2 := lenLeProg_oracleFree (aE := .unary .fstW (.var 1)) (bE := .var 0) rfl rfl
    have h3 := evalClauseProg_oracleFree (aE := .var 4) (cE := .unary .fstW (.var 0)) rfl rfl
    unfold OracleFree at h1 h2 h3 ⊢
    simp [verProg, stepAll, isOracleFree, h1, h2, h3]
  have hloop_all : ∀ (x a : Word) (ws : List Bool) (rem : Word) (ok : Bool),
      ∃ s ≤ 64 * (ws.length + 1) * (a.length + 1) * (rem.length + 6),
        ∃ remF : Word, remF.length ≤ rem.length ∧
          EvalLoopTo emptyOracle stepAll [a, x, pairWord x a] ws (pairWord [ok] rem)
            (pairWord [ok && (parseClausesAux ws.length rem).all (evalClause a)] remF) s [] := by
    intro x a ws
    induction ws with
    | nil =>
        intro rem ok
        exact ⟨0, Nat.zero_le _, rem, le_refl _,
          by simpa [parseClausesAux] using evalLoopTo_nil emptyOracle stepAll _ _⟩
    | cons b bs ih =>
        intro rem ok
        set st := pairWord [ok] rem
        set env0 : List Word := [b] :: st :: [a, x, pairWord x a]
        have hcond := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
          (evalTo_var emptyOracle env0 1))
        simp only [env0, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st,
          fstWord_pairWord] at hcond
        cases ok with
        | false =>
            have hstep := evalTo_ite_false
              (t := .letE (.unary .sndW (.var 1))
                (.ite (.unary .headBit (.var 0))
                  (.letE (.unary .tailW (.var 0))
                    (.ite (evalClauseProg (.var 4) (.unary .fstW (.var 0)))
                      (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))
                      (.binary .pairW (.const [false]) (.const []))))
                  (.binary .pairW (.const [true]) (.const []))))
              hcond rfl
              (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env0 [false])
                (evalTo_const emptyOracle env0 []))
            rcases ih [] false with ⟨s2, hs2, remF, hrl, hL2⟩
            have hLcomb := evalLoopTo_cons hstep hL2
            refine ⟨_, ?_, remF, le_trans hrl (Nat.zero_le _),
              by simpa [stepAll, evalBinOp, List.append_nil] using hLcomb⟩
            simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
              List.length_nil] at hs2 ⊢
            nlinarith
        | true =>
            have hsnd := evalTo_unary (op := .sndW) (evalTo_var emptyOracle env0 1)
            simp only [env0, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st,
              sndWord_pairWord] at hsnd
            set env1 : List Word := rem :: env0
            cases rem with
            | nil =>
                have hbr := evalTo_ite_false
                  (t := .letE (.unary .tailW (.var 0))
                    (.ite (evalClauseProg (.var 4) (.unary .fstW (.var 0)))
                      (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))
                      (.binary .pairW (.const [false]) (.const []))))
                  (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env1 0)) rfl
                  (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env1 [true])
                    (evalTo_const emptyOracle env1 []))
                have hstep := evalTo_ite_true
                  (f := .binary .pairW (.const [false]) (.const [])) hcond rfl
                  (evalTo_letE hsnd hbr)
                rcases ih [] true with ⟨s2, hs2, remF, hrl, hL2⟩
                have hnil : parseClausesAux bs.length [] = [] := by cases bs <;> rfl
                have hLcomb := evalLoopTo_cons hstep hL2
                refine ⟨_, ?_, remF, hrl,
                  by simpa [stepAll, parseClausesAux, hnil, evalBinOp, List.append_nil] using hLcomb⟩
                simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                  List.length_nil] at hs2 ⊢
                nlinarith
            | cons rb rest =>
                cases rb with
                | false =>
                    have hbr := evalTo_ite_false
                      (t := .letE (.unary .tailW (.var 0))
                        (.ite (evalClauseProg (.var 4) (.unary .fstW (.var 0)))
                          (.binary .pairW (.const [true]) (.unary .sndW (.var 0)))
                          (.binary .pairW (.const [false]) (.const []))))
                      (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env1 0)) rfl
                      (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env1 [true])
                        (evalTo_const emptyOracle env1 []))
                    have hstep := evalTo_ite_true
                      (f := .binary .pairW (.const [false]) (.const [])) hcond rfl
                      (evalTo_letE hsnd hbr)
                    rcases ih [] true with ⟨s2, hs2, remF, hrl, hL2⟩
                    have hnil : parseClausesAux bs.length [] = [] := by cases bs <;> rfl
                    have hLcomb := evalLoopTo_cons hstep hL2
                    refine ⟨_, ?_, remF, le_trans hrl (Nat.zero_le _),
                      by simpa [stepAll, parseClausesAux, hnil, evalBinOp, List.append_nil] using hLcomb⟩
                    simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                      List.length_nil] at hs2 ⊢
                    nlinarith
                | true =>
                    have htl := evalTo_unary (op := .tailW) (evalTo_var emptyOracle env1 0)
                    simp only [env1, List.getD_cons_zero, evalUnaryOp, List.tail_cons] at htl
                    set env2 : List Word := rest :: env1
                    have hc_len : (fstWord rest).length ≤ rest.length := fstWord_length_le rest
                    have hr_len : (sndWord rest).length ≤ rest.length := sndWord_length_le rest
                    have hvarA := evalTo_var emptyOracle env2 4
                    have hvarC := evalTo_unary (op := .fstW) (evalTo_var emptyOracle env2 0)
                    simp only [env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero,
                      evalUnaryOp] at hvarA hvarC
                    rcases evalTo_evalClause hvarA hvarC with ⟨scl, hscl, hEtCl⟩
                    simp only [unaryOpCost] at hscl
                    have hclm : (a.length + 1) * ((fstWord rest).length + 4) ≤
                        (a.length + 1) * (rest.length + 4) := Nat.mul_le_mul_left _ (by omega)
                    cases hcl : evalClause a (fstWord rest) with
                    | true =>
                        have hnext := evalTo_binary (op := .pairW)
                          (evalTo_const emptyOracle env2 [true])
                          (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 0))
                        have hiteC := evalTo_ite_true
                          (f := .binary .pairW (.const [false]) (.const [])) hEtCl
                          (by rw [headBool_singleton]; exact hcl) hnext
                        have hbr := evalTo_ite_true
                          (f := .binary .pairW (.const [true]) (.const []))
                          (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env1 0)) rfl
                          (evalTo_letE htl hiteC)
                        have hstep := evalTo_ite_true
                          (f := .binary .pairW (.const [false]) (.const [])) hcond rfl
                          (evalTo_letE hsnd hbr)
                        rcases ih (sndWord rest) true with ⟨s2, hs2, remF, hrl, hL2⟩
                        have hLcomb := evalLoopTo_cons hstep hL2
                        have hs2m : (bs.length + 1) * (a.length + 1) * ((sndWord rest).length + 6) ≤
                            (bs.length + 1) * (a.length + 1) * (rest.length + 6) :=
                          Nat.mul_le_mul_left _ (by omega)
                        refine ⟨_, ?_, remF, by simp only [List.length_cons]; omega,
                          by simpa [stepAll, parseClausesAux, hcl, env2, evalUnaryOp, evalBinOp,
                            List.append_nil] using hLcomb⟩
                        simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                          List.length_nil] at hscl hs2 ⊢
                        have hscl' : scl ≤ 1 + (1 + rest.length + 1) +
                            44 * (a.length + 1) * (rest.length + 4) + 20 := by linarith
                        have hs2' : s2 ≤ 64 * (bs.length + 1) * (a.length + 1) * (rest.length + 6) := by
                          linarith
                        nlinarith
                    | false =>
                        have hiteC := evalTo_ite_false
                          (t := .binary .pairW (.const [true]) (.unary .sndW (.var 0))) hEtCl
                          (by rw [headBool_singleton]; exact hcl)
                          (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env2 [false])
                            (evalTo_const emptyOracle env2 []))
                        have hbr := evalTo_ite_true
                          (f := .binary .pairW (.const [true]) (.const []))
                          (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env1 0)) rfl
                          (evalTo_letE htl hiteC)
                        have hstep := evalTo_ite_true
                          (f := .binary .pairW (.const [false]) (.const [])) hcond rfl
                          (evalTo_letE hsnd hbr)
                        rcases ih [] false with ⟨s2, hs2, remF, hrl, hL2⟩
                        have hLcomb := evalLoopTo_cons hstep hL2
                        have hs2m : (bs.length + 1) * (a.length + 1) * (0 + 6) ≤
                            (bs.length + 1) * (a.length + 1) * (rest.length + 6) :=
                          Nat.mul_le_mul_left _ (by omega)
                        refine ⟨_, ?_, remF, le_trans hrl (Nat.zero_le _),
                          by simpa [stepAll, parseClausesAux, hcl, evalBinOp,
                            List.append_nil] using hLcomb⟩
                        simp only [unaryOpCost, binOpCost, pairWord_length, List.length_cons,
                          List.length_nil] at hscl hs2 ⊢
                        have hscl' : scl ≤ 1 + (1 + rest.length + 1) +
                            44 * (a.length + 1) * (rest.length + 4) + 20 := by linarith
                        have hs2' : s2 ≤ 64 * (bs.length + 1) * (a.length + 1) * (rest.length + 6) := by
                          linarith
                        nlinarith
  have hver_eval : ∀ x a : Word,
      let outB : Bool := decide (a.length = (decodeCNF x).numVars) && evalCNF (decodeCNF x) a
      ∃ s ≤ ({ coeff := 512, deg := 3 } : PolyBound).eval (pairWord x a).length,
        evalWord emptyOracle verProg [pairWord x a]
          (({ coeff := 512, deg := 3 } : PolyBound).eval (pairWord x a).length) =
          some ([outB], s, []) := by
    intro x a
    have hx_le : x.length ≤ (pairWord x a).length := by simp [pairWord_length]; omega
    have ha_le : a.length ≤ (pairWord x a).length := by simp [pairWord_length]; omega
    have hn_le : (fstWord x).length ≤ x.length := fstWord_length_le x
    have hc_le : (sndWord x).length ≤ x.length := sndWord_length_le x
    have h1 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [pairWord x a] 0)
    have h2 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [x, pairWord x a] 1)
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp, fstWord_pairWord,
      sndWord_pairWord] at h1 h2
    set envA : List Word := [a, x, pairWord x a]
    have hl1 := evalTo_lenLe (evalTo_var emptyOracle envA 0)
      (evalTo_unary (op := .fstW) (evalTo_var emptyOracle envA 1))
    have hl2 := evalTo_lenLe (evalTo_unary (op := .fstW) (evalTo_var emptyOracle envA 1))
      (evalTo_var emptyOracle envA 0)
    simp only [envA, List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp] at hl1 hl2
    have hBcube : ∀ m : Nat, 64 * (m + 1) * (m + 1) * (m + 6) + 128 * m + 128 ≤
        512 * (m + 1) ^ 3 := by
      intro m; have h1' : (m + 1) ^ 3 = (m + 1) * (m + 1) * (m + 1) := by ring
      rw [h1']; nlinarith
    by_cases hle1 : a.length ≤ (fstWord x).length
    · by_cases hle2 : (fstWord x).length ≤ a.length
      · have hlenEq : a.length = (decodeCNF x).numVars := by simp only [decodeCNF]; omega
        rcases hloop_all x a (sndWord x) (sndWord x) true with ⟨sl, hsl, remF, hrl, hL⟩
        have hinit := evalTo_binary (op := .pairW) (evalTo_const emptyOracle envA [true])
          (evalTo_unary (op := .sndW) (evalTo_var emptyOracle envA 1))
        have hloop := evalTo_loopBits
          (evalTo_unary (op := .sndW) (evalTo_var emptyOracle envA 1)) hinit hL
        have hfin := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW) hloop)
        have hite2 := evalTo_ite_true (f := .const [false]) hl2 (by simp [hle2]) hfin
        have hite1 := evalTo_ite_true (f := .const [false]) hl1 (by simp [hle1]) hite2
        have hfull := evalTo_letE h1 (evalTo_letE h2 hite1)
        exact evalTo_bound_elim
          (evalTo_congr_out
            (v' := [decide (a.length = (decodeCNF x).numVars) && evalCNF (decodeCNF x) a])
            (evalTo_congr_qs (qs' := []) hfull (by simp))
            (by simp [evalUnaryOp, evalCNF, decodeCNF, parseClauses, hlenEq]))
          (by
            have hb := hBcube (pairWord x a).length
            have hcub : (sndWord x).length + 1 ≤ (pairWord x a).length + 1 := by omega
            have hba : a.length + 1 ≤ (pairWord x a).length + 1 := by omega
            have hbm : 64 * ((sndWord x).length + 1) * (a.length + 1) * ((sndWord x).length + 6) ≤
                64 * ((pairWord x a).length + 1) * ((pairWord x a).length + 1) *
                  ((pairWord x a).length + 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 hcub) hba) (by omega)
            have hsl' := le_trans hsl hbm
            have hpf : (pairWord [true && (parseClausesAux (sndWord x).length (sndWord x)).all
                (evalClause a)] remF).length = 2 + remF.length + 1 := by simp [pairWord_length]
            simp only [PolyBound.eval, unaryOpCost, binOpCost, hpf, envA, List.getD_cons_succ,
              List.getD_cons_zero, evalUnaryOp, List.length_singleton]
            nlinarith)
      · have hlenNe : a.length ≠ (decodeCNF x).numVars := by simp only [decodeCNF]; omega
        have hite2 := evalTo_ite_false
          (t := .unary .headBit (.unary .fstW
            (.loopBits (.unary .sndW (.var 1))
              (.binary .pairW (.const [true]) (.unary .sndW (.var 1))) stepAll)))
          hl2 (by simp [hle2]) (evalTo_const emptyOracle envA [false])
        have hite1 := evalTo_ite_true (f := .const [false]) hl1 (by simp [hle1]) hite2
        have hfull := evalTo_letE h1 (evalTo_letE h2 hite1)
        exact evalTo_bound_elim
          (evalTo_congr_out
            (v' := [decide (a.length = (decodeCNF x).numVars) && evalCNF (decodeCNF x) a])
            (evalTo_congr_qs (qs' := []) hfull (by simp)) (by simp [hlenNe]))
          (by
            have hb := hBcube (pairWord x a).length
            simp only [PolyBound.eval, unaryOpCost, pairWord_length,
              List.length_singleton] at hb ⊢
            nlinarith)
    · have hlenNe : a.length ≠ (decodeCNF x).numVars := by simp only [decodeCNF]; omega
      have hite1 := evalTo_ite_false
        (t := .ite (lenLeProg (.unary .fstW (.var 1)) (.var 0))
          (.unary .headBit (.unary .fstW
            (.loopBits (.unary .sndW (.var 1))
              (.binary .pairW (.const [true]) (.unary .sndW (.var 1))) stepAll)))
          (.const [false]))
        hl1 (by simp [hle1]) (evalTo_const emptyOracle envA [false])
      have hfull := evalTo_letE h1 (evalTo_letE h2 hite1)
      exact evalTo_bound_elim
        (evalTo_congr_out
          (v' := [decide (a.length = (decodeCNF x).numVars) && evalCNF (decodeCNF x) a])
          (evalTo_congr_qs (qs' := []) hfull (by simp)) (by simp [hlenNe]))
        (by
          have hb := hBcube (pairWord x a).length
          simp only [PolyBound.eval, unaryOpCost, pairWord_length,
            List.length_singleton] at hb ⊢
          nlinarith)
  refine ⟨verProg, PolyBound.linear 1, ⟨512, 3⟩, hofVer, fun x a _ => ⟨_, hver_eval x a⟩, fun x => ?_⟩
  unfold satCNFLang; rw [satCNF_iff]
  constructor
  · rintro ⟨a, hal, hev⟩
    rcases hver_eval x a with ⟨s, hs, hevP⟩
    refine ⟨a, ?_, s, hs, by simpa [hal, hev] using hevP⟩
    have hn : (decodeCNF x).numVars ≤ x.length := fstWord_length_le x
    rw [hal]; simp [PolyBound.linear, PolyBound.eval]; omega
  · rintro ⟨a, _, s, _, hevP⟩
    rcases hver_eval x a with ⟨_, _, hev0⟩
    rcases evalWord_det hevP hev0 with ⟨heq, _, _⟩
    have htr : (decide (a.length = (decodeCNF x).numVars) && evalCNF (decodeCNF x) a) = true :=
      (List.cons.inj heq).1.symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htr
    exact ⟨a, htr.1, htr.2⟩

/-- Local downward self-reducibility consistency check for a candidate `SAT` decider `M` on `φ`. -/
def cnfLocalCheck (M : Word → Bool) (φ : CNFFormula) : Bool :=
  if φ.numVars = 0 then
    M (encodeCNF φ) == φ.clauses.isEmpty
  else
    M (encodeCNF φ) == (M (encodeCNF (restrictCNF false φ)) || M (encodeCNF (restrictCNF true φ)))

/-- **Self-Reducibility Consistency Characterization:**
A decider `M` passes `cnfLocalCheck` on all CNF formulas iff `M` agrees with `satCNF` everywhere. -/
theorem cnfLocalCheck_all_iff_correct (M : Word → Bool) :
    (∀ φ : CNFFormula, cnfLocalCheck M φ = true) ↔
      (∀ φ : CNFFormula, M (encodeCNF φ) = satCNF φ) := by
  constructor
  · intro hAll φ
    suffices h : ∀ n (ψ : CNFFormula), ψ.numVars = n → M (encodeCNF ψ) = satCNF ψ from
      h φ.numVars φ rfl
    intro n
    induction n with
    | zero =>
        intro ψ h0
        have hc := hAll ψ
        simp only [cnfLocalCheck, h0, ↓reduceIte, beq_iff_eq] at hc
        rw [hc, satCNF_zero ψ h0]
    | succ k ih =>
        intro ψ hk
        have hc := hAll ψ
        have hne : ψ.numVars ≠ 0 := by omega
        simp only [cnfLocalCheck, hne, ↓reduceIte, beq_iff_eq] at hc
        have h0 := ih (restrictCNF false ψ) (by simp [restrictCNF, hk])
        have h1 := ih (restrictCNF true ψ) (by simp [restrictCNF, hk])
        rw [hc, h0, h1, satCNF_succ ψ (by omega)]
  · intro hEq φ
    unfold cnfLocalCheck
    by_cases h0 : φ.numVars = 0
    · simp only [h0, ↓reduceIte, beq_iff_eq, hEq φ, satCNF_zero φ h0]
    · simp only [h0, ↓reduceIte, beq_iff_eq, hEq φ, hEq (restrictCNF false φ),
        hEq (restrictCNF true φ), satCNF_succ φ (by omega)]

/-- Any local self-reducibility defect `cnfLocalCheck M φ = false` immediately yields an explicit
counterexample among the 3-element triplet `{φ, φ|_{x₀=0}, φ|_{x₀=1}}`. -/
theorem cnfLocalCheck_false_yields_counterexample (M : Word → Bool) (φ : CNFFormula)
    (hDef : cnfLocalCheck M φ = false) :
    M (encodeCNF φ) ≠ satCNF φ ∨
      (0 < φ.numVars ∧
        (M (encodeCNF (restrictCNF false φ)) ≠ satCNF (restrictCNF false φ) ∨
          M (encodeCNF (restrictCNF true φ)) ≠ satCNF (restrictCNF true φ))) := by
  unfold cnfLocalCheck at hDef
  by_cases h0 : φ.numVars = 0
  · simp only [h0, ↓reduceIte, beq_eq_false_iff_ne] at hDef
    exact Or.inl (by rw [satCNF_zero φ h0]; exact hDef)
  · simp only [h0, ↓reduceIte, beq_eq_false_iff_ne] at hDef
    by_cases heq0 : M (encodeCNF (restrictCNF false φ)) = satCNF (restrictCNF false φ)
    · by_cases heq1 : M (encodeCNF (restrictCNF true φ)) = satCNF (restrictCNF true φ)
      · left; rw [satCNF_succ φ (by omega), ← heq0, ← heq1]; exact hDef
      · exact Or.inr ⟨by omega, Or.inr heq1⟩
    · exact Or.inr ⟨by omega, Or.inl heq0⟩

/-- Downward prefix-search assignment extractor driven by a candidate `SAT` decider `M`. -/
def prefixSearch (M : Word → Bool) : Nat → CNFFormula → Option Word
  | 0, φ => if φ.clauses.isEmpty then some [] else none
  | k + 1, φ =>
      if M (encodeCNF (restrictCNF false φ)) then
        (prefixSearch M k (restrictCNF false φ)).map (false :: ·)
      else
        (prefixSearch M k (restrictCNF true φ)).map (true :: ·)

/-- **Self-Reducibility Prefix-Search Dichotomy:**
Whenever `M (encodeCNF φ) = true`, running `prefixSearch M φ.numVars φ` either produces a verified
satisfying assignment of `φ` or else uncovers a subformula `ψ` (`ψ.numVars ≤ φ.numVars`) exhibiting
a concrete local consistency failure `cnfLocalCheck M ψ = false`. -/
theorem prefixSearch_dichotomy (M : Word → Bool) (φ : CNFFormula) (hM : M (encodeCNF φ) = true) :
    (∃ a : Word, prefixSearch M φ.numVars φ = some a ∧ a.length = φ.numVars ∧ evalCNF φ a = true) ∨
      (∃ ψ : CNFFormula, ψ.numVars ≤ φ.numVars ∧ cnfLocalCheck M ψ = false) := by
  suffices h : ∀ n (ψ : CNFFormula), ψ.numVars = n → M (encodeCNF ψ) = true →
      (∃ a : Word, prefixSearch M n ψ = some a ∧ a.length = n ∧ evalCNF ψ a = true) ∨
        (∃ χ : CNFFormula, χ.numVars ≤ n ∧ cnfLocalCheck M χ = false) from
    h φ.numVars φ rfl hM
  intro n
  induction n with
  | zero =>
      intro ψ h0 hMψ
      cases hcs : ψ.clauses with
      | nil =>
          exact Or.inl ⟨[], by simp [prefixSearch, hcs], rfl, by simp [evalCNF, hcs]⟩
      | cons c cs' =>
          refine Or.inr ⟨ψ, by omega, ?_⟩
          simp [cnfLocalCheck, h0, hMψ, hcs]
  | succ k ih =>
      intro ψ hk hMψ
      by_cases h0 : M (encodeCNF (restrictCNF false ψ)) = true
      · rcases ih (restrictCNF false ψ) (by simp [restrictCNF, hk]) h0 with
          ⟨a, hps, hal, hev⟩ | ⟨χ, hχl, hdef⟩
        · refine Or.inl ⟨false :: a, by simp [prefixSearch, h0, hps], by simp [hal], ?_⟩
          rw [evalCNF_cons]; exact hev
        · exact Or.inr ⟨χ, by omega, hdef⟩
      · by_cases h1 : M (encodeCNF (restrictCNF true ψ)) = true
        · rcases ih (restrictCNF true ψ) (by simp [restrictCNF, hk]) h1 with
            ⟨a, hps, hal, hev⟩ | ⟨χ, hχl, hdef⟩
          · refine Or.inl ⟨true :: a, by simp [prefixSearch, h0, hps], by simp [hal], ?_⟩
            rw [evalCNF_cons]; exact hev
          · exact Or.inr ⟨χ, by omega, hdef⟩
        · refine Or.inr ⟨ψ, by omega, ?_⟩
          have hne : ψ.numVars ≠ 0 := by omega
          have hf0 : M (encodeCNF (restrictCNF false ψ)) = false := Bool.eq_false_iff.mpr h0
          have hf1 : M (encodeCNF (restrictCNF true ψ)) = false := Bool.eq_false_iff.mpr h1
          simp [cnfLocalCheck, hne, hMψ, hf0, hf1]

/-- **Downey–Fortnow `SAT` Self-Reducibility Equivalence:**
`satCNFLang ∉ InP` if and only if `satCNFLang` is recursively uniformly hard for `P`. -/
theorem df98_sat_uniformly_hard_via_self_reducibility :
    ¬ InP satCNFLang ↔ IsRecUniformlyHard satCNFLang :=
  ⟨fun hNotP =>
      computable_not_inP_implies_rec_uniformly_hard (inNP_implies_computableLang inNP_satCNFLang) hNotP,
    isRecUniformlyHard_not_inP⟩

/-- Sharp combined length bound on `fstWord` and `sndWord`. -/
private theorem two_mul_fstWord_add_sndWord_le (w : Word) :
    2 * (fstWord w).length + (sndWord w).length ≤ w.length := by
  unfold fstWord sndWord
  cases hu : unpairWord w with
  | none => simp
  | some p =>
      rcases p with ⟨a, b⟩
      have heq := unpairWord_sound hu
      rw [heq]; simp [pairWord_length]

/-- Tail-recursive helper converting a reversed clause stack into `encodeClauses`. -/
private def encodeClausesAux : List Word → Word → Word
  | [], acc => acc
  | c :: cs, acc => encodeClausesAux cs (true :: pairWord c acc)

/-- Appending two stacks composes `encodeClausesAux`. -/
private theorem encodeClausesAux_append (a b : List Word) (acc : Word) :
    encodeClausesAux (a ++ b) acc = encodeClausesAux b (encodeClausesAux a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons c cs ih => simp [encodeClausesAux, ih]

/-- Popping `cs.reverse` from an empty output recovers `encodeClauses cs`. -/
private theorem encodeClausesAux_reverse (cs : List Word) :
    encodeClausesAux cs.reverse [] = encodeClauses cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.reverse_cons, encodeClausesAux_append, encodeClausesAux, encodeClauses]
      rw [← ih]

/-- Helper encoding a clause stack as nested `pairWord`s. -/
private def revStackClauses : List Word → Word
  | [] => []
  | c :: cs => pairWord c (revStackClauses cs)

/-- Non-emptiness of `revStackClauses` on a cons stack. -/
private theorem revStackClauses_cons_ne_nil (c : Word) (cs : List Word) :
    (revStackClauses (c :: cs)).isEmpty = false := by
  simp [revStackClauses, pairWord, unary]

/-- Then-branch body of `pushFilterClausesStep`. -/
private def pushFilterClausesThen (optB : Option Bool) : WordProg :=
  .letE (.unary .tailW (.unary .fstW (.var 1)))
    (match optB with
    | none =>
        .binary .pairW (.unary .sndW (.var 0))
          (.binary .pairW (.unary .fstW (.var 0)) (.unary .sndW (.var 2)))
    | some b =>
        .letE (.unary .fstW (.var 0))
          (.ite (.unary .isNil (.var 0))
            (.binary .pairW (.unary .sndW (.var 1))
              (.binary .pairW (.const []) (.unary .sndW (.var 3))))
            (.ite (.unary .isNil (.unary .tailW (.var 0)))
              (.binary .pairW (.unary .sndW (.var 1))
                (.binary .pairW (.const []) (.unary .sndW (.var 3))))
              (.ite (if b then .unary .headBit (.var 0) else .unary .headBit (.unary .tailW (.var 0)))
                (.binary .pairW (.unary .sndW (.var 1)) (.unary .sndW (.var 3)))
                (.binary .pairW (.unary .sndW (.var 1))
                  (.binary .pairW (.unary .tailW (.unary .tailW (.var 0)))
                    (.unary .sndW (.var 3))))))))

/-- Parameterized forward-pass step collecting either all parsed clauses (`optB = none`) or
`restrictClause b`-filtered clauses (`optB = some b`) onto a clause stack. -/
private def pushFilterClausesStep (optB : Option Bool) : WordProg :=
  .ite (.unary .headBit (.unary .fstW (.var 1))) (pushFilterClausesThen optB) (.var 1)

/-- Backward pass popping a clause stack into `encodeClauses`. -/
private def popClausesStep : WordProg :=
  .ite (.unary .isNil (.unary .fstW (.var 1)))
    (.var 1)
    (.binary .pairW (.unary .sndW (.unary .fstW (.var 1)))
      (.unary (.consBit true)
        (.binary .pairW (.unary .fstW (.unary .fstW (.var 1))) (.unary .sndW (.var 1)))))

/-- Two-pass `WordProg` computing `encodeClauses (parseClauses e)` (`optB = none`) or
`encodeClauses ((parseClauses e).filterMap (restrictClause b))` (`optB = some b`). -/
private def transformClausesProg (optB : Option Bool) (e : WordProg) : WordProg :=
  .letE e
    (.unary .sndW
      (.loopBits (.var 0)
        (.binary .pairW
          (.unary .sndW
            (.loopBits (.var 0) (.binary .pairW (.var 0) (.const []))
              (pushFilterClausesStep optB)))
          (.const []))
        popClausesStep))

/-- `transformClausesProg` is oracle-free whenever `e` is. -/
private theorem transformClausesProg_oracleFree {optB : Option Bool} {e : WordProg}
    (he : OracleFree e) : OracleFree (transformClausesProg optB e) := by
  unfold OracleFree at he ⊢
  cases optB with
  | none =>
      simp [transformClausesProg, pushFilterClausesStep, pushFilterClausesThen,
        popClausesStep, isOracleFree, he]
  | some b =>
      cases b <;>
        simp [transformClausesProg, pushFilterClausesStep, pushFilterClausesThen,
          popClausesStep, isOracleFree, he]

/-- Helper applying optional `restrictClause` to a clause list. -/
private def applyOptRestrict : Option Bool → List Word → List Word
  | none, cs => cs
  | some b, cs => cs.filterMap (restrictClause b)

/-- Length bound for `restrictClause`. -/
private theorem restrictClause_length_le {b : Bool} {c c' : Word}
    (h : restrictClause b c = some c') : c'.length ≤ c.length := by
  cases c with
  | nil => simp [restrictClause] at h; cases h; simp
  | cons p tl =>
      cases tl with
      | nil => simp [restrictClause] at h; cases h; simp
      | cons ng r =>
          simp only [restrictClause] at h
          cases hlit : (if b then p else ng) <;> simp [hlit] at h
          cases h; simp; omega

/-- Forward-pass loop invariant for `pushFilterClausesStep`. -/
private theorem evalLoopTo_pushFilterClauses (optB : Option Bool) (env : List Word)
    (ws : List Bool) (rem : Word) (stk : List Word) :
    ∃ s ≤ 64 * (ws.length + 1) * (rem.length + (revStackClauses stk).length + 4),
      ∃ remF : Word, remF.length ≤ rem.length ∧
        EvalLoopTo emptyOracle (pushFilterClausesStep optB) env ws
          (pairWord rem (revStackClauses stk))
          (pairWord remF
            (revStackClauses ((applyOptRestrict optB (parseClausesAux ws.length rem)).reverse ++ stk)))
          s [] := by
  induction ws generalizing rem stk with
  | nil =>
      refine ⟨0, Nat.zero_le _, rem, le_refl _, ?_⟩
      cases optB <;> simpa [parseClausesAux, applyOptRestrict] using evalLoopTo_nil emptyOracle _ env _
  | cons b bs ih =>
      set st := pairWord rem (revStackClauses stk)
      have hcond := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
        (evalTo_var emptyOracle ([b] :: st :: env) 1))
      simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, fstWord_pairWord] at hcond
      cases rem with
      | nil =>
          have hstep := evalTo_ite_false (t := pushFilterClausesThen optB)
            hcond rfl (evalTo_var emptyOracle ([b] :: st :: env) 1)
          rcases ih [] stk with ⟨s2, hs2, remF, hrl, hL2⟩
          have hnil : parseClausesAux bs.length [] = [] := by cases bs <;> rfl
          have harg : applyOptRestrict optB (parseClausesAux (bs.length + 1) []) =
              applyOptRestrict optB (parseClausesAux bs.length []) := by
            cases optB <;> simp [parseClausesAux, hnil, applyOptRestrict]
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, remF, hrl, by
            simp only [List.length_cons]
            rw [harg]; simpa [pushFilterClausesStep, List.append_nil] using hLcomb⟩
          simp only [unaryOpCost, pairWord_length, List.length_cons, List.length_nil] at hs2 ⊢
          nlinarith
      | cons rb rest =>
          cases rb with
          | false =>
              have hstep := evalTo_ite_false (t := pushFilterClausesThen optB)
                hcond rfl (evalTo_var emptyOracle ([b] :: st :: env) 1)
              rcases ih (false :: rest) stk with ⟨s2, hs2, remF, hrl, hL2⟩
              have hnil : parseClausesAux bs.length (false :: rest) = [] := by cases bs <;> rfl
              have harg : applyOptRestrict optB (parseClausesAux (bs.length + 1) (false :: rest)) =
                  applyOptRestrict optB (parseClausesAux bs.length (false :: rest)) := by
                cases optB <;> simp [parseClausesAux, hnil, applyOptRestrict]
              have hLcomb := evalLoopTo_cons hstep hL2
              refine ⟨_, ?_, remF, hrl, by
                simp only [List.length_cons]; rw [harg]
                simpa [pushFilterClausesStep, List.append_nil] using hLcomb⟩
              simp only [unaryOpCost, pairWord_length, List.length_cons] at hs2 ⊢; nlinarith
          | true =>
              have htl := evalTo_unary (op := .tailW) (evalTo_unary (op := .fstW)
                (evalTo_var emptyOracle ([b] :: st :: env) 1))
              simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, fstWord_pairWord,
                List.tail_cons] at htl
              set env1 : List Word := rest :: [b] :: st :: env
              have hfs := two_mul_fstWord_add_sndWord_le rest
              cases optB with
              | none =>
                  have hp1 := evalTo_binary (op := .pairW)
                    (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env1 0))
                    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env1 2))
                  have hp2 := evalTo_binary (op := .pairW)
                    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env1 0)) hp1
                  have hstep := evalTo_ite_true (f := .var 1) hcond rfl (evalTo_letE htl hp2)
                  rcases ih (sndWord rest) (fstWord rest :: stk) with ⟨s2, hs2, remF, hrl, hL2⟩
                  have hstk_le : (sndWord rest).length +
                      (revStackClauses (fstWord rest :: stk)).length ≤
                      (true :: rest).length + (revStackClauses stk).length := by
                    simp only [revStackClauses, pairWord_length, List.length_cons]; omega
                  have hstk_eq : (applyOptRestrict none (parseClausesAux bs.length (sndWord rest))).reverse ++
                      (fstWord rest :: stk) =
                      (applyOptRestrict none (parseClausesAux (bs.length + 1) (true :: rest))).reverse ++ stk := by
                    simp [applyOptRestrict, parseClausesAux, List.append_assoc]
                  have hstep' := evalTo_congr_out
                    (v' := pairWord (sndWord rest) (revStackClauses (fstWord rest :: stk)))
                    (evalTo_congr_qs (qs' := []) hstep (by simp))
                    (by simp [env1, st, evalUnaryOp, evalBinOp, revStackClauses])
                  have hLcomb := evalLoopTo_cons hstep' hL2
                  refine ⟨_, ?_, remF, by simp only [List.length_cons]; omega, by
                    simp only [List.length_cons]; rw [← hstk_eq]
                    simpa [pushFilterClausesStep, pushFilterClausesThen, List.append_nil] using hLcomb⟩
                  have hs2m : (bs.length + 1) * ((sndWord rest).length +
                      (revStackClauses (fstWord rest :: stk)).length + 4) ≤
                      (bs.length + 1) * ((true :: rest).length + (revStackClauses stk).length + 4) :=
                    Nat.mul_le_mul_left _ (by omega)
                  simp only [unaryOpCost, binOpCost, env1, st, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, evalUnaryOp, evalBinOp,
                    sndWord_pairWord, pairWord_length, List.length_cons] at hs2 hs2m ⊢
                  have hs2' : s2 ≤ 64 * (bs.length + 1) *
                      (rest.length + 1 + (revStackClauses stk).length + 4) := by linarith
                  nlinarith
              | some bit =>
                  set c := fstWord rest
                  have hfc := evalTo_unary (op := .fstW) (evalTo_var emptyOracle env1 0)
                  simp only [env1, List.getD_cons_zero, evalUnaryOp] at hfc
                  set env2 : List Word := c :: env1
                  have hnextStk : ∃ s1 ≤ 32 * (rest.length + (revStackClauses stk).length + 4),
                      EvalTo emptyOracle
                        (.ite (.unary .isNil (.var 0))
                          (.binary .pairW (.unary .sndW (.var 1))
                            (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                          (.ite (.unary .isNil (.unary .tailW (.var 0)))
                            (.binary .pairW (.unary .sndW (.var 1))
                              (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                            (.ite (if bit then .unary .headBit (.var 0)
                                  else .unary .headBit (.unary .tailW (.var 0)))
                              (.binary .pairW (.unary .sndW (.var 1)) (.unary .sndW (.var 3)))
                              (.binary .pairW (.unary .sndW (.var 1))
                                (.binary .pairW (.unary .tailW (.unary .tailW (.var 0)))
                                  (.unary .sndW (.var 3)))))))
                        env2
                        (pairWord (sndWord rest)
                          (revStackClauses (match restrictClause bit c with
                            | none => stk
                            | some c' => c' :: stk))) s1 [] := by
                    cases hc : c with
                    | nil =>
                        have hbr := evalTo_ite_true
                          (f := .ite (.unary .isNil (.unary .tailW (.var 0)))
                            (.binary .pairW (.unary .sndW (.var 1))
                              (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                            (.ite (if bit then .unary .headBit (.var 0)
                                  else .unary .headBit (.unary .tailW (.var 0)))
                              (.binary .pairW (.unary .sndW (.var 1)) (.unary .sndW (.var 3)))
                              (.binary .pairW (.unary .sndW (.var 1))
                                (.binary .pairW (.unary .tailW (.unary .tailW (.var 0)))
                                  (.unary .sndW (.var 3))))))
                          (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env2 0))
                          (by simp [env2, hc, evalUnaryOp])
                          (evalTo_binary (op := .pairW)
                            (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 1))
                            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env2 [])
                              (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 3))))
                        have hbr' := evalTo_congr_out
                          (v' := pairWord (sndWord rest) (revStackClauses ([] :: stk)))
                          (evalTo_congr_qs (qs' := []) hbr (by simp))
                          (by simp [revStackClauses, env2, env1, st, evalUnaryOp, evalBinOp])
                        refine ⟨_, ?_, by simpa [restrictClause] using hbr'⟩
                        simp only [env2, env1, st, unaryOpCost, binOpCost, evalUnaryOp, evalBinOp,
                          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                          sndWord_pairWord, pairWord_length, List.length_cons, List.length_nil]
                        omega
                    | cons pos tl =>
                        cases tl with
                        | nil =>
                            have hbr2 := evalTo_ite_true
                              (f := .ite (if bit then .unary .headBit (.var 0)
                                    else .unary .headBit (.unary .tailW (.var 0)))
                                (.binary .pairW (.unary .sndW (.var 1)) (.unary .sndW (.var 3)))
                                (.binary .pairW (.unary .sndW (.var 1))
                                  (.binary .pairW (.unary .tailW (.unary .tailW (.var 0)))
                                    (.unary .sndW (.var 3)))))
                              (evalTo_unary (op := .isNil) (evalTo_unary (op := .tailW)
                                (evalTo_var emptyOracle env2 0)))
                              (by simp [env2, hc, evalUnaryOp])
                              (evalTo_binary (op := .pairW)
                                (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 1))
                                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env2 [])
                                  (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 3))))
                            have hbr1 := evalTo_ite_false
                              (t := .binary .pairW (.unary .sndW (.var 1))
                                (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                              (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env2 0))
                              (by simp [env2, hc, evalUnaryOp]) hbr2
                            have hbr1' := evalTo_congr_out
                              (v' := pairWord (sndWord rest) (revStackClauses ([] :: stk)))
                              (evalTo_congr_qs (qs' := []) hbr1 (by simp))
                              (by simp [revStackClauses, env2, env1, st, evalUnaryOp, evalBinOp])
                            refine ⟨_, ?_, by simpa [restrictClause] using hbr1'⟩
                            simp only [env2, env1, st, unaryOpCost, binOpCost, evalUnaryOp, evalBinOp,
                              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
                              sndWord_pairWord, pairWord_length, List.length_cons, List.length_nil]
                            omega
                        | cons neg restC =>
                            have htest : ∃ st0 ≤ 8, EvalTo emptyOracle
                                (if bit then .unary .headBit (.var 0)
                                  else .unary .headBit (.unary .tailW (.var 0)))
                                env2 [if bit then pos else neg] st0 [] := by
                              cases bit with
                              | true =>
                                  have h := evalTo_unary (op := .headBit) (evalTo_var emptyOracle env2 0)
                                  exact ⟨_, by simp [unaryOpCost],
                                    evalTo_congr_out (v' := [pos]) h (by simp [env2, hc, evalUnaryOp])⟩
                              | false =>
                                  have h := evalTo_unary (op := .headBit) (evalTo_unary (op := .tailW)
                                    (evalTo_var emptyOracle env2 0))
                                  exact ⟨_, by simp [unaryOpCost],
                                    evalTo_congr_out (v' := [neg]) h (by simp [env2, hc, evalUnaryOp])⟩
                            rcases htest with ⟨st0, hst0, hEtTest⟩
                            cases hlit : (if bit then pos else neg) with
                            | true =>
                                have hbr3 := evalTo_ite_true
                                  (f := .binary .pairW (.unary .sndW (.var 1))
                                    (.binary .pairW (.unary .tailW (.unary .tailW (.var 0)))
                                      (.unary .sndW (.var 3))))
                                  hEtTest (by simp [hlit])
                                  (evalTo_binary (op := .pairW)
                                    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 1))
                                    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 3)))
                                have hbr2 := evalTo_ite_false
                                  (t := .binary .pairW (.unary .sndW (.var 1))
                                    (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                                  (evalTo_unary (op := .isNil) (evalTo_unary (op := .tailW)
                                    (evalTo_var emptyOracle env2 0)))
                                  (by simp [env2, hc, evalUnaryOp]) hbr3
                                have hbr1 := evalTo_ite_false
                                  (t := .binary .pairW (.unary .sndW (.var 1))
                                    (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                                  (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env2 0))
                                  (by simp [env2, hc, evalUnaryOp]) hbr2
                                have hbr1' := evalTo_congr_out
                                  (v' := pairWord (sndWord rest) (revStackClauses stk))
                                  (evalTo_congr_qs (qs' := []) hbr1 (by simp))
                                  (by simp [env2, env1, st, evalUnaryOp, evalBinOp])
                                refine ⟨_, ?_, by simpa [restrictClause, hlit] using hbr1'⟩
                                simp only [env2, env1, st, unaryOpCost, binOpCost, evalUnaryOp,
                                  List.getElem?_cons_zero, List.getElem?_cons_succ,
                                  Option.getD_some, sndWord_pairWord, pairWord_length,
                                  List.length_cons]
                                omega
                            | false =>
                                have hbr3 := evalTo_ite_false
                                  (t := .binary .pairW (.unary .sndW (.var 1)) (.unary .sndW (.var 3)))
                                  hEtTest (by simp [hlit])
                                  (evalTo_binary (op := .pairW)
                                    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 1))
                                    (evalTo_binary (op := .pairW)
                                      (evalTo_unary (op := .tailW) (evalTo_unary (op := .tailW)
                                        (evalTo_var emptyOracle env2 0)))
                                      (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 3))))
                                have hbr2 := evalTo_ite_false
                                  (t := .binary .pairW (.unary .sndW (.var 1))
                                    (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                                  (evalTo_unary (op := .isNil) (evalTo_unary (op := .tailW)
                                    (evalTo_var emptyOracle env2 0)))
                                  (by simp [env2, hc, evalUnaryOp]) hbr3
                                have hbr1 := evalTo_ite_false
                                  (t := .binary .pairW (.unary .sndW (.var 1))
                                    (.binary .pairW (.const []) (.unary .sndW (.var 3))))
                                  (evalTo_unary (op := .isNil) (evalTo_var emptyOracle env2 0))
                                  (by simp [env2, hc, evalUnaryOp]) hbr2
                                have hbr1' := evalTo_congr_out
                                  (v' := pairWord (sndWord rest) (revStackClauses (restC :: stk)))
                                  (evalTo_congr_qs (qs' := []) hbr1 (by simp))
                                  (by simp [revStackClauses, env2, env1, st, hc, evalUnaryOp, evalBinOp])
                                refine ⟨_, ?_, by simpa [restrictClause, hlit] using hbr1'⟩
                                simp only [env2, env1, st, unaryOpCost, binOpCost, evalUnaryOp,
                                  evalBinOp, List.getElem?_cons_zero, List.getElem?_cons_succ,
                                  Option.getD_some, sndWord_pairWord, pairWord_length,
                                  List.length_cons, List.length_tail]
                                have hrc : restC.length ≤ c.length := by rw [hc]; simp; omega
                                omega
                  rcases hnextStk with ⟨s1, hs1, hEtNext⟩
                  have hstep := evalTo_ite_true (f := .var 1) hcond rfl
                    (evalTo_letE htl (evalTo_letE hfc hEtNext))
                  set stk' := match restrictClause bit c with | none => stk | some c' => c' :: stk
                  have hstk'_le : (sndWord rest).length + (revStackClauses stk').length ≤
                      (true :: rest).length + (revStackClauses stk).length := by
                    dsimp only [stk']
                    cases hrc : restrictClause bit c with
                    | none => simp only [List.length_cons]; omega
                    | some c' =>
                        have hcl := restrictClause_length_le hrc
                        simp only [revStackClauses, pairWord_length, List.length_cons]; omega
                  rcases ih (sndWord rest) stk' with ⟨s2, hs2, remF, hrl, hL2⟩
                  have hstk_eq :
                      (applyOptRestrict (some bit) (parseClausesAux bs.length (sndWord rest))).reverse ++
                        stk' =
                      (applyOptRestrict (some bit)
                        (parseClausesAux (bs.length + 1) (true :: rest))).reverse ++ stk := by
                    simp only [applyOptRestrict, parseClausesAux, List.filterMap_cons, stk', c]
                    cases restrictClause bit (fstWord rest) <;> simp [List.append_assoc]
                  have hs2m : (bs.length + 1) * ((sndWord rest).length + (revStackClauses stk').length + 4) ≤
                      (bs.length + 1) * ((true :: rest).length + (revStackClauses stk).length + 4) :=
                    Nat.mul_le_mul_left _ (by omega)
                  have hLcomb := evalLoopTo_cons hstep hL2
                  refine ⟨_, ?_, remF, by simp only [List.length_cons]; omega, by
                    simp only [List.length_cons]; rw [← hstk_eq]
                    simpa [pushFilterClausesStep, pushFilterClausesThen, List.append_nil] using hLcomb⟩
                  simp only [unaryOpCost, pairWord_length, List.length_cons] at hs1 hs2 hs2m ⊢
                  have hs2' : s2 ≤ 64 * (bs.length + 1) * (rest.length + 1 + (revStackClauses stk).length + 4) := by
                    linarith
                  nlinarith

/-- Backward-pass loop invariant for `popClausesStep`. -/
private theorem evalLoopTo_popClauses (env : List Word) (ws : List Bool)
    (stk : List Word) (out : Word) (hlen : stk.length ≤ ws.length) :
    ∃ s ≤ 48 * (ws.length + 1) * ((revStackClauses stk).length + out.length + stk.length + 4),
      EvalLoopTo emptyOracle popClausesStep env ws (pairWord (revStackClauses stk) out)
        (pairWord [] (encodeClausesAux stk out)) s [] := by
  induction ws generalizing stk out with
  | nil =>
      cases stk with
      | nil =>
          exact ⟨0, Nat.zero_le _,
            by simpa [encodeClausesAux, revStackClauses] using evalLoopTo_nil emptyOracle _ env _⟩
      | cons _ _ => simp at hlen
  | cons b bs ih =>
      set st := pairWord (revStackClauses stk) out
      have hcond := evalTo_unary (op := .isNil) (evalTo_unary (op := .fstW)
        (evalTo_var emptyOracle ([b] :: st :: env) 1))
      simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, st, fstWord_pairWord] at hcond
      cases stk with
      | nil =>
          have hstep := evalTo_ite_true
            (f := .binary .pairW (.unary .sndW (.unary .fstW (.var 1)))
              (.unary (.consBit true)
                (.binary .pairW (.unary .fstW (.unary .fstW (.var 1))) (.unary .sndW (.var 1)))))
            hcond rfl (evalTo_var emptyOracle ([b] :: st :: env) 1)
          rcases ih [] out (Nat.zero_le _) with ⟨s2, hs2, hL2⟩
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, by
            simpa [popClausesStep, revStackClauses, encodeClausesAux, st, List.append_nil] using hLcomb⟩
          simp only [unaryOpCost, revStackClauses, pairWord_length, List.length_cons] at hs2 ⊢
          nlinarith
      | cons c cs =>
          have hne := revStackClauses_cons_ne_nil c cs
          have hp := evalTo_binary (op := .pairW)
            (evalTo_unary (op := .sndW) (evalTo_unary (op := .fstW)
              (evalTo_var emptyOracle ([b] :: st :: env) 1)))
            (evalTo_unary (op := .consBit true)
              (evalTo_binary (op := .pairW)
                (evalTo_unary (op := .fstW) (evalTo_unary (op := .fstW)
                  (evalTo_var emptyOracle ([b] :: st :: env) 1)))
                (evalTo_unary (op := .sndW) (evalTo_var emptyOracle ([b] :: st :: env) 1))))
          have hstep := evalTo_ite_false (t := .var 1) hcond (by simp [hne]) hp
          rcases ih cs (true :: pairWord c out) (by simp at hlen; omega) with ⟨s2, hs2, hL2⟩
          have hinv : (revStackClauses cs).length + (true :: pairWord c out).length + cs.length =
              (revStackClauses (c :: cs)).length + out.length + (c :: cs).length := by
            simp only [revStackClauses, pairWord_length, List.length_cons]; omega
          have hs2' : s2 ≤ 48 * (bs.length + 1) *
              ((revStackClauses (c :: cs)).length + out.length + (c :: cs).length + 4) := by
            rw [← hinv]; exact hs2
          have hstep' := evalTo_congr_out
            (v' := pairWord (revStackClauses cs) (true :: pairWord c out))
            (evalTo_congr_qs (qs' := []) hstep (by simp))
            (by simp [revStackClauses, st, evalUnaryOp, evalBinOp])
          have hLcomb := evalLoopTo_cons hstep' hL2
          refine ⟨_, ?_, by simpa [popClausesStep, encodeClausesAux, List.append_nil] using hLcomb⟩
          simp only [unaryOpCost, binOpCost, st, evalUnaryOp, evalBinOp, fstWord_pairWord,
            sndWord_pairWord, revStackClauses, pairWord_length, List.length_cons] at hs2' ⊢
          nlinarith

/-- Compositional evaluation theorem for `transformClausesProg`. -/
private theorem evalTo_transformClauses (optB : Option Bool) {e : WordProg} {env : List Word}
    {w : Word} {se : Nat} (he : EvalTo emptyOracle e env w se []) :
    ∃ s ≤ se + 180 * (w.length + 1) * (w.length + 6) + 40,
      EvalTo emptyOracle (transformClausesProg optB e) env
        (encodeClauses (applyOptRestrict optB (parseClauses w))) s [] := by
  rcases evalLoopTo_pushFilterClauses optB (w :: env) w w [] with ⟨s1, hs1, remF, hrem_le, hL1⟩
  set cs := applyOptRestrict optB (parseClauses w)
  have hcsLen : cs.length ≤ w.length := by
    have hp := parseClausesAux_length_le w.length w
    dsimp only [cs, parseClauses]
    cases optB with
    | none => exact hp
    | some b => exact le_trans (List.length_filterMap_le _ _) hp
  have hstkLen : (revStackClauses cs.reverse).length ≤ w.length := by
    suffices h : ∀ (f : Nat) (rem : Word) (stk : List Word),
        (revStackClauses ((applyOptRestrict optB (parseClausesAux f rem)).reverse ++ stk)).length ≤
          rem.length + (revStackClauses stk).length by
      simpa [cs, parseClauses, revStackClauses] using h w.length w []
    intro f
    induction f with
    | zero => intro rem stk; cases optB <;> simp [parseClausesAux, applyOptRestrict]
    | succ f ih =>
        intro rem stk
        cases rem with
        | nil => cases optB <;> simp [parseClausesAux, applyOptRestrict]
        | cons rb rest =>
            cases rb with
            | false => cases optB <;> simp [parseClausesAux, applyOptRestrict]
            | true =>
                have hfs := two_mul_fstWord_add_sndWord_le rest
                cases optB with
                | none =>
                    have h1 := ih (sndWord rest) (fstWord rest :: stk)
                    simp only [applyOptRestrict, parseClausesAux, List.reverse_cons, List.append_assoc,
                      List.singleton_append, revStackClauses, pairWord_length, List.length_cons] at h1 ⊢
                    omega
                | some b =>
                    simp only [applyOptRestrict, parseClausesAux, List.filterMap_cons]
                    cases hrc : restrictClause b (fstWord rest) with
                    | none =>
                        have h1 := ih (sndWord rest) stk
                        simp only [applyOptRestrict, List.length_cons] at h1 ⊢; omega
                    | some c' =>
                        have hcl := restrictClause_length_le hrc
                        have h1 := ih (sndWord rest) (c' :: stk)
                        simp only [applyOptRestrict, List.reverse_cons, List.append_assoc,
                          List.singleton_append, revStackClauses, pairWord_length, List.length_cons] at h1 ⊢
                        omega
  rcases evalLoopTo_popClauses (w :: env) w cs.reverse [] (by simpa using hcsLen) with ⟨s2, hs2, hL2⟩
  have hinit1 := evalTo_binary (op := .pairW) (evalTo_var emptyOracle (w :: env) 0)
    (evalTo_const emptyOracle (w :: env) [])
  simp only [List.getD_cons_zero, evalBinOp] at hinit1
  have hloop1 := evalTo_loopBits (evalTo_var emptyOracle (w :: env) 0) hinit1
    (by simpa [cs, parseClauses, revStackClauses] using hL1)
  have hinit2 := evalTo_binary (op := .pairW) (evalTo_unary (op := .sndW) hloop1)
    (evalTo_const emptyOracle (w :: env) [])
  simp only [evalUnaryOp, evalBinOp, sndWord_pairWord] at hinit2
  have hloop2 := evalTo_loopBits (evalTo_var emptyOracle (w :: env) 0) hinit2 hL2
  have hbody := evalTo_unary (op := .sndW) hloop2
  have hfull := evalTo_letE he hbody
  have hfull' := evalTo_congr_out
    (v' := encodeClauses (applyOptRestrict optB (parseClauses w)))
    (evalTo_congr_qs (qs' := []) hfull (by simp))
    (by simp [evalUnaryOp, encodeClausesAux_reverse, cs])
  refine ⟨_, ?_, hfull'⟩
  have hcsLen' : cs.reverse.length ≤ w.length := by simpa using hcsLen
  have henc_le : (encodeClausesAux cs.reverse []).length ≤ 2 * w.length := by
    suffices h : ∀ (l : List Word) (acc : Word),
        (encodeClausesAux l acc).length ≤ (revStackClauses l).length + acc.length + l.length by
      have h0 := h cs.reverse []; simp only [List.length_nil] at h0; omega
    intro l; induction l with
    | nil => intro acc; simp [encodeClausesAux, revStackClauses]
    | cons c l ih =>
        intro acc
        have h1 := ih (true :: pairWord c acc)
        simp only [encodeClausesAux, revStackClauses, pairWord_length, List.length_cons] at h1 ⊢
        omega
  have hstkLen' :
      (revStackClauses (applyOptRestrict optB (parseClausesAux w.length w)).reverse).length ≤
        w.length := hstkLen
  simp only [unaryOpCost, binOpCost, revStackClauses, pairWord_length, List.length_nil] at hs1 hs2 ⊢
  nlinarith

/-- Polynomial-time canonicalization of arbitrary words into canonical `encodeCNF (decodeCNF x)`. -/
theorem canonicalizeCNF_polyFn : PolyFn (fun x => encodeCNF (decodeCNF x)) := by
  let prog : WordProg :=
    .binary .pairW (toTallyProg (.unary .fstW (.var 0)))
      (transformClausesProg none (.unary .sndW (.var 0)))
  have hof : OracleFree prog := by
    have h1 := toTallyProg_oracleFree (e := .unary .fstW (.var 0)) rfl
    have h2 := transformClausesProg_oracleFree (optB := none) (e := .unary .sndW (.var 0)) rfl
    unfold OracleFree at h1 h2 ⊢
    simp [prog, isOracleFree, h1, h2]
  refine ⟨prog, ⟨2048, 2⟩, hof, fun x => ?_⟩
  have hEt1 := evalTo_toTally (evalTo_unary (op := .fstW) (evalTo_var emptyOracle [x] 0))
  rcases evalTo_transformClauses none (evalTo_unary (op := .sndW) (evalTo_var emptyOracle [x] 0)) with
    ⟨s2, hs2, hEt2⟩
  have hpair := evalTo_binary (op := .pairW) hEt1 hEt2
  have hf := fstWord_length_le x
  have hs := sndWord_length_le x
  exact evalTo_bound_elim
    (evalTo_congr_out (v' := encodeCNF (decodeCNF x))
      (evalTo_congr_qs (qs' := []) hpair (by simp))
      (by simp [encodeCNF, decodeCNF, applyOptRestrict, evalUnaryOp, evalBinOp]))
    (by
      have hsq : (x.length + 1) ^ 2 = (x.length + 1) * (x.length + 1) := by ring
      have henc_le : (encodeClauses (parseClauses (sndWord x))).length ≤ 2 * x.length := by
        have h1 : ∀ (l : List Word) (acc : Word),
            (encodeClausesAux l acc).length ≤ (revStackClauses l).length + acc.length + l.length := by
          intro l; induction l with
          | nil => intro acc; simp [encodeClausesAux, revStackClauses]
          | cons c l ih =>
              intro acc
              have h0 := ih (true :: pairWord c acc)
              simp only [encodeClausesAux, revStackClauses, pairWord_length, List.length_cons] at h0 ⊢
              omega
        have h2 : ∀ (f : Nat) (rem : Word) (stk : List Word),
            (revStackClauses ((parseClausesAux f rem).reverse ++ stk)).length ≤
              rem.length + (revStackClauses stk).length := by
          intro f; induction f with
          | zero => intro rem stk; simp [parseClausesAux]
          | succ f ih =>
              intro rem stk; cases rem with
              | nil => simp [parseClausesAux]
              | cons rb rest =>
                  cases rb with
                  | false => simp [parseClausesAux]
                  | true =>
                      have hfs := two_mul_fstWord_add_sndWord_le rest
                      have h0 := ih (sndWord rest) (fstWord rest :: stk)
                      simp only [parseClausesAux, List.reverse_cons, List.append_assoc,
                        List.singleton_append, revStackClauses, pairWord_length, List.length_cons] at h0 ⊢
                      omega
        have ha := h1 (parseClauses (sndWord x)).reverse []
        have hb := h2 (sndWord x).length (sndWord x) []
        have hc := parseClausesAux_length_le (sndWord x).length (sndWord x)
        rw [encodeClausesAux_reverse] at ha
        simp only [parseClauses, revStackClauses, List.append_nil, List.length_nil,
          List.length_reverse] at ha hb hc
        have hd : (encodeClauses (parseClauses (sndWord x))).length ≤
            (revStackClauses (parseClausesAux (sndWord x).length (sndWord x)).reverse).length +
              (parseClausesAux (sndWord x).length (sndWord x)).length := by
          simpa [parseClauses] using ha
        omega
      have hsm : ((sndWord x).length + 1) * ((sndWord x).length + 6) ≤
          (x.length + 1) * (x.length + 6) := Nat.mul_le_mul (by omega) (by omega)
      simp only [PolyBound.eval, hsq, unaryOpCost, binOpCost, tallyWord_length,
        List.getD_cons_zero, evalUnaryOp, applyOptRestrict] at hs2 ⊢
      nlinarith)

/-- `WordProg` computing `encodeCNF (restrictCNF b (decodeCNF e))` directly on encoded formulas. -/
def restrictCNFProg (b : Bool) (e : WordProg) : WordProg :=
  .letE e
    (.binary .pairW (.unary .tailW (toTallyProg (.unary .fstW (.var 0))))
      (transformClausesProg (some b) (.unary .sndW (.var 0))))

/-- `restrictCNFProg` is oracle-free whenever `e` is. -/
theorem restrictCNFProg_oracleFree (b : Bool) {e : WordProg} (he : OracleFree e) :
    OracleFree (restrictCNFProg b e) := by
  have h1 := toTallyProg_oracleFree (e := .unary .fstW (.var 0)) rfl
  have h2 := transformClausesProg_oracleFree (optB := some b) (e := .unary .sndW (.var 0)) rfl
  unfold OracleFree at he h1 h2 ⊢
  simp [restrictCNFProg, isOracleFree, he, h1, h2]

/-- Compositional evaluation theorem for `restrictCNFProg`. -/
private theorem evalTo_restrictCNF (b : Bool) {e : WordProg} {env : List Word}
    {w : Word} {se : Nat} (he : EvalTo emptyOracle e env w se []) :
    ∃ s, EvalTo emptyOracle (restrictCNFProg b e) env
      (encodeCNF (restrictCNF b (decodeCNF w))) s [] := by
  have hEt1 := evalTo_toTally (evalTo_unary (op := .fstW) (evalTo_var emptyOracle (w :: env) 0))
  rcases evalTo_transformClauses (some b)
      (evalTo_unary (op := .sndW) (evalTo_var emptyOracle (w :: env) 0)) with ⟨_, _, hEt2⟩
  have htl := evalTo_unary (op := .tailW) hEt1
  have hpair := evalTo_binary (op := .pairW) htl hEt2
  have hfull := evalTo_letE he hpair
  refine ⟨_, evalTo_congr_out (v' := encodeCNF (restrictCNF b (decodeCNF w)))
    (evalTo_congr_qs (qs' := []) hfull (by simp)) ?_⟩
  have htail_tally : ∀ n : Nat, (tallyWord n).tail = tallyWord (n - 1) := by
    intro n; cases n <;> rfl
  simp [encodeCNF, restrictCNF, decodeCNF, applyOptRestrict, evalUnaryOp, evalBinOp, htail_tally]

/-- A recursive local self-reducibility defect finder for `satCNFLang`: maps every clocked `P`
machine index `i` to a canonical formula encoding `encodeCNF ψ` witnessing `cnfLocalCheck (clockedPRun i) ψ = false`. -/
def HasRecLocalDefectFinder : Prop :=
  ∃ d : Word → Word, RecFn d ∧
    ∀ i : Nat,
      let ψ := decodeCNF (d (ofDyadicIdx i))
      d (ofDyadicIdx i) = encodeCNF ψ ∧ cnfLocalCheck (clockedPRun i) ψ = false

/-- Helper evaluating a single `simClocked` output word into `[clockedPRunW desc x]`. -/
private def extractSimBitProg (rVar : Nat) : WordProg :=
  .ite (.unary .headBit (.var rVar))
    (.unary .notBit (.unary .notBit (.unary .tailW (.var rVar))))
    (.const [false])

/-- **Downey–Fortnow Effective Local-Refutability of `SAT` (`df98_p_ne_np_implies_sat_effectively_refutable`):**
Whenever `satCNFLang ∉ InP`, there is an effective (`RecFn`) local self-reducibility refuter that,
given any clocked `P`-machine index `i`, searches purely via 3 local queries to `M_i` (on `ψ`,
`ψ|_{x₀=0}`, `ψ|_{x₀=1}`, never deciding `SAT`) to output a concrete formula `encodeCNF ψ` failing
`cnfLocalCheck (clockedPRun i) ψ` — and therefore explicitly refuting `M_i` on `{ψ, ψ|_{x₀=0}, ψ|_{x₀=1}}`. -/
theorem df98_p_ne_np_implies_sat_effectively_refutable (hNotP : ¬ InP satCNFLang) :
    HasRecLocalDefectFinder := by
  classical
  -- First show every clocked `P`-machine `desc` admits some formula `ψ` with `cnfLocalCheck = false`.
  have hexDef : ∀ desc : Word, ∃ ψ : CNFFormula, cnfLocalCheck (clockedPRunW desc) ψ = false := by
    intro desc
    by_contra hnone
    push Not at hnone
    have hall : ∀ ψ : CNFFormula, cnfLocalCheck (clockedPRunW desc) ψ = true := fun ψ =>
      Bool.eq_true_of_not_eq_false (hnone ψ)
    have hcorr := (cnfLocalCheck_all_iff_correct (clockedPRunW desc)).mp hall
    have hred : PolyManyOneRed satCNFLang (clockedPRunW desc) (fun x => encodeCNF (decodeCNF x)) :=
      ⟨canonicalizeCNF_polyFn, fun x => by unfold satCNFLang; exact (hcorr (decodeCNF x)).symm⟩
    have hclkP : InP (clockedPRunW desc) := (inP_iff_exists_clockedDesc _).mpr ⟨desc, fun _ => rfl⟩
    exact hNotP (inP_closed_polyManyOneRed hred hclkP)
  -- Candidate `cand = pairWord rawW (pairWord b0 (pairWord b1 b2))`.
  -- Predicate evaluates `w := canon(rawW)`, `w0 := restrict(false, w)`, `w1 := restrict(true, w)`,
  -- runs `simClocked` on all three with budgets `b0, b1, b2`, and checks `cnfLocalCheck = false`.
  let canonRaw : WordProg :=
    .binary .pairW (toTallyProg (.unary .fstW (.var 0)))
      (transformClausesProg none (.unary .sndW (.var 0)))
  let tail2 : WordProg :=
    .letE (extractSimBitProg 2) (.letE (extractSimBitProg 2) (.letE (extractSimBitProg 2)
      (.ite (.unary .isNil (.unary .fstW (.var 9)))
        (.ite (.var 2) (.unary .notBit (.unary .isNil (.unary .sndW (.var 9))))
          (.unary .isNil (.unary .sndW (.var 9))))
        (.letE (.ite (.var 1) (.const [true]) (.var 0))
          (.ite (.var 3) (.unary .notBit (.var 0)) (.var 0))))))
  let tail1 : WordProg :=
    .letE (.simClocked (.unary .fstW (.var 8)) (.unary .sndW (.var 8))
        (.var 3) (.unary .sndW (.unary .sndW (.var 2))))
      (.ite (.unary .isNil (.var 0)) (.const [false]) tail2)
  let tail0 : WordProg :=
    .letE (.simClocked (.unary .fstW (.var 7)) (.unary .sndW (.var 7))
        (.var 3) (.unary .fstW (.unary .sndW (.var 1))))
      (.ite (.unary .isNil (.var 0)) (.const [false]) tail1)
  let pred : WordProg :=
    .letE (.unary .fstW (.var 0)) (.letE (.unary .sndW (.var 1)) (.letE (.unary .fstW (.var 0))
      (.letE canonRaw (.letE (restrictCNFProg false (.var 0)) (.letE (restrictCNFProg true (.var 1))
        (.letE (.unary .sndW (.var 4))
          (.letE (.simClocked (.unary .fstW (.var 6)) (.unary .sndW (.var 6))
              (.var 3) (.unary .fstW (.var 0)))
            (.ite (.unary .isNil (.var 0)) (.const [false]) tail0))))))))
  let ext : WordProg :=
    .letE (.unary .fstW (.unary .sndW (.var 0))) canonRaw
  have hofCanon : OracleFree canonRaw := by
    have h1 := toTallyProg_oracleFree (e := .unary .fstW (.var 0)) rfl
    have h2 := transformClausesProg_oracleFree (optB := none) (e := .unary .sndW (.var 0)) rfl
    unfold OracleFree at h1 h2 ⊢; simp [canonRaw, isOracleFree, h1, h2]
  have hofPred : OracleFree pred := by
    have hr0 := restrictCNFProg_oracleFree false (e := .var 0) rfl
    have hr1 := restrictCNFProg_oracleFree true (e := .var 1) rfl
    unfold OracleFree at hofCanon hr0 hr1 ⊢
    simp [pred, tail0, tail1, tail2, extractSimBitProg, isOracleFree, hofCanon, hr0, hr1]
  have hofExt : OracleFree ext := by
    unfold OracleFree at hofCanon ⊢; simp [ext, isOracleFree, hofCanon]
  -- Pure boolean spec of `pred` on `pairWord desc cand`.
  let okDef (desc cand : Word) : Bool :=
    let ψ := decodeCNF (fstWord cand)
    let w := encodeCNF ψ
    let w0 := encodeCNF (restrictCNF false ψ)
    let w1 := encodeCNF (restrictCNF true ψ)
    let bs := sndWord cand
    let b0 := fstWord bs
    let b1 := fstWord (sndWord bs)
    let b2 := sndWord (sndWord bs)
    decide (clockP (sndWord desc).length w.length ≤ b0.length) &&
      decide (clockP (sndWord desc).length w0.length ≤ b1.length) &&
      decide (clockP (sndWord desc).length w1.length ≤ b2.length) &&
      !cnfLocalCheck (clockedPRunW desc) ψ
  have hcanon_eval : ∀ (env : List Word) (rawW : Word),
      ∃ s, EvalTo emptyOracle canonRaw (rawW :: env) (encodeCNF (decodeCNF rawW)) s [] := by
    intro env rawW
    have hEt1 := evalTo_toTally (evalTo_unary (op := .fstW) (evalTo_var emptyOracle (rawW :: env) 0))
    rcases evalTo_transformClauses none
        (evalTo_unary (op := .sndW) (evalTo_var emptyOracle (rawW :: env) 0)) with ⟨_, _, hEt2⟩
    exact ⟨_, evalTo_congr_out (v' := encodeCNF (decodeCNF rawW))
      (evalTo_congr_qs (qs' := []) (evalTo_binary (op := .pairW) hEt1 hEt2) (by simp))
      (by simp [encodeCNF, decodeCNF, applyOptRestrict, evalUnaryOp, evalBinOp])⟩
  have hsim_extract : ∀ (env : List Word) (rVar : Nat) (desc target : Word),
      let r := if isOracleFree (decodeProgW (fstWord desc)) then
          match evalWord emptyOracle (decodeProgW (fstWord desc)) [target]
              (clockP (sndWord desc).length target.length) with
          | none => [false] | some (vr, _, _) => true :: vr
        else [false]
      env.getD rVar [] = r →
      ∃ s, EvalTo emptyOracle (extractSimBitProg rVar) env [clockedPRunW desc target] s [] := by
    intro env rVar desc target r hget
    have hr_ne : r.isEmpty = false := by
      dsimp only [r]
      cases isOracleFree (decodeProgW (fstWord desc))
      · rfl
      · cases evalWord emptyOracle (decodeProgW (fstWord desc)) [target]
          (clockP (sndWord desc).length target.length) <;> rfl
    have hr_clk : (if headBool r then headBool r.tail else false) = clockedPRunW desc target := by
      dsimp only [r, clockedPRunW, clockedPPartialW]
      by_cases hofD : isOracleFree (decodeProgW (fstWord desc)) = true
      · simp only [hofD, ↓reduceIte]
        cases evalWord emptyOracle (decodeProgW (fstWord desc)) [target]
            (clockP (sndWord desc).length target.length) with
        | none => simp [headBool]
        | some rr => rcases rr with ⟨vr, _, _⟩; simp [headBool]
      · simp [hofD, headBool]
    have hcnd := evalTo_congr_out (v' := [headBool r])
      (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env rVar))
      (by
        rw [hget]
        cases hr : r with
        | nil => simp [hr] at hr_ne
        | cons b0 tl0 => cases b0 <;> simp [evalUnaryOp, headBool])
    cases hhr : headBool r with
    | true =>
        have ht := evalTo_congr_out (v' := [headBool r.tail])
          (evalTo_unary (op := .notBit) (evalTo_unary (op := .notBit)
            (evalTo_unary (op := .tailW) (evalTo_var emptyOracle env rVar))))
          (by rw [hget]; simp [evalUnaryOp, headBool_singleton, Bool.not_not])
        have hi := evalTo_ite_true (f := .const [false]) hcnd (by simp [hhr]) ht
        rw [← hr_clk]; simp only [hhr, ↓reduceIte]
        exact ⟨_, evalTo_congr_qs (qs' := []) hi (by simp)⟩
    | false =>
        have hi := evalTo_ite_false
          (t := .unary .notBit (.unary .notBit (.unary .tailW (.var rVar))))
          hcnd (by simp [hhr]) (evalTo_const emptyOracle env [false])
        rw [← hr_clk]; simp only [hhr, Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, evalTo_congr_qs (qs' := []) hi (by simp)⟩
  have hpred_eval : ∀ u : Word, ∃ fl s,
      evalWord emptyOracle pred [u] fl = some ([okDef (fstWord u) (sndWord u)], s, []) := by
    intro u
    set desc := fstWord u; set cand := sndWord u; set rawW := fstWord cand
    set ψ := decodeCNF rawW
    set w := encodeCNF ψ
    set w0 := encodeCNF (restrictCNF false ψ)
    set w1 := encodeCNF (restrictCNF true ψ)
    set bs := sndWord cand; set b0 := fstWord bs
    set b1 := fstWord (sndWord bs); set b2 := sndWord (sndWord bs)
    have h1 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0)
    have h2 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [desc, u] 1)
    have h3 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle [cand, desc, u] 0)
    simp only [List.getD_cons_zero, List.getD_cons_succ, evalUnaryOp] at h1 h2 h3
    rcases hcanon_eval [cand, desc, u] rawW with ⟨_, h4⟩
    rcases evalTo_restrictCNF false (evalTo_var emptyOracle [w, rawW, cand, desc, u] 0) with ⟨_, h5⟩
    simp only [List.getD_cons_zero, w, decodeCNF_encodeCNF] at h5
    rcases evalTo_restrictCNF true (evalTo_var emptyOracle [w0, w, rawW, cand, desc, u] 1) with ⟨_, h6⟩
    simp only [List.getD_cons_succ, List.getD_cons_zero, w, decodeCNF_encodeCNF] at h6
    have h7 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle [w1, w0, w, rawW, cand, desc, u] 4)
    simp only [List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp] at h7
    set env7 : List Word := [bs, w1, w0, w, rawW, cand, desc, u]
    have hsim0 := evalTo_simClocked
      (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env7 6))
      (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env7 6))
      (evalTo_var emptyOracle env7 3)
      (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env7 0))
    simp only [env7, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp] at hsim0
    by_cases hb0 : clockP (sndWord desc).length w.length ≤ b0.length
    · set r0 := if isOracleFree (decodeProgW (fstWord desc)) then
          match evalWord emptyOracle (decodeProgW (fstWord desc)) [w]
              (clockP (sndWord desc).length w.length) with
          | none => [false] | some (vr, _, _) => true :: vr
        else [false]
      have hr0_ne : r0.isEmpty = false := by
        dsimp only [r0]; cases isOracleFree (decodeProgW (fstWord desc))
        · rfl
        · cases evalWord emptyOracle (decodeProgW (fstWord desc)) [w]
            (clockP (sndWord desc).length w.length) <;> rfl
      have hsim0' := evalTo_congr_out (v' := r0) hsim0 (by
        dsimp only [r0, b0] at hb0 ⊢; simp only [hb0, ↓reduceIte]; rfl)
      set env8 : List Word := r0 :: env7
      have hnil0 := evalTo_unary (op := .isNil) (evalTo_var emptyOracle env8 0)
      simp only [env8, List.getD_cons_zero, evalUnaryOp, hr0_ne] at hnil0
      have hsim1 := evalTo_simClocked
        (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env8 7))
        (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env8 7))
        (evalTo_var emptyOracle env8 3)
        (evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env8 1)))
      simp only [env8, env7, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp] at hsim1
      by_cases hb1 : clockP (sndWord desc).length w0.length ≤ b1.length
      · set r1 := if isOracleFree (decodeProgW (fstWord desc)) then
            match evalWord emptyOracle (decodeProgW (fstWord desc)) [w0]
                (clockP (sndWord desc).length w0.length) with
            | none => [false] | some (vr, _, _) => true :: vr
          else [false]
        have hr1_ne : r1.isEmpty = false := by
          dsimp only [r1]; cases isOracleFree (decodeProgW (fstWord desc))
          · rfl
          · cases evalWord emptyOracle (decodeProgW (fstWord desc)) [w0]
              (clockP (sndWord desc).length w0.length) <;> rfl
        have hsim1' := evalTo_congr_out (v' := r1) hsim1 (by
          dsimp only [r1, b1] at hb1 ⊢; simp only [hb1, ↓reduceIte]; rfl)
        set env9 : List Word := r1 :: env8
        have hnil1 := evalTo_unary (op := .isNil) (evalTo_var emptyOracle env9 0)
        simp only [env9, List.getD_cons_zero, evalUnaryOp, hr1_ne] at hnil1
        have hsim2 := evalTo_simClocked
          (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env9 8))
          (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env9 8))
          (evalTo_var emptyOracle env9 3)
          (evalTo_unary (op := .sndW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env9 2)))
        simp only [env9, env8, env7, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp] at hsim2
        by_cases hb2 : clockP (sndWord desc).length w1.length ≤ b2.length
        · set r2 := if isOracleFree (decodeProgW (fstWord desc)) then
              match evalWord emptyOracle (decodeProgW (fstWord desc)) [w1]
                  (clockP (sndWord desc).length w1.length) with
              | none => [false] | some (vr, _, _) => true :: vr
            else [false]
          have hr2_ne : r2.isEmpty = false := by
            dsimp only [r2]; cases isOracleFree (decodeProgW (fstWord desc))
            · rfl
            · cases evalWord emptyOracle (decodeProgW (fstWord desc)) [w1]
                (clockP (sndWord desc).length w1.length) <;> rfl
          have hsim2' := evalTo_congr_out (v' := r2) hsim2 (by
            dsimp only [r2, b2] at hb2 ⊢; simp only [hb2, ↓reduceIte]; rfl)
          set env10 : List Word := r2 :: env9
          have hnil2 := evalTo_unary (op := .isNil) (evalTo_var emptyOracle env10 0)
          simp only [env10, List.getD_cons_zero, evalUnaryOp, hr2_ne] at hnil2
          rcases hsim_extract env10 2 desc w rfl with ⟨_, hx0⟩
          set env11 : List Word := [clockedPRunW desc w] :: env10
          rcases hsim_extract env11 2 desc w0 rfl with ⟨_, hx1⟩
          set env12 : List Word := [clockedPRunW desc w0] :: env11
          rcases hsim_extract env12 2 desc w1 rfl with ⟨_, hx2⟩
          set env13 : List Word := [clockedPRunW desc w1] :: env12
          have hchk_ev : ∃ sc, EvalTo emptyOracle
              (.ite (.unary .isNil (.unary .fstW (.var 9)))
                (.ite (.var 2) (.unary .notBit (.unary .isNil (.unary .sndW (.var 9))))
                  (.unary .isNil (.unary .sndW (.var 9))))
                (.letE (.ite (.var 1) (.const [true]) (.var 0))
                  (.ite (.var 3) (.unary .notBit (.var 0)) (.var 0))))
              env13 [!cnfLocalCheck (clockedPRunW desc) ψ] sc [] := by
            have hfstW : (fstWord w).isEmpty = decide (ψ.numVars = 0) := by
              simp [w, encodeCNF, tallyWord]
            have hsndW : (sndWord w).isEmpty = ψ.clauses.isEmpty := by
              simp only [w, encodeCNF, sndWord_pairWord]
              cases ψ.clauses <;> rfl
            have hcond0 := evalTo_unary (op := .isNil) (evalTo_unary (op := .fstW)
              (evalTo_var emptyOracle env13 9))
            simp only [env13, env12, env11, env10, env9, env8, env7, List.getD_cons_succ,
              List.getD_cons_zero, evalUnaryOp, hfstW] at hcond0
            by_cases hnv : ψ.numVars = 0
            · cases hm0 : clockedPRunW desc w with
              | true =>
                  have hbr := evalTo_ite_true (f := .unary .isNil (.unary .sndW (.var 9)))
                    (evalTo_var emptyOracle env13 2) (by simp [env13, env12, env11, hm0])
                    (evalTo_unary (op := .notBit) (evalTo_unary (op := .isNil)
                      (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env13 9))))
                  have hi := evalTo_ite_true
                    (f := .letE (.ite (.var 1) (.const [true]) (.var 0))
                      (.ite (.var 3) (.unary .notBit (.var 0)) (.var 0)))
                    hcond0 (by simp [hnv]) hbr
                  refine ⟨_, evalTo_congr_out (v' := [!cnfLocalCheck (clockedPRunW desc) ψ])
                    (evalTo_congr_qs (qs' := []) hi (by simp)) ?_⟩
                  simp [cnfLocalCheck, hnv, hm0, w, env13, env12, env11, env10, env9, env8, env7,
                    evalUnaryOp, hsndW]
              | false =>
                  have hbr := evalTo_ite_false
                    (t := .unary .notBit (.unary .isNil (.unary .sndW (.var 9))))
                    (evalTo_var emptyOracle env13 2) (by simp [env13, env12, env11, hm0])
                    (evalTo_unary (op := .isNil) (evalTo_unary (op := .sndW)
                      (evalTo_var emptyOracle env13 9)))
                  have hi := evalTo_ite_true
                    (f := .letE (.ite (.var 1) (.const [true]) (.var 0))
                      (.ite (.var 3) (.unary .notBit (.var 0)) (.var 0)))
                    hcond0 (by simp [hnv]) hbr
                  refine ⟨_, evalTo_congr_out (v' := [!cnfLocalCheck (clockedPRunW desc) ψ])
                    (evalTo_congr_qs (qs' := []) hi (by simp)) ?_⟩
                  simp [cnfLocalCheck, hnv, hm0, w, env13, env12, env11, env10, env9, env8, env7,
                    evalUnaryOp, hsndW]
            · have hor : ∃ so, EvalTo emptyOracle (.ite (.var 1) (.const [true]) (.var 0))
                  env13 [clockedPRunW desc w0 || clockedPRunW desc w1] so [] := by
                cases hm1 : clockedPRunW desc w0 with
                | true =>
                    have hi := evalTo_ite_true (f := .var 0) (evalTo_var emptyOracle env13 1)
                      (by simp [env13, env12, hm1]) (evalTo_const emptyOracle env13 [true])
                    exact ⟨_, evalTo_congr_qs (qs' := []) hi (by simp)⟩
                | false =>
                    have hi := evalTo_ite_false (t := .const [true]) (evalTo_var emptyOracle env13 1)
                      (by simp [env13, env12, hm1]) (evalTo_var emptyOracle env13 0)
                    exact ⟨_, evalTo_congr_out (v' := [clockedPRunW desc w1])
                      (evalTo_congr_qs (qs' := []) hi (by simp)) (by simp [env13])⟩
              rcases hor with ⟨_, hEtOr⟩
              set env14 : List Word := [clockedPRunW desc w0 || clockedPRunW desc w1] :: env13
              have hxor : ∃ sx, EvalTo emptyOracle (.ite (.var 3) (.unary .notBit (.var 0)) (.var 0))
                  env14 [!cnfLocalCheck (clockedPRunW desc) ψ] sx [] := by
                cases hm0 : clockedPRunW desc w with
                | true =>
                    have hi := evalTo_ite_true (f := .var 0) (evalTo_var emptyOracle env14 3)
                      (by simp [env14, env13, env12, env11, hm0])
                      (evalTo_unary (op := .notBit) (evalTo_var emptyOracle env14 0))
                    exact ⟨_, evalTo_congr_out (v' := [!cnfLocalCheck (clockedPRunW desc) ψ])
                      (evalTo_congr_qs (qs' := []) hi (by simp))
                      (by simp [cnfLocalCheck, hnv, hm0, w, w0, w1, env14, evalUnaryOp])⟩
                | false =>
                    have hi := evalTo_ite_false (t := .unary .notBit (.var 0))
                      (evalTo_var emptyOracle env14 3) (by simp [env14, env13, env12, env11, hm0])
                      (evalTo_var emptyOracle env14 0)
                    exact ⟨_, evalTo_congr_out (v' := [!cnfLocalCheck (clockedPRunW desc) ψ])
                      (evalTo_congr_qs (qs' := []) hi (by simp))
                      (by simp [cnfLocalCheck, hnv, hm0, w, w0, w1, env14])⟩
              rcases hxor with ⟨_, hEtXor⟩
              have hi := evalTo_ite_false
                (t := .ite (.var 2) (.unary .notBit (.unary .isNil (.unary .sndW (.var 9))))
                  (.unary .isNil (.unary .sndW (.var 9))))
                hcond0 (by simp [hnv]) (evalTo_letE hEtOr hEtXor)
              exact ⟨_, evalTo_congr_qs (qs' := []) hi (by simp)⟩
          rcases hchk_ev with ⟨_, hEtChk⟩
          have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
            (evalTo_letE h5 (evalTo_letE h6 (evalTo_letE h7
              (evalTo_letE hsim0' (evalTo_ite_false (t := .const [false]) hnil0 rfl
                (evalTo_letE hsim1' (evalTo_ite_false (t := .const [false]) hnil1 rfl
                  (evalTo_letE hsim2' (evalTo_ite_false (t := .const [false]) hnil2 rfl
                    (evalTo_letE hx0 (evalTo_letE hx1 (evalTo_letE hx2 hEtChk)))))))))))))))
          exact ⟨_, _, by
            simpa [pred, tail0, tail1, tail2, okDef, desc, cand, rawW, ψ, w, w0, w1, bs, b0, b1,
              b2, hb0, hb1, hb2, List.append_nil] using hfull.2 _ (le_refl _)⟩
        · have hsim2' := evalTo_congr_out (v' := []) hsim2 (by dsimp only [b2] at hb2; simp [hb2])
          have hbr2 := evalTo_ite_true (f := tail2)
            (evalTo_unary (op := .isNil) (evalTo_var emptyOracle ([] :: env9) 0)) rfl
            (evalTo_const emptyOracle ([] :: env9) [false])
          have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
            (evalTo_letE h5 (evalTo_letE h6 (evalTo_letE h7
              (evalTo_letE hsim0' (evalTo_ite_false (t := .const [false]) hnil0 rfl
                (evalTo_letE hsim1' (evalTo_ite_false (t := .const [false]) hnil1 rfl
                  (evalTo_letE hsim2' hbr2)))))))))))
          exact ⟨_, _, by
            simpa [pred, tail0, tail1, tail2, okDef, desc, cand, rawW, ψ, w, w0, w1, bs, b0, b1,
              b2, hb0, hb1, hb2, List.append_nil] using hfull.2 _ (le_refl _)⟩
      · have hsim1' := evalTo_congr_out (v' := []) hsim1 (by dsimp only [b1] at hb1; simp [hb1])
        have hbr1 := evalTo_ite_true (f := tail1)
          (evalTo_unary (op := .isNil) (evalTo_var emptyOracle ([] :: env8) 0)) rfl
          (evalTo_const emptyOracle ([] :: env8) [false])
        have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
          (evalTo_letE h5 (evalTo_letE h6 (evalTo_letE h7
            (evalTo_letE hsim0' (evalTo_ite_false (t := .const [false]) hnil0 rfl
              (evalTo_letE hsim1' hbr1)))))))))
        exact ⟨_, _, by
          simpa [pred, tail0, tail1, okDef, desc, cand, rawW, ψ, w, w0, w1, bs, b0, b1, b2, hb0,
            hb1, List.append_nil] using hfull.2 _ (le_refl _)⟩
    · have hsim0' := evalTo_congr_out (v' := []) hsim0 (by dsimp only [b0] at hb0; simp [hb0])
      have hbr0 := evalTo_ite_true (f := tail0)
        (evalTo_unary (op := .isNil) (evalTo_var emptyOracle ([] :: env7) 0)) rfl
        (evalTo_const emptyOracle ([] :: env7) [false])
      have hfull := evalTo_letE h1 (evalTo_letE h2 (evalTo_letE h3 (evalTo_letE h4
        (evalTo_letE h5 (evalTo_letE h6 (evalTo_letE h7 (evalTo_letE hsim0' hbr0)))))))
      exact ⟨_, _, by
        simpa [pred, tail0, okDef, desc, cand, rawW, ψ, w, w0, w1, bs, b0, b1, b2, hb0,
          List.append_nil] using hfull.2 _ (le_refl _)⟩
  have hinh : ∀ desc : Word, ∃ k : Nat, okDef desc (ofDyadicIdx k) = true := by
    intro desc
    rcases hexDef desc with ⟨ψ, hψ⟩
    let w := encodeCNF ψ
    let w0 := encodeCNF (restrictCNF false ψ)
    let w1 := encodeCNF (restrictCNF true ψ)
    let cand := pairWord w (pairWord (tallyWord (clockP (sndWord desc).length w.length))
      (pairWord (tallyWord (clockP (sndWord desc).length w0.length))
        (tallyWord (clockP (sndWord desc).length w1.length))))
    refine ⟨dyadicIdx cand, ?_⟩
    rw [ofDyadicIdx_dyadicIdx]
    simp [okDef, cand, w, w0, w1, hψ]
  let idxOf (desc : Word) : Nat := Nat.find (hinh desc)
  have hidxSpec : ∀ desc : Word, okDef desc (ofDyadicIdx (idxOf desc)) = true := fun desc =>
    Nat.find_spec (hinh desc)
  have hidxMin : ∀ (desc : Word) (j : Nat), j < idxOf desc → okDef desc (ofDyadicIdx j) = false :=
    fun desc j hj => Bool.eq_false_iff.mpr (Nat.find_min (hinh desc) hj)
  let d : Word → Word := fun desc => encodeCNF (decodeCNF (fstWord (ofDyadicIdx (idxOf desc))))
  have hTotPred : TotalProg pred := ⟨hofPred, fun u =>
    let ⟨fl, s, h⟩ := hpred_eval u; ⟨fl, _, s, h⟩⟩
  have hTotExt : TotalProg ext := ⟨hofExt, fun u => by
    have h1 := evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle [u] 0))
    simp only [List.getD_cons_zero, evalUnaryOp] at h1
    rcases hcanon_eval [u] (fstWord (sndWord u)) with ⟨_, h2⟩
    have hfull := evalTo_letE h1 h2
    exact ⟨_, _, _, hfull.2 _ (le_refl _)⟩⟩
  refine ⟨d, ⟨pred, ext, hTotPred, hTotExt, fun desc => ?_⟩, fun i => ?_⟩
  · set k := idxOf desc
    refine ⟨k, ?_, ?_, ?_⟩
    · rcases hpred_eval (pairWord desc (ofDyadicIdx k)) with ⟨fl, s, hev⟩
      simp only [fstWord_pairWord, sndWord_pairWord] at hev
      exact ⟨fl, _, s, hev, by simp [k, hidxSpec desc]⟩
    · intro j hj f0 v0 s0 hev0
      rcases hpred_eval (pairWord desc (ofDyadicIdx j)) with ⟨fl, s, hev⟩
      simp only [fstWord_pairWord, sndWord_pairWord] at hev
      rcases evalWord_det hev0 hev with ⟨rfl, _, _⟩
      simp [hidxMin desc j hj]
    · have h1 := evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW)
        (evalTo_var emptyOracle [pairWord desc (ofDyadicIdx k)] 0))
      simp only [List.getD_cons_zero, evalUnaryOp, sndWord_pairWord] at h1
      rcases hcanon_eval [pairWord desc (ofDyadicIdx k)] (fstWord (ofDyadicIdx k)) with ⟨_, h2⟩
      have hfull := evalTo_letE h1 h2
      exact ⟨_, _, by simpa [ext, d, k, List.append_nil] using hfull.2 _ (le_refl _)⟩
  · have hok := hidxSpec (ofDyadicIdx i)
    simp only [okDef, Bool.and_eq_true, Bool.not_eq_true'] at hok
    refine ⟨by simp [d], ?_⟩
    dsimp only [d]; rw [decodeCNF_encodeCNF]
    exact hok.2

/-! ## Section 4: `P`-Uniform Hardness Implies Refuters & `P`-Printable Hard Instances -/

/-- A `P`-printable infinite family of hard instances for a decider `M` against `L`: a `PolyFn`
generator mapping `1^m` to an input `x` of length `≥ m` where `M x ≠ L x`. -/
def HasPPrintableHardInstances (M L : Lang) : Prop :=
  ∃ gen : Word → Word, PolyFn gen ∧
    ∀ m : Nat, m ≤ (gen (tallyWord m)).length ∧ M (gen (tallyWord m)) ≠ L (gen (tallyWord m))

/-- A polynomial-time refuter for a language `L` against every clocked `P`-machine `M_i`:
a single `PolyFn` mapping `(desc_i, 1^m)` to an explicit counterexample `x` with `m ≤ |x|`
and `clockedPRun i x ≠ L x`. -/
def HasPRefuter (L : Lang) : Prop := IsPInfUniformlyHard L

/-- **Downey–Fortnow / Kabanets–Gutfreund–Shaltiel–Ta-Shma Refuter Bridge
(`df98_p_finder_for_sat_implies_refuter_and_p_printable`):**
If `satCNFLang` admits a polynomial-time infinitely-many-lengths witness finder
(`IsPInfUniformlyHard satCNFLang`), then `satCNFLang` has a uniform `P`-time refuter and every `InP`
decider `M` admits a `P`-printable infinite family of hard `SAT` counterexamples. -/
theorem df98_p_finder_for_sat_implies_refuter_and_p_printable
    (hPInf : IsPInfUniformlyHard satCNFLang) :
    HasPRefuter satCNFLang ∧
      ∀ M : Lang, InP M → HasPPrintableHardInstances M satCNFLang := by
  refine ⟨hPInf, fun M hM => ?_⟩
  rcases (inP_iff_exists_clockedP M).mp hM with ⟨i, hi⟩
  rcases hPInf with ⟨g, hgP, hdef⟩
  have hpair : PolyFn (fun u => pairWord (ofDyadicIdx i) u) := by
    refine ⟨.binary .pairW (.const (ofDyadicIdx i)) (.var 0),
      (PolyBound.linear 4).add (PolyBound.const (4 * (ofDyadicIdx i).length + 16)), rfl, fun u => ?_⟩
    have hEt := evalTo_binary (op := .pairW) (evalTo_const emptyOracle [u] (ofDyadicIdx i))
      (evalTo_var emptyOracle [u] 0)
    refine evalTo_bound_elim (evalTo_congr_qs (qs' := []) hEt (by simp)) ?_
    have ha := PolyBound.add_le (PolyBound.linear 4)
      (PolyBound.const (4 * (ofDyadicIdx i).length + 16)) u.length
    have hlin : 4 * (u.length + 1) ≤ (PolyBound.linear 4).eval u.length := by
      simp [PolyBound.linear, PolyBound.eval]
    have hc := PolyBound.le_const (4 * (ofDyadicIdx i).length + 16) u.length
    simp only [binOpCost, List.getD_cons_zero]
    omega
  refine ⟨fun u => g (pairWord (ofDyadicIdx i) u), polyFn_comp hgP hpair, fun m => ?_⟩
  rcases hdef i m with ⟨hlen, hne⟩
  exact ⟨hlen, by rw [← hi]; exact hne⟩

end PNP.DF98UniformHardnessEquivAndSeparationCore

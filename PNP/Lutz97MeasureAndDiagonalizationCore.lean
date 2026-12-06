/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.Lutz97ExtendedLownessCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lutz (1997) Extended Lowness Completions, Resource-Bounded Measure Zero, and Diagonalization

This module completes the unconditional extended-lowness inclusions for census-sparse,
tally, sparse `NP`, and `P/poly` languages, and establishes the resource-bounded
measure-zero and diagonalization theorems of Jack H. Lutz (1997),
*"Observations on Measure and Lowness for $\Delta_2^P$"*, *Theory of Computing Systems*
**30**(4):429–442 (`doi:10.1007/s002240000060`; preliminary version in *13th STACS '96*,
LNCS 1046, pp. 87–97, `doi:10.1007/3-540-60922-9_8`):

1. **Extended Lowness for Census-Sparse, Tally, Sparse `NP`, and `P/poly`:**
   `lutz97_census_sparse_subset_el2`, `lutz97_tally_subset_el2`,
   `lutz97_sparse_inter_inNP_subset_L2`, `lutz97_ppoly_subset_el3`, and
   `lutz97_sparse_subset_el3`.
2. **Sparse and Tally `p`-Measure Zero:**
   `lutz97_sparse_has_p_measure_zero` and `lutz97_tally_has_p_measure_zero` via the
   exact rational martingale `d(w) = 3^{w.count false} / 2^{|w|}`.
3. **Universal Finite-Tail Martingale Mixture & `P` / `Δ_2^P` Measure Zero:**
   `mixMart`, `lutz97_p_has_p_measure_zero`, `lutz97_p_has_e_measure_zero`, and
   `lutz97_delta2p_has_delta2p_measure_zero`.
4. **Block-Averaging Advice Martingales (`P/linear`, `P/log`, `P/poly`):**
   `InPPolyBound`, `lutz97_plinear_has_p_measure_zero`, `lutz97_plog_has_p_measure_zero`,
   `lutz97_ppoly_bound_has_p2_measure_zero`, and `lutz97_ppoly_has_e_measure_zero`.
5. **Greedy Martingale Diagonalization & `p`-Randomness Consequences:**
   `lutz97_e_not_p_measure_zero`, `lutz97_esat_not_delta2_measure_zero`,
   `lutz97_exp_not_p2_measure_zero`, `lutz97_prandom_consequences`,
   `lutz97_p_measure_np_nonzero_consequences`,
   `lutz97_p2_measure_np_nonzero_not_ppoly_bound`,
   `lutz97_e_measure_np_nonzero_not_ppoly`, and
   `lutz97_ppoly_p_measure_zero_iff_no_nonnegligible_subset`.
-/

namespace PNP.Lutz97

/-!
## 1. Census-Sparse `⊆ EL_2`, `TALLY ⊆ EL_2`, `SPARSE ∩ NP ⊆ L_2`, and `P/poly ⊆ EL_3`

We build reusable oracle-free table-membership and advice-lookup simulators and prove
their evaluation bounds parametrically over opaque `PolyBound` parameters.
-/

private def csMaxLenB : PolyBound := (PolyBound.linear 4).add (PolyBound.const 2)

/-- Oracle-query program testing whether the queried word belongs to a context list of words. -/
private def listMemQueryProg : LutzProg :=
  .comp (.mkPair (.prim .snd) (.prim .fst)) (.prim .listMem)

private theorem isOracleFree_listMemQueryProg : isOracleFree listMemQueryProg = true := rfl

private theorem eval_listMemQueryProg (O : Word → Option Bool) (S : List Word) (q : Word) :
    ∃ r, evalProg O (2 * valSize (.list (S.reverse.map LutzVal.word)) + 4 * q.length + 12)
      listMemQueryProg (.pair (.list (S.reverse.map LutzVal.word)) (.word q)) =
      some (.done (.bool (decide (q ∈ S))), r) := by
  have h1 := evalProg_prim_spec O .snd (.pair (.list (S.reverse.map LutzVal.word)) (.word q))
  have h2 := evalProg_prim_spec O .fst (.pair (.list (S.reverse.map LutzVal.word)) (.word q))
  simp only [evalPrim] at h1 h2
  obtain ⟨rm, hm⟩ := evalProg_binPrim_spec (op := .listMem) h1 h2
  have hmem : (LutzVal.word q ∈ S.reverse.map LutzVal.word) ↔ q ∈ S := by
    simp [List.mem_reverse]
  simp only [evalPrim, hmem] at hm
  exact ⟨_, by
    dsimp only [listMemQueryProg]
    exact evalProg_mono (g₂ := 2 * valSize (.list (S.reverse.map LutzVal.word)) + 4 * q.length + 12)
      (by simp only [valSize]; omega) hm⟩

/-- Oracle-free inner verifier for `lutz97_census_sparse_subset_el2`. -/
private def csInnerVerProg (V : LutzProg) (tV w₂B : PolyBound) : LutzProg :=
  let arg : LutzProg := .prim .fstWordOp
  let w₂P : LutzProg := .prim .sndWordOp
  let xw₁ : LutzProg := .comp arg (.prim .fstWordOp)
  let sCh : LutzProg := .comp arg (.prim .sndWordOp)
  let okW₂ : LutzProg := .comp (.mkPair (.comp w₂P (.prim .wordLen))
    (.comp (.comp xw₁ (.prim .wordLen)) (polyEvalProg w₂B))) (.prim .natLe)
  let sLst : LutzProg := .comp sCh unpackWordChainProg
  let inpV : LutzProg := .comp (.mkPair xw₁ w₂P) (.prim .pairWordOp)
  let budV : LutzProg := .comp (.comp inpV (.prim .wordLen)) (polyEvalProg tV)
  let simIn : LutzProg := .mkPair sLst (.mkPair (.constVal (.nat (encodeProg V))) (.mkPair inpV budV))
  let simOut : LutzProg := .comp simIn (simWithOracleProg listMemQueryProg)
  let isAcc : LutzProg := .comp (.mkPair simOut (.constVal (.list [.pair (.nat 1) (.bool true)])))
    (.prim .listMem)
  .ite okW₂ isAcc (.constVal (.bool false))

private theorem isOracleFree_csInnerVerProg (V : LutzProg) (tV w₂B : PolyBound) :
    isOracleFree (csInnerVerProg V tV w₂B) = true := by
  simp only [csInnerVerProg, isOracleFree, isOracleFree_polyEvalProg, isOracleFree_unpackWordChainProg,
    isOracleFree_simWithOracleProg isOracleFree_listMemQueryProg, Bool.and_self]

private def csInnerTMax (V : LutzProg) (tV : PolyBound) : PolyBound :=
  ((tV.comp csMaxLenB).add (PolyBound.linear 8)).add
    (PolyBound.const (valSize (.nat (encodeProg V)) + 10))

private def csInnerBud (V : LutzProg) (tV w₂B : PolyBound) : PolyBound :=
  let tMax := csInnerTMax V tV
  let C0 := 4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
    16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800
  (((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).add
    ((PolyBound.const C0).mul
      ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).mul
    (PolyBound.const 20)

private theorem csInnerBud_ge (V : LutzProg) (tV w₂B : PolyBound) (n : ℕ) :
    let T := (csInnerTMax V tV).eval n
    let Z3 := (n + 1) ^ 3
    let C0 := 4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
      16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800
    20 * (400 * T ^ 3 + C0 * (8 * Z3)) ≤ (csInnerBud V tV w₂B).eval n := by
  dsimp only [csInnerBud]
  set tMax := csInnerTMax V tV
  set T := tMax.eval n
  set Z3 := (n + 1) ^ 3
  set C0 := 4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
    16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800
  have hm1 := (((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).add
    ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval_mul (PolyBound.const 20) n
  have ha := ((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).le_add
    ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2)))) n
  have hmt := (PolyBound.const 400).eval_mul (tMax.mul (tMax.mul tMax)) n
  have hmt2 := tMax.eval_mul (tMax.mul tMax) n
  have hmt3 := tMax.eval_mul tMax n
  have hmc := (PolyBound.const C0).eval_mul ((PolyBound.linear 2).mul
    ((PolyBound.linear 2).mul (PolyBound.linear 2))) n
  have hml2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) n
  have hml3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) n
  have hc20 : (PolyBound.const 20).eval n = 20 := by simp [PolyBound.const, PolyBound.eval]
  have hc400 : (PolyBound.const 400).eval n = 400 := by simp [PolyBound.const, PolyBound.eval]
  have hcC0 : (PolyBound.const C0).eval n = C0 := by simp [PolyBound.const, PolyBound.eval]
  have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have ht3 : ((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).eval n = 400 * T ^ 3 := by
    rw [← hmt, hc400, ← hmt2, ← hmt3]; dsimp only [T]; ring
  have hc3 : ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2)))).eval n = C0 * (8 * Z3) := by
    rw [← hmc, hcC0, ← hml2, ← hml3, hl2]; dsimp only [Z3]; ring
  have hsum : 400 * T ^ 3 + C0 * (8 * Z3) ≤
      (((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).add
        ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
          ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval n := by
    rw [← ht3, ← hc3]; exact ha
  rw [← hm1, hc20]
  have hcomm : 20 * (400 * T ^ 3 + C0 * (8 * Z3)) = (400 * T ^ 3 + C0 * (8 * Z3)) * 20 :=
    Nat.mul_comm _ _
  rw [hcomm]; exact Nat.mul_le_mul_right 20 hsum

private def evalAcceptsBool (r : Option (EvalRes × ℕ)) : Bool :=
  match r with
  | some (.done (.bool true), _) => true
  | _ => false

private theorem csInner_sim_arith {V_S V_c V_a V_b bud T : ℕ}
    (h1 : V_S ≤ T) (h2 : V_a + bud + 6 ≤ T) (h3 : bud + V_c + 10 ≤ T) (h4 : V_b ≤ bud + 1)
    (hT : 10 ≤ T) :
    (bud + 2) * ((2 * V_S + 4 * (V_a + bud) + 12) + 12 * bud +
      100 * (V_S + V_c + V_a + V_b + (bud + 1) * (V_a + bud + 6)) + 240) ≤ 300 * T ^ 3 := by
  have hT2 : T ≤ T ^ 2 := Nat.le_self_pow (by decide) _
  have h4T : 4 * T ≤ T ^ 2 := by nlinarith
  have hmul : (bud + 1) * (V_a + bud + 6) ≤ T * T := Nat.mul_le_mul (by omega) h2
  have hsq : T * T = T ^ 2 := (sq T).symm
  have hS : V_S + V_c + V_a + V_b + (bud + 1) * (V_a + bud + 6) ≤ 2 * T ^ 2 := by omega
  have hinner : 2 * V_S + 4 * (V_a + bud) + 12 + 12 * bud +
      100 * (V_S + V_c + V_a + V_b + (bud + 1) * (V_a + bud + 6)) + 240 ≤ 300 * T ^ 2 := by omega
  have hprod := Nat.mul_le_mul (show bud + 2 ≤ T by omega) hinner
  have hcube : T * (300 * T ^ 2) = 300 * T ^ 3 := by ring
  omega

private def csInnerIsAccProg (V : LutzProg) (tV : PolyBound) : LutzProg :=
  let arg : LutzProg := .prim .fstWordOp
  let w₂P : LutzProg := .prim .sndWordOp
  let xw₁ : LutzProg := .comp arg (.prim .fstWordOp)
  let sCh : LutzProg := .comp arg (.prim .sndWordOp)
  let sLst : LutzProg := .comp sCh unpackWordChainProg
  let inpV : LutzProg := .comp (.mkPair xw₁ w₂P) (.prim .pairWordOp)
  let budV : LutzProg := .comp (.comp inpV (.prim .wordLen)) (polyEvalProg tV)
  let simIn : LutzProg := .mkPair sLst (.mkPair (.constVal (.nat (encodeProg V))) (.mkPair inpV budV))
  .comp (.mkPair (.comp simIn (simWithOracleProg listMemQueryProg))
    (.constVal (.list [.pair (.nat 1) (.bool true)]))) (.prim .listMem)

private theorem eval_csInnerIsAccProg (V : LutzProg) (tV w₂B : PolyBound) (xw₁ sCh w₂ : Word) :
    let z := pairWord (pairWord xw₁ sCh) w₂
    let S := decodeWordChain sCh
    let memO : Oracle := fun q => decide (q ∈ S)
    ∃ r, evalProg (totalOracle emptyOracle) ((csInnerBud V tV w₂B).eval z.length / 2)
      (csInnerIsAccProg V tV) (.word z) =
      some (.done (.bool (evalAcceptsBool (evalProg (totalOracle memO)
        (tV.eval (pairWord xw₁ w₂).length) V (.word (pairWord xw₁ w₂))))), r) := by
  dsimp only
  set z := pairWord (pairWord xw₁ sCh) w₂
  set S := decodeWordChain sCh
  let memO : Oracle := fun q => decide (q ∈ S)
  let O := totalOracle emptyOracle
  have hargl : (pairWord xw₁ sCh).length ≤ z.length := by simpa [z] using fstWord_length_le z
  have hw₂l : w₂.length ≤ z.length := by simpa [z] using sndWord_length_le z
  have hxw₁l : xw₁.length ≤ z.length :=
    (show xw₁.length ≤ (pairWord xw₁ sCh).length by simpa using fstWord_length_le (pairWord xw₁ sCh)).trans hargl
  have hsChl : sCh.length ≤ z.length :=
    (show sCh.length ≤ (pairWord xw₁ sCh).length by simpa using sndWord_length_le (pairWord xw₁ sCh)).trans hargl
  have hinpl : (pairWord xw₁ w₂).length ≤ 3 * z.length + 1 := by simp [pairWord_length]; omega
  have hinp_max : (pairWord xw₁ w₂).length ≤ csMaxLenB.eval z.length := by
    have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) z.length
    have hl4 : (PolyBound.linear 4).eval z.length = 4 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [csMaxLenB]; omega
  set bud := tV.eval (pairWord xw₁ w₂).length
  set T := (csInnerTMax V tV).eval z.length
  set Z3 := (z.length + 1) ^ 3
  set Btot := (csInnerBud V tV w₂B).eval z.length
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hT_bud : bud + 8 * (z.length + 1) + valSize (.nat (encodeProg V)) + 10 ≤ T := by
    have ha1 := ((tV.comp csMaxLenB).add (PolyBound.linear 8)).le_add
      (PolyBound.const (valSize (.nat (encodeProg V)) + 10)) z.length
    have ha2 := (tV.comp csMaxLenB).le_add (PolyBound.linear 8) z.length
    have hc := (tV.eval_mono hinp_max).trans (tV.le_comp csMaxLenB z.length)
    have hl8 : (PolyBound.linear 8).eval z.length = 8 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hcv : (PolyBound.const (valSize (.nat (encodeProg V)) + 10)).eval z.length =
        valSize (.nat (encodeProg V)) + 10 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [T, csInnerTMax, bud]; omega
  have hbud_ge : 20 * (400 * T ^ 3 +
      (4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
        16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800) * (8 * Z3)) ≤ Btot :=
    csInnerBud_ge V tV w₂B z.length
  have hC0_exp : (4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
      16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800) * (8 * Z3) =
      4 * (tV.k + 2) ^ 2 * (8 * Z3) + 4 * (w₂B.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) * (8 * Z3) + 800 * (8 * Z3) := by ring
  rw [hC0_exp] at hbud_ge
  have harg := evalProg_prim_spec O .fstWordOp (.word z)
  have hw₂ := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim, z, fstWord_pairWord, sndWord_pairWord] at harg hw₂
  obtain ⟨rxw₁, hxw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) harg
  obtain ⟨rsCh, hsCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) harg
  simp only [evalPrim, fstWord_pairWord, sndWord_pairWord] at hxw₁ hsCh
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O sCh
  obtain ⟨rsl, hsl⟩ := evalProg_comp_spec hsCh hunp
  obtain ⟨rinp, hinp⟩ := evalProg_binPrim_spec (op := .pairWordOp) hxw₁ hw₂
  simp only [evalPrim] at hinp
  obtain ⟨rinpl, hinpl'⟩ := evalProg_unPrim_spec (op := .wordLen) hinp
  simp only [evalPrim] at hinpl'
  obtain ⟨rtv, htv⟩ := evalProg_polyEval_comp tV hinpl hinpl'
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hinp htv
  have hcd := evalProg_constVal_spec O (.nat (encodeProg V)) (.word z)
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hcd hm1
  obtain ⟨rm3, hm3⟩ := evalProg_mkPair_spec hsl hm2
  have hval_S : valSize (.list (S.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le sCh).trans (by omega)
  have hQ : ∀ q : Word, q.length < valSize (.word (pairWord xw₁ w₂)) + bud →
      ∃ r, evalProg O (2 * valSize (.list (S.reverse.map LutzVal.word)) +
        4 * (valSize (.word (pairWord xw₁ w₂)) + bud) + 12)
        listMemQueryProg (.pair (.list (S.reverse.map LutzVal.word)) (.word q)) =
        some (.done (.bool (memO q)), r) := by
    intro q hqlt
    obtain ⟨rq, hq⟩ := eval_listMemQueryProg O S q
    exact ⟨_, evalProg_mono (g₂ := 2 * valSize (.list (S.reverse.map LutzVal.word)) +
      4 * (valSize (.word (pairWord xw₁ w₂)) + bud) + 12) (by omega) hq⟩
  have hlog_inpl : Nat.log2 (pairWord xw₁ w₂).length ≤ 3 * z.length + 1 :=
    (Nat.log2_le_self _).trans hinpl
  have hlog_bud : Nat.log2 bud ≤ tV.k * (3 * z.length + 3) + Nat.log2 tV.c + 1 := by
    have h1 := log2_polyEval_le tV (pairWord xw₁ w₂).length
    have h2 := Nat.mul_le_mul_left tV.k (show (pairWord xw₁ w₂).length + 2 ≤ 3 * z.length + 3 by omega)
    dsimp only [bud]; omega
  have htv_b1 : (tV.k + 2) ^ 2 * (3 * z.length + 1 + 12) ≤ (tV.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have htv_b2 : tV.k * (3 * z.length + 3) ≤ (tV.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have htv_4 : 4 * (tV.k + 2) ^ 2 * (8 * Z3) =
      (tV.k + 2) ^ 2 * (16 * Z3) + 2 * ((tV.k + 2) ^ 2 * (8 * Z3)) := by ring
  have htv_c : 16 * (Nat.log2 tV.c + 4) ≤ 16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) * (8 * Z3) := by
    have h1 := Nat.le_mul_of_pos_right (16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8)) (show 0 < 8 * Z3 by omega)
    omega
  have hsq_sCh : (sCh.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hT_le_T3 : T ≤ T ^ 3 := Nat.le_self_pow (by decide) _
  have hV_a : valSize (.word (pairWord xw₁ w₂)) = (pairWord xw₁ w₂).length + 1 := rfl
  have hV_b : valSize (.nat bud) ≤ bud + 1 := by
    have : Nat.log2 bud ≤ bud := Nat.log2_le_self _; change Nat.log2 bud + 1 ≤ bud + 1; omega
  have hsim_prod := csInner_sim_arith (V_S := valSize (.list (S.reverse.map LutzVal.word)))
    (V_c := valSize (.nat (encodeProg V))) (V_a := valSize (.word (pairWord xw₁ w₂)))
    (V_b := valSize (.nat bud)) (bud := bud) (T := T)
    (by omega) (by omega) (by omega) hV_b (by omega)
  have hBtot_div5 : 400 * T ^ 3 + 4 * (tV.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) * (8 * Z3) + 800 * (8 * Z3) ≤ Btot / 5 := by omega
  have hB_big : z.length + 100 ≤ Btot / 5 := by omega
  have hdiv2 : Btot / 5 + Btot / 5 + z.length + 20 ≤ Btot / 2 := by omega
  -- Now invoke `eval_simWithOracleProg` AFTER all pure-`Nat` bounds are settled:
  obtain ⟨rsim, hsim⟩ := eval_simWithOracleProg (A := memO) (Q := listMemQueryProg)
    (ctx := .list (S.reverse.map LutzVal.word)) (av := .word (pairWord xw₁ w₂))
    (code := encodeProg V) (bud := bud) hQ
  simp only [decodeProg_encodeProg] at hsim
  obtain ⟨rc, hc⟩ := evalProg_comp_spec hm3 hsim
  set simRes : LutzVal :=
    match evalProg (totalOracle memO) bud V (.word (pairWord xw₁ w₂)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  change evalProg O _ _ (.word z) = some (.done simRes, rc) at hc
  let sLstP : LutzProg := .comp (.comp (.prim .fstWordOp) (.prim .sndWordOp)) unpackWordChainProg
  let inpVP : LutzProg := .comp (.mkPair (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .sndWordOp))
    (.prim .pairWordOp)
  let budVP : LutzProg := .comp (.comp inpVP (.prim .wordLen)) (polyEvalProg tV)
  let simInP : LutzProg := .mkPair sLstP (.mkPair (.constVal (.nat (encodeProg V))) (.mkPair inpVP budVP))
  have hc_m : ∃ r, evalProg O (Btot / 5)
      (.comp simInP (simWithOracleProg listMemQueryProg)) (.word z) = some (.done simRes, r) :=
    ⟨_, evalProg_mono (g₂ := Btot / 5) (by
      have hvp1 : valSize (.pair (.nat (encodeProg V)) (.pair (.word (pairWord xw₁ w₂)) (.nat bud))) =
          valSize (.nat (encodeProg V)) + (valSize (.word (pairWord xw₁ w₂)) + valSize (.nat bud) + 1) + 1 := rfl
      have hvp2 : valSize (.pair (.list (S.reverse.map LutzVal.word))
          (.pair (.nat (encodeProg V)) (.pair (.word (pairWord xw₁ w₂)) (.nat bud)))) =
          valSize (.list (S.reverse.map LutzVal.word)) +
          (valSize (.nat (encodeProg V)) + (valSize (.word (pairWord xw₁ w₂)) + valSize (.nat bud) + 1) + 1) + 1 := rfl
      have hvp2' : valSize (.pair (.list ((decodeWordChain sCh).reverse.map LutzVal.word))
          (.pair (.nat (encodeProg V)) (.pair (.word (pairWord xw₁ w₂)) (.nat bud)))) =
          valSize (.list ((decodeWordChain sCh).reverse.map LutzVal.word)) +
          (valSize (.nat (encodeProg V)) + (valSize (.word (pairWord xw₁ w₂)) + valSize (.nat bud) + 1) + 1) + 1 := rfl
      have hvp3 : valSize (.pair (.word (pairWord xw₁ w₂)) (.nat bud)) =
          valSize (.word (pairWord xw₁ w₂)) + valSize (.nat bud) + 1 := rfl
      have hvz : valSize (.word z) = z.length + 1 := rfl
      have hvarg : valSize (.word (pairWord xw₁ sCh)) = (pairWord xw₁ sCh).length + 1 := rfl
      have hvw₂ : valSize (.word w₂) = w₂.length + 1 := rfl
      have hvxw₁ : valSize (.word xw₁) = xw₁.length + 1 := rfl
      have hvsCh : valSize (.word sCh) = sCh.length + 1 := rfl
      have hvinpl : valSize (.nat (pairWord xw₁ w₂).length) = Nat.log2 (pairWord xw₁ w₂).length + 1 := rfl
      have hvbud : valSize (.nat bud) = Nat.log2 bud + 1 := rfl
      dsimp only [S] at hval_S hsim_prod hvp2
      try rw [hvp2']
      try rw [hvp2]
      try rw [hvp1]
      try rw [hvp3]
      try rw [hvz]
      try rw [hvarg]
      try rw [hvw₂]
      try rw [hvxw₁]
      try rw [hvsCh]
      try rw [hvinpl]
      linarith only [hBtot_div5, hsim_prod, hval_S, hT_bud, hT_le_T3, hsq_sCh, hZ2, hZ1,
        hargl, hw₂l, hxw₁l, hsChl, hinpl, hlog_inpl, htv_b1, htv_4, htv_c,
        hV_a, hV_b, Nat.zero_le z.length, Nat.zero_le bud, Nat.zero_le (T ^ 3),
        Nat.zero_le (valSize (.nat (encodeProg V))),
        Nat.zero_le (valSize (.list ((decodeWordChain sCh).reverse.map LutzVal.word))),
        Nat.zero_le (valSize (.nat bud)),
        Nat.zero_le ((tV.k + 2) ^ 2 * (8 * Z3)),
        Nat.zero_le (Nat.log2 tV.c), Nat.zero_le (Nat.log2 w₂B.c)]) hc⟩
  obtain ⟨rc', hc'⟩ := hc_m
  have hsim_sz : valSize simRes ≤ Btot / 5 + z.length + 1 := by
    have h1 := evalProg_done_size_le hc'
    have h2 : valSize (.word z) = z.length + 1 := rfl
    have hsub : Btot / 5 - rc' ≤ Btot / 5 := Nat.sub_le _ _
    linarith only [h1, h2, hsub]
  have hlst := evalProg_constVal_spec O (.list [.pair (.nat 1) (.bool true)]) (.word z)
  obtain ⟨racc, hacc⟩ := evalProg_binPrim_spec (op := .listMem) hc' hlst
  have hl1 : Nat.log2 1 = 0 := by decide
  have hacc_eq : evalPrim .listMem (.pair simRes (.list [.pair (.nat 1) (.bool true)])) =
      .bool (evalAcceptsBool (evalProg (totalOracle memO) bud V (.word (pairWord xw₁ w₂)))) := by
    simp only [evalPrim, List.mem_singleton, simRes, evalAcceptsBool]
    cases evalProg (totalOracle memO) bud V (.word (pairWord xw₁ w₂)) with
    | none => decide
    | some p =>
      rcases p with ⟨res, _⟩
      cases res with
      | need _ => simp
      | done val =>
        cases val with
        | bool b => cases b <;> rfl
        | _ => simp
  rw [hacc_eq] at hacc
  exact ⟨_, by
    dsimp only [csInnerIsAccProg]
    exact evalProg_mono (g₂ := Btot / 2) (by
      have hvl : valSize (.list [.pair (.nat 1) (.bool true)]) = 5 := by
        simp [valSize, valSize.valSizeList, hl1]
      have hvb : valSize (.bool (evalAcceptsBool (evalProg (totalOracle memO) bud V
          (.word (pairWord xw₁ w₂))))) = 1 := rfl
      rw [hvl, hvb]
      linarith only [hsim_sz, hdiv2]) hacc⟩

private theorem eval_csInnerVerProg (V : LutzProg) (tV w₂B : PolyBound) (xw₁ sCh w₂ : Word) :
    let z := pairWord (pairWord xw₁ sCh) w₂
    let S := decodeWordChain sCh
    let memO : Oracle := fun q => decide (q ∈ S)
    ∃ r, evalProg (totalOracle emptyOracle) ((csInnerBud V tV w₂B).eval z.length)
      (csInnerVerProg V tV w₂B) (.word z) =
      some (.done (.bool (decide (w₂.length ≤ w₂B.eval xw₁.length) &&
        evalAcceptsBool (evalProg (totalOracle memO) (tV.eval (pairWord xw₁ w₂).length) V
          (.word (pairWord xw₁ w₂))))), r) := by
  dsimp only
  set z := pairWord (pairWord xw₁ sCh) w₂
  set T := (csInnerTMax V tV).eval z.length
  set Z3 := (z.length + 1) ^ 3
  set Btot := (csInnerBud V tV w₂B).eval z.length
  let O := totalOracle emptyOracle
  have hargl : (pairWord xw₁ sCh).length ≤ z.length := by simpa [z] using fstWord_length_le z
  have hw₂l : w₂.length ≤ z.length := by simpa [z] using sndWord_length_le z
  have hxw₁l : xw₁.length ≤ z.length :=
    (show xw₁.length ≤ (pairWord xw₁ sCh).length by simpa using fstWord_length_le (pairWord xw₁ sCh)).trans hargl
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hbud_ge : 20 * (400 * T ^ 3 +
      (4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
        16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800) * (8 * Z3)) ≤ Btot :=
    csInnerBud_ge V tV w₂B z.length
  have hC0_exp : (4 * (tV.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 +
      16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) + 800) * (8 * Z3) =
      4 * (tV.k + 2) ^ 2 * (8 * Z3) + 4 * (w₂B.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) * (8 * Z3) + 800 * (8 * Z3) := by ring
  rw [hC0_exp] at hbud_ge
  have harg := evalProg_prim_spec O .fstWordOp (.word z)
  have hw₂ := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim, z, fstWord_pairWord, sndWord_pairWord] at harg hw₂
  obtain ⟨rxw₁, hxw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) harg
  simp only [evalPrim, fstWord_pairWord] at hxw₁
  obtain ⟨rw₂l, hw₂l'⟩ := evalProg_unPrim_spec (op := .wordLen) hw₂
  obtain ⟨rxw₁l, hxw₁l'⟩ := evalProg_unPrim_spec (op := .wordLen) hxw₁
  simp only [evalPrim] at hw₂l' hxw₁l'
  obtain ⟨rwb, hwb⟩ := evalProg_polyEval_comp w₂B hxw₁l hxw₁l'
  obtain ⟨rok, hok⟩ := evalProg_binPrim_spec (op := .natLe) hw₂l' hwb
  simp only [evalPrim] at hok
  have hlogw₂ : Nat.log2 w₂.length ≤ z.length := (Nat.log2_le_self _).trans hw₂l
  have hlogxw₁ : Nat.log2 xw₁.length ≤ z.length := (Nat.log2_le_self _).trans hxw₁l
  have hlogwb : Nat.log2 (w₂B.eval xw₁.length) ≤ w₂B.k * (z.length + 2) + Nat.log2 w₂B.c + 1 := by
    have h1 := log2_polyEval_le w₂B xw₁.length
    have h2 := Nat.mul_le_mul_left w₂B.k (show xw₁.length + 2 ≤ z.length + 2 by omega)
    omega
  have hwb_b1 : (w₂B.k + 2) ^ 2 * (z.length + 12) ≤ (w₂B.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb_b2 : w₂B.k * (z.length + 2) ≤ (w₂B.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hwb_c : 16 * (Nat.log2 w₂B.c + 4) ≤ 16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8) * (8 * Z3) := by
    have h1 := Nat.le_mul_of_pos_right (16 * (Nat.log2 tV.c + Nat.log2 w₂B.c + 8)) (show 0 < 8 * Z3 by omega)
    omega
  have hwb_4 : 4 * (w₂B.k + 2) ^ 2 * (8 * Z3) =
      (w₂B.k + 2) ^ 2 * (16 * Z3) + 2 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hok_m : ∃ r, evalProg O (Btot / 10)
      (.comp (.mkPair (.comp (.prim .sndWordOp) (.prim .wordLen))
        (.comp (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .wordLen)) (polyEvalProg w₂B)))
        (.prim .natLe)) (.word z) = some (.done (.bool (decide (w₂.length ≤ w₂B.eval xw₁.length))), r) :=
    ⟨_, evalProg_mono (g₂ := Btot / 10) (by simp only [valSize]; omega) hok⟩
  obtain ⟨rok', hok'⟩ := hok_m
  have hfc := evalProg_constVal_spec O (.bool false) (.word z)
  by_cases hwok : w₂.length ≤ w₂B.eval xw₁.length
  · simp only [hwok, decide_true, Bool.true_and] at hok' ⊢
    obtain ⟨racc, hacc⟩ := eval_csInnerIsAccProg V tV w₂B xw₁ sCh w₂
    change evalProg O (Btot / 2) _ _ = _ at hacc
    obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok' hacc
    exact ⟨_, by
      dsimp only [csInnerVerProg]
      exact evalProg_mono (g₂ := Btot) (by omega) hi⟩
  · simp only [hwok, decide_false, Bool.false_and] at hok' ⊢
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := csInnerIsAccProg V tV) hok' hfc
    exact ⟨_, by
      dsimp only [csInnerVerProg]
      exact evalProg_mono (g₂ := Btot) (by simp only [valSize]; omega) hi⟩

/-- Helper entry checker for `lutz97_census_sparse_subset_el2`: given `.pair (.nat m) (.word s)`,
checks `|s| ≤ m` and `joinOracle A satOracle (false :: s) = true` (i.e., `A s = true`). -/
private def csMemEntryProg : LutzProg :=
  let mP : LutzProg := .prim .fst
  let sP : LutzProg := .prim .snd
  let okLen : LutzProg := .comp (.mkPair (.comp sP (.prim .wordLen)) mP) (.prim .natLe)
  let qA : LutzProg := .comp (.comp (.mkPair (.constVal (.bool false)) sP) (.prim .wordCons)) .query
  .ite okLen qA (.constVal (.bool false))

private theorem eval_csMemEntryProg (A : Oracle) (m n : ℕ) (s : Word)
    (hlogm : Nat.log2 m ≤ n) (hsl : s.length ≤ n) :
    ∃ r, evalProg (totalOracle (joinOracle A satOracle)) (8 * n + 30) csMemEntryProg
      (.pair (.nat m) (.word s)) = some (.done (.bool (decide (s.length ≤ m) && A s)), r) := by
  let O := totalOracle (joinOracle A satOracle)
  have hm := evalProg_prim_spec O .fst (.pair (.nat m) (.word s))
  have hs := evalProg_prim_spec O .snd (.pair (.nat m) (.word s))
  simp only [evalPrim] at hm hs
  obtain ⟨rsl, hsl'⟩ := evalProg_unPrim_spec (op := .wordLen) hs
  obtain ⟨rok, hok⟩ := evalProg_binPrim_spec (op := .natLe) (by simpa [evalPrim] using hsl') hm
  simp only [evalPrim] at hok
  have hlogs : Nat.log2 s.length ≤ n := (Nat.log2_le_self _).trans hsl
  by_cases hle : s.length ≤ m
  · simp only [hle, decide_true, Bool.true_and] at hok ⊢
    have hfc := evalProg_constVal_spec O (.bool false) (.pair (.nat m) (.word s))
    obtain ⟨rc, hc⟩ := evalProg_binPrim_spec (op := .wordCons) hfc hs
    simp only [evalPrim] at hc
    have hq0 := evalProg_query_spec (joinOracle A satOracle) (false :: s)
    obtain ⟨rq, hq⟩ := evalProg_comp_spec hc hq0
    simp only [joinOracle] at hq
    obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok hq
    exact ⟨_, by
      dsimp only [csMemEntryProg]
      exact evalProg_mono (g₂ := 8 * n + 30)
        (by simp only [valSize, List.length_cons]; omega) hi⟩
  · simp only [hle, decide_false, Bool.false_and] at hok ⊢
    have hfc := evalProg_constVal_spec O (.bool false) (.pair (.nat m) (.word s))
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
      (T := .comp (.comp (.mkPair (.constVal (.bool false)) (.prim .snd)) (.prim .wordCons)) .query) hok hfc
    exact ⟨_, by
      dsimp only [csMemEntryProg]
      exact evalProg_mono (g₂ := 8 * n + 30) (by simp only [valSize]; omega) hi⟩

/-- Top-level `NP^{A ⊕ SAT}` verifier program for `lutz97_census_sparse_subset_el2`,
parameterized over opaque `PolyBound` bounds so elaboration stays fast. -/
private def csEl2VerProg (C : LutzProg) (w₁B M innerBudB innerWitB : PolyBound) (innerCode : ℕ) :
    LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .prim .sndWordOp
  let getW₁ : LutzProg := .comp getW (.prim .fstWordOp)
  let getSCh : LutzProg := .comp getW (.prim .sndWordOp)
  let okW₁ : LutzProg := .comp (.mkPair (.comp getW₁ (.prim .wordLen))
    (.comp (.comp getX (.prim .wordLen)) (polyEvalProg w₁B))) (.prim .natLe)
  let getM : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg M)
  let getS : LutzProg := .comp getSCh unpackWordChainProg
  let getCen : LutzProg := .comp (.comp (.mkPair getM (.constVal (.bool true))) (.prim .wordReplicate)) C
  let okLen : LutzProg := .comp (.mkPair (.comp getS (.prim .listLen)) getCen) (.prim .natEq)
  let okNd : LutzProg := .comp getS (.prim .listNodup)
  let okMem : LutzProg := .comp (.mkPair getM getS) (listAllProg csMemEntryProg)
  let argSat : LutzProg := .comp (.mkPair (.comp (.mkPair getX getW₁) (.prim .pairWordOp)) getSCh)
    (.prim .pairWordOp)
  let budSat : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg innerBudB)
  let witSat : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg innerWitB)
  let qSat : LutzProg := .comp (.mkPair (.constVal (.bool true))
    (satQueryBuildProg innerCode argSat budSat witSat)) (.prim .wordCons)
  let noRef : LutzProg := .comp (.comp qSat .query) (.prim .boolNot)
  .ite okW₁ (.ite okLen (.ite okNd (.ite okMem noRef (.constVal (.bool false)))
    (.constVal (.bool false))) (.constVal (.bool false))) (.constVal (.bool false))

private def csEl2Const (w₁B M innerBudB innerWitB : PolyBound) (innerCode : ℕ) : ℕ :=
  4 * (w₁B.k + 2) ^ 2 + 4 * (M.k + 2) ^ 2 + 4 * (innerBudB.k + 2) ^ 2 + 4 * (innerWitB.k + 2) ^ 2 +
  16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) +
  60 * (natToWord innerCode).length + 2000

private def csEl2TotBud (tC w₁B M innerBudB innerWitB : PolyBound) (innerCode : ℕ) : PolyBound :=
  let polySum : PolyBound :=
    (((PolyBound.const 60).mul innerBudB).add ((PolyBound.const 60).mul innerWitB)).add
      (((PolyBound.const 60).mul M).add ((PolyBound.const 20).mul (tC.comp M)))
  let cConst := csEl2Const w₁B M innerBudB innerWitB innerCode
  (polySum.add ((PolyBound.const cConst).mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).mul
    (PolyBound.const 20)

private theorem csEl2TotBud_ge (tC w₁B M innerBudB innerWitB : PolyBound) (innerCode n : ℕ) :
    20 * (60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      20 * tC.eval (M.eval n) +
      csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * (n + 1) ^ 3)) ≤
      (csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval n := by
  dsimp only [csEl2TotBud]
  set polySum := (((PolyBound.const 60).mul innerBudB).add ((PolyBound.const 60).mul innerWitB)).add
    (((PolyBound.const 60).mul M).add ((PolyBound.const 20).mul (tC.comp M)))
  set cConst := csEl2Const w₁B M innerBudB innerWitB innerCode
  set Z3 := (n + 1) ^ 3
  have hm1 := (polySum.add ((PolyBound.const cConst).mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval_mul
    (PolyBound.const 20) n
  have ha1 := polySum.le_add ((PolyBound.const cConst).mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) n
  have ha2 := (((PolyBound.const 60).mul innerBudB).add ((PolyBound.const 60).mul innerWitB)).le_add
    (((PolyBound.const 60).mul M).add ((PolyBound.const 20).mul (tC.comp M))) n
  have ha3 := ((PolyBound.const 60).mul innerBudB).le_add ((PolyBound.const 60).mul innerWitB) n
  have ha4 := ((PolyBound.const 60).mul M).le_add ((PolyBound.const 20).mul (tC.comp M)) n
  have htc := tC.le_comp M n
  have h60a := (PolyBound.const 60).eval_mul innerBudB n
  have h60b := (PolyBound.const 60).eval_mul innerWitB n
  have h60c := (PolyBound.const 60).eval_mul M n
  have h20t := (PolyBound.const 20).eval_mul (tC.comp M) n
  have hc60 : (PolyBound.const 60).eval n = 60 := by simp [PolyBound.const, PolyBound.eval]
  have hc20 : (PolyBound.const 20).eval n = 20 := by simp [PolyBound.const, PolyBound.eval]
  have hmc := (PolyBound.const cConst).eval_mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) n
  have hml2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) n
  have hml3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) n
  have hcC : (PolyBound.const cConst).eval n = cConst := by simp [PolyBound.const, PolyBound.eval]
  have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have hcube : ((PolyBound.const cConst).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2)))).eval n = cConst * (8 * Z3) := by
    rw [← hmc, hcC, ← hml2, ← hml3, hl2]; dsimp only [Z3]; ring
  have hpsum : 60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      20 * tC.eval (M.eval n) ≤ polySum.eval n := by
    dsimp only [polySum]; rw [hc60] at h60a h60b h60c; rw [hc20] at h20t; omega
  have hsum : 60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      20 * tC.eval (M.eval n) + cConst * (8 * Z3) ≤
      (polySum.add ((PolyBound.const cConst).mul
        ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval n := by
    have h1 := Nat.add_le_add_right hpsum (cConst * (8 * Z3))
    have h2 : polySum.eval n + cConst * (8 * Z3) ≤
        (polySum.add ((PolyBound.const cConst).mul
          ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval n := by
      rw [← hcube]; exact ha1
    exact h1.trans h2
  rw [← hm1, hc20]
  have hcomm : 20 * (60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      20 * tC.eval (M.eval n) + cConst * (8 * Z3)) =
      (60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      20 * tC.eval (M.eval n) + cConst * (8 * Z3)) * 20 := Nat.mul_comm _ _
  rw [hcomm]; exact Nat.mul_le_mul_right 20 hsum

private def csEl2OkMemProg (M : PolyBound) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getSCh : LutzProg := .comp (.prim .sndWordOp) (.prim .sndWordOp)
  .comp (.mkPair (.comp (.comp getX (.prim .wordLen)) (polyEvalProg M))
    (.comp getSCh unpackWordChainProg)) (listAllProg csMemEntryProg)

private def csEl2NoRefProg (innerBudB innerWitB : PolyBound) (innerCode : ℕ) : LutzProg :=
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .prim .sndWordOp
  let getW₁ : LutzProg := .comp getW (.prim .fstWordOp)
  let getSCh : LutzProg := .comp getW (.prim .sndWordOp)
  let argSat : LutzProg := .comp (.mkPair (.comp (.mkPair getX getW₁) (.prim .pairWordOp)) getSCh)
    (.prim .pairWordOp)
  let budSat : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg innerBudB)
  let witSat : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg innerWitB)
  let qSat : LutzProg := .comp (.mkPair (.constVal (.bool true))
    (satQueryBuildProg innerCode argSat budSat witSat)) (.prim .wordCons)
  .comp (.comp qSat .query) (.prim .boolNot)

private theorem csEl2OkMem_arith {zlen Slen mk lc logm vS logAll Z3 : ℕ}
    (hZ1 : zlen + 1 ≤ Z3) (hZ2 : (zlen + 1) ^ 2 ≤ Z3)
    (hSlen : Slen ≤ zlen) (hvS : vS ≤ 2 * zlen + 2)
    (hlogm : logm ≤ mk * (zlen + 2) + lc + 1) (hlc : lc ≤ logAll) :
    let N := zlen + mk * (zlen + 2) + lc + 1
    (Slen + 1) * (8 * N + 30 + 20 * (logm + 1 + vS) + 60) +
      (mk + 2) ^ 2 * (zlen + 12) + 8 * (lc + 4) + 120 * Z3 + 20 * zlen + 20 * logm + 100 ≤
      12 * ((mk + 2) ^ 2 * (8 * Z3)) + 48 * ((logAll + 16) * (8 * Z3)) + 600 * Z3 := by
  intro N
  have hinner : 8 * N + 30 + 20 * (logm + 1 + vS) + 60 ≤
      28 * (mk * (zlen + 2)) + 28 * (lc + 1) + 48 * zlen + 160 := by
    dsimp only [N]; omega
  have hmul : (Slen + 1) * (8 * N + 30 + 20 * (logm + 1 + vS) + 60) ≤
      (zlen + 1) * (28 * (mk * (zlen + 2)) + 28 * (lc + 1) + 48 * zlen + 160) :=
    Nat.mul_le_mul (by omega) hinner
  have hM_mul : (zlen + 1) * (28 * (mk * (zlen + 2))) ≤ 4 * ((mk + 2) ^ 2 * (8 * Z3)) := by
    have h1 : 28 * mk ≤ 16 * (mk + 2) ^ 2 := by nlinarith
    have h2 : (zlen + 1) * (zlen + 2) ≤ 2 * Z3 := by nlinarith
    have h3 : (zlen + 1) * (28 * (mk * (zlen + 2))) = (28 * mk) * ((zlen + 1) * (zlen + 2)) := by ring
    have h4 := Nat.mul_le_mul h1 h2
    have h5 : (16 * (mk + 2) ^ 2) * (2 * Z3) = 4 * ((mk + 2) ^ 2 * (8 * Z3)) := by ring
    omega
  have hmem_t2 : (zlen + 1) * (28 * (lc + 1)) ≤ 16 * ((logAll + 16) * (8 * Z3)) := by
    have h1 : 28 * (lc + 1) ≤ 16 * (logAll + 16) * 2 := by omega
    have h2 := Nat.mul_le_mul (show zlen + 1 ≤ 4 * Z3 by omega) h1
    have h3 : 4 * Z3 * (16 * (logAll + 16) * 2) = 16 * ((logAll + 16) * (8 * Z3)) := by ring
    omega
  have hmem_t3 : (zlen + 1) * (48 * zlen + 160) ≤ 220 * Z3 := by nlinarith
  have hmem_exp : (zlen + 1) * (28 * (mk * (zlen + 2)) + 28 * (lc + 1) + 48 * zlen + 160) =
      (zlen + 1) * (28 * (mk * (zlen + 2))) + (zlen + 1) * (28 * (lc + 1)) +
      (zlen + 1) * (48 * zlen + 160) := by ring
  have hMb1 : (mk + 2) ^ 2 * (zlen + 12) ≤ (mk + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hMb4 : 4 * ((mk + 2) ^ 2 * (8 * Z3)) =
      (mk + 2) ^ 2 * (16 * Z3) + 2 * ((mk + 2) ^ 2 * (8 * Z3)) := by ring
  have hMc : 8 * (lc + 4) ≤ 16 * ((logAll + 16) * (8 * Z3)) := by
    have h1 := Nat.le_mul_of_pos_right (16 * (logAll + 16)) (show 0 < 8 * Z3 by omega)
    have h2 : 16 * (logAll + 16) * (8 * Z3) = 16 * ((logAll + 16) * (8 * Z3)) := by ring
    omega
  have hlogm_b : 20 * logm ≤ 4 * ((mk + 2) ^ 2 * (8 * Z3)) + 16 * ((logAll + 16) * (8 * Z3)) := by
    have h1 : 20 * (mk * (zlen + 2)) ≤ (zlen + 1) * (28 * (mk * (zlen + 2))) := by
      have := Nat.le_mul_of_pos_left (28 * (mk * (zlen + 2))) (show 0 < zlen + 1 by omega)
      omega
    have h2 : 20 * (lc + 1) ≤ (zlen + 1) * (28 * (lc + 1)) := by
      have := Nat.le_mul_of_pos_left (28 * (lc + 1)) (show 0 < zlen + 1 by omega)
      omega
    omega
  omega

private theorem eval_csEl2OkMemProg (A : Lang) (tC w₁B M innerBudB innerWitB : PolyBound)
    (innerCode : ℕ) (z : Word) :
    let x := fstWord z; let S := decodeWordChain (sndWord (sndWord z)); let m := M.eval x.length
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval z.length / 4)
      (csEl2OkMemProg M) (.word z) =
      some (.done (.bool (S.reverse.all (fun s => decide (s.length ≤ m) && A s))), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set x := fstWord z
  set sCh := sndWord (sndWord z)
  set S := decodeWordChain sCh
  set m := M.eval x.length
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval z.length
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hwl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hsChl : sCh.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hwl
  have hes_len := decodeWordChain_len_bounds sCh
  have hval_S : valSize (.list (S.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le sCh).trans (by omega)
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have htot_ge := csEl2TotBud_ge tC w₁B M innerBudB innerWitB innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      20 * tC.eval (M.eval z.length) +
      csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * Z3) =
      4 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) + 4 * ((M.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) + 4 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) +
      16 * ((Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) * (8 * Z3)) +
      60 * ((natToWord innerCode).length * (8 * Z3)) + 2000 * (8 * Z3) := by
    dsimp only [csEl2Const]; ring
  rw [hCexp] at htot_ge
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  have hlogm_M : Nat.log2 m ≤ M.k * (z.length + 2) + Nat.log2 M.c + 1 := by
    have h1 := log2_polyEval_le M x.length
    have h2 := Nat.mul_le_mul_left M.k (show x.length + 2 ≤ z.length + 2 by omega)
    dsimp only [m]; omega
  have hSlen_z : (S.reverse.map LutzVal.word).length ≤ z.length := by
    simp only [List.length_map, List.length_reverse]; exact hes_len.1.trans hsChl
  have harith := csEl2OkMem_arith (zlen := z.length)
    (Slen := (S.reverse.map LutzVal.word).length) (mk := M.k) (lc := Nat.log2 M.c)
    (logm := Nat.log2 m) (vS := valSize (.list (S.reverse.map LutzVal.word)))
    (logAll := Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c)
    (Z3 := Z3) hZ1 hZ2 hSlen_z hval_S hlogm_M (by omega)
  have hTtot_div4 : 12 * ((M.k + 2) ^ 2 * (8 * Z3)) +
      48 * ((Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) * (8 * Z3)) +
      600 * Z3 ≤ Ttot / 4 := by omega
  have hsq_sCh : (sCh.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hx := evalProg_prim_spec O .fstWordOp (.word z)
  have hw := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hx hw
  obtain ⟨rxl, hxl'⟩ := evalProg_unPrim_spec (op := .wordLen) hx
  simp only [evalPrim] at hxl'
  obtain ⟨rm_ev, hm_ev⟩ := evalProg_polyEval_comp M hxl hxl'
  obtain ⟨rsCh, hsCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) hw
  simp only [evalPrim] at hsCh
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O sCh
  obtain ⟨rS, hS_ev⟩ := evalProg_comp_spec hsCh hunp
  have hS_m : ∃ r, evalProg O (90 * Z3)
      (.comp (.comp (.prim .sndWordOp) (.prim .sndWordOp)) unpackWordChainProg) (.word z) =
      some (.done (.list (S.reverse.map LutzVal.word)), r) :=
    ⟨_, evalProg_mono (g₂ := 90 * Z3) (by
      simp only [valSize]
      linarith only [hsq_sCh, hZ2, hZ1, hsChl, hwl, Nat.zero_le z.length]) hS_ev⟩
  obtain ⟨rS', hS'⟩ := hS_m
  set N_mem := z.length + M.k * (z.length + 2) + Nat.log2 M.c + 1
  have hmem_body : ∀ v ∈ S.reverse.map LutzVal.word,
      ∃ r, evalProg O (8 * N_mem + 30) csMemEntryProg (.pair (.nat m) v) =
        some (.done (.bool (match v with
          | .word s => decide (s.length ≤ m) && A s | _ => false)), r) := by
    intro v hv; rcases List.mem_map.mp hv with ⟨s, hs, rfl⟩
    have hsl : s.length ≤ N_mem :=
      ((hes_len.2 s (List.mem_reverse.mp hs)).trans hsChl).trans (by dsimp only [N_mem]; omega)
    exact eval_csMemEntryProg A m N_mem s (by dsimp only [N_mem]; omega) hsl
  obtain ⟨rall, hall⟩ := eval_listAllProg hmem_body
  obtain ⟨rmm, hmm⟩ := evalProg_mkPair_spec hm_ev hS'
  obtain ⟨rmem, hmem⟩ := evalProg_comp_spec hmm hall
  have hall_eq : (S.reverse.map LutzVal.word).all (fun v => match v with
      | .word s => decide (s.length ≤ m) && A s | _ => false) =
      S.reverse.all (fun s => decide (s.length ≤ m) && A s) := by
    induction S.reverse with | nil => rfl | cons a as ih => simp [ih]
  rw [hall_eq] at hmem
  exact ⟨_, by
    dsimp only [csEl2OkMemProg]
    exact evalProg_mono (g₂ := Ttot / 4) (by
      have hvz : valSize (.word z) = z.length + 1 := rfl
      have hvx : valSize (.word (fstWord z)) = (fstWord z).length + 1 := rfl
      have hvxl : valSize (.nat (fstWord z).length) = Nat.log2 (fstWord z).length + 1 := rfl
      have hvp : valSize (.pair (.nat m) (.list (S.reverse.map LutzVal.word))) =
          valSize (.nat m) + valSize (.list (S.reverse.map LutzVal.word)) + 1 := rfl
      have hvm : valSize (.nat m) = Nat.log2 m + 1 := rfl
      have hvS_lt := hval_S
      dsimp only [x, m, N_mem] at hxl hlogx hlogm_M harith hvp hvm ⊢
      try rw [hvp]
      try rw [hvz]
      try rw [hvx]
      try rw [hvxl]
      try rw [hvm]
      linarith only [hTtot_div4, harith, hval_S, hlogx, hlogm_M, hxl, hZ1,
        Nat.zero_le z.length, Nat.zero_le (Nat.log2 M.c)]) hmem⟩

private theorem eval_csEl2NoRefProg (A : Lang) (tC w₁B M innerBudB innerWitB : PolyBound)
    (innerCode : ℕ) (z : Word) :
    let x := fstWord z; let w₁ := fstWord (sndWord z); let sCh := sndWord (sndWord z)
    let satQ := pairWord (natToWord innerCode) (pairWord (pairWord (pairWord x w₁) sCh)
      (pairWord (List.replicate (innerBudB.eval x.length) true)
        (List.replicate (innerWitB.eval x.length) true)))
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval z.length / 4)
      (csEl2NoRefProg innerBudB innerWitB innerCode) (.word z) =
      some (.done (.bool (!satOracle satQ)), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set x := fstWord z
  set w₁ := fstWord (sndWord z)
  set sCh := sndWord (sndWord z)
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval z.length
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hwl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hw₁l : w₁.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hwl
  have hsChl : sCh.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hwl
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have htot_ge := csEl2TotBud_ge tC w₁B M innerBudB innerWitB innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      20 * tC.eval (M.eval z.length) +
      csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * Z3) =
      4 * (w₁B.k + 2) ^ 2 * (8 * Z3) + 4 * (M.k + 2) ^ 2 * (8 * Z3) +
      4 * (innerBudB.k + 2) ^ 2 * (8 * Z3) + 4 * (innerWitB.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) * (8 * Z3) +
      60 * (natToWord innerCode).length * (8 * Z3) + 2000 * (8 * Z3) := by
    dsimp only [csEl2Const]; ring
  rw [hCexp] at htot_ge
  have hx := evalProg_prim_spec O .fstWordOp (.word z)
  have hw := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hx hw
  obtain ⟨rw₁, hw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) hw
  obtain ⟨rsCh, hsCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) hw
  simp only [evalPrim] at hw₁ hsCh
  obtain ⟨rxl, hxl'⟩ := evalProg_unPrim_spec (op := .wordLen) hx
  simp only [evalPrim] at hxl'
  obtain ⟨rxw₁, hxw₁⟩ := evalProg_binPrim_spec (op := .pairWordOp) hx hw₁
  simp only [evalPrim] at hxw₁
  obtain ⟨rarg, harg⟩ := evalProg_binPrim_spec (op := .pairWordOp) hxw₁ hsCh
  simp only [evalPrim] at harg
  obtain ⟨rbud, hbud⟩ := evalProg_polyEval_comp innerBudB hxl hxl'
  obtain ⟨rwit, hwit⟩ := evalProg_polyEval_comp innerWitB hxl hxl'
  obtain ⟨rsq, hsq⟩ := eval_satQueryBuildProg harg hbud hwit
  have htc := evalProg_constVal_spec O (.bool true) (.word z)
  obtain ⟨rqw, hqw⟩ := evalProg_binPrim_spec (op := .wordCons) htc hsq
  simp only [evalPrim] at hqw
  set satQ := pairWord (natToWord innerCode) (pairWord (pairWord (pairWord x w₁) sCh)
    (pairWord (List.replicate (innerBudB.eval x.length) true)
      (List.replicate (innerWitB.eval x.length) true)))
  have hq0 := evalProg_query_spec (joinOracle A satOracle) (true :: satQ)
  obtain ⟨rq, hq⟩ := evalProg_comp_spec hqw hq0
  simp only [joinOracle] at hq
  obtain ⟨rnot, hnot⟩ := evalProg_unPrim_spec (op := .boolNot) hq
  simp only [evalPrim] at hnot
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  have hbud_m : innerBudB.eval x.length ≤ innerBudB.eval z.length := innerBudB.eval_mono hxl
  have hwit_m : innerWitB.eval x.length ≤ innerWitB.eval z.length := innerWitB.eval_mono hxl
  have hbb1 : (innerBudB.k + 2) ^ 2 * (z.length + 12) ≤ (innerBudB.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hbb4 : 4 * (innerBudB.k + 2) ^ 2 * (8 * Z3) =
      (innerBudB.k + 2) ^ 2 * (16 * Z3) + 2 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hwb1' : (innerWitB.k + 2) ^ 2 * (z.length + 12) ≤ (innerWitB.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb4' : 4 * (innerWitB.k + 2) ^ 2 * (8 * Z3) =
      (innerWitB.k + 2) ^ 2 * (16 * Z3) + 2 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hbc' : 8 * (Nat.log2 innerBudB.c + 4) + 8 * (Nat.log2 innerWitB.c + 4) ≤
      16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c +
        Nat.log2 innerWitB.c + 16) * (8 * Z3) := by
    have := Nat.le_mul_of_pos_right
      (16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c +
        Nat.log2 innerWitB.c + 16)) (show 0 < 8 * Z3 by omega)
    omega
  have hcd_le : 60 * (natToWord innerCode).length ≤ 60 * (natToWord innerCode).length * (8 * Z3) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hlogb : Nat.log2 (innerBudB.eval x.length) ≤ innerBudB.eval z.length :=
    (Nat.log2_le_self _).trans hbud_m
  have hlogw : Nat.log2 (innerWitB.eval x.length) ≤ innerWitB.eval z.length :=
    (Nat.log2_le_self _).trans hwit_m
  exact ⟨_, by
    dsimp only [csEl2NoRefProg]
    exact evalProg_mono (g₂ := Ttot / 4) (by
      dsimp only [x, w₁, sCh, satQ] at hxl hwl hw₁l hsChl hlogx hbud_m hwit_m hlogb hlogw ⊢
      simp only [valSize, pairWord_length, List.length_cons, List.length_replicate]
      omega) hnot⟩

private theorem eval_csEl2VerProg {A : Lang} {C : LutzProg}
    {tC w₁B M innerBudB innerWitB : PolyBound} {innerCode : ℕ}
    (hC : ∀ m : ℕ, runNat (joinOracle A satOracle) (tC.eval m) C (List.replicate m true) =
      some (census A m)) (z : Word) :
    let x := fstWord z; let w₁ := fstWord (sndWord z); let sCh := sndWord (sndWord z)
    let S := decodeWordChain sCh; let m := M.eval x.length
    let satQ := pairWord (natToWord innerCode) (pairWord (pairWord (pairWord x w₁) sCh)
      (pairWord (List.replicate (innerBudB.eval x.length) true)
        (List.replicate (innerWitB.eval x.length) true)))
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval z.length)
      (csEl2VerProg C w₁B M innerBudB innerWitB innerCode) (.word z) =
      some (.done (.bool (decide (w₁.length ≤ w₁B.eval x.length) &&
        decide (S.length = census A m) && decide S.Nodup &&
        S.reverse.all (fun s => decide (s.length ≤ m) && A s) && !satOracle satQ)), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set x := fstWord z
  set w₁ := fstWord (sndWord z)
  set sCh := sndWord (sndWord z)
  set S := decodeWordChain sCh
  set m := M.eval x.length
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (csEl2TotBud tC w₁B M innerBudB innerWitB innerCode).eval z.length
  have hxl : x.length ≤ z.length := fstWord_length_le z
  have hwl : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hw₁l : w₁.length ≤ z.length := (fstWord_length_le (sndWord z)).trans hwl
  have hsChl : sCh.length ≤ z.length := (sndWord_length_le (sndWord z)).trans hwl
  have hes_len := decodeWordChain_len_bounds sCh
  have hval_S : valSize (.list (S.reverse.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le sCh).trans (by omega)
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have htot_ge := csEl2TotBud_ge tC w₁B M innerBudB innerWitB innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      20 * tC.eval (M.eval z.length) +
      csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : csEl2Const w₁B M innerBudB innerWitB innerCode * (8 * Z3) =
      4 * (w₁B.k + 2) ^ 2 * (8 * Z3) + 4 * (M.k + 2) ^ 2 * (8 * Z3) +
      4 * (innerBudB.k + 2) ^ 2 * (8 * Z3) + 4 * (innerWitB.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) * (8 * Z3) +
      60 * (natToWord innerCode).length * (8 * Z3) + 2000 * (8 * Z3) := by
    dsimp only [csEl2Const]; ring
  rw [hCexp] at htot_ge
  let getX : LutzProg := .prim .fstWordOp
  let getW : LutzProg := .prim .sndWordOp
  let getW₁ : LutzProg := .comp getW (.prim .fstWordOp)
  let getSCh : LutzProg := .comp getW (.prim .sndWordOp)
  let okW₁ : LutzProg := .comp (.mkPair (.comp getW₁ (.prim .wordLen))
    (.comp (.comp getX (.prim .wordLen)) (polyEvalProg w₁B))) (.prim .natLe)
  let getM : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg M)
  let getS : LutzProg := .comp getSCh unpackWordChainProg
  let getCen : LutzProg := .comp (.comp (.mkPair getM (.constVal (.bool true))) (.prim .wordReplicate)) C
  let okLen : LutzProg := .comp (.mkPair (.comp getS (.prim .listLen)) getCen) (.prim .natEq)
  let okNd : LutzProg := .comp getS (.prim .listNodup)
  have hx := evalProg_prim_spec O .fstWordOp (.word z)
  have hw := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hx hw
  obtain ⟨rw₁, hw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) hw
  obtain ⟨rsCh, hsCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) hw
  simp only [evalPrim] at hw₁ hsCh
  obtain ⟨rw₁l, hw₁l'⟩ := evalProg_unPrim_spec (op := .wordLen) hw₁
  obtain ⟨rxl, hxl'⟩ := evalProg_unPrim_spec (op := .wordLen) hx
  simp only [evalPrim] at hw₁l' hxl'
  obtain ⟨rwb, hwb⟩ := evalProg_polyEval_comp w₁B hxl hxl'
  obtain ⟨rok1, hok1⟩ := evalProg_binPrim_spec (op := .natLe) hw₁l' hwb
  simp only [evalPrim] at hok1
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  have hlogw₁ : Nat.log2 w₁.length ≤ z.length := (Nat.log2_le_self _).trans hw₁l
  have hlogwb : Nat.log2 (w₁B.eval x.length) ≤ w₁B.k * (z.length + 2) + Nat.log2 w₁B.c + 1 := by
    have h1 := log2_polyEval_le w₁B x.length
    have h2 := Nat.mul_le_mul_left w₁B.k (show x.length + 2 ≤ z.length + 2 by omega); omega
  have hwb1 : (w₁B.k + 2) ^ 2 * (z.length + 12) ≤ (w₁B.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb2 : w₁B.k * (z.length + 2) ≤ (w₁B.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hwb4 : 4 * (w₁B.k + 2) ^ 2 * (8 * Z3) =
      (w₁B.k + 2) ^ 2 * (16 * Z3) + 2 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hwbc : 16 * (Nat.log2 w₁B.c + 4) ≤
      16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) * (8 * Z3) := by
    have := Nat.le_mul_of_pos_right
      (16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16))
      (show 0 < 8 * Z3 by omega)
    omega
  have hok1_m : ∃ r, evalProg O (Ttot / 8) okW₁ (.word z) =
      some (.done (.bool (decide (w₁.length ≤ w₁B.eval x.length))), r) :=
    ⟨_, evalProg_mono (g₂ := Ttot / 8) (by
      dsimp only [x, w₁] at hxl hw₁l hlogx hlogw₁ hlogwb ⊢; simp only [valSize]; omega) hok1⟩
  obtain ⟨rok1', hok1'⟩ := hok1_m
  have hfc := evalProg_constVal_spec O (.bool false) (.word z)
  by_cases h1 : w₁.length ≤ w₁B.eval x.length
  · simp only [h1, decide_true, Bool.true_and] at hok1' ⊢
    obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O sCh
    obtain ⟨rS, hS_ev⟩ := evalProg_comp_spec hsCh hunp
    have hsq_sCh : (sCh.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hS_m : ∃ r, evalProg O (90 * Z3) getS (.word z) =
        some (.done (.list (S.reverse.map LutzVal.word)), r) :=
      ⟨_, evalProg_mono (g₂ := 90 * Z3) (by
        simp only [valSize]
        linarith only [hsq_sCh, hZ2, hZ1, hsChl, hwl, Nat.zero_le z.length]) hS_ev⟩
    obtain ⟨rS', hS'⟩ := hS_m
    obtain ⟨rSlen, hSlen⟩ := evalProg_unPrim_spec (op := .listLen) hS'
    simp only [evalPrim, List.length_map, List.length_reverse] at hSlen
    obtain ⟨rm_ev, hm_ev⟩ := evalProg_polyEval_comp M hxl hxl'
    have htc := evalProg_constVal_spec O (.bool true) (.word z)
    obtain ⟨rrep, hrep⟩ := evalProg_binPrim_spec (op := .wordReplicate) hm_ev htc
    simp only [evalPrim] at hrep
    have hCm := hC m; unfold runNat runVal at hCm
    cases hcev : evalProg O (tC.eval m) C (.word (List.replicate m true)) with
    | none => rw [hcev] at hCm; cases hCm
    | some pc =>
      rcases pc with ⟨resc, rc'⟩; rw [hcev] at hCm
      cases resc with
      | need _ => cases hCm
      | done valc =>
        cases valc with
        | nat nc =>
          simp only [Option.some.injEq] at hCm; subst hCm
          obtain ⟨rcen, hcen⟩ := evalProg_comp_spec hrep hcev
          obtain ⟨rok2, hok2⟩ := evalProg_binPrim_spec (op := .natEq) hSlen hcen
          simp only [evalPrim] at hok2
          have hMm : m ≤ M.eval z.length := M.eval_mono hxl
          have htCm : tC.eval m ≤ tC.eval (M.eval z.length) := tC.eval_mono hMm
          have hlogm : Nat.log2 m ≤ M.eval z.length := (Nat.log2_le_self _).trans hMm
          have hlogS : Nat.log2 S.length ≤ z.length := (Nat.log2_le_self _).trans (hes_len.1.trans hsChl)
          have hlogcen : Nat.log2 (census A m) ≤ tC.eval (M.eval z.length) + M.eval z.length + 4 := by
            have hsz := evalProg_done_size_le hcev
            simp only [valSize, List.length_replicate] at hsz; omega
          have hMb1 : (M.k + 2) ^ 2 * (z.length + 12) ≤ (M.k + 2) ^ 2 * (16 * Z3) :=
            Nat.mul_le_mul_left _ (by omega)
          have hMb4 : 4 * (M.k + 2) ^ 2 * (8 * Z3) =
              (M.k + 2) ^ 2 * (16 * Z3) + 2 * ((M.k + 2) ^ 2 * (8 * Z3)) := by ring
          have hMc : 8 * (Nat.log2 M.c + 4) ≤
              16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16) *
                (8 * Z3) := by
            have := Nat.le_mul_of_pos_right
              (16 * (Nat.log2 w₁B.c + Nat.log2 M.c + Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 16))
              (show 0 < 8 * Z3 by omega)
            omega
          have hok2_m : ∃ r, evalProg O (Ttot / 8) okLen (.word z) =
              some (.done (.bool (decide (S.length = census A m))), r) :=
            ⟨_, evalProg_mono (g₂ := Ttot / 8) (by
              dsimp only [m, x] at hxl hlogx hMm htCm hlogm hlogcen ⊢
              simp only [valSize, List.length_replicate] at hlogcen ⊢; omega) hok2⟩
          obtain ⟨rok2', hok2'⟩ := hok2_m
          by_cases h2 : S.length = census A m
          · simp only [h2, decide_true, Bool.true_and] at hok2' ⊢
            obtain ⟨rnd, hnd⟩ := evalProg_unPrim_spec (op := .listNodup) hS'
            have hnd_iff : (S.reverse.map LutzVal.word).Nodup ↔ S.Nodup := by
              rw [List.nodup_map_iff (fun _ _ h => LutzVal.word.inj h), List.nodup_reverse]
            simp only [evalPrim, hnd_iff] at hnd
            have hnd_m : ∃ r, evalProg O (Ttot / 8) okNd (.word z) =
                some (.done (.bool (decide S.Nodup)), r) :=
              ⟨_, evalProg_mono (g₂ := Ttot / 8) (by simp only [valSize]; omega) hnd⟩
            obtain ⟨rnd', hnd'⟩ := hnd_m
            by_cases h3 : S.Nodup
            · simp only [h3, decide_true, Bool.true_and] at hnd' ⊢
              obtain ⟨rmem', hmem'⟩ := eval_csEl2OkMemProg A tC w₁B M innerBudB innerWitB innerCode z
              by_cases h4 : S.reverse.all (fun s => decide (s.length ≤ m) && A s) = true
              · rw [h4] at hmem' ⊢; simp only [Bool.true_and]
                obtain ⟨rnot, hnot⟩ := eval_csEl2NoRefProg A tC w₁B M innerBudB innerWitB innerCode z
                obtain ⟨ri4, hi4⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hmem' hnot
                obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnd' hi4
                obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok2' hi3
                obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok1' hi2
                exact ⟨_, by
                  dsimp only [csEl2VerProg]
                  exact evalProg_mono (g₂ := Ttot) (by omega) hi1⟩
              · have h4f : S.reverse.all (fun s => decide (s.length ≤ m) && A s) = false :=
                  Bool.eq_false_iff.mpr h4
                rw [h4f] at hmem' ⊢; simp only [Bool.false_and]
                obtain ⟨ri4, hi4⟩ := evalProg_ite_false_spec
                  (T := csEl2NoRefProg innerBudB innerWitB innerCode) hmem' hfc
                obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hnd' hi4
                obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok2' hi3
                obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok1' hi2
                exact ⟨_, by
                  dsimp only [csEl2VerProg]
                  exact evalProg_mono (g₂ := Ttot) (by simp only [valSize]; omega) hi1⟩
            · simp only [h3, decide_false, Bool.false_and] at hnd' ⊢
              obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec
                (T := .ite (csEl2OkMemProg M) (csEl2NoRefProg innerBudB innerWitB innerCode)
                  (.constVal (.bool false))) hnd' hfc
              obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok2' hi3
              obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok1' hi2
              exact ⟨_, by
                dsimp only [csEl2VerProg]
                exact evalProg_mono (g₂ := Ttot) (by simp only [valSize]; omega) hi1⟩
          · simp only [h2, decide_false, Bool.false_and] at hok2' ⊢
            obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec
              (T := .ite okNd (.ite (csEl2OkMemProg M) (csEl2NoRefProg innerBudB innerWitB innerCode)
                (.constVal (.bool false))) (.constVal (.bool false))) hok2' hfc
            obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok1' hi2
            exact ⟨_, by
              dsimp only [csEl2VerProg]
              exact evalProg_mono (g₂ := Ttot) (by simp only [valSize]; omega) hi1⟩
        | _ => cases hCm
  · simp only [h1, decide_false, Bool.false_and] at hok1' ⊢
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec
      (T := .ite okLen (.ite okNd (.ite (csEl2OkMemProg M)
        (csEl2NoRefProg innerBudB innerWitB innerCode) (.constVal (.bool false)))
        (.constVal (.bool false))) (.constVal (.bool false))) hok1' hfc
    exact ⟨_, by
      dsimp only [csEl2VerProg]
      exact evalProg_mono (g₂ := Ttot) (by simp only [valSize]; omega) hi1⟩

/-- Every census-sparse language lies in `EL_2`: `Σ_2^{P, A} ⊆ NP^{A ⊕ SAT}`
(Balcázar–Book–Schöning 1986 / Lutz 1997). -/
theorem lutz97_census_sparse_subset_el2 {A : Lang} (hCS : IsCensusSparse A) : InEL 2 A := by
  rcases hCS with ⟨⟨p, hp⟩, C, tC, hC⟩
  intro L hL
  rcases hL with ⟨B, w₁B, hB_pi1, hLspec⟩
  rcases (inSigmaP_one_iff A _).mp hB_pi1 with ⟨V, tV, w₂B, hVtot, hBspec⟩
  let lenXW₁ : PolyBound := ((PolyBound.linear 2).add w₁B).add (PolyBound.const 2)
  let lenXW₁W₂ : PolyBound := (((PolyBound.const 2).mul lenXW₁).add (w₂B.comp lenXW₁)).add (PolyBound.const 2)
  let M : PolyBound := (lenXW₁W₂.add (tV.comp lenXW₁W₂)).add (PolyBound.const 4)
  let maxCen : PolyBound := (M.add (PolyBound.const 1)).mul (p.comp M)
  let sChainMax : PolyBound := (((PolyBound.const 2).mul M).add (PolyBound.const 2)).mul maxCen
  let wAll : PolyBound := (((PolyBound.const 2).mul w₁B).add sChainMax).add (PolyBound.const 4)
  let innerV := csInnerVerProg V tV w₂B
  let innerCode := encodeProg innerV
  have hfreeInner : isOracleFree innerV = true := isOracleFree_csInnerVerProg V tV w₂B
  let innerArgMax : PolyBound := (((PolyBound.const 2).mul lenXW₁).add wAll).add (PolyBound.const 4)
  let innerWitB : PolyBound := w₂B.comp lenXW₁
  let innerZMax : PolyBound := (((PolyBound.const 2).mul innerArgMax).add innerWitB).add (PolyBound.const 4)
  let innerBudB : PolyBound := (csInnerBud V tV w₂B).comp innerZMax
  let V_el2 := csEl2VerProg C w₁B M innerBudB innerWitB innerCode
  let tTot := csEl2TotBud tC w₁B M innerBudB innerWitB innerCode
  refine (inSigmaP_one_iff (joinOracle A satOracle) L).mpr ⟨V_el2, tTot, wAll, fun z => ?_, fun x => ?_⟩
  · obtain ⟨r, hr⟩ := eval_csEl2VerProg (w₁B := w₁B) (M := M) (innerBudB := innerBudB)
      (innerWitB := innerWitB) (innerCode := innerCode) hC z
    exact ⟨_, by unfold runBool runVal; rw [hr]⟩
  · rw [hLspec x]
    have hM_bound : ∀ w₁ w₂ : Word, w₁.length ≤ w₁B.eval x.length →
        w₂.length ≤ w₂B.eval (pairWord x w₁).length →
        (pairWord x w₁).length ≤ lenXW₁.eval x.length ∧
        w₂.length ≤ innerWitB.eval x.length ∧
        (pairWord (pairWord x w₁) w₂).length ≤ lenXW₁W₂.eval x.length ∧
        ∀ q ∈ queriesProg (totalOracle A) (tV.eval (pairWord (pairWord x w₁) w₂).length) V
          (.word (pairWord (pairWord x w₁) w₂)), q.length ≤ M.eval x.length := by
      intro w₁ w₂ hw₁ hw₂
      have h1 : (pairWord x w₁).length ≤ lenXW₁.eval x.length := by
        have ha1 := ((PolyBound.linear 2).add w₁B).le_add (PolyBound.const 2) x.length
        have ha2 := (PolyBound.linear 2).le_add w₁B x.length
        have hl2 : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
          simp [PolyBound.linear, PolyBound.eval]
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        simp only [pairWord_length]; dsimp only [lenXW₁]; omega
      have h2 : w₂.length ≤ innerWitB.eval x.length :=
        hw₂.trans ((w₂B.eval_mono h1).trans (w₂B.le_comp lenXW₁ x.length))
      have h3 : (pairWord (pairWord x w₁) w₂).length ≤ lenXW₁W₂.eval x.length := by
        have ha1 := (((PolyBound.const 2).mul lenXW₁).add (w₂B.comp lenXW₁)).le_add (PolyBound.const 2) x.length
        have ha2 := ((PolyBound.const 2).mul lenXW₁).le_add (w₂B.comp lenXW₁) x.length
        have hm2 := (PolyBound.const 2).eval_mul lenXW₁ x.length
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hlen := pairWord_length (pairWord x w₁) w₂
        dsimp only [lenXW₁W₂, innerWitB] at h2 ⊢; rw [hc2] at hm2; omega
      refine ⟨h1, h2, h3, fun q hq => ?_⟩
      have hqlt := queriesProg_mem_length_lt _ _ _ _ hq
      simp only [valSize] at hqlt
      have ht := (tV.eval_mono h3).trans (tV.le_comp lenXW₁W₂ x.length)
      have ha1 := (lenXW₁W₂.add (tV.comp lenXW₁W₂)).le_add (PolyBound.const 4) x.length
      have ha2 := lenXW₁W₂.le_add (tV.comp lenXW₁W₂) x.length
      have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
      dsimp only [M]; omega
    have hsat_equiv : ∀ w₁ sCh : Word, w₁.length ≤ w₁B.eval x.length → sCh.length ≤ wAll.eval x.length →
        (∀ q : Word, q.length ≤ M.eval x.length → (A q = true ↔ q ∈ decodeWordChain sCh)) →
        (satOracle (pairWord (natToWord innerCode) (pairWord (pairWord (pairWord x w₁) sCh)
          (pairWord (List.replicate (innerBudB.eval x.length) true)
            (List.replicate (innerWitB.eval x.length) true)))) = true ↔ (!B (pairWord x w₁)) = true) := by
      intro w₁ sCh hw₁ hsCh hagree
      have hB1 := hBspec (pairWord x w₁)
      dsimp only at hB1
      rw [satOracle_spec, hB1]
      simp only [innerCode, decodeProg_encodeProg, List.length_replicate]
      have harg_le : (pairWord (pairWord x w₁) sCh).length ≤ innerArgMax.eval x.length := by
        have h1 : (pairWord x w₁).length ≤ lenXW₁.eval x.length := (hM_bound w₁ [] hw₁ (Nat.zero_le _)).1
        have ha1 := (((PolyBound.const 2).mul lenXW₁).add wAll).le_add (PolyBound.const 4) x.length
        have ha2 := ((PolyBound.const 2).mul lenXW₁).le_add wAll x.length
        have hm2 := (PolyBound.const 2).eval_mul lenXW₁ x.length
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
        have hlen := pairWord_length (pairWord x w₁) sCh
        dsimp only [innerArgMax]; rw [hc2] at hm2; omega
      have hcongr : ∀ w₂ : Word, w₂.length ≤ w₂B.eval (pairWord x w₁).length →
          evalProg (totalOracle (fun q => decide (q ∈ decodeWordChain sCh)))
            (tV.eval (pairWord (pairWord x w₁) w₂).length) V (.word (pairWord (pairWord x w₁) w₂)) =
          evalProg (totalOracle A)
            (tV.eval (pairWord (pairWord x w₁) w₂).length) V (.word (pairWord (pairWord x w₁) w₂)) := by
        intro w₂ hw₂
        have hq := (hM_bound w₁ w₂ hw₁ hw₂).2.2.2
        exact (evalProg_congr fun q hqm => by
          simp only [totalOracle, Option.some.injEq]
          cases hAq : A q with
          | true => exact (decide_eq_true ((hagree q (hq q hqm)).mp hAq)).symm
          | false =>
            exact (decide_eq_false fun hm => by
              rw [(hagree q (hq q hqm)).mpr hm] at hAq; cases hAq).symm).1.symm
      constructor
      · rintro ⟨w₂, hw₂_m, r, hev⟩
        have hz_le : (pairWord (pairWord (pairWord x w₁) sCh) w₂).length ≤ innerZMax.eval x.length := by
          have ha1 := (((PolyBound.const 2).mul innerArgMax).add innerWitB).le_add (PolyBound.const 4) x.length
          have ha2 := ((PolyBound.const 2).mul innerArgMax).le_add innerWitB x.length
          have hm2 := (PolyBound.const 2).eval_mul innerArgMax x.length
          have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
          have hlen := pairWord_length (pairWord (pairWord x w₁) sCh) w₂
          dsimp only [innerZMax]; rw [hc2] at hm2; omega
        have hbud_le : (csInnerBud V tV w₂B).eval (pairWord (pairWord (pairWord x w₁) sCh) w₂).length ≤
            innerBudB.eval x.length :=
          ((csInnerBud V tV w₂B).eval_mono hz_le).trans ((csInnerBud V tV w₂B).le_comp innerZMax x.length)
        rw [evalProg_oracleFree (lookupTable []) (totalOracle emptyOracle) _ hfreeInner] at hev
        obtain ⟨rv, hv⟩ := eval_csInnerVerProg V tV w₂B (pairWord x w₁) sCh w₂
        have hv' := evalProg_mono hbud_le hv
        rw [hev] at hv'
        simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq, LutzVal.bool.injEq] at hv'
        have hok := hv'.1.symm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        obtain ⟨hw₂, hmatch⟩ := hok
        rw [hcongr w₂ hw₂] at hmatch
        unfold evalAcceptsBool at hmatch
        cases hrun : evalProg (totalOracle A) (tV.eval (pairWord (pairWord x w₁) w₂).length) V
            (.word (pairWord (pairWord x w₁) w₂)) with
        | none => rw [hrun] at hmatch; cases hmatch
        | some p0 =>
          rcases p0 with ⟨res0, r0⟩; rw [hrun] at hmatch
          cases res0 with
          | need _ => cases hmatch
          | done val0 =>
            cases val0 with
            | bool b0 =>
              cases b0 with
              | false => cases hmatch
              | true => exact ⟨w₂, hw₂, by unfold runBool runVal; rw [hrun]⟩
            | _ => cases hmatch
      · rintro ⟨w₂, hw₂, hrun⟩
        have hw₂_m : w₂.length ≤ innerWitB.eval x.length := (hM_bound w₁ w₂ hw₁ hw₂).2.1
        have hz_le : (pairWord (pairWord (pairWord x w₁) sCh) w₂).length ≤ innerZMax.eval x.length := by
          have ha1 := (((PolyBound.const 2).mul innerArgMax).add innerWitB).le_add (PolyBound.const 4) x.length
          have ha2 := ((PolyBound.const 2).mul innerArgMax).le_add innerWitB x.length
          have hm2 := (PolyBound.const 2).eval_mul innerArgMax x.length
          have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
          have hlen := pairWord_length (pairWord (pairWord x w₁) sCh) w₂
          dsimp only [innerZMax]; rw [hc2] at hm2; omega
        have hbud_le : (csInnerBud V tV w₂B).eval (pairWord (pairWord (pairWord x w₁) sCh) w₂).length ≤
            innerBudB.eval x.length :=
          ((csInnerBud V tV w₂B).eval_mono hz_le).trans ((csInnerBud V tV w₂B).le_comp innerZMax x.length)
        obtain ⟨rv, hv⟩ := eval_csInnerVerProg V tV w₂B (pairWord x w₁) sCh w₂
        rw [hcongr w₂ hw₂] at hv
        unfold runBool runVal at hrun
        cases hev : evalProg (totalOracle A) (tV.eval (pairWord (pairWord x w₁) w₂).length) V
            (.word (pairWord (pairWord x w₁) w₂)) with
        | none => rw [hev] at hrun; cases hrun
        | some p0 =>
          rcases p0 with ⟨res0, r0⟩; rw [hev] at hrun
          cases res0 with
          | need _ => cases hrun
          | done val0 =>
            cases val0 with
            | bool b0 =>
              simp only [Option.some.injEq] at hrun; subst hrun
              rw [hev] at hv
              simp only [evalAcceptsBool, hw₂, decide_true, Bool.true_and] at hv
              have hv' := evalProg_mono hbud_le hv
              rw [evalProg_oracleFree (totalOracle emptyOracle) (lookupTable []) _ hfreeInner] at hv'
              exact ⟨w₂, hw₂_m, _, hv'⟩
            | _ => cases hrun
    constructor
    · rintro ⟨w₁, hw₁, hB⟩
      set m := M.eval x.length
      set S := (allWordsUpTo m).filter A
      set sCh := encodeWordChain S
      have hsCh_le : sCh.length ≤ sChainMax.eval x.length := by
        have h1 := encodeWordChain_length_le m S fun s hs =>
          (mem_allWordsUpTo_iff m s).mp (List.mem_filter.mp hs).1
        have hSlen : S.length ≤ maxCen.eval x.length := by
          rw [length_filter_allWordsUpTo]
          have hc := census_le_of_sparse hp m
          have hm := (M.add (PolyBound.const 1)).eval_mul (p.comp M) x.length
          have ha := M.le_add (PolyBound.const 1) x.length
          have hpM := p.le_comp M x.length
          have hc1 : (PolyBound.const 1).eval x.length = 1 := by simp [PolyBound.const, PolyBound.eval]
          dsimp only [maxCen, m]; rw [← hm]; exact hc.trans (Nat.mul_le_mul (by omega) hpM)
        have hm := (((PolyBound.const 2).mul M).add (PolyBound.const 2)).eval_mul maxCen x.length
        have ha := ((PolyBound.const 2).mul M).le_add (PolyBound.const 2) x.length
        have hm2 := (PolyBound.const 2).eval_mul M x.length
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        dsimp only [sChainMax, sCh, m]; rw [← hm]; rw [hc2] at hm2
        exact h1.trans (Nat.mul_le_mul (by omega) hSlen)
      have hW_le : (pairWord w₁ sCh).length ≤ wAll.eval x.length := by
        have ha1 := (((PolyBound.const 2).mul w₁B).add sChainMax).le_add (PolyBound.const 4) x.length
        have ha2 := ((PolyBound.const 2).mul w₁B).le_add sChainMax x.length
        have hm2 := (PolyBound.const 2).eval_mul w₁B x.length
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
        simp only [pairWord_length]; dsimp only [wAll]; rw [hc2] at hm2; omega
      refine ⟨pairWord w₁ sCh, hW_le, ?_⟩
      obtain ⟨r, hr⟩ := eval_csEl2VerProg (w₁B := w₁B) (M := M) (innerBudB := innerBudB)
        (innerWitB := innerWitB) (innerCode := innerCode) hC (pairWord x (pairWord w₁ sCh))
      simp only [fstWord_pairWord, sndWord_pairWord] at hr
      have hdec_sCh : decodeWordChain sCh = S := decodeWordChain_encodeWordChain S
      rw [hdec_sCh] at hr
      have hagree : ∀ q : Word, q.length ≤ M.eval x.length → (A q = true ↔ q ∈ decodeWordChain sCh) := by
        intro q hq
        rw [hdec_sCh]
        simp only [S, List.mem_filter, mem_allWordsUpTo_iff, m, hq, true_and]
      have hsat_f : satOracle (pairWord (natToWord innerCode) (pairWord (pairWord (pairWord x w₁) sCh)
          (pairWord (List.replicate (innerBudB.eval x.length) true)
            (List.replicate (innerWitB.eval x.length) true)))) = false := by
        rw [Bool.eq_false_iff]; intro ht
        have hsCh_wAll : sCh.length ≤ wAll.eval x.length :=
          (show sCh.length ≤ (pairWord w₁ sCh).length by simpa using sndWord_length_le (pairWord w₁ sCh)).trans hW_le
        have hnb := (hsat_equiv w₁ sCh hw₁ hsCh_wAll hagree).mp ht
        rw [hB] at hnb; cases hnb
      have hall_t : S.reverse.all (fun s => decide (s.length ≤ m) && A s) = true := by
        rw [List.all_eq_true]; intro s hs
        have ⟨hsm, hAs⟩ := List.mem_filter.mp (List.mem_reverse.mp hs)
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(mem_allWordsUpTo_iff m s).mp hsm, hAs⟩
      have hnd : S.Nodup := (allWordsUpTo_nodup m).filter A
      have hlen : S.length = census A m := length_filter_allWordsUpTo A m
      dsimp only [m] at hlen hall_t
      simp only [hw₁, hlen, hnd, hall_t, hsat_f, decide_true, Bool.not_false, Bool.true_and] at hr
      unfold runBool runVal; rw [hr]
    · rintro ⟨W, hW_le, hacc⟩
      obtain ⟨r, hr⟩ := eval_csEl2VerProg (w₁B := w₁B) (M := M) (innerBudB := innerBudB)
        (innerWitB := innerWitB) (innerCode := innerCode) hC (pairWord x W)
      simp only [fstWord_pairWord, sndWord_pairWord] at hr
      unfold runBool runVal at hacc; rw [hr] at hacc
      simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.not_eq_true'] at hacc
      rcases hacc with ⟨⟨⟨⟨hw₁, hlen⟩, hnd⟩, hall⟩, hsat_f⟩
      set w₁ := fstWord W
      set sCh := sndWord W
      have hsCh_le : sCh.length ≤ wAll.eval x.length := (sndWord_length_le W).trans hW_le
      have hsub : ∀ s ∈ decodeWordChain sCh, s.length ≤ M.eval x.length ∧ A s = true := fun s hs =>
        hall s (List.mem_reverse.mpr hs)
      have hagree := census_eq_of_nodup_subset hnd hsub hlen
      refine ⟨w₁, hw₁, ?_⟩
      by_contra hnb
      have hnb' : (!B (pairWord x w₁)) = true := by rw [Bool.eq_false_iff.mpr hnb]; rfl
      have hst := (hsat_equiv w₁ sCh hw₁ hsCh_le hagree).mpr hnb'
      rw [hsat_f] at hst; cases hst

/-- Every tally language lies in `EL_2` (Balcázar–Book–Schöning 1986 / Lutz 1997). -/
theorem lutz97_tally_subset_el2 {A : Lang} (hT : IsTally A) : InEL 2 A :=
  lutz97_census_sparse_subset_el2 (tally_subset_censusSparse hT)

/-- Every sparse `NP` language lies in `L_2` (`SPARSE ∩ NP ⊆ L_2`). -/
theorem lutz97_sparse_inter_inNP_subset_L2 {A : Lang} (hS : IsSparse A) (hNP : InNP emptyOracle A) :
    InLowHier 2 A :=
  (inEL2_inter_inNP_iff_L2 A).mp
    ⟨lutz97_census_sparse_subset_el2 (sparse_inter_inNP_subset_censusSparse hS hNP), hNP⟩

/-! ### Part 1B: `P/poly ⊆ EL_3` and `SPARSE ⊆ EL_3` -/

private lemma list_getD_map_lt {α β : Type} (f : α → β) (l : List α) (i : ℕ) (d₁ : α) (d₂ : β)
    (hi : i < l.length) : (l.map f).getD i d₂ = f (l.getD i d₁) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
      simpa [List.getD] using ih k hi

private lemma list_getD_eq_getElem {α : Type} (l : List α) (i : ℕ) (d : α) (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]

private lemma list_getD_eq_default {α : Type} (l : List α) (i : ℕ) (d : α) (hi : l.length ≤ i) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private lemma list_getD_range_map {α : Type} (f : ℕ → α) (m k : ℕ) (d : α) (hk : k < m) :
    ((List.range m).map f).getD k d = f k := by
  have h1 : k < ((List.range m).map f).length := by simp [hk]
  rw [list_getD_eq_getElem _ _ _ h1]
  simp

private def advQueryProg (V_A : LutzProg) : LutzProg :=
  let advs : LutzProg := .prim .fst
  let qP : LutzProg := .prim .snd
  let qLen : LutzProg := .comp qP (.prim .wordLen)
  let alpha : LutzProg := .comp (.mkPair advs qLen) (.prim .listGet)
  .comp (.comp (.mkPair qP alpha) (.prim .pairWordOp)) V_A

private theorem isOracleFree_advQueryProg {V_A : LutzProg} (hfree : isOracleFree V_A = true) :
    isOracleFree (advQueryProg V_A) = true := by
  simp [advQueryProg, isOracleFree, hfree]

private theorem eval_advQueryProg {V_A : LutzProg} {t_A : PolyBound} {A : Lang}
    (hfree : isOracleFree V_A = true)
    (O : Word → Option Bool) (advs : List Word) (q : Word)
    (hlt : q.length < advs.length)
    (hrun : runBool emptyOracle (t_A.eval q.length) V_A
      (pairWord q (advs.getD q.length [])) = some (A q)) :
    ∃ r, evalProg O (t_A.eval q.length + 2 * valSize (.list (advs.map LutzVal.word)) +
      8 * q.length + 4 * (advs.getD q.length []).length + 40)
      (advQueryProg V_A) (.pair (.list (advs.map LutzVal.word)) (.word q)) =
      some (.done (.bool (A q)), r) := by
  set L := advs.map LutzVal.word
  set α := advs.getD q.length []
  have hget : L.getD q.length .nil = .word α := list_getD_map_lt LutzVal.word advs q.length [] .nil hlt
  have h1 := evalProg_prim_spec O .fst (.pair (.list L) (.word q))
  have h2 := evalProg_prim_spec O .snd (.pair (.list L) (.word q))
  simp only [evalPrim] at h1 h2
  obtain ⟨r3, h3⟩ := evalProg_unPrim_spec (op := .wordLen) h2
  simp only [evalPrim] at h3
  obtain ⟨r4, h4⟩ := evalProg_binPrim_spec (op := .listGet) h1 h3
  simp only [evalPrim, hget] at h4
  obtain ⟨r5, h5⟩ := evalProg_binPrim_spec (op := .pairWordOp) h2 h4
  simp only [evalPrim] at h5
  unfold runBool runVal at hrun
  cases hev : evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A (.word (pairWord q α)) with
  | none => rw [hev] at hrun; cases hrun
  | some p =>
    rcases p with ⟨res, r0⟩; rw [hev] at hrun
    cases res with
    | need _ => cases hrun
    | done val =>
      cases val with
      | bool b =>
        simp only [Option.some.injEq] at hrun; subst hrun
        rw [evalProg_oracleFree (totalOracle emptyOracle) O _ hfree] at hev
        obtain ⟨rc, hc⟩ := evalProg_comp_spec h5 hev
        have hlogq : Nat.log2 q.length ≤ q.length := Nat.log2_le_self _
        exact ⟨_, by
          dsimp only [advQueryProg]
          exact evalProg_mono (g₂ := t_A.eval q.length + 2 * valSize (.list L) +
            8 * q.length + 4 * α.length + 40) (by
            simp only [valSize, pairWord_length] at *; omega) hc⟩
      | _ => cases hrun

private def ppInnerTMax (V : LutzProg) (tV t_A : PolyBound) : PolyBound :=
  let t0 := csInnerTMax V tV
  t0.add (t_A.comp t0)

private def ppInnerBud (V : LutzProg) (tV t_A w₃B : PolyBound) : PolyBound :=
  let tMax := ppInnerTMax V tV t_A
  let C0 : ℕ := 4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
    16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800
  (((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).add
    ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2))))).mul (PolyBound.const 20)

private theorem ppInnerBud_ge (V : LutzProg) (tV t_A w₃B : PolyBound) (n : ℕ) :
    20 * (400 * ((ppInnerTMax V tV t_A).eval n) ^ 3 +
      (4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
        16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800) * (8 * (n + 1) ^ 3)) ≤
      (ppInnerBud V tV t_A w₃B).eval n := by
  dsimp only [ppInnerBud]
  set tMax := ppInnerTMax V tV t_A
  set T := tMax.eval n
  set C0 : ℕ := 4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
    16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800
  set Z3 := (n + 1) ^ 3
  have hm1 := (((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).add
    ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval_mul (PolyBound.const 20) n
  have ha := ((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).le_add
    ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2)))) n
  have hmt := (PolyBound.const 400).eval_mul (tMax.mul (tMax.mul tMax)) n
  have hmt2 := tMax.eval_mul (tMax.mul tMax) n
  have hmt3 := tMax.eval_mul tMax n
  have hmc := (PolyBound.const C0).eval_mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) n
  have hml2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) n
  have hml3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) n
  have hc400 : (PolyBound.const 400).eval n = 400 := by simp [PolyBound.const, PolyBound.eval]
  have hcC0 : (PolyBound.const C0).eval n = C0 := by simp [PolyBound.const, PolyBound.eval]
  have hc20 : (PolyBound.const 20).eval n = 20 := by simp [PolyBound.const, PolyBound.eval]
  have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have ht3 : ((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).eval n = 400 * T ^ 3 := by
    rw [← hmt, hc400, ← hmt2, ← hmt3]; dsimp only [T]; ring
  have hc3 : ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2)))).eval n = C0 * (8 * Z3) := by
    rw [← hmc, hcC0, ← hml2, ← hml3, hl2]; dsimp only [Z3]; ring
  have hsum : 400 * T ^ 3 + C0 * (8 * Z3) ≤
      (((PolyBound.const 400).mul (tMax.mul (tMax.mul tMax))).add
        ((PolyBound.const C0).mul ((PolyBound.linear 2).mul
          ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval n := by
    rw [← ht3, ← hc3]; exact ha
  rw [← hm1, hc20]
  have hcomm : 20 * (400 * T ^ 3 + C0 * (8 * Z3)) = (400 * T ^ 3 + C0 * (8 * Z3)) * 20 :=
    Nat.mul_comm _ _
  rw [hcomm]; exact Nat.mul_le_mul_right 20 hsum

private theorem ppInner_sim_arith {V_S V_c V_a V_b bud tA_max zlen T : ℕ}
    (h1 : V_S ≤ T) (h2 : V_a + bud + 6 ≤ T) (h3 : bud + V_c + 10 ≤ T) (h4 : V_b ≤ bud + 1)
    (h5 : tA_max + 2 * V_S + 8 * (V_a + bud) + 4 * zlen + 40 ≤ 12 * T + 40) :
    (bud + 2) * ((tA_max + 2 * V_S + 8 * (V_a + bud) + 4 * zlen + 40) + 12 * bud +
      100 * (V_S + V_c + V_a + V_b + (bud + 1) * (V_a + bud + 6)) + 240) ≤ 300 * T ^ 3 := by
  have hT2 : T ≤ T ^ 2 := Nat.le_self_pow (by decide) _
  have h4T : 4 * T ≤ T ^ 2 := by nlinarith
  have hmul : (bud + 1) * (V_a + bud + 6) ≤ T * T := Nat.mul_le_mul (by omega) h2
  have hsq : T * T = T ^ 2 := (sq T).symm
  have hS : V_S + V_c + V_a + V_b + (bud + 1) * (V_a + bud + 6) ≤ 2 * T ^ 2 := by omega
  have hinner : (tA_max + 2 * V_S + 8 * (V_a + bud) + 4 * zlen + 40) + 12 * bud +
      100 * (V_S + V_c + V_a + V_b + (bud + 1) * (V_a + bud + 6)) + 240 ≤ 300 * T ^ 2 := by omega
  have hprod := Nat.mul_le_mul (show bud + 2 ≤ T by omega) hinner
  have hcube : T * (300 * T ^ 2) = 300 * T ^ 3 := by ring
  omega

private def ppInnerIsAccProg (V V_A : LutzProg) (tV : PolyBound) : LutzProg :=
  let arg : LutzProg := .prim .fstWordOp
  let w₃P : LutzProg := .prim .sndWordOp
  let xw : LutzProg := .comp arg (.prim .fstWordOp)
  let aCh : LutzProg := .comp arg (.prim .sndWordOp)
  let advLst : LutzProg := .comp aCh unpackWordChainProg
  let inpV : LutzProg := .comp (.mkPair xw w₃P) (.prim .pairWordOp)
  let budV : LutzProg := .comp (.comp inpV (.prim .wordLen)) (polyEvalProg tV)
  let simIn : LutzProg := .mkPair advLst (.mkPair (.constVal (.nat (encodeProg V))) (.mkPair inpV budV))
  .comp (.mkPair (.comp simIn (simWithOracleProg (advQueryProg V_A)))
    (.constVal (.list [.pair (.nat 1) (.bool true)]))) (.prim .listMem)

private def ppInnerVerProg (V V_A : LutzProg) (tV w₃B : PolyBound) : LutzProg :=
  let arg : LutzProg := .prim .fstWordOp
  let w₃P : LutzProg := .prim .sndWordOp
  let xw : LutzProg := .comp arg (.prim .fstWordOp)
  let okW₃ : LutzProg := .comp (.mkPair (.comp w₃P (.prim .wordLen))
    (.comp (.comp xw (.prim .wordLen)) (polyEvalProg w₃B))) (.prim .natLe)
  .ite okW₃ (ppInnerIsAccProg V V_A tV) (.constVal (.bool false))

private theorem isOracleFree_ppInnerVerProg {V V_A : LutzProg} (tV w₃B : PolyBound)
    (hfree : isOracleFree V_A = true) : isOracleFree (ppInnerVerProg V V_A tV w₃B) = true := by
  simp [ppInnerVerProg, ppInnerIsAccProg, isOracleFree, isOracleFree_polyEvalProg,
    isOracleFree_unpackWordChainProg, isOracleFree_simWithOracleProg,
    isOracleFree_advQueryProg hfree]

private theorem eval_ppInnerIsAccProg {A : Lang} {V V_A : LutzProg} {tV t_A w₃B : PolyBound}
    (hfree : isOracleFree V_A = true) (xw aCh w₃ : Word)
    (hadv_len : ∀ q : Word, q.length < (pairWord xw w₃).length + 1 + tV.eval (pairWord xw w₃).length →
      q.length < (decodeWordChain aCh).reverse.length)
    (hadv_ok : ∀ q : Word, q.length < (pairWord xw w₃).length + 1 + tV.eval (pairWord xw w₃).length →
      runBool emptyOracle (t_A.eval q.length) V_A
        (pairWord q ((decodeWordChain aCh).reverse.getD q.length [])) = some (A q)) :
    let z := pairWord (pairWord xw aCh) w₃
    ∃ r, evalProg (totalOracle emptyOracle) ((ppInnerBud V tV t_A w₃B).eval z.length / 2)
      (ppInnerIsAccProg V V_A tV) (.word z) =
      some (.done (.bool (evalAcceptsBool (evalProg (totalOracle A)
        (tV.eval (pairWord xw w₃).length) V (.word (pairWord xw w₃))))), r) := by
  dsimp only
  set z := pairWord (pairWord xw aCh) w₃
  set advs := (decodeWordChain aCh).reverse
  let O := totalOracle emptyOracle
  have hargl : (pairWord xw aCh).length ≤ z.length := by simpa [z] using fstWord_length_le z
  have hw₃l : w₃.length ≤ z.length := by simpa [z] using sndWord_length_le z
  have hxwl : xw.length ≤ z.length :=
    (show xw.length ≤ (pairWord xw aCh).length by simpa using fstWord_length_le (pairWord xw aCh)).trans hargl
  have haChl : aCh.length ≤ z.length :=
    (show aCh.length ≤ (pairWord xw aCh).length by simpa using sndWord_length_le (pairWord xw aCh)).trans hargl
  have hinpl : (pairWord xw w₃).length ≤ 3 * z.length + 1 := by simp [pairWord_length]; omega
  have hinp_max : (pairWord xw w₃).length ≤ csMaxLenB.eval z.length := by
    have ha := (PolyBound.linear 4).le_add (PolyBound.const 2) z.length
    have hl4 : (PolyBound.linear 4).eval z.length = 4 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hc2 : (PolyBound.const 2).eval z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [csMaxLenB]; omega
  set bud := tV.eval (pairWord xw w₃).length
  set T₀ := (csInnerTMax V tV).eval z.length
  set T := (ppInnerTMax V tV t_A).eval z.length
  set Z3 := (z.length + 1) ^ 3
  set Btot := (ppInnerBud V tV t_A w₃B).eval z.length
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have hT0_bud : bud + 8 * (z.length + 1) + valSize (.nat (encodeProg V)) + 10 ≤ T₀ := by
    have ha1 := ((tV.comp csMaxLenB).add (PolyBound.linear 8)).le_add
      (PolyBound.const (valSize (.nat (encodeProg V)) + 10)) z.length
    have ha2 := (tV.comp csMaxLenB).le_add (PolyBound.linear 8) z.length
    have hc := (tV.eval_mono hinp_max).trans (tV.le_comp csMaxLenB z.length)
    have hl8 : (PolyBound.linear 8).eval z.length = 8 * (z.length + 1) := by
      simp [PolyBound.linear, PolyBound.eval]
    have hcv : (PolyBound.const (valSize (.nat (encodeProg V)) + 10)).eval z.length =
        valSize (.nat (encodeProg V)) + 10 := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [T₀, csInnerTMax, bud]; omega
  have hT_ge : T₀ + t_A.eval T₀ ≤ T := by
    have ha := (csInnerTMax V tV).le_add (t_A.comp (csInnerTMax V tV)) z.length
    have hc := t_A.le_comp (csInnerTMax V tV) z.length
    dsimp only [T, ppInnerTMax, T₀]; omega
  have hbud_ge : 20 * (400 * T ^ 3 +
      (4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
        16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800) * (8 * Z3)) ≤ Btot :=
    ppInnerBud_ge V tV t_A w₃B z.length
  have hC0_exp : (4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
      16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800) * (8 * Z3) =
      4 * (tV.k + 2) ^ 2 * (8 * Z3) + 4 * (w₃B.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) + 800 * (8 * Z3) := by ring
  rw [hC0_exp] at hbud_ge
  have harg := evalProg_prim_spec O .fstWordOp (.word z)
  have hw₃ := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim, z, fstWord_pairWord, sndWord_pairWord] at harg hw₃
  obtain ⟨rxw, hxw⟩ := evalProg_unPrim_spec (op := .fstWordOp) harg
  obtain ⟨raCh, haCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) harg
  simp only [evalPrim, fstWord_pairWord, sndWord_pairWord] at hxw haCh
  obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O aCh
  obtain ⟨rsl, hsl⟩ := evalProg_comp_spec haCh hunp
  obtain ⟨rinp, hinp⟩ := evalProg_binPrim_spec (op := .pairWordOp) hxw hw₃
  simp only [evalPrim] at hinp
  obtain ⟨rinpl, hinpl'⟩ := evalProg_unPrim_spec (op := .wordLen) hinp
  simp only [evalPrim] at hinpl'
  obtain ⟨rtv, htv⟩ := evalProg_polyEval_comp tV hinpl hinpl'
  obtain ⟨rm1, hm1⟩ := evalProg_mkPair_spec hinp htv
  have hcd := evalProg_constVal_spec O (.nat (encodeProg V)) (.word z)
  obtain ⟨rm2, hm2⟩ := evalProg_mkPair_spec hcd hm1
  obtain ⟨rm3, hm3⟩ := evalProg_mkPair_spec hsl hm2
  have hval_S : valSize (.list (advs.map LutzVal.word)) ≤ 2 * z.length + 2 :=
    (decodeWordChain_valSize_le aCh).trans (by omega)
  have hadv_elt_le : ∀ k : ℕ, (advs.getD k []).length ≤ z.length := by
    intro k
    by_cases hk : k < advs.length
    · rw [list_getD_eq_getElem _ _ _ hk]
      have hmem : advs[k] ∈ decodeWordChain aCh := List.mem_reverse.mp (List.getElem_mem hk)
      exact ((decodeWordChain_len_bounds aCh).2 _ hmem).trans haChl
    · rw [list_getD_eq_default _ _ _ (Nat.le_of_not_lt hk)]; exact Nat.zero_le _
  have hQ : ∀ q : Word, q.length < valSize (.word (pairWord xw w₃)) + bud →
      ∃ r, evalProg O (t_A.eval T₀ + 2 * valSize (.list (advs.map LutzVal.word)) +
        8 * (valSize (.word (pairWord xw w₃)) + bud) + 4 * z.length + 40)
        (advQueryProg V_A) (.pair (.list (advs.map LutzVal.word)) (.word q)) =
        some (.done (.bool (A q)), r) := by
    intro q hqlt
    have hqlt' : q.length < (pairWord xw w₃).length + 1 + tV.eval (pairWord xw w₃).length := hqlt
    have hq_T0 : q.length ≤ T₀ := by simp only [valSize] at hqlt; omega
    have htA_le : t_A.eval q.length ≤ t_A.eval T₀ := t_A.eval_mono hq_T0
    obtain ⟨rq, hq⟩ := eval_advQueryProg hfree O advs q (hadv_len q hqlt') (hadv_ok q hqlt')
    have hel := hadv_elt_le q.length
    exact ⟨_, evalProg_mono (g₂ := t_A.eval T₀ + 2 * valSize (.list (advs.map LutzVal.word)) +
      8 * (valSize (.word (pairWord xw w₃)) + bud) + 4 * z.length + 40) (by omega) hq⟩
  have hlog_inpl : Nat.log2 (pairWord xw w₃).length ≤ 3 * z.length + 1 :=
    (Nat.log2_le_self _).trans hinpl
  have htv_b1 : (tV.k + 2) ^ 2 * (3 * z.length + 1 + 12) ≤ (tV.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have htv_4 : 4 * (tV.k + 2) ^ 2 * (8 * Z3) =
      (tV.k + 2) ^ 2 * (16 * Z3) + 2 * ((tV.k + 2) ^ 2 * (8 * Z3)) := by ring
  have htv_c : 16 * (Nat.log2 tV.c + 4) ≤ 16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) := by
    have h1 := Nat.le_mul_of_pos_right (16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8)) (show 0 < 8 * Z3 by omega)
    omega
  have hsq_aCh : (aCh.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hT_le_T3 : T ≤ T ^ 3 := Nat.le_self_pow (by decide) _
  have hV_a : valSize (.word (pairWord xw w₃)) = (pairWord xw w₃).length + 1 := rfl
  have hV_b : valSize (.nat bud) ≤ bud + 1 := by
    have : Nat.log2 bud ≤ bud := Nat.log2_le_self _; change Nat.log2 bud + 1 ≤ bud + 1; omega
  have hsim_prod := ppInner_sim_arith (V_S := valSize (.list (advs.map LutzVal.word)))
    (V_c := valSize (.nat (encodeProg V))) (V_a := valSize (.word (pairWord xw w₃)))
    (V_b := valSize (.nat bud)) (bud := bud) (tA_max := t_A.eval T₀) (zlen := z.length) (T := T)
    (by omega) (by omega) (by omega) hV_b (by omega)
  have hBtot_div5 : 400 * T ^ 3 + 4 * (tV.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) + 800 * (8 * Z3) ≤ Btot / 5 := by omega
  have hdiv2 : Btot / 5 + Btot / 5 + z.length + 20 ≤ Btot / 2 := by omega
  obtain ⟨rsim, hsim⟩ := eval_simWithOracleProg (A := A) (Q := advQueryProg V_A)
    (ctx := .list (advs.map LutzVal.word)) (av := .word (pairWord xw w₃))
    (code := encodeProg V) (bud := bud) hQ
  simp only [decodeProg_encodeProg] at hsim
  obtain ⟨rc, hc⟩ := evalProg_comp_spec hm3 hsim
  set simRes : LutzVal :=
    match evalProg (totalOracle A) bud V (.word (pairWord xw w₃)) with
    | none => .pair (.nat 0) .nil
    | some (.done out, _) => .pair (.nat 1) out
    | some (.need q, _) => .pair (.nat 2) (.word q)
  change evalProg O _ _ (.word z) = some (.done simRes, rc) at hc
  let advLstP : LutzProg := .comp (.comp (.prim .fstWordOp) (.prim .sndWordOp)) unpackWordChainProg
  let inpVP : LutzProg := .comp (.mkPair (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .sndWordOp))
    (.prim .pairWordOp)
  let budVP : LutzProg := .comp (.comp inpVP (.prim .wordLen)) (polyEvalProg tV)
  let simInP : LutzProg := .mkPair advLstP (.mkPair (.constVal (.nat (encodeProg V))) (.mkPair inpVP budVP))
  have hc_m : ∃ r, evalProg O (Btot / 5)
      (.comp simInP (simWithOracleProg (advQueryProg V_A))) (.word z) = some (.done simRes, r) :=
    ⟨_, evalProg_mono (g₂ := Btot / 5) (by
      have hvp1 : valSize (.pair (.nat (encodeProg V)) (.pair (.word (pairWord xw w₃)) (.nat bud))) =
          valSize (.nat (encodeProg V)) + (valSize (.word (pairWord xw w₃)) + valSize (.nat bud) + 1) + 1 := rfl
      have hvp2 : valSize (.pair (.list ((decodeWordChain aCh).reverse.map LutzVal.word))
          (.pair (.nat (encodeProg V)) (.pair (.word (pairWord xw w₃)) (.nat bud)))) =
          valSize (.list ((decodeWordChain aCh).reverse.map LutzVal.word)) +
          (valSize (.nat (encodeProg V)) + (valSize (.word (pairWord xw w₃)) + valSize (.nat bud) + 1) + 1) + 1 := rfl
      have hvp3 : valSize (.pair (.word (pairWord xw w₃)) (.nat bud)) =
          valSize (.word (pairWord xw w₃)) + valSize (.nat bud) + 1 := rfl
      have hvz : valSize (.word z) = z.length + 1 := rfl
      have hvarg : valSize (.word (pairWord xw aCh)) = (pairWord xw aCh).length + 1 := rfl
      have hvw₃ : valSize (.word w₃) = w₃.length + 1 := rfl
      have hvxw : valSize (.word xw) = xw.length + 1 := rfl
      have hvaCh : valSize (.word aCh) = aCh.length + 1 := rfl
      have hvinpl : valSize (.nat (pairWord xw w₃).length) = Nat.log2 (pairWord xw w₃).length + 1 := rfl
      dsimp only [advs] at hval_S hsim_prod
      try rw [hvp2]
      try rw [hvp1]
      try rw [hvp3]
      try rw [hvz]
      try rw [hvarg]
      try rw [hvw₃]
      try rw [hvxw]
      try rw [hvaCh]
      try rw [hvinpl]
      linarith only [hBtot_div5, hsim_prod, hval_S, hT0_bud, hT_ge, hT_le_T3, hsq_aCh, hZ2, hZ1,
        hargl, hw₃l, hxwl, haChl, hinpl, hlog_inpl, htv_b1, htv_4, htv_c,
        hV_a, hV_b, Nat.zero_le z.length, Nat.zero_le bud, Nat.zero_le (T ^ 3),
        Nat.zero_le (t_A.eval T₀), Nat.zero_le (valSize (.nat (encodeProg V))),
        Nat.zero_le (valSize (.list ((decodeWordChain aCh).reverse.map LutzVal.word))),
        Nat.zero_le (valSize (.nat bud)),
        Nat.zero_le ((tV.k + 2) ^ 2 * (8 * Z3)),
        Nat.zero_le (Nat.log2 tV.c), Nat.zero_le (Nat.log2 w₃B.c)]) hc⟩
  obtain ⟨rc', hc'⟩ := hc_m
  have hsim_sz : valSize simRes ≤ Btot / 5 + z.length + 1 := by
    have h1 := evalProg_done_size_le hc'
    have h2 : valSize (.word z) = z.length + 1 := rfl
    have hsub : Btot / 5 - rc' ≤ Btot / 5 := Nat.sub_le _ _
    linarith only [h1, h2, hsub]
  have hlst := evalProg_constVal_spec O (.list [.pair (.nat 1) (.bool true)]) (.word z)
  obtain ⟨racc, hacc⟩ := evalProg_binPrim_spec (op := .listMem) hc' hlst
  have hl1 : Nat.log2 1 = 0 := by decide
  have hacc_eq : evalPrim .listMem (.pair simRes (.list [.pair (.nat 1) (.bool true)])) =
      .bool (evalAcceptsBool (evalProg (totalOracle A) bud V (.word (pairWord xw w₃)))) := by
    simp only [evalPrim, List.mem_singleton, simRes, evalAcceptsBool]
    cases evalProg (totalOracle A) bud V (.word (pairWord xw w₃)) with
    | none => decide
    | some p =>
      rcases p with ⟨res, _⟩
      cases res with
      | need _ => simp
      | done val =>
        cases val with
        | bool b => cases b <;> rfl
        | _ => simp
  rw [hacc_eq] at hacc
  exact ⟨_, by
    dsimp only [ppInnerIsAccProg]
    exact evalProg_mono (g₂ := Btot / 2) (by
      have hvl : valSize (.list [.pair (.nat 1) (.bool true)]) = 5 := by
        simp [valSize, valSize.valSizeList, hl1]
      have hvb : valSize (.bool (evalAcceptsBool (evalProg (totalOracle A) bud V
          (.word (pairWord xw w₃))))) = 1 := rfl
      rw [hvl, hvb]
      linarith only [hsim_sz, hdiv2]) hacc⟩

private theorem eval_ppInnerVerProg {A : Lang} {V V_A : LutzProg} {tV t_A w₃B : PolyBound}
    (hfree : isOracleFree V_A = true) (xw aCh w₃ : Word)
    (hadv_len : ∀ q : Word, q.length < (pairWord xw w₃).length + 1 + tV.eval (pairWord xw w₃).length →
      q.length < (decodeWordChain aCh).reverse.length)
    (hadv_ok : ∀ q : Word, q.length < (pairWord xw w₃).length + 1 + tV.eval (pairWord xw w₃).length →
      runBool emptyOracle (t_A.eval q.length) V_A
        (pairWord q ((decodeWordChain aCh).reverse.getD q.length [])) = some (A q)) :
    let z := pairWord (pairWord xw aCh) w₃
    ∃ r, evalProg (totalOracle emptyOracle) ((ppInnerBud V tV t_A w₃B).eval z.length)
      (ppInnerVerProg V V_A tV w₃B) (.word z) =
      some (.done (.bool (decide (w₃.length ≤ w₃B.eval xw.length) &&
        evalAcceptsBool (evalProg (totalOracle A)
          (tV.eval (pairWord xw w₃).length) V (.word (pairWord xw w₃))))), r) := by
  dsimp only
  set z := pairWord (pairWord xw aCh) w₃
  let O := totalOracle emptyOracle
  set T := (ppInnerTMax V tV t_A).eval z.length
  set Z3 := (z.length + 1) ^ 3
  set Btot := (ppInnerBud V tV t_A w₃B).eval z.length
  have hargl : (pairWord xw aCh).length ≤ z.length := by simpa [z] using fstWord_length_le z
  have hw₃l : w₃.length ≤ z.length := by simpa [z] using sndWord_length_le z
  have hxwl : xw.length ≤ z.length :=
    (show xw.length ≤ (pairWord xw aCh).length by simpa using fstWord_length_le (pairWord xw aCh)).trans hargl
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hbud_ge : 20 * (400 * T ^ 3 +
      (4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
        16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800) * (8 * Z3)) ≤ Btot :=
    ppInnerBud_ge V tV t_A w₃B z.length
  have hC0_exp : (4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
      16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800) * (8 * Z3) =
      4 * (tV.k + 2) ^ 2 * (8 * Z3) + 4 * (w₃B.k + 2) ^ 2 * (8 * Z3) +
      16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) + 800 * (8 * Z3) := by ring
  rw [hC0_exp] at hbud_ge
  have harg := evalProg_prim_spec O .fstWordOp (.word z)
  have hw₃ := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim, z, fstWord_pairWord, sndWord_pairWord] at harg hw₃
  obtain ⟨rxw, hxw⟩ := evalProg_unPrim_spec (op := .fstWordOp) harg
  simp only [evalPrim, fstWord_pairWord] at hxw
  obtain ⟨rw₃l, hw₃l'⟩ := evalProg_unPrim_spec (op := .wordLen) hw₃
  obtain ⟨rxwl, hxwl'⟩ := evalProg_unPrim_spec (op := .wordLen) hxw
  simp only [evalPrim] at hw₃l' hxwl'
  obtain ⟨rwb, hwb⟩ := evalProg_polyEval_comp w₃B hxwl hxwl'
  obtain ⟨rok, hok⟩ := evalProg_binPrim_spec (op := .natLe) hw₃l' hwb
  simp only [evalPrim] at hok
  have hlogw₃ : Nat.log2 w₃.length ≤ z.length := (Nat.log2_le_self _).trans hw₃l
  have hlogxw : Nat.log2 xw.length ≤ z.length := (Nat.log2_le_self _).trans hxwl
  have hlogwb : Nat.log2 (w₃B.eval xw.length) ≤ w₃B.k * (z.length + 2) + Nat.log2 w₃B.c + 1 := by
    have h1 := log2_polyEval_le w₃B xw.length
    have h2 := Nat.mul_le_mul_left w₃B.k (show xw.length + 2 ≤ z.length + 2 by omega)
    omega
  have hwb_b1 : (w₃B.k + 2) ^ 2 * (z.length + 12) ≤ (w₃B.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb_b2 : w₃B.k * (z.length + 2) ≤ (w₃B.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hwb_c : 16 * (Nat.log2 w₃B.c + 4) ≤ 16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) := by
    have h1 := Nat.le_mul_of_pos_right (16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8)) (show 0 < 8 * Z3 by omega)
    omega
  have hwb_4 : 4 * (w₃B.k + 2) ^ 2 * (8 * Z3) =
      (w₃B.k + 2) ^ 2 * (16 * Z3) + 2 * ((w₃B.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hok_m : ∃ r, evalProg O (Btot / 10)
      (.comp (.mkPair (.comp (.prim .sndWordOp) (.prim .wordLen))
        (.comp (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .wordLen)) (polyEvalProg w₃B)))
        (.prim .natLe)) (.word z) = some (.done (.bool (decide (w₃.length ≤ w₃B.eval xw.length))), r) :=
    ⟨_, evalProg_mono (g₂ := Btot / 10) (by simp only [valSize]; omega) hok⟩
  obtain ⟨rok', hok'⟩ := hok_m
  have hfc := evalProg_constVal_spec O (.bool false) (.word z)
  by_cases hwok : w₃.length ≤ w₃B.eval xw.length
  · simp only [hwok, decide_true, Bool.true_and] at hok' ⊢
    obtain ⟨racc, hacc⟩ := eval_ppInnerIsAccProg hfree xw aCh w₃ hadv_len hadv_ok
    change evalProg O (Btot / 2) _ _ = _ at hacc
    obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok' hacc
    exact ⟨_, by
      dsimp only [ppInnerVerProg]
      exact evalProg_mono (g₂ := Btot) (by omega) hi⟩
  · simp only [hwok, decide_false, Bool.false_and] at hok' ⊢
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := ppInnerIsAccProg V V_A tV) hok' hfc
    exact ⟨_, by
      dsimp only [ppInnerVerProg]
      exact evalProg_mono (g₂ := Btot) (by simp only [valSize]; omega) hi⟩

private def ppEl3Case3Body (t_A : PolyBound) (codeVA : ℕ) : LutzProg :=
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getACh : LutzProg := .comp (.comp getZ (.prim .sndWordOp)) (.prim .sndWordOp)
  let getQ : LutzProg := .comp (.mkPair (.constVal (.nat 1)) getU) (.prim .wordDrop)
  let getQLen : LutzProg := .comp getQ (.prim .wordLen)
  let getAdvs : LutzProg := .comp getACh unpackWordChainProg
  let getAlpha : LutzProg := .comp (.mkPair getAdvs getQLen) (.prim .listGet)
  let getInp : LutzProg := .comp (.mkPair getQ getAlpha) (.prim .pairWordOp)
  let getBud : LutzProg := .comp getQLen (polyEvalProg t_A)
  let simIn : LutzProg := .mkPair (.constVal (.nat codeVA))
    (.mkPair (.constVal (.list [])) (.mkPair getInp getBud))
  let simOut : LutzProg := .comp simIn .simTable
  let qA : LutzProg := .comp (.comp (.mkPair (.constVal (.bool false)) getQ) (.prim .wordCons)) .query
  let expOut : LutzProg := .mkPair (.constVal (.nat 1)) qA
  let expLst : LutzProg := .comp (.mkPair expOut (.constVal (.list []))) (.prim .listCons)
  .comp (.comp (.mkPair simOut expLst) (.prim .listMem)) (.prim .boolNot)

private def ppEl3Case3Prog (M t_A : PolyBound) (codeVA : ℕ) : LutzProg :=
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getX : LutzProg := .comp getZ (.prim .fstWordOp)
  let getM : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg M)
  let getQ : LutzProg := .comp (.mkPair (.constVal (.nat 1)) getU) (.prim .wordDrop)
  let getQLen : LutzProg := .comp getQ (.prim .wordLen)
  let okQ : LutzProg := .comp (.mkPair getQLen getM) (.prim .natLe)
  .ite okQ (ppEl3Case3Body t_A codeVA) (.constVal (.bool false))

private def ppEl3Case4Body (innerBudB innerWitB : PolyBound) (innerCode : ℕ) : LutzProg :=
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getX : LutzProg := .comp getZ (.prim .fstWordOp)
  let getW : LutzProg := .comp getZ (.prim .sndWordOp)
  let getW₁ : LutzProg := .comp getW (.prim .fstWordOp)
  let getACh : LutzProg := .comp getW (.prim .sndWordOp)
  let getW₂ : LutzProg := .comp (.mkPair (.constVal (.nat 1)) getU) (.prim .wordDrop)
  let xw₁ : LutzProg := .comp (.mkPair getX getW₁) (.prim .pairWordOp)
  let argSat : LutzProg := .comp (.mkPair (.comp (.mkPair xw₁ getW₂) (.prim .pairWordOp)) getACh)
    (.prim .pairWordOp)
  let budSat : LutzProg := .comp (.comp getZ (.prim .wordLen)) (polyEvalProg innerBudB)
  let witSat : LutzProg := .comp (.comp getZ (.prim .wordLen)) (polyEvalProg innerWitB)
  let qSat : LutzProg := .comp (.mkPair (.constVal (.bool true))
    (satQueryBuildProg innerCode argSat budSat witSat)) (.prim .wordCons)
  .comp (.comp qSat .query) (.prim .boolNot)

private def ppEl3Case4Prog (w₂B innerBudB innerWitB : PolyBound) (innerCode : ℕ) : LutzProg :=
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getX : LutzProg := .comp getZ (.prim .fstWordOp)
  let getW : LutzProg := .comp getZ (.prim .sndWordOp)
  let getW₁ : LutzProg := .comp getW (.prim .fstWordOp)
  let getW₂ : LutzProg := .comp (.mkPair (.constVal (.nat 1)) getU) (.prim .wordDrop)
  let xw₁ : LutzProg := .comp (.mkPair getX getW₁) (.prim .pairWordOp)
  let okW₂ : LutzProg := .comp (.mkPair (.comp getW₂ (.prim .wordLen))
    (.comp (.comp xw₁ (.prim .wordLen)) (polyEvalProg w₂B))) (.prim .natLe)
  .ite okW₂ (ppEl3Case4Body innerBudB innerWitB innerCode) (.constVal (.bool false))

private def ppEl3VerProg (w₁B w₂B M t_A innerBudB innerWitB : PolyBound)
    (codeVA innerCode : ℕ) : LutzProg :=
  let getZ : LutzProg := .prim .fstWordOp
  let getU : LutzProg := .prim .sndWordOp
  let getX : LutzProg := .comp getZ (.prim .fstWordOp)
  let getW : LutzProg := .comp getZ (.prim .sndWordOp)
  let getW₁ : LutzProg := .comp getW (.prim .fstWordOp)
  let getACh : LutzProg := .comp getW (.prim .sndWordOp)
  let okW₁ : LutzProg := .comp (.mkPair (.comp getW₁ (.prim .wordLen))
    (.comp (.comp getX (.prim .wordLen)) (polyEvalProg w₁B))) (.prim .natLe)
  let getM : LutzProg := .comp (.comp getX (.prim .wordLen)) (polyEvalProg M)
  let getAdvs : LutzProg := .comp getACh unpackWordChainProg
  let okLen : LutzProg := .comp (.mkPair (.comp getAdvs (.prim .listLen))
    (.comp (.mkPair getM (.constVal (.nat 1))) (.prim .natAdd))) (.prim .natEq)
  let tagBit : LutzProg := .comp (.mkPair getU (.constVal (.nat 0))) (.prim .wordGetBit)
  .ite okW₁ (.ite okLen (.ite tagBit
    (ppEl3Case4Prog w₂B innerBudB innerWitB innerCode)
    (ppEl3Case3Prog M t_A codeVA)) (.constVal (.bool true))) (.constVal (.bool true))

private def ppEl3Const (w₁B w₂B M t_A innerBudB innerWitB : PolyBound) (codeVA innerCode : ℕ) : ℕ :=
  4 * (w₁B.k + 2) ^ 2 + 4 * (w₂B.k + 2) ^ 2 + 4 * (M.k + 2) ^ 2 + 4 * (t_A.k + 2) ^ 2 +
  4 * (innerBudB.k + 2) ^ 2 + 4 * (innerWitB.k + 2) ^ 2 +
  16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
    Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) +
  60 * (natToWord innerCode).length + 4 * valSize (.nat codeVA) + 2000

private def ppEl3TotBud (w₁B w₂B M t_A innerBudB innerWitB : PolyBound)
    (codeVA innerCode : ℕ) : PolyBound :=
  let polySum : PolyBound :=
    (((PolyBound.const 60).mul innerBudB).add ((PolyBound.const 60).mul innerWitB)).add
      (((PolyBound.const 60).mul M).add ((PolyBound.const 60).mul t_A))
  let cConst := ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode
  (polySum.add ((PolyBound.const cConst).mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).mul
    (PolyBound.const 20)

private theorem ppEl3TotBud_ge (w₁B w₂B M t_A innerBudB innerWitB : PolyBound)
    (codeVA innerCode n : ℕ) :
    20 * (60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n + 60 * t_A.eval n +
      ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode * (8 * (n + 1) ^ 3)) ≤
      (ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode).eval n := by
  dsimp only [ppEl3TotBud]
  set polySum := (((PolyBound.const 60).mul innerBudB).add ((PolyBound.const 60).mul innerWitB)).add
    (((PolyBound.const 60).mul M).add ((PolyBound.const 60).mul t_A))
  set cConst := ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode
  set Z3 := (n + 1) ^ 3
  have hm1 := (polySum.add ((PolyBound.const cConst).mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval_mul
    (PolyBound.const 20) n
  have ha1 := polySum.le_add ((PolyBound.const cConst).mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2)))) n
  have ha2 := (((PolyBound.const 60).mul innerBudB).add ((PolyBound.const 60).mul innerWitB)).le_add
    (((PolyBound.const 60).mul M).add ((PolyBound.const 60).mul t_A)) n
  have ha3 := ((PolyBound.const 60).mul innerBudB).le_add ((PolyBound.const 60).mul innerWitB) n
  have ha4 := ((PolyBound.const 60).mul M).le_add ((PolyBound.const 60).mul t_A) n
  have h60a := (PolyBound.const 60).eval_mul innerBudB n
  have h60b := (PolyBound.const 60).eval_mul innerWitB n
  have h60c := (PolyBound.const 60).eval_mul M n
  have h60d := (PolyBound.const 60).eval_mul t_A n
  have hc60 : (PolyBound.const 60).eval n = 60 := by simp [PolyBound.const, PolyBound.eval]
  have hc20 : (PolyBound.const 20).eval n = 20 := by simp [PolyBound.const, PolyBound.eval]
  have hmc := (PolyBound.const cConst).eval_mul
    ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))) n
  have hml2 := (PolyBound.linear 2).eval_mul ((PolyBound.linear 2).mul (PolyBound.linear 2)) n
  have hml3 := (PolyBound.linear 2).eval_mul (PolyBound.linear 2) n
  have hcC : (PolyBound.const cConst).eval n = cConst := by simp [PolyBound.const, PolyBound.eval]
  have hl2 : (PolyBound.linear 2).eval n = 2 * (n + 1) := by simp [PolyBound.linear, PolyBound.eval]
  have hcube : ((PolyBound.const cConst).mul ((PolyBound.linear 2).mul
      ((PolyBound.linear 2).mul (PolyBound.linear 2)))).eval n = cConst * (8 * Z3) := by
    rw [← hmc, hcC, ← hml2, ← hml3, hl2]; dsimp only [Z3]; ring
  have hpsum : 60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      60 * t_A.eval n ≤ polySum.eval n := by
    dsimp only [polySum]; rw [hc60] at h60a h60b h60c h60d; omega
  have hsum : 60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      60 * t_A.eval n + cConst * (8 * Z3) ≤
      (polySum.add ((PolyBound.const cConst).mul
        ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval n := by
    have h1 := Nat.add_le_add_right hpsum (cConst * (8 * Z3))
    have h2 : polySum.eval n + cConst * (8 * Z3) ≤
        (polySum.add ((PolyBound.const cConst).mul
          ((PolyBound.linear 2).mul ((PolyBound.linear 2).mul (PolyBound.linear 2))))).eval n := by
      rw [← hcube]; exact ha1
    exact h1.trans h2
  rw [← hm1, hc20]
  have hcomm : 20 * (60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      60 * t_A.eval n + cConst * (8 * Z3)) =
      (60 * innerBudB.eval n + 60 * innerWitB.eval n + 60 * M.eval n +
      60 * t_A.eval n + cConst * (8 * Z3)) * 20 := Nat.mul_comm _ _
  rw [hcomm]; exact Nat.mul_le_mul_right 20 hsum

private def simMatchesBool (r : Option (EvalRes × ℕ)) (b : Bool) : Bool :=
  match r with
  | some (.done (.bool b'), _) => decide (b' = b)
  | _ => false

private theorem eval_ppEl3Case3Prog {A : Lang} {V_A : LutzProg}
    (hfree : isOracleFree V_A = true)
    (w₁B w₂B M t_A innerBudB innerWitB : PolyBound) (innerCode : ℕ) (z : Word)
    (hlen : (decodeWordChain (sndWord (sndWord (fstWord z)))).reverse.length =
      M.eval (fstWord (fstWord z)).length + 1) :
    let x := fstWord (fstWord z)
    let aCh := sndWord (sndWord (fstWord z))
    let q := (sndWord z).drop 1
    let α := (decodeWordChain aCh).reverse.getD q.length []
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode).eval z.length / 4)
      (ppEl3Case3Prog M t_A (encodeProg V_A)) (.word z) =
      some (.done (.bool (decide (q.length ≤ M.eval x.length) &&
        !simMatchesBool (evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A
          (.word (pairWord q α))) (A q))), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set Z := fstWord z
  set U := sndWord z
  set x := fstWord Z
  set aCh := sndWord (sndWord Z)
  set advs := (decodeWordChain aCh).reverse
  set q := U.drop 1
  set α := advs.getD q.length []
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode).eval z.length
  have hZl : Z.length ≤ z.length := fstWord_length_le z
  have hUl : U.length ≤ z.length := sndWord_length_le z
  have hxl : x.length ≤ z.length := (fstWord_length_le Z).trans hZl
  have haChl : aCh.length ≤ z.length :=
    ((sndWord_length_le (sndWord Z)).trans (sndWord_length_le Z)).trans hZl
  have hql : q.length ≤ z.length := by
    have : (U.drop 1).length ≤ U.length := by simp
    exact this.trans hUl
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have htot_ge := ppEl3TotBud_ge w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      60 * t_A.eval z.length +
      ppEl3Const w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : ppEl3Const w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode * (8 * Z3) =
      4 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) + 4 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((M.k + 2) ^ 2 * (8 * Z3)) + 4 * ((t_A.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) + 4 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) +
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) +
      60 * ((natToWord innerCode).length * (8 * Z3)) +
      4 * (valSize (.nat (encodeProg V_A)) * (8 * Z3)) + 2000 * (8 * Z3) := by
    dsimp only [ppEl3Const]; ring
  rw [hCexp] at htot_ge
  have hZ := evalProg_prim_spec O .fstWordOp (.word z)
  have hU := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hZ hU
  obtain ⟨rx, hx⟩ := evalProg_unPrim_spec (op := .fstWordOp) hZ
  simp only [evalPrim] at hx
  obtain ⟨rxl, hxl'⟩ := evalProg_unPrim_spec (op := .wordLen) hx
  simp only [evalPrim] at hxl'
  obtain ⟨rM, hM⟩ := evalProg_polyEval_comp M hxl hxl'
  have hc1 := evalProg_constVal_spec O (.nat 1) (.word z)
  obtain ⟨rq, hq⟩ := evalProg_binPrim_spec (op := .wordDrop) hc1 hU
  simp only [evalPrim] at hq
  obtain ⟨rql, hql'⟩ := evalProg_unPrim_spec (op := .wordLen) hq
  simp only [evalPrim] at hql'
  obtain ⟨rokQ, hokQ⟩ := evalProg_binPrim_spec (op := .natLe) hql' hM
  simp only [evalPrim] at hokQ
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  have hlogq : Nat.log2 q.length ≤ z.length := (Nat.log2_le_self _).trans hql
  have hlogM : Nat.log2 (M.eval x.length) ≤ M.eval z.length := (Nat.log2_le_self _).trans (M.eval_mono hxl)
  have hMb1 : (M.k + 2) ^ 2 * (z.length + 12) ≤ (M.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hMb4 : 4 * ((M.k + 2) ^ 2 * (8 * Z3)) =
      (M.k + 2) ^ 2 * (16 * Z3) + 2 * ((M.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hMc : 8 * (Nat.log2 M.c + 4) + 8 * (Nat.log2 t_A.c + 4) ≤
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by
    have h1 := Nat.le_mul_of_pos_right
      (16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24)) (show 0 < 8 * Z3 by omega)
    have h2 : 16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3) =
        16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by ring
    omega
  have hl1 : Nat.log2 1 = 0 := by decide
  have hokQ_m : ∃ r, evalProg O (Ttot / 16)
      (.comp (.mkPair (.comp (.comp (.mkPair (.constVal (.nat 1)) (.prim .sndWordOp)) (.prim .wordDrop))
        (.prim .wordLen)) (.comp (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .wordLen))
        (polyEvalProg M))) (.prim .natLe)) (.word z) =
      some (.done (.bool (decide (q.length ≤ M.eval x.length))), r) :=
    ⟨_, evalProg_mono (g₂ := Ttot / 16) (by
      dsimp only [Z, U, x, q] at hZl hUl hxl hql hlogx hlogq hlogM ⊢
      simp only [valSize, hl1]; omega) hokQ⟩
  obtain ⟨rokQ', hokQ'⟩ := hokQ_m
  have hfc := evalProg_constVal_spec O (.bool false) (.word z)
  by_cases hqm : q.length ≤ M.eval x.length
  · simp only [hqm, decide_true, Bool.true_and] at hokQ' ⊢
    obtain ⟨rW, hW⟩ := evalProg_unPrim_spec (op := .sndWordOp) hZ
    obtain ⟨raCh, haCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) hW
    simp only [evalPrim] at hW haCh
    obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O aCh
    obtain ⟨radv, hadv⟩ := evalProg_comp_spec haCh hunp
    have hq_lt : q.length < advs.length := by
      change q.length < (decodeWordChain (sndWord (sndWord (fstWord z)))).reverse.length
      rw [hlen]; exact Nat.lt_succ_of_le hqm
    have hget : (advs.map LutzVal.word).getD q.length .nil = .word α :=
      list_getD_map_lt LutzVal.word advs q.length [] .nil hq_lt
    have hαl : α.length ≤ z.length := by
      dsimp only [α]
      rw [list_getD_eq_getElem _ _ _ hq_lt]
      exact ((decodeWordChain_len_bounds aCh).2 _ (List.mem_reverse.mp (List.getElem_mem hq_lt))).trans haChl
    have hval_advs : valSize (.list (advs.map LutzVal.word)) ≤ 2 * z.length + 2 :=
      (decodeWordChain_valSize_le aCh).trans (by omega)
    have hsq_aCh : (aCh.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have htAq : t_A.eval q.length ≤ t_A.eval z.length := t_A.eval_mono hql
    have hlogtA : Nat.log2 (t_A.eval q.length) ≤ t_A.eval z.length := (Nat.log2_le_self _).trans htAq
    have htAb1 : (t_A.k + 2) ^ 2 * (z.length + 12) ≤ (t_A.k + 2) ^ 2 * (16 * Z3) :=
      Nat.mul_le_mul_left _ (by omega)
    have htAb4 : 4 * ((t_A.k + 2) ^ 2 * (8 * Z3)) =
        (t_A.k + 2) ^ 2 * (16 * Z3) + 2 * ((t_A.k + 2) ^ 2 * (8 * Z3)) := by ring
    have hcd_le : valSize (.nat (encodeProg V_A)) ≤ valSize (.nat (encodeProg V_A)) * (8 * Z3) :=
      Nat.le_mul_of_pos_right _ (by omega)
    have hWl : (sndWord Z).length ≤ z.length := (sndWord_length_le Z).trans hZl
    have hTtot_20 : 20 * t_A.eval z.length + 4 * ((t_A.k + 2) ^ 2 * (8 * Z3)) +
        16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
          Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) +
        4 * (valSize (.nat (encodeProg V_A)) * (8 * Z3)) + 1000 * Z3 ≤ Ttot / 20 := by omega
    have hadv_m : ∃ r, evalProg O (90 * Z3)
        (.comp (.comp (.comp (.prim .fstWordOp) (.prim .sndWordOp)) (.prim .sndWordOp)) unpackWordChainProg)
        (.word z) = some (.done (.list (advs.map LutzVal.word)), r) :=
      ⟨_, evalProg_mono (g₂ := 90 * Z3) (by
        dsimp only [Z, aCh, advs] at hZl hWl haChl hsq_aCh ⊢
        simp only [valSize]
        linarith only [hsq_aCh, hZ2, hZ1, haChl, hWl, hZl, Nat.zero_le z.length]) hadv⟩
    obtain ⟨radv', hadv'⟩ := hadv_m
    obtain ⟨ral, hal⟩ := evalProg_binPrim_spec (op := .listGet) hadv' hql'
    simp only [evalPrim] at hal
    dsimp only [Z, U, aCh, advs, q] at hget
    rw [hget] at hal
    obtain ⟨rinp, hinp⟩ := evalProg_binPrim_spec (op := .pairWordOp) hq hal
    simp only [evalPrim] at hinp
    obtain ⟨rbud, hbud⟩ := evalProg_polyEval_comp t_A hql hql'
    obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hinp hbud
    have hnil := evalProg_constVal_spec O (.list []) (.word z)
    obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hnil hp1
    have hcd := evalProg_constVal_spec O (.nat (encodeProg V_A)) (.word z)
    obtain ⟨rp3, hp3⟩ := evalProg_mkPair_spec hcd hp2
    have hst := evalProg_simTable_spec O (encodeProg V_A) [] (.word (pairWord q α)) (t_A.eval q.length)
    simp only [decodeProg_encodeProg] at hst
    rw [evalProg_oracleFree (lookupTable []) (totalOracle emptyOracle) _ hfree] at hst
    obtain ⟨rsim, hsim⟩ := evalProg_comp_spec hp3 hst
    have hsim_m : ∃ r, evalProg O (Ttot / 20)
        (.comp (.mkPair (.constVal (.nat (encodeProg V_A))) (.mkPair (.constVal (.list []))
          (.mkPair (.comp (.mkPair (.comp (.mkPair (.constVal (.nat 1)) (.prim .sndWordOp)) (.prim .wordDrop))
            (.comp (.mkPair (.comp (.comp (.comp (.prim .fstWordOp) (.prim .sndWordOp))
              (.prim .sndWordOp)) unpackWordChainProg)
              (.comp (.comp (.mkPair (.constVal (.nat 1)) (.prim .sndWordOp)) (.prim .wordDrop))
                (.prim .wordLen))) (.prim .listGet))) (.prim .pairWordOp))
            (.comp (.comp (.comp (.mkPair (.constVal (.nat 1)) (.prim .sndWordOp)) (.prim .wordDrop))
              (.prim .wordLen)) (polyEvalProg t_A))))) .simTable) (.word z) =
        some (.done (match evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A
            (.word (pairWord q α)) with
          | none => .pair (.nat 0) .nil
          | some (.done out, _) => .pair (.nat 1) out
          | some (.need q', _) => .pair (.nat 2) (.word q')), r) :=
      ⟨_, evalProg_mono (g₂ := Ttot / 20) (by
        have hvp_all : ∀ a b : LutzVal, valSize (.pair a b) = valSize a + valSize b + 1 := fun _ _ => rfl
        have hvw_all : ∀ w : Word, valSize (.word w) = w.length + 1 := fun _ => rfl
        have hvl0 : valSize (.list []) = 1 := rfl
        dsimp only [Z, U, aCh, advs, q, α] at hUl hql hαl hlogq hval_advs htAq hlogtA ⊢
        simp only [hvp_all, hvw_all, hvl0, pairWord_length]
        have hv1 : valSize (.nat 1) = 1 := by simp [valSize, hl1]
        have hvql : valSize (.nat (List.drop 1 (sndWord z)).length) =
            Nat.log2 (List.drop 1 (sndWord z)).length + 1 := rfl
        have hvta : valSize (.nat (t_A.eval (List.drop 1 (sndWord z)).length)) =
            Nat.log2 (t_A.eval (List.drop 1 (sndWord z)).length) + 1 := rfl
        rw [hv1, hvql, hvta]
        linarith only [hTtot_20, hUl, hql, hαl, hlogq, hval_advs, hZ1, htAq, hlogtA, htAb1, htAb4,
          hMc, hcd_le, Nat.zero_le z.length, Nat.zero_le (t_A.eval z.length),
          Nat.zero_le (Nat.log2 M.c), Nat.zero_le (Nat.log2 t_A.c),
          Nat.zero_le ((t_A.k + 2) ^ 2 * (8 * Z3)),
          Nat.zero_le (valSize (.nat (encodeProg V_A)))]) hsim⟩
    obtain ⟨rsim', hsim'⟩ := hsim_m
    obtain ⟨rqa0, hqa0⟩ := evalProg_binPrim_spec (op := .wordCons) hfc hq
    simp only [evalPrim] at hqa0
    have hqa1 := evalProg_query_spec (joinOracle A satOracle) (false :: q)
    obtain ⟨rqa, hqa⟩ := evalProg_comp_spec hqa0 hqa1
    simp only [joinOracle] at hqa
    obtain ⟨rexp, hexp⟩ := evalProg_mkPair_spec hc1 hqa
    obtain ⟨rlst, hlst⟩ := evalProg_binPrim_spec (op := .listCons) hexp hnil
    simp only [evalPrim] at hlst
    have hlst_m : ∃ r, evalProg O (20 * z.length + 80)
        (.comp (.mkPair (.mkPair (.constVal (.nat 1))
          (.comp (.comp (.mkPair (.constVal (.bool false))
            (.comp (.mkPair (.constVal (.nat 1)) (.prim .sndWordOp)) (.prim .wordDrop)))
            (.prim .wordCons)) .query)) (.constVal (.list []))) (.prim .listCons)) (.word z) =
        some (.done (.list [.pair (.nat 1) (.bool (A q))]), r) :=
      ⟨_, evalProg_mono (g₂ := 20 * z.length + 80) (by
        dsimp only [U, q] at hUl hql ⊢
        simp only [valSize, valSize.valSizeList, List.length_cons, hl1]; omega) hlst⟩
    obtain ⟨rlst', hlst'⟩ := hlst_m
    obtain ⟨rmem, hmem⟩ := evalProg_binPrim_spec (op := .listMem) hsim' hlst'
    simp only [evalPrim] at hmem
    obtain ⟨rnot, hnot⟩ := evalProg_unPrim_spec (op := .boolNot) hmem
    simp only [evalPrim] at hnot
    have hnot_eq : (!decide (
        (match evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A (.word (pairWord q α)) with
          | none => LutzVal.pair (.nat 0) .nil
          | some (.done out, _) => LutzVal.pair (.nat 1) out
          | some (.need q', _) => LutzVal.pair (.nat 2) (.word q')) ∈
        ([LutzVal.pair (.nat 1) (.bool (A q))] : List LutzVal))) =
        (!simMatchesBool (evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A
          (.word (pairWord q α))) (A q)) := by
      simp only [List.mem_singleton, simMatchesBool]
      cases evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A (.word (pairWord q α)) with
      | none => simp
      | some p =>
        rcases p with ⟨res, _⟩
        cases res with
        | need _ => simp
        | done val =>
          cases val with
          | bool b => cases b <;> cases A q <;> rfl
          | _ => simp
    change evalProg O _ _ (.word z) = some (.done (.bool (!decide (
        (match evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A (.word (pairWord q α)) with
          | none => LutzVal.pair (.nat 0) .nil
          | some (.done out, _) => LutzVal.pair (.nat 1) out
          | some (.need q', _) => LutzVal.pair (.nat 2) (.word q')) ∈
        ([LutzVal.pair (.nat 1) (.bool (A q))] : List LutzVal)))), rnot) at hnot
    rw [hnot_eq] at hnot
    have hsim_sz : valSize (match evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A
        (.word (pairWord q α)) with
      | none => .pair (.nat 0) .nil
      | some (.done out, _) => .pair (.nat 1) out
      | some (.need q', _) => .pair (.nat 2) (.word q')) ≤
        t_A.eval z.length + 4 * z.length + 10 := by
      cases hrun : evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A (.word (pairWord q α)) with
      | none => simp [valSize]
      | some p =>
        rcases p with ⟨res, r0⟩
        cases res with
        | done out =>
          have hs := evalProg_done_size_le hrun
          simp only [valSize, pairWord_length, hl1] at hs ⊢; omega
        | need q' => exact absurd hrun (evalProg_total_no_need _ _ _ _ _ _)
    have hrem : 20 * z.length + 80 + (t_A.eval z.length + 4 * z.length + 10) + 20 ≤ Ttot / 20 := by
      omega
    have hT8 : Ttot / 20 + Ttot / 20 ≤ Ttot / 8 := by omega
    have hnot_m : ∃ r, evalProg O (Ttot / 8) (ppEl3Case3Body t_A (encodeProg V_A)) (.word z) =
        some (.done (.bool (!simMatchesBool (evalProg (totalOracle emptyOracle) (t_A.eval q.length)
          V_A (.word (pairWord q α))) (A q))), r) :=
      ⟨_, by
        dsimp only [ppEl3Case3Body]
        exact evalProg_mono (g₂ := Ttot / 8) (by
          have hvl1 : valSize (.list [.pair (.nat 1) (.bool (A q))]) = 5 := by
            simp [valSize, valSize.valSizeList, hl1]
          have hvbool : ∀ b : Bool, valSize (.bool b) = 1 := fun _ => rfl
          dsimp only [Z, U, aCh, advs, q, α] at hsim_sz hvl1 ⊢
          rw [hvl1]; simp only [hvbool]
          linarith only [hT8, hrem, hsim_sz]) hnot⟩
    obtain ⟨rnot', hnot'⟩ := hnot_m
    obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hokQ' hnot'
    exact ⟨_, by
      dsimp only [ppEl3Case3Prog]
      exact evalProg_mono (g₂ := Ttot / 4) (by omega) hi⟩
  · simp only [hqm, decide_false, Bool.false_and] at hokQ' ⊢
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := ppEl3Case3Body t_A (encodeProg V_A)) hokQ' hfc
    exact ⟨_, by
      dsimp only [ppEl3Case3Prog]
      exact evalProg_mono (g₂ := Ttot / 4) (by simp only [valSize]; omega) hi⟩

private theorem eval_ppEl3Case4Body (A : Lang) (w₁B w₂B M t_A innerBudB innerWitB : PolyBound)
    (codeVA innerCode : ℕ) (z : Word) :
    let Z := fstWord z; let x := fstWord Z; let w₁ := fstWord (sndWord Z)
    let aCh := sndWord (sndWord Z); let w₂ := (sndWord z).drop 1
    let satQ := pairWord (natToWord innerCode)
      (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh)
        (pairWord (List.replicate (innerBudB.eval Z.length) true)
          (List.replicate (innerWitB.eval Z.length) true)))
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode).eval z.length / 8)
      (ppEl3Case4Body innerBudB innerWitB innerCode) (.word z) =
      some (.done (.bool (!satOracle satQ)), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set Z := fstWord z
  set U := sndWord z
  set x := fstWord Z
  set w₁ := fstWord (sndWord Z)
  set aCh := sndWord (sndWord Z)
  set w₂ := U.drop 1
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode).eval z.length
  have hZl : Z.length ≤ z.length := fstWord_length_le z
  have hUl : U.length ≤ z.length := sndWord_length_le z
  have hxl : x.length ≤ z.length := (fstWord_length_le Z).trans hZl
  have hWl : (sndWord Z).length ≤ z.length := (sndWord_length_le Z).trans hZl
  have hw₁l : w₁.length ≤ z.length := (fstWord_length_le (sndWord Z)).trans hWl
  have haChl : aCh.length ≤ z.length := (sndWord_length_le (sndWord Z)).trans hWl
  have hw₂l : w₂.length ≤ z.length := (show (U.drop 1).length ≤ U.length by simp).trans hUl
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have htot_ge := ppEl3TotBud_ge w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      60 * t_A.eval z.length +
      ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode * (8 * Z3) =
      4 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) + 4 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((M.k + 2) ^ 2 * (8 * Z3)) + 4 * ((t_A.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) + 4 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) +
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) +
      60 * ((natToWord innerCode).length * (8 * Z3)) +
      4 * (valSize (.nat codeVA) * (8 * Z3)) + 2000 * (8 * Z3) := by
    dsimp only [ppEl3Const]; ring
  rw [hCexp] at htot_ge
  have hZ := evalProg_prim_spec O .fstWordOp (.word z)
  have hU := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hZ hU
  obtain ⟨rx, hx⟩ := evalProg_unPrim_spec (op := .fstWordOp) hZ
  obtain ⟨rW, hW⟩ := evalProg_unPrim_spec (op := .sndWordOp) hZ
  simp only [evalPrim] at hx hW
  obtain ⟨rw₁, hw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) hW
  obtain ⟨raCh, haCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) hW
  simp only [evalPrim] at hw₁ haCh
  have hc1 := evalProg_constVal_spec O (.nat 1) (.word z)
  obtain ⟨rw₂, hw₂⟩ := evalProg_binPrim_spec (op := .wordDrop) hc1 hU
  simp only [evalPrim] at hw₂
  obtain ⟨rxw₁, hxw₁⟩ := evalProg_binPrim_spec (op := .pairWordOp) hx hw₁
  simp only [evalPrim] at hxw₁
  obtain ⟨rxw₁w₂, hxw₁w₂⟩ := evalProg_binPrim_spec (op := .pairWordOp) hxw₁ hw₂
  obtain ⟨rarg, harg⟩ := evalProg_binPrim_spec (op := .pairWordOp) hxw₁w₂ haCh
  simp only [evalPrim] at hxw₁w₂ harg
  obtain ⟨rZl, hZl'⟩ := evalProg_unPrim_spec (op := .wordLen) hZ
  simp only [evalPrim] at hZl'
  obtain ⟨rbud, hbud⟩ := evalProg_polyEval_comp innerBudB hZl hZl'
  obtain ⟨rwit, hwit⟩ := evalProg_polyEval_comp innerWitB hZl hZl'
  obtain ⟨rsq, hsq⟩ := eval_satQueryBuildProg harg hbud hwit
  have htc := evalProg_constVal_spec O (.bool true) (.word z)
  obtain ⟨rqw, hqw⟩ := evalProg_binPrim_spec (op := .wordCons) htc hsq
  simp only [evalPrim] at hqw
  set satQ := pairWord (natToWord innerCode)
    (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh)
      (pairWord (List.replicate (innerBudB.eval Z.length) true)
        (List.replicate (innerWitB.eval Z.length) true)))
  have hq0 := evalProg_query_spec (joinOracle A satOracle) (true :: satQ)
  obtain ⟨rq, hq⟩ := evalProg_comp_spec hqw hq0
  simp only [joinOracle] at hq
  obtain ⟨rnot, hnot⟩ := evalProg_unPrim_spec (op := .boolNot) hq
  simp only [evalPrim] at hnot
  have hl1 : Nat.log2 1 = 0 := by decide
  have hlogZ : Nat.log2 Z.length ≤ z.length := (Nat.log2_le_self _).trans hZl
  have hbud_m : innerBudB.eval Z.length ≤ innerBudB.eval z.length := innerBudB.eval_mono hZl
  have hwit_m : innerWitB.eval Z.length ≤ innerWitB.eval z.length := innerWitB.eval_mono hZl
  have hlogb : Nat.log2 (innerBudB.eval Z.length) ≤ innerBudB.eval z.length :=
    (Nat.log2_le_self _).trans hbud_m
  have hlogw : Nat.log2 (innerWitB.eval Z.length) ≤ innerWitB.eval z.length :=
    (Nat.log2_le_self _).trans hwit_m
  have hbb1 : (innerBudB.k + 2) ^ 2 * (z.length + 12) ≤ (innerBudB.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hbb4 : 4 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) =
      (innerBudB.k + 2) ^ 2 * (16 * Z3) + 2 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hwb1' : (innerWitB.k + 2) ^ 2 * (z.length + 12) ≤ (innerWitB.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb4' : 4 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) =
      (innerWitB.k + 2) ^ 2 * (16 * Z3) + 2 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hbc' : 8 * (Nat.log2 innerBudB.c + 4) + 8 * (Nat.log2 innerWitB.c + 4) ≤
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by
    have h1 := Nat.le_mul_of_pos_right
      (16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24)) (show 0 < 8 * Z3 by omega)
    have h2 : 16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3) =
        16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by ring
    omega
  have hcd_le : 60 * (natToWord innerCode).length ≤ 60 * ((natToWord innerCode).length * (8 * Z3)) := by
    have h1 := Nat.le_mul_of_pos_right (natToWord innerCode).length (show 0 < 8 * Z3 by omega)
    exact Nat.mul_le_mul_left 60 h1
  exact ⟨_, by
    dsimp only [ppEl3Case4Body]
    exact evalProg_mono (g₂ := Ttot / 8) (by
      dsimp only [Z, U, x, w₁, aCh, w₂, satQ] at hZl hUl hxl hWl hw₁l haChl hw₂l hlogZ
      dsimp only [Z, U, x, w₁, aCh, w₂, satQ] at hbud_m hwit_m hlogb hlogw ⊢
      simp only [valSize, pairWord_length, List.length_cons, List.length_replicate, hl1]
      omega) hnot⟩

private theorem eval_ppEl3Case4Prog (A : Lang) (w₁B w₂B M t_A innerBudB innerWitB : PolyBound)
    (codeVA innerCode : ℕ) (z : Word) :
    let Z := fstWord z; let x := fstWord Z; let w₁ := fstWord (sndWord Z)
    let aCh := sndWord (sndWord Z); let w₂ := (sndWord z).drop 1
    let satQ := pairWord (natToWord innerCode)
      (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh)
        (pairWord (List.replicate (innerBudB.eval Z.length) true)
          (List.replicate (innerWitB.eval Z.length) true)))
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode).eval z.length / 4)
      (ppEl3Case4Prog w₂B innerBudB innerWitB innerCode) (.word z) =
      some (.done (.bool (decide (w₂.length ≤ w₂B.eval (pairWord x w₁).length) &&
        !satOracle satQ)), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set Z := fstWord z
  set U := sndWord z
  set x := fstWord Z
  set w₁ := fstWord (sndWord Z)
  set w₂ := U.drop 1
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode).eval z.length
  have hZl : Z.length ≤ z.length := fstWord_length_le z
  have hUl : U.length ≤ z.length := sndWord_length_le z
  have hxl : x.length ≤ z.length := (fstWord_length_le Z).trans hZl
  have hWl : (sndWord Z).length ≤ z.length := (sndWord_length_le Z).trans hZl
  have hw₁l : w₁.length ≤ z.length := (fstWord_length_le (sndWord Z)).trans hWl
  have hw₂l : w₂.length ≤ z.length := (show (U.drop 1).length ≤ U.length by simp).trans hUl
  have hxw₁l : (pairWord x w₁).length ≤ 3 * z.length + 1 := by simp [pairWord_length]; omega
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have htot_ge := ppEl3TotBud_ge w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      60 * t_A.eval z.length +
      ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : ppEl3Const w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode * (8 * Z3) =
      4 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) + 4 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((M.k + 2) ^ 2 * (8 * Z3)) + 4 * ((t_A.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) + 4 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) +
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) +
      60 * ((natToWord innerCode).length * (8 * Z3)) +
      4 * (valSize (.nat codeVA) * (8 * Z3)) + 2000 * (8 * Z3) := by
    dsimp only [ppEl3Const]; ring
  rw [hCexp] at htot_ge
  have hZ := evalProg_prim_spec O .fstWordOp (.word z)
  have hU := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hZ hU
  obtain ⟨rx, hx⟩ := evalProg_unPrim_spec (op := .fstWordOp) hZ
  obtain ⟨rW, hW⟩ := evalProg_unPrim_spec (op := .sndWordOp) hZ
  simp only [evalPrim] at hx hW
  obtain ⟨rw₁, hw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) hW
  simp only [evalPrim] at hw₁
  have hc1 := evalProg_constVal_spec O (.nat 1) (.word z)
  obtain ⟨rw₂, hw₂⟩ := evalProg_binPrim_spec (op := .wordDrop) hc1 hU
  simp only [evalPrim] at hw₂
  obtain ⟨rxw₁, hxw₁⟩ := evalProg_binPrim_spec (op := .pairWordOp) hx hw₁
  simp only [evalPrim] at hxw₁
  obtain ⟨rw₂l, hw₂l'⟩ := evalProg_unPrim_spec (op := .wordLen) hw₂
  obtain ⟨rxw₁l, hxw₁l'⟩ := evalProg_unPrim_spec (op := .wordLen) hxw₁
  simp only [evalPrim] at hw₂l' hxw₁l'
  obtain ⟨rwb, hwb⟩ := evalProg_polyEval_comp w₂B hxw₁l hxw₁l'
  obtain ⟨rok, hok⟩ := evalProg_binPrim_spec (op := .natLe) hw₂l' hwb
  simp only [evalPrim] at hok
  have hlogw₂ : Nat.log2 w₂.length ≤ z.length := (Nat.log2_le_self _).trans hw₂l
  have hlogxw₁ : Nat.log2 (pairWord x w₁).length ≤ 3 * z.length + 1 := (Nat.log2_le_self _).trans hxw₁l
  have hlogwb : Nat.log2 (w₂B.eval (pairWord x w₁).length) ≤
      w₂B.k * (3 * z.length + 3) + Nat.log2 w₂B.c + 1 := by
    have h1 := log2_polyEval_le w₂B (pairWord x w₁).length
    have h2 := Nat.mul_le_mul_left w₂B.k (show (pairWord x w₁).length + 2 ≤ 3 * z.length + 3 by omega)
    omega
  have hwb1 : (w₂B.k + 2) ^ 2 * (3 * z.length + 1 + 12) ≤ (w₂B.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb2 : w₂B.k * (3 * z.length + 3) ≤ (w₂B.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hwb4 : 4 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) =
      (w₂B.k + 2) ^ 2 * (16 * Z3) + 2 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hwbc : 8 * (Nat.log2 w₂B.c + 4) + Nat.log2 w₂B.c ≤
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by
    have h1 := Nat.le_mul_of_pos_right
      (16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24)) (show 0 < 8 * Z3 by omega)
    have h2 : 16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3) =
        16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by ring
    omega
  have hl1 : Nat.log2 1 = 0 := by decide
  have hok_m : ∃ r, evalProg O (Ttot / 16)
      (.comp (.mkPair (.comp (.comp (.mkPair (.constVal (.nat 1)) (.prim .sndWordOp)) (.prim .wordDrop))
        (.prim .wordLen)) (.comp (.comp (.comp (.mkPair (.comp (.prim .fstWordOp) (.prim .fstWordOp))
        (.comp (.comp (.prim .fstWordOp) (.prim .sndWordOp)) (.prim .fstWordOp))) (.prim .pairWordOp))
        (.prim .wordLen)) (polyEvalProg w₂B))) (.prim .natLe)) (.word z) =
      some (.done (.bool (decide (w₂.length ≤ w₂B.eval (pairWord x w₁).length))), r) :=
    ⟨_, evalProg_mono (g₂ := Ttot / 16) (by
      dsimp only [Z, U, x, w₁, w₂] at hZl hUl hxl hWl hw₁l hw₂l hxw₁l hlogw₂ hlogxw₁ hlogwb ⊢
      simp only [valSize, hl1]; omega) hok⟩
  obtain ⟨rok', hok'⟩ := hok_m
  have hfc := evalProg_constVal_spec O (.bool false) (.word z)
  by_cases hwok : w₂.length ≤ w₂B.eval (pairWord x w₁).length
  · simp only [hwok, decide_true, Bool.true_and] at hok' ⊢
    obtain ⟨rnot', hnot'⟩ := eval_ppEl3Case4Body A w₁B w₂B M t_A innerBudB innerWitB codeVA innerCode z
    change evalProg O (Ttot / 8) _ _ = _ at hnot'
    obtain ⟨ri, hi⟩ := evalProg_ite_true_spec (F := .constVal (.bool false)) hok' hnot'
    exact ⟨_, by
      dsimp only [ppEl3Case4Prog]
      exact evalProg_mono (g₂ := Ttot / 4) (by omega) hi⟩
  · simp only [hwok, decide_false, Bool.false_and] at hok' ⊢
    obtain ⟨ri, hi⟩ := evalProg_ite_false_spec
      (T := ppEl3Case4Body innerBudB innerWitB innerCode) hok' hfc
    exact ⟨_, by
      dsimp only [ppEl3Case4Prog]
      exact evalProg_mono (g₂ := Ttot / 4) (by simp only [valSize]; omega) hi⟩

private theorem eval_ppEl3VerProg {A : Lang} {V_A : LutzProg}
    (hfree : isOracleFree V_A = true)
    (w₁B w₂B M t_A innerBudB innerWitB : PolyBound) (innerCode : ℕ) (z : Word) :
    let Z := fstWord z; let U := sndWord z; let x := fstWord Z
    let w₁ := fstWord (sndWord Z); let aCh := sndWord (sndWord Z)
    let advs := (decodeWordChain aCh).reverse; let payload := U.drop 1
    let satQ := pairWord (natToWord innerCode)
      (pairWord (pairWord (pairWord (pairWord x w₁) payload) aCh)
        (pairWord (List.replicate (innerBudB.eval Z.length) true)
          (List.replicate (innerWitB.eval Z.length) true)))
    ∃ r, evalProg (totalOracle (joinOracle A satOracle))
      ((ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode).eval z.length)
      (ppEl3VerProg w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode) (.word z) =
      some (.done (.bool (if w₁.length ≤ w₁B.eval x.length then
        if advs.length = M.eval x.length + 1 then
          if U.getD 0 false then
            decide (payload.length ≤ w₂B.eval (pairWord x w₁).length) && !satOracle satQ
          else
            decide (payload.length ≤ M.eval x.length) &&
              !simMatchesBool (evalProg (totalOracle emptyOracle) (t_A.eval payload.length) V_A
                (.word (pairWord payload (advs.getD payload.length [])))) (A payload)
        else true
      else true)), r) := by
  dsimp only
  let O := totalOracle (joinOracle A satOracle)
  set Z := fstWord z
  set U := sndWord z
  set x := fstWord Z
  set w₁ := fstWord (sndWord Z)
  set aCh := sndWord (sndWord Z)
  set advs := (decodeWordChain aCh).reverse
  set Z3 := (z.length + 1) ^ 3
  set Ttot := (ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode).eval z.length
  have hZl : Z.length ≤ z.length := fstWord_length_le z
  have hUl : U.length ≤ z.length := sndWord_length_le z
  have hxl : x.length ≤ z.length := (fstWord_length_le Z).trans hZl
  have hWl : (sndWord Z).length ≤ z.length := (sndWord_length_le Z).trans hZl
  have hw₁l : w₁.length ≤ z.length := (fstWord_length_le (sndWord Z)).trans hWl
  have haChl : aCh.length ≤ z.length := (sndWord_length_le (sndWord Z)).trans hWl
  have hes_len := decodeWordChain_len_bounds aCh
  have hZ1 : z.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
  have hZ2 : (z.length + 1) ^ 2 ≤ Z3 := by
    dsimp only [Z3]; exact Nat.pow_le_pow_right (by omega) (by decide)
  have htot_ge := ppEl3TotBud_ge w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode z.length
  change 20 * (60 * innerBudB.eval z.length + 60 * innerWitB.eval z.length + 60 * M.eval z.length +
      60 * t_A.eval z.length +
      ppEl3Const w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode * (8 * Z3)) ≤ Ttot at htot_ge
  have hCexp : ppEl3Const w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode * (8 * Z3) =
      4 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) + 4 * ((w₂B.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((M.k + 2) ^ 2 * (8 * Z3)) + 4 * ((t_A.k + 2) ^ 2 * (8 * Z3)) +
      4 * ((innerBudB.k + 2) ^ 2 * (8 * Z3)) + 4 * ((innerWitB.k + 2) ^ 2 * (8 * Z3)) +
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) +
      60 * ((natToWord innerCode).length * (8 * Z3)) +
      4 * (valSize (.nat (encodeProg V_A)) * (8 * Z3)) + 2000 * (8 * Z3) := by
    dsimp only [ppEl3Const]; ring
  rw [hCexp] at htot_ge
  have hZ := evalProg_prim_spec O .fstWordOp (.word z)
  have hU := evalProg_prim_spec O .sndWordOp (.word z)
  simp only [evalPrim] at hZ hU
  obtain ⟨rx, hx⟩ := evalProg_unPrim_spec (op := .fstWordOp) hZ
  obtain ⟨rW, hW⟩ := evalProg_unPrim_spec (op := .sndWordOp) hZ
  simp only [evalPrim] at hx hW
  obtain ⟨rw₁, hw₁⟩ := evalProg_unPrim_spec (op := .fstWordOp) hW
  obtain ⟨raCh, haCh⟩ := evalProg_unPrim_spec (op := .sndWordOp) hW
  simp only [evalPrim] at hw₁ haCh
  obtain ⟨rw₁l, hw₁l'⟩ := evalProg_unPrim_spec (op := .wordLen) hw₁
  obtain ⟨rxl, hxl'⟩ := evalProg_unPrim_spec (op := .wordLen) hx
  simp only [evalPrim] at hw₁l' hxl'
  obtain ⟨rwb, hwb⟩ := evalProg_polyEval_comp w₁B hxl hxl'
  obtain ⟨rok1, hok1⟩ := evalProg_binPrim_spec (op := .natLe) hw₁l' hwb
  simp only [evalPrim] at hok1
  have hlogx : Nat.log2 x.length ≤ z.length := (Nat.log2_le_self _).trans hxl
  have hlogw₁ : Nat.log2 w₁.length ≤ z.length := (Nat.log2_le_self _).trans hw₁l
  have hlogwb : Nat.log2 (w₁B.eval x.length) ≤ w₁B.k * (z.length + 2) + Nat.log2 w₁B.c + 1 := by
    have h1 := log2_polyEval_le w₁B x.length
    have h2 := Nat.mul_le_mul_left w₁B.k (show x.length + 2 ≤ z.length + 2 by omega); omega
  have hwb1 : (w₁B.k + 2) ^ 2 * (z.length + 12) ≤ (w₁B.k + 2) ^ 2 * (16 * Z3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hwb2 : w₁B.k * (z.length + 2) ≤ (w₁B.k + 2) ^ 2 * (8 * Z3) :=
    Nat.mul_le_mul (by nlinarith) (by omega)
  have hwb4 : 4 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) =
      (w₁B.k + 2) ^ 2 * (16 * Z3) + 2 * ((w₁B.k + 2) ^ 2 * (8 * Z3)) := by ring
  have hwbc : 8 * (Nat.log2 w₁B.c + 4) + Nat.log2 w₁B.c ≤
      16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by
    have h1 := Nat.le_mul_of_pos_right
      (16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24)) (show 0 < 8 * Z3 by omega)
    have h2 : 16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3) =
        16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
        Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by ring
    omega
  have hok1_m : ∃ r, evalProg O (Ttot / 8)
      (.comp (.mkPair (.comp (.comp (.comp (.prim .fstWordOp) (.prim .sndWordOp)) (.prim .fstWordOp))
        (.prim .wordLen)) (.comp (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp)) (.prim .wordLen))
        (polyEvalProg w₁B))) (.prim .natLe)) (.word z) =
      some (.done (.bool (decide (w₁.length ≤ w₁B.eval x.length))), r) :=
    ⟨_, evalProg_mono (g₂ := Ttot / 8) (by
      dsimp only [Z, x, w₁] at hZl hxl hWl hw₁l hlogx hlogw₁ hlogwb ⊢; simp only [valSize]; omega) hok1⟩
  obtain ⟨rok1', hok1'⟩ := hok1_m
  have htc := evalProg_constVal_spec O (.bool true) (.word z)
  by_cases h1 : w₁.length ≤ w₁B.eval x.length
  · simp only [h1, decide_true, ↓reduceIte] at hok1' ⊢
    obtain ⟨runp, hunp⟩ := eval_unpackWordChainProg O aCh
    obtain ⟨radv, hadv⟩ := evalProg_comp_spec haCh hunp
    have hsq_aCh : (aCh.length + 1) ^ 2 ≤ (z.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have hadv_m : ∃ r, evalProg O (90 * Z3)
        (.comp (.comp (.comp (.prim .fstWordOp) (.prim .sndWordOp)) (.prim .sndWordOp)) unpackWordChainProg)
        (.word z) = some (.done (.list (advs.map LutzVal.word)), r) :=
      ⟨_, evalProg_mono (g₂ := 90 * Z3) (by
        dsimp only [Z, aCh, advs] at hZl hWl haChl hsq_aCh ⊢
        simp only [valSize]
        linarith only [hsq_aCh, hZ2, hZ1, haChl, hWl, hZl, Nat.zero_le z.length]) hadv⟩
    obtain ⟨radv', hadv'⟩ := hadv_m
    obtain ⟨rlen, hlen⟩ := evalProg_unPrim_spec (op := .listLen) hadv'
    simp only [evalPrim, List.length_map] at hlen
    obtain ⟨rM, hM⟩ := evalProg_polyEval_comp M hxl hxl'
    have hc1 := evalProg_constVal_spec O (.nat 1) (.word z)
    obtain ⟨rM1, hM1⟩ := evalProg_binPrim_spec (op := .natAdd) hM hc1
    simp only [evalPrim] at hM1
    obtain ⟨rok2, hok2⟩ := evalProg_binPrim_spec (op := .natEq) hlen hM1
    simp only [evalPrim] at hok2
    have hlogA : Nat.log2 advs.length ≤ z.length := by
      have : advs.length ≤ aCh.length := by dsimp only [advs]; rw [List.length_reverse]; exact hes_len.1
      exact (Nat.log2_le_self _).trans (this.trans haChl)
    have hMm : M.eval x.length ≤ M.eval z.length := M.eval_mono hxl
    have hlogM : Nat.log2 (M.eval x.length) ≤ M.eval z.length := (Nat.log2_le_self _).trans hMm
    have hlogM1 : Nat.log2 (M.eval x.length + 1) ≤ M.eval z.length + 1 := by
      have := Nat.log2_le_self (M.eval x.length + 1); omega
    have hMb1 : (M.k + 2) ^ 2 * (z.length + 12) ≤ (M.k + 2) ^ 2 * (16 * Z3) :=
      Nat.mul_le_mul_left _ (by omega)
    have hMb4 : 4 * ((M.k + 2) ^ 2 * (8 * Z3)) =
        (M.k + 2) ^ 2 * (16 * Z3) + 2 * ((M.k + 2) ^ 2 * (8 * Z3)) := by ring
    have hMc : 8 * (Nat.log2 M.c + 4) ≤
        16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
          Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by
      have h1 := Nat.le_mul_of_pos_right
        (16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
          Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24)) (show 0 < 8 * Z3 by omega)
      have h2 : 16 * (Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
          Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3) =
          16 * ((Nat.log2 w₁B.c + Nat.log2 w₂B.c + Nat.log2 M.c + Nat.log2 t_A.c +
          Nat.log2 innerBudB.c + Nat.log2 innerWitB.c + 24) * (8 * Z3)) := by ring
      omega
    have hl1 : Nat.log2 1 = 0 := by decide
    have hok2_m : ∃ r, evalProg O (Ttot / 8)
        (.comp (.mkPair (.comp (.comp (.comp (.comp (.prim .fstWordOp) (.prim .sndWordOp))
          (.prim .sndWordOp)) unpackWordChainProg) (.prim .listLen))
          (.comp (.mkPair (.comp (.comp (.comp (.prim .fstWordOp) (.prim .fstWordOp))
            (.prim .wordLen)) (polyEvalProg M)) (.constVal (.nat 1))) (.prim .natAdd)))
          (.prim .natEq)) (.word z) =
        some (.done (.bool (decide (advs.length = M.eval x.length + 1))), r) :=
      ⟨_, evalProg_mono (g₂ := Ttot / 8) (by
        dsimp only [Z, x, aCh, advs] at hZl hxl hlogx hlogA hMm hlogM hlogM1 ⊢
        simp only [valSize, hl1]; omega) hok2⟩
    obtain ⟨rok2', hok2'⟩ := hok2_m
    by_cases h2 : advs.length = M.eval x.length + 1
    · simp only [h2, decide_true, ↓reduceIte] at hok2' ⊢
      have hc0 := evalProg_constVal_spec O (.nat 0) (.word z)
      obtain ⟨rtag, htag⟩ := evalProg_binPrim_spec (op := .wordGetBit) hU hc0
      simp only [evalPrim] at htag
      have hl0 : Nat.log2 0 = 0 := by decide
      cases htb : U.getD 0 false with
      | true =>
        dsimp only [U] at htb
        simp only [htb, ↓reduceIte] at htag ⊢
        obtain ⟨rc4, hc4⟩ := eval_ppEl3Case4Prog A w₁B w₂B M t_A innerBudB innerWitB
          (encodeProg V_A) innerCode z
        change evalProg O (Ttot / 4) _ _ = _ at hc4
        obtain ⟨ri3, hi3⟩ := evalProg_ite_true_spec
          (F := ppEl3Case3Prog M t_A (encodeProg V_A)) htag hc4
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hok2' hi3
        obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hok1' hi2
        exact ⟨_, by
          dsimp only [ppEl3VerProg]
          exact evalProg_mono (g₂ := Ttot) (by
            dsimp only [U] at hUl; simp only [valSize, hl0]; omega) hi1⟩
      | false =>
        dsimp only [U] at htb
        simp only [htb, Bool.false_eq_true, ↓reduceIte] at htag ⊢
        obtain ⟨rc3, hc3⟩ := eval_ppEl3Case3Prog hfree w₁B w₂B M t_A innerBudB innerWitB innerCode z h2
        change evalProg O (Ttot / 4) _ _ = _ at hc3
        obtain ⟨ri3, hi3⟩ := evalProg_ite_false_spec
          (T := ppEl3Case4Prog w₂B innerBudB innerWitB innerCode) htag hc3
        obtain ⟨ri2, hi2⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hok2' hi3
        obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hok1' hi2
        exact ⟨_, by
          dsimp only [ppEl3VerProg]
          exact evalProg_mono (g₂ := Ttot) (by
            dsimp only [U] at hUl; simp only [valSize, hl0]; omega) hi1⟩
    · simp only [h2, decide_false, ↓reduceIte] at hok2' ⊢
      dsimp only [ppEl3VerProg]
      obtain ⟨ri2, hi2⟩ := evalProg_ite_false_spec hok2' htc
      obtain ⟨ri1, hi1⟩ := evalProg_ite_true_spec (F := .constVal (.bool true)) hok1' hi2
      exact ⟨_, evalProg_mono (g₂ := Ttot) (by simp only [valSize]; omega) hi1⟩
  · simp only [h1, decide_false, ↓reduceIte] at hok1' ⊢
    dsimp only [ppEl3VerProg]
    obtain ⟨ri1, hi1⟩ := evalProg_ite_false_spec hok1' htc
    exact ⟨_, evalProg_mono (g₂ := Ttot) (by simp only [valSize]; omega) hi1⟩

/-- Every language in `P/poly` lies in `EL_3`: `Σ_3^{P, A} ⊆ Σ_2^{P, A ⊕ SAT}`
(Balcázar–Book–Schöning 1986 / Lutz 1997). -/
theorem lutz97_ppoly_subset_el3 {A : Lang} (hPP : InPPoly A) : InEL 3 A := by
  classical
  rcases hPP with ⟨V_A, t_A, a_A, hfreeVA, hadvA⟩
  intro L hL
  rcases hL with ⟨B₁, w₁B, hB₁_s2, hLspec⟩
  rcases hB₁_s2 with ⟨B₂, w₂B, hB₂_s1, hB₁spec⟩
  rcases (inSigmaP_one_iff A _).mp hB₂_s1 with ⟨V, tV, w₃B, hVtot, hB₂spec⟩
  let lenXW₁ : PolyBound := ((PolyBound.linear 2).add w₁B).add (PolyBound.const 2)
  let lenXW₁W₂ : PolyBound := (((PolyBound.const 2).mul lenXW₁).add (w₂B.comp lenXW₁)).add (PolyBound.const 2)
  let lenXW₁W₂W₃ : PolyBound :=
    (((PolyBound.const 2).mul lenXW₁W₂).add (w₃B.comp lenXW₁W₂)).add (PolyBound.const 2)
  let M : PolyBound := (lenXW₁W₂W₃.add (tV.comp lenXW₁W₂W₃)).add (PolyBound.const 4)
  let aChainMax : PolyBound :=
    (((PolyBound.const 2).mul (a_A.comp M)).add (PolyBound.const 2)).mul (M.add (PolyBound.const 1))
  let wAll : PolyBound := (((PolyBound.const 2).mul w₁B).add aChainMax).add (PolyBound.const 4)
  let innerV := ppInnerVerProg V V_A tV w₃B
  let innerCode := encodeProg innerV
  have hfreeInner : isOracleFree innerV = true := isOracleFree_ppInnerVerProg tV w₃B hfreeVA
  let innerArgMax : PolyBound := (((PolyBound.const 2).mul lenXW₁W₂).add (PolyBound.linear 1)).add (PolyBound.const 4)
  let innerWitB : PolyBound := w₃B.comp lenXW₁W₂
  let innerZMax : PolyBound := (((PolyBound.const 2).mul innerArgMax).add innerWitB).add (PolyBound.const 4)
  let innerBudB : PolyBound := (ppInnerBud V tV t_A w₃B).comp innerZMax
  let uAll : PolyBound := (M.add (w₂B.comp lenXW₁)).add (PolyBound.const 4)
  let advOk (x aCh : Word) : Prop :=
    let advs := (decodeWordChain aCh).reverse
    advs.length = M.eval x.length + 1 ∧
    ∀ q : Word, q.length ≤ M.eval x.length →
      runBool emptyOracle (t_A.eval q.length) V_A (pairWord q (advs.getD q.length [])) = some (A q)
  let Bnew : Lang := fun Z =>
    let x := fstWord Z; let W := sndWord Z; let w₁ := fstWord W; let aCh := sndWord W
    decide (w₁.length ≤ w₁B.eval x.length ∧ advOk x aCh ∧ B₁ (pairWord x w₁) = true)
  refine ⟨Bnew, wAll, ?_, ?_⟩
  · -- Prove `InSigmaP (joinOracle A satOracle) 1 (fun Z => !Bnew Z)`
    refine (inSigmaP_one_iff (joinOracle A satOracle) _).mpr
      ⟨ppEl3VerProg w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode,
       ppEl3TotBud w₁B w₂B M t_A innerBudB innerWitB (encodeProg V_A) innerCode,
       uAll, fun z => ?_, fun Z => ?_⟩
    · obtain ⟨r, hr⟩ := eval_ppEl3VerProg (A := A) hfreeVA w₁B w₂B M t_A innerBudB innerWitB innerCode z
      exact ⟨_, by unfold runBool runVal; rw [hr]⟩
    · set x := fstWord Z
      set W := sndWord Z
      set w₁ := fstWord W
      set aCh := sndWord W
      set advs := (decodeWordChain aCh).reverse
      have hxl : x.length ≤ Z.length := fstWord_length_le Z
      have hWl : W.length ≤ Z.length := sndWord_length_le Z
      have haChl : aCh.length ≤ Z.length := (sndWord_length_le W).trans hWl
      have hM_bound : ∀ w₂ w₃ : Word, w₁.length ≤ w₁B.eval x.length →
          w₂.length ≤ w₂B.eval (pairWord x w₁).length →
          w₃.length ≤ w₃B.eval (pairWord (pairWord x w₁) w₂).length →
          (pairWord x w₁).length ≤ lenXW₁.eval x.length ∧
          (pairWord (pairWord x w₁) w₂).length ≤ lenXW₁W₂.eval x.length ∧
          w₃.length ≤ innerWitB.eval x.length ∧
          (pairWord (pairWord (pairWord x w₁) w₂) w₃).length + 1 +
            tV.eval (pairWord (pairWord (pairWord x w₁) w₂) w₃).length ≤ M.eval x.length + 1 := by
        intro w₂ w₃ hw₁ hw₂ hw₃
        have h1 : (pairWord x w₁).length ≤ lenXW₁.eval x.length := by
          have ha1 := ((PolyBound.linear 2).add w₁B).le_add (PolyBound.const 2) x.length
          have ha2 := (PolyBound.linear 2).le_add w₁B x.length
          have hl2 : (PolyBound.linear 2).eval x.length = 2 * (x.length + 1) := by
            simp [PolyBound.linear, PolyBound.eval]
          have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          simp only [pairWord_length]; dsimp only [lenXW₁]; omega
        have hw₂' : w₂.length ≤ (w₂B.comp lenXW₁).eval x.length :=
          hw₂.trans ((w₂B.eval_mono h1).trans (w₂B.le_comp lenXW₁ x.length))
        have h2 : (pairWord (pairWord x w₁) w₂).length ≤ lenXW₁W₂.eval x.length := by
          have ha1 := (((PolyBound.const 2).mul lenXW₁).add (w₂B.comp lenXW₁)).le_add (PolyBound.const 2) x.length
          have ha2 := ((PolyBound.const 2).mul lenXW₁).le_add (w₂B.comp lenXW₁) x.length
          have hm2 := (PolyBound.const 2).eval_mul lenXW₁ x.length
          have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          have hlen := pairWord_length (pairWord x w₁) w₂
          dsimp only [lenXW₁W₂]; rw [hc2] at hm2; omega
        have h3 : w₃.length ≤ innerWitB.eval x.length :=
          hw₃.trans ((w₃B.eval_mono h2).trans (w₃B.le_comp lenXW₁W₂ x.length))
        have h4 : (pairWord (pairWord (pairWord x w₁) w₂) w₃).length ≤ lenXW₁W₂W₃.eval x.length := by
          have ha1 := (((PolyBound.const 2).mul lenXW₁W₂).add (w₃B.comp lenXW₁W₂)).le_add
            (PolyBound.const 2) x.length
          have ha2 := ((PolyBound.const 2).mul lenXW₁W₂).le_add (w₃B.comp lenXW₁W₂) x.length
          have hm2 := (PolyBound.const 2).eval_mul lenXW₁W₂ x.length
          have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          have hlen := pairWord_length (pairWord (pairWord x w₁) w₂) w₃
          dsimp only [lenXW₁W₂W₃, innerWitB] at h3 ⊢; rw [hc2] at hm2; omega
        have ht := (tV.eval_mono h4).trans (tV.le_comp lenXW₁W₂W₃ x.length)
        have ha1 := (lenXW₁W₂W₃.add (tV.comp lenXW₁W₂W₃)).le_add (PolyBound.const 4) x.length
        have ha2 := lenXW₁W₂W₃.le_add (tV.comp lenXW₁W₂W₃) x.length
        have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
        refine ⟨h1, h2, h3, ?_⟩
        dsimp only [M]; omega
      have hsat_equiv : ∀ w₂ : Word, w₁.length ≤ w₁B.eval x.length →
          w₂.length ≤ w₂B.eval (pairWord x w₁).length → advOk x aCh →
          (satOracle (pairWord (natToWord innerCode)
            (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh)
              (pairWord (List.replicate (innerBudB.eval Z.length) true)
                (List.replicate (innerWitB.eval Z.length) true)))) = true ↔
            (!B₂ (pairWord (pairWord x w₁) w₂)) = true) := by
        intro w₂ hw₁ hw₂ hadv
        have hB2 := hB₂spec (pairWord (pairWord x w₁) w₂)
        dsimp only at hB2
        rw [satOracle_spec, hB2]
        simp only [innerCode, decodeProg_encodeProg, List.length_replicate]
        have hxw₁w₂_le : (pairWord (pairWord x w₁) w₂).length ≤ lenXW₁W₂.eval Z.length :=
          ((hM_bound w₂ [] hw₁ hw₂ (Nat.zero_le _)).2.1).trans (lenXW₁W₂.eval_mono hxl)
        have harg_le : (pairWord (pairWord (pairWord x w₁) w₂) aCh).length ≤ innerArgMax.eval Z.length := by
          have ha1 := (((PolyBound.const 2).mul lenXW₁W₂).add (PolyBound.linear 1)).le_add
            (PolyBound.const 4) Z.length
          have ha2 := ((PolyBound.const 2).mul lenXW₁W₂).le_add (PolyBound.linear 1) Z.length
          have hm2 := (PolyBound.const 2).eval_mul lenXW₁W₂ Z.length
          have hl1 : (PolyBound.linear 1).eval Z.length = 1 * (Z.length + 1) := by
            simp [PolyBound.linear, PolyBound.eval]
          have hc2 : (PolyBound.const 2).eval Z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
          have hc4 : (PolyBound.const 4).eval Z.length = 4 := by simp [PolyBound.const, PolyBound.eval]
          have hlen := pairWord_length (pairWord (pairWord x w₁) w₂) aCh
          dsimp only [innerArgMax]; rw [hc2] at hm2; omega
        constructor
        · rintro ⟨w₃, hw₃_m, r, hev⟩
          have hz_le : (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃).length ≤
              innerZMax.eval Z.length := by
            have ha1 := (((PolyBound.const 2).mul innerArgMax).add innerWitB).le_add (PolyBound.const 4) Z.length
            have ha2 := ((PolyBound.const 2).mul innerArgMax).le_add innerWitB Z.length
            have hm2 := (PolyBound.const 2).eval_mul innerArgMax Z.length
            have hc2 : (PolyBound.const 2).eval Z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
            have hc4 : (PolyBound.const 4).eval Z.length = 4 := by simp [PolyBound.const, PolyBound.eval]
            have hlen := pairWord_length (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃
            dsimp only [innerZMax]; rw [hc2] at hm2; omega
          have hbud_le : (ppInnerBud V tV t_A w₃B).eval
              (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃).length ≤
              innerBudB.eval Z.length :=
            ((ppInnerBud V tV t_A w₃B).eval_mono hz_le).trans
              ((ppInnerBud V tV t_A w₃B).le_comp innerZMax Z.length)
          rw [evalProg_oracleFree (lookupTable []) (totalOracle emptyOracle) _ hfreeInner] at hev
          by_cases hw₃ : w₃.length ≤ w₃B.eval (pairWord (pairWord x w₁) w₂).length
          · have hMb := (hM_bound w₂ w₃ hw₁ hw₂ hw₃).2.2.2
            obtain ⟨rv, hv⟩ := eval_ppInnerVerProg (V := V) (tV := tV) (t_A := t_A) (w₃B := w₃B)
              hfreeVA (pairWord (pairWord x w₁) w₂) aCh w₃
              (fun q hq => by rw [hadv.1]; omega)
              (fun q hq => hadv.2 q (by omega))
            have hv' := evalProg_mono hbud_le hv
            rw [hev] at hv'
            simp only [Option.some.injEq, Prod.mk.injEq, EvalRes.done.injEq, LutzVal.bool.injEq] at hv'
            have hok := hv'.1.symm
            simp only [hw₃, decide_true, Bool.true_and] at hok
            unfold evalAcceptsBool at hok
            cases hrun : evalProg (totalOracle A) (tV.eval (pairWord (pairWord (pairWord x w₁) w₂) w₃).length)
                V (.word (pairWord (pairWord (pairWord x w₁) w₂) w₃)) with
            | none => rw [hrun] at hok; cases hok
            | some p0 =>
              rcases p0 with ⟨res0, r0⟩; rw [hrun] at hok
              cases res0 with
              | need _ => cases hok
              | done val0 =>
                cases val0 with
                | bool b0 =>
                  cases b0 with
                  | false => cases hok
                  | true => exact ⟨w₃, hw₃, by unfold runBool runVal; rw [hrun]⟩
                | _ => cases hok
          · exfalso
            let z0 := pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃
            have hfalse : ∃ r', evalProg (totalOracle emptyOracle)
                ((ppInnerBud V tV t_A w₃B).eval z0.length) innerV (.word z0) =
                some (.done (.bool false), r') := by
              let O0 := totalOracle emptyOracle
              set T := (ppInnerTMax V tV t_A).eval z0.length
              set Z3 := (z0.length + 1) ^ 3
              set Btot := (ppInnerBud V tV t_A w₃B).eval z0.length
              have hargl0 : (pairWord (pairWord (pairWord x w₁) w₂) aCh).length ≤ z0.length := by
                simpa [z0] using fstWord_length_le z0
              have hw₃l0 : w₃.length ≤ z0.length := by simpa [z0] using sndWord_length_le z0
              have hxwl0 : (pairWord (pairWord x w₁) w₂).length ≤ z0.length :=
                (show (pairWord (pairWord x w₁) w₂).length ≤
                  (pairWord (pairWord (pairWord x w₁) w₂) aCh).length by
                  simpa using fstWord_length_le (pairWord (pairWord (pairWord x w₁) w₂) aCh)).trans hargl0
              have hZ10 : z0.length + 1 ≤ Z3 := by dsimp only [Z3]; exact Nat.le_self_pow (by decide) _
              have hbg0 := ppInnerBud_ge V tV t_A w₃B z0.length
              have hC0 : (4 * (tV.k + 2) ^ 2 + 4 * (w₃B.k + 2) ^ 2 +
                  16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) + 800) * (8 * Z3) =
                  4 * (tV.k + 2) ^ 2 * (8 * Z3) + 4 * (w₃B.k + 2) ^ 2 * (8 * Z3) +
                  16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) + 800 * (8 * Z3) := by ring
              rw [hC0] at hbg0
              have harg0 := evalProg_prim_spec O0 .fstWordOp (.word z0)
              have hw₃0 := evalProg_prim_spec O0 .sndWordOp (.word z0)
              simp only [evalPrim, z0, fstWord_pairWord, sndWord_pairWord] at harg0 hw₃0
              obtain ⟨rxw0, hxw0⟩ := evalProg_unPrim_spec (op := .fstWordOp) harg0
              simp only [evalPrim, fstWord_pairWord] at hxw0
              obtain ⟨rw₃l0', hw₃l0'⟩ := evalProg_unPrim_spec (op := .wordLen) hw₃0
              obtain ⟨rxwl0', hxwl0'⟩ := evalProg_unPrim_spec (op := .wordLen) hxw0
              simp only [evalPrim] at hw₃l0' hxwl0'
              obtain ⟨rwb0, hwb0⟩ := evalProg_polyEval_comp w₃B hxwl0 hxwl0'
              obtain ⟨rok0, hok0⟩ := evalProg_binPrim_spec (op := .natLe) hw₃l0' hwb0
              simp only [evalPrim, hw₃, decide_false] at hok0
              have hlogw₃0 : Nat.log2 w₃.length ≤ z0.length := (Nat.log2_le_self _).trans hw₃l0
              have hlogxw0 : Nat.log2 (pairWord (pairWord x w₁) w₂).length ≤ z0.length :=
                (Nat.log2_le_self _).trans hxwl0
              have hlogwb0 : Nat.log2 (w₃B.eval (pairWord (pairWord x w₁) w₂).length) ≤
                  w₃B.k * (z0.length + 2) + Nat.log2 w₃B.c + 1 := by
                have h1 := log2_polyEval_le w₃B (pairWord (pairWord x w₁) w₂).length
                have h2 := Nat.mul_le_mul_left w₃B.k
                  (show (pairWord (pairWord x w₁) w₂).length + 2 ≤ z0.length + 2 by omega)
                omega
              have hwb10 : (w₃B.k + 2) ^ 2 * (z0.length + 12) ≤ (w₃B.k + 2) ^ 2 * (16 * Z3) :=
                Nat.mul_le_mul_left _ (by omega)
              have hwb20 : w₃B.k * (z0.length + 2) ≤ (w₃B.k + 2) ^ 2 * (8 * Z3) :=
                Nat.mul_le_mul (by nlinarith) (by omega)
              have hwb40 : 4 * (w₃B.k + 2) ^ 2 * (8 * Z3) =
                  (w₃B.k + 2) ^ 2 * (16 * Z3) + 2 * ((w₃B.k + 2) ^ 2 * (8 * Z3)) := by ring
              have hwbc0 : 16 * (Nat.log2 w₃B.c + 4) ≤
                  16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8) * (8 * Z3) := by
                have := Nat.le_mul_of_pos_right (16 * (Nat.log2 tV.c + Nat.log2 w₃B.c + 8))
                  (show 0 < 8 * Z3 by omega)
                omega
              have hfc0 := evalProg_constVal_spec O0 (.bool false) (.word z0)
              obtain ⟨ri0, hi0⟩ := evalProg_ite_false_spec (T := ppInnerIsAccProg V V_A tV) hok0 hfc0
              exact ⟨_, evalProg_mono (g₂ := Btot) (by simp only [valSize]; omega) hi0⟩
            obtain ⟨r', hf'⟩ := hfalse
            have hf'' := evalProg_mono hbud_le hf'
            rw [hev] at hf''; cases hf''
        · rintro ⟨w₃, hw₃, hrun⟩
          have hw₃_m : w₃.length ≤ innerWitB.eval Z.length :=
            ((hM_bound w₂ w₃ hw₁ hw₂ hw₃).2.2.1).trans (innerWitB.eval_mono hxl)
          have hz_le : (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃).length ≤
              innerZMax.eval Z.length := by
            have ha1 := (((PolyBound.const 2).mul innerArgMax).add innerWitB).le_add (PolyBound.const 4) Z.length
            have ha2 := ((PolyBound.const 2).mul innerArgMax).le_add innerWitB Z.length
            have hm2 := (PolyBound.const 2).eval_mul innerArgMax Z.length
            have hc2 : (PolyBound.const 2).eval Z.length = 2 := by simp [PolyBound.const, PolyBound.eval]
            have hc4 : (PolyBound.const 4).eval Z.length = 4 := by simp [PolyBound.const, PolyBound.eval]
            have hlen := pairWord_length (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃
            dsimp only [innerZMax]; rw [hc2] at hm2; omega
          have hbud_le : (ppInnerBud V tV t_A w₃B).eval
              (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh) w₃).length ≤
              innerBudB.eval Z.length :=
            ((ppInnerBud V tV t_A w₃B).eval_mono hz_le).trans
              ((ppInnerBud V tV t_A w₃B).le_comp innerZMax Z.length)
          have hMb := (hM_bound w₂ w₃ hw₁ hw₂ hw₃).2.2.2
          obtain ⟨rv, hv⟩ := eval_ppInnerVerProg (V := V) (tV := tV) (t_A := t_A) (w₃B := w₃B)
            hfreeVA (pairWord (pairWord x w₁) w₂) aCh w₃
            (fun q hq => by rw [hadv.1]; omega)
            (fun q hq => hadv.2 q (by omega))
          unfold runBool runVal at hrun
          cases hev : evalProg (totalOracle A) (tV.eval (pairWord (pairWord (pairWord x w₁) w₂) w₃).length)
              V (.word (pairWord (pairWord (pairWord x w₁) w₂) w₃)) with
          | none => rw [hev] at hrun; cases hrun
          | some p0 =>
            rcases p0 with ⟨res0, r0⟩; rw [hev] at hrun
            cases res0 with
            | need _ => cases hrun
            | done val0 =>
              cases val0 with
              | bool b0 =>
                simp only [Option.some.injEq] at hrun; subst hrun
                rw [hev] at hv
                simp only [evalAcceptsBool, hw₃, decide_true, Bool.true_and] at hv
                have hv' := evalProg_mono hbud_le hv
                rw [evalProg_oracleFree (totalOracle emptyOracle) (lookupTable []) _ hfreeInner] at hv'
                exact ⟨w₃, hw₃_m, _, hv'⟩
              | _ => cases hrun
      have huAll_ge : M.eval x.length + (w₂B.comp lenXW₁).eval x.length + 4 ≤ uAll.eval Z.length := by
        have ha1 := (M.add (w₂B.comp lenXW₁)).le_add (PolyBound.const 4) Z.length
        have ha2 := M.le_add (w₂B.comp lenXW₁) Z.length
        have hc4 : (PolyBound.const 4).eval Z.length = 4 := by simp [PolyBound.const, PolyBound.eval]
        have hm1 := M.eval_mono hxl
        have hm2 := (w₂B.comp lenXW₁).eval_mono hxl
        dsimp only [uAll]; omega
      constructor
      · intro hnotB
        by_cases hw₁ : w₁.length ≤ w₁B.eval x.length
        · by_cases hlen : advs.length = M.eval x.length + 1
          · by_cases hadv2 : ∀ q : Word, q.length ≤ M.eval x.length →
                runBool emptyOracle (t_A.eval q.length) V_A
                  (pairWord q (advs.getD q.length [])) = some (A q)
            · have hadv : advOk x aCh := ⟨hlen, hadv2⟩
              have hnotB₁ : (!B₁ (pairWord x w₁)) = true := by
                by_contra hb
                have hb1 : B₁ (pairWord x w₁) = true := by
                  cases h : B₁ (pairWord x w₁) <;> simp_all
                have hBn : Bnew Z = true := by
                  dsimp only [Bnew, x, W, w₁, aCh]
                  exact decide_eq_true ⟨hw₁, hadv, hb1⟩
                dsimp only at hnotB; rw [hBn] at hnotB; cases hnotB
              rcases (hB₁spec (pairWord x w₁)).mp hnotB₁ with ⟨w₂, hw₂, hB₂⟩
              have hw₂_le : (true :: w₂).length ≤ uAll.eval Z.length := by
                have h1 := (hM_bound w₂ [] hw₁ hw₂ (Nat.zero_le _)).1
                have h2 : w₂.length ≤ (w₂B.comp lenXW₁).eval x.length :=
                  hw₂.trans ((w₂B.eval_mono h1).trans (w₂B.le_comp lenXW₁ x.length))
                simp only [List.length_cons]; omega
              refine ⟨true :: w₂, hw₂_le, ?_⟩
              obtain ⟨r, hr⟩ := eval_ppEl3VerProg (A := A) hfreeVA w₁B w₂B M t_A innerBudB innerWitB
                innerCode (pairWord Z (true :: w₂))
              simp only [fstWord_pairWord, sndWord_pairWord, List.getD_cons_zero, List.drop_succ_cons,
                List.drop_zero] at hr
              have hsat_f : satOracle (pairWord (natToWord innerCode)
                  (pairWord (pairWord (pairWord (pairWord x w₁) w₂) aCh)
                    (pairWord (List.replicate (innerBudB.eval Z.length) true)
                      (List.replicate (innerWitB.eval Z.length) true)))) = false := by
                rw [Bool.eq_false_iff]; intro ht
                have hnb2 := (hsat_equiv w₂ hw₁ hw₂ hadv).mp ht
                rw [hB₂] at hnb2; cases hnb2
              dsimp only [x, W, w₁, aCh, advs] at hw₁ hw₂ hlen hsat_f
              simp only [hw₁, hlen, hw₂, hsat_f, decide_true, ↓reduceIte,
                Bool.not_false, Bool.true_and] at hr
              unfold runBool runVal; rw [hr]
            · push Not at hadv2
              rcases hadv2 with ⟨q, hqm, hbad⟩
              have hq_le : (false :: q).length ≤ uAll.eval Z.length := by
                simp only [List.length_cons]; omega
              refine ⟨false :: q, hq_le, ?_⟩
              obtain ⟨r, hr⟩ := eval_ppEl3VerProg (A := A) hfreeVA w₁B w₂B M t_A innerBudB innerWitB
                innerCode (pairWord Z (false :: q))
              simp only [fstWord_pairWord, sndWord_pairWord, List.getD_cons_zero, List.drop_succ_cons,
                List.drop_zero, Bool.false_eq_true, ↓reduceIte] at hr
              have hsim_f : simMatchesBool (evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A
                  (.word (pairWord q (advs.getD q.length [])))) (A q) = false := by
                unfold simMatchesBool
                cases hev : evalProg (totalOracle emptyOracle) (t_A.eval q.length) V_A
                    (.word (pairWord q (advs.getD q.length []))) with
                | none => rfl
                | some p0 =>
                  rcases p0 with ⟨res0, r0⟩
                  cases res0 with
                  | need _ => rfl
                  | done val0 =>
                    cases val0 with
                    | bool b0 =>
                      rw [decide_eq_false_iff_not]; intro heq; subst heq
                      exact hbad (by unfold runBool runVal; rw [hev])
                    | _ => rfl
              dsimp only [x, W, w₁, aCh, advs] at hw₁ hlen hqm hsim_f
              simp only [hw₁, hlen, hqm, hsim_f, decide_true, ↓reduceIte,
                Bool.not_false, Bool.true_and] at hr
              unfold runBool runVal; rw [hr]
          · refine ⟨[], Nat.zero_le _, ?_⟩
            obtain ⟨r, hr⟩ := eval_ppEl3VerProg (A := A) hfreeVA w₁B w₂B M t_A innerBudB innerWitB
              innerCode (pairWord Z [])
            simp only [fstWord_pairWord, sndWord_pairWord] at hr
            dsimp only [x, W, w₁, aCh, advs] at hw₁ hlen
            simp only [hw₁, hlen, ↓reduceIte] at hr
            unfold runBool runVal; rw [hr]
        · refine ⟨[], Nat.zero_le _, ?_⟩
          obtain ⟨r, hr⟩ := eval_ppEl3VerProg (A := A) hfreeVA w₁B w₂B M t_A innerBudB innerWitB
            innerCode (pairWord Z [])
          simp only [fstWord_pairWord, sndWord_pairWord] at hr
          dsimp only [x, W, w₁] at hw₁
          simp only [hw₁, ↓reduceIte] at hr
          unfold runBool runVal; rw [hr]
      · rintro ⟨U, _, hacc⟩
        by_contra hnb
        have hBn : Bnew Z = true := by cases h : Bnew Z <;> simp_all
        dsimp only [Bnew, x, W, w₁, aCh] at hBn
        rcases decide_eq_true_eq.mp hBn with ⟨hw₁, hadv, hB₁⟩
        obtain ⟨r, hr⟩ := eval_ppEl3VerProg (A := A) hfreeVA w₁B w₂B M t_A innerBudB innerWitB
          innerCode (pairWord Z U)
        simp only [fstWord_pairWord, sndWord_pairWord] at hr
        unfold runBool runVal at hacc; rw [hr] at hacc
        simp only [Option.some.injEq] at hacc
        have hlen : advs.length = M.eval x.length + 1 := hadv.1
        dsimp only [x, W, w₁, aCh, advs] at hw₁ hlen
        simp only [hw₁, hlen, ↓reduceIte] at hacc
        cases htb : U.getD 0 false with
        | true =>
          simp only [htb, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hacc
          rcases hacc with ⟨hw₂, hsat_f⟩
          have hnotB₂ : (!B₂ (pairWord (pairWord x w₁) (U.drop 1))) = true := by
            by_contra hb2
            have hb2' : B₂ (pairWord (pairWord x w₁) (U.drop 1)) = true := by simpa using hb2
            have hnb1 := (hB₁spec (pairWord x w₁)).mpr ⟨U.drop 1, hw₂, hb2'⟩
            dsimp only [x, W, w₁] at hnb1
            rw [hB₁] at hnb1; cases hnb1
          have hst := (hsat_equiv (U.drop 1) hw₁ hw₂ hadv).mpr hnotB₂
          rw [hsat_f] at hst; cases hst
        | false =>
          simp only [htb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
            Bool.not_eq_true'] at hacc
          rcases hacc with ⟨hqm, hsim_f⟩
          have hok := hadv.2 (U.drop 1) hqm
          unfold runBool runVal at hok
          cases hev : evalProg (totalOracle emptyOracle) (t_A.eval (U.drop 1).length) V_A
              (.word (pairWord (U.drop 1)
                ((decodeWordChain (sndWord (sndWord Z))).reverse.getD (U.drop 1).length []))) with
          | none => rw [hev] at hok; cases hok
          | some p0 =>
            rcases p0 with ⟨res0, r0⟩; rw [hev] at hok
            cases res0 with
            | need _ => cases hok
            | done val0 =>
              cases val0 with
              | bool b0 =>
                simp only [Option.some.injEq] at hok; subst hok
                rw [hev] at hsim_f
                simp [simMatchesBool] at hsim_f
              | _ => cases hok
  · intro x
    rw [hLspec x]
    constructor
    · rintro ⟨w₁, hw₁, hB₁⟩
      choose α hαlen hαok using hadvA
      set m := M.eval x.length
      set advList := (List.range (m + 1)).map α
      set aCh := encodeWordChain advList.reverse
      have haCh_le : aCh.length ≤ aChainMax.eval x.length := by
        have h1 := encodeWordChain_length_le (a_A.eval m) advList.reverse fun s hs => by
          rcases List.mem_map.mp (List.mem_reverse.mp hs) with ⟨k, hk, rfl⟩
          exact (hαlen k).trans (a_A.eval_mono (Nat.le_of_lt_succ (List.mem_range.mp hk)))
        have hlen_l : advList.reverse.length = m + 1 := by simp [advList]
        rw [hlen_l] at h1
        have hm := (((PolyBound.const 2).mul (a_A.comp M)).add (PolyBound.const 2)).eval_mul
          (M.add (PolyBound.const 1)) x.length
        have ha1 := ((PolyBound.const 2).mul (a_A.comp M)).le_add (PolyBound.const 2) x.length
        have hm2 := (PolyBound.const 2).eval_mul (a_A.comp M) x.length
        have hca := a_A.le_comp M x.length
        have haM := M.le_add (PolyBound.const 1) x.length
        have hc1 : (PolyBound.const 1).eval x.length = 1 := by simp [PolyBound.const, PolyBound.eval]
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        dsimp only [aChainMax, aCh, m] at h1 ⊢; rw [← hm]; rw [hc2] at hm2
        exact h1.trans (Nat.mul_le_mul (by omega) (by omega))
      have hW_le : (pairWord w₁ aCh).length ≤ wAll.eval x.length := by
        have ha1 := (((PolyBound.const 2).mul w₁B).add aChainMax).le_add (PolyBound.const 4) x.length
        have ha2 := ((PolyBound.const 2).mul w₁B).le_add aChainMax x.length
        have hm2 := (PolyBound.const 2).eval_mul w₁B x.length
        have hc2 : (PolyBound.const 2).eval x.length = 2 := by simp [PolyBound.const, PolyBound.eval]
        have hc4 : (PolyBound.const 4).eval x.length = 4 := by simp [PolyBound.const, PolyBound.eval]
        simp only [pairWord_length]; dsimp only [wAll]; rw [hc2] at hm2; omega
      refine ⟨pairWord w₁ aCh, hW_le, ?_⟩
      dsimp only [Bnew]; simp only [fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
      refine ⟨hw₁, ⟨?_, ?_⟩, hB₁⟩
      · rw [decodeWordChain_encodeWordChain, List.reverse_reverse]; simp [advList, m]
      · intro q hq
        rw [decodeWordChain_encodeWordChain, List.reverse_reverse]
        rw [list_getD_range_map α (m + 1) q.length [] (by omega)]
        exact hαok q.length q rfl
    · rintro ⟨W, _, hBnew⟩
      dsimp only [Bnew] at hBnew
      simp only [fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq] at hBnew
      exact ⟨fstWord W, hBnew.1, hBnew.2.2⟩

/-- Every sparse language lies in `EL_3` (`SPARSE ⊆ P/poly ⊆ EL_3`). -/
theorem lutz97_sparse_subset_el3 {A : Lang} (hS : IsSparse A) : InEL 3 A :=
  lutz97_ppoly_subset_el3 (lutz97_sparse_subset_ppoly hS)

/-! ## Section 2: `SPARSE` and `TALLY` Have `p`-Measure Zero -/

/-- Generic budget-uniform iteration runner for `evalIter`: if each step `f k ↦ f (k + 1)`
succeeds in budget `stepB`, then `n` iterations succeed in `n * (stepB + 1)`. -/
theorem evalIter_run_of_step {O : Word → Option Bool} {S : LutzProg} {stepB : ℕ}
    (f : ℕ → LutzVal) :
    ∀ n : ℕ, (∀ k < n, ∃ r, evalProg O stepB S (f k) = some (.done (f (k + 1)), r)) →
      ∃ r, evalIter O (n * (stepB + 1)) n S (f 0) = some (.done (f n), r) := by
  intro n
  induction n generalizing f with
  | zero => intro _; exact ⟨0, by simp [evalIter]⟩
  | succ m ih =>
    intro hstep
    obtain ⟨r0, h0⟩ := hstep 0 (Nat.zero_lt_succ m)
    obtain ⟨r1, h1⟩ := ih (fun k => f (k + 1)) (fun k hk => hstep (k + 1) (Nat.succ_lt_succ hk))
    have hshift := evalProg_shift (m * (stepB + 1)) h0
    have hr0 := evalProg_rem_lt h0
    have hmin : min (r0 + m * (stepB + 1)) (stepB + m * (stepB + 1)) = r0 + m * (stepB + 1) := by omega
    have h1s := evalIter_shift r0 h1
    have hcomm : m * (stepB + 1) + r0 = r0 + m * (stepB + 1) := Nat.add_comm _ _
    rw [hcomm] at h1s
    have hbud : (m + 1) * (stepB + 1) = (stepB + m * (stepB + 1)) + 1 := by ring
    rw [hbud]
    exact ⟨r1 + r0, by simp only [evalIter, hshift, hmin, h1s]⟩

/-- Monotonicity of `Nat.log2`. -/
theorem log2_le_of_le {a b : ℕ} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_contra hgt
    have hlt : Nat.log2 b < Nat.log2 a := by omega
    have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
    have h2 : b < 2 ^ (Nat.log2 b + 1) := Nat.lt_log2_self
    have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) (by omega)
    omega

/-- Value-size bound for a rational quotient of naturals `(a : ℚ) / (b : ℚ)`. -/
theorem valSize_rat_div (a b : ℕ) :
    valSize (.rat ((a : ℚ) / (b : ℚ))) ≤ Nat.log2 a + Nat.log2 b + 4 := by
  by_cases hb : b = 0
  · subst hb
    have hl1 : Nat.log2 1 = 0 := by decide
    simp [valSize, hl1]
  · set q : ℚ := (a : ℚ) / (b : ℚ)
    have hcross : q.num.natAbs * b = a * q.den := by
      have h1 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
        have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have hbd : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
        have hnd := Rat.num_div_den q
        have : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by rw [hnd]
        field_simp [hqd, hbd] at this; linarith
      have h2 : q.num * (b : ℤ) = (a : ℤ) * (q.den : ℤ) := by exact_mod_cast h1
      have h3 := congrArg Int.natAbs h2
      simpa [Int.natAbs_mul] using h3
    have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
    have hdvd : q.den ∣ b := by
      have hdiv : q.den ∣ q.num.natAbs * b := ⟨a, by rw [hcross, Nat.mul_comm]⟩
      exact hcop.symm.dvd_of_dvd_mul_left hdiv
    have hnum_le : q.num.natAbs ≤ a := by
      rcases hdvd with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := by omega
        rw [hk', Nat.mul_zero] at hk
        exact hb hk
      have hna : q.num.natAbs * k = a := by
        have hqpos : 0 < q.den := Nat.pos_of_ne_zero q.den_nz
        have hmul : q.num.natAbs * k * q.den = a * q.den := by
          calc q.num.natAbs * k * q.den = q.num.natAbs * (q.den * k) := by ring
            _ = q.num.natAbs * b := by rw [← hk]
            _ = a * q.den := hcross
        exact Nat.eq_of_mul_eq_mul_right hqpos hmul
      have hle : q.num.natAbs ≤ q.num.natAbs * k := Nat.le_mul_of_pos_right _ hkpos
      omega
    have hden_le : q.den ≤ b := Nat.le_of_dvd (Nat.pos_of_ne_zero hb) hdvd
    have h1 := log2_le_of_le hnum_le
    have h2 := log2_le_of_le hden_le
    change Nat.log2 q.num.natAbs + Nat.log2 q.den + 2 ≤ Nat.log2 a + Nat.log2 b + 4
    omega

/-- The `p`-martingale `d(w) = 3^{w.count false} / 2^{|w|}` that succeeds on every sparse language. -/
def sparseMart : Martingale where
  val w := ((3 ^ (w.count false) : ℕ) : ℚ) / ((2 ^ w.length : ℕ) : ℚ)
  nonneg w := by positivity
  fair w := by
    have hcf : (w ++ [false]).count false = w.count false + 1 := by simp [List.count_append]
    have hct : (w ++ [true]).count false = w.count false := by simp [List.count_append]
    rw [hcf, hct]
    simp only [List.length_append, List.length_singleton, Nat.pow_add, Nat.pow_one,
      Nat.cast_mul, Nat.cast_ofNat]
    have h2 : ((2 ^ w.length : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [h2]; ring

private def sparseStepProg : LutzProg :=
  -- State: `(w, (idx, num))`
  let wP : LutzProg := .prim .fst
  let st : LutzProg := .prim .snd
  let idxP : LutzProg := .comp st (.prim .fst)
  let numP : LutzProg := .comp st (.prim .snd)
  let bitP : LutzProg := .comp (.mkPair wP idxP) (.prim .wordGetBit)
  let idx1 : LutzProg := .comp (.mkPair idxP (.constVal (.nat 1))) (.prim .natAdd)
  let num3 : LutzProg := .comp (.mkPair (.constVal (.nat 3)) numP) (.prim .natMul)
  let numNext : LutzProg := .ite bitP numP num3
  .mkPair wP (.mkPair idx1 numNext)

private def sparseMartProg : LutzProg :=
  let init : LutzProg := .mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.nat 1)))
  let loop : LutzProg := .iter (.comp (.prim .fst) (.prim .wordLen)) sparseStepProg
  let numP : LutzProg := .comp (.comp (.comp init loop) (.prim .snd)) (.prim .snd)
  let denP : LutzProg := .comp (.prim .wordLen) (.prim .natPow2)
  .comp (.mkPair numP denP) (.prim .ratMk)

private theorem isOracleFree_sparseMartProg : isOracleFree sparseMartProg = true := rfl

private lemma count_false_take_succ (w : Word) {k : ℕ} (hk : k < w.length) :
    (w.take (k + 1)).count false = (w.take k).count false + if w.getD k false then 0 else 1 := by
  rw [List.take_add_one, list_getD_eq_getElem w k false hk, List.getElem?_eq_getElem hk,
    Option.toList_some, List.count_append, List.count_singleton]
  cases w[k] <;> simp

private lemma three_pow_le_four_pow (k : ℕ) : 3 ^ k ≤ 2 ^ (2 * k) := by
  have h4 : 2 ^ (2 * k) = 4 ^ k := by rw [Nat.pow_mul]
  rw [h4]; exact Nat.pow_le_pow_left (by decide) k

private lemma log2_three_pow_le (k : ℕ) : Nat.log2 (3 ^ k) ≤ 2 * k := by
  by_cases hk : k = 0
  · subst hk; decide
  · have h1 := three_pow_le_four_pow k
    have h2 := log2_le_of_le h1
    simpa [Nat.log2_two_pow] using h2

private theorem eval_sparseStepProg (O : Word → Option Bool) (w : Word) {k : ℕ} (hk : k < w.length) :
    let num := 3 ^ ((w.take k).count false)
    let num' := 3 ^ ((w.take (k + 1)).count false)
    ∃ r, evalProg O (40 * w.length + 80) sparseStepProg
      (.pair (.word w) (.pair (.nat k) (.nat num))) =
      some (.done (.pair (.word w) (.pair (.nat (k + 1)) (.nat num'))), r) := by
  dsimp only
  set num := 3 ^ ((w.take k).count false)
  set num' := 3 ^ ((w.take (k + 1)).count false)
  set v0 : LutzVal := .pair (.word w) (.pair (.nat k) (.nat num))
  have hlogk : Nat.log2 k ≤ w.length := (Nat.log2_le_self _).trans (Nat.le_of_lt hk)
  have hlogk1 : Nat.log2 (k + 1) ≤ w.length := (Nat.log2_le_self _).trans hk
  have hcnt : (w.take k).count false ≤ w.length :=
    (List.count_le_length).trans (by simp)
  have hlogn : Nat.log2 num ≤ 2 * w.length := (log2_three_pow_le _).trans (by omega)
  have hlogn' : Nat.log2 num' ≤ 2 * w.length :=
    (log2_three_pow_le _).trans (by
      have : (w.take (k + 1)).count false ≤ w.length := (List.count_le_length).trans (by simp)
      omega)
  have hl1 : Nat.log2 1 = 0 := by decide
  have hl3 : Nat.log2 3 = 1 := by decide
  have hw := evalProg_prim_spec O .fst v0
  have hst := evalProg_prim_spec O .snd v0
  simp only [evalPrim, v0] at hw hst
  obtain ⟨ridx, hidx⟩ := evalProg_unPrim_spec (op := .fst) hst
  obtain ⟨rnum, hnum⟩ := evalProg_unPrim_spec (op := .snd) hst
  simp only [evalPrim] at hidx hnum
  obtain ⟨rbit, hbit⟩ := evalProg_binPrim_spec (op := .wordGetBit) hw hidx
  simp only [evalPrim] at hbit
  have hc1 := evalProg_constVal_spec O (.nat 1) v0
  obtain ⟨ridx1, hidx1⟩ := evalProg_binPrim_spec (op := .natAdd) hidx hc1
  simp only [evalPrim] at hidx1
  have hnum'_eq : (if w.getD k false then num else 3 * num) = num' := by
    dsimp only [num, num']; rw [count_false_take_succ w hk]
    cases w.getD k false <;> simp [Nat.pow_succ, Nat.mul_comm]
  have hnext : ∃ r, evalProg O (24 * w.length + 40)
      (.ite (.comp (.mkPair (.prim .fst) (.comp (.prim .snd) (.prim .fst))) (.prim .wordGetBit))
        (.comp (.prim .snd) (.prim .snd))
        (.comp (.mkPair (.constVal (.nat 3)) (.comp (.prim .snd) (.prim .snd))) (.prim .natMul)))
      v0 = some (.done (.nat num'), r) := by
    cases hb : w.getD k false with
    | true =>
      rw [hb] at hbit hnum'_eq; simp only [↓reduceIte] at hnum'_eq; rw [← hnum'_eq]
      obtain ⟨ri, hi⟩ := evalProg_ite_true_spec
        (F := .comp (.mkPair (.constVal (.nat 3)) (.comp (.prim .snd) (.prim .snd))) (.prim .natMul))
        hbit hnum
      exact ⟨_, evalProg_mono (g₂ := 24 * w.length + 40) (by simp only [valSize]; omega) hi⟩
    | false =>
      rw [hb] at hbit hnum'_eq; simp only [Bool.false_eq_true, ↓reduceIte] at hnum'_eq; rw [← hnum'_eq]
      have hc3 := evalProg_constVal_spec O (.nat 3) v0
      obtain ⟨r3, h3⟩ := evalProg_binPrim_spec (op := .natMul) hc3 hnum
      simp only [evalPrim] at h3
      obtain ⟨ri, hi⟩ := evalProg_ite_false_spec (T := .comp (.prim .snd) (.prim .snd)) hbit h3
      have hlog3n : Nat.log2 (3 * num) ≤ 2 * w.length := by rw [hnum'_eq]; exact hlogn'
      exact ⟨_, evalProg_mono (g₂ := 24 * w.length + 40) (by simp only [valSize, hl3]; omega) hi⟩
  obtain ⟨rn, hn⟩ := hnext
  obtain ⟨rp1, hp1⟩ := evalProg_mkPair_spec hidx1 hn
  obtain ⟨rp2, hp2⟩ := evalProg_mkPair_spec hw hp1
  exact ⟨_, by
    dsimp only [sparseStepProg]
    exact evalProg_mono (g₂ := 40 * w.length + 80) (by simp only [valSize, hl1]; omega) hp2⟩

/-- Explicit `PTimeMartingale` computing `sparseMart`. -/
def sparsePTimeMartingale : PTimeMartingale where
  toMartingale := sparseMart
  prog := sparseMartProg
  bound := ⟨160, 2⟩
  oracleFree := isOracleFree_sparseMartProg
  computes w := by
    let O := totalOracle emptyOracle
    have hl0 : Nat.log2 0 = 0 := by decide
    have hl1 : Nat.log2 1 = 0 := by decide
    have hid := evalProg_id_spec O (.word w)
    have hc0 := evalProg_constVal_spec O (.nat 0) (.word w)
    have hc1 := evalProg_constVal_spec O (.nat 1) (.word w)
    obtain ⟨rp0, hp0⟩ := evalProg_mkPair_spec hc0 hc1
    obtain ⟨ri0, hi0⟩ := evalProg_mkPair_spec hid hp0
    have hst0 := evalProg_prim_spec O .fst (.pair (.word w) (.pair (.nat 0) (.nat 1)))
    simp only [evalPrim] at hst0
    obtain ⟨rlen0, hlen0⟩ := evalProg_unPrim_spec (op := .wordLen) hst0
    simp only [evalPrim] at hlen0
    obtain ⟨rit, hit⟩ := evalIter_run_of_step (O := O) (S := sparseStepProg)
      (stepB := 40 * w.length + 80)
      (fun k => .pair (.word w) (.pair (.nat k) (.nat (3 ^ ((w.take k).count false))))) w.length
      (fun k hk => eval_sparseStepProg O w hk)
    simp only [List.take_zero, List.count_nil, Nat.pow_zero, List.take_length] at hit
    obtain ⟨rloop, hloop⟩ := evalProg_iter_spec hlen0 hit
    obtain ⟨rc1, hc1'⟩ := evalProg_comp_spec hi0 hloop
    obtain ⟨rs1, hs1⟩ := evalProg_unPrim_spec (op := .snd) hc1'
    obtain ⟨rs2, hs2⟩ := evalProg_unPrim_spec (op := .snd) hs1
    simp only [evalPrim] at hs1 hs2
    have hwl := evalProg_prim_spec O .wordLen (.word w)
    simp only [evalPrim] at hwl
    obtain ⟨rden, hden⟩ := evalProg_unPrim_spec (op := .natPow2) hwl
    simp only [evalPrim] at hden
    obtain ⟨rrat, hrat⟩ := evalProg_binPrim_spec (op := .ratMk) hs2 hden
    simp only [evalPrim] at hrat
    have hlogw : Nat.log2 w.length ≤ w.length := Nat.log2_le_self _
    have hlog3 : Nat.log2 (3 ^ w.count false) ≤ 2 * w.length :=
      (log2_three_pow_le _).trans (by have := List.count_le_length (a := false) (l := w); omega)
    have hlog2 : Nat.log2 (2 ^ w.length) = w.length := Nat.log2_two_pow
    have hval_rat : valSize (.rat (((3 ^ w.count false : ℕ) : ℚ) / ((2 ^ w.length : ℕ) : ℚ))) ≤
        4 * w.length + 6 := by
      have h1 := valSize_rat_div (3 ^ w.count false) (2 ^ w.length)
      omega
    have hbud : w.length * (40 * w.length + 80 + 1) + 40 * w.length + 100 ≤
        160 * (w.length + 1) ^ 2 := by nlinarith
    have hfinal := evalProg_mono (g₂ := (⟨160, 2⟩ : PolyBound).eval w.length)
      (by simp only [valSize] at hval_rat; simp only [PolyBound.eval, valSize, hl0, hl1, hlog2]; omega) hrat
    unfold runRat runVal sparseMartProg sparseMart; dsimp only
    rw [hfinal]

private lemma wordToNat_lt_two_pow_succ_iff (w : Word) (m : ℕ) :
    wordToNat w < 2 ^ (m + 1) - 1 ↔ w.length ≤ m := by
  have hge : 2 ^ w.length - 1 ≤ wordToNat w := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u b ih =>
      rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hlt : wordToNat w < 2 ^ (w.length + 1) - 1 := by
    induction w using List.reverseRecOn with
    | nil => simp
    | append_singleton u b ih =>
      rw [wordToNat_append_singleton, List.length_append, List.length_singleton, Nat.pow_succ]
      have h1 : 1 ≤ 2 ^ (u.length + 1) := Nat.one_le_two_pow
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  constructor
  · intro h
    by_contra hgt
    have hge1 : m + 1 ≤ w.length := by omega
    have hp : 2 ^ (m + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by decide) hge1
    omega
  · intro hle
    have hp : 2 ^ (w.length + 1) ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private lemma count_true_charPrefix_eq_census (A : Lang) (m : ℕ) :
    (charPrefix A (2 ^ (m + 1) - 1)).count true = census A m := by
  have hpref : ∀ n, (charPrefix A n).count true = ((List.range n).filter (fun i => A (natToWord i))).length := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [charPrefix, List.count_append, List.count_singleton, List.range_succ, List.filter_append,
        List.length_append, ih]
      cases h : A (natToWord k) <;> simp [h]
  rw [hpref, ← length_filter_allWordsUpTo A m]
  have hmap : ((List.range (2 ^ (m + 1) - 1)).map natToWord).Nodup :=
    List.Nodup.map (fun a b h => by simpa using congrArg wordToNat h) List.nodup_range
  have hsub1 : ∀ w ∈ (List.range (2 ^ (m + 1) - 1)).map natToWord, w ∈ allWordsUpTo m := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨i, hi, rfl⟩
    rw [mem_allWordsUpTo_iff, ← wordToNat_lt_two_pow_succ_iff, wordToNat_natToWord]
    exact List.mem_range.mp hi
  have hsub2 : ∀ w ∈ allWordsUpTo m, w ∈ (List.range (2 ^ (m + 1) - 1)).map natToWord := by
    intro w hw
    refine List.mem_map.mpr ⟨wordToNat w, List.mem_range.mpr ?_, natToWord_wordToNat w⟩
    exact (wordToNat_lt_two_pow_succ_iff w m).mpr ((mem_allWordsUpTo_iff m w).mp hw)
  have hperm := (List.perm_ext_iff_of_nodup hmap (allWordsUpTo_nodup m)).mpr (fun w => ⟨hsub1 w, hsub2 w⟩)
  have hf := (hperm.filter A).length_eq
  rw [List.filter_map, List.length_map] at hf
  exact hf

/-- Every sparse language is defeated by `sparsePTimeMartingale`, so `μ_p(SPARSE) = 0`
(Lutz 1992 / 1997). -/
theorem lutz97_sparse_has_p_measure_zero : HasPMeasureZero {A : Lang | IsSparse A} := by
  refine ⟨sparsePTimeMartingale, fun A hS B => ?_⟩
  rcases hS with ⟨p, hp⟩
  obtain ⟨K, hK⟩ : ∃ K : ℕ, B ≤ (K : ℚ) := by
    refine ⟨B.num.natAbs, ?_⟩
    have hden_pos : (0 : ℚ) < (B.den : ℚ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero B.den_nz)
    have hden_ge1 : (1 : ℚ) ≤ (B.den : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero B.den_nz
    have hnum_le : (B.num : ℚ) ≤ (B.num.natAbs : ℚ) := by
      rw [← Int.cast_natCast]; exact Int.cast_le.mpr Int.le_natAbs
    have h0 : (0 : ℚ) ≤ (B.num.natAbs : ℚ) := Nat.cast_nonneg _
    calc B = (B.num : ℚ) / (B.den : ℚ) := (Rat.num_div_den B).symm
      _ ≤ (B.num.natAbs : ℚ) := by rw [div_le_iff₀ hden_pos]; nlinarith
  let qB : PolyBound := ((PolyBound.const 3).mul ((PolyBound.linear 1).mul p)).add
    (PolyBound.const (3 * K + 20))
  obtain ⟨m₀, hm₀⟩ := exists_poly_le_two_pow qB
  set m := max m₀ 2
  have hm : qB.eval m ≤ 2 ^ m := hm₀ m (le_max_left _ _)
  set N := 2 ^ (m + 1) - 1
  have h2m : 4 ≤ 2 ^ m := by
    have : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    exact this
  have hN_ge : 2 ^ m ≤ N := by
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
    dsimp only [N]; omega
  have hcen_le : census A m ≤ (m + 1) * p.eval m := census_le_of_sparse hp m
  have hq_ge : 3 * ((m + 1) * p.eval m) + (3 * K + 20) ≤ qB.eval m := by
    have ha := ((PolyBound.const 3).mul ((PolyBound.linear 1).mul p)).le_add (PolyBound.const (3 * K + 20)) m
    have hm3 := (PolyBound.const 3).eval_mul ((PolyBound.linear 1).mul p) m
    have hm1 := (PolyBound.linear 1).eval_mul p m
    have hc3 : (PolyBound.const 3).eval m = 3 := by simp [PolyBound.const, PolyBound.eval]
    have hl1 : (PolyBound.linear 1).eval m = m + 1 := by simp [PolyBound.linear, PolyBound.eval]
    have hcK : (PolyBound.const (3 * K + 20)).eval m = 3 * K + 20 := by
      simp [PolyBound.const, PolyBound.eval]
    dsimp only [qB]; rw [hc3] at hm3; rw [hl1] at hm1; omega
  have hcnt_sum : (charPrefix A N).count false + (charPrefix A N).count true = N := by
    have h1 : ∀ w : Word, w.count false + w.count true = w.length := by
      intro w; induction w with | nil => rfl | cons b bs ih => cases b <;> simp <;> omega
    rw [h1, charPrefix_length]
  have ht_eq : (charPrefix A N).count true = census A m := count_true_charPrefix_eq_census A m
  set F := (charPrefix A N).count false
  have h3F : 2 * N + 3 * K ≤ 3 * F := by omega
  have hpow : (K * 2 ^ N) ^ 3 ≤ (3 ^ F) ^ 3 := by
    have hK3_all : ∀ t : ℕ, t ≤ 3 ^ t := by
      intro t; induction t with
      | zero => decide
      | succ j ih =>
        rw [Nat.pow_succ]; have : 1 ≤ 3 ^ j := Nat.one_le_pow j 3 (by decide); omega
    have hK3 : K ≤ 3 ^ K := hK3_all K
    have h1 : (K * 2 ^ N) ^ 3 = K ^ 3 * 8 ^ N := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm N 3, Nat.pow_mul]
    have h2 : K ^ 3 ≤ 27 ^ K := by
      have : (3 ^ K) ^ 3 = 27 ^ K := by rw [← Nat.pow_mul, Nat.mul_comm K 3, Nat.pow_mul]
      rw [← this]; exact Nat.pow_le_pow_left hK3 3
    have h3 : 8 ^ N ≤ 9 ^ N := Nat.pow_le_pow_left (by decide) N
    have h4 : 27 ^ K * 9 ^ N = 3 ^ (2 * N + 3 * K) := by
      have h27 : 27 ^ K = 3 ^ (3 * K) := by rw [Nat.pow_mul]
      have h9 : 9 ^ N = 3 ^ (2 * N) := by rw [Nat.pow_mul]
      rw [h27, h9, ← Nat.pow_add, Nat.add_comm]
    have h5 : (3 ^ F) ^ 3 = 3 ^ (3 * F) := by rw [← Nat.pow_mul, Nat.mul_comm F 3]
    rw [h1, h5]
    exact (Nat.mul_le_mul h2 h3).trans (by rw [h4]; exact Nat.pow_le_pow_right (by decide) h3F)
  have hle_nat : K * 2 ^ N ≤ 3 ^ F := by
    by_contra hlt
    have hlt' : 3 ^ F < K * 2 ^ N := by omega
    have hpow' : (3 ^ F) ^ 3 < (K * 2 ^ N) ^ 3 := Nat.pow_lt_pow_left hlt' (by decide)
    omega
  refine ⟨N, hK.trans ?_⟩
  change (K : ℚ) ≤ ((3 ^ F : ℕ) : ℚ) / ((2 ^ (charPrefix A N).length : ℕ) : ℚ)
  rw [charPrefix_length, le_div_iff₀ (by positivity : (0 : ℚ) < ((2 ^ N : ℕ) : ℚ))]
  exact_mod_cast hle_nat

/-- Every tally language is sparse, so `μ_p(TALLY) = 0`. -/
theorem lutz97_tally_has_p_measure_zero : HasPMeasureZero {A : Lang | IsTally A} :=
  hasPMeasureZero_mono (fun _ hT => tally_isSparse hT) lutz97_sparse_has_p_measure_zero

end PNP.Lutz97

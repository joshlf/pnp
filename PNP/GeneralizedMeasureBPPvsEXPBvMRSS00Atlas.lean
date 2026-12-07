/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BvMRSS00SharpnessAndWitnessTheorem
import PNP.NaturalProofsBarrier
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.GrandBarrierSynthesis

/-!
# Unified BvMRSS (2000) Generalized Measure & `BPP` vs. `EXP` Atlas

This module is the fifth and capstone file formalizing Harry Buhrman, Dieter van Melkebeek,
Kenneth W. Regan, D. Sivakumar, and Martin Strauss, *"A Generalization of Resource-Bounded
Measure, with Application to the BPP vs. EXP Problem"*, *SIAM Journal on Computing*
**30**(2):576–601, 2000 (`doi:10.1137/s0097539798343891`; extended abstract in *15th STACS '98*,
LNCS 1373, pp. 161–171, 1998, `doi:10.1007/bfb0028558`), together with five live public `PNP`
bridges:

1. **Bridge 1 (`bvmrss00_bridge_natural_proofs_barrier`):**
   Pairs BvMRSS non-monotonic betting-game measure conservation, `¬ HasBetMeasureZero InEXP`, and
   the `EXP ⊆ P/poly → ¬ HasBetMeasureZero InPPoly` obstruction with Razborov–Rudich natural proofs
   (`razborov_rudich_natural_proofs_barrier`) and anti-large circuit hardness
   (`firstHardTable_useful_yet_anti_large`, `firstHardTable_anti_large_against_quasipoly`).
2. **Bridge 2 (`bvmrss00_bridge_constructive_karp_lipton`):**
   Connects the BvMRSS `EXP ⊆ P/poly` measure-zero obstruction
   (`bvmrss00_exp_in_ppoly_blocks_zero_measure`,
   `bvmrss00_ppoly_bet_measure_zero_implies_exp_not_in_ppoly`) with
   `PNP.ConstructiveKarpLipton.inP_implies_inPPoly`, choice-free Shannon non-uniform separation
   (`diagonalHardLang_not_inPPoly`), and witness-circuit Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$
   collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`).
3. **Bridge 3 (`bvmrss00_bridge_finite_automata`):**
   Proves substantively that every singleton language `{L}` with `InEXP L` has both classical Lutz
   `p₂`-measure zero and non-monotonic `p₂`-betting-game measure zero
   (`bvmrss00_singleton_exp_has_measure_zero`), compiles every finite DFA list language
   `PNP.FiniteAutomata.decideWord words` directly into `InEXP` (`finiteAutomata_decideWord_inEXP`)
   with `p₂`-betting-game measure zero (and places `decideWord []` directly inside `InBPP`), and
   pairs this with `list_language_regular` and `diagonal_language_regular`.
4. **Bridge 4 (`bvmrss00_bridge_cks_aptime_pspace`):**
   Connects the BvMRSS `BPP` vs. `EXP` betting-game dichotomy and `kExpLang` `EXP`-completeness
   with Chandra–Kozen–Stockmeyer (1981)'s `APTIME = PSPACE`, `ALOGSPACE ⊆ P`, and
   `APSPACE ⊆ EXPTIME` simulations (`aptime_pspace_simulations`, `alogspace_subset_p_fixpoint`,
   `apspace_subset_exptime_fixpoint`).
5. **Bridge 5 (`bvmrss00_bridge_grand_barrier_synthesis`, Peano-consistency isolated):**
   Unites non-monotonic betting-game conservation, `¬ HasBetMeasureZero InEXP`, the
   `EXP ⊆ P/poly` measure-zero obstruction, and the `BPP` vs. `EXP` zero-one dichotomy with the
   active-variable SAT and Shannon non-uniform conjuncts of
   `unconditional_constructive_separations_choice_free` and `four_barrier_and_escape_route_synthesis`
   from `PNP.GrandBarrierSynthesis`.

**Scope & Axiom Boundary.** The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
premise is isolated strictly to Bridge 5 and the unified atlas theorem
`generalized_measure_bpp_vs_exp_bvmrss00_atlas`. All core BvMRSS (2000) theorems, sharpness
contrasts, executable `decide` witnesses, and Bridges 1–4 are completely unconditional and
independent of Peano consistency. Open unrelativized separations (`BPP ≠ EXP`, `EXP ⊄ P/poly`,
and whether non-monotonic `p₂`-betting-game measure zero is closed under binary unions) remain
open and are neither claimed nor assumed.
-/

set_option autoImplicit false

namespace PNP.GeneralizedMeasureBPPvsEXPBvMRSS00Atlas

open PNP.BvMRSS00

/-! ## Section 1: Substantive `EXP` Singleton Measure Zero & Finite-Automata Compilations -/

/-- Exact `LutzMartingale` doubling on every bit matching a fixed target language `L`. -/
def singletonLutzMart (L : Lang) : LutzMartingale where
  val w := if (List.range w.length).all (fun i => w.getD i false == L (natToWord i))
    then (2 : ℚ) ^ w.length else 0
  nonneg w := by
    split_ifs <;> positivity
  fair w := by
    have hsplit : ∀ b : Bool,
        ((List.range (w ++ [b]).length).all
          (fun i => (w ++ [b]).getD i false == L (natToWord i))) =
        (((List.range w.length).all (fun i => w.getD i false == L (natToWord i))) &&
          (b == L (natToWord w.length))) := by
      intro b
      simp only [List.length_append, List.length_singleton, List.range_succ, List.all_append,
        List.all_cons, List.all_nil, Bool.and_true]
      congr 1
      · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
        constructor <;> intro hall i hi
        · have hilt : i < w.length := List.mem_range.mp hi
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt] using hall i hi
        · have hilt : i < w.length := List.mem_range.mp hi
          simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt] using hall i hi
      · simp [List.getD_eq_getElem?_getD]
    rw [hsplit false, hsplit true]
    simp only [List.length_append, List.length_singleton]
    by_cases hw : (List.range w.length).all (fun i => w.getD i false == L (natToWord i)) = true
    · simp only [hw, Bool.true_and, ↓reduceIte]
      cases L (natToWord w.length) <;> simp [pow_succ] <;> ring
    · simp only [Bool.eq_false_iff.mpr hw, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      ring

private def singletonStepProg (P : BvProg) : BvProg :=
  let wP := BvProg.prim .fst
  let iP := bvUn .fst (.prim .snd)
  let okP := bvUn .snd (.prim .snd)
  let bitW := bvBin .wordGetBit wP iP
  let bitL := .comp (bvUn .natToWord iP) P
  let nextOk := bvBin .boolAnd okP (bvBoolEq bitW bitL)
  .mkPair wP (.mkPair (bvBin .natAdd iP (.constVal (.nat 1))) nextOk)

private def singletonValProg (P : BvProg) : BvProg :=
  let init := .mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.bool true)))
  let loop := .iter (bvUn .wordLen (.prim .fst)) (singletonStepProg P)
  let out := .ite (bvUn .snd (.prim .snd))
    (bvUn .ratOfNat (bvUn .natPow2 (bvUn .wordLen (.prim .fst))))
    (.constVal (.rat 0))
  .comp init (.comp loop out)

/-- Every single language `L ∈ InEXP` has both classical Lutz `p₂`-measure zero and non-monotonic
`p₂`-betting-game measure zero. -/
theorem bvmrss00_singleton_exp_has_measure_zero {L : Lang} (hL : InEXP L) :
    HasLutzMeasureZero {L} ∧ HasBetMeasureZero {L} := by
  rcases hL with ⟨P, p, hP⟩
  let tb : PolyBound := ⟨p.c * 2 ^ p.k + 12, max p.k 1⟩
  let hmart : LutzP2Martingale :=
    { mart := singletonLutzMart L
      valProg := singletonValProg P
      timeBound := tb
      valProg_spec := fun w => by
        set Llog := Nat.log2 (w.length + 1)
        set okFun : ℕ → Bool := fun k =>
          (List.range k).all (fun i => w.getD i false == L (natToWord i))
        have hposP : 1 ≤ 2 ^ p.eval (Llog + 1) := Nat.one_le_two_pow
        set stepF := 2 ^ p.eval (Llog + 1) + 20
        have hstep : ∀ k < w.length, evalProg stepF (singletonStepProg P)
            (.pair (.word w) (.pair (.nat k) (.bool (okFun k)))) =
            some (.pair (.word w) (.pair (.nat (k + 1)) (.bool (okFun (k + 1))))) := by
          intro k hk
          set v := BvVal.pair (.word w) (.pair (.nat k) (.bool (okFun k)))
          have hlen_k : (natToWord k).length ≤ Llog + 1 := by
            have hlo := two_pow_sub_one_le_wordToNat (natToWord k)
            rw [wordToNat_natToWord] at hlo
            have hlog : w.length + 1 < 2 ^ (Llog + 1) := Nat.lt_log2_self
            by_contra hgt
            have h1 := Nat.pow_le_pow_right (n := 2) (by omega)
              (by omega : Llog + 2 ≤ (natToWord k).length)
            have h2 : 2 ^ (Llog + 2) = 2 * 2 ^ (Llog + 1) := by rw [Nat.pow_succ]; ring
            have hp := Nat.one_le_two_pow (n := Llog + 1)
            omega
          have hfuel_k : 2 ^ p.eval (natToWord k).length ≤ 2 ^ p.eval (Llog + 1) :=
            Nat.pow_le_pow_right (by omega) (PolyBound.eval_mono p hlen_k)
          have hwP : evalProg 1 (.prim .fst) v = some (.word w) := by simp [evalProg, evalPrim, v]
          have hsnd : evalProg 1 (.prim .snd) v = some (.pair (.nat k) (.bool (okFun k))) := by
            simp [evalProg, evalPrim, v]
          have hiP := evalProg_bvUn hsnd (op := .fst) rfl (fuel := 2) (le_refl _)
          have hokP := evalProg_bvUn hsnd (op := .snd) rfl (fuel := 2) (le_refl _)
          have hbitW := evalProg_bvBin hwP hiP (op := .wordGetBit) rfl (fuel := 4) (by omega) (by omega)
          have hntw := evalProg_bvUn hiP (op := .natToWord) rfl (fuel := 3) (le_refl _)
          have hbitL := evalProg_comp' hntw (evalProg_mono hfuel_k (hP (natToWord k)))
            (fuel := 2 ^ p.eval (Llog + 1) + 5) (by omega) (by omega)
          have heqB := evalProg_bvBoolEq hbitW hbitL
            (fuel := 2 ^ p.eval (Llog + 1) + 10) (by omega) (by omega)
          have hnextOk : evalProg (2 ^ p.eval (Llog + 1) + 14)
              (bvBin .boolAnd (bvUn .snd (.prim .snd))
                (bvBoolEq (bvBin .wordGetBit (.prim .fst) (bvUn .fst (.prim .snd)))
                  (.comp (bvUn .natToWord (bvUn .fst (.prim .snd))) P))) v =
              some (.bool (okFun (k + 1))) := by
            have h1 := evalProg_bvBin hokP heqB (op := .boolAnd) rfl
              (fuel := 2 ^ p.eval (Llog + 1) + 14) (by omega) (by omega)
            have hok_succ : (okFun k && (w.getD k false == L (natToWord k))) = okFun (k + 1) := by
              simp only [okFun, List.range_succ, List.all_append, List.all_cons, List.all_nil,
                Bool.and_true]
            rwa [hok_succ] at h1
          have hnextK := evalProg_bvBin hiP (evalProg_const' (.nat 1) v (le_refl 1))
            (op := .natAdd) rfl (fuel := 4) (by omega) (by omega)
          exact evalProg_mkPair' hwP (evalProg_mkPair' hnextK hnextOk
            (fuel := 2 ^ p.eval (Llog + 1) + 16) (by omega) (by omega))
            (by dsimp [stepF]; omega) (by dsimp [stepF]; omega)
        have hcnt : evalProg 2 (bvUn .wordLen (.prim .fst))
            (.pair (.word w) (.pair (.nat 0) (.bool (okFun 0)))) = some (.nat w.length) := by
          simp [evalProg, evalPrim, bvUn]
        have hit := evalProg_iter'
          (f := fun k => .pair (.word w) (.pair (.nat k) (.bool (okFun k))))
          hcnt hstep (fuel := w.length + stepF + 4) (by omega) (by omega)
        have hinit : evalProg 4
            (.mkPair .id (.mkPair (.constVal (.nat 0)) (.constVal (.bool true)))) (.word w) =
            some (.pair (.word w) (.pair (.nat 0) (.bool (okFun 0)))) := by
          simp [evalProg, okFun]
        have hout : evalProg 6
            (.ite (bvUn .snd (.prim .snd))
              (bvUn .ratOfNat (bvUn .natPow2 (bvUn .wordLen (.prim .fst))))
              (.constVal (.rat 0)))
            (.pair (.word w) (.pair (.nat w.length) (.bool (okFun w.length)))) =
            some (.rat ((singletonLutzMart L).val w)) := by
          set vEnd := BvVal.pair (.word w) (.pair (.nat w.length) (.bool (okFun w.length)))
          have hc : evalProg 2 (bvUn .snd (.prim .snd)) vEnd = some (.bool (okFun w.length)) := by
            simp [evalProg, evalPrim, bvUn, vEnd]
          refine evalProg_ite' hc (fB := 5) ?_ (by omega) (by omega)
          unfold singletonLutzMart
          dsimp only
          change evalProg 5 (if okFun w.length then _ else _) vEnd =
            some (.rat (if okFun w.length = true then (2 : ℚ) ^ w.length else 0))
          cases okFun w.length
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact evalProg_const' (.rat 0) vEnd (by omega)
          · simp only [↓reduceIte]
            have hpw : evalProg 4 (bvUn .ratOfNat (bvUn .natPow2 (bvUn .wordLen (.prim .fst))))
                vEnd = some (.rat ((2 ^ w.length : ℕ) : ℚ)) := by
              simp [evalProg, evalPrim, bvUn, vEnd]
            have hcast : ((2 ^ w.length : ℕ) : ℚ) = (2 : ℚ) ^ w.length := by push_cast; rfl
            rw [hcast] at hpw
            exact evalProg_mono (by omega) hpw
        have hfuel : w.length + stepF + 12 ≤ 2 ^ tb.eval Llog := by
          have hw_lt : w.length + 1 < 2 ^ (Llog + 1) := Nat.lt_log2_self
          have hpow1 : (Llog + 2) ^ p.k ≤ (2 * (Llog + 1)) ^ p.k :=
            Nat.pow_le_pow_left (by omega) p.k
          have hpow2 : (2 * (Llog + 1)) ^ p.k = 2 ^ p.k * (Llog + 1) ^ p.k := Nat.mul_pow _ _ _
          have h1 : (Llog + 1) ^ p.k ≤ (Llog + 1) ^ max p.k 1 :=
            Nat.pow_le_pow_right (by omega) (le_max_left _ _)
          have h2 : Llog + 1 ≤ (Llog + 1) ^ max p.k 1 := by
            simpa using Nat.pow_le_pow_right (n := Llog + 1) (by omega) (le_max_right p.k 1)
          have hpe_le : p.eval (Llog + 1) ≤ (p.c * 2 ^ p.k) * (Llog + 1) ^ max p.k 1 :=
            calc p.c * (Llog + 2) ^ p.k
                ≤ p.c * (2 ^ p.k * (Llog + 1) ^ p.k) := Nat.mul_le_mul_left p.c (hpow2 ▸ hpow1)
              _ ≤ p.c * (2 ^ p.k * (Llog + 1) ^ max p.k 1) :=
                  Nat.mul_le_mul_left p.c (Nat.mul_le_mul_left _ h1)
              _ = (p.c * 2 ^ p.k) * (Llog + 1) ^ max p.k 1 := by ring
          have hpos_m : 1 ≤ (Llog + 1) ^ max p.k 1 := Nat.one_le_pow _ _ (by omega)
          have htb_ge : p.eval (Llog + 1) + Llog + 10 ≤ tb.eval Llog := by
            have htb_def : tb.eval Llog = (p.c * 2 ^ p.k + 12) * (Llog + 1) ^ max p.k 1 := rfl
            have hsplit : (p.c * 2 ^ p.k + 12) * (Llog + 1) ^ max p.k 1 =
                (p.c * 2 ^ p.k) * (Llog + 1) ^ max p.k 1 + 12 * (Llog + 1) ^ max p.k 1 :=
              Nat.add_mul _ _ _
            omega
          have hpow_ge : 2 ^ (p.eval (Llog + 1) + Llog + 10) ≤ 2 ^ tb.eval Llog :=
            Nat.pow_le_pow_right (by omega) htb_ge
          have hsplit2 : 2 ^ (p.eval (Llog + 1) + Llog + 10) =
              2 ^ p.eval (Llog + 1) * 2 ^ (Llog + 1) * 512 := by
            rw [show p.eval (Llog + 1) + Llog + 10 = p.eval (Llog + 1) + (Llog + 1) + 9 by omega,
              Nat.pow_add, Nat.pow_add]
          have hpA : 1 ≤ 2 ^ p.eval (Llog + 1) := Nat.one_le_two_pow
          have hpB : 1 ≤ 2 ^ (Llog + 1) := Nat.one_le_two_pow
          have hprod : w.length + (2 ^ p.eval (Llog + 1) + 20) + 12 ≤
              2 ^ p.eval (Llog + 1) * 2 ^ (Llog + 1) * 512 := by
            have h1' : w.length ≤ 2 ^ (Llog + 1) := by omega
            have h2' : 2 ^ (Llog + 1) ≤ 2 ^ p.eval (Llog + 1) * 2 ^ (Llog + 1) :=
              Nat.le_mul_of_pos_left _ hpA
            have h3' : 2 ^ p.eval (Llog + 1) ≤ 2 ^ p.eval (Llog + 1) * 2 ^ (Llog + 1) :=
              Nat.le_mul_of_pos_right _ hpB
            have h4' : 1 ≤ 2 ^ p.eval (Llog + 1) * 2 ^ (Llog + 1) := Nat.mul_pos hpA hpB
            omega
          exact le_trans hprod (hsplit2 ▸ hpow_ge)
        exact evalProg_comp' hinit (evalProg_comp' hit hout (fuel := w.length + stepF + 8)
          (by omega) (by omega)) (by omega) (by omega) }
  have hLutz : HasLutzMeasureZero {L} := by
    refine ⟨hmart, fun A hA => ?_⟩
    have hEq : A = L := hA
    subst hEq
    intro M
    obtain ⟨B, hB⟩ := rat_exists_nat_ge M
    refine ⟨B, ?_⟩
    change M ≤ (singletonLutzMart A).val (charPrefix A B)
    unfold singletonLutzMart
    dsimp only
    have hall : (List.range (charPrefix A B).length).all
        (fun i => (charPrefix A B).getD i false == A (natToWord i)) = true := by
      rw [List.all_eq_true]
      intro i hi
      have hilt : i < B := by simpa [charPrefix] using List.mem_range.mp hi
      simp [charPrefix, List.getD_eq_getElem?_getD, hilt]
    rw [hall]
    simp only [↓reduceIte, charPrefix_len]
    have hpow : (B : ℚ) ≤ (2 : ℚ) ^ B := by exact_mod_cast nat_le_two_pow B
    exact le_trans hB hpow
  exact ⟨hLutz, bvmrss00_monotone_embeds_nonmonotone {L} hLutz⟩

/-- Concrete `BvProg` deciding membership in a finite word list `words : List Word`. -/
def finiteListProg : List Word → BvProg
  | [] => .constVal (.bool false)
  | w :: rest => bvBin .boolOr (bvBin .wordEq .id (.constVal (.word w))) (finiteListProg rest)

private theorem finiteListProg_spec (words : List Word) (x : Word) :
    evalProg (4 * words.length + 1) (finiteListProg words) (.word x) =
      some (.bool (decide (x ∈ words))) := by
  induction words with
  | nil => simp [finiteListProg, evalProg]
  | cons w rest ih =>
    have hid : evalProg 1 .id (.word x) = some (.word x) := by simp [evalProg]
    have heq := evalProg_bvBin hid (evalProg_const' (.word w) (.word x) (le_refl 1))
      (op := .wordEq) rfl (fuel := 3) (by omega) (by omega)
    have hor := evalProg_bvBin heq ih (op := .boolOr) rfl
      (fuel := 4 * (w :: rest).length + 1)
      (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)
    have hbool : (decide (x = w) || decide (x ∈ rest)) = decide (x ∈ w :: rest) := by
      simp [List.mem_cons]
    rwa [hbool] at hor

/-- Every finite-list DFA language `PNP.FiniteAutomata.decideWord words` lies in `InEXP`. -/
theorem finiteAutomata_decideWord_inEXP (words : List Word) :
    InEXP (PNP.FiniteAutomata.decideWord words) := by
  refine ⟨finiteListProg words, ⟨4 * words.length + 1, 0⟩, fun x => ?_⟩
  have hfuel : 4 * words.length + 1 ≤ 2 ^ ((⟨4 * words.length + 1, 0⟩ : PolyBound).eval x.length) := by
    simp only [PolyBound.eval, pow_zero, Nat.mul_one]
    exact nat_le_two_pow (4 * words.length + 1)
  have hres := evalProg_mono hfuel (finiteListProg_spec words x)
  have hiff : decide (x ∈ words) = PNP.FiniteAutomata.decideWord words x := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, PNP.FiniteAutomata.decideWord_iff]
  rwa [hiff] at hres

/-- Two-state `BinaryMachine.Program` writing `false` and halting with output `false` in `2` steps. -/
def constFalseBM : PNP.BinaryMachine.Program :=
  [[(1, 4), (1, 4), (1, 4)], [(1, 0), (1, 0), (1, 0)]]

private theorem constFalseBM_eval (inp : Word) :
    PNP.BinaryMachine.evaluate constFalseBM inp 2 = some false := by
  cases inp with
  | nil => rfl
  | cons b rest => cases b <;> rfl

/-- The empty finite-automaton language `PNP.FiniteAutomata.decideWord []` lies in `InBPP`. -/
theorem emptyFiniteAutomata_inBPP : InBPP (PNP.FiniteAutomata.decideWord []) := by
  refine ⟨constFalseBM, ⟨0, 0⟩, ⟨2, 0⟩, fun x => ?_⟩
  have hdec : PNP.FiniteAutomata.decideWord [] x = false := by
    by_contra h
    have ht : PNP.FiniteAutomata.decideWord [] x = true := by
      cases hval : PNP.FiniteAutomata.decideWord [] x <;> simp_all
    exact List.not_mem_nil ((PNP.FiniteAutomata.decideWord_iff [] x).mp ht)
  refine ⟨fun r => ⟨false, by simpa [PolyBound.eval] using constFalseBM_eval (List.ofFn r ++ x)⟩, ?_⟩
  have hbad0 : ∀ r : Fin ((⟨0, 0⟩ : PolyBound).eval x.length) → Bool,
      decide (PNP.BinaryMachine.evaluate constFalseBM (List.ofFn r ++ x)
        ((⟨2, 0⟩ : PolyBound).eval x.length) ≠ some (PNP.FiniteAutomata.decideWord [] x)) = false := by
    intro r
    have hev : PNP.BinaryMachine.evaluate constFalseBM (List.ofFn r ++ x)
        ((⟨2, 0⟩ : PolyBound).eval x.length) = some false := by
      simpa [PolyBound.eval] using constFalseBM_eval (List.ofFn r ++ x)
    simp [hev, hdec]
  simp [bitProb, hbad0]

/-! ## Section 2: Bridge 1 — `PNP.NaturalProofsBarrier` -/

/-- **Bridge 1 (`bvmrss00_bridge_natural_proofs_barrier`):**
Connects BvMRSS (2000) generalized betting-game measure with Razborov–Rudich natural proofs and
anti-large circuit hardness in `PNP.NaturalProofsBarrier`:
1. Exact non-monotonic betting-game conservation (`bvmrss00_betting_conservation`),
   `¬ HasBetMeasureZero InEXP`, and `EXP ⊆ P/poly → ¬ HasBetMeasureZero InPPoly`;
2. The Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`);
3. Constructive usefulness + anti-largeness of `isFirstHardProp S`
   (`firstHardTable_useful_yet_anti_large`, `firstHardTable_anti_large_against_quasipoly`). -/
theorem bvmrss00_bridge_natural_proofs_barrier :
    ((∀ (G : BettingGame) (k : ℕ),
        (∑ σ : Fin k → Bool, G.capitalOnBits (List.ofFn σ)) / ((2 : ℚ) ^ k) = G.initCap) ∧
      ¬ HasBetMeasureZero InEXP ∧
      ((∀ L : Lang, InEXP L → PNP.ConstructiveKarpLipton.InPPoly L) →
        ¬ HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly)) ∧
    (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ S : ℕ → ℕ, (∃ n₀ : ℕ, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : ℕ, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1) ∧
      (∀ d : ℕ, ¬ PNP.NaturalProofsBarrier.LargeDensity
        (PNP.NaturalProofsBarrier.isFirstHardProp S) (fun n => 2 ^ (n ^ d)))) :=
  ⟨⟨bvmrss00_betting_conservation,
    bvmrss00_exp_not_bet_measure_zero,
    fun h => (bvmrss00_exp_in_ppoly_blocks_zero_measure h).1⟩,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS =>
     let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1, fun d => PNP.NaturalProofsBarrier.firstHardTable_anti_large_against_quasipoly S hS d⟩⟩

/-! ## Section 3: Bridge 2 — `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 2 (`bvmrss00_bridge_constructive_karp_lipton`):**
Connects the BvMRSS `EXP ⊆ P/poly` measure-zero obstruction with `PNP.ConstructiveKarpLipton`:
1. `EXP ⊆ P/poly` blocks `HasBetMeasureZero InPPoly` (and contrapositively
   `HasBetMeasureZero InPPoly → ∃ L ∈ EXP \ P/poly`);
2. Constructive `InP → InPPoly` (`inP_implies_inPPoly`) and choice-free Shannon separation
   `¬ InPPoly diagonalHardLang` (`diagonalHardLang_not_inPPoly`);
3. Constructive witness-circuit Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse
   (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem bvmrss00_bridge_constructive_karp_lipton :
    (((∀ L : Lang, InEXP L → PNP.ConstructiveKarpLipton.InPPoly L) →
        ¬ HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly ∧
        ¬ HasLutzMeasureZero PNP.ConstructiveKarpLipton.InPPoly) ∧
      (HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly →
        ∃ L : Lang, InEXP L ∧ ¬ PNP.ConstructiveKarpLipton.InPPoly L)) ∧
    (∀ L : Word → Bool, PNP.SATCertificate.InP L → PNP.ConstructiveKarpLipton.InPPoly L) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : ℕ, ∀ (n₁ n₂ : ℕ) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : ℕ) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨⟨bvmrss00_exp_in_ppoly_blocks_zero_measure,
    bvmrss00_ppoly_bet_measure_zero_implies_exp_not_in_ppoly⟩,
   fun _ h => PNP.ConstructiveKarpLipton.inP_implies_inPPoly h,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 4: Bridge 3 — `PNP.FiniteAutomata` -/

/-- **Bridge 3 (`bvmrss00_bridge_finite_automata`):**
Embeds finite-list DFA languages from `PNP.FiniteAutomata` directly into BvMRSS `InEXP` and
`p₂`-betting-game measure zero:
1. Every `PNP.FiniteAutomata.decideWord words` is simultaneously regular (`list_language_regular`),
   in `InEXP` (`finiteAutomata_decideWord_inEXP`), and has both Lutz and betting-game `p₂`-measure
   zero as a singleton (`bvmrss00_singleton_exp_has_measure_zero`);
2. The empty DFA language `PNP.FiniteAutomata.decideWord []` lies in `InBPP`;
3. Every `PNP.FiniteDiagonal.language run p` is regular (`diagonal_language_regular`). -/
theorem bvmrss00_bridge_finite_automata :
    (∀ words : List Word,
      Language.IsRegular ({input | input ∈ words} : Language Bool) ∧
      InEXP (PNP.FiniteAutomata.decideWord words) ∧
      HasLutzMeasureZero {PNP.FiniteAutomata.decideWord words} ∧
      HasBetMeasureZero {PNP.FiniteAutomata.decideWord words}) ∧
    InBPP (PNP.FiniteAutomata.decideWord []) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : ℕ),
      Language.IsRegular ({input | PNP.FiniteDiagonal.language run p input = true} : Language Bool)) := by
  refine ⟨fun words => ?_, emptyFiniteAutomata_inBPP, PNP.FiniteAutomata.diagonal_language_regular⟩
  have hExp := finiteAutomata_decideWord_inEXP words
  have hMeas := bvmrss00_singleton_exp_has_measure_zero hExp
  exact ⟨PNP.FiniteAutomata.list_language_regular words, hExp, hMeas.1, hMeas.2⟩

/-! ## Section 5: Bridge 4 — `PNP.CKSAPTimeEqPSPACETheorem` -/

/-- **Bridge 4 (`bvmrss00_bridge_cks_aptime_pspace`):**
Situates BvMRSS (2000)'s `BPP` vs. `EXP` betting-game dichotomy and `kExpLang` `EXP`-completeness
alongside Chandra–Kozen–Stockmeyer (1981)'s `APTIME = PSPACE`, `ALOGSPACE ⊆ P`, and
`APSPACE ⊆ EXPTIME` simulations in `PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem bvmrss00_bridge_cks_aptime_pspace :
    (InEXP kExpLang ∧ (∀ A : Lang, InEXP A → PolyManyOneRed A kExpLang) ∧
      (BetFiniteUnionProperty → ∃ L : Lang, InEXP L ∧ ¬ InBPP L)) ∧
    ((∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        ∃ (Q Γ : Type) (M : PNP.CKSAlternatingTMCore.TapeATM Q Γ) (k b : ℕ), ∀ x : List Bool,
          PNP.CKSAlternatingTimeVsSpaceCore.dfsEval (M.toATM x) M.init (x.length ^ k + k) [] =
            L x ∧
          ∀ t' q,
            PNP.CKSAlternatingTimeVsSpaceCore.Calls (M.toATM x) M.init (x.length ^ k + k) []
              t' q →
              q.length ≤ x.length ^ k + k ∧ (∀ i ∈ q, i < b) ∧
                ∃ d, PNP.CKSAlternatingTimeVsSpaceCore.follow (M.toATM x) M.init q = some d ∧
                  d.size ≤ x.length ^ k + k + 1) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L → PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      PNP.CKSAlternatingTimeVsSpaceCore.dfsEval PNP.CKSAPTimeEqPSPACETheorem.qbfATM
        ⟨qs, f⟩ qs.length [] = PNP.SelfReduciblePSPACE.evalQBF qs f) :=
  ⟨⟨kExpLang_inEXP, kExpLang_polyManyOne_hard, bvmrss00_finite_union_implies_bpp_ne_exp⟩,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations,
   fun qs f => (PNP.CKSAPTimeEqPSPACETheorem.qbf_in_dspace qs f).1⟩

/-! ## Section 6: Bridge 5 — `PNP.GrandBarrierSynthesis` (Peano-Consistency Isolated) -/

/-- **Bridge 5 (`bvmrss00_bridge_grand_barrier_synthesis`):**
Unites BvMRSS (2000) generalized betting-game measure (`bvmrss00_betting_conservation`,
`¬ HasBetMeasureZero InEXP`, `EXP ⊆ P/poly → ¬ HasBetMeasureZero InPPoly`, and
`bvmrss00_bpp_vs_exp_betting_dichotomy`) with `PNP.GrandBarrierSynthesis`:
- Choice-free active-variable SAT equivalence and Shannon non-uniform lower bound (the first two
  conjuncts of `unconditional_constructive_separations_choice_free`), and
- The four-barrier synthesis (`four_barrier_and_escape_route_synthesis`: relativization vs.
  white-box non-extensionality, Razborov–Rudich natural proofs vs. anti-largeness, indirect
  diagonalization quartic ceiling, and Williams/meta-complexity polarity).

The `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` premise enters strictly via
`four_barrier_and_escape_route_synthesis`. -/
theorem bvmrss00_bridge_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ (G : BettingGame) (k : ℕ),
        (∑ σ : Fin k → Bool, G.capitalOnBits (List.ofFn σ)) / ((2 : ℚ) ^ k) = G.initCap) ∧
      ¬ HasBetMeasureZero InEXP ∧
      ((∀ L : Lang, InEXP L → PNP.ConstructiveKarpLipton.InPPoly L) →
        ¬ HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly) ∧
      (BetFiniteUnionProperty → ∃ L : Lang, InEXP L ∧ ¬ InBPP L)) ∧
    ((∀ {n : ℕ} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    ((PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      ¬ PNP.OracleCounterexample.RelativizedQ1 ∧ ¬ PNP.OracleCounterexample.RelativizedQ2 ∧
      ¬ PNP.OracleCounterexample.RelativizedQ3 ∧ ¬ PNP.OracleCounterexample.RelativizedQ4) ∧
      (∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : ℕ),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : ℕ → ℕ},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast →
          False)) := by
  have hcore := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨bvmrss00_betting_conservation,
    bvmrss00_exp_not_bet_measure_zero,
    fun h => (bvmrss00_exp_in_ppoly_blocks_zero_measure h).1,
    bvmrss00_finite_union_implies_bpp_ne_exp⟩,
    ⟨hcore.1, hcore.2.1⟩,
    ⟨⟨hbar.1.1.1, hbar.1.1.2.1, hbar.1.1.2.2.1, hbar.1.1.2.2.2.1, hbar.1.1.2.2.2.2.1⟩,
     hbar.2.1.1,
     hbar.2.2.1.1,
     hbar.2.2.2.1⟩⟩

/-! ## Section 7: Unified BvMRSS (2000) Generalized Measure & `BPP` vs. `EXP` Atlas -/

/-- **Unified BvMRSS (2000) Generalized Measure & `BPP` vs. `EXP` Atlas
(`generalized_measure_bpp_vs_exp_bvmrss00_atlas`):**
Master capstone combining the full formalization of Harry Buhrman, Dieter van Melkebeek,
Kenneth W. Regan, D. Sivakumar, and Martin Strauss (*SIAM J. Comput.* **30**(2):576–601, 2000,
`doi:10.1137/s0097539798343891`; *STACS '98*, `doi:10.1007/bfb0028558`):
1. **Non-Monotonic Betting-Game Measure Foundations (`BvMRSS00BettingGameAndMeasureCore`):**
   Exact tree and oracle capital conservation (`bvmrss00_betting_conservation`,
   `bvmrss00_betting_oracle_conservation`), Doob–Ville maximal prefix bound
   (`bvmrss00_ville_prefix_bound`), Lutz embedding (`bvmrss00_monotone_embeds_nonmonotone`), and
   `EXP` measure non-triviality (`¬ HasBetMeasureZero InEXP`, `¬ HasLutzMeasureZero InEXP`).
2. **Chernoff Amplification & Bad-Randomness Lutz Measure Zero (`BvMRSS00BPPVsEXPZeroOneLawCore`):**
   Unconditional Lutz `p₂`-measure zero of `BadRandSet p m T` for every `BPP` decider of `kExpLang`.
3. **Good-Randomness Betting Game & `BPP` vs. `EXP` Dichotomy (`BvMRSS00ZeroOneDichotomyCore`):**
   Unconditional non-monotonic `p₂`-betting-game measure zero of `GoodRandExpSet p m T`, two-game
   cover `InEXP ⊆ X₁ ∪ X₂` under `EXP ⊆ BPP`, finite-union and Lutz-lifting separations, and the
   unified `bvmrss00_bpp_vs_exp_betting_dichotomy`.
4. **Sharpness Contrasts & Four `decide` Witnesses (`BvMRSS00SharpnessAndWitnessTheorem`):**
   Strict non-monotonic advantage over fixed-order martingales on `PointerPairClass k`, repeat-query
   conservation breakdown, `EXP ⊆ P/poly` / `EXP ⊆ BPP` measure-zero obstructions, and all four
   kernel-checked `decide` witnesses.
5. **Five Live Public `PNP` Bridges:**
   `NaturalProofsBarrier`, `ConstructiveKarpLipton`, `FiniteAutomata` (substantive `InEXP` and
   `p₂`-betting-game measure zero embedding), `CKSAPTimeEqPSPACETheorem`, and
   `GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly here). -/
theorem generalized_measure_bpp_vs_exp_bvmrss00_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Non-monotonic betting-game conservation, Ville bound, embedding, & `EXP` non-triviality:
    ((∀ (G : BettingGame) (k : ℕ),
        (∑ σ : Fin k → Bool, G.capitalOnBits (List.ofFn σ)) / ((2 : ℚ) ^ k) = G.initCap) ∧
      (∀ {G : BettingGame}, G.Valid → ∀ (k : ℕ) {M : ℚ}, 0 < M →
        (((Finset.univ.filter (fun σ : Fin k → Bool =>
            M ≤ G.maxCapitalOnBits (List.ofFn σ))).card : ℚ) / ((2 : ℚ) ^ k)) ≤
          G.initCap / M) ∧
      (∀ X : Set Lang, HasLutzMeasureZero X → HasBetMeasureZero X) ∧
      ¬ HasBetMeasureZero InEXP ∧
      ¬ HasLutzMeasureZero InEXP) ∧
    -- (2) Good-randomness betting-game measure zero & flagship `BPP` vs. `EXP` dichotomy:
    ((∀ (p : PNP.BinaryMachine.Program) (m T : PolyBound),
        HasBetMeasureZero (GoodRandExpSet p m T)) ∧
      ((∀ L : Lang, InEXP L → InBPP L) →
        ¬ HasBetMeasureZero InBPP ∧
        ∃ X₁ X₂ : Set Lang,
          (∀ L : Lang, InEXP L → L ∈ X₁ ∨ L ∈ X₂) ∧
          HasLutzMeasureZero X₁ ∧ HasBetMeasureZero X₂) ∧
      (BetFiniteUnionProperty → ∃ L : Lang, InEXP L ∧ ¬ InBPP L) ∧
      ((∀ p m T, HasLutzMeasureZero (GoodRandExpSet p m T)) →
        ∃ L : Lang, InEXP L ∧ ¬ InBPP L)) ∧
    -- (3) Sharpness contrasts & four executable `decide` witnesses:
    ((∀ k : ℕ, 1 ≤ k →
        ∃ G : BettingGame, G.Valid ∧ G.initCap = 1 ∧
          (∀ A ∈ PointerPairClass k, G.capital A 2 = 2) ∧
          (∀ d : LutzMartingale, d.val [] = 1 → ∀ t ≤ k,
            ∃ A ∈ PointerPairClass k, d.val (charPrefix A t) ≤ 1)) ∧
      (∃ G : BettingGame, 0 ≤ G.initCap ∧ ¬ G.Valid ∧
        (∀ A : Lang, G.Succeeds A) ∧
        (let U : Finset Word := {[]}
         (∑ f : {w // w ∈ U} → Bool, G.capital (extendFinsetOracle U f) 2) /
             ((2 : ℚ) ^ U.card) ≠ G.initCap)) ∧
      (((∀ L : Lang, InEXP L → PNP.ConstructiveKarpLipton.InPPoly L) →
          ¬ HasBetMeasureZero PNP.ConstructiveKarpLipton.InPPoly) ∧
        ((∀ L : Lang, InEXP L → InBPP L) → ¬ HasBetMeasureZero InBPP)) ∧
      ((toyCircFamily.all (fun c => decide (toyCircGameFinalCap4 c = 8))) = true ∧
        ((all3BitOracles.map (fun f => (adaptiveTreeRun60 (langOf3Bits f) 3).2)).sum = 480) ∧
        (toyPointerPairCap2 false false = 4 ∧ toyMonotoneStepCap2 false < 2) ∧
        ((adaptiveTreeAdvCap60 3).2 = 4 ∧ (adaptiveTreeAdvCap60 3).2 ≤ 60))) ∧
    -- (4) Five live public `PNP` bridges:
    ((∀ {S invDenom : ℕ → ℕ} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
      (∀ words : List Word,
        InEXP (PNP.FiniteAutomata.decideWord words) ∧
        HasBetMeasureZero {PNP.FiniteAutomata.decideWord words}) ∧
      (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
      (¬ PNP.OracleCounterexample.RelativizedQ1)) := by
  have hd := bvmrss00_bpp_vs_exp_betting_dichotomy
  have hsh := bvmrss00_sharpness_and_witnesses
  have hb1 := bvmrss00_bridge_natural_proofs_barrier
  have hb2 := bvmrss00_bridge_constructive_karp_lipton
  have hb3 := bvmrss00_bridge_finite_automata
  have hb4 := bvmrss00_bridge_cks_aptime_pspace
  have hb5 := bvmrss00_bridge_grand_barrier_synthesis
  exact ⟨⟨bvmrss00_betting_conservation,
      fun {_} hG k {_} hM => bvmrss00_ville_prefix_bound hG k hM,
      bvmrss00_monotone_embeds_nonmonotone,
      bvmrss00_exp_not_bet_measure_zero,
      bvmrss00_exp_not_lutz_measure_zero⟩,
    ⟨bvmrss00_good_rand_exp_has_bet_measure_zero, hd.1, hd.2.1, hd.2.2⟩,
    hsh,
    ⟨hb1.2.1, hb2.2.2.1, fun words => ⟨(hb3.1 words).2.1, (hb3.1 words).2.2.2⟩,
      hb4.2.1.2.2, hb5.2.2.1.2.1⟩⟩

end PNP.GeneralizedMeasureBPPvsEXPBvMRSS00Atlas

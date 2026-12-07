/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DF98UniformHardnessEquivAndSeparationCore

/-!
# Downey–Fortnow (1998/2003): Polynomial-Finder Separation, Sharpness Contrasts & Executable Witnesses

Formalizes Flagship Theorem 3, the structural sharpness contrasts, and kernel-checked executable
`decide` witnesses for Rodney Downey and Lance Fortnow, *"Uniformly hard languages"*,
*Theoretical Computer Science* **298**(2):303–315, 2003 (CCC '98, pp. 228–234):

1. **Flagship Theorem 3 (`df98_exists_non_p_uniformly_hard_in_exp_not_in_p`):**
   Constructs an explicit tally language `delayedDiagLang ∈ InE ⊆ InEXP` via delayed-stage
   diagonalization over a Cantor dovetailer `(degW, codeW, limW)` and finite-table `InP` deciders
   `tableDescWord frozenMask`. Every clocked `P`-decider is refuted in Phase 0, while every
   candidate polynomial-time witness finder is defeated in Phase 1 by freezing the tally prefix into
   a linear-size `InP` table description and outputting `false` past the finder's output length.
   Hence `delayedDiagLang` is in `E ⊆ EXP`, is tally, lies outside `P`, is recursively uniformly hard
   for `P` across infinitely many lengths (`IsRecInfUniformlyHard`), and is **NOT** `P`-uniformly
   hard (`¬ IsPUniformlyHard`).
2. **Sharpness Contrasts:**
   - `df98_non_self_reducible_no_local_check`: (a) breaking downward self-reducibility of `satCNF`
     on a single base formula breaks `cnfLocalCheck` certification; (b) there exists a classical
     non-computable tally language `nonRecUniformLang ∉ InP` that is not even recursively uniformly
     hard (`¬ IsRecUniformlyHard`), proving computability/self-reducibility is indispensable.
   - `df98_p_finder_strictly_stronger_than_rec`: `IsPUniformlyHard` is strictly stronger than
     `IsRecUniformlyHard` even within `InE ⊆ InEXP`.
   - `df98_p_uniformly_hard_not_implies_bi_immune`: `uHard` is `P`-uniformly hard across infinitely
     many lengths yet not `P`-bi-immune.
   - `df98_finite_diff_preserves_rec_uniform_hard`: modifying finitely many strings preserves
     recursive (and `P`-time) infinitely-many-lengths uniform hardness.
3. **Executable Kernel `decide` Witnesses (kernel-verified):**
   - `cnf_local_check_catches_broken_heuristics_decide`
   - `witnessFinder_defeats_three_rules_fin8_decide`
   - `delayed_stage_kills_one_step_finder_fin8_decide`
   - `finite_patch_invariance_past_threshold_decide`
-/

namespace PNP.DF98SharpnessAndWitnessTheorem

open PNP.DF98UniformHardnessAndTallyModelCore
open PNP.DF98UniformHardnessEquivAndSeparationCore

/-! ## Section 1: Flagship Theorem 3 — Delayed-Stage Tally Diagonalization in `E ⊆ EXP` -/

/-- Concatenating two tally words produces the tally word of their summed lengths. -/
theorem tallyWord_append (a b : Nat) : tallyWord a ++ tallyWord b = tallyWord (a + b) := by
  induction a with
  | zero => simp [tallyWord]
  | succ a ih =>
      simp only [tallyWord, List.replicate_succ, List.cons_append, Nat.succ_add] at ih ⊢
      exact congrArg (true :: ·) ih

/-- Leading bit of `w.drop k` equals `w.getD k false`. -/
theorem headBool_drop (w : Word) (k : Nat) : headBool (w.drop k) = w.getD k false := by
  induction k generalizing w with
  | zero => cases w with | nil => rfl | cons b _ => cases b <;> rfl
  | succ k ih =>
      cases w with
      | nil => rfl
      | cons _ tl => simpa using ih tl

/-- `WordProg` computing `[isTallyWord e]`. -/
def isTallyProg (e : WordProg) : WordProg :=
  .loopBits e (.const [true]) (.ite (.var 0) (.var 1) (.const [false]))

/-- `isTallyProg` is oracle-free whenever `e` is. -/
theorem isTallyProg_oracleFree {e : WordProg} (he : OracleFree e) :
    OracleFree (isTallyProg e) := by
  unfold OracleFree at he ⊢
  simp [isTallyProg, isOracleFree, he]

/-- Loop invariant for `isTallyProg`. -/
private theorem evalLoopTo_isTally (env : List Word) (ws : Word) (acc : Bool) :
    ∃ s ≤ 6 * ws.length,
      EvalLoopTo emptyOracle (.ite (.var 0) (.var 1) (.const [false]))
        env ws [acc] [acc && isTallyWord ws] s [] := by
  induction ws generalizing acc with
  | nil => exact ⟨0, Nat.zero_le _, by simpa [isTallyWord] using evalLoopTo_nil emptyOracle _ env _⟩
  | cons b bs ih =>
      cases b with
      | true =>
          have hstep := evalTo_ite_true (f := .const [false])
            (evalTo_var emptyOracle ([true] :: [acc] :: env) 0) rfl
            (evalTo_var emptyOracle ([true] :: [acc] :: env) 1)
          rcases ih acc with ⟨s2, hs2, hL2⟩
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, by simpa [isTallyWord, List.append_nil] using hLcomb⟩
          simp only [List.length_cons]; omega
      | false =>
          have hstep := evalTo_ite_false (t := .var 1)
            (evalTo_var emptyOracle ([false] :: [acc] :: env) 0) rfl
            (evalTo_const emptyOracle ([false] :: [acc] :: env) [false])
          rcases ih false with ⟨s2, hs2, hL2⟩
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, by simpa [isTallyWord, List.append_nil] using hLcomb⟩
          simp only [List.length_cons]; omega

/-- Compositional evaluation theorem for `isTallyProg`. -/
theorem evalTo_isTally {e : WordProg} {env : List Word} {w : Word} {se : Nat}
    (he : EvalTo emptyOracle e env w se []) :
    ∃ s ≤ se + 6 * w.length + 6,
      EvalTo emptyOracle (isTallyProg e) env [isTallyWord w] s [] := by
  rcases evalLoopTo_isTally env w true with ⟨sl, hsl, hL⟩
  have hloop := evalTo_loopBits he (evalTo_const emptyOracle env [true]) hL
  refine ⟨_, ?_, by simpa [isTallyProg, List.append_nil] using hloop⟩
  omega

/-- Shared body of the finite-table tally decider `maskDeciderProg`. -/
def maskDeciderBody : WordProg :=
  .unary .headBit (.loopBits (.var 1) (.var 0) (.ite (.var 0) (.unary .tailW (.var 1)) (.const [])))

/-- Finite-table tally decider `maskDeciderProg mask`: on tally word `1^k` returns `mask.getD k false`;
on every non-tally word returns `false`. Uses `.letE (.const mask)` so its Gödel code length is linear
in `mask.length`. -/
def maskDeciderProg (mask : Word) : WordProg :=
  .letE (.const mask) maskDeciderBody

/-- `maskDeciderProg mask` is oracle-free. -/
theorem maskDeciderProg_oracleFree (mask : Word) : OracleFree (maskDeciderProg mask) := rfl

/-- Loop invariant for `maskDeciderBody`. -/
private theorem evalLoopTo_maskDecider (env : List Word) (ws acc : Word) :
    ∃ s ≤ 8 * ws.length,
      EvalLoopTo emptyOracle (.ite (.var 0) (.unary .tailW (.var 1)) (.const []))
        env ws acc (if isTallyWord ws then acc.drop ws.length else []) s [] := by
  induction ws generalizing acc with
  | nil => exact ⟨0, Nat.zero_le _, by simpa [isTallyWord] using evalLoopTo_nil emptyOracle _ env _⟩
  | cons b bs ih =>
      cases b with
      | true =>
          have hstep := evalTo_ite_true (f := .const [])
            (evalTo_var emptyOracle ([true] :: acc :: env) 0) rfl
            (evalTo_unary (op := .tailW) (evalTo_var emptyOracle ([true] :: acc :: env) 1))
          rcases ih acc.tail with ⟨s2, hs2, hL2⟩
          have hdrop : acc.tail.drop bs.length = acc.drop (bs.length + 1) := by
            cases acc <;> simp
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, by simpa [isTallyWord, evalUnaryOp, hdrop, List.append_nil] using hLcomb⟩
          simp only [unaryOpCost, List.length_cons]; omega
      | false =>
          have hstep := evalTo_ite_false (t := .unary .tailW (.var 1))
            (evalTo_var emptyOracle ([false] :: acc :: env) 0) rfl
            (evalTo_const emptyOracle ([false] :: acc :: env) [])
          rcases ih [] with ⟨s2, hs2, hL2⟩
          have hLcomb := evalLoopTo_cons hstep hL2
          refine ⟨_, ?_, by simpa [isTallyWord, List.append_nil] using hLcomb⟩
          simp only [List.length_cons]; omega

/-- Exact evaluation and step bound for `maskDeciderProg mask`. -/
theorem maskDeciderProg_spec (mask x : Word) :
    ∃ v s, s ≤ mask.length + 8 * x.length + 10 ∧
      headBool v = (if isTallyWord x then mask.getD x.length false else false) ∧
      evalWord emptyOracle (maskDeciderProg mask) [x] (clockP (mask.length + 12) x.length) =
        some (v, s, []) := by
  rcases evalLoopTo_maskDecider [mask, x] x mask with ⟨sl, hsl, hL⟩
  have hloop := evalTo_loopBits (evalTo_var emptyOracle [mask, x] 1)
    (evalTo_var emptyOracle [mask, x] 0) hL
  have hbody := evalTo_unary (op := .headBit) hloop
  have hfull := evalTo_letE (evalTo_const emptyOracle [x] mask) hbody
  have hck : mask.length + 8 * x.length + 10 ≤ clockP (mask.length + 12) x.length := by
    unfold clockP
    cases hx : x.length with
    | zero => simp; omega
    | succ m =>
        have hpow4 : (m + 1 + 1) ^ 4 ≤ (m + 1 + 1) ^ (mask.length + 12) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hsq : 4 * (m + 1) ≤ (m + 1 + 1) * (m + 1 + 1) := by nlinarith
        have h4 : 8 * (m + 1) + 1 ≤ (m + 1 + 1) ^ 4 := by
          have heq : (m + 1 + 1) ^ 4 = ((m + 1 + 1) * (m + 1 + 1)) * ((m + 1 + 1) * (m + 1 + 1)) := by ring
          nlinarith
        omega
  have hsle : (mask.length + 1) +
      ((1 + 1 + sl + 1) +
        unaryOpCost .headBit (if isTallyWord x then mask.drop x.length else []) + 1) + 1 ≤
      mask.length + 8 * x.length + 10 := by
    simp only [unaryOpCost]; omega
  refine ⟨evalUnaryOp .headBit (if isTallyWord x then mask.drop x.length else []), _, hsle, ?_, ?_⟩
  · cases ht : isTallyWord x with
    | true =>
        simp only [↓reduceIte, evalUnaryOp]
        cases hdp : mask.drop x.length with
        | nil => rw [← headBool_drop, hdp]
        | cons b tl => rw [← headBool_drop, hdp]; cases b <;> rfl
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalUnaryOp]
        rfl
  · simpa [maskDeciderProg, maskDeciderBody, List.append_nil] using
      hfull.2 (clockP (mask.length + 12) x.length) (le_trans hsle hck)

/-- Linear-size clocked `P`-description word for the finite-table tally decider `maskDeciderProg mask`. -/
def tableDescWord (mask : Word) : Word :=
  packClockedDesc (maskDeciderProg mask) (mask.length + 12)

/-- Exact behavior of `clockedPRunW (tableDescWord mask)` on every binary word `x`. -/
theorem clockedPRunW_tableDescWord (mask x : Word) :
    clockedPRunW (tableDescWord mask) x =
      if isTallyWord x then mask.getD x.length false else false := by
  rcases maskDeciderProg_spec mask x with ⟨v, s, _, hhb, hev⟩
  simp [clockedPRunW, tableDescWord, clockedPPartialW_pack _ _ _ (maskDeciderProg_oracleFree mask),
    hev, hhb]

/-- Constant code length of `maskDeciderBody`. -/
def maskBodyEncLen : Nat := (encodeProgW maskDeciderBody).length

/-- Linear length upper bound on `tableDescWord mask`. -/
theorem tableDescWord_length_le (mask : Word) :
    (tableDescWord mask).length ≤ 5 * mask.length + 2 * maskBodyEncLen + 35 := by
  have henc := encodeProgW_letE_const mask maskDeciderBody
  simp only [tableDescWord, packClockedDesc, maskDeciderProg, henc, pairWord_length,
    List.length_append, List.length_cons, List.length_nil, tallyWord_length, maskBodyEncLen]
  omega

/-- `WordProg` computing `tableDescWord mask` from expression `maskE` in linear time. -/
def tableDescProg (maskE : WordProg) : WordProg :=
  .letE maskE
    (.binary .pairW
      (.binary .appendW (.const [false, true, false, true, false, false, false, true])
        (.binary .pairW (.var 0) (.const (encodeProgW maskDeciderBody))))
      (.binary .appendW (toTallyProg (.var 0)) (.const (tallyWord 12))))

/-- `tableDescProg` is oracle-free whenever `maskE` is. -/
theorem tableDescProg_oracleFree {maskE : WordProg} (hm : OracleFree maskE) :
    OracleFree (tableDescProg maskE) := by
  have ht := toTallyProg_oracleFree (e := .var 0) rfl
  unfold OracleFree at hm ht ⊢
  simp [tableDescProg, isOracleFree, hm, ht]

/-- Compositional evaluation theorem for `tableDescProg`. -/
theorem evalTo_tableDesc {maskE : WordProg} {env : List Word} {mask : Word} {se : Nat}
    (hm : EvalTo emptyOracle maskE env mask se []) :
    ∃ s ≤ se + 16 * mask.length + 6 * maskBodyEncLen + 120,
      EvalTo emptyOracle (tableDescProg maskE) env (tableDescWord mask) s [] := by
  have hp1 := evalTo_binary (op := .pairW) (evalTo_var emptyOracle (mask :: env) 0)
    (evalTo_const emptyOracle (mask :: env) (encodeProgW maskDeciderBody))
  have ha1 := evalTo_binary (op := .appendW)
    (evalTo_const emptyOracle (mask :: env) [false, true, false, true, false, false, false, true]) hp1
  have ht := evalTo_toTally (evalTo_var emptyOracle (mask :: env) 0)
  have ha2 := evalTo_binary (op := .appendW) ht
    (evalTo_const emptyOracle (mask :: env) (tallyWord 12))
  have hp2 := evalTo_binary (op := .pairW) ha1 ha2
  have hfull := evalTo_letE hm hp2
  have hout : evalBinOp .pairW
      (evalBinOp .appendW [false, true, false, true, false, false, false, true]
        (evalBinOp .pairW mask (encodeProgW maskDeciderBody)))
      (evalBinOp .appendW (tallyWord mask.length) (tallyWord 12)) =
      tableDescWord mask := by
    simp only [evalBinOp, tableDescWord, packClockedDesc, maskDeciderProg, encodeProgW_letE_const,
      tallyWord_append]
  have hfull' := evalTo_congr_out (v' := tableDescWord mask)
    (evalTo_congr_qs (qs' := []) hfull (by simp))
    (by simpa [List.getD_cons_zero] using hout)
  refine ⟨_, ?_, hfull'⟩
  simp only [binOpCost, evalBinOp, List.getD_cons_zero, pairWord_length, List.length_append,
    List.length_cons, List.length_nil, tallyWord_length, maskBodyEncLen]
  omega

/-- Single step of the Cantor dovetailer over `(degW, codeW, limW)` enumerating all pairs
`(tallyWord d, code)` of clock degrees and binary program codes. -/
def cantorNext (degW codeW limW : Word) : Word × Word × Word :=
  if degW.isEmpty then (true :: limW, [], true :: limW)
  else (degW.tail, incDyadic codeW, limW)

/-- `k`-th triple `(degW, codeW, limW)` produced by the Cantor dovetailer. -/
def cantorSeq : Nat → Word × Word × Word
  | 0 => ([], [], [])
  | k + 1 =>
      let t := cantorSeq k
      cantorNext t.1 t.2.1 t.2.2

/-- Structural invariant on `cantorSeq k`: `degW` and `limW` are tally words,
`degW.length + dyadicIdx codeW = limW.length`, and `limW.length ≤ k`. -/
theorem cantorSeq_inv (k : Nat) :
    let t := cantorSeq k
    isTallyWord t.1 = true ∧ isTallyWord t.2.2 = true ∧
      t.1.length + dyadicIdx t.2.1 = t.2.2.length ∧ t.2.2.length ≤ k := by
  induction k with
  | zero => simp [cantorSeq, isTallyWord, dyadicIdx]
  | succ k ih =>
      rcases hck : cantorSeq k with ⟨d, c, l⟩
      rw [hck] at ih
      rcases ih with ⟨hd, hl, hsum, hle⟩
      dsimp only at hd hl hsum hle
      simp only [cantorSeq, hck, cantorNext]
      cases d with
      | nil =>
          simp only [List.isEmpty_nil, ↓reduceIte, isTallyWord, Bool.true_and, hl,
            List.length_cons, dyadicIdx]
          exact ⟨trivial, trivial, trivial, by omega⟩
      | cons b ds =>
          simp only [isTallyWord, Bool.and_eq_true] at hd
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, hd.2, hl,
            dyadicIdx_incDyadic, List.length_cons] at hsum ⊢
          exact ⟨trivial, trivial, by omega, by omega⟩

/-- Surjectivity of `cantorSeq`: every pair `(d, code)` occurs at some finite stage `k`. -/
theorem cantorSeq_surj (d : Nat) (code : Word) :
    ∃ k : Nat, cantorSeq k = (tallyWord d, code, tallyWord (d + dyadicIdx code)) := by
  have hwalk : ∀ (k0 s j : Nat), j ≤ s →
      cantorSeq k0 = (tallyWord s, [], tallyWord s) →
      cantorSeq (k0 + j) = (tallyWord (s - j), ofDyadicIdx j, tallyWord s) := by
    intro k0 s j hj hk0
    induction j with
    | zero => simpa [ofDyadicIdx] using hk0
    | succ j ih =>
        have hprev := ih (by omega)
        have hpos : s - j = (s - (j + 1)) + 1 := by omega
        rw [← Nat.add_assoc, cantorSeq, hprev, cantorNext, hpos]
        simp only [tallyWord, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons, incDyadic_ofDyadicIdx]
  have hdiag : ∀ s : Nat, ∃ k : Nat, cantorSeq k = (tallyWord s, [], tallyWord s) := by
    intro s
    induction s with
    | zero => exact ⟨0, rfl⟩
    | succ s ih =>
        rcases ih with ⟨k0, hk0⟩
        have hend := hwalk k0 s s (le_refl s) hk0
        rw [Nat.sub_self] at hend
        refine ⟨k0 + s + 1, ?_⟩
        simp only [cantorSeq, hend, cantorNext, tallyWord, List.replicate_zero, List.isEmpty_nil,
          ↓reduceIte, List.replicate_succ]
  rcases hdiag (d + dyadicIdx code) with ⟨k0, hk0⟩
  refine ⟨k0 + dyadicIdx code, ?_⟩
  have hres := hwalk k0 (d + dyadicIdx code) (dyadicIdx code) (by omega) hk0
  simpa [Nat.add_sub_cancel, ofDyadicIdx_dyadicIdx] using hres

/-- Pure state of the delayed-stage tally diagonalization machine. -/
structure DelayedState where
  -- Prefix of bits already assigned at tally lengths `0, ..., m - 1`.
  curMask : Word
  -- Frozen tally prefix locked at the end of Phase 0 for Phase 1.
  frozenMask : Word
  -- `false` = Phase 0 (kill clocked `P`-decider); `true` = Phase 1 (kill `PolyFn` finder).
  phase : Bool
  -- In Phase 1: `false` = waiting for finder simulation to fit in `2^m`; `true` = counting down `waitRem`.
  gotY : Bool
  -- Remaining countdown steps in Phase 1b (`|y|` steps past the finder output).
  waitRem : Word
  -- Current Cantor clock degree in unary (`tallyWord d`).
  degW : Word
  -- Current Cantor Gödel program code.
  codeW : Word
  -- Current Cantor diagonal limit in unary (`tallyWord s`).
  limW : Word
  deriving DecidableEq

/-- Initial state of the delayed-stage diagonalization machine at length `m = 0`. -/
def initDelayedState : DelayedState :=
  ⟨[], [], false, false, [], [], [], []⟩

/-- Canonical binary packing of a `DelayedState` into a single `Word`. -/
def packDelayedState (st : DelayedState) : Word :=
  pairWord st.curMask
    (pairWord st.frozenMask
      (pairWord [st.phase]
        (pairWord [st.gotY]
          (pairWord st.waitRem
            (pairWord st.degW
              (pairWord st.codeW st.limW))))))

/-- Pure simulation helper matching `.simClocked` at budget `capLen = 2^m`. -/
def simClockedPure (codeW degW argW : Word) (capLen : Nat) : Word :=
  if clockP degW.length argW.length ≤ capLen then
    let prog := decodeProgW codeW
    if isOracleFree prog then
      match evalWord emptyOracle prog [argW] (clockP degW.length argW.length) with
      | none => [false]
      | some (vr, _, _) => true :: vr
    else [false]
  else []

/-- One step of the delayed-stage diagonalization at tally length `m`, returning `(nextState, bit_m)`. -/
def delayedStep (m : Nat) (st : DelayedState) : DelayedState × Bool :=
  if !st.phase then
    let r := simClockedPure st.codeW st.degW (tallyWord m) (2 ^ m)
    if r.isEmpty then
      (⟨st.curMask ++ [false], st.frozenMask, false, false, [], st.degW, st.codeW, st.limW⟩, false)
    else
      let simBit := if headBool r then headBool r.tail else false
      let bit := !simBit
      let newMask := st.curMask ++ [bit]
      (⟨newMask, newMask, true, false, [], st.degW, st.codeW, st.limW⟩, bit)
  else if !st.gotY then
    let td := tableDescWord st.frozenMask
    let r := simClockedPure st.codeW st.degW td (2 ^ m)
    if r.isEmpty then
      (⟨st.curMask ++ [false], st.frozenMask, true, false, [], st.degW, st.codeW, st.limW⟩, false)
    else if headBool r then
      (⟨st.curMask ++ [false], st.frozenMask, true, true, r.tail, st.degW, st.codeW, st.limW⟩, false)
    else
      let nxt := cantorNext st.degW st.codeW st.limW
      (⟨st.curMask ++ [false], st.frozenMask, false, false, [], nxt.1, nxt.2.1, nxt.2.2⟩, false)
  else if !st.waitRem.isEmpty then
    (⟨st.curMask ++ [false], st.frozenMask, true, true, st.waitRem.tail,
      st.degW, st.codeW, st.limW⟩, false)
  else
    let nxt := cantorNext st.degW st.codeW st.limW
    (⟨st.curMask ++ [false], st.frozenMask, false, false, [], nxt.1, nxt.2.1, nxt.2.2⟩, false)

/-- State of the delayed-stage machine after `m` steps (before deciding tally length `m`). -/
def delayedStateAt : Nat → DelayedState
  | 0 => initDelayedState
  | m + 1 => (delayedStep m (delayedStateAt m)).1

/-- Diagonal bit assigned to tally word `1^m`. -/
def delayedBit (m : Nat) : Bool :=
  (delayedStep m (delayedStateAt m)).2

/-- **Downey–Fortnow Delayed-Stage Tally Language (`delayedDiagLang`):**
accepts `x` iff `x = 1^m` and `delayedBit m = true`. -/
def delayedDiagLang (x : Word) : Bool :=
  if isTallyWord x then delayedBit x.length else false

/-- `delayedDiagLang` is a tally language. -/
theorem delayedDiagLang_isTally : IsTally delayedDiagLang := by
  intro x hx
  unfold delayedDiagLang at hx
  cases ht : isTallyWord x with
  | false => simp [ht] at hx
  | true => exact (isTallyWord_iff x).mp ht

/-- Stage index counter tracking how many times `cantorNext` has fired before step `m`. -/
private def delayedStageOf : Nat → Nat
  | 0 => 0
  | m + 1 =>
      let st := delayedStateAt m
      if !st.phase then delayedStageOf m
      else if !st.gotY then
        let r := simClockedPure st.codeW st.degW (tableDescWord st.frozenMask) (2 ^ m)
        if r.isEmpty || headBool r then delayedStageOf m else delayedStageOf m + 1
      else if !st.waitRem.isEmpty then delayedStageOf m
      else delayedStageOf m + 1

/-- Master invariant on `delayedStateAt m`: tracks `curMask`, `frozenMask`, Phase-1 agreement,
Cantor dovetailer sync, and `2^m` length bound on `waitRem`. -/
private theorem delayedStateAt_inv (m : Nat) :
    let st := delayedStateAt m
    st.curMask = (List.range m).map delayedBit ∧
    st.frozenMask.length ≤ m ∧
    (st.phase = true → ∀ k < m, delayedBit k = st.frozenMask.getD k false) ∧
    (st.degW, st.codeW, st.limW) = cantorSeq (delayedStageOf m) ∧
    delayedStageOf m ≤ m ∧
    st.waitRem.length ≤ 2 ^ m + 5 * m + 2 * maskBodyEncLen + 40 := by
  induction m with
  | zero =>
      simp [delayedStateAt, initDelayedState, delayedStageOf, cantorSeq]
  | succ m ih =>
      set st := delayedStateAt m
      rcases ih with ⟨hcur, hfrz, hph1, hcant, hstg, hwait⟩
      have hcurLen : st.curMask.length = m := by rw [hcur]; simp
      have hbit_def : delayedBit m = (delayedStep m st).2 := rfl
      have hst_next : delayedStateAt (m + 1) = (delayedStep m st).1 := rfl
      have hrange_succ : ∀ b : Bool, b = delayedBit m →
          st.curMask ++ [b] = (List.range (m + 1)).map delayedBit := by
        intro b hb; rw [List.range_succ, List.map_append, List.map_singleton, ← hcur, hb]
      have hgetD_append : ∀ (w : Word) (b : Bool) (k : Nat), k < w.length + 1 →
          (w ++ [b]).getD k false = if k < w.length then w.getD k false else b := by
        intro w b k hk
        by_cases hlt : k < w.length
        · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        · have heq : k = w.length := by omega
          subst heq
          simp [List.getD_eq_getElem?_getD]
      have hpow_mono : 2 ^ m ≤ 2 ^ (m + 1) :=
        Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      rw [hst_next]
      unfold delayedStep
      cases hp : st.phase with
      | false =>
          simp only [Bool.not_false, ↓reduceIte]
          set r := simClockedPure st.codeW st.degW (tallyWord m) (2 ^ m)
          cases hr : r.isEmpty with
          | true =>
              have hb : delayedBit m = false := by
                simp [hbit_def, delayedStep, hp, r, hr]
              simp only [↓reduceIte]
              refine ⟨hrange_succ false hb.symm, by omega, (fun h => by cases h), ?_, ?_, by simp⟩
              · simp [delayedStageOf, st, hp, hcant]
              · simp [delayedStageOf, st, hp]; omega
          | false =>
              set bit := !(if headBool r then headBool r.tail else false)
              have hb : delayedBit m = bit := by
                simp [hbit_def, delayedStep, hp, r, hr, bit]
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hrange_succ bit hb.symm, by simp [hcurLen], ?_, ?_, ?_, by simp⟩
              · intro _ k hk
                rw [hgetD_append _ _ k (by omega), hcurLen]
                by_cases hlt : k < m
                · simp only [hlt, ↓reduceIte, hcur, List.getD_eq_getElem?_getD,
                    List.getElem?_map, List.getElem?_range hlt, Option.map_some, Option.getD_some]
                · have heq : k = m := by omega
                  rw [heq]; simp [hb]
              · simp [delayedStageOf, st, hp, hcant]
              · simp [delayedStageOf, st, hp]; omega
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hph1_step : ∀ k < m + 1,
              delayedBit m = false → delayedBit k = st.frozenMask.getD k false := by
            intro k hk hbm
            by_cases hlt : k < m
            · exact hph1 hp k hlt
            · have heq : k = m := by omega
              rw [heq, hbm]
              have hnone : st.frozenMask[m]? = none := List.getElem?_eq_none (by omega)
              simp [List.getD_eq_getElem?_getD, hnone]
          cases hgy : st.gotY with
          | false =>
              simp only [Bool.not_false, ↓reduceIte]
              set td := tableDescWord st.frozenMask
              set r := simClockedPure st.codeW st.degW td (2 ^ m)
              cases hr : r.isEmpty with
              | true =>
                  have hb : delayedBit m = false := by
                    simp [hbit_def, delayedStep, hp, hgy, td, r, hr]
                  simp only [↓reduceIte]
                  refine ⟨hrange_succ false hb.symm, by omega,
                    fun _ k hk => hph1_step k hk hb, ?_, ?_, by simp⟩
                  · simp [delayedStageOf, st, hp, hgy, td, r, hr, hcant]
                  · simp [delayedStageOf, st, hp, hgy, td, r, hr]; omega
              | false =>
                  cases hhb : headBool r with
                  | true =>
                      have hb : delayedBit m = false := by
                        simp [hbit_def, delayedStep, hp, hgy, td, r, hr, hhb]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hrtail_le : r.tail.length ≤ 2 ^ (m + 1) + 5 * (m + 1) + 2 * maskBodyEncLen + 40 := by
                        have htd_le : td.length ≤ 5 * st.frozenMask.length + 2 * maskBodyEncLen + 35 :=
                          tableDescWord_length_le st.frozenMask
                        dsimp only [r, simClockedPure] at hhb ⊢
                        split_ifs at hhb with hbud hofp
                        · cases hev : evalWord emptyOracle (decodeProgW st.codeW) [td]
                              (clockP st.degW.length td.length) with
                          | none => simp [hev, headBool] at hhb
                          | some res =>
                              rcases res with ⟨vr, sr, qsr⟩
                              have hlen := evalWord_output_length_le hev
                              have hsb := evalWord_steps_bounds hev
                              simp only [maxEnvLen, Nat.max_zero] at hlen
                              simp only [hbud, ↓reduceIte, hofp, List.tail_cons]
                              omega
                        · simp [headBool] at hhb
                        · simp [headBool] at hhb
                      refine ⟨hrange_succ false hb.symm, by omega,
                        fun _ k hk => hph1_step k hk hb, ?_, ?_, hrtail_le⟩
                      · simp [delayedStageOf, st, hp, hgy, td, r, hr, hhb, hcant]
                      · simp [delayedStageOf, st, hp, hgy, td, r, hr, hhb]; omega
                  | false =>
                      have hb : delayedBit m = false := by
                        simp [hbit_def, delayedStep, hp, hgy, td, r, hr, hhb]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      refine ⟨hrange_succ false hb.symm, by omega, (fun h => by cases h), ?_, ?_, by simp⟩
                      · simp [delayedStageOf, st, hp, hgy, td, r, hr, hhb, cantorSeq, ← hcant]
                      · simp [delayedStageOf, st, hp, hgy, td, r, hr, hhb]; omega
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              cases hw : st.waitRem.isEmpty with
              | false =>
                  have hb : delayedBit m = false := by
                    simp [hbit_def, delayedStep, hp, hgy, hw]
                  simp only [Bool.not_false, ↓reduceIte]
                  refine ⟨hrange_succ false hb.symm, by omega,
                    fun _ k hk => hph1_step k hk hb, ?_, ?_, ?_⟩
                  · simp [delayedStageOf, st, hp, hgy, hw, hcant]
                  · simp [delayedStageOf, st, hp, hgy, hw]; omega
                  · simp only [List.length_tail]; omega
              | true =>
                  have hb : delayedBit m = false := by
                    simp [hbit_def, delayedStep, hp, hgy, hw]
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨hrange_succ false hb.symm, by omega, (fun h => by cases h), ?_, ?_, by simp⟩
                  · simp [delayedStageOf, st, hp, hgy, hw, cantorSeq, ← hcant]
                  · simp [delayedStageOf, st, hp, hgy, hw]; omega

/-- Length bounds on all fields of `delayedStateAt m`. -/
private theorem delayedStateAt_lengths (m : Nat) :
    let st := delayedStateAt m
    st.curMask.length = m ∧
    st.frozenMask.length ≤ m ∧
    st.degW.length ≤ m ∧
    st.codeW.length ≤ m ∧
    st.limW.length ≤ m ∧
    st.waitRem.length ≤ 2 ^ m + 5 * m + 2 * maskBodyEncLen + 40 := by
  rcases delayedStateAt_inv m with ⟨hcur, hfrz, _, hcant, hstg, hwait⟩
  have hci := cantorSeq_inv (delayedStageOf m)
  rw [← hcant] at hci
  rcases hci with ⟨_, _, hsum, hlim⟩
  dsimp only at hsum hlim
  have hcode : (delayedStateAt m).codeW.length ≤ dyadicIdx (delayedStateAt m).codeW := by
    have := ofDyadicIdx_length_le (dyadicIdx (delayedStateAt m).codeW)
    simpa [ofDyadicIdx_dyadicIdx] using this
  refine ⟨by rw [hcur]; simp, hfrz, by omega, by omega, by omega, hwait⟩

/-- Every Cantor stage `k` is reached in Phase 0, fires Phase 0 at some `m₀` (defeating the clocked
`P`-decider `(codeW, degW)` on `1^{m₀}`), and completes Phase 1 (defeating any total `PolyFn` witness
finder `(codeW, degW)` on `tableDescWord frozenMask`) before entering stage `k + 1`. -/
private theorem delayedStateAt_stage_progress (k : Nat) :
    ∃ mStart : Nat,
      (delayedStateAt mStart).phase = false ∧
      delayedStageOf mStart = k ∧
      ((delayedStateAt mStart).degW, (delayedStateAt mStart).codeW, (delayedStateAt mStart).limW) =
        cantorSeq k := by
  classical
  induction k with
  | zero => exact ⟨0, rfl, rfl, rfl⟩
  | succ k ih =>
      rcases ih with ⟨m0, hph0, hst0, hcant0⟩
      set dW := (delayedStateAt m0).degW
      set cW := (delayedStateAt m0).codeW
      set lW := (delayedStateAt m0).limW
      -- Phase 0 terminates at the least `m ≥ m0` with `clockP dW.length m ≤ 2^m`.
      have hex0 : ∃ j : Nat, clockP dW.length (m0 + j) ≤ 2 ^ (m0 + j) := by
        rcases exp_dominates_clockP dW.length with ⟨N0, hN0⟩
        exact ⟨N0, hN0 (m0 + N0) (by omega)⟩
      set j0 := Nat.find hex0
      have hstay0 : ∀ t ≤ j0,
          (delayedStateAt (m0 + t)).phase = false ∧
          delayedStageOf (m0 + t) = k ∧
          (delayedStateAt (m0 + t)).degW = dW ∧
          (delayedStateAt (m0 + t)).codeW = cW ∧
          (delayedStateAt (m0 + t)).limW = lW := by
        intro t ht
        induction t with
        | zero => exact ⟨hph0, hst0, rfl, rfl, rfl⟩
        | succ t ih' =>
            rcases ih' (by omega) with ⟨hpt, hst, hdt, hct, hlt⟩
            have hnot : ¬ clockP dW.length (m0 + t) ≤ 2 ^ (m0 + t) :=
              Nat.find_min hex0 (by omega)
            have hremp : (simClockedPure cW dW (tallyWord (m0 + t)) (2 ^ (m0 + t))).isEmpty = true := by
              simp [simClockedPure, hnot]
            have hnext : delayedStateAt (m0 + (t + 1)) =
                (delayedStep (m0 + t) (delayedStateAt (m0 + t))).1 := rfl
            rw [hnext]; unfold delayedStep
            simp only [hpt, Bool.not_false, ↓reduceIte, hdt, hct, hlt, hremp]
            refine ⟨trivial, ?_, trivial, trivial, trivial⟩
            change delayedStageOf ((m0 + t) + 1) = k
            simp [delayedStageOf, hpt, hst]
      rcases hstay0 j0 (le_refl j0) with ⟨hpA, hstA, hdA, hcA, hlA⟩
      have hbud0 : clockP dW.length (m0 + j0) ≤ 2 ^ (m0 + j0) := Nat.find_spec hex0
      have hr0_ne : (simClockedPure cW dW (tallyWord (m0 + j0)) (2 ^ (m0 + j0))).isEmpty = false := by
        simp only [simClockedPure, tallyWord_length, hbud0, ↓reduceIte]
        cases isOracleFree (decodeProgW cW)
        · rfl
        · cases evalWord emptyOracle (decodeProgW cW) [tallyWord (m0 + j0)]
              (clockP dW.length (m0 + j0)) <;> rfl
      -- Step `m0 + j0` transitions into Phase 1a at `m1 := m0 + j0 + 1`.
      set m1 := m0 + j0 + 1
      have hst1_eq : delayedStateAt m1 = (delayedStep (m0 + j0) (delayedStateAt (m0 + j0))).1 := rfl
      have h1a : (delayedStateAt m1).phase = true ∧ (delayedStateAt m1).gotY = false ∧
          delayedStageOf m1 = k ∧ (delayedStateAt m1).degW = dW ∧
          (delayedStateAt m1).codeW = cW ∧ (delayedStateAt m1).limW = lW := by
        rw [hst1_eq]; unfold delayedStep
        simp only [hpA, Bool.not_false, ↓reduceIte, hdA, hcA, hlA, hr0_ne, Bool.false_eq_true]
        exact ⟨trivial, trivial, by simp [m1, delayedStageOf, hpA, hstA], trivial, trivial, trivial⟩
      set fMask := (delayedStateAt m1).frozenMask
      set td := tableDescWord fMask
      -- Phase 1a terminates at the least `j` with `clockP dW.length td.length ≤ 2 ^ (m1 + j)`.
      have hex1 : ∃ j : Nat, clockP dW.length td.length ≤ 2 ^ (m1 + j) := by
        refine ⟨clockP dW.length td.length, ?_⟩
        have hlt := Nat.lt_two_pow_self (n := m1 + clockP dW.length td.length)
        omega
      set j1 := Nat.find hex1
      have hstay1 : ∀ t ≤ j1,
          (delayedStateAt (m1 + t)).phase = true ∧
          (delayedStateAt (m1 + t)).gotY = false ∧
          (delayedStateAt (m1 + t)).frozenMask = fMask ∧
          delayedStageOf (m1 + t) = k ∧
          (delayedStateAt (m1 + t)).degW = dW ∧
          (delayedStateAt (m1 + t)).codeW = cW ∧
          (delayedStateAt (m1 + t)).limW = lW := by
        intro t ht
        induction t with
        | zero => exact ⟨h1a.1, h1a.2.1, rfl, h1a.2.2.1, h1a.2.2.2.1, h1a.2.2.2.2.1, h1a.2.2.2.2.2⟩
        | succ t ih' =>
            rcases ih' (by omega) with ⟨hpt, hgt, hft, hst, hdt, hct, hlt⟩
            have hnot : ¬ clockP dW.length td.length ≤ 2 ^ (m1 + t) :=
              Nat.find_min hex1 (by omega)
            have hremp : (simClockedPure cW dW td (2 ^ (m1 + t))).isEmpty = true := by
              simp [simClockedPure, hnot]
            have hnext : delayedStateAt (m1 + (t + 1)) =
                (delayedStep (m1 + t) (delayedStateAt (m1 + t))).1 := rfl
            rw [hnext]; unfold delayedStep
            simp only [hpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt, Bool.not_false,
              hft, hdt, hct, hlt, td, hremp]
            refine ⟨trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩
            change delayedStageOf ((m1 + t) + 1) = k
            simp [delayedStageOf, hpt, hgt, hft, hdt, hct, td, hremp, hst]
      rcases hstay1 j1 (le_refl j1) with ⟨hpB, hgB, hfB, hstB, hdB, hcB, hlB⟩
      have hbud1 : clockP dW.length td.length ≤ 2 ^ (m1 + j1) := Nat.find_spec hex1
      set r1 := simClockedPure cW dW td (2 ^ (m1 + j1))
      have hr1_ne : r1.isEmpty = false := by
        simp only [r1, simClockedPure, hbud1, ↓reduceIte]
        cases isOracleFree (decodeProgW cW)
        · rfl
        · cases evalWord emptyOracle (decodeProgW cW) [td] (clockP dW.length td.length) <;> rfl
      cases hhb1 : headBool r1 with
      | false =>
          -- Finder failed to halt within clock: immediately enters stage `k + 1` at `m1 + j1 + 1`!
          refine ⟨m1 + j1 + 1, ?_, ?_, ?_⟩
          · change (delayedStep (m1 + j1) (delayedStateAt (m1 + j1))).1.phase = false
            unfold delayedStep
            simp [hpB, hgB, hfB, hdB, hcB, hlB, td, r1, hr1_ne, hhb1]
          · simp [delayedStageOf, hpB, hgB, hfB, hdB, hcB, td, r1, hr1_ne, hhb1, hstB]
          · change ((delayedStep (m1 + j1) (delayedStateAt (m1 + j1))).1.degW,
              (delayedStep (m1 + j1) (delayedStateAt (m1 + j1))).1.codeW,
              (delayedStep (m1 + j1) (delayedStateAt (m1 + j1))).1.limW) = cantorSeq (k + 1)
            unfold delayedStep
            simp only [hpB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgB, Bool.not_false,
              hfB, hdB, hcB, hlB, td, r1, hr1_ne, hhb1, cantorSeq, ← hcant0]
      | true =>
          -- Enters Phase 1b with `waitRem = r1.tail` at `m2 := m1 + j1 + 1` and counts down `r1.tail.length` steps.
          set m2 := m1 + j1 + 1
          set y := r1.tail
          have h2b : (delayedStateAt m2).phase = true ∧ (delayedStateAt m2).gotY = true ∧
              (delayedStateAt m2).waitRem = y ∧ delayedStageOf m2 = k ∧
              (delayedStateAt m2).degW = dW ∧ (delayedStateAt m2).codeW = cW ∧
              (delayedStateAt m2).limW = lW := by
            have hstep : delayedStateAt m2 = (delayedStep (m1 + j1) (delayedStateAt (m1 + j1))).1 := rfl
            rw [hstep]; unfold delayedStep
            simp only [hpB, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgB, Bool.not_false,
              hfB, hdB, hcB, hlB, td, r1, hr1_ne, hhb1, y]
            exact ⟨trivial, trivial, trivial,
              by simp [m2, delayedStageOf, hpB, hgB, hfB, hdB, hcB, td, r1, hr1_ne, hhb1, hstB],
              trivial, trivial, trivial⟩
          have hcount : ∀ t ≤ y.length,
              (delayedStateAt (m2 + t)).phase = true ∧
              (delayedStateAt (m2 + t)).gotY = true ∧
              (delayedStateAt (m2 + t)).waitRem = y.drop t ∧
              delayedStageOf (m2 + t) = k ∧
              (delayedStateAt (m2 + t)).degW = dW ∧
              (delayedStateAt (m2 + t)).codeW = cW ∧
              (delayedStateAt (m2 + t)).limW = lW := by
            intro t ht
            induction t with
            | zero => simpa using h2b
            | succ t ih' =>
                rcases ih' (by omega) with ⟨hpt, hgt, hwt, hst, hdt, hct, hlt⟩
                have hne : (y.drop t).isEmpty = false := by
                  rw [List.isEmpty_eq_false_iff_exists_mem]
                  have hpos : 0 < (y.drop t).length := by simp; omega
                  exact ⟨(y.drop t)[0], List.getElem_mem hpos⟩
                have hdrop_tail : (y.drop t).tail = y.drop (t + 1) := by
                  cases hd : y.drop t with
                  | nil => simp [hd] at hne
                  | cons _ tl =>
                      have h1 : y.drop (t + 1) = (y.drop t).drop 1 := by simp [List.drop_drop]
                      rw [h1, hd]; rfl
                have hnext : delayedStateAt (m2 + (t + 1)) =
                    (delayedStep (m2 + t) (delayedStateAt (m2 + t))).1 := rfl
                rw [hnext]; unfold delayedStep
                simp only [hpt, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgt, hwt, hne,
                  Bool.not_false, hdt, hct, hlt, hdrop_tail]
                refine ⟨trivial, trivial, trivial, ?_, trivial, trivial, trivial⟩
                change delayedStageOf ((m2 + t) + 1) = k
                simp [delayedStageOf, hpt, hgt, hwt, hne, hst]
          rcases hcount y.length (le_refl y.length) with ⟨hpC, hgC, hwC, hstC, hdC, hcC, hlC⟩
          have hwNil : (delayedStateAt (m2 + y.length)).waitRem.isEmpty = true := by
            rw [hwC, List.drop_length]; rfl
          refine ⟨m2 + y.length + 1, ?_, ?_, ?_⟩
          · change (delayedStep (m2 + y.length) (delayedStateAt (m2 + y.length))).1.phase = false
            unfold delayedStep
            simp [hpC, hgC, hwNil]
          · simp [delayedStageOf, hpC, hgC, hwNil, hstC]
          · change ((delayedStep (m2 + y.length) (delayedStateAt (m2 + y.length))).1.degW,
              (delayedStep (m2 + y.length) (delayedStateAt (m2 + y.length))).1.codeW,
              (delayedStep (m2 + y.length) (delayedStateAt (m2 + y.length))).1.limW) =
              cantorSeq (k + 1)
            unfold delayedStep
            simp only [hpC, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hgC, hwNil,
              hdC, hcC, hlC, cantorSeq, ← hcant0]

/-- `delayedDiagLang` does not belong to `InP`. -/
theorem delayedDiagLang_not_inP : ¬ InP delayedDiagLang := by
  classical
  rintro ⟨p, B, hof, hB⟩
  rcases B.le_clockP with ⟨d, hd⟩
  rcases cantorSeq_surj d (encodeProgW p) with ⟨k, hk⟩
  rcases delayedStateAt_stage_progress k with ⟨m0, hph0, _, hcant0⟩
  rw [hk] at hcant0
  have hd0 : (delayedStateAt m0).degW = tallyWord d := by
    simpa using congrArg Prod.fst hcant0
  have hc0 : (delayedStateAt m0).codeW = encodeProgW p := by
    simpa using congrArg (fun t => t.2.1) hcant0
  have hex0 : ∃ j : Nat, clockP d (m0 + j) ≤ 2 ^ (m0 + j) := by
    rcases exp_dominates_clockP d with ⟨N0, hN0⟩
    exact ⟨N0, hN0 (m0 + N0) (by omega)⟩
  set j0 := Nat.find hex0
  have hstay : ∀ t ≤ j0,
      (delayedStateAt (m0 + t)).phase = false ∧
      (delayedStateAt (m0 + t)).degW = tallyWord d ∧
      (delayedStateAt (m0 + t)).codeW = encodeProgW p := by
    intro t ht
    induction t with
    | zero => exact ⟨hph0, hd0, hc0⟩
    | succ t ih =>
        rcases ih (by omega) with ⟨hpt, hdt, hct⟩
        have hnot : ¬ clockP d (m0 + t) ≤ 2 ^ (m0 + t) := Nat.find_min hex0 (by omega)
        have hremp : (simClockedPure (encodeProgW p) (tallyWord d) (tallyWord (m0 + t))
            (2 ^ (m0 + t))).isEmpty = true := by simp [simClockedPure, hnot]
        have hnext : delayedStateAt (m0 + (t + 1)) =
            (delayedStep (m0 + t) (delayedStateAt (m0 + t))).1 := rfl
        rw [hnext]; unfold delayedStep
        simp [hpt, hdt, hct, hremp]
  rcases hstay j0 (le_refl j0) with ⟨hpA, hdA, hcA⟩
  have hbud : clockP d (m0 + j0) ≤ 2 ^ (m0 + j0) := Nat.find_spec hex0
  rcases hB (tallyWord (m0 + j0)) with ⟨s, _, hev⟩
  have hev' := evalWord_mono (hd (tallyWord (m0 + j0)).length) hev
  simp only [tallyWord_length] at hev'
  have hof' : isOracleFree p = true := hof
  have hr : simClockedPure (encodeProgW p) (tallyWord d) (tallyWord (m0 + j0)) (2 ^ (m0 + j0)) =
      true :: [delayedDiagLang (tallyWord (m0 + j0))] := by
    simp [simClockedPure, hbud, hof', hev']
  have hbit : delayedBit (m0 + j0) = !delayedDiagLang (tallyWord (m0 + j0)) := by
    unfold delayedBit delayedStep
    simp [hpA, hdA, hcA, hr, headBool]
    cases delayedDiagLang (tallyWord (m0 + j0)) <;> rfl
  have hdl : delayedDiagLang (tallyWord (m0 + j0)) = delayedBit (m0 + j0) := by
    simp [delayedDiagLang]
  rw [hdl] at hbit
  cases h : delayedBit (m0 + j0) <;> simp [h] at hbit

/-- `delayedDiagLang` is **NOT** `P`-uniformly hard (`¬ IsPUniformlyHard delayedDiagLang`):
for every candidate `PolyFn` witness finder `f`, Phase 1 of the stage indexing `f` freezes a finite
table `tableDescWord fMask` and pads `delayedDiagLang` with `false` past `|(f (tableDescWord fMask))|`,
forcing the table decider to agree with `delayedDiagLang` on `f`'s proposed counterexample. -/
theorem delayedDiagLang_not_p_uniformly_hard : ¬ IsPUniformlyHard delayedDiagLang := by
  classical
  rintro ⟨f, ⟨pf, Bf, hof, hBf⟩, hdef⟩
  rcases Bf.le_clockP with ⟨df, hdf⟩
  rcases cantorSeq_surj df (encodeProgW pf) with ⟨k, hk⟩
  rcases delayedStateAt_stage_progress k with ⟨m0, hph0, _, hcant0⟩
  rw [hk] at hcant0
  have hd0 : (delayedStateAt m0).degW = tallyWord df := by simpa using congrArg Prod.fst hcant0
  have hc0 : (delayedStateAt m0).codeW = encodeProgW pf := by
    simpa using congrArg (fun t => t.2.1) hcant0
  -- Advance through Phase 0 to enter Phase 1a at `m1`.
  have hex0 : ∃ j : Nat, clockP df (m0 + j) ≤ 2 ^ (m0 + j) := by
    rcases exp_dominates_clockP df with ⟨N0, hN0⟩
    exact ⟨N0, hN0 (m0 + N0) (by omega)⟩
  set j0 := Nat.find hex0
  have hstay0 : ∀ t ≤ j0,
      (delayedStateAt (m0 + t)).phase = false ∧
      (delayedStateAt (m0 + t)).degW = tallyWord df ∧
      (delayedStateAt (m0 + t)).codeW = encodeProgW pf := by
    intro t ht
    induction t with
    | zero => exact ⟨hph0, hd0, hc0⟩
    | succ t ih =>
        rcases ih (by omega) with ⟨hpt, hdt, hct⟩
        have hnot : ¬ clockP df (m0 + t) ≤ 2 ^ (m0 + t) := Nat.find_min hex0 (by omega)
        have hremp : (simClockedPure (encodeProgW pf) (tallyWord df) (tallyWord (m0 + t))
            (2 ^ (m0 + t))).isEmpty = true := by simp [simClockedPure, hnot]
        have hnext : delayedStateAt (m0 + (t + 1)) =
            (delayedStep (m0 + t) (delayedStateAt (m0 + t))).1 := rfl
        rw [hnext]; unfold delayedStep; simp [hpt, hdt, hct, hremp]
  rcases hstay0 j0 (le_refl j0) with ⟨hpA, hdA, hcA⟩
  have hbud0 : clockP df (m0 + j0) ≤ 2 ^ (m0 + j0) := Nat.find_spec hex0
  have hr0_ne : (simClockedPure (encodeProgW pf) (tallyWord df) (tallyWord (m0 + j0))
      (2 ^ (m0 + j0))).isEmpty = false := by
    simp only [simClockedPure, tallyWord_length, hbud0, ↓reduceIte]
    cases isOracleFree (decodeProgW (encodeProgW pf))
    · rfl
    · cases evalWord emptyOracle (decodeProgW (encodeProgW pf)) [tallyWord (m0 + j0)]
          (clockP df (m0 + j0)) <;> rfl
  set m1 := m0 + j0 + 1
  have h1a : (delayedStateAt m1).phase = true ∧ (delayedStateAt m1).gotY = false ∧
      (delayedStateAt m1).degW = tallyWord df ∧ (delayedStateAt m1).codeW = encodeProgW pf := by
    have hstep : delayedStateAt m1 = (delayedStep (m0 + j0) (delayedStateAt (m0 + j0))).1 := rfl
    rw [hstep]; unfold delayedStep
    simp [hpA, hdA, hcA, hr0_ne]
  set fMask := (delayedStateAt m1).frozenMask
  set td := tableDescWord fMask
  -- Advance through Phase 1a until `clockP df td.length ≤ 2 ^ (m1 + j1)`.
  have hex1 : ∃ j : Nat, clockP df td.length ≤ 2 ^ (m1 + j) := by
    refine ⟨clockP df td.length, ?_⟩
    have hlt := Nat.lt_two_pow_self (n := m1 + clockP df td.length)
    omega
  set j1 := Nat.find hex1
  have hstay1 : ∀ t ≤ j1,
      (delayedStateAt (m1 + t)).phase = true ∧
      (delayedStateAt (m1 + t)).gotY = false ∧
      (delayedStateAt (m1 + t)).frozenMask = fMask ∧
      (delayedStateAt (m1 + t)).degW = tallyWord df ∧
      (delayedStateAt (m1 + t)).codeW = encodeProgW pf := by
    intro t ht
    induction t with
    | zero => exact ⟨h1a.1, h1a.2.1, rfl, h1a.2.2.1, h1a.2.2.2⟩
    | succ t ih =>
        rcases ih (by omega) with ⟨hpt, hgt, hft, hdt, hct⟩
        have hnot : ¬ clockP df td.length ≤ 2 ^ (m1 + t) := Nat.find_min hex1 (by omega)
        have hremp : (simClockedPure (encodeProgW pf) (tallyWord df) td (2 ^ (m1 + t))).isEmpty = true := by
          simp [simClockedPure, hnot]
        have hnext : delayedStateAt (m1 + (t + 1)) =
            (delayedStep (m1 + t) (delayedStateAt (m1 + t))).1 := rfl
        rw [hnext]; unfold delayedStep; simp [hpt, hgt, hft, hdt, hct, td, hremp]
  rcases hstay1 j1 (le_refl j1) with ⟨hpB, hgB, hfB, hdB, hcB⟩
  have hbud1 : clockP df td.length ≤ 2 ^ (m1 + j1) := Nat.find_spec hex1
  rcases hBf td with ⟨sf, _, hevf⟩
  have hevf' := evalWord_mono (hdf td.length) hevf
  have hof' : isOracleFree pf = true := hof
  have hr1 : simClockedPure (encodeProgW pf) (tallyWord df) td (2 ^ (m1 + j1)) = true :: f td := by
    simp [simClockedPure, hbud1, hof', hevf']
  -- Step `m1 + j1` enters Phase 1b with `waitRem = f td` and frozen mask `fMask`.
  set m2 := m1 + j1 + 1
  set y := f td
  have h2b : (delayedStateAt m2).phase = true ∧ (delayedStateAt m2).gotY = true ∧
      (delayedStateAt m2).frozenMask = fMask ∧ (delayedStateAt m2).waitRem = y := by
    have hstep : delayedStateAt m2 = (delayedStep (m1 + j1) (delayedStateAt (m1 + j1))).1 := rfl
    rw [hstep]; unfold delayedStep
    simp [hpB, hgB, hfB, hdB, hcB, td, hr1, y, headBool]
  have hcount : ∀ t ≤ y.length,
      (delayedStateAt (m2 + t)).phase = true ∧
      (delayedStateAt (m2 + t)).gotY = true ∧
      (delayedStateAt (m2 + t)).frozenMask = fMask ∧
      (delayedStateAt (m2 + t)).waitRem = y.drop t := by
    intro t ht
    induction t with
    | zero => simpa using h2b
    | succ t ih =>
        rcases ih (by omega) with ⟨hpt, hgt, hft, hwt⟩
        have hne : (y.drop t).isEmpty = false := by
          rw [List.isEmpty_eq_false_iff_exists_mem]
          have hpos : 0 < (y.drop t).length := by simp; omega
          exact ⟨(y.drop t)[0], List.getElem_mem hpos⟩
        have hdrop_tail : (y.drop t).tail = y.drop (t + 1) := by
          cases hd : y.drop t with
          | nil => simp [hd] at hne
          | cons _ tl =>
              have h1 : y.drop (t + 1) = (y.drop t).drop 1 := by simp [List.drop_drop]
              rw [h1, hd]; rfl
        have hnext : delayedStateAt (m2 + (t + 1)) =
            (delayedStep (m2 + t) (delayedStateAt (m2 + t))).1 := rfl
        rw [hnext]; unfold delayedStep
        simp [hpt, hgt, hft, hwt, hne, hdrop_tail]
  rcases hcount y.length (le_refl y.length) with ⟨hpC, _, hfC, _⟩
  -- At `m2 + y.length > y.length`, Phase-1 agreement forces `delayedDiagLang y = clockedPRunW td y`!
  have hinvC := (delayedStateAt_inv (m2 + y.length)).2.2.1 hpC
  rw [hfC] at hinvC
  have hagree : clockedPRun (dyadicIdx td) y = delayedDiagLang y := by
    unfold clockedPRun delayedDiagLang
    rw [ofDyadicIdx_dyadicIdx, clockedPRunW_tableDescWord]
    cases ht : isTallyWord y with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        exact (hinvC y.length (by omega)).symm
  have hcontra := hdef (dyadicIdx td)
  rw [ofDyadicIdx_dyadicIdx] at hcontra
  exact hcontra hagree

/-- Helper `WordProg` computing `pairWord deg' (pairWord code' lim')` for `cantorNext` from
packed `tailW = pairWord degW (pairWord codeW limW)` at `.var vIdx`. -/
private def cantorNextProg (vIdx : Nat) : WordProg :=
  .ite (.unary .isNil (.unary .fstW (.var vIdx)))
    (.letE (.unary (.consBit true) (.unary .sndW (.unary .sndW (.var vIdx))))
      (.binary .pairW (.var 0) (.binary .pairW (.const []) (.var 0))))
    (.binary .pairW (.unary .tailW (.unary .fstW (.var vIdx)))
      (.binary .pairW (incDyadicProg (.unary .fstW (.unary .sndW (.var vIdx))))
        (.unary .sndW (.unary .sndW (.var vIdx)))))

/-- `cantorNextProg` is oracle-free. -/
private theorem cantorNextProg_oracleFree (vIdx : Nat) : OracleFree (cantorNextProg vIdx) := by
  have hi := incDyadicProg_oracleFree (e := .unary .fstW (.unary .sndW (.var vIdx))) rfl
  unfold OracleFree at hi ⊢
  simp [cantorNextProg, isOracleFree, hi]

/-- Compositional evaluation of `cantorNextProg`. -/
private theorem evalTo_cantorNext (env : List Word) (vIdx : Nat) (degW codeW limW : Word)
    (hget : env.getD vIdx [] = pairWord degW (pairWord codeW limW)) :
    let nxt := cantorNext degW codeW limW
    ∃ s ≤ 40 * (degW.length + codeW.length + limW.length + 4) ^ 2 + 80,
      EvalTo emptyOracle (cantorNextProg vIdx) env
        (pairWord nxt.1 (pairWord nxt.2.1 nxt.2.2)) s [] := by
  have hcond := evalTo_unary (op := .isNil) (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env vIdx))
  simp only [hget, evalUnaryOp, fstWord_pairWord] at hcond
  cases hdeg : degW with
  | nil =>
      have hl := evalTo_unary (op := .consBit true) (evalTo_unary (op := .sndW)
        (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env vIdx)))
      simp only [hget, evalUnaryOp, sndWord_pairWord] at hl
      set nl := true :: limW
      have hbody := evalTo_binary (op := .pairW) (evalTo_var emptyOracle (nl :: env) 0)
        (evalTo_binary (op := .pairW) (evalTo_const emptyOracle (nl :: env) [])
          (evalTo_var emptyOracle (nl :: env) 0))
      have hi := evalTo_ite_true
        (f := .binary .pairW (.unary .tailW (.unary .fstW (.var vIdx)))
          (.binary .pairW (incDyadicProg (.unary .fstW (.unary .sndW (.var vIdx))))
            (.unary .sndW (.unary .sndW (.var vIdx)))))
        hcond (by simp [hdeg]) (evalTo_letE hl hbody)
      have hi' := evalTo_congr_out
        (v' := pairWord (cantorNext [] codeW limW).1
          (pairWord (cantorNext [] codeW limW).2.1 (cantorNext [] codeW limW).2.2))
        (evalTo_congr_qs (qs' := []) hi (by simp))
        (by simp [cantorNext, evalBinOp, nl])
      refine ⟨_, ?_, hi'⟩
      simp only [unaryOpCost, binOpCost, evalBinOp, List.getD_cons_zero, pairWord_length, nl, hdeg,
        List.length_cons, List.length_nil]
      nlinarith
  | cons b ds =>
      have htl := evalTo_unary (op := .tailW) (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env vIdx))
      rcases evalTo_incDyadic (evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW)
        (evalTo_var emptyOracle env vIdx))) with ⟨sinc, hsinc, hEtInc⟩
      have hlm := evalTo_unary (op := .sndW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env vIdx))
      have hbr := evalTo_binary (op := .pairW) htl (evalTo_binary (op := .pairW) hEtInc hlm)
      have hi := evalTo_ite_false
        (t := .letE (.unary (.consBit true) (.unary .sndW (.unary .sndW (.var vIdx))))
          (.binary .pairW (.var 0) (.binary .pairW (.const []) (.var 0))))
        hcond (by simp [hdeg]) hbr
      have hi' := evalTo_congr_out
        (v' := pairWord (cantorNext (b :: ds) codeW limW).1
          (pairWord (cantorNext (b :: ds) codeW limW).2.1 (cantorNext (b :: ds) codeW limW).2.2))
        (evalTo_congr_qs (qs' := []) hi (by simp))
        (by rw [hget]; simp [cantorNext, evalUnaryOp, evalBinOp, hdeg])
      have hincLen := DF98UniformHardnessAndTallyModelCore.incDyadic_length_le codeW
      refine ⟨_, ?_, hi'⟩
      simp only [unaryOpCost, binOpCost, hget, evalUnaryOp, evalBinOp, fstWord_pairWord,
        sndWord_pairWord, pairWord_length, hdeg, List.length_cons, List.length_tail,
        Nat.add_sub_cancel] at hsinc ⊢
      have hsq : (codeW.length + 2) ^ 2 ≤ (ds.length + 1 + codeW.length + limW.length + 4) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hlin : 5 * (ds.length + 1 + codeW.length + limW.length + 4) ≤
          (ds.length + 1 + codeW.length + limW.length + 4) ^ 2 := by
        nlinarith
      omega

/-- Phase 1b branch when `waitRem` is empty: advance Cantor tuple and return to Phase 0. -/
private def delayedPhase1bNilProg : WordProg :=
  .binary .pairW
    (.binary .pairW (.binary .appendW (.var 6) (.const [false]))
      (.binary .pairW (.var 4)
        (.binary .pairW (.const [false])
          (.binary .pairW (.const [false])
            (.binary .pairW (.const []) (cantorNextProg 0))))))
    (.const [false])

/-- Phase 1b branch when `waitRem` is non-empty: drop one bit from `waitRem` and remain in Phase 1b. -/
private def delayedPhase1bConsProg : WordProg :=
  .binary .pairW
    (.binary .pairW (.binary .appendW (.var 6) (.const [false]))
      (.binary .pairW (.var 4)
        (.binary .pairW (.const [true])
          (.binary .pairW (.const [true])
            (.binary .pairW (.unary .tailW (.unary .fstW (.var 1))) (.var 0))))))
    (.const [false])

/-- Phase 1b dispatch on whether `waitRem` is empty. -/
private def delayedPhase1bProg : WordProg :=
  .ite (.unary .isNil (.unary .fstW (.var 1))) delayedPhase1bNilProg delayedPhase1bConsProg

/-- Phase 1a branch when candidate finder simulation times out (`r = []`). -/
private def delayedPhase1aNilProg : WordProg :=
  .binary .pairW
    (.binary .pairW (.binary .appendW (.var 7) (.const [false]))
      (.binary .pairW (.var 5)
        (.binary .pairW (.const [true])
          (.binary .pairW (.const [false])
            (.binary .pairW (.const []) (.var 1))))))
    (.const [false])

/-- Phase 1a branch when candidate finder finishes inside the clock (`headBool r = true`). -/
private def delayedPhase1aHeadTProg : WordProg :=
  .binary .pairW
    (.binary .pairW (.binary .appendW (.var 7) (.const [false]))
      (.binary .pairW (.var 5)
        (.binary .pairW (.const [true])
          (.binary .pairW (.const [true])
            (.binary .pairW (.unary .tailW (.var 0)) (.var 1))))))
    (.const [false])

/-- Phase 1a branch when candidate finder exceeds its polynomial clock (`headBool r = false`). -/
private def delayedPhase1aHeadFProg : WordProg :=
  .binary .pairW
    (.binary .pairW (.binary .appendW (.var 7) (.const [false]))
      (.binary .pairW (.var 5)
        (.binary .pairW (.const [false])
          (.binary .pairW (.const [false])
            (.binary .pairW (.const []) (cantorNextProg 1))))))
    (.const [false])

/-- Phase 1a inner branch on `headBool r` once `r ≠ []`. -/
private def delayedPhase1aNonNilProg : WordProg :=
  .ite (.unary .headBit (.var 0)) delayedPhase1aHeadTProg delayedPhase1aHeadFProg

/-- Phase 1a subprogram simulating the active candidate finder on `tableDescProg frozen`. -/
private def delayedPhase1aProg : WordProg :=
  .letE (.simClocked (.unary .fstW (.unary .sndW (.var 0)))
      (.unary .fstW (.var 0)) (tableDescProg (.var 4)) (.var 7))
    (.ite (.unary .isNil (.var 0)) delayedPhase1aNilProg delayedPhase1aNonNilProg)

/-- Phase 1 subprogram dispatching between Phase 1b (`gotY = true`) and Phase 1a (`gotY = false`). -/
private def delayedPhase1Prog : WordProg :=
  .ite (.unary .headBit (.unary .fstW (.var 2))) delayedPhase1bProg delayedPhase1aProg

/-- Phase 0 branch when candidate `P`-decider simulation times out (`r = []`). -/
private def delayedPhase0NilProg : WordProg :=
  .binary .pairW
    (.binary .pairW (.binary .appendW (.var 7) (.const [false]))
      (.binary .pairW (.var 5)
        (.binary .pairW (.const [false])
          (.binary .pairW (.const [false])
            (.binary .pairW (.const []) (.var 1))))))
    (.const [false])

/-- Phase 0 branch when candidate `P`-decider finishes: flip its output bit and freeze the mask. -/
private def delayedPhase0ConsProg : WordProg :=
  .letE (.ite (.unary .headBit (.var 0))
      (.unary .notBit (.unary .tailW (.var 0))) (.const [true]))
    (.letE (.binary .appendW (.var 8) (.var 0))
      (.binary .pairW
        (.binary .pairW (.var 0)
          (.binary .pairW (.var 0)
            (.binary .pairW (.const [true])
              (.binary .pairW (.const [false])
                (.binary .pairW (.const []) (.var 3))))))
        (.var 1)))

/-- Phase 0 subprogram simulating the active candidate `P`-decider on `mW`. -/
private def delayedPhase0Prog : WordProg :=
  .letE (.simClocked (.unary .fstW (.unary .sndW (.var 0)))
      (.unary .fstW (.var 0)) (.var 8) (.var 7))
    (.ite (.unary .isNil (.var 0)) delayedPhase0NilProg delayedPhase0ConsProg)

/-- Top-level phase dispatch computing `pairWord (packDelayedState nxt.1) [nxt.2]`. -/
private def delayedBranchProg : WordProg :=
  .ite (.unary .headBit (.unary .fstW (.var 3))) delayedPhase1Prog delayedPhase0Prog

/-- Loop step program advancing `(packDelayedState st, mW, capW, [lastBit])` by one tally length `m`. -/
private def delayedStepProg : WordProg :=
  -- Env on entry: `[b] :: acc :: [x]` where `acc = pairWord stW (pairWord mW (pairWord capW [lb]))`.
  .letE (.unary .fstW (.var 1))
    -- 0: stW
    (.letE (.unary .fstW (.unary .sndW (.var 2)))
      -- 0: mW, 1: stW
      (.letE (.unary .fstW (.unary .sndW (.unary .sndW (.var 3))))
        -- 0: capW, 1: mW, 2: stW
        (.letE (.unary .fstW (.var 2))
          -- 0: curMask, 1: capW, 2: mW, 3: stW
          (.letE (.unary .sndW (.var 3))
            -- 0: s1 = pair frozen (pair [phase] (pair [gotY] (pair waitRem cant)))
            (.letE (.unary .fstW (.var 0))
              -- 0: frozen, 1: s1, 2: curMask, 3: capW, 4: mW, 5: stW
              (.letE (.unary .sndW (.var 1))
                -- 0: s2 = pair [phase] (pair [gotY] (pair waitRem cant))
                (.letE (.unary .sndW (.var 0))
                  -- 0: s3 = pair [gotY] (pair waitRem cant)
                  (.letE (.unary .sndW (.var 0))
                    -- 0: s4 = pair waitRem cant
                    (.letE (.unary .sndW (.var 0))
                      -- 0: cant = pair degW (pair codeW limW)
                      -- 1: s4, 2: s3, 3: s2, 4: frozen, 5: s1, 6: curMask, 7: capW, 8: mW, 9: stW
                      (.letE delayedBranchProg
                        -- 0: pair stW' [bit], 1: cant, ..., 8: capW, 9: mW
                        (.binary .pairW (.unary .fstW (.var 0))
                          (.binary .pairW (.unary (.consBit true) (.var 9))
                            (.binary .pairW (.binary .appendW (.var 8) (.var 8))
                              (.unary .sndW (.var 0)))))))))))))))

/-- `delayedStepProg` is oracle-free. -/
private theorem delayedStepProg_oracleFree : OracleFree delayedStepProg := by
  have hc0 := cantorNextProg_oracleFree 0
  have hc1 := cantorNextProg_oracleFree 1
  have htd := tableDescProg_oracleFree (maskE := .var 4) rfl
  unfold OracleFree at hc0 hc1 htd ⊢
  simp [delayedStepProg, delayedBranchProg, delayedPhase1Prog, delayedPhase1bProg,
    delayedPhase1bNilProg, delayedPhase1bConsProg, delayedPhase1aProg, delayedPhase1aNilProg,
    delayedPhase1aNonNilProg, delayedPhase1aHeadTProg, delayedPhase1aHeadFProg,
    delayedPhase0Prog, delayedPhase0NilProg, delayedPhase0ConsProg, isOracleFree, hc0, hc1, htd]

/-- Complete `WordProg` deciding `delayedDiagLang` in exponential time `2^{O(n)}`. -/
def delayedDiagProg : WordProg :=
  .ite (isTallyProg (.var 0))
    (.unary .headBit (.unary .sndW (.unary .sndW (.unary .sndW
      (.loopBits (.unary (.consBit true) (.var 0))
        (.binary .pairW (.const (packDelayedState initDelayedState))
          (.binary .pairW (.const [])
            (.binary .pairW (.const [true]) (.const [false]))))
        delayedStepProg)))))
    (.const [false])

/-- `delayedDiagProg` is oracle-free. -/
theorem delayedDiagProg_oracleFree : OracleFree delayedDiagProg := by
  have ht := isTallyProg_oracleFree (e := .var 0) rfl
  have hs := delayedStepProg_oracleFree
  unfold OracleFree at ht hs ⊢
  simp [delayedDiagProg, isOracleFree, ht, hs]

/-- Exact length upper bound on `packDelayedState (delayedStateAt m)`. -/
private theorem packDelayedState_length_le (m : Nat) :
    (packDelayedState (delayedStateAt m)).length ≤
      2 * 2 ^ m + 25 * m + 4 * maskBodyEncLen + 110 := by
  rcases delayedStateAt_lengths m with ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [packDelayedState, pairWord_length, List.length_singleton]
  omega

/-- Constant step-cost multiplier for one iteration of `delayedStepProg`. -/
private def delayedStepC : Nat := 256 * maskBodyEncLen + 16384

/-- Quadratic-vs-exponential helper used to bound `cantorNextProg` steps by `O(2^m)`. -/
private theorem three_mul_add_four_sq_le (m : Nat) : (3 * m + 4) ^ 2 ≤ 64 * 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by omega)
      have h2 : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self (n := n))
      have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
      have hsq : (3 * (n + 1) + 4) ^ 2 = (3 * n + 4) ^ 2 + 18 * n + 33 := by ring
      omega

/-- Phase 0 branch evaluation helper for `evalTo_delayedStep`. -/
private theorem evalTo_delayedPhase0 (m : Nat) (env : List Word)
    (hph : (delayedStateAt m).phase = false)
    (h0 : env.getD 0 [] = pairWord (delayedStateAt m).degW
      (pairWord (delayedStateAt m).codeW (delayedStateAt m).limW))
    (h4 : env.getD 4 [] = (delayedStateAt m).frozenMask)
    (h6 : env.getD 6 [] = (delayedStateAt m).curMask)
    (h7 : env.getD 7 [] = tallyWord (2 ^ m))
    (h8 : env.getD 8 [] = tallyWord m) :
    let st := delayedStateAt m
    let nxt := delayedStep m st
    ∃ sb ≤ (60 * maskBodyEncLen + 4096) * 2 ^ m,
      EvalTo emptyOracle delayedPhase0Prog env
        (pairWord (packDelayedState nxt.1) [nxt.2]) sb [] := by
  set st := delayedStateAt m
  set nxt := delayedStep m st
  rcases delayedStateAt_lengths m with ⟨hLcur, hLfrz, hLdeg, hLcode, hLlim, _⟩
  change st.curMask.length = m at hLcur
  change st.frozenMask.length ≤ m at hLfrz
  change st.degW.length ≤ m at hLdeg
  change st.codeW.length ≤ m at hLcode
  change st.limW.length ≤ m at hLlim
  have hm_le_pow : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have h1p : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hsim0 := evalTo_simClocked
    (evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env 0)))
    (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env 0))
    (evalTo_var emptyOracle env 8) (evalTo_var emptyOracle env 7)
  have hcapLen : (tallyWord (2 ^ m)).length = 2 ^ m := tallyWord_length (2 ^ m)
  simp only [h0, h7, h8, evalUnaryOp, fstWord_pairWord, sndWord_pairWord, hcapLen] at hsim0
  set r0 := simClockedPure st.codeW st.degW (tallyWord m) (2 ^ m)
  have hsim0' := evalTo_congr_out (v' := r0) hsim0 rfl
  set env11 : List Word := r0 :: env
  have hnil0 := evalTo_unary (op := .isNil) (evalTo_var emptyOracle env11 0)
  simp only [env11, List.getD_cons_zero, evalUnaryOp] at hnil0
  cases hr0 : r0.isEmpty with
  | true =>
      have hpack := evalTo_binary (op := .pairW)
        (evalTo_binary (op := .pairW)
          (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env11 7)
            (evalTo_const emptyOracle env11 [false]))
          (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env11 5)
            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [false])
              (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [false])
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [])
                  (evalTo_var emptyOracle env11 1))))))
        (evalTo_const emptyOracle env11 [false])
      have hbr := evalTo_ite_true (f := delayedPhase0ConsProg) hnil0 (by simp [hr0]) hpack
      have htop := evalTo_letE hsim0' hbr
      have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
        (evalTo_congr_qs (qs' := []) htop (by simp))
        (by
          simp only [env11, List.getD_cons_succ, h0, h4, h6]
          simp [nxt, delayedStep, hph, r0, hr0, packDelayedState, evalBinOp])
      refine ⟨_, ?_, htop'⟩
      simp only [unaryOpCost, binOpCost, env11, List.getD_cons_succ, h0, h4,
        h6, evalBinOp, pairWord_length, List.length_append, List.length_singleton, List.length_nil,
        tallyWord_length]
      have hmb_le : 0 ≤ 60 * (maskBodyEncLen * 2 ^ m) := Nat.zero_le _
      have hrhs : (60 * maskBodyEncLen + 4096) * 2 ^ m = 60 * (maskBodyEncLen * 2 ^ m) + 4096 * 2 ^ m := by
        ring
      rw [hrhs]; omega
  | false =>
      have hbitE : ∃ sbit ≤ 8, EvalTo emptyOracle
          (.ite (.unary .headBit (.var 0)) (.unary .notBit (.unary .tailW (.var 0)))
            (.const [true]))
          env11 [!(if headBool r0 then headBool r0.tail else false)] sbit [] := by
        have hcnd := evalTo_unary (op := .headBit) (evalTo_var emptyOracle env11 0)
        have hcnd' := evalTo_congr_out (v' := [headBool r0]) hcnd (by
          simp only [env11, List.getD_cons_zero]
          cases hr0' : r0 with
          | nil => simp [hr0'] at hr0
          | cons b0 _ => cases b0 <;> simp [evalUnaryOp, headBool])
        cases hhb : headBool r0 with
        | true =>
            have ht := evalTo_unary (op := .notBit) (evalTo_unary (op := .tailW)
              (evalTo_var emptyOracle env11 0))
            have hi := evalTo_ite_true (f := .const [true]) hcnd' (by simp [hhb]) ht
            exact ⟨_, by simp [unaryOpCost],
              evalTo_congr_out (v' := [!headBool r0.tail])
                (evalTo_congr_qs (qs' := []) hi (by simp))
                (by simp [env11, evalUnaryOp])⟩
        | false =>
            have hi := evalTo_ite_false (t := .unary .notBit (.unary .tailW (.var 0)))
              hcnd' (by simp [hhb]) (evalTo_const emptyOracle env11 [true])
            exact ⟨_, by simp [unaryOpCost], evalTo_congr_qs (qs' := []) hi (by simp)⟩
      rcases hbitE with ⟨sbit, hsbit, hEtBit⟩
      set bit := !(if headBool r0 then headBool r0.tail else false)
      set env12 : List Word := [bit] :: env11
      have hnew := evalTo_binary (op := .appendW) (evalTo_var emptyOracle env12 8)
        (evalTo_var emptyOracle env12 0)
      simp only [env12, env11, List.getD_cons_succ, List.getD_cons_zero, h6, evalBinOp] at hnew
      set newMask := st.curMask ++ [bit]
      set env13 : List Word := newMask :: env12
      have hpack := evalTo_binary (op := .pairW)
        (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env13 0)
          (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env13 0)
            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env13 [true])
              (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env13 [false])
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env13 [])
                  (evalTo_var emptyOracle env13 3))))))
        (evalTo_var emptyOracle env13 1)
      have hbr := evalTo_ite_false (t := delayedPhase0NilProg) hnil0 (by simp [hr0])
        (evalTo_letE hEtBit (evalTo_letE hnew hpack))
      have htop := evalTo_letE hsim0' hbr
      have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
        (evalTo_congr_qs (qs' := []) htop (by simp))
        (by
          have hnxt : nxt = (⟨newMask, newMask, true, false, [], st.degW, st.codeW, st.limW⟩, bit) := by
            dsimp only [nxt, delayedStep, newMask, bit]
            simp only [hph, Bool.not_false, ↓reduceIte]
            change (if r0.isEmpty = true then _ else
              (DelayedState.mk (st.curMask ++ [!if headBool r0 then headBool r0.tail else false])
                (st.curMask ++ [!if headBool r0 then headBool r0.tail else false])
                true false [] st.degW st.codeW st.limW,
               !if headBool r0 then headBool r0.tail else false)) = _
            simp only [hr0, Bool.false_eq_true, ↓reduceIte]
          rw [hnxt]
          simp only [env13, env12, env11, List.getD_cons_succ, List.getD_cons_zero, h0, evalBinOp,
            packDelayedState])
      refine ⟨_, ?_, htop'⟩
      simp only [unaryOpCost, binOpCost, env13, env12, env11, List.getD_cons_succ,
        List.getD_cons_zero, h0, evalBinOp, pairWord_length, List.length_append,
        List.length_singleton, List.length_nil, tallyWord_length, newMask]
      have hmb_le : 0 ≤ 60 * (maskBodyEncLen * 2 ^ m) := Nat.zero_le _
      have hrhs : (60 * maskBodyEncLen + 4096) * 2 ^ m = 60 * (maskBodyEncLen * 2 ^ m) + 4096 * 2 ^ m := by
        ring
      rw [hrhs]; omega

/-- Phase 1b branch evaluation helper for `evalTo_delayedStep`. -/
private theorem evalTo_delayedPhase1b (m : Nat) (env : List Word)
    (hph : (delayedStateAt m).phase = true)
    (hgy : (delayedStateAt m).gotY = true)
    (h0 : env.getD 0 [] = pairWord (delayedStateAt m).degW
      (pairWord (delayedStateAt m).codeW (delayedStateAt m).limW))
    (h1 : env.getD 1 [] = pairWord (delayedStateAt m).waitRem
      (pairWord (delayedStateAt m).degW (pairWord (delayedStateAt m).codeW (delayedStateAt m).limW)))
    (h4 : env.getD 4 [] = (delayedStateAt m).frozenMask)
    (h6 : env.getD 6 [] = (delayedStateAt m).curMask) :
    let st := delayedStateAt m
    let nxt := delayedStep m st
    ∃ sb ≤ (60 * maskBodyEncLen + 4096) * 2 ^ m,
      EvalTo emptyOracle delayedPhase1bProg env
        (pairWord (packDelayedState nxt.1) [nxt.2]) sb [] := by
  set st := delayedStateAt m
  set nxt := delayedStep m st
  rcases delayedStateAt_lengths m with ⟨hLcur, hLfrz, hLdeg, hLcode, hLlim, hLwait⟩
  change st.curMask.length = m at hLcur
  change st.frozenMask.length ≤ m at hLfrz
  change st.degW.length ≤ m at hLdeg
  change st.codeW.length ≤ m at hLcode
  change st.limW.length ≤ m at hLlim
  change st.waitRem.length ≤ 2 ^ m + 5 * m + 2 * maskBodyEncLen + 40 at hLwait
  have hm_le_pow : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have h1p : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hmb_le : maskBodyEncLen ≤ maskBodyEncLen * 2 ^ m := Nat.le_mul_of_pos_right _ h1p
  have hrhs : (60 * maskBodyEncLen + 4096) * 2 ^ m = 60 * (maskBodyEncLen * 2 ^ m) + 4096 * 2 ^ m := by
    ring
  have hwCond := evalTo_unary (op := .isNil) (evalTo_unary (op := .fstW)
    (evalTo_var emptyOracle env 1))
  simp only [h1, evalUnaryOp, fstWord_pairWord] at hwCond
  cases hw : st.waitRem.isEmpty with
  | true =>
      rcases evalTo_cantorNext env 0 st.degW st.codeW st.limW h0 with ⟨scn, hscn, hEtCn⟩
      have hpack := evalTo_binary (op := .pairW)
        (evalTo_binary (op := .pairW)
          (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env 6)
            (evalTo_const emptyOracle env [false]))
          (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env 4)
            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env [false])
              (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env [false])
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env []) hEtCn)))))
        (evalTo_const emptyOracle env [false])
      have hbr1b := evalTo_ite_true (f := delayedPhase1bConsProg) hwCond (by simp [hw]) hpack
      have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
        (evalTo_congr_qs (qs' := []) hbr1b (by simp))
        (by
          simp only [h4, h6]
          simp [nxt, delayedStep, hph, hgy, hw, packDelayedState, evalBinOp])
      have hcnLen : (cantorNext st.degW st.codeW st.limW).1.length +
          (cantorNext st.degW st.codeW st.limW).2.1.length +
          (cantorNext st.degW st.codeW st.limW).2.2.length ≤ 3 * m + 4 := by
        unfold cantorNext; split_ifs
        · simp only [List.length_cons, List.length_nil]; omega
        · have := DF98UniformHardnessAndTallyModelCore.incDyadic_length_le st.codeW
          simp only [List.length_tail]; omega
      have hsq_le : (st.degW.length + st.codeW.length + st.limW.length + 4) ^ 2 ≤
          (3 * m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have hm2 := three_mul_add_four_sq_le m
      refine ⟨_, ?_, htop'⟩
      simp only [unaryOpCost, binOpCost, h4, h6, evalBinOp, pairWord_length,
        List.length_append, List.length_singleton, List.length_nil] at hscn ⊢
      rw [hrhs]; omega
  | false =>
      have hpack := evalTo_binary (op := .pairW)
        (evalTo_binary (op := .pairW)
          (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env 6)
            (evalTo_const emptyOracle env [false]))
          (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env 4)
            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env [true])
              (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env [true])
                (evalTo_binary (op := .pairW)
                  (evalTo_unary (op := .tailW) (evalTo_unary (op := .fstW)
                    (evalTo_var emptyOracle env 1)))
                  (evalTo_var emptyOracle env 0))))))
        (evalTo_const emptyOracle env [false])
      have hbr1b := evalTo_ite_false (t := delayedPhase1bNilProg) hwCond (by simp [hw]) hpack
      have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
        (evalTo_congr_qs (qs' := []) hbr1b (by simp))
        (by
          simp only [h0, h1, h4, h6]
          simp [nxt, delayedStep, hph, hgy, hw, packDelayedState, evalUnaryOp, evalBinOp])
      refine ⟨_, ?_, htop'⟩
      simp only [unaryOpCost, binOpCost, h0, h1, h4, h6, evalUnaryOp, evalBinOp,
        fstWord_pairWord, pairWord_length, List.length_append, List.length_tail,
        List.length_singleton]
      rw [hrhs]; omega

/-- Phase 1a branch evaluation helper for `evalTo_delayedStep`. -/
private theorem evalTo_delayedPhase1a (m : Nat) (env : List Word)
    (hph : (delayedStateAt m).phase = true)
    (hgy : (delayedStateAt m).gotY = false)
    (h0 : env.getD 0 [] = pairWord (delayedStateAt m).degW
      (pairWord (delayedStateAt m).codeW (delayedStateAt m).limW))
    (h4 : env.getD 4 [] = (delayedStateAt m).frozenMask)
    (h6 : env.getD 6 [] = (delayedStateAt m).curMask)
    (h7 : env.getD 7 [] = tallyWord (2 ^ m)) :
    let st := delayedStateAt m
    let nxt := delayedStep m st
    ∃ sb ≤ (60 * maskBodyEncLen + 4096) * 2 ^ m,
      EvalTo emptyOracle delayedPhase1aProg env
        (pairWord (packDelayedState nxt.1) [nxt.2]) sb [] := by
  set st := delayedStateAt m
  set nxt := delayedStep m st
  rcases delayedStateAt_lengths m with ⟨hLcur, hLfrz, hLdeg, hLcode, hLlim, _⟩
  change st.curMask.length = m at hLcur
  change st.frozenMask.length ≤ m at hLfrz
  change st.degW.length ≤ m at hLdeg
  change st.codeW.length ≤ m at hLcode
  change st.limW.length ≤ m at hLlim
  have hm_le_pow : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have h1p : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hmb_le : maskBodyEncLen ≤ maskBodyEncLen * 2 ^ m := Nat.le_mul_of_pos_right _ h1p
  have hrhs : (60 * maskBodyEncLen + 4096) * 2 ^ m = 60 * (maskBodyEncLen * 2 ^ m) + 4096 * 2 ^ m := by
    ring
  rcases evalTo_tableDesc (evalTo_var emptyOracle env 4) with ⟨std, hstd, hEtTd⟩
  rw [h4] at hstd hEtTd
  have hsim1 := evalTo_simClocked
    (evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env 0)))
    (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env 0))
    hEtTd (evalTo_var emptyOracle env 7)
  simp only [h0, h7, evalUnaryOp, fstWord_pairWord, sndWord_pairWord, tallyWord_length] at hsim1
  set td := tableDescWord st.frozenMask
  have hLtd : td.length ≤ 5 * st.frozenMask.length + 2 * maskBodyEncLen + 35 :=
    tableDescWord_length_le st.frozenMask
  set r1 := simClockedPure st.codeW st.degW td (2 ^ m)
  have hsim1' := evalTo_congr_out (v' := r1) hsim1 rfl
  set env11 : List Word := r1 :: env
  have hnil1 := evalTo_unary (op := .isNil) (evalTo_var emptyOracle env11 0)
  simp only [env11, List.getD_cons_zero, evalUnaryOp] at hnil1
  cases hr1 : r1.isEmpty with
  | true =>
      have hpack := evalTo_binary (op := .pairW)
        (evalTo_binary (op := .pairW)
          (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env11 7)
            (evalTo_const emptyOracle env11 [false]))
          (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env11 5)
            (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [true])
              (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [false])
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [])
                  (evalTo_var emptyOracle env11 1))))))
        (evalTo_const emptyOracle env11 [false])
      have hbr1a := evalTo_ite_true (f := delayedPhase1aNonNilProg) hnil1 (by simp [hr1]) hpack
      have htop := evalTo_letE hsim1' hbr1a
      have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
        (evalTo_congr_qs (qs' := []) htop (by simp))
        (by
          simp only [env11, List.getD_cons_succ, h0, h4, h6]
          simp [nxt, delayedStep, hph, hgy, td, r1, hr1, packDelayedState, evalBinOp])
      refine ⟨_, ?_, htop'⟩
      simp only [unaryOpCost, binOpCost, env11, List.getD_cons_succ, h0, h4,
        h6, evalBinOp, pairWord_length, List.length_append, List.length_singleton, List.length_nil]
      rw [hrhs]; omega
  | false =>
      have hhbC := evalTo_congr_out (v' := [headBool r1])
        (evalTo_unary (op := .headBit) (evalTo_var emptyOracle env11 0))
        (by
          simp only [env11, List.getD_cons_zero]
          cases hr1' : r1 with
          | nil => simp [hr1'] at hr1
          | cons b0 _ => cases b0 <;> simp [evalUnaryOp, headBool])
      cases hhb1 : headBool r1 with
      | true =>
          have hrtail_le : r1.tail.length ≤ 2 ^ m + 5 * m + 2 * maskBodyEncLen + 40 := by
            dsimp only [r1, simClockedPure] at hhb1 ⊢
            split_ifs at hhb1 with hbud hofp
            · cases hev : evalWord emptyOracle (decodeProgW st.codeW) [td]
                  (clockP st.degW.length td.length) with
              | none => simp [hev, headBool] at hhb1
              | some res =>
                  rcases res with ⟨vr, sr, qsr⟩
                  have hlen := evalWord_output_length_le hev
                  have hsb := evalWord_steps_bounds hev
                  simp only [maxEnvLen, Nat.max_zero] at hlen
                  simp only [hbud, ↓reduceIte, hofp, List.tail_cons]
                  omega
            · simp [headBool] at hhb1
            · simp [headBool] at hhb1
          have hpack := evalTo_binary (op := .pairW)
            (evalTo_binary (op := .pairW)
              (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env11 7)
                (evalTo_const emptyOracle env11 [false]))
              (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env11 5)
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [true])
                  (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [true])
                    (evalTo_binary (op := .pairW)
                      (evalTo_unary (op := .tailW) (evalTo_var emptyOracle env11 0))
                      (evalTo_var emptyOracle env11 1))))))
            (evalTo_const emptyOracle env11 [false])
          have hbr1b := evalTo_ite_true (f := delayedPhase1aHeadFProg) hhbC (by simp [hhb1]) hpack
          have hbr1a := evalTo_ite_false (t := delayedPhase1aNilProg) hnil1 (by simp [hr1]) hbr1b
          have htop := evalTo_letE hsim1' hbr1a
          have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
            (evalTo_congr_qs (qs' := []) htop (by simp))
            (by
              simp only [env11, List.getD_cons_succ, List.getD_cons_zero, h0, h4, h6]
              simp [nxt, delayedStep, hph, hgy, td, r1, hr1, hhb1, packDelayedState,
                evalUnaryOp, evalBinOp])
          refine ⟨_, ?_, htop'⟩
          simp only [unaryOpCost, binOpCost, env11, List.getD_cons_succ, List.getD_cons_zero, h0,
            h4, h6, evalUnaryOp, evalBinOp, pairWord_length, List.length_append,
            List.length_singleton]
          rw [hrhs]; omega
      | false =>
          have hget1 : env11.getD 1 [] = pairWord st.degW (pairWord st.codeW st.limW) := h0
          rcases evalTo_cantorNext env11 1 st.degW st.codeW st.limW hget1 with ⟨scn, hscn, hEtCn⟩
          have hpack := evalTo_binary (op := .pairW)
            (evalTo_binary (op := .pairW)
              (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env11 7)
                (evalTo_const emptyOracle env11 [false]))
              (evalTo_binary (op := .pairW) (evalTo_var emptyOracle env11 5)
                (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [false])
                  (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 [false])
                    (evalTo_binary (op := .pairW) (evalTo_const emptyOracle env11 []) hEtCn)))))
            (evalTo_const emptyOracle env11 [false])
          have hbr1b := evalTo_ite_false (t := delayedPhase1aHeadTProg) hhbC (by simp [hhb1]) hpack
          have hbr1a := evalTo_ite_false (t := delayedPhase1aNilProg) hnil1 (by simp [hr1]) hbr1b
          have htop := evalTo_letE hsim1' hbr1a
          have htop' := evalTo_congr_out (v' := pairWord (packDelayedState nxt.1) [nxt.2])
            (evalTo_congr_qs (qs' := []) htop (by simp))
            (by
              simp only [env11, List.getD_cons_succ, h4, h6]
              simp [nxt, delayedStep, hph, hgy, td, r1, hr1, hhb1, packDelayedState, evalBinOp])
          have hcnLen : (cantorNext st.degW st.codeW st.limW).1.length +
              (cantorNext st.degW st.codeW st.limW).2.1.length +
              (cantorNext st.degW st.codeW st.limW).2.2.length ≤ 3 * m + 4 := by
            unfold cantorNext; split_ifs
            · simp only [List.length_cons, List.length_nil]; omega
            · have := DF98UniformHardnessAndTallyModelCore.incDyadic_length_le st.codeW
              simp only [List.length_tail]; omega
          have hsq_le : (st.degW.length + st.codeW.length + st.limW.length + 4) ^ 2 ≤
              (3 * m + 4) ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have hm2 := three_mul_add_four_sq_le m
          refine ⟨_, ?_, htop'⟩
          simp only [unaryOpCost, binOpCost, env11, List.getD_cons_succ, h4, h6, evalBinOp,
            pairWord_length, List.length_append, List.length_singleton, List.length_nil] at hscn ⊢
          rw [hrhs]; omega

/-- Exact single-step evaluation and `O(2^m)` step bound for `delayedStepProg` at tally length `m`. -/
private theorem evalTo_delayedStep (x : Word) (b : Bool) (m : Nat) (lastBit : Bool) :
    let st := delayedStateAt m
    let nxt := delayedStep m st
    let acc := pairWord (packDelayedState st)
      (pairWord (tallyWord m) (pairWord (tallyWord (2 ^ m)) [lastBit]))
    let acc' := pairWord (packDelayedState nxt.1)
      (pairWord (tallyWord (m + 1)) (pairWord (tallyWord (2 ^ (m + 1))) [nxt.2]))
    ∃ s ≤ delayedStepC * 2 ^ m,
      EvalTo emptyOracle delayedStepProg ([b] :: acc :: [x]) acc' s [] := by
  set st := delayedStateAt m
  set nxt := delayedStep m st
  set stW := packDelayedState st
  set mW := tallyWord m
  set capW := tallyWord (2 ^ m)
  set acc := pairWord stW (pairWord mW (pairWord capW [lastBit]))
  set cant := pairWord st.degW (pairWord st.codeW st.limW)
  set s4 := pairWord st.waitRem cant
  set s3 := pairWord [st.gotY] s4
  set s2 := pairWord [st.phase] s3
  set s1 := pairWord st.frozenMask s2
  have hLstW : stW.length ≤ 2 * 2 ^ m + 25 * m + 4 * maskBodyEncLen + 110 :=
    packDelayedState_length_le m
  have hm_le_pow : m ≤ 2 ^ m := Nat.le_of_lt (Nat.lt_two_pow_self (n := m))
  have h1p : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
  have hmb_le : maskBodyEncLen ≤ maskBodyEncLen * 2 ^ m := Nat.le_mul_of_pos_right _ h1p
  have hLacc : acc.length ≤ 8 * 2 ^ m + 56 * m + 8 * maskBodyEncLen + 240 := by
    simp only [acc, pairWord_length, mW, capW, tallyWord_length, List.length_singleton]; omega
  have hLs1 : s1.length ≤ stW.length := by
    simp only [stW, packDelayedState, s1, s2, s3, s4, cant, pairWord_length]; omega
  have hLs2 : s2.length ≤ s1.length := by simp only [s1, pairWord_length]; omega
  have hLs3 : s3.length ≤ s2.length := by simp only [s2, pairWord_length]; omega
  have hLs4 : s4.length ≤ s3.length := by simp only [s3, pairWord_length]; omega
  have hLcant : cant.length ≤ s4.length := by simp only [s4, pairWord_length]; omega
  have hs2eq : (pairWord [st.phase] s3).length = s2.length := rfl
  have hs3eq : (pairWord [st.gotY] s4).length = s3.length := rfl
  -- Evaluate the 10 prefix `letE` bindings.
  set env0 : List Word := [[b], acc, x]
  have e0 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle env0 1)
  simp only [env0, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, acc, fstWord_pairWord] at e0
  set env1 : List Word := stW :: env0
  have e1 := evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env1 2))
  simp only [env1, env0, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, acc,
    fstWord_pairWord, sndWord_pairWord] at e1
  set env2 : List Word := mW :: env1
  have e2 := evalTo_unary (op := .fstW) (evalTo_unary (op := .sndW)
    (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env2 3)))
  simp only [env2, env1, env0, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, acc,
    fstWord_pairWord, sndWord_pairWord] at e2
  set env3 : List Word := capW :: env2
  have e3 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle env3 2)
  simp only [env3, env2, env1, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, stW,
    packDelayedState, fstWord_pairWord] at e3
  set env4 : List Word := st.curMask :: env3
  have e4 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle env4 3)
  simp only [env4, env3, env2, env1, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, stW,
    packDelayedState, sndWord_pairWord] at e4
  set env5 : List Word := s1 :: env4
  have e5 := evalTo_unary (op := .fstW) (evalTo_var emptyOracle env5 0)
  simp only [env5, List.getD_cons_zero, evalUnaryOp, s1, fstWord_pairWord] at e5
  set env6 : List Word := st.frozenMask :: env5
  have e6 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle env6 1)
  simp only [env6, env5, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, s1, sndWord_pairWord] at e6
  set env7 : List Word := s2 :: env6
  have e7 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle env7 0)
  simp only [env7, List.getD_cons_zero, evalUnaryOp, s2, sndWord_pairWord] at e7
  set env8 : List Word := s3 :: env7
  have e8 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle env8 0)
  simp only [env8, List.getD_cons_zero, evalUnaryOp, s3, sndWord_pairWord] at e8
  set env9 : List Word := s4 :: env8
  have e9 := evalTo_unary (op := .sndW) (evalTo_var emptyOracle env9 0)
  simp only [env9, List.getD_cons_zero, evalUnaryOp, s4, sndWord_pairWord] at e9
  set env10 : List Word := cant :: env9
  -- Combine the three phase helpers for `delayedBranchProg`.
  have hbranch : ∃ sb ≤ (60 * maskBodyEncLen + 4096) * 2 ^ m + 2 * s2.length + 2 * s3.length + 20,
      EvalTo emptyOracle delayedBranchProg env10
        (pairWord (packDelayedState nxt.1) [nxt.2]) sb [] := by
    have hphCond := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
      (evalTo_var emptyOracle env10 3))
    simp only [env10, env9, env8, env7, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp,
      s2, fstWord_pairWord] at hphCond
    cases hph : st.phase with
    | false =>
        rcases evalTo_delayedPhase0 m env10 hph rfl rfl rfl rfl rfl with ⟨sb, hsb, hEt⟩
        have htop := evalTo_ite_false (t := delayedPhase1Prog) hphCond (by simp [hph]) hEt
        refine ⟨_, ?_, evalTo_congr_qs (qs' := []) htop (by simp)⟩
        simp only [unaryOpCost, hs2eq]; omega
    | true =>
        have hgyCond := evalTo_unary (op := .headBit) (evalTo_unary (op := .fstW)
          (evalTo_var emptyOracle env10 2))
        simp only [env10, env9, env8, List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp,
          s3, fstWord_pairWord] at hgyCond
        cases hgy : st.gotY with
        | true =>
            rcases evalTo_delayedPhase1b m env10 hph hgy rfl rfl rfl rfl with ⟨sb, hsb, hEt⟩
            have hbr1 := evalTo_ite_true (f := delayedPhase1aProg) hgyCond (by simp [hgy]) hEt
            have htop := evalTo_ite_true (f := delayedPhase0Prog) hphCond (by simp [hph]) hbr1
            refine ⟨_, ?_, evalTo_congr_qs (qs' := []) htop (by simp)⟩
            simp only [unaryOpCost, hs2eq, hs3eq]; omega
        | false =>
            rcases evalTo_delayedPhase1a m env10 hph hgy rfl rfl rfl rfl with ⟨sb, hsb, hEt⟩
            have hbr1 := evalTo_ite_false (t := delayedPhase1bProg) hgyCond (by simp [hgy]) hEt
            have htop := evalTo_ite_true (f := delayedPhase0Prog) hphCond (by simp [hph]) hbr1
            refine ⟨_, ?_, evalTo_congr_qs (qs' := []) htop (by simp)⟩
            simp only [unaryOpCost, hs2eq, hs3eq]; omega
  rcases hbranch with ⟨sb, hsb, hEtBr⟩
  set resPair := pairWord (packDelayedState nxt.1) [nxt.2]
  set env11 : List Word := resPair :: env10
  have hfin := evalTo_binary (op := .pairW)
    (evalTo_unary (op := .fstW) (evalTo_var emptyOracle env11 0))
    (evalTo_binary (op := .pairW)
      (evalTo_unary (op := .consBit true) (evalTo_var emptyOracle env11 9))
      (evalTo_binary (op := .pairW)
        (evalTo_binary (op := .appendW) (evalTo_var emptyOracle env11 8)
          (evalTo_var emptyOracle env11 8))
        (evalTo_unary (op := .sndW) (evalTo_var emptyOracle env11 0))))
  have hfull := evalTo_letE e0 (evalTo_letE e1 (evalTo_letE e2 (evalTo_letE e3 (evalTo_letE e4
    (evalTo_letE e5 (evalTo_letE e6 (evalTo_letE e7 (evalTo_letE e8 (evalTo_letE e9
      (evalTo_letE hEtBr hfin))))))))))
  have hcap2 : capW ++ capW = tallyWord (2 ^ (m + 1)) := by
    simp only [capW, tallyWord_append]; congr 1; rw [Nat.pow_succ]; omega
  have hm1 : true :: mW = tallyWord (m + 1) := by simp [mW, tallyWord, List.replicate_succ]
  have hLnext : (packDelayedState nxt.1).length ≤ 4 * 2 ^ m + 25 * (m + 1) + 4 * maskBodyEncLen + 110 := by
    have h := packDelayedState_length_le (m + 1)
    have hp : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
    change (packDelayedState (delayedStateAt (m + 1))).length ≤ _
    omega
  have hfull' := evalTo_congr_out
    (v' := pairWord (packDelayedState nxt.1)
      (pairWord (tallyWord (m + 1)) (pairWord (tallyWord (2 ^ (m + 1))) [nxt.2])))
    (evalTo_congr_qs (qs' := []) hfull (by simp))
    (by simp [env11, env10, env9, env8, env7, env6, env5, env4, env3, env2, evalUnaryOp,
          evalBinOp, resPair, hcap2, hm1])
  refine ⟨_, ?_, hfull'⟩
  have hrhs1 : delayedStepC * 2 ^ m = 256 * (maskBodyEncLen * 2 ^ m) + 16384 * 2 ^ m := by
    dsimp only [delayedStepC]; ring
  have hrhs2 : (60 * maskBodyEncLen + 4096) * 2 ^ m = 60 * (maskBodyEncLen * 2 ^ m) + 4096 * 2 ^ m := by
    ring
  rw [hrhs2] at hsb
  rw [hrhs1]
  rcases delayedStateAt_lengths m with ⟨hLcur, hLfrz, hLdeg, hLcode, hLlim, hLwait⟩
  change st.curMask.length = m at hLcur
  change st.frozenMask.length ≤ m at hLfrz
  change st.degW.length ≤ m at hLdeg
  change st.codeW.length ≤ m at hLcode
  change st.limW.length ≤ m at hLlim
  change st.waitRem.length ≤ 2 ^ m + 5 * m + 2 * maskBodyEncLen + 40 at hLwait
  simp only [unaryOpCost, binOpCost, env11, env10, env9, env8, env7, env6, env5, env4, env3, env2,
    List.getD_cons_succ, List.getD_cons_zero, evalUnaryOp, evalBinOp, resPair, fstWord_pairWord,
    sndWord_pairWord, pairWord_length, List.length_append, List.length_cons, List.length_nil,
    mW, capW, tallyWord_length]
  omega

/-- `delayedDiagLang` belongs to `E = DTIME(2^{O(n)})`. -/
theorem delayedDiagLang_inE : InE delayedDiagLang := by
  let cE : Nat := delayedStepC + 100
  refine ⟨delayedDiagProg, cE, delayedDiagProg_oracleFree, fun x => ?_⟩
  have hce_ge : 2 * delayedStepC * 2 ^ (x.length + 1) + 32 * x.length + 400 ≤
      2 ^ (cE * (x.length + 1) + cE) := by
    have h1 : delayedStepC ≤ 2 ^ delayedStepC := Nat.le_of_lt (Nat.lt_two_pow_self)
    have h2 : 2 * delayedStepC * 2 ^ (x.length + 1) + 32 * x.length + 400 ≤
        2 ^ (delayedStepC + x.length + 20) := by
      have h20 : 2 ^ 20 = 1048576 := by decide
      have hx : x.length ≤ 2 ^ (x.length + 1) := by
        have := Nat.lt_two_pow_self (n := x.length + 1); omega
      have hmul : 2 ^ (delayedStepC + x.length + 20) =
          2 ^ delayedStepC * 2 ^ (x.length + 1) * 2 ^ 19 := by
        rw [← Nat.pow_add, ← Nat.pow_add]; ring_nf
      have h19 : 2 ^ 19 = 524288 := by decide
      have hp1 : 1 ≤ 2 ^ delayedStepC := Nat.one_le_pow _ _ (by omega)
      have hp2 : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
      rw [hmul, h19]; nlinarith
    have hexp : delayedStepC + x.length + 20 ≤ cE * (x.length + 1) + cE := by
      dsimp only [cE, delayedStepC]; nlinarith
    exact le_trans h2 (Nat.pow_le_pow_right (by omega) hexp)
  rcases evalTo_isTally (evalTo_var emptyOracle [x] 0) with ⟨stT, hstT, hEtT⟩
  simp only [List.getD_cons_zero] at hstT hEtT
  cases ht : isTallyWord x with
  | false =>
      have hite := evalTo_ite_false
        (t := .unary .headBit (.unary .sndW (.unary .sndW (.unary .sndW
          (.loopBits (.unary (.consBit true) (.var 0))
            (.binary .pairW (.const (packDelayedState initDelayedState))
              (.binary .pairW (.const [])
                (.binary .pairW (.const [true]) (.const [false]))))
            delayedStepProg)))))
        hEtT (by simp [ht]) (evalTo_const emptyOracle [x] [false])
      exact evalTo_bound_elim
        (evalTo_congr_out (v' := [delayedDiagLang x])
          (evalTo_congr_qs (qs' := []) hite (by simp))
          (by simp [delayedDiagLang, ht]))
        (by
          have h1p : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
          have hdc : 0 ≤ 2 * delayedStepC * 2 ^ (x.length + 1) := Nat.zero_le _
          simp only [List.length_singleton]; omega)
  | true =>
      -- Fold `evalTo_delayedStep` over `ws` with geometric sum `delayedStepC * (2^(m+|ws|) - 2^m)`.
      have hfold' : ∀ (ws : List Bool) (m : Nat) (lb : Bool),
          ∃ s ≤ delayedStepC * (2 ^ (m + ws.length) - 2 ^ m),
            ∃ lbF : Bool,
              (ws ≠ [] → lbF = delayedBit (m + ws.length - 1)) ∧
              EvalLoopTo emptyOracle delayedStepProg [x] ws
                (pairWord (packDelayedState (delayedStateAt m))
                  (pairWord (tallyWord m) (pairWord (tallyWord (2 ^ m)) [lb])))
                (pairWord (packDelayedState (delayedStateAt (m + ws.length)))
                  (pairWord (tallyWord (m + ws.length))
                    (pairWord (tallyWord (2 ^ (m + ws.length))) [lbF]))) s [] := by
        intro ws
        induction ws with
        | nil =>
            intro m lb
            exact ⟨0, Nat.zero_le _, lb, fun h => absurd rfl h,
              by simpa using evalLoopTo_nil emptyOracle delayedStepProg [x] _⟩
        | cons b bs ih =>
            intro m lb
            rcases evalTo_delayedStep x b m lb with ⟨s1, hs1, hEt1⟩
            rcases ih (m + 1) (delayedBit m) with ⟨s2, hs2, lbF, hlbF, hL2⟩
            have hLcomb := evalLoopTo_cons hEt1 hL2
            have hgeo : 2 ^ m + (2 ^ (m + 1 + bs.length) - 2 ^ (m + 1)) =
                2 ^ (m + (b :: bs).length) - 2 ^ m := by
              have hle1 : 2 ^ (m + 1) ≤ 2 ^ (m + 1 + bs.length) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ]; ring
              have hlen : m + (b :: bs).length = m + 1 + bs.length := by simp; omega
              rw [hlen]; omega
            refine ⟨_, ?_, lbF, ?_, by
              simpa [delayedStateAt, delayedBit, Nat.add_assoc, Nat.add_comm 1,
                List.append_nil] using hLcomb⟩
            · have : s1 + s2 ≤ delayedStepC * 2 ^ m + delayedStepC * (2 ^ (m + 1 + bs.length) - 2 ^ (m + 1)) :=
                Nat.add_le_add hs1 hs2
              rw [← Nat.mul_add, hgeo] at this; exact this
            · intro _
              cases bs with
              | nil =>
                  have hnil := hL2 s2 (le_refl s2)
                  simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hnil
                  have hbit := (pairWord_inj (pairWord_inj (pairWord_inj hnil.1).2).2).2
                  simpa using (List.cons.inj hbit).1.symm
              | cons b' bs' =>
                  have := hlbF (by simp)
                  simpa [Nat.add_assoc, Nat.add_comm 1] using this
      rcases hfold' (true :: x) 0 false with ⟨sL, hsL, lbF, hlbF, hEtL⟩
      have hlb_eq : lbF = delayedBit x.length := by
        simpa using hlbF (by simp)
      have hinit := evalTo_binary (op := .pairW)
        (evalTo_const emptyOracle [x] (packDelayedState initDelayedState))
        (evalTo_binary (op := .pairW) (evalTo_const emptyOracle [x] [])
          (evalTo_binary (op := .pairW) (evalTo_const emptyOracle [x] [true])
            (evalTo_const emptyOracle [x] [false])))
      have hinit' : EvalTo emptyOracle
          (.binary .pairW (.const (packDelayedState initDelayedState))
            (.binary .pairW (.const []) (.binary .pairW (.const [true]) (.const [false]))))
          [x]
          (pairWord (packDelayedState (delayedStateAt 0))
            (pairWord (tallyWord 0) (pairWord (tallyWord (2 ^ 0)) [false]))) _ [] :=
        hinit
      have hloop := evalTo_loopBits
        (evalTo_unary (op := .consBit true) (evalTo_var emptyOracle [x] 0))
        hinit'
        (by simpa [evalUnaryOp, List.getD_cons_zero] using hEtL)
      have hextr := evalTo_unary (op := .headBit) (evalTo_unary (op := .sndW)
        (evalTo_unary (op := .sndW) (evalTo_unary (op := .sndW) hloop)))
      have hite := evalTo_ite_true (f := .const [false]) hEtT (by simp [ht]) hextr
      have hLstF := packDelayedState_length_le (x.length + 1)
      have hLinit : (packDelayedState initDelayedState).length = 11 := by
        simp [packDelayedState, initDelayedState, pairWord_length]
      exact evalTo_bound_elim
        (evalTo_congr_out (v' := [delayedDiagLang x])
          (evalTo_congr_qs (qs' := []) hite (by simp))
          (by simp [delayedDiagLang, ht, evalUnaryOp, hlb_eq]))
        (by
          simp only [unaryOpCost, binOpCost, evalUnaryOp, evalBinOp, sndWord_pairWord,
            pairWord_length, tallyWord_length, hLinit, List.length_cons,
            List.length_nil, Nat.zero_add] at hsL ⊢
          have hpow1 : 1 ≤ 2 ^ (x.length + 1) := Nat.one_le_pow _ _ (by omega)
          have hsub : 2 ^ (x.length + 1) - 1 ≤ 2 ^ (x.length + 1) := Nat.sub_le _ _
          have hsL' : sL ≤ delayedStepC * 2 ^ (x.length + 1) :=
            le_trans hsL (Nat.mul_le_mul_left _ hsub)
          have hpx : x.length ≤ 2 ^ (x.length + 1) := by
            have := Nat.lt_two_pow_self (n := x.length + 1); omega
          have hmb1 : maskBodyEncLen ≤ maskBodyEncLen * 2 ^ (x.length + 1) :=
            Nat.le_mul_of_pos_right _ hpow1
          have hdc : delayedStepC * 2 ^ (x.length + 1) =
              256 * (maskBodyEncLen * 2 ^ (x.length + 1)) + 16384 * 2 ^ (x.length + 1) := by
            dsimp only [delayedStepC]; ring
          have hdc2 : 2 * delayedStepC * 2 ^ (x.length + 1) =
              2 * (delayedStepC * 2 ^ (x.length + 1)) := by ring
          rw [hdc2, hdc] at hce_ge
          rw [hdc] at hsL'
          omega)

/-- `delayedDiagLang` belongs to `EXP`. -/
theorem delayedDiagLang_inEXP : InEXP delayedDiagLang :=
  inE_sub_inEXP delayedDiagLang_inE

/-- `delayedDiagLang` is recursively uniformly hard for `P` across infinitely many lengths. -/
theorem delayedDiagLang_rec_inf_uniformly_hard : IsRecInfUniformlyHard delayedDiagLang :=
  computable_not_inP_implies_rec_inf_uniformly_hard
    (inEXP_implies_computableLang delayedDiagLang_inEXP) delayedDiagLang_not_inP

/-- `delayedDiagLang` is recursively uniformly hard for `P`. -/
theorem delayedDiagLang_rec_uniformly_hard : IsRecUniformlyHard delayedDiagLang :=
  isRecInfUniformlyHard_implies_rec delayedDiagLang_rec_inf_uniformly_hard

/-- **Flagship Theorem 3 (Downey–Fortnow 1998/2003 — `df98_exists_non_p_uniformly_hard_in_exp_not_in_p`):**
There exists an explicit tally language `L ∈ E ⊆ EXP` outside `P` that is recursively uniformly hard
for `P` across infinitely many input lengths, yet admits **no** polynomial-time witness finder. -/
theorem df98_exists_non_p_uniformly_hard_in_exp_not_in_p :
    ∃ L : Lang,
      IsTally L ∧ InE L ∧ InEXP L ∧ ¬ InP L ∧
      IsRecUniformlyHard L ∧ IsRecInfUniformlyHard L ∧ ¬ IsPUniformlyHard L :=
  ⟨delayedDiagLang, delayedDiagLang_isTally, delayedDiagLang_inE, delayedDiagLang_inEXP,
    delayedDiagLang_not_inP, delayedDiagLang_rec_uniformly_hard,
    delayedDiagLang_rec_inf_uniformly_hard, delayedDiagLang_not_p_uniformly_hard⟩

/-! ## Section 2: Sharpness Contrasts -/

/-- Single-point non-self-reducible perturbation of `satCNF` flipping `⟨0, []⟩` from `true` to `false`. -/
def satCNFPerturbed (φ : CNFFormula) : Bool :=
  if φ = ⟨0, []⟩ then false else satCNF φ

-- Classical non-computable tally stage construction killing every clocked `P`-decider `i` and
-- every candidate recursive witness finder `(pred, ext)` simultaneously.
open Classical in
private noncomputable def nonRecStagePrefix : Nat → Word
  | 0 => []
  | k + 1 =>
      let prev := nonRecStagePrefix k
      if k % 2 = 0 then
        -- Even stage `k = 2i`: defeat clocked `P`-decider `i` on `tallyWord prev.length`.
        prev ++ [!clockedPRun (k / 2) (tallyWord prev.length)]
      else
        -- Odd stage `k = 2e + 1`: defeat candidate `RecFn` `(pred, ext)` encoded by `ofDyadicIdx (k / 2)`.
        let td := tableDescWord prev
        let code := ofDyadicIdx (k / 2)
        let pred := decodeProgW (fstWord code)
        let ext := decodeProgW (sndWord code)
        if h : ∃ y : Word, ∃ j : Nat,
            (∃ fp vp sp, evalWord emptyOracle pred [pairWord td (ofDyadicIdx j)] fp = some (vp, sp, []) ∧
              headBool vp = true) ∧
            (∀ j' < j, ∀ fp vp sp,
              evalWord emptyOracle pred [pairWord td (ofDyadicIdx j')] fp = some (vp, sp, []) →
              headBool vp = false) ∧
            (∃ fe se, evalWord emptyOracle ext [pairWord td (ofDyadicIdx j)] fe = some (y, se, [])) then
          let y := Classical.choose h
          prev ++ List.replicate (y.length + 1) false
        else prev

-- Unfolding equation for `nonRecStagePrefix (k + 1)`.
open Classical in
private theorem nonRecStagePrefix_succ (k : Nat) :
    nonRecStagePrefix (k + 1) =
      let prev := nonRecStagePrefix k
      if k % 2 = 0 then
        prev ++ [!clockedPRun (k / 2) (tallyWord prev.length)]
      else
        let td := tableDescWord prev
        let code := ofDyadicIdx (k / 2)
        let pred := decodeProgW (fstWord code)
        let ext := decodeProgW (sndWord code)
        if h : ∃ y : Word, ∃ j : Nat,
            (∃ fp vp sp, evalWord emptyOracle pred [pairWord td (ofDyadicIdx j)] fp = some (vp, sp, []) ∧
              headBool vp = true) ∧
            (∀ j' < j, ∀ fp vp sp,
              evalWord emptyOracle pred [pairWord td (ofDyadicIdx j')] fp = some (vp, sp, []) →
              headBool vp = false) ∧
            (∃ fe se, evalWord emptyOracle ext [pairWord td (ofDyadicIdx j)] fe = some (y, se, [])) then
          let y := Classical.choose h
          prev ++ List.replicate (y.length + 1) false
        else prev := rfl

/-- Monotonicity of `nonRecStagePrefix`: earlier stages are prefixes of later stages. -/
private theorem nonRecStagePrefix_isPrefix (a b : Nat) (hab : a ≤ b) :
    nonRecStagePrefix a <+: nonRecStagePrefix b := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst this; exact List.prefix_rfl
  | succ b ih =>
      by_cases heq : a = b + 1
      · subst heq; exact List.prefix_rfl
      · have h1 := ih (by omega)
        have hstep : nonRecStagePrefix b <+: nonRecStagePrefix (b + 1) := by
          rw [nonRecStagePrefix_succ]
          dsimp only
          split_ifs
          · exact List.prefix_append _ _
          · exact List.prefix_append _ _
          · exact List.prefix_rfl
        exact h1.trans hstep

/-- Even stages strictly increase the length of `nonRecStagePrefix`. -/
private theorem nonRecStagePrefix_length_ge (n : Nat) :
    n ≤ (nonRecStagePrefix (2 * n)).length := by
  induction n with
  | zero => simp [nonRecStagePrefix]
  | succ n ih =>
      have h1 : (nonRecStagePrefix (2 * n)).length + 1 =
          (nonRecStagePrefix (2 * n + 1)).length := by
        rw [nonRecStagePrefix_succ]; simp
      have h2 := (nonRecStagePrefix_isPrefix (2 * n + 1) (2 * (n + 1)) (by omega)).length_le
      omega

/-- Classical non-computable tally language lying outside `InP` yet not recursively uniformly hard. -/
noncomputable def nonRecUniformLang (x : Word) : Bool :=
  if isTallyWord x then
    (nonRecStagePrefix (2 * (x.length + 1))).getD x.length false
  else false

/-- `getD` stability along any prefix extension of `nonRecStagePrefix`. -/
private theorem nonRecStagePrefix_getD_eq {k₁ k₂ idx : Nat}
    (hk : k₁ ≤ k₂) (hlt : idx < (nonRecStagePrefix k₁).length) :
    (nonRecStagePrefix k₂).getD idx false = (nonRecStagePrefix k₁).getD idx false := by
  rcases nonRecStagePrefix_isPrefix k₁ k₂ hk with ⟨suf, hsuf⟩
  rw [← hsuf, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hlt]

/-- `nonRecUniformLang` on `1^m` agrees with every stage prefix of length `> m`. -/
private theorem nonRecUniformLang_eq_prefix {k m : Nat}
    (hlt : m < (nonRecStagePrefix k).length) :
    nonRecUniformLang (tallyWord m) = (nonRecStagePrefix k).getD m false := by
  unfold nonRecUniformLang
  simp only [isTallyWord_tallyWord, ↓reduceIte, tallyWord_length]
  have hm_lt : m < (nonRecStagePrefix (2 * (m + 1))).length := by
    have := nonRecStagePrefix_length_ge (m + 1); omega
  by_cases hle : k ≤ 2 * (m + 1)
  · exact nonRecStagePrefix_getD_eq hle hlt
  · exact (nonRecStagePrefix_getD_eq (by omega) hm_lt).symm

/-- **Sharpness Contrast 1 (`df98_non_self_reducible_no_local_check`):**
Self-reducibility and computability are genuinely essential for Downey–Fortnow's effective witness
search:
1. Perturbing `satCNF` at a single base formula (`satCNFPerturbed`) breaks `cnfLocalCheck`
   certification: any decider agreeing with `satCNFPerturbed` fails `cnfLocalCheck` at `⟨0, []⟩`,
   while `satCNF` passes `cnfLocalCheck` everywhere yet disagrees with `satCNFPerturbed`;
2. There exists a tally language `L ∉ InP` (`nonRecUniformLang`) that is **not** even recursively
   uniformly hard (`¬ IsRecUniformlyHard L`). -/
theorem df98_non_self_reducible_no_local_check :
    ((∀ M : Word → Bool, (∀ φ, M (encodeCNF φ) = satCNFPerturbed φ) →
        cnfLocalCheck M ⟨0, []⟩ = false) ∧
      (∀ φ, cnfLocalCheck satCNFLang φ = true) ∧
      satCNFLang (encodeCNF ⟨0, []⟩) ≠ satCNFPerturbed ⟨0, []⟩) ∧
    (∃ L : Lang, IsTally L ∧ ¬ InP L ∧ ¬ IsRecUniformlyHard L) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨nonRecUniformLang, ?_, ?_, ?_⟩⟩
  · intro M hM
    simp [cnfLocalCheck, hM ⟨0, []⟩, satCNFPerturbed]
  · exact (cnfLocalCheck_all_iff_correct satCNFLang).mpr (fun φ => by simp [satCNFLang])
  · simp [satCNFLang, satCNFPerturbed, satCNF, wordsOfLen, evalCNF]
  · intro x hx
    unfold nonRecUniformLang at hx
    cases ht : isTallyWord x with
    | false => simp [ht] at hx
    | true => exact (isTallyWord_iff x).mp ht
  · intro hP
    rcases (inP_iff_exists_clockedP nonRecUniformLang).mp hP with ⟨i, hi⟩
    set m := (nonRecStagePrefix (2 * i)).length
    have hstep : nonRecStagePrefix (2 * i + 1) =
        nonRecStagePrefix (2 * i) ++ [!clockedPRun i (tallyWord m)] := by
      rw [nonRecStagePrefix_succ]; simp [m]
    have hlt : m < (nonRecStagePrefix (2 * i + 1)).length := by rw [hstep]; simp [m]
    have heq := nonRecUniformLang_eq_prefix hlt
    rw [hstep, List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl m)] at heq
    simp only [m, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at heq
    rw [← hi (tallyWord m)] at heq
    cases h : clockedPRun i (tallyWord m) <;> simp [m, h] at heq
  · rintro ⟨f, ⟨pred, ext, hTotP, hTotE, hRec⟩, hdef⟩
    let code := pairWord (encodeProgW pred) (encodeProgW ext)
    let e := dyadicIdx code
    let k := 2 * e + 1
    let prev := nonRecStagePrefix k
    let td := tableDescWord prev
    rcases hRec td with ⟨j, hhit, hmin, hext⟩
    have hex : ∃ y : Word, ∃ j0 : Nat,
        (∃ fp vp sp, evalWord emptyOracle (decodeProgW (fstWord (ofDyadicIdx (k / 2))))
            [pairWord td (ofDyadicIdx j0)] fp = some (vp, sp, []) ∧ headBool vp = true) ∧
        (∀ j' < j0, ∀ fp vp sp,
          evalWord emptyOracle (decodeProgW (fstWord (ofDyadicIdx (k / 2))))
            [pairWord td (ofDyadicIdx j')] fp = some (vp, sp, []) → headBool vp = false) ∧
        (∃ fe se, evalWord emptyOracle (decodeProgW (sndWord (ofDyadicIdx (k / 2))))
          [pairWord td (ofDyadicIdx j0)] fe = some (y, se, [])) := by
      have hk2 : k / 2 = e := by omega
      rw [hk2, ofDyadicIdx_dyadicIdx]
      simp only [code, fstWord_pairWord, sndWord_pairWord, decodeProgW_encodeProgW]
      exact ⟨f td, j, hhit, hmin, hext⟩
    have hchoose_eq : Classical.choose hex = f td := by
      set y0 := Classical.choose hex
      have hspec : ∃ j0 : Nat,
          (∃ fp vp sp, evalWord emptyOracle (decodeProgW (fstWord (ofDyadicIdx (k / 2))))
              [pairWord td (ofDyadicIdx j0)] fp = some (vp, sp, []) ∧ headBool vp = true) ∧
          (∀ j' < j0, ∀ fp vp sp,
            evalWord emptyOracle (decodeProgW (fstWord (ofDyadicIdx (k / 2))))
              [pairWord td (ofDyadicIdx j')] fp = some (vp, sp, []) → headBool vp = false) ∧
          (∃ fe se, evalWord emptyOracle (decodeProgW (sndWord (ofDyadicIdx (k / 2))))
            [pairWord td (ofDyadicIdx j0)] fe = some (y0, se, [])) := Classical.choose_spec hex
      have hk2 : k / 2 = e := by omega
      simp only [hk2, e, ofDyadicIdx_dyadicIdx, code, fstWord_pairWord, sndWord_pairWord,
        decodeProgW_encodeProgW] at hspec
      rcases hspec with ⟨j0, ⟨fp0, vp0, sp0, hev0, hhb0⟩, hmin0, ⟨fe0, se0, hexe0⟩⟩
      rcases hhit with ⟨fp1, vp1, sp1, hev1, hhb1⟩
      rcases hext with ⟨fe1, se1, hexe1⟩
      have hj_eq : j0 = j := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have := hmin j0 hlt fp0 vp0 sp0 hev0; rw [hhb0] at this; cases this
        · have := hmin0 j hgt fp1 vp1 sp1 hev1; rw [hhb1] at this; cases this
      subst hj_eq
      exact (evalWord_det hexe0 hexe1).1
    have hstep : nonRecStagePrefix (k + 1) = prev ++ List.replicate ((f td).length + 1) false := by
      have hmod : k % 2 ≠ 0 := by omega
      rw [nonRecStagePrefix_succ]
      simp only [hmod, ↓reduceIte, prev, td, hex, ↓reduceDIte, hchoose_eq]
    have hagree : clockedPRun (dyadicIdx td) (f td) = nonRecUniformLang (f td) := by
      unfold clockedPRun
      rw [ofDyadicIdx_dyadicIdx, clockedPRunW_tableDescWord]
      cases ht : isTallyWord (f td) with
      | false => simp [nonRecUniformLang, ht]
      | true =>
          simp only [↓reduceIte]
          have htw := eq_tallyWord_of_isTallyWord ht
          have hlt : (f td).length < (nonRecStagePrefix (k + 1)).length := by
            rw [hstep]; simp; omega
          rw [htw, nonRecUniformLang_eq_prefix hlt, hstep]
          by_cases hltp : (f td).length < prev.length
          · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hltp]
          · have hnone : prev[(f td).length]? = none := List.getElem?_eq_none (by omega)
            have hidx : (f td).length - prev.length < (f td).length + 1 := by omega
            have hge : prev.length ≤ (f td).length := by omega
            simp [List.getD_eq_getElem?_getD, hnone, List.getElem?_append_right hge, hidx]
    have hcontra := hdef (dyadicIdx td)
    rw [ofDyadicIdx_dyadicIdx] at hcontra
    exact hcontra hagree

/-- **Sharpness Contrast 2 (`df98_p_finder_strictly_stronger_than_rec`):**
Polynomial-time uniform hardness (`IsPUniformlyHard`) is strictly stronger than recursive uniform
hardness (`IsRecUniformlyHard`), even inside `InE ⊆ InEXP`. -/
theorem df98_p_finder_strictly_stronger_than_rec :
    (∀ L : Lang, IsPUniformlyHard L → IsRecUniformlyHard L) ∧
      ∃ L : Lang, InE L ∧ InEXP L ∧ ¬ InP L ∧ IsRecUniformlyHard L ∧ ¬ IsPUniformlyHard L :=
  ⟨fun _ => isPUniformlyHard_implies_rec,
    ⟨delayedDiagLang, delayedDiagLang_inE, delayedDiagLang_inEXP, delayedDiagLang_not_inP,
      delayedDiagLang_rec_uniformly_hard, delayedDiagLang_not_p_uniformly_hard⟩⟩

/-- **Sharpness Contrast 3 (`df98_p_uniformly_hard_not_implies_bi_immune`):**
Even infinitely-many-lengths `P`-uniform hardness in `E ⊆ EXP` does not imply `P`-bi-immunity. -/
theorem df98_p_uniformly_hard_not_implies_bi_immune :
    ∃ L : Lang, InE L ∧ InEXP L ∧ IsPInfUniformlyHard L ∧ IsPUniformlyHard L ∧ ¬ IsPBiImmune L :=
  ⟨uHard, uHard_inE, uHard_inEXP, df98_uniform_hard_infinitely_many_lengths,
    isPInfUniformlyHard_implies_p df98_uniform_hard_infinitely_many_lengths, uHard_not_p_bi_immune⟩

/-- `PolyFn` shifting a `(desc, mW)` pair to `(desc, mW ++ tallyWord N₀)` so the length floor is
guaranteed to be at least `max m N₀`. -/
private theorem shiftLengthFloor_polyFn (N₀ : Nat) :
    PolyFn (fun u => pairWord (fstWord u) (sndWord u ++ tallyWord N₀)) := by
  let prog : WordProg :=
    .binary .pairW (.unary .fstW (.var 0))
      (.binary .appendW (.unary .sndW (.var 0)) (.const (tallyWord N₀)))
  refine ⟨prog, (PolyBound.linear 8).add (PolyBound.const (4 * N₀ + 32)), rfl, fun u => ?_⟩
  have hEt := evalTo_binary (op := .pairW)
    (evalTo_unary (op := .fstW) (evalTo_var emptyOracle [u] 0))
    (evalTo_binary (op := .appendW)
      (evalTo_unary (op := .sndW) (evalTo_var emptyOracle [u] 0))
      (evalTo_const emptyOracle [u] (tallyWord N₀)))
  have hf := fstWord_length_le u
  have hs := sndWord_length_le u
  exact evalTo_bound_elim (evalTo_congr_qs (qs' := []) hEt (by simp)) (by
    have ha := PolyBound.add_le (PolyBound.linear 8) (PolyBound.const (4 * N₀ + 32)) u.length
    have hlin : 8 * (u.length + 1) ≤ (PolyBound.linear 8).eval u.length := by
      simp [PolyBound.linear, PolyBound.eval]
    have hc := PolyBound.le_const (4 * N₀ + 32) u.length
    simp only [unaryOpCost, binOpCost, evalUnaryOp, evalBinOp, List.getD_cons_zero,
      List.length_append, tallyWord_length]
    omega)

/-- **Sharpness Contrast 4 (`df98_finite_diff_preserves_rec_uniform_hard`):**
Modifying finitely many strings (`∀ x, N₀ ≤ x.length → A x = B x`) preserves infinitely-many-lengths
recursive uniform hardness (and therefore recursive uniform hardness), as well as `P`-time
infinitely-many-lengths uniform hardness. -/
theorem df98_finite_diff_preserves_rec_uniform_hard {A B : Lang} (N₀ : Nat)
    (hAgree : ∀ x : Word, N₀ ≤ x.length → A x = B x) :
    (IsRecInfUniformlyHard A → IsRecInfUniformlyHard B ∧ IsRecUniformlyHard B) ∧
    (IsPInfUniformlyHard A → IsPInfUniformlyHard B ∧ IsPUniformlyHard B) := by
  have hsh := shiftLengthFloor_polyFn N₀
  constructor
  · rintro ⟨g, hgRec, hdef⟩
    let g' : Word → Word := fun u => g (pairWord (fstWord u) (sndWord u ++ tallyWord N₀))
    have hg'Rec : RecFn g' := recFn_comp_polyFn hgRec hsh
    have hinf : IsRecInfUniformlyHard B := by
      refine ⟨g', hg'Rec, fun i m => ?_⟩
      have hstep := hdef i (m + N₀)
      have harg : pairWord (fstWord (pairWord (ofDyadicIdx i) (tallyWord m)))
          (sndWord (pairWord (ofDyadicIdx i) (tallyWord m)) ++ tallyWord N₀) =
          pairWord (ofDyadicIdx i) (tallyWord (m + N₀)) := by
        simp [tallyWord_append]
      have hx : g' (pairWord (ofDyadicIdx i) (tallyWord m)) =
          g (pairWord (ofDyadicIdx i) (tallyWord (m + N₀))) := by
        dsimp only [g']; rw [harg]
      rw [hx]
      refine ⟨by omega, ?_⟩
      rw [← hAgree _ (by omega)]
      exact hstep.2
    exact ⟨hinf, isRecInfUniformlyHard_implies_rec hinf⟩
  · rintro ⟨g, hgP, hdef⟩
    let g' : Word → Word := fun u => g (pairWord (fstWord u) (sndWord u ++ tallyWord N₀))
    have hg'P : PolyFn g' := polyFn_comp hgP hsh
    have hinf : IsPInfUniformlyHard B := by
      refine ⟨g', hg'P, fun i m => ?_⟩
      have hstep := hdef i (m + N₀)
      have harg : pairWord (fstWord (pairWord (ofDyadicIdx i) (tallyWord m)))
          (sndWord (pairWord (ofDyadicIdx i) (tallyWord m)) ++ tallyWord N₀) =
          pairWord (ofDyadicIdx i) (tallyWord (m + N₀)) := by
        simp [tallyWord_append]
      have hx : g' (pairWord (ofDyadicIdx i) (tallyWord m)) =
          g (pairWord (ofDyadicIdx i) (tallyWord (m + N₀))) := by
        dsimp only [g']; rw [harg]
      rw [hx]
      refine ⟨by omega, ?_⟩
      rw [← hAgree _ (by omega)]
      exact hstep.2
    exact ⟨hinf, isPInfUniformlyHard_implies_p hinf⟩

/-! ## Section 3: Four Executable Kernel `decide` Witnesses -/

/-- Concrete 1-variable satisfiable CNF formula `φ = x₀`. -/
def witnessPhiSat : CNFFormula := ⟨1, [[true, false]]⟩

/-- Concrete 1-variable unsatisfiable CNF formula `φ = x₀ ∧ ¬x₀`. -/
def witnessPhiUnsat : CNFFormula := ⟨1, [[true, false], [false, true]]⟩

/-- **Executable Witness 1 (`cnf_local_check_catches_broken_heuristics_decide`):**
Kernel-checked `decide` verification that `cnfLocalCheck` catches both `M_const_false` on
`φ = x₀` (via its `x₀ := true` restriction `⟨0, []⟩`) and `M_const_true` on `φ = x₀ ∧ ¬x₀`
(via both restrictions `⟨0, [[]]⟩`), as well as a broken 1-variable heuristic directly at the root. -/
theorem cnf_local_check_catches_broken_heuristics_decide :
    satCNF witnessPhiSat = true ∧
    satCNF witnessPhiUnsat = false ∧
    cnfLocalCheck (fun _ => false) (restrictCNF true witnessPhiSat) = false ∧
    cnfLocalCheck (fun _ => true) (restrictCNF false witnessPhiUnsat) = false ∧
    cnfLocalCheck (fun w => decide (w = encodeCNF witnessPhiUnsat)) witnessPhiUnsat = false ∧
    cnfLocalCheck satCNFLang witnessPhiSat = true ∧
    cnfLocalCheck satCNFLang witnessPhiUnsat = true := by
  decide

/-- Three concrete decision rules on `Fin 8`: constant-false, constant-true, and parity. -/
def ruleFin8 : Fin 3 → Fin 8 → Bool
  | ⟨0, _⟩, _ => false
  | ⟨1, _⟩, _ => true
  | ⟨2, _⟩, x => x.val % 2 == 1

/-- Concrete diagonal language on `Fin 8` defeating all three `ruleFin8` deciders at positions
`0, 1, 2`. -/
def uHardFin8 (x : Fin 8) : Bool :=
  if h : x.val < 3 then !ruleFin8 ⟨x.val, h⟩ x else false

/-- Concrete witness finder mapping each rule index `i : Fin 3` to its diagonal input in `Fin 8`. -/
def witnessFinderFin8 (i : Fin 3) : Fin 8 := ⟨i.val, by omega⟩

/-- **Executable Witness 2 (`witnessFinder_defeats_three_rules_fin8_decide`):**
Kernel-checked `decide` verification that `witnessFinderFin8` defeats all three concrete decision
rules (constant-false, constant-true, and parity) on `Fin 8`. -/
theorem witnessFinder_defeats_three_rules_fin8_decide :
    ∀ i : Fin 3, ruleFin8 i (witnessFinderFin8 i) ≠ uHardFin8 (witnessFinderFin8 i) := by
  decide

/-- Concrete frozen table decider on `Fin 8` agreeing with prefix `[true, false, true]` on `< 3`
and returning `false` on `≥ 3`. -/
def tableFin8 (x : Fin 8) : Bool :=
  match x.val with
  | 0 => true
  | 1 => false
  | 2 => true
  | _ => false

/-- Concrete 1-step candidate witness finder proposing index `5 : Fin 8` against `tableFin8`. -/
def candFinderFin8 : Fin 8 := ⟨5, by omega⟩

/-- Concrete delayed-stage language on `Fin 8`: matches `tableFin8` on `< 3`, outputs `false`
through `5` (killing `candFinderFin8`), and flips bit `6` afterwards. -/
def delayedFin8 (x : Fin 8) : Bool :=
  if x.val < 3 then tableFin8 x
  else if x.val ≤ candFinderFin8.val then false
  else true

/-- **Executable Witness 3 (`delayed_stage_kills_one_step_finder_fin8_decide`):**
Kernel-checked `decide` verification of a delayed stage on `Fin 8`: `delayedFin8` disagrees with
`tableFin8` overall (at `6`), yet forces `tableFin8` to agree with `delayedFin8` at the candidate
witness finder's proposed counterexample `candFinderFin8 = 5`. -/
theorem delayed_stage_kills_one_step_finder_fin8_decide :
    tableFin8 candFinderFin8 = delayedFin8 candFinderFin8 ∧
    tableFin8 ⟨6, by omega⟩ ≠ delayedFin8 ⟨6, by omega⟩ := by
  decide

/-- Base language on `Fin 8` (parity) and a finite patch modifying inputs `< 4`. -/
def baseLangFin8 (x : Fin 8) : Bool := x.val % 2 == 1

/-- Finite-patch modification of `baseLangFin8` disagreeing on `< 4` and agreeing on `≥ 4`. -/
def patchedLangFin8 (x : Fin 8) : Bool :=
  if x.val < 4 then !baseLangFin8 x else baseLangFin8 x

/-- Shifted threshold finder mapping any floor `m < 4` to `max m 4`, producing an odd witness
`≥ max m 4` in `Fin 8`. -/
def shiftedWitnessFin8 (m : Fin 5) : Fin 8 :=
  let lo := max m.val 4
  if lo % 2 = 1 then ⟨lo, by omega⟩ else ⟨lo + 1, by omega⟩

/-- **Executable Witness 4 (`finite_patch_invariance_past_threshold_decide`):**
Kernel-checked `decide` verification that shifting the witness threshold past the finite patch
boundary `m = 4` preserves counterexample validity against the constant-false decider for both
`baseLangFin8` and `patchedLangFin8`. -/
theorem finite_patch_invariance_past_threshold_decide :
    (∀ x : Fin 8, 4 ≤ x.val → baseLangFin8 x = patchedLangFin8 x) ∧
    (∀ m : Fin 5,
      m.val ≤ (shiftedWitnessFin8 m).val ∧
      false ≠ baseLangFin8 (shiftedWitnessFin8 m) ∧
      false ≠ patchedLangFin8 (shiftedWitnessFin8 m)) := by
  decide

end PNP.DF98SharpnessAndWitnessTheorem

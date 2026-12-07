/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PPSTBlockComputationDAGCore

/-!
# Alternating Multi-Tape Time Classes, Padding Collapse, and PPST `Σ_4` Time Speedup

This module constructs the deterministic, nondeterministic, and alternating multi-tape Turing-machine
time-complexity framework required for the Paul–Pippenger–Szemerédi–Trotter (`1983`) separation
`DTIME(n) ⊊ NTIME(n)`:

1. **Self-Delimiting Linear Pairing (`encodePair`, `decodePair`, `padWord`):**
   - Bit-doubling encoding `encodePair x y = dbl x ++ [false, true] ++ y` with exact inverse
     `decodePair` and linear length `2 * |x| + 2 + |y|`.
2. **Concrete Multi-Tape TM Combinators (`remapTapesTM`, `seqBranchTM`, `compDeciderTM`,
   `encodePairTM`, `decodePairTM`, `checkLenRatioTM`, `checkBlankTM`):**
   - Verified tape-remapping, branching sequential composition, pair encoding/decoding, and
     length-ratio comparison gadgets operating directly on `DetMultiTapeTM k` with explicit
     linear step bounds.
3. **Complexity Classes (`InDTIME`, `InNTIME`, `InCoNTIME`, `InSigmaTime`, `InPiTime`):**
   - Multi-tape alternating time classes defined via `AltEval` over explicit linear-bounded witness
     tapes (`initCfgMulti`), with unconditional complementation, duality, monotonicity, and
     bounded-witness clamping (`altEval_clampPred`).
4. **Iterated Logarithm (`logStar`), `TimeConstructible`, Padding & Alternation Collapse:**
   - Unconditional proof that `logStar` is monotone and unbounded (`logStar_unbounded`).
   - Concrete `TimeConstructible` interface (with explicit witness `timeConstructible_zero`).
   - Unconditional collapse theorems:
     - `dtime_eq_ntime_collapses_sigma_k_linear`: `NTIME(n) ⊆ DTIME(n)` collapses every
       `Σ_m-TIME(n)` into `DTIME(n)`.
     - `dtime_eq_ntime_collapses_sigma_k`: `NTIME(n) ⊆ DTIME(n)` collapses every `Σ_m-TIME(t)`
       into `DTIME(t)` for any time-constructible `t ≥ id`.
     - `padding_dtime_eq_ntime_lifts`: corollary for `m = 1` (`NTIME(t) ⊆ DTIME(t)`).
5. **PPST `Σ_4` Block-Segregation Speedup (`HasPPSTSigma4Machine`, `ppst_sigma4_time_speedup`):**
   - Connects `HasPushdownSegregator` and `segregator_sigma4_sound_complete` from
     `PPSTBlockComputationDAGCore` to `InSigmaTime 4`, yielding both general speedup and linear-time
     speedup when `t(n) = O(n * rate(t(n)))`.

## References

- Wolfgang J. Paul, Nicholas Pippenger, Endre Szemerédi, and William T. Trotter (1983), *On determinism
  versus non-determinism and related problems*, FOCS 1983, pp. 429–438 (`doi:10.1109/sfcs.1983.39`).
- Ronald V. Book, Sheila A. Greibach, and Ben Wegbreit (1970), *Time- and tape-bounded Turing
  acceptors and AFLs*, J. Comput. Syst. Sci. 4(6), 606–621.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP

namespace PPSTSigma4TimeSpeedupCore

open PNP.PPSTBlockComputationDAGCore

/-! ## Section 1: Self-Delimiting Linear Pairing & Padding Words -/

/-- Bit-doubling encoder `dbl x` mapping each bit `b` to `[b, b]`. -/
def dbl : Word → Word
  | [] => []
  | b :: rest => b :: b :: dbl rest

/-- `dbl x` has exact length `2 * x.length`. -/
theorem dbl_length (x : Word) : (dbl x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons _ _ ih => simp only [dbl, List.length_cons, ih]; omega

/-- Self-delimiting linear pairing `encodePair x y = dbl x ++ [false, true] ++ y`. -/
def encodePair (x y : Word) : Word := dbl x ++ [false, true] ++ y

/-- Exact length of `encodePair x y`. -/
theorem encodePair_length (x y : Word) : (encodePair x y).length = 2 * x.length + 2 + y.length := by
  unfold encodePair; simp only [List.length_append, dbl_length, List.length_cons, List.length_nil]

/-- Auxiliary tail-recursive decoder for `encodePair`. -/
def decodePairAux : Word → Word → Option (Word × Word)
  | acc, false :: false :: rest => decodePairAux (false :: acc) rest
  | acc, true :: true :: rest => decodePairAux (true :: acc) rest
  | acc, false :: true :: rest => some (acc.reverse, rest)
  | _, _ => none

/-- Exact decoder for `encodePair`. -/
def decodePair (z : Word) : Option (Word × Word) := decodePairAux [] z

/-- `decodePairAux` recovers `acc.reverse ++ x` and `y` from `dbl x ++ [false, true] ++ y`. -/
theorem decodePairAux_dbl (acc x y : Word) :
    decodePairAux acc (dbl x ++ [false, true] ++ y) = some (acc.reverse ++ x, y) := by
  induction x generalizing acc with
  | nil => simp [dbl, decodePairAux]
  | cons b rest ih =>
      cases b <;> (
        change decodePairAux acc (_ :: _ :: (dbl rest ++ [false, true] ++ y)) = _
        simp only [decodePairAux]; rw [ih]; simp [List.reverse_cons, List.append_assoc])

/-- Left-inverse property of `decodePair` on `encodePair`. -/
theorem decodePair_encodePair (x y : Word) : decodePair (encodePair x y) = some (x, y) := by
  unfold decodePair encodePair; rw [decodePairAux_dbl]; simp

/-- `encodePair` is injective in both arguments. -/
theorem encodePair_injective {x₁ y₁ x₂ y₂ : Word}
    (h : encodePair x₁ y₁ = encodePair x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hd := congrArg decodePair h
  rw [decodePair_encodePair, decodePair_encodePair] at hd
  injection hd with hp; exact Prod.mk.inj hp

/-- If `decodePairAux acc z = some (x, y)`, then `z` decomposes into a doubled suffix plus
`[false, true] ++ y`. -/
theorem decodePairAux_sound (acc z x y : Word)
    (h : decodePairAux acc z = some (x, y)) :
    ∃ x', x = acc.reverse ++ x' ∧ z = dbl x' ++ [false, true] ++ y := by
  suffices hall : ∀ n (z acc : Word), z.length = n → decodePairAux acc z = some (x, y) →
      ∃ x', x = acc.reverse ++ x' ∧ z = dbl x' ++ [false, true] ++ y from hall z.length z acc rfl h
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro z acc hlen hz; match z with
      | false :: false :: rest =>
          simp only [decodePairAux] at hz
          obtain ⟨x', hx', hz'⟩ := ih rest.length (by simp at hlen; omega) rest (false :: acc) rfl hz
          exact ⟨false :: x', by rw [hx']; simp [List.reverse_cons, List.append_assoc],
            by simp only [dbl, List.cons_append]; rw [hz']⟩
      | true :: true :: rest =>
          simp only [decodePairAux] at hz
          obtain ⟨x', hx', hz'⟩ := ih rest.length (by simp at hlen; omega) rest (true :: acc) rfl hz
          exact ⟨true :: x', by rw [hx']; simp [List.reverse_cons, List.append_assoc],
            by simp only [dbl, List.cons_append]; rw [hz']⟩
      | false :: true :: rest =>
          simp only [decodePairAux, Option.some.injEq, Prod.mk.injEq] at hz
          rcases hz with ⟨rfl, rfl⟩; exact ⟨[], by simp, by simp [dbl]⟩
      | [] | [_] | true :: false :: _ => simp [decodePairAux] at hz

/-- `decodePair z = some (x, y)` if and only if `z = encodePair x y`. -/
theorem decodePair_eq_some_iff (z x y : Word) :
    decodePair z = some (x, y) ↔ z = encodePair x y := by
  constructor
  · intro h; obtain ⟨x', hx', hz'⟩ := decodePairAux_sound [] z x y h
    simp only [List.reverse_nil, List.nil_append] at hx'; subst hx'; exact hz'
  · rintro rfl; exact decodePair_encodePair x y

/-- Padded word `padWord x m = encodePair x (List.replicate m false)`. -/
def padWord (x : Word) (m : Nat) : Word := encodePair x (List.replicate m false)

/-- Exact length of `padWord x m`. -/
theorem padWord_length (x : Word) (m : Nat) : (padWord x m).length = 2 * x.length + 2 + m := by
  unfold padWord; rw [encodePair_length, List.length_replicate]

/-- `decodePair` recovers `(x, List.replicate m false)` from `padWord x m`. -/
theorem decodePair_padWord (x : Word) (m : Nat) :
    decodePair (padWord x m) = some (x, List.replicate m false) :=
  decodePair_encodePair x (List.replicate m false)

/-! ## Section 2: `initInputCell` Helpers & Multi-Tape TM Combinators -/

/-- `initInputCell x` is blank on negative coordinates. -/
theorem initInputCell_neg (x : Word) {i : Int} (hi : i < 0) :
    initInputCell x i = Sym.blank := by
  unfold initInputCell
  have hnot : ¬ (0 ≤ i) := by omega
  simp [hnot]

/-- `initInputCell x` equals `Sym.ofBool x[n]` on in-bounds non-negative indices. -/
theorem initInputCell_of_lt (x : Word) {n : Nat} (hn : n < x.length) :
    initInputCell x (n : Int) = Sym.ofBool x[n] := by
  unfold initInputCell
  simp [hn]

/-- `initInputCell x` is blank at or past `x.length`. -/
theorem initInputCell_of_ge (x : Word) {n : Nat} (hn : x.length ≤ n) :
    initInputCell x (n : Int) = Sym.blank := by
  unfold initInputCell
  simp [List.getElem?_eq_none hn]

/-- `initInputCell x` never contains the sentinel symbol `Sym.mark`. -/
theorem initInputCell_ne_mark (x : Word) (i : Int) :
    initInputCell x i ≠ Sym.mark := by
  unfold initInputCell
  split_ifs with h0
  · cases h : x[i.toNat]? with
    | none => decide
    | some b => cases b <;> decide
  · decide

/-- `Sym.ofBool b` is never `Sym.blank`. -/
theorem sym_ofBool_ne_blank (b : Bool) : Sym.ofBool b ≠ Sym.blank := by
  cases b <;> decide

/-- Overwriting cell `p` with its existing symbol `f p` leaves the tape function unchanged. -/
theorem tape_update_self (f : Int → Sym) (p : Int) :
    (fun pos => if pos = p then f p else f pos) = f := by
  funext pos; split_ifs with hp
  · rw [hp]
  · rfl

/-- Initial configuration with input `x` on tape `0`, witnesses `ws` on tapes `1 .. ws.length`,
and blanks on all remaining tapes. -/
def initCfgMulti {k : Nat} (M : DetMultiTapeTM k) (x : Word) (ws : List Word) :
    TMConfig k M.numStates where
  state := M.init
  heads := fun _ => 0
  tapes j i :=
    if j.val = 0 then initInputCell x i
    else match ws[j.val - 1]? with
      | some w => initInputCell w i
      | none => Sym.blank

/-- Running `M` for `t` steps from `initCfgMulti M x ws`. -/
def runMulti {k : Nat} (M : DetMultiTapeTM k) (x : Word) (ws : List Word) (t : Nat) :
    TMConfig k M.numStates :=
  (M.step)^[t] (initCfgMulti M x ws)

/-- With an empty witness list, `initCfgMulti` coincides identically with `initCfg`. -/
theorem initCfgMulti_nil {k : Nat} (M : DetMultiTapeTM k) (x : Word) :
    initCfgMulti M x [] = M.initCfg x := rfl

/-- Evaluating a single step of `M` from a non-halted configuration. -/
theorem step_of_haltOut_none {k : Nat} (M : DetMultiTapeTM k) (c : TMConfig k M.numStates)
    (h : M.haltOut c.state = none) :
    M.step c =
      let act := M.trans c.state (fun j => c.tapes j (c.heads j))
      { state := act.1
        heads := fun j => c.heads j + (act.2 j).2.delta
        tapes := fun j pos => if pos = c.heads j then (act.2 j).1 else c.tapes j pos } := by
  unfold DetMultiTapeTM.step; simp [h]

/-- A halted configuration is a fixed point of `M.step`. -/
theorem step_of_haltOut_some {k : Nat} (M : DetMultiTapeTM k) (c : TMConfig k M.numStates)
    {b : Bool} (h : M.haltOut c.state = some b) : M.step c = c := by
  unfold DetMultiTapeTM.step; simp [h]

/-- With an empty witness list, `runMulti` coincides identically with `run`. -/
theorem runMulti_nil {k : Nat} (M : DetMultiTapeTM k) (x : Word) (t : Nat) :
    runMulti M x [] t = M.run x t := by
  unfold runMulti DetMultiTapeTM.run
  rw [initCfgMulti_nil]

/-- `invertTM M` matches `M` on `runMulti` for every `x`, `ws`, and `t`. -/
theorem invertTM_runMulti_eq {k : Nat} (M : DetMultiTapeTM k) (x : Word) (ws : List Word)
    (t : Nat) :
    runMulti (invertTM M) x ws t = runMulti M x ws t := by
  unfold runMulti
  have hinit : initCfgMulti (invertTM M) x ws = initCfgMulti M x ws := rfl
  induction t with
  | zero => exact hinit
  | succ t ih =>
      simp only [Function.iterate_succ_apply']
      rw [ih, invertTM_step_eq]

/-- Monotonicity of `runMulti` once `M` halts. -/
theorem runMulti_mono {k : Nat} (M : DetMultiTapeTM k) (x : Word) (ws : List Word)
    {t₁ t₂ : Nat} (hle : t₁ ≤ t₂) {b : Bool}
    (h : M.observe (runMulti M x ws t₁) = some b) :
    runMulti M x ws t₂ = runMulti M x ws t₁ := by
  have hadd : t₂ = (t₂ - t₁) + t₁ := by omega
  unfold runMulti
  rw [hadd, Function.iterate_add_apply]
  exact M.iterate_step_of_halted h (t₂ - t₁)

/-- Computable left inverse of an injection `f : Fin k₁ → Fin k₂`. -/
def invOpt {k₁ k₂ : Nat} (f : Fin k₁ → Fin k₂) (j : Fin k₂) : Option (Fin k₁) :=
  (List.finRange k₁).find? (fun i => decide (f i = j))

/-- On the image `f i` of an injection `f`, `invOpt f (f i) = some i`. -/
theorem invOpt_apply {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂} (hf : Function.Injective f)
    (i : Fin k₁) : invOpt f (f i) = some i := by
  unfold invOpt
  have hmem : i ∈ List.finRange k₁ := List.mem_finRange i
  cases h : (List.finRange k₁).find? (fun i' => decide (f i' = f i)) with
  | none =>
      have hall := List.find?_eq_none.mp h i hmem
      simp at hall
  | some i' =>
      have hpred := List.find?_some h
      simp only [decide_eq_true_eq] at hpred
      rw [hf hpred]

/-- Outside the range of `f`, `invOpt f j = none`. -/
theorem invOpt_none_of_not_mem {k₁ k₂ : Nat} {f : Fin k₁ → Fin k₂} {j : Fin k₂}
    (h : ∀ i : Fin k₁, f i ≠ j) : invOpt f j = none := by
  unfold invOpt; rw [List.find?_eq_none]; intro i _; simp [h i]

/-- Remap a `k₁`-tape machine `M` onto a subset of `k₂` tapes via `f : Fin k₁ → Fin k₂`,
leaving all unmapped tapes stationary and unmodified. -/
def remapTapesTM {k₁ k₂ : Nat} (M : DetMultiTapeTM k₁) (f : Fin k₁ → Fin k₂) :
    DetMultiTapeTM k₂ where
  numStates := M.numStates
  init := M.init
  haltOut := M.haltOut
  trans s syms :=
    let act := M.trans s (fun i => syms (f i))
    (act.1, fun j =>
      match invOpt f j with
      | some i => act.2 i
      | none => (syms j, Move.stay))

/-- Exact lock-step simulation invariant for `remapTapesTM`. -/
theorem remapTapesTM_iterate {k₁ k₂ : Nat} (M : DetMultiTapeTM k₁)
    {f : Fin k₁ → Fin k₂} (hf : Function.Injective f)
    (c₁ : TMConfig k₁ M.numStates) (c₂ : TMConfig k₂ (remapTapesTM M f).numStates)
    (hst : c₂.state = c₁.state)
    (hhd : ∀ i : Fin k₁, c₂.heads (f i) = c₁.heads i)
    (htp : ∀ i : Fin k₁, c₂.tapes (f i) = c₁.tapes i) (t : Nat) :
    (((remapTapesTM M f).step)^[t] c₂).state = ((M.step)^[t] c₁).state ∧
    (∀ i : Fin k₁, (((remapTapesTM M f).step)^[t] c₂).heads (f i) = ((M.step)^[t] c₁).heads i) ∧
    (∀ i : Fin k₁, (((remapTapesTM M f).step)^[t] c₂).tapes (f i) = ((M.step)^[t] c₁).tapes i) ∧
    (∀ j : Fin k₂, (∀ i : Fin k₁, f i ≠ j) →
      (((remapTapesTM M f).step)^[t] c₂).heads j = c₂.heads j ∧
      (((remapTapesTM M f).step)^[t] c₂).tapes j = c₂.tapes j) := by
  induction t with
  | zero => exact ⟨hst, hhd, htp, fun _ _ => ⟨rfl, rfl⟩⟩
  | succ t ih =>
      obtain ⟨ihSt, ihHd, ihTp, ihOut⟩ := ih
      simp only [Function.iterate_succ_apply']
      set a₁ := (M.step)^[t] c₁
      set a₂ := ((remapTapesTM M f).step)^[t] c₂
      have hread : (fun i => a₂.tapes (f i) (a₂.heads (f i))) =
          (fun i => a₁.tapes i (a₁.heads i)) := by
        funext i; rw [ihTp i, ihHd i]
      cases hh : M.haltOut a₁.state with
      | some b =>
          have hh2 : (remapTapesTM M f).haltOut a₂.state = some b := by
            change M.haltOut a₂.state = some b; rw [ihSt]; exact hh
          rw [step_of_haltOut_some M a₁ hh, step_of_haltOut_some (remapTapesTM M f) a₂ hh2]
          exact ⟨ihSt, ihHd, ihTp, ihOut⟩
      | none =>
          have hh2 : (remapTapesTM M f).haltOut a₂.state = none := by
            change M.haltOut a₂.state = none; rw [ihSt]; exact hh
          rw [step_of_haltOut_none M a₁ hh, step_of_haltOut_none (remapTapesTM M f) a₂ hh2]
          dsimp only [remapTapesTM]
          rw [ihSt, hread]
          refine ⟨rfl, fun i => ?_, fun i => ?_, fun j hj => ?_⟩
          · rw [invOpt_apply hf i, ihHd i]
          · funext pos; rw [invOpt_apply hf i, ihHd i, ihTp i]
          · obtain ⟨hjh, hjt⟩ := ihOut j hj
            refine ⟨by rw [invOpt_none_of_not_mem hj]; simp [Move.delta, hjh], ?_⟩
            rw [invOpt_none_of_not_mem hj, tape_update_self]; exact hjt

/-- Constant-output `0`-step TM halting immediately with `some b`. -/
def constTM (k : Nat) (b : Bool) : DetMultiTapeTM k where
  numStates := 1
  init := ⟨0, Nat.zero_lt_one⟩
  haltOut _ := some b
  trans s syms := (s, fun j => (syms j, Move.stay))

/-- `constTM k b` preserves any configuration and observes `some b` at every step `t`. -/
theorem constTM_iterate {k : Nat} (b : Bool) (c : TMConfig k 1) (t : Nat) :
    ((constTM k b).step)^[t] c = c ∧ (constTM k b).observe (((constTM k b).step)^[t] c) = some b := by
  have heq : ((constTM k b).step)^[t] c = c := (constTM k b).iterate_step_of_halted rfl t
  exact ⟨heq, by rw [heq]; rfl⟩

/-- Branching sequential composition `seqBranchTM M₁ M₂ M₃`: runs `M₁`; when `M₁` halts with
`some true`, transitions in `1` step to `M₂.init` (preserving all heads and tapes); when `M₁` halts
with `some false`, transitions in `1` step to `M₃.init`. -/
def seqBranchTM {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k) : DetMultiTapeTM k where
  numStates := M₁.numStates + M₂.numStates + M₃.numStates
  init := ⟨M₁.init.val, by omega⟩
  haltOut s :=
    if h1 : s.val < M₁.numStates then none
    else if h2 : s.val < M₁.numStates + M₂.numStates then
      M₂.haltOut ⟨s.val - M₁.numStates, by omega⟩
    else
      M₃.haltOut ⟨s.val - (M₁.numStates + M₂.numStates), by omega⟩
  trans s syms :=
    if h1 : s.val < M₁.numStates then
      match M₁.haltOut ⟨s.val, h1⟩ with
      | some true => (⟨M₁.numStates + M₂.init.val, by omega⟩, fun j => (syms j, Move.stay))
      | some false => (⟨M₁.numStates + M₂.numStates + M₃.init.val, by omega⟩,
          fun j => (syms j, Move.stay))
      | none =>
          let act := M₁.trans ⟨s.val, h1⟩ syms
          (⟨act.1.val, by omega⟩, act.2)
    else if h2 : s.val < M₁.numStates + M₂.numStates then
      let act := M₂.trans ⟨s.val - M₁.numStates, by omega⟩ syms
      (⟨M₁.numStates + act.1.val, by omega⟩, act.2)
    else
      let act := M₃.trans ⟨s.val - (M₁.numStates + M₂.numStates), by omega⟩ syms
      (⟨M₁.numStates + M₂.numStates + act.1.val, by omega⟩, act.2)

/-- Lift a configuration of `M₁` into `seqBranchTM M₁ M₂ M₃`. -/
def liftCfg1 {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k) (c : TMConfig k M₁.numStates) :
    TMConfig k (seqBranchTM M₁ M₂ M₃).numStates where
  state := ⟨c.state.val, by dsimp [seqBranchTM]; omega⟩
  heads := c.heads
  tapes := c.tapes

/-- Lift a configuration of `M₂` into `seqBranchTM M₁ M₂ M₃`. -/
def liftCfg2 {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k) (c : TMConfig k M₂.numStates) :
    TMConfig k (seqBranchTM M₁ M₂ M₃).numStates where
  state := ⟨M₁.numStates + c.state.val, by dsimp [seqBranchTM]; omega⟩
  heads := c.heads
  tapes := c.tapes

/-- Lift a configuration of `M₃` into `seqBranchTM M₁ M₂ M₃`. -/
def liftCfg3 {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k) (c : TMConfig k M₃.numStates) :
    TMConfig k (seqBranchTM M₁ M₂ M₃).numStates where
  state := ⟨M₁.numStates + M₂.numStates + c.state.val, by dsimp [seqBranchTM]; omega⟩
  heads := c.heads
  tapes := c.tapes

private theorem seqBranchTM_iterate2 {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k)
    (c : TMConfig k M₂.numStates) (t : Nat) :
    ((seqBranchTM M₁ M₂ M₃).step)^[t] (liftCfg2 M₁ M₂ M₃ c) =
      liftCfg2 M₁ M₂ M₃ ((M₂.step)^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set a := (M₂.step)^[t] c
      unfold DetMultiTapeTM.step seqBranchTM liftCfg2; dsimp only
      have h1 : ¬ (M₁.numStates + a.state.val < M₁.numStates) := by omega
      have h2 : M₁.numStates + a.state.val < M₁.numStates + M₂.numStates := by omega
      have hsub : (⟨M₁.numStates + a.state.val - M₁.numStates, by omega⟩ : Fin M₂.numStates) =
          a.state := Fin.ext (by simp)
      simp only [h1, h2, ↓reduceDIte, hsub]
      by_cases hh : (M₂.haltOut a.state).isSome = true
      · simp only [hh, ↓reduceIte]; rfl
      · simp only [hh, ↓reduceIte]; rfl

private theorem seqBranchTM_iterate3 {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k)
    (c : TMConfig k M₃.numStates) (t : Nat) :
    ((seqBranchTM M₁ M₂ M₃).step)^[t] (liftCfg3 M₁ M₂ M₃ c) =
      liftCfg3 M₁ M₂ M₃ ((M₃.step)^[t] c) := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      set a := (M₃.step)^[t] c
      unfold DetMultiTapeTM.step seqBranchTM liftCfg3; dsimp only
      have h1 : ¬ (M₁.numStates + M₂.numStates + a.state.val < M₁.numStates) := by omega
      have h2 : ¬ (M₁.numStates + M₂.numStates + a.state.val < M₁.numStates + M₂.numStates) := by
        omega
      have hsub : (⟨M₁.numStates + M₂.numStates + a.state.val - (M₁.numStates + M₂.numStates),
          by omega⟩ : Fin M₃.numStates) = a.state := Fin.ext (by simp)
      simp only [h1, h2, ↓reduceDIte, hsub]
      by_cases hh : (M₃.haltOut a.state).isSome = true
      · simp only [hh, ↓reduceIte]; rfl
      · simp only [hh, ↓reduceIte]; rfl

private theorem seqBranchTM_step1_running {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k)
    (c : TMConfig k M₁.numStates) (hrun : M₁.haltOut c.state = none) :
    (seqBranchTM M₁ M₂ M₃).step (liftCfg1 M₁ M₂ M₃ c) = liftCfg1 M₁ M₂ M₃ (M₁.step c) := by
  unfold DetMultiTapeTM.step seqBranchTM liftCfg1; dsimp only
  have h1 : c.state.val < M₁.numStates := c.state.isLt
  have hfin : (⟨c.state.val, h1⟩ : Fin M₁.numStates) = c.state := Fin.ext rfl
  simp only [h1, ↓reduceDIte, hfin, hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem seqBranchTM_step1_true {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k)
    (c : TMConfig k M₁.numStates) (htr : M₁.haltOut c.state = some true) :
    (seqBranchTM M₁ M₂ M₃).step (liftCfg1 M₁ M₂ M₃ c) =
      liftCfg2 M₁ M₂ M₃ { state := M₂.init, heads := c.heads, tapes := c.tapes } := by
  unfold DetMultiTapeTM.step seqBranchTM liftCfg1 liftCfg2; dsimp only
  have h1 : c.state.val < M₁.numStates := c.state.isLt
  have hfin : (⟨c.state.val, h1⟩ : Fin M₁.numStates) = c.state := Fin.ext rfl
  simp only [h1, ↓reduceDIte, hfin, htr, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Move.delta, add_zero]
  congr 1; funext j; exact tape_update_self (c.tapes j) (c.heads j)

private theorem seqBranchTM_step1_false {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k)
    (c : TMConfig k M₁.numStates) (hfl : M₁.haltOut c.state = some false) :
    (seqBranchTM M₁ M₂ M₃).step (liftCfg1 M₁ M₂ M₃ c) =
      liftCfg3 M₁ M₂ M₃ { state := M₃.init, heads := c.heads, tapes := c.tapes } := by
  unfold DetMultiTapeTM.step seqBranchTM liftCfg1 liftCfg3; dsimp only
  have h1 : c.state.val < M₁.numStates := c.state.isLt
  have hfin : (⟨c.state.val, h1⟩ : Fin M₁.numStates) = c.state := Fin.ext rfl
  simp only [h1, ↓reduceDIte, hfin, hfl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Move.delta, add_zero]
  congr 1; funext j; exact tape_update_self (c.tapes j) (c.heads j)

/-- Full timing theorem for `seqBranchTM`. -/
theorem seqBranchTM_run_of_halts {k : Nat} (M₁ M₂ M₃ : DetMultiTapeTM k)
    (c : TMConfig k M₁.numStates) (t₁ t₂ : Nat) {b₁ b₂ : Bool}
    (h1 : M₁.observe ((M₁.step)^[t₁] c) = some b₁)
    (h2 :
      let cEnd := (M₁.step)^[t₁] c
      if b₁ then
        M₂.observe ((M₂.step)^[t₂] { state := M₂.init, heads := cEnd.heads, tapes := cEnd.tapes }) =
          some b₂
      else
        M₃.observe ((M₃.step)^[t₂] { state := M₃.init, heads := cEnd.heads, tapes := cEnd.tapes }) =
          some b₂) :
    let cEnd := (M₁.step)^[t₁] c
    let fin := ((seqBranchTM M₁ M₂ M₃).step)^[t₁ + 1 + t₂] (liftCfg1 M₁ M₂ M₃ c)
    (seqBranchTM M₁ M₂ M₃).observe fin = some b₂ ∧
    fin.heads = (if b₁ then
      ((M₂.step)^[t₂] { state := M₂.init, heads := cEnd.heads, tapes := cEnd.tapes }).heads
    else
      ((M₃.step)^[t₂] { state := M₃.init, heads := cEnd.heads, tapes := cEnd.tapes }).heads) ∧
    fin.tapes = (if b₁ then
      ((M₂.step)^[t₂] { state := M₂.init, heads := cEnd.heads, tapes := cEnd.tapes }).tapes
    else
      ((M₃.step)^[t₂] { state := M₃.init, heads := cEnd.heads, tapes := cEnd.tapes }).tapes) := by
  classical
  have hex : ∃ s ≤ t₁, M₁.observe ((M₁.step)^[s] c) = some b₁ := ⟨t₁, le_rfl, h1⟩
  let s₀ := Nat.find hex
  have hs₀_spec : s₀ ≤ t₁ ∧ M₁.observe ((M₁.step)^[s₀] c) = some b₁ := Nat.find_spec hex
  have hs₀_min : ∀ s < s₀, M₁.haltOut ((M₁.step)^[s] c).state = none := by
    intro s hs
    have hnot := Nat.find_min hex hs
    cases hst : M₁.haltOut ((M₁.step)^[s] c).state with
    | none => rfl
    | some b' =>
        have hmo := M₁.iterate_step_of_halted (cfg := (M₁.step)^[s] c) hst (t₁ - s)
        have hadd : (t₁ - s) + s = t₁ := by omega
        rw [← Function.iterate_add_apply, hadd] at hmo
        have heq : some b' = some b₁ := by
          rw [← hst]
          change M₁.observe ((M₁.step)^[s] c) = some b₁
          rw [← hmo]
          exact h1
        have hbb : b' = b₁ := Option.some.inj heq
        subst hbb; exact absurd ⟨by omega, hst⟩ hnot
  have hcEnd : (M₁.step)^[t₁] c = (M₁.step)^[s₀] c := by
    have hadd : t₁ = (t₁ - s₀) + s₀ := by omega
    rw [hadd, Function.iterate_add_apply]
    exact M₁.iterate_step_of_halted hs₀_spec.2 (t₁ - s₀)
  have hpre : ((seqBranchTM M₁ M₂ M₃).step)^[s₀] (liftCfg1 M₁ M₂ M₃ c) =
      liftCfg1 M₁ M₂ M₃ ((M₁.step)^[s₀] c) := by
    have hgo : ∀ s ≤ s₀, ((seqBranchTM M₁ M₂ M₃).step)^[s] (liftCfg1 M₁ M₂ M₃ c) =
        liftCfg1 M₁ M₂ M₃ ((M₁.step)^[s] c) := by
      intro s hs; induction s with
      | zero => rfl
      | succ s ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
          exact seqBranchTM_step1_running M₁ M₂ M₃ _ (hs₀_min s (by omega))
    exact hgo s₀ le_rfl
  dsimp only at h2 ⊢
  rw [hcEnd] at h2 ⊢
  have hrem : t₁ + 1 + t₂ = (t₁ - s₀ + t₂) + (s₀ + 1) := by omega
  rw [hrem, Function.iterate_add_apply, Function.iterate_succ_apply', hpre]
  cases b₁ with
  | true =>
      simp only [↓reduceIte] at h2 ⊢
      rw [seqBranchTM_step1_true M₁ M₂ M₃ _ hs₀_spec.2, seqBranchTM_iterate2]
      have hmo2 : (M₂.step)^[t₁ - s₀ + t₂]
          { state := M₂.init, heads := ((M₁.step)^[s₀] c).heads, tapes := ((M₁.step)^[s₀] c).tapes } =
          (M₂.step)^[t₂]
          { state := M₂.init, heads := ((M₁.step)^[s₀] c).heads, tapes := ((M₁.step)^[s₀] c).tapes } := by
        rw [Function.iterate_add_apply]; exact M₂.iterate_step_of_halted h2 (t₁ - s₀)
      rw [hmo2]
      refine ⟨?_, rfl, rfl⟩
      set c2 := (M₂.step)^[t₂]
        { state := M₂.init, heads := ((M₁.step)^[s₀] c).heads, tapes := ((M₁.step)^[s₀] c).tapes }
      unfold DetMultiTapeTM.observe seqBranchTM liftCfg2; dsimp only
      have hlt1 : ¬ (M₁.numStates + c2.state.val < M₁.numStates) := by omega
      have hlt2 : M₁.numStates + c2.state.val < M₁.numStates + M₂.numStates := by omega
      simp only [hlt1, hlt2, ↓reduceDIte]
      have hfin : (⟨M₁.numStates + c2.state.val - M₁.numStates, by omega⟩ : Fin M₂.numStates) =
          c2.state := Fin.ext (by simp)
      rw [hfin]; exact h2
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
      rw [seqBranchTM_step1_false M₁ M₂ M₃ _ hs₀_spec.2, seqBranchTM_iterate3]
      have hmo3 : (M₃.step)^[t₁ - s₀ + t₂]
          { state := M₃.init, heads := ((M₁.step)^[s₀] c).heads, tapes := ((M₁.step)^[s₀] c).tapes } =
          (M₃.step)^[t₂]
          { state := M₃.init, heads := ((M₁.step)^[s₀] c).heads, tapes := ((M₁.step)^[s₀] c).tapes } := by
        rw [Function.iterate_add_apply]; exact M₃.iterate_step_of_halted h2 (t₁ - s₀)
      rw [hmo3]
      refine ⟨?_, rfl, rfl⟩
      set c3 := (M₃.step)^[t₂]
        { state := M₃.init, heads := ((M₁.step)^[s₀] c).heads, tapes := ((M₁.step)^[s₀] c).tapes }
      unfold DetMultiTapeTM.observe seqBranchTM liftCfg3; dsimp only
      have hlt1 : ¬ (M₁.numStates + M₂.numStates + c3.state.val < M₁.numStates) := by omega
      have hlt2 : ¬ (M₁.numStates + M₂.numStates + c3.state.val < M₁.numStates + M₂.numStates) := by
        omega
      simp only [hlt1, hlt2, ↓reduceDIte]
      have hfin : (⟨M₁.numStates + M₂.numStates + c3.state.val - (M₁.numStates + M₂.numStates),
          by omega⟩ : Fin M₃.numStates) = c3.state := Fin.ext (by simp)
      rw [hfin]; exact h2

/-- Sequential composition `seqTM M₁ M₂`: runs `M₁`; if `M₁` accepts, runs `M₂`; if `M₁` rejects,
immediately halts rejecting. -/
def seqTM {k : Nat} (M₁ M₂ : DetMultiTapeTM k) : DetMultiTapeTM k :=
  seqBranchTM M₁ M₂ (constTM k false)

/-- Specification of a deterministic transducer `M : DetMultiTapeTM k` (`2 ≤ k`) computing
`f : Word → Word` onto tape `1` (with head `1` reset to `0`) within `T x.length` steps. -/
structure ComputesWordIn {k : Nat} (M : DetMultiTapeTM k) (hk : 2 ≤ k)
    (f : Word → Word) (T : Nat → Nat) : Prop where
  -- `M` halts accepting within `T x.length` steps.
  halts_true : ∀ x : Word, M.observe (M.run x (T x.length)) = some true
  -- Tape `1` head returns to `0`.
  out_head : ∀ x : Word, (M.run x (T x.length)).heads ⟨1, hk⟩ = 0
  -- Tape `1` holds `initInputCell (f x)` across all cells.
  out_tape : ∀ x : Word, ∀ pos : Int,
    (M.run x (T x.length)).tapes ⟨1, hk⟩ pos = initInputCell (f x) pos

/-- Tape injection placing `M₁`'s `k₁` tapes at indices `0 .. k₁ - 1` inside `k₁ + k₂`. -/
def leftTapeMap (k₁ k₂ : Nat) : Fin k₁ → Fin (k₁ + k₂) :=
  fun i => ⟨i.val, by omega⟩

/-- `leftTapeMap` is injective. -/
theorem leftTapeMap_injective (k₁ k₂ : Nat) : Function.Injective (leftTapeMap k₁ k₂) := by
  intro a b h; exact Fin.ext (by simpa [leftTapeMap] using congrArg Fin.val h)

/-- Tape injection placing `M₂`'s input tape `0` onto physical tape `1` (the output tape of `M₁`)
and `M₂`'s work tapes `1 .. k₂ - 1` onto fresh blank tapes `k₁ .. k₁ + k₂ - 2`. -/
def compTapeMap (k₁ k₂ : Nat) (hk₁ : 2 ≤ k₁) : Fin k₂ → Fin (k₁ + k₂) :=
  fun i => if i.val = 0 then ⟨1, by omega⟩ else ⟨k₁ + (i.val - 1), by omega⟩

/-- `compTapeMap` is injective. -/
theorem compTapeMap_injective (k₁ k₂ : Nat) (hk₁ : 2 ≤ k₁) :
    Function.Injective (compTapeMap k₁ k₂ hk₁) := by
  intro a b h
  have hv := congrArg Fin.val h; unfold compTapeMap at hv
  split_ifs at hv <;> first | exact Fin.ext (by omega) | (simp only at hv; omega)

/-- Concrete composition of a transducer `M_f : DetMultiTapeTM k₁` (`2 ≤ k₁`) with a decider
`M_L : DetMultiTapeTM k₂` (`1 ≤ k₂`) into a single `(k₁ + k₂)`-tape machine deciding `L ∘ f`. -/
def compDeciderTM {k₁ k₂ : Nat} (hk₁ : 2 ≤ k₁) (M_f : DetMultiTapeTM k₁)
    (M_L : DetMultiTapeTM k₂) : DetMultiTapeTM (k₁ + k₂) :=
  seqTM (remapTapesTM M_f (leftTapeMap k₁ k₂)) (remapTapesTM M_L (compTapeMap k₁ k₂ hk₁))

/-- Unconditional correctness and exact step bound of `compDeciderTM`. -/
theorem compDeciderTM_decides {k₁ k₂ : Nat} (hk₁ : 2 ≤ k₁)
    {M_f : DetMultiTapeTM k₁} {M_L : DetMultiTapeTM k₂}
    {f : Word → Word} {L : Word → Bool} {T_f T_L : Nat → Nat}
    (hf : ComputesWordIn M_f hk₁ f T_f) (hL : DecidesIn M_L L T_L) (x : Word) :
    (compDeciderTM hk₁ M_f M_L).observe
      ((compDeciderTM hk₁ M_f M_L).run x (T_f x.length + 1 + T_L (f x).length)) =
      some (L (f x)) := by
  let M1 := remapTapesTM M_f (leftTapeMap k₁ k₂)
  let M2 := remapTapesTM M_L (compTapeMap k₁ k₂ hk₁)
  have hrem1 := remapTapesTM_iterate M_f (leftTapeMap_injective k₁ k₂)
    (M_f.initCfg x) (M1.initCfg x) rfl (fun _ => rfl)
    (fun i => by funext pos; simp only [DetMultiTapeTM.initCfg, leftTapeMap]) (T_f x.length)
  have h1_obs : M1.observe ((M1.step)^[T_f x.length] (M1.initCfg x)) = some true := by
    unfold DetMultiTapeTM.observe
    change M_f.haltOut (((M1.step)^[T_f x.length] (M1.initCfg x)).state) = some true
    rw [hrem1.1]; exact hf.halts_true x
  set cEnd := (M1.step)^[T_f x.length] (M1.initCfg x)
  let c2Start : TMConfig (k₁ + k₂) M2.numStates :=
    { state := M2.init, heads := cEnd.heads, tapes := cEnd.tapes }
  have hrem2 := remapTapesTM_iterate M_L (compTapeMap_injective k₁ k₂ hk₁)
    (M_L.initCfg (f x)) c2Start rfl
    (fun i => by
      dsimp only [c2Start, compTapeMap, DetMultiTapeTM.initCfg]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        have heq := hrem1.2.1 ⟨1, hk₁⟩; dsimp only [leftTapeMap] at heq; rw [heq]; exact hf.out_head x
      · simp only [hi, ↓reduceIte]
        have hnot : ∀ a : Fin k₁, leftTapeMap k₁ k₂ a ≠ ⟨k₁ + (i.val - 1), by omega⟩ := by
          intro a h; have := congrArg Fin.val h; dsimp [leftTapeMap] at this; omega
        exact (hrem1.2.2.2 _ hnot).1)
    (fun i => by
      dsimp only [c2Start, compTapeMap, DetMultiTapeTM.initCfg]
      by_cases hi : i.val = 0
      · simp only [hi, ↓reduceIte]
        have heq := hrem1.2.2.1 ⟨1, hk₁⟩; dsimp only [leftTapeMap] at heq; rw [heq]
        funext pos; exact hf.out_tape x pos
      · simp only [hi, ↓reduceIte]
        have hnot : ∀ a : Fin k₁, leftTapeMap k₁ k₂ a ≠ ⟨k₁ + (i.val - 1), by omega⟩ := by
          intro a h; have := congrArg Fin.val h; dsimp [leftTapeMap] at this; omega
        rw [(hrem1.2.2.2 _ hnot).2]
        funext pos
        have hne0 : ¬ (k₁ + (i.val - 1) = 0) := by omega
        simp only [DetMultiTapeTM.initCfg, hne0, ↓reduceIte])
    (T_L (f x).length)
  have h2_obs : M2.observe ((M2.step)^[T_L (f x).length] c2Start) = some (L (f x)) := by
    unfold DetMultiTapeTM.observe
    change M_L.haltOut (((M2.step)^[T_L (f x).length] c2Start).state) = some (L (f x))
    rw [hrem2.1]; exact hL (f x)
  have hseq := seqBranchTM_run_of_halts M1 M2 (constTM (k₁ + k₂) false) (M1.initCfg x)
    (T_f x.length) (T_L (f x).length) h1_obs (by simpa only [↓reduceIte] using h2_obs)
  have hinit_eq : (compDeciderTM hk₁ M_f M_L).initCfg x =
      liftCfg1 M1 M2 (constTM (k₁ + k₂) false) (M1.initCfg x) := rfl
  unfold DetMultiTapeTM.run; rw [hinit_eq]; exact hseq.1

/-- Generic single-tape rewind loop: if state `s` moves tape `j` left while preserving all tapes
and other heads whenever tape `j` does not read `Sym.mark`, then `N` steps from `heads j = N - 1`
reach `heads j = -1` with all tapes and other heads unchanged. -/
theorem rewind_loop_generic {k : Nat} (M : DetMultiTapeTM k) (s : Fin M.numStates) (j : Fin k)
    (hstep : ∀ cfg : TMConfig k M.numStates,
      cfg.state = s → cfg.tapes j (cfg.heads j) ≠ Sym.mark →
      M.step cfg =
        { state := s
          heads := fun j' => if j' = j then cfg.heads j' - 1 else cfg.heads j'
          tapes := cfg.tapes })
    (N : Nat) (cfg : TMConfig k M.numStates)
    (hs : cfg.state = s)
    (hhd : cfg.heads j = (N : Int) - 1)
    (hnm : ∀ n : Nat, n < N → cfg.tapes j (n : Int) ≠ Sym.mark) :
    let r := (M.step)^[N] cfg
    r.state = s ∧
    r.heads j = -1 ∧
    (∀ j' : Fin k, j' ≠ j → r.heads j' = cfg.heads j') ∧
    r.tapes = cfg.tapes := by
  induction N generalizing cfg with
  | zero => exact ⟨hs, by simpa using hhd, fun _ _ => rfl, rfl⟩
  | succ N ih =>
      rw [Function.iterate_succ_apply]
      have hhd' : cfg.heads j = (N : Int) := by omega
      have hne : cfg.tapes j (cfg.heads j) ≠ Sym.mark := by
        rw [hhd']; exact hnm N (Nat.lt_succ_self N)
      rw [hstep cfg hs hne]
      have hres := ih
        { state := s
          heads := fun j' => if j' = j then cfg.heads j' - 1 else cfg.heads j'
          tapes := cfg.tapes }
        rfl (by dsimp only; simp [hhd']) (fun n hn => hnm n (by omega))
      refine ⟨hres.1, hres.2.1, fun j' hj' => ?_, hres.2.2.2⟩
      rw [hres.2.2.1 j' hj']
      simp [hj']

/-- Prefix-writing tape invariant: sentinel `Sym.mark` at `-1`, blank below `-1`, exact match
with `initInputCell w` on `0 .. k - 1`, and blank at `≥ k`. -/
def TapePrefix (w : Word) (k : Nat) (t : Int → Sym) : Prop :=
  t (-1) = Sym.mark ∧
  (∀ i : Int, i < -1 → t i = Sym.blank) ∧
  (∀ n : Nat, n < k → t (n : Int) = initInputCell w (n : Int)) ∧
  (∀ n : Nat, k ≤ n → t (n : Int) = Sym.blank)

/-- Setting cell `-1` of an all-blank tape to `Sym.mark` establishes `TapePrefix w 0`. -/
theorem tapePrefix_init (w : Word) :
    TapePrefix w 0 (fun pos => if pos = -1 then Sym.mark else Sym.blank) := by
  refine ⟨by simp, fun i hi => ?_, fun n hn => by omega, fun n _ => ?_⟩
  · have hne : i ≠ -1 := by omega
    simp [hne]
  · have hne : (n : Int) ≠ -1 := by omega
    simp [hne]

/-- Writing `initInputCell w k` at cell `k` advances `TapePrefix w k` to `TapePrefix w (k + 1)`. -/
theorem tapePrefix_write {w : Word} {k : Nat} {t : Int → Sym} (ht : TapePrefix w k t) :
    TapePrefix w (k + 1)
      (fun pos => if pos = (k : Int) then initInputCell w (k : Int) else t pos) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hne : (-1 : Int) ≠ (k : Int) := by omega
    simp [hne, ht.1]
  · intro i hi
    have hne : i ≠ (k : Int) := by omega
    simp [hne, ht.2.1 i hi]
  · intro n hn
    by_cases hnk : n = k
    · subst hnk; simp
    · have hne : (n : Int) ≠ (k : Int) := by omega
      simp [hne, ht.2.2.1 n (by omega)]
  · intro n hn
    have hne : (n : Int) ≠ (k : Int) := by omega
    simp [hne, ht.2.2.2 n (by omega)]

/-- Under `TapePrefix w k t`, no non-negative cell holds `Sym.mark`. -/
theorem tapePrefix_ne_mark {w : Word} {k : Nat} {t : Int → Sym} (ht : TapePrefix w k t)
    (n : Nat) : t (n : Int) ≠ Sym.mark := by
  by_cases hnk : n < k
  · rw [ht.2.2.1 n hnk]; exact initInputCell_ne_mark w (n : Int)
  · rw [ht.2.2.2 n (by omega)]; decide

/-- Erasing the sentinel at `-1` once `k = w.length` recovers `initInputCell w` everywhere. -/
theorem tapePrefix_finish {w : Word} {t : Int → Sym} (ht : TapePrefix w w.length t) (pos : Int) :
    (if pos = -1 then Sym.blank else t pos) = initInputCell w pos := by
  by_cases hm : pos = -1
  · subst hm; simp [initInputCell_neg]
  · simp only [hm, ↓reduceIte]
    by_cases hneg : pos < 0
    · rw [ht.2.1 pos (by omega), initInputCell_neg w hneg]
    · have hnn : 0 ≤ pos := by omega
      have hcast : ((pos.toNat : Nat) : Int) = pos := Int.toNat_of_nonneg hnn
      rw [← hcast]
      by_cases hlt : pos.toNat < w.length
      · exact ht.2.2.1 pos.toNat hlt
      · rw [ht.2.2.2 pos.toNat (by omega), initInputCell_of_ge w (by omega)]

/-- Non-destructive marked-tape invariant: cell `-1` holds `Sym.mark` and all other cells match
`initInputCell w`. -/
def TapeMarked (w : Word) (t : Int → Sym) : Prop :=
  t (-1) = Sym.mark ∧ ∀ pos : Int, pos ≠ -1 → t pos = initInputCell w pos

/-- Marking cell `-1` on `initInputCell w` establishes `TapeMarked w`. -/
theorem tapeMarked_init (w : Word) :
    TapeMarked w (fun pos => if pos = -1 then Sym.mark else initInputCell w pos) :=
  ⟨by simp, fun pos hne => by simp [hne]⟩

/-- Under `TapeMarked w t`, no non-negative cell holds `Sym.mark`. -/
theorem tapeMarked_ne_mark {w : Word} {t : Int → Sym} (ht : TapeMarked w t) (n : Nat) :
    t (n : Int) ≠ Sym.mark := by
  rw [ht.2 (n : Int) (by omega)]; exact initInputCell_ne_mark w (n : Int)

/-- Erasing cell `-1` on `TapeMarked w t` restores `initInputCell w` everywhere. -/
theorem tapeMarked_finish {w : Word} {t : Int → Sym} (ht : TapeMarked w t) (pos : Int) :
    (if pos = -1 then Sym.blank else t pos) = initInputCell w pos := by
  by_cases hm : pos = -1
  · subst hm; simp [initInputCell_neg]
  · simp [hm, ht.2 pos hm]

/-! ### Section 2B: Concrete Linear-Time Pairing, Unpairing, Copy, and Length-Ratio TM Gadgets -/

/-- Element lookup in `dbl x` at even index `2 * i`. -/
theorem dbl_getElem?_even (x : Word) {i : Nat} (hi : i < x.length) :
    GetElem?.getElem? (dbl x) (2 * i) = some x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hidx : 2 * (i + 1) = (2 * i) + 2 := by omega
          rw [hidx]; exact ih (by simp at hi; omega)

/-- Element lookup in `dbl x` at odd index `2 * i + 1`. -/
theorem dbl_getElem?_odd (x : Word) {i : Nat} (hi : i < x.length) :
    GetElem?.getElem? (dbl x) (2 * i + 1) = some x[i] := by
  induction x generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hidx : 2 * (i + 1) + 1 = (2 * i + 1) + 2 := by omega
          rw [hidx]; exact ih (by simp at hi; omega)

/-- Cell values of `encodePair x y` on the doubled even positions of `dbl x`. -/
theorem initInputCell_encodePair_even (x y : Word) {i : Nat} (hi : i < x.length) :
    initInputCell (encodePair x y) ((2 * i : Nat) : Int) = initInputCell x (i : Int) := by
  unfold initInputCell encodePair
  have h1 : (0 : Int) ≤ ((2 * i : Nat) : Int) := Int.natCast_nonneg _
  have h2 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg _
  simp only [h1, h2, ↓reduceIte, Int.toNat_natCast, List.append_assoc]
  rw [List.getElem?_append_left (by rw [dbl_length]; omega), dbl_getElem?_even x hi,
    List.getElem?_eq_getElem hi]

/-- Cell values of `encodePair x y` on the doubled odd positions of `dbl x`. -/
theorem initInputCell_encodePair_odd (x y : Word) {i : Nat} (hi : i < x.length) :
    initInputCell (encodePair x y) ((2 * i + 1 : Nat) : Int) = initInputCell x (i : Int) := by
  unfold initInputCell encodePair
  have h1 : (0 : Int) ≤ ((2 * i + 1 : Nat) : Int) := Int.natCast_nonneg _
  have h2 : (0 : Int) ≤ (i : Int) := Int.natCast_nonneg _
  simp only [h1, h2, ↓reduceIte, Int.toNat_natCast, List.append_assoc]
  rw [List.getElem?_append_left (by rw [dbl_length]; omega), dbl_getElem?_odd x hi,
    List.getElem?_eq_getElem hi]

/-- First delimiter cell of `encodePair x y` is `Sym.zero`. -/
theorem initInputCell_encodePair_delim0 (x y : Word) :
    initInputCell (encodePair x y) ((2 * x.length : Nat) : Int) = Sym.zero := by
  unfold initInputCell encodePair
  have h1 : (0 : Int) ≤ ((2 * x.length : Nat) : Int) := Int.natCast_nonneg _
  simp only [h1, ↓reduceIte, Int.toNat_natCast, List.append_assoc]
  rw [List.getElem?_append_right (by rw [dbl_length]), dbl_length, Nat.sub_self]; rfl

/-- Second delimiter cell of `encodePair x y` is `Sym.one`. -/
theorem initInputCell_encodePair_delim1 (x y : Word) :
    initInputCell (encodePair x y) ((2 * x.length + 1 : Nat) : Int) = Sym.one := by
  unfold initInputCell encodePair
  have h1 : (0 : Int) ≤ ((2 * x.length + 1 : Nat) : Int) := Int.natCast_nonneg _
  simp only [h1, ↓reduceIte, Int.toNat_natCast, List.append_assoc]
  rw [List.getElem?_append_right (by rw [dbl_length]; omega), dbl_length,
    show 2 * x.length + 1 - 2 * x.length = 1 by omega]; rfl

/-- Tail cells of `encodePair x y` match `y`. -/
theorem initInputCell_encodePair_tail (x y : Word) {j : Nat} (_hj : j < y.length) :
    initInputCell (encodePair x y) ((2 * x.length + 2 + j : Nat) : Int) =
      initInputCell y (j : Int) := by
  unfold initInputCell encodePair
  have h1 : (0 : Int) ≤ ((2 * x.length + 2 + j : Nat) : Int) := Int.natCast_nonneg _
  have h2 : (0 : Int) ≤ (j : Int) := Int.natCast_nonneg _
  simp only [h1, h2, ↓reduceIte, Int.toNat_natCast]
  rw [List.getElem?_append_right (by simp [dbl_length]),
    show 2 * x.length + 2 + j - (dbl x ++ [false, true]).length = j by simp [dbl_length]]

/-- Concrete `3`-tape machine `encodePairTM` that reads `x` on tape `0` and `y` on tape `1`,
writes `encodePair x y` onto blank tape `2` with head `2` reset to `0`, and halts accepting
in `4 * |x| + 2 * |y| + 8` steps. -/
def encodePairTM : DetMultiTapeTM 3 where
  numStates := 9
  init := ⟨0, by decide⟩
  haltOut s := if s.val = 8 then some true else none
  trans s syms :=
    match s.val with
    | 0 => (⟨1, by decide⟩, fun j =>
        if j.val = 2 then (syms j, Move.left) else (syms j, Move.stay))
    | 1 => (⟨2, by decide⟩, fun j =>
        if j.val = 2 then (Sym.mark, Move.right) else (syms j, Move.stay))
    | 2 =>
        match syms ⟨0, by decide⟩ with
        | Sym.zero => (⟨3, by decide⟩, fun j =>
            if j.val = 2 then (Sym.zero, Move.right) else (syms j, Move.stay))
        | Sym.one => (⟨4, by decide⟩, fun j =>
            if j.val = 2 then (Sym.one, Move.right) else (syms j, Move.stay))
        | _ => (⟨5, by decide⟩, fun j =>
            if j.val = 2 then (Sym.zero, Move.right) else (syms j, Move.stay))
    | 3 => (⟨2, by decide⟩, fun j =>
        if j.val = 0 then (syms j, Move.right)
        else if j.val = 2 then (Sym.zero, Move.right)
        else (syms j, Move.stay))
    | 4 => (⟨2, by decide⟩, fun j =>
        if j.val = 0 then (syms j, Move.right)
        else if j.val = 2 then (Sym.one, Move.right)
        else (syms j, Move.stay))
    | 5 => (⟨6, by decide⟩, fun j =>
        if j.val = 2 then (Sym.one, Move.right) else (syms j, Move.stay))
    | 6 =>
        match syms ⟨1, by decide⟩ with
        | Sym.zero => (⟨6, by decide⟩, fun j =>
            if j.val = 1 then (syms j, Move.right)
            else if j.val = 2 then (Sym.zero, Move.right)
            else (syms j, Move.stay))
        | Sym.one => (⟨6, by decide⟩, fun j =>
            if j.val = 1 then (syms j, Move.right)
            else if j.val = 2 then (Sym.one, Move.right)
            else (syms j, Move.stay))
        | _ => (⟨7, by decide⟩, fun j =>
            if j.val = 2 then (syms j, Move.left) else (syms j, Move.stay))
    | 7 =>
        if syms ⟨2, by decide⟩ = Sym.mark then
          (⟨8, by decide⟩, fun j =>
            if j.val = 2 then (Sym.blank, Move.right) else (syms j, Move.stay))
        else
          (⟨7, by decide⟩, fun j =>
            if j.val = 2 then (syms j, Move.left) else (syms j, Move.stay))
    | _ => (⟨8, by decide⟩, fun j => (syms j, Move.stay))

/-- Exact operational specification of `encodePairTM`. -/
theorem encodePairTM_spec (x y : Word) (c : TMConfig 3 encodePairTM.numStates)
    (hst : c.state = encodePairTM.init)
    (hhd : c.heads = fun _ => 0)
    (ht0 : c.tapes ⟨0, by decide⟩ = initInputCell x)
    (ht1 : c.tapes ⟨1, by decide⟩ = initInputCell y)
    (ht2 : c.tapes ⟨2, by decide⟩ = fun _ => Sym.blank) :
    let fin := (encodePairTM.step)^[4 * x.length + 2 * y.length + 8] c
    encodePairTM.observe fin = some true ∧
    fin.heads ⟨2, by decide⟩ = 0 ∧
    fin.tapes ⟨0, by decide⟩ = initInputCell x ∧
    fin.tapes ⟨1, by decide⟩ = initInputCell y ∧
    fin.tapes ⟨2, by decide⟩ = initInputCell (encodePair x y) := by
  have hst0 : c.state = ⟨0, by decide⟩ := hst
  have hph1 :
      let c1 := (encodePairTM.step)^[2] c
      c1.state = ⟨2, by decide⟩ ∧ c1.heads 0 = 0 ∧ c1.heads 1 = 0 ∧ c1.heads 2 = 0 ∧
      c1.tapes 0 = initInputCell x ∧ c1.tapes 1 = initInputCell y ∧
      TapePrefix (encodePair x y) 0 (c1.tapes 2) := by
    have h1 : encodePairTM.step c =
        { state := ⟨1, by decide⟩, heads := fun j => if j.val = 2 then -1 else 0, tapes := c.tapes } := by
      rw [step_of_haltOut_none encodePairTM c (by dsimp [encodePairTM]; rw [hst0]; decide)]
      dsimp only [encodePairTM]; rw [hst0, hhd]
      congr 1
      · funext j; fin_cases j <;> simp [Move.delta]
      · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, step_of_haltOut_none encodePairTM _ rfl]
    dsimp only [encodePairTM]
    refine ⟨rfl, by simp [Move.delta], by simp [Move.delta], by simp [Move.delta], ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self]; exact ht0
    · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self]; exact ht1
    · change TapePrefix (encodePair x y) 0 (fun pos : Int => if pos = -1 then Sym.mark else c.tapes 2 pos)
      have ht2' : c.tapes 2 = fun _ => Sym.blank := ht2
      rw [ht2']; exact tapePrefix_init (encodePair x y)
  have hph2 : ∀ i ≤ x.length,
      let ci := (encodePairTM.step)^[2 * i + 2] c
      ci.state = ⟨2, by decide⟩ ∧ ci.heads 0 = (i : Int) ∧ ci.heads 1 = 0 ∧
      ci.heads 2 = ((2 * i : Nat) : Int) ∧ ci.tapes 0 = initInputCell x ∧
      ci.tapes 1 = initInputCell y ∧ TapePrefix (encodePair x y) (2 * i) (ci.tapes 2) := by
    intro i hi; induction i with
    | zero => exact hph1
    | succ i ih =>
        obtain ⟨hs, h0, h1, h2, htp0, htp1, hpref⟩ := ih (by omega)
        have hlt : i < x.length := by omega
        rw [show 2 * (i + 1) + 2 = 2 + (2 * i + 2) by omega, Function.iterate_add_apply]
        set a := (encodePairTM.step)^[2 * i + 2] c
        have hsym0 : a.tapes 0 (a.heads 0) = Sym.ofBool x[i] := by rw [htp0, h0, initInputCell_of_lt x hlt]
        have hev : initInputCell (encodePair x y) ((2 * i : Nat) : Int) = Sym.ofBool x[i] := by
          rw [initInputCell_encodePair_even x y hlt, initInputCell_of_lt x hlt]
        have hod : initInputCell (encodePair x y) ((2 * i + 1 : Nat) : Int) = Sym.ofBool x[i] := by
          rw [initInputCell_encodePair_odd x y hlt, initInputCell_of_lt x hlt]
        have hnh2 : encodePairTM.haltOut a.state = none := by dsimp [encodePairTM]; rw [hs]; decide
        cases hbi : x[i] <;> (
          have hr : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.ofBool x[i] := hsym0
          rw [hbi] at hr; dsimp only [Sym.ofBool] at hr
          have ha1 : encodePairTM.step a =
              { state := if _ : x[i] = true then ⟨4, by decide⟩ else ⟨3, by decide⟩
                heads := fun j => if j.val = 2 then a.heads j + 1 else a.heads j
                tapes := fun j pos => if j.val = 2 ∧ pos = a.heads j then Sym.ofBool x[i] else a.tapes j pos } := by
            rw [step_of_haltOut_none encodePairTM a hnh2]
            dsimp only [encodePairTM]; rw [hs]; dsimp only; rw [hr]
            simp only [hbi, Bool.false_eq_true, Sym.ofBool, ↓reduceDIte]
            congr 1
            · funext j; fin_cases j <;> simp [Move.delta]
            · funext j pos; fin_cases j
              · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
                split_ifs with h <;> first | rw [h] | rfl
              · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
                split_ifs with h <;> first | rw [h] | rfl
              · simp only [show ((2 : Fin 3).val = 2) = True by decide, true_and, ↓reduceIte]
          dsimp only
          rw [Function.iterate_succ_apply, Function.iterate_one, ha1,
            step_of_haltOut_none encodePairTM _ (by simp [encodePairTM, hbi])]
          dsimp only [encodePairTM]; simp only [hbi, Bool.false_eq_true, ↓reduceDIte]
          refine ⟨by first | rfl | trivial, by simp [Move.delta, h0], by simp [Move.delta, h1],
            by simp [Move.delta, h2]; omega, ?_, ?_, ?_⟩
          · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
            rw [tape_update_self, htp0]
          · simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide,
              false_and, ↓reduceIte]
            rw [tape_update_self, htp1]
          · have hp2 := tapePrefix_write (tapePrefix_write hpref)
            have hfun : (fun pos : Int =>
                if pos = a.heads 2 + 1 then Sym.ofBool x[i]
                else if pos = a.heads 2 then Sym.ofBool x[i] else a.tapes 2 pos) =
                (fun pos : Int =>
                  if pos = ((2 * i + 1 : Nat) : Int) then
                    initInputCell (encodePair x y) ((2 * i + 1 : Nat) : Int)
                  else if pos = ((2 * i : Nat) : Int) then
                    initInputCell (encodePair x y) ((2 * i : Nat) : Int)
                  else a.tapes 2 pos) := by
              funext pos; rw [h2, hev, hod]; simp only [Nat.cast_add, Nat.cast_one]
            change TapePrefix (encodePair x y) (2 * (i + 1)) _
            simp only [show ((2 : Fin 3).val = 0) = False by decide,
              show ((2 : Fin 3).val = 2) = True by decide, true_and, ↓reduceIte, Sym.ofBool]
            simp only [hbi, Sym.ofBool] at hfun; rw [hfun]; exact hp2)
  have hph3 :
      let cd := (encodePairTM.step)^[2 * x.length + 4] c
      cd.state = ⟨6, by decide⟩ ∧ cd.heads 1 = 0 ∧ cd.heads 2 = ((2 * x.length + 2 : Nat) : Int) ∧
      cd.tapes 0 = initInputCell x ∧ cd.tapes 1 = initInputCell y ∧
      TapePrefix (encodePair x y) (2 * x.length + 2) (cd.tapes 2) := by
    obtain ⟨hs, h0, h1, h2, htp0, htp1, hpref⟩ := hph2 x.length le_rfl
    rw [show 2 * x.length + 4 = 2 + (2 * x.length + 2) by omega, Function.iterate_add_apply]
    set a := (encodePairTM.step)^[2 * x.length + 2] c
    have hread : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.blank := by
      change a.tapes 0 (a.heads 0) = _; rw [htp0, h0, initInputCell_of_ge x le_rfl]
    have ha1 : encodePairTM.step a =
        { state := ⟨5, by decide⟩
          heads := fun j => if j.val = 2 then a.heads j + 1 else a.heads j
          tapes := fun j pos => if j.val = 2 ∧ pos = a.heads j then Sym.zero else a.tapes j pos } := by
      rw [step_of_haltOut_none encodePairTM a (by dsimp [encodePairTM]; rw [hs]; decide)]
      dsimp only [encodePairTM]; rw [hs]; dsimp only; rw [hread]
      congr 1
      · funext j; fin_cases j <;> simp [Move.delta]
      · funext j pos; fin_cases j
        · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
          split_ifs with h <;> first | rw [h] | rfl
        · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
          split_ifs with h <;> first | rw [h] | rfl
        · simp only [show ((2 : Fin 3).val = 2) = True by decide, true_and, ↓reduceIte]
    rw [Function.iterate_succ_apply, Function.iterate_one, ha1, step_of_haltOut_none encodePairTM _ rfl]
    dsimp only [encodePairTM]
    refine ⟨rfl, by simp [Move.delta, h1], by simp [Move.delta, h2]; omega, ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
      rw [tape_update_self, htp0]
    · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, false_and, ↓reduceIte]
      rw [tape_update_self, htp1]
    · have hp2 := tapePrefix_write (tapePrefix_write hpref)
      have hfun : (fun pos : Int =>
          if pos = a.heads 2 + 1 then Sym.one
          else if pos = a.heads 2 then Sym.zero else a.tapes 2 pos) =
          (fun pos : Int =>
            if pos = ((2 * x.length + 1 : Nat) : Int) then
              initInputCell (encodePair x y) ((2 * x.length + 1 : Nat) : Int)
            else if pos = ((2 * x.length : Nat) : Int) then
              initInputCell (encodePair x y) ((2 * x.length : Nat) : Int)
            else a.tapes 2 pos) := by
        funext pos; rw [h2, initInputCell_encodePair_delim0 x y, initInputCell_encodePair_delim1 x y]
        simp only [Nat.cast_add, Nat.cast_one]
      change TapePrefix (encodePair x y) (2 * x.length + 2) _
      simp only [show ((2 : Fin 3).val = 2) = True by decide, true_and, ↓reduceIte]
      rw [hfun]; exact hp2
  have hph4 : ∀ j ≤ y.length,
      let cj := (encodePairTM.step)^[j + (2 * x.length + 4)] c
      cj.state = ⟨6, by decide⟩ ∧ cj.heads 1 = (j : Int) ∧
      cj.heads 2 = ((2 * x.length + 2 + j : Nat) : Int) ∧
      cj.tapes 0 = initInputCell x ∧ cj.tapes 1 = initInputCell y ∧
      TapePrefix (encodePair x y) (2 * x.length + 2 + j) (cj.tapes 2) := by
    intro j hj; induction j with
    | zero => simpa using hph3
    | succ j ih =>
        obtain ⟨hs, h1, h2, htp0, htp1, hpref⟩ := ih (by omega)
        have hlt : j < y.length := by omega
        rw [show (j + 1) + (2 * x.length + 4) = (j + (2 * x.length + 4)) + 1 by omega,
          Function.iterate_succ_apply']
        set a := (encodePairTM.step)^[j + (2 * x.length + 4)] c
        have hsym1 : a.tapes 1 (a.heads 1) = Sym.ofBool y[j] := by rw [htp1, h1, initInputCell_of_lt y hlt]
        have htail : initInputCell (encodePair x y) ((2 * x.length + 2 + j : Nat) : Int) = Sym.ofBool y[j] := by
          rw [initInputCell_encodePair_tail x y hlt, initInputCell_of_lt y hlt]
        have hnh6 : encodePairTM.haltOut a.state = none := by dsimp [encodePairTM]; rw [hs]; decide
        cases hbj : y[j] <;> (
          have hr : a.tapes ⟨1, by decide⟩ (a.heads ⟨1, by decide⟩) = Sym.ofBool y[j] := hsym1
          rw [hbj] at hr; dsimp only [Sym.ofBool] at hr
          rw [step_of_haltOut_none encodePairTM a hnh6]; dsimp only [encodePairTM]; rw [hs]; dsimp only
          rw [hr]
          refine ⟨rfl, by simp [Move.delta, h1], by simp [Move.delta, h2]; omega, ?_, ?_, ?_⟩
          · simp only [Fin.val_zero, show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]
            rw [tape_update_self, htp0]
          · simp only [Fin.val_one, ↓reduceIte]; rw [tape_update_self, htp1]
          · have hp1 := tapePrefix_write hpref
            have hfun : (fun pos : Int => if pos = a.heads 2 then Sym.ofBool y[j] else a.tapes 2 pos) =
                (fun pos : Int =>
                  if pos = ((2 * x.length + 2 + j : Nat) : Int) then
                    initInputCell (encodePair x y) ((2 * x.length + 2 + j : Nat) : Int)
                  else a.tapes 2 pos) := by funext pos; rw [h2, htail]
            change TapePrefix (encodePair x y) (2 * x.length + 2 + (j + 1)) _
            simp only [show ((2 : Fin 3).val = 1) = False by decide,
              show ((2 : Fin 3).val = 2) = True by decide, ↓reduceIte]
            simp only [hbj, Sym.ofBool] at hfun; rw [hfun]; exact hp1)
  have hph5 :
      let cr := (encodePairTM.step)^[y.length + 2 * x.length + 5] c
      cr.state = ⟨7, by decide⟩ ∧ cr.heads 2 = ((2 * x.length + 2 + y.length : Nat) : Int) - 1 ∧
      cr.tapes 0 = initInputCell x ∧ cr.tapes 1 = initInputCell y ∧
      TapePrefix (encodePair x y) (encodePair x y).length (cr.tapes 2) := by
    obtain ⟨hs, h1, h2, htp0, htp1, hpref⟩ := hph4 y.length le_rfl
    rw [show y.length + 2 * x.length + 5 = (y.length + (2 * x.length + 4)) + 1 by omega,
      Function.iterate_succ_apply']
    set a := (encodePairTM.step)^[y.length + (2 * x.length + 4)] c
    have hread : a.tapes ⟨1, by decide⟩ (a.heads ⟨1, by decide⟩) = Sym.blank := by
      change a.tapes 1 (a.heads 1) = Sym.blank; rw [htp1, h1, initInputCell_of_ge y le_rfl]
    rw [step_of_haltOut_none encodePairTM a (by dsimp [encodePairTM]; rw [hs]; decide)]
    dsimp only [encodePairTM]; rw [hs]; dsimp only; rw [hread]
    refine ⟨rfl, by simp [Move.delta, h2, sub_eq_add_neg], ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self, htp0]
    · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self, htp1]
    · simp only [show ((2 : Fin 3).val = 2) = True by decide, ↓reduceIte]
      rw [tape_update_self, encodePair_length]; exact hpref
  obtain ⟨hs5, hhd5, htp50, htp51, hpref5⟩ := hph5
  have htot : 4 * x.length + 2 * y.length + 8 =
      1 + ((2 * x.length + 2 + y.length) + (y.length + 2 * x.length + 5)) := by omega
  dsimp only; rw [htot, Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
  set cr := (encodePairTM.step)^[y.length + 2 * x.length + 5] c
  obtain ⟨hsr, hhdr, _, htpr⟩ := rewind_loop_generic encodePairTM ⟨7, by decide⟩ 2
    (fun cfg hs hnm => by
      rw [step_of_haltOut_none encodePairTM cfg (by dsimp [encodePairTM]; rw [hs]; decide)]
      dsimp only [encodePairTM]; rw [hs]; dsimp only
      have hnm' : cfg.tapes ⟨2, by decide⟩ (cfg.heads ⟨2, by decide⟩) ≠ Sym.mark := hnm
      simp only [hnm', ↓reduceIte]
      congr 1
      · funext j; fin_cases j <;> simp [Move.delta, sub_eq_add_neg]
      · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _))
    (2 * x.length + 2 + y.length) cr hs5 hhd5 (fun n _ => tapePrefix_ne_mark hpref5 n)
  set r := (encodePairTM.step)^[2 * x.length + 2 + y.length] cr
  have hmk : r.tapes ⟨2, by decide⟩ (r.heads ⟨2, by decide⟩) = Sym.mark := by
    change r.tapes 2 (r.heads 2) = Sym.mark; rw [hhdr, htpr]; exact hpref5.1
  rw [step_of_haltOut_none encodePairTM r (by dsimp [encodePairTM]; rw [hsr]; decide)]
  unfold DetMultiTapeTM.observe; dsimp only [encodePairTM]; rw [hsr]; dsimp only
  simp only [hmk, ↓reduceIte]
  refine ⟨by decide, by simp [Move.delta, hhdr], ?_, ?_, ?_⟩
  · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self, htpr]; exact htp50
  · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self, htpr]; exact htp51
  · funext pos
    change (if pos = r.heads 2 then Sym.blank else r.tapes 2 pos) = _
    rw [hhdr, htpr]; exact tapePrefix_finish hpref5 pos

/-- Concrete `3`-tape machine `decodePairTM` decoding `z` on tape `0` into `(x, y)` on tapes `1, 2`. -/
def decodePairTM : DetMultiTapeTM 3 where
  numStates := 10
  init := ⟨0, by decide⟩
  haltOut s := if s.val = 8 then some true else if s.val = 9 then some false else none
  trans s syms :=
    match s.val with
    | 0 => (⟨1, by decide⟩, fun j =>
        if j.val = 0 then (syms j, Move.stay) else (syms j, Move.left))
    | 1 => (⟨2, by decide⟩, fun j =>
        if j.val = 0 then (syms j, Move.stay) else (Sym.mark, Move.right))
    | 2 =>
        match syms ⟨0, by decide⟩ with
        | Sym.zero => (⟨3, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right) else (syms j, Move.stay))
        | Sym.one => (⟨4, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right) else (syms j, Move.stay))
        | _ => (⟨9, by decide⟩, fun j => (syms j, Move.stay))
    | 3 =>
        match syms ⟨0, by decide⟩ with
        | Sym.zero => (⟨2, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right)
            else if j.val = 1 then (Sym.zero, Move.right) else (syms j, Move.stay))
        | Sym.one => (⟨5, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right) else (syms j, Move.stay))
        | _ => (⟨9, by decide⟩, fun j => (syms j, Move.stay))
    | 4 =>
        match syms ⟨0, by decide⟩ with
        | Sym.one => (⟨2, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right)
            else if j.val = 1 then (Sym.one, Move.right) else (syms j, Move.stay))
        | _ => (⟨9, by decide⟩, fun j => (syms j, Move.stay))
    | 5 =>
        match syms ⟨0, by decide⟩ with
        | Sym.zero => (⟨5, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right)
            else if j.val = 2 then (Sym.zero, Move.right) else (syms j, Move.stay))
        | Sym.one => (⟨5, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.right)
            else if j.val = 2 then (Sym.one, Move.right) else (syms j, Move.stay))
        | _ => (⟨6, by decide⟩, fun j =>
            if j.val = 0 then (syms j, Move.stay) else (syms j, Move.left))
    | 6 =>
        if syms ⟨1, by decide⟩ = Sym.mark then
          (⟨7, by decide⟩, fun j =>
            if j.val = 1 then (Sym.blank, Move.right) else (syms j, Move.stay))
        else
          (⟨6, by decide⟩, fun j =>
            if j.val = 1 then (syms j, Move.left) else (syms j, Move.stay))
    | 7 =>
        if syms ⟨2, by decide⟩ = Sym.mark then
          (⟨8, by decide⟩, fun j =>
            if j.val = 2 then (Sym.blank, Move.right) else (syms j, Move.stay))
        else
          (⟨7, by decide⟩, fun j =>
            if j.val = 2 then (syms j, Move.left) else (syms j, Move.stay))
    | _ => (s, fun j => (syms j, Move.stay))

private theorem decodePairTM_step2_bit (cfg : TMConfig 3 decodePairTM.numStates)
    (hs : cfg.state = ⟨2, by decide⟩) (b : Bool) (hr : cfg.tapes 0 (cfg.heads 0) = Sym.ofBool b) :
    decodePairTM.step cfg =
      { state := if b then ⟨4, by decide⟩ else ⟨3, by decide⟩
        heads := fun j => if j.val = 0 then cfg.heads j + 1 else cfg.heads j
        tapes := cfg.tapes } := by
  rw [step_of_haltOut_none decodePairTM cfg (by dsimp [decodePairTM]; rw [hs]; decide)]
  dsimp only [decodePairTM]; rw [hs]; dsimp only
  have hr' : cfg.tapes ⟨0, by decide⟩ (cfg.heads ⟨0, by decide⟩) = Sym.ofBool b := hr
  rw [hr']; cases b <;> (
    dsimp only [Sym.ofBool, Bool.false_eq_true, ↓reduceIte]
    congr 1
    · funext j; fin_cases j <;> simp [Move.delta]
    · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _))

/-- Exact accepting specification of `decodePairTM` on `z = encodePair x y`. -/
theorem decodePairTM_spec_some (x y : Word) (c : TMConfig 3 decodePairTM.numStates)
    (hst : c.state = decodePairTM.init) (hhd : c.heads = fun _ => 0)
    (ht0 : c.tapes ⟨0, by decide⟩ = initInputCell (encodePair x y))
    (ht1 : c.tapes ⟨1, by decide⟩ = fun _ => Sym.blank)
    (ht2 : c.tapes ⟨2, by decide⟩ = fun _ => Sym.blank) :
    let fin := (decodePairTM.step)^[2 * (encodePair x y).length + 7] c
    decodePairTM.observe fin = some true ∧
    fin.heads ⟨1, by decide⟩ = 0 ∧ fin.heads ⟨2, by decide⟩ = 0 ∧
    fin.tapes ⟨0, by decide⟩ = initInputCell (encodePair x y) ∧
    fin.tapes ⟨1, by decide⟩ = initInputCell x ∧
    fin.tapes ⟨2, by decide⟩ = initInputCell y := by
  have hst0 : c.state = ⟨0, by decide⟩ := hst
  have hph1 :
      let c1 := (decodePairTM.step)^[2] c
      c1.state = ⟨2, by decide⟩ ∧ c1.heads 0 = 0 ∧ c1.heads 1 = 0 ∧ c1.heads 2 = 0 ∧
      c1.tapes 0 = initInputCell (encodePair x y) ∧ TapePrefix x 0 (c1.tapes 1) ∧
      TapePrefix y 0 (c1.tapes 2) := by
    have h1 : decodePairTM.step c =
        { state := ⟨1, by decide⟩, heads := fun j => if j.val = 0 then 0 else -1, tapes := c.tapes } := by
      rw [step_of_haltOut_none decodePairTM c (by dsimp [decodePairTM]; rw [hst0]; decide)]
      dsimp only [decodePairTM]; rw [hst0, hhd]
      congr 1
      · funext j; fin_cases j <;> simp [Move.delta]
      · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, step_of_haltOut_none decodePairTM _ rfl]
    dsimp only [decodePairTM]
    refine ⟨rfl, by simp [Move.delta], by simp [Move.delta], by simp [Move.delta], ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self]; exact ht0
    · change TapePrefix x 0 (fun pos : Int => if pos = -1 then Sym.mark else c.tapes 1 pos)
      have ht1' : c.tapes 1 = fun _ => Sym.blank := ht1; rw [ht1']; exact tapePrefix_init x
    · change TapePrefix y 0 (fun pos : Int => if pos = -1 then Sym.mark else c.tapes 2 pos)
      have ht2' : c.tapes 2 = fun _ => Sym.blank := ht2; rw [ht2']; exact tapePrefix_init y
  have hph2 : ∀ i ≤ x.length,
      let ci := (decodePairTM.step)^[2 * i + 2] c
      ci.state = ⟨2, by decide⟩ ∧ ci.heads 0 = ((2 * i : Nat) : Int) ∧ ci.heads 1 = (i : Int) ∧
      ci.heads 2 = 0 ∧ ci.tapes 0 = initInputCell (encodePair x y) ∧
      TapePrefix x i (ci.tapes 1) ∧ TapePrefix y 0 (ci.tapes 2) := by
    intro i hi; induction i with
    | zero => exact hph1
    | succ i ih =>
        obtain ⟨hs, h0, h1, h2, htp0, hpref1, hpref2⟩ := ih (by omega)
        have hlt : i < x.length := by omega
        rw [show 2 * (i + 1) + 2 = 2 + (2 * i + 2) by omega, Function.iterate_add_apply]
        set a := (decodePairTM.step)^[2 * i + 2] c
        have hr0 : a.tapes 0 (a.heads 0) = Sym.ofBool x[i] := by
          rw [h0, htp0, initInputCell_encodePair_even x y hlt, initInputCell_of_lt x hlt]
        have hr1 : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩ + 1) = Sym.ofBool x[i] := by
          change a.tapes 0 (a.heads 0 + 1) = _; rw [h0, htp0]
          rw [show ((2 * i : Nat) : Int) + 1 = ((2 * i + 1 : Nat) : Int) by omega,
            initInputCell_encodePair_odd x y hlt, initInputCell_of_lt x hlt]
        have ha1 := decodePairTM_step2_bit a hs x[i] hr0
        dsimp only; rw [Function.iterate_succ_apply, Function.iterate_one, ha1]
        cases hbi : x[i] <;> (
          simp only [hbi, Bool.false_eq_true, ↓reduceIte]
          rw [step_of_haltOut_none decodePairTM _ rfl]; dsimp only [decodePairTM]
          simp only [Fin.val_zero, ↓reduceIte]
          rw [hbi] at hr1; dsimp only [Sym.ofBool] at hr1; rw [hr1]
          refine ⟨rfl, by simp [Move.delta, h0]; omega, by simp [Move.delta, h1],
            by simp [Move.delta, h2], ?_, ?_, ?_⟩
          · simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self, htp0]
          · have hp1 := tapePrefix_write hpref1
            have hfun : (fun pos : Int => if pos = a.heads 1 then Sym.ofBool x[i] else a.tapes 1 pos) =
                (fun pos : Int => if pos = (i : Int) then initInputCell x (i : Int) else a.tapes 1 pos) := by
              funext pos; rw [h1, initInputCell_of_lt x hlt]
            change TapePrefix x (i + 1) _
            simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
            simp only [hbi, Sym.ofBool] at hfun; rw [hfun]; exact hp1
          · simp only [Fin.val_two, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
            rw [tape_update_self]; exact hpref2)
  have hph3 :
      let cd := (decodePairTM.step)^[2 * x.length + 4] c
      cd.state = ⟨5, by decide⟩ ∧ cd.heads 0 = ((2 * x.length + 2 : Nat) : Int) ∧
      cd.heads 1 = (x.length : Int) ∧ cd.heads 2 = 0 ∧
      cd.tapes 0 = initInputCell (encodePair x y) ∧
      TapePrefix x x.length (cd.tapes 1) ∧ TapePrefix y 0 (cd.tapes 2) := by
    obtain ⟨hs, h0, h1, h2, htp0, hpref1, hpref2⟩ := hph2 x.length le_rfl
    rw [show 2 * x.length + 4 = 2 + (2 * x.length + 2) by omega, Function.iterate_add_apply]
    set a := (decodePairTM.step)^[2 * x.length + 2] c
    have hd0 : a.tapes 0 (a.heads 0) = Sym.ofBool false := by
      rw [h0, htp0, initInputCell_encodePair_delim0 x y]; rfl
    have ha1 := decodePairTM_step2_bit a hs false hd0
    simp only [Bool.false_eq_true, ↓reduceIte] at ha1
    rw [Function.iterate_succ_apply, Function.iterate_one, ha1, step_of_haltOut_none decodePairTM _ rfl]
    have hd1 : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩ + 1) = Sym.one := by
      change a.tapes 0 (a.heads 0 + 1) = Sym.one; rw [h0, htp0]
      rw [show ((2 * x.length : Nat) : Int) + 1 = ((2 * x.length + 1 : Nat) : Int) by omega,
        initInputCell_encodePair_delim1 x y]
    dsimp only [decodePairTM]; simp only [Fin.val_zero, ↓reduceIte]; rw [hd1]
    refine ⟨rfl, by simp [Move.delta, h0]; omega, by simp [Move.delta, h1],
      by simp [Move.delta, h2], ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self, htp0]
    · simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [tape_update_self]; exact hpref1
    · simp only [Fin.val_two, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [tape_update_self]; exact hpref2
  have hph4 : ∀ j ≤ y.length,
      let cj := (decodePairTM.step)^[j + (2 * x.length + 4)] c
      cj.state = ⟨5, by decide⟩ ∧ cj.heads 0 = ((2 * x.length + 2 + j : Nat) : Int) ∧
      cj.heads 1 = (x.length : Int) ∧ cj.heads 2 = (j : Int) ∧
      cj.tapes 0 = initInputCell (encodePair x y) ∧
      TapePrefix x x.length (cj.tapes 1) ∧ TapePrefix y j (cj.tapes 2) := by
    intro j hj; induction j with
    | zero => simpa using hph3
    | succ j ih =>
        obtain ⟨hs, h0, h1, h2, htp0, hpref1, hpref2⟩ := ih (by omega)
        have hlt : j < y.length := by omega
        rw [show (j + 1) + (2 * x.length + 4) = (j + (2 * x.length + 4)) + 1 by omega,
          Function.iterate_succ_apply']
        set a := (decodePairTM.step)^[j + (2 * x.length + 4)] c
        have hsym : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.ofBool y[j] := by
          change a.tapes 0 (a.heads 0) = _; rw [h0, htp0, initInputCell_encodePair_tail x y hlt,
            initInputCell_of_lt y hlt]
        have hnh5 : decodePairTM.haltOut a.state = none := by dsimp [decodePairTM]; rw [hs]; decide
        cases hbj : y[j] <;> (
          have hr : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.ofBool y[j] := hsym
          rw [hbj] at hr; dsimp only [Sym.ofBool] at hr
          rw [step_of_haltOut_none decodePairTM a hnh5]; dsimp only [decodePairTM]; rw [hs]; dsimp only; rw [hr]
          refine ⟨rfl, by simp [Move.delta, h0]; omega, by simp [Move.delta, h1],
            by simp [Move.delta, h2], ?_, ?_, ?_⟩
          · simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self, htp0]
          · simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]
            rw [tape_update_self]; exact hpref1
          · have hp2 := tapePrefix_write hpref2
            have hfun : (fun pos : Int => if pos = a.heads 2 then Sym.ofBool y[j] else a.tapes 2 pos) =
                (fun pos : Int => if pos = (j : Int) then initInputCell y (j : Int) else a.tapes 2 pos) := by
              funext pos; rw [h2, initInputCell_of_lt y hlt]
            change TapePrefix y (j + 1) _
            simp only [show ((2 : Fin 3).val = 0) = False by decide,
              show ((2 : Fin 3).val = 2) = True by decide, ↓reduceIte]
            simp only [hbj, Sym.ofBool] at hfun; rw [hfun]; exact hp2)
  have hph5 :
      let cr := (decodePairTM.step)^[y.length + 2 * x.length + 5] c
      cr.state = ⟨6, by decide⟩ ∧ cr.heads 1 = (x.length : Int) - 1 ∧ cr.heads 2 = (y.length : Int) - 1 ∧
      cr.tapes 0 = initInputCell (encodePair x y) ∧
      TapePrefix x x.length (cr.tapes 1) ∧ TapePrefix y y.length (cr.tapes 2) := by
    obtain ⟨hs, h0, h1, h2, htp0, hpref1, hpref2⟩ := hph4 y.length le_rfl
    rw [show y.length + 2 * x.length + 5 = (y.length + (2 * x.length + 4)) + 1 by omega,
      Function.iterate_succ_apply']
    set a := (decodePairTM.step)^[y.length + (2 * x.length + 4)] c
    have hbl : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.blank := by
      change a.tapes 0 (a.heads 0) = _; rw [h0, htp0, initInputCell_of_ge (encodePair x y) (by rw [encodePair_length])]
    rw [step_of_haltOut_none decodePairTM a (by dsimp [decodePairTM]; rw [hs]; decide)]
    dsimp only [decodePairTM]; rw [hs]; dsimp only; rw [hbl]
    refine ⟨rfl, by simp [Move.delta, h1, sub_eq_add_neg], by simp [Move.delta, h2, sub_eq_add_neg],
      ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self, htp0]
    · simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [tape_update_self]; exact hpref1
    · simp only [Fin.val_two, show (2 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [tape_update_self]; exact hpref2
  let T_exact := 3 * x.length + 2 * y.length + 7
  have hleT : T_exact ≤ 2 * (encodePair x y).length + 7 := by rw [encodePair_length]; dsimp [T_exact]; omega
  have hexact :
      let fin0 := (decodePairTM.step)^[T_exact] c
      decodePairTM.observe fin0 = some true ∧ fin0.heads 1 = 0 ∧ fin0.heads 2 = 0 ∧
      fin0.tapes 0 = initInputCell (encodePair x y) ∧ fin0.tapes 1 = initInputCell x ∧
      fin0.tapes 2 = initInputCell y := by
    obtain ⟨hs5, hh51, hh52, htp50, hpref51, hpref52⟩ := hph5
    have hsp : T_exact = 1 + (y.length + (1 + (x.length + (y.length + 2 * x.length + 5)))) := by
      dsimp [T_exact]; omega
    dsimp only; rw [hsp, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    set cr := (decodePairTM.step)^[y.length + 2 * x.length + 5] c
    obtain ⟨hsr1, hhr11, hhr1_other, htpr1⟩ := rewind_loop_generic decodePairTM ⟨6, by decide⟩ 1
      (fun cfg hs hnm => by
        rw [step_of_haltOut_none decodePairTM cfg (by dsimp [decodePairTM]; rw [hs]; decide)]
        dsimp only [decodePairTM]; rw [hs]; dsimp only
        have hnm' : cfg.tapes ⟨1, by decide⟩ (cfg.heads ⟨1, by decide⟩) ≠ Sym.mark := hnm
        simp only [hnm', ↓reduceIte]
        congr 1
        · funext j; fin_cases j <;> simp [Move.delta, sub_eq_add_neg]
        · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _))
      x.length cr hs5 hh51 (fun n _ => tapePrefix_ne_mark hpref51 n)
    set r1 := (decodePairTM.step)^[x.length] cr
    have hmk1 : r1.tapes ⟨1, by decide⟩ (r1.heads ⟨1, by decide⟩) = Sym.mark := by
      change r1.tapes 1 (r1.heads 1) = _; rw [hhr11, htpr1]; exact hpref51.1
    have hs1 :
        let r1' := decodePairTM.step r1
        r1'.state = ⟨7, by decide⟩ ∧ r1'.heads 1 = 0 ∧ r1'.heads 2 = (y.length : Int) - 1 ∧
        r1'.tapes 0 = initInputCell (encodePair x y) ∧ r1'.tapes 1 = initInputCell x ∧
        TapePrefix y y.length (r1'.tapes 2) := by
      rw [step_of_haltOut_none decodePairTM r1 (by dsimp [decodePairTM]; rw [hsr1]; decide)]
      dsimp only [decodePairTM]; rw [hsr1]; dsimp only; simp only [hmk1, ↓reduceIte]
      refine ⟨trivial, by simp [Move.delta, hhr11],
        by simp [Move.delta, hhr1_other 2 (by decide), hh52], ?_, ?_, ?_⟩
      · simp only [Fin.val_zero, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [tape_update_self, htpr1, htp50]
      · funext pos; simp only [Fin.val_one, ↓reduceIte]
        change (if pos = r1.heads 1 then Sym.blank else r1.tapes 1 pos) = _
        rw [hhr11, htpr1]; exact tapePrefix_finish hpref51 pos
      · simp only [Fin.val_two, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [tape_update_self, htpr1]; exact hpref52
    obtain ⟨hs7, hh71, hh72, htp70, htp71, hpref72⟩ := hs1
    set r1' := decodePairTM.step r1
    obtain ⟨hsr2, hhr22, hhr2_other, htpr2⟩ := rewind_loop_generic decodePairTM ⟨7, by decide⟩ 2
      (fun cfg hs hnm => by
        rw [step_of_haltOut_none decodePairTM cfg (by dsimp [decodePairTM]; rw [hs]; decide)]
        dsimp only [decodePairTM]; rw [hs]; dsimp only
        have hnm' : cfg.tapes ⟨2, by decide⟩ (cfg.heads ⟨2, by decide⟩) ≠ Sym.mark := hnm
        simp only [hnm', ↓reduceIte]
        congr 1
        · funext j; fin_cases j <;> simp [Move.delta, sub_eq_add_neg]
        · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _))
      y.length r1' hs7 hh72 (fun n _ => tapePrefix_ne_mark hpref72 n)
    set r2 := (decodePairTM.step)^[y.length] r1'
    have hmk2 : r2.tapes ⟨2, by decide⟩ (r2.heads ⟨2, by decide⟩) = Sym.mark := by
      change r2.tapes 2 (r2.heads 2) = _; rw [hhr22, htpr2]; exact hpref72.1
    rw [step_of_haltOut_none decodePairTM r2 (by dsimp [decodePairTM]; rw [hsr2]; decide)]
    unfold DetMultiTapeTM.observe; dsimp only [decodePairTM]; rw [hsr2]; dsimp only; simp only [hmk2, ↓reduceIte]
    refine ⟨by decide, by simp [Move.delta, hhr2_other 1 (by decide), hh71],
      by simp [Move.delta, hhr22], ?_, ?_, ?_⟩
    · simp only [Fin.val_zero, show (0 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self, htpr2, htp70]
    · simp only [Fin.val_one, show (1 : Nat) ≠ 2 by decide, ↓reduceIte]; rw [tape_update_self, htpr2, htp71]
    · funext pos; simp only [Fin.val_two, ↓reduceIte]
      change (if pos = r2.heads 2 then Sym.blank else r2.tapes 2 pos) = _
      rw [hhr22, htpr2]; exact tapePrefix_finish hpref72 pos
  have hmo : (decodePairTM.step)^[2 * (encodePair x y).length + 7] c = (decodePairTM.step)^[T_exact] c := by
    rw [show 2 * (encodePair x y).length + 7 = (2 * (encodePair x y).length + 7 - T_exact) + T_exact by omega,
      Function.iterate_add_apply]
    exact decodePairTM.iterate_step_of_halted hexact.1 _
  dsimp only; rw [hmo]; exact hexact

/-- Exact rejecting specification of `decodePairTM` when `decodePair z = none`. -/
theorem decodePairTM_spec_none (z : Word) (hnone : decodePair z = none)
    (c : TMConfig 3 decodePairTM.numStates) (hst : c.state = decodePairTM.init)
    (hhd : c.heads = fun _ => 0) (ht0 : c.tapes ⟨0, by decide⟩ = initInputCell z) :
    decodePairTM.observe ((decodePairTM.step)^[2 * z.length + 7] c) = some false := by
  have hst0 : c.state = ⟨0, by decide⟩ := hst
  have hph1 :
      let c1 := (decodePairTM.step)^[2] c
      c1.state = ⟨2, by decide⟩ ∧ c1.heads 0 = 0 ∧ c1.tapes 0 = initInputCell z := by
    have h1 : decodePairTM.step c =
        { state := ⟨1, by decide⟩, heads := fun j => if j.val = 0 then 0 else -1, tapes := c.tapes } := by
      rw [step_of_haltOut_none decodePairTM c (by dsimp [decodePairTM]; rw [hst0]; decide)]
      dsimp only [decodePairTM]; rw [hst0, hhd]
      congr 1
      · funext j; fin_cases j <;> simp [Move.delta]
      · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)
    rw [Function.iterate_succ_apply, Function.iterate_one, h1, step_of_haltOut_none decodePairTM _ rfl]
    dsimp only [decodePairTM]
    refine ⟨rfl, by simp [Move.delta], ?_⟩
    simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self]; exact ht0
  have hloop : ∀ (n : Nat) (rest acc : Word) (k : Nat) (cfg : TMConfig 3 decodePairTM.numStates),
      rest.length = n → z.drop k = rest → k ≤ z.length → decodePairAux acc rest = none →
      cfg.state = ⟨2, by decide⟩ → cfg.heads 0 = (k : Int) → cfg.tapes 0 = initInputCell z →
      ∃ s ≤ rest.length + 2, decodePairTM.observe ((decodePairTM.step)^[s] cfg) = some false := by
    intro n; induction n using Nat.strong_induction_on with
    | h n ih =>
        intro rest acc k cfg hn hdrop hk hdec hs h0 htp0
        have hlen : k + rest.length = z.length := by
          have := congrArg List.length hdrop; simp at this; omega
        have hnh2 : decodePairTM.haltOut cfg.state = none := by dsimp [decodePairTM]; rw [hs]; decide
        match rest with
        | [] =>
            have hr : cfg.tapes ⟨0, by decide⟩ (cfg.heads ⟨0, by decide⟩) = Sym.blank := by
              change cfg.tapes 0 (cfg.heads 0) = _; rw [h0, htp0, initInputCell_of_ge z (by simp at hlen; omega)]
            refine ⟨1, by simp, ?_⟩
            rw [Function.iterate_one, step_of_haltOut_none decodePairTM cfg hnh2]
            unfold DetMultiTapeTM.observe; dsimp only [decodePairTM]; rw [hs]; dsimp only; rw [hr]; rfl
        | [b] =>
            have hkz : k < z.length := by simp at hlen; omega
            have hzk : z[k] = b := by
              have := congrArg List.head? hdrop
              rw [List.head?_drop, List.getElem?_eq_getElem hkz] at this; simpa using this
            have hr0 : cfg.tapes 0 (cfg.heads 0) = Sym.ofBool b := by
              rw [h0, htp0, initInputCell_of_lt z hkz, hzk]
            have hr1 : cfg.tapes ⟨0, by decide⟩ (cfg.heads ⟨0, by decide⟩ + 1) = Sym.blank := by
              change cfg.tapes 0 (cfg.heads 0 + 1) = _; rw [h0, htp0]
              rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega,
                initInputCell_of_ge z (by simp at hlen; omega)]
            refine ⟨2, by simp, ?_⟩
            rw [Function.iterate_succ_apply, Function.iterate_one, decodePairTM_step2_bit cfg hs b hr0]
            cases b <;> (
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [step_of_haltOut_none decodePairTM _ rfl]
              unfold DetMultiTapeTM.observe; dsimp only [decodePairTM]
              simp only [Fin.val_zero, ↓reduceIte]; rw [hr1]; rfl)
        | b₁ :: b₂ :: tail =>
            have hkz : k < z.length := by simp at hlen; omega
            have hkz1 : k + 1 < z.length := by simp at hlen; omega
            have hzk : z[k] = b₁ := by
              have := congrArg List.head? hdrop
              rw [List.head?_drop, List.getElem?_eq_getElem hkz] at this; simpa using this
            have hzk1 : z[k + 1] = b₂ := by
              have hdrop1 : z.drop (k + 1) = b₂ :: tail := by rw [← List.drop_drop, hdrop]; rfl
              have := congrArg List.head? hdrop1
              rw [List.head?_drop, List.getElem?_eq_getElem hkz1] at this; simpa using this
            have hr0 : cfg.tapes 0 (cfg.heads 0) = Sym.ofBool b₁ := by
              rw [h0, htp0, initInputCell_of_lt z hkz, hzk]
            have hr1 : cfg.tapes ⟨0, by decide⟩ (cfg.heads ⟨0, by decide⟩ + 1) = Sym.ofBool b₂ := by
              change cfg.tapes 0 (cfg.heads 0 + 1) = _; rw [h0, htp0]
              rw [show (k : Int) + 1 = ((k + 1 : Nat) : Int) by omega, initInputCell_of_lt z hkz1, hzk1]
            have h1 := decodePairTM_step2_bit cfg hs b₁ hr0
            cases b₁ <;> cases b₂
            · simp only [decodePairAux] at hdec; simp only [Bool.false_eq_true, ↓reduceIte] at h1
              dsimp only [Sym.ofBool] at hr1
              have hst2 : ((decodePairTM.step)^[2] cfg).state = ⟨2, by decide⟩ ∧
                  ((decodePairTM.step)^[2] cfg).heads 0 = ((k + 2 : Nat) : Int) ∧
                  ((decodePairTM.step)^[2] cfg).tapes 0 = initInputCell z := by
                rw [Function.iterate_succ_apply, Function.iterate_one, h1,
                  step_of_haltOut_none decodePairTM _ rfl]
                dsimp only [decodePairTM]; simp only [Fin.val_zero, ↓reduceIte]; rw [hr1]
                refine ⟨rfl, by simp [Move.delta, h0]; omega, ?_⟩
                simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self, htp0]
              obtain ⟨s, hsle, hobs⟩ := ih tail.length (by simp at hn; omega) tail (false :: acc)
                (k + 2) ((decodePairTM.step)^[2] cfg) rfl (by rw [← List.drop_drop, hdrop]; rfl)
                (by omega) hdec hst2.1 hst2.2.1 hst2.2.2
              exact ⟨s + 2, by simp; omega, by rw [Function.iterate_add_apply]; exact hobs⟩
            · simp [decodePairAux] at hdec
            · simp only [↓reduceIte] at h1; dsimp only [Sym.ofBool] at hr1
              refine ⟨2, by simp, ?_⟩
              rw [Function.iterate_succ_apply, Function.iterate_one, h1,
                step_of_haltOut_none decodePairTM _ rfl]
              unfold DetMultiTapeTM.observe; dsimp only [decodePairTM]
              simp only [Fin.val_zero, ↓reduceIte]; rw [hr1]; rfl
            · simp only [decodePairAux] at hdec; simp only [↓reduceIte] at h1
              dsimp only [Sym.ofBool] at hr1
              have hst2 : ((decodePairTM.step)^[2] cfg).state = ⟨2, by decide⟩ ∧
                  ((decodePairTM.step)^[2] cfg).heads 0 = ((k + 2 : Nat) : Int) ∧
                  ((decodePairTM.step)^[2] cfg).tapes 0 = initInputCell z := by
                rw [Function.iterate_succ_apply, Function.iterate_one, h1,
                  step_of_haltOut_none decodePairTM _ rfl]
                dsimp only [decodePairTM]; simp only [Fin.val_zero, ↓reduceIte]; rw [hr1]
                refine ⟨rfl, by simp [Move.delta, h0]; omega, ?_⟩
                simp only [Fin.val_zero, ↓reduceIte]; rw [tape_update_self, htp0]
              obtain ⟨s, hsle, hobs⟩ := ih tail.length (by simp at hn; omega) tail (true :: acc)
                (k + 2) ((decodePairTM.step)^[2] cfg) rfl (by rw [← List.drop_drop, hdrop]; rfl)
                (by omega) hdec hst2.1 hst2.2.1 hst2.2.2
              exact ⟨s + 2, by simp; omega, by rw [Function.iterate_add_apply]; exact hobs⟩
  obtain ⟨s, hsle, hobs⟩ := hloop z.length z [] 0 ((decodePairTM.step)^[2] c) rfl rfl
    (Nat.zero_le _) hnone hph1.1 hph1.2.1 hph1.2.2
  rw [show 2 * z.length + 7 = (2 * z.length + 7 - (s + 2)) + (s + 2) by omega,
    Function.iterate_add_apply, Function.iterate_add_apply, decodePairTM.iterate_step_of_halted hobs _]
  exact hobs

/-- Concrete `2`-tape machine `checkLenRatioTM c hc` (`1 ≤ c`) deciding `|y| ≤ c * (|x| + 1)`
in `≤ (2 * c + 2) * (|x| + 1) + 6` steps (independent of `|y|`), preserving both tapes and
resetting both heads to `0`. -/
def checkLenRatioTM (c : Nat) (hc : 1 ≤ c) : DetMultiTapeTM 2 where
  numStates := c + 9
  init := ⟨c, by omega⟩
  haltOut s := if s.val = c + 7 then some true else if s.val = c + 8 then some false else none
  trans s syms :=
    if hlt : s.val < c then
      if syms ⟨1, by decide⟩ = Sym.blank then
        (⟨c + 3, by omega⟩, fun j => (syms j, Move.left))
      else if hnext : s.val + 1 < c then
        (⟨s.val + 1, by omega⟩, fun j =>
          if j.val = 1 then (syms j, Move.right) else (syms j, Move.stay))
      else if syms ⟨0, by decide⟩ = Sym.blank then
        (⟨c + 2, by omega⟩, fun j =>
          if j.val = 1 then (syms j, Move.right) else (syms j, Move.stay))
      else (⟨0, by omega⟩, fun j => (syms j, Move.right))
    else
      match s.val - c with
      | 0 => (⟨c + 1, by omega⟩, fun j => (syms j, Move.left))
      | 1 => (⟨0, by omega⟩, fun _ => (Sym.mark, Move.right))
      | 2 =>
          if syms ⟨1, by decide⟩ = Sym.blank then (⟨c + 3, by omega⟩, fun j => (syms j, Move.left))
          else (⟨c + 5, by omega⟩, fun j => (syms j, Move.left))
      | 3 =>
          if syms ⟨0, by decide⟩ = Sym.mark then
            (⟨c + 4, by omega⟩, fun j => if j.val = 0 then (Sym.blank, Move.right) else (syms j, Move.stay))
          else (⟨c + 3, by omega⟩, fun j => if j.val = 0 then (syms j, Move.left) else (syms j, Move.stay))
      | 4 =>
          if syms ⟨1, by decide⟩ = Sym.mark then
            (⟨c + 7, by omega⟩, fun j => if j.val = 1 then (Sym.blank, Move.right) else (syms j, Move.stay))
          else (⟨c + 4, by omega⟩, fun j => if j.val = 1 then (syms j, Move.left) else (syms j, Move.stay))
      | 5 =>
          if syms ⟨0, by decide⟩ = Sym.mark then
            (⟨c + 6, by omega⟩, fun j => if j.val = 0 then (Sym.blank, Move.right) else (syms j, Move.stay))
          else (⟨c + 5, by omega⟩, fun j => if j.val = 0 then (syms j, Move.left) else (syms j, Move.stay))
      | 6 =>
          if syms ⟨1, by decide⟩ = Sym.mark then
            (⟨c + 8, by omega⟩, fun j => if j.val = 1 then (Sym.blank, Move.right) else (syms j, Move.stay))
          else (⟨c + 6, by omega⟩, fun j => if j.val = 1 then (syms j, Move.left) else (syms j, Move.stay))
      | _ => (s, fun j => (syms j, Move.stay))

/-- Exact specification of `checkLenRatioTM`. -/
theorem checkLenRatioTM_spec (c : Nat) (hc : 1 ≤ c) (x y : Word)
    (cfg : TMConfig 2 (checkLenRatioTM c hc).numStates)
    (hst : cfg.state = (checkLenRatioTM c hc).init) (hhd : cfg.heads = fun _ => 0)
    (ht0 : cfg.tapes ⟨0, by decide⟩ = initInputCell x)
    (ht1 : cfg.tapes ⟨1, by decide⟩ = initInputCell y) :
    let T := (2 * c + 2) * (x.length + 1) + 6
    let fin := ((checkLenRatioTM c hc).step)^[T] cfg
    (checkLenRatioTM c hc).observe fin = some (decide (y.length ≤ c * (x.length + 1))) ∧
    fin.heads = (fun _ => 0) ∧
    fin.tapes ⟨0, by decide⟩ = initInputCell x ∧ fin.tapes ⟨1, by decide⟩ = initInputCell y := by
  let M := checkLenRatioTM c hc
  have hMnum : M.numStates = c + 9 := rfl
  have hnum : (checkLenRatioTM c hc).numStates = c + 9 := rfl
  have hst0 : cfg.state = ⟨c, by omega⟩ := hst
  have hnhOf : ∀ (b : TMConfig 2 M.numStates), b.state.val < c + 7 → M.haltOut b.state = none := by
    intro b hb; dsimp [M, checkLenRatioTM]
    simp only [show ¬ (b.state.val = c + 7) by omega, show ¬ (b.state.val = c + 8) by omega, ↓reduceIte]
  have hrewind : ∀ (ans : Bool) (p q : Nat) (a : TMConfig 2 M.numStates),
      a.state = (if ans then ⟨c + 3, by omega⟩ else ⟨c + 5, by omega⟩) →
      a.heads 0 = (p : Int) - 1 → a.heads 1 = (q : Int) - 1 →
      TapeMarked x (a.tapes 0) → TapeMarked y (a.tapes 1) →
      let fin := (M.step)^[p + q + 2] a
      M.observe fin = some ans ∧ fin.heads = (fun _ => 0) ∧
      fin.tapes 0 = initInputCell x ∧ fin.tapes 1 = initInputCell y := by
    intro ans p q a hsa hp hq hmx hmy
    have hsp : p + q + 2 = 1 + (q + (1 + p)) := by omega
    dsimp only; rw [hsp, Function.iterate_add_apply, Function.iterate_add_apply,
      Function.iterate_add_apply, Function.iterate_one]
    let s0 : Fin M.numStates := if ans then ⟨c + 3, by omega⟩ else ⟨c + 5, by omega⟩
    let s1 : Fin M.numStates := if ans then ⟨c + 4, by omega⟩ else ⟨c + 6, by omega⟩
    obtain ⟨hsr0, hhr00, hhr0_other, htpr0⟩ := rewind_loop_generic M s0 0
      (fun b hsb hnm => by
        cases ans <;> (
          dsimp [s0] at hsb
          rw [step_of_haltOut_none M b (hnhOf b (by rw [hsb]; dsimp; omega))]
          dsimp only [M, checkLenRatioTM]; rw [hsb]
          have hnm' : b.tapes ⟨0, by decide⟩ (b.heads ⟨0, by decide⟩) ≠ Sym.mark := hnm
          simp only [show ¬ (c + 3 < c) by omega, show ¬ (c + 5 < c) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left, hnm', ↓reduceIte]
          congr 1
          · funext j; fin_cases j <;> simp [Move.delta, sub_eq_add_neg]
          · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)))
      p a hsa hp (fun n _ => tapeMarked_ne_mark hmx n)
    set r0 := (M.step)^[p] a
    have hmk0 : r0.tapes ⟨0, by decide⟩ (r0.heads ⟨0, by decide⟩) = Sym.mark := by
      change r0.tapes 0 (r0.heads 0) = _; rw [hhr00, htpr0]; exact hmx.1
    have hstep0 :
        let r0' := M.step r0
        r0'.state = s1 ∧ r0'.heads 0 = 0 ∧ r0'.heads 1 = (q : Int) - 1 ∧
        r0'.tapes 0 = initInputCell x ∧ TapeMarked y (r0'.tapes 1) := by
      cases ans <;> (
        dsimp [s0, s1] at hsr0 ⊢
        rw [step_of_haltOut_none M r0 (hnhOf r0 (by rw [hsr0]; dsimp; omega))]
        dsimp only [M, checkLenRatioTM]; rw [hsr0]
        simp only [show ¬ (c + 3 < c) by omega, show ¬ (c + 5 < c) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left, hmk0, ↓reduceIte]
        refine ⟨trivial, by simp [Move.delta, hhr00],
          by simp [Move.delta, hhr0_other 1 (by decide), hq], ?_, ?_⟩
        · funext pos; simp only [Fin.val_zero, ↓reduceIte]
          change (if pos = r0.heads 0 then Sym.blank else r0.tapes 0 pos) = _
          rw [hhr00, htpr0]; exact tapeMarked_finish hmx pos
        · simp only [Fin.val_one, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; rw [tape_update_self, htpr0]; exact hmy)
    obtain ⟨hsr0', hhr0'0, hhr0'1, htpr0'0, hmy'⟩ := hstep0
    set r0' := M.step r0
    obtain ⟨hsr1, hhr11, hhr1_other, htpr1⟩ := rewind_loop_generic M s1 1
      (fun b hsb hnm => by
        cases ans <;> (
          dsimp [s1] at hsb
          rw [step_of_haltOut_none M b (hnhOf b (by rw [hsb]; dsimp; omega))]
          dsimp only [M, checkLenRatioTM]; rw [hsb]
          have hnm' : b.tapes ⟨1, by decide⟩ (b.heads ⟨1, by decide⟩) ≠ Sym.mark := hnm
          simp only [show ¬ (c + 4 < c) by omega, show ¬ (c + 6 < c) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left, hnm', ↓reduceIte]
          congr 1
          · funext j; fin_cases j <;> simp [Move.delta, sub_eq_add_neg]
          · funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)))
      q r0' hsr0' hhr0'1 (fun n _ => tapeMarked_ne_mark hmy' n)
    set r1 := (M.step)^[q] r0'
    have hmk1 : r1.tapes ⟨1, by decide⟩ (r1.heads ⟨1, by decide⟩) = Sym.mark := by
      change r1.tapes 1 (r1.heads 1) = _; rw [hhr11, htpr1]; exact hmy'.1
    cases ans <;> (
      dsimp [s1] at hsr1
      rw [step_of_haltOut_none M r1 (hnhOf r1 (by rw [hsr1]; dsimp; omega))]
      unfold DetMultiTapeTM.observe; dsimp only [M, checkLenRatioTM]; rw [hsr1]
      simp only [show ¬ (c + 4 < c) by omega, show ¬ (c + 6 < c) by omega,
        show ¬ (c + 8 = c + 7) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hmk1, ↓reduceIte]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · funext j; fin_cases j
        · simp [Move.delta, hhr1_other 0 (by decide), hhr0'0]
        · simp [Move.delta, hhr11]
      · simp only [Fin.val_zero, show (0 : Nat) ≠ 1 by decide, ↓reduceIte]; rw [tape_update_self, htpr1, htpr0'0]
      · funext pos; simp only [Fin.val_one, ↓reduceIte]
        change (if pos = r1.heads 1 then Sym.blank else r1.tapes 1 pos) = _
        rw [hhr11, htpr1]; exact tapeMarked_finish hmy' pos)
  have hph1 :
      let c1 := (M.step)^[2] cfg
      c1.state = ⟨0, by omega⟩ ∧ c1.heads 0 = 0 ∧ c1.heads 1 = 0 ∧
      TapeMarked x (c1.tapes 0) ∧ TapeMarked y (c1.tapes 1) := by
    have h1 : M.step cfg = { state := ⟨c + 1, by omega⟩, heads := fun _ => -1, tapes := cfg.tapes } := by
      rw [step_of_haltOut_none M cfg (hnhOf cfg (by rw [hst0]; dsimp; omega))]
      dsimp only [M, checkLenRatioTM]; rw [hst0, hhd]
      simp only [show ¬ (c < c) by omega, ↓reduceDIte, Nat.sub_self, Move.delta, zero_add]
      congr 1; funext j; exact tape_update_self _ _
    rw [Function.iterate_succ_apply, Function.iterate_one, h1,
      step_of_haltOut_none M _ (hnhOf _ (by dsimp; omega))]
    dsimp only [M, checkLenRatioTM]
    simp only [show ¬ (c + 1 < c) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]
    refine ⟨trivial, by simp [Move.delta], by simp [Move.delta], ?_, ?_⟩
    · change TapeMarked x (fun pos : Int => if pos = -1 then Sym.mark else cfg.tapes 0 pos)
      have ht0' : cfg.tapes 0 = initInputCell x := ht0; rw [ht0']; exact tapeMarked_init x
    · change TapeMarked y (fun pos : Int => if pos = -1 then Sym.mark else cfg.tapes 1 pos)
      have ht1' : cfg.tapes 1 = initInputCell y := ht1; rw [ht1']; exact tapeMarked_init y
  have hscan : ∀ s ≤ min y.length (c * (x.length + 1)),
      let cs := (M.step)^[s + 2] cfg
      (s < c * (x.length + 1) →
        cs.state = ⟨s % c, by have := Nat.mod_lt s hc; omega⟩ ∧
        cs.heads 0 = ((s / c : Nat) : Int) ∧ cs.heads 1 = (s : Int)) ∧
      (s = c * (x.length + 1) →
        cs.state = ⟨c + 2, by omega⟩ ∧ cs.heads 0 = (x.length : Int) ∧ cs.heads 1 = (s : Int)) ∧
      TapeMarked x (cs.tapes 0) ∧ TapeMarked y (cs.tapes 1) := by
    intro s hs; induction s with
    | zero =>
        obtain ⟨hs1, h0, h1, hmx, hmy⟩ := hph1
        refine ⟨fun _ => ⟨by simpa using hs1, by simpa using h0, by simpa using h1⟩,
          fun _ => by have : 0 < c * (x.length + 1) := Nat.mul_pos hc (Nat.succ_pos _); omega, hmx, hmy⟩
    | succ s ih =>
        have hs_lt_tot : s < c * (x.length + 1) := by omega
        have hs_lt_y : s < y.length := by omega
        obtain ⟨hprev, _, hmx, hmy⟩ := ih (by omega)
        obtain ⟨hs_st, h0, h1⟩ := hprev hs_lt_tot
        rw [show (s + 1) + 2 = (s + 2) + 1 by omega, Function.iterate_succ_apply']
        set a := (M.step)^[s + 2] cfg
        have hy_nb : a.tapes ⟨1, by decide⟩ (a.heads ⟨1, by decide⟩) ≠ Sym.blank := by
          change a.tapes 1 (a.heads 1) ≠ _
          rw [h1, hmy.2 (s : Int) (by omega), initInputCell_of_lt y hs_lt_y]; exact sym_ofBool_ne_blank _
        have hlt_c : s % c < c := Nat.mod_lt s hc
        have hnh : M.haltOut a.state = none := hnhOf a (by rw [hs_st]; dsimp; omega)
        have hstep_tapes : (M.step a).tapes = a.tapes := by
          rw [step_of_haltOut_none M a hnh]; dsimp only [M, checkLenRatioTM]; rw [hs_st]
          simp only [hlt_c, ↓reduceDIte, hy_nb, ↓reduceIte]
          by_cases hrem : s % c + 1 < c
          · simp only [hrem, ↓reduceDIte]; funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)
          · simp only [hrem, ↓reduceDIte]
            by_cases hx0 : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.blank
            · simp only [hx0, ↓reduceIte]; funext j; fin_cases j <;> (dsimp only; exact tape_update_self _ _)
            · simp only [hx0, ↓reduceIte]; funext j; exact tape_update_self _ _
        have hmx' : TapeMarked x ((M.step a).tapes 0) := by rw [hstep_tapes]; exact hmx
        have hmy' : TapeMarked y ((M.step a).tapes 1) := by rw [hstep_tapes]; exact hmy
        have hq_le : s / c ≤ x.length := by
          have : s / c < x.length + 1 := Nat.div_lt_of_lt_mul (by nlinarith); omega
        by_cases hrem : s % c + 1 < c
        · have hdiv_eq : (s + 1) / c = s / c := by
            have := Nat.div_add_mod s c
            rw [show s + 1 = c * (s / c) + (s % c + 1) by omega, Nat.mul_add_div hc,
              Nat.div_eq_of_lt hrem, Nat.add_zero]
          have hmod_eq : (s + 1) % c = s % c + 1 := by
            have := Nat.div_add_mod s c
            rw [show s + 1 = c * (s / c) + (s % c + 1) by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem]
          have hlt_next : s + 1 < c * (x.length + 1) := by have := Nat.div_add_mod s c; nlinarith
          have hst_hd : (M.step a).state = ⟨s % c + 1, by omega⟩ ∧
              (M.step a).heads 0 = ((s / c : Nat) : Int) ∧ (M.step a).heads 1 = ((s + 1 : Nat) : Int) := by
            rw [step_of_haltOut_none M a hnh]; dsimp only [M, checkLenRatioTM]; rw [hs_st]
            simp only [hlt_c, hrem, ↓reduceDIte, hy_nb, ↓reduceIte]
            exact ⟨trivial, by simp [Move.delta, h0], by simp [Move.delta, h1]⟩
          exact ⟨fun _ => ⟨by rw [hst_hd.1]; exact Fin.ext hmod_eq.symm,
            by rw [hst_hd.2.1, hdiv_eq], hst_hd.2.2⟩, fun _ => by omega, hmx', hmy'⟩
        · have hdiv_eq : (s + 1) / c = s / c + 1 := by
            have := Nat.div_add_mod s c
            rw [show s + 1 = c * (s / c + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
              Nat.mul_div_cancel_left _ hc]
          have hmod_eq : (s + 1) % c = 0 := by
            have := Nat.div_add_mod s c
            rw [show s + 1 = c * (s / c + 1) by rw [Nat.mul_add, Nat.mul_one]; omega, Nat.mul_mod_right]
          by_cases hql : s / c < x.length
          · have hx_nb : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) ≠ Sym.blank := by
              change a.tapes 0 (a.heads 0) ≠ _
              rw [h0, hmx.2 ((s / c : Nat) : Int) (by
                have hnn : (0 : Int) ≤ ((s / c : Nat) : Int) := Nat.cast_nonneg _; omega),
                initInputCell_of_lt x hql]
              exact sym_ofBool_ne_blank _
            have hlt_next : s + 1 < c * (x.length + 1) := by have := Nat.div_add_mod s c; nlinarith
            have hst_hd : (M.step a).state = ⟨0, by omega⟩ ∧
                (M.step a).heads 0 = ((s / c + 1 : Nat) : Int) ∧ (M.step a).heads 1 = ((s + 1 : Nat) : Int) := by
              rw [step_of_haltOut_none M a hnh]; dsimp only [M, checkLenRatioTM]; rw [hs_st]
              simp only [hlt_c, hrem, ↓reduceDIte, hy_nb, hx_nb, ↓reduceIte]
              exact ⟨trivial, by simp [Move.delta, h0], by simp [Move.delta, h1]⟩
            exact ⟨fun _ => ⟨by rw [hst_hd.1]; exact Fin.ext hmod_eq.symm,
              by rw [hst_hd.2.1, hdiv_eq], hst_hd.2.2⟩, fun _ => by omega, hmx', hmy'⟩
          · have hqeq : s / c = x.length := by omega
            have hx_bl : a.tapes ⟨0, by decide⟩ (a.heads ⟨0, by decide⟩) = Sym.blank := by
              change a.tapes 0 (a.heads 0) = _
              rw [h0, hqeq, hmx.2 _ (by omega), initInputCell_of_ge x le_rfl]
            have heq_tot : s + 1 = c * (x.length + 1) := by
              have := Nat.div_add_mod s c; rw [hqeq] at this; nlinarith
            have hst_hd : (M.step a).state = ⟨c + 2, by omega⟩ ∧
                (M.step a).heads 0 = (x.length : Int) ∧ (M.step a).heads 1 = ((s + 1 : Nat) : Int) := by
              rw [step_of_haltOut_none M a hnh]; dsimp only [M, checkLenRatioTM]; rw [hs_st]
              simp only [hlt_c, hrem, ↓reduceDIte, hy_nb, hx_bl, ↓reduceIte]
              exact ⟨trivial, by simp [Move.delta, h0, hqeq], by simp [Move.delta, h1]⟩
            exact ⟨fun _ => by omega, fun _ => hst_hd, hmx', hmy'⟩
  by_cases hyl : y.length < c * (x.length + 1)
  · have hdec : decide (y.length ≤ c * (x.length + 1)) = true := decide_eq_true (le_of_lt hyl)
    obtain ⟨hprev, _, hmx, hmy⟩ := hscan y.length (by omega)
    obtain ⟨hs_st, h0, h1⟩ := hprev hyl
    set a := (M.step)^[y.length + 2] cfg
    have hy_bl : a.tapes ⟨1, by decide⟩ (a.heads ⟨1, by decide⟩) = Sym.blank := by
      change a.tapes 1 (a.heads 1) = _; rw [h1, hmy.2 _ (by omega), initInputCell_of_ge y le_rfl]
    have hlt_c : y.length % c < c := Nat.mod_lt _ hc
    have htr : (M.step a).state = ⟨c + 3, by omega⟩ ∧
        (M.step a).heads 0 = ((y.length / c : Nat) : Int) - 1 ∧
        (M.step a).heads 1 = (y.length : Int) - 1 ∧
        TapeMarked x ((M.step a).tapes 0) ∧ TapeMarked y ((M.step a).tapes 1) := by
      rw [step_of_haltOut_none M a (hnhOf a (by rw [hs_st]; dsimp; omega))]
      dsimp only [M, checkLenRatioTM]; rw [hs_st]
      simp only [hlt_c, ↓reduceDIte, hy_bl, ↓reduceIte]
      refine ⟨trivial, by simp [Move.delta, h0, sub_eq_add_neg],
        by simp [Move.delta, h1, sub_eq_add_neg], ?_, ?_⟩
      · rw [tape_update_self]; exact hmx
      · rw [tape_update_self]; exact hmy
    have hrew := hrewind true (y.length / c) y.length (M.step a)
      (by simpa using htr.1) htr.2.1 htr.2.2.1 htr.2.2.2.1 htr.2.2.2.2
    let t0 := (y.length / c + y.length + 2) + (1 + (y.length + 2))
    have hq_le : y.length / c ≤ x.length := by
      have : y.length / c < x.length + 1 := Nat.div_lt_of_lt_mul (by nlinarith); omega
    have ht0_le : t0 ≤ (2 * c + 2) * (x.length + 1) + 6 := by dsimp [t0]; nlinarith
    have hrun0 : (M.step)^[t0] cfg = (M.step)^[y.length / c + y.length + 2] (M.step a) := by
      dsimp only [t0, a]
      rw [Function.iterate_add_apply (m := y.length / c + y.length + 2),
        Function.iterate_add_apply (m := 1), Function.iterate_one]
    have hmo : (M.step)^[(2 * c + 2) * (x.length + 1) + 6] cfg = (M.step)^[t0] cfg := by
      rw [show (2 * c + 2) * (x.length + 1) + 6 = ((2 * c + 2) * (x.length + 1) + 6 - t0) + t0 by omega,
        Function.iterate_add_apply]
      exact M.iterate_step_of_halted (by rw [hrun0]; exact hrew.1) _
    dsimp only; rw [hdec, hmo, hrun0]; exact hrew
  · obtain ⟨_, hdone, hmx, hmy⟩ := hscan (c * (x.length + 1)) (by omega)
    obtain ⟨hs_st, h0, h1⟩ := hdone rfl
    set a := (M.step)^[c * (x.length + 1) + 2] cfg
    have hnh : M.haltOut a.state = none := hnhOf a (by rw [hs_st]; dsimp; omega)
    have hfinish : ∀ (ans : Bool),
        ans = decide (y.length ≤ c * (x.length + 1)) →
        (M.step a).state = (if ans then ⟨c + 3, by omega⟩ else ⟨c + 5, by omega⟩) →
        (M.step a).heads 0 = (x.length : Int) - 1 →
        (M.step a).heads 1 = ((c * (x.length + 1) : Nat) : Int) - 1 →
        TapeMarked x ((M.step a).tapes 0) → TapeMarked y ((M.step a).tapes 1) →
        let fin := (M.step)^[(2 * c + 2) * (x.length + 1) + 6] cfg
        M.observe fin = some (decide (y.length ≤ c * (x.length + 1))) ∧
        fin.heads = (fun _ => 0) ∧ fin.tapes 0 = initInputCell x ∧ fin.tapes 1 = initInputCell y := by
      intro ans hans hsA hhA0 hhA1 hmxA hmyA
      have hrew := hrewind ans x.length (c * (x.length + 1)) (M.step a) hsA hhA0 hhA1 hmxA hmyA
      let t0 := (x.length + c * (x.length + 1) + 2) + (1 + (c * (x.length + 1) + 2))
      have ht0_le : t0 ≤ (2 * c + 2) * (x.length + 1) + 6 := by dsimp [t0]; nlinarith
      have hrun0 : (M.step)^[t0] cfg = (M.step)^[x.length + c * (x.length + 1) + 2] (M.step a) := by
        dsimp only [t0, a]
        rw [Function.iterate_add_apply (m := x.length + c * (x.length + 1) + 2),
          Function.iterate_add_apply (m := 1), Function.iterate_one]
      have hmo : (M.step)^[(2 * c + 2) * (x.length + 1) + 6] cfg = (M.step)^[t0] cfg := by
        rw [show (2 * c + 2) * (x.length + 1) + 6 = ((2 * c + 2) * (x.length + 1) + 6 - t0) + t0 by omega,
          Function.iterate_add_apply]
        exact M.iterate_step_of_halted (by rw [hrun0]; exact hrew.1) _
      dsimp only; rw [← hans, hmo, hrun0]; exact hrew
    by_cases heq : y.length = c * (x.length + 1)
    · have hy_bl : a.tapes ⟨1, by decide⟩ (a.heads ⟨1, by decide⟩) = Sym.blank := by
        change a.tapes 1 (a.heads 1) = _; rw [h1, hmy.2 _ (by omega), initInputCell_of_ge y (by omega)]
      refine hfinish true (decide_eq_true (by omega)).symm ?_ ?_ ?_ ?_ ?_ <;> (
        rw [step_of_haltOut_none M a hnh]; dsimp only [M, checkLenRatioTM]; rw [hs_st]
        simp only [show ¬ (c + 2 < c) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hy_bl, ↓reduceIte])
      · simp [Move.delta, h0, sub_eq_add_neg]
      · simp [Move.delta, h1, sub_eq_add_neg]
      · rw [tape_update_self]; exact hmx
      · rw [tape_update_self]; exact hmy
    · have hgt : c * (x.length + 1) < y.length := by omega
      have hy_nb : a.tapes ⟨1, by decide⟩ (a.heads ⟨1, by decide⟩) ≠ Sym.blank := by
        change a.tapes 1 (a.heads 1) ≠ _; rw [h1, hmy.2 _ (by omega), initInputCell_of_lt y hgt]
        exact sym_ofBool_ne_blank _
      refine hfinish false (decide_eq_false (by omega)).symm ?_ ?_ ?_ ?_ ?_ <;> (
        rw [step_of_haltOut_none M a hnh]; dsimp only [M, checkLenRatioTM]; rw [hs_st]
        simp only [show ¬ (c + 2 < c) by omega, ↓reduceDIte, Nat.add_sub_cancel_left, hy_nb,
          Bool.false_eq_true, ↓reduceIte])
      · simp [Move.delta, h0, sub_eq_add_neg]
      · simp [Move.delta, h1, sub_eq_add_neg]
      · rw [tape_update_self]; exact hmx
      · rw [tape_update_self]; exact hmy

/-- Concrete `1`-tape machine checking in `1` step whether tape `0` holds the empty word `[]`. -/
def checkBlankTM : DetMultiTapeTM 1 where
  numStates := 3
  init := ⟨0, by decide⟩
  haltOut s := if s.val = 1 then some true else if s.val = 2 then some false else none
  trans s syms :=
    if s.val = 0 then
      if syms ⟨0, by decide⟩ = Sym.blank then (⟨1, by decide⟩, fun j => (syms j, Move.stay))
      else (⟨2, by decide⟩, fun j => (syms j, Move.stay))
    else (s, fun j => (syms j, Move.stay))

/-- Exact `1`-step specification of `checkBlankTM`. -/
theorem checkBlankTM_spec (y : Word) (c : TMConfig 1 checkBlankTM.numStates)
    (hst : c.state = checkBlankTM.init) (hhd : c.heads = fun _ => 0)
    (ht0 : c.tapes ⟨0, by decide⟩ = initInputCell y) :
    checkBlankTM.observe ((checkBlankTM.step)^[1] c) = some (decide (y = [])) := by
  have hst0 : c.state = ⟨0, by decide⟩ := hst
  rw [Function.iterate_one, step_of_haltOut_none checkBlankTM c (by dsimp [checkBlankTM]; rw [hst0]; decide)]
  unfold DetMultiTapeTM.observe; dsimp only [checkBlankTM]; rw [hst0]
  cases y with
  | nil =>
      have hr : c.tapes 0 (c.heads 0) = Sym.blank := by
        change c.tapes ⟨0, by decide⟩ (c.heads ⟨0, by decide⟩) = _; rw [hhd, ht0]; exact initInputCell_of_ge [] le_rfl
      simp [hr]
  | cons b rest =>
      have hr : c.tapes 0 (c.heads 0) = Sym.ofBool b := by
        change c.tapes ⟨0, by decide⟩ (c.heads ⟨0, by decide⟩) = _; rw [hhd, ht0]
        exact initInputCell_of_lt (b :: rest) (Nat.zero_lt_succ _)
      have hnb : c.tapes 0 (c.heads 0) ≠ Sym.blank := by rw [hr]; exact sym_ofBool_ne_blank b
      simp [hnb]

/-! ## Section 3: Deterministic, Nondeterministic, and Alternating Multi-Tape Time Classes -/

/-- Deterministic multi-tape time class `DTIME(t)`: languages decided by a concrete
`DetMultiTapeTM k` (`1 ≤ k`) in `c * (t n + 1)` steps for some constant `c ≥ 1`. -/
def InDTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (k c : Nat) (_hk : 1 ≤ k) (_hc : 1 ≤ c) (M : DetMultiTapeTM k),
    DecidesIn M L (fun n => c * (t n + 1))

/-- `InDTIME t` is closed under complementation via `invertTM`. -/
theorem inDTIME_complement {t : Nat → Nat} {L : Word → Bool} (h : InDTIME t L) :
    InDTIME t (fun x => ! L x) := by
  obtain ⟨k, c, hk, hc, M, hM⟩ := h; exact ⟨k, c, hk, hc, invertTM M, invertTM_decides hM⟩

/-- `InDTIME` is monotone under linear domination `t₁ n ≤ c₀ * (t₂ n + 1)`. -/
theorem inDTIME_mono {t₁ t₂ : Nat → Nat} {c₀ : Nat}
    (hdom : ∀ n, t₁ n ≤ c₀ * (t₂ n + 1)) {L : Word → Bool} (h : InDTIME t₁ L) :
    InDTIME t₂ L := by
  obtain ⟨k, c, hk, hc, M, hM⟩ := h
  refine ⟨k, c * (c₀ + 1), hk, Nat.mul_pos hc (Nat.succ_pos _), M, fun x => ?_⟩
  have hle : c * (t₁ x.length + 1) ≤ c * (c₀ + 1) * (t₂ x.length + 1) := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left c (by have := hdom x.length; nlinarith)
  rw [M.run_mono x hle (hM x)]; exact hM x

/-- Composing a concrete `DetMultiTapeTM` transducer with an `InDTIME` decider yields an `InDTIME`
decider for `L ∘ f`. -/
theorem inDTIME_comp {k₁ c₁ c₂ : Nat} (hk₁ : 2 ≤ k₁) (hc₁ : 1 ≤ c₁) (_hc₂ : 1 ≤ c₂)
    {M_f : DetMultiTapeTM k₁} {f : Word → Word} {t u : Nat → Nat}
    (hf : ComputesWordIn M_f hk₁ f (fun n => c₁ * (t n + 1)))
    (hlen : ∀ x : Word, u (f x).length ≤ c₂ * (t x.length + 1))
    {L : Word → Bool} (hL : InDTIME u L) :
    InDTIME t (fun x => L (f x)) := by
  obtain ⟨k₂, cL, hk₂, hcL, M_L, hML⟩ := hL
  let C := c₁ + 1 + cL * (c₂ + 1)
  refine ⟨k₁ + k₂, C, by omega, by dsimp [C]; omega, compDeciderTM hk₁ M_f M_L, fun x => ?_⟩
  have hdec := compDeciderTM_decides hk₁ hf hML x
  have hle : c₁ * (t x.length + 1) + 1 + cL * (u (f x).length + 1) ≤ C * (t x.length + 1) := by
    have h2 : cL * (u (f x).length + 1) ≤ cL * (c₂ + 1) * (t x.length + 1) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cL (by have := hlen x; nlinarith)
    dsimp [C]; nlinarith
  rw [(compDeciderTM hk₁ M_f M_L).run_mono x hle hdec]; exact hdec

/-- Alternating `m`-quantifier evaluator over length-bounded words `w.length ≤ B`. -/
def AltEval (isEx : Bool) : Nat → Nat → (List Word → Prop) → Prop
  | 0, _, P => P []
  | m + 1, B, P =>
      if isEx then ∃ w : Word, w.length ≤ B ∧ AltEval false m B (fun ws => P (w :: ws))
      else ∀ w : Word, w.length ≤ B → AltEval true m B (fun ws => P (w :: ws))

/-- Negation duality of `AltEval`. -/
theorem altEval_not (isEx : Bool) (m B : Nat) (P : List Word → Prop) :
    (¬ AltEval isEx m B P) ↔ AltEval (!isEx) m B (fun ws => ¬ P ws) := by
  induction m generalizing isEx P with
  | zero => simp [AltEval]
  | succ m ih =>
      cases isEx with
      | true =>
          simp only [AltEval, ↓reduceIte, Bool.not_true, Bool.false_eq_true, not_exists, not_and]
          exact ⟨fun h w hw => (ih false _).mp (h w hw), fun h w hw => (ih false _).mpr (h w hw)⟩
      | false =>
          simp only [AltEval, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
          constructor
          · intro h; push Not at h; obtain ⟨w, hw, hn⟩ := h; exact ⟨w, hw, (ih true _).mp hn⟩
          · rintro ⟨w, hw, hex⟩ hf; exact (ih true _).mpr hex (hf w hw)

/-- Extensional congruence for `AltEval` on length-`m` tuples of `≤ B`-bounded witnesses. -/
theorem altEval_congr (isEx : Bool) (m B : Nat) {P Q : List Word → Prop}
    (h : ∀ ws : List Word, ws.length = m → (∀ w ∈ ws, w.length ≤ B) → (P ws ↔ Q ws)) :
    AltEval isEx m B P ↔ AltEval isEx m B Q := by
  induction m generalizing isEx P Q with
  | zero => exact h [] rfl (by simp)
  | succ m ih =>
      have hsub : ∀ w, w.length ≤ B → ∀ ws : List Word, ws.length = m →
          (∀ u ∈ ws, u.length ≤ B) → (P (w :: ws) ↔ Q (w :: ws)) := fun w hw ws hlen hall =>
        h (w :: ws) (by simp [hlen]) (fun u hu => by
          simp only [List.mem_cons] at hu; rcases hu with rfl | hu' <;> [exact hw; exact hall u hu'])
      cases isEx with
      | true =>
          simp only [AltEval, ↓reduceIte]
          exact exists_congr fun w => and_congr_right fun hw => ih false (hsub w hw)
      | false =>
          simp only [AltEval, Bool.false_eq_true, ↓reduceIte]
          exact forall_congr' fun w => imp_congr_right fun hw => ih true (hsub w hw)

/-- Constant `True` predicate holds under `AltEval`. -/
theorem altEval_true (isEx : Bool) (m B : Nat) : AltEval isEx m B (fun _ => True) := by
  induction m generalizing isEx with
  | zero => trivial
  | succ _ ih => cases isEx with | true => exact ⟨[], by simp, ih false⟩ | false => exact fun _ _ => ih true

/-- Constant `False` predicate fails under `AltEval`. -/
theorem altEval_false (isEx : Bool) (m B : Nat) : ¬ AltEval isEx m B (fun _ => False) := by
  induction m generalizing isEx with
  | zero => simp [AltEval]
  | succ _ ih =>
      cases isEx with
      | true => rintro ⟨_, _, h⟩; exact ih false h
      | false => intro h; exact ih true (h [] (by simp))

/-- Game-theoretic witness-length clamping predicate `clampPred isEx B P ws`. -/
def clampPred (isEx : Bool) (B : Nat) (P : List Word → Prop) : List Word → Prop
  | [] => P []
  | w :: ws => if w.length ≤ B then clampPred (!isEx) B (fun rest => P (w :: rest)) ws else !isEx = true

/-- Clamping equivalence: widening the witness length bound from `B` to `B' ≥ B` preserves
`AltEval` truth value when guarded by `clampPred`. -/
theorem altEval_clampPred (isEx : Bool) (m B B' : Nat) (hB : B ≤ B') (P : List Word → Prop) :
    AltEval isEx m B P ↔ AltEval isEx m B' (clampPred isEx B P) := by
  induction m generalizing isEx P with
  | zero => simp [AltEval, clampPred]
  | succ m ih =>
      cases isEx with
      | true =>
          simp only [AltEval, ↓reduceIte]; constructor
          · rintro ⟨w, hw, hsub⟩
            refine ⟨w, le_trans hw hB, (altEval_congr false m B' ?_).mp ((ih false _).mp hsub)⟩
            intro ws _ _; simp [clampPred, hw]
          · rintro ⟨w, _, hsub⟩
            by_cases hw : w.length ≤ B
            · refine ⟨w, hw, (ih false _).mpr ((altEval_congr false m B' ?_).mp hsub)⟩
              intro ws _ _; simp [clampPred, hw]
            · exact False.elim (altEval_false false m B' ((altEval_congr false m B'
                (fun ws _ _ => by simp [clampPred, hw])).mp hsub))
      | false =>
          simp only [AltEval, Bool.false_eq_true, ↓reduceIte]; constructor
          · intro h w _
            by_cases hw : w.length ≤ B
            · exact (altEval_congr true m B' (fun _ _ _ => by simp [clampPred, hw])).mp
                ((ih true _).mp (h w hw))
            · exact (altEval_congr true m B' (fun _ _ _ => by simp [clampPred, hw])).mpr
                (altEval_true true m B')
          · intro h w hw
            exact (ih true _).mpr ((altEval_congr true m B'
              (fun _ _ _ => by simp [clampPred, hw])).mp (h w (le_trans hw hB)))

/-- `clampPred` depends on `P` only at the evaluated tuple `l`. -/
theorem clampPred_const_iff (isEx : Bool) (B : Nat) (P : List Word → Prop) (Q : Prop)
    (l : List Word) (hPQ : P l ↔ Q) :
    clampPred isEx B (fun _ => Q) l ↔ clampPred isEx B P l := by
  induction l generalizing isEx P with
  | nil => exact hPQ.symm
  | cons u us ihL =>
      simp only [clampPred]; split_ifs with hu
      · exact ihL (!isEx) (fun r => P (u :: r)) hPQ
      · exact Iff.rfl

/-- Alternating multi-tape time class `InAltTime isEx m t L`. -/
def InAltTime (isEx : Bool) (m : Nat) (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (k c_w c_t : Nat) (_hk : m + 1 ≤ k) (_hcw : 1 ≤ c_w) (_hct : 1 ≤ c_t) (V : DetMultiTapeTM k),
    (∀ (x : Word) (ws : List Word), ws.length = m →
      (∀ w ∈ ws, w.length ≤ c_w * (t x.length + 1)) →
      ∃ b : Bool, V.observe (runMulti V x ws (c_t * (t x.length + 1))) = some b) ∧
    (∀ x : Word,
      L x = true ↔
        AltEval isEx m (c_w * (t x.length + 1))
          (fun ws => V.observe (runMulti V x ws (c_t * (t x.length + 1))) = some true))

/-- Existential-outermost alternating time class `Σ_m-TIME(t)`. -/
def InSigmaTime (m : Nat) (t : Nat → Nat) (L : Word → Bool) : Prop := InAltTime true m t L

/-- Universal-outermost alternating time class `Π_m-TIME(t)`. -/
def InPiTime (m : Nat) (t : Nat → Nat) (L : Word → Bool) : Prop := InAltTime false m t L

/-- Nondeterministic multi-tape time class `NTIME(t) = Σ_1-TIME(t)`. -/
def InNTIME (t : Nat → Nat) (L : Word → Bool) : Prop := InSigmaTime 1 t L

/-- Co-nondeterministic multi-tape time class `coNTIME(t)`. -/
def InCoNTIME (t : Nat → Nat) (L : Word → Bool) : Prop := InNTIME t (fun x => ! L x)

/-- `Σ_0-TIME(t) = DTIME(t)`. -/
theorem inSigmaTime_zero_iff_inDTIME {t : Nat → Nat} {L : Word → Bool} :
    InSigmaTime 0 t L ↔ InDTIME t L := by
  constructor
  · rintro ⟨k, _, c_t, hk, _, hct, V, htot, hspec⟩
    refine ⟨k, c_t, hk, hct, V, fun x => ?_⟩
    obtain ⟨b, hb⟩ := htot x [] rfl (by simp)
    rw [runMulti_nil] at hb; have hiff := hspec x; simp only [AltEval, runMulti_nil] at hiff
    cases hLx : L x <;> cases b <;> first | exact hb | (rw [hb] at hiff; simp [hLx] at hiff)
  · rintro ⟨k, c, hk, hc, M, hM⟩
    refine ⟨k, 1, c, hk, le_rfl, hc, M, fun x ws hlen _ => ?_,
      fun x => by simp only [AltEval, runMulti_nil, hM x, Option.some.injEq]⟩
    cases ws with | nil => exact ⟨L x, by rw [runMulti_nil]; exact hM x⟩ | cons _ _ => simp at hlen

/-- `Σ_1-TIME(t) = NTIME(t)`. -/
theorem inSigmaTime_one_iff_inNTIME {t : Nat → Nat} {L : Word → Bool} :
    InSigmaTime 1 t L ↔ InNTIME t L := Iff.rfl

/-- Exact duality `Π_m-TIME(t)` equals complement of `Σ_m-TIME(t)`. -/
theorem inPiTime_iff_co_inSigmaTime {m : Nat} {t : Nat → Nat} {L : Word → Bool} :
    InPiTime m t L ↔ InSigmaTime m t (fun x => ! L x) := by
  have hflip : ∀ (isEx : Bool) (L' : Word → Bool),
      InAltTime isEx m t L' → InAltTime (!isEx) m t (fun x => ! L' x) := by
    rintro isEx L' ⟨k, c_w, c_t, hk, hcw, hct, V, htot, hspec⟩
    have hinv_eq : ∀ x ws b, V.observe (runMulti V x ws (c_t * (t x.length + 1))) = some b →
        (invertTM V).observe (runMulti (invertTM V) x ws (c_t * (t x.length + 1))) = some (!b) := by
      intro x ws b hb; unfold DetMultiTapeTM.observe; rw [invertTM_runMulti_eq]
      change (V.haltOut _).map Bool.not = some (!b); unfold DetMultiTapeTM.observe at hb; rw [hb]; rfl
    refine ⟨k, c_w, c_t, hk, hcw, hct, invertTM V,
      fun x ws hlen hall => let ⟨b, hb⟩ := htot x ws hlen hall; ⟨!b, hinv_eq x ws b hb⟩, fun x => ?_⟩
    dsimp only; have hneg : ((! L' x) = true) ↔ ¬ (L' x = true) := by cases L' x <;> decide
    rw [hneg, hspec x, altEval_not]
    refine altEval_congr (!isEx) m (c_w * (t x.length + 1)) fun ws hlen hall => ?_
    obtain ⟨b, hb⟩ := htot x ws hlen hall; rw [hb, hinv_eq x ws b hb]; cases b <;> decide
  refine ⟨hflip false L, fun h => ?_⟩
  have h1 := hflip true (fun x => ! L x) h
  rwa [show (fun x => ! ! L x) = L from funext fun x => Bool.not_not (L x)] at h1

/-- `Π_0-TIME(t) = DTIME(t)`. -/
theorem inPiTime_zero_iff_inDTIME {t : Nat → Nat} {L : Word → Bool} :
    InPiTime 0 t L ↔ InDTIME t L := by
  rw [inPiTime_iff_co_inSigmaTime, inSigmaTime_zero_iff_inDTIME]
  exact ⟨fun h => by simpa only [Bool.not_not] using inDTIME_complement h, inDTIME_complement⟩

/-- `Π_1-TIME(t) = coNTIME(t)`. -/
theorem inPiTime_one_iff_inCoNTIME {t : Nat → Nat} {L : Word → Bool} :
    InPiTime 1 t L ↔ InCoNTIME t L := inPiTime_iff_co_inSigmaTime

/-- Unconditional inclusion `DTIME(t) ⊆ NTIME(t)`. -/
theorem inDTIME_subset_inNTIME {t : Nat → Nat} {L : Word → Bool} (h : InDTIME t L) :
    InNTIME t L := by
  obtain ⟨k, c, hk, hc, M, hM⟩ := h
  let f : Fin k → Fin (k + 1) := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hf : Function.Injective f := by
    intro a b hab; have hv := congrArg Fin.val hab; dsimp only [f] at hv
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0 <;>
      (simp only [ha, hb, ↓reduceIte] at hv; exact Fin.ext (by omega))
  let V := remapTapesTM M f
  have hsim : ∀ (x w : Word) (s : Nat), V.observe (runMulti V x [w] s) = M.observe (M.run x s) := by
    intro x w s
    have hrem := remapTapesTM_iterate M hf (M.initCfg x) (initCfgMulti V x [w]) rfl (fun _ => rfl)
      (fun i => funext fun pos => by
        simp only [initCfgMulti, DetMultiTapeTM.initCfg, f]; by_cases hi : i.val = 0 <;> simp [hi]) s
    unfold DetMultiTapeTM.observe runMulti DetMultiTapeTM.run
    change M.haltOut ((V.step^[s] _).state) = M.haltOut ((M.step^[s] _).state); rw [hrem.1]
  refine ⟨k + 1, 1, c, by omega, le_rfl, hc, V, ?_, fun x => ?_⟩
  · intro x ws hlen _; rcases ws with _ | ⟨w, _ | _⟩
    · simp at hlen
    · exact ⟨L x, by rw [hsim x w, hM x]⟩
    · simp at hlen
  · simp only [AltEval, ↓reduceIte]
    exact ⟨fun hLx => ⟨[], by simp, by rw [hsim x [], hM x, hLx]⟩,
      fun ⟨w, _, hw⟩ => by rw [hsim x w, hM x] at hw; exact Option.some.inj hw⟩

/-- `InNTIME t L` unpacked into explicit single-witness verification. -/
theorem inNTIME_iff_exists_verifier {t : Nat → Nat} {L : Word → Bool} :
    InNTIME t L ↔
      ∃ (k c_w c_t : Nat) (_hk : 2 ≤ k) (_hcw : 1 ≤ c_w) (_hct : 1 ≤ c_t) (V : DetMultiTapeTM k),
        (∀ x w : Word, w.length ≤ c_w * (t x.length + 1) →
          ∃ b : Bool, V.observe (runMulti V x [w] (c_t * (t x.length + 1))) = some b) ∧
        (∀ x : Word, L x = true ↔
          ∃ w : Word, w.length ≤ c_w * (t x.length + 1) ∧
            V.observe (runMulti V x [w] (c_t * (t x.length + 1))) = some true) := by
  unfold InNTIME InSigmaTime InAltTime; constructor
  · rintro ⟨k, c_w, c_t, hk, hcw, hct, V, htot, hspec⟩
    exact ⟨k, c_w, c_t, hk, hcw, hct, V, fun x w hw => htot x [w] rfl (by simp [hw]),
      fun x => by simpa [AltEval] using hspec x⟩
  · rintro ⟨k, c_w, c_t, hk, hcw, hct, V, htot, hspec⟩
    refine ⟨k, c_w, c_t, hk, hcw, hct, V, fun x ws hlen hall => ?_,
      fun x => by simpa [AltEval] using hspec x⟩
    rcases ws with _ | ⟨w, _ | _⟩ <;> [simp at hlen; exact htot x w (hall w (by simp)); simp at hlen]

/-! ## Section 4: `logStar`, `TimeConstructible`, Padding & Alternation Collapse -/

/-- Base-2 exponential tower `tower 0 = 1`, `tower (k + 1) = 2 ^ tower k`. -/
def tower : Nat → Nat
  | 0 => 1
  | k + 1 => 2 ^ tower k

/-- Every tower value is positive. -/
theorem tower_pos (k : Nat) : 1 ≤ tower k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact Nat.one_le_pow _ _ (by decide)

/-- `Nat.log 2 (tower (k + 1)) = tower k`. -/
theorem nat_log_tower_succ (k : Nat) : Nat.log 2 (tower (k + 1)) = tower k := by
  change Nat.log 2 (2 ^ tower k) = tower k; exact Nat.log_pow (by decide : 1 < 2) (tower k)

/-- `tower` is strictly monotone. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ (fun _ => Nat.lt_two_pow_self)

/-- Fueled auxiliary computation for the iterated base-2 logarithm `logStar`. -/
def logStarAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if n ≤ 1 then 0 else 1 + logStarAux fuel (Nat.log 2 n)

/-- Iterated base-2 logarithm `logStar n`. -/
def logStar (n : Nat) : Nat :=
  logStarAux n n

/-- For `n > 1`, `Nat.log 2 n < n`. -/
theorem nat_log2_lt_self {n : Nat} (hn : 1 < n) : Nat.log 2 n < n :=
  lt_of_lt_of_le (Nat.lt_two_pow_self (n := Nat.log 2 n)) (Nat.pow_log_le_self 2 (by omega))

/-- `logStarAux fuel n` is independent of `fuel` once `n ≤ fuel`. -/
theorem logStarAux_eq_of_le (n : Nat) :
    ∀ f₁ f₂ : Nat, n ≤ f₁ → n ≤ f₂ → logStarAux f₁ n = logStarAux f₂ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro f₁ f₂ hf₁ hf₂
      by_cases h1 : n ≤ 1
      · cases f₁ <;> cases f₂ <;> simp [logStarAux, h1]
      · have hgt : 1 < n := by omega
        cases f₁ with
        | zero => omega
        | succ f₁ =>
            cases f₂ with
            | zero => omega
            | succ f₂ =>
                simp only [logStarAux, h1, ↓reduceIte]
                have hlt := nat_log2_lt_self hgt
                congr 1; exact ih (Nat.log 2 n) hlt f₁ f₂ (by omega) (by omega)

/-- `logStar n = 0` for `n ≤ 1`. -/
theorem logStar_le_one {n : Nat} (hn : n ≤ 1) : logStar n = 0 := by
  unfold logStar; cases n with
  | zero => rfl
  | succ n => simp [logStarAux, hn]

/-- Exact recurrence `logStar n = 1 + logStar (Nat.log 2 n)` for `1 < n`. -/
theorem logStar_step {n : Nat} (hn : 1 < n) : logStar n = 1 + logStar (Nat.log 2 n) := by
  unfold logStar
  cases n with
  | zero => omega
  | succ m =>
      have hnot : ¬ (m + 1 ≤ 1) := by omega
      simp only [logStarAux, hnot, ↓reduceIte]
      have hlt : Nat.log 2 (m + 1) < m + 1 := nat_log2_lt_self hn
      congr 1; exact logStarAux_eq_of_le (Nat.log 2 (m + 1)) m (Nat.log 2 (m + 1)) (by omega) le_rfl

/-- `logStar` is monotone. -/
theorem logStar_mono : Monotone logStar := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
      by_cases ha : a ≤ 1
      · rw [logStar_le_one ha]; exact Nat.zero_le _
      · have ha1 : 1 < a := by omega
        have hb1 : 1 < b := by omega
        rw [logStar_step ha1, logStar_step hb1]
        exact Nat.add_le_add_left
          (ih (Nat.log 2 b) (nat_log2_lt_self hb1) (Nat.log_mono_right hab)) 1

/-- Exact evaluation `logStar (tower k) = k`. -/
theorem logStar_tower (k : Nat) : logStar (tower k) = k := by
  induction k with
  | zero => exact logStar_le_one (by decide)
  | succ k ih =>
      have hgt : 1 < tower (k + 1) := by
        have hpos := tower_pos k; unfold tower
        have : 2 ^ 1 ≤ 2 ^ tower k := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hpos
        omega
      rw [logStar_step hgt, nat_log_tower_succ, ih]; omega

/-- Unconditional divergence of `logStar`. -/
theorem logStar_unbounded (M : Nat) : ∃ N₀ : Nat, ∀ n, N₀ ≤ n → M ≤ logStar n := by
  refine ⟨tower M, fun n hn => ?_⟩
  rw [← logStar_tower M]; exact logStar_mono hn

/-- Time-constructibility interface for `t : Nat → Nat`: concrete multi-tape machines generating
`padWord x (t |x|)` in `O(t |x|)` steps and recognizing `∃ x, z = padWord x (t |x|)` in
`O(|z|)` steps. -/
structure TimeConstructible (t : Nat → Nat) where
  -- Number of tapes of the padding generator (`≥ 2`).
  kGen : Nat
  -- At least `2` tapes for input/output.
  hkGen : 2 ≤ kGen
  -- Linear constant factor for padding generation.
  cGen : Nat
  -- Constant factor is positive.
  hcGen : 1 ≤ cGen
  -- Concrete transducer computing `x ↦ padWord x (t |x|)` onto tape `1`.
  genTM : DetMultiTapeTM kGen
  -- Runtime and output specification of `genTM`.
  gen_spec : ComputesWordIn genTM hkGen (fun x => padWord x (t x.length))
    (fun n => cGen * (n + t n + 1))
  -- Number of tapes of the padding recognizer (`≥ 2`).
  kChk : Nat
  -- At least `2` tapes (`x` on tape `0`, `pad` on tape `1`).
  hkChk : 2 ≤ kChk
  -- Linear constant factor for padding recognition.
  cChk : Nat
  -- Constant factor is positive.
  hcChk : 1 ≤ cChk
  -- Concrete decider checking `pad = List.replicate (t |x|) false` on `(x, pad)` in linear time.
  chkTM : DetMultiTapeTM kChk
  -- Exact decision and tape/head preservation specification of `chkTM`.
  chk_spec : ∀ x pad : Word,
    let fin := runMulti chkTM x [pad] (cChk * (x.length + pad.length + 1))
    chkTM.observe fin = some (decide (pad = List.replicate (t x.length) false)) ∧
    fin.heads ⟨0, by omega⟩ = 0 ∧ fin.heads ⟨1, hkChk⟩ = 0 ∧
    fin.tapes ⟨0, by omega⟩ = initInputCell x ∧ fin.tapes ⟨1, hkChk⟩ = initInputCell pad

/-- Explicit concrete witness that `fun _ => 0` is `TimeConstructible` (using `encodePairTM` and
`checkBlankTM`), certifying `TimeConstructible` is inhabited. -/
def timeConstructible_zero : TimeConstructible (fun _ => 0) where
  kGen := 3
  hkGen := by decide
  cGen := 10
  hcGen := by decide
  genTM := remapTapesTM encodePairTM (fun i =>
    if i.val = 0 then ⟨0, by decide⟩ else if i.val = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩)
  gen_spec := by
    let f : Fin 3 → Fin 3 := fun i =>
      if i.val = 0 then ⟨0, by decide⟩ else if i.val = 1 then ⟨2, by decide⟩ else ⟨1, by decide⟩
    have hf : Function.Injective f := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp [f] at h ⊢
    let M := remapTapesTM encodePairTM f
    have hcomp : ∀ x : Word,
        M.observe (M.run x (4 * x.length + 8)) = some true ∧
        (M.run x (4 * x.length + 8)).heads ⟨1, by decide⟩ = 0 ∧
        (M.run x (4 * x.length + 8)).tapes ⟨1, by decide⟩ = initInputCell (padWord x 0) := by
      intro x
      let c0 : TMConfig 3 encodePairTM.numStates :=
        { state := encodePairTM.init, heads := fun _ => 0
          tapes := fun j => if j.val = 0 then initInputCell x else fun _ => Sym.blank }
      have hrem := remapTapesTM_iterate encodePairTM hf c0 (M.initCfg x) rfl (fun _ => rfl)
        (fun i => by fin_cases i <;> (funext pos; simp [DetMultiTapeTM.initCfg, c0, f]))
        (4 * x.length + 2 * ([] : Word).length + 8)
      have hsp := encodePairTM_spec x [] c0 rfl rfl rfl (by
        funext pos; dsimp [c0]
        by_cases hneg : pos < 0
        · rw [initInputCell_neg [] hneg]
        · have hnn : 0 ≤ pos := by omega
          have hcast : ((pos.toNat : Nat) : Int) = pos := Int.toNat_of_nonneg hnn
          rw [← hcast, initInputCell_of_ge [] (Nat.zero_le _)]) rfl
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hrem hsp
      refine ⟨?_, ?_, ?_⟩
      · unfold DetMultiTapeTM.observe DetMultiTapeTM.run
        change encodePairTM.haltOut
          (((remapTapesTM encodePairTM f).step^[4 * x.length + 8] (M.initCfg x)).state) = some true
        rw [hrem.1]; exact hsp.1
      · have h := hrem.2.1 ⟨2, by decide⟩; dsimp only [f] at h
        rw [show (⟨1, by decide⟩ : Fin 3) = f ⟨2, by decide⟩ by decide]
        exact (hrem.2.1 ⟨2, by decide⟩).trans hsp.2.1
      · rw [show (⟨1, by decide⟩ : Fin 3) = f ⟨2, by decide⟩ by decide]
        exact (hrem.2.2.1 ⟨2, by decide⟩).trans hsp.2.2.2.2
    refine ⟨fun x => ?_, fun x => ?_, fun x pos => ?_⟩
    · obtain ⟨hobs, _, _⟩ := hcomp x
      have hle : 4 * x.length + 8 ≤ 10 * (x.length + 0 + 1) := by omega
      rw [M.run_mono x hle hobs]; exact hobs
    · obtain ⟨hobs, hhd, _⟩ := hcomp x
      have hle : 4 * x.length + 8 ≤ 10 * (x.length + 0 + 1) := by omega
      rw [M.run_mono x hle hobs]; exact hhd
    · obtain ⟨hobs, _, htp⟩ := hcomp x
      have hle : 4 * x.length + 8 ≤ 10 * (x.length + 0 + 1) := by omega
      rw [M.run_mono x hle hobs, htp]
  kChk := 2
  hkChk := by decide
  cChk := 1
  hcChk := by decide
  chkTM := remapTapesTM checkBlankTM (fun _ => ⟨1, by decide⟩)
  chk_spec := by
    let f : Fin 1 → Fin 2 := fun _ => ⟨1, by decide⟩
    have hf : Function.Injective f := fun a b _ => Subsingleton.elim a b
    let M := remapTapesTM checkBlankTM f
    intro x pad
    let c0 : TMConfig 1 checkBlankTM.numStates :=
      { state := checkBlankTM.init, heads := fun _ => 0, tapes := fun _ => initInputCell pad }
    have hrem := remapTapesTM_iterate checkBlankTM hf c0 (initCfgMulti M x [pad]) rfl
      (fun _ => rfl) (fun i => by fin_cases i; funext pos; simp [initCfgMulti, f, c0]) 1
    have hsp := checkBlankTM_spec pad c0 rfl rfl rfl
    have hobs1 : M.observe (runMulti M x [pad] 1) = some (decide (pad = [])) := by
      unfold DetMultiTapeTM.observe runMulti
      change checkBlankTM.haltOut (((M.step)^[1] _).state) = _
      rw [hrem.1]; exact hsp
    have hle : 1 ≤ 1 * (x.length + pad.length + 1) := by omega
    have hmo := runMulti_mono M x [pad] hle hobs1
    have hnot0 : ∀ i : Fin 1, f i ≠ ⟨0, by decide⟩ := fun i => by fin_cases i; decide
    have h1eq : (checkBlankTM.step)^[1] c0 =
        { state := if pad = [] then ⟨1, by decide⟩ else ⟨2, by decide⟩
          heads := fun _ => 0, tapes := fun _ => initInputCell pad } := by
      rw [Function.iterate_one, step_of_haltOut_none checkBlankTM c0 rfl]
      dsimp only [checkBlankTM, c0]
      cases pad with
      | nil =>
          have hr : initInputCell [] 0 = Sym.blank := initInputCell_of_ge [] le_rfl
          simp only [↓reduceIte, hr, Move.delta, add_zero]
          congr 1; funext j; exact tape_update_self _ _
      | cons b rest =>
          have hr : initInputCell (b :: rest) 0 ≠ Sym.blank := by
            rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, initInputCell_of_lt (b :: rest) (Nat.zero_lt_succ _)]
            exact sym_ofBool_ne_blank b
          simp only [List.cons_ne_nil, ↓reduceIte, hr, Move.delta, add_zero]
          congr 1; funext j; exact tape_update_self _ _
    dsimp only; rw [hmo]
    refine ⟨hobs1, (hrem.2.2.2 ⟨0, by decide⟩ hnot0).1, ?_, ?_, ?_⟩
    · exact (hrem.2.1 ⟨0, by decide⟩).trans (by rw [h1eq])
    · exact (hrem.2.2.2 ⟨0, by decide⟩ hnot0).2.trans (by funext pos; simp [initCfgMulti])
    · exact (hrem.2.2.1 ⟨0, by decide⟩).trans (by rw [h1eq])

/-- Inductive clamping chain `clampChainAux ref c_w hcw M_inner curIsEx idx rem`: checks
`|w_i| ≤ c_w * (|refW| + 1)` across tapes `idx + 1 .. idx + rem` via `checkLenRatioTM`, halting
with `some (!curIsEx)` on the first violation or else running `M_inner`. -/
def clampChainAux {k : Nat} (ref : Fin k) (c_w : Nat) (hcw : 1 ≤ c_w)
    (M_inner : DetMultiTapeTM k) :
    (curIsEx : Bool) → (idx rem : Nat) → (idx + rem < k) → (ref.val = 0 ∨ idx + rem < ref.val) →
    DetMultiTapeTM k
  | _, _, 0, _, _ => M_inner
  | curIsEx, idx, rem + 1, hbound, href =>
      let f : Fin 2 → Fin k := fun i => if i.val = 0 then ref else ⟨idx + 1, by omega⟩
      let chk := remapTapesTM (checkLenRatioTM c_w hcw) f
      let rest := clampChainAux ref c_w hcw M_inner (!curIsEx) (idx + 1) rem (by omega)
        (by rcases href with h0 | hgt; exact Or.inl h0; exact Or.inr (by omega))
      seqBranchTM chk rest (constTM k (!curIsEx))

/-- Exact operational specification of `clampChainAux`. -/
theorem clampChainAux_spec {k : Nat} (ref : Fin k) (c_w : Nat) (hcw : 1 ≤ c_w)
    (M_inner : DetMultiTapeTM k) (refW : Word) (T_inner : Nat) :
    ∀ (rem idx : Nat) (curIsEx : Bool) (hbound : idx + rem < k)
      (href : ref.val = 0 ∨ idx + rem < ref.val)
      (ws : List Word) (_hlen : ws.length = rem)
      (c : TMConfig k (clampChainAux ref c_w hcw M_inner curIsEx idx rem hbound href).numStates),
      c.state = (clampChainAux ref c_w hcw M_inner curIsEx idx rem hbound href).init →
      c.heads ref = 0 →
      (∀ (j : Nat) (hj : j < rem), c.heads ⟨idx + 1 + j, by omega⟩ = 0) →
      c.tapes ref = initInputCell refW →
      (∀ (j : Nat) (hj : j < rem),
        c.tapes ⟨idx + 1 + j, by omega⟩ = initInputCell (ws[j]'(by omega))) →
      (let cIn : TMConfig k M_inner.numStates := { state := M_inner.init, heads := c.heads, tapes := c.tapes }
       (∀ w ∈ ws, w.length ≤ c_w * (refW.length + 1)) →
         ∃ b : Bool, M_inner.observe ((M_inner.step)^[T_inner] cIn) = some b) →
      let T_chk := (2 * c_w + 2) * (refW.length + 1) + 6
      let T_tot := rem * (T_chk + 1) + T_inner
      let M := clampChainAux ref c_w hcw M_inner curIsEx idx rem hbound href
      let cIn : TMConfig k M_inner.numStates := { state := M_inner.init, heads := c.heads, tapes := c.tapes }
      (∃ b : Bool, M.observe ((M.step)^[T_tot] c) = some b) ∧
      (M.observe ((M.step)^[T_tot] c) = some true ↔
        clampPred curIsEx (c_w * (refW.length + 1))
          (fun _ => M_inner.observe ((M_inner.step)^[T_inner] cIn) = some true) ws) := by
  intro rem; induction rem with
  | zero =>
      intro idx curIsEx hbound href ws hlen c hst _ _ _ _ htot
      cases ws with
      | cons _ _ => simp at hlen
      | nil =>
          simp only [clampChainAux, Nat.zero_mul, Nat.zero_add, clampPred]
          have hceq : c = { state := M_inner.init, heads := c.heads, tapes := c.tapes } := by
            cases c; simp only at hst; subst hst; rfl
          rw [hceq]; exact ⟨htot (by simp), Iff.rfl⟩
  | succ rem ih =>
      intro idx curIsEx hbound href ws hlen c hst hrefH hwsH hrefT hwsT htot
      cases ws with
      | nil => simp at hlen
      | cons w rest =>
          have hrest_len : rest.length = rem := by simp at hlen; omega
          let f : Fin 2 → Fin k := fun i => if i.val = 0 then ref else ⟨idx + 1, by omega⟩
          have hf : Function.Injective f := by
            intro a b h; fin_cases a <;> fin_cases b
            · rfl
            · exfalso; have hv := congrArg Fin.val h; dsimp [f] at hv; omega
            · exfalso; have hv := congrArg Fin.val h; dsimp [f] at hv; omega
            · rfl
          let chk := remapTapesTM (checkLenRatioTM c_w hcw) f
          let hbound' : (idx + 1) + rem < k := by omega
          let href' : ref.val = 0 ∨ (idx + 1) + rem < ref.val := by
            rcases href with h0 | hgt; exact Or.inl h0; exact Or.inr (by omega)
          let Mrest := clampChainAux ref c_w hcw M_inner (!curIsEx) (idx + 1) rem hbound' href'
          let T_chk := (2 * c_w + 2) * (refW.length + 1) + 6
          let T_rest := rem * (T_chk + 1) + T_inner
          let cChk : TMConfig k chk.numStates := { state := chk.init, heads := c.heads, tapes := c.tapes }
          let c2 : TMConfig 2 (checkLenRatioTM c_w hcw).numStates :=
            { state := (checkLenRatioTM c_w hcw).init, heads := fun _ => 0
              tapes := fun i => if i.val = 0 then initInputCell refW else initInputCell w }
          have hw0H : c.heads ⟨idx + 1, by omega⟩ = 0 := by simpa using hwsH 0 (Nat.zero_lt_succ rem)
          have hw0 : c.tapes ⟨idx + 1, by omega⟩ = initInputCell w := by
            simpa using hwsT 0 (Nat.zero_lt_succ rem)
          have hrem := remapTapesTM_iterate (checkLenRatioTM c_w hcw) hf c2 cChk rfl
            (fun i => by fin_cases i <;> simp [cChk, f, c2, hrefH, hw0H])
            (fun i => by fin_cases i <;> simp [cChk, f, c2, hrefT, hw0]) T_chk
          have hsp := checkLenRatioTM_spec c_w hcw refW w c2 rfl rfl rfl rfl
          dsimp only at hsp
          have hobs_chk : chk.observe ((chk.step)^[T_chk] cChk) =
              some (decide (w.length ≤ c_w * (refW.length + 1))) := by
            unfold DetMultiTapeTM.observe
            change (checkLenRatioTM c_w hcw).haltOut (((chk.step)^[T_chk] cChk).state) = _
            rw [hrem.1]; exact hsp.1
          have hEnd_heads : ((chk.step)^[T_chk] cChk).heads = c.heads := by
            funext j
            by_cases hj0 : j = ref
            · subst hj0; exact (hrem.2.1 ⟨0, by decide⟩).trans (by rw [hsp.2.1, hrefH])
            · by_cases hj1 : j = ⟨idx + 1, by omega⟩
              · subst hj1; exact (hrem.2.1 ⟨1, by decide⟩).trans (by rw [hsp.2.1, hw0H])
              · have hnot : ∀ i : Fin 2, f i ≠ j := by
                  intro i; fin_cases i; exact Ne.symm hj0; exact Ne.symm hj1
                exact (hrem.2.2.2 j hnot).1
          have hEnd_tapes : ((chk.step)^[T_chk] cChk).tapes = c.tapes := by
            funext j
            by_cases hj0 : j = ref
            · subst hj0; exact (hrem.2.2.1 ⟨0, by decide⟩).trans (hsp.2.2.1.trans hrefT.symm)
            · by_cases hj1 : j = ⟨idx + 1, by omega⟩
              · subst hj1; exact (hrem.2.2.1 ⟨1, by decide⟩).trans (hsp.2.2.2.trans hw0.symm)
              · have hnot : ∀ i : Fin 2, f i ≠ j := by
                  intro i; fin_cases i; exact Ne.symm hj0; exact Ne.symm hj1
                exact (hrem.2.2.2 j hnot).2
          have hceq : c = liftCfg1 chk Mrest (constTM k (!curIsEx)) cChk := by
            cases c; simp only [clampChainAux] at hst; subst hst; rfl
          have htot_eq : (rem + 1) * (T_chk + 1) + T_inner = T_chk + 1 + T_rest := by
            dsimp [T_rest]; ring
          by_cases hw_le : w.length ≤ c_w * (refW.length + 1)
          · have hdec : decide (w.length ≤ c_w * (refW.length + 1)) = true := decide_eq_true hw_le
            rw [hdec] at hobs_chk
            let cRest : TMConfig k Mrest.numStates :=
              { state := Mrest.init
                heads := ((chk.step)^[T_chk] cChk).heads, tapes := ((chk.step)^[T_chk] cChk).tapes }
            have hih := ih (idx + 1) (!curIsEx) hbound' href' rest hrest_len cRest rfl
              (by rw [hEnd_heads]; exact hrefH)
              (fun j hj => by
                rw [hEnd_heads]; have h := hwsH (j + 1) (by omega)
                have hfin : (⟨idx + 1 + (j + 1), by omega⟩ : Fin k) = ⟨idx + 1 + 1 + j, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hfin]; exact h)
              (by rw [hEnd_tapes]; exact hrefT)
              (fun j hj => by
                rw [hEnd_tapes]; have h := hwsT (j + 1) (by omega)
                have hfin : (⟨idx + 1 + (j + 1), by omega⟩ : Fin k) = ⟨idx + 1 + 1 + j, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [← hfin]; simpa using h)
              (fun hall => by
                have hce : ({ state := M_inner.init, heads := cRest.heads, tapes := cRest.tapes } :
                    TMConfig k M_inner.numStates) =
                    { state := M_inner.init, heads := c.heads, tapes := c.tapes } := by
                  simp [cRest, hEnd_heads, hEnd_tapes]
                rw [hce]
                exact htot (fun u hu => by
                  simp only [List.mem_cons] at hu
                  rcases hu with rfl | hu'
                  · exact hw_le
                  · exact hall u hu'))
            obtain ⟨⟨b, hb⟩, hiff⟩ := hih
            have hseq := seqBranchTM_run_of_halts chk Mrest (constTM k (!curIsEx)) cChk
              T_chk T_rest hobs_chk (by simpa only [↓reduceIte] using hb)
            dsimp only [clampChainAux]; rw [htot_eq, hceq]
            refine ⟨⟨b, hseq.1⟩, ?_⟩
            rw [hseq.1]
            have hce : ({ state := M_inner.init, heads := cRest.heads, tapes := cRest.tapes } :
                TMConfig k M_inner.numStates) =
                { state := M_inner.init, heads := c.heads, tapes := c.tapes } := by
              simp [cRest, hEnd_heads, hEnd_tapes]
            simp only [clampPred, hw_le, ↓reduceIte]; rw [← hceq, ← hce, ← hiff, hb]
          · have hdec : decide (w.length ≤ c_w * (refW.length + 1)) = false :=
              decide_eq_false hw_le
            rw [hdec] at hobs_chk
            have hseq := seqBranchTM_run_of_halts chk Mrest (constTM k (!curIsEx)) cChk
              T_chk T_rest hobs_chk (by
                simp only [Bool.false_eq_true, ↓reduceIte]
                exact (constTM_iterate (!curIsEx) _ T_rest).2)
            dsimp only [clampChainAux]; rw [htot_eq, hceq, hseq.1]
            exact ⟨⟨!curIsEx, rfl⟩, by simp [clampPred, hw_le]⟩

/-- Padded language `paddedLang L t z`: accepts iff `z = padWord x (t |x|)` and `L x = true`. -/
def paddedLang (L : Word → Bool) (t : Nat → Nat) (z : Word) : Bool :=
  match decodePair z with
  | some (x, pad) => decide (pad = List.replicate (t x.length) false) && L x
  | none => false

/-- Padding lemma for alternating time: if `L ∈ InSigmaTime m t` and `t` is `TimeConstructible`,
then `paddedLang L t ∈ InSigmaTime m id`. -/
theorem paddedLang_inSigmaTime_linear {m : Nat} {t : Nat → Nat} (ht : TimeConstructible t)
    {L : Word → Bool} (hL : InSigmaTime m t L) :
    InSigmaTime m id (paddedLang L t) := by
  obtain ⟨k, c_w, c_t, hk, hcw, hct, V, htot, hspec⟩ := hL
  have hkChk := ht.hkChk
  have hcChk := ht.hcChk
  let K := k + ht.kChk
  have hK : K = k + ht.kChk := rfl
  let fDec : Fin 3 → Fin K := fun i =>
    if i.val = 0 then ⟨0, by omega⟩ else if i.val = 1 then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
  have hfDec : Function.Injective fDec := by
    intro a b h; fin_cases a <;> fin_cases b <;>
      (try rfl) <;> (have hv := congrArg Fin.val h; dsimp [fDec] at hv; omega)
  let fChk : Fin ht.kChk → Fin K := fun i => ⟨k + i.val, by omega⟩
  have hfChk : Function.Injective fChk := fun a b h =>
    Fin.ext (by have hv := congrArg Fin.val h; dsimp [fChk] at hv; omega)
  let fV : Fin k → Fin K := fun i => if i.val = 0 then ⟨k, by omega⟩ else ⟨i.val, by omega⟩
  have hfV : Function.Injective fV := by
    intro a b h; have hv := congrArg Fin.val h; dsimp only [fV] at hv
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hv; omega
    · simp only [ha, hb, ↓reduceIte] at hv; omega
    · simp only [ha, hb, ↓reduceIte] at hv; exact Fin.ext (by omega)
  let Mdec := remapTapesTM decodePairTM fDec
  let Mchk := remapTapesTM ht.chkTM fChk
  let MV := remapTapesTM V fV
  let Mclamp := clampChainAux (k := K) ⟨k + 1, by omega⟩ c_w hcw MV true 0 m
    (by omega) (Or.inr (by dsimp; omega))
  let Mfull := seqTM Mdec (seqTM Mchk Mclamp)
  let C_t := 10 + ht.cChk + m * ((2 * c_w + 2) + 7) + c_t + 10
  have hMfull : ∀ (z : Word) (ws : List Word), ws.length = m →
      (∀ w ∈ ws, w.length ≤ c_w * (z.length + 1)) →
      (∃ b : Bool, Mfull.observe (runMulti Mfull z ws (C_t * (z.length + 1))) = some b) ∧
      (Mfull.observe (runMulti Mfull z ws (C_t * (z.length + 1))) = some true ↔
        match decodePair z with
        | some (x, pad) =>
            pad = List.replicate (t x.length) false ∧
            clampPred true (c_w * (t x.length + 1))
              (fun rest => V.observe (runMulti V x rest (c_t * (t x.length + 1))) = some true) ws
        | none => False) := by
    intro z ws hws_len _
    let Tdec := 2 * z.length + 7
    let cDec0 : TMConfig 3 decodePairTM.numStates :=
      { state := decodePairTM.init, heads := fun _ => 0
        tapes := fun i => if i.val = 0 then initInputCell z else fun _ => Sym.blank }
    have hremDec := remapTapesTM_iterate decodePairTM hfDec cDec0 (initCfgMulti Mdec z ws) rfl
      (fun _ => rfl)
      (fun i => by
        fin_cases i
        · funext pos; simp [initCfgMulti, fDec, cDec0]
        · funext pos; have hk0 : ¬ (k = 0) := by omega
          have hgn : ws[k - 1]? = none := List.getElem?_eq_none (by omega)
          simp [initCfgMulti, fDec, cDec0, hk0, hgn]
        · funext pos; have hk1 : ¬ (k + 1 = 0) := by omega
          have hgn : ws[k]? = none := List.getElem?_eq_none (by omega)
          simp [initCfgMulti, fDec, cDec0, hk1, hgn]) Tdec
    cases hdec : decodePair z with
    | none =>
        have hspDec := decodePairTM_spec_none z hdec cDec0 rfl rfl rfl
        have hobsDec : Mdec.observe ((Mdec.step)^[Tdec] (initCfgMulti Mdec z ws)) = some false := by
          unfold DetMultiTapeTM.observe
          change decodePairTM.haltOut (((Mdec.step)^[Tdec] _).state) = some false
          rw [hremDec.1]; exact hspDec
        have hseq := seqBranchTM_run_of_halts Mdec (seqTM Mchk Mclamp) (constTM K false)
          (initCfgMulti Mdec z ws) Tdec 0 hobsDec (by
            simp only [Bool.false_eq_true, ↓reduceIte]; exact (constTM_iterate false _ 0).2)
        have hseq1 : Mfull.observe (runMulti Mfull z ws (Tdec + 1 + 0)) = some false := hseq.1
        have hC10 : 10 ≤ C_t := by dsimp [C_t]; omega
        have hle : Tdec + 1 + 0 ≤ C_t * (z.length + 1) := by dsimp [Tdec]; nlinarith
        rw [runMulti_mono Mfull z ws hle hseq1, hseq1]; exact ⟨⟨false, rfl⟩, by simp⟩
    | some p =>
        rcases p with ⟨x, pad⟩
        have hz_eq : z = encodePair x pad := (decodePair_eq_some_iff z x pad).mp hdec
        have hxp_le : x.length + pad.length ≤ z.length := by rw [hz_eq, encodePair_length]; omega
        have hspDec := decodePairTM_spec_some x pad cDec0 rfl rfl (by dsimp [cDec0]; rw [hz_eq]) rfl rfl
        dsimp only at hspDec; rw [← hz_eq] at hspDec
        have hobsDec : Mdec.observe ((Mdec.step)^[Tdec] (initCfgMulti Mdec z ws)) = some true := by
          unfold DetMultiTapeTM.observe
          change decodePairTM.haltOut (((Mdec.step)^[Tdec] _).state) = some true
          rw [hremDec.1]; exact hspDec.1
        set c1 := (Mdec.step)^[Tdec] (initCfgMulti Mdec z ws)
        have hc1_hd : ∀ j : Fin K, j.val ≠ 0 → c1.heads j = 0 := by
          intro j hj0
          by_cases h1 : j = ⟨k, by omega⟩
          · subst h1; exact (hremDec.2.1 ⟨1, by decide⟩).trans hspDec.2.1
          · by_cases h2 : j = ⟨k + 1, by omega⟩
            · subst h2; exact (hremDec.2.1 ⟨2, by decide⟩).trans hspDec.2.2.1
            · have hnot : ∀ i : Fin 3, fDec i ≠ j := by
                intro i; fin_cases i
                · intro heq; exact hj0 (congrArg Fin.val heq).symm
                · exact Ne.symm h1
                · exact Ne.symm h2
              exact (hremDec.2.2.2 j hnot).1
        have hc1_tp_k : c1.tapes ⟨k, by omega⟩ = initInputCell x :=
          (hremDec.2.2.1 ⟨1, by decide⟩).trans hspDec.2.2.2.2.1
        have hc1_tp_k1 : c1.tapes ⟨k + 1, by omega⟩ = initInputCell pad :=
          (hremDec.2.2.1 ⟨2, by decide⟩).trans hspDec.2.2.2.2.2
        have hc1_tp_other : ∀ j : Fin K, j.val ≠ 0 → j.val ≠ k → j.val ≠ k + 1 →
            c1.tapes j = (initCfgMulti Mdec z ws).tapes j := by
          intro j hj0 hjk hjk1
          have hnot : ∀ i : Fin 3, fDec i ≠ j := by
            intro i; fin_cases i
            · intro heq; exact hj0 (congrArg Fin.val heq).symm
            · intro heq; exact hjk (congrArg Fin.val heq).symm
            · intro heq; exact hjk1 (congrArg Fin.val heq).symm
          exact (hremDec.2.2.2 j hnot).2
        let Tchk := ht.cChk * (x.length + pad.length + 1)
        let cChkStart : TMConfig K Mchk.numStates := { state := Mchk.init, heads := c1.heads, tapes := c1.tapes }
        have hremChk := remapTapesTM_iterate ht.chkTM hfChk (initCfgMulti ht.chkTM x [pad]) cChkStart rfl
          (fun i => by dsimp [cChkStart, fChk, initCfgMulti]; exact hc1_hd _ (by dsimp; omega))
          (fun i => by
            dsimp only [cChkStart]
            by_cases hi0 : i.val = 0
            · have hf0 : fChk i = ⟨k, by omega⟩ := Fin.ext (by dsimp [fChk]; omega)
              rw [hf0, hc1_tp_k]; funext pos; simp [initCfgMulti, hi0]
            · by_cases hi1 : i.val = 1
              · have hf1 : fChk i = ⟨k + 1, by omega⟩ := Fin.ext (by dsimp [fChk]; omega)
                rw [hf1, hc1_tp_k1]; funext pos; simp [initCfgMulti, hi0, hi1]
              · rw [hc1_tp_other (fChk i) (by dsimp [fChk]; omega) (by dsimp [fChk]; omega) (by dsimp [fChk]; omega)]
                funext pos; dsimp only [fChk]
                have hne0 : ¬ (k + i.val = 0) := by omega
                have hgn1 : ws[k + i.val - 1]? = none := List.getElem?_eq_none (by omega)
                let lpad : List Word := [pad]
                have hgn2 : lpad[i.val - 1]? = none := List.getElem?_eq_none (by dsimp [lpad]; omega)
                simp only [initCfgMulti, hi0, hne0, ↓reduceIte, hgn1]
                change Sym.blank = match lpad[i.val - 1]? with | some w => initInputCell w pos | none => Sym.blank
                rw [hgn2]) Tchk
        have hspChk := ht.chk_spec x pad; dsimp only at hspChk
        have hobsChk : Mchk.observe ((Mchk.step)^[Tchk] cChkStart) =
            some (decide (pad = List.replicate (t x.length) false)) := by
          unfold DetMultiTapeTM.observe
          change ht.chkTM.haltOut (((Mchk.step)^[Tchk] cChkStart).state) = _
          rw [hremChk.1]; exact hspChk.1
        by_cases hpad : pad = List.replicate (t x.length) false
        · rw [decide_eq_true hpad] at hobsChk
          have hpad_len : pad.length = t x.length := by rw [hpad, List.length_replicate]
          set c2 := (Mchk.step)^[Tchk] cChkStart
          have hc2_hd : ∀ j : Fin K, j.val ≠ 0 → j.val < k + 2 → c2.heads j = 0 := by
            intro j hj0 hjk
            by_cases h1 : j = ⟨k, by omega⟩
            · rw [h1]; exact (hremChk.2.1 ⟨0, by omega⟩).trans hspChk.2.1
            · by_cases h2 : j = ⟨k + 1, by omega⟩
              · rw [h2]; exact (hremChk.2.1 ⟨1, ht.hkChk⟩).trans hspChk.2.2.1
              · have hnot : ∀ i : Fin ht.kChk, fChk i ≠ j := by
                  intro i heq; have hv := congrArg Fin.val heq; dsimp [fChk] at hv
                  have hne1 : j.val ≠ k := fun h => h1 (Fin.ext h)
                  have hne2 : j.val ≠ k + 1 := fun h => h2 (Fin.ext h)
                  omega
                rw [(hremChk.2.2.2 j hnot).1]; exact hc1_hd j hj0
          have hc2_tp_k : c2.tapes ⟨k, by omega⟩ = initInputCell x :=
            (hremChk.2.2.1 ⟨0, by omega⟩).trans hspChk.2.2.2.1
          have hc2_tp_k1 : c2.tapes ⟨k + 1, by omega⟩ = initInputCell pad :=
            (hremChk.2.2.1 ⟨1, ht.hkChk⟩).trans hspChk.2.2.2.2
          have hc2_tp_w : ∀ j : Fin K, j.val ≠ 0 → j.val < k →
              c2.tapes j = (initCfgMulti Mdec z ws).tapes j := by
            intro j hj0 hjk
            have hnot : ∀ i : Fin ht.kChk, fChk i ≠ j := by
              intro i heq; have hv := congrArg Fin.val heq; dsimp [fChk] at hv; omega
            rw [(hremChk.2.2.2 j hnot).2]; exact hc1_tp_other j hj0 (by omega) (by omega)
          let cClampStart : TMConfig K Mclamp.numStates :=
            { state := Mclamp.init, heads := c2.heads, tapes := c2.tapes }
          let Tv := c_t * (t x.length + 1)
          let cVStart : TMConfig K MV.numStates :=
            { state := MV.init, heads := cClampStart.heads, tapes := cClampStart.tapes }
          have hMV_eq : MV.observe ((MV.step)^[Tv] cVStart) = V.observe (runMulti V x ws Tv) := by
            have hremV := remapTapesTM_iterate V hfV (initCfgMulti V x ws) cVStart rfl
              (fun i => by
                dsimp [cVStart, cClampStart, initCfgMulti]
                have hne0 : (fV i).val ≠ 0 := by dsimp only [fV]; split_ifs <;> (dsimp; omega)
                have hlt : (fV i).val < k + 2 := by dsimp only [fV]; split_ifs <;> (dsimp; omega)
                exact hc2_hd (fV i) hne0 hlt)
              (fun i => by
                dsimp [cVStart, cClampStart]
                by_cases hi0 : i.val = 0
                · have hf0 : fV i = ⟨k, by omega⟩ := by dsimp [fV]; simp [hi0]
                  rw [hf0, hc2_tp_k]; funext pos; simp [initCfgMulti, hi0]
                · have hfi : fV i = ⟨i.val, by omega⟩ := by dsimp [fV]; simp [hi0]
                  rw [hfi, hc2_tp_w _ hi0 i.isLt]; funext pos; simp [initCfgMulti, hi0]) Tv
            unfold DetMultiTapeTM.observe runMulti
            change V.haltOut (((MV.step)^[Tv] cVStart).state) = _
            rw [hremV.1]
          have hcl := clampChainAux_spec (k := K) ⟨k + 1, by omega⟩ c_w hcw MV pad Tv m 0 true
            (by omega) (Or.inr (by dsimp; omega)) ws hws_len cClampStart rfl
            (hc2_hd ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega))
            (fun j hj => hc2_hd ⟨0 + 1 + j, by omega⟩ (by dsimp; omega) (by dsimp; omega))
            hc2_tp_k1
            (fun j hj => by
              dsimp [cClampStart]; rw [hc2_tp_w _ (by dsimp; omega) (by dsimp; omega)]
              funext pos; have hne0 : ¬ (0 + 1 + j = 0) := by omega
              have hsub : 0 + 1 + j - 1 = j := by omega
              simp [initCfgMulti, hne0, hsub, List.getElem?_eq_getElem (by omega : j < ws.length)])
            (fun hall => by rw [hMV_eq]; rw [hpad_len] at hall; exact htot x ws hws_len hall)
          obtain ⟨⟨b, hb⟩, hiff_cl⟩ := hcl
          let Tclamp := m * ((2 * c_w + 2) * (pad.length + 1) + 6 + 1) + Tv
          have hseq2 := seqBranchTM_run_of_halts Mchk Mclamp (constTM K false) cChkStart
            Tchk Tclamp hobsChk (by simpa only [↓reduceIte] using hb)
          have hseq1 := seqBranchTM_run_of_halts Mdec (seqTM Mchk Mclamp) (constTM K false)
            (initCfgMulti Mdec z ws) Tdec (Tchk + 1 + Tclamp) hobsDec
            (by simp only [↓reduceIte]; exact hseq2.1)
          have hseq1' : Mfull.observe (runMulti Mfull z ws (Tdec + 1 + (Tchk + 1 + Tclamp))) = some b := hseq1.1
          have hle : Tdec + 1 + (Tchk + 1 + Tclamp) ≤ C_t * (z.length + 1) := by
            have h1 : Tdec + 2 ≤ 10 * (z.length + 1) := by dsimp [Tdec]; omega
            have h2 : Tchk ≤ ht.cChk * (z.length + 1) := Nat.mul_le_mul_left _ (by omega)
            have h3 : m * ((2 * c_w + 2) * (pad.length + 1) + 6 + 1) ≤
                m * ((2 * c_w + 2) + 7) * (z.length + 1) := by
              rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left m
              have : (2 * c_w + 2) * (pad.length + 1) ≤ (2 * c_w + 2) * (z.length + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              nlinarith
            have h4 : Tv ≤ c_t * (z.length + 1) := by
              dsimp [Tv]; exact Nat.mul_le_mul_left _ (by rw [← hpad_len]; omega)
            dsimp [Tclamp, C_t]; nlinarith
          rw [runMulti_mono Mfull z ws hle hseq1', hseq1']
          refine ⟨⟨b, rfl⟩, ?_⟩
          simp only [hpad, true_and]
          have hcl_iff : (some b = some true) ↔
              clampPred true (c_w * (t x.length + 1))
                (fun _ => V.observe (runMulti V x ws Tv) = some true) ws := by
            rw [← hb]; exact hiff_cl.trans (by rw [hMV_eq, hpad_len])
          rw [hcl_iff]
          exact clampPred_const_iff true (c_w * (t x.length + 1))
            (fun rest => V.observe (runMulti V x rest Tv) = some true) _ ws Iff.rfl
        · rw [decide_eq_false hpad] at hobsChk
          have hseq2 := seqBranchTM_run_of_halts Mchk Mclamp (constTM K false) cChkStart
            Tchk 0 hobsChk (by simp only [Bool.false_eq_true, ↓reduceIte]; exact (constTM_iterate false _ 0).2)
          have hseq1 := seqBranchTM_run_of_halts Mdec (seqTM Mchk Mclamp) (constTM K false)
            (initCfgMulti Mdec z ws) Tdec (Tchk + 1 + 0) hobsDec
            (by simp only [↓reduceIte]; exact hseq2.1)
          have hseq1' : Mfull.observe (runMulti Mfull z ws (Tdec + 1 + (Tchk + 1 + 0))) = some false := hseq1.1
          have hle : Tdec + 1 + (Tchk + 1 + 0) ≤ C_t * (z.length + 1) := by
            have h1 : Tdec + 2 ≤ 10 * (z.length + 1) := by dsimp [Tdec]; omega
            have h2 : Tchk ≤ ht.cChk * (z.length + 1) := Nat.mul_le_mul_left _ (by omega)
            have hC : 10 + ht.cChk ≤ C_t := by dsimp [C_t]; omega
            nlinarith
          rw [runMulti_mono Mfull z ws hle hseq1', hseq1']
          exact ⟨⟨false, rfl⟩, by simp [hpad]⟩
  refine ⟨K, c_w, C_t, by omega, hcw, by dsimp [C_t]; omega, Mfull,
    fun z ws hlen hall => (hMfull z ws hlen hall).1, fun z => ?_⟩
  unfold paddedLang; simp only [id]
  cases hdec : decodePair z with
  | none =>
      simp only [Bool.false_eq_true, false_iff]; intro hA
      exact altEval_false true m _ ((altEval_congr true m (c_w * (z.length + 1)) (fun ws hlen hall => by
        rw [(hMfull z ws hlen hall).2, hdec])).mp hA)
  | some p =>
      rcases p with ⟨x, pad⟩
      have hz_eq : z = encodePair x pad := (decodePair_eq_some_iff z x pad).mp hdec
      by_cases hpad : pad = List.replicate (t x.length) false
      · have hpad_len : pad.length = t x.length := by rw [hpad, List.length_replicate]
        have ht_le_z : t x.length ≤ z.length := by rw [hz_eq, encodePair_length, hpad_len]; omega
        simp only [hpad, decide_true, Bool.true_and, hspec x]
        rw [altEval_clampPred true m (c_w * (t x.length + 1)) (c_w * (z.length + 1))
          (Nat.mul_le_mul_left c_w (Nat.add_le_add_right ht_le_z 1))]
        refine altEval_congr true m (c_w * (z.length + 1)) (fun ws hlen hall => ?_)
        rw [(hMfull z ws hlen hall).2, hdec]; simp [hpad]
      · simp only [decide_eq_false hpad, Bool.false_and, Bool.false_eq_true, false_iff]; intro hA
        exact altEval_false true m _ ((altEval_congr true m (c_w * (z.length + 1)) (fun ws hlen hall => by
          rw [(hMfull z ws hlen hall).2, hdec]; simp [hpad])).mp hA)

/-- Unpadding lemma for deterministic time: if `paddedLang L t ∈ InDTIME u` (`u` monotone with
`u(3 * t n + 2) ≤ c_u * (t n + 1)`), `t` is `TimeConstructible`, and `∀ n, n ≤ t n`, then
`L ∈ InDTIME t`. -/
theorem unpad_inDTIME_of_padded {t : Nat → Nat} (ht : TimeConstructible t)
    (hle : ∀ n, n ≤ t n) {L : Word → Bool} (hpad : InDTIME id (paddedLang L t)) :
    InDTIME t L := by
  have hgen : ComputesWordIn ht.genTM ht.hkGen (fun x => padWord x (t x.length))
      (fun n => (2 * ht.cGen) * (t n + 1)) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x pos => ?_⟩
    · have hleT : ht.cGen * (x.length + t x.length + 1) ≤ (2 * ht.cGen) * (t x.length + 1) := by
        have := hle x.length; nlinarith
      rw [ht.genTM.run_mono x hleT (ht.gen_spec.halts_true x)]; exact ht.gen_spec.halts_true x
    · have hleT : ht.cGen * (x.length + t x.length + 1) ≤ (2 * ht.cGen) * (t x.length + 1) := by
        have := hle x.length; nlinarith
      rw [ht.genTM.run_mono x hleT (ht.gen_spec.halts_true x)]; exact ht.gen_spec.out_head x
    · have hleT : ht.cGen * (x.length + t x.length + 1) ≤ (2 * ht.cGen) * (t x.length + 1) := by
        have := hle x.length; nlinarith
      rw [ht.genTM.run_mono x hleT (ht.gen_spec.halts_true x)]; exact ht.gen_spec.out_tape x pos
  have hcomp : InDTIME t (fun x => paddedLang L t (padWord x (t x.length))) :=
    inDTIME_comp ht.hkGen (by have := ht.hcGen; omega) (by decide : 1 ≤ 3) hgen (fun x => by
      simp only [id, padWord_length]; have := hle x.length; omega) hpad
  have heq : (fun x => paddedLang L t (padWord x (t x.length))) = L := by
    funext x; unfold paddedLang; rw [decodePair_padWord]; simp
  rwa [heq] at hcomp

/-- Peeling one outer existential quantifier off `InSigmaTime (m + 1) id L` yields a language
`R_pos ∈ InPiTime m id` over `encodePair x w₁` characterizing `L`. -/
theorem peel_sigma_succ_to_pi {m : Nat} {L : Word → Bool} (hL : InSigmaTime (m + 1) id L) :
    ∃ (c_w : Nat) (_hcw : 1 ≤ c_w) (R_pos : Word → Bool),
      InPiTime m id R_pos ∧
      ∀ x : Word, L x = true ↔
        ∃ w₁ : Word, w₁.length ≤ c_w * (x.length + 1) ∧ R_pos (encodePair x w₁) = true := by
  classical
  obtain ⟨k, c_w, c_t, hk, hcw, hct, V, htot, hspec⟩ := hL
  let R_pos : Word → Bool := fun z =>
    match decodePair z with
    | some (x, w₁) =>
        decide (w₁.length ≤ c_w * (x.length + 1) ∧
          AltEval false m (c_w * (x.length + 1))
            (fun ws => V.observe (runMulti V x (w₁ :: ws) (c_t * (x.length + 1))) = some true))
    | none => false
  let K := k + 2
  have hK : K = k + 2 := rfl
  let fDec : Fin 3 → Fin K := fun i =>
    if i.val = 0 then ⟨0, by omega⟩ else if i.val = 1 then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
  have hfDec : Function.Injective fDec := by
    intro a b h; fin_cases a <;> fin_cases b <;>
      (try rfl) <;> (have hv := congrArg Fin.val h; dsimp [fDec] at hv; omega)
  let fChk1 : Fin 2 → Fin K := fun i => if i.val = 0 then ⟨k, by omega⟩ else ⟨k + 1, by omega⟩
  have hfChk1 : Function.Injective fChk1 := by
    intro a b h; fin_cases a <;> fin_cases b <;>
      (try rfl) <;> (have hv := congrArg Fin.val h; dsimp [fChk1] at hv; omega)
  let fV : Fin k → Fin K := fun i =>
    if i.val = 0 then ⟨k, by omega⟩ else if i.val = 1 then ⟨k + 1, by omega⟩ else ⟨i.val - 1, by omega⟩
  have hfV : Function.Injective fV := by
    intro a b h; have ha_lt := a.isLt; have hb_lt := b.isLt
    have hv := congrArg Fin.val h
    by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
    · exact Fin.ext (by omega)
    · by_cases hb1 : b.val = 1
      · simp [fV, ha0, hb0, hb1] at hv
      · simp [fV, ha0, hb0, hb1] at hv; omega
    · by_cases ha1 : a.val = 1
      · simp [fV, ha0, hb0, ha1] at hv
      · simp [fV, ha0, hb0, ha1] at hv; omega
    · by_cases ha1 : a.val = 1 <;> by_cases hb1 : b.val = 1 <;>
        (simp [fV, ha0, hb0, ha1, hb1] at hv; exact Fin.ext (by omega))
  let Mdec := remapTapesTM decodePairTM fDec
  let Mchk1 := remapTapesTM (checkLenRatioTM c_w hcw) fChk1
  let MV := remapTapesTM V fV
  let Mclamp := clampChainAux (k := K) ⟨k, by omega⟩ c_w hcw MV false 0 m
    (by omega) (Or.inr (by dsimp; omega))
  let Mfull := seqTM Mdec (seqTM Mchk1 Mclamp)
  let C_t := 10 + ((2 * c_w + 2) + 7) + (m * ((2 * c_w + 2) + 7) + c_t) + 10
  have hMfull : ∀ (z : Word) (ws : List Word), ws.length = m →
      (∀ w ∈ ws, w.length ≤ c_w * (z.length + 1)) →
      (∃ b : Bool, Mfull.observe (runMulti Mfull z ws (C_t * (z.length + 1))) = some b) ∧
      (Mfull.observe (runMulti Mfull z ws (C_t * (z.length + 1))) = some true ↔
        match decodePair z with
        | some (x, w₁) =>
            w₁.length ≤ c_w * (x.length + 1) ∧
            clampPred false (c_w * (x.length + 1))
              (fun rest => V.observe (runMulti V x (w₁ :: rest) (c_t * (x.length + 1))) = some true) ws
        | none => False) := by
    intro z ws hws_len _
    let Tdec := 2 * z.length + 7
    let cDec0 : TMConfig 3 decodePairTM.numStates :=
      { state := decodePairTM.init, heads := fun _ => 0
        tapes := fun i => if i.val = 0 then initInputCell z else fun _ => Sym.blank }
    have hremDec := remapTapesTM_iterate decodePairTM hfDec cDec0 (initCfgMulti Mdec z ws) rfl
      (fun _ => rfl)
      (fun i => by
        fin_cases i
        · funext pos; simp [initCfgMulti, fDec, cDec0]
        · funext pos; have hk0 : ¬ (k = 0) := by omega
          have hkn : ws[k - 1]? = none := List.getElem?_eq_none (by omega)
          simp [initCfgMulti, fDec, cDec0, hk0, hkn]
        · funext pos; have hk1 : ¬ (k + 1 = 0) := by omega
          have hkn : ws[k]? = none := List.getElem?_eq_none (by omega)
          simp [initCfgMulti, fDec, cDec0, hk1, hkn]) Tdec
    cases hdec : decodePair z with
    | none =>
        have hspDec := decodePairTM_spec_none z hdec cDec0 rfl rfl rfl
        have hobsDec : Mdec.observe ((Mdec.step)^[Tdec] (initCfgMulti Mdec z ws)) = some false := by
          unfold DetMultiTapeTM.observe
          change decodePairTM.haltOut (((Mdec.step)^[Tdec] _).state) = some false
          rw [hremDec.1]; exact hspDec
        have hseq := seqBranchTM_run_of_halts Mdec (seqTM Mchk1 Mclamp) (constTM K false)
          (initCfgMulti Mdec z ws) Tdec 0 hobsDec (by
            simp only [Bool.false_eq_true, ↓reduceIte]; exact (constTM_iterate false _ 0).2)
        have hseq1' : Mfull.observe (runMulti Mfull z ws (Tdec + 1 + 0)) = some false := hseq.1
        have hC10 : 10 ≤ C_t := by dsimp [C_t]; omega
        have hle : Tdec + 1 + 0 ≤ C_t * (z.length + 1) := by dsimp [Tdec]; nlinarith
        rw [runMulti_mono Mfull z ws hle hseq1', hseq1']; exact ⟨⟨false, rfl⟩, by simp⟩
    | some p =>
        rcases p with ⟨x, w₁⟩
        have hz_eq : z = encodePair x w₁ := (decodePair_eq_some_iff z x w₁).mp hdec
        have hx_le_z : x.length ≤ z.length := by rw [hz_eq, encodePair_length]; omega
        have hspDec := decodePairTM_spec_some x w₁ cDec0 rfl rfl (by dsimp [cDec0]; rw [hz_eq]) rfl rfl
        dsimp only at hspDec; rw [← hz_eq] at hspDec
        have hobsDec : Mdec.observe ((Mdec.step)^[Tdec] (initCfgMulti Mdec z ws)) = some true := by
          unfold DetMultiTapeTM.observe
          change decodePairTM.haltOut (((Mdec.step)^[Tdec] _).state) = some true
          rw [hremDec.1]; exact hspDec.1
        set cAD := (Mdec.step)^[Tdec] (initCfgMulti Mdec z ws)
        have hAD_hd : ∀ j : Fin K, j.val ≠ 0 → cAD.heads j = 0 := by
          intro j hj0
          by_cases h1 : j = ⟨k, by omega⟩
          · subst h1; exact (hremDec.2.1 ⟨1, by decide⟩).trans hspDec.2.1
          · by_cases h2 : j = ⟨k + 1, by omega⟩
            · subst h2; exact (hremDec.2.1 ⟨2, by decide⟩).trans hspDec.2.2.1
            · have hnot : ∀ i : Fin 3, fDec i ≠ j := by
                intro i; fin_cases i
                · intro heq; exact hj0 (congrArg Fin.val heq).symm
                · exact Ne.symm h1
                · exact Ne.symm h2
              exact (hremDec.2.2.2 j hnot).1
        have hAD_tp_k : cAD.tapes ⟨k, by omega⟩ = initInputCell x :=
          (hremDec.2.2.1 ⟨1, by decide⟩).trans hspDec.2.2.2.2.1
        have hAD_tp_k1 : cAD.tapes ⟨k + 1, by omega⟩ = initInputCell w₁ :=
          (hremDec.2.2.1 ⟨2, by decide⟩).trans hspDec.2.2.2.2.2
        have hAD_tp_w : ∀ j : Fin K, j.val ≠ 0 → j.val < k →
            cAD.tapes j = (initCfgMulti Mdec z ws).tapes j := by
          intro j hj0 hjk
          have hnot : ∀ i : Fin 3, fDec i ≠ j := by
            intro i; fin_cases i
            · intro heq; exact hj0 (congrArg Fin.val heq).symm
            · intro heq; have := congrArg Fin.val heq; dsimp [fDec] at this; omega
            · intro heq; have := congrArg Fin.val heq; dsimp [fDec] at this; omega
          exact (hremDec.2.2.2 j hnot).2
        let Tchk1 := (2 * c_w + 2) * (x.length + 1) + 6
        let cChk1Start : TMConfig K Mchk1.numStates := { state := Mchk1.init, heads := cAD.heads, tapes := cAD.tapes }
        let cChk1Raw : TMConfig 2 (checkLenRatioTM c_w hcw).numStates :=
          { state := (checkLenRatioTM c_w hcw).init, heads := fun _ => 0
            tapes := fun i => if i.val = 0 then initInputCell x else initInputCell w₁ }
        have hremChk1 := remapTapesTM_iterate (checkLenRatioTM c_w hcw) hfChk1 cChk1Raw cChk1Start rfl
          (fun i => by fin_cases i <;> exact hAD_hd _ (by dsimp [fChk1]; omega))
          (fun i => by fin_cases i <;> simp [cChk1Start, fChk1, cChk1Raw, hAD_tp_k, hAD_tp_k1]) Tchk1
        have hspChk1 := checkLenRatioTM_spec c_w hcw x w₁ cChk1Raw rfl rfl rfl rfl
        dsimp only at hspChk1
        have hobsChk1 : Mchk1.observe ((Mchk1.step)^[Tchk1] cChk1Start) =
            some (decide (w₁.length ≤ c_w * (x.length + 1))) := by
          unfold DetMultiTapeTM.observe
          change (checkLenRatioTM c_w hcw).haltOut (((Mchk1.step)^[Tchk1] _).state) = _
          rw [hremChk1.1]; exact hspChk1.1
        by_cases hw1 : w₁.length ≤ c_w * (x.length + 1)
        · rw [decide_eq_true hw1] at hobsChk1
          set cAC := (Mchk1.step)^[Tchk1] cChk1Start
          have hAC_hd : ∀ j : Fin K, j.val ≠ 0 → cAC.heads j = 0 := by
            intro j hj0
            by_cases h1 : j = ⟨k, by omega⟩
            · subst h1; exact (hremChk1.2.1 ⟨0, by decide⟩).trans (by rw [hspChk1.2.1])
            · by_cases h2 : j = ⟨k + 1, by omega⟩
              · subst h2; exact (hremChk1.2.1 ⟨1, by decide⟩).trans (by rw [hspChk1.2.1])
              · have hnot : ∀ i : Fin 2, fChk1 i ≠ j := by intro i; fin_cases i; exact Ne.symm h1; exact Ne.symm h2
                rw [(hremChk1.2.2.2 j hnot).1]; exact hAD_hd j hj0
          have hAC_tp : cAC.tapes = cAD.tapes := by
            funext j
            by_cases h1 : j = ⟨k, by omega⟩
            · subst h1; exact (hremChk1.2.2.1 ⟨0, by decide⟩).trans (hspChk1.2.2.1.trans hAD_tp_k.symm)
            · by_cases h2 : j = ⟨k + 1, by omega⟩
              · subst h2; exact (hremChk1.2.2.1 ⟨1, by decide⟩).trans (hspChk1.2.2.2.trans hAD_tp_k1.symm)
              · have hnot : ∀ i : Fin 2, fChk1 i ≠ j := by intro i; fin_cases i; exact Ne.symm h1; exact Ne.symm h2
                exact (hremChk1.2.2.2 j hnot).2
          let cClampStart : TMConfig K Mclamp.numStates :=
            { state := Mclamp.init, heads := cAC.heads, tapes := cAC.tapes }
          let Tv := c_t * (x.length + 1)
          let cVStart : TMConfig K MV.numStates :=
            { state := MV.init, heads := cClampStart.heads, tapes := cClampStart.tapes }
          have hMV_eq : MV.observe ((MV.step)^[Tv] cVStart) = V.observe (runMulti V x (w₁ :: ws) Tv) := by
            have hremV := remapTapesTM_iterate V hfV (initCfgMulti V x (w₁ :: ws)) cVStart rfl
              (fun i => by
                dsimp [cVStart, cClampStart, initCfgMulti]
                have hne0 : (fV i).val ≠ 0 := by
                  dsimp only [fV]; by_cases hi0 : i.val = 0
                  · simp only [hi0, ↓reduceIte]; dsimp; omega
                  · by_cases hi1 : i.val = 1 <;> (simp only [hi0, hi1, ↓reduceIte]; dsimp; omega)
                exact hAC_hd (fV i) hne0)
              (fun i => by
                dsimp [cVStart, cClampStart]; rw [hAC_tp]
                by_cases hi0 : i.val = 0
                · have hf0 : fV i = ⟨k, by omega⟩ := by dsimp [fV]; simp [hi0]
                  rw [hf0, hAD_tp_k]; funext pos; simp [initCfgMulti, hi0]
                · by_cases hi1 : i.val = 1
                  · have hf1 : fV i = ⟨k + 1, by omega⟩ := by dsimp [fV]; simp [hi0, hi1]
                    rw [hf1, hAD_tp_k1]; funext pos; simp [initCfgMulti, hi0, hi1]
                  · have hfi : fV i = ⟨i.val - 1, by omega⟩ := by dsimp [fV]; simp [hi0, hi1]
                    rw [hfi, hAD_tp_w _ (by dsimp; omega) (by dsimp; omega)]
                    funext pos
                    have hne1 : ¬ (i.val - 1 = 0) := by omega
                    have hsub : i.val - 1 = (i.val - 2) + 1 := by omega
                    simp only [initCfgMulti, hi0, hne1, ↓reduceIte]
                    rw [hsub, List.getElem?_cons_succ]
                    have hsub2 : (i.val - 2 + 1) - 1 = i.val - 2 := by omega
                    rw [hsub2]) Tv
            unfold DetMultiTapeTM.observe runMulti
            change V.haltOut (((MV.step)^[Tv] cVStart).state) = _
            rw [hremV.1]
          have hcl := clampChainAux_spec (k := K) ⟨k, by omega⟩ c_w hcw MV x Tv m 0 false
            (by omega) (Or.inr (by dsimp; omega)) ws hws_len cClampStart rfl
            (hAC_hd ⟨k, by omega⟩ (by dsimp; omega))
            (fun j hj => hAC_hd ⟨0 + 1 + j, by omega⟩ (by dsimp; omega))
            (by dsimp [cClampStart]; rw [hAC_tp, hAD_tp_k])
            (fun j hj => by
              dsimp [cClampStart]; rw [hAC_tp, hAD_tp_w _ (by dsimp; omega) (by dsimp; omega)]
              funext pos; have hne0 : ¬ (0 + 1 + j = 0) := by omega
              have hsub : 0 + 1 + j - 1 = j := by omega
              simp [initCfgMulti, hne0, hsub, List.getElem?_eq_getElem (by omega : j < ws.length)])
            (fun hall => by
              rw [hMV_eq]
              exact htot x (w₁ :: ws) (by simp [hws_len]) (fun u hu => by
                simp only [List.mem_cons] at hu
                rcases hu with rfl | hu'
                · exact hw1
                · exact hall u hu'))
          obtain ⟨⟨b, hb⟩, hiff_cl⟩ := hcl
          let Tclamp := m * ((2 * c_w + 2) * (x.length + 1) + 6 + 1) + Tv
          have hseq2 := seqBranchTM_run_of_halts Mchk1 Mclamp (constTM K false) cChk1Start
            Tchk1 Tclamp hobsChk1 (by simpa only [↓reduceIte] using hb)
          have hseq1 := seqBranchTM_run_of_halts Mdec (seqTM Mchk1 Mclamp) (constTM K false)
            (initCfgMulti Mdec z ws) Tdec (Tchk1 + 1 + Tclamp) hobsDec
            (by simp only [↓reduceIte]; exact hseq2.1)
          have hseq1' : Mfull.observe (runMulti Mfull z ws (Tdec + 1 + (Tchk1 + 1 + Tclamp))) = some b := hseq1.1
          have hle : Tdec + 1 + (Tchk1 + 1 + Tclamp) ≤ C_t * (z.length + 1) := by
            have h1 : Tdec + 2 ≤ 10 * (z.length + 1) := by dsimp [Tdec]; omega
            have h2 : Tchk1 ≤ ((2 * c_w + 2) + 7) * (z.length + 1) := by
              dsimp [Tchk1]; nlinarith
            have h3 : m * ((2 * c_w + 2) * (x.length + 1) + 6 + 1) ≤
                m * ((2 * c_w + 2) + 7) * (z.length + 1) := by
              rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left m
              have : (2 * c_w + 2) * (x.length + 1) ≤ (2 * c_w + 2) * (z.length + 1) :=
                Nat.mul_le_mul_left _ (by omega)
              nlinarith
            have h4 : Tv ≤ c_t * (z.length + 1) := Nat.mul_le_mul_left _ (by omega)
            dsimp [Tclamp, C_t]; nlinarith
          rw [runMulti_mono Mfull z ws hle hseq1', hseq1']
          refine ⟨⟨b, rfl⟩, ?_⟩
          simp only [hw1, true_and]
          have hcl_iff : (some b = some true) ↔
              clampPred false (c_w * (x.length + 1))
                (fun _ => V.observe (runMulti V x (w₁ :: ws) Tv) = some true) ws := by
            rw [← hb]; exact hiff_cl.trans (by rw [hMV_eq])
          rw [hcl_iff]
          exact clampPred_const_iff false (c_w * (x.length + 1))
            (fun rest => V.observe (runMulti V x (w₁ :: rest) Tv) = some true) _ ws Iff.rfl
        · rw [decide_eq_false hw1] at hobsChk1
          have hseq2 := seqBranchTM_run_of_halts Mchk1 Mclamp (constTM K false) cChk1Start
            Tchk1 0 hobsChk1 (by simp only [Bool.false_eq_true, ↓reduceIte]; exact (constTM_iterate false _ 0).2)
          have hseq1 := seqBranchTM_run_of_halts Mdec (seqTM Mchk1 Mclamp) (constTM K false)
            (initCfgMulti Mdec z ws) Tdec (Tchk1 + 1 + 0) hobsDec
            (by simp only [↓reduceIte]; exact hseq2.1)
          have hseq1' : Mfull.observe (runMulti Mfull z ws (Tdec + 1 + (Tchk1 + 1 + 0))) = some false := hseq1.1
          have hle : Tdec + 1 + (Tchk1 + 1 + 0) ≤ C_t * (z.length + 1) := by
            have h1 : Tdec + 2 ≤ 10 * (z.length + 1) := by dsimp [Tdec]; omega
            have h2 : Tchk1 ≤ ((2 * c_w + 2) + 7) * (z.length + 1) := by dsimp [Tchk1]; nlinarith
            have hC : 10 + ((2 * c_w + 2) + 7) ≤ C_t := by dsimp [C_t]; omega
            nlinarith
          rw [runMulti_mono Mfull z ws hle hseq1', hseq1']
          exact ⟨⟨false, rfl⟩, by simp [hw1]⟩
  refine ⟨c_w, hcw, R_pos, ⟨K, c_w, C_t, by omega, hcw, by dsimp [C_t]; omega, Mfull,
    fun z ws hlen hall => (hMfull z ws hlen hall).1, fun z => ?_⟩, fun x => ?_⟩
  · unfold R_pos; simp only [id]
    cases hdec : decodePair z with
    | none =>
        simp only [Bool.false_eq_true, false_iff]; intro hA
        exact altEval_false false m _ ((altEval_congr false m (c_w * (z.length + 1)) (fun ws hlen hall => by
          rw [(hMfull z ws hlen hall).2, hdec])).mp hA)
    | some p =>
        rcases p with ⟨x, w₁⟩
        have hz_eq : z = encodePair x w₁ := (decodePair_eq_some_iff z x w₁).mp hdec
        have hx_le_z : x.length ≤ z.length := by rw [hz_eq, encodePair_length]; omega
        simp only [decide_eq_true_eq]
        by_cases hw1 : w₁.length ≤ c_w * (x.length + 1)
        · simp only [hw1, true_and]
          rw [altEval_clampPred false m (c_w * (x.length + 1)) (c_w * (z.length + 1))
            (Nat.mul_le_mul_left c_w (Nat.add_le_add_right hx_le_z 1))]
          refine altEval_congr false m (c_w * (z.length + 1)) (fun ws hlen hall => ?_)
          rw [(hMfull z ws hlen hall).2, hdec]; simp [hw1]
        · simp only [hw1, false_and, false_iff]; intro hA
          exact altEval_false false m _ ((altEval_congr false m (c_w * (z.length + 1)) (fun ws hlen hall => by
            rw [(hMfull z ws hlen hall).2, hdec]; simp [hw1])).mp hA)
  · rw [hspec x]; simp only [AltEval, ↓reduceIte, id]
    apply exists_congr; intro w₁; apply and_congr_right; intro hw₁
    simp [R_pos, decodePair_encodePair, hw₁]

/-- Wrapping a deterministic decider `R ∈ InDTIME u` with `encodePairTM` gives `L ∈ InNTIME u`. -/
theorem inNTIME_of_dtime_pair_witness {c_w : Nat} (hcw : 1 ≤ c_w) {u : Nat → Nat}
    (hu_le : ∀ n, n ≤ u n) (hu_mono : Monotone u)
    (hu_lin : ∀ c : Nat, ∃ C ≥ 1, ∀ n, u (c * (n + 1)) ≤ C * (u n + 1))
    {R L : Word → Bool} (hR : InDTIME u R)
    (hL : ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ c_w * (x.length + 1) ∧ R (encodePair x w) = true) :
    InNTIME u L := by
  obtain ⟨kR, cR, hkR, hcR, MR, hMR⟩ := hR
  obtain ⟨C_u, hCu, hCu_spec⟩ := hu_lin (c_w + 3)
  let K := kR + 3
  have hK : K = kR + 3 := rfl
  let fEnc : Fin 3 → Fin K := fun i => ⟨i.val, by omega⟩
  have hfEnc : Function.Injective fEnc := fun a b h => Fin.ext (by simpa [fEnc] using congrArg Fin.val h)
  let fR : Fin kR → Fin K := fun i => if i.val = 0 then ⟨2, by omega⟩ else ⟨i.val + 2, by omega⟩
  have hfR : Function.Injective fR := by
    intro a b h; have hv := congrArg Fin.val h; dsimp only [fR] at hv
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hv; omega
    · simp only [ha, hb, ↓reduceIte] at hv; omega
    · simp only [ha, hb, ↓reduceIte] at hv; exact Fin.ext (by omega)
  let M1 := remapTapesTM encodePairTM fEnc
  let M2 := remapTapesTM MR fR
  let Mtot := seqTM M1 M2
  let C_out := (4 + 2 * c_w + 8) + 1 + cR * (C_u + 1) + 5
  have hrun_eq : ∀ (x w : Word), w.length ≤ c_w * (u x.length + 1) →
      w.length ≤ c_w * (x.length + 1) →
      Mtot.observe (runMulti Mtot x [w] (C_out * (u x.length + 1))) = some (R (encodePair x w)) := by
    intro x w _ hw
    let T1 := 4 * x.length + 2 * w.length + 8
    let T2 := cR * (u (encodePair x w).length + 1)
    let cEnc0 : TMConfig 3 encodePairTM.numStates :=
      { state := encodePairTM.init, heads := fun _ => 0
        tapes := fun i =>
          if i.val = 0 then initInputCell x else if i.val = 1 then initInputCell w else fun _ => Sym.blank }
    have hrem1 := remapTapesTM_iterate encodePairTM hfEnc cEnc0 (initCfgMulti M1 x [w]) rfl (fun _ => rfl)
      (fun i => by
        fin_cases i
        · funext pos; simp [initCfgMulti, fEnc, cEnc0]
        · funext pos; simp [initCfgMulti, fEnc, cEnc0, Nat.mod_eq_of_lt (by omega : 1 < K)]
        · funext pos; simp [initCfgMulti, fEnc, cEnc0, Nat.mod_eq_of_lt (by omega : 2 < K)]) T1
    have hsp1 := encodePairTM_spec x w cEnc0 rfl rfl rfl rfl rfl
    dsimp only at hsp1
    have hobs1 : M1.observe ((M1.step)^[T1] (initCfgMulti M1 x [w])) = some true := by
      unfold DetMultiTapeTM.observe
      change encodePairTM.haltOut (((M1.step)^[T1] _).state) = some true
      rw [hrem1.1]; exact hsp1.1
    set cEnd1 := (M1.step)^[T1] (initCfgMulti M1 x [w])
    let c2Start : TMConfig K M2.numStates := { state := M2.init, heads := cEnd1.heads, tapes := cEnd1.tapes }
    have hrem2 := remapTapesTM_iterate MR hfR (MR.initCfg (encodePair x w)) c2Start rfl
      (fun i => by
        dsimp [c2Start, fR, DetMultiTapeTM.initCfg]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceIte]; exact (hrem1.2.1 ⟨2, by decide⟩).trans hsp1.2.1
        · simp only [hi, ↓reduceIte]
          have hnot : ∀ a : Fin 3, fEnc a ≠ ⟨i.val + 2, by omega⟩ := by
            intro a h; have := congrArg Fin.val h; dsimp [fEnc] at this; omega
          exact (hrem1.2.2.2 _ hnot).1)
      (fun i => by
        dsimp [c2Start, fR, DetMultiTapeTM.initCfg]
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceIte]; exact (hrem1.2.2.1 ⟨2, by decide⟩).trans hsp1.2.2.2.2
        · simp only [hi, ↓reduceIte]
          have hnot : ∀ a : Fin 3, fEnc a ≠ ⟨i.val + 2, by omega⟩ := by
            intro a h; have := congrArg Fin.val h; dsimp [fEnc] at this; omega
          rw [(hrem1.2.2.2 _ hnot).2]; funext pos
          have hne0 : ¬ (i.val + 2 = 0) := by omega
          let lw : List Word := [w]
          have hgn : lw[i.val + 2 - 1]? = none := List.getElem?_eq_none (by dsimp [lw]; omega)
          simp only [initCfgMulti, hne0, ↓reduceIte]
          change (match lw[i.val + 2 - 1]? with | some w => initInputCell w pos | none => Sym.blank) = _
          rw [hgn]) T2
    have hobs2 : M2.observe ((M2.step)^[T2] c2Start) = some (R (encodePair x w)) := by
      unfold DetMultiTapeTM.observe; change MR.haltOut (((M2.step)^[T2] c2Start).state) = _
      rw [hrem2.1]; exact hMR (encodePair x w)
    have hseq := seqBranchTM_run_of_halts M1 M2 (constTM K false) (initCfgMulti M1 x [w]) T1 T2 hobs1
      (by simp only [↓reduceIte]; exact hobs2)
    have hseq' : Mtot.observe (runMulti Mtot x [w] (T1 + 1 + T2)) = some (R (encodePair x w)) := hseq.1
    have hlen_pair : (encodePair x w).length ≤ (c_w + 3) * (x.length + 1) := by
      rw [encodePair_length]; nlinarith
    have hu_pair : u (encodePair x w).length ≤ C_u * (u x.length + 1) :=
      le_trans (hu_mono hlen_pair) (hCu_spec x.length)
    have hx_le := hu_le x.length
    have hle : T1 + 1 + T2 ≤ C_out * (u x.length + 1) := by
      have h1 : T1 + 1 ≤ (4 + 2 * c_w + 8 + 1) * (u x.length + 1) := by dsimp [T1]; nlinarith
      have h2 : T2 ≤ cR * (C_u + 1) * (u x.length + 1) := by
        dsimp [T2]; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cR (by nlinarith)
      dsimp [C_out]; nlinarith
    rw [runMulti_mono Mtot x [w] hle hseq']; exact hseq'
  -- Guard `w.length ≤ c_w * (x.length + 1)` with `checkLenRatioTM` so `w` up to `c_w * (u |x| + 1)` is safe.
  let fCk : Fin 2 → Fin K := fun i => if i.val = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
  have hfCk : Function.Injective fCk := by
    intro a b h; have hv := congrArg Fin.val h; dsimp only [fCk] at hv
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (by omega)
    · simp only [ha, hb, ↓reduceIte] at hv; omega
    · simp only [ha, hb, ↓reduceIte] at hv; omega
    · exact Fin.ext (by omega)
  let Mck := remapTapesTM (checkLenRatioTM c_w hcw) fCk
  let Mguard := seqTM Mck Mtot
  let C_guard := (2 * c_w + 2 + 7) + C_out + 2
  have hguard : ∀ (x w : Word), w.length ≤ c_w * (u x.length + 1) →
      Mguard.observe (runMulti Mguard x [w] (C_guard * (u x.length + 1))) =
        some (decide (w.length ≤ c_w * (x.length + 1)) && R (encodePair x w)) := by
    intro x w hwu
    let Tck := (2 * c_w + 2) * (x.length + 1) + 6
    let cCk0 : TMConfig 2 (checkLenRatioTM c_w hcw).numStates :=
      { state := (checkLenRatioTM c_w hcw).init, heads := fun _ => 0
        tapes := fun i => if i.val = 0 then initInputCell x else initInputCell w }
    have hremCk := remapTapesTM_iterate (checkLenRatioTM c_w hcw) hfCk cCk0 (initCfgMulti Mck x [w]) rfl
      (fun _ => rfl) (fun i => by
        fin_cases i
        · funext pos; simp [initCfgMulti, fCk, cCk0]
        · funext pos; simp [initCfgMulti, fCk, cCk0, Nat.mod_eq_of_lt (by omega : 1 < K)]) Tck
    have hspCk := checkLenRatioTM_spec c_w hcw x w cCk0 rfl rfl rfl rfl
    dsimp only at hspCk
    have hobsCk : Mck.observe ((Mck.step)^[Tck] (initCfgMulti Mck x [w])) =
        some (decide (w.length ≤ c_w * (x.length + 1))) := by
      unfold DetMultiTapeTM.observe
      change (checkLenRatioTM c_w hcw).haltOut (((Mck.step)^[Tck] _).state) = _
      rw [hremCk.1]; exact hspCk.1
    have hx_le := hu_le x.length
    by_cases hw : w.length ≤ c_w * (x.length + 1)
    · rw [decide_eq_true hw] at hobsCk
      set cEnd := (Mck.step)^[Tck] (initCfgMulti Mck x [w])
      have hcEnd_eq : ({ state := Mtot.init, heads := cEnd.heads, tapes := cEnd.tapes } :
          TMConfig K Mtot.numStates) = initCfgMulti Mtot x [w] := by
        unfold initCfgMulti; congr 1
        · funext j
          by_cases h0 : j = ⟨0, by omega⟩
          · subst h0; exact (hremCk.2.1 ⟨0, by decide⟩).trans (by rw [hspCk.2.1])
          · by_cases h1 : j = ⟨1, by omega⟩
            · subst h1; exact (hremCk.2.1 ⟨1, by decide⟩).trans (by rw [hspCk.2.1])
            · have hnot : ∀ i : Fin 2, fCk i ≠ j := by intro i; fin_cases i; exact Ne.symm h0; exact Ne.symm h1
              exact (hremCk.2.2.2 j hnot).1
        · funext j
          by_cases h0 : j = ⟨0, by omega⟩
          · subst h0; exact (hremCk.2.2.1 ⟨0, by decide⟩).trans (by rw [hspCk.2.2.1]; funext pos; simp [initCfgMulti])
          · by_cases h1 : j = ⟨1, by omega⟩
            · subst h1; exact (hremCk.2.2.1 ⟨1, by decide⟩).trans (by rw [hspCk.2.2.2]; funext pos; simp [initCfgMulti])
            · have hnot : ∀ i : Fin 2, fCk i ≠ j := by intro i; fin_cases i; exact Ne.symm h0; exact Ne.symm h1
              exact (hremCk.2.2.2 j hnot).2
      have hseq := seqBranchTM_run_of_halts Mck Mtot (constTM K false) (initCfgMulti Mck x [w])
        Tck (C_out * (u x.length + 1)) hobsCk (by
          simp only [↓reduceIte]; rw [hcEnd_eq]; exact hrun_eq x w hwu hw)
      have hseq' : Mguard.observe (runMulti Mguard x [w] (Tck + 1 + C_out * (u x.length + 1))) =
          some (R (encodePair x w)) := hseq.1
      have hle : Tck + 1 + C_out * (u x.length + 1) ≤ C_guard * (u x.length + 1) := by
        have h1 : Tck + 1 ≤ (2 * c_w + 2 + 7) * (u x.length + 1) := by dsimp [Tck]; nlinarith
        dsimp [C_guard]; nlinarith
      rw [runMulti_mono Mguard x [w] hle hseq', hseq']; simp [hw]
    · rw [decide_eq_false hw] at hobsCk
      have hseq := seqBranchTM_run_of_halts Mck Mtot (constTM K false) (initCfgMulti Mck x [w])
        Tck 0 hobsCk (by simp only [Bool.false_eq_true, ↓reduceIte]; exact (constTM_iterate false _ 0).2)
      have hseq' : Mguard.observe (runMulti Mguard x [w] (Tck + 1 + 0)) = some false := hseq.1
      have hle : Tck + 1 + 0 ≤ C_guard * (u x.length + 1) := by
        have h1 : Tck + 1 ≤ (2 * c_w + 2 + 7) * (u x.length + 1) := by dsimp [Tck]; nlinarith
        have hC : 2 * c_w + 2 + 7 ≤ C_guard := by dsimp [C_guard]; omega
        nlinarith
      rw [runMulti_mono Mguard x [w] hle hseq', hseq']; simp [hw]
  refine inNTIME_iff_exists_verifier.mpr ⟨K, c_w, C_guard, by omega, hcw, by dsimp [C_guard]; omega, Mguard,
    fun x w hwu => ⟨_, hguard x w hwu⟩, fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨w, hw, hRw⟩
    have hwu : w.length ≤ c_w * (u x.length + 1) :=
      le_trans hw (Nat.mul_le_mul_left c_w (Nat.add_le_add_right (hu_le x.length) 1))
    refine ⟨w, hwu, ?_⟩
    rw [hguard x w hwu]; simp [hw, hRw]
  · rintro ⟨w, hwu, hacc⟩
    rw [hguard x w hwu] at hacc
    have hbool := Option.some.inj hacc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbool
    exact ⟨w, hbool.1, hbool.2⟩

/-- **Linear-Time Alternation Collapse (`dtime_eq_ntime_collapses_sigma_k_linear`):**
if `NTIME(n) ⊆ DTIME(n)`, then for every `m : Nat`, `Σ_m-TIME(n) ⊆ DTIME(n)` unconditionally. -/
theorem dtime_eq_ntime_collapses_sigma_k_linear
    (hEq : ∀ L : Word → Bool, InNTIME id L → InDTIME id L) :
    ∀ (m : Nat) (L : Word → Bool), InSigmaTime m id L → InDTIME id L := by
  intro m; induction m with
  | zero => intro L hL; exact inSigmaTime_zero_iff_inDTIME.mp hL
  | succ m ih =>
      intro L hL
      obtain ⟨c_w, hcw, R_pos, hR_pi, hL_char⟩ := peel_sigma_succ_to_pi hL
      have hR_dtime : InDTIME id R_pos := by
        have h := inDTIME_complement (ih (fun z => ! R_pos z) (inPiTime_iff_co_inSigmaTime.mp hR_pi))
        simpa only [Bool.not_not] using h
      have hL_ntime : InNTIME id L :=
        inNTIME_of_dtime_pair_witness hcw (fun _ => le_rfl) monotone_id
          (fun c => ⟨c + 1, by omega, fun n => by nlinarith⟩)
          hR_dtime hL_char
      exact hEq L hL_ntime

/-- **General Alternation Collapse (`dtime_eq_ntime_collapses_sigma_k`):**
if `NTIME(n) ⊆ DTIME(n)`, then for every `m : Nat` and every time-constructible `t ≥ id`,
`Σ_m-TIME(t) ⊆ DTIME(t)`. -/
theorem dtime_eq_ntime_collapses_sigma_k
    (hEq : ∀ L : Word → Bool, InNTIME id L → InDTIME id L)
    (m : Nat) (t : Nat → Nat) (ht : TimeConstructible t) (hle : ∀ n, n ≤ t n)
    (L : Word → Bool) (hL : InSigmaTime m t L) :
    InDTIME t L :=
  unpad_inDTIME_of_padded ht hle
    (dtime_eq_ntime_collapses_sigma_k_linear hEq m (paddedLang L t)
      (paddedLang_inSigmaTime_linear ht hL))

/-- **Padding Lift (`padding_dtime_eq_ntime_lifts`):**
if `NTIME(n) ⊆ DTIME(n)`, then `NTIME(t) ⊆ DTIME(t)` for every time-constructible `t ≥ id`. -/
theorem padding_dtime_eq_ntime_lifts
    (hEq : ∀ L : Word → Bool, InNTIME id L → InDTIME id L)
    (t : Nat → Nat) (ht : TimeConstructible t) (hle : ∀ n, n ≤ t n)
    (L : Word → Bool) (hL : InNTIME t L) :
    InDTIME t L :=
  dtime_eq_ntime_collapses_sigma_k hEq 1 t ht hle L hL

/-! ## Section 5: PPST `Σ_4` Block-Segregation Time-Speedup Interface & Theorems -/

/-- Explicit machine-compilation interface `HasPPSTSigma4Machine S` for compiling the abstract
`Σ_4` block-segregation game (`SegregatorSigma4GameWins` in `PPSTBlockComputationDAGCore`) into
an explicit `InSigmaTime 4` multi-tape verifier running in `O(u(n))` time whenever
`t(n) = O(u(n) * S.rate (t n))`. -/
structure HasPPSTSigma4Machine (S : HasPushdownSegregator) where
  -- Compiles any deterministic `k`-tape decider `M` with verified `SegregatorSigma4GameWins`
  -- equivalence into a `Σ_4` machine running in time `u`.
  compile : ∀ {k c C₀ : Nat} (_hk : 1 ≤ k) (_hc : 1 ≤ c) (_hC₀ : 1 ≤ C₀)
    (M : DetMultiTapeTM k) (L : Word → Bool) (t u : Nat → Nat),
    (∀ n, n ≤ t n) →
    (∀ n, n ≤ u n) →
    (∀ n, t n ≤ C₀ * (u n + 1) * max 1 (S.rate (t n))) →
    DecidesIn M L (fun n => c * (t n + 1)) →
    (∀ x : Word,
      let T := c * (t x.length + 1)
      let b := max 1 (S.rate T)
      let B := T / b + 1
      let sCut := if S.rate B = 0 then B else (S.constCut * (2 * k + 1) * B) / S.rate B + 1
      let sAnc := if S.rate B = 0 then B else (S.constAnc * (2 * k + 1) * B) / S.rate B + 1
      M.observe (M.run x (B * b)) = some true ↔
        SegregatorSigma4GameWins M x b B (Nat.le_max_left 1 _) (Nat.succ_pos _) sCut sAnc) →
    InSigmaTime 4 u L

/-- **PPST `Σ_4` Time-Speedup Theorem (`ppst_sigma4_time_speedup`):**
given `S : HasPushdownSegregator` and `M4 : HasPPSTSigma4Machine S`, every deterministic language
in `DTIME(t)` (`t ≥ id`) lies in `Σ_4-TIME(u)` for any `u ≥ id` satisfying
`t n ≤ C₀ * (u n + 1) * max 1 (S.rate (t n))`. The block-graph segregation and `Σ_4` game
soundness/completeness are discharged unconditionally via `blockCompGraph_is_pushdownDAG` and
`segregator_sigma4_sound_complete`. -/
theorem ppst_sigma4_time_speedup (S : HasPushdownSegregator) (M4 : HasPPSTSigma4Machine S)
    {t u : Nat → Nat} {C₀ : Nat} (hC₀ : 1 ≤ C₀)
    (ht : ∀ n, n ≤ t n) (hu : ∀ n, n ≤ u n)
    (hbound : ∀ n, t n ≤ C₀ * (u n + 1) * max 1 (S.rate (t n)))
    {L : Word → Bool} (hL : InDTIME t L) :
    InSigmaTime 4 u L := by
  obtain ⟨k, c, hk, hc, M, hM⟩ := hL
  refine M4.compile hk hc hC₀ M L t u ht hu hbound hM (fun x => ?_)
  let T := c * (t x.length + 1)
  let b := max 1 (S.rate T)
  let hb : 1 ≤ b := Nat.le_max_left 1 _
  let B := T / b + 1
  let hB : 1 ≤ B := Nat.succ_pos _
  let sCut := if S.rate B = 0 then B else (S.constCut * (2 * k + 1) * B) / S.rate B + 1
  let sAnc := if S.rate B = 0 then B else (S.constAnc * (2 * k + 1) * B) / S.rate B + 1
  have hseg : ∃ J : Finset (Fin B), IsSegregator (blockCompGraphDAG M x hb B) J sCut sAnc := by
    obtain ⟨J, hJcut, hJanc⟩ := S.segregate (blockCompGraph M x hb B)
    refine ⟨J, ?_, ?_⟩
    · dsimp only [sCut]
      by_cases hr : S.rate B = 0
      · simp only [hr, ↓reduceIte]
        exact le_trans (Finset.card_le_univ J) (by simp)
      · simp only [hr, ↓reduceIte]
        have hrpos : 0 < S.rate B := Nat.pos_of_ne_zero hr
        have hdiv := (Nat.le_div_iff_mul_le hrpos).mpr hJcut
        exact le_trans hdiv (Nat.le_succ _)
    · intro v
      dsimp only [sAnc]
      by_cases hr : S.rate B = 0
      · simp only [hr, ↓reduceIte]
        exact le_trans (Finset.card_le_univ _) (by simp)
      · simp only [hr, ↓reduceIte]
        have hrpos : 0 < S.rate B := Nat.pos_of_ne_zero hr
        have hdiv := (Nat.le_div_iff_mul_le hrpos).mpr (hJanc v)
        exact le_trans hdiv (Nat.le_succ _)
  exact segregator_sigma4_sound_complete hk M x b B hb hB sCut sAnc hseg

/-- **PPST Linear-Time `Σ_4` Speedup Corollary (`ppst_sigma4_linear_speedup`):**
whenever `t n ≤ C₀ * (n + 1) * max 1 (S.rate (t n))` (for instance `t(n) = n * logStar n`),
every language in `DTIME(t)` lies directly in `Σ_4-TIME(n)`. -/
theorem ppst_sigma4_linear_speedup (S : HasPushdownSegregator) (M4 : HasPPSTSigma4Machine S)
    {t : Nat → Nat} {C₀ : Nat} (hC₀ : 1 ≤ C₀) (ht : ∀ n, n ≤ t n)
    (hbound : ∀ n, t n ≤ C₀ * (n + 1) * max 1 (S.rate (t n)))
    {L : Word → Bool} (hL : InDTIME t L) :
    InSigmaTime 4 id L :=
  ppst_sigma4_time_speedup S M4 hC₀ ht (fun _ => le_rfl) hbound hL

end PPSTSigma4TimeSpeedupCore

end PNP

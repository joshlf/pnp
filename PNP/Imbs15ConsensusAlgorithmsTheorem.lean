/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.Ovens23SwapModelCore
import PNP.Imbs15BitwiseModelCore

/-!
# Wait-Free Consensus Algorithms from `AND/OR` and `AND/OR/XOR` Registers (Imbs 2015)

Formalization of the wait-free consensus algorithms, correctness proofs, and tight lower-bound
corollaries for:
- Damien Imbs, *"The Synchronization Power of Atomic Bitwise Operations"*,
  *19th International Conference on Principles of Distributed Systems (OPODIS 2015)*,
  LIPIcs Vol. 46, Art. 26, pp. 26:1–26:17, `doi:10.4230/LIPIcs.OPODIS.2015.26`.

## Contents

1. **Competition Indexing, `Option V` Sentinel Fix, and Bit-Width Simulation (`Section 1`):**
   - `numObjs`, `inIdx`, `regIdx`, `slotOf` (bijective mapping of non-owner processes onto bit
     indices `1 .. n - 1`).
   - `rawSentinelCounterexample`: explicit executable counterexample demonstrating why a naive
     in-band `⊥ : V` sentinel breaks agreement when a process proposes `⊥`, justifying `Option V`.
   - `ObjSimSpec`, `simDetAlgo`, and bit-width padding simulations (`padAndOrSim`, `padOrXorSim`,
     `padAndOrXorSim`, `padAndXorSim`, `orXorToAndOrXorSim`).
2. **Figure 2 `(2n - 1)`-Bit `AND/OR` Wait-Free Consensus (`Section 2`):**
   - `fig2Algo`: Figure 2 protocol using `Option V` shared registers `IN[0..n-1]` and `(2n - 1)`-bit
     `AND/OR` registers `AND_OR[0..n-2]`.
   - **Lemmas 1–3** (`fig2_validity`, `fig2_agreement`, `fig2_waitFree`), **Theorem 4**
     (`fig2_solves_waitFreeConsensus`), and **Corollary 5** (`corollary5_andOr_cn_ge` for `x ≥ 1`
     and `andOr_solves_le_half_succ` for all `x : ℕ`).
3. **Figure 3 `n`-Bit `OR/XOR`, `AND/OR/XOR`, and `AND/XOR` Consensus (`Section 3`):**
   - `fig3PolAlgo`: unified polarized protocol covering both `0`-initialized `OR/XOR` (`pol = false`)
     and `[1, ..., 1]`-initialized `AND/XOR` (`pol = true`), plus embedded `AND/OR/XOR`.
   - **Theorem 6** (`theorem6_orXor_consensus`, `theorem6_andOrXor_consensus`,
     `theorem6_andXor_consensus`) and **Corollary 7** (`corollary7_orXor_cn_ge`,
     `corollary7_andOrXor_cn_ge`, `corollary7_andXor_cn_ge`).
-/

set_option autoImplicit false

namespace PNP.Imbs15ConsensusAlgorithmsTheorem

open PNP.Ovens23SwapModelCore
open PNP.Imbs15BitwiseModelCore

/-! ## Section 1: Competition Indexing, Sentinel Counterexample, and Simulation -/

section SharedInfrastructure

/-- Total number of shared objects (`n` read/write `IN` registers + `n - 1` bitwise registers). -/
def numObjs (n : ℕ) : ℕ := n + (n - 1)

/-- Object index of process `i`'s input register `IN[i]`. -/
def inIdx {n : ℕ} (i : Fin n) : Fin (numObjs n) := ⟨i.val, by unfold numObjs; omega⟩

/-- Object index of owner `j`'s bitwise competition register `REG[j]`. -/
def regIdx {n : ℕ} (j : Fin (n - 1)) : Fin (numObjs n) := ⟨n + j.val, by unfold numObjs; omega⟩

/-- Input registers and bitwise competition registers always occupy disjoint object indices. -/
theorem inIdx_ne_regIdx {n : ℕ} (i : Fin n) (j : Fin (n - 1)) : inIdx i ≠ regIdx j := by
  intro h
  have hv : i.val = n + j.val := congrArg Fin.val h
  omega

/-- `inIdx` is injective. -/
theorem inIdx_inj {n : ℕ} {i₁ i₂ : Fin n} (h : inIdx i₁ = inIdx i₂) : i₁ = i₂ := by
  have hv := congrArg Fin.val h
  simp only [inIdx] at hv
  exact Fin.ext hv

/-- `regIdx` is injective. -/
theorem regIdx_inj {n : ℕ} {j₁ j₂ : Fin (n - 1)} (h : regIdx j₁ = regIdx j₂) : j₁ = j₂ := by
  have hv := congrArg Fin.val h
  simp only [regIdx] at hv
  exact Fin.ext (by omega)

/-- Bit slot assigned to non-owner process `i ≠ j` in competition `j` (0-indexed into `[1..n-1]`). -/
def slotOf (i j : ℕ) : ℕ := if i < j then i + 1 else i

/-- Whenever `i ≠ j`, `slotOf i j ≥ 1`. -/
theorem slotOf_pos {i j : ℕ} (hne : i ≠ j) : 1 ≤ slotOf i j := by
  unfold slotOf
  split_ifs with h <;> omega

/-- Whenever `i < n` and `j < n - 1`, `slotOf i j < n`. -/
theorem slotOf_lt' {n i j : ℕ} (hi : i < n) (hj : j < n - 1) :
    slotOf i j < n := by
  unfold slotOf
  split_ifs <;> omega

/-- Whenever `i < n`, `j < n - 1`, and `i ≠ j`, `slotOf i j < n`. -/
theorem slotOf_lt {n i j : ℕ} (hi : i < n) (hj : j < n - 1) (_hne : i ≠ j) :
    slotOf i j < n :=
  slotOf_lt' hi hj

/-- For any fixed owner `j`, `slotOf · j` is injective on `{i | i ≠ j}`. -/
theorem slotOf_inj {i₁ i₂ j : ℕ} (h1 : i₁ ≠ j) (h2 : i₂ ≠ j)
    (heq : slotOf i₁ j = slotOf i₂ j) : i₁ = i₂ := by
  unfold slotOf at heq
  split_ifs at heq with ha hb <;> omega

/-- Exhaustiveness of `slotOf · j` onto `{y | 1 ≤ y ∧ y < n}` for `j < n - 1`. -/
theorem slotOf_surj {n j y : ℕ} (_hj : j < n - 1) (hy1 : 1 ≤ y) (hyn : y < n) :
    ∃ i : Fin n, i.val ≠ j ∧ slotOf i.val j = y := by
  by_cases hyj : y ≤ j
  · refine ⟨⟨y - 1, by omega⟩, by dsimp; omega, ?_⟩
    unfold slotOf
    dsimp only
    have hlt : y - 1 < j := by omega
    simp [hlt]; omega
  · refine ⟨⟨y, hyn⟩, by dsimp; omega, ?_⟩
    unfold slotOf
    dsimp only
    have hnot : ¬ (y < j) := by omega
    simp [hnot]

/-- Competition winner status used in the inductive proofs of Figure 2 and Figure 3. -/
inductive CompStatus (n : ℕ) where
  | untouched : CompStatus n
  | ownerWon : CompStatus n
  | otherWon (challenger : Fin n) : CompStatus n
  deriving DecidableEq

/-- Counterexample demonstrating why an in-band `⊥ = 0 : ℕ` sentinel inside `V = ℕ` violates
Agreement in raw Figure 2 when `p₀` proposes `0` (`bot`) and `p₁` proposes `99`.
Running `p₀` solo (`[1, 0, 0]`) sets `AND_OR[0] := [0, 0, 0]` (`p₀` sees winner `0`, assigns
`output ← IN[0] = 0 = bot`, and falls through to `IN[1] = 0`, deciding `0`); then `p₁` solo sets
`IN[1] := 99`, applies `or([0, 1, 1])` (`p₀` still wins!), reads `IN[0] = 0 = bot`, and falls
through to `IN[1] = 99`, deciding `99 ≠ 0`. Using `Option V` fixes this soundness defect. -/
theorem rawSentinelCounterexample :
    let bot : ℕ := 0
    let in0 : ℕ := 0
    let in1_before : ℕ := bot
    let in1_after : ℕ := 99
    let p0_read_win := in0
    let p0_decision := if p0_read_win == bot then in1_before else p0_read_win
    let p1_read_win := in0
    let p1_decision := if p1_read_win == bot then in1_after else p1_read_win
    p0_decision ≠ p1_decision := by
  decide

/-- Forward simulation morphism between shared object specifications `S₁` and `S₂`. -/
structure ObjSimSpec (S₁ S₂ : ObjSpec) where
  -- State projection from `S₂.Dom` to `S₁.Dom`.
  fromDom : S₂.Dom → S₁.Dom
  -- Initial states match under projection.
  fromDom_init : fromDom S₂.init = S₁.init
  -- Operation translation from `S₁.Op` to `S₂.Op`.
  mapOp : S₁.Op → S₂.Op
  -- Response translation from `S₂.Resp` to `S₁.Resp`.
  mapResp : S₂.Resp → S₁.Resp
  -- Step-by-step transition and response commutation.
  sim_spec : ∀ (d₂ : S₂.Dom) (op₁ : S₁.Op),
    fromDom (S₂.spec d₂ (mapOp op₁)).1 = (S₁.spec (fromDom d₂) op₁).1 ∧
    mapResp (S₂.spec d₂ (mapOp op₁)).2 = (S₁.spec (fromDom d₂) op₁).2

/-- Identity simulation morphism on any `ObjSpec`. -/
def ObjSimSpec.refl (S : ObjSpec) : ObjSimSpec S S where
  fromDom := id
  fromDom_init := rfl
  mapOp := id
  mapResp := id
  sim_spec := fun _ _ => ⟨rfl, rfl⟩

/-- Compose two forward simulation morphisms `S₁ ≤ S₂ ≤ S₃`. -/
def ObjSimSpec.trans {S₁ S₂ S₃ : ObjSpec} (s₁₂ : ObjSimSpec S₁ S₂)
    (s₂₃ : ObjSimSpec S₂ S₃) : ObjSimSpec S₁ S₃ where
  fromDom := fun d₃ => s₁₂.fromDom (s₂₃.fromDom d₃)
  fromDom_init := by rw [s₂₃.fromDom_init, s₁₂.fromDom_init]
  mapOp := fun op₁ => s₂₃.mapOp (s₁₂.mapOp op₁)
  mapResp := fun r₃ => s₁₂.mapResp (s₂₃.mapResp r₃)
  sim_spec := fun d₃ op₁ => by
    have h2 := s₂₃.sim_spec d₃ (s₁₂.mapOp op₁)
    have h1 := s₁₂.sim_spec (s₂₃.fromDom d₃) op₁
    exact ⟨by rw [h2.1, h1.1], by rw [h2.2, h1.2]⟩

/-- Lift a `DetAlgo` over `obj₁` to `obj₂` along pointwise simulation morphisms `sim`. -/
def simDetAlgo {n numObj : ℕ} {obj₁ obj₂ : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (sim : ∀ o : Fin numObj, ObjSimSpec (obj₁ o) (obj₂ o))
    (A : DetAlgo n numObj obj₁ InVal OutVal) :
    DetAlgo n numObj obj₂ InVal OutVal where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => none
    | some ⟨o, op₁⟩ => some ⟨o, (sim o).mapOp op₁⟩
  stepLocal := A.stepLocal
  stepObj := fun p s o r₂ => A.stepObj p s o ((sim o).mapResp r₂)
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p s o _r₂ v h => A.stepObj_decided_mono p s o _ v h

/-- Configuration projection from `simDetAlgo sim A` back to `A`. -/
private def projSimConfig {n numObj : ℕ} {obj₁ obj₂ : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (sim : ∀ o : Fin numObj, ObjSimSpec (obj₁ o) (obj₂ o))
    (A : DetAlgo n numObj obj₁ InVal OutVal) (C₂ : DetConfig (simDetAlgo sim A)) :
    DetConfig A where
  objVal := fun o => (sim o).fromDom (C₂.objVal o)
  procState := C₂.procState

private theorem projSimConfig_init {n numObj : ℕ} {obj₁ obj₂ : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (sim : ∀ o : Fin numObj, ObjSimSpec (obj₁ o) (obj₂ o))
    (A : DetAlgo n numObj obj₁ InVal OutVal) (inp : Fin n → InVal) :
    projSimConfig sim A ((simDetAlgo sim A).initConfig inp) = A.initConfig inp := by
  apply DetConfig.ext
  · funext o; exact (sim o).fromDom_init
  · rfl

private theorem projSimConfig_step {n numObj : ℕ} {obj₁ obj₂ : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (sim : ∀ o : Fin numObj, ObjSimSpec (obj₁ o) (obj₂ o))
    (A : DetAlgo n numObj obj₁ InVal OutVal) (C₂ : DetConfig (simDetAlgo sim A)) (p : Fin n) :
    projSimConfig sim A ((simDetAlgo sim A).step C₂ p) = A.step (projSimConfig sim A C₂) p := by
  unfold projSimConfig DetAlgo.step simDetAlgo
  dsimp only
  cases hdec : A.decided (C₂.procState p) with
  | some _ => rfl
  | none =>
    cases hact : A.nextAct p (C₂.procState p) with
    | none => rfl
    | some act =>
      rcases act with ⟨o, op₁⟩
      have hs := (sim o).sim_spec (C₂.objVal o) op₁
      apply DetConfig.ext
      · funext o'
        by_cases heq : o' = o
        · subst heq; simp [hs.1]
        · simp [heq]
      · simp [hs.2]

/-- Multi-step execution projection for `simDetAlgo`. -/
theorem simDetAlgo_exec {n numObj : ℕ} {obj₁ obj₂ : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (sim : ∀ o : Fin numObj, ObjSimSpec (obj₁ o) (obj₂ o))
    (A : DetAlgo n numObj obj₁ InVal OutVal) (C₂ : DetConfig (simDetAlgo sim A))
    (α : List (Fin n)) :
    projSimConfig sim A ((simDetAlgo sim A).exec C₂ α) = A.exec (projSimConfig sim A C₂) α := by
  induction α generalizing C₂ with
  | nil => rfl
  | cons p α ih =>
    rw [DetAlgo.exec_cons, DetAlgo.exec_cons, ih, projSimConfig_step]

/-- `simDetAlgo` preserves `SolvesWaitFreeConsensus` verbatim. -/
theorem simDetAlgo_preserves_waitFreeConsensus {n numObj : ℕ} {obj₁ obj₂ : Fin numObj → ObjSpec}
    {Val : Type} (sim : ∀ o : Fin numObj, ObjSimSpec (obj₁ o) (obj₂ o))
    {A : DetAlgo n numObj obj₁ Val Val} (hsol : SolvesWaitFreeConsensus A) :
    SolvesWaitFreeConsensus (simDetAlgo sim A) where
  validity := fun inp α p v hdec => by
    change A.decided ((projSimConfig sim A
      ((simDetAlgo sim A).exec ((simDetAlgo sim A).initConfig inp) α)).procState p) = some v at hdec
    rw [simDetAlgo_exec, projSimConfig_init] at hdec
    exact hsol.validity inp α p v hdec
  agreement := fun C₂ hC₂ p q u v hp hq => by
    rcases hC₂ with ⟨inp, α, rfl⟩
    change A.decided ((projSimConfig sim A
      ((simDetAlgo sim A).exec ((simDetAlgo sim A).initConfig inp) α)).procState p) = some u at hp
    change A.decided ((projSimConfig sim A
      ((simDetAlgo sim A).exec ((simDetAlgo sim A).initConfig inp) α)).procState q) = some v at hq
    rw [simDetAlgo_exec, projSimConfig_init] at hp hq
    exact hsol.agreement _ (A.reachable_exec (A.reachable_init inp) α) p q u v hp hq
  waitFree := fun inp sched p hinf => by
    obtain ⟨t, ht⟩ := hsol.waitFree inp sched p hinf
    refine ⟨t, ?_⟩
    change (A.decided ((projSimConfig sim A
      ((simDetAlgo sim A).exec ((simDetAlgo sim A).initConfig inp) (schedPrefix sched t))).procState p)).isSome = true
    rw [simDetAlgo_exec, projSimConfig_init]
    exact ht

/-- Extend an `x`-bit initialization vector from width `w ≤ x` by padding unused bits with `pad`. -/
def padInit {w x : ℕ} (init : Fin w → Bool) (pad : Bool) : Fin x → Bool :=
  fun b => if hb : b.val < w then init ⟨b.val, hb⟩ else pad

/-- Pad a `w`-bit `AND/OR` register to width `x` (`w ≤ x`). -/
def padAndOrSim {w x : ℕ} (h : w ≤ x) (init : Fin w → Bool) :
    ObjSimSpec (AndOrRegSpec w init) (AndOrRegSpec x (padInit init false)) where
  fromDom := fun d₂ b => d₂ (Fin.castLE h b)
  fromDom_init := by
    funext b
    simp [AndOrRegSpec, padInit, b.isLt]
  mapOp
    | .and m => .and (padInit m true)
    | .or m => .or (padInit m false)
    | .read => .read
  mapResp := Option.map (fun d₂ b => d₂ (Fin.castLE h b))
  sim_spec := fun d₂ op₁ => by
    cases op₁ with
    | and m =>
      refine ⟨?_, rfl⟩
      funext b
      simp [AndOrRegSpec, applyBitVec, applyBit, padInit, b.isLt]
    | or m =>
      refine ⟨?_, rfl⟩
      funext b
      simp [AndOrRegSpec, applyBitVec, applyBit, padInit, b.isLt]
    | read =>
      exact ⟨rfl, rfl⟩

/-- Pad a `w`-bit `OR/XOR` register to width `x` (`w ≤ x`). -/
def padOrXorSim {w x : ℕ} (h : w ≤ x) (init : Fin w → Bool) :
    ObjSimSpec (OrXorRegSpec w init) (OrXorRegSpec x (padInit init false)) where
  fromDom := fun d₂ b => d₂ (Fin.castLE h b)
  fromDom_init := by
    funext b
    simp [OrXorRegSpec, padInit, b.isLt]
  mapOp
    | .or m => .or (padInit m false)
    | .xor m => .xor (padInit m false)
    | .read => .read
  mapResp := Option.map (fun d₂ b => d₂ (Fin.castLE h b))
  sim_spec := fun d₂ op₁ => by
    cases op₁ with
    | or m =>
      refine ⟨?_, rfl⟩
      funext b
      simp [OrXorRegSpec, applyBitVec, applyBit, padInit, b.isLt]
    | xor m =>
      refine ⟨?_, rfl⟩
      funext b
      simp [OrXorRegSpec, applyBitVec, applyBit, padInit, b.isLt]
    | read =>
      exact ⟨rfl, rfl⟩

/-- Pad a `w`-bit `AND/XOR` register to width `x` (`w ≤ x`). -/
def padAndXorSim {w x : ℕ} (h : w ≤ x) (init : Fin w → Bool) :
    ObjSimSpec (AndXorRegSpec w init) (AndXorRegSpec x (padInit init true)) where
  fromDom := fun d₂ b => d₂ (Fin.castLE h b)
  fromDom_init := by
    funext b
    simp [AndXorRegSpec, padInit, b.isLt]
  mapOp
    | .and m => .and (padInit m true)
    | .xor m => .xor (padInit m false)
    | .read => .read
  mapResp := Option.map (fun d₂ b => d₂ (Fin.castLE h b))
  sim_spec := fun d₂ op₁ => by
    cases op₁ with
    | and m =>
      refine ⟨?_, rfl⟩
      funext b
      simp [AndXorRegSpec, applyBitVec, applyBit, padInit, b.isLt]
    | xor m =>
      refine ⟨?_, rfl⟩
      funext b
      simp [AndXorRegSpec, applyBitVec, applyBit, padInit, b.isLt]
    | read =>
      exact ⟨rfl, rfl⟩

/-- Embed an `x`-bit `OR/XOR` register into an `x`-bit `AND/OR/XOR` register. -/
def orXorToAndOrXorSim (x : ℕ) (init : Fin x → Bool) :
    ObjSimSpec (OrXorRegSpec x init) (AndOrXorRegSpec x init) where
  fromDom := id
  fromDom_init := rfl
  mapOp
    | .or m => .or m
    | .xor m => .xor m
    | .read => .read
  mapResp := id
  sim_spec := fun d₂ op₁ => by
    cases op₁ <;> exact ⟨rfl, rfl⟩

end SharedInfrastructure

/-! ## Section 2: Figure 2 `(2n - 1)`-Bit `AND/OR` Wait-Free Consensus -/

section Figure2AndOrAlgorithm

/-- Initial array of a `(2n - 1)`-bit `AND/OR` register in Figure 2: bits `0 .. n - 1` start at
`true` (`1`) and bits `n .. 2n - 2` start at `false` (`0`). -/
def fig2InitBits (n : ℕ) : Fin (2 * n - 1) → Bool :=
  fun b => decide (b.val < n)

/-- Owner `and()` mask in Figure 2: zeroes bits `0 .. n - 1` and keeps bits `n .. 2n - 2` at `1`. -/
def fig2AndMask (n : ℕ) : Fin (2 * n - 1) → Bool :=
  fun b => decide (n ≤ b.val)

/-- Non-owner `or()` mask for process `i ≠ j` in competition `j` of Figure 2: sets both
`slotOf i j` and `n + slotOf i j - 1` to `true` (`1`). -/
def fig2OrMask (n i j : ℕ) : Fin (2 * n - 1) → Bool :=
  fun b => decide (b.val = slotOf i j) || decide (b.val = n + slotOf i j - 1)

/-- Winner test at lines (25)–(26) of Figure 2: `arr[0] = false` and no `x ∈ [1..n-1]` has
`arr[x] = false ∧ arr[n + x - 1] = true`. -/
def fig2Won (n : ℕ) (hn : 1 ≤ n) (arr : Fin (2 * n - 1) → Bool) : Bool :=
  decide (arr ⟨0, by omega⟩ = false ∧
    ∀ x : Fin n, 1 ≤ x.val →
      ¬ (arr ⟨x.val, by omega⟩ = false ∧ arr ⟨n + x.val - 1, by omega⟩ = true))

/-- Shared objects for Figure 2: `n` read/write registers `IN[0..n-1]` of type `Option V`
(`none = ⊥`), followed by `n - 1` `(2n - 1)`-bit `AND/OR` registers. -/
def fig2Obj (n : ℕ) (V : Type) (o : Fin (numObjs n)) : ObjSpec :=
  if o.val < n then rwRegSpec (Option V) none
  else AndOrRegSpec (2 * n - 1) (fig2InitBits n)

/-- Every object in `fig2Obj n V` belongs to `BitwiseSystem andOrAllowed (2 * n - 1)`. -/
theorem fig2Obj_bitwiseSystem (n : ℕ) (V : Type) :
    BitwiseSystem andOrAllowed (2 * n - 1) (fig2Obj n V) := by
  intro o
  unfold fig2Obj
  split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option V) none
  · right; exact ⟨andOrRegSpecView (2 * n - 1) (fig2InitBits n)⟩

/-- Local control phase of a process executing Figure 2. -/
inductive Fig2Phase (V : Type) where
  | writeIn : Fig2Phase V
  | doAnd : Fig2Phase V
  | doOr (j : ℕ) : Fig2Phase V
  | readAndOr (j : ℕ) (out : Option V) : Fig2Phase V
  | readWinIn (j : ℕ) (out : Option V) : Fig2Phase V
  | readLastIn : Fig2Phase V
  | done (v : V) : Fig2Phase V

/-- Local process state of Figure 2 storing the process input `input` and current `phase`. -/
structure Fig2State (V : Type) where
  -- Initial proposal of the process.
  input : V
  -- Current control location in Figure 2.
  phase : Fig2Phase V

/-- Monotonic step rank of a `Fig2Phase`, bounded by `3 * n + 2`. -/
def fig2Rank {V : Type} (n : ℕ) : Fig2Phase V → ℕ
  | .writeIn => 0
  | .doAnd => 1
  | .doOr j => 2 + j
  | .readAndOr j _ => (n + 2) + 2 * j
  | .readWinIn j _ => (n + 2) + 2 * j + 1
  | .readLastIn => 3 * n + 1
  | .done _ => 3 * n + 2

private theorem objEq_spec {S S' : ObjSpec} (heq : S = S') (d : S.Dom) (op : S'.Op) :
    cast (congrArg ObjSpec.Dom heq)
      ((S.spec d (cast (congrArg ObjSpec.Op heq.symm) op)).1) =
      (S'.spec (cast (congrArg ObjSpec.Dom heq) d) op).1 ∧
    cast (congrArg ObjSpec.Resp heq)
      ((S.spec d (cast (congrArg ObjSpec.Op heq.symm) op)).2) =
      (S'.spec (cast (congrArg ObjSpec.Dom heq) d) op).2 := by
  subst heq; exact ⟨rfl, rfl⟩

private theorem fig2Obj_in_eq {n : ℕ} {V : Type} (i : Fin n) :
    fig2Obj n V (inIdx i) = rwRegSpec (Option V) none := by
  unfold fig2Obj inIdx
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

private theorem fig2Obj_reg_eq {n : ℕ} {V : Type} (j : Fin (n - 1)) :
    fig2Obj n V (regIdx j) = AndOrRegSpec (2 * n - 1) (fig2InitBits n) := by
  unfold fig2Obj regIdx
  split_ifs with h
  · dsimp at h; omega
  · rfl

private theorem fig2Obj_eq_of_lt {n : ℕ} {V : Type} {o : Fin (numObjs n)} (ho : o.val < n) :
    fig2Obj n V o = rwRegSpec (Option V) none := by
  unfold fig2Obj; split_ifs; rfl

private theorem fig2Obj_eq_of_not_lt {n : ℕ} {V : Type} {o : Fin (numObjs n)} (ho : ¬ o.val < n) :
    fig2Obj n V o = AndOrRegSpec (2 * n - 1) (fig2InitBits n) := by
  unfold fig2Obj; split_ifs; rfl

private def fig2MkInOp {n : ℕ} {V : Type} (i : Fin n) (op : RegOp (Option V)) :
    (fig2Obj n V (inIdx i)).Op :=
  cast (congrArg ObjSpec.Op (fig2Obj_in_eq i).symm) op

private def fig2MkRegOp {n : ℕ} {V : Type} (j : Fin (n - 1)) (op : AndOrOp (2 * n - 1)) :
    (fig2Obj n V (regIdx j)).Op :=
  cast (congrArg ObjSpec.Op (fig2Obj_reg_eq j).symm) op

private def fig2AsInResp {n : ℕ} {V : Type} {o : Fin (numObjs n)} (ho : o.val < n)
    (resp : (fig2Obj n V o).Resp) : Option (Option V) :=
  cast (congrArg ObjSpec.Resp (fig2Obj_eq_of_lt ho)) resp

private def fig2AsRegResp {n : ℕ} {V : Type} {o : Fin (numObjs n)} (ho : ¬ o.val < n)
    (resp : (fig2Obj n V o).Resp) : Option (Fin (2 * n - 1) → Bool) :=
  cast (congrArg ObjSpec.Resp (fig2Obj_eq_of_not_lt ho)) resp

private def fig2GetIn {n : ℕ} {V : Type} (objVal : (o : Fin (numObjs n)) → (fig2Obj n V o).Dom)
    (i : Fin n) : Option V :=
  cast (congrArg ObjSpec.Dom (fig2Obj_in_eq i)) (objVal (inIdx i))

private def fig2GetReg {n : ℕ} {V : Type} (objVal : (o : Fin (numObjs n)) → (fig2Obj n V o).Dom)
    (j : Fin (n - 1)) : Fin (2 * n - 1) → Bool :=
  cast (congrArg ObjSpec.Dom (fig2Obj_reg_eq j)) (objVal (regIdx j))

/-- Wait-free `n`-process consensus algorithm of Figure 2 using `IN[0..n-1]` (`Option V`) and
`(2n - 1)`-bit `AND/OR` registers `AND_OR[0..n-2]`. -/
def fig2Algo {n : ℕ} (hn : 1 ≤ n) (V : Type) :
    DetAlgo n (numObjs n) (fig2Obj n V) V V where
  State := Fig2State V
  initState := fun _ v => ⟨v, .writeIn⟩
  decided := fun s => match s.phase with | .done v => some v | _ => none
  nextAct := fun i s =>
    match s.phase with
    | .writeIn => some ⟨inIdx i, fig2MkInOp i (.write (some s.input))⟩
    | .doAnd =>
      if hi : i.val < n - 1 then
        some ⟨regIdx ⟨i.val, hi⟩, fig2MkRegOp ⟨i.val, hi⟩ (.and (fig2AndMask n))⟩
      else none
    | .doOr j =>
      if hj : j < n - 1 then
        if j = i.val then none
        else some ⟨regIdx ⟨j, hj⟩, fig2MkRegOp ⟨j, hj⟩ (.or (fig2OrMask n i.val j))⟩
      else none
    | .readAndOr j _ =>
      if hj : j < n - 1 then
        some ⟨regIdx ⟨j, hj⟩, fig2MkRegOp ⟨j, hj⟩ .read⟩
      else none
    | .readWinIn j _ =>
      if hj : j < n - 1 then
        some ⟨inIdx ⟨j, by omega⟩, fig2MkInOp ⟨j, by omega⟩ .read⟩
      else none
    | .readLastIn => some ⟨inIdx ⟨n - 1, by omega⟩, fig2MkInOp ⟨n - 1, by omega⟩ .read⟩
    | .done _ => none
  stepLocal := fun _ s =>
    match s.phase with
    | .doAnd => { s with phase := .doOr 0 }
    | .doOr j => if j < n - 1 then { s with phase := .doOr (j + 1) } else { s with phase := .readAndOr 0 none }
    | .readAndOr _ out =>
      match out with
      | some v => { s with phase := .done v }
      | none => { s with phase := .readLastIn }
    | _ => s
  stepObj := fun i s o resp =>
    match s.phase with
    | .writeIn => { s with phase := if i.val < n - 1 then .doAnd else .doOr 0 }
    | .doAnd => { s with phase := .doOr 0 }
    | .doOr j => { s with phase := .doOr (j + 1) }
    | .readAndOr j out =>
      if ho : o.val < n then { s with phase := .readAndOr (j + 1) out }
      else
        match fig2AsRegResp ho resp with
        | some arr =>
          if fig2Won n hn arr then { s with phase := .readWinIn j out }
          else { s with phase := .readAndOr (j + 1) out }
        | none => { s with phase := .readAndOr (j + 1) out }
    | .readWinIn j out =>
      if ho : o.val < n then
        match fig2AsInResp ho resp with
        | some (some w) => { s with phase := .readAndOr (j + 1) (some w) }
        | _ => { s with phase := .readAndOr (j + 1) out }
      else { s with phase := .readAndOr (j + 1) out }
    | .readLastIn =>
      if ho : o.val < n then
        match fig2AsInResp ho resp with
        | some (some w) => { s with phase := .done w }
        | _ => { s with phase := .done s.input }
      else { s with phase := .done s.input }
    | .done _ => s
  stepLocal_decided_mono := fun _ s v h => by
    cases hp : s.phase <;> simp [hp] at h ⊢; exact h
  stepObj_decided_mono := fun _ s _ _ v h => by
    cases hp : s.phase <;> simp [hp] at h ⊢; exact h

private theorem fig2MkInOp_spec {n : ℕ} {V : Type} (i : Fin n) (op : RegOp (Option V))
    (d : (fig2Obj n V (inIdx i)).Dom) :
    cast (congrArg ObjSpec.Dom (fig2Obj_in_eq i))
      (((fig2Obj n V (inIdx i)).spec d (fig2MkInOp i op)).1) =
      ((rwRegSpec (Option V) none).spec
        (cast (congrArg ObjSpec.Dom (fig2Obj_in_eq i)) d) op).1 ∧
    fig2AsInResp (by unfold inIdx; exact i.isLt)
      (((fig2Obj n V (inIdx i)).spec d (fig2MkInOp i op)).2) =
      ((rwRegSpec (Option V) none).spec
        (cast (congrArg ObjSpec.Dom (fig2Obj_in_eq i)) d) op).2 :=
  objEq_spec (fig2Obj_in_eq i) d op

private theorem fig2MkRegOp_spec {n : ℕ} {V : Type} (j : Fin (n - 1)) (op : AndOrOp (2 * n - 1))
    (d : (fig2Obj n V (regIdx j)).Dom) :
    cast (congrArg ObjSpec.Dom (fig2Obj_reg_eq j))
      (((fig2Obj n V (regIdx j)).spec d (fig2MkRegOp j op)).1) =
      ((AndOrRegSpec (2 * n - 1) (fig2InitBits n)).spec
        (cast (congrArg ObjSpec.Dom (fig2Obj_reg_eq j)) d) op).1 ∧
    fig2AsRegResp (by unfold regIdx; dsimp; omega)
      (((fig2Obj n V (regIdx j)).spec d (fig2MkRegOp j op)).2) =
      ((AndOrRegSpec (2 * n - 1) (fig2InitBits n)).spec
        (cast (congrArg ObjSpec.Dom (fig2Obj_reg_eq j)) d) op).2 :=
  objEq_spec (fig2Obj_reg_eq j) d op

private theorem fig2GetIn_init {n : ℕ} {hn : 1 ≤ n} {V : Type} (inp : Fin n → V) (i : Fin n) :
    fig2GetIn ((fig2Algo hn V).initConfig inp).objVal i = none := by
  unfold fig2GetIn DetAlgo.initConfig fig2Algo
  have h1 : fig2Obj n V (inIdx i) = rwRegSpec (Option V) none := fig2Obj_in_eq i
  change cast (congrArg ObjSpec.Dom (fig2Obj_in_eq i)) (fig2Obj n V (inIdx i)).init = none
  generalize fig2Obj_in_eq i = eq
  revert eq
  rw [h1]
  intro eq
  rfl

private theorem fig2GetReg_init {n : ℕ} {hn : 1 ≤ n} {V : Type} (inp : Fin n → V)
    (j : Fin (n - 1)) :
    fig2GetReg ((fig2Algo hn V).initConfig inp).objVal j = fig2InitBits n := by
  unfold fig2GetReg DetAlgo.initConfig fig2Algo
  have h1 : fig2Obj n V (regIdx j) = AndOrRegSpec (2 * n - 1) (fig2InitBits n) := fig2Obj_reg_eq j
  change cast (congrArg ObjSpec.Dom (fig2Obj_reg_eq j)) (fig2Obj n V (regIdx j)).init =
    fig2InitBits n
  generalize fig2Obj_reg_eq j = eq
  revert eq
  rw [h1]
  intro eq
  rfl

private theorem fig2_step_writeIn {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig2Algo hn V)) {r : Fin n} (hr : (C.procState r).phase = .writeIn) :
    ((fig2Algo hn V).step C r).procState r =
      { (C.procState r) with phase := if r.val < n - 1 then .doAnd else .doOr 0 } ∧
    fig2GetIn ((fig2Algo hn V).step C r).objVal r = some (C.procState r).input ∧
    (∀ i : Fin n, i ≠ r → fig2GetIn ((fig2Algo hn V).step C r).objVal i = fig2GetIn C.objVal i) ∧
    (∀ j : Fin (n - 1), fig2GetReg ((fig2Algo hn V).step C r).objVal j = fig2GetReg C.objVal j) := by
  unfold DetAlgo.step fig2Algo
  simp only [hr]
  refine ⟨by simp [Function.update], ?_, ?_, ?_⟩
  · unfold fig2GetIn
    simp only [↓reduceDIte]
    have hs := (fig2MkInOp_spec r (.write (some (C.procState r).input)) (C.objVal (inIdx r))).1
    exact hs
  · intro i hir
    unfold fig2GetIn
    have hne : inIdx i ≠ inIdx r := fun h => hir (inIdx_inj h)
    simp [hne]
  · intro j
    unfold fig2GetReg
    have hne : regIdx j ≠ inIdx r := (inIdx_ne_regIdx r j).symm
    simp [hne]

private theorem fig2_step_doAnd {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig2Algo hn V)) {r : Fin n} (hr : (C.procState r).phase = .doAnd)
    (hlt : r.val < n - 1) :
    ((fig2Algo hn V).step C r).procState r = { (C.procState r) with phase := .doOr 0 } ∧
    fig2GetReg ((fig2Algo hn V).step C r).objVal ⟨r.val, hlt⟩ =
      applyBitVec .and (fig2GetReg C.objVal ⟨r.val, hlt⟩) (fig2AndMask n) ∧
    (∀ j : Fin (n - 1), j.val ≠ r.val →
      fig2GetReg ((fig2Algo hn V).step C r).objVal j = fig2GetReg C.objVal j) ∧
    (∀ i : Fin n, fig2GetIn ((fig2Algo hn V).step C r).objVal i = fig2GetIn C.objVal i) := by
  unfold DetAlgo.step fig2Algo
  simp only [hr, hlt, ↓reduceDIte]
  refine ⟨by simp [Function.update], ?_, ?_, ?_⟩
  · unfold fig2GetReg
    simp only [↓reduceDIte]
    exact (fig2MkRegOp_spec ⟨r.val, hlt⟩ (.and (fig2AndMask n)) (C.objVal _)).1
  · intro j hjr
    unfold fig2GetReg
    have hne : regIdx j ≠ regIdx ⟨r.val, hlt⟩ := fun h => hjr (by have := regIdx_inj h; simp [this])
    simp [hne]
  · intro i
    unfold fig2GetIn
    have hne : inIdx i ≠ regIdx ⟨r.val, hlt⟩ := inIdx_ne_regIdx i ⟨r.val, hlt⟩
    simp [hne]

private theorem fig2_step_doOr {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig2Algo hn V)) {r : Fin n} {j : ℕ} (hr : (C.procState r).phase = .doOr j)
    (hj : j < n - 1) (hjr : j ≠ r.val) :
    ((fig2Algo hn V).step C r).procState r = { (C.procState r) with phase := .doOr (j + 1) } ∧
    fig2GetReg ((fig2Algo hn V).step C r).objVal ⟨j, hj⟩ =
      applyBitVec .or (fig2GetReg C.objVal ⟨j, hj⟩) (fig2OrMask n r.val j) ∧
    (∀ j' : Fin (n - 1), j'.val ≠ j →
      fig2GetReg ((fig2Algo hn V).step C r).objVal j' = fig2GetReg C.objVal j') ∧
    (∀ i : Fin n, fig2GetIn ((fig2Algo hn V).step C r).objVal i = fig2GetIn C.objVal i) := by
  unfold DetAlgo.step fig2Algo
  simp only [hr, hj, ↓reduceDIte, hjr, ↓reduceIte]
  refine ⟨by simp [Function.update], ?_, ?_, ?_⟩
  · unfold fig2GetReg
    simp only [↓reduceDIte]
    exact (fig2MkRegOp_spec ⟨j, hj⟩ (.or (fig2OrMask n r.val j)) (C.objVal _)).1
  · intro j' hj'
    unfold fig2GetReg
    have hne : regIdx j' ≠ regIdx ⟨j, hj⟩ := fun h => hj' (by have := regIdx_inj h; simp [this])
    simp [hne]
  · intro i
    unfold fig2GetIn
    have hne : inIdx i ≠ regIdx ⟨j, hj⟩ := inIdx_ne_regIdx i ⟨j, hj⟩
    simp [hne]

private theorem fig2_step_readAndOr {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig2Algo hn V)) {r : Fin n} {j : ℕ} {out : Option V}
    (hr : (C.procState r).phase = .readAndOr j out) (hj : j < n - 1) :
    ((fig2Algo hn V).step C r).objVal = C.objVal ∧
    ((fig2Algo hn V).step C r).procState r =
      if fig2Won n hn (fig2GetReg C.objVal ⟨j, hj⟩) then
        { (C.procState r) with phase := .readWinIn j out }
      else { (C.procState r) with phase := .readAndOr (j + 1) out } := by
  unfold DetAlgo.step fig2Algo
  simp only [hr, hj, ↓reduceDIte]
  constructor
  · funext o
    by_cases ho : o = regIdx ⟨j, hj⟩
    · subst ho
      simp only [↓reduceDIte]
      have hspec := (fig2MkRegOp_spec ⟨j, hj⟩ .read (C.objVal (regIdx ⟨j, hj⟩))).1
      have hid : ((AndOrRegSpec (2 * n - 1) (fig2InitBits n)).spec
          (fig2GetReg C.objVal ⟨j, hj⟩) .read).1 = fig2GetReg C.objVal ⟨j, hj⟩ := rfl
      change _ = C.objVal (regIdx ⟨j, hj⟩)
      have hcast : ∀ {α β : Type} (h : α = β) (x y : α), cast h x = cast h y → x = y := by
        intro α β h x y hxy; subst h; exact hxy
      exact hcast (congrArg ObjSpec.Dom (fig2Obj_reg_eq ⟨j, hj⟩)) _ _ (hspec.trans hid)
    · simp [ho]
  · have hnot : ¬ (regIdx ⟨j, hj⟩).val < n := by unfold regIdx; dsimp; omega
    have hresp := (fig2MkRegOp_spec ⟨j, hj⟩ .read (C.objVal (regIdx ⟨j, hj⟩))).2
    have hcast_r : fig2AsRegResp hnot
        ((fig2Obj n V (regIdx ⟨j, hj⟩)).spec (C.objVal (regIdx ⟨j, hj⟩))
          (fig2MkRegOp ⟨j, hj⟩ .read)).2 = some (fig2GetReg C.objVal ⟨j, hj⟩) := by
      rw [hresp]; rfl
    simp only [Function.update_self, hnot, ↓reduceDIte]
    rw [hcast_r]

private theorem fig2_step_readWinIn {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig2Algo hn V)) {r : Fin n} {j : ℕ} {out : Option V}
    (hr : (C.procState r).phase = .readWinIn j out) (hj : j < n - 1) :
    ((fig2Algo hn V).step C r).objVal = C.objVal ∧
    ((fig2Algo hn V).step C r).procState r =
      match fig2GetIn C.objVal ⟨j, by omega⟩ with
      | some w => { (C.procState r) with phase := .readAndOr (j + 1) (some w) }
      | none => { (C.procState r) with phase := .readAndOr (j + 1) out } := by
  unfold DetAlgo.step fig2Algo
  simp only [hr, hj, ↓reduceDIte]
  constructor
  · funext o
    by_cases ho : o = inIdx ⟨j, by omega⟩
    · subst ho
      simp only [↓reduceDIte]
      have hspec := (fig2MkInOp_spec (V := V) ⟨j, by omega⟩ .read (C.objVal _)).1
      have hid : ((rwRegSpec (Option V) none).spec
          (fig2GetIn C.objVal ⟨j, by omega⟩) .read).1 = fig2GetIn C.objVal ⟨j, by omega⟩ := rfl
      have hcast : ∀ {α β : Type} (h : α = β) (x y : α), cast h x = cast h y → x = y := by
        intro α β h x y hxy; subst h; exact hxy
      exact hcast (congrArg ObjSpec.Dom (fig2Obj_in_eq (V := V) ⟨j, by omega⟩)) _ _ (hspec.trans hid)
    · simp [ho]
  · have hlt : (inIdx (n := n) ⟨j, by omega⟩).val < n := by unfold inIdx; dsimp; omega
    have hresp := (fig2MkInOp_spec (V := V) ⟨j, by omega⟩ .read (C.objVal (inIdx ⟨j, by omega⟩))).2
    have hcast_r : fig2AsInResp hlt
        ((fig2Obj n V (inIdx ⟨j, by omega⟩)).spec (C.objVal (inIdx ⟨j, by omega⟩))
          (fig2MkInOp ⟨j, by omega⟩ .read)).2 = some (fig2GetIn C.objVal ⟨j, by omega⟩) := by
      rw [hresp]; rfl
    simp only [Function.update_self, hlt, ↓reduceDIte]
    rw [hcast_r]
    cases fig2GetIn C.objVal ⟨j, by omega⟩ <;> rfl

private theorem fig2_step_readLastIn {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig2Algo hn V)) {r : Fin n} (hr : (C.procState r).phase = .readLastIn) :
    ((fig2Algo hn V).step C r).objVal = C.objVal ∧
    ((fig2Algo hn V).step C r).procState r =
      match fig2GetIn C.objVal ⟨n - 1, by omega⟩ with
      | some w => { (C.procState r) with phase := .done w }
      | none => { (C.procState r) with phase := .done (C.procState r).input } := by
  unfold DetAlgo.step fig2Algo
  simp only [hr]
  constructor
  · funext o
    by_cases ho : o = inIdx ⟨n - 1, by omega⟩
    · subst ho
      simp only [↓reduceDIte]
      have hspec := (fig2MkInOp_spec (V := V) ⟨n - 1, by omega⟩ .read (C.objVal _)).1
      have hid : ((rwRegSpec (Option V) none).spec
          (fig2GetIn C.objVal ⟨n - 1, by omega⟩) .read).1 =
          fig2GetIn C.objVal ⟨n - 1, by omega⟩ := rfl
      have hcast : ∀ {α β : Type} (h : α = β) (x y : α), cast h x = cast h y → x = y := by
        intro α β h x y hxy; subst h; exact hxy
      exact hcast (congrArg ObjSpec.Dom (fig2Obj_in_eq (V := V) ⟨n - 1, by omega⟩)) _ _
        (hspec.trans hid)
    · simp [ho]
  · have hlt : (inIdx (n := n) ⟨n - 1, by omega⟩).val < n := by unfold inIdx; dsimp; omega
    have hresp := (fig2MkInOp_spec (V := V) ⟨n - 1, by omega⟩ .read
      (C.objVal (inIdx ⟨n - 1, by omega⟩))).2
    have hcast_r : fig2AsInResp hlt
        ((fig2Obj n V (inIdx ⟨n - 1, by omega⟩)).spec (C.objVal (inIdx ⟨n - 1, by omega⟩))
          (fig2MkInOp ⟨n - 1, by omega⟩ .read)).2 =
        some (fig2GetIn C.objVal ⟨n - 1, by omega⟩) := by
      rw [hresp]; rfl
    simp only [Function.update_self, hlt, ↓reduceDIte]
    rw [hcast_r]
    cases fig2GetIn C.objVal ⟨n - 1, by omega⟩ <;> rfl

/-- Prefix winner fold over competitions `0 .. j - 1` for a fixed `status`. -/
def fig2WinnerUpTo {n : ℕ} {V : Type} (status : Fin (n - 1) → CompStatus n)
    (inp : Fin n → V) : ℕ → Option V
  | 0 => none
  | j + 1 =>
    if hj : j < n - 1 then
      if status ⟨j, hj⟩ = .ownerWon then some (inp ⟨j, by omega⟩)
      else fig2WinnerUpTo status inp j
    else fig2WinnerUpTo status inp j

/-- Every `some v` produced by `fig2WinnerUpTo` is the input of some process. -/
theorem fig2WinnerUpTo_validity {n : ℕ} {V : Type} (status : Fin (n - 1) → CompStatus n)
    (inp : Fin n → V) (j : ℕ) {v : V} (hv : fig2WinnerUpTo status inp j = some v) :
    ∃ q : Fin n, inp q = v := by
  induction j with
  | zero => simp [fig2WinnerUpTo] at hv
  | succ j ih =>
    unfold fig2WinnerUpTo at hv
    split_ifs at hv with hj hwon
    · exact ⟨⟨j, by omega⟩, Option.some.inj hv⟩
    · exact ih hv
    · exact ih hv

/-- Valid phase bounds for a Figure 2 local state. -/
def Fig2ValidPhase {V : Type} (n : ℕ) (i : Fin n) : Fig2Phase V → Prop
  | .writeIn => True
  | .doAnd => i.val < n - 1
  | .doOr j => j ≤ n - 1
  | .readAndOr j _ => j ≤ n - 1
  | .readWinIn j _ => j < n - 1
  | .readLastIn => True
  | .done _ => True

/-- Global configuration invariant for Figure 2 relative to input assignment `inp` and
competition status `status`. -/
structure Fig2Inv {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V)
    (C : DetConfig (fig2Algo hn V)) (status : Fin (n - 1) → CompStatus n) : Prop where
  -- Process input, phase bounds, and `IN[i]` write invariants.
  proc_ok : ∀ i : Fin n,
    (C.procState i).input = inp i ∧
    Fig2ValidPhase n i (C.procState i).phase ∧
    (1 ≤ fig2Rank n (C.procState i).phase → fig2GetIn C.objVal i = some (inp i)) ∧
    ((C.procState i).phase = .writeIn → fig2GetIn C.objVal i = none)
  -- If `p_{n-1}` has not yet written `IN[n-1]`, either all competitions are untouched or at
  -- least one owner already won (`Lemma 1` Case 2).
  last_guard : fig2Rank n (C.procState ⟨n - 1, by omega⟩).phase = 0 →
    (∀ j : Fin (n - 1), status j = .untouched) ∨ (∃ j₀ : Fin (n - 1), status j₀ = .ownerWon)
  -- Per-competition bit-level invariants for `AND_OR[j]`.
  comp_ok : ∀ j : Fin (n - 1),
    match status j with
    | .untouched =>
      fig2Rank n (C.procState ⟨j.val, by omega⟩).phase ≤ 1 ∧
      (∀ k : Fin n, k.val ≠ j.val → fig2Rank n (C.procState k).phase ≤ 2 + j.val) ∧
      fig2GetReg C.objVal j = fig2InitBits n
    | .ownerWon =>
      2 ≤ fig2Rank n (C.procState ⟨j.val, by omega⟩).phase ∧
      (fig2GetReg C.objVal j) ⟨0, by omega⟩ = false ∧
      (∀ x : Fin n, 1 ≤ x.val →
        (fig2GetReg C.objVal j) ⟨n + x.val - 1, by omega⟩ = true →
        (fig2GetReg C.objVal j) ⟨x.val, by omega⟩ = true)
    | .otherWon k₀ =>
      k₀.val ≠ j.val ∧
      2 + (j.val + 1) ≤ fig2Rank n (C.procState k₀).phase ∧
      (fig2GetReg C.objVal j) ⟨n + slotOf k₀.val j.val - 1,
        by have := slotOf_lt' k₀.isLt j.isLt; omega⟩ = true ∧
      (fig2Rank n (C.procState ⟨j.val, by omega⟩).phase ≤ 1 →
        (fig2GetReg C.objVal j) ⟨0, by omega⟩ = true) ∧
      (2 ≤ fig2Rank n (C.procState ⟨j.val, by omega⟩).phase →
        (fig2GetReg C.objVal j) ⟨slotOf k₀.val j.val,
          by have := slotOf_lt' k₀.isLt j.isLt; omega⟩ = false)
  -- Output consistency once a process reaches the reading loop.
  read_ok : ∀ i : Fin n,
    (n + 2 ≤ fig2Rank n (C.procState i).phase → ∀ j : Fin (n - 1), status j ≠ .untouched) ∧
    (∀ j out, (C.procState i).phase = .readAndOr j out → out = fig2WinnerUpTo status inp j)
  -- In `.readWinIn j`, `AND_OR[j]` must have `ownerWon` status.
  readWin_ok : ∀ (i : Fin n) (j : ℕ) (hj : j < n - 1) (out : Option V),
    (C.procState i).phase = .readWinIn j out → status ⟨j, hj⟩ = .ownerWon
  -- In `.readLastIn`, no competition has `ownerWon` status.
  readLast_ok : ∀ i : Fin n, (C.procState i).phase = .readLastIn →
    ∀ j : Fin (n - 1), status j ≠ .ownerWon
  -- In `.done v`, `v` equals the unique canonical agreed input value.
  done_ok : ∀ (i : Fin n) (v : V), (C.procState i).phase = .done v →
    v = (fig2WinnerUpTo status inp (n - 1)).getD (inp ⟨n - 1, by omega⟩) ∧ ∃ q : Fin n, inp q = v

private theorem fig2WinnerUpTo_eq_none_iff {n : ℕ} {V : Type}
    (status : Fin (n - 1) → CompStatus n) (inp : Fin n → V) (m : ℕ) :
    fig2WinnerUpTo status inp m = none ↔
      ∀ j : Fin (n - 1), j.val < m → status j ≠ .ownerWon := by
  induction m with
  | zero =>
    simp [fig2WinnerUpTo]
  | succ m ih =>
    unfold fig2WinnerUpTo
    split_ifs with hm hwon
    · simp only [false_iff, not_forall, not_not]
      exact ⟨⟨m, hm⟩, Nat.lt_succ_self m, hwon⟩
    · rw [ih]
      constructor
      · intro h j hj
        by_cases hjm : j.val = m
        · have hj' : j = ⟨m, hm⟩ := Fin.ext hjm
          subst hj'; exact hwon
        · exact h j (by omega)
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)
    · rw [ih]
      constructor
      · intro h j hj
        exact h j (by omega)
      · intro h j hj
        exact h j (Nat.lt_succ_of_lt hj)

private theorem fig2WinnerUpTo_validity' {n : ℕ} (hn : 1 ≤ n) {V : Type}
    (status : Fin (n - 1) → CompStatus n) (inp : Fin n → V) :
    ∃ q : Fin n, inp q = (fig2WinnerUpTo status inp (n - 1)).getD (inp ⟨n - 1, by omega⟩) := by
  cases hw : fig2WinnerUpTo status inp (n - 1) with
  | none => exact ⟨⟨n - 1, by omega⟩, rfl⟩
  | some v => exact fig2WinnerUpTo_validity status inp (n - 1) hw

private theorem fig2Won_eq_true_of_ownerWon {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig2Algo hn V)} {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig2Inv hn inp C status) {j : Fin (n - 1)} (hw : status j = .ownerWon) :
    fig2Won n hn (fig2GetReg C.objVal j) = true := by
  have hcomp := hInv.comp_ok j
  rw [hw] at hcomp
  rcases hcomp with ⟨_, h0, himp⟩
  unfold fig2Won
  rw [decide_eq_true_iff]
  refine ⟨h0, fun x hx hbad => ?_⟩
  have htrue := himp x hx hbad.2
  rw [hbad.1] at htrue
  cases htrue

private theorem fig2Won_eq_false_of_otherWon {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig2Algo hn V)} {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig2Inv hn inp C status) {j : Fin (n - 1)} {k₀ : Fin n}
    (hw : status j = .otherWon k₀) :
    fig2Won n hn (fig2GetReg C.objVal j) = false := by
  have hcomp := hInv.comp_ok j
  rw [hw] at hcomp
  rcases hcomp with ⟨hkne, _, hbit2, hlow, hhigh⟩
  unfold fig2Won
  rw [Bool.eq_false_iff, ne_eq, decide_eq_true_iff]
  rintro ⟨h0, hall⟩
  by_cases hle : fig2Rank n (C.procState ⟨j.val, by omega⟩).phase ≤ 1
  · have := hlow hle; rw [h0] at this; cases this
  · have hge : 2 ≤ fig2Rank n (C.procState ⟨j.val, by omega⟩).phase := by omega
    have hlt := slotOf_lt k₀.isLt j.isLt hkne
    have hpos := slotOf_pos hkne
    exact hall ⟨slotOf k₀.val j.val, hlt⟩ hpos ⟨hhigh hge, hbit2⟩

private theorem fig2_init_inv {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V) :
    Fig2Inv hn inp ((fig2Algo hn V).initConfig inp) (fun _ => .untouched) where
  proc_ok i := ⟨rfl, trivial, fun h => by simp [DetAlgo.initConfig, fig2Algo, fig2Rank] at h,
    fun _ => fig2GetIn_init inp i⟩
  last_guard _ := Or.inl (fun _ => rfl)
  comp_ok j := ⟨by simp [DetAlgo.initConfig, fig2Algo, fig2Rank],
    fun _ _ => by simp [DetAlgo.initConfig, fig2Algo, fig2Rank], fig2GetReg_init inp j⟩
  read_ok i := ⟨fun h => by simp [DetAlgo.initConfig, fig2Algo, fig2Rank] at h,
    fun _ _ h => by cases h⟩
  readWin_ok _ _ _ _ h := by cases h
  readLast_ok _ h := by cases h
  done_ok _ _ h := by cases h

private theorem fig2_all_touched_of_read {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig2Algo hn V)} {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig2Inv hn inp C status) {r : Fin n}
    (hr : n + 2 ≤ fig2Rank n (C.procState r).phase) (j : Fin (n - 1)) :
    status j ≠ .untouched := by
  intro hu
  have hc := hInv.comp_ok j
  rw [hu] at hc
  by_cases hrj : r.val = j.val
  · have heq : r = ⟨j.val, by omega⟩ := Fin.ext hrj
    rw [← heq] at hc
    omega
  · have hle := hc.2.1 r hrj
    omega

private theorem fig2_step_local_inv {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig2Algo hn V)} {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig2Inv hn inp C status) {r : Fin n}
    (hr_dec : (fig2Algo hn V).decided (C.procState r) = none)
    (hr_act : (fig2Algo hn V).nextAct r (C.procState r) = none) :
    Fig2Inv hn inp ((fig2Algo hn V).step C r) status := by
  have hobj : ((fig2Algo hn V).step C r).objVal = C.objVal := by
    unfold DetAlgo.step; rw [hr_dec, hr_act]
  have hst_ne : ∀ i ≠ r, ((fig2Algo hn V).step C r).procState i = C.procState i := fun i hi =>
    (fig2Algo hn V).step_procState_ne C r hi
  have hst_r : ((fig2Algo hn V).step C r).procState r =
      (fig2Algo hn V).stepLocal r (C.procState r) := by
    unfold DetAlgo.step; rw [hr_dec, hr_act]; simp
  obtain ⟨hinp, hval, hgetIn, _⟩ := hInv.proc_ok r
  have hrank_mono : fig2Rank n (C.procState r).phase ≤
      fig2Rank n (((fig2Algo hn V).step C r).procState r).phase := by
    rw [hst_r]
    cases hp : (C.procState r).phase with
    | writeIn => simp [fig2Algo, hp] at hr_act
    | doAnd => simp [fig2Algo, hp, fig2Rank]
    | doOr j =>
      rw [hp] at hval; simp only [Fig2ValidPhase] at hval
      simp only [fig2Algo, hp]
      (split_ifs <;> simp [fig2Rank]); omega
    | readAndOr j out =>
      rw [hp] at hval; simp only [Fig2ValidPhase] at hval
      simp only [fig2Algo, hp]
      cases out <;> simp [fig2Rank] <;> omega
    | readWinIn j out =>
      simp only [fig2Algo, hp] at hr_act
      simp only [Fig2ValidPhase, hp] at hval
      simp [hval] at hr_act
    | readLastIn => simp [fig2Algo, hp] at hr_act
    | done v => simp [fig2Algo, hp] at hr_dec
  have hread_rank : n + 2 ≤ fig2Rank n (((fig2Algo hn V).step C r).procState r).phase →
      ∀ j : Fin (n - 1), status j ≠ .untouched := by
    intro hrge j
    have hnot : ¬ status j = .untouched := by
      intro hu
      have hc := hInv.comp_ok j
      rw [hu] at hc
      rw [hst_r] at hrge
      cases hp : (C.procState r).phase with
      | writeIn => simp [fig2Algo, hp] at hr_act
      | doAnd =>
        simp only [fig2Algo, hp, fig2Rank] at hrge
        simp only [Fig2ValidPhase, hp] at hval
        have hlt : r.val < n - 1 := hval
        simp [hlt, fig2Algo, hp] at hr_act
      | doOr j' =>
        simp only [fig2Algo, hp] at hrge
        split_ifs at hrge with hj'
        · simp [fig2Rank] at hrge; omega
        · by_cases hrj : r.val = j.val
          · have heq : r = ⟨j.val, by omega⟩ := Fin.ext hrj
            rw [← heq, hp] at hc
            simp [fig2Rank] at hc
            omega
          · have hle := hc.2.1 r hrj
            rw [hp] at hle
            simp only [Fig2ValidPhase, hp] at hval
            simp [fig2Rank] at hle
            omega
      | readAndOr _ _ =>
        exact fig2_all_touched_of_read hInv (by rw [hp]; simp [fig2Rank]) j hu
      | readWinIn _ _ =>
        simp only [Fig2ValidPhase, hp] at hval
        simp [fig2Algo, hp, hval] at hr_act
      | readLastIn => simp [fig2Algo, hp] at hr_act
      | done _ => simp [fig2Algo, hp] at hr_dec
    exact hnot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hir : i = r
    · subst hir
      rw [hst_r, hobj]
      cases hp : (C.procState i).phase with
      | writeIn => simp [fig2Algo, hp] at hr_act
      | doAnd =>
        simp only [Fig2ValidPhase, hp] at hval
        simp [fig2Algo, hp, hval] at hr_act
      | doOr j =>
        simp only [fig2Algo, hp]
        split_ifs with hj
        · refine ⟨hinp, ?_, fun _ => hgetIn (by rw [hp]; simp [fig2Rank]; omega), fun h => by cases h⟩
          simp only [Fig2ValidPhase] at ⊢; rw [hp] at hval; simp only [Fig2ValidPhase] at hval; omega
        · exact ⟨hinp, by simp [Fig2ValidPhase], fun _ => hgetIn (by rw [hp]; simp [fig2Rank]; omega),
            fun h => by cases h⟩
      | readAndOr j out =>
        simp only [Fig2ValidPhase, hp] at hval
        have hnotj : ¬ j < n - 1 := by
          intro hlt; simp [fig2Algo, hp, hlt] at hr_act
        have hjeq : j = n - 1 := by omega
        subst hjeq
        simp only [fig2Algo, hp]
        cases out with
        | none =>
          exact ⟨hinp, by simp [Fig2ValidPhase], fun _ => hgetIn (by rw [hp]; simp [fig2Rank]; omega),
            fun h => by cases h⟩
        | some v =>
          exact ⟨hinp, by simp [Fig2ValidPhase], fun _ => hgetIn (by rw [hp]; simp [fig2Rank]; omega),
            fun h => by cases h⟩
      | readWinIn j _ =>
        simp only [Fig2ValidPhase, hp] at hval
        simp [fig2Algo, hp, hval] at hr_act
      | readLastIn => simp [fig2Algo, hp] at hr_act
      | done _ => simp [fig2Algo, hp] at hr_dec
    · rw [hst_ne i hir, hobj]; exact hInv.proc_ok i
  · intro hlast
    apply hInv.last_guard
    by_cases hrn : (⟨n - 1, by omega⟩ : Fin n) = r
    · rw [hrn] at hlast ⊢
      have := hrank_mono
      omega
    · rw [hst_ne _ hrn] at hlast; exact hlast
  · intro j
    have hc := hInv.comp_ok j
    rw [hobj]
    cases hsj : status j with
    | untouched =>
      rw [hsj] at hc
      refine ⟨?_, ?_, hc.2.2⟩
      · by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · have hrlt : r.val < n - 1 := by
            have : r.val = j.val := (congrArg Fin.val hrj).symm
            omega
          have h1 : fig2Rank n (C.procState r).phase ≤ 1 := by rw [← hrj]; exact hc.1
          exfalso
          cases hp : (C.procState r).phase with
          | writeIn => simp [fig2Algo, hp] at hr_act
          | doAnd => simp [fig2Algo, hp, hrlt] at hr_act
          | doOr _ => rw [hp] at h1; simp [fig2Rank] at h1; omega
          | readAndOr _ _ => rw [hp] at h1; simp [fig2Rank] at h1; omega
          | readWinIn _ _ => rw [hp] at h1; simp [fig2Rank] at h1
          | readLastIn => rw [hp] at h1; simp [fig2Rank] at h1; omega
          | done _ => simp [fig2Algo, hp] at hr_dec
        · rw [hst_ne _ hrj]; exact hc.1
      · intro k hkj
        by_cases hrk : k = r
        · subst k
          rw [hst_r]
          cases hp : (C.procState r).phase with
          | writeIn => simp [fig2Algo, hp] at hr_act
          | doAnd =>
            rw [hp] at hval; simp only [Fig2ValidPhase] at hval
            simp [fig2Algo, hp, hval] at hr_act
          | doOr j' =>
            rw [hp] at hval; simp only [Fig2ValidPhase] at hval
            have hle := hc.2.1 r hkj
            rw [hp] at hle; simp only [fig2Rank] at hle
            simp only [fig2Algo, hp]
            split_ifs with hj'
            · simp only [fig2Rank]
              have hjne : j' ≠ j.val := by
                intro heq; subst heq; simp [fig2Algo, hp, hj', Ne.symm hkj] at hr_act
              omega
            · exfalso; simp at hle ⊢; omega
          | readAndOr _ _ =>
            exfalso; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig2Rank] at hle; omega
          | readWinIn _ _ =>
            exfalso; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig2Rank] at hle; omega
          | readLastIn =>
            exfalso; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig2Rank] at hle; omega
          | done _ => simp [fig2Algo, hp] at hr_dec
        · rw [hst_ne k hrk]; exact hc.2.1 k hkj
    | ownerWon =>
      rw [hsj] at hc
      refine ⟨?_, hc.2.1, hc.2.2⟩
      by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
      · rw [hrj]; exact le_trans (by rw [← hrj]; exact hc.1) hrank_mono
      · rw [hst_ne _ hrj]; exact hc.1
    | otherWon k₀ =>
      rw [hsj] at hc
      refine ⟨hc.1, ?_, hc.2.2.1, ?_, ?_⟩
      · by_cases hrk : k₀ = r
        · subst k₀; exact le_trans hc.2.1 hrank_mono
        · rw [hst_ne k₀ hrk]; exact hc.2.1
      · intro hle
        apply hc.2.2.2.1
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj] at hle ⊢; exact le_trans hrank_mono hle
        · rw [hst_ne _ hrj] at hle; exact hle
      · intro hge
        apply hc.2.2.2.2
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj] at hge ⊢
          rw [hst_r] at hge
          cases hp : (C.procState r).phase with
          | writeIn => simp [fig2Algo, hp] at hr_act
          | doAnd =>
            rw [hp] at hval; simp only [Fig2ValidPhase] at hval
            simp [fig2Algo, hp, hval] at hr_act
          | doOr _ => simp [fig2Rank]
          | readAndOr _ _ => simp [fig2Rank]; omega
          | readWinIn _ _ => simp [fig2Rank]; omega
          | readLastIn => simp [fig2Rank]; omega
          | done _ => simp [fig2Algo, hp] at hr_dec
        · rw [hst_ne _ hrj] at hge; exact hge
  · intro i
    constructor
    · intro hge j
      by_cases hir : i = r
      · subst hir; exact hread_rank hge j
      · rw [hst_ne i hir] at hge; exact (hInv.read_ok i).1 hge j
    · intro j out hij
      by_cases hir : i = r
      · subst hir
        rw [hst_r] at hij
        cases hp : (C.procState i).phase with
        | writeIn => simp [fig2Algo, hp] at hij
        | doAnd => simp [fig2Algo, hp] at hij
        | doOr j' =>
          simp only [fig2Algo, hp] at hij
          split_ifs at hij
          cases hij; rfl
        | readAndOr _ out' =>
          simp only [fig2Algo, hp] at hij
          cases out' <;> simp at hij
        | readWinIn _ _ => simp [fig2Algo, hp] at hij
        | readLastIn => simp [fig2Algo, hp] at hij
        | done _ => simp [fig2Algo, hp] at hr_dec
      · rw [hst_ne i hir] at hij; exact (hInv.read_ok i).2 j out hij
  · intro i j hj out hij
    by_cases hir : i = r
    · subst hir
      rw [hst_r] at hij
      cases hp : (C.procState i).phase with
      | writeIn => simp [fig2Algo, hp] at hij
      | doAnd => simp [fig2Algo, hp] at hij
      | doOr _ => simp only [fig2Algo, hp] at hij; split_ifs at hij
      | readAndOr _ out' => simp only [fig2Algo, hp] at hij; cases out' <;> cases hij
      | readWinIn j' _ =>
        rw [hp] at hval; simp only [Fig2ValidPhase] at hval
        simp [fig2Algo, hp, hval] at hr_act
      | readLastIn => simp [fig2Algo, hp] at hij
      | done _ => simp [fig2Algo, hp] at hr_dec
    · rw [hst_ne i hir] at hij; exact hInv.readWin_ok i j hj out hij
  · intro i hij j
    by_cases hir : i = r
    · subst hir
      rw [hst_r] at hij
      cases hp : (C.procState i).phase with
      | readAndOr j' out' =>
        simp only [fig2Algo, hp] at hij
        cases out' with
        | some _ => simp at hij
        | none =>
          simp only [Fig2ValidPhase, hp] at hval
          have hnotj : ¬ j' < n - 1 := by
            intro hlt; simp [fig2Algo, hp, hlt] at hr_act
          have hjeq : j' = n - 1 := by omega
          subst hjeq
          have hnone := ((hInv.read_ok i).2 (n - 1) none hp).symm
          exact (fig2WinnerUpTo_eq_none_iff status inp (n - 1)).1 hnone j j.isLt
      | writeIn => simp [fig2Algo, hp] at hij
      | doAnd => simp [fig2Algo, hp] at hij
      | doOr _ => simp only [fig2Algo, hp] at hij; split_ifs at hij
      | readWinIn _ _ => simp [fig2Algo, hp] at hij
      | readLastIn => simp [fig2Algo, hp] at hr_act
      | done _ => simp [fig2Algo, hp] at hr_dec
    · rw [hst_ne i hir] at hij; exact hInv.readLast_ok i hij j
  · intro i v hij
    by_cases hir : i = r
    · subst hir
      rw [hst_r] at hij
      cases hp : (C.procState i).phase with
      | readAndOr j' out' =>
        simp only [fig2Algo, hp] at hij
        cases out' with
        | none => simp at hij
        | some w =>
          have hv : w = v := by simpa using hij
          subst hv
          simp only [Fig2ValidPhase, hp] at hval
          have hnotj : ¬ j' < n - 1 := by
            intro hlt; simp [fig2Algo, hp, hlt] at hr_act
          have hjeq : j' = n - 1 := by omega
          subst hjeq
          have hwin := ((hInv.read_ok i).2 (n - 1) (some w) hp).symm
          refine ⟨by rw [hwin]; rfl, fig2WinnerUpTo_validity status inp (n - 1) hwin⟩
      | writeIn => simp [fig2Algo, hp] at hij
      | doAnd => simp [fig2Algo, hp] at hij
      | doOr _ => simp only [fig2Algo, hp] at hij; split_ifs at hij
      | readWinIn _ _ => simp [fig2Algo, hp] at hij
      | readLastIn => simp [fig2Algo, hp] at hr_act
      | done _ => simp [fig2Algo, hp] at hr_dec
    · rw [hst_ne i hir] at hij; exact hInv.done_ok i v hij

private theorem fig2WinnerUpTo_eq_of_owner_iff {n : ℕ} {V : Type}
    {s₁ s₂ : Fin (n - 1) → CompStatus n} (inp : Fin n → V)
    (hiff : ∀ j : Fin (n - 1), s₁ j = .ownerWon ↔ s₂ j = .ownerWon) (m : ℕ) :
    fig2WinnerUpTo s₁ inp m = fig2WinnerUpTo s₂ inp m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold fig2WinnerUpTo
    by_cases hm : m < n - 1
    · simp only [hm, ↓reduceDIte]
      by_cases h1 : s₁ ⟨m, hm⟩ = .ownerWon
      · have h2 := (hiff ⟨m, hm⟩).1 h1
        simp [h1, h2]
      · have h2 : s₂ ⟨m, hm⟩ ≠ .ownerWon := fun hh => h1 ((hiff ⟨m, hm⟩).2 hh)
        simp [h1, h2, ih]
    · simp [hm, ih]

private theorem fig2_read_preserve {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C C' : DetConfig (fig2Algo hn V)} {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig2Inv hn inp C status) {r : Fin n}
    (hobj : C'.objVal = C.objVal)
    (hne : ∀ i ≠ r, C'.procState i = C.procState i)
    (hinp : (C'.procState r).input = inp r)
    (hval' : Fig2ValidPhase n r (C'.procState r).phase)
    (hr_ge : n + 2 ≤ fig2Rank n (C.procState r).phase)
    (hr_mono : fig2Rank n (C.procState r).phase ≤ fig2Rank n (C'.procState r).phase)
    (hread_r : ∀ j out, (C'.procState r).phase = .readAndOr j out → out = fig2WinnerUpTo status inp j)
    (hwin_r : ∀ j (hj : j < n - 1) out, (C'.procState r).phase = .readWinIn j out →
      status ⟨j, hj⟩ = .ownerWon)
    (hlast_r : (C'.procState r).phase = .readLastIn → ∀ j, status j ≠ .ownerWon)
    (hdone_r : ∀ v, (C'.procState r).phase = .done v →
      v = (fig2WinnerUpTo status inp (n - 1)).getD (inp ⟨n - 1, by omega⟩)) :
    Fig2Inv hn inp C' status where
  proc_ok i := by
    by_cases hir : i = r
    · subst hir
      have hge1 : 1 ≤ fig2Rank n (C'.procState i).phase := by omega
      have hnw : (C'.procState i).phase ≠ .writeIn := by
        intro hw; rw [hw] at hge1; simp [fig2Rank] at hge1
      refine ⟨hinp, hval', fun _ => ?_, fun hw => absurd hw hnw⟩
      rw [hobj]
      exact (hInv.proc_ok i).2.2.1 (by omega)
    · rw [hne i hir, hobj]; exact hInv.proc_ok i
  last_guard hlast := by
    apply hInv.last_guard
    by_cases hrn : (⟨n - 1, by omega⟩ : Fin n) = r
    · rw [hrn] at hlast; omega
    · rw [hne _ hrn] at hlast; exact hlast
  comp_ok j := by
    have hall := fig2_all_touched_of_read hInv hr_ge j
    have hc := hInv.comp_ok j
    rw [hobj]
    cases hsj : status j with
    | untouched => exact absurd hsj hall
    | ownerWon =>
      rw [hsj] at hc
      refine ⟨?_, hc.2.1, hc.2.2⟩
      by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
      · rw [hrj]; omega
      · rw [hne _ hrj]; exact hc.1
    | otherWon k₀ =>
      rw [hsj] at hc
      refine ⟨hc.1, ?_, hc.2.2.1, ?_, ?_⟩
      · by_cases hrk : k₀ = r
        · subst hrk; omega
        · rw [hne k₀ hrk]; exact hc.2.1
      · intro hle
        apply hc.2.2.2.1
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj] at hle ⊢; omega
        · rw [hne _ hrj] at hle; exact hle
      · intro hge
        apply hc.2.2.2.2
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj]; omega
        · rw [hne _ hrj] at hge; exact hge
  read_ok i := by
    constructor
    · intro hge j
      by_cases hir : i = r
      · subst hir; exact fig2_all_touched_of_read hInv hr_ge j
      · rw [hne i hir] at hge; exact (hInv.read_ok i).1 hge j
    · intro j out hij
      by_cases hir : i = r
      · subst hir; exact hread_r j out hij
      · rw [hne i hir] at hij; exact (hInv.read_ok i).2 j out hij
  readWin_ok i j hj out hij := by
    by_cases hir : i = r
    · subst hir; exact hwin_r j hj out hij
    · rw [hne i hir] at hij; exact hInv.readWin_ok i j hj out hij
  readLast_ok i hij j := by
    by_cases hir : i = r
    · subst hir; exact hlast_r hij j
    · rw [hne i hir] at hij; exact hInv.readLast_ok i hij j
  done_ok i v hij := by
    by_cases hir : i = r
    · subst hir
      have heq := hdone_r v hij
      exact ⟨heq, by rw [heq]; exact fig2WinnerUpTo_validity' hn status inp⟩
    · rw [hne i hir] at hij; exact hInv.done_ok i v hij

private theorem fig2_step_inv {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig2Algo hn V)} {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig2Inv hn inp C status) (r : Fin n) :
    ∃ status' : Fin (n - 1) → CompStatus n,
      Fig2Inv hn inp ((fig2Algo hn V).step C r) status' ∧
      (∀ j : Fin (n - 1), status j ≠ .untouched → status' j = status j) := by
  have hst_ne : ∀ i ≠ r, ((fig2Algo hn V).step C r).procState i = C.procState i := fun i hi =>
    (fig2Algo hn V).step_procState_ne C r hi
  obtain ⟨hinp, hval, hgetIn, _⟩ := hInv.proc_ok r
  cases hp : (C.procState r).phase with
  | done v =>
    have hstep : (fig2Algo hn V).step C r = C := by
      unfold DetAlgo.step fig2Algo; dsimp only; rw [hp]
    rw [hstep]; exact ⟨status, hInv, fun _ _ => rfl⟩
  | writeIn =>
    obtain ⟨hpr, hget_r, hget_ne, hreg⟩ := fig2_step_writeIn C hp
    refine ⟨status, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ _ => rfl⟩
    · intro i
      by_cases hir : i = r
      · subst i
        rw [hpr, hget_r, hinp]
        by_cases hlt : r.val < n - 1
        · simp [hlt, Fig2ValidPhase]
        · simp [hlt, Fig2ValidPhase]
      · rw [hst_ne i hir, hget_ne i hir]; exact hInv.proc_ok i
    · intro hlast
      by_cases hrn : (⟨n - 1, by omega⟩ : Fin n) = r
      · rw [hrn, hpr] at hlast
        by_cases hlt : r.val < n - 1 <;> simp [hlt, fig2Rank] at hlast
      · rw [hst_ne _ hrn] at hlast; exact hInv.last_guard hlast
    · intro j
      have hc := hInv.comp_ok j
      rw [hreg j]
      cases hsj : status j with
      | untouched =>
        rw [hsj] at hc
        refine ⟨?_, ?_, hc.2.2⟩
        · by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
          · have hlt : r.val < n - 1 := by
              have : r.val = j.val := (congrArg Fin.val hrj).symm
              omega
            rw [hrj, hpr]; simp [hlt, fig2Rank]
          · rw [hst_ne _ hrj]; exact hc.1
        · intro k hkj
          by_cases hrk : k = r
          · subst k
            rw [hpr]
            (by_cases hlt : r.val < n - 1 <;> simp [hlt, fig2Rank]); omega
          · rw [hst_ne k hrk]; exact hc.2.1 k hkj
      | ownerWon =>
        rw [hsj] at hc
        refine ⟨?_, hc.2.1, hc.2.2⟩
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · exfalso; rw [hrj, hp] at hc; simp [fig2Rank] at hc
        · rw [hst_ne _ hrj]; exact hc.1
      | otherWon k₀ =>
        rw [hsj] at hc; dsimp only at hc
        refine ⟨hc.1, ?_, hc.2.2.1, ?_, ?_⟩
        · by_cases hrk : k₀ = r
          · rw [hrk] at hc; exfalso; rw [hp] at hc; simp [fig2Rank] at hc
          · rw [hst_ne k₀ hrk]; exact hc.2.1
        · intro hle
          apply hc.2.2.2.1
          by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
          · rw [hrj, hp]; simp [fig2Rank]
          · rw [hst_ne _ hrj] at hle; exact hle
        · intro hge
          apply hc.2.2.2.2
          by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
          · have hlt : r.val < n - 1 := by
              have : r.val = j.val := (congrArg Fin.val hrj).symm
              omega
            exfalso; rw [hrj, hpr] at hge; simp [hlt, fig2Rank] at hge
          · rw [hst_ne _ hrj] at hge; exact hge
    · intro i
      constructor
      · intro hge j
        by_cases hir : i = r
        · subst hir; exfalso; rw [hpr] at hge; split_ifs at hge <;> simp [fig2Rank] at hge; omega
        · rw [hst_ne i hir] at hge; exact (hInv.read_ok i).1 hge j
      · intro j out hij
        by_cases hir : i = r
        · subst hir; rw [hpr] at hij; split_ifs at hij
        · rw [hst_ne i hir] at hij; exact (hInv.read_ok i).2 j out hij
    · intro i j hj out hij
      by_cases hir : i = r
      · subst hir; rw [hpr] at hij; split_ifs at hij
      · rw [hst_ne i hir] at hij; exact hInv.readWin_ok i j hj out hij
    · intro i hij j
      by_cases hir : i = r
      · subst hir; rw [hpr] at hij; split_ifs at hij
      · rw [hst_ne i hir] at hij; exact hInv.readLast_ok i hij j
    · intro i v hij
      by_cases hir : i = r
      · subst hir; rw [hpr] at hij; split_ifs at hij
      · rw [hst_ne i hir] at hij; exact hInv.done_ok i v hij
  | doAnd =>
    simp only [Fig2ValidPhase, hp] at hval
    obtain ⟨hpr, hreg_r, hreg_ne, hgetInAll⟩ := fig2_step_doAnd C hp hval
    let rj : Fin (n - 1) := ⟨r.val, hval⟩
    let status' : Fin (n - 1) → CompStatus n :=
      fun j => if j = rj ∧ status j = .untouched then .ownerWon else status j
    have hmono : ∀ j, status j ≠ .untouched → status' j = status j := by
      intro j hj; simp [status', hj]
    have htouch_eq : (∃ i : Fin n, n + 2 ≤ fig2Rank n (C.procState i).phase) →
        status' = status := by
      rintro ⟨i, hi⟩
      funext j
      exact hmono j (fig2_all_touched_of_read hInv hi j)
    refine ⟨status', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmono⟩
    · intro i
      by_cases hir : i = r
      · subst hir
        rw [hpr, hgetInAll i, hinp]
        exact ⟨rfl, Nat.zero_le _, fun _ => hgetIn (by rw [hp]; simp [fig2Rank]), fun h => by cases h⟩
      · rw [hst_ne i hir, hgetInAll i]; exact hInv.proc_ok i
    · intro hlast
      have hrne : (⟨n - 1, by omega⟩ : Fin n) ≠ r := fun heq => by
        have hv : r.val = n - 1 := (congrArg Fin.val heq).symm
        omega
      have hlast' : fig2Rank n (C.procState ⟨n - 1, by omega⟩).phase = 0 := by
        rw [hst_ne _ hrne] at hlast; exact hlast
      rcases hInv.last_guard hlast' with hall | ⟨j₀, hj₀⟩
      · right; exact ⟨rj, by simp [status', hall rj]⟩
      · right; exact ⟨j₀, by rw [hmono j₀ (by rw [hj₀]; simp)]; exact hj₀⟩
    · intro j
      by_cases hjr : j = rj
      · subst hjr
        have hc := hInv.comp_ok rj
        rw [hreg_r]
        cases hsj : status rj with
        | untouched =>
          simp only [status', hsj, ↓reduceIte, and_self]
          rw [hsj] at hc; dsimp only [rj] at hc
          refine ⟨by rw [hpr]; simp [fig2Rank], ?_, ?_⟩
          · have hnot0 : ¬ n ≤ 0 := by omega
            unfold applyBitVec; simp [fig2AndMask, hnot0, applyBit_and_false]
          · intro x hx hbit
            have hnot : ¬ (n + x.val - 1 < n) := by omega
            simp [applyBitVec, applyBit, hc.2.2, fig2InitBits, hnot] at hbit
        | ownerWon =>
          exfalso; rw [hsj] at hc; rw [hp] at hc; simp [fig2Rank] at hc
        | otherWon k₀ =>
          simp only [status', hsj, reduceCtorEq, and_false, ↓reduceIte]
          rw [hsj] at hc
          dsimp only [rj] at hc
          have hk₀ne : k₀ ≠ r := fun h => hc.1 (congrArg Fin.val h)
          have hkval : k₀.val ≠ r.val := fun h => hk₀ne (Fin.ext h)
          have hlt : slotOf k₀.val r.val < n := slotOf_lt k₀.isLt rj.isLt hkval
          have hpos : 1 ≤ slotOf k₀.val r.val := slotOf_pos hkval
          refine ⟨hc.1, ?_, ?_, fun hle => by rw [hpr] at hle; simp [fig2Rank] at hle, ?_⟩
          · rw [hst_ne k₀ hk₀ne]; exact hc.2.1
          · have hge : n ≤ n + slotOf k₀.val r.val - 1 := by omega
            dsimp only [rj]
            unfold applyBitVec
            simp only [fig2AndMask, hge, decide_true, applyBit_and_true]
            exact hc.2.2.1
          · intro _
            have hnot : ¬ (n ≤ slotOf k₀.val r.val) := by omega
            dsimp only [rj]
            unfold applyBitVec
            simp only [fig2AndMask, hnot, decide_false, applyBit_and_false]
      · have hjval : j.val ≠ r.val := fun h => hjr (Fin.ext h)
        have hstj : status' j = status j := by simp [status', hjr]
        have hrne : (⟨j.val, by omega⟩ : Fin n) ≠ r := fun h => hjval (congrArg Fin.val h)
        have hc := hInv.comp_ok j
        rw [hreg_ne j hjval, hstj]
        cases hsj : status j with
        | untouched =>
          rw [hsj] at hc
          refine ⟨?_, ?_, hc.2.2⟩
          · rw [hst_ne _ hrne]; exact hc.1
          · intro k hkj
            by_cases hrk : k = r
            · subst k; rw [hpr]; simp [fig2Rank]
            · rw [hst_ne k hrk]; exact hc.2.1 k hkj
        | ownerWon =>
          rw [hsj] at hc
          refine ⟨?_, hc.2.1, hc.2.2⟩
          rw [hst_ne _ hrne]; exact hc.1
        | otherWon k₀ =>
          rw [hsj] at hc; dsimp only at hc
          refine ⟨hc.1, ?_, hc.2.2.1, ?_, ?_⟩
          · by_cases hrk : k₀ = r
            · rw [hrk] at hc; exfalso; rw [hp] at hc; simp [fig2Rank] at hc; omega
            · rw [hst_ne k₀ hrk]; exact hc.2.1
          · intro hle; apply hc.2.2.2.1
            rw [hst_ne _ hrne] at hle; exact hle
          · intro hge; apply hc.2.2.2.2
            rw [hst_ne _ hrne] at hge; exact hge
    · intro i
      constructor
      · intro hge j
        by_cases hir : i = r
        · subst hir; exfalso; rw [hpr] at hge; simp [fig2Rank] at hge; omega
        · rw [hst_ne i hir] at hge
          rw [htouch_eq ⟨i, hge⟩]
          exact (hInv.read_ok i).1 hge j
      · intro j out hij
        by_cases hir : i = r
        · subst hir; rw [hpr] at hij; cases hij
        · rw [hst_ne i hir] at hij
          rw [htouch_eq ⟨i, by rw [hij]; simp [fig2Rank]⟩]
          exact (hInv.read_ok i).2 j out hij
    · intro i j hj out hij
      by_cases hir : i = r
      · subst hir; rw [hpr] at hij; cases hij
      · rw [hst_ne i hir] at hij
        rw [htouch_eq ⟨i, by rw [hij]; simp [fig2Rank]; omega⟩]
        exact hInv.readWin_ok i j hj out hij
    · intro i hij j
      by_cases hir : i = r
      · subst hir; rw [hpr] at hij; cases hij
      · rw [hst_ne i hir] at hij
        rw [htouch_eq ⟨i, by rw [hij]; simp [fig2Rank]; omega⟩]
        exact hInv.readLast_ok i hij j
    · intro i v hij
      by_cases hir : i = r
      · subst hir; rw [hpr] at hij; cases hij
      · rw [hst_ne i hir] at hij
        rw [htouch_eq ⟨i, by rw [hij]; simp [fig2Rank]; omega⟩]
        exact hInv.done_ok i v hij
  | doOr j =>
    by_cases hj : j < n - 1
    · by_cases hjr : j = r.val
      · have hdec : (fig2Algo hn V).decided (C.procState r) = none := by simp [fig2Algo, hp]
        have hact : (fig2Algo hn V).nextAct r (C.procState r) = none := by simp [fig2Algo, hp, hjr]
        exact ⟨status, fig2_step_local_inv hInv hdec hact, fun _ _ => rfl⟩
      · obtain ⟨hpr, hreg_r, hreg_ne, hgetInAll⟩ := fig2_step_doOr C hp hj hjr
        let jr : Fin (n - 1) := ⟨j, hj⟩
        let status' : Fin (n - 1) → CompStatus n :=
          fun j' => if j' = jr ∧ status j' = .untouched then .otherWon r else status j'
        have hmono : ∀ j', status j' ≠ .untouched → status' j' = status j' := by
          intro j' hj'; simp [status', hj']
        have howner_iff : ∀ j', status' j' = .ownerWon ↔ status j' = .ownerWon := by
          intro j'; simp only [status']
          split_ifs with h
          · simp [h.2]
          · exact Iff.rfl
        have hwinner_eq : ∀ m, fig2WinnerUpTo status' inp m = fig2WinnerUpTo status inp m :=
          fig2WinnerUpTo_eq_of_owner_iff inp howner_iff
        refine ⟨status', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hmono⟩
        · intro i
          by_cases hir : i = r
          · subst hir
            rw [hpr, hgetInAll i, hinp]
            refine ⟨rfl, ?_, fun _ => hgetIn (by rw [hp]; simp [fig2Rank]; omega), fun h => by cases h⟩
            simp only [Fig2ValidPhase]; omega
          · rw [hst_ne i hir, hgetInAll i]; exact hInv.proc_ok i
        · intro hlast
          have hrne : (⟨n - 1, by omega⟩ : Fin n) ≠ r := by
            intro heq; rw [heq, hpr] at hlast; simp [fig2Rank] at hlast
          have hlast' : fig2Rank n (C.procState ⟨n - 1, by omega⟩).phase = 0 := by
            rw [hst_ne _ hrne] at hlast; exact hlast
          rcases hInv.last_guard hlast' with hall | ⟨j₀, hj₀⟩
          · exfalso
            have hrlt : r.val < n - 1 := by
              have : r.val ≠ n - 1 := fun h => hrne (Fin.ext h.symm)
              omega
            have hc := hInv.comp_ok ⟨r.val, hrlt⟩
            rw [hall ⟨r.val, hrlt⟩] at hc
            have h1 : fig2Rank n (C.procState r).phase ≤ 1 := by
              have : (⟨r.val, by omega⟩ : Fin n) = r := Fin.ext rfl
              rw [← this]; exact hc.1
            rw [hp] at h1; simp [fig2Rank] at h1; omega
          · right; exact ⟨j₀, (howner_iff j₀).2 hj₀⟩
        · intro j'
          by_cases hjr' : j' = jr
          · subst j'
            have hc := hInv.comp_ok jr
            dsimp only [jr] at hc
            rw [hreg_r]
            have hrpos := slotOf_pos (Ne.symm hjr)
            have hrlt := slotOf_lt r.isLt hj (Ne.symm hjr)
            have hrn_lt : n + slotOf r.val j - 1 < 2 * n - 1 := by omega
            have hrne : (⟨j, by omega⟩ : Fin n) ≠ r := fun h => hjr (congrArg Fin.val h)
            cases hsj : status jr with
            | untouched =>
              simp only [status', hsj, ↓reduceIte, and_self]
              rw [hsj] at hc
              refine ⟨Ne.symm hjr, ?_, ?_, ?_, ?_⟩
              · dsimp only [jr]; rw [hpr]; simp [fig2Rank]
              · dsimp only [jr]; simp [applyBitVec, fig2OrMask, applyBit_or_true]
              · intro _
                have h0lt : 0 < n := hn
                simp [applyBitVec, applyBit, hc.2.2, fig2InitBits, decide_eq_true h0lt]
              · intro hge
                exfalso
                dsimp only [jr] at hge
                rw [hst_ne _ hrne] at hge
                have := hc.1; omega
            | ownerWon =>
              simp only [status', hsj, reduceCtorEq, and_false, ↓reduceIte]
              rw [hsj] at hc
              refine ⟨?_, ?_, ?_⟩
              · dsimp only [jr]; rw [hst_ne _ hrne]; exact hc.1
              · have h0mask : fig2OrMask n r.val j ⟨0, by omega⟩ = false := by
                  simp only [fig2OrMask, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
                simp [applyBitVec, applyBit, hc.2.1, h0mask]
              · intro x hx hbit
                simp only [applyBitVec, applyBit] at hbit ⊢
                rcases Bool.or_eq_true_iff.1 hbit with hold | hmask
                · rw [hc.2.2 x hx hold]; simp
                · simp only [fig2OrMask, Bool.or_eq_true, decide_eq_true_eq] at hmask
                  rcases hmask with hlt | heq
                  · exfalso; omega
                  · have hxeq : x.val = slotOf r.val j := by omega
                    have hmx : fig2OrMask n r.val j ⟨x.val, by omega⟩ = true := by
                      simp [fig2OrMask, hxeq]
                    simp [hmx]
            | otherWon k₀ =>
              simp only [status', hsj, reduceCtorEq, and_false, ↓reduceIte]
              rw [hsj] at hc
              have hkne : k₀ ≠ r := by
                intro heq; subst k₀; have := hc.2.1; rw [hp] at this; simp [fig2Rank] at this
              have hkval : k₀.val ≠ r.val := fun h => hkne (Fin.ext h)
              have hkpos := slotOf_pos hc.1
              have hklt := slotOf_lt k₀.isLt hj hc.1
              refine ⟨hc.1, ?_, ?_, ?_, ?_⟩
              · dsimp only [jr]; rw [hst_ne k₀ hkne]; exact hc.2.1
              · dsimp only [jr]; have hb := hc.2.2.1
                simp only [applyBitVec, applyBit]; rw [hb]; simp
              · intro hle
                dsimp only [jr] at hle ⊢
                rw [hst_ne _ hrne] at hle
                have hb := hc.2.2.2.1 hle
                simp only [applyBitVec, applyBit]; rw [hb]; simp
              · intro hge
                dsimp only [jr] at hge ⊢
                rw [hst_ne _ hrne] at hge
                have hmask0 : fig2OrMask n r.val j ⟨slotOf k₀.val j, by omega⟩ = false := by
                  simp only [fig2OrMask, Bool.or_eq_false_iff, decide_eq_false_iff_not]
                  constructor
                  · intro heq; exact hkval (slotOf_inj hc.1 (Ne.symm hjr) heq)
                  · omega
                simp [applyBitVec, applyBit, hc.2.2.2.2 hge, hmask0]
          · have hjval : j'.val ≠ j := fun h => hjr' (Fin.ext h)
            have hstj : status' j' = status j' := by simp [status', hjr']
            have hc := hInv.comp_ok j'
            rw [hreg_ne j' hjval, hstj]
            cases hsj : status j' with
            | untouched =>
              rw [hsj] at hc
              refine ⟨?_, ?_, hc.2.2⟩
              · by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
                · exfalso; have h1 := hc.1; rw [hrj', hp] at h1; simp [fig2Rank] at h1; omega
                · rw [hst_ne _ hrj']; exact hc.1
              · intro k hkj
                by_cases hrk : k = r
                · subst k
                  have hle := hc.2.1 r hkj
                  rw [hp] at hle; simp [fig2Rank] at hle
                  rw [hpr]; simp [fig2Rank]; omega
                · rw [hst_ne k hrk]; exact hc.2.1 k hkj
            | ownerWon =>
              rw [hsj] at hc
              refine ⟨?_, hc.2.1, hc.2.2⟩
              by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
              · rw [hrj', hpr]; simp [fig2Rank]
              · rw [hst_ne _ hrj']; exact hc.1
            | otherWon k₀ =>
              rw [hsj] at hc
              refine ⟨hc.1, ?_, hc.2.2.1, ?_, ?_⟩
              · by_cases hrk : k₀ = r
                · subst k₀; rw [hpr]; have := hc.2.1; rw [hp] at this; simp [fig2Rank] at this ⊢; omega
                · rw [hst_ne k₀ hrk]; exact hc.2.1
              · intro hle
                apply hc.2.2.2.1
                by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
                · exfalso; rw [hrj', hpr] at hle; simp [fig2Rank] at hle; omega
                · rw [hst_ne _ hrj'] at hle; exact hle
              · intro hge
                apply hc.2.2.2.2
                by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
                · rw [hrj', hp]; simp [fig2Rank]
                · rw [hst_ne _ hrj'] at hge; exact hge
        · intro i
          constructor
          · intro hge j'
            by_cases hir : i = r
            · subst hir; exfalso; rw [hpr] at hge; simp [fig2Rank] at hge; omega
            · rw [hst_ne i hir] at hge
              rw [hmono j' (fig2_all_touched_of_read hInv hge j')]
              exact (hInv.read_ok i).1 hge j'
          · intro j' out hij
            by_cases hir : i = r
            · subst hir; rw [hpr] at hij; cases hij
            · rw [hst_ne i hir] at hij
              rw [hwinner_eq j']
              exact (hInv.read_ok i).2 j' out hij
        · intro i j' hj' out hij
          by_cases hir : i = r
          · subst hir; rw [hpr] at hij; cases hij
          · rw [hst_ne i hir] at hij
            exact (howner_iff ⟨j', hj'⟩).2 (hInv.readWin_ok i j' hj' out hij)
        · intro i hij j'
          by_cases hir : i = r
          · subst hir; rw [hpr] at hij; cases hij
          · rw [hst_ne i hir] at hij
            intro hw
            exact hInv.readLast_ok i hij j' ((howner_iff j').1 hw)
        · intro i v hij
          by_cases hir : i = r
          · subst hir; rw [hpr] at hij; cases hij
          · rw [hst_ne i hir] at hij
            rw [hwinner_eq (n - 1)]
            exact hInv.done_ok i v hij
    · have hdec : (fig2Algo hn V).decided (C.procState r) = none := by simp [fig2Algo, hp]
      have hact : (fig2Algo hn V).nextAct r (C.procState r) = none := by simp [fig2Algo, hp, hj]
      exact ⟨status, fig2_step_local_inv hInv hdec hact, fun _ _ => rfl⟩
  | readAndOr j out =>
    by_cases hj : j < n - 1
    · obtain ⟨hobj, hpr⟩ := fig2_step_readAndOr C hp hj
      by_cases hwon : fig2Won n hn (fig2GetReg C.objVal ⟨j, hj⟩) = true
      · simp only [hwon, ↓reduceIte] at hpr
        refine ⟨status, fig2_read_preserve hInv hobj hst_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
        · rw [hpr]; exact hinp
        · rw [hpr]; simp [Fig2ValidPhase, hj]
        · rw [hp]; simp [fig2Rank]
        · rw [hpr, hp]; simp [fig2Rank]
        · intro _ _ hij; rw [hpr] at hij; cases hij
        · intro j' hj' out' hij
          rw [hpr] at hij; cases hij
          cases hsj : status ⟨j, hj'⟩ with
          | ownerWon => rfl
          | untouched =>
            exact absurd hsj (fig2_all_touched_of_read hInv (by rw [hp]; simp [fig2Rank]) _)
          | otherWon k₀ =>
            have := fig2Won_eq_false_of_otherWon hInv hsj
            rw [this] at hwon; cases hwon
        · intro hij; rw [hpr] at hij; cases hij
        · intro _ hij; rw [hpr] at hij; cases hij
      · have hwon_f : fig2Won n hn (fig2GetReg C.objVal ⟨j, hj⟩) = false :=
          Bool.eq_false_iff.2 hwon
        simp only [hwon_f, Bool.false_eq_true, ↓reduceIte] at hpr
        refine ⟨status, fig2_read_preserve hInv hobj hst_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
        · rw [hpr]; exact hinp
        · rw [hpr]; simp [Fig2ValidPhase]; omega
        · rw [hp]; simp [fig2Rank]
        · rw [hpr, hp]; simp [fig2Rank]
        · intro j' out' hij
          rw [hpr] at hij; cases hij
          have heq := (hInv.read_ok r).2 j out hp
          have hnot_own : status ⟨j, hj⟩ ≠ .ownerWon := fun hw => by
            have := fig2Won_eq_true_of_ownerWon hInv hw
            rw [this] at hwon_f; cases hwon_f
          rw [heq]
          simp only [fig2WinnerUpTo, hj, ↓reduceDIte, hnot_own, ↓reduceIte]
        · intro _ _ _ hij; rw [hpr] at hij; cases hij
        · intro hij; rw [hpr] at hij; cases hij
        · intro _ hij; rw [hpr] at hij; cases hij
    · have hdec : (fig2Algo hn V).decided (C.procState r) = none := by simp [fig2Algo, hp]
      have hact : (fig2Algo hn V).nextAct r (C.procState r) = none := by simp [fig2Algo, hp, hj]
      exact ⟨status, fig2_step_local_inv hInv hdec hact, fun _ _ => rfl⟩
  | readWinIn j out =>
    by_cases hj : j < n - 1
    · obtain ⟨hobj, hpr⟩ := fig2_step_readWinIn C hp hj
      have hown : status ⟨j, hj⟩ = .ownerWon := hInv.readWin_ok r j hj out hp
      have hcomp := hInv.comp_ok ⟨j, hj⟩
      rw [hown] at hcomp
      have hget : fig2GetIn C.objVal ⟨j, by omega⟩ = some (inp ⟨j, by omega⟩) :=
        (hInv.proc_ok ⟨j, by omega⟩).2.2.1 (by dsimp only at hcomp; have := hcomp.1; omega)
      rw [hget] at hpr
      refine ⟨status, fig2_read_preserve hInv hobj hst_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
      · rw [hpr]; exact hinp
      · rw [hpr]; simp [Fig2ValidPhase]; omega
      · rw [hp]; simp [fig2Rank]; omega
      · rw [hpr, hp]; simp [fig2Rank]
      · intro j' out' hij
        rw [hpr] at hij; cases hij
        unfold fig2WinnerUpTo; simp [hj, hown]
      · intro _ _ _ hij; rw [hpr] at hij; cases hij
      · intro hij; rw [hpr] at hij; cases hij
      · intro _ hij; rw [hpr] at hij; cases hij
    · have hdec : (fig2Algo hn V).decided (C.procState r) = none := by simp [fig2Algo, hp]
      have hact : (fig2Algo hn V).nextAct r (C.procState r) = none := by simp [fig2Algo, hp, hj]
      exact ⟨status, fig2_step_local_inv hInv hdec hact, fun _ _ => rfl⟩
  | readLastIn =>
    obtain ⟨hobj, hpr⟩ := fig2_step_readLastIn C hp
    have hnone_own : ∀ j : Fin (n - 1), status j ≠ .ownerWon := hInv.readLast_ok r hp
    have hwin_none : fig2WinnerUpTo status inp (n - 1) = none :=
      (fig2WinnerUpTo_eq_none_iff status inp (n - 1)).2 fun j _ => hnone_own j
    have hlast_rank : 1 ≤ fig2Rank n (C.procState ⟨n - 1, by omega⟩).phase := by
      by_contra h0
      have hzero : fig2Rank n (C.procState ⟨n - 1, by omega⟩).phase = 0 := by omega
      rcases hInv.last_guard hzero with hall | ⟨j₀, hj₀⟩
      · exact fig2_all_touched_of_read hInv (by rw [hp]; simp [fig2Rank]; omega) ⟨0, by
          have : 1 < n := by
            by_contra hn1
            have hreq : (⟨n - 1, by omega⟩ : Fin n) = r := Fin.ext (by omega)
            rw [hreq, hp] at hzero
            simp [fig2Rank] at hzero
          omega⟩ (hall _)
      · exact hnone_own j₀ hj₀
    have hget : fig2GetIn C.objVal ⟨n - 1, by omega⟩ = some (inp ⟨n - 1, by omega⟩) :=
      (hInv.proc_ok ⟨n - 1, by omega⟩).2.2.1 hlast_rank
    rw [hget] at hpr
    refine ⟨status, fig2_read_preserve hInv hobj hst_ne ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
    · rw [hpr]; exact hinp
    · rw [hpr]; simp [Fig2ValidPhase]
    · rw [hp]; simp [fig2Rank]; omega
    · rw [hpr]; try rw [hp]; simp [fig2Rank]
    · intro _ _ hij; rw [hpr] at hij; cases hij
    · intro _ _ _ hij; rw [hpr] at hij; cases hij
    · intro hij; rw [hpr] at hij; cases hij
    · intro v hij; rw [hpr] at hij; cases hij; rw [hwin_none]; rfl

private theorem fig2_exec_inv {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V)
    (α : List (Fin n)) :
    ∃ status : Fin (n - 1) → CompStatus n,
      Fig2Inv hn inp ((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) α) status := by
  induction α using List.reverseRecOn with
  | nil => exact ⟨_, fig2_init_inv hn inp⟩
  | append_singleton α r ih =>
    obtain ⟨status, hInv⟩ := ih
    obtain ⟨status', hInv', _⟩ := fig2_step_inv hInv r
    rw [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    exact ⟨status', hInv'⟩

private theorem fig2_decided_eq {n : ℕ} (hn : 1 ≤ n) {V : Type}
    (s : (fig2Algo hn V).State) (v : V) :
    (fig2Algo hn V).decided s = some v ↔ s.phase = .done v := by
  cases h : s.phase <;> simp [fig2Algo, h]

/-- Lemma 1 (Figure 2 Validity): every decided value is some process's input. -/
theorem fig2_validity {n : ℕ} (hn : 1 ≤ n) (V : Type) : (fig2Algo hn V).Validity := by
  intro inp α p v hdec
  obtain ⟨status, hInv⟩ := fig2_exec_inv hn inp α
  rw [fig2_decided_eq hn] at hdec
  exact (hInv.done_ok p v hdec).2

/-- Lemma 2 (Figure 2 Agreement): no two processes decide distinct values. -/
theorem fig2_agreement {n : ℕ} (hn : 1 ≤ n) (V : Type) : AlgoAgreement (fig2Algo hn V) := by
  intro C hC p q u v hu hv
  rcases hC with ⟨inp, α, rfl⟩
  obtain ⟨status, hInv⟩ := fig2_exec_inv hn inp α
  rw [fig2_decided_eq hn] at hu hv
  rw [(hInv.done_ok p u hu).1, (hInv.done_ok q v hv).1]

private theorem fig2_step_rank_advance {n : ℕ} (hn : 1 ≤ n) {V : Type}
    (C : DetConfig (fig2Algo hn V)) (r : Fin n)
    (hvalid : Fig2ValidPhase n r (C.procState r).phase) :
    ((fig2Algo hn V).decided (C.procState r)).isSome ∨
      fig2Rank n (C.procState r).phase + 1 ≤
        fig2Rank n (((fig2Algo hn V).step C r).procState r).phase := by
  cases hp : (C.procState r).phase with
  | done v =>
    left; simp [fig2Algo, hp]
  | writeIn =>
    right
    obtain ⟨hpr, _⟩ := fig2_step_writeIn C hp
    by_cases hlt : r.val < n - 1 <;> simp [hpr, hlt, fig2Rank]
  | doAnd =>
    right
    simp only [Fig2ValidPhase, hp] at hvalid
    obtain ⟨hpr, _⟩ := fig2_step_doAnd C hp hvalid
    simp [hpr, fig2Rank]
  | doOr j =>
    right
    by_cases hj : j < n - 1
    · by_cases hjr : j = r.val
      · have hstep : ((fig2Algo hn V).step C r).procState r =
            { (C.procState r) with phase := .doOr (j + 1) } := by
          unfold DetAlgo.step fig2Algo
          simp only [hp, hj, ↓reduceDIte]; simp only [hjr, ↓reduceIte, Function.update_self]
        simp [hstep, fig2Rank]
      · obtain ⟨hpr, _⟩ := fig2_step_doOr C hp hj hjr
        simp [hpr, fig2Rank]
    · have hstep : ((fig2Algo hn V).step C r).procState r =
          { (C.procState r) with phase := .readAndOr 0 none } := by
        unfold DetAlgo.step fig2Algo; simp [hp, hj]
      simp only [Fig2ValidPhase, hp] at hvalid
      simp [hstep, fig2Rank]; omega
  | readAndOr j out =>
    right
    by_cases hj : j < n - 1
    · obtain ⟨_, hpr⟩ := fig2_step_readAndOr C hp hj
      by_cases hwon : fig2Won n hn (fig2GetReg C.objVal ⟨j, hj⟩) = true
      · simp [hpr, hwon, fig2Rank]
      · simp [hpr, Bool.eq_false_iff.2 hwon, fig2Rank]
    · rw [hp] at hvalid; simp only [Fig2ValidPhase] at hvalid
      cases out <;> simp [DetAlgo.step, fig2Algo, hp, hj, fig2Rank] <;> omega
  | readWinIn j out =>
    right
    simp only [Fig2ValidPhase, hp] at hvalid
    obtain ⟨_, hpr⟩ := fig2_step_readWinIn C hp hvalid
    cases hg : fig2GetIn C.objVal ⟨j, by omega⟩ <;> simp [hpr, hg, fig2Rank] <;> omega
  | readLastIn =>
    right
    obtain ⟨_, hpr⟩ := fig2_step_readLastIn C hp
    cases hg : fig2GetIn C.objVal ⟨n - 1, by omega⟩ <;> simp [hpr, hg, fig2Rank]

/-- Lemma 3 (Figure 2 Wait-Freedom): every process decides within at most `3n + 2` of its own steps. -/
theorem fig2_waitFree {n : ℕ} (hn : 1 ≤ n) (V : Type) : AlgoWaitFree (fig2Algo hn V) := by
  refine waitFree_of_bounded (fig2Algo hn V) (3 * n + 2) fun inp α p hcnt => ?_
  have hprog : ∀ β : List (Fin n),
      ((fig2Algo hn V).decided
        (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) β).procState p)).isSome ∨
      β.count p ≤ fig2Rank n
        (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) β).procState p).phase := by
    intro β
    induction β using List.reverseRecOn with
    | nil => right; simp [DetAlgo.initConfig, fig2Algo, fig2Rank]
    | append_singleton β q ih =>
      obtain ⟨status, hInv⟩ := fig2_exec_inv hn inp β
      rw [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
      rcases ih with hdone | hle
      · left
        cases hdec : (fig2Algo hn V).decided
            (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) β).procState p) with
        | none => simp [hdec] at hdone
        | some v =>
          have hmono := (fig2Algo hn V).exec_decided_mono _ [q] hdec
          have hmono' : (fig2Algo hn V).decided
              (((fig2Algo hn V).step
                ((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) β) q).procState p) =
              some v := hmono
          rw [hmono']; rfl
      · by_cases hqp : q = p
        · subst q
          rcases fig2_step_rank_advance hn _ p (hInv.proc_ok p).2.1 with hdec | hadv
          · left
            cases h0 : (fig2Algo hn V).decided
                (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) β).procState p) with
            | none => simp [h0] at hdec
            | some v =>
              have hmono := (fig2Algo hn V).exec_decided_mono _ [p] h0
              have hmono' : (fig2Algo hn V).decided
                  (((fig2Algo hn V).step
                    ((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) β) p).procState p) =
                  some v := hmono
              rw [hmono']; rfl
          · right
            rw [List.count_append, List.count_cons_self, List.count_nil]
            omega
        · right
          rw [List.count_append, List.count_cons, beq_false_of_ne hqp,
            List.count_nil, (fig2Algo hn V).step_procState_ne _ q (Ne.symm hqp)]
          simp only [Bool.false_eq_true, ↓reduceIte]
          omega
  rcases hprog α with hdone | hle
  · exact hdone
  · obtain ⟨status, hInv⟩ := fig2_exec_inv hn inp α
    have hval := (hInv.proc_ok p).2.1
    have hge : 3 * n + 2 ≤ fig2Rank n
        (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) α).procState p).phase :=
      le_trans hcnt hle
    cases hp : (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) α).procState p).phase with
    | writeIn => rw [hp] at hge; simp [fig2Rank] at hge
    | doAnd => rw [hp] at hge; simp [fig2Rank] at hge
    | doOr j => rw [hp] at hval hge; simp [Fig2ValidPhase, fig2Rank] at hval hge; omega
    | readAndOr j _ => rw [hp] at hval hge; simp [Fig2ValidPhase, fig2Rank] at hval hge; omega
    | readWinIn j _ => rw [hp] at hval hge; simp [Fig2ValidPhase, fig2Rank] at hval hge; omega
    | readLastIn => rw [hp] at hge; simp [fig2Rank] at hge
    | done v =>
      have : (fig2Algo hn V).decided
          (((fig2Algo hn V).exec ((fig2Algo hn V).initConfig inp) α).procState p) = some v :=
        (fig2_decided_eq hn _ v).2 hp
      rw [this]; rfl

/-- Theorem 4 (Figure 2 Wait-Free Consensus): for every `1 ≤ n` and proposal type `Val`,
Figure 2 solves `n`-process wait-free consensus using `IN[0..n-1]` (`Option Val`) and `(n - 1)`
`(2n - 1)`-bit `AND/OR` registers. -/
theorem fig2_solves_waitFreeConsensus {n : ℕ} (hn : 1 ≤ n) (Val : Type) :
    SolvesWaitFreeConsensus (fig2Algo hn Val) where
  validity := fig2_validity hn Val
  agreement := fig2_agreement hn Val
  waitFree := fig2_waitFree hn Val

/-- Corollary 5 (Lower bound on `CN(AND/OR_x)`): for `1 ≤ x`, `x`-bit `AND/OR` registers
plus read/write registers solve wait-free consensus for `n ≤ max 1 ((x + 1) / 2)`. -/
theorem corollary5_andOr_cn_ge {x : ℕ} (hx : 1 ≤ x) (Val : Type) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ max 1 ((x + 1) / 2)) :
    BitwiseConsensusSolvable andOrAllowed x n Val := by
  by_cases hn_one : n = 1
  · subst n; exact bitwiseConsensusSolvable_one andOrAllowed x Val
  · have h2 : 2 ≤ n := by omega
    have hx_ge : 2 * n - 1 ≤ x := by
      have : max 1 ((x + 1) / 2) = (x + 1) / 2 := Nat.max_eq_right (by omega)
      omega
    let obj₂ : Fin (numObjs n) → ObjSpec := fun o =>
      if o.val < n then rwRegSpec (Option Val) none
      else AndOrRegSpec x (padInit (fig2InitBits n) false)
    let sim : ∀ o : Fin (numObjs n), ObjSimSpec (fig2Obj n Val o) (obj₂ o) := fun o => by
      dsimp only [obj₂]
      split_ifs with ho
      · exact cast (congrArg (fun S => ObjSimSpec S _) (fig2Obj_eq_of_lt ho).symm)
          (ObjSimSpec.refl _)
      · exact cast (congrArg (fun S => ObjSimSpec S _) (fig2Obj_eq_of_not_lt ho).symm)
          (padAndOrSim hx_ge (fig2InitBits n))
    refine ⟨numObjs n, obj₂, ?_, simDetAlgo sim (fig2Algo hn1 Val),
      simDetAlgo_preserves_waitFreeConsensus sim (fig2_solves_waitFreeConsensus hn1 Val)⟩
    intro o
    dsimp only [obj₂]
    split_ifs with ho
    · left; exact rwRegSpec_isRWLikeSpec (Option Val) none
    · right; exact ⟨andOrRegSpecView x (padInit (fig2InitBits n) false)⟩

/-- Direct witness for `2 * n - 1 ≤ x` (`n ≥ 1`): `x`-bit `AND/OR` solves `n`-process
consensus. -/
theorem andOr_solves_le_half_succ {n x : ℕ} (hn : 1 ≤ n) (hx : 2 * n - 1 ≤ x) (Val : Type) :
    BitwiseConsensusSolvable andOrAllowed x n Val :=
  corollary5_andOr_cn_ge (by omega) Val hn (le_trans (by omega) (le_max_right 1 ((x + 1) / 2)))

end Figure2AndOrAlgorithm

/-! ## Section 3: Figure 3 `n`-Bit `OR/XOR`, `AND/OR/XOR`, and `AND/XOR` Wait-Free Consensus -/

section Figure3XorAlgorithms

/-- Polarized `n`-bit competition register specification for Figure 3:
- `pol = false` (`OR/XOR`): `[0, ..., 0]`-initialized `OrXorRegSpec` (owner `xor`, peers `or`);
- `pol = true` (`AND/XOR`): `[1, ..., 1]`-initialized `AndXorRegSpec` (owner `xor`, peers `and`). -/
def fig3RegSpec (pol : Bool) (n : ℕ) : ObjSpec :=
  if pol then AndXorRegSpec n (fun _ => true) else OrXorRegSpec n (fun _ => false)

private def fig3ToVec : (pol : Bool) → {n : ℕ} → (fig3RegSpec pol n).Dom → (Fin n → Bool)
  | true, _, d => d
  | false, _, d => d

private def fig3RespToOpt : (pol : Bool) → {n : ℕ} →
    (fig3RegSpec pol n).Resp → Option (Fin n → Bool)
  | true, _, r => r
  | false, _, r => r

/-- Owner `[1, ..., 1]` `xor` operation on `fig3RegSpec pol n`. -/
def fig3XorOp : (pol : Bool) → (n : ℕ) → (fig3RegSpec pol n).Op
  | true, _ => AndXorOp.xor (fun _ => true)
  | false, _ => OrXorOp.xor (fun _ => true)

/-- Non-owner challenger operation on `fig3RegSpec pol n` flipping slot `slotOf i j` to `!pol`. -/
def fig3ChalOp : (pol : Bool) → (n i j : ℕ) → (fig3RegSpec pol n).Op
  | true, _, i, j => AndXorOp.and (fun b => !decide (b.val = slotOf i j))
  | false, _, i, j => OrXorOp.or (fun b => decide (b.val = slotOf i j))

/-- Read operation on `fig3RegSpec pol n`. -/
def fig3ReadOp : (pol : Bool) → (n : ℕ) → (fig3RegSpec pol n).Op
  | true, _ => AndXorOp.read
  | false, _ => OrXorOp.read

private theorem fig3XorOp_spec (pol : Bool) (n : ℕ) (d : (fig3RegSpec pol n).Dom) :
    fig3ToVec pol ((fig3RegSpec pol n).spec d (fig3XorOp pol n)).1 =
      fun b => !(fig3ToVec pol d b) := by
  cases pol <;> funext b <;>
    simp [fig3RegSpec, fig3XorOp, fig3ToVec, AndXorRegSpec, OrXorRegSpec, applyBitVec, applyBit]

private theorem fig3ChalOp_spec (pol : Bool) (n i j : ℕ) (d : (fig3RegSpec pol n).Dom) :
    fig3ToVec pol ((fig3RegSpec pol n).spec d (fig3ChalOp pol n i j)).1 =
      fun b => if b.val = slotOf i j then !pol else fig3ToVec pol d b := by
  cases pol <;> funext b <;> by_cases h : b.val = slotOf i j <;>
    simp [fig3RegSpec, fig3ChalOp, fig3ToVec, AndXorRegSpec, OrXorRegSpec, applyBitVec,
      applyBit, h]

private theorem fig3ReadOp_spec (pol : Bool) (n : ℕ) (d : (fig3RegSpec pol n).Dom) :
    ((fig3RegSpec pol n).spec d (fig3ReadOp pol n)).1 = d ∧
    fig3RespToOpt pol ((fig3RegSpec pol n).spec d (fig3ReadOp pol n)).2 =
      some (fig3ToVec pol d) := by
  cases pol <;> exact ⟨rfl, rfl⟩

/-- Winner test at lines (20)–(21) of Figure 3 (polarized): all bits equal `!pol`. -/
def fig3Won (pol : Bool) (n : ℕ) (arr : Fin n → Bool) : Bool :=
  decide (∀ b : Fin n, arr b = !pol)

/-- Shared objects for polarized Figure 3: `IN[0..n-1]` (`Option V`) and `(n - 1)` `n`-bit
`OR/XOR` or `[1,...,1]`-initialized `AND/XOR` registers. -/
def fig3PolObj (pol : Bool) (n : ℕ) (V : Type) (o : Fin (numObjs n)) : ObjSpec :=
  if o.val < n then rwRegSpec (Option V) none else fig3RegSpec pol n

/-- Every `fig3PolObj false n V` object belongs to `BitwiseSystem orXorAllowed n`. -/
theorem fig3PolObj_orXorSystem (n : ℕ) (V : Type) :
    BitwiseSystem orXorAllowed n (fig3PolObj false n V) := by
  intro o; unfold fig3PolObj; split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option V) none
  · right; exact ⟨orXorRegSpecView n (fun _ => false)⟩

/-- Every `fig3PolObj true n V` object belongs to `BitwiseSystem andXorAllowed n`. -/
theorem fig3PolObj_andXorSystem (n : ℕ) (V : Type) :
    BitwiseSystem andXorAllowed n (fig3PolObj true n V) := by
  intro o; unfold fig3PolObj; split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option V) none
  · right; exact ⟨andXorRegSpecView n (fun _ => true)⟩

/-- Every `fig3PolObj false n V` object also belongs to `BitwiseSystem andOrXorAllowed n`. -/
theorem fig3PolObj_andOrXorSystem (n : ℕ) (V : Type) :
    BitwiseSystem andOrXorAllowed n (fig3PolObj false n V) := by
  intro o; unfold fig3PolObj; split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option V) none
  · right
    let v := orXorRegSpecView n (fun _ => false)
    exact ⟨{ v with opAllowed := fun op => by cases op <;> trivial }⟩

/-- Local control phase of a process executing polarized Figure 3. -/
inductive Fig3Phase (V : Type) where
  | writeIn : Fig3Phase V
  | doXor : Fig3Phase V
  | doChal (j : ℕ) : Fig3Phase V
  | readReg (j : ℕ) (out : Option V) : Fig3Phase V
  | readWinIn (j : ℕ) (out : Option V) : Fig3Phase V
  | readLastIn : Fig3Phase V
  | done (v : V) : Fig3Phase V

/-- Local process state of polarized Figure 3. -/
structure Fig3State (V : Type) where
  -- Initial proposal of the process.
  input : V
  -- Current control location in Figure 3.
  phase : Fig3Phase V

/-- Monotonic step rank of a `Fig3Phase`, bounded by `3 * n + 2`. -/
def fig3Rank {V : Type} (n : ℕ) : Fig3Phase V → ℕ
  | .writeIn => 0
  | .doXor => 1
  | .doChal j => 2 + j
  | .readReg j _ => (n + 2) + 2 * j
  | .readWinIn j _ => (n + 2) + 2 * j + 1
  | .readLastIn => 3 * n + 1
  | .done _ => 3 * n + 2

private theorem fig3Obj_in_eq (pol : Bool) {n : ℕ} {V : Type} (i : Fin n) :
    fig3PolObj pol n V (inIdx i) = rwRegSpec (Option V) none := by
  unfold fig3PolObj inIdx; split_ifs with h; rfl; exact absurd i.isLt h

private theorem fig3Obj_reg_eq (pol : Bool) {n : ℕ} {V : Type} (j : Fin (n - 1)) :
    fig3PolObj pol n V (regIdx j) = fig3RegSpec pol n := by
  unfold fig3PolObj regIdx; split_ifs with h; dsimp at h; omega; rfl

private theorem fig3Obj_eq_of_lt (pol : Bool) {n : ℕ} {V : Type} {o : Fin (numObjs n)}
    (ho : o.val < n) : fig3PolObj pol n V o = rwRegSpec (Option V) none := by
  unfold fig3PolObj; split_ifs; rfl

private theorem fig3Obj_eq_of_not_lt (pol : Bool) {n : ℕ} {V : Type} {o : Fin (numObjs n)}
    (ho : ¬ o.val < n) : fig3PolObj pol n V o = fig3RegSpec pol n := by
  unfold fig3PolObj; split_ifs; rfl

private def fig3MkInOp (pol : Bool) {n : ℕ} {V : Type} (i : Fin n) (op : RegOp (Option V)) :
    (fig3PolObj pol n V (inIdx i)).Op :=
  cast (congrArg ObjSpec.Op (fig3Obj_in_eq pol i).symm) op

private def fig3MkRegOp (pol : Bool) {n : ℕ} {V : Type} (j : Fin (n - 1))
    (op : (fig3RegSpec pol n).Op) : (fig3PolObj pol n V (regIdx j)).Op :=
  cast (congrArg ObjSpec.Op (fig3Obj_reg_eq pol j).symm) op

private def fig3AsInResp (pol : Bool) {n : ℕ} {V : Type} {o : Fin (numObjs n)} (ho : o.val < n)
    (resp : (fig3PolObj pol n V o).Resp) : Option (Option V) :=
  cast (congrArg ObjSpec.Resp (fig3Obj_eq_of_lt pol ho)) resp

private def fig3AsRegResp (pol : Bool) {n : ℕ} {V : Type} {o : Fin (numObjs n)}
    (ho : ¬ o.val < n) (resp : (fig3PolObj pol n V o).Resp) : Option (Fin n → Bool) :=
  fig3RespToOpt pol (cast (congrArg ObjSpec.Resp (fig3Obj_eq_of_not_lt pol ho)) resp)

private def fig3GetIn (pol : Bool) {n : ℕ} {V : Type}
    (objVal : (o : Fin (numObjs n)) → (fig3PolObj pol n V o).Dom) (i : Fin n) : Option V :=
  cast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol i)) (objVal (inIdx i))

private def fig3GetReg (pol : Bool) {n : ℕ} {V : Type}
    (objVal : (o : Fin (numObjs n)) → (fig3PolObj pol n V o).Dom) (j : Fin (n - 1)) :
    Fin n → Bool :=
  fig3ToVec pol (cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol j)) (objVal (regIdx j)))

/-- Wait-free polarized Figure 3 consensus algorithm (`pol = false`: `n`-bit `OR/XOR`;
`pol = true`: `n`-bit `[1,...,1]`-initialized `AND/XOR`). -/
def fig3PolAlgo {n : ℕ} (pol : Bool) (hn : 1 ≤ n) (V : Type) :
    DetAlgo n (numObjs n) (fig3PolObj pol n V) V V where
  State := Fig3State V
  initState := fun _ v => ⟨v, .writeIn⟩
  decided := fun s => match s.phase with | .done v => some v | _ => none
  nextAct := fun i s =>
    match s.phase with
    | .writeIn => some ⟨inIdx i, fig3MkInOp pol i (.write (some s.input))⟩
    | .doXor =>
      if hi : i.val < n - 1 then
        some ⟨regIdx ⟨i.val, hi⟩, fig3MkRegOp pol ⟨i.val, hi⟩ (fig3XorOp pol n)⟩
      else none
    | .doChal j =>
      if hj : j < n - 1 then
        if j = i.val then none
        else some ⟨regIdx ⟨j, hj⟩, fig3MkRegOp pol ⟨j, hj⟩ (fig3ChalOp pol n i.val j)⟩
      else none
    | .readReg j _ =>
      if hj : j < n - 1 then
        some ⟨regIdx ⟨j, hj⟩, fig3MkRegOp pol ⟨j, hj⟩ (fig3ReadOp pol n)⟩
      else none
    | .readWinIn j _ =>
      if hj : j < n - 1 then
        some ⟨inIdx ⟨j, by omega⟩, fig3MkInOp pol ⟨j, by omega⟩ .read⟩
      else none
    | .readLastIn => some ⟨inIdx ⟨n - 1, by omega⟩, fig3MkInOp pol ⟨n - 1, by omega⟩ .read⟩
    | .done _ => none
  stepLocal := fun _ s =>
    match s.phase with
    | .doXor => { s with phase := .doChal 0 }
    | .doChal j => if j < n - 1 then { s with phase := .doChal (j + 1) } else { s with phase := .readReg 0 none }
    | .readReg _ out =>
      match out with
      | some v => { s with phase := .done v }
      | none => { s with phase := .readLastIn }
    | _ => s
  stepObj := fun i s o resp =>
    match s.phase with
    | .writeIn => { s with phase := if i.val < n - 1 then .doXor else .doChal 0 }
    | .doXor => { s with phase := .doChal 0 }
    | .doChal j => { s with phase := .doChal (j + 1) }
    | .readReg j out =>
      if ho : o.val < n then { s with phase := .readReg (j + 1) out }
      else
        match fig3AsRegResp pol ho resp with
        | some arr =>
          if fig3Won pol n arr then { s with phase := .readWinIn j out }
          else { s with phase := .readReg (j + 1) out }
        | none => { s with phase := .readReg (j + 1) out }
    | .readWinIn j out =>
      if ho : o.val < n then
        match fig3AsInResp pol ho resp with
        | some (some w) => { s with phase := .readReg (j + 1) (some w) }
        | _ => { s with phase := .readReg (j + 1) out }
      else { s with phase := .readReg (j + 1) out }
    | .readLastIn =>
      if ho : o.val < n then
        match fig3AsInResp pol ho resp with
        | some (some w) => { s with phase := .done w }
        | _ => { s with phase := .done s.input }
      else { s with phase := .done s.input }
    | .done _ => s
  stepLocal_decided_mono := fun _ s v h => by
    cases hp : s.phase <;> simp [hp] at h ⊢; exact h
  stepObj_decided_mono := fun _ s _ _ v h => by
    cases hp : s.phase <;> simp [hp] at h ⊢; exact h

private theorem fig3MkInOp_spec (pol : Bool) {n : ℕ} {V : Type} (i : Fin n)
    (op : RegOp (Option V)) (d : (fig3PolObj pol n V (inIdx i)).Dom) :
    cast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol i))
      (((fig3PolObj pol n V (inIdx i)).spec d (fig3MkInOp pol i op)).1) =
      ((rwRegSpec (Option V) none).spec
        (cast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol i)) d) op).1 ∧
    fig3AsInResp pol (by unfold inIdx; exact i.isLt)
      (((fig3PolObj pol n V (inIdx i)).spec d (fig3MkInOp pol i op)).2) =
      ((rwRegSpec (Option V) none).spec
        (cast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol i)) d) op).2 :=
  objEq_spec (fig3Obj_in_eq pol i) d op

private theorem fig3MkRegOp_spec (pol : Bool) {n : ℕ} {V : Type} (j : Fin (n - 1))
    (op : (fig3RegSpec pol n).Op) (d : (fig3PolObj pol n V (regIdx j)).Dom) :
    cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol j))
      (((fig3PolObj pol n V (regIdx j)).spec d (fig3MkRegOp pol j op)).1) =
      ((fig3RegSpec pol n).spec
        (cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol j)) d) op).1 ∧
    fig3AsRegResp pol (by unfold regIdx; dsimp; omega)
      (((fig3PolObj pol n V (regIdx j)).spec d (fig3MkRegOp pol j op)).2) =
      fig3RespToOpt pol ((fig3RegSpec pol n).spec
        (cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol j)) d) op).2 := by
  have h := objEq_spec (fig3Obj_reg_eq pol j) d op
  exact ⟨h.1, congrArg (fig3RespToOpt pol) h.2⟩

private theorem fig3GetIn_init (pol : Bool) {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V)
    (i : Fin n) : fig3GetIn pol ((fig3PolAlgo pol hn V).initConfig inp).objVal i = none := by
  unfold fig3GetIn DetAlgo.initConfig fig3PolAlgo
  have h1 := fig3Obj_in_eq pol (n := n) (V := V) i
  change cast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol i)) (fig3PolObj pol n V (inIdx i)).init = none
  generalize fig3Obj_in_eq pol i = eq; revert eq; rw [h1]; intro _; rfl

private theorem fig3GetReg_init (pol : Bool) {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V)
    (j : Fin (n - 1)) :
    fig3GetReg pol ((fig3PolAlgo pol hn V).initConfig inp).objVal j = fun _ => pol := by
  unfold fig3GetReg DetAlgo.initConfig fig3PolAlgo
  have h1 := fig3Obj_reg_eq pol (n := n) (V := V) j
  change fig3ToVec pol (cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol j))
    (fig3PolObj pol n V (regIdx j)).init) = fun _ => pol
  generalize fig3Obj_reg_eq pol j = eq; revert eq; rw [h1]; intro _
  cases pol <;> rfl

private theorem fig3_step_writeIn {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) {r : Fin n} (hr : (C.procState r).phase = .writeIn) :
    ((fig3PolAlgo pol hn V).step C r).procState r =
      { (C.procState r) with phase := if r.val < n - 1 then .doXor else .doChal 0 } ∧
    fig3GetIn pol ((fig3PolAlgo pol hn V).step C r).objVal r = some (C.procState r).input ∧
    (∀ i : Fin n, i ≠ r →
      fig3GetIn pol ((fig3PolAlgo pol hn V).step C r).objVal i = fig3GetIn pol C.objVal i) ∧
    (∀ j : Fin (n - 1),
      fig3GetReg pol ((fig3PolAlgo pol hn V).step C r).objVal j = fig3GetReg pol C.objVal j) := by
  unfold DetAlgo.step fig3PolAlgo; simp only [hr]
  refine ⟨by simp [Function.update], ?_, ?_, ?_⟩
  · unfold fig3GetIn; simp only [↓reduceDIte]
    exact (fig3MkInOp_spec pol r (.write (some (C.procState r).input)) (C.objVal (inIdx r))).1
  · intro i hir; unfold fig3GetIn; have hne : inIdx i ≠ inIdx r := fun h => hir (inIdx_inj h); simp [hne]
  · intro j; unfold fig3GetReg; simp [(inIdx_ne_regIdx r j).symm]

private theorem fig3_step_doXor {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) {r : Fin n} (hr : (C.procState r).phase = .doXor)
    (hlt : r.val < n - 1) :
    ((fig3PolAlgo pol hn V).step C r).procState r = { (C.procState r) with phase := .doChal 0 } ∧
    fig3GetReg pol ((fig3PolAlgo pol hn V).step C r).objVal ⟨r.val, hlt⟩ =
      (fun b => !(fig3GetReg pol C.objVal ⟨r.val, hlt⟩ b)) ∧
    (∀ j : Fin (n - 1), j.val ≠ r.val →
      fig3GetReg pol ((fig3PolAlgo pol hn V).step C r).objVal j = fig3GetReg pol C.objVal j) ∧
    (∀ i : Fin n,
      fig3GetIn pol ((fig3PolAlgo pol hn V).step C r).objVal i = fig3GetIn pol C.objVal i) := by
  unfold DetAlgo.step fig3PolAlgo; simp only [hr, hlt, ↓reduceDIte]
  refine ⟨by simp [Function.update], ?_, ?_, ?_⟩
  · unfold fig3GetReg; simp only [↓reduceDIte]
    rw [(fig3MkRegOp_spec pol ⟨r.val, hlt⟩ (fig3XorOp pol n) (C.objVal _)).1, fig3XorOp_spec]
  · intro j hjr; unfold fig3GetReg
    simp [show regIdx j ≠ regIdx ⟨r.val, hlt⟩ from fun h => hjr (by have := regIdx_inj h; simp [this])]
  · intro i; unfold fig3GetIn; simp [inIdx_ne_regIdx i ⟨r.val, hlt⟩]

private theorem fig3_step_doChal {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) {r : Fin n} {j : ℕ} (hr : (C.procState r).phase = .doChal j)
    (hj : j < n - 1) (hjr : j ≠ r.val) :
    ((fig3PolAlgo pol hn V).step C r).procState r = { (C.procState r) with phase := .doChal (j + 1) } ∧
    fig3GetReg pol ((fig3PolAlgo pol hn V).step C r).objVal ⟨j, hj⟩ =
      (fun b => if b.val = slotOf r.val j then !pol else fig3GetReg pol C.objVal ⟨j, hj⟩ b) ∧
    (∀ j' : Fin (n - 1), j'.val ≠ j →
      fig3GetReg pol ((fig3PolAlgo pol hn V).step C r).objVal j' = fig3GetReg pol C.objVal j') ∧
    (∀ i : Fin n,
      fig3GetIn pol ((fig3PolAlgo pol hn V).step C r).objVal i = fig3GetIn pol C.objVal i) := by
  unfold DetAlgo.step fig3PolAlgo; simp only [hr, hj, ↓reduceDIte, hjr, ↓reduceIte]
  refine ⟨by simp [Function.update], ?_, ?_, ?_⟩
  · unfold fig3GetReg; simp only [↓reduceDIte]
    rw [(fig3MkRegOp_spec pol ⟨j, hj⟩ (fig3ChalOp pol n r.val j) (C.objVal _)).1, fig3ChalOp_spec]
  · intro j' hj'; unfold fig3GetReg
    simp [show regIdx j' ≠ regIdx ⟨j, hj⟩ from fun h => hj' (by have := regIdx_inj h; simp [this])]
  · intro i; unfold fig3GetIn; simp [inIdx_ne_regIdx i ⟨j, hj⟩]

private theorem fig3_step_readReg {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) {r : Fin n} {j : ℕ} {out : Option V}
    (hr : (C.procState r).phase = .readReg j out) (hj : j < n - 1) :
    ((fig3PolAlgo pol hn V).step C r).objVal = C.objVal ∧
    ((fig3PolAlgo pol hn V).step C r).procState r =
      if fig3Won pol n (fig3GetReg pol C.objVal ⟨j, hj⟩) then
        { (C.procState r) with phase := .readWinIn j out }
      else { (C.procState r) with phase := .readReg (j + 1) out } := by
  unfold DetAlgo.step fig3PolAlgo; simp only [hr, hj, ↓reduceDIte]
  constructor
  · funext o
    by_cases ho : o = regIdx ⟨j, hj⟩
    · subst ho; simp only [↓reduceDIte]
      have hspec := (fig3MkRegOp_spec pol ⟨j, hj⟩ (fig3ReadOp pol n) (C.objVal (regIdx ⟨j, hj⟩))).1
      have hid := (fig3ReadOp_spec pol n
        (cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol ⟨j, hj⟩)) (C.objVal (regIdx ⟨j, hj⟩)))).1
      have hcast : ∀ {α β : Type} (h : α = β) (x y : α), cast h x = cast h y → x = y := by
        intro α β h x y hxy; subst h; exact hxy
      exact hcast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol ⟨j, hj⟩)) _ _ (hspec.trans hid)
    · simp [ho]
  · have hnot : ¬ (regIdx ⟨j, hj⟩).val < n := by unfold regIdx; dsimp; omega
    have hresp := (fig3MkRegOp_spec pol ⟨j, hj⟩ (fig3ReadOp pol n) (C.objVal (regIdx ⟨j, hj⟩))).2
    have hread := (fig3ReadOp_spec pol n
      (cast (congrArg ObjSpec.Dom (fig3Obj_reg_eq pol ⟨j, hj⟩)) (C.objVal (regIdx ⟨j, hj⟩)))).2
    have hcast_r : fig3AsRegResp pol hnot
        ((fig3PolObj pol n V (regIdx ⟨j, hj⟩)).spec (C.objVal (regIdx ⟨j, hj⟩))
          (fig3MkRegOp pol ⟨j, hj⟩ (fig3ReadOp pol n))).2 =
        some (fig3GetReg pol C.objVal ⟨j, hj⟩) := by
      rw [hresp, hread]; rfl
    simp only [Function.update_self, hnot, ↓reduceDIte]
    rw [hcast_r]

private theorem fig3_step_readWinIn {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) {r : Fin n} {j : ℕ} {out : Option V}
    (hr : (C.procState r).phase = .readWinIn j out) (hj : j < n - 1) :
    ((fig3PolAlgo pol hn V).step C r).objVal = C.objVal ∧
    ((fig3PolAlgo pol hn V).step C r).procState r =
      match fig3GetIn pol C.objVal ⟨j, by omega⟩ with
      | some w => { (C.procState r) with phase := .readReg (j + 1) (some w) }
      | none => { (C.procState r) with phase := .readReg (j + 1) out } := by
  unfold DetAlgo.step fig3PolAlgo; simp only [hr, hj, ↓reduceDIte]
  constructor
  · funext o
    by_cases ho : o = inIdx ⟨j, by omega⟩
    · subst ho; simp only [↓reduceDIte]
      have hspec := (fig3MkInOp_spec pol (V := V) ⟨j, by omega⟩ .read (C.objVal _)).1
      have hid : ((rwRegSpec (Option V) none).spec
          (fig3GetIn pol C.objVal ⟨j, by omega⟩) .read).1 =
          fig3GetIn pol C.objVal ⟨j, by omega⟩ := rfl
      have hcast : ∀ {α β : Type} (h : α = β) (x y : α), cast h x = cast h y → x = y := by
        intro α β h x y hxy; subst h; exact hxy
      exact hcast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol (V := V) ⟨j, by omega⟩)) _ _
        (hspec.trans hid)
    · simp [ho]
  · have hlt : (inIdx (n := n) ⟨j, by omega⟩).val < n := by unfold inIdx; dsimp; omega
    have hresp := (fig3MkInOp_spec pol (V := V) ⟨j, by omega⟩ .read
      (C.objVal (inIdx ⟨j, by omega⟩))).2
    have hcast_r : fig3AsInResp pol hlt
        ((fig3PolObj pol n V (inIdx ⟨j, by omega⟩)).spec (C.objVal (inIdx ⟨j, by omega⟩))
          (fig3MkInOp pol ⟨j, by omega⟩ .read)).2 =
        some (fig3GetIn pol C.objVal ⟨j, by omega⟩) := by
      rw [hresp]; rfl
    simp only [Function.update_self, hlt, ↓reduceDIte]
    rw [hcast_r]
    cases fig3GetIn pol C.objVal ⟨j, by omega⟩ <;> rfl

private theorem fig3_step_readLastIn {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) {r : Fin n}
    (hr : (C.procState r).phase = .readLastIn) :
    ((fig3PolAlgo pol hn V).step C r).objVal = C.objVal ∧
    ((fig3PolAlgo pol hn V).step C r).procState r =
      match fig3GetIn pol C.objVal ⟨n - 1, by omega⟩ with
      | some w => { (C.procState r) with phase := .done w }
      | none => { (C.procState r) with phase := .done (C.procState r).input } := by
  unfold DetAlgo.step fig3PolAlgo; simp only [hr]
  constructor
  · funext o
    by_cases ho : o = inIdx ⟨n - 1, by omega⟩
    · subst ho; simp only [↓reduceDIte]
      have hspec := (fig3MkInOp_spec pol (V := V) ⟨n - 1, by omega⟩ .read (C.objVal _)).1
      have hid : ((rwRegSpec (Option V) none).spec
          (fig3GetIn pol C.objVal ⟨n - 1, by omega⟩) .read).1 =
          fig3GetIn pol C.objVal ⟨n - 1, by omega⟩ := rfl
      have hcast : ∀ {α β : Type} (h : α = β) (x y : α), cast h x = cast h y → x = y := by
        intro α β h x y hxy; subst h; exact hxy
      exact hcast (congrArg ObjSpec.Dom (fig3Obj_in_eq pol (V := V) ⟨n - 1, by omega⟩)) _ _
        (hspec.trans hid)
    · simp [ho]
  · have hlt : (inIdx (n := n) ⟨n - 1, by omega⟩).val < n := by unfold inIdx; dsimp; omega
    have hresp := (fig3MkInOp_spec pol (V := V) ⟨n - 1, by omega⟩ .read
      (C.objVal (inIdx ⟨n - 1, by omega⟩))).2
    have hcast_r : fig3AsInResp pol hlt
        ((fig3PolObj pol n V (inIdx ⟨n - 1, by omega⟩)).spec (C.objVal (inIdx ⟨n - 1, by omega⟩))
          (fig3MkInOp pol ⟨n - 1, by omega⟩ .read)).2 =
        some (fig3GetIn pol C.objVal ⟨n - 1, by omega⟩) := by
      rw [hresp]; rfl
    simp only [Function.update_self, hlt, ↓reduceDIte]
    rw [hcast_r]
    cases fig3GetIn pol C.objVal ⟨n - 1, by omega⟩ <;> rfl

/-- Valid phase bounds for polarized Figure 3. -/
def Fig3ValidPhase {V : Type} (n : ℕ) (i : Fin n) : Fig3Phase V → Prop
  | .writeIn => True
  | .doXor => i.val < n - 1
  | .doChal j => j ≤ n - 1
  | .readReg j _ => j ≤ n - 1
  | .readWinIn j _ => j < n - 1
  | .readLastIn => True
  | .done _ => True

/-- Global configuration invariant for polarized Figure 3. -/
structure Fig3Inv {pol : Bool} {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V)
    (C : DetConfig (fig3PolAlgo pol hn V)) (status : Fin (n - 1) → CompStatus n) : Prop where
  -- Process input, phase bounds, and `IN[i]` write invariants.
  proc_ok : ∀ i : Fin n,
    (C.procState i).input = inp i ∧
    Fig3ValidPhase n i (C.procState i).phase ∧
    (1 ≤ fig3Rank n (C.procState i).phase → fig3GetIn pol C.objVal i = some (inp i)) ∧
    ((C.procState i).phase = .writeIn → fig3GetIn pol C.objVal i = none)
  -- If `p_{n-1}` has not written `IN[n-1]`, either all competitions are untouched or an owner won.
  last_guard : fig3Rank n (C.procState ⟨n - 1, by omega⟩).phase = 0 →
    (∀ j : Fin (n - 1), status j = .untouched) ∨ (∃ j₀ : Fin (n - 1), status j₀ = .ownerWon)
  -- Per-competition bit-level invariants for `REG[j]`.
  comp_ok : ∀ j : Fin (n - 1),
    match status j with
    | .untouched =>
      fig3Rank n (C.procState ⟨j.val, by omega⟩).phase ≤ 1 ∧
      (∀ k : Fin n, k.val ≠ j.val → fig3Rank n (C.procState k).phase ≤ 2 + j.val) ∧
      fig3GetReg pol C.objVal j = fun _ => pol
    | .ownerWon =>
      2 ≤ fig3Rank n (C.procState ⟨j.val, by omega⟩).phase ∧
      (∀ b : Fin n, fig3GetReg pol C.objVal j b = !pol)
    | .otherWon k₀ =>
      k₀.val ≠ j.val ∧
      2 + (j.val + 1) ≤ fig3Rank n (C.procState k₀).phase ∧
      (fig3Rank n (C.procState ⟨j.val, by omega⟩).phase ≤ 1 →
        (fig3GetReg pol C.objVal j) ⟨0, by omega⟩ = pol ∧
        (fig3GetReg pol C.objVal j) ⟨slotOf k₀.val j.val,
          by have := slotOf_lt' k₀.isLt j.isLt; omega⟩ = !pol) ∧
      (2 ≤ fig3Rank n (C.procState ⟨j.val, by omega⟩).phase →
        (fig3GetReg pol C.objVal j) ⟨slotOf k₀.val j.val,
          by have := slotOf_lt' k₀.isLt j.isLt; omega⟩ = pol)
  -- Output consistency once a process enters the reading loop.
  read_ok : ∀ i : Fin n,
    (n + 2 ≤ fig3Rank n (C.procState i).phase → ∀ j : Fin (n - 1), status j ≠ .untouched) ∧
    (∀ j out, (C.procState i).phase = .readReg j out → out = fig2WinnerUpTo status inp j)
  -- In `.readWinIn j`, competition `j` must have `ownerWon` status.
  readWin_ok : ∀ (i : Fin n) (j : ℕ) (hj : j < n - 1) (out : Option V),
    (C.procState i).phase = .readWinIn j out → status ⟨j, hj⟩ = .ownerWon
  -- In `.readLastIn`, no competition has `ownerWon` status.
  readLast_ok : ∀ i : Fin n, (C.procState i).phase = .readLastIn →
    ∀ j : Fin (n - 1), status j ≠ .ownerWon
  -- In `.done v`, `v` equals the unique canonical agreed input value.
  done_ok : ∀ (i : Fin n) (v : V), (C.procState i).phase = .done v →
    v = (fig2WinnerUpTo status inp (n - 1)).getD (inp ⟨n - 1, by omega⟩) ∧ ∃ q : Fin n, inp q = v

private theorem fig3Won_eq_true_of_ownerWon {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig3PolAlgo pol hn V)}
    {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig3Inv hn inp C status) {j : Fin (n - 1)} (hw : status j = .ownerWon) :
    fig3Won pol n (fig3GetReg pol C.objVal j) = true := by
  have hc := hInv.comp_ok j; rw [hw] at hc
  simp [fig3Won, hc.2]

private theorem fig3Won_eq_false_of_otherWon {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig3PolAlgo pol hn V)}
    {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig3Inv hn inp C status) {j : Fin (n - 1)} {k₀ : Fin n}
    (hw : status j = .otherWon k₀) :
    fig3Won pol n (fig3GetReg pol C.objVal j) = false := by
  have hc := hInv.comp_ok j; rw [hw] at hc
  rcases hc with ⟨_, _, hlow, hhigh⟩
  unfold fig3Won; rw [Bool.eq_false_iff, ne_eq, decide_eq_true_iff]
  intro hall
  by_cases hle : fig3Rank n (C.procState ⟨j.val, by omega⟩).phase ≤ 1
  · have hbad := (hlow hle).1
    rw [hall ⟨0, by omega⟩] at hbad; cases pol <;> cases hbad
  · have hbad := hhigh (by omega)
    rw [hall _] at hbad; cases pol <;> cases hbad

private theorem fig3_init_inv (pol : Bool) {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V) :
    Fig3Inv hn inp ((fig3PolAlgo pol hn V).initConfig inp) (fun _ => .untouched) where
  proc_ok i := ⟨rfl, trivial, fun h => by simp [DetAlgo.initConfig, fig3PolAlgo, fig3Rank] at h,
    fun _ => fig3GetIn_init pol hn inp i⟩
  last_guard _ := Or.inl (fun _ => rfl)
  comp_ok j := ⟨by simp [DetAlgo.initConfig, fig3PolAlgo, fig3Rank],
    fun _ _ => by simp [DetAlgo.initConfig, fig3PolAlgo, fig3Rank], fig3GetReg_init pol hn inp j⟩
  read_ok i := ⟨fun h => by simp [DetAlgo.initConfig, fig3PolAlgo, fig3Rank] at h,
    fun _ _ h => by cases h⟩
  readWin_ok _ _ _ _ h := by cases h
  readLast_ok _ h := by cases h
  done_ok _ _ h := by cases h

private theorem fig3_all_touched_of_read {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig3PolAlgo pol hn V)}
    {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig3Inv hn inp C status) {r : Fin n}
    (hr : n + 2 ≤ fig3Rank n (C.procState r).phase) (j : Fin (n - 1)) :
    status j ≠ .untouched := by
  intro hu
  have hc := hInv.comp_ok j; rw [hu] at hc
  by_cases hrj : r.val = j.val
  · have heq : r = ⟨j.val, by omega⟩ := Fin.ext hrj
    rw [← heq] at hc; omega
  · have hle := hc.2.1 r hrj; omega

private theorem fig3_read_preserve {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C C' : DetConfig (fig3PolAlgo pol hn V)}
    {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig3Inv hn inp C status) {r : Fin n}
    (hobj : C'.objVal = C.objVal)
    (hne : ∀ i ≠ r, C'.procState i = C.procState i)
    (hinp : (C'.procState r).input = inp r)
    (hval' : Fig3ValidPhase n r (C'.procState r).phase)
    (hr_ge : n + 2 ≤ fig3Rank n (C.procState r).phase)
    (hr_mono : fig3Rank n (C.procState r).phase ≤ fig3Rank n (C'.procState r).phase)
    (hread_r : ∀ j out, (C'.procState r).phase = .readReg j out → out = fig2WinnerUpTo status inp j)
    (hwin_r : ∀ j (hj : j < n - 1) out, (C'.procState r).phase = .readWinIn j out →
      status ⟨j, hj⟩ = .ownerWon)
    (hlast_r : (C'.procState r).phase = .readLastIn → ∀ j, status j ≠ .ownerWon)
    (hdone_r : ∀ v, (C'.procState r).phase = .done v →
      v = (fig2WinnerUpTo status inp (n - 1)).getD (inp ⟨n - 1, by omega⟩)) :
    Fig3Inv hn inp C' status where
  proc_ok i := by
    by_cases hir : i = r
    · subst hir
      have hge1 : 1 ≤ fig3Rank n (C'.procState i).phase := by omega
      have hnw : (C'.procState i).phase ≠ .writeIn := fun hw => by
        rw [hw] at hge1; simp [fig3Rank] at hge1
      refine ⟨hinp, hval', fun _ => ?_, fun hw => absurd hw hnw⟩
      rw [hobj]; exact (hInv.proc_ok i).2.2.1 (by omega)
    · rw [hne i hir, hobj]; exact hInv.proc_ok i
  last_guard hlast := by
    apply hInv.last_guard; by_cases hrn : (⟨n - 1, by omega⟩ : Fin n) = r
    · rw [hrn] at hlast; omega
    · rw [hne _ hrn] at hlast; exact hlast
  comp_ok j := by
    have hall := fig3_all_touched_of_read hInv hr_ge j
    have hc := hInv.comp_ok j; rw [hobj]
    cases hsj : status j with
    | untouched => exact absurd hsj hall
    | ownerWon =>
      rw [hsj] at hc; refine ⟨?_, hc.2⟩
      by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
      · rw [hrj]; omega
      · rw [hne _ hrj]; exact hc.1
    | otherWon k₀ =>
      rw [hsj] at hc; dsimp only at hc
      refine ⟨hc.1, ?_, fun hle => hc.2.2.1 ?_, fun hge => hc.2.2.2 ?_⟩
      · by_cases hrk : k₀ = r
        · subst k₀; omega
        · rw [hne k₀ hrk]; exact hc.2.1
      · by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj] at hle; omega
        · rw [hne _ hrj] at hle; exact hle
      · by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj]; omega
        · rw [hne _ hrj] at hge; exact hge
  read_ok i := ⟨fun hge j => by
      by_cases hir : i = r
      · subst hir; exact fig3_all_touched_of_read hInv hr_ge j
      · rw [hne i hir] at hge; exact (hInv.read_ok i).1 hge j,
    fun j out hij => by
      by_cases hir : i = r
      · subst hir; exact hread_r j out hij
      · rw [hne i hir] at hij; exact (hInv.read_ok i).2 j out hij⟩
  readWin_ok i j hj out hij := by
    by_cases hir : i = r
    · subst hir; exact hwin_r j hj out hij
    · rw [hne i hir] at hij; exact hInv.readWin_ok i j hj out hij
  readLast_ok i hij j := by
    by_cases hir : i = r
    · subst hir; exact hlast_r hij j
    · rw [hne i hir] at hij; exact hInv.readLast_ok i hij j
  done_ok i v hij := by
    by_cases hir : i = r
    · subst hir; have heq := hdone_r v hij; exact ⟨heq, by rw [heq]; exact fig2WinnerUpTo_validity' hn status inp⟩
    · rw [hne i hir] at hij; exact hInv.done_ok i v hij

private theorem fig3_step_local_inv {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig3PolAlgo pol hn V)}
    {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig3Inv hn inp C status) {r : Fin n}
    (hr_dec : (fig3PolAlgo pol hn V).decided (C.procState r) = none)
    (hr_act : (fig3PolAlgo pol hn V).nextAct r (C.procState r) = none) :
    Fig3Inv hn inp ((fig3PolAlgo pol hn V).step C r) status := by
  have hobj : ((fig3PolAlgo pol hn V).step C r).objVal = C.objVal := by
    unfold DetAlgo.step; rw [hr_dec, hr_act]
  have hst_ne : ∀ i ≠ r, ((fig3PolAlgo pol hn V).step C r).procState i = C.procState i :=
    fun i hi => (fig3PolAlgo pol hn V).step_procState_ne C r hi
  have hst_r : ((fig3PolAlgo pol hn V).step C r).procState r =
      (fig3PolAlgo pol hn V).stepLocal r (C.procState r) := by
    unfold DetAlgo.step; rw [hr_dec, hr_act]; simp
  obtain ⟨hinp, hval, hgetIn, _⟩ := hInv.proc_ok r
  have hrank_mono : fig3Rank n (C.procState r).phase ≤
      fig3Rank n (((fig3PolAlgo pol hn V).step C r).procState r).phase := by
    rw [hst_r]
    cases hp : (C.procState r).phase with
    | writeIn => simp [fig3PolAlgo, hp] at hr_act
    | doXor => simp [fig3PolAlgo, hp, fig3Rank]
    | doChal j =>
      rw [hp] at hval; simp only [Fig3ValidPhase] at hval
      simp only [fig3PolAlgo, hp]
      (split_ifs <;> simp [fig3Rank]); omega
    | readReg j out =>
      rw [hp] at hval; simp only [Fig3ValidPhase] at hval
      simp only [fig3PolAlgo, hp]
      cases out <;> simp [fig3Rank] <;> omega
    | readWinIn j out =>
      rw [hp] at hval; simp only [Fig3ValidPhase] at hval
      simp [fig3PolAlgo, hp, hval] at hr_act
    | readLastIn => simp [fig3PolAlgo, hp] at hr_act
    | done v => simp [fig3PolAlgo, hp] at hr_dec
  have hread_rank : n + 2 ≤ fig3Rank n (((fig3PolAlgo pol hn V).step C r).procState r).phase →
      ∀ j : Fin (n - 1), status j ≠ .untouched := by
    intro hrge j hu
    have hc := hInv.comp_ok j; rw [hu] at hc; rw [hst_r] at hrge
    cases hp : (C.procState r).phase with
    | writeIn => simp [fig3PolAlgo, hp] at hr_act
    | doXor =>
      rw [hp] at hval; simp only [Fig3ValidPhase] at hval
      simp [fig3PolAlgo, hp, hval] at hr_act
    | doChal j' =>
      simp only [fig3PolAlgo, hp] at hrge
      split_ifs at hrge
      · simp [fig3Rank] at hrge; omega
      · by_cases hrj : r.val = j.val
        · have heq : r = ⟨j.val, by omega⟩ := Fin.ext hrj
          rw [← heq, hp] at hc; simp [fig3Rank] at hc; omega
        · have hle := hc.2.1 r hrj
          rw [hp] at hle; rw [hp] at hval; simp only [Fig3ValidPhase, fig3Rank] at hval hle; omega
    | readReg _ _ => exact fig3_all_touched_of_read hInv (by rw [hp]; simp [fig3Rank]) j hu
    | readWinIn _ _ =>
      rw [hp] at hval; simp only [Fig3ValidPhase] at hval; simp [fig3PolAlgo, hp, hval] at hr_act
    | readLastIn => simp [fig3PolAlgo, hp] at hr_act
    | done _ => simp [fig3PolAlgo, hp] at hr_dec
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hir : i = r
    · subst hir; rw [hst_r, hobj]
      cases hp : (C.procState i).phase with
      | writeIn => simp [fig3PolAlgo, hp] at hr_act
      | doXor =>
        rw [hp] at hval; simp only [Fig3ValidPhase] at hval; simp [fig3PolAlgo, hp, hval] at hr_act
      | doChal j =>
        simp only [fig3PolAlgo, hp]
        split_ifs with hj
        · refine ⟨hinp, ?_, fun _ => hgetIn (by rw [hp]; simp [fig3Rank]; omega), fun h => by cases h⟩
          simp only [Fig3ValidPhase] at ⊢; rw [hp] at hval; simp only [Fig3ValidPhase] at hval; omega
        · exact ⟨hinp, by simp [Fig3ValidPhase], fun _ => hgetIn (by rw [hp]; simp [fig3Rank]; omega),
            fun h => by cases h⟩
      | readReg j out =>
        rw [hp] at hval; simp only [Fig3ValidPhase] at hval
        have hnotj : ¬ j < n - 1 := fun hlt => by simp [fig3PolAlgo, hp, hlt] at hr_act
        have hjeq : j = n - 1 := by omega
        subst hjeq; simp only [fig3PolAlgo, hp]
        cases out with
        | none =>
          exact ⟨hinp, by simp [Fig3ValidPhase], fun _ => hgetIn (by rw [hp]; simp [fig3Rank]; omega),
            fun h => by cases h⟩
        | some v =>
          exact ⟨hinp, by simp [Fig3ValidPhase], fun _ => hgetIn (by rw [hp]; simp [fig3Rank]; omega),
            fun h => by cases h⟩
      | readWinIn _ _ =>
        rw [hp] at hval; simp only [Fig3ValidPhase] at hval; simp [fig3PolAlgo, hp, hval] at hr_act
      | readLastIn => simp [fig3PolAlgo, hp] at hr_act
      | done _ => simp [fig3PolAlgo, hp] at hr_dec
    · rw [hst_ne i hir, hobj]; exact hInv.proc_ok i
  · intro hlast; apply hInv.last_guard
    by_cases hrn : (⟨n - 1, by omega⟩ : Fin n) = r
    · rw [hrn] at hlast ⊢; have := hrank_mono; omega
    · rw [hst_ne _ hrn] at hlast; exact hlast
  · intro j
    have hc := hInv.comp_ok j; rw [hobj]
    cases hsj : status j with
    | untouched =>
      rw [hsj] at hc; refine ⟨?_, ?_, hc.2.2⟩
      · by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · have hrlt : r.val < n - 1 := by have : r.val = j.val := (congrArg Fin.val hrj).symm; omega
          have h1 : fig3Rank n (C.procState r).phase ≤ 1 := by rw [← hrj]; exact hc.1
          exfalso
          cases hp : (C.procState r).phase with
          | writeIn => simp [fig3PolAlgo, hp] at hr_act
          | doXor => simp [fig3PolAlgo, hp, hrlt] at hr_act
          | doChal _ => rw [hp] at h1; simp [fig3Rank] at h1; omega
          | readReg _ _ => rw [hp] at h1; simp [fig3Rank] at h1; omega
          | readWinIn _ _ => rw [hp] at h1; simp [fig3Rank] at h1
          | readLastIn => rw [hp] at h1; simp [fig3Rank] at h1; omega
          | done _ => simp [fig3PolAlgo, hp] at hr_dec
        · rw [hst_ne _ hrj]; exact hc.1
      · intro k hkj
        by_cases hrk : k = r
        · subst k; rw [hst_r]
          cases hp : (C.procState r).phase with
          | writeIn => simp [fig3PolAlgo, hp] at hr_act
          | doXor =>
            rw [hp] at hval; simp only [Fig3ValidPhase] at hval; simp [fig3PolAlgo, hp, hval] at hr_act
          | doChal j' =>
            rw [hp] at hval; simp only [Fig3ValidPhase] at hval
            have hle := hc.2.1 r hkj; rw [hp] at hle; simp only [fig3Rank] at hle
            simp only [fig3PolAlgo, hp]
            split_ifs with hj'
            · simp only [fig3Rank]
              have hjne : j' ≠ j.val := fun heq => by
                subst heq; simp [fig3PolAlgo, hp, hj', Ne.symm hkj] at hr_act
              omega
            · exfalso; simp at hle ⊢; omega
          | readReg _ _ => exfalso; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig3Rank] at hle; omega
          | readWinIn _ _ => exfalso; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig3Rank] at hle; omega
          | readLastIn => exfalso; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig3Rank] at hle; omega
          | done _ => simp [fig3PolAlgo, hp] at hr_dec
        · rw [hst_ne k hrk]; exact hc.2.1 k hkj
    | ownerWon =>
      rw [hsj] at hc; refine ⟨?_, hc.2⟩
      by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
      · rw [hrj]; exact le_trans (by rw [← hrj]; exact hc.1) hrank_mono
      · rw [hst_ne _ hrj]; exact hc.1
    | otherWon k₀ =>
      rw [hsj] at hc; dsimp only at hc; refine ⟨hc.1, ?_, ?_, ?_⟩
      · by_cases hrk : k₀ = r
        · subst k₀; exact le_trans hc.2.1 hrank_mono
        · rw [hst_ne k₀ hrk]; exact hc.2.1
      · intro hle; apply hc.2.2.1
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj] at hle ⊢; exact le_trans hrank_mono hle
        · rw [hst_ne _ hrj] at hle; exact hle
      · intro hge; apply hc.2.2.2
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · rw [hrj] at hge ⊢; rw [hst_r] at hge
          cases hp : (C.procState r).phase with
          | writeIn => simp [fig3PolAlgo, hp] at hr_act
          | doXor =>
            rw [hp] at hval; simp only [Fig3ValidPhase] at hval; simp [fig3PolAlgo, hp, hval] at hr_act
          | doChal _ => simp [fig3Rank]
          | readReg _ _ => simp [fig3Rank]; omega
          | readWinIn _ _ => simp [fig3Rank]; omega
          | readLastIn => simp [fig3Rank]; omega
          | done _ => simp [fig3PolAlgo, hp] at hr_dec
        · rw [hst_ne _ hrj] at hge; exact hge
  · intro i; constructor
    · intro hge j
      by_cases hir : i = r
      · subst hir; exact hread_rank hge j
      · rw [hst_ne i hir] at hge; exact (hInv.read_ok i).1 hge j
    · intro j out hij
      by_cases hir : i = r
      · subst hir; rw [hst_r] at hij
        cases hp : (C.procState i).phase with
        | writeIn | doXor | readWinIn _ _ | readLastIn => simp [fig3PolAlgo, hp] at hij
        | doChal j' => simp only [fig3PolAlgo, hp] at hij; split_ifs at hij; cases hij; rfl
        | readReg _ out' => simp only [fig3PolAlgo, hp] at hij; cases out' <;> simp at hij
        | done _ => simp [fig3PolAlgo, hp] at hr_dec
      · rw [hst_ne i hir] at hij; exact (hInv.read_ok i).2 j out hij
  · intro i j hj out hij
    by_cases hir : i = r
    · subst hir; rw [hst_r] at hij
      cases hp : (C.procState i).phase with
      | writeIn | doXor | readLastIn => simp [fig3PolAlgo, hp] at hij
      | doChal _ => simp only [fig3PolAlgo, hp] at hij; split_ifs at hij
      | readReg _ out' => simp only [fig3PolAlgo, hp] at hij; cases out' <;> cases hij
      | readWinIn j' _ =>
        rw [hp] at hval; simp only [Fig3ValidPhase] at hval; simp [fig3PolAlgo, hp, hval] at hr_act
      | done _ => simp [fig3PolAlgo, hp] at hr_dec
    · rw [hst_ne i hir] at hij; exact hInv.readWin_ok i j hj out hij
  · intro i hij j
    by_cases hir : i = r
    · subst hir; rw [hst_r] at hij
      cases hp : (C.procState i).phase with
      | readReg j' out' =>
        simp only [fig3PolAlgo, hp] at hij
        cases out' with
        | some _ => simp at hij
        | none =>
          simp only [Fig3ValidPhase, hp] at hval
          have hnotj : ¬ j' < n - 1 := fun hlt => by simp [fig3PolAlgo, hp, hlt] at hr_act
          have hjeq : j' = n - 1 := by omega
          subst hjeq
          exact (fig2WinnerUpTo_eq_none_iff status inp (n - 1)).1
            ((hInv.read_ok i).2 (n - 1) none hp).symm j j.isLt
      | writeIn | doXor | readWinIn _ _ => simp [fig3PolAlgo, hp] at hij
      | doChal _ => simp only [fig3PolAlgo, hp] at hij; split_ifs at hij
      | readLastIn => simp [fig3PolAlgo, hp] at hr_act
      | done _ => simp [fig3PolAlgo, hp] at hr_dec
    · rw [hst_ne i hir] at hij; exact hInv.readLast_ok i hij j
  · intro i v hij
    by_cases hir : i = r
    · subst hir; rw [hst_r] at hij
      cases hp : (C.procState i).phase with
      | readReg j' out' =>
        simp only [fig3PolAlgo, hp] at hij
        cases out' with
        | none => simp at hij
        | some w =>
          have hv : w = v := by simpa using hij
          subst hv
          simp only [Fig3ValidPhase, hp] at hval
          have hnotj : ¬ j' < n - 1 := fun hlt => by simp [fig3PolAlgo, hp, hlt] at hr_act
          have hjeq : j' = n - 1 := by omega
          subst hjeq
          have hwin := ((hInv.read_ok i).2 (n - 1) (some w) hp).symm
          refine ⟨by rw [hwin]; rfl, fig2WinnerUpTo_validity status inp (n - 1) hwin⟩
      | writeIn | doXor | readWinIn _ _ | readLastIn => simp [fig3PolAlgo, hp] at hij
      | doChal _ => simp only [fig3PolAlgo, hp] at hij; split_ifs at hij
      | done _ => simp [fig3PolAlgo, hp] at hr_dec
    · rw [hst_ne i hir] at hij; exact hInv.done_ok i v hij

private theorem fig3_nonread_reads_ok {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C C' : DetConfig (fig3PolAlgo pol hn V)}
    {status status' : Fin (n - 1) → CompStatus n} {r : Fin n}
    (hInv : Fig3Inv hn inp C status) (hst_ne : ∀ i ≠ r, C'.procState i = C.procState i)
    (heq_of_read : ∀ i : Fin n, n + 2 ≤ fig3Rank n (C.procState i).phase → status' = status)
    (hr_phase : fig3Rank n (C'.procState r).phase < n + 2 ∧
      (∀ j out, (C'.procState r).phase ≠ .readReg j out) ∧
      (∀ j out, (C'.procState r).phase ≠ .readWinIn j out) ∧
      (C'.procState r).phase ≠ .readLastIn ∧ (∀ v, (C'.procState r).phase ≠ .done v)) :
    (∀ i : Fin n,
      (n + 2 ≤ fig3Rank n (C'.procState i).phase → ∀ j : Fin (n - 1), status' j ≠ .untouched) ∧
      (∀ j out, (C'.procState i).phase = .readReg j out → out = fig2WinnerUpTo status' inp j)) ∧
    (∀ (i : Fin n) (j : ℕ) (hj : j < n - 1) (out : Option V),
      (C'.procState i).phase = .readWinIn j out → status' ⟨j, hj⟩ = .ownerWon) ∧
    (∀ i : Fin n, (C'.procState i).phase = .readLastIn → ∀ j : Fin (n - 1), status' j ≠ .ownerWon) ∧
    (∀ (i : Fin n) (v : V), (C'.procState i).phase = .done v →
      v = (fig2WinnerUpTo status' inp (n - 1)).getD (inp ⟨n - 1, by omega⟩) ∧
        ∃ q : Fin n, inp q = v) := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro hge j; by_cases hir : i = r
    · subst hir; have hlt := hr_phase.1; omega
    · rw [hst_ne i hir] at hge; rw [heq_of_read i hge]; exact (hInv.read_ok i).1 hge j
  · intro j out hij; by_cases hir : i = r
    · subst hir; exact absurd hij (hr_phase.2.1 j out)
    · rw [hst_ne i hir] at hij
      rw [heq_of_read i (by rw [hij]; simp [fig3Rank]; try omega)]; exact (hInv.read_ok i).2 j out hij
  · intro i j hj out hij; by_cases hir : i = r
    · subst hir; exact absurd hij (hr_phase.2.2.1 j out)
    · rw [hst_ne i hir] at hij
      rw [heq_of_read i (by rw [hij]; simp [fig3Rank]; try omega)]; exact hInv.readWin_ok i j hj out hij
  · intro i hij j; by_cases hir : i = r
    · subst hir; exact absurd hij hr_phase.2.2.2.1
    · rw [hst_ne i hir] at hij
      rw [heq_of_read i (by rw [hij]; simp [fig3Rank]; try omega)]; exact hInv.readLast_ok i hij j
  · intro i v hij; by_cases hir : i = r
    · subst hir; exact absurd hij (hr_phase.2.2.2.2 v)
    · rw [hst_ne i hir] at hij
      rw [heq_of_read i (by rw [hij]; simp [fig3Rank]; try omega)]; exact hInv.done_ok i v hij

private theorem fig3_step_inv {pol : Bool} {n : ℕ} {hn : 1 ≤ n} {V : Type}
    {inp : Fin n → V} {C : DetConfig (fig3PolAlgo pol hn V)}
    {status : Fin (n - 1) → CompStatus n}
    (hInv : Fig3Inv hn inp C status) (r : Fin n) :
    ∃ status' : Fin (n - 1) → CompStatus n,
      Fig3Inv hn inp ((fig3PolAlgo pol hn V).step C r) status' ∧
      (∀ j : Fin (n - 1), status j ≠ .untouched → status' j = status j) := by
  have hst_ne : ∀ i ≠ r, ((fig3PolAlgo pol hn V).step C r).procState i = C.procState i :=
    fun i hi => (fig3PolAlgo pol hn V).step_procState_ne C r hi
  obtain ⟨hinp, hval, hgetIn, _⟩ := hInv.proc_ok r
  cases hp : (C.procState r).phase with
  | done v =>
    have hstep : (fig3PolAlgo pol hn V).step C r = C := by
      unfold DetAlgo.step fig3PolAlgo; dsimp only; rw [hp]
    rw [hstep]; exact ⟨status, hInv, fun _ _ => rfl⟩
  | writeIn =>
    obtain ⟨hpr, hget_r, hget_ne, hreg⟩ := fig3_step_writeIn C hp
    have hreads := fig3_nonread_reads_ok hInv hst_ne (fun _ _ => rfl)
      (by rw [hpr]; by_cases hlt : r.val < n - 1 <;>
        (refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp [hlt, fig3Rank]; try omega)))
    refine ⟨status, ⟨?_, ?_, ?_, hreads.1, hreads.2.1, hreads.2.2.1, hreads.2.2.2⟩, fun _ _ => rfl⟩
    · intro i; by_cases hir : i = r
      · subst i; rw [hpr, hget_r, hinp]
        by_cases hlt : r.val < n - 1 <;> simp [hlt, Fig3ValidPhase]
      · rw [hst_ne i hir, hget_ne i hir]; exact hInv.proc_ok i
    · intro hlast; by_cases hrn : (⟨n - 1, by omega⟩ : Fin n) = r
      · rw [hrn, hpr] at hlast; by_cases hlt : r.val < n - 1 <;> simp [hlt, fig3Rank] at hlast
      · rw [hst_ne _ hrn] at hlast; exact hInv.last_guard hlast
    · intro j; have hc := hInv.comp_ok j; rw [hreg j]
      cases hsj : status j with
      | untouched =>
        rw [hsj] at hc; refine ⟨?_, ?_, hc.2.2⟩
        · by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
          · have hlt : r.val < n - 1 := by have : r.val = j.val := (congrArg Fin.val hrj).symm; omega
            rw [hrj, hpr]; simp [hlt, fig3Rank]
          · rw [hst_ne _ hrj]; exact hc.1
        · intro k hkj; by_cases hrk : k = r
          · subst k; rw [hpr]; (by_cases hlt : r.val < n - 1 <;> simp [hlt, fig3Rank]); omega
          · rw [hst_ne k hrk]; exact hc.2.1 k hkj
      | ownerWon =>
        rw [hsj] at hc; refine ⟨?_, hc.2⟩
        by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
        · exfalso; rw [hrj, hp] at hc; simp [fig3Rank] at hc
        · rw [hst_ne _ hrj]; exact hc.1
      | otherWon k₀ =>
        rw [hsj] at hc; dsimp only at hc; refine ⟨hc.1, ?_, ?_, ?_⟩
        · by_cases hrk : k₀ = r
          · rw [hrk] at hc; exfalso; rw [hp] at hc; simp [fig3Rank] at hc
          · rw [hst_ne k₀ hrk]; exact hc.2.1
        · intro hle; apply hc.2.2.1; by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
          · rw [hrj, hp]; simp [fig3Rank]
          · rw [hst_ne _ hrj] at hle; exact hle
        · intro hge; apply hc.2.2.2; by_cases hrj : (⟨j.val, by omega⟩ : Fin n) = r
          · have hlt : r.val < n - 1 := by have : r.val = j.val := (congrArg Fin.val hrj).symm; omega
            exfalso; rw [hrj, hpr] at hge; simp [hlt, fig3Rank] at hge
          · rw [hst_ne _ hrj] at hge; exact hge
  | doXor =>
    simp only [Fig3ValidPhase, hp] at hval
    obtain ⟨hpr, hreg_r, hreg_ne, hgetInAll⟩ := fig3_step_doXor C hp hval
    let rj : Fin (n - 1) := ⟨r.val, hval⟩
    let status' : Fin (n - 1) → CompStatus n :=
      fun j => if j = rj ∧ status j = .untouched then .ownerWon else status j
    have hmono : ∀ j, status j ≠ .untouched → status' j = status j := fun j hj => by simp [status', hj]
    have hreads := fig3_nonread_reads_ok hInv hst_ne
      (fun _ hi => funext fun j => hmono j (fig3_all_touched_of_read hInv hi j))
      ⟨by rw [hpr]; simp [fig3Rank]; omega, by rw [hpr]; simp, by rw [hpr]; simp,
       by rw [hpr]; simp, by rw [hpr]; simp⟩
    refine ⟨status', ⟨?_, ?_, ?_, hreads.1, hreads.2.1, hreads.2.2.1, hreads.2.2.2⟩, hmono⟩
    · intro i; by_cases hir : i = r
      · subst hir; rw [hpr, hgetInAll i, hinp]
        exact ⟨rfl, Nat.zero_le _, fun _ => hgetIn (by rw [hp]; simp [fig3Rank]), fun h => by cases h⟩
      · rw [hst_ne i hir, hgetInAll i]; exact hInv.proc_ok i
    · intro hlast
      have hrne : (⟨n - 1, by omega⟩ : Fin n) ≠ r := fun heq => by
        have : r.val = n - 1 := (congrArg Fin.val heq).symm; omega
      rcases hInv.last_guard (by rw [hst_ne _ hrne] at hlast; exact hlast) with hall | ⟨j₀, hj₀⟩
      · right; exact ⟨rj, by simp [status', hall rj]⟩
      · right; exact ⟨j₀, by rw [hmono j₀ (by rw [hj₀]; simp)]; exact hj₀⟩
    · intro j; by_cases hjr : j = rj
      · subst hjr; have hc := hInv.comp_ok rj; rw [hreg_r]
        cases hsj : status rj with
        | untouched =>
          simp only [status', hsj, ↓reduceIte, and_self]; rw [hsj] at hc; dsimp only [rj] at hc
          exact ⟨by rw [hpr]; simp [fig3Rank], fun b => by rw [hc.2.2]⟩
        | ownerWon => exfalso; rw [hsj] at hc; rw [hp] at hc; simp [fig3Rank] at hc
        | otherWon k₀ =>
          simp only [status', hsj, reduceCtorEq, and_false, ↓reduceIte]; rw [hsj] at hc; dsimp only [rj] at hc
          have hk₀ne : k₀ ≠ r := fun h => hc.1 (congrArg Fin.val h)
          refine ⟨hc.1, by rw [hst_ne k₀ hk₀ne]; exact hc.2.1,
            fun hle => by rw [hpr] at hle; simp [fig3Rank] at hle, fun _ => ?_⟩
          have hpre := (hc.2.2.1 (by rw [hp]; simp [fig3Rank])).2
          dsimp only [rj]; rw [hpre]; exact Bool.not_not pol
      · have hjval : j.val ≠ r.val := fun h => hjr (Fin.ext h)
        have hrne : (⟨j.val, by omega⟩ : Fin n) ≠ r := fun h => hjval (congrArg Fin.val h)
        have hc := hInv.comp_ok j; rw [hreg_ne j hjval, show status' j = status j by simp [status', hjr]]
        cases hsj : status j with
        | untouched =>
          rw [hsj] at hc; refine ⟨by rw [hst_ne _ hrne]; exact hc.1, fun k hkj => ?_, hc.2.2⟩
          by_cases hrk : k = r
          · subst k; rw [hpr]; simp [fig3Rank]
          · rw [hst_ne k hrk]; exact hc.2.1 k hkj
        | ownerWon => rw [hsj] at hc; exact ⟨by rw [hst_ne _ hrne]; exact hc.1, hc.2⟩
        | otherWon k₀ =>
          rw [hsj] at hc; dsimp only at hc
          refine ⟨hc.1, ?_, fun hle => hc.2.2.1 (by rw [hst_ne _ hrne] at hle; exact hle),
            fun hge => hc.2.2.2 (by rw [hst_ne _ hrne] at hge; exact hge)⟩
          · by_cases hrk : k₀ = r
            · rw [hrk] at hc; exfalso; rw [hp] at hc; simp [fig3Rank] at hc; omega
            · rw [hst_ne k₀ hrk]; exact hc.2.1
  | doChal j =>
    by_cases hj : j < n - 1
    · by_cases hjr : j = r.val
      · exact ⟨status, fig3_step_local_inv hInv (by simp [fig3PolAlgo, hp])
          (by simp [fig3PolAlgo, hp, hjr]), fun _ _ => rfl⟩
      · obtain ⟨hpr, hreg_r, hreg_ne, hgetInAll⟩ := fig3_step_doChal C hp hj hjr
        let jr : Fin (n - 1) := ⟨j, hj⟩
        let status' : Fin (n - 1) → CompStatus n :=
          fun j' => if j' = jr ∧ status j' = .untouched then .otherWon r else status j'
        have hmono : ∀ j', status j' ≠ .untouched → status' j' = status j' := fun j' hj' => by
          simp [status', hj']
        have hreads := fig3_nonread_reads_ok hInv hst_ne
          (fun _ hi => funext fun j' => hmono j' (fig3_all_touched_of_read hInv hi j'))
          ⟨by rw [hpr]; simp [fig3Rank]; omega, by rw [hpr]; simp, by rw [hpr]; simp,
           by rw [hpr]; simp, by rw [hpr]; simp⟩
        refine ⟨status', ⟨?_, ?_, ?_, hreads.1, hreads.2.1, hreads.2.2.1, hreads.2.2.2⟩, hmono⟩
        · intro i; by_cases hir : i = r
          · subst hir; rw [hpr, hgetInAll i, hinp]
            exact ⟨rfl, by simp only [Fig3ValidPhase]; omega,
              fun _ => hgetIn (by rw [hp]; simp [fig3Rank]; omega), fun h => by cases h⟩
          · rw [hst_ne i hir, hgetInAll i]; exact hInv.proc_ok i
        · intro hlast
          have hrne : (⟨n - 1, by omega⟩ : Fin n) ≠ r :=
            fun heq => by rw [heq, hpr] at hlast; simp [fig3Rank] at hlast
          rcases hInv.last_guard (by rw [hst_ne _ hrne] at hlast; exact hlast) with hall | ⟨j₀, hj₀⟩
          · exfalso
            have hrlt : r.val < n - 1 := by
              have : r.val ≠ n - 1 := fun h => hrne (Fin.ext h.symm); omega
            have hc := hInv.comp_ok ⟨r.val, hrlt⟩; rw [hall ⟨r.val, hrlt⟩] at hc
            have h1 : fig3Rank n (C.procState r).phase ≤ 1 := by
              have : (⟨r.val, by omega⟩ : Fin n) = r := Fin.ext rfl; rw [← this]; exact hc.1
            rw [hp] at h1; simp [fig3Rank] at h1; omega
          · right; exact ⟨j₀, by simp [status', hj₀]⟩
        · intro j'
          by_cases hjr' : j' = jr
          · subst j'; have hc := hInv.comp_ok jr; dsimp only [jr] at hc; rw [hreg_r]
            have hrpos := slotOf_pos (Ne.symm hjr)
            have hrne : (⟨j, by omega⟩ : Fin n) ≠ r := fun h => hjr (congrArg Fin.val h)
            cases hsj : status jr with
            | untouched =>
              simp only [status', hsj, ↓reduceIte, and_self]; rw [hsj] at hc
              refine ⟨Ne.symm hjr, by dsimp only [jr]; rw [hpr]; simp [fig3Rank], fun _ => ?_, fun hge => ?_⟩
              · have h0ne : (0 : ℕ) ≠ slotOf r.val j := by omega
                dsimp only [jr]; exact ⟨by simp [h0ne, hc.2.2], by simp⟩
              · exfalso; dsimp only [jr] at hge; rw [hst_ne _ hrne] at hge; have := hc.1; omega
            | ownerWon =>
              simp only [status', hsj, reduceCtorEq, and_false, ↓reduceIte]; rw [hsj] at hc; dsimp only [jr] at hc
              exact ⟨by dsimp only [jr]; rw [hst_ne _ hrne]; exact hc.1, fun b => by split_ifs <;> simp [hc.2 b]⟩
            | otherWon k₀ =>
              simp only [status', hsj, reduceCtorEq, and_false, ↓reduceIte]; rw [hsj] at hc
              have hkne : k₀ ≠ r := fun heq => by subst k₀; have := hc.2.1; rw [hp] at this; simp [fig3Rank] at this
              have hkval : k₀.val ≠ r.val := fun h => hkne (Fin.ext h)
              have hne_slot : slotOf k₀.val j ≠ slotOf r.val j :=
                fun heq => hkval (slotOf_inj hc.1 (Ne.symm hjr) heq)
              have h0ne : (0 : ℕ) ≠ slotOf r.val j := by omega
              refine ⟨hc.1, by dsimp only [jr]; rw [hst_ne k₀ hkne]; exact hc.2.1, fun hle => ?_, fun hge => ?_⟩
              · dsimp only [jr] at hle ⊢; rw [hst_ne _ hrne] at hle
                have hp2 := hc.2.2.1 hle; simp [h0ne, hne_slot, hp2.1, hp2.2]
              · dsimp only [jr] at hge ⊢; rw [hst_ne _ hrne] at hge; simp [hne_slot, hc.2.2.2 hge]
          · have hjval : j'.val ≠ j := fun h => hjr' (Fin.ext h)
            have hc := hInv.comp_ok j'; rw [hreg_ne j' hjval, show status' j' = status j' by simp [status', hjr']]
            cases hsj : status j' with
            | untouched =>
              rw [hsj] at hc; refine ⟨?_, ?_, hc.2.2⟩
              · by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
                · exfalso; have h1 := hc.1; rw [hrj', hp] at h1; simp [fig3Rank] at h1; omega
                · rw [hst_ne _ hrj']; exact hc.1
              · intro k hkj; by_cases hrk : k = r
                · subst k; have hle := hc.2.1 r hkj; rw [hp] at hle; simp [fig3Rank] at hle
                  rw [hpr]; simp [fig3Rank]; omega
                · rw [hst_ne k hrk]; exact hc.2.1 k hkj
            | ownerWon =>
              rw [hsj] at hc; refine ⟨?_, hc.2⟩
              by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
              · rw [hrj', hpr]; simp [fig3Rank]
              · rw [hst_ne _ hrj']; exact hc.1
            | otherWon k₀ =>
              rw [hsj] at hc; dsimp only at hc
              refine ⟨hc.1, ?_, fun hle => hc.2.2.1 ?_, fun hge => hc.2.2.2 ?_⟩
              · by_cases hrk : k₀ = r
                · subst k₀; rw [hpr]; have := hc.2.1; rw [hp] at this; simp [fig3Rank] at this ⊢; omega
                · rw [hst_ne k₀ hrk]; exact hc.2.1
              · by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
                · exfalso; rw [hrj', hpr] at hle; simp [fig3Rank] at hle; omega
                · rw [hst_ne _ hrj'] at hle; exact hle
              · by_cases hrj' : (⟨j'.val, by omega⟩ : Fin n) = r
                · rw [hrj', hp]; simp [fig3Rank]
                · rw [hst_ne _ hrj'] at hge; exact hge
    · exact ⟨status, fig3_step_local_inv hInv (by simp [fig3PolAlgo, hp])
        (by simp [fig3PolAlgo, hp, hj]), fun _ _ => rfl⟩
  | readReg j out =>
    by_cases hj : j < n - 1
    · obtain ⟨hobj, hpr⟩ := fig3_step_readReg C hp hj
      by_cases hwon : fig3Won pol n (fig3GetReg pol C.objVal ⟨j, hj⟩) = true
      · simp only [hwon, ↓reduceIte] at hpr
        refine ⟨status, fig3_read_preserve hInv hobj hst_ne (by rw [hpr]; exact hinp)
          (by rw [hpr]; simp [Fig3ValidPhase, hj]) (by rw [hp]; simp [fig3Rank])
          (by rw [hpr, hp]; simp [fig3Rank])
          (fun _ _ hij => by rw [hpr] at hij; cases hij) ?_
          (fun hij => by rw [hpr] at hij; cases hij)
          (fun _ hij => by rw [hpr] at hij; cases hij), fun _ _ => rfl⟩
        intro j' hj' out' hij; rw [hpr] at hij; cases hij
        cases hsj : status ⟨j, hj'⟩ with
        | ownerWon => rfl
        | untouched => exact absurd hsj (fig3_all_touched_of_read hInv (by rw [hp]; simp [fig3Rank]) _)
        | otherWon k₀ => have := fig3Won_eq_false_of_otherWon hInv hsj; rw [this] at hwon; cases hwon
      · have hwon_f : fig3Won pol n (fig3GetReg pol C.objVal ⟨j, hj⟩) = false := Bool.eq_false_iff.2 hwon
        simp only [hwon_f, Bool.false_eq_true, ↓reduceIte] at hpr
        refine ⟨status, fig3_read_preserve hInv hobj hst_ne (by rw [hpr]; exact hinp)
          (by rw [hpr]; simp [Fig3ValidPhase]; omega) (by rw [hp]; simp [fig3Rank])
          (by rw [hpr, hp]; simp [fig3Rank]) ?_
          (fun _ _ _ hij => by rw [hpr] at hij; cases hij)
          (fun hij => by rw [hpr] at hij; cases hij)
          (fun _ hij => by rw [hpr] at hij; cases hij), fun _ _ => rfl⟩
        intro j' out' hij; rw [hpr] at hij; cases hij
        have hnot_own : status ⟨j, hj⟩ ≠ .ownerWon := fun hw => by
          have := fig3Won_eq_true_of_ownerWon hInv hw; rw [this] at hwon_f; cases hwon_f
        rw [(hInv.read_ok r).2 j out hp]; simp only [fig2WinnerUpTo, hj, ↓reduceDIte, hnot_own, ↓reduceIte]
    · exact ⟨status, fig3_step_local_inv hInv (by simp [fig3PolAlgo, hp])
        (by simp [fig3PolAlgo, hp, hj]), fun _ _ => rfl⟩
  | readWinIn j out =>
    by_cases hj : j < n - 1
    · obtain ⟨hobj, hpr⟩ := fig3_step_readWinIn C hp hj
      have hown : status ⟨j, hj⟩ = .ownerWon := hInv.readWin_ok r j hj out hp
      have hcomp := hInv.comp_ok ⟨j, hj⟩; rw [hown] at hcomp
      have hget : fig3GetIn pol C.objVal ⟨j, by omega⟩ = some (inp ⟨j, by omega⟩) :=
        (hInv.proc_ok ⟨j, by omega⟩).2.2.1 (by dsimp only at hcomp; have := hcomp.1; omega)
      rw [hget] at hpr
      refine ⟨status, fig3_read_preserve hInv hobj hst_ne (by rw [hpr]; exact hinp)
        (by rw [hpr]; simp [Fig3ValidPhase]; omega) (by rw [hp]; simp [fig3Rank]; omega)
        (by rw [hpr, hp]; simp [fig3Rank]) ?_
        (fun _ _ _ hij => by rw [hpr] at hij; cases hij)
        (fun hij => by rw [hpr] at hij; cases hij)
        (fun _ hij => by rw [hpr] at hij; cases hij), fun _ _ => rfl⟩
      intro j' out' hij; rw [hpr] at hij; cases hij; unfold fig2WinnerUpTo; simp [hj, hown]
    · exact ⟨status, fig3_step_local_inv hInv (by simp [fig3PolAlgo, hp])
        (by simp [fig3PolAlgo, hp, hj]), fun _ _ => rfl⟩
  | readLastIn =>
    obtain ⟨hobj, hpr⟩ := fig3_step_readLastIn C hp
    have hnone_own : ∀ j : Fin (n - 1), status j ≠ .ownerWon := hInv.readLast_ok r hp
    have hlast_rank : 1 ≤ fig3Rank n (C.procState ⟨n - 1, by omega⟩).phase := by
      by_contra h0; have hzero : fig3Rank n (C.procState ⟨n - 1, by omega⟩).phase = 0 := by omega
      rcases hInv.last_guard hzero with hall | ⟨j₀, hj₀⟩
      · exact fig3_all_touched_of_read hInv (by rw [hp]; simp [fig3Rank]; omega) ⟨0, by
          by_contra hn1; have hreq : (⟨n - 1, by omega⟩ : Fin n) = r := Fin.ext (by omega)
          rw [hreq, hp] at hzero; simp [fig3Rank] at hzero⟩ (hall _)
      · exact hnone_own j₀ hj₀
    rw [(hInv.proc_ok ⟨n - 1, by omega⟩).2.2.1 hlast_rank] at hpr
    refine ⟨status, fig3_read_preserve hInv hobj hst_ne (by rw [hpr]; exact hinp)
      (by rw [hpr]; simp [Fig3ValidPhase]) (by rw [hp]; simp [fig3Rank]; omega)
      (by rw [hpr]; try rw [hp]; simp [fig3Rank])
      (fun _ _ hij => by rw [hpr] at hij; cases hij)
      (fun _ _ _ hij => by rw [hpr] at hij; cases hij)
      (fun hij => by rw [hpr] at hij; cases hij) ?_, fun _ _ => rfl⟩
    intro v hij; rw [hpr] at hij; cases hij
    rw [(fig2WinnerUpTo_eq_none_iff status inp (n - 1)).2 fun j _ => hnone_own j]; rfl

private theorem fig3_exec_inv {pol : Bool} {n : ℕ} (hn : 1 ≤ n) {V : Type} (inp : Fin n → V)
    (α : List (Fin n)) :
    ∃ status : Fin (n - 1) → CompStatus n,
      Fig3Inv hn inp ((fig3PolAlgo pol hn V).exec ((fig3PolAlgo pol hn V).initConfig inp) α) status := by
  induction α using List.reverseRecOn with
  | nil => exact ⟨_, fig3_init_inv pol hn inp⟩
  | append_singleton α r ih =>
    obtain ⟨status, hInv⟩ := ih
    obtain ⟨status', hInv', _⟩ := fig3_step_inv hInv r
    rw [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
    exact ⟨status', hInv'⟩

private theorem fig3_decided_eq {pol : Bool} {n : ℕ} (hn : 1 ≤ n) {V : Type}
    (s : (fig3PolAlgo pol hn V).State) (v : V) :
    (fig3PolAlgo pol hn V).decided s = some v ↔ s.phase = .done v := by
  cases h : s.phase <;> simp [fig3PolAlgo, h]

private theorem fig3_step_rank_advance {pol : Bool} {n : ℕ} (hn : 1 ≤ n) {V : Type}
    (C : DetConfig (fig3PolAlgo pol hn V)) (r : Fin n)
    (hvalid : Fig3ValidPhase n r (C.procState r).phase) :
    ((fig3PolAlgo pol hn V).decided (C.procState r)).isSome ∨
      fig3Rank n (C.procState r).phase + 1 ≤
        fig3Rank n (((fig3PolAlgo pol hn V).step C r).procState r).phase := by
  cases hp : (C.procState r).phase with
  | done v => left; simp [fig3PolAlgo, hp]
  | writeIn =>
    right; obtain ⟨hpr, _⟩ := fig3_step_writeIn C hp
    by_cases hlt : r.val < n - 1 <;> simp [hpr, hlt, fig3Rank]
  | doXor =>
    right; simp only [Fig3ValidPhase, hp] at hvalid
    obtain ⟨hpr, _⟩ := fig3_step_doXor C hp hvalid; simp [hpr, fig3Rank]
  | doChal j =>
    right; by_cases hj : j < n - 1
    · by_cases hjr : j = r.val
      · have hstep : ((fig3PolAlgo pol hn V).step C r).procState r =
            { (C.procState r) with phase := .doChal (j + 1) } := by
          unfold DetAlgo.step fig3PolAlgo; simp only [hp, hj, ↓reduceDIte]
          simp only [hjr, ↓reduceIte, Function.update_self]
        simp [hstep, fig3Rank]
      · obtain ⟨hpr, _⟩ := fig3_step_doChal C hp hj hjr; simp [hpr, fig3Rank]
    · simp only [Fig3ValidPhase, hp] at hvalid
      simp [DetAlgo.step, fig3PolAlgo, hp, hj, fig3Rank]; omega
  | readReg j out =>
    right; by_cases hj : j < n - 1
    · obtain ⟨_, hpr⟩ := fig3_step_readReg C hp hj
      by_cases hwon : fig3Won pol n (fig3GetReg pol C.objVal ⟨j, hj⟩) = true
      · simp [hpr, hwon, fig3Rank]
      · simp [hpr, Bool.eq_false_iff.2 hwon, fig3Rank]
    · rw [hp] at hvalid; simp only [Fig3ValidPhase] at hvalid
      cases out <;> simp [DetAlgo.step, fig3PolAlgo, hp, hj, fig3Rank] <;> omega
  | readWinIn j out =>
    right; simp only [Fig3ValidPhase, hp] at hvalid
    obtain ⟨_, hpr⟩ := fig3_step_readWinIn C hp hvalid
    cases hg : fig3GetIn pol C.objVal ⟨j, by omega⟩ <;> simp [hpr, hg, fig3Rank] <;> omega
  | readLastIn =>
    right; obtain ⟨_, hpr⟩ := fig3_step_readLastIn C hp
    cases hg : fig3GetIn pol C.objVal ⟨n - 1, by omega⟩ <;> simp [hpr, hg, fig3Rank]

/-- Polarized Figure 3 correctness for all `1 ≤ n` and proposal types `Val`. -/
theorem fig3Pol_solves_waitFreeConsensus (pol : Bool) {n : ℕ} (hn : 1 ≤ n) (Val : Type) :
    SolvesWaitFreeConsensus (fig3PolAlgo pol hn Val) where
  validity := fun inp α p v hdec => by
    obtain ⟨status, hInv⟩ := fig3_exec_inv (pol := pol) hn inp α
    rw [fig3_decided_eq hn] at hdec; exact (hInv.done_ok p v hdec).2
  agreement := fun C hC p q u v hu hv => by
    rcases hC with ⟨inp, α, rfl⟩
    obtain ⟨status, hInv⟩ := fig3_exec_inv (pol := pol) hn inp α
    rw [fig3_decided_eq hn] at hu hv; rw [(hInv.done_ok p u hu).1, (hInv.done_ok q v hv).1]
  waitFree := by
    refine waitFree_of_bounded (fig3PolAlgo pol hn Val) (3 * n + 2) fun inp α p hcnt => ?_
    have hprog : ∀ β : List (Fin n),
        ((fig3PolAlgo pol hn Val).decided
          (((fig3PolAlgo pol hn Val).exec ((fig3PolAlgo pol hn Val).initConfig inp) β).procState p)).isSome ∨
        β.count p ≤ fig3Rank n
          (((fig3PolAlgo pol hn Val).exec ((fig3PolAlgo pol hn Val).initConfig inp) β).procState p).phase := by
      intro β; induction β using List.reverseRecOn with
      | nil => right; simp [DetAlgo.initConfig, fig3PolAlgo, fig3Rank]
      | append_singleton β q ih =>
        obtain ⟨status, hInv⟩ := fig3_exec_inv (pol := pol) hn inp β
        rw [DetAlgo.exec_append, DetAlgo.exec_cons, DetAlgo.exec_nil]
        rcases ih with hdone | hle
        · left
          cases hdec : (fig3PolAlgo pol hn Val).decided
              (((fig3PolAlgo pol hn Val).exec ((fig3PolAlgo pol hn Val).initConfig inp) β).procState p) with
          | none => rw [hdec] at hdone; simp at hdone
          | some v =>
            have hm := (fig3PolAlgo pol hn Val).exec_decided_mono _ [q] hdec
            rw [DetAlgo.exec_cons, DetAlgo.exec_nil] at hm; rw [hm]; rfl
        · by_cases hqp : q = p
          · subst q
            rcases fig3_step_rank_advance (pol := pol) hn _ p (hInv.proc_ok p).2.1 with hdec | hadv
            · left
              cases h0 : (fig3PolAlgo pol hn Val).decided
                  (((fig3PolAlgo pol hn Val).exec ((fig3PolAlgo pol hn Val).initConfig inp) β).procState p) with
              | none => rw [h0] at hdec; simp at hdec
              | some v =>
                have hm := (fig3PolAlgo pol hn Val).exec_decided_mono _ [p] h0
                rw [DetAlgo.exec_cons, DetAlgo.exec_nil] at hm; rw [hm]; rfl
            · right; rw [List.count_append, List.count_cons_self, List.count_nil]; omega
          · right
            rw [List.count_append, List.count_cons, beq_false_of_ne hqp,
              List.count_nil, (fig3PolAlgo pol hn Val).step_procState_ne _ q (Ne.symm hqp)]
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
    rcases hprog α with hdone | hle
    · exact hdone
    · obtain ⟨status, hInv⟩ := fig3_exec_inv (pol := pol) hn inp α
      have hval := (hInv.proc_ok p).2.1
      have hge : 3 * n + 2 ≤ fig3Rank n
          (((fig3PolAlgo pol hn Val).exec ((fig3PolAlgo pol hn Val).initConfig inp) α).procState p).phase :=
        le_trans hcnt hle
      cases hp : (((fig3PolAlgo pol hn Val).exec ((fig3PolAlgo pol hn Val).initConfig inp) α).procState p).phase with
      | writeIn | doXor | readLastIn => rw [hp] at hge; simp [fig3Rank] at hge
      | doChal j | readReg j _ | readWinIn j _ =>
        rw [hp] at hval hge; simp [Fig3ValidPhase, fig3Rank] at hval hge; omega
      | done v => rw [(fig3_decided_eq hn _ v).2 hp]; rfl

/-- Theorem 6 (`n`-bit `OR/XOR`): Figure 3 (`pol = false`, `[0,...,0]`-initialized) solves
`n`-process wait-free consensus over `n`-bit `OR/XOR` registers. -/
theorem theorem6_orXor_consensus {n : ℕ} (hn : 1 ≤ n) (Val : Type) :
    SolvesWaitFreeConsensus (fig3PolAlgo false hn Val) :=
  fig3Pol_solves_waitFreeConsensus false hn Val

/-- Theorem 6 (`n`-bit `AND/OR/XOR`): the `OR/XOR` protocol also solves `n`-process wait-free
consensus over `n`-bit `AND/OR/XOR` registers (`BitwiseSystem andOrXorAllowed n`). -/
theorem theorem6_andOrXor_consensus {n : ℕ} (hn : 1 ≤ n) (Val : Type) :
    SolvesWaitFreeConsensus (fig3PolAlgo false hn Val) ∧
      BitwiseSystem andOrXorAllowed n (fig3PolObj false n Val) :=
  ⟨fig3Pol_solves_waitFreeConsensus false hn Val, fig3PolObj_andOrXorSystem n Val⟩

/-- Theorem 6 (`n`-bit `[1,...,1]`-initialized `AND/XOR`): the Boolean dual (`pol = true`,
`[1,...,1]`-initialized) solves `n`-process wait-free consensus over `n`-bit `AND/XOR` registers. -/
theorem theorem6_andXor_consensus {n : ℕ} (hn : 1 ≤ n) (Val : Type) :
    SolvesWaitFreeConsensus (fig3PolAlgo true hn Val) ∧
      BitwiseSystem andXorAllowed n (fig3PolObj true n Val) :=
  ⟨fig3Pol_solves_waitFreeConsensus true hn Val, fig3PolObj_andXorSystem n Val⟩

/-- Corollary 7 (`CN(OR/XOR_x) ≥ max 1 x`): for `1 ≤ x` and `1 ≤ n ≤ max 1 x`, `x`-bit `OR/XOR`
registers plus read/write registers solve `n`-process wait-free consensus. -/
theorem corollary7_orXor_cn_ge {x : ℕ} (hx : 1 ≤ x) (Val : Type) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ max 1 x) :
    BitwiseConsensusSolvable orXorAllowed x n Val := by
  have hx_ge : n ≤ x := by have : max 1 x = x := Nat.max_eq_right hx; omega
  let obj₂ : Fin (numObjs n) → ObjSpec := fun o =>
    if o.val < n then rwRegSpec (Option Val) none
    else OrXorRegSpec x (padInit (fun _ : Fin n => false) false)
  let sim : ∀ o : Fin (numObjs n), ObjSimSpec (fig3PolObj false n Val o) (obj₂ o) := fun o => by
    dsimp only [obj₂]
    split_ifs with ho
    · exact cast (congrArg (fun S => ObjSimSpec S _) (fig3Obj_eq_of_lt false ho).symm)
        (ObjSimSpec.refl _)
    · exact cast (congrArg (fun S => ObjSimSpec S _) (fig3Obj_eq_of_not_lt false ho).symm)
        (padOrXorSim hx_ge (fun _ : Fin n => false))
  refine ⟨numObjs n, obj₂, ?_, simDetAlgo sim (fig3PolAlgo false hn1 Val),
    simDetAlgo_preserves_waitFreeConsensus sim (fig3Pol_solves_waitFreeConsensus false hn1 Val)⟩
  intro o; dsimp only [obj₂]; split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option Val) none
  · right; exact ⟨orXorRegSpecView x (padInit (fun _ : Fin n => false) false)⟩

/-- Corollary 7 (`CN(AND/OR/XOR_x) ≥ max 1 x`): for `1 ≤ x` and `1 ≤ n ≤ max 1 x`, `x`-bit
`AND/OR/XOR` registers plus read/write registers solve `n`-process wait-free consensus. -/
theorem corollary7_andOrXor_cn_ge {x : ℕ} (hx : 1 ≤ x) (Val : Type) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ max 1 x) :
    BitwiseConsensusSolvable andOrXorAllowed x n Val := by
  have hx_ge : n ≤ x := by have : max 1 x = x := Nat.max_eq_right hx; omega
  let obj₂ : Fin (numObjs n) → ObjSpec := fun o =>
    if o.val < n then rwRegSpec (Option Val) none
    else AndOrXorRegSpec x (padInit (fun _ : Fin n => false) false)
  let sim : ∀ o : Fin (numObjs n), ObjSimSpec (fig3PolObj false n Val o) (obj₂ o) := fun o => by
    dsimp only [obj₂]
    split_ifs with ho
    · exact cast (congrArg (fun S => ObjSimSpec S _) (fig3Obj_eq_of_lt false ho).symm)
        (ObjSimSpec.refl _)
    · exact cast (congrArg (fun S => ObjSimSpec S _) (fig3Obj_eq_of_not_lt false ho).symm)
        ((padOrXorSim hx_ge (fun _ : Fin n => false)).trans
          (orXorToAndOrXorSim x (padInit (fun _ : Fin n => false) false)))
  refine ⟨numObjs n, obj₂, ?_, simDetAlgo sim (fig3PolAlgo false hn1 Val),
    simDetAlgo_preserves_waitFreeConsensus sim (fig3Pol_solves_waitFreeConsensus false hn1 Val)⟩
  intro o; dsimp only [obj₂]; split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option Val) none
  · right; exact ⟨andOrXorRegSpecView x (padInit (fun _ : Fin n => false) false)⟩

/-- Corollary 7 (`CN(AND/XOR_x) ≥ max 1 x`): for `1 ≤ x` and `1 ≤ n ≤ max 1 x`, `[1,...,1]`-
initialized `x`-bit `AND/XOR` registers plus read/write registers solve `n`-process wait-free
consensus. -/
theorem corollary7_andXor_cn_ge {x : ℕ} (hx : 1 ≤ x) (Val : Type) {n : ℕ}
    (hn1 : 1 ≤ n) (hn : n ≤ max 1 x) :
    BitwiseConsensusSolvable andXorAllowed x n Val := by
  have hx_ge : n ≤ x := by have : max 1 x = x := Nat.max_eq_right hx; omega
  let obj₂ : Fin (numObjs n) → ObjSpec := fun o =>
    if o.val < n then rwRegSpec (Option Val) none
    else AndXorRegSpec x (padInit (fun _ : Fin n => true) true)
  let sim : ∀ o : Fin (numObjs n), ObjSimSpec (fig3PolObj true n Val o) (obj₂ o) := fun o => by
    dsimp only [obj₂]
    split_ifs with ho
    · exact cast (congrArg (fun S => ObjSimSpec S _) (fig3Obj_eq_of_lt true ho).symm)
        (ObjSimSpec.refl _)
    · exact cast (congrArg (fun S => ObjSimSpec S _) (fig3Obj_eq_of_not_lt true ho).symm)
        (padAndXorSim hx_ge (fun _ : Fin n => true))
  refine ⟨numObjs n, obj₂, ?_, simDetAlgo sim (fig3PolAlgo true hn1 Val),
    simDetAlgo_preserves_waitFreeConsensus sim (fig3Pol_solves_waitFreeConsensus true hn1 Val)⟩
  intro o; dsimp only [obj₂]; split_ifs with ho
  · left; exact rwRegSpec_isRWLikeSpec (Option Val) none
  · right; exact ⟨andXorRegSpecView x (padInit (fun _ : Fin n => true) true)⟩

/-- Direct witness for `1 ≤ n ≤ x`: `x`-bit `AND/OR/XOR` solves `n`-process consensus. -/
theorem andOrXor_solves_le_x {n x : ℕ} (hn : 1 ≤ n) (hx : n ≤ x) (Val : Type) :
    BitwiseConsensusSolvable andOrXorAllowed x n Val :=
  corollary7_andOrXor_cn_ge (le_trans hn hx) Val hn (le_trans hx (le_max_right 1 x))

end Figure3XorAlgorithms

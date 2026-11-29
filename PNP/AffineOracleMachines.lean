/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AffineRelativizationCore

/-!
# Symmetric Affine Oracle Machines and Full Subsumption

This module completes the machine-level symmetric subsumption framework of
**Aydinlioglu & Bach** (*CCC 2018* / `ECCC TR16-040` Rev #3, *Affine Relativization:
Unifying the Algebrization and Relativization Barriers*) on top of
`PNP.AffineRelativizationCore` and `PNP.MachineAlgebrizationCore`.

Prior mechanization credit: `PNP.MachineAlgebrizationCore`, `PNP.MachineAlgebrizationBarrier`,
and `open-goat/pequalnp-proofs` (`Library/L065.lean`, `Library/L076.lean`) formalize
Aaronson–Wigderson asymmetric oracle machines (`O` vs `Õ`); to our knowledge
`PNP.AffineRelativizationCore`, this module, and `PNP.AffineRelativizationBarrier` provide
the first mechanized formalization of Aydinlioglu–Bach symmetric affine relativization.

## Main Components

1. **Clocked Boolean-Query Machine Filter (`filterBoolQueryMachine`):**
   - Given any `M : AlgOracleMachine` and polynomial step clock `T(n) = c_t * (n + 2)^k_t`,
     compiles `M` into `filterBoolQueryMachine M c_t k_t : AlgOracleMachine` using a
     constant-overhead preamble to initialize a step counter in `work 1`, virtualizing `M`'s
     8 registers (`Fin 8`) in `work 2..9`, and fixed-stride (`boolSimStride = 40`)
     instruction slots that enforce `{0, 1}^m` Booleanity on every oracle query modulo
     `algPrime m`.
   - Proves two-way exact simulation (`filterBoolQueryMachine_halted_iff`): `M` accepts `(x, w)`
     over `boolOracleAsAlg O` in `T` steps iff `filterBoolQueryMachine M c_t k_t` accepts
     `(x, w)` over any affine extension `A` (`IsAffineOracle A`, `O = extractBoolOracle A`)
     within `filterClockCoef c_t k_t * (|x| + 2)^filterClockExp k_t` steps.
2. **Symmetric Subsumption for `P`, `NP`, `coNP`, and `P/poly`:**
   - `inAlgP_bool_subseteq_inSymP`, `inAlgNP_subseteq_inSymNP`, `inAlgCoNP_subseteq_inSymCoNP`:
     for every `A` with `IsAffineOracle A`, Boolean-oracle `P^O`, `NP^O`, and `coNP^O`
     embed cleanly into symmetric `P^A`, `NP^A`, and `coNP^A`.
   - `affine_relativization_subsumes_bgs_and_aw`: establishes the complete symmetric
     projection theorem unifying BGS relativization and AW algebrization across `P`, `NP`,
     `coNP`, and `P/poly`.

**Scope boundary.** All complexity classes and oracle constructions are relativized over
explicit oracle models; unrelativized `P vs NP` remains open and is not claimed.
-/

namespace PNP.AffineOracleMachines

open PNP.AlgebrizationBarrier
open PNP.MachineAlgebrizationCore
open PNP.AffineRelativizationCore

/-- Length of the clock-initialization preamble (`16` instructions). -/
def boolPreambleLen : Nat := 16

/-- Fixed instruction stride (`40`) per original instruction in `filterBoolQueryMachine`. -/
def boolSimStride : Nat := 40

/-- Starting program counter for compiled instruction `pc` (`16 + pc * 40`). -/
def slotBase (pc : Nat) : Nat :=
  boolPreambleLen + pc * boolSimStride

/-- Clock initialization preamble computing `c_t * (|x| + 2)^k_t` into `work 1`. -/
def boolClockPreamble (c_t k_t : Nat) : List AlgInstr :=
  [ .inputLen 0
  , .loadConst 1 2
  , .add 0 0 1
  , .loadConst 1 1
  , .loadConst 2 k_t
  , .loadConst 3 1
  , .jz 2 10
  , .mul 1 1 0
  , .sub 2 2 3
  , .jmp 6
  , .loadConst 0 c_t
  , .mul 0 0 1
  , .loadConst 1 1
  , .storeWork 1 0
  , .jmp (slotBase 0)
  , .halt 0 ]

/-- Pad a `boolSimStride`-sized instruction slot starting with its 10-instruction clock-check
header, followed by `body` at `slotBase pc + 10`, padded with jumps to `slotBase (pc + 1)`. -/
def compileClockedSlot (pc : Nat) (body : List AlgInstr) : List AlgInstr :=
  let base := slotBase pc
  let hdr : List AlgInstr :=
    [ .loadConst 0 1
    , .loadWork 1 0
    , .jz 1 (base + 8)
    , .loadConst 2 1
    , .sub 1 1 2
    , .storeWork 0 1
    , .jmp (base + 10)
    , .jmp (base + 10)
    , .loadConst 0 0
    , .halt 0 ]
  let full := hdr ++ body
  full ++ List.replicate (boolSimStride - full.length) (.jmp (slotBase (pc + 1)))

/-- Compile one binary register-arithmetic instruction `op 1 1 2` (`dst`, `a`, `b : Fin 8`). -/
def compileBinOpSlot (pc : Nat) (op : Fin 8 → Fin 8 → Fin 8 → AlgInstr) (dst a b : Fin 8) :
    List AlgInstr :=
  compileClockedSlot pc
    [ .loadConst 0 (2 + a.1)
    , .loadWork 1 0
    , .loadConst 0 (2 + b.1)
    , .loadWork 2 0
    , op 1 1 2
    , .loadConst 0 (2 + dst.1)
    , .storeWork 0 1
    , .jmp (slotBase (pc + 1)) ]

/-- Compile one original instruction `instr` at `pc` using virtualized register file
`work (2 + r.1)` (`r : Fin 8`), `work 0 = qbuf.length`, `work 1 = stepsLeft`,
`work (2 * i + 11) = qbuf[i]`, and `work (2 * a + 10) = origWork a`. -/
def compileClockedInstr (pc : Nat) : AlgInstr → List AlgInstr
  | .halt r => compileClockedSlot pc [.loadConst 0 (2 + r.1), .loadWork 1 0, .halt 1]
  | .loadConst dst c =>
      compileClockedSlot pc [.loadConst 0 (2 + dst.1), .loadConst 1 c, .storeWork 0 1,
        .jmp (slotBase (pc + 1))]
  | .mov dst src =>
      compileClockedSlot pc [.loadConst 0 (2 + src.1), .loadWork 1 0,
        .loadConst 0 (2 + dst.1), .storeWork 0 1, .jmp (slotBase (pc + 1))]
  | .inputLen dst =>
      compileClockedSlot pc [.inputLen 1, .loadConst 0 (2 + dst.1), .storeWork 0 1,
        .jmp (slotBase (pc + 1))]
  | .readInput dst idx =>
      compileClockedSlot pc [.loadConst 0 (2 + idx.1), .loadWork 1 0, .readInput 1 1,
        .loadConst 0 (2 + dst.1), .storeWork 0 1, .jmp (slotBase (pc + 1))]
  | .witnessLen dst =>
      compileClockedSlot pc [.witnessLen 1, .loadConst 0 (2 + dst.1), .storeWork 0 1,
        .jmp (slotBase (pc + 1))]
  | .readWitness dst idx =>
      compileClockedSlot pc [.loadConst 0 (2 + idx.1), .loadWork 1 0, .readWitness 1 1,
        .loadConst 0 (2 + dst.1), .storeWork 0 1, .jmp (slotBase (pc + 1))]
  | .loadWork dst addr =>
      compileClockedSlot pc
        [ .loadConst 0 (2 + addr.1), .loadWork 1 0, .loadConst 2 2, .mul 1 1 2
        , .loadConst 2 10, .add 1 1 2, .loadWork 1 1
        , .loadConst 0 (2 + dst.1), .storeWork 0 1, .jmp (slotBase (pc + 1)) ]
  | .storeWork addr val =>
      compileClockedSlot pc
        [ .loadConst 0 (2 + addr.1), .loadWork 1 0, .loadConst 2 2, .mul 1 1 2
        , .loadConst 2 10, .add 1 1 2
        , .loadConst 0 (2 + val.1), .loadWork 2 0, .storeWork 1 2, .jmp (slotBase (pc + 1)) ]
  | .add dst a b => compileBinOpSlot pc AlgInstr.add dst a b
  | .sub dst a b => compileBinOpSlot pc AlgInstr.sub dst a b
  | .mul dst a b => compileBinOpSlot pc AlgInstr.mul dst a b
  | .div dst a b => compileBinOpSlot pc AlgInstr.div dst a b
  | .mod dst a b => compileBinOpSlot pc AlgInstr.mod dst a b
  | .loadPrime dst dim =>
      compileClockedSlot pc [.loadConst 0 (2 + dim.1), .loadWork 1 0, .loadPrime 1 1,
        .loadConst 0 (2 + dst.1), .storeWork 0 1, .jmp (slotBase (pc + 1))]
  | .jz r tgt =>
      compileClockedSlot pc [.loadConst 0 (2 + r.1), .loadWork 1 0, .jz 1 (slotBase tgt),
        .jmp (slotBase (pc + 1))]
  | .jeq a b tgt =>
      compileClockedSlot pc [.loadConst 0 (2 + a.1), .loadWork 1 0,
        .loadConst 0 (2 + b.1), .loadWork 2 0, .jeq 1 2 (slotBase tgt),
        .jmp (slotBase (pc + 1))]
  | .jmp tgt => compileClockedSlot pc [.jmp (slotBase tgt)]
  | .clearQuery =>
      compileClockedSlot pc [.clearQuery, .loadConst 0 0, .loadConst 1 0, .storeWork 0 1,
        .jmp (slotBase (pc + 1))]
  | .pushQuery r =>
      compileClockedSlot pc
        [ .loadConst 0 (2 + r.1), .loadWork 4 0
        , .loadConst 0 0, .loadWork 1 0
        , .loadConst 2 2, .mul 3 2 1, .loadConst 5 11, .add 3 3 5, .storeWork 3 4
        , .loadConst 5 1, .add 1 1 5, .storeWork 0 1
        , .pushQuery 4, .jmp (slotBase (pc + 1)) ]
  | .queryOracle dst =>
      let bodyOff := slotBase pc + 10
      compileClockedSlot pc
        [ .loadConst 0 0, .loadWork 1 0, .loadPrime 2 1
        , .loadConst 3 0, .loadConst 4 1, .loadConst 5 1, .loadConst 6 2, .loadConst 0 11
        , .jeq 3 1 (bodyOff + 18)
        , .mul 7 6 3, .add 7 7 0, .loadWork 7 7, .mod 7 7 2
        , .jz 7 (bodyOff + 16), .jeq 7 5 (bodyOff + 16), .loadConst 4 0
        , .add 3 3 5, .jmp (bodyOff + 8)
        , .queryOracle 7
        , .jz 4 (bodyOff + 21)
        , .jmp (bodyOff + 22)
        , .loadConst 7 0
        , .loadConst 0 (2 + dst.1), .storeWork 0 7, .jmp (slotBase (pc + 1)) ]

/-- **Clocked Boolean-Query Machine Filter (`filterBoolQueryMachine`):**
Transforms any `AlgOracleMachine` `M` and polynomial step clock `c_t * (|x| + 2)^k_t` into a
machine running against any affine extension `A = affineExt O`, executing at most
`c_t * (|x| + 2)^k_t` instructions of `M` while filtering non-Boolean field queries in-place
to `0`. -/
def filterBoolQueryMachine (M : AlgOracleMachine) (c_t k_t : Nat) : AlgOracleMachine :=
  { code := boolClockPreamble c_t k_t ++
      ((List.range M.code.length).map fun pc =>
        compileClockedInstr pc (M.code[pc]?.getD (.halt 0))).flatten }

private theorem boolClockPreamble_length (c_t k_t : Nat) :
    (boolClockPreamble c_t k_t).length = boolPreambleLen := rfl

private theorem compileClockedInstr_length (pc : Nat) (instr : AlgInstr) :
    (compileClockedInstr pc instr).length = boolSimStride := by
  cases instr <;> simp [compileClockedInstr, compileBinOpSlot, compileClockedSlot, boolSimStride]

private theorem flatten_uniform_length {α : Type _} (bs : List (List α)) (s : Nat)
    (hlen : ∀ b ∈ bs, b.length = s) : bs.flatten.length = bs.length * s := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
      simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [hlen b (by simp), ih (fun b' hb => hlen b' (by simp [hb])), Nat.add_comm]

private theorem flatten_uniform_getElem? {α : Type _} (bs : List (List α)) (s : Nat)
    (hlen : ∀ b ∈ bs, b.length = s) (pc k : Nat) (hk : k < s) :
    (let fl := bs.flatten; fl[pc * s + k]?) = (bs[pc]?).bind fun b => b[k]? := by
  dsimp only
  induction bs generalizing pc with
  | nil => simp
  | cons b bs ih =>
      have hb : b.length = s := hlen b (by simp)
      cases pc with
      | zero =>
          simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem?_cons_zero,
            Option.bind_some]
          rw [List.getElem?_append_left (by omega)]
      | succ pc' =>
          have hge : b.length ≤ (pc' + 1) * s + k := by
            rw [hb, Nat.succ_mul]; omega
          simp only [List.flatten_cons, List.getElem?_cons_succ]
          rw [List.getElem?_append_right hge]
          have hsub : (pc' + 1) * s + k - b.length = pc' * s + k := by
            rw [hb, Nat.succ_mul]; omega
          rw [hsub]
          exact ih (fun b' hb' => hlen b' (by simp [hb'])) pc'

private theorem filterBoolQueryMachine_code_length (M : AlgOracleMachine) (c_t k_t : Nat) :
    (filterBoolQueryMachine M c_t k_t).code.length =
      boolPreambleLen + M.code.length * boolSimStride := by
  simp only [filterBoolQueryMachine, List.length_append, boolClockPreamble_length]
  rw [flatten_uniform_length _ boolSimStride]
  · simp
  · intro b hb
    rcases List.mem_map.mp hb with ⟨pc, _, rfl⟩
    exact compileClockedInstr_length pc _

private theorem filterBoolQueryMachine_preamble_getElem? (M : AlgOracleMachine)
    (c_t k_t idx : Nat) (hidx : idx < boolPreambleLen) :
    (filterBoolQueryMachine M c_t k_t).code[idx]? =
      (let p := boolClockPreamble c_t k_t; p[idx]?) := by
  simp only [filterBoolQueryMachine]
  rw [List.getElem?_append_left (by rw [boolClockPreamble_length]; exact hidx)]

private theorem filterBoolQueryMachine_slot_getElem? (M : AlgOracleMachine) (c_t k_t : Nat)
    {pc k : Nat} {instr : AlgInstr} (hget : M.code[pc]? = some instr) (hk : k < boolSimStride) :
    (filterBoolQueryMachine M c_t k_t).code[slotBase pc + k]? =
      (let s := compileClockedInstr pc instr; s[k]?) := by
  have hlt : pc < M.code.length := List.getElem?_eq_some_iff.mp hget |>.1
  simp only [filterBoolQueryMachine, slotBase]
  rw [List.getElem?_append_right (by rw [boolClockPreamble_length]; omega)]
  rw [boolClockPreamble_length, Nat.add_assoc, Nat.add_sub_cancel_left]
  rw [flatten_uniform_getElem? _ boolSimStride (fun b hb => by
    rcases List.mem_map.mp hb with ⟨q, _, rfl⟩
    exact compileClockedInstr_length q _) pc k hk]
  simp [hlt]
  rw [(List.getElem_of_getElem? hget).2]

private theorem compileClockedSlot_hdr_getElem? (pc k : Nat) (body : List AlgInstr)
    (hk : k < 10) :
    (let s := compileClockedSlot pc body; s[k]?) =
      (let h : List AlgInstr :=
        [ .loadConst 0 1, .loadWork 1 0, .jz 1 (slotBase pc + 8)
        , .loadConst 2 1, .sub 1 1 2, .storeWork 0 1
        , .jmp (slotBase pc + 10), .jmp (slotBase pc + 10), .loadConst 0 0, .halt 0 ]
       h[k]?) := by
  dsimp only [compileClockedSlot]
  rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; exact hk)]

private theorem compileClockedSlot_body_getElem? (pc k : Nat) (body : List AlgInstr)
    (hk : k < body.length) :
    (let s := compileClockedSlot pc body; s[10 + k]?) = some (body[k]'hk) := by
  dsimp only [compileClockedSlot]
  rw [List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_append_right (by simp)]
  simp [List.getElem?_eq_getElem hk]

/-- Bisimulation invariant between `M` (over `boolOracleAsAlg O`) and
`filterBoolQueryMachine M c_t k_t` (over `A = affineExt O`) with `rem` budget steps left. -/
structure ClockedBoolSimMatch (rem : Nat) (st st' : AlgMachState) : Prop where
  -- Program counter maps to `slotBase st.pc` while unhalted.
  pc_eq : st.halted = none → st'.pc = slotBase st.pc
  -- Virtualized registers `work (2 + r.1)` mirror `st.regs r` (`r : Fin 8`).
  regs_eq : ∀ r : Fin 8, st'.work (2 + r.1) = st.regs r
  -- Input tape is identical.
  input_eq : st'.input = st.input
  -- Witness tape is identical.
  witness_eq : st'.witness = st.witness
  -- Query buffer is identical.
  qbuf_eq : st'.qbuf = st.qbuf
  -- Halted status is identical.
  halted_eq : st'.halted = st.halted
  -- Reserved `work 0` caches `st.qbuf.length`.
  work_qlen : st'.work 0 = st.qbuf.length
  -- Reserved `work 1` holds remaining budget `rem`.
  work_rem : st'.work 1 = rem
  -- Odd work addresses `2 * i + 11` cache `st.qbuf.getD i 0`.
  work_qbuf : ∀ i, i < st.qbuf.length → st'.work (2 * i + 11) = st.qbuf.getD i 0
  -- Even work addresses `2 * a + 10` mirror `st.work a`.
  work_tape : ∀ a, st'.work (2 * a + 10) = st.work a

private theorem setWork_ne {work : Nat → Nat} {a₁ a₂ v : Nat} (hne : a₁ ≠ a₂) :
    setWork work a₁ v a₂ = work a₂ := by
  simp [setWork, hne.symm]

private theorem setWork_eq (work : Nat → Nat) (a v : Nat) :
    setWork work a v a = v := by
  simp [setWork]

private theorem list_getD_append_self (xs : List Nat) (v : Nat) :
    (xs ++ [v]).getD xs.length 0 = v := by
  simp [List.getD]

private theorem list_getD_append_lt (xs ys : List Nat) {i : Nat} (hi : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp [List.getD, List.getElem?_append_left hi]

private theorem setReg_setReg (regs : Fin 8 → Nat) (r : Fin 8) (v₁ v₂ : Nat) :
    setReg (setReg regs r v₁) r v₂ = setReg regs r v₂ := by
  funext k; by_cases hk : k = r <;> simp [setReg, hk]

private theorem step_halt (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (r : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.halt r)) :
    stepAlgMachine M' A st = { st with halted := some (decide (st.regs r ≠ 0)) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_loadConst (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst : Fin 8) (c : Nat) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.loadConst dst c)) :
    stepAlgMachine M' A st = { st with pc := st.pc + 1, regs := setReg st.regs dst c } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_inputLen (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.inputLen dst)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst st.input.length } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_readInput (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst idx : Fin 8) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.readInput dst idx)) :
    stepAlgMachine M' A st =
      { st with
          pc := st.pc + 1
          regs := setReg st.regs dst
            (match st.input[st.regs idx]? with | some true => 1 | _ => 0) } := by
  simp [stepAlgMachine, hh, hc]
  cases st.input[st.regs idx]? with
  | none => rfl
  | some b => cases b <;> rfl

private theorem step_witnessLen (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.witnessLen dst)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst st.witness.length } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_readWitness (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst idx : Fin 8) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.readWitness dst idx)) :
    stepAlgMachine M' A st =
      { st with
          pc := st.pc + 1
          regs := setReg st.regs dst
            (match st.witness[st.regs idx]? with | some true => 1 | _ => 0) } := by
  simp [stepAlgMachine, hh, hc]
  cases st.witness[st.regs idx]? with
  | none => rfl
  | some b => cases b <;> rfl

private theorem step_loadWork (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst addr : Fin 8) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.loadWork dst addr)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (st.work (st.regs addr)) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_storeWork (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (addr val : Fin 8) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.storeWork addr val)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, work := setWork st.work (st.regs addr) (st.regs val) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_add (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst a b : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.add dst a b)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a + st.regs b) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_sub (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst a b : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.sub dst a b)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a - st.regs b) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_mul (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst a b : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.mul dst a b)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a * st.regs b) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_div (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst a b : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.div dst a b)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a / st.regs b) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_mod (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst a b : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.mod dst a b)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (st.regs a % st.regs b) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_loadPrime (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst dim : Fin 8) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.loadPrime dst dim)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (algPrime (st.regs dim)) } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_pushQuery (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (r : Fin 8) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.pushQuery r)) :
    stepAlgMachine M' A st =
      { st with pc := st.pc + 1, qbuf := st.qbuf ++ [st.regs r] } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_queryOracle (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (dst : Fin 8) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.queryOracle dst)) :
    stepAlgMachine M' A st =
      { st with
          pc := st.pc + 1
          regs := setReg st.regs dst (A st.qbuf.length (qbufToPoint st.qbuf)).val } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_jmp (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (tgt : Nat) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.jmp tgt)) :
    stepAlgMachine M' A st = { st with pc := tgt } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_clearQuery (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (hh : st.halted = none) (hc : M'.code[st.pc]? = some .clearQuery) :
    stepAlgMachine M' A st = { st with pc := st.pc + 1, qbuf := [] } := by
  simp [stepAlgMachine, hh, hc]

private theorem step_jz_true (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (r : Fin 8) (tgt : Nat) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.jz r tgt))
    (hr : st.regs r = 0) :
    stepAlgMachine M' A st = { st with pc := tgt } := by
  simp [stepAlgMachine, hh, hc, hr]

private theorem step_jz_false (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (r : Fin 8) (tgt : Nat) (hh : st.halted = none) (hc : M'.code[st.pc]? = some (.jz r tgt))
    (hr : st.regs r ≠ 0) :
    stepAlgMachine M' A st = { st with pc := st.pc + 1 } := by
  simp [stepAlgMachine, hh, hc, hr]

private theorem step_jeq_true (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (a b : Fin 8) (tgt : Nat) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.jeq a b tgt)) (hab : st.regs a = st.regs b) :
    stepAlgMachine M' A st = { st with pc := tgt } := by
  simp [stepAlgMachine, hh, hc, hab]

private theorem step_jeq_false (M' : AlgOracleMachine) (A : AlgOracle) (st : AlgMachState)
    (a b : Fin 8) (tgt : Nat) (hh : st.halted = none)
    (hc : M'.code[st.pc]? = some (.jeq a b tgt)) (hab : st.regs a ≠ st.regs b) :
    stepAlgMachine M' A st = { st with pc := st.pc + 1 } := by
  simp [stepAlgMachine, hh, hc, hab]

private theorem runAlgMachineSteps_succ_right (M : AlgOracleMachine) (A : AlgOracle)
    (k : Nat) (st : AlgMachState) :
    runAlgMachineSteps M A (k + 1) st = stepAlgMachine M A (runAlgMachineSteps M A k st) :=
  runAlgMachineSteps_add M A k 1 st

private theorem filterBoolQueryMachine_preamble_ok (M : AlgOracleMachine) (c_t k_t : Nat)
    (A : AlgOracle) (x w : List Bool) :
    ClockedBoolSimMatch (c_t * (x.length + 2) ^ k_t)
      (initAlgState x w)
      (runAlgMachineSteps (filterBoolQueryMachine M c_t k_t) A (12 + 4 * k_t)
        (initAlgState x w)) := by
  set M' := filterBoolQueryMachine M c_t k_t
  have hp : ∀ idx (hidx : idx < boolPreambleLen),
      M'.code[idx]? = (let p := boolClockPreamble c_t k_t; p[idx]?) :=
    fun idx hidx => filterBoolQueryMachine_preamble_getElem? M c_t k_t idx hidx
  have h0 : M'.code[0]? = some (.inputLen 0) := by rw [hp 0 (by decide)]; rfl
  have h1 : M'.code[1]? = some (.loadConst 1 2) := by rw [hp 1 (by decide)]; rfl
  have h2 : M'.code[2]? = some (.add 0 0 1) := by rw [hp 2 (by decide)]; rfl
  have h3 : M'.code[3]? = some (.loadConst 1 1) := by rw [hp 3 (by decide)]; rfl
  have h4 : M'.code[4]? = some (.loadConst 2 k_t) := by rw [hp 4 (by decide)]; rfl
  have h5 : M'.code[5]? = some (.loadConst 3 1) := by rw [hp 5 (by decide)]; rfl
  have h6 : M'.code[6]? = some (.jz 2 10) := by rw [hp 6 (by decide)]; rfl
  have h7 : M'.code[7]? = some (.mul 1 1 0) := by rw [hp 7 (by decide)]; rfl
  have h8 : M'.code[8]? = some (.sub 2 2 3) := by rw [hp 8 (by decide)]; rfl
  have h9 : M'.code[9]? = some (.jmp 6) := by rw [hp 9 (by decide)]; rfl
  have h10 : M'.code[10]? = some (.loadConst 0 c_t) := by rw [hp 10 (by decide)]; rfl
  have h11 : M'.code[11]? = some (.mul 0 0 1) := by rw [hp 11 (by decide)]; rfl
  have h12 : M'.code[12]? = some (.loadConst 1 1) := by rw [hp 12 (by decide)]; rfl
  have h13 : M'.code[13]? = some (.storeWork 1 0) := by rw [hp 13 (by decide)]; rfl
  have h14 : M'.code[14]? = some (.jmp (slotBase 0)) := by rw [hp 14 (by decide)]; rfl
  let st0 := initAlgState x w
  have hs0 : stepAlgMachine M' A st0 =
      { st0 with pc := 1, regs := setReg st0.regs 0 x.length } :=
    step_inputLen M' A st0 0 rfl h0
  let st1 := stepAlgMachine M' A st0
  have hs1 : stepAlgMachine M' A st1 =
      { st0 with pc := 2, regs := setReg (setReg st0.regs 0 x.length) 1 2 } := by
    dsimp only [st1]; rw [hs0]; exact step_loadConst M' A _ 1 2 rfl h1
  let st2 := stepAlgMachine M' A st1
  let rg2 := setReg (setReg st0.regs 0 x.length) 1 2
  have hs2 : stepAlgMachine M' A st2 =
      { st0 with pc := 3, regs := setReg rg2 0 (x.length + 2) } := by
    dsimp only [st2]; rw [hs1, step_add M' A _ 0 0 1 rfl h2]
    simp [rg2, setReg_ne _ (by decide : (0 : Fin 8) ≠ 1)]
  let st3 := stepAlgMachine M' A st2
  have hs3 : stepAlgMachine M' A st3 =
      { st0 with pc := 4, regs := setReg (setReg rg2 0 (x.length + 2)) 1 1 } := by
    dsimp only [st3]; rw [hs2]; exact step_loadConst M' A _ 1 1 rfl h3
  let st4 := stepAlgMachine M' A st3
  have hs4 : stepAlgMachine M' A st4 =
      { st0 with
          pc := 5
          regs := setReg (setReg (setReg rg2 0 (x.length + 2)) 1 1) 2 k_t } := by
    dsimp only [st4]; rw [hs3]; exact step_loadConst M' A _ 2 k_t rfl h4
  let st5 := stepAlgMachine M' A st4
  let rg5 := setReg (setReg (setReg (setReg rg2 0 (x.length + 2)) 1 1) 2 k_t) 3 1
  have hs5 : stepAlgMachine M' A st5 = { st0 with pc := 6, regs := rg5 } := by
    dsimp only [st5]; rw [hs4]; exact step_loadConst M' A _ 3 1 rfl h5
  have hrun6 : runAlgMachineSteps M' A 6 st0 = { st0 with pc := 6, regs := rg5 } := by
    change stepAlgMachine M' A st5 = _; exact hs5
  have hloop : ∀ (j acc : Nat) (rg : Fin 8 → Nat),
      rg 0 = x.length + 2 → rg 1 = acc → rg 2 = j → rg 3 = 1 →
      let stL := runAlgMachineSteps M' A (4 * j) { st0 with pc := 6, regs := rg }
      stL.pc = 6 ∧ stL.regs 0 = x.length + 2 ∧
      stL.regs 1 = acc * (x.length + 2) ^ j ∧ stL.regs 2 = 0 ∧ stL.regs 3 = 1 ∧
      stL.input = st0.input ∧ stL.witness = st0.witness ∧ stL.qbuf = st0.qbuf ∧
      stL.work = st0.work ∧ stL.halted = none := by
    intro j
    induction j with
    | zero =>
        intro acc rg h0r h1r h2r h3r
        simp only [runAlgMachineSteps, Nat.pow_zero, Nat.mul_one]
        exact ⟨trivial, h0r, h1r, h2r, h3r, trivial, trivial, trivial, trivial, rfl⟩
    | succ j ih =>
        intro acc rg h0r h1r h2r h3r
        let s0 : AlgMachState := { st0 with pc := 6, regs := rg }
        have ha0 : stepAlgMachine M' A s0 = { st0 with pc := 7, regs := rg } :=
          step_jz_false M' A s0 2 10 rfl h6 (by dsimp only [s0]; rw [h2r]; omega)
        let s1 := stepAlgMachine M' A s0
        have ha1 : stepAlgMachine M' A s1 =
            { st0 with pc := 8, regs := setReg rg 1 (acc * (x.length + 2)) } := by
          dsimp only [s1]; rw [ha0]; rw [step_mul M' A _ 1 1 0 rfl h7]; dsimp only; rw [h1r, h0r]
        let s2 := stepAlgMachine M' A s1
        let rg' := setReg (setReg rg 1 (acc * (x.length + 2))) 2 j
        have ha2 : stepAlgMachine M' A s2 = { st0 with pc := 9, regs := rg' } := by
          dsimp only [s2]; rw [ha1]; rw [step_sub M' A _ 2 2 3 rfl h8]; dsimp only
          rw [setReg_ne _ (by decide : (2 : Fin 8) ≠ 1),
            setReg_ne _ (by decide : (3 : Fin 8) ≠ 1), h2r, h3r]
          simp [rg']
        let s3 := stepAlgMachine M' A s2
        have ha3 : stepAlgMachine M' A s3 = { st0 with pc := 6, regs := rg' } := by
          dsimp only [s3]; rw [ha2]; exact step_jmp M' A _ 6 rfl h9
        have hstep4 : runAlgMachineSteps M' A 4 s0 = { st0 with pc := 6, regs := rg' } := by
          change stepAlgMachine M' A s3 = _; exact ha3
        rw [show 4 * (j + 1) = 4 + 4 * j by omega, runAlgMachineSteps_add, hstep4]
        have hrec := ih (acc * (x.length + 2)) rg'
          (by simp [rg', setReg_ne _ (by decide : (0 : Fin 8) ≠ 2),
            setReg_ne _ (by decide : (0 : Fin 8) ≠ 1), h0r])
          (by simp [rg', setReg_ne _ (by decide : (1 : Fin 8) ≠ 2)])
          (by simp [rg'])
          (by simp [rg', setReg_ne _ (by decide : (3 : Fin 8) ≠ 2),
            setReg_ne _ (by decide : (3 : Fin 8) ≠ 1), h3r])
        rcases hrec with ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
        refine ⟨p1, p2, ?_, p4, p5, p6, p7, p8, p9, p10⟩
        rw [p3, Nat.pow_succ]; ring
  have hrg5_0 : rg5 0 = x.length + 2 := by
    simp [rg5, rg2, setReg_ne _ (by decide : (0 : Fin 8) ≠ 3),
      setReg_ne _ (by decide : (0 : Fin 8) ≠ 2), setReg_ne _ (by decide : (0 : Fin 8) ≠ 1)]
  have hrg5_1 : rg5 1 = 1 := by
    simp [rg5, rg2, setReg_ne _ (by decide : (1 : Fin 8) ≠ 3),
      setReg_ne _ (by decide : (1 : Fin 8) ≠ 2)]
  have hrg5_2 : rg5 2 = k_t := by simp [rg5, setReg_ne _ (by decide : (2 : Fin 8) ≠ 3)]
  have hrg5_3 : rg5 3 = 1 := by simp [rg5]
  have hl := hloop k_t 1 rg5 hrg5_0 hrg5_1 hrg5_2 hrg5_3
  rcases hl with ⟨lp1, _, lp3, lp4, _, lp6, lp7, lp8, lp9, lp10⟩
  rw [Nat.one_mul] at lp3
  set stL := runAlgMachineSteps M' A (4 * k_t) { st0 with pc := 6, regs := rg5 }
  have hm1 : stepAlgMachine M' A stL = { stL with pc := 10 } :=
    step_jz_true M' A stL 2 10 lp10 (by rw [lp1]; exact h6) lp4
  let st10 := stepAlgMachine M' A stL
  have hm2 : stepAlgMachine M' A st10 =
      { stL with pc := 11, regs := setReg stL.regs 0 c_t } := by
    dsimp only [st10]; rw [hm1]; exact step_loadConst M' A _ 0 c_t lp10 h10
  let st11 := stepAlgMachine M' A st10
  have hm3 : stepAlgMachine M' A st11 =
      { stL with pc := 12, regs := setReg stL.regs 0 (c_t * (x.length + 2) ^ k_t) } := by
    dsimp only [st11]; rw [hm2]; rw [step_mul M' A _ 0 0 1 (by simp [lp10]) h11]
    simp [setReg_ne _ (by decide : (1 : Fin 8) ≠ 0), lp3, setReg_setReg]
  let st12 := stepAlgMachine M' A st11
  let rg12 := setReg (setReg stL.regs 0 (c_t * (x.length + 2) ^ k_t)) 1 1
  have hm4 : stepAlgMachine M' A st12 = { stL with pc := 13, regs := rg12 } := by
    dsimp only [st12]; rw [hm3]; exact step_loadConst M' A _ 1 1 lp10 h12
  let st13 := stepAlgMachine M' A st12
  let wk13 := setWork stL.work 1 (c_t * (x.length + 2) ^ k_t)
  have hm5 : stepAlgMachine M' A st13 =
      { stL with pc := 14, regs := rg12, work := wk13 } := by
    dsimp only [st13]; rw [hm4]; rw [step_storeWork M' A _ 1 0 (by simp [lp10]) h13]
    simp [rg12, wk13, setReg_ne _ (by decide : (0 : Fin 8) ≠ 1)]
  let st14 := stepAlgMachine M' A st13
  have hm6 : stepAlgMachine M' A st14 =
      { stL with pc := slotBase 0, regs := rg12, work := wk13 } := by
    dsimp only [st14]; rw [hm5]; exact step_jmp M' A _ (slotBase 0) lp10 h14
  have hfin : runAlgMachineSteps M' A (12 + 4 * k_t) st0 = stepAlgMachine M' A st14 := by
    rw [show 12 + 4 * k_t = 6 + (4 * k_t + 6) by omega, runAlgMachineSteps_add, hrun6]
    rw [runAlgMachineSteps_add]; rfl
  rw [hfin, hm6]
  exact
    { pc_eq := fun _ => rfl
      regs_eq := fun r => by simp [wk13, setWork_ne (by omega : 1 ≠ 2 + r.1), lp9, st0, initAlgState]
      input_eq := lp6, witness_eq := lp7, qbuf_eq := lp8, halted_eq := lp10
      work_qlen := by simp [wk13, setWork_ne (by omega : 1 ≠ 0), lp9, st0, initAlgState]
      work_rem := by simp [wk13, setWork_eq]
      work_qbuf := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
      work_tape := fun a => by simp [wk13, setWork_ne (by omega : 1 ≠ 2 * a + 10), lp9, st0, initAlgState] }

private theorem filterBoolQueryMachine_zero_budget_halts (M : AlgOracleMachine)
    (c_t k_t : Nat) (A : AlgOracle) (st st' : AlgMachState)
    (hm : ClockedBoolSimMatch 0 st st') (hh : st.halted = none)
    (hcode : st.pc < M.code.length) :
    (runAlgMachineSteps (filterBoolQueryMachine M c_t k_t) A 5 st').halted = some false := by
  set M' := filterBoolQueryMachine M c_t k_t
  obtain ⟨instr, hinstr⟩ : ∃ instr, M.code[st.pc]? = some instr :=
    ⟨M.code[st.pc]'hcode, List.getElem?_eq_getElem hcode⟩
  have hslot : ∀ k (hk : k < 10),
      M'.code[slotBase st.pc + k]? = (let s := compileClockedSlot st.pc []; s[k]?) := fun k hk => by
    rw [filterBoolQueryMachine_slot_getElem? M c_t k_t hinstr (by simp [boolSimStride]; omega)]
    rw [compileClockedSlot_hdr_getElem? _ _ _ hk]
    cases instr <;> exact (compileClockedSlot_hdr_getElem? st.pc k _ hk).symm ▸ rfl
  have hc0 : M'.code[slotBase st.pc]? = some (.loadConst 0 1) := by
    have := hslot 0 (by decide); rw [Nat.add_zero] at this
    rw [this, compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
  have hc1 : M'.code[slotBase st.pc + 1]? = some (.loadWork 1 0) := by
    rw [hslot 1 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
  have hc2 : M'.code[slotBase st.pc + 2]? = some (.jz 1 (slotBase st.pc + 8)) := by
    rw [hslot 2 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
  have hc8 : M'.code[slotBase st.pc + 8]? = some (.loadConst 0 0) := by
    rw [hslot 8 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
  have hc9 : M'.code[slotBase st.pc + 9]? = some (.halt 0) := by
    rw [hslot 9 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
  have hh' : st'.halted = none := by rw [hm.halted_eq, hh]
  have hs0 : stepAlgMachine M' A st' =
      { st' with pc := slotBase st.pc + 1, regs := setReg st'.regs 0 1 } := by
    rw [step_loadConst M' A _ 0 1 hh' (by rw [hm.pc_eq hh]; exact hc0), hm.pc_eq hh]
  let s1 := stepAlgMachine M' A st'
  have hs1 : stepAlgMachine M' A s1 =
      { st' with
          pc := slotBase st.pc + 2
          regs := setReg (setReg st'.regs 0 1) 1 0 } := by
    dsimp only [s1]; rw [hs0]; rw [step_loadWork M' A _ 1 0 (by simp [hh']) hc1]; simp [hm.work_rem]
  let s2 := stepAlgMachine M' A s1
  have hs2 : stepAlgMachine M' A s2 =
      { st' with pc := slotBase st.pc + 8, regs := setReg (setReg st'.regs 0 1) 1 0 } := by
    dsimp only [s2]; rw [hs1]
    exact step_jz_true M' A _ 1 (slotBase st.pc + 8) hh' hc2 (by dsimp only; rw [setReg_same])
  let s3 := stepAlgMachine M' A s2
  have hs3 : stepAlgMachine M' A s3 =
      { st' with
          pc := slotBase st.pc + 9
          regs := setReg (setReg (setReg st'.regs 0 1) 1 0) 0 0 } := by
    dsimp only [s3]; rw [hs2]; exact step_loadConst M' A _ 0 0 hh' hc8
  let s4 := stepAlgMachine M' A s3
  have hs4 : stepAlgMachine M' A s4 =
      { st' with
          pc := slotBase st.pc + 9
          regs := setReg (setReg (setReg st'.regs 0 1) 1 0) 0 0
          halted := some false } := by
    dsimp only [s4]; rw [hs3]; rw [step_halt M' A _ 0 (by simp [hh']) hc9]; simp
  change (stepAlgMachine M' A s4).halted = some false
  rw [hs4]

private theorem filterBoolQueryMachine_queryLoop
    (M : AlgOracleMachine) (c_t k_t pc m p : Nat) (dst : Fin 8)
    (qbuf : List Nat) (st_orig : AlgMachState) (A : AlgOracle)
    (hcode : M.code[pc]? = some (.queryOracle dst)) :
    let M' := filterBoolQueryMachine M c_t k_t
    let bodyOff := slotBase pc + 10
    ∀ (k i isBool : Nat) (st : AlgMachState),
      i + k = m →
      st.pc = bodyOff + 8 →
      st.regs 0 = 11 →
      st.regs 1 = m →
      st.regs 2 = p →
      st.regs 3 = i →
      st.regs 4 = isBool →
      st.regs 5 = 1 →
      st.regs 6 = 2 →
      st.input = st_orig.input →
      st.witness = st_orig.witness →
      st.qbuf = qbuf →
      st.work = st_orig.work →
      st.halted = none →
      (∀ j, j < m → st_orig.work (2 * j + 11) = qbuf.getD j 0) →
      ∃ δ ≤ 10 * k, ∃ isBool' : Nat,
        let stf := runAlgMachineSteps M' A δ st
        stf.pc = bodyOff + 8 ∧
        stf.regs 0 = 11 ∧ stf.regs 1 = m ∧ stf.regs 2 = p ∧ stf.regs 3 = m ∧
        stf.regs 4 = isBool' ∧ stf.regs 5 = 1 ∧ stf.regs 6 = 2 ∧
        stf.input = st_orig.input ∧ stf.witness = st_orig.witness ∧
        stf.qbuf = qbuf ∧ stf.work = st_orig.work ∧ stf.halted = none ∧
        (isBool' ≠ 0 ↔
          isBool ≠ 0 ∧ ∀ j, i ≤ j → j < m → qbuf.getD j 0 % p = 0 ∨ qbuf.getD j 0 % p = 1) := by
  intro M' bodyOff k
  let qbody : List AlgInstr :=
    [ .loadConst 0 0, .loadWork 1 0, .loadPrime 2 1
    , .loadConst 3 0, .loadConst 4 1, .loadConst 5 1, .loadConst 6 2, .loadConst 0 11
    , .jeq 3 1 (bodyOff + 18)
    , .mul 7 6 3, .add 7 7 0, .loadWork 7 7, .mod 7 7 2
    , .jz 7 (bodyOff + 16), .jeq 7 5 (bodyOff + 16), .loadConst 4 0
    , .add 3 3 5, .jmp (bodyOff + 8)
    , .queryOracle 7, .jz 4 (bodyOff + 21), .jmp (bodyOff + 22), .loadConst 7 0
    , .loadConst 0 (2 + dst.1), .storeWork 0 7, .jmp (slotBase (pc + 1)) ]
  have hbody : ∀ off (hoff : off < 25),
      M'.code[bodyOff + off]? = some (qbody[off]'hoff) := by
    intro off hoff
    dsimp only [bodyOff]
    rw [Nat.add_assoc, filterBoolQueryMachine_slot_getElem? M c_t k_t hcode
      (by simp [boolSimStride]; omega)]
    exact compileClockedSlot_body_getElem? pc off qbody hoff
  have hc8 : M'.code[bodyOff + 8]? = some (.jeq 3 1 (bodyOff + 18)) := hbody 8 (by decide)
  have hc9 : M'.code[bodyOff + 9]? = some (.mul 7 6 3) := hbody 9 (by decide)
  have hc10 : M'.code[bodyOff + 10]? = some (.add 7 7 0) := hbody 10 (by decide)
  have hc11 : M'.code[bodyOff + 11]? = some (.loadWork 7 7) := hbody 11 (by decide)
  have hc12 : M'.code[bodyOff + 12]? = some (.mod 7 7 2) := hbody 12 (by decide)
  have hc13 : M'.code[bodyOff + 13]? = some (.jz 7 (bodyOff + 16)) := hbody 13 (by decide)
  have hc14 : M'.code[bodyOff + 14]? = some (.jeq 7 5 (bodyOff + 16)) := hbody 14 (by decide)
  have hc15 : M'.code[bodyOff + 15]? = some (.loadConst 4 0) := hbody 15 (by decide)
  have hc16 : M'.code[bodyOff + 16]? = some (.add 3 3 5) := hbody 16 (by decide)
  have hc17 : M'.code[bodyOff + 17]? = some (.jmp (bodyOff + 8)) := hbody 17 (by decide)
  induction k with
  | zero =>
      intro i isBool st hik hpc h0 h1 h2 h3 h4 h5 h6 hin hwit hq hwk hh _
      have him : i = m := by omega
      subst him
      refine ⟨0, by omega, isBool, ?_⟩
      simp only [runAlgMachineSteps]
      exact ⟨hpc, h0, h1, h2, h3, h4, h5, h6, hin, hwit, hq, hwk, hh,
        ⟨fun hn => ⟨hn, fun j hge hlt => by omega⟩, fun h => h.1⟩⟩
  | succ k ih =>
      intro i isBool st hik hpc h0 h1 h2 h3 h4 h5 h6 hin hwit hq hwk hh hwork
      have him : i < m := by omega
      have hne : st.regs 3 ≠ st.regs 1 := by rw [h3, h1]; omega
      have hs8 : stepAlgMachine M' A st = { st with pc := bodyOff + 9 } := by
        rw [step_jeq_false M' A st 3 1 (bodyOff + 18) hh (by rw [hpc]; exact hc8) hne, hpc]
      let s9 := stepAlgMachine M' A st
      have hs9 : stepAlgMachine M' A s9 =
          { st with pc := bodyOff + 10, regs := setReg st.regs 7 (2 * i) } := by
        dsimp only [s9]; rw [hs8]; rw [step_mul M' A _ 7 6 3 (by simp [hh]) hc9]; dsimp only; rw [h6, h3]
      let s10 := stepAlgMachine M' A s9
      have hs10 : stepAlgMachine M' A s10 =
          { st with pc := bodyOff + 11, regs := setReg st.regs 7 (2 * i + 11) } := by
        dsimp only [s10]; rw [hs9]; rw [step_add M' A _ 7 7 0 (by simp [hh]) hc10]
        simp only [setReg_same, setReg_ne _ (by decide : (0 : Fin 8) ≠ 7), h0, setReg_setReg]
      let s11 := stepAlgMachine M' A s10
      have hs11 : stepAlgMachine M' A s11 =
          { st with pc := bodyOff + 12, regs := setReg st.regs 7 (qbuf.getD i 0) } := by
        dsimp only [s11]; rw [hs10]; rw [step_loadWork M' A _ 7 7 (by simp [hh]) hc11]
        simp only [setReg_same, hwk, hwork i him, setReg_setReg]
      let s12 := stepAlgMachine M' A s11
      have hs12 : stepAlgMachine M' A s12 =
          { st with pc := bodyOff + 13, regs := setReg st.regs 7 (qbuf.getD i 0 % p) } := by
        dsimp only [s12]; rw [hs11]; rw [step_mod M' A _ 7 7 2 (by simp [hh]) hc12]
        simp only [setReg_same, setReg_ne _ (by decide : (2 : Fin 8) ≠ 7), h2, setReg_setReg]
      let s13 := stepAlgMachine M' A s12
      by_cases hm0 : qbuf.getD i 0 % p = 0
      · have hs13 : stepAlgMachine M' A s13 =
            { st with pc := bodyOff + 16, regs := setReg st.regs 7 (qbuf.getD i 0 % p) } := by
          dsimp only [s13]; rw [hs12]
          exact step_jz_true M' A _ 7 (bodyOff + 16) hh hc13 (by dsimp only; rw [setReg_same, hm0])
        let s16 := stepAlgMachine M' A s13
        let rg16 := setReg (setReg st.regs 7 (qbuf.getD i 0 % p)) 3 (i + 1)
        have hs16 : stepAlgMachine M' A s16 = { st with pc := bodyOff + 17, regs := rg16 } := by
          dsimp only [s16]; rw [hs13]; rw [step_add M' A _ 3 3 5 (by simp [hh]) hc16]
          simp [rg16, setReg_ne _ (by decide : (3 : Fin 8) ≠ 7),
            setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), h3, h5]
        let s17 := stepAlgMachine M' A s16
        have hs17 : stepAlgMachine M' A s17 = { st with pc := bodyOff + 8, regs := rg16 } := by
          dsimp only [s17]; rw [hs16]; exact step_jmp M' A _ (bodyOff + 8) hh hc17
        have hstep8 : runAlgMachineSteps M' A 8 st = stepAlgMachine M' A s17 := rfl
        have hrec := ih (i + 1) isBool (stepAlgMachine M' A s17) (by omega)
          (by rw [hs17])
          (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (0 : Fin 8) ≠ 3),
            setReg_ne _ (by decide : (0 : Fin 8) ≠ 7), h0])
          (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (1 : Fin 8) ≠ 3),
            setReg_ne _ (by decide : (1 : Fin 8) ≠ 7), h1])
          (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (2 : Fin 8) ≠ 3),
            setReg_ne _ (by decide : (2 : Fin 8) ≠ 7), h2])
          (by rw [hs17]; simp [rg16])
          (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (4 : Fin 8) ≠ 3),
            setReg_ne _ (by decide : (4 : Fin 8) ≠ 7), h4])
          (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (5 : Fin 8) ≠ 3),
            setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), h5])
          (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (6 : Fin 8) ≠ 3),
            setReg_ne _ (by decide : (6 : Fin 8) ≠ 7), h6])
          (by rw [hs17]; exact hin) (by rw [hs17]; exact hwit)
          (by rw [hs17]; exact hq) (by rw [hs17]; exact hwk) (by rw [hs17]; exact hh) hwork
        rcases hrec with ⟨δ', hδ', isBool', p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
        refine ⟨8 + δ', by omega, isBool', ?_⟩
        rw [runAlgMachineSteps_add, hstep8]
        refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, ?_⟩
        rw [p14]
        constructor
        · rintro ⟨ha, hb⟩
          refine ⟨ha, fun j hj1 hj2 => ?_⟩
          by_cases hji : j = i
          · subst hji; exact Or.inl hm0
          · exact hb j (by omega) hj2
        · rintro ⟨ha, hb⟩; exact ⟨ha, fun j hj1 hj2 => hb j (by omega) hj2⟩
      · have hs13 : stepAlgMachine M' A s13 =
            { st with pc := bodyOff + 14, regs := setReg st.regs 7 (qbuf.getD i 0 % p) } := by
          dsimp only [s13]; rw [hs12]
          exact step_jz_false M' A _ 7 (bodyOff + 16) hh hc13 (by dsimp only; rw [setReg_same]; exact hm0)
        let s14 := stepAlgMachine M' A s13
        by_cases hm1 : qbuf.getD i 0 % p = 1
        · have hs14 : stepAlgMachine M' A s14 =
              { st with pc := bodyOff + 16, regs := setReg st.regs 7 (qbuf.getD i 0 % p) } := by
            dsimp only [s14]; rw [hs13]
            exact step_jeq_true M' A _ 7 5 (bodyOff + 16) hh hc14
              (by dsimp only; rw [setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), setReg_same, h5]; exact hm1)
          let s16 := stepAlgMachine M' A s14
          let rg16 := setReg (setReg st.regs 7 (qbuf.getD i 0 % p)) 3 (i + 1)
          have hs16 : stepAlgMachine M' A s16 = { st with pc := bodyOff + 17, regs := rg16 } := by
            dsimp only [s16]; rw [hs14]; rw [step_add M' A _ 3 3 5 (by simp [hh]) hc16]
            simp [rg16, setReg_ne _ (by decide : (3 : Fin 8) ≠ 7),
              setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), h3, h5]
          let s17 := stepAlgMachine M' A s16
          have hs17 : stepAlgMachine M' A s17 = { st with pc := bodyOff + 8, regs := rg16 } := by
            dsimp only [s17]; rw [hs16]; exact step_jmp M' A _ (bodyOff + 8) hh hc17
          have hstep9 : runAlgMachineSteps M' A 9 st = stepAlgMachine M' A s17 := rfl
          have hrec := ih (i + 1) isBool (stepAlgMachine M' A s17) (by omega)
            (by rw [hs17])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (0 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (0 : Fin 8) ≠ 7), h0])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (1 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (1 : Fin 8) ≠ 7), h1])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (2 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (2 : Fin 8) ≠ 7), h2])
            (by rw [hs17]; simp [rg16])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (4 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (4 : Fin 8) ≠ 7), h4])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (5 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), h5])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (6 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (6 : Fin 8) ≠ 7), h6])
            (by rw [hs17]; exact hin) (by rw [hs17]; exact hwit)
            (by rw [hs17]; exact hq) (by rw [hs17]; exact hwk) (by rw [hs17]; exact hh) hwork
          rcases hrec with ⟨δ', hδ', isBool', p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
          refine ⟨9 + δ', by omega, isBool', ?_⟩
          rw [runAlgMachineSteps_add, hstep9]
          refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, ?_⟩
          rw [p14]
          constructor
          · rintro ⟨ha, hb⟩
            refine ⟨ha, fun j hj1 hj2 => ?_⟩
            by_cases hji : j = i
            · subst hji; exact Or.inr hm1
            · exact hb j (by omega) hj2
          · rintro ⟨ha, hb⟩; exact ⟨ha, fun j hj1 hj2 => hb j (by omega) hj2⟩
        · have hs14 : stepAlgMachine M' A s14 =
              { st with pc := bodyOff + 15, regs := setReg st.regs 7 (qbuf.getD i 0 % p) } := by
            dsimp only [s14]; rw [hs13]
            exact step_jeq_false M' A _ 7 5 (bodyOff + 16) hh hc14
              (by dsimp only; rw [setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), setReg_same, h5]; exact hm1)
          let s15 := stepAlgMachine M' A s14
          have hs15 : stepAlgMachine M' A s15 =
              { st with
                  pc := bodyOff + 16
                  regs := setReg (setReg st.regs 7 (qbuf.getD i 0 % p)) 4 0 } := by
            dsimp only [s15]; rw [hs14]; exact step_loadConst M' A _ 4 0 hh hc15
          let s16 := stepAlgMachine M' A s15
          let rg16 := setReg (setReg (setReg st.regs 7 (qbuf.getD i 0 % p)) 4 0) 3 (i + 1)
          have hs16 : stepAlgMachine M' A s16 = { st with pc := bodyOff + 17, regs := rg16 } := by
            dsimp only [s16]; rw [hs15]; rw [step_add M' A _ 3 3 5 (by simp [hh]) hc16]
            simp [rg16, setReg_ne _ (by decide : (3 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (3 : Fin 8) ≠ 7),
              setReg_ne _ (by decide : (5 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), h3, h5]
          let s17 := stepAlgMachine M' A s16
          have hs17 : stepAlgMachine M' A s17 = { st with pc := bodyOff + 8, regs := rg16 } := by
            dsimp only [s17]; rw [hs16]; exact step_jmp M' A _ (bodyOff + 8) hh hc17
          have hstep10 : runAlgMachineSteps M' A 10 st = stepAlgMachine M' A s17 := rfl
          have hrec := ih (i + 1) 0 (stepAlgMachine M' A s17) (by omega)
            (by rw [hs17])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (0 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (0 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (0 : Fin 8) ≠ 7), h0])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (1 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (1 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (1 : Fin 8) ≠ 7), h1])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (2 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (2 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (2 : Fin 8) ≠ 7), h2])
            (by rw [hs17]; simp [rg16])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (4 : Fin 8) ≠ 3)])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (5 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (5 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (5 : Fin 8) ≠ 7), h5])
            (by rw [hs17]; simp [rg16, setReg_ne _ (by decide : (6 : Fin 8) ≠ 3),
              setReg_ne _ (by decide : (6 : Fin 8) ≠ 4),
              setReg_ne _ (by decide : (6 : Fin 8) ≠ 7), h6])
            (by rw [hs17]; exact hin) (by rw [hs17]; exact hwit)
            (by rw [hs17]; exact hq) (by rw [hs17]; exact hwk) (by rw [hs17]; exact hh) hwork
          rcases hrec with ⟨δ', hδ', isBool', p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14⟩
          refine ⟨10 + δ', by omega, isBool', ?_⟩
          rw [runAlgMachineSteps_add, hstep10]
          refine ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, ?_⟩
          rw [p14]
          constructor
          · rintro ⟨h0', _⟩; exact absurd rfl h0'
          · rintro ⟨_, hb⟩
            have hmem := hb i (Nat.le_refl i) him
            simp only [hm0, hm1, or_self] at hmem

private theorem filterBoolQueryMachine_queryOracle_init
    (M : AlgOracleMachine) (c_t k_t pc : Nat) (dst : Fin 8)
    (stH : AlgMachState) (A : AlgOracle) (qlen : Nat)
    (hcode : M.code[pc]? = some (.queryOracle dst))
    (hpc : stH.pc = slotBase pc + 10)
    (hnone : stH.halted = none) (hw0 : stH.work 0 = qlen) :
    let M' := filterBoolQueryMachine M c_t k_t
    let s8 := runAlgMachineSteps M' A 8 stH
    s8.pc = slotBase pc + 10 + 8 ∧
    s8.regs 0 = 11 ∧ s8.regs 1 = qlen ∧ s8.regs 2 = algPrime qlen ∧
    s8.regs 3 = 0 ∧ s8.regs 4 = 1 ∧ s8.regs 5 = 1 ∧ s8.regs 6 = 2 ∧
    s8.input = stH.input ∧ s8.witness = stH.witness ∧ s8.qbuf = stH.qbuf ∧
    s8.work = stH.work ∧ s8.halted = none := by
  intro M' s8
  let bodyOff := slotBase pc + 10
  let qbody : List AlgInstr :=
    [ .loadConst 0 0, .loadWork 1 0, .loadPrime 2 1
    , .loadConst 3 0, .loadConst 4 1, .loadConst 5 1, .loadConst 6 2, .loadConst 0 11
    , .jeq 3 1 (bodyOff + 18)
    , .mul 7 6 3, .add 7 7 0, .loadWork 7 7, .mod 7 7 2
    , .jz 7 (bodyOff + 16), .jeq 7 5 (bodyOff + 16), .loadConst 4 0
    , .add 3 3 5, .jmp (bodyOff + 8)
    , .queryOracle 7, .jz 4 (bodyOff + 21), .jmp (bodyOff + 22), .loadConst 7 0
    , .loadConst 0 (2 + dst.1), .storeWork 0 7, .jmp (slotBase (pc + 1)) ]
  have hb : ∀ off (hoff : off < 25),
      M'.code[slotBase pc + 10 + off]? = some (qbody[off]'hoff) := by
    intro off hoff
    rw [Nat.add_assoc, filterBoolQueryMachine_slot_getElem? M c_t k_t hcode
      (by simp [boolSimStride]; omega)]
    exact compileClockedSlot_body_getElem? pc off qbody hoff
  have hb0 : M'.code[slotBase pc + 10]? = some (.loadConst 0 0) := by
    have h0 := hb 0 (by simp)
    rw [Nat.add_zero] at h0
    dsimp only [qbody] at h0
    exact h0
  have hb1 : M'.code[slotBase pc + 10 + 1]? = some (.loadWork 1 0) := hb 1 (by simp)
  have hb2 : M'.code[slotBase pc + 10 + 2]? = some (.loadPrime 2 1) := hb 2 (by simp)
  have hb3 : M'.code[slotBase pc + 10 + 3]? = some (.loadConst 3 0) := hb 3 (by simp)
  have hb4 : M'.code[slotBase pc + 10 + 4]? = some (.loadConst 4 1) := hb 4 (by simp)
  have hb5 : M'.code[slotBase pc + 10 + 5]? = some (.loadConst 5 1) := hb 5 (by simp)
  have hb6 : M'.code[slotBase pc + 10 + 6]? = some (.loadConst 6 2) := hb 6 (by simp)
  have hb7 : M'.code[slotBase pc + 10 + 7]? = some (.loadConst 0 11) := hb 7 (by simp)
  let rg0 := setReg stH.regs 0 0
  have q0 : stepAlgMachine M' A stH =
      { stH with pc := slotBase pc + 10 + 1, regs := rg0 } := by
    rw [step_loadConst M' A stH 0 0 hnone (by rw [hpc]; exact hb0), hpc]
  let rg1 := setReg rg0 1 qlen
  have q1 : runAlgMachineSteps M' A 2 stH =
      { stH with pc := slotBase pc + 10 + 2, regs := rg1 } := by
    rw [runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
    rw [q0]; rw [step_loadWork M' A _ 1 0 (by simp [hnone]) hb1]; dsimp only [rg0, rg1]
    rw [setReg_same, hw0]
  let rg2 := setReg rg1 2 (algPrime qlen)
  have q2 : runAlgMachineSteps M' A 3 stH =
      { stH with pc := slotBase pc + 10 + 3, regs := rg2 } := by
    rw [runAlgMachineSteps_succ_right]
    rw [q1]; rw [step_loadPrime M' A _ 2 1 (by simp [hnone]) hb2]; dsimp only [rg1, rg2]
    rw [setReg_same]
  let rg3 := setReg rg2 3 0
  have q3 : runAlgMachineSteps M' A 4 stH =
      { stH with pc := slotBase pc + 10 + 4, regs := rg3 } := by
    rw [runAlgMachineSteps_succ_right]
    rw [q2]; exact step_loadConst M' A _ 3 0 (by simp [hnone]) hb3
  let rg4 := setReg rg3 4 1
  have q4 : runAlgMachineSteps M' A 5 stH =
      { stH with pc := slotBase pc + 10 + 5, regs := rg4 } := by
    rw [runAlgMachineSteps_succ_right]
    rw [q3]; exact step_loadConst M' A _ 4 1 (by simp [hnone]) hb4
  let rg5 := setReg rg4 5 1
  have q5 : runAlgMachineSteps M' A 6 stH =
      { stH with pc := slotBase pc + 10 + 6, regs := rg5 } := by
    rw [runAlgMachineSteps_succ_right]
    rw [q4]; exact step_loadConst M' A _ 5 1 (by simp [hnone]) hb5
  let rg6 := setReg rg5 6 2
  have q6 : runAlgMachineSteps M' A 7 stH =
      { stH with pc := slotBase pc + 10 + 7, regs := rg6 } := by
    rw [runAlgMachineSteps_succ_right]
    rw [q5]; exact step_loadConst M' A _ 6 2 (by simp [hnone]) hb6
  let rg7 := setReg rg6 0 11
  have q7 : s8 = { stH with pc := slotBase pc + 10 + 8, regs := rg7 } := by
    dsimp only [s8]; rw [runAlgMachineSteps_succ_right]
    rw [q6]; exact step_loadConst M' A _ 0 11 (by simp [hnone]) hb7
  rw [q7]
  refine ⟨rfl, by dsimp only [rg7]; exact setReg_same _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hnone⟩
  · dsimp only [rg7, rg6, rg5, rg4, rg3, rg2, rg1]
    rw [setReg_ne _ (by decide : (1 : Fin 8) ≠ 0),
      setReg_ne _ (by decide : (1 : Fin 8) ≠ 6),
      setReg_ne _ (by decide : (1 : Fin 8) ≠ 5),
      setReg_ne _ (by decide : (1 : Fin 8) ≠ 4),
      setReg_ne _ (by decide : (1 : Fin 8) ≠ 3),
      setReg_ne _ (by decide : (1 : Fin 8) ≠ 2), setReg_same]
  · dsimp only [rg7, rg6, rg5, rg4, rg3, rg2]
    rw [setReg_ne _ (by decide : (2 : Fin 8) ≠ 0),
      setReg_ne _ (by decide : (2 : Fin 8) ≠ 6),
      setReg_ne _ (by decide : (2 : Fin 8) ≠ 5),
      setReg_ne _ (by decide : (2 : Fin 8) ≠ 4),
      setReg_ne _ (by decide : (2 : Fin 8) ≠ 3), setReg_same]
  · dsimp only [rg7, rg6, rg5, rg4, rg3]
    rw [setReg_ne _ (by decide : (3 : Fin 8) ≠ 0),
      setReg_ne _ (by decide : (3 : Fin 8) ≠ 6),
      setReg_ne _ (by decide : (3 : Fin 8) ≠ 5),
      setReg_ne _ (by decide : (3 : Fin 8) ≠ 4), setReg_same]
  · dsimp only [rg7, rg6, rg5, rg4]
    rw [setReg_ne _ (by decide : (4 : Fin 8) ≠ 0),
      setReg_ne _ (by decide : (4 : Fin 8) ≠ 6),
      setReg_ne _ (by decide : (4 : Fin 8) ≠ 5), setReg_same]
  · dsimp only [rg7, rg6, rg5]
    rw [setReg_ne _ (by decide : (5 : Fin 8) ≠ 0),
      setReg_ne _ (by decide : (5 : Fin 8) ≠ 6), setReg_same]
  · dsimp only [rg7, rg6]
    rw [setReg_ne _ (by decide : (6 : Fin 8) ≠ 0), setReg_same]

private theorem storeReg_preserves (st : AlgMachState) (wkH : Nat → Nat) (rem : Nat)
    (dst : Fin 8) (v : Nat) {st' : AlgMachState}
    (_hm : ClockedBoolSimMatch (rem + 1) st st')
    (hw0 : wkH 0 = st.qbuf.length) (hw1 : wkH 1 = rem)
    (hwq : ∀ i, i < st.qbuf.length → wkH (2 * i + 11) = st.qbuf.getD i 0)
    (hwt : ∀ a, wkH (2 * a + 10) = st.work a)
    (hwregs : ∀ r : Fin 8, wkH (2 + r.1) = st.regs r) :
    let wk := setWork wkH (2 + dst.1) v
    (∀ r : Fin 8, wk (2 + r.1) = setReg st.regs dst v r) ∧
    wk 0 = st.qbuf.length ∧ wk 1 = rem ∧
    (∀ i, i < st.qbuf.length → wk (2 * i + 11) = st.qbuf.getD i 0) ∧
    (∀ a, wk (2 * a + 10) = st.work a) := by
  refine ⟨fun r => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hr : r = dst
    · subst hr; simp [setWork, setReg]
    · have hne : r.1 ≠ dst.1 := Fin.val_ne_of_ne hr
      simp [setWork, setReg, hr, hne, hwregs r]
  · rw [setWork_ne (by omega : 2 + dst.1 ≠ 0), hw0]
  · rw [setWork_ne (by omega : 2 + dst.1 ≠ 1), hw1]
  · intro i hi; rw [setWork_ne (by have := dst.2; omega), hwq i hi]
  · intro a; rw [setWork_ne (by have := dst.2; omega), hwt a]

private theorem filterBoolQueryMachine_binop_sim
    (M : AlgOracleMachine) (c_t k_t rem : Nat) (A : AlgOracle) (O : BooleanOracle)
    (st st' stH : AlgMachState) (rgH : Fin 8 → Nat) (wkH : Nat → Nat)
    (dst a b : Fin 8) (op : Fin 8 → Fin 8 → Fin 8 → AlgInstr) (f : Nat → Nat → Nat)
    (hm : ClockedBoolSimMatch (rem + 1) st st')
    (hhalted : st.halted = none) (hnone' : st'.halted = none)
    (hstH : stH = { st' with pc := slotBase st.pc + 10, regs := rgH, work := wkH })
    (hwkH0 : wkH 0 = st.qbuf.length) (hwkH1 : wkH 1 = rem)
    (hwkHr : ∀ r : Fin 8, wkH (2 + r.1) = st.regs r)
    (hwkHq : ∀ i, i < st.qbuf.length → wkH (2 * i + 11) = st.qbuf.getD i 0)
    (hwkHt : ∀ a', wkH (2 * a' + 10) = st.work a')
    (hstep_orig : stepAlgMachine M (boolOracleAsAlg O) st =
      { st with pc := st.pc + 1, regs := setReg st.regs dst (f (st.regs a) (st.regs b)) })
    (hstep_op : ∀ s : AlgMachState, s.halted = none →
      (filterBoolQueryMachine M c_t k_t).code[s.pc]? = some (op 1 1 2) →
      stepAlgMachine (filterBoolQueryMachine M c_t k_t) A s =
        { s with pc := s.pc + 1, regs := setReg s.regs 1 (f (s.regs 1) (s.regs 2)) })
    (hb0 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 0]? =
      some (.loadConst 0 (2 + a.1)))
    (hb1 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 1]? = some (.loadWork 1 0))
    (hb2 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 2]? =
      some (.loadConst 0 (2 + b.1)))
    (hb3 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 3]? = some (.loadWork 2 0))
    (hb4 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 4]? = some (op 1 1 2))
    (hb5 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 5]? =
      some (.loadConst 0 (2 + dst.1)))
    (hb6 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 6]? = some (.storeWork 0 1))
    (hb7 : (filterBoolQueryMachine M c_t k_t).code[slotBase st.pc + 10 + 7]? =
      some (.jmp (slotBase (st.pc + 1)))) :
    ClockedBoolSimMatch rem (stepAlgMachine M (boolOracleAsAlg O) st)
      (runAlgMachineSteps (filterBoolQueryMachine M c_t k_t) A 8 stH) := by
  set M' := filterBoolQueryMachine M c_t k_t
  have hnoneH : stH.halted = none := by rw [hstH]; exact hnone'
  have t0 : stepAlgMachine M' A stH =
      { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + a.1) } := by
    rw [hstH]; exact step_loadConst M' A _ 0 (2 + a.1) hnone' hb0
  have t1 : runAlgMachineSteps M' A 2 stH =
      { stH with
        pc := slotBase st.pc + 10 + 2
        regs := setReg (setReg rgH 0 (2 + a.1)) 1 (st.regs a) } := by
    rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
    rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr a]
  have t2 : runAlgMachineSteps M' A 3 stH =
      { stH with
        pc := slotBase st.pc + 10 + 3
        regs := setReg (setReg (setReg rgH 0 (2 + a.1)) 1 (st.regs a)) 0 (2 + b.1) } := by
    rw [runAlgMachineSteps_succ_right, t1]
    exact step_loadConst M' A _ 0 (2 + b.1) (by simp [hnoneH]) hb2
  let rg3 := setReg (setReg (setReg (setReg rgH 0 (2 + a.1)) 1 (st.regs a)) 0 (2 + b.1))
    2 (st.regs b)
  have t3 : runAlgMachineSteps M' A 4 stH =
      { stH with pc := slotBase st.pc + 10 + 4, regs := rg3 } := by
    rw [runAlgMachineSteps_succ_right, t2]
    rw [step_loadWork M' A _ 2 0 (by simp [hnoneH]) hb3]; simp [rg3, hstH, hwkHr b]
  have hrg3_1 : rg3 1 = st.regs a := by
    simp [rg3, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2), setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
  have hrg3_2 : rg3 2 = st.regs b := setReg_same _ _ _
  let v := f (st.regs a) (st.regs b)
  have t4 : runAlgMachineSteps M' A 5 stH =
      { stH with pc := slotBase st.pc + 10 + 5, regs := setReg rg3 1 v } := by
    rw [runAlgMachineSteps_succ_right, t3]
    rw [hstep_op _ (by simp [hnoneH]) hb4]; dsimp only; rw [hrg3_1, hrg3_2]
  let rg5 := setReg (setReg rg3 1 v) 0 (2 + dst.1)
  have t5 : runAlgMachineSteps M' A 6 stH =
      { stH with pc := slotBase st.pc + 10 + 6, regs := rg5 } := by
    rw [runAlgMachineSteps_succ_right, t4]
    exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb5
  have t6 : runAlgMachineSteps M' A 7 stH =
      { stH with pc := slotBase st.pc + 10 + 7, regs := rg5, work := setWork wkH (2 + dst.1) v } := by
    rw [runAlgMachineSteps_succ_right, t5]
    rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb6]
    simp [rg5, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
  have t7 : runAlgMachineSteps M' A 8 stH =
      { stH with pc := slotBase (st.pc + 1), regs := rg5, work := setWork wkH (2 + dst.1) v } := by
    rw [runAlgMachineSteps_succ_right, t6]
    exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb7
  rw [t7, hstH, hstep_orig]
  have hsr := storeReg_preserves st wkH rem dst v hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
  rcases hsr with ⟨h1, h2, h3, h4, h5⟩
  exact
    { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa using h1 r,
      input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
      halted_eq := by rw [hm.halted_eq, hhalted],
      work_qlen := by simpa using h2, work_rem := by simpa using h3,
      work_qbuf := fun i hi => by simpa using h4 i hi,
      work_tape := fun a' => by simpa using h5 a' }

private theorem filterBoolQueryMachine_step_sim (M : AlgOracleMachine) (c_t k_t rem : Nat)
    {A : AlgOracle} (hA : IsAffineOracle A) (st st' : AlgMachState)
    (hm : ClockedBoolSimMatch (rem + 1) st st') (hhalted : st.halted = none)
    (hpc_lt : st.pc < M.code.length) :
    ∃ δ ≤ 10 * st.qbuf.length + 38,
      ClockedBoolSimMatch rem
        (stepAlgMachine M (boolOracleAsAlg (extractBoolOracle A)) st)
        (runAlgMachineSteps (filterBoolQueryMachine M c_t k_t) A δ st') := by
  set M' := filterBoolQueryMachine M c_t k_t
  set O := extractBoolOracle A
  have hAO : A = affineExt O := affineOracle_eq_affineExt hA
  have hnone' : st'.halted = none := by rw [hm.halted_eq, hhalted]
  cases hcode : M.code[st.pc]? with
  | none =>
      exact absurd hpc_lt (Nat.not_lt_of_le (List.getElem?_eq_none_iff.mp hcode))
  | some instr =>
      have hhdr : ∀ k (hk : k < 10),
          M'.code[slotBase st.pc + k]? = (let s := compileClockedSlot st.pc []; s[k]?) :=
        fun k hk => by
          rw [filterBoolQueryMachine_slot_getElem? M c_t k_t hcode
            (by simp [boolSimStride]; omega)]
          rw [compileClockedSlot_hdr_getElem? _ _ _ hk]
          cases instr <;> exact (compileClockedSlot_hdr_getElem? st.pc k _ hk).symm ▸ rfl
      have hc0 : M'.code[slotBase st.pc]? = some (.loadConst 0 1) := by
        have := hhdr 0 (by decide); rw [Nat.add_zero] at this
        rw [this, compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      have hc1 : M'.code[slotBase st.pc + 1]? = some (.loadWork 1 0) := by
        rw [hhdr 1 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      have hc2 : M'.code[slotBase st.pc + 2]? = some (.jz 1 (slotBase st.pc + 8)) := by
        rw [hhdr 2 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      have hc3 : M'.code[slotBase st.pc + 3]? = some (.loadConst 2 1) := by
        rw [hhdr 3 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      have hc4 : M'.code[slotBase st.pc + 4]? = some (.sub 1 1 2) := by
        rw [hhdr 4 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      have hc5 : M'.code[slotBase st.pc + 5]? = some (.storeWork 0 1) := by
        rw [hhdr 5 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      have hc6 : M'.code[slotBase st.pc + 6]? = some (.jmp (slotBase st.pc + 10)) := by
        rw [hhdr 6 (by decide), compileClockedSlot_hdr_getElem? _ _ _ (by decide)]; rfl
      let stH := runAlgMachineSteps M' A 7 st'
      let rgH := setReg (setReg (setReg (setReg st'.regs 0 1) 1 (rem + 1)) 2 1) 1 rem
      let wkH := setWork st'.work 1 rem
      have hstH : stH = { st' with pc := slotBase st.pc + 10, regs := rgH, work := wkH } := by
        have s0 : stepAlgMachine M' A st' =
            { st' with pc := slotBase st.pc + 1, regs := setReg st'.regs 0 1 } := by
          rw [step_loadConst M' A _ 0 1 hnone' (by rw [hm.pc_eq hhalted]; exact hc0), hm.pc_eq hhalted]
        have s1 : stepAlgMachine M' A (stepAlgMachine M' A st') =
            { st' with
                pc := slotBase st.pc + 2
                regs := setReg (setReg st'.regs 0 1) 1 (rem + 1) } := by
          rw [s0]; rw [step_loadWork M' A _ 1 0 (by simp [hnone']) hc1]; dsimp only
          rw [setReg_same, hm.work_rem]
        have s2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 st') =
            { st' with
                pc := slotBase st.pc + 3
                regs := setReg (setReg st'.regs 0 1) 1 (rem + 1) } := by
          rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
          rw [s1]; exact step_jz_false M' A _ 1 (slotBase st.pc + 8) (by simp [hnone']) hc2
            (by dsimp only; rw [setReg_same]; omega)
        have s3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 st') =
            { st' with
                pc := slotBase st.pc + 4
                regs := setReg (setReg (setReg st'.regs 0 1) 1 (rem + 1)) 2 1 } := by
          change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 st')) = _
          rw [s2]; exact step_loadConst M' A _ 2 1 (by simp [hnone']) hc3
        have s4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 st') =
            { st' with pc := slotBase st.pc + 5, regs := rgH } := by
          change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 st')) = _
          rw [s3]; rw [step_sub M' A _ 1 1 2 (by simp [hnone']) hc4]
          simp [rgH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2)]
        have s5 : stepAlgMachine M' A (runAlgMachineSteps M' A 5 st') =
            { st' with pc := slotBase st.pc + 6, regs := rgH, work := wkH } := by
          change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 st')) = _
          rw [s4]; rw [step_storeWork M' A _ 0 1 (by simp [hnone']) hc5]
          simp [rgH, wkH, setReg_ne _ (by decide : (0 : Fin 8) ≠ 1),
            setReg_ne _ (by decide : (0 : Fin 8) ≠ 2)]
        change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 5 st')) = _
        rw [s5]; exact step_jmp M' A _ (slotBase st.pc + 10) (by simp [hnone']) hc6
      have hnoneH : stH.halted = none := by rw [hstH]; exact hnone'
      have hwkH0 : wkH 0 = st.qbuf.length := by
        simp [wkH, setWork_ne (by omega : 1 ≠ 0), hm.work_qlen]
      have hwkH1 : wkH 1 = rem := setWork_eq _ _ _
      have hwkHr : ∀ r : Fin 8, wkH (2 + r.1) = st.regs r := fun r => by
        simp [wkH, setWork_ne (by omega : 1 ≠ 2 + r.1), hm.regs_eq r]
      have hwkHq : ∀ i, i < st.qbuf.length → wkH (2 * i + 11) = st.qbuf.getD i 0 := fun i hi => by
        simp [wkH, setWork_ne (by omega : 1 ≠ 2 * i + 11), hm.work_qbuf i hi]
      have hwkHt : ∀ a, wkH (2 * a + 10) = st.work a := fun a => by
        simp [wkH, setWork_ne (by omega : 1 ≠ 2 * a + 10), hm.work_tape a]
      have hbody : ∀ body k (hk : k < body.length),
          compileClockedInstr st.pc instr = compileClockedSlot st.pc body →
          M'.code[slotBase st.pc + 10 + k]? = some (body[k]'hk) := by
        intro body k hk heq
        rw [Nat.add_assoc, filterBoolQueryMachine_slot_getElem? M c_t k_t hcode (by
          rw [← compileClockedInstr_length st.pc instr, heq]; simp [compileClockedSlot]; omega), heq]
        exact compileClockedSlot_body_getElem? st.pc k body hk
      cases instr with
      | halt r =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          refine ⟨10, by omega, ?_⟩
          rw [show 10 = 7 + 3 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + r.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + r.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + r.1)) 1 (st.regs r) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr r]
          have t2 : runAlgMachineSteps M' A 3 stH =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + r.1)) 1 (st.regs r),
                halted := some (decide (st.regs r ≠ 0)) } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_halt M' A _ 1 (by simp [hnoneH]) hb2]; simp
          rw [t2, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          exact
            { pc_eq := fun h => by simp at h
              regs_eq := hwkHr, input_eq := hm.input_eq, witness_eq := hm.witness_eq,
              qbuf_eq := hm.qbuf_eq, halted_eq := rfl, work_qlen := hwkH0,
              work_rem := hwkH1, work_qbuf := hwkHq, work_tape := hwkHt }
      | jmp tgt =>
          have hb0 := hbody _ 0 (by simp) rfl
          refine ⟨8, by omega, ?_⟩
          rw [show 8 = 7 + 1 by omega, runAlgMachineSteps_add]
          change ClockedBoolSimMatch rem _ (stepAlgMachine M' A stH)
          rw [hstH]; rw [step_jmp M' A _ (slotBase tgt) (by simp [hnone']) hb0]
          simp only [stepAlgMachine, hhalted, hcode]
          exact
            { pc_eq := fun _ => rfl, regs_eq := hwkHr, input_eq := hm.input_eq,
              witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := hwkH0, work_rem := hwkH1, work_qbuf := hwkHq, work_tape := hwkHt }
      | jz r tgt =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + r.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + r.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + r.1)) 1 (st.regs r) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr r]
          by_cases hrz : st.regs r = 0
          · refine ⟨10, by omega, ?_⟩
            rw [show 10 = 7 + 3 by omega, runAlgMachineSteps_add]
            rw [show runAlgMachineSteps M' A 3 stH =
              stepAlgMachine M' A (stepAlgMachine M' A (stepAlgMachine M' A stH)) from rfl]
            rw [t1]; rw [step_jz_true M' A _ 1 (slotBase tgt) (by simp [hnoneH]) hb2 (by simp [hrz]), hstH]
            simp only [stepAlgMachine, hhalted, hcode, hrz, ↓reduceIte]
            exact
              { pc_eq := fun _ => rfl, regs_eq := hwkHr, input_eq := hm.input_eq,
                witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
                halted_eq := by rw [hm.halted_eq, hhalted],
                work_qlen := hwkH0, work_rem := hwkH1, work_qbuf := hwkHq, work_tape := hwkHt }
          · refine ⟨11, by omega, ?_⟩
            rw [show 11 = 7 + 4 by omega, runAlgMachineSteps_add]
            have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
                { stH with
                  pc := slotBase st.pc + 10 + 3,
                  regs := setReg (setReg rgH 0 (2 + r.1)) 1 (st.regs r) } := by
              rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
              rw [t1]; exact step_jz_false M' A _ 1 (slotBase tgt) (by simp [hnoneH]) hb2 (by simp [hrz])
            rw [show runAlgMachineSteps M' A 4 stH =
              stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) from rfl]
            rw [t2]; rw [step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb3, hstH]
            simp only [stepAlgMachine, hhalted, hcode, hrz, ↓reduceIte]
            exact
              { pc_eq := fun _ => rfl, regs_eq := hwkHr, input_eq := hm.input_eq,
                witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq, halted_eq := by rw [hm.halted_eq, hhalted],
                work_qlen := hwkH0, work_rem := hwkH1, work_qbuf := hwkHq, work_tape := hwkHt }
      | jeq a b tgt =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + a.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + a.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + a.1)) 1 (st.regs a) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr a]
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3,
                regs := setReg (setReg (setReg rgH 0 (2 + a.1)) 1 (st.regs a)) 0 (2 + b.1) } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; exact step_loadConst M' A _ 0 (2 + b.1) (by simp [hnoneH]) hb2
          let rg3 := setReg (setReg (setReg (setReg rgH 0 (2 + a.1)) 1 (st.regs a)) 0 (2 + b.1))
            2 (st.regs b)
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with pc := slotBase st.pc + 10 + 4, regs := rg3 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; rw [step_loadWork M' A _ 2 0 (by simp [hnoneH]) hb3]; simp [rg3, hstH, hwkHr b]
          have hrg3_1 : rg3 1 = st.regs a := by
            simp [rg3, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2),
              setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have hrg3_2 : rg3 2 = st.regs b := setReg_same _ _ _
          by_cases hab : st.regs a = st.regs b
          · refine ⟨12, by omega, ?_⟩
            rw [show 12 = 7 + 5 by omega, runAlgMachineSteps_add]
            rw [show runAlgMachineSteps M' A 5 stH =
              stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) from rfl]
            rw [t3]; rw [step_jeq_true M' A _ 1 2 (slotBase tgt) (by simp [hnoneH]) hb4
              (by dsimp only; rw [hrg3_1, hrg3_2, hab]), hstH]
            simp only [stepAlgMachine, hhalted, hcode, hab, ↓reduceIte]
            exact
              { pc_eq := fun _ => rfl, regs_eq := hwkHr, input_eq := hm.input_eq,
                witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq, halted_eq := by rw [hm.halted_eq, hhalted],
                work_qlen := hwkH0, work_rem := hwkH1, work_qbuf := hwkHq, work_tape := hwkHt }
          · refine ⟨13, by omega, ?_⟩
            rw [show 13 = 7 + 6 by omega, runAlgMachineSteps_add]
            have t4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH) =
                { stH with pc := slotBase st.pc + 10 + 5, regs := rg3 } := by
              rw [show runAlgMachineSteps M' A 4 stH = stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) from rfl]
              rw [t3]; exact step_jeq_false M' A _ 1 2 (slotBase tgt) (by simp [hnoneH]) hb4
                (by dsimp only; rw [hrg3_1, hrg3_2]; exact hab)
            rw [show runAlgMachineSteps M' A 6 stH =
              stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH)) from rfl]
            rw [t4]; rw [step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb5, hstH]
            simp only [stepAlgMachine, hhalted, hcode, hab, ↓reduceIte]
            exact
              { pc_eq := fun _ => rfl, regs_eq := hwkHr, input_eq := hm.input_eq,
                witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq, halted_eq := by rw [hm.halted_eq, hhalted],
                work_qlen := hwkH0, work_rem := hwkH1, work_qbuf := hwkHq, work_tape := hwkHt }
      | loadConst dst c =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          refine ⟨11, by omega, ?_⟩
          rw [show 11 = 7 + 4 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + dst.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + dst.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + dst.1)) 1 c } := by
            rw [t0]; exact step_loadConst M' A _ 1 c (by simp [hnoneH]) hb1
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3,
                regs := setReg (setReg rgH 0 (2 + dst.1)) 1 c,
                work := setWork wkH (2 + dst.1) c } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb2]
            simp [hstH, setReg_ne _ (by decide : (0 : Fin 8) ≠ 1)]
          have t3 : runAlgMachineSteps M' A 4 stH =
              { stH with
                pc := slotBase (st.pc + 1),
                regs := setReg (setReg rgH 0 (2 + dst.1)) 1 c,
                work := setWork wkH (2 + dst.1) c } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb3
          rw [t3, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst c hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa [hstH] using h1 r,
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | mov dst src =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          refine ⟨12, by omega, ?_⟩
          rw [show 12 = 7 + 5 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + src.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + src.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + src.1)) 1 (st.regs src) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr src]
          let rg2 := setReg (setReg (setReg rgH 0 (2 + src.1)) 1 (st.regs src)) 0 (2 + dst.1)
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with pc := slotBase st.pc + 10 + 3, regs := rg2 } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb2
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 4, regs := rg2,
                work := setWork wkH (2 + dst.1) (st.regs src) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb3]
            simp [rg2, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t4 : runAlgMachineSteps M' A 5 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg2,
                work := setWork wkH (2 + dst.1) (st.regs src) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) = _
            rw [t3]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb4
          rw [t4, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst (st.regs src) hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa [hstH] using h1 r,
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | inputLen dst =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          refine ⟨11, by omega, ?_⟩
          rw [show 11 = 7 + 4 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 1 st.input.length } := by
            rw [hstH]; rw [step_inputLen M' A _ 1 (by simp [hnone']) hb0, hm.input_eq]
          let rg1 := setReg (setReg rgH 1 st.input.length) 0 (2 + dst.1)
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with pc := slotBase st.pc + 10 + 2, regs := rg1 } := by
            rw [t0]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb1
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3, regs := rg1,
                work := setWork wkH (2 + dst.1) st.input.length } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb2]
            simp [rg1, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t3 : runAlgMachineSteps M' A 4 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg1,
                work := setWork wkH (2 + dst.1) st.input.length } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb3
          rw [t3, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst st.input.length hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa [hstH] using h1 r,
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | readInput dst idx =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          refine ⟨13, by omega, ?_⟩
          rw [show 13 = 7 + 6 by omega, runAlgMachineSteps_add]
          let v := match st.input[st.regs idx]? with | some true => 1 | _ => 0
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + idx.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + idx.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + idx.1)) 1 (st.regs idx) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr idx]
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3,
                regs := setReg (setReg (setReg rgH 0 (2 + idx.1)) 1 (st.regs idx)) 1 v } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_readInput M' A _ 1 1 (by simp [hnoneH]) hb2]; simp [v, hstH, hm.input_eq]
          let rg3 := setReg (setReg (setReg (setReg rgH 0 (2 + idx.1)) 1 (st.regs idx)) 1 v)
            0 (2 + dst.1)
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with pc := slotBase st.pc + 10 + 4, regs := rg3 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb3
          have t4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 5, regs := rg3,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) = _
            rw [t3]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb4]
            simp [rg3, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t5 : runAlgMachineSteps M' A 6 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg3,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH)) = _
            rw [t4]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb5
          rw [t5, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst v hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl
              regs_eq := fun r => by
                dsimp only
                cases hidx : st.input[st.regs idx]? with
                | none => simpa [v, hidx] using h1 r
                | some b => cases b <;> simpa [v, hidx] using h1 r
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | witnessLen dst =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          refine ⟨11, by omega, ?_⟩
          rw [show 11 = 7 + 4 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 1 st.witness.length } := by
            rw [hstH]; rw [step_witnessLen M' A _ 1 (by simp [hnone']) hb0, hm.witness_eq]
          let rg1 := setReg (setReg rgH 1 st.witness.length) 0 (2 + dst.1)
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with pc := slotBase st.pc + 10 + 2, regs := rg1 } := by
            rw [t0]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb1
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3, regs := rg1,
                work := setWork wkH (2 + dst.1) st.witness.length } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb2]
            simp [rg1, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t3 : runAlgMachineSteps M' A 4 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg1,
                work := setWork wkH (2 + dst.1) st.witness.length } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb3
          rw [t3, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst st.witness.length hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa [hstH] using h1 r,
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | readWitness dst idx =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          refine ⟨13, by omega, ?_⟩
          rw [show 13 = 7 + 6 by omega, runAlgMachineSteps_add]
          let v := match st.witness[st.regs idx]? with | some true => 1 | _ => 0
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + idx.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + idx.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + idx.1)) 1 (st.regs idx) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr idx]
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3,
                regs := setReg (setReg (setReg rgH 0 (2 + idx.1)) 1 (st.regs idx)) 1 v } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_readWitness M' A _ 1 1 (by simp [hnoneH]) hb2]; simp [v, hstH, hm.witness_eq]
          let rg3 := setReg (setReg (setReg (setReg rgH 0 (2 + idx.1)) 1 (st.regs idx)) 1 v)
            0 (2 + dst.1)
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with pc := slotBase st.pc + 10 + 4, regs := rg3 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb3
          have t4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 5, regs := rg3,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) = _
            rw [t3]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb4]
            simp [rg3, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t5 : runAlgMachineSteps M' A 6 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg3,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH)) = _
            rw [t4]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb5
          rw [t5, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst v hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl
              regs_eq := fun r => by
                dsimp only
                cases hidx : st.witness[st.regs idx]? with
                | none => simpa [v, hidx] using h1 r
                | some b => cases b <;> simpa [v, hidx] using h1 r
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | loadWork dst addr =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          have hb6 := hbody _ 6 (by simp) rfl
          have hb7 := hbody _ 7 (by simp) rfl
          have hb8 := hbody _ 8 (by simp) rfl
          have hb9 := hbody _ 9 (by simp) rfl
          refine ⟨17, by omega, ?_⟩
          rw [show 17 = 7 + 10 by omega, runAlgMachineSteps_add]
          let v := st.work (st.regs addr)
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + addr.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + addr.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + addr.1)) 1 (st.regs addr) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr addr]
          let rg2 := setReg (setReg (setReg rgH 0 (2 + addr.1)) 1 (st.regs addr)) 2 2
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with pc := slotBase st.pc + 10 + 3, regs := rg2 } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; exact step_loadConst M' A _ 2 2 (by simp [hnoneH]) hb2
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 4,
                regs := setReg rg2 1 (2 * st.regs addr) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; rw [step_mul M' A _ 1 1 2 (by simp [hnoneH]) hb3]
            simp [rg2, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2), Nat.mul_comm]
          let rg4 := setReg (setReg rg2 1 (2 * st.regs addr)) 2 10
          have t4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH) =
              { stH with pc := slotBase st.pc + 10 + 5, regs := rg4 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) = _
            rw [t3]; exact step_loadConst M' A _ 2 10 (by simp [hnoneH]) hb4
          have t5 : stepAlgMachine M' A (runAlgMachineSteps M' A 5 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 6,
                regs := setReg rg4 1 (2 * st.regs addr + 10) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH)) = _
            rw [t4]; rw [step_add M' A _ 1 1 2 (by simp [hnoneH]) hb5]
            simp [rg4, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2)]
          have t6 : stepAlgMachine M' A (runAlgMachineSteps M' A 6 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 7,
                regs := setReg (setReg rg4 1 (2 * st.regs addr + 10)) 1 v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 5 stH)) = _
            rw [t5]; rw [step_loadWork M' A _ 1 1 (by simp [hnoneH]) hb6]; simp [hstH, hwkHt, v]
          let rg7 := setReg (setReg (setReg rg4 1 (2 * st.regs addr + 10)) 1 v) 0 (2 + dst.1)
          have t7 : stepAlgMachine M' A (runAlgMachineSteps M' A 7 stH) =
              { stH with pc := slotBase st.pc + 10 + 8, regs := rg7 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 6 stH)) = _
            rw [t6]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb7
          have t8 : stepAlgMachine M' A (runAlgMachineSteps M' A 8 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 9, regs := rg7,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 7 stH)) = _
            rw [t7]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb8]
            simp [rg7, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t9 : runAlgMachineSteps M' A 10 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg7,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 8 stH)) = _
            rw [t8]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb9
          rw [t9, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst v hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa [hstH] using h1 r,
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | storeWork addr val =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          have hb6 := hbody _ 6 (by simp) rfl
          have hb7 := hbody _ 7 (by simp) rfl
          have hb8 := hbody _ 8 (by simp) rfl
          have hb9 := hbody _ 9 (by simp) rfl
          refine ⟨17, by omega, ?_⟩
          rw [show 17 = 7 + 10 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + addr.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + addr.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + addr.1)) 1 (st.regs addr) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr addr]
          let rg2 := setReg (setReg (setReg rgH 0 (2 + addr.1)) 1 (st.regs addr)) 2 2
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with pc := slotBase st.pc + 10 + 3, regs := rg2 } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; exact step_loadConst M' A _ 2 2 (by simp [hnoneH]) hb2
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 4,
                regs := setReg rg2 1 (2 * st.regs addr) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; rw [step_mul M' A _ 1 1 2 (by simp [hnoneH]) hb3]
            simp [rg2, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2), Nat.mul_comm]
          let rg4 := setReg (setReg rg2 1 (2 * st.regs addr)) 2 10
          have t4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH) =
              { stH with pc := slotBase st.pc + 10 + 5, regs := rg4 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) = _
            rw [t3]; exact step_loadConst M' A _ 2 10 (by simp [hnoneH]) hb4
          let rg5 := setReg rg4 1 (2 * st.regs addr + 10)
          have t5 : stepAlgMachine M' A (runAlgMachineSteps M' A 5 stH) =
              { stH with pc := slotBase st.pc + 10 + 6, regs := rg5 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH)) = _
            rw [t4]; rw [step_add M' A _ 1 1 2 (by simp [hnoneH]) hb5]
            simp [rg5, rg4, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2)]
          let rg6 := setReg rg5 0 (2 + val.1)
          have t6 : stepAlgMachine M' A (runAlgMachineSteps M' A 6 stH) =
              { stH with pc := slotBase st.pc + 10 + 7, regs := rg6 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 5 stH)) = _
            rw [t5]; exact step_loadConst M' A _ 0 (2 + val.1) (by simp [hnoneH]) hb6
          let rg7 := setReg rg6 2 (st.regs val)
          have t7 : stepAlgMachine M' A (runAlgMachineSteps M' A 7 stH) =
              { stH with pc := slotBase st.pc + 10 + 8, regs := rg7 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 6 stH)) = _
            rw [t6]; rw [step_loadWork M' A _ 2 0 (by simp [hnoneH]) hb7]; simp [rg7, rg6, hstH, hwkHr val]
          have hrg7_1 : rg7 1 = 2 * st.regs addr + 10 := by
            simp [rg7, rg6, rg5, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2),
              setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have hrg7_2 : rg7 2 = st.regs val := setReg_same _ _ _
          have t8 : stepAlgMachine M' A (runAlgMachineSteps M' A 8 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 9, regs := rg7,
                work := setWork wkH (2 * st.regs addr + 10) (st.regs val) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 7 stH)) = _
            rw [t7]; rw [step_storeWork M' A _ 1 2 (by simp [hnoneH]) hb8]
            simp only [hrg7_1, hrg7_2, hstH]
          have t9 : runAlgMachineSteps M' A 10 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg7,
                work := setWork wkH (2 * st.regs addr + 10) (st.regs val) } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 8 stH)) = _
            rw [t8]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb9
          rw [t9, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          exact
            { pc_eq := fun _ => rfl
              regs_eq := fun r => by
                dsimp only; rw [setWork_ne (by omega : 2 * st.regs addr + 10 ≠ 2 + r.1), hwkHr r]
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted]
              work_qlen := by
                dsimp only; rw [setWork_ne (by omega : 2 * st.regs addr + 10 ≠ 0), hwkH0]
              work_rem := by
                dsimp only; rw [setWork_ne (by omega : 2 * st.regs addr + 10 ≠ 1), hwkH1]
              work_qbuf := fun i hi => by
                dsimp only; rw [setWork_ne (by omega : 2 * st.regs addr + 10 ≠ 2 * i + 11), hwkHq i hi]
              work_tape := fun a => by
                dsimp only
                by_cases ha : a = st.regs addr
                · subst ha; simp [setWork]
                · rw [setWork_ne (by omega : 2 * st.regs addr + 10 ≠ 2 * a + 10),
                    setWork_ne (Ne.symm ha), hwkHt a] }
      | add dst a b =>
          refine ⟨15, by omega, ?_⟩
          rw [show 15 = 7 + 8 by omega, runAlgMachineSteps_add]
          exact filterBoolQueryMachine_binop_sim M c_t k_t rem A O st st' stH rgH wkH
            dst a b AlgInstr.add (· + ·) hm hhalted hnone' hstH hwkH0 hwkH1 hwkHr hwkHq hwkHt
            (by simp [stepAlgMachine, hhalted, hcode]) (fun s hs hc => step_add M' A s 1 1 2 hs hc)
            (hbody _ 0 (by simp) rfl) (hbody _ 1 (by simp) rfl) (hbody _ 2 (by simp) rfl)
            (hbody _ 3 (by simp) rfl) (hbody _ 4 (by simp) rfl) (hbody _ 5 (by simp) rfl)
            (hbody _ 6 (by simp) rfl) (hbody _ 7 (by simp) rfl)
      | sub dst a b =>
          refine ⟨15, by omega, ?_⟩
          rw [show 15 = 7 + 8 by omega, runAlgMachineSteps_add]
          exact filterBoolQueryMachine_binop_sim M c_t k_t rem A O st st' stH rgH wkH
            dst a b AlgInstr.sub (· - ·) hm hhalted hnone' hstH hwkH0 hwkH1 hwkHr hwkHq hwkHt
            (by simp [stepAlgMachine, hhalted, hcode]) (fun s hs hc => step_sub M' A s 1 1 2 hs hc)
            (hbody _ 0 (by simp) rfl) (hbody _ 1 (by simp) rfl) (hbody _ 2 (by simp) rfl)
            (hbody _ 3 (by simp) rfl) (hbody _ 4 (by simp) rfl) (hbody _ 5 (by simp) rfl)
            (hbody _ 6 (by simp) rfl) (hbody _ 7 (by simp) rfl)
      | mul dst a b =>
          refine ⟨15, by omega, ?_⟩
          rw [show 15 = 7 + 8 by omega, runAlgMachineSteps_add]
          exact filterBoolQueryMachine_binop_sim M c_t k_t rem A O st st' stH rgH wkH
            dst a b AlgInstr.mul (· * ·) hm hhalted hnone' hstH hwkH0 hwkH1 hwkHr hwkHq hwkHt
            (by simp [stepAlgMachine, hhalted, hcode]) (fun s hs hc => step_mul M' A s 1 1 2 hs hc)
            (hbody _ 0 (by simp) rfl) (hbody _ 1 (by simp) rfl) (hbody _ 2 (by simp) rfl)
            (hbody _ 3 (by simp) rfl) (hbody _ 4 (by simp) rfl) (hbody _ 5 (by simp) rfl)
            (hbody _ 6 (by simp) rfl) (hbody _ 7 (by simp) rfl)
      | div dst a b =>
          refine ⟨15, by omega, ?_⟩
          rw [show 15 = 7 + 8 by omega, runAlgMachineSteps_add]
          exact filterBoolQueryMachine_binop_sim M c_t k_t rem A O st st' stH rgH wkH
            dst a b AlgInstr.div (· / ·) hm hhalted hnone' hstH hwkH0 hwkH1 hwkHr hwkHq hwkHt
            (by simp [stepAlgMachine, hhalted, hcode]) (fun s hs hc => step_div M' A s 1 1 2 hs hc)
            (hbody _ 0 (by simp) rfl) (hbody _ 1 (by simp) rfl) (hbody _ 2 (by simp) rfl)
            (hbody _ 3 (by simp) rfl) (hbody _ 4 (by simp) rfl) (hbody _ 5 (by simp) rfl)
            (hbody _ 6 (by simp) rfl) (hbody _ 7 (by simp) rfl)
      | mod dst a b =>
          refine ⟨15, by omega, ?_⟩
          rw [show 15 = 7 + 8 by omega, runAlgMachineSteps_add]
          exact filterBoolQueryMachine_binop_sim M c_t k_t rem A O st st' stH rgH wkH
            dst a b AlgInstr.mod (· % ·) hm hhalted hnone' hstH hwkH0 hwkH1 hwkHr hwkHq hwkHt
            (by simp [stepAlgMachine, hhalted, hcode]) (fun s hs hc => step_mod M' A s 1 1 2 hs hc)
            (hbody _ 0 (by simp) rfl) (hbody _ 1 (by simp) rfl) (hbody _ 2 (by simp) rfl)
            (hbody _ 3 (by simp) rfl) (hbody _ 4 (by simp) rfl) (hbody _ 5 (by simp) rfl)
            (hbody _ 6 (by simp) rfl) (hbody _ 7 (by simp) rfl)
      | loadPrime dst dim =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          refine ⟨13, by omega, ?_⟩
          rw [show 13 = 7 + 6 by omega, runAlgMachineSteps_add]
          let v := algPrime (st.regs dim)
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + dim.1) } := by
            rw [hstH]; exact step_loadConst M' A _ 0 (2 + dim.1) hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with
                pc := slotBase st.pc + 10 + 2,
                regs := setReg (setReg rgH 0 (2 + dim.1)) 1 (st.regs dim) } := by
            rw [t0]; rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb1]; simp [hstH, hwkHr dim]
          have t2 : stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 3,
                regs := setReg (setReg (setReg rgH 0 (2 + dim.1)) 1 (st.regs dim)) 1 v } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]; dsimp only [runAlgMachineSteps]
            rw [t1]; rw [step_loadPrime M' A _ 1 1 (by simp [hnoneH]) hb2]; rfl
          let rg3 := setReg (setReg (setReg (setReg rgH 0 (2 + dim.1)) 1 (st.regs dim)) 1 v)
            0 (2 + dst.1)
          have t3 : stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH) =
              { stH with pc := slotBase st.pc + 10 + 4, regs := rg3 } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 2 stH)) = _
            rw [t2]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hnoneH]) hb3
          have t4 : stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH) =
              { stH with
                pc := slotBase st.pc + 10 + 5, regs := rg3,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 3 stH)) = _
            rw [t3]; rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb4]
            simp [rg3, hstH, setReg_ne _ (by decide : (1 : Fin 8) ≠ 0)]
          have t5 : runAlgMachineSteps M' A 6 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg3,
                work := setWork wkH (2 + dst.1) v } := by
            change stepAlgMachine M' A (stepAlgMachine M' A (runAlgMachineSteps M' A 4 stH)) = _
            rw [t4]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb5
          rw [t5, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          have hsr := storeReg_preserves st wkH rem dst v hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
          rcases hsr with ⟨h1, h2, h3, h4, h5⟩
          exact
            { pc_eq := fun _ => rfl, regs_eq := fun r => by simpa [hstH] using h1 r,
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := hm.qbuf_eq,
              halted_eq := by rw [hm.halted_eq, hhalted],
              work_qlen := by simpa [hstH] using h2, work_rem := by simpa [hstH] using h3,
              work_qbuf := fun i hi => by simpa [hstH] using h4 i hi,
              work_tape := fun a => by simpa [hstH] using h5 a }
      | clearQuery =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          refine ⟨12, by omega, ?_⟩
          rw [show 12 = 7 + 5 by omega, runAlgMachineSteps_add]
          have t0 : stepAlgMachine M' A stH =
              { stH with pc := slotBase st.pc + 10 + 1, qbuf := [] } := by
            rw [Nat.add_zero] at hb0
            rw [hstH]; exact step_clearQuery M' A _ hnone' hb0
          have t1 : stepAlgMachine M' A (stepAlgMachine M' A stH) =
              { stH with pc := slotBase st.pc + 10 + 2, qbuf := [], regs := setReg rgH 0 0 } := by
            rw [t0]
            rw [step_loadConst M' A { stH with pc := slotBase st.pc + 10 + 1, qbuf := [] }
              0 0 hnoneH hb1]
            simp only [hstH]
          have t2 : runAlgMachineSteps M' A 3 stH =
              { stH with
                pc := slotBase st.pc + 10 + 3, qbuf := [],
                regs := setReg (setReg rgH 0 0) 1 0 } := by
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]
            dsimp only [runAlgMachineSteps]
            rw [t1]; exact step_loadConst M' A _ 1 0 (by simp [hnoneH]) hb2
          have t3 : runAlgMachineSteps M' A 4 stH =
              { stH with
                pc := slotBase st.pc + 10 + 4, qbuf := [],
                regs := setReg (setReg rgH 0 0) 1 0, work := setWork wkH 0 0 } := by
            rw [runAlgMachineSteps_succ_right, t2]
            rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb3]
            simp [hstH, setReg_ne _ (by decide : (0 : Fin 8) ≠ 1)]
          have t4 : runAlgMachineSteps M' A 5 stH =
              { stH with
                pc := slotBase (st.pc + 1), qbuf := [],
                regs := setReg (setReg rgH 0 0) 1 0, work := setWork wkH 0 0 } := by
            rw [runAlgMachineSteps_succ_right, t3]
            exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb4
          rw [t4, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          exact
            { pc_eq := fun _ => rfl
              regs_eq := fun r => by dsimp only; rw [setWork_ne (by omega : 0 ≠ 2 + r.1), hwkHr r]
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := rfl,
              halted_eq := by rw [hm.halted_eq, hhalted], work_qlen := by simp [setWork],
              work_rem := by dsimp only; rw [setWork_ne (by omega : 0 ≠ 1), hwkH1],
              work_qbuf := fun _ hi => by simp at hi,
              work_tape := fun a => by
                dsimp only; rw [setWork_ne (by omega : 0 ≠ 2 * a + 10), hwkHt a] }
      | pushQuery r =>
          have hb0 := hbody _ 0 (by simp) rfl
          have hb1 := hbody _ 1 (by simp) rfl
          have hb2 := hbody _ 2 (by simp) rfl
          have hb3 := hbody _ 3 (by simp) rfl
          have hb4 := hbody _ 4 (by simp) rfl
          have hb5 := hbody _ 5 (by simp) rfl
          have hb6 := hbody _ 6 (by simp) rfl
          have hb7 := hbody _ 7 (by simp) rfl
          have hb8 := hbody _ 8 (by simp) rfl
          have hb9 := hbody _ 9 (by simp) rfl
          have hb10 := hbody _ 10 (by simp) rfl
          have hb11 := hbody _ 11 (by simp) rfl
          have hb12 := hbody _ 12 (by simp) rfl
          have hb13 := hbody _ 13 (by simp) rfl
          refine ⟨21, by omega, ?_⟩
          rw [show 21 = 7 + 14 by omega, runAlgMachineSteps_add]
          let rg1 := setReg (setReg rgH 0 (2 + r.1)) 4 (st.regs r)
          have t1 : runAlgMachineSteps M' A 2 stH =
              { stH with pc := slotBase st.pc + 10 + 2, regs := rg1 } := by
            have t0 : stepAlgMachine M' A stH =
                { stH with pc := slotBase st.pc + 10 + 1, regs := setReg rgH 0 (2 + r.1) } := by
              rw [hstH]; exact step_loadConst M' A _ 0 (2 + r.1) hnone' hb0
            rw [runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right]
            dsimp only [runAlgMachineSteps]
            rw [t0]; rw [step_loadWork M' A _ 4 0 (by simp [hnoneH]) hb1]; simp [rg1, hstH, hwkHr r]
          let rg3 := setReg (setReg rg1 0 0) 1 st.qbuf.length
          have t3 : runAlgMachineSteps M' A 4 stH =
              { stH with pc := slotBase st.pc + 10 + 4, regs := rg3 } := by
            have t2 : runAlgMachineSteps M' A 3 stH =
                { stH with pc := slotBase st.pc + 10 + 3, regs := setReg rg1 0 0 } := by
              rw [runAlgMachineSteps_succ_right, t1]
              exact step_loadConst M' A _ 0 0 (by simp [hnoneH]) hb2
            rw [runAlgMachineSteps_succ_right, t2]
            rw [step_loadWork M' A _ 1 0 (by simp [hnoneH]) hb3]; simp [rg3, hstH, hwkH0]
          let rg6 := setReg (setReg rg3 2 2) 3 (2 * st.qbuf.length)
          have t5 : runAlgMachineSteps M' A 6 stH =
              { stH with pc := slotBase st.pc + 10 + 6, regs := rg6 } := by
            have t4 : runAlgMachineSteps M' A 5 stH =
                { stH with pc := slotBase st.pc + 10 + 5, regs := setReg rg3 2 2 } := by
              rw [runAlgMachineSteps_succ_right, t3]
              exact step_loadConst M' A _ 2 2 (by simp [hnoneH]) hb4
            rw [runAlgMachineSteps_succ_right, t4]
            rw [step_mul M' A _ 3 2 1 (by simp [hnoneH]) hb5]
            have hrg3_1 : rg3 1 = st.qbuf.length := setReg_same _ _ _
            simp [rg6, setReg_ne _ (by decide : (1 : Fin 8) ≠ 2), hrg3_1]
          let rg8 := setReg (setReg rg6 5 11) 3 (2 * st.qbuf.length + 11)
          have t7 : runAlgMachineSteps M' A 8 stH =
              { stH with pc := slotBase st.pc + 10 + 8, regs := rg8 } := by
            have t6 : runAlgMachineSteps M' A 7 stH =
                { stH with pc := slotBase st.pc + 10 + 7, regs := setReg rg6 5 11 } := by
              rw [runAlgMachineSteps_succ_right, t5]
              exact step_loadConst M' A _ 5 11 (by simp [hnoneH]) hb6
            rw [runAlgMachineSteps_succ_right, t6]
            rw [step_add M' A _ 3 3 5 (by simp [hnoneH]) hb7]
            simp [rg8, rg6, setReg_ne _ (by decide : (3 : Fin 8) ≠ 5)]
          let wk9 := setWork wkH (2 * st.qbuf.length + 11) (st.regs r)
          have t8 : runAlgMachineSteps M' A 9 stH =
              { stH with pc := slotBase st.pc + 10 + 9, regs := rg8, work := wk9 } := by
            rw [runAlgMachineSteps_succ_right, t7]
            rw [step_storeWork M' A _ 3 4 (by simp [hnoneH]) hb8]
            have hrg8_3 : rg8 3 = 2 * st.qbuf.length + 11 := setReg_same _ _ _
            have hrg8_4 : rg8 4 = st.regs r := by
              simp [rg8, rg6, rg3, rg1,
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 3),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 5),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 2),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 1),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 0)]
            simp [wk9, hrg8_3, hrg8_4, hstH]
          let rg10 := setReg (setReg rg8 5 1) 1 (st.qbuf.length + 1)
          have t10 : runAlgMachineSteps M' A 11 stH =
              { stH with pc := slotBase st.pc + 10 + 11, regs := rg10, work := wk9 } := by
            have t9 : runAlgMachineSteps M' A 10 stH =
                { stH with pc := slotBase st.pc + 10 + 10, regs := setReg rg8 5 1, work := wk9 } := by
              rw [runAlgMachineSteps_succ_right, t8]
              exact step_loadConst M' A _ 5 1 (by simp [hnoneH]) hb9
            rw [runAlgMachineSteps_succ_right, t9]
            rw [step_add M' A _ 1 1 5 (by simp [hnoneH]) hb10]
            have hrg8_1 : rg8 1 = st.qbuf.length := by
              simp [rg8, rg6, rg3,
                setReg_ne _ (by decide : (1 : Fin 8) ≠ 3),
                setReg_ne _ (by decide : (1 : Fin 8) ≠ 5),
                setReg_ne _ (by decide : (1 : Fin 8) ≠ 2)]
            simp [rg10, setReg_ne _ (by decide : (1 : Fin 8) ≠ 5), hrg8_1]
          let wk11 := setWork wk9 0 (st.qbuf.length + 1)
          have t11 : runAlgMachineSteps M' A 12 stH =
              { stH with pc := slotBase st.pc + 10 + 12, regs := rg10, work := wk11 } := by
            rw [runAlgMachineSteps_succ_right, t10]
            rw [step_storeWork M' A _ 0 1 (by simp [hnoneH]) hb11]
            have hrg10_0 : rg10 0 = 0 := by
              simp [rg10, rg8, rg6, rg3,
                setReg_ne _ (by decide : (0 : Fin 8) ≠ 1),
                setReg_ne _ (by decide : (0 : Fin 8) ≠ 5),
                setReg_ne _ (by decide : (0 : Fin 8) ≠ 3),
                setReg_ne _ (by decide : (0 : Fin 8) ≠ 2)]
            have hrg10_1 : rg10 1 = st.qbuf.length + 1 := setReg_same _ _ _
            simp [wk11, hrg10_0, hrg10_1]
          have t13 : runAlgMachineSteps M' A 14 stH =
              { stH with
                pc := slotBase (st.pc + 1), regs := rg10, work := wk11,
                qbuf := st.qbuf ++ [st.regs r] } := by
            have hrg10_4 : rg10 4 = st.regs r := by
              simp [rg10, rg8, rg6, rg3, rg1,
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 1),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 5),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 3),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 2),
                setReg_ne _ (by decide : (4 : Fin 8) ≠ 0)]
            have t12 : runAlgMachineSteps M' A 13 stH =
                { stH with
                  pc := slotBase st.pc + 10 + 13, regs := rg10, work := wk11,
                  qbuf := st.qbuf ++ [st.regs r] } := by
              rw [runAlgMachineSteps_succ_right, t11]
              rw [step_pushQuery M' A _ 4 (by simp [hnoneH]) hb12]; dsimp only
              rw [hrg10_4, hstH, hm.qbuf_eq]
            rw [runAlgMachineSteps_succ_right, t12]
            exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hnoneH]) hb13
          rw [t13, hstH]; simp only [stepAlgMachine, hhalted, hcode]
          exact
            { pc_eq := fun _ => rfl
              regs_eq := fun r' => by
                dsimp only [wk11, wk9]
                rw [setWork_ne (by omega : 0 ≠ 2 + r'.1),
                  setWork_ne (by omega : 2 * st.qbuf.length + 11 ≠ 2 + r'.1), hwkHr r']
              input_eq := hm.input_eq, witness_eq := hm.witness_eq, qbuf_eq := rfl,
              halted_eq := by rw [hm.halted_eq, hhalted]
              work_qlen := by simp [wk11, setWork]
              work_rem := by
                dsimp only [wk11, wk9]
                rw [setWork_ne (by omega : 0 ≠ 1),
                  setWork_ne (by omega : 2 * st.qbuf.length + 11 ≠ 1), hwkH1]
              work_qbuf := fun i hi => by
                simp only [List.length_append, List.length_singleton] at hi
                dsimp only [wk11, wk9]
                by_cases hlt : i < st.qbuf.length
                · rw [setWork_ne (by omega : 0 ≠ 2 * i + 11),
                    setWork_ne (by omega : 2 * st.qbuf.length + 11 ≠ 2 * i + 11),
                    hwkHq i hlt, list_getD_append_lt _ _ hlt]
                · have heq : i = st.qbuf.length := by omega
                  subst heq
                  rw [setWork_ne (by omega : 0 ≠ 2 * st.qbuf.length + 11),
                    setWork_eq, list_getD_append_self]
              work_tape := fun a => by
                dsimp only [wk11, wk9]
                rw [setWork_ne (by omega : 0 ≠ 2 * a + 10),
                  setWork_ne (by omega : 2 * st.qbuf.length + 11 ≠ 2 * a + 10), hwkHt a] }
      | queryOracle dst =>
          have hb8 := hbody _ 8 (by simp) rfl
          have hb18 := hbody _ 18 (by simp) rfl
          have hb19 := hbody _ 19 (by simp) rfl
          have hb20 := hbody _ 20 (by simp) rfl
          have hb21 := hbody _ 21 (by simp) rfl
          have hb22 := hbody _ 22 (by simp) rfl
          have hb23 := hbody _ 23 (by simp) rfl
          have hb24 := hbody _ 24 (by simp) rfl
          let s8 := runAlgMachineSteps M' A 8 stH
          obtain ⟨hs8_pc, hs8_0, hs8_1, hs8_2, hs8_3, hs8_4, hs8_5, hs8_6,
              hs8_in, hs8_wit, hs8_q, hs8_wk, hs8_h⟩ :=
            filterBoolQueryMachine_queryOracle_init M c_t k_t st.pc dst stH A st.qbuf.length
              hcode (by rw [hstH]) hnoneH (by rw [hstH]; exact hwkH0)
          have hloop := filterBoolQueryMachine_queryLoop M c_t k_t st.pc st.qbuf.length
            (algPrime st.qbuf.length) dst st.qbuf stH A hcode st.qbuf.length 0 1 s8 (by omega)
            hs8_pc hs8_0 hs8_1 hs8_2 hs8_3 hs8_4 hs8_5 hs8_6
            hs8_in hs8_wit (by rw [hs8_q, hstH, hm.qbuf_eq]) hs8_wk hs8_h
            (fun j hj => by rw [hstH]; exact hwkHq j hj)
          rcases hloop with ⟨δ, hδ, isBool', hpcL, _, h1L, _, h3L, h4L, _, _, hinL,
            hwitL, hqL, hwkL, hhL, hboolIff⟩
          set stL := runAlgMachineSteps M' A δ s8
          have hs18 : stepAlgMachine M' A stL = { stL with pc := slotBase st.pc + 10 + 18 } := by
            rw [step_jeq_true M' A stL 3 1 (slotBase st.pc + 10 + 18) hhL
              (by rw [hpcL]; exact hb8) (by rw [h3L, h1L])]
          let st18 := stepAlgMachine M' A stL
          have hs19 : stepAlgMachine M' A st18 =
              { stL with
                pc := slotBase st.pc + 10 + 19,
                regs := setReg stL.regs 7 (A st.qbuf.length (qbufToPoint st.qbuf)).val } := by
            dsimp only [st18]; rw [hs18]; rw [step_queryOracle M' A _ 7 (by simp [hhL]) hb18, hqL]
          let st19 := stepAlgMachine M' A st18
          have hqbufBool : isBool' ≠ 0 ↔
              (List.finRange st.qbuf.length).all
                (fun i => decide (qbufToPoint st.qbuf i = 0 ∨ qbufToPoint st.qbuf i = 1)) = true := by
            rw [hboolIff]
            simp only [ne_eq, Nat.one_ne_zero, not_false_eq_true, true_and,
              List.all_eq_true, List.mem_finRange, forall_true_left, decide_eq_true_eq]
            have _instNZ : NeZero (algPrime st.qbuf.length) :=
              ⟨Nat.ne_of_gt (algPrime_pos st.qbuf.length)⟩
            have _inst1 : Fact (1 < algPrime st.qbuf.length) :=
              ⟨Nat.lt_of_lt_of_le (by decide) (algPrime_two_le st.qbuf.length)⟩
            constructor
            · intro h i
              have hi := h i.1 (Nat.zero_le _) i.2
              simp only [List.getD, List.getElem?_eq_getElem i.2, Option.getD_some] at hi
              rcases hi with h0 | h1
              · left; apply ZMod.val_injective; simp [qbufToPoint, ZMod.val_natCast, h0]
              · right; apply ZMod.val_injective; simp [qbufToPoint, ZMod.val_natCast, h1, ZMod.val_one]
            · intro h j _ hj
              have hj' := h ⟨j, hj⟩
              simp only [List.getD, List.getElem?_eq_getElem hj, Option.getD_some]
              rcases hj' with h0 | h1
              · left; have hv := congrArg ZMod.val h0
                simpa [qbufToPoint, ZMod.val_natCast] using hv
              · right; have hv := congrArg ZMod.val h1
                simpa [qbufToPoint, ZMod.val_natCast, ZMod.val_one] using hv
          by_cases his0 : isBool' = 0
          · have hnotBool : ((List.finRange st.qbuf.length).all
                (fun i => decide (qbufToPoint st.qbuf i = 0 ∨ qbufToPoint st.qbuf i = 1))) = false :=
              Bool.eq_false_iff.mpr (fun ht => (hqbufBool.mpr ht) his0)
            have hs21 : stepAlgMachine M' A st19 =
                { stL with
                  pc := slotBase st.pc + 10 + 21,
                  regs := setReg stL.regs 7 (A st.qbuf.length (qbufToPoint st.qbuf)).val } := by
              dsimp only [st19]; rw [hs19]
              exact step_jz_true M' A _ 4 (slotBase st.pc + 10 + 21) (by simp [hhL]) hb19
                (by dsimp only; rw [setReg_ne _ (by decide : (4 : Fin 8) ≠ 7), h4L, his0])
            let st21 := stepAlgMachine M' A st19
            have hs22 : stepAlgMachine M' A st21 =
                { stL with pc := slotBase st.pc + 10 + 22, regs := setReg stL.regs 7 0 } := by
              dsimp only [st21]; rw [hs21]; rw [step_loadConst M' A _ 7 0 (by simp [hhL]) hb21, setReg_setReg]
            let st22 := stepAlgMachine M' A st21
            have hs23 : stepAlgMachine M' A st22 =
                { stL with
                  pc := slotBase st.pc + 10 + 23,
                  regs := setReg (setReg stL.regs 7 0) 0 (2 + dst.1) } := by
              dsimp only [st22]; rw [hs22]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hhL]) hb22
            let st23 := stepAlgMachine M' A st22
            have hs24 : stepAlgMachine M' A st23 =
                { stL with
                  pc := slotBase st.pc + 10 + 24,
                  regs := setReg (setReg stL.regs 7 0) 0 (2 + dst.1),
                  work := setWork stL.work (2 + dst.1) 0 } := by
              dsimp only [st23]; rw [hs23]; rw [step_storeWork M' A _ 0 7 (by simp [hhL]) hb23]
              simp [setReg_ne _ (by decide : (7 : Fin 8) ≠ 0)]
            let st24 := stepAlgMachine M' A st23
            have hsNext : stepAlgMachine M' A st24 =
                { stL with
                  pc := slotBase (st.pc + 1),
                  regs := setReg (setReg stL.regs 7 0) 0 (2 + dst.1),
                  work := setWork stL.work (2 + dst.1) 0 } := by
              dsimp only [st24]; rw [hs24]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hhL]) hb24
            refine ⟨7 + (8 + δ + 7), by omega, ?_⟩
            have hrun : runAlgMachineSteps M' A (7 + (8 + δ + 7)) st' = stepAlgMachine M' A st24 := by
              rw [runAlgMachineSteps_add, runAlgMachineSteps_add, runAlgMachineSteps_add]
              rw [show (7 : Nat) = 6 + 1 from rfl,
                runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right,
                runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right,
                runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right,
                runAlgMachineSteps_succ_right]
              dsimp only [runAlgMachineSteps, st24, st23, st22, st21, st19, st18]
              rfl
            rw [hrun, hsNext]; simp only [stepAlgMachine, hhalted, hcode]
            have _instNZ : NeZero (algPrime st.qbuf.length) :=
              ⟨Nat.ne_of_gt (algPrime_pos st.qbuf.length)⟩
            have hans : (boolOracleAsAlg O st.qbuf.length (qbufToPoint st.qbuf)).val = 0 := by
              unfold boolOracleAsAlg
              split_ifs with hif
              · exact False.elim ((hqbufBool.mpr (by simpa using hif)) his0)
              · simp
            rw [hans]
            have hsr := storeReg_preserves st wkH rem dst 0 hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
            rcases hsr with ⟨h1, h2, h3, h4, h5⟩
            exact
              { pc_eq := fun _ => rfl, regs_eq := fun r => by rw [hwkL, hstH]; exact h1 r,
                input_eq := by rw [hinL, hstH, hm.input_eq],
                witness_eq := by rw [hwitL, hstH, hm.witness_eq],
                qbuf_eq := hqL, halted_eq := by rw [hhL],
                work_qlen := by rw [hwkL, hstH]; exact h2,
                work_rem := by rw [hwkL, hstH]; exact h3,
                work_qbuf := fun i hi => by rw [hwkL, hstH]; exact h4 i hi,
                work_tape := fun a => by rw [hwkL, hstH]; exact h5 a }
          · have hbool : ((List.finRange st.qbuf.length).all
                (fun i => decide (qbufToPoint st.qbuf i = 0 ∨ qbufToPoint st.qbuf i = 1))) = true :=
              hqbufBool.mp his0
            let ans := (A st.qbuf.length (qbufToPoint st.qbuf)).val
            have hs20 : stepAlgMachine M' A st19 =
                { stL with pc := slotBase st.pc + 10 + 20, regs := setReg stL.regs 7 ans } := by
              dsimp only [st19]; rw [hs19]
              exact step_jz_false M' A _ 4 (slotBase st.pc + 10 + 21) (by simp [hhL]) hb19
                (by dsimp only; rw [setReg_ne _ (by decide : (4 : Fin 8) ≠ 7), h4L]; exact his0)
            let st20 := stepAlgMachine M' A st19
            have hs22 : stepAlgMachine M' A st20 =
                { stL with pc := slotBase st.pc + 10 + 22, regs := setReg stL.regs 7 ans } := by
              dsimp only [st20]; rw [hs20]; exact step_jmp M' A _ (slotBase st.pc + 10 + 22) (by simp [hhL]) hb20
            let st22 := stepAlgMachine M' A st20
            have hs23 : stepAlgMachine M' A st22 =
                { stL with
                  pc := slotBase st.pc + 10 + 23,
                  regs := setReg (setReg stL.regs 7 ans) 0 (2 + dst.1) } := by
              dsimp only [st22]; rw [hs22]; exact step_loadConst M' A _ 0 (2 + dst.1) (by simp [hhL]) hb22
            let st23 := stepAlgMachine M' A st22
            have hs24 : stepAlgMachine M' A st23 =
                { stL with
                  pc := slotBase st.pc + 10 + 24,
                  regs := setReg (setReg stL.regs 7 ans) 0 (2 + dst.1),
                  work := setWork stL.work (2 + dst.1) ans } := by
              dsimp only [st23]; rw [hs23]; rw [step_storeWork M' A _ 0 7 (by simp [hhL]) hb23]
              simp [setReg_ne _ (by decide : (7 : Fin 8) ≠ 0)]
            let st24 := stepAlgMachine M' A st23
            have hsNext : stepAlgMachine M' A st24 =
                { stL with
                  pc := slotBase (st.pc + 1),
                  regs := setReg (setReg stL.regs 7 ans) 0 (2 + dst.1),
                  work := setWork stL.work (2 + dst.1) ans } := by
              dsimp only [st24]; rw [hs24]; exact step_jmp M' A _ (slotBase (st.pc + 1)) (by simp [hhL]) hb24
            refine ⟨7 + (8 + δ + 7), by omega, ?_⟩
            have hrun : runAlgMachineSteps M' A (7 + (8 + δ + 7)) st' = stepAlgMachine M' A st24 := by
              rw [runAlgMachineSteps_add, runAlgMachineSteps_add, runAlgMachineSteps_add]
              rw [show (7 : Nat) = 6 + 1 from rfl,
                runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right,
                runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right,
                runAlgMachineSteps_succ_right, runAlgMachineSteps_succ_right,
                runAlgMachineSteps_succ_right]
              dsimp only [runAlgMachineSteps, st24, st23, st22, st20, st19, st18]
              rfl
            rw [hrun, hsNext]; simp only [stepAlgMachine, hhalted, hcode]
            have hallPt : ∀ i : Fin st.qbuf.length,
                qbufToPoint st.qbuf i = 0 ∨ qbufToPoint st.qbuf i = 1 := fun i => by
              simpa using (List.all_eq_true.mp hbool) i (List.mem_finRange i)
            let bv : Fin st.qbuf.length → Bool := fun i => decide (qbufToPoint st.qbuf i = 1)
            have hptbv : qbufToPoint st.qbuf = boolVec (algPrime st.qbuf.length) bv := by
              funext i
              rcases hallPt i with h0 | h1
              · have hne : (1 : ZMod (algPrime st.qbuf.length)) ≠ 0 :=
                  zmod_one_ne_zero (algPrime_two_le st.qbuf.length)
                simp [bv, boolVec, boolToZMod, h0, hne.symm]
              · simp [bv, boolVec, boolToZMod, h1]
            have hans : ans = (boolOracleAsAlg O st.qbuf.length (qbufToPoint st.qbuf)).val := by
              have hAbv : A st.qbuf.length (qbufToPoint st.qbuf) =
                  boolToZMod (algPrime st.qbuf.length) (O st.qbuf.length bv) := by
                rw [hAO, hptbv]; exact affineExt_agrees_on_boolean_cube O st.qbuf.length bv
              have hObv : boolOracleAsAlg O st.qbuf.length (qbufToPoint st.qbuf) =
                  boolToZMod (algPrime st.qbuf.length) (O st.qbuf.length bv) := by
                unfold boolOracleAsAlg
                split_ifs
                rfl
              simp only [ans]; rw [hAbv, hObv]
            rw [hans]
            have hsr := storeReg_preserves st wkH rem dst
              (boolOracleAsAlg O st.qbuf.length (qbufToPoint st.qbuf)).val
              hm hwkH0 hwkH1 hwkHq hwkHt hwkHr
            rcases hsr with ⟨h1, h2, h3, h4, h5⟩
            exact
              { pc_eq := fun _ => rfl, regs_eq := fun r => by rw [hwkL, hstH]; exact h1 r,
                input_eq := by rw [hinL, hstH, hm.input_eq],
                witness_eq := by rw [hwitL, hstH, hm.witness_eq],
                qbuf_eq := hqL, halted_eq := by rw [hhL],
                work_qlen := by rw [hwkL, hstH]; exact h2,
                work_rem := by rw [hwkL, hstH]; exact h3,
                work_qbuf := fun i hi => by rw [hwkL, hstH]; exact h4 i hi,
                work_tape := fun a => by rw [hwkL, hstH]; exact h5 a }

private theorem stepAlgMachine_qbuf_le (M : AlgOracleMachine) (Õ : AlgOracle) (st : AlgMachState) :
    (stepAlgMachine M Õ st).qbuf.length ≤ st.qbuf.length + 1 := by
  cases h : st.halted with
  | some _ => simp [stepAlgMachine, h]
  | none =>
      cases hc : M.code[st.pc]? with
      | none => simp [stepAlgMachine, h, hc]
      | some instr => cases instr <;> simp [stepAlgMachine, h, hc]

/-- Clock step-bound polynomial `c' * (n + 2) ^ k'` covering preamble + quadratic simulation
+ zero-budget shutdown. -/
def filterClockCoef (c_t k_t : Nat) : Nat :=
  10 * (c_t * c_t) + 38 * c_t + 4 * k_t + 20

/-- Clock exponent `2 * k_t` in `filterBoolQueryMachine`. -/
def filterClockExp (k_t : Nat) : Nat :=
  2 * k_t

private theorem filterClockBound_ge (c_t k_t n : Nat) :
    let T := c_t * (n + 2) ^ k_t
    12 + 4 * k_t + T * (10 * T + 38) + 5 ≤
      filterClockCoef c_t k_t * (n + 2) ^ filterClockExp k_t := by
  dsimp only [filterClockCoef, filterClockExp]
  have h1 : 1 ≤ (n + 2) ^ (2 * k_t) := Nat.one_le_pow _ _ (by omega)
  have hpow : (n + 2) ^ k_t ≤ (n + 2) ^ (2 * k_t) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsq : (n + 2) ^ k_t * (n + 2) ^ k_t = (n + 2) ^ (2 * k_t) := by
    rw [← Nat.pow_add, show k_t + k_t = 2 * k_t by omega]
  calc 12 + 4 * k_t + c_t * (n + 2) ^ k_t * (10 * (c_t * (n + 2) ^ k_t) + 38) + 5
      = 10 * (c_t * c_t) * ((n + 2) ^ k_t * (n + 2) ^ k_t) +
          38 * c_t * (n + 2) ^ k_t + (4 * k_t + 17) := by ring
    _ ≤ 10 * (c_t * c_t) * (n + 2) ^ (2 * k_t) + 38 * c_t * (n + 2) ^ (2 * k_t) +
          (4 * k_t + 20) * (n + 2) ^ (2 * k_t) := by
        rw [hsq]
        have h2 : 38 * c_t * (n + 2) ^ k_t ≤ 38 * c_t * (n + 2) ^ (2 * k_t) :=
          Nat.mul_le_mul_left _ hpow
        have h3 : 4 * k_t + 17 ≤ (4 * k_t + 20) * (n + 2) ^ (2 * k_t) := by
          calc 4 * k_t + 17 ≤ 4 * k_t + 20 := by omega
            _ = (4 * k_t + 20) * 1 := by ring
            _ ≤ (4 * k_t + 20) * (n + 2) ^ (2 * k_t) := Nat.mul_le_mul_left _ h1
        omega
    _ = (10 * (c_t * c_t) + 38 * c_t + 4 * k_t + 20) * (n + 2) ^ (2 * k_t) := by ring

private theorem filterBoolQueryMachine_sim_aux (M : AlgOracleMachine) (c_t k_t : Nat)
    {A : AlgOracle} (hA : IsAffineOracle A) (x w : List Bool) :
    let T := c_t * (x.length + 2) ^ k_t
    let M' := filterBoolQueryMachine M c_t k_t
    let O := extractBoolOracle A
    ∃ δ : Nat, 12 + 4 * k_t + δ + 5 ≤
        filterClockCoef c_t k_t * (x.length + 2) ^ filterClockExp k_t ∧
      ((runAlgMachineSteps M (boolOracleAsAlg O) T (initAlgState x w)).halted = none →
        ClockedBoolSimMatch 0
          (runAlgMachineSteps M (boolOracleAsAlg O) T (initAlgState x w))
          (runAlgMachineSteps M' A (12 + 4 * k_t + δ) (initAlgState x w))) ∧
      (∀ b : Bool,
        (runAlgMachineSteps M (boolOracleAsAlg O) T (initAlgState x w)).halted = some b →
        (runAlgMachineSteps M' A (12 + 4 * k_t + δ) (initAlgState x w)).halted = some b) := by
  intro T M' O
  have hpre := filterBoolQueryMachine_preamble_ok M c_t k_t A x w
  have hsim : ∀ (t Q : Nat) (st st' : AlgMachState),
      st.qbuf.length ≤ Q →
      ClockedBoolSimMatch t st st' →
      ∃ δ ≤ t * (10 * (Q + t) + 38),
        (st.halted = none →
          (runAlgMachineSteps M (boolOracleAsAlg O) t st).halted = none →
          ClockedBoolSimMatch 0
            (runAlgMachineSteps M (boolOracleAsAlg O) t st)
            (runAlgMachineSteps M' A δ st')) ∧
        (∀ b : Bool,
          (runAlgMachineSteps M (boolOracleAsAlg O) t st).halted = some b →
          (runAlgMachineSteps M' A δ st').halted = some b) := by
    intro t
    induction t with
    | zero =>
        intro Q st st' _ hm
        refine ⟨0, by omega, fun _ _ => hm, fun b hb => ?_⟩
        simp only [runAlgMachineSteps] at hb ⊢
        rw [hm.halted_eq]; exact hb
    | succ t ih =>
        intro Q st st' hQ hm
        cases hsh : st.halted with
        | some b0 =>
            refine ⟨0, by omega, ?_, fun b hb => ?_⟩
            · intro h; cases h
            · have hfin := runAlgMachineSteps_of_halted M (boolOracleAsAlg O) (t + 1) hsh
              rw [hfin] at hb
              rw [hsh] at hb
              have heq : b0 = b := Option.some.inj hb
              subst heq
              simp only [runAlgMachineSteps]
              rw [hm.halted_eq]; exact hsh
        | none =>
            by_cases hpc : st.pc < M.code.length
            · have hs := filterBoolQueryMachine_step_sim M c_t k_t t hA st st' hm hsh hpc
              rcases hs with ⟨δ₁, hδ₁, hm₁⟩
              have hQ' : (stepAlgMachine M (boolOracleAsAlg O) st).qbuf.length ≤ Q + 1 :=
                le_trans (stepAlgMachine_qbuf_le M _ st) (by omega)
              have hrec := ih (Q + 1) _ _ hQ' hm₁
              rcases hrec with ⟨δ₂, hδ₂, hnone, hsome⟩
              refine ⟨δ₁ + δ₂, ?_, ?_, fun b hb => ?_⟩
              · calc δ₁ + δ₂ ≤ (10 * Q + 38) + t * (10 * (Q + 1 + t) + 38) := by omega
                  _ ≤ (t + 1) * (10 * (Q + (t + 1)) + 38) := by nlinarith
              · intro _ hrem
                rw [runAlgMachineSteps_add M' A δ₁ δ₂ st']
                cases hsh₁ : (stepAlgMachine M (boolOracleAsAlg O) st).halted with
                | some b1 =>
                    exfalso
                    have hf := runAlgMachineSteps_of_halted M (boolOracleAsAlg O) t hsh₁
                    change (runAlgMachineSteps M (boolOracleAsAlg O) t
                      (stepAlgMachine M (boolOracleAsAlg O) st)).halted = none at hrem
                    rw [hf] at hrem; simp [hsh₁] at hrem
                | none => exact hnone hsh₁ hrem
              · rw [runAlgMachineSteps_add M' A δ₁ δ₂ st']
                exact hsome b hb
            · have hge : M.code.length ≤ st.pc := Nat.le_of_not_lt hpc
              have hnoneM : M.code[st.pc]? = none := List.getElem?_eq_none hge
              have hnoneC : M'.code[st'.pc]? = none := by
                rw [hm.pc_eq hsh]
                apply List.getElem?_eq_none
                rw [filterBoolQueryMachine_code_length]
                simp only [slotBase]
                have : M.code.length * boolSimStride ≤ st.pc * boolSimStride :=
                  Nat.mul_le_mul_right boolSimStride hge
                omega
              have hs1 : (stepAlgMachine M (boolOracleAsAlg O) st).halted = some false := by
                simp [stepAlgMachine, hsh, hnoneM]
              have hs1' : (runAlgMachineSteps M (boolOracleAsAlg O) (t + 1) st).halted =
                  some false := by
                rw [runAlgMachineSteps, runAlgMachineSteps_of_halted M (boolOracleAsAlg O) t hs1, hs1]
              have hs2 : (stepAlgMachine M' A st').halted = some false := by
                have hh' : st'.halted = none := by rw [hm.halted_eq, hsh]
                simp [stepAlgMachine, hh', hnoneC]
              refine ⟨1, by have : 1 ≤ t + 1 := Nat.succ_pos t; nlinarith, ?_, fun b hb => ?_⟩
              · intro _ hrem; rw [hs1'] at hrem; cases hrem
              · rw [hs1'] at hb
                have heq : false = b := Option.some.inj hb
                subst heq
                exact hs2
  rcases hsim T 0 (initAlgState x w)
    (runAlgMachineSteps M' A (12 + 4 * k_t) (initAlgState x w))
    (by simp [initAlgState]) hpre with ⟨δ, hδ, hnone, hsome⟩
  simp only [Nat.zero_add] at hδ
  have hle : 12 + 4 * k_t + δ + 5 ≤ filterClockCoef c_t k_t * (x.length + 2) ^ filterClockExp k_t := by
    have hb := filterClockBound_ge c_t k_t x.length
    change 12 + 4 * k_t + T * (10 * T + 38) + 5 ≤ _ at hb
    omega
  refine ⟨δ, hle, fun hrem => ?_, fun b hb => ?_⟩
  · rw [runAlgMachineSteps_add]; exact hnone rfl hrem
  · rw [runAlgMachineSteps_add]; exact hsome b hb

/-- **Exact Clocked Simulation Equivalence (`filterBoolQueryMachine_halted_iff`):**
Running `M` with `boolOracleAsAlg (extractBoolOracle A)` for `T = c_t * (|x| + 2)^k_t` steps
halts with `some true` iff running `filterBoolQueryMachine M c_t k_t` with `A` for
`filterClockCoef c_t k_t * (|x| + 2) ^ filterClockExp k_t` steps halts with `some true`. -/
theorem filterBoolQueryMachine_halted_iff (M : AlgOracleMachine) (c_t k_t : Nat)
    {A : AlgOracle} (hA : IsAffineOracle A) (x w : List Bool) :
    let T := c_t * (x.length + 2) ^ k_t
    let T' := filterClockCoef c_t k_t * (x.length + 2) ^ filterClockExp k_t
    (runAlgMachineSteps M (boolOracleAsAlg (extractBoolOracle A)) T
      (initAlgState x w)).halted = some true ↔
    (runAlgMachineSteps (filterBoolQueryMachine M c_t k_t) A T'
      (initAlgState x w)).halted = some true := by
  intro T T'
  set M' := filterBoolQueryMachine M c_t k_t
  set O := extractBoolOracle A
  rcases filterBoolQueryMachine_sim_aux M c_t k_t hA x w with ⟨δ, hle, hnone, hsome⟩
  constructor
  · intro htrue
    exact runAlgMachineSteps_halted_mono (by omega : 12 + 4 * k_t + δ ≤ T') (hsome true htrue)
  · intro htrue'
    cases hfin : (runAlgMachineSteps M (boolOracleAsAlg O) T (initAlgState x w)).halted with
    | some b =>
        cases b with
        | true => rfl
        | false =>
            have hF2 := runAlgMachineSteps_halted_mono (by omega : 12 + 4 * k_t + δ ≤ T') (hsome false hfin)
            rw [hF2] at htrue'; cases htrue'
    | none =>
        have hm0 := hnone hfin
        set stT := runAlgMachineSteps M (boolOracleAsAlg O) T (initAlgState x w)
        set stT' := runAlgMachineSteps M' A (12 + 4 * k_t + δ) (initAlgState x w)
        by_cases hlt : stT.pc < M.code.length
        · have hF0 : (runAlgMachineSteps M' A 5 stT').halted = some false :=
            filterBoolQueryMachine_zero_budget_halts M c_t k_t A stT stT' hm0 hfin hlt
          have hF1 : (runAlgMachineSteps M' A (12 + 4 * k_t + δ + 5)
              (initAlgState x w)).halted = some false := by
            rw [runAlgMachineSteps_add]; exact hF0
          have hF2 := runAlgMachineSteps_halted_mono hle hF1
          rw [hF2] at htrue'; cases htrue'
        · have hge : M.code.length ≤ stT.pc := Nat.le_of_not_lt hlt
          have hnoneC : M'.code[stT'.pc]? = none := by
            rw [hm0.pc_eq hfin]
            apply List.getElem?_eq_none
            rw [filterBoolQueryMachine_code_length]
            simp only [slotBase]
            have : M.code.length * boolSimStride ≤ stT.pc * boolSimStride :=
              Nat.mul_le_mul_right boolSimStride hge
            omega
          have hF0 : (stepAlgMachine M' A stT').halted = some false := by
            have hh' : stT'.halted = none := by rw [hm0.halted_eq, hfin]
            simp [stepAlgMachine, hh', hnoneC]
          have hF1 : (runAlgMachineSteps M' A (12 + 4 * k_t + δ + 1)
              (initAlgState x w)).halted = some false := by
            rw [runAlgMachineSteps_add]; exact hF0
          have hF2 := runAlgMachineSteps_halted_mono (by omega : 12 + 4 * k_t + δ + 1 ≤ T') hF1
          rw [hF2] at htrue'; cases htrue'

/-- **Exact Deterministic Halting Transfer (`filterBoolQueryMachine_run_eq`):**
For deterministic deciders `M` that halt with `some b` within `T = c_t * (|x| + 2)^k_t`
steps over `boolOracleAsAlg O`, `filterBoolQueryMachine M c_t k_t` halts with `some b`
within `filterClockCoef c_t k_t * (|x| + 2)^filterClockExp k_t` steps over any affine
extension `A` (`IsAffineOracle A`, `O = extractBoolOracle A`). -/
theorem filterBoolQueryMachine_run_eq (M : AlgOracleMachine) (c_t k_t : Nat)
    {A : AlgOracle} (hA : IsAffineOracle A) (x : List Bool) (b : Bool)
    (hrun : runAlgMachine M (boolOracleAsAlg (extractBoolOracle A)) x
      (c_t * (x.length + 2) ^ k_t) = some b) :
    runAlgMachine (filterBoolQueryMachine M c_t k_t) A x
      (filterClockCoef c_t k_t * (x.length + 2) ^ filterClockExp k_t) = some b := by
  rcases filterBoolQueryMachine_sim_aux M c_t k_t hA x [] with ⟨δ, hle, _, hsome⟩
  have hle' : 12 + 4 * k_t + δ ≤ filterClockCoef c_t k_t * (x.length + 2) ^ filterClockExp k_t := by omega
  exact runAlgMachineSteps_halted_mono hle' (hsome b hrun)

/-- **Boolean-Query Polynomial Time Embeds into Symmetric Affine `P^A` (`inAlgP_bool_subseteq_inSymP`):**
Every language in `P^O` (`InAlgP (boolOracleAsAlg O) L`) belongs to `P^A` (`InSymP A L`)
for any affine extension `A` (`IsAffineOracle A`) with `O = extractBoolOracle A`. -/
theorem inAlgP_bool_subseteq_inSymP {A : AlgOracle} (hA : IsAffineOracle A)
    {L : List Bool → Bool} (h : InAlgP (boolOracleAsAlg (extractBoolOracle A)) L) :
    InSymP A L := by
  rcases h with ⟨M, c, k, hM⟩
  exact ⟨filterBoolQueryMachine M c k, filterClockCoef c k, filterClockExp k,
    fun x => filterBoolQueryMachine_run_eq M c k hA x (L x) (hM x)⟩

/-- **Boolean-Query `NP^O` Embeds into Symmetric Affine `NP^A` (`inAlgNP_subseteq_inSymNP`):**
Every language in `NP^O` (`InAlgNP (extractBoolOracle A) L`) belongs to `NP^A` (`InSymNP A L`)
for any affine extension `A` (`IsAffineOracle A`). -/
theorem inAlgNP_subseteq_inSymNP {A : AlgOracle} (hA : IsAffineOracle A)
    {L : List Bool → Bool} (h : InAlgNP (extractBoolOracle A) L) :
    InSymNP A L := by
  rcases h with ⟨V, c_w, k_w, c_v, k_v, hV⟩
  refine ⟨filterBoolQueryMachine V c_v k_v, c_w, k_w,
    filterClockCoef c_v k_v, filterClockExp k_v, fun x => ?_⟩
  rw [hV x]
  exact ⟨fun ⟨w, hlen, hacc⟩ =>
      ⟨w, hlen, (filterBoolQueryMachine_halted_iff V c_v k_v hA x w).mp hacc⟩,
    fun ⟨w, hlen, hacc'⟩ =>
      ⟨w, hlen, (filterBoolQueryMachine_halted_iff V c_v k_v hA x w).mpr hacc'⟩⟩

/-- **Boolean-Query `coNP^O` Embeds into Symmetric Affine `coNP^A` (`inAlgCoNP_subseteq_inSymCoNP`):**
Every language in `coNP^O` (`InAlgCoNP (extractBoolOracle A) L`) belongs to `coNP^A`
(`InSymCoNP A L`) for any affine extension `A` (`IsAffineOracle A`). -/
theorem inAlgCoNP_subseteq_inSymCoNP {A : AlgOracle} (hA : IsAffineOracle A)
    {L : List Bool → Bool} (h : InAlgCoNP (extractBoolOracle A) L) :
    InSymCoNP A L :=
  inAlgNP_subseteq_inSymNP hA h

/-! ## Section 2: Full Symmetric Subsumption Theorem (`affine_relativization_subsumes_bgs_and_aw`) -/

/-- **Symmetric Affine Relativization Subsumes Classical BGS Relativization and AW
Algebrization (`affine_relativization_subsumes_bgs_and_aw`):**
Eliminates Aaronson–Wigderson's asymmetric two-oracle quantifier (`O` vs `Õ`) in favor of
single-oracle symmetric statements over `AffineOracles := {A | IsAffineOracle A}`:
1. **Unique Affine Extension:** `IsAffineOracle A ↔ A = affineExt (extractBoolOracle A)`.
2. **Concrete Boolean-to-Affine Embeddings:** For every affine oracle `A` with Boolean trace
   `O = extractBoolOracle A`, Boolean-oracle `P^O`, `NP^O`, `coNP^O`, and `P^O/poly` all
   embed into symmetric `P^A`, `NP^A`, `coNP^A`, and `P^A/poly`.
3. **Symmetric Inclusions Project to AW Algebrizing Inclusions:** Any symmetric affine
   inclusion `∀ A, IsAffineOracle A → InSymNP A L → D A L` projects onto the corresponding
   Aaronson–Wigderson inclusion `∀ O, InAlgNP O L → D (affineExt O) L`.
4. **Symmetric Separations Project to AW & BGS Separations:** Any symmetric affine
   separation with Boolean-querying witness (`InAlgNP`) gives an AW asymmetric separation,
   and any symmetric separation against `D` that contains `P/poly` (`InAlgPPoly`) yields a
   non-inclusion against Boolean `P^O/poly`.
5. **Why BGS Boolean Oracles Are Not Affine:** Any `boolOracleAsAlg O` that is `true` at
   some positive length fails `IsAffineOracle`. -/
theorem affine_relativization_subsumes_bgs_and_aw :
    (∀ A : AlgOracle, IsAffineOracle A ↔ A = affineExt (extractBoolOracle A)) ∧
    (∀ (A : AlgOracle) (L : List Bool → Bool), IsAffineOracle A →
      (InAlgP (boolOracleAsAlg (extractBoolOracle A)) L → InSymP A L) ∧
      (InAlgNP (extractBoolOracle A) L → InSymNP A L) ∧
      (InAlgCoNP (extractBoolOracle A) L → InSymCoNP A L) ∧
      (InAlgPPoly (boolOracleAsAlg (extractBoolOracle A)) L → InSymPPoly A L)) ∧
    (∀ (D : AlgOracle → (List Bool → Bool) → Prop),
      (∀ A, IsAffineOracle A → ∀ L, InSymNP A L → D A L) →
      (∀ O : BooleanOracle, ∀ L, InAlgNP O L → D (affineExt O) L)) ∧
    (∀ (D : AlgOracle → (List Bool → Bool) → Prop),
      (∃ (A : AlgOracle), IsAffineOracle A ∧
        ∃ L, InAlgNP (extractBoolOracle A) L ∧ ¬ D A L) →
      (∃ (O : BooleanOracle) (L : List Bool → Bool),
        InAlgNP O L ∧ ¬ D (affineExt O) L)) ∧
    (∀ (D : AlgOracle → (List Bool → Bool) → Prop),
      (∀ A, IsAffineOracle A → ∀ L,
        InAlgPPoly (boolOracleAsAlg (extractBoolOracle A)) L → D A L) →
      (∃ (A : AlgOracle), IsAffineOracle A ∧
        ∃ L, InSymNP A L ∧ ¬ D A L) →
      (∃ (A : AlgOracle), IsAffineOracle A ∧
        ∃ L, InSymNP A L ∧ ¬ InAlgPPoly (boolOracleAsAlg (extractBoolOracle A)) L)) ∧
    (∀ (O : BooleanOracle) (m : Nat) (b : Fin (m + 1) → Bool),
      O (m + 1) b = true → ¬ IsAffineOracle (boolOracleAsAlg O)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact affine_relativization_subsumes_bgs_and_aw_circuits.1
  · intro A L hA
    exact ⟨inAlgP_bool_subseteq_inSymP hA, inAlgNP_subseteq_inSymNP hA,
      inAlgCoNP_subseteq_inSymCoNP hA, inAlgPPoly_bool_subseteq_inSymPPoly hA⟩
  · intro D hSym O L hNP
    have hA : IsAffineOracle (affineExt O) := affineExt_isAffineOracle O
    have hExt : extractBoolOracle (affineExt O) = O := extractBoolOracle_affineExt O
    exact hSym (affineExt O) hA L (inAlgNP_subseteq_inSymNP hA (by rwa [hExt]))
  · intro D ⟨A, hA, L, hNP, hnD⟩
    refine ⟨extractBoolOracle A, L, hNP, ?_⟩
    rwa [← affineOracle_eq_affineExt hA]
  · intro D hPPoly ⟨A, hA, L, hNP, hnD⟩
    refine ⟨A, hA, L, hNP, fun hP => hnD (hPPoly A hA L hP)⟩
  · exact affine_relativization_subsumes_bgs_and_aw_circuits.2.2.2.2

end PNP.AffineOracleMachines

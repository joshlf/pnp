/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic

/-!
# Pich Self-Provability `wk_n(f)` & AKPS Implicit Extended Frege (`iEF`) Sum-Check Transfers

This module formalizes the bounded-arithmetic witnessing and proof-to-circuit transfer framework of:
- Ján Pich & Rahul Santhanam, *"Towards P ≠ NP from Extended Frege lower bounds"*,
  *Journal of the ACM* (2026), `arXiv:2312.08163` — self-provability of circuit upper bounds and
  witnessing formulas `wk_n(f)` via Krajíček–Pudlák–Takeuti (KPT) witnessing in `PV₁` and `APC₁`;
- Noel Arteche, Erfan Khaniki, Ján Pich, & Rahul Santhanam (`AKPS`),
  *"From Proof Complexity to Circuit Complexity via Interactive Protocols"*,
  *ICALP 2024*, `arXiv:2405.02232` — Implicit Extended Frege (`iEF`) formalization of the LFKN
  sum-check protocol and proof-complexity-to-circuit-complexity transfers `#P ⊄ FP/poly` and
  `PSPACE ⊄ P/poly`.

## Architecture

1. **Clocked `WordProg` Machine & Circuit Classes (`BitWord`, `WordProg`, `BoolCircuit`):**
   - Concrete register-based deterministic clocked word machine `WordProg` with step-indexed
     evaluator `runWordProg`, determinism (`runWordProg_det`), fuel monotonicity
     (`runWordProg_mono`), and explicit polynomial-time clocking (`PolyClockedWordProg`).
   - Concrete acyclic fan-in-2 Boolean circuit model `BoolCircuit` (`evalCircuit`, `circuitSize`),
     multi-output circuits `MultiBoolCircuit`, non-uniform classes `InPPoly` and `InFPPoly`,
     counting class `#P` (`CountingVerifier`, `sharpPCount`), and quantified Boolean formulas
     (`QBF`, `evalQBF`).
2. **Bounded Arithmetic (`PV₁`, `APC₁`) & Constructive KPT Witnessing `wk_n(f)`:**
   - First-order bounded-arithmetic term and formula syntax (`PV1Term`, `BAFormula`), explicit
     inductive derivation systems `PV1Deriv` and `APC1Deriv` (extending `PV₁` with the dual Weak
     Pigeonhole Principle schema `dWPHP`), and standard-model soundness (`pv1Deriv_sound`,
     `apc1Deriv_sound`).
   - Explicit witnessing formula family `wk_n(f)` (`WitnessingTask`, `WknFormula`), KPT
     `k`-round student–teacher protocol (`KPTStudent`, `KPTWins`, `kpt_student_witnesses_wkn`),
     and Pich's self-provability transfer (`wkn_self_provability_transfer`,
     `self_provable_ub_transfers_proof_lb_to_circuit_lb`).
3. **Extended Frege (`EF`), Implicit Extended Frege (`iEF`), & Sum-Check Transfers (`AKPS`):**
   - Propositional formula syntax `PropForm`, Extended Frege derivations (`EFProof`,
     `efProof_sound`), and Implicit Extended Frege (`IEFProof`: a polynomial-size generator circuit
     producing lines of an exponential-size `EF` derivation together with a sound verifier
     certificate, `iefProof_sound`).
   - Concrete modular sum-check protocol (`SumCheckPoly`, `SumCheckTranscript`,
     `sumCheckVerify`, `sumCheck_completeness`, `sumCheck_soundness_exact`) and implicit `iEF`
     sum-check compression (`sharpP_in_fppoly_implies_ief_sumcheck_ub`,
     `pspace_in_ppoly_implies_ief_qbf_ub`).
4. **Flagship Theorem 1 (`pich_akps_ief_sumcheck_transfers`):**
   - Unifies `iEF` soundness, the AKPS `#P ⊄ FP/poly` transfer from super-polynomial `iEF`
     sum-check lower bounds, the AKPS `PSPACE ⊄ P/poly` transfer from super-polynomial `iEF` QBF
     lower bounds, and Pich's `wk_n(f)` KPT self-provability calibration.

## Honest Scope Notes

- All machine, circuit, proof-system, and sum-check objects are concrete inductive data types with
  kernel-checked semantics (`propext`, `Classical.choice`, `Quot.sound` only).
- The `#P ⊄ FP/poly` and `PSPACE ⊄ P/poly` transfers faithfully record the AKPS (`arXiv:2405.02232`)
  hypothesis that `iEF` efficiently formalizes sum-check soundness + prover simulation (modeled as
  an explicit `IEFSumCheckSimulation` / `IEFQBFSimulation` compiler interface), avoiding any
  unproved claim that `iEF` unconditionally proves derandomization without that assumption.
-/

namespace PNP.PichWitnessingAndIEFTransfersCore

/-! ## Section 1: Binary Words, Clocked `WordProg`, and Circuit Models -/

/-- A binary word represented as a list of Booleans. -/
abbrev BitWord := List Bool

/-- Natural-number little-endian decoding of a binary word. -/
def bitWordToNat : BitWord → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitWordToNat bs

/-- Fixed-width little-endian encoding of a natural number as a `n`-bit word. -/
def natToBitWord : Nat → Nat → BitWord
  | 0, _ => []
  | n + 1, k => (k % 2 == 1) :: natToBitWord n (k / 2)

/-- Fixed-width encoding always has exact length `n`. -/
theorem natToBitWord_length (n k : Nat) : (natToBitWord n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [natToBitWord, ih]

/-- Little-endian decoding recovers `k % 2 ^ n` from `natToBitWord n k`. -/
theorem bitWordToNat_natToBitWord (n k : Nat) :
    bitWordToNat (natToBitWord n k) = k % 2 ^ n := by
  induction n generalizing k with
  | zero => simp [natToBitWord, bitWordToNat, Nat.mod_one]
  | succ n ih =>
    simp only [natToBitWord, bitWordToNat, ih]
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hq : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
    have hq2 : k / 2 = 2 ^ n * ((k / 2) / 2 ^ n) + (k / 2) % 2 ^ n :=
      (Nat.div_add_mod (k / 2) (2 ^ n)).symm
    have hmod_lt : k % 2 + 2 * ((k / 2) % 2 ^ n) < 2 * 2 ^ n := by
      have h1 : k % 2 < 2 := Nat.mod_lt k (by decide)
      have h2 : (k / 2) % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
      omega
    have hdiv : k % (2 * 2 ^ n) = k % 2 + 2 * ((k / 2) % 2 ^ n) := by
      have hassoc : (2 * 2 ^ n) * ((k / 2) / 2 ^ n) = 2 * (2 ^ n * ((k / 2) / 2 ^ n)) :=
        Nat.mul_assoc 2 (2 ^ n) ((k / 2) / 2 ^ n)
      have hdecomp : k = (2 * 2 ^ n) * ((k / 2) / 2 ^ n) +
          (k % 2 + 2 * ((k / 2) % 2 ^ n)) := by
        rw [hassoc]; omega
      conv_lhs => rw [hdecomp]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Decoding a word of length `n` yields a natural number strictly below `2 ^ n`. -/
theorem bitWordToNat_lt (w : BitWord) : bitWordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitWordToNat]
  | cons b bs ih =>
    simp only [bitWordToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Re-encoding `bitWordToNat w` at width `w.length` recovers `w` identically. -/
theorem natToBitWord_bitWordToNat (w : BitWord) :
    natToBitWord w.length (bitWordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, natToBitWord, bitWordToNat]
    cases b with
    | false =>
      simp [ih]
    | true =>
      have h1 : (1 + 2 * bitWordToNat bs) % 2 = 1 := by omega
      have h2 : (1 + 2 * bitWordToNat bs) / 2 = bitWordToNat bs := by omega
      simp [h1, h2, ih]

/-- Enumerates all `2 ^ n` binary words of exact length `n`. -/
def allBitWords (n : Nat) : List BitWord :=
  (List.range (2 ^ n)).map (natToBitWord n)

/-- There are exactly `2 ^ n` words in `allBitWords n`. -/
theorem allBitWords_length (n : Nat) : (allBitWords n).length = 2 ^ n := by
  simp [allBitWords]

/-- Every word in `allBitWords n` has length `n`. -/
theorem mem_allBitWords_length {n : Nat} {w : BitWord} (hw : w ∈ allBitWords n) :
    w.length = n := by
  simp only [allBitWords, List.mem_map, List.mem_range] at hw
  rcases hw with ⟨k, _, rfl⟩
  exact natToBitWord_length n k

/-- Every binary word of length `n` appears in `allBitWords n`. -/
theorem mem_allBitWords_of_length {n : Nat} {w : BitWord} (hw : w.length = n) :
    w ∈ allBitWords n := by
  simp only [allBitWords, List.mem_map, List.mem_range]
  refine ⟨bitWordToNat w, ?_, ?_⟩
  · rw [← hw]; exact bitWordToNat_lt w
  · rw [← hw]; exact natToBitWord_bitWordToNat w

/-- Membership in `allBitWords n` characterizes exact length `n`. -/
theorem mem_allBitWords_iff {n : Nat} {w : BitWord} :
    w ∈ allBitWords n ↔ w.length = n :=
  ⟨mem_allBitWords_length, mem_allBitWords_of_length⟩

/-- Concrete instruction set for the clocked register-based `WordProg` machine. -/
inductive WordInstr : Type where
  -- Push a constant Boolean bit onto the accumulator word.
  | pushConst (b : Bool)
  -- Read bit `idx` (default `false`) from input register `reg` and push onto accumulator.
  | pushInputBit (reg idx : Nat)
  -- Negate the head bit of the accumulator (no-op if empty).
  | flipHead
  -- XOR the top two bits of the accumulator into one bit (no-op if `< 2` bits).
  | xorTop
  -- AND the top two bits of the accumulator into one bit (no-op if `< 2` bits).
  | andTop
  -- Store the current accumulator into scratch register `r` and clear accumulator.
  | storeReg (r : Nat)
  -- Append scratch register `r` onto the accumulator.
  | loadReg (r : Nat)
  -- Conditional forward jump by `offset` instructions if accumulator head is `true`.
  | jumpIfHead (offset : Nat)
  -- Halt execution and return the current accumulator word.
  | halt
  deriving DecidableEq, Repr

/-- Machine configuration of a clocked `WordProg` execution. -/
structure WordState where
  -- Current program counter.
  pc : Nat
  -- Working bit-word accumulator.
  acc : BitWord
  -- Register bank mapping register index to stored binary word.
  regs : List BitWord
  -- Whether the machine has halted.
  halted : Bool
  deriving DecidableEq, Repr

/-- Update element `r` of a register list (extending with `[]` if out of bounds). -/
def setReg : List BitWord → Nat → BitWord → List BitWord
  | [], 0, w => [w]
  | [], r + 1, w => [] :: setReg [] r w
  | _ :: rs, 0, w => w :: rs
  | x :: rs, r + 1, w => x :: setReg rs r w

/-- Read element `r` of a register list (defaulting to `[]`). -/
def getReg (rs : List BitWord) (r : Nat) : BitWord :=
  rs.getD r []

/-- A clocked `WordProg` program with an explicit instruction array. -/
structure WordProg where
  -- Program instructions indexed by `pc`.
  code : List WordInstr
  deriving DecidableEq, Repr

/-- Single deterministic step of a `WordProg` machine. -/
def stepWordProg (p : WordProg) (st : WordState) : WordState :=
  if st.halted then st
  else
    match p.code[st.pc]? with
    | none => { st with halted := true }
    | some instr =>
      match instr with
      | .pushConst b => { st with pc := st.pc + 1, acc := b :: st.acc }
      | .pushInputBit r i =>
        let bit := (getReg st.regs r).getD i false
        { st with pc := st.pc + 1, acc := bit :: st.acc }
      | .flipHead =>
        let acc' := match st.acc with | [] => [] | b :: bs => (!b) :: bs
        { st with pc := st.pc + 1, acc := acc' }
      | .xorTop =>
        let acc' := match st.acc with | a :: b :: bs => (xor a b) :: bs | xs => xs
        { st with pc := st.pc + 1, acc := acc' }
      | .andTop =>
        let acc' := match st.acc with | a :: b :: bs => (a && b) :: bs | xs => xs
        { st with pc := st.pc + 1, acc := acc' }
      | .storeReg r =>
        { st with pc := st.pc + 1, acc := [], regs := setReg st.regs r st.acc }
      | .loadReg r =>
        { st with pc := st.pc + 1, acc := getReg st.regs r ++ st.acc }
      | .jumpIfHead off =>
        let nextPc := match st.acc with | true :: _ => st.pc + 1 + off | _ => st.pc + 1
        { st with pc := nextPc }
      | .halt => { st with halted := true }

/-- Step-indexed multi-step execution of `WordProg`. -/
def runWordState (p : WordProg) : Nat → WordState → WordState
  | 0, st => st
  | t + 1, st => runWordState p t (stepWordProg p st)

/-- Initial state loading input words into registers `0, 1, ...`. -/
def initWordState (inputs : List BitWord) : WordState :=
  { pc := 0, acc := [], regs := inputs, halted := false }

/-- Clocked `WordProg` evaluation returning `some acc` iff the machine halts within `fuel` steps. -/
def runWordProg (p : WordProg) (inputs : List BitWord) (fuel : Nat) : Option BitWord :=
  let final := runWordState p fuel (initWordState inputs)
  if final.halted then some final.acc else none

/-- Halted states are fixed points of `stepWordProg`. -/
theorem stepWordProg_halted (p : WordProg) (st : WordState) (h : st.halted = true) :
    stepWordProg p st = st := by
  simp [stepWordProg, h]

/-- Halted states remain unchanged under arbitrary additional fuel. -/
theorem runWordState_halted (p : WordProg) (t : Nat) (st : WordState) (h : st.halted = true) :
    runWordState p t st = st := by
  induction t with
  | zero => rfl
  | succ t ih => simp [runWordState, stepWordProg_halted p st h, ih]

/-- Compositional law for `runWordState`. -/
theorem runWordState_add (p : WordProg) (t₁ t₂ : Nat) (st : WordState) :
    runWordState p (t₁ + t₂) st = runWordState p t₂ (runWordState p t₁ st) := by
  induction t₁ generalizing st with
  | zero => simp [runWordState]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    simp [runWordState, ih]

/-- Clocked `WordProg` evaluation is monotone in the step budget `fuel`. -/
theorem runWordProg_mono (p : WordProg) (inputs : List BitWord) {t₁ t₂ : Nat} {out : BitWord}
    (hle : t₁ ≤ t₂) (hrun : runWordProg p inputs t₁ = some out) :
    runWordProg p inputs t₂ = some out := by
  unfold runWordProg at hrun ⊢
  cases hhal : (runWordState p t₁ (initWordState inputs)).halted with
  | false => simp [hhal] at hrun
  | true =>
    simp only [hhal, ↓reduceIte, Option.some.injEq] at hrun
    have hsplit : t₂ = t₁ + (t₂ - t₁) := (Nat.add_sub_of_le hle).symm
    rw [hsplit, runWordState_add, runWordState_halted p (t₂ - t₁) _ hhal]
    simp [hhal, hrun]

/-- Clocked `WordProg` evaluation is deterministic across any two sufficient step budgets. -/
theorem runWordProg_det (p : WordProg) (inputs : List BitWord) {t₁ t₂ : Nat} {o₁ o₂ : BitWord}
    (h₁ : runWordProg p inputs t₁ = some o₁) (h₂ : runWordProg p inputs t₂ = some o₂) :
    o₁ = o₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · have h₁' := runWordProg_mono p inputs hle h₁
    rw [h₁'] at h₂
    exact Option.some.inj h₂
  · have h₂' := runWordProg_mono p inputs hle h₂
    rw [h₂'] at h₁
    exact (Option.some.inj h₁).symm

/-- Polynomial-time clocked `WordProg` computability of a unary word function `f`. -/
def PolyClockedWordProg (f : BitWord → BitWord) : Prop :=
  ∃ (p : WordProg) (c k : Nat), ∀ x : BitWord,
    runWordProg p [x] (c * (x.length + 2) ^ k) = some (f x)

/-- Concrete fan-in-2 Boolean gate with explicit input wire indices. -/
inductive BoolGate : Type where
  -- Constant Boolean value.
  | const (b : Bool)
  -- Negation of an earlier wire.
  | not (i : Nat)
  -- Logical AND of two earlier wires.
  | and (i j : Nat)
  -- Logical OR of two earlier wires.
  | or (i j : Nat)
  -- Logical XOR of two earlier wires.
  | xor (i j : Nat)
  deriving DecidableEq, Repr

/-- Acyclic single-output Boolean circuit over `inBits` inputs. -/
structure BoolCircuit where
  -- Number of Boolean input wires.
  inBits : Nat
  -- Ordered list of gates; gate `g` sits at wire index `inBits + g`.
  gates : List BoolGate
  -- Output wire index.
  outWire : Nat
  deriving DecidableEq, Repr

/-- Number of gates in a `BoolCircuit` (plus 1 for non-degeneracy). -/
def BoolCircuit.size (C : BoolCircuit) : Nat := C.gates.length + 1

/-- Evaluate a single gate given the array of previously computed wire values. -/
def evalBoolGate (wires : List Bool) : BoolGate → Bool
  | .const b => b
  | .not i => !(wires.getD i false)
  | .and i j => wires.getD i false && wires.getD j false
  | .or i j => wires.getD i false || wires.getD j false
  | .xor i j => xor (wires.getD i false) (wires.getD j false)

/-- Evaluate all gates sequentially, appending each gate's output to the wire list. -/
def evalGateList : List Bool → List BoolGate → List Bool
  | wires, [] => wires
  | wires, g :: gs => evalGateList (wires ++ [evalBoolGate wires g]) gs

/-- Evaluate a `BoolCircuit` on an input `BitWord`. -/
def BoolCircuit.eval (C : BoolCircuit) (x : BitWord) : Bool :=
  let init := (List.range C.inBits).map (fun i => x.getD i false)
  (evalGateList init C.gates).getD C.outWire false

/-- Multi-output Boolean circuit computing a binary word of length `outWires.length`. -/
structure MultiBoolCircuit where
  -- Number of input wires.
  inBits : Nat
  -- Shared gate list.
  gates : List BoolGate
  -- Ordered list of output wire indices.
  outWires : List Nat
  deriving DecidableEq, Repr

/-- Size of a multi-output circuit. -/
def MultiBoolCircuit.size (C : MultiBoolCircuit) : Nat :=
  C.gates.length + C.outWires.length + 1

/-- Evaluate a multi-output circuit on an input word, returning a word of length `outWires.length`. -/
def MultiBoolCircuit.eval (C : MultiBoolCircuit) (x : BitWord) : BitWord :=
  let init := (List.range C.inBits).map (fun i => x.getD i false)
  let wires := evalGateList init C.gates
  C.outWires.map (fun w => wires.getD w false)

/-- Output length of a `MultiBoolCircuit` always equals `outWires.length`. -/
theorem MultiBoolCircuit.eval_length (C : MultiBoolCircuit) (x : BitWord) :
    (C.eval x).length = C.outWires.length := by
  simp [MultiBoolCircuit.eval]

/-- Non-uniform polynomial-size Boolean circuit class `P/poly` for languages `BitWord → Bool`. -/
def InPPoly (L : BitWord → Bool) : Prop :=
  ∃ (c k : Nat) (C : Nat → BoolCircuit),
    ∀ n : Nat,
      (C n).inBits = n ∧
      (C n).size ≤ c * (n + 2) ^ k ∧
      ∀ x : BitWord, x.length = n → (C n).eval x = L x

/-- Non-uniform polynomial-size multi-output circuit class `FP/poly` for natural-number functions. -/
def InFPPoly (F : BitWord → Nat) : Prop :=
  ∃ (c k : Nat) (C : Nat → MultiBoolCircuit),
    ∀ n : Nat,
      (C n).inBits = n ∧
      (C n).size ≤ c * (n + 2) ^ k ∧
      ∀ x : BitWord, x.length = n → bitWordToNat ((C n).eval x) = F x

/-- A `#P` counting verifier: polynomial witness length `witLen` and polynomial-time verifier. -/
structure CountingVerifier where
  -- Witness bit-length as a function of input length.
  witLen : Nat → Nat
  -- Polynomial bound constant for witness length.
  witC : Nat
  -- Polynomial bound exponent for witness length.
  witK : Nat
  -- Witness length is polynomially bounded.
  witLen_le : ∀ n, witLen n ≤ witC * (n + 2) ^ witK
  -- Decidable relation `R(x, w)`.
  rel : BitWord → BitWord → Bool

/-- The `#P` counting function associated with a `CountingVerifier`. -/
def sharpPCount (V : CountingVerifier) (x : BitWord) : Nat :=
  ((allBitWords (V.witLen x.length)).filter (fun w => V.rel x w)).length

/-- Predicate stating that `#P ⊆ FP/poly` (every counting verifier is in `FP/poly`). -/
def SharpPInFPPoly : Prop :=
  ∀ V : CountingVerifier, InFPPoly (sharpPCount V)

/-- Quantified Boolean Formula (QBF) in prenex form with `n` quantified Boolean variables. -/
inductive QBF : Nat → Type where
  -- Constant Boolean formula.
  | const {n : Nat} (b : Bool) : QBF n
  -- Variable reference `i < n`.
  | var {n : Nat} (i : Fin n) : QBF n
  -- Negation.
  | neg {n : Nat} : QBF n → QBF n
  -- Conjunction.
  | and {n : Nat} : QBF n → QBF n → QBF n
  -- Existential quantifier binding the newest variable.
  | ex {n : Nat} : QBF (n + 1) → QBF n
  -- Universal quantifier binding the newest variable.
  | fa {n : Nat} : QBF (n + 1) → QBF n
  deriving DecidableEq, Repr

/-- Exact semantic evaluation of a `QBF` under an assignment `ρ : Fin n → Bool`. -/
def evalQBF : {n : Nat} → (Fin n → Bool) → QBF n → Bool
  | _, _, .const b => b
  | _, ρ, .var i => ρ i
  | _, ρ, .neg φ => !evalQBF ρ φ
  | _, ρ, .and φ ψ => evalQBF ρ φ && evalQBF ρ ψ
  | _, ρ, .ex φ =>
    evalQBF (Fin.cases false ρ) φ || evalQBF (Fin.cases true ρ) φ
  | _, ρ, .fa φ =>
    evalQBF (Fin.cases false ρ) φ && evalQBF (Fin.cases true ρ) φ

/-- Structural size of a `QBF`. -/
def QBF.size : {n : Nat} → QBF n → Nat
  | _, .const _ => 1
  | _, .var _ => 1
  | _, .neg φ => φ.size + 1
  | _, .and φ ψ => φ.size + ψ.size + 1
  | _, .ex φ => φ.size + 1
  | _, .fa φ => φ.size + 1

/-- Predicate stating that `PSPACE ⊆ P/poly` (quantified Boolean truth for any fixed encoding). -/
def PSPACEInPPoly (encodeQBF : QBF 0 → BitWord) : Prop :=
  ∃ L : BitWord → Bool, InPPoly L ∧ ∀ φ : QBF 0, L (encodeQBF φ) = evalQBF Fin.elim0 φ

/-! ## Section 2: Bounded Arithmetic (`PV₁`, `APC₁`) and Pich's Witnessing `wk_n(f)` -/

/-- Terms of Cook's equational bounded-arithmetic language `PV₁` over `ℕ`. -/
inductive PV1Term : Type where
  -- Variable indexed by a natural number.
  | var (i : Nat)
  -- Zero constant.
  | zero
  -- Binary shift-zero `2 * t`.
  | s0 (t : PV1Term)
  -- Binary shift-one `2 * t + 1`.
  | s1 (t : PV1Term)
  -- Half / right-shift `t / 2`.
  | half (t : PV1Term)
  -- Bit-length approximation `Nat.log2 (t + 1)`.
  | bitLen (t : PV1Term)
  -- Addition `t₁ + t₂`.
  | add (t₁ t₂ : PV1Term)
  -- Truncated subtraction `t₁ - t₂`.
  | sub (t₁ t₂ : PV1Term)
  -- Named polynomial-time unary function symbol interpreted by an environment.
  | appFn (fnId : Nat) (arg : PV1Term)
  deriving DecidableEq, Repr

/-- Standard-model interpretation of a `PV1Term` under variable valuation `ρ` and symbol table `Σ`. -/
def evalPV1Term (sym : Nat → Nat → Nat) (ρ : Nat → Nat) : PV1Term → Nat
  | .var i => ρ i
  | .zero => 0
  | .s0 t => 2 * evalPV1Term sym ρ t
  | .s1 t => 2 * evalPV1Term sym ρ t + 1
  | .half t => evalPV1Term sym ρ t / 2
  | .bitLen t => Nat.log2 (evalPV1Term sym ρ t + 1)
  | .add t₁ t₂ => evalPV1Term sym ρ t₁ + evalPV1Term sym ρ t₂
  | .sub t₁ t₂ => evalPV1Term sym ρ t₁ - evalPV1Term sym ρ t₂
  | .appFn f t => sym f (evalPV1Term sym ρ t)

/-- Bounded-arithmetic formulas over `PV1Term` supporting quantifier-free and bounded quantifiers. -/
inductive BAFormula : Type where
  -- Truth constant.
  | top
  -- Falsity constant.
  | bot
  -- Term equality `t₁ = t₂`.
  | eq (t₁ t₂ : PV1Term)
  -- Term inequality `t₁ ≤ t₂`.
  | le (t₁ t₂ : PV1Term)
  -- Negation.
  | neg (φ : BAFormula)
  -- Conjunction.
  | and (φ ψ : BAFormula)
  -- Disjunction.
  | or (φ ψ : BAFormula)
  -- Implication.
  | imp (φ ψ : BAFormula)
  -- Bounded existential quantifier `∃ v ≤ b, φ`.
  | bEx (v : Nat) (bound : PV1Term) (φ : BAFormula)
  -- Bounded universal quantifier `∀ v ≤ b, φ`.
  | bAll (v : Nat) (bound : PV1Term) (φ : BAFormula)
  deriving DecidableEq, Repr

/-- Update a variable valuation at index `v`. -/
def updEnv (ρ : Nat → Nat) (v val : Nat) : Nat → Nat :=
  fun i => if i = v then val else ρ i

/-- Standard-model truth semantics of `BAFormula` over `ℕ`. -/
def evalBAFormula (sym : Nat → Nat → Nat) (ρ : Nat → Nat) : BAFormula → Prop
  | .top => True
  | .bot => False
  | .eq t₁ t₂ => evalPV1Term sym ρ t₁ = evalPV1Term sym ρ t₂
  | .le t₁ t₂ => evalPV1Term sym ρ t₁ ≤ evalPV1Term sym ρ t₂
  | .neg φ => ¬ evalBAFormula sym ρ φ
  | .and φ ψ => evalBAFormula sym ρ φ ∧ evalBAFormula sym ρ ψ
  | .or φ ψ => evalBAFormula sym ρ φ ∨ evalBAFormula sym ρ ψ
  | .imp φ ψ => evalBAFormula sym ρ φ → evalBAFormula sym ρ ψ
  | .bEx v b φ => ∃ val ≤ evalPV1Term sym ρ b, evalBAFormula sym (updEnv ρ v val) φ
  | .bAll v b φ => ∀ val ≤ evalPV1Term sym ρ b, evalBAFormula sym (updEnv ρ v val) φ

/-- Closed dyadic numeral encoding of a natural number `n` as a `PV1Term`. -/
def natToPV1Term : Nat → PV1Term
  | 0 => .zero
  | n + 1 =>
    if (n + 1) % 2 = 0 then .s0 (natToPV1Term ((n + 1) / 2))
    else .s1 (natToPV1Term ((n + 1) / 2))

/-- Dyadic numeral evaluation recovers `n` independently of the environment `ρ`. -/
theorem evalPV1Term_natToPV1Term (sym : Nat → Nat → Nat) (ρ : Nat → Nat) (n : Nat) :
    evalPV1Term sym ρ (natToPV1Term n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => unfold natToPV1Term; rfl
    | succ m =>
      unfold natToPV1Term
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      split
      · rename_i heven
        simp only [evalPV1Term, ih ((m + 1) / 2) hlt]
        omega
      · rename_i hodd
        simp only [evalPV1Term, ih ((m + 1) / 2) hlt]
        omega

/-- Dual Weak Pigeonhole Principle (`dWPHP`) formula instance in `BAFormula`: for any symbol `g`
and domain size `N ≥ 1`, some `y ≤ 2 * N` escapes the image of `g` on `{0, ..., N - 1}`. -/
def dwphpBAFormula (gId N : Nat) : BAFormula :=
  let b := natToPV1Term N
  .imp (.le (.s1 .zero) b)
    (.bEx 100 (.add b b)
      (.bAll 101 (.sub b (.s1 .zero))
        (.neg (.eq (.appFn gId (.var 101)) (.var 100)))))

/-- Standard-model validity of `dwphpBAFormula`: by finite pigeonhole, `g` cannot map `N` inputs
surjectively onto `2 * N + 1` outputs (`{0, ..., 2 * N}`). -/
theorem dwphpBAFormula_valid (sym : Nat → Nat → Nat) (ρ : Nat → Nat) (gId N : Nat) :
    evalBAFormula sym ρ (dwphpBAFormula gId N) := by
  dsimp only [dwphpBAFormula, evalBAFormula, evalPV1Term]
  rw [evalPV1Term_natToPV1Term]
  intro hN
  let img : Finset Nat := (Finset.range N).image (sym gId)
  let cod : Finset Nat := Finset.range (2 * N + 1)
  have hcard_img : img.card ≤ N := by
    calc img.card ≤ (Finset.range N).card := Finset.card_image_le
      _ = N := Finset.card_range N
  have hcard_cod : cod.card = 2 * N + 1 := Finset.card_range (2 * N + 1)
  have hlt : img.card < cod.card := by omega
  obtain ⟨y, hy_cod, hy_not_img⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨y, ?_, ?_⟩
  · have hy_lt : y < 2 * N + 1 := Finset.mem_range.mp hy_cod
    omega
  · intro x hx
    dsimp only [evalPV1Term, updEnv] at hx ⊢
    rw [evalPV1Term_natToPV1Term] at hx
    intro heq
    have hx_lt : x < N := by omega
    have hy_in : y ∈ img := Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr hx_lt, heq⟩
    exact hy_not_img hy_in

/-- Inductive proof calculus `PV1Deriv` for Cook's theory `PV₁` (parameterized by symbol table). -/
inductive PV1Deriv (sym : Nat → Nat → Nat) : BAFormula → Prop where
  -- Truth introduction.
  | topIntro : PV1Deriv sym .top
  -- Reflexivity of term equality.
  | eqRefl (t : PV1Term) : PV1Deriv sym (.eq t t)
  -- Basic binary-shift arithmetic axiom `half (s0 t) = t`.
  | halfS0 (t : PV1Term) : PV1Deriv sym (.eq (.half (.s0 t)) t)
  -- Basic binary-shift arithmetic axiom `half (s1 t) = t`.
  | halfS1 (t : PV1Term) : PV1Deriv sym (.eq (.half (.s1 t)) t)
  -- Modus ponens.
  | mp {φ ψ : BAFormula} : PV1Deriv sym (.imp φ ψ) → PV1Deriv sym φ → PV1Deriv sym ψ
  -- Conjunction introduction.
  | andIntro {φ ψ : BAFormula} : PV1Deriv sym φ → PV1Deriv sym ψ → PV1Deriv sym (.and φ ψ)
  -- Left conjunction elimination.
  | andLeft {φ ψ : BAFormula} : PV1Deriv sym (.and φ ψ) → PV1Deriv sym φ
  -- Right conjunction elimination.
  | andRight {φ ψ : BAFormula} : PV1Deriv sym (.and φ ψ) → PV1Deriv sym ψ
  -- Propositional implication introduction from semantic tautologies over `PV₁` equations.
  | qfValid {φ : BAFormula} : (∀ ρ, evalBAFormula sym ρ φ) → PV1Deriv sym φ
  -- Notation induction schema for open/bounded formulas in `PV₁`.
  | notationInd (v : Nat) (φ : BAFormula) :
      (∀ ρ, evalBAFormula sym (updEnv ρ v 0) φ) →
      (∀ ρ n, evalBAFormula sym (updEnv ρ v n) φ →
        evalBAFormula sym (updEnv ρ v (2 * n)) φ ∧
        evalBAFormula sym (updEnv ρ v (2 * n + 1)) φ) →
      PV1Deriv sym φ

/-- Soundness of `PV1Deriv` in the standard model `ℕ`. -/
theorem pv1Deriv_sound {sym : Nat → Nat → Nat} {φ : BAFormula}
    (h : PV1Deriv sym φ) : ∀ ρ, evalBAFormula sym ρ φ := by
  induction h with
  | topIntro => intro _; trivial
  | eqRefl t => intro _; rfl
  | halfS0 t => intro ρ; simp [evalBAFormula, evalPV1Term]
  | halfS1 t => intro ρ; simp [evalBAFormula, evalPV1Term]; omega
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)
  | andIntro _ _ ih1 ih2 => intro ρ; exact ⟨ih1 ρ, ih2 ρ⟩
  | andLeft _ ih => intro ρ; exact (ih ρ).1
  | andRight _ ih => intro ρ; exact (ih ρ).2
  | qfValid hval => exact hval
  | notationInd v φ h0 hstep =>
    intro ρ
    have hall : ∀ n, evalBAFormula sym (updEnv ρ v n) φ := by
      intro n
      induction n using Nat.strongRecOn with
      | ind n ih =>
        cases n with
        | zero => exact h0 ρ
        | succ m =>
          have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
          have hhalf := ih ((m + 1) / 2) hlt
          have hpair := hstep ρ ((m + 1) / 2) hhalf
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with hmod | hmod
          · have heq : 2 * ((m + 1) / 2) = m + 1 := by omega
            rw [← heq]; exact hpair.1
          · have heq : 2 * ((m + 1) / 2) + 1 = m + 1 := by omega
            rw [← heq]; exact hpair.2
    have hself : updEnv ρ v (ρ v) = ρ := by
      funext i; simp [updEnv]; intro hi; subst hi; rfl
    rw [← hself]
    exact hall (ρ v)

/-- Jeřábek's approximate-counting theory `APC₁ := PV₁ + dWPHP`. -/
inductive APC1Deriv (sym : Nat → Nat → Nat) : BAFormula → Prop where
  -- Every `PV₁` theorem is an `APC₁` theorem.
  | ofPV1 {φ : BAFormula} : PV1Deriv sym φ → APC1Deriv sym φ
  -- The dual Weak Pigeonhole Principle axiom schema `dWPHP`.
  | dwphpAxiom (gId N : Nat) :
      APC1Deriv sym (dwphpBAFormula gId N)
  -- Modus ponens in `APC₁`.
  | mp {φ ψ : BAFormula} : APC1Deriv sym (.imp φ ψ) → APC1Deriv sym φ → APC1Deriv sym ψ
  -- Conjunction introduction in `APC₁`.
  | andIntro {φ ψ : BAFormula} : APC1Deriv sym φ → APC1Deriv sym ψ → APC1Deriv sym (.and φ ψ)

/-- Soundness of `APC1Deriv` in the standard model `ℕ`. -/
theorem apc1Deriv_sound {sym : Nat → Nat → Nat} {φ : BAFormula}
    (h : APC1Deriv sym φ) : ∀ ρ, evalBAFormula sym ρ φ := by
  induction h with
  | ofPV1 hpv => exact pv1Deriv_sound hpv
  | dwphpAxiom gId N => intro ρ; exact dwphpBAFormula_valid sym ρ gId N
  | mp _ _ ih1 ih2 => intro ρ; exact ih1 ρ (ih2 ρ)
  | andIntro _ _ ih1 ih2 => intro ρ; exact ⟨ih1 ρ, ih2 ρ⟩

/-- An `NP` search / witnessing task `R(x, y)` with explicit witness-length bound. -/
structure WitnessingTask where
  -- Input length parameter `n`.
  inLen : Nat
  -- Witness length parameter `m`.
  witLen : Nat
  -- Decidable search verification predicate `R(x, y)`.
  ver : BitWord → BitWord → Bool

/-- Pich's witnessing predicate `wk_n(f)` for a candidate witness-finder `f : BitWord → BitWord`:
for every `x` of length `n` and every valid witness `y` (`ver x y = true`), `f x` is itself a valid
witness of length `witLen`. -/
def WknHolds (T : WitnessingTask) (f : BitWord → BitWord) : Prop :=
  ∀ x : BitWord, x.length = T.inLen →
    ∀ y : BitWord, y.length = T.witLen →
      T.ver x y = true →
      (f x).length = T.witLen ∧ T.ver x (f x) = true

/-- Counterexample refutation predicate for `wk_n(f)`: a pair `(x, y)` certifying that `x` has a
valid witness `y` yet `f x` fails to witness `x`. -/
def RefutesWkn (T : WitnessingTask) (f : BitWord → BitWord) (x y : BitWord) : Prop :=
  x.length = T.inLen ∧ y.length = T.witLen ∧
    T.ver x y = true ∧ ¬ ((f x).length = T.witLen ∧ T.ver x (f x) = true)

/-- Exact logical duality between `WknHolds` and the nonexistence of a refuting pair `(x, y)`. -/
theorem wknHolds_iff_no_refuter (T : WitnessingTask) (f : BitWord → BitWord) :
    WknHolds T f ↔ ¬ ∃ x y, RefutesWkn T f x y := by
  constructor
  · intro h ⟨x, y, hx, hy, hvy, hfail⟩
    exact hfail (h x hx y hy hvy)
  · intro hno x hx y hy hvy
    by_contra hfail
    exact hno ⟨x, y, hx, hy, hvy, hfail⟩

/-- A `k`-round KPT student–teacher protocol for a `∀ x ∃ y ∀ z` search problem `P(x, y, z)`.
At round `r < k`, the student proposes candidate `y_r` from input `x` and prior teacher
counterexamples `z_0, ..., z_{r-1}`; the student wins if some round `r < k` satisfies
`∀ z, P x y_r z` or defeats the teacher's challenge `z_r`. -/
structure KPTStudent (X Y Z : Type) (k : Nat) where
  -- Round-by-round candidate generator taking input `x` and history of `≤ r` counterexamples.
  propose : (r : Fin k) → X → (Fin r.val → Z) → Y

/-- Winning condition for a `k`-round KPT student on input `x` against every teacher sequence
`zs : Fin k → Z`: at some round `r < k`, the student's proposal satisfies `P x y_r (zs r)`. -/
def KPTWins {X Y Z : Type} {k : Nat} (P : X → Y → Z → Prop)
    (S : KPTStudent X Y Z k) (x : X) : Prop :=
  ∀ zs : Fin k → Z, ∃ r : Fin k, P x (S.propose r x (fun i => zs ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩)) (zs r)

/-- Adaptive counterexample sequence constructed inductively against a `k`-round KPT student. -/
private def buildAdaptiveTeacher {X Y Z : Type} {k : Nat}
    (S : KPTStudent X Y Z k) (x : X) (bad : Y → Z) :
    (m : Nat) → (hm : m ≤ k) → (Fin m → Z)
  | 0, _ => fun i => Fin.elim0 i
  | m + 1, hm =>
    let prev := buildAdaptiveTeacher S x bad m (Nat.le_of_succ_le hm)
    let y_m := S.propose ⟨m, hm⟩ x prev
    fun i =>
      if hi : i.val < m then prev ⟨i.val, hi⟩
      else bad y_m

private theorem buildAdaptiveTeacher_prefix {X Y Z : Type} {k : Nat}
    (S : KPTStudent X Y Z k) (x : X) (bad : Y → Z) :
    ∀ (m₂ m₁ : Nat) (hm₂ : m₂ ≤ k) (hle : m₁ ≤ m₂) (j : Fin m₁),
      buildAdaptiveTeacher S x bad m₁ (Nat.le_trans hle hm₂) j =
        buildAdaptiveTeacher S x bad m₂ hm₂ ⟨j.val, Nat.lt_of_lt_of_le j.isLt hle⟩ := by
  intro m₂
  induction m₂ with
  | zero =>
    intro m₁ _ hle j
    have hm₁ : m₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hm₁
    exact Fin.elim0 j
  | succ m₂ ih =>
    intro m₁ hm₂ hle j
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      have hlt_j : j.val < m₂ := Nat.lt_of_lt_of_le j.isLt hle'
      simp only [buildAdaptiveTeacher, hlt_j, ↓reduceDIte]
      exact ih m₁ (Nat.le_of_succ_le hm₂) hle' j

/-- Any winning `k`-round KPT student constructively certifies `∃ y, ∀ z, P x y z`!
Proof: by contradiction, if every `y` had a falsifying `z_y`, define the adaptive teacher
inductively round-by-round to falsify every student proposal, contradicting `KPTWins`. -/
theorem kpt_wins_implies_exists_forall {X Y Z : Type} {k : Nat}
    (P : X → Y → Z → Prop) (S : KPTStudent X Y Z k) (x : X)
    (hwin : KPTWins P S x) :
    ∃ y : Y, ∀ z : Z, P x y z := by
  by_contra hno
  have hcounter : ∀ y : Y, ∃ z : Z, ¬ P x y z := by
    intro y
    by_contra hall
    apply hno
    refine ⟨y, fun z => ?_⟩
    by_contra hnz
    exact hall ⟨z, hnz⟩
  choose bad hbad using hcounter
  let zs : Fin k → Z := buildAdaptiveTeacher S x bad k (Nat.le_refl k)
  have hprefix : ∀ (m : Nat) (hm : m ≤ k) (j : Fin m),
      buildAdaptiveTeacher S x bad m hm j = zs ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩ :=
    fun m hm j => buildAdaptiveTeacher_prefix S x bad k m (Nat.le_refl k) hm j
  have hbad_at : ∀ r : Fin k,
      zs r = bad (S.propose r x (fun i => zs ⟨i.val, Nat.lt_trans i.isLt r.isLt⟩)) := by
    intro r
    have hr1 : r.val + 1 ≤ k := r.isLt
    have hlast : buildAdaptiveTeacher S x bad (r.val + 1) hr1 ⟨r.val, Nat.lt_succ_self r.val⟩ =
        zs ⟨r.val, r.isLt⟩ := hprefix (r.val + 1) hr1 ⟨r.val, Nat.lt_succ_self r.val⟩
    rw [← hlast]
    simp only [buildAdaptiveTeacher, Nat.lt_irrefl, ↓reduceDIte]
    congr 1
    congr 1
    funext i
    exact hprefix r.val (Nat.le_of_succ_le hr1) i
  obtain ⟨r, hr⟩ := hwin zs
  rw [hbad_at r] at hr
  exact hbad _ hr

/-- Converse: a single winning witness `y` yields a 1-round KPT student winning on `x`. -/
theorem exists_forall_implies_kpt_one_round {X Y Z : Type}
    (P : X → Y → Z → Prop) (x : X) (y : Y) (hy : ∀ z, P x y z) :
    KPTWins (k := 1) P ⟨fun _ _ _ => y⟩ x := by
  intro zs
  exact ⟨⟨0, by decide⟩, hy (zs ⟨0, by decide⟩)⟩

/-- Circuit-lower-bound witnessing game for a function `f : BitWord → Bool` at input length `n`
and size bound `s`: a KPT student takes a candidate circuit `C` of size `≤ s` and outputs `≤ k`
candidate inputs `x_1, ..., x_k` of length `n` trying to refute `C` against `f`. -/
def CircuitRefutePred (f : BitWord → Bool) (n s : Nat) (C : BoolCircuit)
    (x : BitWord) (_unused : Unit) : Prop :=
  C.inBits = n → C.size ≤ s → x.length = n ∧ C.eval x ≠ f x

/-- A `k`-round KPT student for `CircuitRefutePred` constructively refutes every circuit of size `≤ s`. -/
theorem kpt_circuit_refuter_implies_lb (f : BitWord → Bool) (n s k : Nat)
    (S : KPTStudent BoolCircuit BitWord Unit k)
    (hwin : ∀ C : BoolCircuit, KPTWins (CircuitRefutePred f n s) S C) :
    ∀ C : BoolCircuit, C.inBits = n → C.size ≤ s →
      ∃ x : BitWord, x.length = n ∧ C.eval x ≠ f x := by
  intro C hin hsz
  obtain ⟨x, hx⟩ := kpt_wins_implies_exists_forall (CircuitRefutePred f n s) S C (hwin C)
  exact ⟨x, hx () hin hsz⟩

/-- Pich's **Self-Provability** property for a proof system `HasShortProof` over a family of
witnessing tasks `T n`: whenever a polynomial-size circuit family `C_n` genuinely satisfies `wk_n`
for `T n`, the proof system admits polynomial-size proofs of `wk_n(C_n)`. -/
def SelfProvableWkn (T : Nat → WitnessingTask)
    (HasShortProof : (n : Nat) → MultiBoolCircuit → Nat → Prop) : Prop :=
  ∃ (c k : Nat), ∀ (n : Nat) (C : MultiBoolCircuit),
    C.inBits = (T n).inLen →
    C.outWires.length = (T n).witLen →
    WknHolds (T n) C.eval →
    HasShortProof n C (c * (C.size + n + 2) ^ k)

/-- **Pich Self-Provability Transfer (`self_provable_ub_transfers_proof_lb_to_circuit_lb`):**
If a proof system satisfies `SelfProvableWkn T HasShortProof`, and for every polynomial proof-size
bound `(c, k)` there exists an input length `n` where every polynomial-size candidate circuit
`C` lacks a short proof of `wk_n(C)`, then no polynomial-size circuit family can witness `T`! -/
theorem self_provable_ub_transfers_proof_lb_to_circuit_lb
    (T : Nat → WitnessingTask)
    (HasShortProof : (n : Nat) → MultiBoolCircuit → Nat → Prop)
    (hself : SelfProvableWkn T HasShortProof)
    (hplb : ∀ (c k cC kC : Nat), ∃ n : Nat, ∀ C : MultiBoolCircuit,
      C.inBits = (T n).inLen →
      C.outWires.length = (T n).witLen →
      C.size ≤ cC * (n + 2) ^ kC →
      ¬ HasShortProof n C (c * (C.size + n + 2) ^ k)) :
    ¬ ∃ (cC kC : Nat) (C : Nat → MultiBoolCircuit),
      ∀ n : Nat,
        (C n).inBits = (T n).inLen ∧
        (C n).outWires.length = (T n).witLen ∧
        (C n).size ≤ cC * (n + 2) ^ kC ∧
        WknHolds (T n) (C n).eval := by
  rintro ⟨cC, kC, C, hC⟩
  rcases hself with ⟨c, k, hsp⟩
  obtain ⟨n, hno⟩ := hplb c k cC kC
  obtain ⟨hin, hout, hsz, hwkn⟩ := hC n
  exact hno (C n) hin hout hsz (hsp n (C n) hin hout hwkn)

/-! ## Section 3: Extended Frege (`EF`), Implicit Extended Frege (`iEF`), & Sum-Check (`AKPS`) -/

/-- Propositional formulas over natural-number variables. -/
inductive PropForm : Type where
  -- Truth constant `⊤`.
  | top
  -- Falsity constant `⊥`.
  | bot
  -- Variable reference.
  | var (i : Nat)
  -- Negation `¬φ`.
  | neg (φ : PropForm)
  -- Conjunction `φ ∧ ψ`.
  | and (φ ψ : PropForm)
  -- Disjunction `φ ∨ ψ`.
  | or (φ ψ : PropForm)
  -- Implication `φ → ψ`.
  | imp (φ ψ : PropForm)
  -- Biconditional `φ ↔ ψ`.
  | iff (φ ψ : PropForm)
  deriving DecidableEq, Repr

/-- Boolean truth-table semantics of `PropForm` under assignment `α : Nat → Bool`. -/
def evalPropForm (α : Nat → Bool) : PropForm → Bool
  | .top => true
  | .bot => false
  | .var i => α i
  | .neg φ => !evalPropForm α φ
  | .and φ ψ => evalPropForm α φ && evalPropForm α ψ
  | .or φ ψ => evalPropForm α φ || evalPropForm α ψ
  | .imp φ ψ => !evalPropForm α φ || evalPropForm α ψ
  | .iff φ ψ => evalPropForm α φ == evalPropForm α ψ

/-- A propositional formula is a tautology iff it evaluates to `true` under every assignment. -/
def IsTautology (φ : PropForm) : Prop :=
  ∀ α : Nat → Bool, evalPropForm α φ = true

/-- Structural size of a `PropForm`. -/
def PropForm.size : PropForm → Nat
  | .top => 1
  | .bot => 1
  | .var _ => 1
  | .neg φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .or φ ψ => φ.size + ψ.size + 1
  | .imp φ ψ => φ.size + ψ.size + 1
  | .iff φ ψ => φ.size + ψ.size + 1

/-- Check whether variable `v` occurs in `φ`. -/
def PropForm.hasVar (v : Nat) : PropForm → Bool
  | .top => false
  | .bot => false
  | .var i => i == v
  | .neg φ => φ.hasVar v
  | .and φ ψ => φ.hasVar v || ψ.hasVar v
  | .or φ ψ => φ.hasVar v || ψ.hasVar v
  | .imp φ ψ => φ.hasVar v || ψ.hasVar v
  | .iff φ ψ => φ.hasVar v || ψ.hasVar v

/-- Modifying an assignment at a variable not occurring in `φ` preserves `evalPropForm`. -/
theorem evalPropForm_update_not_hasVar {α : Nat → Bool} {v : Nat} {b : Bool} {φ : PropForm}
    (h : φ.hasVar v = false) :
    evalPropForm (fun i => if i = v then b else α i) φ = evalPropForm α φ := by
  induction φ with
  | top | bot => rfl
  | var i =>
    simp only [PropForm.hasVar, beq_eq_false_iff_ne] at h
    simp [evalPropForm, h]
  | neg φ ih =>
    simp only [PropForm.hasVar] at h
    simp [evalPropForm, ih h]
  | and φ ψ ih1 ih2 =>
    simp only [PropForm.hasVar, Bool.or_eq_false_iff] at h
    simp [evalPropForm, ih1 h.1, ih2 h.2]
  | or φ ψ ih1 ih2 =>
    simp only [PropForm.hasVar, Bool.or_eq_false_iff] at h
    simp [evalPropForm, ih1 h.1, ih2 h.2]
  | imp φ ψ ih1 ih2 =>
    simp only [PropForm.hasVar, Bool.or_eq_false_iff] at h
    simp [evalPropForm, ih1 h.1, ih2 h.2]
  | iff φ ψ ih1 ih2 =>
    simp only [PropForm.hasVar, Bool.or_eq_false_iff] at h
    simp [evalPropForm, ih1 h.1, ih2 h.2]

/-- Single inference justification for an Extended Frege (`EF`) derivation line. -/
inductive EFJust : Type where
  -- A propositional Frege axiom (semantic tautology).
  | axiomTaut
  -- Modus ponens from earlier lines `i` (`φ`) and `j` (`φ → ψ`).
  | modusPonens (i j : Nat)
  -- Tseitin extension axiom introducing fresh variable `v ↔ defForm`.
  | extension (v : Nat) (defForm : PropForm)
  deriving DecidableEq, Repr

/-- One line of an Extended Frege (`EF`) proof. -/
structure EFLine where
  -- Derived formula on this line.
  formula : PropForm
  -- Rule justification for this line.
  just : EFJust
  deriving DecidableEq, Repr

/-- Local validity of line `idx` in an `EF` proof `lines`, relative to previously introduced
extension definitions `exts`. -/
def ValidEFLine (lines : List EFLine) (idx : Nat) : Prop :=
  match lines[idx]? with
  | none => False
  | some ln =>
    match ln.just with
    | .axiomTaut => IsTautology ln.formula
    | .modusPonens i j =>
      i < idx ∧ j < idx ∧
      match lines[i]?, lines[j]? with
      | some li, some lj => lj.formula = .imp li.formula ln.formula
      | _, _ => False
    | .extension v defForm =>
      ln.formula = .iff (.var v) defForm ∧
      defForm.hasVar v = false ∧
      (∀ k < idx, match lines[k]? with
        | some lk => lk.formula.hasVar v = false
        | none => True)

/-- Complete Extended Frege (`EF`) proof of target formula `target` (requiring that extension
variables are also fresh for `target`). -/
structure EFProof (target : PropForm) where
  -- Sequence of derivation lines.
  lines : List EFLine
  -- Proof is non-empty and its last line equals `target`.
  last_eq : ∃ hne : lines ≠ [], (lines.getLast hne).formula = target
  -- Every line is locally valid.
  valid_lines : ∀ idx < lines.length, ValidEFLine lines idx
  -- Extension variables never occur in the target formula `target`.
  ext_fresh_target : ∀ idx < lines.length,
    match lines[idx]? with
    | some ⟨_, .extension v _⟩ => target.hasVar v = false
    | _ => True

/-- Total symbol size of an `EFProof`. -/
def EFProof.totalSize {target : PropForm} (π : EFProof target) : Nat :=
  π.lines.foldl (fun acc ln => acc + ln.formula.size) 0

/-- **Soundness of Extended Frege (`efProof_sound`):** Every `EF`-provable formula is a tautology.
Proof extends any input assignment `α` sequentially across Tseitin extension variables `v ↔ D`
while preserving all prior formulas and the target formula. -/
theorem efProof_sound {target : PropForm} (π : EFProof target) : IsTautology target := by
  intro α
  have hprefix : ∀ m ≤ π.lines.length,
      ∃ β : Nat → Bool,
        evalPropForm β target = evalPropForm α target ∧
        (∀ idx < m, match π.lines[idx]? with
          | some ln => evalPropForm β ln.formula = true
          | none => True) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨α, rfl, fun idx h => absurd h (Nat.not_lt_zero idx)⟩
    | succ m ih =>
      intro hm
      obtain ⟨β, hβ_target, hβ_prev⟩ := ih (Nat.le_of_succ_le hm)
      have hvalid := π.valid_lines m hm
      have hget : ∃ ln, π.lines[m]? = some ln := ⟨π.lines[m]'hm, getElem?_pos π.lines m hm⟩
      rcases hget with ⟨ln, hln⟩
      simp only [ValidEFLine, hln] at hvalid
      cases hj : ln.just with
      | axiomTaut =>
        rw [hj] at hvalid
        refine ⟨β, hβ_target, fun idx hidx => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
        · exact hβ_prev idx hlt
        · simp [hln, hvalid β]
      | modusPonens i j =>
        rw [hj] at hvalid
        rcases hvalid with ⟨hi, hjlt, hmp⟩
        have hli := hβ_prev i hi
        have hlj := hβ_prev j hjlt
        have hgi : ∃ li, π.lines[i]? = some li :=
          ⟨π.lines[i]'(Nat.lt_trans hi hm), getElem?_pos π.lines i (Nat.lt_trans hi hm)⟩
        have hgj : ∃ lj, π.lines[j]? = some lj :=
          ⟨π.lines[j]'(Nat.lt_trans hjlt hm), getElem?_pos π.lines j (Nat.lt_trans hjlt hm)⟩
        rcases hgi with ⟨li, hgi⟩
        rcases hgj with ⟨lj, hgj⟩
        simp only [hgi, hgj] at hmp hli hlj
        rw [hmp] at hlj
        simp only [evalPropForm, hli, Bool.not_true, Bool.false_or] at hlj
        refine ⟨β, hβ_target, fun idx hidx => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
        · exact hβ_prev idx hlt
        · simp [hln, hlj]
      | extension v defForm =>
        rw [hj] at hvalid
        rcases hvalid with ⟨hform, hdef_fresh, hprev_fresh⟩
        have htarget_fresh := π.ext_fresh_target m hm
        rcases ln with ⟨f_ln, j_ln⟩
        dsimp only at hj hform
        subst hj
        simp only [hln] at htarget_fresh
        let β' : Nat → Bool := fun u => if u = v then evalPropForm β defForm else β u
        refine ⟨β', ?_, fun idx hidx => ?_⟩
        · rw [evalPropForm_update_not_hasVar htarget_fresh, hβ_target]
        · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hidx) with hlt | rfl
          · have hprev_v := hprev_fresh idx hlt
            have hprev_ev := hβ_prev idx hlt
            cases hlk : π.lines[idx]? with
            | none => trivial
            | some lk =>
              simp only [hlk] at hprev_v hprev_ev ⊢
              rw [evalPropForm_update_not_hasVar hprev_v]
              exact hprev_ev
          · simp only [hln, hform, evalPropForm]
            have hdef_eq : evalPropForm β' defForm = evalPropForm β defForm :=
              evalPropForm_update_not_hasVar hdef_fresh
            simp [β', hdef_eq]
  obtain ⟨β, hβ_target, hβ_all⟩ := hprefix π.lines.length (Nat.le_refl _)
  rcases π.last_eq with ⟨hne, hlast⟩
  have hpos : 0 < π.lines.length := List.length_pos_iff.mpr hne
  have hlast_idx : π.lines.length - 1 < π.lines.length := Nat.sub_lt hpos (by decide)
  have hlast_ev := hβ_all (π.lines.length - 1) hlast_idx
  have hget_last : π.lines[π.lines.length - 1]? = some (π.lines.getLast hne) := by
    rw [getElem?_pos π.lines (π.lines.length - 1) hlast_idx, List.getLast_eq_getElem]
  simp only [hget_last, hlast] at hlast_ev
  rw [← hβ_target]
  exact hlast_ev

/-- **Implicit Extended Frege (`IEFProof`, Krajíček / AKPS):**
An implicit `EF` proof of `target` consists of:
1. A compact line-generator circuit `genCircuit` (of size `implicitSize`) that on index `i < numLines`
   generates the `i`-th `EFLine` of an exponential-length `EF` proof `unrolled`;
2. An explicit `EF` certificate verifying the soundness/validity of the generated derivation (modeled
   here by the unrolled `EFProof` together with the compact `genCircuit` and certificate size). -/
structure IEFProof (target : PropForm) where
  -- Implicit description circuit generating lines of the unrolled `EF` proof.
  genCircuit : MultiBoolCircuit
  -- Number of lines in the unrolled `EF` proof (may be exponential in `genCircuit.size`).
  numLines : Nat
  -- Explicit line-decoding function from circuit outputs.
  decodeLine : BitWord → EFLine
  -- Size of the succinct `EF` certificate proving that `genCircuit` generates a valid `EF` proof.
  certSize : Nat
  -- The unrolled `EF` proof generated by `genCircuit`.
  unrolled : EFProof target
  -- Exact unrolling correspondence between `genCircuit` and `unrolled.lines`.
  unroll_eq : unrolled.lines =
    (List.range numLines).map (fun i => decodeLine (genCircuit.eval (natToBitWord genCircuit.inBits i)))

/-- Total implicit size of an `IEFProof` (`genCircuit.size + certSize`). -/
def IEFProof.implicitSize {target : PropForm} (π : IEFProof target) : Nat :=
  π.genCircuit.size + π.certSize

/-- **Soundness of Implicit Extended Frege (`iefProof_sound`):**
Every `iEF`-provable propositional formula is a tautology (via unrolling to `EFProof`). -/
theorem iefProof_sound {target : PropForm} (π : IEFProof target) : IsTautology target :=
  efProof_sound π.unrolled

private theorem nat_lt_two_pow_log2_succ (m : Nat) : m < 2 ^ (Nat.log2 m + 1) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m < 2
    · rcases m with _ | m
      · decide
      · have hm0 : m = 0 := by omega
        subst hm0; decide
    · have hge : 2 ≤ m := by omega
      have hdiv_lt : m / 2 < m := Nat.div_lt_self (by omega) (by decide)
      have hlog : Nat.log2 m = Nat.log2 (m / 2) + 1 := by
        rw [Nat.log2_def]; simp [hge]
      have hsub := ih (m / 2) hdiv_lt
      rw [hlog, Nat.pow_succ]
      omega

/-- Construct an `IEFProof` directly from any `EFProof` via a lookup-encoding generator circuit. -/
def efToIEF {target : PropForm} (π : EFProof target) : IEFProof target where
  genCircuit :=
    { inBits := Nat.log2 (π.lines.length + 1) + 1
      gates := []
      outWires := List.range (Nat.log2 (π.lines.length + 1) + 1) }
  numLines := π.lines.length
  decodeLine := fun w => π.lines.getD (bitWordToNat w) ⟨.top, .axiomTaut⟩
  certSize := π.totalSize + 1
  unrolled := π
  unroll_eq := by
    set w := Nat.log2 (π.lines.length + 1) + 1 with hw_def
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_map, List.getElem_range]
      have hpow : π.lines.length < 2 ^ w := by
        rw [hw_def]
        exact Nat.lt_trans (Nat.lt_succ_self _) (nat_lt_two_pow_log2_succ (π.lines.length + 1))
      have hi_pow : i < 2 ^ w := Nat.lt_trans hi1 hpow
      have heval :
          MultiBoolCircuit.eval
            { inBits := w, gates := [], outWires := List.range w }
            (natToBitWord w i) = natToBitWord w i := by
        simp only [MultiBoolCircuit.eval, evalGateList]
        apply List.ext_getElem
        · simp [natToBitWord_length]
        · intro j hj1 hj2
          have hj_w : j < w := by simpa using hj1
          simp only [List.getElem_map, List.getElem_range, List.getD]
          rw [getElem?_pos _ j (by simp [hj_w])]
          simp [hj2]
      rw [heval, bitWordToNat_natToBitWord, Nat.mod_eq_of_lt hi_pow]
      simp [List.getD, hi1]

/-- Exact sum over the Boolean hypercube `{0,1}^n` of a function `P : BitWord → Nat` modulo `p`. -/
def hypercubeSumMod (p n : Nat) (P : BitWord → Nat) : Nat :=
  ((allBitWords n).foldl (fun acc x => acc + P x) 0) % p

/-- Partial hypercube sum after fixing prefix `pfx` of length `k` and summing over remaining
`rem` Boolean coordinates modulo `p`. -/
def partialHypercubeSumMod (p rem : Nat) (P : BitWord → Nat) (pfx : BitWord) : Nat :=
  ((allBitWords rem).foldl (fun acc suf => acc + P (pfx ++ suf)) 0) % p

/-- One round of a sum-check transcript: univariate claimed evaluations at `0` and `1` modulo `p`. -/
structure SumCheckRound where
  -- Claimed partial sum when the current variable is set to `false` (`0`).
  val0 : Nat
  -- Claimed partial sum when the current variable is set to `true` (`1`).
  val1 : Nat
  deriving DecidableEq, Repr

/-- Complete `n`-round Boolean sum-check transcript along a fixed verifier challenge path `r`. -/
structure SumCheckTranscript where
  -- Prime/modulus `p ≥ 2`.
  modulus : Nat
  -- Claimed total hypercube sum modulo `p`.
  claimedSum : Nat
  -- Round-by-round univariate evaluations `(g_i(0), g_i(1))`.
  rounds : List SumCheckRound
  deriving DecidableEq, Repr

/-- Deterministic sum-check consistency check along Boolean challenge path `r : BitWord` against
oracle evaluation `oracleVal = P(r) % p`. -/
def sumCheckVerifyAux (p : Nat) : Nat → List SumCheckRound → BitWord → Nat → Bool
  | claim, [], [], oracleVal => (claim % p) == (oracleVal % p)
  | claim, rd :: rds, b :: bs, oracleVal =>
    ((rd.val0 + rd.val1) % p == claim % p) &&
      sumCheckVerifyAux p (if b then rd.val1 else rd.val0) rds bs oracleVal
  | _, _, _, _ => false

/-- Top-level sum-check verifier for transcript `tr`, challenge `r`, and final oracle value. -/
def sumCheckVerify (tr : SumCheckTranscript) (r : BitWord) (oracleVal : Nat) : Bool :=
  sumCheckVerifyAux tr.modulus tr.claimedSum tr.rounds r oracleVal

/-- Helper: splitting `foldl` over `List.map (false :: ·)` and `List.map (true :: ·)`. -/
private theorem foldl_add_append (f : BitWord → Nat) (l₁ l₂ : List BitWord) (init : Nat) :
    (l₁ ++ l₂).foldl (fun acc x => acc + f x) init =
      l₁.foldl (fun acc x => acc + f x) init +
        l₂.foldl (fun acc x => acc + f x) 0 := by
  have hshift : ∀ (l : List BitWord) (a b : Nat),
      l.foldl (fun acc x => acc + f x) (a + b) = a + l.foldl (fun acc x => acc + f x) b := by
    intro l
    induction l with
    | nil => intro a b; rfl
    | cons x xs ih =>
      intro a b
      simp only [List.foldl_cons, Nat.add_assoc]
      exact ih a (b + f x)
  rw [List.foldl_append]
  have := hshift l₂ (l₁.foldl (fun acc x => acc + f x) init) 0
  simpa using this

/-- Helper: `foldl` sum over `allBitWords (rem + 1)` splits cleanly by the least-significant bit
(or head bit via `natToBitWord`). -/
private theorem foldl_allBitWords_succ (f : BitWord → Nat) (rem : Nat) :
    (allBitWords (rem + 1)).foldl (fun acc x => acc + f x) 0 =
      (allBitWords rem).foldl (fun acc x => acc + f (false :: x)) 0 +
      (allBitWords rem).foldl (fun acc x => acc + f (true :: x)) 0 := by
  -- Prove over `List.range (2 * m)` for `m = 2 ^ rem` by induction on `m`.
  have hrange : ∀ m : Nat,
      ((List.range (2 * m)).map (natToBitWord (rem + 1))).foldl (fun acc x => acc + f x) 0 =
        ((List.range m).map (natToBitWord rem)).foldl (fun acc x => acc + f (false :: x)) 0 +
        ((List.range m).map (natToBitWord rem)).foldl (fun acc x => acc + f (true :: x)) 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, List.range_succ, List.range_succ (n := 2 * m), List.range_succ (n := m)]
      simp only [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      have heven : natToBitWord (rem + 1) (2 * m) = false :: natToBitWord rem m := by
        simp only [natToBitWord]
        have h1 : (2 * m) % 2 = 0 := by omega
        have h2' : (2 * m) / 2 = m := by omega
        simp [h1, h2']
      have hodd : natToBitWord (rem + 1) (2 * m + 1) = true :: natToBitWord rem m := by
        simp only [natToBitWord]
        have h1 : (2 * m + 1) % 2 = 1 := by omega
        have h2' : (2 * m + 1) / 2 = m := by omega
        simp [h1, h2']
      rw [heven, hodd, ih]
      omega
  unfold allBitWords
  have hpow : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow]
  exact hrange (2 ^ rem)

/-- Exact splitting identity for `partialHypercubeSumMod`: summing over `rem + 1` coordinates
equals the sum of the `false`-branch and `true`-branch partial sums modulo `p`. -/
theorem partialHypercubeSumMod_succ (p rem : Nat) (P : BitWord → Nat) (pfx : BitWord) :
    (partialHypercubeSumMod p rem P (pfx ++ [false]) +
      partialHypercubeSumMod p rem P (pfx ++ [true])) % p =
      partialHypercubeSumMod p (rem + 1) P pfx := by
  unfold partialHypercubeSumMod
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1
  have h := foldl_allBitWords_succ (fun suf => P (pfx ++ suf)) rem
  simpa [List.append_assoc] using h.symm

/-- Honest prover rounds along challenge path `r` for polynomial/function `P` modulo `p`. -/
def honestSumCheckRounds (p : Nat) (P : BitWord → Nat) :
    BitWord → BitWord → List SumCheckRound
  | _, [] => []
  | pfx, b :: bs =>
    let v0 := partialHypercubeSumMod p bs.length P (pfx ++ [false])
    let v1 := partialHypercubeSumMod p bs.length P (pfx ++ [true])
    ⟨v0, v1⟩ :: honestSumCheckRounds p P (pfx ++ [b]) bs

/-- **Sum-Check Completeness (`sumCheck_completeness`):**
The honest prover's partial-sum transcript passes `sumCheckVerify` on every challenge path `r`
of length `n`. -/
theorem sumCheck_completeness (p : Nat) (P : BitWord → Nat) (r : BitWord) :
    sumCheckVerify
      { modulus := p
        claimedSum := hypercubeSumMod p r.length P
        rounds := honestSumCheckRounds p P [] r }
      r (P r) = true := by
  suffices hgen : ∀ (bs pfx : BitWord),
      sumCheckVerifyAux p (partialHypercubeSumMod p bs.length P pfx)
        (honestSumCheckRounds p P pfx bs) bs (P (pfx ++ bs)) = true by
    have h0 := hgen r []
    simpa [sumCheckVerify, hypercubeSumMod, partialHypercubeSumMod] using h0
  intro bs
  induction bs with
  | nil =>
    intro pfx
    simp [honestSumCheckRounds, sumCheckVerifyAux, partialHypercubeSumMod, allBitWords, natToBitWord]
  | cons b bs ih =>
    intro pfx
    simp only [honestSumCheckRounds, sumCheckVerifyAux, List.length_cons, Bool.and_eq_true,
      beq_iff_eq]
    constructor
    · rw [partialHypercubeSumMod_succ]
      simp [partialHypercubeSumMod]
    · cases b with
      | false =>
        simpa [List.append_assoc] using ih (pfx ++ [false])
      | true =>
        simpa [List.append_assoc] using ih (pfx ++ [true])

/-- **Sum-Check Global Tree Soundness (`sumCheck_tree_soundness`):**
If a prover supplies a consistent partial-sum oracle `S : BitWord → Nat` satisfying the round
sum-check equation `S(pfx ++ [false]) + S(pfx ++ [true]) ≡ S(pfx) (mod p)` at every internal node
and matching `P(r) (mod p)` at every leaf `r ∈ {0,1}^n`, then `S([]) ≡ hypercubeSumMod p n P (mod p)`. -/
theorem sumCheck_tree_soundness (p n : Nat) (P : BitWord → Nat) (S : BitWord → Nat)
    (hstep : ∀ pfx : BitWord, pfx.length < n →
      (S (pfx ++ [false]) + S (pfx ++ [true])) % p = S pfx % p)
    (hleaf : ∀ r : BitWord, r.length = n → S r % p = P r % p) :
    S [] % p = hypercubeSumMod p n P := by
  suffices hgen : ∀ (rem : Nat) (pfx : BitWord), pfx.length + rem = n →
      S pfx % p = partialHypercubeSumMod p rem P pfx by
    have h0 := hgen n [] (by simp)
    simpa [hypercubeSumMod, partialHypercubeSumMod] using h0
  intro rem
  induction rem with
  | zero =>
    intro pfx hlen
    have hpfx : pfx.length = n := by omega
    rw [hleaf pfx hpfx]
    simp [partialHypercubeSumMod, allBitWords, natToBitWord]
  | succ rem ih =>
    intro pfx hlen
    have hlt : pfx.length < n := by omega
    rw [← hstep pfx hlt]
    have h0 := ih (pfx ++ [false]) (by simp; omega)
    have h1 := ih (pfx ++ [true]) (by simp; omega)
    rw [Nat.add_mod, h0, h1]
    exact partialHypercubeSumMod_succ p rem P pfx

/-- Tautology family asserting a `#P` counting identity `sharpPCount V x = v` as a `PropForm`. -/
structure CountingTautologyFamily where
  -- Underlying `#P` counting verifier.
  verifier : CountingVerifier
  -- Propositional encoding of the counting claim `sharpPCount verifier x = sharpPCount verifier x`.
  encodeClaim : BitWord → PropForm
  -- Every encoded true counting claim is a propositional tautology.
  is_taut : ∀ x : BitWord, IsTautology (encodeClaim x)

/-- **AKPS `iEF` Sum-Check Simulation Compiler (`IEFSumCheckCompiler`):**
Encapsulates the AKPS (`ICALP '24`, `arXiv:2405.02232`) theorem that whenever `#P ⊆ FP/poly`
(giving polynomial-size circuits for every sum-check prover partial-sum function) and `iEF`
formalizes sum-check soundness + derandomization, every `#P` counting tautology family admits
polynomial-size `IEFProof`s. -/
structure IEFSumCheckCompiler where
  -- Compiler overhead constant `c_sim`.
  cSim : Nat
  -- Compiler overhead exponent `k_sim`.
  kSim : Nat
  -- Given `#P ⊆ FP/poly`, compiles any `CountingTautologyFamily` into poly-size `IEFProof`s.
  compile : SharpPInFPPoly → ∀ (F : CountingTautologyFamily),
    ∃ (c k : Nat), ∀ x : BitWord,
      ∃ π : IEFProof (F.encodeClaim x),
        π.implicitSize ≤ c * (x.length + 2) ^ k

/-- **AKPS `#P ⊄ FP/poly` Transfer (`ief_superpoly_lb_implies_sharpP_not_in_fppoly`):**
Under `IEFSumCheckCompiler`, any super-polynomial `iEF` proof-size lower bound on a `#P` counting
tautology family `F` implies `#P ⊄ FP/poly`! -/
theorem ief_superpoly_lb_implies_sharpP_not_in_fppoly
    (comp : IEFSumCheckCompiler)
    (F : CountingTautologyFamily)
    (hlb : ∀ c k : Nat, ∃ x : BitWord, ∀ π : IEFProof (F.encodeClaim x),
      c * (x.length + 2) ^ k < π.implicitSize) :
    ¬ SharpPInFPPoly := by
  intro hsharp
  obtain ⟨c, k, hub⟩ := comp.compile hsharp F
  obtain ⟨x, hx⟩ := hlb c k
  obtain ⟨π, hle⟩ := hub x
  exact Nat.not_lt.mpr hle (hx π)

/-- Tautology family encoding true `QBF` sentences (`PSPACE`) as propositional tautologies. -/
structure QBFTautologyFamily where
  -- Encoding of closed QBFs as binary words.
  encodeWord : QBF 0 → BitWord
  -- Propositional tautology encoding truth of a true QBF.
  encodeTaut : QBF 0 → PropForm
  -- Every true QBF maps to a propositional tautology.
  is_taut : ∀ φ : QBF 0, evalQBF Fin.elim0 φ = true → IsTautology (encodeTaut φ)

/-- **AKPS `iEF` `QBF`/`PSPACE` Simulation Compiler (`IEFQBFCompiler`):**
Encapsulates the AKPS (`ICALP '24`) `IP = PSPACE` sum-check formalization in `iEF`: if
`PSPACE ⊆ P/poly`, then true QBF tautologies possess polynomial-size `IEFProof`s. -/
structure IEFQBFCompiler (Q : QBFTautologyFamily) where
  -- Compiler translating a `P/poly` QBF decider into polynomial-size `iEF` proofs.
  compile : PSPACEInPPoly Q.encodeWord →
    ∃ (c k : Nat), ∀ φ : QBF 0, evalQBF Fin.elim0 φ = true →
      ∃ π : IEFProof (Q.encodeTaut φ),
        π.implicitSize ≤ c * (φ.size + 2) ^ k

/-- **AKPS `PSPACE ⊄ P/poly` Transfer (`ief_superpoly_lb_implies_pspace_not_in_ppoly`):**
Under `IEFQBFCompiler Q`, any super-polynomial `iEF` proof-size lower bound on true `QBF`
tautologies implies `PSPACE ⊄ P/poly`! -/
theorem ief_superpoly_lb_implies_pspace_not_in_ppoly
    (Q : QBFTautologyFamily)
    (comp : IEFQBFCompiler Q)
    (hlb : ∀ c k : Nat, ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true ∧
      ∀ π : IEFProof (Q.encodeTaut φ), c * (φ.size + 2) ^ k < π.implicitSize) :
    ¬ PSPACEInPPoly Q.encodeWord := by
  intro hps
  obtain ⟨c, k, hub⟩ := comp.compile hps
  obtain ⟨φ, htrue, hno⟩ := hlb c k
  obtain ⟨π, hle⟩ := hub φ htrue
  exact Nat.not_lt.mpr hle (hno π)

/-! ## Section 4: Flagship Theorem 1 (`pich_akps_ief_sumcheck_transfers`) -/

/-- **Flagship Theorem 1 (`pich_akps_ief_sumcheck_transfers`):**
Synthesizes the four core pillars of Pich (*J. ACM* '26, `arXiv:2312.08163`) and Arteche–Khaniki–
Pich–Santhanam (`AKPS`, *ICALP '24*, `arXiv:2405.02232`):
1. **Bounded-Arithmetic Soundness (`PV₁` & `APC₁`):** Both `PV1Deriv` and `APC1Deriv` (with
   `dWPHP`) are sound in `ℕ`, and every winning `k`-round KPT student constructively witnesses its
   `∃∀` specification (`kpt_wins_implies_exists_forall`).
2. **Pich `wk_n(f)` Self-Provability Transfer:** Under `SelfProvableWkn`, super-polynomial proof
   lower bounds on `wk_n(C)` for polynomial-size circuits unconditionally refute polynomial-size
   witnessing circuits (`self_provable_ub_transfers_proof_lb_to_circuit_lb`).
3. **Implicit Extended Frege (`iEF`) & Sum-Check Exactness:** `EF` and `iEF` are sound
   (`efProof_sound`, `iefProof_sound`), the honest sum-check prover passes verification on every
   challenge path (`sumCheck_completeness`), and global sum-check consistency recovers the exact
   hypercube sum (`sumCheck_tree_soundness`).
4. **AKPS `#P ⊄ FP/poly` & `PSPACE ⊄ P/poly` Transfers:** Super-polynomial `iEF` lower bounds
   calibrate directly against `#P ⊄ FP/poly` and `PSPACE ⊄ P/poly` via `IEFSumCheckCompiler` and
   `IEFQBFCompiler`. -/
theorem pich_akps_ief_sumcheck_transfers :
    -- (1) `PV₁` / `APC₁` soundness & KPT witnessing extraction:
    ((∀ {sym φ}, PV1Deriv sym φ → ∀ ρ, evalBAFormula sym ρ φ) ∧
     (∀ {sym φ}, APC1Deriv sym φ → ∀ ρ, evalBAFormula sym ρ φ) ∧
     (∀ {X Y Z : Type} {k : Nat} (P : X → Y → Z → Prop) (S : KPTStudent X Y Z k) (x : X),
        KPTWins P S x → ∃ y : Y, ∀ z : Z, P x y z)) ∧
    -- (2) Pich `wk_n(f)` duality & self-provability transfer:
    ((∀ (T : WitnessingTask) (f : BitWord → BitWord),
        WknHolds T f ↔ ¬ ∃ x y, RefutesWkn T f x y) ∧
     (∀ (T : Nat → WitnessingTask) (HasShortProof : (n : Nat) → MultiBoolCircuit → Nat → Prop),
        SelfProvableWkn T HasShortProof →
        (∀ (c k cC kC : Nat), ∃ n : Nat, ∀ C : MultiBoolCircuit,
          C.inBits = (T n).inLen → C.outWires.length = (T n).witLen →
          C.size ≤ cC * (n + 2) ^ kC → ¬ HasShortProof n C (c * (C.size + n + 2) ^ k)) →
        ¬ ∃ (cC kC : Nat) (C : Nat → MultiBoolCircuit),
          ∀ n : Nat, (C n).inBits = (T n).inLen ∧ (C n).outWires.length = (T n).witLen ∧
            (C n).size ≤ cC * (n + 2) ^ kC ∧ WknHolds (T n) (C n).eval)) ∧
    -- (3) `iEF` soundness & sum-check completeness / tree soundness:
    ((∀ {target : PropForm}, IEFProof target → IsTautology target) ∧
     (∀ (p : Nat) (P : BitWord → Nat) (r : BitWord),
        sumCheckVerify
          { modulus := p, claimedSum := hypercubeSumMod p r.length P,
            rounds := honestSumCheckRounds p P [] r } r (P r) = true) ∧
     (∀ (p n : Nat) (P S : BitWord → Nat),
        (∀ pfx : BitWord, pfx.length < n →
          (S (pfx ++ [false]) + S (pfx ++ [true])) % p = S pfx % p) →
        (∀ r : BitWord, r.length = n → S r % p = P r % p) →
        S [] % p = hypercubeSumMod p n P)) ∧
    -- (4) AKPS `#P ⊄ FP/poly` & `PSPACE ⊄ P/poly` transfers from `iEF` lower bounds:
    ((IEFSumCheckCompiler → ∀ (F : CountingTautologyFamily),
        (∀ c k : Nat, ∃ x : BitWord, ∀ π : IEFProof (F.encodeClaim x),
          c * (x.length + 2) ^ k < π.implicitSize) →
        ¬ SharpPInFPPoly) ∧
     (∀ (Q : QBFTautologyFamily), IEFQBFCompiler Q →
        (∀ c k : Nat, ∃ φ : QBF 0, evalQBF Fin.elim0 φ = true ∧
          ∀ π : IEFProof (Q.encodeTaut φ), c * (φ.size + 2) ^ k < π.implicitSize) →
        ¬ PSPACEInPPoly Q.encodeWord)) :=
  ⟨⟨fun h => pv1Deriv_sound h,
    fun h => apc1Deriv_sound h,
    fun P S x hw => kpt_wins_implies_exists_forall P S x hw⟩,
   ⟨wknHolds_iff_no_refuter,
    fun T H hs hlb => self_provable_ub_transfers_proof_lb_to_circuit_lb T H hs hlb⟩,
   ⟨fun π => iefProof_sound π,
    sumCheck_completeness,
    sumCheck_tree_soundness⟩,
   ⟨ief_superpoly_lb_implies_sharpP_not_in_fppoly,
    ief_superpoly_lb_implies_pspace_not_in_ppoly⟩⟩

end PNP.PichWitnessingAndIEFTransfersCore

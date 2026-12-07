import PNP.HeytingRefutationLattice
import PNP.BinaryBlock
import PNP.BinaryTapeCongruence

/-!
# Core `BinaryMachine` Transducers, Direction 1 (`BinaryMachine → WordExpr`), & Register Compilers

This module provides the foundational definitions and compilers for the bidirectional
polynomial-time equivalence between pure functional `WordExpr` programs
(`PNP.HeytingRefutationLattice.WordExpr`) and clocked 3-symbol single-tape `BinaryMachine`
transducers (`PNP.BinaryMachine.Program`), consumed by `PNP.HeytingFPBinaryBridge`.

## Main Components

1. **Clocked `BinaryMachine` Transducers (`Section 1`):**
   Defines `evalTransducer`, `BMTransducerWitness`, `BMPolyTimeFn`, `InBMFP`, `BMPolyReduces`,
   and `BMDecidableInP` directly over `PNP.BinaryMachine.boundedRun` and tape-head output reading
   (`tapeWord`), proving determinism, clock monotonicity, and exact Mathlib `Turing.TM0` agreement.
2. **Core Functional `WordExpr` & Direction 1 (`Section 2`):**
   Defines `IsCoreWordExpr` / `CorePolyTimeFn` (the 15-constructor pure functional fragment of
   `WordExpr`), proves closure under pairing, bounded bit-folding, and unary polynomial clocks,
   and compiles every clocked `BinaryMachine` transducer or Boolean decider into a `CorePolyTimeFn`
   (`bm_to_coreWordExpr_polyTimeFn`, `bm_to_wordExpr_polyTimeFn`, `bmDecider_to_wordExpr_polyTimeFn`).
3. **Structured Multi-Stack Machine `SProg` → `BinaryMachine` (`Section 3`):**
   Compiles a `k`-stack binary machine (`SProg k`) into relocatable `PNP.BinaryBlock.Block 1`
   programs storing `k` blank-delimited words on the right half-tape (`compileSProg_exec`,
   `bmPolyTimeFn_of_sprog`).
4. **Word-Register Machine `RProg` → `SProg` (`Section 4`):**
   Compiles an `n`-register word machine (`RProg n`, with `clear`, `pushBit`, `popBit`, `revMove`,
   `copyTo`, `appendTo`, `pushFrame`, `popFrame`, and `whilePop`) onto `SProg (n + 4)` with
   explicit quadratic transition overhead (`compileRProg_runs`, `bmPolyTimeFn_of_rprog`).
-/

namespace PNP.HeytingFPBinaryBridge

open PNP.BinaryBlock
open PNP.BinaryTapeCongruence
open PNP.ClockedSearch
open PNP.HeytingRefutationLattice

/-! ## Section 1: Clocked `BinaryMachine` Transducers & `InBMFP` -/

/-- Read the maximal contiguous prefix of Boolean tape cells (`some b`), stopping at the first
blank (`none`) or end of list. -/
def readTapePrefix : List BinaryMachine.Symbol → Word
  | [] => []
  | none :: _ => []
  | some b :: rest => b :: readTapePrefix rest

/-- Read the output word written on a `BinaryMachine` tape starting at the tape head and moving
right until the first blank cell. -/
def tapeWord (t : BinaryMachine.TapeData) : Word :=
  readTapePrefix (t.2.1 :: t.2.2)

/-- Adding trailing blanks does not change `readTapePrefix`. -/
theorem readTapePrefix_append_blanks (xs : List BinaryMachine.Symbol) (n : Nat) :
    readTapePrefix (xs ++ List.replicate n none) = readTapePrefix xs := by
  induction xs with
  | nil =>
      cases n <;> rfl
  | cons s rest ih =>
      cases s with
      | none => rfl
      | some b => exact congrArg (b :: ·) ih

/-- Reading a word mapped with `some` followed by a blank recovers the word verbatim. -/
theorem readTapePrefix_map_some_cons_none (w : Word) (rest : List BinaryMachine.Symbol) :
    readTapePrefix (w.map some ++ none :: rest) = w := by
  induction w with
  | nil => rfl
  | cons b ws ih => exact congrArg (b :: ·) ih

/-- `tapeWord` depends only on the underlying Mathlib `Turing.Tape` (invariant under blank
padding on either half-tape). -/
theorem tapeWord_of_toConfig_eq {c d : BinaryMachine.Config}
    (h : BinaryMachine.toConfig c = BinaryMachine.toConfig d) :
    tapeWord c.2 = tapeWord d.2 := by
  have hhead : c.2.2.1 = d.2.2.1 := BinaryTapeCongruence.head_eq h
  have hright : Turing.ListBlank.mk c.2.2.2 = Turing.ListBlank.mk d.2.2.2 :=
    congrArg (fun cfg => cfg.Tape.right) h
  have hrel := Quotient.exact hright
  have hr : readTapePrefix c.2.2.2 = readTapePrefix d.2.2.2 := by
    have hdef : (default : BinaryMachine.Symbol) = none := rfl
    rcases hrel with ⟨n, hn⟩ | ⟨n, hn⟩
    · rw [hn, hdef, readTapePrefix_append_blanks]
    · rw [hn, hdef, readTapePrefix_append_blanks]
  unfold tapeWord
  rw [hhead]
  cases d.2.2.1 with
  | none => rfl
  | some b => exact congrArg (b :: ·) hr

/-- Explicit halt-opcode check (`ins.2 = 0`) for a `BinaryMachine` transducer configuration. -/
def isHaltConfig (p : BinaryMachine.Program) (c : BinaryMachine.Config) : Bool :=
  match BinaryMachine.lookup p c.1 c.2.2.1 with
  | some ins => ins.2 == 0
  | none => false

/-- Word-transducer output of a halted `BinaryMachine` configuration: returns `some (tapeWord c.2)`
when the machine is positioned on an explicit halt opcode (`0`), and `none` otherwise. -/
def haltWordOutput (p : BinaryMachine.Program) (c : BinaryMachine.Config) : Option Word :=
  if isHaltConfig p c then some (tapeWord c.2) else none

/-- An explicit transducer halt configuration has no outgoing transition. -/
theorem haltWordOutput_halts (p : BinaryMachine.Program) (c : BinaryMachine.Config) {w : Word}
    (h : haltWordOutput p c = some w) : BinaryMachine.step p c = none := by
  unfold haltWordOutput isHaltConfig at h
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at h
  | some ins =>
      simp only [hl] at h
      by_cases ho : ins.2 = 0
      · simp [BinaryMachine.step, hl, ho, BinaryMachine.action]
      · simp [ho] at h

/-- Transducer output is invariant under blank-padding equivalence of configurations. -/
theorem haltWordOutput_of_toConfig_eq (p : BinaryMachine.Program) {c d : BinaryMachine.Config}
    (h : BinaryMachine.toConfig c = BinaryMachine.toConfig d) :
    haltWordOutput p c = haltWordOutput p d := by
  have hq := BinaryTapeCongruence.label_eq h
  have hh := BinaryTapeCongruence.head_eq h
  have ht := tapeWord_of_toConfig_eq h
  simp only [haltWordOutput, isHaltConfig, hq, hh, ht]
  rfl

/-- Bounded word-transducer evaluation of `BinaryMachine.Program` `p` on input `x` with transition
budget `fuel`. -/
def evalTransducer (p : BinaryMachine.Program) (input : Word) (fuel : Nat) : Option Word :=
  haltWordOutput p (BinaryMachine.boundedRun p fuel (BinaryMachine.initial input)).1

/-- Exact operational characterization of `evalTransducer`: `evalTransducer p input fuel = some w`
iff `p` halts within at most `fuel` physical transitions with `w` at the tape head. -/
theorem evalTransducer_spec (p : BinaryMachine.Program) (input : Word) (fuel : Nat) (w : Word) :
    evalTransducer p input fuel = some w ↔
      ∃ t ≤ fuel, ∃ final,
        Executes (BinaryMachine.step p) (BinaryMachine.initial input) t final ∧
        haltWordOutput p final = some w := by
  constructor
  · intro h
    exact ⟨_, BinaryMachine.boundedRun_count_le p fuel _, _,
      BinaryMachine.boundedRun_executes p fuel _, h⟩
  · rintro ⟨t, ht, final, he, ho⟩
    unfold evalTransducer
    rw [BinaryMachine.boundedRun_eq,
      run_of_executes_to_halt _ he (haltWordOutput_halts p final ho) fuel ht]
    exact ho

/-- Every successful `evalTransducer` run certifies an exact Mathlib `Turing.TM0` derivation on
the physical 3-symbol machine `BinaryMachine.machine p` within the stated transition budget. -/
theorem evalTransducer_actual_transitions (p : BinaryMachine.Program) (input : Word) (fuel : Nat)
    {w : Word} (h : evalTransducer p input fuel = some w) :
    ∃ t ≤ fuel, ∃ final,
      Executes (Turing.TM0.step (BinaryMachine.machine p))
        (Turing.TM0.init (input.map some)) t final ∧
      Turing.TM0.step (BinaryMachine.machine p) final = none := by
  obtain ⟨t, ht, final, he, ho⟩ := (evalTransducer_spec p input fuel w).mp h
  refine ⟨t, ht, BinaryMachine.toConfig final, ?_, ?_⟩
  · simpa only [BinaryMachine.initial_corresponds] using BinaryMachine.executes_toTM0 p he
  · rw [← BinaryMachine.step_corresponds, haltWordOutput_halts p final ho]
    rfl

/-- Concrete polynomial-time clocked `BinaryMachine` transducer witness for `f : Word → Word`. -/
structure BMTransducerWitness (f : Word → Word) where
  -- Finite 3-symbol transition table.
  prog : BinaryMachine.Program
  -- Leading polynomial coefficient of the physical transition clock.
  coeff : Nat
  -- Polynomial degree of the physical transition clock.
  deg : Nat
  -- Exact transducer correctness within `coeff * (|x| + 1) ^ deg` physical transitions.
  spec : ∀ x : Word, evalTransducer prog x (coeff * (x.length + 1) ^ deg) = some (f x)

/-- Uniform polynomial-time computability of `f : Word → Word` by a clocked `BinaryMachine`
transducer. -/
def BMPolyTimeFn (f : Word → Word) : Prop := Nonempty (BMTransducerWitness f)

/-- Extensionality for `BMPolyTimeFn`. -/
theorem BMPolyTimeFn.of_eq {f g : Word → Word} (hf : BMPolyTimeFn f) (heq : ∀ x, f x = g x) :
    BMPolyTimeFn g := by
  rcases hf with ⟨w⟩
  exact ⟨⟨w.prog, w.coeff, w.deg, fun x => by simpa only [heq x] using w.spec x⟩⟩

/-- Convert a transducer clocked by `c * (|x| + 2) ^ k` into a `BMPolyTimeFn` witness
clocked by `(c * 2 ^ k) * (|x| + 1) ^ k`. -/
theorem bmPolyTimeFn_of_add_two {f : Word → Word} (p : BinaryMachine.Program) (c k : Nat)
    (hspec : ∀ x : Word, evalTransducer p x (c * (x.length + 2) ^ k) = some (f x)) :
    BMPolyTimeFn f := by
  refine ⟨⟨p, c * 2 ^ k, k, fun x => ?_⟩⟩
  obtain ⟨t, ht, final, hex, hhalt⟩ := (evalTransducer_spec p x _ (f x)).mp (hspec x)
  apply (evalTransducer_spec p x _ (f x)).mpr
  refine ⟨t, le_trans ht ?_, final, hex, hhalt⟩
  have hbase : x.length + 2 ≤ 2 * (x.length + 1) := by omega
  have hpow : (x.length + 2) ^ k ≤ 2 ^ k * (x.length + 1) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hbase k
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c hpow

/-- Binary polynomial-time `BinaryMachine` computability via `pairWord`. -/
def BMPolyTimeFn2 (g : Word → Word → Word) : Prop :=
  BMPolyTimeFn (fun z => g (fstWord z) (sndWord z))

/-- Polynomial-time `BinaryMachine` Boolean predicate on pairs `(x, y)` via `pairWord`. -/
def BMPolyTimeBoolFn2 (p : Word → Word → Bool) : Prop :=
  BMPolyTimeFn (fun z => [p (fstWord z) (sndWord z)])

/-- Concrete polynomial-time clocked `BinaryMachine` Boolean decider witness (`BinaryMachine.evaluate`). -/
structure BMDeciderWitness (L : Word → Bool) where
  -- Finite 3-symbol transition table.
  prog : BinaryMachine.Program
  -- Leading polynomial coefficient of the physical transition clock.
  coeff : Nat
  -- Polynomial degree of the physical transition clock.
  deg : Nat
  -- Exact decider correctness within `coeff * (|x| + 1) ^ deg` physical transitions.
  spec : ∀ x : Word, BinaryMachine.evaluate prog x (coeff * (x.length + 1) ^ deg) = some (L x)

/-- Uniform polynomial-time Boolean decidability on a clocked `BinaryMachine`. -/
def BMDecidableInP (L : Word → Bool) : Prop := Nonempty (BMDeciderWitness L)

/-- Uniform deterministic polynomial-time search solvability by a physical clocked
`BinaryMachine` transducer. -/
def InBMFP (S : SearchProblem) : Prop :=
  ∃ f : Word → Word, BMPolyTimeFn f ∧ ∀ x : Word, S.rel x (f x)

/-- Polynomial-time Levin/many-one search reduction (`R ≤_BM S`) witnessed by physical clocked
`BinaryMachine` transducers `(f, g)`. -/
def BMPolyReduces (R S : SearchProblem) : Prop :=
  ∃ (f : Word → Word) (g : Word → Word → Word),
    BMPolyTimeFn f ∧ BMPolyTimeFn2 g ∧ ∀ x w : Word, S.rel (f x) w → R.rel x (g x w)

/-! ## Section 2: Core Functional `WordExpr` & Direction 1 (`BinaryMachine → WordExpr`) -/

section Direction1

/-- Predicate selecting the 15 pure functional constructors of `WordExpr`
(excluding the three external-VM escape hatches `callBounded`, `simBinary`, `simZeroRAM`). -/
def IsCoreWordExpr : WordExpr → Bool
  | .var _ | .const _ => true
  | .consBit _ e | .headBit e | .tailW e | .isNil e | .fstE e | .sndE e | .binLenE e => IsCoreWordExpr e
  | .eqWord e₁ e₂ | .letE e₁ e₂ | .appendE e₁ e₂ | .pairE e₁ e₂ => IsCoreWordExpr e₁ && IsCoreWordExpr e₂
  | .ite c t f | .loopBits c t f => IsCoreWordExpr c && IsCoreWordExpr t && IsCoreWordExpr f
  | .callBounded _ _ _ | .simBinary _ _ _ | .simZeroRAM _ _ _ => false

/-- Polynomial-time witness whose program lies in the pure functional fragment `IsCoreWordExpr`. -/
structure CorePolyWitness (f : Word → Word) extends PolyWitness f where
  core : IsCoreWordExpr prog = true

/-- Uniform polynomial-time computability in the pure functional fragment of `WordExpr`. -/
def CorePolyTimeFn (f : Word → Word) : Prop := Nonempty (CorePolyWitness f)

/-- Every `CorePolyTimeFn` is in particular a `HeytingRefutationLattice.PolyTimeFn`. -/
theorem CorePolyTimeFn.toPolyTimeFn {f : Word → Word} (hf : CorePolyTimeFn f) : PolyTimeFn f :=
  let ⟨w⟩ := hf; ⟨w.toPolyWitness⟩

/-- Extensionality for `CorePolyTimeFn`. -/
theorem CorePolyTimeFn.of_eq {f g : Word → Word} (hf : CorePolyTimeFn f) (heq : ∀ x, f x = g x) :
    CorePolyTimeFn g :=
  let ⟨w⟩ := hf
  ⟨⟨⟨w.prog, w.closed, w.coeff, w.deg, fun x => by simpa only [heq x] using w.spec x⟩, w.core⟩⟩

private theorem evalExpr_const_ok {fuel : Nat} {env : List Word} {w : Word} (h : w.length + 1 ≤ fuel) :
    evalExpr fuel env (.const w) = some (w, fuel - 1 - w.length) := by
  cases fuel with | zero => omega | succ f' => simp [evalExpr, show w.length ≤ f' by omega]

private theorem evalExpr_var_ok {fuel : Nat} {env : List Word} {i : Nat} {v : Word}
    (hv : env[i]?.getD [] = v) (h : v.length + 1 ≤ fuel) :
    evalExpr fuel env (.var i) = some (v, fuel - 1 - v.length) := by
  cases fuel with | zero => omega | succ f' => simp [evalExpr, hv, show v.length ≤ f' by omega]

private theorem evalExpr_fstE_ok {fuel : Nat} {env : List Word} {e : WordExpr} {v : Word} {r : Nat}
    (hf : 1 ≤ fuel) (he : evalExpr (fuel - 1) env e = some (v, r)) (hr : v.length < r) :
    evalExpr fuel env (.fstE e) = some (fstWord v, r - (v.length + 1)) := by
  cases fuel with | zero => omega | succ f' => simp only [Nat.add_sub_cancel] at he; simp [evalExpr, he, hr]

private theorem evalExpr_pairE_ok {fuel : Nat} {env : List Word} {e₁ e₂ : WordExpr}
    {v₁ v₂ : Word} {r₁ r₂ : Nat} (hf : 1 ≤ fuel)
    (h1 : evalExpr (fuel - 1) env e₁ = some (v₁, r₁))
    (h2 : evalExpr r₁ env e₂ = some (v₂, r₂)) (hr : 2 * v₁.length + v₂.length < r₂) :
    evalExpr fuel env (.pairE e₁ e₂) = some (pairWord v₁ v₂, r₂ - (2 * v₁.length + v₂.length + 1)) := by
  cases fuel with
  | zero => omega
  | succ f' => simp only [Nat.add_sub_cancel] at h1; simp [evalExpr, h1, Nat.min_eq_left (evalExpr_rem_le h1), h2, hr]

/-- The identity word function lies in `CorePolyTimeFn`. -/
theorem core_id : CorePolyTimeFn (fun x => x) :=
  ⟨⟨⟨.var 0, by decide, 1, 1, fun x => ⟨0, by rw [Nat.one_mul, Nat.pow_one]; simp [evalExpr]⟩⟩, rfl⟩⟩

/-- Every constant word function lies in `CorePolyTimeFn`. -/
theorem core_const (w : Word) : CorePolyTimeFn (fun _ => w) :=
  ⟨⟨⟨.const w, rfl, w.length + 1, 0, fun _ => ⟨0, by simp [evalExpr]⟩⟩, rfl⟩⟩

/-- Prepending a fixed bit lies in `CorePolyTimeFn`. -/
theorem core_consBit (b : Bool) : CorePolyTimeFn (fun x => b :: x) :=
  ⟨⟨⟨.consBit b (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, by
    rw [Nat.pow_one, show 3 * (x.length + 1) = (3 * x.length + 2) + 1 by omega]
    simp [evalExpr, show x.length ≤ 3 * x.length + 1 by omega, show 3 * x.length + 1 - x.length = (2 * x.length) + 1 by omega]⟩⟩, rfl⟩⟩

/-- Extracting the head bit as a singleton word lies in `CorePolyTimeFn`. -/
theorem core_headBit : CorePolyTimeFn (fun x => match x with | [] => [] | b :: _ => [b]) :=
  ⟨⟨⟨.headBit (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, by
    rw [Nat.pow_one, show 3 * (x.length + 1) = (3 * x.length + 2) + 1 by omega]
    simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some, show x.length ≤ 3 * x.length + 1 by omega,
      ↓reduceIte, show 3 * x.length + 1 - x.length = (2 * x.length) + 1 by omega]; rfl⟩⟩, rfl⟩⟩

/-- Dropping the first bit (`List.tail`) lies in `CorePolyTimeFn`. -/
theorem core_tailW : CorePolyTimeFn (fun x => x.tail) :=
  ⟨⟨⟨.tailW (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, by
    rw [Nat.pow_one, show 3 * (x.length + 1) = (3 * x.length + 2) + 1 by omega]
    simp [evalExpr, show x.length ≤ 3 * x.length + 1 by omega, show 3 * x.length + 1 - x.length = (2 * x.length) + 1 by omega]⟩⟩, rfl⟩⟩

/-- Testing word emptiness (`List.isEmpty`) lies in `CorePolyTimeFn`. -/
theorem core_isNil : CorePolyTimeFn (fun x => [x.isEmpty]) :=
  ⟨⟨⟨.isNil (.var 0), rfl, 3, 1, fun x => ⟨2 * x.length, by
    rw [Nat.pow_one, show 3 * (x.length + 1) = (3 * x.length + 2) + 1 by omega]
    simp [evalExpr, show x.length ≤ 3 * x.length + 1 by omega, show 3 * x.length + 1 - x.length = (2 * x.length) + 1 by omega]⟩⟩, rfl⟩⟩

/-- First projection `fstWord` lies in `CorePolyTimeFn`. -/
theorem core_fst : CorePolyTimeFn fstWord :=
  ⟨⟨⟨.fstE (.var 0), rfl, 4, 1, fun x => ⟨2 * x.length + 1, by
    rw [Nat.pow_one, show 4 * (x.length + 1) = (4 * x.length + 3) + 1 by omega]
    simp [evalExpr, show x.length ≤ 4 * x.length + 2 by omega, show x.length < 4 * x.length + 2 - x.length by omega,
      show 4 * x.length + 2 - x.length - (x.length + 1) = 2 * x.length + 1 by omega]⟩⟩, rfl⟩⟩

/-- Second projection `sndWord` lies in `CorePolyTimeFn`. -/
theorem core_snd : CorePolyTimeFn sndWord :=
  ⟨⟨⟨.sndE (.var 0), rfl, 4, 1, fun x => ⟨2 * x.length + 1, by
    rw [Nat.pow_one, show 4 * (x.length + 1) = (4 * x.length + 3) + 1 by omega]
    simp [evalExpr, show x.length ≤ 4 * x.length + 2 by omega, show x.length < 4 * x.length + 2 - x.length by omega,
      show 4 * x.length + 2 - x.length - (x.length + 1) = 2 * x.length + 1 by omega]⟩⟩, rfl⟩⟩

/-- Composition closure of `CorePolyTimeFn`. -/
theorem core_comp {f g : Word → Word} (hg : CorePolyTimeFn g) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => g (f x)) := by
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  let C := wf.coeff + wg.coeff * (wf.coeff + 1) ^ wg.deg + 2; let D := max wf.deg (wf.deg * wg.deg)
  refine ⟨⟨⟨.letE wf.prog wg.prog, by simp [IsClosed, wf.closed, isClosed_mono (by omega : 1 ≤ 2) wg.closed], C, D, fun x => ?_⟩,
    by simp [IsCoreWordExpr, wf.core, wg.core]⟩⟩
  let n := x.length + 1; have hn : 1 ≤ n := Nat.succ_pos _
  have h1 : wf.coeff * n ^ wf.deg ≤ wf.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
  have h2 : wg.coeff * ((f x).length + 1) ^ wg.deg ≤ wg.coeff * (wf.coeff + 1) ^ wg.deg * n ^ D :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ (wf.len_le x)) _))
      (le_trans (poly_comp_bound wf.coeff wf.deg wg.coeff wg.deg n hn)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))))
  have h1p : 1 ≤ n ^ D := nat_pow_pos hn D
  have htot : wf.coeff * n ^ wf.deg + wg.coeff * ((f x).length + 1) ^ wg.deg + 1 ≤ C * n ^ D := by
    change _ ≤ (wf.coeff + wg.coeff * (wf.coeff + 1) ^ wg.deg + 2) * n ^ D; simp only [Nat.add_mul]; omega
  obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wf.toPolyWitness x
    (by omega : wf.coeff * n ^ wf.deg + wg.coeff * ((f x).length + 1) ^ wg.deg ≤ C * n ^ D - 1)
  obtain ⟨r₂, hr₂, _, _⟩ := polyWitness_eval_margin wg.toPolyWitness (f x)
    (by omega : wg.coeff * ((f x).length + 1) ^ wg.deg + 0 ≤ min r₁ (C * n ^ D - 1))
  refine ⟨r₂, ?_⟩; rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
  simp only [evalExpr, hr₁, evalExpr_closed1 _ wg.prog wg.closed (f x) [x], hr₂]

/-- Prepending a fixed bit after a `CorePolyTimeFn` function. -/
theorem core_consBit_of {f : Word → Word} (hf : CorePolyTimeFn f) (b : Bool) : CorePolyTimeFn (fun x => b :: f x) :=
  core_comp (core_consBit b) hf
private theorem core_headBit_of {f : Word →
  Word} (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) := core_comp core_headBit hf
/-- Applying `List.tail` after a `CorePolyTimeFn` function. -/
theorem core_tailW_of {f : Word → Word} (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun x => (f x).tail) := core_comp core_tailW hf
/-- Applying `List.isEmpty` after a `CorePolyTimeFn` function. -/
theorem core_isNil_of {f : Word → Word} (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun x => [(f x).isEmpty]) := core_comp core_isNil hf
/-- Applying `fstWord` after a `CorePolyTimeFn` function. -/
theorem core_fst_of {f : Word → Word} (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun x => fstWord (f x)) := core_comp core_fst hf
/-- Applying `sndWord` after a `CorePolyTimeFn` function. -/
theorem core_snd_of {f : Word → Word} (hf : CorePolyTimeFn f) : CorePolyTimeFn (fun x => sndWord (f x)) := core_comp core_snd hf

private theorem core_bin {f g : Word → Word} {op : Word → Word → Word} {ctor : WordExpr → WordExpr → WordExpr}
    {cF cG : Nat} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g)
    (hclosed : ∀ e₁ e₂, IsClosed 1 e₁ = true → IsClosed 1 e₂ = true → IsClosed 1 (ctor e₁ e₂) = true)
    (hcore : ∀ e₁ e₂, IsCoreWordExpr e₁ = true → IsCoreWordExpr e₂ = true → IsCoreWordExpr (ctor e₁ e₂) = true)
    (heval : ∀ (fuel : Nat) (x : Word) (e₁ e₂ : WordExpr) (v₁ v₂ : Word) (r₁ r₂ : Nat),
      evalExpr fuel [x] e₁ = some (v₁, r₁) → evalExpr (min r₁ fuel) [x] e₂ = some (v₂, r₂) →
      cF * v₁.length + cG * v₂.length < r₂ →
      ∃ r, evalExpr (fuel + 1) [x] (ctor e₁ e₂) = some (op v₁ v₂, r)) :
    CorePolyTimeFn (fun x => op (f x) (g x)) := by
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  let C := (cF + 1) * wf.coeff + (cG + 1) * wg.coeff + 3; let D := max wf.deg wg.deg
  refine ⟨⟨⟨ctor wf.prog wg.prog, hclosed _ _ wf.closed wg.closed, C, D, fun x => ?_⟩, hcore _ _ wf.core wg.core⟩⟩
  let n := x.length + 1; have hn : 1 ≤ n := Nat.succ_pos _; have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
  let Bf := wf.coeff * n ^ wf.deg; let Bg := wg.coeff * n ^ wg.deg
  have hBf : Bf ≤ wf.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
  have hBg : Bg ≤ wg.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _))
  have hsum : Bf + (Bg + (cF * Bf + cG * Bg + 1)) + 1 ≤ C * n ^ D := by
    have h1f : (cF + 1) * Bf ≤ (cF + 1) * wf.coeff * n ^ D := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hBf
    have h1g : (cG + 1) * Bg ≤ (cG + 1) * wg.coeff * n ^ D := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hBg
    change _ ≤ ((cF + 1) * wf.coeff + (cG + 1) * wg.coeff + 3) * n ^ D
    simp only [Nat.add_mul, Nat.one_mul] at h1f h1g ⊢; omega
  obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wf.toPolyWitness x (by omega : Bf + (Bg + (cF * Bf + cG * Bg + 1)) ≤ C * n ^ D - 1)
  obtain ⟨r₂, hr₂, hr₂m, _⟩ := polyWitness_eval_margin wg.toPolyWitness x
    (by omega : Bg + (cF * Bf + cG * Bg + 1) ≤ min r₁ (C * n ^ D - 1))
  have hfx : (f x).length ≤ Bf := wf.len_le x
  have hgx : (g x).length ≤ Bg := wg.len_le x
  have hcost : cF * (f x).length + cG * (g x).length < r₂ := by
    have := Nat.mul_le_mul_left cF hfx; have := Nat.mul_le_mul_left cG hgx; omega
  rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
  exact heval (C * n ^ D - 1) x wf.prog wg.prog (f x) (g x) r₁ r₂ hr₁ hr₂ hcost

/-- Self-delimiting pairing `pairWord` of two `CorePolyTimeFn` functions. -/
theorem core_pair {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => pairWord (f x) (g x)) :=
  core_bin (op := pairWord) (cF := 2) (cG := 1) (ctor := .pairE) hf hg (by intro _ _ h1 h2; simp [IsClosed, h1, h2])
    (by intro _ _ h1 h2; simp [IsCoreWordExpr, h1, h2])
    (fun _ _ _ _ v₁ v₂ _ r₂ h1 h2 hc => ⟨r₂ - (2 * v₁.length + v₂.length + 1),
      by simp only [evalExpr, h1, h2, show 2 * v₁.length + v₂.length < r₂ by omega, ↓reduceIte]⟩)

/-- Concatenation of two `CorePolyTimeFn` functions. -/
theorem core_append {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => f x ++ g x) :=
  core_bin (op := fun a b => a ++ b) (cF := 1) (cG := 1) (ctor := .appendE) hf hg (by intro _ _ h1 h2; simp [IsClosed, h1, h2])
    (by intro _ _ h1 h2; simp [IsCoreWordExpr, h1, h2])
    (fun _ _ _ _ v₁ v₂ _ r₂ h1 h2 hc => ⟨r₂ - (v₁.length + v₂.length + 1),
      by simp only [evalExpr, h1, h2, show v₁.length + v₂.length < r₂ by omega, ↓reduceIte]⟩)

/-- Equality test of two `CorePolyTimeFn` functions. -/
theorem core_eq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [f x == g x]) :=
  core_bin (op := fun a b => [a == b]) (cF := 1) (cG := 0) (ctor := .eqWord) hf hg (by intro _ _ h1 h2; simp [IsClosed, h1, h2])
    (by intro _ _ h1 h2; simp [IsCoreWordExpr, h1, h2])
    (fun _ _ _ _ v₁ v₂ _ r₂ h1 h2 hc => ⟨r₂ - (min v₁.length v₂.length + 1), by
      have := Nat.min_le_left v₁.length v₂.length
      simp only [evalExpr, h1, h2, show min v₁.length v₂.length < r₂ by omega, ↓reduceIte]⟩)

/-- Conditional branching on a singleton Boolean `CorePolyTimeFn` predicate. -/
theorem core_ite {c t f : Word → Word} (hc : CorePolyTimeFn c) (ht : CorePolyTimeFn t) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => if (c x).head? == some true then t x else f x) := by
  rcases hc with ⟨wc⟩; rcases ht with ⟨wt⟩; rcases hf with ⟨wf⟩
  let C := wc.coeff + wt.coeff + wf.coeff + 2; let D := max wc.deg (max wt.deg wf.deg)
  refine ⟨⟨⟨.ite wc.prog wt.prog wf.prog, by simp [IsClosed, wc.closed, wt.closed, wf.closed], C, D, fun x => ?_⟩,
    by simp [IsCoreWordExpr, wc.core, wt.core, wf.core]⟩⟩
  let n := x.length + 1; have hn : 1 ≤ n := Nat.succ_pos _; have h1 : 1 ≤ n ^ D := nat_pow_pos hn D
  let Bc := wc.coeff * n ^ wc.deg; let Bt := wt.coeff * n ^ wt.deg; let Bf := wf.coeff * n ^ wf.deg
  have hBc : Bc ≤ wc.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
  have hBt : Bt ≤ wt.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hBf : Bf ≤ wf.coeff * n ^ D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hsum : Bc + (Bt + Bf) + 1 ≤ C * n ^ D := by change _ ≤ (wc.coeff + wt.coeff + wf.coeff + 2) * n ^ D; simp only [Nat.add_mul]; omega
  obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wc.toPolyWitness x (by omega : Bc + (Bt + Bf) ≤ C * n ^ D - 1)
  rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]
  by_cases hcond : ((c x).head? == some true) = true
  · obtain ⟨r₂, hr₂, _, _⟩ := polyWitness_eval_margin wt.toPolyWitness x (by omega : Bt + 0 ≤ min r₁ (C * n ^ D - 1))
    exact ⟨r₂, by simp only [evalExpr, hr₁, hcond, ↓reduceIte, hr₂]⟩
  · obtain ⟨r₂, hr₂, _, _⟩ := polyWitness_eval_margin wf.toPolyWitness x (by omega : Bf + 0 ≤ min r₁ (C * n ^ D - 1))
    exact ⟨r₂, by simp only [evalExpr, hr₁, hcond, Bool.false_eq_true, ↓reduceIte, hr₂]⟩

/-- Conditional branching on a `[b]`-valued `CorePolyTimeFn` Boolean predicate. -/
theorem core_iteBool {p : Word → Bool} {t f : Word → Word}
    (hp : CorePolyTimeFn (fun x => [p x])) (ht : CorePolyTimeFn t) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => if p x then t x else f x) :=
  (core_ite hp ht hf).of_eq fun x => by cases p x <;> rfl

private theorem evalExpr_stepPair_ok (f' : Nat) (b : Bool) (acc u : Word)
    (hf : 5 * acc.length + 3 * u.length + 12 ≤ f') :
    evalExpr (f' - 1) ([b] :: acc :: [u]) (.pairE (.var 0) (.pairE (.var 1) (.var 2))) =
      some (pairWord [b] (pairWord acc u), f' - 12 - 5 * acc.length - 3 * u.length) := by
  have hp1_len := pairWord_length acc u
  have hp1 := evalExpr_pairE_ok (fuel := f' - 4) (by omega)
    (evalExpr_var_ok (env := [b] :: acc :: [u]) (i := 1) (v := acc) rfl (fuel := f' - 5) (by omega))
    (evalExpr_var_ok (env := [b] :: acc :: [u]) (i := 2) (v := u) rfl (fuel := f' - 5 - 1 - acc.length) (by omega))
    (by omega)
  rw [show f' - 5 - 1 - acc.length - 1 - u.length - (2 * acc.length + u.length + 1) =
    f' - 8 - 3 * acc.length - 2 * u.length by omega] at hp1
  have hb := evalExpr_var_ok (env := [b] :: acc :: [u]) (i := 0) (v := [b]) rfl (fuel := f' - 2)
    (by simp only [List.length_singleton]; omega)
  rw [show f' - 2 - 1 - ([b] : Word).length = f' - 4 by simp only [List.length_singleton]; omega] at hb
  have hp2 := evalExpr_pairE_ok (fuel := f' - 1) (by omega) hb hp1 (by simp only [List.length_singleton, hp1_len]; omega)
  rwa [show f' - 8 - 3 * acc.length - 2 * u.length - (2 * ([b] : Word).length + (pairWord acc u).length + 1) =
    f' - 12 - 5 * acc.length - 3 * u.length by simp only [List.length_singleton, hp1_len]; omega] at hp2

private theorem core_evalLoop_foldl {stepFn : Bool → Word → Word → Word}
    (wStep : PolyWitness (fun p =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (u : Word) (P : Word → Prop) (B : Nat)
    (hB : ∀ b acc, P acc → acc.length ≤ B ∧ P (stepFn b acc u)) :
    ∀ (xs : List Bool) (acc : Word) (fuel : Nat), P acc →
      xs.length * (5 * B + 3 * u.length + wStep.coeff * (2 * B + u.length + 5) ^ wStep.deg + 25 + 1) ≤ fuel →
      ∃ r, evalLoop fuel [u] xs acc (.letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) wStep.prog) =
        some (xs.foldl (fun a b => stepFn b a u) acc, r) := by
  intro xs; induction xs with
  | nil => intro acc fuel _ _; exact ⟨fuel, by simp only [evalLoop, List.foldl_nil]⟩
  | cons b bs ih =>
      intro acc fuel hP hfuel
      let T := wStep.coeff * (2 * B + u.length + 5) ^ wStep.deg
      let S := 5 * B + 3 * u.length + T + 25
      have ⟨hlen_acc, hP_next⟩ := hB b acc hP
      have hfuel_cons : S + 1 + bs.length * (S + 1) ≤ fuel := by
        change (b :: bs).length * (S + 1) ≤ fuel at hfuel
        rw [List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm] at hfuel; exact hfuel
      let f' := fuel - 1
      let p2 := pairWord [b] (pairWord acc u)
      have hp2_len : p2.length = 2 * acc.length + u.length + 4 := by
        simp only [p2, pairWord_length, List.length_singleton]; omega
      have hfuel_ge : S + 1 ≤ fuel := Nat.le_trans (Nat.le_add_right _ _) hfuel_cons
      have hp2_ev := evalExpr_stepPair_ok f' b acc u (by dsimp only [f', S]; omega)
      have hcoeff : wStep.coeff * (p2.length + 1) ^ wStep.deg ≤ T :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      have hmargin : wStep.coeff * (p2.length + 1) ^ wStep.deg + bs.length * (S + 1) ≤
          f' - 12 - 5 * acc.length - 3 * u.length := by
        dsimp only [f', S] at hfuel_cons ⊢; omega
      obtain ⟨r₀, hr₀, hr₀m, _⟩ := polyWitness_eval_margin wStep p2 hmargin
      rw [show stepFn ((fstWord p2).headD false) (fstWord (sndWord p2)) (sndWord (sndWord p2)) =
        stepFn b acc u by simp only [p2, fstWord_pairWord, sndWord_pairWord, List.headD_cons]] at hr₀
      have hbody : evalExpr f' ([b] :: acc :: [u])
          (.letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) wStep.prog) =
          some (stepFn b acc u, r₀) := by
        have hf' : f' = (f' - 1) + 1 := by dsimp only [f', S] at hfuel_ge ⊢; omega
        conv_lhs => rw [hf']
        rw [evalExpr, hp2_ev]
        dsimp only
        rw [min_eq_left (by omega : f' - 12 - 5 * acc.length - 3 * u.length ≤ f' - 1),
          evalExpr_closed1 _ wStep.prog wStep.closed _ [[b], acc, u]]
        exact hr₀
      have hfin_fuel : bs.length * (S + 1) ≤ f' := by dsimp only [f'] at hfuel_cons ⊢; omega
      obtain ⟨rfin, hrfin⟩ := ih (stepFn b acc u) (min r₀ f') hP_next (le_min hr₀m hfin_fuel)
      refine ⟨rfin, ?_⟩
      conv_lhs => rw [show fuel = f' + 1 by dsimp only [f', S] at hfuel_ge ⊢; omega]
      simp only [evalLoop, hbody]; exact hrfin

/-- Bounded bit-fold combinator in `CorePolyTimeFn` preserving a polynomially sized invariant. -/
theorem core_loopBits_bounded {xsFn initFn : Word → Word} {stepFn : Bool → Word → Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (P : Word → Word → Prop) (cB kB : Nat) (hP0 : ∀ u, P u (initFn u))
    (hPstep : ∀ u b acc, P u acc → acc.length ≤ cB * (u.length + 1) ^ kB ∧ P u (stepFn b acc u)) :
    CorePolyTimeFn (fun u => (xsFn u).foldl (fun a b => stepFn b a u) (initFn u)) := by
  rcases hxs with ⟨wxs⟩; rcases hinit with ⟨winit⟩; rcases hstep with ⟨wstep⟩
  let kB' := max kB 1; let K := 2 * cB + 6
  let C_S := 5 * cB + 3 + wstep.coeff * K ^ wstep.deg + 26; let d_S := max kB' (kB' * wstep.deg)
  let D := max (max wxs.deg winit.deg) (wxs.deg + d_S); let C := wxs.coeff + winit.coeff + wxs.coeff * C_S + 2
  refine ⟨⟨⟨.loopBits wxs.prog winit.prog (.letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) wstep.prog),
    by simp [IsClosed, wxs.closed, winit.closed, isClosed_mono (by omega : 1 ≤ 4) wstep.closed], C, D, fun u => ?_⟩,
    by simp [IsCoreWordExpr, wxs.core, winit.core, wstep.core]⟩⟩
  let n := u.length + 1; have hn : 1 ≤ n := Nat.succ_pos _; have h1D : 1 ≤ n ^ D := nat_pow_pos hn D
  let B := cB * n ^ kB; let S := 5 * B + 3 * u.length + wstep.coeff * (2 * B + u.length + 5) ^ wstep.deg + 25
  have h1_kB' : 1 ≤ n ^ kB' := nat_pow_pos hn kB'; have hn_kB' : n ≤ n ^ kB' := Nat.le_self_pow (by omega) n
  have hB_le : B ≤ cB * n ^ kB' := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
  have harg : 2 * B + u.length + 5 ≤ K * n ^ kB' := by
    have : 2 * B ≤ (2 * cB) * n ^ kB' := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hB_le
    change _ ≤ (2 * cB + 6) * n ^ kB'; simp only [Nat.add_mul]; omega
  have hst_pow : wstep.coeff * (2 * B + u.length + 5) ^ wstep.deg ≤ wstep.coeff * K ^ wstep.deg * n ^ d_S :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)) (by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
  have hS_le : S + 1 ≤ C_S * n ^ d_S := by
    have h1d := nat_pow_pos hn d_S; have hk'd := Nat.pow_le_pow_right hn (le_max_left kB' (kB' * wstep.deg))
    have h5B : 5 * B ≤ (5 * cB) * n ^ d_S := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 5 (le_trans hB_le (Nat.mul_le_mul_left _ hk'd))
    have h3u : 3 * u.length ≤ 3 * n ^ d_S := by have : u.length ≤ n ^ d_S := le_trans (by omega) (le_trans hn_kB' hk'd); omega
    change _ ≤ (5 * cB + 3 + wstep.coeff * K ^ wstep.deg + 26) * n ^ d_S; simp only [Nat.add_mul]; clear * - h5B h3u hst_pow h1d; omega
  have hloop_le : (xsFn u).length * (S + 1) ≤ (wxs.coeff * C_S) * n ^ D := by
    have h1 := Nat.mul_le_mul (wxs.len_le u) hS_le; rw [poly_mul_le] at h1
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
  have hxs_le : wxs.coeff * n ^ wxs.deg ≤ wxs.coeff * n ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hinit_le : winit.coeff * n ^ winit.deg ≤ winit.coeff * n ^ D :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_trans (le_max_right _ _) (le_max_left _ _)))
  have htot : wxs.coeff * n ^ wxs.deg + winit.coeff * n ^ winit.deg + (xsFn u).length * (S + 1) + 1 ≤ C * n ^ D := by
    change _ ≤ (wxs.coeff + winit.coeff + wxs.coeff * C_S + 2) * n ^ D; simp only [Nat.add_mul]; omega
  obtain ⟨r₁, hr₁, _, hm₁⟩ := polyWitness_eval_margin wxs.toPolyWitness u
    (by omega : wxs.coeff * n ^ wxs.deg + (winit.coeff * n ^ winit.deg + (xsFn u).length * (S + 1)) ≤ C * n ^ D - 1)
  obtain ⟨r₂, hr₂, _, hm₂⟩ := polyWitness_eval_margin winit.toPolyWitness u
    (by omega : winit.coeff * n ^ winit.deg + (xsFn u).length * (S + 1) ≤ min r₁ (C * n ^ D - 1))
  obtain ⟨rfin, hrfin⟩ := core_evalLoop_foldl wstep.toPolyWitness u (P u) B (hPstep u) (xsFn u) (initFn u) (min r₂ (C * n ^ D - 1))
    (hP0 u) (by change (xsFn u).length * (S + 1) ≤ _; exact le_min (le_trans hm₂ (min_le_left _ _)) (by omega))
  exact ⟨rfin, by rw [show C * n ^ D = (C * n ^ D - 1) + 1 by omega]; simp only [evalExpr, hr₁, hr₂]; exact hrfin⟩

private theorem core_reverse : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc; if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of hrem) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) with | nil => rfl | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil => intro rem out u h; cases rem with
        | nil => rfl | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih => intro rem out u h; cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]; simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Unary-length multiplication `List.replicate (a.length * b.length) true` in `CorePolyTimeFn`. -/
theorem core_unaryLenMul {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => List.replicate ((f x).length * (g x).length) true) := by
  have hrep_g : CorePolyTimeFn (fun x => List.replicate (g x).length true) := by
    let step : Bool → Word → Word → Word := fun _ acc _ =>
      let rem := fstWord acc; if rem.isEmpty then acc else pairWord rem.tail (true :: sndWord acc)
    have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
    have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
      (core_ite (core_isNil_of (core_fst_of hacc)) hacc (core_pair (core_tailW_of (core_fst_of hacc))
        (core_consBit_of (core_snd_of hacc) true))).of_eq fun p => by
        dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
    rcases hg with ⟨wg⟩
    have hloop := core_loopBits_bounded ⟨wg⟩ (core_pair ⟨wg⟩ (core_const [])) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (g u).length)
      (3 * wg.coeff + 2) wg.deg (fun u => ⟨g u, [], rfl, Nat.add_zero _⟩)
      (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
        subst hacc; have hgl := wg.len_le u; have h1 : 1 ≤ (u.length + 1) ^ wg.deg := nat_pow_pos (Nat.succ_pos _) wg.deg
        refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
        | cons _ rs => exact ⟨rs, true :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons],
            by simp only [List.length_cons] at hl ⊢; omega⟩)
    have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
        xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (List.replicate rem.length true ++ out) := by
      intro xs; induction xs with
      | nil => intro rem out u h; cases rem with
          | nil => rfl | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
      | cons _ xs ih => intro rem out u h; cases rem with
          | nil => simp only [List.length_nil, List.length_cons] at h; cases h
          | cons _ rs =>
              simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
              rw [ih rs (true :: out) u (Nat.succ.inj h)]
              simp only [List.length_cons, List.replicate_succ', List.append_assoc, List.singleton_append]
    exact (core_snd_of hloop).of_eq fun x => by
      simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold (g x) (g x) [] x rfl)
  rcases hf with ⟨wf⟩; rcases hg with ⟨wg⟩
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc; if rem.isEmpty then acc else pairWord rem.tail (List.replicate (g u).length true ++ sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc (core_pair (core_tailW_of (core_fst_of hacc))
      (core_append (core_comp hrep_g (core_snd_of core_snd)) (core_snd_of hacc)))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop := core_loopBits_bounded ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, rem.length ≤ (f u).length ∧
      acc = pairWord rem out ∧ out.length ≤ ((f u).length - rem.length) * (g u).length)
    (2 * wf.coeff + wf.coeff * wg.coeff + 2) (wf.deg + wg.deg) (fun u => ⟨f u, [], le_rfl, rfl, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, out, hrl, hacc, ho⟩ => by
      subst hacc; have hfl := wf.len_le u; have hgl := wg.len_le u; have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ (wf.deg + wg.deg) := nat_pow_pos hn _
      have hpf : (u.length + 1) ^ wf.deg ≤ (u.length + 1) ^ (wf.deg + wg.deg) :=
        Nat.pow_le_pow_right hn (Nat.le_add_right _ _)
      have hprod : (f u).length * (g u).length ≤ (wf.coeff * wg.coeff) * (u.length + 1) ^ (wf.deg + wg.deg) := by
        simpa only [poly_mul_le] using Nat.mul_le_mul hfl hgl
      have hmul_le : ((f u).length - rem.length) * (g u).length ≤ (f u).length * (g u).length :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
                 have := Nat.mul_le_mul_left wf.coeff hpf; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, Nat.zero_le _, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], ho⟩
      | cons _ rs =>
          refine ⟨rs, List.replicate (g u).length true ++ out, by simp only [List.length_cons] at hrl; omega,
            by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons], ?_⟩
          have hsub : (f u).length - rs.length = ((f u).length - (rs.length + 1)) + 1 := by
            simp only [List.length_cons] at hrl; omega
          simp only [List.length_cons] at ho
          rw [List.length_append, List.length_replicate, hsub, Nat.add_mul, Nat.one_mul]; omega)
  have hfold : ∀ (u xs rem out : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate (rem.length * (g u).length) true ++ out) := by
    intro u xs; induction xs with
    | nil => intro rem out h; cases rem with
        | nil => simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, List.replicate_zero, List.nil_append]
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih => intro rem out h; cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs _ (Nat.succ.inj h)]
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul, List.replicate_add, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x (f x) (f x) [] rfl)

/-- Unary polynomial clock budget `List.replicate (c * (|x| + 1)^d) true` in `CorePolyTimeFn`. -/
theorem core_polyBudget (c d : Nat) :
    CorePolyTimeFn (fun x => List.replicate (c * (x.length + 1) ^ d) true) := by
  induction d with
  | zero => simpa only [Nat.pow_zero, Nat.mul_one] using core_const (List.replicate c true)
  | succ d ih => simpa only [List.length_replicate, List.length_cons, Nat.pow_succ,
      Nat.mul_assoc] using core_unaryLenMul ih (core_consBit true)

/-- Unary polynomial clock budget composed with a `CorePolyTimeFn` argument. -/
theorem core_polyBudget_of {fcw fa : Word → Word} (hcw : CorePolyTimeFn fcw) (ha : CorePolyTimeFn fa) (d : Nat) :
    CorePolyTimeFn (fun x => List.replicate (((fcw x).length + 1) * ((fa x).length + 1) ^ d) true) := by
  induction d with
  | zero => simpa [List.length_replicate] using core_unaryLenMul (core_consBit_of hcw true) (core_const [true])
  | succ d ih => simpa only [List.length_replicate, List.length_cons, Nat.pow_succ,
      Nat.mul_assoc] using core_unaryLenMul ih (core_consBit_of ha true)

/-- Fixed 2-bit encoding of a 3-symbol `BinaryMachine.Symbol`. -/
def encSym : BinaryMachine.Symbol → Word
  | none => [false, false]
  | some false => [true, false]
  | some true => [true, true]

/-- Concatenate 2-bit encodings of a list of tape symbols. -/
def encSymList : List BinaryMachine.Symbol → Word
  | [] => []
  | s :: ss => encSym s ++ encSymList ss

/-- Every 2-bit encoded tape symbol has length `2`. -/
@[simp] theorem encSym_length (s : BinaryMachine.Symbol) : (encSym s).length = 2 := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Encoding a list of `m` tape symbols produces a word of length `2 * m`. -/
@[simp] theorem encSymList_length (ss : List BinaryMachine.Symbol) :
    (encSymList ss).length = 2 * ss.length := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      simp only [encSymList, List.length_append, encSym_length, ih, List.length_cons]
      omega

/-- Pop the leading 2-bit encoded symbol from an `encSymList`, yielding blank `[false, false]`
on the empty half-tape. -/
def popSymW (w : Word) : Word × Word :=
  if w.isEmpty then ([false, false], [])
  else ([w.headD false, w.tail.headD false], w.tail.tail)

/-- Popping a symbol from an empty encoded half-tape yields blank. -/
@[simp] theorem popSymW_nil : popSymW [] = (encSym none, []) := rfl

/-- Popping a symbol from `encSym s ++ encSymList ss` recovers `(encSym s, encSymList ss)`. -/
@[simp] theorem popSymW_cons (s : BinaryMachine.Symbol) (ss : List BinaryMachine.Symbol) :
    popSymW (encSym s ++ encSymList ss) = (encSym s, encSymList ss) := by
  cases s with
  | none => rfl
  | some b => cases b <;> rfl

/-- Encode a `BinaryMachine.Config = (q, (L, h, R))` as a single self-delimiting `Word`. -/
def encCfg (c : BinaryMachine.Config) : Word :=
  pairWord (List.replicate c.1 true)
    (pairWord (encSymList c.2.1)
      (pairWord (encSym c.2.2.1) (encSymList c.2.2.2)))

/-- Exact word length of an encoded `BinaryMachine.Config`. -/
theorem encCfg_length (c : BinaryMachine.Config) :
    (encCfg c).length = 2 * c.1 + 4 * c.2.1.length + 2 * c.2.2.2.length + 7 := by
  simp only [encCfg, pairWord_length, List.length_replicate, encSymList_length, encSym_length]
  omega

/-- Single-step `left` tape action on encoded `(L, h, R)` triple `pairWord L (pairWord h R)`. -/
def leftTapeW (tW : Word) : Word :=
  let lW := fstWord tW
  let hrW := sndWord tW
  let hW := fstWord hrW
  let rW := sndWord hrW
  let p := popSymW lW
  pairWord p.2 (pairWord p.1 (hW ++ rW))

/-- Single-step `right` tape action on encoded `(L, h, R)` triple `pairWord L (pairWord h R)`. -/
def rightTapeW (tW : Word) : Word :=
  let lW := fstWord tW
  let hrW := sndWord tW
  let hW := fstWord hrW
  let rW := sndWord hrW
  let p := popSymW rW
  pairWord (hW ++ lW) (pairWord p.1 p.2)

/-- Single-step `write s` tape action on encoded `(L, h, R)` triple. -/
def writeTapeW (s : BinaryMachine.Symbol) (tW : Word) : Word :=
  let lW := fstWord tW
  let hrW := sndWord tW
  let rW := sndWord hrW
  pairWord lW (pairWord (encSym s) rW)

/-- `leftTapeW` commutes with encoded `BinaryMachine.Tape` triples. -/
theorem leftTapeW_enc (t : BinaryMachine.TapeData) :
    leftTapeW (pairWord (encSymList t.1) (pairWord (encSym t.2.1) (encSymList t.2.2))) =
      pairWord (encSymList (BinaryMachine.left t).1)
        (pairWord (encSym (BinaryMachine.left t).2.1)
          (encSymList (BinaryMachine.left t).2.2)) := by
  rcases t with ⟨l, h, r⟩
  cases l with
  | nil => simp [leftTapeW, BinaryMachine.left, encSymList]
  | cons s ls => simp [leftTapeW, BinaryMachine.left, encSymList]

/-- `rightTapeW` commutes with encoded `BinaryMachine.Tape` triples. -/
theorem rightTapeW_enc (t : BinaryMachine.TapeData) :
    rightTapeW (pairWord (encSymList t.1) (pairWord (encSym t.2.1) (encSymList t.2.2))) =
      pairWord (encSymList (BinaryMachine.right t).1)
        (pairWord (encSym (BinaryMachine.right t).2.1)
          (encSymList (BinaryMachine.right t).2.2)) := by
  rcases t with ⟨l, h, r⟩
  cases r with
  | nil => simp [rightTapeW, BinaryMachine.right, encSymList]
  | cons s rs => simp [rightTapeW, BinaryMachine.right, encSymList]

/-- `writeTapeW` commutes with encoded `BinaryMachine.Tape` triples. -/
theorem writeTapeW_enc (s : BinaryMachine.Symbol) (t : BinaryMachine.TapeData) :
    writeTapeW s (pairWord (encSymList t.1) (pairWord (encSym t.2.1) (encSymList t.2.2))) =
      pairWord (encSymList (BinaryMachine.write s t).1)
        (pairWord (encSym (BinaryMachine.write s t).2.1)
          (encSymList (BinaryMachine.write s t).2.2)) := by
  rcases t with ⟨l, h, r⟩
  simp [writeTapeW, BinaryMachine.write]

private theorem core_popSymW_fst : CorePolyTimeFn (fun w => (popSymW w).1) :=
  (core_ite core_isNil (core_const [false, false])
    (core_ite core_headBit
      (core_ite (core_headBit_of core_tailW) (core_const [true, true]) (core_const [true, false]))
      (core_ite (core_headBit_of core_tailW) (core_const [false, true]) (core_const [false, false])))).of_eq fun w => by
    cases w with | nil => rfl | cons b₁ ws => cases ws with | nil => cases b₁ <;> rfl | cons b₂ _ => cases b₁ <;> cases b₂ <;> rfl

private theorem core_popSymW_snd : CorePolyTimeFn (fun w => (popSymW w).2) :=
  (core_ite core_isNil (core_const []) (core_tailW_of core_tailW)).of_eq fun w => by cases w <;> rfl

/-- Encoded tape left-shift `leftTapeW` lies in `CorePolyTimeFn`. -/
theorem core_leftTapeW : CorePolyTimeFn leftTapeW :=
  core_pair (core_comp core_popSymW_snd core_fst)
    (core_pair (core_comp core_popSymW_fst core_fst) (core_append (core_fst_of core_snd) (core_snd_of core_snd)))

/-- Encoded tape right-shift `rightTapeW` lies in `CorePolyTimeFn`. -/
theorem core_rightTapeW : CorePolyTimeFn rightTapeW :=
  core_pair (core_append (core_fst_of core_snd) core_fst)
    (core_pair (core_comp core_popSymW_fst (core_snd_of core_snd)) (core_comp core_popSymW_snd (core_snd_of core_snd)))

/-- Encoded tape write `writeTapeW` lies in `CorePolyTimeFn`. -/
theorem core_writeTapeW (s : BinaryMachine.Symbol) : CorePolyTimeFn (writeTapeW s) :=
  core_pair core_fst (core_pair (core_const (encSym s)) (core_snd_of core_snd))

/-- Execute one encoded `BinaryMachine.Instruction` `(q', op)` on encoded config `cfgW`, leaving
`cfgW` unchanged if the instruction halts or is invalid. -/
def execInstrW (plen : Nat) (ins : BinaryMachine.Instruction) (cfgW : Word) : Word :=
  if ins.1 < plen then
    if ins.2 = 1 then pairWord (List.replicate ins.1 true) (leftTapeW (sndWord cfgW))
    else if ins.2 = 2 then pairWord (List.replicate ins.1 true) (rightTapeW (sndWord cfgW))
    else if ins.2 = 3 then pairWord (List.replicate ins.1 true) (writeTapeW none (sndWord cfgW))
    else if ins.2 = 4 then pairWord (List.replicate ins.1 true) (writeTapeW (some false) (sndWord cfgW))
    else if ins.2 = 5 then pairWord (List.replicate ins.1 true) (writeTapeW (some true) (sndWord cfgW))
    else cfgW
  else cfgW

private theorem core_execInstrW (plen : Nat) (ins : BinaryMachine.Instruction) :
    CorePolyTimeFn (execInstrW plen ins) := by
  unfold execInstrW; split_ifs
  · exact core_pair (core_const _) (core_comp core_leftTapeW core_snd)
  · exact core_pair (core_const _) (core_comp core_rightTapeW core_snd)
  · exact core_pair (core_const _) (core_comp (core_writeTapeW none) core_snd)
  · exact core_pair (core_const _) (core_comp (core_writeTapeW (some false)) core_snd)
  · exact core_pair (core_const _) (core_comp (core_writeTapeW (some true)) core_snd)
  · exact core_id
  · exact core_id

/-- Dispatch on the 3 possible head symbols for a fixed state `q` of `p`. -/
def stepStateW (p : BinaryMachine.Program) (q : Nat) (cfgW : Word) : Word :=
  let hW := fstWord (sndWord (sndWord cfgW))
  if hW == encSym none then
    match BinaryMachine.lookup p q none with | none => cfgW | some ins => execInstrW p.length ins cfgW
  else if hW == encSym (some false) then
    match BinaryMachine.lookup p q (some false) with | none => cfgW | some ins => execInstrW p.length ins cfgW
  else if hW == encSym (some true) then
    match BinaryMachine.lookup p q (some true) with | none => cfgW | some ins => execInstrW p.length ins cfgW
  else cfgW

private theorem core_stepStateW (p : BinaryMachine.Program) (q : Nat) : CorePolyTimeFn (stepStateW p q) := by
  have hh : CorePolyTimeFn (fun c => fstWord (sndWord (sndWord c))) := core_fst_of (core_snd_of core_snd)
  have hb (s : BinaryMachine.Symbol) : CorePolyTimeFn
    (fun c => match BinaryMachine.lookup p q s with | none => c | some ins => execInstrW p.length ins c) := by
    cases BinaryMachine.lookup p q s with | none => exact core_id | some ins => exact core_execInstrW p.length ins
  exact core_iteBool (core_eq hh (core_const (encSym none))) (hb none)
    (core_iteBool (core_eq hh (core_const (encSym (some false)))) (hb (some false))
      (core_iteBool (core_eq hh (core_const (encSym (some true)))) (hb (some true)) core_id))

/-- Finite-state table dispatch over states `0, …, n - 1` of fixed program `p`. -/
def tickWFrom (p : BinaryMachine.Program) : Nat → Word → Word
  | 0, cfgW => cfgW
  | q + 1, cfgW => if fstWord cfgW == List.replicate q true then stepStateW p q cfgW else tickWFrom p q cfgW

/-- Single absorbing transition of fixed `p` on encoded configurations. -/
def tickW (p : BinaryMachine.Program) (cfgW : Word) : Word := tickWFrom p p.length cfgW

private theorem core_tickWFrom (p : BinaryMachine.Program) : ∀ n : Nat, CorePolyTimeFn (tickWFrom p n)
  | 0 => core_id
  | q + 1 => core_iteBool (core_eq core_fst (core_const (List.replicate q true))) (core_stepStateW p q) (core_tickWFrom p q)

private theorem core_tickW (p : BinaryMachine.Program) : CorePolyTimeFn (tickW p) := core_tickWFrom p p.length

private theorem execInstrW_enc (p : BinaryMachine.Program) (q : Nat) (t : BinaryMachine.TapeData)
    (ins : BinaryMachine.Instruction) :
    execInstrW p.length ins (encCfg (q, t)) =
      match (if ins.1 < p.length then (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) with
      | none => encCfg (q, t)
      | some c' => encCfg c' := by
  unfold execInstrW
  split_ifs with hlt h1 h2 h3 h4 h5
  · rw [h1]; simp only [encCfg, sndWord_pairWord]; exact congrArg (pairWord (List.replicate ins.1 true)) (leftTapeW_enc t)
  · rw [h2]; simp only [encCfg, sndWord_pairWord]; exact congrArg (pairWord (List.replicate ins.1 true)) (rightTapeW_enc t)
  · rw [h3]; simp only [encCfg, sndWord_pairWord]; exact congrArg (pairWord (List.replicate ins.1 true)) (writeTapeW_enc none t)
  · rw [h4]; simp only [encCfg, sndWord_pairWord]; exact congrArg (pairWord (List.replicate ins.1 true)) (writeTapeW_enc (some false) t)
  · rw [h5]; simp only [encCfg, sndWord_pairWord]; exact congrArg (pairWord (List.replicate ins.1 true)) (writeTapeW_enc (some true) t)
  · simp only [BinaryMachine.action, h1, h2, h3, h4, h5, ↓reduceIte, Option.map_none]
  · rfl

private theorem stepStateW_enc (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    stepStateW p c.1 (encCfg c) = encCfg (BinaryMachine.tick p (c, 0)).1 := by
  rcases c with ⟨q, t⟩
  have h1 : stepStateW p q (encCfg (q, t)) =
      match BinaryMachine.lookup p q t.2.1 with
      | none => encCfg (q, t)
      | some ins => execInstrW p.length ins (encCfg (q, t)) := by
    unfold stepStateW
    simp only [encCfg, fstWord_pairWord, sndWord_pairWord]
    rcases t with ⟨l, none | false | true, r⟩
    · simp only [encSym, beq_self_eq_true, ↓reduceIte]
    · simp only [encSym, show ([true, false] == [false, false]) = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [encSym, show ([true, true] == [false, false]) = false from rfl,
        show ([true, true] == [true, false]) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rw [h1]
  unfold BinaryMachine.tick BinaryMachine.step
  cases hl : BinaryMachine.lookup p q t.2.1 with
  | none => rfl
  | some ins =>
      simp only [Option.bind_some]
      rw [execInstrW_enc p q t ins]
      cases (if ins.1 < p.length then (BinaryMachine.action ins.2 t).map (ins.1, ·) else none) <;> rfl

private theorem tickWFrom_enc (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    ∀ n : Nat, (c.1 < n → tickWFrom p n (encCfg c) = encCfg (BinaryMachine.tick p (c, 0)).1) ∧
      (n ≤ c.1 → tickWFrom p n (encCfg c) = encCfg c)
  | 0 => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl⟩
  | q + 1 => by
      have ih := tickWFrom_enc p c q
      constructor
      · intro hlt
        unfold tickWFrom
        simp only [encCfg, fstWord_pairWord]
        by_cases hq : c.1 = q
        · subst hq
          simp only [beq_self_eq_true, ↓reduceIte]
          exact stepStateW_enc p c
        · have hne : (List.replicate c.1 true == List.replicate q true) = false := by
            rw [beq_eq_false_iff_ne]
            intro heq
            exact hq (by simpa using congrArg List.length heq)
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact ih.1 (by omega)
      · intro hge
        unfold tickWFrom
        simp only [encCfg, fstWord_pairWord]
        have hne : (List.replicate c.1 true == List.replicate q true) = false := by
          rw [beq_eq_false_iff_ne]
          intro heq
          have : c.1 = q := by simpa using congrArg List.length heq
          omega
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ih.2 (by omega)

private theorem tickW_enc (p : BinaryMachine.Program) (c : BinaryMachine.Config) :
    tickW p (encCfg c) = encCfg (BinaryMachine.tick p (c, 0)).1 := by
  by_cases hlt : c.1 < p.length
  · exact (tickWFrom_enc p c p.length).1 hlt
  · have hge : p.length ≤ c.1 := Nat.le_of_not_lt hlt
    rw [tickW, (tickWFrom_enc p c p.length).2 hge]
    unfold BinaryMachine.tick BinaryMachine.step BinaryMachine.lookup
    rw [List.getElem?_eq_none hge]
    rfl

/-- `BinaryMachine.boundedRun` transition step helper preserving configuration encoding. -/
theorem tick_fst_indep (p : BinaryMachine.Program) (c : BinaryMachine.Config) (n : Nat) :
    (BinaryMachine.tick p (c, n)).1 = (BinaryMachine.tick p (c, 0)).1 := by
  unfold BinaryMachine.tick
  cases BinaryMachine.step p c <;> rfl

private theorem action_len_le {op : Nat} {t t' : BinaryMachine.TapeData}
    (h : BinaryMachine.action op t = some t') :
    t'.1.length + t'.2.2.length ≤ t.1.length + t.2.2.length + 1 := by
  unfold BinaryMachine.action at h
  split_ifs at h with h1 h2 h3 h4 h5 <;> cases h
  · rcases t with ⟨l, c, r⟩; cases l <;>
      simp only [BinaryMachine.left, List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] <;> omega
  · rcases t with ⟨l, c, r⟩; cases r <;>
      simp only [BinaryMachine.right, List.tail_nil, List.tail_cons, List.length_nil, List.length_cons] <;> omega
  · simp only [BinaryMachine.write]; omega
  · simp only [BinaryMachine.write]; omega
  · simp only [BinaryMachine.write]; omega

private theorem boundedRun_tape_len_le (p : BinaryMachine.Program) (x : Word) :
    ∀ m : Nat,
      let c := (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1
      c.1 ≤ p.length ∧ c.2.1.length + c.2.2.2.length ≤ x.length + m
  | 0 => ⟨Nat.zero_le _, by
      change (BinaryMachine.initial x).2.1.length + (BinaryMachine.initial x).2.2.2.length ≤ x.length + 0
      cases x with
      | nil => simp only [BinaryMachine.initial, List.map_nil, List.tail_nil, List.length_nil, Nat.zero_add, le_rfl]
      | cons _ _ => simp only [BinaryMachine.initial, List.map_cons, List.tail_cons, List.length_nil,
          List.length_cons, List.length_map, Nat.zero_add, Nat.le_succ]⟩
  | m + 1 => by
      have ih := boundedRun_tape_len_le p x m
      rw [BinaryMachine.boundedRun_succ]
      unfold BinaryMachine.tick
      cases hs : BinaryMachine.step p (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1 with
      | none => exact ⟨ih.1, Nat.le_succ_of_le ih.2⟩
      | some c' =>
          unfold BinaryMachine.step at hs
          obtain ⟨ins, _, hif⟩ := Option.bind_eq_some_iff.mp hs
          split at hif
          · rename_i hlt
            obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hif
            exact ⟨Nat.le_of_lt hlt, le_trans (action_len_le ha) (Nat.succ_le_succ ih.2)⟩
          · cases hif

private def initSymsStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (true :: rem.headD false :: out)

private theorem initSymsStep_core :
    CorePolyTimeFn (fun p : Word => initSymsStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hout := core_snd_of hacc
  refine (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
    (core_ite (core_headBit_of hrem) (core_consBit_of (core_consBit_of hout true) true)
      (core_consBit_of (core_consBit_of hout false) true)))).of_eq fun p => ?_
  unfold initSymsStep; cases fstWord (fstWord (sndWord p)) with | nil => simp | cons b _ => cases b <;> simp

private theorem foldl_initSymsStep (xs : Word) :
    ∀ (rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => initSymsStep b a u) (pairWord rem out) =
        pairWord [] (encSymList (rem.reverse.map some) ++ out) := by
  induction xs with
  | nil => intro rem out u hlen; cases rem with | nil => simp [encSymList] | cons _ _ => simp at hlen
  | cons hd xs ih =>
      intro rem out u hlen; cases rem with
      | nil => simp at hlen
      | cons b rs =>
          rw [List.foldl_cons, show initSymsStep hd (pairWord (b :: rs) out) u = pairWord rs (true :: b :: out) by simp [initSymsStep],
            ih rs (true :: b :: out) u (by simpa using hlen)]
          have hcat : ∀ l₁ l₂, encSymList (l₁ ++ l₂) = encSymList l₁ ++ encSymList l₂ := by
            intro l₁ l₂; induction l₁ with | nil => rfl | cons s ss ihs => simp [encSymList, ihs, List.append_assoc]
          simp only [List.reverse_cons, List.map_append, List.map_singleton, hcat, List.append_assoc, encSymList]; cases b <;> rfl

/-- Encoding the initial `BinaryMachine.Config` of input `x` lies in `CorePolyTimeFn`. -/
theorem core_initCfgW : CorePolyTimeFn (fun x : Word => encCfg (BinaryMachine.initial x)) := by
  have hsyms : CorePolyTimeFn (fun x : Word => encSymList (x.map some)) := by
    let P : Word → Word → Prop := fun u acc => ∃ rem out, acc = pairWord rem out ∧ 2 * rem.length + out.length = 2 * u.length
    have hloop := core_loopBits_bounded core_reverse (core_pair core_reverse (core_const [])) initSymsStep_core P 5 1
      (fun x => ⟨x.reverse, [], rfl, by simp only [List.length_nil, List.length_reverse, Nat.add_zero]⟩)
      (fun u _ acc ⟨rem, out, hacc, hinv⟩ => by
        subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], out, by simp only [initSymsStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hinv⟩
        | cons r rs =>
            exact ⟨rs, true :: r :: out,
              by simp only [initSymsStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
              by simp only [List.length_cons] at hinv ⊢; omega⟩)
    exact (core_snd_of hloop).of_eq fun x => by
      rw [foldl_initSymsStep x.reverse x.reverse [] x rfl]
      simp only [List.reverse_reverse, List.append_nil, sndWord_pairWord]
  exact (core_pair (core_const []) (core_pair (core_const [])
    (core_pair (core_comp core_popSymW_fst hsyms) (core_comp core_popSymW_snd hsyms)))).of_eq fun x => by
    cases x <;> simp only [BinaryMachine.initial, encCfg, encSymList, List.map_nil, List.map_cons,
      popSymW_nil, popSymW_cons, List.head?_nil, List.head?_cons, Option.getD_none, Option.getD_some,
      List.tail_nil, List.tail_cons, List.replicate_zero]

/-- Step body for bounded `BinaryMachine` simulation in `WordExpr`. -/
private def runStepW (p : BinaryMachine.Program) (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc; let cfgW := sndWord acc
  if rem.isEmpty then acc else pairWord rem.tail (tickW p cfgW)

private theorem runStepW_core (p : BinaryMachine.Program) :
    CorePolyTimeFn (fun z : Word => runStepW p ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
  have hacc : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
  refine (core_ite (core_isNil_of (core_fst_of hacc)) hacc
    (core_pair (core_tailW_of (core_fst_of hacc)) (core_comp (core_tickW p) (core_snd_of hacc)))).of_eq fun z => ?_
  unfold runStepW; cases fstWord (fstWord (sndWord z)) with
  | nil => simp only [List.isEmpty_nil, List.head?_cons, beq_self_eq_true, ↓reduceIte]
  | cons _ _ => simp only [List.isEmpty_cons, List.head?_cons, Option.some.injEq, Bool.false_eq_true,
      beq_iff_eq, ↓reduceIte]

private theorem foldl_runStepW (p : BinaryMachine.Program) (x : Word) :
    ∀ (k m : Nat),
      (List.replicate k true).foldl (fun a b => runStepW p b a x)
        (pairWord (List.replicate k true) (encCfg (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1)) =
      pairWord [] (encCfg (BinaryMachine.boundedRun p (m + k) (BinaryMachine.initial x)).1) := by
  intro k; induction k with
  | zero => intro m; rfl
  | succ k ih =>
      intro m; rw [List.replicate_succ, List.foldl_cons]
      have hst : runStepW p true (pairWord (true :: List.replicate k true) (encCfg (BinaryMachine.boundedRun p m
        (BinaryMachine.initial x)).1)) x =
          pairWord (List.replicate k true) (encCfg (BinaryMachine.boundedRun p (m + 1) (BinaryMachine.initial x)).1) := by
        simp only [runStepW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.tail_cons, tickW_enc]
        rw [← tick_fst_indep p _ (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).2, ← BinaryMachine.boundedRun_succ]
      rw [hst]; simpa only [Nat.add_assoc, Nat.add_comm 1 k] using ih (m + 1)

/-- Simulating `c * (|x| + 1) ^ k` transitions of a fixed `BinaryMachine.Program` produces the
encoded final configuration in `CorePolyTimeFn`. -/
theorem corePolyTimeFn_runBMConfig (p : BinaryMachine.Program) (c k : Nat) :
    CorePolyTimeFn (fun x : Word =>
      encCfg (BinaryMachine.boundedRun p (c * (x.length + 1) ^ k) (BinaryMachine.initial x)).1) := by
  let B (x : Word) := c * (x.length + 1) ^ k
  let P : Word → Word → Prop := fun x acc =>
    ∃ m, m ≤ B x ∧ acc = pairWord (List.replicate (B x - m) true)
      (encCfg (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1)
  have hbud := core_polyBudget c k
  have hloop := core_loopBits_bounded hbud (core_pair hbud core_initCfgW) (runStepW_core p) P (6 * c + 2 * p.length + 14) (max k 1)
    (fun x => ⟨0, Nat.zero_le _, by rw [Nat.sub_zero]; rfl⟩)
    (fun x _ acc ⟨m, hm, hacc⟩ => by
      subst hacc; have hlen := boundedRun_tape_len_le p x m
      have hcfg_len : (encCfg (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).1).length ≤
          2 * p.length + 4 * (x.length + B x) + 7 := by rw [encCfg_length]; omega
      have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _; have h1_pow := nat_pow_pos hnx (max k 1)
      have hBx : B x ≤ c * (x.length + 1) ^ max k 1 := Nat.mul_le_mul_left c (Nat.pow_le_pow_right hnx (le_max_left _ _))
      have hpow_1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := Nat.le_self_pow (by omega) _
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, List.length_replicate, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
        have h2p : (2 * p.length) ≤ (2 * p.length) * (x.length + 1) ^ max k 1 := Nat.le_mul_of_pos_right _ h1_pow
        have h14 : 14 ≤ 14 * (x.length + 1) ^ max k 1 := Nat.le_mul_of_pos_right _ h1_pow
        omega
      · cases hsub : B x - m with
        | zero => exact ⟨m, hm, by simp only [runStepW, fstWord_pairWord, List.replicate_zero, List.isEmpty_nil, ↓reduceIte, hsub]⟩
        | succ d =>
            refine ⟨m + 1, by omega, ?_⟩
            simp only [runStepW, fstWord_pairWord, sndWord_pairWord, List.replicate_succ, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, tickW_enc]
            rw [← tick_fst_indep p _ (BinaryMachine.boundedRun p m (BinaryMachine.initial x)).2, ← BinaryMachine.boundedRun_succ,
              show B x - (m + 1) = d by omega])
  exact (core_snd_of hloop).of_eq fun x => by
    have h := foldl_runStepW p x (B x) 0
    have h0 : (BinaryMachine.boundedRun p 0 (BinaryMachine.initial x)).1 = BinaryMachine.initial x := rfl
    rw [h0, Nat.zero_add] at h
    exact (congrArg sndWord h).trans (sndWord_pairWord _ _)

/-- Simulating `c * (|x| + 1) ^ k` transitions of a fixed `BinaryMachine.Program` produces the
encoded final configuration in `PolyTimeFn`. -/
theorem polyTimeFn_runBMConfig (p : BinaryMachine.Program) (c k : Nat) :
    PolyTimeFn (fun x : Word =>
      encCfg (BinaryMachine.boundedRun p (c * (x.length + 1) ^ k) (BinaryMachine.initial x)).1) :=
  (corePolyTimeFn_runBMConfig p c k).toPolyTimeFn

/-- Single bit-fold step for `extractTapeWord` reading non-blank tape prefix symbols. -/
def readPrefixStep (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc; let revOut := sndWord acc
  if rem.isEmpty then acc
  else if rem.headD false = true then pairWord rem.tail.tail (rem.tail.headD false :: revOut)
  else pairWord [] revOut

private theorem readPrefixStep_core :
    CorePolyTimeFn (fun z : Word => readPrefixStep ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
  have hacc : CorePolyTimeFn (fun z => fstWord (sndWord z)) := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hrev := core_snd_of hacc
  refine (core_ite (core_isNil_of hrem) hacc (core_ite (core_headBit_of hrem)
    (core_pair (core_tailW_of (core_tailW_of hrem))
      (core_ite (core_headBit_of (core_tailW_of hrem)) (core_consBit_of hrev true) (core_consBit_of hrev false)))
    (core_pair (core_const []) hrev))).of_eq fun z => ?_
  unfold readPrefixStep; cases fstWord (fstWord (sndWord z)) with
  | nil => simp | cons b₁ r₁ => cases b₁ with | false => simp | true => cases r₁ with | nil => simp | cons b₂ _ =>
      cases b₂ <;> simp

private theorem foldl_readPrefixStep_nil (xs revOut u : Word) :
    xs.foldl (fun a b => readPrefixStep b a u) (pairWord [] revOut) = pairWord [] revOut := by
  induction xs with | nil => rfl | cons _ xs ih =>
    simp only [List.foldl_cons, readPrefixStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]; exact ih

/-- Folding `readPrefixStep` over encoded tape symbols extracts `readTapePrefix`. -/
theorem foldl_readPrefixStep_enc (ss : List BinaryMachine.Symbol) :
    ∀ (xs revOut u : Word), ss.length ≤ xs.length →
      xs.foldl (fun a b => readPrefixStep b a u) (pairWord (encSymList ss) revOut) =
        pairWord [] ((readTapePrefix ss).reverse ++ revOut) := by
  induction ss with
  | nil => intro xs revOut u _; simpa [encSymList, readTapePrefix] using foldl_readPrefixStep_nil xs revOut u
  | cons s ss ih =>
      intro xs revOut u hlen; cases xs with
      | nil => simp at hlen
      | cons _ xs =>
          cases s with
          | none =>
              simp only [List.foldl_cons, encSymList, encSym, readPrefixStep, fstWord_pairWord, sndWord_pairWord,
                List.cons_append, List.nil_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons, readTapePrefix,
                  List.reverse_nil, List.nil_append]
              exact foldl_readPrefixStep_nil xs revOut u
          | some b =>
              have hstep' : ∀ b', readPrefixStep b' (pairWord (encSymList (some b :: ss)) revOut) u =
                pairWord (encSymList ss) (b :: revOut) :=
                fun _ => by cases b <;> simp [encSymList, encSym, readPrefixStep]
              simp only [List.foldl_cons, hstep']; rw [ih xs (b :: revOut) u (by simpa using hlen)]
              simp [readTapePrefix, List.append_assoc]

/-- Extracting the halted output word from an encoded configuration lies in `CorePolyTimeFn`. -/
theorem core_extractTapeWord :
    CorePolyTimeFn (fun w : Word => (sndWord (w.foldl (fun a b => readPrefixStep b a w) (pairWord w []))).reverse) := by
  let P : Word → Word → Prop := fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) readPrefixStep_core P 3 1
    (fun w => ⟨w, [], rfl, by simp only [List.length_nil, Nat.add_zero, le_rfl]⟩)
    (fun u _ acc ⟨rem, out, hacc, hinv⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp only [readPrefixStep, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hinv⟩
      | cons b₁ r₁ => cases b₁ with
          | false =>
              exact ⟨[], out,
                by simp only [readPrefixStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.headD_cons],
                by simp only [List.length_nil, Nat.zero_add] at hinv ⊢; omega⟩
          | true =>
              exact ⟨r₁.tail, r₁.headD false :: out,
                by simp only [readPrefixStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons],
                by cases r₁ <;> simp only [List.length_nil, List.length_cons, List.tail_nil, List.tail_cons] at hinv ⊢ <;> omega⟩)
  exact core_comp core_reverse (core_snd_of hloop)

/-- **Direction 1 (`BinaryMachine` Transducer → Pure Functional `CorePolyTimeFn`):**
Every function `f : Word → Word` computable by a polynomial-time clocked `BinaryMachine`
transducer lies in `CorePolyTimeFn` (using only the 15 pure functional constructors of `WordExpr`). -/
theorem bm_to_coreWordExpr_polyTimeFn {f : Word → Word} (hf : BMPolyTimeFn f) : CorePolyTimeFn f := by
  rcases hf with ⟨w⟩
  have hhr := core_snd_of (core_snd_of (corePolyTimeFn_runBMConfig w.prog w.coeff w.deg))
  refine (core_comp core_extractTapeWord (core_append (core_fst_of hhr) (core_snd_of hhr))).of_eq fun x => ?_
  have hspec := w.spec x; unfold evalTransducer haltWordOutput at hspec; split_ifs at hspec with hhalt
  simp only [Option.some.injEq] at hspec
  set final := (BinaryMachine.boundedRun w.prog (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1
  have hst : fstWord (sndWord (sndWord (encCfg final))) ++ sndWord (sndWord (sndWord (encCfg final))) =
    encSymList (final.2.2.1 :: final.2.2.2) := by simp [encCfg, encSymList]
  rw [hst]
  rw [foldl_readPrefixStep_enc (final.2.2.1 :: final.2.2.2) _ [] _ (by rw [encSymList_length]; omega)]
  simp only [sndWord_pairWord, List.append_nil, List.reverse_reverse]; exact hspec

/-- **Direction 1 (`BinaryMachine` Transducer → `WordExpr`):**
Every function `f : Word → Word` computable by a polynomial-time clocked `BinaryMachine`
transducer lies in `HeytingRefutationLattice.PolyTimeFn`. -/
theorem bm_to_wordExpr_polyTimeFn {f : Word → Word} (hf : BMPolyTimeFn f) : PolyTimeFn f :=
  (bm_to_coreWordExpr_polyTimeFn hf).toPolyTimeFn

/-- **Direction 1 for Boolean Deciders (`BinaryMachine.evaluate` → `CorePolyTimeFn`):**
Every polynomial-time `BinaryMachine` Boolean decider `L : Word → Bool` compiles directly to a
pure functional `CorePolyTimeFn (fun x => [L x])`. -/
theorem bmDecider_to_coreWordExpr_polyTimeFn {L : Word → Bool} (hL : BMDecidableInP L) :
    CorePolyTimeFn (fun x => [L x]) := by
  rcases hL with ⟨w⟩
  have hhd := core_headBit_of (core_tailW_of (core_fst_of (core_snd_of (core_snd_of (corePolyTimeFn_runBMConfig w.prog w.coeff w.deg)))))
  refine hhd.of_eq fun x => ?_
  have hspec := w.spec x; unfold BinaryMachine.evaluate BinaryMachine.haltOutput at hspec
  obtain ⟨ins, _, hif⟩ := Option.bind_eq_some_iff.mp hspec; split_ifs at hif with h0
  simp only [encCfg, fstWord_pairWord, sndWord_pairWord, hif]; cases L x <;> rfl

/-- **Direction 1 for Boolean Deciders (`BinaryMachine.evaluate` → `WordExpr`):**
Every polynomial-time `BinaryMachine` Boolean decider `L : Word → Bool` compiles directly to a
`HeytingRefutationLattice.PolyTimeFn (fun x => [L x])`. -/
theorem bmDecider_to_wordExpr_polyTimeFn {L : Word → Bool} (hL : BMDecidableInP L) :
    PolyTimeFn (fun x => [L x]) :=
  (bmDecider_to_coreWordExpr_polyTimeFn hL).toPolyTimeFn

end Direction1

/-! ## Section 3: Structured Multi-Stack Machine `SProg` → `BinaryMachine` -/

section StackMachine

/-- Shorthand for the 3-symbol tape alphabet `Option Bool`. -/
abbrev Sym := BinaryMachine.Symbol

/-- `n` consecutive blank tape symbols. -/
def blanks (n : Nat) : List Sym := List.replicate n none

/-- Blank-terminated encoding of one binary stack `w` on the right half-tape. -/
def wslot (w : Word) : List Sym := w.map some ++ [none]

/-- Concatenation of blank-terminated binary stacks on the right half-tape. -/
def warena : List Word → List Sym
  | [] => []
  | w :: ws => wslot w ++ warena ws

/-- Tape configuration positioned at the first cell of `xs` (or `none` if `xs = []`),
with reversed left tape `L`. -/
def rView (L xs : List Sym) : BinaryMachine.TapeData :=
  (L, xs.head?.getD none, xs.tail)

@[simp] private theorem wslot_len (w : Word) : (wslot w).length = w.length + 1 := by simp [wslot]

private theorem warena_append (xs ys : List Word) : warena (xs ++ ys) = warena xs ++ warena ys := by
  induction xs with | nil => rfl | cons w ws ih => simp only [List.cons_append, warena, ih, List.append_assoc]

private theorem warena_len (ws : List Word) :
    (warena ws).length = (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [warena, List.length_append, wslot_len, ih, List.map_cons, List.sum_cons, List.length_cons]; omega

private theorem warena_replicate_nil (n : Nat) : warena (List.replicate n []) = blanks n := by
  induction n with | zero => rfl | succ n ih => simp [List.replicate_succ, warena, wslot, blanks, ih]

private theorem right_rView_cons (L : List Sym) (a : Sym) (xs : List Sym) :
    BinaryMachine.right (rView L (a :: xs)) = rView (a :: L) xs := by cases xs <;> rfl

private theorem left_rView_ne (a y : Sym) (L ys : List Sym) :
    BinaryMachine.left (rView (a :: L) (y :: ys)) = rView L (a :: y :: ys) := rfl

private theorem right_rView_blanks_succ (L : List Sym) (nr : Nat) :
    BinaryMachine.right (rView L (blanks (nr + 1))) = rView (none :: L) (blanks (max nr 1)) := by
  cases nr with
  | zero => rfl
  | succ m => simp [blanks, rView, BinaryMachine.right, List.replicate_succ]

private theorem blanks_head (nl : Nat) : (blanks nl).head?.getD none = none := by cases nl <;> rfl

private theorem blanks_cons_tail (nl : Nat) : none :: (blanks nl).tail = blanks (max nl 1) := by
  cases nl with | zero => rfl | succ n => simp [blanks, List.replicate_succ]

private theorem warena_rev_head_none : ∀ (u : Word) (us : List Word),
    (warena (u :: us)).reverse = none :: (warena (u :: us)).reverse.tail := by
  intro u us
  have hlast : ∀ (a : Word) (as : List Word), (warena (a :: as)).getLast (by simp [warena, wslot]) = none := by
    intro a as; induction as generalizing a with
    | nil => simp [warena, wslot]
    | cons v vs ihv => simp only [warena]; rw [List.getLast_append_of_ne_nil _ (by simp [wslot])]; exact ihv v
  cases hrev : (warena (u :: us)).reverse with
  | nil => simp [warena, wslot] at hrev
  | cons s ss =>
      have hh := List.head?_reverse (l := warena (u :: us))
      rw [hrev, List.getLast?_eq_some_getLast (by simp [warena, wslot]), hlast u us] at hh
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh; rfl
/-- Repeat a 1-exit `BinaryBlock.Block 1` `n` times in sequence. -/
def repBlock : Nat → Block 1 → Block 1
  | 0, _ => Block.nop
  | n + 1, B => B.seq (repBlock n B)
@[simp] private theorem repBlock_len (n : Nat) (B : Block 1) : (repBlock n B).len = n * B.len := by
  induction n with | zero => exact (Nat.zero_mul _).symm | succ n ih => rw [repBlock, Block.seq_len, ih, Nat.succ_mul, Nat.add_comm]
private theorem _root_.PNP.BinaryBlock.Installed.sl1 {k : Nat} {B₁ : Block 1} {B₂ : Block (k + 1)}
    {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B₁.seq B₂) p b e) :
    Installed B₁ p b (exits1 (entry B₂ (b + B₁.len) e)) := h.seq_left (Or.inl (Nat.succ_pos k))
private theorem _root_.PNP.BinaryBlock.Installed.slp1 {k : Nat} {B₁ : Block 1} {B₂ : Block (k + 1)}
    {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B₁.seq B₂) p b e) (hp : 0 < B₂.len) :
    Installed B₁ p b (exits1 (b + B₁.len)) := entry_of_pos hp (b + B₁.len) e ▸ h.sl1
private theorem _root_.PNP.BinaryBlock.Installed.s2p1 {k : Nat} {B : Block 2} {C₀ C₁ : Block (k + 1)}
    {p : BinaryMachine.Program} {b : Nat} {e : Fin (k + 1) → Nat}
    (h : Installed (B.seq2 C₀ C₁) p b e) (h0 : 0 < C₀.len) (h1 : 0 < C₁.len) :
    Installed B p b (exits2 (b + B.len) (b + B.len + C₀.len)) ∧
    Installed C₀ p (b + B.len) e ∧ Installed C₁ p (b + B.len + C₀.len) e := by
  have ⟨hb, hc0, hc1⟩ := h.seq2_parts (Or.inl (Nat.succ_pos k)) (Or.inl (Nat.succ_pos k))
  rw [entry_of_pos h0, entry_of_pos h1] at hb; exact ⟨hb, hc0, hc1⟩

/-- Move right across one blank-terminated binary word slot `wslot w`. -/
def skipSlotR : Block 1 := Block.loop (Block.branch3 (0, 2) (1, 2) (1, 2))
@[simp] private theorem skipSlotR_len : skipSlotR.len = 1 := rfl

private theorem skipSlotR_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipSlotR p base exits) (w : Word) (L rest : List Sym) :
    Executes (BinaryMachine.step p) (base, rView L (wslot w ++ rest)) (w.length + 1)
      (exits 0, rView ((wslot w).reverse ++ L) rest) := by
  have hb := h.loop Nat.zero_lt_one
  induction w generalizing L with
  | nil => exact Block.branch3_exec hb (congrArg some (right_rView_cons L none rest))
  | cons b ws ih =>
      have h1 : Executes (BinaryMachine.step p) (base, rView L (some b :: (wslot ws ++ rest))) 1
          (base, rView (some b :: L) (wslot ws ++ rest)) := by
        cases b <;> exact Block.branch3_exec hb (congrArg some (right_rView_cons L _ _))
      have hr : (wslot (b :: ws)).reverse ++ L = (wslot ws).reverse ++ some b :: L := by
        simp [wslot]
      rw [hr, List.length_cons, Nat.add_comm (ws.length + 1) 1]
      exact execComp h1 (ih (some b :: L))

private theorem rep_skipSlotR_exec {p : BinaryMachine.Program} :
    ∀ (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repBlock ws.length skipSlotR) p base exits) (L rest : List Sym),
      Executes (BinaryMachine.step p)
        (entry (repBlock ws.length skipSlotR) base exits, rView L (warena ws ++ rest))
        (warena ws).length (exits 0, rView ((warena ws).reverse ++ L) rest)
  | [], _, _, _, _, _ => Executes.refl _
  | w :: ws, base, exits, h, L, rest => by
      have h1 := skipSlotR_exec h.sl1 w L (warena ws ++ rest)
      have h2 := rep_skipSlotR_exec ws h.seq_right ((wslot w).reverse ++ L) rest
      rw [entry_of_pos (Nat.add_pos_left Nat.zero_lt_one _) base exits, warena,
        List.append_assoc, List.length_append, wslot_len, List.reverse_append, List.append_assoc]
      exact execComp h1 h2

/-- Move left across one blank-terminated binary word slot whose reversed image sits on `L`. -/
def skipSlotL : Block 1 :=
  (Block.atom 1).seq ((Block.atom 1).seq (Block.loop (Block.branch3 (0, 2) (1, 1) (1, 1))))
@[simp] private theorem skipSlotL_len : skipSlotL.len = 3 := rfl

private theorem left_rView_gen (L : List Sym) (x : Sym) (R : List Sym) :
    BinaryMachine.left (rView L (x :: R)) = rView L.tail (L.head?.getD none :: x :: R) := by
  cases L <;> rfl

private theorem skipSlotL_loop_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (Block.loop (Block.branch3 (0, 2) (1, 1) (1, 1))) p base exits)
    (L : List Sym) (hL : L.head?.getD none = none) :
    ∀ (w : Word) (R : List Sym),
      Executes (BinaryMachine.step p)
        (base, rView ((w.map some).reverse ++ L).tail (((w.map some).reverse ++ L).head?.getD none :: R))
        (w.length + 1) (exits 0, rView (none :: L.tail) (w.map some ++ R)) := by
  have hb := h.loop Nat.zero_lt_one
  intro w; induction w using List.reverseRecOn with
  | nil =>
      intro R; simp only [List.map_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_add, hL]
      exact Block.branch3_exec hb (congrArg some (right_rView_cons L.tail none R))
  | append_singleton ws b ih =>
      intro R
      have h1 : Executes (BinaryMachine.step p) (base, rView ((ws.map some).reverse ++ L) (some b :: R)) 1
          (base, rView (((ws.map some).reverse ++ L).tail)
            ((((ws.map some).reverse ++ L).head?.getD none) :: some b :: R)) := by
        cases b <;> exact Block.branch3_exec hb (congrArg some (left_rView_gen _ _ _))
      rw [show ((ws ++ [b]).map some).reverse ++ L = some b :: ((ws.map some).reverse ++ L) by simp,
        List.tail_cons, List.head?_cons, Option.getD_some, List.length_append, List.length_singleton,
        List.map_append, List.map_singleton, List.append_assoc, List.singleton_append, Nat.add_comm (ws.length + 1) 1]
      exact execComp h1 (ih (some b :: R))

private theorem skipSlotL_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed skipSlotL p base exits) (w : Word) (L : List Sym) (y : Sym) (ys : List Sym)
    (hL : L.head?.getD none = none) :
    Executes (BinaryMachine.step p) (base, rView ((wslot w).reverse ++ L) (y :: ys)) (w.length + 3)
      (exits 0, rView (none :: L.tail) (wslot w ++ y :: ys)) := by
  have h1 := Block.atom_exec (h.slp1 Nat.zero_lt_two)
    (t := rView (none :: ((w.map some).reverse ++ L)) (y :: ys))
    (t' := rView ((w.map some).reverse ++ L) (none :: y :: ys)) rfl
  have h2 := Block.atom_exec (h.seq_right.slp1 Nat.zero_lt_one)
    (t := rView ((w.map some).reverse ++ L) (none :: y :: ys)) (congrArg some (left_rView_gen _ none _))
  have h3 := skipSlotL_loop_exec h.seq_right.seq_right L hL w (none :: y :: ys)
  rw [show (wslot w).reverse ++ L = none :: ((w.map some).reverse ++ L) by simp [wslot],
    show w.length + 3 = 1 + (1 + (w.length + 1)) by omega]
  simpa only [wslot, List.append_assoc, List.singleton_append] using execComp h1 (execComp h2 h3)

private theorem rep_skipSlotL_exec {p : BinaryMachine.Program} :
    ∀ (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repBlock ws.length skipSlotL) p base exits) (L : List Sym) (y : Sym) (ys : List Sym),
      L.head?.getD none = none →
      Executes (BinaryMachine.step p)
        (entry (repBlock ws.length skipSlotL) base exits, rView ((warena ws).reverse ++ L) (y :: ys))
        ((warena ws).length + 2 * ws.length)
        (exits 0, rView (if ws.isEmpty then L else none :: L.tail) (warena ws ++ y :: ys)) := by
  intro ws; induction ws using List.reverseRecOn with
  | nil => intro _ _ _ _ _ _ _; exact Executes.refl _
  | append_singleton ws w ih =>
      intro base exits h L y ys hL
      have h'' : Installed (skipSlotL.seq (repBlock ws.length skipSlotL)) p base exits :=
        show Installed (repBlock (ws.length + 1) skipSlotL) p base exits from
          (show (ws ++ [w]).length = ws.length + 1 by simp) ▸ h
      have hL_ws : ((warena ws).reverse ++ L).head?.getD none = none := by
        cases ws with | nil => simpa [warena] using hL | cons u us => rw [warena_rev_head_none u us]; rfl
      have h1 := skipSlotL_exec h''.sl1 w ((warena ws).reverse ++ L) y ys hL_ws
      obtain ⟨y', ys', hy'⟩ : ∃ y' ys', wslot w ++ y :: ys = y' :: ys' := by cases w <;> exact ⟨_, _, rfl⟩
      have h2 := ih h''.seq_right L y' ys' hL; rw [← hy'] at h2
      rw [entry_of_pos (by rw [repBlock_len, skipSlotL_len]; simp) _ _,
        show (warena (ws ++ [w])).reverse ++ L = (wslot w).reverse ++ ((warena ws).reverse ++ L) by
          simp [warena_append, warena, List.append_assoc]]
      have h12 : Executes (BinaryMachine.step p)
          (base, rView ((wslot w).reverse ++ ((warena ws).reverse ++ L)) (y :: ys))
          ((w.length + 3) + ((warena ws).length + 2 * ws.length))
          (exits 0, rView (none :: L.tail) (warena ws ++ (wslot w ++ y :: ys))) := by
        cases ws with
        | nil => simpa only [warena, List.reverse_nil, List.nil_append, List.length_nil,
            repBlock, entry_nop, exits1_app, Nat.mul_zero, Nat.add_zero] using h1
        | cons u us =>
            rw [show none :: ((warena (u :: us)).reverse ++ L).tail = (warena (u :: us)).reverse ++ L by
              rw [warena_rev_head_none u us]; rfl] at h1
            simpa only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] using execComp h1 h2
      rw [show (w.length + 3) + ((warena ws).length + 2 * ws.length) =
        (warena (ws ++ [w])).length + 2 * (ws ++ [w]).length by
        simp only [warena_append, warena, List.append_nil, List.length_append, wslot_len, List.length_singleton]; omega] at h12
      simpa only [show (ws ++ [w]).isEmpty = false by cases ws <;> rfl,
        Bool.false_eq_true, ↓reduceIte, warena_append, warena, List.append_nil, List.append_assoc] using h12

/-- Shift one blank-terminated slot `wslot w` one cell right, writing `initCarry` into its first
cell and returning with the head positioned on `rest` (carrying the displaced `none` delimiter). -/
def shiftSlotR (initCarry : Sym) : Block 1 where
  len := 6
  rows base exits :=
    let rF := branchRow (base + 5, 4) (base + 1, 2) (base + 4, 4)
    let rT := branchRow (base + 5, 5) (base + 3, 5) (base + 2, 2)
    let rN := branchRow (exits 0, 2) (base + 3, 3) (base + 4, 3)
    [match initCarry with | none => rN | some false => rF | some true => rT,
     rF, rT, constRow (base + 1) 2, constRow (base + 2) 2, constRow (exits 0) 2]
  rows_length _ _ := rfl

@[simp] private theorem shiftSlotR_len (c : Sym) : (shiftSlotR c).len = 6 := rfl

private theorem shiftSlotR_row {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {c0 : Sym} (h : Installed (shiftSlotR c0) p base exits) (j : Nat) (hj : j < 6)
    (q' op : Nat) (hq' : q' < p.length) {t t' : BinaryMachine.TapeData}
    (hrow : (GetElem?.getElem? ((shiftSlotR c0).rows base exits) j).bind (fun r => r[Encodable.encode t.2.1]?) = some (q', op))
    (ha : BinaryMachine.action op t = some t') :
    Executes (BinaryMachine.step p) (base + j, t) 1 (q', t') :=
  Executes.next (by
    simp only [BinaryMachine.step, BinaryMachine.lookup, h.2.2 j hj, hrow, Option.bind_some,
      hq', ↓reduceIte, ha, Option.map_some]) (Executes.refl _)

private theorem shiftSlotR_step1 {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {c0 : Sym} (h : Installed (shiftSlotR c0) p base exits) (w : Word) :
    ∀ (j : Nat) (_hj : j < 6) (carry : Bool),
      GetElem?.getElem? ((shiftSlotR c0).rows base exits) j =
        some (if carry then branchRow (base + 5, 5) (base + 3, 5) (base + 2, 2)
              else branchRow (base + 5, 4) (base + 1, 2) (base + 4, 4)) →
      ∀ (L rest : List Sym),
        ∃ t, t ≤ 2 * w.length + 2 ∧
          Executes (BinaryMachine.step p) (base + j, rView L (wslot w ++ rest)) t
            (exits 0, rView ((some carry :: w.map some).reverse ++ L) rest) := by
  have hb := h.2.1; simp only [shiftSlotR_len] at hb
  have hlt1 : base + 1 < p.length := by omega
  have hlt2 : base + 2 < p.length := by omega
  have hlt3 : base + 3 < p.length := by omega
  have hlt4 : base + 4 < p.length := by omega
  have hlt5 : base + 5 < p.length := by omega
  have he0 : exits 0 < p.length := h.1 0
  induction w with
  | nil =>
      intro j hj carry hr L rest
      cases carry <;> refine ⟨2, le_rfl, execComp
        (shiftSlotR_row h j hj (base + 5) _ hlt5 (by rw [hr]; rfl) rfl)
        (shiftSlotR_row h 5 (by omega) (exits 0) 2 he0 rfl (congrArg some (right_rView_cons L _ _)))⟩
  | cons b ws ih =>
      intro j hj carry hr L rest
      have hrev : (some carry :: (b :: ws).map some).reverse ++ L =
          (some b :: ws.map some).reverse ++ (some carry :: L) := by
        simp only [List.map_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      cases carry <;> cases b
      · obtain ⟨t', ht', hs'⟩ := ih 1 (by omega) false rfl (some false :: L) rest
        exact ⟨1 + t', by simp only [List.length_cons]; omega, hrev ▸ execComp
          (shiftSlotR_row h j hj (base + 1) 2 hlt1 (by rw [hr]; rfl) (congrArg some (right_rView_cons L _ _))) hs'⟩
      · obtain ⟨t', ht', hs'⟩ := ih 2 (by omega) true rfl (some false :: L) rest
        exact ⟨2 + t', by simp only [List.length_cons]; omega, hrev ▸ execComp (execComp
          (shiftSlotR_row h j hj (base + 4) 4 hlt4 (t := rView L (some true :: (wslot ws ++ rest)))
            (t' := rView L (some false :: (wslot ws ++ rest))) (by rw [hr]; rfl) rfl)
          (shiftSlotR_row h 4 (by omega) (base + 2) 2 hlt2 (t := rView L (some false :: (wslot ws ++ rest)))
            (t' := rView (some false :: L) (wslot ws ++ rest)) rfl (congrArg some (right_rView_cons L _ _)))) hs'⟩
      · obtain ⟨t', ht', hs'⟩ := ih 1 (by omega) false rfl (some true :: L) rest
        exact ⟨2 + t', by simp only [List.length_cons]; omega, hrev ▸ execComp (execComp
          (shiftSlotR_row h j hj (base + 3) 5 hlt3 (t := rView L (some false :: (wslot ws ++ rest)))
            (t' := rView L (some true :: (wslot ws ++ rest))) (by rw [hr]; rfl) rfl)
          (shiftSlotR_row h 3 (by omega) (base + 1) 2 hlt1 (t := rView L (some true :: (wslot ws ++ rest)))
            (t' := rView (some true :: L) (wslot ws ++ rest)) rfl (congrArg some (right_rView_cons L _ _)))) hs'⟩
      · obtain ⟨t', ht', hs'⟩ := ih 2 (by omega) true rfl (some true :: L) rest
        exact ⟨1 + t', by simp only [List.length_cons]; omega, hrev ▸ execComp
          (shiftSlotR_row h j hj (base + 2) 2 hlt2 (by rw [hr]; rfl) (congrArg some (right_rView_cons L _ _))) hs'⟩

private theorem shiftSlotR_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    {c0 : Sym} (h : Installed (shiftSlotR c0) p base exits) (w : Word) (L rest : List Sym) :
    ∃ t, t ≤ 2 * w.length + 2 ∧
      Executes (BinaryMachine.step p) (base, rView L (wslot w ++ rest)) t
        (exits 0, rView ((c0 :: w.map some).reverse ++ L) rest) := by
  have hb := h.2.1; simp only [shiftSlotR_len] at hb
  have hlt1 : base + 1 < p.length := by omega
  have hlt2 : base + 2 < p.length := by omega
  have hlt3 : base + 3 < p.length := by omega
  have hlt4 : base + 4 < p.length := by omega
  have he0 : exits 0 < p.length := h.1 0
  cases c0 with
  | some carry => simpa only [Nat.add_zero] using shiftSlotR_step1 h w 0 (by decide) carry (by cases carry <;> rfl) L rest
  | none =>
      cases w with
      | nil =>
          have s1 := shiftSlotR_row h 0 (by decide) (exits 0) 2 he0 rfl (congrArg some (right_rView_cons L none rest))
          rw [Nat.add_zero] at s1; exact ⟨1, by omega, s1⟩
      | cons b ws =>
          have hrev : (none :: (b :: ws).map some).reverse ++ L = (some b :: ws.map some).reverse ++ (none :: L) := by
            simp [List.append_assoc]
          cases b
          · have s1 := shiftSlotR_row h 0 (by decide) (base + 3) 3 hlt3
              (t := rView L (some false :: (wslot ws ++ rest))) (t' := rView L (none :: (wslot ws ++ rest))) rfl rfl
            have s2 := shiftSlotR_row h 3 (by decide) (base + 1) 2 hlt1
              (t := rView L (none :: (wslot ws ++ rest))) (t' := rView (none :: L) (wslot ws ++ rest)) rfl
              (congrArg some (right_rView_cons L _ _))
            rw [Nat.add_zero] at s1; obtain ⟨t', ht', hs'⟩ := shiftSlotR_step1 h ws 1 (by decide) false rfl (none :: L) rest
            exact ⟨2 + t', by simp only [List.length_cons]; omega, hrev ▸ execComp (execComp s1 s2) hs'⟩
          · have s1 := shiftSlotR_row h 0 (by decide) (base + 4) 3 hlt4
              (t := rView L (some true :: (wslot ws ++ rest))) (t' := rView L (none :: (wslot ws ++ rest))) rfl rfl
            have s2 := shiftSlotR_row h 4 (by decide) (base + 2) 2 hlt2
              (t := rView L (none :: (wslot ws ++ rest))) (t' := rView (none :: L) (wslot ws ++ rest)) rfl
              (congrArg some (right_rView_cons L _ _))
            rw [Nat.add_zero] at s1; obtain ⟨t', ht', hs'⟩ := shiftSlotR_step1 h ws 2 (by decide) true rfl (none :: L) rest
            exact ⟨2 + t', by simp only [List.length_cons]; omega, hrev ▸ execComp (execComp s1 s2) hs'⟩

private theorem rep_shiftSlotR_none_exec {p : BinaryMachine.Program} :
    ∀ (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repBlock ws.length (shiftSlotR none)) p base exits) (L rest : List Sym),
      ∃ t, t ≤ 2 * (warena ws).length ∧
        Executes (BinaryMachine.step p)
          (entry (repBlock ws.length (shiftSlotR none)) base exits, rView L (warena ws ++ rest)) t
          (exits 0, rView (if ws.isEmpty then L else (warena ws).reverse.tail ++ [none] ++ L) rest)
  | [], _, _, _, _, _ => ⟨0, Nat.zero_le _, Executes.refl _⟩
  | w :: ws, base, exits, h, L, rest => by
      obtain ⟨t1, ht1, hs1⟩ := shiftSlotR_exec h.sl1 w L (warena ws ++ rest)
      obtain ⟨t2, ht2, hs2⟩ := rep_shiftSlotR_none_exec ws h.seq_right ((none :: w.map some).reverse ++ L) rest
      have hL_eq : (if ws.isEmpty then (none :: w.map some).reverse ++ L
          else (warena ws).reverse.tail ++ [none] ++ ((none :: w.map some).reverse ++ L)) =
          (warena (w :: ws)).reverse.tail ++ [none] ++ L := by
        cases ws with
        | nil => simp [warena, wslot]
        | cons u us =>
            have hrev : (warena (w :: u :: us)).reverse =
                none :: ((warena (u :: us)).reverse.tail ++ (wslot w).reverse) := by
              rw [warena, List.reverse_append, warena_rev_head_none u us]; rfl
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hrev, List.tail_cons,
              wslot, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
              List.append_assoc, List.cons_append]
      refine ⟨t1 + t2, by simp only [warena, List.length_append, wslot_len]; omega, ?_⟩
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      rw [entry_of_pos (Nat.add_pos_left (by decide) _) base exits, ← hL_eq]
      rw [warena, List.append_assoc]
      exact execComp hs1 hs2

/-- Shift one blank-terminated slot `wslot w` one cell left into a preceding hole cell. -/
def shiftSlotL : Block 1 :=
  (Block.atom 2).seq <| Block.loop <|
    (Block.branch3 (0, 1) (1, 1) (1, 1)).seq2
      (((Block.atom 3).seq (Block.atom 2)).retarget (fun _ => 0))
      ((Block.atom 2).seq <| (Block.branch3 (0, 1) (0, 1) (1, 1)).seq2
        (((Block.atom 4).seq ((Block.atom 2).seq (Block.atom 2))).retarget (fun _ => 1))
        (((Block.atom 5).seq ((Block.atom 2).seq (Block.atom 2))).retarget (fun _ => 1)))

private theorem shiftSlotL_len_pos : 0 < shiftSlotL.len := by decide

private theorem shiftSlotL_exec {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed shiftSlotL p base exits) (hole : Sym) (w : Word) (L rest : List Sym) :
    Executes (BinaryMachine.step p) (base, rView L (hole :: (wslot w ++ rest))) (6 * w.length + 4)
      (exits 0, rView ((wslot w).reverse ++ L) (none :: rest)) := by
  have h1 := Block.atom_exec (h.slp1 (by decide))
    (t := rView L (hole :: (wslot w ++ rest))) (t' := rView (hole :: L) (wslot w ++ rest))
    (congrArg some (right_rView_cons L hole _))
  obtain ⟨hbr1, hnil_blk, hbit_blk⟩ := (h.seq_right.loop (by decide)).s2p1 (by decide) (by decide)
  have hnil_r := hnil_blk.retarget; have ha2_b := hbit_blk.slp1 (by decide)
  obtain ⟨hbr2, hbf_blk, hbt_blk⟩ := hbit_blk.seq_right.s2p1 (by decide) (by decide)
  have hbf_r := hbf_blk.retarget; have hbt_r := hbt_blk.retarget
  have hloop : ∀ (ws : Word) (hc : Sym) (L' : List Sym),
      Executes (BinaryMachine.step p) (base + 1, rView (hc :: L') (wslot ws ++ rest))
        (6 * ws.length + 3) (exits 0, rView ((wslot ws).reverse ++ L') (none :: rest)) := by
    intro ws; induction ws with
    | nil =>
        intro hc L'
        change Executes (BinaryMachine.step p) (base + 1, rView (hc :: L') (none :: rest)) (1 + (1 + 1)) _
        have hstep3 : Executes (BinaryMachine.step p)
            (base + 1 + 1 + 1, rView L' (none :: none :: rest)) 1 (exits 0, rView (none :: L') (none :: rest)) := by
          simpa only [exits2_zero, Block.atom_len, Block.branch3_len] using Block.atom_exec hnil_r.seq_right
            (t := rView L' (none :: none :: rest)) (t' := rView (none :: L') (none :: rest))
            (congrArg some (right_rView_cons L' none (none :: rest)))
        exact execComp (Block.branch3_exec hbr1 (t := rView (hc :: L') (none :: rest)) (t' := rView L' (hc :: none :: rest)) rfl)
          (execComp (Block.atom_exec (hnil_r.slp1
            (by decide)) (t := rView L' (hc :: none :: rest)) (t' := rView L' (none :: none :: rest)) rfl)
            hstep3)
    | cons b ws ih =>
        intro hc L'
        have hstep : Executes (BinaryMachine.step p) (base + 1, rView (hc :: L') (some b :: (wslot ws ++ rest))) 6
            (base + 1, rView (some b :: some b :: L') (wslot ws ++ rest)) := by
          have hs1 := Block.branch3_exec hbr1 (t := rView (hc :: L') (some b :: (wslot ws ++ rest)))
            (t' := rView L' (hc :: some b :: (wslot ws ++ rest))) (by cases b <;> rfl)
          have hs2 := Block.atom_exec ha2_b (t := rView L' (hc :: some b :: (wslot ws ++ rest)))
            (t' := rView (hc :: L') (some b :: (wslot ws ++ rest))) rfl
          have hs3 := Block.branch3_exec hbr2 (t := rView (hc :: L') (some b :: (wslot ws ++ rest)))
            (t' := rView L' (hc :: some b :: (wslot ws ++ rest))) (by cases b <;> rfl)
          have hfin_b : ∀ {bBase : Nat} (op : Nat)
              (hrb : Installed ((Block.atom op).seq ((Block.atom 2).seq (Block.atom 2))) p bBase (exits1 (base + 1)))
              (hop : op = if b then 5 else 4),
              Executes (BinaryMachine.step p) (bBase, rView L' (hc :: some b :: (wslot ws ++ rest))) 3
                (base + 1, rView (some b :: some b :: L') (wslot ws ++ rest)) := by
            intro bBase op hrb hop; subst hop
            exact execComp (Block.atom_exec (hrb.slp1 (by decide))
                (t := rView L' (hc :: some b :: (wslot ws ++ rest)))
                (t' := rView L' (some b :: some b :: (wslot ws ++ rest))) (by cases b <;> rfl))
              (execComp (Block.atom_exec (hrb.seq_right.slp1 (by decide))
                  (t := rView L' (some b :: some b :: (wslot ws ++ rest)))
                  (t' := rView (some b :: L') (some b :: (wslot ws ++ rest))) rfl)
                (Block.atom_exec hrb.seq_right.seq_right
                  (t := rView (some b :: L') (some b :: (wslot ws ++ rest)))
                  (congrArg some (right_rView_cons _ _ _))))
          cases b
          · exact execComp hs1 (execComp hs2 (execComp hs3 (hfin_b 4 hbf_r rfl)))
          · exact execComp hs1 (execComp hs2 (execComp hs3 (hfin_b 5 hbt_r rfl)))
        have hrev : (wslot (b :: ws)).reverse ++ L' = (wslot ws).reverse ++ (some b :: L') := by simp [wslot, List.append_assoc]
        rw [hrev, List.length_cons, show 6 * (ws.length + 1) + 3 = 6 + (6 * ws.length + 3) by omega]
        exact execComp hstep (ih (some b) (some b :: L'))
  rw [show 6 * w.length + 4 = 1 + (6 * w.length + 3) by omega]
  exact execComp h1 (hloop w hole L)

private theorem rep_shiftSlotL_exec {p : BinaryMachine.Program} :
    ∀ (ws : List Word) {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (repBlock ws.length shiftSlotL) p base exits) (hole : Sym) (L rest : List Sym),
      ∃ t, t ≤ 6 * (warena ws).length ∧
        Executes (BinaryMachine.step p)
          (entry (repBlock ws.length shiftSlotL) base exits, rView L (hole :: (warena ws ++ rest))) t
          (exits 0, rView ((warena ws).reverse ++ L) (if ws.isEmpty then hole :: rest else none :: rest))
  | [], _, _, _, _, _, _ => ⟨0, Nat.zero_le _, Executes.refl _⟩
  | w :: ws, base, exits, h, hole, L, rest => by
      have h1 := shiftSlotL_exec h.sl1 hole w L (warena ws ++ rest)
      obtain ⟨t2, ht2, hs2⟩ := rep_shiftSlotL_exec ws h.seq_right none ((wslot w).reverse ++ L) rest
      have hite : (if ws.isEmpty then none :: rest else none :: rest) = none :: rest := by cases ws <;> rfl
      rw [hite] at hs2
      refine ⟨(6 * w.length + 4) + t2, by simp only [warena, List.length_append, wslot_len]; omega, ?_⟩
      rw [entry_of_pos (Nat.add_pos_left shiftSlotL_len_pos _) base exits, warena,
        List.append_assoc, List.reverse_append, List.append_assoc]
      exact execComp h1 hs2

/-- State of a `k`-stack binary machine: `k` binary words indexed by `Fin k`. -/
abbrev SState (k : Nat) := Fin k → Word

/-- Update stack `j` of a `k`-stack state to `w`. -/
def supd {k : Nat} (s : SState k) (j : Fin k) (w : Word) : SState k := fun i => if i = j then w else s i

/-- List view of a `k`-stack state. -/
def stoList {k : Nat} (s : SState k) : List Word := (List.finRange k).map s

/-- Sum of bit-lengths of all `k` stacks. -/
def totalLen {k : Nat} (s : SState k) : Nat := ((stoList s).map List.length).sum

@[simp] private theorem stoList_length {k : Nat} (s : SState k) : (stoList s).length = k := by simp [stoList]

private theorem warena_stoList_len {k : Nat} (s : SState k) : (warena (stoList s)).length = totalLen s + k := by
  rw [warena_len, stoList_length]; rfl

private theorem stoList_split {k : Nat} (s : SState k) (j : Fin k) :
    let pre := (stoList s).take j.val
    let post := (stoList s).drop (j.val + 1)
    stoList s = pre ++ s j :: post ∧ pre.length = j.val ∧ post.length = k - 1 - j.val ∧
    ∀ w, stoList (supd s j w) = pre ++ w :: post := by
  have hj : j.val < (stoList s).length := by simp only [stoList_length, j.isLt]
  have hget : GetElem.getElem (stoList s) j.val hj = s j := by
    simp only [stoList, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
  have hprelen : ((stoList s).take j.val).length = j.val := by
    simp only [List.length_take, stoList_length, Nat.min_eq_left (Nat.le_of_lt j.isLt)]
  refine ⟨by conv_lhs => rw [← List.take_append_drop j.val (stoList s), List.drop_eq_getElem_cons hj, hget],
    hprelen, by simp only [List.length_drop, stoList_length]; omega, fun w => ?_⟩
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, List.length_drop, stoList_length, hprelen]; omega
  intro i hi1 hi2
  have hi : i < k := by simpa only [stoList_length] using hi1
  by_cases hlt : i < j.val
  · have hne : (⟨i, hi⟩ : Fin k) ≠ j := fun he => Nat.ne_of_lt hlt (congrArg Fin.val he)
    rw [List.getElem_append_left (by rw [hprelen]; exact hlt), List.getElem_take]
    simp only [stoList, supd, hne, ↓reduceIte, List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  · have hle : ((stoList s).take j.val).length ≤ i := by rw [hprelen]; omega
    rw [List.getElem_append_right hle]; simp only [hprelen]
    by_cases heq : i = j.val
    · simp only [heq, Nat.sub_self, List.getElem_cons_zero, stoList, List.getElem_map,
        List.getElem_finRange, Fin.cast_mk, supd, ↓reduceIte]
    · have hne : (⟨i, hi⟩ : Fin k) ≠ j := fun he => heq (congrArg Fin.val he)
      have hlt_sub : i - j.val < (w :: (stoList s).drop (j.val + 1)).length := by
        simp only [List.length_cons, List.length_drop, stoList_length]; omega
      have hd : 0 < i - j.val := by omega
      rw [List.getElem_cons hlt_sub]
      simp only [Nat.ne_of_gt hd, ↓reduceDIte, List.getElem_drop, stoList, supd, hne, ↓reduceIte,
        List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      congr 1; exact Fin.ext (by dsimp only; omega)

/-- Structured `k`-stack binary machine language compiling directly to `BinaryBlock.Block 1`. -/
inductive SProg (k : Nat) where
  | nop
  | push (j : Fin k) (b : Bool)
  | pop (j : Fin k) (pNil p0 p1 : SProg k)
  | seq (p1 p2 : SProg k)
  | whilePop (j : Fin k) (p0 p1 : SProg k)

/-- Exact step- and space-counted operational semantics of `SProg k`. -/
inductive SRuns {k : Nat} : SProg k → SState k → Nat → Nat → SState k → Prop where
  | nop (s : SState k) : SRuns .nop s 0 (totalLen s) s
  | push (j : Fin k) (b : Bool) (s : SState k) : SRuns (.push j b) s 1 (totalLen s + 1) (supd s j (b :: s j))
  | popNil {j : Fin k} {pN p0 p1 : SProg k} {s s' : SState k} {t m : Nat} :
      s j = [] → SRuns pN s t m s' → SRuns (.pop j pN p0 p1) s (t + 1) (max (totalLen s) m) s'
  | popCons {j : Fin k} {pN p0 p1 : SProg k} {b : Bool} {bs : Word} {s s' : SState k} {t m : Nat} :
      s j = b :: bs → SRuns (if b then p1 else p0) (supd s j bs) t m s' →
      SRuns (.pop j pN p0 p1) s (t + 1) (max (totalLen s) m) s'
  | seq {p1 p2 : SProg k} {s s1 s2 : SState k} {t1 t2 m1 m2 : Nat} :
      SRuns p1 s t1 m1 s1 → SRuns p2 s1 t2 m2 s2 → SRuns (.seq p1 p2) s (t1 + t2) (max m1 m2) s2
  | whileNil {j : Fin k} {p0 p1 : SProg k} {s : SState k} :
      s j = [] → SRuns (.whilePop j p0 p1) s 1 (totalLen s) s
  | whileCons {j : Fin k} {p0 p1 : SProg k} {b : Bool} {bs : Word} {s s1 s2 : SState k} {t1 t2 m1 m2 : Nat} :
      s j = b :: bs → SRuns (if b then p1 else p0) (supd s j bs) t1 m1 s1 →
      SRuns (.whilePop j p0 p1) s1 t2 m2 s2 →
      SRuns (.whilePop j p0 p1) s (t1 + t2 + 1) (max (totalLen s) (max m1 m2)) s2

/-- Physical `BinaryBlock.Block 1` implementing `SProg.push j b` on a `k`-stack arena. -/
def pushSlotBlock (k j : Nat) (b : Bool) : Block 1 :=
  (repBlock j skipSlotR).seq <| (shiftSlotR (some b)).seq <|
    (repBlock (k - 1 - j) (shiftSlotR none)).seq <| (Block.atom 3).seq <|
      (Block.atom 2).seq (repBlock k skipSlotL)

/-- Physical `BinaryBlock.Block 2` testing whether slot `j` is empty (exit 0) or non-empty (exit 1). -/
def testSlotNonEmpty (j : Nat) : Block 2 :=
  (repBlock j skipSlotR).seq <| (Block.branch3 (0, 3) (1, 4) (1, 5)).seq2
    ((repBlock j skipSlotL).retarget (fun _ => 0)) (Block.branch3 (1, 3) (1, 4) (1, 5))

/-- Physical `BinaryBlock.Block 1` shifting slots `j..k-1` left, returning home, and running `B`. -/
def finishPopSlot (k j : Nat) (B : Block 1) : Block 1 :=
  (repBlock (k - j) shiftSlotL).seq <| (repBlock k skipSlotL).seq B

/-- Compile any structured `SProg k` into a relocatable 1-exit `BinaryBlock.Block 1`. -/
def compileSProg {k : Nat} : SProg k → Block 1
  | .nop => Block.nop
  | .push j b => pushSlotBlock k j.val b
  | .pop j pNil p0 p1 =>
      (testSlotNonEmpty j.val).seq2 (compileSProg pNil)
        ((Block.branch3 (0, 3) (0, 4) (1, 5)).seq2
          (finishPopSlot k j.val (compileSProg p0)) (finishPopSlot k j.val (compileSProg p1)))
  | .seq p1 p2 => (compileSProg p1).seq (compileSProg p2)
  | .whilePop j p0 p1 =>
      Block.loop <| (testSlotNonEmpty j.val).seq2 (Block.nop.retarget (fun _ => 0))
        ((Block.branch3 (0, 3) (0, 4) (1, 5)).seq2
          ((finishPopSlot k j.val (compileSProg p0)).retarget (fun _ => 1))
          ((finishPopSlot k j.val (compileSProg p1)).retarget (fun _ => 1)))

private theorem pushSlotBlock_exec {k : Nat} {p : BinaryMachine.Program} {base : Nat}
    {exits : Fin 1 → Nat} (j : Fin k) (b : Bool)
    (h : Installed (pushSlotBlock k j.val b) p base exits) (s : SState k) (nl nr : Nat) :
    ∃ t nl' nr', t ≤ 10 * (totalLen s + k + 1) ∧
      Executes (BinaryMachine.step p)
        (entry (pushSlotBlock k j.val b) base exits, rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) t
        (exits 0, rView (blanks nl') (warena (stoList (supd s j (b :: s j))) ++ blanks (nr' + 1))) := by
  obtain ⟨hsplit, hpre, hpost, hupd⟩ := stoList_split s j
  set pre := (stoList s).take j.val; set post := (stoList s).drop (j.val + 1)
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have h1 := rep_skipSlotR_exec pre (hpre ▸ h.sl1) (blanks nl) (warena (s j :: post) ++ blanks (nr + 1))
  have hsr := h.seq_right
  obtain ⟨t2, ht2, hs2⟩ := shiftSlotR_exec hsr.sl1 (s j) ((warena pre).reverse ++ blanks nl) (warena post ++ blanks (nr + 1))
  have hsr2 := hsr.seq_right
  have hpost_inst : Installed (repBlock post.length (shiftSlotR none)) p
      (base + (repBlock j.val skipSlotR).len + (shiftSlotR (some b)).len)
      (exits1 (entry ((Block.atom 3).seq ((Block.atom 2).seq (repBlock k skipSlotL)))
        (base + (repBlock j.val skipSlotR).len + (shiftSlotR (some b)).len +
          (repBlock (k - 1 - j.val) (shiftSlotR none)).len) exits)) := by
    rw [hpost]; exact hsr2.sl1
  obtain ⟨t3, ht3, hs3⟩ := rep_shiftSlotR_none_exec post hpost_inst
    ((some b :: (s j).map some).reverse ++ ((warena pre).reverse ++ blanks nl)) (blanks (nr + 1))
  have hsr3 := hsr2.seq_right
  set L1 := (some b :: (s j).map some).reverse ++ ((warena pre).reverse ++ blanks nl)
  set L3 := if post.isEmpty then L1 else (warena post).reverse.tail ++ [none] ++ L1
  have hs4 := Block.atom_exec (hsr3.slp1 (by simp only [Block.seq_len, Block.atom_len]; omega))
    (t := rView L3 (blanks (nr + 1))) (t' := rView L3 (blanks (nr + 1))) rfl
  have hsr4 := hsr3.seq_right
  have hs5 := Block.atom_exec hsr4.sl1 (t := rView L3 (blanks (nr + 1)))
    (t' := rView (none :: L3) (blanks (max nr 1))) (congrArg some (right_rView_blanks_succ L3 nr))
  have hlen_upd : (stoList (supd s j (b :: s j))).length = k := stoList_length _
  have hnr' : blanks (max nr 1) = none :: blanks (max nr 1 - 1) := by cases nr <;> simp [blanks, List.replicate_succ]
  have hupd_inst : Installed (repBlock (stoList (supd s j (b :: s j))).length skipSlotL) p
      (base + (repBlock j.val skipSlotR).len + (shiftSlotR (some b)).len +
        (repBlock (k - 1 - j.val) (shiftSlotR none)).len + (Block.atom 3).len + (Block.atom 2).len) exits := by
    rw [hlen_upd]; exact hsr4.seq_right
  have hs6 := rep_skipSlotL_exec (stoList (supd s j (b :: s j))) hupd_inst
    (blanks nl) none (blanks (max nr 1 - 1)) (blanks_head nl)
  rw [← hnr'] at hs6
  have hL_fin : none :: L3 = (warena (stoList (supd s j (b :: s j)))).reverse ++ blanks nl := by
    rw [hupd (b :: s j)]
    cases hpe : post with
    | nil =>
        simp [L3, L1, hpe, warena_append, warena, wslot, List.append_assoc]
    | cons u us =>
        have hrev : (warena (u :: us)).reverse = none :: (warena (u :: us)).reverse.tail :=
          warena_rev_head_none u us
        dsimp only [L3, L1]; rw [hpe]
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.singleton_append]
        rw [← List.cons_append, ← hrev]
        simp [warena_append, warena, wslot, List.append_assoc]
  rw [hL_fin] at hs5
  have hne_upd : (stoList (supd s j (b :: s j))).isEmpty = false := by
    cases hst : stoList (supd s j (b :: s j)) with
    | nil => have := congrArg List.length hst; simp [hlen_upd] at this; omega
    | cons _ _ => rfl
  rw [hne_upd] at hs6; simp only [Bool.false_eq_true, ↓reduceIte, blanks_cons_tail] at hs6
  have htotal : (warena (stoList s)).length = (warena pre).length + ((s j).length + 1) + (warena post).length := by
    rw [hsplit, warena_append, warena, List.length_append, List.length_append, wslot_len]; omega
  have htotal' : (warena (stoList (supd s j (b :: s j)))).length = (warena (stoList s)).length + 1 := by
    rw [hupd, hsplit, warena_append, warena_append, warena, warena, List.length_append,
      List.length_append, List.length_append, List.length_append, wslot_len, wslot_len, List.length_cons]; omega
  have hwlen := warena_stoList_len s
  have he2 : entry ((shiftSlotR (some b)).seq ((repBlock (k - 1 - j.val) (shiftSlotR none)).seq
      ((Block.atom 3).seq ((Block.atom 2).seq (repBlock k skipSlotL)))))
      (base + (repBlock j.val skipSlotR).len) exits = base + (repBlock j.val skipSlotR).len :=
    entry_of_pos (Nat.add_pos_left (by rw [shiftSlotR_len]; omega) _) _ _
  have he3 : entry ((Block.atom 3).seq ((Block.atom 2).seq (repBlock k skipSlotL)))
      (base + (repBlock j.val skipSlotR).len + 6 + (repBlock (k - 1 - j.val) (shiftSlotR none)).len) exits =
      base + (repBlock j.val skipSlotR).len + 6 + (repBlock (k - 1 - j.val) (shiftSlotR none)).len :=
    entry_of_pos (Nat.add_pos_left (by decide) _) _ _
  simp only [hpre, he2, exits1_app, warena, List.append_assoc] at h1
  simp only [entry_seq, shiftSlotR_len, he3, exits1_app] at hs2
  simp only [hpost, shiftSlotR_len, he3, exits1_app] at hs3
  simp only [shiftSlotR_len] at hs4
  simp only [exits1_app, Block.atom_len, shiftSlotR_len] at hs5
  simp only [hlen_upd, Block.atom_len, shiftSlotR_len] at hs6
  have hpost_len : post.length ≤ k := by simp only [post, List.length_drop, stoList_length]; omega
  refine ⟨(warena pre).length + (t2 + (t3 + (1 + (1 + ((warena (stoList (supd s j (b :: s j)))).length + 2 * k))))),
    max nl 1, max nr 1 - 1, by omega, ?_⟩
  rw [pushSlotBlock, entry_seq, he2, hsplit, warena_append, warena, List.append_assoc, List.append_assoc,
    show max nr 1 - 1 + 1 = max nr 1 by omega]
  exact execComp h1 (execComp hs2 (execComp hs3 (execComp hs4 (execComp hs5 hs6))))

private theorem testSlotNonEmpty_he2 (j base : Nat) (exits : Fin 2 → Nat) :
    entry ((Block.branch3 (0, 3) (1, 4) (1, 5)).seq2
      ((repBlock j skipSlotL).retarget (fun _ => (0 : Fin 2))) (Block.branch3 (1, 3) (1, 4) (1, 5)))
      (base + (repBlock j skipSlotR).len) exits = base + (repBlock j skipSlotR).len :=
  entry_of_pos (by simp only [Block.seq2_len, Block.branch3_len]; omega) _ _

private theorem testSlotNonEmpty_exec_nil {k : Nat} {p : BinaryMachine.Program} {base : Nat}
    {exits : Fin 2 → Nat} (j : Fin k) (h : Installed (testSlotNonEmpty j.val) p base exits)
    (s : SState k) (hsj : s j = []) (nl nr : Nat) :
    ∃ t nl', t ≤ 4 * (totalLen s + k + 1) ∧
      Executes (BinaryMachine.step p)
        (entry (testSlotNonEmpty j.val) base exits, rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) t
        (exits 0, rView (blanks nl') (warena (stoList s) ++ blanks (nr + 1))) := by
  obtain ⟨hsplit, hpre, _, _⟩ := stoList_split s j
  set pre := (stoList s).take j.val; set post := (stoList s).drop (j.val + 1)
  have h1 := rep_skipSlotR_exec pre (hpre ▸ h.sl1) (blanks nl) (warena (s j :: post) ++ blanks (nr + 1))
  obtain ⟨hbr, hret, _⟩ := h.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hent_eq : entry ((repBlock j.val skipSlotL).retarget (fun _ => (0 : Fin 2)))
      (base + (repBlock j.val skipSlotR).len + 1) exits =
      entry (repBlock j.val skipSlotL) (base + (repBlock j.val skipSlotR).len + 1) (exits1 (exits 0)) := by
    unfold entry Block.retarget; simp only [Nat.zero_lt_one, Nat.zero_lt_two, ↓reduceDIte, exits1_app]; rfl
  have hbr_s : Executes (BinaryMachine.step p)
      (base + (repBlock j.val skipSlotR).len, rView ((warena pre).reverse ++ blanks nl) (none :: (warena post ++ blanks (nr + 1)))) 1
      (entry (repBlock j.val skipSlotL) (base + (repBlock j.val skipSlotR).len + 1) (exits1 (exits 0)),
        rView ((warena pre).reverse ++ blanks nl) (none :: (warena post ++ blanks (nr + 1)))) := by
    simpa only [rView, List.head?_cons, Option.getD_some, Block.branch3_len, exits2_zero, hent_eq] using
      Block.branch3_exec hbr (t := rView ((warena pre).reverse ++ blanks nl) (none :: (warena post ++ blanks (nr + 1))))
        (t' := rView ((warena pre).reverse ++ blanks nl) (none :: (warena post ++ blanks (nr + 1)))) rfl
  have hback := rep_skipSlotL_exec pre (hpre ▸ hret.retarget) (blanks nl) none (warena post ++ blanks (nr + 1)) (blanks_head nl)
  have htot : (warena pre).length ≤ (warena (stoList s)).length := by rw [hsplit, warena_append, List.length_append]; omega
  have hwlen := warena_stoList_len s
  rw [testSlotNonEmpty, entry_seq, hsplit, hsj, warena_append, warena, wslot, List.map_nil,
    List.nil_append, List.singleton_append, List.append_assoc, List.cons_append]
  rw [hsj, warena, wslot, List.map_nil, List.nil_append, List.singleton_append, List.cons_append] at h1
  simp only [hpre, testSlotNonEmpty_he2, exits1_app] at h1
  refine ⟨(warena pre).length + (1 + ((warena pre).length + 2 * pre.length)),
    if pre.isEmpty then nl else max nl 1, by omega, execComp h1 (execComp hbr_s ?_)⟩
  unfold exits1
  cases hpe : pre.isEmpty <;>
    simpa only [hpe, hpre, blanks_cons_tail, Block.branch3_len, List.cons_append, List.append_assoc,
      ↓reduceIte, Bool.false_eq_true] using hback

private theorem testSlotNonEmpty_exec_cons {k : Nat} {p : BinaryMachine.Program} {base : Nat}
    {exits : Fin 2 → Nat} (j : Fin k) (h : Installed (testSlotNonEmpty j.val) p base exits)
    (s : SState k) {b : Bool} {bs : Word} (hsj : s j = b :: bs) (nl nr : Nat) :
    ∃ t, t ≤ totalLen s + k + 2 ∧
      Executes (BinaryMachine.step p)
        (entry (testSlotNonEmpty j.val) base exits, rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) t
        (exits 1, rView ((warena ((stoList s).take j.val)).reverse ++ blanks nl)
          (some b :: (wslot bs ++ warena ((stoList s).drop (j.val + 1)) ++ blanks (nr + 1)))) := by
  obtain ⟨hsplit, hpre, _, _⟩ := stoList_split s j
  set pre := (stoList s).take j.val; set post := (stoList s).drop (j.val + 1)
  have h1 := rep_skipSlotR_exec pre (hpre ▸ h.sl1) (blanks nl) (warena (s j :: post) ++ blanks (nr + 1))
  obtain ⟨hbr, _, hgo1⟩ := h.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  set tmid := rView ((warena pre).reverse ++ blanks nl) (some b :: (wslot bs ++ warena post ++ blanks (nr + 1)))
  have hpos_b3 : 0 < (Block.branch3 (1, 3) (1, 4) (1, 5) : Block 2).len := Nat.zero_lt_one
  have hstep1 : Executes (BinaryMachine.step p) (base + (repBlock j.val skipSlotR).len, tmid) 1
      (base + (repBlock j.val skipSlotR).len + 1 + ((repBlock j.val skipSlotL).retarget (fun _ => (0 : Fin 2))).len,
        tmid) := by
    cases b <;> simpa only [tmid, rView, List.head?_cons, Option.getD_some, exits2_one, Block.branch3_len,
      entry_of_pos hpos_b3] using Block.branch3_exec hbr (t := tmid) (t' := tmid) rfl
  have hstep2 : Executes (BinaryMachine.step p)
      (base + (repBlock j.val skipSlotR).len + 1 + ((repBlock j.val skipSlotL).retarget (fun _ => (0 : Fin 2))).len,
        tmid) 1 (exits 1, tmid) := by
    cases b <;> simpa only [tmid, rView, List.head?_cons, Option.getD_some, Block.branch3_len] using
      Block.branch3_exec hgo1 (t := tmid) (t' := tmid) rfl
  have htot : (warena pre).length ≤ (warena (stoList s)).length := by rw [hsplit, warena_append, List.length_append]; omega
  have hwlen := warena_stoList_len s
  rw [testSlotNonEmpty, entry_seq, testSlotNonEmpty_he2, hsplit, hsj, warena_append, warena, wslot, List.map_cons]
  simp only [List.cons_append, List.append_assoc, List.nil_append]
  simp only [hpre, testSlotNonEmpty_he2, exits1_app, hsj, warena, wslot, List.map_cons,
    List.cons_append, List.nil_append, List.append_assoc] at h1
  have htmid : tmid = rView ((warena pre).reverse ++ blanks nl)
      (some b :: (List.map some bs ++ none :: (warena post ++ blanks (nr + 1)))) := by
    simp only [tmid, wslot, List.append_assoc, List.cons_append, List.nil_append]
  rw [← htmid] at h1
  exact ⟨(warena pre).length + 2, by omega, execComp h1 (execComp hstep1 hstep2)⟩

private theorem finishPopSlot_exec {k : Nat} {p : BinaryMachine.Program} {base : Nat}
    {exits : Fin 1 → Nat} (j : Fin k) {B : Block 1} (h : Installed (finishPopSlot k j.val B) p base exits)
    (s : SState k) {b : Bool} {bs : Word} (hsj : s j = b :: bs) (nl nr : Nat) :
    ∃ t nl', t ≤ 10 * (totalLen s + k + 1) ∧
      Executes (BinaryMachine.step p)
        (entry (finishPopSlot k j.val B) base exits,
          rView ((warena ((stoList s).take j.val)).reverse ++ blanks nl)
            (some b :: (wslot bs ++ warena ((stoList s).drop (j.val + 1)) ++ blanks (nr + 1)))) t
        (entry B (base + (repBlock (k - j.val) shiftSlotL).len + (repBlock k skipSlotL).len) exits,
          rView (blanks nl') (warena (stoList (supd s j bs)) ++ blanks (nr + 2))) := by
  obtain ⟨hsplit, hpre, hpost, hupd⟩ := stoList_split s j
  set pre := (stoList s).take j.val; set post := (stoList s).drop (j.val + 1)
  have hlen_rem : (bs :: post).length = k - j.val := by simp [hpost]; omega
  have hlen_upd : (stoList (supd s j bs)).length = k := stoList_length _
  have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hrem_inst : Installed (repBlock (bs :: post).length shiftSlotL) p base
      (exits1 (entry ((repBlock k skipSlotL).seq B) (base + (repBlock (k - j.val) shiftSlotL).len) exits)) := by
    rw [hlen_rem]; exact h.sl1
  obtain ⟨t1, ht1, hs1⟩ := rep_shiftSlotL_exec (bs :: post) hrem_inst (some b)
    ((warena pre).reverse ++ blanks nl) (blanks (nr + 1))
  have hupd_inst : Installed (repBlock (stoList (supd s j bs)).length skipSlotL) p
      (base + (repBlock (k - j.val) shiftSlotL).len)
      (exits1 (entry B (base + (repBlock (k - j.val) shiftSlotL).len + (repBlock k skipSlotL).len) exits)) := by
    rw [hlen_upd]; exact h.seq_right.sl1
  have hs2 := rep_skipSlotL_exec (stoList (supd s j bs)) hupd_inst
    (blanks nl) none (blanks (nr + 1)) (blanks_head nl)
  have hne_upd : (stoList (supd s j bs)).isEmpty = false := by
    cases hst : stoList (supd s j bs) with
    | nil => have := congrArg List.length hst; simp [hlen_upd] at this; omega
    | cons _ _ => rfl
  have hrev_upd : (warena (bs :: post)).reverse ++ ((warena pre).reverse ++ blanks nl) =
      (warena (stoList (supd s j bs))).reverse ++ blanks nl := by rw [hupd bs]; simp [warena_append, List.append_assoc]
  rw [hrev_upd] at hs1
  simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hs1
  simp only [hne_upd, Bool.false_eq_true, ↓reduceIte, blanks_cons_tail] at hs2
  have hlen1 : (warena (bs :: post)).length ≤ (warena (stoList s)).length := by
    rw [hsplit, hsj, warena_append, warena, warena, wslot, wslot, List.map_cons, List.cons_append]
    simp only [List.length_append, List.length_cons, List.length_map]; omega
  have hlen2 : (warena (stoList (supd s j bs))).length ≤ (warena (stoList s)).length := by
    rw [hupd, hsplit, hsj, warena_append, warena_append, warena, warena, wslot, wslot, List.map_cons, List.cons_append]
    simp only [List.length_append, List.length_cons, List.length_map]; omega
  have hwlen := warena_stoList_len s
  simp only [warena, List.append_assoc, entry_seq, exits1_app, hlen_rem] at hs1
  simp only [hlen_upd, exits1_app] at hs2
  rw [show none :: blanks (nr + 1) = blanks (nr + 2) from rfl] at hs2
  refine ⟨t1 + ((warena (stoList (supd s j bs))).length + 2 * k), max nl 1, by omega, ?_⟩
  rw [finishPopSlot, entry_seq, entry_seq, List.append_assoc]; exact execComp hs1 hs2

private theorem compileS_pop_time {t1 t2 t m c M k : Nat}
    (ht1 : t1 ≤ c) (hc : c ≤ 16 * (M + k + 1)) (ht2 : t2 ≤ 16 * t * (m + k + 1)) (hm : m ≤ M) :
    t1 + t2 ≤ 16 * (t + 1) * (M + k + 1) := by
  have hmul : 16 * t * (m + k + 1) ≤ 16 * t * (M + k + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add 16, Nat.mul_one, Nat.add_mul]; omega

private theorem compileS_seq_time {t1 t2 a b m1 m2 k : Nat}
    (h1 : t1 ≤ 16 * a * (m1 + k + 1)) (h2 : t2 ≤ 16 * b * (m2 + k + 1)) :
    t1 + t2 ≤ 16 * (a + b) * (max m1 m2 + k + 1) := by
  have hm1 : 16 * a * (m1 + k + 1) ≤ 16 * a * (max m1 m2 + k + 1) := Nat.mul_le_mul_left _ (by have := le_max_left m1 m2; omega)
  have hm2 : 16 * b * (m2 + k + 1) ≤ 16 * b * (max m1 m2 + k + 1) := Nat.mul_le_mul_left _ (by have := le_max_right m1 m2; omega)
  rw [Nat.mul_add 16, Nat.add_mul]; omega

private theorem compileS_while_time {ts tf T1 T2 t1 t2 m1 m2 S M k : Nat}
    (hts : ts ≤ S + k + 2) (htf : tf ≤ 10 * (S + k + 1))
    (hT1 : T1 ≤ 16 * t1 * (m1 + k + 1)) (hT2 : T2 ≤ 16 * t2 * (m2 + k + 1))
    (hS : S ≤ M) (hm1 : m1 ≤ M) (hm2 : m2 ≤ M) :
    ts + (1 + (tf + (T1 + T2))) ≤ 16 * (t1 + t2 + 1) * (M + k + 1) := by
  have h1 : 16 * t1 * (m1 + k + 1) ≤ 16 * t1 * (M + k + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : 16 * t2 * (m2 + k + 1) ≤ 16 * t2 * (M + k + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add 16, Nat.mul_add 16, Nat.mul_one, Nat.add_mul, Nat.add_mul]; omega

private theorem testSlotNonEmpty_len_pos (j : Nat) : 0 < (testSlotNonEmpty j).len := by
  simp only [testSlotNonEmpty, Block.seq_len, Block.seq2_len, Block.branch3_len]; omega

private theorem finishPopSlot_len_pos (k j : Nat) (hk : 0 < k) (B : Block 1) : 0 < (finishPopSlot k j B).len := by
  simp only [finishPopSlot, Block.seq_len, repBlock_len, skipSlotL_len]; omega

private theorem whileBodyBlk_len_pos {k : Nat} (j : Fin k) (p0 p1 : SProg k) :
    0 < ((testSlotNonEmpty j.val).seq2 (Block.nop.retarget (fun _ => (0 : Fin 2)))
      ((Block.branch3 (0, 3) (0, 4) (1, 5)).seq2
        ((finishPopSlot k j.val (compileSProg p0)).retarget (fun _ => (1 : Fin 2)))
        ((finishPopSlot k j.val (compileSProg p1)).retarget (fun _ => (1 : Fin 2))))).len := by
  have := testSlotNonEmpty_len_pos j.val; simp only [Block.seq2_len, Block.branch3_len]; omega

/-- **Main `SProg → BinaryMachine` Compilation Theorem:**
Any `SProg k` execution taking `t` stack operations with peak total stack length `m` executes
physically on the compiled `BinaryBlock.Block 1` in at most `16 * t * (m + k + 1)` TM0 steps. -/
theorem compileSProg_exec {k : Nat} {P : SProg k} {s s' : SState k} {t m : Nat}
    (hr : SRuns P s t m s') :
    ∀ {p : BinaryMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (compileSProg P) p base exits) (nl nr : Nat),
      ∃ T nl' nr', T ≤ 16 * t * (m + k + 1) ∧
        Executes (BinaryMachine.step p)
          (entry (compileSProg P) base exits, rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) T
          (exits 0, rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))) := by
  induction hr with
  | nop s => intro _ _ _ _ nl nr; exact ⟨0, nl, nr, Nat.zero_le _, Executes.refl _⟩
  | push j b s =>
      intro p base exits h nl nr
      obtain ⟨T, nl', nr', hT, hex⟩ := pushSlotBlock_exec j b h s nl nr
      exact ⟨T, nl', nr', by rw [Nat.mul_one]; omega, hex⟩
  | @popNil j pN p0 p1 s s' t m hsj hN ih =>
      intro p base exits h nl nr
      obtain ⟨htest, hpN, _⟩ := h.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      obtain ⟨t1, nl1, ht1, hex1⟩ := testSlotNonEmpty_exec_nil j htest s hsj nl nr
      obtain ⟨t2, nl2, nr2, ht2, hex2⟩ := ih hpN nl1 nr
      rw [entry_of_pos (testSlotNonEmpty_len_pos j.val)] at hex1
      refine ⟨t1 + t2, nl2, nr2,
        compileS_pop_time ht1 (by have := le_max_left (totalLen s) m; omega) ht2 (le_max_right _ _), ?_⟩
      rw [entry_of_pos (by simp only [compileSProg, Block.seq2_len]; have := testSlotNonEmpty_len_pos j.val; omega)]
      exact execComp hex1 hex2
  | @popCons j pN p0 p1 b bs s s' t m hsj hb ih =>
      intro p base exits h nl nr
      obtain ⟨htest, _, hbranch⟩ := h.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      obtain ⟨t1, ht1, hex1⟩ := testSlotNonEmpty_exec_cons j htest s hsj nl nr
      obtain ⟨hbr2, hf0, hf1⟩ := hbranch.seq2_parts (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
      have hpos_b : 0 < ((Block.branch3 (0, 3) (0, 4) (1, 5)).seq2
          (finishPopSlot k j.val (compileSProg p0)) (finishPopSlot k j.val (compileSProg p1))).len := by
        simp only [Block.seq2_len, Block.branch3_len]; omega
      rw [entry_of_pos (testSlotNonEmpty_len_pos j.val), entry_of_pos hpos_b] at hex1
      have hM1 : totalLen s ≤ max (totalLen s) m := le_max_left _ _
      let t_mid := rView ((warena ((stoList s).take j.val)).reverse ++ blanks nl)
        (some b :: (wslot bs ++ warena ((stoList s).drop (j.val + 1)) ++ blanks (nr + 1)))
      have finish_pop : ∀ {pb : SProg k} {bb : Nat},
          Installed (finishPopSlot k j.val (compileSProg pb)) p bb exits →
          Executes (BinaryMachine.step p)
            (base + (testSlotNonEmpty j.val).len + (compileSProg pN).len, t_mid) 1
            (entry (finishPopSlot k j.val (compileSProg pb)) bb exits, t_mid) →
          (∀ {p' : BinaryMachine.Program} {base' : Nat} {exits' : Fin 1 → Nat},
            Installed (compileSProg pb) p' base' exits' → ∀ nl' nr', ∃ T nl'' nr'', T ≤ 16 * t * (m + k + 1) ∧
              Executes (BinaryMachine.step p')
                (entry (compileSProg pb) base' exits',
                  rView (blanks nl') (warena (stoList (supd s j bs)) ++ blanks (nr' + 1))) T
                (exits' 0, rView (blanks nl'') (warena (stoList s') ++ blanks (nr'' + 1)))) →
          ∃ T nl' nr', T ≤ 16 * (t + 1) * (max (totalLen s) m + k + 1) ∧
            Executes (BinaryMachine.step p) (base, rView (blanks nl) (warena (stoList s) ++ blanks (nr + 1))) T
              (exits 0, rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))) := by
        intro pb bb hfb hex_br ihb
        obtain ⟨t2, nl2, ht2, hex2⟩ := finishPopSlot_exec j hfb s hsj nl nr
        obtain ⟨t3, nl3, nr3, ht3, hex3⟩ := ihb hfb.seq_right.seq_right nl2 (nr + 1)
        refine ⟨t1 + (1 + (t2 + t3)), nl3, nr3, ?_, execComp hex1 (execComp hex_br (execComp hex2 hex3))⟩
        rw [← Nat.add_assoc, ← Nat.add_assoc]
        exact compileS_pop_time (t1 := t1 + 1 + t2) (c := 11 * (totalLen s + k + 1) + 3)
          (M := max (totalLen s) m) (by omega) (by omega) ht3 (le_max_right _ _)
      rw [entry_of_pos (by simp only [compileSProg, Block.seq2_len]; have := testSlotNonEmpty_len_pos j.val; omega)]
      have hex_br := Block.branch3_exec hbr2 (t := t_mid) (t' := t_mid) (by cases b <;> dsimp only [t_mid] <;> rfl)
      cases b
      · simp only [t_mid, rView, List.head?_cons, Option.getD_some, exits2_zero, Block.branch3_len] at hex_br
        exact finish_pop hf0 hex_br ih
      · simp only [t_mid, rView, List.head?_cons, Option.getD_some, exits2_one, Block.branch3_len] at hex_br
        exact finish_pop hf1 hex_br ih
  | @seq p1 p2 s s1 s2 t1 t2 m1 m2 h1 h2 ih1 ih2 =>
      intro p base exits h nl nr
      obtain ⟨T1, nl1, nr1, hT1, hex1⟩ := ih1 h.sl1 nl nr
      obtain ⟨T2, nl2, nr2, hT2, hex2⟩ := ih2 h.seq_right nl1 nr1
      refine ⟨T1 + T2, nl2, nr2, compileS_seq_time hT1 hT2, ?_⟩
      rw [compileSProg, entry_seq]; exact execComp hex1 hex2
  | @whileNil j p0 p1 s hsj =>
      intro p base exits h nl nr
      obtain ⟨htest, _, _⟩ := (h.loop (whileBodyBlk_len_pos j p0 p1)).seq2_parts
        (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
      obtain ⟨t1, nl1, ht1, hex1⟩ := testSlotNonEmpty_exec_nil j htest s hsj nl nr
      rw [entry_of_pos (testSlotNonEmpty_len_pos j.val)] at hex1
      refine ⟨t1, nl1, nr, by rw [Nat.mul_one]; omega, ?_⟩
      rw [entry_of_pos (show 0 < (compileSProg (.whilePop j p0 p1)).len by
        simpa only [compileSProg, Block.loop_len] using whileBodyBlk_len_pos j p0 p1)]
      simpa only [Block.retarget, Block.nop, entry, exits2, Nat.zero_lt_two, ↓reduceIte, ↓reduceDIte] using hex1
  | @whileCons j p0 p1 b bs s s1 s2 t1 t2 m1 m2 hsj hb hrest ihb ihrest =>
      intro p base exits h nl nr
      obtain ⟨htest, _, hbranch⟩ := (h.loop (whileBodyBlk_len_pos j p0 p1)).seq2_parts
        (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
      obtain ⟨ts, hts, hex_s⟩ := testSlotNonEmpty_exec_cons j htest s hsj nl nr
      obtain ⟨hbr2, hf0_r, hf1_r⟩ := hbranch.seq2_parts (Or.inl Nat.zero_lt_two) (Or.inl Nat.zero_lt_two)
      have hpos_b : 0 < ((Block.branch3 (0, 3) (0, 4) (1, 5)).seq2
          ((finishPopSlot k j.val (compileSProg p0)).retarget (fun _ => (1 : Fin 2)))
          ((finishPopSlot k j.val (compileSProg p1)).retarget (fun _ => (1 : Fin 2)))).len := by
        simp only [Block.seq2_len, Block.branch3_len]; omega
      have hent_loop : entry (compileSProg (.whilePop j p0 p1)) base exits = base :=
        entry_of_pos (by simpa only [compileSProg, Block.loop_len] using whileBodyBlk_len_pos j p0 p1) _ _
      rw [entry_of_pos (testSlotNonEmpty_len_pos j.val), entry_of_pos hpos_b] at hex_s
      have hkpos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      let tbr := rView ((warena ((stoList s).take j.val)).reverse ++ blanks nl)
        (some b :: (wslot bs ++ warena ((stoList s).drop (j.val + 1)) ++ blanks (nr + 1)))
      have hex_br := Block.branch3_exec hbr2 (t := tbr) (t' := tbr) (by cases b <;> dsimp only [tbr] <;> rfl)
      cases b with
      | false =>
          have hf0 := hf0_r.retarget
          simp only [tbr, rView, List.head?_cons, Option.getD_some, exits2_zero, entry, Block.retarget_len,
            Nat.ne_of_gt (finishPopSlot_len_pos k j.val hkpos (compileSProg p0)), ↓reduceIte, Block.branch3_len] at hex_br
          obtain ⟨tf, nlf, htf, hex_f⟩ := finishPopSlot_exec j hf0 s hsj nl nr
          obtain ⟨T1, nl1, nr1, hT1, hex1⟩ := ihb hf0.seq_right.seq_right nlf (nr + 1)
          obtain ⟨T2, nl2, nr2, hT2, hex2⟩ := ihrest h nl1 nr1
          rw [entry_of_pos (finishPopSlot_len_pos k j.val hkpos (compileSProg p0))] at hex_f; rw [hent_loop] at hex2
          exact ⟨ts + (1 + (tf + (T1 + T2))), nl2, nr2,
            compileS_while_time hts htf hT1 hT2 (le_max_left _ _)
              (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)),
            by rw [hent_loop]; exact execComp hex_s (execComp hex_br (execComp hex_f (execComp hex1 hex2)))⟩
      | true =>
          have hf1 := hf1_r.retarget
          simp only [tbr, rView, List.head?_cons, Option.getD_some, exits2_one, entry, Block.retarget_len,
            Nat.ne_of_gt (finishPopSlot_len_pos k j.val hkpos (compileSProg p1)), ↓reduceIte, Block.branch3_len] at hex_br
          obtain ⟨tf, nlf, htf, hex_f⟩ := finishPopSlot_exec j hf1 s hsj nl nr
          obtain ⟨T1, nl1, nr1, hT1, hex1⟩ := ihb hf1.seq_right.seq_right nlf (nr + 1)
          obtain ⟨T2, nl2, nr2, hT2, hex2⟩ := ihrest h nl1 nr1
          rw [entry_of_pos (finishPopSlot_len_pos k j.val hkpos (compileSProg p1))] at hex_f; rw [hent_loop] at hex2
          exact ⟨ts + (1 + (tf + (T1 + T2))), nl2, nr2,
            compileS_while_time hts htf hT1 hT2 (le_max_left _ _)
              (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_right _ _) (le_max_right _ _)),
            by rw [hent_loop]; exact execComp hex_s (execComp hex_br (execComp hex_f (execComp hex1 hex2)))⟩

/-- Halt-opcode block terminating a transducer program in place (leaving the tape untouched). -/
def haltTransducerBlock : Block 0 := ⟨1, fun base _ => [constRow base 0], fun _ _ => rfl⟩

/-- Turn any `SProg (k + 1)` into a standalone `BinaryMachine.Program` transducer. -/
def compileSProgToBM {k : Nat} (P : SProg (k + 1)) : BinaryMachine.Program :=
  ((compileSProg P).seq haltTransducerBlock).toProgram

/-- Initial `(k + 1)`-stack state placing input `x` on stack `0` and `[]` on stacks `1..k`. -/
def initSState (k : Nat) (x : Word) : SState (k + 1) := fun i => if i.val = 0 then x else []

private theorem stoList_initSState (k : Nat) (x : Word) :
    stoList (initSState k x) = x :: List.replicate k [] := by
  apply List.ext_getElem (by simp [stoList])
  intro i _ _; simp only [stoList, List.getElem_map, List.getElem_finRange, initSState]
  cases i with | zero => rfl | succ _ => simp

/-- **Lift `SProg (k + 1)` with Polynomial Step/Space Bounds to `BMPolyTimeFn`.** -/
theorem bmPolyTimeFn_of_sprog {k : Nat} {f : Word → Word} (P : SProg (k + 1))
    (cT dT cM dM : Nat)
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ cT * (x.length + 1) ^ dT ∧ m ≤ cM * (x.length + 1) ^ dM ∧
      SRuns P (initSState k x) t m s' ∧ s' 0 = f x) :
    BMPolyTimeFn f := by
  let prog := compileSProgToBM P; let C := 16 * cT * (cM + k + 2) + 1; let D := dT + dM
  refine ⟨⟨prog, C, D, fun x => ?_⟩⟩
  obtain ⟨t, m, s', ht, hm, hruns, hout⟩ := hspec x
  have hinst : Installed ((compileSProg P).seq haltTransducerBlock) prog 0 Fin.elim0 := Installed.toProgram _
  have hinstP : Installed (compileSProg P) prog 0 (exits1 (compileSProg P).len) := by
    simpa only [entry_of_pos (show 0 < haltTransducerBlock.len from Nat.zero_lt_one), Nat.zero_add]
      using hinst.seq_left (Or.inr Nat.zero_lt_one)
  have hinstH : Installed haltTransducerBlock prog (compileSProg P).len Fin.elim0 := by
    simpa only [Nat.zero_add] using hinst.seq_right
  obtain ⟨T, nl', nr', hT, hex⟩ := compileSProg_exec hruns hinstP 0 0
  have hstart_cfg : BinaryMachine.toConfig (entry (compileSProg P) 0 (exits1 (compileSProg P).len),
      rView (blanks 0) (warena (stoList (initSState k x)) ++ blanks 1)) =
      BinaryMachine.toConfig (entry (compileSProg P) 0 (exits1 (compileSProg P).len), (BinaryMachine.initial x).2) := by
    rw [stoList_initSState, warena, wslot, warena_replicate_nil, List.append_assoc, List.append_assoc,
      show [none] ++ (blanks k ++ blanks 1) = List.replicate (k + 2) none by
        simp only [blanks, List.singleton_append, ← List.replicate_add, ← List.replicate_succ]]
    cases x with
    | nil =>
        rw [show ([].map some ++ List.replicate (k + 2) none : List Sym) = none :: List.replicate (k + 1) none by
          simp [List.replicate_succ]]
        simpa [rView, blanks, BinaryMachine.initial] using BinaryTapeCongruence.padding _ [] [] none 0 (k + 1)
    | cons b xs =>
        simpa [rView, blanks, BinaryMachine.initial] using BinaryTapeCongruence.padding _ [] (xs.map some) (some b) 0 (k + 2)
  have hent : entry (compileSProg P) 0 (exits1 (compileSProg P).len) = 0 := by
    unfold entry exits1; split_ifs <;> first | assumption | rfl
  rw [hent] at hstart_cfg hex
  obtain ⟨final, hex_f, hcfg_f⟩ := BinaryTapeCongruence.executes prog hex hstart_cfg
  have hhalt_std : haltWordOutput prog ((compileSProg P).len,
      rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))) = some (f x) := by
    have hrow := Nat.add_zero (compileSProg P).len ▸ hinstH.2.2 0 Nat.zero_lt_one
    have hlk : BinaryMachine.lookup prog (compileSProg P).len
        (rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))).2.1 = some ((compileSProg P).len, 0) := by
      simp only [BinaryMachine.lookup, hrow, haltTransducerBlock, List.getElem?_cons_zero, Option.bind_some, constRow_get]
    have hst0 : stoList s' = s' 0 :: (stoList s').tail := by
      have h0 : GetElem?.getElem? (stoList s') 0 = some (s' 0) := by
        rw [List.getElem?_eq_getElem (by simp only [stoList_length]; omega)]
        simp only [stoList, List.getElem_map, List.getElem_finRange]; rfl
      cases hst : stoList s' with
      | nil => simp only [hst, List.getElem?_nil] at h0; cases h0
      | cons w ws => simp only [hst, List.getElem?_cons_zero, Option.some.injEq] at h0; rw [h0, List.tail_cons]
    have htw : tapeWord (rView (blanks nl') (warena (stoList s') ++ blanks (nr' + 1))) = f x := by
      rw [hst0, warena, wslot, List.append_assoc, List.append_assoc, List.singleton_append]
      unfold tapeWord rView; cases hs0 : s' 0 with
      | nil => simp only [List.map_nil, List.nil_append, List.head?_cons, Option.getD_some, readTapePrefix, ← hout, hs0]
      | cons b bs =>
          simp only [List.map_cons, List.cons_append, List.head?_cons, Option.getD_some, List.tail_cons]
          rw [← hout, hs0]; exact readTapePrefix_map_some_cons_none (b :: bs) (warena (stoList s').tail ++ blanks (nr' + 1))
    simp only [haltWordOutput, isHaltConfig, hlk, beq_self_eq_true, ↓reduceIte, htw]
  apply (evalTransducer_spec prog x (C * (x.length + 1) ^ D) (f x)).mpr
  refine ⟨T, ?_, final, hex_f, (haltWordOutput_of_toConfig_eq prog hcfg_f.symm).trans hhalt_std⟩
  have hnx : 1 ≤ x.length + 1 := Nat.succ_pos _; have hpowM : 1 ≤ (x.length + 1) ^ dM := nat_pow_pos hnx dM
  have hm_bound : m + (k + 1) + 1 ≤ (cM + k + 2) * (x.length + 1) ^ dM := by
    have : k + 2 ≤ (k + 2) * (x.length + 1) ^ dM := Nat.le_mul_of_pos_right _ hpowM
    rw [Nat.add_assoc cM, Nat.add_mul]; omega
  have hprod : 16 * t * (m + (k + 1) + 1) ≤ (16 * cT * (cM + k + 2)) * (x.length + 1) ^ D := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht) hm_bound
    have heq : (16 * (cT * (x.length + 1) ^ dT)) * ((cM + k + 2) * (x.length + 1) ^ dM) =
        (16 * cT * (cM + k + 2)) * (x.length + 1) ^ D := by dsimp only [D]; rw [Nat.pow_add]; ac_rfl
    omega
  have h1D : 1 ≤ (x.length + 1) ^ D := nat_pow_pos hnx D
  dsimp only [C]; rw [Nat.add_mul, Nat.one_mul]; omega

end StackMachine

/-! ## Section 4: Word-Register Machine `RProg` → `SProg` & Binary Arithmetic Library

We layer a compact `n`-register word machine `RProg n` over `SProg (n + 4)` (using four
dedicated scratch stacks cleared between logical steps). Every `RProg` primitive (`clear`,
`revMove`, `copyTo`, `appendTo`, `pushFrame`, `popFrame`, `whilePop`) executes as a single
logical step with linear `SProg` step and space overhead, giving `bmPolyTimeFn_of_rprog`. -/

section RegisterWordMachine

/-- Existential step/space-bounded execution wrapper for `SProg k`. -/
def SRun {k : Nat} (P : SProg k) (s s' : SState k) (T M : Nat) : Prop :=
  ∃ t m, t ≤ T ∧ m ≤ M ∧ SRuns P s t m s'

/-- Monotonicity of `SRun` step and maximum-length bounds. -/
theorem SRun.mono {k : Nat} {P : SProg k} {s s' : SState k} {T M T' M' : Nat}
    (h : SRun P s s' T M) (hT : T ≤ T') (hM : M ≤ M') : SRun P s s' T' M' :=
  let ⟨t, m, ht, hm, hr⟩ := h; ⟨t, m, le_trans ht hT, le_trans hm hM, hr⟩

/-- Sequential composition of `SRun` executions. -/
theorem SRun.seq {k : Nat} {P1 P2 : SProg k} {s s1 s2 : SState k} {T1 M1 T2 M2 : Nat}
    (h1 : SRun P1 s s1 T1 M1) (h2 : SRun P2 s1 s2 T2 M2) :
    SRun (.seq P1 P2) s s2 (T1 + T2) (max M1 M2) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := h1; let ⟨t2, m2, ht2, hm2, hr2⟩ := h2
  ⟨t1 + t2, max m1 m2, Nat.add_le_add ht1 ht2, max_le_max hm1 hm2, SRuns.seq hr1 hr2⟩

/-- Self-delimiting 2-bit word framing: each bit `b` is prefixed by `true`, terminated by `false`. -/
def encWord (w : Word) : Word := (w.flatMap fun b => [true, b]) ++ [false]

@[simp] private theorem encWord_nil : encWord [] = [false] := rfl
@[simp] private theorem encWord_cons (b : Bool) (w : Word) : encWord (b :: w) = true :: b :: encWord w := rfl
/-- Length of an encoded word inside a multi-stack tape layout. -/
theorem encWord_len (w : Word) : (encWord w).length = 2 * w.length + 1 := by
  induction w with | nil => rfl | cons b bs ih => simp only [encWord_cons, List.length_cons, ih]; omega

/-- Encode a list of words as a single concatenated framed stack word. -/
def encStack : List Word → Word
  | [] => []
  | w :: ws => encWord w ++ encStack ws

/-- Length of an encoded frame stack inside a multi-stack tape layout. -/
theorem encStack_len (ws : List Word) :
    (encStack ws).length = 2 * (ws.map List.length).sum + ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp only [encStack, List.length_append, encWord_len, List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- High-level `n`-register word machine compiling directly to `SProg (n + 4)`. -/
inductive RProg (n : Nat) where
  | nop
  | seq (p1 p2 : RProg n)
  | clear (r : Fin n)
  | pushBit (r : Fin n) (b : Bool)
  | popBit (r : Fin n) (pN p0 p1 : RProg n)
  | revMove (src dst : Fin n)
  | copyTo (src dst : Fin n)
  | appendTo (src dst : Fin n)
  | pushFrame (val st : Fin n)
  | popFrame (st out : Fin n) (pEmpty pOk : RProg n)
  | whilePop (r : Fin n) (p0 p1 : RProg n)

/-- Register state of an `RProg n` machine. -/
abbrev RState (n : Nat) := Fin n → Word

/-- Sum of all register word lengths in an `RState n`. -/
abbrev rtotalLen {n : Nat} (s : RState n) : Nat := totalLen s

/-- Step- and space-counted operational semantics of `RProg n`. -/
inductive RRuns {n : Nat} : RProg n → RState n → Nat → Nat → RState n → Prop where
  | nop (s : RState n) : RRuns .nop s 0 (rtotalLen s) s
  | seq {p1 p2 : RProg n} {s s1 s2 : RState n} {t1 t2 m1 m2 : Nat} :
      RRuns p1 s t1 m1 s1 → RRuns p2 s1 t2 m2 s2 → RRuns (.seq p1 p2) s (t1 + t2) (max m1 m2) s2
  | clear (r : Fin n) (s : RState n) : RRuns (.clear r) s 1 (rtotalLen s) (supd s r [])
  | pushBit (r : Fin n) (b : Bool) (s : RState n) :
      RRuns (.pushBit r b) s 1 (rtotalLen s + 1) (supd s r (b :: s r))
  | popBitNil {r : Fin n} {pN p0 p1 : RProg n} {s s' : RState n} {t m : Nat} :
      s r = [] → RRuns pN s t m s' → RRuns (.popBit r pN p0 p1) s (t + 1) (max (rtotalLen s) m) s'
  | popBitCons {r : Fin n} {pN p0 p1 : RProg n} {b : Bool} {bs : Word} {s s' : RState n} {t m : Nat} :
      s r = b :: bs → RRuns (if b then p1 else p0) (supd s r bs) t m s' →
      RRuns (.popBit r pN p0 p1) s (t + 1) (max (rtotalLen s) m) s'
  | revMove {src dst : Fin n} (hne : src ≠ dst) (s : RState n) :
      RRuns (.revMove src dst) s 1 (rtotalLen s) (supd (supd s dst ((s src).reverse ++ s dst)) src [])
  | copyTo {src dst : Fin n} (hne : src ≠ dst) (s : RState n) :
      RRuns (.copyTo src dst) s 1 (rtotalLen s + (s src).length) (supd s dst (s src))
  | appendTo {src dst : Fin n} (hne : src ≠ dst) (s : RState n) :
      RRuns (.appendTo src dst) s 1 (rtotalLen s + (s src).length) (supd s dst (s src ++ s dst))
  | pushFrame {val st : Fin n} (hne : val ≠ st) (s : RState n) :
      RRuns (.pushFrame val st) s 1 (rtotalLen s + 2 * (s val).length + 1)
        (supd s st (encWord (s val) ++ s st))
  | popFrameEmpty {st out : Fin n} (hne : st ≠ out) {pE pO : RProg n} {s s' : RState n} {t m : Nat} :
      s st = [] → RRuns pE s t m s' → RRuns (.popFrame st out pE pO) s (t + 1) (max (rtotalLen s) m) s'
  | popFrameOk {st out : Fin n} (hne : st ≠ out) {pE pO : RProg n} {w rest : Word} {s s' : RState n} {t m : Nat} :
      s st = encWord w ++ rest → RRuns pO (supd (supd s st rest) out w) t m s' →
      RRuns (.popFrame st out pE pO) s (t + 1) (max (rtotalLen s) m) s'
  | whileNil {r : Fin n} {p0 p1 : RProg n} {s : RState n} :
      s r = [] → RRuns (.whilePop r p0 p1) s 1 (rtotalLen s) s
  | whileCons {r : Fin n} {p0 p1 : RProg n} {b : Bool} {bs : Word} {s s1 s2 : RState n} {t1 t2 m1 m2 : Nat} :
      s r = b :: bs → RRuns (if b then p1 else p0) (supd s r bs) t1 m1 s1 →
      RRuns (.whilePop r p0 p1) s1 t2 m2 s2 →
      RRuns (.whilePop r p0 p1) s (t1 + t2 + 1) (max (rtotalLen s) (max m1 m2)) s2

private def regFin {n : Nat} (r : Fin n) : Fin (n + 4) := ⟨r.val, by omega⟩
private def scratchFin (n : Nat) (i : Fin 4) : Fin (n + 4) := ⟨n + i.val, by omega⟩
private def clearS {k : Nat} (r : Fin k) : SProg k := .whilePop r .nop .nop
private def revMoveS {k : Nat} (src dst : Fin k) : SProg k := .whilePop src (.push dst false) (.push dst true)
private def revCopyS {k : Nat} (src dst tmp : Fin k) : SProg k :=
  .seq (.whilePop src (.seq (.push dst false) (.push tmp false)) (.seq (.push dst true) (.push tmp true)))
    (revMoveS tmp src)

/-- Compile any `RProg n` into `SProg (n + 4)` using slots `n..n+3` as temporary scratch stacks. -/
def compileRProg {n : Nat} : RProg n → SProg (n + 4)
  | .nop => .nop
  | .seq p1 p2 => .seq (compileRProg p1) (compileRProg p2)
  | .clear r => clearS (regFin r)
  | .pushBit r b => .push (regFin r) b
  | .popBit r pN p0 p1 => .pop (regFin r) (compileRProg pN) (compileRProg p0) (compileRProg p1)
  | .revMove src dst => revMoveS (regFin src) (regFin dst)
  | .copyTo src dst =>
      .seq (clearS (regFin dst)) (.seq (revCopyS (regFin src) (scratchFin n 0) (scratchFin n 1))
        (revMoveS (scratchFin n 0) (regFin dst)))
  | .appendTo src dst =>
      .seq (revCopyS (regFin src) (scratchFin n 0) (scratchFin n 1)) (revMoveS (scratchFin n 0) (regFin dst))
  | .pushFrame val st =>
      .seq (.push (regFin st) false) <| .seq (revCopyS (regFin val) (scratchFin n 0) (scratchFin n 1)) <|
        .whilePop (scratchFin n 0) (.seq (.push (regFin st) false) (.push (regFin st) true))
          (.seq (.push (regFin st) true) (.push (regFin st) true))
  | .popFrame st out pE pO =>
      let t0 := scratchFin n 0; let flg := scratchFin n 1
      .pop (regFin st) (compileRProg pE) (.seq (clearS (regFin out)) (compileRProg pO))
        (.seq (clearS (regFin out)) <| .seq (.push flg true) <|
          .seq (.whilePop flg .nop (.pop (regFin st) .nop
            (.seq (.push t0 false) (.pop (regFin st) .nop .nop (.push flg true)))
            (.seq (.push t0 true) (.pop (regFin st) .nop .nop (.push flg true))))) <|
          .seq (revMoveS t0 (regFin out)) (compileRProg pO))
  | .whilePop r p0 p1 => .whilePop (regFin r) (compileRProg p0) (compileRProg p1)

private def liftRState {n : Nat} (s : RState n) : SState (n + 4) :=
  fun i => if h : i.val < n then s ⟨i.val, h⟩ else []
private theorem liftRState_reg {n : Nat} (s : RState n) (r : Fin n) : liftRState s (regFin r) = s r := by
  simp [liftRState, regFin, r.isLt]
private theorem liftRState_scratch {n : Nat} (s : RState n) (i : Fin 4) : liftRState s (scratchFin n i) = [] := by
  simp [liftRState, scratchFin, show ¬(n + i.val < n) by omega]

private theorem supd_liftRState {n : Nat} (s : RState n) (r : Fin n) (w : Word) :
    supd (liftRState s) (regFin r) w = liftRState (supd s r w) := by
  funext i; unfold supd liftRState regFin
  by_cases h : i.val < n
  · simp only [h, ↓reduceDIte]
    by_cases he : i.val = r.val
    · have h1 : i = ⟨r.val, by omega⟩ := Fin.ext he
      simp only [h1, ↓reduceIte]
    · have h1 : i ≠ ⟨r.val, by omega⟩ := fun h' => he (congrArg Fin.val h')
      have h2 : (⟨i.val, h⟩ : Fin n) ≠ r := fun h' => he (congrArg Fin.val h')
      simp only [h1, h2, ↓reduceIte]
  · have h1 : i ≠ ⟨r.val, by omega⟩ := fun h' => h (by rw [h']; exact r.isLt)
    simp only [h, h1, ↓reduceDIte, ↓reduceIte]

/-- Total word length update law when overwriting register `r` via `supd`. -/
theorem totalLen_supd {k : Nat} (s : SState k) (j : Fin k) (w : Word) :
    totalLen (supd s j w) + (s j).length = totalLen s + w.length := by
  obtain ⟨hsplit, _, _, hupd⟩ := stoList_split s j
  unfold totalLen; rw [hupd w]; conv_rhs => rw [hsplit]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

private theorem len_le_totalLen {k : Nat} (s : SState k) (j : Fin k) : (s j).length ≤ totalLen s := by
  obtain ⟨hsp, _, _, _⟩ := stoList_split s j; unfold totalLen; rw [hsp]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]; omega

private theorem supd_self {k : Nat} (s : SState k) (j : Fin k) (v : Word) : supd s j v j = v := by
  simp only [supd, ↓reduceIte]
private theorem supd_ne {k : Nat} (s : SState k) {i j : Fin k} (h : i ≠ j) (v : Word) : supd s j v i = s i := by
  simp only [supd, h, ↓reduceIte]
private theorem supd_idem {k : Nat} (s : SState k) (j : Fin k) (u v : Word) : supd (supd s j u) j v = supd s j v := by
  funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte]
private theorem supd_same {k : Nat} (s : SState k) (j : Fin k) : supd s j (s j) = s := by
  funext i; by_cases hi : i = j <;> simp only [supd, hi, ↓reduceIte]
private theorem supd_eq_self {k : Nat} (s : SState k) {j : Fin k} {v : Word} (h : s j = v) : supd s j v = s := by
  subst h; exact supd_same s j
private theorem supd_comm {k : Nat} (s : SState k) {i j : Fin k} (h : i ≠ j) (u v : Word) :
    supd (supd s i u) j v = supd (supd s j v) i u := by
  funext x; unfold supd; split_ifs with h1 h2
  · exact False.elim (h (h2.symm.trans h1))
  all_goals rfl

private theorem totalLen_supd_clear {k : Nat} (s : SState k) (j : Fin k) :
    totalLen (supd s j []) + (s j).length = totalLen s := by
  simpa only [List.length_nil, Nat.add_zero] using totalLen_supd s j []
private theorem totalLen_supd_empty {k : Nat} (s : SState k) (j : Fin k) (w : Word) (h : s j = []) :
    totalLen (supd s j w) = totalLen s + w.length := by
  have ht := totalLen_supd s j w; rw [h, List.length_nil, Nat.add_zero] at ht; exact ht
private theorem totalLen_supd_push {k : Nat} (s : SState k) (j : Fin k) (b : Bool) :
    totalLen (supd s j (b :: s j)) = totalLen s + 1 := by
  have ht := totalLen_supd s j (b :: s j); rw [List.length_cons] at ht; omega
private theorem totalLen_supd_cons {k : Nat} (s : SState k) (j : Fin k) (b : Bool) (bs : Word) (h : s j = b :: bs) :
    totalLen (supd s j bs) + 1 = totalLen s := by
  have ht := totalLen_supd s j bs; rw [h, List.length_cons] at ht; omega
private theorem totalLen_supd_le {k : Nat} (s : SState k) (j : Fin k) (w : Word) (h : w.length ≤ (s j).length) :
    totalLen (supd s j w) ≤ totalLen s := by have := totalLen_supd s j w; omega

private theorem totalLen_liftRState {n : Nat} (s : RState n) : totalLen (liftRState s) = rtotalLen s := by
  unfold rtotalLen totalLen stoList
  have hfin : List.finRange (n + 4) =
      (List.finRange n).map regFin ++ [scratchFin n 0, scratchFin n 1, scratchFin n 2, scratchFin n 3] := by
    apply List.ext_getElem
    · simp only [List.length_finRange, List.length_append, List.length_map, List.length_cons, List.length_nil]
    intro i hi1 hi2
    have hi : i < n + 4 := by simpa only [List.length_finRange] using hi1
    simp only [List.getElem_finRange, Fin.cast_mk]
    by_cases h : i < n
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_finRange]; exact h)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, regFin]
    · have hd : i = n ∨ i = n + 1 ∨ i = n + 2 ∨ i = n + 3 := by omega
      rcases hd with rfl | rfl | rfl | rfl <;>
        exact Fin.ext (by simp only [List.getElem_append_right, List.length_map, List.length_finRange,
          Nat.le_add_right, Nat.le_refl, Nat.sub_self, Nat.add_sub_cancel_left, List.getElem_cons_zero,
          List.getElem_cons_succ, scratchFin]; omega)
  rw [hfin, List.map_append, List.map_map, List.map_append, List.sum_append]
  have h1 : (List.finRange n).map (liftRState s ∘ regFin) = (List.finRange n).map s :=
    List.map_congr_left fun r _ => liftRState_reg s r
  rw [h1]; simp only [List.map_cons, List.map_nil, liftRState_scratch, List.length_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
private theorem clearS_run {k : Nat} (r : Fin k) :
    ∀ (w : Word) (s : SState k), s r = w → SRun (clearS r) s (supd s r []) (w.length + 1) (totalLen s)
  | [], s, h => by rw [supd_eq_self _ h]; exact ⟨1, totalLen s, le_rfl, le_rfl, SRuns.whileNil h⟩
  | b :: bs, s, h => by
      have ih := clearS_run r bs (supd s r bs) (supd_self s r bs)
      rw [supd_idem] at ih
      have hlen : totalLen (supd s r bs) ≤ totalLen s := totalLen_supd_le s r bs (h ▸ Nat.le_succ _)
      obtain ⟨t, m, ht, hm, hr⟩ := ih
      exact ⟨0 + t + 1, max (totalLen s) (max (totalLen (supd s r bs)) m),
        by simp only [List.length_cons]; omega, by omega, SRuns.whileCons h (by cases b <;> exact SRuns.nop _) hr⟩
private theorem revMoveS_run {k : Nat} {src dst : Fin k} (hne : src ≠ dst) :
    ∀ (w : Word) (s : SState k), s src = w →
      SRun (revMoveS src dst) s (supd (supd s dst (w.reverse ++ s dst)) src []) (2 * w.length + 1) (totalLen s + 1)
  | [], s, h => by
      rw [List.reverse_nil, List.nil_append, supd_same, supd_eq_self _ h]
      exact ⟨1, totalLen s, by omega, by omega, SRuns.whileNil h⟩
  | b :: bs, s, h => by
      let s1 := supd s src bs; let s2 := supd s1 dst (b :: s1 dst)
      have ih := revMoveS_run hne bs s2 (by dsimp only [s2, s1]; rw [supd_ne _ hne, supd_self])
      have hfin : supd (supd s2 dst (bs.reverse ++ s2 dst)) src [] =
          supd (supd s dst ((b :: bs).reverse ++ s dst)) src [] := by
        dsimp only [s2, s1]
        rw [supd_self, supd_ne _ hne.symm, supd_idem, List.reverse_cons, List.append_assoc,
          List.singleton_append, supd_comm _ hne, supd_idem, supd_comm _ hne.symm]
      rw [hfin] at ih
      have hl1 : totalLen s1 + 1 = totalLen s := totalLen_supd_cons s src b bs h
      have hl2 : totalLen s2 = totalLen s := by rw [show s2 = supd s1 dst (b :: s1 dst) from rfl, totalLen_supd_push, ← hl1]
      obtain ⟨t, m, ht, hm, hr⟩ := ih
      exact ⟨1 + t + 1, max (totalLen s) (max (totalLen s1 + 1) m),
        by simp only [List.length_cons]; omega, by omega,
        SRuns.whileCons h (by cases b <;> exact SRuns.push dst _ s1) hr⟩
private theorem revCopyS_loop_run {k : Nat} {src dst tmp : Fin k}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) :
    ∀ (w : Word) (s : SState k), s src = w →
      SRun (.whilePop src (.seq (.push dst false) (.push tmp false)) (.seq (.push dst true) (.push tmp true))) s
        (supd (supd (supd s dst (w.reverse ++ s dst)) tmp (w.reverse ++ s tmp)) src [])
        (3 * w.length + 1) (totalLen s + w.length + 2)
  | [], s, h => by
      simp only [List.reverse_nil, List.nil_append, supd_same]
      rw [show supd s src [] = s from h ▸ supd_same s src]
      exact ⟨1, totalLen s, by omega, by omega, SRuns.whileNil h⟩
  | b :: bs, s, h => by
      let s1 := supd s src bs; let s2 := supd s1 dst (b :: s1 dst); let s3 := supd s2 tmp (b :: s2 tmp)
      have hl1 : totalLen s1 + 1 = totalLen s := totalLen_supd_cons s src b bs h
      have hl2 : totalLen s2 = totalLen s1 + 1 := totalLen_supd_push s1 dst b
      have hl3 : totalLen s3 = totalLen s + 1 := by
        rw [show s3 = supd s2 tmp (b :: s2 tmp) from rfl, totalLen_supd_push, hl2, hl1]
      have hbody : SRun (.seq (.push dst b) (.push tmp b)) s1 s3 2 (totalLen s1 + 2) :=
        (SRun.seq (M1 := totalLen s1 + 1) (M2 := totalLen s1 + 2)
          ⟨1, totalLen s1 + 1, le_rfl, le_rfl, SRuns.push dst b s1⟩
          ⟨1, totalLen s2 + 1, le_rfl, by omega, SRuns.push tmp b s2⟩).mono (by omega) (by omega)
      have ih := revCopyS_loop_run hsd hst hdt bs s3
        (by dsimp only [s3, s2, s1]; rw [supd_ne _ hst, supd_ne _ hsd, supd_self])
      have hfin : supd (supd (supd s3 dst (bs.reverse ++ s3 dst)) tmp (bs.reverse ++ s3 tmp)) src [] =
          supd (supd (supd s dst ((b :: bs).reverse ++ s dst)) tmp ((b :: bs).reverse ++ s tmp)) src [] := by
        funext i; simp only [s3, s2, s1, supd, hsd.symm, hst.symm, hdt, hdt.symm, ↓reduceIte,
          List.reverse_cons, List.append_assoc, List.singleton_append]; split_ifs <;> rfl
      rw [hfin] at ih; obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hbody; obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      exact ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2),
        by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        SRuns.whileCons h (by cases b <;> exact hr1) hr2⟩

private theorem revCopyS_run {k : Nat} {src dst tmp : Fin k}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp) (s : SState k) (htmp : s tmp = []) :
    SRun (revCopyS src dst tmp) s (supd s dst ((s src).reverse ++ s dst))
      (5 * (s src).length + 2) (totalLen s + (s src).length + 2) := by
  have h1 := revCopyS_loop_run hsd hst hdt (s src) s rfl
  let s1 := supd (supd (supd s dst ((s src).reverse ++ s dst)) tmp ((s src).reverse ++ s tmp)) src []
  have h2 := revMoveS_run hst.symm (s src).reverse s1
    (by dsimp only [s1]; rw [supd_ne _ hst.symm, supd_self, htmp, List.append_nil])
  have hfin : supd (supd s1 src ((s src).reverse.reverse ++ s1 src)) tmp [] = supd s dst ((s src).reverse ++ s dst) := by
    have hs1_src : s1 src = [] := by dsimp only [s1]; rw [supd_self]
    rw [hs1_src, List.reverse_reverse, List.append_nil]
    dsimp only [s1]; rw [supd_idem, supd_comm _ hst, supd_idem,
      supd_eq_self _ (by rw [supd_ne _ hst, supd_ne _ hsd]), supd_eq_self _ (by rw [supd_ne _ hdt.symm]; exact htmp)]
  rw [hfin] at h2
  have hl1 : totalLen s1 = totalLen s + (s src).length := by
    have ha := totalLen_supd s dst ((s src).reverse ++ s dst)
    have hb := totalLen_supd (supd s dst ((s src).reverse ++ s dst)) tmp ((s src).reverse ++ s tmp)
    have hc := totalLen_supd_clear (supd (supd s dst ((s src).reverse ++ s dst)) tmp ((s src).reverse ++ s tmp)) src
    rw [supd_ne _ hdt.symm, htmp] at hb; rw [supd_ne _ hst, supd_ne _ hsd, htmp] at hc
    simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero] at ha hb hc
    dsimp only [s1]; rw [htmp]; omega
  exact (SRun.seq h1 h2).mono (by simp only [List.length_reverse]; omega) (by rw [hl1]; omega)

private theorem pushFrame_loop_run {k : Nat} {st t0 : Fin k} (hne : st ≠ t0) :
    ∀ (w : Word) (s : SState k), s t0 = w →
      SRun (.whilePop t0 (.seq (.push st false) (.push st true)) (.seq (.push st true) (.push st true))) s
        (supd (supd s st ((w.reverse.flatMap fun b => [true, b]) ++ s st)) t0 [])
        (3 * w.length + 1) (totalLen s + w.length + 2)
  | [], s, h => by
      rw [List.reverse_nil, List.flatMap_nil, List.nil_append, supd_same, show supd s t0 [] = s from h ▸ supd_same s t0]
      exact ⟨1, totalLen s, by omega, by omega, SRuns.whileNil h⟩
  | b :: bs, s, h => by
      let s1 := supd s t0 bs; let s2 := supd s1 st (b :: s1 st); let s3 := supd s2 st (true :: s2 st)
      have hl1 : totalLen s1 + 1 = totalLen s := totalLen_supd_cons s t0 b bs h
      have hl2 : totalLen s2 = totalLen s1 + 1 := totalLen_supd_push s1 st b
      have hl3 : totalLen s3 = totalLen s + 1 := by
        rw [show s3 = supd s2 st (true :: s2 st) from rfl, totalLen_supd_push, hl2, hl1]
      have hbody : SRun (.seq (.push st b) (.push st true)) s1 s3 2 (totalLen s1 + 2) :=
        (SRun.seq (M1 := totalLen s1 + 1) (M2 := totalLen s1 + 2)
          ⟨1, totalLen s1 + 1, le_rfl, le_rfl, SRuns.push st b s1⟩
          ⟨1, totalLen s2 + 1, le_rfl, by omega, SRuns.push st true s2⟩).mono (by omega) (by omega)
      have ih := pushFrame_loop_run hne bs s3
        (by dsimp only [s3, s2, s1]; rw [supd_ne _ hne.symm, supd_ne _ hne.symm, supd_self])
      have hfin : supd (supd s3 st ((bs.reverse.flatMap fun x => [true, x]) ++ s3 st)) t0 [] =
          supd (supd s st (((b :: bs).reverse.flatMap fun x => [true, x]) ++ s st)) t0 [] := by
        funext i; simp only [s3, s2, s1, supd, hne, ↓reduceIte, List.reverse_cons, List.flatMap_append,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
        split_ifs <;> rfl
      rw [hfin] at ih
      obtain ⟨t1, m1, ht1, hm1, hr1⟩ := hbody; obtain ⟨t2, m2, ht2, hm2, hr2⟩ := ih
      exact ⟨t1 + t2 + 1, max (totalLen s) (max m1 m2),
        by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega,
        SRuns.whileCons h (by cases b <;> exact hr1) hr2⟩

private theorem popFrame_loop_run {k : Nat} {st t0 flg : Fin k}
    (hst : st ≠ t0) (hsf : st ≠ flg) (htf : t0 ≠ flg) :
    ∀ (b : Bool) (w rest : Word) (s : SState k), s st = b :: encWord w ++ rest → s flg = [true] →
      SRun (.whilePop flg .nop (.pop st .nop
        (.seq (.push t0 false) (.pop st .nop .nop (.push flg true)))
        (.seq (.push t0 true) (.pop st .nop .nop (.push flg true))))) s
        (supd (supd (supd s flg []) st rest) t0 ((b :: w).reverse ++ s t0))
        (5 * w.length + 5) (totalLen s + 2) := by
  intro b w; induction w generalizing b with
  | nil =>
      intro rest s hst_eq hflg
      let s0 := supd s flg []; let s1 := supd s0 st (false :: rest)
      let s2 := supd s1 t0 (b :: s1 t0); let s3 := supd s2 st rest
      have hfin : supd (supd (supd s flg []) st rest) t0 ([b] ++ s t0) = s3 := by
        have hs0_t0 : s0 t0 = s t0 := by dsimp only [s0]; rw [supd_ne _ htf]
        dsimp only [s3, s2, s1]
        rw [supd_ne _ hst.symm, hs0_t0, supd_comm _ hst.symm, supd_idem, List.singleton_append]
      have hs0_st : s0 st = b :: false :: rest := by dsimp only [s0]; rw [supd_ne _ hsf]; exact hst_eq
      have hs2_st : s2 st = false :: rest := by dsimp only [s2, s1]; rw [supd_ne _ hst, supd_self]
      have hl0 : totalLen s0 + 1 = totalLen s := totalLen_supd_cons s flg true [] hflg
      have hl1 : totalLen s1 + 1 = totalLen s0 := totalLen_supd_cons s0 st b (false :: rest) hs0_st
      have hl2 : totalLen s2 = totalLen s0 := by rw [show s2 = supd s1 t0 (b :: s1 t0) from rfl, totalLen_supd_push, ← hl1]
      have hl3 : totalLen s3 + 1 = totalLen s2 := totalLen_supd_cons s2 st false rest hs2_st
      have hpop1 : SRuns (.pop st .nop (.seq (.push t0 false) (.pop st .nop .nop (.push flg true)))
          (.seq (.push t0 true) (.pop st .nop .nop (.push flg true))))
          s0 3 (max (totalLen s0) (max (totalLen s1 + 1) (max (totalLen s2) (totalLen s3)))) s3 :=
        SRuns.popCons (b := b) hs0_st (by
          cases b <;> exact SRuns.seq (SRuns.push t0 _ s1) (SRuns.popCons (b := false) hs2_st (SRuns.nop s3)))
      rw [List.reverse_singleton, hfin]
      exact ⟨3 + 1 + 1, max (totalLen s) (max (max (totalLen s0) (max (totalLen s1 + 1) (max (totalLen s2) (totalLen s3)))) (totalLen s3)),
        by omega, by omega, SRuns.whileCons hflg hpop1 (SRuns.whileNil (by
          dsimp only [s3, s2, s1, s0]; rw [supd_ne _ hsf.symm, supd_ne _ htf.symm, supd_ne _ hsf.symm, supd_self]))⟩
  | cons b' bs ih =>
      intro rest s hst_eq hflg
      let s0 := supd s flg []; let s1 := supd s0 st (true :: b' :: encWord bs ++ rest)
      let s2 := supd s1 t0 (b :: s1 t0); let s3 := supd s2 st (b' :: encWord bs ++ rest); let s4 := supd s3 flg [true]
      have hs0_st : s0 st = b :: true :: b' :: encWord bs ++ rest := by dsimp only [s0]; rw [supd_ne _ hsf]; exact hst_eq
      have hs2_st : s2 st = true :: b' :: encWord bs ++ rest := by dsimp only [s2, s1]; rw [supd_ne _ hst, supd_self]
      have hs3_f : s3 flg = [] := by
        dsimp only [s3, s2, s1, s0]; rw [supd_ne _ hsf.symm, supd_ne _ htf.symm, supd_ne _ hsf.symm, supd_self]
      have hl0 : totalLen s0 + 1 = totalLen s := totalLen_supd_cons s flg true [] hflg
      have hl1 : totalLen s1 + 1 = totalLen s0 := totalLen_supd_cons s0 st b _ hs0_st
      have hl2 : totalLen s2 = totalLen s0 := by rw [show s2 = supd s1 t0 (b :: s1 t0) from rfl, totalLen_supd_push, ← hl1]
      have hl3 : totalLen s3 + 1 = totalLen s2 := totalLen_supd_cons s2 st true _ hs2_st
      have hl4 : totalLen s4 = totalLen s2 := by
        rw [show s4 = supd s3 flg [true] from rfl, totalLen_supd_empty _ _ _ hs3_f, List.length_singleton, ← hl3]
      have hpop2 : SRuns (.pop st .nop .nop (.push flg true)) s2 2 (max (totalLen s2) (totalLen s3 + 1)) s4 :=
        SRuns.popCons (b := true) hs2_st (by
          rw [show s4 = supd s3 flg (true :: s3 flg) from by rw [hs3_f]]; exact SRuns.push flg true s3)
      have hpop1 : SRuns (.pop st .nop (.seq (.push t0 false) (.pop st .nop .nop (.push flg true)))
          (.seq (.push t0 true) (.pop st .nop .nop (.push flg true))))
          s0 4 (max (totalLen s0) (max (totalLen s1 + 1) (max (totalLen s2) (totalLen s3 + 1)))) s4 :=
        SRuns.popCons (b := b) hs0_st (by cases b <;> exact SRuns.seq (SRuns.push t0 _ s1) hpop2)
      have hrec := ih b' rest s4 (by dsimp only [s4, s3]; rw [supd_ne _ hsf, supd_self]) (supd_self s3 flg [true])
      have hfin : supd (supd (supd s4 flg []) st rest) t0 ((b' :: bs).reverse ++ s4 t0) =
          supd (supd (supd s flg []) st rest) t0 ((b :: b' :: bs).reverse ++ s t0) := by
        funext i; simp only [s4, s3, s2, s1, s0, supd, htf, hst.symm, ↓reduceIte,
          List.reverse_cons, List.append_assoc, List.singleton_append]; split_ifs <;> rfl
      rw [hfin] at hrec; obtain ⟨tr, mr, htr, hmr, hrr⟩ := hrec
      exact ⟨4 + tr + 1, max (totalLen s) (max (max (totalLen s0) (max (totalLen s1 + 1) (max (totalLen s2) (totalLen s3 + 1)))) mr),
        by simp only [List.length_cons]; omega, by omega, SRuns.whileCons hflg hpop1 hrr⟩

private theorem regFin_inj {n : Nat} {a b : Fin n} (h : a ≠ b) : regFin a ≠ regFin b :=
  fun he => h (Fin.ext (by simpa only [regFin] using congrArg Fin.val he))
private theorem regFin_ne_scratch {n : Nat} (r : Fin n) (i : Fin 4) : regFin r ≠ scratchFin n i := by
  intro he; have := congrArg Fin.val he; simp only [regFin, scratchFin] at this; omega
private theorem scratchFin_ne {n : Nat} {i j : Fin 4} (h : i ≠ j) : scratchFin n i ≠ scratchFin n j := by
  intro he; have := congrArg Fin.val he; simp only [scratchFin] at this; exact h (Fin.ext (by omega))
private theorem scratchFin01 {n : Nat} : scratchFin n 0 ≠ scratchFin n 1 :=
  scratchFin_ne (fun h => by cases congrArg Fin.val h)

private theorem compileR_seq_time {t1 t2 a b m1 m2 : Nat}
    (h1 : t1 ≤ 16 * a * (m1 + 1)) (h2 : t2 ≤ 16 * b * (m2 + 1)) :
    t1 + t2 ≤ 16 * (a + b) * (max m1 m2 + 1) := by
  have hm1 : 16 * a * (m1 + 1) ≤ 16 * a * (max m1 m2 + 1) := Nat.mul_le_mul_left _ (by have := le_max_left m1 m2; omega)
  have hm2 : 16 * b * (m2 + 1) ≤ 16 * b * (max m1 m2 + 1) := Nat.mul_le_mul_left _ (by have := le_max_right m1 m2; omega)
  rw [Nat.mul_add 16, Nat.add_mul]; omega

private theorem compileR_step_pop {tb c t m R : Nat}
    (htb : tb ≤ c + 16 * t * (m + 1)) (hc : c ≤ 16 * R + 15) (hm : m ≤ R) :
    tb + 1 ≤ 16 * (t + 1) * (R + 1) := by
  have : 16 * t * (m + 1) ≤ 16 * t * (R + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add 16, Nat.mul_one, Nat.add_mul]; omega

private theorem compileR_while_time {T1 T2 t1 t2 m1 m2 R : Nat}
    (h1 : T1 ≤ 16 * t1 * (m1 + 1)) (h2 : T2 ≤ 16 * t2 * (m2 + 1)) (hm1 : m1 ≤ R) (hm2 : m2 ≤ R) :
    T1 + T2 + 1 ≤ 16 * (t1 + t2 + 1) * (R + 1) := by
  have h1' : 16 * t1 * (m1 + 1) ≤ 16 * t1 * (R + 1) := Nat.mul_le_mul_left _ (by omega)
  have h2' : 16 * t2 * (m2 + 1) ≤ 16 * t2 * (R + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add 16, Nat.mul_add 16, Nat.mul_one, Nat.add_mul, Nat.add_mul]; omega

/-- **Main `RProg → SProg` Compilation Theorem:**
Every `RProg n` execution of `t` logical steps with peak length `m` compiles to `SProg (n + 4)`
running in at most `16 * t * (m + 1)` stack ops and peak length `≤ 4 * m + 6`. -/
theorem compileRProg_runs {n : Nat} {P : RProg n} {s s' : RState n} {t m : Nat}
    (hr : RRuns P s t m s') :
    SRun (compileRProg P) (liftRState s) (liftRState s') (16 * t * (m + 1)) (4 * m + 6) := by
  induction hr with
  | nop s => exact ⟨0, totalLen (liftRState s), Nat.zero_le _, by rw [totalLen_liftRState]; omega, SRuns.nop _⟩
  | @seq p1 p2 s s1 s2 t1 t2 m1 m2 h1 h2 ih1 ih2 =>
      obtain ⟨T1, M1, hT1, hM1, hr1⟩ := ih1; obtain ⟨T2, M2, hT2, hM2, hr2⟩ := ih2
      exact ⟨T1 + T2, max M1 M2, compileR_seq_time hT1 hT2, by omega, SRuns.seq hr1 hr2⟩
  | clear r s =>
      have : (s r).length ≤ rtotalLen s := len_le_totalLen s r; rw [← supd_liftRState]
      exact (clearS_run (regFin r) (s r) (liftRState s) (liftRState_reg s r)).mono (by omega)
        (by rw [totalLen_liftRState]; omega)
  | pushBit r b s =>
      rw [← supd_liftRState, ← liftRState_reg s r]
      exact ⟨1, totalLen (liftRState s) + 1, by omega, by rw [totalLen_liftRState]; omega, SRuns.push (regFin r) b _⟩
  | @popBitNil r pN p0 p1 s s' t m hsr hN ih =>
      obtain ⟨ts, ms, hts, hms, hrs⟩ := ih
      exact ⟨ts + 1, max (totalLen (liftRState s)) ms,
        compileR_step_pop (Nat.zero_add _ ▸ hts) (Nat.zero_le _) (le_max_right _ _),
        by rw [totalLen_liftRState]; omega, SRuns.popNil (by rw [liftRState_reg, hsr]) hrs⟩
  | @popBitCons r pN p0 p1 b bs s s' t m hsr hb ih =>
      obtain ⟨ts, ms, hts, hms, hrs⟩ := ih; rw [← supd_liftRState] at hrs
      exact ⟨ts + 1, max (totalLen (liftRState s)) ms,
        compileR_step_pop (Nat.zero_add _ ▸ hts) (Nat.zero_le _) (le_max_right _ _),
        by rw [totalLen_liftRState]; omega, SRuns.popCons (by rw [liftRState_reg, hsr]) (by cases b <;> exact hrs)⟩
  | @revMove src dst hne s =>
      have : (s src).length ≤ rtotalLen s := len_le_totalLen s src
      have hres := revMoveS_run (regFin_inj hne) (s src) (liftRState s) (liftRState_reg s src)
      rw [liftRState_reg, supd_liftRState, supd_liftRState] at hres
      exact hres.mono (by omega) (by rw [totalLen_liftRState]; omega)
  | @copyTo src dst hne s =>
      have hsl : (s src).length ≤ rtotalLen s := len_le_totalLen s src
      have hdl : (s dst).length ≤ rtotalLen s := len_le_totalLen s dst
      have h1 := clearS_run (regFin dst) (s dst) (liftRState s) (liftRState_reg s dst)
      let s1 := supd (liftRState s) (regFin dst) []
      have hs1_src : s1 (regFin src) = s src := by dsimp only [s1]; rw [supd_ne _ (regFin_inj hne), liftRState_reg]
      have hs1_t0 : s1 (scratchFin n 0) = [] := by
        dsimp only [s1]; rw [supd_ne _ (regFin_ne_scratch dst 0).symm, liftRState_scratch]
      have h2 := revCopyS_run (regFin_ne_scratch src 0) (regFin_ne_scratch src 1) scratchFin01 s1
        (by dsimp only [s1]; rw [supd_ne _ (regFin_ne_scratch dst 1).symm, liftRState_scratch])
      let s2 := supd s1 (scratchFin n 0) ((s1 (regFin src)).reverse ++ s1 (scratchFin n 0))
      have hs2_dst : s2 (regFin dst) = [] := by dsimp only [s2, s1]; rw [supd_ne _ (regFin_ne_scratch dst 0), supd_self]
      have h3 := revMoveS_run (regFin_ne_scratch dst 0).symm (s src).reverse s2
        (by dsimp only [s2]; rw [supd_self, hs1_src, hs1_t0, List.append_nil])
      have hfin : supd (supd s2 (regFin dst) ((s src).reverse.reverse ++ s2 (regFin dst))) (scratchFin n 0) [] =
          liftRState (supd s dst (s src)) := by
        rw [← supd_liftRState, List.reverse_reverse, hs2_dst, List.append_nil]; dsimp only [s2]
        rw [supd_comm _ (regFin_ne_scratch dst 0).symm, supd_idem, ← hs1_t0,
          ← supd_ne s1 (regFin_ne_scratch dst 0).symm (s src), supd_same, supd_idem]
      rw [hfin] at h3
      have hl1 : totalLen s1 ≤ rtotalLen s := by
        rw [← totalLen_liftRState]; dsimp only [s1]; exact totalLen_supd_le _ _ _ (Nat.zero_le _)
      have hl2 : totalLen s2 ≤ rtotalLen s + (s src).length := by
        have ht2 := totalLen_supd_empty s1 (scratchFin n 0) ((s1 (regFin src)).reverse ++ s1 (scratchFin n 0)) hs1_t0
        rw [hs1_src, hs1_t0, List.append_nil, List.length_reverse] at ht2
        dsimp only [s2]; rw [hs1_src, hs1_t0, List.append_nil]; omega
      exact (SRun.seq h1 (SRun.seq h2 h3)).mono (by rw [hs1_src, List.length_reverse]; omega)
        (by rw [totalLen_liftRState, hs1_src]; omega)
  | @appendTo src dst hne s =>
      have hsl : (s src).length ≤ rtotalLen s := len_le_totalLen s src
      have h1 := revCopyS_run (regFin_ne_scratch src 0) (regFin_ne_scratch src 1) scratchFin01
        (liftRState s) (liftRState_scratch s 1)
      let s1 := supd (liftRState s) (scratchFin n 0) ((liftRState s (regFin src)).reverse ++ liftRState s (scratchFin n 0))
      have h2 := revMoveS_run (regFin_ne_scratch dst 0).symm (s src).reverse s1
        (by dsimp only [s1]; rw [supd_self, liftRState_reg, liftRState_scratch, List.append_nil])
      have hfin : supd (supd s1 (regFin dst) ((s src).reverse.reverse ++ s1 (regFin dst))) (scratchFin n 0) [] =
          liftRState (supd s dst (s src ++ s dst)) := by
        rw [← supd_liftRState, List.reverse_reverse, supd_comm _ (regFin_ne_scratch dst 0)]
        dsimp only [s1]; rw [supd_ne _ (regFin_ne_scratch dst 0), liftRState_reg, supd_idem,
          supd_eq_self _ (liftRState_scratch s 0), liftRState_reg]
      rw [hfin] at h2
      have hl1 : totalLen s1 = rtotalLen s + (s src).length := by
        have ht := totalLen_supd_empty (liftRState s) (scratchFin n 0)
          ((liftRState s (regFin src)).reverse ++ liftRState s (scratchFin n 0)) (liftRState_scratch s 0)
        rw [totalLen_liftRState, liftRState_reg, liftRState_scratch, List.append_nil, List.length_reverse] at ht
        dsimp only [s1]; rw [liftRState_reg, liftRState_scratch, List.append_nil]; exact ht
      exact (SRun.seq h1 h2).mono (by rw [liftRState_reg, List.length_reverse]; omega)
        (by rw [totalLen_liftRState, liftRState_reg]; omega)
  | @pushFrame val st hne s =>
      have hvl : (s val).length ≤ rtotalLen s := len_le_totalLen s val
      let s1 := supd (liftRState s) (regFin st) (false :: liftRState s (regFin st))
      have h1 : SRun (.push (regFin st) false) (liftRState s) s1 1 (totalLen (liftRState s) + 1) :=
        ⟨1, totalLen (liftRState s) + 1, le_rfl, le_rfl, SRuns.push _ false _⟩
      have hs1_val : s1 (regFin val) = s val := by dsimp only [s1]; rw [supd_ne _ (regFin_inj hne), liftRState_reg]
      have hs1_t0 : s1 (scratchFin n 0) = [] := by
        dsimp only [s1]; rw [supd_ne _ (regFin_ne_scratch st 0).symm, liftRState_scratch]
      have h2 := revCopyS_run (regFin_ne_scratch val 0) (regFin_ne_scratch val 1) scratchFin01 s1
        (by dsimp only [s1]; rw [supd_ne _ (regFin_ne_scratch st 1).symm, liftRState_scratch])
      let s2 := supd s1 (scratchFin n 0) ((s1 (regFin val)).reverse ++ s1 (scratchFin n 0))
      have h3 := pushFrame_loop_run (regFin_ne_scratch st 0) (s val).reverse s2
        (by dsimp only [s2]; rw [supd_self, hs1_val, hs1_t0, List.append_nil])
      have hfin : supd (supd s2 (regFin st) (((s val).reverse.reverse.flatMap fun b => [true, b]) ++ s2 (regFin st)))
          (scratchFin n 0) [] = liftRState (supd s st (encWord (s val) ++ s st)) := by
        have hs2_st : s2 (regFin st) = false :: s st := by
          dsimp only [s2, s1]; rw [supd_ne _ (regFin_ne_scratch st 0), supd_self, liftRState_reg]
        rw [← supd_liftRState, List.reverse_reverse, hs2_st, encWord, List.append_assoc, List.singleton_append,
          supd_comm _ (regFin_ne_scratch st 0)]
        dsimp only [s2]; rw [supd_idem, ← hs1_t0, supd_same]; dsimp only [s1]; rw [supd_idem]
      rw [hfin] at h3
      have hl1 : totalLen s1 = rtotalLen s + 1 := by
        show totalLen (supd (liftRState s) (regFin st) (false :: liftRState s (regFin st))) = rtotalLen s + 1
        rw [totalLen_supd_push, totalLen_liftRState]
      have hl2 : totalLen s2 = rtotalLen s + (s val).length + 1 := by
        have ht := totalLen_supd_empty s1 (scratchFin n 0) ((s1 (regFin val)).reverse ++ s1 (scratchFin n 0)) hs1_t0
        rw [hs1_val, hs1_t0, List.append_nil, List.length_reverse] at ht
        dsimp only [s2]; rw [hs1_val, hs1_t0, List.append_nil]; omega
      exact (SRun.seq h1 (SRun.seq h2 h3)).mono (by rw [hs1_val, List.length_reverse]; omega)
        (by rw [totalLen_liftRState, hs1_val, List.length_reverse]; omega)
  | @popFrameEmpty st out hne pE pO s s' t m hst hE ih =>
      obtain ⟨ts, ms, hts, hms, hrs⟩ := ih
      exact ⟨ts + 1, max (totalLen (liftRState s)) ms,
        compileR_step_pop (Nat.zero_add _ ▸ hts) (Nat.zero_le _) (le_max_right _ _),
        by rw [totalLen_liftRState]; omega, SRuns.popNil (by rw [liftRState_reg, hst]) hrs⟩
  | @popFrameOk st out hne pE pO w rest s s' t m hst hO ih =>
      have houtl : (s out).length ≤ rtotalLen s := len_le_totalLen s out
      have hstl : (encWord w ++ rest).length ≤ rtotalLen s := by simpa only [hst] using len_le_totalLen s st
      have hwl : w.length ≤ rtotalLen s := by simp only [List.length_append, encWord_len] at hstl; omega
      have hm : m ≤ max (rtotalLen s) m := le_max_right _ _
      cases w with
      | nil =>
          let s1 := supd (liftRState s) (regFin st) rest
          have hcl := clearS_run (regFin out) (s out) s1
            (by dsimp only [s1]; rw [supd_ne _ (regFin_inj hne.symm), liftRState_reg])
          have hs2 : supd s1 (regFin out) [] = liftRState (supd (supd s st rest) out []) := by
            rw [← supd_liftRState, ← supd_liftRState]
          rw [hs2] at hcl
          have hl1 : totalLen s1 ≤ rtotalLen s := by
            rw [← totalLen_liftRState]; apply totalLen_supd_le
            rw [liftRState_reg, hst, encWord]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
          obtain ⟨tb, mb, htb, hmb, hrb⟩ := SRun.seq hcl ih
          exact ⟨tb + 1, max (totalLen (liftRState s)) mb,
            compileR_step_pop htb (by omega) hm,
            by rw [totalLen_liftRState]; omega, SRuns.popCons (b := false) (by rw [liftRState_reg, hst]; rfl) hrb⟩
      | cons b bs =>
          let s1 := supd (liftRState s) (regFin st) (b :: encWord bs ++ rest)
          have hcl := clearS_run (regFin out) (s out) s1
            (by dsimp only [s1]; rw [supd_ne _ (regFin_inj hne.symm), liftRState_reg])
          let s2 := supd s1 (regFin out) []; let s3 := supd s2 (scratchFin n 1) [true]
          have hs2_f1 : s2 (scratchFin n 1) = [] := by
            dsimp only [s2, s1]
            rw [supd_ne _ (regFin_ne_scratch out 1).symm, supd_ne _ (regFin_ne_scratch st 1).symm, liftRState_scratch]
          have hpf : SRun (.push (scratchFin n 1) true) s2 s3 1 (totalLen s2 + 1) := by
            have : supd s2 (scratchFin n 1) (true :: s2 (scratchFin n 1)) = s3 := by rw [hs2_f1]
            rw [← this]; exact ⟨1, totalLen s2 + 1, le_rfl, le_rfl, SRuns.push _ true s2⟩
          have hs3_st : s3 (regFin st) = b :: encWord bs ++ rest := by
            dsimp only [s3, s2, s1]; rw [supd_ne _ (regFin_ne_scratch st 1), supd_ne _ (regFin_inj hne), supd_self]
          have hloop := popFrame_loop_run (regFin_ne_scratch st 0) (regFin_ne_scratch st 1) scratchFin01
            b bs rest s3 hs3_st (supd_self s2 (scratchFin n 1) [true])
          let s4 := supd (supd (supd s3 (scratchFin n 1) []) (regFin st) rest) (scratchFin n 0)
            ((b :: bs).reverse ++ s3 (scratchFin n 0))
          have hs3_t0 : s3 (scratchFin n 0) = [] := by
            dsimp only [s3, s2, s1]; rw [supd_ne _ scratchFin01, supd_ne _ (regFin_ne_scratch out 0).symm,
              supd_ne _ (regFin_ne_scratch st 0).symm, liftRState_scratch]
          have hmv := revMoveS_run (regFin_ne_scratch out 0).symm (b :: bs).reverse s4
            (by dsimp only [s4]; rw [supd_self, hs3_t0, List.append_nil])
          have hfin : supd (supd s4 (regFin out) ((b :: bs).reverse.reverse ++ s4 (regFin out))) (scratchFin n 0) [] =
              liftRState (supd (supd s st rest) out (b :: bs)) := by
            have hs4_out : s4 (regFin out) = [] := by
              dsimp only [s4, s3, s2]
              rw [supd_ne _ (regFin_ne_scratch out 0), supd_ne _ (regFin_inj hne.symm),
                supd_ne _ (regFin_ne_scratch out 1), supd_ne _ (regFin_ne_scratch out 1), supd_self]
            have hs3'_t0 : supd (supd s3 (scratchFin n 1) []) (regFin st) rest (scratchFin n 0) = [] := by
              rw [supd_ne _ (regFin_ne_scratch st 0).symm, supd_ne _ scratchFin01, hs3_t0]
            rw [hs4_out, List.reverse_reverse, List.append_nil, supd_comm _ (regFin_ne_scratch out 0)]
            dsimp only [s4]; rw [supd_idem, supd_eq_self _ hs3'_t0]
            dsimp only [s3]; rw [supd_idem, supd_eq_self _ hs2_f1]
            rw [supd_comm _ (regFin_inj hne)]; dsimp only [s2]
            rw [supd_idem, supd_comm _ (regFin_inj hne.symm)]; dsimp only [s1]
            rw [supd_idem, ← supd_liftRState, ← supd_liftRState]
          rw [hfin] at hmv
          have hl1 : totalLen s1 ≤ rtotalLen s := by
            rw [← totalLen_liftRState]; apply totalLen_supd_le
            rw [liftRState_reg, hst]; simp only [encWord_len, List.length_cons, List.length_append]; omega
          have hl2 : totalLen s2 ≤ rtotalLen s := le_trans (totalLen_supd_le s1 (regFin out) [] (Nat.zero_le _)) hl1
          have hl3 : totalLen s3 ≤ rtotalLen s + 1 := by
            have ht := totalLen_supd_empty s2 (scratchFin n 1) [true] hs2_f1
            rw [List.length_singleton] at ht; change totalLen s3 = _ at ht; omega
          have hl4 : totalLen s4 ≤ rtotalLen s + bs.length + 2 := by
            have ha := totalLen_supd_cons s3 (scratchFin n 1) true [] (supd_self s2 (scratchFin n 1) [true])
            have hb : totalLen (supd (supd s3 (scratchFin n 1) []) (regFin st) rest) ≤
                totalLen (supd s3 (scratchFin n 1) []) := by
              apply totalLen_supd_le; rw [supd_ne _ (regFin_ne_scratch st 1), hs3_st]
              simp only [List.length_cons, List.length_append]; omega
            have hc : totalLen s4 = totalLen (supd (supd s3 (scratchFin n 1) []) (regFin st) rest) + bs.length + 1 := by
              have ht := totalLen_supd_empty (supd (supd s3 (scratchFin n 1) []) (regFin st) rest)
                (scratchFin n 0) ((b :: bs).reverse ++ s3 (scratchFin n 0))
                (by rw [supd_ne _ (regFin_ne_scratch st 0).symm, supd_ne _ scratchFin01, hs3_t0])
              rw [hs3_t0, List.append_nil, List.length_reverse, List.length_cons] at ht
              dsimp only [s4]; rw [hs3_t0, List.append_nil]; exact ht
            omega
          obtain ⟨tb, mb, htb, hmb, hrb⟩ := SRun.seq hcl (SRun.seq hpf (SRun.seq hloop (SRun.seq hmv ih)))
          simp only [List.length_cons, List.length_reverse] at htb hwl
          exact ⟨tb + 1, max (totalLen (liftRState s)) mb,
            compileR_step_pop (c := 2 * (s out).length + 7 * bs.length + 11) (by omega) (by omega) hm,
            by rw [totalLen_liftRState]; omega, SRuns.popCons (b := true) (by rw [liftRState_reg, hst]; rfl) hrb⟩
  | @whileNil r p0 p1 s hr =>
      exact ⟨1, totalLen (liftRState s), by omega, by rw [totalLen_liftRState]; omega,
        SRuns.whileNil (by rw [liftRState_reg, hr])⟩
  | @whileCons r p0 p1 b bs s s1 s2 t1 t2 m1 m2 hr hb hrest ihb ihrest =>
      rw [← supd_liftRState] at ihb
      obtain ⟨T1, M1, hT1, hM1, hr1⟩ := ihb; obtain ⟨T2, M2, hT2, hM2, hr2⟩ := ihrest
      exact ⟨T1 + T2 + 1, max (totalLen (liftRState s)) (max M1 M2),
        compileR_while_time hT1 hT2 (le_trans (le_max_left _ _) (le_max_right _ _))
          (le_trans (le_max_right _ _) (le_max_right _ _)),
        by rw [totalLen_liftRState]; omega, SRuns.whileCons (by rw [liftRState_reg, hr]) (by cases b <;> exact hr1) hr2⟩

/-- Initial `(n + 1)`-register state placing input `x` in register `0` and `[]` elsewhere. -/
def initRState (n : Nat) (x : Word) : RState (n + 1) := initSState n x

/-- **Lift `RProg (n + 1)` with Polynomial Step/Space Bounds to `BMPolyTimeFn`.** -/
theorem bmPolyTimeFn_of_rprog {n : Nat} {f : Word → Word} (P : RProg (n + 1))
    (cT dT cM dM : Nat)
    (hspec : ∀ x : Word, ∃ t m s',
      t ≤ cT * (x.length + 1) ^ dT ∧ m ≤ cM * (x.length + 1) ^ dM ∧
      RRuns P (initRState n x) t m s' ∧ s' 0 = f x) :
    BMPolyTimeFn f := by
  apply bmPolyTimeFn_of_sprog (k := n + 4) (compileRProg P) (16 * cT * (cM + 1)) (dT + dM) (4 * cM + 6) dM
  intro x; obtain ⟨t, m, s', ht, hm, hr, hout⟩ := hspec x; obtain ⟨T, M, hT, hM, hsr⟩ := compileRProg_runs hr
  have hinit : liftRState (initRState n x) = initSState (n + 4) x := by
    funext i; unfold liftRState initRState initSState
    by_cases h0 : i.val = 0; · simp [h0]
    · by_cases hn : i.val < n + 1 <;> simp [h0, hn]
  rw [hinit] at hsr
  have hpowM : 1 ≤ (x.length + 1) ^ dM := nat_pow_pos (Nat.succ_pos _) dM
  have hm1 : m + 1 ≤ (cM + 1) * (x.length + 1) ^ dM := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hprod : 16 * t * (m + 1) ≤ (16 * cT * (cM + 1)) * (x.length + 1) ^ (dT + dM) := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left 16 ht) hm1
    have heq : 16 * (cT * (x.length + 1) ^ dT) * ((cM + 1) * (x.length + 1) ^ dM) =
        16 * cT * (cM + 1) * (x.length + 1) ^ (dT + dM) := by rw [Nat.pow_add]; ac_rfl
    omega
  have hMb : 4 * m + 6 ≤ (4 * cM + 6) * (x.length + 1) ^ dM := by
    have h1 : 4 * m ≤ 4 * (cM * (x.length + 1) ^ dM) := Nat.mul_le_mul_left 4 hm
    have h2 : 6 ≤ 6 * (x.length + 1) ^ dM := Nat.le_mul_of_pos_right 6 hpowM
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  refine ⟨T, M, liftRState s', le_trans hT hprod, le_trans hM hMb, hsr, ?_⟩
  have := liftRState_reg s' 0; simpa [regFin] using this.trans hout


/-- Bounded-step, bounded-space execution relation for `RProg n`. -/
def RRun {n : Nat} (P : RProg n) (s s' : RState n) (T M : Nat) : Prop :=
  ∃ t m, t ≤ T ∧ m ≤ M ∧ RRuns P s t m s'

/-- Monotonicity of `RRun` step and maximum-length bounds. -/
theorem RRun.mono {n : Nat} {P : RProg n} {s s' : RState n} {T T' M M' : Nat}
    (h : RRun P s s' T M) (hT : T ≤ T') (hM : M ≤ M') : RRun P s s' T' M' :=
  let ⟨t, m, ht, hm, hr⟩ := h; ⟨t, m, le_trans ht hT, le_trans hm hM, hr⟩

/-- Sequential composition of `RRun` executions. -/
theorem RRun.seq {n : Nat} {p1 p2 : RProg n} {s s1 s2 : RState n} {T1 T2 M1 M2 : Nat}
    (h1 : RRun p1 s s1 T1 M1) (h2 : RRun p2 s1 s2 T2 M2) : RRun (.seq p1 p2) s s2 (T1 + T2) (max M1 M2) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := h1; let ⟨t2, m2, ht2, hm2, hr2⟩ := h2
  ⟨t1 + t2, max m1 m2, Nat.add_le_add ht1 ht2, max_le_max hm1 hm2, RRuns.seq hr1 hr2⟩

/-- `RRun` semantics for `.nop`. -/
theorem RRun.nop {n : Nat} (s : RState n) : RRun .nop s s 0 (rtotalLen s) := ⟨0, rtotalLen s, le_rfl, le_rfl, RRuns.nop s⟩
/-- `RRun` semantics for `.clear r`. -/
theorem RRun.clear {n : Nat} (r : Fin n) (s : RState n) : RRun (.clear r) s (supd s r []) 1 (rtotalLen s) :=
  ⟨1, rtotalLen s, le_rfl, le_rfl, RRuns.clear r s⟩
/-- `RRun` semantics for `.pushBit r b`. -/
theorem RRun.pushBit {n : Nat} (r : Fin n) (b : Bool) (s : RState n) :
    RRun (.pushBit r b) s (supd s r (b :: s r)) 1 (rtotalLen s + 1) :=
  ⟨1, rtotalLen s + 1, le_rfl, le_rfl, RRuns.pushBit r b s⟩
/-- `RRun` semantics for `.revMove r₁ r₂`. -/
theorem RRun.revMove {n : Nat} {src dst : Fin n} (hne : src ≠ dst) (s : RState n) :
    RRun (.revMove src dst) s (supd (supd s dst ((s src).reverse ++ s dst)) src []) 1 (rtotalLen s) :=
  ⟨1, rtotalLen s, le_rfl, le_rfl, RRuns.revMove hne s⟩
/-- `RRun` semantics for `.copyTo r₁ r₂`. -/
theorem RRun.copyTo {n : Nat} {src dst : Fin n} (hne : src ≠ dst) (s : RState n) :
    RRun (.copyTo src dst) s (supd s dst (s src)) 1 (rtotalLen s + (s src).length) :=
  ⟨1, rtotalLen s + (s src).length, le_rfl, le_rfl, RRuns.copyTo hne s⟩
/-- `RRun` semantics for `.appendTo r₁ r₂`. -/
theorem RRun.appendTo {n : Nat} {src dst : Fin n} (hne : src ≠ dst) (s : RState n) :
    RRun (.appendTo src dst) s (supd s dst (s src ++ s dst)) 1 (rtotalLen s + (s src).length) :=
  ⟨1, rtotalLen s + (s src).length, le_rfl, le_rfl, RRuns.appendTo hne s⟩
/-- `RRun` semantics for `.pushFrame r st`. -/
theorem RRun.pushFrame {n : Nat} {val st : Fin n} (hne : val ≠ st) (s : RState n) :
    RRun (.pushFrame val st) s (supd s st (encWord (s val) ++ s st)) 1 (rtotalLen s + 2 * (s val).length + 1) :=
  ⟨1, rtotalLen s + 2 * (s val).length + 1, le_rfl, le_rfl, RRuns.pushFrame hne s⟩
/-- `RRun` semantics for `.popBit` on an empty register. -/
theorem RRun.popBitNil {n : Nat} {r : Fin n} {pN p0 p1 : RProg n} {s s' : RState n} {T M : Nat}
    (hr : s r = []) (h : RRun pN s s' T M) : RRun (.popBit r pN p0 p1) s s' (T + 1) (max (rtotalLen s) M) :=
  let ⟨t, m, ht, hm, hp⟩ := h; ⟨t + 1, max (rtotalLen s) m, by omega, max_le_max le_rfl hm, RRuns.popBitNil hr hp⟩
/-- `RRun` semantics for `.popBit` on a non-empty register. -/
theorem RRun.popBitCons {n : Nat} {r : Fin n} {pN p0 p1 : RProg n} {b : Bool} {bs : Word} {s s' : RState n} {T M : Nat}
    (hr : s r = b :: bs) (h : RRun (if b then p1 else p0) (supd s r bs) s' T M) :
    RRun (.popBit r pN p0 p1) s s' (T + 1) (max (rtotalLen s) M) :=
  let ⟨t, m, ht, hm, hp⟩ := h; ⟨t + 1, max (rtotalLen s) m, by omega, max_le_max le_rfl hm, RRuns.popBitCons hr hp⟩
/-- `RRun` semantics for `.popFrame` on an empty frame stack. -/
theorem RRun.popFrameEmpty {n : Nat} {st out : Fin n} (hne : st ≠ out) {pE pO : RProg n} {s s' : RState n} {T M : Nat}
    (hst : s st = []) (h : RRun pE s s' T M) : RRun (.popFrame st out pE pO) s s' (T + 1) (max (rtotalLen s) M) :=
  let ⟨t, m, ht, hm, hp⟩ := h
  ⟨t + 1, max (rtotalLen s) m, by omega, max_le_max le_rfl hm, RRuns.popFrameEmpty hne hst hp⟩
/-- `RRun` semantics for `.popFrame` on a non-empty frame stack. -/
theorem RRun.popFrameOk {n : Nat} {st out : Fin n} (hne : st ≠ out) {pE pO : RProg n} {w rest : Word}
    {s s' : RState n} {T M : Nat} (hst : s st = encWord w ++ rest)
    (h : RRun pO (supd (supd s st rest) out w) s' T M) :
    RRun (.popFrame st out pE pO) s s' (T + 1) (max (rtotalLen s) M) :=
  let ⟨t, m, ht, hm, hp⟩ := h
  ⟨t + 1, max (rtotalLen s) m, by omega, max_le_max le_rfl hm, RRuns.popFrameOk hne hst hp⟩
/-- `RRun` semantics for `.whilePop` when the guard register is empty. -/
theorem RRun.whileNil {n : Nat} {r : Fin n} {p0 p1 : RProg n} {s : RState n} (hr : s r = []) :
    RRun (.whilePop r p0 p1) s s 1 (rtotalLen s) :=
  ⟨1, rtotalLen s, le_rfl, le_rfl, RRuns.whileNil hr⟩
/-- `RRun` semantics for `.whilePop` on one non-empty iteration. -/
theorem RRun.whileCons {n : Nat} {r : Fin n} {p0 p1 : RProg n} {b : Bool} {bs : Word} {s s1 s2 : RState n}
    {T1 T2 M1 M2 : Nat} (hr : s r = b :: bs) (hb : RRun (if b then p1 else p0) (supd s r bs) s1 T1 M1)
    (hrest : RRun (.whilePop r p0 p1) s1 s2 T2 M2) :
    RRun (.whilePop r p0 p1) s s2 (T1 + T2 + 1) (max (rtotalLen s) (max M1 M2)) :=
  let ⟨t1, m1, ht1, hm1, hr1⟩ := hb; let ⟨t2, m2, ht2, hm2, hr2⟩ := hrest
  ⟨t1 + t2 + 1, max (rtotalLen s) (max m1 m2), by omega, max_le_max le_rfl (max_le_max hm1 hm2),
    RRuns.whileCons hr hr1 hr2⟩

/-- Push a fixed constant word `w` onto the front of register `r`. -/
def pushConstR {n : Nat} (r : Fin n) : Word → RProg n
  | [] => .nop
  | b :: bs => .seq (pushConstR r bs) (.pushBit r b)

/-- `RRun` execution bound for `pushConstR`. -/
theorem pushConstR_run {n : Nat} (r : Fin n) :
    ∀ (w : Word) (s : RState n), RRun (pushConstR r w) s (supd s r (w ++ s r)) w.length (rtotalLen s + w.length)
  | [], s => by rw [List.nil_append, supd_same]; exact RRun.nop s
  | b :: bs, s => by
      have h1 := pushConstR_run r bs s
      have h2 := RRun.pushBit r b (supd s r (bs ++ s r))
      rw [supd_self, supd_idem, ← List.cons_append] at h2
      have hl : rtotalLen (supd s r (bs ++ s r)) = rtotalLen s + bs.length := by
        have := totalLen_supd s r (bs ++ s r); simp only [List.length_append] at this
        change totalLen (supd s r (bs ++ s r)) + (s r).length = totalLen s + (bs.length + (s r).length) at this
        change totalLen (supd s r (bs ++ s r)) = totalLen s + bs.length; omega
      exact (h1.seq h2).mono (by simp only [List.length_cons]; omega) (by simp only [List.length_cons]; omega)


end RegisterWordMachine

end PNP.HeytingFPBinaryBridge

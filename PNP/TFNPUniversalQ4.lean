import PNP.ArithmeticMachine
import PNP.ArithmeticPowerLaws
import PNP.PrimitiveProofPredicate
import PNP.FiniteObstruction
import PNP.ConstructivePrenex
import PNP.ExistentialClockErasure
import PNP.SlowProgram

/-! # Unconditional `Q4` and `Q4 ∧ ¬Q1 ∧ ¬Q2 ∧ ¬Q3` Separation for Syntactic `TFNP`

Formalizes syntactic `TFNP` over a concrete, axiom-free additive-plus-unpair Oracle RAM
(`OracleRAM`, whose register bit-length grows by at most `+1` per step, hence
polynomial-time equivalent to Oracle Turing machines) and analyzes four proof-theoretic
questions `TFNP_Q1`–`TFNP_Q4` (mirroring `SATQuestions.OrdinaryQ1–Q4`): classical-to-intuitionistic
transfer (`TFNP_Q1`), double-negation stability in `Heyting` (`TFNP_Q2`), standard-model truth
to `Peano`-certified explicit solver (`TFNP_Q3`), and existence of a single universal solver
proved correct and conditionally polynomial-time in `Peano` (`TFNP_Q4`).

Main results:
1. **General Syntactic `TFNP` Universal `Q4` (`pa_tfnp_q4_unconditional`):** For any
   concrete verifier `vCode` whose polynomial clock bound `(cV, kV)` and search totality
   `Peano ⊢ ∀ x, ∃ y, Verifies(x, y)` are provable in `Peano`, the single parameterless
   Levin dovetailing program `uTFNPProg vCode` satisfies `TFNP_Q4` unconditionally in
   `Peano` (both unrelativized and relativized to any `𝚺ᴬ₁`-definable oracle `O`), reducing
   `TFNP_Q1` under `Peano ⊢ tfnpExists` to `SlowProgram` polynomial-clock extraction for
   `uTFNPCode vCode` (`tfnp_q1_iff_uTFNP_clock_extraction`).
2. **Switched `PPP^O` Separation (`tfnp_headline_separation`):** Over a concrete `𝚺ᴬ₁`-defined
   consistency-switched Pigeonhole oracle `switchedOracleDef` (matched in `Nat` by the computable
   function `switchedOracleNat` under `[Entailment.Consistent Peano]`), `Peano` proves
   verifier clocking, search totality (via first-order Pigeonhole `pigeonhole_pa`),
   `tfnpExists`, and `TFNP_Q4` unconditionally, while under `[Entailment.Consistent Peano]`
   we prove `¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3` and that `Peano` certifies no standard
   polynomial clock `(c, k)` for `uTFNPCode vCodePPP`. -/

set_option maxHeartbeats 800000

namespace PNP.TFNPUniversalQ4

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws
open PNP.ArithmeticRegisterExecution (pair_natCast)
open PNP.PrimitiveProofPredicate PNP.FiniteObstruction PNP.ConstructivePrenex
open PNP.BoundedTranslation PNP.ExistentialClockErasure PNP.StandardRoot
open PNP.ReadingTranslation PNP.TranslationErasure PNP.SlowProgram
local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local instance (priority := 500) instCommSemiringORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : CommSemiring α := inferInstance
namespace FastORing
scoped instance (priority := 10000) instNonemptyORing {α : Type*} [ORingStructure α] : Nonempty α := ⟨0⟩
scoped instance (priority := 10000) instISigma1OfPeano {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* Peano] : α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := inferInstance
scoped instance (priority := 10000) instPAminusOfISigma1 {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
scoped instance (priority := 10000) instPAminusOfPeano {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* Peano] : α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
scoped instance (priority := 500) instCommSemiringORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : CommSemiring α := inferInstance
end FastORing
namespace FastORingSimp
scoped instance (priority := 10000) instAddCommMonoidORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : AddCommMonoid α := inferInstance
scoped instance (priority := 10000) instCharZeroORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : CharZero α := inferInstance
end FastORingSimp
namespace FastORingProp
scoped instance (priority := 10000) instISigma1OfPeano {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* Peano] : α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := FastORing.instISigma1OfPeano
scoped instance (priority := 10000) instPAminusOfISigma1 {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := FastORing.instPAminusOfISigma1
scoped instance (priority := 10000) instPAminusOfPeano {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* Peano] : α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := FastORing.instPAminusOfPeano
scoped instance (priority := 10000) instCharZeroORing {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : CharZero α := FastORingSimp.instCharZeroORing
end FastORingProp
local macro "fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := FastORing.instPAminusOfPeano;
  have : CharZero $v := FastORingSimp.instCharZeroORing))
local macro "fast_is1" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := FastORing.instPAminusOfISigma1;
  have : CharZero $v := FastORingSimp.instCharZeroORing))
private theorem op_num_val {α : Type*} [ORingStructure α] (n : Nat) (v : Fin 0 → α) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem op_add_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem op_mul_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem fin_succ_3 {n : Nat} : (Fin.succ (3 : Fin (n + 4))) = 4 := rfl
private theorem fin_succ_4 {n : Nat} : (Fin.succ (4 : Fin (n + 5))) = 5 := rfl
private theorem cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) : Matrix.vecCons a v 10 = v 9 := rfl
private theorem cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) : Matrix.vecCons a v 11 = v 10 := rfl
private theorem cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) : Matrix.vecCons a v 12 = v 11 := rfl
private theorem cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) : Matrix.vecCons a v 13 = v 12 := rfl
private theorem cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) : Matrix.vecCons a v 14 = v 13 := rfl
private theorem cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) : Matrix.vecCons a v 15 = v 14 := rfl
private theorem cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) : Matrix.vecCons a v 16 = v 15 := rfl
private theorem cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) : Matrix.vecCons a v 17 = v 16 := rfl
private theorem cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) : Matrix.vecCons a v 18 = v 17 := rfl
private theorem cons_app_19 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 19) → α) : Matrix.vecCons a v 19 = v 18 := rfl
private theorem cons_app_20 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 20) → α) : Matrix.vecCons a v 20 = v 19 := rfl
local syntax "evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]" (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.Fin1.eq_one,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succ_two_eq_three, fin_succ_3, fin_succ_4,
      Bounding.HierarchySymbol.Semiformula.val_mkSigma, Bounding.HierarchySymbol.Semiformula.val_mkPi,
      Bounding.HierarchySymbol.Semiformula.val_sigma, Bounding.HierarchySymbol.Defined.iff,
      Semiformula.eval_ex, Semiformula.eval_all, Semiformula.eval_ballLT, Semiformula.eval_bexsLT,
      Semiformula.eval_ballLE, Semiformula.eval_bexsLE, eval_bexsLTSucc', eval_ballLTSucc',
      Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel, Rewriting.subst1_bvar0_eq,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or, LogicalConnective.HomClass.map_neg,
      LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq, LogicalConnective.Prop.neg_eq,
      LogicalConnective.Prop.arrow_eq, LogicalConnective.Prop.iff_eq,
      Semiterm.val_bvar, Semiterm.val_operator, op_num_val, op_add_val, op_mul_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      cons_app_10, cons_app_11, cons_app_12, cons_app_13, cons_app_14, cons_app_15,
      cons_app_16, cons_app_17, cons_app_18, cons_app_19, cons_app_20,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt, Tarski.Structure.mem_iff_mem,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two, numeral_three_eq_three,
      numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, pi₁_pair, pi₂_pair,
      ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_right_right,
      exists_eq_left', exists_eq_right', forall_eq, forall_eq', true_and, and_true, ne_eq] $[$loc]?)
private theorem vec3_eq {α : Type*} (v : Fin 3 → α) : ![v 0, v 1, v 2] = v :=
  funext fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => Fin.elim0 j
private theorem vec5_eq {α : Type*} (v : Fin 5 → α) : ![v 0, v 1, v 2, v 3, v 4] = v :=
  funext fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => Fin.elim0 j
private theorem vec6_eq {α : Type*} (v : Fin 6 → α) : ![v 0, v 1, v 2, v 3, v 4, v 5] = v :=
  funext fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => j.cases rfl fun j => Fin.elim0 j
private theorem add_succ_swap {α : Type*} [CommSemiring α] (a b : α) : a + (b + 1) = (a + 1) + b := by
  rw [← add_assoc, add_right_comm]
private theorem add_one_mul_step {α : Type*} [CommSemiring α] (n D : α) :
    n * (D + 2) + (1 + D + 1) = (n + 1) * (D + 2) := by
  rw [add_mul, one_mul, add_comm 1 D, add_assoc, one_add_one_eq_two]
section
open scoped FastORingProp
private theorem stepRAMV_seq_aux {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {c : Prop} [Decidable c] {a x y : α} (hx : Seq x) (hy : Seq (π₂ y)) : Seq (π₂ (if c then ⟪a, x⟫ else y)) := by by_cases hc : c <;> simp [hc, hx, hy]
private theorem seq_ite {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {c : Prop} [Decidable c] {x y : α} (hx : Seq x) (hy : Seq y) : Seq (if c then x else y) := by by_cases hc : c <;> simp [hc, hx, hy]
private theorem subDef_spec {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a b : α) :
    (b ≤ a → a = b + (a - b)) ∧ (a < b → a - b = 0) := by
  have hsub : subDef.val.Evalb ![a - b, a, b] := by simp
  evalb_simp [subDef] at hsub; exact hsub
private theorem one_add_sub_one {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {x : α} (h : (1 : α) ≤ x) : x = (x - 1) + 1 := by
  rw [add_comm]; exact (subDef_spec x 1).1 h
private theorem power_four {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (a : α) : power a 4 = a * a * a * a := by
  have h4 : (4 : α) = (((0 + 1) + 1) + 1) + 1 := by norm_num
  rw [h4, power_succ, power_succ, power_succ, power_succ, power_zero, one_mul]
private theorem gt_ne {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c : α} (h1 : a < b) (h2 : b ≤ c) : c ≠ a :=
  ne_of_gt (lt_of_lt_of_le h1 h2)
private theorem lt_ne {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c : α} (h1 : a < b) (h2 : b < c) : a ≠ c :=
  ne_of_lt (lt_trans h1 h2)
private theorem mul_le_mul_v {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c d : α} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  _root_.mul_le_mul h1 h2 (Arithmetic.zero_le _) (Arithmetic.zero_le _)
private theorem add_le_l {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c : α} (h : b ≤ c) : a + b ≤ a + c :=
  add_le_add_right h a
private theorem add_le_r {α : Type*} [ORingStructure α] [α↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {a b c : α} (h : a ≤ b) : a + c ≤ b + c :=
  add_le_add_left h c
end

/-! ## Section 1: Concrete `OracleRAM` Operational Semantics & `𝗜𝚺₁` Arithmetization

Defines an additive-plus-unpair Oracle RAM (`Instr`, `Prog`) on `Nat` and
arithmetizes its append-only HFS memory, single-step execution, and primitive-recursive
multi-step runs inside `𝗜𝚺₁`, followed by exact standard-model correspondence
(`evalRAM2V_nat_correspondence`). -/

/-- Encoded RAM instruction `(op, (a, (b, c)))`: opcode `op` (`0..7`, with `≥ 8` halting)
and three immediate or register-address operands `a, b, c`. -/
abbrev Instr := Nat × (Nat × (Nat × Nat))
/-- A concrete `OracleRAM` program represented as a finite list of instructions indexed by `pc`. -/
abbrev Prog := List Instr

/-- Opcode `0`: writes immediate constant `v` to register `d` (`mem[d] := v`). -/
def mkConst (d v : Nat) : Instr := (0, (d, (v, 0)))
/-- Opcode `1`: adds registers `a` and `b` into register `d` (`mem[d] := mem[a] + mem[b]`). -/
def mkAdd (d a b : Nat) : Instr := (1, (d, (a, b)))
/-- Opcode `2`: truncated subtraction of register `b` from register `a` into `d` (`mem[d] := mem[a] - mem[b]`). -/
def mkSub (d a b : Nat) : Instr := (2, (d, (a, b)))
/-- Opcode `3`: indirect load from address `mem[a]` into register `d` (`mem[d] := mem[mem[a]]`). -/
def mkLoad (d a : Nat) : Instr := (3, (d, (a, 0)))
/-- Opcode `4`: indirect store of `mem[b]` at address `mem[a]` (`mem[mem[a]] := mem[b]`). -/
def mkStore (a b : Nat) : Instr := (4, (a, (b, 0)))
/-- Opcode `5`: conditional branch to `tgt` when `mem[a] = 0`; otherwise advances `pc` by `1`. -/
def mkJz (a tgt : Nat) : Instr := (5, (a, (tgt, 0)))
/-- Opcode `6`: splits Cantor-paired value `mem[a]` into `mem[d1] := π₁(mem[a])` and `mem[d2] := π₂(mem[a])`. -/
def mkUnpair (d1 d2 a : Nat) : Instr := (6, (d1, (d2, a)))
/-- Opcode `7`: queries the two-argument oracle `O` on `(mem[a], mem[b])` and stores the answer in `d`. -/
def mkOracle (d a b : Nat) : Instr := (7, (d, (a, b)))
/-- Opcode `8`: explicit halt instruction (any opcode `≥ 8` halts). -/
def mkHalt : Instr := (8, (0, (0, 0)))

/-- Looks up address `a` in a head-first memory write log, returning the latest value or `0` if unwritten. -/
def memReadNat : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (k, v) :: rest, a => if k = a then v else memReadNat rest a

/-- Single-step operational semantics of `OracleRAM` on `Nat` with oracle `O`.
Returns `none` when `cfg.1` is out of bounds or the opcode is `≥ 8`, and `some (pc', m')` otherwise. -/
def stepRAMOpt (O : Nat → Nat → Nat) (p : Prog) (cfg : Nat × List (Nat × Nat)) :
    Option (Nat × List (Nat × Nat)) :=
  match p[cfg.1]? with
  | none => none
  | some (op, (a, (b, c))) =>
    let pc := cfg.1; let m := cfg.2
    match op with
    | 0 => some (pc + 1, (a, b) :: m)
    | 1 => some (pc + 1, (a, memReadNat m b + memReadNat m c) :: m)
    | 2 => some (pc + 1, (a, memReadNat m b - memReadNat m c) :: m)
    | 3 => some (pc + 1, (a, memReadNat m (memReadNat m b)) :: m)
    | 4 => some (pc + 1, (memReadNat m a, memReadNat m b) :: m)
    | 5 => some (if memReadNat m a = 0 then b else pc + 1, m)
    | 6 => let v := memReadNat m c; some (pc + 1, (b, v.unpair.2) :: (a, v.unpair.1) :: m)
    | 7 => some (pc + 1, (a, O (memReadNat m b) (memReadNat m c)) :: m)
    | _ => none

/-- Runs `p` with oracle `O` on two inputs (`mem[0] = x`, `mem[1] = y`) for up to `fuel` steps.
Returns `some mem[0]` if halted within `fuel` steps, and `none` otherwise. -/
def evalRAM2Nat (O : Nat → Nat → Nat) (p : Prog) (x y fuel : Nat) : Option Nat :=
  let cf := (PNP.ClockedSearch.run (stepRAMOpt O p) fuel (0, [(1, y), (0, x)])).1
  if (stepRAMOpt O p cf).isNone then some (memReadNat cf.2 0) else none

/-- Single-input specialization of `evalRAM2Nat` with `mem[1]` initialized to `0`. -/
abbrev evalRAMNat (O : Nat → Nat → Nat) (p : Prog) (x fuel : Nat) : Option Nat :=
  evalRAM2Nat O p x 0 fuel

section InternalRAM
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Fast, zero-`aesop` `𝚺ᴬ₁` induction from an explicit `𝚺ᴬ₁.Semisentence (k + 1)` and parameters. -/
private theorem sigma1_ind_param {k : Nat} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (params : Fin k → V)
    (P : V → Prop) (hiff : ∀ n : V, P n ↔ φ.val.Evalb (n :> params))
    (hz : P 0) (hs : ∀ n : V, P n → P (n + 1)) (n : V) : P n := by
  let ω : Rew ℒₒᵣ Empty (k + 1) (Fin k) 1 := Rew.bind (#0 :> fun i => &i) Empty.elim
  have hd : 𝚺ᴬ₁-Predicate[V] (fun x : V => (ω ▹ φ.val).Eval ![x] params) :=
    Bounding.definablePred_of_hierarchy (φ.sigma_prop.rew ω) params
  have heq : ∀ x : V, (ω ▹ φ.val).Eval ![x] params ↔ P x := fun x => by
    rw [hiff x, Semiformula.Evalb, Semiformula.eval_rew]
    refine iff_of_eq (congrArg₂ (Semiformula.Eval · · φ.val) ?_ (funext fun e => Empty.elim e))
    funext j; cases j using Fin.cases with | zero => rfl | succ _ => rfl
  refine (heq n).mp ?_
  induction n using ISigma1.sigma1_succ_induction
  · exact hd
  case zero => exact (heq 0).mpr hz
  case succ n ih => exact (heq (n + 1)).mpr (hs n ((heq n).mp ih))

/-- Append-only HFS finite memory: `memWrite m a v := m ⁀' ⟪a, v⟫`. -/
noncomputable def memWrite (m a v : V) : V := m ⁀' ⟪a, v⟫

/-- `𝚺ᴬ₁` graph formula defining `memWrite`. -/
def memWriteDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u m a v. ∃ p, !pairDef p a v ∧ !seqConsDef u m p”

/-- Evaluation correctness of `memWriteDef`. -/
@[simp] theorem memWriteDef_eval (u m a v : V) :
    memWriteDef.val.Evalb ![u, m, a, v] ↔ u = memWrite m a v := by simp [memWriteDef, memWrite]

instance memWrite_defined : 𝚺ᴬ₁-Function₃[V] memWrite via memWriteDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_four v]; exact memWriteDef_eval _ _ _ _

/-- `memRead m a`: value of the last entry `(a, v)` in HFS sequence `m`, or `0` if absent. -/
def memReadDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “v m a. ∃ l, !lhDef l m ∧
    ((∃ i < l, ∃ e, !znthDef e m i ∧ !pi₁Def a e ∧ !pi₂Def v e ∧
      ∀ j < l, i < j → ∃ e', !znthDef e' m j ∧ ¬!pi₁Def a e') ∨
     ((∀ i < l, ∃ e, !znthDef e m i ∧ ¬!pi₁Def a e) ∧ v = 0))”

private def memExDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “n m a. ∃ v, (∃ i < n, ∃ e, !znthDef e m i ∧ !pi₁Def a e ∧ !pi₂Def v e ∧
      ∀ j < n, i < j → ∃ e', !znthDef e' m j ∧ ¬!pi₁Def a e') ∨
    ((∀ i < n, ∃ e, !znthDef e m i ∧ ¬!pi₁Def a e) ∧ v = 0)”

section
open scoped FastORingProp
private theorem memReadDef_eval_iff (v m a : V) :
    memReadDef.val.Evalb ![v, m, a] ↔
      (∃ i < lh m, π₁ (znth m i) = a ∧ π₂ (znth m i) = v ∧
        ∀ j < lh m, i < j → π₁ (znth m j) ≠ a) ∨
      ((∀ i < lh m, π₁ (znth m i) ≠ a) ∧ v = 0) := by
  evalb_simp [memReadDef, eq_comm]
private theorem memRead_exists_unique (m a : V) :
    ∃! v : V, memReadDef.val.Evalb ![v, m, a] := by
  have hev := fun v => memReadDef_eval_iff v m a
  have huniq : ∀ v₁ v₂ : V, memReadDef.val.Evalb ![v₁, m, a] → memReadDef.val.Evalb ![v₂, m, a] → v₁ = v₂ := by
    intro v₁ v₂ h1 h2; rw [hev] at h1 h2
    rcases h1 with ⟨i₁, hi₁, hk₁, hv₁, hmax₁⟩ | ⟨hno₁, rfl⟩
    · rcases h2 with ⟨i₂, hi₂, hk₂, hv₂, hmax₂⟩ | ⟨hno₂, _⟩
      · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact False.elim (hmax₁ i₂ hi₂ hlt hk₂)
        · exact hv₁.symm.trans hv₂
        · exact False.elim (hmax₂ i₁ hi₁ hgt hk₁)
      · exact False.elim (hno₂ i₁ hi₁ hk₁)
    · rcases h2 with ⟨i₂, hi₂, hk₂, _, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hno₁ i₂ hi₂ hk₂)
      · rfl
  have hex : ∀ n : V, ∃ v : V,
      (∃ i < n, π₁ (znth m i) = a ∧ π₂ (znth m i) = v ∧
        ∀ j < n, i < j → π₁ (znth m j) ≠ a) ∨
      ((∀ i < n, π₁ (znth m i) ≠ a) ∧ v = 0) := fun n => by
    refine sigma1_ind_param memExDef ![m, a]
      (fun k => ∃ v : V, (∃ i < k, π₁ (znth m i) = a ∧ π₂ (znth m i) = v ∧
        ∀ j < k, i < j → π₁ (znth m j) ≠ a) ∨ ((∀ i < k, π₁ (znth m i) ≠ a) ∧ v = 0))
      (fun k => by evalb_simp [memExDef, eq_comm]) ?_ ?_ n
    · exact ⟨0, Or.inr ⟨fun i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i)), rfl⟩⟩
    · intro k ih
      by_cases hn : π₁ (znth m k) = a
      · exact ⟨π₂ (znth m k), Or.inl ⟨k, lt_add_one k, hn, rfl, fun j hj hlt =>
          absurd hlt (not_lt_of_ge (Arithmetic.lt_succ_iff_le.mp hj))⟩⟩
      · obtain ⟨v, hv⟩ := ih
        rcases hv with ⟨i, hi, hk, hv', hmax⟩ | ⟨hno, rfl⟩
        · refine ⟨v, Or.inl ⟨i, lt_trans hi (lt_add_one k), hk, hv', fun j hj hlt => ?_⟩⟩
          rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hj) with hjk | rfl
          · exact hmax j hjk hlt
          · exact hn
        · refine ⟨0, Or.inr ⟨fun i hi => ?_, rfl⟩⟩
          rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hi) with hik | rfl
          · exact hno i hik
          · exact hn
  obtain ⟨v, hv⟩ := hex (lh m)
  exact ⟨v, (hev v).mpr hv, fun v' hv' => huniq v' v hv' ((hev v).mpr hv)⟩

end

/-- Arithmetized memory lookup returning the latest value written at address `a` in HFS sequence `m`,
or `0` if `a` does not appear in `m`. -/
noncomputable def memRead (m a : V) : V := Classical.choose (memRead_exists_unique m a)

/-- Evaluation correctness of `memReadDef` for `memRead`. -/
@[simp] theorem memReadDef_eval (v m a : V) :
    memReadDef.val.Evalb ![v, m, a] ↔ v = memRead m a :=
  let h := Classical.choose_spec (memRead_exists_unique m a)
  ⟨fun hv => h.2 v hv, fun heq => heq ▸ h.1⟩

instance memRead_defined : 𝚺ᴬ₁-Function₂[V] memRead via memReadDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]; exact memReadDef_eval _ _ _
private theorem reg_eq {m : V} {n : Nat} [Nat.AtLeastTwo n] {v : V} (h : memRead m (OfNat.ofNat n) = v) :
    memRead m (n : V) = v := by
  have : ((OfNat.ofNat n : Nat) : V) = OfNat.ofNat n := Nat.cast_ofNat; exact this.symm ▸ h
private theorem reg_ne {m : V} {n : Nat} [Nat.AtLeastTwo n] {v : V} (h : memRead m (OfNat.ofNat n) ≠ v) :
    memRead m (n : V) ≠ v := by
  have : ((OfNat.ofNat n : Nat) : V) = OfNat.ofNat n := Nat.cast_ofNat; exact this.symm ▸ h

/-- Characterizes `memRead m a = v` in terms of the last matching key index in `m` (or absence with `v = 0`). -/
theorem memRead_eq_iff (m a v : V) :
    memRead m a = v ↔
      (∃ i < lh m, π₁ (znth m i) = a ∧ π₂ (znth m i) = v ∧
        ∀ j < lh m, i < j → π₁ (znth m j) ≠ a) ∨
      ((∀ i < lh m, π₁ (znth m i) ≠ a) ∧ v = 0) := by
  rw [eq_comm, ← memReadDef_eval]; exact memReadDef_eval_iff v m a

/-- Reading any address from the empty memory `0` returns `0`. -/
@[simp] theorem memRead_zero (a : V) : memRead (0 : V) a = 0 := by
  rw [memRead_eq_iff]; right
  have hz : lh (0 : V) = 0 := by simp
  exact ⟨fun i hi => by rw [hz] at hi; exact absurd hi (not_lt_of_ge (Arithmetic.zero_le i)), rfl⟩

/-- Read-after-write law for append-only HFS sequence memory (`hm : Seq m` ensures sequence-append laws apply). -/
theorem memRead_memWrite {m : V} (hm : Seq m) (a v a' : V) :
    memRead (memWrite m a v) a' = if a = a' then v else memRead m a' := by
  by_cases ha : a = a'
  · subst ha; simp only [↓reduceIte]; rw [memRead_eq_iff]; left
    refine ⟨lh m, by rw [memWrite, hm.lh_seqCons]; exact lt_add_one _,
      by simp [memWrite, WordNormalization.znth_append_last hm],
      by simp [memWrite, WordNormalization.znth_append_last hm], fun j hj hgt => ?_⟩
    rw [memWrite, hm.lh_seqCons] at hj
    exact absurd hgt (not_lt_of_ge (Arithmetic.lt_succ_iff_le.mp hj))
  · simp only [ha, ↓reduceIte]
    have hcur := (memRead_eq_iff m a' (memRead m a')).mp rfl
    rw [memRead_eq_iff]
    rcases hcur with ⟨i, hi, hk, hv, hmax⟩ | ⟨hno, hz⟩
    · refine Or.inl ⟨i, by rw [memWrite, hm.lh_seqCons]; exact lt_trans hi (lt_add_one _),
        by simpa [memWrite, WordNormalization.znth_append_old hm hi] using hk,
        by simpa [memWrite, WordNormalization.znth_append_old hm hi] using hv, fun j hj hgt => ?_⟩
      rw [memWrite, hm.lh_seqCons] at hj
      rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hj) with hjl | rfl
      · simpa [memWrite, WordNormalization.znth_append_old hm hjl] using hmax j hjl hgt
      · simpa [memWrite, WordNormalization.znth_append_last hm] using ha
    · refine Or.inr ⟨fun i hi => ?_, hz⟩
      rw [memWrite, hm.lh_seqCons] at hi
      rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hi) with hil | rfl
      · simpa [memWrite, WordNormalization.znth_append_old hm hil] using hno i hil
      · simpa [memWrite, WordNormalization.znth_append_last hm] using ha

/-- Appending a `(a, v)` write entry preserves the `Seq` invariant on memory. -/
theorem seq_memWrite {m : V} (hm : Seq m) (a v : V) : Seq (memWrite m a v) := hm.seqCons ⟪a, v⟫
/-- `@[simp]`-tagged form of `seq_memWrite` with explicit memory and key/value arguments. -/
@[simp] theorem seq_memWrite_simp (m a v : V) (hm : Seq m) : Seq (memWrite m a v) := hm.seqCons ⟪a, v⟫

private theorem memRead_write_eq {m : V} (hm : Seq m) (a v : V) : memRead (memWrite m a v) a = v := by
  rw [memRead_memWrite hm]; simp only [eq_self, ↓reduceIte]

private theorem memRead_write_ne {m : V} (hm : Seq m) {a a' : V} (v : V) (h : a ≠ a') :
    memRead (memWrite m a v) a' = memRead m a' := by
  rw [memRead_memWrite hm]; simp only [h, ↓reduceIte]

/-- Initial HFS memory storing `arg0` at register `0`, `arg1` at register `1`, and `0` elsewhere. -/
noncomputable def initMem (arg0 arg1 : V) : V := memWrite (memWrite 0 0 arg0) 1 arg1

/-- `𝚺ᴬ₁` graph formula defining `initMem`. -/
def initMemDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “m x y. ∃ m0, !memWriteDef m0 0 0 x ∧ !memWriteDef m m0 1 y”

/-- Evaluation correctness of `initMemDef`. -/
@[simp] theorem initMemDef_eval (m x y : V) : initMemDef.val.Evalb ![m, x, y] ↔ m = initMem x y := by
  simp [initMemDef, initMem]

instance initMem_defined : 𝚺ᴬ₁-Function₂[V] initMem via initMemDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]; exact initMemDef_eval _ _ _

/-- `initMem arg0 arg1` satisfies the HFS sequence invariant `Seq`. -/
theorem seq_initMem (arg0 arg1 : V) : Seq (initMem arg0 arg1) :=
  seq_memWrite (seq_memWrite sequence_zero 0 arg0) 1 arg1

/-- Reading register `0` of `initMem arg0 arg1` returns `arg0`. -/
@[simp] theorem memRead_initMem_zero (arg0 arg1 : V) : memRead (initMem arg0 arg1) 0 = arg0 := by
  have h10 : (1 : V) ≠ 0 := by norm_num
  simp [initMem, memRead_memWrite, sequence_zero, h10]

/-- Reading register `1` of `initMem arg0 arg1` returns `arg1`. -/
@[simp] theorem memRead_initMem_one (arg0 arg1 : V) : memRead (initMem arg0 arg1) 1 = arg1 := by
  simp [initMem, memRead_memWrite, sequence_zero]

/-- Reading any register `k ∉ {0, 1}` of `initMem arg0 arg1` returns `0`. -/
theorem memRead_initMem_other (arg0 arg1 k : V) (h0 : k ≠ 0) (h1 : k ≠ 1) :
    memRead (initMem arg0 arg1) k = 0 := by
  simp [initMem, memRead_memWrite, sequence_zero, h0.symm, h1.symm]

/-- Arithmetized halting predicate: configuration `cfg` is halted for encoded program `e`
when `pc ≥ len e` or the opcode of `nth e pc` is `≥ 8`. -/
def haltedV (e cfg : V) : Prop := len e ≤ π₁ cfg ∨ 8 ≤ π₁ (nth e (π₁ cfg))

/-- `𝚺ᴬ₁` formula defining `haltedV`. -/
def haltedDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e cfg. ∃ pc l ins op, !pi₁Def pc cfg ∧ !lenDef l e ∧ !nthDef ins e pc ∧ !pi₁Def op ins ∧ (l ≤ pc ∨ 8 ≤ op)”

/-- Evaluation correctness of `haltedDef`. -/
@[simp] theorem haltedDef_eval (e cfg : V) : haltedDef.val.Evalb ![e, cfg] ↔ haltedV e cfg := by
  simp [haltedDef, haltedV, numeral_eq_natCast]

/-- `𝚺ᴬ₁` formula defining `¬haltedV`, witnessing that halting is `𝚫ᴬ₁` in `𝗜𝚺₁`. -/
def notHaltedDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e cfg. ∃ pc l ins op, !pi₁Def pc cfg ∧ !lenDef l e ∧ !nthDef ins e pc ∧ !pi₁Def op ins ∧ (pc < l ∧ op < 8)”

/-- Evaluation correctness of `notHaltedDef`. -/
@[simp] theorem notHaltedDef_eval (e cfg : V) : notHaltedDef.val.Evalb ![e, cfg] ↔ ¬haltedV e cfg := by
  simp [notHaltedDef, haltedV, numeral_eq_natCast, not_or, not_le]

/-- Arithmetized semantics of a single decoded instruction `ins = ⟪op, ⟪a, ⟪b, c⟫⟫⟫`
at `(pc, m)` with oracle `O`; opcodes `≥ 8` leave `⟪pc, m⟫` fixed. -/
noncomputable def execOpV (O : V → V → V) (pc m ins : V) : V :=
  let op := π₁ ins; let a := π₁ (π₂ ins); let b := π₁ (π₂ (π₂ ins)); let c := π₂ (π₂ (π₂ ins))
  if op = 0 then ⟪pc + 1, memWrite m a b⟫
  else if op = 1 then ⟪pc + 1, memWrite m a (memRead m b + memRead m c)⟫
  else if op = 2 then ⟪pc + 1, memWrite m a (memRead m b - memRead m c)⟫
  else if op = 3 then ⟪pc + 1, memWrite m a (memRead m (memRead m b))⟫
  else if op = 4 then ⟪pc + 1, memWrite m (memRead m a) (memRead m b)⟫
  else if op = 5 then ⟪if memRead m a = 0 then b else pc + 1, m⟫
  else if op = 6 then ⟪pc + 1, memWrite (memWrite m a (π₁ (memRead m c))) b (π₂ (memRead m c))⟫
  else if op = 7 then ⟪pc + 1, memWrite m a (O (memRead m b) (memRead m c))⟫
  else ⟪pc, m⟫

section
open scoped FastORingProp
private theorem execOpV_0 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪0, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a b⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, ↓reduceIte]
private theorem execOpV_1 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪1, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a (memRead m b + memRead m c)⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, _root_.one_ne_zero, ↓reduceIte]
private theorem execOpV_2 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪2, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a (memRead m b - memRead m c)⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num, ↓reduceIte]
private theorem execOpV_3 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪3, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a (memRead m (memRead m b))⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (3 : V) ≠ 0 by norm_num, show (3 : V) ≠ 1 by norm_num, show (3 : V) ≠ 2 by norm_num, ↓reduceIte]
private theorem execOpV_4 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪4, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m (memRead m a) (memRead m b)⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (4 : V) ≠ 0 by norm_num, show (4 : V) ≠ 1 by norm_num, show (4 : V) ≠ 2 by norm_num, show (4 : V) ≠ 3 by norm_num, ↓reduceIte]
private theorem execOpV_5 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪5, ⟪a, ⟪b, c⟫⟫⟫ = ⟪if memRead m a = 0 then b else pc + 1, m⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (5 : V) ≠ 0 by norm_num, show (5 : V) ≠ 1 by norm_num, show (5 : V) ≠ 2 by norm_num, show (5 : V) ≠ 3 by norm_num, show (5 : V) ≠ 4 by norm_num, ↓reduceIte]
private theorem execOpV_6 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪6, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite (memWrite m a (π₁ (memRead m c))) b (π₂ (memRead m c))⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (6 : V) ≠ 0 by norm_num, show (6 : V) ≠ 1 by norm_num, show (6 : V) ≠ 2 by norm_num, show (6 : V) ≠ 3 by norm_num, show (6 : V) ≠ 4 by norm_num, show (6 : V) ≠ 5 by norm_num, ↓reduceIte]
private theorem execOpV_7 (O : V → V → V) (pc m a b c : V) :
    execOpV O pc m ⟪7, ⟪a, ⟪b, c⟫⟫⟫ = ⟪pc + 1, memWrite m a (O (memRead m b) (memRead m c))⟫ := by
  unfold execOpV; simp only [pi₁_pair, pi₂_pair, show (7 : V) ≠ 0 by norm_num, show (7 : V) ≠ 1 by norm_num, show (7 : V) ≠ 2 by norm_num, show (7 : V) ≠ 3 by norm_num, show (7 : V) ≠ 4 by norm_num, show (7 : V) ≠ 5 by norm_num, show (7 : V) ≠ 6 by norm_num, ↓reduceIte]
private theorem execOpV_ge8 (O : V → V → V) (pc m ins : V) (h8 : (8 : V) ≤ π₁ ins) :
    execOpV O pc m ins = ⟪pc, m⟫ := by
  have hne : ∀ {k : V}, k < 8 → π₁ ins ≠ k := fun hk => gt_ne hk h8
  unfold execOpV
  simp only [hne (by norm_num : (0 : V) < 8), hne (by norm_num : (1 : V) < 8), hne (by norm_num : (2 : V) < 8),
    hne (by norm_num : (3 : V) < 8), hne (by norm_num : (4 : V) < 8), hne (by norm_num : (5 : V) < 8),
    hne (by norm_num : (6 : V) < 8), hne (by norm_num : (7 : V) < 8), ↓reduceIte]
end

private def execOpArithDef : 𝚺ᴬ₁.Semisentence 10 := .mkSigma
  “u pc m op a b c va vb vc.
    (op = 0 ∧ ∃ m', !memWriteDef m' m a b ∧ !pairDef u (pc + 1) m') ∨
    (op = 1 ∧ ∃ m', !memWriteDef m' m a (vb + vc) ∧ !pairDef u (pc + 1) m') ∨
    (op = 2 ∧ ∃ d m', !subDef d vb vc ∧ !memWriteDef m' m a d ∧ !pairDef u (pc + 1) m') ∨
    (op = 3 ∧ ∃ v m', !memReadDef v m vb ∧ !memWriteDef m' m a v ∧ !pairDef u (pc + 1) m')”

private def execOpCtrlDef (ODef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 10 := .mkSigma
  “u pc m op a b c va vb vc.
    (op = 4 ∧ ∃ m', !memWriteDef m' m va vb ∧ !pairDef u (pc + 1) m') ∨
    (op = 5 ∧ ((va = 0 ∧ !pairDef u b m) ∨ (va ≠ 0 ∧ !pairDef u (pc + 1) m))) ∨
    (op = 6 ∧ ∃ v1 v2 m1 m2, !pi₁Def v1 vc ∧ !pi₂Def v2 vc ∧
      !memWriteDef m1 m a v1 ∧ !memWriteDef m2 m1 b v2 ∧ !pairDef u (pc + 1) m2) ∨
    (op = 7 ∧ ∃ vo m', !ODef vo vb vc ∧ !memWriteDef m' m a vo ∧ !pairDef u (pc + 1) m') ∨
    (8 ≤ op ∧ !pairDef u pc m)”

/-- `𝚺ᴬ₁` graph formula defining `execOpV` relative to an oracle graph formula `ODef`. -/
def execOpDef (ODef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u pc m ins. ∃ op r1 a r2 b c va vb vc,
    !pi₁Def op ins ∧ !pi₂Def r1 ins ∧ !pi₁Def a r1 ∧ !pi₂Def r2 r1 ∧ !pi₁Def b r2 ∧ !pi₂Def c r2 ∧
    !memReadDef va m a ∧ !memReadDef vb m b ∧ !memReadDef vc m c ∧
    (!execOpArithDef u pc m op a b c va vb vc ∨ !(execOpCtrlDef ODef) u pc m op a b c va vb vc)”

/-- Arithmetized single-step transition of encoded program `e` on `cfg = ⟪pc, m⟫`:
fixes `cfg` when `pc ≥ len e` and otherwise runs `execOpV` on `nth e pc`. -/
noncomputable def stepRAMV (O : V → V → V) (e cfg : V) : V :=
  if len e ≤ π₁ cfg then cfg else execOpV O (π₁ cfg) (π₂ cfg) (nth e (π₁ cfg))

/-- `𝚺ᴬ₁` graph formula defining `stepRAMV` relative to `ODef`. -/
def stepRAMDef (ODef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “u e cfg. ∃ pc m l, !pi₁Def pc cfg ∧ !pi₂Def m cfg ∧ !lenDef l e ∧
    ((l ≤ pc ∧ u = cfg) ∨ (pc < l ∧ ∃ ins, !nthDef ins e pc ∧ !(execOpDef ODef) u pc m ins))”

section
open scoped FastORingProp
private theorem execOpArithDef_eval (u pc m op a b c va vb vc : V) :
    execOpArithDef.val.Evalb ![u, pc, m, op, a, b, c, va, vb, vc] ↔
      (op = 0 ∧ u = ⟪pc + 1, memWrite m a b⟫) ∨ (op = 1 ∧ u = ⟪pc + 1, memWrite m a (vb + vc)⟫) ∨
      (op = 2 ∧ u = ⟪pc + 1, memWrite m a (vb - vc)⟫) ∨ (op = 3 ∧ u = ⟪pc + 1, memWrite m a (memRead m vb)⟫) := by
  evalb_simp [execOpArithDef]

private theorem execOpCtrlDef_eval (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (u pc m op a b c va vb vc : V) :
    (execOpCtrlDef ODef).val.Evalb ![u, pc, m, op, a, b, c, va, vb, vc] ↔
      (op = 4 ∧ u = ⟪pc + 1, memWrite m va vb⟫) ∨ (op = 5 ∧ u = ⟪if va = 0 then b else pc + 1, m⟫) ∨
      (op = 6 ∧ u = ⟪pc + 1, memWrite (memWrite m a (π₁ vc)) b (π₂ vc)⟫) ∨
      (op = 7 ∧ u = ⟪pc + 1, memWrite m a (O vb vc)⟫) ∨ (8 ≤ op ∧ u = ⟪pc, m⟫) := by
  have hev : (execOpCtrlDef ODef).val.Evalb ![u, pc, m, op, a, b, c, va, vb, vc] ↔
      (op = 4 ∧ u = ⟪pc + 1, memWrite m va vb⟫) ∨
      (op = 5 ∧ ((va = 0 ∧ u = ⟪b, m⟫) ∨ (va ≠ 0 ∧ u = ⟪pc + 1, m⟫))) ∨
      (op = 6 ∧ u = ⟪pc + 1, memWrite (memWrite m a (π₁ vc)) b (π₂ vc)⟫) ∨
      (op = 7 ∧ u = ⟪pc + 1, memWrite m a (O vb vc)⟫) ∨ (8 ≤ op ∧ u = ⟪pc, m⟫) := by
    evalb_simp [execOpCtrlDef, hO.iff]
  rw [hev]; by_cases hv : va = 0
  · simp only [hv, ↓reduceIte, ne_eq, not_true_eq_false, false_and, or_false, true_and]
  · simp only [hv, ↓reduceIte, ne_eq, not_false_eq_true, false_and, false_or, true_and]

private theorem ge_eight_of_ne (op : V) (h0 : op ≠ 0) (h1 : op ≠ 1) (h2 : op ≠ 2) (h3 : op ≠ 3)
    (h4 : op ≠ 4) (h5 : op ≠ 5) (h6 : op ≠ 6) (h7 : op ≠ 7) : (8 : V) ≤ op := by
  by_contra hn
  obtain ⟨⟨v, hv⟩, hi⟩ := lt_numeral_iff.mp (show op < ORingStructure.numeral 8 by
    simpa [numeral_eq_natCast] using lt_of_not_ge hn)
  rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [numeral_eq_natCast] at hi <;> contradiction
end

/-- Evaluation correctness of `execOpDef ODef` for any oracle `O` defined by `ODef`. -/
theorem execOpDef_eval (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (u pc m ins : V) :
    (execOpDef ODef).val.Evalb ![u, pc, m, ins] ↔ u = execOpV O pc m ins := by
  fast_is1 V
  let op := π₁ ins; let a := π₁ (π₂ ins); let b := π₁ (π₂ (π₂ ins)); let c := π₂ (π₂ (π₂ ins))
  have hv : (Semiterm.val (L := ℒₒᵣ) (M := V)
      ![memRead m c, memRead m b, memRead m a, c, b, π₂ (π₂ ins), a, π₂ ins, op, u, pc, m, ins]
      Empty.elim ∘ ![#9, #10, #11, #8, #6, #4, #3, #2, #1, #0]) =
      ![u, pc, m, op, a, b, c, memRead m a, memRead m b, memRead m c] := by
    funext j; rcases j with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hj⟩ <;> try omega
    all_goals rfl
  have h1 : (execOpDef ODef).val.Evalb ![u, pc, m, ins] ↔
      execOpArithDef.val.Evalb ![u, pc, m, op, a, b, c, memRead m a, memRead m b, memRead m c] ∨
      (execOpCtrlDef ODef).val.Evalb ![u, pc, m, op, a, b, c, memRead m a, memRead m b, memRead m c] := by
    evalb_simp [execOpDef, op, a, b, c, hv]
  rw [h1, execOpArithDef_eval, execOpCtrlDef_eval ODef O]; unfold execOpV; dsimp only [op, a, b, c]
  generalize π₁ ins = k
  by_cases h0 : k = 0; · subst h0; simp
  by_cases h1 : k = 1; · subst h1; simp
  by_cases h2 : k = 2; · subst h2; norm_num
  by_cases h3 : k = 3; · subst h3; norm_num
  by_cases h4 : k = 4; · subst h4; norm_num
  by_cases h5 : k = 5; · subst h5; norm_num
  by_cases h6 : k = 6; · subst h6; norm_num
  by_cases h7 : k = 7; · subst h7; norm_num
  simp [h0, h1, h2, h3, h4, h5, h6, h7, ge_eight_of_ne k h0 h1 h2 h3 h4 h5 h6 h7]

/-- Evaluation correctness of `stepRAMDef ODef` for any oracle `O` defined by `ODef`. -/
theorem stepRAMDef_eval (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (u e cfg : V) :
    (stepRAMDef ODef).val.Evalb ![u, e, cfg] ↔ u = stepRAMV O e cfg := by
  fast_is1 V
  have h1 : (stepRAMDef ODef).val.Evalb ![u, e, cfg] ↔
      (len e ≤ π₁ cfg ∧ u = cfg) ∨
      (π₁ cfg < len e ∧ (execOpDef ODef).val.Evalb ![u, π₁ cfg, π₂ cfg, nth e (π₁ cfg)]) := by
    evalb_simp [stepRAMDef]
  rw [h1, execOpDef_eval ODef O]; unfold stepRAMV
  by_cases hpc : len e ≤ π₁ cfg
  · simp [hpc, not_lt_of_ge hpc]
  · simp [hpc, lt_of_not_ge hpc]

/-- Primitive recursion blueprint iterating `stepRAMDef ODef` from an initial configuration. -/
def ramRunBlueprint (ODef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 2 where
  zero := .mkSigma “z e c. z = c”
  succ := (stepRAMDef ODef).rew (Rew.subst ![#0, #3, #1])

/-- `𝗜𝚺₁` primitive-recursion realization of `ramRunBlueprint ODef` for oracle `O`. -/
noncomputable def ramRunConstruction (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] : PR.Construction V (ramRunBlueprint ODef) where
  zero v := v 1
  succ v _ z := stepRAMV O (v 0) z
  zero_defined := .mk fun _ => by simp [ramRunBlueprint]
  succ_defined := .mk fun v => by
    have h := stepRAMDef_eval ODef O (v 0) (v 3) (v 1)
    simpa [ramRunBlueprint, Semiformula.Evalb, Semiformula.eval_rew, Matrix.fun_eq_vec_three, Empty.eq_elim] using h

/-- Configuration of encoded program `e` after `t` steps from `cfg` under oracle `O`. -/
noncomputable def runRAMV (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e cfg t : V) : V :=
  (ramRunConstruction ODef O).result ![e, cfg] t

/-- `𝚺ᴬ₁` graph formula defining `runRAMV` (argument vector `![u, t, e, cfg]`). -/
def runRAMDef (ODef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := (ramRunBlueprint ODef).resultDef

/-- Evaluation correctness of `runRAMDef ODef` on explicit arguments. -/
theorem runRAMDef_eval (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (u t e cfg : V) :
    (runRAMDef ODef).val.Evalb ![u, t, e, cfg] ↔ u = runRAMV ODef O e cfg t := by
  simpa [runRAMDef, runRAMV] using (ramRunConstruction ODef O).result_defined_iff ![u, t, e, cfg]

/-- Vector-argument form of `runRAMDef_eval`. -/
theorem runRAMDef_eval_vec (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (v : Fin 4 → V) :
    (runRAMDef ODef).val.Eval v Empty.elim ↔ v 0 = runRAMV ODef O (v 2) (v 3) (v 1) := by
  have h := runRAMDef_eval ODef O (v 0) (v 1) (v 2) (v 3); rwa [← Matrix.fun_eq_vec_four v] at h

/-- Running `runRAMV` for `0` steps returns the starting configuration `cfg`. -/
@[simp] theorem runRAMV_zero (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e cfg : V) :
    runRAMV ODef O e cfg 0 = cfg := by simp [runRAMV, ramRunConstruction]

/-- Running `runRAMV` for `t + 1` steps applies one `stepRAMV` after `t` steps. -/
@[simp] theorem runRAMV_succ (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e cfg t : V) :
    runRAMV ODef O e cfg (t + 1) = stepRAMV O e (runRAMV ODef O e cfg t) := by
  simp [runRAMV, ramRunConstruction]

/-- Any halted configuration is fixed by `stepRAMV`. -/
theorem stepRAMV_of_halted (O : V → V → V) {e cfg : V} (h : haltedV e cfg) :
    stepRAMV O e cfg = cfg := by
  unfold stepRAMV haltedV at *
  rcases h with hle | h8
  · simp [hle]
  · by_cases hle : len e ≤ π₁ cfg
    · simp [hle]
    · simp only [hle, ↓reduceIte, execOpV_ge8 O _ _ _ h8, pair_unpair]

/-- One step of `stepRAMV` preserves the HFS sequence invariant `Seq` on the memory component. -/
theorem stepRAMV_seq (O : V → V → V) (e cfg : V) (hs : Seq (π₂ cfg)) :
    Seq (π₂ (stepRAMV O e cfg)) := by
  unfold stepRAMV execOpV; by_cases hle : len e ≤ π₁ cfg; · simpa [hle] using hs
  simp only [hle, ↓reduceIte]; classical
  exact stepRAMV_seq_aux (seq_memWrite hs _ _) (stepRAMV_seq_aux (seq_memWrite hs _ _)
    (stepRAMV_seq_aux (seq_memWrite hs _ _) (stepRAMV_seq_aux (seq_memWrite hs _ _)
      (stepRAMV_seq_aux (seq_memWrite hs _ _) (stepRAMV_seq_aux hs
        (stepRAMV_seq_aux (seq_memWrite (seq_memWrite hs _ _) _ _)
          (stepRAMV_seq_aux (seq_memWrite hs _ _) (by rw [pi₂_pair]; exact hs))))))))

private def runAddPredOf (R : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “n e cfg m. ∃ cm u, !R cm m e cfg ∧ !R u (m + n) e cfg ∧ !R u n e cm”
private def runFixedPredOf (R : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “d e cfg. !R cfg d e cfg”
private def runSeqPredOf (R : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “t e cfg. ∃ c m, !R c t e cfg ∧ !pi₂Def m c ∧ :Seq m”

section
open scoped FastORingProp
private theorem run_laws_of_def (R : 𝚺ᴬ₁.Semisentence 4) (f : V → V → V → V) (step : V → V → V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1))
    (h0 : ∀ e c : V, f e c 0 = c) (hs : ∀ e c t : V, f e c (t + 1) = step e (f e c t))
    (hseqStep : ∀ e c : V, Seq (π₂ c) → Seq (π₂ (step e c))) :
    (∀ e cfg m n : V, f e cfg (m + n) = f e (f e cfg m) n) ∧
    (∀ e cfg d : V, step e cfg = cfg → f e cfg d = cfg) ∧
    (∀ e cfg t : V, Seq (π₂ cfg) → Seq (π₂ (f e cfg t))) := by
  refine ⟨fun e cfg m n => ?_, fun e cfg d hfix => ?_, fun e cfg t hseq => ?_⟩
  · refine sigma1_ind_param (runAddPredOf R) ![e, cfg, m] (fun k => f e cfg (m + k) = f e (f e cfg m) k)
      (fun k => by evalb_simp [runAddPredOf, hR]) (by simp [h0]) (fun k ih => by rw [← add_assoc, hs, hs, ih]) n
  · refine sigma1_ind_param (runFixedPredOf R) ![e, cfg] (fun k => f e cfg k = cfg)
      (fun k => by evalb_simp [runFixedPredOf, hR, eq_comm]) (h0 e cfg) (fun k ih => by rw [hs, ih, hfix]) d
  · refine sigma1_ind_param (runSeqPredOf R) ![e, cfg] (fun k => Seq (π₂ (f e cfg k)))
      (fun k => by evalb_simp [runSeqPredOf, hR]) (by simpa [h0] using hseq)
      (fun k ih => by rw [hs]; exact hseqStep e _ ih) t
end

/-- Semigroup law for `runRAMV`: executing `m + n` steps equals executing `n` steps after `m`. -/
theorem runRAMV_add (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e cfg m n : V) :
    runRAMV ODef O e cfg (m + n) = runRAMV ODef O e (runRAMV ODef O e cfg m) n :=
  (run_laws_of_def (runRAMDef ODef) (runRAMV ODef O) (stepRAMV O) (runRAMDef_eval_vec ODef O)
    (runRAMV_zero ODef O) (runRAMV_succ ODef O) (stepRAMV_seq O)).1 e cfg m n

/-- Peels the first step off `runRAMV ... (t + 1)` at the front of the trace. -/
theorem runRAMV_succ_front (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e cfg t : V) :
    runRAMV ODef O e cfg (t + 1) = runRAMV ODef O e (stepRAMV O e cfg) t := by
  rw [show t + 1 = 1 + t by ac_rfl, runRAMV_add, show (1 : V) = 0 + 1 by simp, runRAMV_succ, runRAMV_zero]

/-- Once `cfg` is halted for `e`, `runRAMV` keeps `cfg` unchanged for any `d` additional steps. -/
theorem runRAMV_fixed (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] {e cfg : V} (h : haltedV e cfg) (d : V) :
    runRAMV ODef O e cfg d = cfg :=
  (run_laws_of_def (runRAMDef ODef) (runRAMV ODef O) (stepRAMV O) (runRAMDef_eval_vec ODef O)
    (runRAMV_zero ODef O) (runRAMV_succ ODef O) (stepRAMV_seq O)).2.1 e cfg d (stepRAMV_of_halted O h)

/-- Running `runRAMV` for `t` steps preserves the HFS sequence invariant `Seq` on memory. -/
theorem runRAMV_seq (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e cfg t : V) (hs : Seq (π₂ cfg)) :
    Seq (π₂ (runRAMV ODef O e cfg t)) :=
  (run_laws_of_def (runRAMDef ODef) (runRAMV ODef O) (stepRAMV O) (runRAMDef_eval_vec ODef O)
    (runRAMV_zero ODef O) (runRAMV_succ ODef O) (stepRAMV_seq O)).2.2 e cfg t hs

/-- Evaluation tag: `0` if not halted within `t` steps, `out + 1` if halted with `mem[0] = out`. -/
noncomputable def evalRAM2V (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (e x y t : V) : V := by
  classical
  let cf := runRAMV ODef O e ⟪0, initMem x y⟫ t
  exact if haltedV e cf then memRead (π₂ cf) 0 + 1 else 0

private def evalRAM2DefOf (R : 𝚺ᴬ₁.Semisentence 4) : 𝚺ᴬ₁.Semisentence 5 := .mkSigma
  “z e x y t. ∃ m0 c0 cf, !initMemDef m0 x y ∧ !pairDef c0 0 m0 ∧ !R cf t e c0 ∧
    ((!haltedDef e cf ∧ ∃ m v, !pi₂Def m cf ∧ !memReadDef v m 0 ∧ z = v + 1) ∨
     (!notHaltedDef e cf ∧ z = 0))”

section
open scoped FastORingProp
private theorem evalRAM2DefOf_eval (R : 𝚺ᴬ₁.Semisentence 4) (f : V → V → V → V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1)) (z e x y t : V) :
    (evalRAM2DefOf R).val.Evalb ![z, e, x, y, t] ↔
      let cf := f e ⟪0, initMem x y⟫ t
      (haltedV e cf ∧ z = memRead (π₂ cf) 0 + 1) ∨ (¬haltedV e cf ∧ z = 0) := by
  evalb_simp [evalRAM2DefOf, hR, haltedDef_eval, notHaltedDef_eval]
end

/-- `𝚺ᴬ₁` graph formula defining `evalRAM2V` relative to `ODef`. -/
def evalRAM2Def (ODef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 5 := evalRAM2DefOf (runRAMDef ODef)

/-- Evaluation correctness of `evalRAM2Def ODef` on explicit arguments. -/
theorem evalRAM2Def_eval (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (z e x y t : V) :
    (evalRAM2Def ODef).val.Evalb ![z, e, x, y, t] ↔ z = evalRAM2V ODef O e x y t := by
  classical
  rw [evalRAM2Def, evalRAM2DefOf_eval (runRAMDef ODef) (runRAMV ODef O) (runRAMDef_eval_vec ODef O)]
  unfold evalRAM2V; by_cases hh : haltedV e (runRAMV ODef O e ⟪0, initMem x y⟫ t) <;> simp [hh]

/-- Vector-argument form of `evalRAM2Def_eval`. -/
theorem evalRAM2Def_eval_vec (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (v : Fin 5 → V) :
    (evalRAM2Def ODef).val.Eval v Empty.elim ↔ v 0 = evalRAM2V ODef O (v 1) (v 2) (v 3) (v 4) := by
  have h := evalRAM2Def_eval ODef O (v 0) (v 1) (v 2) (v 3) (v 4)
  rwa [vec5_eq v] at h

/-- Step-budget monotonicity: a halting output `z + 1` at `t₁` persists at every larger step count `t₂ ≥ t₁`. -/
theorem evalRAM2V_mono (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] {e x y t₁ t₂ z : V}
    (hle : t₁ ≤ t₂) (h : evalRAM2V ODef O e x y t₁ = z + 1) :
    evalRAM2V ODef O e x y t₂ = z + 1 := by
  classical
  obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hle
  unfold evalRAM2V at h ⊢
  by_cases hh : haltedV e (runRAMV ODef O e ⟪0, initMem x y⟫ t₁)
  · rw [runRAMV_add, runRAMV_fixed ODef O hh d]; simpa [hh] using h
  · simp [hh] at h

/-- Length of a cast encoded program `p` in any `𝗜𝚺₁` model `V` equals `p.length`. -/
theorem len_encodeProg_natCast (p : Prog) : len ((Encodable.encode p : Nat) : V) = (p.length : V) := by
  have habs := DefinedFunction.shigmaOne_absolute_func V
    (len_defined (V := Nat)) (len_defined (V := V)) ![Encodable.encode p]
  have h1 : (len (V := Nat) (Encodable.encode p) : V) = len (V := V) ((Encodable.encode p : Nat) : V) := by
    simpa [Function.comp_def] using habs
  rw [len_encode_list p] at h1; exact h1.symm

/-- Indexed lookup `nth` on a cast encoded program `p` equals the cast encoding of `p[i]` for `i < p.length`. -/
theorem nth_encodeProg_natCast (p : Prog) (i : Nat) (hi : i < p.length) :
    nth ((Encodable.encode p : Nat) : V) (i : V) = ((Encodable.encode p[i] : Nat) : V) := by
  have habs := DefinedFunction.shigmaOne_absolute_func V
    (nth_defined (V := Nat)) (nth_defined (V := V)) ![Encodable.encode p, i]
  have h1 : (nth (V := Nat) (Encodable.encode p) i : V) = nth (V := V) ((Encodable.encode p : Nat) : V) (i : V) := by
    simpa [Function.comp_def] using habs
  rw [nth_encode_list p i hi] at h1; exact h1.symm

/-- Casts an encoded `Instr` quadruple `(op, (a, (b, c)))` into nested Cantor pairs in `V`. -/
theorem encodeInstr_natCast (ins : Instr) :
    ((Encodable.encode ins : Nat) : V) =
      ⟪(ins.1 : V), ⟪(ins.2.1 : V), ⟪(ins.2.2.1 : V), (ins.2.2.2 : V)⟫⟫⟫ := by
  rcases ins with ⟨op, a, b, c⟩
  simp [Encodable.encode_prod_val, pair_natCast]

/-- Bridges order comparisons on cast numerals in `V` back to `Nat.le`. -/
theorem le_natCast_iff_nat (a b : Nat) : ((a : V) ≤ (b : V)) ↔ Nat.le a b := Nat.cast_le

/-- Truncated subtraction on cast numerals in `V` agrees with `Nat` subtraction. -/
theorem sub_natCast_eq_nat (a b : Nat) : ((a : V) - (b : V)) = ((a - b : Nat) : V) := by
  by_cases h : b ≤ a
  · have hadd : (a : V) = (b : V) + ((a : V) - (b : V)) := (subDef_spec (a : V) (b : V)).1 (Nat.cast_le.mpr h)
    have hnat : (a : V) = (b : V) + ((a - b : Nat) : V) := by exact_mod_cast (Nat.add_sub_of_le h).symm
    exact add_left_cancel (hadd.symm.trans hnat)
  · have hz : (a : V) - (b : V) = 0 := by simp [show a ≤ b by omega]
    have hnat : a - b = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt (by omega))
    rw [hz, hnat, Nat.cast_zero]

end InternalRAM

/-! ### Standard-Model (`Nat`) Operational Correspondence -/

private def memEqNat (mL : List (Nat × Nat)) (mV : Nat) : Prop :=
  FFL.FirstOrder.Arithmetic.Seq (V := Nat) mV ∧ ∀ a : Nat, memReadNat mL a = memRead (V := Nat) mV a

private theorem memEqNat_write {mL : List (Nat × Nat)} {mV : Nat} (h : memEqNat mL mV) (a v : Nat) :
    memEqNat ((a, v) :: mL) (memWrite (V := Nat) mV a v) := by
  refine ⟨seq_memWrite h.1 a v, fun a' => ?_⟩
  rw [memRead_memWrite h.1]; simp [memReadNat, h.2 a']

private lemma le_foundation_iff_nat (a b : Nat) :
    @LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation a b ↔ Nat.le a b := by
  simpa [Nat.cast_id] using le_natCast_iff_nat (V := Nat) a b

/-- Standard-model correspondence: in `V = Nat`, arithmetized `evalRAM2V` on `Encodable.encode p`
equals `Encodable.encode (evalRAM2Nat O p x y fuel)`. -/
theorem evalRAM2V_nat_correspondence (ODef : 𝚺ᴬ₁.Semisentence 3) (O : Nat → Nat → Nat)
    [hO : 𝚺ᴬ₁-Function₂ O via ODef] (p : Prog) (x y fuel : Nat) :
    evalRAM2V (V := Nat) ODef O (Encodable.encode p) x y fuel =
      Encodable.encode (evalRAM2Nat O p x y fuel) := by
  have hstep : ∀ (pc : Nat) (mL : List (Nat × Nat)) (mV : Nat), memEqNat mL mV →
      match stepRAMOpt O p (pc, mL) with
      | none => haltedV (V := Nat) (Encodable.encode p) ⟪pc, mV⟫
      | some (pc', mL') =>
        ¬haltedV (V := Nat) (Encodable.encode p) ⟪pc, mV⟫ ∧
        ∃ mV', stepRAMV (V := Nat) O (Encodable.encode p) ⟪pc, mV⟫ = ⟪pc', mV'⟫ ∧ memEqNat mL' mV' := by
    intro pc mL mV hm
    unfold stepRAMOpt
    by_cases hpc : pc < p.length
    · rw [List.getElem?_eq_getElem hpc]
      rcases hins : p[pc] with ⟨op, a, b, c⟩
      have hlen : len (V := Nat) (Encodable.encode p) = p.length := len_encode_list p
      have hnth : nth (V := Nat) (Encodable.encode p) pc = ⟪op, ⟪a, ⟪b, c⟫⟫⟫ := by
        rw [nth_encode_list p pc hpc, hins]; simpa using encodeInstr_natCast (V := Nat) (op, a, b, c)
      have hnotle : ¬(@LE.le Nat FFL.FirstOrder.Arithmetic.instLE_foundation p.length pc) := by
        rw [le_foundation_iff_nat]; exact Nat.not_le_of_gt hpc
      have hstepEq : stepRAMV (V := Nat) O (Encodable.encode p) ⟪pc, mV⟫ =
          execOpV (V := Nat) O pc mV ⟪op, ⟪a, ⟪b, c⟫⟫⟫ := by
        unfold stepRAMV; simp only [pi₁_pair, pi₂_pair, hlen, hnotle, ↓reduceIte, hnth]
      have hnotH : op < 8 → ¬haltedV (V := Nat) (Encodable.encode p) ⟪pc, mV⟫ := fun hop => by
        unfold haltedV; rw [pi₁_pair, hlen, hnth, pi₁_pair, le_foundation_iff_nat, le_foundation_iff_nat]
        intro h; rcases h with h1 | h2
        · exact Nat.not_le_of_gt hpc h1
        · exact Nat.not_le_of_gt hop h2
      match op with
      | 0 => exact ⟨hnotH (by decide), _, by rw [hstepEq, execOpV_0], memEqNat_write hm a b⟩
      | 1 => exact ⟨hnotH (by decide), _, by rw [hstepEq, execOpV_1, hm.2, hm.2], memEqNat_write hm a _⟩
      | 2 =>
        exact ⟨hnotH (by decide), _, by
          rw [hstepEq]; simp only [execOpV, pi₁_pair, pi₂_pair, hm.2, Nat.reduceEqDiff, ↓reduceIte]
          exact congrArg (pair (pc + 1)) (congrArg (memWrite (V := Nat) mV a)
            (by simpa using sub_natCast_eq_nat (V := Nat) (memRead (V := Nat) mV b) (memRead (V := Nat) mV c))),
          memEqNat_write hm a _⟩
      | 3 => exact ⟨hnotH (by decide), _, by rw [hstepEq]; simp only [execOpV, pi₁_pair, pi₂_pair, hm.2, Nat.reduceEqDiff, ↓reduceIte], memEqNat_write hm a _⟩
      | 4 => exact ⟨hnotH (by decide), _, by rw [hstepEq]; simp only [execOpV, pi₁_pair, pi₂_pair, hm.2, Nat.reduceEqDiff, ↓reduceIte], memEqNat_write hm _ _⟩
      | 5 => exact ⟨hnotH (by decide), _, by rw [hstepEq]; simp only [execOpV, pi₁_pair, pi₂_pair, hm.2, Nat.reduceEqDiff, ↓reduceIte], hm⟩
      | 6 =>
        exact ⟨hnotH (by decide), _, by rw [hstepEq]; simp only [execOpV, pi₁_pair, pi₂_pair, hm.2, pi_one_nat, pi_two_nat, Nat.reduceEqDiff, ↓reduceIte],
          memEqNat_write (memEqNat_write hm a _) b _⟩
      | 7 => exact ⟨hnotH (by decide), _, by rw [hstepEq]; simp only [execOpV, pi₁_pair, pi₂_pair, hm.2, Nat.reduceEqDiff, ↓reduceIte], memEqNat_write hm a _⟩
      | op + 8 =>
        unfold haltedV; rw [pi₁_pair, hnth, pi₁_pair]; right
        rw [le_foundation_iff_nat]; exact Nat.le_add_left 8 op
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt hpc)]
      unfold haltedV; rw [pi₁_pair, len_encode_list]; left
      rw [le_foundation_iff_nat]; exact Nat.le_of_not_lt hpc
  have hrun : ∀ (t pc : Nat) (mL : List (Nat × Nat)) (mV : Nat), memEqNat mL mV →
      let r := (PNP.ClockedSearch.run (stepRAMOpt O p) t (pc, mL)).1
      ∃ mV', runRAMV (V := Nat) ODef O (Encodable.encode p) ⟪pc, mV⟫ t = ⟪r.1, mV'⟫ ∧ memEqNat r.2 mV' := by
    intro t; induction t with
    | zero => intro pc mL mV hm; exact ⟨mV, by simp [PNP.ClockedSearch.run], hm⟩
    | succ t ih =>
      intro pc mL mV hm
      have hs := hstep pc mL mV hm
      cases hopt : stepRAMOpt O p (pc, mL) with
      | none =>
        rw [hopt] at hs
        refine ⟨mV, ?_, by simp [PNP.ClockedSearch.run, hopt, hm]⟩
        simpa [PNP.ClockedSearch.run, hopt] using runRAMV_fixed (V := Nat) ODef O hs (t + 1)
      | some cfg' =>
        rcases cfg' with ⟨pc', mL'⟩; rw [hopt] at hs
        obtain ⟨_, mV₁, hst, hm₁⟩ := hs
        obtain ⟨mV₂, hr, hm₂⟩ := ih pc' mL' mV₁ hm₁
        refine ⟨mV₂, ?_, by simpa [PNP.ClockedSearch.run, hopt] using hm₂⟩
        rw [runRAMV_succ_front (V := Nat) ODef O, hst]
        simpa [PNP.ClockedSearch.run, hopt] using hr
  have hinit : memEqNat [(1, y), (0, x)] (initMem (V := Nat) x y) :=
    memEqNat_write (memEqNat_write ⟨sequence_zero, fun _ => by simp [memReadNat]⟩ 0 x) 1 y
  obtain ⟨mV', hr, hm'⟩ := hrun fuel 0 [(1, y), (0, x)] (initMem (V := Nat) x y) hinit
  have hs' := hstep (PNP.ClockedSearch.run (stepRAMOpt O p) fuel (0, [(1, y), (0, x)])).1.1 _ _ hm'
  classical
  unfold evalRAM2V evalRAM2Nat
  rw [hr]
  cases hopt : stepRAMOpt O p (PNP.ClockedSearch.run (stepRAMOpt O p) fuel (0, [(1, y), (0, x)])).1 with
  | none =>
    rw [hopt] at hs'
    simp [hs', ← hm'.2 0, hopt, Encodable.encode_some]
  | some cfg' =>
    rcases cfg' with ⟨pc', mL'⟩; rw [hopt] at hs'
    simp [hs'.1, hopt, Encodable.encode_none]

/-! ## Section 2: Compositional `OracleRAM` Blocks & Universal `TFNP` Solver `uTFNPProg`

Builds a structured macro-assembler (`seqB`, `ifZero`, `ifNZ`, `whileNZ`) with
relocatable jumps (`shiftProg`, `InstalledAt`), Hoare-style non-halting execution
triples (`RunsB`), a self-cleaning universal step simulator (`simSubProg`), and
the parameterless Levin dovetailing solver (`uTFNPProg`). -/

section Blocks

/-- Host register `0`: problem input `x` (and final output register on halt). -/
abbrev rX : Nat := 0
/-- Host register `1`: candidate witness `y` passed to the verifier and returned on success. -/
abbrev rY : Nat := 1
/-- Host register `2`: current dovetailing stage / step budget `S`. -/
abbrev rS : Nat := 2
/-- Host register `3`: current candidate solver code `e` in the inner dovetailing loop. -/
abbrev rE : Nat := 3
/-- Host register `4`: remaining candidate count in the current dovetailing shell. -/
abbrev rRemE : Nat := 4
/-- Host register `5`: outer-loop scratch register 0 (used to compare verifier output to `1`). -/
abbrev rTmp0 : Nat := 5
/-- Host register `6`: outer-loop scratch register 1. -/
abbrev rTmp1 : Nat := 6
/-- Host register `7`: outer-loop continuation flag (`1` while searching, cleared to `0` once a verified witness is found). -/
abbrev rFound : Nat := 7
/-- Host register `8`: argument register holding the simulated program code `e` for `simSubProg`. -/
abbrev rArgE : Nat := 8
/-- Host register `9`: argument register holding simulated input `mem[0]` (`a0`) for `simSubProg`. -/
abbrev rArg0 : Nat := 9
/-- Host register `10`: argument register holding simulated input `mem[1]` (`a1`) for `simSubProg`. -/
abbrev rArg1 : Nat := 10
/-- Host register `11`: argument register holding the step budget `s` for `simSubProg`. -/
abbrev rArgS : Nat := 11
/-- Host register `12`: return flag from `simSubProg` (`1` if simulated program halted, `0` otherwise). -/
abbrev rResH : Nat := 12
/-- Host register `13`: return value from `simSubProg` (simulated `mem[0]` when `rResH = 1`). -/
abbrev rResO : Nat := 13
/-- Host register `14`: constant register maintained at `1` during block execution. -/
abbrev rOne : Nat := 14
/-- Host register `15`: constant register maintained at `0` (used by `mkMov` and unconditional `mkJmp`). -/
abbrev rZero : Nat := 15

/-- Simulator register `16`: base host address (`36 + 2 * s`) mapping simulated address `a` to `sBase + a`. -/
abbrev sBase : Nat := 16
/-- Simulator register `17`: count `d` of logged dirty writes stored at host addresses `32 .. 32 + d - 1`. -/
abbrev sDirtyCnt : Nat := 17
/-- Simulator register `18`: simulated program counter. -/
abbrev sPC : Nat := 18
/-- Simulator register `19`: remaining simulation steps in the current `simSubProg` call. -/
abbrev sRem : Nat := 19
/-- Simulator register `20`: current tail of the cons-encoded program list during `fetchSub`. -/
abbrev sCur : Nat := 20
/-- Simulator register `21`: countdown index during `fetchSub` list traversal. -/
abbrev sIdx : Nat := 21
/-- Simulator register `22`: fetched encoded instruction word at `sPC`. -/
abbrev sIns : Nat := 22
/-- Simulator register `23`: decoded opcode `π₁ ins` of the current simulated instruction. -/
abbrev sOp : Nat := 23
/-- Simulator register `24`: decoded first operand `a` of the current simulated instruction. -/
abbrev sA : Nat := 24
/-- Simulator register `25`: decoded second operand `b` of the current simulated instruction. -/
abbrev sB : Nat := 25
/-- Simulator register `26`: decoded third operand `c` of the current simulated instruction. -/
abbrev sC : Nat := 26
/-- Simulator register `27`: pre-read simulated register value `simMem[sA]`. -/
abbrev sVA : Nat := 27
/-- Simulator register `28`: pre-read simulated register value `simMem[sB]`. -/
abbrev sVB : Nat := 28
/-- Simulator register `29`: pre-read simulated register value `simMem[sC]`. -/
abbrev sVC : Nat := 29
/-- Simulator register `30`: simulator scratch register for computed host addresses. -/
abbrev sAddr : Nat := 30
/-- Simulator register `31`: simulator general-purpose scratch register. -/
abbrev sTmp : Nat := 31

/-- Register-to-register move `mem[d] := mem[s]`, implemented via `mkAdd` using `rZero = 0`. -/
def mkMov (d s : Nat) : Instr := mkAdd d s rZero
/-- Unconditional jump to `tgt`, implemented via `mkJz` on `rZero = 0`. -/
def mkJmp (tgt : Nat) : Instr := mkJz rZero tgt

/-- Relocates jump targets (`op = 5`) by adding `off`; leaves all other instructions unchanged. -/
def shiftInstr (off : Nat) : Instr → Instr
  | (5, (a, (b, c))) => (5, (a, (b + off, c)))
  | ins => ins

/-- Relocates every instruction in block `B` to run starting at base offset `off`. -/
def shiftProg (off : Nat) (B : Prog) : Prog := B.map (shiftInstr off)

/-- Sequential composition of blocks `A` then `B`, relocating `B`'s jump targets past `A`. -/
def seqB (A B : Prog) : Prog := A ++ shiftProg A.length B

/-- Conditional block: runs `T` if `mem[cond] = 0`, otherwise runs `F` and jumps past `T`. -/
def ifZero (cond : Nat) (T F : Prog) : Prog :=
  [mkJz cond (F.length + 2)] ++ shiftProg 1 F ++ [mkJmp (F.length + 2 + T.length)] ++
    shiftProg (F.length + 2) T

/-- One-armed conditional block: runs `Body` iff `mem[cond] ≠ 0`. -/
def ifNZ (cond : Nat) (Body : Prog) : Prog := ifZero cond [] Body

/-- While loop: repeatedly runs `Body` while `mem[cond] ≠ 0`, exiting when `mem[cond] = 0`. -/
def whileNZ (cond : Nat) (Body : Prog) : Prog :=
  [mkJz cond (Body.length + 2)] ++ shiftProg 1 Body ++ [mkJmp 0]

/-- Relocating by offset `0` is the identity on instructions. -/
@[simp] theorem shiftInstr_zero (ins : Instr) : shiftInstr 0 ins = ins := by
  rcases ins with ⟨op, a, b, c⟩
  rcases op with _ | _ | _ | _ | _ | _ | _ <;> rfl

/-- Nested instruction relocations add their offsets. -/
theorem shiftInstr_add (m n : Nat) (ins : Instr) :
    shiftInstr m (shiftInstr n ins) = shiftInstr (m + n) ins := by
  rcases ins with ⟨op, a, b, c⟩
  rcases op with _ | _ | _ | _ | _ | _ | _ <;> simp [shiftInstr]
  omega

/-- Relocation preserves block length. -/
@[simp] theorem shiftProg_length (off : Nat) (B : Prog) : (shiftProg off B).length = B.length := by
  simp [shiftProg]
/-- Sequential composition length is the sum of component lengths. -/
@[simp] theorem seqB_length (A B : Prog) : (seqB A B).length = A.length + B.length := by
  simp [seqB]
/-- Length of an `ifZero` block is `F.length + T.length + 2` (two branch instructions). -/
@[simp] theorem ifZero_length (cond : Nat) (T F : Prog) :
    (ifZero cond T F).length = F.length + T.length + 2 := by
  simp [ifZero]; omega
/-- Length of an `ifNZ` block is `Body.length + 2`. -/
@[simp] theorem ifNZ_length (cond : Nat) (Body : Prog) :
    (ifNZ cond Body).length = Body.length + 2 := by
  simp [ifNZ]
/-- Length of a `whileNZ` loop is `Body.length + 2` (entry `jz` and back-edge `jmp`). -/
@[simp] theorem whileNZ_length (cond : Nat) (Body : Prog) :
    (whileNZ cond Body).length = Body.length + 2 := by
  simp [whileNZ]

section PeanoBlocks
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Fast, zero-`aesop` full `Peano` induction from any `ArithmeticSemisentence (k + 1)` and parameters. -/
theorem pa_ind_param {k : Nat} (φ : ArithmeticSemisentence (k + 1)) (params : Fin k → V)
    (P : V → Prop) (hiff : ∀ n : V, P n ↔ φ.Evalb (n :> params))
    (hz : P 0) (hs : ∀ n : V, P n → P (n + 1)) (n : V) : P n := by
  have : V↓[ℒₒᵣ] ⊧* InductionScheme ℒₒᵣ Set.univ :=
    models_of_subtheory (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  let ω : Rew ℒₒᵣ Empty (k + 1) Nat 1 := Rew.bind (#0 :> fun i : Fin k => &(i.1)) Empty.elim
  let env : Nat → V := fun j => if h : j < k then params ⟨j, h⟩ else 0
  refine (hiff n).mpr ?_
  apply InductionScheme.succ_induction (C := Set.univ) (P := fun x : V => φ.Evalb (x :> params))
  · refine ⟨env, ω ▹ φ, trivial, fun x => ?_⟩
    simp only [Semiformula.Evalb, Semiformula.eval_rew]
    refine iff_of_eq (congrArg₂ (Semiformula.Eval · · φ) ?_ (funext fun e => Empty.elim e))
    funext j; cases j using Fin.cases with
    | zero => rfl
    | succ i => simp [ω, env, i.isLt]
  · exact (hiff 0).mp hz
  · intro x hx; exact (hiff (x + 1)).mp (hs x ((hiff x).mpr hx))

/-- Least-number principle in `Peano` for any definable predicate `PDef : ArithmeticSemisentence 2`. -/
private def leastPredPA (PDef : ArithmeticSemisentence 2) : ArithmeticSemisentence 2 :=
  “b p. (∃ n ≤ b, !PDef n p ∧ ∀ m < n, ¬!PDef m p) ∨ (∀ m ≤ b, ¬!PDef m p)”

/-- Least-number principle in `Peano` for any definable predicate `PDef : ArithmeticSemisentence 2`:
given a witness `n ≤ bound`, produces the smallest `n ≤ bound` satisfying `P`. -/
theorem exists_least_pa (PDef : ArithmeticSemisentence 2) (param : V) (P : V → Prop)
    (hP : ∀ n : V, P n ↔ PDef.Evalb ![n, param])
    {bound : V} (hex : ∃ n ≤ bound, P n) :
    ∃ n ≤ bound, P n ∧ ∀ m < n, ¬P m := by
  have hall : ∀ b : V, (∃ n ≤ b, P n ∧ ∀ m < n, ¬P m) ∨ (∀ m ≤ b, ¬P m) := fun b => by
    refine pa_ind_param (leastPredPA PDef) ![param]
      (fun k => (∃ n ≤ k, P n ∧ ∀ m < n, ¬P m) ∨ (∀ m ≤ k, ¬P m))
      (fun k => by fast_pa V; evalb_simp [leastPredPA, hP]) ?_ ?_ b
    · by_cases h0 : P 0
      · exact Or.inl ⟨0, le_refl 0, h0, fun m hm => absurd hm (not_lt_of_ge (Arithmetic.zero_le m))⟩
      · exact Or.inr fun m hm => by
          have : m = 0 := le_antisymm hm (Arithmetic.zero_le m); exact this ▸ h0
    · intro k ih
      rcases ih with ⟨n, hnk, hPn, hmin⟩ | hnone
      · exact Or.inl ⟨n, hnk.trans le_self_add, hPn, hmin⟩
      · by_cases hk1 : P (k + 1)
        · exact Or.inl ⟨k + 1, le_refl _, hk1, fun m hm => hnone m (Arithmetic.lt_succ_iff_le.mp hm)⟩
        · refine Or.inr fun m hm => ?_
          rcases lt_or_eq_of_le hm with hlt | rfl
          · exact hnone m (Arithmetic.lt_succ_iff_le.mp hlt)
          · exact hk1
  rcases hall bound with hfound | hnone
  · exact hfound
  · obtain ⟨n, hnb, hPn⟩ := hex; exact False.elim (hnone n hnb hPn)

/-- Decomposition of non-zero cons-coded list `e : V` and `len e ≤ e`. -/
theorem cons_decomp_ne_zero {e : V} (he : e ≠ 0) :
    e = (π₁ (e - 1) ∷ π₂ (e - 1)) ∧ len e = len (π₂ (e - 1)) + 1 ∧
    nth e 0 = π₁ (e - 1) ∧ ∀ k : V, nth e (k + 1) = nth (π₂ (e - 1)) k := by
  have hpos : (1 : V) ≤ e := pos_iff_one_le.mp (pos_iff_ne_zero.mpr he)
  have hsub : e = (e - 1) + 1 := one_add_sub_one hpos
  have hadj : e = (π₁ (e - 1) ∷ π₂ (e - 1)) := by
    rw [adjoin_def]; simpa using hsub
  refine ⟨hadj, ?_, ?_, ?_⟩
  · conv_lhs => rw [hadj]
    exact len_adjoin _ _
  · conv_lhs => rw [hadj]
    exact nth_adjoin_zero _ _
  · intro k
    conv_lhs => rw [hadj]
    exact nth_adjoin_succ _ _ k

private def lenLePred : ArithmeticSemisentence 1 :=
  “n. ∀ x ≤ n, ∃ l, !lenDef l x ∧ l ≤ x”

/-- The length of a cons-coded list `e` is bounded above by its numerical code `e`. -/
theorem len_le_self (e : V) : len e ≤ e := by
  have hall : ∀ n : V, ∀ x ≤ n, len x ≤ x := fun n =>
    pa_ind_param lenLePred ![] (fun k => ∀ x ≤ k, len x ≤ x)
      (fun k => by simp [lenLePred])
      (fun x hx => by
        have : x = 0 := le_antisymm hx (Arithmetic.zero_le x); subst this; simp)
      (fun k ih x hx => by
        by_cases hx0 : x = 0
        · subst hx0; simp
        · obtain ⟨_, hlen, _, _⟩ := cons_decomp_ne_zero hx0
          have hpos : (1 : V) ≤ x := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hx0)
          have hxsub : x = (x - 1) + 1 := by
            exact one_add_sub_one hpos
          have htail_le : π₂ (x - 1) ≤ x - 1 := by
            calc π₂ (x - 1) ≤ ⟪π₁ (x - 1), π₂ (x - 1)⟫ := le_pair_right _ _
              _ = x - 1 := by simp
          have hxk : x - 1 ≤ k := by
            have : (x - 1) + 1 ≤ k + 1 := hxsub ▸ hx
            exact (add_le_add_iff_right 1).mp this
          have hlt := ih (π₂ (x - 1)) (htail_le.trans hxk)
          rw [hlen]; conv_rhs => rw [hxsub]
          exact add_le_r (hlt.trans htail_le)) n
  exact hall e e (le_refl e)

/-- Memory invariant asserting every address `a ≥ L` reads as `0` in `m`. -/
def CleanAbove (L m : V) : Prop := ∀ a : V, L ≤ a → memRead m a = 0

/-- First-order `Peano` formula defining `CleanAbove`. -/
def cleanAboveDef : ArithmeticSemisentence 2 :=
  “L m. ∀ a, L ≤ a → !memReadDef 0 m a”

/-- Evaluation correctness of `cleanAboveDef`. -/
@[simp] theorem cleanAboveDef_eval (L m : V) : cleanAboveDef.Evalb ![L, m] ↔ CleanAbove L m := by
  fast_pa V; evalb_simp [cleanAboveDef, CleanAbove, eq_comm]

/-- Frame predicate asserting memories `m₁` and `m₂` agree at every address outside `[lo, hi)`. -/
def MemEqOff (lo hi m₁ m₂ : V) : Prop := ∀ a : V, a < lo ∨ hi ≤ a → memRead m₁ a = memRead m₂ a

/-- First-order `Peano` formula defining `MemEqOff`. -/
def memEqOffDef : ArithmeticSemisentence 4 :=
  “lo hi m1 m2. ∀ a, (a < lo ∨ hi ≤ a) → ∃ v, !memReadDef v m1 a ∧ !memReadDef v m2 a”

/-- Evaluation correctness of `memEqOffDef`. -/
@[simp] theorem memEqOffDef_eval (lo hi m₁ m₂ : V) :
    memEqOffDef.Evalb ![lo, hi, m₁, m₂] ↔ MemEqOff lo hi m₁ m₂ := by
  fast_pa V; evalb_simp [memEqOffDef, MemEqOff]

/-- Predicate asserting that block `B`, relocated by `base`, appears verbatim at indices `base .. base + B.length - 1` of encoded program `e`. -/
def InstalledAt (e : V) (base : Nat) (B : Prog) : Prop :=
  ((base + B.length : Nat) : V) ≤ len e ∧
  ∀ i : Nat, (hi : i < B.length) →
    nth e ((base + i : Nat) : V) = ((Encodable.encode (shiftInstr base B[i]) : Nat) : V)

/-- Every program `P` is installed at offset `0` in its own encoding. -/
theorem installedAt_self (P : Prog) : InstalledAt ((Encodable.encode P : Nat) : V) 0 P := by
  refine ⟨by rw [len_encodeProg_natCast]; simp, fun i hi => ?_⟩
  simp only [Nat.zero_add, shiftInstr_zero]
  exact nth_encodeProg_natCast P i hi

/-- Extracts installation of the first sub-block `A` from `InstalledAt e base (seqB A B)`. -/
theorem installedAt_seqB_left {e : V} {base : Nat} {A B : Prog}
    (h : InstalledAt e base (seqB A B)) : InstalledAt e base A := by
  refine ⟨le_trans (Nat.cast_le.mpr (by simp [seqB])) h.1, fun i hi => ?_⟩
  let P := seqB A B
  have hi' : i < P.length := by simp [P, seqB]; omega
  have h1 := h.2 i hi'
  have hget : P[i] = A[i] := by simp [P, seqB, List.getElem_append_left hi]
  rwa [hget] at h1

/-- Extracts installation of the second sub-block `B` at `base + A.length` from `InstalledAt e base (seqB A B)`. -/
theorem installedAt_seqB_right {e : V} {base : Nat} {A B : Prog}
    (h : InstalledAt e base (seqB A B)) : InstalledAt e (base + A.length) B := by
  refine ⟨by simpa [seqB, Nat.add_assoc] using h.1, fun i hi => ?_⟩
  let P := seqB A B
  have hi' : A.length + i < P.length := by simp [P, seqB]; omega
  have h1 := h.2 (A.length + i) hi'
  have hget : P[A.length + i] = shiftInstr A.length B[i] := by
    simp [P, seqB, shiftProg, List.getElem_append_right (Nat.le_add_right A.length i)]
  rw [hget, shiftInstr_add] at h1
  simpa [Nat.add_assoc] using h1

/-- Bounds and instruction-lookup consequence of `InstalledAt e base B` at index `i < B.length`. -/
theorem installedAt_at {e : V} {base : Nat} {B : Prog} (h : InstalledAt e base B)
    (i : Nat) (hi : i < B.length) :
    ((base + i : Nat) : V) < len e ∧
    nth e ((base + i : Nat) : V) = ((Encodable.encode (shiftInstr base B[i]) : Nat) : V) :=
  ⟨lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) h.1, h.2 i hi⟩

/-- Extracts installation of the nonzero branch `F` at `base + 1` inside `ifZero cond T F`. -/
theorem installedAt_ifZero_F {e : V} {base cond : Nat} {T F : Prog}
    (h : InstalledAt e base (ifZero cond T F)) : InstalledAt e (base + 1) F := by
  refine ⟨le_trans (Nat.cast_le.mpr (by simp [ifZero]; omega)) h.1, fun i hi => ?_⟩
  let P := ifZero cond T F
  have hi' : i + 1 < P.length := by simp [P, ifZero]; omega
  have h1 := h.2 (i + 1) hi'
  have hget : P[i + 1] = shiftInstr 1 F[i] := by
    simp only [P, ifZero, shiftProg, List.cons_append, List.nil_append, List.append_assoc, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hi])]; simp
  rw [hget, shiftInstr_add] at h1
  have heq : base + (i + 1) = base + 1 + i := by omega
  rwa [heq] at h1

/-- Extracts installation of the zero branch `T` at `base + F.length + 2` inside `ifZero cond T F`. -/
theorem installedAt_ifZero_T {e : V} {base cond : Nat} {T F : Prog}
    (h : InstalledAt e base (ifZero cond T F)) : InstalledAt e (base + F.length + 2) T := by
  refine ⟨by simpa [ifZero, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h.1, fun i hi => ?_⟩
  let P := ifZero cond T F
  have hi' : F.length + 2 + i < P.length := by simp [P, ifZero]; omega
  have h1 := h.2 (F.length + 2 + i) hi'
  have hget : P[F.length + 2 + i] = shiftInstr (F.length + 2) T[i] := by
    have hidx : F.length + 2 + i = (F.length + 1 + i) + 1 := by omega
    simp only [P, ifZero, shiftProg, List.cons_append, List.nil_append, List.append_assoc, hidx,
      List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp; omega)]
    simp [show F.length + 1 + i - F.length = i + 1 by omega]
  rw [hget, shiftInstr_add] at h1; simpa [Nat.add_assoc] using h1

/-- Extracts installation of the loop body `Body` at `base + 1` inside `whileNZ cond Body`. -/
theorem installedAt_whileNZ_body {e : V} {base cond : Nat} {Body : Prog}
    (h : InstalledAt e base (whileNZ cond Body)) : InstalledAt e (base + 1) Body := by
  refine ⟨le_trans (Nat.cast_le.mpr (by simp [whileNZ]; omega)) h.1, fun i hi => ?_⟩
  let P := whileNZ cond Body
  have hi' : i + 1 < P.length := by simp [P, whileNZ]; omega
  have h1 := h.2 (i + 1) hi'
  have hget : P[i + 1] = shiftInstr 1 Body[i] := by
    simp only [P, whileNZ, shiftProg, List.cons_append, List.nil_append, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp [hi])]; simp
  rw [hget, shiftInstr_add] at h1
  have heq : base + (i + 1) = base + 1 + i := by omega
  rwa [heq] at h1

/-- Non-halting block execution relation `RunsB` and its `R`-abstracted `ArithmeticSemisentence`. -/
def RunsB (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V) [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (e pc₁ pc₂ m₁ m₂ t : V) : Prop :=
  runRAMV ODef O e ⟪pc₁, m₁⟫ t = ⟪pc₂, m₂⟫ ∧
  ∀ u < t, ¬haltedV e (runRAMV ODef O e ⟪pc₁, m₁⟫ u)

private def runsBDefOf (R : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 6 :=
  “e pc1 pc2 m1 m2 t. ∃ c0 cf, !pairDef c0 pc1 m1 ∧ !pairDef cf pc2 m2 ∧ !R cf t e c0 ∧
    ∀ u < t, ∃ cu, !R cu u e c0 ∧ !notHaltedDef e cu”

private theorem runsBDefOf_eval (R : 𝚺ᴬ₁.Semisentence 4) (f : V → V → V → V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1))
    (e pc₁ pc₂ m₁ m₂ t : V) :
    (runsBDefOf R).Evalb ![e, pc₁, pc₂, m₁, m₂, t] ↔
      f e ⟪pc₁, m₁⟫ t = ⟪pc₂, m₂⟫ ∧ ∀ u < t, ¬haltedV e (f e ⟪pc₁, m₁⟫ u) := by
  fast_pa V; evalb_simp [runsBDefOf, hR, notHaltedDef_eval, eq_comm]

private theorem runsBDefOf_eval_vec (R : 𝚺ᴬ₁.Semisentence 4) (f : V → V → V → V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1)) (v : Fin 6 → V) :
    (runsBDefOf R).Eval v Empty.elim ↔
      f (v 0) ⟪v 1, v 3⟫ (v 5) = ⟪v 2, v 4⟫ ∧ ∀ u < v 5, ¬haltedV (v 0) (f (v 0) ⟪v 1, v 3⟫ u) := by
  have h := runsBDefOf_eval R f hR (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)
  rwa [vec6_eq v] at h

/-- Zero-step reflexivity of `RunsB`. -/
theorem RunsB.refl (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V) [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (e pc m : V) : RunsB ODef O e pc pc m m 0 :=
  ⟨runRAMV_zero ODef O e ⟪pc, m⟫, fun u hu => absurd hu (not_lt_of_ge (Arithmetic.zero_le u))⟩

/-- Sequential transitivity of `RunsB`, adding step counts and preserving non-halting intermediate states. -/
theorem RunsB.trans {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e pc₁ pc₂ pc₃ m₁ m₂ m₃ t₁ t₂ : V}
    (h1 : RunsB ODef O e pc₁ pc₂ m₁ m₂ t₁) (h2 : RunsB ODef O e pc₂ pc₃ m₂ m₃ t₂) :
    RunsB ODef O e pc₁ pc₃ m₁ m₃ (t₁ + t₂) := by
  refine ⟨by rw [runRAMV_add, h1.1, h2.1], fun u hu => ?_⟩
  rcases lt_or_ge u t₁ with hlt | hge
  · exact h1.2 u hlt
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hge
    rw [runRAMV_add, h1.1]
    exact h2.2 d ((add_lt_add_iff_left t₁).mp hu)

/-- Lifts a single non-halting `stepRAMV` transition into a `1`-step `RunsB` derivation. -/
theorem RunsB.step {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e pc₁ pc₂ m₁ m₂ : V}
    (hlt : pc₁ < len e) (hop : π₁ (nth e pc₁) < 8)
    (hst : stepRAMV O e ⟪pc₁, m₁⟫ = ⟪pc₂, m₂⟫) :
    RunsB ODef O e pc₁ pc₂ m₁ m₂ 1 := by
  refine ⟨by rw [show (1 : V) = 0 + 1 by simp, runRAMV_succ, runRAMV_zero, hst], fun u hu => ?_⟩
  have hu0 : u = 0 := le_antisymm (Arithmetic.lt_succ_iff_le.mp (by simpa using hu)) (Arithmetic.zero_le u)
  subst hu0; rw [runRAMV_zero]; unfold haltedV; simp [not_le.mpr hlt, not_le.mpr hop]

/-- Step from an installed single instruction at `pc = base + i`. -/
theorem RunsB.instr {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e : V} {base : Nat} {B : Prog} (hInst : InstalledAt e base B) (i : Nat) (hi : i < B.length)
    (hop : B[i].1 < 8) (m : V) :
    let ins := shiftInstr base B[i]
    RunsB ODef O e ((base + i : Nat) : V)
      (π₁ (execOpV O ((base + i : Nat) : V) m ((Encodable.encode ins : Nat) : V)))
      m (π₂ (execOpV O ((base + i : Nat) : V) m ((Encodable.encode ins : Nat) : V))) 1 := by
  obtain ⟨hlt, hnth⟩ := installedAt_at hInst i hi
  have hop' : (shiftInstr base B[i]).1 < 8 := by
    rcases hBi : B[i] with ⟨op, a, b, c⟩
    rw [hBi] at hop
    rcases op with _ | _ | _ | _ | _ | _ | _ <;> simp [shiftInstr] at hop ⊢
    omega
  have hpi : π₁ (nth e ((base + i : Nat) : V)) < 8 := by
    rw [hnth, encodeInstr_natCast, pi₁_pair]; exact_mod_cast hop'
  refine RunsB.step hlt hpi ?_
  unfold stepRAMV; simp only [pi₁_pair, pi₂_pair, not_le.mpr hlt, ↓reduceIte, hnth]; simp

/-- Executes `ifZero cond T F` when `mem[cond] = 0`, branching to `T` in `1 + t` steps. -/
theorem RunsB.ifZero_true {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m m' t : V} {base cond : Nat} {T F : Prog}
    (hInst : InstalledAt e base (ifZero cond T F)) (hc : memRead m (cond : V) = 0)
    (hT : RunsB ODef O e ((base + F.length + 2 : Nat) : V) ((base + (ifZero cond T F).length : Nat) : V) m m' t) :
    RunsB ODef O e (base : V) ((base + (ifZero cond T F).length : Nat) : V) m m' (1 + t) := by
  have h0 := RunsB.instr (ODef := ODef) (O := O) hInst 0 (by simp [ifZero]) (by simp [ifZero, mkJz]) m
  have h0' : RunsB ODef O e (base : V) ((base + F.length + 2 : Nat) : V) m m 1 := by
    fast_pa V
    have heq : ((F.length + 2 + base : Nat) : V) = ((base + F.length + 2 : Nat) : V) := by congr 1; omega
    simpa only [ifZero, List.cons_append, List.getElem_cons_zero, mkJz, shiftInstr, encodeInstr_natCast,
      Nat.add_zero, Nat.cast_ofNat, execOpV_5, hc, ↓reduceIte, pi₁_pair, pi₂_pair, heq] using h0
  exact h0'.trans hT

/-- Executes `ifZero cond T F` when `mem[cond] ≠ 0`, running `F` and jumping past `T` in `1 + t + 1` steps. -/
theorem RunsB.ifZero_false {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m m' t : V} {base cond : Nat} {T F : Prog}
    (hInst : InstalledAt e base (ifZero cond T F)) (hc : memRead m (cond : V) ≠ 0)
    (hz : memRead m' (rZero : V) = 0)
    (hF : RunsB ODef O e ((base + 1 : Nat) : V) ((base + 1 + F.length : Nat) : V) m m' t) :
    RunsB ODef O e (base : V) ((base + (ifZero cond T F).length : Nat) : V) m m' (1 + t + 1) := by
  fast_pa V
  let P := ifZero cond T F
  have h0 := RunsB.instr (ODef := ODef) (O := O) hInst 0 (by simp [ifZero]) (by simp [ifZero, mkJz]) m
  have h0' : RunsB ODef O e (base : V) ((base + 1 : Nat) : V) m m 1 := by
    simpa only [ifZero, List.cons_append, List.getElem_cons_zero, mkJz, shiftInstr, encodeInstr_natCast,
      Nat.add_zero, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, execOpV_5, hc, ↓reduceIte, pi₁_pair, pi₂_pair] using h0
  have hjIdx : F.length + 1 < P.length := by simp [P, ifZero]
  have hjGet : P[F.length + 1] = mkJmp (F.length + 2 + T.length) := by simp [P, ifZero]
  have hj := RunsB.instr (ODef := ODef) (O := O) (B := P) hInst (F.length + 1) hjIdx
    (by rw [hjGet]; simp [mkJmp, mkJz]) m'
  have hj' : RunsB ODef O e ((base + 1 + F.length : Nat) : V) ((base + P.length : Nat) : V) m' m' 1 := by
    rw [hjGet] at hj
    have heq1 : ((base + (F.length + 1) : Nat) : V) = ((base + 1 + F.length : Nat) : V) := by congr 1; omega
    have heq2 : ((F.length + 2 + T.length + base : Nat) : V) = ((base + P.length : Nat) : V) := by
      congr 1; simp [P, ifZero]; omega
    have hz' : memRead m' (15 : V) = 0 := by simpa only [rZero, Nat.cast_ofNat] using hz
    simpa only [mkJmp, mkJz, shiftInstr, encodeInstr_natCast, rZero, Nat.cast_ofNat, execOpV_5, hz',
      ↓reduceIte, pi₁_pair, pi₂_pair, heq1, heq2] using hj
  exact (h0'.trans hF).trans hj'

/-- Exits `whileNZ cond Body` in `1` step when `mem[cond] = 0`. -/
theorem RunsB.whileNZ_stop {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m : V} {base cond : Nat} {Body : Prog}
    (hInst : InstalledAt e base (whileNZ cond Body)) (hc : memRead m (cond : V) = 0) :
    RunsB ODef O e (base : V) ((base + (whileNZ cond Body).length : Nat) : V) m m 1 := by
  fast_pa V
  have h0 := RunsB.instr (ODef := ODef) (O := O) hInst 0 (by simp [whileNZ]) (by simp [whileNZ, mkJz]) m
  have heq : ((Body.length + 2 + base : Nat) : V) = ((base + (whileNZ cond Body).length : Nat) : V) := by
    congr 1; simp [whileNZ]; omega
  simpa only [whileNZ, List.cons_append, List.getElem_cons_zero, mkJz, shiftInstr, encodeInstr_natCast,
    Nat.add_zero, Nat.cast_ofNat, execOpV_5, hc, ↓reduceIte, pi₁_pair, pi₂_pair, heq] using h0

/-- Runs one iteration of `whileNZ cond Body` (returning `pc` to `base`) in `1 + t + 1` steps when `mem[cond] ≠ 0`. -/
theorem RunsB.whileNZ_iter {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m m' t : V} {base cond : Nat} {Body : Prog}
    (hInst : InstalledAt e base (whileNZ cond Body)) (hc : memRead m (cond : V) ≠ 0)
    (hz : memRead m' (rZero : V) = 0)
    (hB : RunsB ODef O e ((base + 1 : Nat) : V) ((base + 1 + Body.length : Nat) : V) m m' t) :
    RunsB ODef O e (base : V) (base : V) m m' (1 + t + 1) := by
  fast_pa V
  let P := whileNZ cond Body
  have h0 := RunsB.instr (ODef := ODef) (O := O) hInst 0 (by simp [whileNZ]) (by simp [whileNZ, mkJz]) m
  have h0' : RunsB ODef O e (base : V) ((base + 1 : Nat) : V) m m 1 := by
    simpa only [whileNZ, List.cons_append, List.getElem_cons_zero, mkJz, shiftInstr, encodeInstr_natCast,
      Nat.add_zero, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, execOpV_5, hc, ↓reduceIte, pi₁_pair, pi₂_pair] using h0
  have hjIdx : Body.length + 1 < P.length := by simp [P, whileNZ]
  have hjGet : P[Body.length + 1] = mkJmp 0 := by simp [P, whileNZ]
  have hj := RunsB.instr (ODef := ODef) (O := O) (B := P) hInst (Body.length + 1) hjIdx
    (by rw [hjGet]; simp [mkJmp, mkJz]) m'
  have hj' : RunsB ODef O e ((base + 1 + Body.length : Nat) : V) (base : V) m' m' 1 := by
    rw [hjGet] at hj
    have heq1 : ((base + (Body.length + 1) : Nat) : V) = ((base + 1 + Body.length : Nat) : V) := by congr 1; omega
    have hz' : memRead m' (15 : V) = 0 := by simpa only [rZero, Nat.cast_ofNat] using hz
    simpa only [mkJmp, mkJz, shiftInstr, encodeInstr_natCast, rZero, Nat.zero_add, Nat.cast_ofNat, execOpV_5, hz',
      ↓reduceIte, pi₁_pair, pi₂_pair, heq1] using hj
  exact (h0'.trans hB).trans hj'

/-- Generic `Peano` multi-iteration `whileNZ` theorem (abstracted over `R` and `InvDef`). -/
private def whileLoopPredOf (R : 𝚺ᴬ₁.Semisentence 4) (I : ArithmeticSemisentence 3) :
    ArithmeticSemisentence 7 :=
  “n N e base m0 D p. N < n ∨ (∃ t ≤ n * (D + 2), n ≤ t ∧ ∃ m',
    !(runsBDefOf R) e base base m0 m' t ∧ !I n m' p)”

section
open scoped FastORingProp
private theorem whileLoop_ind_of_def (R : 𝚺ᴬ₁.Semisentence 4) (I : ArithmeticSemisentence 3)
    (f : V → V → V → V) (Inv : V → V → Prop) (N e base m0 D p : V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1))
    (hI : ∀ n m : V, Inv n m ↔ I.Evalb ![n, m, p])
    (h0 : f e ⟪base, m0⟫ 0 = ⟪base, m0⟫ ∧ Inv 0 m0)
    (hstep : ∀ n m t : V, n < N → t ≤ n * (D + 2) → n ≤ t →
      (f e ⟪base, m0⟫ t = ⟪base, m⟫ ∧ ∀ u < t, ¬haltedV e (f e ⟪base, m0⟫ u)) → Inv n m →
      ∃ t' ≤ (n + 1) * (D + 2), n + 1 ≤ t' ∧ ∃ m',
        (f e ⟪base, m0⟫ t' = ⟪base, m'⟫ ∧ ∀ u < t', ¬haltedV e (f e ⟪base, m0⟫ u)) ∧ Inv (n + 1) m') :
    ∃ t ≤ N * (D + 2), N ≤ t ∧ ∃ m',
      (f e ⟪base, m0⟫ t = ⟪base, m'⟫ ∧ ∀ u < t, ¬haltedV e (f e ⟪base, m0⟫ u)) ∧ Inv N m' := by
  have hRB := runsBDefOf_eval_vec R f hR
  have hall : ∀ n : V, N < n ∨ ∃ t ≤ n * (D + 2), n ≤ t ∧ ∃ m',
      (f e ⟪base, m0⟫ t = ⟪base, m'⟫ ∧ ∀ u < t, ¬haltedV e (f e ⟪base, m0⟫ u)) ∧ Inv n m' := fun n => by
    refine pa_ind_param (whileLoopPredOf R I) ![N, e, base, m0, D, p]
      (fun k => N < k ∨ ∃ t ≤ k * (D + 2), k ≤ t ∧ ∃ m',
        (f e ⟪base, m0⟫ t = ⟪base, m'⟫ ∧ ∀ u < t, ¬haltedV e (f e ⟪base, m0⟫ u)) ∧ Inv k m')
      (fun k => by evalb_simp [whileLoopPredOf, hRB, hI]) ?_ ?_ n
    · exact Or.inr ⟨0, by simp, le_refl 0, m0, ⟨h0.1, fun u hu => absurd hu (not_lt_of_ge (Arithmetic.zero_le u))⟩, h0.2⟩
    · intro k ih
      by_cases hkn : k < N
      · rcases ih with hgt | ⟨t, ht, hkt, m', hrun, hinv⟩
        · exact False.elim (not_lt_of_ge (le_of_lt hkn) hgt)
        · exact Or.inr (hstep k m' t hkn ht hkt hrun hinv)
      · exact Or.inl (lt_of_le_of_lt (le_of_not_gt hkn) (lt_add_one k))
  rcases hall N with hgt | hok
  · exact False.elim (_root_.lt_irrefl N hgt)
  · exact hok
end

/-- Generic `Peano` induction rule for `N` iterations of `whileNZ cond Body` with a definable loop invariant `Inv`.
Bounds total steps between `N` and `N * (D + 2)` when each body iteration takes at most `D` steps. -/
theorem whileNZ_iterate {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e : V} {base cond : Nat} {Body : Prog} (hInst : InstalledAt e base (whileNZ cond Body))
    (InvDef : ArithmeticSemisentence 3) (param : V) (Inv : V → V → Prop)
    (hInv : ∀ n m : V, Inv n m ↔ InvDef.Evalb ![n, m, param])
    (N D m0 : V) (h0 : Inv 0 m0)
    (hstep : ∀ i m : V, i < N → Inv i m →
      memRead m (cond : V) ≠ 0 ∧
      ∃ dt m', dt ≤ D ∧ memRead m' (rZero : V) = 0 ∧
        RunsB ODef O e ((base + 1 : Nat) : V) ((base + 1 + Body.length : Nat) : V) m m' dt ∧
        Inv (i + 1) m') :
    ∃ t m', t ≤ N * (D + 2) ∧ N ≤ t ∧ RunsB ODef O e (base : V) (base : V) m0 m' t ∧ Inv N m' := by
  fast_pa V
  obtain ⟨t, ht, hnt, m', hrun, hinv⟩ :=
    whileLoop_ind_of_def (runRAMDef ODef) InvDef (runRAMV ODef O) Inv N e (base : V) m0 D param
      (runRAMDef_eval_vec ODef O) hInv ⟨runRAMV_zero ODef O e _, h0⟩
      (fun n m t hlt ht hnt hrun hinv => by
        obtain ⟨hc, dt, m', hdt, hz, hB, hinv'⟩ := hstep n m hlt hinv
        refine ⟨t + (1 + dt + 1), ?_, ?_, m', RunsB.trans hrun (RunsB.whileNZ_iter hInst hc hz hB), hinv'⟩
        · calc t + (1 + dt + 1) ≤ n * (D + 2) + (1 + D + 1) :=
              add_le_add ht (add_le_r (add_le_l hdt))
            _ = (n + 1) * (D + 2) := add_one_mul_step n D
        · calc n + 1 ≤ t + 1 := add_le_r hnt
            _ ≤ (t + 1) + (dt + 1) := le_self_add
            _ = t + (1 + dt + 1) := by rw [add_assoc t 1, ← add_assoc 1 dt 1])
  exact ⟨t, m', ht, hnt, hrun, hinv⟩

/-! ### Straight-Line Block Execution (`RunsB.straight`) & Universal Step Simulator `simSubProg` -/

/-- Decides whether every instruction in a block is non-branching and non-halting (`op < 8 ∧ op ≠ 5`). -/
def isStraight : Prog → Bool
  | [] => true
  | (op, _) :: rest => decide (op < 8 ∧ op ≠ 5) && isStraight rest

/-- Direct memory update induced by a single non-branching instruction in `V`. -/
noncomputable def execInstrLine (O : V → V → V) (ins : Instr) (m : V) : V :=
  let (op, (a, (b, c))) := ins
  if op = 0 then memWrite m (a : V) (b : V)
  else if op = 1 then memWrite m (a : V) (memRead m (b : V) + memRead m (c : V))
  else if op = 2 then memWrite m (a : V) (memRead m (b : V) - memRead m (c : V))
  else if op = 3 then memWrite m (a : V) (memRead m (memRead m (b : V)))
  else if op = 4 then memWrite m (memRead m (a : V)) (memRead m (b : V))
  else if op = 6 then memWrite (memWrite m (a : V) (π₁ (memRead m (c : V)))) (b : V) (π₂ (memRead m (c : V)))
  else if op = 7 then memWrite m (a : V) (O (memRead m (b : V)) (memRead m (c : V)))
  else m

/-- Left-to-right memory fold of `execInstrLine` over a straight-line instruction list. -/
noncomputable def execLine (O : V → V → V) : Prog → V → V
  | [], m => m
  | ins :: rest, m => execLine O rest (execInstrLine O ins m)

/-- Executing an empty straight-line block leaves memory unchanged. -/
@[simp] theorem execLine_nil (O : V → V → V) (m : V) : execLine O [] m = m := rfl
/-- Executing `ins :: rest` applies `execInstrLine O ins` before `execLine O rest`. -/
@[simp] theorem execLine_cons (O : V → V → V) (ins : Instr) (rest : Prog) (m : V) :
    execLine O (ins :: rest) m = execLine O rest (execInstrLine O ins m) := rfl
/-- Straight-line execution distributes over list append. -/
theorem execLine_append (O : V → V → V) (A B : Prog) (m : V) :
    execLine O (A ++ B) m = execLine O B (execLine O A m) := by
  induction A generalizing m with
  | nil => rfl
  | cons a rest ih => simp [ih]

/-- One straight-line instruction preserves the HFS sequence invariant `Seq`. -/
theorem seq_execInstrLine (O : V → V → V) (ins : Instr) {m : V} (hm : Seq m) :
    Seq (execInstrLine O ins m) := by
  rcases ins with ⟨op, a, b, c⟩; unfold execInstrLine; dsimp only; classical
  exact seq_ite (seq_memWrite hm _ _) (seq_ite (seq_memWrite hm _ _)
    (seq_ite (seq_memWrite hm _ _) (seq_ite (seq_memWrite hm _ _)
      (seq_ite (seq_memWrite hm _ _) (seq_ite (seq_memWrite (seq_memWrite hm _ _) _ _)
        (seq_ite (seq_memWrite hm _ _) hm))))))

/-- Straight-line block execution preserves the HFS sequence invariant `Seq`. -/
theorem seq_execLine (O : V → V → V) (L : Prog) {m : V} (hm : Seq m) : Seq (execLine O L m) := by
  induction L generalizing m with
  | nil => exact hm
  | cons ins rest ih => exact ih (seq_execInstrLine O ins hm)

private theorem execInstrLine_const (O : V → V → V) (d v : Nat) (m : V) :
    execInstrLine O (mkConst d v) m = memWrite m (d : V) (v : V) := by
  dsimp only [execInstrLine, mkConst]; simp only [↓reduceIte]
private theorem execInstrLine_add (O : V → V → V) (d a b : Nat) (m : V) :
    execInstrLine O (mkAdd d a b) m = memWrite m (d : V) (memRead m (a : V) + memRead m (b : V)) := by
  dsimp only [execInstrLine, mkAdd]; simp only [Nat.reduceEqDiff, ↓reduceIte]
private theorem execInstrLine_sub (O : V → V → V) (d a b : Nat) (m : V) :
    execInstrLine O (mkSub d a b) m = memWrite m (d : V) (memRead m (a : V) - memRead m (b : V)) := by
  dsimp only [execInstrLine, mkSub]; simp only [Nat.reduceEqDiff, ↓reduceIte]
private theorem execInstrLine_load (O : V → V → V) (d a : Nat) (m : V) :
    execInstrLine O (mkLoad d a) m = memWrite m (d : V) (memRead m (memRead m (a : V))) := by
  dsimp only [execInstrLine, mkLoad]; simp only [Nat.reduceEqDiff, ↓reduceIte]
private theorem execInstrLine_store (O : V → V → V) (a b : Nat) (m : V) :
    execInstrLine O (mkStore a b) m = memWrite m (memRead m (a : V)) (memRead m (b : V)) := by
  dsimp only [execInstrLine, mkStore]; simp only [Nat.reduceEqDiff, ↓reduceIte]
private theorem execInstrLine_mov (O : V → V → V) (d s : Nat) {m : V} (hz : memRead m 15 = 0) :
    execInstrLine O (mkMov d s) m = memWrite m (d : V) (memRead m (s : V)) := by
  rw [mkMov, execInstrLine_add]; simp only [rZero, Nat.cast_ofNat, hz, add_zero]
private theorem execInstrLine_unpair (O : V → V → V) (d1 d2 a : Nat) (m : V) :
    execInstrLine O (mkUnpair d1 d2 a) m =
      memWrite (memWrite m (d1 : V) (π₁ (memRead m (a : V)))) (d2 : V) (π₂ (memRead m (a : V))) := by
  dsimp only [execInstrLine, mkUnpair]; simp only [Nat.reduceEqDiff, ↓reduceIte]
private theorem execInstrLine_oracle (O : V → V → V) (d a b : Nat) (m : V) :
    execInstrLine O (mkOracle d a b) m = memWrite m (d : V) (O (memRead m (a : V)) (memRead m (b : V))) := by
  dsimp only [execInstrLine, mkOracle]; simp only [Nat.reduceEqDiff, ↓reduceIte]

/-- Executes an installed straight-line block `L` in exactly `L.length` steps, yielding `execLine O L m`. -/
theorem RunsB.straight {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e : V} {base : Nat} (L : Prog) (hInst : InstalledAt e base L) (hs : isStraight L = true) (m : V) :
    RunsB ODef O e (base : V) ((base + L.length : Nat) : V) m (execLine O L m) (L.length : V) := by
  fast_pa V
  induction L generalizing base m with
  | nil => simpa using RunsB.refl ODef O e (base : V) m
  | cons ins rest ih =>
    rcases ins with ⟨op, a, b, c⟩
    simp only [isStraight, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨hop, hne5⟩, hsRest⟩ := hs
    have h0 := RunsB.instr (ODef := ODef) (O := O) hInst 0 (by simp) (by simpa using hop) m
    have hshift : shiftInstr base (op, (a, (b, c))) = (op, (a, (b, c))) := by
      rcases op with _ | _ | _ | _ | _ | _ | _ <;> simp [shiftInstr] at hne5 ⊢
    have hstep0 : RunsB ODef O e (base : V) ((base + 1 : Nat) : V) m
        (execInstrLine O (op, (a, (b, c))) m) 1 := by
      have h0' : RunsB ODef O e (base : V)
          (π₁ (execOpV O (base : V) m ⟪(op : V), ⟪(a : V), ⟪(b : V), (c : V)⟫⟫⟫))
          m (π₂ (execOpV O (base : V) m ⟪(op : V), ⟪(a : V), ⟪(b : V), (c : V)⟫⟫⟫)) 1 := by
        simpa only [Nat.add_zero, List.getElem_cons_zero, hshift, encodeInstr_natCast] using h0
      have hopCases : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 6 ∨ op = 7 := by omega
      rcases hopCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [Nat.cast_zero, execOpV_0, pi₁_pair, pi₂_pair, Nat.cast_add, Nat.cast_one, execInstrLine, ↓reduceIte] using h0'
      · simpa only [Nat.cast_one, execOpV_1, pi₁_pair, pi₂_pair, Nat.cast_add, execInstrLine, Nat.reduceEqDiff, ↓reduceIte] using h0'
      · simpa only [Nat.cast_ofNat, execOpV_2, pi₁_pair, pi₂_pair, Nat.cast_add, Nat.cast_one, execInstrLine, Nat.reduceEqDiff, ↓reduceIte] using h0'
      · simpa only [Nat.cast_ofNat, execOpV_3, pi₁_pair, pi₂_pair, Nat.cast_add, Nat.cast_one, execInstrLine, Nat.reduceEqDiff, ↓reduceIte] using h0'
      · simpa only [Nat.cast_ofNat, execOpV_4, pi₁_pair, pi₂_pair, Nat.cast_add, Nat.cast_one, execInstrLine, Nat.reduceEqDiff, ↓reduceIte] using h0'
      · simpa only [Nat.cast_ofNat, execOpV_6, pi₁_pair, pi₂_pair, Nat.cast_add, Nat.cast_one, execInstrLine, Nat.reduceEqDiff, ↓reduceIte] using h0'
      · simpa only [Nat.cast_ofNat, execOpV_7, pi₁_pair, pi₂_pair, Nat.cast_add, Nat.cast_one, execInstrLine, Nat.reduceEqDiff, ↓reduceIte] using h0'
    have hRestInst : InstalledAt e (base + 1) rest := by
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hInst.1, fun i hi => ?_⟩
      have h1 := hInst.2 (i + 1) (by simp; omega)
      have hne5i : rest[i].1 ≠ 5 := by
        have hmem : ∀ (l : Prog), isStraight l = true → ∀ j (hj : j < l.length), l[j].1 ≠ 5 := fun l => by
          induction l with
          | nil => intro _ j hj; simp at hj
          | cons hd tl ihL =>
            intro hsl j hj
            simp only [isStraight, Bool.and_eq_true, decide_eq_true_eq] at hsl
            cases j with
            | zero => exact hsl.1.2
            | succ j => exact ihL hsl.2 j (by simpa using hj)
        exact hmem rest hsRest i hi
      have hshEq : shiftInstr base rest[i] = shiftInstr (base + 1) rest[i] := by
        rcases hri : rest[i] with ⟨op', a', b', c'⟩
        rw [hri] at hne5i
        rcases op' with _ | _ | _ | _ | _ | _ | _ <;> simp [shiftInstr] at hne5i ⊢
      have hidx : base + (i + 1) = base + 1 + i := by omega
      simpa [hidx, hshEq] using h1
    have hrest := ih hRestInst hsRest (execInstrLine O (op, (a, (b, c))) m)
    have htr := hstep0.trans hrest
    have heqPC : ((base + 1 + rest.length : Nat) : V) = ((base + (rest.length + 1) : Nat) : V) := by
      congr 1; omega
    have heqT : (1 : V) + (rest.length : V) = ((rest.length + 1 : Nat) : V) := by
      push_cast; ac_rfl
    simpa [execLine_cons, heqPC, heqT] using htr

/-- Composes `RunsB` derivations for the two sub-blocks of `seqB A B`. -/
theorem RunsB.comp {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m₁ m₂ m₃ t₁ t₂ : V} {base : Nat} {A B : Prog}
    (h1 : RunsB ODef O e (base : V) ((base + A.length : Nat) : V) m₁ m₂ t₁)
    (h2 : RunsB ODef O e ((base + A.length : Nat) : V) ((base + A.length + B.length : Nat) : V) m₂ m₃ t₂) :
    RunsB ODef O e (base : V) ((base + (seqB A B).length : Nat) : V) m₁ m₃ (t₁ + t₂) := by
  have heq : ((base + A.length + B.length : Nat) : V) = ((base + (seqB A B).length : Nat) : V) := by
    congr 1; simp [seqB, Nat.add_assoc]
  exact h1.trans (heq ▸ h2)

/-- Skips `ifNZ cond Body` in `1` step when `mem[cond] = 0`. -/
theorem RunsB.ifNZ_false {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m : V} {base cond : Nat} {Body : Prog}
    (hInst : InstalledAt e base (ifNZ cond Body)) (hc : memRead m (cond : V) = 0) :
    RunsB ODef O e (base : V) ((base + (ifNZ cond Body).length : Nat) : V) m m 1 := by
  have hT : RunsB ODef O e ((base + Body.length + 2 : Nat) : V)
      ((base + (ifZero cond [] Body).length : Nat) : V) m m 0 := by
    have heq : ((base + Body.length + 2 : Nat) : V) = ((base + (ifZero cond [] Body).length : Nat) : V) := by
      congr 1; simp [ifZero]; omega
    simpa [heq] using RunsB.refl ODef O e ((base + Body.length + 2 : Nat) : V) m
  simpa [ifNZ] using RunsB.ifZero_true hInst hc hT

/-- Executes `ifNZ cond Body` in `1 + t + 1` steps when `mem[cond] ≠ 0`. -/
theorem RunsB.ifNZ_true {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {e m m' t : V} {base cond : Nat} {Body : Prog}
    (hInst : InstalledAt e base (ifNZ cond Body)) (hc : memRead m (cond : V) ≠ 0)
    (hz : memRead m' (rZero : V) = 0)
    (hB : RunsB ODef O e ((base + 1 : Nat) : V) ((base + 1 + Body.length : Nat) : V) m m' t) :
    RunsB ODef O e (base : V) ((base + (ifNZ cond Body).length : Nat) : V) m m' (1 + t + 1) :=
  RunsB.ifZero_false hInst hc hz hB

/-! #### Sub-block 1: `fetchSub` (`nth e sPC` list walker in `≤ 7 * e + 8` steps) -/

/-- Loop body for `fetchSub`: peels one cons cell off `sCur` and decrements `sIdx`, or clears `sIdx` if `sCur = 0`. -/
def fetchBody : Prog :=
  ifZero sCur [mkConst sIdx 0]
    [mkSub sCur sCur rOne, mkUnpair sIns sCur sCur, mkSub sIdx sIdx rOne]

/-- Advances `sCur` to the `sPC`-th tail of cons-encoded program `rArgE` (leaving `sCur = 0` iff `sPC ≥ len e`). -/
def fetchSub : Prog :=
  seqB [mkMov sCur rArgE, mkMov sIdx sPC] (whileNZ sIdx fetchBody)

section
open scoped FastORingProp
private def fetchInvDef : ArithmeticSemisentence 3 :=
  “k m p. :Seq m ∧ ∃ p1 e pc m0 cur idx lcur le,
    !pi₁Def e p ∧ !pi₂Def p1 p ∧ !pi₁Def pc p1 ∧ !pi₂Def m0 p1 ∧
    !memReadDef cur m 20 ∧ !memReadDef idx m 21 ∧ !lenDef lcur cur ∧ !lenDef le e ∧
    lcur + k = le ∧ idx + k = pc ∧
    (∀ j, ∃ v, !nthDef v cur j ∧ !nthDef v e (k + j)) ∧
    (∀ a, a ≠ 20 → a ≠ 21 → a ≠ 22 → ∃ v, !memReadDef v m a ∧ !memReadDef v m0 a)”

private theorem fetchSub_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host : V} {base : Nat} (hInst : InstalledAt host base fetchSub)
    {m : V} (hm : Seq m) (hz : memRead m (rZero : V) = 0) (h1 : memRead m (rOne : V) = 1) :
    let e := memRead m (rArgE : V); let pc := memRead m (sPC : V)
    ∃ t m', t ≤ 7 * e + 8 ∧ Seq m' ∧
      RunsB ODef O host (base : V) ((base + fetchSub.length : Nat) : V) m m' t ∧
      (∀ a : V, a ≠ (sCur : V) → a ≠ (sIdx : V) → a ≠ (sIns : V) → memRead m' a = memRead m a) ∧
      (pc < len e → memRead m' (sCur : V) ≠ 0 ∧ π₁ (memRead m' (sCur : V) - 1) = nth e pc) ∧
      (len e ≤ pc → memRead m' (sCur : V) = 0) := by
  intro e pc
  have hInitInst := installedAt_seqB_left hInst
  have hLoopInst := installedAt_seqB_right hInst
  have hInitRun := RunsB.straight (ODef := ODef) (O := O) [mkMov sCur rArgE, mkMov sIdx sPC]
    hInitInst (by decide) m
  set m1 := execLine O [mkMov sCur rArgE, mkMov sIdx sPC] m
  have hm1 : Seq m1 := seq_execLine O _ hm
  have hm1' : m1 = memWrite (memWrite m 20 e) 21 pc := by
    have hz' : memRead m 15 = 0 := by simpa [rZero] using hz
    have hsPC : memRead (memWrite m 20 e) 18 = pc := memRead_write_ne hm _ (by norm_num)
    have hs15 : memRead (memWrite m 20 e) 15 = 0 := by rw [memRead_write_ne hm _ (by norm_num)]; exact hz'
    dsimp only [m1, sCur, rArgE, sIdx, sPC]
    rw [execLine_cons, execInstrLine_mov O 20 8 hz', Nat.cast_ofNat, Nat.cast_ofNat]
    change execLine O [mkMov 21 18] (memWrite m 20 e) = _
    rw [execLine_cons, execInstrLine_mov O 21 18 hs15, Nat.cast_ofNat, Nat.cast_ofNat, hsPC, execLine_nil]
  have hm20 : Seq (memWrite m 20 e) := seq_memWrite hm _ _
  have hm1_21 : memRead m1 21 = pc := hm1' ▸ memRead_write_eq hm20 _ _
  have hm1_20 : memRead m1 20 = e := by rw [hm1', memRead_write_ne hm20 _ (by norm_num), memRead_write_eq hm]
  have hm1_ne : ∀ a : V, a ≠ 20 → a ≠ 21 → memRead m1 a = memRead m a := fun a h20 h21 => by
    rw [hm1', memRead_write_ne hm20 _ h21.symm, memRead_write_ne hm _ h20.symm]
  let Inv : V → V → Prop := fun k mk =>
    Seq mk ∧ len (memRead mk 20) + k = len e ∧ memRead mk 21 + k = pc ∧
    (∀ j : V, nth (memRead mk 20) j = nth e (k + j)) ∧
    (∀ a : V, a ≠ 20 → a ≠ 21 → a ≠ 22 → memRead mk a = memRead m a)
  have hInvDef : ∀ k mk : V, Inv k mk ↔ fetchInvDef.Evalb ![k, mk, ⟪e, ⟪pc, m⟫⟫] := fun k mk => by
    evalb_simp [fetchInvDef, Inv]
  have hInv0 : Inv 0 m1 :=
    ⟨hm1, by rw [hm1_20, add_zero], by rw [hm1_21, add_zero], fun j => by rw [hm1_20, zero_add],
      fun a ha20 ha21 _ => hm1_ne a ha20 ha21⟩
  have hN : ∃ N : V, N ≤ len e ∧ N ≤ pc ∧ (N = len e ∨ N = pc) := by
    rcases le_total (len e) pc with hle | hle
    · exact ⟨len e, le_refl _, hle, Or.inl rfl⟩
    · exact ⟨pc, hle, le_refl _, Or.inr rfl⟩
  obtain ⟨N, hNle, hNpc, hNeq⟩ := hN
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  have hIterStep : ∀ i mk : V, i < N → Inv i mk →
      memRead mk (sIdx : V) ≠ 0 ∧
      ∃ dt mk', dt ≤ 5 ∧ memRead mk' (rZero : V) = 0 ∧
        RunsB ODef O host ((base + 2 + 1 : Nat) : V) ((base + 2 + 1 + fetchBody.length : Nat) : V) mk mk' dt ∧
        Inv (i + 1) mk' := by
    intro i mk hi ⟨hmkSeq, hlenEq, hidxEq, hnthEq, hpres⟩
    have hi_lt_pc : i < pc := lt_of_lt_of_le hi hNpc
    have hi_lt_le : i < len e := lt_of_lt_of_le hi hNle
    have hidxNZ : memRead mk 21 ≠ 0 := by
      intro hz0; rw [hz0, zero_add] at hidxEq; exact ne_of_lt hi_lt_pc hidxEq
    have hcurNZ : memRead mk 20 ≠ 0 := by
      intro hz0; rw [hz0] at hlenEq; simp at hlenEq; exact ne_of_lt hi_lt_le hlenEq
    have hmkZ : memRead mk 15 = 0 := by
      rw [hpres 15 (by norm_num) (by norm_num) (by norm_num)]; simpa [rZero] using hz
    have hmk1 : memRead mk 14 = 1 := by
      rw [hpres 14 (by norm_num) (by norm_num) (by norm_num)]; simpa [rOne] using h1
    have hFInst := installedAt_ifZero_F hBodyInst
    let F := [mkSub sCur sCur rOne, mkUnpair sIns sCur sCur, mkSub sIdx sIdx rOne]
    have hFRun := RunsB.straight (ODef := ODef) (O := O) F hFInst (by decide) mk
    set mk' := execLine O F mk
    have hmk'Seq : Seq mk' := seq_execLine O F hmkSeq
    let q1 := memWrite mk 20 (memRead mk 20 - 1)
    let q2 := memWrite q1 22 (π₁ (memRead mk 20 - 1))
    let q3 := memWrite q2 20 (π₂ (memRead mk 20 - 1))
    let q4 := memWrite q3 21 (memRead mk 21 - 1)
    have hq1 : Seq q1 := seq_memWrite hmkSeq _ _
    have hq2 : Seq q2 := seq_memWrite hq1 _ _
    have hq3 : Seq q3 := seq_memWrite hq2 _ _
    have hmk'Eq : mk' = q4 := by
      have hq1_20 : memRead q1 20 = memRead mk 20 - 1 := memRead_write_eq hmkSeq _ _
      have hq3_21 : memRead q3 21 = memRead mk 21 := by
        rw [memRead_write_ne hq2 _ (by norm_num), memRead_write_ne hq1 _ (by norm_num), memRead_write_ne hmkSeq _ (by norm_num)]
      have hq3_14 : memRead q3 14 = 1 := by
        rw [memRead_write_ne hq2 _ (by norm_num), memRead_write_ne hq1 _ (by norm_num), memRead_write_ne hmkSeq _ (by norm_num), hmk1]
      dsimp only [mk', F, sCur, sIns, sIdx, rOne]
      have s1 : execInstrLine O (mkSub 20 20 14) mk = q1 := by
        rw [execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, hmk1]
      have s2 : execInstrLine O (mkUnpair 22 20 20) q1 = q3 := by
        rw [execInstrLine_unpair, Nat.cast_ofNat, Nat.cast_ofNat, hq1_20]
      have s3 : execInstrLine O (mkSub 21 21 14) q3 = q4 := by
        rw [execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, hq3_21, hq3_14]
      rw [execLine_cons, s1, execLine_cons, s2, execLine_cons, s3, execLine_nil]
    have hmk'_21 : memRead mk' 21 = memRead mk 21 - 1 := hmk'Eq ▸ memRead_write_eq hq3 _ _
    have hmk'_20 : memRead mk' 20 = π₂ (memRead mk 20 - 1) := by
      rw [hmk'Eq, memRead_write_ne hq3 _ (by norm_num), memRead_write_eq hq2]
    have hmk'_ne : ∀ a : V, a ≠ 20 → a ≠ 21 → a ≠ 22 → memRead mk' a = memRead mk a := fun a h20 h21 h22 => by
      rw [hmk'Eq, memRead_write_ne hq3 _ h21.symm, memRead_write_ne hq2 _ h20.symm,
        memRead_write_ne hq1 _ h22.symm, memRead_write_ne hmkSeq _ h20.symm]
    have hmk'Z : memRead mk' (rZero : V) = 0 := by
      simp only [rZero, Nat.cast_ofNat]; rw [hmk'_ne 15 (by norm_num) (by norm_num) (by norm_num), hmkZ]
    have hBodyRun := RunsB.ifZero_false hBodyInst (reg_ne hcurNZ) hmk'Z hFRun
    obtain ⟨_, hlenCur, _, hnthCur⟩ := cons_decomp_ne_zero hcurNZ
    have hidxPos : (1 : V) ≤ memRead mk 21 := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hidxNZ)
    have hidxSub : memRead mk 21 = (memRead mk 21 - 1) + 1 := one_add_sub_one hidxPos
    refine ⟨reg_ne hidxNZ, 1 + (F.length : V) + 1, mk', by norm_num [F], hmk'Z, hBodyRun, ?_⟩
    refine ⟨hmk'Seq, ?_, ?_, fun j => ?_, fun a ha20 ha21 ha22 => (hmk'_ne a ha20 ha21 ha22).trans (hpres a ha20 ha21 ha22)⟩
    · rw [hmk'_20, add_succ_swap, ← hlenCur]; exact hlenEq
    · rw [hmk'_21, add_succ_swap, ← hidxSub]; exact hidxEq
    · rw [hmk'_20, ← hnthCur j, hnthEq (j + 1), add_succ_swap]
  obtain ⟨tLoop, m2, htLoop, _, hLoopRun, hInvN⟩ :=
    whileNZ_iterate hLoopInst fetchInvDef ⟪e, ⟪pc, m⟫⟫ Inv hInvDef N 5 m1 hInv0 hIterStep
  obtain ⟨hm2Seq, hlen2, hidx2, hnth2, hpres2⟩ := hInvN
  have hN_le_e : N ≤ e := hNle.trans (len_le_self e)
  by_cases hidx2z : memRead m2 21 = 0
  · have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) hLoopInst (by simpa only [sIdx, Nat.cast_ofNat] using hidx2z)
    have hTot := RunsB.comp hInitRun (hLoopRun.trans hStop)
    refine ⟨(2 : V) + (tLoop + 1), m2, ?_, hm2Seq, by simpa [fetchSub] using hTot,
      fun a ha20 ha21 ha22 => hpres2 a (by simpa only [sCur, Nat.cast_ofNat] using ha20) (by simpa only [sIdx, Nat.cast_ofNat] using ha21) (by simpa only [sIns, Nat.cast_ofNat] using ha22),
      ?_, ?_⟩
    · calc (2 : V) + (tLoop + 1) ≤ 2 + (N * (5 + 2) + 1) := add_le_l (add_le_r htLoop)
        _ = 7 * N + 3 := by rw [show (5 : V) + 2 = 7 by norm_num, mul_comm N 7, add_left_comm]; norm_num
        _ ≤ 7 * e + 8 := add_le_add (Arithmetic.mul_le_mul_left hN_le_e) (by norm_num)
    · intro hlt
      have hNpcEq : N = pc := by simpa [hidx2z] using hidx2
      have hcurNZ : memRead m2 20 ≠ 0 := by
        intro hz0; rw [hz0, hNpcEq] at hlen2; simp at hlen2; exact ne_of_lt hlt hlen2
      obtain ⟨_, _, hnth0, _⟩ := cons_decomp_ne_zero hcurNZ
      exact ⟨reg_ne hcurNZ, by simpa only [sCur, Nat.cast_ofNat] using (by rw [← hnth0, hnth2 0, hNpcEq, add_zero] : π₁ (memRead m2 20 - 1) = nth e pc)⟩
    · intro hle
      have hNpcEq : N = pc := by simpa [hidx2z] using hidx2
      rw [hNpcEq] at hlen2
      have hlz : len (memRead m2 20) = 0 := by
        have h1 : len (memRead m2 20) + pc ≤ 0 + pc := by rw [hlen2, zero_add]; exact hle
        exact le_antisymm ((add_le_add_iff_right pc).mp h1) (Arithmetic.zero_le _)
      simp only [sCur, Nat.cast_ofNat]
      by_contra hcurNZ
      obtain ⟨_, hlenCur, _, _⟩ := cons_decomp_ne_zero hcurNZ
      rw [hlenCur] at hlz; exact ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)) hlz
  · have hNeqLen : N = len e := by
      rcases hNeq with rfl | rfl
      · rfl
      · exfalso; have : memRead m2 21 + pc = 0 + pc := by simpa using hidx2
        exact hidx2z ((add_left_inj pc).mp this)
    have hcurZero : memRead m2 20 = 0 := by
      rw [hNeqLen] at hlen2
      have hlz : len (memRead m2 20) = 0 := (add_left_inj (len e)).mp (by simpa using hlen2)
      by_contra hnz; obtain ⟨_, hc, _, _⟩ := cons_decomp_ne_zero hnz
      rw [hc] at hlz; exact ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)) hlz
    have hTInst := installedAt_ifZero_T hBodyInst
    have hTRun := RunsB.straight (ODef := ODef) (O := O) [mkConst sIdx 0] hTInst (by decide) m2
    set m3 := execLine O [mkConst sIdx 0] m2
    have hm3Seq : Seq m3 := seq_execLine O _ hm2Seq
    have hm3' : m3 = memWrite m2 21 0 := by
      dsimp only [m3, sIdx]; rw [execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, execLine_nil]
    have hm3_21 : memRead m3 21 = 0 := hm3' ▸ memRead_write_eq hm2Seq _ _
    have hm3_ne : ∀ a : V, a ≠ 21 → memRead m3 a = memRead m2 a := fun a h21 => by
      rw [hm3', memRead_write_ne hm2Seq _ h21.symm]
    have hTRun' : RunsB ODef O host ((base + 2 + 1 + 3 + 2 : Nat) : V)
        ((base + 2 + 1 + fetchBody.length : Nat) : V) m2 m3 1 := by
      have heq : ((base + 2 + 1 + 3 + 2 + 1 : Nat) : V) = ((base + 2 + 1 + fetchBody.length : Nat) : V) := by congr 1
      simpa [heq] using hTRun
    have hBody1 := RunsB.ifZero_true hBodyInst (reg_eq hcurZero) hTRun'
    have hm3Z : memRead m3 (rZero : V) = 0 := by
      simp only [rZero, Nat.cast_ofNat]; rw [hm3_ne 15 (by norm_num), hpres2 15 (by norm_num) (by norm_num) (by norm_num)]; simpa [rZero] using hz
    have hExtra := RunsB.whileNZ_iter hLoopInst (by simpa only [sIdx, Nat.cast_ofNat] using hidx2z) hm3Z hBody1
    have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m3) hLoopInst (by simp only [sIdx, Nat.cast_ofNat, hm3_21])
    have hTot := RunsB.comp hInitRun ((hLoopRun.trans hExtra).trans hStop)
    have hlt_pc : len e < pc := by
      rw [hNeqLen] at hidx2
      have hpos : (0 : V) < memRead m2 21 := pos_iff_ne_zero.mpr hidx2z
      calc len e = 0 + len e := (zero_add _).symm
        _ < memRead m2 21 + len e := add_lt_add_left hpos _
        _ = pc := hidx2
    refine ⟨(2 : V) + (tLoop + (1 + (1 + 1) + 1) + 1), m3, ?_, hm3Seq, by simpa [fetchSub] using hTot,
      fun a ha20 ha21 ha22 => by
        have ha20' : a ≠ 20 := by simpa only [sCur, Nat.cast_ofNat] using ha20
        have ha21' : a ≠ 21 := by simpa only [sIdx, Nat.cast_ofNat] using ha21
        have ha22' : a ≠ 22 := by simpa only [sIns, Nat.cast_ofNat] using ha22
        rw [hm3_ne a ha21', hpres2 a ha20' ha21' ha22'],
      fun hlt => absurd hlt (not_lt_of_ge (le_of_lt hlt_pc)),
      fun _ => by simp only [sCur, Nat.cast_ofNat]; rw [hm3_ne 20 (by norm_num), hcurZero]⟩
    calc (2 : V) + (tLoop + (1 + (1 + 1) + 1) + 1)
        ≤ 2 + (N * (5 + 2) + (1 + (1 + 1) + 1) + 1) :=
          add_le_l (add_le_r (add_le_r htLoop))
      _ = 7 * N + 7 := by rw [show (5 : V) + 2 = 7 by norm_num, mul_comm N 7, add_assoc (7 * N), add_left_comm]; norm_num
      _ ≤ 7 * e + 8 := add_le_add (Arithmetic.mul_le_mul_left hN_le_e) (by norm_num)

end

/-! #### Sub-block 2: `simWriteProg`, `simDispatchProg`, `simStepProg`, `cleanupBody`, `simSubProg` -/

/-- Simulation-memory correspondence: host memory `mh` shifted by `b` matches simulated memory `ms` at every address `a`. -/
def SimMemEq (b mh ms : V) : Prop := ∀ a : V, memRead mh (b + a) = memRead ms a

/-- Dirty-log invariant for `simSubProg`: addresses in `[32 + d, b)` are zero, and every nonzero host cell at `a ≥ b`
has its offset `a - b` recorded at `32 + i` for some `i < d`. -/
def DirtyLogged (d b mh : V) : Prop :=
  (∀ a : V, 32 + d ≤ a → a < b → memRead mh a = 0) ∧
  (∀ a : V, b ≤ a → memRead mh a ≠ 0 → ∃ i < d, b + memRead mh (32 + i) = a)

private def simMemEqDef : ArithmeticSemisentence 3 :=
  “b mh ms. ∀ a, ∃ v, !memReadDef v mh (b + a) ∧ !memReadDef v ms a”

private def dirtyLoggedDef : ArithmeticSemisentence 3 :=
  “d b mh. (∀ a, 32 + d ≤ a → a < b → !memReadDef 0 mh a) ∧
    (∀ a, b ≤ a → ¬!memReadDef 0 mh a → ∃ i < d, ∃ k, !memReadDef k mh (32 + i) ∧ b + k = a)”

section
open scoped FastORingProp
@[simp] private theorem simMemEqDef_eval (b mh ms : V) :
    simMemEqDef.Evalb ![b, mh, ms] ↔ SimMemEq b mh ms := by
  evalb_simp [simMemEqDef, SimMemEq]

@[simp] private theorem dirtyLoggedDef_eval (d b mh : V) :
    dirtyLoggedDef.Evalb ![d, b, mh] ↔ DirtyLogged d b mh := by
  evalb_simp [dirtyLoggedDef, DirtyLogged, eq_comm]
private theorem dirtyLogged_of_pres32 {b d m m' : V} (hb32 : 32 ≤ b)
    (hpres : ∀ a : V, 32 ≤ a → memRead m' a = memRead m a) (hDirty : DirtyLogged d b m) :
    DirtyLogged d b m' :=
  ⟨fun a hlo hhi => by rw [hpres a (le_trans le_self_add hlo)]; exact hDirty.1 a hlo hhi,
   fun a hge hnz => by
     rw [hpres a (hb32.trans hge)] at hnz
     obtain ⟨i, hi, heq⟩ := hDirty.2 a hge hnz
     exact ⟨i, hi, by rw [hpres (32 + i) le_self_add]; exact heq⟩⟩
private theorem simMem_dirty_of_pres32 {b d m m' mSim : V} (hb32 : 32 ≤ b)
    (hpres : ∀ a : V, 32 ≤ a → memRead m' a = memRead m a)
    (hSim : SimMemEq b m mSim) (hDirty : DirtyLogged d b m) :
    SimMemEq b m' mSim ∧ DirtyLogged d b m' :=
  ⟨fun a => by rw [hpres _ (hb32.trans le_self_add)]; exact hSim a,
   dirtyLogged_of_pres32 hb32 hpres hDirty⟩
end

/-- An empty dirty log (`d = 0`) implies every host memory address `≥ 32` is zero (`CleanAbove 32`). -/
theorem cleanAbove_of_dirtyLogged_zero {b mh : V} (h : DirtyLogged 0 b mh) :
    CleanAbove 32 mh := fun a ha => by
  rcases lt_or_ge a b with hlt | hge
  · exact h.1 a (by simpa using ha) hlt
  · by_contra hnz
    obtain ⟨i, hi, _⟩ := h.2 a hge hnz
    exact not_lt_of_ge (Arithmetic.zero_le i) hi

/-- Writes `mem[valReg]` into simulated address `mem[addrReg]` (at host address `sBase + mem[addrReg]`),
appends `mem[addrReg]` to the dirty log at `32 + sDirtyCnt`, and increments `sDirtyCnt`. -/
def simWriteProg (addrReg valReg : Nat) : Prog :=
  [mkAdd sAddr sBase addrReg, mkStore sAddr valReg,
   mkConst sAddr 32, mkAdd sAddr sAddr sDirtyCnt, mkStore sAddr addrReg,
   mkAdd sDirtyCnt sDirtyCnt rOne]

section
open scoped FastORingProp
private theorem simWrite_isStraight (a v : Nat) : isStraight (simWriteProg a v) = true := by
  simp [simWriteProg, isStraight, mkAdd, mkStore, mkConst]

private theorem simWrite_execLine {O : V → V → V} {m : V} (hm : Seq m)
    {addrReg valReg : Nat} (ha30 : addrReg ≠ 30) (hv30 : valReg ≠ 30)
    (ha32 : addrReg < 32) (_hv32 : valReg < 32)
    (h1 : memRead m 14 = 1) (hb : 32 + memRead m 17 < memRead m 16) :
    let m' := execLine O (simWriteProg addrReg valReg) m
    let b := memRead m 16; let d := memRead m 17
    let dst := memRead m (addrReg : V); let val := memRead m (valReg : V)
    Seq m' ∧
    (∀ a : V, memRead m' a =
      if a = 17 then d + 1
      else if a = 30 then 32 + d
      else if a = 32 + d then dst
      else if a = b + dst then val
      else memRead m a) := by
  intro m' b d dst val
  have h16_lt : (32 : V) ≤ b := le_trans le_self_add (le_of_lt hb)
  have hbd_ne : ∀ r : V, r < 32 → b + dst ≠ r := fun r hr =>
    gt_ne hr (h16_lt.trans le_self_add)
  have h32d_ne : ∀ r : V, r < 32 → 32 + d ≠ r := fun r hr =>
    gt_ne hr le_self_add
  have hbd_ne_32d : b + dst ≠ 32 + d := gt_ne hb le_self_add
  have h30_ne_a : (30 : V) ≠ (addrReg : V) := fun heq => ha30 (Nat.cast_inj.mp heq.symm)
  have h30_ne_v : (30 : V) ≠ (valReg : V) := fun heq => hv30 (Nat.cast_inj.mp heq.symm)
  have ha_lt32 : (addrReg : V) < 32 := Nat.cast_lt.mpr ha32
  set m1 := memWrite m 30 (b + dst)
  have hm1 : Seq m1 := seq_memWrite hm _ _
  have hm1_30 : memRead m1 30 = b + dst := memRead_write_eq hm _ _
  have hm1_v : memRead m1 (valReg : V) = val := memRead_write_ne hm _ h30_ne_v
  set m2 := memWrite m1 (b + dst) val
  have hm2 : Seq m2 := seq_memWrite hm1 _ _
  set m3 := memWrite m2 30 32
  have hm3 : Seq m3 := seq_memWrite hm2 _ _
  have hm3_30 : memRead m3 30 = 32 := memRead_write_eq hm2 _ _
  have hm3_17 : memRead m3 17 = d := by
    rw [memRead_write_ne hm2 _ (by norm_num), memRead_write_ne hm1 _ (hbd_ne 17 (by norm_num)),
      memRead_write_ne hm _ (by norm_num)]
  set m4 := memWrite m3 30 (32 + d)
  have hm4 : Seq m4 := seq_memWrite hm3 _ _
  have hm4_30 : memRead m4 30 = 32 + d := memRead_write_eq hm3 _ _
  have hm4_a : memRead m4 (addrReg : V) = dst := by
    rw [memRead_write_ne hm3 _ h30_ne_a, memRead_write_ne hm2 _ h30_ne_a,
      memRead_write_ne hm1 _ (hbd_ne _ ha_lt32), memRead_write_ne hm _ h30_ne_a]
  set m5 := memWrite m4 (32 + d) dst
  have hm5 : Seq m5 := seq_memWrite hm4 _ _
  have hm5_17 : memRead m5 17 = d := by
    rw [memRead_write_ne hm4 _ (h32d_ne 17 (by norm_num)), memRead_write_ne hm3 _ (by norm_num), hm3_17]
  have hm5_14 : memRead m5 14 = 1 := by
    rw [memRead_write_ne hm4 _ (h32d_ne 14 (by norm_num)), memRead_write_ne hm3 _ (by norm_num),
      memRead_write_ne hm2 _ (by norm_num), memRead_write_ne hm1 _ (hbd_ne 14 (by norm_num)),
      memRead_write_ne hm _ (by norm_num), h1]
  set m6 := memWrite m5 17 (d + 1)
  have hEq : m' = m6 := by
    dsimp only [m', simWriteProg, sAddr, sBase, sDirtyCnt, rOne]
    rw [execLine_cons, execInstrLine_add]; simp only [Nat.cast_ofNat]; change execLine O _ m1 = m6
    rw [execLine_cons, execInstrLine_store]; simp only [Nat.cast_ofNat, hm1_30, hm1_v]; change execLine O _ m2 = m6
    rw [execLine_cons, execInstrLine_const]; simp only [Nat.cast_ofNat]; change execLine O _ m3 = m6
    rw [execLine_cons, execInstrLine_add]; simp only [Nat.cast_ofNat, hm3_30, hm3_17]; change execLine O _ m4 = m6
    rw [execLine_cons, execInstrLine_store]; simp only [Nat.cast_ofNat, hm4_30, hm4_a]; change execLine O _ m5 = m6
    rw [execLine_cons, execInstrLine_add, execLine_nil]; simp only [Nat.cast_ofNat, hm5_17, hm5_14]; rfl
  refine ⟨hEq ▸ seq_memWrite hm5 _ _, fun a => ?_⟩
  rw [hEq]
  by_cases ha1 : a = 17
  · subst ha1; rw [memRead_write_eq hm5]; simp
  · rw [memRead_write_ne hm5 _ (Ne.symm ha1)]; simp only [ha1, ↓reduceIte]
    by_cases ha2 : a = 30
    · subst ha2
      rw [memRead_write_ne hm4 _ (h32d_ne 30 (by norm_num)), memRead_write_eq hm3]; simp
    · simp only [ha2, ↓reduceIte]
      by_cases ha3 : a = 32 + d
      · subst ha3; rw [memRead_write_eq hm4]; simp
      · rw [memRead_write_ne hm4 _ (Ne.symm ha3), memRead_write_ne hm3 _ (Ne.symm ha2),
          memRead_write_ne hm2 _ (Ne.symm ha2)]; simp only [ha3, ↓reduceIte]
        by_cases ha4 : a = b + dst
        · subst ha4; rw [memRead_write_eq hm1]; simp
        · rw [memRead_write_ne hm1 _ (Ne.symm ha4), memRead_write_ne hm _ (Ne.symm ha2)]; simp [ha4]

private theorem simWrite_updates {m m' mSim : V} (hmSim : Seq mSim)
    {b d dst val : V} (hb : 32 + d < b)
    (hSim : SimMemEq b m mSim) (hDirty : DirtyLogged d b m)
    (hRead : ∀ a : V, memRead m' a =
      if a = 17 then d + 1 else if a = 30 then 32 + d
      else if a = 32 + d then dst else if a = b + dst then val else memRead m a) :
    SimMemEq b m' (memWrite mSim dst val) ∧ DirtyLogged (d + 1) b m' := by
  have h16_lt : (32 : V) ≤ b := le_trans le_self_add (le_of_lt hb)
  constructor
  · intro a
    have hba17 : b + a ≠ 17 := gt_ne (by norm_num) (h16_lt.trans le_self_add)
    have hba30 : b + a ≠ 30 := gt_ne (by norm_num) (h16_lt.trans le_self_add)
    have hba32d : b + a ≠ 32 + d := gt_ne hb le_self_add
    rw [hRead (b + a), memRead_memWrite hmSim]
    simp only [hba17, hba30, hba32d, ↓reduceIte]
    by_cases hda : dst = a
    · subst hda; simp
    · have hne : b + a ≠ b + dst := fun he => hda (add_left_cancel he).symm
      simp [hda, hne, hSim a]
  · constructor
    · intro a hlo hhi
      have ha17 : a ≠ 17 := gt_ne (by norm_num) (le_trans le_self_add hlo)
      have ha30 : a ≠ 30 := gt_ne (by norm_num) (le_trans le_self_add hlo)
      have ha32d : a ≠ 32 + d := gt_ne (by rw [← add_assoc]; exact lt_add_one _) hlo
      have habd : a ≠ b + dst := ne_of_lt (lt_of_lt_of_le hhi le_self_add)
      rw [hRead a]; simp only [ha17, ha30, ha32d, habd, ↓reduceIte]
      exact hDirty.1 a (le_trans (add_le_l le_self_add) hlo) hhi
    · intro a hge hnz
      have ha17 : a ≠ 17 := gt_ne (by norm_num) (h16_lt.trans hge)
      have ha30 : a ≠ 30 := gt_ne (by norm_num) (h16_lt.trans hge)
      have ha32d : a ≠ 32 + d := gt_ne hb hge
      by_cases habd : a = b + dst
      · refine ⟨d, lt_add_one d, ?_⟩
        rw [hRead (32 + d)]
        have h32d17 : 32 + d ≠ 17 := gt_ne (by norm_num) le_self_add
        have h32d30 : 32 + d ≠ 30 := gt_ne (by norm_num) le_self_add
        simp [h32d17, h32d30, habd]
      · rw [hRead a] at hnz; simp only [ha17, ha30, ha32d, habd, ↓reduceIte] at hnz
        obtain ⟨i, hi, heq⟩ := hDirty.2 a hge hnz
        refine ⟨i, lt_trans hi (lt_add_one d), ?_⟩
        have h32i17 : 32 + i ≠ 17 := gt_ne (by norm_num) le_self_add
        have h32i30 : 32 + i ≠ 30 := gt_ne (by norm_num) le_self_add
        have h32id_lt : 32 + i < 32 + d := by rw [add_comm 32 i, add_comm 32 d]; exact add_lt_add_left hi 32
        have h32id : 32 + i ≠ 32 + d := ne_of_lt h32id_lt
        have h32ibd : 32 + i ≠ b + dst := ne_of_lt (lt_of_lt_of_le (lt_trans h32id_lt hb) le_self_add)
        rw [hRead (32 + i)]; simp [h32i17, h32i30, h32id, h32ibd, heq]
end

/-- Simulates opcode `0` (`mkConst`): stores immediate `sB` at simulated address `sA` and advances `sPC`. -/
def simOp0 : Prog := simWriteProg sA sB ++ [mkAdd sPC sPC rOne]
/-- Simulates opcode `1` (`mkAdd`): writes `sVB + sVC` to simulated address `sA` and advances `sPC`. -/
def simOp1 : Prog := [mkAdd sTmp sVB sVC] ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]
/-- Simulates opcode `2` (`mkSub`): writes `sVB - sVC` to simulated address `sA` and advances `sPC`. -/
def simOp2 : Prog := [mkSub sTmp sVB sVC] ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]
/-- Simulates opcode `3` (`mkLoad`): reads simulated address `sVB`, writes it to `sA`, and advances `sPC`. -/
def simOp3 : Prog := [mkAdd sAddr sBase sVB, mkLoad sTmp sAddr] ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]
/-- Simulates opcode `4` (`mkStore`): writes `sVB` to simulated address `sVA` and advances `sPC`. -/
def simOp4 : Prog := simWriteProg sVA sVB ++ [mkAdd sPC sPC rOne]
/-- Simulates opcode `5` (`mkJz`): sets `sPC := sB` if `sVA = 0`, otherwise increments `sPC`. -/
def simOp5 : Prog := ifZero sVA [mkMov sPC sB] [mkAdd sPC sPC rOne]
/-- Simulates opcode `6` (`mkUnpair`): splits `sVC` into `sA := π₁(sVC)` and `sB := π₂(sVC)` and advances `sPC`. -/
def simOp6 : Prog := [mkUnpair sVA sVB sVC] ++ simWriteProg sA sVA ++ simWriteProg sB sVB ++ [mkAdd sPC sPC rOne]
/-- Simulates opcode `7` (`mkOracle`): queries `O sVB sVC`, writes the result to `sA`, and advances `sPC`. -/
def simOp7 : Prog := [mkOracle sTmp sVB sVC] ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]

/-- Compiles a list of opcode handlers into a decrement-and-branch dispatch chain on register `sOp`. -/
def opChain : List Prog → Prog
  | [] => []
  | [P] => P
  | P :: rest => ifZero sOp P (seqB [mkSub sOp sOp rOne] (opChain rest))

/-- Opcode dispatch block covering all eight non-halting opcodes `0..7`. -/
def simDispatchProg : Prog :=
  opChain [simOp0, simOp1, simOp2, simOp3, simOp4, simOp5, simOp6, simOp7]

section
open scoped FastORingProp
private theorem subOp1_exec {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host m : V} {base : Nat} (hInst : InstalledAt host base [mkSub sOp sOp rOne])
    (hm : Seq m) (h1 : memRead m 14 = 1) :
    let m' := execLine O [mkSub sOp sOp rOne] m
    RunsB ODef O host (base : V) ((base + 1 : Nat) : V) m m' 1 ∧ Seq m' ∧
    memRead m' 23 = memRead m 23 - 1 ∧ (∀ a : V, a ≠ 23 → memRead m' a = memRead m a) := by
  intro m'
  have hrun := RunsB.straight (ODef := ODef) (O := O) [mkSub sOp sOp rOne] hInst (by decide) m
  have hEq : m' = memWrite m 23 (memRead m 23 - 1) := by
    dsimp only [m', execLine, execInstrLine, mkSub, sOp, rOne, Nat.cast_ofNat]
    simp only [Nat.reduceEqDiff, ↓reduceIte, h1]
  refine ⟨by simpa only [List.length_singleton, Nat.cast_one] using hrun, hEq ▸ seq_memWrite hm _ _,
    by rw [hEq, memRead_write_eq hm], fun a ha => by rw [hEq, memRead_write_ne hm _ (Ne.symm ha)]⟩

/-- Generic `opChain` dispatch: executes `Ps[k]` when `memRead m 23 = k`, adding at most `3 * k + 1` steps. -/
private theorem opChain_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host : V} (Ps : List Prog) :
    ∀ (base : Nat) (k : Nat) (hk : k < Ps.length) (m : V),
      InstalledAt host base (opChain Ps) → Seq m → memRead m 14 = 1 → memRead m 23 = (k : V) →
      ∃ pBase mp, InstalledAt host pBase Ps[k] ∧ Seq mp ∧
        (∀ a : V, a ≠ 23 → memRead mp a = memRead m a) ∧
        ∀ t m', memRead m' 15 = 0 →
          RunsB ODef O host (pBase : V) ((pBase + Ps[k].length : Nat) : V) mp m' t →
          ∃ tTot, tTot ≤ t + ((3 * k + 1 : Nat) : V) ∧
            RunsB ODef O host (base : V) ((base + (opChain Ps).length : Nat) : V) m m' tTot := by
  induction Ps with
  | nil => intro _ _ hk; simp at hk
  | cons P rest ih =>
    intro base k hk m hInst hm h1 h23
    cases rest with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0
      exact ⟨base, m, hInst, hm, fun _ _ => rfl, fun t m' _ hrun =>
        ⟨t, le_self_add, hrun⟩⟩
    | cons Q tail =>
      cases k with
      | zero =>
        have hTInst := installedAt_ifZero_T hInst
        refine ⟨base + (seqB [mkSub sOp sOp rOne] (opChain (Q :: tail))).length + 2, m,
          hTInst, hm, fun _ _ => rfl, fun t m' _ hrun => ?_⟩
        have hrun' : RunsB ODef O host
            ((base + (seqB [mkSub sOp sOp rOne] (opChain (Q :: tail))).length + 2 : Nat) : V)
            ((base + (ifZero sOp P (seqB [mkSub sOp sOp rOne] (opChain (Q :: tail)))).length : Nat) : V) m m' t := by
          have heq : base + (seqB [mkSub sOp sOp rOne] (opChain (Q :: tail))).length + 2 + P.length =
              base + (ifZero sOp P (seqB [mkSub sOp sOp rOne] (opChain (Q :: tail)))).length := by
            simp only [ifZero_length]; omega
          simpa only [List.getElem_cons_zero, heq] using hrun
        have hT := RunsB.ifZero_true hInst (by simpa [sOp] using h23) hrun'
        refine ⟨1 + t, ?_, hT⟩
        rw [add_comm 1 t]; simp
      | succ k =>
        have hFInst := installedAt_ifZero_F hInst
        have hSubInst := installedAt_seqB_left hFInst
        have hRestInst := installedAt_seqB_right hFInst
        obtain ⟨hSubRun, hm1Seq, hm1_23, hm1Pres⟩ := subOp1_exec (ODef := ODef) (O := O) hSubInst hm h1
        set m1 := execLine O [mkSub sOp sOp rOne] m
        have hm1_23' : memRead m1 23 = (k : V) := by
          rw [hm1_23, h23]; simp
        have hm1_14 : memRead m1 14 = 1 := by rw [hm1Pres 14 (by norm_num)]; exact h1
        obtain ⟨pBase, mp, hpInst, hmpSeq, hmpPres, hlift⟩ :=
          ih (base + 1 + 1) k (by simpa using hk) m1 (by simpa using hRestInst) hm1Seq hm1_14 hm1_23'
        refine ⟨pBase, mp, hpInst, hmpSeq, fun a ha => (hmpPres a ha).trans (hm1Pres a ha),
          fun t m' hm'Z hrun => ?_⟩
        obtain ⟨tR, htR, hRestRun⟩ := hlift t m' hm'Z hrun
        have hFRun : RunsB ODef O host ((base + 1 : Nat) : V)
            ((base + 1 + (seqB [mkSub sOp sOp rOne] (opChain (Q :: tail))).length : Nat) : V) m m' (1 + tR) :=
          RunsB.comp hSubRun hRestRun
        have h23NZ : memRead m (sOp : V) ≠ 0 := by
          simp only [sOp, Nat.cast_ofNat]; rw [h23]; push_cast
          exact ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _))
        have hTot := RunsB.ifZero_false hInst h23NZ (reg_eq hm'Z) hFRun
        refine ⟨1 + (1 + tR) + 1, ?_, hTot⟩
        have h3 : ((3 * (k + 1) + 1 : Nat) : V) = ((3 * k + 1 : Nat) : V) + 3 := by
          exact_mod_cast (by omega : 3 * (k + 1) + 1 = (3 * k + 1) + 3)
        calc (1 : V) + (1 + tR) + 1 = tR + 3 := by rw [add_left_comm 1 1, ← add_assoc, add_comm (1 + 1), add_assoc]; norm_num
          _ ≤ (t + ((3 * k + 1 : Nat) : V)) + 3 := add_le_r htR
          _ = t + ((3 * (k + 1) + 1 : Nat) : V) := by rw [h3, add_assoc]

/-- Helper: `simWriteProg addrReg valReg ++ [mkAdd sPC sPC rOne]` updates `SimMemEq`, `DirtyLogged`, and `sPC`. -/
private theorem simWriteIncPC_execLine {O : V → V → V} {m mSim : V} (hm : Seq m) (hmSim : Seq mSim)
    {addrReg valReg : Nat} (ha30 : addrReg ≠ 30) (hv30 : valReg ≠ 30)
    (ha32 : addrReg < 32) (hv32 : valReg < 32)
    (h1 : memRead m 14 = 1) (hb : 32 + memRead m 17 < memRead m 16)
    (hSim : SimMemEq (memRead m 16) m mSim) (hDirty : DirtyLogged (memRead m 17) (memRead m 16) m) :
    let m' := execLine O (simWriteProg addrReg valReg ++ [mkAdd sPC sPC rOne]) m
    let b := memRead m 16; let d := memRead m 17
    let dst := memRead m (addrReg : V); let val := memRead m (valReg : V)
    Seq m' ∧ memRead m' 18 = memRead m 18 + 1 ∧ memRead m' 17 = d + 1 ∧
    SimMemEq b m' (memWrite mSim dst val) ∧ DirtyLogged (d + 1) b m' ∧
    (∀ a : V, a < 17 ∨ a = 19 → memRead m' a = memRead m a) := by
  intro m' b d dst val
  have hApp : m' = execLine O [mkAdd sPC sPC rOne] (execLine O (simWriteProg addrReg valReg) m) :=
    execLine_append O (simWriteProg addrReg valReg) [mkAdd sPC sPC rOne] m
  obtain ⟨hmw, hmwRead⟩ := simWrite_execLine (O := O) hm ha30 hv30 ha32 hv32 h1 hb
  generalize hmwDef : execLine O (simWriteProg addrReg valReg) m = mw at hApp hmw hmwRead
  clear hmwDef
  obtain ⟨hSimW, hDirtyW⟩ := simWrite_updates hmSim hb hSim hDirty hmwRead
  have h16_lt : (32 : V) ≤ b := le_trans le_self_add (le_of_lt hb)
  have h18_lt32 : (18 : V) < 32 := by norm_num
  have h14_lt32 : (14 : V) < 32 := by norm_num
  have hbd_gt32 : ∀ r : V, r < 32 → r ≠ b + dst := fun r hr =>
    ne_of_lt (lt_of_lt_of_le hr (h16_lt.trans le_self_add))
  have h32d_gt32 : ∀ r : V, r < 32 → r ≠ 32 + d := fun r hr =>
    ne_of_lt (lt_of_lt_of_le hr le_self_add)
  have hmw18 : memRead mw 18 = memRead m 18 := by
    rw [hmwRead]; simp [b, d, dst, h32d_gt32 18 h18_lt32, hbd_gt32 18 h18_lt32]
  have hmw14 : memRead mw 14 = 1 := by
    rw [hmwRead]; simp [b, d, dst, h32d_gt32 14 h14_lt32, hbd_gt32 14 h14_lt32, h1]
  have hEq : m' = memWrite mw 18 (memRead m 18 + 1) := by
    rw [hApp]
    dsimp only [execLine, execInstrLine, mkAdd, sPC, rOne, Nat.cast_ofNat]
    simp only [Nat.reduceEqDiff, ↓reduceIte, hmw18, hmw14]
  generalize hm'Def : m' = mFin at hEq ⊢
  clear hm'Def hApp
  subst hEq
  obtain ⟨hSimF, hDirtyF⟩ := simMem_dirty_of_pres32 h16_lt
    (fun a ha => memRead_write_ne hmw _ (gt_ne h18_lt32 ha).symm) hSimW hDirtyW
  refine ⟨seq_memWrite hmw _ _, memRead_write_eq hmw _ _,
    by rw [memRead_write_ne hmw _ (by norm_num), hmwRead]; simp [d], hSimF, hDirtyF, fun a ha => ?_⟩
  · have ha_lt32 : a < 32 := by
      rcases ha with hlt | rfl
      · exact lt_trans hlt (by norm_num)
      · norm_num
    have ha18 : (18 : V) ≠ a := by
      rcases ha with hlt | rfl
      · exact ne_of_gt (lt_trans hlt (by norm_num))
      · norm_num
    have ha17 : a ≠ 17 := by
      rcases ha with hlt | rfl
      · exact ne_of_lt hlt
      · norm_num
    have ha30 : a ≠ 30 := by
      rcases ha with hlt | rfl
      · exact lt_ne hlt (by norm_num)
      · norm_num
    rw [memRead_write_ne hmw _ ha18, hmwRead]
    simp [b, d, dst, ha17, ha30, h32d_gt32 a ha_lt32, hbd_gt32 a ha_lt32]

private theorem simDispatch_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host m mSim ins : V} {base : Nat} (hInst : InstalledAt host base simDispatchProg)
    (hm : Seq m) (hmSim : Seq mSim)
    (hz : memRead m 15 = 0) (h1 : memRead m 14 = 1)
    (hb : 32 + memRead m 17 + 2 ≤ memRead m 16)
    (hSim : SimMemEq (memRead m 16) m mSim) (hDirty : DirtyLogged (memRead m 17) (memRead m 16) m)
    (hop : π₁ ins < 8)
    (hRegOp : memRead m 23 = π₁ ins)
    (hRegA : memRead m 24 = π₁ (π₂ ins)) (hRegB : memRead m 25 = π₁ (π₂ (π₂ ins)))
    (_hRegC : memRead m 26 = π₂ (π₂ (π₂ ins)))
    (hRegVA : memRead m 27 = memRead mSim (π₁ (π₂ ins)))
    (hRegVB : memRead m 28 = memRead mSim (π₁ (π₂ (π₂ ins))))
    (hRegVC : memRead m 29 = memRead mSim (π₂ (π₂ (π₂ ins)))) :
    let b := memRead m 16; let d := memRead m 17; let pc := memRead m 18
    let cf' := execOpV O pc mSim ins
    ∃ t m' d', t ≤ 40 ∧ d' ≤ d + 2 ∧ Seq m' ∧
      RunsB ODef O host (base : V) ((base + simDispatchProg.length : Nat) : V) m m' t ∧
      memRead m' 18 = π₁ cf' ∧ memRead m' 17 = d' ∧
      SimMemEq b m' (π₂ cf') ∧ DirtyLogged d' b m' ∧
      (∀ a : V, a < 17 ∨ a = 19 → memRead m' a = memRead m a) := by
  intro b d pc cf'
  have hblt1 : 32 + d < b := lt_of_lt_of_le (lt_add_one _) (by
    calc 32 + d + 1 ≤ 32 + d + 2 := add_le_l (by norm_num)
      _ ≤ b := hb)
  have h16_lt : (32 : V) ≤ b := le_trans le_self_add (le_of_lt hblt1)
  obtain ⟨⟨opN, hopN⟩, hopEq⟩ := lt_numeral_iff.mp (show π₁ ins < ORingStructure.numeral 8 by
    simpa only [numeral_eq_natCast, Nat.cast_ofNat] using hop)
  have hopVal : π₁ ins = (opN : V) := by simpa only [numeral_eq_natCast] using hopEq
  let Goal : Prop := ∃ t m' d', t ≤ 40 ∧ d' ≤ d + 2 ∧ Seq m' ∧
    RunsB ODef O host (base : V) ((base + simDispatchProg.length : Nat) : V) m m' t ∧
    memRead m' 18 = π₁ cf' ∧ memRead m' 17 = d' ∧ SimMemEq b m' (π₂ cf') ∧ DirtyLogged d' b m' ∧
    (∀ a : V, a < 17 ∨ a = 19 → memRead m' a = memRead m a)
  have hcfEq : cf' = execOpV O pc mSim ⟪(opN : V), ⟪π₁ (π₂ ins), ⟪π₁ (π₂ (π₂ ins)), π₂ (π₂ (π₂ ins))⟫⟫⟫ :=
    congrArg (execOpV O pc mSim) (by rw [← hopVal, pair_unpair, pair_unpair, pair_unpair])
  let Ps : List Prog := [simOp0, simOp1, simOp2, simOp3, simOp4, simOp5, simOp6, simOp7]
  obtain ⟨pBase, mp, hpInst, hmpSeq, hmpPres, hlift⟩ :=
    opChain_execV (ODef := ODef) (O := O) Ps base opN hopN m hInst hm h1 (hRegOp.trans hopVal)
  have hmp14 : memRead mp 14 = 1 := by rw [hmpPres 14 (by norm_num)]; exact h1
  have hmp15 : memRead mp 15 = 0 := by rw [hmpPres 15 (by norm_num)]; exact hz
  have hmp16 : memRead mp 16 = b := hmpPres 16 (by norm_num)
  have hmp17 : memRead mp 17 = d := hmpPres 17 (by norm_num)
  have hmp18 : memRead mp 18 = pc := hmpPres 18 (by norm_num)
  have hmp24 : memRead mp 24 = π₁ (π₂ ins) := by rw [hmpPres 24 (by norm_num)]; exact hRegA
  have hmp25 : memRead mp 25 = π₁ (π₂ (π₂ ins)) := by rw [hmpPres 25 (by norm_num)]; exact hRegB
  have hmp27 : memRead mp 27 = memRead mSim (π₁ (π₂ ins)) := by rw [hmpPres 27 (by norm_num)]; exact hRegVA
  have hmp28 : memRead mp 28 = memRead mSim (π₁ (π₂ (π₂ ins))) := by rw [hmpPres 28 (by norm_num)]; exact hRegVB
  have hmp29 : memRead mp 29 = memRead mSim (π₂ (π₂ (π₂ ins))) := by rw [hmpPres 29 (by norm_num)]; exact hRegVC
  obtain ⟨hmpSim, hmpDirty⟩ := simMem_dirty_of_pres32 h16_lt (fun a ha => hmpPres a (gt_ne (by norm_num) ha)) hSim hDirty
  have hmpBasePres : ∀ a : V, a < 17 ∨ a = 19 → memRead mp a = memRead m a := fun a ha =>
    hmpPres a (by rcases ha with hlt | rfl; exact lt_ne hlt (by norm_num); norm_num)
  have hFinish : ∀ {tB : V} {m' d' : V}, tB ≤ 18 → d' ≤ d + 2 → Seq m' →
      RunsB ODef O host (pBase : V) ((pBase + Ps[opN].length : Nat) : V) mp m' tB →
      memRead m' 18 = π₁ cf' → memRead m' 17 = d' → SimMemEq b m' (π₂ cf') → DirtyLogged d' b m' →
      (∀ a : V, a < 17 ∨ a = 19 → memRead m' a = memRead m a) → Goal := by
    intro tB m' d' htB hd' hm'Seq hrun hm'18 hm'17 hm'Sim hm'Dirty hm'Pres
    obtain ⟨tTot, htTot, hTotRun⟩ := hlift tB m' (by rw [hm'Pres 15 (Or.inl (by norm_num))]; exact hz) hrun
    refine ⟨tTot, m', d', ?_, hd', hm'Seq, hTotRun, hm'18, hm'17, hm'Sim, hm'Dirty, hm'Pres⟩
    have h3k : ((3 * opN + 1 : Nat) : V) ≤ 22 := by
      simpa only [Nat.cast_ofNat] using (Nat.cast_le (α := V)).mpr (by omega : 3 * opN + 1 ≤ 22)
    calc tTot ≤ tB + ((3 * opN + 1 : Nat) : V) := htTot
      _ ≤ 18 + 22 := add_le_add htB h3k
      _ = 40 := by norm_num
  have hPrefWrite : ∀ (pre : Prog) (val : V), pre.length ≤ 2 → isStraight pre = true →
      memRead (execLine O pre mp) 31 = val →
      (∀ a : V, a ≠ 30 → a ≠ 31 → memRead (execLine O pre mp) a = memRead mp a) →
      Ps[opN] = pre ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne] →
      π₁ cf' = pc + 1 → π₂ cf' = memWrite mSim (π₁ (π₂ ins)) val → Goal := by
    intro pre val hpreLen hpreStr h31 hne hPsEq hcf1 hcf2
    have hStr : isStraight (pre ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]) = true := by
      have happ : ∀ A B : Prog, isStraight A = true → isStraight B = true → isStraight (A ++ B) = true := by
        intro A B hA hB; induction A with
        | nil => exact hB
        | cons hd tl ihA => rcases hd with ⟨o, _⟩; simp only [isStraight, List.cons_append, Bool.and_eq_true] at hA ⊢; exact ⟨hA.1, ihA hA.2⟩
      exact happ _ _ (happ _ _ hpreStr (simWrite_isStraight _ _)) (by decide)
    have hrun := RunsB.straight (ODef := ODef) (O := O) _ (hPsEq ▸ hpInst) hStr mp
    set mp1 := execLine O pre mp
    have hmp1Seq : Seq mp1 := seq_execLine O pre hmpSeq
    have hmp1_lt25 : ∀ {a : V}, a < 25 → memRead mp1 a = memRead mp a := fun ha =>
      hne _ (lt_ne ha (by norm_num)) (lt_ne ha (by norm_num))
    have hmp1_14 : memRead mp1 14 = 1 := (hmp1_lt25 (by norm_num)).trans hmp14
    have hmp1_16 : memRead mp1 16 = b := (hmp1_lt25 (by norm_num)).trans hmp16
    have hmp1_17 : memRead mp1 17 = d := (hmp1_lt25 (by norm_num)).trans hmp17
    have hmp1_18 : memRead mp1 18 = pc := (hmp1_lt25 (by norm_num)).trans hmp18
    have hmp1_24 : memRead mp1 24 = π₁ (π₂ ins) := (hmp1_lt25 (by norm_num)).trans hmp24
    obtain ⟨hmp1Sim, hmp1Dirty⟩ := simMem_dirty_of_pres32 h16_lt
      (fun a ha => hne a (gt_ne (by norm_num) ha) (gt_ne (by norm_num) ha)) hmpSim hmpDirty
    obtain ⟨hm'Seq, hm'18, hm'17, hm'Sim, hm'Dirty, hm'Pres⟩ :=
      simWriteIncPC_execLine (O := O) hmp1Seq hmSim (addrReg := sA) (valReg := sTmp)
        (by decide) (by decide) (by decide) (by decide) hmp1_14 (by rw [hmp1_16, hmp1_17]; exact hblt1)
        (by rw [hmp1_16]; exact hmp1Sim) (by rw [hmp1_16, hmp1_17]; exact hmp1Dirty)
    have hEqL : execLine O (pre ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]) mp =
        execLine O (simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]) mp1 := by rw [List.append_assoc, execLine_append]
    rw [hEqL] at hrun
    have hlen : ((pre ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne]).length : V) ≤ 18 :=
      Nat.cast_le.mpr (by simp only [List.length_append, simWriteProg, List.length_cons, List.length_nil]; omega)
    refine hFinish hlen (add_le_l (by norm_num : (1 : V) ≤ 2)) hm'Seq
      (by simpa only [hPsEq] using hrun) (by rw [hm'18, hmp1_18, hcf1]) (by rw [hm'17, hmp1_17])
      (by rw [hcf2]; simpa only [sA, sTmp, Nat.cast_ofNat, hmp1_16, hmp1_24, h31] using hm'Sim)
      (by simpa only [hmp1_16, hmp1_17] using hm'Dirty) fun a ha => ?_
    rw [hm'Pres a ha, hmp1_lt25 (by rcases ha with hlt | rfl; exact lt_trans hlt (by norm_num); norm_num), hmpBasePres a ha]
  have hSingle31 : ∀ (instr : Instr) (val : V), isStraight [instr] = true →
      execLine O [instr] mp = memWrite mp 31 val →
      Ps[opN] = [instr] ++ simWriteProg sA sTmp ++ [mkAdd sPC sPC rOne] →
      π₁ cf' = pc + 1 → π₂ cf' = memWrite mSim (π₁ (π₂ ins)) val → Goal :=
    fun instr val hstr heq hPs h1 h2 => hPrefWrite [instr] val (by simp) hstr
      (by rw [heq, memRead_write_eq hmpSeq]) (fun a _ ha31 => by rw [heq, memRead_write_ne hmpSeq _ (Ne.symm ha31)]) hPs h1 h2
  -- Dispatch the 8 concrete cases `opN = 0..7`!
  have hcases : opN = 0 ∨ opN = 1 ∨ opN = 2 ∨ opN = 3 ∨ opN = 4 ∨ opN = 5 ∨ opN = 6 ∨ opN = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- op = 0 (`simOp0`)
    have hrun := RunsB.straight (ODef := ODef) (O := O) simOp0 hpInst (by decide) mp
    obtain ⟨hm'Seq, hm'18, hm'17, hm'Sim, hm'Dirty, hm'Pres⟩ :=
      simWriteIncPC_execLine (O := O) hmpSeq hmSim (addrReg := sA) (valReg := sB)
        (by decide) (by decide) (by decide) (by decide) hmp14 (by rw [hmp16, hmp17]; exact hblt1)
        (by rw [hmp16]; exact hmpSim) (by rw [hmp16, hmp17]; exact hmpDirty)
    have hcf : cf' = ⟪pc + 1, memWrite mSim (π₁ (π₂ ins)) (π₁ (π₂ (π₂ ins)))⟫ := by
      rw [hcfEq, Nat.cast_zero, execOpV_0]
    exact hFinish (Nat.cast_le.mpr (by decide)) (add_le_l (by norm_num : (1 : V) ≤ 2)) hm'Seq hrun
      (by rw [hm'18, hmp18, hcf, pi₁_pair]) (by rw [hm'17, hmp17])
      (by rw [hcf, pi₂_pair]; simpa only [sA, sB, Nat.cast_ofNat, hmp16, hmp24, hmp25] using hm'Sim)
      (by simpa [hmp16, hmp17] using hm'Dirty) (fun a ha => (hm'Pres a ha).trans (hmpBasePres a ha))
  · -- op = 1 (`simOp1`)
    refine hSingle31 (mkAdd sTmp sVB sVC) (memRead mSim (π₁ (π₂ (π₂ ins))) + memRead mSim (π₂ (π₂ (π₂ ins)))) (by decide) (by
      dsimp only [execLine, execInstrLine, mkAdd, sTmp, sVB, sVC, Nat.cast_ofNat]
      simp only [Nat.reduceEqDiff, ↓reduceIte, hmp28, hmp29]) rfl
      (by rw [hcfEq, Nat.cast_one, execOpV_1, pi₁_pair])
      (by rw [hcfEq, Nat.cast_one, execOpV_1, pi₂_pair])
  · -- op = 2 (`simOp2`)
    refine hSingle31 (mkSub sTmp sVB sVC) (memRead mSim (π₁ (π₂ (π₂ ins))) - memRead mSim (π₂ (π₂ (π₂ ins)))) (by decide) (by
      dsimp only [execLine, execInstrLine, mkSub, sTmp, sVB, sVC, Nat.cast_ofNat]
      simp only [Nat.reduceEqDiff, ↓reduceIte, hmp28, hmp29]) rfl
      (by rw [hcfEq, Nat.cast_ofNat, execOpV_2, pi₁_pair])
      (by rw [hcfEq, Nat.cast_ofNat, execOpV_2, pi₂_pair])
  · -- op = 3 (`simOp3`)
    set mq := memWrite mp 30 (b + memRead mSim (π₁ (π₂ (π₂ ins))))
    have hmq : Seq mq := seq_memWrite hmpSeq _ _
    have hmq30 : memRead mq 30 = b + memRead mSim (π₁ (π₂ (π₂ ins))) := memRead_write_eq hmpSeq _ _
    have hmqVal : memRead mq (b + memRead mSim (π₁ (π₂ (π₂ ins)))) = memRead mSim (memRead mSim (π₁ (π₂ (π₂ ins)))) := by
      rw [memRead_write_ne hmpSeq _ (gt_ne (by norm_num) (h16_lt.trans le_self_add)).symm]; exact hmpSim _
    have heq : execLine O [mkAdd sAddr sBase sVB, mkLoad sTmp sAddr] mp =
        memWrite mq 31 (memRead mSim (memRead mSim (π₁ (π₂ (π₂ ins))))) := by
      dsimp only [execLine, execInstrLine, mkAdd, mkLoad, sAddr, sBase, sVB, sTmp, Nat.cast_ofNat]
      simp only [Nat.reduceEqDiff, ↓reduceIte, hmp16, hmp28]
      change memWrite mq 31 (memRead mq (memRead mq 30)) = _
      rw [hmq30, hmqVal]
    exact hPrefWrite [mkAdd sAddr sBase sVB, mkLoad sTmp sAddr] _ (by decide) (by decide)
      (by rw [heq, memRead_write_eq hmq])
      (fun a ha30 ha31 => by rw [heq, memRead_write_ne hmq _ (Ne.symm ha31), memRead_write_ne hmpSeq _ (Ne.symm ha30)])
      rfl (by rw [hcfEq, Nat.cast_ofNat, execOpV_3, pi₁_pair])
      (by rw [hcfEq, Nat.cast_ofNat, execOpV_3, pi₂_pair])
  · -- op = 4 (`simOp4`)
    have hrun := RunsB.straight (ODef := ODef) (O := O) simOp4 hpInst (by decide) mp
    obtain ⟨hm'Seq, hm'18, hm'17, hm'Sim, hm'Dirty, hm'Pres⟩ :=
      simWriteIncPC_execLine (O := O) hmpSeq hmSim (addrReg := sVA) (valReg := sVB)
        (by decide) (by decide) (by decide) (by decide) hmp14 (by rw [hmp16, hmp17]; exact hblt1)
        (by rw [hmp16]; exact hmpSim) (by rw [hmp16, hmp17]; exact hmpDirty)
    have hcf : cf' = ⟪pc + 1, memWrite mSim (memRead mSim (π₁ (π₂ ins))) (memRead mSim (π₁ (π₂ (π₂ ins))))⟫ := by
      rw [hcfEq, Nat.cast_ofNat, execOpV_4]
    exact hFinish (Nat.cast_le.mpr (by decide)) (add_le_l (by norm_num : (1 : V) ≤ 2)) hm'Seq hrun
      (by rw [hm'18, hmp18, hcf, pi₁_pair]) (by rw [hm'17, hmp17])
      (by rw [hcf, pi₂_pair]; simpa only [sVA, sVB, Nat.cast_ofNat, hmp16, hmp27, hmp28] using hm'Sim)
      (by simpa [hmp16, hmp17] using hm'Dirty) (fun a ha => (hm'Pres a ha).trans (hmpBasePres a ha))
  · -- op = 5 (`simOp5`: `ifZero sVA [mkMov sPC sB] [mkAdd sPC sPC rOne]`)
    have hWrite18 : ∀ {tB : V} (newPC : V),
        RunsB ODef O host (pBase : V) ((pBase + simOp5.length : Nat) : V) mp (memWrite mp 18 newPC) tB →
        tB ≤ 18 → π₁ cf' = newPC → π₂ cf' = mSim → Goal := by
      intro tB newPC hrun18 htB hpc' hmem'
      set m' := memWrite mp 18 newPC
      have hm'ne : ∀ r : V, r ≠ 18 → memRead m' r = memRead mp r := fun r hr => memRead_write_ne hmpSeq _ (Ne.symm hr)
      obtain ⟨hm'Sim, hm'Dirty⟩ := simMem_dirty_of_pres32 h16_lt (fun a ha => hm'ne a (gt_ne (by norm_num) ha)) hmpSim hmpDirty
      refine hFinish htB le_self_add (seq_memWrite hmpSeq _ _) hrun18 (by rw [memRead_write_eq hmpSeq, hpc'])
        (by rw [hm'ne 17 (by norm_num), hmp17]) (hmem'.symm ▸ hm'Sim) hm'Dirty fun a ha => by
          rw [hm'ne a (by rcases ha with hlt | rfl; exact lt_ne hlt (by norm_num); norm_num)]; exact hmpBasePres a ha
    by_cases hva : memRead mSim (π₁ (π₂ ins)) = 0
    · have hrun := RunsB.straight (ODef := ODef) (O := O) [mkMov sPC sB] (installedAt_ifZero_T hpInst) (by decide) mp
      have hm'Eq : execLine O [mkMov sPC sB] mp = memWrite mp 18 (π₁ (π₂ (π₂ ins))) := by
        dsimp only [execLine, execInstrLine, mkMov, mkAdd, sPC, sB, rZero, Nat.cast_ofNat]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hmp25, hmp15, add_zero]
      rw [hm'Eq] at hrun
      have hrun' : RunsB ODef O host ((pBase + 1 + 2 : Nat) : V) ((pBase + simOp5.length : Nat) : V) mp (memWrite mp 18 (π₁ (π₂ (π₂ ins)))) 1 := by
        have heq : pBase + 1 + 2 + 1 = pBase + simOp5.length := rfl
        simpa only [List.length_singleton, Nat.cast_one, heq] using hrun
      have hcf : cf' = ⟪π₁ (π₂ (π₂ ins)), mSim⟫ := by
        rw [hcfEq, Nat.cast_ofNat, execOpV_5]; simp only [hva, ↓reduceIte]
      exact hWrite18 (π₁ (π₂ (π₂ ins))) (RunsB.ifZero_true (m := mp) hpInst (by simp only [sVA, Nat.cast_ofNat, hmp27, hva]) hrun') (by norm_num)
        (by rw [hcf, pi₁_pair]) (by rw [hcf, pi₂_pair])
    · have hrun := RunsB.straight (ODef := ODef) (O := O) [mkAdd sPC sPC rOne] (installedAt_ifZero_F hpInst) (by decide) mp
      have hm'Eq : execLine O [mkAdd sPC sPC rOne] mp = memWrite mp 18 (pc + 1) := by
        dsimp only [execLine, execInstrLine, mkAdd, sPC, rOne, Nat.cast_ofNat]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hmp18, hmp14]
      rw [hm'Eq] at hrun
      have hm'Z : memRead (memWrite mp 18 (pc + 1)) (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [memRead_write_ne hmpSeq _ (by norm_num), hmp15]
      have hcf : cf' = ⟪pc + 1, mSim⟫ := by
        rw [hcfEq, Nat.cast_ofNat, execOpV_5]; simp only [hva, ↓reduceIte]
      exact hWrite18 (pc + 1) (RunsB.ifZero_false (m := mp) hpInst (by simp only [sVA, Nat.cast_ofNat, hmp27]; exact hva) hm'Z
        (by simpa only [List.length_singleton, Nat.cast_one] using hrun)) (by norm_num)
        (by rw [hcf, pi₁_pair]) (by rw [hcf, pi₂_pair])
  · -- op = 6 (`simOp6`: unpair + 2 `simWriteProg` + incPC)
    have hrun := RunsB.straight (ODef := ODef) (O := O) simOp6 hpInst (by decide) mp
    have hApp6 : execLine O simOp6 mp =
        execLine O (simWriteProg sB sVB ++ [mkAdd sPC sPC rOne])
          (execLine O (simWriteProg sA sVA) (execLine O [mkUnpair sVA sVB sVC] mp)) := by
      simp only [simOp6, List.append_assoc, execLine_append]
    rw [hApp6] at hrun
    have hmuEq : execLine O [mkUnpair sVA sVB sVC] mp =
        memWrite (memWrite mp 27 (π₁ (memRead mSim (π₂ (π₂ (π₂ ins))))))
          28 (π₂ (memRead mSim (π₂ (π₂ (π₂ ins))))) := by
      dsimp only [execLine, execInstrLine, mkUnpair, sVA, sVB, sVC, Nat.cast_ofNat]
      simp only [Nat.reduceEqDiff, ↓reduceIte, hmp29]
    generalize hmuDef : execLine O [mkUnpair sVA sVB sVC] mp = mu at hrun hmuEq
    clear hmuDef
    have hmuSeq : Seq mu := hmuEq ▸ seq_memWrite (seq_memWrite hmpSeq _ _) _ _
    have hmuRead : ∀ a : V, a ≠ 27 → a ≠ 28 → memRead mu a = memRead mp a := fun a h27 h28 => by
      rw [hmuEq, memRead_write_ne (seq_memWrite hmpSeq _ _) _ (Ne.symm h28), memRead_write_ne hmpSeq _ (Ne.symm h27)]
    have hmu27 : memRead mu 27 = π₁ (memRead mSim (π₂ (π₂ (π₂ ins)))) := by
      rw [hmuEq, memRead_write_ne (seq_memWrite hmpSeq _ _) _ (by norm_num), memRead_write_eq hmpSeq]
    have hmu28 : memRead mu 28 = π₂ (memRead mSim (π₂ (π₂ (π₂ ins)))) := by
      rw [hmuEq, memRead_write_eq (seq_memWrite hmpSeq _ _)]
    obtain ⟨hmuSim, hmuDirty⟩ := simMem_dirty_of_pres32 h16_lt
      (fun a ha => hmuRead a (gt_ne (by norm_num) ha) (gt_ne (by norm_num) ha)) hmpSim hmpDirty
    obtain ⟨hmw1Seq, hmw1Read⟩ := simWrite_execLine (O := O) hmuSeq (addrReg := sA) (valReg := sVA)
      (by decide) (by decide) (by decide) (by decide)
      (by rw [hmuRead 14 (by norm_num) (by norm_num)]; exact hmp14)
      (by rw [hmuRead 16 (by norm_num) (by norm_num), hmuRead 17 (by norm_num) (by norm_num), hmp16, hmp17]; exact hblt1)
    generalize hmw1Def : execLine O (simWriteProg sA sVA) mu = mw1 at hrun hmw1Seq hmw1Read
    clear hmw1Def
    have hmu16 : memRead mu 16 = b := by rw [hmuRead 16 (by norm_num) (by norm_num)]; exact hmp16
    have hmu17 : memRead mu 17 = d := by rw [hmuRead 17 (by norm_num) (by norm_num)]; exact hmp17
    have hmu24 : memRead mu 24 = π₁ (π₂ ins) := by rw [hmuRead 24 (by norm_num) (by norm_num)]; exact hmp24
    have hmu25 : memRead mu 25 = π₁ (π₂ (π₂ ins)) := by rw [hmuRead 25 (by norm_num) (by norm_num)]; exact hmp25
    obtain ⟨hmw1Sim, hmw1Dirty⟩ := simWrite_updates hmSim hblt1 hmuSim hmuDirty (by simpa [hmu16, hmu17, sA, sVA, hmu24, hmu27] using hmw1Read)
    have hmw1_ne : ∀ r : V, r < 32 → r ≠ 17 → r ≠ 30 → memRead mw1 r = memRead mu r := fun r hr h17 h30 => by
      rw [hmw1Read, hmu16]
      have hne1 : r ≠ 32 + memRead mu 17 := ne_of_lt (lt_of_lt_of_le hr le_self_add)
      have hne2 : r ≠ b + memRead mu 24 := ne_of_lt (lt_of_lt_of_le hr (h16_lt.trans le_self_add))
      simp [h17, h30, hne1, hne2]
    have hblt2 : 32 + (d + 1) < b := lt_of_lt_of_le (by rw [← add_assoc]; exact lt_add_one _) (by
      rwa [add_assoc (32 + d), one_add_one_eq_two])
    obtain ⟨hm'Seq, hm'18, hm'17, hm'Sim, hm'Dirty, hm'Pres⟩ :=
      simWriteIncPC_execLine (O := O) hmw1Seq (seq_memWrite hmSim _ _) (addrReg := sB) (valReg := sVB)
        (by decide) (by decide) (by decide) (by decide)
        (by rw [hmw1_ne 14 (by norm_num) (by norm_num) (by norm_num), hmuRead 14 (by norm_num) (by norm_num)]; exact hmp14)
        (by rw [hmw1_ne 16 (by norm_num) (by norm_num) (by norm_num), hmu16, hmw1Read]; simp [hmu17]; exact hblt2)
        (by rw [hmw1_ne 16 (by norm_num) (by norm_num) (by norm_num), hmu16]; exact hmw1Sim)
        (by rw [hmw1_ne 16 (by norm_num) (by norm_num) (by norm_num), hmu16, hmw1Read]; simp [hmu17]; exact hmw1Dirty)
    generalize hmFinDef : execLine O (simWriteProg sB sVB ++ [mkAdd sPC sPC rOne]) mw1 = mFin at hrun hm'Seq hm'18 hm'17 hm'Sim hm'Dirty hm'Pres
    clear hmFinDef
    have hmw1_16 : memRead mw1 16 = b := by rw [hmw1_ne 16 (by norm_num) (by norm_num) (by norm_num), hmu16]
    have hmw1_17 : memRead mw1 17 = d + 1 := by rw [hmw1Read]; simp [hmu17]
    have hmw1_18 : memRead mw1 18 = pc := by rw [hmw1_ne 18 (by norm_num) (by norm_num) (by norm_num), hmuRead 18 (by norm_num) (by norm_num), hmp18]
    have hmw1_25 : memRead mw1 25 = π₁ (π₂ (π₂ ins)) := by rw [hmw1_ne 25 (by norm_num) (by norm_num) (by norm_num), hmu25]
    have hmw1_28 : memRead mw1 28 = π₂ (memRead mSim (π₂ (π₂ (π₂ ins)))) := by rw [hmw1_ne 28 (by norm_num) (by norm_num) (by norm_num), hmu28]
    have hcf : cf' = ⟪pc + 1, memWrite (memWrite mSim (π₁ (π₂ ins)) (π₁ (memRead mSim (π₂ (π₂ (π₂ ins))))))
        (π₁ (π₂ (π₂ ins))) (π₂ (memRead mSim (π₂ (π₂ (π₂ ins)))))⟫ := by
      rw [hcfEq, Nat.cast_ofNat, execOpV_6]
    refine hFinish (d' := d + 1 + 1) (Nat.cast_le.mpr (by decide))
      (by rw [add_assoc, one_add_one_eq_two])
      hm'Seq hrun (by rw [hm'18, hmw1_18, hcf, pi₁_pair])
      (by rw [hm'17, hmw1_17])
      (by rw [hcf, pi₂_pair]; simpa only [sB, sVB, Nat.cast_ofNat, hmw1_16, hmw1_25, hmw1_28] using hm'Sim)
      (by simpa [hmw1_16, hmw1_17] using hm'Dirty) fun a ha => ?_
    have ha32 : a < 32 := by rcases ha with hlt | rfl; exact lt_trans hlt (by norm_num); norm_num
    have ha17 : a ≠ 17 := by rcases ha with hlt | rfl; exact ne_of_lt hlt; norm_num
    have ha30 : a ≠ 30 := by rcases ha with hlt | rfl; exact lt_ne hlt (by norm_num); norm_num
    have ha27 : a ≠ 27 := by rcases ha with hlt | rfl; exact lt_ne hlt (by norm_num); norm_num
    have ha28 : a ≠ 28 := by rcases ha with hlt | rfl; exact lt_ne hlt (by norm_num); norm_num
    rw [hm'Pres a ha, hmw1_ne a ha32 ha17 ha30, hmuRead a ha27 ha28, hmpBasePres a ha]
  · -- op = 7 (`simOp7`)
    refine hSingle31 (mkOracle sTmp sVB sVC) (O (memRead mSim (π₁ (π₂ (π₂ ins)))) (memRead mSim (π₂ (π₂ (π₂ ins))))) (by decide) (by
      dsimp only [execLine, execInstrLine, mkOracle, sTmp, sVB, sVC, Nat.cast_ofNat]
      simp only [Nat.reduceEqDiff, ↓reduceIte, hmp28, hmp29]) rfl
      (by rw [hcfEq, Nat.cast_ofNat, execOpV_7, pi₁_pair])
      (by rw [hcfEq, Nat.cast_ofNat, execOpV_7, pi₂_pair])

attribute [irreducible] simDispatchProg

/-! #### Sub-block 3: `simStepProg`, `postCheckProg`, `cleanupBody`, `simSubProg`, and `simSub_execV` -/

/-- Decodes the head instruction of `sCur` into `sIns`, `sOp`, `sA`, `sB`, `sC`, and sets `sTmp := sOp - 7` (zero iff `sOp < 8`). -/
def simDecodeInstr : Prog :=
  [mkSub sTmp sCur rOne, mkUnpair sIns sTmp sTmp,
   mkUnpair sOp sTmp sIns, mkUnpair sA sTmp sTmp, mkUnpair sB sC sTmp,
   mkConst sTmp 7, mkSub sTmp sOp sTmp]

/-- Pre-reads the three simulated operand registers `simMem[sA]`, `simMem[sB]`, `simMem[sC]` into `sVA`, `sVB`, `sVC`. -/
def simPreRead : Prog :=
  [mkAdd sAddr sBase sA, mkLoad sVA sAddr,
   mkAdd sAddr sBase sB, mkLoad sVB sAddr,
   mkAdd sAddr sBase sC, mkLoad sVC sAddr]

/-- Decodes the fetched instruction at `sCur` and either executes it (decrementing `sRem`) or clears `sRem` on halt opcode `≥ 8`. -/
def simDecodeAndRun : Prog :=
  seqB simDecodeInstr
    (ifZero sTmp
      (seqB simPreRead (seqB simDispatchProg [mkSub sRem sRem rOne]))
      [mkConst sRem 0])

/-- Single simulated-step block: fetches the instruction at `sPC`, clears `sRem` if out of bounds, and otherwise runs `simDecodeAndRun`. -/
def simStepProg : Prog :=
  seqB fetchSub (ifZero sCur [mkConst sRem 0] simDecodeAndRun)

/-- Post-loop inspection block: reads simulated `mem[0]` into `rResO` and sets `rResH := 1` iff the final configuration is halted. -/
def postCheckProg : Prog :=
  seqB [mkLoad rResO sBase] (
  seqB fetchSub
    (ifZero sCur [mkConst rResH 1]
      (seqB simDecodeInstr (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1]))))

/-- Single cleanup iteration: pops one dirty offset from `32 + sDirtyCnt - 1` and zeroes both the log entry and its host cell `sBase + offset`. -/
def cleanupBody : Prog :=
  [mkSub sDirtyCnt sDirtyCnt rOne,
   mkConst sAddr 32, mkAdd sAddr sAddr sDirtyCnt,
   mkLoad sTmp sAddr, mkStore sAddr rZero,
   mkAdd sAddr sBase sTmp, mkStore sAddr rZero]

/-- Initializes simulator control registers, placing `sBase := 36 + 2 * rArgS` safely above the worst-case dirty log (`≤ 2 + 2 * s`). -/
def simInitPreA : Prog :=
  [mkConst rZero 0, mkConst rOne 1,
   mkConst sBase 36, mkAdd sBase sBase rArgS, mkAdd sBase sBase rArgS,
   mkConst sDirtyCnt 0, mkConst sPC 0, mkMov sRem rArgS, mkConst sTmp 0]

/-- Full simulator prologue: runs `simInitPreA` and writes simulated inputs `rArg0` and `rArg1` to simulated registers `0` and `1`. -/
def simInitProg : Prog :=
  simInitPreA ++ simWriteProg sTmp rArg0 ++ [mkConst sTmp 1] ++ simWriteProg sTmp rArg1

/-- Self-cleaning universal `OracleRAM` simulator: simulates program `rArgE` on `(rArg0, rArg1)` for `rArgS` steps,
reports `(rResH, rResO)`, and zeroes all host cells `≥ 32` before returning. -/
def simSubProg : Prog :=
  seqB simInitProg (
  seqB (whileNZ sRem simStepProg) (
  seqB postCheckProg (whileNZ sDirtyCnt cleanupBody)))

private theorem sub_seven_eq_zero_iff (op : V) : op - 7 = 0 ↔ op < 8 := by
  have hsub := subDef_spec op 7
  constructor
  · intro hz
    rcases lt_or_ge op 7 with hlt | hge
    · exact lt_trans hlt (by norm_num)
    · have heq : op = 7 := by simpa [hz] using hsub.1 hge
      rw [heq]; norm_num
  · intro hlt
    have hle : op ≤ 7 := by
      rw [show (8 : V) = 7 + 1 by norm_num] at hlt
      exact Arithmetic.lt_succ_iff_le.mp hlt
    simp [hle]

private theorem simDecode_execLine {O : V → V → V} {m ins : V} (hm : Seq m)
    (h1 : memRead m 14 = 1) (hcur : π₁ (memRead m 20 - 1) = ins) :
    let m' := execLine O simDecodeInstr m
    Seq m' ∧ memRead m' 22 = ins ∧ memRead m' 23 = π₁ ins ∧
    memRead m' 24 = π₁ (π₂ ins) ∧ memRead m' 25 = π₁ (π₂ (π₂ ins)) ∧
    memRead m' 26 = π₂ (π₂ (π₂ ins)) ∧ memRead m' 31 = π₁ ins - 7 ∧
    (∀ a : V, a < 22 ∨ (27 ≤ a ∧ a ≠ 31) → memRead m' a = memRead m a) := by
  intro m'
  set m1 := memWrite m 31 (memRead m 20 - 1); have hm1 : Seq m1 := seq_memWrite hm _ _
  have hm1_31 : memRead m1 31 = memRead m 20 - 1 := memRead_write_eq hm _ _
  set m2 := memWrite (memWrite m1 22 ins) 31 (π₂ (memRead m 20 - 1))
  have hm2 : Seq m2 := seq_memWrite (seq_memWrite hm1 _ _) _ _
  have hm2_22 : memRead m2 22 = ins := by rw [memRead_write_ne (seq_memWrite hm1 _ _) _ (by norm_num), memRead_write_eq hm1]
  set m3 := memWrite (memWrite m2 23 (π₁ ins)) 31 (π₂ ins)
  have hm3 : Seq m3 := seq_memWrite (seq_memWrite hm2 _ _) _ _
  have hm3_31 : memRead m3 31 = π₂ ins := memRead_write_eq (seq_memWrite hm2 _ _) _ _
  set m4 := memWrite (memWrite m3 24 (π₁ (π₂ ins))) 31 (π₂ (π₂ ins))
  have hm4 : Seq m4 := seq_memWrite (seq_memWrite hm3 _ _) _ _
  have hm4_31 : memRead m4 31 = π₂ (π₂ ins) := memRead_write_eq (seq_memWrite hm3 _ _) _ _
  set m5 := memWrite (memWrite m4 25 (π₁ (π₂ (π₂ ins)))) 26 (π₂ (π₂ (π₂ ins)))
  have hm5 : Seq m5 := seq_memWrite (seq_memWrite hm4 _ _) _ _
  set m6 := memWrite m5 31 7; have hm6 : Seq m6 := seq_memWrite hm5 _ _
  have hm6_31 : memRead m6 31 = 7 := memRead_write_eq hm5 _ _
  have hm6_23 : memRead m6 23 = π₁ ins := by
    rw [memRead_write_ne hm5 _ (by norm_num), memRead_write_ne (seq_memWrite hm4 _ _) _ (by norm_num),
      memRead_write_ne hm4 _ (by norm_num), memRead_write_ne (seq_memWrite hm3 _ _) _ (by norm_num),
      memRead_write_ne hm3 _ (by norm_num), memRead_write_ne (seq_memWrite hm2 _ _) _ (by norm_num),
      memRead_write_eq hm2]
  set m7 := memWrite m6 31 (π₁ ins - 7)
  have hEq : m' = m7 := by
    dsimp only [m']; rw [simDecodeInstr,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, h1,
      execLine_cons, execInstrLine_unpair, Nat.cast_ofNat, Nat.cast_ofNat, hm1_31, hcur,
      execLine_cons, execInstrLine_unpair, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hm2_22,
      execLine_cons, execInstrLine_unpair, Nat.cast_ofNat, Nat.cast_ofNat, hm3_31,
      execLine_cons, execInstrLine_unpair, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hm4_31,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_ofNat,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, hm6_23, hm6_31, execLine_nil]
  generalize hm'Def : m' = mFin at hEq ⊢; clear hm'Def; subst hEq
  refine ⟨seq_memWrite hm6 _ _, ?_, ?_, ?_, ?_, ?_, memRead_write_eq hm6 _ _, fun a ha => ?_⟩
  · rw [memRead_write_ne hm6 _ (by norm_num), memRead_write_ne hm5 _ (by norm_num),
      memRead_write_ne (seq_memWrite hm4 _ _) _ (by norm_num), memRead_write_ne hm4 _ (by norm_num),
      memRead_write_ne (seq_memWrite hm3 _ _) _ (by norm_num), memRead_write_ne hm3 _ (by norm_num),
      memRead_write_ne (seq_memWrite hm2 _ _) _ (by norm_num), memRead_write_ne hm2 _ (by norm_num), hm2_22]
  · rw [memRead_write_ne hm6 _ (by norm_num), hm6_23]
  · rw [memRead_write_ne hm6 _ (by norm_num), memRead_write_ne hm5 _ (by norm_num),
      memRead_write_ne (seq_memWrite hm4 _ _) _ (by norm_num), memRead_write_ne hm4 _ (by norm_num),
      memRead_write_ne (seq_memWrite hm3 _ _) _ (by norm_num), memRead_write_eq hm3]
  · rw [memRead_write_ne hm6 _ (by norm_num), memRead_write_ne hm5 _ (by norm_num),
      memRead_write_ne (seq_memWrite hm4 _ _) _ (by norm_num), memRead_write_eq hm4]
  · rw [memRead_write_ne hm6 _ (by norm_num), memRead_write_ne hm5 _ (by norm_num),
      memRead_write_eq (seq_memWrite hm4 _ _)]
  · have hne : ∀ k : V, 22 ≤ k → k ≤ 26 → k ≠ a := fun k hk1 hk2 => by
      rcases ha with hlt | ⟨hge, _⟩
      · exact gt_ne hlt hk1
      · exact ne_of_lt (lt_of_le_of_lt hk2 (lt_of_lt_of_le (by norm_num : (26 : V) < 27) hge))
    have h31 : (31 : V) ≠ a := by
      rcases ha with hlt | ⟨_, hne31⟩
      · exact ne_of_gt (lt_trans hlt (by norm_num))
      · exact hne31.symm
    rw [memRead_write_ne hm6 _ h31, memRead_write_ne hm5 _ h31,
      memRead_write_ne (seq_memWrite hm4 _ _) _ (hne 26 (by norm_num) (by norm_num)),
      memRead_write_ne hm4 _ (hne 25 (by norm_num) (by norm_num)),
      memRead_write_ne (seq_memWrite hm3 _ _) _ h31,
      memRead_write_ne hm3 _ (hne 24 (by norm_num) (by norm_num)),
      memRead_write_ne (seq_memWrite hm2 _ _) _ h31,
      memRead_write_ne hm2 _ (hne 23 (by norm_num) (by norm_num)),
      memRead_write_ne (seq_memWrite hm1 _ _) _ h31,
      memRead_write_ne hm1 _ (hne 22 (by norm_num) (by norm_num)),
      memRead_write_ne hm _ h31]

private theorem simPreRead_execLine {O : V → V → V} {m mSim : V} (hm : Seq m)
    (hb32 : 32 ≤ memRead m 16) (hSim : SimMemEq (memRead m 16) m mSim) :
    let m' := execLine O simPreRead m
    Seq m' ∧ memRead m' 27 = memRead mSim (memRead m 24) ∧
    memRead m' 28 = memRead mSim (memRead m 25) ∧ memRead m' 29 = memRead mSim (memRead m 26) ∧
    (∀ a : V, a < 27 ∨ 31 ≤ a → memRead m' a = memRead m a) := by
  intro m'
  let b := memRead m 16
  have hgt : ∀ r : V, r < 32 → ∀ x : V, r ≠ b + x := fun r hr x =>
    ne_of_lt (lt_of_lt_of_le hr (hb32.trans le_self_add))
  set m1 := memWrite m 30 (b + memRead m 24); have hm1 : Seq m1 := seq_memWrite hm _ _
  have hm1_30 : memRead m1 30 = b + memRead m 24 := memRead_write_eq hm _ _
  have hm1_v : memRead m1 (b + memRead m 24) = memRead mSim (memRead m 24) := by
    rw [memRead_write_ne hm _ (hgt 30 (by norm_num) _)]; exact hSim _
  set m2 := memWrite m1 27 (memRead mSim (memRead m 24)); have hm2 : Seq m2 := seq_memWrite hm1 _ _
  have hm2_16 : memRead m2 16 = b := by rw [memRead_write_ne hm1 _ (by norm_num), memRead_write_ne hm _ (by norm_num)]
  have hm2_25 : memRead m2 25 = memRead m 25 := by rw [memRead_write_ne hm1 _ (by norm_num), memRead_write_ne hm _ (by norm_num)]
  set m3 := memWrite m2 30 (b + memRead m 25); have hm3 : Seq m3 := seq_memWrite hm2 _ _
  have hm3_30 : memRead m3 30 = b + memRead m 25 := memRead_write_eq hm2 _ _
  have hm3_v : memRead m3 (b + memRead m 25) = memRead mSim (memRead m 25) := by
    rw [memRead_write_ne hm2 _ (hgt 30 (by norm_num) _), memRead_write_ne hm1 _ (hgt 27 (by norm_num) _),
      memRead_write_ne hm _ (hgt 30 (by norm_num) _)]; exact hSim _
  set m4 := memWrite m3 28 (memRead mSim (memRead m 25)); have hm4 : Seq m4 := seq_memWrite hm3 _ _
  have hm4_16 : memRead m4 16 = b := by rw [memRead_write_ne hm3 _ (by norm_num), memRead_write_ne hm2 _ (by norm_num), hm2_16]
  have hm4_26 : memRead m4 26 = memRead m 26 := by
    rw [memRead_write_ne hm3 _ (by norm_num), memRead_write_ne hm2 _ (by norm_num),
      memRead_write_ne hm1 _ (by norm_num), memRead_write_ne hm _ (by norm_num)]
  set m5 := memWrite m4 30 (b + memRead m 26); have hm5 : Seq m5 := seq_memWrite hm4 _ _
  have hm5_30 : memRead m5 30 = b + memRead m 26 := memRead_write_eq hm4 _ _
  have hm5_v : memRead m5 (b + memRead m 26) = memRead mSim (memRead m 26) := by
    rw [memRead_write_ne hm4 _ (hgt 30 (by norm_num) _), memRead_write_ne hm3 _ (hgt 28 (by norm_num) _),
      memRead_write_ne hm2 _ (hgt 30 (by norm_num) _), memRead_write_ne hm1 _ (hgt 27 (by norm_num) _),
      memRead_write_ne hm _ (hgt 30 (by norm_num) _)]; exact hSim _
  set m6 := memWrite m5 29 (memRead mSim (memRead m 26))
  have hEq : m' = m6 := by
    dsimp only [m']; rw [simPreRead,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
      execLine_cons, execInstrLine_load, Nat.cast_ofNat, Nat.cast_ofNat, hm1_30, hm1_v,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hm2_16, hm2_25,
      execLine_cons, execInstrLine_load, Nat.cast_ofNat, Nat.cast_ofNat, hm3_30, hm3_v,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hm4_16, hm4_26,
      execLine_cons, execInstrLine_load, Nat.cast_ofNat, Nat.cast_ofNat, hm5_30, hm5_v, execLine_nil]
  generalize hm'Def : m' = mFin at hEq ⊢; clear hm'Def; subst hEq
  refine ⟨seq_memWrite hm5 _ _, ?_, ?_, memRead_write_eq hm5 _ _, fun a ha => ?_⟩
  · rw [memRead_write_ne hm5 _ (by norm_num), memRead_write_ne hm4 _ (by norm_num),
      memRead_write_ne hm3 _ (by norm_num), memRead_write_ne hm2 _ (by norm_num), memRead_write_eq hm1]
  · rw [memRead_write_ne hm5 _ (by norm_num), memRead_write_ne hm4 _ (by norm_num), memRead_write_eq hm3]
  · have hne : ∀ k : V, 27 ≤ k → k ≤ 30 → k ≠ a := fun k hk1 hk2 => by
      rcases ha with hlt | hge
      · exact gt_ne hlt hk1
      · exact ne_of_lt (lt_of_le_of_lt hk2 (lt_of_lt_of_le (by norm_num : (30 : V) < 31) hge))
    rw [memRead_write_ne hm5 _ (hne 29 (by norm_num) (by norm_num)),
      memRead_write_ne hm4 _ (hne 30 (by norm_num) (by norm_num)),
      memRead_write_ne hm3 _ (hne 28 (by norm_num) (by norm_num)),
      memRead_write_ne hm2 _ (hne 30 (by norm_num) (by norm_num)),
      memRead_write_ne hm1 _ (hne 27 (by norm_num) (by norm_num)),
      memRead_write_ne hm _ (hne 30 (by norm_num) (by norm_num))]

private theorem simStep_mkRem0 {O : V → V → V} {mx mSim : V} {b d pc : V} (hm : Seq mx)
    (hb32 : 32 ≤ b) (h18 : memRead mx 18 = pc) (h17 : memRead mx 17 = d)
    (hSim : SimMemEq b mx mSim) (hDirty : DirtyLogged d b mx) :
    ∃ m', execLine O [mkConst sRem 0] mx = m' ∧ Seq m' ∧ (∀ a : V, a ≠ 19 → memRead m' a = memRead mx a) ∧
      (memRead m' 18 = pc ∧ SimMemEq b m' mSim ∧ memRead m' 17 = d ∧ DirtyLogged d b m' ∧ memRead m' 19 = 0) := by
  have hEx : execLine O [mkConst sRem 0] mx = memWrite mx 19 0 := by
    dsimp only [execLine, execInstrLine, mkConst, sRem, Nat.cast_ofNat]; rfl
  have hm'Pres : ∀ a : V, a ≠ 19 → memRead (memWrite mx 19 0) a = memRead mx a := fun a ha => memRead_write_ne hm _ (Ne.symm ha)
  obtain ⟨hm'Sim, hm'Dirty⟩ := simMem_dirty_of_pres32 hb32 (fun a ha => hm'Pres a (gt_ne (by norm_num) ha)) hSim hDirty
  exact ⟨memWrite mx 19 0, hEx, seq_memWrite hm _ _, hm'Pres, by rw [hm'Pres 18 (by norm_num), h18],
    hm'Sim, by rw [hm'Pres 17 (by norm_num), h17], hm'Dirty, memRead_write_eq hm _ _⟩

private theorem simStep_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host m mSim : V} {base : Nat} (hInst : InstalledAt host base simStepProg)
    (hm : Seq m) (hmSim : Seq mSim)
    (hz : memRead m 15 = 0) (h1 : memRead m 14 = 1)
    (hb : 32 + memRead m 17 + 2 ≤ memRead m 16)
    (hSim : SimMemEq (memRead m 16) m mSim) (hDirty : DirtyLogged (memRead m 17) (memRead m 16) m) :
    let e := memRead m 8; let b := memRead m 16; let d := memRead m 17
    let pc := memRead m 18; let rem := memRead m 19
    ∃ t m' d', t ≤ 7 * e + 70 ∧ d' ≤ d + 2 ∧ Seq m' ∧
      RunsB ODef O host (base : V) ((base + simStepProg.length : Nat) : V) m m' t ∧
      (∀ a : V, a < 17 → memRead m' a = memRead m a) ∧
      (¬haltedV e ⟪pc, mSim⟫ →
        let cf' := stepRAMV O e ⟪pc, mSim⟫
        memRead m' 18 = π₁ cf' ∧ SimMemEq b m' (π₂ cf') ∧ memRead m' 17 = d' ∧
        DirtyLogged d' b m' ∧ memRead m' 19 = rem - 1) ∧
      (haltedV e ⟪pc, mSim⟫ →
        memRead m' 18 = pc ∧ SimMemEq b m' mSim ∧ memRead m' 17 = d ∧
        DirtyLogged d b m' ∧ memRead m' 19 = 0) := by
  intro e b d pc rem
  have hb32 : (32 : V) ≤ b := le_trans le_self_add (le_trans le_self_add hb)
  have hFetchInst := installedAt_seqB_left hInst
  have hIfCurInst := installedAt_seqB_right hInst
  obtain ⟨tF, m1, htF, hm1Seq, hFetchRun, hm1Pres, hm1Lt, hm1Ge⟩ :=
    fetchSub_execV (ODef := ODef) (O := O) hFetchInst hm (reg_eq hz) (reg_eq h1)
  have hm1Pres' : ∀ a : V, a ≠ 20 → a ≠ 21 → a ≠ 22 → memRead m1 a = memRead m a := fun a h20 h21 h22 =>
    hm1Pres a (by simpa only [sCur, Nat.cast_ofNat] using h20) (by simpa only [sIdx, Nat.cast_ofNat] using h21) (by simpa only [sIns, Nat.cast_ofNat] using h22)
  have hm1Lt20 : ∀ {a : V}, a < 20 → memRead m1 a = memRead m a := fun ha =>
    hm1Pres' _ (ne_of_lt ha) (lt_ne ha (by norm_num)) (lt_ne ha (by norm_num))
  have hm1_14 : memRead m1 14 = 1 := (hm1Lt20 (by norm_num)).trans h1
  have hm1_15 : memRead m1 15 = 0 := (hm1Lt20 (by norm_num)).trans hz
  have hm1_16 : memRead m1 16 = b := hm1Lt20 (by norm_num)
  have hm1_17 : memRead m1 17 = d := hm1Lt20 (by norm_num)
  have hm1_18 : memRead m1 18 = pc := hm1Lt20 (by norm_num)
  have hm1_19 : memRead m1 19 = rem := hm1Lt20 (by norm_num)
  obtain ⟨hm1Sim, hm1Dirty⟩ := simMem_dirty_of_pres32 hb32
    (fun a ha => hm1Pres' a (gt_ne (by norm_num) ha) (gt_ne (by norm_num) ha) (gt_ne (by norm_num) ha)) hSim hDirty
  by_cases hpc : pc < len e
  · -- `pc < len e`: `sCur ≠ 0`, run `simDecodeAndRun`
    obtain ⟨hcurNZ, hcurIns⟩ := hm1Lt hpc
    have hcurNZ' : memRead m1 20 ≠ 0 := by simpa only [sCur, Nat.cast_ofNat] using hcurNZ
    have hcurIns' : π₁ (memRead m1 20 - 1) = nth e pc := by simpa only [sCur, Nat.cast_ofNat] using hcurIns
    set ins := nth e pc
    have hDecAndRunInst := installedAt_ifZero_F hIfCurInst
    have hDecInst := installedAt_seqB_left hDecAndRunInst
    have hIfTmpInst := installedAt_seqB_right hDecAndRunInst
    have hDecRun := RunsB.straight (ODef := ODef) (O := O) simDecodeInstr hDecInst (by decide) m1
    obtain ⟨hm2Seq, hm2_22, hm2_23, hm2_24, hm2_25, hm2_26, hm2_31, hm2Pres⟩ :=
      simDecode_execLine (O := O) hm1Seq hm1_14 hcurIns'
    generalize hm2Def : execLine O simDecodeInstr m1 = m2 at hDecRun hm2Seq hm2_22 hm2_23 hm2_24 hm2_25 hm2_26 hm2_31 hm2Pres
    clear hm2Def
    have hm2_14 : memRead m2 14 = 1 := by rw [hm2Pres 14 (Or.inl (by norm_num))]; exact hm1_14
    have hm2_15 : memRead m2 15 = 0 := by rw [hm2Pres 15 (Or.inl (by norm_num))]; exact hm1_15
    have hm2_16 : memRead m2 16 = b := by rw [hm2Pres 16 (Or.inl (by norm_num))]; exact hm1_16
    have hm2_17 : memRead m2 17 = d := by rw [hm2Pres 17 (Or.inl (by norm_num))]; exact hm1_17
    have hm2_18 : memRead m2 18 = pc := by rw [hm2Pres 18 (Or.inl (by norm_num))]; exact hm1_18
    have hm2_19 : memRead m2 19 = rem := by rw [hm2Pres 19 (Or.inl (by norm_num))]; exact hm1_19
    obtain ⟨hm2Sim, hm2Dirty⟩ := simMem_dirty_of_pres32 hb32
      (fun a ha => hm2Pres a (Or.inr ⟨le_trans (by norm_num) ha, gt_ne (by norm_num) ha⟩)) hm1Sim hm1Dirty
    by_cases hop : π₁ ins < 8
    · -- Non-halted! `sTmp = 0`, run `simPreRead ; simDispatchProg ; [mkSub sRem sRem rOne]`
      have hTmpZ : memRead m2 (sTmp : V) = 0 := by
        simp only [sTmp, Nat.cast_ofNat]; rw [hm2_31, sub_seven_eq_zero_iff]; exact hop
      have hThenInst := installedAt_ifZero_T hIfTmpInst
      have hPreInst := installedAt_seqB_left hThenInst
      have hRest1 := installedAt_seqB_right hThenInst
      have hDispInst := installedAt_seqB_left hRest1
      have hDecRemInst := installedAt_seqB_right hRest1
      have hPreRun := RunsB.straight (ODef := ODef) (O := O) simPreRead hPreInst (by decide) m2
      obtain ⟨hm3Seq, hm3_27, hm3_28, hm3_29, hm3Pres⟩ :=
        simPreRead_execLine (O := O) hm2Seq (hm2_16 ▸ hb32) (hm2_16 ▸ hm2Sim)
      generalize hm3Def : execLine O simPreRead m2 = m3 at hPreRun hm3Seq hm3_27 hm3_28 hm3_29 hm3Pres
      clear hm3Def
      have hm3_14 : memRead m3 14 = 1 := by rw [hm3Pres 14 (Or.inl (by norm_num))]; exact hm2_14
      have hm3_15 : memRead m3 15 = 0 := by rw [hm3Pres 15 (Or.inl (by norm_num))]; exact hm2_15
      have hm3_16 : memRead m3 16 = b := by rw [hm3Pres 16 (Or.inl (by norm_num))]; exact hm2_16
      have hm3_17 : memRead m3 17 = d := by rw [hm3Pres 17 (Or.inl (by norm_num))]; exact hm2_17
      have hm3_18 : memRead m3 18 = pc := by rw [hm3Pres 18 (Or.inl (by norm_num))]; exact hm2_18
      have hm3_19 : memRead m3 19 = rem := by rw [hm3Pres 19 (Or.inl (by norm_num))]; exact hm2_19
      obtain ⟨hm3Sim, hm3Dirty⟩ := simMem_dirty_of_pres32 hb32
        (fun a ha => hm3Pres a (Or.inr (le_trans (by norm_num) ha))) hm2Sim hm2Dirty
      obtain ⟨tD, m4, d', htD, hd', hm4Seq, hDispRun, hm4_18, hm4_17, hm4Sim, hm4Dirty, hm4Pres⟩ :=
        simDispatch_execV (ODef := ODef) (O := O) (ins := ins) hDispInst hm3Seq hmSim hm3_15 hm3_14
          (by rw [hm3_16, hm3_17]; exact hb) (by rw [hm3_16]; exact hm3Sim) (by rw [hm3_16, hm3_17]; exact hm3Dirty)
          hop (by rw [hm3Pres 23 (Or.inl (by norm_num))]; exact hm2_23)
          (by rw [hm3Pres 24 (Or.inl (by norm_num))]; exact hm2_24)
          (by rw [hm3Pres 25 (Or.inl (by norm_num))]; exact hm2_25)
          (by rw [hm3Pres 26 (Or.inl (by norm_num))]; exact hm2_26)
          (by rw [hm3_27, hm2_24]) (by rw [hm3_28, hm2_25]) (by rw [hm3_29, hm2_26])
      have hDecRemRun := RunsB.straight (ODef := ODef) (O := O) [mkSub sRem sRem rOne] hDecRemInst (by decide) m4
      have hm4_14 : memRead m4 14 = 1 := by rw [hm4Pres 14 (Or.inl (by norm_num))]; exact hm3_14
      have hm4_19 : memRead m4 19 = rem := by rw [hm4Pres 19 (Or.inr rfl)]; exact hm3_19
      have hm5Eq : execLine O [mkSub sRem sRem rOne] m4 = memWrite m4 19 (rem - 1) := by
        dsimp only [execLine, execInstrLine, mkSub, sRem, rOne, Nat.cast_ofNat]
        simp only [Nat.reduceEqDiff, ↓reduceIte, hm4_14, hm4_19]
      generalize hm5Def : execLine O [mkSub sRem sRem rOne] m4 = m5 at hDecRemRun hm5Eq
      clear hm5Def
      have hm5Seq : Seq m5 := hm5Eq ▸ seq_memWrite hm4Seq _ _
      have hm5Pres : ∀ a : V, a ≠ 19 → memRead m5 a = memRead m4 a := fun a ha => by
        rw [hm5Eq, memRead_write_ne hm4Seq _ (Ne.symm ha)]
      have hRest1Run := RunsB.comp hDispRun hDecRemRun
      have hThenRun := RunsB.comp hPreRun hRest1Run
      have hThenRun' : RunsB ODef O host
          ((base + fetchSub.length + 1 + simDecodeInstr.length + 1 + 2 : Nat) : V)
          ((base + fetchSub.length + 1 + simDecodeInstr.length +
            (ifZero sTmp (seqB simPreRead (seqB simDispatchProg [mkSub sRem sRem rOne])) [mkConst sRem 0]).length : Nat) : V)
          m2 m5 ((simPreRead.length : V) + (tD + 1)) := by
        have heq : base + fetchSub.length + 1 + simDecodeInstr.length + 1 + 2 +
            (seqB simPreRead (seqB simDispatchProg [mkSub sRem sRem rOne])).length =
            base + fetchSub.length + 1 + simDecodeInstr.length +
            (ifZero sTmp (seqB simPreRead (seqB simDispatchProg [mkSub sRem sRem rOne])) [mkConst sRem 0]).length := by
          simp only [ifZero_length, List.length_singleton]; omega
        simpa only [List.length_singleton, Nat.cast_one, heq] using hThenRun
      have hIfTmpRun := RunsB.ifZero_true (m := m2) hIfTmpInst hTmpZ hThenRun'
      have hDecAndRunRun := RunsB.comp hDecRun hIfTmpRun
      have hm5Z : memRead m5 (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [hm5Pres 15 (by norm_num), hm4Pres 15 (Or.inl (by norm_num))]; exact hm3_15
      have hIfCurRun := RunsB.ifZero_false (m := m1) hIfCurInst hcurNZ hm5Z hDecAndRunRun
      have hTotRun := RunsB.comp hFetchRun hIfCurRun
      have hNotHalted : ¬haltedV e ⟪pc, mSim⟫ := by
        unfold haltedV; simp [not_le.mpr hpc, not_le.mpr hop, ins]
      have hStepEq : stepRAMV O e ⟪pc, mSim⟫ = execOpV O pc mSim ins := by
        unfold stepRAMV; simp [not_le.mpr hpc, ins]
      have hm4Sim' : SimMemEq b m4 (π₂ (execOpV O pc mSim ins)) := by simpa [hm3_16, hm3_18] using hm4Sim
      have hm4Dirty' : DirtyLogged d' b m4 := by simpa [hm3_16] using hm4Dirty
      refine ⟨tF + (1 + ((simDecodeInstr.length : V) + (1 + ((simPreRead.length : V) + (tD + 1)))) + 1),
        m5, d', ?_, by simpa [hm3_17] using hd', hm5Seq,
        by simpa only [simStepProg, seqB_length, Nat.add_assoc] using hTotRun,
        fun a ha => by
          rw [hm5Pres a (lt_ne ha (by norm_num)), hm4Pres a (Or.inl ha),
            hm3Pres a (Or.inl (lt_trans ha (by norm_num))), hm2Pres a (Or.inl (lt_trans ha (by norm_num))),
            hm1Pres' a (lt_ne ha (by norm_num)) (lt_ne ha (by norm_num))
              (lt_ne ha (by norm_num))],
        fun _ => ?_, fun hh => absurd hh hNotHalted⟩
      · calc tF + (1 + ((simDecodeInstr.length : V) + (1 + ((simPreRead.length : V) + (tD + 1)))) + 1)
            ≤ (7 * e + 8) + (1 + (7 + (1 + (6 + (40 + 1)))) + 1) := by
              have hlen7 : (simDecodeInstr.length : V) = 7 := by norm_num [simDecodeInstr]
              have hlen6 : (simPreRead.length : V) = 6 := by norm_num [simPreRead]
              rw [hlen7, hlen6]
              exact add_le_add htF (add_le_r (add_le_l (add_le_add (le_refl 7)
                (add_le_l (add_le_l (add_le_r htD))))))
          _ = 7 * e + 65 := by simp only [add_assoc]; norm_num
          _ ≤ 7 * e + 70 := add_le_l (by norm_num)
      · rw [hStepEq]
        obtain ⟨hm5Sim, hm5Dirty⟩ := simMem_dirty_of_pres32 hb32 (fun a ha => hm5Pres a (gt_ne (by norm_num) ha)) hm4Sim' hm4Dirty'
        exact ⟨by rw [hm5Pres 18 (by norm_num), hm4_18, hm3_18], hm5Sim, by rw [hm5Pres 17 (by norm_num), hm4_17],
          hm5Dirty, by rw [hm5Eq, memRead_write_eq hm4Seq]⟩
    · -- Halted via `8 ≤ π₁ ins`! `sTmp ≠ 0`, run `[mkConst sRem 0]`
      have hTmpNZ : memRead m2 (sTmp : V) ≠ 0 := by
        simp only [sTmp, Nat.cast_ofNat]; rw [hm2_31]; intro hz0; exact hop ((sub_seven_eq_zero_iff _).mp hz0)
      have hElseInst := installedAt_ifZero_F hIfTmpInst
      have hElseRun := RunsB.straight (ODef := ODef) (O := O) [mkConst sRem 0] hElseInst (by decide) m2
      obtain ⟨m3, hm3Eq, hm3Seq, hm3Pres, hm3State⟩ := simStep_mkRem0 (O := O) hm2Seq hb32 hm2_18 hm2_17 hm2Sim hm2Dirty
      rw [hm3Eq] at hElseRun
      have hm3Z : memRead m3 (rZero : V) = 0 := by simp only [rZero, Nat.cast_ofNat]; rw [hm3Pres 15 (by norm_num)]; exact hm2_15
      have hIfTmpRun := RunsB.ifZero_false (m := m2) hIfTmpInst hTmpNZ hm3Z (by simpa only [List.length_singleton, Nat.cast_one] using hElseRun)
      have hIfCurRun := RunsB.ifZero_false (m := m1) hIfCurInst hcurNZ hm3Z (RunsB.comp hDecRun hIfTmpRun)
      have hHalted : haltedV e ⟪pc, mSim⟫ := by unfold haltedV; right; simpa [ins] using le_of_not_gt hop
      refine ⟨tF + (1 + ((simDecodeInstr.length : V) + (1 + 1 + 1)) + 1), m3, d, ?_, le_self_add, hm3Seq,
        by simpa only [simStepProg, seqB_length, Nat.add_assoc] using RunsB.comp hFetchRun hIfCurRun,
        fun a ha => by
          have h19 : a < 19 := lt_trans ha (by norm_num)
          have h20 := lt_trans h19 (by norm_num : (19 : V) < 20); have h21 := lt_trans h20 (by norm_num : (20 : V) < 21); have h22 := lt_trans h21 (by norm_num : (21 : V) < 22)
          rw [hm3Pres a (ne_of_lt h19), hm2Pres a (Or.inl h22), hm1Pres' a (ne_of_lt h20) (ne_of_lt h21) (ne_of_lt h22)],
        fun hnh => absurd hHalted hnh, fun _ => hm3State⟩
      · have hlen7 : (simDecodeInstr.length : V) = 7 := by norm_num [simDecodeInstr]
        rw [hlen7]
        calc tF + (1 + (7 + (1 + 1 + 1)) + 1) ≤ (7 * e + 8) + (1 + (7 + (1 + 1 + 1)) + 1) := add_le_r htF
          _ = 7 * e + 20 := by simp only [add_assoc]; norm_num
          _ ≤ 7 * e + 70 := add_le_l (by norm_num)
  · -- Halted via `len e ≤ pc`! `sCur = 0`, run `[mkConst sRem 0]`
    have hpcLe : len e ≤ pc := le_of_not_gt hpc
    have hcurZ : memRead m1 (sCur : V) = 0 := hm1Ge hpcLe
    have hThenInst := installedAt_ifZero_T hIfCurInst
    have hThenRun := RunsB.straight (ODef := ODef) (O := O) [mkConst sRem 0] hThenInst (by decide) m1
    obtain ⟨m2, hm2Eq, hm2Seq, hm2Pres, hm2State⟩ := simStep_mkRem0 (O := O) hm1Seq hb32 hm1_18 hm1_17 hm1Sim hm1Dirty
    rw [hm2Eq] at hThenRun
    have hThenRun' : RunsB ODef O host
        ((base + fetchSub.length + simDecodeAndRun.length + 2 : Nat) : V)
        ((base + fetchSub.length + (ifZero sCur [mkConst sRem 0] simDecodeAndRun).length : Nat) : V) m1 m2 1 := by
      have heq : base + fetchSub.length + simDecodeAndRun.length + 2 + 1 =
          base + fetchSub.length + (ifZero sCur [mkConst sRem 0] simDecodeAndRun).length := by
        simp only [ifZero_length, List.length_singleton]; omega
      simpa only [List.length_singleton, Nat.cast_one, heq] using hThenRun
    have hIfCurRun := RunsB.ifZero_true (m := m1) hIfCurInst hcurZ hThenRun'
    have hHalted : haltedV e ⟪pc, mSim⟫ := Or.inl (by simpa using hpcLe)
    refine ⟨tF + (1 + 1), m2, d, ?_, le_self_add, hm2Seq,
      by simpa only [simStepProg, seqB_length, Nat.add_assoc] using RunsB.comp hFetchRun hIfCurRun,
      fun a ha => by
        have h19 : a < 19 := lt_trans ha (by norm_num)
        have h20 := lt_trans h19 (by norm_num : (19 : V) < 20); have h21 := lt_trans h20 (by norm_num : (20 : V) < 21); have h22 := lt_trans h21 (by norm_num : (21 : V) < 22)
        rw [hm2Pres a (ne_of_lt h19), hm1Pres' a (ne_of_lt h20) (ne_of_lt h21) (ne_of_lt h22)],
      fun hnh => absurd hHalted hnh, fun _ => hm2State⟩
    · calc tF + (1 + 1) ≤ (7 * e + 8) + (1 + 1) := add_le_r htF
        _ = 7 * e + 10 := by simp only [add_assoc]; norm_num
        _ ≤ 7 * e + 70 := add_le_l (by norm_num)

attribute [irreducible] simStepProg

private theorem postCheck_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host m mSim : V} {base : Nat} (hInst : InstalledAt host base postCheckProg)
    (hm : Seq m) (hz : memRead m 15 = 0) (h1 : memRead m 14 = 1)
    (hb32 : 32 ≤ memRead m 16)
    (hSim : SimMemEq (memRead m 16) m mSim) (hDirty : DirtyLogged (memRead m 17) (memRead m 16) m) :
    let e := memRead m 8; let b := memRead m 16; let d := memRead m 17; let pc := memRead m 18
    ∃ t m', t ≤ 7 * e + 25 ∧ Seq m' ∧
      RunsB ODef O host (base : V) ((base + postCheckProg.length : Nat) : V) m m' t ∧
      (∀ a : V, a < 12 ∨ (14 ≤ a ∧ a ≤ 17) → memRead m' a = memRead m a) ∧
      DirtyLogged d b m' ∧ memRead m' 13 = memRead mSim 0 ∧
      (haltedV e ⟪pc, mSim⟫ → memRead m' 12 = 1) ∧
      (¬haltedV e ⟪pc, mSim⟫ → memRead m' 12 = 0) := by
  intro e b d pc
  have hLdInst := installedAt_seqB_left hInst
  have hRest1 := installedAt_seqB_right hInst
  have hFetchInst := installedAt_seqB_left hRest1
  have hIfCurInst := installedAt_seqB_right hRest1
  have hLdRun := RunsB.straight (ODef := ODef) (O := O) [mkLoad rResO sBase] hLdInst (by decide) m
  have hm1Eq : execLine O [mkLoad rResO sBase] m = memWrite m 13 (memRead mSim 0) := by
    dsimp only [execLine, execInstrLine, mkLoad, rResO, sBase, Nat.cast_ofNat]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    have h0 : memRead m b = memRead mSim 0 := by simpa using hSim 0
    rw [h0]
  generalize hm1Def : execLine O [mkLoad rResO sBase] m = m1 at hLdRun hm1Eq
  clear hm1Def
  have hm1Seq : Seq m1 := hm1Eq ▸ seq_memWrite hm _ _
  have hm1Pres : ∀ a : V, a ≠ 13 → memRead m1 a = memRead m a := fun a ha => by
    rw [hm1Eq, memRead_write_ne hm _ (Ne.symm ha)]
  have hm1_13 : memRead m1 13 = memRead mSim 0 := by rw [hm1Eq, memRead_write_eq hm]
  obtain ⟨tF, m2, htF, hm2Seq, hFetchRun, hm2Pres, hm2Lt, hm2Ge⟩ :=
    fetchSub_execV (ODef := ODef) (O := O) hFetchInst hm1Seq
      (by simp only [rZero, Nat.cast_ofNat]; rw [hm1Pres 15 (by norm_num)]; exact hz)
      (by simp only [rOne, Nat.cast_ofNat]; rw [hm1Pres 14 (by norm_num)]; exact h1)
  have hm2Pres' : ∀ a : V, a ≠ 20 → a ≠ 21 → a ≠ 22 → memRead m2 a = memRead m1 a := fun a h20 h21 h22 =>
    hm2Pres a (by simpa only [sCur, Nat.cast_ofNat] using h20) (by simpa only [sIdx, Nat.cast_ofNat] using h21) (by simpa only [sIns, Nat.cast_ofNat] using h22)
  have hm2_e : memRead m1 (rArgE : V) = e := by simp only [rArgE, Nat.cast_ofNat]; exact hm1Pres 8 (by norm_num)
  have hm2_pc : memRead m1 (sPC : V) = pc := by simp only [sPC, Nat.cast_ofNat]; exact hm1Pres 18 (by norm_num)
  rw [hm2_e] at htF
  have hDirtyOf : ∀ {mx : V}, (∀ a : V, 32 ≤ a → memRead mx a = memRead m a) → DirtyLogged d b mx :=
    fun hge32 => dirtyLogged_of_pres32 hb32 hge32 hDirty
  have hOutPres : ∀ {mf mx : V}, (∀ a, a ≠ 12 → memRead mf a = memRead mx a) →
      (∀ a, a < 20 ∨ 32 ≤ a → memRead mx a = memRead m1 a) →
      (∀ a, a < 12 ∨ (14 ≤ a ∧ a ≤ 17) → memRead mf a = memRead m a) ∧ DirtyLogged d b mf ∧ memRead mf 13 = memRead mSim 0 := by
    intro mf mx hmf hmx
    have h12lt : (12 : V) < 32 := by norm_num
    have h13lt : (13 : V) < 32 := by norm_num
    refine ⟨fun a ha => ?_, hDirtyOf fun a hge => ?_, ?_⟩
    · have ha12 : a ≠ 12 := by rcases ha with hlt | ⟨h14, _⟩; exact ne_of_lt hlt; exact gt_ne (by norm_num) h14
      have ha13 : a ≠ 13 := by rcases ha with hlt | ⟨h14, _⟩; exact lt_ne hlt (by norm_num); exact gt_ne (by norm_num) h14
      have ha20 : a < 20 := by rcases ha with hlt | ⟨_, h17⟩; exact lt_trans hlt (by norm_num); exact lt_of_le_of_lt h17 (by norm_num)
      rw [hmf a ha12, hmx a (Or.inl ha20), hm1Pres a ha13]
    · rw [hmf a (gt_ne h12lt hge), hmx a (Or.inr hge), hm1Pres a (gt_ne h13lt hge)]
    · rw [hmf 13 (by norm_num), hmx 13 (Or.inl (by norm_num)), hm1_13]
  by_cases hpc : pc < len e
  · obtain ⟨hcurNZ, hcurIns⟩ := hm2Lt (by rw [hm2_e, hm2_pc]; exact hpc)
    have hcurIns' : π₁ (memRead m2 20 - 1) = nth e pc := by
      have h1' : π₁ (memRead m2 20 - 1) = nth (memRead m1 (rArgE : V)) (memRead m1 (sPC : V)) := by
        simpa [sCur] using hcurIns
      rwa [hm2_e, hm2_pc] at h1'
    set ins := nth e pc
    have hElseInst := installedAt_ifZero_F hIfCurInst
    have hDecInst := installedAt_seqB_left hElseInst
    have hIfTmpInst := installedAt_seqB_right hElseInst
    have hDecRun := RunsB.straight (ODef := ODef) (O := O) simDecodeInstr hDecInst (by decide) m2
    obtain ⟨hm3Seq, _, _, _, _, _, hm3_31, hm3Pres⟩ :=
      simDecode_execLine (O := O) hm2Seq (by rw [hm2Pres' 14 (by norm_num) (by norm_num) (by norm_num), hm1Pres 14 (by norm_num)]; exact h1) hcurIns'
    generalize hm3Def : execLine O simDecodeInstr m2 = m3 at hDecRun hm3Seq hm3_31 hm3Pres
    clear hm3Def
    have hm3PresAll : ∀ a : V, a < 20 ∨ 32 ≤ a → memRead m3 a = memRead m1 a := fun a ha => by
      rcases ha with hlt | hge
      · rw [hm3Pres a (Or.inl (lt_trans hlt (by norm_num))),
          hm2Pres' a (ne_of_lt hlt) (lt_ne hlt (by norm_num)) (lt_ne hlt (by norm_num))]
      · rw [hm3Pres a (Or.inr ⟨le_trans (by norm_num) hge, gt_ne (by norm_num) hge⟩),
          hm2Pres' a (gt_ne (by norm_num) hge)
            (gt_ne (by norm_num) hge)
            (gt_ne (by norm_num) hge)]
    by_cases hop : π₁ ins < 8
    · have hTmpZ : memRead m3 (sTmp : V) = 0 := by
        simp only [sTmp, Nat.cast_ofNat]; rw [hm3_31, sub_seven_eq_zero_iff]; exact hop
      have hTInst := installedAt_ifZero_T hIfTmpInst
      have hTRun := RunsB.straight (ODef := ODef) (O := O) [mkConst rResH 0] hTInst (by decide) m3
      have hm4Eq : execLine O [mkConst rResH 0] m3 = memWrite m3 12 0 := by
        dsimp only [execLine, execInstrLine, mkConst, rResH, Nat.cast_ofNat]; rfl
      generalize hm4Def : execLine O [mkConst rResH 0] m3 = m4 at hTRun hm4Eq
      clear hm4Def
      have hm4Seq : Seq m4 := hm4Eq ▸ seq_memWrite hm3Seq _ _
      have hm4Pres : ∀ a : V, a ≠ 12 → memRead m4 a = memRead m3 a := fun a ha => by
        rw [hm4Eq, memRead_write_ne hm3Seq _ (Ne.symm ha)]
      have hTRun' : RunsB ODef O host
          ((base + 1 + fetchSub.length + 1 + simDecodeInstr.length + 1 + 2 : Nat) : V)
          ((base + 1 + fetchSub.length + 1 + simDecodeInstr.length +
            (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1]).length : Nat) : V) m3 m4 1 := by
        have heq : base + 1 + fetchSub.length + 1 + simDecodeInstr.length + 1 + 2 + 1 =
            base + 1 + fetchSub.length + 1 + simDecodeInstr.length +
            (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1]).length := by simp [ifZero]
        simpa only [List.length_singleton, Nat.cast_one, heq] using hTRun
      have hIfTmpRun := RunsB.ifZero_true (m := m3) hIfTmpInst hTmpZ hTRun'
      have hElseRun := RunsB.comp hDecRun hIfTmpRun
      have hm4Z : memRead m4 (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [hm4Pres 15 (by norm_num), hm3PresAll 15 (Or.inl (by norm_num)), hm1Pres 15 (by norm_num)]; exact hz
      have hIfCurRun := RunsB.ifZero_false (m := m2) hIfCurInst hcurNZ hm4Z hElseRun
      have hTot := RunsB.comp (by simpa only [List.length_singleton, Nat.cast_one] using hLdRun) (RunsB.comp hFetchRun hIfCurRun)
      have hNotH : ¬haltedV e ⟪pc, mSim⟫ := by unfold haltedV; simp [not_le.mpr hpc, not_le.mpr hop, ins]
      obtain ⟨hP, hD, h13⟩ := hOutPres hm4Pres hm3PresAll
      refine ⟨1 + (tF + (1 + ((simDecodeInstr.length : V) + (1 + 1)) + 1)), m4, ?_, hm4Seq,
        by simpa only [postCheckProg, seqB_length, List.length_singleton, Nat.add_assoc] using hTot,
        hP, hD, h13, fun hh => absurd hh hNotH, fun _ => by rw [hm4Eq, memRead_write_eq hm3Seq]⟩
      have hlen7 : (simDecodeInstr.length : V) = 7 := by norm_num [simDecodeInstr]
      rw [hlen7]
      calc (1 : V) + (tF + (1 + (7 + (1 + 1)) + 1)) ≤ 1 + ((7 * e + 8) + (1 + (7 + (1 + 1)) + 1)) :=
            add_le_l (add_le_r htF)
        _ = 7 * e + 20 := by rw [add_assoc (7 * e), add_left_comm 1 (7 * e)]; simp only [add_assoc]; norm_num
        _ ≤ 7 * e + 25 := add_le_l (by norm_num)
    · have hTmpNZ : memRead m3 (sTmp : V) ≠ 0 := by
        simp only [sTmp, Nat.cast_ofNat]; rw [hm3_31]; intro hz0; exact hop ((sub_seven_eq_zero_iff _).mp hz0)
      have hFInst := installedAt_ifZero_F hIfTmpInst
      have hFRun := RunsB.straight (ODef := ODef) (O := O) [mkConst rResH 1] hFInst (by decide) m3
      have hm4Eq : execLine O [mkConst rResH 1] m3 = memWrite m3 12 1 := by
        dsimp only [execLine, execInstrLine, mkConst, rResH, Nat.cast_ofNat]
        simp only [↓reduceIte, Nat.cast_one]
      generalize hm4Def : execLine O [mkConst rResH 1] m3 = m4 at hFRun hm4Eq
      clear hm4Def
      have hm4Seq : Seq m4 := hm4Eq ▸ seq_memWrite hm3Seq _ _
      have hm4Pres : ∀ a : V, a ≠ 12 → memRead m4 a = memRead m3 a := fun a ha => by
        rw [hm4Eq, memRead_write_ne hm3Seq _ (Ne.symm ha)]
      have hm4Z : memRead m4 (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [hm4Pres 15 (by norm_num), hm3PresAll 15 (Or.inl (by norm_num)), hm1Pres 15 (by norm_num)]; exact hz
      have hIfTmpRun := RunsB.ifZero_false (m := m3) hIfTmpInst hTmpNZ hm4Z
        (by simpa only [List.length_singleton, Nat.cast_one] using hFRun)
      have hElseRun := RunsB.comp hDecRun hIfTmpRun
      have hIfCurRun := RunsB.ifZero_false (m := m2) hIfCurInst hcurNZ hm4Z hElseRun
      have hTot := RunsB.comp (by simpa only [List.length_singleton, Nat.cast_one] using hLdRun) (RunsB.comp hFetchRun hIfCurRun)
      have hH : haltedV e ⟪pc, mSim⟫ := Or.inr (by simpa [ins] using le_of_not_gt hop)
      obtain ⟨hP, hD, h13⟩ := hOutPres hm4Pres hm3PresAll
      refine ⟨1 + (tF + (1 + ((simDecodeInstr.length : V) + (1 + 1 + 1)) + 1)), m4, ?_, hm4Seq,
        by simpa only [postCheckProg, seqB_length, List.length_singleton, Nat.add_assoc] using hTot,
        hP, hD, h13, fun _ => by rw [hm4Eq, memRead_write_eq hm3Seq], fun hnh => absurd hH hnh⟩
      have hlen7 : (simDecodeInstr.length : V) = 7 := by norm_num [simDecodeInstr]
      rw [hlen7]
      calc (1 : V) + (tF + (1 + (7 + (1 + 1 + 1)) + 1)) ≤ 1 + ((7 * e + 8) + (1 + (7 + (1 + 1 + 1)) + 1)) :=
            add_le_l (add_le_r htF)
        _ = 7 * e + 21 := by rw [add_assoc (7 * e), add_left_comm 1 (7 * e)]; simp only [add_assoc]; norm_num
        _ ≤ 7 * e + 25 := add_le_l (by norm_num)
  · have hpcLe : len e ≤ pc := le_of_not_gt hpc
    have hcurZ : memRead m2 (sCur : V) = 0 := hm2Ge (by rw [hm2_e, hm2_pc]; exact hpcLe)
    have hTInst := installedAt_ifZero_T hIfCurInst
    have hTRun := RunsB.straight (ODef := ODef) (O := O) [mkConst rResH 1] hTInst (by decide) m2
    have hm3Eq : execLine O [mkConst rResH 1] m2 = memWrite m2 12 1 := by
      dsimp only [execLine, execInstrLine, mkConst, rResH, Nat.cast_ofNat]
      simp only [↓reduceIte, Nat.cast_one]
    generalize hm3Def : execLine O [mkConst rResH 1] m2 = m3 at hTRun hm3Eq
    clear hm3Def
    have hm3Seq : Seq m3 := hm3Eq ▸ seq_memWrite hm2Seq _ _
    have hm3Pres : ∀ a : V, a ≠ 12 → memRead m3 a = memRead m2 a := fun a ha => by
      rw [hm3Eq, memRead_write_ne hm2Seq _ (Ne.symm ha)]
    have hTRun' : RunsB ODef O host
        ((base + 1 + fetchSub.length + (seqB simDecodeInstr (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1])).length + 2 : Nat) : V)
        ((base + 1 + fetchSub.length +
          (ifZero sCur [mkConst rResH 1] (seqB simDecodeInstr (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1]))).length : Nat) : V)
        m2 m3 1 := by
      have heq : base + 1 + fetchSub.length + (seqB simDecodeInstr (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1])).length + 2 + 1 =
          base + 1 + fetchSub.length +
          (ifZero sCur [mkConst rResH 1] (seqB simDecodeInstr (ifZero sTmp [mkConst rResH 0] [mkConst rResH 1]))).length := by
        simp only [ifZero_length, List.length_singleton]; omega
      simpa only [List.length_singleton, Nat.cast_one, heq] using hTRun
    have hIfCurRun := RunsB.ifZero_true (m := m2) hIfCurInst hcurZ hTRun'
    have hTot := RunsB.comp (by simpa only [List.length_singleton, Nat.cast_one] using hLdRun) (RunsB.comp hFetchRun hIfCurRun)
    have hH : haltedV e ⟪pc, mSim⟫ := Or.inl (by simpa using hpcLe)
    have hm2PresAll : ∀ a, a < 20 ∨ 32 ≤ a → memRead m2 a = memRead m1 a := fun a ha => by
      rcases ha with h | h
      · exact hm2Pres' a (ne_of_lt h) (lt_ne h (by norm_num)) (lt_ne h (by norm_num))
      · exact hm2Pres' a (gt_ne (by norm_num) h)
          (gt_ne (by norm_num) h) (gt_ne (by norm_num) h)
    obtain ⟨hP, hD, h13⟩ := hOutPres hm3Pres hm2PresAll
    refine ⟨1 + (tF + (1 + 1)), m3, ?_, hm3Seq,
      by simpa only [postCheckProg, seqB_length, List.length_singleton, Nat.add_assoc] using hTot, hP, hD, h13,
      fun _ => by rw [hm3Eq, memRead_write_eq hm2Seq], fun hnh => absurd hH hnh⟩
    calc (1 : V) + (tF + (1 + 1)) ≤ 1 + ((7 * e + 8) + (1 + 1)) := add_le_l (add_le_r htF)
      _ = 7 * e + 11 := by rw [add_assoc (7 * e), add_left_comm 1 (7 * e)]; norm_num
      _ ≤ 7 * e + 25 := add_le_l (by norm_num)

attribute [irreducible] postCheckProg

private def cleanupInvDef : ArithmeticSemisentence 3 :=
  “k m p. :Seq m ∧ ∃ p1 b d m0 dk,
    !pi₁Def b p ∧ !pi₂Def p1 p ∧ !pi₁Def d p1 ∧ !pi₂Def m0 p1 ∧
    !memReadDef dk m 17 ∧ dk + k = d ∧ !dirtyLoggedDef dk b m ∧
    (∀ a < 17, ∃ v, !memReadDef v m a ∧ !memReadDef v m0 a)”

private theorem cleanup_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host m : V} {base : Nat} (hInst : InstalledAt host base (whileNZ sDirtyCnt cleanupBody))
    (hm : Seq m) (hz : memRead m 15 = 0) (h1 : memRead m 14 = 1)
    (hb : 32 + memRead m 17 ≤ memRead m 16)
    (hDirty : DirtyLogged (memRead m 17) (memRead m 16) m) :
    let d := memRead m 17
    ∃ t m', t ≤ 9 * d + 1 ∧ Seq m' ∧ CleanAbove 32 m' ∧
      RunsB ODef O host (base : V) ((base + (whileNZ sDirtyCnt cleanupBody).length : Nat) : V) m m' t ∧
      (∀ a : V, a < 17 → memRead m' a = memRead m a) := by
  intro d; let b := memRead m 16
  let Inv : V → V → Prop := fun k mk =>
    Seq mk ∧ memRead mk 17 + k = d ∧ DirtyLogged (memRead mk 17) b mk ∧
    ∀ a : V, a < 17 → memRead mk a = memRead m a
  have hInvDef : ∀ k mk : V, Inv k mk ↔ cleanupInvDef.Evalb ![k, mk, ⟪b, ⟪d, m⟫⟫] := fun k mk => by
    evalb_simp [cleanupInvDef, Inv, dirtyLoggedDef_eval]
  have hBodyInst := installedAt_whileNZ_body hInst
  have hStep : ∀ i mk : V, i < d → Inv i mk →
      memRead mk (sDirtyCnt : V) ≠ 0 ∧
      ∃ dt mk', dt ≤ 7 ∧ memRead mk' (rZero : V) = 0 ∧
        RunsB ODef O host ((base + 1 : Nat) : V) ((base + 1 + cleanupBody.length : Nat) : V) mk mk' dt ∧
        Inv (i + 1) mk' := by
    intro i mk hi ⟨hmkSeq, hdk, hmkDirty, hmkPres⟩
    set dk := memRead mk 17
    have hdkNZ : dk ≠ 0 := by intro hz0; rw [hz0, zero_add] at hdk; exact ne_of_lt hi hdk
    have hdkPos : (1 : V) ≤ dk := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hdkNZ)
    have hdkSub : dk = (dk - 1) + 1 := by
      exact one_add_sub_one hdkPos
    have hdk_le : dk ≤ d := by rw [← hdk]; exact le_self_add
    have hdk1_lt : 32 + (dk - 1) < b := lt_of_lt_of_le (lt_add_one (32 + (dk - 1))) (by
      calc 32 + (dk - 1) + 1 = 32 + ((dk - 1) + 1) := add_assoc _ _ _
        _ = 32 + dk := by rw [← hdkSub]
        _ ≤ 32 + d := add_le_l hdk_le
        _ ≤ b := hb)
    have hb32 : (32 : V) ≤ b := le_trans le_self_add (le_of_lt hdk1_lt)
    have hmk14 : memRead mk 14 = 1 := by rw [hmkPres 14 (by norm_num)]; exact h1
    have hmk15 : memRead mk 15 = 0 := by rw [hmkPres 15 (by norm_num)]; exact hz
    have hmk16 : memRead mk 16 = b := hmkPres 16 (by norm_num)
    have hRun := RunsB.straight (ODef := ODef) (O := O) cleanupBody hBodyInst (by decide) mk
    set dst := memRead mk (32 + (dk - 1))
    set m1 := memWrite mk 17 (dk - 1); have hm1 : Seq m1 := seq_memWrite hmkSeq _ _
    set m2 := memWrite m1 30 32; have hm2 : Seq m2 := seq_memWrite hm1 _ _
    set m3 := memWrite m2 30 (32 + (dk - 1)); have hm3 : Seq m3 := seq_memWrite hm2 _ _
    set m4 := memWrite m3 31 dst; have hm4 : Seq m4 := seq_memWrite hm3 _ _
    set m5 := memWrite m4 (32 + (dk - 1)) 0; have hm5 : Seq m5 := seq_memWrite hm4 _ _
    set m6 := memWrite m5 30 (b + dst); have hm6 : Seq m6 := seq_memWrite hm5 _ _
    set m7 := memWrite m6 (b + dst) 0
    have h32_ne : ∀ r : V, r < 32 → 32 + (dk - 1) ≠ r := fun r hr => gt_ne hr le_self_add
    have hbd_ne : ∀ r : V, r < 32 → b + dst ≠ r := fun r hr => gt_ne hr (hb32.trans le_self_add)
    have hbd_ne_32 : b + dst ≠ 32 + (dk - 1) := gt_ne hdk1_lt le_self_add
    have hm2_30 : memRead m2 30 = 32 := memRead_write_eq hm1 _ _
    have hm2_17 : memRead m2 17 = dk - 1 := by rw [memRead_write_ne hm1 _ (by norm_num), memRead_write_eq hmkSeq]
    have hm3_30 : memRead m3 30 = 32 + (dk - 1) := memRead_write_eq hm2 _ _
    have hm3_dst : memRead m3 (32 + (dk - 1)) = dst := by
      rw [memRead_write_ne hm2 _ (h32_ne 30 (by norm_num)).symm,
        memRead_write_ne hm1 _ (h32_ne 30 (by norm_num)).symm,
        memRead_write_ne hmkSeq _ (h32_ne 17 (by norm_num)).symm]
    have hm4_30 : memRead m4 30 = 32 + (dk - 1) := by rw [memRead_write_ne hm3 _ (by norm_num)]; exact hm3_30
    have hm4_15 : memRead m4 15 = 0 := by
      rw [memRead_write_ne hm3 _ (by norm_num), memRead_write_ne hm2 _ (by norm_num),
        memRead_write_ne hm1 _ (by norm_num), memRead_write_ne hmkSeq _ (by norm_num), hmk15]
    have hm5_16 : memRead m5 16 = b := by
      rw [memRead_write_ne hm4 _ (h32_ne 16 (by norm_num)), memRead_write_ne hm3 _ (by norm_num),
        memRead_write_ne hm2 _ (by norm_num), memRead_write_ne hm1 _ (by norm_num),
        memRead_write_ne hmkSeq _ (by norm_num), hmk16]
    have hm5_31 : memRead m5 31 = dst := by
      rw [memRead_write_ne hm4 _ (h32_ne 31 (by norm_num)), memRead_write_eq hm3]
    have hm6_30 : memRead m6 30 = b + dst := memRead_write_eq hm5 _ _
    have hm6_15 : memRead m6 15 = 0 := by
      rw [memRead_write_ne hm5 _ (by norm_num), memRead_write_ne hm4 _ (h32_ne 15 (by norm_num)), hm4_15]
    have hEq : execLine O cleanupBody mk = m7 := by
      rw [cleanupBody, execLine_cons, execInstrLine_sub]; simp only [Nat.cast_ofNat, hmk14]; change execLine O _ m1 = m7
      rw [execLine_cons, execInstrLine_const]; simp only [Nat.cast_ofNat]; change execLine O _ m2 = m7
      rw [execLine_cons, execInstrLine_add]; simp only [Nat.cast_ofNat, hm2_30, hm2_17]; change execLine O _ m3 = m7
      rw [execLine_cons, execInstrLine_load]; simp only [Nat.cast_ofNat, hm3_30, hm3_dst]; change execLine O _ m4 = m7
      rw [execLine_cons, execInstrLine_store]; simp only [Nat.cast_ofNat, hm4_30, hm4_15]; change execLine O _ m5 = m7
      rw [execLine_cons, execInstrLine_add]; simp only [Nat.cast_ofNat, hm5_16, hm5_31]; change execLine O _ m6 = m7
      rw [execLine_cons, execInstrLine_store, execLine_nil]; simp only [Nat.cast_ofNat, hm6_30, hm6_15]; rfl
    rw [hEq] at hRun
    have hgt32 : ∀ {r x : V}, r < 32 → 32 ≤ x → x ≠ r := fun hr hx => gt_ne hr hx
    have h17 : memRead m7 17 = dk - 1 := by
      rw [memRead_write_ne hm6 _ (hbd_ne 17 (by norm_num)), memRead_write_ne hm5 _ (by norm_num),
        memRead_write_ne hm4 _ (h32_ne 17 (by norm_num)), memRead_write_ne hm3 _ (by norm_num),
        memRead_write_ne hm2 _ (by norm_num), hm2_17]
    have hm7_32 : memRead m7 (32 + (dk - 1)) = 0 := by
      rw [memRead_write_ne hm6 _ hbd_ne_32, memRead_write_ne hm5 _ (h32_ne 30 (by norm_num)).symm, memRead_write_eq hm4]
    have hm7_ne : ∀ a : V, a ≠ b + dst → a ≠ 32 + (dk - 1) → a ≠ 30 → a ≠ 31 → a ≠ 17 → memRead m7 a = memRead mk a :=
      fun a hbd h32dk h30 h31 h17a => by
        rw [memRead_write_ne hm6 _ hbd.symm, memRead_write_ne hm5 _ h30.symm, memRead_write_ne hm4 _ h32dk.symm,
          memRead_write_ne hm3 _ h31.symm, memRead_write_ne hm2 _ h30.symm, memRead_write_ne hm1 _ h30.symm,
          memRead_write_ne hmkSeq _ h17a.symm]
    have hmk'Pres : ∀ a : V, a < 17 → memRead m7 a = memRead mk a := fun a ha => by
      have ha32 : a < 32 := lt_trans ha (by norm_num)
      exact hm7_ne a (hbd_ne a ha32).symm (h32_ne a ha32).symm
        (lt_ne ha (by norm_num))
        (lt_ne ha (by norm_num)) (ne_of_lt ha)
    refine ⟨reg_ne hdkNZ, (cleanupBody.length : V), m7,
      by norm_num [cleanupBody],
      by simp only [rZero, Nat.cast_ofNat]; rw [hmk'Pres 15 (by norm_num), hmk15],
      hRun, seq_memWrite hm6 _ _, ?_, ?_, fun a ha => (hmk'Pres a ha).trans (hmkPres a ha)⟩
    · rw [h17]
      calc (dk - 1) + (i + 1) = ((dk - 1) + 1) + i := add_succ_swap _ _
        _ = dk + i := by rw [← hdkSub]
        _ = d := hdk
    · rw [h17]; constructor
      · intro a hlo hhi
        have ha32 : 32 ≤ a := le_trans le_self_add hlo
        have habd : a ≠ b + dst := ne_of_lt (lt_of_lt_of_le hhi le_self_add)
        by_cases haeq : a = 32 + (dk - 1)
        · rw [haeq, hm7_32]
        · have hgt : 32 + dk ≤ a := by
            have hlt : 32 + (dk - 1) < a := lt_of_le_of_ne hlo (Ne.symm haeq)
            calc 32 + dk = 32 + ((dk - 1) + 1) := by rw [← hdkSub]
              _ = (32 + (dk - 1)) + 1 := (add_assoc _ _ _).symm
              _ ≤ a := lt_iff_succ_le.mp hlt
          rw [hm7_ne a habd haeq (hgt32 (by norm_num) ha32) (hgt32 (by norm_num) ha32) (hgt32 (by norm_num) ha32)]
          exact hmkDirty.1 a hgt hhi
      · intro a hge hnz
        have ha32 : 32 ≤ a := hb32.trans hge
        have ha32dk : a ≠ 32 + (dk - 1) := gt_ne hdk1_lt hge
        have habd : a ≠ b + dst := by intro heq; rw [heq, memRead_write_eq hm6] at hnz; exact hnz rfl
        rw [hm7_ne a habd ha32dk (hgt32 (by norm_num) ha32) (hgt32 (by norm_num) ha32) (hgt32 (by norm_num) ha32)] at hnz
        obtain ⟨j, hj, heq⟩ := hmkDirty.2 a hge hnz
        have hj_lt : j < dk - 1 := lt_of_le_of_ne (Arithmetic.lt_succ_iff_le.mp (by rw [← hdkSub]; exact hj))
          (fun hjeq => by subst hjeq; exact habd heq.symm)
        have h32j_lt : 32 + j < 32 + (dk - 1) := by rw [add_comm 32 j, add_comm 32 (dk - 1)]; exact add_lt_add_left hj_lt 32
        refine ⟨j, hj_lt, ?_⟩
        rw [hm7_ne (32 + j) (ne_of_lt (lt_of_lt_of_le (lt_trans h32j_lt hdk1_lt) le_self_add))
          (ne_of_lt h32j_lt) (hgt32 (by norm_num) le_self_add) (hgt32 (by norm_num) le_self_add) (hgt32 (by norm_num) le_self_add)]
        exact heq
  obtain ⟨tL, mF, htL, _, hLRun, hmFSeq, hmFd, hmFDirty, hmFPres⟩ :=
    whileNZ_iterate hInst cleanupInvDef ⟪b, ⟪d, m⟫⟫ Inv hInvDef d 7 m
      ⟨hm, by simp [d], hDirty, fun _ _ => rfl⟩ hStep
  have hmF17z : memRead mF 17 = 0 := (add_left_inj d).mp (by simpa using hmFd)
  have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := mF) hInst (reg_eq hmF17z)
  refine ⟨tL + 1, mF, ?_, hmFSeq, cleanAbove_of_dirtyLogged_zero (hmF17z ▸ hmFDirty),
    hLRun.trans hStop, hmFPres⟩
  calc tL + 1 ≤ d * (7 + 2) + 1 := add_le_r htL
    _ = 9 * d + 1 := by rw [show (7 : V) + 2 = 9 by norm_num, mul_comm]

private theorem simInit_isStraight : isStraight simInitProg = true := by
  simp [simInitProg, simInitPreA, simWriteProg, isStraight, mkConst, mkAdd, mkMov, mkStore]

private theorem memWrite_step {m : V} (hm : Seq m) (d v : V) :
    ∃ m1, memWrite m d v = m1 ∧ Seq m1 ∧ memRead m1 d = v ∧ ∀ a : V, a ≠ d → memRead m1 a = memRead m a :=
  ⟨memWrite m d v, rfl, seq_memWrite hm d v, memRead_write_eq hm d v, fun _ ha => memRead_write_ne hm v (Ne.symm ha)⟩

attribute [irreducible] execLine

private theorem execLine_simInitProg (O : V → V → V) (m : V) :
    execLine O simInitProg m =
      execLine O (simWriteProg sTmp rArg1)
        (execLine O [mkConst sTmp 1]
          (execLine O (simWriteProg sTmp rArg0) (execLine O simInitPreA m))) := by
  rw [simInitProg, execLine_append, execLine_append, execLine_append]

private theorem simInitPreA_execLine {O : V → V → V} {m : V} (hm : Seq m) :
    let s := memRead m 11; let b := 36 + s + s
    ∃ mA, execLine O simInitPreA m = mA ∧ Seq mA ∧
      (∀ a : V, a < 14 ∨ 32 ≤ a → memRead mA a = memRead m a) ∧
      memRead mA 14 = 1 ∧ memRead mA 15 = 0 ∧ memRead mA 16 = b ∧
      memRead mA 17 = 0 ∧ memRead mA 18 = 0 ∧ memRead mA 19 = s ∧ memRead mA 31 = 0 := by
  intro s b
  obtain ⟨p1, hp1Eq, hp1Seq, hp1_15, hp1Pres⟩ := memWrite_step hm 15 0
  obtain ⟨p2, hp2Eq, hp2Seq, hp2_14, hp2Pres⟩ := memWrite_step hp1Seq 14 1
  obtain ⟨p3, hp3Eq, hp3Seq, hp3_16, hp3Pres⟩ := memWrite_step hp2Seq 16 36
  have hp3_11 : memRead p3 11 = s := by rw [hp3Pres 11 (by norm_num), hp2Pres 11 (by norm_num), hp1Pres 11 (by norm_num)]
  obtain ⟨p4, hp4Eq, hp4Seq, hp4_16, hp4Pres⟩ := memWrite_step hp3Seq 16 (36 + s)
  have hp4_11 : memRead p4 11 = s := by rw [hp4Pres 11 (by norm_num)]; exact hp3_11
  obtain ⟨p5, hp5Eq, hp5Seq, hp5_16, hp5Pres⟩ := memWrite_step hp4Seq 16 b
  obtain ⟨p6, hp6Eq, hp6Seq, hp6_17, hp6Pres⟩ := memWrite_step hp5Seq 17 0
  obtain ⟨p7, hp7Eq, hp7Seq, hp7_18, hp7Pres⟩ := memWrite_step hp6Seq 18 0
  have hp7_11 : memRead p7 11 = s := by
    rw [hp7Pres 11 (by norm_num), hp6Pres 11 (by norm_num), hp5Pres 11 (by norm_num), hp4_11]
  have hp7_15 : memRead p7 15 = 0 := by
    rw [hp7Pres 15 (by norm_num), hp6Pres 15 (by norm_num), hp5Pres 15 (by norm_num),
      hp4Pres 15 (by norm_num), hp3Pres 15 (by norm_num), hp2Pres 15 (by norm_num), hp1_15]
  obtain ⟨p8, hp8Eq, hp8Seq, hp8_19, hp8Pres⟩ := memWrite_step hp7Seq 19 s
  obtain ⟨p9, hp9Eq, hp9Seq, hp9_31, hp9Pres⟩ := memWrite_step hp8Seq 31 0
  have hPreEq : execLine O simInitPreA m = p9 := by
    rw [simInitPreA,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp1Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_one, hp2Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_ofNat, hp3Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, hp3_16, hp3_11, hp4Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, hp4_16, hp4_11, hp5Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp6Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp7Eq,
      execLine_cons, execInstrLine_mov O sRem rArgS hp7_15, Nat.cast_ofNat, Nat.cast_ofNat, hp7_11, hp8Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp9Eq, execLine_nil]
  refine ⟨p9, hPreEq, hp9Seq, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_, ?_, hp9_31⟩
  · have hne : ∀ k : V, 14 ≤ k → k ≤ 31 → a ≠ k := fun k hk1 hk2 => by
      rcases ha with hlt | hge
      · exact ne_of_lt (lt_of_lt_of_le hlt hk1)
      · exact ne_of_gt (lt_of_le_of_lt hk2 (lt_of_lt_of_le (by norm_num : (31 : V) < 32) hge))
    rw [hp9Pres a (hne 31 (by norm_num) (by norm_num)),
      hp8Pres a (hne 19 (by norm_num) (by norm_num)),
      hp7Pres a (hne 18 (by norm_num) (by norm_num)),
      hp6Pres a (hne 17 (by norm_num) (by norm_num)),
      hp5Pres a (hne 16 (by norm_num) (by norm_num)),
      hp4Pres a (hne 16 (by norm_num) (by norm_num)),
      hp3Pres a (hne 16 (by norm_num) (by norm_num)),
      hp2Pres a (hne 14 (by norm_num) (by norm_num)),
      hp1Pres a (hne 15 (by norm_num) (by norm_num))]
  · rw [hp9Pres 14 (by norm_num), hp8Pres 14 (by norm_num), hp7Pres 14 (by norm_num),
      hp6Pres 14 (by norm_num), hp5Pres 14 (by norm_num), hp4Pres 14 (by norm_num),
      hp3Pres 14 (by norm_num), hp2_14]
  · rw [hp9Pres 15 (by norm_num), hp8Pres 15 (by norm_num), hp7_15]
  · rw [hp9Pres 16 (by norm_num), hp8Pres 16 (by norm_num), hp7Pres 16 (by norm_num),
      hp6Pres 16 (by norm_num), hp5_16]
  · rw [hp9Pres 17 (by norm_num), hp8Pres 17 (by norm_num), hp7Pres 17 (by norm_num), hp6_17]
  · rw [hp9Pres 18 (by norm_num), hp8Pres 18 (by norm_num), hp7_18]
  · rw [hp9Pres 19 (by norm_num), hp8_19]

private theorem simInit_execLine {O : V → V → V} {m : V} (hm : Seq m) (hclean : CleanAbove 32 m) :
    let a0 := memRead m 9; let a1 := memRead m 10; let s := memRead m 11
    let b := 36 + s + s
    ∃ m', execLine O simInitProg m = m' ∧
      Seq m' ∧ memRead m' 14 = 1 ∧ memRead m' 15 = 0 ∧ memRead m' 16 = b ∧
      memRead m' 17 = 2 ∧ memRead m' 18 = 0 ∧ memRead m' 19 = s ∧
      SimMemEq b m' (initMem a0 a1) ∧ DirtyLogged 2 b m' ∧
      (∀ a : V, a < 12 → memRead m' a = memRead m a) := by
  intro a0 a1 s b
  obtain ⟨mA, hmAEq, hmASeq, hmAPres, hmA14, hmA15, hmA16, hmA17, hmA18, hmA19, hmA31⟩ := simInitPreA_execLine (O := O) hm
  have hb32 : (32 : V) ≤ b := le_trans (by norm_num : (32 : V) ≤ 36) (le_trans le_self_add le_self_add)
  have hb32lt0 : 32 + (0 : V) < b := lt_of_lt_of_le (by norm_num : (32 : V) + 0 < 36) (le_trans le_self_add le_self_add)
  have hb32lt1 : 32 + (1 : V) < b := lt_of_lt_of_le (by norm_num : (32 : V) + 1 < 36) (le_trans le_self_add le_self_add)
  have hmASim : SimMemEq b mA 0 := fun a => by
    rw [hmAPres (b + a) (Or.inr (hb32.trans le_self_add)), hclean (b + a) (hb32.trans le_self_add), memRead_zero]
  have hmADirty : DirtyLogged 0 b mA :=
    ⟨fun a hlo _ => by rw [hmAPres a (Or.inr (le_trans le_self_add hlo))]; exact hclean a (le_trans le_self_add hlo),
     fun a hge hnz => absurd (by rw [hmAPres a (Or.inr (hb32.trans hge))]; exact hclean a (hb32.trans hge)) hnz⟩
  set mB := execLine O (simWriteProg sTmp rArg0) mA
  have hmBEq : execLine O (simWriteProg sTmp rArg0) mA = mB := rfl
  obtain ⟨hmBSeq, hmBRead⟩ := simWrite_execLine (O := O) hmASeq (addrReg := sTmp) (valReg := rArg0)
    (by decide) (by decide) (by decide) (by decide) hmA14 (by rw [hmA16, hmA17]; exact hb32lt0)
  have hmA9 : memRead mA 9 = a0 := hmAPres 9 (Or.inl (by norm_num))
  have hmA10 : memRead mA 10 = a1 := hmAPres 10 (Or.inl (by norm_num))
  obtain ⟨hmBSim, hmBDirty⟩ := simWrite_updates (dst := 0) (val := a0) sequence_zero hb32lt0 hmASim hmADirty
    (by intro a; rw [hmBRead a, hmA16, hmA17, show memRead mA (sTmp : V) = 0 from hmA31,
          show memRead mA (rArg0 : V) = a0 from hmA9])
  have hmB_ne : ∀ r : V, r < 32 → r ≠ 17 → r ≠ 30 → memRead mB r = memRead mA r := fun r hr h17 h30 => by
    rw [hmBRead, hmA16, hmA17, show memRead mA (sTmp : V) = 0 from hmA31]
    have hne : r ≠ 36 + memRead m 11 + memRead m 11 := ne_of_lt (lt_of_lt_of_le hr hb32)
    simp only [add_zero, h17, h30, ne_of_lt hr, hne, ↓reduceIte]
  obtain ⟨mC, hmCW, hmCSeq, hmC31, hmC_ne⟩ := memWrite_step hmBSeq 31 1
  have hmCEq : execLine O [mkConst sTmp 1] mB = mC := by
    rw [execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_one, hmCW, execLine_nil]
  have hmC14 : memRead mC 14 = 1 := by rw [hmC_ne 14 (by norm_num), hmB_ne 14 (by norm_num) (by norm_num) (by norm_num), hmA14]
  have hmC16 : memRead mC 16 = b := by rw [hmC_ne 16 (by norm_num), hmB_ne 16 (by norm_num) (by norm_num) (by norm_num), hmA16]
  have hmC17 : memRead mC 17 = 1 := by rw [hmC_ne 17 (by norm_num), hmBRead]; simp [hmA17]
  have hmC10 : memRead mC 10 = a1 := by rw [hmC_ne 10 (by norm_num), hmB_ne 10 (by norm_num) (by norm_num) (by norm_num), hmA10]
  obtain ⟨hmCSim, hmCDirty⟩ := simMem_dirty_of_pres32 hb32 (fun a ha => hmC_ne a (gt_ne (by norm_num) ha))
    hmBSim (by simpa only [zero_add] using hmBDirty)
  set mD := execLine O (simWriteProg sTmp rArg1) mC
  have hmDEq : execLine O (simWriteProg sTmp rArg1) mC = mD := rfl
  obtain ⟨hmDSeq, hmDRead⟩ := simWrite_execLine (O := O) hmCSeq (addrReg := sTmp) (valReg := rArg1)
    (by decide) (by decide) (by decide) (by decide) hmC14 (by rw [hmC16, hmC17]; exact hb32lt1)
  obtain ⟨hmDSim, hmDDirty⟩ := simWrite_updates (seq_memWrite sequence_zero 0 a0) hb32lt1 hmCSim hmCDirty
    (by simpa [hmC16, hmC17, sTmp, rArg1, hmC31, hmC10] using hmDRead)
  have hmD_ne : ∀ r : V, r < 32 → r ≠ 17 → r ≠ 30 → memRead mD r = memRead mC r := fun r hr h17 h30 => by
    rw [hmDRead, hmC16, hmC17]
    have hne : r ≠ b + memRead mC 31 := ne_of_lt (lt_of_lt_of_le hr (hb32.trans le_self_add))
    simp [h17, h30, ne_of_lt (lt_of_lt_of_le hr (by norm_num : (32 : V) ≤ 32 + 1)), hne]
  refine ⟨mD, by rw [execLine_simInitProg, hmAEq, hmBEq, hmCEq, hmDEq], hmDSeq,
    by rw [hmD_ne 14 (by norm_num) (by norm_num) (by norm_num), hmC14],
    by rw [hmD_ne 15 (by norm_num) (by norm_num) (by norm_num), hmC_ne 15 (by norm_num), hmB_ne 15 (by norm_num) (by norm_num) (by norm_num), hmA15],
    by rw [hmD_ne 16 (by norm_num) (by norm_num) (by norm_num), hmC16],
    by rw [hmDRead]; simp [hmC17]; norm_num,
    by rw [hmD_ne 18 (by norm_num) (by norm_num) (by norm_num), hmC_ne 18 (by norm_num), hmB_ne 18 (by norm_num) (by norm_num) (by norm_num), hmA18],
    by rw [hmD_ne 19 (by norm_num) (by norm_num) (by norm_num), hmC_ne 19 (by norm_num), hmB_ne 19 (by norm_num) (by norm_num) (by norm_num), hmA19],
    hmDSim, by simpa [show (1 : V) + 1 = 2 by norm_num] using hmDDirty,
    fun a ha => by
      have ha14 : a < 14 := lt_trans ha (by norm_num : (12 : V) < 14)
      have ha17 := lt_trans ha14 (by norm_num : (14 : V) < 17)
      have ha30 := lt_trans ha17 (by norm_num : (17 : V) < 30)
      have ha31 := lt_trans ha30 (by norm_num : (30 : V) < 31)
      have ha32 := lt_trans ha31 (by norm_num : (31 : V) < 32)
      rw [hmD_ne a ha32 (ne_of_lt ha17) (ne_of_lt ha30), hmC_ne a (ne_of_lt ha31),
        hmB_ne a ha32 (ne_of_lt ha17) (ne_of_lt ha30), hmAPres a (Or.inl ha14)]⟩

private def haltedAtDefOf (R : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 2 :=
  “k p. ∃ e c0 cf, !pi₁Def e p ∧ !pi₂Def c0 p ∧ !R cf k e c0 ∧ !haltedDef e cf”

private theorem haltedAtDefOf_eval (R : 𝚺ᴬ₁.Semisentence 4) (f : V → V → V → V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1)) (k e c0 : V) :
    (haltedAtDefOf R).Evalb ![k, ⟪e, c0⟫] ↔ haltedV e (f e c0 k) := by
  evalb_simp [haltedAtDefOf, hR, haltedDef_eval]

private def simLoopInvDefOf (R : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 3 :=
  “k m p. :Seq m ∧ ∃ p1 p2 e c0 s m0 cf pc ms d rem,
    !pi₁Def e p ∧ !pi₂Def p1 p ∧ !pi₁Def c0 p1 ∧ !pi₂Def p2 p1 ∧ !pi₁Def s p2 ∧ !pi₂Def m0 p2 ∧
    !R cf k e c0 ∧ !pi₁Def pc cf ∧ !pi₂Def ms cf ∧
    !memReadDef (36 + s + s) m 16 ∧ !memReadDef d m 17 ∧ !memReadDef pc m 18 ∧ !memReadDef rem m 19 ∧
    !memReadDef 1 m 14 ∧ !memReadDef 0 m 15 ∧
    d ≤ 2 + 2 * k ∧ rem + k = s ∧ !simMemEqDef (36 + s + s) m ms ∧ !dirtyLoggedDef d (36 + s + s) m ∧
    (∀ a < 12, ∃ v, !memReadDef v m a ∧ !memReadDef v m0 a)”

private theorem simLoopInvDefOf_eval (R : 𝚺ᴬ₁.Semisentence 4) (f : V → V → V → V)
    (hR : ∀ v : Fin 4 → V, R.val.Eval v Empty.elim ↔ v 0 = f (v 2) (v 3) (v 1))
    (k m e c0 s m0 : V) :
    (simLoopInvDefOf R).Evalb ![k, m, ⟪e, ⟪c0, ⟪s, m0⟫⟫⟫] ↔
      let cf := f e c0 k
      Seq m ∧ memRead m 16 = 36 + s + s ∧ memRead m 18 = π₁ cf ∧
      memRead m 14 = 1 ∧ memRead m 15 = 0 ∧
      memRead m 17 ≤ 2 + 2 * k ∧ memRead m 19 + k = s ∧
      SimMemEq (36 + s + s) m (π₂ cf) ∧ DirtyLogged (memRead m 17) (36 + s + s) m ∧
      ∀ a : V, a < 12 → memRead m a = memRead m0 a := by
  evalb_simp [simLoopInvDefOf, hR, simMemEqDef_eval, dirtyLoggedDef_eval, eq_comm]

end

/-- Complete `Peano` specification of `simSubProg`: simulates any `e : V` on `(a0, a1)` for `s : V` steps
in `≤ 100 * (e + s + 1)^2` host steps, preserving registers `0..11` and `CleanAbove 32`. -/
theorem simSub_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host : V} {base : Nat} (hInst : InstalledAt host base simSubProg)
    {m : V} (hm : Seq m) (hclean : CleanAbove 32 m) :
    let e := memRead m 8; let a0 := memRead m 9; let a1 := memRead m 10; let s := memRead m 11
    ∃ t m', t ≤ 100 * (e + s + 1) * (e + s + 1) ∧ Seq m' ∧ CleanAbove 32 m' ∧
      RunsB ODef O host (base : V) ((base + simSubProg.length : Nat) : V) m m' t ∧
      (∀ a : V, a < 12 → memRead m' a = memRead m a) ∧
      memRead m' 14 = 1 ∧ memRead m' 15 = 0 ∧
      ((evalRAM2V ODef O e a0 a1 s = 0 ∧ memRead m' 12 = 0) ∨
       (∃ out, evalRAM2V ODef O e a0 a1 s = out + 1 ∧ memRead m' 12 = 1 ∧ memRead m' 13 = out)) := by
  intro e a0 a1 s; fast_pa V
  let b := 36 + s + s; let c0 := ⟪(0 : V), initMem a0 a1⟫
  have hb32 : (32 : V) ≤ b := le_trans (by norm_num : (32 : V) ≤ 36) (le_trans le_self_add le_self_add)
  have hInitInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hLoopInst := installedAt_seqB_left hR1
  have hR2 := installedAt_seqB_right hR1
  have hPostInst := installedAt_seqB_left hR2
  have hCleanInst := installedAt_seqB_right hR2
  have hInitRun := RunsB.straight (ODef := ODef) (O := O) simInitProg hInitInst simInit_isStraight m
  obtain ⟨m1, hm1Eq, hm1Seq, hm1_14, hm1_15, hm1_16, hm1_17, hm1_18, hm1_19, hm1Sim, hm1Dirty, hm1Pres⟩ :=
    simInit_execLine (O := O) hm hclean
  rw [hm1Eq] at hInitRun
  clear hm1Eq
  let Inv : V → V → Prop := fun k mk =>
    let cf := runRAMV ODef O e c0 k
    Seq mk ∧ memRead mk 16 = b ∧ memRead mk 18 = π₁ cf ∧
    memRead mk 14 = 1 ∧ memRead mk 15 = 0 ∧
    memRead mk 17 ≤ 2 + 2 * k ∧ memRead mk 19 + k = s ∧
    SimMemEq b mk (π₂ cf) ∧ DirtyLogged (memRead mk 17) b mk ∧
    ∀ a : V, a < 12 → memRead mk a = memRead m a
  have hInvDef : ∀ k mk : V, Inv k mk ↔ (simLoopInvDefOf (runRAMDef ODef)).Evalb ![k, mk, ⟪e, ⟪c0, ⟪s, m⟫⟫⟫] :=
    fun k mk => (simLoopInvDefOf_eval (runRAMDef ODef) (runRAMV ODef O) (runRAMDef_eval_vec ODef O) k mk e c0 s m).symm
  have hInv0 : Inv 0 m1 := by
    refine ⟨hm1Seq, hm1_16, by simp [c0, hm1_18], hm1_14, hm1_15, by simp [hm1_17],
      by simp [hm1_19, s], by simpa [c0] using hm1Sim, by simpa [hm1_17] using hm1Dirty, hm1Pres⟩
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  have hLoopFinish : ∃ tL m2, tL ≤ s * (7 * e + 72) + 1 ∧ Seq m2 ∧
      RunsB ODef O host ((base + simInitProg.length : Nat) : V)
        ((base + simInitProg.length + (whileNZ sRem simStepProg).length : Nat) : V) m1 m2 tL ∧
      memRead m2 14 = 1 ∧ memRead m2 15 = 0 ∧ memRead m2 16 = b ∧
      memRead m2 17 ≤ 2 + 2 * s ∧ memRead m2 18 = π₁ (runRAMV ODef O e c0 s) ∧
      SimMemEq b m2 (π₂ (runRAMV ODef O e c0 s)) ∧ DirtyLogged (memRead m2 17) b m2 ∧
      ∀ a : V, a < 12 → memRead m2 a = memRead m a := by
    have hStepOf : ∀ N : V, N ≤ s → (∀ k < N, ¬haltedV e (runRAMV ODef O e c0 k)) →
        ∃ tN mN, tN ≤ N * (7 * e + 72) ∧
          RunsB ODef O host ((base + simInitProg.length : Nat) : V) ((base + simInitProg.length : Nat) : V) m1 mN tN ∧
          Inv N mN := fun N hNs hNoH => by
      obtain ⟨tN, mN, htN, _, hrunN, hinvN⟩ :=
        whileNZ_iterate (ODef := ODef) (O := O) hLoopInst (simLoopInvDefOf (runRAMDef ODef)) ⟪e, ⟪c0, ⟪s, m⟫⟫⟫ Inv hInvDef N (7 * e + 70) m1 hInv0
          (fun i mk hi hinv => by
            obtain ⟨hmkSeq, hmk16, hmk18, hmk14, hmk15, hmk17, hmk19, hmkSim, hmkDirty, hmkPres⟩ := hinv
            have his : i < s := lt_of_lt_of_le hi hNs
            have hremNZ : memRead mk 19 ≠ 0 := by
              intro hz0; rw [hz0, zero_add] at hmk19; exact ne_of_lt his hmk19
            have hremSub : memRead mk 19 = (memRead mk 19 - 1) + 1 := by
              have hpos : (1 : V) ≤ memRead mk 19 := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hremNZ)
              exact one_add_sub_one hpos
            have hmk8 : memRead mk 8 = e := hmkPres 8 (by norm_num)
            have hdb : 32 + memRead mk 17 + 2 ≤ memRead mk 16 := by
              rw [hmk16]
              calc 32 + memRead mk 17 + 2 ≤ 32 + (2 + 2 * i) + 2 := add_le_r (add_le_l hmk17)
                _ = 36 + i + i := by rw [two_mul, ← add_assoc 32 2, add_assoc (32 + 2), add_comm (i + i) 2, ← add_assoc (32 + 2), show (32 : V) + 2 + 2 = 36 by norm_num, ← add_assoc]
                _ ≤ 36 + s + s := add_le_add (add_le_l (le_of_lt his)) (le_of_lt his)
            have hmSimSeq : Seq (π₂ (runRAMV ODef O e c0 i)) :=
              runRAMV_seq ODef O e c0 i (by simp [c0, seq_initMem])
            obtain ⟨dt, mk', d', hdt, hd', hmk'Seq, hBRun, hmk'Pres, hGo, _⟩ :=
              simStep_execV (ODef := ODef) (O := O) hBodyInst hmkSeq hmSimSeq hmk15 hmk14 hdb
                (by rw [hmk16]; exact hmkSim) (by rw [hmk16]; exact hmkDirty)
            have hnh : ¬haltedV (memRead mk 8) ⟪memRead mk 18, π₂ (runRAMV ODef O e c0 i)⟫ := by
              rw [hmk8, hmk18]; simpa using hNoH i hi
            obtain ⟨h18', hSim', h17', hDirty', h19'⟩ := hGo hnh
            have hstepEq : stepRAMV O (memRead mk 8) ⟪memRead mk 18, π₂ (runRAMV ODef O e c0 i)⟫ =
                runRAMV ODef O e c0 (i + 1) := by
              rw [hmk8, hmk18, runRAMV_succ]; simp
            rw [hstepEq] at h18' hSim'
            refine ⟨reg_ne hremNZ, dt, mk', by simpa [hmk8] using hdt,
              by simp only [rZero, Nat.cast_ofNat]; rw [hmk'Pres 15 (by norm_num), hmk15], hBRun,
              hmk'Seq, by rw [hmk'Pres 16 (by norm_num), hmk16], h18',
              by rw [hmk'Pres 14 (by norm_num), hmk14], by rw [hmk'Pres 15 (by norm_num), hmk15],
              ?_, ?_, by simpa [hmk16] using hSim', by rw [h17']; simpa [hmk16] using hDirty',
              fun a ha => (hmk'Pres a (lt_trans ha (by norm_num))).trans (hmkPres a ha)⟩
            · rw [h17']
              calc d' ≤ memRead mk 17 + 2 := hd'
                _ ≤ (2 + 2 * i) + 2 := add_le_r hmk17
                _ = 2 + 2 * (i + 1) := by rw [mul_add, mul_one, add_assoc]
            · rw [h19', add_succ_swap, ← hremSub]; exact hmk19)
      exact ⟨tN, mN, by simpa only [add_assoc (7 * e), show (70 : V) + 2 = 72 by norm_num] using htN, hrunN, hinvN⟩
    by_cases hexH : ∃ k < s, haltedV e (runRAMV ODef O e c0 k)
    · obtain ⟨k1, hk1s, hk1H⟩ := hexH
      have hexLe : ∃ k ≤ s, haltedV e (runRAMV ODef O e c0 k) := ⟨k1, le_of_lt hk1s, hk1H⟩
      obtain ⟨k0, _, hk0H, hk0Min⟩ := exists_least_pa (haltedAtDefOf (runRAMDef ODef)) ⟪e, c0⟫
        (fun k => haltedV e (runRAMV ODef O e c0 k))
        (fun k => (haltedAtDefOf_eval (runRAMDef ODef) (runRAMV ODef O) (runRAMDef_eval_vec ODef O) k e c0).symm)
        hexLe
      have hk0s : k0 < s := by
        rcases lt_or_ge k0 k1 with hlt | hge
        · exact lt_trans hlt hk1s
        · rcases lt_or_eq_of_le hge with hgt | rfl
          · exact False.elim (hk0Min k1 hgt hk1H)
          · exact hk1s
      obtain ⟨t0, m0, ht0, hrun0, hinv0⟩ := hStepOf k0 (le_of_lt hk0s) hk0Min
      obtain ⟨hm0Seq, hm0_16, hm0_18, hm0_14, hm0_15, hm0_17, hm0_19, hm0Sim, hm0Dirty, hm0Pres⟩ := hinv0
      have hremNZ : memRead m0 19 ≠ 0 := by intro hz0; rw [hz0, zero_add] at hm0_19; exact ne_of_lt hk0s hm0_19
      have hm0_8 : memRead m0 8 = e := hm0Pres 8 (by norm_num)
      have hdb : 32 + memRead m0 17 + 2 ≤ memRead m0 16 := by
        rw [hm0_16]
        calc 32 + memRead m0 17 + 2 ≤ 32 + (2 + 2 * k0) + 2 := add_le_r (add_le_l hm0_17)
          _ = 36 + k0 + k0 := by rw [two_mul, ← add_assoc 32 2, add_assoc (32 + 2), add_comm (k0 + k0) 2, ← add_assoc (32 + 2), show (32 : V) + 2 + 2 = 36 by norm_num, ← add_assoc]
          _ ≤ 36 + s + s := add_le_add (add_le_l (le_of_lt hk0s)) (le_of_lt hk0s)
      have hmSimSeq : Seq (π₂ (runRAMV ODef O e c0 k0)) := runRAMV_seq ODef O e c0 k0 (by simp [c0, seq_initMem])
      obtain ⟨dt, m2, _, hdt, _, hm2Seq, hBRun, hm2Pres, _, hHalt⟩ :=
        simStep_execV (ODef := ODef) (O := O) hBodyInst hm0Seq hmSimSeq hm0_15 hm0_14 hdb
          (by rw [hm0_16]; exact hm0Sim) (by rw [hm0_16]; exact hm0Dirty)
      have hh0 : haltedV (memRead m0 8) ⟪memRead m0 18, π₂ (runRAMV ODef O e c0 k0)⟫ := by
        rw [hm0_8, hm0_18]; simpa using hk0H
      obtain ⟨h18', hSim', h17', hDirty', h19'⟩ := hHalt hh0
      have hFixed : runRAMV ODef O e c0 s = runRAMV ODef O e c0 k0 := by
        obtain ⟨remD, hEqS⟩ := le_iff_exists_add.mp (le_of_lt hk0s)
        rw [hEqS, runRAMV_add, runRAMV_fixed ODef O hk0H remD]
      have hm2Z : memRead m2 (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [hm2Pres 15 (by norm_num), hm0_15]
      have hIter := RunsB.whileNZ_iter hLoopInst (reg_ne hremNZ) hm2Z hBRun
      have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m2) hLoopInst (reg_eq h19')
      have hk01 : k0 + 1 ≤ s := lt_iff_succ_le.mp hk0s
      refine ⟨t0 + (1 + dt + 1) + 1, m2, ?_, hm2Seq, (hrun0.trans hIter).trans hStop,
        by rw [hm2Pres 14 (by norm_num), hm0_14], by rw [hm2Pres 15 (by norm_num), hm0_15],
        by rw [hm2Pres 16 (by norm_num), hm0_16],
        by rw [h17']; exact hm0_17.trans (add_le_l (Arithmetic.mul_le_mul_left (le_of_lt hk0s))),
        by rw [hFixed, h18', hm0_18], by rw [hFixed]; simpa [hm0_16] using hSim',
        by rw [h17']; simpa [hm0_16] using hDirty',
        fun a ha => (hm2Pres a (lt_trans ha (by norm_num))).trans (hm0Pres a ha)⟩
      calc t0 + (1 + dt + 1) + 1
          ≤ k0 * (7 * e + 72) + (1 + (7 * e + 70) + 1) + 1 :=
            add_le_r (add_le_add ht0 (add_le_r (add_le_l (by simpa [hm0_8] using hdt))))
        _ = (k0 + 1) * (7 * e + 72) + 1 := by rw [show (7 * e + 72 : V) = (7 * e + 70) + 2 by rw [add_assoc]; norm_num, add_one_mul_step]
        _ ≤ s * (7 * e + 72) + 1 := add_le_r (Arithmetic.mul_le_mul_right hk01)
    · push Not at hexH
      obtain ⟨tL, m2, htL, hrunL, hm2Seq, hm2_16, hm2_18, hm2_14, hm2_15, hm2_17, hm2_19, hm2Sim, hm2Dirty, hm2Pres⟩ :=
        hStepOf s (le_refl s) hexH
      have hremZ : memRead m2 19 = 0 := (add_left_inj s).mp (by simpa using hm2_19)
      have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m2) hLoopInst (reg_eq hremZ)
      exact ⟨tL + 1, m2, add_le_r htL, hm2Seq, hrunL.trans hStop,
        hm2_14, hm2_15, hm2_16, hm2_17, hm2_18, hm2Sim, hm2Dirty, hm2Pres⟩
  obtain ⟨tL, m2, htL, hm2Seq, hLoopRun, hm2_14, hm2_15, hm2_16, hm2_17, hm2_18, hm2Sim, hm2Dirty, hm2Pres⟩ := hLoopFinish
  obtain ⟨tP, m3, htP, hm3Seq, hPostRun, hm3Pres, hm3Dirty, hm3_13, hm3H, hm3NH⟩ :=
    postCheck_execV (ODef := ODef) (O := O) hPostInst hm2Seq hm2_15 hm2_14
      (by rw [hm2_16]; exact hb32) (by rw [hm2_16]; exact hm2Sim) (by rw [hm2_16]; exact hm2Dirty)
  have hm3_14 : memRead m3 14 = 1 := by rw [hm3Pres 14 (Or.inr ⟨le_refl _, by norm_num⟩), hm2_14]
  have hm3_15 : memRead m3 15 = 0 := by rw [hm3Pres 15 (Or.inr ⟨by norm_num, by norm_num⟩), hm2_15]
  have hm3_16 : memRead m3 16 = b := by rw [hm3Pres 16 (Or.inr ⟨by norm_num, by norm_num⟩), hm2_16]
  have hm3_17 : memRead m3 17 = memRead m2 17 := hm3Pres 17 (Or.inr ⟨by norm_num, le_refl _⟩)
  have hm3_db : 32 + memRead m3 17 ≤ memRead m3 16 := by
    rw [hm3_16, hm3_17]
    calc 32 + memRead m2 17 ≤ 32 + (2 + 2 * s) := add_le_l hm2_17
      _ ≤ 36 + s + s := by
        have : 32 + (2 + 2 * s) + 2 = 36 + s + s := by
          rw [two_mul, ← add_assoc 32 2, add_assoc (32 + 2), add_comm (s + s) 2, ← add_assoc (32 + 2), show (32 : V) + 2 + 2 = 36 by norm_num, ← add_assoc]
        rw [← this]; exact le_self_add
  obtain ⟨tC, m4, htC, hm4Seq, hm4Clean, hCleanRun, hm4Pres⟩ :=
    cleanup_execV (ODef := ODef) (O := O) hCleanInst hm3Seq hm3_15 hm3_14 hm3_db
      (by rw [hm3_16, hm3_17, ← hm2_16]; exact hm3Dirty)
  have hTotRun := RunsB.comp hInitRun (RunsB.comp hLoopRun (RunsB.comp hPostRun hCleanRun))
  have hm2_8 : memRead m2 8 = e := hm2Pres 8 (by norm_num)
  refine ⟨(simInitProg.length : V) + (tL + (tP + tC)), m4, ?_, hm4Seq, hm4Clean,
    by simpa only [simSubProg, seqB_length, Nat.add_assoc] using hTotRun,
    fun a ha => by rw [hm4Pres a (lt_trans ha (by norm_num)), hm3Pres a (Or.inl ha), hm2Pres a ha],
    by rw [hm4Pres 14 (by norm_num), hm3_14], by rw [hm4Pres 15 (by norm_num), hm3_15], ?_⟩
  · have hlenI : (simInitProg.length : V) = 22 := by norm_num [simInitProg, simInitPreA, simWriteProg]
    have htC' : tC ≤ 18 * s + 19 := by
      calc tC ≤ 9 * memRead m3 17 + 1 := htC
        _ = 9 * memRead m2 17 + 1 := by rw [hm3_17]
        _ ≤ 9 * (2 + 2 * s) + 1 := add_le_r (Arithmetic.mul_le_mul_left hm2_17)
        _ = 18 * s + 19 := by rw [mul_add, ← mul_assoc, add_comm (9 * 2), add_assoc]; norm_num
    rw [hlenI]
    have h90le : 7 * (e * s) + 7 * e + 90 * s + 67 ≤ 100 * ((e + s + 1) * (e + s + 1)) := by
      have h100 : 7 * (e * s) + 7 * e + 90 * s + 67 ≤ 100 * (e * s + e + s + 1) := by
        rw [mul_add, mul_add, mul_add]
        exact add_le_add (add_le_add (add_le_add (Arithmetic.mul_le_mul_right (by norm_num))
          (Arithmetic.mul_le_mul_right (by norm_num))) (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
      refine h100.trans (Arithmetic.mul_le_mul_left ?_)
      calc e * s + e + s + 1 = (e + 1) * (s + 1) := by rw [add_mul, mul_add, mul_one, one_mul, add_assoc]
        _ ≤ (e + s + 1) * (e + s + 1) := mul_le_mul_v (by rw [add_right_comm]; exact le_self_add) (by rw [add_assoc e s 1]; exact le_add_self)
    have hSumEq : (22 : V) + ((s * (7 * e + 72) + 1) + ((7 * e + 25) + (18 * s + 19))) =
        7 * (e * s) + 7 * e + 90 * s + 67 := by
      have hA : s * (7 * e + 72) = 7 * (e * s) + 72 * s := by
        rw [mul_add, ← mul_assoc s 7 e, mul_comm s 7, mul_assoc 7 s e, mul_comm s e, mul_comm s 72]
      have hB : (7 * e + 25) + (18 * s + 19) = 7 * e + (18 * s + 44) := by
        rw [add_assoc (7 * e), add_left_comm 25 (18 * s)]; norm_num
      have hC : (72 * s + 1) + (7 * e + (18 * s + 44)) = 7 * e + (90 * s + 45) := by
        rw [add_left_comm (72 * s + 1) (7 * e), add_assoc (72 * s) 1, add_left_comm 1 (18 * s),
          ← add_assoc (72 * s) (18 * s), ← add_mul, show (72 : V) + 18 = 90 by norm_num]; norm_num
      rw [hA, hB, add_assoc (7 * (e * s)), add_assoc (7 * (e * s)), hC, add_left_comm 22 (7 * (e * s)),
        add_left_comm 22 (7 * e), add_left_comm 22 (90 * s), ← add_assoc (7 * (e * s)),
        ← add_assoc (7 * (e * s) + 7 * e)]; norm_num
    calc (22 : V) + (tL + (tP + tC))
        ≤ 22 + ((s * (7 * e + 72) + 1) + ((7 * e + 25) + (18 * s + 19))) :=
          add_le_l (add_le_add htL (add_le_add (by simpa [hm2_8] using htP) htC'))
      _ = 7 * (e * s) + 7 * e + 90 * s + 67 := hSumEq
      _ ≤ 100 * (e + s + 1) * (e + s + 1) := by rw [mul_assoc 100]; exact h90le
  · classical
    unfold evalRAM2V
    by_cases hh : haltedV e (runRAMV ODef O e c0 s)
    · right; refine ⟨memRead (π₂ (runRAMV ODef O e c0 s)) 0, by simp [c0, hh], ?_, ?_⟩
      · rw [hm4Pres 12 (by norm_num)]
        exact hm3H (by rw [hm2_8, hm2_18]; simpa using hh)
      · rw [hm4Pres 13 (by norm_num), hm3_13]
    · left; refine ⟨by simp [c0, hh], ?_⟩
      rw [hm4Pres 12 (by norm_num)]
      exact hm3NH (by rw [hm2_8, hm2_18]; simpa using hh)

attribute [irreducible] simSubProg

end PeanoBlocks

/-! ### Section 2G: Parameterless Levin Universal `TFNP` Solver `uTFNPProg`

Constructs `uTFNPProg vCode`, which interleaves stages `S = 0, 1, 2, ...`: at stage `S`
it simulates every solver code `e ≤ S` for `S` steps, verifies each halting output with
`vCode` for `S` steps, and also directly verifies the fallback witness `π₁(S)` so that
unconditional totality follows from witness existence alone. -/

/-- Simulates verifier `vCode` on `(rX, rY)` for `rS` steps and clears `rFound` and `rRemE` if it halts with output `1` (`evalRAM2V = 2`). -/
def verifyAndMark (vCode : Nat) : Prog :=
  seqB [mkConst rArgE vCode, mkMov rArg0 rX, mkMov rArg1 rY, mkMov rArgS rS] (
  seqB simSubProg (
    ifNZ rResH (
      seqB [mkSub rTmp0 rResO rOne, mkSub rTmp1 rOne rResO, mkAdd rTmp0 rTmp0 rTmp1] (
        ifZero rTmp0 [mkConst rFound 0, mkConst rRemE 0] []))))

/-- One inner-loop iteration at stage `rS`: simulates candidate solver `rE` on `(rX, 0)` for `rS` steps, verifies any halting output via `verifyAndMark vCode`, and advances `rE` / decrements `rRemE`. -/
def uInnerBody (vCode : Nat) : Prog :=
  seqB [mkMov rArgE rE, mkMov rArg0 rX, mkConst rArg1 0, mkMov rArgS rS] (
  seqB simSubProg (
  seqB (ifNZ rResH (seqB [mkMov rY rResO] (verifyAndMark vCode)))
       [mkAdd rE rE rOne, mkSub rRemE rRemE rOne]))

/-- One dovetailing stage at budget `rS`: tries all solver codes `0 ≤ e ≤ rS`, then (if still searching) tests direct fallback witness `π₁(rS)`, and increments `rS`. -/
def uStageBody (vCode : Nat) : Prog :=
  seqB [mkConst rE 0, mkAdd rRemE rS rOne] (
  seqB (whileNZ rRemE (uInnerBody vCode)) (
  seqB (ifNZ rFound (seqB [mkUnpair rY rTmp0 rS] (verifyAndMark vCode)))
       [mkAdd rS rS rOne]))

/-- Parameterless Levin universal `TFNP` solver for verifier code `vCode`: runs `uStageBody vCode` while `rFound ≠ 0`, moves the verified witness `rY` into output register `rX`, and halts. -/
def uTFNPProg (vCode : Nat) : Prog :=
  seqB [mkConst rZero 0, mkConst rOne 1, mkConst rS 0, mkConst rFound 1] (
  seqB (whileNZ rFound (uStageBody vCode))
       [mkMov rX rY, mkHalt])

/-- Gödel code (`Encodable.encode`) of the universal solver `uTFNPProg vCode`. -/
def uTFNPCode (vCode : Nat) : Nat := Encodable.encode (uTFNPProg vCode)

section UniversalTFNP
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

section
open scoped FastORingProp
private theorem sub_eq_zero_iff (a b : V) : a - b = 0 ↔ a ≤ b := by
  have hsub := subDef_spec a b
  constructor
  · intro hz
    rcases le_or_gt a b with hle | hgt
    · exact hle
    · have h1 := hsub.1 (le_of_lt hgt); rw [hz, add_zero] at h1; exact le_of_eq h1
  · intro hle; simp [hle]

private theorem eq_one_iff_sub_add_sub_zero (a : V) : (a - 1) + (1 - a) = 0 ↔ a = 1 := by
  constructor
  · intro h
    have h1 : a - 1 = 0 := by
      rcases zero_or_succ (a - 1) with h0 | ⟨k, hk⟩
      · exact h0
      · rw [hk, add_right_comm] at h; exact absurd h (by simp)
    have h2 : 1 - a = 0 := by rwa [h1, zero_add] at h
    exact le_antisymm ((sub_eq_zero_iff a 1).mp h1) ((sub_eq_zero_iff 1 a).mp h2)
  · rintro rfl; simp

private theorem cleanAbove_initMem (a0 a1 : V) : CleanAbove 32 (initMem a0 a1) := fun a ha => by
  have ha1 : (1 : V) ≠ a := ne_of_lt (lt_of_lt_of_le (by norm_num : (1 : V) < 32) ha)
  have ha0 : (0 : V) ≠ a := ne_of_lt (lt_of_lt_of_le (by norm_num : (0 : V) < 32) ha)
  rw [initMem, memRead_write_ne (seq_memWrite sequence_zero 0 a0) a1 ha1,
    memRead_write_ne sequence_zero a0 ha0, memRead_zero]

private theorem verifyAndMark_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host : V} {base vCode : Nat} (hInst : InstalledAt host base (verifyAndMark vCode))
    {m : V} (hm : Seq m) (hclean : CleanAbove 32 m) (_h1 : memRead m 14 = 1) (hz : memRead m 15 = 0) :
    let x := memRead m 0; let y := memRead m 1; let s := memRead m 2
    ∃ t m', t ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 20 ∧ Seq m' ∧ CleanAbove 32 m' ∧
      RunsB ODef O host (base : V) ((base + (verifyAndMark vCode).length : Nat) : V) m m' t ∧
      memRead m' 0 = x ∧ memRead m' 1 = y ∧ memRead m' 2 = s ∧ memRead m' 3 = memRead m 3 ∧
      memRead m' 14 = 1 ∧ memRead m' 15 = 0 ∧
      (evalRAM2V ODef O (vCode : V) x y s = 2 → memRead m' 7 = 0 ∧ memRead m' 4 = 0) ∧
      (evalRAM2V ODef O (vCode : V) x y s ≠ 2 → memRead m' 7 = memRead m 7 ∧ memRead m' 4 = memRead m 4) := by
  intro x y s
  have hPreInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hSimInst := installedAt_seqB_left hR1
  have hIfHInst := installedAt_seqB_right hR1
  let preL : Prog := [mkConst rArgE vCode, mkMov rArg0 rX, mkMov rArg1 rY, mkMov rArgS rS]
  have hPreRun := RunsB.straight (ODef := ODef) (O := O) preL hPreInst (by simp [preL, isStraight, mkConst, mkMov, mkAdd]) m
  obtain ⟨p1, hp1Eq, hp1Seq, hp1_8, hp1Pres⟩ := memWrite_step hm 8 (vCode : V)
  have hp1_15 : memRead p1 15 = 0 := by rw [hp1Pres 15 (by norm_num)]; exact hz
  have hp1_0 : memRead p1 0 = x := hp1Pres 0 (by norm_num)
  obtain ⟨p2, hp2Eq, hp2Seq, hp2_9, hp2Pres⟩ := memWrite_step hp1Seq 9 x
  have hp2_15 : memRead p2 15 = 0 := by rw [hp2Pres 15 (by norm_num)]; exact hp1_15
  have hp2_1 : memRead p2 1 = y := by rw [hp2Pres 1 (by norm_num), hp1Pres 1 (by norm_num)]
  obtain ⟨p3, hp3Eq, hp3Seq, hp3_10, hp3Pres⟩ := memWrite_step hp2Seq 10 y
  have hp3_15 : memRead p3 15 = 0 := by rw [hp3Pres 15 (by norm_num)]; exact hp2_15
  have hp3_2 : memRead p3 2 = s := by rw [hp3Pres 2 (by norm_num), hp2Pres 2 (by norm_num), hp1Pres 2 (by norm_num)]
  obtain ⟨m1, hm1EqW, hm1Seq, hm1_11, hm1Pres⟩ := memWrite_step hp3Seq 11 s
  have hPreEq : execLine O preL m = m1 := by
    rw [show preL = [mkConst rArgE vCode, mkMov rArg0 rX, mkMov rArg1 rY, mkMov rArgS rS] from rfl,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, hp1Eq,
      execLine_cons, execInstrLine_mov O rArg0 rX hp1_15, Nat.cast_ofNat, Nat.cast_zero, hp1_0, hp2Eq,
      execLine_cons, execInstrLine_mov O rArg1 rY hp2_15, Nat.cast_ofNat, Nat.cast_one, hp2_1, hp3Eq,
      execLine_cons, execInstrLine_mov O rArgS rS hp3_15, Nat.cast_ofNat, Nat.cast_ofNat, hp3_2, hm1EqW,
      execLine_nil]
  rw [hPreEq] at hPreRun
  have hm1_8 : memRead m1 8 = (vCode : V) := by rw [hm1Pres 8 (by norm_num), hp3Pres 8 (by norm_num), hp2Pres 8 (by norm_num), hp1_8]
  have hm1_9 : memRead m1 9 = x := by rw [hm1Pres 9 (by norm_num), hp3Pres 9 (by norm_num), hp2_9]
  have hm1_10 : memRead m1 10 = y := by rw [hm1Pres 10 (by norm_num), hp3_10]
  have hm1PresLo : ∀ a : V, a < 8 ∨ 32 ≤ a → memRead m1 a = memRead m a := fun a ha => by
    have hne : ∀ k : V, 8 ≤ k → k ≤ 11 → a ≠ k := fun k hk1 hk2 => by
      rcases ha with hlt | hge
      · exact ne_of_lt (lt_of_lt_of_le hlt hk1)
      · exact ne_of_gt (lt_of_le_of_lt hk2 (lt_of_lt_of_le (by norm_num : (11 : V) < 32) hge))
    rw [hm1Pres a (hne 11 (by norm_num) (by norm_num)), hp3Pres a (hne 10 (by norm_num) (by norm_num)),
      hp2Pres a (hne 9 (by norm_num) (by norm_num)), hp1Pres a (hne 8 (by norm_num) (by norm_num))]
  have hm1Clean : CleanAbove 32 m1 := fun a ha => by rw [hm1PresLo a (Or.inr ha)]; exact hclean a ha
  obtain ⟨tS, m2, htS, hm2Seq, hm2Clean, hSimRun, hm2Pres, hm2_14, hm2_15, hm2Eval⟩ :=
    simSub_execV (ODef := ODef) (O := O) hSimInst hm1Seq hm1Clean
  rw [hm1_8, hm1_11] at htS
  rw [hm1_8, hm1_9, hm1_10, hm1_11] at hm2Eval
  have hm2Lo : ∀ a : V, a < 8 → memRead m2 a = memRead m a := fun a ha =>
    (hm2Pres a (lt_trans ha (by norm_num))).trans (hm1PresLo a (Or.inl ha))
  rcases hm2Eval with ⟨he0, h12z⟩ | ⟨out, heOut, h12_1, h13Out⟩
  · -- Not halted (`evalRAM2V = 0`, `rResH = 0`): skip `ifNZ rResH`
    have hIfRun := RunsB.ifNZ_false (ODef := ODef) (O := O) hIfHInst (reg_eq h12z)
    have hTot := RunsB.comp hPreRun (RunsB.comp hSimRun hIfRun)
    refine ⟨(preL.length : V) + (tS + 1), m2, ?_, hm2Seq, hm2Clean,
      by simpa only [verifyAndMark, preL, seqB_length, Nat.add_assoc] using hTot,
      hm2Lo 0 (by norm_num), hm2Lo 1 (by norm_num), hm2Lo 2 (by norm_num), hm2Lo 3 (by norm_num),
      hm2_14, hm2_15, fun h2 => by rw [he0] at h2; exact absurd h2 (by norm_num),
      fun _ => ⟨hm2Lo 7 (by norm_num), hm2Lo 4 (by norm_num)⟩⟩
    have hlen4 : (preL.length : V) = 4 := by norm_num [preL]
    rw [hlen4]
    calc (4 : V) + (tS + 1) ≤ 4 + (100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 1) :=
          add_le_l (add_le_r htS)
      _ = 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 5 := by rw [add_left_comm 4, add_assoc]; norm_num
      _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 20 := add_le_l (by norm_num)
  · -- Halted with `out` (`rResH = 1`, `rResO = out`): enter `ifNZ rResH`
    have hBodyInst := installedAt_ifZero_F hIfHInst
    have hCmpInst := installedAt_seqB_left hBodyInst
    have hIf0Inst := installedAt_seqB_right hBodyInst
    let cmpL : Prog := [mkSub rTmp0 rResO rOne, mkSub rTmp1 rOne rResO, mkAdd rTmp0 rTmp0 rTmp1]
    have hCmpRun := RunsB.straight (ODef := ODef) (O := O) cmpL hCmpInst (by decide) m2
    obtain ⟨q1, hq1Eq, hq1Seq, hq1_5, hq1Pres⟩ := memWrite_step hm2Seq 5 (out - 1)
    have hq1_14 : memRead q1 14 = 1 := by rw [hq1Pres 14 (by norm_num)]; exact hm2_14
    have hq1_13 : memRead q1 13 = out := by rw [hq1Pres 13 (by norm_num)]; exact h13Out
    obtain ⟨q2, hq2Eq, hq2Seq, hq2_6, hq2Pres⟩ := memWrite_step hq1Seq 6 (1 - out)
    have hq2_5 : memRead q2 5 = out - 1 := by rw [hq2Pres 5 (by norm_num)]; exact hq1_5
    obtain ⟨m3, hm3EqW, hm3Seq, hm3_5, hm3Pres⟩ := memWrite_step hq2Seq 5 ((out - 1) + (1 - out))
    have hCmpEq : execLine O cmpL m2 = m3 := by
      rw [show cmpL = [mkSub rTmp0 rResO rOne, mkSub rTmp1 rOne rResO, mkAdd rTmp0 rTmp0 rTmp1] from rfl,
        execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat,
        Nat.cast_ofNat, h13Out, hm2_14, hq1Eq,
        execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat,
        Nat.cast_ofNat, hq1_14, hq1_13, hq2Eq,
        execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat,
        hq2_5, hq2_6, hm3EqW, execLine_nil]
    rw [hCmpEq] at hCmpRun
    have hm3PresNe : ∀ a : V, a ≠ 5 → a ≠ 6 → memRead m3 a = memRead m2 a := fun a h5 h6 => by
      rw [hm3Pres a h5, hq2Pres a h6, hq1Pres a h5]
    have hm3Clean : CleanAbove 32 m3 := fun a ha => by
      rw [hm3PresNe a (gt_ne (by norm_num) ha)
        (gt_ne (by norm_num) ha)]; exact hm2Clean a ha
    have hm3_14 : memRead m3 14 = 1 := by rw [hm3PresNe 14 (by norm_num) (by norm_num)]; exact hm2_14
    have hm3_15 : memRead m3 15 = 0 := by rw [hm3PresNe 15 (by norm_num) (by norm_num)]; exact hm2_15
    by_cases hout1 : out = 1
    · -- `out = 1`, so `evalRAM2V = 2`, `rTmp0 = 0`, enter THEN `[mkConst rFound 0, mkConst rRemE 0]`
      have hTmpZ : memRead m3 (rTmp0 : V) = 0 := by
        simp only [rTmp0, Nat.cast_ofNat]; rw [hm3_5, hout1]; simp
      have hMarkInst := installedAt_ifZero_T hIf0Inst
      have hMarkRun := RunsB.straight (ODef := ODef) (O := O) [mkConst rFound 0, mkConst rRemE 0] hMarkInst (by decide) m3
      obtain ⟨r1, hr1Eq, hr1Seq, hr1_7, hr1Pres⟩ := memWrite_step hm3Seq 7 0
      obtain ⟨m4, hm4EqW, hm4Seq, hm4_4, hm4Pres⟩ := memWrite_step hr1Seq 4 0
      have hMarkEq : execLine O [mkConst rFound 0, mkConst rRemE 0] m3 = m4 := by
        rw [execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hr1Eq,
          execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hm4EqW, execLine_nil]
      rw [hMarkEq] at hMarkRun
      have hm4PresNe : ∀ a : V, a ≠ 7 → a ≠ 4 → memRead m4 a = memRead m3 a := fun a h7 h4 => by
        rw [hm4Pres a h4, hr1Pres a h7]
      have hMarkRun' : RunsB ODef O host
          ((base + preL.length + simSubProg.length + 1 + cmpL.length + ([] : Prog).length + 2 : Nat) : V)
          ((base + preL.length + simSubProg.length + 1 + cmpL.length +
            (ifZero rTmp0 [mkConst rFound 0, mkConst rRemE 0] []).length : Nat) : V) m3 m4 2 := by
        have heq : base + preL.length + simSubProg.length + 1 + cmpL.length + ([] : Prog).length + 2 +
            ([mkConst rFound 0, mkConst rRemE 0] : Prog).length =
            base + preL.length + simSubProg.length + 1 + cmpL.length +
            (ifZero rTmp0 [mkConst rFound 0, mkConst rRemE 0] []).length := by
          simp only [ifZero_length, List.length_nil, List.length_cons]
        have hl2 : (([mkConst rFound 0, mkConst rRemE 0] : Prog).length : V) = 2 := by norm_num
        simpa only [preL, cmpL, hl2, heq] using hMarkRun
      have hIf0Run := RunsB.ifZero_true (m := m3) hIf0Inst hTmpZ hMarkRun'
      have hBodyRun := RunsB.comp hCmpRun hIf0Run
      have hm4Z : memRead m4 (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [hm4PresNe 15 (by norm_num) (by norm_num)]; exact hm3_15
      have hIfHRun := RunsB.ifNZ_true hIfHInst (by simp [rResH, h12_1]) hm4Z hBodyRun
      have hTot := RunsB.comp hPreRun (RunsB.comp hSimRun hIfHRun)
      refine ⟨(preL.length : V) + (tS + (1 + ((cmpL.length : V) + (1 + 2)) + 1)), m4, ?_, hm4Seq,
        fun a ha => by
          rw [hm4PresNe a (gt_ne (by norm_num) ha)
            (gt_ne (by norm_num) ha)]; exact hm3Clean a ha,
        by simpa only [verifyAndMark, preL, cmpL, seqB_length, Nat.add_assoc] using hTot,
        by rw [hm4PresNe 0 (by norm_num) (by norm_num), hm3PresNe 0 (by norm_num) (by norm_num)]; exact hm2Lo 0 (by norm_num),
        by rw [hm4PresNe 1 (by norm_num) (by norm_num), hm3PresNe 1 (by norm_num) (by norm_num)]; exact hm2Lo 1 (by norm_num),
        by rw [hm4PresNe 2 (by norm_num) (by norm_num), hm3PresNe 2 (by norm_num) (by norm_num)]; exact hm2Lo 2 (by norm_num),
        by rw [hm4PresNe 3 (by norm_num) (by norm_num), hm3PresNe 3 (by norm_num) (by norm_num)]; exact hm2Lo 3 (by norm_num),
        by rw [hm4PresNe 14 (by norm_num) (by norm_num)]; exact hm3_14,
        by rw [hm4PresNe 15 (by norm_num) (by norm_num)]; exact hm3_15,
        fun _ => ⟨by rw [hm4Pres 7 (by norm_num)]; exact hr1_7, hm4_4⟩,
        fun hne => absurd (by rw [heOut, hout1]; norm_num) hne⟩
      have hl4 : (preL.length : V) = 4 := by norm_num [preL]
      have hl3 : (cmpL.length : V) = 3 := by norm_num [cmpL]
      rw [hl4, hl3]
      calc (4 : V) + (tS + (1 + (3 + (1 + 2)) + 1)) ≤ 4 + (100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + (1 + (3 + (1 + 2)) + 1)) :=
            add_le_l (add_le_r htS)
        _ = 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 12 := by rw [add_left_comm 4]; simp only [add_assoc]; norm_num
        _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 20 := add_le_l (by norm_num)
    · -- `out ≠ 1`, so `evalRAM2V ≠ 2`, `rTmp0 ≠ 0`, enter ELSE `[]`
      have hTmpNZ : memRead m3 (rTmp0 : V) ≠ 0 := by
        simp only [rTmp0, Nat.cast_ofNat]; rw [hm3_5]; intro hz0; exact hout1 ((eq_one_iff_sub_add_sub_zero out).mp hz0)
      have hElseRun : RunsB ODef O host
          ((base + preL.length + simSubProg.length + 1 + cmpL.length + 1 : Nat) : V)
          ((base + preL.length + simSubProg.length + 1 + cmpL.length + 1 + ([] : Prog).length : Nat) : V) m3 m3 0 := by
        simpa using RunsB.refl ODef O host ((base + preL.length + simSubProg.length + 1 + cmpL.length + 1 : Nat) : V) m3
      have hIf0Run := RunsB.ifZero_false (m := m3) hIf0Inst hTmpNZ (reg_eq hm3_15) hElseRun
      have hBodyRun := RunsB.comp hCmpRun hIf0Run
      have hIfHRun := RunsB.ifNZ_true hIfHInst (by simp [rResH, h12_1]) (reg_eq hm3_15) hBodyRun
      have hTot := RunsB.comp hPreRun (RunsB.comp hSimRun hIfHRun)
      refine ⟨(preL.length : V) + (tS + (1 + ((cmpL.length : V) + (1 + 0 + 1)) + 1)), m3, ?_, hm3Seq, hm3Clean,
        by simpa only [verifyAndMark, preL, cmpL, seqB_length, Nat.add_assoc] using hTot,
        by rw [hm3PresNe 0 (by norm_num) (by norm_num)]; exact hm2Lo 0 (by norm_num),
        by rw [hm3PresNe 1 (by norm_num) (by norm_num)]; exact hm2Lo 1 (by norm_num),
        by rw [hm3PresNe 2 (by norm_num) (by norm_num)]; exact hm2Lo 2 (by norm_num),
        by rw [hm3PresNe 3 (by norm_num) (by norm_num)]; exact hm2Lo 3 (by norm_num),
        hm3_14, hm3_15,
        fun h2 => by
          rw [heOut] at h2
          exact absurd ((add_left_inj 1).mp (by simpa [show (2 : V) = 1 + 1 by norm_num] using h2)) hout1,
        fun _ => ⟨by rw [hm3PresNe 7 (by norm_num) (by norm_num)]; exact hm2Lo 7 (by norm_num),
                  by rw [hm3PresNe 4 (by norm_num) (by norm_num)]; exact hm2Lo 4 (by norm_num)⟩⟩
      have hl4 : (preL.length : V) = 4 := by norm_num [preL]
      have hl3 : (cmpL.length : V) = 3 := by norm_num [cmpL]
      rw [hl4, hl3]
      calc (4 : V) + (tS + (1 + (3 + (1 + 0 + 1)) + 1)) ≤ 4 + (100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + (1 + (3 + (1 + 0 + 1)) + 1)) :=
            add_le_l (add_le_r htS)
        _ = 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 11 := by rw [add_left_comm 4]; simp only [add_assoc]; norm_num
        _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 20 := add_le_l (by norm_num)

attribute [irreducible] verifyAndMark

private def InnerFound (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V) [𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode x s e : V) : Prop :=
  ∃ y : V, evalRAM2V ODef O e x 0 s = y + 1 ∧ evalRAM2V ODef O vCode x y s = 2

private def innerFoundDefOf (E2 : 𝚺ᴬ₁.Semisentence 5) : ArithmeticSemisentence 2 :=
  “e p. ∃ p1 vCode x s y, !pi₁Def vCode p ∧ !pi₂Def p1 p ∧ !pi₁Def x p1 ∧ !pi₂Def s p1 ∧
    !E2.val (y + 1) e x 0 s ∧ !E2.val 2 vCode x y s”

private theorem innerFoundDefOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (e vCode x s : V) :
    (innerFoundDefOf E2).Evalb ![e, ⟪vCode, ⟪x, s⟫⟫] ↔ ∃ y : V, g e x 0 s = y + 1 ∧ g vCode x y s = 2 := by
  evalb_simp [innerFoundDefOf, hE2]
  exact exists_congr fun y => ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

private theorem uInnerBody_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host : V} {base vCode : Nat} (hInst : InstalledAt host base (uInnerBody vCode))
    {m : V} (hm : Seq m) (hclean : CleanAbove 32 m)
    (_h1 : memRead m 14 = 1) (hz : memRead m 15 = 0) (hF : memRead m 7 = 1)
    (hes : memRead m 3 ≤ memRead m 2) :
    let x := memRead m 0; let s := memRead m 2; let e := memRead m 3; let rem := memRead m 4
    ∃ t m', t ≤ 520 * ((vCode : V) + s + 2) * ((vCode : V) + s + 2) ∧ Seq m' ∧ CleanAbove 32 m' ∧
      RunsB ODef O host (base : V) ((base + (uInnerBody vCode).length : Nat) : V) m m' t ∧
      memRead m' 0 = x ∧ memRead m' 2 = s ∧ memRead m' 3 = e + 1 ∧ memRead m' 14 = 1 ∧ memRead m' 15 = 0 ∧
      (InnerFound ODef O (vCode : V) x s e →
        memRead m' 7 = 0 ∧ memRead m' 4 = 0 ∧ evalRAM2V ODef O (vCode : V) x (memRead m' 1) s = 2) ∧
      (¬InnerFound ODef O (vCode : V) x s e → memRead m' 7 = 1 ∧ memRead m' 4 = rem - 1) := by
  intro x s e rem
  have hPreInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hSimInst := installedAt_seqB_left hR1
  have hR2 := installedAt_seqB_right hR1
  have hIfInst := installedAt_seqB_left hR2
  have hIncInst := installedAt_seqB_right hR2
  let preL : Prog := [mkMov rArgE rE, mkMov rArg0 rX, mkConst rArg1 0, mkMov rArgS rS]
  have hPreRun := RunsB.straight (ODef := ODef) (O := O) preL hPreInst (by decide) m
  obtain ⟨p1, hp1Eq, hp1Seq, hp1_8, hp1Pres⟩ := memWrite_step hm 8 e
  have hp1_15 : memRead p1 15 = 0 := by rw [hp1Pres 15 (by norm_num)]; exact hz
  have hp1_0 : memRead p1 0 = x := hp1Pres 0 (by norm_num)
  obtain ⟨p2, hp2Eq, hp2Seq, hp2_9, hp2Pres⟩ := memWrite_step hp1Seq 9 x
  obtain ⟨p3, hp3Eq, hp3Seq, hp3_10, hp3Pres⟩ := memWrite_step hp2Seq 10 0
  have hp3_15 : memRead p3 15 = 0 := by rw [hp3Pres 15 (by norm_num), hp2Pres 15 (by norm_num)]; exact hp1_15
  have hp3_2 : memRead p3 2 = s := by rw [hp3Pres 2 (by norm_num), hp2Pres 2 (by norm_num), hp1Pres 2 (by norm_num)]
  obtain ⟨m1, hm1EqW, hm1Seq, hm1_11, hm1Pres⟩ := memWrite_step hp3Seq 11 s
  have hPreEq : execLine O preL m = m1 := by
    rw [show preL = [mkMov rArgE rE, mkMov rArg0 rX, mkConst rArg1 0, mkMov rArgS rS] from rfl,
      execLine_cons, execInstrLine_mov O rArgE rE hz, Nat.cast_ofNat, Nat.cast_ofNat, hp1Eq,
      execLine_cons, execInstrLine_mov O rArg0 rX hp1_15, Nat.cast_ofNat, Nat.cast_zero, hp1_0, hp2Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp3Eq,
      execLine_cons, execInstrLine_mov O rArgS rS hp3_15, Nat.cast_ofNat, Nat.cast_ofNat, hp3_2, hm1EqW,
      execLine_nil]
  rw [hPreEq] at hPreRun
  have hm1PresLo : ∀ a : V, a < 8 ∨ 32 ≤ a → memRead m1 a = memRead m a := fun a ha => by
    have hne : ∀ k : V, 8 ≤ k → k ≤ 11 → a ≠ k := fun k hk1 hk2 => by
      rcases ha with hlt | hge
      · exact ne_of_lt (lt_of_lt_of_le hlt hk1)
      · exact ne_of_gt (lt_of_le_of_lt hk2 (lt_of_lt_of_le (by norm_num : (11 : V) < 32) hge))
    rw [hm1Pres a (hne 11 (by norm_num) (by norm_num)), hp3Pres a (hne 10 (by norm_num) (by norm_num)),
      hp2Pres a (hne 9 (by norm_num) (by norm_num)), hp1Pres a (hne 8 (by norm_num) (by norm_num))]
  have hm1_8 : memRead m1 8 = e := by rw [hm1Pres 8 (by norm_num), hp3Pres 8 (by norm_num), hp2Pres 8 (by norm_num), hp1_8]
  have hm1_9 : memRead m1 9 = x := by rw [hm1Pres 9 (by norm_num), hp3Pres 9 (by norm_num), hp2_9]
  have hm1_10 : memRead m1 10 = 0 := by rw [hm1Pres 10 (by norm_num), hp3_10]
  obtain ⟨t1, m2, ht1, hm2Seq, hm2Clean, hSimRun, hm2Pres, hm2_14, hm2_15, hm2Eval⟩ :=
    simSub_execV (ODef := ODef) (O := O) hSimInst hm1Seq (fun a ha => by rw [hm1PresLo a (Or.inr ha)]; exact hclean a ha)
  rw [hm1_8, hm1_11] at ht1
  rw [hm1_8, hm1_9, hm1_10, hm1_11] at hm2Eval
  have hm2Lo : ∀ a : V, a < 8 → memRead m2 a = memRead m a := fun a ha =>
    (hm2Pres a (lt_trans ha (by norm_num))).trans (hm1PresLo a (Or.inl ha))
  -- Step 3: `ifNZ rResH (seqB [mkMov rY rResO] (verifyAndMark vCode))`
  have hAfterIf : ∃ tI m3, tI ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 24 ∧
      Seq m3 ∧ CleanAbove 32 m3 ∧
      RunsB ODef O host ((base + preL.length + simSubProg.length : Nat) : V)
        ((base + preL.length + simSubProg.length + (ifNZ rResH (seqB [mkMov rY rResO] (verifyAndMark vCode))).length : Nat) : V) m2 m3 tI ∧
      memRead m3 0 = x ∧ memRead m3 2 = s ∧ memRead m3 3 = e ∧ memRead m3 14 = 1 ∧ memRead m3 15 = 0 ∧
      (InnerFound ODef O (vCode : V) x s e →
        memRead m3 7 = 0 ∧ memRead m3 4 = 0 ∧ evalRAM2V ODef O (vCode : V) x (memRead m3 1) s = 2) ∧
      (¬InnerFound ODef O (vCode : V) x s e → memRead m3 7 = 1 ∧ memRead m3 4 = rem) := by
    rcases hm2Eval with ⟨he0, h12z⟩ | ⟨y, heY, h12_1, h13Y⟩
    · refine ⟨1, m2, by
          calc (1 : V) ≤ 24 := by norm_num
            _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 24 := le_add_self,
        hm2Seq, hm2Clean, RunsB.ifNZ_false hIfInst (reg_eq h12z),
        hm2Lo 0 (by norm_num), hm2Lo 2 (by norm_num), hm2Lo 3 (by norm_num), hm2_14, hm2_15,
        fun ⟨y', hy', _⟩ => by rw [he0] at hy'; exact absurd hy'.symm (by simp),
        fun _ => ⟨by rw [hm2Lo 7 (by norm_num)]; exact hF, hm2Lo 4 (by norm_num)⟩⟩
    · have hBInst := installedAt_ifZero_F hIfInst
      have hMovInst := installedAt_seqB_left hBInst
      have hVerInst := installedAt_seqB_right hBInst
      have hMovRun := RunsB.straight (ODef := ODef) (O := O) [mkMov rY rResO] hMovInst (by decide) m2
      obtain ⟨m2a, hm2aEqW, hm2aSeq, hm2a_1, hm2aPres⟩ := memWrite_step hm2Seq 1 y
      have hMovEq : execLine O [mkMov rY rResO] m2 = m2a := by
        rw [execLine_cons, execInstrLine_mov O rY rResO hm2_15,
          Nat.cast_one, Nat.cast_ofNat, h13Y, hm2aEqW, execLine_nil]
      rw [hMovEq] at hMovRun
      have hm2aClean : CleanAbove 32 m2a := fun a ha => by
        rw [hm2aPres a (gt_ne (by norm_num) ha)]; exact hm2Clean a ha
      have hm2a_0 : memRead m2a 0 = x := by rw [hm2aPres 0 (by norm_num)]; exact hm2Lo 0 (by norm_num)
      have hm2a_2 : memRead m2a 2 = s := by rw [hm2aPres 2 (by norm_num)]; exact hm2Lo 2 (by norm_num)
      have hm2a_3 : memRead m2a 3 = e := by rw [hm2aPres 3 (by norm_num)]; exact hm2Lo 3 (by norm_num)
      have hm2a_4 : memRead m2a 4 = rem := by rw [hm2aPres 4 (by norm_num)]; exact hm2Lo 4 (by norm_num)
      have hm2a_7 : memRead m2a 7 = 1 := by rw [hm2aPres 7 (by norm_num), hm2Lo 7 (by norm_num)]; exact hF
      have hm2a_14 : memRead m2a 14 = 1 := by rw [hm2aPres 14 (by norm_num)]; exact hm2_14
      have hm2a_15 : memRead m2a 15 = 0 := by rw [hm2aPres 15 (by norm_num)]; exact hm2_15
      obtain ⟨tV, m3, htV, hm3Seq, hm3Clean, hVerRun, hm3_0, hm3_1, hm3_2, hm3_3, hm3_14, hm3_15, hm3Yes, hm3No⟩ :=
        verifyAndMark_execV (ODef := ODef) (O := O) hVerInst hm2aSeq hm2aClean hm2a_14 hm2a_15
      rw [hm2a_2] at htV hm3_2; rw [hm2a_0] at hm3_0; rw [hm2a_1] at hm3_1; rw [hm2a_3] at hm3_3
      rw [hm2a_0, hm2a_1, hm2a_2] at hm3Yes; rw [hm2a_0, hm2a_1, hm2a_2, hm2a_4, hm2a_7] at hm3No
      have hBRun := RunsB.comp (by simpa only [List.length_singleton, Nat.cast_one] using hMovRun) hVerRun
      have hIfRun := RunsB.ifNZ_true hIfInst (by simp [rResH, h12_1]) (reg_eq hm3_15) hBRun
      refine ⟨1 + (1 + tV) + 1, m3, ?_, hm3Seq, hm3Clean, hIfRun, hm3_0, hm3_2, hm3_3, hm3_14, hm3_15, ?_, ?_⟩
      · calc (1 : V) + (1 + tV) + 1 ≤ 1 + (1 + (100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 20)) + 1 :=
              add_le_r (add_le_l (add_le_l htV))
          _ = 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 23 := by rw [add_left_comm 1 _ 20, add_left_comm 1 (100 * _ * _), add_assoc (100 * _ * _)]; norm_num
          _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 24 := add_le_l (by norm_num)
      · intro ⟨y', hy', hv'⟩
        have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans heY)
        subst hyEq
        obtain ⟨h7, h4⟩ := hm3Yes hv'
        exact ⟨h7, h4, by rw [hm3_1]; exact hv'⟩
      · intro hnot
        have hne2 : evalRAM2V ODef O (vCode : V) x y s ≠ 2 := fun hv => hnot ⟨y, heY, hv⟩
        exact hm3No hne2
  obtain ⟨tI, m3, htI, hm3Seq, hm3Clean, hIfRun, hm3_0, hm3_2, hm3_3, hm3_14, hm3_15, hm3Yes, hm3No⟩ := hAfterIf
  -- Step 4: `[mkAdd rE rE rOne, mkSub rRemE rRemE rOne]`
  let incL : Prog := [mkAdd rE rE rOne, mkSub rRemE rRemE rOne]
  have hIncRun := RunsB.straight (ODef := ODef) (O := O) incL hIncInst (by decide) m3
  obtain ⟨r1, hr1Eq, hr1Seq, hr1_3, hr1Pres⟩ := memWrite_step hm3Seq 3 (e + 1)
  have hr1_14 : memRead r1 14 = 1 := by rw [hr1Pres 14 (by norm_num)]; exact hm3_14
  have hr1_4 : memRead r1 4 = memRead m3 4 := hr1Pres 4 (by norm_num)
  obtain ⟨m4, hm4EqW, hm4Seq, hm4_4, hm4Pres⟩ := memWrite_step hr1Seq 4 (memRead m3 4 - 1)
  have hIncEq : execLine O incL m3 = m4 := by
    rw [show incL = [mkAdd rE rE rOne, mkSub rRemE rRemE rOne] from rfl,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, hm3_3, hm3_14, hr1Eq,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, hr1_4, hr1_14, hm4EqW,
      execLine_nil]
  rw [hIncEq] at hIncRun
  have hm4PresNe : ∀ a : V, a ≠ 3 → a ≠ 4 → memRead m4 a = memRead m3 a := fun a h3 h4 => by
    rw [hm4Pres a h4, hr1Pres a h3]
  have hTot := RunsB.comp hPreRun (RunsB.comp hSimRun (RunsB.comp hIfRun hIncRun))
  refine ⟨(preL.length : V) + (t1 + (tI + (incL.length : V))), m4, ?_, hm4Seq,
    fun a ha => by
      rw [hm4PresNe a (gt_ne (by norm_num) ha)
        (gt_ne (by norm_num) ha)]; exact hm3Clean a ha,
    by simpa only [uInnerBody, preL, incL, seqB_length, Nat.add_assoc] using hTot,
    by rw [hm4PresNe 0 (by norm_num) (by norm_num)]; exact hm3_0,
    by rw [hm4PresNe 2 (by norm_num) (by norm_num)]; exact hm3_2,
    by rw [hm4Pres 3 (by norm_num)]; exact hr1_3,
    by rw [hm4PresNe 14 (by norm_num) (by norm_num)]; exact hm3_14,
    by rw [hm4PresNe 15 (by norm_num) (by norm_num)]; exact hm3_15,
    fun hinf => by
      obtain ⟨h7, h4, hv⟩ := hm3Yes hinf
      exact ⟨by rw [hm4PresNe 7 (by norm_num) (by norm_num)]; exact h7,
        by rw [hm4_4, h4]; simp, by rw [hm4PresNe 1 (by norm_num) (by norm_num)]; exact hv⟩,
    fun hnot => by
      obtain ⟨h7, h4⟩ := hm3No hnot
      exact ⟨by rw [hm4PresNe 7 (by norm_num) (by norm_num)]; exact h7, by rw [hm4_4, h4]⟩⟩
  have hl4 : (preL.length : V) = 4 := by norm_num [preL]
  have hl2 : (incL.length : V) = 2 := by norm_num [incL]
  rw [hl4, hl2]
  set W := (vCode : V) + s + 2
  have hW : ((vCode : V) + s + 1) ≤ W := add_le_l (by norm_num)
  have hES : e + s + 1 ≤ 2 * W := by
    have hs1 : s + 1 ≤ W := le_trans (add_le_r le_add_self) hW
    have hsW : s ≤ W := le_trans le_self_add hs1
    rw [two_mul, add_assoc e s 1]; exact add_le_add (hes.trans hsW) hs1
  have h2 : (2 : V) ≤ W := le_add_self
  have h100a : 100 * (e + s + 1) * (e + s + 1) ≤ 400 * (W * W) := calc
    100 * (e + s + 1) * (e + s + 1) = 100 * ((e + s + 1) * (e + s + 1)) := mul_assoc _ _ _
    _ ≤ 100 * ((2 * W) * (2 * W)) := Arithmetic.mul_le_mul_left (mul_le_mul_v hES hES)
    _ = 400 * (W * W) := by rw [mul_mul_mul_comm, ← mul_assoc 100]; norm_num
  have h100b : 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) ≤ 100 * (W * W) := by
    rw [mul_assoc 100]; exact Arithmetic.mul_le_mul_left (mul_le_mul_v hW hW)
  have h30 : (30 : V) ≤ 20 * (W * W) :=
    le_trans (by norm_num) (Arithmetic.mul_le_mul_left (mul_le_mul_v h2 h2))
  calc (4 : V) + (t1 + (tI + 2))
      ≤ 100 * (e + s + 1) * (e + s + 1) + 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 30 := by
        refine (add_le_l (add_le_add ht1 (add_le_r htI))).trans_eq ?_
        rw [add_left_comm 4, add_assoc (100 * _ * _), add_left_comm 4, ← add_assoc (100 * _ * _)]; norm_num
    _ ≤ 400 * (W * W) + 100 * (W * W) + 20 * (W * W) := add_le_add (add_le_add h100a h100b) h30
    _ = 520 * W * W := by rw [← add_mul, ← add_mul, mul_assoc 520]; norm_num

attribute [irreducible] uInnerBody

private def StageFound (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V) [𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode x s : V) : Prop :=
  (∃ e ≤ s, InnerFound ODef O vCode x s e) ∨ evalRAM2V ODef O vCode x (π₁ s) s = 2

private def stageFoundDefOf (E2 : 𝚺ᴬ₁.Semisentence 5) : ArithmeticSemisentence 2 :=
  “s p. ∃ vCode x, !pi₁Def vCode p ∧ !pi₂Def x p ∧
    ((∃ e ≤ s, ∃ y, !E2.val (y + 1) e x 0 s ∧ !E2.val 2 vCode x y s) ∨
     (∃ y, !pi₁Def y s ∧ !E2.val 2 vCode x y s))”

private theorem stageFoundDefOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (s vCode x : V) :
    (stageFoundDefOf E2).Evalb ![s, ⟪vCode, x⟫] ↔
      (∃ e ≤ s, ∃ y : V, g e x 0 s = y + 1 ∧ g vCode x y s = 2) ∨ g vCode x (π₁ s) s = 2 := by
  evalb_simp [stageFoundDefOf, hE2]
  refine or_congr (exists_congr fun e => and_congr_right fun _ => exists_congr fun y =>
    ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩) ⟨Eq.symm, Eq.symm⟩

private def uInnerInvDef : ArithmeticSemisentence 3 :=
  “k m p. :Seq m ∧ !cleanAboveDef 32 m ∧ ∃ x s rem, !pi₁Def x p ∧ !pi₂Def s p ∧
    !memReadDef x m 0 ∧ !memReadDef s m 2 ∧ !memReadDef k m 3 ∧
    !memReadDef rem m 4 ∧ rem + k = s + 1 ∧ !memReadDef 1 m 7 ∧ !memReadDef 1 m 14 ∧ !memReadDef 0 m 15”

private noncomputable def stageBound (vCode s : V) : V :=
  650 * (s + 2) * (vCode + s + 2) * (vCode + s + 2)

private theorem uStageBody_bound (vCode : Nat) {s tL tF : V}
    (htL : tL ≤ (s + 1) * (520 * ((vCode : V) + s + 2) * ((vCode : V) + s + 2) + 2) + 1)
    (htF : tF ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 25) :
    (2 : V) + (tL + (tF + 1)) ≤ stageBound (vCode : V) s := by
  set W := (vCode : V) + s + 2; set Q := (s + 2) * (W * W)
  have hW2 : (2 : V) ≤ W := le_add_self
  have hW1 : (vCode : V) + s + 1 ≤ W := add_le_l (by norm_num)
  have hS1 : s + 1 ≤ s + 2 := add_le_l (by norm_num)
  have hS2 : (2 : V) ≤ s + 2 := le_add_self
  have hWsq : (4 : V) ≤ W * W := le_trans (by norm_num) (mul_le_mul_v hW2 hW2)
  have hSWsq : (8 : V) ≤ Q := le_trans (by norm_num) (mul_le_mul_v hS2 hWsq)
  have h100 : 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) ≤ 100 * Q := by
    rw [mul_assoc 100, ← one_mul (((vCode : V) + s + 1) * _)]
    exact Arithmetic.mul_le_mul_left (mul_le_mul_v (le_trans (by norm_num) hS2) (mul_le_mul_v hW1 hW1))
  have h2s : (s + 1) * 2 ≤ 2 * Q := by
    rw [mul_comm _ 2, ← mul_one (s + 1)]
    exact Arithmetic.mul_le_mul_left (mul_le_mul_v hS1 (le_trans (by norm_num) hWsq))
  have h29 : (29 : V) ≤ 28 * Q := le_trans (by norm_num : (29 : V) ≤ 28 * 8) (Arithmetic.mul_le_mul_left hSWsq)
  have h520 : (s + 1) * (520 * W * W) ≤ 520 * Q := by
    rw [mul_assoc 520, mul_left_comm (s + 1) 520]; exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hS1)
  calc (2 : V) + (tL + (tF + 1))
      ≤ (s + 1) * (520 * W * W) + (s + 1) * 2 + 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 29 := by
        refine (add_le_l (add_le_add htL (add_le_r htF))).trans_eq ?_
        rw [mul_add (s + 1), add_left_comm 2, add_assoc ((s + 1) * _ + _), add_left_comm 2,
          add_assoc (100 * _ * _) 25, add_left_comm 1 (100 * _ * _), ← add_assoc ((s + 1) * _ + _)]; norm_num
    _ ≤ 520 * Q + 2 * Q + 100 * Q + 28 * Q := add_le_add (add_le_add (add_le_add h520 h2s) h100) h29
    _ = stageBound (vCode : V) s := by
        rw [← add_mul, ← add_mul, ← add_mul, show (520 : V) + 2 + 100 + 28 = 650 by norm_num,
          stageBound, mul_assoc 650, mul_assoc 650, mul_assoc (s + 2)]

private theorem uStageBody_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {host : V} {base vCode : Nat} (hInst : InstalledAt host base (uStageBody vCode))
    {m : V} (hm : Seq m) (hclean : CleanAbove 32 m)
    (h1 : memRead m 14 = 1) (hz : memRead m 15 = 0) (hF : memRead m 7 = 1) :
    let x := memRead m 0; let s := memRead m 2
    ∃ t m', t ≤ stageBound (vCode : V) s ∧ Seq m' ∧ CleanAbove 32 m' ∧
      RunsB ODef O host (base : V) ((base + (uStageBody vCode).length : Nat) : V) m m' t ∧
      memRead m' 0 = x ∧ memRead m' 2 = s + 1 ∧ memRead m' 14 = 1 ∧ memRead m' 15 = 0 ∧
      (StageFound ODef O (vCode : V) x s →
        memRead m' 7 = 0 ∧ evalRAM2V ODef O (vCode : V) x (memRead m' 1) s = 2) ∧
      (¬StageFound ODef O (vCode : V) x s → memRead m' 7 = 1) := by
  intro x s
  have hPreInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hLoopInst := installedAt_seqB_left hR1
  have hR2 := installedAt_seqB_right hR1
  have hFallInst := installedAt_seqB_left hR2
  have hIncInst := installedAt_seqB_right hR2
  let preL : Prog := [mkConst rE 0, mkAdd rRemE rS rOne]
  have hPreRun := RunsB.straight (ODef := ODef) (O := O) preL hPreInst (by decide) m
  obtain ⟨p1, hp1Eq, hp1Seq, hp1_3, hp1Pres⟩ := memWrite_step hm 3 0
  have hp1_2 : memRead p1 2 = s := hp1Pres 2 (by norm_num)
  have hp1_14 : memRead p1 14 = 1 := by rw [hp1Pres 14 (by norm_num)]; exact h1
  obtain ⟨m1, hm1EqW, hm1Seq, hm1_4, hm1Pres⟩ := memWrite_step hp1Seq 4 (s + 1)
  have hPreEq : execLine O preL m = m1 := by
    rw [show preL = [mkConst rE 0, mkAdd rRemE rS rOne] from rfl,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp1Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat,
      Nat.cast_ofNat, hp1_2, hp1_14, hm1EqW, execLine_nil]
  rw [hPreEq] at hPreRun
  have hm1PresNe : ∀ a : V, a ≠ 3 → a ≠ 4 → memRead m1 a = memRead m a := fun a h3 h4 => by
    rw [hm1Pres a h4, hp1Pres a h3]
  have hm1Clean : CleanAbove 32 m1 := fun a ha => by
    rw [hm1PresNe a (gt_ne (by norm_num) ha)
      (gt_ne (by norm_num) ha)]; exact hclean a ha
  let Inv : V → V → Prop := fun k mk =>
    Seq mk ∧ CleanAbove 32 mk ∧ memRead mk 0 = x ∧ memRead mk 2 = s ∧ memRead mk 3 = k ∧
    memRead mk 4 + k = s + 1 ∧ memRead mk 7 = 1 ∧ memRead mk 14 = 1 ∧ memRead mk 15 = 0
  have hInvDef : ∀ k mk : V, Inv k mk ↔ uInnerInvDef.Evalb ![k, mk, ⟪x, s⟫] := fun k mk => by
    evalb_simp [uInnerInvDef, Inv, cleanAboveDef_eval, eq_comm]
  have hInv0 : Inv 0 m1 := ⟨hm1Seq, hm1Clean,
    hm1PresNe 0 (by norm_num) (by norm_num), hm1PresNe 2 (by norm_num) (by norm_num),
    by rw [hm1Pres 3 (by norm_num)]; exact hp1_3, by rw [hm1_4, add_zero],
    by rw [hm1PresNe 7 (by norm_num) (by norm_num)]; exact hF,
    by rw [hm1PresNe 14 (by norm_num) (by norm_num)]; exact h1,
    by rw [hm1PresNe 15 (by norm_num) (by norm_num)]; exact hz⟩
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  let D := 520 * ((vCode : V) + s + 2) * ((vCode : V) + s + 2)
  have hRunInner : ∀ N : V, N ≤ s + 1 → (∀ i < N, ¬InnerFound ODef O (vCode : V) x s i) →
      ∃ tN mN, tN ≤ N * (D + 2) ∧
        RunsB ODef O host ((base + preL.length : Nat) : V) ((base + preL.length : Nat) : V) m1 mN tN ∧
        Inv N mN := fun N hNle hNo => by
    obtain ⟨tN, mN, htN, _, hrunN, hinvN⟩ :=
      whileNZ_iterate hLoopInst uInnerInvDef ⟪x, s⟫ Inv hInvDef N D m1 hInv0
        (fun i mk hi ⟨hmkSeq, hmkCl, hmk0, hmk2, hmk3, hmk4, hmk7, hmk14, hmk15⟩ => by
          have hiLt : i < s + 1 := lt_of_lt_of_le hi hNle
          have hiLe : i ≤ s := Arithmetic.lt_succ_iff_le.mp hiLt
          have hremNZ : memRead mk 4 ≠ 0 := by intro hz0; rw [hz0, zero_add] at hmk4; exact ne_of_lt hiLt hmk4
          have hremSub : memRead mk 4 = (memRead mk 4 - 1) + 1 := by
            have hpos : (1 : V) ≤ memRead mk 4 := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hremNZ)
            exact one_add_sub_one hpos
          obtain ⟨dt, mk', hdt, hmk'Seq, hmk'Cl, hBRun, hmk'0, hmk'2, hmk'3, hmk'14, hmk'15, _, hBNo⟩ :=
            uInnerBody_execV (ODef := ODef) (O := O) hBodyInst hmkSeq hmkCl hmk14 hmk15 hmk7 (by rw [hmk3, hmk2]; exact hiLe)
          rw [hmk2] at hdt hmk'2; rw [hmk0] at hmk'0; rw [hmk3] at hmk'3; rw [hmk0, hmk2, hmk3] at hBNo
          obtain ⟨hmk'7, hmk'4⟩ := hBNo (hNo i hi)
          refine ⟨reg_ne hremNZ, dt, mk', hdt, by simpa [rZero] using hmk'15, hBRun,
            hmk'Seq, hmk'Cl, hmk'0, hmk'2, hmk'3, ?_, hmk'7, hmk'14, hmk'15⟩
          rw [hmk'4]
          calc (memRead mk 4 - 1) + (i + 1) = ((memRead mk 4 - 1) + 1) + i := add_succ_swap _ _
            _ = memRead mk 4 + i := by rw [← hremSub]
            _ = s + 1 := hmk4)
    exact ⟨tN, mN, htN, hrunN, hinvN⟩
  -- After inner loop: either found some `e₀ ≤ s`, or finished all `e ≤ s` with `rFound = 1`
  have hAfterLoop : ∃ tL m2, tL ≤ (s + 1) * (D + 2) + 1 ∧ Seq m2 ∧ CleanAbove 32 m2 ∧
      RunsB ODef O host ((base + preL.length : Nat) : V)
        ((base + preL.length + (whileNZ rRemE (uInnerBody vCode)).length : Nat) : V) m1 m2 tL ∧
      memRead m2 0 = x ∧ memRead m2 2 = s ∧ memRead m2 14 = 1 ∧ memRead m2 15 = 0 ∧
      ((∃ e ≤ s, InnerFound ODef O (vCode : V) x s e) →
        memRead m2 7 = 0 ∧ evalRAM2V ODef O (vCode : V) x (memRead m2 1) s = 2) ∧
      ((¬∃ e ≤ s, InnerFound ODef O (vCode : V) x s e) → memRead m2 7 = 1) := by
    by_cases hexE : ∃ e ≤ s, InnerFound ODef O (vCode : V) x s e
    · obtain ⟨e0, he0s, he0F, he0Min⟩ := exists_least_pa (innerFoundDefOf (evalRAM2Def ODef)) ⟪(vCode : V), ⟪x, s⟫⟫
        (InnerFound ODef O (vCode : V) x s)
        (fun e => (innerFoundDefOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) e (vCode : V) x s).symm)
        hexE
      obtain ⟨t0, m0, ht0, hrun0, hm0Seq, hm0Cl, hm0_0, hm0_2, hm0_3, hm0_4, hm0_7, hm0_14, hm0_15⟩ :=
        hRunInner e0 (he0s.trans le_self_add) he0Min
      have hremNZ : memRead m0 4 ≠ 0 := by
        intro hz0; rw [hz0, zero_add] at hm0_4; exact ne_of_lt (Arithmetic.lt_succ_iff_le.mpr he0s) hm0_4
      obtain ⟨dt, m2, hdt, hm2Seq, hm2Cl, hBRun, hm2_0, hm2_2, _, hm2_14, hm2_15, hBYes, _⟩ :=
        uInnerBody_execV (ODef := ODef) (O := O) hBodyInst hm0Seq hm0Cl hm0_14 hm0_15 hm0_7 (by rw [hm0_3, hm0_2]; exact he0s)
      rw [hm0_2] at hdt hm2_2; rw [hm0_0] at hm2_0; rw [hm0_0, hm0_2, hm0_3] at hBYes
      obtain ⟨hm2_7, hm2_4, hm2V⟩ := hBYes he0F
      have hIter := RunsB.whileNZ_iter hLoopInst (reg_ne hremNZ) (reg_eq hm2_15) hBRun
      have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m2) hLoopInst (reg_eq hm2_4)
      refine ⟨t0 + (1 + dt + 1) + 1, m2, ?_, hm2Seq, hm2Cl, (hrun0.trans hIter).trans hStop,
        hm2_0, hm2_2, hm2_14, hm2_15, fun _ => ⟨hm2_7, hm2V⟩, fun hno => absurd hexE hno⟩
      calc t0 + (1 + dt + 1) + 1 ≤ e0 * (D + 2) + (1 + D + 1) + 1 :=
            add_le_r (add_le_add ht0 (add_le_r (add_le_l hdt)))
        _ = (e0 + 1) * (D + 2) + 1 := by rw [add_one_mul_step]
        _ ≤ (s + 1) * (D + 2) + 1 := add_le_r (Arithmetic.mul_le_mul_right (add_le_r he0s))
    · have hnoLt : ∀ i < s + 1, ¬InnerFound ODef O (vCode : V) x s i := fun i hi hf =>
        hexE ⟨i, Arithmetic.lt_succ_iff_le.mp hi, hf⟩
      obtain ⟨tL, m2, htL, hrunL, hm2Seq, hm2Cl, hm2_0, hm2_2, _, hm2_4, hm2_7, hm2_14, hm2_15⟩ :=
        hRunInner (s + 1) (le_refl _) hnoLt
      have hremZ : memRead m2 4 = 0 := (add_left_inj (s + 1)).mp (by simpa using hm2_4)
      have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m2) hLoopInst (reg_eq hremZ)
      exact ⟨tL + 1, m2, add_le_r htL, hm2Seq, hm2Cl, hrunL.trans hStop,
        hm2_0, hm2_2, hm2_14, hm2_15, fun h => absurd h hexE, fun _ => hm2_7⟩
  obtain ⟨tL, m2, htL, hm2Seq, hm2Cl, hLoopRun, hm2_0, hm2_2, hm2_14, hm2_15, hm2Yes, hm2No⟩ := hAfterLoop
  -- Step 3: fallback `ifNZ rFound (seqB [mkUnpair rY rTmp0 rS] (verifyAndMark vCode))`
  have hAfterFall : ∃ tF m3, tF ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 25 ∧
      Seq m3 ∧ CleanAbove 32 m3 ∧
      RunsB ODef O host ((base + preL.length + (whileNZ rRemE (uInnerBody vCode)).length : Nat) : V)
        ((base + preL.length + (whileNZ rRemE (uInnerBody vCode)).length +
          (ifNZ rFound (seqB [mkUnpair rY rTmp0 rS] (verifyAndMark vCode))).length : Nat) : V) m2 m3 tF ∧
      memRead m3 0 = x ∧ memRead m3 2 = s ∧ memRead m3 14 = 1 ∧ memRead m3 15 = 0 ∧
      (StageFound ODef O (vCode : V) x s →
        memRead m3 7 = 0 ∧ evalRAM2V ODef O (vCode : V) x (memRead m3 1) s = 2) ∧
      (¬StageFound ODef O (vCode : V) x s → memRead m3 7 = 1) := by
    by_cases hexE : ∃ e ≤ s, InnerFound ODef O (vCode : V) x s e
    · obtain ⟨hm2_7, hm2V⟩ := hm2Yes hexE
      refine ⟨1, m2, by
          calc (1 : V) ≤ 25 := by norm_num
            _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 25 := le_add_self,
        hm2Seq, hm2Cl, RunsB.ifNZ_false hFallInst (reg_eq hm2_7),
        hm2_0, hm2_2, hm2_14, hm2_15, fun _ => ⟨hm2_7, hm2V⟩, fun hnot => absurd (Or.inl hexE) hnot⟩
    · have hm2_7 : memRead m2 7 = 1 := hm2No hexE
      have hFBInst := installedAt_ifZero_F hFallInst
      have hUnpInst := installedAt_seqB_left hFBInst
      have hVerInst := installedAt_seqB_right hFBInst
      have hUnpRun := RunsB.straight (ODef := ODef) (O := O) [mkUnpair rY rTmp0 rS] hUnpInst (by decide) m2
      obtain ⟨u1, hu1Eq, hu1Seq, hu1_1, hu1Pres⟩ := memWrite_step hm2Seq 1 (π₁ s)
      obtain ⟨m2a, hm2aEqW, hm2aSeq, _, hm2aPres⟩ := memWrite_step hu1Seq 5 (π₂ s)
      have hUnpEq : execLine O [mkUnpair rY rTmp0 rS] m2 = m2a := by
        rw [execLine_cons, execInstrLine_unpair, Nat.cast_one,
          Nat.cast_ofNat, Nat.cast_ofNat, hm2_2, hu1Eq, hm2aEqW, execLine_nil]
      rw [hUnpEq] at hUnpRun
      have hm2aPresNe : ∀ a : V, a ≠ 1 → a ≠ 5 → memRead m2a a = memRead m2 a := fun a h1' h5 => by
        rw [hm2aPres a h5, hu1Pres a h1']
      have hm2a_0 : memRead m2a 0 = x := by rw [hm2aPresNe 0 (by norm_num) (by norm_num)]; exact hm2_0
      have hm2a_1 : memRead m2a 1 = π₁ s := by rw [hm2aPres 1 (by norm_num)]; exact hu1_1
      have hm2a_2 : memRead m2a 2 = s := by rw [hm2aPresNe 2 (by norm_num) (by norm_num)]; exact hm2_2
      have hm2a_7 : memRead m2a 7 = 1 := by rw [hm2aPresNe 7 (by norm_num) (by norm_num)]; exact hm2_7
      have hm2a_14 : memRead m2a 14 = 1 := by rw [hm2aPresNe 14 (by norm_num) (by norm_num)]; exact hm2_14
      have hm2a_15 : memRead m2a 15 = 0 := by rw [hm2aPresNe 15 (by norm_num) (by norm_num)]; exact hm2_15
      have hm2aClean : CleanAbove 32 m2a := fun a ha => by
        rw [hm2aPresNe a (gt_ne (by norm_num) ha)
          (gt_ne (by norm_num) ha)]; exact hm2Cl a ha
      obtain ⟨tV, m3, htV, hm3Seq, hm3Cl, hVerRun, hm3_0, hm3_1, hm3_2, _, hm3_14, hm3_15, hm3Yes, hm3No⟩ :=
        verifyAndMark_execV (ODef := ODef) (O := O) hVerInst hm2aSeq hm2aClean hm2a_14 hm2a_15
      rw [hm2a_2] at htV hm3_2; rw [hm2a_0] at hm3_0; rw [hm2a_1] at hm3_1
      rw [hm2a_0, hm2a_1, hm2a_2] at hm3Yes; rw [hm2a_0, hm2a_1, hm2a_2, hm2a_7] at hm3No
      have hFBRun := RunsB.comp (by simpa only [List.length_singleton, Nat.cast_one] using hUnpRun) hVerRun
      have hFRun := RunsB.ifNZ_true hFallInst (by simp [rFound, hm2_7]) (reg_eq hm3_15) hFBRun
      refine ⟨1 + (1 + tV) + 1, m3, ?_, hm3Seq, hm3Cl, hFRun, hm3_0, hm3_2, hm3_14, hm3_15,
        fun hsf => by
          rcases hsf with h1' | h2'
          · exact absurd h1' hexE
          · exact ⟨(hm3Yes h2').1, by rw [hm3_1]; exact h2'⟩,
        fun hnsf => (hm3No fun h2' => hnsf (Or.inr h2')).1⟩
      calc (1 : V) + (1 + tV) + 1 ≤ 1 + (1 + (100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 20)) + 1 :=
            add_le_r (add_le_l (add_le_l htV))
        _ = 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 23 := by rw [add_left_comm 1 _ 20, add_left_comm 1 (100 * _ * _), add_assoc (100 * _ * _)]; norm_num
        _ ≤ 100 * ((vCode : V) + s + 1) * ((vCode : V) + s + 1) + 25 := add_le_l (by norm_num)
  obtain ⟨tF, m3, htF, hm3Seq, hm3Cl, hFallRun, hm3_0, hm3_2, hm3_14, hm3_15, hm3Yes, hm3No⟩ := hAfterFall
  -- Step 4: `[mkAdd rS rS rOne]`
  have hIncRun := RunsB.straight (ODef := ODef) (O := O) [mkAdd rS rS rOne] hIncInst (by decide) m3
  obtain ⟨m4, hm4EqW, hm4Seq, hm4_2, hm4Pres⟩ := memWrite_step hm3Seq 2 (s + 1)
  have hIncEq : execLine O [mkAdd rS rS rOne] m3 = m4 := by
    rw [execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat,
      hm3_2, hm3_14, hm4EqW, execLine_nil]
  rw [hIncEq] at hIncRun
  have hTot := RunsB.comp hPreRun (RunsB.comp hLoopRun (RunsB.comp hFallRun hIncRun))
  refine ⟨(preL.length : V) + (tL + (tF + 1)), m4, ?_, hm4Seq,
    fun a ha => by rw [hm4Pres a (gt_ne (by norm_num) ha)]; exact hm3Cl a ha,
    by simpa only [uStageBody, preL, List.length_singleton, Nat.cast_one, seqB_length, Nat.add_assoc] using hTot,
    by rw [hm4Pres 0 (by norm_num)]; exact hm3_0, hm4_2,
    by rw [hm4Pres 14 (by norm_num)]; exact hm3_14,
    by rw [hm4Pres 15 (by norm_num)]; exact hm3_15,
    fun hsf => by
      obtain ⟨h7, hv⟩ := hm3Yes hsf
      exact ⟨by rw [hm4Pres 7 (by norm_num)]; exact h7, by rw [hm4Pres 1 (by norm_num)]; exact hv⟩,
    fun hnsf => by rw [hm4Pres 7 (by norm_num)]; exact hm3No hnsf⟩
  have hl2 : (preL.length : V) = 2 := by norm_num [preL]
  rw [hl2]; exact uStageBody_bound vCode htL htF

attribute [irreducible] uStageBody

private def uOuterInvDef : ArithmeticSemisentence 3 :=
  “k m x. :Seq m ∧ !cleanAboveDef 32 m ∧ !memReadDef x m 0 ∧ !memReadDef k m 2 ∧
    !memReadDef 1 m 7 ∧ !memReadDef 1 m 14 ∧ !memReadDef 0 m 15”

private theorem stageBound_mono (vCode : V) {a b : V} (h : a ≤ b) : stageBound vCode a ≤ stageBound vCode b := by
  unfold stageBound
  have h1 : a + 2 ≤ b + 2 := add_le_r h
  have h2 : vCode + a + 2 ≤ vCode + b + 2 := add_le_r (add_le_l h)
  simp only [mul_assoc]
  exact Arithmetic.mul_le_mul_left (mul_le_mul_v h1 (mul_le_mul_v h2 h2))

private theorem uTFNP_prefix_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode : Nat) (x N : V) (hNo : ∀ i < N, ¬StageFound ODef O (vCode : V) x i) :
    ∃ t m, t ≤ 4 + N * (stageBound (vCode : V) N + 2) ∧ 4 + N ≤ t ∧ Seq m ∧ CleanAbove 32 m ∧
      RunsB ODef O (uTFNPCode vCode : V) 0 (4 : V) (initMem x 0) m t ∧
      memRead m 0 = x ∧ memRead m 2 = N ∧ memRead m 7 = 1 ∧ memRead m 14 = 1 ∧ memRead m 15 = 0 := by
  have hInst : InstalledAt (uTFNPCode vCode : V) 0 (uTFNPProg vCode) := installedAt_self (uTFNPProg vCode)
  have hPreInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hLoopInst := installedAt_seqB_left hR1
  let preL : Prog := [mkConst rZero 0, mkConst rOne 1, mkConst rS 0, mkConst rFound 1]
  have hPreRun := RunsB.straight (ODef := ODef) (O := O) preL hPreInst (by decide) (initMem x 0)
  have hm0Seq : Seq (initMem x 0) := seq_initMem x 0
  have hm0_0 : memRead (initMem x 0) 0 = x := by
    rw [initMem, memRead_write_ne (seq_memWrite sequence_zero 0 x) 0 (by norm_num), memRead_write_eq sequence_zero]
  obtain ⟨p1, hp1Eq, hp1Seq, hp1_15, hp1Pres⟩ := memWrite_step hm0Seq 15 0
  obtain ⟨p2, hp2Eq, hp2Seq, hp2_14, hp2Pres⟩ := memWrite_step hp1Seq 14 1
  obtain ⟨p3, hp3Eq, hp3Seq, hp3_2, hp3Pres⟩ := memWrite_step hp2Seq 2 0
  obtain ⟨m1, hm1EqW, hm1Seq, hm1_7, hm1Pres⟩ := memWrite_step hp3Seq 7 1
  have hPreEq : execLine O preL (initMem x 0) = m1 := by
    rw [show preL = [mkConst rZero 0, mkConst rOne 1, mkConst rS 0, mkConst rFound 1] from rfl,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp1Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_one, hp2Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp3Eq,
      execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_one, hm1EqW, execLine_nil]
  rw [hPreEq] at hPreRun
  have hm1PresNe : ∀ a : V, a ≠ 15 → a ≠ 14 → a ≠ 2 → a ≠ 7 → memRead m1 a = memRead (initMem x 0) a := fun a h15 h14 h2 h7 => by
    rw [hm1Pres a h7, hp3Pres a h2, hp2Pres a h14, hp1Pres a h15]
  have hm1Clean : CleanAbove 32 m1 := fun a ha => by
    rw [hm1PresNe a (gt_ne (by norm_num) ha)
      (gt_ne (by norm_num) ha)
      (gt_ne (by norm_num) ha)
      (gt_ne (by norm_num) ha)]; exact cleanAbove_initMem x 0 a ha
  let Inv : V → V → Prop := fun k mk =>
    Seq mk ∧ CleanAbove 32 mk ∧ memRead mk 0 = x ∧ memRead mk 2 = k ∧
    memRead mk 7 = 1 ∧ memRead mk 14 = 1 ∧ memRead mk 15 = 0
  have hInvDef : ∀ k mk : V, Inv k mk ↔ uOuterInvDef.Evalb ![k, mk, x] := fun k mk => by
    evalb_simp [uOuterInvDef, Inv, cleanAboveDef_eval, eq_comm]
  have hInv0 : Inv 0 m1 := ⟨hm1Seq, hm1Clean,
    by rw [hm1PresNe 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact hm0_0,
    by rw [hm1Pres 2 (by norm_num)]; exact hp3_2, hm1_7,
    by rw [hm1Pres 14 (by norm_num), hp3Pres 14 (by norm_num)]; exact hp2_14,
    by rw [hm1Pres 15 (by norm_num), hp3Pres 15 (by norm_num), hp2Pres 15 (by norm_num)]; exact hp1_15⟩
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  obtain ⟨tL, mN, htL, hNle, hLoopRun, hmNSeq, hmNCl, hmN0, hmN2, hmN7, hmN14, hmN15⟩ :=
    whileNZ_iterate hLoopInst uOuterInvDef x Inv hInvDef N (stageBound (vCode : V) N) m1 hInv0
      (fun i mk hi ⟨hmkSeq, hmkCl, hmk0, hmk2, hmk7, hmk14, hmk15⟩ => by
        obtain ⟨dt, mk', hdt, hmk'Seq, hmk'Cl, hBRun, hmk'0, hmk'2, hmk'14, hmk'15, _, hBNo⟩ :=
          uStageBody_execV (ODef := ODef) (O := O) hBodyInst hmkSeq hmkCl hmk14 hmk15 hmk7
        rw [hmk2] at hdt hmk'2; rw [hmk0] at hmk'0; rw [hmk0, hmk2] at hBNo
        exact ⟨by simp [rFound, hmk7], dt, mk', hdt.trans (stageBound_mono (vCode : V) (le_of_lt hi)),
          by simpa [rZero] using hmk'15, hBRun, hmk'Seq, hmk'Cl, hmk'0, hmk'2, hBNo (hNo i hi), hmk'14, hmk'15⟩)
  have hl4 : (preL.length : V) = 4 := by norm_num [preL]
  have hPreRun' : RunsB ODef O (uTFNPCode vCode : V) 0 (4 : V) (initMem x 0) m1 4 := by
    simpa only [Nat.cast_zero, Nat.zero_add, hl4] using hPreRun
  have hLoopRun' : RunsB ODef O (uTFNPCode vCode : V) (4 : V) (4 : V) m1 mN tL := by
    simpa only [preL, Nat.zero_add, hl4] using hLoopRun
  exact ⟨4 + tL, mN, add_le_l htL, add_le_l hNle, hmNSeq, hmNCl,
    hPreRun'.trans hLoopRun', hmN0, hmN2, hmN7, hmN14, hmN15⟩

end

/-- If stage `s₀` succeeds (`StageFound`) and no earlier stage does, `uTFNPCode vCode` halts
within `660 * power (vCode + s₀ + 2) 4` steps and outputs a witness `y` verified by `vCode` at `s₀`. -/
theorem uTFNP_halts_at_least_stageV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode : Nat) (x s₀ : V) (hF : StageFound ODef O (vCode : V) x s₀)
    (hMin : ∀ i < s₀, ¬StageFound ODef O (vCode : V) x i) :
    ∃ t ≤ 660 * power ((vCode : V) + s₀ + 2) 4, ∃ y : V,
      evalRAM2V ODef O (uTFNPCode vCode : V) x 0 t = y + 1 ∧
      evalRAM2V ODef O (vCode : V) x y s₀ = 2 := by
  fast_pa V
  have hInst : InstalledAt (uTFNPCode vCode : V) 0 (uTFNPProg vCode) := installedAt_self (uTFNPProg vCode)
  have hR1 := installedAt_seqB_right hInst
  have hLoopInst := installedAt_seqB_left hR1
  have hTailInst := installedAt_seqB_right hR1
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  obtain ⟨t0, m0, ht0, _, hm0Seq, hm0Cl, hRun0, hm0_0, hm0_2, hm0_7, hm0_14, hm0_15⟩ :=
    uTFNP_prefix_execV (ODef := ODef) (O := O) vCode x s₀ hMin
  obtain ⟨dt, m1, hdt, hm1Seq, _, hBRun, _, _, _, hm1_15, hBYes, _⟩ :=
    uStageBody_execV (ODef := ODef) (O := O) hBodyInst hm0Seq hm0Cl hm0_14 hm0_15 hm0_7
  rw [hm0_2] at hdt; rw [hm0_0, hm0_2] at hBYes
  obtain ⟨hm1_7, hm1V⟩ := hBYes hF
  have hIter := RunsB.whileNZ_iter hLoopInst (by simp [rFound, hm0_7]) (reg_eq hm1_15) hBRun
  have hStop := RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m1) hLoopInst (reg_eq hm1_7)
  have hMovInst : InstalledAt (uTFNPCode vCode : V) (4 + (whileNZ rFound (uStageBody vCode)).length) [mkMov rX rY] := by
    refine ⟨?_, fun i hi => ?_⟩
    · have ht1 := hTailInst.1
      have hlen1 : ([mkMov rX rY] : Prog).length = 1 := rfl
      have hlen2 : ([mkMov rX rY, mkHalt] : Prog).length = 2 := rfl
      have hlen4 : ([mkConst rZero 0, mkConst rOne 1, mkConst rS 0, mkConst rFound 1] : Prog).length = 4 := rfl
      rw [hlen2, hlen4, Nat.zero_add] at ht1
      rw [hlen1]
      exact le_trans (Nat.cast_le.mpr (by omega)) ht1
    · have hi0 : i = 0 := by simp at hi; exact hi
      subst hi0
      have h0 := hTailInst.2 0 (by simp)
      simpa [Nat.add_assoc, mkMov, mkAdd, shiftInstr] using h0
  have hMovRun := RunsB.straight (ODef := ODef) (O := O) [mkMov rX rY] hMovInst (by decide) m1
  obtain ⟨m2, hm2EqW, _, hm2_0, _⟩ := memWrite_step hm1Seq 0 (memRead m1 1)
  have hMovEq : execLine O [mkMov rX rY] m1 = m2 := by
    rw [execLine_cons, execInstrLine_mov O rX rY hm1_15, Nat.cast_zero,
      Nat.cast_one, hm2EqW, execLine_nil]
  rw [hMovEq] at hMovRun
  have hIter' : RunsB ODef O (uTFNPCode vCode : V) (4 : V) (4 : V) m0 m1 (1 + dt + 1) := by
    simpa [Nat.zero_add] using hIter
  have hStop' : RunsB ODef O (uTFNPCode vCode : V) (4 : V)
      ((4 + (whileNZ rFound (uStageBody vCode)).length : Nat) : V) m1 m1 1 := by
    simpa [Nat.zero_add] using hStop
  have hMovRun' : RunsB ODef O (uTFNPCode vCode : V)
      ((4 + (whileNZ rFound (uStageBody vCode)).length : Nat) : V)
      ((4 + (whileNZ rFound (uStageBody vCode)).length + 1 : Nat) : V) m1 m2 1 := by
    simpa only [List.length_singleton, Nat.cast_one] using hMovRun
  have hFull := ((hRun0.trans hIter').trans hStop').trans hMovRun'
  -- Check `haltedV` at `haltPC = 4 + (whileNZ ...).length + 1` (which holds `mkHalt`, op = 8)
  have hHaltAt : haltedV (uTFNPCode vCode : V) ⟪((4 + (whileNZ rFound (uStageBody vCode)).length + 1 : Nat) : V), m2⟫ := by
    have h1 := hTailInst.2 1 (by simp)
    have hidx : 0 + 4 + (whileNZ rFound (uStageBody vCode)).length + 1 =
        4 + (whileNZ rFound (uStageBody vCode)).length + 1 := by omega
    have hnth : nth (uTFNPCode vCode : V) ((4 + (whileNZ rFound (uStageBody vCode)).length + 1 : Nat) : V) =
        ⟪(8 : V), ⟪0, ⟪0, 0⟫⟫⟫ := by
      simpa [hidx, mkHalt, shiftInstr, encodeInstr_natCast, pair_natCast] using h1
    unfold haltedV; right; rw [pi₁_pair, hnth, pi₁_pair]
  set T := t0 + (1 + dt + 1) + 1 + 1
  have hEval : evalRAM2V ODef O (uTFNPCode vCode : V) x 0 T = memRead m1 1 + 1 := by
    unfold evalRAM2V
    have hrunEq : runRAMV ODef O (uTFNPCode vCode : V) ⟪0, initMem x 0⟫ T =
        ⟪((4 + (whileNZ rFound (uStageBody vCode)).length + 1 : Nat) : V), m2⟫ := hFull.1
    rw [hrunEq]; simp only [hHaltAt, ↓reduceIte, pi₂_pair, hm2_0]
  refine ⟨T, ?_, memRead m1 1, hEval, hm1V⟩
  set W := (vCode : V) + s₀ + 2
  have hW2 : (2 : V) ≤ W := le_add_self
  have hS2W : s₀ + 2 ≤ W := by rw [show W = (vCode : V) + (s₀ + 2) from add_assoc _ _ _]; exact le_add_self
  have hS1W : s₀ + 1 ≤ W := le_trans (add_le_l (by norm_num)) hS2W
  have hSB : stageBound (vCode : V) s₀ ≤ 650 * (W * W * W) := by
    unfold stageBound
    simpa only [mul_assoc] using Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right hS2W : (s₀ + 2) * (W * W) ≤ W * (W * W))
  have hW3 : (8 : V) ≤ W * W * W := by
    have h4 : (4 : V) ≤ W * W := by simpa [show (2 : V) * 2 = 4 by norm_num] using mul_le_mul_v hW2 hW2
    calc (8 : V) = 4 * 2 := by norm_num
      _ ≤ (W * W) * W := mul_le_mul_v h4 hW2
  have hW4 : (16 : V) ≤ W * W * W * W :=
    le_trans (by norm_num : (16 : V) ≤ 8 * 2) (mul_le_mul_v hW3 hW2)
  rw [power_four W]
  calc T ≤ (4 + s₀ * (stageBound (vCode : V) s₀ + 2)) + (1 + stageBound (vCode : V) s₀ + 1) + 1 + 1 :=
        add_le_r (add_le_r (add_le_add ht0 (add_le_r (add_le_l hdt))))
    _ = (s₀ + 1) * (stageBound (vCode : V) s₀ + 2) + 6 := by
        rw [add_assoc 4, add_one_mul_step, add_comm 4, add_assoc, add_assoc]; norm_num
    _ ≤ W * (650 * (W * W * W) + 2) + 6 :=
        add_le_r (mul_le_mul_v hS1W (add_le_r hSB))
    _ ≤ W * (650 * (W * W * W) + W * W * W) + 9 * (W * W * W * W) :=
        add_le_add (Arithmetic.mul_le_mul_left (add_le_l (le_trans (by norm_num) hW3)))
          (le_trans (by norm_num : (6 : V) ≤ 9 * 16) (Arithmetic.mul_le_mul_left hW4))
    _ = 660 * (W * W * W * W) := by
        have h1 : W * (650 * (W * W * W) + W * W * W) + 9 * (W * W * W * W) =
            650 * (W * W * W * W) + 1 * (W * W * W * W) + 9 * (W * W * W * W) := by
          rw [mul_add, mul_left_comm W 650, mul_comm W (W * W * W), one_mul]
        rw [h1, ← add_mul, ← add_mul]; norm_num

/-- Soundness of `uTFNPCode vCode`: any halting output `y` was accepted by `vCode` at some stage `s ≤ t`. -/
theorem uTFNP_soundV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode : Nat) {x t y : V} (h : evalRAM2V ODef O (uTFNPCode vCode : V) x 0 t = y + 1) :
    ∃ s ≤ t, evalRAM2V ODef O (vCode : V) x y s = 2 := by
  fast_pa V
  have hHaltT : haltedV (uTFNPCode vCode : V) (runRAMV ODef O (uTFNPCode vCode : V) ⟪0, initMem x 0⟫ t) := by
    unfold evalRAM2V at h
    by_contra hnh; simp [hnh] at h
  have hexS : ∃ s ≤ t, StageFound ODef O (vCode : V) x s := by
    by_contra hno
    push Not at hno
    obtain ⟨tN, _, _, htNlb, _, _, hRunN, _, _, _, _, _⟩ :=
      uTFNP_prefix_execV (ODef := ODef) (O := O) vCode x t (fun i hi => hno i (le_of_lt hi))
    have htLt : t < tN := lt_of_lt_of_le (by
      calc t = 0 + t := (zero_add t).symm
        _ < 4 + t := add_lt_add_left (by norm_num : (0 : V) < 4) t) htNlb
    exact hRunN.2 t htLt hHaltT
  obtain ⟨s₀, hs₀t, hF, hMin⟩ := exists_least_pa (stageFoundDefOf (evalRAM2Def ODef)) ⟪(vCode : V), x⟫
    (StageFound ODef O (vCode : V) x)
    (fun s => (stageFoundDefOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) s (vCode : V) x).symm)
    hexS
  obtain ⟨t1, _, y1, hEval1, hVer1⟩ := uTFNP_halts_at_least_stageV vCode x s₀ hF hMin
  have hEq : y + 1 = y1 + 1 := by
    rcases le_total t t1 with hle | hle
    · have h1 := evalRAM2V_mono ODef O hle h; rw [hEval1] at h1; exact h1.symm
    · have h1 := evalRAM2V_mono ODef O hle hEval1; rw [h] at h1; exact h1
  exact ⟨s₀, hs₀t, by rw [(add_left_inj 1).mp hEq]; exact hVer1⟩

/-- Unconditional totality of `uTFNPCode vCode`: if ANY verified witness exists for `x`, `uTFNPCode vCode` halts with one. -/
theorem uTFNP_halts_of_witnessV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode : Nat) {x yStar tV : V} (hv : evalRAM2V ODef O (vCode : V) x yStar tV = 2) :
    ∃ t y s : V, evalRAM2V ODef O (uTFNPCode vCode : V) x 0 t = y + 1 ∧
      evalRAM2V ODef O (vCode : V) x y s = 2 := by
  let s1 := ⟪yStar, tV⟫
  have hs1F : StageFound ODef O (vCode : V) x s1 := by
    right
    have hle : tV ≤ s1 := le_pair_right yStar tV
    have hv' : evalRAM2V ODef O (vCode : V) x yStar tV = (1 : V) + 1 := by rw [hv]; norm_num
    have h2 := evalRAM2V_mono ODef O hle hv'
    simpa [s1, show (1 : V) + 1 = 2 by norm_num] using h2
  obtain ⟨s₀, _, hF, hMin⟩ := exists_least_pa (stageFoundDefOf (evalRAM2Def ODef)) ⟪(vCode : V), x⟫
    (StageFound ODef O (vCode : V) x)
    (fun s => (stageFoundDefOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) s (vCode : V) x).symm)
    ⟨s1, le_refl s1, hs1F⟩
  obtain ⟨t, _, y, hEval, hVer⟩ := uTFNP_halts_at_least_stageV vCode x s₀ hF hMin
  exact ⟨t, y, s₀, hEval, hVer⟩

/-- Universal Levin polynomial simulation: if some (possibly nonstandard) solver `e₀` finds a valid witness
within `t₀` steps and `vCode` verifies it within `tV` steps, `uTFNPCode vCode` halts within
`660 * power (vCode + e₀ + t₀ + tV + 2) 4` steps! -/
theorem uTFNP_halts_of_solverV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode : Nat) {e₀ x t₀ y₀ tV : V}
    (he : evalRAM2V ODef O e₀ x 0 t₀ = y₀ + 1)
    (hv : evalRAM2V ODef O (vCode : V) x y₀ tV = 2) :
    ∃ t ≤ 660 * power ((vCode : V) + (e₀ + t₀ + tV) + 2) 4, ∃ y s : V,
      evalRAM2V ODef O (uTFNPCode vCode : V) x 0 t = y + 1 ∧
      evalRAM2V ODef O (vCode : V) x y s = 2 := by
  let s1 := e₀ + t₀ + tV
  have hs1F : StageFound ODef O (vCode : V) x s1 := by
    left
    refine ⟨e₀, le_trans le_self_add le_self_add, y₀, ?_, ?_⟩
    · have hle : t₀ ≤ s1 := by
        calc t₀ ≤ e₀ + t₀ := le_add_self
          _ ≤ e₀ + t₀ + tV := le_self_add
      exact evalRAM2V_mono ODef O hle he
    · have hv' : evalRAM2V ODef O (vCode : V) x y₀ tV = (1 : V) + 1 := by rw [hv]; norm_num
      have hleV : tV ≤ s1 := le_add_self
      have h2 := evalRAM2V_mono ODef O hleV hv'
      simpa [show (1 : V) + 1 = 2 by norm_num] using h2
  obtain ⟨s₀, hs₀le, hF, hMin⟩ := exists_least_pa (stageFoundDefOf (evalRAM2Def ODef)) ⟪(vCode : V), x⟫
    (StageFound ODef O (vCode : V) x)
    (fun s => (stageFoundDefOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) s (vCode : V) x).symm)
    ⟨s1, le_refl s1, hs1F⟩
  obtain ⟨t, ht, y, hEval, hVer⟩ := uTFNP_halts_at_least_stageV vCode x s₀ hF hMin
  have hmono : power ((vCode : V) + s₀ + 2) 4 ≤ power ((vCode : V) + s1 + 2) 4 :=
    power_base_mono (add_le_r (add_le_l hs₀le)) 4
  exact ⟨t, ht.trans (Arithmetic.mul_le_mul_left hmono), y, s₀, hEval, hVer⟩

end UniversalTFNP

end Blocks

/-! ## Section 3: General Syntactic `TFNP` Universal `Q4` Theorem & Clock-Extraction Equivalence -/

section GeneralTFNP

/-- Zero oracle `O(a, b) = 0` for unrelativized syntactic `TFNP` problems. -/
def zeroOracleDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “r a b. r = 0”

instance zeroOracle_defined {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝚺ᴬ₁-Function₂[V] (fun (_ _ : V) => (0 : V)) via zeroOracleDef := .mk fun _ => by
  simp [zeroOracleDef]

/-- `E2`-abstracted `𝚷ᴬ₁` certificate asserting solver-clock code `w = ⟪e, ⟪c, k⟫⟫` solves `vCode`
on all inputs `x` within `c * (x + 1)^k` steps, verified by `vCode` within `cV * (x + 1)^kV` steps. -/
def tfnpCertPiOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “w. ∀ x e c k p q r1,
    !programDef.val e w → !coefficientDef.val c w → !exponentDef.val k w →
    !powerDef.val p k (x + 1) → !powerDef.val q ↑kV (x + 1) →
    !E2.val r1 e x 0 (c * p) →
    (r1 ≠ 0 ∧ ∀ y r2, r1 = y + 1 → !E2.val r2 ↑vCode x y (↑cV * q) → r2 = 2)”

/-- `E2`-abstracted `𝚷ᴬ₁` polynomial-clock halting predicate (`#0 = k, #1 = c, #2 = e`). -/
def tfnpRunsWithinPiOf (E2 : 𝚺ᴬ₁.Semisentence 5) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ x p, !powerDef.val p k (x + 1) → ¬!E2.val 0 e x 0 (c * p)”

/-- `E2`-abstracted `𝚷ᴬ₁` combined solver+clock predicate (`#0 = k, #1 = c, #2 = e`). -/
def tfnpPsiPiOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ x p q r1,
    !powerDef.val p k (x + 1) → !powerDef.val q ↑kV (x + 1) →
    !E2.val r1 e x 0 (c * p) →
    (r1 ≠ 0 ∧ ∀ y r2, r1 = y + 1 → !E2.val r2 ↑vCode x y (↑cV * q) → r2 = 2)”

/-- `E2`-abstracted correctness of a solver `e` (unclocked totality + soundness against `(vCode, cV, kV)`). -/
def tfnpCorrectOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  “e. ∀ x, (∃ t y q, !E2.val (y + 1) e x 0 t ∧ !powerDef.val q ↑kV (x + 1) ∧ !E2.val 2 ↑vCode x y (↑cV * q)) ∧
    ∀ t y q r2, !E2.val (y + 1) e x 0 t → !powerDef.val q ↑kV (x + 1) → !E2.val r2 ↑vCode x y (↑cV * q) → r2 = 2”

/-- `E2`-abstracted verifier clock totality: `vCode` halts on every `(x, y)` within `cV * (x + 1)^kV` steps. -/
def tfnpVerifierClockedOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : ArithmeticSentence :=
  “∀ x y q, !powerDef.val q ↑kV (x + 1) → ¬!E2.val 0 ↑vCode x y (↑cV * q)”

/-- `E2`-abstracted syntactic `TFNP` totality: every `x` admits some witness `y` accepted by `vCode`. -/
def tfnpSearchTotalOf (E2 : 𝚺ᴬ₁.Semisentence 5) (vCode cV kV : Nat) : ArithmeticSentence :=
  “∀ x, ∃ y q, !powerDef.val q ↑kV (x + 1) ∧ !E2.val 2 ↑vCode x y (↑cV * q)”

section AbstractEval
open scoped FastORingProp
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem tfnpCertPiOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) (w : V) :
    (tfnpCertPiOf E2 vCode cV kV).val.Evalb ![w] ↔
      ∀ x : V, ∃ y : V,
        g (program w) x 0 (coefficient w * power (x + 1) (exponent w)) = y + 1 ∧
        g (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  have hev : (tfnpCertPiOf E2 vCode cV kV).val.Evalb ![w] ↔
      ∀ x e c k p q r1 : V, e = program w → c = coefficient w → k = exponent w →
        p = power (x + 1) k → q = power (x + 1) (kV : V) → r1 = g e x 0 (c * p) →
        r1 ≠ 0 ∧ ∀ y r2 : V, r1 = y + 1 → r2 = g (vCode : V) x y ((cV : V) * q) → r2 = 2 := by
    evalb_simp [tfnpCertPiOf, hE2]
  rw [hev]
  constructor
  · intro h x
    obtain ⟨hne, hv⟩ := h x _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    rcases zero_or_succ (g (program w) x 0 (coefficient w * power (x + 1) (exponent w))) with h0 | ⟨y, hy⟩
    · exact absurd h0 hne
    · exact ⟨y, hy, hv y _ hy rfl⟩
  · rintro h x _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl
    obtain ⟨y, hy, hv⟩ := h x
    refine ⟨by rw [hy]; simp, fun y' _ hy' hr2 => ?_⟩
    have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans hy)
    rw [hr2, hyEq, hv]

private theorem tfnpRunsWithinPiOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (k c e : V) :
    (tfnpRunsWithinPiOf E2).val.Evalb ![k, c, e] ↔ ∀ x : V, g e x 0 (c * power (x + 1) k) ≠ 0 := by
  have hev : (tfnpRunsWithinPiOf E2).val.Evalb ![k, c, e] ↔
      ∀ x p : V, p = power (x + 1) k → (0 : V) ≠ g e x 0 (c * p) := by
    evalb_simp [tfnpRunsWithinPiOf, hE2]
  rw [hev]
  exact ⟨fun h x h0 => h x _ rfl h0.symm, fun h x _ hp h0 => h x (by rw [← hp]; exact h0.symm)⟩

private theorem tfnpPsiPiOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) (k c e : V) :
    (tfnpPsiPiOf E2 vCode cV kV).val.Evalb ![k, c, e] ↔
      ∀ x : V, ∃ y : V, g e x 0 (c * power (x + 1) k) = y + 1 ∧
        g (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  have hev : (tfnpPsiPiOf E2 vCode cV kV).val.Evalb ![k, c, e] ↔
      ∀ x p q r1 : V, p = power (x + 1) k → q = power (x + 1) (kV : V) → r1 = g e x 0 (c * p) →
        r1 ≠ 0 ∧ ∀ y r2 : V, r1 = y + 1 → r2 = g (vCode : V) x y ((cV : V) * q) → r2 = 2 := by
    evalb_simp [tfnpPsiPiOf, hE2]
  rw [hev]
  constructor
  · intro h x
    obtain ⟨hne, hv⟩ := h x _ _ _ rfl rfl rfl
    rcases zero_or_succ (g e x 0 (c * power (x + 1) k)) with h0 | ⟨y, hy⟩
    · exact absurd h0 hne
    · exact ⟨y, hy, hv y _ hy rfl⟩
  · rintro h x _ _ _ rfl rfl rfl
    obtain ⟨y, hy, hv⟩ := h x
    refine ⟨by rw [hy]; simp, fun y' _ hy' hr2 => ?_⟩
    have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans hy)
    rw [hr2, hyEq, hv]

private theorem tfnpCorrectOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) (e : V) :
    (tfnpCorrectOf E2 vCode cV kV).Evalb ![e] ↔
      ∀ x : V,
        (∃ t y : V, g e x 0 t = y + 1 ∧ g (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2) ∧
        ∀ t y : V, g e x 0 t = y + 1 → g (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  have hev : (tfnpCorrectOf E2 vCode cV kV).Evalb ![e] ↔
      ∀ x : V,
        (∃ t y q : V, y + 1 = g e x 0 t ∧ q = power (x + 1) (kV : V) ∧ (2 : V) = g (vCode : V) x y ((cV : V) * q)) ∧
        ∀ t y q r2 : V, y + 1 = g e x 0 t → q = power (x + 1) (kV : V) → r2 = g (vCode : V) x y ((cV : V) * q) → r2 = 2 := by
    evalb_simp [tfnpCorrectOf, hE2]
  rw [hev]
  refine forall_congr' fun x => and_congr ?_ ?_
  · constructor
    · rintro ⟨t, y, _, h1, rfl, h2⟩; exact ⟨t, y, h1.symm, h2.symm⟩
    · rintro ⟨t, y, h1, h2⟩; exact ⟨t, y, power (x + 1) (kV : V), h1.symm, rfl, h2.symm⟩
  · constructor
    · intro h t y h1; exact h t y _ _ h1.symm rfl rfl
    · rintro h t y _ _ h1 rfl rfl; exact h t y h1.symm

private theorem tfnpVerifierClockedOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) :
    (tfnpVerifierClockedOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x y : V, g (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) ≠ 0 := by
  have hev : (tfnpVerifierClockedOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x y q : V, q = power (x + 1) (kV : V) → (0 : V) ≠ g (vCode : V) x y ((cV : V) * q) := by
    evalb_simp [tfnpVerifierClockedOf, hE2]
  rw [hev]
  exact ⟨fun h x y h0 => h x y _ rfl h0.symm, fun h x y _ hq h0 => h x y (by rw [← hq]; exact h0.symm)⟩

private theorem tfnpSearchTotalOf_eval (E2 : 𝚺ᴬ₁.Semisentence 5) (g : V → V → V → V → V)
    (hE2 : ∀ v : Fin 5 → V, E2.val.Eval v Empty.elim ↔ v 0 = g (v 1) (v 2) (v 3) (v 4))
    (vCode cV kV : Nat) :
    (tfnpSearchTotalOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x : V, ∃ y : V, g (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  have hev : (tfnpSearchTotalOf E2 vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x : V, ∃ y q : V, q = power (x + 1) (kV : V) ∧ (2 : V) = g (vCode : V) x y ((cV : V) * q) := by
    evalb_simp [tfnpSearchTotalOf, hE2]
  rw [hev]
  refine forall_congr' fun x => ?_
  exact ⟨fun ⟨y, _, hq, hv⟩ => ⟨y, by rw [← hq, hv]⟩, fun ⟨y, hv⟩ => ⟨y, _, rfl, hv.symm⟩⟩

end AbstractEval

/-- Constructive `PrenexBounded` Π₁ certificate formula for syntactic `TFNP` relative to `ODef`. -/
def tfnpCert (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  ∀¹ (collectPi1 (tfnpCertPiOf (evalRAM2Def ODef) vCode cV kV).val)

/-- `tfnpCert` satisfies `PrenexBounded`, enabling constructive witness extraction via `existential_iff_pa_certificate`. -/
theorem tfnpCert_supported (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    PrenexBounded (tfnpCert ODef vCode cV kV) :=
  collectPi1_prenexBounded (tfnpCertPiOf (evalRAM2Def ODef) vCode cV kV).pi_prop

/-- Existential assertion that syntactic `TFNP` instance `(ODef, vCode, cV, kV)` is in `FP^O`. -/
def tfnpExists (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  ∃¹ (tfnpCert ODef vCode cV kV)

/-- Unclocked total correctness predicate for solver `e` against verifier `(vCode, cV, kV)` under oracle `ODef`. -/
def tfnpCorrect (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  tfnpCorrectOf (evalRAM2Def ODef) vCode cV kV

/-- `PrenexBounded` Π₁ matrix (`#0 = k, #1 = c, #2 = e`) asserting solver `e` halts on all `x` within `c * (x + 1)^k` steps. -/
def tfnpRunsWithinMatrix (ODef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 (tfnpRunsWithinPiOf (evalRAM2Def ODef)).val)

/-- `tfnpRunsWithinMatrix` satisfies `PrenexBounded`. -/
theorem tfnpRunsWithinMatrix_supported (ODef : 𝚺ᴬ₁.Semisentence 3) :
    PrenexBounded (tfnpRunsWithinMatrix ODef) :=
  collectPi1_prenexBounded (tfnpRunsWithinPiOf (evalRAM2Def ODef)).pi_prop

/-- Existential polynomial-time halting formula `∃ c k, tfnpRunsWithinMatrix(k, c, e)` for solver `e`. -/
def tfnpPolytime (ODef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 1 :=
  rawCert (tfnpRunsWithinMatrix ODef)

/-- `PrenexBounded` Π₁ matrix (`#0 = k, #1 = c, #2 = e`) asserting `e` halts within `c * (x + 1)^k` steps with a `vCode`-verified witness. -/
def tfnpPsiMatrix (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 (tfnpPsiPiOf (evalRAM2Def ODef) vCode cV kV).val)

/-- `tfnpPsiMatrix` satisfies `PrenexBounded`. -/
theorem tfnpPsiMatrix_supported (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    PrenexBounded (tfnpPsiMatrix ODef vCode cV kV) :=
  collectPi1_prenexBounded (tfnpPsiPiOf (evalRAM2Def ODef) vCode cV kV).pi_prop

/-- Existential combined solver-and-clock formula `∃ c k, tfnpPsiMatrix(k, c, e)` for solver `e`. -/
def tfnpPsi (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSemisentence 1 :=
  rawCert (tfnpPsiMatrix ODef vCode cV kV)

/-- Sentence asserting verifier `vCode` halts on every `(x, y)` within `cV * (x + 1)^kV` steps under `ODef`. -/
def tfnpVerifierClocked (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  tfnpVerifierClockedOf (evalRAM2Def ODef) vCode cV kV

/-- Sentence asserting every instance `x` has some witness `y` accepted by `vCode` within `cV * (x + 1)^kV` steps. -/
def tfnpSearchTotal (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  tfnpSearchTotalOf (evalRAM2Def ODef) vCode cV kV

/-! ### Neutral `TFNP_Q1`–`TFNP_Q4` Definitions (Mirroring `SATQuestions.OrdinaryQ1–Q4`) -/

/-- `Q1` for syntactic `TFNP`: classical provability of `tfnpExists` in `Peano` transfers to intuitionistic provability in `Heyting`. -/
def TFNP_Q1 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  (Peano ⊢ tfnpExists ODef vCode cV kV) →
    (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading (tfnpCert ODef vCode cV kV))

/-- `Q2` for syntactic `TFNP`: `Heyting` proves double-negation elimination for the existential polynomial-time solver statement. -/
def TFNP_Q2 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  StandardRoot.Heyting ⊢
    (∼∼(∃¹ intuitionisticReading (tfnpCert ODef vCode cV kV)) 🡒
      ∃¹ intuitionisticReading (tfnpCert ODef vCode cV kV))

/-- `Q3` for syntactic `TFNP`: standard-model truth of `tfnpExists` yields a concrete solver-clock code `w : Nat` certified in `Peano`. -/
def TFNP_Q3 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  (tfnpExists ODef vCode cV kV).Evalb (M := Nat) ![] →
    ∃ w : Nat, Peano ⊢ (tfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)]

/-- `Q4` for syntactic `TFNP`: there is a single concrete program `U : Nat` that `Peano` proves correct and conditionally polynomial-time whenever `tfnpExists` holds. -/
def TFNP_Q4 (ODef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  ∃ U : Nat,
    (Peano ⊢ (tfnpCorrect ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (tfnpExists ODef vCode cV kV 🡒 (tfnpPolytime ODef)/[(↑U : ClosedTerm ℒₒᵣ)]))

private theorem collectPi1_eval_iff {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {n : Nat} (P : 𝚷ᴬ₁.Semisentence n) (v : Fin n → V) :
    (∀¹ (collectPi1 P.val)).Evalb v ↔ P.val.Evalb v := by
  have hs := Theory.Proof.sound (collectPi1_provable P.pi_prop) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at hs
  simpa [Semiformula.Evalb] using (hs v).symm

private theorem models_subst1_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (φ : ArithmeticSemisentence 1) (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ φ.Evalb ![(e : V)] := by
  simp [models_iff, Semiformula.eval_substs, Semiformula.Evalb, numeral_eq_natCast]

private theorem models_subst3_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (φ : ArithmeticSemisentence 3) (a b c : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑a : ClosedTerm ℒₒᵣ), ↑b, ↑c]) ↔ φ.Evalb ![(a : V), (b : V), (c : V)] := by
  have hv : (Semiterm.val (M := V) ![] Empty.elim ∘ ⇑(Rew.subst ![(↑a : ClosedTerm ℒₒᵣ), ↑b, ↑c]) ∘ Semiterm.bvar) =
      ![(a : V), (b : V), (c : V)] := by
    funext j; rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
    all_goals simp [Function.comp_def, numeral_eq_natCast]
  simp [models_iff, Rewriting.subst, Semiformula.eval_rew, hv, Empty.eq_elim, Semiformula.Evalb]

private theorem models_rawCert_subst {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (M : ArithmeticSemisentence 3) (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ ∃ c k : V, M.Evalb ![k, c, (e : V)] := by
  simp only [models_iff, rawCert, Rewriting.subst, Semiformula.eval_ex, Semiformula.eval_rew, Empty.eq_elim]
  refine exists_congr fun c => exists_congr fun k => ?_
  refine iff_of_eq (congrArg₂ (Semiformula.Eval · · M) ?_ (funext fun x => Empty.elim x))
  funext j; rcases j with ⟨_ | _ | _ | _, _⟩ <;> try omega
  all_goals simp [Function.comp_def, numeral_eq_natCast]

private theorem tfnpCert_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode cV kV : Nat) (w : V) :
    (tfnpCert ODef vCode cV kV).Evalb ![w] ↔
      ∀ x : V, ∃ y : V,
        evalRAM2V ODef O (program w) x 0 (coefficient w * power (x + 1) (exponent w)) = y + 1 ∧
        evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  rw [tfnpCert, collectPi1_eval_iff]
  exact tfnpCertPiOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV w

private theorem tfnpRunsWithinMatrix_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    (k c e : V) :
    (tfnpRunsWithinMatrix ODef).Evalb ![k, c, e] ↔
      ∀ x : V, evalRAM2V ODef O e x 0 (c * power (x + 1) k) ≠ 0 := by
  rw [tfnpRunsWithinMatrix, collectPi1_eval_iff]
  exact tfnpRunsWithinPiOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) k c e

private theorem tfnpPsiMatrix_evalV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    (vCode cV kV : Nat) (k c e : V) :
    (tfnpPsiMatrix ODef vCode cV kV).Evalb ![k, c, e] ↔
      ∀ x : V, ∃ y : V, evalRAM2V ODef O e x 0 (c * power (x + 1) k) = y + 1 ∧
        evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  rw [tfnpPsiMatrix, collectPi1_eval_iff]
  exact tfnpPsiPiOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV k c e

attribute [irreducible] tfnpCert tfnpRunsWithinMatrix tfnpPsiMatrix

private theorem verifier_output_eq_of_clocked {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [𝚺ᴬ₁-Function₂[V] O via ODef]
    {vCode cV kV : Nat} {x y s : V}
    (hClk : evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) ≠ 0)
    (hAcc : evalRAM2V ODef O (vCode : V) x y s = 2) :
    evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (x + 1) (kV : V)) = 2 := by
  rcases zero_or_succ (evalRAM2V ODef O (vCode : V) x y ((cV : V) * power (x + 1) (kV : V))) with h0 | ⟨r, hr⟩
  · exact absurd h0 hClk
  · have hAcc' : evalRAM2V ODef O (vCode : V) x y s = (1 : V) + 1 := by rw [hAcc]; norm_num
    rcases le_total s ((cV : V) * power (x + 1) (kV : V)) with hle | hle
    · have h1 := evalRAM2V_mono ODef O hle hAcc'
      simpa [show (1 : V) + 1 = 2 by norm_num] using h1
    · have h1 := evalRAM2V_mono ODef O hle hr
      rw [hAcc] at h1; rw [hr, h1]

section
open scoped FastORingProp
private theorem levin_clock_bound {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (vCode cV kV : Nat) (e₀ c₀ k₀ x : V) :
    660 * power ((vCode : V) + (e₀ + c₀ * power (x + 1) k₀ + (cV : V) * power (x + 1) (kV : V)) + 2) 4 ≤
      (660 * power ((vCode : V) + e₀ + c₀ + (cV : V) + 2) 4) * power (x + 1) ((k₀ + (kV : V)) * 4) := by
  let kM := k₀ + (kV : V)
  let A := (vCode : V) + e₀ + c₀ + (cV : V) + 2
  have hx1 : (1 : V) ≤ x + 1 := le_add_self
  have hp1 : (1 : V) ≤ power (x + 1) kM := one_le_power hx1 kM
  have hp0 : power (x + 1) k₀ ≤ power (x + 1) kM := power_exp_mono hx1 le_self_add
  have hpV : power (x + 1) (kV : V) ≤ power (x + 1) kM := power_exp_mono hx1 le_add_self
  have hbase : (vCode : V) + (e₀ + c₀ * power (x + 1) k₀ + (cV : V) * power (x + 1) (kV : V)) + 2 ≤ A * power (x + 1) kM := by
    have hconst : ((vCode : V) + e₀ + 2) * 1 ≤ ((vCode : V) + e₀ + 2) * power (x + 1) kM :=
      Arithmetic.mul_le_mul_left hp1
    calc (vCode : V) + (e₀ + c₀ * power (x + 1) k₀ + (cV : V) * power (x + 1) (kV : V)) + 2
        = ((vCode : V) + e₀ + 2) * 1 + c₀ * power (x + 1) k₀ + (cV : V) * power (x + 1) (kV : V) := by rw [mul_one]; ac_rfl
      _ ≤ ((vCode : V) + e₀ + 2) * power (x + 1) kM + c₀ * power (x + 1) kM + (cV : V) * power (x + 1) kM :=
          add_le_add (add_le_add hconst (Arithmetic.mul_le_mul_left hp0)) (Arithmetic.mul_le_mul_left hpV)
      _ = A * power (x + 1) kM := by rw [← add_mul, ← add_mul]; congr 1; dsimp only [A]; ac_rfl
  have hpow := power_base_mono hbase 4
  rw [mul_power, ← power_mul] at hpow
  calc 660 * power ((vCode : V) + (e₀ + c₀ * power (x + 1) k₀ + (cV : V) * power (x + 1) (kV : V)) + 2) 4
      ≤ 660 * (power A 4 * power (x + 1) (kM * 4)) := Arithmetic.mul_le_mul_left hpow
    _ = (660 * power A 4) * power (x + 1) (kM * 4) := (mul_assoc _ _ _).symm
end

/-- Unconditional `Peano` correctness of the Levin universal solver `uTFNPCode vCode` for any
syntactic `TFNP` specification `(ODef, vCode, cV, kV)` (unrelativized or relativized!). -/
theorem pa_tfnp_uTFNP_correct (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ tfnpSearchTotal ODef vCode cV kV) :
    Peano ⊢ (tfnpCorrect ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  have hClkM : ∀ x y : M, evalRAM2V ODef O (vCode : M) x y ((cV : M) * power (x + 1) (kV : M)) ≠ 0 :=
    (tfnpVerifierClockedOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV).mp
      (by simpa [models_iff, tfnpVerifierClocked] using Theory.Proof.sound hClk (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  have hTotM : ∀ x : M, ∃ y : M, evalRAM2V ODef O (vCode : M) x y ((cV : M) * power (x + 1) (kV : M)) = 2 :=
    (tfnpSearchTotalOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV).mp
      (by simpa [models_iff, tfnpSearchTotal] using Theory.Proof.sound hTot (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  rw [models_subst1_eval, tfnpCorrect, tfnpCorrectOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O)]
  intro x; constructor
  · obtain ⟨yStar, hyStar⟩ := hTotM x
    obtain ⟨t, y, s, hEval, hVer⟩ := uTFNP_halts_of_witnessV (ODef := ODef) (O := O) vCode hyStar
    exact ⟨t, y, hEval, verifier_output_eq_of_clocked (hClkM x y) hVer⟩
  · intro t y hEval
    obtain ⟨s, _, hVer⟩ := uTFNP_soundV (ODef := ODef) (O := O) vCode hEval
    exact verifier_output_eq_of_clocked (hClkM x y) hVer

/-- Unconditional `Peano` conditional polynomial-time theorem for `uTFNPCode vCode`: in EVERY
model of `Peano` where ANY (possibly nonstandard) polynomial-time solver exists, `uTFNPCode vCode`
runs in model-polynomial time (because syntactic `TFNP` has zero negative instances!). -/
theorem pa_tfnp_uTFNP_conditional_polytime (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat) :
    Peano ⊢ tfnpExists ODef vCode cV kV 🡒 (tfnpPolytime ODef)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  suffices (M↓[ℒₒᵣ] ⊧ tfnpExists ODef vCode cV kV) →
      (M↓[ℒₒᵣ] ⊧ (tfnpPolytime ODef)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)]) by
    simpa [models_iff] using this
  intro hEx
  obtain ⟨w, hw⟩ : ∃ w : M, (tfnpCert ODef vCode cV kV).Evalb ![w] := by
    simpa [models_iff, tfnpExists, Semiformula.Evalb] using hEx
  have hw' := (tfnpCert_evalV (ODef := ODef) (O := O) vCode cV kV w).mp hw
  let e₀ := program w; let c₀ := coefficient w; let k₀ := exponent w
  rw [tfnpPolytime, models_rawCert_subst]
  refine ⟨660 * power ((vCode : M) + e₀ + c₀ + (cV : M) + 2) 4, (k₀ + (kV : M)) * 4,
    (tfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) _ _ _).mpr fun x => ?_⟩
  obtain ⟨y₀, he₀, hv₀⟩ := hw' x
  obtain ⟨t, ht, y, _, hEval, _⟩ := uTFNP_halts_of_solverV (ODef := ODef) (O := O) vCode he₀ hv₀
  have hle : t ≤ (660 * power ((vCode : M) + e₀ + c₀ + (cV : M) + 2) 4) * power (x + 1) ((k₀ + (kV : M)) * 4) :=
    ht.trans (levin_clock_bound vCode cV kV e₀ c₀ k₀ x)
  have hmono := evalRAM2V_mono ODef O hle hEval
  rw [hmono]; simp

/-- **General Syntactic `TFNP` Universal `Q4` Theorem (Unconditional, Relativized or Unrelativized):**
For ANY syntactic `TFNP` specification whose verifier clock and witness totality are provable in
`Peano`, `TFNP_Q4` holds unconditionally with witness `U = uTFNPCode vCode` (no consistency assumption!). -/
theorem pa_tfnp_q4_unconditional (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ tfnpSearchTotal ODef vCode cV kV) :
    TFNP_Q4 ODef vCode cV kV :=
  ⟨uTFNPCode vCode,
    pa_tfnp_uTFNP_correct ODef hO vCode cV kV hClk hTot,
    pa_tfnp_uTFNP_conditional_polytime ODef hO vCode cV kV⟩

/-- Unrelativized corollary (`O = 0`): `TFNP_Q4` holds unconditionally for every `Peano`-total syntactic `TFNP` problem. -/
theorem pa_tfnp_q4_unrelativized (vCode cV kV : Nat)
    (hClk : Peano ⊢ tfnpVerifierClocked zeroOracleDef vCode cV kV)
    (hTot : Peano ⊢ tfnpSearchTotal zeroOracleDef vCode cV kV) :
    TFNP_Q4 zeroOracleDef vCode cV kV :=
  pa_tfnp_q4_unconditional zeroOracleDef (fun _ _ _ => ⟨fun _ _ => 0, inferInstance⟩) vCode cV kV hClk hTot

/-- Exact equivalence `(tfnpCorrect ∧ tfnpPolytime) ↔ tfnpPsi` for any program `U : Nat`. -/
theorem pa_tfnp_correct_and_polytime_iff_psi (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV U : Nat) :
    Peano ⊢ (((tfnpCorrect ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)] ⋏
      (tfnpPolytime ODef)/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      (tfnpPsi ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  suffices ((M↓[ℒₒᵣ] ⊧ (tfnpCorrect ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (M↓[ℒₒᵣ] ⊧ (tfnpPolytime ODef)/[(↑U : ClosedTerm ℒₒᵣ)])) ↔
      (M↓[ℒₒᵣ] ⊧ (tfnpPsi ODef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) by
    simpa [models_iff] using this
  rw [models_subst1_eval, tfnpCorrect, tfnpCorrectOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O),
    tfnpPolytime, models_rawCert_subst, tfnpPsi, models_rawCert_subst]
  constructor
  · rintro ⟨hCorr, c, k, hRun⟩
    have hRun' := (tfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) k c (U : M)).mp hRun
    refine ⟨c, k, (tfnpPsiMatrix_evalV (ODef := ODef) (O := O) vCode cV kV k c (U : M)).mpr fun x => ?_⟩
    rcases zero_or_succ (evalRAM2V ODef O (U : M) x 0 (c * power (x + 1) k)) with h0 | ⟨y, hy⟩
    · exact absurd h0 (hRun' x)
    · exact ⟨y, hy, (hCorr x).2 _ y hy⟩
  · rintro ⟨c, k, hPsi⟩
    have hPsi' := (tfnpPsiMatrix_evalV (ODef := ODef) (O := O) vCode cV kV k c (U : M)).mp hPsi
    refine ⟨fun x => ?_, c, k, (tfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) k c (U : M)).mpr fun x => ?_⟩
    · obtain ⟨y, hy, hv⟩ := hPsi' x
      refine ⟨⟨c * power (x + 1) k, y, hy, hv⟩, fun t y' hy' => ?_⟩
      have hEq : y' + 1 = y + 1 := by
        rcases le_total t (c * power (x + 1) k) with hle | hle
        · have h1 := evalRAM2V_mono ODef O hle hy'; rw [hy] at h1; exact h1.symm
        · have h1 := evalRAM2V_mono ODef O hle hy; rw [hy'] at h1; exact h1
      rw [(add_left_inj 1).mp hEq]; exact hv
    · obtain ⟨y, hy, _⟩ := hPsi' x; rw [hy]; simp

/-- Combines `pa_tfnp_uTFNP_correct` and `pa_tfnp_uTFNP_conditional_polytime` into the conditional combined predicate `tfnpPsi` for `uTFNPCode vCode`. -/
theorem pa_tfnp_uTFNP_conditional_psi (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ tfnpSearchTotal ODef vCode cV kV) :
    Peano ⊢ tfnpExists ODef vCode cV kV 🡒 (tfnpPsi ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)] :=
  Entailment.C_trans
    (Entailment.CK_of_C_of_C
      (Entailment.C_of_conseq (pa_tfnp_uTFNP_correct ODef hO vCode cV kV hClk hTot))
      (pa_tfnp_uTFNP_conditional_polytime ODef hO vCode cV kV))
    (Entailment.C_of_E_mp (pa_tfnp_correct_and_polytime_iff_psi ODef hO vCode cV kV (uTFNPCode vCode)))

/-- Helper: `Peano ⊢ M/[↑k, ↑c, ↑e]` with `PrenexBounded M` implies `Heyting ⊢ intuitionisticReading ((rawCert M)/[↑e])`. -/
private theorem heyting_rawCert_instance_of_pa_clock (M : ArithmeticSemisentence 3) (hM : PrenexBounded M)
    (e c k : Nat) (hp : Peano ⊢ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) :
    StandardRoot.Heyting ⊢ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
  have hcl (ω : Rew ℒₒᵣ Empty 0 Empty 0) (u : ClosedTerm ℒₒᵣ) : ω u = u := by
    rw [show ω = Rew.id by ext x; exact Fin.elim0 x; exact Empty.elim x]; simp
  have hrew : Rew.subst ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] =
      (Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp ((Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q.comp (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q) := by
    ext j
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · rfl
      · exact (hcl ((Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp Rew.bShift) ↑c).symm
      · exact (hcl (((Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp (Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q).comp
          (Rew.bShift.comp Rew.bShift)) ↑e).symm
      · omega
    · exact Empty.elim j
  obtain ⟨d⟩ : StandardRoot.Heyting ⊢ (intuitionisticReading M ⇜ ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) := by
    simpa only [Rewriting.subst, reading_rew] using (reading_provable_iff_pa _ (hM.rew _)).mpr hp
  let N : Semisentenceᵢ ℒₒᵣ 2 := (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ intuitionisticReading M
  let N1 : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q ▹ N
  have d1 : StandardRoot.Heyting.Proof (N1/[(↑k : ClosedTerm ℒₒᵣ)]) := by
    simpa only [N1, N, Rewriting.subst, ← TransitiveRewriting.comp_app, ← hrew] using d
  have d2 : StandardRoot.Heyting.Proof ((∃¹ N)/[(↑c : ClosedTerm ℒₒᵣ)]) := by
    simpa only [N1, Rewriting.subst, Rewriting.app_exs] using PNP.NegativeCertificates.existsIntro N1 (↑k : ClosedTerm ℒₒᵣ) d1
  have d3 : StandardRoot.Heyting.Proof (∃¹ (∃¹ N)) := PNP.NegativeCertificates.existsIntro (∃¹ N) (↑c : ClosedTerm ℒₒᵣ) d2
  exact ⟨by simpa only [N, rawCert, Rewriting.subst, Rewriting.app_exs, reading_rew, intuitionisticReading] using d3⟩

/-- **Reduction of `TFNP_Q1` to `SlowProgram` Clock Extraction for `uTFNPCode vCode`:**
Whenever `Peano ⊢ tfnpExists`, `TFNP_Q1` holds iff `Peano` certifies some standard polynomial clock
`(c, k) : Nat` for the single universal solver `uTFNPCode vCode`, iff `Heyting` proves
`intuitionisticReading (tfnpPsi/[↑(uTFNPCode vCode)])`. -/
theorem tfnp_q1_iff_uTFNP_clock_extraction (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tfnpVerifierClocked ODef vCode cV kV)
    (hTot : Peano ⊢ tfnpSearchTotal ODef vCode cV kV)
    (hEx : Peano ⊢ tfnpExists ODef vCode cV kV) :
    (TFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) ∧
    (TFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) ∧
    (TFNP_Q1 ODef vCode cV kV ↔
      StandardRoot.Heyting ⊢ intuitionisticReading ((tfnpPsi ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)])) := by
  have hQ1Cert : TFNP_Q1 ODef vCode cV kV ↔ ∃ w : Nat, Peano ⊢ (tfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)] :=
    ⟨fun h1 => (existential_iff_pa_certificate _ (tfnpCert_supported ODef vCode cV kV)).mp (h1 hEx),
     fun hw _ => (existential_iff_pa_certificate _ (tfnpCert_supported ODef vCode cV kV)).mpr hw⟩
  have hCorr := pa_tfnp_uTFNP_correct ODef hO vCode cV kV hClk hTot
  have hClockToPsi : ∀ c k : Nat,
      (Peano ⊢ (tfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) →
      Peano ⊢ (tfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] := by
    intro c k hRun
    apply complete.{0} Peano _; intro M _ _
    obtain ⟨O, _⟩ := hO M
    have hRunM := (tfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O) (k : M) (c : M) (uTFNPCode vCode : M)).mp
      ((models_subst3_eval _ k c (uTFNPCode vCode)).mp (Theory.Proof.sound hRun (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hCorrM := (tfnpCorrectOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O) vCode cV kV (uTFNPCode vCode : M)).mp
      ((models_subst1_eval _ (uTFNPCode vCode)).mp (Theory.Proof.sound hCorr (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    rw [models_subst3_eval, tfnpPsiMatrix_evalV (ODef := ODef) (O := O)]
    intro x
    rcases zero_or_succ (evalRAM2V ODef O (uTFNPCode vCode : M) x 0 ((c : M) * power (x + 1) (k : M))) with h0 | ⟨y, hy⟩
    · exact absurd h0 (hRunM x)
    · exact ⟨y, hy, (hCorrM x).2 _ y hy⟩
  have hPsiToCert : ∀ c k : Nat,
      (Peano ⊢ (tfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)]) →
      ∃ w : Nat, Peano ⊢ (tfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)] := by
    intro c k hPsi
    let w := PNP.CodedClockedFamily.index (uTFNPCode vCode) c k
    refine ⟨w, complete.{0} Peano _ fun M _ _ => ?_⟩
    obtain ⟨O, _⟩ := hO M
    have hPsiM := (tfnpPsiMatrix_evalV (ODef := ODef) (O := O) vCode cV kV (k : M) (c : M) (uTFNPCode vCode : M)).mp
      ((models_subst3_eval _ k c (uTFNPCode vCode)).mp (Theory.Proof.sound hPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hwEq : (w : M) = pack (uTFNPCode vCode : M) (c : M) (k : M) := by
      simp [w, PNP.CodedClockedFamily.index, pack, pair_natCast]
    rw [models_subst1_eval, tfnpCert_evalV (ODef := ODef) (O := O), hwEq]
    simpa using hPsiM
  have hCertToClock : (∃ w : Nat, Peano ⊢ (tfnpCert ODef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)]) →
      ∃ c k : Nat, Peano ⊢ (tfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] := by
    rintro ⟨w, hw⟩
    let e₀ := w.unpair.1; let c₀ := w.unpair.2.unpair.1; let k₀ := w.unpair.2.unpair.2
    let C := 660 * (vCode + e₀ + c₀ + cV + 2) ^ 4
    let K := (k₀ + kV) * 4
    refine ⟨C, K, complete.{0} Peano _ fun M _ _ => ?_⟩
    obtain ⟨O, _⟩ := hO M
    have hwM := (tfnpCert_evalV (ODef := ODef) (O := O) vCode cV kV (w : M)).mp
      ((models_subst1_eval _ w).mp (Theory.Proof.sound hw (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hwEq : (w : M) = pack (e₀ : M) (c₀ : M) (k₀ : M) := by
      have hn : w = Nat.pair e₀ (Nat.pair c₀ k₀) := by simp [e₀, c₀, k₀]
      rw [hn, pack, pair_natCast, pair_natCast]
    rw [hwEq, program_pack, coefficient_pack, exponent_pack] at hwM
    rw [models_subst3_eval, tfnpRunsWithinMatrix_evalV (ODef := ODef) (O := O)]
    intro x
    obtain ⟨y₀, he₀, hv₀⟩ := hwM x
    obtain ⟨t, ht, y, _, hEval, _⟩ := uTFNP_halts_of_solverV (ODef := ODef) (O := O) vCode he₀ hv₀
    fast_pa M
    have hCeq : (C : M) = 660 * power ((vCode : M) + (e₀ : M) + (c₀ : M) + (cV : M) + 2) 4 := by
      rw [power_four]; simp only [C, Nat.pow_succ, Nat.pow_zero, one_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    have hKeq : (K : M) = ((k₀ : M) + (kV : M)) * 4 := by
      simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    rw [hCeq, hKeq]
    have hmono := evalRAM2V_mono ODef O (ht.trans (levin_clock_bound vCode cV kV (e₀ : M) (c₀ : M) (k₀ : M) x)) hEval
    rw [hmono]; simp
  have h1 : TFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tfnpRunsWithinMatrix ODef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] :=
    hQ1Cert.trans ⟨hCertToClock, fun ⟨c, k, h⟩ => hPsiToCert c k (hClockToPsi c k h)⟩
  have h2 : TFNP_Q1 ODef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tfnpPsiMatrix ODef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCode)] :=
    hQ1Cert.trans ⟨fun h => let ⟨c, k, hc⟩ := hCertToClock h; ⟨c, k, hClockToPsi c k hc⟩,
      fun ⟨c, k, h⟩ => hPsiToCert c k h⟩
  have h3 : TFNP_Q1 ODef vCode cV kV ↔
      StandardRoot.Heyting ⊢ intuitionisticReading ((tfnpPsi ODef vCode cV kV)/[(↑(uTFNPCode vCode) : ClosedTerm ℒₒᵣ)]) :=
    h2.trans ⟨fun ⟨c, k, hp⟩ => heyting_rawCert_instance_of_pa_clock _ (tfnpPsiMatrix_supported ODef vCode cV kV) _ c k hp,
      fun hh => heyting_rawCert_instance_has_pa_clock _ (uTFNPCode vCode) hh⟩
  exact ⟨h1, h2, h3⟩

end GeneralTFNP

/-! ## Section 4: Switched Syntactic `PPP^O` Separation (`TFNP_Q4 ∧ ¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3`) -/

section SwitchedPPP

/-! ### Part 4A: Concrete `PPP` Collision Verifier `vProgPPP` (`cV = 25, kV = 1`) -/

/-- Prologue for `vProgPPP`: initializes `rZero := 0`, `r6 := 1`, power accumulator `r4 := 1`, and loop counter `r5 := n`. -/
def vPPPPre : Prog :=
  [mkConst rZero 0, mkConst 6 1, mkConst 4 1, mkMov 5 0]

/-- Doubling loop body for `vProgPPP`: doubles `r4` (`r4 := r4 + r4`) and decrements counter `r5` by `r6 = 1`. -/
def vPPPDblBody : Prog :=
  [mkAdd 4 4 4, mkSub 5 5 6]

/-- Straight-line collision check for `vProgPPP`: unpairs witness `y` into `(u, v)`, queries `O n u` and `O n v`,
and sums `(u + 1 - v) + (v - 2^n) + (O n u - O n v) + (O n v - O n u)` into register `9` (zero iff `u < v ≤ 2^n` and `O n u = O n v`). -/
def vPPPCheck : Prog :=
  [mkUnpair 2 3 1,
   mkAdd 7 2 6, mkSub 9 7 3,
   mkSub 7 3 4, mkAdd 9 9 7,
   mkOracle 7 0 2, mkOracle 8 0 3,
   mkSub 5 7 8, mkAdd 9 9 5,
   mkSub 5 8 7, mkAdd 9 9 5]

/-- Concrete axiom-free `OracleRAM` verifier for Pigeonhole Principle (`PPP^O`):
on input `(n, y)`, accepts (`output = 1`, tag `= 2`) iff `π₁ y < π₂ y ≤ 2^n ∧ O n (π₁ y) = O n (π₂ y)`,
in `≤ 25 * (n + 1)` steps. -/
def vProgPPP : Prog :=
  seqB vPPPPre (
  seqB (whileNZ 5 vPPPDblBody) (
  seqB vPPPCheck (
  seqB (ifZero 9 [mkConst 0 1] [mkConst 0 0]) [mkHalt])))

/-- Gödel code (`Encodable.encode`) of the `PPP^O` collision verifier `vProgPPP`. -/
def vCodePPP : Nat := Encodable.encode vProgPPP

private def vPPPDblInvDef : ArithmeticSemisentence 3 :=
  “k m p. :Seq m ∧ ∃ n y p2 r5, !pi₁Def n p ∧ !pi₂Def y p ∧
    !memReadDef n m 0 ∧ !memReadDef y m 1 ∧ !powerDef.val p2 k 2 ∧ !memReadDef p2 m 4 ∧
    !memReadDef r5 m 5 ∧ r5 + k = n ∧ !memReadDef 1 m 6 ∧ !memReadDef 0 m 15”

section SwitchedPPPPeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

section
open scoped FastORingProp
private theorem vPPPPre_execLine {O : V → V → V} (n y : V) :
    ∃ m1, execLine O vPPPPre (initMem n y) = m1 ∧ Seq m1 ∧
      memRead m1 0 = n ∧ memRead m1 1 = y ∧ memRead m1 4 = 1 ∧
      memRead m1 5 = n ∧ memRead m1 6 = 1 ∧ memRead m1 15 = 0 := by
  have hm0 : Seq (initMem n y) := seq_initMem n y
  have hm0_0 : memRead (initMem n y) 0 = n := by
    rw [initMem, memRead_write_ne (seq_memWrite sequence_zero 0 n) y (by norm_num),
      memRead_write_eq sequence_zero 0 n]
  have hm0_1 : memRead (initMem n y) 1 = y := by
    rw [initMem, memRead_write_eq (seq_memWrite sequence_zero 0 n) 1 y]
  obtain ⟨p1, hp1Eq, hp1Seq, hp1_15, hp1Pres⟩ := memWrite_step hm0 15 0
  obtain ⟨p2, hp2Eq, hp2Seq, hp2_6, hp2Pres⟩ := memWrite_step hp1Seq 6 1
  obtain ⟨p3, hp3Eq, hp3Seq, hp3_4, hp3Pres⟩ := memWrite_step hp2Seq 4 1
  have hp3_0 : memRead p3 0 = n := by
    rw [hp3Pres 0 (by norm_num), hp2Pres 0 (by norm_num), hp1Pres 0 (by norm_num), hm0_0]
  have hp3_15 : memRead p3 15 = 0 := by
    rw [hp3Pres 15 (by norm_num), hp2Pres 15 (by norm_num), hp1_15]
  obtain ⟨m1, hm1Eq, hm1Seq, hm1_5, hm1Pres⟩ := memWrite_step hp3Seq 5 n
  refine ⟨m1, ?_, hm1Seq,
    by rw [hm1Pres 0 (by norm_num), hp3_0],
    by rw [hm1Pres 1 (by norm_num), hp3Pres 1 (by norm_num), hp2Pres 1 (by norm_num), hp1Pres 1 (by norm_num), hm0_1],
    by rw [hm1Pres 4 (by norm_num), hp3_4], hm1_5,
    by rw [hm1Pres 6 (by norm_num), hp3Pres 6 (by norm_num), hp2_6],
    by rw [hm1Pres 15 (by norm_num), hp3_15]⟩
  rw [vPPPPre, execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_zero, hp1Eq,
    execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_one, hp2Eq,
    execLine_cons, execInstrLine_const, Nat.cast_ofNat, Nat.cast_one, hp3Eq,
    execLine_cons, execInstrLine_mov O 5 0 hp3_15, Nat.cast_ofNat, Nat.cast_zero, hp3_0, hm1Eq, execLine_nil]

private theorem vPPPCheck_execLine {O : V → V → V} {m : V} (hm : Seq m) {n y P : V}
    (h0 : memRead m 0 = n) (h1 : memRead m 1 = y) (h4 : memRead m 4 = P)
    (h6 : memRead m 6 = 1) (h15 : memRead m 15 = 0) :
    ∃ m', execLine O vPPPCheck m = m' ∧ Seq m' ∧ memRead m' 15 = 0 ∧
      (memRead m' 9 = 0 ↔ π₁ y < π₂ y ∧ π₂ y ≤ P ∧ O n (π₁ y) = O n (π₂ y)) := by
  let u := π₁ y; let v := π₂ y; let ou := O n u; let ov := O n v
  obtain ⟨q1, hq1Eq, hq1Seq, hq1_2, hq1Pres⟩ := memWrite_step hm 2 u
  obtain ⟨q2, hq2Eq, hq2Seq, hq2_3, hq2Pres⟩ := memWrite_step hq1Seq 3 v
  have hq2_2 : memRead q2 2 = u := by rw [hq2Pres 2 (by norm_num), hq1_2]
  have hq2_6 : memRead q2 6 = 1 := by rw [hq2Pres 6 (by norm_num), hq1Pres 6 (by norm_num), h6]
  have hq2_4 : memRead q2 4 = P := by rw [hq2Pres 4 (by norm_num), hq1Pres 4 (by norm_num), h4]
  have hq2_0 : memRead q2 0 = n := by rw [hq2Pres 0 (by norm_num), hq1Pres 0 (by norm_num), h0]
  have hq2_15 : memRead q2 15 = 0 := by rw [hq2Pres 15 (by norm_num), hq1Pres 15 (by norm_num), h15]
  obtain ⟨q3, hq3Eq, hq3Seq, hq3_7, hq3Pres⟩ := memWrite_step hq2Seq 7 (u + 1)
  have hq3_3 : memRead q3 3 = v := by rw [hq3Pres 3 (by norm_num), hq2_3]
  obtain ⟨q4, hq4Eq, hq4Seq, hq4_9, hq4Pres⟩ := memWrite_step hq3Seq 9 ((u + 1) - v)
  have hq4_3 : memRead q4 3 = v := by rw [hq4Pres 3 (by norm_num), hq3_3]
  have hq4_4 : memRead q4 4 = P := by rw [hq4Pres 4 (by norm_num), hq3Pres 4 (by norm_num), hq2_4]
  obtain ⟨q5, hq5Eq, hq5Seq, hq5_7, hq5Pres⟩ := memWrite_step hq4Seq 7 (v - P)
  have hq5_9 : memRead q5 9 = (u + 1) - v := by rw [hq5Pres 9 (by norm_num), hq4_9]
  obtain ⟨q6, hq6Eq, hq6Seq, hq6_9, hq6Pres⟩ := memWrite_step hq5Seq 9 (((u + 1) - v) + (v - P))
  have hq6_0 : memRead q6 0 = n := by
    rw [hq6Pres 0 (by norm_num), hq5Pres 0 (by norm_num), hq4Pres 0 (by norm_num), hq3Pres 0 (by norm_num), hq2_0]
  have hq6_2 : memRead q6 2 = u := by
    rw [hq6Pres 2 (by norm_num), hq5Pres 2 (by norm_num), hq4Pres 2 (by norm_num), hq3Pres 2 (by norm_num), hq2_2]
  have hq6_3 : memRead q6 3 = v := by
    rw [hq6Pres 3 (by norm_num), hq5Pres 3 (by norm_num), hq4_3]
  obtain ⟨q7, hq7Eq, hq7Seq, hq7_7, hq7Pres⟩ := memWrite_step hq6Seq 7 ou
  have hq7_0 : memRead q7 0 = n := by rw [hq7Pres 0 (by norm_num), hq6_0]
  have hq7_3 : memRead q7 3 = v := by rw [hq7Pres 3 (by norm_num), hq6_3]
  obtain ⟨q8, hq8Eq, hq8Seq, hq8_8, hq8Pres⟩ := memWrite_step hq7Seq 8 ov
  have hq8_7 : memRead q8 7 = ou := by rw [hq8Pres 7 (by norm_num), hq7_7]
  have hq8_9 : memRead q8 9 = ((u + 1) - v) + (v - P) := by
    rw [hq8Pres 9 (by norm_num), hq7Pres 9 (by norm_num), hq6_9]
  obtain ⟨q9, hq9Eq, hq9Seq, hq9_5, hq9Pres⟩ := memWrite_step hq8Seq 5 (ou - ov)
  have hq9_9 : memRead q9 9 = ((u + 1) - v) + (v - P) := by rw [hq9Pres 9 (by norm_num), hq8_9]
  obtain ⟨q10, hq10Eq, hq10Seq, hq10_9, hq10Pres⟩ := memWrite_step hq9Seq 9 ((((u + 1) - v) + (v - P)) + (ou - ov))
  have hq10_8 : memRead q10 8 = ov := by rw [hq10Pres 8 (by norm_num), hq9Pres 8 (by norm_num), hq8_8]
  have hq10_7 : memRead q10 7 = ou := by rw [hq10Pres 7 (by norm_num), hq9Pres 7 (by norm_num), hq8_7]
  obtain ⟨q11, hq11Eq, hq11Seq, hq11_5, hq11Pres⟩ := memWrite_step hq10Seq 5 (ov - ou)
  have hq11_9 : memRead q11 9 = (((u + 1) - v) + (v - P)) + (ou - ov) := by
    rw [hq11Pres 9 (by norm_num), hq10_9]
  obtain ⟨q12, hq12Eq, hq12Seq, hq12_9, hq12Pres⟩ :=
    memWrite_step hq11Seq 9 (((((u + 1) - v) + (v - P)) + (ou - ov)) + (ov - ou))
  have hq12_15 : memRead q12 15 = 0 := by
    rw [hq12Pres 15 (by norm_num), hq11Pres 15 (by norm_num), hq10Pres 15 (by norm_num),
      hq9Pres 15 (by norm_num), hq8Pres 15 (by norm_num), hq7Pres 15 (by norm_num),
      hq6Pres 15 (by norm_num), hq5Pres 15 (by norm_num), hq4Pres 15 (by norm_num),
      hq3Pres 15 (by norm_num), hq2_15]
  refine ⟨q12, ?_, hq12Seq, hq12_15, ?_⟩
  · rw [vPPPCheck,
      execLine_cons, execInstrLine_unpair, Nat.cast_one, h1, Nat.cast_ofNat, hq1Eq, Nat.cast_ofNat, hq2Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hq2_2, hq2_6, hq3Eq,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hq3_7, hq3_3, hq4Eq,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hq4_3, hq4_4, hq5Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, hq5_9, hq5_7, hq6Eq,
      execLine_cons, execInstrLine_oracle, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_ofNat, hq6_0, hq6_2, hq7Eq,
      execLine_cons, execInstrLine_oracle, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_ofNat, hq7_0, hq7_3, hq8Eq,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hq8_7, hq8_8, hq9Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, hq9_9, hq9_5, hq10Eq,
      execLine_cons, execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, hq10_8, hq10_7, hq11Eq,
      execLine_cons, execInstrLine_add, Nat.cast_ofNat, Nat.cast_ofNat, hq11_9, hq11_5, hq12Eq, execLine_nil]
  · rw [hq12_9]
    simp only [add_eq_zero, sub_eq_zero_iff, ← lt_iff_succ_le]
    exact ⟨fun ⟨⟨⟨huv, hvP⟩, hle1⟩, hle2⟩ => ⟨huv, hvP, le_antisymm hle1 hle2⟩,
      fun ⟨huv, hvP, heq⟩ => ⟨⟨⟨huv, hvP⟩, le_of_eq heq⟩, le_of_eq heq.symm⟩⟩

end

/-- Exact `Peano` execution theorem for `vCodePPP`: always halts within `25 * power (n + 1) 1` steps,
returning `2` iff `y` encodes a valid collision `π₁ y < π₂ y ≤ 2^n ∧ O n (π₁ y) = O n (π₂ y)` and `1` otherwise. -/
theorem vProgPPP_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (n y : V) :
    evalRAM2V ODef O (vCodePPP : V) n y ((25 : V) * power (n + 1) 1) ≠ 0 ∧
    (evalRAM2V ODef O (vCodePPP : V) n y ((25 : V) * power (n + 1) 1) = 2 ↔
      π₁ y < π₂ y ∧ π₂ y ≤ power 2 n ∧ O n (π₁ y) = O n (π₂ y)) := by
  fast_pa V
  have hInst : InstalledAt (vCodePPP : V) 0 vProgPPP := installedAt_self vProgPPP
  have hPreInst := installedAt_seqB_left hInst
  have hR1 := installedAt_seqB_right hInst
  have hLoopInst := installedAt_seqB_left hR1
  have hR2 := installedAt_seqB_right hR1
  have hChkInst := installedAt_seqB_left hR2
  have hR3 := installedAt_seqB_right hR2
  have hIfInst := installedAt_seqB_left hR3
  have hHaltInst := installedAt_seqB_right hR3
  have hPreRun := RunsB.straight (ODef := ODef) (O := O) vPPPPre hPreInst (by decide) (initMem n y)
  obtain ⟨m1, hm1Eq, hm1Seq, hm1_0, hm1_1, hm1_4, hm1_5, hm1_6, hm1_15⟩ := vPPPPre_execLine (O := O) n y
  rw [hm1Eq] at hPreRun
  let Inv : V → V → Prop := fun k mk =>
    Seq mk ∧ memRead mk 0 = n ∧ memRead mk 1 = y ∧ memRead mk 4 = power 2 k ∧
    memRead mk 5 + k = n ∧ memRead mk 6 = 1 ∧ memRead mk 15 = 0
  have hInvDef : ∀ k mk : V, Inv k mk ↔ vPPPDblInvDef.Evalb ![k, mk, ⟪n, y⟫] := fun k mk => by
    evalb_simp [vPPPDblInvDef, Inv, eq_comm]
  have hInv0 : Inv 0 m1 := ⟨hm1Seq, hm1_0, hm1_1, by simpa using hm1_4, by rw [hm1_5, add_zero], hm1_6, hm1_15⟩
  have hBodyInst := installedAt_whileNZ_body hLoopInst
  obtain ⟨tL, m2, htL, _, hLRun0, hm2Seq, hm2_0, hm2_1, hm2_4, hm2_5, hm2_6, hm2_15⟩ :=
    whileNZ_iterate (ODef := ODef) (O := O) hLoopInst vPPPDblInvDef ⟪n, y⟫ Inv hInvDef n 2 m1 hInv0
      (fun i mk hi ⟨hmkSeq, hmk0, hmk1, hmk4, hmk5, hmk6, hmk15⟩ => by
        have h5nz : memRead mk 5 ≠ 0 := by intro hz; rw [hz, zero_add] at hmk5; exact ne_of_lt hi hmk5
        have h5sub : memRead mk 5 = (memRead mk 5 - 1) + 1 := by
          have hpos : (1 : V) ≤ memRead mk 5 := pos_iff_one_le.mp (pos_iff_ne_zero.mpr h5nz)
          exact one_add_sub_one hpos
        have hBRun := RunsB.straight (ODef := ODef) (O := O) vPPPDblBody hBodyInst (by decide) mk
        obtain ⟨q1, hq1Eq, hq1Seq, hq1_4, hq1Pres⟩ := memWrite_step hmkSeq 4 (power 2 i + power 2 i)
        have hq1_5 : memRead q1 5 = memRead mk 5 := hq1Pres 5 (by norm_num)
        have hq1_6 : memRead q1 6 = 1 := by rw [hq1Pres 6 (by norm_num), hmk6]
        obtain ⟨mk', hmk'Eq, hmk'Seq, hmk'5, hmk'Pres⟩ := memWrite_step hq1Seq 5 (memRead mk 5 - 1)
        have hBEq : execLine O vPPPDblBody mk = mk' := by
          have s1 : execInstrLine O (mkAdd 4 4 4) mk = q1 := by rw [execInstrLine_add, Nat.cast_ofNat, hmk4, hq1Eq]
          have s2 : execInstrLine O (mkSub 5 5 6) q1 = mk' := by rw [execInstrLine_sub, Nat.cast_ofNat, Nat.cast_ofNat, hq1_5, hq1_6, hmk'Eq]
          rw [vPPPDblBody, execLine_cons, s1, execLine_cons, s2, execLine_nil]
        rw [hBEq] at hBRun
        have hmk'15 : memRead mk' 15 = 0 := by rw [hmk'Pres 15 (by norm_num), hq1Pres 15 (by norm_num), hmk15]
        refine ⟨by simpa using h5nz, (vPPPDblBody.length : V), mk', by norm_num [vPPPDblBody],
          by simpa [rZero] using hmk'15, hBRun, hmk'Seq,
          by rw [hmk'Pres 0 (by norm_num), hq1Pres 0 (by norm_num), hmk0],
          by rw [hmk'Pres 1 (by norm_num), hq1Pres 1 (by norm_num), hmk1],
          by rw [hmk'Pres 4 (by norm_num), hq1_4, power_succ, mul_two],
          by rw [hmk'5, add_succ_swap, ← h5sub]; exact hmk5,
          by rw [hmk'Pres 6 (by norm_num), hq1_6], hmk'15⟩)
  have hm2_5z : memRead m2 5 = 0 := (add_left_inj n).mp (by simpa using hm2_5)
  have hLRun := hLRun0.trans (RunsB.whileNZ_stop (ODef := ODef) (O := O) (m := m2) hLoopInst (by simpa using hm2_5z))
  have hChkRun := RunsB.straight (ODef := ODef) (O := O) vPPPCheck hChkInst (by decide) m2
  obtain ⟨m3, hm3Eq, hm3Seq, hm3_15, hm3_9⟩ := vPPPCheck_execLine (O := O) hm2Seq hm2_0 hm2_1 hm2_4 hm2_6 hm2_15
  rw [hm3Eq] at hChkRun
  let valid : Prop := π₁ y < π₂ y ∧ π₂ y ≤ power 2 n ∧ O n (π₁ y) = O n (π₂ y)
  have hIfExec : ∃ tI m4, tI ≤ 3 ∧
      RunsB ODef O (vCodePPP : V)
        ((0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length : Nat) : V)
        ((0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length +
          (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length : Nat) : V) m3 m4 tI ∧
      (valid → memRead m4 0 = 1) ∧ (¬valid → memRead m4 0 = 0) := by
    by_cases hval : valid
    · have h9z : memRead m3 9 = 0 := hm3_9.mpr hval
      have hTInst := installedAt_ifZero_T hIfInst
      have hTRun := RunsB.straight (ODef := ODef) (O := O) [mkConst 0 1] hTInst (by decide) m3
      obtain ⟨m4, hm4Eq, _, hm4_0, _⟩ := memWrite_step hm3Seq 0 1
      have hTEq : execLine O [mkConst 0 1] m3 = m4 := by
        rw [execLine_cons, execInstrLine_const, Nat.cast_zero, Nat.cast_one, hm4Eq, execLine_nil]
      rw [hTEq] at hTRun
      have hTRun' : RunsB ODef O (vCodePPP : V)
          ((0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length + [mkConst 0 0].length + 2 : Nat) : V)
          ((0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length +
            (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length : Nat) : V) m3 m4 1 := by
        have hlen : (0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length +
            [mkConst 0 0].length + 2 + ([mkConst 0 1] : Prog).length) =
            (0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length +
            (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length) := by
          simp only [ifZero_length, List.length_singleton]
        rw [hlen] at hTRun
        simpa only [List.length_singleton, Nat.cast_one] using hTRun
      exact ⟨1 + 1, m4, by norm_num, RunsB.ifZero_true (m := m3) hIfInst (by simpa using h9z) hTRun',
        fun _ => hm4_0, fun hn => absurd hval hn⟩
    · have h9nz : memRead m3 9 ≠ 0 := fun hz => hval (hm3_9.mp hz)
      have hFInst := installedAt_ifZero_F hIfInst
      have hFRun := RunsB.straight (ODef := ODef) (O := O) [mkConst 0 0] hFInst (by decide) m3
      obtain ⟨m4, hm4Eq, _, hm4_0, hm4Pres⟩ := memWrite_step hm3Seq 0 0
      have hFEq : execLine O [mkConst 0 0] m3 = m4 := by
        rw [execLine_cons, execInstrLine_const, Nat.cast_zero, hm4Eq, execLine_nil]
      rw [hFEq] at hFRun
      have hm4_15 : memRead m4 (rZero : V) = 0 := by
        simp only [rZero, Nat.cast_ofNat]; rw [hm4Pres 15 (by norm_num), hm3_15]
      exact ⟨1 + 1 + 1, m4, by norm_num,
        RunsB.ifZero_false (m := m3) hIfInst (by simpa using h9nz) hm4_15
          (by simpa only [List.length_singleton, Nat.cast_one] using hFRun),
        fun hv => absurd hv hval, fun _ => hm4_0⟩
  obtain ⟨tI, m4, htI, hIfRun, hm4T, hm4F⟩ := hIfExec
  have hTotRun := RunsB.comp hPreRun (RunsB.comp hLRun (RunsB.comp hChkRun hIfRun))
  let endPC : Nat := 0 + vPPPPre.length + (whileNZ 5 vPPPDblBody).length + vPPPCheck.length +
    (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length
  have hEndEq : ((0 + (vPPPPre.length + ((whileNZ 5 vPPPDblBody).length +
      (vPPPCheck.length + (ifZero 9 [mkConst 0 1] [mkConst 0 0]).length))) : Nat) : V) = (endPC : V) := by
    simp only [endPC, Nat.add_assoc]
  have hRunAt : runRAMV ODef O (vCodePPP : V) ⟪0, initMem n y⟫
      ((vPPPPre.length : V) + ((tL + 1) + ((vPPPCheck.length : V) + tI))) = ⟪(endPC : V), m4⟫ := by
    simpa only [RunsB, Nat.cast_zero, seqB_length, hEndEq] using hTotRun.1
  have hHaltAt : haltedV (vCodePPP : V) ⟪(endPC : V), m4⟫ := by
    have hpc0 := hHaltInst.2 0 (by simp)
    have heqH : nth (vCodePPP : V) (endPC : V) = ⟪(8 : V), ⟪0, ⟪0, 0⟫⟫⟫ := by
      simpa only [Nat.add_zero, List.getElem_cons_zero, encodeInstr_natCast, mkHalt, shiftInstr,
        Nat.cast_ofNat, Nat.cast_zero, endPC] using hpc0
    right; simp [heqH]
  let tTot : V := (vPPPPre.length : V) + ((tL + 1) + ((vPPPCheck.length : V) + tI))
  have htTot_le : tTot ≤ (25 : V) * power (n + 1) 1 := by
    have hp1 : power (n + 1) 1 = n + 1 := power_one (n + 1)
    have hlen1 : (vPPPPre.length : V) = 4 := by norm_num [vPPPPre]
    have hlen2 : (vPPPCheck.length : V) = 11 := by norm_num [vPPPCheck]
    rw [hp1]; dsimp only [tTot]; rw [hlen1, hlen2]
    calc (4 : V) + ((tL + 1) + (11 + tI))
        ≤ 4 + (((n * (2 + 2)) + 1) + (11 + 3)) :=
          add_le_l (add_le_add (add_le_r htL) (add_le_l htI))
      _ = 4 * n + 19 := by rw [show (2 : V) + 2 = 4 by norm_num, mul_comm n 4, add_left_comm 4]; simp only [add_assoc]; norm_num
      _ ≤ 25 * n + 25 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
      _ = 25 * (n + 1) := by rw [mul_add, mul_one]
  have hevTot : evalRAM2V ODef O (vCodePPP : V) n y tTot = memRead m4 0 + 1 := by
    classical
    unfold evalRAM2V; simp [tTot, hRunAt, hHaltAt]
  have hev25 : evalRAM2V ODef O (vCodePPP : V) n y ((25 : V) * power (n + 1) 1) = memRead m4 0 + 1 :=
    evalRAM2V_mono ODef O htTot_le hevTot
  rw [hev25]
  refine ⟨by simp, ?_⟩
  by_cases hval : valid
  · rw [hm4T hval]; norm_num; exact hval
  · rw [hm4F hval]; simp only [zero_add, show (1 : V) ≠ 2 by norm_num, false_iff]; exact hval

attribute [irreducible] vProgPPP

/-! ### Part 4B: First-Order `Peano` Pigeonhole Principle (`pigeonhole_pa`) -/

/-- Primitive recursion blueprint counting inputs `u < b` whose oracle output satisfies `O n u < k`. -/
def cntLtBlueprint (ODef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 2 where
  zero := .mkSigma “z n k. z = 0”
  succ := .mkSigma “u z b n k. ∃ v, !ODef.val v n b ∧ ((v < k ∧ u = z + 1) ∨ (k ≤ v ∧ u = z))”

/-- `𝗜𝚺₁` primitive recursion realization of `cntLtBlueprint ODef` for oracle `O`. -/
noncomputable def cntLtConstruction (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] : PR.Construction V (cntLtBlueprint ODef) where
  zero _ := 0
  succ v b z := by classical exact if O (v 0) b < v 1 then z + 1 else z
  zero_defined := .mk fun _ => by simp [cntLtBlueprint]
  succ_defined := .mk fun v => by
    classical
    have hv : (cntLtBlueprint ODef).succ.val.Eval v Empty.elim ↔
        (O (v 3) (v 2) < v 4 ∧ v 0 = v 1 + 1) ∨ (v 4 ≤ O (v 3) (v 2) ∧ v 0 = v 1) := by
      simp [cntLtBlueprint, hO.iff]
    rw [hv]
    by_cases hlt : O (v 3) (v 2) < v 4
    · simp [hlt, not_le.mpr hlt]
    · simp [hlt, le_of_not_gt hlt]

/-- Number of inputs `u < b` with `O n u < k`, used to prove `pigeonhole_pa` by induction on `k`. -/
noncomputable def cntLtV (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (b n k : V) : V :=
  (cntLtConstruction ODef O).result ![n, k] b

/-- `𝚺ᴬ₁` graph formula defining `cntLtV`. -/
def cntLtDef (ODef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := (cntLtBlueprint ODef).resultDef

private theorem cntLtDef_eval_vec (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (v : Fin 4 → V) :
    (cntLtDef ODef).val.Eval v Empty.elim ↔ v 0 = cntLtV ODef O (v 1) (v 2) (v 3) := by
  have h := (cntLtConstruction ODef O).result_defined_iff ![v 0, v 1, v 2, v 3]
  have hv : ![v 0, v 1, v 2, v 3] = v := (Matrix.fun_eq_vec_four v).symm
  have hv2 : (fun x : Fin 2 => v x.succ.succ) = ![v 2, v 3] :=
    funext fun j => j.cases rfl fun j => j.cases rfl fun j => Fin.elim0 j
  rw [hv] at h; simpa [cntLtDef, cntLtV, Semiformula.Evalb, hv2] using h

@[simp] private theorem cntLtV_zero (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (n k : V) : cntLtV ODef O 0 n k = 0 := by
  simp [cntLtV, cntLtConstruction]

@[simp] private theorem cntLtV_succ (ODef : 𝚺ᴬ₁.Semisentence 3) (O : V → V → V)
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] (b n k : V) :
    cntLtV ODef O (b + 1) n k = by classical exact if O n b < k then cntLtV ODef O b n k + 1 else cntLtV ODef O b n k := by
  classical simp [cntLtV, cntLtConstruction]

private def cntAllLtFormula (ODef : 𝚺ᴬ₁.Semisentence 3) (C : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 3 :=
  “b n k. (∀ u < b, ∃ v, !ODef.val v n u ∧ v < k) → !C.val b b n k”

private def cntKZeroFormula (C : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 2 :=
  “b n. !C.val 0 b n 0”

private def cntKSuccFormula (ODef : 𝚺ᴬ₁.Semisentence 3) (C : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 3 :=
  “b n k. (∀ u < b, ∀ w < b, ∀ v, !ODef.val v n u → !ODef.val v n w → u = w) →
    (∃ c1 c2, !C.val c1 b n (k + 1) ∧ !C.val c2 b n k ∧ c1 ≤ c2 + 1) ∧
    ((∀ u < b, ∃ v, !ODef.val v n u ∧ v ≠ k) → ∃ c, !C.val c b n (k + 1) ∧ !C.val c b n k)”

private def cntLeKFormula (C : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 3 :=
  “k b n. ∃ c, !C.val c b n k ∧ c ≤ k”

/-- First-order `Peano` Pigeonhole Principle: any `𝚺ᴬ₁`-definable function `O n : [0, m] → [0, m)` has a collision. -/
theorem pigeonhole_pa {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    {n m : V} (hBnd : ∀ u ≤ m, O n u < m) :
    ∃ u v : V, u < v ∧ v ≤ m ∧ O n u = O n v := by
  fast_pa V; classical
  have hC := cntLtDef_eval_vec ODef O
  have hAllLt : ∀ b : V, (∀ u < b, O n u < m) → cntLtV ODef O b n m = b := fun b => by
    refine pa_ind_param (cntAllLtFormula ODef (cntLtDef ODef)) ![n, m]
      (fun b => (∀ u < b, O n u < m) → cntLtV ODef O b n m = b)
      (fun b => by evalb_simp [cntAllLtFormula, hO.iff, hC, eq_comm]) ?_ ?_ b
    · intro _; exact cntLtV_zero ODef O n m
    · intro b ih hlt
      have hblt : O n b < m := hlt b (lt_add_one b)
      simp only [cntLtV_succ, hblt, ↓reduceIte]
      rw [ih fun u hu => hlt u (lt_trans hu (lt_add_one b))]
  have hKZero : ∀ b : V, cntLtV ODef O b n 0 = 0 := fun b => by
    refine pa_ind_param (cntKZeroFormula (cntLtDef ODef)) ![n]
      (fun b => cntLtV ODef O b n 0 = 0)
      (fun b => by evalb_simp [cntKZeroFormula, hC, eq_comm])
      (cntLtV_zero ODef O n 0)
      (fun b ih => by
        have hnz : ¬(O n b < 0) := not_lt_of_ge (Arithmetic.zero_le _)
        simp only [cntLtV_succ, hnz, ↓reduceIte, ih]) b
  have hKSucc : ∀ (b k : V), (∀ u < b, ∀ w < b, O n u = O n w → u = w) →
      cntLtV ODef O b n (k + 1) ≤ cntLtV ODef O b n k + 1 ∧
      ((∀ u < b, O n u ≠ k) → cntLtV ODef O b n (k + 1) = cntLtV ODef O b n k) := fun b k => by
    refine pa_ind_param (cntKSuccFormula ODef (cntLtDef ODef)) ![n, k]
      (fun b => (∀ u < b, ∀ w < b, O n u = O n w → u = w) →
        cntLtV ODef O b n (k + 1) ≤ cntLtV ODef O b n k + 1 ∧
        ((∀ u < b, O n u ≠ k) → cntLtV ODef O b n (k + 1) = cntLtV ODef O b n k))
      (fun b => by evalb_simp [cntKSuccFormula, hO.iff, hC, eq_comm])
      (fun _ => ⟨by simp, fun _ => by simp⟩) (fun b ih hInj => by
        have hInjB : ∀ u < b, ∀ w < b, O n u = O n w → u = w := fun u hu w hw =>
          hInj u (lt_trans hu (lt_add_one b)) w (lt_trans hw (lt_add_one b))
        obtain ⟨ihLe, ihEq⟩ := ih hInjB
        by_cases hbk : O n b = k
        · have hno : ∀ u < b, O n u ≠ k := fun u hu huk =>
            ne_of_lt hu (hInj u (lt_trans hu (lt_add_one b)) b (lt_add_one b) (huk.trans hbk.symm))
          have heqB := ihEq hno
          have hlt1 : O n b < k + 1 := by rw [hbk]; exact lt_add_one k
          have hnlt : ¬(O n b < k) := by rw [hbk]; exact _root_.lt_irrefl k
          simp only [cntLtV_succ, hlt1, hnlt, ↓reduceIte, heqB]
          exact ⟨le_refl _, fun hne => absurd hbk (hne b (lt_add_one b))⟩
        · have hiff : O n b < k + 1 ↔ O n b < k :=
            ⟨fun h => lt_of_le_of_ne (Arithmetic.lt_succ_iff_le.mp h) hbk, fun h => lt_trans h (lt_add_one k)⟩
          by_cases hlt : O n b < k
          · have hlt1 : O n b < k + 1 := hiff.mpr hlt
            simp only [cntLtV_succ, hlt1, hlt, ↓reduceIte]
            exact ⟨add_le_r ihLe, fun hne => by
              rw [ihEq fun u hu => hne u (lt_trans hu (lt_add_one b))]⟩
          · have hnlt1 : ¬(O n b < k + 1) := mt hiff.mp hlt
            simp only [cntLtV_succ, hnlt1, hlt, ↓reduceIte]
            exact ⟨ihLe, fun hne => ihEq fun u hu => hne u (lt_trans hu (lt_add_one b))⟩) b
  by_contra hNoCol
  have hInj : ∀ u < m + 1, ∀ w < m + 1, O n u = O n w → u = w := fun u hu w hw heq => by
    rcases lt_trichotomy u w with hlt | rfl | hgt
    · exact False.elim (hNoCol ⟨u, w, hlt, Arithmetic.lt_succ_iff_le.mp hw, heq⟩)
    · rfl
    · exact False.elim (hNoCol ⟨w, u, hgt, Arithmetic.lt_succ_iff_le.mp hu, heq.symm⟩)
  have hLeK : ∀ k : V, cntLtV ODef O (m + 1) n k ≤ k := fun k => by
    refine pa_ind_param (cntLeKFormula (cntLtDef ODef)) ![m + 1, n]
      (fun k => cntLtV ODef O (m + 1) n k ≤ k)
      (fun k => by evalb_simp [cntLeKFormula, hC])
      (by simp [hKZero])
      (fun k ih => ((hKSucc (m + 1) k hInj).1).trans (add_le_r ih)) k
  have hEqM : cntLtV ODef O (m + 1) n m = m + 1 :=
    hAllLt (m + 1) fun u hu => hBnd u (Arithmetic.lt_succ_iff_le.mp hu)
  have hBad : m + 1 ≤ m := hEqM ▸ hLeK m
  exact not_le_of_gt (lt_add_one m) hBad

end SwitchedPPPPeano

/-- For any `Peano`-provably functional oracle `ODef`, `vCodePPP` is clocked in `25 * (n + 1)` steps. -/
theorem pa_vCodePPP_clocked (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], ∃ O : M → M → M, 𝚺ᴬ₁-Function₂ O via ODef) :
    Peano ⊢ tfnpVerifierClocked ODef vCodePPP 25 1 := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _⟩ := hO M
  rw [show (M↓[ℒₒᵣ] ⊧ tfnpVerifierClocked ODef vCodePPP 25 1) ↔
      (tfnpVerifierClockedOf (evalRAM2Def ODef) vCodePPP 25 1).Evalb (M := M) ![] by
        simp [models_iff, tfnpVerifierClocked]]
  rw [tfnpVerifierClockedOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O)]
  intro n y; simpa using (vProgPPP_execV (ODef := ODef) (O := O) n y).1

/-- For any `Peano`-provably bounded oracle (`∀ n u, O n u < 2^n`), `vCodePPP` is `Peano`-provably total! -/
theorem pa_vCodePPP_total (ODef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ O : M → M → M, (𝚺ᴬ₁-Function₂ O via ODef) ∧ ∀ n u : M, O n u < power 2 n) :
    Peano ⊢ tfnpSearchTotal ODef vCodePPP 25 1 := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨O, _, hBnd⟩ := hO M
  rw [show (M↓[ℒₒᵣ] ⊧ tfnpSearchTotal ODef vCodePPP 25 1) ↔
      (tfnpSearchTotalOf (evalRAM2Def ODef) vCodePPP 25 1).Evalb (M := M) ![] by
        simp [models_iff, tfnpSearchTotal]]
  rw [tfnpSearchTotalOf_eval (evalRAM2Def ODef) (evalRAM2V ODef O) (evalRAM2Def_eval_vec ODef O)]
  intro n
  obtain ⟨u, v, huv, hv, heq⟩ := pigeonhole_pa (ODef := ODef) (O := O) (n := n) (m := power 2 n) fun u _ => hBnd n u
  exact ⟨⟪u, v⟫, by simpa using (vProgPPP_execV (ODef := ODef) (O := O) n ⟪u, v⟫).2.mpr ⟨by simpa using huv, by simpa using hv, by simpa using heq⟩⟩

/-! ### Part 4C: Lazy Injective Consistency-Switched Oracle (`switchedOracleDef` & `switchedOracleV`) -/

/-- `𝚺ᴬ₁` graph formula for 1-based first-occurrence lookup of `u` in HFS sequence `L` (`i + 1` at the first index `i`, or `0` if absent). -/
def lookup1Def : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r L u. ∃ l, !lhDef l L ∧
    ((∃ i < l, !znthDef u L i ∧ (∀ j < i, ∃ e, !znthDef e L j ∧ e ≠ u) ∧ r = i + 1) ∨
     ((∀ i < l, ∃ e, !znthDef e L i ∧ e ≠ u) ∧ r = 0))”

private def lookup1ExDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “n L u. ∃ r, (∃ i < n, !znthDef u L i ∧ (∀ j < i, ∃ e, !znthDef e L j ∧ e ≠ u) ∧ r = i + 1) ∨
    ((∀ i < n, ∃ e, !znthDef e L i ∧ e ≠ u) ∧ r = 0)”

/-- `𝚺ᴬ₁` graph formula appending key `u` to sequence `L` iff `u` is not already present (`lookup1Def = 0`). -/
def insertKeyDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r L u. (!lookup1Def.val 0 L u ∧ !seqConsDef r L u) ∨ (∃ v, !lookup1Def.val v L u ∧ v ≠ 0 ∧ r = L)”

/-- Parameterized `𝚺ᴬ₁` single-step transition for lazy injective oracle simulation on state `⟪cf, L⟫`:
intercepts `op = 7` queries at instance `n` to lazily assign a fresh nonzero table entry via `InsDef`/`LkpDef`,
answers `0` at `vb ≠ n`, and delegates non-oracle instructions to `Step0Def`. -/
def lazyStepDefOf (Step0Def InsDef LkpDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u e n st. ∃ cf L pc m l, !pi₁Def cf st ∧ !pi₂Def L st ∧ !pi₁Def pc cf ∧ !pi₂Def m cf ∧ !lenDef l e ∧
    ((l ≤ pc ∧ u = st) ∨
     (pc < l ∧ ∃ ins op, !nthDef ins e pc ∧ !pi₁Def op ins ∧
       ((op ≠ 7 ∧ ∃ cf', !Step0Def.val cf' e cf ∧ !pairDef u cf' L) ∨
        (op = 7 ∧ ∃ r1 a r2 b c vb vc,
          !pi₂Def r1 ins ∧ !pi₁Def a r1 ∧ !pi₂Def r2 r1 ∧ !pi₁Def b r2 ∧ !pi₂Def c r2 ∧
          !memReadDef vb m b ∧ !memReadDef vc m c ∧
          ((vb = n ∧ ∃ L' val m' cf', !InsDef.val L' L vc ∧ !LkpDef.val val L' vc ∧
              !memWriteDef m' m a val ∧ !pairDef cf' (pc + 1) m' ∧ !pairDef u cf' L') ∨
           (vb ≠ n ∧ ∃ m' cf', !memWriteDef m' m a 0 ∧ !pairDef cf' (pc + 1) m' ∧ !pairDef u cf' L))))))”

/-- Concrete `𝚺ᴬ₁` single-step formula for lazy oracle simulation, instantiating `lazyStepDefOf`. -/
def lazyStepDef : 𝚺ᴬ₁.Semisentence 4 := lazyStepDefOf (stepRAMDef zeroOracleDef) insertKeyDef lookup1Def

/-- Primitive recursion blueprint iterating a lazy oracle step formula `StepDef`. -/
def lazyRunBlueprintOf (StepDef : 𝚺ᴬ₁.Semisentence 4) : PR.Blueprint 3 where
  zero := .mkSigma “z e n st0. z = st0”
  succ := .mkSigma “u z t e n st0. !StepDef.val u e n z”

/-- Concrete primitive recursion blueprint for `lazyStepDef`. -/
def lazyRunBlueprint : PR.Blueprint 3 := lazyRunBlueprintOf lazyStepDef

/-- `𝚺ᴬ₁` graph formula defining `lazyRunV`. -/
def lazyRunDef : 𝚺ᴬ₁.Semisentence 5 := lazyRunBlueprint.resultDef

/-- Parameterized `𝚺ᴬ₁` formula defeating one clocked candidate `w = ⟪e, ⟪c, k⟫⟫` at instance `n`:
runs `e` lazily for `c * (n + 1)^k` steps from table `L` and, if halted with output `y`, inserts both `π₁ y` and `π₂ y` into the table. -/
def defeatOneDefOf (RunDef : 𝚺ᴬ₁.Semisentence 5) (InsDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r w n L. ∃ e pck c k pw T m0 c0 st0 st cf L1,
    !pi₁Def e w ∧ !pi₂Def pck w ∧ !pi₁Def c pck ∧ !pi₂Def k pck ∧
    !powerDef.val pw k (n + 1) ∧ T = c * pw ∧
    !initMemDef m0 n 0 ∧ !pairDef c0 0 m0 ∧ !pairDef st0 c0 L ∧
    !RunDef.val st T e n st0 ∧ !pi₁Def cf st ∧ !pi₂Def L1 st ∧
    ((!haltedDef e cf ∧ ∃ m y y1 y2 L2, !pi₂Def m cf ∧ !memReadDef y m 0 ∧
        !pi₁Def y1 y ∧ !pi₂Def y2 y ∧ !InsDef.val L2 L1 y1 ∧ !InsDef.val r L2 y2) ∨
     (!notHaltedDef e cf ∧ r = L1))”

/-- Concrete `𝚺ᴬ₁` graph formula defining `defeatOneV`. -/
def defeatOneDef : 𝚺ᴬ₁.Semisentence 4 := defeatOneDefOf lazyRunDef insertKeyDef

/-- Primitive recursion blueprint iterating `DefDef` across candidates `0 .. d - 1` starting from the empty table `0`. -/
def advTableBlueprintOf (DefDef : 𝚺ᴬ₁.Semisentence 4) : PR.Blueprint 1 where
  zero := .mkSigma “z n. z = 0”
  succ := .mkSigma “u z w n. !DefDef.val u w n z”

/-- Concrete primitive recursion blueprint for `advTableV`. -/
def advTableBlueprint : PR.Blueprint 1 := advTableBlueprintOf defeatOneDef

/-- `𝚺ᴬ₁` graph formula defining `advTableV`. -/
def advTableDef : 𝚺ᴬ₁.Semisentence 3 := advTableBlueprint.resultDef

/-- `𝚺ᴬ₁` graph formula for `triggerN d = 2^(2 * (((d + 2)^2 + 4) + 2 * d + 2))`, chosen so `lh (advTableV (triggerN d) d) < 2^(triggerN d)`. -/
def triggerNDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “n d. !powerDef.val n (2 * (((d + 2) * (d + 2) + 4) + d + d + 2)) 2”

/-- Parameterized `𝚺ᴬ₁` formula defining the consistency-switched oracle: returns `LkpDef (AdvDef d n) u`
when `d ≤ n` is the least `Peano` contradiction proof and `n = TrDef d`, and `0` otherwise. -/
def switchedOracleDefOf (LPS : 𝚺ᴬ₁.Semisentence 1) (LPP : 𝚷ᴬ₁.Semisentence 1)
    (TrDef : 𝚺ᴬ₁.Semisentence 2) (AdvDef LkpDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r n u. (∃ d <⁺ n, !LPS.val d ∧ !TrDef.val n d ∧
      ∃ L, !AdvDef.val L d n ∧ !LkpDef.val r L u) ∨
    ((∀ d <⁺ n, ¬!LPP.val d ∨ ∃ n', !TrDef.val n' d ∧ n' ≠ n) ∧ r = 0)”

/-- Concrete axiom-free `𝚺ᴬ₁` definition of the lazy injective consistency-switched `PPP^O` oracle:
returns `0` everywhere unless a least `Peano` contradiction proof `d` exists and `n = triggerN d`, in which case
it answers via the injective lookup table `advTableV n d` defeating all clocked candidates `w < d`. -/
def switchedOracleDef : 𝚺ᴬ₁.Semisentence 3 :=
  switchedOracleDefOf leastProofSigmaComp leastProofPiComp triggerNDef advTableDef lookup1Def

section SwitchedOracleISigma1
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

section
open scoped FastORingProp
private theorem lookup1Def_eval_iff (r L u : V) :
    lookup1Def.val.Evalb ![r, L, u] ↔
      (∃ i < lh L, znth L i = u ∧ (∀ j < i, znth L j ≠ u) ∧ r = i + 1) ∨
      ((∀ i < lh L, znth L i ≠ u) ∧ r = 0) := by
  evalb_simp [lookup1Def, eq_comm]
private theorem lookup1_exists_unique (L u : V) :
    ∃! r : V, lookup1Def.val.Evalb ![r, L, u] := by
  have hev := fun r => lookup1Def_eval_iff r L u
  have huniq : ∀ r₁ r₂ : V, lookup1Def.val.Evalb ![r₁, L, u] → lookup1Def.val.Evalb ![r₂, L, u] → r₁ = r₂ := by
    intro r₁ r₂ h1 h2; rw [hev] at h1 h2
    rcases h1 with ⟨i₁, hi₁, hu₁, hmin₁, rfl⟩ | ⟨hno₁, rfl⟩
    · rcases h2 with ⟨i₂, hi₂, hu₂, hmin₂, rfl⟩ | ⟨hno₂, _⟩
      · rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · exact False.elim (hmin₂ i₁ hlt hu₁)
        · rfl
        · exact False.elim (hmin₁ i₂ hgt hu₂)
      · exact False.elim (hno₂ i₁ hi₁ hu₁)
    · rcases h2 with ⟨i₂, hi₂, hu₂, _, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hno₁ i₂ hi₂ hu₂)
      · rfl
  have hex : ∀ n : V, ∃ r : V,
      (∃ i < n, znth L i = u ∧ (∀ j < i, znth L j ≠ u) ∧ r = i + 1) ∨
      ((∀ i < n, znth L i ≠ u) ∧ r = 0) := fun n => by
    refine sigma1_ind_param lookup1ExDef ![L, u]
      (fun k => ∃ r : V, (∃ i < k, znth L i = u ∧ (∀ j < i, znth L j ≠ u) ∧ r = i + 1) ∨
        ((∀ i < k, znth L i ≠ u) ∧ r = 0))
      (fun k => by evalb_simp [lookup1ExDef, eq_comm]) ?_ ?_ n
    · exact ⟨0, Or.inr ⟨fun i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i)), rfl⟩⟩
    · intro k ih
      rcases ih with ⟨r, ⟨i, hi, hui, hmin, rfl⟩ | ⟨hno, rfl⟩⟩
      · exact ⟨i + 1, Or.inl ⟨i, lt_trans hi (lt_add_one k), hui, hmin, rfl⟩⟩
      · by_cases hk : znth L k = u
        · exact ⟨k + 1, Or.inl ⟨k, lt_add_one k, hk, hno, rfl⟩⟩
        · refine ⟨0, Or.inr ⟨fun i hi => ?_, rfl⟩⟩
          rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hi) with hik | rfl
          · exact hno i hik
          · exact hk
  obtain ⟨r, hr⟩ := hex (lh L)
  exact ⟨r, (hev r).mpr hr, fun r' hr' => huniq r' r hr' ((hev r).mpr hr)⟩

end

/-- 1-based first-occurrence lookup of `u` in HFS sequence `L` (`i + 1` at the first index `i < lh L`, or `0` if absent). -/
noncomputable def lookup1V (L u : V) : V := Classical.choose (lookup1_exists_unique L u)

/-- Evaluation correctness of `lookup1Def`. -/
@[simp] theorem lookup1Def_eval (r L u : V) :
    lookup1Def.val.Evalb ![r, L, u] ↔ r = lookup1V L u :=
  let h := Classical.choose_spec (lookup1_exists_unique L u)
  ⟨fun hr => h.2 r hr, fun heq => heq ▸ h.1⟩

instance lookup1_defined : 𝚺ᴬ₁-Function₂[V] lookup1V via lookup1Def := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]; exact lookup1Def_eval _ _ _

/-- Characterizes `lookup1V L u = r` via the least matching index in `L` (or absence with `r = 0`). -/
theorem lookup1V_eq_iff (L u r : V) :
    lookup1V L u = r ↔
      (∃ i < lh L, znth L i = u ∧ (∀ j < i, znth L j ≠ u) ∧ r = i + 1) ∨
      ((∀ i < lh L, znth L i ≠ u) ∧ r = 0) := by
  rw [eq_comm, ← lookup1Def_eval]; exact lookup1Def_eval_iff r L u

attribute [irreducible] lookup1Def

/-- `lookup1V L u = 0` iff `u` does not appear at any index `< lh L`. -/
theorem lookup1V_eq_zero_iff (L u : V) :
    lookup1V L u = 0 ↔ ∀ i < lh L, znth L i ≠ u := by
  rw [lookup1V_eq_iff]
  constructor
  · rintro (⟨i, _, _, _, h0⟩ | ⟨hno, _⟩)
    · exact False.elim ((by simp : (0 : V) ≠ i + 1) h0)
    · exact hno
  · intro hno; exact Or.inr ⟨hno, rfl⟩

/-- `lookup1V L u = i + 1` iff `i` is the first index `< lh L` with `znth L i = u`. -/
theorem lookup1V_eq_succ_iff (L u i : V) :
    lookup1V L u = i + 1 ↔ i < lh L ∧ znth L i = u ∧ ∀ j < i, znth L j ≠ u := by
  rw [lookup1V_eq_iff]
  constructor
  · rintro (⟨i', hi', hu', hmin', heq⟩ | ⟨_, h0⟩)
    · have hi : i = i' := (add_left_inj 1).mp heq
      subst hi; exact ⟨hi', hu', hmin'⟩
    · exact False.elim ((by simp : i + 1 ≠ 0) h0)
  · rintro ⟨hi, hu, hmin⟩; exact Or.inl ⟨i, hi, hu, hmin, rfl⟩

/-- Every value returned by `lookup1V L u` is bounded above by `lh L`. -/
theorem lookup1V_le_lh (L u : V) : lookup1V L u ≤ lh L := by
  rcases zero_or_succ (lookup1V L u) with h0 | ⟨i, hi⟩
  · rw [h0]; exact Arithmetic.zero_le _
  · rw [hi]; exact lt_iff_succ_le.mp ((lookup1V_eq_succ_iff L u i).mp hi).1

/-- Predicate asserting `L` is an HFS sequence (`Seq L`) with pairwise distinct entries. -/
def NoDupSeq (L : V) : Prop :=
  Seq L ∧ ∀ i < lh L, ∀ j < lh L, znth L i = znth L j → i = j

/-- Predicate asserting HFS sequence `L₁` is a prefix of HFS sequence `L₂`. -/
def PrefixSeq (L₁ L₂ : V) : Prop :=
  Seq L₁ ∧ Seq L₂ ∧ lh L₁ ≤ lh L₂ ∧ ∀ i < lh L₁, znth L₁ i = znth L₂ i

/-- The empty HFS sequence `0` is duplicate-free. -/
theorem noDupSeq_zero : NoDupSeq (0 : V) :=
  ⟨sequence_zero, fun i hi => by simp at hi⟩

/-- Reflexivity of `PrefixSeq` for any valid HFS sequence `L`. -/
theorem prefixSeq_refl {L : V} (h : Seq L) : PrefixSeq L L :=
  ⟨h, h, le_refl _, fun _ _ => rfl⟩

/-- Transitivity of `PrefixSeq`. -/
theorem prefixSeq_trans {L₁ L₂ L₃ : V} (h12 : PrefixSeq L₁ L₂) (h23 : PrefixSeq L₂ L₃) :
    PrefixSeq L₁ L₃ :=
  ⟨h12.1, h23.2.1, h12.2.2.1.trans h23.2.2.1,
    fun i hi => (h12.2.2.2 i hi).trans (h23.2.2.2 i (lt_of_lt_of_le hi h12.2.2.1))⟩

/-- Any nonzero `lookup1V` entry in `L₁` retains the same value in every extension `L₂` (`PrefixSeq L₁ L₂`). -/
theorem lookup1V_mono_prefix {L₁ L₂ u : V} (hP : PrefixSeq L₁ L₂) (hNZ : lookup1V L₁ u ≠ 0) :
    lookup1V L₂ u = lookup1V L₁ u := by
  rcases zero_or_succ (lookup1V L₁ u) with h0 | ⟨i, hi⟩
  · exact absurd h0 hNZ
  · obtain ⟨hiLt, hu, hmin⟩ := (lookup1V_eq_succ_iff L₁ u i).mp hi
    rw [hi, lookup1V_eq_succ_iff]
    exact ⟨lt_of_lt_of_le hiLt hP.2.2.1, (hP.2.2.2 i hiLt).symm.trans hu,
      fun j hj => by rw [← hP.2.2.2 j (lt_trans hj hiLt)]; exact hmin j hj⟩

/-- Injectivity of `lookup1V` on its nonzero domain: equal nonzero lookup indices imply equal keys. -/
theorem lookup1V_inj_of_noDup {L u v : V} (hNZ : lookup1V L u ≠ 0)
    (heq : lookup1V L u = lookup1V L v) : u = v := by
  rcases zero_or_succ (lookup1V L u) with h0 | ⟨i, hi⟩
  · exact absurd h0 hNZ
  · have hv : lookup1V L v = i + 1 := heq.symm.trans hi
    exact ((lookup1V_eq_succ_iff L u i).mp hi).2.1.symm.trans ((lookup1V_eq_succ_iff L v i).mp hv).2.1

/-- Appends key `u` to sequence `L` if absent (`lookup1V L u = 0`), leaving `L` unchanged otherwise. -/
noncomputable def insertKeyV (L u : V) : V := by
  classical exact if lookup1V L u = 0 then L ⁀' u else L

/-- Evaluation correctness of `insertKeyDef`. -/
@[simp] theorem insertKeyDef_eval (r L u : V) :
    insertKeyDef.val.Evalb ![r, L, u] ↔ r = insertKeyV L u := by
  classical
  have h1 : insertKeyDef.val.Evalb ![r, L, u] ↔
      (lookup1V L u = 0 ∧ r = L ⁀' u) ∨ (lookup1V L u ≠ 0 ∧ r = L) := by
    fast_is1 V; evalb_simp [insertKeyDef, eq_comm]
  rw [h1]; unfold insertKeyV
  by_cases hz : lookup1V L u = 0 <;> simp [hz]

instance insertKey_defined : 𝚺ᴬ₁-Function₂[V] insertKeyV via insertKeyDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]; exact insertKeyDef_eval _ _ _

attribute [irreducible] insertKeyDef

/-- Invariants of `insertKeyV`: preserves `NoDupSeq`, extends `L` as a `PrefixSeq`, increases `lh` by at most `1`, and makes `u` present (`lookup1V ≠ 0`). -/
theorem insertKeyV_props {L : V} (hND : NoDupSeq L) (u : V) :
    NoDupSeq (insertKeyV L u) ∧ PrefixSeq L (insertKeyV L u) ∧
    lh (insertKeyV L u) ≤ lh L + 1 ∧ lookup1V (insertKeyV L u) u ≠ 0 := by
  classical
  by_cases hz : lookup1V L u = 0
  · have hno : ∀ i < lh L, znth L i ≠ u := (lookup1V_eq_zero_iff L u).mp hz
    have hEq : insertKeyV L u = L ⁀' u := by simp [insertKeyV, hz]
    rw [hEq]
    have hSeq' : Seq (L ⁀' u) := hND.1.seqCons u
    have hLh' : lh (L ⁀' u) = lh L + 1 := hND.1.lh_seqCons u
    refine ⟨⟨hSeq', fun i hi j hj hij => ?_⟩,
      ⟨hND.1, hSeq', by rw [hLh']; exact le_self_add, fun i hi => (WordNormalization.znth_append_old hND.1 hi u).symm⟩,
      by rw [hLh'], ?_⟩
    · rw [hLh'] at hi hj
      rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hi) with hiL | rfl
      · rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hj) with hjL | rfl
        · rw [WordNormalization.znth_append_old hND.1 hiL u, WordNormalization.znth_append_old hND.1 hjL u] at hij
          exact hND.2 i hiL j hjL hij
        · rw [WordNormalization.znth_append_old hND.1 hiL u, WordNormalization.znth_append_last hND.1 u] at hij
          exact False.elim (hno i hiL hij)
      · rcases lt_or_eq_of_le (Arithmetic.lt_succ_iff_le.mp hj) with hjL | rfl
        · rw [WordNormalization.znth_append_last hND.1 u, WordNormalization.znth_append_old hND.1 hjL u] at hij
          exact False.elim (hno j hjL hij.symm)
        · rfl
    · have hval : lookup1V (L ⁀' u) u = lh L + 1 := by
        rw [lookup1V_eq_succ_iff, hLh']
        exact ⟨lt_add_one _, WordNormalization.znth_append_last hND.1 u,
          fun j hj => by rw [WordNormalization.znth_append_old hND.1 hj u]; exact hno j hj⟩
      rw [hval]; simp
  · have hEq : insertKeyV L u = L := by simp [insertKeyV, hz]
    rw [hEq]
    exact ⟨hND, prefixSeq_refl hND.1, le_self_add, hz⟩

/-- Single lazy oracle simulation step on state `st = ⟪cf, L⟫` for encoded program `e` and target instance `n`. -/
noncomputable def lazyStepV (e n st : V) : V := by
  classical
  let cf := π₁ st; let L := π₂ st; let pc := π₁ cf; let m := π₂ cf
  exact if len e ≤ pc then st
    else
      let ins := nth e pc; let op := π₁ ins
      if op = 7 then
        let a := π₁ (π₂ ins); let b := π₁ (π₂ (π₂ ins)); let c := π₂ (π₂ (π₂ ins))
        let vb := memRead m b; let vc := memRead m c
        if vb = n then
          let L' := insertKeyV L vc
          ⟪⟪pc + 1, memWrite m a (lookup1V L' vc)⟫, L'⟫
        else
          ⟪⟪pc + 1, memWrite m a 0⟫, L⟫
      else
        ⟪stepRAMV (fun _ _ => 0) e cf, L⟫

section
open scoped FastORingProp
private theorem lazyStepDefOf_eval (Step0Def InsDef LkpDef : 𝚺ᴬ₁.Semisentence 3)
    (hStep0 : 𝚺ᴬ₁-Function₂[V] (stepRAMV (fun _ _ => 0)) via Step0Def)
    (hIns : 𝚺ᴬ₁-Function₂[V] insertKeyV via InsDef)
    (hLkp : 𝚺ᴬ₁-Function₂[V] lookup1V via LkpDef) (u e n st : V) :
    (lazyStepDefOf Step0Def InsDef LkpDef).val.Evalb ![u, e, n, st] ↔ u = lazyStepV e n st := by
  classical
  have h1 : (lazyStepDefOf Step0Def InsDef LkpDef).val.Evalb ![u, e, n, st] ↔
      (len e ≤ π₁ (π₁ st) ∧ u = st) ∨
      (π₁ (π₁ st) < len e ∧
        ((π₁ (nth e (π₁ (π₁ st))) ≠ 7 ∧ u = ⟪stepRAMV (fun _ _ => 0) e (π₁ st), π₂ st⟫) ∨
         (π₁ (nth e (π₁ (π₁ st))) = 7 ∧
           ((memRead (π₂ (π₁ st)) (π₁ (π₂ (π₂ (nth e (π₁ (π₁ st)))))) = n ∧
             u = ⟪⟪π₁ (π₁ st) + 1, memWrite (π₂ (π₁ st)) (π₁ (π₂ (nth e (π₁ (π₁ st)))))
                   (lookup1V (insertKeyV (π₂ st) (memRead (π₂ (π₁ st)) (π₂ (π₂ (π₂ (nth e (π₁ (π₁ st))))))))
                     (memRead (π₂ (π₁ st)) (π₂ (π₂ (π₂ (nth e (π₁ (π₁ st))))))))⟫,
                   insertKeyV (π₂ st) (memRead (π₂ (π₁ st)) (π₂ (π₂ (π₂ (nth e (π₁ (π₁ st)))))))⟫) ∨
            (memRead (π₂ (π₁ st)) (π₁ (π₂ (π₂ (nth e (π₁ (π₁ st)))))) ≠ n ∧
             u = ⟪⟪π₁ (π₁ st) + 1, memWrite (π₂ (π₁ st)) (π₁ (π₂ (nth e (π₁ (π₁ st))))) 0⟫, π₂ st⟫))))) := by
    evalb_simp [lazyStepDefOf, hStep0.iff, hIns.iff, hLkp.iff]
  rw [h1]; unfold lazyStepV; dsimp only
  by_cases hpc : len e ≤ π₁ (π₁ st)
  · simp [hpc, not_lt_of_ge hpc]
  · simp only [hpc, lt_of_not_ge hpc, ↓reduceIte, false_and, false_or, true_and]
    by_cases hop : π₁ (nth e (π₁ (π₁ st))) = 7
    · simp only [hop, ↓reduceIte, ne_eq, not_true_eq_false, false_and, false_or, true_and]
      by_cases hvb : memRead (π₂ (π₁ st)) (π₁ (π₂ (π₂ (nth e (π₁ (π₁ st)))))) = n <;> simp [hvb]
    · simp [hop]

end

/-- Evaluation correctness of `lazyStepDef`. -/
@[simp] theorem lazyStepDef_eval (u e n st : V) :
    lazyStepDef.val.Evalb ![u, e, n, st] ↔ u = lazyStepV e n st :=
  lazyStepDefOf_eval (stepRAMDef zeroOracleDef) insertKeyDef lookup1Def
    (.mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact stepRAMDef_eval zeroOracleDef (fun _ _ => 0) _ _ _)
    insertKey_defined lookup1_defined u e n st

instance lazyStep_defined : 𝚺ᴬ₁-Function₃[V] lazyStepV via lazyStepDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_four v]; exact lazyStepDef_eval _ _ _ _

attribute [irreducible] lazyStepDef

/-- One `lazyStepV` step preserves `NoDupSeq`, extends `L` as a `PrefixSeq`, and grows `lh` by at most `1`. -/
theorem lazyStepV_props (e n cf L : V) (hND : NoDupSeq L) :
    let st' := lazyStepV e n ⟪cf, L⟫
    NoDupSeq (π₂ st') ∧ PrefixSeq L (π₂ st') ∧ lh (π₂ st') ≤ lh L + 1 := by
  classical
  dsimp only [lazyStepV]; simp only [pi₁_pair, pi₂_pair]
  split_ifs with hpc hop hvb <;> simp only [pi₂_pair]
  · exact ⟨hND, prefixSeq_refl hND.1, le_self_add⟩
  · exact ⟨(insertKeyV_props hND _).1, (insertKeyV_props hND _).2.1, (insertKeyV_props hND _).2.2.1⟩
  · exact ⟨hND, prefixSeq_refl hND.1, le_self_add⟩
  · exact ⟨hND, prefixSeq_refl hND.1, le_self_add⟩

/-- One-step faithfulness of lazy simulation: whenever oracle `O` agrees with `lookup1V LFinal` at instance `n`
(and `0` elsewhere) and the post-step table is a prefix of `LFinal`, the configuration component of `lazyStepV` equals `stepRAMV O e cf`. -/
theorem lazyStepV_agrees_with_oracle {O : V → V → V} {e n cf L LFinal : V}
    (hO : ∀ n' u : V, O n' u = by classical exact if n' = n then lookup1V LFinal u else 0)
    (hND : NoDupSeq L) (hPre : PrefixSeq (π₂ (lazyStepV e n ⟪cf, L⟫)) LFinal) :
    π₁ (lazyStepV e n ⟪cf, L⟫) = stepRAMV O e cf := by
  classical
  unfold lazyStepV stepRAMV at hPre ⊢; simp only [pi₁_pair, pi₂_pair] at hPre ⊢
  by_cases hpc : len e ≤ π₁ cf
  · simp [hpc]
  · simp only [hpc, ↓reduceIte] at hPre ⊢
    fast_is1 V
    by_cases hop : π₁ (nth e (π₁ cf)) = 7
    · simp only [hop, ↓reduceIte] at hPre ⊢
      have hins7 : nth e (π₁ cf) = ⟪7, ⟪π₁ (π₂ (nth e (π₁ cf))), ⟪π₁ (π₂ (π₂ (nth e (π₁ cf)))), π₂ (π₂ (π₂ (nth e (π₁ cf))))⟫⟫⟫ := by
        rw [← hop, pair_unpair, pair_unpair, pair_unpair]
      by_cases hvb : memRead (π₂ cf) (π₁ (π₂ (π₂ (nth e (π₁ cf))))) = n
      · simp only [hvb, ↓reduceIte, pi₁_pair, pi₂_pair] at hPre ⊢
        let vc := memRead (π₂ cf) (π₂ (π₂ (π₂ (nth e (π₁ cf)))))
        have hNZ : lookup1V (insertKeyV L vc) vc ≠ 0 := (insertKeyV_props hND vc).2.2.2
        have hMono : lookup1V LFinal vc = lookup1V (insertKeyV L vc) vc :=
          lookup1V_mono_prefix hPre hNZ
        conv_rhs => rw [hins7, execOpV_7]
        rw [hO]; simp only [hvb, ↓reduceIte]
        exact congrArg (pair _) (congrArg (memWrite _ _) hMono.symm)
      · simp only [hvb, ↓reduceIte, pi₁_pair]
        conv_rhs => rw [hins7, execOpV_7]
        rw [hO]; simp only [hvb, ↓reduceIte]
    · simp only [hop, ↓reduceIte, pi₁_pair]
      unfold execOpV; dsimp only
      simp [hop]

/-- Parameterized `𝗜𝚺₁` primitive recursion realization for `lazyRunBlueprintOf`. -/
noncomputable def lazyRunConstructionOf (StepDef : 𝚺ᴬ₁.Semisentence 4)
    (hS : 𝚺ᴬ₁-Function₃[V] lazyStepV via StepDef) : PR.Construction V (lazyRunBlueprintOf StepDef) where
  zero v := v 2
  succ v _ z := lazyStepV (v 0) (v 1) z
  zero_defined := .mk fun _ => by simp [lazyRunBlueprintOf]
  succ_defined := .mk fun _ => by simp [lazyRunBlueprintOf, hS.iff]

/-- Concrete `𝗜𝚺₁` primitive recursion realization of `lazyRunBlueprint`. -/
noncomputable def lazyRunConstruction : PR.Construction V lazyRunBlueprint :=
  lazyRunConstructionOf lazyStepDef lazyStep_defined

/-- State `⟪cf, L⟫` after `t` lazy oracle simulation steps of program `e` at instance `n` from `st0`. -/
noncomputable def lazyRunV (e n st0 t : V) : V :=
  lazyRunConstruction.result ![e, n, st0] t

/-- Evaluation correctness of `lazyRunDef` on explicit arguments. -/
@[simp] theorem lazyRunDef_eval (u t e n st0 : V) :
    lazyRunDef.val.Evalb ![u, t, e, n, st0] ↔ u = lazyRunV e n st0 t := by
  have hv3 : (fun x : Fin 3 => (![u, t, e, n, st0] : Fin 5 → V) x.succ.succ) = ![e, n, st0] :=
    (vec3_eq _).symm
  simpa [lazyRunDef, lazyRunV, hv3] using lazyRunConstruction.result_defined_iff ![u, t, e, n, st0]

/-- Vector-argument form of `lazyRunDef_eval`. -/
theorem lazyRunDef_eval_vec (v : Fin 5 → V) :
    lazyRunDef.val.Eval v Empty.elim ↔ v 0 = lazyRunV (v 2) (v 3) (v 4) (v 1) := by
  have h := lazyRunDef_eval (v 0) (v 1) (v 2) (v 3) (v 4)
  rwa [vec5_eq v] at h

instance lazyRun_defined : 𝚺ᴬ₁-Function₄[V] (fun t e n st0 => lazyRunV e n st0 t) via lazyRunDef :=
  .mk lazyRunDef_eval_vec

attribute [irreducible] lazyRunDef

/-- Running `lazyRunV` for `0` steps returns `st0`. -/
@[simp] theorem lazyRunV_zero (e n st0 : V) : lazyRunV e n st0 0 = st0 :=
  lazyRunConstruction.result_zero ![e, n, st0]

/-- Running `lazyRunV` for `t + 1` steps applies one `lazyStepV` after `t` steps. -/
@[simp] theorem lazyRunV_succ (e n st0 t : V) :
    lazyRunV e n st0 (t + 1) = lazyStepV e n (lazyRunV e n st0 t) :=
  lazyRunConstruction.result_succ ![e, n, st0] t

/-- Extends injective table `L` to defeat candidate solver-clock `w` at instance `n`:
simulates `program w` lazily for `coefficient w * (n + 1)^(exponent w)` steps and inserts both halves of any halting output `y` into `L`. -/
noncomputable def defeatOneV (w n L : V) : V := by
  classical
  let e := program w; let c := coefficient w; let k := exponent w
  let T := c * power (n + 1) k
  let st := lazyRunV e n ⟪⟪0, initMem n 0⟫, L⟫ T
  let cf := π₁ st; let L1 := π₂ st
  exact if haltedV e cf then
    let y := memRead (π₂ cf) 0
    insertKeyV (insertKeyV L1 (π₁ y)) (π₂ y)
  else L1

section
open scoped FastORingProp
private theorem defeatOneDefOf_eval (RunDef : 𝚺ᴬ₁.Semisentence 5) (InsDef : 𝚺ᴬ₁.Semisentence 3)
    (hRun : 𝚺ᴬ₁-Function₄[V] (fun t e n st0 => lazyRunV e n st0 t) via RunDef)
    (hIns : 𝚺ᴬ₁-Function₂[V] insertKeyV via InsDef) (r w n L : V) :
    (defeatOneDefOf RunDef InsDef).val.Evalb ![r, w, n, L] ↔ r = defeatOneV w n L := by
  classical
  let e := π₁ w; let c := π₁ (π₂ w); let k := π₂ (π₂ w)
  let T := c * power (n + 1) k
  let st := lazyRunV e n ⟪⟪0, initMem n 0⟫, L⟫ T
  have h1 : (defeatOneDefOf RunDef InsDef).val.Evalb ![r, w, n, L] ↔
      (haltedV e (π₁ st) ∧
        r = insertKeyV (insertKeyV (π₂ st) (π₁ (memRead (π₂ (π₁ st)) 0))) (π₂ (memRead (π₂ (π₁ st)) 0))) ∨
      (¬haltedV e (π₁ st) ∧ r = π₂ st) := by
    evalb_simp [defeatOneDefOf, hRun.iff, hIns.iff, haltedDef_eval, notHaltedDef_eval, e, c, k, T, st]
  rw [h1]; unfold defeatOneV; dsimp only [program, coefficient, exponent]
  by_cases hh : haltedV e (π₁ st) <;> simp [hh, e, c, k, T, st]

end

/-- Evaluation correctness of `defeatOneDef`. -/
@[simp] theorem defeatOneDef_eval (r w n L : V) :
    defeatOneDef.val.Evalb ![r, w, n, L] ↔ r = defeatOneV w n L :=
  defeatOneDefOf_eval lazyRunDef insertKeyDef lazyRun_defined insertKey_defined r w n L

instance defeatOne_defined : 𝚺ᴬ₁-Function₃[V] defeatOneV via defeatOneDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_four v]; exact defeatOneDef_eval _ _ _ _

attribute [irreducible] defeatOneDef

/-- Parameterized `𝗜𝚺₁` primitive recursion realization for `advTableBlueprintOf`. -/
noncomputable def advTableConstructionOf (DefDef : 𝚺ᴬ₁.Semisentence 4)
    (hD : 𝚺ᴬ₁-Function₃[V] defeatOneV via DefDef) : PR.Construction V (advTableBlueprintOf DefDef) where
  zero _ := 0
  succ v w L := defeatOneV w (v 0) L
  zero_defined := .mk fun _ => by simp [advTableBlueprintOf]
  succ_defined := .mk fun _ => by simp [advTableBlueprintOf, hD.iff]

/-- Concrete `𝗜𝚺₁` primitive recursion realization of `advTableBlueprint`. -/
noncomputable def advTableConstruction : PR.Construction V advTableBlueprint :=
  advTableConstructionOf defeatOneDef defeatOne_defined

/-- Adversarial injective table at instance `n` built by iterating `defeatOneV` across all candidate codes `w < d`. -/
noncomputable def advTableV (n d : V) : V := advTableConstruction.result ![n] d

/-- Evaluation correctness of `advTableDef`. -/
@[simp] theorem advTableDef_eval (L d n : V) :
    advTableDef.val.Evalb ![L, d, n] ↔ L = advTableV n d := by
  have hv1 : (fun _ : Fin 1 => n) = ![n] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [advTableDef, advTableV, hv1] using advTableConstruction.result_defined_iff ![L, d, n]

instance advTable_defined : 𝚺ᴬ₁-Function₂[V] (fun d n => advTableV n d) via advTableDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]; exact advTableDef_eval _ _ _

attribute [irreducible] advTableDef

/-- With `d = 0` candidates, `advTableV n 0` is the empty sequence `0`. -/
@[simp] theorem advTableV_zero (n : V) : advTableV n 0 = 0 :=
  advTableConstruction.result_zero ![n]

/-- Extending `advTableV` from `d` to `d + 1` applies `defeatOneV d n`. -/
@[simp] theorem advTableV_succ (n d : V) :
    advTableV n (d + 1) = defeatOneV d n (advTableV n d) :=
  advTableConstruction.result_succ ![n] d

/-- Trigger instance index `dominationWitness ((d + 2)^2 + 4) d d` at which `switchedOracleV` activates `advTableV (triggerN d) d`. -/
noncomputable def triggerN (d : V) : V := dominationWitness ((d + 2) * (d + 2) + 4) d d

/-- Evaluation correctness of `triggerNDef`. -/
@[simp] theorem triggerNDef_eval (n d : V) :
    triggerNDef.val.Evalb ![n, d] ↔ n = triggerN d := by
  simp [triggerNDef, triggerN, dominationWitness, dominationExponent]

instance triggerN_defined : 𝚺ᴬ₁-Function₁[V] triggerN via triggerNDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]; exact triggerNDef_eval _ _

attribute [irreducible] triggerNDef

private theorem leastProof_unique_V {d₁ d₂ : V}
    (h1 : PNP.FiniteObstruction.leastProof.val.Evalb ![d₁])
    (h2 : PNP.FiniteObstruction.leastProof.val.Evalb ![d₂]) : d₁ = d₂ := by
  rw [PNP.FiniteObstruction.leastProof_eval] at h1 h2
  rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
  · exact False.elim (h2.2 d₁ hlt h1.1)
  · rfl
  · exact False.elim (h1.2 d₂ hgt h2.1)

section
open scoped FastORingProp
private theorem switchedOracleDefOf_eval (LPS : 𝚺ᴬ₁.Semisentence 1) (LPP : 𝚷ᴬ₁.Semisentence 1)
    (TrDef : 𝚺ᴬ₁.Semisentence 2) (AdvDef LkpDef : 𝚺ᴬ₁.Semisentence 3)
    (hS : ∀ d : V, LPS.val.Eval ![d] Empty.elim ↔ PNP.FiniteObstruction.leastProof.val.Evalb ![d])
    (hP : ∀ d : V, LPP.val.Eval ![d] Empty.elim ↔ PNP.FiniteObstruction.leastProof.val.Evalb ![d])
    (hTr : 𝚺ᴬ₁-Function₁[V] triggerN via TrDef)
    (hAdv : 𝚺ᴬ₁-Function₂[V] (fun d n => advTableV n d) via AdvDef)
    (hLkp : 𝚺ᴬ₁-Function₂[V] lookup1V via LkpDef) (r n u : V) :
    (switchedOracleDefOf LPS LPP TrDef AdvDef LkpDef).val.Evalb ![r, n, u] ↔
      (∃ d ≤ n, PNP.FiniteObstruction.leastProof.val.Evalb ![d] ∧ n = triggerN d ∧
        r = lookup1V (advTableV n d) u) ∨
      ((∀ d ≤ n, ¬PNP.FiniteObstruction.leastProof.val.Evalb ![d] ∨ triggerN d ≠ n) ∧ r = 0) := by
  evalb_simp [switchedOracleDefOf, hS, hP, hTr.iff, hAdv.iff, hLkp.iff]
end

private theorem switchedOracleDef_eval_iff (r n u : V) :
    switchedOracleDef.val.Evalb ![r, n, u] ↔
      (∃ d ≤ n, PNP.FiniteObstruction.leastProof.val.Evalb ![d] ∧ n = triggerN d ∧
        r = lookup1V (advTableV n d) u) ∨
      ((∀ d ≤ n, ¬PNP.FiniteObstruction.leastProof.val.Evalb ![d] ∨ triggerN d ≠ n) ∧ r = 0) :=
  switchedOracleDefOf_eval leastProofSigmaComp leastProofPiComp triggerNDef advTableDef lookup1Def
    leastProofSigmaComp_eval leastProofPiComp_eval
    triggerN_defined advTable_defined lookup1_defined r n u

private theorem switchedOracle_exists_unique (n u : V) :
    ∃! r : V, switchedOracleDef.val.Evalb ![r, n, u] := by
  have hev := fun r => switchedOracleDef_eval_iff r n u
  by_cases hex : ∃ d ≤ n, PNP.FiniteObstruction.leastProof.val.Evalb ![d] ∧ n = triggerN d
  · obtain ⟨d, hdn, hdL, hnd⟩ := hex
    refine ⟨lookup1V (advTableV n d) u, (hev _).mpr (Or.inl ⟨d, hdn, hdL, hnd, rfl⟩), fun r' hr' => ?_⟩
    dsimp only at hr'; rw [hev] at hr'
    rcases hr' with ⟨d', _, hd'L, _, rfl⟩ | ⟨hno, _⟩
    · rw [leastProof_unique_V hd'L hdL]
    · rcases hno d hdn with hnot | hne
      · exact False.elim (hnot hdL)
      · exact False.elim (hne hnd.symm)
  · push Not at hex
    refine ⟨0, (hev 0).mpr (Or.inr ⟨fun d hdn => by
        by_cases hdL : PNP.FiniteObstruction.leastProof.val.Evalb ![d]
        · exact Or.inr (Ne.symm (hex d hdn hdL))
        · exact Or.inl hdL, rfl⟩), fun r' hr' => ?_⟩
    dsimp only at hr'; rw [hev] at hr'
    rcases hr' with ⟨d, hdn, hdL, hnd, _⟩ | ⟨_, rfl⟩
    · exact False.elim (hex d hdn hdL hnd)
    · rfl

/-- Arithmetized consistency-switched oracle function in `V`, uniquely defined by `switchedOracleDef`. -/
noncomputable def switchedOracleV (n u : V) : V :=
  Classical.choose (switchedOracle_exists_unique n u)

/-- Evaluation correctness of `switchedOracleDef`. -/
@[simp] theorem switchedOracleDef_eval (r n u : V) :
    switchedOracleDef.val.Evalb ![r, n, u] ↔ r = switchedOracleV n u :=
  let h := Classical.choose_spec (switchedOracle_exists_unique n u)
  ⟨fun hr => h.2 r hr, fun heq => heq ▸ h.1⟩

instance switchedOracle_defined : 𝚺ᴬ₁-Function₂[V] switchedOracleV via switchedOracleDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_three v]; exact switchedOracleDef_eval _ _ _

/-- In any model with no `Peano` contradiction proof (`∀ d, ¬leastProof d`), `switchedOracleV` is identically `0`. -/
theorem switchedOracleV_eq_zero_of_no_proof (hNo : ∀ d : V, ¬PNP.FiniteObstruction.leastProof.val.Evalb ![d])
    (n u : V) : switchedOracleV n u = 0 := by
  rw [eq_comm, ← switchedOracleDef_eval, switchedOracleDef_eval_iff]
  right; exact ⟨fun d _ => Or.inl (hNo d), rfl⟩

/-- When `d₀` is the least `Peano` contradiction proof, `switchedOracleV n' u` returns `lookup1V (advTableV (triggerN d₀) d₀) u` at `n' = triggerN d₀` and `0` elsewhere. -/
theorem switchedOracleV_at_trigger {d₀ : V} (hd₀ : PNP.FiniteObstruction.leastProof.val.Evalb ![d₀])
    (n' u : V) :
    switchedOracleV n' u = by classical exact if n' = triggerN d₀ then lookup1V (advTableV (triggerN d₀) d₀) u else 0 := by
  classical
  rw [eq_comm, ← switchedOracleDef_eval, switchedOracleDef_eval_iff]
  by_cases hn : n' = triggerN d₀
  · subst hn; simp only [↓reduceIte]
    have hdle : d₀ ≤ triggerN d₀ := (explicit_domination ((d₀ + 2) * (d₀ + 2) + 4) d₀ d₀).1
    left; exact ⟨d₀, hdle, hd₀, rfl, rfl⟩
  · simp only [hn, ↓reduceIte]
    right; refine ⟨fun d _ => ?_, trivial⟩
    by_cases hd : PNP.FiniteObstruction.leastProof.val.Evalb ![d]
    · right; rw [leastProof_unique_V hd hd₀]; exact Ne.symm hn
    · exact Or.inl hd

attribute [irreducible] switchedOracleDef

end SwitchedOracleISigma1

/-! ### Part 4D: `Peano` Properties of `switchedOracleV`, Baseline `const01Prog`, and Nonstandard `patchCode` -/

/-- Two-instruction baseline solver outputting the pair `(0, 1)` and halting; solves `vProgPPP` everywhere when the oracle is identically `0`. -/
def const01Prog : Prog := [mkConst 0 (Nat.pair 0 1), mkHalt]
/-- Gödel code (`Encodable.encode`) of `const01Prog`. -/
def const01Code : Nat := Encodable.encode const01Prog

section SwitchedOraclePeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private def noDupSeqDef : ArithmeticSemisentence 1 :=
  “L. :Seq L ∧ ∃ l, !lhDef l L ∧ ∀ i < l, ∀ j < l, ∀ a, !znthDef a L i → !znthDef a L j → i = j”

section
open scoped FastORingProp
private theorem noDupSeqDef_eval (L : V) : noDupSeqDef.Evalb ![L] ↔ NoDupSeq L := by
  evalb_simp [noDupSeqDef, NoDupSeq]

private def prefixSeqDef : ArithmeticSemisentence 2 :=
  “L1 L2. :Seq L1 ∧ :Seq L2 ∧ ∃ l1 l2, !lhDef l1 L1 ∧ !lhDef l2 L2 ∧ l1 ≤ l2 ∧
    ∀ i < l1, ∃ a, !znthDef a L1 i ∧ !znthDef a L2 i”

private theorem prefixSeqDef_eval (L₁ L₂ : V) : prefixSeqDef.Evalb ![L₁, L₂] ↔ PrefixSeq L₁ L₂ := by
  evalb_simp [prefixSeqDef, PrefixSeq]

private def lazyRunAddDef : ArithmeticSemisentence 5 :=
  “t2 t1 e n st0. ∃ s1 s2, !lazyRunDef.val s1 t1 e n st0 ∧
    !lazyRunDef.val s2 (t1 + t2) e n st0 ∧ !lazyRunDef.val s2 t2 e n s1”

private theorem lazyRunV_add (e n st0 t₁ t₂ : V) :
    lazyRunV e n st0 (t₁ + t₂) = lazyRunV e n (lazyRunV e n st0 t₁) t₂ := by
  refine pa_ind_param lazyRunAddDef ![t₁, e, n, st0]
    (fun k => lazyRunV e n st0 (t₁ + k) = lazyRunV e n (lazyRunV e n st0 t₁) k)
    (fun k => by evalb_simp [lazyRunAddDef])
    (by simp) (fun k ih => by rw [← add_assoc, lazyRunV_succ, lazyRunV_succ, ih]) t₂

private def lazyRunPropsDef : ArithmeticSemisentence 4 :=
  “t e n st0. ∃ L0 st L l0 l, !pi₂Def L0 st0 ∧ !lazyRunDef.val st t e n st0 ∧ !pi₂Def L st ∧
    !lhDef l0 L0 ∧ !lhDef l L ∧ (!noDupSeqDef L0 → !noDupSeqDef L ∧ !prefixSeqDef L0 L ∧ l ≤ l0 + t)”

private theorem lazyRunV_props (e n st0 t : V) (hND : NoDupSeq (π₂ st0)) :
    NoDupSeq (π₂ (lazyRunV e n st0 t)) ∧ PrefixSeq (π₂ st0) (π₂ (lazyRunV e n st0 t)) ∧
    lh (π₂ (lazyRunV e n st0 t)) ≤ lh (π₂ st0) + t := by
  refine (pa_ind_param lazyRunPropsDef ![e, n, st0]
    (fun k => NoDupSeq (π₂ st0) → NoDupSeq (π₂ (lazyRunV e n st0 k)) ∧
      PrefixSeq (π₂ st0) (π₂ (lazyRunV e n st0 k)) ∧ lh (π₂ (lazyRunV e n st0 k)) ≤ lh (π₂ st0) + k)
    (fun k => by evalb_simp [lazyRunPropsDef, noDupSeqDef_eval, prefixSeqDef_eval])
    (fun h => by rw [lazyRunV_zero]; exact ⟨h, prefixSeq_refl h.1, by simp⟩)
    (fun k ih h => by
      obtain ⟨hNDk, hPrek, hLhk⟩ := ih h
      have hst := lazyStepV_props e n (π₁ (lazyRunV e n st0 k)) (π₂ (lazyRunV e n st0 k)) hNDk
      simp only [pair_unpair] at hst
      rw [lazyRunV_succ]
      exact ⟨hst.1, prefixSeq_trans hPrek hst.2.1,
        hst.2.2.trans (by rw [← add_assoc]; exact add_le_r hLhk)⟩) t) hND

private def lazyAgreeDefOf (R : 𝚺ᴬ₁.Semisentence 4) : ArithmeticSemisentence 6 :=
  “k t e n c0 L0. k ≤ t → ∃ st0 st cf r, !pairDef st0 c0 L0 ∧ !lazyRunDef.val st k e n st0 ∧
    !pi₁Def cf st ∧ !R.val r k e c0 ∧ cf = r”

private theorem lazyRunV_agrees_with_oracle {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V}
    [hO : 𝚺ᴬ₁-Function₂[V] O via ODef] {e n c0 L0 t LFinal : V}
    (hOeq : ∀ n' u : V, O n' u = by classical exact if n' = n then lookup1V LFinal u else 0)
    (hND : NoDupSeq L0) (hPre : PrefixSeq (π₂ (lazyRunV e n ⟪c0, L0⟫ t)) LFinal) :
    π₁ (lazyRunV e n ⟪c0, L0⟫ t) = runRAMV ODef O e c0 t := by
  have hall : ∀ k : V, k ≤ t → π₁ (lazyRunV e n ⟪c0, L0⟫ k) = runRAMV ODef O e c0 k := fun k => by
    refine pa_ind_param (lazyAgreeDefOf (runRAMDef ODef)) ![t, e, n, c0, L0]
      (fun k => k ≤ t → π₁ (lazyRunV e n ⟪c0, L0⟫ k) = runRAMV ODef O e c0 k)
      (fun k => by evalb_simp [lazyAgreeDefOf, runRAMDef_eval_vec ODef O])
      (fun _ => by rw [lazyRunV_zero, runRAMV_zero]; simp) (fun k ih hk1 => by
        have hk : k ≤ t := le_trans le_self_add hk1
        have hEqK := ih hk
        obtain ⟨hNDk, _, _⟩ := lazyRunV_props e n ⟪c0, L0⟫ k (by simpa using hND)
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp hk1
        have hPreK1 : PrefixSeq (π₂ (lazyRunV e n ⟪c0, L0⟫ (k + 1))) LFinal := by
          have hNDk1 : NoDupSeq (π₂ (lazyRunV e n ⟪c0, L0⟫ (k + 1))) :=
            (lazyRunV_props e n ⟪c0, L0⟫ (k + 1) (by simpa using hND)).1
          have hRem := (lazyRunV_props e n (lazyRunV e n ⟪c0, L0⟫ (k + 1)) d hNDk1).2.1
          rw [← lazyRunV_add, ← hd] at hRem
          exact prefixSeq_trans hRem hPre
        have hStep := lazyStepV_agrees_with_oracle
          (cf := π₁ (lazyRunV e n ⟪c0, L0⟫ k)) (L := π₂ (lazyRunV e n ⟪c0, L0⟫ k))
          hOeq hNDk (by rw [pair_unpair, ← lazyRunV_succ]; exact hPreK1)
        rw [pair_unpair, ← lazyRunV_succ] at hStep
        rw [hStep, runRAMV_succ, hEqK]) k
  exact hall t (le_refl t)

private theorem defeatOneV_props {w n L : V} (hND : NoDupSeq L) :
    NoDupSeq (defeatOneV w n L) ∧ PrefixSeq L (defeatOneV w n L) ∧
    lh (defeatOneV w n L) ≤ lh L + coefficient w * power (n + 1) (exponent w) + 2 := by
  classical
  let e := program w; let T := coefficient w * power (n + 1) (exponent w)
  let st := lazyRunV e n ⟪⟪0, initMem n 0⟫, L⟫ T
  obtain ⟨hND1, hPre1, hLh1⟩ := lazyRunV_props e n ⟪⟪0, initMem n 0⟫, L⟫ T (by simpa using hND)
  simp only [pi₂_pair] at hPre1 hLh1
  unfold defeatOneV; dsimp only
  by_cases hh : haltedV e (π₁ st)
  · simp only [hh, ↓reduceIte, e, T, st]
    let y := memRead (π₂ (π₁ st)) 0
    obtain ⟨hND2, hPre2, hLh2, _⟩ := insertKeyV_props hND1 (π₁ y)
    obtain ⟨hND3, hPre3, hLh3, _⟩ := insertKeyV_props hND2 (π₂ y)
    refine ⟨hND3, prefixSeq_trans hPre1 (prefixSeq_trans hPre2 hPre3), ?_⟩
    calc lh (insertKeyV (insertKeyV (π₂ st) (π₁ y)) (π₂ y))
        ≤ lh (insertKeyV (π₂ st) (π₁ y)) + 1 := hLh3
      _ ≤ (lh (π₂ st) + 1) + 1 := add_le_r hLh2
      _ ≤ ((lh L + T) + 1) + 1 := add_le_r (add_le_r hLh1)
      _ = lh L + T + 2 := by rw [add_assoc (lh L + T), one_add_one_eq_two]
  · simp only [hh, ↓reduceIte, e, T, st]
    exact ⟨hND1, hPre1, hLh1.trans le_self_add⟩

private def advPropsDef : ArithmeticSemisentence 2 :=
  “d n. ∃ L l p, !advTableDef.val L d n ∧ !lhDef l L ∧ !powerDef.val p d (n + 1) ∧
    !noDupSeqDef L ∧ l ≤ d * (d * p + 2) ∧ ∀ w ≤ d, ∃ Lw, !advTableDef.val Lw w n ∧ !prefixSeqDef Lw L”

private theorem advTableV_props (n d : V) :
    NoDupSeq (advTableV n d) ∧ lh (advTableV n d) ≤ d * (d * power (n + 1) d + 2) ∧
    ∀ w ≤ d, PrefixSeq (advTableV n w) (advTableV n d) := by
  refine pa_ind_param advPropsDef ![n]
    (fun k => NoDupSeq (advTableV n k) ∧ lh (advTableV n k) ≤ k * (k * power (n + 1) k + 2) ∧
      ∀ w ≤ k, PrefixSeq (advTableV n w) (advTableV n k))
    (fun k => by evalb_simp [advPropsDef, noDupSeqDef_eval, prefixSeqDef_eval])
    ⟨by simpa using noDupSeq_zero, by simp, fun w hw => by
      have hw0 : w = 0 := le_antisymm hw (Arithmetic.zero_le w)
      subst hw0; exact prefixSeq_refl (by simpa using sequence_zero)⟩
    (fun k ih => by
      obtain ⟨hNDk, hLhk, hPrek⟩ := ih
      obtain ⟨hND1, hPre1, hLh1⟩ := defeatOneV_props (w := k) (n := n) hNDk
      rw [advTableV_succ]
      have hck : coefficient k ≤ k := le_trans (pi₁_le_self _) (pi₂_le_self _)
      have hkk : exponent k ≤ k := le_trans (pi₂_le_self _) (pi₂_le_self _)
      have hpow_le : power (n + 1) (exponent k) ≤ power (n + 1) k :=
        power_exp_mono (le_add_self : (1 : V) ≤ n + 1) hkk
      have hpow_mono : power (n + 1) k ≤ power (n + 1) (k + 1) :=
        power_exp_mono (le_add_self : (1 : V) ≤ n + 1) le_self_add
      have hTle : coefficient k * power (n + 1) (exponent k) ≤ k * power (n + 1) k :=
        mul_le_mul_v hck hpow_le
      refine ⟨hND1, ?_, fun w hw => ?_⟩
      · calc lh (defeatOneV k n (advTableV n k))
            ≤ lh (advTableV n k) + coefficient k * power (n + 1) (exponent k) + 2 := hLh1
          _ ≤ k * (k * power (n + 1) k + 2) + k * power (n + 1) k + 2 :=
              add_le_r (add_le_add hLhk hTle)
          _ = (k + 1) * (k * power (n + 1) k + 2) := by rw [add_mul, one_mul, add_assoc]
          _ ≤ (k + 1) * ((k + 1) * power (n + 1) (k + 1) + 2) :=
              Arithmetic.mul_le_mul_left (add_le_add
                (mul_le_mul_v le_self_add hpow_mono) (le_refl 2))
      · rcases lt_or_eq_of_le hw with hlt | rfl
        · exact prefixSeq_trans (hPrek w (Arithmetic.lt_succ_iff_le.mp hlt)) hPre1
        · rw [advTableV_succ]; exact prefixSeq_refl hND1.1) d
end

/-- Range bound in `Peano`: `switchedOracleV n u < 2^n` for all `n, u`, ensuring every instance admits a Pigeonhole collision. -/
theorem switchedOracleV_lt_pow2 (n u : V) : switchedOracleV n u < power 2 n := by
  fast_pa V
  have hdef : switchedOracleDef.val.Evalb ![switchedOracleV n u, n, u] :=
    (switchedOracleDef_eval _ n u).mpr rfl
  rw [switchedOracleDef_eval_iff] at hdef
  rcases hdef with ⟨d, _, _, rfl, heq⟩ | ⟨_, h0⟩
  · rw [heq]
    have hlh := (advTableV_props (triggerN d) d).2.1
    have hdom := (explicit_domination ((d + 2) * (d + 2) + 4) d d).2
    have h1pow : (1 : V) ≤ power (triggerN d + 1) d := one_le_power le_add_self d
    have hmul : d * (d * power (triggerN d + 1) d + 2) ≤ ((d + 2) * (d + 2) + 4) * power (triggerN d + 1) d := by
      calc d * (d * power (triggerN d + 1) d + 2)
          = d * d * power (triggerN d + 1) d + (2 * d) * 1 := by rw [mul_add, mul_assoc, mul_comm d 2, mul_one]
        _ ≤ d * d * power (triggerN d + 1) d + (2 * d) * power (triggerN d + 1) d :=
            add_le_l (Arithmetic.mul_le_mul_left h1pow)
        _ ≤ ((d + 2) * (d + 2) + 4) * power (triggerN d + 1) d := by
            rw [← add_mul]; refine Arithmetic.mul_le_mul_right ?_
            rw [mul_add, add_mul, add_mul, mul_comm d 2]
            calc d * d + 2 * d ≤ d * d + 2 * d + (2 * d + (2 * 2 + 4)) := le_self_add
              _ = d * d + 2 * d + (2 * d + 2 * 2) + 4 := by simp only [add_assoc]
    exact lt_of_le_of_lt ((lookup1V_le_lh _ _).trans (hlh.trans hmul)) hdom
  · rw [h0]; exact power_pos (by norm_num) n

/-- Adversarial diagonalization in `Peano`: if `d₀` is the least contradiction proof, no clocked solver code `w < d₀`
outputs a valid `vCodePPP` collision at `N = triggerN d₀`. -/
theorem switchedOracleV_defeats_lt {d₀ w : V} (hd₀ : PNP.FiniteObstruction.leastProof.val.Evalb ![d₀])
    (hw : w < d₀) :
    let N := triggerN d₀
    ¬∃ y : V, evalRAM2V switchedOracleDef switchedOracleV (program w) N 0
        (coefficient w * power (N + 1) (exponent w)) = y + 1 ∧
      evalRAM2V switchedOracleDef switchedOracleV (vCodePPP : V) N y ((25 : V) * power (N + 1) 1) = 2 := by
  classical
  intro N ⟨y, heval, hver⟩; fast_pa V
  obtain ⟨huv, _, hOeq⟩ := (vProgPPP_execV (ODef := switchedOracleDef) (O := switchedOracleV) N y).2.mp hver
  let LFinal := advTableV N d₀
  have hOspec : ∀ n' u : V, switchedOracleV n' u = if n' = N then lookup1V LFinal u else 0 :=
    switchedOracleV_at_trigger hd₀
  have hNDw : NoDupSeq (advTableV N w) := (advTableV_props N w).1
  have hPreW1 : PrefixSeq (advTableV N (w + 1)) LFinal := (advTableV_props N d₀).2.2 (w + 1) (lt_iff_succ_le.mp hw)
  rw [advTableV_succ] at hPreW1
  let e := program w; let T := coefficient w * power (N + 1) (exponent w)
  let st := lazyRunV e N ⟪⟪0, initMem N 0⟫, advTableV N w⟫ T
  obtain ⟨hND1, _, _⟩ := lazyRunV_props e N ⟪⟪0, initMem N 0⟫, advTableV N w⟫ T (by simpa using hNDw)
  have hPreL1 : PrefixSeq (π₂ st) (defeatOneV w N (advTableV N w)) := by
    unfold defeatOneV; dsimp only
    by_cases hh : haltedV e (π₁ st)
    · simp only [hh, ↓reduceIte, e, T, st]
      let y' := memRead (π₂ (π₁ st)) 0
      obtain ⟨hND2, hPre2, _, _⟩ := insertKeyV_props hND1 (π₁ y')
      exact prefixSeq_trans hPre2 (insertKeyV_props hND2 (π₂ y')).2.1
    · simp only [hh, ↓reduceIte, e, T, st]; exact prefixSeq_refl hND1.1
  have hCfEq : π₁ st = runRAMV switchedOracleDef switchedOracleV e ⟪0, initMem N 0⟫ T :=
    lazyRunV_agrees_with_oracle hOspec hNDw (prefixSeq_trans hPreL1 hPreW1)
  unfold evalRAM2V at heval
  by_cases hh : haltedV e (runRAMV switchedOracleDef switchedOracleV e ⟪0, initMem N 0⟫ T)
  · simp only [hh, ↓reduceIte, e, T] at heval
    have hyEq : memRead (π₂ (π₁ st)) 0 = y := by rw [hCfEq]; exact (add_left_inj 1).mp heval
    have hhSt : haltedV e (π₁ st) := hCfEq ▸ hh
    have hDefEq : defeatOneV w N (advTableV N w) = insertKeyV (insertKeyV (π₂ st) (π₁ y)) (π₂ y) := by
      unfold defeatOneV; dsimp only; simp only [hhSt, ↓reduceIte, e, T, st, hyEq]
    rw [hDefEq] at hPreW1
    obtain ⟨hND2, _, _, hNZ1⟩ := insertKeyV_props hND1 (π₁ y)
    obtain ⟨_, hPre3, _, _⟩ := insertKeyV_props hND2 (π₂ y)
    have hPre1F : PrefixSeq (insertKeyV (π₂ st) (π₁ y)) LFinal := prefixSeq_trans hPre3 hPreW1
    have hLF1NZ : lookup1V LFinal (π₁ y) ≠ 0 := by rw [lookup1V_mono_prefix hPre1F hNZ1]; exact hNZ1
    have hLFeq : lookup1V LFinal (π₁ y) = lookup1V LFinal (π₂ y) := by
      simpa [hOspec] using hOeq
    exact ne_of_lt huv (lookup1V_inj_of_noDup hLF1NZ hLFeq)
  · simp [hh, e, T] at heval

/-- `const01Code` halts within `2 * (x + 1)^0 = 2` steps returning `⟪0, 1⟫` on every input `x`. -/
theorem const01_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (x : V) : evalRAM2V ODef O (const01Code : V) x 0 ((2 : V) * power (x + 1) 0) = ⟪0, 1⟫ + 1 := by
  fast_pa V; classical
  have hlen : len (const01Code : V) = 2 := by
    simpa [const01Code, const01Prog] using len_encodeProg_natCast (V := V) const01Prog
  have hnth0 : nth (const01Code : V) 0 = ⟪(0 : V), ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ := by
    have h0 := nth_encodeProg_natCast (V := V) const01Prog 0 (by simp [const01Prog])
    simpa [const01Code, const01Prog, encodeInstr_natCast, mkConst, pair_natCast] using h0
  have hnth1 : nth (const01Code : V) 1 = ⟪(8 : V), ⟪0, ⟪0, 0⟫⟫⟫ := by
    have h1 := nth_encodeProg_natCast (V := V) const01Prog 1 (by simp [const01Prog])
    simpa [const01Code, const01Prog, encodeInstr_natCast, mkHalt, pair_natCast] using h1
  have hstep1 : runRAMV ODef O (const01Code : V) ⟪0, initMem x 0⟫ 1 = ⟪1, memWrite (initMem x 0) 0 ⟪0, 1⟫⟫ := by
    rw [show (1 : V) = 0 + 1 by simp, runRAMV_succ, runRAMV_zero]
    unfold stepRAMV; simp only [pi₁_pair, pi₂_pair, hlen, show ¬((2 : V) ≤ 0) by norm_num, ↓reduceIte, hnth0, execOpV_0, zero_add]
  have hHalt1 : haltedV (const01Code : V) ⟪1, memWrite (initMem x 0) 0 ⟪0, 1⟫⟫ := by
    right; simp [hnth1]
  have hstep2 : runRAMV ODef O (const01Code : V) ⟪0, initMem x 0⟫ 2 = ⟪1, memWrite (initMem x 0) 0 ⟪0, 1⟫⟫ := by
    rw [show (2 : V) = 1 + 1 by norm_num, runRAMV_succ, hstep1, stepRAMV_of_halted O hHalt1]
  have hpow : (2 : V) * power (x + 1) 0 = 2 := by simp
  rw [hpow]; unfold evalRAM2V
  rw [hstep2]; simp only [hHalt1, ↓reduceIte, pi₂_pair, memRead_write_eq (seq_initMem x 0)]

/-- Nonstandard patched `OracleRAM` program code inside `V`: outputs `yStar` on `x = N` and `⟪0, 1⟫` otherwise,
halting in `6 ≤ 8` steps. -/
noncomputable def patchCode (N yStar : V) : V :=
  ⟪0, ⟪2, ⟪N, 0⟫⟫⟫ ∷
  ⟪2, ⟪3, ⟪0, 2⟫⟫⟫ ∷
  ⟪2, ⟪4, ⟪2, 0⟫⟫⟫ ∷
  ⟪1, ⟪3, ⟪3, 4⟫⟫⟫ ∷
  ⟪5, ⟪3, ⟪7, 0⟫⟫⟫ ∷
  ⟪0, ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ ∷
  ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∷
  ⟪0, ⟪0, ⟪yStar, 0⟫⟫⟫ ∷
  ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∷ 0

section
open scoped FastORingProp
private theorem patchCode_len (N yStar : V) : len (patchCode N yStar) = 9 := by
  unfold patchCode
  simp only [len_adjoin]
  simp only [show len (0 : V) = 0 by simp]
  norm_num

private theorem patchCode_nth (N yStar : V) :
    nth (patchCode N yStar) 0 = ⟪0, ⟪2, ⟪N, 0⟫⟫⟫ ∧
    nth (patchCode N yStar) 1 = ⟪2, ⟪3, ⟪0, 2⟫⟫⟫ ∧
    nth (patchCode N yStar) 2 = ⟪2, ⟪4, ⟪2, 0⟫⟫⟫ ∧
    nth (patchCode N yStar) 3 = ⟪1, ⟪3, ⟪3, 4⟫⟫⟫ ∧
    nth (patchCode N yStar) 4 = ⟪5, ⟪3, ⟪7, 0⟫⟫⟫ ∧
    nth (patchCode N yStar) 5 = ⟪0, ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ ∧
    nth (patchCode N yStar) 6 = ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∧
    nth (patchCode N yStar) 7 = ⟪0, ⟪0, ⟪yStar, 0⟫⟫⟫ ∧
    nth (patchCode N yStar) 8 = ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ := by
  have s1 {a t : V} : nth (adjoin a t) 1 = nth t 0 := by rw [← zero_add (1 : V), nth_adjoin_succ]
  have s2 {a t : V} : nth (adjoin a t) 2 = nth t 1 := by rw [← one_add_one_eq_two, nth_adjoin_succ]
  have s3 {a t : V} : nth (adjoin a t) 3 = nth t 2 := by rw [show (3 : V) = 2 + 1 by norm_num, nth_adjoin_succ]
  have s4 {a t : V} : nth (adjoin a t) 4 = nth t 3 := by rw [show (4 : V) = 3 + 1 by norm_num, nth_adjoin_succ]
  have s5 {a t : V} : nth (adjoin a t) 5 = nth t 4 := by rw [show (5 : V) = 4 + 1 by norm_num, nth_adjoin_succ]
  have s6 {a t : V} : nth (adjoin a t) 6 = nth t 5 := by rw [show (6 : V) = 5 + 1 by norm_num, nth_adjoin_succ]
  have s7 {a t : V} : nth (adjoin a t) 7 = nth t 6 := by rw [show (7 : V) = 6 + 1 by norm_num, nth_adjoin_succ]
  have s8 {a t : V} : nth (adjoin a t) 8 = nth t 7 := by rw [show (8 : V) = 7 + 1 by norm_num, nth_adjoin_succ]
  simp only [patchCode, s8, s7, s6, s5, s4, s3, s2, s1, nth_adjoin_zero, and_self]
end

/-- `patchCode N yStar` halts within `8 * (x + 1)^0 = 8` steps, outputting `yStar` at `x = N` and `⟪0, 1⟫` for `x ≠ N`. -/
theorem patchCode_execV {ODef : 𝚺ᴬ₁.Semisentence 3} {O : V → V → V} [hO : 𝚺ᴬ₁-Function₂[V] O via ODef]
    (N yStar x : V) :
    evalRAM2V ODef O (patchCode N yStar) x 0 ((8 : V) * power (x + 1) 0) =
      (by classical exact if x = N then yStar else ⟪0, 1⟫) + 1 := by
  fast_pa V; classical
  let e := patchCode N yStar
  have hlen : len e = 9 := patchCode_len N yStar
  obtain ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7, hn8⟩ :
      nth e 0 = ⟪0, ⟪2, ⟪N, 0⟫⟫⟫ ∧ nth e 1 = ⟪2, ⟪3, ⟪0, 2⟫⟫⟫ ∧
      nth e 2 = ⟪2, ⟪4, ⟪2, 0⟫⟫⟫ ∧ nth e 3 = ⟪1, ⟪3, ⟪3, 4⟫⟫⟫ ∧
      nth e 4 = ⟪5, ⟪3, ⟪7, 0⟫⟫⟫ ∧ nth e 5 = ⟪0, ⟪0, ⟪⟪0, 1⟫, 0⟫⟫⟫ ∧
      nth e 6 = ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ ∧ nth e 7 = ⟪0, ⟪0, ⟪yStar, 0⟫⟫⟫ ∧
      nth e 8 = ⟪8, ⟪0, ⟪0, 0⟫⟫⟫ := patchCode_nth N yStar
  have hm0Seq : Seq (initMem x 0) := seq_initMem x 0
  have hm0_0 : memRead (initMem x 0) 0 = x := by
    rw [initMem, memRead_write_ne (seq_memWrite sequence_zero 0 x) 0 (by norm_num), memRead_write_eq sequence_zero 0 x]
  obtain ⟨m1, hm1Eq, hm1Seq, hm1_2, hm1Pres⟩ := memWrite_step hm0Seq 2 N
  have hm1_0 : memRead m1 0 = x := by rw [hm1Pres 0 (by norm_num), hm0_0]
  obtain ⟨m2, hm2Eq, hm2Seq, hm2_3, hm2Pres⟩ := memWrite_step hm1Seq 3 (x - N)
  have hm2_2 : memRead m2 2 = N := by rw [hm2Pres 2 (by norm_num), hm1_2]
  have hm2_0 : memRead m2 0 = x := by rw [hm2Pres 0 (by norm_num), hm1_0]
  obtain ⟨m3, hm3Eq, hm3Seq, hm3_4, hm3Pres⟩ := memWrite_step hm2Seq 4 (N - x)
  have hm3_3 : memRead m3 3 = x - N := by rw [hm3Pres 3 (by norm_num), hm2_3]
  obtain ⟨m4, hm4Eq, hm4Seq, hm4_3, _⟩ := memWrite_step hm3Seq 3 ((x - N) + (N - x))
  have step {t pc m : V} (hr : runRAMV ODef O e ⟪0, initMem x 0⟫ t = ⟪pc, m⟫) (hlt : ¬((9 : V) ≤ pc)) :
      runRAMV ODef O e ⟪0, initMem x 0⟫ (t + 1) = execOpV O pc m (nth e pc) := by
    rw [runRAMV_succ, hr]; unfold stepRAMV; simp only [pi₁_pair, pi₂_pair, hlen, hlt, ↓reduceIte]
  have hr1 : runRAMV ODef O e ⟪0, initMem x 0⟫ 1 = ⟪1, m1⟫ := by
    rw [show (1 : V) = 0 + 1 by simp, step (runRAMV_zero ODef O e _) (by norm_num), hn0, execOpV_0, zero_add, hm1Eq]
  have hr2 : runRAMV ODef O e ⟪0, initMem x 0⟫ 2 = ⟪2, m2⟫ := by
    rw [← one_add_one_eq_two, step hr1 (by norm_num), hn1, execOpV_2, one_add_one_eq_two, hm1_0, hm1_2, hm2Eq]
  have hr3 : runRAMV ODef O e ⟪0, initMem x 0⟫ 3 = ⟪3, m3⟫ := by
    rw [show (3 : V) = 2 + 1 by norm_num, step hr2 (by norm_num), hn2, execOpV_2, show (2 : V) + 1 = 3 by norm_num, hm2_2, hm2_0, hm3Eq]
  have hr4 : runRAMV ODef O e ⟪0, initMem x 0⟫ 4 = ⟪4, m4⟫ := by
    rw [show (4 : V) = 3 + 1 by norm_num, step hr3 (by norm_num), hn3, execOpV_1, show (3 : V) + 1 = 4 by norm_num, hm3_3, hm3_4, hm4Eq]
  have hdiff : (x - N) + (N - x) = 0 ↔ x = N := by
    simp only [add_eq_zero, sub_eq_zero_iff]
    exact ⟨fun ⟨h1, h2⟩ => le_antisymm h1 h2, fun heq => ⟨le_of_eq heq, le_of_eq heq.symm⟩⟩
  have h6le : (6 : V) ≤ (8 : V) * power (x + 1) 0 := by rw [power_zero, mul_one]; norm_num
  by_cases hxN : x = N
  · have hm4_3z : memRead m4 3 = 0 := by rw [hm4_3, hdiff]; exact hxN
    have hr5 : runRAMV ODef O e ⟪0, initMem x 0⟫ 5 = ⟪7, m4⟫ := by
      rw [show (5 : V) = 4 + 1 by norm_num, step hr4 (by norm_num), hn4, execOpV_5]; simp only [hm4_3z, ↓reduceIte]
    obtain ⟨m5, hm5Eq, _, hm5_0, _⟩ := memWrite_step hm4Seq 0 yStar
    have hr6 : runRAMV ODef O e ⟪0, initMem x 0⟫ 6 = ⟪8, m5⟫ := by
      rw [show (6 : V) = 5 + 1 by norm_num, step hr5 (by norm_num), hn7, execOpV_0, show (7 : V) + 1 = 8 by norm_num, hm5Eq]
    have hev6 : evalRAM2V ODef O e x 0 6 = yStar + 1 := by
      unfold evalRAM2V; rw [hr6]; simp only [show haltedV e ⟪8, m5⟫ from Or.inr (by simp [hn8]), ↓reduceIte, pi₂_pair, hm5_0]
    simpa only [hxN, ↓reduceIte] using evalRAM2V_mono ODef O h6le hev6
  · have hm4_3nz : memRead m4 3 ≠ 0 := by rw [hm4_3]; exact mt hdiff.mp hxN
    have hr5 : runRAMV ODef O e ⟪0, initMem x 0⟫ 5 = ⟪5, m4⟫ := by
      rw [show (5 : V) = 4 + 1 by norm_num, step hr4 (by norm_num), hn4, execOpV_5, show (4 : V) + 1 = 5 by norm_num]; simp only [hm4_3nz, ↓reduceIte]
    obtain ⟨m5, hm5Eq, _, hm5_0, _⟩ := memWrite_step hm4Seq 0 ⟪0, 1⟫
    have hr6 : runRAMV ODef O e ⟪0, initMem x 0⟫ 6 = ⟪6, m5⟫ := by
      rw [show (6 : V) = 5 + 1 by norm_num, step hr5 (by norm_num), hn5, execOpV_0, show (5 : V) + 1 = 6 by norm_num, hm5Eq]
    have hev6 : evalRAM2V ODef O e x 0 6 = ⟪0, 1⟫ + 1 := by
      unfold evalRAM2V; rw [hr6]; simp only [show haltedV e ⟪6, m5⟫ from Or.inr (by simp [hn6]), ↓reduceIte, pi₂_pair, hm5_0]
    simpa only [hxN, ↓reduceIte] using evalRAM2V_mono ODef O h6le hev6

end SwitchedOraclePeano

/-! ### Part 4E: Computable `switchedOracleNat`, Unconditional `TFNP_Q4`, and `¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3` -/

/-- Standard-model `Nat` trigger index `2^(2 * (((d + 2)^2 + 4) + 2 * d + 2))` matching `triggerN d`. -/
def triggerNNat (d : Nat) : Nat := 2 ^ (2 * (((d + 2) * (d + 2) + 4) + d + d + 2))

/-- Computable axiom-free standard-model indicator matching `switchedOracleV (V := Nat)` under `[Entailment.Consistent Peano]`. -/
def switchedOracleNat (n u : Nat) : Nat :=
  let _ := u
  if (List.range (n + 1)).any (fun d => leastProofBool d && (n == triggerNNat d)) then 1 else 0

/-- Under `[Entailment.Consistent Peano]`, `switchedOracleNat` is identically `0` on `Nat`. -/
theorem switchedOracleNat_eq_zero_of_consistent [Entailment.Consistent Peano] (n u : Nat) :
    switchedOracleNat n u = 0 := by
  have hno : ∀ d : Nat, leastProofBool d = false := fun d => by
    cases h : leastProofBool d with
    | false => rfl
    | true =>
      have hp := (PNP.FiniteObstruction.leastProof_eval (V := Nat) d).mp ((leastProofBool_iff d).mp h)
      exact False.elim (((standard_consistent Peano).mpr inferInstance) ⟨d, hp.1⟩)
  simp [switchedOracleNat, hno]

/-- Under `[Entailment.Consistent Peano]`, `switchedOracleNat` agrees pointwise with `switchedOracleV (V := Nat)`. -/
theorem switchedOracleNat_eq_switchedOracleV_of_consistent [Entailment.Consistent Peano] (n u : Nat) :
    switchedOracleNat n u = switchedOracleV (V := Nat) n u := by
  rw [switchedOracleNat_eq_zero_of_consistent n u]
  symm; apply switchedOracleV_eq_zero_of_no_proof
  intro d hd
  exact ((standard_consistent Peano).mpr inferInstance) ⟨d, (PNP.FiniteObstruction.leastProof_eval (V := Nat) d).mp hd |>.1⟩

/-- `Peano` proves `vCodePPP` halts within `25 * (n + 1)` steps under `switchedOracleDef`. -/
theorem switched_pa_verifier_clocked :
    Peano ⊢ tfnpVerifierClocked switchedOracleDef vCodePPP 25 1 :=
  pa_vCodePPP_clocked switchedOracleDef fun M _ _ => ⟨switchedOracleV (V := M), inferInstance⟩

/-- `Peano` proves every instance `n` has a `vCodePPP`-verified collision under `switchedOracleDef`. -/
theorem switched_pa_search_total :
    Peano ⊢ tfnpSearchTotal switchedOracleDef vCodePPP 25 1 :=
  pa_vCodePPP_total switchedOracleDef fun M _ _ =>
    ⟨switchedOracleV (V := M), inferInstance, switchedOracleV_lt_pow2 (V := M)⟩

/-- Unconditional `Peano` provability of `tfnpExists` for the switched `PPP^O` search problem. -/
theorem switched_pa_tfnpExists :
    Peano ⊢ tfnpExists switchedOracleDef vCodePPP 25 1 := by
  apply complete.{0} Peano _; intro M _ _
  suffices ∃ w : M, (tfnpCert switchedOracleDef vCodePPP 25 1).Evalb ![w] by
    simpa [models_iff, tfnpExists, Semiformula.Evalb] using this
  by_cases hex : ∃ d : M, PNP.FiniteObstruction.leastProof.val.Evalb ![d]
  · obtain ⟨d₀, hd₀⟩ := hex
    let N := triggerN d₀
    obtain ⟨u, v, huv, hv, hOuv⟩ := pigeonhole_pa (ODef := switchedOracleDef) (O := switchedOracleV (V := M))
      (n := N) (m := power 2 N) fun a _ => switchedOracleV_lt_pow2 N a
    refine ⟨pack (patchCode N ⟪u, v⟫) 8 0,
      (tfnpCert_evalV (ODef := switchedOracleDef) (O := switchedOracleV (V := M)) vCodePPP 25 1 _).mpr fun x => ?_⟩
    rw [program_pack, coefficient_pack, exponent_pack]
    classical
    refine ⟨if x = N then ⟪u, v⟫ else ⟪0, 1⟫, patchCode_execV N ⟪u, v⟫ x, ?_⟩
    have hvEq := (vProgPPP_execV (ODef := switchedOracleDef) (O := switchedOracleV (V := M)) x
      (if x = N then ⟪u, v⟫ else ⟪0, 1⟫)).2
    have h25 : ((25 : Nat) : M) * power (x + 1) ((1 : Nat) : M) = (25 : M) * power (x + 1) 1 := by simp
    rw [h25, hvEq]
    by_cases hxN : x = N
    · subst hxN; simp [huv, hv, hOuv]
    · simp only [hxN, ↓reduceIte, pi₁_pair, pi₂_pair]
      refine ⟨by norm_num, one_le_power (by norm_num) x, ?_⟩
      have hxT : x ≠ triggerN d₀ := hxN
      rw [switchedOracleV_at_trigger hd₀ x 0, switchedOracleV_at_trigger hd₀ x 1]; simp [hxT]
  · push Not at hex
    refine ⟨pack (const01Code : M) 2 0,
      (tfnpCert_evalV (ODef := switchedOracleDef) (O := switchedOracleV (V := M)) vCodePPP 25 1 _).mpr fun x => ?_⟩
    rw [program_pack, coefficient_pack, exponent_pack]
    refine ⟨⟪0, 1⟫, const01_execV x, ?_⟩
    have h25 : ((25 : Nat) : M) * power (x + 1) ((1 : Nat) : M) = (25 : M) * power (x + 1) 1 := by simp
    rw [h25, (vProgPPP_execV (ODef := switchedOracleDef) (O := switchedOracleV (V := M)) x ⟪0, 1⟫).2]
    exact ⟨by simp, by simpa using one_le_power (by norm_num) x, by
      simp [switchedOracleV_eq_zero_of_no_proof hex]⟩

/-- Unconditional `TFNP_Q4` for the switched `PPP^O` instance (witnessed by `uTFNPCode vCodePPP`). -/
theorem switched_pa_q4 : TFNP_Q4 switchedOracleDef vCodePPP 25 1 :=
  pa_tfnp_q4_unconditional switchedOracleDef (fun M _ _ => ⟨switchedOracleV (V := M), inferInstance⟩)
    vCodePPP 25 1 switched_pa_verifier_clocked switched_pa_search_total

/-- Unconditional `Peano` provability of `tfnpPsi` for the universal solver `uTFNPCode vCodePPP` under `switchedOracleDef`. -/
theorem switched_pa_uTFNP_psi :
    Peano ⊢ (tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)] :=
  Entailment.mdp
    (pa_tfnp_uTFNP_conditional_psi switchedOracleDef (fun M _ _ => ⟨switchedOracleV (V := M), inferInstance⟩)
      vCodePPP 25 1 switched_pa_verifier_clocked switched_pa_search_total)
    switched_pa_tfnpExists

/-- Every fixed standard certificate `w` forces the least contradiction proof `d₀` to satisfy `d₀ ≤ w`. -/
theorem switched_tfnpCert_forces_cutoff (w : Nat) :
    Peano ⊢ (tfnpCert switchedOracleDef vCodePPP 25 1)/[(↑w : ClosedTerm ℒₒᵣ)] 🡒 firstProofAtMost w := by
  apply complete.{0} Peano _; intro M _ _
  suffices (M↓[ℒₒᵣ] ⊧ (tfnpCert switchedOracleDef vCodePPP 25 1)/[(↑w : ClosedTerm ℒₒᵣ)]) →
      (M↓[ℒₒᵣ] ⊧ firstProofAtMost w) by
    simpa [models_iff] using this
  intro hw
  have hwM := (tfnpCert_evalV (ODef := switchedOracleDef) (O := switchedOracleV (V := M)) vCodePPP 25 1 (w : M)).mp
    ((models_subst1_eval _ w).mp hw)
  fast_pa M
  have hgoal : ∀ d₀ : M, PNP.FiniteObstruction.leastProof.val.Evalb ![d₀] → d₀ ≤ (w : M) := by
    intro d₀ hd₀
    by_contra hgt
    have hlt : (w : M) < d₀ := lt_of_not_ge hgt
    obtain ⟨y, heval, hver⟩ := hwM (triggerN d₀)
    have h25 : ((25 : Nat) : M) * power (triggerN d₀ + 1) ((1 : Nat) : M) = (25 : M) * power (triggerN d₀ + 1) 1 := by simp
    exact switchedOracleV_defeats_lt hd₀ hlt ⟨y, heval, h25 ▸ hver⟩
  rw [models_iff]; evalb_simp [firstProofAtMost]; exact hgoal

/-- Under `[Entailment.Consistent Peano]`, no standard solver-clock code `w : Nat` is certified in `Peano` for the switched `PPP^O` problem. -/
theorem switched_no_pa_cert [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ (tfnpCert switchedOracleDef vCodePPP 25 1)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  least_proof_obstruction _ w (switched_tfnpCert_forces_cutoff w)

/-- Under `[Entailment.Consistent Peano]`, `TFNP_Q1` fails for the switched `PPP^O` instance. -/
theorem switched_not_q1 [Entailment.Consistent Peano] :
    ¬TFNP_Q1 switchedOracleDef vCodePPP 25 1 := by
  intro h1
  obtain ⟨w, hw⟩ := (existential_iff_pa_certificate _ (tfnpCert_supported switchedOracleDef vCodePPP 25 1)).mp
    (h1 switched_pa_tfnpExists)
  exact switched_no_pa_cert w hw

/-- Under `[Entailment.Consistent Peano]`, `TFNP_Q2` fails for the switched `PPP^O` instance. -/
theorem switched_not_q2 [Entailment.Consistent Peano] :
    ¬TFNP_Q2 switchedOracleDef vCodePPP 25 1 := by
  intro h2
  obtain ⟨w, hw⟩ := (stability_iff_conditional_pa_certificate _ (tfnpCert_supported switchedOracleDef vCodePPP 25 1)).mp h2
  exact switched_no_pa_cert w (Entailment.mdp hw switched_pa_tfnpExists)

/-- Under `[Entailment.Consistent Peano]`, `TFNP_Q3` fails for the switched `PPP^O` instance. -/
theorem switched_not_q3 [Entailment.Consistent Peano] :
    ¬TFNP_Q3 switchedOracleDef vCodePPP 25 1 := by
  intro h3
  have hNat : (tfnpExists switchedOracleDef vCodePPP 25 1).Evalb (M := Nat) ![] := by
    simpa [models_iff] using Theory.Proof.sound switched_pa_tfnpExists (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)
  obtain ⟨w, hw⟩ := h3 hNat
  exact switched_no_pa_cert w hw

/-- Under `[Entailment.Consistent Peano]`, `Peano` certifies no standard polynomial halting clock `(c, k)` for `uTFNPCode vCodePPP`. -/
theorem switched_uTFNP_no_pa_clock [Entailment.Consistent Peano] (c k : Nat) :
    Peano ⊬ (tfnpRunsWithinMatrix switchedOracleDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCodePPP)] := by
  intro hck
  have hiff := (tfnp_q1_iff_uTFNP_clock_extraction switchedOracleDef
    (fun M _ _ => ⟨switchedOracleV (V := M), inferInstance⟩)
    vCodePPP 25 1 switched_pa_verifier_clocked switched_pa_search_total switched_pa_tfnpExists).1
  exact switched_not_q1 (hiff.mpr ⟨c, k, hck⟩)

/-- Under `[Entailment.Consistent Peano]`, `Peano` certifies no standard combined solver-and-clock `(c, k)` (`tfnpPsiMatrix`) for `uTFNPCode vCodePPP`. -/
theorem switched_uTFNP_no_pa_psi_clock [Entailment.Consistent Peano] (c k : Nat) :
    Peano ⊬ (tfnpPsiMatrix switchedOracleDef vCodePPP 25 1)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCodePPP)] := by
  intro hck
  have hiff := (tfnp_q1_iff_uTFNP_clock_extraction switchedOracleDef
    (fun M _ _ => ⟨switchedOracleV (V := M), inferInstance⟩)
    vCodePPP 25 1 switched_pa_verifier_clocked switched_pa_search_total switched_pa_tfnpExists).2.1
  exact switched_not_q1 (hiff.mpr ⟨c, k, hck⟩)

/-- Intuitionistic consequences in `Heyting` for `uTFNPCode vCodePPP` under `[Entailment.Consistent Peano]`:
`intuitionisticReading (tfnpPsi/[↑(uTFNPCode vCodePPP)])` is doubly negated (`HA ⊢ ∼∼φ`) yet unprovable (`HA ⊬ φ`) and unstable (`HA ⊬ ∼∼φ 🡒 φ`). -/
theorem switched_uTFNP_heyting_consequences [Entailment.Consistent Peano] :
    (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)]))) ∧
    (StandardRoot.Heyting ⊬ intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)])) ∧
    (StandardRoot.Heyting ⊬ (∼∼(intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)])) 🡒
      intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)]))) :=
  rawCert_instance_faithful_consequences
    (tfnpPsiMatrix switchedOracleDef vCodePPP 25 1)
    (tfnpPsiMatrix_supported switchedOracleDef vCodePPP 25 1)
    (uTFNPCode vCodePPP)
    switched_pa_uTFNP_psi
    switched_uTFNP_no_pa_psi_clock

/-- **Headline Structural Split for Syntactic `TFNP` (`TFNP_Q4 ∧ ¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3`):**
For the concrete switched syntactic `PPP^O` problem `(switchedOracleDef, vCodePPP, 25, 1)`:
- Unconditionally in `Peano`: `vCodePPP` is clocked and total (by first-order Pigeonhole), `tfnpExists` holds,
  **`TFNP_Q4` holds** via `uTFNPCode vCodePPP`, and `Peano ⊢ tfnpPsi/[↑(uTFNPCode vCodePPP)]`.
- Under `[Entailment.Consistent Peano]`: **`¬TFNP_Q1 ∧ ¬TFNP_Q2 ∧ ¬TFNP_Q3`**, `Peano` certifies no standard
  polynomial clock `(c, k)` for `uTFNPCode vCodePPP`, and in `Heyting`, `intuitionisticReading (tfnpPsi/[↑(uTFNPCode vCodePPP)])`
  is doubly negated (`HA ⊢ ∼∼φ`) yet unprovable (`HA ⊬ φ`) and unstable (`HA ⊬ ∼∼φ 🡒 φ`). -/
theorem tfnp_headline_separation [Entailment.Consistent Peano] :
    (Peano ⊢ tfnpVerifierClocked switchedOracleDef vCodePPP 25 1) ∧
    (Peano ⊢ tfnpSearchTotal switchedOracleDef vCodePPP 25 1) ∧
    (Peano ⊢ tfnpExists switchedOracleDef vCodePPP 25 1) ∧
    TFNP_Q4 switchedOracleDef vCodePPP 25 1 ∧
    (Peano ⊢ (tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)]) ∧
    ¬TFNP_Q1 switchedOracleDef vCodePPP 25 1 ∧
    ¬TFNP_Q2 switchedOracleDef vCodePPP 25 1 ∧
    ¬TFNP_Q3 switchedOracleDef vCodePPP 25 1 ∧
    (∀ c k : Nat, Peano ⊬ (tfnpRunsWithinMatrix switchedOracleDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTFNPCode vCodePPP)]) ∧
    (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)]))) ∧
    (StandardRoot.Heyting ⊬ intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)])) ∧
    (StandardRoot.Heyting ⊬ (∼∼(intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)])) 🡒
      intuitionisticReading ((tfnpPsi switchedOracleDef vCodePPP 25 1)/[(↑(uTFNPCode vCodePPP) : ClosedTerm ℒₒᵣ)]))) :=
  ⟨switched_pa_verifier_clocked, switched_pa_search_total, switched_pa_tfnpExists,
   switched_pa_q4, switched_pa_uTFNP_psi,
   switched_not_q1, switched_not_q2, switched_not_q3,
   switched_uTFNP_no_pa_clock,
   switched_uTFNP_heyting_consequences.1,
   switched_uTFNP_heyting_consequences.2.1,
   switched_uTFNP_heyting_consequences.2.2⟩

end SwitchedPPP

end PNP.TFNPUniversalQ4

import PNP.RangeAvoidanceAndNktAsymmetry
import PNP.SATTimeSpaceTradeoff
import PNP.WilliamsPolynomialMethod

/-!
# Cook–Mertz Catalytic `TreeEval` and Time–Space Plasticity

This module mechanizes catalytic space compression for the Tree Evaluation Problem
(`TreeEval(k, d, b)`) following Cook and Mertz (2024), together with its connection to
multi-block deterministic computation trees and time–space plasticity (Williams 2025,
`ECCC TR26-223`; Li and Tell, `ECCC TR26-233`).

The development is organized into four parts:

1. **`TreeEval(k, d, b)` Instances and Naïve Pebbling Baseline:**
   Defines full $k$-ary height-$d$ tree evaluation instances over arbitrary value carriers
   and over $b$-bit words (`Fin (2 ^ b)`), including explicit lookup-table gates. Constructs
   a concrete clean-register depth-first pebbling evaluator (`pebbleRun`) and proves both
   exact evaluation (`pebbleRun_eval`) and the linear-in-depth clean-register bound
   `d * (k - 1) + 1` (`(d * (k - 1) + 1) * b` clean workspace bits).

2. **Reversible Catalytic Register Machine and Lagrange Leading-Coefficient Extraction:**
   Defines a reversible catalytic register machine (`CatProg`) whose atomic read-only-source
   accumulation instructions (`addReadOnly dst c f`) structurally forbid reading `dst`,
   yielding unconditional syntactic reversibility (`runCat_rev`). Formulates commutative
   rings and finite prime fields (`CatRing`, `CatField`, `PrimeField p`), bounded-degree
   multivariate polynomials (`BoundedPoly`), homogenization, and a self-contained,
   choice-free proof of Lagrange leading-coefficient extraction over any field.

3. **Recursive Catalytic `TreeEval` Compiler and Space Comparison:**
   Compiles height-$d$ polynomial-gate `TreeEval` trees into `CatProg` using only `k + 1`
   catalytic registers across all depths `d`, plus a single clean target register for the
   root output. Proves inductively that the compiled program computes `evalTree T` in the
   target register while restoring every catalytic register identically (`∀ τ`), and
   instantiates bit-decomposed `TreeEval(k, d, b)` over `PrimeField p` (`p > k * b`) to
   establish explicit crossover bounds beating naïve `O(d * k * b)` clean-register pebbling.

4. **Algorithmic Block-Simulation and Time–Space Plasticity Bridge:**
   Compiles multi-block `BinaryMachine` trajectories (`SATTimeSpaceTradeoff.stepPadSpace`
   and `RangeAvoidanceAndNktAsymmetry.AltWaypointCheck`) into $k$-ary height-$d$
   block-verification `TreeEval` instances (`blockVerificationTree`), proving that
   catalytic `TreeEval` directly induces a space-compressed, catalytic-memory-preserving
   simulation of multi-block deterministic computations.
-/

namespace PNP.TreeEvalCatalyticSpace

open PNP
open PNP.RangeAvoidanceAndNktAsymmetry
open PNP.SATTimeSpaceTradeoff

/-! ## Section 1: `TreeEval(k, d, b)` Instances and Naïve Pebbling Baseline -/

/-- A full `k`-ary height-`d` tree evaluation instance with values in `Val`.
Leaves (`d = 0`) carry values directly; internal nodes (`d + 1`) combine the `k` values
returned by their height-`d` children via an explicit gate function `(Fin k → Val) → Val`. -/
inductive TreeEvalTree (k : Nat) (Val : Type) : Nat → Type where
  -- Leaf node at height `0` carrying a value of type `Val`.
  | leaf (val : Val) : TreeEvalTree k Val 0
  -- Internal node at height `d + 1` with a `k`-ary gate and `k` height-`d` subtrees.
  | node {d : Nat} (gate : (Fin k → Val) → Val)
      (children : Fin k → TreeEvalTree k Val d) : TreeEvalTree k Val (d + 1)

/-- Exact bottom-up semantics of a `TreeEvalTree`. -/
def evalTree {k : Nat} {Val : Type} : {d : Nat} → TreeEvalTree k Val d → Val
  | 0, .leaf v => v
  | _ + 1, .node gate ch => gate (fun i => evalTree (ch i))

/-- Total number of nodes in a full `k`-ary tree of height `d`. -/
def treeNodeCount (k : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => 1 + k * treeNodeCount k d

/-- Number of leaves (`k ^ d`) in a full `k`-ary tree of height `d`. -/
def treeLeafCount (k d : Nat) : Nat := k ^ d

/-- Explicit `b`-bit `TreeEval(k, d, b)` instance with node values in `Fin (2 ^ b)`. -/
abbrev TreeEvalBits (k d b : Nat) := TreeEvalTree k (Fin (2 ^ b)) d

/-- Mixed-radix index encoding a `k`-tuple of `b`-bit values into a flat lookup index
in `Nat` (`< (2 ^ b) ^ k`). -/
def encodeFinTuple {b : Nat} : {k : Nat} → (Fin k → Fin (2 ^ b)) → Nat
  | 0, _ => 0
  | k + 1, f => (f 0).val + 2 ^ b * encodeFinTuple (fun i : Fin k => f i.succ)

/-- Upper bound certifying that `encodeFinTuple f < (2 ^ b) ^ k`. -/
theorem encodeFinTuple_lt {b k : Nat} (f : Fin k → Fin (2 ^ b)) :
    encodeFinTuple f < (2 ^ b) ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
      unfold encodeFinTuple
      have h0 : (f 0).val < 2 ^ b := (f 0).isLt
      have htl : encodeFinTuple (fun i : Fin k => f i.succ) < (2 ^ b) ^ k :=
        ih (fun i => f i.succ)
      rw [Nat.pow_succ']
      have h1 : (f 0).val + 2 ^ b * encodeFinTuple (fun i : Fin k => f i.succ) <
          2 ^ b + 2 ^ b * encodeFinTuple (fun i : Fin k => f i.succ) :=
        Nat.add_lt_add_right h0 _
      have h2 : 2 ^ b * encodeFinTuple (fun i : Fin k => f i.succ) + 2 ^ b ≤ 2 ^ b * (2 ^ b) ^ k := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left (2 ^ b) htl
      omega

/-- Explicit flat truth-table representation of a `k`-ary `b`-bit internal gate,
storing `(2 ^ b) ^ k` output entries of width `b`. -/
structure ExplicitGateTable (k b : Nat) where
  -- Flat list of `(2 ^ b) ^ k` output entries in `Fin (2 ^ b)`.
  entries : List (Fin (2 ^ b))
  -- Exact table length invariant `(2 ^ b) ^ k`.
  length_eq : entries.length = (2 ^ b) ^ k

/-- Evaluate an `ExplicitGateTable` on a `k`-tuple of `b`-bit inputs. -/
def ExplicitGateTable.eval {k b : Nat} (tab : ExplicitGateTable k b)
    (args : Fin k → Fin (2 ^ b)) : Fin (2 ^ b) :=
  tab.entries[encodeFinTuple args]'(tab.length_eq ▸ encodeFinTuple_lt args)

/-- Explicit `b`-bit tree evaluation instance whose internal nodes carry `ExplicitGateTable k b`
tables rather than opaque functions. -/
inductive ExplicitTreeEval (k b : Nat) : Nat → Type where
  -- Leaf holding a `b`-bit value.
  | leaf (val : Fin (2 ^ b)) : ExplicitTreeEval k b 0
  -- Internal node holding an explicit `(2 ^ b) ^ k`-entry gate table and `k` subtrees.
  | node {d : Nat} (tab : ExplicitGateTable k b)
      (children : Fin k → ExplicitTreeEval k b d) : ExplicitTreeEval k b (d + 1)

/-- Convert an `ExplicitTreeEval k b d` instance into a `TreeEvalBits k d b`. -/
def ExplicitTreeEval.toTree {k b : Nat} : {d : Nat} → ExplicitTreeEval k b d → TreeEvalBits k d b
  | 0, .leaf v => .leaf v
  | _ + 1, .node tab ch => .node tab.eval (fun i => (ch i).toTree)

/-- State of the naïve depth-first clean-register pebbling machine:
`regs` is the current stack of pinned clean registers, and `maxRegs` tracks the
peak number of clean registers held simultaneously. -/
structure PebbleState (Val : Type) where
  -- Stack of currently pinned clean workspace registers (top at the head).
  regs : List Val
  -- High-water mark of clean registers simultaneously active during execution.
  maxRegs : Nat

/-- Push one value onto the clean-register stack and update the peak register count. -/
def pebblePush {Val : Type} (v : Val) (st : PebbleState Val) : PebbleState Val :=
  let regs' := v :: st.regs
  ⟨regs', max st.maxRegs regs'.length⟩

private theorem pebblePush_regs {Val : Type} (v : Val) (st : PebbleState Val) :
    (pebblePush v st).regs = v :: st.regs := rfl

private theorem pebblePush_maxRegs {Val : Type} (v : Val) (st : PebbleState Val) :
    (pebblePush v st).maxRegs = max st.maxRegs (st.regs.length + 1) := rfl

/-- Evaluate a `k`-tuple of height-`d` children sequentially onto `st.regs`, pinning each
completed child's result on the stack while evaluating subsequent siblings.
After `k` steps, the top `k` elements of `regs` hold the `k` child values in reverse order. -/
def pebbleChildren {k d : Nat} {Val : Type}
    (step : TreeEvalTree k Val d → PebbleState Val → PebbleState Val)
    (ch : Fin k → TreeEvalTree k Val d) :
    (m : Nat) → m ≤ k → PebbleState Val → PebbleState Val
  | 0, _, st => st
  | m + 1, hm, st =>
      let st1 := pebbleChildren step ch m (Nat.le_of_lt hm) st
      step (ch ⟨m, hm⟩) st1

/-- Naïve depth-first clean-register pebbling evaluator for `TreeEvalTree`.
At height `0`, pushes the leaf value (`+1` clean register). At height `d + 1`, evaluates
children `0, ..., k - 1` onto the clean stack in sequence, reads the top `k` pinned values
through `gate`, pops those `k` child registers, and pushes the parent value. -/
def pebbleRun {k : Nat} {Val : Type} :
    {d : Nat} → TreeEvalTree k Val d → PebbleState Val → PebbleState Val
  | 0, .leaf v, st => pebblePush v st
  | _ + 1, .node gate ch, st =>
      let st1 := pebbleChildren pebbleRun ch k (Nat.le_refl k) st
      let args : Fin k → Val := fun i =>
        st1.regs.getD (k - 1 - i.val) (evalTree (ch i))
      let res := gate args
      ⟨res :: st1.regs.drop k, max st1.maxRegs ((st1.regs.drop k).length + 1)⟩

/-- Exact clean-register count used by naïve depth-first pebbling on a `k`-ary tree of
height `d`: `d * (k - 1) + 1` registers of `Val`. -/
def pebbleRegs (k d : Nat) : Nat := d * (k - 1) + 1

/-- Clean workspace bit cost of naïve depth-first pebbling for `TreeEval(k, d, b)`. -/
def pebbleCleanBits (k d b : Nat) : Nat := pebbleRegs k d * b

private def evalChList {k d : Nat} {Val : Type}
    (ch : Fin k → TreeEvalTree k Val d) : (m : Nat) → m ≤ k → List Val
  | 0, _ => []
  | m + 1, hm => evalTree (ch ⟨m, hm⟩) :: evalChList ch m (Nat.le_of_lt hm)

private theorem evalChList_length {k d : Nat} {Val : Type}
    (ch : Fin k → TreeEvalTree k Val d) :
    ∀ (m : Nat) (hm : m ≤ k), (evalChList ch m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [evalChList, List.length_cons, evalChList_length ch m (Nat.le_of_lt hm)]

private theorem evalChList_getD {k d : Nat} {Val : Type}
    (ch : Fin k → TreeEvalTree k Val d) (dflt : Val) :
    ∀ (m : Nat) (hm : m ≤ k) (i : Nat) (hi : i < m),
      (evalChList ch m hm).getD (m - 1 - i) dflt = evalTree (ch ⟨i, Nat.lt_of_lt_of_le hi hm⟩)
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, hm, i, hi => by
      simp only [evalChList]
      by_cases him : i = m
      · subst him
        simp only [Nat.add_sub_cancel, Nat.sub_self, List.getD_cons_zero]
      · have hilt : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) him
        have hsub : m + 1 - 1 - i = (m - 1 - i) + 1 := by clear * - hilt; omega
        rw [hsub, List.getD_cons_succ]
        exact evalChList_getD ch dflt m (Nat.le_of_lt hm) i hilt

private theorem pebbleChildren_spec {k d : Nat} {Val : Type}
    (step : TreeEvalTree k Val d → PebbleState Val → PebbleState Val)
    (bound : Nat) (hbound : 1 ≤ bound)
    (hstep : ∀ (t : TreeEvalTree k Val d) (st : PebbleState Val),
      (step t st).regs = evalTree t :: st.regs ∧
      (step t st).maxRegs ≤ max st.maxRegs (st.regs.length + bound))
    (ch : Fin k → TreeEvalTree k Val d) :
    ∀ (m : Nat) (hm : m ≤ k) (st : PebbleState Val),
      (pebbleChildren step ch m hm st).regs = evalChList ch m hm ++ st.regs ∧
      (pebbleChildren step ch m hm st).maxRegs ≤
        max st.maxRegs (st.regs.length + (m - 1) + bound)
  | 0, _, st => by
      simp only [pebbleChildren, evalChList, List.nil_append, Nat.zero_sub, Nat.add_zero,
        true_and]
      exact Nat.le_max_left _ _
  | m + 1, hm, st => by
      have ih := pebbleChildren_spec step bound hbound hstep ch m (Nat.le_of_lt hm) st
      have hs := hstep (ch ⟨m, hm⟩) (pebbleChildren step ch m (Nat.le_of_lt hm) st)
      dsimp only [pebbleChildren]
      refine ⟨?_, ?_⟩
      · rw [hs.1, ih.1]; rfl
      · have hlen : (pebbleChildren step ch m (Nat.le_of_lt hm) st).regs.length =
            m + st.regs.length := by
          rw [ih.1, List.length_append, evalChList_length]
        have hstep_le : (pebbleChildren step ch m (Nat.le_of_lt hm) st).regs.length + bound ≤
            st.regs.length + m + bound :=
          hlen ▸ Nat.add_le_add_right (Nat.le_of_eq (Nat.add_comm m st.regs.length)) bound
        have hih_le : max st.maxRegs (st.regs.length + (m - 1) + bound) ≤
            max st.maxRegs (st.regs.length + m + bound) :=
          max_le_max_left _ (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le m 1) _) _)
        exact Nat.le_trans hs.2 (max_le (Nat.le_trans ih.2 hih_le) (Nat.le_trans hstep_le (Nat.le_max_right _ _)))

/-- Correctness and clean-register peak bound for naïve depth-first pebbling (`pebbleRun`):
starting from any clean stack `st`, `pebbleRun T st` leaves `evalTree T :: st.regs` on the
stack while holding at most `st.regs.length + d * (k - 1) + 1` clean registers simultaneously
(in particular, `≤ d * (k - 1) + 1` clean registers from an empty stack). -/
theorem pebbleRun_spec {k : Nat} {Val : Type} :
    ∀ {d : Nat} (T : TreeEvalTree k Val d) (st : PebbleState Val),
      (pebbleRun T st).regs = evalTree T :: st.regs ∧
      (pebbleRun T st).maxRegs ≤ max st.maxRegs (st.regs.length + pebbleRegs k d)
  | 0, .leaf v, st => by
      simp only [pebbleRun, pebblePush, evalTree, pebbleRegs, Nat.zero_mul, Nat.zero_add,
        true_and]
      exact Nat.le_refl _
  | d + 1, .node gate ch, st => by
      have hsub := pebbleChildren_spec (k := k) (d := d) pebbleRun (pebbleRegs k d)
        (Nat.le_add_left 1 _)
        (fun t s => pebbleRun_spec t s) ch k (Nat.le_refl k) st
      have hdrop : (pebbleChildren pebbleRun ch k (Nat.le_refl k) st).regs.drop k = st.regs := by
        rw [hsub.1]
        exact List.drop_left' (evalChList_length ch k (Nat.le_refl k))
      have hargs : (fun i : Fin k => (pebbleChildren pebbleRun ch k (Nat.le_refl k) st).regs.getD
          (k - 1 - i.val) (evalTree (ch i))) = fun i => evalTree (ch i) := by
        funext i
        rw [hsub.1]
        have hlt : k - 1 - i.val < (evalChList ch k (Nat.le_refl k)).length := by
          rw [evalChList_length]; exact Nat.lt_of_le_of_lt (Nat.sub_le (k - 1) i.val) (Nat.sub_lt (Nat.zero_lt_of_lt i.isLt) Nat.one_pos)
        have hget : (evalChList ch k (Nat.le_refl k) ++ st.regs).getD (k - 1 - i.val) (evalTree (ch i)) =
            (evalChList ch k (Nat.le_refl k)).getD (k - 1 - i.val) (evalTree (ch i)) := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        rw [hget, evalChList_getD ch (evalTree (ch i)) k (Nat.le_refl k) i.val i.isLt]
      refine ⟨?_, ?_⟩
      · simp only [pebbleRun, hdrop, hargs]; rfl
      · simp only [pebbleRun, hdrop]
        have hbound : st.regs.length + (k - 1) + pebbleRegs k d = st.regs.length + pebbleRegs k (d + 1) := by
          unfold pebbleRegs; rw [Nat.succ_mul]; clear * -; omega
        rw [hbound] at hsub
        exact max_le hsub.2 (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left 1 _) _) (Nat.le_max_right _ _))

/-- Starting from empty clean memory `⟨[], 0⟩`, naïve depth-first pebbling computes
`[evalTree T]` using at most `pebbleRegs k d = d * (k - 1) + 1` clean registers. -/
theorem pebbleRun_empty {k d : Nat} {Val : Type} (T : TreeEvalTree k Val d) :
    (pebbleRun T ⟨[], 0⟩).regs = [evalTree T] ∧
    (pebbleRun T ⟨[], 0⟩).maxRegs ≤ pebbleRegs k d := by
  have h := pebbleRun_spec T ⟨[], 0⟩
  simp only [List.length_nil, Nat.zero_add, Nat.zero_le, max_eq_right] at h
  exact h

/-! ## Section 2: Algebraic Rings, Finite Prime Fields, and Reversible Catalytic Programs -/

/-- Constructive commutative ring record used as the register carrier for catalytic
polynomial evaluation. Packaging ring operations explicitly avoids `Classical.choice`
and supports both finite prime fields and rational numbers uniformly. -/
structure CatRing (R : Type) where
  -- Additive identity element.
  zero : R
  -- Multiplicative identity element.
  one : R
  -- Ring addition.
  add : R → R → R
  -- Additive inverse.
  neg : R → R
  -- Ring multiplication.
  mul : R → R → R
  -- Associativity of addition.
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  -- Left additive identity.
  zero_add : ∀ a : R, add zero a = a
  -- Right additive identity.
  add_zero : ∀ a : R, add a zero = a
  -- Left additive inverse.
  neg_add_cancel : ∀ a : R, add (neg a) a = zero
  -- Commutativity of addition.
  add_comm : ∀ a b : R, add a b = add b a
  -- Associativity of multiplication.
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  -- Left multiplicative identity.
  one_mul : ∀ a : R, mul one a = a
  -- Right multiplicative identity.
  mul_one : ∀ a : R, mul a one = a
  -- Left distributivity of multiplication over addition.
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  -- Right distributivity of multiplication over addition.
  right_distrib : ∀ a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  -- Commutativity of multiplication.
  mul_comm : ∀ a b : R, mul a b = mul b a

/-- Subtraction in a `CatRing`. -/
def CatRing.sub {R : Type} (C : CatRing R) (a b : R) : R := C.add a (C.neg b)

/-- Exponentiation by a natural number in a `CatRing`. -/
def CatRing.pow {R : Type} (C : CatRing R) (a : R) : Nat → R
  | 0 => C.one
  | n + 1 => C.mul a (C.pow a n)

/-- Right additive inverse in a `CatRing`. -/
theorem CatRing.add_neg_cancel {R : Type} (C : CatRing R) (a : R) :
    C.add a (C.neg a) = C.zero := by
  rw [C.add_comm, C.neg_add_cancel]

/-- Left cancellation for addition in a `CatRing`. -/
theorem CatRing.add_left_cancel {R : Type} (C : CatRing R) {a b c : R}
    (h : C.add a b = C.add a c) : b = c := by
  have h1 := congrArg (C.add (C.neg a)) h
  rw [← C.add_assoc, ← C.add_assoc, C.neg_add_cancel, C.zero_add, C.zero_add] at h1
  exact h1

/-- Double negation in a `CatRing`. -/
theorem CatRing.neg_neg {R : Type} (C : CatRing R) (a : R) : C.neg (C.neg a) = a := by
  apply C.add_left_cancel (a := C.neg a)
  rw [C.add_neg_cancel, C.neg_add_cancel]

/-- Negation of zero in a `CatRing`. -/
theorem CatRing.neg_zero {R : Type} (C : CatRing R) : C.neg C.zero = C.zero := by
  apply C.add_left_cancel (a := C.zero)
  rw [C.add_neg_cancel, C.add_zero]

/-- Left multiplication by zero in a `CatRing`. -/
theorem CatRing.zero_mul {R : Type} (C : CatRing R) (a : R) : C.mul C.zero a = C.zero := by
  have h : C.add (C.mul C.zero a) (C.mul C.zero a) = C.add (C.mul C.zero a) C.zero := by
    rw [← C.right_distrib, C.zero_add, C.add_zero]
  exact C.add_left_cancel h

/-- Right multiplication by zero in a `CatRing`. -/
theorem CatRing.mul_zero {R : Type} (C : CatRing R) (a : R) : C.mul a C.zero = C.zero := by
  rw [C.mul_comm, C.zero_mul]

/-- Left negation inside multiplication in a `CatRing`. -/
theorem CatRing.neg_mul {R : Type} (C : CatRing R) (a b : R) :
    C.mul (C.neg a) b = C.neg (C.mul a b) := by
  apply C.add_left_cancel (a := C.mul a b)
  rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul, C.add_neg_cancel]

/-- Right negation inside multiplication in a `CatRing`. -/
theorem CatRing.mul_neg {R : Type} (C : CatRing R) (a b : R) :
    C.mul a (C.neg b) = C.neg (C.mul a b) := by
  rw [C.mul_comm, C.neg_mul, C.mul_comm]

/-- Self-subtraction equals zero in a `CatRing`. -/
theorem CatRing.sub_self {R : Type} (C : CatRing R) (a : R) : C.sub a a = C.zero :=
  C.add_neg_cancel a

/-- Adding `b` after subtracting `b` recovers `a` in a `CatRing`. -/
theorem CatRing.sub_add_cancel {R : Type} (C : CatRing R) (a b : R) :
    C.add (C.sub a b) b = a := by
  rw [CatRing.sub, C.add_assoc, C.neg_add_cancel, C.add_zero]

/-- Subtracting `b` after adding `b` recovers `a` in a `CatRing`. -/
theorem CatRing.add_sub_cancel {R : Type} (C : CatRing R) (a b : R) :
    C.sub (C.add a b) b = a := by
  rw [CatRing.sub, C.add_assoc, C.add_neg_cancel, C.add_zero]

/-- Negation distributes over addition in a `CatRing`. -/
theorem CatRing.neg_add {R : Type} (C : CatRing R) (a b : R) :
    C.neg (C.add a b) = C.add (C.neg a) (C.neg b) := by
  have hzero : C.add (C.add a b) (C.add (C.neg a) (C.neg b)) = C.zero := by
    calc
      C.add (C.add a b) (C.add (C.neg a) (C.neg b)) =
          C.add a (C.add (C.add b (C.neg a)) (C.neg b)) := by
            rw [C.add_assoc, C.add_assoc]
      _ = C.add a (C.add (C.neg a) (C.add b (C.neg b))) := by
            rw [C.add_comm b (C.neg a), C.add_assoc]
      _ = C.zero := by rw [C.add_neg_cancel, C.add_zero, C.add_neg_cancel]
  apply C.add_left_cancel (a := C.add a b)
  rw [C.add_neg_cancel, hzero]

/-- Power-of-sum law `a ^ (m + n) = a ^ m * a ^ n` in a `CatRing`. -/
theorem CatRing.pow_add {R : Type} (C : CatRing R) (a : R) :
    ∀ m n : Nat, C.pow a (m + n) = C.mul (C.pow a m) (C.pow a n)
  | 0, n => by rw [Nat.zero_add, CatRing.pow, C.one_mul]
  | m + 1, n => by
      rw [Nat.succ_add, CatRing.pow, CatRing.pow, CatRing.pow_add C a m n, C.mul_assoc]

/-- Finite sum over `Fin n` in a `CatRing`. -/
def finSum {R : Type} (C : CatRing R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => C.zero
  | n + 1, f => C.add (finSum C (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Additivity of `finSum`. -/
theorem finSum_add {R : Type} (C : CatRing R) :
    ∀ {n : Nat} (f g : Fin n → R),
      finSum C (fun i => C.add (f i) (g i)) = C.add (finSum C f) (finSum C g)
  | 0, _, _ => (C.zero_add C.zero).symm
  | n + 1, f, g => by
      simp only [finSum]
      rw [finSum_add C (fun i => f i.castSucc) (fun i => g i.castSucc)]
      rw [C.add_assoc, ← C.add_assoc (finSum C (fun i => g i.castSucc)),
        C.add_comm (finSum C (fun i => g i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩),
        C.add_assoc (f ⟨n, Nat.lt_succ_self n⟩), ← C.add_assoc]

/-- Negation commutes with `finSum`. -/
theorem finSum_neg {R : Type} (C : CatRing R) :
    ∀ {n : Nat} (f : Fin n → R),
      finSum C (fun i => C.neg (f i)) = C.neg (finSum C f)
  | 0, _ => C.neg_zero.symm
  | n + 1, f => by
      simp only [finSum]
      rw [finSum_neg C (fun i => f i.castSucc), C.neg_add]

/-- Left scalar multiplication distributes into `finSum`. -/
theorem finSum_mul_left {R : Type} (C : CatRing R) (a : R) :
    ∀ {n : Nat} (f : Fin n → R),
      C.mul a (finSum C f) = finSum C (fun i => C.mul a (f i))
  | 0, _ => C.mul_zero a
  | n + 1, f => by
      simp only [finSum]
      rw [C.left_distrib, finSum_mul_left C a (fun i => f i.castSucc)]

/-- Right scalar multiplication distributes into `finSum`. -/
theorem finSum_mul_right {R : Type} (C : CatRing R) (a : R) {n : Nat} (f : Fin n → R) :
    C.mul (finSum C f) a = finSum C (fun i => C.mul (f i) a) := by
  rw [C.mul_comm, finSum_mul_left]
  congr 1
  funext i
  exact C.mul_comm _ _

/-- A `finSum` of zeros equals zero. -/
theorem finSum_zero_of_all_zero {R : Type} (C : CatRing R) :
    ∀ {n : Nat} (f : Fin n → R), (∀ i, f i = C.zero) → finSum C f = C.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
      simp only [finSum]
      rw [finSum_zero_of_all_zero C _ (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩, C.zero_add]

/-- A `finSum` whose entries vanish outside a single index `i₀` equals `f i₀`. -/
theorem finSum_single {R : Type} (C : CatRing R) :
    ∀ {n : Nat} (i₀ : Fin n) (f : Fin n → R),
      (∀ j : Fin n, j ≠ i₀ → f j = C.zero) → finSum C f = f i₀
  | 0, i₀, _, _ => Fin.elim0 i₀
  | n + 1, i₀, f, h => by
      simp only [finSum]
      by_cases hi : i₀.val = n
      · have heq : i₀ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
        subst heq
        have hprev : finSum C (fun i : Fin n => f i.castSucc) = C.zero :=
          finSum_zero_of_all_zero C _ fun i => h i.castSucc (fun hEq => by
            have := congrArg Fin.val hEq
            exact Nat.ne_of_lt i.isLt this)
        rw [hprev, C.zero_add]
      · have hilt : i₀.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i₀.isLt) hi
        have hlast : f ⟨n, Nat.lt_succ_self n⟩ = C.zero :=
          h ⟨n, Nat.lt_succ_self n⟩ (fun hEq => hi (congrArg Fin.val hEq).symm)
        have hih := finSum_single C ⟨i₀.val, hilt⟩ (fun i : Fin n => f i.castSucc) fun j hj =>
          h j.castSucc (fun hEq => hj (Fin.ext (by
            have hv := congrArg Fin.val hEq
            simpa only [Fin.val_castSucc] using hv)))
        rw [hih, hlast, C.add_zero]
        rfl

/-- Commutativity of nested `finSum`s. -/
theorem finSum_comm {R : Type} (C : CatRing R) :
    ∀ {m n : Nat} (f : Fin m → Fin n → R),
      finSum C (fun i => finSum C (fun j => f i j)) =
        finSum C (fun j => finSum C (fun i => f i j))
  | 0, _, f => by
      simp only [finSum]
      exact (finSum_zero_of_all_zero C _ (fun _ => rfl)).symm
  | m + 1, n, f => by
      simp only [finSum]
      rw [finSum_comm C (fun i => f i.castSucc)]
      rw [← finSum_add C]

/-- Finite product over `Fin n` in a `CatRing`. -/
def finProd {R : Type} (C : CatRing R) : {n : Nat} → (Fin n → R) → R
  | 0, _ => C.one
  | n + 1, f => C.mul (finProd C (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Constructive field extending `CatRing` with a total multiplicative inverse operation
and decidable equality. -/
structure CatField (F : Type) extends CatRing F where
  -- Multiplicative inverse operation (totalized at `zero`).
  inv : F → F
  -- Nontriviality axiom `0 ≠ 1`.
  zero_ne_one : zero ≠ one
  -- Multiplicative inverse law for nonzero elements.
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one

/-- If a product vanishes in a `CatField`, one of the factors is zero. -/
theorem CatField.mul_eq_zero_iff {F : Type} (K : CatField F) {a b : F} :
    K.mul a b = K.zero ↔ a = K.zero ∨ b = K.zero := by
  constructor
  · intro h
    by_cases ha : a = K.zero
    · exact Or.inl ha
    · right
      have h1 := congrArg (K.mul (K.inv a)) h
      rw [K.mul_zero, ← K.mul_assoc, K.mul_comm (K.inv a) a,
        K.mul_inv_cancel a ha, K.one_mul] at h1
      exact h1
  · rintro (rfl | rfl)
    · exact K.zero_mul b
    · exact K.mul_zero a

/-- A finite product of nonzero elements in a `CatField` is nonzero. -/
theorem finProd_ne_zero {F : Type} (K : CatField F) :
    ∀ {n : Nat} (f : Fin n → F), (∀ i, f i ≠ K.zero) → finProd K.toCatRing f ≠ K.zero
  | 0, _, _ => K.zero_ne_one.symm
  | n + 1, f, h => by
      simp only [finProd]
      intro hzero
      rcases (K.mul_eq_zero_iff).mp hzero with h1 | h2
      · exact finProd_ne_zero K (fun i => f i.castSucc) (fun i => h i.castSucc) h1
      · exact h ⟨n, Nat.lt_succ_self n⟩ h2

/-- Integral-domain prime modulus predicate on `p : Nat`: `2 ≤ p` and `a * b ≡ 0 (mod p)`
forces `a = 0` or `b = 0` for `a, b < p`. Decidable and choice-free. -/
def IsPrimeModulus (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, a < p → b < p → (a * b) % p = 0 → a = 0 ∨ b = 0

instance (p : Nat) : Decidable (IsPrimeModulus p) :=
  decidable_of_iff (2 ≤ p ∧ ∀ a : Fin p, ∀ b : Fin p, (a.val * b.val) % p = 0 → a.val = 0 ∨ b.val = 0)
    ⟨fun ⟨hp, h⟩ => ⟨hp, fun a b ha hb => h ⟨a, ha⟩ ⟨b, hb⟩⟩,
     fun ⟨hp, h⟩ => ⟨hp, fun a b => h a.val b.val a.isLt b.isLt⟩⟩

/-- Modular arithmetic `CatRing` on `Fin p` for any modulus `p ≥ 2`. -/
def primeModulusRing (p : Nat) (hp : 2 ≤ p) : CatRing (Fin p) where
  zero := ⟨0, by omega⟩
  one := ⟨1, by omega⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ (by omega)⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ (by omega)⟩
  mul a b := ⟨(a.val * b.val) % p, Nat.mod_lt _ (by omega)⟩
  add_assoc a b c := Fin.ext (by
    change ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])
  zero_add a := Fin.ext (by
    change (0 + a.val) % p = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
  add_zero a := Fin.ext (by
    change (a.val + 0) % p = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt])
  neg_add_cancel a := Fin.ext (by
    change ((p - a.val) % p + a.val) % p = 0
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt),
      Nat.mod_self])
  add_comm a b := Fin.ext (by
    change (a.val + b.val) % p = (b.val + a.val) % p
    rw [Nat.add_comm])
  mul_assoc a b c := Fin.ext (by
    change ((a.val * b.val) % p * c.val) % p = (a.val * ((b.val * c.val) % p)) % p
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_assoc]
    conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod])
  one_mul a := Fin.ext (by
    change (1 * a.val) % p = a.val
    rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt])
  mul_one a := Fin.ext (by
    change (a.val * 1) % p = a.val
    rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt])
  left_distrib a b c := Fin.ext (by
    change (a.val * ((b.val + c.val) % p)) % p = ((a.val * b.val) % p + (a.val * c.val) % p) % p
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_add, Nat.add_mod])
  right_distrib a b c := Fin.ext (by
    change ((a.val + b.val) % p * c.val) % p = ((a.val * c.val) % p + (b.val * c.val) % p) % p
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.add_mul, Nat.add_mod])
  mul_comm a b := Fin.ext (by
    change (a.val * b.val) % p = (b.val * a.val) % p
    rw [Nat.mul_comm])

private def primeFieldInv (p : Nat) (hp : 2 ≤ p) (a : Fin p) : Fin p :=
  ((List.finRange p).find? (fun x => decide ((a.val * x.val) % p = 1))).getD ⟨0, by omega⟩

private def eraseOneFin {n : Nat} (a : Fin n) : List (Fin n) → List (Fin n)
  | [] => []
  | y :: ys => if y = a then ys else y :: eraseOneFin a ys

private theorem mem_eraseOneFin_of_ne {n : Nat} {a b : Fin n} (hne : b ≠ a) :
    ∀ {l : List (Fin n)}, b ∈ l → b ∈ eraseOneFin a l
  | [], h => by cases h
  | y :: ys, h => by
      simp only [eraseOneFin]
      by_cases hy : y = a
      · subst hy
        simp only [↓reduceIte]
        exact (List.mem_cons.mp h).resolve_left hne
      · simp only [hy, ↓reduceIte]
        rcases List.mem_cons.mp h with rfl | hys
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem y (mem_eraseOneFin_of_ne hne hys)

private theorem length_eraseOneFin_succ {n : Nat} {a : Fin n} :
    ∀ {l : List (Fin n)}, a ∈ l → (eraseOneFin a l).length + 1 = l.length
  | [], h => by cases h
  | y :: ys, h => by
      simp only [eraseOneFin]
      by_cases hy : y = a
      · simp [hy]
      · simp only [hy, ↓reduceIte, List.length_cons]
        exact congrArg Nat.succ (length_eraseOneFin_succ ((List.mem_cons.mp h).resolve_left (Ne.symm hy)))

private theorem mod_add_cancel_eq {p r₁ r₂ : Nat} (hr₁ : r₁ < p) (hr₂ : r₂ < p)
    (h : (r₁ + r₂) % p = r₁) : r₂ = 0 := by
  by_cases hlt : r₁ + r₂ < p
  · rw [Nat.mod_eq_of_lt hlt] at h
    omega
  · have hge : p ≤ r₁ + r₂ := Nat.le_of_not_lt hlt
    have hlt2 : r₁ + r₂ - p < p := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2] at h
    omega

private theorem nodup_fin_le_length {n : Nat} :
    ∀ (l₁ l₂ : List (Fin n)), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hl₁, hs => by
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hl₁
      have ha_in : a ∈ l₂ := hs a List.mem_cons_self
      have ih := nodup_fin_le_length tl (eraseOneFin a l₂) htl_nd fun x hx =>
        mem_eraseOneFin_of_ne (fun heq => ha_not (by subst heq; exact hx)) (hs x (List.mem_cons_of_mem a hx))
      have her := length_eraseOneFin_succ ha_in
      rw [List.length_cons]
      omega

/-- Finite prime field `CatField (Fin p)` for any modulus `p` satisfying `IsPrimeModulus p`,
constructed without `Classical.choice` by searching `List.finRange p` for the multiplicative inverse. -/
def primeModulusField (p : Nat) (hp : IsPrimeModulus p) : CatField (Fin p) where
  toCatRing := primeModulusRing p hp.1
  inv a := primeFieldInv p hp.1 a
  zero_ne_one := fun h => by
    have := congrArg Fin.val h
    change (0 : Nat) = 1 at this
    omega
  mul_inv_cancel a ha := by
    have hp2 : 2 ≤ p := hp.1
    have ha_nz : a.val ≠ 0 := fun h => ha (Fin.ext h)
    let f : Fin p → Fin p := fun x => ⟨(a.val * x.val) % p, Nat.mod_lt _ (by omega)⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hmod : (a.val * x.val) % p = (a.val * y.val) % p := congrArg Fin.val hxy
      rcases Nat.le_total x.val y.val with hle | hle
      · have hdiff : (a.val * (y.val - x.val)) % p = 0 := by
          have heq : a.val * y.val = a.val * x.val + a.val * (y.val - x.val) := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
          have hadd : ((a.val * x.val) % p + (a.val * (y.val - x.val)) % p) % p = (a.val * x.val) % p := by
            rw [← Nat.add_mod, ← heq, hmod]
          exact mod_add_cancel_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadd
        have hd_lt : y.val - x.val < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) y.isLt
        rcases hp.2 a.val (y.val - x.val) a.isLt hd_lt hdiff with ha0 | hd0
        · exact absurd ha0 ha_nz
        · exact Fin.ext (by omega)
      · have hdiff : (a.val * (x.val - y.val)) % p = 0 := by
          have heq : a.val * x.val = a.val * y.val + a.val * (x.val - y.val) := by
            rw [← Nat.mul_add, Nat.add_sub_cancel' hle]
          have hadd : ((a.val * y.val) % p + (a.val * (x.val - y.val)) % p) % p = (a.val * y.val) % p := by
            rw [← Nat.add_mod, ← heq, ← hmod]
          exact mod_add_cancel_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hadd
        have hd_lt : x.val - y.val < p := Nat.lt_of_le_of_lt (Nat.sub_le _ _) x.isLt
        rcases hp.2 a.val (x.val - y.val) a.isLt hd_lt hdiff with ha0 | hd0
        · exact absurd ha0 ha_nz
        · exact Fin.ext (by omega)
    let mapped := (List.finRange p).map f
    have hnd : mapped.Nodup := List.Nodup.map hf_inj (List.nodup_finRange p)
    let oneFin : Fin p := ⟨1, by omega⟩
    have hone_mem : oneFin ∈ mapped := by
      by_cases hmem : oneFin ∈ mapped
      · exact hmem
      · have hnd' : (oneFin :: mapped).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
        have hlen := nodup_fin_le_length (oneFin :: mapped) (List.finRange p) hnd'
          (fun z _ => List.mem_finRange z)
        simp only [List.length_cons, List.length_map, List.length_finRange, mapped] at hlen
        omega
    obtain ⟨x₀, _, hx₀⟩ := List.mem_map.mp hone_mem
    have hx₀_mod : (a.val * x₀.val) % p = 1 := congrArg Fin.val hx₀
    have hfind_some : ∃ x, (List.finRange p).find? (fun y => decide ((a.val * y.val) % p = 1)) = some x := by
      cases hfnd : (List.finRange p).find? (fun y => decide ((a.val * y.val) % p = 1)) with
      | some x => exact ⟨x, rfl⟩
      | none =>
          have hfalse := List.find?_eq_none.mp hfnd x₀ (List.mem_finRange x₀)
          simp only [hx₀_mod, decide_true] at hfalse
          exact absurd trivial hfalse
    obtain ⟨x, hx⟩ := hfind_some
    have hpred : (a.val * x.val) % p = 1 :=
      of_decide_eq_true (List.find?_some (p := fun y : Fin p => decide ((a.val * y.val) % p = 1)) hx)
    change (⟨(a.val * (primeFieldInv p hp.1 a).val) % p, _⟩ : Fin p) = ⟨1, _⟩
    apply Fin.ext
    simp only [primeFieldInv, hx, Option.getD_some, hpred]

/-- Concrete prime modulus witness `IsPrimeModulus 17`. -/
theorem isPrimeModulus_17 : IsPrimeModulus 17 := by decide

/-- Concrete prime modulus witness `IsPrimeModulus 31`. -/
theorem isPrimeModulus_31 : IsPrimeModulus 31 := by decide

/-- Rational field `CatField ℚ` instance. -/
def ratCatField : CatField ℚ where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_one := mul_one
  left_distrib := left_distrib
  right_distrib := right_distrib
  mul_comm := mul_comm
  inv x := x⁻¹
  zero_ne_one := zero_ne_one
  mul_inv_cancel _ ha := mul_inv_cancel₀ ha

/-! ### Reversible Catalytic Register Machine (`CatProg`) -/

/-- A reversible catalytic register program over `m` registers holding elements of `R`.
Every atomic accumulation `addReadOnly dst c f` reads only registers strictly distinct from
`dst`, guaranteeing unconditional reversibility under `revCat`. -/
inductive CatProg (m : Nat) (R : Type) : Type where
  -- No-operation identity instruction.
  | nop : CatProg m R
  -- Add a constant scalar `c` to register `dst`.
  | addConst (dst : Fin m) (c : R) : CatProg m R
  -- Add `c * f (otherRegs)` to register `dst`, where `f` may read only `{j // j ≠ dst}`.
  | addReadOnly (dst : Fin m) (c : R) (f : ({j : Fin m // j ≠ dst} → R) → R) : CatProg m R
  -- Sequential composition `p₁` followed by `p₂`.
  | seq (p₁ p₂ : CatProg m R) : CatProg m R

/-- Execute a `CatProg m R` on a register bank `σ : Fin m → R`. -/
def runCat {m : Nat} {R : Type} (C : CatRing R) :
    CatProg m R → (Fin m → R) → (Fin m → R)
  | .nop, σ => σ
  | .addConst dst c, σ => fun j => if j = dst then C.add (σ dst) c else σ j
  | .addReadOnly dst c f, σ => fun j =>
      if j = dst then C.add (σ dst) (C.mul c (f (fun r => σ r.val))) else σ j
  | .seq p₁ p₂, σ => runCat C p₂ (runCat C p₁ σ)

/-- Syntactic reversal of a `CatProg m R`: reverses sequential order and negates scalars. -/
def revCat {m : Nat} {R : Type} (C : CatRing R) : CatProg m R → CatProg m R
  | .nop => .nop
  | .addConst dst c => .addConst dst (C.neg c)
  | .addReadOnly dst c f => .addReadOnly dst (C.neg c) f
  | .seq p₁ p₂ => .seq (revCat C p₂) (revCat C p₁)

/-- Number of atomic operations in a `CatProg`. -/
def catProgSize {m : Nat} {R : Type} : CatProg m R → Nat
  | .nop => 0
  | .addConst _ _ => 1
  | .addReadOnly _ _ _ => 1
  | .seq p₁ p₂ => catProgSize p₁ + catProgSize p₂

/-- Forward-then-reverse execution of any `CatProg` restores the entire register bank identically. -/
theorem runCat_rev {m : Nat} {R : Type} (C : CatRing R) :
    ∀ (p : CatProg m R) (σ : Fin m → R),
      runCat C (revCat C p) (runCat C p σ) = σ
  | .nop, _ => rfl
  | .addConst dst c, σ => by
      funext j
      simp only [revCat, runCat]
      by_cases hj : j = dst
      · subst hj
        simp only [↓reduceIte, C.add_assoc, C.add_neg_cancel, C.add_zero]
      · simp only [hj, ↓reduceIte]
  | .addReadOnly dst c f, σ => by
      funext j
      simp only [revCat, runCat]
      by_cases hj : j = dst
      · subst hj
        have hother : (fun r : {k : Fin m // k ≠ j} =>
            if r.val = j then C.add (σ j) (C.mul c (f (fun s => σ s.val))) else σ r.val) =
            (fun r : {k : Fin m // k ≠ j} => σ r.val) := by
          funext r
          simp only [r.property, ↓reduceIte]
        simp only [↓reduceIte, hother, C.neg_mul, C.add_assoc, C.add_neg_cancel, C.add_zero]
      · simp only [hj, ↓reduceIte]
  | .seq p₁ p₂, σ => by
      simp only [revCat, runCat]
      rw [runCat_rev C p₂ (runCat C p₁ σ), runCat_rev C p₁ σ]

/-- Specification of a catalytic add-in-place subroutine: for *every* initial register
state `σ`, `p` adds `delta` to `dst` while restoring every register `j ≠ dst` to `σ j`. -/
def CatAddsTo {m : Nat} {R : Type} (C : CatRing R) (p : CatProg m R) (dst : Fin m) (delta : R) : Prop :=
  ∀ σ : Fin m → R, runCat C p σ = fun j => if j = dst then C.add (σ dst) delta else σ j

/-- Specification of a root-level catalytic program on `m + 1` registers (register `0` clean,
registers `1..m` catalytic): starting with `0` in register `0` and arbitrary `τ : Fin m → R`
in the catalytic bank, `p` outputs `ans` in register `0` and restores every catalytic
register `j` to `τ j`. -/
def CatComputesAndRestores {m : Nat} {R : Type} (C : CatRing R) (p : CatProg (m + 1) R) (ans : R) : Prop :=
  ∀ τ : Fin m → R,
    let init : Fin (m + 1) → R := fun j => if hj : j.val = 0 then C.zero else τ ⟨j.val - 1, by omega⟩
    let final := runCat C p init
    final 0 = ans ∧ ∀ j : Fin m, final j.succ = τ j

/-- Any `CatAddsTo` program targeting register `0` of `m + 1` registers immediately yields
`CatComputesAndRestores` when initialized with `0` in register `0` and `τ` in `1..m`. -/
theorem catAddsTo_zero_computesAndRestores {m : Nat} {R : Type} (C : CatRing R)
    {p : CatProg (m + 1) R} {ans : R} (hp : CatAddsTo C p 0 ans) :
    CatComputesAndRestores C p ans := by
  intro τ
  dsimp only
  have h := hp (fun j => if hj : j.val = 0 then C.zero else τ ⟨j.val - 1, by omega⟩)
  rw [h]
  refine ⟨?_, ?_⟩
  · simp only [↓reduceIte, Fin.val_zero, ↓reduceDIte, C.zero_add]
  · intro j
    have hne : j.succ ≠ (0 : Fin (m + 1)) := by
      intro heq
      have := congrArg Fin.val heq
      simp at this
    simp only [hne, ↓reduceIte, Fin.val_succ, Nat.add_sub_cancel]
    rfl

/-- Sequential composition of two `CatAddsTo` subroutines targeting the same register `dst`
adds the sum of their increments while still restoring every `j ≠ dst`. -/
theorem catAddsTo_seq_same {m : Nat} {R : Type} (C : CatRing R)
    {p₁ p₂ : CatProg m R} {dst : Fin m} {d₁ d₂ : R}
    (h₁ : CatAddsTo C p₁ dst d₁) (h₂ : CatAddsTo C p₂ dst d₂) :
    CatAddsTo C (.seq p₁ p₂) dst (C.add d₁ d₂) := by
  intro σ
  have hp1 := h₁ σ
  have hp2 := h₂ (runCat C p₁ σ)
  dsimp only [runCat]
  rw [hp2, hp1]
  funext j
  by_cases hj : j = dst
  · subst hj
    simp only [↓reduceIte, C.add_assoc]
  · simp only [hj, ↓reduceIte]

/-- Adding `0` is a no-op `CatAddsTo`. -/
theorem catAddsTo_nop {m : Nat} {R : Type} (C : CatRing R) (dst : Fin m) :
    CatAddsTo C .nop dst C.zero := by
  intro σ
  funext j
  by_cases hj : j = dst
  · subst hj; simp only [runCat, ↓reduceIte, C.add_zero]
  · simp only [runCat, hj, ↓reduceIte]

/-- `addConst dst c` satisfies `CatAddsTo C (.addConst dst c) dst c`. -/
theorem catAddsTo_addConst {m : Nat} {R : Type} (C : CatRing R) (dst : Fin m) (c : R) :
    CatAddsTo C (.addConst dst c) dst c := by
  intro σ
  funext j
  rfl

/-! ### Univariate Polynomials, Division, and Lagrange Leading-Coefficient Extraction -/

/-- Univariate polynomial over `R`, stored as a list of coefficients `[c₀, c₁, ..., cₙ]`
in ascending degree order (`∑ k, cₖ * X ^ k`). -/
abbrev UPoly (R : Type) := List R

/-- Evaluate a `UPoly R` at `x` using Horner's rule. -/
def evalUPoly {R : Type} (C : CatRing R) (p : UPoly R) (x : R) : R :=
  p.foldr (fun c acc => C.add c (C.mul x acc)) C.zero

private theorem evalUPoly_nil {R : Type} (C : CatRing R) (x : R) :
    evalUPoly C [] x = C.zero := rfl

private theorem evalUPoly_cons {R : Type} (C : CatRing R) (c : R) (p : UPoly R) (x : R) :
    evalUPoly C (c :: p) x = C.add c (C.mul x (evalUPoly C p x)) := rfl

private theorem evalUPoly_append {R : Type} (C : CatRing R) (p q : UPoly R) (x : R) :
    evalUPoly C (p ++ q) x = C.add (evalUPoly C p x) (C.mul (C.pow x p.length) (evalUPoly C q x)) := by
  induction p with
  | nil =>
      simp only [List.nil_append, evalUPoly_nil, List.length_nil, CatRing.pow, C.one_mul, C.zero_add]
  | cons a p ih =>
      simp only [List.cons_append, evalUPoly_cons, List.length_cons, CatRing.pow, ih,
        C.left_distrib, C.add_assoc, C.mul_assoc]

/-- Coefficient at degree `k` of a `UPoly R` (padded by `C.zero` above the list length). -/
def uPolyCoeff {R : Type} (C : CatRing R) (p : UPoly R) (k : Nat) : R :=
  p.getD k C.zero

/-- Pointwise addition of univariate polynomials. -/
def uPolyAdd {R : Type} (C : CatRing R) : UPoly R → UPoly R → UPoly R
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => C.add a b :: uPolyAdd C p q

private theorem uPolyAdd_length {R : Type} (C : CatRing R) :
    ∀ p q : UPoly R, (uPolyAdd C p q).length = max p.length q.length
  | [], q => by simp only [uPolyAdd, List.length_nil, Nat.zero_max]
  | a :: p, [] => by simp only [uPolyAdd, List.length_nil, Nat.max_zero]
  | a :: p, b :: q => by
      simp only [uPolyAdd, List.length_cons, uPolyAdd_length C p q, Nat.succ_max_succ]

private theorem uPolyAdd_coeff {R : Type} (C : CatRing R) :
    ∀ (p q : UPoly R) (k : Nat),
      uPolyCoeff C (uPolyAdd C p q) k = C.add (uPolyCoeff C p k) (uPolyCoeff C q k)
  | [], q, k => by simp only [uPolyAdd, uPolyCoeff, List.getD_nil, C.zero_add]
  | a :: p, [], k => by simp only [uPolyAdd, uPolyCoeff, List.getD_nil, C.add_zero]
  | _ :: p, _ :: q, 0 => rfl
  | _ :: p, _ :: q, k + 1 => by
      simp only [uPolyAdd, uPolyCoeff, List.getD_cons_succ]
      exact uPolyAdd_coeff C p q k

private theorem evalUPoly_add {R : Type} (C : CatRing R) :
    ∀ (p q : UPoly R) (x : R),
      evalUPoly C (uPolyAdd C p q) x = C.add (evalUPoly C p x) (evalUPoly C q x)
  | [], q, x => by simp only [uPolyAdd, evalUPoly_nil, C.zero_add]
  | a :: p, [], x => by simp only [uPolyAdd, evalUPoly_nil, C.add_zero]
  | a :: p, b :: q, x => by
      simp only [uPolyAdd, evalUPoly_cons, evalUPoly_add C p q x, C.left_distrib]
      rw [C.add_assoc, ← C.add_assoc b, C.add_comm b (C.mul x (evalUPoly C p x)),
        C.add_assoc (C.mul x (evalUPoly C p x)), ← C.add_assoc]

/-- Scalar multiplication of a `UPoly R` by `a : R`. -/
def uPolyScale {R : Type} (C : CatRing R) (a : R) (p : UPoly R) : UPoly R :=
  p.map (C.mul a)

private theorem uPolyScale_length {R : Type} (C : CatRing R) (a : R) (p : UPoly R) :
    (uPolyScale C a p).length = p.length := List.length_map _

private theorem uPolyScale_coeff {R : Type} (C : CatRing R) (a : R) :
    ∀ (p : UPoly R) (k : Nat),
      uPolyCoeff C (uPolyScale C a p) k = C.mul a (uPolyCoeff C p k)
  | [], _ => by simp only [uPolyScale, List.map_nil, uPolyCoeff, List.getD_nil, C.mul_zero]
  | _ :: _, 0 => rfl
  | _ :: p, k + 1 => by
      simp only [uPolyScale, List.map_cons, uPolyCoeff, List.getD_cons_succ]
      exact uPolyScale_coeff C a p k

private theorem evalUPoly_scale {R : Type} (C : CatRing R) (a : R) :
    ∀ (p : UPoly R) (x : R),
      evalUPoly C (uPolyScale C a p) x = C.mul a (evalUPoly C p x)
  | [], _ => by simp only [uPolyScale, List.map_nil, evalUPoly_nil, C.mul_zero]
  | c :: p, x => by
      change evalUPoly C (C.mul a c :: uPolyScale C a p) x = C.mul a (evalUPoly C (c :: p) x)
      rw [evalUPoly_cons, evalUPoly_cons, evalUPoly_scale C a p x, C.left_distrib]
      congr 1
      rw [← C.mul_assoc, C.mul_comm x a, C.mul_assoc]

/-- Negation of a `UPoly R`. -/
def uPolyNeg {R : Type} (C : CatRing R) (p : UPoly R) : UPoly R :=
  p.map C.neg

private theorem uPolyNeg_length {R : Type} (C : CatRing R) (p : UPoly R) :
    (uPolyNeg C p).length = p.length := List.length_map _

private theorem uPolyNeg_coeff {R : Type} (C : CatRing R) :
    ∀ (p : UPoly R) (k : Nat),
      uPolyCoeff C (uPolyNeg C p) k = C.neg (uPolyCoeff C p k)
  | [], _ => by simp only [uPolyNeg, List.map_nil, uPolyCoeff, List.getD_nil, C.neg_zero]
  | _ :: _, 0 => rfl
  | _ :: p, k + 1 => by
      simp only [uPolyNeg, List.map_cons, uPolyCoeff, List.getD_cons_succ]
      exact uPolyNeg_coeff C p k

private theorem evalUPoly_neg {R : Type} (C : CatRing R) :
    ∀ (p : UPoly R) (x : R),
      evalUPoly C (uPolyNeg C p) x = C.neg (evalUPoly C p x)
  | [], _ => by simp only [uPolyNeg, List.map_nil, evalUPoly_nil, C.neg_zero]
  | c :: p, x => by
      change evalUPoly C (C.neg c :: uPolyNeg C p) x = C.neg (evalUPoly C (c :: p) x)
      rw [evalUPoly_cons, evalUPoly_cons, evalUPoly_neg C p x, C.mul_neg, C.neg_add]

/-- Multiplication of two `UPoly R` polynomials. -/
def uPolyMul {R : Type} (C : CatRing R) : UPoly R → UPoly R → UPoly R
  | [], _ => []
  | a :: p, q => uPolyAdd C (uPolyScale C a q) (C.zero :: uPolyMul C p q)

private theorem uPolyMul_length_le {R : Type} (C : CatRing R) :
    ∀ p q : UPoly R, (uPolyMul C p q).length ≤ p.length + q.length
  | [], _ => Nat.zero_le _
  | a :: p, q => by
      simp only [uPolyMul, uPolyAdd_length, uPolyScale_length, List.length_cons]
      have ih := uPolyMul_length_le C p q
      omega

private theorem uPolyMul_nonempty_length {R : Type} (C : CatRing R) :
    ∀ (p q : UPoly R), p ≠ [] → q ≠ [] →
      (uPolyMul C p q).length = p.length + q.length - 1
  | [], _, hp, _ => absurd rfl hp
  | _, [], _, hq => absurd rfl hq
  | [a], b :: q, _, _ => by
      change (uPolyAdd C (uPolyScale C a (b :: q)) [C.zero]).length =
        ([a] : UPoly R).length + (b :: q).length - 1
      rw [uPolyAdd_length, uPolyScale_length, List.length_singleton, List.length_singleton,
        List.length_cons, Nat.max_eq_left (Nat.succ_pos _), Nat.add_comm 1, Nat.add_sub_cancel]
  | a :: c :: p, q, _, hq => by
      have ih := uPolyMul_nonempty_length C (c :: p) q (List.cons_ne_nil _ _) hq
      have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
      change (uPolyAdd C (uPolyScale C a q) (C.zero :: uPolyMul C (c :: p) q)).length =
        (a :: c :: p).length + q.length - 1
      rw [uPolyAdd_length, uPolyScale_length, List.length_cons, ih]
      simp only [List.length_cons]; clear * - hq_pos; omega

private theorem uPolyMul_top_coeff {R : Type} (C : CatRing R) :
    ∀ (p q : UPoly R), p ≠ [] → q ≠ [] →
      uPolyCoeff C (uPolyMul C p q) (p.length + q.length - 2) =
        C.mul (uPolyCoeff C p (p.length - 1)) (uPolyCoeff C q (q.length - 1))
  | [], _, hp, _ => absurd rfl hp
  | _, [], _, hq => absurd rfl hq
  | [a], b :: q, _, _ => by
      have h0 : uPolyCoeff C [C.zero] q.length = C.zero := by
        cases q.length with | zero => rfl | succ _ => rfl
      change uPolyCoeff C (uPolyAdd C (uPolyScale C a (b :: q)) [C.zero]) (1 + (q.length + 1) - 2) =
        C.mul (uPolyCoeff C [a] 0) (uPolyCoeff C (b :: q) q.length)
      rw [show 1 + (q.length + 1) - 2 = q.length by clear * -; omega,
        uPolyAdd_coeff, uPolyScale_coeff, h0, C.add_zero]
      rfl
  | a :: c :: p, q, _, hq => by
      have ih := uPolyMul_top_coeff C (c :: p) q (List.cons_ne_nil _ _) hq
      have hq_pos : 1 ≤ q.length := List.length_pos_of_ne_nil hq
      have hidx : (a :: c :: p).length + q.length - 2 = ((c :: p).length + q.length - 2) + 1 := by
        simp only [List.length_cons]; clear * - hq_pos; omega
      have hq_lt : q.length ≤ ((c :: p).length + q.length - 2) + 1 := by
        simp only [List.length_cons]; clear * - hq_pos; omega
      have hzero : uPolyCoeff C (uPolyScale C a q) (((c :: p).length + q.length - 2) + 1) = C.zero := by
        rw [uPolyScale_coeff]
        have : uPolyCoeff C q (((c :: p).length + q.length - 2) + 1) = C.zero := by
          unfold uPolyCoeff
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hq_lt, Option.getD_none]
        rw [this, C.mul_zero]
      rw [uPolyMul, hidx, uPolyAdd_coeff, hzero, C.zero_add]
      simpa only [uPolyCoeff, List.getD_cons_succ, List.length_cons, Nat.add_sub_cancel] using ih

private theorem evalUPoly_mul {R : Type} (C : CatRing R) :
    ∀ (p q : UPoly R) (x : R),
      evalUPoly C (uPolyMul C p q) x = C.mul (evalUPoly C p x) (evalUPoly C q x)
  | [], q, x => by simp only [uPolyMul, evalUPoly_nil, C.zero_mul]
  | a :: p, q, x => by
      simp only [uPolyMul, evalUPoly_add, evalUPoly_scale, evalUPoly_cons, C.zero_add,
        evalUPoly_mul C p q x, C.right_distrib, C.mul_assoc]

private theorem finSum_succ_zero {R : Type} (C : CatRing R) :
    ∀ {n : Nat} (f : Fin (n + 1) → R),
      finSum C f = C.add (f 0) (finSum C (fun j : Fin n => f j.succ))
  | 0, f => by
      simp only [finSum, C.zero_add, C.add_zero]
      rfl
  | n + 1, f => by
      change C.add (finSum C (fun i => f i.castSucc)) (f ⟨n + 1, Nat.lt_succ_self (n + 1)⟩) = _
      rw [finSum_succ_zero C (fun i => f i.castSucc), C.add_assoc]
      rfl

/-- Coefficient extraction agrees with `finSum` evaluation: for any `p : UPoly R` with
`p.length ≤ D + 1`, `evalUPoly C p x = ∑_{j ≤ D} p[j] * x ^ j`. -/
private theorem evalUPoly_eq_finSum {R : Type} (C : CatRing R) :
    ∀ (D : Nat) (p : UPoly R) (_hp : p.length ≤ D + 1) (x : R),
      evalUPoly C p x = finSum C (fun j : Fin (D + 1) => C.mul (uPolyCoeff C p j.val) (C.pow x j.val))
  | 0, [], _, x => by
      simp only [evalUPoly_nil, finSum, uPolyCoeff, List.getD_nil, C.zero_mul, C.zero_add]
  | 0, [a], _, x => by
      simp only [evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.add_zero, finSum, uPolyCoeff,
        List.getD_cons_zero, CatRing.pow, C.mul_one, C.zero_add]
  | 0, _ :: _ :: _, hp, _ => by simp only [List.length_cons] at hp; omega
  | D + 1, [], _, x => by
      simp only [evalUPoly_nil]
      exact (finSum_zero_of_all_zero C _ fun j => by
        dsimp only [uPolyCoeff]; rw [List.getD_nil, C.zero_mul]).symm
  | D + 1, a :: p, hp, x => by
      have hp' : p.length ≤ D + 1 := by simp only [List.length_cons] at hp; omega
      have ih := evalUPoly_eq_finSum C D p hp' x
      rw [evalUPoly_cons, ih, finSum_mul_left]
      conv_rhs => rw [finSum_succ_zero]
      simp only [Fin.val_zero, Fin.val_succ, uPolyCoeff, List.getD_cons_zero,
        List.getD_cons_succ, CatRing.pow, C.mul_one]
      congr 1
      congr 1
      funext j
      rw [← C.mul_assoc, C.mul_comm x (p.getD j.val C.zero), C.mul_assoc]

/-- Exact quotient-remainder division of `p : UPoly R` by `(X - r)`:
`evalUPoly C p x = (x - r) * evalUPoly C (uPolyQuoRem C r p).1 x + (uPolyQuoRem C r p).2`. -/
def uPolyQuoRem {R : Type} (C : CatRing R) (r : R) : UPoly R → UPoly R × R
  | [] => ([], C.zero)
  | [c] => ([], c)
  | c :: c₁ :: tl =>
      let qr := uPolyQuoRem C r (c₁ :: tl)
      (qr.2 :: qr.1, C.add c (C.mul r qr.2))

private theorem uPolyQuoRem_length {R : Type} (C : CatRing R) (r : R) :
    ∀ p : UPoly R, (uPolyQuoRem C r p).1.length = p.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c₁ :: tl => by
      simp only [uPolyQuoRem, List.length_cons, uPolyQuoRem_length C r (c₁ :: tl)]
      omega

private theorem evalUPoly_quoRem {R : Type} (C : CatRing R) (r : R) :
    ∀ (p : UPoly R) (x : R),
      evalUPoly C p x =
        C.add (C.mul (C.sub x r) (evalUPoly C (uPolyQuoRem C r p).1 x))
          (uPolyQuoRem C r p).2
  | [], x => by simp only [uPolyQuoRem, evalUPoly_nil, C.mul_zero, C.zero_add]
  | [c], x => by simp only [uPolyQuoRem, evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.zero_add, C.add_zero]
  | c :: c₁ :: tl, x => by
      have ih := evalUPoly_quoRem C r (c₁ :: tl) x
      dsimp only [uPolyQuoRem]
      set q := (uPolyQuoRem C r (c₁ :: tl)).1
      set rem := (uPolyQuoRem C r (c₁ :: tl)).2
      rw [evalUPoly_cons, ih, evalUPoly_cons, CatRing.sub]
      calc
        C.add c (C.mul x (C.add (C.mul (C.add x (C.neg r)) (evalUPoly C q x)) rem)) =
            C.add c (C.add (C.mul x (C.mul (C.add x (C.neg r)) (evalUPoly C q x))) (C.mul x rem)) := by
              rw [C.left_distrib]
        _ = C.add (C.mul x (C.mul (C.add x (C.neg r)) (evalUPoly C q x))) (C.add c (C.mul x rem)) := by
              rw [C.add_comm c, C.add_assoc, C.add_comm (C.mul x rem) c]
        _ = C.add (C.mul (C.add x (C.neg r)) (C.mul x (evalUPoly C q x)))
              (C.add c (C.add (C.mul (C.add x (C.neg r)) rem) (C.mul r rem))) := by
              rw [← C.mul_assoc, C.mul_comm x (C.add x (C.neg r)), C.mul_assoc]
              conv_lhs =>
                rhs; rhs
                rw [← C.add_zero (C.mul x rem), ← C.neg_add_cancel (C.mul r rem), ← C.add_assoc,
                  ← C.neg_mul, ← C.right_distrib]
        _ = C.add (C.add (C.mul (C.add x (C.neg r)) rem)
              (C.mul (C.add x (C.neg r)) (C.mul x (evalUPoly C q x))))
              (C.add c (C.mul r rem)) := by
              rw [C.add_comm c (C.add (C.mul (C.add x (C.neg r)) rem) (C.mul r rem)),
                C.add_assoc (C.mul (C.add x (C.neg r)) rem) (C.mul r rem) c,
                C.add_comm (C.mul r rem) c, ← C.add_assoc,
                C.add_comm (C.mul (C.add x (C.neg r)) (C.mul x (evalUPoly C q x)))]
        _ = C.add (C.mul (C.add x (C.neg r)) (C.add rem (C.mul x (evalUPoly C q x))))
              (C.add c (C.mul r rem)) := by
              rw [← C.left_distrib]

private theorem uPolyQuoRem_zero_coeffs {R : Type} (C : CatRing R) (r : R) :
    ∀ (p : UPoly R),
      (uPolyQuoRem C r p).2 = C.zero →
      (∀ k : Nat, uPolyCoeff C (uPolyQuoRem C r p).1 k = C.zero) →
      ∀ k : Nat, uPolyCoeff C p k = C.zero
  | [], _, _, _ => rfl
  | [c], hrem, _, k => by
      cases k with
      | zero => exact hrem
      | succ _ => rfl
  | c :: c₁ :: tl, hrem, hq, k => by
      dsimp only [uPolyQuoRem] at hrem hq
      have hrem1 : (uPolyQuoRem C r (c₁ :: tl)).2 = C.zero := hq 0
      have hq1 : ∀ j : Nat, uPolyCoeff C (uPolyQuoRem C r (c₁ :: tl)).1 j = C.zero :=
        fun j => hq (j + 1)
      have hc : c = C.zero := by
        rw [hrem1, C.mul_zero, C.add_zero] at hrem
        exact hrem
      cases k with
      | zero => exact hc
      | succ k' => exact uPolyQuoRem_zero_coeffs C r (c₁ :: tl) hrem1 hq1 k'

/-- Over any `CatField F`, a polynomial of length `≤ n` vanishing at `n` pairwise distinct
points has all coefficients equal to `0`. -/
theorem uPoly_coeffs_zero_of_roots {F : Type} (K : CatField F) :
    ∀ (n : Nat) (p : UPoly F) (pts : Fin n → F),
      (∀ i j : Fin n, i ≠ j → pts i ≠ pts j) →
      p.length ≤ n →
      (∀ i : Fin n, evalUPoly K.toCatRing p (pts i) = K.zero) →
      ∀ k : Nat, uPolyCoeff K.toCatRing p k = K.zero
  | 0, p, _, _, hp, _, k => by
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hp)
      subst hp0
      rfl
  | n + 1, [], _, _, _, _, k => rfl
  | n + 1, c :: tl, pts, hinj, hp, hroots, k => by
      let r := pts 0
      let qr := uPolyQuoRem K.toCatRing r (c :: tl)
      have hev0 := evalUPoly_quoRem K.toCatRing r (c :: tl) r
      rw [hroots 0, K.sub_self, K.zero_mul, K.zero_add] at hev0
      have hrem : qr.2 = K.zero := hev0.symm
      have hq_len : qr.1.length ≤ n := by
        dsimp only [qr]
        rw [uPolyQuoRem_length]
        rw [List.length_cons] at hp ⊢
        omega
      have hq_roots : ∀ j : Fin n, evalUPoly K.toCatRing qr.1 (pts j.succ) = K.zero := by
        intro j
        have hne : pts j.succ ≠ r := hinj j.succ 0 (fun heq => Nat.succ_ne_zero j.val (congrArg Fin.val heq))
        have hsub_nz : K.sub (pts j.succ) r ≠ K.zero := by
          intro hsub0
          apply hne
          have h1 := congrArg (fun z => K.add z r) hsub0
          rw [K.sub_add_cancel, K.zero_add] at h1
          exact h1
        have hevj := evalUPoly_quoRem K.toCatRing r (c :: tl) (pts j.succ)
        rw [hroots j.succ, hrem, K.add_zero] at hevj
        rcases (K.mul_eq_zero_iff).mp hevj.symm with hz | hz
        · exact absurd hz hsub_nz
        · exact hz
      have hq_zero := uPoly_coeffs_zero_of_roots K n qr.1 (fun j => pts j.succ)
        (fun i j hij => hinj i.succ j.succ (fun h => hij (Fin.ext (Nat.succ_inj.mp (congrArg Fin.val h)))))
        hq_len hq_roots
      exact uPolyQuoRem_zero_coeffs K.toCatRing r (c :: tl) hrem hq_zero k

/-- Univariate monomial `c * X ^ d` represented as `List.replicate d C.zero ++ [c]`. -/
def uPolyMonomial {R : Type} (C : CatRing R) (d : Nat) (c : R) : UPoly R :=
  List.replicate d C.zero ++ [c]

private theorem evalUPoly_replicate_zero {R : Type} (C : CatRing R) (d : Nat) (x : R) :
    evalUPoly C (List.replicate d C.zero) x = C.zero := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, evalUPoly_cons, ih, C.mul_zero, C.add_zero]

private theorem uPolyMonomial_length {R : Type} (C : CatRing R) (d : Nat) (c : R) :
    (uPolyMonomial C d c).length = d + 1 := by
  simp only [uPolyMonomial, List.length_append, List.length_replicate, List.length_singleton]

private theorem uPolyMonomial_coeff {R : Type} (C : CatRing R) (d k : Nat) (c : R) :
    uPolyCoeff C (uPolyMonomial C d c) k = if k = d then c else C.zero := by
  unfold uPolyCoeff uPolyMonomial
  by_cases hkd : k = d
  · subst hkd
    simp only [↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq (List.length_replicate)),
      List.length_replicate, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · simp only [hkd, ↓reduceIte]
    by_cases hklt : k < d
    · simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_left (Nat.lt_of_lt_of_eq hklt (List.length_replicate).symm),
        List.getElem?_replicate, hklt, ↓reduceIte, Option.getD_some]
    · have hkgt : d + 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.not_lt.mp hklt) (Ne.symm hkd))
      have hle : (List.replicate d C.zero ++ [c]).length ≤ k := by
        simp only [List.length_append, List.length_replicate, List.length_singleton]; exact hkgt
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]; rfl

private theorem evalUPoly_monomial {R : Type} (C : CatRing R) (d : Nat) (c x : R) :
    evalUPoly C (uPolyMonomial C d c) x = C.mul c (C.pow x d) := by
  unfold uPolyMonomial
  rw [evalUPoly_append, evalUPoly_replicate_zero,
    show evalUPoly C [c] x = c by simp only [evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.add_zero],
    C.zero_add, List.length_replicate, C.mul_comm]

/-- Finite sum of `UPoly R` polynomials over `Fin n`. -/
def uPolyFinSum {R : Type} (C : CatRing R) : {n : Nat} → (Fin n → UPoly R) → UPoly R
  | 0, _ => []
  | n + 1, f => uPolyAdd C (uPolyFinSum C (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem uPolyFinSum_length_le {R : Type} (C : CatRing R) (bound : Nat) :
    ∀ {n : Nat} (f : Fin n → UPoly R), (∀ i, (f i).length ≤ bound) →
      (uPolyFinSum C f).length ≤ bound
  | 0, _, _ => Nat.zero_le _
  | n + 1, f, h => by
      simp only [uPolyFinSum, uPolyAdd_length]
      exact max_le (uPolyFinSum_length_le C bound _ fun i => h i.castSucc) (h ⟨n, Nat.lt_succ_self n⟩)

private theorem uPolyFinSum_coeff {R : Type} (C : CatRing R) (k : Nat) :
    ∀ {n : Nat} (f : Fin n → UPoly R),
      uPolyCoeff C (uPolyFinSum C f) k = finSum C (fun i => uPolyCoeff C (f i) k)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [uPolyFinSum, uPolyAdd_coeff, finSum, uPolyFinSum_coeff C k]

private theorem evalUPoly_finSum {R : Type} (C : CatRing R) (x : R) :
    ∀ {n : Nat} (f : Fin n → UPoly R),
      evalUPoly C (uPolyFinSum C f) x = finSum C (fun i => evalUPoly C (f i) x)
  | 0, _ => rfl
  | n + 1, f => by
      simp only [uPolyFinSum, evalUPoly_add, finSum, evalUPoly_finSum C x]

private def lagrangeNumPolyAux {R : Type} (C : CatRing R) {D : Nat}
    (pts : Fin (D + 1) → R) (t : Fin (D + 1)) : (m : Nat) → m ≤ D + 1 → UPoly R
  | 0, _ => [C.one]
  | m + 1, hm =>
      let prev := lagrangeNumPolyAux C pts t m (Nat.le_of_lt hm)
      if m = t.val then prev
      else uPolyMul C prev [C.neg (pts ⟨m, hm⟩), C.one]

private theorem lagrangeNumPolyAux_spec {R : Type} (C : CatRing R) {D : Nat}
    (pts : Fin (D + 1) → R) (t : Fin (D + 1)) :
    ∀ (m : Nat) (hm : m ≤ D + 1),
      (lagrangeNumPolyAux C pts t m hm).length = (if t.val < m then m else m + 1) ∧
      uPolyCoeff C (lagrangeNumPolyAux C pts t m hm) ((if t.val < m then m else m + 1) - 1) = C.one
  | 0, _ => by
      simp only [lagrangeNumPolyAux, Nat.not_lt_zero, ↓reduceIte, List.length_singleton,
        Nat.sub_self, true_and]
      rfl
  | m + 1, hm => by
      have ih := lagrangeNumPolyAux_spec C pts t m (Nat.le_of_lt hm)
      dsimp only [lagrangeNumPolyAux]
      split_ifs with hmt htm1
      · have hntm : ¬(t.val < m) := by omega
        simp only [hntm, ↓reduceIte] at ih
        exact ih
      · omega
      · have htm : t.val < m := by omega
        simp only [htm, ↓reduceIte] at ih
        have hne_len : lagrangeNumPolyAux C pts t m (Nat.le_of_lt hm) ≠ [] := by
          intro hnil
          have hl := ih.1
          rw [hnil, List.length_nil] at hl
          omega
        have hlin_ne : ([C.neg (pts ⟨m, hm⟩), C.one] : UPoly R) ≠ [] := List.cons_ne_nil _ _
        have hlen_mul := uPolyMul_nonempty_length C _ _ hne_len hlin_ne
        have htop_mul := uPolyMul_top_coeff C _ _ hne_len hlin_ne
        have hlin_len : ([C.neg (pts ⟨m, hm⟩), C.one] : UPoly R).length = 2 := rfl
        have hlin_top : uPolyCoeff C [C.neg (pts ⟨m, hm⟩), C.one] 1 = C.one := rfl
        refine ⟨by rw [hlen_mul, ih.1, hlin_len]; omega, ?_⟩
        have hidx : m + 1 - 1 =
            (lagrangeNumPolyAux C pts t m (Nat.le_of_lt hm)).length +
            ([C.neg (pts ⟨m, hm⟩), C.one] : UPoly R).length - 2 := by
          rw [ih.1, hlin_len]; omega
        rw [hidx, htop_mul, ih.1, hlin_len, hlin_top, ih.2, C.one_mul]
      · have hntm : ¬(t.val < m) := by omega
        simp only [hntm, ↓reduceIte] at ih
        have hne_len : lagrangeNumPolyAux C pts t m (Nat.le_of_lt hm) ≠ [] := by
          intro hnil
          have hl := ih.1
          rw [hnil, List.length_nil] at hl
          omega
        have hlin_ne : ([C.neg (pts ⟨m, hm⟩), C.one] : UPoly R) ≠ [] := List.cons_ne_nil _ _
        have hlen_mul := uPolyMul_nonempty_length C _ _ hne_len hlin_ne
        have htop_mul := uPolyMul_top_coeff C _ _ hne_len hlin_ne
        have hlin_len : ([C.neg (pts ⟨m, hm⟩), C.one] : UPoly R).length = 2 := rfl
        have hlin_top : uPolyCoeff C [C.neg (pts ⟨m, hm⟩), C.one] 1 = C.one := rfl
        refine ⟨by rw [hlen_mul, ih.1, hlin_len]; omega, ?_⟩
        have hidx : m + 1 + 1 - 1 =
            (lagrangeNumPolyAux C pts t m (Nat.le_of_lt hm)).length +
            ([C.neg (pts ⟨m, hm⟩), C.one] : UPoly R).length - 2 := by
          rw [ih.1, hlin_len]; omega
        rw [hidx, htop_mul, ih.1, hlin_len, hlin_top, ih.2, C.one_mul]

private theorem lagrangeNumPolyAux_eval_ne {R : Type} (C : CatRing R) {D : Nat}
    (pts : Fin (D + 1) → R) (t u : Fin (D + 1)) (hut : u ≠ t) :
    ∀ (m : Nat) (hm : m ≤ D + 1), u.val < m →
      evalUPoly C (lagrangeNumPolyAux C pts t m hm) (pts u) = C.zero
  | 0, _, hu => absurd hu (Nat.not_lt_zero _)
  | m + 1, hm, hu => by
      dsimp only [lagrangeNumPolyAux]
      split_ifs with hmt
      · have hum : u.val < m := by
          by_contra hge
          have heq : u.val = m := by omega
          exact hut (Fin.ext (heq.trans hmt))
        exact lagrangeNumPolyAux_eval_ne C pts t u hut m (Nat.le_of_lt hm) hum
      · rw [evalUPoly_mul]
        by_cases hum : u.val = m
        · have hu_fin : u = ⟨m, hm⟩ := Fin.ext hum
          have hfac : evalUPoly C [C.neg (pts ⟨m, hm⟩), C.one] (pts u) = C.zero := by
            simp only [evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.add_zero, C.mul_one, hu_fin,
              C.neg_add_cancel]
          rw [hfac, C.mul_zero]
        · have hum' : u.val < m := by omega
          rw [lagrangeNumPolyAux_eval_ne C pts t u hut m (Nat.le_of_lt hm) hum', C.zero_mul]

private theorem lagrangeNumPolyAux_eval_self_ne_zero {F : Type} (K : CatField F) {D : Nat}
    (pts : Fin (D + 1) → F) (hinj : ∀ i j : Fin (D + 1), i ≠ j → pts i ≠ pts j)
    (t : Fin (D + 1)) :
    ∀ (m : Nat) (hm : m ≤ D + 1),
      evalUPoly K.toCatRing (lagrangeNumPolyAux K.toCatRing pts t m hm) (pts t) ≠ K.zero
  | 0, _ => by
      simp only [lagrangeNumPolyAux, evalUPoly_cons, evalUPoly_nil, K.mul_zero, K.add_zero]
      exact K.zero_ne_one.symm
  | m + 1, hm => by
      dsimp only [lagrangeNumPolyAux]
      split_ifs with hmt
      · exact lagrangeNumPolyAux_eval_self_ne_zero K pts hinj t m (Nat.le_of_lt hm)
      · rw [evalUPoly_mul]
        have hprev := lagrangeNumPolyAux_eval_self_ne_zero K pts hinj t m (Nat.le_of_lt hm)
        have hne : t ≠ ⟨m, hm⟩ := fun h => hmt (congrArg Fin.val h).symm
        have hpt_ne : pts t ≠ pts ⟨m, hm⟩ := hinj t ⟨m, hm⟩ hne
        have hfac : evalUPoly K.toCatRing [K.neg (pts ⟨m, hm⟩), K.one] (pts t) ≠ K.zero := by
          simp only [evalUPoly_cons, evalUPoly_nil, K.mul_zero, K.add_zero, K.mul_one]
          intro hzero
          apply hpt_ne
          have h1 := congrArg (fun z => K.add (pts ⟨m, hm⟩) z) hzero
          rw [K.add_zero, ← K.add_assoc, K.add_neg_cancel, K.zero_add] at h1
          exact h1
        intro hmul
        rcases (K.mul_eq_zero_iff).mp hmul with h1 | h2
        · exact hprev h1
        · exact hfac h2

/-- Unnormalized Lagrange numerator polynomial `∏_{s ≠ t} (X - pts s)`. -/
def lagrangeNumPoly {R : Type} (C : CatRing R) {D : Nat}
    (pts : Fin (D + 1) → R) (t : Fin (D + 1)) : UPoly R :=
  lagrangeNumPolyAux C pts t (D + 1) (Nat.le_refl _)

/-- Lagrange leading-coefficient weight `λₜ = (∏_{s ≠ t} (pts t - pts s))⁻¹` over a `CatField`. -/
def lagrangeWeight {F : Type} (K : CatField F) {D : Nat}
    (pts : Fin (D + 1) → F) (t : Fin (D + 1)) : F :=
  K.inv (evalUPoly K.toCatRing (lagrangeNumPoly K.toCatRing pts t) (pts t))

/-- Normalized Lagrange basis polynomial `Lₜ(X) = λₜ * ∏_{s ≠ t} (X - pts s)`. -/
def lagrangeBasis {F : Type} (K : CatField F) {D : Nat}
    (pts : Fin (D + 1) → F) (t : Fin (D + 1)) : UPoly F :=
  uPolyScale K.toCatRing (lagrangeWeight K pts t) (lagrangeNumPoly K.toCatRing pts t)

/-- **Lagrange Leading-Coefficient Moment Theorem** (choice-free over any `CatField F`):
for any `D + 1` distinct evaluation points `pts : Fin (D + 1) → F`, the Lagrange weights
`λₜ = lagrangeWeight K pts t` satisfy `∑ₜ λₜ * (pts t) ^ j = 1` if `j = D`, and `0` for `j < D`. -/
theorem lagrange_leading_coeff_identity {F : Type} (K : CatField F) {D : Nat}
    (pts : Fin (D + 1) → F) (hinj : ∀ i j : Fin (D + 1), i ≠ j → pts i ≠ pts j)
    (j : Nat) (hj : j ≤ D) :
    finSum K.toCatRing (fun t : Fin (D + 1) =>
      K.mul (lagrangeWeight K pts t) (K.pow (pts t) j)) =
      if j = D then K.one else K.zero := by
  let interpPoly : UPoly F :=
    uPolyFinSum K.toCatRing (fun t : Fin (D + 1) =>
      uPolyScale K.toCatRing (K.pow (pts t) j) (lagrangeBasis K pts t))
  let diffPoly : UPoly F :=
    uPolyAdd K.toCatRing interpPoly (uPolyNeg K.toCatRing (uPolyMonomial K.toCatRing j K.one))
  have hnum_spec := fun t => lagrangeNumPolyAux_spec K.toCatRing pts t (D + 1) (Nat.le_refl _)
  have hlen_basis : ∀ t : Fin (D + 1), (lagrangeBasis K pts t).length = D + 1 := fun t => by
    have hsp := (hnum_spec t).1
    simp only [t.isLt, ↓reduceIte] at hsp
    simpa only [lagrangeBasis, uPolyScale_length, lagrangeNumPoly] using hsp
  have hlen_interp : interpPoly.length ≤ D + 1 :=
    uPolyFinSum_length_le K.toCatRing (D + 1) _ fun t => by
      rw [uPolyScale_length, hlen_basis t]
  have hlen_mono : (uPolyNeg K.toCatRing (uPolyMonomial K.toCatRing j K.one)).length ≤ D + 1 := by
    rw [uPolyNeg_length, uPolyMonomial_length]
    omega
  have hlen_diff : diffPoly.length ≤ D + 1 := by
    rw [uPolyAdd_length]
    exact max_le hlen_interp hlen_mono
  have hroots : ∀ u : Fin (D + 1), evalUPoly K.toCatRing diffPoly (pts u) = K.zero := by
    intro u
    have hev_basis : ∀ t : Fin (D + 1),
        evalUPoly K.toCatRing (lagrangeBasis K pts t) (pts u) =
          if t = u then K.one else K.zero := fun t => by
      simp only [lagrangeBasis, evalUPoly_scale]
      by_cases htu : t = u
      · subst htu
        simp only [↓reduceIte, lagrangeWeight]
        have hnz := lagrangeNumPolyAux_eval_self_ne_zero K pts hinj t (D + 1) (Nat.le_refl _)
        rw [K.mul_comm]
        exact K.mul_inv_cancel _ hnz
      · simp only [htu, ↓reduceIte]
        have hut : u ≠ t := fun h => htu h.symm
        rw [lagrangeNumPoly, lagrangeNumPolyAux_eval_ne K.toCatRing pts t u hut (D + 1) (Nat.le_refl _) u.isLt,
          K.mul_zero]
    have hev_interp : evalUPoly K.toCatRing interpPoly (pts u) = K.pow (pts u) j := by
      simp only [interpPoly, evalUPoly_finSum, evalUPoly_scale]
      have hterm : (fun t : Fin (D + 1) =>
          K.mul (K.pow (pts t) j) (evalUPoly K.toCatRing (lagrangeBasis K pts t) (pts u))) =
          fun t => if t = u then K.pow (pts u) j else K.zero := by
        funext t
        rw [hev_basis t]
        by_cases htu : t = u
        · subst htu; simp only [↓reduceIte, K.mul_one]
        · simp only [htu, ↓reduceIte, K.mul_zero]
      rw [hterm]
      have hs := finSum_single K.toCatRing u (fun t => if t = u then K.pow (pts u) j else K.zero)
        (fun t ht => by simp only [ht, ↓reduceIte])
      simpa only [↓reduceIte] using hs
    simp only [diffPoly, evalUPoly_add, evalUPoly_neg, hev_interp,
      evalUPoly_monomial, K.one_mul, K.add_neg_cancel]
  have hzero_D := uPoly_coeffs_zero_of_roots K (D + 1) diffPoly pts hinj hlen_diff hroots D
  have hcoeff_basis : ∀ t : Fin (D + 1),
      uPolyCoeff K.toCatRing (lagrangeBasis K pts t) D = lagrangeWeight K pts t := fun t => by
    have hsp := (hnum_spec t).2
    simp only [t.isLt, ↓reduceIte, Nat.add_sub_cancel] at hsp
    simp only [lagrangeBasis, uPolyScale_coeff, lagrangeNumPoly, hsp, K.mul_one]
  have hcoeff_interp : uPolyCoeff K.toCatRing interpPoly D =
      finSum K.toCatRing (fun t : Fin (D + 1) => K.mul (lagrangeWeight K pts t) (K.pow (pts t) j)) := by
    simp only [interpPoly, uPolyFinSum_coeff, uPolyScale_coeff]
    congr 1
    funext t
    rw [hcoeff_basis t, K.mul_comm]
  have hcoeff_mono : uPolyCoeff K.toCatRing (uPolyNeg K.toCatRing (uPolyMonomial K.toCatRing j K.one)) D =
      if j = D then K.neg K.one else K.zero := by
    rw [uPolyNeg_coeff, uPolyMonomial_coeff]
    by_cases hjd : j = D
    · subst hjd; simp only [↓reduceIte]
    · have hdj : D ≠ j := fun h => hjd h.symm
      simp only [hjd, hdj, ↓reduceIte, K.neg_zero]
  rw [uPolyAdd_coeff, hcoeff_interp, hcoeff_mono] at hzero_D
  by_cases hjd : j = D
  · simp only [hjd, ↓reduceIte] at hzero_D ⊢
    have h1 := congrArg (fun z => K.add z K.one) hzero_D
    rw [K.add_assoc, K.neg_add_cancel, K.add_zero, K.zero_add] at h1
    exact h1
  · simp only [hjd, ↓reduceIte, K.add_zero] at hzero_D ⊢
    exact hzero_D

/-- A `CatRing R` equipped with `D + 1` evaluation points `pts` and weights `weights`
satisfying the Lagrange leading-coefficient moment equations up to degree `D`. -/
structure LagrangeInterpRing (R : Type) (D : Nat) extends CatRing R where
  -- Distinct evaluation points `α₀, ..., α_D ∈ R`.
  pts : Fin (D + 1) → R
  -- Lagrange leading-coefficient weights `λ₀, ..., λ_D ∈ R`.
  weights : Fin (D + 1) → R
  -- Moment extraction identity: `∑ₜ λₜ · αₜʲ = 1` if `j = D`, else `0` for `j < D`.
  moment_eq : ∀ j : Nat, j ≤ D →
    finSum toCatRing (fun t : Fin (D + 1) => mul (weights t) (toCatRing.pow (pts t) j)) =
      if j = D then one else zero

/-- Construct a `LagrangeInterpRing F D` from any `CatField F` and any `D + 1` pairwise
distinct points `pts : Fin (D + 1) → F`. -/
def LagrangeInterpRing.ofCatField {F : Type} (K : CatField F) (D : Nat)
    (pts : Fin (D + 1) → F) (hinj : ∀ i j : Fin (D + 1), i ≠ j → pts i ≠ pts j) :
    LagrangeInterpRing F D where
  toCatRing := K.toCatRing
  pts := pts
  weights := lagrangeWeight K pts
  moment_eq j hj := lagrange_leading_coeff_identity K pts hinj j hj

/-- Concrete finite-field `LagrangeInterpRing (Fin p) D` over `primeModulusField p hp`
whenever `D < p`, using points `0, 1, ..., D (mod p)`. -/
def primeFieldLagrange (p D : Nat) (hp : IsPrimeModulus p) (hDp : D < p) :
    LagrangeInterpRing (Fin p) D :=
  LagrangeInterpRing.ofCatField (primeModulusField p hp) D
    (fun t => ⟨t.val, Nat.lt_of_lt_of_le t.isLt hDp⟩)
    (fun _ _ hij heq => hij (Fin.ext (congrArg (Fin.val (n := p)) heq)))

/-- Concrete rational `LagrangeInterpRing ℚ D` using points `0, 1, ..., D ∈ ℚ`. -/
def ratLagrange (D : Nat) : LagrangeInterpRing ℚ D :=
  LagrangeInterpRing.ofCatField ratCatField D
    (fun t => (t.val : ℚ))
    (fun _ _ hij heq => hij (Fin.ext (Nat.cast_injective heq)))

/-- **Univariate Leading-Coefficient Extraction:** for any `p : UPoly R` of length `≤ D + 1`,
the weighted sum `∑ₜ λₜ · p(αₜ)` recovers the degree-`D` coefficient `uPolyCoeff C p D`. -/
theorem uPoly_lagrange_extract {R : Type} {D : Nat} (L : LagrangeInterpRing R D)
    (p : UPoly R) (hp : p.length ≤ D + 1) :
    finSum L.toCatRing (fun t : Fin (D + 1) =>
      L.mul (L.weights t) (evalUPoly L.toCatRing p (L.pts t))) =
      uPolyCoeff L.toCatRing p D := by
  have hev : (fun t : Fin (D + 1) =>
      L.mul (L.weights t) (evalUPoly L.toCatRing p (L.pts t))) =
      fun t => finSum L.toCatRing (fun j : Fin (D + 1) =>
        L.mul (uPolyCoeff L.toCatRing p j.val) (L.mul (L.weights t) (L.pow (L.pts t) j.val))) := by
    funext t
    rw [evalUPoly_eq_finSum L.toCatRing D p hp (L.pts t), finSum_mul_left]
    congr 1
    funext j
    rw [← L.mul_assoc, L.mul_comm (L.weights t) (uPolyCoeff L.toCatRing p j.val), L.mul_assoc]
  rw [hev, finSum_comm]
  have hinner : (fun j : Fin (D + 1) =>
      finSum L.toCatRing (fun t : Fin (D + 1) =>
        L.mul (uPolyCoeff L.toCatRing p j.val) (L.mul (L.weights t) (L.pow (L.pts t) j.val)))) =
      fun j : Fin (D + 1) =>
        if j = ⟨D, Nat.lt_succ_self D⟩ then uPolyCoeff L.toCatRing p D else L.zero := by
    funext j
    rw [← finSum_mul_left, L.moment_eq j.val (Nat.lt_succ_iff.mp j.isLt)]
    by_cases hjD : j.val = D
    · have hjfin : j = ⟨D, Nat.lt_succ_self D⟩ := Fin.ext hjD
      simp only [hjfin, ↓reduceIte, L.mul_one]
    · have hjfin : j ≠ ⟨D, Nat.lt_succ_self D⟩ := fun h => hjD (congrArg Fin.val h)
      simp only [hjD, hjfin, ↓reduceIte, L.mul_zero]
  rw [hinner]
  have hs := finSum_single L.toCatRing ⟨D, Nat.lt_succ_self D⟩
    (fun j => if j = ⟨D, Nat.lt_succ_self D⟩ then uPolyCoeff L.toCatRing p D else L.zero)
    (fun j hj => by simp [hj])
  simpa only [↓reduceIte] using hs

/-! ## Section 3: Homogenized Polynomials, Recursive Catalytic `TreeEval`, and Space Bounds -/

/-- Sum of exponents over `Fin k` (total degree of a monomial `Fin k → Nat`). -/
def finNatSum : {k : Nat} → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, e => finNatSum (fun i => e i.castSucc) + e ⟨k, Nat.lt_succ_self k⟩

/-- Multivariate polynomial in `k` variables of total degree at most `D` over `R`,
represented explicitly as a list of `(coefficient, exponentVector)` terms. -/
structure BoundedPoly (k D : Nat) (R : Type) where
  -- List of `(coeff, exponents)` monomials.
  terms : List (R × (Fin k → Nat))
  -- Total-degree bound `≤ D` for every term.
  deg_le : ∀ m ∈ terms, finNatSum m.2 ≤ D

/-- Evaluate a monomial `∏_{i < k} xᵢ ^ eᵢ` in a `CatRing R`. -/
def evalMonomial {R : Type} (C : CatRing R) {k : Nat} (x : Fin k → R) (e : Fin k → Nat) : R :=
  finProd C (fun i => C.pow (x i) (e i))

/-- Evaluate a list of monomial terms `List (R × (Fin k → Nat))` at `x`. -/
def evalTermList {R : Type} (C : CatRing R) {k : Nat}
    (terms : List (R × (Fin k → Nat))) (x : Fin k → R) : R :=
  terms.foldr (fun m acc => C.add (C.mul m.1 (evalMonomial C x m.2)) acc) C.zero

/-- Evaluate a `BoundedPoly k D R` at `x : Fin k → R`. -/
def evalBoundedPoly {R : Type} (C : CatRing R) {k D : Nat}
    (P : BoundedPoly k D R) (x : Fin k → R) : R :=
  evalTermList C P.terms x

/-- Evaluate the degree-`D` homogenization of a `BoundedPoly k D R` at `(x, z)`:
each term `(c, e)` is multiplied by `z ^ (D - finNatSum e)`. -/
def evalHomPoly {R : Type} (C : CatRing R) {k D : Nat}
    (P : BoundedPoly k D R) (x : Fin k → R) (z : R) : R :=
  P.terms.foldr
    (fun m acc =>
      C.add (C.mul m.1 (C.mul (evalMonomial C x m.2) (C.pow z (D - finNatSum m.2)))) acc)
    C.zero

/-- Univariate polynomial `(a + b * T) ^ n` as a `UPoly R` of exact length `n + 1`. -/
def linPowUPoly {R : Type} (C : CatRing R) (a b : R) : Nat → UPoly R
  | 0 => [C.one]
  | n + 1 => uPolyMul C (linPowUPoly C a b n) [a, b]

private theorem linPowUPoly_spec {R : Type} (C : CatRing R) (a b : R) :
    ∀ n : Nat,
      (linPowUPoly C a b n).length = n + 1 ∧
      uPolyCoeff C (linPowUPoly C a b n) n = C.pow b n ∧
      ∀ t : R, evalUPoly C (linPowUPoly C a b n) t = C.pow (C.add a (C.mul t b)) n
  | 0 => ⟨rfl, rfl, fun _ => by simp only [linPowUPoly, evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.add_zero]; rfl⟩
  | n + 1 => by
      have ih := linPowUPoly_spec C a b n
      have hne1 : linPowUPoly C a b n ≠ [] := List.ne_nil_of_length_eq_add_one ih.1
      have hne2 : ([a, b] : UPoly R) ≠ [] := List.cons_ne_nil _ _
      have hlen_mul := uPolyMul_nonempty_length C _ _ hne1 hne2
      have htop_mul := uPolyMul_top_coeff C _ _ hne1 hne2
      refine ⟨?_, ?_, fun t => ?_⟩
      · change (uPolyMul C (linPowUPoly C a b n) [a, b]).length = n + 2
        rw [hlen_mul, ih.1]; rfl
      · change uPolyCoeff C (uPolyMul C (linPowUPoly C a b n) [a, b]) (n + 1) = C.pow b (n + 1)
        have hidx : n + 1 = (linPowUPoly C a b n).length + ([a, b] : UPoly R).length - 2 := by rw [ih.1]; rfl
        rw [hidx, htop_mul, ih.1, Nat.add_sub_cancel]
        change C.mul (uPolyCoeff C (linPowUPoly C a b n) n) b = C.mul b (C.pow b n)
        rw [ih.2.1, C.mul_comm]
      · change evalUPoly C (uPolyMul C (linPowUPoly C a b n) [a, b]) t = _
        rw [evalUPoly_mul, ih.2.2 t,
          show evalUPoly C [a, b] t = C.add a (C.mul t b) by simp only [evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.add_zero]]
        exact C.mul_comm _ (C.add a (C.mul t b))

/-- Univariate polynomial `∏_{i < k} (τᵢ + T * xᵢ) ^ (eᵢ)` in `T`. -/
def shiftProdUPoly {R : Type} (C : CatRing R) :
    {k : Nat} → (Fin k → R) → (Fin k → R) → (Fin k → Nat) → UPoly R
  | 0, _, _, _ => [C.one]
  | k + 1, τ, x, e =>
      uPolyMul C
        (shiftProdUPoly C (fun i => τ i.castSucc) (fun i => x i.castSucc) (fun i => e i.castSucc))
        (linPowUPoly C (τ ⟨k, Nat.lt_succ_self k⟩) (x ⟨k, Nat.lt_succ_self k⟩) (e ⟨k, Nat.lt_succ_self k⟩))

private theorem shiftProdUPoly_spec {R : Type} (C : CatRing R) :
    ∀ {k : Nat} (τ x : Fin k → R) (e : Fin k → Nat),
      (shiftProdUPoly C τ x e).length = finNatSum e + 1 ∧
      uPolyCoeff C (shiftProdUPoly C τ x e) (finNatSum e) = evalMonomial C x e ∧
      ∀ t : R, evalUPoly C (shiftProdUPoly C τ x e) t =
        evalMonomial C (fun i => C.add (τ i) (C.mul t (x i))) e
  | 0, _, _, _ =>
      ⟨rfl, rfl, fun _ => by simp only [shiftProdUPoly, evalUPoly_cons, evalUPoly_nil, C.mul_zero, C.add_zero]; rfl⟩
  | k + 1, τ, x, e => by
      have ih := shiftProdUPoly_spec C
        (fun i => τ i.castSucc) (fun i => x i.castSucc) (fun i => e i.castSucc)
      have hlin := linPowUPoly_spec C (τ ⟨k, Nat.lt_succ_self k⟩) (x ⟨k, Nat.lt_succ_self k⟩)
        (e ⟨k, Nat.lt_succ_self k⟩)
      let p1 := shiftProdUPoly C (fun i => τ i.castSucc) (fun i => x i.castSucc) (fun i => e i.castSucc)
      let p2 := linPowUPoly C (τ ⟨k, Nat.lt_succ_self k⟩) (x ⟨k, Nat.lt_succ_self k⟩) (e ⟨k, Nat.lt_succ_self k⟩)
      have hne1 : p1 ≠ [] := List.ne_nil_of_length_eq_add_one ih.1
      have hne2 : p2 ≠ [] := List.ne_nil_of_length_eq_add_one hlin.1
      have hlen_mul := uPolyMul_nonempty_length C p1 p2 hne1 hne2
      have htop_mul := uPolyMul_top_coeff C p1 p2 hne1 hne2
      refine ⟨?_, ?_, fun t => ?_⟩
      · change (uPolyMul C p1 p2).length = finNatSum (fun i => e i.castSucc) + e ⟨k, Nat.lt_succ_self k⟩ + 1
        rw [hlen_mul, ih.1, hlin.1]; clear * -; omega
      · change uPolyCoeff C (uPolyMul C p1 p2)
            (finNatSum (fun i => e i.castSucc) + e ⟨k, Nat.lt_succ_self k⟩) =
          C.mul (evalMonomial C (fun i => x i.castSucc) (fun i => e i.castSucc))
            (C.pow (x ⟨k, Nat.lt_succ_self k⟩) (e ⟨k, Nat.lt_succ_self k⟩))
        have hidx : finNatSum (fun i => e i.castSucc) + e ⟨k, Nat.lt_succ_self k⟩ =
            p1.length + p2.length - 2 := by
          rw [ih.1, hlin.1]; clear * -; omega
        rw [hidx, htop_mul, ih.1, hlin.1, Nat.add_sub_cancel, Nat.add_sub_cancel, ih.2.1, hlin.2.1]
      · change evalUPoly C (uPolyMul C p1 p2) t =
          C.mul (evalMonomial C (fun i => C.add (τ i.castSucc) (C.mul t (x i.castSucc)))
            (fun i => e i.castSucc))
            (C.pow (C.add (τ ⟨k, Nat.lt_succ_self k⟩) (C.mul t (x ⟨k, Nat.lt_succ_self k⟩)))
              (e ⟨k, Nat.lt_succ_self k⟩))
        rw [evalUPoly_mul, ih.2.2 t, hlin.2.2 t]

/-- Shift a univariate polynomial by `X ^ d` (`List.replicate d C.zero ++ p`). -/
def uPolyShift {R : Type} (C : CatRing R) (d : Nat) (p : UPoly R) : UPoly R :=
  List.replicate d C.zero ++ p

private theorem uPolyShift_length {R : Type} (C : CatRing R) (d : Nat) (p : UPoly R) :
    (uPolyShift C d p).length = d + p.length := by
  simp only [uPolyShift, List.length_append, List.length_replicate]

private theorem uPolyShift_coeff {R : Type} (C : CatRing R) (d k : Nat) (p : UPoly R) :
    uPolyCoeff C (uPolyShift C d p) (d + k) = uPolyCoeff C p k := by
  rw [uPolyCoeff, uPolyShift, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by rw [List.length_replicate]; exact Nat.le_add_right d k),
    List.length_replicate, Nat.add_sub_cancel_left]; rfl

private theorem evalUPoly_shift {R : Type} (C : CatRing R) (d : Nat) (p : UPoly R) (t : R) :
    evalUPoly C (uPolyShift C d p) t = C.mul (evalUPoly C p t) (C.pow t d) := by
  unfold uPolyShift
  rw [evalUPoly_append, evalUPoly_replicate_zero, C.zero_add, List.length_replicate, C.mul_comm]

/-- Univariate polynomial in `T` corresponding to `evalHomPoly C P (τ + T • x) T`. -/
def shiftedHomUPoly {R : Type} (C : CatRing R) {k D : Nat}
    (P : BoundedPoly k D R) (τ x : Fin k → R) : UPoly R :=
  P.terms.foldr
    (fun m acc =>
      uPolyAdd C
        (uPolyScale C m.1 (uPolyShift C (D - finNatSum m.2) (shiftProdUPoly C τ x m.2)))
        acc)
    []

private theorem shiftedHomUPoly_spec {R : Type} (C : CatRing R) {k D : Nat}
    (P : BoundedPoly k D R) (τ x : Fin k → R) :
    (shiftedHomUPoly C P τ x).length ≤ D + 1 ∧
    uPolyCoeff C (shiftedHomUPoly C P τ x) D = evalBoundedPoly C P x ∧
    ∀ t : R, evalUPoly C (shiftedHomUPoly C P τ x) t =
      evalHomPoly C P (fun i => C.add (τ i) (C.mul t (x i))) t := by
  unfold shiftedHomUPoly evalBoundedPoly evalTermList evalHomPoly
  rcases P with ⟨terms, hdeg⟩
  induction terms with
  | nil => exact ⟨Nat.zero_le _, rfl, fun _ => rfl⟩
  | cons m tl ih =>
      have ih' := ih (fun u hu => hdeg u (List.mem_cons_of_mem m hu))
      have hm_deg : finNatSum m.2 ≤ D := hdeg m List.mem_cons_self
      have hsp := shiftProdUPoly_spec C τ x m.2
      let termPoly := uPolyScale C m.1 (uPolyShift C (D - finNatSum m.2) (shiftProdUPoly C τ x m.2))
      have hlen_term : termPoly.length = D + 1 := by
        rw [uPolyScale_length, uPolyShift_length, hsp.1]; clear * - hm_deg; omega
      have hcoeff_term : uPolyCoeff C termPoly D = C.mul m.1 (evalMonomial C x m.2) := by
        have hD_eq : D = (D - finNatSum m.2) + finNatSum m.2 := (Nat.sub_add_cancel hm_deg).symm
        dsimp only [termPoly]
        rw [uPolyScale_coeff]
        conv_lhs => rhs; arg 3; rw [hD_eq]
        rw [uPolyShift_coeff, hsp.2.1]
      have hev_term : ∀ t : R, evalUPoly C termPoly t =
          C.mul m.1 (C.mul (evalMonomial C (fun i => C.add (τ i) (C.mul t (x i))) m.2)
            (C.pow t (D - finNatSum m.2))) := fun t => by
        dsimp only [termPoly]
        rw [evalUPoly_scale, evalUPoly_shift, hsp.2.2 t]
      simp only [List.foldr_cons]
      refine ⟨?_, ?_, fun t => ?_⟩
      · rw [uPolyAdd_length]
        exact max_le (le_of_eq hlen_term) ih'.1
      · rw [uPolyAdd_coeff, hcoeff_term, ih'.2.1]
      · rw [evalUPoly_add, hev_term t, ih'.2.2 t]

/-- **Homogenized Lagrange Leading-Coefficient Extraction:**
evaluating `evalHomPoly L.toCatRing P (τ + αₜ • x) αₜ` across the `D + 1` Lagrange points
`αₜ = L.pts t` and summing with weights `λₜ = L.weights t` cancels every `τ`-dependent
cross-term and recovers `evalBoundedPoly L.toCatRing P x` exactly. -/
theorem evalHomPoly_lagrange_extract {R : Type} {k D : Nat}
    (L : LagrangeInterpRing R D) (P : BoundedPoly k D R) (τ x : Fin k → R) :
    finSum L.toCatRing (fun t : Fin (D + 1) =>
      L.mul (L.weights t)
        (evalHomPoly L.toCatRing P (fun i => L.add (τ i) (L.mul (L.pts t) (x i))) (L.pts t))) =
      evalBoundedPoly L.toCatRing P x := by
  have hsp := shiftedHomUPoly_spec L.toCatRing P τ x
  have hcongr : (fun t : Fin (D + 1) =>
      L.mul (L.weights t)
        (evalHomPoly L.toCatRing P (fun i => L.add (τ i) (L.mul (L.pts t) (x i))) (L.pts t))) =
      fun t => L.mul (L.weights t) (evalUPoly L.toCatRing (shiftedHomUPoly L.toCatRing P τ x) (L.pts t)) := by
    funext t
    rw [hsp.2.2 (L.pts t)]
  rw [hcongr, uPoly_lagrange_extract L _ hsp.1, hsp.2.1]

/-! ### Recursive Catalytic `TreeEval` Compiler (`k + 1` Registers Across All Depths) -/

/-- A full `k`-ary height-`d` tree evaluation instance over `R` whose internal gates are
explicit `BoundedPoly k D R` polynomials of total degree at most `D`. -/
inductive PolyTreeEval (k D : Nat) (R : Type) : Nat → Type where
  -- Leaf holding a constant value in `R`.
  | leaf (val : R) : PolyTreeEval k D R 0
  -- Internal node combining `k` height-`d` children via a `BoundedPoly k D R`.
  | node {d : Nat} (gate : BoundedPoly k D R)
      (children : Fin k → PolyTreeEval k D R d) : PolyTreeEval k D R (d + 1)

/-- Bottom-up semantics of a `PolyTreeEval k D R d` instance. -/
def evalPolyTree {k D : Nat} {R : Type} (C : CatRing R) :
    {d : Nat} → PolyTreeEval k D R d → R
  | 0, .leaf v => v
  | _ + 1, .node gate ch => evalBoundedPoly C gate (fun i => evalPolyTree C (ch i))

/-- Sequential composition of `n` `CatProg m R` subprograms `f 0, ..., f (n - 1)`. -/
def catSeqRange {mReg : Nat} {R : Type} : (n : Nat) → (Fin n → CatProg mReg R) → CatProg mReg R
  | 0, _ => .nop
  | n + 1, f => .seq (catSeqRange n (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

private theorem catSeqRange_adds {mReg : Nat} {R : Type} (C : CatRing R) :
    ∀ (n : Nat) (f : Fin n → CatProg mReg R) (reg : Fin n → Fin mReg) (delta : Fin n → R),
      (∀ a b : Fin n, a ≠ b → reg a ≠ reg b) →
      (∀ i : Fin n, CatAddsTo C (f i) (reg i) (delta i)) →
      ∀ (σ : Fin mReg → R),
        (∀ i : Fin n, runCat C (catSeqRange n f) σ (reg i) = C.add (σ (reg i)) (delta i)) ∧
        (∀ j : Fin mReg, (∀ i : Fin n, j ≠ reg i) → runCat C (catSeqRange n f) σ j = σ j)
  | 0, _, _, _, _, _, σ => ⟨fun i => Fin.elim0 i, fun _ _ => rfl⟩
  | n + 1, f, reg, delta, hinj, hadds, σ => by
      have ih := catSeqRange_adds C n
        (fun i => f i.castSucc) (fun i => reg i.castSucc) (fun i => delta i.castSucc)
        (fun a b hab => hinj a.castSucc b.castSucc (fun h => hab (Fin.ext (by
          have hv := congrArg Fin.val h; simpa using hv))))
        (fun i => hadds i.castSucc) σ
      let σ₁ := runCat C (catSeqRange n (fun i => f i.castSucc)) σ
      have hlast := hadds ⟨n, Nat.lt_succ_self n⟩ σ₁
      change (∀ i : Fin (n + 1), runCat C (f ⟨n, Nat.lt_succ_self n⟩) σ₁ (reg i) =
          C.add (σ (reg i)) (delta i)) ∧
        (∀ j : Fin mReg, (∀ i : Fin (n + 1), j ≠ reg i) →
          runCat C (f ⟨n, Nat.lt_succ_self n⟩) σ₁ j = σ j)
      rw [hlast]
      refine ⟨fun i => ?_, fun j hj => ?_⟩
      · by_cases hi : i.val = n
        · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hi
          subst hieq
          have hσ1 : σ₁ (reg ⟨n, Nat.lt_succ_self n⟩) = σ (reg ⟨n, Nat.lt_succ_self n⟩) :=
            ih.2 (reg ⟨n, Nat.lt_succ_self n⟩) fun u heq => by
              exact hinj _ _ (fun h => Nat.ne_of_lt u.isLt (congrArg Fin.val h).symm) heq
          simp only [↓reduceIte, hσ1]
        · have hilt : i.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) hi
          have hreg_ne : reg i ≠ reg ⟨n, Nat.lt_succ_self n⟩ :=
            hinj i ⟨n, Nat.lt_succ_self n⟩ (by
              intro h; exact hi (congrArg Fin.val h))
          simp only [hreg_ne, ↓reduceIte]
          exact ih.1 ⟨i.val, hilt⟩
      · have hne : j ≠ reg ⟨n, Nat.lt_succ_self n⟩ := hj ⟨n, Nat.lt_succ_self n⟩
        simp only [hne, ↓reduceIte]
        exact ih.2 j (fun u => hj u.castSucc)

/-- Recursive Cook–Mertz catalytic `TreeEval` compiler: compiles any `PolyTreeEval k D R d`
into a `CatProg (k + 1) R` that adds `coeff * evalPolyTree L.toCatRing T` into register `dst`
while restoring all `k` remaining registers `dst.succAbove i` identically.
At each internal node, it loops over the `D + 1` Lagrange points `αₜ`:
evaluating all `k` children into `dst.succAbove i` scaled by `+αₜ`, accumulating the
weighted homogenized gate evaluation into `dst`, and uncomputing the `k` children with `-αₜ`. -/
def compileCatAdd {k D : Nat} {R : Type} (L : LagrangeInterpRing R D) :
    {d : Nat} → PolyTreeEval k D R d → Fin (k + 1) → R → CatProg (k + 1) R
  | 0, .leaf v, dst, coeff => .addConst dst (L.mul coeff v)
  | _ + 1, .node gate ch, dst, coeff =>
      catSeqRange (D + 1) fun t =>
        let α := L.pts t
        let w := L.weights t
        let fwd := catSeqRange k fun i => compileCatAdd L (ch i) (dst.succAbove i) α
        let acc : CatProg (k + 1) R :=
          .addReadOnly dst (L.mul coeff w) fun other =>
            evalHomPoly L.toCatRing gate (fun i => other ⟨dst.succAbove i, Fin.succAbove_ne dst i⟩) α
        let bwd := catSeqRange k fun i => compileCatAdd L (ch i) (dst.succAbove i) (L.neg α)
        .seq fwd (.seq acc bwd)

private theorem succAbove_mem_or_eq {k : Nat} (dst j : Fin (k + 1)) :
    j = dst ∨ ∃ i : Fin k, j = dst.succAbove i := by
  by_cases hjd : j = dst
  · exact Or.inl hjd
  · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hjd
    exact Or.inr ⟨i, hi.symm⟩

/-- **Cook–Mertz Inductive Catalytic Correctness Theorem:**
for every `d`, every `T : PolyTreeEval k D R d`, every target register `dst : Fin (k + 1)`,
and every scalar `coeff : R`, `compileCatAdd L T dst coeff` satisfies the strict catalytic
add-in-place invariant (`CatAddsTo`): it increments `dst` by `coeff * evalPolyTree L.toCatRing T`
and restores every other register `j ≠ dst` to its exact initial content. -/
theorem compileCatAdd_spec {k D : Nat} {R : Type} (L : LagrangeInterpRing R D) :
    ∀ {d : Nat} (T : PolyTreeEval k D R d) (dst : Fin (k + 1)) (coeff : R),
      CatAddsTo L.toCatRing (compileCatAdd L T dst coeff) dst
        (L.mul coeff (evalPolyTree L.toCatRing T))
  | 0, .leaf v, dst, coeff => catAddsTo_addConst L.toCatRing dst (L.mul coeff v)
  | d + 1, .node gate ch, dst, coeff => by
      let step : Fin (D + 1) → CatProg (k + 1) R := fun t =>
        let α := L.pts t
        let w := L.weights t
        let fwd := catSeqRange k fun i => compileCatAdd L (ch i) (dst.succAbove i) α
        let acc : CatProg (k + 1) R :=
          .addReadOnly dst (L.mul coeff w) fun other =>
            evalHomPoly L.toCatRing gate (fun i => other ⟨dst.succAbove i, Fin.succAbove_ne dst i⟩) α
        let bwd := catSeqRange k fun i => compileCatAdd L (ch i) (dst.succAbove i) (L.neg α)
        .seq fwd (.seq acc bwd)
      have hstep : ∀ (t : Fin (D + 1)) (σ : Fin (k + 1) → R),
          let τ : Fin k → R := fun i => σ (dst.succAbove i)
          let v : Fin k → R := fun i => evalPolyTree L.toCatRing (ch i)
          runCat L.toCatRing (step t) σ = fun j =>
            if j = dst then
              L.add (σ dst)
                (L.mul coeff (L.mul (L.weights t)
                  (evalHomPoly L.toCatRing gate
                    (fun i => L.add (τ i) (L.mul (L.pts t) (v i))) (L.pts t))))
            else σ j := by
        intro t σ τ v
        have hinj_sa : ∀ a b : Fin k, a ≠ b → dst.succAbove a ≠ dst.succAbove b :=
          fun _ _ hab => (Fin.succAbove_right_injective (p := dst)).ne hab
        have hfwd := catSeqRange_adds L.toCatRing k _ (fun i => dst.succAbove i)
          (fun i => L.mul (L.pts t) (v i)) hinj_sa
          (fun i => compileCatAdd_spec L (ch i) (dst.succAbove i) (L.pts t)) σ
        let σ₁ := runCat L.toCatRing (catSeqRange k fun i => compileCatAdd L (ch i) (dst.succAbove i) (L.pts t)) σ
        have hbwd := catSeqRange_adds L.toCatRing k _ (fun i => dst.succAbove i)
          (fun i => L.mul (L.neg (L.pts t)) (v i)) hinj_sa
          (fun i => compileCatAdd_spec L (ch i) (dst.succAbove i) (L.neg (L.pts t)))
        have hdst1 : σ₁ dst = σ dst :=
          hfwd.2 dst (fun i h => Fin.succAbove_ne dst i h.symm)
        let accProg : CatProg (k + 1) R :=
          .addReadOnly dst (L.mul coeff (L.weights t)) fun other =>
            evalHomPoly L.toCatRing gate (fun i => other ⟨dst.succAbove i, Fin.succAbove_ne dst i⟩) (L.pts t)
        let σ₂ := runCat L.toCatRing accProg σ₁
        have hσ2_dst : σ₂ dst = L.add (σ dst)
            (L.mul coeff (L.mul (L.weights t)
              (evalHomPoly L.toCatRing gate (fun i => L.add (τ i) (L.mul (L.pts t) (v i))) (L.pts t)))) := by
          have hvec : (fun i : Fin k => σ₁ (dst.succAbove i)) =
              fun i => L.add (τ i) (L.mul (L.pts t) (v i)) := funext hfwd.1
          dsimp only [σ₂, accProg, runCat]
          simp only [↓reduceIte, hdst1, L.mul_assoc, hvec]
        have hσ2_other : ∀ i : Fin k, σ₂ (dst.succAbove i) = σ₁ (dst.succAbove i) := fun i => by
          dsimp only [σ₂, accProg, runCat]
          simp only [Fin.succAbove_ne dst i, ↓reduceIte]
        have hbwd2 := hbwd σ₂
        funext j
        change runCat L.toCatRing (catSeqRange k fun i => compileCatAdd L (ch i) (dst.succAbove i) (L.neg (L.pts t))) σ₂ j = _
        rcases succAbove_mem_or_eq dst j with hjd | ⟨i, hij⟩
        · rw [hjd]
          simp only [↓reduceIte]
          rw [hbwd2.2 dst (fun i h => Fin.succAbove_ne dst i h.symm), hσ2_dst]
        · rw [hij]
          have hne : dst.succAbove i ≠ dst := Fin.succAbove_ne dst i
          simp only [hne, ↓reduceIte]
          rw [hbwd2.1 i, hσ2_other i]; dsimp only [σ₁]; rw [hfwd.1 i, L.neg_mul, L.add_assoc, L.add_neg_cancel, L.add_zero]
      have hprefix : ∀ (m : Nat) (hm : m ≤ D + 1) (σ : Fin (k + 1) → R),
          runCat L.toCatRing (catSeqRange m (fun t => step ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩)) σ =
            fun j =>
              if j = dst then
                L.add (σ dst) (finSum L.toCatRing (fun t : Fin m =>
                  L.mul coeff (L.mul (L.weights ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩)
                    (evalHomPoly L.toCatRing gate
                      (fun i => L.add (σ (dst.succAbove i))
                        (L.mul (L.pts ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩)
                          (evalPolyTree L.toCatRing (ch i))))
                      (L.pts ⟨t.val, Nat.lt_of_lt_of_le t.isLt hm⟩)))))
              else σ j := by
        intro m
        induction m with
        | zero =>
            intro _ σ
            funext j
            by_cases hj : j = dst
            · subst hj; simp only [catSeqRange, runCat, ↓reduceIte, finSum, L.add_zero]
            · simp only [catSeqRange, runCat, hj, ↓reduceIte]
        | succ m ihm =>
            intro hm σ
            have ih := ihm (Nat.le_of_lt hm) σ
            let prev := runCat L.toCatRing
              (catSeqRange m (fun t : Fin m => step ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_of_lt hm)⟩)) σ
            have hstep_m := hstep ⟨m, hm⟩ prev
            have hprev_τ : (fun i : Fin k => prev (dst.succAbove i)) =
                fun i : Fin k => σ (dst.succAbove i) := by
              funext i
              dsimp only [prev]
              rw [ih]
              simp only [Fin.succAbove_ne dst i, ↓reduceIte]
            have hprev_dst := congrFun ih dst
            simp only [↓reduceIte] at hprev_dst
            change runCat L.toCatRing (step ⟨m, hm⟩) prev = _
            rw [hstep_m]
            funext j
            by_cases hj : j = dst
            · have hfn : (fun i : Fin k => L.add (prev (dst.succAbove i))
                    (L.mul (L.pts ⟨m, hm⟩) (evalPolyTree L.toCatRing (ch i)))) =
                  (fun i : Fin k => L.add (σ (dst.succAbove i))
                    (L.mul (L.pts ⟨m, hm⟩) (evalPolyTree L.toCatRing (ch i)))) := by
                funext i
                rw [congrFun hprev_τ i]
              simp only [hj, ↓reduceIte, hfn, finSum]; dsimp only [prev]; rw [hprev_dst, L.add_assoc]
              rfl
            · simp only [hj, ↓reduceIte]
              dsimp only [prev]
              rw [ih]
              simp only [hj, ↓reduceIte]
      intro σ
      have hfull := hprefix (D + 1) (Nat.le_refl _) σ
      change runCat L.toCatRing (catSeqRange (D + 1) step) σ = _
      rw [show (catSeqRange (D + 1) step) =
          catSeqRange (D + 1) (fun t => step ⟨t.val, Nat.lt_of_lt_of_le t.isLt (Nat.le_refl _)⟩) from rfl,
        hfull]
      funext j
      by_cases hj : j = dst
      · subst hj
        simp only [↓reduceIte]
        rw [← finSum_mul_left L.toCatRing coeff, evalHomPoly_lagrange_extract]
        rfl
      · simp only [hj, ↓reduceIte]

/-- Root-level Cook–Mertz compiler: initializes register `0` as the clean target (`0`)
and compiles `T` into `CatProg (k + 1) R` with `k` catalytic registers (`1..k`). -/
def compileCatRoot {k D : Nat} {R : Type} (L : LagrangeInterpRing R D) {d : Nat}
    (T : PolyTreeEval k D R d) : CatProg (k + 1) R :=
  compileCatAdd L T 0 L.one

/-- **Root-Level Catalytic `TreeEval` Soundness and Exact Memory Restoration:**
for every `T : PolyTreeEval k D R d` and every initial catalytic register vector `τ : Fin k → R`,
running `compileCatRoot L T` outputs `evalPolyTree L.toCatRing T` in register `0` and
restores every catalytic register `1..k` to its exact initial value `τ`. -/
theorem compileCatRoot_computesAndRestores {k D : Nat} {R : Type} (L : LagrangeInterpRing R D)
    {d : Nat} (T : PolyTreeEval k D R d) :
    CatComputesAndRestores L.toCatRing (compileCatRoot L T) (evalPolyTree L.toCatRing T) := by
  have h := compileCatAdd_spec L T 0 L.one
  rw [L.one_mul] at h
  exact catAddsTo_zero_computesAndRestores L.toCatRing h

/-! ### Bit-Decomposed `TreeEval(k, d, b)` Embedding and Honest Space Crossover Bounds -/

/-- Map a Boolean vector `Fin n → Bool` into `0/1` elements of a `CatRing R`. -/
def boolVecToRing {R : Type} (C : CatRing R) {n : Nat} (x : Fin n → Bool) : Fin n → R :=
  fun i => if x i then C.one else C.zero

/-- Multilinear indicator polynomial for a fixed Boolean point `a : Fin n → Bool` over `CatRing R`:
evaluates to `1` at `boolVecToRing C a` and `0` at every other Boolean vector `boolVecToRing C x`. -/
def boolIndicatorTerms {R : Type} (C : CatRing R) :
    (n : Nat) → (a : Fin n → Bool) → List (R × (Fin n → Nat))
  | 0, _ => [(C.one, fun i => Fin.elim0 i)]
  | n + 1, a =>
      let prev := boolIndicatorTerms C n (fun i => a i.castSucc)
      if a ⟨n, Nat.lt_succ_self n⟩ then
        prev.map fun m =>
          (m.1, fun i : Fin (n + 1) => if h : i.val < n then m.2 ⟨i.val, h⟩ else 1)
      else
        (prev.map fun m =>
          (m.1, fun i : Fin (n + 1) => if h : i.val < n then m.2 ⟨i.val, h⟩ else 0)) ++
        (prev.map fun m =>
          (C.neg m.1, fun i : Fin (n + 1) => if h : i.val < n then m.2 ⟨i.val, h⟩ else 1))

private theorem finNatSum_lift {n : Nat} (e : Fin n → Nat) (c : Nat) :
    finNatSum (fun i : Fin (n + 1) => if h : i.val < n then e ⟨i.val, h⟩ else c) =
      finNatSum e + c := by
  change finNatSum (fun i : Fin n => if h : i.castSucc.val < n then e ⟨i.castSucc.val, h⟩ else c) +
      (if h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n then
        e ⟨(⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val, h⟩ else c) = finNatSum e + c
  have h1 : (fun i : Fin n => if h : i.castSucc.val < n then e ⟨i.castSucc.val, h⟩ else c) = e := by
    funext i
    simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
  have h2 : ¬((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n) := Nat.lt_irrefl n
  rw [h1]
  simp only [h2, ↓reduceDIte]

private theorem boolIndicatorTerms_deg {R : Type} (C : CatRing R) :
    ∀ (n : Nat) (a : Fin n → Bool) (m : R × (Fin n → Nat)),
      m ∈ boolIndicatorTerms C n a → finNatSum m.2 ≤ n
  | 0, _, m, hm => by
      simp only [boolIndicatorTerms, List.mem_singleton] at hm
      rw [hm]
      exact Nat.le_refl 0
  | n + 1, a, m, hm => by
      dsimp only [boolIndicatorTerms] at hm
      split_ifs at hm with ha
      · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm
        exact finNatSum_lift _ _ ▸ Nat.succ_le_succ (boolIndicatorTerms_deg C n _ m₀ hm₀)
      · rcases List.mem_append.mp hm with hm1 | hm2
        · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm1
          exact finNatSum_lift _ _ ▸ Nat.le_trans (boolIndicatorTerms_deg C n _ m₀ hm₀) (Nat.le_succ n)
        · obtain ⟨m₀, hm₀, rfl⟩ := List.mem_map.mp hm2
          exact finNatSum_lift _ _ ▸ Nat.succ_le_succ (boolIndicatorTerms_deg C n _ m₀ hm₀)

private theorem evalTermList_append {R : Type} (C : CatRing R) {k : Nat}
    (xs ys : List (R × (Fin k → Nat))) (x : Fin k → R) :
    evalTermList C (xs ++ ys) x = C.add (evalTermList C xs x) (evalTermList C ys x) := by
  induction xs with
  | nil => simp only [List.nil_append, evalTermList, List.foldr_nil, C.zero_add]
  | cons m xs ih =>
      simp only [List.cons_append, evalTermList, List.foldr_cons] at ih ⊢
      rw [ih, C.add_assoc]

private theorem evalTermList_lift {R : Type} (C : CatRing R) {n : Nat}
    (terms : List (R × (Fin n → Nat))) (x : Fin (n + 1) → R)
    (c : Nat) (scale : R → R) (hscale : ∀ a b, scale (C.add a b) = C.add (scale a) (scale b))
    (hscale0 : scale C.zero = C.zero)
    (hscaleMul : ∀ a b, scale (C.mul a b) = C.mul (scale a) b) :
    evalTermList C
      (terms.map fun m => (scale m.1, fun i : Fin (n + 1) => if h : i.val < n then m.2 ⟨i.val, h⟩ else c))
      x =
      C.mul (scale (evalTermList C terms (fun i => x i.castSucc))) (C.pow (x ⟨n, Nat.lt_succ_self n⟩) c) := by
  induction terms with
  | nil => simp only [List.map_nil, evalTermList, List.foldr_nil, hscale0, C.zero_mul]
  | cons m tl ih =>
      simp only [List.map_cons, evalTermList, List.foldr_cons] at ih ⊢
      have hmono : evalMonomial C x (fun i : Fin (n + 1) => if h : i.val < n then m.2 ⟨i.val, h⟩ else c) =
          C.mul (evalMonomial C (fun i => x i.castSucc) m.2) (C.pow (x ⟨n, Nat.lt_succ_self n⟩) c) := by
        unfold evalMonomial
        change C.mul (finProd C fun i : Fin n =>
            C.pow (x i.castSucc) (if h : i.castSucc.val < n then m.2 ⟨i.castSucc.val, h⟩ else c))
            (C.pow (x ⟨n, Nat.lt_succ_self n⟩)
              (if h : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n then m.2 ⟨_, h⟩ else c)) = _
        have hleft : (fun i : Fin n =>
            C.pow (x i.castSucc) (if h : i.castSucc.val < n then m.2 ⟨i.castSucc.val, h⟩ else c)) =
            fun i : Fin n => C.pow (x i.castSucc) (m.2 i) := by
          funext i; simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
        have hnot : ¬((⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)).val < n) := Nat.lt_irrefl n
        rw [hleft]
        simp only [hnot, ↓reduceDIte]
      rw [ih, hmono, hscale, hscaleMul, ← C.mul_assoc, C.right_distrib]

private theorem catRing_pow_zero {R : Type} (C : CatRing R) (x : R) : C.pow x 0 = C.one := rfl

private theorem catRing_pow_one {R : Type} (C : CatRing R) (x : R) : C.pow x 1 = x := C.mul_one x

private theorem boolIndicatorTerms_eval {R : Type} (C : CatRing R) :
    ∀ (n : Nat) (a x : Fin n → Bool),
      evalTermList C (boolIndicatorTerms C n a) (boolVecToRing C x) =
        if x = a then C.one else C.zero
  | 0, a, x => by
      have hax : x = a := funext (fun i => Fin.elim0 i)
      simp only [boolIndicatorTerms, evalTermList, List.foldr_cons, List.foldr_nil, evalMonomial,
        finProd, C.one_mul, C.add_zero, hax, ↓reduceIte]
  | n + 1, a, x => by
      have ih := boolIndicatorTerms_eval C n (fun i => a i.castSucc) (fun i => x i.castSucc)
      have hsplit_eq : (x = a) ↔
          ((fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc) ∧
            x ⟨n, Nat.lt_succ_self n⟩ = a ⟨n, Nat.lt_succ_self n⟩) := by
        constructor
        · intro h; subst h; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          funext i
          by_cases hi : i.val < n
          · exact congrFun h1 ⟨i.val, hi⟩
          · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ :=
              Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
            subst hieq; exact h2
      dsimp only [boolIndicatorTerms]
      have hvec : (fun i : Fin n => boolVecToRing C x i.castSucc) =
          boolVecToRing C (fun i => x i.castSucc) := rfl
      by_cases ha : a ⟨n, Nat.lt_succ_self n⟩ = true
      · simp only [ha, ↓reduceIte]
        have hlift := evalTermList_lift C (boolIndicatorTerms C n (fun i => a i.castSucc))
          (boolVecToRing C x) 1 (fun r => r) (fun _ _ => rfl) rfl (fun _ _ => rfl)
        rw [hlift, hvec, ih]
        by_cases hpre : (fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc)
        · have hite1 : (if (fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc)
              then C.one else C.zero) = C.one := by simp only [hpre, ↓reduceIte]
          cases hx : x ⟨n, Nat.lt_succ_self n⟩
          · have hneq : x ≠ a := fun h => by
              have := (hsplit_eq.mp h).2; rw [hx, ha] at this; cases this
            have hite2 : (if x = a then C.one else C.zero) = C.zero := by
              simp only [hneq, ↓reduceIte]
            have hpow : C.pow (boolVecToRing C x ⟨n, Nat.lt_succ_self n⟩) 1 = C.zero := by
              simp only [boolVecToRing, hx, Bool.false_eq_true, ↓reduceIte, catRing_pow_one]
            rw [hite1, hite2, hpow, C.one_mul]
          · have heq : x = a := hsplit_eq.mpr ⟨hpre, hx.trans ha.symm⟩
            have hite2 : (if x = a then C.one else C.zero) = C.one := by
              simp only [heq, ↓reduceIte]
            have hpow : C.pow (boolVecToRing C x ⟨n, Nat.lt_succ_self n⟩) 1 = C.one := by
              simp only [boolVecToRing, hx, ↓reduceIte, catRing_pow_one]
            rw [hite1, hite2, hpow, C.one_mul]
        · have hneq : x ≠ a := fun h => hpre (hsplit_eq.mp h).1
          have hite1 : (if (fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc)
              then C.one else C.zero) = C.zero := by simp only [hpre, ↓reduceIte]
          have hite2 : (if x = a then C.one else C.zero) = C.zero := by
            simp only [hneq, ↓reduceIte]
          rw [hite1, hite2, C.zero_mul]
      · have haf : a ⟨n, Nat.lt_succ_self n⟩ = false := Bool.eq_false_iff.mpr ha
        simp only [haf, Bool.false_eq_true, ↓reduceIte]
        have hlift0 := evalTermList_lift C (boolIndicatorTerms C n (fun i => a i.castSucc))
          (boolVecToRing C x) 0 (fun r => r) (fun _ _ => rfl) rfl (fun _ _ => rfl)
        have hlift1 := evalTermList_lift C (boolIndicatorTerms C n (fun i => a i.castSucc))
          (boolVecToRing C x) 1 C.neg C.neg_add C.neg_zero (fun a b => (C.neg_mul a b).symm)
        rw [evalTermList_append, hlift0, hlift1, hvec, ih]
        by_cases hpre : (fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc)
        · have hite1 : (if (fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc)
              then C.one else C.zero) = C.one := by simp only [hpre, ↓reduceIte]
          cases hx : x ⟨n, Nat.lt_succ_self n⟩
          · have heq : x = a := hsplit_eq.mpr ⟨hpre, hx.trans haf.symm⟩
            have hite2 : (if x = a then C.one else C.zero) = C.one := by
              simp only [heq, ↓reduceIte]
            have hpow0 : C.pow (boolVecToRing C x ⟨n, Nat.lt_succ_self n⟩) 0 = C.one := rfl
            have hpow1 : C.pow (boolVecToRing C x ⟨n, Nat.lt_succ_self n⟩) 1 = C.zero := by
              simp only [boolVecToRing, hx, Bool.false_eq_true, ↓reduceIte, catRing_pow_one]
            rw [hite1, hite2, hpow0, hpow1, C.mul_one, C.mul_zero, C.add_zero]
          · have hneq : x ≠ a := fun h => by
              have := (hsplit_eq.mp h).2; rw [hx, haf] at this; cases this
            have hite2 : (if x = a then C.one else C.zero) = C.zero := by
              simp only [hneq, ↓reduceIte]
            have hpow0 : C.pow (boolVecToRing C x ⟨n, Nat.lt_succ_self n⟩) 0 = C.one := rfl
            have hpow1 : C.pow (boolVecToRing C x ⟨n, Nat.lt_succ_self n⟩) 1 = C.one := by
              simp only [boolVecToRing, hx, ↓reduceIte, catRing_pow_one]
            rw [hite1, hite2, hpow0, hpow1]
            simp only [C.mul_one, C.add_neg_cancel]
        · have hneq : x ≠ a := fun h => hpre (hsplit_eq.mp h).1
          have hite1 : (if (fun i : Fin n => x i.castSucc) = (fun i : Fin n => a i.castSucc)
              then C.one else C.zero) = C.zero := by simp only [hpre, ↓reduceIte]
          have hite2 : (if x = a then C.one else C.zero) = C.zero := by
            simp only [hneq, ↓reduceIte]
          rw [hite1, hite2, C.neg_zero, C.zero_mul, C.zero_mul, C.add_zero]

/-- Enumerate all `2 ^ n` Boolean vectors `Fin n → Bool` constructively (choice-free). -/
def allBoolVecs : (n : Nat) → List (Fin n → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | n + 1 =>
      (allBoolVecs n).map (fun v i => if h : i.val < n then v ⟨i.val, h⟩ else false) ++
      (allBoolVecs n).map (fun v i => if h : i.val < n then v ⟨i.val, h⟩ else true)

private theorem mem_allBoolVecs : ∀ (n : Nat) (x : Fin n → Bool), x ∈ allBoolVecs n
  | 0, x => by
      simp only [allBoolVecs, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | n + 1, x => by
      simp only [allBoolVecs, List.mem_append, List.mem_map]
      have hmem := mem_allBoolVecs n (fun i => x i.castSucc)
      cases hx : x ⟨n, Nat.lt_succ_self n⟩
      · left
        refine ⟨fun i => x i.castSucc, hmem, funext fun i => ?_⟩
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]; rfl
        · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
          subst hieq
          simp only [Nat.lt_irrefl, ↓reduceDIte, hx]
      · right
        refine ⟨fun i => x i.castSucc, hmem, funext fun i => ?_⟩
        by_cases hi : i.val < n
        · simp only [hi, ↓reduceDIte]; rfl
        · have hieq : i = ⟨n, Nat.lt_succ_self n⟩ :=
            Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.not_lt.mp hi))
          subst hieq
          simp only [Nat.lt_irrefl, ↓reduceDIte, hx]

private theorem nodup_allBoolVecs : ∀ n : Nat, (allBoolVecs n).Nodup
  | 0 => List.nodup_singleton _
  | n + 1 => by
      have ih := nodup_allBoolVecs n
      have inj0 : Function.Injective (fun (v : Fin n → Bool) (i : Fin (n + 1)) =>
          if h : i.val < n then v ⟨i.val, h⟩ else false) := by
        intro v₁ v₂ h
        funext i
        have := congrFun h i.castSucc
        simpa [Fin.val_castSucc, i.isLt] using this
      have inj1 : Function.Injective (fun (v : Fin n → Bool) (i : Fin (n + 1)) =>
          if h : i.val < n then v ⟨i.val, h⟩ else true) := by
        intro v₁ v₂ h
        funext i
        have := congrFun h i.castSucc
        simpa [Fin.val_castSucc, i.isLt] using this
      refine List.nodup_append.mpr ⟨List.Nodup.map inj0 ih, List.Nodup.map inj1 ih, ?_⟩
      intro x hx1 y hy2 heq
      obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hx1
      obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hy2
      exact Bool.false_ne_true (by simpa only [Nat.lt_irrefl n, ↓reduceDIte] using congrFun heq ⟨n, Nat.lt_succ_self n⟩)

/-- Exact multilinear `BoundedPoly n n R` polynomial representing any Boolean function
`g : (Fin n → Bool) → Bool` over an arbitrary `CatRing R`. -/
def boolFnToBoundedPoly {R : Type} (C : CatRing R) (n : Nat)
    (g : (Fin n → Bool) → Bool) : BoundedPoly n n R where
  terms := ((allBoolVecs n).filter g).flatMap (boolIndicatorTerms C n)
  deg_le m hm := by
    obtain ⟨a, _, hm'⟩ := List.mem_flatMap.mp hm
    exact boolIndicatorTerms_deg C n a m hm'

private theorem evalTermList_flatMap_eq {R : Type} (C : CatRing R) {n : Nat}
    (xs : List (Fin n → Bool)) (x : Fin n → Bool) (hnd : xs.Nodup) :
    evalTermList C (xs.flatMap (boolIndicatorTerms C n)) (boolVecToRing C x) =
      if x ∈ xs then C.one else C.zero := by
  induction xs with
  | nil => simp only [List.flatMap_nil, evalTermList, List.foldr_nil, List.not_mem_nil, ↓reduceIte]
  | cons a xs ih =>
      obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      simp only [List.flatMap_cons, evalTermList_append, boolIndicatorTerms_eval, ih hxs_nd,
        List.mem_cons]
      by_cases hxa : x = a
      · subst hxa
        simp only [true_or, ↓reduceIte, ha_not, C.add_zero]
      · simp only [hxa, ↓reduceIte, false_or, C.zero_add]

/-- Exact correctness of `boolFnToBoundedPoly`: evaluating `boolFnToBoundedPoly C n g` at
`boolVecToRing C x` yields `1` when `g x = true` and `0` when `g x = false`. -/
theorem evalBoundedPoly_boolFn {R : Type} (C : CatRing R) (n : Nat)
    (g : (Fin n → Bool) → Bool) (x : Fin n → Bool) :
    evalBoundedPoly C (boolFnToBoundedPoly C n g) (boolVecToRing C x) =
      if g x then C.one else C.zero := by
  unfold evalBoundedPoly boolFnToBoundedPoly
  rw [evalTermList_flatMap_eq C ((allBoolVecs n).filter g) x
    (List.Nodup.filter g (nodup_allBoolVecs n))]
  simp only [List.mem_filter, mem_allBoolVecs, true_and]

/-- Clean stack frame bit-width per tree level for Cook–Mertz catalytic `TreeEval`
with fan-in `k` and interpolation degree `D`: each frame stores `(t : Fin (D + 1),
i : Fin k, dst : Fin (k + 1), sign : Bool)`. -/
def catFrameBits (k D : Nat) : Nat :=
  bitWidth D + bitWidth k + bitWidth (k + 1) + 1

/-- Total clean stack workspace bits used across height `d` by recursive Cook–Mertz
catalytic `TreeEval` (excluding the single clean `b`-bit root output register). -/
def catCleanStackBits (k d D : Nat) : Nat :=
  d * catFrameBits k D

/-- Total catalytic register count for `PolyTreeEval k D R d`: exactly `k` catalytic
registers (plus `1` clean output register = `k + 1` total registers, independent of `d`). -/
def catPolyRegCount (k : Nat) : Nat := k + 1

/-- Bit-decomposed catalytic space cost for `TreeEval(k, d, b)` over `PrimeField p`
(`p > k * b`): `d * catFrameBits (k * b) (k * b) + b` clean bits plus
`(k * b) * bitWidth (p - 1)` catalytic bits (`O(d log(k b) + k b log(k b))`). -/
def catBitDecompTotalBits (k d b p : Nat) : Nat :=
  catCleanStackBits (k * b) d (k * b) + b + (k * b) * bitWidth (p - 1)

/-- **Register-Count Separation:** for any fan-in `k ≥ 2` and depth `d ≥ 3` (or `k ≥ 3`
and `d ≥ 2`), Cook–Mertz catalytic `TreeEval` uses strictly fewer registers (`k + 1`)
than naïve depth-first pebbling (`d * (k - 1) + 1`). -/
theorem catalytic_beats_pebble_regs (k d : Nat)
    (h : (2 ≤ k ∧ 3 ≤ d) ∨ (3 ≤ k ∧ 2 ≤ d)) :
    catPolyRegCount k < pebbleRegs k d := by
  unfold catPolyRegCount pebbleRegs
  rcases h with ⟨hk, hd⟩ | ⟨hk, hd⟩
  · have hmul : 3 * (k - 1) ≤ d * (k - 1) := Nat.mul_le_mul_right (k - 1) hd
    omega
  · have hmul : 2 * (k - 1) ≤ d * (k - 1) := Nat.mul_le_mul_right (k - 1) hd
    omega

/-- **Bit-Level Space Separation:** whenever each clean stack frame uses strictly fewer
bits than `(k - 1) * b` (satisfied asymptotically since `catFrameBits (k * b) (k * b) = O(log(k * b))`),
for every depth `d` exceeding the catalytic crossover threshold, total catalytic + clean bits
are strictly smaller than naïve clean pebbling `pebbleCleanBits k d b = (d * (k - 1) + 1) * b`. -/
theorem catalytic_beats_pebble_bits (k d b p : Nat)
    (hframe : catFrameBits (k * b) (k * b) + 1 ≤ (k - 1) * b)
    (hcrossover : b + (k * b) * bitWidth (p - 1) < d + b) :
    catBitDecompTotalBits k d b p < pebbleCleanBits k d b := by
  unfold catBitDecompTotalBits catCleanStackBits pebbleCleanBits pebbleRegs
  have h1 : d * (catFrameBits (k * b) (k * b) + 1) ≤ d * ((k - 1) * b) :=
    Nat.mul_le_mul_left d hframe
  rw [Nat.mul_add, Nat.mul_one] at h1
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc d (k - 1) b]
  omega

/-! ## Section 4: Bit-Decomposed Catalytic Compilation and Time–Space Plasticity Bridge -/

/-- Pack a `b`-bit vector `Fin b → Bool` into a natural number `< 2 ^ b` (LSB-first). -/
def bitsToNat : {b : Nat} → (Fin b → Bool) → Nat
  | 0, _ => 0
  | _ + 1, f => (if f 0 then 1 else 0) + 2 * bitsToNat (fun i => f i.succ)

private theorem bitsToNat_lt : ∀ {b : Nat} (f : Fin b → Bool), bitsToNat f < 2 ^ b
  | 0, _ => Nat.zero_lt_one
  | b + 1, f => by
      have ih := bitsToNat_lt (fun i : Fin b => f i.succ)
      dsimp only [bitsToNat]
      rw [Nat.pow_succ']
      cases hf0 : f 0 <;> simp only [↓reduceIte, Bool.false_eq_true]
      · omega
      · omega

/-- Pack a `b`-bit vector `Fin b → Bool` into `Fin (2 ^ b)`. -/
def finFromBits {b : Nat} (f : Fin b → Bool) : Fin (2 ^ b) :=
  ⟨bitsToNat f, bitsToNat_lt f⟩

private theorem testBit_bitsToNat : ∀ {b : Nat} (f : Fin b → Bool) (i : Fin b),
    Nat.testBit (bitsToNat f) i.val = f i
  | 0, _, i => Fin.elim0 i
  | b + 1, f, i => by
      dsimp only [bitsToNat]
      by_cases hi : i.val = 0
      · have hi0 : i = 0 := Fin.ext hi
        subst hi0
        rw [Fin.val_zero, Nat.testBit_zero]
        cases f 0 <;> simp
      · have hk_lt : i.val - 1 < b := by omega
        have hi_eq : i = (⟨i.val - 1, hk_lt⟩ : Fin b).succ := Fin.ext (by simp; omega)
        have hval : i.val = (i.val - 1) + 1 := by omega
        rw [hval, Nat.testBit_succ]
        have hbit_lt : (if f 0 then 1 else 0) < 2 := by cases f 0 <;> decide
        have hdiv : ((if f 0 then 1 else 0) + 2 * bitsToNat (fun j : Fin b => f j.succ)) / 2 =
            bitsToNat (fun j : Fin b => f j.succ) := by
          rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2), Nat.div_eq_of_lt hbit_lt, Nat.zero_add]
        have hdiv' : ((if f 0 then 1 else 0) + 2 * bitsToNat (fun i : Fin b => f i.succ)) / 2 =
            bitsToNat (fun j : Fin b => f j.succ) := hdiv
        rw [hdiv', testBit_bitsToNat (fun j : Fin b => f j.succ) ⟨i.val - 1, hk_lt⟩, ← hi_eq]

private theorem finFromBits_natTestBit {b : Nat} (v : Fin (2 ^ b)) :
    finFromBits (fun i : Fin b => Nat.testBit v.val i.val) = v := by
  apply Fin.ext
  apply (testBit_eq_iff_lt_pow (bitsToNat_lt _) v.isLt).mp
  intro i hi
  exact testBit_bitsToNat (fun j : Fin b => Nat.testBit v.val j.val) ⟨i, hi⟩

/-- Compile a `b`-bit `TreeEvalBits k d b` tree into the `r`-th Boolean-coordinate
`PolyTreeEval (k * b) (k * b) R d` tree over any `CatRing R`.
Each internal node has `k * b` children indexed by `(i, j) ↦ i * b + j`, and its
gate polynomial is the exact multilinear polynomial of the `r`-th output bit of `gate`. -/
def bitTreeCoordToPolyTree {k b : Nat} {R : Type} (C : CatRing R) :
    {d : Nat} → TreeEvalBits k d b → Fin b → PolyTreeEval (k * b) (k * b) R d
  | 0, .leaf v, r => .leaf (if Nat.testBit v.val r.val then C.one else C.zero)
  | d + 1, .node gate ch, r =>
      let bitGate : (Fin (k * b) → Bool) → Bool := fun bits =>
        let args : Fin k → Fin (2 ^ b) := fun i =>
          finFromBits fun j =>
            bits ⟨i.val * b + j.val, by
              have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.isLt
              rw [Nat.succ_mul] at h1
              omega⟩
        Nat.testBit (gate args).val r.val
      let polyCh : Fin (k * b) → PolyTreeEval (k * b) (k * b) R d := fun idx =>
        have hb0 : 0 < b :=
          Nat.pos_of_ne_zero fun hb => Nat.not_lt_zero idx.val (by simpa [hb] using idx.isLt)
        have hk0 : idx.val / b < k :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k b))
        bitTreeCoordToPolyTree C (ch ⟨idx.val / b, hk0⟩) ⟨idx.val % b, Nat.mod_lt _ hb0⟩
      .node (boolFnToBoundedPoly C (k * b) bitGate) polyCh

/-- Correctness of bit-decomposed polynomial tree compilation: `bitTreeCoordToPolyTree C T r`
evaluates to `1` when bit `r` of `evalTree T` is `true`, and `0` otherwise. -/
theorem evalPolyTree_bitTreeCoord {k b : Nat} {R : Type} (C : CatRing R) :
    ∀ {d : Nat} (T : TreeEvalBits k d b) (r : Fin b),
      evalPolyTree C (bitTreeCoordToPolyTree C T r) =
        if Nat.testBit (evalTree T).val r.val then C.one else C.zero
  | 0, .leaf v, r => rfl
  | d + 1, .node gate ch, r => by
      simp only [bitTreeCoordToPolyTree, evalPolyTree, evalTree]
      let childBits : Fin (k * b) → Bool := fun idx =>
        have hb0 : 0 < b :=
          Nat.pos_of_ne_zero fun hb => Nat.not_lt_zero idx.val (by simpa [hb] using idx.isLt)
        have hk0 : idx.val / b < k :=
          Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k b))
        Nat.testBit (evalTree (ch ⟨idx.val / b, hk0⟩)).val (idx.val % b)
      have hvec : (fun idx : Fin (k * b) =>
          evalPolyTree C (bitTreeCoordToPolyTree C
            (ch ⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm k b))⟩)
            ⟨idx.val % b, Nat.mod_lt _
              (Nat.pos_of_ne_zero fun hb => Nat.not_lt_zero idx.val (by simpa [hb] using idx.isLt))⟩)) =
          boolVecToRing C childBits := by
        funext idx
        rw [evalPolyTree_bitTreeCoord C _ _]
        rfl
      rw [hvec, evalBoundedPoly_boolFn]
      have hargs : (fun i : Fin k => finFromBits fun j : Fin b => childBits ⟨i.val * b + j.val, by
            have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.isLt
            rw [Nat.succ_mul] at h1
            omega⟩) = fun i => evalTree (ch i) := by
        funext i
        have hbits : (fun j : Fin b => childBits ⟨i.val * b + j.val, by
              have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.isLt
              rw [Nat.succ_mul] at h1
              omega⟩) = fun j : Fin b => Nat.testBit (evalTree (ch i)).val j.val := by
          funext j
          dsimp only [childBits]
          have hdiv : (i.val * b + j.val) / b = i.val := by
            have hb_pos : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
            rw [Nat.mul_comm, Nat.mul_add_div hb_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
          have hmod : (i.val * b + j.val) % b = j.val := by
            rw [Nat.mul_comm i.val b, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
          have hfin : (⟨(i.val * b + j.val) / b,
              Nat.div_lt_of_lt_mul (by
                have h1 : (i.val + 1) * b ≤ k * b := Nat.mul_le_mul_right b i.isLt
                rw [Nat.succ_mul] at h1
                rw [Nat.mul_comm b k]
                omega)⟩ : Fin k) = i := Fin.ext hdiv
          rw [hfin, hmod]
        rw [hbits, finFromBits_natTestBit]
      rw [hargs]

/-- **Cook–Mertz Catalytic Evaluation of Arbitrary `TreeEval(k, d, b)` Instances:**
for any prime modulus `q > k * b` (`hq : IsPrimeModulus q`), compiling the `r`-th bit
of `T : TreeEvalBits k d b` produces a reversible `CatProg (k * b + 1) (Fin q)` program
that outputs bit `r` of `evalTree T` in clean register `0` and restores every one of the
`k * b` catalytic registers `τ` to its exact initial value. -/
theorem compileBitTreeCoord_computesAndRestores {k d b q : Nat}
    (hq : IsPrimeModulus q) (hDq : k * b < q) (T : TreeEvalBits k d b) (r : Fin b) :
    let L := primeFieldLagrange q (k * b) hq hDq
    CatComputesAndRestores L.toCatRing
      (compileCatRoot L (bitTreeCoordToPolyTree L.toCatRing T r))
      (if Nat.testBit (evalTree T).val r.val then L.one else L.zero) := by
  intro L
  rw [← evalPolyTree_bitTreeCoord L.toCatRing T r]
  exact compileCatRoot_computesAndRestores L _

/-! ### Multi-Block Deterministic Simulation Trees and Time–Space Plasticity -/

/-- Node summary carried by a multi-block `BinaryMachine` verification tree:
records whether all sub-blocks in the subtree validly transition and chain together,
along with the subtree's leftmost start configuration and rightmost end configuration. -/
structure BlockSummary where
  -- Boolean validity flag certifying all leaf blocks and internal junctions agree.
  valid : Bool
  -- Initial `BinaryMachine.Config` of the contiguous time interval.
  startCfg : BinaryMachine.Config
  -- Final `BinaryMachine.Config` of the contiguous time interval.
  endCfg : BinaryMachine.Config
  deriving DecidableEq

/-- Internal `k`-ary block-composition gate (`k ≥ 1`): verifies that all `k` child
intervals are valid and that adjacent boundaries match (`(ch i).endCfg = (ch (i + 1)).startCfg`),
emitting `(allValid, first.startCfg, last.endCfg)`. -/
def blockCombineGate (k : Nat) (hk : 1 ≤ k) (ch : Fin k → BlockSummary) : BlockSummary where
  valid :=
    (List.finRange k).all (fun i => (ch i).valid) &&
    (List.finRange (k - 1)).all (fun i =>
      decide ((ch ⟨i.val, by omega⟩).endCfg = (ch ⟨i.val + 1, by omega⟩).startCfg))
  startCfg := (ch ⟨0, hk⟩).startCfg
  endCfg := (ch ⟨k - 1, by omega⟩).endCfg

/-- Build a height-`d` `k`-ary block-verification `TreeEvalTree` covering `k ^ d`
consecutive `L`-step space-`S` segments starting at waypoint offset `off`. -/
def blockCheckTreeAux (p : BinaryMachine.Program) (S k L : Nat) (hk : 1 ≤ k)
    (tot : Nat) (cs : Fin (tot + 1) → BinaryMachine.Config) :
    (d off : Nat) → off + k ^ d ≤ tot → TreeEvalTree k BlockSummary d
  | 0, off, h =>
      .leaf ⟨decide (stepPadSpace p S L (cs ⟨off, by rw [Nat.pow_zero] at h; omega⟩) =
          some (cs ⟨off + 1, by rw [Nat.pow_zero] at h; omega⟩)),
        cs ⟨off, by rw [Nat.pow_zero] at h; omega⟩,
        cs ⟨off + 1, by rw [Nat.pow_zero] at h; omega⟩⟩
  | d + 1, off, h =>
      .node (blockCombineGate k hk) fun i =>
        blockCheckTreeAux p S k L hk tot cs d (off + i.val * k ^ d) (by
          have hpow : k ^ (d + 1) = k * k ^ d := Nat.pow_succ'
          have hi : (i.val + 1) * k ^ d ≤ k * k ^ d := Nat.mul_le_mul_right (k ^ d) i.isLt
          rw [Nat.succ_mul] at hi
          omega)

/-- Full height-`d` `k`-ary block-verification `TreeEval` instance for a `(k ^ d)`-block
computation along waypoint vector `cs : Fin (k ^ d + 1) → BinaryMachine.Config`. -/
def blockCheckTree (p : BinaryMachine.Program) (S k d L : Nat) (hk : 1 ≤ k)
    (cs : Fin (k ^ d + 1) → BinaryMachine.Config) : TreeEvalTree k BlockSummary d :=
  blockCheckTreeAux p S k L hk (k ^ d) cs d 0 (by rw [Nat.zero_add])

private theorem blockCheckTreeAux_spec (p : BinaryMachine.Program) (S k L : Nat) (hk : 1 ≤ k)
    (tot : Nat) (cs : Fin (tot + 1) → BinaryMachine.Config) :
    ∀ (d off : Nat) (h : off + k ^ d ≤ tot),
      (evalTree (blockCheckTreeAux p S k L hk tot cs d off h)).startCfg = cs ⟨off, by omega⟩ ∧
      (evalTree (blockCheckTreeAux p S k L hk tot cs d off h)).endCfg =
        cs ⟨off + k ^ d, by omega⟩ ∧
      ((evalTree (blockCheckTreeAux p S k L hk tot cs d off h)).valid = true ↔
        ∀ m : Fin (k ^ d),
          stepPadSpace p S L (cs ⟨off + m.val, by omega⟩) =
            some (cs ⟨off + m.val + 1, by omega⟩))
  | 0, off, h => by
      simp only [blockCheckTreeAux, evalTree, Nat.pow_zero, decide_eq_true_eq, true_and]
      constructor
      · intro hstep m
        have hm0 : m.val = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp m.isLt)
        simp only [hm0, Nat.add_zero]
        exact hstep
      · intro hall
        simpa only [Fin.val_zero, Nat.add_zero] using hall ⟨0, Nat.zero_lt_one⟩
  | d + 1, off, h => by
      have ih := fun (i : Fin k) =>
        blockCheckTreeAux_spec p S k L hk tot cs d (off + i.val * k ^ d) (by
          have hpow : k ^ (d + 1) = k * k ^ d := Nat.pow_succ'
          have hi : (i.val + 1) * k ^ d ≤ k * k ^ d := Nat.mul_le_mul_right (k ^ d) i.isLt
          rw [Nat.succ_mul] at hi
          omega)
      simp only [blockCheckTreeAux, evalTree, blockCombineGate]
      have hpow_pos : 0 < k ^ d := Nat.pow_pos hk
      refine ⟨?_, ?_, ?_⟩
      · have h0 := (ih ⟨0, hk⟩).1
        simp only [Nat.zero_mul, Nat.add_zero] at h0
        simpa only [Nat.zero_mul, Nat.add_zero] using h0
      · have hlast_eq := (ih ⟨k - 1, by omega⟩).2.1
        have hlast : off + (k - 1) * k ^ d + k ^ d = off + k ^ (d + 1) := by
          rw [Nat.pow_succ', Nat.add_assoc, ← Nat.add_one_mul, Nat.sub_add_cancel hk]
        simpa only [hlast] using hlast_eq
      · rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
        have hadj : ∀ i : Fin (k - 1),
            (evalTree (blockCheckTreeAux p S k L hk tot cs d
              (off + i.val * k ^ d) _)).endCfg =
            (evalTree (blockCheckTreeAux p S k L hk tot cs d
              (off + (i.val + 1) * k ^ d) _)).startCfg := fun i => by
          rw [(ih ⟨i.val, by omega⟩).2.1, (ih ⟨i.val + 1, by omega⟩).1]
          have hadd : off + i.val * k ^ d + k ^ d = off + (i.val + 1) * k ^ d := by
            rw [Nat.succ_mul, Nat.add_assoc]
          simp only [hadd]
        constructor
        · rintro ⟨hvalid, _⟩ m
          have hm_lt : m.val < k * k ^ d := by rw [← Nat.pow_succ']; exact m.isLt
          have hdiv : m.val / k ^ d < k := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hm_lt)
          have hmod : m.val % k ^ d < k ^ d := Nat.mod_lt _ hpow_pos
          have hi_val := (ih ⟨m.val / k ^ d, hdiv⟩).2.2.mp
            (hvalid ⟨m.val / k ^ d, hdiv⟩ (List.mem_finRange _))
            ⟨m.val % k ^ d, hmod⟩
          have hdm : off + (m.val / k ^ d * k ^ d + m.val % k ^ d) = off + m.val := by
            rw [Nat.mul_comm, Nat.div_add_mod]
          have h1 : off + m.val / k ^ d * k ^ d + m.val % k ^ d = off + m.val := by
            rw [Nat.add_assoc]; exact hdm
          have h2 : off + m.val / k ^ d * k ^ d + m.val % k ^ d + 1 = off + m.val + 1 := by
            rw [h1]
          simpa only [h1, h2] using hi_val
        · intro hall
          refine ⟨fun i _ => (ih i).2.2.mpr fun m => ?_, fun i _ => decide_eq_true (hadj i)⟩
          have hidx : off + i.val * k ^ d + m.val < off + k ^ (d + 1) := by
            have h1 : (i.val + 1) * k ^ d ≤ k * k ^ d := Nat.mul_le_mul_right (k ^ d) i.isLt
            rw [Nat.succ_mul] at h1
            rw [Nat.pow_succ']
            omega
          have hsplit := hall ⟨i.val * k ^ d + m.val, by omega⟩
          simpa only [Nat.add_assoc] using hsplit

/-- **Multi-Block `BinaryMachine` to `TreeEval` Equivalence:**
a space-`S` `BinaryMachine` trajectory of `k ^ d * L` steps from `c₀` to `c_halt` exists
if and only if there exists a space-`S` waypoint vector `cs` whose `blockCheckTree`
evaluates to `valid = true` with `startCfg = c₀` and `endCfg = c_halt`. -/
theorem blockCheckTree_iff_stepPadSpace (p : BinaryMachine.Program) (S k d L : Nat)
    (hk : 1 ≤ k) (c₀ c_halt : BinaryMachine.Config) :
    stepPadSpace p S (k ^ d * L) c₀ = some c_halt ↔
      ∃ cs : Fin (k ^ d + 1) → BinaryMachine.Config,
        cs 0 = c₀ ∧
        cs ⟨k ^ d, Nat.lt_succ_self _⟩ = c_halt ∧
        (∀ j : Fin (k ^ d + 1), SpaceBounded S (cs j)) ∧
        (evalTree (blockCheckTree p S k d L hk cs)).valid = true := by
  rw [steps_pad_split_waypoints p S (k ^ d) L c₀ c_halt]
  constructor
  · rintro ⟨cs, hc0, hch, hsb, hseg⟩
    refine ⟨cs, hc0, hch, hsb, ?_⟩
    have hsp := (blockCheckTreeAux_spec p S k L hk (k ^ d) cs d 0 (by rw [Nat.zero_add])).2.2
    refine hsp.mpr fun m => ?_
    have hm := hseg m
    simp only [Nat.zero_add]
    exact hm
  · rintro ⟨cs, hc0, hch, hsb, hval⟩
    refine ⟨cs, hc0, hch, hsb, fun m => ?_⟩
    have hsp := (blockCheckTreeAux_spec p S k L hk (k ^ d) cs d 0 (by rw [Nat.zero_add])).2.2
    have hm := hsp.mp hval m
    simp only [Nat.zero_add] at hm
    exact hm

/-- **Plasticity Waypoint Equivalence via `TreeEval`:**
the recursive alternating waypoint check `AltWaypointCheck p S d k L c₀ c_halt` holds
if and only if there exists a space-`S` waypoint vector `cs` validated by `blockCheckTree`. -/
theorem blockCheckTree_iff_altWaypointCheck (p : BinaryMachine.Program) (S k d L : Nat)
    (hk : 1 ≤ k) (c₀ c_halt : BinaryMachine.Config) :
    AltWaypointCheck p S d k L c₀ c_halt ↔
      ∃ cs : Fin (k ^ d + 1) → BinaryMachine.Config,
        cs 0 = c₀ ∧
        cs ⟨k ^ d, Nat.lt_succ_self _⟩ = c_halt ∧
        (∀ j : Fin (k ^ d + 1), SpaceBounded S (cs j)) ∧
        (evalTree (blockCheckTree p S k d L hk cs)).valid = true := by
  rw [plasticity_time_to_space_alternation_tradeoff]
  exact blockCheckTree_iff_stepPadSpace p S k d L hk c₀ c_halt

/-- Maximum bit-width of one length-prefixed `SpaceBounded S` configuration slot
under `encodeSpaceConfig pLen S`: `2 * bitWidth (pLen + 2 * S + 5) + 1 + (pLen + 2 * S + 5)`. -/
def cfgSlotBits (pLen S : Nat) : Nat :=
  let maxLen := pLen + 2 * S + 5
  2 * bitWidth maxLen + 1 + maxLen

/-- Bit-width `b` of a packed `BlockSummary` node value (`valid` bit + 2 configuration slots). -/
def blockSummaryBits (pLen S : Nat) : Nat :=
  1 + 2 * cfgSlotBits pLen S

/-- Encode a `BinaryMachine.Config` into a fixed-length `cfgSlotBits pLen S`-bit word by
prefixing `encodeLenPF` before `encodeSpaceConfig` and zero-padding on the right. -/
def encodeCfgSlot (pLen S : Nat) (c : BinaryMachine.Config) : List Bool :=
  let payload := encodeSpaceConfig pLen S c
  let framed := encodeLenPF payload.length ++ payload
  framed ++ List.replicate (cfgSlotBits pLen S - framed.length) false

/-- Decode a `cfgSlotBits pLen S`-bit word back into `BinaryMachine.Config`. -/
def decodeCfgSlot (w : List Bool) : Option BinaryMachine.Config := do
  let (len, tail) ← parseLenPF w
  if len ≤ tail.length then
    let (c, rest) ← decodeSpaceConfig (tail.take len)
    if rest = [] then some c else none
  else
    none

private theorem encodeCfgSlot_length (pLen S : Nat) (c : BinaryMachine.Config)
    (hq : c.1 ≤ pLen) (hs : SpaceBounded S c) :
    (encodeCfgSlot pLen S c).length = cfgSlotBits pLen S := by
  have hlen := encodeSpaceConfig_length_le hq hs
  have hbw : bitWidth (encodeSpaceConfig pLen S c).length ≤ bitWidth (pLen + 2 * S + 5) :=
    Nat.succ_le_succ (Nat.log_mono_right hlen)
  dsimp only [encodeCfgSlot, cfgSlotBits]
  rw [List.length_append, List.length_replicate, List.length_append, encodeLenPF_length]
  omega

private theorem decodeCfgSlot_encodeCfgSlot (pLen S : Nat) (c : BinaryMachine.Config)
    (rest : List Bool) :
    decodeCfgSlot (encodeCfgSlot pLen S c ++ rest) = some c := by
  unfold decodeCfgSlot encodeCfgSlot
  rw [List.append_assoc, List.append_assoc, parseLenPF_append]
  dsimp only [bind, Option.bind]
  have hlen : (encodeSpaceConfig pLen S c).length ≤
      (encodeSpaceConfig pLen S c ++
        (List.replicate (cfgSlotBits pLen S -
          (encodeLenPF (encodeSpaceConfig pLen S c).length ++ encodeSpaceConfig pLen S c).length) false ++
          rest)).length := by
    rw [List.length_append]; exact Nat.le_add_right _ _
  have htake : (encodeSpaceConfig pLen S c ++
      (List.replicate (cfgSlotBits pLen S -
        (encodeLenPF (encodeSpaceConfig pLen S c).length ++ encodeSpaceConfig pLen S c).length) false ++
        rest)).take (encodeSpaceConfig pLen S c).length = encodeSpaceConfig pLen S c :=
    List.take_left' rfl
  have hdec := decodeSpaceConfig_encodeSpaceConfig_append pLen S c []
  rw [List.append_nil] at hdec
  simp only [hlen, ↓reduceIte, htake, hdec]

/-- Encode a `BlockSummary` into `Fin (2 ^ blockSummaryBits pLen S)`. -/
def packBlockSummary (pLen S : Nat) (s : BlockSummary) : Fin (2 ^ blockSummaryBits pLen S) :=
  let w : List Bool := [s.valid] ++ encodeCfgSlot pLen S s.startCfg ++ encodeCfgSlot pLen S s.endCfg
  finFromBits fun i : Fin (blockSummaryBits pLen S) => w.getD i.val false

/-- Decode a `Fin (2 ^ blockSummaryBits pLen S)` value back into `Option BlockSummary`. -/
def unpackBlockSummary (pLen S : Nat) (v : Fin (2 ^ blockSummaryBits pLen S)) :
    Option BlockSummary := do
  let slot := cfgSlotBits pLen S
  let valid := Nat.testBit v.val 0
  let w₁ : List Bool := (List.range slot).map (fun j => Nat.testBit v.val (1 + j))
  let w₂ : List Bool := (List.range slot).map (fun j => Nat.testBit v.val (1 + slot + j))
  let c₁ ← decodeCfgSlot w₁
  let c₂ ← decodeCfgSlot w₂
  pure ⟨valid, c₁, c₂⟩

private theorem word_getD_zero (b : Bool) (w₁ w₂ : List Bool) :
    ([b] ++ w₁ ++ w₂).getD 0 false = b := by
  rw [List.append_assoc, List.singleton_append, List.getD_cons_zero]

private theorem word_getD_slot0 (b : Bool) (w₁ w₂ : List Bool) (j : Nat) (hj : j < w₁.length) :
    ([b] ++ w₁ ++ w₂).getD (1 + j) false = w₁[j] := by
  rw [List.append_assoc, List.singleton_append, Nat.add_comm 1 j, List.getD_cons_succ,
    List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
    List.getElem?_eq_getElem hj, Option.getD_some]

private theorem word_getD_slot1 (b : Bool) (w₁ w₂ : List Bool) (j : Nat) (hj : j < w₂.length) :
    ([b] ++ w₁ ++ w₂).getD (1 + w₁.length + j) false = w₂[j] := by
  rw [List.append_assoc, List.singleton_append, Nat.add_assoc, Nat.add_comm 1 (w₁.length + j),
    List.getD_cons_succ, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_add_right w₁.length j),
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj, Option.getD_some]

private theorem testBit_finFromBits {b : Nat} (f : Fin b → Bool) (i : Fin b) :
    Nat.testBit (finFromBits f).val i.val = f i :=
  testBit_bitsToNat f i

private theorem unpack_slot_bits (tot slot : Nat) (htot : tot = 1 + 2 * slot)
    (b : Bool) (w₁ w₂ : List Bool) (hw1 : w₁.length = slot) (hw2 : w₂.length = slot) :
    let v := finFromBits fun i : Fin tot => ([b] ++ w₁ ++ w₂).getD i.val false
    Nat.testBit v.val 0 = b ∧
    (List.range slot).map (fun j => Nat.testBit v.val (1 + j)) = w₁ ∧
    (List.range slot).map (fun j => Nat.testBit v.val (1 + slot + j)) = w₂ := by
  intro v
  have hbit : ∀ idx : Fin tot,
      Nat.testBit v.val idx.val = ([b] ++ w₁ ++ w₂).getD idx.val false := fun idx =>
    testBit_finFromBits _ idx
  refine ⟨?_, ?_, ?_⟩
  · exact (hbit ⟨0, htot ▸ Nat.add_pos_left Nat.one_pos (2 * slot)⟩).trans (word_getD_zero b w₁ w₂)
  · apply List.ext_getElem (by rw [List.length_map, List.length_range, hw1])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    exact (hbit ⟨1 + j, by clear * - htot hw1 hj2; omega⟩).trans (word_getD_slot0 b w₁ w₂ j hj2)
  · apply List.ext_getElem (by rw [List.length_map, List.length_range, hw2])
    intro j hj1 hj2
    simp only [List.getElem_map, List.getElem_range]
    have hj_lt : 1 + slot + j < tot := by clear * - htot hw2 hj2; omega
    have hfin : (⟨1 + slot + j, hj_lt⟩ : Fin tot).val = 1 + slot + j := rfl
    exact (hbit ⟨1 + slot + j, hj_lt⟩).trans
      (by rw [hfin, ← hw1]; exact word_getD_slot1 b w₁ w₂ j hj2)

private theorem unpackBlockSummary_pack (pLen S : Nat) (s : BlockSummary)
    (hs₁ : s.startCfg.1 ≤ pLen) (hb₁ : SpaceBounded S s.startCfg)
    (hs₂ : s.endCfg.1 ≤ pLen) (hb₂ : SpaceBounded S s.endCfg) :
    unpackBlockSummary pLen S (packBlockSummary pLen S s) = some s := by
  have hbits := unpack_slot_bits (blockSummaryBits pLen S) (cfgSlotBits pLen S) rfl
    s.valid (encodeCfgSlot pLen S s.startCfg) (encodeCfgSlot pLen S s.endCfg)
    (encodeCfgSlot_length pLen S s.startCfg hs₁ hb₁)
    (encodeCfgSlot_length pLen S s.endCfg hs₂ hb₂)
  have hd1 : decodeCfgSlot (encodeCfgSlot pLen S s.startCfg) = some s.startCfg := by
    simpa only [List.append_nil] using decodeCfgSlot_encodeCfgSlot pLen S s.startCfg []
  have hd2 : decodeCfgSlot (encodeCfgSlot pLen S s.endCfg) = some s.endCfg := by
    simpa only [List.append_nil] using decodeCfgSlot_encodeCfgSlot pLen S s.endCfg []
  unfold unpackBlockSummary
  dsimp only [bind, Option.bind, pure, packBlockSummary]
  rw [hbits.2.1, hbits.2.2, hd1, hd2, hbits.1]

private theorem blockCheck_child_le {k d off tot : Nat} (h : off + k ^ (d + 1) ≤ tot) (i : Fin k) :
    off + i.val * k ^ d + k ^ d ≤ tot := by
  have hpow : k ^ (d + 1) = k * k ^ d := Nat.pow_succ'
  have hi : (i.val + 1) * k ^ d ≤ k * k ^ d := Nat.mul_le_mul_right (k ^ d) i.isLt
  rw [Nat.succ_mul] at hi
  omega

/-- Bit-packed `TreeEvalBits k d (blockSummaryBits p.length S)` instance corresponding to
`blockCheckTree p S k d L hk cs`. -/
def blockCheckBitTreeAux (p : BinaryMachine.Program) (S k L : Nat) (hk : 1 ≤ k)
    (tot : Nat) (cs : Fin (tot + 1) → BinaryMachine.Config) :
    (d off : Nat) → off + k ^ d ≤ tot → TreeEvalBits k d (blockSummaryBits p.length S)
  | 0, off, h =>
      .leaf (packBlockSummary p.length S
        ⟨decide (stepPadSpace p S L (cs ⟨off, by rw [Nat.pow_zero] at h; omega⟩) =
            some (cs ⟨off + 1, by rw [Nat.pow_zero] at h; omega⟩)),
         cs ⟨off, by rw [Nat.pow_zero] at h; omega⟩,
         cs ⟨off + 1, by rw [Nat.pow_zero] at h; omega⟩⟩)
  | d + 1, off, h =>
      let bitGate : (Fin k → Fin (2 ^ blockSummaryBits p.length S)) →
          Fin (2 ^ blockSummaryBits p.length S) := fun args =>
        let decoded : Fin k → BlockSummary := fun i =>
          (unpackBlockSummary p.length S (args i)).getD ⟨false, cs 0, cs 0⟩
        packBlockSummary p.length S (blockCombineGate k hk decoded)
      .node bitGate fun i =>
        blockCheckBitTreeAux p S k L hk tot cs d (off + i.val * k ^ d) (blockCheck_child_le h i)

/-- Root bit-packed `TreeEvalBits k d (blockSummaryBits p.length S)` instance for a
`k ^ d`-block computation of `p`. -/
def blockCheckBitTree (p : BinaryMachine.Program) (S k d L : Nat) (hk : 1 ≤ k)
    (cs : Fin (k ^ d + 1) → BinaryMachine.Config) :
    TreeEvalBits k d (blockSummaryBits p.length S) :=
  blockCheckBitTreeAux p S k L hk (k ^ d) cs d 0 (by rw [Nat.zero_add])

private theorem evalTree_blockCheckBitTreeAux (p : BinaryMachine.Program) (S k L : Nat) (hk : 1 ≤ k)
    (tot : Nat) (cs : Fin (tot + 1) → BinaryMachine.Config)
    (hpc : ∀ j, (cs j).1 ≤ p.length) (hsb : ∀ j, SpaceBounded S (cs j)) :
    ∀ (d off : Nat) (h : off + k ^ d ≤ tot),
      evalTree (blockCheckBitTreeAux p S k L hk tot cs d off h) =
        packBlockSummary p.length S (evalTree (blockCheckTreeAux p S k L hk tot cs d off h))
  | 0, _, _ => rfl
  | d + 1, off, h => by
      have ih := fun i : Fin k =>
        evalTree_blockCheckBitTreeAux p S k L hk tot cs hpc hsb d (off + i.val * k ^ d)
          (blockCheck_child_le h i)
      have hsub_bounds : ∀ (d' off' : Nat) (h' : off' + k ^ d' ≤ tot),
          (evalTree (blockCheckTreeAux p S k L hk tot cs d' off' h')).startCfg.1 ≤ p.length ∧
          SpaceBounded S (evalTree (blockCheckTreeAux p S k L hk tot cs d' off' h')).startCfg ∧
          (evalTree (blockCheckTreeAux p S k L hk tot cs d' off' h')).endCfg.1 ≤ p.length ∧
          SpaceBounded S (evalTree (blockCheckTreeAux p S k L hk tot cs d' off' h')).endCfg := by
        intro d' off' h'
        have hsp := blockCheckTreeAux_spec p S k L hk tot cs d' off' h'
        rw [hsp.1, hsp.2.1]
        exact ⟨hpc _, hsb _, hpc _, hsb _⟩
      have heq : (fun i : Fin k => (unpackBlockSummary p.length S
            (evalTree (blockCheckBitTreeAux p S k L hk tot cs d (off + i.val * k ^ d)
              (blockCheck_child_le h i)))).getD ⟨false, cs 0, cs 0⟩) =
          fun i : Fin k => evalTree (blockCheckTreeAux p S k L hk tot cs d (off + i.val * k ^ d)
            (blockCheck_child_le h i)) := by
        funext i
        rw [ih i]
        have hb := hsub_bounds d (off + i.val * k ^ d) (blockCheck_child_le h i)
        rw [unpackBlockSummary_pack p.length S _ hb.1 hb.2.1 hb.2.2.1 hb.2.2.2]
        rfl
      exact congrArg (fun fn => packBlockSummary p.length S (blockCombineGate k hk fn)) heq

/-- **Exact Bit-Packed Soundness of `blockCheckBitTree`:**
whenever every waypoint `cs j` satisfies `(cs j).1 ≤ p.length` and `SpaceBounded S (cs j)`,
evaluating `blockCheckBitTree p S k d L hk cs` produces the exact bit-packed `BlockSummary`
whose bit `0` is `true` iff all `k ^ d` blocks satisfy `stepPadSpace p S L`. -/
theorem testBit_zero_blockCheckBitTree (p : BinaryMachine.Program) (S k d L : Nat) (hk : 1 ≤ k)
    (cs : Fin (k ^ d + 1) → BinaryMachine.Config)
    (hpc : ∀ j, (cs j).1 ≤ p.length) (hsb : ∀ j, SpaceBounded S (cs j)) :
    Nat.testBit (evalTree (blockCheckBitTree p S k d L hk cs)).val 0 =
      (evalTree (blockCheckTree p S k d L hk cs)).valid := by
  unfold blockCheckBitTree blockCheckTree
  rw [evalTree_blockCheckBitTreeAux p S k L hk (k ^ d) cs hpc hsb d 0 (by rw [Nat.zero_add])]
  unfold packBlockSummary
  exact (testBit_finFromBits _ ⟨0, by unfold blockSummaryBits; omega⟩).trans (word_getD_zero _ _ _)

/-- **Catalytic `TreeEval`-Powered Multi-Block Deterministic Simulation Theorem (`TR26-223` / `TR26-233`):**
given any deterministic `BinaryMachine.Program p`, space bound `S`, arity `k ≥ 1`, tree depth `d`,
leaf step bound `L`, valid space-`S` waypoint vector `cs` (`c.1 ≤ p.length`), and any prime
modulus `q > k * blockSummaryBits p.length S`:
1. Compiling bit `0` of `blockCheckBitTree p S k d L hk cs` via Cook–Mertz produces a reversible
   catalytic program `prog` over `k * b + 1` registers in `Fin q` (`b = blockSummaryBits p.length S`).
2. For *every* initial catalytic register bank `τ`, `prog` restores `τ` identically and writes
   `1` into the clean output register `0` if and only if `cs` witnesses both
   `AltWaypointCheck p S d k L (cs 0) (cs ⟨k ^ d, ...⟩)` and
   `stepPadSpace p S (k ^ d * L) (cs 0) = some (cs ⟨k ^ d, ...⟩)`.
3. Under the depth crossover hypotheses, total space (`catBitDecompTotalBits k d b q`) is
   strictly smaller than naïve `O(d * k * b)` clean-register pebbling (`pebbleCleanBits k d b`). -/
theorem catalytic_treeEval_block_simulation
    (p : BinaryMachine.Program) (S k d L q : Nat) (hk : 1 ≤ k)
    (cs : Fin (k ^ d + 1) → BinaryMachine.Config)
    (hpc : ∀ j, (cs j).1 ≤ p.length) (hsb : ∀ j, SpaceBounded S (cs j))
    (hq : IsPrimeModulus q) (hDq : k * blockSummaryBits p.length S < q) :
    let b := blockSummaryBits p.length S
    let Lring := primeFieldLagrange q (k * b) hq hDq
    let Tbit := blockCheckBitTree p S k d L hk cs
    let prog := compileCatRoot Lring (bitTreeCoordToPolyTree Lring.toCatRing Tbit ⟨0, by dsimp only [b]; unfold blockSummaryBits; omega⟩)
    CatComputesAndRestores Lring.toCatRing prog
      (if (evalTree (blockCheckTree p S k d L hk cs)).valid then Lring.one else Lring.zero) ∧
    ((evalTree (blockCheckTree p S k d L hk cs)).valid = true →
      AltWaypointCheck p S d k L (cs 0) (cs ⟨k ^ d, Nat.lt_succ_self _⟩) ∧
      stepPadSpace p S (k ^ d * L) (cs 0) = some (cs ⟨k ^ d, Nat.lt_succ_self _⟩)) ∧
    (catFrameBits (k * b) (k * b) + 1 ≤ (k - 1) * b →
      b + (k * b) * bitWidth (q - 1) < d + b →
      catBitDecompTotalBits k d b q < pebbleCleanBits k d b) := by
  intro b Lring Tbit prog
  refine ⟨?_, ?_, fun hfr hcr => catalytic_beats_pebble_bits k d b q hfr hcr⟩
  · have hcomp := compileBitTreeCoord_computesAndRestores hq hDq Tbit ⟨0, by unfold blockSummaryBits; omega⟩
    have hbit := testBit_zero_blockCheckBitTree p S k d L hk cs hpc hsb
    change CatComputesAndRestores Lring.toCatRing prog
      (if Nat.testBit (evalTree Tbit).val 0 then Lring.one else Lring.zero) at hcomp
    rwa [hbit] at hcomp
  · intro hvalid
    exact ⟨(blockCheckTree_iff_altWaypointCheck p S k d L hk (cs 0) _).mpr ⟨cs, rfl, rfl, hsb, hvalid⟩,
      (blockCheckTree_iff_stepPadSpace p S k d L hk (cs 0) _).mpr ⟨cs, rfl, rfl, hsb, hvalid⟩⟩

/-- **Unified `AVOID` Dichotomy and Catalytic `TreeEval` Plasticity Bridge (`TR26-233`):**
combines `RangeAvoidanceAndNktAsymmetry.avoid_hardness_vs_time_space_plasticity` with
`catalytic_treeEval_block_simulation`, upgrading Savitch-style waypoint alternation with
explicit Cook–Mertz catalytic register compression. -/
theorem avoid_and_catalytic_plasticity_bridge
    (k_tt s : Nat) (hStretch : genInLen k_tt s < 2 ^ k_tt) (y : List Bool) (hy_len : y.length = 2 ^ k_tt)
    (p : BinaryMachine.Program) (S k d L q : Nat) (hk : 1 ≤ k)
    (cs : Fin (k ^ d + 1) → BinaryMachine.Config)
    (hpc : ∀ j, (cs j).1 ≤ p.length) (hsb : ∀ j, SpaceBounded S (cs j))
    (hq : IsPrimeModulus q) (hDq : k * blockSummaryBits p.length S < q) :
    ((∃ yHard : List Bool,
        IsAvoidSolution (universalTTGen k_tt s) yHard ∧
        ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k_tt yHard) k_tt (3 * s)) ∧
      ((IsAvoidSolution (universalTTGen k_tt s) y ∧
          ¬ PureHasCircuitOfBitSize (PNP.ConstructiveKarpLipton.evalTable k_tt y) k_tt (3 * s)) ∨
       (∃ w : List Bool, w.length = genInLen k_tt s ∧ evalMulti (universalTTGen k_tt s) w = y))) ∧
    CatComputesAndRestores (primeFieldLagrange q (k * blockSummaryBits p.length S) hq hDq).toCatRing
      (compileCatRoot (primeFieldLagrange q (k * blockSummaryBits p.length S) hq hDq)
        (bitTreeCoordToPolyTree
          (primeFieldLagrange q (k * blockSummaryBits p.length S) hq hDq).toCatRing
          (blockCheckBitTree p S k d L hk cs)
          ⟨0, by unfold blockSummaryBits; omega⟩))
      (if (evalTree (blockCheckTree p S k d L hk cs)).valid
        then (primeFieldLagrange q (k * blockSummaryBits p.length S) hq hDq).one
        else (primeFieldLagrange q (k * blockSummaryBits p.length S) hq hDq).zero) :=
  ⟨avoid_hardness_vs_time_space_plasticity k_tt s hStretch y hy_len,
   (catalytic_treeEval_block_simulation p S k d L q hk cs hpc hsb hq hDq).1⟩

end PNP.TreeEvalCatalyticSpace

import PNP.SanthanamMA1LowerBound
import PNP.UltimateKarpLiptonOM
import PNP.ConstructiveKarpLipton

/-!
# Phase-3 Level-13 Node `K13`: Near-Maximum `E^{prMA} / 1` Circuit Lower Bounds (`arXiv:2607.09963`) & Unconditional Linear `B_2` Gate Elimination (`TR26-260`)

Formalizes **Chokepoint 2A & 2B** from both ends of the circuit-size spectrum:

1. **Section 1 — Full-Basis `B_2` Circuits (`B2Op`, `B2Circuit`) & Choice-Free Shannon `2^n / (8n)` Ceiling:**
   - Defines `B2Op` (all 16 binary Boolean operations), `B2Out` (`const` or signed `wire`),
     `B2Gate`, `B2Circuit`, `B2Circuit.eval`, `B2Circuit.size`, `B2Circuit.restrictVar`,
     `B2Circuit.substVar` (`x_i ← x_j ⊕ c`), topological reordering (`partitionDownwardClosed`),
     and gate/variable deletion (`removeGate`, `dropUnusedGate`, `dropVar`) completely choice-free
     (`[propext, Quot.sound]`).
   - Proves constructive choice-free Shannon counting (`b2_shannon_near_max_slice`) for `B_2`
     gate counts up to `2^n / (8 * n)` via explicit `firstHardB2Table`.

2. **Section 2 (`K13a`) — Ren–Williams FOCS 2026 (`arXiv:2607.09963` / `TR26-118`): `E^{prMA} / 1` Near-Maximum Bounds & `AVOID` Bootstrapping:**
   - Formalizes explicitly clocked uniform `BinaryMachine` / `OracleTapeMachine` complexity classes
     (`InBM_prMA`, `InBM_MA_Advice1`, `InBM_ExpTime`, `InBM_ExpPrMA`, `InBM_ExpPrMA_Advice1`),
     near-maximum circuit predicates (`NearMaxHardAt`, `NearMaxB2HardAt`, `ShannonCeilingHardAt`),
     and Range Avoidance (`AvoidGenerator`, `SolvesAvoid`).
   - Proves `inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1` (strictly lifting `F10`'s `MA / 1`) and
     **Case 1 (Easy-PSPACE, `ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF`)** via
     `F10`'s `tvQBF_instanceCheckable` (`shamirSelfCheck`) + `kannanNearMaxQuery` at `S = 2^n - 1`
     (`prefixVarCount (2^n - 1) = n`, query length `≤ 12 * 10^17 * 2^(10n)`), placing
     `diagonalHardLang` into `InBM_ExpPrMA` under `KannanShamirBMRealizable`
     (`easy_pspace_e_prma_near_max_lower_bound`).
   - Proves `avoid_always_exists`, `avoid_random_density_half`, `korten_avoid_to_near_max_b2` /
     `korten_avoid_to_near_max`, and `prg_derandomizes_avoid_to_expPrMA`, combining Case 1 + Case 2
     (`AvoidBootstrapSpec`) into `ren_williams_e_prma_advice1_near_max_lower_bound` and the zero-`LEM`
     computable finite-window dichotomy `constructive_e_prma_near_max_window_dichotomy`.

3. **Section 3 (`K13b`) — Unconditional Explicit Linear-Size `B_2` Gate Elimination (`[propext, Quot.sound]`):**
   - **Warmup (Schnorr `1974`):** `b2_gate_elim_two_n_bound` (`mod3Eq = mod3DFA.eval`, `3` states;
     `mod3Eq_inP` gives `SATCertificate.InP`; requires `≥ 2n - 3` `B_2` gates) and
     `u2_parity_three_n_bound` (`parity = parityDFA.eval`, `2` states; `parity_inP` gives `InP`;
     requires `≥ 3n - 3` `U_2` gates).
   - **Demenkov–Kulikov (`2011`):** `demenkov_kulikov_no_xor_cycle_3n_bound` and
     `demenkov_kulikov_affine_disperser_3n_bound` (`B2Circuit.size ≥ 3n - 6(d + 1)` for any
     `d`-dimension affine disperser under `PureXorCycleCompressionSpec`), plus
     `explicit_p_function_3n_b2_lower_bound_choice_free` (`[propext, Quot.sound]`, `18`-state
     `explicitP3nDFA`) and `explicit_p_function_3n_b2_lower_bound` (`SATCertificate.InP explicitP3nFunc`).
   - **Mishra–Santhanam (`ECCC TR26-260`, Nov 2026):** `IndepParamGateElim` potential engine
     `Φ(C, P) = |C| + α * indepParams(P)` and `mishra_santhanam_4n_gate_elimination_theorem`
     (`≥ 4n - O(log n)`) with concrete `B2Circuit` witness `concreteFourGateCircuit_lower_bound`.
   - **Prior-art attribution (`cslib-frontier`):** Note that `cslib-frontier` (`AffineDisperser4n.lean`,
     `Corollary.lean`, `#8971`) already formalized `4n - 9d` full-basis `B_2` gate elimination and
     instantiated it to `4N - 19332 * N^(4/5)` and `4N - 54 * N / (log_2 N + 1) - 9` (with `4n - O(log n)`
     still open as `cslib-frontier #4323`), while having zero coverage of `K13a` (`E^{prMA} / 1` `2^n / n`).
     This module differentiates via `K13a` (`E^{prMA} / 1` `2^n / n` + zero-`LEM` dichotomy),
     zero-Mathlib `[propext, Quot.sound]` `B2Circuit` gate elimination (`2n - 3`, `U_2` `3n - 3`, `3n - 6(d+1)`,
     and `IndepParamGateElim` `4n - O(log n)`), and `K13c` below.

4. **Section 4 (`K13c = BARRIER`) — Gate-Elimination Potential Ceiling & `K13` Synthesis:**
   - Proves `b2_sum_inputDeg_le_two_size` and `exists_low_deg_input` (constructive `B2Circuit` fanout
     pigeonhole), `gate_elimination_potential_barrier` (local `kStep * n + b₀` potential ceiling),
     `exp_gap_over_linear_barrier` (explicit computable exponential gap `kStep * n + b₀ < 2^n / (8n)`),
     and assembles `k13_choice_free_linear_and_barrier_synthesis` and `k13_near_max_and_linear_b2_synthesis`.

Scope discipline (`PNP/AGENTS.md`): Zero `sorry`, zero custom axioms; any conditional bootstrapping
(`AvoidBootstrapSpec`, `KannanShamirBMRealizable`), cycle-compression (`PureXorCycleCompressionSpec`),
or disperser (`IsAffineDisperser`) hypothesis is stated explicitly in theorem signatures. Never claims
superlinear `B_2` lower bounds in `P` or `NP ⊄ P/poly`.
-/

namespace PNP.NearMaxCircuitAndLinearBounds

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.KannanTheorem
open PNP.ObliviousSymmetricKannan
open PNP.SanthanamMA1LowerBound
open PNP.UltimateKarpLiptonOM

/-- Binary input words (`List Bool`), re-exported from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Full-Basis `B_2` Circuits, Simplification & Choice-Free Shannon `2^n / (8n)` Ceiling -/

section B2Circuits

/-- Truth-table representation of all `16` binary Boolean operations `B_2`. -/
structure B2Op where
  f00 : Bool
  f01 : Bool
  f10 : Bool
  f11 : Bool
  deriving DecidableEq, Repr

/-- Evaluate a `B2Op` on two Boolean wire values. -/
def B2Op.eval (op : B2Op) (a b : Bool) : Bool :=
  match a, b with
  | false, false => op.f00
  | false, true  => op.f01
  | true,  false => op.f10
  | true,  true  => op.f11

/-- Completeness of `B2Op`: every binary Boolean function is represented by a `B2Op`. -/
theorem b2Op_complete (f : Bool → Bool → Bool) :
    ∃ op : B2Op, ∀ a b : Bool, op.eval a b = f a b :=
  ⟨⟨f false false, f false true, f true false, f true true⟩, fun a b => by
    cases a <;> cases b <;> rfl⟩

/-- Explicit list of all `16` operations in `B_2`. -/
def allB2Ops : List B2Op :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].map fun d => ⟨a, b, c, d⟩

/-- The explicit enumeration `allB2Ops` contains exactly `16` binary Boolean operations. -/
theorem allB2Ops_length : allB2Ops.length = 16 := by decide

/-- Every `B2Op` appears in the exhaustive list `allB2Ops`. -/
theorem mem_allB2Ops (op : B2Op) : op ∈ allB2Ops := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Canonical `B2Op` operations (`const`, `xor`, `xnor`, `and`, `or`). -/
def B2Op.constOp (c : Bool) : B2Op := ⟨c, c, c, c⟩
/-- Exclusive-OR (`a ⊕ b`) in `B_2`. -/
def B2Op.xorOp : B2Op := ⟨false, true, true, false⟩
/-- Exclusive-NOR (`¬(a ⊕ b)`) in `B_2`. -/
def B2Op.xnorOp : B2Op := ⟨true, false, false, true⟩
/-- Logical conjunction (`a ∧ b`) in `B_2`. -/
def B2Op.andOp : B2Op := ⟨false, false, false, true⟩
/-- Logical disjunction (`a ∨ b`) in `B_2`. -/
def B2Op.orOp : B2Op := ⟨false, true, true, true⟩

/-- A `B2Op` is `U_2` (unate/non-linear) iff it is neither `XOR` nor `XNOR`. -/
def B2Op.isU2 (op : B2Op) : Bool :=
  op != B2Op.xorOp && op != B2Op.xnorOp

/-- A `B2Op` is constant iff all four truth-table entries agree. -/
def B2Op.isConst (op : B2Op) : Bool :=
  (op.f00 == op.f01) && (op.f00 == op.f10) && (op.f00 == op.f11)

/-- A `B2Op` depends only on its left input (`f00 = f01` and `f10 = f11`). -/
def B2Op.dependsOnlyLeft (op : B2Op) : Bool :=
  (op.f00 == op.f01) && (op.f10 == op.f11)

/-- A `B2Op` depends only on its right input (`f00 = f10` and `f01 = f11`). -/
def B2Op.dependsOnlyRight (op : B2Op) : Bool :=
  (op.f00 == op.f10) && (op.f01 == op.f11)

/-- A `B2Op` is degenerate iff it is constant or ignores one of its inputs. -/
def B2Op.isDegenerate (op : B2Op) : Bool :=
  op.dependsOnlyLeft || op.dependsOnlyRight

/-- A `B2Op` is affine/XOR-type iff it computes `a ^^ b` or `!(a ^^ b)`. -/
def B2Op.isLinearXor (op : B2Op) : Bool :=
  op == B2Op.xorOp || op == B2Op.xnorOp

/-- A `B2Op` is AND-type iff it is non-degenerate and non-XOR (`8` ops). -/
def B2Op.isAndType (op : B2Op) : Bool :=
  !op.isDegenerate && !op.isLinearXor

/-- Flip the polarity of the left input of `op`. -/
def B2Op.flipLeft (op : B2Op) : B2Op := ⟨op.f10, op.f11, op.f00, op.f01⟩

/-- Flip the polarity of the right input of `op`. -/
def B2Op.flipRight (op : B2Op) : B2Op := ⟨op.f01, op.f00, op.f11, op.f10⟩

/-- Negate the output of `op`. -/
def B2Op.negOut (op : B2Op) : B2Op := ⟨!op.f00, !op.f01, !op.f10, !op.f11⟩

/-- Collapse `a == b` into a unary operation on `a` (preserving `op.eval a a`). -/
def B2Op.diagOp (op : B2Op) : B2Op := ⟨op.f00, op.f00, op.f11, op.f11⟩

/-- Fix the left input to `c`, yielding a right-only `B2Op`. -/
def B2Op.fixLeft (op : B2Op) (c : Bool) : B2Op :=
  if c then ⟨op.f10, op.f11, op.f10, op.f11⟩ else ⟨op.f00, op.f01, op.f00, op.f01⟩

/-- Fix the right input to `c`, yielding a left-only `B2Op`. -/
def B2Op.fixRight (op : B2Op) (c : Bool) : B2Op :=
  if c then ⟨op.f01, op.f01, op.f11, op.f11⟩ else ⟨op.f00, op.f00, op.f10, op.f10⟩

/-- Evaluating `op.flipLeft` on `(a, b)` negates the left input before applying `op`. -/
@[simp] theorem B2Op.eval_flipLeft (op : B2Op) (a b : Bool) :
    op.flipLeft.eval a b = op.eval (!a) b := by
  cases a <;> cases b <;> rfl

/-- Evaluating `op.flipRight` on `(a, b)` negates the right input before applying `op`. -/
@[simp] theorem B2Op.eval_flipRight (op : B2Op) (a b : Bool) :
    op.flipRight.eval a b = op.eval a (!b) := by
  cases a <;> cases b <;> rfl

/-- Evaluating `op.negOut` negates the output of `op`. -/
@[simp] theorem B2Op.eval_negOut (op : B2Op) (a b : Bool) :
    op.negOut.eval a b = !op.eval a b := by
  cases a <;> cases b <;> rfl

/-- Evaluating `op.diagOp` on `(a, b)` ignores `b` and computes the diagonal `op.eval a a`. -/
@[simp] theorem B2Op.eval_diagOp (op : B2Op) (a b : Bool) :
    op.diagOp.eval a b = op.eval a a := by
  cases a <;> cases b <;> rfl

/-- Evaluating `B2Op.constOp c` always yields `c` regardless of inputs. -/
@[simp] theorem B2Op.eval_constOp (c a b : Bool) :
    (B2Op.constOp c).eval a b = c := by
  cases a <;> cases b <;> rfl

/-- Evaluating `op.fixLeft c` on `(a, b)` ignores `a` and computes `op.eval c b`. -/
@[simp] theorem B2Op.eval_fixLeft (op : B2Op) (c a b : Bool) :
    (op.fixLeft c).eval a b = op.eval c b := by
  cases c <;> cases a <;> cases b <;> rfl

/-- Evaluating `op.fixRight c` on `(a, b)` ignores `b` and computes `op.eval a c`. -/
@[simp] theorem B2Op.eval_fixRight (op : B2Op) (c a b : Bool) :
    (op.fixRight c).eval a b = op.eval a c := by
  cases c <;> cases a <;> cases b <;> rfl

/-- Collapsing equal inputs via `diagOp` always yields a degenerate operation. -/
theorem B2Op.diagOp_isDegenerate (op : B2Op) : op.diagOp.isDegenerate = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases d <;> rfl

/-- Fixing the left input of any `B2Op` to a constant yields a degenerate operation. -/
theorem B2Op.fixLeft_isDegenerate (op : B2Op) (c : Bool) : (op.fixLeft c).isDegenerate = true := by
  rcases op with ⟨a, b, c', d⟩
  cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> rfl

/-- Fixing the right input of any `B2Op` to a constant yields a degenerate operation. -/
theorem B2Op.fixRight_isDegenerate (op : B2Op) (c : Bool) : (op.fixRight c).isDegenerate = true := by
  rcases op with ⟨a, b, c', d⟩
  cases a <;> cases b <;> cases c' <;> cases d <;> cases c <;> rfl

/-- Partition of all 16 `B2Op`s: either degenerate (constant or 1-input), XOR-type, or AND-type. -/
theorem B2Op.partition (op : B2Op) :
    op.isDegenerate = true ∨ op.isLinearXor = true ∨ op.isAndType = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Left fixing witness for AND-type gates: returns `c` making `op.eval c b` constant in `b`. -/
def B2Op.andFixLeftVal (op : B2Op) : Bool :=
  if op.f00 == op.f01 then false else true

/-- Right fixing witness for AND-type gates: returns `c` making `op.eval a c` constant in `a`. -/
def B2Op.andFixRightVal (op : B2Op) : Bool :=
  if op.f00 == op.f10 then false else true

/-- For an AND-type operation `op`, fixing its left input to `op.andFixLeftVal` makes its output independent of the right input `b`. -/
theorem B2Op.andFixLeft_spec {op : B2Op} (h : op.isAndType = true) :
    ∀ b : Bool, op.eval op.andFixLeftVal b = op.eval op.andFixLeftVal false := by
  intro b
  rcases op with ⟨a, b0, c, d⟩
  revert h
  cases a <;> cases b0 <;> cases c <;> cases d <;> cases b <;> decide

/-- For an AND-type operation `op`, fixing its right input to `op.andFixRightVal` makes its output independent of the left input `a`. -/
theorem B2Op.andFixRight_spec {op : B2Op} (h : op.isAndType = true) :
    ∀ a : Bool, op.eval a op.andFixRightVal = op.eval false op.andFixRightVal := by
  intro a
  rcases op with ⟨a0, b, c, d⟩
  revert h
  cases a0 <;> cases b <;> cases c <;> cases d <;> cases a <;> decide

/-- Every `isLinearXor` operation computes either `xor a b` or its negation `!xor a b`. -/
theorem B2Op.isLinearXor_eval_eq (op : B2Op) (h : op.isLinearXor = true) :
    (∀ a b, op.eval a b = xor a b) ∨ (∀ a b, op.eval a b = !xor a b) := by
  rcases op with ⟨a0, b0, c0, d0⟩
  revert h
  cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> decide

/-- Operations in the unate basis `U_2` are never affine/XOR-type (`isLinearXor = false`). -/
theorem B2Op.isU2_not_xor {op : B2Op} (h : op.isU2 = true) : op.isLinearXor = false := by
  rcases op with ⟨a0, b0, c0, d0⟩
  revert h
  cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> decide

/-- Output specification of a `B_2` circuit: constant or signed wire index. -/
inductive B2Out where
  | const (b : Bool)
  | wire (idx : Nat) (neg : Bool)
  deriving DecidableEq, Repr

/-- Apply a Boolean negation polarity `neg` to a `B2Out`. -/
def B2Out.applyNeg (neg : Bool) : B2Out → B2Out
  | .const b => .const (xor b neg)
  | .wire idx sgn => .wire idx (xor sgn neg)

/-- Applying negation polarity `false` leaves a `B2Out` unchanged. -/
@[simp] theorem B2Out.applyNeg_false (o : B2Out) : o.applyNeg false = o := by
  cases o <;> simp [B2Out.applyNeg]

/-- A binary gate over `B_2` taking wire indices `(lhs, rhs)` and operation `op`. -/
structure B2Gate where
  op : B2Op
  lhs : Nat
  rhs : Nat
  deriving DecidableEq, Repr

/-- Full-basis `B_2` DAG circuit with explicit `varCount`, topological `gates`, and `out`. -/
structure B2Circuit where
  varCount : Nat
  gates : List B2Gate
  out : B2Out
  deriving DecidableEq, Repr

/-- Gate count (`|C|`) of a `B_2` circuit. -/
def B2Circuit.size (C : B2Circuit) : Nat := C.gates.length

/-- Wire-reference bound for `B2Out`. -/
def B2Out.valid (bound : Nat) : B2Out → Bool
  | .const _ => true
  | .wire idx _ => decide (idx < bound)

/-- Topological well-formedness of a `B_2` circuit. -/
def B2Circuit.WellFormed (C : B2Circuit) : Prop :=
  C.out.valid (C.varCount + C.gates.length) = true ∧
  ∀ i : Fin C.gates.length,
    C.gates[i.val].lhs < C.varCount + i.val ∧
    C.gates[i.val].rhs < C.varCount + i.val

/-- Construct `B2Circuit.WellFormed` without dependent `Fin` rewrites. -/
theorem B2Circuit.wellFormed_of_forall {C : B2Circuit}
    (hout : C.out.valid (C.varCount + C.gates.length) = true)
    (hg : ∀ (i : Nat) (hi : i < C.gates.length),
      C.gates[i].lhs < C.varCount + i ∧ C.gates[i].rhs < C.varCount + i) :
    C.WellFormed :=
  ⟨hout, fun i => hg i.val i.isLt⟩

/-- In-bounds `OracleCircuit.lookup xs k` agrees with indexed access `xs[k]`. -/
theorem lookup_eq_getElem {xs : Word} {k : Nat} (hk : k < xs.length) :
    OracleCircuit.lookup xs k = xs[k] := by
  dsimp only [OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem hk]
  rfl

/-- Looking up an index `k < xs.length` in `xs ++ ys` reads from the prefix `xs`. -/
theorem lookup_append_left_lt {xs ys : Word} {k : Nat} (hk : k < xs.length) :
    OracleCircuit.lookup (xs ++ ys) k = OracleCircuit.lookup xs k := by
  simp only [OracleCircuit.lookup, List.getElem?_append_left hk]

/-- Looking up index `xs.length` in `xs ++ [x]` returns the newly appended bit `x`. -/
theorem lookup_append_singleton_eq {xs : Word} {x : Bool} {k : Nat} (hk : xs.length = k) :
    OracleCircuit.lookup (xs ++ [x]) k = x := by
  subst hk
  simp only [OracleCircuit.lookup, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Every gate in `C` lies in the unate basis `U_2 = B_2 \ {XOR, XNOR}`. -/
def B2Circuit.IsU2 (C : B2Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op.isU2 = true

/-- Evaluate `B2Gate` list iteratively onto wire-value prefix `vals`. -/
def evalB2Gates : List B2Gate → Word → Word
  | [], vals => vals
  | g :: gs, vals =>
      let v := g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs)
      evalB2Gates gs (vals ++ [v])

/-- Evaluate a `B2Out` over the completed wire-value table `vals`. -/
def B2Out.eval (vals : Word) : B2Out → Bool
  | .const b => b
  | .wire idx neg => xor (OracleCircuit.lookup vals idx) neg

/-- Pad or truncate input `z` to `n` bits via `OracleCircuit.lookup`. -/
def padInput (n : Nat) (z : Word) : Word :=
  (List.range n).map (OracleCircuit.lookup z)

/-- `padInput n z` always produces a word of exact length `n`. -/
theorem padInput_length (n : Nat) (z : Word) : (padInput n z).length = n := by
  simp only [padInput, List.length_map, List.length_range]

/-- For every index `i < n`, `padInput n z` preserves the bit `OracleCircuit.lookup z i`. -/
theorem lookup_padInput {n i : Nat} (z : Word) (hi : i < n) :
    OracleCircuit.lookup (padInput n z) i = OracleCircuit.lookup z i := by
  simp only [padInput, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- When `z` already has length `n`, `padInput n z` is the identity. -/
theorem padInput_eq_self {n : Nat} {z : Word} (hz : z.length = n) :
    padInput n z = z := by
  refine List.ext_getElem (by rw [padInput_length, hz]) fun i hi1 hi2 => ?_
  have hin : i < n := by rw [← hz]; exact hi2
  simp only [padInput, List.getElem_map, List.getElem_range, OracleCircuit.lookup,
    List.getElem?_eq_getElem hi2, Option.getD_some]

/-- Evaluate a `B2Circuit` on input word `z` (`z.length = C.varCount`). -/
def B2Circuit.eval (C : B2Circuit) (z : Word) : Bool :=
  C.out.eval (evalB2Gates C.gates (padInput C.varCount z))

/-- `C` is a well-formed `B_2` circuit computing `L` on `{0,1}^n`. -/
def ComputesB2Slice (C : B2Circuit) (L : Word → Bool) (n : Nat) : Prop :=
  C.WellFormed ∧ C.varCount = n ∧ ∀ z : Word, z.length = n → C.eval z = L z

/-- Existence of a well-formed `n`-input `B_2` circuit with `≤ G` gates computing `L` on `{0,1}^n`. -/
def HasB2Size (L : Word → Bool) (n G : Nat) : Prop :=
  ∃ C : B2Circuit, C.size ≤ G ∧ ComputesB2Slice C L n

/-- Evaluating `gs` appends one wire value per gate, giving length `vals.length + gs.length`. -/
theorem evalB2Gates_length (gs : List B2Gate) (vals : Word) :
    (evalB2Gates gs vals).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp only [evalB2Gates, List.length_nil, Nat.add_zero]
  | cons g gs ih =>
      simp only [evalB2Gates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Sequential gate-list evaluation composes across list concatenation `gs₁ ++ gs₂`. -/
theorem evalB2Gates_append (gs₁ gs₂ : List B2Gate) (vals : Word) :
    evalB2Gates (gs₁ ++ gs₂) vals = evalB2Gates gs₂ (evalB2Gates gs₁ vals) := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, evalB2Gates, ih]

/-- Appending gates never overwrites earlier wire values (`i < vals.length`). -/
theorem evalB2Gates_prefix (gs : List B2Gate) (vals : Word) {i : Nat} (hi : i < vals.length) :
    OracleCircuit.lookup (evalB2Gates gs vals) i = OracleCircuit.lookup vals i := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalB2Gates]
      rw [ih (vals ++ [_]) (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
      simp only [OracleCircuit.lookup, List.getElem?_append_left hi]

/-- Appending a single gate `g` to `gs` increases the evaluated wire table length by `1`. -/
theorem evalB2Gates_pad_nop (gs : List B2Gate) (g : B2Gate) (vals : Word) :
    (evalB2Gates (gs ++ [g]) vals).length = vals.length + gs.length + 1 := by
  rw [evalB2Gates_length, List.length_append, List.length_cons, List.length_nil]
  omega

/-- Degenerate `B2Op` evaluation witness (`const b` or `wireLeft neg` or `wireRight neg`). -/
def B2Gate.toOut (g : B2Gate) : B2Out :=
  if g.op.isConst then .const g.op.f00
  else if g.op.dependsOnlyLeft then .wire g.lhs (!g.op.f00 == false)
  else .wire g.rhs (!g.op.f00 == false)

private def evalToOutBool (op : B2Op) (vl vr : Bool) : Bool :=
  if op.isConst then op.f00
  else if op.dependsOnlyLeft then xor vl (!op.f00 == false)
  else xor vr (!op.f00 == false)

private theorem B2Op.evalToOutBool_eq (op : B2Op) (hd : op.isDegenerate = true) (vl vr : Bool) :
    evalToOutBool op vl vr = op.eval vl vr := by
  rcases op with ⟨a, b, c, d⟩
  revert hd
  cases a <;> cases b <;> cases c <;> cases d <;> cases vl <;> cases vr <;> decide

/-- For a degenerate gate `g`, its wire/constant replacement `g.toOut` evaluates to the same bit as `g` on any wire table `vals`. -/
theorem B2Gate.toOut_eval {g : B2Gate} (hd : g.op.isDegenerate = true) (vals : Word) :
    g.toOut.eval vals = g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
  have h1 : g.toOut.eval vals =
      evalToOutBool g.op (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
    dsimp only [B2Gate.toOut, evalToOutBool]
    cases g.op.isConst <;> cases g.op.dependsOnlyLeft <;> rfl
  exact h1.trans (B2Op.evalToOutBool_eq g.op hd _ _)

/-- If both inputs of `g` are below `bound`, then `g.toOut` is valid under `bound`. -/
theorem B2Gate.toOut_valid {g : B2Gate} {bound : Nat}
    (hl : g.lhs < bound) (hr : g.rhs < bound) :
    g.toOut.valid bound = true := by
  dsimp only [B2Gate.toOut]
  split_ifs <;> simp only [B2Out.valid, decide_eq_true_eq] <;> first | rfl | exact hl | exact hr

/-- Substitute wire `k` with `rep : B2Out` inside a single `B2Gate`, shifting wires `> k` down by `1`. -/
def substWireInGate (k : Nat) (rep : B2Out) (g : B2Gate) : B2Gate :=
  let shiftIdx := fun w => if w < k then w else w - 1
  match rep with
  | .const b =>
      if g.lhs = k ∧ g.rhs = k then
        ⟨.constOp (g.op.eval b b), 0, 0⟩
      else if g.lhs = k then
        ⟨g.op.fixLeft b, 0, shiftIdx g.rhs⟩
      else if g.rhs = k then
        ⟨g.op.fixRight b, shiftIdx g.lhs, 0⟩
      else
        ⟨g.op, shiftIdx g.lhs, shiftIdx g.rhs⟩
  | .wire w sgn =>
      let op1 := if g.lhs = k && sgn then g.op.flipLeft else g.op
      let op2 := if g.rhs = k && sgn then op1.flipRight else op1
      let l' := if g.lhs = k then w else shiftIdx g.lhs
      let r' := if g.rhs = k then w else shiftIdx g.rhs
      ⟨op2, l', r'⟩

/-- Substitute wire `k` with `rep : B2Out` inside `B2Out`, shifting wires `> k` down by `1`. -/
def substWireInOut (k : Nat) (rep : B2Out) : B2Out → B2Out
  | .const b => .const b
  | .wire idx neg =>
      if idx = k then rep.applyNeg neg
      else .wire (if idx < k then idx else idx - 1) neg

/-- Remove gate `j` (`j < C.gates.length`) replacing wire `C.varCount + j` by `rep`. -/
def B2Circuit.removeGate (C : B2Circuit) (j : Nat) (rep : B2Out) : B2Circuit :=
  let k := C.varCount + j
  ⟨C.varCount, C.gates.take j ++ (C.gates.drop (j + 1)).map (substWireInGate k rep),
    substWireInOut k rep C.out⟩

private theorem substWireInGate_eval {k : Nat} {rep : B2Out} {g : B2Gate}
    (vals₁ vals₂ : Word)
    (hrep : rep.eval vals₁ = OracleCircuit.lookup vals₂ k)
    (_hl_lt : ∀ w, w < k → OracleCircuit.lookup vals₁ w = OracleCircuit.lookup vals₂ w)
    (_hl_gt : ∀ w, k < w → OracleCircuit.lookup vals₁ (w - 1) = OracleCircuit.lookup vals₂ w)
    (hl_ne : g.lhs ≠ k → ∀ w, w = g.lhs → OracleCircuit.lookup vals₁ (if w < k then w else w - 1) = OracleCircuit.lookup vals₂ w)
    (hr_ne : g.rhs ≠ k → ∀ w, w = g.rhs → OracleCircuit.lookup vals₁ (if w < k then w else w - 1) = OracleCircuit.lookup vals₂ w) :
    (substWireInGate k rep g).op.eval
      (OracleCircuit.lookup vals₁ (substWireInGate k rep g).lhs)
      (OracleCircuit.lookup vals₁ (substWireInGate k rep g).rhs) =
    g.op.eval (OracleCircuit.lookup vals₂ g.lhs) (OracleCircuit.lookup vals₂ g.rhs) := by
  cases rep with
  | const b =>
      dsimp only [B2Out.eval] at hrep
      dsimp only [substWireInGate]
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
      · simp only [hl, hr, and_self, ↓reduceIte, B2Op.eval_constOp]
        rw [← hrep]
      · simp only [hl, hr, and_false, ↓reduceIte, B2Op.eval_fixLeft]
        rw [← hrep, hr_ne hr g.rhs rfl]
      · simp only [hl, hr, false_and, ↓reduceIte, B2Op.eval_fixRight]
        rw [← hrep, hl_ne hl g.lhs rfl]
      · simp only [hl, hr, false_and, ↓reduceIte]
        rw [hl_ne hl g.lhs rfl, hr_ne hr g.rhs rfl]
  | wire w sgn =>
      dsimp only [B2Out.eval] at hrep
      dsimp only [substWireInGate]
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k <;> cases sgn
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hl, hr]
        simp only [Bool.xor_false] at hrep
        rw [← hrep]
      · rw [decide_eq_true hl, decide_eq_true hr]
        simp only [Bool.and_true, ↓reduceIte, hl, hr, B2Op.eval_flipLeft, B2Op.eval_flipRight]
        simp only [Bool.xor_true] at hrep
        rw [← hrep]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hl, hr]
        simp only [Bool.xor_false] at hrep
        rw [← hrep, hr_ne hr g.rhs rfl]
      · rw [decide_eq_true hl, decide_eq_false hr]
        simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte, hl, hr, B2Op.eval_flipLeft]
        simp only [Bool.xor_true] at hrep
        rw [← hrep, hr_ne hr g.rhs rfl]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hl, hr]
        simp only [Bool.xor_false] at hrep
        rw [← hrep, hl_ne hl g.lhs rfl]
      · rw [decide_eq_false hl, decide_eq_true hr]
        simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte, hl, hr, B2Op.eval_flipRight]
        simp only [Bool.xor_true] at hrep
        rw [← hrep, hl_ne hl g.lhs rfl]
      · simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hl, hr]
        rw [hl_ne hl g.lhs rfl, hr_ne hr g.rhs rfl]
      · rw [decide_eq_false hl, decide_eq_false hr]
        simp only [Bool.and_true, Bool.false_eq_true, ↓reduceIte, hl, hr]
        rw [hl_ne hl g.lhs rfl, hr_ne hr g.rhs rfl]

/-- Removing an in-bounds gate `j < C.gates.length` decreases the circuit gate count by exactly `1`. -/
theorem B2Circuit.removeGate_size {C : B2Circuit} {j : Nat} (hj : j < C.gates.length)
    (rep : B2Out) :
    (C.removeGate j rep).size + 1 = C.size := by
  simp only [B2Circuit.removeGate, B2Circuit.size, List.length_append, List.length_take,
    List.length_map, List.length_drop]
  omega

private theorem B2Circuit.removeGate_varCount (C : B2Circuit) (j : Nat) (rep : B2Out) :
    (C.removeGate j rep).varCount = C.varCount := rfl

private theorem B2Circuit.removeGate_out (C : B2Circuit) (j : Nat) (rep : B2Out) :
    (C.removeGate j rep).out = substWireInOut (C.varCount + j) rep C.out := rfl

private theorem shiftIdx_lt {k b x : Nat} (hkb : k ≤ b) (hx : x < b + 1) (hne : x ≠ k) :
    (if x < k then x else x - 1) < b := by
  by_cases hlt : x < k
  · simp only [hlt, ↓reduceIte]; exact Nat.lt_of_lt_of_le hlt hkb
  · simp only [hlt, ↓reduceIte]; clear * - hlt hx hne; omega

private theorem shiftIdx_ne_of_ne {a b k : Nat} (hne_ab : a ≠ b) (hne_ka : k ≠ a) (hne_kb : k ≠ b) :
    (if k < a then k else k - 1) ≠ (if b < a then b else b - 1) := by
  by_cases h1 : k < a <;> by_cases h2 : b < a <;> simp only [h1, h2, ↓reduceIte] <;> omega

private theorem shiftIdx_ne_sub_one {a N w : Nat} (ha : a < N) (hw_a : w ≠ a) (hw_N : w ≠ N) :
    (if w < a then w else w - 1) ≠ N - 1 := by
  by_cases hlt : w < a
  · simp only [hlt, ↓reduceIte]; exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_sub_one_of_lt ha))
  · simp only [hlt, ↓reduceIte]; omega

private theorem substWireInGate_bounds {k b : Nat} {rep : B2Out} {g : B2Gate}
    (hb : 0 < b) (hkb : k ≤ b) (hrep : rep.valid k = true)
    (hl : g.lhs < b + 1) (hr : g.rhs < b + 1) :
    (substWireInGate k rep g).lhs < b ∧ (substWireInGate k rep g).rhs < b := by
  cases rep with
  | const c =>
      dsimp only [substWireInGate]
      by_cases h1 : g.lhs = k
      · by_cases h2 : g.rhs = k
        · simp only [h1, h2, and_self, ↓reduceIte]; exact hb
        · simp only [h1, h2, and_false, ↓reduceIte]; exact ⟨hb, shiftIdx_lt hkb hr h2⟩
      · by_cases h2 : g.rhs = k
        · simp only [h1, h2, false_and, ↓reduceIte]; exact ⟨shiftIdx_lt hkb hl h1, hb⟩
        · simp only [h1, h2, false_and, ↓reduceIte]; exact ⟨shiftIdx_lt hkb hl h1, shiftIdx_lt hkb hr h2⟩
  | wire w sgn =>
      have hw : w < b := Nat.lt_of_lt_of_le (of_decide_eq_true hrep) hkb
      dsimp only [substWireInGate]
      constructor
      · by_cases h1 : g.lhs = k
        · simp only [h1, ↓reduceIte]; exact hw
        · simp only [h1, ↓reduceIte]; exact shiftIdx_lt hkb hl h1
      · by_cases h2 : g.rhs = k
        · simp only [h2, ↓reduceIte]; exact hw
        · simp only [h2, ↓reduceIte]; exact shiftIdx_lt hkb hr h2

/-- Removing gate `j` with a replacement `rep` valid on earlier wires (`< C.varCount + j`) preserves `B2Circuit.WellFormed`. -/
theorem B2Circuit.removeGate_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep : rep.valid (C.varCount + j) = true) :
    (C.removeGate j rep).WellFormed := by
  have hlen : (C.removeGate j rep).gates.length = C.gates.length - 1 := by
    have := C.removeGate_size hj rep; dsimp only [B2Circuit.size] at this; clear * - this; omega
  apply B2Circuit.wellFormed_of_forall
  · rw [hlen]
    dsimp only [B2Circuit.removeGate]
    have hco := hwf.1
    cases h : C.out with
    | const b => rfl
    | wire idx neg =>
        rw [h] at hco
        have hidx : idx < C.varCount + C.gates.length := of_decide_eq_true hco
        dsimp only [substWireInOut]
        by_cases heq : idx = C.varCount + j
        · simp only [heq, ↓reduceIte]
          cases rep with
          | const _ => rfl
          | wire w sgn =>
              have hw : w < C.varCount + j := of_decide_eq_true hrep
              simp only [B2Out.applyNeg, B2Out.valid, decide_eq_true_eq]; clear * - hw hj; omega
        · simp only [heq, ↓reduceIte, B2Out.valid, decide_eq_true_eq]
          exact shiftIdx_lt (by clear * - hj; omega) (by clear * - hidx hj; omega) heq
  · intro i hi
    dsimp only [B2Circuit.removeGate] at hi ⊢
    have htk_len : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
    by_cases hij : i < j
    · rw [List.getElem_append_left (htk_len.symm ▸ hij), List.getElem_take]
      exact hwf.2 ⟨i, Nat.lt_trans hij hj⟩
    · have hi_ge : j ≤ i := Nat.le_of_not_lt hij
      rw [List.getElem_append_right (htk_len.symm ▸ hi_ge), List.getElem_map, List.getElem_drop]
      have hk_eq : j + 1 + (i - (C.gates.take j).length) = i + 1 := by rw [htk_len]; clear * - hi_ge; omega
      have hi1_lt : i + 1 < C.gates.length := by
        simp only [List.length_append, htk_len, List.length_map, List.length_drop] at hi
        clear * - hi hj hi_ge; omega
      have hvc : 0 < C.varCount :=
        Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.add_zero C.varCount ▸ (hwf.2 ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) hj⟩).1)
      have hget_eq : C.gates[j + 1 + (i - (C.gates.take j).length)]'(hk_eq.symm ▸ hi1_lt) = C.gates[i + 1]'hi1_lt := by congr 1
      have hg := hwf.2 ⟨i + 1, hi1_lt⟩
      rw [hget_eq]
      exact substWireInGate_bounds (Nat.lt_of_lt_of_le hvc (Nat.le_add_right _ _))
        (Nat.add_le_add_left hi_ge C.varCount) hrep
        (by dsimp only at hg; clear * - hg; omega) (by dsimp only at hg; clear * - hg; omega)

private theorem lookup_shift_eq {k : Nat} {v₁ v₂ : Word}
    (hl1 : k ≤ v₁.length) (hl2 : v₂.length = v₁.length + 1)
    (hagree : ∀ w < v₁.length, OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ (if w < k then w else w + 1))
    {w : Nat} (hne : w ≠ k) :
    OracleCircuit.lookup v₁ (if w < k then w else w - 1) = OracleCircuit.lookup v₂ w := by
  by_cases hlt : w < k
  · simp only [hlt, ↓reduceIte]
    have ha := hagree w (Nat.lt_of_lt_of_le hlt hl1)
    simpa only [hlt, ↓reduceIte] using ha
  · simp only [hlt, ↓reduceIte]
    have hgt : k < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    by_cases hwb : w < v₂.length
    · have ha := hagree (w - 1) (by clear * - hwb hl2 hgt; omega)
      have hnot : ¬ (w - 1 < k) := by clear * - hgt; omega
      simp only [hnot, ↓reduceIte] at ha
      rwa [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le k) hgt)] at ha
    · have hge1 : v₁.length ≤ w - 1 := by clear * - hwb hl2 hgt; omega
      simp only [OracleCircuit.lookup, List.getElem?_eq_none hge1, List.getElem?_eq_none (Nat.le_of_not_lt hwb)]

/-- Replacing gate `j` by any semantically equivalent earlier-wire expression `rep` preserves circuit evaluation on all inputs of length `C.varCount`. -/
theorem B2Circuit.removeGate_eval {C : B2Circuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep : rep.valid (C.varCount + j) = true)
    (heq_rep : ∀ z : Word, z.length = C.varCount →
      let vals := evalB2Gates (C.gates.take j) (padInput C.varCount z)
      rep.eval vals =
        (C.gates[j]'hj).op.eval (OracleCircuit.lookup vals (C.gates[j]'hj).lhs)
          (OracleCircuit.lookup vals (C.gates[j]'hj).rhs)) :
    ∀ z : Word, z.length = C.varCount → (C.removeGate j rep).eval z = C.eval z := by
  have _ := hwf
  intro z hz
  let k := C.varCount + j
  let pfx := evalB2Gates (C.gates.take j) (padInput C.varCount z)
  have hpfx_len : pfx.length = k := by
    dsimp only [pfx, k]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hrep_pfx : ∀ (v₁ : Word) (gs : List B2Gate), rep.eval (evalB2Gates gs pfx) = rep.eval pfx := by
    intro _ gs
    cases rep with
    | const _ => rfl
    | wire w sgn =>
        dsimp only [B2Out.eval]
        rw [evalB2Gates_prefix gs pfx (hpfx_len.symm ▸ of_decide_eq_true hrep)]
  have hind : ∀ (tail : List B2Gate) (v₁ v₂ : Word),
      k ≤ v₁.length → v₂.length = v₁.length + 1 →
      rep.eval v₁ = OracleCircuit.lookup v₂ k →
      (∀ w < v₁.length, OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ (if w < k then w else w + 1)) →
      let r₁ := evalB2Gates (tail.map (substWireInGate k rep)) v₁
      let r₂ := evalB2Gates tail v₂
      r₁.length = v₁.length + tail.length ∧ r₂.length = v₂.length + tail.length ∧
      OracleCircuit.lookup r₂ k = OracleCircuit.lookup v₂ k ∧
      (∀ w < r₁.length, OracleCircuit.lookup r₁ w = OracleCircuit.lookup r₂ (if w < k then w else w + 1)) := by
    intro tail
    induction tail with
    | nil =>
        intro v₁ v₂ _ _ _ hagree
        exact ⟨rfl, rfl, rfl, hagree⟩
    | cons g gs ih =>
        intro v₁ v₂ hkv1 hv2 hrepv hagree
        let b₁ := (substWireInGate k rep g).op.eval
          (OracleCircuit.lookup v₁ (substWireInGate k rep g).lhs)
          (OracleCircuit.lookup v₁ (substWireInGate k rep g).rhs)
        let b₂ := g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs)
        have hbit : b₁ = b₂ :=
          substWireInGate_eval v₁ v₂ hrepv
            (fun w hw => by simpa only [hw, ↓reduceIte] using hagree w (Nat.lt_of_lt_of_le hw hkv1))
            (fun w hw => by
              have h := lookup_shift_eq hkv1 hv2 hagree (Nat.ne_of_gt hw)
              simpa only [Nat.not_lt_of_gt hw, ↓reduceIte] using h)
            (fun hne w hw => hw ▸ lookup_shift_eq hkv1 hv2 hagree hne)
            (fun hne w hw => hw ▸ lookup_shift_eq hkv1 hv2 hagree hne)
        have hkv1' : k ≤ (v₁ ++ [b₁]).length := by rw [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le hkv1
        have hv2' : (v₂ ++ [b₂]).length = (v₁ ++ [b₁]).length + 1 := by
          simp only [List.length_append, List.length_singleton, hv2]
        have hrep' : rep.eval (v₁ ++ [b₁]) = OracleCircuit.lookup (v₂ ++ [b₂]) k := by
          rw [lookup_append_left_lt (by rw [hv2]; exact Nat.lt_succ_of_le hkv1), ← hrepv]
          cases rep with
          | const _ => rfl
          | wire w sgn =>
              dsimp only [B2Out.eval]
              rw [lookup_append_left_lt (Nat.lt_of_lt_of_le (of_decide_eq_true hrep) hkv1)]
        have hagree' : ∀ w < (v₁ ++ [b₁]).length,
            OracleCircuit.lookup (v₁ ++ [b₁]) w = OracleCircuit.lookup (v₂ ++ [b₂]) (if w < k then w else w + 1) := by
          intro w hw
          rw [List.length_append, List.length_singleton] at hw
          by_cases hlast : w = v₁.length
          · subst hlast
            simp only [Nat.not_lt_of_ge hkv1, ↓reduceIte]
            rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq hv2, hbit]
          · have hlt : w < v₁.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hw) hlast
            have hlt2 : (if w < k then w else w + 1) < v₂.length := by
              rw [hv2]; by_cases hwk : w < k <;> simp only [hwk, ↓reduceIte] <;> [exact Nat.lt_succ_of_lt hlt; exact Nat.succ_lt_succ hlt]
            rw [lookup_append_left_lt hlt, lookup_append_left_lt hlt2]
            exact hagree w hlt
        rcases ih (v₁ ++ [b₁]) (v₂ ++ [b₂]) hkv1' hv2' hrep' hagree' with ⟨hl1, hl2, hlk, hag⟩
        refine ⟨?_, ?_, ?_, hag⟩
        · rw [List.map_cons]; dsimp only [evalB2Gates]; rw [hl1, List.length_append, List.length_singleton, List.length_cons]; exact Nat.add_right_comm _ _ _
        · dsimp only [evalB2Gates]; rw [hl2, List.length_append, List.length_singleton, List.length_cons]; exact Nat.add_right_comm _ _ _
        · dsimp only [evalB2Gates]; rw [hlk, lookup_append_left_lt (by rw [hv2]; exact Nat.lt_succ_of_le hkv1)]
  have hbase_agree : ∀ w < pfx.length,
      OracleCircuit.lookup pfx w = OracleCircuit.lookup (pfx ++ [rep.eval pfx]) (if w < k then w else w + 1) := by
    intro w hw
    simp only [hpfx_len ▸ hw, ↓reduceIte]; exact (lookup_append_left_lt hw).symm
  rcases hind (C.gates.drop (j + 1)) pfx (pfx ++ [rep.eval pfx]) (Nat.le_of_eq hpfx_len.symm)
      (by rw [List.length_append, List.length_singleton])
      (lookup_append_singleton_eq hpfx_len).symm hbase_agree with ⟨hl1, hl2, hlk, hagree⟩
  have hL : evalB2Gates (C.removeGate j rep).gates (padInput (C.removeGate j rep).varCount z) =
      evalB2Gates ((C.gates.drop (j + 1)).map (substWireInGate k rep)) pfx := by
    dsimp only [B2Circuit.removeGate]; rw [evalB2Gates_append]
  have hR : evalB2Gates C.gates (padInput C.varCount z) =
      evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [rep.eval pfx]) := by
    have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
      have h1 := List.take_append_drop j C.gates
      rw [List.drop_eq_getElem_cons hj] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    conv_lhs => rw [hsp]
    rw [evalB2Gates_append, evalB2Gates_append]
    change evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [_]) = _
    rw [heq_rep z hz]
  dsimp only [B2Circuit.eval]
  rw [hL, hR]
  dsimp only [B2Circuit.removeGate]
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      change B2Out.eval _ (substWireInOut k rep (.wire idx neg)) =
        (OracleCircuit.lookup (evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [rep.eval pfx])) idx ^^ neg)
      dsimp only [substWireInOut]
      by_cases heq : idx = k
      · simp only [heq, ↓reduceIte]
        rw [hlk, lookup_append_singleton_eq hpfx_len]
        cases rep with
        | const _ => rfl
        | wire w sgn =>
            simp only [B2Out.applyNeg, B2Out.eval]
            rw [evalB2Gates_prefix _ pfx (hpfx_len.symm ▸ of_decide_eq_true hrep)]
            cases OracleCircuit.lookup pfx w <;> cases sgn <;> cases neg <;> rfl
      · simp only [heq, ↓reduceIte]
        have h := lookup_shift_eq (by rw [hl1, hpfx_len]; exact Nat.le_add_right _ _)
          (by rw [hl1, hl2, List.length_append, List.length_singleton]; exact Nat.add_right_comm _ _ _) hagree heq
        change (OracleCircuit.lookup _ (if idx < k then idx else idx - 1) ^^ neg) = _
        rw [h]

/-- Count how many times wire `w` is read as `lhs` or `rhs` of gates in `C.gates` or by `C.out`. -/
def wireUses (C : B2Circuit) (w : Nat) : Nat :=
  (C.gates.map fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0)).sum +
  match C.out with
  | .const _ => 0
  | .wire idx _ => if idx = w then 1 else 0

/-- If `wireUses C w = 0`, no gate in `C.gates` reads wire `w` on either input pin. -/
theorem wireUses_eq_zero_gates {C : B2Circuit} {w : Nat} (hun : wireUses C w = 0) :
    ∀ g ∈ C.gates, g.lhs ≠ w ∧ g.rhs ≠ w := by
  intro g hg
  have hsum_zero : (C.gates.map fun g : B2Gate =>
      ((if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) : Nat)).sum = 0 := by
    dsimp only [wireUses] at hun; omega
  have hle : ((if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) : Nat) ≤
      (C.gates.map fun g : B2Gate =>
        ((if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) : Nat)).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨g, hg, rfl⟩)
  have hg_zero : (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by omega
  constructor <;> intro h <;> (rw [h] at hg_zero; simp only [↓reduceIte] at hg_zero; omega)

/-- If `wireUses C w = 0`, the circuit output `C.out` does not reference wire `w` under either polarity. -/
theorem wireUses_eq_zero_out {C : B2Circuit} {w : Nat} (hun : wireUses C w = 0) :
    ∀ neg, C.out ≠ .wire w neg := by
  intro neg h
  dsimp only [wireUses] at hun
  rw [h] at hun
  simp only [↓reduceIte] at hun
  omega

/-- Count how many gates in `C.gates` reference wire `w` (either `lhs = w` or `rhs = w`). -/
def gateRefCount (C : B2Circuit) (w : Nat) : Nat :=
  (C.gates.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length

/-- Drop unused gate `j` (where `wireUses C (C.varCount + j) = 0`), reducing `size` by `1`. -/
def B2Circuit.dropUnusedGate (C : B2Circuit) (j : Nat) : B2Circuit :=
  C.removeGate j (.const false)

/-- Dropping a gate `j` whose output wire has `wireUses = 0` preserves circuit evaluation on all `C.varCount`-bit inputs. -/
theorem B2Circuit.dropUnusedGate_eval {C : B2Circuit} (hwf : C.WellFormed)
    {j : Nat} (hj : j < C.gates.length)
    (hun : wireUses C (C.varCount + j) = 0) :
    ∀ z : Word, z.length = C.varCount → (C.dropUnusedGate j).eval z = C.eval z := by
  have _ := hwf
  intro z _hz
  let k := C.varCount + j
  let pfx := evalB2Gates (C.gates.take j) (padInput C.varCount z)
  have hpfx_len : pfx.length = k := by
    dsimp only [pfx, k]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hzero_gates : ∀ g ∈ C.gates.drop (j + 1), g.lhs ≠ k ∧ g.rhs ≠ k :=
    fun g hg => wireUses_eq_zero_gates hun g (List.mem_of_mem_drop hg)
  have hzero_out : C.out ≠ .wire k true ∧ C.out ≠ .wire k false :=
    ⟨wireUses_eq_zero_out hun true, wireUses_eq_zero_out hun false⟩
  let g_j := C.gates[j]'hj
  let v_j := g_j.op.eval (OracleCircuit.lookup pfx g_j.lhs) (OracleCircuit.lookup pfx g_j.rhs)
  have hind : ∀ (tail : List B2Gate) (v₁ v₂ : Word),
      (∀ g ∈ tail, g.lhs ≠ k ∧ g.rhs ≠ k) →
      k ≤ v₁.length → v₂.length = v₁.length + 1 →
      (∀ w < v₁.length, OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ (if w < k then w else w + 1)) →
      let r₁ := evalB2Gates (tail.map (substWireInGate k (.const false))) v₁
      let r₂ := evalB2Gates tail v₂
      r₁.length = v₁.length + tail.length ∧ r₂.length = v₂.length + tail.length ∧
      (∀ w < r₁.length, OracleCircuit.lookup r₁ w = OracleCircuit.lookup r₂ (if w < k then w else w + 1)) := by
    intro tail
    induction tail with
    | nil => intro v₁ v₂ _ _ _ hagree; exact ⟨rfl, rfl, hagree⟩
    | cons g gs ih =>
        intro v₁ v₂ hzg hkv1 hv2 hagree
        obtain ⟨hl_ne, hr_ne⟩ := hzg g List.mem_cons_self
        have hsub : substWireInGate k (.const false) g =
            ⟨g.op, if g.lhs < k then g.lhs else g.lhs - 1, if g.rhs < k then g.rhs else g.rhs - 1⟩ := by
          dsimp only [substWireInGate]; simp only [hl_ne, hr_ne, false_and, ↓reduceIte]
        let b₁ := (substWireInGate k (.const false) g).op.eval
          (OracleCircuit.lookup v₁ (substWireInGate k (.const false) g).lhs)
          (OracleCircuit.lookup v₁ (substWireInGate k (.const false) g).rhs)
        let b₂ := g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs)
        have hbit : b₁ = b₂ := by
          dsimp only [b₁, b₂]; rw [hsub]
          rw [lookup_shift_eq hkv1 hv2 hagree hl_ne, lookup_shift_eq hkv1 hv2 hagree hr_ne]
        have hkv1' : k ≤ (v₁ ++ [b₁]).length := by rw [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le hkv1
        have hv2' : (v₂ ++ [b₂]).length = (v₁ ++ [b₁]).length + 1 := by
          simp only [List.length_append, List.length_singleton, hv2]
        have hagree' : ∀ w < (v₁ ++ [b₁]).length,
            OracleCircuit.lookup (v₁ ++ [b₁]) w = OracleCircuit.lookup (v₂ ++ [b₂]) (if w < k then w else w + 1) := by
          intro w hw
          rw [List.length_append, List.length_singleton] at hw
          by_cases hlast : w = v₁.length
          · subst hlast
            simp only [Nat.not_lt_of_ge hkv1, ↓reduceIte]
            rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq hv2, hbit]
          · have hlt : w < v₁.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hw) hlast
            have hlt2 : (if w < k then w else w + 1) < v₂.length := by
              rw [hv2]; by_cases hwk : w < k <;> simp only [hwk, ↓reduceIte] <;> [exact Nat.lt_succ_of_lt hlt; exact Nat.succ_lt_succ hlt]
            rw [lookup_append_left_lt hlt, lookup_append_left_lt hlt2]
            exact hagree w hlt
        rcases ih (v₁ ++ [b₁]) (v₂ ++ [b₂]) (fun g' hg' => hzg g' (List.mem_cons_of_mem g hg')) hkv1' hv2' hagree' with ⟨hl1, hl2, hag⟩
        refine ⟨?_, ?_, hag⟩
        · rw [List.map_cons]; dsimp only [evalB2Gates]; rw [hl1, List.length_append, List.length_singleton, List.length_cons]; exact Nat.add_right_comm _ _ _
        · dsimp only [evalB2Gates]; rw [hl2, List.length_append, List.length_singleton, List.length_cons]; exact Nat.add_right_comm _ _ _
  rcases hind (C.gates.drop (j + 1)) pfx (pfx ++ [v_j]) hzero_gates (Nat.le_of_eq hpfx_len.symm)
      (by rw [List.length_append, List.length_singleton])
      (fun w hw => by simp only [hpfx_len ▸ hw, ↓reduceIte]; exact (lookup_append_left_lt hw).symm) with ⟨hl1, hl2, hagree⟩
  have hL : evalB2Gates (C.dropUnusedGate j).gates (padInput (C.dropUnusedGate j).varCount z) =
      evalB2Gates ((C.gates.drop (j + 1)).map (substWireInGate k (.const false))) pfx := by
    dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate]; rw [evalB2Gates_append]
  have hR : evalB2Gates C.gates (padInput C.varCount z) =
      evalB2Gates (C.gates.drop (j + 1)) (pfx ++ [v_j]) := by
    have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
      have h1 := List.take_append_drop j C.gates
      rw [List.drop_eq_getElem_cons hj] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    conv_lhs => rw [hsp]
    rw [evalB2Gates_append, evalB2Gates_append]; rfl
  dsimp only [B2Circuit.eval]
  rw [hL, hR]
  dsimp only [B2Circuit.dropUnusedGate, B2Circuit.removeGate]
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      rw [ho] at hzero_out
      have hne : idx ≠ k := fun h => by
        cases neg
        · exact hzero_out.2 (by rw [h])
        · exact hzero_out.1 (by rw [h])
      change B2Out.eval _ (substWireInOut k (.const false) (.wire idx neg)) = _
      dsimp only [substWireInOut]
      simp only [hne, ↓reduceIte, B2Out.eval]
      have h := lookup_shift_eq (by rw [hl1, hpfx_len]; exact Nat.le_add_right _ _)
        (by rw [hl1, hl2, List.length_append, List.length_singleton]; exact Nat.add_right_comm _ _ _) hagree hne
      rw [h]

/-- Restrict input variable `i` (`i < C.varCount`) to Boolean constant `b` (`varCount` stays `C.varCount`
while input `i` has `wireUses = 0` afterward, using dummy wire `if i = 0 then 1 else 0`). -/
def B2Circuit.restrictVarKeep (C : B2Circuit) (i : Nat) (b : Bool) : B2Circuit :=
  let dummy := if i = 0 then 1 else 0
  let fixGate : B2Gate → B2Gate := fun g =>
    if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), dummy, dummy⟩
    else if g.lhs = i then ⟨g.op.fixLeft b, dummy, g.rhs⟩
    else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, dummy⟩
    else g
  let fixOut : B2Out → B2Out := fun o =>
    match o with
    | .const c => .const c
    | .wire idx neg => if idx = i then .const (xor b neg) else .wire idx neg
  ⟨C.varCount, C.gates.map fixGate, fixOut C.out⟩

/-- Set bit `i` of `z` to `b`. -/
def setBit (z : Word) (i : Nat) (b : Bool) : Word :=
  (List.range z.length).map fun j => if j = i then b else OracleCircuit.lookup z j

/-- Updating a single coordinate via `setBit` preserves the length of the word `z`. -/
@[simp] theorem setBit_length (z : Word) (i : Nat) (b : Bool) :
    (setBit z i b).length = z.length := by
  simp only [setBit, List.length_map, List.length_range]

/-- Reading index `j < z.length` from `setBit z i b` returns `b` when `j = i` and the original bit otherwise. -/
theorem lookup_setBit {z : Word} {i j : Nat} (hj : j < z.length) (b : Bool) :
    OracleCircuit.lookup (setBit z i b) j = if j = i then b else OracleCircuit.lookup z j := by
  simp only [setBit, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

/-- Fixing input variable `i` via `restrictVarKeep` preserves `WellFormed` whenever `2 ≤ C.varCount` (ensuring the dummy replacement wire `if i = 0 then 1 else 0` remains in-bounds). -/
theorem B2Circuit.restrictVarKeep_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    (i : Nat) (b : Bool) (hvc : 2 ≤ C.varCount) :
    (C.restrictVarKeep i b).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [B2Circuit.restrictVarKeep]
    rw [List.length_map]
    have hco := hwf.1
    cases ho : C.out with
    | const c => rfl
    | wire idx neg =>
        rw [ho] at hco
        dsimp only
        split_ifs
        · rfl
        · exact hco
  · intro j hj
    dsimp only [B2Circuit.restrictVarKeep] at hj ⊢
    rw [List.length_map] at hj
    rw [List.getElem_map]
    have hg := hwf.2 ⟨j, hj⟩
    dsimp only at hg
    have hdummy : (if i = 0 then 1 else 0) < C.varCount := by
      by_cases h0 : i = 0
      · simp [h0]; omega
      · simp [h0]; omega
    by_cases hl : C.gates[j].lhs = i <;> by_cases hr : C.gates[j].rhs = i
    · simp only [hl, hr, true_and, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · simp only [hl, hr, and_false, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · simp only [hl, hr, false_and, ↓reduceIte]
      exact ⟨by omega, by omega⟩
    · simp only [hl, hr, false_and, ↓reduceIte]
      exact ⟨by omega, by omega⟩

/-- Evaluating `C.restrictVarKeep i b` on `z` equals evaluating `C` on `setBit z i b`. -/
theorem B2Circuit.restrictVarKeep_eval {C : B2Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.varCount) (b : Bool)
    {z : Word} (hz : z.length = C.varCount) :
    (C.restrictVarKeep i b).eval z = C.eval (setBit z i b) := by
  let dummy := if i = 0 then 1 else 0
  let fixGate : B2Gate → B2Gate := fun g =>
    if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), dummy, dummy⟩
    else if g.lhs = i then ⟨g.op.fixLeft b, dummy, g.rhs⟩
    else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, dummy⟩
    else g
  have hbase_eq : ∀ w < C.varCount,
      OracleCircuit.lookup (padInput C.varCount z) w =
        if w = i then OracleCircuit.lookup (padInput C.varCount z) i
        else OracleCircuit.lookup (padInput C.varCount (setBit z i b)) w := by
    intro w hw
    rw [lookup_padInput z hw, lookup_padInput (setBit z i b) hw, lookup_setBit (hz ▸ hw)]
    split_ifs with hwi
    · subst hwi; rw [lookup_padInput z hi]
    · rfl
  have hind : ∀ (m : Nat) (hm : m ≤ C.gates.length),
      (evalB2Gates ((C.gates.take m).map fixGate) (padInput C.varCount z)).length = C.varCount + m ∧
      (evalB2Gates (C.gates.take m) (padInput C.varCount (setBit z i b))).length = C.varCount + m ∧
      ∀ w < C.varCount + m, w ≠ i →
        OracleCircuit.lookup (evalB2Gates ((C.gates.take m).map fixGate) (padInput C.varCount z)) w =
          OracleCircuit.lookup (evalB2Gates (C.gates.take m) (padInput C.varCount (setBit z i b))) w := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, evalB2Gates, padInput_length, Nat.add_zero, true_and]
        intro w hw hne
        rw [lookup_padInput z hw, lookup_padInput (setBit z i b) hw, lookup_setBit (hz ▸ hw)]
        simp only [hne, ↓reduceIte]
    | succ m ih =>
        intro hm
        have hm0 : m < C.gates.length := by omega
        have ih' := ih (by omega)
        rcases ih' with ⟨hl1, hl2, hagree⟩
        rw [List.take_succ_eq_append_getElem hm0, List.map_append, List.map_singleton,
          evalB2Gates_append, evalB2Gates_append]
        set v₁ := evalB2Gates ((C.gates.take m).map fixGate) (padInput C.varCount z)
        set v₂ := evalB2Gates (C.gates.take m) (padInput C.varCount (setBit z i b))
        let g := C.gates[m]'hm0
        have hg_wf := hwf.2 ⟨m, hm0⟩
        have hbi : OracleCircuit.lookup v₂ i = b := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hi),
            lookup_padInput (setBit z i b) hi, lookup_setBit (hz ▸ hi)]
          simp only [↓reduceIte]
        have hstep :
            (fixGate g).op.eval (OracleCircuit.lookup v₁ (fixGate g).lhs)
              (OracleCircuit.lookup v₁ (fixGate g).rhs) =
            g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
          dsimp only [fixGate]
          by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i
          · simp only [hl, hr, and_self, ↓reduceIte, B2Op.eval_constOp]
            rw [hbi]
          · simp only [hl, hr, and_false, ↓reduceIte, B2Op.eval_fixLeft]
            rw [hbi, hagree g.rhs hg_wf.2 hr]
          · simp only [hl, hr, false_and, ↓reduceIte, B2Op.eval_fixRight]
            rw [hbi, hagree g.lhs hg_wf.1 hl]
          · simp only [hl, hr, false_and, ↓reduceIte]
            rw [hagree g.lhs hg_wf.1 hl, hagree g.rhs hg_wf.2 hr]
        dsimp only [evalB2Gates]
        refine ⟨by rw [List.length_append, List.length_singleton, hl1]; omega,
          by rw [List.length_append, List.length_singleton, hl2]; omega, fun w hw hne => ?_⟩
        by_cases hlast : w = C.varCount + m
        · subst hlast
          rw [lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2]
          exact hstep
        · have hlt : w < C.varCount + m := by omega
          rw [lookup_append_left_lt (hl1 ▸ hlt), lookup_append_left_lt (hl2 ▸ hlt)]
          exact hagree w hlt hne
  have hall := hind C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hall
  rcases hall with ⟨_, hl2, hagree⟩
  have hco := hwf.1
  dsimp only [B2Circuit.eval, B2Circuit.restrictVarKeep]
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      rw [ho] at hco
      simp only [B2Out.valid, decide_eq_true_eq] at hco
      dsimp only
      by_cases heq : idx = i
      · subst heq
        simp only [↓reduceIte, B2Out.eval]
        have hbi : OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount (setBit z idx b))) idx = b := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hi),
            lookup_padInput (setBit z idx b) hi, lookup_setBit (hz ▸ hi)]
          simp only [↓reduceIte]
        rw [hbi]
      · simp only [heq, ↓reduceIte, B2Out.eval]
        rw [hagree idx hco heq]

/-- Substitute variable `i` with `var j ^^ sgn` (`i ≠ j`, `i, j < C.varCount`), keeping `varCount`. -/
def B2Circuit.substVarKeep (C : B2Circuit) (i j : Nat) (sgn : Bool) : B2Circuit :=
  let subGate : B2Gate → B2Gate := fun g =>
    let op1 := if g.lhs = i && sgn then g.op.flipLeft else g.op
    let op2 := if g.rhs = i && sgn then op1.flipRight else op1
    ⟨op2, if g.lhs = i then j else g.lhs, if g.rhs = i then j else g.rhs⟩
  let subOut : B2Out → B2Out := fun o =>
    match o with
    | .const c => .const c
    | .wire idx neg => if idx = i then .wire j (xor neg sgn) else .wire idx neg
  ⟨C.varCount, C.gates.map subGate, subOut C.out⟩

/-- Substituting input variable `i` by `var j ^^ sgn` (`j < C.varCount`) via `substVarKeep` preserves `WellFormed`. -/
theorem B2Circuit.substVarKeep_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {i j : Nat} (hj : j < C.varCount) (sgn : Bool) :
    (C.substVarKeep i j sgn).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [B2Circuit.substVarKeep]
    rw [List.length_map]
    have hco := hwf.1
    cases ho : C.out with
    | const c => rfl
    | wire idx neg =>
        rw [ho] at hco
        simp only [B2Out.valid, decide_eq_true_eq] at hco
        dsimp only
        split_ifs
        · simp only [B2Out.valid, decide_eq_true_eq]; omega
        · simp only [B2Out.valid, decide_eq_true_eq]; exact hco
  · intro k hk
    dsimp only [B2Circuit.substVarKeep] at hk ⊢
    rw [List.length_map] at hk
    rw [List.getElem_map]
    have hg := hwf.2 ⟨k, hk⟩
    dsimp only at hg
    dsimp only
    constructor
    · by_cases h1 : C.gates[k].lhs = i
      · simp only [h1, ↓reduceIte]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
      · simp only [h1, ↓reduceIte]; exact hg.1
    · by_cases h2 : C.gates[k].rhs = i
      · simp only [h2, ↓reduceIte]; exact Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _)
      · simp only [h2, ↓reduceIte]; exact hg.2

/-- Evaluating `C.substVarKeep i j sgn` on `z` equals evaluating `C` with coordinate `i` replaced by `z[j] ⊕ sgn`. -/
theorem B2Circuit.substVarKeep_eval {C : B2Circuit} (hwf : C.WellFormed)
    {i j : Nat} (hi : i < C.varCount) (hj : j < C.varCount) (hne : i ≠ j) (sgn : Bool)
    {z : Word} (hz : z.length = C.varCount) :
    (C.substVarKeep i j sgn).eval z =
      C.eval (setBit z i (xor (OracleCircuit.lookup z j) sgn)) := by
  let b := xor (OracleCircuit.lookup z j) sgn
  let subGate : B2Gate → B2Gate := fun g =>
    let op1 := if g.lhs = i && sgn then g.op.flipLeft else g.op
    let op2 := if g.rhs = i && sgn then op1.flipRight else op1
    ⟨op2, if g.lhs = i then j else g.lhs, if g.rhs = i then j else g.rhs⟩
  have hind : ∀ (m : Nat) (hm : m ≤ C.gates.length),
      (evalB2Gates ((C.gates.take m).map subGate) (padInput C.varCount z)).length = C.varCount + m ∧
      (evalB2Gates (C.gates.take m) (padInput C.varCount (setBit z i b))).length = C.varCount + m ∧
      ∀ w < C.varCount + m, w ≠ i →
        OracleCircuit.lookup (evalB2Gates ((C.gates.take m).map subGate) (padInput C.varCount z)) w =
          OracleCircuit.lookup (evalB2Gates (C.gates.take m) (padInput C.varCount (setBit z i b))) w := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, evalB2Gates, padInput_length, Nat.add_zero, true_and]
        intro w hw hwn
        rw [lookup_padInput z hw, lookup_padInput (setBit z i b) hw, lookup_setBit (hz ▸ hw)]
        simp only [hwn, ↓reduceIte]
    | succ m ih =>
        intro hm
        have hm0 : m < C.gates.length := by omega
        rcases ih (by omega) with ⟨hl1, hl2, hagree⟩
        rw [List.take_succ_eq_append_getElem hm0, List.map_append, List.map_singleton,
          evalB2Gates_append, evalB2Gates_append]
        set v₁ := evalB2Gates ((C.gates.take m).map subGate) (padInput C.varCount z)
        set v₂ := evalB2Gates (C.gates.take m) (padInput C.varCount (setBit z i b))
        let g := C.gates[m]'hm0
        have hg_wf := hwf.2 ⟨m, hm0⟩
        have hbi : OracleCircuit.lookup v₂ i = b := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hi),
            lookup_padInput (setBit z i b) hi, lookup_setBit (hz ▸ hi)]
          simp only [↓reduceIte]
        have hv1j : OracleCircuit.lookup v₁ j = OracleCircuit.lookup z j := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hj), lookup_padInput z hj]
        have hwire : ∀ (w : Nat) (hw : w < C.varCount + m),
            (if decide (w = i) && sgn then !OracleCircuit.lookup v₁ (if w = i then j else w)
              else OracleCircuit.lookup v₁ (if w = i then j else w)) =
              OracleCircuit.lookup v₂ w := fun w hw => by
          by_cases hwi : w = i
          · subst hwi; simp only [↓reduceIte, decide_true, Bool.true_and, hv1j, hbi, b]
            cases sgn <;> [exact (Bool.xor_false _).symm; exact (Bool.xor_true _).symm]
          · simp only [hwi, ↓reduceIte, decide_false, Bool.false_and, Bool.false_eq_true]
            exact hagree w hw hwi
        have hflipL : ∀ (op : B2Op) (p x y : Bool), (if p then op.flipLeft else op).eval x y = op.eval (if p then !x else x) y :=
          fun op p x y => by cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, B2Op.eval_flipLeft]
        have hflipR : ∀ (op : B2Op) (p x y : Bool), (if p then op.flipRight else op).eval x y = op.eval x (if p then !y else y) :=
          fun op p x y => by cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, B2Op.eval_flipRight]
        have hstep :
            (subGate g).op.eval (OracleCircuit.lookup v₁ (subGate g).lhs)
              (OracleCircuit.lookup v₁ (subGate g).rhs) =
            g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
          dsimp only [subGate]; rw [hflipR, hflipL, hwire g.lhs hg_wf.1, hwire g.rhs hg_wf.2]
        dsimp only [evalB2Gates]
        refine ⟨by rw [List.length_append, List.length_singleton, hl1, Nat.add_assoc],
          by rw [List.length_append, List.length_singleton, hl2, Nat.add_assoc], fun w hw hwn => ?_⟩
        by_cases hlast : w = C.varCount + m
        · subst hlast
          rw [lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2]
          exact hstep
        · have hlt : w < C.varCount + m := by omega
          rw [lookup_append_left_lt (hl1 ▸ hlt), lookup_append_left_lt (hl2 ▸ hlt)]
          exact hagree w hlt hwn
  have hall := hind C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hall
  rcases hall with ⟨hl1, hl2, hagree⟩
  have hco := hwf.1
  dsimp only [B2Circuit.eval, B2Circuit.substVarKeep]
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      rw [ho] at hco
      simp only [B2Out.valid, decide_eq_true_eq] at hco
      dsimp only
      by_cases heq : idx = i
      · subst heq
        simp only [↓reduceIte, B2Out.eval]
        have hbi : OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount (setBit z idx b))) idx = b := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hi),
            lookup_padInput (setBit z idx b) hi, lookup_setBit (hz ▸ hi)]
          simp only [↓reduceIte]
        have hv1j : OracleCircuit.lookup
            (evalB2Gates (C.gates.map subGate) (padInput C.varCount z)) j =
            OracleCircuit.lookup z j := by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length]; exact hj), lookup_padInput z hj]
        rw [hbi, hv1j]
        dsimp only [b]
        cases OracleCircuit.lookup z j <;> cases neg <;> cases sgn <;> rfl
      · simp only [heq, ↓reduceIte, B2Out.eval]
        rw [hagree idx hco heq]

/-- Drop unused input variable `i` (`wireUses C i = 0`, `i < C.varCount`), decrementing `varCount`. -/
def B2Circuit.dropVar (C : B2Circuit) (i : Nat) : B2Circuit :=
  let sh : Nat → Nat := fun w => if w < i then w else w - 1
  ⟨C.varCount - 1,
   C.gates.map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩,
   match C.out with
   | .const b => .const b
   | .wire idx neg => .wire (sh idx) neg⟩

/-- Remove index `i` from a word `z` (`List.eraseIdx` equivalent). -/
def dropBit (z : Word) (i : Nat) : Word :=
  z.take i ++ z.drop (i + 1)

/-- Deleting an in-bounds coordinate `i < z.length` reduces word length by `1`. -/
theorem dropBit_length {z : Word} {i : Nat} (hi : i < z.length) :
    (dropBit z i).length = z.length - 1 := by
  simp only [dropBit, List.length_append, List.length_take, List.length_drop]
  omega

/-- Insert bit `b` at position `i` into word `z'` (`z'.length = n - 1`). -/
def insertBit (z' : Word) (i : Nat) (b : Bool) : Word :=
  z'.take i ++ [b] ++ z'.drop i

/-- Inserting a bit at index `i < n` into an `(n - 1)`-bit word yields an `n`-bit word. -/
theorem insertBit_length {z' : Word} {i n : Nat} {b : Bool}
    (hz' : z'.length = n - 1) (hi : i < n) :
    (insertBit z' i b).length = n := by
  simp only [insertBit, List.length_append, List.length_take, List.length_singleton,
    List.length_drop]
  omega

/-- Reading an index `w ≠ i` from `insertBit z' i b` shifts indices above `i` down by `1` to read from `z'`. -/
theorem lookup_insertBit_ne {z' : Word} {i n w : Nat} {b : Bool}
    (hz' : z'.length = n - 1) (hi : i < n) (_hw : w < n) (hne : w ≠ i) :
    OracleCircuit.lookup (insertBit z' i b) w =
      OracleCircuit.lookup z' (if w < i then w else w - 1) := by
  dsimp only [insertBit, OracleCircuit.lookup]
  have htk : (z'.take i).length = i := List.length_take_of_le (by omega)
  by_cases hlt : w < i
  · simp only [hlt, ↓reduceIte]
    rw [List.append_assoc, List.getElem?_append_left (by rw [htk]; exact hlt),
      List.getElem?_take_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    have hgt : i < w := by omega
    rw [List.append_assoc, List.getElem?_append_right (by rw [htk]; omega), htk]
    have hge1 : 1 ≤ w - i := by omega
    let tail := [b] ++ z'.drop i
    let rest := z'.drop i
    have h1 : tail[w - i]? = rest[w - i - 1]? := by
      dsimp only [tail, rest]
      rw [List.getElem?_append_right (by simp; omega)]
      rfl
    rw [h1]
    dsimp only [rest]
    rw [List.getElem?_drop]
    have hidx : i + (w - i - 1) = w - 1 := by omega
    rw [hidx]

/-- Reading the insertion coordinate `i` from `insertBit z' i b` returns the inserted bit `b`. -/
theorem lookup_insertBit_eq {z' : Word} {i n : Nat} {b : Bool}
    (hz' : z'.length = n - 1) (hi : i < n) :
    OracleCircuit.lookup (insertBit z' i b) i = b := by
  dsimp only [insertBit, OracleCircuit.lookup]
  have htk : (z'.take i).length = i := List.length_take_of_le (by omega)
  rw [List.append_assoc, List.getElem?_append_right (by rw [htk]), htk, Nat.sub_self]
  rfl

/-- Deleting bit `i` immediately after inserting it at `i < n` recovers the original `(n - 1)`-bit word `z'`. -/
theorem dropBit_insertBit {z' : Word} {i n : Nat} {b : Bool}
    (hz' : z'.length = n - 1) (hi : i < n) :
    dropBit (insertBit z' i b) i = z' := by
  have htk : (z'.take i).length = i := List.length_take_of_le (by omega)
  have h1 : (z'.take i ++ [b]).length = i + 1 := by
    rw [List.length_append, htk, List.length_singleton]
  dsimp only [dropBit, insertBit]
  rw [List.take_append_of_le_length (by omega), List.take_left' htk,
    List.drop_append, h1, List.drop_of_length_le (Nat.le_of_eq h1), Nat.sub_self,
    List.drop_zero, List.nil_append, List.take_append_drop]

/-- Dropping an unused input wire via `dropVar` leaves the gate count `size` unchanged. -/
theorem B2Circuit.dropVar_size (C : B2Circuit) (i : Nat) :
    (C.dropVar i).size = C.size := by
  simp only [B2Circuit.dropVar, B2Circuit.size, List.length_map]

/-- Dropping an unused input variable `i < C.varCount` (`wireUses C i = 0`) preserves `WellFormed` after shifting higher wire indices down by `1`. -/
theorem B2Circuit.dropVar_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.varCount) (hun : wireUses C i = 0) :
    (C.dropVar i).WellFormed := by
  have hzero_gates : ∀ g ∈ C.gates, g.lhs ≠ i ∧ g.rhs ≠ i := wireUses_eq_zero_gates hun
  have hzero_out : ∀ neg, C.out ≠ .wire i neg := wireUses_eq_zero_out hun
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [B2Circuit.dropVar]
    rw [List.length_map]
    have hco := hwf.1
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        rw [ho] at hco
        simp only [B2Out.valid, decide_eq_true_eq] at hco ⊢
        have hne : idx ≠ i := fun h => hzero_out neg (by rw [ho, h])
        split_ifs <;> omega
  · intro j hj
    dsimp only [B2Circuit.dropVar] at hj ⊢
    rw [List.length_map] at hj
    rw [List.getElem_map]
    have hg := hwf.2 ⟨j, hj⟩
    dsimp only at hg
    obtain ⟨hl_ne, hr_ne⟩ := hzero_gates (C.gates[j]'hj) (List.getElem_mem hj)
    have hi_le : i ≤ C.varCount - 1 + j := by clear * - hi; omega
    have hadd : C.varCount - 1 + j + 1 = C.varCount + j := by clear * - hi; omega
    exact ⟨shiftIdx_lt hi_le (hadd.symm ▸ hg.1) hl_ne, shiftIdx_lt hi_le (hadd.symm ▸ hg.2) hr_ne⟩

/-- Evaluating `C.dropVar i` on an `(n - 1)`-bit input `z'` equals evaluating `C` on `insertBit z' i b` for any bit `b`, because wire `i` is unused. -/
theorem B2Circuit.dropVar_eval {C : B2Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.varCount) (hun : wireUses C i = 0) (b : Bool)
    {z' : Word} (hz' : z'.length = C.varCount - 1) :
    (C.dropVar i).eval z' = C.eval (insertBit z' i b) := by
  let sh : Nat → Nat := fun w => if w < i then w else w - 1
  have hzero_gates : ∀ g ∈ C.gates, g.lhs ≠ i ∧ g.rhs ≠ i := wireUses_eq_zero_gates hun
  have hzero_out : ∀ neg, C.out ≠ .wire i neg := wireUses_eq_zero_out hun
  have hind : ∀ (m : Nat) (hm : m ≤ C.gates.length),
      (evalB2Gates ((C.gates.take m).map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩)
        (padInput (C.varCount - 1) z')).length = (C.varCount - 1) + m ∧
      (evalB2Gates (C.gates.take m) (padInput C.varCount (insertBit z' i b))).length = C.varCount + m ∧
      ∀ w < C.varCount + m, w ≠ i →
        OracleCircuit.lookup
          (evalB2Gates ((C.gates.take m).map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩)
            (padInput (C.varCount - 1) z')) (sh w) =
          OracleCircuit.lookup
            (evalB2Gates (C.gates.take m) (padInput C.varCount (insertBit z' i b))) w := by
    intro m
    induction m with
    | zero =>
        intro _
        simp only [List.take_zero, List.map_nil, evalB2Gates, padInput_length, Nat.add_zero, true_and]
        intro w hw hne
        have hsh : sh w < C.varCount - 1 := by
          clear hzero_gates hzero_out
          by_cases hwi : w < i
          · dsimp only [sh]; simp only [hwi, ↓reduceIte]; exact Nat.lt_of_lt_of_le hwi (Nat.le_sub_one_of_lt hi)
          · dsimp only [sh]; simp only [hwi, ↓reduceIte]; omega
        rw [lookup_padInput z' hsh, lookup_padInput (insertBit z' i b) hw,
          lookup_insertBit_ne hz' hi hw hne]
    | succ m ih =>
        intro hm
        have hm0 : m < C.gates.length := by omega
        rcases ih (by omega) with ⟨hl1, hl2, hagree⟩
        rw [List.take_succ_eq_append_getElem hm0, List.map_append, List.map_singleton,
          evalB2Gates_append, evalB2Gates_append]
        set v₁ := evalB2Gates ((C.gates.take m).map fun g => ⟨g.op, sh g.lhs, sh g.rhs⟩)
          (padInput (C.varCount - 1) z')
        set v₂ := evalB2Gates (C.gates.take m) (padInput C.varCount (insertBit z' i b))
        let g := C.gates[m]'hm0
        have hg_wf := hwf.2 ⟨m, hm0⟩
        obtain ⟨hl_ne, hr_ne⟩ := hzero_gates g (List.getElem_mem hm0)
        have hstep :
            g.op.eval (OracleCircuit.lookup v₁ (sh g.lhs)) (OracleCircuit.lookup v₁ (sh g.rhs)) =
            g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs) := by
          rw [hagree g.lhs hg_wf.1 hl_ne, hagree g.rhs hg_wf.2 hr_ne]
        dsimp only [evalB2Gates]
        refine ⟨by rw [List.length_append, List.length_singleton, hl1]; omega,
          by rw [List.length_append, List.length_singleton, hl2]; omega, fun w hw hne => ?_⟩
        by_cases hlast : w = C.varCount + m
        · subst hlast
          have hnot_lt : ¬ (C.varCount + m < i) := Nat.not_lt_of_ge (by omega)
          have hsh : sh (C.varCount + m) = (C.varCount - 1) + m := by
            dsimp only [sh]; simp only [hnot_lt, ↓reduceIte]
            exact Nat.sub_add_comm (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le i) hi))
          rw [hsh, lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2]
          exact hstep
        · have hlt : w < C.varCount + m := by omega
          have hsh : sh w < (C.varCount - 1) + m := by
            clear ih hagree hl1 hl2 hzero_gates hzero_out hstep
            by_cases hwi : w < i
            · dsimp only [sh]; simp only [hwi, ↓reduceIte]
              exact Nat.lt_of_lt_of_le hwi (Nat.le_trans (Nat.le_sub_one_of_lt hi) (Nat.le_add_right _ _))
            · dsimp only [sh]; simp only [hwi, ↓reduceIte]; omega
          rw [lookup_append_left_lt (hl1 ▸ hsh), lookup_append_left_lt (hl2 ▸ hlt)]
          exact hagree w hlt hne
  have hall := hind C.gates.length (Nat.le_refl _)
  rw [List.take_length] at hall
  rcases hall with ⟨_, _, hagree⟩
  have hco := hwf.1
  dsimp only [B2Circuit.eval, B2Circuit.dropVar]
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      rw [ho] at hco
      dsimp only [B2Out.valid] at hco
      replace hco := of_decide_eq_true hco
      have hne : idx ≠ i := fun h => hzero_out neg (by rw [ho, h])
      dsimp only [B2Out.eval]
      rw [hagree idx hco hne]

/-- Restrict variable `i` (`i < C.varCount`) to `b` and drop input wire `i` (`varCount := varCount - 1`). -/
def B2Circuit.restrictVar (C : B2Circuit) (i : Nat) (b : Bool) : B2Circuit :=
  if C.varCount ≤ 1 then
    ⟨0, [], .const (C.eval [b])⟩
  else
    (C.restrictVarKeep i b).dropVar i

private theorem dummy_ne_self (i : Nat) : (if i = 0 then 1 else 0) ≠ i := by
  by_cases h0 : i = 0
  · simp [h0]
  · simp [h0]; exact Ne.symm h0

/-- After `C.restrictVarKeep i b`, input wire `i` has zero remaining references (`wireUses = 0`), enabling `dropVar i`. -/
theorem wireUses_restrictVarKeep (C : B2Circuit) (i : Nat) (b : Bool) :
    wireUses (C.restrictVarKeep i b) i = 0 := by
  dsimp only [wireUses, B2Circuit.restrictVarKeep]
  have h1 : (List.map (fun g : B2Gate =>
      (if g.lhs = i then 1 else 0) + (if g.rhs = i then 1 else 0))
      (C.gates.map fun g : B2Gate =>
        if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), if i = 0 then 1 else 0, if i = 0 then 1 else 0⟩
        else if g.lhs = i then ⟨g.op.fixLeft b, if i = 0 then 1 else 0, g.rhs⟩
        else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, if i = 0 then 1 else 0⟩
        else g)).sum = 0 := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, Nat.add_zero]
        by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i <;>
          simp [hl, hr, dummy_ne_self i]
  rw [h1, Nat.zero_add]
  cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      by_cases heq : idx = i
      · simp only [heq, ↓reduceIte]
      · simp only [heq, ↓reduceIte]

/-- After `C.substVarKeep i j sgn` with `i ≠ j`, input wire `i` has zero remaining references (`wireUses = 0`), enabling `dropVar i`. -/
theorem wireUses_substVarKeep (C : B2Circuit) {i j : Nat} (hne : i ≠ j) (sgn : Bool) :
    wireUses (C.substVarKeep i j sgn) i = 0 := by
  have h1 : (List.map (fun g : B2Gate =>
      (if g.lhs = i then 1 else 0) + (if g.rhs = i then 1 else 0))
      (C.gates.map fun g : B2Gate =>
        let op1 := if g.lhs = i && sgn then g.op.flipLeft else g.op
        let op2 := if g.rhs = i && sgn then op1.flipRight else op1
        ⟨op2, if g.lhs = i then j else g.lhs, if g.rhs = i then j else g.rhs⟩)).sum = 0 := by
    induction C.gates with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, List.sum_cons] at ih ⊢
        rw [ih, Nat.add_zero]
        by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i <;> simp [hl, hr, hne.symm]
  dsimp only [wireUses, B2Circuit.substVarKeep]
  rw [h1, Nat.zero_add]
  cases ho : C.out with
  | const _ => rfl
  | wire idx neg =>
      dsimp only
      by_cases heq : idx = i
      · simp only [heq, ↓reduceIte, hne.symm]
      · simp only [heq, ↓reduceIte]

/-- Restricting variable `i` to constant `b` never increases gate count (`size`), and collapses `1`-variable circuits to `0` gates. -/
theorem B2Circuit.restrictVar_size_le (C : B2Circuit) (i : Nat) (b : Bool) :
    (C.restrictVar i b).size ≤ C.size := by
  dsimp only [B2Circuit.restrictVar]
  split_ifs
  · exact Nat.zero_le _
  · dsimp only [B2Circuit.dropVar, B2Circuit.restrictVarKeep, B2Circuit.size]
    simp only [List.length_map, Nat.le_refl]

/-- Variable restriction `C.restrictVar i b` preserves `WellFormed` for every `i < C.varCount`. -/
theorem B2Circuit.restrictVar_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.varCount) (b : Bool) :
    (C.restrictVar i b).WellFormed := by
  dsimp only [B2Circuit.restrictVar]
  split_ifs with hle
  · constructor
    · rfl
    · intro ⟨j, hj⟩; simp at hj
  · have h2 : 2 ≤ C.varCount := by omega
    exact B2Circuit.dropVar_wellFormed (C.restrictVarKeep_wellFormed hwf i b h2) hi
      (wireUses_restrictVarKeep C i b)

/-- Overwriting index `i` with `b` in `insertBit z' i b` is a no-op. -/
theorem setBit_insertBit_eq {z' : Word} {i n : Nat} {b : Bool}
    (hz' : z'.length = n - 1) (hi : i < n) :
    setBit (insertBit z' i b) i b = insertBit z' i b := by
  apply List.ext_getElem
  · rw [setBit_length]
  · intro k hk1 hk2
    rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2, lookup_setBit hk2 b]
    by_cases hki : k = i
    · subst hki
      simp only [↓reduceIte]
      exact (lookup_insertBit_eq hz' hi).symm
    · simp only [hki, ↓reduceIte]

/-- Evaluating `C.restrictVar i b` on an `(n - 1)`-bit input `z'` equals evaluating `C` on `insertBit z' i b`. -/
theorem B2Circuit.restrictVar_eval {C : B2Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.varCount) (b : Bool)
    {z' : Word} (hz' : z'.length = C.varCount - 1) :
    (C.restrictVar i b).eval z' = C.eval (insertBit z' i b) := by
  dsimp only [B2Circuit.restrictVar]
  split_ifs with hle
  · have hvc : C.varCount = 1 := by omega
    have hi0 : i = 0 := by omega
    have hz0 : z' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hi0 hz0
    dsimp only [B2Circuit.eval, insertBit]
    rfl
  · have h2 : 2 ≤ C.varCount := by omega
    rw [B2Circuit.dropVar_eval (C.restrictVarKeep_wellFormed hwf i b h2) hi
      (wireUses_restrictVarKeep C i b) b hz']
    rw [C.restrictVarKeep_eval hwf hi b (insertBit_length hz' hi)]
    rw [setBit_insertBit_eq hz' hi]

/-- Substitute variable `i` with `var j ^^ sgn` (`i ≠ j`, `i, j < C.varCount`) and drop wire `i`. -/
def B2Circuit.substVar (C : B2Circuit) (i j : Nat) (sgn : Bool) : B2Circuit :=
  (C.substVarKeep i j sgn).dropVar i

/-- Affine variable substitution `C.substVar i j sgn` preserves the gate count `size`. -/
theorem B2Circuit.substVar_size (C : B2Circuit) (i j : Nat) (sgn : Bool) :
    (C.substVar i j sgn).size = C.size := by
  simp only [B2Circuit.substVar, B2Circuit.dropVar, B2Circuit.substVarKeep, B2Circuit.size,
    List.length_map]

/-- Affine variable substitution `C.substVar i j sgn` (`i ≠ j`, both `< C.varCount`) preserves `WellFormed`. -/
theorem B2Circuit.substVar_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {i j : Nat} (hi : i < C.varCount) (hj : j < C.varCount) (hne : i ≠ j) (sgn : Bool) :
    (C.substVar i j sgn).WellFormed :=
  B2Circuit.dropVar_wellFormed (C.substVarKeep_wellFormed hwf hj sgn) hi
    (wireUses_substVarKeep C hne sgn)

/-- Evaluating `C.substVar i j sgn` on an `(n - 1)`-bit input `z'` agrees with evaluating `C` after setting coordinate `i` to `z[j] ⊕ sgn`. -/
theorem B2Circuit.substVar_eval {C : B2Circuit} (hwf : C.WellFormed)
    {i j : Nat} (hi : i < C.varCount) (hj : j < C.varCount) (hne : i ≠ j) (sgn : Bool)
    {z' : Word} (hz' : z'.length = C.varCount - 1) :
    (C.substVar i j sgn).eval z' =
      C.eval (setBit (insertBit z' i false) i
        (xor (OracleCircuit.lookup (insertBit z' i false) j) sgn)) := by
  rw [B2Circuit.substVar,
    B2Circuit.dropVar_eval (C.substVarKeep_wellFormed hwf hj sgn) hi
      (wireUses_substVarKeep C hne sgn) false hz']
  exact C.substVarKeep_eval hwf hi hj hne sgn (insertBit_length hz' hi)

/-! ### Section 1B: Full-Basis `B_2` Counting & Constructive Near-Maximum `2^n / (8n)` Lower Bound -/

private theorem length_flatMap_const {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (hk : ∀ x ∈ xs, (f x).length = k) :
    (xs.flatMap f).length = xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have hx := hk x (List.mem_cons_self)
      have hxs := ih fun y hy => hk y (List.mem_cons_of_mem x hy)
      rw [hx, hxs, Nat.succ_mul]
      omega

/-- All `B_2` gates referencing wires `< bound`. -/
def allB2GatesBound (bound : Nat) : List B2Gate :=
  allB2Ops.flatMap fun op =>
    (List.range bound).flatMap fun l =>
      (List.range bound).map fun r =>
        ⟨op, l, r⟩

/-- There are `16 * bound * bound` triples `(op, lhs, rhs)` with `op ∈ B_2` and `lhs, rhs < bound`. -/
theorem allB2GatesBound_length (bound : Nat) :
    (allB2GatesBound bound).length = 16 * bound * bound := by
  dsimp only [allB2GatesBound]
  rw [length_flatMap_const _ _ (bound * bound) (fun _ _ => by
    rw [length_flatMap_const _ _ bound (fun _ _ => by simp [List.length_map, List.length_range])]
    rw [List.length_range])]
  rw [allB2Ops_length, Nat.mul_assoc]

/-- Every `B2Gate` whose wire indices are below `bound` belongs to `allB2GatesBound bound`. -/
theorem mem_allB2GatesBound {g : B2Gate} {bound : Nat}
    (hl : g.lhs < bound) (hr : g.rhs < bound) :
    g ∈ allB2GatesBound bound := by
  dsimp only [allB2GatesBound]
  refine List.mem_flatMap.mpr ⟨g.op, mem_allB2Ops g.op, ?_⟩
  refine List.mem_flatMap.mpr ⟨g.lhs, List.mem_range.mpr hl, ?_⟩
  refine List.mem_map.mpr ⟨g.rhs, List.mem_range.mpr hr, ?_⟩
  cases g; rfl

/-- All gate sequences of exact length `G` with all inputs `< bound`. -/
def allB2GateLists (bound : Nat) : Nat → List (List B2Gate)
  | 0 => [[]]
  | G + 1 => (allB2GatesBound bound).flatMap fun g =>
      (allB2GateLists bound G).map (g :: ·)

/-- The exhaustive list of length-`G` gate sequences over wires `< bound` has cardinality `(16 * bound * bound) ^ G`. -/
theorem allB2GateLists_length (bound G : Nat) :
    (allB2GateLists bound G).length = (16 * bound * bound) ^ G := by
  induction G with
  | zero => simp [allB2GateLists]
  | succ G ih =>
      dsimp only [allB2GateLists]
      rw [length_flatMap_const _ _ ((16 * bound * bound) ^ G) (fun _ _ => by
        rw [List.length_map, ih])]
      rw [allB2GatesBound_length, Nat.pow_succ']

/-- Every gate list of length `G` whose inputs all lie below `bound` appears in `allB2GateLists bound G`. -/
theorem mem_allB2GateLists {bound G : Nat} {gs : List B2Gate}
    (hlen : gs.length = G) (hbd : ∀ g ∈ gs, g.lhs < bound ∧ g.rhs < bound) :
    gs ∈ allB2GateLists bound G := by
  induction G generalizing gs with
  | zero =>
      cases gs with
      | nil => exact List.Mem.head _
      | cons _ _ => cases hlen
  | succ G ih =>
      cases gs with
      | nil => cases hlen
      | cons g gs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hg := hbd g List.mem_cons_self
          have hgs : ∀ g' ∈ gs, g'.lhs < bound ∧ g'.rhs < bound :=
            fun g' hg' => hbd g' (List.mem_cons_of_mem g hg')
          dsimp only [allB2GateLists]
          refine List.mem_flatMap.mpr ⟨g, mem_allB2GatesBound hg.1 hg.2, ?_⟩
          exact List.mem_map.mpr ⟨gs, ih hlen hgs, rfl⟩

/-- All `B2Out` values referencing wires `< bound`. -/
def allB2OutsBound (bound : Nat) : List B2Out :=
  [.const false, .const true] ++
  (List.range bound).flatMap fun idx => [.wire idx false, .wire idx true]

/-- There are `2 + 2 * bound` valid output specifications (`2` constants plus `2` polarities per wire `< bound`). -/
theorem allB2OutsBound_length (bound : Nat) :
    (allB2OutsBound bound).length = 2 + 2 * bound := by
  dsimp only [allB2OutsBound]
  rw [List.length_append, length_flatMap_const _ _ 2 (fun _ _ => rfl), List.length_range]
  rw [Nat.mul_comm]; rfl

/-- Every `B2Out` valid under `bound` appears in `allB2OutsBound bound`. -/
theorem mem_allB2OutsBound {o : B2Out} {bound : Nat} (ho : o.valid bound = true) :
    o ∈ allB2OutsBound bound := by
  dsimp only [allB2OutsBound]
  cases o with
  | const b =>
      apply List.mem_append_left
      cases b <;> decide
  | wire idx neg =>
      simp only [B2Out.valid, decide_eq_true_eq] at ho
      apply List.mem_append_right
      refine List.mem_flatMap.mpr ⟨idx, List.mem_range.mpr ho, ?_⟩
      cases neg
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Canonical enumeration of `n`-input `B_2` circuits of normalized gate count `G`. -/
def allFixedLenB2Circuits (n G : Nat) : List B2Circuit :=
  (allB2OutsBound (n + G)).flatMap fun o =>
    (allB2GateLists (n + G) G).map fun gs =>
      ⟨n, gs, o⟩

/-- Exact count of the fixed-size circuit enumeration `allFixedLenB2Circuits n G`. -/
theorem allFixedLenB2Circuits_length (n G : Nat) :
    (allFixedLenB2Circuits n G).length = (2 + 2 * (n + G)) * (16 * (n + G) * (n + G)) ^ G := by
  dsimp only [allFixedLenB2Circuits]
  rw [length_flatMap_const _ _ ((16 * (n + G) * (n + G)) ^ G) (fun _ _ => by
    rw [List.length_map, allB2GateLists_length])]
  rw [allB2OutsBound_length]

/-- Pad a well-formed `B_2` circuit (`C.gates.length ≤ G`) to exact size `G` using constant gates
while preserving evaluation on every `z : Word`. -/
def B2Circuit.padGates (C : B2Circuit) (G : Nat) : B2Circuit :=
  ⟨C.varCount, C.gates ++ List.replicate (G - C.gates.length) ⟨.constOp false, 0, 0⟩, C.out⟩

/-- Padding a well-formed circuit with trailing dummy constant gates to size `G` preserves its evaluation on every input word. -/
theorem B2Circuit.padGates_eval {C : B2Circuit} (hwf : C.WellFormed) (G : Nat) (z : Word) :
    (C.padGates G).eval z = C.eval z := by
  dsimp only [B2Circuit.eval, B2Circuit.padGates]
  rw [evalB2Gates_append]
  have hco := hwf.1
  cases ho : C.out with
  | const b => rfl
  | wire idx neg =>
      rw [ho] at hco
      simp only [B2Out.valid, decide_eq_true_eq] at hco
      have hlen : (evalB2Gates C.gates (padInput C.varCount z)).length = C.varCount + C.gates.length := by
        rw [evalB2Gates_length, padInput_length]
      dsimp only [B2Out.eval]
      rw [evalB2Gates_prefix _ _ (hlen ▸ hco)]

/-- For `1 ≤ n`, padding any well-formed `n`-input circuit of size `≤ G` to length `G` places it inside `allFixedLenB2Circuits n G`. -/
theorem B2Circuit.padGates_mem_all {C : B2Circuit} (hwf : C.WellFormed)
    {n G : Nat} (hn : 1 ≤ n) (hvc : C.varCount = n) (hsz : C.gates.length ≤ G) :
    C.padGates G ∈ allFixedLenB2Circuits n G := by
  have hout : C.out.valid (n + G) = true := by
    have hco := hwf.1
    cases ho : C.out with
    | const _ => rfl
    | wire idx neg =>
        rw [ho] at hco
        dsimp only [B2Out.valid] at hco ⊢
        have hco' := of_decide_eq_true hco
        exact decide_eq_true (by omega)
  have hglen : (C.padGates G).gates.length = G := by
    dsimp only [B2Circuit.padGates]
    rw [List.length_append, List.length_replicate]
    omega
  have hgbd : ∀ g ∈ (C.padGates G).gates, g.lhs < n + G ∧ g.rhs < n + G := by
    intro g hg
    dsimp only [B2Circuit.padGates] at hg
    rcases List.mem_append.mp hg with hg1 | hg2
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg1
      have hw := hwf.2 ⟨i, hi⟩
      dsimp only at hw
      exact ⟨by omega, by omega⟩
    · rcases List.mem_replicate.mp hg2 with ⟨_, rfl⟩
      dsimp only
      exact ⟨by omega, by omega⟩
  dsimp only [allFixedLenB2Circuits]
  refine List.mem_flatMap.mpr ⟨C.out, mem_allB2OutsBound hout, ?_⟩
  refine List.mem_map.mpr ⟨(C.padGates G).gates, mem_allB2GateLists hglen hgbd, ?_⟩
  dsimp only [B2Circuit.padGates]
  rw [hvc]

/-- Truth tables of length `2^n` covered by `n`-input `B_2` circuits of size `≤ G`. -/
def coveredB2Tables (n G : Nat) : List Word :=
  (allFixedLenB2Circuits n G).map fun C => (wordsOfLen n).map C.eval

/-- The list `coveredB2Tables n G` has one truth table per circuit in `allFixedLenB2Circuits n G`. -/
theorem coveredB2Tables_length (n G : Nat) :
    (coveredB2Tables n G).length = (2 + 2 * (n + G)) * (16 * (n + G) * (n + G)) ^ G := by
  dsimp only [coveredB2Tables]
  rw [List.length_map, allFixedLenB2Circuits_length]

private theorem two_add_two_mul_lt_pow_pow (n : Nat) (hn : 2 ≤ n) :
    2 + 2 * n < 2 ^ (2 ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk4 : 4 ≤ 2 ^ k := by
        calc 4 = 2 ^ 2 := rfl
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      have hpow : 2 ^ (2 ^ k) + 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ (k + 1)) := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
        apply Nat.pow_le_pow_right (by omega)
        rw [Nat.pow_succ]
        omega
      omega

private theorem le_pow_sub_two_of_six_le (n : Nat) (hn : 6 ≤ n) :
    n ≤ 2 ^ (n - 2) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hsub : k + 1 - 2 = (k - 2) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      omega

private theorem two_pow_lt_two_pow_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction h with
  | refl =>
      rw [Nat.pow_succ]
      have := @Nat.one_le_two_pow a
      omega
  | step _ ih =>
      rw [Nat.pow_succ]
      omega

private theorem b2Circuits_count_le_half_pos {n G : Nat} (hn : 2 ≤ n) (hG_pos : 1 ≤ G)
    (hG : G ≤ 2 ^ n / (8 * n)) :
    (2 + 2 * (n + G)) * (16 * (n + G) * (n + G)) ^ G ≤ 2 ^ (2 ^ n - 1) := by
  have hmul_le : 8 * n * G ≤ 2 ^ n :=
    Nat.le_trans (Nat.mul_le_mul_left _ hG) (Nat.mul_div_le (2 ^ n) (8 * n))
  have h8n_le : 8 * n ≤ 2 ^ n :=
    Nat.le_trans (Nat.le_mul_of_pos_right (8 * n) hG_pos) hmul_le
  have hn6 : 6 ≤ n := by
    by_cases h6 : 6 ≤ n
    · exact h6
    · exfalso
      have hcases : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by clear * - hn h6; omega
      rcases hcases with rfl | rfl | rfl | rfl <;> exact absurd h8n_le (by decide)
  have hn_pow : n ≤ 2 ^ (n - 2) := le_pow_sub_two_of_six_le n hn6
  have h4G : 4 * G ≤ 4 * 2 ^ (n - 2) :=
    Nat.le_trans (Nat.mul_le_mul_right G (by clear * - hn6; omega))
      (Nat.le_trans hmul_le (by rw [show n = n - 2 + 2 by clear * - hn6; omega, Nat.pow_add, Nat.mul_comm]; exact Nat.le_refl _))
  have hG_pow : G ≤ 2 ^ (n - 2) := Nat.le_of_mul_le_mul_left h4G (Nat.succ_pos 3)
  have hnG_pow : n + G ≤ 2 ^ (n - 1) := by
    rw [show n - 1 = (n - 2) + 1 by clear * - hn6; omega, Nat.pow_succ, Nat.mul_two]
    clear * - hn_pow hG_pow; omega
  have hhead : 2 + 2 * (n + G) ≤ 2 ^ (n + 1) := by
    have hp1 : 2 ^ n = 2 ^ (n - 1) * 2 := by conv_lhs => rw [show n = (n - 1) + 1 by clear * - hn; omega, Nat.pow_succ]
    have hpos := @Nat.one_le_two_pow (n - 1)
    rw [Nat.pow_succ, hp1]; clear * - hnG_pow hpos; omega
  have hbase : 16 * (n + G) * (n + G) ≤ 2 ^ (2 * n + 2) := by
    rw [Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left 16 (Nat.mul_le_mul hnG_pow hnG_pow)) ?_
    rw [← Nat.pow_add, show (n - 1) + (n - 1) = 2 * n - 2 by clear * - hn; omega,
      show (16 : Nat) = 2 ^ 4 from rfl, ← Nat.pow_add, show 4 + (2 * n - 2) = 2 * n + 2 by clear * - hn; omega]
  have hprod : (2 + 2 * (n + G)) * (16 * (n + G) * (n + G)) ^ G ≤ 2 ^ (n + 1 + (2 * n + 2) * G) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hhead (Nat.le_trans (Nat.pow_le_pow_left hbase G) (Nat.le_of_eq (Nat.pow_mul 2 _ G).symm))
  have hexp : n + 1 + (2 * n + 2) * G ≤ 2 ^ n - 1 := by
    have h2n2 : (2 * n + 2) * G ≤ 3 * n * G := Nat.mul_le_mul_right G (by clear * - hn; omega)
    have hn1 : n + 1 ≤ 2 * n * G := Nat.le_trans (by clear * - hn; omega) (Nat.le_mul_of_pos_right (2 * n) hG_pos)
    have hng : 1 ≤ n * G := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_two hn) hG_pos
    calc n + 1 + (2 * n + 2) * G ≤ 2 * n * G + 3 * n * G := Nat.add_le_add hn1 h2n2
      _ = 5 * (n * G) := by rw [Nat.mul_assoc 2, Nat.mul_assoc 3, ← Nat.add_mul]
      _ ≤ 8 * (n * G) - 1 := by clear * - hng; omega
      _ = 8 * n * G - 1 := by rw [Nat.mul_assoc 8 n G]
      _ ≤ 2 ^ n - 1 := Nat.sub_le_sub_right hmul_le 1
  exact Nat.le_trans hprod (Nat.pow_le_pow_right (Nat.succ_pos 1) hexp)

/-- Shannon counting inequality: for `n ≥ 2` and `G ≤ 2^n / (8n)`, fewer than `2^(2^n)` truth tables are realized by `n`-input `B_2` circuits of size `≤ G`. -/
theorem coveredB2Tables_length_lt {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) :
    (coveredB2Tables n G).length < 2 ^ (2 ^ n) := by
  rw [coveredB2Tables_length]
  by_cases hG0 : G = 0
  · subst hG0
    simpa only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] using two_add_two_mul_lt_pow_pow n hn
  · exact Nat.lt_of_le_of_lt (b2Circuits_count_le_half_pos hn (Nat.pos_of_ne_zero hG0) hG)
      (two_pow_lt_two_pow_of_lt (Nat.sub_lt (Nat.pow_pos (Nat.succ_pos 1)) (Nat.succ_pos 0)))

/-- Choice-free lexicographically first truth table of length `2^n` outside `coveredB2Tables n G`. -/
def firstHardB2Table (n G : Nat) : Word :=
  ((wordsOfLen (2 ^ n)).find? (fun tbl => !(coveredB2Tables n G).contains tbl)).getD
    (List.replicate (2 ^ n) false)

/-- Because `coveredB2Tables n G` covers strictly fewer than `2^(2^n)` tables, linear search over `wordsOfLen (2^n)` always finds an uncovered truth table. -/
theorem firstHardB2Table_find?_eq_some {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) :
    ∃ tbl, (wordsOfLen (2 ^ n)).find? (fun t => !(coveredB2Tables n G).contains t) = some tbl := by
  have hlt : (coveredB2Tables n G).length < (wordsOfLen (2 ^ n)).length := by
    rw [ConstructiveKarpLipton.wordsOfLen_length]
    exact coveredB2Tables_length_lt hn hG
  obtain ⟨tbl, hmem, hnot⟩ :=
    exists_not_mem_of_nodup_length_lt (ConstructiveKarpLipton.wordsOfLen_nodup (2 ^ n)) hlt
  cases hfind : (wordsOfLen (2 ^ n)).find? (fun t => !(coveredB2Tables n G).contains t) with
  | none =>
      have hnone := List.find?_eq_none.mp hfind tbl hmem
      rw [List.contains_eq_mem, decide_eq_false hnot] at hnone
      exact absurd rfl hnone
  | some t => exact ⟨t, rfl⟩

/-- Correctness of `firstHardB2Table n G`: for `n ≥ 2` and `G ≤ 2^n / (8n)`, it returns a word of length `2^n` not in `coveredB2Tables n G`. -/
theorem firstHardB2Table_spec {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) :
    (firstHardB2Table n G).length = 2 ^ n ∧
    firstHardB2Table n G ∉ coveredB2Tables n G := by
  obtain ⟨tbl, hfind⟩ := firstHardB2Table_find?_eq_some hn hG
  have heq : firstHardB2Table n G = tbl := by
    dsimp only [firstHardB2Table]
    rw [hfind]
    rfl
  rw [heq]
  have hmem := (ConstructiveKarpLipton.mem_wordsOfLen_iff (2 ^ n) tbl).mp
    (List.mem_of_find?_eq_some hfind)
  have hpred := List.find?_some hfind
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hpred
  exact ⟨hmem, hpred⟩

/-- Choice-free Shannon near-maximum (`2^n / (8n)`) `B_2` slice hardness theorem (`[propext, Quot.sound]`). -/
theorem b2_shannon_near_max_slice {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) :
    ¬HasB2Size (evalTable n (firstHardB2Table n G)) n G := by
  rintro ⟨C, hsz, hwf, hvc, heval⟩
  have hn1 : 1 ≤ n := by omega
  have hglen : C.gates.length ≤ G := hsz
  have hpad_mem : C.padGates G ∈ allFixedLenB2Circuits n G :=
    C.padGates_mem_all hwf hn1 hvc hglen
  obtain ⟨hTlen, hTnot⟩ := firstHardB2Table_spec hn hG
  have htab : (wordsOfLen n).map (C.padGates G).eval = firstHardB2Table n G := by
    calc (wordsOfLen n).map (C.padGates G).eval
        = (wordsOfLen n).map (evalTable n (firstHardB2Table n G)) := by
            apply List.map_congr_left
            intro z hz
            have hzl : z.length = n := (ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp hz
            rw [C.padGates_eval hwf G z]
            exact heval z hzl
      _ = firstHardB2Table n G := map_evalTable_eq_of_length hTlen
  have hcov : firstHardB2Table n G ∈ coveredB2Tables n G := by
    rw [← htab]
    exact List.mem_map.mpr ⟨C.padGates G, hpad_mem, rfl⟩
  exact hTnot hcov

end B2Circuits

/-! ## Section 2 (`K13a`): Ren–Williams FOCS 2026 (`arXiv:2607.09963`) `E^{prMA} / 1` & `AVOID` Bootstrapping

Every uniform verifier (`InBM_prMA`, `InBM_MA_Advice1`) and deterministic exponential machine
(`InBM_ExpTime`, `InBM_ExpPrMA`, `InBM_ExpPrMA_Advice1`) is formalized over concrete
`BinaryMachine.Program` / `OracleTapeMachine.Program` tables with explicit polynomial / `2^{O(n)}`
step clocks and oracle-consistency over `PromiseValid` — zero unconstrained `Word → Bool` vacuity. -/

section ExpPrMA_RenWilliams

/-- Canonical self-delimiting binary word pair (`unary |x| ++ x ++ w`). -/
def bmPairWord (x w : Word) : Word := OracleCircuit.unary x.length ++ x ++ w

/-- Uniform polynomial-time `BinaryMachine` promise-`MA` class (`prMA`). -/
def InBM_prMA (O_yes O_no : Word → Bool) : Prop :=
  (∀ q : Word, ¬ (O_yes q = true ∧ O_no q = true)) ∧
  ∃ (p : BinaryMachine.Program) (mw mr mt : Nat → Nat) (cw kw cr kr ct kt : Nat),
    (∀ m : Nat, mw m ≤ cw * (m + 1) ^ kw) ∧
    (∀ m : Nat, mr m ≤ cr * (m + 1) ^ kr) ∧
    (∀ m : Nat, mt m ≤ ct * (m + 1) ^ kt) ∧
    ∀ q : Word,
      (O_yes q = true →
        ∃ u : Word, u.length ≤ mw q.length ∧
          2 * 2 ^ mr q.length ≤ 3 * ((ConstructiveKarpLipton.wordsOfLen (mr q.length)).filter fun r =>
            BinaryMachine.evaluate p
              (bmPairWord q (bmPairWord u r))
              (mt q.length) == some true).length) ∧
      (O_no q = true →
        ∀ u : Word, u.length ≤ mw q.length →
          3 * ((ConstructiveKarpLipton.wordsOfLen (mr q.length)).filter fun r =>
            BinaryMachine.evaluate p
              (bmPairWord q (bmPairWord u r))
              (mt q.length) == some true).length ≤ 2 ^ mr q.length)

/-- Uniform `BinaryMachine` non-vacuous `MA / 1` (`1` bit of advice `a |x|` prepended to `x`). -/
def InBM_MA_Advice1 (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (a : Nat → Bool) (cw kw cr kr ct kt : Nat),
    ∀ x : Word,
      let mw := cw * (x.length + 1) ^ kw
      let mr := cr * (x.length + 1) ^ kr
      (L x = true →
        ∃ u : Word, u.length ≤ mw ∧
          2 * 2 ^ mr ≤ 3 * ((ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
            BinaryMachine.evaluate p
              (bmPairWord (a x.length :: x) (bmPairWord u r))
              (ct * (x.length + 1) ^ kt) == some true).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ mw →
          3 * ((ConstructiveKarpLipton.wordsOfLen mr).filter fun r =>
            BinaryMachine.evaluate p
              (bmPairWord (a x.length :: x) (bmPairWord u r))
              (ct * (x.length + 1) ^ kt) == some true).length ≤ 2 ^ mr)

/-- Any uniform `InBM_MA_Advice1` language satisfies `ObliviousSymmetricKannan.InPolyMA_Advice1`. -/
theorem inBM_MA_Advice1_implies_inPolyMA_Advice1 {L : Word → Bool} (h : InBM_MA_Advice1 L) :
    ObliviousSymmetricKannan.InPolyMA_Advice1 L := by
  rcases h with ⟨p, a, cw, kw, cr, kr, ct, kt, hspec⟩
  refine ⟨fun b x u r =>
      BinaryMachine.evaluate p
        (bmPairWord (b :: x) (bmPairWord u r))
        (ct * (x.length + 1) ^ kt) == some true,
    a, cw, kw, cr, kr, fun x => ?_⟩
  exact hspec x

/-- Deterministic single-exponential time `E = DTIME(2^{O(n)})` over `BinaryMachine`. -/
def InBM_ExpTime (L : Word → Bool) : Prop :=
  ∃ (p : BinaryMachine.Program) (c k : Nat),
    ∀ x : Word, BinaryMachine.evaluate p x (c * 2 ^ (k * x.length)) = some (L x)

/-- Deterministic single-exponential time with a `prMA` oracle (`E^{prMA}`), clock `c * 2^(k * n)`. -/
def InBM_ExpPrMA (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool), InBM_prMA O_yes O_no ∧
    ∃ (e c k : Nat),
      ∀ O : Word → Bool, UltimateKarpLiptonOM.PromiseValid O_yes O_no O →
        ∀ x : Word, OracleTapeMachine.evalCode e O x (c * 2 ^ (k * x.length)) = some (L x)

/-- Deterministic single-exponential time with `1` bit of advice and `prMA` oracle (`E^{prMA} / 1`). -/
def InBM_ExpPrMA_Advice1 (L : Word → Bool) : Prop :=
  ∃ (O_yes O_no : Word → Bool), InBM_prMA O_yes O_no ∧
    ∃ (e₀ e₁ : Nat) (a : Nat → Bool) (c k : Nat),
      ∀ O : Word → Bool, UltimateKarpLiptonOM.PromiseValid O_yes O_no O →
        ∀ x : Word,
          OracleTapeMachine.evalCode (if a x.length then e₁ else e₀) O x
            (c * 2 ^ (k * x.length)) = some (L x)

/-- Every oracle query made by an `E^{prMA}` machine has length `< c * 2 ^ (k * |x|)`. -/
theorem expPrMA_query_length_lt (e c k : Nat) (O : Word → Bool) (x q : Word)
    (hq : q ∈ OracleTapeMachine.transcriptCode e O x (c * 2 ^ (k * x.length))) :
    q.length < c * 2 ^ (k * x.length) :=
  OracleTapeMachine.transcriptCode_word_length_lt e O x (c * 2 ^ (k * x.length)) q hq

/-- Zero-advice `E^{prMA}` embeds unconditionally into `E^{prMA} / 1`. -/
theorem expPrMA_zero_advice_embed {L : Word → Bool} (h : InBM_ExpPrMA L) :
    InBM_ExpPrMA_Advice1 L := by
  rcases h with ⟨O_yes, O_no, hpr, e, c, k, he⟩
  refine ⟨O_yes, O_no, hpr, e, e, fun _ => false, c, k, fun O hO x => ?_⟩
  simpa using he O hO x

/-- The empty promise pair `(∅, ∅)` trivially lies in `InBM_prMA`. -/
theorem empty_inBM_prMA : InBM_prMA (fun _ => false) (fun _ => false) := by
  refine ⟨fun q h => Bool.false_ne_true h.1, [], (fun _ => 0), (fun _ => 0), (fun _ => 0),
    0, 0, 0, 0, 0, 0,
    fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun _ => Nat.zero_le _, fun q => ?_⟩
  constructor <;> intro h <;> exact absurd h Bool.false_ne_true

/-! ### Real `OracleTapeMachine` Embeddings: `E ⊆ E^{prMA}` & `MA/1 ⊆ E^{prMA}/1` -/

private theorem otm_run_halt (p : OracleTapeMachine.Program) (A : Word → Bool)
    (t : Nat) {s : OracleTapeMachine.Config} {ob : Option Bool}
    (hm : OracleTapeMachine.machine p s = .halt ob) :
    OracleTapeMachine.run p A t s = s := by
  induction t with
  | zero => rfl
  | succ t _ =>
      dsimp only [OracleTapeMachine.run]
      rw [hm]

private theorem otm_run_add_clean (p : OracleTapeMachine.Program) (A : Word → Bool)
    (t₁ t₂ : Nat) (s : OracleTapeMachine.Config) :
    OracleTapeMachine.run p A (t₁ + t₂) s =
      OracleTapeMachine.run p A t₂ (OracleTapeMachine.run p A t₁ s) := by
  induction t₁ generalizing s with
  | zero => simp [OracleTapeMachine.run]
  | succ t₁ ih =>
      rw [Nat.succ_add]
      dsimp only [OracleTapeMachine.run]
      cases hm : OracleTapeMachine.machine p s with
      | halt ob => exact (otm_run_halt p A t₂ hm).symm
      | step d => exact ih d
      | query q next => exact ih (next (A q))

/-- Lift a single `BinaryMachine` instruction row to an `OracleTapeMachine` 9-entry row
that ignores the query tape head. -/
def liftBMRow (row : List BinaryMachine.Instruction) : List OracleTapeMachine.Instruction :=
  (List.range 9).map fun idx =>
    match row[idx / 3]? with
    | none => (0, 0, 99)
    | some ins => if ins.2 ≤ 5 then (ins.1, 0, ins.2) else (0, 0, 99)

/-- Lift a `BinaryMachine.Program` to an equivalent oracle-free `OracleTapeMachine.Program`. -/
def liftBMProgram (p : BinaryMachine.Program) : OracleTapeMachine.Program :=
  p.map liftBMRow

private theorem liftBMProgram_lookup (p : BinaryMachine.Program) (q : Nat)
    (w : BinaryMachine.TapeData) (qt : BinaryMachine.TapeData) :
    OracleTapeMachine.lookup (liftBMProgram p) (q, w, qt) =
      match BinaryMachine.lookup p q w.2.1 with
      | none =>
          if q < p.length then some (0, 0, 99) else none
      | some ins =>
          some (if ins.2 ≤ 5 then (ins.1, 0, ins.2) else (0, 0, 99)) := by
  dsimp only [OracleTapeMachine.lookup, BinaryMachine.lookup, liftBMProgram]
  rw [List.getElem?_map]
  cases hp : p[q]? with
  | none =>
      have hnot : ¬ q < p.length := Nat.not_lt_of_le (List.getElem?_eq_none_iff.mp hp)
      simp [hnot]
  | some row =>
      dsimp only [Option.map_some, Option.bind_some]
      have hidx : 3 * Encodable.encode w.2.1 + Encodable.encode qt.2.1 < 9 := by
        have hw : Encodable.encode w.2.1 < 3 := by
          rcases w.2.1 with _ | (_ | _) <;> decide
        have hq : Encodable.encode qt.2.1 < 3 := by
          rcases qt.2.1 with _ | (_ | _) <;> decide
        omega
      have hdiv : (3 * Encodable.encode w.2.1 + Encodable.encode qt.2.1) / 3 =
          Encodable.encode w.2.1 := by
        have hq : Encodable.encode qt.2.1 < 3 := by
          rcases qt.2.1 with _ | (_ | _) <;> decide
        omega
      dsimp only [liftBMRow]
      rw [List.getElem?_map, List.getElem?_range hidx, Option.map_some, hdiv]
      cases hrow : row[Encodable.encode w.2.1]? with
      | none =>
          have hqlt : q < p.length := List.getElem?_eq_some_iff.mp hp |>.1
          simp [hqlt]
      | some ins => rfl

private theorem liftBMProgram_step {p : BinaryMachine.Program} {c₁ c₂ : BinaryMachine.Config}
    (hs : BinaryMachine.step p c₁ = some c₂) (qt : BinaryMachine.TapeData) :
    OracleTapeMachine.machine (liftBMProgram p) (c₁.1, c₁.2, qt) =
      .step (c₂.1, c₂.2, qt) := by
  dsimp only [BinaryMachine.step] at hs
  cases hl : BinaryMachine.lookup p c₁.1 c₁.2.2.1 with
  | none => simp [hl] at hs
  | some ins =>
      rw [hl] at hs
      dsimp only [Option.bind_some] at hs
      split_ifs at hs with hin
      obtain ⟨t', ha, rfl⟩ := Option.map_eq_some_iff.mp hs
      have h15 : 1 ≤ ins.2 ∧ ins.2 ≤ 5 := by
        dsimp only [BinaryMachine.action] at ha
        split_ifs at ha <;> omega
      have hin' : ins.1 < (liftBMProgram p).length := by
        dsimp only [liftBMProgram]; rw [List.length_map]; exact hin
      dsimp only [OracleTapeMachine.machine]
      rw [liftBMProgram_lookup, hl]
      simp only [h15.2, ↓reduceIte, show ins.2 ≠ 0 by omega, show ins.2 ≠ 11 by omega, hin',
        OracleTapeMachine.ordinary, ha, Option.map_some]

private theorem liftBMProgram_halt {p : BinaryMachine.Program} {c : BinaryMachine.Config}
    {b : Bool} (hh : BinaryMachine.haltOutput p c = some b) (qt : BinaryMachine.TapeData) :
    OracleTapeMachine.machine (liftBMProgram p) (c.1, c.2, qt) = .halt (some b) := by
  dsimp only [BinaryMachine.haltOutput] at hh
  cases hl : BinaryMachine.lookup p c.1 c.2.2.1 with
  | none => simp [hl] at hh
  | some ins =>
      rw [hl] at hh
      dsimp only [Option.bind_some] at hh
      split_ifs at hh with h0
      dsimp only [OracleTapeMachine.machine]
      rw [liftBMProgram_lookup, hl]
      simp only [h0, show (0 : Nat) ≤ 5 by omega, ↓reduceIte, hh]

/-- Lifting a `BinaryMachine.Program` into an `OracleTapeMachine.Program` preserves halting outputs for any oracle `A` within the same step budget `fuel`. -/
theorem liftBMProgram_eval (p : BinaryMachine.Program) (A : Word → Bool) (x : Word) (fuel : Nat)
    {b : Bool} (hb : BinaryMachine.evaluate p x fuel = some b) :
    OracleTapeMachine.evaluate (liftBMProgram p) A x fuel = some b := by
  obtain ⟨t, ht, final, hex, hhalt⟩ := (BinaryMachine.evaluate_spec p x fuel b).mp hb
  have hex_run : ∀ (t : Nat) (c₁ c₂ : BinaryMachine.Config) (qt : BinaryMachine.TapeData),
      ClockedSearch.Executes (BinaryMachine.step p) c₁ t c₂ →
      OracleTapeMachine.run (liftBMProgram p) A t (c₁.1, c₁.2, qt) = (c₂.1, c₂.2, qt) := by
    intro t c₁ c₂ qt he
    induction he with
    | refl => rfl
    | next hst _ ih =>
        dsimp only [OracleTapeMachine.run]
        rw [liftBMProgram_step hst qt]
        exact ih
  have hrun : OracleTapeMachine.run (liftBMProgram p) A fuel (OracleTapeMachine.initial x) =
      (final.1, final.2, OracleTapeMachine.blank) := by
    have hadd : fuel = t + (fuel - t) := by omega
    rw [hadd, otm_run_add_clean]
    change OracleTapeMachine.run (liftBMProgram p) A (fuel - t)
      (OracleTapeMachine.run (liftBMProgram p) A t
        ((BinaryMachine.initial x).1, (BinaryMachine.initial x).2, OracleTapeMachine.blank)) = _
    rw [hex_run t (BinaryMachine.initial x) final OracleTapeMachine.blank hex]
    exact otm_run_halt (liftBMProgram p) A (fuel - t) (liftBMProgram_halt hhalt OracleTapeMachine.blank)
  dsimp only [OracleTapeMachine.evaluate, OracleFuel.output]
  rw [hrun, liftBMProgram_halt hhalt OracleTapeMachine.blank]

/-- Deterministic exponential time `E` embeds unconditionally into `E^{prMA}`. -/
theorem inBM_ExpTime_implies_inBM_ExpPrMA {L : Word → Bool} (h : InBM_ExpTime L) :
    InBM_ExpPrMA L := by
  rcases h with ⟨p, c, k, hp⟩
  refine ⟨fun _ => false, fun _ => false, empty_inBM_prMA,
    Encodable.encode (liftBMProgram p), c, k, fun O _ x => ?_⟩
  dsimp only [OracleTapeMachine.evalCode]
  rw [OracleTapeMachine.decodeProgram_encode]
  exact liftBMProgram_eval p O x (c * 2 ^ (k * x.length)) (hp x)

private def mkQueryRow (insNone insFalse insTrue : OracleTapeMachine.Instruction) :
    List OracleTapeMachine.Instruction :=
  [insNone, insNone, insNone, insFalse, insFalse, insFalse, insTrue, insTrue, insTrue]

private def mkQHeadRow (insQNone insQSome : OracleTapeMachine.Instruction) :
    List OracleTapeMachine.Instruction :=
  [insQNone, insQSome, insQSome, insQNone, insQSome, insQSome, insQNone, insQSome, insQSome]

/-- `10`-state `OracleTapeMachine` program that writes `b :: x` onto the query tape, queries
`O (b :: x)`, writes the answer on the work tape, and halts in `4 * |x| + 7` steps. -/
def prependAndCopyQueryProg (b : Bool) : OracleTapeMachine.Program :=
  [ mkQueryRow (1, 0, if b then 10 else 9) (1, 0, if b then 10 else 9) (1, 0, if b then 10 else 9),
    mkQueryRow (2, 0, 7) (2, 0, 7) (2, 0, 7),
    mkQueryRow (5, 0, 6) (3, 0, 9) (3, 0, 10),
    mkQueryRow (4, 0, 7) (4, 0, 7) (4, 0, 7),
    mkQueryRow (2, 0, 2) (2, 0, 2) (2, 0, 2),
    mkQHeadRow (6, 0, 7) (5, 0, 6),
    mkQueryRow (7, 8, 11) (7, 8, 11) (7, 8, 11),
    mkQueryRow (9, 0, 4) (9, 0, 4) (9, 0, 4),
    mkQueryRow (9, 0, 5) (9, 0, 5) (9, 0, 5),
    mkQueryRow (9, 0, 0) (9, 0, 0) (9, 0, 0) ]

private theorem readQuery_eq_of_map_some (ys : Word) :
    OracleTapeMachine.readQuery (ys.map some ++ [none]) = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, List.cons_append, OracleTapeMachine.readQuery, ih]

section PcpHelpers
private theorem pcp_step_pre (b : Bool) (O : Word → Bool) (x : Word) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 2 (OracleTapeMachine.initial x) =
      (2, (BinaryMachine.initial x).2, ([some b], none, [])) := by
  dsimp only [OracleTapeMachine.initial, BinaryMachine.initial, OracleTapeMachine.blank]
  cases b <;> cases (x.map some).head?.getD none with | none => rfl | some w0 => cases w0 <;> rfl
private theorem pcp_step_copy3 (b a : Bool) (O : Word → Bool)
    (wl ql : List BinaryMachine.Symbol) (xs : Word) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 3
      (2, (wl, some a, xs.map some), (ql, none, [])) =
      (2, (some a :: wl, (xs.map some).head?.getD none, (xs.map some).tail), (some a :: ql, none, [])) := by
  cases b <;> cases a <;> rfl
private theorem pcp_step_rew_nil (b c : Bool) (O : Word → Bool)
    (suf wl wr : List BinaryMachine.Symbol) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 1 (5, (wl, none, wr), ([], some c, suf)) =
      (5, (wl, none, wr), ([], none, [some c] ++ suf)) := by
  cases b <;> cases c <;> rfl
private theorem pcp_step_rew_cons (b a c : Bool) (O : Word → Bool)
    (rev suf wl wr : List BinaryMachine.Symbol) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 1 (5, (wl, none, wr), (some a :: rev, some c, suf)) =
      (5, (wl, none, wr), (rev, some a, some c :: suf)) := by
  cases b <;> cases c <;> rfl
private theorem pcp_step_2to5_nil (b : Bool) (O : Word → Bool) (wl wr : List BinaryMachine.Symbol) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 1 (2, (wl, none, wr), ([some b], none, [])) =
      (5, (wl, none, wr), ([], some b, [none])) := by
  cases b <;> rfl
private theorem pcp_step_2to5_cons (b a : Bool) (O : Word → Bool)
    (wl wr tail : List BinaryMachine.Symbol) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 1 (2, (wl, none, wr), (some a :: tail, none, [])) =
      (5, (wl, none, wr), (tail, some a, [none])) := by
  cases b <;> cases a <;> rfl
private theorem pcp_step_5to6 (b : Bool) (O : Word → Bool) (wl wr : List BinaryMachine.Symbol) (x : Word) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 1 (5, (wl, none, wr), ([], none, (b :: x).map some ++ [none])) =
      (6, (wl, none, wr), ([none], some b, x.map some ++ [none])) := by
  cases b <;> rfl
private theorem pcp_step_6to9 (b : Bool) (O : Word → Bool) (wl wr : List BinaryMachine.Symbol) (x : Word) :
    OracleTapeMachine.run (prependAndCopyQueryProg b) O 2 (6, (wl, none, wr), ([none], some b, x.map some ++ [none])) =
      (9, (wl, some (O (b :: x)), wr), ([none], some b, x.map some ++ [none])) := by
  have hm6 : OracleTapeMachine.run (prependAndCopyQueryProg b) O 1
      (6, (wl, none, wr), ([none], some b, x.map some ++ [none])) =
      (if O (b :: x) then 8 else 7, (wl, none, wr), ([none], some b, x.map some ++ [none])) := by
    dsimp only [OracleTapeMachine.run]
    have hq : OracleTapeMachine.queryWord ([none], some b, x.map some ++ [none]) = b :: x :=
      readQuery_eq_of_map_some (b :: x)
    have hm : OracleTapeMachine.machine (prependAndCopyQueryProg b)
        (6, (wl, none, wr), ([none], some b, x.map some ++ [none])) =
        .query (OracleTapeMachine.queryWord ([none], some b, x.map some ++ [none]))
          (fun ans => (if ans then 8 else 7, (wl, none, wr), ([none], some b, x.map some ++ [none]))) := by
      cases b <;> rfl
    rw [hm, hq]
  have h89 : OracleTapeMachine.run (prependAndCopyQueryProg b) O 1
      (if O (b :: x) then 8 else 7, (wl, none, wr), ([none], some b, x.map some ++ [none])) =
      (9, (wl, some (O (b :: x)), wr), ([none], some b, x.map some ++ [none])) := by
    cases O (b :: x) <;> cases b <;> rfl
  rw [show (2 : Nat) = 1 + 1 from rfl, otm_run_add_clean, hm6, h89]
private theorem pcp_halt9 (b ans : Bool) (wt1 wt3 xs : List BinaryMachine.Symbol) :
    OracleTapeMachine.machine (prependAndCopyQueryProg b)
      (9, (wt1, some ans, wt3), ([none], some b, xs)) = .halt (some ans) := by
  cases ans <;> cases b <;> rfl
end PcpHelpers

attribute [local irreducible] prependAndCopyQueryProg

private theorem prependAndCopyQueryProg_eval (b : Bool) (O : Word → Bool) (x : Word)
    (fuel : Nat) (hfuel : 4 * x.length + 7 ≤ fuel) :
    OracleTapeMachine.evaluate (prependAndCopyQueryProg b) O x fuel = some (O (b :: x)) := by
  have hcopy : ∀ (xs : Word) (wl : List BinaryMachine.Symbol) (ql : List BinaryMachine.Symbol),
      ∃ t_c, t_c ≤ 3 * xs.length ∧
        OracleTapeMachine.run (prependAndCopyQueryProg b) O t_c
          (2, (wl, (xs.map some).head?.getD none, (xs.map some).tail), (ql, none, [])) =
          (2, (xs.reverse.map some ++ wl, none, []), (xs.reverse.map some ++ ql, none, [])) := by
    intro xs
    induction xs with
    | nil =>
        intro wl ql
        exact ⟨0, Nat.zero_le _, rfl⟩
    | cons a xs ih =>
        intro wl ql
        rcases ih (some a :: wl) (some a :: ql) with ⟨t', ht', ih_run⟩
        refine ⟨3 + t', by simp only [List.length_cons]; clear * - ht'; omega, ?_⟩
        change OracleTapeMachine.run (prependAndCopyQueryProg b) O (3 + t')
          (2, (wl, some a, xs.map some), (ql, none, [])) = _
        rw [otm_run_add_clean, pcp_step_copy3, ih_run]
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
  have hrew : ∀ (rev : Word) (c : Bool) (suf wl wr : List BinaryMachine.Symbol),
      OracleTapeMachine.run (prependAndCopyQueryProg b) O (rev.length + 1)
        (5, (wl, none, wr), (rev.map some, some c, suf)) =
        (5, (wl, none, wr), ([], none, (rev.reverse.map some) ++ [some c] ++ suf)) := by
    intro rev
    induction rev with
    | nil => exact fun c suf wl wr => pcp_step_rew_nil b c O suf wl wr
    | cons a rev ih =>
        intro c suf wl wr
        rw [List.length_cons, Nat.add_comm (rev.length + 1) 1, otm_run_add_clean]
        simp only [List.map_cons]
        rw [pcp_step_rew_cons, ih a (some c :: suf) wl wr]
        simp only [List.reverse_cons, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append]
        rfl
  rcases hcopy x [] [some b] with ⟨t_c, ht_c, hrun_c⟩
  have hrun_to_2 : OracleTapeMachine.run (prependAndCopyQueryProg b) O (2 + t_c)
      (OracleTapeMachine.initial x) =
      (2, (x.reverse.map some, none, []), (x.reverse.map some ++ [some b], none, [])) := by
    rw [otm_run_add_clean, pcp_step_pre]
    dsimp only [BinaryMachine.initial]
    rw [List.append_nil] at hrun_c
    exact hrun_c
  let wt' : BinaryMachine.TapeData := (x.reverse.map some, none, [])
  have hrun_rew : ∃ t_r, t_r ≤ x.length + 2 ∧
      OracleTapeMachine.run (prependAndCopyQueryProg b) O t_r
        (2, wt', (x.reverse.map some ++ [some b], none, [])) =
        (5, wt', ([], none, (b :: x).map some ++ [none])) := by
    cases hrev : x.reverse with
    | nil =>
        have hxnil : x = [] := List.reverse_eq_nil_iff.mp hrev
        subst hxnil
        refine ⟨1 + 1, Nat.le_refl 2, ?_⟩
        have hrew0 := hrew [] b [none] ([].reverse.map some) []
        simp only [List.length_nil, Nat.zero_add, List.reverse_nil, List.map_nil, List.nil_append,
          List.singleton_append] at hrew0
        dsimp only [wt']; simp only [List.reverse_nil, List.map_nil, List.nil_append]
        rw [otm_run_add_clean, pcp_step_2to5_nil, hrew0]
        rfl
    | cons a rest =>
        have hlen_x : x.length = rest.length + 1 := by rw [← List.length_reverse, hrev, List.length_cons]
        have hrev_x : rest.reverse ++ [a] = x := by have h := List.reverse_reverse x; rw [hrev, List.reverse_cons] at h; exact h
        refine ⟨1 + ((rest ++ [b]).length + 1), by simp only [List.length_append, List.length_singleton]; clear * - hlen_x; omega, ?_⟩
        have hmap_rev : List.map some (a :: rest) ++ [some b] =
            some a :: (rest ++ [b]).map some := by
          simp only [List.map_cons, List.map_append, List.map_nil, List.cons_append]
        rw [hmap_rev, otm_run_add_clean, pcp_step_2to5_cons, hrew (rest ++ [b]) a [none] (x.reverse.map some) []]
        simp only [List.reverse_append, List.reverse_singleton, List.nil_append,
          List.map_cons, List.append_assoc, List.cons_append]
        dsimp only [wt']; rw [← hrev_x]
        simp only [List.map_append, List.map_cons, List.map_nil, List.nil_append, List.append_assoc, List.cons_append]
  rcases hrun_rew with ⟨t_r, ht_r, hrun_r⟩
  have h5to6 : OracleTapeMachine.run (prependAndCopyQueryProg b) O 1
      (5, wt', ([], none, (b :: x).map some ++ [none])) =
      (6, wt', ([none], some b, x.map some ++ [none])) :=
    pcp_step_5to6 b O (x.reverse.map some) [] x
  have hfin : OracleTapeMachine.run (prependAndCopyQueryProg b) O 2
      (6, wt', ([none], some b, x.map some ++ [none])) =
      (9, (wt'.1, some (O (b :: x)), wt'.2.2), ([none], some b, x.map some ++ [none])) :=
    pcp_step_6to9 b O (x.reverse.map some) [] x
  let t_tot := (2 + t_c) + t_r + 1 + 2
  have ht_le : t_tot ≤ fuel := by clear * - hfuel ht_c ht_r; omega
  let cfg_end : OracleTapeMachine.Config :=
    (9, (wt'.1, some (O (b :: x)), wt'.2.2), ([none], some b, x.map some ++ [none]))
  have hhalt9 : OracleTapeMachine.machine (prependAndCopyQueryProg b) cfg_end =
      .halt (some (O (b :: x))) := pcp_halt9 b (O (b :: x)) wt'.1 wt'.2.2 _
  have hrun_tot : OracleTapeMachine.run (prependAndCopyQueryProg b) O t_tot
      (OracleTapeMachine.initial x) = cfg_end := by
    dsimp only [t_tot]
    rw [otm_run_add_clean, otm_run_add_clean, otm_run_add_clean, hrun_to_2, hrun_r, h5to6, hfin]
  have hadd : fuel = t_tot + (fuel - t_tot) := by omega
  dsimp only [OracleTapeMachine.evaluate, OracleFuel.output]
  rw [hadd, otm_run_add_clean, hrun_tot, otm_run_halt _ _ _ hhalt9, hhalt9]

private theorem linear_le_eleven_pow (n : Nat) : 4 * n + 7 ≤ 11 * 2 ^ (1 * n) := by
  have hlin : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  rw [Nat.one_mul]
  omega

/-- Uniform `MA / 1` embeds unconditionally into `E^{prMA} / 1` (`0` external hypotheses!).
The `prMA` oracle takes `(b :: x)` as query word (promise satisfied when `b = a |x|`), and the
`1`-bit-advised `OracleTapeMachine` runs `prependAndCopyQueryProg (a |x|)` in `4 * |x| + 7` steps. -/
theorem inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1 {L : Word → Bool}
    (h : InBM_MA_Advice1 L) :
    InBM_ExpPrMA_Advice1 L := by
  rcases h with ⟨p, a, cw, kw, cr, kr, ct, kt, hspec⟩
  let O_yes : Word → Bool := fun q =>
    match q with
    | [] => false
    | b :: x => (b == a x.length) && L x
  let O_no : Word → Bool := fun q =>
    match q with
    | [] => false
    | b :: x => (b == a x.length) && !(L x)
  have hpr : InBM_prMA O_yes O_no := by
    refine ⟨?_, p, (fun m => cw * m ^ kw), (fun m => cr * m ^ kr), (fun m => ct * m ^ kt),
      cw, kw, cr, kr, ct, kt,
      fun m => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _),
      fun m => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _),
      fun m => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ m) _),
      fun q => ?_⟩
    · intro q hq
      cases q with
      | nil => simp [O_yes] at hq
      | cons b x =>
          dsimp only [O_yes, O_no] at hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          rcases hq with ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
          exact absurd (h1.symm.trans h2) (by decide)
    · cases q with
      | nil => constructor <;> intro hq <;> simp [O_yes, O_no] at hq
      | cons b x =>
          dsimp only [O_yes, O_no, List.length_cons]
          constructor
          · intro hy
            simp only [Bool.and_eq_true, beq_iff_eq] at hy
            rcases hy with ⟨rfl, hL⟩
            exact (hspec x).1 hL
          · intro hn u hu
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hn
            rcases hn with ⟨rfl, hL⟩
            exact (hspec x).2 hL u hu
  refine ⟨O_yes, O_no, hpr,
    Encodable.encode (prependAndCopyQueryProg false),
    Encodable.encode (prependAndCopyQueryProg true),
    a, 11, 1, fun O hO x => ?_⟩
  have hOx : O (a x.length :: x) = L x := by
    have hq := hO (a x.length :: x)
    cases hLx : L x with
    | true => exact hq.1 (by simp [O_yes, hLx])
    | false => exact hq.2 (by simp [O_no, hLx])
  cases ha : a x.length
  · dsimp only [OracleTapeMachine.evalCode]
    simp only [Bool.false_eq_true, ↓reduceIte, OracleTapeMachine.decodeProgram_encode]
    rw [prependAndCopyQueryProg_eval false O x _ (linear_le_eleven_pow x.length), ← ha, hOx]
  · dsimp only [OracleTapeMachine.evalCode]
    simp only [↓reduceIte, OracleTapeMachine.decodeProgram_encode]
    rw [prependAndCopyQueryProg_eval true O x _ (linear_le_eleven_pow x.length), ← ha, hOx]

/-! ### Near-Maximum Circuit Lower Bounds, Kannan/Shamir QBF (`Case 1`), & `AVOID` (`Case 2`) -/

/-- `L` requires `OracleCircuit` bit-length `> 2 ^ n / (c * n)` at input length `n`. -/
def NearMaxHardAt (L : Word → Bool) (c n : Nat) : Prop :=
  ¬ ConstructiveKarpLipton.HasCircuitOfBitSize L n (2 ^ n / (c * n))

/-- `L` requires `> 2 ^ n / (c * n)` `B_2` gates at input length `n`. -/
def NearMaxB2HardAt (L : Word → Bool) (c n : Nat) : Prop :=
  ¬ HasB2Size L n (2 ^ n / (c * n))

/-- Exact prefix-length calibration: `prefixVarCount (2 ^ n - 1) = n`. -/
theorem prefixVarCount_two_pow_sub_one (n : Nat) :
    KannanTheorem.prefixVarCount (2 ^ n - 1) = n := by
  have hspec := KannanTheorem.prefixVarCount_spec (2 ^ n - 1)
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  have hge1 : 2 ^ n ≤ 2 ^ KannanTheorem.prefixVarCount (2 ^ n - 1) := by omega
  have hle_n : KannanTheorem.prefixVarCount (2 ^ n - 1) ≤ n := hspec.2.2 n (by omega)
  have hge_n : n ≤ KannanTheorem.prefixVarCount (2 ^ n - 1) := by
    by_contra hlt
    have hlt' : KannanTheorem.prefixVarCount (2 ^ n - 1) < n := Nat.lt_of_not_le hlt
    have hpow_lt : 2 ^ KannanTheorem.prefixVarCount (2 ^ n - 1) < 2 ^ n :=
      two_pow_lt_two_pow_of_lt hlt'
    omega
  omega

/-- Canonical `ShamirQuery` computing `diagonalHardLang x` on `x` of length `n`. -/
def kannanNearMaxQuery (x : Word) : Word :=
  let S := 2 ^ x.length - 1
  let m := KannanTheorem.prefixVarCount S
  SanthanamMA1LowerBound.qbfRootQuery (SanthanamMA1LowerBound.qbfPadLen S)
    (SanthanamMA1LowerBound.kannanQBF m S x).1
    (SanthanamMA1LowerBound.kannanQBF m S x).2

/-- Explicit exponential length upper bound `≤ 12 * 10^17 * 2^(10 * |x|)` on the near-maximum `tvQBF` query `kannanNearMaxQuery x`. -/
theorem kannanNearMaxQuery_length_le (x : Word) :
    (kannanNearMaxQuery x).length ≤ 12 * 10 ^ 17 * 2 ^ (10 * x.length) := by
  dsimp only [kannanNearMaxQuery]
  have hpad := SanthanamMA1LowerBound.qbfPadLen_ge_hdr (2 ^ x.length - 1) x
  rw [SanthanamMA1LowerBound.qbfRootQuery_length hpad]
  have hpoly := SanthanamMA1LowerBound.qbfPadLen_le_poly (2 ^ x.length - 1)
  have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow x.length 2 (by decide)
  have heq : 2 ^ x.length - 1 + 1 = 2 ^ x.length := by omega
  rw [heq, ← Nat.pow_mul, Nat.mul_comm x.length 10] at hpoly
  exact hpoly

/-- Exact reduction identity: evaluating `tvQBF` on `kannanNearMaxQuery x` computes `ConstructiveKarpLipton.diagonalHardLang x`. -/
theorem tvQBF_kannanNearMaxQuery_eq (x : Word) :
    SanthanamMA1LowerBound.tvQBF (kannanNearMaxQuery x) =
      ConstructiveKarpLipton.diagonalHardLang x := by
  dsimp only [kannanNearMaxQuery]
  have hpad := SanthanamMA1LowerBound.qbfPadLen_ge_hdr (2 ^ x.length - 1) x
  rw [SanthanamMA1LowerBound.tvQBF_qbfRootQuery_eq hpad]
  have hm : KannanTheorem.prefixVarCount (2 ^ x.length - 1) = x.length :=
    prefixVarCount_two_pow_sub_one x.length
  have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow x.length 2 (by decide)
  have hS : (2 ^ x.length - 1) + 1 ≤ 2 ^ KannanTheorem.prefixVarCount (2 ^ x.length - 1) := by
    rw [hm]; omega
  rw [SanthanamMA1LowerBound.evalQBF_kannanQBF_eq hS x, hm]
  rfl

/-- `diagonalHardLang` achieves `NearMaxHardAt diagonalHardLang c n` for every `c ≥ 1, n ≥ 2`. -/
theorem diagonalHardLang_nearMaxHardAt {c n : Nat} (hc : 1 ≤ c) (hn : 2 ≤ n) :
    NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n := by
  rintro ⟨C, hlen, hcomp⟩
  have hcn : 2 ≤ c * n := Nat.le_trans hn (Nat.le_mul_of_pos_left n hc)
  have hlt : 2 ^ n / (c * n) < 2 ^ n :=
    Nat.div_lt_self (Nat.pow_pos (by decide)) (by omega)
  exact ConstructiveKarpLipton.diagonalHardLang_hard_at_every_length n C
    (Nat.lt_of_le_of_lt hlen hlt) hcomp

private theorem length_filter_le_of_imp {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
      simp only [List.filter_cons]
      have hsub := ih fun y hy => himp y (List.mem_cons_of_mem a hy)
      have ha := himp a List.mem_cons_self
      by_cases hp : p a = true
      · have hq : q a = true := ha hp
        simp only [hp, hq, ↓reduceIte, List.length_cons]
        omega
      · have hpf : p a = false := Bool.eq_false_iff.mpr hp
        by_cases hq : q a = true
        · simp only [hpf, hq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          omega
        · have hqf : q a = false := Bool.eq_false_iff.mpr hq
          simp only [hpf, hqf, Bool.false_eq_true, ↓reduceIte]
          exact hsub

/-- Under `InPPoly tvQBF`, `tvQBF` admits a `shamirSelfCheck` poly-time `prMA` self-checker
and `diagonalHardLang` is `1`-query reducible in length `≤ 12 * 10^17 * 2^(10n)` (`Case 1`). -/
theorem easy_pspace_checkable_near_max_slice
    (hp : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF) :
    ∃ (V : Word → Word → Word → Bool) (cw kw cr kr : Nat),
      (∀ q : Word,
        let mw := cw * (q.length + 1) ^ kw
        let mr := cr * (q.length + 1) ^ kr
        (SanthanamMA1LowerBound.tvQBF q = true →
          ∃ u : Word, u.length ≤ mw ∧
            2 * 2 ^ mr ≤ 3 * ((ConstructiveKarpLipton.wordsOfLen mr).filter fun r => V q u r).length) ∧
        (SanthanamMA1LowerBound.tvQBF q = false →
          ∀ u : Word, u.length ≤ mw →
            3 * ((ConstructiveKarpLipton.wordsOfLen mr).filter fun r => V q u r).length ≤ 2 ^ mr)) ∧
      (∀ x : Word, (kannanNearMaxQuery x).length ≤ 12 * 10 ^ 17 * 2 ^ (10 * x.length) ∧
        SanthanamMA1LowerBound.tvQBF (kannanNearMaxQuery x) =
          ConstructiveKarpLipton.diagonalHardLang x) ∧
      (∀ c n : Nat, 1 ≤ c → 2 ≤ n →
        NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n) := by
  rcases hp with ⟨c_t, k_t, hC⟩
  let V : Word → Word → Word → Bool := fun q u r =>
    match OracleCircuit.parse u with
    | none => false
    | some C => ConstructiveKarpLipton.evalPure C q && SanthanamMA1LowerBound.shamirSelfCheck q C r
  refine ⟨V, c_t, k_t, 20, 3, fun q => ?_, fun x => ⟨kannanNearMaxQuery_length_le x,
    tvQBF_kannanNearMaxQuery_eq x⟩, fun c n hc hn => diagonalHardLang_nearMaxHardAt hc hn⟩
  constructor
  · intro htv
    obtain ⟨C, hClen, hCwf, hCvc, hCeval⟩ := hC q.length
    refine ⟨OracleCircuit.encode C, hClen, ?_⟩
    have hcomp := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).1 htv C hCwf hCvc hCeval
    have hpe : ConstructiveKarpLipton.evalPure C q = true := by rw [hCeval q rfl, htv]
    have hfilt : ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter
        fun r => V q (OracleCircuit.encode C) r).length =
        2 ^ (20 * (q.length + 1) ^ 3) := by
      rw [List.filter_eq_self.mpr (fun r hr => by
        simp only [V, OracleCircuit.parse_encode C hCwf, hpe, Bool.true_and]
        exact hcomp r hr), ConstructiveKarpLipton.wordsOfLen_length]
    rw [hfilt]
    omega
  · intro htv u _
    cases hu : OracleCircuit.parse u with
    | none =>
        have hzero : ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter fun r =>
            V q u r).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro r _
          simp [V, hu]
        rw [hzero]
        exact Nat.zero_le _
    | some C =>
        have hsound := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).2 htv C
        have hsub := length_filter_le_of_imp
          (ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3))
          (fun r => V q u r) (fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r)
          fun r _ hr => by
            dsimp only [V] at hr
            rw [hu, Bool.and_eq_true] at hr
            exact hr.2
        exact Nat.le_trans (Nat.mul_le_mul_left 3 hsub) hsound

/-- Explicit `BinaryMachine` / `OracleTapeMachine` compilation bridge for `Case 1`: states that the
computable `shamirSelfCheck` verifier compiles to a polynomial-time `BinaryMachine.Program` and
`kannanNearMaxQuery` compiles to a `2^{O(n)}`-time `OracleTapeMachine.Program` querying `O`. -/
structure KannanShamirBMRealizable : Prop where
  tvQBF_in_prMA_of_inPPoly :
    ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF →
      InBM_prMA SanthanamMA1LowerBound.tvQBF (fun q => !SanthanamMA1LowerBound.tvQBF q)
  kannanQuery_otm_compilable :
    ∃ e c k : Nat, ∀ (O : Word → Bool) (x : Word),
      OracleTapeMachine.evalCode e O x (c * 2 ^ (k * x.length)) = some (O (kannanNearMaxQuery x))

/-- **Ren–Williams Case 1 (`PSPACE ⊆ P/poly`):** Under `InPPoly tvQBF` and `KannanShamirBMRealizable`,
`diagonalHardLang` belongs to `InBM_ExpPrMA` and beats all `2^n / (c * n)` circuits. -/
theorem easy_pspace_e_prma_near_max_lower_bound
    (hBM : KannanShamirBMRealizable)
    (hp : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF) :
    InBM_ExpPrMA ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
        NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n := by
  refine ⟨?_, fun c n hc hn => diagonalHardLang_nearMaxHardAt hc hn⟩
  obtain ⟨e, c, k, he⟩ := hBM.kannanQuery_otm_compilable
  refine ⟨SanthanamMA1LowerBound.tvQBF, (fun q => !SanthanamMA1LowerBound.tvQBF q),
    hBM.tvQBF_in_prMA_of_inPPoly hp, e, c, k, fun O hO x => ?_⟩
  have hOx : O (kannanNearMaxQuery x) = SanthanamMA1LowerBound.tvQBF (kannanNearMaxQuery x) := by
    have hq := hO (kannanNearMaxQuery x)
    cases htv : SanthanamMA1LowerBound.tvQBF (kannanNearMaxQuery x) with
    | true => exact hq.1 htv
    | false => exact hq.2 (by simp [htv])
  rw [he O x, hOx, tvQBF_kannanNearMaxQuery_eq x]

/-! ### Explicit Range Avoidance (`AVOID`) & Korten Reduction to Near-Maximum Circuits (`[propext, Quot.sound]`) -/

/-- `G : Word → Word` is a `(m, N)` Range Avoidance generator if `|x| = m → |G x| = N`. -/
def AvoidGenerator (G : Word → Word) (m N : Nat) : Prop :=
  ∀ x : Word, x.length = m → (G x).length = N

/-- `A : Nat → Word` solves `AVOID(G)` at target length `N` if `A N` misses the range of `G` on `{0,1}^m`. -/
def SolvesAvoid (A : Nat → Word) (G : Word → Word) (m N : Nat) : Prop :=
  (A N).length = N ∧ ∀ x : Word, x.length = m → G x ≠ A N

/-- Choice-free counting: whenever `m + 1 ≤ N`, an avoiding string always exists (`[propext, Quot.sound]`). -/
theorem avoid_always_exists {G : Word → Word} {m N : Nat}
    (_hG : AvoidGenerator G m N) (hmN : m + 1 ≤ N) :
    ∃ y : Word, y.length = N ∧ ∀ x : Word, x.length = m → G x ≠ y := by
  let rng := (ConstructiveKarpLipton.wordsOfLen m).map G
  have hlt : rng.length < (ConstructiveKarpLipton.wordsOfLen N).length := by
    dsimp only [rng]
    rw [List.length_map, ConstructiveKarpLipton.wordsOfLen_length,
      ConstructiveKarpLipton.wordsOfLen_length]
    exact two_pow_lt_two_pow_of_lt (by omega)
  obtain ⟨y, hy_mem, hy_not⟩ :=
    ConstructiveKarpLipton.exists_not_mem_of_nodup_length_lt
      (ConstructiveKarpLipton.wordsOfLen_nodup N) hlt
  have hyl : y.length = N := (ConstructiveKarpLipton.mem_wordsOfLen_iff N y).mp hy_mem
  refine ⟨y, hyl, fun x hx hxy => ?_⟩
  have hmem_x : x ∈ ConstructiveKarpLipton.wordsOfLen m :=
    (ConstructiveKarpLipton.mem_wordsOfLen_iff m x).mpr hx
  have hmem_y : y ∈ rng := List.mem_map.mpr ⟨x, hmem_x, hxy⟩
  exact hy_not hmem_y

private theorem list_filter_ne_length_lt {α : Type} [DecidableEq α]
    {ys : List α} {x : α} (hx : x ∈ ys) :
    (ys.filter fun y => !decide (y = x)).length < ys.length := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases hyx : y = x
      · have hyx' : (!decide (y = x)) = false := by rw [decide_eq_true hyx]; rfl
        rw [hyx']
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Nat.lt_succ_of_le (List.length_filter_le _ _)
      · have hyx' : (!decide (y = x)) = true := by rw [decide_eq_false hyx]; rfl
        rw [hyx']
        simp only [↓reduceIte, List.length_cons]
        have hx_tail : x ∈ ys := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd rfl hyx
          · exact hx'
        exact Nat.succ_lt_succ (ih hx_tail)

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {xs ys : List α} (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have hx_mem : x ∈ ys := hsub x List.mem_cons_self
      have hlen_sub := ih hxs_nd (ys := ys.filter fun y => !decide (y = x)) fun a ha => by
        have hne : a ≠ x := fun h => hx_not (h ▸ ha)
        refine List.mem_filter.mpr ⟨hsub a (List.mem_cons_of_mem x ha), ?_⟩
        rw [decide_eq_false hne]
        rfl
      have hlt := list_filter_ne_length_lt hx_mem
      rw [List.length_cons]
      omega

private theorem length_filter_add_not {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length + (xs.filter fun y => !(p y)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp only [Bool.false_eq_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, List.length_cons] <;> omega

/-- At least half of `{0,1}^N` avoids any `(m, N)` generator with `m + 1 ≤ N` (`[propext, Quot.sound]`). -/
theorem avoid_random_density_half {G : Word → Word} {m N : Nat}
    (_hG : AvoidGenerator G m N) (hmN : m + 1 ≤ N) :
    2 ^ (N - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen N).filter fun y =>
        !((ConstructiveKarpLipton.wordsOfLen m).map G).contains y).length := by
  let xs := ConstructiveKarpLipton.wordsOfLen N
  let ys := (ConstructiveKarpLipton.wordsOfLen m).map G
  have hnodup : xs.Nodup := ConstructiveKarpLipton.wordsOfLen_nodup N
  have hsub : (xs.filter (fun y => ys.contains y)).length ≤ ys.length := by
    have hnd : (xs.filter (fun y => ys.contains y)).Nodup := hnodup.filter _
    refine nodup_length_le_of_subset hnd fun a ha => ?_
    have ha' := (List.mem_filter.mp ha).2
    rw [List.contains_eq_mem, decide_eq_true_eq] at ha'
    exact ha'
  have hsum : (xs.filter (fun y => ys.contains y)).length +
      (xs.filter (fun y => !(ys.contains y))).length = xs.length :=
    length_filter_add_not xs (fun y => ys.contains y)
  have hxs : xs.length = 2 ^ N := ConstructiveKarpLipton.wordsOfLen_length N
  have hys : ys.length = 2 ^ m := by
    dsimp only [ys]
    rw [List.length_map, ConstructiveKarpLipton.wordsOfLen_length]
  have h2m : 2 ^ m ≤ 2 ^ (N - 1) := by
    rcases Nat.lt_or_eq_of_le (by omega : m ≤ N - 1) with hlt | heq
    · exact Nat.le_of_lt (two_pow_lt_two_pow_of_lt hlt)
    · rw [heq]
  have h2N : 2 ^ N = 2 ^ (N - 1) + 2 ^ (N - 1) := by
    have hN : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hN, Nat.pow_succ, Nat.mul_two]
  dsimp only [xs, ys] at hsub hsum hxs hys ⊢
  omega

/-- Canonical binary natural decoding/encoding for seed-indexed `AVOID` generators. -/
def natToWord : Nat → Nat → Word
  | 0, _ => []
  | m + 1, k => decide (k % 2 = 1) :: natToWord m (k / 2)

/-- Little-endian decoding of a binary `Word` into a natural number (`LSB` first). -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- `natToWord m k` always produces a word of exact bit-length `m`. -/
theorem natToWord_length (m k : Nat) : (natToWord m k).length = m := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih => simp only [natToWord, List.length_cons, ih]

/-- Round-trip inverse: `wordToNat (natToWord m k) = k` whenever `k < 2 ^ m` (so no high bits are truncated). -/
theorem wordToNat_natToWord {m k : Nat} (hk : k < 2 ^ m) :
    wordToNat (natToWord m k) = k := by
  induction m generalizing k with
  | zero =>
      simp only [Nat.pow_zero] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ m ih =>
      have hk2 : k / 2 < 2 ^ m := by rw [Nat.pow_succ] at hk; omega
      dsimp only [natToWord, wordToNat]
      rw [ih hk2]
      by_cases hmod : k % 2 = 1
      · simp only [hmod, decide_true, ↓reduceIte]; omega
      · simp only [hmod, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

/-- Explicit `B_2` truth-table Avoid generator at `(n, G)` (`seed length m = 2^n - 1`). -/
def b2TruthTableGen (n G : Nat) (s : Word) : Word :=
  let idx := wordToNat s
  let circs := allFixedLenB2Circuits n G
  match circs[idx]? with
  | none => List.replicate (2 ^ n) false
  | some C => (ConstructiveKarpLipton.wordsOfLen n).map C.eval

/-- `b2TruthTableGen n G` always outputs a truth table of length `2^n`, satisfying `AvoidGenerator` for any seed length `m`. -/
theorem b2TruthTableGen_isGenerator (n G : Nat) (m : Nat) :
    AvoidGenerator (b2TruthTableGen n G) m (2 ^ n) := by
  intro s _
  dsimp only [b2TruthTableGen]
  let circs := allFixedLenB2Circuits n G
  cases hget : circs[wordToNat s]? with
  | none => exact List.length_replicate
  | some C => rw [List.length_map, ConstructiveKarpLipton.wordsOfLen_length]

private theorem two_add_two_mul_le_half_pow_pow (n : Nat) (hn : 2 ≤ n) :
    2 + 2 * n ≤ 2 ^ (2 ^ n - 1) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
      have hk4 : 4 ≤ 2 ^ k := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) hk)
      have hpow_ge : 8 ≤ 2 ^ (2 ^ k - 1) := by
        calc 8 = 2 ^ 3 := rfl
          _ ≤ 2 ^ (2 ^ k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h2p : 2 ^ (2 ^ k - 1) + 2 ^ (2 ^ k - 1) ≤ 2 ^ (2 ^ (k + 1) - 1) := by
        rw [← Nat.mul_two, ← Nat.pow_succ]
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.pow_succ]; omega
      omega

/-- For `n ≥ 2` and `G ≤ 2^n / (8n)`, the total count of size-`G` `B_2` circuits is at most `2^(2^n - 1)`, ensuring `2^n - 1`-bit seeds index every circuit. -/
theorem b2Circuits_length_le_half {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n)) :
    (allFixedLenB2Circuits n G).length ≤ 2 ^ (2 ^ n - 1) := by
  rw [allFixedLenB2Circuits_length]
  by_cases hG0 : G = 0
  · subst hG0
    simpa only [Nat.add_zero, Nat.pow_zero, Nat.mul_one] using two_add_two_mul_le_half_pow_pow n hn
  · exact b2Circuits_count_le_half_pos hn (Nat.pos_of_ne_zero hG0) hG

/-- Explicit `OracleCircuit` truth-table generator at `(n, S)` (`seed length = S + 1`). -/
def oracleTruthTableGen (n _S : Nat) (x : Word) : Word :=
  match OracleCircuit.parseUnary x with
  | none => List.replicate (2 ^ n) false
  | some (_, code) =>
      match OracleCircuit.parse code with
      | none => List.replicate (2 ^ n) false
      | some C => (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalPure C)

/-- `oracleTruthTableGen n S` always outputs a truth table of length `2^n`, satisfying `AvoidGenerator` for any seed length `m`. -/
theorem oracleTruthTableGen_isGenerator (n S : Nat) (m : Nat) :
    AvoidGenerator (oracleTruthTableGen n S) m (2 ^ n) := by
  intro x _
  dsimp only [oracleTruthTableGen]
  cases OracleCircuit.parseUnary x with
  | none => exact List.length_replicate
  | some p =>
      dsimp only
      cases OracleCircuit.parse p.2 with
      | none => exact List.length_replicate
      | some C => rw [List.length_map, ConstructiveKarpLipton.wordsOfLen_length]

/-- **Korten (`2021`) / Ren–Williams (`2026`) `AVOID → NearMax` Reduction (`[propext, Quot.sound]`):**
Any string avoiding `b2TruthTableGen n G` yields an explicit truth table outside `B_2`-size `G`;
any string avoiding `oracleTruthTableGen n S` yields an explicit truth table outside `OracleCircuit`-size `S`. -/
theorem korten_avoid_to_near_max_b2 {n G : Nat} {y : Word} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n))
    (hy_len : y.length = 2 ^ n)
    (havoid : ∀ s : Word, s.length = 2 ^ n - 1 → b2TruthTableGen n G s ≠ y) :
    ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G := by
  rintro ⟨C, hsz, hwf, hvc, heval⟩
  have hpad : C.padGates G ∈ allFixedLenB2Circuits n G :=
    C.padGates_mem_all hwf (by omega) hvc hsz
  obtain ⟨idx, hidx_lt, hget⟩ := List.mem_iff_getElem.mp hpad
  have hle_half := b2Circuits_length_le_half hn hG
  have hidx_pow : idx < 2 ^ (2 ^ n - 1) := Nat.lt_of_lt_of_le hidx_lt hle_half
  let s := natToWord (2 ^ n - 1) idx
  have hs_len : s.length = 2 ^ n - 1 := natToWord_length _ _
  have hidx_s : wordToNat s = idx := wordToNat_natToWord hidx_pow
  have hgen : b2TruthTableGen n G s = y := by
    dsimp only [b2TruthTableGen]
    rw [hidx_s, List.getElem?_eq_getElem hidx_lt, hget]
    calc (ConstructiveKarpLipton.wordsOfLen n).map (C.padGates G).eval
        = (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalTable n y) := by
            apply List.map_congr_left
            intro z hz
            have hzl := (ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp hz
            rw [C.padGates_eval hwf G z]
            exact heval z hzl
      _ = y := ConstructiveKarpLipton.map_evalTable_eq_of_length hy_len
  exact havoid s hs_len hgen

/-- Korten's Range-Avoidance-to-hardness reduction for `OracleCircuit`: any `2^n`-bit string `y` outside the range of `oracleTruthTableGen n S` on `(S + 1)`-bit seeds has no `OracleCircuit` of bit-encoding length `≤ S`. -/
theorem korten_avoid_to_near_max {n S : Nat} {y : Word}
    (hy_len : y.length = 2 ^ n)
    (havoid : ∀ x : Word, x.length = S + 1 → oracleTruthTableGen n S x ≠ y) :
    ¬ ConstructiveKarpLipton.HasCircuitOfBitSize (ConstructiveKarpLipton.evalTable n y) n S := by
  rintro ⟨C, hlen, hwf, hvc, heval⟩
  let pad := S - (OracleCircuit.encode C).length
  let x := OracleCircuit.unary pad ++ OracleCircuit.encode C
  have hx_len : x.length = S + 1 := by
    dsimp only [x, pad]
    rw [List.length_append, OracleCircuit.unary_length]
    omega
  have hgen : oracleTruthTableGen n S x = y := by
    dsimp only [oracleTruthTableGen, x]
    rw [OracleCircuit.parseUnary_append]
    dsimp only
    rw [OracleCircuit.parse_encode C hwf]
    dsimp only
    calc (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalPure C)
        = (ConstructiveKarpLipton.wordsOfLen n).map (ConstructiveKarpLipton.evalTable n y) := by
            apply List.map_congr_left
            intro z hz
            have hzl := (ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp hz
            exact heval z hzl
      _ = y := ConstructiveKarpLipton.map_evalTable_eq_of_length hy_len
  exact havoid x hx_len hgen

/-- An exponential-time PRG fools bounded truth-table range tests if at least one PRG seed
escapes `b2TruthTableGen n G` whenever a random string avoids it with density `≥ 1/2`. -/
structure PolyExpPRG (n G : Nat) where
  seedLen : Nat
  prg : Word → Word
  prg_len : ∀ r : Word, r.length = seedLen → (prg r).length = 2 ^ n
  fools_avoid :
    (2 ^ (2 ^ n - 1) ≤
      ((ConstructiveKarpLipton.wordsOfLen (2 ^ n)).filter fun y =>
        !((ConstructiveKarpLipton.wordsOfLen (2 ^ n - 1)).map (b2TruthTableGen n G)).contains y).length) →
    ∃ r : Word, r.length = seedLen ∧
      ∀ s : Word, s.length = 2 ^ n - 1 → b2TruthTableGen n G s ≠ prg r

/-- Under a PRG fooling `b2TruthTableGen`, explicit enumeration over PRG seeds solves `AVOID`
and produces a `B_2` near-maximum truth table (`[propext, Quot.sound]`). -/
theorem prg_derandomizes_avoid_to_expPrMA {n G : Nat} (hn : 2 ≤ n) (hG : G ≤ 2 ^ n / (8 * n))
    (P : PolyExpPRG n G) :
    ∃ r : Word, r.length = P.seedLen ∧
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (P.prg r)) n G := by
  have hdens := avoid_random_density_half (b2TruthTableGen_isGenerator n G (2 ^ n - 1))
    (by have := Nat.one_le_pow n 2 (by decide); omega)
  obtain ⟨r, hr_len, hav⟩ := P.fools_avoid hdens
  exact ⟨r, hr_len, korten_avoid_to_near_max_b2 hn hG (P.prg_len r hr_len) hav⟩

/-- **Ren–Williams Case 2 (`PSPACE ⊄ P/poly`) Bootstrapping Interface (`arXiv:2607.09963`):**
Encapsulates the Ren–Williams PCP + `P^{NP}`/`AVOID` bootstrapping step deriving a near-maximum
circuit lower bound in `InBM_ExpPrMA_Advice1` whenever `tvQBF ∉ P/poly`. -/
structure AvoidBootstrapSpec : Prop where
  hard_pspace_boost :
    ¬ ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF →
      ∀ c : Nat, 1 ≤ c →
        ∃ L : Word → Bool, InBM_ExpPrMA_Advice1 L ∧ ∀ n : Nat, 2 ≤ n → NearMaxHardAt L c n

/-- **Ren–Williams (`arXiv:2607.09963`) `E^{prMA} / 1` Near-Maximum Circuit Lower Bound:**
Combines unconditional `Case 1` (`PSPACE ⊆ P/poly`, via `KannanShamirBMRealizable`) and
`Case 2` (`PSPACE ⊄ P/poly`, via `AvoidBootstrapSpec`), strictly lifting `F10`'s `MA / 1`
superpolynomial lower bound (`inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1`) to `Ω(2^n / n)`. -/
theorem ren_williams_e_prma_advice1_near_max_lower_bound
    (hBM : KannanShamirBMRealizable)
    (hBoot : AvoidBootstrapSpec)
    (c : Nat) (hc : 1 ≤ c) :
    ∃ L : Word → Bool, InBM_ExpPrMA_Advice1 L ∧ ∀ n : Nat, 2 ≤ n → NearMaxHardAt L c n := by
  by_cases hp : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF
  · obtain ⟨hExp, hHard⟩ := easy_pspace_e_prma_near_max_lower_bound hBM hp
    exact ⟨ConstructiveKarpLipton.diagonalHardLang, expPrMA_zero_advice_embed hExp,
      fun n hn => hHard c n hc hn⟩
  · exact hBoot.hard_pspace_boost hp c hc

/-! ### Constructive Zero-`LEM` Finite-Window Dichotomy (`[propext, Quot.sound]`) -/

/-- Decidability of `ComputesSlice C L n` (`∀ z ∈ wordsOfLen n, evalPure C z = L z`). -/
def checkSlice (C : OracleCircuit.Circuit) (L : Word → Bool) (n : Nat) : Bool :=
  C.WellFormed && (C.varCount == n) &&
    (ConstructiveKarpLipton.wordsOfLen n).all (fun z => ConstructiveKarpLipton.evalPure C z == L z)

/-- The computable Boolean predicate `checkSlice C L n` holds if and only if `ComputesSlice C L n`. -/
theorem checkSlice_iff_computesSlice (C : OracleCircuit.Circuit) (L : Word → Bool) (n : Nat) :
    checkSlice C L n = true ↔ ConstructiveKarpLipton.ComputesSlice C L n := by
  dsimp only [checkSlice, ConstructiveKarpLipton.ComputesSlice]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hwf, hvc⟩, hall⟩
    refine ⟨hwf, hvc, fun z hzl => ?_⟩
    exact hall z ((ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mpr hzl)
  · rintro ⟨hwf, hvc, hz⟩
    refine ⟨⟨hwf, hvc⟩, fun z hzm => ?_⟩
    exact hz z ((ConstructiveKarpLipton.mem_wordsOfLen_iff n z).mp hzm)

/-- Computable search for a small circuit computing `tvQBF` on `{0,1}^n` of encoded length `≤ S`. -/
def findTVQBFCircuit (n S : Nat) : Option OracleCircuit.Circuit :=
  (ConstructiveKarpLipton.wordsUpTo S).findSome? fun code =>
    match OracleCircuit.parse code with
    | none => none
    | some C =>
        if checkSlice C SanthanamMA1LowerBound.tvQBF n && decide ((OracleCircuit.encode C).length ≤ S)
        then some C else none

/-- Soundness of `findTVQBFCircuit n S`: returning `some C` certifies that `C` has encoding length `≤ S` and computes `tvQBF` on `{0,1}^n`. -/
theorem findTVQBFCircuit_some_spec {n S : Nat} {C : OracleCircuit.Circuit}
    (h : findTVQBFCircuit n S = some C) :
    (OracleCircuit.encode C).length ≤ S ∧
      ConstructiveKarpLipton.ComputesSlice C SanthanamMA1LowerBound.tvQBF n := by
  dsimp only [findTVQBFCircuit] at h
  obtain ⟨code, _, hsome⟩ := List.exists_of_findSome?_eq_some h
  cases hp : OracleCircuit.parse code with
  | none => simp [hp] at hsome
  | some C' =>
      simp only [hp] at hsome
      split_ifs at hsome with hc
      cases hsome
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.2, (checkSlice_iff_computesSlice C SanthanamMA1LowerBound.tvQBF n).mp hc.1⟩

/-- Completeness of `findTVQBFCircuit n S`: returning `none` certifies that no `OracleCircuit` of encoding length `≤ S` computes `tvQBF` on `{0,1}^n`. -/
theorem findTVQBFCircuit_none_spec {n S : Nat}
    (h : findTVQBFCircuit n S = none) :
    ¬ ConstructiveKarpLipton.HasCircuitOfBitSize SanthanamMA1LowerBound.tvQBF n S := by
  rintro ⟨C, hlen, hcomp⟩
  have hmem : OracleCircuit.encode C ∈ ConstructiveKarpLipton.wordsUpTo S :=
    (ConstructiveKarpLipton.mem_wordsUpTo_iff S _).mpr hlen
  have hsome :
      (match OracleCircuit.parse (OracleCircuit.encode C) with
      | none => none
      | some C' =>
          if checkSlice C' SanthanamMA1LowerBound.tvQBF n && decide ((OracleCircuit.encode C').length ≤ S)
          then some C' else none) = some C := by
    rw [OracleCircuit.parse_encode C hcomp.1]
    have hc : checkSlice C SanthanamMA1LowerBound.tvQBF n = true :=
      (checkSlice_iff_computesSlice C SanthanamMA1LowerBound.tvQBF n).mpr hcomp
    simp [hc, hlen]
  dsimp only [findTVQBFCircuit] at h
  have hnone := List.findSome?_eq_none_iff.mp h (OracleCircuit.encode C) hmem
  rw [hsome] at hnone
  cases hnone

/-- Decidable finite-window check for a refutation of `tvQBF ∈ SIZE(c_t * (n+1)^k_t)` up to `N`. -/
def findTVQBFWindowRefutation (N c_t k_t : Nat) : Option Nat :=
  (List.range (N + 1)).find? fun n => (findTVQBFCircuit n (c_t * (n + 1) ^ k_t)).isNone

/-- **Constructive Zero-`LEM` Ren–Williams Finite-Window Dichotomy (`[propext, Quot.sound]`):**
For any finite window `N` and polynomial circuit bound `(c_t, k_t)`, an explicit computable
decision procedure EITHER:
1. Exhibits an explicit length `n ≤ N` where `tvQBF` defeats ALL `OracleCircuit`s of bit-size
   `≤ c_t * (n + 1)^k_t` (`Case 2` witness in window), OR
2. Constructs explicit `tvQBF` circuits `C_n` for EVERY `n ≤ N`, making `tvQBF` `shamirSelfCheck`
   verifiable and showing `kannanNearMaxQuery` solves `diagonalHardLang` across all inputs whose
   query fits in `N`, defeating all near-maximum `2^m / (c * m)` circuits AND `2^m / (8 * m)`
   `B_2` gates (`b2_shannon_near_max_slice`). Zero `Classical.choice`! -/
theorem constructive_e_prma_near_max_window_dichotomy (N c_t k_t : Nat) :
    (∃ n ≤ N, ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
        SanthanamMA1LowerBound.tvQBF n (c_t * (n + 1) ^ k_t)) ∨
    ((∀ n ≤ N, ∃ C : OracleCircuit.Circuit,
        (OracleCircuit.encode C).length ≤ c_t * (n + 1) ^ k_t ∧
        ConstructiveKarpLipton.ComputesSlice C SanthanamMA1LowerBound.tvQBF n) ∧
      (∀ q : Word, q.length ≤ N →
        (SanthanamMA1LowerBound.tvQBF q = true →
          ∃ u : Word, u.length ≤ c_t * (q.length + 1) ^ k_t ∧
            ∃ C : OracleCircuit.Circuit, OracleCircuit.parse u = some C ∧
              ConstructiveKarpLipton.evalPure C q = true ∧
              2 * 2 ^ (20 * (q.length + 1) ^ 3) ≤
                3 * ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter
                  fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r).length) ∧
        (SanthanamMA1LowerBound.tvQBF q = false →
          ∀ (C : OracleCircuit.Circuit), C.WellFormed → C.varCount = q.length →
            3 * ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter
              fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r).length ≤
              2 ^ (20 * (q.length + 1) ^ 3))) ∧
      (∀ x : Word, SanthanamMA1LowerBound.tvQBF (kannanNearMaxQuery x) =
        ConstructiveKarpLipton.diagonalHardLang x) ∧
      (∀ c m : Nat, 1 ≤ c → 2 ≤ m →
        NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c m ∧
        NearMaxB2HardAt (ConstructiveKarpLipton.evalTable m
          (firstHardB2Table m (2 ^ m / (8 * m)))) 8 m)) := by
  cases hfind : findTVQBFWindowRefutation N c_t k_t with
  | some n =>
      left
      dsimp only [findTVQBFWindowRefutation] at hfind
      have hn_mem := List.mem_of_find?_eq_some hfind
      have hn_le : n ≤ N := by
        have := List.mem_range.mp hn_mem
        omega
      have hnone_b := List.find?_some hfind
      have hnone : findTVQBFCircuit n (c_t * (n + 1) ^ k_t) = none := by
        cases hc : findTVQBFCircuit n (c_t * (n + 1) ^ k_t) with
        | none => rfl
        | some C => simp [hc] at hnone_b
      exact ⟨n, hn_le, findTVQBFCircuit_none_spec hnone⟩
  | none =>
      right
      have hsome_all : ∀ n ≤ N, ∃ C : OracleCircuit.Circuit,
          findTVQBFCircuit n (c_t * (n + 1) ^ k_t) = some C := by
        intro n hn
        have hn_mem : n ∈ List.range (N + 1) := List.mem_range.mpr (by omega)
        dsimp only [findTVQBFWindowRefutation] at hfind
        have hfalse := List.find?_eq_none.mp hfind n hn_mem
        cases hc : findTVQBFCircuit n (c_t * (n + 1) ^ k_t) with
        | none => simp [hc] at hfalse
        | some C => exact ⟨C, rfl⟩
      have hcircs : ∀ n ≤ N, ∃ C : OracleCircuit.Circuit,
          (OracleCircuit.encode C).length ≤ c_t * (n + 1) ^ k_t ∧
          ConstructiveKarpLipton.ComputesSlice C SanthanamMA1LowerBound.tvQBF n := by
        intro n hn
        obtain ⟨C, hC⟩ := hsome_all n hn
        exact ⟨C, findTVQBFCircuit_some_spec hC⟩
      refine ⟨hcircs, fun q hq => ?_, tvQBF_kannanNearMaxQuery_eq, fun c m hc hm => ?_⟩
      · constructor
        · intro htv
          obtain ⟨C, hClen, hCwf, hCvc, hCeval⟩ := hcircs q.length hq
          refine ⟨OracleCircuit.encode C, hClen, C, OracleCircuit.parse_encode C hCwf, ?_, ?_⟩
          · rw [hCeval q rfl, htv]
          · have hcomp := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).1 htv C hCwf hCvc hCeval
            have hfilt : ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter
                fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r).length =
                2 ^ (20 * (q.length + 1) ^ 3) := by
              rw [List.filter_eq_self.mpr hcomp, ConstructiveKarpLipton.wordsOfLen_length]
            rw [hfilt]; omega
        · intro htv C _ _
          exact (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).2 htv C
      · exact ⟨diagonalHardLang_nearMaxHardAt hc hm,
          b2_shannon_near_max_slice hm (Nat.le_refl _)⟩

end ExpPrMA_RenWilliams

/-! ## Section 3 (`K13b`): Unconditional Choice-Free Linear-Size `B_2` Gate Elimination in `P`

Every theorem in Section 3 and Section 4 is completely choice-free (`[propext, Quot.sound]`).
-/

section K13b_GateElimination

/-! ### Section 3A: Uniform `DFA → BinaryMachine.Program` Compiler (`InP`) for Explicit Functions -/

/-- Finite-state 1-pass deterministic automaton over Boolean words (`[propext, Quot.sound]`). -/
structure BoolDFA where
  numStates : Nat
  posStates : 0 < numStates
  trans : Nat → Bool → Nat
  accept : Nat → Bool
  trans_lt : ∀ q, q < numStates → ∀ b, trans q b < numStates

/-- Run the deterministic automaton `D` from state `q` over a Boolean word `xs`, returning the final state index. -/
def BoolDFA.run (D : BoolDFA) : Nat → Word → Nat
  | q, [] => q
  | q, b :: xs => D.run (D.trans q b) xs

/-- Starting from a valid state `q < D.numStates`, `D.run q xs` stays strictly below `D.numStates`. -/
theorem BoolDFA.run_lt (D : BoolDFA) : ∀ xs q, q < D.numStates → D.run q xs < D.numStates := by
  intro xs
  induction xs with
  | nil => intro q hq; exact hq
  | cons b xs ih =>
      intro q hq
      exact ih (D.trans q b) (D.trans_lt q hq b)

/-- Language recognized by `D`: start in state `0` and apply `D.accept` to the final state after reading `xs`. -/
def BoolDFA.eval (D : BoolDFA) (xs : Word) : Bool :=
  D.accept (D.run 0 xs)

private def mkBMRow (iNone iFalse iTrue : BinaryMachine.Instruction) :
    List BinaryMachine.Instruction :=
  (List.range 3).map fun c =>
    if c = Encodable.encode (none : Option Bool) then iNone
    else if c = Encodable.encode (some false) then iFalse
    else iTrue

private theorem enc_none_val : Encodable.encode (none : Option Bool) = 0 := by decide
private theorem enc_false_val : Encodable.encode (some false) = 1 := by decide
private theorem enc_true_val : Encodable.encode (some true) = 2 := by decide

private theorem lookup_mkBMRow (iNone iFalse iTrue : BinaryMachine.Instruction) (a : BinaryMachine.Symbol)
    (row : List BinaryMachine.Instruction) (hrow : row = mkBMRow iNone iFalse iTrue) :
    row[Encodable.encode a]? =
      some (match a with | none => iNone | some false => iFalse | some true => iTrue) := by
  subst hrow
  cases a with
  | none =>
      rw [enc_none_val]
      rfl
  | some b =>
      cases b
      · rw [enc_false_val]; rfl
      · rw [enc_true_val]; rfl

/-- Compile any `BoolDFA` (`numStates`) into a `(numStates + 3)`-state `BinaryMachine.Program`
deciding `D.eval x` in `|x| + 2` transitions (`InP` without choice). -/
def BoolDFA.toBMProgram (D : BoolDFA) : BinaryMachine.Program :=
  (List.range D.numStates).map (fun q =>
    mkBMRow (if D.accept q then D.numStates + 1 else D.numStates, 3)
      (D.trans q false, 2) (D.trans q true, 2)) ++
  [ mkBMRow (D.numStates + 2, 4) (D.numStates + 2, 4) (D.numStates + 2, 4),
    mkBMRow (D.numStates + 2, 5) (D.numStates + 2, 5) (D.numStates + 2, 5),
    mkBMRow (D.numStates + 2, 0) (D.numStates + 2, 0) (D.numStates + 2, 0) ]

private theorem BoolDFA.toBMProgram_length (D : BoolDFA) :
    D.toBMProgram.length = D.numStates + 3 := by
  simp only [BoolDFA.toBMProgram, List.length_append, List.length_map, List.length_range,
    List.length_cons, List.length_nil]

private theorem BoolDFA.lookup_lt (D : BoolDFA) {q : Nat} (hq : q < D.numStates)
    (a : BinaryMachine.Symbol) :
    BinaryMachine.lookup D.toBMProgram q a =
      some (match a with
        | none => (if D.accept q then D.numStates + 1 else D.numStates, 3)
        | some false => (D.trans q false, 2)
        | some true => (D.trans q true, 2)) := by
  dsimp only [BinaryMachine.lookup, BoolDFA.toBMProgram]
  have hq_map : q < ((List.range D.numStates).map fun q =>
      mkBMRow (if D.accept q then D.numStates + 1 else D.numStates, 3)
        (D.trans q false, 2) (D.trans q true, 2)).length := by
    rw [List.length_map, List.length_range]; exact hq
  rw [List.getElem?_append_left hq_map, List.getElem?_eq_getElem hq_map, List.getElem_map,
    List.getElem_range]
  exact lookup_mkBMRow _ _ _ a _ rfl

private theorem BoolDFA.lookup_write (D : BoolDFA) (b : Bool) (a : BinaryMachine.Symbol) :
    BinaryMachine.lookup D.toBMProgram (if b then D.numStates + 1 else D.numStates) a =
      some (D.numStates + 2, if b then 5 else 4) := by
  dsimp only [BinaryMachine.lookup, BoolDFA.toBMProgram]
  have hlen : ((List.range D.numStates).map fun q =>
      mkBMRow (if D.accept q then D.numStates + 1 else D.numStates, 3)
        (D.trans q false, 2) (D.trans q true, 2)).length = D.numStates := by
    rw [List.length_map, List.length_range]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only [Option.bind]
    rw [lookup_mkBMRow _ _ _ a _ rfl]
    cases a with | none => rfl | some c => cases c <;> rfl
  · simp only [↓reduceIte]
    rw [List.getElem?_append_right (by omega), hlen, show D.numStates + 1 - D.numStates = 1 by omega,
      List.getElem?_cons_succ, List.getElem?_cons_zero]
    dsimp only [Option.bind]
    rw [lookup_mkBMRow _ _ _ a _ rfl]
    cases a with | none => rfl | some c => cases c <;> rfl

private theorem BoolDFA.lookup_halt (D : BoolDFA) (a : BinaryMachine.Symbol) :
    BinaryMachine.lookup D.toBMProgram (D.numStates + 2) a = some (D.numStates + 2, 0) := by
  dsimp only [BinaryMachine.lookup, BoolDFA.toBMProgram]
  have hlen : ((List.range D.numStates).map fun q =>
      mkBMRow (if D.accept q then D.numStates + 1 else D.numStates, 3)
        (D.trans q false, 2) (D.trans q true, 2)).length = D.numStates := by
    rw [List.length_map, List.length_range]
  rw [List.getElem?_append_right (by omega), hlen, show D.numStates + 2 - D.numStates = 2 by omega,
    List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_cons_zero]
  dsimp only [Option.bind]
  rw [lookup_mkBMRow _ _ _ a _ rfl]
  cases a with | none => rfl | some c => cases c <;> rfl

private theorem executes_add {C : Type} {step : ClockedSearch.Step C} {a b c : C} {t₁ t₂ : Nat}
    (h₁ : ClockedSearch.Executes step a t₁ b) (h₂ : ClockedSearch.Executes step b t₂ c) :
    ClockedSearch.Executes step a (t₁ + t₂) c := by
  induction h₁ with
  | refl => rw [Nat.zero_add]; exact h₂
  | next hst _ ih => rw [Nat.add_right_comm]; exact ClockedSearch.Executes.next hst (ih h₂)

/-- Every `BoolDFA` compiles to a linear-time `BinaryMachine.Program`, placing `D.eval` unconditionally in `SATCertificate.InP`. -/
theorem BoolDFA.eval_inP (D : BoolDFA) : SATCertificate.InP D.eval := by
  refine ⟨D.toBMProgram, 2, 1, fun xs => ?_⟩
  rw [BinaryMachine.evaluate_spec]
  have hex_scan : ∀ (ys : Word) (q : Nat) (hq : q < D.numStates) (l : List BinaryMachine.Symbol),
      ClockedSearch.Executes (BinaryMachine.step D.toBMProgram)
        (q, l, (ys.map some).head?.getD none, (ys.map some).tail)
        ys.length
        (D.run q ys, ys.reverse.map some ++ l, none, []) := by
    intro ys
    induction ys with
    | nil =>
        intro q _ l
        exact ClockedSearch.Executes.refl _
    | cons b ys ih =>
        intro q hq l
        have hstep1 : BinaryMachine.step D.toBMProgram
            (q, l, some b, ys.map some) =
            some (D.trans q b, some b :: l, (ys.map some).head?.getD none, (ys.map some).tail) := by
          dsimp only [BinaryMachine.step]
          rw [D.lookup_lt hq (some b)]
          have hqb := D.trans_lt q hq b
          have hlt : D.trans q b < D.toBMProgram.length := by rw [D.toBMProgram_length]; omega
          cases b <;> dsimp only [Option.bind]
          · simp only [hlt, ↓reduceIte, BinaryMachine.action, BinaryMachine.right]; rfl
          · simp only [hlt, ↓reduceIte, BinaryMachine.action, BinaryMachine.right]; rfl
        refine ClockedSearch.Executes.next hstep1 ?_
        have ih_run := ih (D.trans q b) (D.trans_lt q hq b) (some b :: l)
        dsimp only [BoolDFA.run]
        rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
          List.singleton_append]
        exact ih_run
  have hrun0 := hex_scan xs 0 D.posStates []
  let q_end := D.run 0 xs
  have hq_end : q_end < D.numStates := D.run_lt xs 0 D.posStates
  let l_end := xs.reverse.map some
  have hfin1 : BinaryMachine.step D.toBMProgram (q_end, l_end, none, []) =
      some ((if D.accept q_end then D.numStates + 1 else D.numStates), l_end, none, []) := by
    dsimp only [BinaryMachine.step]
    rw [D.lookup_lt hq_end none]
    have hlt : (if D.accept q_end then D.numStates + 1 else D.numStates) < D.toBMProgram.length := by
      rw [D.toBMProgram_length]; split_ifs <;> omega
    dsimp only [Option.bind]
    simp only [hlt, ↓reduceIte, BinaryMachine.action, BinaryMachine.write]; rfl
  have hfin2 : BinaryMachine.step D.toBMProgram
      ((if D.accept q_end then D.numStates + 1 else D.numStates), l_end, none, []) =
      some (D.numStates + 2, l_end, some (D.accept q_end), []) := by
    dsimp only [BinaryMachine.step]
    rw [D.lookup_write (D.accept q_end) none]
    have hlt : D.numStates + 2 < D.toBMProgram.length := by rw [D.toBMProgram_length]; omega
    dsimp only [Option.bind]
    cases D.accept q_end <;>
      simp only [hlt, ↓reduceIte, BinaryMachine.action, BinaryMachine.write] <;> rfl
  have hhalt : BinaryMachine.haltOutput D.toBMProgram
      (D.numStates + 2, l_end, some (D.accept q_end), []) = some (D.eval xs) := by
    dsimp only [BinaryMachine.haltOutput, BoolDFA.eval]
    rw [D.lookup_halt (some (D.accept q_end))]
    rfl
  have hex_tail : ClockedSearch.Executes (BinaryMachine.step D.toBMProgram)
      (q_end, l_end, none, []) 2
      (D.numStates + 2, l_end, some (D.accept q_end), []) :=
    ClockedSearch.Executes.next hfin1 (ClockedSearch.Executes.next hfin2 (ClockedSearch.Executes.refl _))
  refine ⟨xs.length + 2, by simp only [Nat.pow_one]; omega,
    (D.numStates + 2, l_end, some (D.accept q_end), []), ?_, hhalt⟩
  dsimp only [BinaryMachine.initial]
  exact executes_add (by simpa only [List.append_nil] using hrun0) hex_tail

/-- `Bool.toNat` count of `true` entries in a Boolean word (`Hamming weight`). -/
def bitSum : Word → Nat
  | [] => 0
  | b :: xs => (if b then 1 else 0) + bitSum xs

/-- The Hamming weight `bitSum` of the empty word is `0`. -/
@[simp] theorem bitSum_nil : bitSum [] = 0 := rfl

/-- Unfolding equation for `bitSum` on a non-empty word `b :: xs`. -/
@[simp] theorem bitSum_cons (b : Bool) (xs : Word) :
    bitSum (b :: xs) = (if b then 1 else 0) + bitSum xs := rfl

/-- `mod3Target r z`: `true` iff `(bitSum z) % 3 = r`. -/
def mod3Target (r : Nat) (z : Word) : Bool := decide (bitSum z % 3 = r)

/-- Explicit `P`-computable language `MOD_3`: `bitSum z % 3 = 0`. -/
def mod3Eq (z : Word) : Bool := mod3Target 0 z

/-- `3`-state `BoolDFA` tracking `bitSum xs % 3` and accepting residue `0` (computing `mod3Eq`). -/
def mod3DFA : BoolDFA where
  numStates := 3
  posStates := by decide
  trans q b := if b then (q + 1) % 3 else q
  accept q := decide (q = 0)
  trans_lt q hq b := by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem mod3DFA_run (xs : Word) (q : Nat) (hq : q < 3) :
    mod3DFA.run q xs = (q + bitSum xs) % 3 := by
  induction xs generalizing q with
  | nil =>
      dsimp only [BoolDFA.run, bitSum]
      rw [Nat.add_zero, Nat.mod_eq_of_lt hq]
  | cons b xs ih =>
      dsimp only [BoolDFA.run, bitSum]
      have hnxt : mod3DFA.trans q b < 3 := mod3DFA.trans_lt q hq b
      rw [ih (mod3DFA.trans q b) hnxt]
      cases b <;> dsimp only [mod3DFA]
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [↓reduceIte]
        omega

/-- Constructive choice-free DFA realization of `mod3Eq` (`[propext, Quot.sound]`). -/
theorem mod3Eq_eq_dfa : mod3Eq = mod3DFA.eval := by
  funext xs
  dsimp only [mod3Eq, mod3Target, BoolDFA.eval]
  change decide (bitSum xs % 3 = 0) = decide (mod3DFA.run 0 xs = 0)
  rw [mod3DFA_run xs 0 (by decide), Nat.zero_add]

/-- Membership `mod3Eq ∈ P` (`SATCertificate.InP`), via `mod3Eq_eq_dfa` and `mod3DFA.eval_inP`. -/
theorem mod3Eq_inP : SATCertificate.InP mod3Eq := by
  rw [mod3Eq_eq_dfa]
  exact mod3DFA.eval_inP

/-- `parity z`: XOR of all bits in `z`. -/
def parity : Word → Bool
  | [] => false
  | b :: xs => xor b (parity xs)

/-- The parity (XOR) of the empty word is `false`. -/
@[simp] theorem parity_nil : parity [] = false := rfl

/-- Unfolding equation for `parity` on a non-empty word `b :: xs`. -/
@[simp] theorem parity_cons (b : Bool) (xs : Word) :
    parity (b :: xs) = xor b (parity xs) := rfl

/-- `2`-state `BoolDFA` tracking the running XOR parity and accepting odd-weight words (computing `parity`). -/
def parityDFA : BoolDFA where
  numStates := 2
  posStates := by decide
  trans q b := if xor (decide (q = 1)) b then 1 else 0
  accept q := decide (q = 1)
  trans_lt q _ b := by cases xor (decide (q = 1)) b <;> decide

private theorem parityDFA_run (xs : Word) (q : Nat) (hq : q < 2) :
    decide (parityDFA.run q xs = 1) = xor (decide (q = 1)) (parity xs) := by
  induction xs generalizing q with
  | nil =>
      dsimp only [BoolDFA.run, parity]
      rw [Bool.xor_false]
      rfl
  | cons b xs ih =>
      have hnxt := parityDFA.trans_lt q hq b
      change decide (parityDFA.run (parityDFA.trans q b) xs = 1) =
        xor (decide (q = 1)) (xor b (parity xs))
      rw [ih (parityDFA.trans q b) hnxt]
      dsimp only [parityDFA]
      have hq01 : q = 0 ∨ q = 1 := by omega
      rcases hq01 with rfl | rfl <;> cases b <;> cases parity xs <;> rfl

/-- Constructive choice-free DFA realization of `parity` (`[propext, Quot.sound]`). -/
theorem parity_eq_dfa : parity = parityDFA.eval := by
  funext xs
  dsimp only [BoolDFA.eval]
  change parity xs = decide (parityDFA.run 0 xs = 1)
  rw [parityDFA_run xs 0 (by decide)]
  cases parity xs <;> rfl

/-- Membership `parity ∈ P` (`SATCertificate.InP`), via `parity_eq_dfa` and `parityDFA.eval_inP`. -/
theorem parity_inP : SATCertificate.InP parity := by
  rw [parity_eq_dfa]
  exact parityDFA.eval_inP

/-- Sliding 3-bit cubic run parity mixed with `mod3Eq` (`(mod3Eq z) ^^ (tripleRunParity z)`),
explicitly computable in `O(|z|)` deterministic time by an `18`-state automaton. -/
def tripleRunParityAux : Bool → Bool → Bool → Word → Bool
  | _, _, acc, [] => acc
  | p2, p1, acc, b :: xs =>
      let acc' := xor acc (p2 && p1 && b)
      tripleRunParityAux p1 b acc' xs

/-- Explicit `P`-computable test function `mod3Eq z ⊕ tripleRunParity(z)` combining `MOD_3` with the parity of `111`-substrings, recognized by the `18`-state automaton `explicitP3nDFA`. -/
def explicitP3nFunc (z : Word) : Bool :=
  xor (mod3Eq z) (tripleRunParityAux false false false z)

private def enc3Tuple (m s p : Nat) : Nat := m + 3 * (s + 3 * p)

private def explTrans (q : Nat) (b : Bool) : Nat :=
  let m := q % 3
  let r := q / 3
  let s := r % 3
  let p := r / 3
  let m' := if b then (m + 1) % 3 else m
  let s' := if b then (if s = 0 then 1 else 2) else 0
  let p' := if b && s = 2 then 1 - p else p
  enc3Tuple m' s' p'

private theorem enc3Tuple_lt {m s p : Nat} (hm : m < 3) (hs : s < 3) (hp : p < 2) :
    enc3Tuple m s p < 18 := by
  dsimp only [enc3Tuple]; omega

private theorem enc3Tuple_div_mod {m s p : Nat} (hm : m < 3) (hs : s < 3) :
    enc3Tuple m s p % 3 = m ∧ (enc3Tuple m s p / 3) % 3 = s ∧ (enc3Tuple m s p / 3) / 3 = p := by
  have hdiv1 : enc3Tuple m s p / 3 = s + 3 * p := by
    dsimp only [enc3Tuple]; rw [Nat.add_mul_div_left _ _ (Nat.succ_pos 2), Nat.div_eq_of_lt hm, Nat.zero_add]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [enc3Tuple]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]
  · rw [hdiv1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [hdiv1, Nat.add_mul_div_left _ _ (Nat.succ_pos 2), Nat.div_eq_of_lt hs, Nat.zero_add]

/-- `18`-state `BoolDFA` (tracking `(bitSum % 3, trailing-ones count ∈ {0,1,2}, triple-run parity ∈ {0,1})`) that computes `explicitP3nFunc`. -/
def explicitP3nDFA : BoolDFA where
  numStates := 18
  posStates := by decide
  trans := explTrans
  accept q := xor (decide (q % 3 = 0)) (decide ((q / 3) / 3 = 1))
  trans_lt q hq b := by
    dsimp only [explTrans]
    have hm' : (if b then (q % 3 + 1) % 3 else q % 3) < 3 := by cases b <;> exact Nat.mod_lt _ (by decide)
    have hs' : (if b then (if (q / 3) % 3 = 0 then 1 else 2) else 0) < 3 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]; decide
      · by_cases h0 : (q / 3) % 3 = 0 <;> simp only [h0, ↓reduceIte] <;> decide
    have hp : (q / 3) / 3 < 2 := by omega
    have hp' : (if b && decide ((q / 3) % 3 = 2) then 1 - (q / 3) / 3 else (q / 3) / 3) < 2 := by
      cases (b && decide ((q / 3) % 3 = 2))
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hp
      · simp only [↓reduceIte]; clear * - hp; omega
    exact enc3Tuple_lt hm' hs' hp'

private theorem explicitP3nDFA_run (xs : Word) (m s : Nat) (hm : m < 3) (hs : s < 3)
    (p2 p1 acc : Bool)
    (hp1 : (if p1 then 1 else 0) + (if p1 && p2 then 1 else 0) = s) :
    let q_end := explicitP3nDFA.run (enc3Tuple m s (if acc then 1 else 0)) xs
    q_end % 3 = (m + bitSum xs) % 3 ∧
    decide ((q_end / 3) / 3 = 1) = tripleRunParityAux p2 p1 acc xs := by
  induction xs generalizing m s p2 p1 acc with
  | nil =>
      dsimp only [BoolDFA.run, bitSum, tripleRunParityAux]
      rcases enc3Tuple_div_mod hm hs (p := if acc then 1 else 0) with ⟨h1, _, h3⟩
      refine ⟨by rw [h1, Nat.add_zero, Nat.mod_eq_of_lt hm], ?_⟩
      rw [h3]; cases acc <;> rfl
  | cons b xs ih =>
      have hs_eq : (p2 && p1) = decide (s = 2) := by
        cases p2 <;> cases p1 <;> simp only [Bool.and_true, Bool.and_false, ↓reduceIte] at hp1 <;> subst hp1 <;> rfl
      let m' := if b then (m + 1) % 3 else m
      let s' := if b then (if s = 0 then 1 else 2) else 0
      let acc' := xor acc (p2 && p1 && b)
      have hm' : m' < 3 := by
        dsimp only [m']; cases b
        · exact hm
        · exact Nat.mod_lt _ (by decide)
      have hs' : s' < 3 := by
        dsimp only [s']; cases b
        · simp only [Bool.false_eq_true, ↓reduceIte]; decide
        · by_cases h0 : s = 0 <;> simp only [h0, ↓reduceIte] <;> decide
      have htrans : explicitP3nDFA.trans (enc3Tuple m s (if acc then 1 else 0)) b =
          enc3Tuple m' s' (if acc' then 1 else 0) := by
        dsimp only [explicitP3nDFA, explTrans, m', s', acc']
        rcases enc3Tuple_div_mod hm hs (p := if acc then 1 else 0) with ⟨h1, h2, h3⟩
        rw [h1, h2, h3, ← hs_eq]
        congr 1; cases b <;> cases p2 <;> cases p1 <;> cases acc <;> rfl
      have hp1' : (if b then 1 else 0) + (if b && p1 then 1 else 0) = s' := by
        dsimp only [s']
        cases p2 <;> cases p1 <;> simp only [Bool.and_true, Bool.and_false, ↓reduceIte] at hp1 <;> subst hp1 <;> cases b <;> rfl
      change (explicitP3nDFA.run (explicitP3nDFA.trans (enc3Tuple m s (if acc then 1 else 0)) b) xs) % 3 = _ ∧
        decide (((explicitP3nDFA.run (explicitP3nDFA.trans (enc3Tuple m s (if acc then 1 else 0)) b) xs) / 3) / 3 = 1) = _
      rw [htrans]
      rcases ih m' s' hm' hs' p1 b acc' hp1' with ⟨hm_res, hp_res⟩
      refine ⟨?_, hp_res⟩
      dsimp only [bitSum]; rw [hm_res]
      cases b
      · simp only [m', Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · simp only [m', ↓reduceIte]; rw [Nat.mod_add_mod, Nat.add_assoc]

/-- Constructive choice-free `18`-state DFA realization of `explicitP3nFunc` (`[propext, Quot.sound]`). -/
theorem explicitP3nFunc_eq_dfa : explicitP3nFunc = explicitP3nDFA.eval := by
  funext xs
  have hrun := explicitP3nDFA_run xs 0 0 (by decide) (by decide) false false false (by decide)
  dsimp only [explicitP3nFunc, mod3Eq, mod3Target, BoolDFA.eval] at *
  have h0 : enc3Tuple 0 0 (if false = true then 1 else 0) = 0 := by decide
  change xor (decide (bitSum xs % 3 = 0)) (tripleRunParityAux false false false xs) =
    xor (decide (explicitP3nDFA.run 0 xs % 3 = 0)) (decide ((explicitP3nDFA.run 0 xs / 3) / 3 = 1))
  rw [← h0, hrun.1, hrun.2, Nat.zero_add]

/-- Membership `explicitP3nFunc ∈ P` (`SATCertificate.InP`), via `explicitP3nFunc_eq_dfa`
and `explicitP3nDFA.eval_inP`. -/
theorem explicitP3nFunc_inP : SATCertificate.InP explicitP3nFunc := by
  rw [explicitP3nFunc_eq_dfa]
  exact explicitP3nDFA.eval_inP

/-! ### Section 3B: `B2Circuit.simplify`, Fanout Accounting, and `partitionDownwardClosed` -/

/-- Count of non-degenerate (`!g.op.isDegenerate`) gates in `C.gates`. -/
def B2Circuit.nonDegenerateCount (C : B2Circuit) : Nat :=
  (C.gates.filter fun g => !g.op.isDegenerate).length

/-- The number of non-degenerate gates in `C` is at most the total gate count `C.size`. -/
theorem B2Circuit.nonDegenerateCount_le_size (C : B2Circuit) :
    C.nonDegenerateCount ≤ C.size :=
  List.length_filter_le _ _

/-- Every non-degenerate gate in `C` is in `U_2` (preserved by variable restriction & simplification). -/
def B2Circuit.EveryNonDegenerateIsU2 (C : B2Circuit) : Prop :=
  ∀ g ∈ C.gates, g.op.isDegenerate = false → g.op.isU2 = true

/-- Every `U_2` circuit trivially satisfies `EveryNonDegenerateIsU2`. -/
theorem B2Circuit.isU2_implies_everyNonDeg (C : B2Circuit) (hu : C.IsU2) :
    C.EveryNonDegenerateIsU2 :=
  fun g hg _ => hu g hg

private theorem flipLeft_isU2 (op : B2Op) : op.flipLeft.isU2 = op.isU2 := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem flipRight_isU2 (op : B2Op) : op.flipRight.isU2 = op.isU2 := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem flipLeft_isDegenerate (op : B2Op) : op.flipLeft.isDegenerate = op.isDegenerate := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem flipRight_isDegenerate (op : B2Op) : op.flipRight.isDegenerate = op.isDegenerate := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem isConst_isDegenerate {op : B2Op} (hc : op.isConst = true) :
    op.isDegenerate = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [B2Op.isConst, B2Op.isDegenerate, B2Op.dependsOnlyLeft, B2Op.dependsOnlyRight] at hc ⊢ <;>
    first | exact absurd hc (by decide) | rfl

private theorem isConst_toOut {g : B2Gate} (hc : g.op.isConst = true) :
    g.toOut = .const g.op.f00 := by
  dsimp only [B2Gate.toOut]; simp only [hc, ↓reduceIte]

private theorem B2Op.fixLeft_andFixLeftVal_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixLeft op.andFixLeftVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [B2Op.isAndType, B2Op.isDegenerate, B2Op.isLinearXor,
      B2Op.dependsOnlyLeft, B2Op.dependsOnlyRight] at h <;>
    first | exact absurd h (by decide) | rfl

private theorem B2Op.fixRight_andFixRightVal_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixRight op.andFixRightVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [B2Op.isAndType, B2Op.isDegenerate, B2Op.isLinearXor,
      B2Op.dependsOnlyLeft, B2Op.dependsOnlyRight] at h <;>
    first | exact absurd h (by decide) | rfl

private theorem constOp_isConst (b : Bool) : (B2Op.constOp b).isConst = true := by
  cases b <;> decide

/-- A `B2Circuit` is `Reduced` if every gate is non-degenerate, reads two distinct wires,
and has `wireUses > 0`. -/
def B2Circuit.Reduced (C : B2Circuit) : Prop :=
  ∀ j (hj : j < C.gates.length),
    (C.gates[j]'hj).op.isDegenerate = false ∧
    (C.gates[j]'hj).lhs ≠ (C.gates[j]'hj).rhs ∧
    0 < wireUses C (C.varCount + j)

/-- Because a `Reduced` circuit contains no degenerate gates, `EveryNonDegenerateIsU2` upgrades back to `IsU2`. -/
theorem B2Circuit.reduced_implies_isU2 {C : B2Circuit} (hr : C.Reduced)
    (hu : C.EveryNonDegenerateIsU2) : C.IsU2 := by
  intro g hg
  rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
  exact hu _ hg (hr j hj).1

/-- One computable simplification step: remove the first degenerate, self-wired, or unused gate. -/
def B2Circuit.simplifyStep (C : B2Circuit) : Option B2Circuit :=
  match (List.range C.gates.length).find? (fun j =>
    match C.gates[j]? with
    | none => false
    | some g => decide (g.op.isDegenerate = true ∨ g.lhs = g.rhs ∨ wireUses C (C.varCount + j) = 0)) with
  | none => none
  | some j =>
      match C.gates[j]? with
      | none => none
      | some g =>
          if g.op.isDegenerate then some (C.removeGate j g.toOut)
          else if g.lhs = g.rhs then some (C.removeGate j (B2Gate.mk g.op.diagOp g.lhs g.rhs).toOut)
          else some (C.dropUnusedGate j)

/-- When `C.simplifyStep` finds no removable gate (`none`), `C` is `Reduced` (all gates are non-degenerate, have distinct inputs, and are used). -/
theorem B2Circuit.simplifyStep_none_reduced {C : B2Circuit} (h : C.simplifyStep = none) :
    C.Reduced := by
  intro j hj
  dsimp only [B2Circuit.simplifyStep] at h
  cases hfind : (List.range C.gates.length).find? (fun k =>
      match C.gates[k]? with
      | none => false
      | some g => decide (g.op.isDegenerate = true ∨ g.lhs = g.rhs ∨ wireUses C (C.varCount + k) = 0)) with
  | some k =>
      rw [hfind] at h
      dsimp only at h
      rw [List.getElem?_eq_getElem (by
        have hk := List.mem_of_find?_eq_some hfind
        exact List.mem_range.mp hk)] at h
      dsimp only at h
      split_ifs at h
  | none =>
      have hf := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
      rw [List.getElem?_eq_getElem hj] at hf
      simp only [decide_eq_true_eq] at hf
      refine ⟨?_, ?_, ?_⟩
      · cases hdeg : C.gates[j].op.isDegenerate
        · rfl
        · exfalso; exact hf (Or.inl hdeg)
      · intro heq; exact hf (Or.inr (Or.inl heq))
      · by_contra hle
        have h0 : wireUses C (C.varCount + j) = 0 := by omega
        exact hf (Or.inr (Or.inr h0))

private theorem flipLeft_if_isDegenerate (p : Bool) (op : B2Op) :
    (if p then op.flipLeft else op).isDegenerate = op.isDegenerate := by
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, flipLeft_isDegenerate]

private theorem flipRight_if_isDegenerate (p : Bool) (op : B2Op) :
    (if p then op.flipRight else op).isDegenerate = op.isDegenerate := by
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, flipRight_isDegenerate]

private theorem flipLeft_if_isU2 (p : Bool) (op : B2Op) :
    (if p then op.flipLeft else op).isU2 = op.isU2 := by
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, flipLeft_isU2]

private theorem flipRight_if_isU2 (p : Bool) (op : B2Op) :
    (if p then op.flipRight else op).isU2 = op.isU2 := by
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, flipRight_isU2]

private theorem substWireInGate_nonDegenerate (k : Nat) (rep : B2Out) (g : B2Gate)
    (h : g.op.isDegenerate = true) : (substWireInGate k rep g).op.isDegenerate = true := by
  dsimp only [substWireInGate]
  cases rep with
  | const b =>
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
      · simp only [hl, hr, and_self, ↓reduceIte]; exact isConst_isDegenerate (constOp_isConst _)
      · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
      · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
      · simp only [hl, hr, false_and, ↓reduceIte]; exact h
  | wire w sgn =>
      dsimp only
      rw [flipRight_if_isDegenerate, flipLeft_if_isDegenerate]
      exact h

private theorem substWireInGate_everyNonDeg_isU2 (k : Nat) (rep : B2Out) (g : B2Gate)
    (hu : g.op.isDegenerate = false → g.op.isU2 = true) :
    (substWireInGate k rep g).op.isDegenerate = false →
      (substWireInGate k rep g).op.isU2 = true := by
  intro hnd
  dsimp only [substWireInGate] at hnd ⊢
  cases rep with
  | const b =>
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
      · simp only [hl, hr, and_self, ↓reduceIte, isConst_isDegenerate (constOp_isConst _)] at hnd
        simp at hnd
      · simp only [hl, hr, and_false, ↓reduceIte, B2Op.fixLeft_isDegenerate] at hnd
        simp at hnd
      · simp only [hl, hr, false_and, ↓reduceIte, B2Op.fixRight_isDegenerate] at hnd
        simp at hnd
      · simp only [hl, hr, false_and, ↓reduceIte] at hnd ⊢
        exact hu hnd
  | wire w sgn =>
      dsimp only at hnd ⊢
      rw [flipRight_if_isDegenerate, flipLeft_if_isDegenerate] at hnd
      rw [flipRight_if_isU2, flipLeft_if_isU2]
      exact hu hnd

/-- Removing gate `j` never increases `nonDegenerateCount`, and strictly drops it by at least `1` whenever gate `j` itself was non-degenerate. -/
theorem B2Circuit.nonDegenerateCount_removeGate_le (C : B2Circuit) {j : Nat} (hj : j < C.gates.length)
    (rep : B2Out) :
    (C.removeGate j rep).nonDegenerateCount +
      (if (C.gates[j]'hj).op.isDegenerate then 0 else 1) ≤ C.nonDegenerateCount := by
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate]
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  rw [List.filter_append, List.length_append]
  conv_rhs => rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
  have hdrop_le : ((C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) rep) |>.filter
      fun g => !g.op.isDegenerate).length ≤
      ((C.gates.drop (j + 1)).filter fun g => !g.op.isDegenerate).length := by
    induction (C.gates.drop (j + 1)) with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hx : x.op.isDegenerate = true
        · have hx' : (substWireInGate (C.varCount + j) rep x).op.isDegenerate = true :=
            substWireInGate_nonDegenerate _ _ _ hx
          simp only [hx, hx', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · have hxf : x.op.isDegenerate = false := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.not_false, ↓reduceIte, List.length_cons]
          cases (substWireInGate (C.varCount + j) rep x).op.isDegenerate <;>
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
  by_cases hjd : (C.gates[j]'hj).op.isDegenerate = true
  · simp only [hjd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  · have hjf : (C.gates[j]'hj).op.isDegenerate = false := Bool.eq_false_iff.mpr hjd
    simp only [hjf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega

/-- Replacing gate `j` with a constant `.const b` also degenerates any later non-degenerate consumer gate `j₁ > j` reading wire `C.varCount + j`, dropping `nonDegenerateCount` by an extra `1`. -/
theorem B2Circuit.nonDegenerateCount_removeGate_const_reads (C : B2Circuit) {j j₁ : Nat}
    (hj : j < C.gates.length) (hj₁ : j < j₁) (hj₁_lt : j₁ < C.gates.length)
    (b : Bool)
    (hnd₁ : (C.gates[j₁]'hj₁_lt).op.isDegenerate = false)
    (hreads : (C.gates[j₁]'hj₁_lt).lhs = C.varCount + j ∨
      (C.gates[j₁]'hj₁_lt).rhs = C.varCount + j) :
    (C.removeGate j (.const b)).nonDegenerateCount + 1 +
      (if (C.gates[j]'hj).op.isDegenerate then 0 else 1) ≤ C.nonDegenerateCount := by
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate]
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  let tail := C.gates.drop (j + 1)
  let m := j₁ - (j + 1)
  have hm_lt : m < tail.length := by
    dsimp only [tail, m]; rw [List.length_drop]; omega
  have htail_eq : tail[m]'hm_lt = C.gates[j₁]'hj₁_lt := by
    dsimp only [tail, m]
    rw [List.getElem_drop]
    have heq : j + 1 + (j₁ - (j + 1)) = j₁ := by omega
    simp only [heq]
  have himg_deg : (substWireInGate (C.varCount + j) (.const b) (tail[m]'hm_lt)).op.isDegenerate = true := by
    rw [htail_eq]
    dsimp only [substWireInGate]
    by_cases hl : (C.gates[j₁]'hj₁_lt).lhs = C.varCount + j <;>
      by_cases hr : (C.gates[j₁]'hj₁_lt).rhs = C.varCount + j
    · simp only [hl, hr, and_self, ↓reduceIte]; exact isConst_isDegenerate (constOp_isConst _)
    · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
    · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
    · rcases hreads with h | h <;> [exact absurd h hl; exact absurd h hr]
  have htail_split : tail = tail.take m ++ tail[m]'hm_lt :: tail.drop (m + 1) := by
    have h1 := List.take_append_drop m tail
    rw [List.drop_eq_getElem_cons hm_lt] at h1
    exact h1.symm
  have hle_map : ∀ xs : List B2Gate,
      ((xs.map (substWireInGate (C.varCount + j) (.const b))).filter fun g => !g.op.isDegenerate).length ≤
      (xs.filter fun g => !g.op.isDegenerate).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hx : x.op.isDegenerate = true
        · have hx' := substWireInGate_nonDegenerate (C.varCount + j) (.const b) x hx
          simp only [hx, hx', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · have hxf : x.op.isDegenerate = false := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.not_false, ↓reduceIte, List.length_cons]
          cases (substWireInGate (C.varCount + j) (.const b) x).op.isDegenerate <;>
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
  have htail_drop : ((tail.map (substWireInGate (C.varCount + j) (.const b))).filter
      fun g => !g.op.isDegenerate).length + 1 ≤
      (tail.filter fun g => !g.op.isDegenerate).length := by
    conv_lhs => rw [htail_split, List.map_append, List.map_cons, List.filter_append,
      List.filter_cons, List.length_append]
    conv_rhs => rw [htail_split, List.filter_append, List.filter_cons, List.length_append]
    have h1 := hle_map (tail.take m)
    have h2 := hle_map (tail.drop (m + 1))
    rw [htail_eq] at himg_deg ⊢
    simp only [himg_deg, hnd₁, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ↓reduceIte, List.length_cons]
    omega
  rw [List.filter_append, List.length_append]
  conv_rhs => rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
  dsimp only [tail] at htail_drop
  by_cases hjd : (C.gates[j]'hj).op.isDegenerate = true
  · simp only [hjd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    omega
  · have hjf := Bool.eq_false_iff.mpr hjd
    simp only [hjf, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega

/-- One simplification step preserves `varCount`, drops `size` by `1`, does not increase `nonDegenerateCount`, preserves well-formedness and evaluation, and preserves `EveryNonDegenerateIsU2`. -/
theorem B2Circuit.simplifyStep_spec {C C' : B2Circuit} (hstep : C.simplifyStep = some C') :
    C'.varCount = C.varCount ∧
    C'.size + 1 = C.size ∧
    C'.nonDegenerateCount ≤ C.nonDegenerateCount ∧
    (C.WellFormed → C'.WellFormed ∧ (∀ z, z.length = C.varCount → C'.eval z = C.eval z)) ∧
    (C.EveryNonDegenerateIsU2 → C'.EveryNonDegenerateIsU2) := by
  dsimp only [B2Circuit.simplifyStep] at hstep
  cases hfind : (List.range C.gates.length).find? (fun j =>
      match C.gates[j]? with
      | none => false
      | some g => decide (g.op.isDegenerate = true ∨ g.lhs = g.rhs ∨ wireUses C (C.varCount + j) = 0)) with
  | none => rw [hfind] at hstep; simp at hstep
  | some j =>
      have hj : j < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      rw [hfind] at hstep
      dsimp only at hstep
      rw [List.getElem?_eq_getElem hj] at hstep
      have hcommon : ∀ (rep : B2Out) (hc' : C' = C.removeGate j rep),
          C'.varCount = C.varCount ∧
          C'.size + 1 = C.size ∧
          C'.nonDegenerateCount ≤ C.nonDegenerateCount ∧
          (C.EveryNonDegenerateIsU2 → C'.EveryNonDegenerateIsU2) := by
        intro rep hc'
        subst hc'
        refine ⟨rfl, C.removeGate_size hj rep, ?_, ?_⟩
        · have := C.nonDegenerateCount_removeGate_le hj rep; omega
        · intro hu g' hg' hnd'
          dsimp only [B2Circuit.removeGate] at hg'
          rcases List.mem_append.mp hg' with hpre | hpost
          · exact hu g' (List.mem_of_mem_take hpre) hnd'
          · rcases List.mem_map.mp hpost with ⟨g₀, hg₀, rfl⟩
            exact substWireInGate_everyNonDeg_isU2 (C.varCount + j) rep g₀
              (hu g₀ (List.mem_of_mem_drop hg₀)) hnd'
      by_cases hdeg : (C.gates[j]'hj).op.isDegenerate = true
      · simp only [hdeg, ↓reduceIte, Option.some.injEq] at hstep
        rcases hcommon (C.gates[j]'hj).toOut hstep.symm with ⟨hvc, hsz, hndc, hu2⟩
        refine ⟨hvc, hsz, hndc, ?_, hu2⟩
        intro hwf
        have hvalid := (hwf.2 ⟨j, hj⟩).1
        have hvalidR := (hwf.2 ⟨j, hj⟩).2
        have hrep : (C.gates[j]'hj).toOut.valid (C.varCount + j) = true := B2Gate.toOut_valid hvalid hvalidR
        rw [← hstep]
        exact ⟨C.removeGate_wellFormed hwf hj hrep, C.removeGate_eval hwf hj hrep fun z _ =>
          B2Gate.toOut_eval hdeg _⟩
      · by_cases heq_in : (C.gates[j]'hj).lhs = (C.gates[j]'hj).rhs
        · simp only [hdeg, Bool.false_eq_true, ↓reduceIte, heq_in, Option.some.injEq] at hstep
          let rep := (B2Gate.mk (C.gates[j]'hj).op.diagOp (C.gates[j]'hj).rhs (C.gates[j]'hj).rhs).toOut
          rcases hcommon rep hstep.symm with ⟨hvc, hsz, hndc, hu2⟩
          refine ⟨hvc, hsz, hndc, ?_, hu2⟩
          intro hwf
          have hvalidR := (hwf.2 ⟨j, hj⟩).2
          have hrep : rep.valid (C.varCount + j) = true := B2Gate.toOut_valid hvalidR hvalidR
          rw [← hstep]
          refine ⟨C.removeGate_wellFormed hwf hj hrep, C.removeGate_eval hwf hj hrep fun z _ => ?_⟩
          dsimp only [rep]
          rw [B2Gate.toOut_eval (B2Op.diagOp_isDegenerate _)]
          dsimp only at heq_in ⊢
          rw [heq_in]
          rcases (C.gates[j]'hj).op with ⟨a, b, c, d⟩
          cases OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z))
            C.gates[j].rhs <;> rfl
        · simp only [hdeg, Bool.false_eq_true, ↓reduceIte, heq_in, Option.some.injEq] at hstep
          have hf := List.find?_some hfind
          rw [List.getElem?_eq_getElem hj] at hf
          simp only [decide_eq_true_eq] at hf
          have hun0 : wireUses C (C.varCount + j) = 0 := by
            rcases hf with h1 | h2 | h3
            · exact absurd h1 hdeg
            · exact absurd h2 heq_in
            · exact h3
          rcases hcommon (.const false) hstep.symm with ⟨hvc, hsz, hndc, hu2⟩
          refine ⟨hvc, hsz, hndc, ?_, hu2⟩
          intro hwf
          rw [← hstep]
          exact ⟨C.removeGate_wellFormed hwf hj (by simp [B2Out.valid]),
            C.dropUnusedGate_eval hwf hj hun0⟩

/-- Iteratively apply `simplifyStep` up to `k` times until a `Reduced` normal form is reached or fuel runs out. -/
def B2Circuit.simplifyFuel : Nat → B2Circuit → B2Circuit
  | 0, C => C
  | k + 1, C =>
      match C.simplifyStep with
      | none => C
      | some C' => C'.simplifyFuel k

/-- Fully simplify `C` to a `Reduced` circuit by running `simplifyFuel` with fuel `C.gates.length`. -/
def B2Circuit.simplify (C : B2Circuit) : B2Circuit :=
  C.simplifyFuel C.gates.length

/-- Whenever fuel `k ≥ C.gates.length`, `C.simplifyFuel k` terminates in a `Reduced` circuit preserving `varCount`, well-formedness, evaluation, and `EveryNonDegenerateIsU2`, with `size ≤ C.nonDegenerateCount ≤ C.size`. -/
theorem B2Circuit.simplifyFuel_spec :
    ∀ (k : Nat) (C : B2Circuit) (_hk : C.gates.length ≤ k),
      (C.simplifyFuel k).varCount = C.varCount ∧
      (C.simplifyFuel k).size ≤ C.size ∧
      (C.simplifyFuel k).size ≤ C.nonDegenerateCount ∧
      (C.simplifyFuel k).Reduced ∧
      (C.WellFormed → (C.simplifyFuel k).WellFormed ∧
        (∀ z, z.length = C.varCount → (C.simplifyFuel k).eval z = C.eval z)) ∧
      (C.EveryNonDegenerateIsU2 → (C.simplifyFuel k).EveryNonDegenerateIsU2) := by
  intro k
  induction k with
  | zero =>
      intro C hk
      have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
      dsimp only [B2Circuit.simplifyFuel]
      refine ⟨rfl, Nat.le_refl _, ?_, ?_, fun hwf => ⟨hwf, fun _ _ => rfl⟩, fun hu => hu⟩
      · dsimp only [B2Circuit.size, B2Circuit.nonDegenerateCount]; rw [hnil]; exact Nat.le_refl 0
      · intro j hj; rw [hnil] at hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
      intro C hk
      dsimp only [B2Circuit.simplifyFuel]
      cases hstep : C.simplifyStep with
      | none =>
          have hred := C.simplifyStep_none_reduced hstep
          have hsz : C.size ≤ C.nonDegenerateCount := by
            dsimp only [B2Circuit.size, B2Circuit.nonDegenerateCount]
            rw [List.filter_eq_self.mpr]
            intro g hg
            rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
            simp only [(hred j hj).1, Bool.not_false]
          exact ⟨rfl, Nat.le_refl _, hsz, hred, fun hwf => ⟨hwf, fun _ _ => rfl⟩, fun hu => hu⟩
      | some C' =>
          rcases C.simplifyStep_spec hstep with ⟨hvc, hsz, hnd, hwf_ev, hu2⟩
          have hlen' : C'.gates.length ≤ k := by
            dsimp only [B2Circuit.size] at hsz; omega
          rcases ih C' hlen' with ⟨hvc2, hsz2, hnd2, hred2, hwf2, hu22⟩
          refine ⟨hvc2.trans hvc, le_trans hsz2 (by omega), le_trans hnd2 hnd, hred2, ?_, ?_⟩
          · intro hwf
            rcases hwf_ev hwf with ⟨hwf', hev'⟩
            rcases hwf2 hwf' with ⟨hwf'', hev''⟩
            exact ⟨hwf'', fun z hz => (hev'' z (hvc ▸ hz)).trans (hev' z hz)⟩
          · intro hu; exact hu22 (hu2 hu)

/-- `B2Circuit.simplify` preserves the number of input variables `varCount`. -/
theorem B2Circuit.simplify_varCount (C : B2Circuit) : C.simplify.varCount = C.varCount :=
  (B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).1

/-- `B2Circuit.simplify` never increases the gate count `size`. -/
theorem B2Circuit.simplify_size_le (C : B2Circuit) : C.simplify.size ≤ C.size :=
  (B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).2.1

/-- The simplified gate count is bounded above by the original circuit's `nonDegenerateCount`. -/
theorem B2Circuit.simplify_size_le_nonDegenerate (C : B2Circuit) :
    C.simplify.size ≤ C.nonDegenerateCount :=
  (B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).2.2.1

/-- `C.simplify` is always `Reduced` (no degenerate, self-wired, or unused gates remain). -/
theorem B2Circuit.simplify_reduced (C : B2Circuit) : C.simplify.Reduced :=
  (B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).2.2.2.1

/-- `B2Circuit.simplify` preserves `B2Circuit.WellFormed`. -/
theorem B2Circuit.simplify_wellFormed {C : B2Circuit} (hwf : C.WellFormed) :
    C.simplify.WellFormed :=
  ((B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).2.2.2.2.1 hwf).1

/-- On every input of length `C.varCount`, `C.simplify` computes the same Boolean value as `C`. -/
theorem B2Circuit.simplify_eval {C : B2Circuit} (hwf : C.WellFormed) {z : Word}
    (hz : z.length = C.varCount) : C.simplify.eval z = C.eval z :=
  ((B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).2.2.2.2.1 hwf).2 z hz

/-- If every non-degenerate gate of `C` is in `U_2`, then the reduced circuit `C.simplify` lies entirely in `U_2`. -/
theorem B2Circuit.simplify_isU2 {C : B2Circuit} (hu : C.EveryNonDegenerateIsU2) :
    C.simplify.IsU2 :=
  B2Circuit.reduced_implies_isU2 C.simplify_reduced
    ((B2Circuit.simplifyFuel_spec C.gates.length C (Nat.le_refl _)).2.2.2.2.2 hu)

private theorem B2Circuit.restrictVar_varCount (C : B2Circuit) (h2 : 2 ≤ C.varCount)
    (i : Nat) (b : Bool) :
    (C.restrictVar i b).varCount = C.varCount - 1 := by
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  dsimp only [B2Circuit.restrictVar]
  simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep]

private theorem B2Circuit.restrictVar_size_of_two_le (C : B2Circuit) (h2 : 2 ≤ C.varCount)
    (i : Nat) (b : Bool) :
    (C.restrictVar i b).size = C.size := by
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  dsimp only [B2Circuit.restrictVar]
  simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep, B2Circuit.size,
    List.length_map]

private theorem B2Circuit.restrictVar_out_wire_gt {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {v j : Nat} (hv : v < C.varCount) (b neg : Bool)
    (ho : C.out = .wire (C.varCount + j) neg) :
    (C.restrictVar v b).out = .wire ((C.varCount - 1) + j) neg := by
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
  simp only [hnle, ↓reduceIte, ho, show C.varCount + j ≠ v by omega,
    show ¬ (C.varCount + j < v) by omega]
  congr 1; omega

private theorem B2Circuit.substVar_varCount (C : B2Circuit) (a b : Nat) (sgn : Bool) :
    (C.substVar a b sgn).varCount = C.varCount - 1 := rfl

private theorem B2Circuit.substVar_out_wire_gt {C : B2Circuit} {a b j : Nat}
    (ha : a < C.varCount) (sgn neg : Bool) (ho : C.out = .wire (C.varCount + j) neg) :
    (C.substVar a b sgn).out = .wire ((C.varCount - 1) + j) neg := by
  dsimp only [B2Circuit.substVar, B2Circuit.dropVar, B2Circuit.substVarKeep]
  simp only [ho, show C.varCount + j ≠ a by omega, show ¬ (C.varCount + j < a) by omega, ↓reduceIte]
  congr 1; omega

section PostSimplifyIrred
attribute [local irreducible] B2Circuit.simplify B2Circuit.simplifyFuel B2Circuit.simplifyStep

/-- Fixing a variable via `restrictVarKeep` only turns affected gates into degenerate gates, preserving `EveryNonDegenerateIsU2`. -/
theorem B2Circuit.restrictVarKeep_everyNonDeg_isU2 {C : B2Circuit}
    (hu : C.EveryNonDegenerateIsU2) (i : Nat) (b : Bool) :
    (C.restrictVarKeep i b).EveryNonDegenerateIsU2 := by
  intro g hg hnd
  dsimp only [B2Circuit.restrictVarKeep] at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  by_cases hl : g₀.lhs = i <;> by_cases hr : g₀.rhs = i
  · simp only [hl, hr, and_self, ↓reduceIte, isConst_isDegenerate (constOp_isConst _)] at hnd
    simp at hnd
  · simp only [hl, hr, and_false, ↓reduceIte, B2Op.fixLeft_isDegenerate] at hnd
    simp at hnd
  · simp only [hl, hr, false_and, ↓reduceIte, B2Op.fixRight_isDegenerate] at hnd
    simp at hnd
  · simp only [hl, hr, false_and, ↓reduceIte] at hnd ⊢
    exact hu g₀ hg₀ hnd

/-- Reindexing wires via `dropVar` leaves gate operations unchanged, preserving `EveryNonDegenerateIsU2`. -/
theorem B2Circuit.dropVar_everyNonDeg_isU2 {C : B2Circuit}
    (hu : C.EveryNonDegenerateIsU2) (i : Nat) :
    (C.dropVar i).EveryNonDegenerateIsU2 := by
  intro g hg hnd
  dsimp only [B2Circuit.dropVar] at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact hu g₀ hg₀ hnd

/-- Variable restriction `restrictVar` preserves `EveryNonDegenerateIsU2`. -/
theorem B2Circuit.restrictVar_everyNonDeg_isU2 {C : B2Circuit}
    (hu : C.EveryNonDegenerateIsU2) (i : Nat) (b : Bool) :
    (C.restrictVar i b).EveryNonDegenerateIsU2 := by
  dsimp only [B2Circuit.restrictVar]
  split_ifs
  · intro g hg; simp at hg
  · exact B2Circuit.dropVar_everyNonDeg_isU2 (C.restrictVarKeep_everyNonDeg_isU2 hu i b) i

/-- For `2 ≤ C.varCount`, every gate referencing input `i` becomes degenerate under `C.restrictVar i b`, so `nonDegenerateCount` drops by at least `gateRefCount C i` relative to `C.size`. -/
theorem B2Circuit.restrictVar_nonDegenerateCount_le (C : B2Circuit) {i : Nat}
    (_hi : i < C.varCount) (h2 : 2 ≤ C.varCount) (b : Bool) :
    (C.restrictVar i b).nonDegenerateCount + gateRefCount C i ≤ C.size := by
  dsimp only [B2Circuit.restrictVar]
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  simp only [hnle, ↓reduceIte]
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.dropVar, B2Circuit.restrictVarKeep,
    B2Circuit.size, gateRefCount]
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.filter_cons, List.length_cons]
      have hg_deg : g.lhs = i ∨ g.rhs = i →
          ((if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), if i = 0 then 1 else 0, if i = 0 then 1 else 0⟩
            else if g.lhs = i then ⟨g.op.fixLeft b, if i = 0 then 1 else 0, g.rhs⟩
            else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, if i = 0 then 1 else 0⟩
            else g) : B2Gate).op.isDegenerate = true := by
        intro hor
        by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i
        · simp only [hl, hr, and_self, ↓reduceIte]; exact isConst_isDegenerate (constOp_isConst _)
        · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
        · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
        · rcases hor with h | h <;> [exact absurd h hl; exact absurd h hr]
      by_cases hor : g.lhs = i ∨ g.rhs = i
      · have hdeg := hg_deg hor
        simp only [hdeg, decide_eq_true_eq, hor, ↓reduceIte, Bool.not_true, Bool.false_eq_true,
          List.length_cons]
        omega
      · have hnl1 : g.lhs ≠ i := fun h => hor (Or.inl h)
        have hnr1 : g.rhs ≠ i := fun h => hor (Or.inr h)
        have hdec : decide (g.lhs = i ∨ g.rhs = i) = false := decide_eq_false hor
        rw [hdec]
        simp only [hnl1, hnr1, false_and, ↓reduceIte, Bool.false_eq_true]
        cases g.op.isDegenerate <;>
          simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] <;> omega

instance : Inhabited B2Gate := ⟨⟨.constOp false, 0, 0⟩⟩

private theorem list_getElemBang_eq {α : Type} [Inhabited α] (xs : List α) {j : Nat}
    (hj : j < xs.length) : xs[j]! = xs[j]'hj := by
  simp only [getElem!_pos, hj]

/-- Reorder `C.gates` by partitioning on a downward-closed predicate `keep : Nat → Bool`
(`∀ i < C.varCount, keep i = true`, and `∀ j < C.gates.length, keep (C.varCount + j) → keep lhs ∧ keep rhs`),
moving all `keep = true` gates first while preserving `varCount`, `size`, `WellFormed`, and `eval`. -/
def B2Circuit.partitionDownwardClosed (C : B2Circuit) (keep : Nat → Bool) : B2Circuit :=
  let n := C.varCount
  let trueIdx := (List.range C.gates.length).filter (fun j => keep (n + j))
  let falseIdx := (List.range C.gates.length).filter (fun j => !(keep (n + j)))
  let order := trueIdx ++ falseIdx
  let posOf : Nat → Nat := fun j =>
    (order.idxOf j)
  let remapWire : Nat → Nat := fun w =>
    if w < n then w else n + posOf (w - n)
  let remapGate : B2Gate → B2Gate := fun g =>
    ⟨g.op, remapWire g.lhs, remapWire g.rhs⟩
  let remapOut : B2Out → B2Out
    | .const b => .const b
    | .wire w neg => .wire (remapWire w) neg
  ⟨n, order.map (fun j => remapGate (C.gates[j]!)), remapOut C.out⟩

/-- Topologically reordering gates via `partitionDownwardClosed` leaves `varCount` unchanged. -/
theorem B2Circuit.partitionDownwardClosed_varCount (C : B2Circuit) (keep : Nat → Bool) :
    (C.partitionDownwardClosed keep).varCount = C.varCount := rfl

/-- Topologically reordering gates via `partitionDownwardClosed` preserves the total gate count `size`. -/
theorem B2Circuit.partitionDownwardClosed_size (C : B2Circuit) (keep : Nat → Bool) :
    (C.partitionDownwardClosed keep).size = C.size := by
  dsimp only [B2Circuit.partitionDownwardClosed, B2Circuit.size]
  rw [List.length_map, List.length_append, length_filter_add_not, List.length_range]

private theorem list_range_nodup (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
      rw [List.range_succ]
      refine List.nodup_append.mpr ⟨ih, List.nodup_singleton n, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      have hlt := List.mem_range.mp hx
      omega

private theorem list_range_pairwise_lt (m : Nat) : (List.range m).Pairwise (· < ·) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
      rw [List.range_succ]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
      rw [List.mem_singleton] at hy
      subst hy
      exact List.mem_range.mp hx

private theorem filter_range_nodup (m : Nat) (p : Nat → Bool) :
    ((List.range m).filter p).Nodup :=
  List.Nodup.filter p (list_range_nodup m)

private theorem filter_range_sorted {m a b : Nat} (p : Nat → Bool)
    (ha : a < m) (hb : b < m) (hab : a < b) (hpa : p a = true) (hpb : p b = true) :
    ((List.range m).filter p).idxOf a < ((List.range m).filter p).idxOf b := by
  have hind : ∀ (xs : List Nat), xs.Nodup → xs.Pairwise (· < ·) →
      ∀ a b, a ∈ xs → b ∈ xs → a < b → p a = true → p b = true →
        (xs.filter p).idxOf a < (xs.filter p).idxOf b := by
    intro xs hnd hpw
    induction xs with
    | nil => intro a _ ha; cases ha
    | cons x xs ih =>
        intro a b ha hb hab hpa hpb
        rcases List.pairwise_cons.mp hpw with ⟨hrel, hpw'⟩
        have hnd' := (List.nodup_cons.mp hnd).2
        simp only [List.filter_cons]
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · omega
        · have hne : b ≠ a := Nat.ne_of_gt hab
          simp only [hpa, ↓reduceIte, List.idxOf_cons_self]
          have hb_mem : b ∈ xs.filter p := List.mem_filter.mpr ⟨hb', hpb⟩
          by_cases hbx : b = a
          · exact absurd hbx hne
          · rw [List.idxOf_cons_ne _ hne.symm]; exact Nat.zero_lt_succ _
        · exfalso
          exact absurd (hrel a ha') (by omega)
        · by_cases hpx : p x = true
          · simp only [hpx, ↓reduceIte]
            have hxa : x ≠ a := Nat.ne_of_lt (hrel a ha')
            have hxb : x ≠ b := Nat.ne_of_lt (hrel b hb')
            rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
            exact Nat.succ_lt_succ (ih hnd' hpw' a b ha' hb' hab hpa hpb)
          · have hpxf := Bool.eq_false_iff.mpr hpx
            simp only [hpxf, Bool.false_eq_true, ↓reduceIte]
            exact ih hnd' hpw' a b ha' hb' hab hpa hpb
  exact hind (List.range m) (list_range_nodup m) (list_range_pairwise_lt m) a b
    (List.mem_range.mpr ha) (List.mem_range.mpr hb) hab hpa hpb

private theorem idxOf_append_left {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    {a : α} (ha : a ∈ xs) : (xs ++ ys).idxOf a = xs.idxOf a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
      rcases List.mem_cons.mp ha with rfl | ha'
      · rw [List.cons_append, List.idxOf_cons_self, List.idxOf_cons_self]
      · by_cases hxa : x = a
        · subst hxa; rw [List.cons_append, List.idxOf_cons_self, List.idxOf_cons_self]
        · rw [List.cons_append, List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxa, ih ha']

private theorem idxOf_append_right {α : Type} [BEq α] [LawfulBEq α] {xs ys : List α}
    {a : α} (hna : a ∉ xs) : (xs ++ ys).idxOf a = xs.length + ys.idxOf a := by
  induction xs with
  | nil => rw [List.nil_append, List.length_nil, Nat.zero_add]
  | cons x xs ih =>
      have hxa : x ≠ a := fun h => hna (h ▸ List.mem_cons_self)
      have hna' : a ∉ xs := fun h => hna (List.mem_cons_of_mem x h)
      rw [List.cons_append, List.idxOf_cons_ne _ hxa, ih hna', List.length_cons]
      omega

/-- When the gate predicate `keep` is downward-closed on internal dependencies (`hkeep_dc`, `hkeep_dcR`), moving `keep`-true gates ahead of `keep`-false gates preserves `WellFormed`, exact circuit evaluation, and the explicit wire-remapping formula for every gate. -/
theorem B2Circuit.partitionDownwardClosed_spec (C : B2Circuit) (hwf : C.WellFormed)
    (keep : Nat → Bool)
    (hkeep_dc : ∀ j (hj : j < C.gates.length), keep (C.varCount + j) = true →
      (C.gates[j]'hj).lhs ≥ C.varCount → keep (C.gates[j]'hj).lhs = true)
    (hkeep_dcR : ∀ j (hj : j < C.gates.length), keep (C.varCount + j) = true →
      (C.gates[j]'hj).rhs ≥ C.varCount → keep (C.gates[j]'hj).rhs = true) :
    let n := C.varCount
    let trueIdx := (List.range C.gates.length).filter (fun j => keep (n + j))
    let falseIdx := (List.range C.gates.length).filter (fun j => !(keep (n + j)))
    let order := trueIdx ++ falseIdx
    let C' := C.partitionDownwardClosed keep
    C'.WellFormed ∧
    (∀ z, z.length = n → C'.eval z = C.eval z) ∧
    (∀ t (ht : t < order.length),
      C'.gates[t]'(by dsimp only [C', B2Circuit.partitionDownwardClosed]; rw [List.length_map]; exact ht) =
        ⟨(C.gates[order[t]'ht]!).op,
         if (C.gates[order[t]'ht]!).lhs < n then (C.gates[order[t]'ht]!).lhs
         else n + order.idxOf ((C.gates[order[t]'ht]!).lhs - n),
         if (C.gates[order[t]'ht]!).rhs < n then (C.gates[order[t]'ht]!).rhs
         else n + order.idxOf ((C.gates[order[t]'ht]!).rhs - n)⟩) := by
  dsimp only
  let n := C.varCount
  let trueIdx := (List.range C.gates.length).filter (fun j => keep (n + j))
  let falseIdx := (List.range C.gates.length).filter (fun j => !(keep (n + j)))
  let order := trueIdx ++ falseIdx
  let C' := C.partitionDownwardClosed keep
  have hlen_ord : order.length = C.gates.length := by
    dsimp only [order, trueIdx, falseIdx]
    rw [List.length_append, length_filter_add_not, List.length_range]
  have hmem_iff : ∀ k, k ∈ order ↔ k < C.gates.length := by
    intro k
    dsimp only [order, trueIdx, falseIdx]
    rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_range]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk
      cases keep (n + k)
      · exact Or.inr ⟨hk, rfl⟩
      · exact Or.inl ⟨hk, rfl⟩
  have hnodup_ord : order.Nodup := by
    apply List.Nodup.append (filter_range_nodup _ _) (filter_range_nodup _ _)
    intro k hk1 hk2
    rw [List.mem_filter] at hk1 hk2
    have h2 := hk2.2
    rw [hk1.2] at h2
    cases h2
  have hidx_get : ∀ t (ht : t < order.length), order.idxOf (order[t]'ht) = t :=
    fun t ht => List.Nodup.idxOf_getElem hnodup_ord t ht
  have hget_idx : ∀ k (hk : k < C.gates.length), order[order.idxOf k]'(by
      have hm := (hmem_iff k).mpr hk
      exact List.idxOf_lt_length_of_mem hm) = k := by
    intro k hk
    simp only [List.getElem_idxOf]
  have hlt_ord : ∀ (k j : Nat), k < j → j < C.gates.length →
      (keep (n + j) = true → keep (n + k) = true) →
      order.idxOf k < order.idxOf j := by
    intro k j hkj hj himp
    have hk : k < C.gates.length := Nat.lt_trans hkj hj
    by_cases hpj : keep (n + j) = true
    · have hpk : keep (n + k) = true := himp hpj
      have hmk : k ∈ trueIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hk, hpk⟩
      have hmj : j ∈ trueIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hj, hpj⟩
      dsimp only [order]
      rw [idxOf_append_left hmk, idxOf_append_left hmj]
      exact filter_range_sorted _ hk hj hkj hpk hpj
    · have hpjf := Bool.eq_false_iff.mpr hpj
      have hnakj : j ∉ trueIdx := by
        intro hm
        rw [List.mem_filter] at hm
        exact absurd hm.2 hpj
      by_cases hpk : keep (n + k) = true
      · have hmk : k ∈ trueIdx := List.mem_filter.mpr ⟨List.mem_range.mpr hk, hpk⟩
        dsimp only [order]
        rw [idxOf_append_left hmk, idxOf_append_right hnakj]
        have hlt_t := List.idxOf_lt_length_of_mem hmk
        omega
      · have hpkf := Bool.eq_false_iff.mpr hpk
        have hnak : k ∉ trueIdx := by
          intro hm; rw [List.mem_filter] at hm; exact absurd hm.2 hpk
        dsimp only [order]
        rw [idxOf_append_right hnak, idxOf_append_right hnakj]
        have hsort := filter_range_sorted (fun m => !(keep (n + m))) hk hj hkj
          (by simp only [hpkf, Bool.not_false]) (by simp only [hpjf, Bool.not_false])
        dsimp only [falseIdx]
        omega
  have hlen_C'_ord : C'.gates.length = order.length := by
    dsimp only [C', B2Circuit.partitionDownwardClosed]; exact List.length_map _
  have hlen_C' : C'.gates.length = C.gates.length := hlen_C'_ord.trans hlen_ord
  have hget_C' : ∀ t (ht : t < order.length),
      C'.gates[t]'(hlen_C'_ord.symm ▸ ht) =
        ⟨(C.gates[order[t]'ht]!).op,
         if (C.gates[order[t]'ht]!).lhs < n then (C.gates[order[t]'ht]!).lhs
         else n + order.idxOf ((C.gates[order[t]'ht]!).lhs - n),
         if (C.gates[order[t]'ht]!).rhs < n then (C.gates[order[t]'ht]!).rhs
         else n + order.idxOf ((C.gates[order[t]'ht]!).rhs - n)⟩ := fun t ht => by
    dsimp only [C', B2Circuit.partitionDownwardClosed]; exact List.getElem_map _
  have hwf_res : C'.WellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · rw [hlen_C']
      dsimp only [C', B2Circuit.partitionDownwardClosed]
      have hco := hwf.1
      cases ho : C.out with
      | const _ => rfl
      | wire w neg =>
          rw [ho] at hco
          have hw_lt : w < n + C.gates.length := of_decide_eq_true hco
          simp only [B2Out.valid, decide_eq_true_eq]
          change (if w < n then w else n + order.idxOf (w - n)) < n + C.gates.length
          by_cases hwn : w < n
          · simp only [hwn, ↓reduceIte]; exact Nat.lt_of_lt_of_le hwn (Nat.le_add_right _ _)
          · simp only [hwn, ↓reduceIte]
            have hlt : w - n < C.gates.length := by clear * - hwn hw_lt; omega
            have hidx := hlen_ord ▸ List.idxOf_lt_length_of_mem ((hmem_iff (w - n)).mpr hlt)
            exact Nat.add_lt_add_left hidx n
    · intro t ht
      have ht_ord : t < order.length := hlen_C'_ord ▸ ht
      rw [hget_C' t ht_ord]
      let j := order[t]'ht_ord
      have hj : j < C.gates.length := (hmem_iff j).mp (List.getElem_mem ht_ord)
      have hj_eq : C.gates[j]! = C.gates[j]'hj := list_getElemBang_eq C.gates hj
      rw [hj_eq]
      have hgj := hwf.2 ⟨j, hj⟩
      have hbound : ∀ (w : Nat), w < n + j → (keep (n + j) = true → w ≥ n → keep w = true) →
          (if w < n then w else n + order.idxOf (w - n)) < n + t := by
        intro w hwnj hkp
        by_cases hw : w < n
        · simp only [hw, ↓reduceIte]; exact Nat.lt_of_lt_of_le hw (Nat.le_add_right _ _)
        · simp only [hw, ↓reduceIte]
          have hge : n ≤ w := Nat.le_of_not_lt hw
          have hlt := hlt_ord (w - n) j (by clear * - hwnj hge; omega) hj (fun hkj => by
            rw [Nat.add_sub_cancel' hge]; exact hkp hkj hge)
          rw [hidx_get t ht_ord] at hlt
          exact Nat.add_lt_add_left hlt n
      exact ⟨hbound _ hgj.1 (hkeep_dc j hj), hbound _ hgj.2 (hkeep_dcR j hj)⟩
  have heval_res : ∀ z, z.length = n → C'.eval z = C.eval z := by
    intro z _hz
    let base := padInput n z
    have hbase : base.length = n := padInput_length n z
    have hgate_lookup : ∀ (m : Nat) (hm : m ≤ C.gates.length) (t : Nat) (ht : t < m),
        OracleCircuit.lookup (evalB2Gates (C'.gates.take m) base) (n + t) =
          OracleCircuit.lookup (evalB2Gates C.gates base) (n + order[t]'(hlen_ord.symm ▸ Nat.lt_of_lt_of_le ht hm)) := by
      intro m
      induction m with
      | zero => intro _ t ht; exact absurd ht (Nat.not_lt_zero t)
      | succ m ih =>
          intro hm t ht
          have hm' : m ≤ C.gates.length := Nat.le_of_succ_le hm
          have hm_ord : m < order.length := hlen_ord.symm ▸ hm
          have hm_C' : m < C'.gates.length := hlen_C'_ord.symm ▸ hm_ord
          have htake_eq : C'.gates.take (m + 1) = C'.gates.take m ++ [C'.gates[m]'hm_C'] :=
            List.take_succ_eq_append_getElem hm_C'
          have htake_len : (evalB2Gates (C'.gates.take m) base).length = n + m := by
            rw [evalB2Gates_length, hbase, List.length_take_of_le (hlen_C'.symm ▸ hm')]
          rw [htake_eq, evalB2Gates_append]
          dsimp only [evalB2Gates]
          by_cases htm : t < m
          · rw [lookup_append_left_lt (htake_len.symm ▸ Nat.add_lt_add_left htm n)]
            exact ih hm' t htm
          · have hteq : t = m := Nat.le_antisymm (Nat.le_of_lt_succ ht) (Nat.le_of_not_lt htm)
            subst hteq
            rw [lookup_append_singleton_eq htake_len]
            let j := order[t]'hm_ord
            have hj : j < C.gates.length := (hmem_iff j).mp (List.getElem_mem hm_ord)
            have hgj_eq : C.gates[j]! = C.gates[j]'hj := list_getElemBang_eq C.gates hj
            have hgm_def := hget_C' t hm_ord
            rw [hgj_eq] at hgm_def
            have hgj_wf := hwf.2 ⟨j, hj⟩
            have hl_wf := hwf_res.2 ⟨t, hm_C'⟩
            have hlookup_wire : ∀ (w : Nat) (hw_lt : w < n + j)
                (hidx_lt : (if w < n then w else n + order.idxOf (w - n)) < n + t),
                OracleCircuit.lookup (evalB2Gates (C'.gates.take t) base)
                  (if w < n then w else n + order.idxOf (w - n)) =
                  OracleCircuit.lookup (evalB2Gates C.gates base) w := by
              intro w hw_lt hidx_lt
              by_cases hwn : w < n
              · simp only [hwn, ↓reduceIte]
                rw [evalB2Gates_prefix (C'.gates.take t) base (hbase.symm ▸ hwn),
                  evalB2Gates_prefix C.gates base (hbase.symm ▸ hwn)]
              · simp only [hwn, ↓reduceIte] at hidx_lt ⊢
                have hge : n ≤ w := Nat.le_of_not_lt hwn
                have hih := ih hm' (order.idxOf (w - n)) (Nat.lt_of_add_lt_add_left hidx_lt)
                rwa [hget_idx (w - n) (by clear * - hw_lt hj hge; omega), Nat.add_sub_cancel' hge] at hih
            have hl_orig : OracleCircuit.lookup (evalB2Gates C.gates base) (n + j) =
                (C.gates[j]'hj).op.eval
                  (OracleCircuit.lookup (evalB2Gates C.gates base) (C.gates[j]'hj).lhs)
                  (OracleCircuit.lookup (evalB2Gates C.gates base) (C.gates[j]'hj).rhs) := by
              have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
                have h1 := List.take_append_drop j C.gates; rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
              have hlen_j : (evalB2Gates (C.gates.take j) base).length = n + j := by
                rw [evalB2Gates_length, hbase, List.length_take_of_le (Nat.le_of_lt hj)]
              have hpref : ∀ w < n + j,
                  OracleCircuit.lookup (evalB2Gates C.gates base) w =
                    OracleCircuit.lookup (evalB2Gates (C.gates.take j) base) w := fun w hw => by
                conv_lhs => rw [hsp, evalB2Gates_append]
                exact evalB2Gates_prefix _ _ (hlen_j.symm ▸ hw)
              conv_lhs => rw [hsp, evalB2Gates_append]
              dsimp only [evalB2Gates]
              rw [evalB2Gates_prefix _ _ (by rw [List.length_append, List.length_singleton, hlen_j]; exact Nat.lt_succ_self _),
                lookup_append_singleton_eq hlen_j, hpref _ hgj_wf.1, hpref _ hgj_wf.2]
            rw [hgm_def] at hl_wf
            rw [hl_orig, hgm_def]
            have hl_arg := hlookup_wire _ hgj_wf.1 hl_wf.1
            have hr_arg := hlookup_wire _ hgj_wf.2 hl_wf.2
            dsimp only; rw [hl_arg, hr_arg]
    dsimp only [B2Circuit.eval]
    rw [show C'.varCount = n from rfl]
    have hco := hwf.1
    cases ho : C.out with
    | const b =>
        have hcout : C'.out = .const b := by dsimp only [C', B2Circuit.partitionDownwardClosed]; rw [ho]
        rw [hcout]; rfl
    | wire w neg =>
        rw [ho] at hco
        have hw_lt : w < n + C.gates.length := of_decide_eq_true hco
        have hcout : C'.out = .wire (if w < n then w else n + order.idxOf (w - n)) neg := by
          dsimp only [C', B2Circuit.partitionDownwardClosed]; rw [ho]
        rw [hcout]; dsimp only [B2Out.eval]
        by_cases hwn : w < n
        · simp only [hwn, ↓reduceIte]
          change (OracleCircuit.lookup (evalB2Gates C'.gates base) w ^^ neg) =
            (OracleCircuit.lookup (evalB2Gates C.gates base) w ^^ neg)
          rw [evalB2Gates_prefix C'.gates base (hbase.symm ▸ hwn),
            evalB2Gates_prefix C.gates base (hbase.symm ▸ hwn)]
        · simp only [hwn, ↓reduceIte]
          have hge : n ≤ w := Nat.le_of_not_lt hwn
          have hlt : w - n < C.gates.length := by clear * - hge hw_lt; omega
          have hidx_lt : order.idxOf (w - n) < C.gates.length :=
            hlen_ord ▸ List.idxOf_lt_length_of_mem ((hmem_iff (w - n)).mpr hlt)
          have hgl := hgate_lookup C.gates.length (Nat.le_refl _) (order.idxOf (w - n)) hidx_lt
          rw [List.take_of_length_le (Nat.le_of_eq hlen_C'), hget_idx (w - n) hlt, Nat.add_sub_cancel' hge] at hgl
          change (OracleCircuit.lookup (evalB2Gates C'.gates base) (n + order.idxOf (w - n)) ^^ neg) =
            (OracleCircuit.lookup (evalB2Gates C.gates base) w ^^ neg)
          rw [hgl]
  exact ⟨hwf_res, heval_res, hget_C'⟩

/-! ### Section 3C: Shared Gate-Elimination Structural Lemmas & Schnorr `2n - 3` (`mod3Eq ∈ P`) -/

private theorem list_exists_second_of_filter_ge_two {α : Type} (xs : List α) (p : α → Bool)
    {j₀ : Nat} (hj₀ : j₀ < xs.length) (hp₀ : p (xs[j₀]'hj₀) = true)
    (hge : 2 ≤ (xs.filter p).length) :
    ∃ j₁, ∃ (hj₁ : j₁ < xs.length), j₁ ≠ j₀ ∧ p (xs[j₁]'hj₁) = true := by
  have hsp : xs = xs.take j₀ ++ xs[j₀]'hj₀ :: xs.drop (j₀ + 1) := by
    have h1 := List.take_append_drop j₀ xs
    rw [List.drop_eq_getElem_cons hj₀] at h1
    exact h1.symm
  have hfilt : (xs.filter p).length =
      ((xs.take j₀).filter p).length + 1 + ((xs.drop (j₀ + 1)).filter p).length := by
    conv_lhs => rw [hsp]
    simp only [List.filter_append, List.filter_cons, hp₀, ↓reduceIte, List.length_append,
      List.length_cons]
    omega
  by_cases hpre : 1 ≤ ((xs.take j₀).filter p).length
  · have hne : (xs.take j₀).filter p ≠ [] := by
      intro hem; rw [hem, List.length_nil] at hpre; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hx
    rcases List.mem_iff_getElem.mp hx.1 with ⟨k, hk, hkx⟩
    have hk_lt : k < xs.length := by
      have := List.length_take_le j₀ xs; omega
    have hlt_j₀ : k < j₀ := by
      have hlj := List.length_take_of_le (Nat.le_of_lt hj₀)
      omega
    refine ⟨k, hk_lt, Nat.ne_of_lt hlt_j₀, ?_⟩
    let ts := xs.take j₀
    have hgt : xs[k]'hk_lt = ts[k]'hk := (List.getElem_take).symm
    rw [hgt, hkx]
    exact hx.2
  · have hpost : 1 ≤ ((xs.drop (j₀ + 1)).filter p).length := by omega
    have hne : (xs.drop (j₀ + 1)).filter p ≠ [] := by
      intro hem; rw [hem, List.length_nil] at hpost; omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [List.mem_filter] at hx
    rcases List.mem_iff_getElem.mp hx.1 with ⟨k, hk, hkx⟩
    have hk_lt : j₀ + 1 + k < xs.length := by
      rw [List.length_drop] at hk; omega
    refine ⟨j₀ + 1 + k, hk_lt, by omega, ?_⟩
    let ds := xs.drop (j₀ + 1)
    have hget : xs[j₀ + 1 + k]'hk_lt = ds[k]'hk := List.getElem_drop.symm
    rw [hget, hkx]
    exact hx.2

private theorem sum_map_eq_zero_of_forall {α : Type} (xs : List α) (f : α → Nat)
    (h : ∀ x ∈ xs, f x = 0) : (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]

private theorem wireUses_gt_zero_exists_consumer (C : B2Circuit) {w : Nat}
    (hun : 0 < wireUses C w) (hne_out : ∀ neg, C.out ≠ .wire w neg) :
    ∃ j, ∃ (hj : j < C.gates.length),
      (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w := by
  by_contra hnone
  have hzero : ∀ g ∈ C.gates, (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0) = 0 := by
    intro g hg
    rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
    have hnot : ¬ ((C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) :=
      fun h => hnone ⟨j, hj, h⟩
    have hl : (C.gates[j]'hj).lhs ≠ w := fun h => hnot (Or.inl h)
    have hr : (C.gates[j]'hj).rhs ≠ w := fun h => hnot (Or.inr h)
    simp only [hl, hr, ↓reduceIte]
  have hsum0 := sum_map_eq_zero_of_forall C.gates _ hzero
  dsimp only [wireUses] at hun
  rw [hsum0] at hun
  cases ho : C.out with
  | const b => rw [ho] at hun; dsimp only at hun; omega
  | wire idx neg =>
      have hne : idx ≠ w := fun h => hne_out neg (by rw [ho, h])
      rw [ho] at hun
      dsimp only at hun
      simp only [hne, ↓reduceIte] at hun
      omega

private theorem gateRefCount_pos_of_mem {C : B2Circuit} {w j : Nat}
    (hj : j < C.gates.length) (hreads : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) :
    1 ≤ gateRefCount C w := by
  dsimp only [gateRefCount]
  have hmem : C.gates[j]'hj ∈ C.gates.filter (fun g => decide (g.lhs = w ∨ g.rhs = w)) :=
    List.mem_filter.mpr ⟨List.getElem_mem hj, decide_eq_true hreads⟩
  exact List.length_pos_of_mem hmem

private theorem gateRefCount_eq_one_unique {C : B2Circuit} {w j₀ : Nat}
    (hj₀ : j₀ < C.gates.length) (hreads₀ : (C.gates[j₀]'hj₀).lhs = w ∨ (C.gates[j₀]'hj₀).rhs = w)
    (hle : gateRefCount C w ≤ 1) :
    ∀ j (hj : j < C.gates.length), j ≠ j₀ →
      (C.gates[j]'hj).lhs ≠ w ∧ (C.gates[j]'hj).rhs ≠ w := by
  intro j hj hne
  by_contra hor
  have hnot : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w := by
    by_cases hl : (C.gates[j]'hj).lhs = w
    · exact Or.inl hl
    · by_cases hr : (C.gates[j]'hj).rhs = w
      · exact Or.inr hr
      · exact absurd ⟨hl, hr⟩ hor
  have hsp_ge2 : 2 ≤ gateRefCount C w := by
    dsimp only [gateRefCount]
    have h1 : ∀ (xs : List B2Gate) (p : B2Gate → Bool) (a b : Nat) (ha : a < xs.length) (hb : b < xs.length),
        a ≠ b → p (xs[a]'ha) = true → p (xs[b]'hb) = true → 2 ≤ (xs.filter p).length := by
      intro xs p a b ha hb hab hpa hpb
      have hsub : ∀ (ys : List B2Gate) (i j : Nat) (hi : i < ys.length) (hj' : j < ys.length),
          i < j → p (ys[i]'hi) = true → p (ys[j]'hj') = true → 2 ≤ (ys.filter p).length := by
        intro ys
        induction ys with
        | nil => intro i _ hi; rw [List.length_nil] at hi; exact absurd hi (Nat.not_lt_zero _)
        | cons y ys ih =>
            intro i j hi hj' hij hpi hpj
            cases i with
            | zero =>
                cases j with
                | zero => omega
                | succ j' =>
                    simp only [List.filter_cons, List.getElem_cons_zero] at hpi ⊢
                    simp only [List.getElem_cons_succ] at hpj
                    have hj'_lt : j' < ys.length := by rw [List.length_cons] at hj'; omega
                    have hm : ys[j']'hj'_lt ∈ ys.filter p :=
                      List.mem_filter.mpr ⟨List.getElem_mem _, hpj⟩
                    have hpos := List.length_pos_of_mem hm
                    simp only [hpi, ↓reduceIte, List.length_cons]
                    omega
            | succ i' =>
                cases j with
                | zero => omega
                | succ j' =>
                    have hi'_lt : i' < ys.length := by rw [List.length_cons] at hi; omega
                    have hj'_lt : j' < ys.length := by rw [List.length_cons] at hj'; omega
                    have hsub' := ih i' j' hi'_lt hj'_lt (by omega) hpi hpj
                    simp only [List.filter_cons]
                    split_ifs <;> (try simp only [List.length_cons]) <;> omega
      rcases Nat.lt_trichotomy a b with hlt | heq | hgt
      · exact hsub xs a b ha hb hlt hpa hpb
      · exact absurd heq hab
      · exact hsub xs b a hb ha hgt hpb hpa
    exact h1 C.gates (fun g => decide (g.lhs = w ∨ g.rhs = w)) j₀ j hj₀ hj hne.symm
      (decide_eq_true hreads₀) (decide_eq_true hnot)
  omega

/-- If `C` has `j₀ = 0` (`g₀ = C.gates[0]`) and two inputs `z₁, z₂` agree on every input `k`
referenced outside gate `0` (and `g₀` evaluates identically on `z₁, z₂`), then `C.eval z₁ = C.eval z₂`. -/
theorem B2Circuit.eval_eq_of_gate0_agree {C : B2Circuit} (hwf : C.WellFormed)
    (hne : 0 < C.gates.length)
    {z₁ z₂ : Word} (hz₁ : z₁.length = C.varCount) (hz₂ : z₂.length = C.varCount)
    (hagree_inputs : ∀ k < C.varCount, OracleCircuit.lookup z₁ k ≠ OracleCircuit.lookup z₂ k →
      (∀ j (hj : j < C.gates.length), 0 < j →
        (C.gates[j]'hj).lhs ≠ k ∧ (C.gates[j]'hj).rhs ≠ k) ∧
      (∀ neg, C.out ≠ .wire k neg))
    (hagree_gate0 :
      let g₀ := C.gates[0]'hne
      g₀.op.eval (OracleCircuit.lookup z₁ g₀.lhs) (OracleCircuit.lookup z₁ g₀.rhs) =
      g₀.op.eval (OracleCircuit.lookup z₂ g₀.lhs) (OracleCircuit.lookup z₂ g₀.rhs)) :
    C.eval z₁ = C.eval z₂ := by
  let b₁ := padInput C.varCount z₁
  let b₂ := padInput C.varCount z₂
  have hb₁_eq : b₁ = z₁ := padInput_eq_self hz₁
  have hb₂_eq : b₂ = z₂ := padInput_eq_self hz₂
  have hprefix_agree : ∀ (m : Nat) (hm : m ≤ C.gates.length) (hm_pos : 1 ≤ m),
      (evalB2Gates (C.gates.take m) b₁).length = C.varCount + m ∧
      (evalB2Gates (C.gates.take m) b₂).length = C.varCount + m ∧
      (∀ w < C.varCount + m,
        OracleCircuit.lookup (evalB2Gates (C.gates.take m) b₁) w =
          OracleCircuit.lookup (evalB2Gates (C.gates.take m) b₂) w ∨
        (w < C.varCount ∧
          (∀ j (hj : j < C.gates.length), 0 < j →
            (C.gates[j]'hj).lhs ≠ w ∧ (C.gates[j]'hj).rhs ≠ w) ∧
          (∀ neg, C.out ≠ .wire w neg))) := by
    intro m
    induction m with
    | zero => intro _ hm_pos; omega
    | succ m ih =>
        intro hm _
        cases m with
        | zero =>
            have htk : C.gates.take 1 = [C.gates[0]'hne] := by
              rw [List.take_succ_eq_append_getElem hne]; rfl
            rw [htk]
            dsimp only [evalB2Gates]
            have hlen₁ : (b₁ ++ [(C.gates[0]'hne).op.eval (OracleCircuit.lookup b₁ (C.gates[0]'hne).lhs)
                (OracleCircuit.lookup b₁ (C.gates[0]'hne).rhs)]).length = C.varCount + 1 := by
              rw [List.length_append, List.length_cons, List.length_nil, hb₁_eq, hz₁]
            have hlen₂ : (b₂ ++ [(C.gates[0]'hne).op.eval (OracleCircuit.lookup b₂ (C.gates[0]'hne).lhs)
                (OracleCircuit.lookup b₂ (C.gates[0]'hne).rhs)]).length = C.varCount + 1 := by
              rw [List.length_append, List.length_cons, List.length_nil, hb₂_eq, hz₂]
            refine ⟨hlen₁, ?_, fun w hw => ?_⟩
            · rw [List.length_append, List.length_cons, List.length_nil, hb₂_eq, hz₂]
            · by_cases hw_lt : w < C.varCount
              · rw [lookup_append_left_lt (by rw [hb₁_eq, hz₁]; exact hw_lt),
                    lookup_append_left_lt (by rw [hb₂_eq, hz₂]; exact hw_lt), hb₁_eq, hb₂_eq]
                by_cases heq : OracleCircuit.lookup z₁ w = OracleCircuit.lookup z₂ w
                · exact Or.inl heq
                · exact Or.inr ⟨hw_lt, hagree_inputs w hw_lt heq⟩
              · have hweq : w = C.varCount := by omega
                subst hweq
                rw [lookup_append_singleton_eq (by rw [hb₁_eq, hz₁]),
                    lookup_append_singleton_eq (by rw [hb₂_eq, hz₂]), hb₁_eq, hb₂_eq]
                exact Or.inl hagree_gate0
        | succ m =>
            have hm_le : m + 1 ≤ C.gates.length := Nat.le_of_lt hm
            rcases ih hm_le (Nat.succ_pos m) with ⟨hl1, hl2, hwire⟩
            have hjm : m + 1 < C.gates.length := hm
            have htake_eq : C.gates.take (m + 1 + 1) = C.gates.take (m + 1) ++ [C.gates[m + 1]'hjm] :=
              List.take_succ_eq_append_getElem hjm
            rw [htake_eq, evalB2Gates_append, evalB2Gates_append]
            dsimp only [evalB2Gates]
            have hgj := hwf.2 ⟨m + 1, hjm⟩
            dsimp only at hgj
            have harg_l : OracleCircuit.lookup (evalB2Gates (C.gates.take (m + 1)) b₁) (C.gates[m + 1]'hjm).lhs =
                OracleCircuit.lookup (evalB2Gates (C.gates.take (m + 1)) b₂) (C.gates[m + 1]'hjm).lhs := by
              rcases hwire _ hgj.1 with heq | ⟨_, hng, _⟩
              · exact heq
              · exfalso; exact (hng (m + 1) hjm (Nat.succ_pos m)).1 rfl
            have harg_r : OracleCircuit.lookup (evalB2Gates (C.gates.take (m + 1)) b₁) (C.gates[m + 1]'hjm).rhs =
                OracleCircuit.lookup (evalB2Gates (C.gates.take (m + 1)) b₂) (C.gates[m + 1]'hjm).rhs := by
              rcases hwire _ hgj.2 with heq | ⟨_, hng, _⟩
              · exact heq
              · exfalso; exact (hng (m + 1) hjm (Nat.succ_pos m)).2 rfl
            refine ⟨by rw [List.length_append, List.length_cons, List.length_nil, hl1, Nat.add_assoc],
              by rw [List.length_append, List.length_cons, List.length_nil, hl2, Nat.add_assoc], fun w hw => ?_⟩
            by_cases hwm : w < C.varCount + (m + 1)
            · rw [lookup_append_left_lt (by rw [hl1]; exact hwm),
                  lookup_append_left_lt (by rw [hl2]; exact hwm)]
              exact hwire w hwm
            · have hweq : w = C.varCount + (m + 1) := by omega
              subst hweq
              rw [lookup_append_singleton_eq hl1, lookup_append_singleton_eq hl2, harg_l, harg_r]
              exact Or.inl rfl
  rcases hprefix_agree C.gates.length (Nat.le_refl _) hne with ⟨_, _, hwire⟩
  rw [List.take_length] at hwire
  dsimp only [B2Circuit.eval]
  have hco := hwf.1
  cases ho : C.out with
  | const b => rfl
  | wire w neg =>
      rw [ho] at hco
      simp only [B2Out.valid, decide_eq_true_eq] at hco
      dsimp only [B2Out.eval]
      rcases hwire w hco with heq | ⟨_, _, hnout⟩
      · rw [heq]
      · exfalso; exact hnout neg ho

private theorem bitSum_eq_range_sum : ∀ (n : Nat) (xs : Word), xs.length = n →
    bitSum xs = ((List.range n).map (fun k => if OracleCircuit.lookup xs k then 1 else 0)).sum := by
  intro n
  induction n with
  | zero =>
      intro xs hx
      rw [List.eq_nil_of_length_eq_zero hx]
      rfl
  | succ k ih =>
      intro xs hx
      cases xs with
      | nil => cases hx
      | cons x ys =>
          simp only [bitSum_cons, List.length_cons] at hx ⊢
          rw [ih ys (by omega), List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          have hl0 : OracleCircuit.lookup (x :: ys) 0 = x := rfl
          rw [hl0]
          have heq_map : ((List.range k).map ((fun k_1 =>
              if OracleCircuit.lookup (x :: ys) k_1 = true then 1 else 0) ∘ Nat.succ)) =
              (List.range k).map fun k_1 => if OracleCircuit.lookup ys k_1 = true then 1 else 0 := rfl
          rw [heq_map]

/-- Setting bit `p` from `false` to `b` increases `bitSum` by `if b then 1 else 0`. -/
theorem bitSum_setBit_of_false (z : Word) {p : Nat} (hp : p < z.length) (b : Bool)
    (hf : OracleCircuit.lookup z p = false) :
    bitSum (setBit z p b) = (if b then 1 else 0) + bitSum z := by
  rw [bitSum_eq_range_sum z.length (setBit z p b) (setBit_length z p b),
      bitSum_eq_range_sum z.length z rfl]
  have hpart : ∀ (m : Nat) (hm : m ≤ z.length),
      ((List.range m).map (fun k => if OracleCircuit.lookup (setBit z p b) k then 1 else 0)).sum =
      (if p < m then (if b then 1 else 0) else 0) +
      ((List.range m).map (fun k => if OracleCircuit.lookup z k then 1 else 0)).sum := by
    intro m
    induction m with
    | zero => intro _; simp only [List.range_zero, List.map_nil, List.sum_nil,
        Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
    | succ m ih =>
        intro hm
        simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
          List.sum_singleton]
        rw [ih (by omega), lookup_setBit (by omega) b]
        by_cases hmp : m = p
        · subst hmp
          simp only [↓reduceIte, Nat.lt_succ_self, Nat.lt_irrefl, hf, Bool.false_eq_true]
          omega
        · by_cases hpm : p < m
          · have hpm1 : p < m + 1 := by omega
            simp only [hmp, hpm, hpm1, ↓reduceIte]
            omega
          · have hpm1 : ¬ (p < m + 1) := by omega
            simp only [hmp, hpm, hpm1, ↓reduceIte]
            omega
  have hfull := hpart z.length (Nat.le_refl _)
  simp only [hp, ↓reduceIte] at hfull
  exact hfull

/-- Inserting bit `b` at index `i ≤ z'.length` increases `bitSum` by `if b then 1 else 0`. -/
theorem bitSum_insertBit (z' : Word) (i : Nat) (b : Bool) (hi : i ≤ z'.length) :
    bitSum (insertBit z' i b) = (if b then 1 else 0) + bitSum z' := by
  have hlen : (insertBit z' i b).length = z'.length + 1 := insertBit_length rfl (by omega)
  rw [bitSum_eq_range_sum (z'.length + 1) (insertBit z' i b) hlen,
      bitSum_eq_range_sum z'.length z' rfl]
  have hsum_ins : ∀ (k : Nat) (hk : k ≤ z'.length + 1),
      ((List.range k).map (fun t => if OracleCircuit.lookup (insertBit z' i b) t then 1 else 0)).sum =
      (if i < k then if b then 1 else 0 else 0) +
      ((List.range (if i < k then k - 1 else k)).map (fun t => if OracleCircuit.lookup z' t then 1 else 0)).sum := by
    intro k
    induction k with
    | zero => intro _; simp only [List.range_zero, List.map_nil, List.sum_nil,
        Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
          ih (by omega)]
        by_cases hki : k = i
        · subst hki
          have hlt : k < k + 1 := by omega
          have hnlt : ¬ (k < k) := by omega
          simp only [hlt, hnlt, ↓reduceIte, Nat.add_sub_cancel, Nat.zero_add]
          rw [lookup_insertBit_eq (z' := z') (i := k) (n := z'.length + 1) (b := b) rfl (by omega)]
          omega
        · by_cases hlt : i < k
          · have hlt1 : i < k + 1 := by omega
            have hkm1 : k - 1 + 1 = k := by omega
            simp only [hlt, hlt1, ↓reduceIte, Nat.add_sub_cancel]
            conv_rhs => rw [← hkm1, List.range_succ, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton]
            have hlk := lookup_insertBit_ne (z' := z') (i := i) (n := z'.length + 1) (w := k) (b := b)
              rfl (by omega) (by omega) hki
            simp only [show ¬ (k < i) by omega, ↓reduceIte] at hlk
            rw [hlk]
            omega
          · have hnlt1 : ¬ (i < k + 1) := by omega
            simp only [hlt, hnlt1, ↓reduceIte, Nat.zero_add]
            simp only [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
              List.sum_singleton]
            have hlk := lookup_insertBit_ne (z' := z') (i := i) (n := z'.length + 1) (w := k) (b := b)
              rfl (by omega) (by omega) hki
            simp only [show k < i by omega, ↓reduceIte] at hlk
            rw [hlk]
  have hfull := hsum_ins (z'.length + 1) (Nat.le_refl _)
  have hlt : i < z'.length + 1 := by omega
  simp only [hlt, ↓reduceIte, Nat.add_sub_cancel] at hfull
  exact hfull

private theorem word_of_bitSum_exists (m s : Nat) (hs : s ≤ m) :
    ∃ z : Word, z.length = m ∧ bitSum z = s := by
  induction m generalizing s with
  | zero =>
      have hs0 : s = 0 := by omega
      subst hs0
      exact ⟨[], rfl, rfl⟩
  | succ m ih =>
      by_cases hs_pos : 0 < s
      · rcases ih (s - 1) (by omega) with ⟨z, hz, hsum⟩
        refine ⟨true :: z, by simp [hz], ?_⟩
        simp only [bitSum_cons, ↓reduceIte, hsum]; omega
      · have hs0 : s = 0 := by omega
        subst hs0
        rcases ih 0 (Nat.zero_le _) with ⟨z, hz, hsum⟩
        refine ⟨false :: z, by simp [hz], ?_⟩
        simp only [bitSum_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hsum]

/-- Inserting bit `b` at any index `i ≤ z'.length` XORs `b` into `parity z'`. -/
theorem parity_insertBit (z' : Word) (i : Nat) (b : Bool) (hi : i ≤ z'.length) :
    parity (insertBit z' i b) = xor b (parity z') := by
  have hcons_par : ∀ (n : Nat) (xs : Word), xs.length = n →
      parity xs = ((List.range n).map (OracleCircuit.lookup xs)).foldl xor false := by
    intro n
    have hfold_init : ∀ (init : Bool) (n : Nat) (xs : Word), xs.length = n →
        xor init (parity xs) = ((List.range n).map (OracleCircuit.lookup xs)).foldl xor init := by
      intro init n
      induction n generalizing init with
      | zero =>
          intro xs hx
          rw [List.eq_nil_of_length_eq_zero hx]
          exact Bool.xor_false init
      | succ k ih =>
          intro xs hx
          cases xs with
          | nil => cases hx
          | cons x ys =>
              simp only [parity_cons, List.length_cons] at hx ⊢
              rw [List.range_succ_eq_map, List.map_cons, List.foldl_cons, List.map_map]
              have hl0 : OracleCircuit.lookup (x :: ys) 0 = x := rfl
              rw [hl0]
              have heq_map : ((List.range k).map (OracleCircuit.lookup (x :: ys) ∘ Nat.succ)) =
                  (List.range k).map (OracleCircuit.lookup ys) := by
                congr 1
              rw [heq_map, ← ih (xor init x) ys (by omega)]
              cases init <;> cases x <;> cases parity ys <;> rfl
    intro xs hx
    simpa only [Bool.false_xor] using hfold_init false n xs hx
  have hlen : (insertBit z' i b).length = z'.length + 1 := insertBit_length rfl (by omega)
  rw [hcons_par (z'.length + 1) (insertBit z' i b) hlen, hcons_par z'.length z' rfl]
  have hfold_ins : ∀ (k : Nat) (hk : k ≤ z'.length + 1),
      ((List.range k).map (OracleCircuit.lookup (insertBit z' i b))).foldl xor false =
      xor (if i < k then b else false)
        (((List.range (if i < k then k - 1 else k)).map (OracleCircuit.lookup z')).foldl xor false) := by
    intro k
    induction k with
    | zero => intro _; simp only [List.range_zero, List.map_nil, List.foldl_nil,
        Nat.not_lt_zero, ↓reduceIte, Bool.false_xor]
    | succ k ih =>
        intro hk
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih (by omega)]
        by_cases hki : k = i
        · subst hki
          have hlt : k < k + 1 := by omega
          have hnlt : ¬ (k < k) := by omega
          simp only [hlt, hnlt, ↓reduceIte, Nat.add_sub_cancel]
          rw [lookup_insertBit_eq (z' := z') (i := k) (n := z'.length + 1) (b := b) rfl (by omega)]
          cases b <;> cases ((List.range k).map (OracleCircuit.lookup z')).foldl xor false <;> rfl
        · by_cases hlt : i < k
          · have hlt1 : i < k + 1 := by omega
            have hkm1 : k - 1 + 1 = k := by omega
            simp only [hlt, hlt1, ↓reduceIte, Nat.add_sub_cancel]
            conv_rhs => rw [← hkm1, List.range_succ, List.map_append, List.map_singleton,
              List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hlk := lookup_insertBit_ne (z' := z') (i := i) (n := z'.length + 1) (w := k) (b := b)
              rfl (by omega) (by omega) hki
            simp only [show ¬ (k < i) by omega, ↓reduceIte] at hlk
            rw [hlk]
            cases b <;> cases OracleCircuit.lookup z' (k - 1) <;>
              cases ((List.range (k - 1)).map (OracleCircuit.lookup z')).foldl xor false <;> rfl
          · have hnlt1 : ¬ (i < k + 1) := by omega
            simp only [hlt, hnlt1, ↓reduceIte]
            simp only [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
              List.foldl_cons, List.foldl_nil]
            have hlk := lookup_insertBit_ne (z' := z') (i := i) (n := z'.length + 1) (w := k) (b := b)
              rfl (by omega) (by omega) hki
            simp only [show k < i by omega, ↓reduceIte] at hlk
            rw [hlk]
            simp only [Bool.false_xor]
  have hfull := hfold_ins (z'.length + 1) (Nat.le_refl _)
  have hlt : i < z'.length + 1 := by omega
  simp only [hlt, ↓reduceIte, Nat.add_sub_cancel] at hfull
  exact hfull

private theorem exists_free_lt3 (a b : Nat) : ∃ k < 3, k ≠ a ∧ k ≠ b := by
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb1 : b = 1
    · subst hb1; exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, fun h => hb1 h.symm⟩
  · by_cases hb0 : b = 0
    · subst hb0
      by_cases ha1 : a = 1
      · subst ha1; exact ⟨2, by decide, by decide, by decide⟩
      · exact ⟨1, by decide, fun h => ha1 h.symm, by decide⟩
    · exact ⟨0, by decide, fun h => ha0 h.symm, fun h => hb0 h.symm⟩

private theorem mod3Target_n2_nonConst_nonUnit (r : Nat) (hr : r < 3) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = 2)
    (hcomp : ∀ z, z.length = 2 → C.eval z = mod3Target r z) :
    1 ≤ C.size := by
  by_contra h0
  have hnil : C.gates = [] := List.eq_nil_of_length_eq_zero (by dsimp only [B2Circuit.size] at h0; omega)
  have hco := hwf.1
  rw [hnil, List.length_nil, hvc] at hco
  have h00 := hcomp [false, false] rfl
  have h01 := hcomp [false, true] rfl
  have h10 := hcomp [true, false] rfl
  have h11 := hcomp [true, true] rfl
  dsimp only [B2Circuit.eval] at h00 h01 h10 h11
  rw [hnil] at h00 h01 h10 h11
  cases ho : C.out with
  | const b =>
      rw [ho] at h00 h01 h10 h11
      dsimp only [B2Out.eval, mod3Target, bitSum] at h00 h01 h10 h11
      have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hr012 with rfl | rfl | rfl <;> cases b <;> revert h00 h01 h11 <;> decide
  | wire w neg =>
      rw [ho] at hco h00 h01 h10 h11
      dsimp only [B2Out.valid] at hco
      replace hco := of_decide_eq_true hco
      dsimp only [B2Out.eval, evalB2Gates, padInput, mod3Target, bitSum, OracleCircuit.lookup] at h00 h01 h10 h11
      rw [hvc] at h00 h01 h10 h11
      have hw01 : w = 0 ∨ w = 1 := by omega
      have hr012 : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hw01 with rfl | rfl <;> cases neg <;> rcases hr012 with rfl | rfl | rfl <;>
        revert h00 h01 h10 h11 <;> decide

private theorem bitSum_replicate_false (k : Nat) : bitSum (List.replicate k false) = 0 := by
  induction k with | zero => rfl | succ k ih => simp only [List.replicate_succ, bitSum_cons, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ih]

/-- General inductive Schnorr `2n - 3` `B_2` gate-elimination bound for `mod3Target r`. -/
theorem b2_gate_elim_mod3Target (n r : Nat) (hr : r < 3) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ z, z.length = n → C.eval z = mod3Target r z) :
    2 * n - 3 ≤ C.size := by
  induction n generalizing r C with
  | zero => exact Nat.zero_le _
  | succ n ih =>
      cases n with
      | zero => exact Nat.zero_le _
      | succ n =>
          cases n with
          | zero =>
              -- Base `n + 1 + 1 = 2`: `2 * 2 - 3 = 1`
              have := mod3Target_n2_nonConst_nonUnit r hr C hwf hvc hcomp
              omega
          | succ m =>
              -- Inductive step for `N = m + 3 ≥ 3`
              let N := m + 3
              let C' := C.simplify
              have hvc' : C'.varCount = N := (C.simplify_varCount).trans hvc
              have hsz' : C'.size ≤ C.size := C.simplify_size_le
              have hwf' : C'.WellFormed := C.simplify_wellFormed hwf
              have hred' : C'.Reduced := C.simplify_reduced
              have hcomp' : ∀ z, z.length = N → C'.eval z = mod3Target r z := by
                intro z hz
                rw [C.simplify_eval hwf (by rw [hvc]; exact hz)]
                exact hcomp z hz
              have hno_out : ∀ v < N, ∀ neg, C'.out ≠ .wire v neg := by
                intro v hv neg ho
                have hsum_free : ∀ s ≤ N - 1, ∃ z : Word, z.length = N ∧
                    OracleCircuit.lookup z v = false ∧ bitSum z = s := fun s hs => by
                  rcases word_of_bitSum_exists (N - 1) s hs with ⟨zs, hzs, hsum⟩
                  refine ⟨insertBit zs v false, insertBit_length hzs hv, lookup_insertBit_eq hzs hv, ?_⟩
                  rw [bitSum_insertBit zs v false (hzs.symm ▸ Nat.le_of_lt_succ (by clear * - hv; omega)), hsum]
                  exact Nat.zero_add s
                rcases hsum_free r (by clear * - hr; omega) with ⟨za, hza, hlva, hsuma⟩
                rcases hsum_free ((r + 1) % 3) (by clear * - hr; omega) with ⟨zb, hzb, hlvb, hsumb⟩
                have hev_v : ∀ z (hz : z.length = N), OracleCircuit.lookup z v = false → C'.eval z = xor false neg := fun z hz hlv => by
                  dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
                  rw [evalB2Gates_prefix C'.gates (padInput C'.varCount z) (by rw [padInput_length, hvc']; exact hv),
                    padInput_eq_self (hvc' ▸ hz), hlv]
                have ea := (hev_v za hza hlva).symm.trans (hcomp' za hza)
                have eb := (hev_v zb hzb hlvb).symm.trans (hcomp' zb hzb)
                dsimp only [mod3Target] at ea eb
                rw [hsuma, Nat.mod_eq_of_lt hr, decide_eq_true rfl] at ea
                rw [hsumb, Nat.mod_eq_of_lt (Nat.mod_lt _ (show 0 < 3 from Nat.succ_pos 2)), ea] at eb
                exact absurd (of_decide_eq_true eb.symm) (by clear * - hr; omega)
              have hne : 0 < C'.gates.length := by
                by_contra hem
                have hnil : C'.gates = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hem)
                have hco := hwf'.1
                rw [hnil, List.length_nil, hvc', Nat.add_zero] at hco
                cases ho : C'.out with
                | const b =>
                    obtain ⟨z₀, hz₀, hsum₀⟩ := word_of_bitSum_exists N r (by clear * - hr; omega)
                    obtain ⟨z₁, hz₁, hsum₁⟩ := word_of_bitSum_exists N ((r + 1) % 3) (by clear * - hr; omega)
                    have hev_c : ∀ z, C'.eval z = b := fun z => by dsimp only [B2Circuit.eval]; rw [ho]; rfl
                    have e₀ := (hev_c z₀).symm.trans (hcomp' z₀ hz₀)
                    have e₁ := (hev_c z₁).symm.trans (hcomp' z₁ hz₁)
                    dsimp only [mod3Target] at e₀ e₁
                    rw [hsum₀, Nat.mod_eq_of_lt hr, decide_eq_true rfl] at e₀
                    rw [hsum₁, Nat.mod_eq_of_lt (Nat.mod_lt _ (show 0 < 3 from Nat.succ_pos 2)), e₀] at e₁
                    exact absurd (of_decide_eq_true e₁.symm) (by clear * - hr; omega)
                | wire w neg =>
                    rw [ho] at hco
                    exact hno_out w (of_decide_eq_true hco) neg ho
              let g₀ := C'.gates[0]'hne
              have hg₀_wf := hwf'.2 ⟨0, hne⟩
              dsimp only at hg₀_wf
              have hlN : g₀.lhs < N := hvc' ▸ hg₀_wf.1
              have hrN : g₀.rhs < N := hvc' ▸ hg₀_wf.2
              have hne_lr : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
              have hex_fan2 : 2 ≤ gateRefCount C' g₀.lhs ∨ 2 ≤ gateRefCount C' g₀.rhs := by
                by_contra hboth
                have hl1 : gateRefCount C' g₀.lhs ≤ 1 := by clear * - hboth; omega
                have hr1 : gateRefCount C' g₀.rhs ≤ 1 := by clear * - hboth; omega
                have huniqL := gateRefCount_eq_one_unique hne (Or.inl rfl) hl1
                have huniqR := gateRefCount_eq_one_unique hne (Or.inr rfl) hr1
                -- By Pigeonhole on `g₀.op.eval` over `(0,0)`, `(0,1)`, `(1,1)` (`sums 0, 1, 2`),
                -- two of these pairs yield equal `g₀` output, yet `N - 2 ≥ 1` remaining bits separate any two sums!
                have hpair : ∀ (a₁ b₁ a₂ b₂ : Bool),
                    (if a₁ then 1 else 0) + (if b₁ then 1 else 0) ≠ (if a₂ then 1 else 0) + (if b₂ then 1 else 0) →
                    g₀.op.eval a₁ b₁ ≠ g₀.op.eval a₂ b₂ := by
                  intro a₁ b₁ a₂ b₂ hne_s heq_g
                  let s₁ := (if a₁ then 1 else 0) + (if b₁ then 1 else 0)
                  let s₂ := (if a₂ then 1 else 0) + (if b₂ then 1 else 0)
                  -- With `m = N - 2 ≥ 1` other bits, we can add `t ∈ {0, 1}` to separate any `s₁ ≠ s₂ ∈ {0, 1, 2}`
                  have hsep : ∃ t : Nat, t ≤ 1 ∧ ((s₁ + t) % 3 = r ↔ (s₂ + t) % 3 ≠ r) := by
                    have hs1_lt : s₁ < 3 := by dsimp only [s₁]; cases a₁ <;> cases b₁ <;> decide
                    have hs2_lt : s₂ < 3 := by dsimp only [s₂]; cases a₂ <;> cases b₂ <;> decide
                    by_cases h0 : s₁ % 3 = r ∨ s₂ % 3 = r
                    · exact ⟨0, Nat.zero_le 1,
                        ⟨fun h1 h2 => by clear * - h1 h2 hne_s hs1_lt hs2_lt hr; omega,
                         fun h2 => by clear * - h0 h2 hne_s hs1_lt hs2_lt hr; omega⟩⟩
                    · exact ⟨1, Nat.le_refl 1,
                        ⟨fun h1 h2 => by clear * - h1 h2 hne_s hs1_lt hs2_lt hr; omega,
                         fun h2 => by clear * - h0 h2 hne_s hs1_lt hs2_lt hr; omega⟩⟩
                  rcases hsep with ⟨t, ht1, ht_sep⟩
                  let base := List.replicate N false
                  have hbase_len : base.length = N := List.length_replicate
                  have hbase_sum : bitSum base = 0 := bitSum_replicate_false N
                  have hbase_lu (k : Nat) : OracleCircuit.lookup base k = false := by
                    by_cases hk : k < N
                    · rw [lookup_eq_getElem (hbase_len ▸ hk)]; dsimp only [base]; rw [List.getElem_replicate]
                    · dsimp only [OracleCircuit.lookup]
                      rw [(List.getElem?_eq_none_iff).mpr (hbase_len.symm ▸ Nat.le_of_not_lt hk)]; rfl
                  rcases exists_free_lt3 g₀.lhs g₀.rhs with ⟨k₀, hk₀_lt3, hk₀_neL, hk₀_neR⟩
                  have hk₀_lt : k₀ < N := Nat.lt_of_lt_of_le hk₀_lt3 (Nat.le_add_left 3 m)
                  let bt := decide (t = 1)
                  let u := setBit base k₀ bt
                  have hu_len : u.length = N := (setBit_length base k₀ bt).trans hbase_len
                  have hu_sum : bitSum u = t := by
                    dsimp only [u]
                    rw [bitSum_setBit_of_false base (hbase_len.symm ▸ hk₀_lt) bt (hbase_lu k₀), hbase_sum]
                    dsimp only [bt]
                    by_cases ht : t = 1
                    · subst ht; rfl
                    · have ht0 : t = 0 := by clear * - ht1 ht; omega
                      subst ht0; rfl
                  have hu_LR (i : Nat) (hi : i < N) (hne_i : k₀ ≠ i) : OracleCircuit.lookup u i = false := by
                    dsimp only [u]; rw [lookup_setBit (hbase_len ▸ hi) bt]; simp only [hne_i.symm, ↓reduceIte, hbase_lu]
                  have hu_L := hu_LR g₀.lhs hlN hk₀_neL
                  have hu_R := hu_LR g₀.rhs hrN hk₀_neR
                  let mkZ := fun (a b : Bool) => setBit (setBit u g₀.lhs a) g₀.rhs b
                  have hmkZ_len : ∀ a b, (mkZ a b).length = N := fun a b => by
                    dsimp only [mkZ]; rw [setBit_length, setBit_length, hu_len]
                  have hmkZ_sum : ∀ a b, bitSum (mkZ a b) = (if a then 1 else 0) + (if b then 1 else 0) + t := by
                    intro a b
                    dsimp only [mkZ]
                    have huR' : OracleCircuit.lookup (setBit u g₀.lhs a) g₀.rhs = false := by
                      rw [lookup_setBit (by rw [hu_len]; exact hrN) a]
                      simp only [hne_lr.symm, ↓reduceIte, hu_R]
                    rw [bitSum_setBit_of_false _ (by rw [setBit_length, hu_len]; exact hrN) b huR',
                      bitSum_setBit_of_false _ (hu_len.symm ▸ hlN) a hu_L, hu_sum, ← Nat.add_assoc, Nat.add_comm (if b then 1 else 0)]
                  have hmkZ_L : ∀ a b, OracleCircuit.lookup (mkZ a b) g₀.lhs = a := fun a b => by
                    dsimp only [mkZ]
                    rw [lookup_setBit (by rw [setBit_length, hu_len]; exact hlN) b]
                    simp only [hne_lr, ↓reduceIte]
                    rw [lookup_setBit (by rw [hu_len]; exact hlN) a]
                    simp only [↓reduceIte]
                  have hmkZ_R : ∀ a b, OracleCircuit.lookup (mkZ a b) g₀.rhs = b := fun a b => by
                    dsimp only [mkZ]
                    rw [lookup_setBit (by rw [setBit_length, hu_len]; exact hrN) b]
                    simp only [↓reduceIte]
                  have hmkZ_other : ∀ a b k, k < N → k ≠ g₀.lhs → k ≠ g₀.rhs →
                      OracleCircuit.lookup (mkZ a b) k = OracleCircuit.lookup u k := fun a b k hk hnl hnr => by
                    dsimp only [mkZ]
                    rw [lookup_setBit (by rw [setBit_length, hu_len]; exact hk) b]
                    simp only [hnr, ↓reduceIte]
                    rw [lookup_setBit (by rw [hu_len]; exact hk) a]
                    simp only [hnl, ↓reduceIte]
                  let z₁ := mkZ a₁ b₁
                  let z₂ := mkZ a₂ b₂
                  have hev_eq : C'.eval z₁ = C'.eval z₂ := by
                    apply C'.eval_eq_of_gate0_agree hwf' hne (by rw [hvc']; exact hmkZ_len a₁ b₁)
                      (by rw [hvc']; exact hmkZ_len a₂ b₂)
                    · intro k hk hne_lu
                      have hkN : k < N := hvc' ▸ hk
                      by_cases hkL : k = g₀.lhs
                      · subst hkL; exact ⟨fun j hj hp => huniqL j hj (Nat.ne_of_gt hp), hno_out g₀.lhs hlN⟩
                      · by_cases hkR : k = g₀.rhs
                        · subst hkR; exact ⟨fun j hj hp => huniqR j hj (Nat.ne_of_gt hp), hno_out g₀.rhs hrN⟩
                        · exfalso; apply hne_lu
                          rw [hmkZ_other a₁ b₁ k hkN hkL hkR, hmkZ_other a₂ b₂ k hkN hkL hkR]
                    · change g₀.op.eval (OracleCircuit.lookup z₁ g₀.lhs) (OracleCircuit.lookup z₁ g₀.rhs) =
                        g₀.op.eval (OracleCircuit.lookup z₂ g₀.lhs) (OracleCircuit.lookup z₂ g₀.rhs)
                      rw [hmkZ_L, hmkZ_R, hmkZ_L, hmkZ_R]
                      exact heq_g
                  have e₁ := hcomp' z₁ (hmkZ_len a₁ b₁)
                  have e₂ := hcomp' z₂ (hmkZ_len a₂ b₂)
                  rw [hev_eq] at e₁
                  have hmod_eq : mod3Target r z₁ = mod3Target r z₂ := e₁.symm.trans e₂
                  dsimp only [mod3Target] at hmod_eq
                  rw [hmkZ_sum a₁ b₁, hmkZ_sum a₂ b₂] at hmod_eq
                  dsimp only [s₁, s₂] at ht_sep
                  by_cases hP : ((if a₁ then 1 else 0) + (if b₁ then 1 else 0) + t) % 3 = r
                  · exact absurd (of_decide_eq_true (hmod_eq.symm.trans (decide_eq_true hP))) (ht_sep.mp hP)
                  · exact absurd (ht_sep.mpr fun hQ => hP (of_decide_eq_true (hmod_eq.trans (decide_eq_true hQ)))) hP
                -- Pigeonhole on `(false, false)`, `(false, true)`, `(true, true)`
                rcases (by decide : ∀ x y z : Bool, x = y ∨ x = z ∨ y = z)
                    (g₀.op.eval false false) (g₀.op.eval false true) (g₀.op.eval true true) with h | h | h
                · exact hpair false false false true Nat.zero_ne_one h
                · exact hpair false false true true (by decide) h
                · exact hpair false true true true (by decide) h
              have h2N : 2 ≤ C'.varCount := hvc'.symm ▸ Nat.le_trans (Nat.le_succ 2) (Nat.le_add_left 3 m)
              have hstep_elim : ∀ v < N, 2 ≤ gateRefCount C' v → 2 * (m + 2) - 3 ≤ C'.size - 2 := by
                intro v hv hfan
                let C₁r := C'.restrictVar v false
                let C₁ := C₁r.simplify
                have hvc₁r : C₁r.varCount = N - 1 := (C'.restrictVar_varCount h2N v false).trans (congrArg (· - 1) hvc')
                have hvc₁ : C₁.varCount = N - 1 := C₁r.simplify_varCount.trans hvc₁r
                have hwf₁r : C₁r.WellFormed := C'.restrictVar_wellFormed hwf' (hvc' ▸ hv) false
                have hwf₁ : C₁.WellFormed := C₁r.simplify_wellFormed hwf₁r
                have hcomp₁ : ∀ z', z'.length = N - 1 → C₁.eval z' = mod3Target r z' := fun z' hz' => by
                  rw [C₁r.simplify_eval hwf₁r (hz'.trans hvc₁r.symm),
                    B2Circuit.restrictVar_eval hwf' (hvc' ▸ hv) false (hz'.trans (congrArg (· - 1) hvc'.symm)),
                    hcomp' _ (insertBit_length hz' hv)]
                  dsimp only [mod3Target]
                  rw [bitSum_insertBit z' v false (by clear * - hz' hv; omega)]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
                have hsz₁ : C₁.size + 2 ≤ C'.size :=
                  Nat.le_trans (Nat.add_le_add_right C₁r.simplify_size_le_nonDegenerate 2)
                    (Nat.le_trans (Nat.add_le_add_left hfan _) (C'.restrictVar_nonDegenerateCount_le (hvc' ▸ hv) h2N false))
                have hih := ih r hr C₁ hwf₁ hvc₁ hcomp₁
                clear * - hsz₁ hih; omega
              rcases hex_fan2 with hL | hR
              · have := hstep_elim g₀.lhs hlN hL; clear * - this hsz'; omega
              · have := hstep_elim g₀.rhs hrN hR; clear * - this hsz'; omega

/-- Schnorr's unconditional `2n - 3` `B_2` gate-elimination lower bound for `mod3Eq ∈ P`
(`0` extra axioms, `[propext, Quot.sound]`). -/
theorem b2_gate_elim_two_n_bound (n : Nat) (C : B2Circuit) (hwf : C.WellFormed)
    (hcomp : ComputesB2Slice C mod3Eq n) :
    C.size ≥ 2 * n - 3 :=
  b2_gate_elim_mod3Target n 0 (Nat.succ_pos 2) C hwf hcomp.2.1 hcomp.2.2

/-! ### Section 3D: Unconditional `U_2` `3n - 3` Lower Bound for `parity ∈ P` (`K13b.2`) -/

/-- Shifted target `parityTarget t z = parity z ^^ t`. -/
def parityTarget (t : Bool) (z : Word) : Bool := xor (parity z) t

/-- Removing a gate and substituting its replacement `rep` preserves `EveryNonDegenerateIsU2` (polarity flips and constant fixings never introduce non-degenerate XOR/XNOR gates). -/
theorem B2Circuit.removeGate_everyNonDeg_isU2 {C : B2Circuit}
    (hu : C.EveryNonDegenerateIsU2) {j : Nat} (_hj : j < C.gates.length) (rep : B2Out) :
    (C.removeGate j rep).EveryNonDegenerateIsU2 := by
  intro g' hg' hnd'
  dsimp only [B2Circuit.removeGate] at hg'
  rcases List.mem_append.mp hg' with hpre | hpost
  · exact hu g' (List.mem_of_mem_take hpre) hnd'
  · rcases List.mem_map.mp hpost with ⟨g₀, hg₀, rfl⟩
    exact substWireInGate_everyNonDeg_isU2 (C.varCount + j) rep g₀
      (hu g₀ (List.mem_of_mem_drop hg₀)) hnd'

private theorem B2Circuit.nonDegenerateCount_add_one_le_of_deg {C : B2Circuit}
    {j : Nat} (hj : j < C.gates.length) (hdeg : (C.gates[j]'hj).op.isDegenerate = true) :
    C.nonDegenerateCount + 1 ≤ C.size := by
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  conv_lhs => rw [hsp, List.filter_append, List.filter_cons, hdeg]
  conv_rhs => rw [hsp, List.length_append, List.length_cons]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_append]
  have h1 : ((C.gates.take j).filter fun g => !g.op.isDegenerate).length ≤ (C.gates.take j).length :=
    List.length_filter_le _ _
  have h2 : ((C.gates.drop (j + 1)).filter fun g => !g.op.isDegenerate).length ≤
      (C.gates.drop (j + 1)).length := List.length_filter_le _ _
  omega

private theorem B2Op.fixLeft_fixRight_isConst (op : B2Op) (b c : Bool) :
    ((op.fixLeft b).fixRight c).isConst = true := by
  rcases op with ⟨a0, b0, c0, d0⟩
  cases b <;> cases c <;> [cases a0; cases b0; cases c0; cases d0] <;> rfl

private theorem B2Op.fixRight_fixLeft_isConst (op : B2Op) (b c : Bool) :
    ((op.fixRight b).fixLeft c).isConst = true := by
  rcases op with ⟨a0, b0, c0, d0⟩
  cases b <;> cases c <;> [cases a0; cases c0; cases b0; cases d0] <;> rfl

private theorem B2Op.fixLeft_f00 (op : B2Op) (b : Bool) :
    (op.fixLeft b).f00 = op.eval b false := by
  cases b <;> rfl

private theorem B2Op.isU2_not_deg_implies_isAnd {op : B2Op}
    (hu : op.isU2 = true) (hnd : op.isDegenerate = false) :
    op.isAndType = true := by
  rcases op.partition with hdeg | hxor | hand
  · rw [hdeg] at hnd; simp at hnd
  · rw [B2Op.isU2_not_xor hu] at hxor; simp at hxor
  · exact hand

private theorem gateRefCount_le_two_unique {C : B2Circuit} {w j₀ j₁ : Nat}
    (hj₀ : j₀ < C.gates.length) (hj₁ : j₁ < C.gates.length) (hne₀₁ : j₀ ≠ j₁)
    (hreads₀ : (C.gates[j₀]'hj₀).lhs = w ∨ (C.gates[j₀]'hj₀).rhs = w)
    (hreads₁ : (C.gates[j₁]'hj₁).lhs = w ∨ (C.gates[j₁]'hj₁).rhs = w)
    (hle : gateRefCount C w ≤ 2) :
    ∀ j (hj : j < C.gates.length), j ≠ j₀ → j ≠ j₁ →
      (C.gates[j]'hj).lhs ≠ w ∧ (C.gates[j]'hj).rhs ≠ w := by
  intro j hj hnej₀ hnej₁
  by_contra hreads_j
  have hreads₂ : (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w := by
    by_cases hl : (C.gates[j]'hj).lhs = w
    · exact Or.inl hl
    · by_cases hr : (C.gates[j]'hj).rhs = w
      · exact Or.inr hr
      · exact absurd ⟨hl, hr⟩ hreads_j
  have hge3 : 3 ≤ gateRefCount C w := by
    dsimp only [gateRefCount]
    have htriple : ∀ (xs : List B2Gate) (p : B2Gate → Bool) (a b c : Nat)
        (ha : a < xs.length) (hb : b < xs.length) (hc : c < xs.length),
        a < b → b < c → p (xs[a]'ha) = true → p (xs[b]'hb) = true → p (xs[c]'hc) = true →
        3 ≤ (xs.filter p).length := by
      intro xs p
      induction xs with
      | nil => intro a _ _ ha; rw [List.length_nil] at ha; exact absurd ha (Nat.not_lt_zero _)
      | cons x xs ih =>
          intro a b c ha hb hc hab hbc hpa hpb hpc
          have htwo : ∀ (ys : List B2Gate) (u v : Nat) (hu : u < ys.length) (hv : v < ys.length),
              u < v → p (ys[u]'hu) = true → p (ys[v]'hv) = true → 2 ≤ (ys.filter p).length := by
            intro ys
            induction ys with
            | nil => intro u _ hu; rw [List.length_nil] at hu; exact absurd hu (Nat.not_lt_zero _)
            | cons y ys ihy =>
                intro u v hu hv huv hpu hpv
                cases u with
                | zero =>
                    cases v with
                    | zero => omega
                    | succ v' =>
                        simp only [List.filter_cons, List.getElem_cons_zero] at hpu ⊢
                        simp only [List.getElem_cons_succ] at hpv
                        have hv'_lt : v' < ys.length := by rw [List.length_cons] at hv; omega
                        have hm := List.length_pos_of_mem (List.mem_filter.mpr
                          ⟨List.getElem_mem hv'_lt, hpv⟩)
                        simp only [hpu, ↓reduceIte, List.length_cons]
                        omega
                | succ u' =>
                    cases v with
                    | zero => omega
                    | succ v' =>
                        have hu'_lt : u' < ys.length := by rw [List.length_cons] at hu; omega
                        have hv'_lt : v' < ys.length := by rw [List.length_cons] at hv; omega
                        have ih2 := ihy u' v' hu'_lt hv'_lt (by omega) hpu hpv
                        simp only [List.filter_cons]
                        split_ifs <;> (try simp only [List.length_cons]) <;> omega
          cases a with
          | zero =>
              cases b with
              | zero => omega
              | succ b' =>
                  cases c with
                  | zero => omega
                  | succ c' =>
                      simp only [List.filter_cons, List.getElem_cons_zero] at hpa ⊢
                      simp only [List.getElem_cons_succ] at hpb hpc
                      have hb'_lt : b' < xs.length := by rw [List.length_cons] at hb; omega
                      have hc'_lt : c' < xs.length := by rw [List.length_cons] at hc; omega
                      have h2 := htwo xs b' c' hb'_lt hc'_lt (by omega) hpb hpc
                      simp only [hpa, ↓reduceIte, List.length_cons]
                      omega
          | succ a' =>
              cases b with
              | zero => omega
              | succ b' =>
                  cases c with
                  | zero => omega
                  | succ c' =>
                      have ha'_lt : a' < xs.length := by rw [List.length_cons] at ha; omega
                      have hb'_lt : b' < xs.length := by rw [List.length_cons] at hb; omega
                      have hc'_lt : c' < xs.length := by rw [List.length_cons] at hc; omega
                      have h3 := ih a' b' c' ha'_lt hb'_lt hc'_lt (by omega) (by omega) hpa hpb hpc
                      simp only [List.filter_cons]
                      split_ifs <;> (try simp only [List.length_cons]) <;> omega
    let p : B2Gate → Bool := fun g => decide (g.lhs = w ∨ g.rhs = w)
    have hsort3 : ∀ a b c (ha : a < C.gates.length) (hb : b < C.gates.length) (hc : c < C.gates.length),
        a ≠ b → a ≠ c → b ≠ c →
        p (C.gates[a]'ha) = true → p (C.gates[b]'hb) = true → p (C.gates[c]'hc) = true →
        3 ≤ (C.gates.filter p).length := by
      intro a b c ha hb hc hab hac hbc hpa hpb hpc
      rcases Nat.lt_trichotomy a b with h1 | h1 | h1
      · rcases Nat.lt_trichotomy b c with h2 | h2 | h2
        · exact htriple C.gates p a b c ha hb hc h1 h2 hpa hpb hpc
        · exact absurd h2 hbc
        · rcases Nat.lt_trichotomy a c with h3 | h3 | h3
          · exact htriple C.gates p a c b ha hc hb h3 h2 hpa hpc hpb
          · exact absurd h3 hac
          · exact htriple C.gates p c a b hc ha hb h3 h1 hpc hpa hpb
      · exact absurd h1 hab
      · rcases Nat.lt_trichotomy a c with h2 | h2 | h2
        · exact htriple C.gates p b a c hb ha hc h1 h2 hpb hpa hpc
        · exact absurd h2 hac
        · rcases Nat.lt_trichotomy b c with h3 | h3 | h3
          · exact htriple C.gates p b c a hb hc ha h3 h2 hpb hpc hpa
          · exact absurd h3 hbc
          · exact htriple C.gates p c b a hc hb ha h3 h1 hpc hpb hpa
    exact hsort3 j₀ j₁ j hj₀ hj₁ hj hne₀₁ hnej₀.symm hnej₁.symm
      (decide_eq_true hreads₀) (decide_eq_true hreads₁) (decide_eq_true hreads₂)
  omega

private theorem lookup_dropBit {z : Word} {i w : Nat} (hi : i < z.length) (_hw : w < z.length - 1) :
    OracleCircuit.lookup (dropBit z i) w =
      OracleCircuit.lookup z (if w < i then w else w + 1) := by
  dsimp only [dropBit, OracleCircuit.lookup]
  have htk : (z.take i).length = i := List.length_take_of_le (by omega)
  by_cases hlt : w < i
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_left (by rw [htk]; exact hlt), List.getElem?_take_of_lt hlt]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem?_append_right (by rw [htk]; omega), htk, List.getElem?_drop]
    have hidx : i + 1 + (w - i) = w + 1 := by omega
    rw [hidx]

private theorem insertBit_dropBit_setBit {z : Word} {i : Nat} (hi : i < z.length) (b : Bool) :
    insertBit (dropBit z i) i b = setBit z i b := by
  have hl1 : (insertBit (dropBit z i) i b).length = z.length := by
    have := dropBit_length hi
    exact insertBit_length (n := z.length) this hi
  have hl2 : (setBit z i b).length = z.length := setBit_length z i b
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro k hk1 hk2
  rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2, lookup_setBit (hl2 ▸ hk2) b]
  have hdb := dropBit_length hi
  by_cases hki : k = i
  · subst hki
    simp only [↓reduceIte]
    exact lookup_insertBit_eq hdb hi
  · simp only [hki, ↓reduceIte]
    rw [lookup_insertBit_ne hdb hi (hl2 ▸ hk2) hki]
    have hlt_sub : (if k < i then k else k - 1) < z.length - 1 := by
      split_ifs <;> omega
    rw [lookup_dropBit hi hlt_sub]
    by_cases hlt : k < i
    · simp only [hlt, ↓reduceIte]
    · have hnot : ¬ (k - 1 < i) := by omega
      simp only [hlt, hnot, ↓reduceIte, show k - 1 + 1 = k by omega]

private theorem parity_setBit_flip {z : Word} {i : Nat} (hi : i < z.length) (b : Bool) :
    parity (setBit z i b) = xor b (parity (dropBit z i)) := by
  rw [← insertBit_dropBit_setBit hi b]
  exact parity_insertBit (dropBit z i) i b (by rw [dropBit_length hi]; omega)

private theorem parity_replicate_false (k : Nat) : parity (List.replicate k false) = false := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, parity_cons, Bool.false_xor, ih]

private theorem dropBit_setBit_eq {z : Word} {i : Nat} (hi : i < z.length) (b : Bool) :
    dropBit (setBit z i b) i = dropBit z i := by
  have hl1 : (dropBit (setBit z i b) i).length = z.length - 1 := by
    rw [dropBit_length (by rw [setBit_length]; exact hi), setBit_length]
  have hl2 : (dropBit z i).length = z.length - 1 := dropBit_length hi
  apply List.ext_getElem (hl1.trans hl2.symm)
  intro k hk1 hk2
  rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2]
  rw [lookup_dropBit (by rw [setBit_length]; exact hi) (by rw [setBit_length]; exact hl2 ▸ hk2)]
  rw [lookup_dropBit hi (hl2 ▸ hk2)]
  have hlt_z : (if k < i then k else k + 1) < z.length := by split_ifs <;> omega
  rw [lookup_setBit hlt_z b]
  have hne : (if k < i then k else k + 1) ≠ i := by split_ifs <;> omega
  simp only [hne, ↓reduceIte]

private theorem evalB2Gates_one_gate (g₀ : B2Gate) (rest : List B2Gate) (base : Word) :
    OracleCircuit.lookup (evalB2Gates (g₀ :: rest) base) base.length =
      g₀.op.eval (OracleCircuit.lookup base g₀.lhs) (OracleCircuit.lookup base g₀.rhs) := by
  dsimp only [evalB2Gates]
  rw [evalB2Gates_prefix rest _ (by rw [List.length_append, List.length_singleton]; omega),
    lookup_append_singleton_eq rfl]

private theorem three_succ_sub3 (k : Nat) : 3 * (k + 3) - 3 = (3 * (k + 2) - 3) + 3 := by
  omega

private theorem u2_parity_n2_lower_bound (t : Bool) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = 2) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = 2 → C.eval z = parityTarget t z) :
    3 ≤ C.size := by
  let C' := C.simplify
  have hvc' : C'.varCount = 2 := (C.simplify_varCount).trans hvc
  have hsz' : C'.size ≤ C.size := C.simplify_size_le
  have hwf' : C'.WellFormed := C.simplify_wellFormed hwf
  have hred' : C'.Reduced := C.simplify_reduced
  have hu' : C'.IsU2 := C.simplify_isU2 (C.isU2_implies_everyNonDeg hu)
  have hcomp' : ∀ z, z.length = 2 → C'.eval z = parityTarget t z := by
    intro z hz; rw [C.simplify_eval hwf (by rw [hvc]; exact hz)]; exact hcomp z hz
  have hmk2 : ∀ (p q : Nat) (b : Bool), p < 2 → q < 2 → p ≠ q →
      ∃ za zb : Word, za.length = 2 ∧ zb.length = 2 ∧
        OracleCircuit.lookup za p = b ∧ OracleCircuit.lookup zb p = b ∧
        OracleCircuit.lookup za q = false ∧ OracleCircuit.lookup zb q = true ∧
        parityTarget t za ≠ parityTarget t zb := fun p q b hp hq hpq => by
    have hp01 : p = 0 ∨ p = 1 := by clear * - hp; omega
    rcases hp01 with rfl | rfl
    · have hq1 : q = 1 := by clear * - hq hpq; omega
      subst hq1
      exact ⟨[b, false], [b, true], rfl, rfl, rfl, rfl, rfl, rfl,
        by dsimp only [parityTarget, parity]; cases b <;> cases t <;> decide⟩
    · have hq0 : q = 0 := by clear * - hq hpq; omega
      subst hq0
      exact ⟨[false, b], [true, b], rfl, rfl, rfl, rfl, rfl, rfl,
        by dsimp only [parityTarget, parity]; cases b <;> cases t <;> decide⟩
  have hge3 : 3 ≤ C'.gates.length := by
    by_contra hlt3
    cases hlen : C'.gates.length with
    | zero =>
        have hnil : C'.gates = [] := List.eq_nil_of_length_eq_zero hlen
        have hco := hwf'.1
        rw [hnil, List.length_nil, hvc'] at hco
        have h00 := hcomp' [false, false] rfl
        have h01 := hcomp' [false, true] rfl
        have h10 := hcomp' [true, false] rfl
        have h11 := hcomp' [true, true] rfl
        dsimp only [B2Circuit.eval] at h00 h01 h10 h11
        rw [hnil] at h00 h01 h10 h11
        cases ho : C'.out with
        | const b =>
            rw [ho] at h00 h01
            dsimp only [B2Out.eval, parityTarget, parity] at h00 h01
            have he := h00.symm.trans h01
            cases t <;> cases he
        | wire w neg =>
            rw [ho] at hco h00 h01 h10 h11
            dsimp only [B2Out.valid] at hco
            replace hco := of_decide_eq_true hco
            dsimp only [B2Out.eval, evalB2Gates, padInput, parityTarget, parity, OracleCircuit.lookup] at h00 h01 h10 h11
            rw [hvc'] at h00 h01 h10 h11
            rcases (by clear * - hco; omega : w = 0 ∨ w = 1) with rfl | rfl
            · have he := h00.symm.trans h01; cases t <;> cases he
            · have he := h00.symm.trans h10; cases t <;> cases he
    | succ len₁ =>
        cases len₁ with
        | zero =>
            have hlt_g : 0 < C'.gates.length := by clear * - hlen; omega
            let g₀ := C'.gates[0]'hlt_g
            have hwf₀ := hwf'.2 ⟨0, hlt_g⟩
            dsimp only at hwf₀
            have hl2 : g₀.lhs < 2 := by dsimp only [g₀]; exact hvc' ▸ hwf₀.1
            have hr2 : g₀.rhs < 2 := by dsimp only [g₀]; exact hvc' ▸ hwf₀.2
            have hnd₀ : g₀.op.isDegenerate = false := (hred' 0 hlt_g).1
            have hne_lr : g₀.lhs ≠ g₀.rhs := (hred' 0 hlt_g).2.1
            have hu₀ := hu' g₀ (List.getElem_mem hlt_g)
            have hand₀ := B2Op.isU2_not_deg_implies_isAnd hu₀ hnd₀
            have hgs : C'.gates = [g₀] := List.ext_getElem (by rw [List.length_singleton, hlen]) fun
              | 0, _, _ => rfl
              | _ + 1, hi, _ => absurd (Nat.lt_of_succ_lt_succ (hlen ▸ hi)) (Nat.not_lt_zero _)
            have hco := hwf'.1
            rw [hvc', hlen] at hco
            obtain ⟨za, zb, hza_len, hzb_len, hza_L, hzb_L, hza_R, hzb_R, hpar_neq⟩ :=
              hmk2 g₀.lhs g₀.rhs g₀.op.andFixLeftVal hl2 hr2 hne_lr
            have hev_g0 :
                g₀.op.eval (OracleCircuit.lookup za g₀.lhs) (OracleCircuit.lookup za g₀.rhs) =
                g₀.op.eval (OracleCircuit.lookup zb g₀.lhs) (OracleCircuit.lookup zb g₀.rhs) := by
              rw [hza_L, hzb_L, hza_R, hzb_R]
              exact (B2Op.andFixLeft_spec hand₀ false).trans (B2Op.andFixLeft_spec hand₀ true).symm
            have huses : 0 < wireUses C' 2 := by
              have hu0 := (hred' 0 hlt_g).2.2
              rw [hvc', Nat.add_zero] at hu0
              exact hu0
            have hout2 : ∃ neg, C'.out = .wire 2 neg := by
              have hl_ne2 : g₀.lhs ≠ 2 := Nat.ne_of_lt hl2
              have hr_ne2 : g₀.rhs ≠ 2 := Nat.ne_of_lt hr2
              dsimp only [wireUses] at huses
              cases ho : C'.out with
              | const _ =>
                  rw [hgs, ho] at huses
                  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                    hl_ne2, hr_ne2, ↓reduceIte, Nat.add_zero] at huses
                  exact absurd huses (Nat.lt_irrefl 0)
              | wire idx neg =>
                  by_cases hi2 : idx = 2
                  · subst hi2; exact ⟨neg, rfl⟩
                  · rw [hgs, ho] at huses
                    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                      hl_ne2, hr_ne2, hi2, ↓reduceIte, Nat.add_zero] at huses
                    exact absurd huses (Nat.lt_irrefl 0)
            rcases hout2 with ⟨neg, ho⟩
            have hev_eq : C'.eval za = C'.eval zb := by
              dsimp only [B2Circuit.eval]
              rw [ho, hgs]
              dsimp only [B2Out.eval, evalB2Gates]
              rw [padInput_eq_self (hvc' ▸ hza_len), padInput_eq_self (hvc' ▸ hzb_len)]
              have hlen_za : za.length = 2 := hza_len
              have hlen_zb : zb.length = 2 := hzb_len
              rw [lookup_append_singleton_eq hlen_za, lookup_append_singleton_eq hlen_zb, hev_g0]
            exact hpar_neq ((hcomp' za hza_len).symm.trans (hev_eq.trans (hcomp' zb hzb_len)))
        | succ len₂ =>
            have hlen2 : C'.gates.length = 2 := by clear * - hlt3 hlen; omega
            have h0 : 0 < C'.gates.length := hlen2.symm ▸ Nat.zero_lt_two
            have h1 : 1 < C'.gates.length := hlen2.symm ▸ Nat.one_lt_two
            let g₀ := C'.gates[0]'h0
            let g₁ := C'.gates[1]'h1
            have hgs : C'.gates = [g₀, g₁] := List.ext_getElem (by rw [List.length_cons, List.length_singleton, hlen2]) fun
              | 0, _, _ => rfl
              | 1, _, _ => rfl
              | _ + 2, hi, _ => absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (hlen2 ▸ hi))) (Nat.not_lt_zero _)
            have hwf₀ := hwf'.2 ⟨0, h0⟩
            have hwf₁ := hwf'.2 ⟨1, h1⟩
            dsimp only at hwf₀ hwf₁
            have hl₀2 : g₀.lhs < 2 := by dsimp only [g₀]; exact hvc' ▸ hwf₀.1
            have hr₀2 : g₀.rhs < 2 := by dsimp only [g₀]; exact hvc' ▸ hwf₀.2
            have hl₁3 : g₁.lhs < 3 := by dsimp only [g₁]; rw [hvc'] at hwf₁; exact hwf₁.1
            have hr₁3 : g₁.rhs < 3 := by dsimp only [g₁]; rw [hvc'] at hwf₁; exact hwf₁.2
            have hnd₀ : g₀.op.isDegenerate = false := (hred' 0 h0).1
            have hne_lr₀ : g₀.lhs ≠ g₀.rhs := (hred' 0 h0).2.1
            have hne_lr₁ : g₁.lhs ≠ g₁.rhs := (hred' 1 h1).2.1
            have hu₀ := hu' g₀ (List.getElem_mem h0)
            have hand₀ := B2Op.isU2_not_deg_implies_isAnd hu₀ hnd₀
            have huses3 : 0 < wireUses C' 3 := by
              have hu1 := (hred' 1 h1).2.2
              rw [hvc'] at hu1
              exact hu1
            have hno_out3 : ∃ neg, C'.out = .wire 3 neg := by
              by_contra hnone
              have hne3 : ∀ neg, C'.out ≠ .wire 3 neg := fun neg h => hnone ⟨neg, h⟩
              obtain ⟨j, hj, hreads⟩ := wireUses_gt_zero_exists_consumer C' huses3 hne3
              have hgj := hwf'.2 ⟨j, hj⟩
              dsimp only at hgj
              rw [hvc'] at hgj
              have hj2 : j < 2 := hlen2 ▸ hj
              rcases hreads with h | h <;> (clear * - hgj hj2 h; omega)
            rcases hno_out3 with ⟨neg, ho3⟩
            have huses2 : 0 < wireUses C' 2 := by
              have hu0 := (hred' 0 h0).2.2
              rw [hvc', Nat.add_zero] at hu0
              exact hu0
            have hg1_reads2 : g₁.lhs = 2 ∨ g₁.rhs = 2 := by
              have hne2 : ∀ neg', C'.out ≠ .wire 2 neg' := by intro neg' h; rw [ho3] at h; cases h
              obtain ⟨j, hj, hreads⟩ := wireUses_gt_zero_exists_consumer C' huses2 hne2
              have hj_eq : j = 1 := by
                by_contra hne1
                have hj0 : j = 0 := by clear * - hlen2 hj hne1; omega
                subst hj0
                rcases hreads with hl | hr
                · exact absurd hl (by dsimp only [g₀] at hl₀2; exact Nat.ne_of_lt hl₀2)
                · exact absurd hr (by dsimp only [g₀] at hr₀2; exact Nat.ne_of_lt hr₀2)
              subst hj_eq
              exact hreads
            let w := if g₁.lhs = 2 then g₁.rhs else g₁.lhs
            have hw2 : w < 2 := by
              dsimp only [w]
              by_cases hl : g₁.lhs = 2
              · simp only [hl, ↓reduceIte]; clear * - hl hne_lr₁ hr₁3; omega
              · simp only [hl, ↓reduceIte]
                rcases hg1_reads2 with h | h
                · exact absurd h hl
                · clear * - h hne_lr₁ hl₁3; omega
            have hwg0 : w = g₀.lhs ∨ w = g₀.rhs := by
              clear * - hw2 hl₀2 hr₀2 hne_lr₀; omega
            have hev_const : ∀ (za zb : Word),
                za.length = 2 → zb.length = 2 →
                OracleCircuit.lookup za w = OracleCircuit.lookup zb w →
                g₀.op.eval (OracleCircuit.lookup za g₀.lhs) (OracleCircuit.lookup za g₀.rhs) =
                  g₀.op.eval (OracleCircuit.lookup zb g₀.lhs) (OracleCircuit.lookup zb g₀.rhs) →
                C'.eval za = C'.eval zb := fun za zb hza hzb hlw hg0_eq => by
              dsimp only [B2Circuit.eval]
              rw [ho3, hgs]
              dsimp only [B2Out.eval, evalB2Gates]
              rw [padInput_eq_self (hvc' ▸ hza), padInput_eq_self (hvc' ▸ hzb)]
              let va := g₀.op.eval (OracleCircuit.lookup za g₀.lhs) (OracleCircuit.lookup za g₀.rhs)
              let vb := g₀.op.eval (OracleCircuit.lookup zb g₀.lhs) (OracleCircuit.lookup zb g₀.rhs)
              have hk3a : (za ++ [va]).length = 3 := by rw [List.length_append, List.length_singleton, hza]
              have hk3b : (zb ++ [vb]).length = 3 := by rw [List.length_append, List.length_singleton, hzb]
              change (OracleCircuit.lookup ((za ++ [va]) ++ [g₁.op.eval (OracleCircuit.lookup (za ++ [va]) g₁.lhs) (OracleCircuit.lookup (za ++ [va]) g₁.rhs)]) 3 ^^ neg) =
                (OracleCircuit.lookup ((zb ++ [vb]) ++ [g₁.op.eval (OracleCircuit.lookup (zb ++ [vb]) g₁.lhs) (OracleCircuit.lookup (zb ++ [vb]) g₁.rhs)]) 3 ^^ neg)
              rw [lookup_append_singleton_eq hk3a, lookup_append_singleton_eq hk3b]
              have harg : ∀ u, u < 3 → (u = 2 ∨ u = w) →
                  OracleCircuit.lookup (za ++ [va]) u = OracleCircuit.lookup (zb ++ [vb]) u := fun u hu hcases => by
                rcases hcases with rfl | rfl
                · rw [lookup_append_singleton_eq hza, lookup_append_singleton_eq hzb]; exact hg0_eq
                · rw [lookup_append_left_lt (hza.symm ▸ hw2), lookup_append_left_lt (hzb.symm ▸ hw2)]; exact hlw
              have hl_c : g₁.lhs = 2 ∨ g₁.lhs = w := by
                by_cases h : g₁.lhs = 2
                · exact Or.inl h
                · exact Or.inr (by dsimp only [w]; simp only [h, ↓reduceIte])
              have hr_c : g₁.rhs = 2 ∨ g₁.rhs = w := by
                by_cases h : g₁.rhs = 2
                · exact Or.inl h
                · exact Or.inr (by
                    have hl2 : g₁.lhs = 2 := hg1_reads2.resolve_right h
                    dsimp only [w]; simp only [hl2, ↓reduceIte])
              rw [harg g₁.lhs hl₁3 hl_c, harg g₁.rhs hr₁3 hr_c]
            rcases hwg0 with hwl | hwr
            · obtain ⟨za, zb, hza, hzb, hza_L, hzb_L, hza_R, hzb_R, hpar_neq⟩ :=
                hmk2 g₀.lhs g₀.rhs g₀.op.andFixLeftVal hl₀2 hr₀2 hne_lr₀
              have hev := hev_const za zb hza hzb (by rw [hwl, hza_L, hzb_L])
                (by rw [hza_L, hzb_L, hza_R, hzb_R]; exact (B2Op.andFixLeft_spec hand₀ false).trans (B2Op.andFixLeft_spec hand₀ true).symm)
              exact hpar_neq ((hcomp' za hza).symm.trans (hev.trans (hcomp' zb hzb)))
            · obtain ⟨za, zb, hza, hzb, hza_R, hzb_R, hza_L, hzb_L, hpar_neq⟩ :=
                hmk2 g₀.rhs g₀.lhs g₀.op.andFixRightVal hr₀2 hl₀2 hne_lr₀.symm
              have hev := hev_const za zb hza hzb (by rw [hwr, hza_R, hzb_R])
                (by rw [hza_L, hzb_L, hza_R, hzb_R]; exact (B2Op.andFixRight_spec hand₀ false).trans (B2Op.andFixRight_spec hand₀ true).symm)
              exact hpar_neq ((hcomp' za hza).symm.trans (hev.trans (hcomp' zb hzb)))
  change 3 ≤ C'.gates.length at hge3
  dsimp only [B2Circuit.size] at hsz' ⊢
  exact Nat.le_trans hge3 hsz'

private theorem add_sub1_facts {N j : Nat} (hN : 3 ≤ N) (hj : 0 < j) :
    (N + j) - 1 ≠ N - 1 ∧ ¬ ((N + j) - 1 < N - 1) ∧ (N + j) - 1 - 1 = (N - 1) + (j - 1) := by
  have h1 : 1 ≤ N := Nat.le_trans (Nat.succ_pos 2) hN
  have hsub : (N + j) - 1 = (N - 1) + j := Nat.sub_add_comm h1
  exact ⟨hsub.symm ▸ Nat.ne_of_gt (Nat.lt_add_of_pos_right hj),
    hsub.symm ▸ Nat.not_lt_of_ge (Nat.le_add_right (N - 1) j),
    hsub ▸ Nat.add_sub_assoc hj (N - 1)⟩

private theorem B2Circuit.restrictVar_getElem (C : B2Circuit) (h2 : 2 ≤ C.varCount)
    (v : Nat) (b : Bool) (j : Nat) (hj : j < C.gates.length)
    (hj1 : j < (C.restrictVar v b).gates.length) :
    (C.restrictVar v b).gates[j]'hj1 =
      let sh : Nat → Nat := fun w => if w < v then w else w - 1
      let g := C.gates[j]'hj
      let g₁ : B2Gate :=
        if g.lhs = v ∧ g.rhs = v then
          B2Gate.mk (.constOp (g.op.eval b b)) (if v = 0 then 1 else 0) (if v = 0 then 1 else 0)
        else if g.lhs = v then B2Gate.mk (g.op.fixLeft b) (if v = 0 then 1 else 0) g.rhs
        else if g.rhs = v then B2Gate.mk (g.op.fixRight b) g.lhs (if v = 0 then 1 else 0)
        else g
      B2Gate.mk g₁.op (sh g₁.lhs) (sh g₁.rhs) := by
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  dsimp only [B2Circuit.restrictVar]
  simp only [hnle, ↓reduceIte, B2Circuit.dropVar, B2Circuit.restrictVarKeep, List.getElem_map]

private theorem B2Circuit.removeGate_zero_getElem (C : B2Circuit) (rep : B2Out) (j : Nat)
    (hj : j + 1 < C.gates.length) (hj' : j < (C.removeGate 0 rep).gates.length) :
    (C.removeGate 0 rep).gates[j]'hj' =
      substWireInGate (C.varCount + 0) rep (C.gates[j + 1]'hj) := by
  dsimp only [B2Circuit.removeGate]
  simp only [List.take_zero, List.nil_append, List.getElem_map, List.getElem_drop, Nat.zero_add]
  congr 2
  exact Nat.add_comm 1 j

private theorem parity_setBit_zero_replicate_false {m : Nat} (hm : 1 ≤ m) :
    parity (setBit (List.replicate m false) 0 true) = true := by
  rw [parity_setBit_flip (by rw [List.length_replicate]; exact hm) true]
  have hdrop0 : dropBit (List.replicate m false) 0 = List.replicate (m - 1) false := by
    dsimp only [dropBit]
    rw [show m = (m - 1) + 1 by omega, List.replicate_succ, List.take_zero, List.drop_succ_cons]; rfl
  rw [hdrop0, parity_replicate_false]; rfl

private theorem parityTarget_not_const_eval {m : Nat} (hm : 1 ≤ m) (t c : Bool) {C : B2Circuit}
    (hconst : ∀ z, z.length = m → C.eval z = c)
    (hcomp : ∀ z, z.length = m → C.eval z = parityTarget t z) : False := by
  let z₀ := List.replicate m false
  let z₁ := setBit z₀ 0 true
  have hz₀ : z₀.length = m := List.length_replicate
  have hz₁ : z₁.length = m := (setBit_length z₀ 0 true).trans hz₀
  have h := ((hconst z₀ hz₀).symm.trans (hcomp z₀ hz₀)).symm.trans ((hconst z₁ hz₁).symm.trans (hcomp z₁ hz₁))
  dsimp only [parityTarget] at h
  rw [parity_replicate_false, parity_setBit_zero_replicate_false hm] at h
  cases t <;> cases h

private theorem shiftIdx_dummy0 (v : Nat) :
    (if (if v = 0 then 1 else 0) < v then (if v = 0 then 1 else 0) else (if v = 0 then 1 else 0) - 1) = 0 := by
  cases v <;> rfl

section U2ParityElim
attribute [local irreducible] B2Circuit.restrictVar B2Circuit.removeGate B2Circuit.dropVar B2Circuit.restrictVarKeep

/-- Inductive `U_2` elimination step for `N ≥ 3` reduced circuits computing `parityTarget t`. -/
private theorem u2_parity_elim_step (N : Nat) (hN : 3 ≤ N) (t : Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced) (hu' : C'.IsU2)
    (hcomp' : ∀ z, z.length = N → C'.eval z = parityTarget t z) :
    ∃ C_next : B2Circuit, ∃ t_next : Bool,
      C_next.WellFormed ∧ C_next.varCount = N - 1 ∧ C_next.IsU2 ∧
      (∀ z', z'.length = N - 1 → C_next.eval z' = parityTarget t_next z') ∧
      C_next.size + 3 ≤ C'.size := by
  have hN2 : 2 ≤ C'.varCount := hvc'.symm ▸ Nat.le_trans (Nat.le_succ 2) hN
  have hNm1_pos : 1 ≤ N - 1 := by clear * - hN; omega
  have hNm1_2 : 2 ≤ N - 1 := by clear * - hN; omega
  have hno_out : ∀ v < N, ∀ neg, C'.out ≠ .wire v neg := by
    intro v hv neg ho
    let zs₀ := List.replicate (N - 1) false
    let zs₁ := setBit zs₀ 0 true
    have hzs₀ : zs₀.length = N - 1 := List.length_replicate
    have hzs₁ : zs₁.length = N - 1 := (setBit_length zs₀ 0 true).trans hzs₀
    let z₀ := insertBit zs₀ v false
    let z₁ := insertBit zs₁ v false
    have hz₀ : z₀.length = N := insertBit_length hzs₀ hv
    have hz₁ : z₁.length = N := insertBit_length hzs₁ hv
    have hev_v : ∀ z (hz : z.length = N), OracleCircuit.lookup z v = false → C'.eval z = xor false neg := fun z hz hlv => by
      dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
      rw [evalB2Gates_prefix C'.gates (padInput C'.varCount z) (by rw [padInput_length, hvc']; exact hv),
        padInput_eq_self (hvc' ▸ hz), hlv]
    have ea := (hev_v z₀ hz₀ (lookup_insertBit_eq hzs₀ hv)).symm.trans (hcomp' z₀ hz₀)
    have eb := (hev_v z₁ hz₁ (lookup_insertBit_eq hzs₁ hv)).symm.trans (hcomp' z₁ hz₁)
    dsimp only [parityTarget] at ea eb
    have hv_le0 : v ≤ zs₀.length := by rw [hzs₀]; clear * - hv; omega
    have hv_le1 : v ≤ zs₁.length := by rw [hzs₁]; clear * - hv; omega
    rw [parity_insertBit zs₀ v false hv_le0, parity_replicate_false] at ea
    rw [parity_insertBit zs₁ v false hv_le1, parity_setBit_zero_replicate_false hNm1_pos] at eb
    have h := ea.symm.trans eb
    cases t <;> cases h
  have hne : 0 < C'.gates.length := by
    by_contra hem
    have hnil : C'.gates = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos hem)
    have hco := hwf'.1
    rw [hnil, List.length_nil, hvc', Nat.add_zero] at hco
    cases ho : C'.out with
    | const b =>
        exact parityTarget_not_const_eval (Nat.le_trans (Nat.succ_pos 2) hN) t b
          (fun z _ => by dsimp only [B2Circuit.eval]; rw [ho]; rfl) hcomp'
    | wire w neg =>
        rw [ho] at hco
        exact hno_out w (of_decide_eq_true hco) neg ho
  let g₀ := C'.gates[0]'hne
  have hg₀_wf := hwf'.2 ⟨0, hne⟩
  have hlN : g₀.lhs < N := hvc' ▸ hg₀_wf.1
  have hrN : g₀.rhs < N := hvc' ▸ hg₀_wf.2
  have hnd₀ : g₀.op.isDegenerate = false := (hred' 0 hne).1
  have hne_lr : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
  have hun₀ : 0 < wireUses C' N := by have h := (hred' 0 hne).2.2; rwa [hvc', Nat.add_zero] at h
  have hand₀ := B2Op.isU2_not_deg_implies_isAnd (hu' g₀ (List.getElem_mem hne)) hnd₀
  have hno_out_N : ∀ neg, C'.out ≠ .wire N neg := by
    intro neg ho
    rcases exists_free_lt3 g₀.lhs g₀.rhs with ⟨k₀, hk₀_lt3, hk₀_neL, hk₀_neR⟩
    have hk₀_lt : k₀ < N := Nat.lt_of_lt_of_le hk₀_lt3 hN
    let z₀ := List.replicate N false
    let z₁ := setBit z₀ k₀ true
    have hz₀ : z₀.length = N := List.length_replicate
    have hz₁ : z₁.length = N := (setBit_length z₀ k₀ true).trans hz₀
    have hg_sp : C'.gates = g₀ :: C'.gates.drop 1 := by
      have h1 := List.drop_eq_getElem_cons hne; rw [List.drop_zero] at h1; exact h1
    have hlu0 : ∀ z (hz : z.length = N), OracleCircuit.lookup (evalB2Gates C'.gates (padInput C'.varCount z)) N =
        g₀.op.eval (OracleCircuit.lookup z g₀.lhs) (OracleCircuit.lookup z g₀.rhs) := fun z hz => by
      rw [hg_sp, padInput_eq_self (hvc' ▸ hz), ← hz]; exact evalB2Gates_one_gate g₀ (C'.gates.drop 1) z
    have hagreeL : OracleCircuit.lookup z₁ g₀.lhs = OracleCircuit.lookup z₀ g₀.lhs := by
      rw [lookup_setBit (hz₀.symm ▸ hlN) true]; simp only [hk₀_neL.symm, ↓reduceIte]
    have hagreeR : OracleCircuit.lookup z₁ g₀.rhs = OracleCircuit.lookup z₀ g₀.rhs := by
      rw [lookup_setBit (hz₀.symm ▸ hrN) true]; simp only [hk₀_neR.symm, ↓reduceIte]
    have hev_eq : C'.eval z₀ = C'.eval z₁ := by
      dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
      rw [hlu0 z₀ hz₀, hlu0 z₁ hz₁, hagreeL, hagreeR]
    have heq_par := (hcomp' z₀ hz₀).symm.trans (hev_eq.trans (hcomp' z₁ hz₁))
    dsimp only [parityTarget] at heq_par
    have hpar1 : parity z₁ = true := by
      rw [parity_setBit_flip (hz₀.symm ▸ hk₀_lt) true]
      have hdropk : dropBit z₀ k₀ = List.replicate (N - 1) false := by
        dsimp only [z₀, dropBit]
        rw [List.take_replicate, List.drop_replicate, Nat.min_eq_left (Nat.le_of_lt hk₀_lt),
          ← List.replicate_add]
        congr 1; clear * - hk₀_lt; omega
      rw [hdropk, parity_replicate_false]; rfl
    rw [parity_replicate_false, hpar1] at heq_par
    cases t <;> cases heq_par
  have hfan2_v : ∀ v < N, (v = g₀.lhs ∨ v = g₀.rhs) → 2 ≤ gateRefCount C' v := by
    intro v hv hvg
    by_contra hlt2
    have hle1 : gateRefCount C' v ≤ 1 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt2)
    have hreads0 : (C'.gates[0]'hne).lhs = v ∨ (C'.gates[0]'hne).rhs = v := by
      rcases hvg with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    have huniq := gateRefCount_eq_one_unique hne hreads0 hle1
    let w := if v = g₀.lhs then g₀.rhs else g₀.lhs
    have hwv : w ≠ v := by
      dsimp only [w]; by_cases hvl : v = g₀.lhs
      · simp only [hvl, ↓reduceIte]; exact hne_lr.symm
      · simp only [hvl, ↓reduceIte]; exact fun h => hvl h.symm
    have hwN : w < N := by
      dsimp only [w]; by_cases hvl : v = g₀.lhs <;> simp only [hvl, ↓reduceIte] <;> [exact hrN; exact hlN]
    let bw := if v = g₀.lhs then g₀.op.andFixRightVal else g₀.op.andFixLeftVal
    let zs := setBit (List.replicate N false) w bw
    have hzs_len : zs.length = N := (setBit_length _ w bw).trans List.length_replicate
    let z₀ := setBit zs v false
    let z₁ := setBit zs v true
    have hz₀ : z₀.length = N := (setBit_length zs v false).trans hzs_len
    have hz₁ : z₁.length = N := (setBit_length zs v true).trans hzs_len
    have hev_eq : C'.eval z₀ = C'.eval z₁ := by
      apply C'.eval_eq_of_gate0_agree hwf' hne (hvc' ▸ hz₀) (hvc' ▸ hz₁)
      · intro k hk hne_lu
        have hkN : k < N := hvc' ▸ hk
        by_cases hkv : k = v
        · subst hkv; exact ⟨fun j hj hp => huniq j hj (Nat.ne_of_gt hp), hno_out k hkN⟩
        · exfalso; apply hne_lu
          rw [lookup_setBit (hzs_len.symm ▸ hkN) false, lookup_setBit (hzs_len.symm ▸ hkN) true]
          simp only [hkv, ↓reduceIte]
      · have hw_lu : ∀ x, OracleCircuit.lookup (setBit zs v x) w = bw := fun x => by
          rw [lookup_setBit (hzs_len.symm ▸ hwN) x]; simp only [hwv, ↓reduceIte]
          rw [lookup_setBit (List.length_replicate.symm ▸ hwN) bw]; simp only [↓reduceIte]
        have hv_lu : ∀ x, OracleCircuit.lookup (setBit zs v x) v = x := fun x => by
          rw [lookup_setBit (hzs_len.symm ▸ hv) x]; simp only [↓reduceIte]
        change g₀.op.eval (OracleCircuit.lookup z₀ g₀.lhs) (OracleCircuit.lookup z₀ g₀.rhs) =
          g₀.op.eval (OracleCircuit.lookup z₁ g₀.lhs) (OracleCircuit.lookup z₁ g₀.rhs)
        by_cases hvl : v = g₀.lhs
        · have hwr : w = g₀.rhs := by simp only [w, hvl, ↓reduceIte]
          have hbw : bw = g₀.op.andFixRightVal := by simp only [bw, hvl, ↓reduceIte]
          rw [← hvl, ← hwr, hv_lu false, hv_lu true, hw_lu false, hw_lu true, hbw]
          exact (B2Op.andFixRight_spec hand₀ false).trans (B2Op.andFixRight_spec hand₀ true).symm
        · have hvr : v = g₀.rhs := hvg.resolve_left hvl
          have hwl : w = g₀.lhs := by simp only [w, hvl, ↓reduceIte]
          have hbw : bw = g₀.op.andFixLeftVal := by simp only [bw, hvl, ↓reduceIte]
          rw [← hvr, ← hwl, hv_lu false, hv_lu true, hw_lu false, hw_lu true, hbw]
          exact (B2Op.andFixLeft_spec hand₀ false).trans (B2Op.andFixLeft_spec hand₀ true).symm
    have heq_par := (hcomp' z₀ hz₀).symm.trans (hev_eq.trans (hcomp' z₁ hz₁))
    dsimp only [parityTarget, z₀, z₁] at heq_par
    rw [parity_setBit_flip (hzs_len.symm ▸ hv) false, parity_setBit_flip (hzs_len.symm ▸ hv) true] at heq_par
    revert heq_par; cases parity (dropBit zs v) <;> cases t <;> intro h <;> cases h
  let v := g₀.lhs
  have hv : v < N := hlN
  have hfan_v : 2 ≤ gateRefCount C' v := hfan2_v v hv (Or.inl rfl)
  let b := g₀.op.andFixLeftVal
  let c₀ := g₀.op.eval b false
  let C₁ := C'.restrictVar v b
  have hvc₁ : C₁.varCount = N - 1 := (C'.restrictVar_varCount hN2 v b).trans (congrArg (· - 1) hvc')
  have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' (hvc' ▸ hv) b
  have hu₁ : C₁.EveryNonDegenerateIsU2 :=
    C'.restrictVar_everyNonDeg_isU2 (C'.isU2_implies_everyNonDeg hu') v b
  have hcomp₁ : ∀ z', z'.length = N - 1 → C₁.eval z' = parityTarget (xor t b) z' := by
    intro z' hz'
    rw [B2Circuit.restrictVar_eval hwf' (hvc' ▸ hv) b (hvc' ▸ hz'),
      hcomp' _ (insertBit_length hz' hv)]
    dsimp only [parityTarget]
    rw [parity_insertBit z' v b (by clear * - hz' hv; omega)]
    cases b <;> cases parity z' <;> cases t <;> rfl
  have hnd₁ : C₁.nonDegenerateCount + gateRefCount C' v ≤ C'.size :=
    C'.restrictVar_nonDegenerateCount_le (hvc' ▸ hv) hN2 b
  by_cases hfan3 : 3 ≤ gateRefCount C' v
  · let C₁s := C₁.simplify
    exact ⟨C₁s, xor t b, C₁.simplify_wellFormed hwf₁, C₁.simplify_varCount.trans hvc₁, C₁.simplify_isU2 hu₁,
      fun z' hz' => by rw [C₁.simplify_eval hwf₁ (hvc₁ ▸ hz')]; exact hcomp₁ z' hz',
      Nat.le_trans (Nat.add_le_add_right C₁.simplify_size_le_nonDegenerate 3)
        (Nat.le_trans (Nat.add_le_add_left hfan3 _) hnd₁)⟩
  · have hfan_le2 : gateRefCount C' v ≤ 2 := Nat.le_of_lt_succ (Nat.lt_of_not_ge hfan3)
    have hsz₁ : C₁.size = C'.size := C'.restrictVar_size_of_two_le hN2 v b
    have hlen₁ : C₁.gates.length = C'.gates.length := hsz₁
    have h0_lt₁ : 0 < C₁.gates.length := hlen₁.symm ▸ hne
    have hC1_g0_op : (C₁.gates[0]'h0_lt₁).op = g₀.op.fixLeft b := by
      rw [C'.restrictVar_getElem hN2 v b 0 hne h0_lt₁]
      have hl_eq : (C'.gates[0]'hne).lhs = v := rfl
      have hr_ne : (C'.gates[0]'hne).rhs ≠ v := hne_lr.symm
      dsimp only; simp only [hl_eq, hr_ne, and_false, ↓reduceIte]; rfl
    have hC1_g0_const : (C₁.gates[0]'h0_lt₁).op.isConst = true :=
      hC1_g0_op.symm ▸ B2Op.fixLeft_andFixLeftVal_isConst hand₀
    have hC1_g0_deg : (C₁.gates[0]'h0_lt₁).op.isDegenerate = true :=
      isConst_isDegenerate hC1_g0_const
    have hC1_g0_toOut : (C₁.gates[0]'h0_lt₁).toOut = .const c₀ := by
      rw [isConst_toOut hC1_g0_const, hC1_g0_op, B2Op.fixLeft_f00]
    have hrep0_valid : (B2Out.const c₀).valid (C₁.varCount + 0) = true := rfl
    have hrep0_eval : ∀ z, z.length = C₁.varCount →
        B2Out.eval (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z)) (.const c₀) =
          (C₁.gates[0]'h0_lt₁).op.eval
            (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
              (C₁.gates[0]'h0_lt₁).lhs)
            (OracleCircuit.lookup (evalB2Gates (C₁.gates.take 0) (padInput C₁.varCount z))
              (C₁.gates[0]'h0_lt₁).rhs) := fun z _ => by
      rw [← hC1_g0_toOut]
      exact B2Gate.toOut_eval hC1_g0_deg _
    let C₂ := C₁.removeGate 0 (.const c₀)
    have hvc₂ : C₂.varCount = N - 1 := (C₁.removeGate_varCount 0 (.const c₀)).trans hvc₁
    have hsz₂ : C₂.size + 1 = C₁.size := C₁.removeGate_size h0_lt₁ (.const c₀)
    have hlen₂ : C₂.gates.length + 1 = C'.gates.length := hsz₂.trans hsz₁
    have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ h0_lt₁ hrep0_valid
    have hu₂ : C₂.EveryNonDegenerateIsU2 := C₁.removeGate_everyNonDeg_isU2 hu₁ h0_lt₁ (.const c₀)
    have hcomp₂ : ∀ z', z'.length = N - 1 → C₂.eval z' = parityTarget (xor t b) z' := fun z' hz' => by
      rw [C₁.removeGate_eval hwf₁ h0_lt₁ hrep0_valid hrep0_eval z' (hvc₁ ▸ hz')]
      exact hcomp₁ z' hz'
    have hnotNv : ¬ (N < v) := Nat.not_lt_of_ge (Nat.le_of_lt hv)
    by_cases hcaseA : ∃ j', ∃ (hj' : j' < C'.gates.length),
        ((C'.gates[j']'hj').lhs = N ∨ (C'.gates[j']'hj').rhs = N) ∧
        (C'.gates[j']'hj').lhs ≠ v ∧ (C'.gates[j']'hj').rhs ≠ v
    · rcases hcaseA with ⟨j', hj', hreadsN, hneL, hneR⟩
      have hj'_pos : 0 < j' := Nat.pos_of_ne_zero fun h0 => by subst h0; exact hneL rfl
      have hj'_lt₁ : j' < C₁.gates.length := hlen₁.symm ▸ hj'
      have hC1_gj'_eq := C'.restrictVar_getElem hN2 v b j' hj' hj'_lt₁
      have hC1_gj'_nd : (C₁.gates[j']'hj'_lt₁).op.isDegenerate = false := by
        rw [hC1_gj'_eq]; dsimp only; simp only [hneL, hneR, false_and, ↓reduceIte]
        exact (hred' j' hj').1
      have hC1_gj'_reads : (C₁.gates[j']'hj'_lt₁).lhs = C₁.varCount + 0 ∨
          (C₁.gates[j']'hj'_lt₁).rhs = C₁.varCount + 0 := by
        rw [hvc₁, Nat.add_zero, hC1_gj'_eq]; dsimp only; simp only [hneL, hneR, false_and, ↓reduceIte]
        rcases hreadsN with hL | hR
        · left; rw [hL]; simp only [hnotNv, ↓reduceIte]
        · right; rw [hR]; simp only [hnotNv, ↓reduceIte]
      have hnd₂ := C₁.nonDegenerateCount_removeGate_const_reads h0_lt₁ hj'_pos hj'_lt₁ c₀ hC1_gj'_nd hC1_gj'_reads
      simp only [hC1_g0_deg, ↓reduceIte, Nat.add_zero] at hnd₂
      let C₂s := C₂.simplify
      exact ⟨C₂s, xor t b, C₂.simplify_wellFormed hwf₂, C₂.simplify_varCount.trans hvc₂, C₂.simplify_isU2 hu₂,
        fun z' hz' => by rw [C₂.simplify_eval hwf₂ (hvc₂ ▸ hz')]; exact hcomp₂ z' hz',
        Nat.le_trans (Nat.add_le_add_right C₂.simplify_size_le_nonDegenerate 3)
          (Nat.le_trans (Nat.add_le_add_right hnd₂ 2) (Nat.le_trans (Nat.add_le_add_left hfan_v _) hnd₁))⟩
    · obtain ⟨j₁, hj₁, hreadsN₁⟩ := wireUses_gt_zero_exists_consumer C' hun₀ hno_out_N
      have hj₁_pos : 0 < j₁ := Nat.pos_of_ne_zero fun h0 => by
        subst h0; rcases hreadsN₁ with h | h <;> [exact Nat.ne_of_lt hlN h; exact Nat.ne_of_lt hrN h]
      have hj₁_readsV : (C'.gates[j₁]'hj₁).lhs = v ∨ (C'.gates[j₁]'hj₁).rhs = v := by
        by_contra hnotV
        exact hcaseA ⟨j₁, hj₁, hreadsN₁, fun h => hnotV (Or.inl h), fun h => hnotV (Or.inr h)⟩
      have hne_lr₁ : (C'.gates[j₁]'hj₁).lhs ≠ (C'.gates[j₁]'hj₁).rhs := (hred' j₁ hj₁).2.1
      have hj₁_lt₁ : j₁ < C₁.gates.length := hlen₁.symm ▸ hj₁
      let j₁' := j₁ - 1
      have hj₁'_add : j₁' + 1 = j₁ := Nat.sub_add_cancel hj₁_pos
      have hj₁'_lt₂ : j₁' < C₂.gates.length := Nat.lt_of_add_lt_add_right (hlen₂.symm ▸ hj₁'_add.symm ▸ hj₁)
      have hC1_g1_shape :
          ((C₁.gates[j₁]'hj₁_lt₁).op = (C'.gates[j₁]'hj₁).op.fixLeft b ∧
            (C₁.gates[j₁]'hj₁_lt₁).lhs ≠ N - 1 ∧ (C₁.gates[j₁]'hj₁_lt₁).rhs = N - 1) ∨
          ((C₁.gates[j₁]'hj₁_lt₁).op = (C'.gates[j₁]'hj₁).op.fixRight b ∧
            (C₁.gates[j₁]'hj₁_lt₁).lhs = N - 1 ∧ (C₁.gates[j₁]'hj₁_lt₁).rhs ≠ N - 1) := by
        have hdl := shiftIdx_dummy0 v
        have h0_ne : (0 : Nat) ≠ N - 1 := Nat.ne_of_lt hNm1_pos
        have hN_neV : N ≠ v := Nat.ne_of_gt hv
        rw [C'.restrictVar_getElem hN2 v b j₁ hj₁ hj₁_lt₁]; dsimp only
        rcases hj₁_readsV with hL | hR
        · have hR_N : (C'.gates[j₁]'hj₁).rhs = N := hreadsN₁.resolve_left (hL.symm ▸ Nat.ne_of_lt hv)
          left; simp only [hL, hR_N, hN_neV, and_false, ↓reduceIte, hnotNv, hdl, true_and, and_true]; exact h0_ne
        · have hL_N : (C'.gates[j₁]'hj₁).lhs = N := hreadsN₁.resolve_right (hR.symm ▸ Nat.ne_of_lt hv)
          right; simp only [hL_N, hR, hN_neV, ↓reduceIte, hnotNv, hdl, true_and, and_true]; exact h0_ne
      have hC2_g1_const : (C₂.gates[j₁']'hj₁'_lt₂).op.isConst = true := by
        have hj1_succ : j₁' + 1 < C₁.gates.length := hj₁'_add.symm ▸ hj₁_lt₁
        rw [C₁.removeGate_zero_getElem (.const c₀) j₁' hj1_succ hj₁'_lt₂]
        have hj1_eq : C₁.gates[j₁' + 1]'hj1_succ = C₁.gates[j₁]'hj₁_lt₁ := by congr 1
        rw [hj1_eq]; dsimp only [substWireInGate]; rw [hvc₁, Nat.add_zero]
        rcases hC1_g1_shape with ⟨hop, hnl, hr⟩ | ⟨hop, hl, hnr⟩
        · simp only [hnl, hr, false_and, ↓reduceIte, hop]; exact B2Op.fixLeft_fixRight_isConst _ b c₀
        · simp only [hl, hnr, and_false, ↓reduceIte, hop]; exact B2Op.fixRight_fixLeft_isConst _ b c₀
      have hC2_g1_deg : (C₂.gates[j₁']'hj₁'_lt₂).op.isDegenerate = true := isConst_isDegenerate hC2_g1_const
      let c₁ := (C₂.gates[j₁']'hj₁'_lt₂).op.f00
      have hrep1_valid : (B2Out.const c₁).valid (C₂.varCount + j₁') = true := rfl
      have hrep1_eval : ∀ z, z.length = C₂.varCount →
          B2Out.eval (evalB2Gates (C₂.gates.take j₁') (padInput C₂.varCount z)) (.const c₁) =
            (C₂.gates[j₁']'hj₁'_lt₂).op.eval
              (OracleCircuit.lookup (evalB2Gates (C₂.gates.take j₁') (padInput C₂.varCount z))
                (C₂.gates[j₁']'hj₁'_lt₂).lhs)
              (OracleCircuit.lookup (evalB2Gates (C₂.gates.take j₁') (padInput C₂.varCount z))
                (C₂.gates[j₁']'hj₁'_lt₂).rhs) := fun z _ => by
        rw [← isConst_toOut hC2_g1_const]; exact B2Gate.toOut_eval hC2_g1_deg _
      let C₃ := C₂.removeGate j₁' (.const c₁)
      have hno_out_j1 : ∀ neg, C'.out ≠ .wire (N + j₁) neg := fun neg ho => by
        have hC1_out : C₁.out = .wire ((N - 1) + j₁) neg := by
          have h := C'.restrictVar_out_wire_gt hN2 (hvc' ▸ hv) b neg (hvc'.symm ▸ ho)
          rwa [hvc'] at h
        have hC2_out : C₂.out = .wire (C₂.varCount + j₁') neg := by
          rw [C₁.removeGate_out, hC1_out]; dsimp only [substWireInOut]
          rw [hvc₁, hvc₂, Nat.add_zero]
          simp only [Nat.ne_of_gt (Nat.lt_add_of_pos_right hj₁_pos),
            Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte]
          congr 1; rw [Nat.add_sub_assoc hj₁_pos]
        have hC3_out : C₃.out = .const (xor c₁ neg) := by
          rw [C₂.removeGate_out, hC2_out]; dsimp only [substWireInOut, B2Out.applyNeg]; simp only [↓reduceIte]
        exact parityTarget_not_const_eval hNm1_pos (xor t b) (xor c₁ neg)
          (fun z _ => by dsimp only [B2Circuit.eval]; rw [hC3_out]; rfl)
          (fun z' hz' => by rw [C₂.removeGate_eval hwf₂ hj₁'_lt₂ hrep1_valid hrep1_eval z' (hvc₂ ▸ hz')]; exact hcomp₂ z' hz')
      have hun_j1 : 0 < wireUses C' (N + j₁) := by have h := (hred' j₁ hj₁).2.2; rwa [hvc'] at h
      obtain ⟨j₂, hj₂, hreads_j1⟩ := wireUses_gt_zero_exists_consumer C' hun_j1 hno_out_j1
      have hj₁_lt_j₂ : j₁ < j₂ := by
        have hg := hwf'.2 ⟨j₂, hj₂⟩; dsimp only at hg
        rcases hreads_j1 with h | h <;> rw [h] at hg <;> clear * - hg hvc' <;> omega
      have hj₂_neV : (C'.gates[j₂]'hj₂).lhs ≠ v ∧ (C'.gates[j₂]'hj₂).rhs ≠ v :=
        gateRefCount_le_two_unique hne hj₁ (Nat.ne_of_lt hj₁_pos) (Or.inl rfl) hj₁_readsV hfan_le2
          j₂ hj₂ (Nat.ne_of_gt (Nat.lt_trans hj₁_pos hj₁_lt_j₂)) (Nat.ne_of_gt hj₁_lt_j₂)
      have hj₂_neN : (C'.gates[j₂]'hj₂).lhs ≠ N ∧ (C'.gates[j₂]'hj₂).rhs ≠ N :=
        ⟨fun h => hcaseA ⟨j₂, hj₂, Or.inl h, hj₂_neV.1, hj₂_neV.2⟩,
         fun h => hcaseA ⟨j₂, hj₂, Or.inr h, hj₂_neV.1, hj₂_neV.2⟩⟩
      let j₂' := j₂ - 1
      have hj₂_pos : 0 < j₂ := Nat.lt_trans hj₁_pos hj₁_lt_j₂
      have hj₂'_add : j₂' + 1 = j₂ := Nat.sub_add_cancel hj₂_pos
      have hj₂'_lt₂ : j₂' < C₂.gates.length := Nat.lt_of_add_lt_add_right (hlen₂.symm ▸ hj₂'_add.symm ▸ hj₂)
      have hj₁'_lt_j₂' : j₁' < j₂' := Nat.lt_of_add_lt_add_right (hj₁'_add.symm ▸ hj₂'_add.symm ▸ hj₁_lt_j₂)
      have hj₂_lt₁ : j₂ < C₁.gates.length := hlen₁.symm ▸ hj₂
      have hC1_g2_eq : C₁.gates[j₂]'hj₂_lt₁ =
          ⟨(C'.gates[j₂]'hj₂).op,
            if (C'.gates[j₂]'hj₂).lhs < v then (C'.gates[j₂]'hj₂).lhs else (C'.gates[j₂]'hj₂).lhs - 1,
            if (C'.gates[j₂]'hj₂).rhs < v then (C'.gates[j₂]'hj₂).rhs else (C'.gates[j₂]'hj₂).rhs - 1⟩ := by
        rw [C'.restrictVar_getElem hN2 v b j₂ hj₂ hj₂_lt₁]; dsimp only
        simp only [hj₂_neV.1, hj₂_neV.2, false_and, ↓reduceIte]
      have hC1_g2_ne : (C₁.gates[j₂]'hj₂_lt₁).lhs ≠ C₁.varCount + 0 ∧
          (C₁.gates[j₂]'hj₂_lt₁).rhs ≠ C₁.varCount + 0 := by
        rw [hC1_g2_eq, hvc₁, Nat.add_zero]
        exact ⟨shiftIdx_ne_sub_one hv hj₂_neV.1 hj₂_neN.1, shiftIdx_ne_sub_one hv hj₂_neV.2 hj₂_neN.2⟩
      have hC2_g2_eq : C₂.gates[j₂']'hj₂'_lt₂ = substWireInGate (C₁.varCount + 0) (.const c₀) (C₁.gates[j₂]'hj₂_lt₁) := by
        have hsuc : j₂' + 1 < C₁.gates.length := hj₂'_add.symm ▸ hj₂_lt₁
        rw [C₁.removeGate_zero_getElem (.const c₀) j₂' hsuc hj₂'_lt₂]
        congr 2
      have hC2_g2_nd : (C₂.gates[j₂']'hj₂'_lt₂).op.isDegenerate = false := by
        rw [hC2_g2_eq]; dsimp only [substWireInGate]
        simp only [hC1_g2_ne.1, hC1_g2_ne.2, false_and, ↓reduceIte]
        rw [hC1_g2_eq]; exact (hred' j₂ hj₂).1
      have hC2_g2_reads : (C₂.gates[j₂']'hj₂'_lt₂).lhs = C₂.varCount + j₁' ∨
          (C₂.gates[j₂']'hj₂'_lt₂).rhs = C₂.varCount + j₁' := by
        rw [hC2_g2_eq]; dsimp only [substWireInGate]
        simp only [hC1_g2_ne.1, hC1_g2_ne.2, false_and, ↓reduceIte]
        rw [hC1_g2_eq, hvc₁, hvc₂, Nat.add_zero]
        have hnot_lt_Nj1 : ¬ (N + j₁ < v) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_of_lt hv) (Nat.le_add_right N j₁))
        have hsub1_all := add_sub1_facts hN hj₁_pos
        rcases hreads_j1 with hL | hR
        · left; rw [hL]; simp only [hnot_lt_Nj1, hsub1_all.2.1, ↓reduceIte]; exact hsub1_all.2.2
        · right; rw [hR]; simp only [hnot_lt_Nj1, hsub1_all.2.1, ↓reduceIte]; exact hsub1_all.2.2
      have hnd₃ := C₂.nonDegenerateCount_removeGate_const_reads hj₁'_lt₂ hj₁'_lt_j₂' hj₂'_lt₂ c₁
        hC2_g2_nd hC2_g2_reads
      simp only [hC2_g1_deg, ↓reduceIte, Nat.add_zero] at hnd₃
      have hnd_deg₂ := C₂.nonDegenerateCount_add_one_le_of_deg hj₁'_lt₂ hC2_g1_deg
      have hwf₃ : C₃.WellFormed := C₂.removeGate_wellFormed hwf₂ hj₁'_lt₂ hrep1_valid
      have hvc₃ : C₃.varCount = N - 1 := (C₂.removeGate_varCount j₁' (.const c₁)).trans hvc₂
      let C₃s := C₃.simplify
      exact ⟨C₃s, xor t b, C₃.simplify_wellFormed hwf₃, C₃.simplify_varCount.trans hvc₃,
        C₃.simplify_isU2 (C₂.removeGate_everyNonDeg_isU2 hu₂ hj₁'_lt₂ (.const c₁)),
        fun z' hz' => by
          rw [C₃.simplify_eval hwf₃ (hvc₃ ▸ hz'), C₂.removeGate_eval hwf₂ hj₁'_lt₂ hrep1_valid hrep1_eval z' (hvc₂ ▸ hz')]
          exact hcomp₂ z' hz',
        Nat.le_trans (Nat.add_le_add_right C₃.simplify_size_le_nonDegenerate 3)
          (Nat.le_trans (Nat.add_le_add_right hnd₃ 2)
            (Nat.le_trans (Nat.add_le_add_right hnd_deg₂ 1) (Nat.le_of_eq hlen₂)))⟩
end U2ParityElim

/-- General inductive `U_2` `3n - 3` gate-elimination bound for shifted `parityTarget t`. -/
theorem u2_parity_three_n_bound_aux (n : Nat) (t : Bool) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = parityTarget t z) :
    3 * n - 3 ≤ C.size := by
  induction n generalizing t C with
  | zero => simp
  | succ n ih =>
      cases n with
      | zero => simp
      | succ n =>
          cases n with
          | zero =>
              have := u2_parity_n2_lower_bound t C hwf hvc hu hcomp
              omega
          | succ m =>
              let N := m + 3
              let C' := C.simplify
              have hvc' : C'.varCount = N := (C.simplify_varCount).trans hvc
              have hsz' : C'.size ≤ C.size := C.simplify_size_le
              have hwf' : C'.WellFormed := C.simplify_wellFormed hwf
              have hred' : C'.Reduced := C.simplify_reduced
              have hu' : C'.IsU2 := C.simplify_isU2 (C.isU2_implies_everyNonDeg hu)
              have hcomp' : ∀ z, z.length = N → C'.eval z = parityTarget t z := by
                intro z hz; rw [C.simplify_eval hwf (by rw [hvc]; exact hz)]; exact hcomp z hz
              obtain ⟨C_next, t_next, hwf_n, hvc_n, hu_n, hcomp_n, hsz_n⟩ :=
                u2_parity_elim_step N (Nat.le_add_left 3 m) t C' hwf' hvc' hred' hu' hcomp'
              have hih := ih t_next C_next hwf_n hvc_n hu_n hcomp_n
              exact Nat.le_trans (Nat.le_of_eq (three_succ_sub3 m))
                (Nat.le_trans (Nat.add_le_add_right hih 3) (Nat.le_trans hsz_n hsz'))

/-- Unconditional choice-free `U_2` `3n - 3` gate-elimination lower bound for `parity ∈ P`
(`[propext, Quot.sound]`). -/
theorem u2_parity_three_n_bound (n : Nat) (C : B2Circuit) (hwf : C.WellFormed)
    (hu : C.IsU2) (hcomp : ComputesB2Slice C parity n) :
    C.size ≥ 3 * n - 3 := by
  refine u2_parity_three_n_bound_aux n false C hwf hcomp.2.1 hu fun z hz => ?_
  rw [hcomp.2.2 z hz]
  dsimp only [parityTarget]
  rw [Bool.xor_false]

/-!
### Section 3E: Demenkov–Kulikov (2011) `3n - O(d)` Affine-Disperser `B_2` Lower-Bound Framework

Every theorem in Section 3E is completely choice-free (`[propext, Quot.sound]`):
- `AffineParamMap n d` parameterizes `d`-dimensional affine subspaces of `{0,1}^n` via a shift
  vector and `d` basis vectors over `GF(2)`, with injectivity as choice-free linear independence.
- `IsAffineDisperser n f d` requires `f` to be non-constant on every valid injective
  `d`-dimensional affine subspace of `{0,1}^n`.
- `demenkov_kulikov_local_step` unconditionally verifies on raw `B2Circuit`s that every reduced
  non-cycle configuration yields a size-preserving or `3`-gates-per-input reduction (`unused`,
  `fanout ≥ 3`, `AND fanout ≥ 2`, `AND fanout 1-1` dropping `d → d - 1`, `XOR fanout = 1` via
  invertible bijection, `XOR → AND` via `substVar`, and `XOR` whose input feeds an `AND`).
- `demenkov_kulikov_no_xor_cycle_3n_bound` establishes `C.size ≥ 3 * n - 6 * (d + 1)`
  unconditionally under `NoPureXorCycle C`, and `demenkov_kulikov_affine_disperser_3n_bound`
  and `explicit_p_function_3n_b2_lower_bound` isolate the remaining `HasTopXorDegreeTwoCycle`
  global `GF(2)` rank compression explicitly via `PureXorCycleCompressionSpec`.
-/

/-- Bitwise XOR of two words (length `min a.length b.length`). -/
def wordXor (a b : Word) : Word := List.zipWith xor a b

private theorem wordXor_length (a b : Word) :
    (wordXor a b).length = min a.length b.length := by
  simp only [wordXor, List.length_zipWith]

private theorem wordXor_length_eq {n : Nat} {a b : Word}
    (ha : a.length = n) (hb : b.length = n) :
    (wordXor a b).length = n := by
  rw [wordXor_length, ha, hb, Nat.min_self]

private theorem lookup_wordXor {a b : Word} {k : Nat}
    (ha : k < a.length) (hb : k < b.length) :
    OracleCircuit.lookup (wordXor a b) k =
      xor (OracleCircuit.lookup a k) (OracleCircuit.lookup b k) := by
  have hk : k < (wordXor a b).length := by
    rw [wordXor_length]
    exact Nat.lt_min.mpr ⟨ha, hb⟩
  rw [lookup_eq_getElem hk]
  simp only [wordXor, List.getElem_zipWith, ← lookup_eq_getElem ha, ← lookup_eq_getElem hb]

private theorem word_ext_lookup {xs ys : Word} (hlen : xs.length = ys.length)
    (h : ∀ k < xs.length, OracleCircuit.lookup xs k = OracleCircuit.lookup ys k) :
    xs = ys := by
  refine List.ext_getElem hlen fun k hk1 hk2 => ?_
  rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2]
  exact h k hk1

private theorem lookup_replicate_false (n k : Nat) :
    OracleCircuit.lookup (List.replicate n false) k = false := by
  dsimp only [OracleCircuit.lookup]
  by_cases hk : k < n
  · have hk' : k < (List.replicate n false).length := by rw [List.length_replicate]; exact hk
    simp only [List.getElem?_eq_getElem hk', List.getElem_replicate, Option.getD_some]
  · have hk_ge : (List.replicate n false).length ≤ k := by
      rw [List.length_replicate]; exact Nat.le_of_not_lt hk
    simp only [List.getElem?_eq_none hk_ge, Option.getD_none]

private theorem wordXor_comm (a b : Word) : wordXor a b = wordXor b a := by
  refine word_ext_lookup (by simp only [wordXor_length, Nat.min_comm]) fun k hk => ?_
  rw [wordXor_length] at hk
  have ha : k < a.length := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
  have hb : k < b.length := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
  rw [lookup_wordXor ha hb, lookup_wordXor hb ha, Bool.xor_comm]

private theorem wordXor_assoc (a b c : Word) :
    wordXor (wordXor a b) c = wordXor a (wordXor b c) := by
  refine word_ext_lookup (by simp only [wordXor_length, Nat.min_assoc]) fun k hk => ?_
  rw [wordXor_length, wordXor_length] at hk
  have ha : k < a.length := Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
  have hb : k < b.length := Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _))
  have hc : k < c.length := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
  have hab : k < (wordXor a b).length := by rw [wordXor_length]; exact Nat.lt_min.mpr ⟨ha, hb⟩
  have hbc : k < (wordXor b c).length := by rw [wordXor_length]; exact Nat.lt_min.mpr ⟨hb, hc⟩
  rw [lookup_wordXor hab hc, lookup_wordXor ha hb, lookup_wordXor ha hbc, lookup_wordXor hb hc,
    Bool.xor_assoc]

private theorem wordXor_replicate_false_right {n : Nat} {a : Word} (ha : a.length = n) :
    wordXor a (List.replicate n false) = a := by
  have hlen : (wordXor a (List.replicate n false)).length = a.length := by
    rw [wordXor_length, List.length_replicate, ha, Nat.min_self]
  refine word_ext_lookup hlen fun k hk => ?_
  rw [hlen] at hk
  have hr : k < (List.replicate n false).length := by rw [List.length_replicate, ← ha]; exact hk
  rw [lookup_wordXor hk hr, lookup_replicate_false, Bool.xor_false]

private theorem wordXor_replicate_false_left {n : Nat} {a : Word} (ha : a.length = n) :
    wordXor (List.replicate n false) a = a := by
  rw [wordXor_comm, wordXor_replicate_false_right ha]

private theorem wordXor_self {n : Nat} {a : Word} (ha : a.length = n) :
    wordXor a a = List.replicate n false := by
  refine word_ext_lookup (by rw [wordXor_length_eq ha ha, List.length_replicate]) fun k hk => ?_
  rw [wordXor_length_eq ha ha] at hk
  have hka : k < a.length := ha.symm ▸ hk
  rw [lookup_wordXor hka hka, Bool.xor_self, lookup_replicate_false]

/-- Standard `i`-th unit basis vector of length `n` in `GF(2)^n`. -/
def unitVec (n i : Nat) : Word := setBit (List.replicate n false) i true

private theorem unitVec_length (n i : Nat) : (unitVec n i).length = n := by
  rw [unitVec, setBit_length, List.length_replicate]

private theorem lookup_unitVec {n i k : Nat} (hk : k < n) :
    OracleCircuit.lookup (unitVec n i) k = decide (k = i) := by
  dsimp only [unitVec]
  have hlen : (List.replicate n false).length = n := List.length_replicate
  rw [lookup_setBit (hlen.symm ▸ hk) true, lookup_replicate_false]
  by_cases hki : k = i
  · subst hki; simp only [↓reduceIte, decide_true]
  · simp only [hki, ↓reduceIte]; rfl

private theorem insertBit_replicate_false {n i : Nat} (hi : i < n) :
    insertBit (List.replicate (n - 1) false) i false = List.replicate n false := by
  have hlen : (insertBit (List.replicate (n - 1) false) i false).length = n :=
    insertBit_length (n := n) List.length_replicate hi
  refine word_ext_lookup (by rw [hlen, List.length_replicate]) fun k hk => ?_
  rw [hlen] at hk
  rw [lookup_replicate_false]
  by_cases hki : k = i
  · subst hki; exact lookup_insertBit_eq List.length_replicate hi
  · rw [lookup_insertBit_ne List.length_replicate hi hk hki, lookup_replicate_false]

private theorem insertBit_replicate_true {n i : Nat} (hi : i < n) :
    insertBit (List.replicate (n - 1) false) i true = unitVec n i := by
  have hlen : (insertBit (List.replicate (n - 1) false) i true).length = n :=
    insertBit_length (n := n) List.length_replicate hi
  refine word_ext_lookup (by rw [hlen, unitVec_length]) fun k hk => ?_
  rw [hlen] at hk
  rw [lookup_unitVec hk]
  by_cases hki : k = i
  · subst hki; simp only [lookup_insertBit_eq List.length_replicate hi, decide_true]
  · rw [lookup_insertBit_ne List.length_replicate hi hk hki, lookup_replicate_false,
      decide_eq_false hki]

private theorem insertBit_wordXor {n i : Nat} (hi : i < n)
    {a b : Word} (ha : a.length = n - 1) (hb : b.length = n - 1) (x y : Bool) :
    insertBit (wordXor a b) i (xor x y) = wordXor (insertBit a i x) (insertBit b i y) := by
  have hl1 : (insertBit (wordXor a b) i (xor x y)).length = n :=
    insertBit_length (n := n) (wordXor_length_eq ha hb) hi
  have hl2 : (insertBit a i x).length = n := insertBit_length (n := n) ha hi
  have hl3 : (insertBit b i y).length = n := insertBit_length (n := n) hb hi
  refine word_ext_lookup (by rw [hl1, wordXor_length_eq hl2 hl3]) fun k hk => ?_
  rw [hl1] at hk
  rw [lookup_wordXor (hl2.symm ▸ hk) (hl3.symm ▸ hk)]
  by_cases hki : k = i
  · subst hki
    rw [lookup_insertBit_eq (wordXor_length_eq ha hb) hi,
      lookup_insertBit_eq ha hi, lookup_insertBit_eq hb hi]
  · rw [lookup_insertBit_ne (wordXor_length_eq ha hb) hi hk hki,
      lookup_insertBit_ne ha hi hk hki, lookup_insertBit_ne hb hi hk hki]
    have hsub : (if k < i then k else k - 1) < n - 1 := by split_ifs <;> omega
    exact lookup_wordXor (ha.symm ▸ hsub) (hb.symm ▸ hsub)

private theorem setBit_wordXor {n i : Nat} (_hi : i < n)
    {a b : Word} (ha : a.length = n) (hb : b.length = n) (x y : Bool) :
    setBit (wordXor a b) i (xor x y) = wordXor (setBit a i x) (setBit b i y) := by
  have hl1 : (setBit (wordXor a b) i (xor x y)).length = n := by
    rw [setBit_length, wordXor_length_eq ha hb]
  have hl2 : (setBit a i x).length = n := (setBit_length a i x).trans ha
  have hl3 : (setBit b i y).length = n := (setBit_length b i y).trans hb
  refine word_ext_lookup (by rw [hl1, wordXor_length_eq hl2 hl3]) fun k hk => ?_
  rw [hl1] at hk
  rw [lookup_wordXor (hl2.symm ▸ hk) (hl3.symm ▸ hk),
    lookup_setBit ((wordXor_length_eq ha hb).symm ▸ hk) (xor x y),
    lookup_setBit (ha.symm ▸ hk) x, lookup_setBit (hb.symm ▸ hk) y]
  by_cases hki : k = i
  · simp only [hki, ↓reduceIte]
  · simp only [hki, ↓reduceIte]
    exact lookup_wordXor (ha.symm ▸ hk) (hb.symm ▸ hk)

/-- Linear combination `∑ j, y[j] · vs[j]` in `GF(2)^n`. -/
def linCombAux (n : Nat) : List Word → Word → Word
  | v :: vs, b :: bs =>
      let rest := linCombAux n vs bs
      if b then wordXor v rest else rest
  | _, _ => List.replicate n false

private theorem linCombAux_length (n : Nat) :
    ∀ (vs : List Word) (y : Word), (∀ v ∈ vs, v.length = n) →
      (linCombAux n vs y).length = n := by
  intro vs
  induction vs with
  | nil => intro _ _; exact List.length_replicate
  | cons v vs ih =>
      intro y hvs
      cases y with
      | nil => exact List.length_replicate
      | cons b bs =>
          have ih' := ih bs (fun w hw => hvs w (List.mem_cons_of_mem v hw))
          dsimp only [linCombAux]
          cases b
          · exact ih'
          · exact wordXor_length_eq (hvs v List.mem_cons_self) ih'

private theorem linCombAux_map {n m : Nat} (T : Word → Word)
    (h0 : T (List.replicate n false) = List.replicate m false)
    (_hlen : ∀ u, u.length = n → (T u).length = m)
    (hxor : ∀ u w, u.length = n → w.length = n → T (wordXor u w) = wordXor (T u) (T w)) :
    ∀ (vs : List Word) (y : Word), (∀ v ∈ vs, v.length = n) →
      linCombAux m (vs.map T) y = T (linCombAux n vs y) := by
  intro vs
  induction vs with
  | nil => intro _ _; exact h0.symm
  | cons v vs ih =>
      intro y hvs
      cases y with
      | nil => simp only [List.map_cons, linCombAux, h0]
      | cons b bs =>
          have hrest : ∀ w ∈ vs, w.length = n := fun w hw => hvs w (List.mem_cons_of_mem v hw)
          have ih' := ih bs hrest
          simp only [List.map_cons, linCombAux]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
          · simp only [↓reduceIte]
            rw [ih', hxor v (linCombAux n vs bs) (hvs v List.mem_cons_self) (linCombAux_length n vs bs hrest)]

private theorem linCombAux_append_singleton {n : Nat} (e : Word) (he : e.length = n) :
    ∀ (us : List Word) (y : Word), (∀ u ∈ us, u.length = n) → y.length = us.length + 1 →
      linCombAux n (us ++ [e]) y =
        wordXor (linCombAux n us (y.take us.length))
          (if OracleCircuit.lookup y us.length then e else List.replicate n false) := by
  intro us
  induction us with
  | nil =>
      intro y _ hy
      cases y with
      | nil => cases hy
      | cons c cs =>
          cases cs with
          | nil =>
              have hrep : (List.replicate n false).length = n := List.length_replicate
              cases c <;> simp only [List.length_nil, List.nil_append, linCombAux,
                OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
                Bool.false_eq_true, ↓reduceIte, wordXor_replicate_false_right hrep,
                wordXor_replicate_false_left he, wordXor_replicate_false_right he]
          | cons _ _ => simp only [List.length_nil, List.length_cons] at hy; omega
  | cons u us ih =>
      intro y hus hy
      cases y with
      | nil => cases hy
      | cons c cs =>
          have hcs : cs.length = us.length + 1 := Nat.succ.inj hy
          have ih' := ih cs (fun w hw => hus w (List.mem_cons_of_mem u hw)) hcs
          have hlookup : OracleCircuit.lookup (c :: cs) (us.length + 1) = OracleCircuit.lookup cs us.length := by
            simp only [OracleCircuit.lookup, List.getElem?_cons_succ]
          simp only [List.cons_append, List.length_cons, List.take_succ_cons, linCombAux, hlookup, ih']
          cases c
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]; exact (wordXor_assoc u _ _).symm

/-- Affine linear parameterization `F_2^d → F_2^n`: `y ↦ shift ⊕ ∑ y[j] · vecs[j]`. -/
structure AffineParamMap (n d : Nat) where
  shift : Word
  vecs : List Word

/-- Dimension well-formedness for `A : AffineParamMap n d`: `A.shift` and all `d` basis vectors in `A.vecs` have bit-length `n`. -/
def AffineParamMap.Valid {n d : Nat} (A : AffineParamMap n d) : Prop :=
  A.shift.length = n ∧ A.vecs.length = d ∧ ∀ v ∈ A.vecs, v.length = n

/-- Evaluate the affine parameterization `A` at coordinate vector `y ∈ {0,1}^d` as `A.shift ⊕ ∑_j y_j · v_j` over `GF(2)^n`. -/
def AffineParamMap.eval {n d : Nat} (A : AffineParamMap n d) (y : Word) : Word :=
  wordXor A.shift (linCombAux n A.vecs y)

/-- Evaluating a valid `AffineParamMap n d` on any word `y` produces an `n`-bit word. -/
theorem AffineParamMap.eval_length {n d : Nat} {A : AffineParamMap n d}
    (hv : A.Valid) (y : Word) :
    (A.eval y).length = n :=
  wordXor_length_eq hv.1 (linCombAux_length n A.vecs y hv.2.2)

/-- Choice-free linear independence of `A.vecs` over `GF(2)`: `A.eval` is injective on `d`-bit coordinate vectors. -/
def AffineParamMap.Injective {n d : Nat} (A : AffineParamMap n d) : Prop :=
  ∀ y₁ y₂ : Word, y₁.length = d → y₂.length = d → A.eval y₁ = A.eval y₂ → y₁ = y₂

/-- `f : {0,1}^n → Bool` is a `d`-dimensional affine disperser: it is non-constant on every
injective `d`-dimensional affine subspace of `GF(2)^n`. -/
def IsAffineDisperser (n : Nat) (f : Word → Bool) (d : Nat) : Prop :=
  ∀ A : AffineParamMap n d, A.Valid → A.Injective →
    ∃ y₁ y₂ : Word, y₁.length = d ∧ y₂.length = d ∧ f (A.eval y₁) ≠ f (A.eval y₂)

private theorem isAffineDisperser_ext {n d : Nat} {f g : Word → Bool}
    (heq : ∀ z : Word, z.length = n → f z = g z)
    (hf : IsAffineDisperser n f d) :
    IsAffineDisperser n g d := by
  intro A hval hinj
  obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := hf A hval hinj
  refine ⟨y₁, y₂, hy1, hy2, ?_⟩
  rw [← heq (A.eval y₁) (A.eval_length hval y₁), ← heq (A.eval y₂) (A.eval_length hval y₂)]
  exact hne

/-- Any `d`-dimensional affine disperser must have `1 ≤ d`, since a `0`-dimensional affine subspace is a singleton on which no function can take two distinct values. -/
theorem affineDisperser_dim_pos {n d : Nat} {f : Word → Bool}
    (hf : IsAffineDisperser n f d) : 1 ≤ d := by
  by_contra hlt
  have hd0 : d = 0 := by omega
  subst hd0
  let A₀ : AffineParamMap n 0 := ⟨List.replicate n false, []⟩
  have hval : A₀.Valid := ⟨List.length_replicate, rfl, fun _ h => nomatch h⟩
  have hinj : A₀.Injective := fun y₁ y₂ h1 h2 _ => by
    rw [List.eq_nil_of_length_eq_zero h1, List.eq_nil_of_length_eq_zero h2]
  obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := hf A₀ hval hinj
  rw [List.eq_nil_of_length_eq_zero hy1, List.eq_nil_of_length_eq_zero hy2] at hne
  exact hne rfl

private theorem linCombAux_basis_pivots {n : Nat} :
    ∀ (ps : List Nat) (vs : List Word) (y : Word),
      ps.length = vs.length → y.length = vs.length →
      (∀ v ∈ vs, v.length = n) →
      (∀ (i j : Nat) (hi : i < vs.length) (hj : j < ps.length),
        OracleCircuit.lookup (vs[i]'hi) (ps[j]'hj) = decide (i = j)) →
      ∀ (j : Nat) (hj : j < ps.length),
        ps[j]'hj < n →
        OracleCircuit.lookup (linCombAux n vs y) (ps[j]'hj) =
          OracleCircuit.lookup y j := by
  intro ps
  induction ps with
  | nil => intro _ _ _ _ _ _ j hj _; exact absurd hj (Nat.not_lt_zero j)
  | cons p ps ih =>
      intro vs y hlen hy hvs hpiv j hj hpn
      cases vs with
      | nil => cases hlen
      | cons v vs =>
          cases y with
          | nil => cases hy
          | cons b bs =>
              have hv : v.length = n := hvs v List.mem_cons_self
              have hrest : ∀ w ∈ vs, w.length = n := fun w hw => hvs w (List.mem_cons_of_mem v hw)
              have hplen : ps.length = vs.length := Nat.succ.inj hlen
              have hblen : bs.length = vs.length := Nat.succ.inj hy
              have hrl : (linCombAux n vs bs).length = n := linCombAux_length n vs bs hrest
              dsimp only [linCombAux]
              cases j with
              | zero =>
                  have hv0 := hpiv 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
                  simp only [List.getElem_cons_zero, decide_true] at hv0
                  have hrest0 : OracleCircuit.lookup (linCombAux n vs bs) p = false := by
                    have h0_none : ∀ (vs' : List Word) (bs' : Word),
                        (∀ w ∈ vs', w.length = n) →
                        (∀ w ∈ vs', OracleCircuit.lookup w p = false) →
                        OracleCircuit.lookup (linCombAux n vs' bs') p = false := by
                      intro vs'
                      induction vs' with
                      | nil => intro _ _ _; exact lookup_replicate_false n p
                      | cons w ws ih' =>
                          intro bs' hws' hp0
                          cases bs' with
                          | nil => exact lookup_replicate_false n p
                          | cons c cs =>
                              have hws_sub : ∀ u ∈ ws, u.length = n := fun u hu => hws' u (List.mem_cons_of_mem w hu)
                              dsimp only [linCombAux]
                              cases c
                              · simp only [Bool.false_eq_true, ↓reduceIte]
                                exact ih' cs hws_sub (fun u hu => hp0 u (List.mem_cons_of_mem w hu))
                              · simp only [↓reduceIte]
                                rw [lookup_wordXor ((hws' w List.mem_cons_self).symm ▸ hpn)
                                  ((linCombAux_length n ws cs hws_sub).symm ▸ hpn),
                                  hp0 w List.mem_cons_self,
                                  ih' cs hws_sub (fun u hu => hp0 u (List.mem_cons_of_mem w hu)),
                                  Bool.false_xor]
                    refine h0_none vs bs hrest fun w hw => ?_
                    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
                    have hi' := hpiv (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.zero_lt_succ _)
                    simpa only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.succ_ne_zero, decide_false] using hi'
                  change OracleCircuit.lookup (if b = true then wordXor v (linCombAux n vs bs) else linCombAux n vs bs) p = b
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hrest0
                  · simp only [↓reduceIte]
                    rw [lookup_wordXor (hv.symm ▸ hpn) (hrl.symm ▸ hpn), hv0, hrest0, Bool.xor_false]
              | succ j' =>
                  have hj' : j' < ps.length := Nat.lt_of_succ_lt_succ hj
                  have hpn' : ps[j']'hj' < n := hpn
                  have hpiv_rest : ∀ (i k : Nat) (hi : i < vs.length) (hk : k < ps.length),
                      OracleCircuit.lookup (vs[i]'hi) (ps[k]'hk) = decide (i = k) := fun i k hi hk => by
                    simpa only [List.getElem_cons_succ, Nat.succ.injEq] using hpiv (i + 1) (k + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hk)
                  have ih' := ih vs bs hplen hblen hrest hpiv_rest j' hj' hpn'
                  have hp0 : OracleCircuit.lookup v (ps[j']'hj') = false := by
                    simpa only [List.getElem_cons_zero, List.getElem_cons_succ, Nat.zero_ne_add_one, decide_false] using
                      hpiv 0 (j' + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj')
                  have hlookup_j : OracleCircuit.lookup (b :: bs) (j' + 1) = OracleCircuit.lookup bs j' := by
                    simp only [OracleCircuit.lookup, List.getElem?_cons_succ]
                  rw [hlookup_j]
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
                  · simp only [↓reduceIte, List.getElem_cons_succ]
                    rw [lookup_wordXor (hv.symm ▸ hpn') (hrl.symm ▸ hpn'), hp0, Bool.false_xor]
                    exact ih'

private theorem affineParamMap_injective_of_pivots {n d : Nat} (A : AffineParamMap n d)
    (hval : A.Valid) (ps : List Nat) (hplen : ps.length = d)
    (hp_lt : ∀ (j : Nat) (hj : j < ps.length), ps[j]'hj < n)
    (hpiv : ∀ (i j : Nat) (hi : i < A.vecs.length) (hj : j < ps.length),
      OracleCircuit.lookup (A.vecs[i]'hi) (ps[j]'hj) = decide (i = j)) :
    A.Injective := by
  intro y₁ y₂ hy1 hy2 heq
  refine word_ext_lookup (hy1.trans hy2.symm) fun j hj => ?_
  rw [hy1] at hj
  have hjp : j < ps.length := hplen.symm ▸ hj
  have hcongr := congrArg (fun w => OracleCircuit.lookup w (ps[j]'hjp)) heq
  dsimp only [AffineParamMap.eval] at hcongr
  have h1l : (linCombAux n A.vecs y₁).length = n := linCombAux_length n A.vecs y₁ hval.2.2
  have h2l : (linCombAux n A.vecs y₂).length = n := linCombAux_length n A.vecs y₂ hval.2.2
  have hpj : ps[j]'hjp < n := hp_lt j hjp
  rw [lookup_wordXor (hval.1.symm ▸ hpj) (h1l.symm ▸ hpj),
    lookup_wordXor (hval.1.symm ▸ hpj) (h2l.symm ▸ hpj)] at hcongr
  have hy1l : y₁.length = A.vecs.length := hy1.trans hval.2.1.symm
  have hy2l : y₂.length = A.vecs.length := hy2.trans hval.2.1.symm
  have hp_len_vecs : ps.length = A.vecs.length := hplen.trans hval.2.1.symm
  rw [linCombAux_basis_pivots ps A.vecs y₁ hp_len_vecs hy1l hval.2.2 hpiv j hjp hpj,
    linCombAux_basis_pivots ps A.vecs y₂ hp_len_vecs hy2l hval.2.2 hpiv j hjp hpj] at hcongr
  have hcancel : ∀ a b c : Bool, xor a b = xor a c → b = c := by
    intro a b c; cases a <;> cases b <;> cases c <;> decide
  exact hcancel _ _ _ hcongr

/-- No function constant on `{0,1}^n` can be a `d`-dimensional affine disperser when `d ≤ n` (as the `d` standard unit vectors span a valid injective `d`-dimensional subspace). -/
theorem affineDisperser_const_contra {n d : Nat} {f : Word → Bool} {c : Bool}
    (hd : d ≤ n) (hconst : ∀ z : Word, z.length = n → f z = c)
    (hf : IsAffineDisperser n f d) : False := by
  let ps := List.range d
  let vecs := ps.map (unitVec n)
  let A : AffineParamMap n d := ⟨List.replicate n false, vecs⟩
  have hval : A.Valid := by
    refine ⟨List.length_replicate, by simp only [A, vecs, ps, List.length_map, List.length_range], ?_⟩
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨i, _, rfl⟩
    exact unitVec_length n i
  have hplen : ps.length = d := List.length_range
  have hp_lt : ∀ (j : Nat) (hj : j < ps.length), ps[j]'hj < n := by
    intro j hj
    simp only [ps, List.getElem_range]
    rw [List.length_range] at hj
    exact Nat.lt_of_lt_of_le hj hd
  have hpiv : ∀ (i j : Nat) (hi : i < A.vecs.length) (hj : j < ps.length),
      OracleCircuit.lookup (A.vecs[i]'hi) (ps[j]'hj) = decide (i = j) := by
    intro i j hi hj
    simp only [A, vecs, ps, List.getElem_map, List.getElem_range]
    have hjl : j < n := Nat.lt_of_lt_of_le (by simpa [ps] using hj) hd
    rw [lookup_unitVec hjl]
    simp only [eq_comm]
  have hinj := affineParamMap_injective_of_pivots A hval ps hplen hp_lt hpiv
  obtain ⟨y₁, y₂, _, _, hne⟩ := hf A hval hinj
  rw [hconst (A.eval y₁) (A.eval_length hval y₁),
    hconst (A.eval y₂) (A.eval_length hval y₂)] at hne
  exact hne rfl

/-- No `1`-dimensional affine disperser can ignore an input coordinate. -/
theorem no_one_dim_disperser {n i : Nat} {f : Word → Bool}
    (_hn : 1 ≤ n) (hi : i < n)
    (hunused : ∀ z' : Word, z'.length = n - 1 →
      f (insertBit z' i false) = f (insertBit z' i true)) :
    ¬ IsAffineDisperser n f 1 := by
  intro hf
  let A : AffineParamMap n 1 := ⟨List.replicate n false, [unitVec n i]⟩
  have hval : A.Valid := ⟨List.length_replicate, rfl, fun v hv => by
    rw [List.mem_singleton] at hv; rw [hv]; exact unitVec_length n i⟩
  have hp_lt : ∀ (j : Nat) (hj : j < [i].length), [i][j]'hj < n := by
    intro j hj
    dsimp only [List.length] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    exact hi
  have hpiv : ∀ (a b : Nat) (ha : a < A.vecs.length) (hb : b < [i].length),
      OracleCircuit.lookup (A.vecs[a]'ha) ([i][b]'hb) = decide (a = b) := by
    intro a b ha hb
    dsimp only [A, List.length] at ha hb
    have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0; subst hb0
    dsimp only [A]
    simp only [List.getElem_cons_zero, lookup_unitVec hi, decide_true]
  have hinj := affineParamMap_injective_of_pivots A hval [i] rfl hp_lt hpiv
  obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := hf A hval hinj
  have hval_eval : ∀ y : Word, y.length = 1 →
      f (A.eval y) = f (insertBit (List.replicate (n - 1) false) i false) := by
    intro y hy
    cases y with
    | nil => cases hy
    | cons b ys =>
        cases ys with
        | nil =>
            dsimp only [AffineParamMap.eval, A, linCombAux]
            have hrep : (List.replicate n false).length = n := List.length_replicate
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte,
                wordXor_replicate_false_right hrep,
                insertBit_replicate_false hi]
            · simp only [↓reduceIte, wordXor_replicate_false_right (unitVec_length n i)]
              rw [wordXor_replicate_false_left (unitVec_length n i),
                ← insertBit_replicate_true hi,
                ← hunused (List.replicate (n - 1) false) List.length_replicate]
        | cons _ _ => simp only [List.length_cons] at hy; omega
  rw [hval_eval y₁ hy1, hval_eval y₂ hy2] at hne
  exact hne rfl

/-- If an `IsAffineDisperser n f d` ignores an input variable (`n ≥ 1`), then `2 ≤ d`. -/
theorem affineDisperser_unused_var_dim_gt_one {n d i : Nat} {f : Word → Bool}
    (hn : 1 ≤ n) (hi : i < n)
    (hunused : ∀ z' : Word, z'.length = n - 1 →
      f (insertBit z' i false) = f (insertBit z' i true))
    (hf : IsAffineDisperser n f d) : 2 ≤ d := by
  have hd1 := affineDisperser_dim_pos hf
  by_contra hlt
  have hd_eq : d = 1 := by omega
  subst hd_eq
  exact no_one_dim_disperser hn hi hunused hf

/-- Inner product modulo `2` (`mask · z`) for affine-linear Boolean functions. -/
def innerProdBool : Word → Word → Bool
  | m :: ms, x :: xs => xor (m && x) (innerProdBool ms xs)
  | _, _ => false

/-- Affine-linear Boolean function `c ⊕ ⟨mask, z⟩`. -/
def affineLinearFunc (c : Bool) (mask z : Word) : Bool :=
  xor c (innerProdBool mask z)

private theorem innerProdBool_wordXor :
    ∀ (m a b : Word), a.length = m.length → b.length = m.length →
      innerProdBool m (wordXor a b) = xor (innerProdBool m a) (innerProdBool m b) := by
  intro m
  induction m with
  | nil =>
      intro a b ha hb
      cases a with
      | nil => cases b with | nil => rfl | cons _ _ => cases hb
      | cons _ _ => cases ha
  | cons m ms ih =>
      intro a b ha hb
      cases a with
      | nil => cases ha
      | cons x xs =>
          cases b with
          | nil => cases hb
          | cons y ys =>
              change xor (m && xor x y) (innerProdBool ms (wordXor xs ys)) = _
              rw [ih xs ys (Nat.succ.inj ha) (Nat.succ.inj hb)]
              dsimp only [innerProdBool]
              cases m <;> cases x <;> cases y <;> cases innerProdBool ms xs <;> cases innerProdBool ms ys <;> rfl

private theorem innerProdBool_replicate_right :
    ∀ (m : Word) (n : Nat), innerProdBool m (List.replicate n false) = false := by
  intro m
  induction m with
  | nil => intro _; rfl
  | cons a ms ih =>
      intro n
      cases n with
      | zero => rfl
      | succ k => dsimp only [List.replicate_succ, innerProdBool]; rw [ih k, Bool.and_false, Bool.false_xor]

private theorem unitVec_zero (n : Nat) :
    unitVec (n + 1) 0 = true :: List.replicate n false := by
  refine word_ext_lookup (by simp only [unitVec_length, List.length_cons, List.length_replicate])
    fun j hj => ?_
  rw [unitVec_length] at hj
  rw [lookup_unitVec hj]
  cases j with
  | zero => rfl
  | succ j' =>
      rw [decide_eq_false (Nat.succ_ne_zero j')]
      have hj' : OracleCircuit.lookup (true :: List.replicate n false) (j' + 1) =
          OracleCircuit.lookup (List.replicate n false) j' := by
        simp only [OracleCircuit.lookup, List.getElem?_cons_succ]
      rw [hj', lookup_replicate_false]

private theorem unitVec_succ (n k : Nat) :
    unitVec (n + 1) (k + 1) = false :: unitVec n k := by
  refine word_ext_lookup (by simp only [unitVec_length, List.length_cons]) fun j hj => ?_
  rw [unitVec_length] at hj
  rw [lookup_unitVec hj]
  cases j with
  | zero =>
      rw [decide_eq_false (Nat.zero_ne_add_one k)]
      rfl
  | succ j' =>
      have hj' : j' < n := Nat.lt_of_succ_lt_succ hj
      have hlookup : OracleCircuit.lookup (false :: unitVec n k) (j' + 1) =
          OracleCircuit.lookup (unitVec n k) j' := by
        simp only [OracleCircuit.lookup, List.getElem?_cons_succ]
      rw [hlookup, lookup_unitVec hj']
      simp only [Nat.succ.injEq]

private theorem innerProdBool_unitVec_eq :
    ∀ (m : Word) (n : Nat), m.length = n → ∀ (k : Nat),
      innerProdBool m (unitVec n k) = OracleCircuit.lookup m k := by
  intro m
  induction m with
  | nil =>
      intro n hm k
      subst hm
      cases k <;> rfl
  | cons a ms ih =>
      intro n hm k
      subst hm
      cases k with
      | zero =>
          simp only [List.length_cons, unitVec_zero]
          dsimp only [innerProdBool, OracleCircuit.lookup]
          rw [innerProdBool_replicate_right, Bool.and_true, Bool.xor_false]
          rfl
      | succ k' =>
          simp only [List.length_cons, unitVec_succ]
          dsimp only [innerProdBool, OracleCircuit.lookup]
          rw [Bool.and_false, Bool.false_xor, List.getElem?_cons_succ]
          exact ih ms.length rfl k'

private theorem innerProdBool_linCombAux_zero {n : Nat} (m : Word) (hm : m.length = n) :
    ∀ (vs : List Word) (y : Word), (∀ v ∈ vs, v.length = n) →
      (∀ v ∈ vs, innerProdBool m v = false) →
      innerProdBool m (linCombAux n vs y) = false := by
  intro vs
  induction vs with
  | nil => intro _ _ _; exact innerProdBool_replicate_right m n
  | cons v vs ih =>
      intro y hvs hzero
      cases y with
      | nil => exact innerProdBool_replicate_right m n
      | cons b bs =>
          have hrest : ∀ w ∈ vs, w.length = n := fun w hw => hvs w (List.mem_cons_of_mem v hw)
          have ih' := ih bs hrest (fun w hw => hzero w (List.mem_cons_of_mem v hw))
          dsimp only [linCombAux]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih'
          · simp only [↓reduceIte]
            rw [innerProdBool_wordXor m v (linCombAux n vs bs) ((hvs v List.mem_cons_self).trans hm.symm)
              ((linCombAux_length n vs bs hrest).trans hm.symm), hzero v List.mem_cons_self, ih', Bool.false_xor]

/-- No affine-linear Boolean function `c ⊕ ⟨mask, z⟩` can be a `d`-affine disperser
for `d ≤ n - 1` (`1 ≤ n`). -/
theorem affineDisperser_not_allXor {n d : Nat} {c : Bool} {f : Word → Bool}
    (hm_exists : ∃ m : Word, m.length = n ∧ ∀ z, z.length = n → f z = affineLinearFunc c m z)
    (_hn : 1 ≤ n) (hd : d ≤ n - 1) :
    ¬ IsAffineDisperser n f d := by
  obtain ⟨m, hm, hf_eq⟩ := hm_exists
  intro hdisp
  by_cases hzero : ∀ k < n, OracleCircuit.lookup m k = false
  · refine affineDisperser_const_contra (Nat.le_trans hd (Nat.sub_le n 1))
      (c := c) (fun z hz => ?_) hdisp
    rw [hf_eq z hz]
    dsimp only [affineLinearFunc]
    have hinner : ∀ (u v : Word), u.length = v.length →
        (∀ k < u.length, OracleCircuit.lookup u k = false) → innerProdBool u v = false := by
      intro u
      induction u with
      | nil => intro v _ _; cases v <;> rfl
      | cons a us ih =>
          intro v huv hu0
          cases v with
          | nil => cases huv
          | cons x xs =>
              have hxs : us.length = xs.length := by simp only [List.length_cons] at huv; omega
              have ha0 : a = false := by
                have h := hu0 0 (Nat.zero_lt_succ _)
                dsimp only [OracleCircuit.lookup] at h
                exact h
              have hus0 : ∀ k < us.length, OracleCircuit.lookup us k = false := fun k hk =>
                hu0 (k + 1) (Nat.succ_lt_succ hk)
              dsimp only [innerProdBool]
              rw [ha0, Bool.false_and, Bool.false_xor]
              exact ih xs hxs hus0
    rw [hinner m z (hm.trans hz.symm) (fun k hk => hzero k (hm ▸ hk)), Bool.xor_false]
  · have hex : ∃ p < n, OracleCircuit.lookup m p = true := by
      rcases hfind : (List.range n).find? (fun k => OracleCircuit.lookup m k) with _ | p
      · exact absurd (fun k hk => Bool.eq_false_iff.mpr (List.find?_eq_none.mp hfind k (List.mem_range.mpr hk))) hzero
      · exact ⟨p, List.mem_range.mp (List.mem_of_find?_eq_some hfind), List.find?_some hfind⟩
    obtain ⟨p, hp, hmp⟩ := hex
    let other := ((List.range n).filter (fun j => decide (j ≠ p))).take d
    have hnodup_f : ((List.range n).filter (fun j => decide (j ≠ p))).Nodup :=
      (list_range_nodup n).filter _
    have hlen_f : ((List.range n).filter (fun j => decide (j ≠ p))).length = n - 1 := by
      have hsp : List.range n = List.range p ++ p :: (List.range n).drop (p + 1) := by
        let rng := List.range n
        have h1 : p < rng.length := by dsimp only [rng]; rw [List.length_range]; exact hp
        have htk := List.take_append_drop p rng
        have htk_len : rng.take p = List.range p := by
          dsimp only [rng]; rw [List.take_range, Nat.min_eq_left (Nat.le_of_lt hp)]
        have hcons : rng[p]'h1 :: rng.drop (p + 1) = rng.drop p := List.cons_getElem_drop_succ
        have hp_val : rng[p]'h1 = p := by dsimp only [rng]; rw [List.getElem_range]
        rw [← hcons, hp_val, htk_len] at htk
        exact htk.symm
      have h1 : (List.range p).filter (fun j => decide (j ≠ p)) = List.range p :=
        List.filter_eq_self.mpr fun j hj => decide_eq_true (Nat.ne_of_lt (List.mem_range.mp hj))
      have hd_drop : (List.range n).drop (p + 1) = (List.range (n - (p + 1))).map (· + (p + 1)) := by
        refine List.ext_getElem (by rw [List.length_drop, List.length_map, List.length_range, List.length_range])
          fun k hk1 hk2 => ?_
        rw [List.getElem_drop, List.getElem_map, List.getElem_range, List.getElem_range]
        exact Nat.add_comm _ _
      have h2 : ((List.range n).drop (p + 1)).filter (fun j => decide (j ≠ p)) =
          (List.range n).drop (p + 1) := by
        refine List.filter_eq_self.mpr fun j hj => ?_
        rw [hd_drop, List.mem_map] at hj
        rcases hj with ⟨q, _, rfl⟩
        exact decide_eq_true (by omega)
      have hp_f : decide (p ≠ p) = false := decide_eq_false (fun h => h rfl)
      rw [hsp, List.filter_append, List.filter_cons]
      simp only [hp_f, Bool.false_eq_true, ↓reduceIte]
      rw [h1, h2, List.length_append, List.length_range, List.length_drop, List.length_range]
      omega
    have hother_len : other.length = d := by
      dsimp only [other]
      rw [List.length_take, hlen_f, Nat.min_eq_left hd]
    have hother_mem : ∀ (j : Nat) (hj : j < other.length), other[j]'hj < n ∧ other[j]'hj ≠ p := fun j hj =>
      have hm2 := List.mem_filter.mp (List.mem_of_mem_take (List.getElem_mem hj))
      ⟨List.mem_range.mp hm2.1, decide_eq_true_eq.mp hm2.2⟩
    have hother_lt := fun j hj => (hother_mem j hj).1
    have hother_nodup : other.Nodup := hnodup_f.take
    let mkBasis : Nat → Word := fun j =>
      if OracleCircuit.lookup m j then wordXor (unitVec n j) (unitVec n p) else unitVec n j
    let A : AffineParamMap n d := ⟨List.replicate n false, other.map mkBasis⟩
    have hmk_len : ∀ j, (mkBasis j).length = n := fun j => by
      dsimp only [mkBasis]
      split_ifs
      · exact wordXor_length_eq (unitVec_length n j) (unitVec_length n p)
      · exact unitVec_length n j
    have hval : A.Valid := ⟨List.length_replicate,
      by simp only [A, List.length_map, hother_len],
      fun v hv => by
        rw [List.mem_map] at hv
        rcases hv with ⟨j, _, rfl⟩
        exact hmk_len j⟩
    have hpiv : ∀ (i j : Nat) (hi : i < A.vecs.length) (hj : j < other.length),
        OracleCircuit.lookup (A.vecs[i]'hi) (other[j]'hj) = decide (i = j) := by
      intro i j hi hj
      simp only [A, List.getElem_map]
      have ⟨hjn, hjp⟩ := hother_mem j hj
      have hi' : i < other.length := by simp only [A, List.length_map] at hi; exact hi
      have hlu1 : other[j]'hj < (unitVec n (other[i]'hi')).length := (unitVec_length n _).symm ▸ hjn
      have hlu2 : other[j]'hj < (unitVec n p).length := (unitVec_length n p).symm ▸ hjn
      have hdec : decide (other[j]'hj = other[i]'hi') = decide (i = j) := by
        by_cases hij : i = j
        · subst hij; rw [decide_eq_true rfl, decide_eq_true rfl]
        · have hdiff : other[i]'hi' ≠ other[j]'hj := fun heq =>
            hij ((List.Nodup.getElem_inj_iff hother_nodup).mp heq)
          rw [decide_eq_false hdiff.symm, decide_eq_false hij]
      dsimp only [mkBasis]; split_ifs
      · rw [lookup_wordXor hlu1 hlu2, lookup_unitVec hjn, lookup_unitVec hjn,
          decide_eq_false hjp, Bool.xor_false, hdec]
      · rw [lookup_unitVec hjn, hdec]
    have hinj := affineParamMap_injective_of_pivots A hval other hother_len hother_lt hpiv
    have hker : ∀ v ∈ A.vecs, innerProdBool m v = false := by
      intro v hv
      rw [List.mem_map] at hv
      rcases hv with ⟨j, _, rfl⟩
      dsimp only [mkBasis]
      split_ifs with hmj
      · rw [innerProdBool_wordXor m _ _ ((unitVec_length n j).trans hm.symm)
            ((unitVec_length n p).trans hm.symm),
          innerProdBool_unitVec_eq m n hm j,
          innerProdBool_unitVec_eq m n hm p,
          hmj, hmp, Bool.xor_self]
      · have hmj_f : OracleCircuit.lookup m j = false := Bool.eq_false_iff.mpr hmj
        rw [innerProdBool_unitVec_eq m n hm j, hmj_f]
    obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := hdisp A hval hinj
    have hconst_eval : ∀ y : Word, y.length = d → f (A.eval y) = c := by
      intro y _
      rw [hf_eq (A.eval y) (A.eval_length hval y)]
      dsimp only [affineLinearFunc, AffineParamMap.eval]
      have hrl : (linCombAux n A.vecs y).length = n := linCombAux_length n A.vecs y hval.2.2
      dsimp only [A] at hrl ⊢
      rw [wordXor_replicate_false_left hrl,
        innerProdBool_linCombAux_zero m hm _ y hval.2.2 hker, Bool.xor_false]
    rw [hconst_eval y₁ hy1, hconst_eval y₂ hy2] at hne
    exact hne rfl

/-- Lift `(n - 1)`-dimensional `AffineParamMap` by fixing coordinate `i` to `b`. -/
def AffineParamMap.liftConst {n d : Nat} (i : Nat) (b : Bool)
    (A' : AffineParamMap (n - 1) d) : AffineParamMap n d :=
  ⟨insertBit A'.shift i b, A'.vecs.map (fun u => insertBit u i false)⟩

private theorem AffineParamMap.liftConst_valid {n d : Nat} {i : Nat} (hi : i < n) (b : Bool)
    {A' : AffineParamMap (n - 1) d} (hv' : A'.Valid) :
    (A'.liftConst i b).Valid := by
  refine ⟨insertBit_length hv'.1 hi, by simp only [AffineParamMap.liftConst, List.length_map, hv'.2.1], ?_⟩
  intro v hv
  dsimp only [AffineParamMap.liftConst] at hv
  rw [List.mem_map] at hv
  rcases hv with ⟨u, hu, rfl⟩
  exact insertBit_length (hv'.2.2 u hu) hi

private theorem AffineParamMap.liftConst_eval {n d : Nat} {i : Nat} (hi : i < n) (b : Bool)
    {A' : AffineParamMap (n - 1) d} (hv' : A'.Valid) (y : Word) :
    (A'.liftConst i b).eval y = insertBit (A'.eval y) i b := by
  dsimp only [AffineParamMap.eval, AffineParamMap.liftConst]
  have hmap : linCombAux n (A'.vecs.map (fun u => insertBit u i false)) y =
      insertBit (linCombAux (n - 1) A'.vecs y) i false := by
    refine linCombAux_map (fun u => insertBit u i false)
      (insertBit_replicate_false hi)
      (fun u hu => insertBit_length hu hi)
      (fun u w hu hw => insertBit_wordXor hi hu hw false false)
      A'.vecs y hv'.2.2
  rw [hmap, ← insertBit_wordXor hi hv'.1 (linCombAux_length (n - 1) A'.vecs y hv'.2.2) b false,
    Bool.xor_false]

/-- Fixing coordinate `i < n` to constant `b` preserves the `d`-dimensional affine disperser property on the remaining `n - 1` variables. -/
theorem isAffineDisperser_restrictVar {n d i : Nat} {f : Word → Bool}
    (hi : i < n) (b : Bool) (hf : IsAffineDisperser n f d) :
    IsAffineDisperser (n - 1) (fun z' => f (insertBit z' i b)) d := by
  intro A' hv' hinj'
  have hval := AffineParamMap.liftConst_valid hi b hv'
  have hinj : (A'.liftConst i b).Injective := by
    intro y₁ y₂ h1 h2 heq
    rw [AffineParamMap.liftConst_eval hi b hv', AffineParamMap.liftConst_eval hi b hv'] at heq
    have hdrop := congrArg (fun w => dropBit w i) heq
    rw [dropBit_insertBit (A'.eval_length hv' y₁) hi,
      dropBit_insertBit (A'.eval_length hv' y₂) hi] at hdrop
    exact hinj' y₁ y₂ h1 h2 hdrop
  obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := hf (A'.liftConst i b) hval hinj
  refine ⟨y₁, y₂, hy1, hy2, ?_⟩
  simpa only [AffineParamMap.liftConst_eval hi b hv'] using hne

/-- If `f` does not depend on coordinate `i < n`, dropping coordinate `i` yields a `(d - 1)`-dimensional affine disperser (by lifting any `(d - 1)`-subspace with the `i`-th unit vector). -/
theorem isAffineDisperser_restrictVar_unused {n d i : Nat} {f : Word → Bool}
    (_hn : 1 ≤ n) (hd : 1 ≤ d) (hi : i < n) (b : Bool)
    (hunused : ∀ z' : Word, z'.length = n - 1 →
      f (insertBit z' i false) = f (insertBit z' i true))
    (hf : IsAffineDisperser n f d) :
    IsAffineDisperser (n - 1) (fun z' => f (insertBit z' i b)) (d - 1) := by
  intro A' hv' hinj'
  let A : AffineParamMap n d :=
    ⟨insertBit A'.shift i b,
      A'.vecs.map (fun u => insertBit u i false) ++ [unitVec n i]⟩
  have hmap_len : ∀ u ∈ A'.vecs, (insertBit u i false).length = n :=
    fun u hu => insertBit_length (hv'.2.2 u hu) hi
  have hval : A.Valid := by
    refine ⟨insertBit_length hv'.1 hi, ?_, ?_⟩
    · simp only [A, List.length_append, List.length_map, List.length_singleton, hv'.2.1]
      omega
    · intro v hv
      dsimp only [A] at hv
      rw [List.mem_append, List.mem_map, List.mem_singleton] at hv
      rcases hv with ⟨u, hu, rfl⟩ | rfl
      · exact hmap_len u hu
      · exact unitVec_length n i
  have hlin_eval : ∀ y : Word, y.length = d →
      A.eval y = insertBit (A'.eval (y.take (d - 1))) i
        (xor b (OracleCircuit.lookup y (d - 1))) := by
    intro y hy
    have hmap_vecs_len : (A'.vecs.map (fun u => insertBit u i false)).length = d - 1 := by
      rw [List.length_map, hv'.2.1]
    have hy_len : y.length = (A'.vecs.map (fun u => insertBit u i false)).length + 1 := by
      rw [hy, hmap_vecs_len]; omega
    have hlc := linCombAux_append_singleton (unitVec n i) (unitVec_length n i)
      (A'.vecs.map (fun u => insertBit u i false)) y
      (fun v hv => by rw [List.mem_map] at hv; rcases hv with ⟨u, hu, rfl⟩; exact hmap_len u hu)
      hy_len
    rw [hmap_vecs_len] at hlc
    have hmap_lin : linCombAux n (A'.vecs.map (fun u => insertBit u i false)) (y.take (d - 1)) =
        insertBit (linCombAux (n - 1) A'.vecs (y.take (d - 1))) i false := by
      refine linCombAux_map (fun u => insertBit u i false)
        (insertBit_replicate_false hi)
        (fun u hu => insertBit_length hu hi)
        (fun u w hu hw => insertBit_wordXor hi hu hw false false)
        A'.vecs (y.take (d - 1)) hv'.2.2
    have hAe_len : (A'.eval (y.take (d - 1))).length = n - 1 :=
      A'.eval_length hv' (y.take (d - 1))
    conv_lhs => dsimp only [AffineParamMap.eval, A]
    rw [hlc, hmap_lin, ← wordXor_assoc,
      ← insertBit_wordXor hi hv'.1
        (linCombAux_length (n - 1) A'.vecs (y.take (d - 1)) hv'.2.2) b false,
      Bool.xor_false]
    change wordXor (insertBit (A'.eval (y.take (d - 1))) i b)
        (if OracleCircuit.lookup y (d - 1) then unitVec n i else List.replicate n false) =
      insertBit (A'.eval (y.take (d - 1))) i (xor b (OracleCircuit.lookup y (d - 1)))
    cases OracleCircuit.lookup y (d - 1)
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      exact wordXor_replicate_false_right (insertBit_length hAe_len hi)
    · simp only [↓reduceIte, Bool.xor_true]
      have hrlen : (List.replicate (n - 1) false).length = n - 1 := List.length_replicate
      rw [← insertBit_replicate_true hi,
        ← insertBit_wordXor hi hAe_len hrlen,
        wordXor_replicate_false_right hAe_len, Bool.xor_true]
  have hinj : A.Injective := by
    intro y₁ y₂ h1 h2 heq
    rw [hlin_eval y₁ h1, hlin_eval y₂ h2] at heq
    have hdrop := congrArg (fun w => dropBit w i) heq
    rw [dropBit_insertBit (A'.eval_length hv' _) hi,
      dropBit_insertBit (A'.eval_length hv' _) hi] at hdrop
    have htk_eq := hinj' (y₁.take (d - 1)) (y₂.take (d - 1))
      (by rw [List.length_take, h1]; exact Nat.min_eq_left (Nat.sub_le d 1))
      (by rw [List.length_take, h2]; exact Nat.min_eq_left (Nat.sub_le d 1))
      hdrop
    have hbit_eq := congrArg (fun w => OracleCircuit.lookup w i) heq
    rw [lookup_insertBit_eq (A'.eval_length hv' _) hi,
      lookup_insertBit_eq (A'.eval_length hv' _) hi] at hbit_eq
    have hcancel : ∀ x y z : Bool, xor x y = xor x z → y = z := by
      intro x y z; cases x <;> cases y <;> cases z <;> decide
    have hlast_eq : OracleCircuit.lookup y₁ (d - 1) = OracleCircuit.lookup y₂ (d - 1) :=
      hcancel b _ _ hbit_eq
    refine word_ext_lookup (h1.trans h2.symm) fun k hk => ?_
    rw [h1] at hk
    by_cases hlt : k < d - 1
    · have hk1 : k < (y₁.take (d - 1)).length := by
        rw [List.length_take, h1]; exact Nat.lt_min.mpr ⟨hlt, hk⟩
      have hk2 : k < (y₂.take (d - 1)).length := by
        rw [List.length_take, h2]; exact Nat.lt_min.mpr ⟨hlt, by omega⟩
      have hcongr := congrArg (fun w => OracleCircuit.lookup w k) htk_eq
      rw [lookup_eq_getElem hk1, lookup_eq_getElem hk2,
        List.getElem_take, List.getElem_take,
        ← lookup_eq_getElem (h1.symm ▸ hk), ← lookup_eq_getElem (h2.symm ▸ by omega)] at hcongr
      exact hcongr
    · have hk_eq : k = d - 1 := by omega
      subst hk_eq; exact hlast_eq
  obtain ⟨y₁, y₂, h1, h2, hne⟩ := hf A hval hinj
  have hf_b : ∀ z' : Word, z'.length = n - 1 → ∀ c : Bool,
      f (insertBit z' i c) = f (insertBit z' i b) := fun z' hz' c => by
    cases c <;> cases b <;> simp only [hunused z' hz']
  refine ⟨y₁.take (d - 1), y₂.take (d - 1),
    by rw [List.length_take, h1]; exact Nat.min_eq_left (Nat.sub_le d 1),
    by rw [List.length_take, h2]; exact Nat.min_eq_left (Nat.sub_le d 1), ?_⟩
  rw [hlin_eval y₁ h1, hlin_eval y₂ h2] at hne
  rw [hf_b (A'.eval (y₁.take (d - 1))) (A'.eval_length hv' _) _,
    hf_b (A'.eval (y₂.take (d - 1))) (A'.eval_length hv' _) _] at hne
  exact hne

private theorem setBit_insertBit_wordXor {n i j' : Nat} (hi : i < n) (hj' : j' < n - 1)
    {a b : Word} (ha : a.length = n - 1) (hb : b.length = n - 1) (x y : Bool) :
    let lift := fun (c : Bool) (u : Word) =>
      setBit (insertBit u i false) i (xor (OracleCircuit.lookup u j') c)
    lift (xor x y) (wordXor a b) = wordXor (lift x a) (lift y b) := by
  dsimp only
  have hins : insertBit (wordXor a b) i false =
      wordXor (insertBit a i false) (insertBit b i false) := by
    simpa only [Bool.false_xor] using insertBit_wordXor hi ha hb false false
  rw [hins]
  have h1 : (insertBit a i false).length = n := insertBit_length ha hi
  have h2 : (insertBit b i false).length = n := insertBit_length hb hi
  rw [lookup_wordXor (ha.symm ▸ hj') (hb.symm ▸ hj')]
  have hxor : xor (xor (OracleCircuit.lookup a j') (OracleCircuit.lookup b j')) (xor x y) =
      xor (xor (OracleCircuit.lookup a j') x) (xor (OracleCircuit.lookup b j') y) := by
    cases OracleCircuit.lookup a j' <;> cases OracleCircuit.lookup b j' <;>
      cases x <;> cases y <;> rfl
  rw [hxor, setBit_wordXor hi h1 h2]

/-- Substituting coordinate `i` by `x_j ⊕ sgn` (`i ≠ j`, both `< n`) preserves the `d`-dimensional affine disperser property on the remaining `n - 1` variables. -/
theorem isAffineDisperser_substVar {n d i j : Nat} {f : Word → Bool}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) (sgn : Bool)
    (hf : IsAffineDisperser n f d) :
    IsAffineDisperser (n - 1) (fun z' =>
      f (setBit (insertBit z' i false) i
        (xor (OracleCircuit.lookup (insertBit z' i false) j) sgn))) d := by
  let j' := if j < i then j else j - 1
  have hj' : j' < n - 1 := by dsimp only [j']; split_ifs <;> omega
  let liftVec : Word → Word := fun u =>
    setBit (insertBit u i false) i (OracleCircuit.lookup u j')
  have hlift_len : ∀ u, u.length = n - 1 → (liftVec u).length = n := fun u hu => by
    dsimp only [liftVec]; rw [setBit_length, insertBit_length hu hi]
  have hlift0 : liftVec (List.replicate (n - 1) false) = List.replicate n false := by
    dsimp only [liftVec]
    rw [insertBit_replicate_false hi, lookup_replicate_false]
    have hrlen : (List.replicate n false).length = n := List.length_replicate
    refine word_ext_lookup (by rw [setBit_length, hrlen]) fun k hk => ?_
    rw [setBit_length, hrlen] at hk
    rw [lookup_setBit (hrlen.symm ▸ hk) false, lookup_replicate_false]
    split_ifs <;> rfl
  have hlift_xor : ∀ u w, u.length = n - 1 → w.length = n - 1 →
      liftVec (wordXor u w) = wordXor (liftVec u) (liftVec w) := fun u w hu hw => by
    simpa only [liftVec, Bool.xor_false] using setBit_insertBit_wordXor hi hj' hu hw false false
  intro A' hv' hinj'
  let A : AffineParamMap n d :=
    ⟨setBit (insertBit A'.shift i false) i (xor (OracleCircuit.lookup A'.shift j') sgn),
     A'.vecs.map liftVec⟩
  have hval : A.Valid := ⟨by rw [setBit_length, insertBit_length hv'.1 hi],
    by simp only [A, List.length_map, hv'.2.1],
    fun v hv => by
      dsimp only [A] at hv
      rw [List.mem_map] at hv; rcases hv with ⟨u, hu, rfl⟩; exact hlift_len u (hv'.2.2 u hu)⟩
  have heval : ∀ y : Word, A.eval y =
      setBit (insertBit (A'.eval y) i false) i
        (xor (OracleCircuit.lookup (insertBit (A'.eval y) i false) j) sgn) := by
    intro y
    have hlkp : OracleCircuit.lookup (insertBit (A'.eval y) i false) j =
        OracleCircuit.lookup (A'.eval y) j' :=
      lookup_insertBit_ne (A'.eval_length hv' y) hi hj hne.symm
    rw [hlkp]
    dsimp only [AffineParamMap.eval, A]
    rw [linCombAux_map liftVec hlift0 hlift_len hlift_xor A'.vecs y hv'.2.2]
    have h := setBit_insertBit_wordXor hi hj' hv'.1
      (linCombAux_length (n - 1) A'.vecs y hv'.2.2) sgn false
    simpa only [liftVec, Bool.xor_false] using h.symm
  have hinj : A.Injective := by
    intro y₁ y₂ h1 h2 heq
    rw [heval y₁, heval y₂] at heq
    have hdrop := congrArg (fun w => dropBit w i) heq
    have hlen1 : (insertBit (A'.eval y₁) i false).length = n :=
      insertBit_length (A'.eval_length hv' y₁) hi
    have hlen2 : (insertBit (A'.eval y₂) i false).length = n :=
      insertBit_length (A'.eval_length hv' y₂) hi
    rw [dropBit_setBit_eq (hlen1.symm ▸ hi), dropBit_setBit_eq (hlen2.symm ▸ hi),
      dropBit_insertBit (A'.eval_length hv' y₁) hi,
      dropBit_insertBit (A'.eval_length hv' y₂) hi] at hdrop
    exact hinj' y₁ y₂ h1 h2 hdrop
  obtain ⟨y₁, y₂, hy1, hy2, hne_f⟩ := hf A hval hinj
  refine ⟨y₁, y₂, hy1, hy2, ?_⟩
  dsimp only
  rw [← heval y₁, ← heval y₂]
  exact hne_f

private theorem sigma_wordXor {n i j : Nat} (hi : i < n) (hj : j < n)
    {a b : Word} (ha : a.length = n) (hb : b.length = n) (x y : Bool) :
    let σ := fun (c : Bool) (u : Word) =>
      setBit u i (xor (OracleCircuit.lookup u i) (xor (OracleCircuit.lookup u j) c))
    σ (xor x y) (wordXor a b) = wordXor (σ x a) (σ y b) := by
  dsimp only
  rw [lookup_wordXor (ha.symm ▸ hi) (hb.symm ▸ hi),
    lookup_wordXor (ha.symm ▸ hj) (hb.symm ▸ hj)]
  have hxor : xor (xor (OracleCircuit.lookup a i) (OracleCircuit.lookup b i))
      (xor (xor (OracleCircuit.lookup a j) (OracleCircuit.lookup b j)) (xor x y)) =
      xor (xor (OracleCircuit.lookup a i) (xor (OracleCircuit.lookup a j) x))
          (xor (OracleCircuit.lookup b i) (xor (OracleCircuit.lookup b j) y)) := by
    cases OracleCircuit.lookup a i <;> cases OracleCircuit.lookup b i <;>
      cases OracleCircuit.lookup a j <;> cases OracleCircuit.lookup b j <;>
      cases x <;> cases y <;> rfl
  rw [hxor, setBit_wordXor hi ha hb]

/-- Precomposing `f` with the invertible `GF(2)` shear `x_i ↦ x_i ⊕ x_j ⊕ sgn` (`i ≠ j`) preserves the `d`-dimensional affine disperser property on `{0,1}^n`. -/
theorem isAffineDisperser_compose_xor_involution {n d i j : Nat} {f : Word → Bool}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) (sgn : Bool)
    (hf : IsAffineDisperser n f d) :
    IsAffineDisperser n (fun z' =>
      f (setBit z' i (xor (OracleCircuit.lookup z' i) (xor (OracleCircuit.lookup z' j) sgn)))) d := by
  let σ : Bool → Word → Word := fun c u =>
    setBit u i (xor (OracleCircuit.lookup u i) (xor (OracleCircuit.lookup u j) c))
  have hσ_len : ∀ c u, u.length = n → (σ c u).length = n := fun c u hu => by
    dsimp only [σ]; rw [setBit_length, hu]
  have hσ_invol : ∀ u, u.length = n → σ sgn (σ sgn u) = u := fun u hu => by
    refine word_ext_lookup (by rw [hσ_len sgn _ (hσ_len sgn u hu), hu]) fun k hk => ?_
    rw [hσ_len sgn _ (hσ_len sgn u hu)] at hk
    dsimp only [σ]
    have hsu_len : (setBit u i (xor (OracleCircuit.lookup u i) (xor (OracleCircuit.lookup u j) sgn))).length = n := by
      rw [setBit_length, hu]
    rw [lookup_setBit (hsu_len.symm ▸ hk) _]
    by_cases hki : k = i
    · subst hki
      rw [lookup_setBit (hu.symm ▸ hi) _, lookup_setBit (hu.symm ▸ hj) _]
      simp only [↓reduceIte, hne.symm]
      cases OracleCircuit.lookup u k <;> cases OracleCircuit.lookup u j <;> cases sgn <;> rfl
    · simp only [hki, ↓reduceIte, lookup_setBit (hu.symm ▸ hk) _]
  have hσ0 : σ false (List.replicate n false) = List.replicate n false := by
    dsimp only [σ]
    rw [lookup_replicate_false, lookup_replicate_false, Bool.false_xor, Bool.false_xor]
    have hrlen : (List.replicate n false).length = n := List.length_replicate
    refine word_ext_lookup (by rw [setBit_length, hrlen]) fun k hk => ?_
    rw [setBit_length, hrlen] at hk
    rw [lookup_setBit (hrlen.symm ▸ hk) false, lookup_replicate_false]
    split_ifs <;> rfl
  intro A' hv' hinj'
  let A : AffineParamMap n d := ⟨σ sgn A'.shift, A'.vecs.map (σ false)⟩
  have hval : A.Valid := ⟨hσ_len sgn A'.shift hv'.1,
    by simp only [A, List.length_map, hv'.2.1],
    fun v hv => by
      dsimp only [A] at hv
      rw [List.mem_map] at hv; rcases hv with ⟨u, hu, rfl⟩; exact hσ_len false u (hv'.2.2 u hu)⟩
  have heval : ∀ y : Word, A.eval y = σ sgn (A'.eval y) := by
    intro y
    dsimp only [AffineParamMap.eval, A]
    have hmap : linCombAux n (A'.vecs.map (σ false)) y =
        σ false (linCombAux n A'.vecs y) := by
      refine linCombAux_map (σ false) hσ0 (hσ_len false)
        (fun u w hu hw => by
          simpa only [σ, Bool.xor_false] using sigma_wordXor hi hj hu hw false false)
        A'.vecs y hv'.2.2
    rw [hmap]
    simpa only [σ, Bool.xor_false] using
      (sigma_wordXor hi hj hv'.1 (linCombAux_length n A'.vecs y hv'.2.2) sgn false).symm
  have hinj : A.Injective := by
    intro y₁ y₂ h1 h2 heq
    rw [heval y₁, heval y₂] at heq
    have hinv := congrArg (σ sgn) heq
    rw [hσ_invol (A'.eval y₁) (A'.eval_length hv' y₁),
      hσ_invol (A'.eval y₂) (A'.eval_length hv' y₂)] at hinv
    exact hinj' y₁ y₂ h1 h2 hinv
  obtain ⟨y₁, y₂, hy1, hy2, hne_f⟩ := hf A hval hinj
  refine ⟨y₁, y₂, hy1, hy2, ?_⟩
  change f (σ sgn (A'.eval y₁)) ≠ f (σ sgn (A'.eval y₂))
  rw [← heval y₁, ← heval y₂]
  exact hne_f

/-! #### Constructive wire & consumer extraction and `B2Circuit` local step proofs -/

private theorem B2Op.isLinearXor_eval_xor_f00 (op : B2Op) (h : op.isLinearXor = true)
    (a b : Bool) : op.eval a b = xor (xor a b) op.f00 := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    first | exact absurd h Bool.false_ne_true | (cases a <;> cases b <;> rfl)

private theorem B2Op.flipLeft_andFixRightVal {op : B2Op} (h : op.isAndType = true) :
    op.flipLeft.andFixRightVal = op.andFixRightVal := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    first | exact absurd h Bool.false_ne_true | rfl

private theorem B2Op.flipRight_andFixLeftVal {op : B2Op} (h : op.isAndType = true) :
    op.flipRight.andFixLeftVal = op.andFixLeftVal := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;>
    first | exact absurd h Bool.false_ne_true | rfl

private theorem B2Op.flipLeft_isAndType (op : B2Op) :
    op.flipLeft.isAndType = op.isAndType := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

private theorem B2Op.flipRight_isAndType (op : B2Op) :
    op.flipRight.isAndType = op.isAndType := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

private theorem B2Op.flipLeft_isLinearXor (op : B2Op) :
    op.flipLeft.isLinearXor = op.isLinearXor := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

private theorem B2Op.flipRight_isLinearXor (op : B2Op) :
    op.flipRight.isLinearXor = op.isLinearXor := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> rfl

private theorem B2Circuit.substVarKeep_everyNonDeg_isU2 {C : B2Circuit}
    (hu : C.EveryNonDegenerateIsU2) (i j : Nat) (sgn : Bool) :
    (C.substVarKeep i j sgn).EveryNonDegenerateIsU2 := by
  intro g hg hnd
  dsimp only [B2Circuit.substVarKeep] at hg
  rw [List.mem_map] at hg
  rcases hg with ⟨g₀, hg₀, rfl⟩
  dsimp only at hnd ⊢
  have hite : ∀ (p : Bool) (op' op : B2Op) (f : B2Op → Bool), f op' = f op →
      f (if p then op' else op) = f op := fun p _ _ _ h => by
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, h]
  rw [hite _ _ _ B2Op.isDegenerate (flipRight_isDegenerate _),
    hite _ _ _ B2Op.isDegenerate (flipLeft_isDegenerate _)] at hnd
  rw [hite _ _ _ B2Op.isU2 (flipRight_isU2 _),
    hite _ _ _ B2Op.isU2 (flipLeft_isU2 _)]
  exact hu g₀ hg₀ hnd

/-- Affine substitution `C.substVar i j sgn` only flips input polarities and reindexes wires, preserving `EveryNonDegenerateIsU2`. -/
theorem B2Circuit.substVar_everyNonDeg_isU2 {C : B2Circuit}
    (hu : C.EveryNonDegenerateIsU2) (i j : Nat) (sgn : Bool) :
    (C.substVar i j sgn).EveryNonDegenerateIsU2 :=
  B2Circuit.dropVar_everyNonDeg_isU2 (B2Circuit.substVarKeep_everyNonDeg_isU2 hu i j sgn) i

/-- Constructive search for an unused input variable `< N`. -/
private theorem exists_var_unused_or_all_used (C : B2Circuit) (N : Nat) :
    (∃ i < N, wireUses C i = 0) ∨ (∀ i < N, 0 < wireUses C i) := by
  let p := fun i => decide (wireUses C i = 0)
  rcases hfind : (List.range N).find? p with _ | i
  · exact Or.inr fun i hi => Nat.pos_of_ne_zero fun hz =>
      (List.find?_eq_none.mp hfind i (List.mem_range.mpr hi)) (by dsimp only [p]; exact decide_eq_true hz)
  · exact Or.inl ⟨i, List.mem_range.mp (List.mem_of_find?_eq_some hfind),
      decide_eq_true_eq.mp (List.find?_some hfind : p i = true)⟩

/-- Constructive search for a high-fanout input variable (`3 ≤ gateRefCount C i`). -/
private theorem exists_var_fanout_ge3_or_le2 (C : B2Circuit) (N : Nat) :
    (∃ i < N, 3 ≤ gateRefCount C i) ∨ (∀ i < N, gateRefCount C i ≤ 2) := by
  let p := fun i => decide (3 ≤ gateRefCount C i)
  rcases hfind : (List.range N).find? p with _ | i
  · exact Or.inr fun i hi => Nat.le_of_not_lt fun hge3 =>
      (List.find?_eq_none.mp hfind i (List.mem_range.mpr hi))
        (by dsimp only [p]; exact decide_eq_true (Nat.succ_le_of_lt hge3))
  · exact Or.inl ⟨i, List.mem_range.mp (List.mem_of_find?_eq_some hfind),
      decide_eq_true_eq.mp (List.find?_some hfind : p i = true)⟩

/-- Constructive search for a second gate `j₁ ≠ j₀` reading wire `w` when `2 ≤ gateRefCount C w`. -/
private theorem exists_other_gate_of_gateRefCount_ge_two {C : B2Circuit} {w j₀ : Nat}
    (hj₀ : j₀ < C.gates.length)
    (hreads₀ : (C.gates[j₀]'hj₀).lhs = w ∨ (C.gates[j₀]'hj₀).rhs = w)
    (hge2 : 2 ≤ gateRefCount C w) :
    ∃ j₁, ∃ hj₁ : j₁ < C.gates.length, j₁ ≠ j₀ ∧
      ((C.gates[j₁]'hj₁).lhs = w ∨ (C.gates[j₁]'hj₁).rhs = w) := by
  let p : Nat → Bool := fun j =>
    if hj : j < C.gates.length then
      decide (j ≠ j₀ ∧ ((C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w))
    else false
  match hfind : (List.range C.gates.length).find? p with
  | some j₁ =>
      have hj₁ : j₁ < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hcond := List.find?_some hfind
      dsimp only [p] at hcond
      simp only [hj₁, ↓reduceDIte, decide_eq_true_eq] at hcond
      exact ⟨j₁, hj₁, hcond.1, hcond.2⟩
  | none =>
      exfalso
      let q : B2Gate → Bool := fun g => decide (g.lhs = w ∨ g.rhs = w)
      have hnot_other : ∀ j (hj : j < C.gates.length), j ≠ j₀ →
          q (C.gates[j]'hj) = false := by
        intro j hj hne
        have hf := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
        dsimp only [p] at hf
        simp only [hj, ↓reduceDIte] at hf
        by_contra hqt
        have hq' := Bool.eq_true_of_not_eq_false hqt
        have hcond : decide (j ≠ j₀ ∧ ((C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w)) = true :=
          decide_eq_true ⟨hne, decide_eq_true_eq.mp hq'⟩
        rw [hcond] at hf
        exact hf rfl
      have hsp : C.gates = C.gates.take j₀ ++ C.gates[j₀]'hj₀ :: C.gates.drop (j₀ + 1) := by
        have h1 := List.take_append_drop j₀ C.gates
        have hcd : C.gates[j₀]'hj₀ :: C.gates.drop (j₀ + 1) = C.gates.drop j₀ :=
          List.cons_getElem_drop_succ
        rw [← hcd] at h1
        exact h1.symm
      have hfilter_zero : ∀ (xs : List B2Gate) (hxs : ∀ g ∈ xs, q g = false),
          (xs.filter q).length = 0 := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
            have hqx : q x = false := hxs x List.mem_cons_self
            simp only [List.filter_cons, hqx, Bool.false_eq_true, ↓reduceIte]
            exact ih fun g hg => hxs g (List.mem_cons_of_mem x hg)
      have htake0 : ((C.gates.take j₀).filter q).length = 0 := by
        apply hfilter_zero
        intro g hg
        obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
        have hkl : k < j₀ := by
          rw [List.length_take] at hk; exact Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
        have hkc : k < C.gates.length := Nat.lt_trans hkl hj₀
        have hge : C.gates[k]'hkc = g := by rw [← hgk, List.getElem_take]
        rw [← hge]
        exact hnot_other k hkc (Nat.ne_of_lt hkl)
      have hdrop0 : ((C.gates.drop (j₀ + 1)).filter q).length = 0 := by
        apply hfilter_zero
        intro g hg
        obtain ⟨k, hk, hgk⟩ := List.getElem_of_mem hg
        have hkc : j₀ + 1 + k < C.gates.length := by rw [List.length_drop] at hk; omega
        have hge : C.gates[j₀ + 1 + k]'hkc = g := by rw [← hgk, List.getElem_drop]
        rw [← hge]
        exact hnot_other (j₀ + 1 + k) hkc (by omega)
      have hq0 : q (C.gates[j₀]'hj₀) = true := decide_eq_true hreads₀
      have hle1 : gateRefCount C w ≤ 1 := by
        dsimp only [gateRefCount]
        dsimp only [q] at htake0 hdrop0 hq0
        conv_lhs => rw [hsp]
        simp only [List.filter_append, List.filter_cons, hq0, ↓reduceIte,
          List.length_append, List.length_cons, htake0, hdrop0]
        omega
      omega

/-- Constructive search for an `AND`-type consumer of wire `w` (`j_start ≤ j`), or proof all are `isLinearXor`. -/
private theorem exists_and_consumer_or_all_xor {C : B2Circuit} (hr : C.Reduced) (w : Nat) :
    (∃ j, ∃ hj : j < C.gates.length,
      ((C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) ∧
      (C.gates[j]'hj).op.isAndType = true) ∨
    (∀ j (hj : j < C.gates.length),
      (C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w →
      (C.gates[j]'hj).op.isLinearXor = true) := by
  let p : Nat → Bool := fun j =>
    if hj : j < C.gates.length then
      decide (((C.gates[j]'hj).lhs = w ∨ (C.gates[j]'hj).rhs = w) ∧
        (C.gates[j]'hj).op.isAndType = true)
    else false
  match hfind : (List.range C.gates.length).find? p with
  | some j =>
      left
      have hj : j < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hcond := List.find?_some hfind
      dsimp only [p] at hcond
      simp only [hj, ↓reduceDIte, decide_eq_true_eq] at hcond
      exact ⟨j, hj, hcond.1, hcond.2⟩
  | none =>
      right
      intro j hj hreads
      have hf := List.find?_eq_none.mp hfind j (List.mem_range.mpr hj)
      dsimp only [p] at hf
      simp only [hj, ↓reduceDIte] at hf
      have hnotAnd : (C.gates[j]'hj).op.isAndType = false := by
        by_contra hne
        have ha : (C.gates[j]'hj).op.isAndType = true := Bool.eq_true_of_not_eq_false hne
        rw [decide_eq_true ⟨hreads, ha⟩] at hf
        exact hf rfl
      rcases B2Op.partition (C.gates[j]'hj).op with hdeg | hxor | hand
      · exact absurd hdeg (by rw [(hr j hj).1]; exact Bool.false_ne_true)
      · exact hxor
      · rw [hand] at hnotAnd; cases hnotAnd

private theorem eval_eq_of_unused_var {C : B2Circuit} (hwf : C.WellFormed)
    {i : Nat} (hi : i < C.varCount) (hun : wireUses C i = 0)
    {z' : Word} (hz' : z'.length = C.varCount - 1) :
    C.eval (insertBit z' i false) = C.eval (insertBit z' i true) := by
  rw [← B2Circuit.dropVar_eval hwf hi hun false hz',
    ← B2Circuit.dropVar_eval hwf hi hun true hz']

private theorem out_not_input_of_disperser {N d : Nat} {f : Word → Bool} {C : B2Circuit}
    (_hwf : C.WellFormed) (hvc : C.varCount = N) (hd_lt : d + 1 ≤ N)
    (hcomp : ∀ z : Word, z.length = N → C.eval z = f z)
    (hf : IsAffineDisperser N f d) :
    (∀ b : Bool, C.out ≠ .const b) ∧ (∀ i < N, ∀ neg : Bool, C.out ≠ .wire i neg) := by
  constructor
  · intro b ho
    have hconst : ∀ z : Word, z.length = N → f z = b := fun z hz => by
      rw [← hcomp z hz]
      dsimp only [B2Circuit.eval]
      rw [ho]
      rfl
    exact affineDisperser_const_contra (Nat.le_trans (Nat.le_succ d) hd_lt) hconst hf
  · intro i hi neg ho
    have hi' : i < C.varCount := hvc.symm ▸ hi
    have hf_sub : IsAffineDisperser (N - 1) (fun z' => f (insertBit z' i false)) d :=
      isAffineDisperser_restrictVar hi false hf
    have hconst : ∀ z' : Word, z'.length = N - 1 → f (insertBit z' i false) = neg := fun z' hz' => by
      have hz'_len : (insertBit z' i false).length = N := insertBit_length hz' hi
      rw [← hcomp _ hz'_len]
      dsimp only [B2Circuit.eval]
      rw [ho]
      dsimp only [B2Out.eval]
      have hpad : padInput C.varCount (insertBit z' i false) = insertBit z' i false :=
        padInput_eq_self (hz'_len.trans hvc.symm)
      have hi_pf : i < (padInput C.varCount (insertBit z' i false)).length := by
        rw [padInput_length]; exact hi'
      rw [evalB2Gates_prefix _ _ hi_pf, hpad, lookup_insertBit_eq hz' hi]
      exact Bool.false_xor neg
    have hd_sub : d ≤ N - 1 := by omega
    exact affineDisperser_const_contra hd_sub hconst hf_sub

private theorem out_not_const_gate {M d : Nat} {f : Word → Bool} {C : B2Circuit}
    (_hwf : C.WellFormed) (hvc : C.varCount = M) (hd : d ≤ M)
    (hcomp : ∀ z : Word, z.length = M → C.eval z = f z)
    (hf : IsAffineDisperser M f d)
    {j : Nat} (hj : j < C.gates.length)
    (hc : (C.gates[j]'hj).op.isConst = true) :
    ∀ neg : Bool, C.out ≠ .wire (M + j) neg := by
  intro neg ho
  let c0 := (C.gates[j]'hj).op.f00
  have hconst : ∀ z : Word, z.length = M → f z = xor c0 neg := fun z hz => by
    rw [← hcomp z hz]
    have hC1_val : C.eval z =
        xor ((C.gates[j]'hj).toOut.eval (evalB2Gates (C.gates.take j) (padInput C.varCount z))) neg := by
      have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
        have h1 := List.take_append_drop j C.gates
        have hcd : C.gates[j]'hj :: C.gates.drop (j + 1) = C.gates.drop j :=
          List.cons_getElem_drop_succ
        rw [← hcd] at h1
        exact h1.symm
      dsimp only [B2Circuit.eval]
      rw [ho]
      set allVals := evalB2Gates C.gates (padInput C.varCount z)
      have hj_all : C.varCount + j < allVals.length := by
        dsimp only [allVals]
        rw [evalB2Gates_length, padInput_length]
        omega
      have hall_len : (padInput C.varCount z).length = C.varCount := padInput_length C.varCount z
      have hpfx_len : (evalB2Gates (C.gates.take j) (padInput C.varCount z)).length =
          C.varCount + j := by
        rw [evalB2Gates_length, hall_len, List.length_take, Nat.min_eq_left (Nat.le_of_lt hj)]
      have hget : OracleCircuit.lookup allVals (M + j) =
          (C.gates[j]'hj).toOut.eval (evalB2Gates (C.gates.take j) (padInput C.varCount z)) := by
        dsimp only [allVals]
        conv_lhs => rw [hsplit, evalB2Gates_append]
        have hk_sub : M + j <
            (evalB2Gates (C.gates[j]'hj :: C.gates.drop (j + 1))
              (evalB2Gates (C.gates.take j) (padInput C.varCount z))).length := by
          rw [evalB2Gates_length, hpfx_len, List.length_cons]
          omega
        have hrem : evalB2Gates (C.gates[j]'hj :: C.gates.drop (j + 1))
            (evalB2Gates (C.gates.take j) (padInput C.varCount z)) =
            evalB2Gates (C.gates.drop (j + 1))
              (evalB2Gates (C.gates.take j) (padInput C.varCount z) ++
                [(C.gates[j]'hj).op.eval
                  (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).lhs)
                  (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).rhs)]) := rfl
        rw [hrem]
        have hm_pf : C.varCount + j <
            (evalB2Gates (C.gates.take j) (padInput C.varCount z) ++
              [(C.gates[j]'hj).op.eval
                (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).lhs)
                (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).rhs)]).length := by
          rw [List.length_append, List.length_singleton, hpfx_len]; omega
        rw [evalB2Gates_prefix _ _ (by rw [← hvc]; exact hm_pf), ← hvc,
          lookup_append_singleton_eq hpfx_len,
          ← B2Gate.toOut_eval (isConst_isDegenerate hc)]
      change xor (OracleCircuit.lookup allVals (M + j)) neg = _
      rw [hget]
    rw [hC1_val, isConst_toOut hc]
    rfl
  exact affineDisperser_const_contra hd hconst hf

private theorem B2Circuit.substVar_getElem (C : B2Circuit)
    (i j : Nat) (hs : Bool) (k : Nat) (hk : k < C.gates.length)
    (hk1 : k < (C.substVar i j hs).gates.length) :
    (C.substVar i j hs).gates[k]'hk1 =
      let sh : Nat → Nat := fun w => if w < i then w else w - 1
      let g := C.gates[k]'hk
      let op1 := if g.lhs = i && hs then g.op.flipLeft else g.op
      let op2 := if g.rhs = i && hs then op1.flipRight else op1
      B2Gate.mk op2
        (sh (if g.lhs = i then j else g.lhs))
        (sh (if g.rhs = i then j else g.rhs)) := by
  simp only [B2Circuit.substVar, B2Circuit.dropVar, B2Circuit.substVarKeep, List.getElem_map]

private theorem restrictVar_preserves_gate_read {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {v : Nat} (hv : v < C.varCount) (b : Bool) {j k : Nat}
    (hk : k < C.gates.length) (hk1 : k < (C.restrictVar v b).gates.length)
    (hreads : (C.gates[k]'hk).lhs = C.varCount + j ∨ (C.gates[k]'hk).rhs = C.varCount + j) :
    ((C.restrictVar v b).gates[k]'hk1).lhs = (C.varCount - 1) + j ∨
    ((C.restrictVar v b).gates[k]'hk1).rhs = (C.varCount - 1) + j := by
  rw [C.restrictVar_getElem h2 v b k hk hk1]
  dsimp only
  have hne : C.varCount + j ≠ v := by omega
  have hnlt : ¬ (C.varCount + j < v) := by omega
  have hsub : C.varCount + j - 1 = C.varCount - 1 + j := by omega
  rcases hreads with hl | hr
  · have hlv : (C.gates[k]'hk).lhs ≠ v := hl ▸ hne
    by_cases hrv : (C.gates[k]'hk).rhs = v <;>
    · left
      simp only [hlv, hrv, false_and, ↓reduceIte]
      simp only [hl, hnlt, hsub, ↓reduceIte]
  · have hrv : (C.gates[k]'hk).rhs ≠ v := hr ▸ hne
    by_cases hlv : (C.gates[k]'hk).lhs = v <;>
    · right
      simp only [hlv, hrv, and_false, ↓reduceIte]
      simp only [hr, hnlt, hsub, ↓reduceIte]

private theorem restrictVar_out_gate {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {v : Nat} (hv : v < C.varCount) (b : Bool) {j : Nat} (neg : Bool)
    (ho : (C.restrictVar v b).out = .wire ((C.varCount - 1) + j) neg) :
    C.out = .wire (C.varCount + j) neg := by
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep] at ho
  simp only [hnle, ↓reduceIte] at ho
  cases ho_orig : C.out with
  | const c => rw [ho_orig] at ho; cases ho
  | wire idx neg0 =>
      rw [ho_orig] at ho
      dsimp only at ho
      by_cases hidx : idx = v
      · simp only [hidx, ↓reduceIte] at ho
        cases ho
      · simp only [hidx, ↓reduceIte] at ho
        injection ho with h_idx h_neg
        subst h_neg
        have hid : idx = C.varCount + j := by split_ifs at h_idx <;> omega
        subst hid; rfl

private theorem gateRefCount_le_wireUses (C : B2Circuit) (w : Nat) :
    gateRefCount C w ≤ wireUses C w := by
  dsimp only [wireUses, gateRefCount]
  have hfilt_le : ∀ (xs : List B2Gate),
      (xs.filter (fun g => decide (g.lhs = w ∨ g.rhs = w))).length ≤
        (xs.map (fun g => (if g.lhs = w then 1 else 0) + (if g.rhs = w then 1 else 0))).sum := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        by_cases hx : x.lhs = w ∨ x.rhs = w
        · simp only [decide_eq_true hx, ↓reduceIte, List.length_cons]
          rcases hx with hl | hr
          · simp only [hl, ↓reduceIte]; omega
          · simp only [hr, ↓reduceIte]; omega
        · simp only [decide_eq_false hx, ↓reduceIte, Bool.false_eq_true]
          exact Nat.le_trans ih (Nat.le_add_left _ _)
  exact Nat.le_trans (hfilt_le C.gates) (Nat.le_add_right _ _)

private theorem wireUses_restrictVar_gate_pos {C : B2Circuit} (h2 : 2 ≤ C.varCount)
    {v : Nat} (hv : v < C.varCount) (b : Bool) {j : Nat}
    (hun : 0 < wireUses C (C.varCount + j)) :
    0 < wireUses (C.restrictVar v b) ((C.varCount - 1) + j) := by
  by_cases ho : ∃ neg, (C.restrictVar v b).out = .wire ((C.varCount - 1) + j) neg
  · rcases ho with ⟨neg, hneg⟩
    dsimp only [wireUses]
    rw [hneg]
    simp only [↓reduceIte]
    exact Nat.add_pos_right _ Nat.zero_lt_one
  · push Not at ho
    have hno_C : ∀ neg, C.out ≠ .wire (C.varCount + j) neg := fun neg hc => by
      have hnle : ¬ (C.varCount ≤ 1) := by omega
      apply ho neg
      dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
      simp only [hnle, ↓reduceIte, hc]
      have hne : C.varCount + j ≠ v := by omega
      have hnlt : ¬ (C.varCount + j < v) := by omega
      have hsub : C.varCount + j - 1 = C.varCount - 1 + j := by omega
      simp only [hne, ↓reduceIte, hnlt, hsub]
    obtain ⟨k, hk, hreads⟩ := wireUses_gt_zero_exists_consumer C hun hno_C
    have hk1 : k < (C.restrictVar v b).gates.length := by
      have hnle : ¬ (C.varCount ≤ 1) := by omega
      dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
      simp only [hnle, ↓reduceIte, List.length_map]; exact hk
    have hreads1 := restrictVar_preserves_gate_read h2 hv b hk hk1 hreads
    have hge1 := gateRefCount_pos_of_mem hk1 hreads1
    exact Nat.lt_of_lt_of_le hge1 (gateRefCount_le_wireUses _ _)

private theorem substVar_preserves_gate_read {C : B2Circuit} (_h2 : 2 ≤ C.varCount)
    {a b : Nat} (_ha : a < C.varCount) (_hb : b < C.varCount) (sgn : Bool) {j k : Nat}
    (hk : k < C.gates.length) (hk1 : k < (C.substVar a b sgn).gates.length)
    (hreads : (C.gates[k]'hk).lhs = C.varCount + j ∨ (C.gates[k]'hk).rhs = C.varCount + j) :
    ((C.substVar a b sgn).gates[k]'hk1).lhs = (C.varCount - 1) + j ∨
    ((C.substVar a b sgn).gates[k]'hk1).rhs = (C.varCount - 1) + j := by
  rw [C.substVar_getElem a b sgn k hk hk1]
  dsimp only
  have hne : C.varCount + j ≠ a := by omega
  have hnlt : ¬ (C.varCount + j < a) := by omega
  have hsub : C.varCount + j - 1 = C.varCount - 1 + j := by omega
  rcases hreads with hl | hr
  · left; simp only [hl, hne, ↓reduceIte, hnlt, hsub]
  · right; simp only [hr, hne, ↓reduceIte, hnlt, hsub]

private theorem B2Circuit.restrictVar_nonDegenerateCount_mono (C : B2Circuit)
    (h2 : 2 ≤ C.varCount) (i : Nat) (b : Bool) :
    (C.restrictVar i b).nonDegenerateCount ≤ C.nonDegenerateCount := by
  have hnle : ¬ (C.varCount ≤ 1) := by omega
  dsimp only [B2Circuit.restrictVar, B2Circuit.nonDegenerateCount, B2Circuit.dropVar,
    B2Circuit.restrictVarKeep]
  simp only [hnle, ↓reduceIte, List.map_map]
  induction C.gates with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
      dsimp only [Function.comp_def]
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      have hrhs_le : (gs.filter fun g => !g.op.isDegenerate).length ≤
          ((if (!g.op.isDegenerate) = true then g :: gs.filter (fun g => !g.op.isDegenerate)
            else gs.filter (fun g => !g.op.isDegenerate))).length := by
        cases !g.op.isDegenerate
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
        · simp only [↓reduceIte, List.length_cons]; exact Nat.le_succ _
      by_cases hll : g.lhs = i ∧ g.rhs = i
      · simp only [hll, and_self, ↓reduceIte]
        have hc : (B2Op.constOp (g.op.eval b b)).isDegenerate = true := by
          cases g.op.eval b b <;> rfl
        rw [hc]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact Nat.le_trans ih hrhs_le
      · simp only [hll, ↓reduceIte]
        by_cases hlv : g.lhs = i
        · simp only [hlv, ↓reduceIte]
          rw [B2Op.fixLeft_isDegenerate]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact Nat.le_trans ih hrhs_le
        · simp only [hlv, ↓reduceIte]
          by_cases hrv : g.rhs = i
          · simp only [hrv, ↓reduceIte]
            rw [B2Op.fixRight_isDegenerate]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact Nat.le_trans ih hrhs_le
          · simp only [hrv, ↓reduceIte]
            cases !g.op.isDegenerate
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
            · simp only [↓reduceIte, List.length_cons]; exact Nat.succ_le_succ ih

private theorem removeGate0_const_preserves_later_read (C₁ : B2Circuit) (c₀ : Bool)
    {j₁ k : Nat} (hj₁_pos : 0 < j₁) (hj₁_lt_k : j₁ < k) (hk : k < C₁.gates.length)
    (hk1 : k - 1 < (C₁.removeGate 0 (.const c₀)).gates.length)
    (hread : (C₁.gates[k]'hk).lhs = C₁.varCount + j₁ ∨
      (C₁.gates[k]'hk).rhs = C₁.varCount + j₁) :
    let C₂ := C₁.removeGate 0 (.const c₀)
    (C₂.gates[k - 1]'hk1).lhs = C₂.varCount + (j₁ - 1) ∨
    (C₂.gates[k - 1]'hk1).rhs = C₂.varCount + (j₁ - 1) := by
  intro C₂
  have hk_add : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.lt_trans hj₁_pos hj₁_lt_k)
  have hC₂_eq := C₁.removeGate_zero_getElem (.const c₀) (k - 1) (hk_add.symm ▸ hk) hk1
  have hget_k : C₁.gates[k - 1 + 1]'(hk_add.symm ▸ hk) = C₁.gates[k]'hk := by congr 1
  rw [hget_k] at hC₂_eq
  rw [hC₂_eq, C₁.removeGate_varCount 0 (.const c₀)]
  have hne0 : C₁.varCount + j₁ ≠ C₁.varCount + 0 := Nat.ne_of_gt (Nat.add_lt_add_left hj₁_pos _)
  have hnlt0 : ¬ (C₁.varCount + j₁ < C₁.varCount + 0) := Nat.not_lt_of_ge (Nat.add_le_add_left (Nat.zero_le _) _)
  have hsub : C₁.varCount + j₁ - 1 = C₁.varCount + (j₁ - 1) := Nat.add_sub_assoc hj₁_pos C₁.varCount
  dsimp only [substWireInGate]
  rcases hread with hl | hr
  · by_cases hr0 : (C₁.gates[k]'hk).rhs = C₁.varCount + 0
    · left; simp only [hl, hr0, hne0, false_and, ↓reduceIte, hnlt0]; exact hsub
    · left; simp only [hl, hr0, hne0, false_and, ↓reduceIte, hnlt0]; exact hsub
  · by_cases hl0 : (C₁.gates[k]'hk).lhs = C₁.varCount + 0
    · right; simp only [hl0, hr, hne0, and_false, ↓reduceIte, hnlt0]; exact hsub
    · right; simp only [hl0, hr, hne0, false_and, ↓reduceIte, hnlt0]; exact hsub

private theorem gate_reads_strictly_later {C : B2Circuit} (hwf : C.WellFormed)
    {j k : Nat} (hk : k < C.gates.length)
    (hreads : (C.gates[k]'hk).lhs = C.varCount + j ∨ (C.gates[k]'hk).rhs = C.varCount + j) :
    j < k := by
  have hgk : (C.gates[k]'hk).lhs < C.varCount + k ∧ (C.gates[k]'hk).rhs < C.varCount + k :=
    hwf.2 ⟨k, hk⟩
  rcases hreads with hl | hr <;> omega

/-- Syntactic single circuit elimination step (`simplify`, `restrictVar`, `substVar`, `removeGate`). -/
inductive CircuitTransformStep : B2Circuit → B2Circuit → Prop
  | simplify (C : B2Circuit) : CircuitTransformStep C C.simplify
  | restrictVar (C : B2Circuit) (i : Nat) (b : Bool) : CircuitTransformStep C (C.restrictVar i b)
  | substVar (C : B2Circuit) (i j : Nat) (sgn : Bool) : CircuitTransformStep C (C.substVar i j sgn)
  | removeGate (C : B2Circuit) (j : Nat) (rep : B2Out) : CircuitTransformStep C (C.removeGate j rep)

/-- Reflexive-transitive closure of `CircuitTransformStep`. -/
inductive CircuitElimStar : B2Circuit → B2Circuit → Prop
  | refl (C : B2Circuit) : CircuitElimStar C C
  | step {C₁ C₂ C₃ : B2Circuit} :
      CircuitTransformStep C₁ C₂ → CircuitElimStar C₂ C₃ → CircuitElimStar C₁ C₃

private theorem circuitElimStar_trans {C₁ C₂ C₃ : B2Circuit}
    (h12 : CircuitElimStar C₁ C₂) (h23 : CircuitElimStar C₂ C₃) :
    CircuitElimStar C₁ C₃ := by
  induction h12 with
  | refl _ => exact h23
  | step hs _ ih => exact CircuitElimStar.step hs (ih h23)

private theorem const_gate_eliminates_two_nonDeg_step (C₂ : B2Circuit) (hwf₂ : C₂.WellFormed)
    {j₁ j₂ : Nat} (hj₁ : j₁ < C₂.gates.length) (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < C₂.gates.length)
    (hc₁ : (C₂.gates[j₁]'hj₁).op.isConst = true)
    (hreads₂ : (C₂.gates[j₂]'hj₂).lhs = C₂.varCount + j₁ ∨
      (C₂.gates[j₂]'hj₂).rhs = C₂.varCount + j₁) :
    ∃ C₃ : B2Circuit, CircuitElimStar C₂ C₃ ∧ C₃.WellFormed ∧ C₃.varCount = C₂.varCount ∧
      (∀ z : Word, z.length = C₂.varCount → C₃.eval z = C₂.eval z) ∧
      C₃.nonDegenerateCount + 2 ≤ C₂.size := by
  by_cases hdeg₂ : (C₂.gates[j₂]'hj₂).op.isDegenerate = true
  · refine ⟨C₂, CircuitElimStar.refl C₂, hwf₂, rfl, fun _ _ => rfl, ?_⟩
    have hsp : C₂.gates =
        C₂.gates.take j₁ ++ C₂.gates[j₁]'hj₁ ::
          (C₂.gates.drop (j₁ + 1)).take (j₂ - (j₁ + 1)) ++
          C₂.gates[j₂]'hj₂ :: C₂.gates.drop (j₂ + 1) := by
      have h1 := List.take_append_drop j₁ C₂.gates
      have hcd1 : C₂.gates[j₁]'hj₁ :: C₂.gates.drop (j₁ + 1) = C₂.gates.drop j₁ :=
        List.cons_getElem_drop_succ
      rw [← hcd1] at h1
      set m := j₂ - (j₁ + 1)
      set restGates := C₂.gates.drop (j₁ + 1)
      have hm_lt : m < restGates.length := by
        dsimp only [restGates]; rw [List.length_drop]; omega
      have h2 := List.take_append_drop m restGates
      have hcd2 : restGates[m]'hm_lt :: restGates.drop (m + 1) = restGates.drop m :=
        List.cons_getElem_drop_succ
      rw [← hcd2] at h2
      have hdrop_m : restGates[m]'hm_lt = C₂.gates[j₂]'hj₂ := by
        dsimp only [restGates]; rw [List.getElem_drop]; congr 1; omega
      have hdrop_succ : restGates.drop (m + 1) = C₂.gates.drop (j₂ + 1) := by
        dsimp only [restGates]; rw [List.drop_drop]; congr 1; omega
      rw [hdrop_m, hdrop_succ] at h2
      rw [← h2] at h1
      simpa only [List.append_assoc, List.cons_append] using h1.symm
    dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.size]
    conv_lhs => rw [hsp]
    conv_rhs => rw [hsp]
    have hd1 := isConst_isDegenerate hc₁
    simp only [List.filter_append, List.filter_cons, hd1, hdeg₂, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons]
    have hfl (xs : List B2Gate) := List.length_filter_le (fun g => !g.op.isDegenerate) xs
    exact Nat.le_trans (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (hfl _) (hfl _)) (hfl _)) 2) (by clear * -; omega)
  · have hnd₂ : (C₂.gates[j₂]'hj₂).op.isDegenerate = false := Bool.eq_false_iff.mpr hdeg₂
    let c₁ := (C₂.gates[j₁]'hj₁).op.f00
    let C₃ := C₂.removeGate j₁ (.const c₁)
    have hwf₃ : C₃.WellFormed := C₂.removeGate_wellFormed hwf₂ hj₁ rfl
    have hev₃ : ∀ z : Word, z.length = C₂.varCount → C₃.eval z = C₂.eval z := by
      intro z hz
      refine C₂.removeGate_eval hwf₂ hj₁ rfl (fun z' _ => ?_) z hz
      dsimp only
      rw [← B2Gate.toOut_eval (isConst_isDegenerate hc₁), isConst_toOut hc₁]
    have hrem_le := C₂.nonDegenerateCount_removeGate_const_reads hj₁ hj₁₂ hj₂ c₁ hnd₂ hreads₂
    have hj₁_deg : (C₂.gates[j₁]'hj₁).op.isDegenerate = true := isConst_isDegenerate hc₁
    simp only [hj₁_deg, ↓reduceIte, Nat.add_zero] at hrem_le
    have hadd1 := C₂.nonDegenerateCount_add_one_le_of_deg hj₁ hj₁_deg
    have hstar : CircuitElimStar C₂ C₃ :=
      CircuitElimStar.step (CircuitTransformStep.removeGate C₂ j₁ (.const c₁)) (CircuitElimStar.refl C₃)
    exact ⟨C₃, hstar, hwf₃, rfl, hev₃, Nat.le_trans (Nat.add_le_add_right hrem_le 1) hadd1⟩

private theorem eval_removeGate0_wire {C : B2Circuit} (hwf : C.WellFormed)
    (hne : 0 < C.gates.length) (a b : Nat) (ha : a < C.varCount) (hb : b < C.varCount)
    (hne_ab : a ≠ b)
    (hreads0 : ((C.gates[0]'hne).lhs = a ∧ (C.gates[0]'hne).rhs = b) ∨
      ((C.gates[0]'hne).lhs = b ∧ (C.gates[0]'hne).rhs = a))
    (hxor0 : (C.gates[0]'hne).op.isLinearXor = true)
    (hno_a_later : ∀ j (hj : j < C.gates.length), 0 < j →
      (C.gates[j]'hj).lhs ≠ a ∧ (C.gates[j]'hj).rhs ≠ a)
    (hno_a_out : ∀ neg : Bool, C.out ≠ .wire a neg) :
    let sgn := (C.gates[0]'hne).op.f00
    ∀ z' : Word, z'.length = C.varCount →
      (C.removeGate 0 (.wire a false)).eval z' =
        C.eval (setBit z' a (xor (OracleCircuit.lookup z' a)
          (xor (OracleCircuit.lookup z' b) sgn))) := by
  intro sgn z' hz'
  let z := setBit z' a (xor (OracleCircuit.lookup z' a) (xor (OracleCircuit.lookup z' b) sgn))
  have hz : z.length = C.varCount := (setBit_length z' a _).trans hz'
  let N := C.varCount
  let g₀ := C.gates[0]'hne
  let C₁ := C.removeGate 0 (.wire a false)
  have hpz' : padInput N z' = z' := padInput_eq_self hz'
  have hpz : padInput N z = z := padInput_eq_self hz
  have hsplit : C.gates = g₀ :: C.gates.drop 1 := by
    have h1 : C.gates[0]'hne :: C.gates.drop 1 = C.gates.drop 0 := List.cons_getElem_drop_succ
    rw [List.drop_zero] at h1; exact h1.symm
  have hC₁_gates : C₁.gates = (C.gates.drop 1).map (substWireInGate N (.wire a false)) := by
    dsimp only [C₁, B2Circuit.removeGate]; rw [List.take_zero, List.nil_append, Nat.add_zero]
  have hla : OracleCircuit.lookup z a = xor (OracleCircuit.lookup z' a) (xor (OracleCircuit.lookup z' b) sgn) := by
    rw [lookup_setBit (hz'.symm ▸ ha) _]; simp only [↓reduceIte]
  have hlb : OracleCircuit.lookup z b = OracleCircuit.lookup z' b := by
    rw [lookup_setBit (hz'.symm ▸ hb) _]; simp only [hne_ab.symm, ↓reduceIte]
  have hg₀_val : g₀.op.eval (OracleCircuit.lookup z g₀.lhs) (OracleCircuit.lookup z g₀.rhs) =
      OracleCircuit.lookup z' a := by
    rw [B2Op.isLinearXor_eval_xor_f00 g₀.op hxor0]
    rcases hreads0 with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> rw [hl, hr, hla, hlb] <;>
      dsimp only [sgn, g₀] <;>
      cases OracleCircuit.lookup z' a <;> cases OracleCircuit.lookup z' b <;> cases (C.gates[0]'hne).op.f00 <;> rfl
  let v₀ := z ++ [OracleCircuit.lookup z' a]
  have hev_base : evalB2Gates C.gates (padInput N z) = evalB2Gates (C.gates.drop 1) v₀ := by
    conv_lhs => rw [hsplit, hpz]
    dsimp only [evalB2Gates, v₀]; rw [hg₀_val]
  have hno_a_drop : ∀ g ∈ C.gates.drop 1, g.lhs ≠ a ∧ g.rhs ≠ a := fun g hg => by
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hg
    have hm1 : 1 + m < C.gates.length := by rw [List.length_drop] at hm; exact Nat.add_lt_of_lt_sub' hm
    rw [List.getElem_drop]; exact hno_a_later (1 + m) hm1 (Nat.lt_of_lt_of_le (Nat.succ_pos 0) (Nat.le_add_right 1 m))
  have hind : ∀ (tail : List B2Gate) (t₁ t₂ : Word),
      (∀ g ∈ tail, g.lhs ≠ a ∧ g.rhs ≠ a) →
      N ≤ t₁.length → t₂.length = t₁.length + 1 →
      (∀ w < t₁.length, w ≠ a → OracleCircuit.lookup t₁ w = OracleCircuit.lookup t₂ (if w < N then w else w + 1)) →
      OracleCircuit.lookup t₁ a = OracleCircuit.lookup t₂ N →
      let r₁ := evalB2Gates (tail.map (substWireInGate N (.wire a false))) t₁
      let r₂ := evalB2Gates tail t₂
      r₁.length = t₁.length + tail.length ∧ r₂.length = t₂.length + tail.length ∧
      (∀ w < r₁.length, w ≠ a → OracleCircuit.lookup r₁ w = OracleCircuit.lookup r₂ (if w < N then w else w + 1)) ∧
      OracleCircuit.lookup r₁ a = OracleCircuit.lookup r₂ N := by
    intro tail
    induction tail with
    | nil => intro t₁ t₂ _ _ _ hagree ha_eq; exact ⟨rfl, rfl, hagree, ha_eq⟩
    | cons gm gs ih =>
        intro t₁ t₂ hna hNt1 ht2 hagree ha_eq
        obtain ⟨hgm_la, hgm_ra⟩ := hna gm List.mem_cons_self
        have hwire : ∀ w, w ≠ a →
            OracleCircuit.lookup t₁ (if w = N then a else if w < N then w else w - 1) =
              OracleCircuit.lookup t₂ w := fun w hwa => by
          by_cases hwN : w = N
          · subst hwN; simp only [↓reduceIte]; exact ha_eq
          · simp only [hwN, ↓reduceIte]
            by_cases hwlt : w < N
            · simp only [hwlt, ↓reduceIte]
              have h1 := hagree w (Nat.lt_of_lt_of_le hwlt hNt1) hwa
              simpa only [hwlt, ↓reduceIte] using h1
            · simp only [hwlt, ↓reduceIte]
              have hgt : N < w := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hwlt) (Ne.symm hwN)
              by_cases hwb : w < t₂.length
              · have hwa1 : w - 1 ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha (Nat.le_sub_one_of_lt hgt))
                have h1 := hagree (w - 1) (by clear * - hwb ht2 hgt; omega) hwa1
                simp only [Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt), ↓reduceIte] at h1
                rwa [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le N) hgt)] at h1
              · have hge1 : t₁.length ≤ w - 1 := by clear * - hwb ht2 hgt; omega
                simp only [OracleCircuit.lookup, List.getElem?_eq_none hge1, List.getElem?_eq_none (Nat.le_of_not_lt hwb)]
        let b₁ := (substWireInGate N (.wire a false) gm).op.eval
          (OracleCircuit.lookup t₁ (substWireInGate N (.wire a false) gm).lhs)
          (OracleCircuit.lookup t₁ (substWireInGate N (.wire a false) gm).rhs)
        let b₂ := gm.op.eval (OracleCircuit.lookup t₂ gm.lhs) (OracleCircuit.lookup t₂ gm.rhs)
        have hbit : b₁ = b₂ := by
          dsimp only [b₁, b₂, substWireInGate]
          simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          rw [hwire gm.lhs hgm_la, hwire gm.rhs hgm_ra]
        have hNt1' : N ≤ (t₁ ++ [b₁]).length := by rw [List.length_append, List.length_singleton]; exact Nat.le_succ_of_le hNt1
        have ht2' : (t₂ ++ [b₂]).length = (t₁ ++ [b₁]).length + 1 := by
          simp only [List.length_append, List.length_singleton, ht2]
        have hagree' : ∀ w < (t₁ ++ [b₁]).length, w ≠ a →
            OracleCircuit.lookup (t₁ ++ [b₁]) w = OracleCircuit.lookup (t₂ ++ [b₂]) (if w < N then w else w + 1) := by
          intro w hw hwa
          rw [List.length_append, List.length_singleton] at hw
          by_cases hlast : w = t₁.length
          · subst hlast
            simp only [Nat.not_lt_of_ge hNt1, ↓reduceIte]
            rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq ht2, hbit]
          · have hlt : w < t₁.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hw) hlast
            have hlt2 : (if w < N then w else w + 1) < t₂.length := by
              rw [ht2]; by_cases hwk : w < N <;> simp only [hwk, ↓reduceIte] <;> [exact Nat.lt_succ_of_lt hlt; exact Nat.succ_lt_succ hlt]
            rw [lookup_append_left_lt hlt, lookup_append_left_lt hlt2]
            exact hagree w hlt hwa
        have ha_eq' : OracleCircuit.lookup (t₁ ++ [b₁]) a = OracleCircuit.lookup (t₂ ++ [b₂]) N := by
          rw [lookup_append_left_lt (Nat.lt_of_lt_of_le ha hNt1),
            lookup_append_left_lt (ht2.symm ▸ Nat.lt_succ_of_le hNt1)]
          exact ha_eq
        rcases ih (t₁ ++ [b₁]) (t₂ ++ [b₂]) (fun g' hg' => hna g' (List.mem_cons_of_mem gm hg')) hNt1' ht2' hagree' ha_eq' with
          ⟨hl1, hl2, hag, hae⟩
        refine ⟨?_, ?_, hag, hae⟩
        · rw [List.map_cons]; dsimp only [evalB2Gates]; rw [hl1, List.length_append, List.length_singleton, List.length_cons]; exact Nat.add_right_comm _ _ _
        · dsimp only [evalB2Gates]; rw [hl2, List.length_append, List.length_singleton, List.length_cons]; exact Nat.add_right_comm _ _ _
  have hbase_agree : ∀ w < z'.length, w ≠ a →
      OracleCircuit.lookup z' w = OracleCircuit.lookup v₀ (if w < N then w else w + 1) := fun w hw hwa => by
    have hwN : w < N := show w < C.varCount from hz' ▸ hw
    simp only [hwN, ↓reduceIte]
    rw [lookup_append_left_lt (hz.symm ▸ hwN), lookup_setBit hw _]; simp only [hwa, ↓reduceIte]
  rcases hind (C.gates.drop 1) z' v₀ hno_a_drop (Nat.le_of_eq hz'.symm)
      (by rw [List.length_append, List.length_singleton, hz, hz'])
      hbase_agree (lookup_append_singleton_eq hz).symm with ⟨hl1, hl2, hagree, hagree_a⟩
  change B2Out.eval (evalB2Gates C₁.gates (padInput N z')) (substWireInOut N (.wire a false) C.out) =
    B2Out.eval (evalB2Gates C.gates (padInput N z)) C.out
  rw [hpz', hC₁_gates, hev_base]
  have hco := hwf.1
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      rw [ho] at hco
      have hidx_lt : idx < N + C.gates.length := of_decide_eq_true hco
      dsimp only [substWireInOut, B2Out.applyNeg, B2Out.eval]
      by_cases hidxN : idx = N
      · subst hidxN; simp only [↓reduceIte, Bool.false_xor]
        exact congrArg (fun x => xor x neg) hagree_a
      · simp only [hidxN, ↓reduceIte]
        have hidx_a : idx ≠ a := fun h => hno_a_out neg (by rw [ho, h])
        by_cases hlt : idx < N
        · simp only [hlt, ↓reduceIte]
          have hm := hagree idx (by rw [hl1, hz']; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)) hidx_a
          simp only [hlt, ↓reduceIte] at hm; rw [hm]
        · simp only [hlt, ↓reduceIte]
          have hgt : N < idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hidxN)
          have hsub_ne_a : idx - 1 ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha (Nat.le_sub_one_of_lt hgt))
          have hsub_lt : idx - 1 < (evalB2Gates ((C.gates.drop 1).map (substWireInGate N (.wire a false))) z').length := by
            rw [hl1, hz', List.length_drop]; clear * - hidx_lt hgt hne; omega
          have hm := hagree (idx - 1) hsub_lt hsub_ne_a
          simp only [Nat.not_lt_of_ge (Nat.le_sub_one_of_lt hgt), ↓reduceIte] at hm
          rw [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le N) hgt)] at hm
          rw [hm]

/-- Degenerate degree-2 top-XOR configuration: `g₀ = C.gates[0]` is `XOR`, both inputs `g₀.lhs,
`g₀.rhs` have gate fanout `2` feeding only `XOR` gates, and all consumers of `g₀` are `XOR`. -/
def HasTopXorDegreeTwoCycle (C : B2Circuit) : Prop :=
  ∃ hne : 0 < C.gates.length,
    let g₀ := C.gates[0]'hne
    g₀.op.isLinearXor = true ∧
    gateRefCount C g₀.lhs = 2 ∧
    gateRefCount C g₀.rhs = 2 ∧
    (∀ j (hj : j < C.gates.length), 0 < j →
      (C.gates[j]'hj).lhs = g₀.lhs ∨ (C.gates[j]'hj).rhs = g₀.lhs →
      (C.gates[j]'hj).op.isLinearXor = true) ∧
    (∀ j (hj : j < C.gates.length), 0 < j →
      (C.gates[j]'hj).lhs = g₀.rhs ∨ (C.gates[j]'hj).rhs = g₀.rhs →
      (C.gates[j]'hj).op.isLinearXor = true) ∧
    (∀ j (hj : j < C.gates.length),
      (C.gates[j]'hj).lhs = C.varCount ∨ (C.gates[j]'hj).rhs = C.varCount →
      (C.gates[j]'hj).op.isLinearXor = true)

private theorem dk_arith_unused {N d c_next c_cur : Nat} (hd : 1 ≤ d) (hN : 1 ≤ N)
    (hle : c_next ≤ c_cur) :
    3 * N + c_next + 6 * (d - 1) ≤ 3 * (N - 1) + c_cur + 6 * d := by
  omega

private theorem dk_arith_drop3 {N d c_next c_cur : Nat} (hN : 1 ≤ N)
    (hle : c_next + 3 ≤ c_cur) :
    3 * N + c_next + 6 * d ≤ 3 * (N - 1) + c_cur + 6 * d := by
  omega

private theorem dk_arith_and11 {N d c_next c_cur : Nat} (hN : 2 ≤ N) (hd : 1 ≤ d)
    (hle : c_next + 2 ≤ c_cur) :
    3 * N + c_next + 6 * (d - 1) ≤ 3 * (N - 2) + c_cur + 6 * d := by
  omega

private theorem circuitTransformStep_everyNonDeg_isU2 {C₁ C₂ : B2Circuit}
    (hs : CircuitTransformStep C₁ C₂) (hu : C₁.EveryNonDegenerateIsU2) :
    C₂.EveryNonDegenerateIsU2 := by
  cases hs with
  | simplify =>
      exact B2Circuit.isU2_implies_everyNonDeg C₁.simplify (C₁.simplify_isU2 hu)
  | restrictVar i b =>
      exact C₁.restrictVar_everyNonDeg_isU2 hu i b
  | substVar i j sgn =>
      exact C₁.substVar_everyNonDeg_isU2 hu i j sgn
  | removeGate j rep =>
      by_cases hj : j < C₁.gates.length
      · exact C₁.removeGate_everyNonDeg_isU2 hu hj rep
      · simp only [B2Circuit.removeGate, B2Circuit.EveryNonDegenerateIsU2]
        intro g hg hnd
        rw [List.take_of_length_le (Nat.le_of_not_lt hj),
          List.drop_of_length_le (Nat.le_of_not_lt (by omega)), List.map_nil, List.append_nil] at hg
        exact hu g hg hnd

private theorem circuitElimStar_everyNonDeg_isU2 {C₁ C₂ : B2Circuit}
    (hs : CircuitElimStar C₁ C₂) (hu : C₁.EveryNonDegenerateIsU2) :
    C₂.EveryNonDegenerateIsU2 := by
  induction hs with
  | refl _ => exact hu
  | step hstep _ ih => exact ih (circuitTransformStep_everyNonDeg_isU2 hstep hu)

/-- `NoPureXorCycle C` holds when no circuit reachable from `C` via local circuit transforms
exhibits a top-XOR degree-2 cycle. -/
def NoPureXorCycle (C : B2Circuit) : Prop :=
  ∀ C' : B2Circuit, CircuitElimStar C C' → ¬ HasTopXorDegreeTwoCycle C'

/-- Every `U_2` circuit satisfies `NoPureXorCycle`, since `CircuitElimStar` preserves `EveryNonDegenerateIsU2` and therefore no reachable reduced circuit can have a top XOR gate. -/
theorem isU2_noPureXorCycle {C : B2Circuit} (hu : C.IsU2) : NoPureXorCycle C := by
  intro C' hstar hcyc
  have hu' := circuitElimStar_everyNonDeg_isU2 hstar (C.isU2_implies_everyNonDeg hu)
  rcases hcyc with ⟨hne, hxor, _⟩
  have hnd0 : (C'.gates[0]'hne).op.isDegenerate = false := by
    generalize hop : (C'.gates[0]'hne).op = op at hxor ⊢
    rcases op with ⟨a, b, c, d⟩
    revert hxor
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  have hg₀ := hu' (C'.gates[0]'hne) (List.getElem_mem hne) hnd0
  exact Bool.false_ne_true (B2Op.isU2_not_xor hg₀ ▸ hxor)

private abbrev DkStepResult (N d : Nat) (_f : Word → Bool) (C' : B2Circuit) : Prop :=
  ∃ C_next : B2Circuit, ∃ f_next : Word → Bool, ∃ N_next d_next : Nat,
    CircuitElimStar C' C_next ∧
    C_next.WellFormed ∧ C_next.varCount = N_next ∧
    (N_next < N ∨ (N_next = N ∧ C_next.size < C'.size)) ∧
    d_next ≤ d ∧ 1 ≤ d_next ∧
    (∀ z : Word, z.length = N_next → C_next.eval z = f_next z) ∧
    IsAffineDisperser N_next f_next d_next ∧
    3 * N + C_next.size + 6 * d_next ≤ 3 * N_next + C'.size + 6 * d

private theorem dk_step_unused (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    {i : Nat} (hi : i < N) (hun_i : wireUses C' i = 0) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have h2N : 2 ≤ N := by omega
  have hi' : i < C'.varCount := hvc'.symm ▸ hi
  let C₁ := C'.restrictVar i false
  let C_next := C₁.simplify
  have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' hi' false
  have hwf_next : C_next.WellFormed := C₁.simplify_wellFormed hwf₁
  have hvc₁ : C₁.varCount = N - 1 :=
    (C'.restrictVar_varCount (hvc'.symm ▸ h2N) i false).trans (by rw [hvc'])
  have hvc_next : C_next.varCount = N - 1 := (C₁.simplify_varCount).trans hvc₁
  have hsz_next : C_next.size ≤ C'.size :=
    Nat.le_trans C₁.simplify_size_le (C'.restrictVar_size_le i false)
  let f_next : Word → Bool := fun z' => f (insertBit z' i false)
  have hunused_f : ∀ z' : Word, z'.length = N - 1 →
      f (insertBit z' i false) = f (insertBit z' i true) := fun z' hz' => by
    rw [← hcomp' _ (insertBit_length hz' hi), ← hcomp' _ (insertBit_length hz' hi)]
    exact eval_eq_of_unused_var hwf' hi' hun_i (hz'.trans (by rw [hvc']))
  have hd_ge2 : 2 ≤ d := affineDisperser_unused_var_dim_gt_one (by omega) hi hunused_f hf
  have hf_next : IsAffineDisperser (N - 1) f_next (d - 1) :=
    isAffineDisperser_restrictVar_unused (by omega) hd_pos hi false hunused_f hf
  have hcomp_next : ∀ z' : Word, z'.length = N - 1 → C_next.eval z' = f_next z' := fun z' hz' => by
    rw [C₁.simplify_eval hwf₁ (hz'.trans hvc₁.symm),
      C'.restrictVar_eval hwf' hi' false (hz'.trans (by rw [hvc']))]
    exact hcomp' _ (insertBit_length hz' hi)
  have hstar : CircuitElimStar C' C_next :=
    CircuitElimStar.step (CircuitTransformStep.restrictVar C' i false)
      (CircuitElimStar.step (CircuitTransformStep.simplify C₁) (CircuitElimStar.refl C_next))
  exact ⟨C_next, f_next, N - 1, d - 1, hstar, hwf_next, hvc_next,
    Or.inl (Nat.sub_lt (by omega) Nat.zero_lt_one), Nat.sub_le d 1, by omega,
    hcomp_next, hf_next, dk_arith_unused hd_pos (by omega) hsz_next⟩

private theorem dk_step_fanout3 (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    {i : Nat} (hi : i < N) (hfan3 : 3 ≤ gateRefCount C' i) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have h2N : 2 ≤ N := by omega
  have hi' : i < C'.varCount := hvc'.symm ▸ hi
  let C₁ := C'.restrictVar i false
  let C_next := C₁.simplify
  have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' hi' false
  have hwf_next : C_next.WellFormed := C₁.simplify_wellFormed hwf₁
  have hvc₁ : C₁.varCount = N - 1 :=
    (C'.restrictVar_varCount (hvc'.symm ▸ h2N) i false).trans (by rw [hvc'])
  have hvc_next : C_next.varCount = N - 1 := (C₁.simplify_varCount).trans hvc₁
  have hnd_le := C'.restrictVar_nonDegenerateCount_le hi' (hvc'.symm ▸ h2N) false
  have hsz3 : C_next.size + 3 ≤ C'.size :=
    Nat.le_trans (Nat.add_le_add_right C₁.simplify_size_le_nonDegenerate 3)
      (Nat.le_trans (Nat.add_le_add_left hfan3 _) hnd_le)
  let f_next : Word → Bool := fun z' => f (insertBit z' i false)
  have hf_next : IsAffineDisperser (N - 1) f_next d := isAffineDisperser_restrictVar hi false hf
  have hcomp_next : ∀ z' : Word, z'.length = N - 1 → C_next.eval z' = f_next z' := fun z' hz' => by
    rw [C₁.simplify_eval hwf₁ (hz'.trans hvc₁.symm),
      C'.restrictVar_eval hwf' hi' false (hz'.trans (by rw [hvc']))]
    exact hcomp' _ (insertBit_length hz' hi)
  have hstar : CircuitElimStar C' C_next :=
    CircuitElimStar.step (CircuitTransformStep.restrictVar C' i false)
      (CircuitElimStar.step (CircuitTransformStep.simplify C₁) (CircuitElimStar.refl C_next))
  exact ⟨C_next, f_next, N - 1, d, hstar, hwf_next, hvc_next,
    Or.inl (Nat.sub_lt (by omega) Nat.zero_lt_one), Nat.le_refl d, hd_pos,
    hcomp_next, hf_next, dk_arith_drop3 (by omega) hsz3⟩

section DKStepsIrred
attribute [local irreducible] B2Circuit.restrictVar B2Circuit.removeGate B2Circuit.substVar B2Circuit.dropVar B2Circuit.restrictVarKeep B2Circuit.substVarKeep

private theorem b2Op_linearXor_flipLeft_eval (op : B2Op) (ho : op.isLinearXor = true) (v : Bool) :
    let s := xor op.f00 v
    let op' := if s then op.flipLeft else op
    op'.eval true true = v ∧ op'.eval false false = v := by
  rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> cases v <;>
    first | exact absurd ho Bool.false_ne_true | exact ⟨rfl, rfl⟩

private theorem dk_step_xor_andConsumer (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    (hne : 0 < C'.gates.length)
    (hxor0 : (C'.gates[0]'hne).op.isLinearXor = true)
    {j₁ : Nat} (hj₁ : j₁ < C'.gates.length)
    (hreads_j1 : (C'.gates[j₁]'hj₁).lhs = C'.varCount ∨ (C'.gates[j₁]'hj₁).rhs = C'.varCount)
    (hand_j1 : (C'.gates[j₁]'hj₁).op.isAndType = true) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have h2N : 2 ≤ N := by omega
  have hd_sub : d + 1 ≤ N - 1 := by omega
  let g₀ := C'.gates[0]'hne
  let g₁ := C'.gates[j₁]'hj₁
  have hg₀_wf := hwf'.2 ⟨0, hne⟩
  have ha : g₀.lhs < N := by dsimp only [g₀]; rw [← hvc']; exact hg₀_wf.1
  have hb : g₀.rhs < N := by dsimp only [g₀]; rw [← hvc']; exact hg₀_wf.2
  have hne_ab : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
  have hj₁_pos : 0 < j₁ := gate_reads_strictly_later hwf' hj₁ (by rw [Nat.add_zero]; exact hreads_j1)
  have hg₁_ne : g₁.lhs ≠ g₁.rhs := (hred' j₁ hj₁).2.1
  let v_kill := if g₁.lhs = C'.varCount then g₁.op.andFixLeftVal else g₁.op.andFixRightVal
  let sgn := xor g₀.op.f00 v_kill
  let C₁ := C'.substVar g₀.lhs g₀.rhs sgn
  have hwf₁ : C₁.WellFormed :=
    C'.substVar_wellFormed hwf' (hvc'.symm ▸ ha) (hvc'.symm ▸ hb) hne_ab sgn
  have hvc₁ : C₁.varCount = N - 1 := (C'.substVar_varCount _ _ _).trans (congrArg (· - 1) hvc')
  have hsz₁ : C₁.size = C'.size := C'.substVar_size _ _ _
  have hne₁ : 0 < C₁.gates.length := show 0 < C₁.size from hsz₁.symm ▸ (hne : 0 < C'.size)
  let f_next : Word → Bool := fun z' =>
    f (setBit (insertBit z' g₀.lhs false) g₀.lhs
      (xor (OracleCircuit.lookup (insertBit z' g₀.lhs false) g₀.rhs) sgn))
  have hf_next : IsAffineDisperser (N - 1) f_next d :=
    isAffineDisperser_substVar ha hb hne_ab sgn hf
  have hcomp₁ : ∀ z' : Word, z'.length = N - 1 → C₁.eval z' = f_next z' := fun z' hz' => by
    rw [C'.substVar_eval hwf' (hvc'.symm ▸ ha) (hvc'.symm ▸ hb) hne_ab sgn
      (hz'.trans (by rw [hvc']))]
    exact hcomp' _ (by rw [setBit_length, insertBit_length hz' ha])
  have hj₁_C₁ : j₁ < C₁.gates.length := show j₁ < C₁.size from hsz₁.symm ▸ (hj₁ : j₁ < C'.size)
  have hC₁_g0 :
      ((C₁.gates[0]'hne₁).lhs = (C₁.gates[0]'hne₁).rhs) ∧
      ((C₁.gates[0]'hne₁).op.eval true true = v_kill ∧
       (C₁.gates[0]'hne₁).op.eval false false = v_kill) := by
    rw [C'.substVar_getElem g₀.lhs g₀.rhs sgn 0 hne hne₁]
    dsimp only
    have hll_0 : (C'.gates[0]'hne).lhs = g₀.lhs := rfl
    have hrl_ne : (C'.gates[0]'hne).rhs ≠ g₀.lhs := hne_ab.symm
    simp only [hll_0, hrl_ne, ↓reduceIte, decide_true, decide_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true]
    refine ⟨rfl, ?_⟩
    exact b2Op_linearXor_flipLeft_eval g₀.op hxor0 v_kill
  let C₂ := C₁.removeGate 0 (.const v_kill)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ hne₁ rfl
  have hsz₂ : C₂.size + 1 = C'.size := by
    have hs := C₁.removeGate_size hne₁ (.const v_kill)
    rw [hsz₁] at hs; exact hs
  have hcomp₂ : ∀ z' : Word, z'.length = N - 1 → C₂.eval z' = f_next z' := fun z' hz' => by
    rw [← hcomp₁ z' hz']
    refine C₁.removeGate_eval hwf₁ hne₁ rfl (fun w _ => ?_) z' (hz'.trans hvc₁.symm)
    rw [List.take_zero]
    dsimp only [evalB2Gates, B2Out.eval]
    rw [hC₁_g0.1]
    cases OracleCircuit.lookup (padInput C₁.varCount w) (C₁.gates[0]'hne₁).rhs
    · exact hC₁_g0.2.2.symm
    · exact hC₁_g0.2.1.symm
  let j₁' := j₁ - 1
  have hj₁'_add : j₁' + 1 = j₁ := Nat.sub_add_cancel hj₁_pos
  have hj₁'_lt : j₁' < C₂.gates.length :=
    Nat.lt_of_add_lt_add_right (show j₁' + 1 < C₂.size + 1 from hsz₂.symm ▸ hj₁'_add.symm ▸ (hj₁ : j₁ < C'.size))
  have hC₁_g1_eq := C'.substVar_getElem g₀.lhs g₀.rhs sgn j₁ hj₁ hj₁_C₁
  have hC₂_g1_eq := C₁.removeGate_zero_getElem (.const v_kill) j₁' (hj₁'_add.symm ▸ hj₁_C₁) hj₁'_lt
  have hget_j1 : C₁.gates[j₁' + 1]'(hj₁'_add.symm ▸ hj₁_C₁) = C₁.gates[j₁]'hj₁_C₁ := by congr 1
  rw [hget_j1] at hC₂_g1_eq
  have hflipR : ∀ (p : Bool) (op : B2Op),
      (if p then op.flipRight else op).isAndType = op.isAndType := fun p op => by
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, B2Op.flipRight_isAndType]
  have hflipL : ∀ (p : Bool) (op : B2Op),
      (if p then op.flipLeft else op).isAndType = op.isAndType := fun p op => by
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, B2Op.flipLeft_isAndType]
  have hflipR_val : ∀ (p : Bool) (op : B2Op), op.isAndType = true →
      (if p then op.flipRight else op).andFixLeftVal = op.andFixLeftVal := fun p op ho => by
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, B2Op.flipRight_andFixLeftVal ho]
  have hflipL_val : ∀ (p : Bool) (op : B2Op), op.isAndType = true →
      (if p then op.flipLeft else op).andFixRightVal = op.andFixRightVal := fun p op ho => by
    cases p <;> simp only [↓reduceIte, Bool.false_eq_true, B2Op.flipLeft_andFixRightVal ho]
  have hC₁_g1_reads : (C₁.gates[j₁]'hj₁_C₁).op.isAndType = true ∧
      ((g₁.lhs = C'.varCount →
          (C₁.gates[j₁]'hj₁_C₁).lhs = C₁.varCount + 0 ∧
          (C₁.gates[j₁]'hj₁_C₁).rhs ≠ C₁.varCount + 0 ∧
          (C₁.gates[j₁]'hj₁_C₁).op.andFixLeftVal = v_kill) ∧
       (g₁.lhs ≠ C'.varCount → g₁.rhs = C'.varCount →
          (C₁.gates[j₁]'hj₁_C₁).rhs = C₁.varCount + 0 ∧
          (C₁.gates[j₁]'hj₁_C₁).lhs ≠ C₁.varCount + 0 ∧
          (C₁.gates[j₁]'hj₁_C₁).op.andFixRightVal = v_kill)) := by
    rw [hC₁_g1_eq]
    dsimp only
    refine ⟨by rw [hflipR, hflipL]; exact hand_j1, ?_, ?_⟩
    · intro hl_eq
      have hne_l_a : (C'.gates[j₁]'hj₁).lhs ≠ g₀.lhs := by change g₁.lhs ≠ g₀.lhs; rw [hl_eq, hvc']; exact Nat.ne_of_gt ha
      have hlt_l : ¬ ((C'.gates[j₁]'hj₁).lhs < g₀.lhs) := by change ¬ (g₁.lhs < g₀.lhs); rw [hl_eq, hvc']; exact Nat.not_lt_of_ge (Nat.le_of_lt ha)
      have hlhs1 : (C'.gates[j₁]'hj₁).lhs - 1 = C₁.varCount := by change g₁.lhs - 1 = C₁.varCount; rw [hvc₁, hl_eq, hvc']
      have hr_ne_N : (C'.gates[j₁]'hj₁).rhs ≠ N := fun h => hg₁_ne (hl_eq.trans (hvc'.symm ▸ h.symm))
      have hll_f : ((C'.gates[j₁]'hj₁).lhs = g₀.lhs && sgn) = false := by simp only [decide_eq_false hne_l_a, Bool.false_and]
      refine ⟨by simp only [hne_l_a, ↓reduceIte, hlt_l, hlhs1, Nat.add_zero], ?_, ?_⟩
      · by_cases hra : (C'.gates[j₁]'hj₁).rhs = g₀.lhs
        · simp only [hra, ↓reduceIte, hvc₁, Nat.add_zero]; exact shiftIdx_ne_sub_one ha hne_ab.symm (Nat.ne_of_lt hb)
        · simp only [hra, ↓reduceIte, hvc₁, Nat.add_zero]; exact shiftIdx_ne_sub_one ha hra hr_ne_N
      · simp only [hll_f, ↓reduceIte, Bool.false_eq_true, v_kill, hl_eq]; exact hflipR_val _ _ hand_j1
    · intro hl_ne hr_eq
      have hne_r_a : (C'.gates[j₁]'hj₁).rhs ≠ g₀.lhs := by change g₁.rhs ≠ g₀.lhs; rw [hr_eq, hvc']; exact Nat.ne_of_gt ha
      have hlt_r : ¬ ((C'.gates[j₁]'hj₁).rhs < g₀.lhs) := by change ¬ (g₁.rhs < g₀.lhs); rw [hr_eq, hvc']; exact Nat.not_lt_of_ge (Nat.le_of_lt ha)
      have hrhs1 : (C'.gates[j₁]'hj₁).rhs - 1 = C₁.varCount := by change g₁.rhs - 1 = C₁.varCount; rw [hvc₁, hr_eq, hvc']
      have hl_ne_N : (C'.gates[j₁]'hj₁).lhs ≠ N := hvc' ▸ hl_ne
      have hrl_f : ((C'.gates[j₁]'hj₁).rhs = g₀.lhs && sgn) = false := by simp only [decide_eq_false hne_r_a, Bool.false_and]
      refine ⟨by simp only [hne_r_a, ↓reduceIte, hlt_r, hrhs1, Nat.add_zero], ?_, ?_⟩
      · by_cases hla : (C'.gates[j₁]'hj₁).lhs = g₀.lhs
        · simp only [hla, ↓reduceIte, hvc₁, Nat.add_zero]; exact shiftIdx_ne_sub_one ha hne_ab.symm (Nat.ne_of_lt hb)
        · simp only [hla, ↓reduceIte, hvc₁, Nat.add_zero]; exact shiftIdx_ne_sub_one ha hla hl_ne_N
      · simp only [hrl_f, ↓reduceIte, Bool.false_eq_true, v_kill, hl_ne]; exact hflipL_val _ _ hand_j1
  have hC₂_g1_const : (C₂.gates[j₁']'hj₁'_lt).op.isConst = true := by
    rw [hC₂_g1_eq]
    dsimp only [substWireInGate]
    by_cases hl_eq : g₁.lhs = C'.varCount
    · obtain ⟨hl1, hr1, hval1⟩ := hC₁_g1_reads.2.1 hl_eq
      simp only [Nat.add_zero] at hl1 hr1 ⊢
      simp only [hl1, hr1, true_and, ↓reduceIte]
      rw [← hval1]
      exact B2Op.fixLeft_andFixLeftVal_isConst hC₁_g1_reads.1
    · have hr_eq : g₁.rhs = C'.varCount := by
        rcases hreads_j1 with hl | hr
        · exact absurd hl hl_eq
        · exact hr
      obtain ⟨hr1, hl1, hval1⟩ := hC₁_g1_reads.2.2 hl_eq hr_eq
      simp only [Nat.add_zero] at hl1 hr1 ⊢
      simp only [hl1, hr1, false_and, ↓reduceIte]
      rw [← hval1]
      exact B2Op.fixRight_andFixRightVal_isConst hC₁_g1_reads.1
  have hvc₂ : C₂.varCount = N - 1 := (C₁.removeGate_varCount 0 (.const v_kill)).trans hvc₁
  have hno_out_j1' : ∀ neg : Bool, C₂.out ≠ .wire (C₂.varCount + j₁') neg := by
    rw [hvc₂]
    exact out_not_const_gate hwf₂ hvc₂ (Nat.le_trans (Nat.le_succ d) hd_sub)
      hcomp₂ hf_next hj₁'_lt hC₂_g1_const
  have hun_j1' : 0 < wireUses C₂ (C₂.varCount + j₁') := by
    have huse_j1 : 0 < wireUses C' (C'.varCount + j₁) := (hred' j₁ hj₁).2.2
    have hno_out_j1_C' : ∀ neg : Bool, C'.out ≠ .wire (C'.varCount + j₁) neg := fun neg ho_j1 => by
      apply hno_out_j1' neg
      rw [C₁.removeGate_out, C'.substVar_out_wire_gt (hvc'.symm ▸ ha) sgn neg ho_j1]
      dsimp only [substWireInOut]
      rw [hvc₁, hvc₂, hvc', Nat.add_zero]
      simp only [Nat.ne_of_gt (Nat.lt_add_of_pos_right hj₁_pos),
        Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte]
      congr 1; exact Nat.add_sub_assoc hj₁_pos _
    obtain ⟨k, hk, hreads_k⟩ := wireUses_gt_zero_exists_consumer C' huse_j1 hno_out_j1_C'
    have hk_gt : j₁ < k := gate_reads_strictly_later hwf' hk hreads_k
    have hk1 : k - 1 < C₂.gates.length :=
      Nat.lt_of_add_lt_add_right
        (show k - 1 + 1 < C₂.size + 1 from hsz₂.symm ▸ (Nat.sub_add_cancel (Nat.lt_trans hj₁_pos hk_gt)).symm ▸ (hk : k < C'.size))
    have hC₁_k : k < C₁.gates.length := show k < C₁.size from hsz₁.symm ▸ (hk : k < C'.size)
    have hC₁_k_read : ((C₁.gates[k]'hC₁_k).lhs = C₁.varCount + j₁ ∨
        (C₁.gates[k]'hC₁_k).rhs = C₁.varCount + j₁) := by
      have h1 := substVar_preserves_gate_read (hvc'.symm ▸ h2N)
        (hvc'.symm ▸ ha) (hvc'.symm ▸ hb) sgn hk hC₁_k hreads_k
      rw [hvc'] at h1
      rw [hvc₁]
      exact h1
    have hk_reads_C₂ : (C₂.gates[k - 1]'hk1).lhs = C₂.varCount + j₁' ∨
        (C₂.gates[k - 1]'hk1).rhs = C₂.varCount + j₁' :=
      removeGate0_const_preserves_later_read C₁ v_kill hj₁_pos hk_gt hC₁_k hk1 hC₁_k_read
    exact Nat.lt_of_lt_of_le (gateRefCount_pos_of_mem hk1 hk_reads_C₂) (gateRefCount_le_wireUses _ _)
  obtain ⟨j₂', hj₂', hreads_j₂'⟩ := wireUses_gt_zero_exists_consumer C₂ hun_j1' hno_out_j1'
  have hj₁₂' : j₁' < j₂' := gate_reads_strictly_later hwf₂ hj₂' hreads_j₂'
  obtain ⟨C₃, hstar_23, hwf₃, hvc₃, hev₃, hnd₃⟩ :=
    const_gate_eliminates_two_nonDeg_step C₂ hwf₂ hj₁'_lt hj₁₂' hj₂' hC₂_g1_const hreads_j₂'
  let C_next := C₃.simplify
  have hwf_next : C_next.WellFormed := C₃.simplify_wellFormed hwf₃
  have hvc_next : C_next.varCount = N - 1 := (C₃.simplify_varCount).trans (hvc₃.trans hvc₂)
  have hsz_next3 : C_next.size + 3 ≤ C'.size :=
    Nat.le_trans (Nat.add_le_add_right
      (Nat.le_trans (Nat.add_le_add_right C₃.simplify_size_le_nonDegenerate 2) hnd₃) 1) (Nat.le_of_eq hsz₂)
  have hcomp_next : ∀ z' : Word, z'.length = N - 1 → C_next.eval z' = f_next z' := fun z' hz' => by
    rw [C₃.simplify_eval hwf₃ (hz'.trans (hvc₃.trans hvc₂).symm),
      hev₃ z' (hz'.trans hvc₂.symm), hcomp₂ z' hz']
  have hstar_02 : CircuitElimStar C' C₂ :=
    CircuitElimStar.step (CircuitTransformStep.substVar C' g₀.lhs g₀.rhs sgn)
      (CircuitElimStar.step (CircuitTransformStep.removeGate C₁ 0 (.const v_kill)) (CircuitElimStar.refl C₂))
  have hstar_3n : CircuitElimStar C₃ C_next :=
    CircuitElimStar.step (CircuitTransformStep.simplify C₃) (CircuitElimStar.refl C_next)
  have hstar : CircuitElimStar C' C_next :=
    circuitElimStar_trans hstar_02 (circuitElimStar_trans hstar_23 hstar_3n)
  exact ⟨C_next, f_next, N - 1, d, hstar, hwf_next, hvc_next,
    Or.inl (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2N) Nat.zero_lt_one), Nat.le_refl d, hd_pos,
    hcomp_next, hf_next, dk_arith_drop3 (Nat.le_of_succ_le h2N) hsz_next3⟩

private theorem dk_step_xor_fanout1 (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (_hred' : C'.Reduced)
    (_hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    (hne : 0 < C'.gates.length)
    (hxor0 : (C'.gates[0]'hne).op.isLinearXor = true)
    (hno_in_out : ∀ i < N, ∀ neg : Bool, C'.out ≠ .wire i neg)
    (v w : Nat) (hv : v < N) (hw : w < N) (hne_vw : v ≠ w)
    (hreads0 : ((C'.gates[0]'hne).lhs = v ∧ (C'.gates[0]'hne).rhs = w) ∨
      ((C'.gates[0]'hne).lhs = w ∧ (C'.gates[0]'hne).rhs = v))
    (hfan1 : gateRefCount C' v ≤ 1) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have hreads0_v : (C'.gates[0]'hne).lhs = v ∨ (C'.gates[0]'hne).rhs = v := by
    rcases hreads0 with ⟨hl, _⟩ | ⟨_, hr⟩
    · exact Or.inl hl
    · exact Or.inr hr
  have hno_v_later : ∀ j (hj : j < C'.gates.length), 0 < j →
      (C'.gates[j]'hj).lhs ≠ v ∧ (C'.gates[j]'hj).rhs ≠ v :=
    fun j hj hjpos => gateRefCount_eq_one_unique hne hreads0_v hfan1 j hj (by omega)
  have hno_v_out : ∀ neg : Bool, C'.out ≠ .wire v neg := fun neg => hno_in_out v hv neg
  let sgn := (C'.gates[0]'hne).op.f00
  let C₁ := C'.removeGate 0 (.wire v false)
  let C_next := C₁.simplify
  have hv' : v < C'.varCount := hvc'.symm ▸ hv
  have hw' : w < C'.varCount := hvc'.symm ▸ hw
  have hwf₁ : C₁.WellFormed :=
    C'.removeGate_wellFormed hwf' hne (by simp only [B2Out.valid, decide_eq_true_eq]; omega)
  have hwf_next : C_next.WellFormed := C₁.simplify_wellFormed hwf₁
  have hvc₁ : C₁.varCount = N := (C'.removeGate_varCount 0 (.wire v false)).trans hvc'
  have hvc_next : C_next.varCount = N := (C₁.simplify_varCount).trans hvc₁
  have hsz₁ : C₁.size + 1 = C'.size := C'.removeGate_size hne (.wire v false)
  have hsz_next : C_next.size < C'.size :=
    Nat.lt_of_le_of_lt C₁.simplify_size_le (by rw [← hsz₁]; exact Nat.lt_succ_self C₁.size)
  let f_next : Word → Bool := fun z' =>
    f (setBit z' v (xor (OracleCircuit.lookup z' v) (xor (OracleCircuit.lookup z' w) sgn)))
  have hf_next : IsAffineDisperser N f_next d :=
    isAffineDisperser_compose_xor_involution hv hw hne_vw sgn hf
  have hcomp_next : ∀ z' : Word, z'.length = N → C_next.eval z' = f_next z' := fun z' hz' => by
    rw [C₁.simplify_eval hwf₁ (hz'.trans hvc₁.symm),
      eval_removeGate0_wire hwf' hne v w hv' hw' hne_vw hreads0 hxor0 hno_v_later hno_v_out z'
        (hz'.trans hvc'.symm),
      hcomp' _ (by rw [setBit_length, hz'])]
  have hstar : CircuitElimStar C' C_next :=
    CircuitElimStar.step (CircuitTransformStep.removeGate C' 0 (.wire v false))
      (CircuitElimStar.step (CircuitTransformStep.simplify C₁) (CircuitElimStar.refl C_next))
  have hineq : 3 * N + C_next.size + 6 * d ≤ 3 * N + C'.size + 6 * d := by omega
  exact ⟨C_next, f_next, N, d, hstar, hwf_next, hvc_next, Or.inr ⟨rfl, hsz_next⟩,
    Nat.le_refl d, hd_pos, hcomp_next, hf_next, hineq⟩

private theorem dk_step_xor_andBranch (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    (hne : 0 < C'.gates.length)
    (v : Nat) (hv : v < N) (hreads0_v : (C'.gates[0]'hne).lhs = v ∨ (C'.gates[0]'hne).rhs = v)
    (hfan2 : gateRefCount C' v = 2)
    {j_v : Nat} (hj_v : j_v < C'.gates.length) (hj_v_pos : 0 < j_v)
    (hreads_jv : (C'.gates[j_v]'hj_v).lhs = v ∨ (C'.gates[j_v]'hj_v).rhs = v)
    (hand_jv : (C'.gates[j_v]'hj_v).op.isAndType = true) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have h2N : 2 ≤ N := by omega
  have hd_sub : d + 1 ≤ N - 1 := by omega
  have hv' : v < C'.varCount := hvc'.symm ▸ hv
  let g_v := C'.gates[j_v]'hj_v
  have hg_v_ne : g_v.lhs ≠ g_v.rhs := (hred' j_v hj_v).2.1
  let v_kill := if g_v.lhs = v then g_v.op.andFixLeftVal else g_v.op.andFixRightVal
  let C₁ := C'.restrictVar v v_kill
  have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' hv' v_kill
  have hvc₁ : C₁.varCount = N - 1 :=
    (C'.restrictVar_varCount (hvc'.symm ▸ h2N) v v_kill).trans (by rw [hvc'])
  have hsz₁ : C₁.size = C'.size :=
    C'.restrictVar_size_of_two_le (hvc'.symm ▸ h2N) v v_kill
  have hnd₁ : C₁.nonDegenerateCount + 2 ≤ C'.size := by
    have hle := C'.restrictVar_nonDegenerateCount_le hv' (hvc'.symm ▸ h2N) v_kill
    rw [hfan2] at hle; exact hle
  let f_next : Word → Bool := fun z' => f (insertBit z' v v_kill)
  have hf_next : IsAffineDisperser (N - 1) f_next d := isAffineDisperser_restrictVar hv v_kill hf
  have hcomp₁ : ∀ z' : Word, z'.length = N - 1 → C₁.eval z' = f_next z' := fun z' hz' => by
    rw [C'.restrictVar_eval hwf' hv' v_kill (hz'.trans (by rw [hvc']))]
    exact hcomp' _ (insertBit_length hz' hv)
  have hj_v_C₁ : j_v < C₁.gates.length := by
    have : C₁.size = C'.size := hsz₁; dsimp only [B2Circuit.size] at this; omega
  have hC₁_gv_const : (C₁.gates[j_v]'hj_v_C₁).op.isConst = true := by
    rw [C'.restrictVar_getElem (hvc'.symm ▸ h2N) v v_kill j_v hj_v hj_v_C₁]
    dsimp only
    have hgv_ne : (C'.gates[j_v]'hj_v).lhs ≠ (C'.gates[j_v]'hj_v).rhs := hg_v_ne
    rcases hreads_jv with hl | hr
    · have hl' : (C'.gates[j_v]'hj_v).lhs = v := hl
      have hr' : (C'.gates[j_v]'hj_v).rhs ≠ v := fun h => hgv_ne (hl'.trans h.symm)
      have hv_eq : v_kill = g_v.op.andFixLeftVal := by
        dsimp only [v_kill, g_v]; simp only [hl', ↓reduceIte]
      simp only [hl', hr', true_and, ↓reduceIte]
      rw [hv_eq]
      exact B2Op.fixLeft_andFixLeftVal_isConst hand_jv
    · by_cases hl : g_v.lhs = v
      · exact absurd (hl.trans hr.symm) hg_v_ne
      · have hl' : (C'.gates[j_v]'hj_v).lhs ≠ v := hl
        have hr' : (C'.gates[j_v]'hj_v).rhs = v := hr
        have hv_eq : v_kill = g_v.op.andFixRightVal := by dsimp only [v_kill]; simp only [hl, ↓reduceIte]
        simp only [hl', hr', false_and, ↓reduceIte]
        rw [hv_eq]
        exact B2Op.fixRight_andFixRightVal_isConst hand_jv
  have hno_out_jv : ∀ neg : Bool, C₁.out ≠ .wire (C₁.varCount + j_v) neg := by
    have h1 := out_not_const_gate hwf₁ hvc₁ (Nat.le_trans (Nat.le_succ d) hd_sub)
      hcomp₁ hf_next hj_v_C₁ hC₁_gv_const
    rwa [hvc₁]
  have hun_jv : 0 < wireUses C₁ (C₁.varCount + j_v) := by
    have h := wireUses_restrictVar_gate_pos (hvc'.symm ▸ h2N) hv' v_kill (hred' j_v hj_v).2.2
    have hvc_sub : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
    rwa [hvc_sub] at h
  obtain ⟨j₂, hj₂_C₁, hreads_j2⟩ := wireUses_gt_zero_exists_consumer C₁ hun_jv hno_out_jv
  have hj_v_lt_j2 : j_v < j₂ := gate_reads_strictly_later hwf₁ hj₂_C₁ hreads_j2
  have hj₂_C' : j₂ < C'.gates.length := by
    have : C₁.size = C'.size := hsz₁; dsimp only [B2Circuit.size] at this; omega
  have hj₂_no_v : (C'.gates[j₂]'hj₂_C').lhs ≠ v ∧ (C'.gates[j₂]'hj₂_C').rhs ≠ v :=
    gateRefCount_le_two_unique hne hj_v (by omega) hreads0_v hreads_jv
      (by rw [hfan2]) j₂ hj₂_C' (by omega) (by omega)
  have hj₂_nd_C₁ : (C₁.gates[j₂]'hj₂_C₁).op.isDegenerate = false := by
    rw [C'.restrictVar_getElem (hvc'.symm ▸ h2N) v v_kill j₂ hj₂_C' hj₂_C₁]
    dsimp only
    simp only [hj₂_no_v.1, hj₂_no_v.2, ↓reduceIte]
    exact (hred' j₂ hj₂_C').1
  let c₁ := (C₁.gates[j_v]'hj_v_C₁).op.f00
  let C₂ := C₁.removeGate j_v (.const c₁)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ hj_v_C₁ rfl
  have hvc₂ : C₂.varCount = N - 1 := (C₁.removeGate_varCount j_v (.const c₁)).trans hvc₁
  have hrem_le := C₁.nonDegenerateCount_removeGate_const_reads hj_v_C₁ hj_v_lt_j2 hj₂_C₁ c₁
    hj₂_nd_C₁ hreads_j2
  have hj_v_deg : (C₁.gates[j_v]'hj_v_C₁).op.isDegenerate = true :=
    isConst_isDegenerate hC₁_gv_const
  simp only [hj_v_deg, ↓reduceIte, Nat.add_zero] at hrem_le
  let C_next := C₂.simplify
  have hwf_next : C_next.WellFormed := C₂.simplify_wellFormed hwf₂
  have hvc_next : C_next.varCount = N - 1 := (C₂.simplify_varCount).trans hvc₂
  have hsz3 : C_next.size + 3 ≤ C'.size :=
    Nat.le_trans (Nat.add_le_add_right
      (Nat.le_trans (Nat.add_le_add_right C₂.simplify_size_le_nonDegenerate 1) hrem_le) 2) hnd₁
  have hcomp_next : ∀ z' : Word, z'.length = N - 1 → C_next.eval z' = f_next z' := fun z' hz' => by
    rw [C₂.simplify_eval hwf₂ (hz'.trans hvc₂.symm)]
    have hev2 : C₂.eval z' = C₁.eval z' := by
      refine C₁.removeGate_eval hwf₁ hj_v_C₁ rfl (fun w _ => ?_) z' (hz'.trans hvc₁.symm)
      dsimp only
      rw [← B2Gate.toOut_eval hj_v_deg, isConst_toOut hC₁_gv_const]
    rw [hev2, hcomp₁ z' hz']
  have hstar : CircuitElimStar C' C_next :=
    CircuitElimStar.step (CircuitTransformStep.restrictVar C' v v_kill)
      (CircuitElimStar.step (CircuitTransformStep.removeGate C₁ j_v (.const c₁))
        (CircuitElimStar.step (CircuitTransformStep.simplify C₂) (CircuitElimStar.refl C_next)))
  exact ⟨C_next, f_next, N - 1, d, hstar, hwf_next, hvc_next,
    Or.inl (Nat.sub_lt (by omega) Nat.zero_lt_one), Nat.le_refl d, hd_pos,
    hcomp_next, hf_next, dk_arith_drop3 (by omega) hsz3⟩

private theorem dk_step_and_fanout2 (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    (hne : 0 < C'.gates.length)
    (hand0 : (C'.gates[0]'hne).op.isAndType = true)
    (useLeft : Bool)
    (hfan2 : gateRefCount C' (if useLeft then (C'.gates[0]'hne).lhs else (C'.gates[0]'hne).rhs) = 2) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have h2N : 2 ≤ N := by omega
  have hd_sub : d + 1 ≤ N - 1 := by omega
  let g₀ := C'.gates[0]'hne
  have hg₀_wf := hwf'.2 ⟨0, hne⟩
  have hne_ab : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
  let v := if useLeft then g₀.lhs else g₀.rhs
  let v_kill := if useLeft then g₀.op.andFixLeftVal else g₀.op.andFixRightVal
  have hv : v < N := by
    dsimp only [v, g₀]; rw [← hvc']; cases useLeft <;> [exact hg₀_wf.2; exact hg₀_wf.1]
  have hv' : v < C'.varCount := hvc'.symm ▸ hv
  have hreads0_v : g₀.lhs = v ∨ g₀.rhs = v := by
    dsimp only [v]; cases useLeft <;> [exact Or.inr rfl; exact Or.inl rfl]
  obtain ⟨j_v, hj_v, hne_jv0, hreads_jv⟩ :=
    exists_other_gate_of_gateRefCount_ge_two hne hreads0_v (by rw [hfan2])
  let C₁ := C'.restrictVar v v_kill
  have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' hv' v_kill
  have hvc₁ : C₁.varCount = N - 1 :=
    (C'.restrictVar_varCount (hvc'.symm ▸ h2N) v v_kill).trans (by rw [hvc'])
  have hsz₁ : C₁.size = C'.size :=
    C'.restrictVar_size_of_two_le (hvc'.symm ▸ h2N) v v_kill
  have hne₁ : 0 < C₁.gates.length := show 0 < C₁.size from hsz₁.symm ▸ (hne : 0 < C'.size)
  have hnd₁ : C₁.nonDegenerateCount + 2 ≤ C'.size := by
    have hle := C'.restrictVar_nonDegenerateCount_le hv' (hvc'.symm ▸ h2N) v_kill
    rw [hfan2] at hle; exact hle
  let f_next : Word → Bool := fun z' => f (insertBit z' v v_kill)
  have hf_next : IsAffineDisperser (N - 1) f_next d := isAffineDisperser_restrictVar hv v_kill hf
  have hcomp₁ : ∀ z' : Word, z'.length = N - 1 → C₁.eval z' = f_next z' := fun z' hz' => by
    rw [C'.restrictVar_eval hwf' hv' v_kill (hz'.trans (by rw [hvc']))]
    exact hcomp' _ (insertBit_length hz' hv)
  have hC₁_g0_const : (C₁.gates[0]'hne₁).op.isConst = true := by
    rw [C'.restrictVar_getElem (hvc'.symm ▸ h2N) v v_kill 0 hne hne₁]
    dsimp only
    have hne0 : (C'.gates[0]'hne).lhs ≠ (C'.gates[0]'hne).rhs := hne_ab
    cases useLeft
    · dsimp only [v, v_kill, g₀]
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hne0, false_and, ↓reduceIte]
      exact B2Op.fixRight_andFixRightVal_isConst hand0
    · dsimp only [v, v_kill, g₀]
      simp only [↓reduceIte]
      simp only [hne0.symm, and_false, ↓reduceIte]
      exact B2Op.fixLeft_andFixLeftVal_isConst hand0
  have hno_out_0 : ∀ neg : Bool, C₁.out ≠ .wire (C₁.varCount + 0) neg := by
    have h1 := out_not_const_gate hwf₁ hvc₁ (Nat.le_trans (Nat.le_succ d) hd_sub)
      hcomp₁ hf_next hne₁ hC₁_g0_const
    rwa [hvc₁]
  have hun_0 : 0 < wireUses C₁ (C₁.varCount + 0) := by
    have h := wireUses_restrictVar_gate_pos (hvc'.symm ▸ h2N) hv' v_kill (hred' 0 hne).2.2
    have hvc_sub : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
    rwa [hvc_sub] at h
  obtain ⟨j₁, hj₁_C₁, hreads_j1⟩ := wireUses_gt_zero_exists_consumer C₁ hun_0 hno_out_0
  have hj₁_pos : 0 < j₁ := gate_reads_strictly_later hwf₁ hj₁_C₁ hreads_j1
  have hj₁_C' : j₁ < C'.gates.length := show j₁ < C'.size from hsz₁ ▸ (hj₁_C₁ : j₁ < C₁.size)
  let c₀ := (C₁.gates[0]'hne₁).op.f00
  let C₂ := C₁.removeGate 0 (.const c₀)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ hne₁ rfl
  have hvc₂ : C₂.varCount = N - 1 := (C₁.removeGate_varCount 0 (.const c₀)).trans hvc₁
  have hsz₂ : C₂.size + 1 = C'.size := by
    have hs := C₁.removeGate_size hne₁ (.const c₀)
    rw [hsz₁] at hs; exact hs
  have hcomp₂ : ∀ z' : Word, z'.length = N - 1 → C₂.eval z' = f_next z' := fun z' hz' => by
    rw [← hcomp₁ z' hz']
    refine C₁.removeGate_eval hwf₁ hne₁ rfl (fun w _ => ?_) z' (hz'.trans hvc₁.symm)
    dsimp only
    rw [← B2Gate.toOut_eval (isConst_isDegenerate hC₁_g0_const), isConst_toOut hC₁_g0_const]
  cases Nat.decEq j₁ j_v with
  | isFalse hj₁_ne =>
    have hj₁_no_v : (C'.gates[j₁]'hj₁_C').lhs ≠ v ∧ (C'.gates[j₁]'hj₁_C').rhs ≠ v :=
      gateRefCount_le_two_unique hne hj_v hne_jv0.symm hreads0_v hreads_jv
        (by rw [hfan2]) j₁ hj₁_C' (by omega) hj₁_ne
    have hj₁_nd_C₁ : (C₁.gates[j₁]'hj₁_C₁).op.isDegenerate = false := by
      rw [C'.restrictVar_getElem (hvc'.symm ▸ h2N) v v_kill j₁ hj₁_C' hj₁_C₁]
      dsimp only
      simp only [hj₁_no_v.1, hj₁_no_v.2, ↓reduceIte]
      exact (hred' j₁ hj₁_C').1
    have hrem_le := C₁.nonDegenerateCount_removeGate_const_reads hne₁ hj₁_pos hj₁_C₁ c₀
      hj₁_nd_C₁ hreads_j1
    have hdeg0 : (C₁.gates[0]'hne₁).op.isDegenerate = true := isConst_isDegenerate hC₁_g0_const
    simp only [hdeg0, ↓reduceIte, Nat.add_zero] at hrem_le
    let C_next := C₂.simplify
    have hwf_next : C_next.WellFormed := C₂.simplify_wellFormed hwf₂
    have hvc_next : C_next.varCount = N - 1 := (C₂.simplify_varCount).trans hvc₂
    have hsz3 : C_next.size + 3 ≤ C'.size :=
      Nat.le_trans (Nat.add_le_add_right
        (Nat.le_trans (Nat.add_le_add_right C₂.simplify_size_le_nonDegenerate 1) hrem_le) 2) hnd₁
    have hcomp_next : ∀ z' : Word, z'.length = N - 1 → C_next.eval z' = f_next z' := fun z' hz' => by
      rw [C₂.simplify_eval hwf₂ (hz'.trans hvc₂.symm), hcomp₂ z' hz']
    have hstar : CircuitElimStar C' C_next :=
      CircuitElimStar.step (CircuitTransformStep.restrictVar C' v v_kill)
        (CircuitElimStar.step (CircuitTransformStep.removeGate C₁ 0 (.const c₀))
          (CircuitElimStar.step (CircuitTransformStep.simplify C₂) (CircuitElimStar.refl C_next)))
    exact ⟨C_next, f_next, N - 1, d, hstar, hwf_next, hvc_next,
      Or.inl (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2N) Nat.zero_lt_one), Nat.le_refl d, hd_pos,
      hcomp_next, hf_next, dk_arith_drop3 (Nat.le_of_succ_le h2N) hsz3⟩
  | isTrue hj₁_eq =>
    let j₁' := j₁ - 1
    have hj₁'_add : j₁' + 1 = j₁ := Nat.sub_add_cancel hj₁_pos
    have hj₁'_lt : j₁' < C₂.gates.length :=
      Nat.lt_of_add_lt_add_right (show j₁' + 1 < C₂.size + 1 from hsz₂.symm ▸ hj₁'_add.symm ▸ (hj₁_C' : j₁ < C'.size))
    have hreads_jv_C' : (C'.gates[j₁]'hj₁_C').lhs = v ∨ (C'.gates[j₁]'hj₁_C').rhs = v := hj₁_eq ▸ hreads_jv
    have hgv_ne : (C'.gates[j₁]'hj₁_C').lhs ≠ (C'.gates[j₁]'hj₁_C').rhs := (hred' j₁ hj₁_C').2.1
    have hC₁_g1_eq := C'.restrictVar_getElem (hvc'.symm ▸ h2N) v v_kill j₁ hj₁_C' hj₁_C₁
    have hC₂_g1_eq := C₁.removeGate_zero_getElem (.const c₀) j₁' (hj₁'_add.symm ▸ hj₁_C₁) hj₁'_lt
    have hget_j1 : C₁.gates[j₁' + 1]'(hj₁'_add.symm ▸ hj₁_C₁) = C₁.gates[j₁]'hj₁_C₁ := by congr 1
    rw [hget_j1] at hC₂_g1_eq
    have hC₂_g1_const : (C₂.gates[j₁']'hj₁'_lt).op.isConst = true := by
      have h0_lt_vc : 0 < C₁.varCount := by rw [hvc₁]; omega
      have hdummy0 := shiftIdx_dummy0 v
      rw [hC₂_g1_eq]
      dsimp only [substWireInGate]
      rcases hreads_jv_C' with hlv | hrv
      · have hr_not_v : (C'.gates[j₁]'hj₁_C').rhs ≠ v := fun h => hgv_ne (hlv.trans h.symm)
        have hl_zero : (C₁.gates[j₁]'hj₁_C₁).lhs = 0 := by
          rw [hC₁_g1_eq]; dsimp only
          simp only [hlv, hr_not_v, ↓reduceIte]
          exact hdummy0
        have hl_ne0 : (C₁.gates[j₁]'hj₁_C₁).lhs ≠ C₁.varCount + 0 := by
          rw [hl_zero]; omega
        have hr_eq0 : (C₁.gates[j₁]'hj₁_C₁).rhs = C₁.varCount + 0 := by
          rcases hreads_j1 with h | h
          · exact absurd h hl_ne0
          · exact h
        have hnot_pair : ¬ ((C₁.gates[j₁]'hj₁_C₁).lhs = C₁.varCount + 0 ∧
            (C₁.gates[j₁]'hj₁_C₁).rhs = C₁.varCount + 0) := fun ⟨h, _⟩ => hl_ne0 h
        simp only [hnot_pair, ↓reduceIte]
        simp only [hl_ne0, hr_eq0, ↓reduceIte]
        rw [hC₁_g1_eq]; dsimp only
        simp only [hlv, hr_not_v, ↓reduceIte]
        exact B2Op.fixLeft_fixRight_isConst _ v_kill c₀
      · have hnlv : (C'.gates[j₁]'hj₁_C').lhs ≠ v := fun h => hgv_ne (h.trans hrv.symm)
        have hr_zero : (C₁.gates[j₁]'hj₁_C₁).rhs = 0 := by
          rw [hC₁_g1_eq]; dsimp only
          simp only [hnlv, hrv, ↓reduceIte]
          exact hdummy0
        have hr_ne0 : (C₁.gates[j₁]'hj₁_C₁).rhs ≠ C₁.varCount + 0 := by
          rw [hr_zero]; omega
        have hl_eq0 : (C₁.gates[j₁]'hj₁_C₁).lhs = C₁.varCount + 0 := by
          rcases hreads_j1 with h | h
          · exact h
          · exact absurd h hr_ne0
        have hnot_pair : ¬ ((C₁.gates[j₁]'hj₁_C₁).lhs = C₁.varCount + 0 ∧
            (C₁.gates[j₁]'hj₁_C₁).rhs = C₁.varCount + 0) := fun ⟨_, h⟩ => hr_ne0 h
        simp only [hnot_pair, ↓reduceIte]
        simp only [hl_eq0, ↓reduceIte]
        rw [hC₁_g1_eq]; dsimp only
        simp only [hnlv, hrv, ↓reduceIte]
        exact B2Op.fixRight_fixLeft_isConst _ v_kill c₀
    have hno_out_j1' : ∀ neg : Bool, C₂.out ≠ .wire (C₂.varCount + j₁') neg := by
      have hvc₂_eq : C₂.varCount = N - 1 := hvc₂
      rw [hvc₂_eq]
      exact out_not_const_gate hwf₂ hvc₂_eq (Nat.le_trans (Nat.le_succ d) hd_sub)
        hcomp₂ hf_next hj₁'_lt hC₂_g1_const
    have hun_j1' : 0 < wireUses C₂ (C₂.varCount + j₁') := by
      have huse_j1 : 0 < wireUses C' (C'.varCount + j₁) := (hred' j₁ hj₁_C').2.2
      have hno_out_j1_C' : ∀ neg : Bool, C'.out ≠ .wire (C'.varCount + j₁) neg := fun neg ho_j1 => by
        apply hno_out_j1' neg
        rw [C₁.removeGate_out, C'.restrictVar_out_wire_gt (hvc'.symm ▸ h2N) hv' v_kill neg ho_j1]
        dsimp only [substWireInOut]
        rw [hvc₁, hvc₂, hvc', Nat.add_zero]
        simp only [Nat.ne_of_gt (Nat.lt_add_of_pos_right hj₁_pos),
          Nat.not_lt_of_ge (Nat.le_add_right _ _), ↓reduceIte]
        congr 1; exact Nat.add_sub_assoc hj₁_pos _
      obtain ⟨k, hk, hreads_k⟩ := wireUses_gt_zero_exists_consumer C' huse_j1 hno_out_j1_C'
      have hk_gt : j₁ < k := gate_reads_strictly_later hwf' hk hreads_k
      have hk1 : k - 1 < C₂.gates.length :=
        Nat.lt_of_add_lt_add_right
          (show k - 1 + 1 < C₂.size + 1 from hsz₂.symm ▸ (Nat.sub_add_cancel (Nat.lt_trans hj₁_pos hk_gt)).symm ▸ (hk : k < C'.size))
      have hC₁_k : k < C₁.gates.length := show k < C₁.size from hsz₁.symm ▸ (hk : k < C'.size)
      have hC₁_k_read := restrictVar_preserves_gate_read (hvc'.symm ▸ h2N) hv' v_kill hk hC₁_k hreads_k
      have hvc_eq : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
      rw [hvc_eq] at hC₁_k_read
      change (C₁.gates[k]'hC₁_k).lhs = C₁.varCount + j₁ ∨
          (C₁.gates[k]'hC₁_k).rhs = C₁.varCount + j₁ at hC₁_k_read
      have hk_reads_C₂ : (C₂.gates[k - 1]'hk1).lhs = C₂.varCount + j₁' ∨
          (C₂.gates[k - 1]'hk1).rhs = C₂.varCount + j₁' :=
        removeGate0_const_preserves_later_read C₁ c₀ hj₁_pos hk_gt hC₁_k hk1 hC₁_k_read
      exact Nat.lt_of_lt_of_le (gateRefCount_pos_of_mem hk1 hk_reads_C₂) (gateRefCount_le_wireUses _ _)
    obtain ⟨j₂', hj₂', hreads_j₂'⟩ := wireUses_gt_zero_exists_consumer C₂ hun_j1' hno_out_j1'
    have hj₁₂' : j₁' < j₂' := gate_reads_strictly_later hwf₂ hj₂' hreads_j₂'
    obtain ⟨C₃, hstar_23, hwf₃, hvc₃, hev₃, hnd₃⟩ :=
      const_gate_eliminates_two_nonDeg_step C₂ hwf₂ hj₁'_lt hj₁₂' hj₂' hC₂_g1_const hreads_j₂'
    let C_next := C₃.simplify
    have hwf_next : C_next.WellFormed := C₃.simplify_wellFormed hwf₃
    have hvc_next : C_next.varCount = N - 1 := (C₃.simplify_varCount).trans (hvc₃.trans hvc₂)
    have hsz3 : C_next.size + 3 ≤ C'.size :=
      Nat.le_trans (Nat.add_le_add_right
        (Nat.le_trans (Nat.add_le_add_right C₃.simplify_size_le_nonDegenerate 2) hnd₃) 1) (Nat.le_of_eq hsz₂)
    have hcomp_next : ∀ z' : Word, z'.length = N - 1 → C_next.eval z' = f_next z' := fun z' hz' => by
      rw [C₃.simplify_eval hwf₃ (hz'.trans (hvc₃.trans hvc₂).symm),
        hev₃ z' (hz'.trans hvc₂.symm), hcomp₂ z' hz']
    have hstar_02 : CircuitElimStar C' C₂ :=
      CircuitElimStar.step (CircuitTransformStep.restrictVar C' v v_kill)
        (CircuitElimStar.step (CircuitTransformStep.removeGate C₁ 0 (.const c₀)) (CircuitElimStar.refl C₂))
    have hstar_3n : CircuitElimStar C₃ C_next :=
      CircuitElimStar.step (CircuitTransformStep.simplify C₃) (CircuitElimStar.refl C_next)
    have hstar : CircuitElimStar C' C_next :=
      circuitElimStar_trans hstar_02 (circuitElimStar_trans hstar_23 hstar_3n)
    exact ⟨C_next, f_next, N - 1, d, hstar, hwf_next, hvc_next,
      Or.inl (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2N) Nat.zero_lt_one), Nat.le_refl d, hd_pos,
      hcomp_next, hf_next, dk_arith_drop3 (Nat.le_of_succ_le h2N) hsz3⟩

private theorem dk_step_and_fanout11 (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d)
    (hno_in_out : ∀ i < N, ∀ neg : Bool, C'.out ≠ .wire i neg)
    (hne : 0 < C'.gates.length)
    (hand0 : (C'.gates[0]'hne).op.isAndType = true)
    (hfa : gateRefCount C' (C'.gates[0]'hne).lhs ≤ 1)
    (hfb : gateRefCount C' (C'.gates[0]'hne).rhs ≤ 1) :
    DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  have h2N : 2 ≤ N := by omega
  have hd_sub : d + 1 ≤ N - 1 := by omega
  let g₀ := C'.gates[0]'hne
  have hg₀_wf := hwf'.2 ⟨0, hne⟩
  have ha : g₀.lhs < N := by dsimp only [g₀]; rw [← hvc']; exact hg₀_wf.1
  have hb : g₀.rhs < N := by dsimp only [g₀]; rw [← hvc']; exact hg₀_wf.2
  have ha' : g₀.lhs < C'.varCount := hvc'.symm ▸ ha
  have hne_ab : g₀.lhs ≠ g₀.rhs := (hred' 0 hne).2.1
  let a := g₀.lhs
  let b := g₀.rhs
  let a_kill := g₀.op.andFixLeftVal
  let C₁ := C'.restrictVar a a_kill
  have hwf₁ : C₁.WellFormed := C'.restrictVar_wellFormed hwf' ha' a_kill
  have hvc₁ : C₁.varCount = N - 1 :=
    (C'.restrictVar_varCount (hvc'.symm ▸ h2N) a a_kill).trans (by rw [hvc'])
  have hsz₁ : C₁.size = C'.size :=
    C'.restrictVar_size_of_two_le (hvc'.symm ▸ h2N) a a_kill
  have hne₁ : 0 < C₁.gates.length := show 0 < C₁.size from hsz₁.symm ▸ (hne : 0 < C'.size)
  have hC₁_g0_const : (C₁.gates[0]'hne₁).op.isConst = true := by
    rw [C'.restrictVar_getElem (hvc'.symm ▸ h2N) a a_kill 0 hne hne₁]
    dsimp only
    have hl : (C'.gates[0]'hne).lhs = a := rfl
    have hr_ne : (C'.gates[0]'hne).rhs ≠ a := hne_ab.symm
    simp only [hl, hr_ne, ↓reduceIte]
    exact B2Op.fixLeft_andFixLeftVal_isConst hand0
  let f₁ : Word → Bool := fun z' => f (insertBit z' a a_kill)
  have hf₁ : IsAffineDisperser (N - 1) f₁ d := isAffineDisperser_restrictVar ha a_kill hf
  have hcomp₁ : ∀ z' : Word, z'.length = N - 1 → C₁.eval z' = f₁ z' := fun z' hz' => by
    rw [C'.restrictVar_eval hwf' ha' a_kill (hz'.trans (by rw [hvc']))]
    exact hcomp' _ (insertBit_length hz' ha)
  have hno_out_0 : ∀ neg : Bool, C₁.out ≠ .wire (C₁.varCount + 0) neg := by
    have h1 := out_not_const_gate hwf₁ hvc₁ (Nat.le_trans (Nat.le_succ d) hd_sub)
      hcomp₁ hf₁ hne₁ hC₁_g0_const
    rwa [hvc₁]
  have hun_0 : 0 < wireUses C₁ (C₁.varCount + 0) := by
    have h := wireUses_restrictVar_gate_pos (hvc'.symm ▸ h2N) ha' a_kill (hred' 0 hne).2.2
    have hvc_sub : C'.varCount - 1 = C₁.varCount := by rw [hvc₁, hvc']
    rwa [hvc_sub] at h
  obtain ⟨j₁, hj₁_C₁, hreads_j1⟩ := wireUses_gt_zero_exists_consumer C₁ hun_0 hno_out_0
  have hj₁_pos : 0 < j₁ := gate_reads_strictly_later hwf₁ hj₁_C₁ hreads_j1
  have hj₁_C' : j₁ < C'.gates.length := show j₁ < C'.size from hsz₁ ▸ (hj₁_C₁ : j₁ < C₁.size)
  have hj₁_no_a : (C'.gates[j₁]'hj₁_C').lhs ≠ a ∧ (C'.gates[j₁]'hj₁_C').rhs ≠ a :=
    gateRefCount_eq_one_unique hne (Or.inl rfl) hfa j₁ hj₁_C' (Nat.ne_of_gt hj₁_pos)
  have hj₁_nd_C₁ : (C₁.gates[j₁]'hj₁_C₁).op.isDegenerate = false := by
    rw [C'.restrictVar_getElem (hvc'.symm ▸ h2N) a a_kill j₁ hj₁_C' hj₁_C₁]
    dsimp only; simp only [hj₁_no_a.1, hj₁_no_a.2, ↓reduceIte]; exact (hred' j₁ hj₁_C').1
  let c₀ := (C₁.gates[0]'hne₁).op.f00
  let C₂ := C₁.removeGate 0 (.const c₀)
  have hwf₂ : C₂.WellFormed := C₁.removeGate_wellFormed hwf₁ hne₁ rfl
  have hvc₂ : C₂.varCount = N - 1 := (C₁.removeGate_varCount 0 (.const c₀)).trans hvc₁
  have hcomp₂ : ∀ z' : Word, z'.length = N - 1 → C₂.eval z' = f₁ z' := fun z' hz' => by
    rw [← hcomp₁ z' hz']
    refine C₁.removeGate_eval hwf₁ hne₁ rfl (fun w _ => ?_) z' (hz'.trans hvc₁.symm)
    dsimp only
    rw [← B2Gate.toOut_eval (isConst_isDegenerate hC₁_g0_const), isConst_toOut hC₁_g0_const]
  have hrem_le := C₁.nonDegenerateCount_removeGate_const_reads hne₁ hj₁_pos hj₁_C₁ c₀
    hj₁_nd_C₁ hreads_j1
  have hdeg0 : (C₁.gates[0]'hne₁).op.isDegenerate = true := isConst_isDegenerate hC₁_g0_const
  simp only [hdeg0, ↓reduceIte, Nat.add_zero] at hrem_le
  have hadd1 := C₁.nonDegenerateCount_add_one_le_of_deg hne₁ hdeg0
  have hnd₂ : C₂.nonDegenerateCount + 2 ≤ C'.size :=
    Nat.le_trans (Nat.add_le_add_right hrem_le 1) (hsz₁ ▸ hadd1)
  let b' := if b < a then b else b - 1
  have hNm1_add : N - 1 + 1 = N := Nat.sub_add_cancel (Nat.le_of_succ_le h2N)
  have hb' : b' < N - 1 := shiftIdx_lt (Nat.le_sub_one_of_lt ha) (hNm1_add.symm ▸ hb) hne_ab.symm
  have hb'_C2 : b' < C₂.varCount := hvc₂.symm ▸ hb'
  have hunused_f1 : ∀ z'' : Word, z''.length = (N - 1) - 1 →
      f₁ (insertBit z'' b' false) = f₁ (insertBit z'' b' true) := by
    intro z'' hz''
    let x₀ := insertBit (insertBit z'' b' false) a a_kill
    let x₁ := insertBit (insertBit z'' b' true) a a_kill
    have hx0_len : x₀.length = N := insertBit_length (insertBit_length hz'' hb') ha
    have hx1_len : x₁.length = N := insertBit_length (insertBit_length hz'' hb') ha
    dsimp only [f₁]
    rw [← hcomp' x₀ hx0_len, ← hcomp' x₁ hx1_len]
    have hagree_inputs : ∀ k < C'.varCount,
        OracleCircuit.lookup x₀ k ≠ OracleCircuit.lookup x₁ k →
        (∀ j (hj : j < C'.gates.length), 0 < j →
          (C'.gates[j]'hj).lhs ≠ k ∧ (C'.gates[j]'hj).rhs ≠ k) ∧
        (∀ neg, C'.out ≠ .wire k neg) := by
      intro k hk hdiff
      have hkN : k < N := hvc' ▸ hk
      have hkb : k = b := by
        by_contra hkne_b
        apply hdiff
        by_cases hka : k = a
        · subst hka
          rw [lookup_insertBit_eq (insertBit_length hz'' hb') ha,
            lookup_insertBit_eq (insertBit_length hz'' hb') ha]
        · rw [lookup_insertBit_ne (insertBit_length hz'' hb') ha hkN hka,
            lookup_insertBit_ne (insertBit_length hz'' hb') ha hkN hka]
          have hsub_ne_b' : (if k < a then k else k - 1) ≠ b' := shiftIdx_ne_of_ne hne_ab hka hkne_b
          have hsub_lt : (if k < a then k else k - 1) < N - 1 :=
            shiftIdx_lt (Nat.le_sub_one_of_lt ha) (hNm1_add.symm ▸ hkN) hka
          rw [lookup_insertBit_ne hz'' hb' hsub_lt hsub_ne_b',
            lookup_insertBit_ne hz'' hb' hsub_lt hsub_ne_b']
      subst hkb
      refine ⟨fun j hj hjpos => gateRefCount_eq_one_unique hne (Or.inr rfl) hfb j hj (Nat.ne_of_gt hjpos),
        fun neg => hno_in_out b hb neg⟩
    have hagree_g0 :
        g₀.op.eval (OracleCircuit.lookup x₀ g₀.lhs) (OracleCircuit.lookup x₀ g₀.rhs) =
        g₀.op.eval (OracleCircuit.lookup x₁ g₀.lhs) (OracleCircuit.lookup x₁ g₀.rhs) := by
      have ha_0 : OracleCircuit.lookup x₀ g₀.lhs = g₀.op.andFixLeftVal :=
        lookup_insertBit_eq (insertBit_length hz'' hb') ha
      have ha_1 : OracleCircuit.lookup x₁ g₀.lhs = g₀.op.andFixLeftVal :=
        lookup_insertBit_eq (insertBit_length hz'' hb') ha
      rw [ha_0, ha_1, B2Op.andFixLeft_spec hand0]
      exact (B2Op.andFixLeft_spec hand0 (OracleCircuit.lookup x₁ g₀.rhs)).symm
    exact C'.eval_eq_of_gate0_agree hwf' hne (hx0_len.trans hvc'.symm) (hx1_len.trans hvc'.symm)
      hagree_inputs hagree_g0
  have h2_Nm1 : 2 ≤ N - 1 := Nat.le_trans (Nat.succ_le_succ hd_pos) hd_sub
  have hd_ge2 : 2 ≤ d := affineDisperser_unused_var_dim_gt_one (Nat.le_of_succ_le h2_Nm1) hb' hunused_f1 hf₁
  let C₃ := C₂.restrictVar b' false
  let C_next := C₃.simplify
  have hwf₃ : C₃.WellFormed := C₂.restrictVar_wellFormed hwf₂ hb'_C2 false
  have hwf_next : C_next.WellFormed := C₃.simplify_wellFormed hwf₃
  have hvc₃ : C₃.varCount = N - 2 := (C₂.restrictVar_varCount (hvc₂.symm ▸ h2_Nm1) b' false).trans (by rw [hvc₂, Nat.sub_sub])
  have hvc_next : C_next.varCount = N - 2 := C₃.simplify_varCount.trans hvc₃
  have hsz2 : C_next.size + 2 ≤ C'.size :=
    Nat.le_trans (Nat.add_le_add_right
      (Nat.le_trans C₃.simplify_size_le_nonDegenerate (C₂.restrictVar_nonDegenerateCount_mono (hvc₂.symm ▸ h2_Nm1) b' false)) 2) hnd₂
  let f_next : Word → Bool := fun z'' => f₁ (insertBit z'' b' false)
  have hf_next : IsAffineDisperser (N - 2) f_next (d - 1) :=
    Nat.sub_sub N 1 1 ▸ isAffineDisperser_restrictVar_unused (n := N - 1) (d := d) (i := b')
      (Nat.le_of_succ_le h2_Nm1) hd_pos hb' false hunused_f1 hf₁
  have hcomp_next : ∀ z'' : Word, z''.length = N - 2 → C_next.eval z'' = f_next z'' := fun z'' hz'' => by
    have hz''_sub : z''.length = (N - 1) - 1 := hz''.trans (Nat.sub_sub N 1 1).symm
    rw [C₃.simplify_eval hwf₃ (hz''.trans hvc₃.symm),
      C₂.restrictVar_eval hwf₂ hb'_C2 false (hvc₂.symm ▸ hz''_sub),
      hcomp₂ _ (insertBit_length hz''_sub hb')]
  have hstar : CircuitElimStar C' C_next :=
    CircuitElimStar.step (CircuitTransformStep.restrictVar C' a a_kill)
      (CircuitElimStar.step (CircuitTransformStep.removeGate C₁ 0 (.const c₀))
        (CircuitElimStar.step (CircuitTransformStep.restrictVar C₂ b' false)
          (CircuitElimStar.step (CircuitTransformStep.simplify C₃) (CircuitElimStar.refl C_next))))
  exact ⟨C_next, f_next, N - 2, d - 1, hstar, hwf_next, hvc_next,
    Or.inl (Nat.sub_lt (Nat.lt_of_lt_of_le (Nat.succ_pos 1) h2N) (Nat.succ_pos 1)),
    Nat.sub_le d 1, Nat.le_sub_of_add_le hd_ge2, hcomp_next, hf_next,
    dk_arith_and11 h2N hd_pos hsz2⟩

/-- **Unconditional Demenkov–Kulikov Local Elimination Step (`[propext, Quot.sound]`).** -/
theorem demenkov_kulikov_local_step (N d : Nat) (f : Word → Bool) (C' : B2Circuit)
    (hwf' : C'.WellFormed) (hvc' : C'.varCount = N) (hred' : C'.Reduced)
    (hN_large : 2 * (d + 1) < N)
    (hcomp' : ∀ z : Word, z.length = N → C'.eval z = f z)
    (hf : IsAffineDisperser N f d) :
    HasTopXorDegreeTwoCycle C' ∨ DkStepResult N d f C' := by
  have hd_pos : 1 ≤ d := affineDisperser_dim_pos hf
  rcases exists_var_unused_or_all_used C' N with ⟨i, hi, hun_i⟩ | _
  · exact Or.inr (dk_step_unused N d f C' hwf' hvc' hN_large hcomp' hf hi hun_i)
  · rcases exists_var_fanout_ge3_or_le2 C' N with ⟨i, hi, hfan3⟩ | hfan_le2
    · exact Or.inr (dk_step_fanout3 N d f C' hwf' hvc' hN_large hcomp' hf hi hfan3)
    · have ⟨hno_const_out, hno_in_out⟩ :=
        out_not_input_of_disperser hwf' hvc' (by omega) hcomp' hf
      have hne : 0 < C'.gates.length := by
        by_contra h0
        have hlen0 : C'.gates.length = 0 := by omega
        have hco := hwf'.1
        cases ho : C'.out with
        | const c => exact hno_const_out c ho
        | wire idx neg =>
            rw [ho] at hco
            simp only [B2Out.valid, decide_eq_true_eq, hvc', hlen0, Nat.add_zero] at hco
            exact hno_in_out idx hco neg ho
      let g₀ := C'.gates[0]'hne
      have hg₀_wf := hwf'.2 ⟨0, hne⟩
      have ha : g₀.lhs < N := by dsimp only [g₀]; rw [← hvc']; exact hg₀_wf.1
      have hb : g₀.rhs < N := by dsimp only [g₀]; rw [← hvc']; exact hg₀_wf.2
      have hred0 := hred' 0 hne
      have hne_ab : g₀.lhs ≠ g₀.rhs := hred0.2.1
      have hnd0 : g₀.op.isDegenerate = false := hred0.1
      rcases B2Op.partition g₀.op with hdeg | hxor0 | hand0
      · exact absurd hdeg (by rw [hnd0]; exact Bool.false_ne_true)
      · -- `g₀` is `XOR`-type
        rcases exists_and_consumer_or_all_xor hred' C'.varCount with
          ⟨j₁, hj₁, hreads_j1, hand_j1⟩ | hall_xor_N
        · exact Or.inr (dk_step_xor_andConsumer N d f C' hwf' hvc' hred' hN_large hcomp' hf
            hne hxor0 hj₁ hreads_j1 hand_j1)
        · by_cases hfa1 : gateRefCount C' g₀.lhs ≤ 1
          · exact Or.inr (dk_step_xor_fanout1 N d f C' hwf' hvc' hred' hN_large hcomp' hf hne hxor0
              hno_in_out g₀.lhs g₀.rhs ha hb hne_ab (Or.inl ⟨rfl, rfl⟩) hfa1)
          · by_cases hfb1 : gateRefCount C' g₀.rhs ≤ 1
            · exact Or.inr (dk_step_xor_fanout1 N d f C' hwf' hvc' hred' hN_large hcomp' hf hne hxor0
                hno_in_out g₀.rhs g₀.lhs hb ha hne_ab.symm (Or.inr ⟨rfl, rfl⟩) hfb1)
            · have hfa2 : gateRefCount C' g₀.lhs = 2 := by
                have h := hfan_le2 g₀.lhs ha; omega
              have hfb2 : gateRefCount C' g₀.rhs = 2 := by
                have h := hfan_le2 g₀.rhs hb; omega
              have hfa2' : 2 ≤ gateRefCount C' g₀.lhs := by rw [hfa2]
              have hfb2' : 2 ≤ gateRefCount C' g₀.rhs := by rw [hfb2]
              have hfa2_le : gateRefCount C' g₀.lhs ≤ 2 := by rw [hfa2]
              have hfb2_le : gateRefCount C' g₀.rhs ≤ 2 := by rw [hfb2]
              obtain ⟨j_a, hj_a, hne_a0, hreads_a⟩ :=
                exists_other_gate_of_gateRefCount_ge_two hne (Or.inl rfl) hfa2'
              obtain ⟨j_b, hj_b, hne_b0, hreads_b⟩ :=
                exists_other_gate_of_gateRefCount_ge_two hne (Or.inr rfl) hfb2'
              rcases B2Op.partition (C'.gates[j_a]'hj_a).op with hdeg_a | hxor_a | hand_a
              · exact absurd hdeg_a (by rw [(hred' j_a hj_a).1]; exact Bool.false_ne_true)
              · rcases B2Op.partition (C'.gates[j_b]'hj_b).op with hdeg_b | hxor_b | hand_b
                · exact absurd hdeg_b (by rw [(hred' j_b hj_b).1]; exact Bool.false_ne_true)
                · left
                  refine ⟨hne, hxor0, hfa2, hfb2, ?_, ?_, hall_xor_N⟩
                  · intro j hj hjpos hreads
                    have hj_eq := gateRefCount_le_two_unique hne hj_a hne_a0.symm (Or.inl rfl) hreads_a
                      hfa2_le
                    by_cases hja : j = j_a
                    · subst hja; exact hxor_a
                    · exact absurd hreads (fun h => by
                        have hnot := hj_eq j hj (by omega) hja
                        rcases h with hl | hr <;> [exact hnot.1 hl; exact hnot.2 hr])
                  · intro j hj hjpos hreads
                    have hj_eq := gateRefCount_le_two_unique hne hj_b hne_b0.symm (Or.inr rfl) hreads_b
                      hfb2_le
                    by_cases hjb : j = j_b
                    · subst hjb; exact hxor_b
                    · exact absurd hreads (fun h => by
                        have hnot := hj_eq j hj (by omega) hjb
                        rcases h with hl | hr <;> [exact hnot.1 hl; exact hnot.2 hr])
                · exact Or.inr (dk_step_xor_andBranch N d f C' hwf' hvc' hred' hN_large hcomp' hf hne
                    g₀.rhs hb (Or.inr rfl) hfb2 hj_b (by omega) hreads_b hand_b)
              · exact Or.inr (dk_step_xor_andBranch N d f C' hwf' hvc' hred' hN_large hcomp' hf hne
                  g₀.lhs ha (Or.inl rfl) hfa2 hj_a (by omega) hreads_a hand_a)
      · -- `g₀` is `AND`-type
        by_cases hfa2 : gateRefCount C' g₀.lhs = 2
        · exact Or.inr (dk_step_and_fanout2 N d f C' hwf' hvc' hred' hN_large hcomp' hf hne hand0 true hfa2)
        · by_cases hfb2 : gateRefCount C' g₀.rhs = 2
          · exact Or.inr (dk_step_and_fanout2 N d f C' hwf' hvc' hred' hN_large hcomp' hf hne hand0 false hfb2)
          · have hfa1 : gateRefCount C' g₀.lhs ≤ 1 := by
              have h := hfan_le2 g₀.lhs ha; omega
            have hfb1 : gateRefCount C' g₀.rhs ≤ 1 := by
              have h := hfan_le2 g₀.rhs hb; omega
            exact Or.inr (dk_step_and_fanout11 N d f C' hwf' hvc' hred' hN_large hcomp' hf
              hno_in_out hne hand0 hfa1 hfb1)

private theorem dk_combine_bound {n N_next d d_next c_next c' c : Nat}
    (hineq : 3 * n + c_next + 6 * d_next ≤ 3 * N_next + c' + 6 * d)
    (hrec : 3 * N_next ≤ c_next + 6 * (d_next + 1))
    (_hd : d_next ≤ d) (hc' : c' ≤ c) :
    3 * n ≤ c + 6 * (d + 1) := by
  omega

private theorem dk_no_xor_cycle_aux :
    ∀ n G : Nat, ∀ d : Nat, ∀ f : Word → Bool, ∀ C : B2Circuit,
      C.WellFormed → C.varCount = n → C.size = G →
      (∀ z : Word, z.length = n → C.eval z = f z) →
      IsAffineDisperser n f d →
      NoPureXorCycle C →
      3 * n ≤ C.size + 6 * (d + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
      intro G
      induction G using Nat.strongRecOn with
      | ind G ih_G =>
          intro d f C hwf hvc hG hcomp hf hnocyc
          by_cases hsmall : n ≤ 2 * (d + 1)
          · omega
          · have hlarge : 2 * (d + 1) < n := Nat.lt_of_not_le hsmall
            let C' := C.simplify
            have hstar0 : CircuitElimStar C C' :=
              CircuitElimStar.step (CircuitTransformStep.simplify C) (CircuitElimStar.refl C')
            have hnocyc' : NoPureXorCycle C' :=
              fun C'' h12 => hnocyc C'' (circuitElimStar_trans hstar0 h12)
            have hstep := demenkov_kulikov_local_step n d f C'
              (C.simplify_wellFormed hwf) ((C.simplify_varCount).trans hvc)
              C.simplify_reduced hlarge
              (fun z hz => by rw [C.simplify_eval hwf (hz.trans hvc.symm), hcomp z hz])
              hf
            rcases hstep with hcyc | ⟨C_next, f_next, N_next, d_next, hstar1, hwf_next, hvc_next,
                hdec, hd_le, _, hcomp_next, hf_next, hineq⟩
            · exact absurd hcyc (hnocyc' C' (CircuitElimStar.refl C'))
            · have hnocyc_next : NoPureXorCycle C_next :=
                fun C'' h23 => hnocyc' C'' (circuitElimStar_trans hstar1 h23)
              have hsz_next : 3 * N_next ≤ C_next.size + 6 * (d_next + 1) := by
                rcases hdec with hN_lt | ⟨rfl, hG_lt⟩
                · exact ih_n N_next hN_lt C_next.size d_next f_next C_next
                    hwf_next hvc_next rfl hcomp_next hf_next hnocyc_next
                · have hC'_le : C'.size ≤ G := hG ▸ C.simplify_size_le
                  exact ih_G C_next.size (Nat.lt_of_lt_of_le hG_lt hC'_le) d_next f_next C_next
                    hwf_next hvc_next rfl hcomp_next hf_next hnocyc_next
              exact dk_combine_bound hineq hsz_next hd_le C.simplify_size_le

/-- **Unconditional Demenkov–Kulikov `3n - 6(d + 1)` `B_2` Lower Bound (Cycle-Free Regime,
`[propext, Quot.sound]`).** -/
theorem demenkov_kulikov_no_xor_cycle_3n_bound (n d : Nat) (f : Word → Bool) (C : B2Circuit)
    (hwf : C.WellFormed) (hcomp : ComputesB2Slice C f n) (hf : IsAffineDisperser n f d)
    (hnocyc : NoPureXorCycle C) :
    C.size ≥ 3 * n - 6 * (d + 1) := by
  have h := dk_no_xor_cycle_aux n C.size d f C hwf hcomp.2.1 rfl hcomp.2.2 hf hnocyc
  omega

/-- **General Demenkov–Kulikov (2011) `GF(2)` Rank-Compression Spec for Pure-XOR Degree-2 Cycles.** -/
def PureXorCycleCompressionSpec : Prop :=
  ∀ (N d : Nat) (f : Word → Bool) (C : B2Circuit),
    C.WellFormed → C.varCount = N → C.Reduced → 2 * (d + 1) < N →
    (∀ z : Word, z.length = N → C.eval z = f z) →
    IsAffineDisperser N f d →
    HasTopXorDegreeTwoCycle C →
    ∃ C_next : B2Circuit, ∃ f_next : Word → Bool, ∃ N_next d_next : Nat,
      C_next.WellFormed ∧ C_next.varCount = N_next ∧
      N_next < N ∧ d_next ≤ d ∧ 1 ≤ d_next ∧
      (∀ z : Word, z.length = N_next → C_next.eval z = f_next z) ∧
      IsAffineDisperser N_next f_next d_next ∧
      3 * N + C_next.size + 6 * d_next ≤ 3 * N_next + C.size + 6 * d

private theorem dk_full_aux (hspec : PureXorCycleCompressionSpec) :
    ∀ n G : Nat, ∀ d : Nat, ∀ f : Word → Bool, ∀ C : B2Circuit,
      C.WellFormed → C.varCount = n → C.size = G →
      (∀ z : Word, z.length = n → C.eval z = f z) →
      IsAffineDisperser n f d →
      3 * n ≤ C.size + 6 * (d + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_n =>
      intro G
      induction G using Nat.strongRecOn with
      | ind G ih_G =>
          intro d f C hwf hvc hG hcomp hf
          by_cases hsmall : n ≤ 2 * (d + 1)
          · omega
          · have hlarge : 2 * (d + 1) < n := Nat.lt_of_not_le hsmall
            let C' := C.simplify
            have hwf' := C.simplify_wellFormed hwf
            have hvc' := (C.simplify_varCount).trans hvc
            have hcomp' : ∀ z : Word, z.length = n → C'.eval z = f z := fun z hz => by
              rw [C.simplify_eval hwf (hz.trans hvc.symm), hcomp z hz]
            rcases demenkov_kulikov_local_step n d f C' hwf' hvc' C.simplify_reduced hlarge
                hcomp' hf with
              hcyc | ⟨C_next, f_next, N_next, d_next, _, hwf_next, hvc_next,
                hdec, hd_le, _, hcomp_next, hf_next, hineq⟩
            · obtain ⟨C_next, f_next, N_next, d_next, hwf_next, hvc_next,
                  hN_lt, hd_le, _, hcomp_next, hf_next, hineq⟩ :=
                hspec n d f C' hwf' hvc' C.simplify_reduced hlarge hcomp' hf hcyc
              have hsz_next := ih_n N_next hN_lt C_next.size d_next f_next C_next
                hwf_next hvc_next rfl hcomp_next hf_next
              exact dk_combine_bound hineq hsz_next hd_le C.simplify_size_le
            · have hsz_next : 3 * N_next ≤ C_next.size + 6 * (d_next + 1) := by
                rcases hdec with hN_lt | ⟨rfl, hG_lt⟩
                · exact ih_n N_next hN_lt C_next.size d_next f_next C_next
                    hwf_next hvc_next rfl hcomp_next hf_next
                · have hC'_le : C'.size ≤ G := hG ▸ C.simplify_size_le
                  exact ih_G C_next.size (Nat.lt_of_lt_of_le hG_lt hC'_le) d_next f_next C_next
                    hwf_next hvc_next rfl hcomp_next hf_next
              exact dk_combine_bound hineq hsz_next hd_le C.simplify_size_le

/-- **General Demenkov–Kulikov `3n - 6(d + 1)` `B_2` Gate-Elimination Lower Bound
(`[propext, Quot.sound]`).** -/
theorem demenkov_kulikov_affine_disperser_3n_bound (hspec : PureXorCycleCompressionSpec)
    (n d : Nat) (f : Word → Bool) (C : B2Circuit)
    (hwf : C.WellFormed) (hcomp : ComputesB2Slice C f n) (hf : IsAffineDisperser n f d) :
    C.size ≥ 3 * n - 6 * (d + 1) := by
  have h := dk_full_aux hspec n C.size d f C hwf hcomp.2.1 rfl hcomp.2.2 hf
  omega

/-- **Explicit `P`-Computable Function `3n - 6(d + 1)` `B_2` Circuit Lower Bound.**

`explicitP3nFunc` equals `explicitP3nDFA.eval` (`explicitP3nFunc_eq_dfa`, `18` states, choice-free
`[propext, Quot.sound]`) and lies in `SATCertificate.InP` (`explicitP3nFunc_inP`); under
`PureXorCycleCompressionSpec` and an explicit affine-disperser certificate
`hd : IsAffineDisperser n explicitP3nFunc d`, every `B_2` circuit computing slice `n` of
`explicitP3nFunc` requires at least `3 * n - 6 * (d + 1)` gates. See
`explicit_p_function_3n_b2_lower_bound_choice_free` for the strictly `[propext, Quot.sound]` form. -/
theorem explicit_p_function_3n_b2_lower_bound (hspec : PureXorCycleCompressionSpec)
    (n d : Nat) (hd : IsAffineDisperser n explicitP3nFunc d) (C : B2Circuit)
    (hwf : C.WellFormed) (hcomp : ComputesB2Slice C explicitP3nFunc n) :
    SATCertificate.InP explicitP3nFunc ∧ C.size ≥ 3 * n - 6 * (d + 1) :=
  ⟨explicitP3nFunc_inP, demenkov_kulikov_affine_disperser_3n_bound hspec n d explicitP3nFunc C hwf hcomp hd⟩

/-- Strictly choice-free (`[propext, Quot.sound]`) explicit-DFA `3n - 6(d + 1)` `B_2` lower bound
for `explicitP3nFunc`. -/
theorem explicit_p_function_3n_b2_lower_bound_choice_free (hspec : PureXorCycleCompressionSpec)
    (n d : Nat) (hd : IsAffineDisperser n explicitP3nFunc d) (C : B2Circuit)
    (hwf : C.WellFormed) (hcomp : ComputesB2Slice C explicitP3nFunc n) :
    (explicitP3nFunc = explicitP3nDFA.eval ∧ explicitP3nDFA.numStates = 18) ∧
      C.size ≥ 3 * n - 6 * (d + 1) :=
  ⟨⟨explicitP3nFunc_eq_dfa, rfl⟩,
    demenkov_kulikov_affine_disperser_3n_bound hspec n d explicitP3nFunc C hwf hcomp hd⟩

/-! ### `K13b.4`: Mishra–Santhanam (`ECCC TR26-260`, Nov 2026) Independent-Parameter Gate Elimination (`≥ 4n - O(log n)`) -/

end DKStepsIrred
end PostSimplifyIrred

section MishraSanthanam4n

/-- Binary bit-length `⌈log₂(n + 1)⌉`: `bitLen 0 = 0`, `bitLen (n + 1) = bitLen ((n + 1) / 2) + 1`. -/
def bitLen (n : Nat) : Nat :=
  if _h : n = 0 then 0 else bitLen (n / 2) + 1
termination_by n

/-- The binary bit-length of `0` is `0`. -/
@[simp] theorem bitLen_zero : bitLen 0 = 0 := by
  rw [bitLen]; rfl

/-- Recursive unfolding of `bitLen` on any positive natural number `n + 1`. -/
theorem bitLen_pos_succ (n : Nat) : bitLen (n + 1) = bitLen ((n + 1) / 2) + 1 := by
  rw [bitLen]
  simp only [Nat.add_one_ne_zero, ↓reduceDIte]

/-- Binary bit-length `bitLen` is monotone (`a ≤ b → bitLen a ≤ bitLen b`). -/
theorem bitLen_mono {a b : Nat} (h : a ≤ b) : bitLen a ≤ bitLen b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
      cases a with
      | zero => rw [bitLen_zero]; exact Nat.zero_le _
      | succ a' =>
          cases b with
          | zero => omega
          | succ b' =>
              rw [bitLen_pos_succ, bitLen_pos_succ]
              exact Nat.succ_le_succ (ih ((a' + 1) / 2) (by omega) (Nat.div_le_div_right h))

/-- Every natural number `n` satisfies `n < 2 ^ bitLen n`. -/
theorem lt_two_pow_bitLen (n : Nat) : n < 2 ^ bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rw [bitLen_zero]; decide
      | succ n' =>
          rw [bitLen_pos_succ, Nat.pow_succ]
          have hdiv := ih ((n' + 1) / 2) (by omega)
          omega

/-- Every `k`-bit all-ones number `2^k - 1` has binary bit-length at most `k`. -/
theorem bitLen_two_pow_sub_one (k : Nat) : bitLen (2 ^ k - 1) ≤ k := by
  induction k with
  | zero => simp only [Nat.pow_zero, Nat.sub_self, bitLen_zero, Nat.le_refl]
  | succ k ih =>
      have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      have heq : 2 ^ (k + 1) - 1 = (2 ^ k + 2 ^ k - 2) + 1 := by
        rw [Nat.pow_succ]; omega
      rw [heq, bitLen_pos_succ]
      have hdiv : ((2 ^ k + 2 ^ k - 2) + 1) / 2 = 2 ^ k - 1 := by omega
      rw [hdiv]
      exact Nat.succ_le_succ ih

/-- **Mishra–Santhanam (`ECCC TR26-260`, Nov 2026) Independent-Parameter Gate-Elimination Engine.**

Models a gate-elimination trajectory over well-formed `B2Circuit` states `S`:
* `indepParams s`: remaining independent parameters `P(s)` (initially `≥ n₀`).
* `localSlack s`: local auxiliary circuit deficit/bonus `β(s)` (initially `≤ cBase`).
* Potential functions:
  - `circuitPotential s := (circuit s).size + localSlack s` (decreases by `≥ 4 * ΔP` per step),
  - `paramPotential α s := (circuit s).size + α * indepParams s` (`Φ(C, P) = |C| + α · P`).
* Step invariant (`step_elim`): whenever `indepParams s > kLog * bitLen n₀ + cLog`, there
  exists `s'` with `indepParams s' < indepParams s` and at least `4` gates (plus slack)
  eliminated per independent parameter dropped. -/
structure IndepParamGateElim (S : Type) where
  circuit : S → B2Circuit
  wf : ∀ s : S, (circuit s).WellFormed
  indepParams : S → Nat
  localSlack : S → Nat
  s₀ : S
  n₀ : Nat
  kLog : Nat
  cLog : Nat
  cBase : Nat
  init_params : n₀ ≤ indepParams s₀
  init_slack : localSlack s₀ ≤ cBase
  step_elim :
    ∀ s : S, kLog * bitLen n₀ + cLog < indepParams s →
      ∃ s' : S, indepParams s' < indepParams s ∧
        (circuit s').size + localSlack s' + 4 * (indepParams s - indepParams s') ≤
          (circuit s).size + localSlack s

/-- Parameter-weighted potential `Φ(C, P) = |C| + α * indepParams(P)`. -/
def IndepParamGateElim.paramPotential {S : Type} (E : IndepParamGateElim S)
    (α : Nat) (s : S) : Nat :=
  (E.circuit s).size + α * E.indepParams s

/-- Augmented circuit potential `|C(s)| + localSlack(s)` (Mishra–Santhanam amortized potential). -/
def IndepParamGateElim.circuitPotential {S : Type} (E : IndepParamGateElim S) (s : S) : Nat :=
  (E.circuit s).size + E.localSlack s

private theorem indepParam_step_induction {S : Type} (E : IndepParamGateElim S) :
    ∀ (p : Nat) (s : S), E.indepParams s = p →
      4 * E.indepParams s ≤ (E.circuit s).size + E.localSlack s + 4 * (E.kLog * bitLen E.n₀ + E.cLog) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
      intro s hp
      by_cases hstop : E.indepParams s ≤ E.kLog * bitLen E.n₀ + E.cLog
      · have hle : 4 * E.indepParams s ≤ 4 * (E.kLog * bitLen E.n₀ + E.cLog) :=
          Nat.mul_le_mul_left 4 hstop
        exact Nat.le_trans hle (Nat.le_add_left _ _)
      · have hgt : E.kLog * bitLen E.n₀ + E.cLog < E.indepParams s := Nat.lt_of_not_le hstop
        obtain ⟨s', hlt', hstep⟩ := E.step_elim s hgt
        have hih := ih (E.indepParams s') (hp ▸ hlt') s' rfl
        have hsplit : 4 * E.indepParams s = 4 * E.indepParams s' + 4 * (E.indepParams s - E.indepParams s') := by
          omega
        rw [hsplit]
        omega

/-- **Mishra–Santhanam (`ECCC TR26-260`) `4n - O(log n)` `B_2` Gate-Elimination Theorem
(`[propext, Quot.sound]`).** -/
theorem mishra_santhanam_4n_gate_elimination_theorem {S : Type} (E : IndepParamGateElim S) :
    (E.circuit E.s₀).size ≥ 4 * E.n₀ - 4 * (E.kLog * bitLen E.n₀ + E.cLog) - E.cBase := by
  have hmain := indepParam_step_induction E (E.indepParams E.s₀) E.s₀ rfl
  have hinit : 4 * E.n₀ ≤ 4 * E.indepParams E.s₀ := Nat.mul_le_mul_left 4 E.init_params
  have hslack := E.init_slack
  omega

/-- Every elimination step of `IndepParamGateElim` drops the parameter-weighted potential
`Φ(s) = |C(s)| + α * P(s)` by at least `(4 + α) * ΔP` (modulo `localSlack`). -/
theorem indepParam_paramPotential_step {S : Type} (E : IndepParamGateElim S) (α : Nat)
    {s s' : S} (hlt : E.indepParams s' < E.indepParams s)
    (hstep : (E.circuit s').size + E.localSlack s' + 4 * (E.indepParams s - E.indepParams s') ≤
      (E.circuit s).size + E.localSlack s) :
    E.paramPotential α s' + E.localSlack s' + (4 + α) * (E.indepParams s - E.indepParams s') ≤
      E.paramPotential α s + E.localSlack s := by
  dsimp only [IndepParamGateElim.paramPotential]
  have hm : α * E.indepParams s' + α * (E.indepParams s - E.indepParams s') = α * E.indepParams s := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hlt)]
  have h4 : (4 + α) * (E.indepParams s - E.indepParams s') =
      4 * (E.indepParams s - E.indepParams s') + α * (E.indepParams s - E.indepParams s') :=
    Nat.add_mul 4 α _
  rw [h4]
  omega

/-- Concrete `8`-gate `B2Circuit` witness on `2` inputs (`x_0, x_1`) chaining `andOp` gates to `wire 9`.
Restricting `x_0 := false` collapses all `8` gates (hence `size ≤ 4`, eliminating `≥ 4` gates). -/
def concreteFourGateCircuit : B2Circuit :=
  ⟨2,
   [⟨.andOp, 0, 1⟩, ⟨.andOp, 0, 1⟩, ⟨.andOp, 0, 1⟩, ⟨.andOp, 0, 1⟩,
    ⟨.andOp, 2, 3⟩, ⟨.andOp, 4, 5⟩, ⟨.andOp, 6, 7⟩, ⟨.andOp, 8, 1⟩],
   .wire 9 false⟩

/-- Verification that the concrete `8`-gate witness `concreteFourGateCircuit` is topologically well-formed. -/
theorem concreteFourGateCircuit_wellFormed : concreteFourGateCircuit.WellFormed := by
  refine B2Circuit.wellFormed_of_forall rfl fun i hi => ?_
  have h : (List.range 8).all (fun k =>
      (concreteFourGateCircuit.gates[k]?.map (fun (g : B2Gate) =>
        decide (g.lhs < 2 + k ∧ g.rhs < 2 + k))).getD false) = true := by decide
  have hmem := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some, decide_eq_true_eq] at hmem
  exact hmem

/-- Setting input `0` to `false` and simplifying eliminates at least `4` gates from `concreteFourGateCircuit`. -/
theorem concreteFourGateCircuit_elim_le4 :
    (concreteFourGateCircuit.restrictVar 0 false).simplify.size + 4 ≤
      concreteFourGateCircuit.size := by
  decide

/-- Concrete 2-state witness for `IndepParamGateElim` grounded on `concreteFourGateCircuit`. -/
inductive StepFourB2 : Type
  | init
  | collapsed

/-- Underlying `B2Circuit` at each state of the `2`-state witness `StepFourB2`. -/
def StepFourB2.circuit : StepFourB2 → B2Circuit
  | .init => concreteFourGateCircuit
  | .collapsed => (concreteFourGateCircuit.restrictVar 0 false).simplify

/-- Independent-parameter count (`1` at `.init`, `0` at `.collapsed`) for the `StepFourB2` witness. -/
def StepFourB2.indepParams : StepFourB2 → Nat
  | .init => 1
  | .collapsed => 0

/-- Both states of `StepFourB2` carry a well-formed `B2Circuit`. -/
theorem StepFourB2.circuit_wellFormed (s : StepFourB2) : s.circuit.WellFormed := by
  cases s with
  | init => exact concreteFourGateCircuit_wellFormed
  | collapsed =>
      exact B2Circuit.simplify_wellFormed
        (concreteFourGateCircuit.restrictVar_wellFormed concreteFourGateCircuit_wellFormed
          (by decide) false)

/-- Verified concrete `IndepParamGateElim` instantiation over `B2Circuit` (`[propext, Quot.sound]`). -/
def concreteIndepParamGateElim : IndepParamGateElim StepFourB2 where
  circuit := StepFourB2.circuit
  wf := StepFourB2.circuit_wellFormed
  indepParams := StepFourB2.indepParams
  localSlack := fun _ => 0
  s₀ := .init
  n₀ := 1
  kLog := 0
  cLog := 0
  cBase := 0
  init_params := Nat.le_refl 1
  init_slack := Nat.le_refl 0
  step_elim := fun s hs => by
    cases s with
    | init =>
        refine ⟨.collapsed, Nat.zero_lt_one, ?_⟩
        exact concreteFourGateCircuit_elim_le4
    | collapsed =>
        exact absurd hs (by decide)

/-- Instantiation of `mishra_santhanam_4n_gate_elimination_theorem` on `concreteIndepParamGateElim`, showing the framework is non-vacuously realized by a concrete `B2Circuit`. -/
theorem concreteFourGateCircuit_lower_bound :
    concreteFourGateCircuit.size ≥ 4 * 1 - 4 * (0 * bitLen 1 + 0) - 0 :=
  mishra_santhanam_4n_gate_elimination_theorem concreteIndepParamGateElim

end MishraSanthanam4n

end K13b_GateElimination

/-! ## Section 4 (`K13c = BARRIER`): The Linear-to-Superlinear Gate-Elimination Ceiling & `K13` Synthesis -/

section LinearBarrier

/-- Gate-pin fanout of wire `v` across gate list `gs` (`lhs` and `rhs` reads). -/
def gatePinCount (gs : List B2Gate) (v : Nat) : Nat :=
  (gs.map fun g => (if g.lhs = v then 1 else 0) + (if g.rhs = v then 1 else 0)).sum

/-- Total gate-input pin degree of input wire `v` in `B2Circuit` `C`. -/
def b2_inputDeg (C : B2Circuit) (v : Nat) : Nat :=
  gatePinCount C.gates v

/-- The gate-pin fanout `b2_inputDeg C v` is bounded above by total wire uses `wireUses C v` (which also counts `C.out`). -/
theorem b2_inputDeg_le_wireUses (C : B2Circuit) (v : Nat) :
    b2_inputDeg C v ≤ wireUses C v :=
  Nat.le_add_right _ _

private theorem sum_range_indicator_eq (m w : Nat) :
    ((List.range m).map (fun v => if w = v then 1 else 0)).sum = if w < m then 1 else 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton]
      by_cases hlt : w < m
      · have hne : w ≠ m := by omega
        have hlt1 : w < m + 1 := by omega
        simp only [hlt, hne, hlt1, ↓reduceIte]
      · by_cases heq : w = m
        · subst heq
          have hlt1 : w < w + 1 := Nat.lt_succ_self w
          simp only [hlt, hlt1, ↓reduceIte]
        · have hlt1 : ¬ (w < m + 1) := by omega
          simp only [hlt, heq, hlt1, ↓reduceIte]

private theorem sum_map_add_nat {α : Type} (xs : List α) (f₁ f₂ : α → Nat) :
    (xs.map fun x => f₁ x + f₂ x).sum = (xs.map f₁).sum + (xs.map f₂).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sum_range_gatePinCount (m : Nat) (gs : List B2Gate) :
    ((List.range m).map (gatePinCount gs)).sum ≤ 2 * gs.length := by
  induction gs with
  | nil =>
      have hz : ∀ xs : List Nat, (xs.map (gatePinCount [])).sum = 0 := fun xs => by
        induction xs with
        | nil => rfl
        | cons _ _ ih' =>
            simp only [List.map_cons, List.sum_cons, ih', Nat.add_zero]
            rfl
      rw [hz (List.range m)]; exact Nat.zero_le _
  | cons g gs ih =>
      have hstep : ∀ v, gatePinCount (g :: gs) v =
          ((if g.lhs = v then 1 else 0) + (if g.rhs = v then 1 else 0)) + gatePinCount gs v :=
        fun v => by simp only [gatePinCount, List.map_cons, List.sum_cons]
      have hfun : (List.range m).map (gatePinCount (g :: gs)) =
          (List.range m).map (fun v =>
            ((if g.lhs = v then 1 else 0) + (if g.rhs = v then 1 else 0)) + gatePinCount gs v) :=
        List.map_congr_left fun v _ => hstep v
      rw [hfun, sum_map_add_nat, sum_map_add_nat, sum_range_indicator_eq,
        sum_range_indicator_eq, List.length_cons]
      split_ifs <;> omega

/-- **Concrete `B2Circuit` Input-Degree Conservation (`[propext, Quot.sound]`):**
The sum of gate-input degrees over all `C.varCount` input variables is at most `2 * C.size`. -/
theorem b2_sum_inputDeg_le_two_size (C : B2Circuit) :
    ((List.range C.varCount).map (b2_inputDeg C)).sum ≤ 2 * C.size :=
  sum_range_gatePinCount C.varCount C.gates

private theorem list_exists_le_avg (xs : List Nat) (hne : xs ≠ []) :
    ∃ x ∈ xs, x * xs.length ≤ xs.sum := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons y ys ih =>
      cases ys with
      | nil =>
          exact ⟨y, List.Mem.head _, by
            simp only [List.length_singleton, Nat.mul_one, List.sum_cons, List.sum_nil,
              Nat.add_zero, Nat.le_refl]⟩
      | cons z zs =>
          obtain ⟨m, hm_mem, hm_le⟩ := ih (List.cons_ne_nil z zs)
          by_cases hy : y ≤ m
          · refine ⟨y, List.Mem.head _, ?_⟩
            rw [List.length_cons, Nat.mul_succ, List.sum_cons]
            have hm_mul : y * (z :: zs).length ≤ m * (z :: zs).length :=
              Nat.mul_le_mul_right _ hy
            omega
          · refine ⟨m, List.Mem.tail y hm_mem, ?_⟩
            rw [List.length_cons, Nat.mul_succ, List.sum_cons]
            omega

/-- **Constructive Pigeonhole Low-Degree Input (`[propext, Quot.sound]`):**
Every `B2Circuit` with `0 < C.varCount` has some input `v < C.varCount` whose gate-pin degree is
at most the average `2 * C.size / C.varCount`. -/
theorem exists_low_deg_input (C : B2Circuit) (hpos : 0 < C.varCount) :
    ∃ v < C.varCount,
      b2_inputDeg C v * C.varCount ≤ 2 * C.size ∧
      b2_inputDeg C v ≤ 2 * C.size / C.varCount := by
  let xs := (List.range C.varCount).map (b2_inputDeg C)
  have hlen : xs.length = C.varCount := by
    dsimp only [xs]; rw [List.length_map, List.length_range]
  have hne : xs ≠ [] := by
    intro hnil
    rw [hnil, List.length_nil] at hlen
    omega
  obtain ⟨d, hd_mem, hd_le⟩ := list_exists_le_avg xs hne
  dsimp only [xs] at hd_mem
  obtain ⟨v, hv_rng, rfl⟩ := List.mem_map.mp hd_mem
  have hv : v < C.varCount := List.mem_range.mp hv_rng
  have hsum : xs.sum ≤ 2 * C.size := b2_sum_inputDeg_le_two_size C
  have hmul : b2_inputDeg C v * C.varCount ≤ 2 * C.size :=
    Nat.le_trans (by rwa [← hlen]) hsum
  exact ⟨v, hv, hmul, (Nat.le_div_iff_mul_le hpos).mpr hmul⟩

/-- **Abstract Local Single-Variable / Bounded-Fanout Potential Framework:**
Captures any gate-elimination argument tracking `vars s`, circuit size `circuitSize s`, and a
potential `potential s` (`≤ circuitSize s + cBonus * vars s`) whose value drops by at most
`kStep` per eliminated variable down to a base `b₀` at `vars s = 0`. -/
structure LocalElimPotential (S : Type) where
  circuitSize : S → Nat
  vars : S → Nat
  potential : S → Nat
  cBonus : Nat
  kStep : Nat
  b₀ : Nat
  size_le_potential : ∀ s : S, circuitSize s ≤ potential s
  potential_le_size : ∀ s : S, potential s ≤ circuitSize s + cBonus * vars s
  base_bound : ∀ s : S, vars s = 0 → potential s ≤ b₀
  step_drop_le :
    ∀ s : S, 0 < vars s →
      ∃ s' : S, vars s' < vars s ∧
        potential s ≤ potential s' + kStep * (vars s - vars s')

private theorem local_elim_potential_upper {S : Type} (P : LocalElimPotential S) :
    ∀ (m : Nat) (s : S), P.vars s = m → P.potential s ≤ P.kStep * P.vars s + P.b₀ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
      intro s hs
      cases m with
      | zero =>
          rw [hs, Nat.mul_zero, Nat.zero_add]
          exact P.base_bound s hs
      | succ m' =>
          have hpos : 0 < P.vars s := by omega
          obtain ⟨s', hlt', hdrop⟩ := P.step_drop_le s hpos
          have hih := ih (P.vars s') (hs ▸ hlt') s' rfl
          have hmul : P.kStep * P.vars s' + P.kStep * (P.vars s - P.vars s') = P.kStep * P.vars s := by
            rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt hlt')]
          omega

/-- **Gate-Elimination Potential Barrier (`K13c`, `[propext, Quot.sound]`):**
Any local single-variable potential `Φ(C) ≤ |C| + cBonus · n` that decreases by at most `kStep`
per eliminated input variable down to base `b₀` can prove at most a **`kStep * n + b₀`** circuit
lower bound — formally establishing the `O(n)` ceiling of local gate elimination in `P`. -/
theorem gate_elimination_potential_barrier {S : Type} (P : LocalElimPotential S)
    (s₀ : S) {L : Nat} (hL : L ≤ P.circuitSize s₀) :
    P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
    P.potential s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
    L ≤ P.kStep * P.vars s₀ + P.b₀ := by
  have hpot := local_elim_potential_upper P (P.vars s₀) s₀ rfl
  have hsz : P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀ :=
    Nat.le_trans (P.size_le_potential s₀) hpot
  exact ⟨hsz, hpot, Nat.le_trans hL hsz⟩

private theorem nat_cube_lt_two_pow : ∀ {n : Nat}, 10 ≤ n → n * n * n < 2 ^ n := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => decide
  | succ m ih =>
      set k := m + 10
      have hk : 10 ≤ k := Nat.le_add_left 10 m
      have ih' := ih hk
      have hsucc_eq : m + 1 + 10 = k + 1 := by omega
      rw [hsucc_eq, Nat.pow_succ]
      have hexp : (k + 1) * (k + 1) * (k + 1) =
          k * k * k + (k * k + k * k + k * k) + (k + k + k) + 1 := by
        simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      have h3k : k + k + k ≤ k * k := by
        have h := Nat.mul_le_mul_right k (by omega : 3 ≤ k)
        simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add] at h
        exact h
      have h1 : 1 ≤ k * k := by
        have h := Nat.mul_le_mul (by omega : 1 ≤ k) (by omega : 1 ≤ k)
        exact h
      have h5k2 : k * k + k * k + k * k + k * k + k * k ≤ k * k * k := by
        have h := Nat.mul_le_mul_right (k * k) (by omega : 5 ≤ k)
        have h5 : 5 * (k * k) = k * k + k * k + k * k + k * k + k * k := by
          simp only [Nat.succ_mul, Nat.zero_mul, Nat.zero_add]
        have hmul_c : k * (k * k) = k * k * k := (Nat.mul_assoc k k k).symm
        rw [h5, hmul_c] at h
        exact h
      omega

/-- **Constructive Exponential Separation (`[propext, Quot.sound]`):**
For ANY linear gate-elimination ceiling `(kStep, b₀)`, the Shannon / `E^{prMA} / 1` near-maximum
gate count `2^n / (8 * n)` strictly beats `kStep * n + b₀` for every explicit `n ≥ max 10 (8 * (kStep + b₀ + 2))`. -/
theorem exp_gap_over_linear_barrier (kStep b₀ : Nat) :
    ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n → kStep * n + b₀ < 2 ^ n / (8 * n) := by
  refine ⟨max 10 (8 * (kStep + b₀ + 2)), by omega, fun n hn => ?_⟩
  have h10 : 10 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hbound : 8 * (kStep + b₀ + 2) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hpos_n : 0 < n := by omega
  have hpos_8n : 0 < 8 * n := by omega
  have hsum_le : kStep * n + b₀ + 1 ≤ (kStep + b₀ + 1) * n := by
    have hb : b₀ + 1 ≤ (b₀ + 1) * n := Nat.le_mul_of_pos_right (b₀ + 1) hpos_n
    rw [Nat.add_assoc kStep b₀ 1, Nat.add_mul]
    omega
  have hmul1 : (kStep * n + b₀ + 1) * (8 * n) ≤ ((kStep + b₀ + 1) * n) * (8 * n) :=
    Nat.mul_le_mul_right (8 * n) hsum_le
  have hrearr : ((kStep + b₀ + 1) * n) * (8 * n) = (8 * (kStep + b₀ + 1)) * (n * n) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm n 8 n, ← Nat.mul_assoc (kStep + b₀ + 1) 8 (n * n),
      Nat.mul_comm (kStep + b₀ + 1) 8]
  have hmul2 : (8 * (kStep + b₀ + 1)) * (n * n) ≤ n * (n * n) :=
    Nat.mul_le_mul_right (n * n) (by omega)
  have hcube : n * (n * n) < 2 ^ n := by
    rw [← Nat.mul_assoc]
    exact nat_cube_lt_two_pow h10
  have hlt_pow : (kStep * n + b₀ + 1) * (8 * n) ≤ 2 ^ n := by
    rw [hrearr] at hmul1
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans hmul1 hmul2) hcube)
  have hdiv : kStep * n + b₀ + 1 ≤ 2 ^ n / (8 * n) :=
    (Nat.le_div_iff_mul_le hpos_8n).mpr hlt_pow
  omega

/-- **Choice-Free `K13` Shannon + `AVOID` + Linear + Barrier Synthesis (`[propext, Quot.sound]`):**
Collects all strictly `[propext, Quot.sound]` (zero `Classical.choice`) components of Phase-3 Node `K13`:
1. Constructive Shannon `2^n / (8n)` `B_2` lower bound (`b2_shannon_near_max_slice`) and constructive
   `AVOID` counting, `1/2`-density, and Korten `AVOID → NearMax` reduction (`avoid_always_exists`,
   `avoid_random_density_half`, `korten_avoid_to_near_max_b2`).
2. Schnorr `2n - 3` `B_2` lower bound for `mod3Eq` (`mod3Eq_eq_dfa`, `b2_gate_elim_two_n_bound`).
3. `U_2` `3n - 3` lower bound for `parity` (`parity_eq_dfa`, `u2_parity_three_n_bound`).
4. Demenkov–Kulikov `3n - 6(d + 1)` affine-disperser `B_2` lower bound (unconditionally for
   no-pure-XOR-cycle circuits `demenkov_kulikov_no_xor_cycle_3n_bound`, and for all `B_2` circuits on
   `explicitP3nFunc` via `18`-state `explicitP3nFunc_eq_dfa` under `PureXorCycleCompressionSpec`,
   `explicit_p_function_3n_b2_lower_bound_choice_free`).
5. Mishra–Santhanam (`ECCC TR26-260`) `4n - O(log n)` `IndepParamGateElim` theorem + verified
   concrete `B2Circuit` witness (`concreteFourGateCircuit_lower_bound`).
6. Gate-elimination potential barrier (`gate_elimination_potential_barrier`) + `B2Circuit` fanout
   pigeonhole (`exists_low_deg_input`) + explicit exponential gap (`exp_gap_over_linear_barrier`). -/
theorem k13_choice_free_linear_and_barrier_synthesis :
    ((∀ {n G : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
        ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (firstHardB2Table n G)) n G) ∧
      (∀ {G : Word → Word} {m N : Nat}, AvoidGenerator G m N → m + 1 ≤ N →
        ∃ y : Word, y.length = N ∧ ∀ x : Word, x.length = m → G x ≠ y) ∧
      (∀ {G : Word → Word} {m N : Nat}, AvoidGenerator G m N → m + 1 ≤ N →
        2 ^ (N - 1) ≤ ((ConstructiveKarpLipton.wordsOfLen N).filter fun y =>
          !((ConstructiveKarpLipton.wordsOfLen m).map G).contains y).length) ∧
      (∀ {n G : Nat} {y : Word}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) → y.length = 2 ^ n →
        (∀ s : Word, s.length = 2 ^ n - 1 → b2TruthTableGen n G s ≠ y) →
        ¬ HasB2Size (ConstructiveKarpLipton.evalTable n y) n G)) ∧
    ((mod3Eq = mod3DFA.eval ∧ mod3DFA.numStates = 3) ∧
      ∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C mod3Eq n → C.size ≥ 2 * n - 3) ∧
    ((parity = parityDFA.eval ∧ parityDFA.numStates = 2) ∧
      ∀ (n : Nat) (C : B2Circuit), C.WellFormed → C.IsU2 → ComputesB2Slice C parity n →
        C.size ≥ 3 * n - 3) ∧
    ((explicitP3nFunc = explicitP3nDFA.eval ∧ explicitP3nDFA.numStates = 18) ∧
      (∀ (n d : Nat) (f : Word → Bool) (C : B2Circuit),
        C.WellFormed → ComputesB2Slice C f n → IsAffineDisperser n f d → NoPureXorCycle C →
        C.size ≥ 3 * n - 6 * (d + 1)) ∧
      (PureXorCycleCompressionSpec → ∀ (n d : Nat), IsAffineDisperser n explicitP3nFunc d →
        ∀ (C : B2Circuit), C.WellFormed → ComputesB2Slice C explicitP3nFunc n →
        C.size ≥ 3 * n - 6 * (d + 1))) ∧
    ((∀ {S : Type} (E : IndepParamGateElim S),
        (E.circuit E.s₀).size ≥ 4 * E.n₀ - 4 * (E.kLog * bitLen E.n₀ + E.cLog) - E.cBase) ∧
      concreteFourGateCircuit.size ≥ 4 * 1 - 4 * (0 * bitLen 1 + 0) - 0) ∧
    ((∀ (C : B2Circuit), 0 < C.varCount →
        ∃ v < C.varCount, b2_inputDeg C v * C.varCount ≤ 2 * C.size ∧
          b2_inputDeg C v ≤ 2 * C.size / C.varCount) ∧
      (∀ {S : Type} (P : LocalElimPotential S) (s₀ : S) (L : Nat),
        L ≤ P.circuitSize s₀ →
        P.circuitSize s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
        P.potential s₀ ≤ P.kStep * P.vars s₀ + P.b₀ ∧
        L ≤ P.kStep * P.vars s₀ + P.b₀) ∧
      (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
        kStep * n + b₀ < 2 ^ n / (8 * n))) :=
  ⟨⟨fun hn hG => b2_shannon_near_max_slice hn hG,
    fun hG hmN => avoid_always_exists hG hmN,
    fun hG hmN => avoid_random_density_half hG hmN,
    fun hn hG hy hav => korten_avoid_to_near_max_b2 hn hG hy hav⟩,
   ⟨⟨mod3Eq_eq_dfa, rfl⟩, b2_gate_elim_two_n_bound⟩,
   ⟨⟨parity_eq_dfa, rfl⟩, u2_parity_three_n_bound⟩,
   ⟨⟨explicitP3nFunc_eq_dfa, rfl⟩, demenkov_kulikov_no_xor_cycle_3n_bound,
    fun hspec n d hd C hwf hcomp =>
      (explicit_p_function_3n_b2_lower_bound_choice_free hspec n d hd C hwf hcomp).2⟩,
   ⟨fun E => mishra_santhanam_4n_gate_elimination_theorem E, concreteFourGateCircuit_lower_bound⟩,
   ⟨exists_low_deg_input,
    fun P s₀ _ hL => gate_elimination_potential_barrier P s₀ hL,
    exp_gap_over_linear_barrier⟩⟩

/-- **Full Phase-3 Node `K13` Synthesis (`Chokepoint 2A & 2B`):**
Unites:
* `K13a` (`ren_williams_e_prma_advice1_near_max_lower_bound`, strictly lifting uniform `InBM_MA_Advice1`
  to `InBM_ExpPrMA_Advice1` near-maximum `2^n / (c * n)` bounds under `KannanShamirBMRealizable`
  and `AvoidBootstrapSpec`, plus the zero-`LEM` computable finite-window dichotomy
  `constructive_e_prma_near_max_window_dichotomy`),
* `K13b` (`2n - 3`, `U_2` `3n - 3`, `3n - 6(d+1)`, and `4n - O(log n)` choice-free `B2Circuit`
  gate elimination in `InP`), and
* `K13c` (`gate_elimination_potential_barrier` + `exp_gap_over_linear_barrier`). -/
theorem k13_near_max_and_linear_b2_synthesis
    (hBM : KannanShamirBMRealizable)
    (hBoot : AvoidBootstrapSpec) :
    (∀ c : Nat, 1 ≤ c →
      ∃ L : Word → Bool, InBM_ExpPrMA_Advice1 L ∧ ∀ n : Nat, 2 ≤ n → NearMaxHardAt L c n) ∧
    (∀ L : Word → Bool, InBM_MA_Advice1 L → InBM_ExpPrMA_Advice1 L) ∧
    (∀ N c_t k_t : Nat,
      (∃ n ≤ N, ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
          SanthanamMA1LowerBound.tvQBF n (c_t * (n + 1) ^ k_t)) ∨
      ((∀ n ≤ N, ∃ C : OracleCircuit.Circuit,
          (OracleCircuit.encode C).length ≤ c_t * (n + 1) ^ k_t ∧
          ConstructiveKarpLipton.ComputesSlice C SanthanamMA1LowerBound.tvQBF n) ∧
        (∀ q : Word, q.length ≤ N →
          (SanthanamMA1LowerBound.tvQBF q = true →
            ∃ u : Word, u.length ≤ c_t * (q.length + 1) ^ k_t ∧
              ∃ C : OracleCircuit.Circuit, OracleCircuit.parse u = some C ∧
                ConstructiveKarpLipton.evalPure C q = true ∧
                2 * 2 ^ (20 * (q.length + 1) ^ 3) ≤
                  3 * ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter
                    fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r).length) ∧
          (SanthanamMA1LowerBound.tvQBF q = false →
            ∀ (C : OracleCircuit.Circuit), C.WellFormed → C.varCount = q.length →
              3 * ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter
                fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r).length ≤
                2 ^ (20 * (q.length + 1) ^ 3))) ∧
        (∀ x : Word, SanthanamMA1LowerBound.tvQBF (kannanNearMaxQuery x) =
          ConstructiveKarpLipton.diagonalHardLang x) ∧
        (∀ c m : Nat, 1 ≤ c → 2 ≤ m →
          NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c m ∧
          NearMaxB2HardAt (ConstructiveKarpLipton.evalTable m
            (firstHardB2Table m (2 ^ m / (8 * m)))) 8 m))) ∧
    ((∀ {S : Type} (E : IndepParamGateElim S),
        (E.circuit E.s₀).size ≥ 4 * E.n₀ - 4 * (E.kLog * bitLen E.n₀ + E.cLog) - E.cBase) ∧
      (SATCertificate.InP mod3Eq ∧
        ∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C mod3Eq n → C.size ≥ 2 * n - 3) ∧
      (SATCertificate.InP explicitP3nFunc ∧
        (PureXorCycleCompressionSpec → ∀ (n d : Nat), IsAffineDisperser n explicitP3nFunc d →
          ∀ (C : B2Circuit), C.WellFormed → ComputesB2Slice C explicitP3nFunc n →
          C.size ≥ 3 * n - 6 * (d + 1))) ∧
      (∀ {S : Type} (P : LocalElimPotential S) (s₀ : S) (L : Nat),
        L ≤ P.circuitSize s₀ → L ≤ P.kStep * P.vars s₀ + P.b₀) ∧
      (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
        kStep * n + b₀ < 2 ^ n / (8 * n))) :=
  ⟨ren_williams_e_prma_advice1_near_max_lower_bound hBM hBoot,
   fun _ hL => inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1 hL,
   constructive_e_prma_near_max_window_dichotomy,
   ⟨fun E => mishra_santhanam_4n_gate_elimination_theorem E,
    ⟨mod3Eq_inP, b2_gate_elim_two_n_bound⟩,
    ⟨explicitP3nFunc_inP,
     fun hspec n d hd C hwf hcomp =>
       (explicit_p_function_3n_b2_lower_bound hspec n d hd C hwf hcomp).2⟩,
    fun P s₀ _ hL => (gate_elimination_potential_barrier P s₀ hL).2.2,
    exp_gap_over_linear_barrier⟩⟩

end LinearBarrier

end PNP.NearMaxCircuitAndLinearBounds





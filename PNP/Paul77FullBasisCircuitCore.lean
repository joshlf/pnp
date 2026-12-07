/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Full-Basis `B_2` Boolean Circuit Model & Gate-Elimination Infrastructure

First module of the four-module formalization of Wolfgang J. Paul (1977),
*"A `2.5n`-Lower Bound on the Combinational Complexity of Boolean Functions"*,
*SIAM Journal on Computing* **6**(3):427–443, `doi:10.1137/0206030`.

Building directly on the verified full-basis binary circuit model (`B2Op`, `B2Out`,
`B2Gate`, `B2Circuit`, `removeGate`, `dropUnusedGate`, `restrictVar`, `substVar`,
`simplify`, `Reduced`, `partitionDownwardClosed`) from
`PNP.NearMaxCircuitAndLinearBounds`, this module provides the complete structural
machinery required for Paul's `2.5m - O(1)` gate-elimination lower bound over the
full `16`-gate binary basis `B_2`:

1. **Exact `16`-Gate `B_2` Classification (`Section 1`):**
   - Partition of `allB2Ops` into `2` constant operations, `4` unary projections/negations,
     `2` linear (`XOR`/`XNOR`) operations, and `8` non-linear (`AND`-type) operations,
     each with an exact blocking input constant (`andBlockValLeft`, `andBlockValRight`,
     `andBlockOutLeft`, `andBlockOutRight`) forcing the gate output to a constant
     independent of the other input.
   - Exact preservation of gate classes (`isAndType`, `isLinearXor`) under input
     flips and output negations, plus the key non-creation theorem: simplification,
     constant restriction, and variable substitution never turn an `XOR`-type gate
     into an `AND`-type gate.
   - Exhaustive `decide`-verified **Single-Gate Bottleneck Lemma**
     (`b2Op_no_and_xor_bottleneck`): no fixed `B2Op` composed with arbitrary unary
     input/output maps can realize both `a && b` and `a ^^ b`.

2. **Active-Wire Dependency Tracking & Pure-Auxiliary Partitioning (`Section 2`):**
   - Given a list `S : List Nat` of active data variable indices (`< C.varCount`),
     `activeWireTable C S` computes in one topological pass which wires have a
     directed path from at least one `i ∈ S` (`isActiveWire`) versus pure-auxiliary
     wires (`isPureYWire`).
   - `activeGateCount C S` counts active gates (`≤ C.size`), and
     `activeAndGateCount C S` counts active `AND`-type gates.
   - `partitionPureYFirst C S` moves all pure-auxiliary gates ahead of all active
     gates via `partitionDownwardClosed`, preserving `WellFormed`, `eval`, `size`,
     `Reduced`, and `activeGateCount`.
   - Monotonicity of `activeGateCount` and `activeAndGateCount` under `removeGate`,
     `dropUnusedGate`, `simplify`, `restrictVar`, `substVar`, and `substVarByWire`.

3. **Semantics-Preserving Structural Rewrites (`Section 3`):**
   - `replaceGateAt`: surgical single-gate rewrite preserving `WellFormed`, `size`,
     `eval`, and `activeGateCount` when the replacement agrees pointwise on wire `k`.
   - `contractTriangle`: eliminates a `wireUses = 1` active gate `g₁` whose sole
     consumer `g₂` shares an input wire with `g₁` (strictly reducing `activeGateCount`).
   - `cancelXorPair` and `dedupXorPair`: eliminate `XOR` self-cancellation and
     duplicate `XOR` gates on the same unordered wire pair.
   - `moveGateBefore` and `pushXorUp`: reassociate `g₁ = XOR(u, w)` (`wireUses = 1`)
     feeding `h = XOR(g₁, z)` into `(w ⊕ z, u ⊕ ...)` without increasing
     `activeGateCount`, strictly advancing `u`'s consumer index.
   - `moveInputGateFront`: moves any gate reading two input wires ahead of all other
     active gates.
   - `mergeXorH1`, `mergeXorPair`, and `mergeXorReconverge`: local `XOR` network
     contractions strictly reducing `activeGateCount`.

4. **General Wire Substitution & Quantitative Gate-Drop Lemmas (`Section 4`):**
   - `substVarByWire C i w sgn`: substitutes input variable `i` by an arbitrary
     earlier wire `w` (constant or gate wire strictly preceding every gate reading `i`)
     and drops variable `i`, preserving `WellFormed` and exact semantics.
   - Exact active-gate drop bounds for fan-out `≥ 3`, `AND`-blocking cascades,
     constant-wire elimination, and dead-gate pruning.
-/

namespace PNP.Paul77

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Exact `16`-Gate `B_2` Classification & Blocking Constants -/

/-- Exact unary-only (`4` operations) predicate: non-constant yet degenerate. -/
def isStrictUnary (op : B2Op) : Bool :=
  op.isDegenerate && !op.isConst

/-- The `2` constant binary Boolean operations (`false`, `true`). -/
def allConstB2Ops : List B2Op :=
  allB2Ops.filter fun op => op.isConst

/-- The `4` strictly unary binary Boolean operations (`a`, `!a`, `b`, `!b`). -/
def allUnaryB2Ops : List B2Op :=
  allB2Ops.filter fun op => isStrictUnary op

/-- The `2` linear (`XOR`, `XNOR`) binary Boolean operations. -/
def allLinearXorB2Ops : List B2Op :=
  allB2Ops.filter fun op => op.isLinearXor

/-- The `8` non-linear (`AND`-type) binary Boolean operations. -/
def allAndTypeB2Ops : List B2Op :=
  allB2Ops.filter fun op => op.isAndType

/-- Exactly `2` operations in `B_2` are constant. -/
theorem allConstB2Ops_length : allConstB2Ops.length = 2 := by decide

/-- Exactly `4` operations in `B_2` are strictly unary projections/negations. -/
theorem allUnaryB2Ops_length : allUnaryB2Ops.length = 4 := by decide

/-- Exactly `2` operations in `B_2` are linear (`XOR` / `XNOR`). -/
theorem allLinearXorB2Ops_length : allLinearXorB2Ops.length = 2 := by decide

/-- Exactly `8` operations in `B_2` are non-linear (`AND`-type). -/
theorem allAndTypeB2Ops_length : allAndTypeB2Ops.length = 8 := by decide

/-- The four `B_2` classes (`2 + 4 + 2 + 8 = 16`) are pairwise disjoint and exhaustive. -/
theorem b2Op_four_way_partition (op : B2Op) :
    (op.isConst = true ∧ isStrictUnary op = false ∧
      op.isLinearXor = false ∧ op.isAndType = false) ∨
    (op.isConst = false ∧ isStrictUnary op = true ∧
      op.isLinearXor = false ∧ op.isAndType = false) ∨
    (op.isConst = false ∧ isStrictUnary op = false ∧
      op.isLinearXor = true ∧ op.isAndType = false) ∨
    (op.isConst = false ∧ isStrictUnary op = false ∧
      op.isLinearXor = false ∧ op.isAndType = true) := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Constant output forced when the left input of an `AND`-type gate receives its blocking value. -/
def andBlockOutLeft (op : B2Op) : Bool :=
  op.eval op.andFixLeftVal false

/-- Constant output forced when the right input of an `AND`-type gate receives its blocking value. -/
def andBlockOutRight (op : B2Op) : Bool :=
  op.eval false op.andFixRightVal

/-- Setting the left input of an `AND`-type gate to `op.andFixLeftVal` forces output `andBlockOutLeft op`. -/
theorem eval_andFixLeftVal {op : B2Op} (h : op.isAndType = true) (b : Bool) :
    op.eval op.andFixLeftVal b = andBlockOutLeft op := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h b
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Setting the right input of an `AND`-type gate to `op.andFixRightVal` forces output `andBlockOutRight op`. -/
theorem eval_andFixRightVal {op : B2Op} (h : op.isAndType = true) (a : Bool) :
    op.eval a op.andFixRightVal = andBlockOutRight op := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h a
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Fixing the left input of an `AND`-type gate to `op.andFixLeftVal` yields a constant operation. -/
theorem fixLeft_andFixLeftVal_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixLeft op.andFixLeftVal).isConst = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Fixing the right input of an `AND`-type gate to `op.andFixRightVal` yields a constant operation. -/
theorem fixRight_andFixRightVal_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixRight op.andFixRightVal).isConst = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Setting the left input of an `AND`-type gate to its non-blocking value `!op.andFixLeftVal`
makes the output depend faithfully on the right input (`op.eval (!c) false ≠ op.eval (!c) true`). -/
theorem eval_not_andFixLeftVal_varies {op : B2Op} (h : op.isAndType = true) :
    op.eval (!op.andFixLeftVal) false ≠ op.eval (!op.andFixLeftVal) true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Setting the right input of an `AND`-type gate to its non-blocking value `!op.andFixRightVal`
makes the output depend faithfully on the left input. -/
theorem eval_not_andFixRightVal_varies {op : B2Op} (h : op.isAndType = true) :
    op.eval false (!op.andFixRightVal) ≠ op.eval true (!op.andFixRightVal) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Exact evaluation formula for any linear (`XOR`/`XNOR`) `B2Op`. -/
theorem eval_of_isLinearXor {op : B2Op} (h : op.isLinearXor = true) (a b : Bool) :
    op.eval a b = xor (xor a b) op.f00 := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h a b
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Every linear (`XOR`/`XNOR`) operation is symmetric (`op.eval a b = op.eval b a`). -/
theorem isLinearXor_comm {op : B2Op} (h : op.isLinearXor = true) (a b : Bool) :
    op.eval a b = op.eval b a := by
  rw [eval_of_isLinearXor h, eval_of_isLinearXor h, Bool.xor_comm a b]

/-- Diagonalizing an `XOR`/`XNOR` operation produces a constant operation. -/
theorem diagOp_isConst_of_isLinearXor {op : B2Op} (h : op.isLinearXor = true) :
    op.diagOp.isConst = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Fixing either input of a linear (`XOR`/`XNOR`) operation yields a non-constant unary op. -/
theorem fixLeft_not_isConst_of_isLinearXor {op : B2Op} (h : op.isLinearXor = true) (c : Bool) :
    (op.fixLeft c).isConst = false := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h c
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Fixing the right input of a linear (`XOR`/`XNOR`) operation yields a non-constant unary op. -/
theorem fixRight_not_isConst_of_isLinearXor {op : B2Op} (h : op.isLinearXor = true) (c : Bool) :
    (op.fixRight c).isConst = false := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h c
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Flipping the left input preserves `isAndType`. -/
theorem flipLeft_isAndType_eq (op : B2Op) : op.flipLeft.isAndType = op.isAndType := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Flipping the right input preserves `isAndType`. -/
theorem flipRight_isAndType_eq (op : B2Op) : op.flipRight.isAndType = op.isAndType := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Negating the output preserves `isAndType`. -/
theorem negOut_isAndType_eq (op : B2Op) : op.negOut.isAndType = op.isAndType := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Fixing the left input never yields an `AND`-type operation (it is degenerate). -/
theorem fixLeft_isAndType_false (op : B2Op) (c : Bool) :
    (op.fixLeft c).isAndType = false := by
  rcases op with ⟨a, b, c0, d⟩
  cases a <;> cases b <;> cases c0 <;> cases d <;> cases c <;> rfl

/-- Fixing the right input never yields an `AND`-type operation (it is degenerate). -/
theorem fixRight_isAndType_false (op : B2Op) (c : Bool) :
    (op.fixRight c).isAndType = false := by
  rcases op with ⟨a, b, c0, d⟩
  cases a <;> cases b <;> cases c0 <;> cases d <;> cases c <;> rfl

/-- Diagonalizing any operation never yields an `AND`-type operation. -/
theorem diagOp_isAndType_false (op : B2Op) : op.diagOp.isAndType = false := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Flipping the left input preserves `isLinearXor`. -/
theorem flipLeft_isLinearXor_eq (op : B2Op) : op.flipLeft.isLinearXor = op.isLinearXor := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Flipping the right input preserves `isLinearXor`. -/
theorem flipRight_isLinearXor_eq (op : B2Op) : op.flipRight.isLinearXor = op.isLinearXor := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- If `op.dependsOnlyRight = true`, then `op.eval` ignores its left argument. -/
theorem eval_eq_of_dependsOnlyRight {op : B2Op} (h : op.dependsOnlyRight = true)
    (a₁ a₂ b : Bool) : op.eval a₁ b = op.eval a₂ b := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h a₁ a₂ b
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- If `op.dependsOnlyLeft = true`, then `op.eval` ignores its right argument. -/
theorem eval_eq_of_dependsOnlyLeft {op : B2Op} (h : op.dependsOnlyLeft = true)
    (a b₁ b₂ : Bool) : op.eval a b₁ = op.eval a b₂ := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h a b₁ b₂
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- Fixing the left input makes the resulting operation ignore its left argument. -/
theorem dependsOnlyRight_fixLeft (op : B2Op) (c : Bool) :
    (op.fixLeft c).dependsOnlyRight = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> rfl

/-- Fixing the right input makes the resulting operation ignore its right argument. -/
theorem dependsOnlyLeft_fixRight (op : B2Op) (c : Bool) :
    (op.fixRight c).dependsOnlyLeft = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> rfl

/-- Fixing both inputs yields a constant operation (`dependsOnlyLeft = dependsOnlyRight = true`). -/
theorem dependsOnly_fixBoth (op : B2Op) (b c : Bool) :
    ((op.fixLeft b).fixRight c).dependsOnlyRight = true ∧
    ((op.fixLeft b).fixRight c).dependsOnlyLeft = true := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases b <;> cases c <;> decide

/-- If `op.fixLeft c` still depends on its right input, so did `op`. -/
theorem dependsOnlyLeft_false_of_fixLeft {op : B2Op} {c : Bool}
    (h : (op.fixLeft c).dependsOnlyLeft = false) : op.dependsOnlyLeft = false := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> decide

/-- If `op.fixRight c` still depends on its left input, so did `op`. -/
theorem dependsOnlyRight_false_of_fixRight {op : B2Op} {c : Bool}
    (h : (op.fixRight c).dependsOnlyRight = false) : op.dependsOnlyRight = false := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases c <;> decide

/-- Flipping inputs preserves both `dependsOnlyRight` and `dependsOnlyLeft`. -/
theorem dependsOnly_flip (op : B2Op) :
    op.flipLeft.dependsOnlyRight = op.dependsOnlyRight ∧
    op.flipLeft.dependsOnlyLeft = op.dependsOnlyLeft ∧
    op.flipRight.dependsOnlyRight = op.dependsOnlyRight ∧
    op.flipRight.dependsOnlyLeft = op.dependsOnlyLeft := by
  rcases op with ⟨f00, f01, f10, f11⟩
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide

/-- A non-degenerate operation depends genuinely on both its left and right inputs. -/
theorem dependsOnly_of_not_isDegenerate {op : B2Op} (h : op.isDegenerate = false) :
    op.dependsOnlyRight = false ∧ op.dependsOnlyLeft = false := by
  dsimp only [B2Op.isDegenerate] at h
  cases hl : op.dependsOnlyLeft <;> cases hr : op.dependsOnlyRight <;> simp_all

/-- Swap the two operands of a `B2Op`: `(swapOp op).eval a b = op.eval b a`. -/
def swapOp (op : B2Op) : B2Op :=
  ⟨op.f00, op.f10, op.f01, op.f11⟩

/-- Evaluation semantics of `swapOp`. -/
theorem swapOp_eval (op : B2Op) (a b : Bool) : (swapOp op).eval a b = op.eval b a := by
  cases a <;> cases b <;> rfl

/-- Construct the `B2Op` with arbitrary truth table `f : Bool → Bool → Bool`. -/
def ofFnOp (f : Bool → Bool → Bool) : B2Op :=
  ⟨f false false, f false true, f true false, f true true⟩

/-- Pointwise evaluation of `ofFnOp f` equals `f`. -/
theorem ofFnOp_eval (f : Bool → Bool → Bool) (a b : Bool) :
    (ofFnOp f).eval a b = f a b := by
  cases a <;> cases b <;> rfl

/-- Construct the `XOR`/`XNOR` `B2Op` computing `xor (xor a b) c`. -/
def xorWithOp (c : Bool) : B2Op :=
  if c then .xnorOp else .xorOp

/-- Evaluation semantics of `xorWithOp`. -/
theorem xorWithOp_eval (c a b : Bool) :
    (xorWithOp c).eval a b = xor (xor a b) c := by
  cases c <;> cases a <;> cases b <;> rfl

/-- `xorWithOp c` is always linear (`isLinearXor = true`). -/
theorem xorWithOp_isLinearXor (c : Bool) : (xorWithOp c).isLinearXor = true := by
  cases c <;> decide

/-- A single `2`-bit unary Boolean map encoded as `(f false, f true)`. -/
def evalUnary (u : Bool × Bool) (x : Bool) : Bool :=
  if x then u.2 else u.1

/-- **Single-Gate Bottleneck Lemma (`decide`-verified over all `16` operations):**
No single fixed `B2Op` `op` can factor both `a && b` and `a ^^ b` through arbitrary
unary input/output maps. This drives the Disjoint First-Split Theorem in `M2`. -/
theorem b2Op_no_and_xor_bottleneck (op : B2Op) :
    ¬ ((∃ φ₁ φ₂ ψ : Bool → Bool, ∀ a b : Bool, ψ (op.eval (φ₁ a) (φ₂ b)) = (a && b)) ∧
       (∃ φ₁' φ₂' ψ' : Bool → Bool, ∀ a b : Bool, ψ' (op.eval (φ₁' a) (φ₂' b)) = xor a b)) := by
  have hdec : ∀ op : B2Op,
      (([false, true].any fun u10 => [false, true].any fun u11 =>
        [false, true].any fun u20 => [false, true].any fun u21 =>
        [false, true].any fun v0 => [false, true].any fun v1 =>
        [false, true].all fun a => [false, true].all fun b =>
          evalUnary (v0, v1) (op.eval (evalUnary (u10, u11) a) (evalUnary (u20, u21) b)) ==
            (a && b)) &&
       ([false, true].any fun u10 => [false, true].any fun u11 =>
        [false, true].any fun u20 => [false, true].any fun u21 =>
        [false, true].any fun v0 => [false, true].any fun v1 =>
        [false, true].all fun a => [false, true].all fun b =>
          evalUnary (v0, v1) (op.eval (evalUnary (u10, u11) a) (evalUnary (u20, u21) b)) ==
            xor a b)) = false := by
    intro ⟨f00, f01, f10, f11⟩
    cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide
  rintro ⟨⟨φ₁, φ₂, ψ, hand⟩, ⟨φ₁', φ₂', ψ', hxor⟩⟩
  have h1 : ([false, true].any fun u10 => [false, true].any fun u11 =>
      [false, true].any fun u20 => [false, true].any fun u21 =>
      [false, true].any fun v0 => [false, true].any fun v1 =>
      [false, true].all fun a => [false, true].all fun b =>
        evalUnary (v0, v1) (op.eval (evalUnary (u10, u11) a) (evalUnary (u20, u21) b)) ==
          (a && b)) = true := by
    simp only [List.any_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      beq_iff_eq]
    refine ⟨φ₁ false, by cases φ₁ false <;> simp, φ₁ true, by cases φ₁ true <;> simp,
      φ₂ false, by cases φ₂ false <;> simp, φ₂ true, by cases φ₂ true <;> simp,
      ψ false, by cases ψ false <;> simp, ψ true, by cases ψ true <;> simp, ?_⟩
    intro a _ b _
    have hφ1 : evalUnary (φ₁ false, φ₁ true) a = φ₁ a := by cases a <;> rfl
    have hφ2 : evalUnary (φ₂ false, φ₂ true) b = φ₂ b := by cases b <;> rfl
    have hψ : ∀ t, evalUnary (ψ false, ψ true) t = ψ t := fun t => by cases t <;> rfl
    rw [hφ1, hφ2, hψ, hand a b]
  have h2 : ([false, true].any fun u10 => [false, true].any fun u11 =>
      [false, true].any fun u20 => [false, true].any fun u21 =>
      [false, true].any fun v0 => [false, true].any fun v1 =>
      [false, true].all fun a => [false, true].all fun b =>
        evalUnary (v0, v1) (op.eval (evalUnary (u10, u11) a) (evalUnary (u20, u21) b)) ==
          xor a b) = true := by
    simp only [List.any_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
      beq_iff_eq]
    refine ⟨φ₁' false, by cases φ₁' false <;> simp, φ₁' true, by cases φ₁' true <;> simp,
      φ₂' false, by cases φ₂' false <;> simp, φ₂' true, by cases φ₂' true <;> simp,
      ψ' false, by cases ψ' false <;> simp, ψ' true, by cases ψ' true <;> simp, ?_⟩
    intro a _ b _
    have hφ1 : evalUnary (φ₁' false, φ₁' true) a = φ₁' a := by cases a <;> rfl
    have hφ2 : evalUnary (φ₂' false, φ₂' true) b = φ₂' b := by cases b <;> rfl
    have hψ : ∀ t, evalUnary (ψ' false, ψ' true) t = ψ' t := fun t => by cases t <;> rfl
    rw [hφ1, hφ2, hψ, hxor a b]
  have hf := hdec op
  rw [h1, h2] at hf
  cases hf

/-! ## Section 2: Active-Wire Dependency Tracking & Pure-Auxiliary Partitioning -/

/-- Initialize the active-wire Boolean table of length `n` from active variable index list `S`. -/
def initActiveTable (n : Nat) (S : List Nat) : List Bool :=
  (List.range n).map fun i => decide (i ∈ S)

/-- `initActiveTable n S` has exact length `n`. -/
theorem initActiveTable_length (n : Nat) (S : List Nat) :
    (initActiveTable n S).length = n := by
  simp [initActiveTable]

/-- Lookup of an in-bounds index `i < n` in `initActiveTable n S`. -/
theorem lookup_initActiveTable {n i : Nat} (S : List Nat) (hi : i < n) :
    OracleCircuit.lookup (initActiveTable n S) i = decide (i ∈ S) := by
  simp only [initActiveTable, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]

/-- Single-gate activity flag: a gate is active iff at least one input it actually depends on is active. -/
def gateActiveFlag (tbl : List Bool) (g : B2Gate) : Bool :=
  (!g.op.dependsOnlyRight && OracleCircuit.lookup tbl g.lhs) ||
  (!g.op.dependsOnlyLeft && OracleCircuit.lookup tbl g.rhs)

/-- Propagate wire-activity flags along a list of `B2Gate`s (respecting degenerate/constant ops). -/
def evalActiveGates : List B2Gate → List Bool → List Bool
  | [], tbl => tbl
  | g :: gs, tbl =>
      evalActiveGates gs (tbl ++ [gateActiveFlag tbl g])

/-- `evalActiveGates` appends one flag per gate. -/
theorem evalActiveGates_length (gs : List B2Gate) (tbl : List Bool) :
    (evalActiveGates gs tbl).length = tbl.length + gs.length := by
  induction gs generalizing tbl with
  | nil => simp [evalActiveGates]
  | cons g gs ih =>
      simp only [evalActiveGates, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `evalActiveGates` distributes over list append. -/
theorem evalActiveGates_append (gs₁ gs₂ : List B2Gate) (tbl : List Bool) :
    evalActiveGates (gs₁ ++ gs₂) tbl = evalActiveGates gs₂ (evalActiveGates gs₁ tbl) := by
  induction gs₁ generalizing tbl with
  | nil => rfl
  | cons g gs₁ ih => simp only [List.cons_append, evalActiveGates, ih]

/-- Earlier entries of `tbl` are untouched by `evalActiveGates`. -/
theorem evalActiveGates_prefix (gs : List B2Gate) (tbl : List Bool)
    {i : Nat} (hi : i < tbl.length) :
    OracleCircuit.lookup (evalActiveGates gs tbl) i = OracleCircuit.lookup tbl i := by
  induction gs generalizing tbl with
  | nil => rfl
  | cons g gs ih =>
      simp only [evalActiveGates]
      have hi' : i < (tbl ++ [gateActiveFlag tbl g]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [ih _ hi', lookup_append_left_lt hi]

/-- Complete wire-activity table of length `C.varCount + C.gates.length` relative to `S`. -/
def activeWireTable (C : B2Circuit) (S : List Nat) : List Bool :=
  evalActiveGates C.gates (initActiveTable C.varCount S)

/-- `activeWireTable C S` has length `C.varCount + C.gates.length`. -/
theorem activeWireTable_length (C : B2Circuit) (S : List Nat) :
    (activeWireTable C S).length = C.varCount + C.gates.length := by
  rw [activeWireTable, evalActiveGates_length, initActiveTable_length]

/-- Boolean predicate: wire `w` has an effective directed path from at least one variable in `S`. -/
def isActiveWire (C : B2Circuit) (S : List Nat) (w : Nat) : Bool :=
  OracleCircuit.lookup (activeWireTable C S) w

/-- Boolean predicate: wire `w` depends only on auxiliary variables outside `S` (`pure-Y`). -/
def isPureYWire (C : B2Circuit) (S : List Nat) (w : Nat) : Bool :=
  !(isActiveWire C S w)

/-- For every input wire `i < C.varCount`, `isActiveWire C S i = decide (i ∈ S)`. -/
theorem isActiveWire_input (C : B2Circuit) (S : List Nat) {i : Nat} (hi : i < C.varCount) :
    isActiveWire C S i = decide (i ∈ S) := by
  dsimp only [isActiveWire, activeWireTable]
  rw [evalActiveGates_prefix _ _ (by rw [initActiveTable_length]; exact hi),
    lookup_initActiveTable S hi]

/-- Exact recurrence for `isActiveWire` at any gate index `j < C.gates.length`. -/
theorem isActiveWire_gate {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) :
    isActiveWire C S (C.varCount + j) =
      ((!(C.gates[j]'hj).op.dependsOnlyRight && isActiveWire C S (C.gates[j]'hj).lhs) ||
       (!(C.gates[j]'hj).op.dependsOnlyLeft && isActiveWire C S (C.gates[j]'hj).rhs)) := by
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates[j]'hj :: C.gates.drop (j + 1) = C.gates.drop j := List.cons_getElem_drop_succ
    rw [← h2] at h1
    exact h1.symm
  set pfx := evalActiveGates (C.gates.take j) (initActiveTable C.varCount S)
  have hpfx_len : pfx.length = C.varCount + j := by
    dsimp only [pfx]
    rw [evalActiveGates_length, initActiveTable_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hlt := hwf.2 ⟨j, hj⟩
  dsimp only at hlt
  have hfull : activeWireTable C S =
      evalActiveGates (C.gates.drop (j + 1)) (pfx ++ [gateActiveFlag pfx (C.gates[j]'hj)]) := by
    dsimp only [activeWireTable, pfx]
    conv_lhs => rw [hsp, evalActiveGates_append]
    rfl
  have hl_eq : isActiveWire C S (C.gates[j]'hj).lhs =
      OracleCircuit.lookup pfx (C.gates[j]'hj).lhs := by
    dsimp only [isActiveWire]
    rw [hfull, evalActiveGates_prefix _ _ (by
      rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
    exact lookup_append_left_lt (by rw [hpfx_len]; exact hlt.1)
  have hr_eq : isActiveWire C S (C.gates[j]'hj).rhs =
      OracleCircuit.lookup pfx (C.gates[j]'hj).rhs := by
    dsimp only [isActiveWire]
    rw [hfull, evalActiveGates_prefix _ _ (by
      rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
    exact lookup_append_left_lt (by rw [hpfx_len]; exact hlt.2)
  rw [hl_eq, hr_eq]
  dsimp only [isActiveWire]
  rw [hfull, evalActiveGates_prefix _ _ (by
    rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
  exact lookup_append_singleton_eq hpfx_len

/-- For any non-degenerate gate (in particular, every gate of a `Reduced` circuit),
`isActiveWire` reduces to the simple disjunction of its two input wires. -/
theorem isActiveWire_gate_nonDegenerate {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) (hnd : (C.gates[j]'hj).op.isDegenerate = false) :
    isActiveWire C S (C.varCount + j) =
      (isActiveWire C S (C.gates[j]'hj).lhs || isActiveWire C S (C.gates[j]'hj).rhs) := by
  rw [isActiveWire_gate hwf S hj]
  have ⟨hr, hl⟩ := dependsOnly_of_not_isDegenerate hnd
  simp [hr, hl]

/-- Pure-auxiliary wires (`isPureYWire`) are downward-closed on every gate of a `Reduced` circuit. -/
theorem isPureYWire_downwardClosed {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (S : List Nat) {j : Nat} (hj : j < C.gates.length)
    (hp : isPureYWire C S (C.varCount + j) = true) :
    isPureYWire C S (C.gates[j]'hj).lhs = true ∧
    isPureYWire C S (C.gates[j]'hj).rhs = true := by
  dsimp only [isPureYWire] at hp ⊢
  rw [isActiveWire_gate_nonDegenerate hwf S hj (hred j hj).1] at hp
  cases hl : isActiveWire C S (C.gates[j]'hj).lhs <;>
    cases hr : isActiveWire C S (C.gates[j]'hj).rhs <;>
    simp_all

/-- Number of active gates in `C` relative to active variable list `S`. -/
def activeGateCount (C : B2Circuit) (S : List Nat) : Nat :=
  ((List.range C.gates.length).filter fun j => isActiveWire C S (C.varCount + j)).length

/-- Number of active `AND`-type gates in `C` relative to `S`. -/
def activeAndGateCount (C : B2Circuit) (S : List Nat) : Nat :=
  ((List.range C.gates.length).filter fun j =>
    isActiveWire C S (C.varCount + j) &&
      match C.gates[j]? with | some g => g.op.isAndType | none => false).length

/-- Total number of `AND`-type gates in `C` (active or inactive). -/
def totalAndGateCount (C : B2Circuit) : Nat :=
  (C.gates.filter fun g => g.op.isAndType).length

/-- `activeGateCount C S` never exceeds `C.size`. -/
theorem activeGateCount_le_size (C : B2Circuit) (S : List Nat) :
    activeGateCount C S ≤ C.size := by
  dsimp only [activeGateCount, B2Circuit.size]
  calc ((List.range C.gates.length).filter _).length
      ≤ (List.range C.gates.length).length := List.length_filter_le _ _
    _ = C.gates.length := List.length_range

/-- `activeAndGateCount C S` never exceeds `activeGateCount C S`. -/
theorem activeAndGateCount_le_activeGateCount (C : B2Circuit) (S : List Nat) :
    activeAndGateCount C S ≤ activeGateCount C S := by
  have hind : ∀ (xs : List Nat) (p q : Nat → Bool),
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length := by
    intro xs p q hpq
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        simp only [List.filter_cons]
        have hxs := ih fun y hy => hpq y (List.mem_cons_of_mem x hy)
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · have hqx := hpq x List.mem_cons_self hpx
          simp only [hqx, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ hxs
  refine hind _ _ _ fun x _ hx => ?_
  exact (Bool.and_eq_true _ _ |>.mp hx).1

/-- Semantic independence of pure-`Y` wires: if two inputs `z₁, z₂` agree on all indices outside `S`,
then every pure-`Y` wire evaluates identically on `z₁` and `z₂`. -/
theorem pureYWire_eval_eq {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {z₁ z₂ : Word}
    (hagree : ∀ i < C.varCount, i ∉ S →
      OracleCircuit.lookup z₁ i = OracleCircuit.lookup z₂ i) :
    ∀ w < C.varCount + C.gates.length,
      isActiveWire C S w = false →
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₁)) w =
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₂)) w := by
  have hmain : ∀ k ≤ C.gates.length,
      ∀ w < C.varCount + k,
        isActiveWire C S w = false →
        OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z₁)) w =
        OracleCircuit.lookup (evalB2Gates (C.gates.take k) (padInput C.varCount z₂)) w := by
    intro k hk
    induction k with
    | zero =>
        intro w hw hfa
        have hw' : w < C.varCount := by omega
        simp only [List.take_zero, evalB2Gates, lookup_padInput z₁ hw', lookup_padInput z₂ hw']
        have hns : w ∉ S := by
          rw [isActiveWire_input C S hw'] at hfa
          exact of_decide_eq_false hfa
        exact hagree w hw' hns
    | succ k ih =>
        have hklt : k < C.gates.length := by omega
        have htk : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]'hklt] :=
          List.take_succ_eq_append_getElem hklt
        set p₁ := evalB2Gates (C.gates.take k) (padInput C.varCount z₁)
        set p₂ := evalB2Gates (C.gates.take k) (padInput C.varCount z₂)
        have hp1_len : p₁.length = C.varCount + k := by
          dsimp only [p₁]
          rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hklt)]
        have hp2_len : p₂.length = C.varCount + k := by
          dsimp only [p₂]
          rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hklt)]
        intro w hw hfa
        have heq1 : evalB2Gates (C.gates.take (k + 1)) (padInput C.varCount z₁) =
            p₁ ++ [(C.gates[k]'hklt).op.eval
              (OracleCircuit.lookup p₁ (C.gates[k]'hklt).lhs)
              (OracleCircuit.lookup p₁ (C.gates[k]'hklt).rhs)] := by
          rw [htk, evalB2Gates_append]; rfl
        have heq2 : evalB2Gates (C.gates.take (k + 1)) (padInput C.varCount z₂) =
            p₂ ++ [(C.gates[k]'hklt).op.eval
              (OracleCircuit.lookup p₂ (C.gates[k]'hklt).lhs)
              (OracleCircuit.lookup p₂ (C.gates[k]'hklt).rhs)] := by
          rw [htk, evalB2Gates_append]; rfl
        rw [heq1, heq2]
        by_cases hlt : w < C.varCount + k
        · rw [lookup_append_left_lt (by rw [hp1_len]; exact hlt),
              lookup_append_left_lt (by rw [hp2_len]; exact hlt)]
          exact ih (Nat.le_of_lt hklt) w hlt hfa
        · have hweq : w = C.varCount + k := by omega
          subst hweq
          rw [lookup_append_singleton_eq hp1_len, lookup_append_singleton_eq hp2_len]
          have hg := hwf.2 ⟨k, hklt⟩
          dsimp only at hg
          rw [isActiveWire_gate hwf S hklt] at hfa
          have hL_f : (!(C.gates[k]'hklt).op.dependsOnlyRight &&
              isActiveWire C S (C.gates[k]'hklt).lhs) = false :=
            (Bool.or_eq_false_iff.mp hfa).1
          have hR_f : (!(C.gates[k]'hklt).op.dependsOnlyLeft &&
              isActiveWire C S (C.gates[k]'hklt).rhs) = false :=
            (Bool.or_eq_false_iff.mp hfa).2
          have hstepL : (C.gates[k]'hklt).op.eval
              (OracleCircuit.lookup p₁ (C.gates[k]'hklt).lhs)
              (OracleCircuit.lookup p₁ (C.gates[k]'hklt).rhs) =
              (C.gates[k]'hklt).op.eval
              (OracleCircuit.lookup p₂ (C.gates[k]'hklt).lhs)
              (OracleCircuit.lookup p₁ (C.gates[k]'hklt).rhs) := by
            cases hdr : (C.gates[k]'hklt).op.dependsOnlyRight
            · rw [hdr] at hL_f; simp only [Bool.not_false, Bool.true_and] at hL_f
              rw [ih (Nat.le_of_lt hklt) _ hg.1 hL_f]
            · exact eval_eq_of_dependsOnlyRight hdr _ _ _
          have hstepR : (C.gates[k]'hklt).op.eval
              (OracleCircuit.lookup p₂ (C.gates[k]'hklt).lhs)
              (OracleCircuit.lookup p₁ (C.gates[k]'hklt).rhs) =
              (C.gates[k]'hklt).op.eval
              (OracleCircuit.lookup p₂ (C.gates[k]'hklt).lhs)
              (OracleCircuit.lookup p₂ (C.gates[k]'hklt).rhs) := by
            cases hdl : (C.gates[k]'hklt).op.dependsOnlyLeft
            · rw [hdl] at hR_f; simp only [Bool.not_false, Bool.true_and] at hR_f
              rw [ih (Nat.le_of_lt hklt) _ hg.2 hR_f]
            · exact eval_eq_of_dependsOnlyLeft hdl _ _ _
          exact hstepL.trans hstepR
  intro w hw hfa
  have h := hmain C.gates.length (Nat.le_refl _) w hw hfa
  simpa only [List.take_length] using h

/-- Partition `C` so that all pure-`Y` gates (`isPureYWire C S`) precede all active gates. -/
def partitionPureYFirst (C : B2Circuit) (S : List Nat) : B2Circuit :=
  C.partitionDownwardClosed (isPureYWire C S)

/-- Predicate asserting that all pure-`Y` gates in `C` appear before all active gates. -/
def PureYFirst (C : B2Circuit) (S : List Nat) : Prop :=
  ∃ p ≤ C.gates.length,
    (∀ j, j < C.gates.length → j < p → isActiveWire C S (C.varCount + j) = false) ∧
    (∀ j, j < C.gates.length → p ≤ j → isActiveWire C S (C.varCount + j) = true)

/-- Helper: counting `true` entries in a `List.range` filter when a bijection preserves the predicate. -/
theorem filter_range_length_eq_of_perm {m : Nat} (p q : Nat → Bool)
    (order : List Nat) (hnd : order.Nodup) (hlen : order.length = m)
    (hmem : ∀ k, k ∈ order ↔ k < m)
    (heq : ∀ t (ht : t < order.length), q t = p (order[t]'ht)) :
    ((List.range m).filter q).length = ((List.range m).filter p).length := by
  have h1 : ((List.range m).filter q).length = (order.filter p).length := by
    have hfilt : ∀ (k : Nat) (hk : k ≤ order.length),
        ((List.range k).filter q).length = ((order.take k).filter p).length := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
          have hklt : k < order.length := by omega
          rw [List.range_succ, List.filter_append, List.length_append,
              List.take_succ_eq_append_getElem hklt, List.filter_append, List.length_append,
              ih (Nat.le_of_lt hklt)]
          simp only [List.filter_cons, List.filter_nil, heq k hklt]
          cases p (order[k]'hklt) <;> rfl
    rw [← hlen, hfilt order.length (Nat.le_refl _), List.take_length]
  rw [h1]
  have hperm : order.Perm (List.range m) := by
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun k => ?_
    rw [hmem k, List.mem_range]
  exact (hperm.filter p).length_eq

/-- Partitioning pure-`Y` gates first preserves `varCount`, `size`, `WellFormed`, `Reduced`, `eval`,
`activeGateCount`, `activeAndGateCount`, and establishes `PureYFirst`. -/
theorem partitionPureYFirst_spec {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (S : List Nat) :
    let C' := partitionPureYFirst C S
    C'.varCount = C.varCount ∧
    C'.size = C.size ∧
    C'.WellFormed ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
    PureYFirst C' S ∧
    activeGateCount C' S = activeGateCount C S ∧
    activeAndGateCount C' S = activeAndGateCount C S := by
  dsimp only [partitionPureYFirst]
  have hdc : ∀ j (hj : j < C.gates.length), isPureYWire C S (C.varCount + j) = true →
      (C.gates[j]'hj).lhs ≥ C.varCount → isPureYWire C S (C.gates[j]'hj).lhs = true :=
    fun j hj hp _ => (isPureYWire_downwardClosed hwf hred S hj hp).1
  have hdcR : ∀ j (hj : j < C.gates.length), isPureYWire C S (C.varCount + j) = true →
      (C.gates[j]'hj).rhs ≥ C.varCount → isPureYWire C S (C.gates[j]'hj).rhs = true :=
    fun j hj hp _ => (isPureYWire_downwardClosed hwf hred S hj hp).2
  have hspec := C.partitionDownwardClosed_spec hwf (isPureYWire C S) hdc hdcR
  set n := C.varCount
  set trueIdx := (List.range C.gates.length).filter (fun j => isPureYWire C S (n + j))
  set falseIdx := (List.range C.gates.length).filter (fun j => !(isPureYWire C S (n + j)))
  set order := trueIdx ++ falseIdx
  set C' := C.partitionDownwardClosed (isPureYWire C S)
  have hwf' : C'.WellFormed := hspec.1
  have heval' : ∀ z, z.length = n → C'.eval z = C.eval z := hspec.2.1
  have hgate' := hspec.2.2
  have hvc' : C'.varCount = n := rfl
  have hsz' : C'.gates.length = C.gates.length := C.partitionDownwardClosed_size (isPureYWire C S)
  have hlen_ord : order.length = C.gates.length := by
    dsimp only [order, trueIdx, falseIdx]
    rw [List.length_append]
    have hfl : ∀ (xs : List Nat) (p : Nat → Bool),
        (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
      intro xs p; induction xs with
      | nil => rfl
      | cons x xs ih =>
          cases hpx : p x <;> simp [hpx] <;> omega
    rw [hfl, List.length_range]
  have hmem_ord : ∀ k, k ∈ order ↔ k < C.gates.length := by
    intro k
    dsimp only [order, trueIdx, falseIdx]
    rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_range]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk; cases isPureYWire C S (n + k) <;> simp [hk]
  have hnodup_ord : order.Nodup := by
    apply List.Nodup.append (List.Nodup.filter _ List.nodup_range)
      (List.Nodup.filter _ List.nodup_range)
    intro k hk1 hk2
    rw [List.mem_filter] at hk1 hk2
    have h2 := hk2.2; rw [hk1.2] at h2; cases h2
  -- Key invariant: `isActiveWire C' S (n + t) = isActiveWire C S (n + order[t])`
  have hact_eq : ∀ t (ht : t < order.length),
      isActiveWire C' S (n + t) = isActiveWire C S (n + order[t]'ht) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
        intro ht
        have ht' : t < C'.gates.length := by omega
        have hord_lt : order[t]'ht < C.gates.length := (hmem_ord _).mp (List.getElem_mem ht)
        have hg_t := hgate' t ht
        have hbang : C.gates[order[t]'ht]! = C.gates[order[t]'ht]'hord_lt := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hord_lt]; rfl
        rw [hbang] at hg_t
        rw [← hvc', isActiveWire_gate hwf' S ht', hvc']
        rw [isActiveWire_gate hwf S hord_lt]
        have hlt_t := hwf'.2 ⟨t, ht'⟩
        dsimp only at hlt_t
        have hop_eq : (C'.gates[t]'ht').op = (C.gates[order[t]'ht]'hord_lt).op := by
          rw [hg_t]
        have hl_ok : isActiveWire C' S (C'.gates[t]'ht').lhs =
            isActiveWire C S (C.gates[order[t]'ht]'hord_lt).lhs := by
          have hl_lt : (C'.gates[t]'ht').lhs < n + t := hlt_t.1
          rw [hg_t] at hl_lt ⊢
          dsimp only at hl_lt ⊢
          by_cases hwn : (C.gates[order[t]'ht]'hord_lt).lhs < C.varCount
          · simp only [hwn, ↓reduceIte]
            rw [isActiveWire_input C' S hwn, isActiveWire_input C S hwn]
          · simp only [hwn, ↓reduceIte] at hl_lt ⊢
            change n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n) < n + t at hl_lt
            have hidx_lt : order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n) < t := by omega
            have hidx_ord : order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n) < order.length :=
              Nat.lt_trans hidx_lt ht
            change isActiveWire C' S (n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n)) = _
            rw [ih _ hidx_lt hidx_ord]
            have hget : order[order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n)]'hidx_ord =
                (C.gates[order[t]'ht]'hord_lt).lhs - n :=
              List.getElem_idxOf hidx_ord
            rw [hget]
            congr 1; omega
        have hr_ok : isActiveWire C' S (C'.gates[t]'ht').rhs =
            isActiveWire C S (C.gates[order[t]'ht]'hord_lt).rhs := by
          have hr_lt : (C'.gates[t]'ht').rhs < n + t := hlt_t.2
          rw [hg_t] at hr_lt ⊢
          dsimp only at hr_lt ⊢
          by_cases hwn : (C.gates[order[t]'ht]'hord_lt).rhs < C.varCount
          · simp only [hwn, ↓reduceIte]
            rw [isActiveWire_input C' S hwn, isActiveWire_input C S hwn]
          · simp only [hwn, ↓reduceIte] at hr_lt ⊢
            change n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n) < n + t at hr_lt
            have hidx_lt : order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n) < t := by omega
            have hidx_ord : order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n) < order.length :=
              Nat.lt_trans hidx_lt ht
            change isActiveWire C' S (n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n)) = _
            rw [ih _ hidx_lt hidx_ord]
            have hget : order[order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n)]'hidx_ord =
                (C.gates[order[t]'ht]'hord_lt).rhs - n :=
              List.getElem_idxOf hidx_ord
            rw [hget]
            congr 1; omega
        rw [hop_eq, hl_ok, hr_ok]
  refine ⟨hvc', hsz', hwf', heval', ?_, ?_, ?_⟩
  · refine ⟨trueIdx.length, ?_, ?_, ?_⟩
    · have : trueIdx.length ≤ order.length := by dsimp only [order]; rw [List.length_append]; omega
      omega
    · intro j hj hjp
      have hj_ord : j < order.length := by omega
      rw [hvc', hact_eq j hj_ord]
      have hmem_t : order[j]'hj_ord ∈ trueIdx := by
        have hget : order[j]'hj_ord = trueIdx[j]'hjp := List.getElem_append_left hjp
        rw [hget]; exact List.getElem_mem hjp
      have hp := (List.mem_filter.mp hmem_t).2
      dsimp only [isPureYWire] at hp
      exact Bool.not_eq_true' _ |>.mp hp
    · intro j hj hjp
      have hj_ord : j < order.length := by omega
      rw [hvc', hact_eq j hj_ord]
      have hjf : j - trueIdx.length < falseIdx.length := by
        dsimp only [order] at hj_ord; rw [List.length_append] at hj_ord; omega
      have hmem_f : order[j]'hj_ord ∈ falseIdx := by
        have hget : order[j]'hj_ord = falseIdx[j - trueIdx.length]'hjf :=
          List.getElem_append_right hjp
        rw [hget]; exact List.getElem_mem hjf
      have hp := (List.mem_filter.mp hmem_f).2
      dsimp only [isPureYWire] at hp
      simpa using hp
  · dsimp only [activeGateCount]
    rw [hsz']
    exact filter_range_length_eq_of_perm _ _ order hnodup_ord hlen_ord hmem_ord hact_eq
  · dsimp only [activeAndGateCount]
    rw [hsz']
    refine filter_range_length_eq_of_perm _ _ order hnodup_ord hlen_ord hmem_ord fun t ht => ?_
    have ht' : t < C'.gates.length := by omega
    have hord_lt : order[t]'ht < C.gates.length := (hmem_ord _).mp (List.getElem_mem ht)
    rw [hvc', hact_eq t ht, List.getElem?_eq_getElem ht', List.getElem?_eq_getElem hord_lt]
    have hg_t := hgate' t ht
    have hbang : C.gates[order[t]'ht]! = C.gates[order[t]'ht]'hord_lt := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hord_lt]; rfl
    rw [hbang] at hg_t
    rw [hg_t]

/-- Partitioning preserves `Reduced` whenever `C` is `WellFormed` and `Reduced`. -/
theorem partitionDownwardClosed_reduced {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    (keep : Nat → Bool)
    (hdc : ∀ j (hj : j < C.gates.length), keep (C.varCount + j) = true →
      (C.gates[j]'hj).lhs ≥ C.varCount → keep (C.gates[j]'hj).lhs = true)
    (hdcR : ∀ j (hj : j < C.gates.length), keep (C.varCount + j) = true →
      (C.gates[j]'hj).rhs ≥ C.varCount → keep (C.gates[j]'hj).rhs = true) :
    (C.partitionDownwardClosed keep).Reduced := by
  have hspec := C.partitionDownwardClosed_spec hwf keep hdc hdcR
  set n := C.varCount
  set trueIdx := (List.range C.gates.length).filter (fun j => keep (n + j))
  set falseIdx := (List.range C.gates.length).filter (fun j => !(keep (n + j)))
  set order := trueIdx ++ falseIdx
  set C' := C.partitionDownwardClosed keep
  have hsz' : C'.gates.length = C.gates.length := C.partitionDownwardClosed_size keep
  have hlen_ord : order.length = C.gates.length := by
    dsimp only [order, trueIdx, falseIdx]
    rw [List.length_append]
    have hfl : ∀ (xs : List Nat) (p : Nat → Bool),
        (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
      intro xs p; induction xs with
      | nil => rfl
      | cons x xs ih =>
          cases hpx : p x <;> simp [hpx] <;> omega
    rw [hfl, List.length_range]
  have hmem_ord : ∀ k, k ∈ order ↔ k < C.gates.length := by
    intro k
    dsimp only [order, trueIdx, falseIdx]
    rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_range]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk; cases keep (n + k) <;> simp [hk]
  have hnodup_ord : order.Nodup := by
    apply List.Nodup.append (List.Nodup.filter _ List.nodup_range)
      (List.Nodup.filter _ List.nodup_range)
    intro k hk1 hk2
    rw [List.mem_filter] at hk1 hk2
    have h2 := hk2.2; rw [hk1.2] at h2; cases h2
  let remap : Nat → Nat := fun w => if w < n then w else n + order.idxOf (w - n)
  have hremap_inj : ∀ w₁ w₂, w₁ < n + C.gates.length → w₂ < n + C.gates.length →
      remap w₁ = remap w₂ → w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ heq
    dsimp only [remap] at heq
    by_cases h1 : w₁ < n <;> by_cases h2 : w₂ < n
    · simp only [h1, h2, ↓reduceIte] at heq; exact heq
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq; omega
    · simp only [h1, h2, ↓reduceIte] at heq
      have hidx : order.idxOf (w₁ - n) = order.idxOf (w₂ - n) := by omega
      have hm1 : w₁ - n ∈ order := (hmem_ord _).mpr (by omega)
      have hm2 : w₂ - n ∈ order := (hmem_ord _).mpr (by omega)
      have hlt1 : order.idxOf (w₁ - n) < order.length := List.idxOf_lt_length_iff.mpr hm1
      have hlt2 : order.idxOf (w₂ - n) < order.length := List.idxOf_lt_length_iff.mpr hm2
      have hg1 : order[order.idxOf (w₁ - n)]'hlt1 = w₁ - n := List.getElem_idxOf hlt1
      have hg2 : order[order.idxOf (w₂ - n)]'hlt2 = w₂ - n := List.getElem_idxOf hlt2
      have : w₁ - n = w₂ - n := by rw [← hg1, ← hg2]; congr 1
      omega
  intro t ht
  have ht_ord : t < order.length := by omega
  have hord_lt : order[t]'ht_ord < C.gates.length := (hmem_ord _).mp (List.getElem_mem ht_ord)
  have hgt := hspec.2.2 t ht_ord
  have hbang : C.gates[order[t]'ht_ord]! = C.gates[order[t]'ht_ord]'hord_lt := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hord_lt]; rfl
  rw [hbang] at hgt
  have hr_orig := hred (order[t]'ht_ord) hord_lt
  refine ⟨?_, ?_, ?_⟩
  · rw [hgt]; exact hr_orig.1
  · rw [hgt]; dsimp only
    intro heq
    have hwf_o := hwf.2 ⟨order[t]'ht_ord, hord_lt⟩
    dsimp only at hwf_o
    exact hr_orig.2.1 (hremap_inj _ _ (by omega) (by omega) heq)
  · -- `wireUses C' (n + t) > 0` because `wireUses C (n + order[t]) > 0`
    by_contra hle
    have hz : wireUses C' (n + t) = 0 := by
      change ¬ (0 < wireUses C' (n + t)) at hle; omega
    have hzg := wireUses_eq_zero_gates hz
    have hzo := wireUses_eq_zero_out hz
    have hpos : 0 < wireUses C (n + order[t]'ht_ord) := hr_orig.2.2
    -- Helper: if some gate in `C.gates` reads `n + order[t]`, then `C'` also has a gate reading `n + t`.
    have hfrom_gates : 0 < (C.gates.map fun g : B2Gate =>
        (if g.lhs = n + order[t]'ht_ord then 1 else 0) +
        (if g.rhs = n + order[t]'ht_ord then 1 else 0)).sum → False := by
      intro hsum_pos
      have hex : ∃ k, ∃ hk : k < C.gates.length,
          (C.gates[k]'hk).lhs = n + order[t]'ht_ord ∨
          (C.gates[k]'hk).rhs = n + order[t]'ht_ord := by
        by_contra hall
        have hzero : (C.gates.map fun g : B2Gate =>
            (if g.lhs = n + order[t]'ht_ord then 1 else 0) +
            (if g.rhs = n + order[t]'ht_ord then 1 else 0)).sum = 0 := by
          apply List.sum_eq_zero
          intro x hx
          rcases List.mem_map.mp hx with ⟨g, hg, rfl⟩
          rcases List.getElem_of_mem hg with ⟨k, hk, rfl⟩
          have hnot : ¬ ((C.gates[k]'hk).lhs = n + order[t]'ht_ord ∨
                         (C.gates[k]'hk).rhs = n + order[t]'ht_ord) :=
            fun h => hall ⟨k, hk, h⟩
          have hl : (C.gates[k]'hk).lhs ≠ n + order[t]'ht_ord := fun h => hnot (Or.inl h)
          have hr : (C.gates[k]'hk).rhs ≠ n + order[t]'ht_ord := fun h => hnot (Or.inr h)
          simp [hl, hr]
        omega
      rcases hex with ⟨k, hk, hreads⟩
      let tk := order.idxOf k
      have htk_lt : tk < order.length := List.idxOf_lt_length_iff.mpr ((hmem_ord k).mpr hk)
      have htk' : tk < C'.gates.length := by omega
      have hgtk := hspec.2.2 tk htk_lt
      have hord_tk : order[tk]'htk_lt = k := List.getElem_idxOf htk_lt
      have hbang_k : C.gates[order[tk]'htk_lt]! = C.gates[k]'hk := by
        rw [hord_tk, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
      rw [hbang_k] at hgtk
      have hne_tk := hzg (C'.gates[tk]'htk') (List.getElem_mem htk')
      rw [hgtk] at hne_tk
      have hnot : ¬ (n + order[t]'ht_ord < n) := by omega
      rcases hreads with hl | hr
      · apply hne_tk.1; dsimp only; rw [hl]
        change (if n + order[t]'ht_ord < n then _ else n + order.idxOf (n + order[t]'ht_ord - n)) = n + t
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        exact congrArg (n + ·) (List.Nodup.idxOf_getElem hnodup_ord t ht_ord)
      · apply hne_tk.2; dsimp only; rw [hr]
        change (if n + order[t]'ht_ord < n then _ else n + order.idxOf (n + order[t]'ht_ord - n)) = n + t
        simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
        exact congrArg (n + ·) (List.Nodup.idxOf_getElem hnodup_ord t ht_ord)
    cases hout : C.out with
    | wire idx neg =>
        by_cases hidx : idx = n + order[t]'ht_ord
        · subst hidx
          have hc'o : C'.out = .wire (n + t) neg := by
            dsimp only [C', B2Circuit.partitionDownwardClosed]
            rw [hout]
            have hnot : ¬ (n + order[t]'ht_ord < n) := by omega
            change B2Out.wire (if n + order[t]'ht_ord < n then _ else
                n + order.idxOf (n + order[t]'ht_ord - n)) neg = B2Out.wire (n + t) neg
            simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
            exact congrArg (fun x => B2Out.wire (n + x) neg)
              (List.Nodup.idxOf_getElem hnodup_ord t ht_ord)
          exact hzo neg hc'o
        · apply hfrom_gates
          dsimp only [wireUses] at hpos
          rw [hout] at hpos
          change 0 < (C.gates.map _).sum + (if idx = n + order[t]'ht_ord then 1 else 0) at hpos
          simp only [hidx, ↓reduceIte, Nat.add_zero] at hpos
          exact hpos
    | const _ =>
        apply hfrom_gates
        dsimp only [wireUses] at hpos
        rw [hout] at hpos
        omega

/-! ### Section 2B: Monotonicity of `activeGateCount` and `totalAndGateCount` -/

/-- Helper: substituting wire `k` by `rep` in a gate never creates an `AND`-type gate from a non-`AND` gate. -/
theorem substWireInGate_isAndType_imp (k : Nat) (rep : B2Out) (g : B2Gate)
    (h : (substWireInGate k rep g).op.isAndType = true) :
    g.op.isAndType = true := by
  dsimp only [substWireInGate] at h
  cases rep with
  | const c =>
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k <;>
        simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at h
      · cases g.op.eval c c <;> simp [B2Op.constOp, B2Op.isAndType, B2Op.isDegenerate,
          B2Op.dependsOnlyLeft] at h
      · rw [fixLeft_isAndType_false] at h; cases h
      · rw [fixRight_isAndType_false] at h; cases h
      · exact h
  | wire w neg =>
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k <;> cases neg <;>
        simp [hl, hr, flipLeft_isAndType_eq, flipRight_isAndType_eq] at h <;> exact h

/-- `removeGate` never increases `totalAndGateCount`. -/
theorem removeGate_totalAndGateCount_le (C : B2Circuit) (j : Nat) (rep : B2Out) :
    totalAndGateCount (C.removeGate j rep) ≤ totalAndGateCount C := by
  dsimp only [totalAndGateCount, B2Circuit.removeGate]
  rw [List.filter_append, List.length_append]
  have hmap : ((C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) rep)
      |>.filter fun g => g.op.isAndType).length ≤
      ((C.gates.drop (j + 1)).filter fun g => g.op.isAndType).length := by
    induction (C.gates.drop (j + 1)) with
    | nil => exact Nat.le_refl 0
    | cons g gs ih =>
        simp only [List.map_cons, List.filter_cons]
        cases h1 : (substWireInGate (C.varCount + j) rep g).op.isAndType
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases g.op.isAndType <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · have h2 := substWireInGate_isAndType_imp _ _ _ h1
          simp only [h2, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ ih
  have hsp : (C.gates.filter fun g => g.op.isAndType).length =
      ((C.gates.take j).filter fun g => g.op.isAndType).length +
      ((C.gates.drop j).filter fun g => g.op.isAndType).length := by
    rw [← List.length_append, ← List.filter_append, List.take_append_drop]
  have hdrop : ((C.gates.drop (j + 1)).filter fun g => g.op.isAndType).length ≤
      ((C.gates.drop j).filter fun g => g.op.isAndType).length := by
    by_cases hj : j < C.gates.length
    · rw [← List.cons_getElem_drop_succ (h := hj), List.filter_cons]
      cases (C.gates[j]'hj).op.isAndType <;> simp
    · rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega)]
  omega

/-- `simplify` never increases `totalAndGateCount`. -/
theorem simplify_totalAndGateCount_le (C : B2Circuit) :
    totalAndGateCount C.simplify ≤ totalAndGateCount C := by
  have hstep : ∀ C₁ C₂ : B2Circuit, C₁.simplifyStep = some C₂ →
      totalAndGateCount C₂ ≤ totalAndGateCount C₁ := by
    intro C₁ C₂ hs
    dsimp only [B2Circuit.simplifyStep] at hs
    cases hfind : (List.range C₁.gates.length).find? _ with
    | none => rw [hfind] at hs; cases hs
    | some j =>
        rw [hfind] at hs
        dsimp only at hs
        cases hg : C₁.gates[j]? with
        | none => rw [hg] at hs; cases hs
        | some g =>
            rw [hg] at hs
            dsimp only at hs
            split_ifs at hs <;> injection hs with hEq <;> subst hEq
            · exact removeGate_totalAndGateCount_le C₁ j g.toOut
            · exact removeGate_totalAndGateCount_le C₁ j (B2Gate.mk g.op.diagOp g.lhs g.rhs).toOut
            · exact removeGate_totalAndGateCount_le C₁ j (.const false)
  have hfuel : ∀ fuel C₁, totalAndGateCount (C₁.simplifyFuel fuel) ≤ totalAndGateCount C₁ := by
    intro fuel
    induction fuel with
    | zero => intro C₁; exact Nat.le_refl _
    | succ fuel ih =>
        intro C₁
        dsimp only [B2Circuit.simplifyFuel]
        cases hs : C₁.simplifyStep with
        | none => exact Nat.le_refl _
        | some C₂ => exact Nat.le_trans (ih C₂) (hstep C₁ C₂ hs)
  exact hfuel C.gates.length C

/-- Monotonicity of `isActiveWire` under `removeGate` when `rep` has no new active dependency
(either `.const _` or `.wire w _` with `w < C.varCount + j` and
`isActiveWire C S w → isActiveWire C S (C.varCount + j)`). -/
theorem removeGate_isActiveWire_imp {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep_wf : rep.valid (C.varCount + j) = true)
    (hrep_act : ∀ w neg, rep = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true) :
    let C' := C.removeGate j rep
    ∀ w' < C.varCount + (C.gates.length - 1),
      isActiveWire C' S w' = true →
      isActiveWire C S (if w' < C.varCount + j then w' else w' + 1) = true := by
  dsimp only
  set n := C.varCount
  set C' := C.removeGate j rep
  have hwf' : C'.WellFormed := C.removeGate_wellFormed hwf hj hrep_wf
  have hvc' : C'.varCount = n := rfl
  have hlen' : C'.gates.length = C.gates.length - 1 := by
    have hsz : C'.gates.length + 1 = C.gates.length := C.removeGate_size hj rep
    omega
  intro w'
  induction w' using Nat.strongRecOn with
  | ind w' ih =>
      intro hw' hact'
      by_cases hwn : w' < n
      · have hltj : w' < n + j := by omega
        simp only [hltj, ↓reduceIte]
        rw [isActiveWire_input C' S hwn] at hact'
        rw [isActiveWire_input C S hwn]
        exact hact'
      · set t := w' - n
        have ht : t < C'.gates.length := by omega
        have hw'_eq : w' = n + t := by omega
        rw [hw'_eq] at hact' ⊢
        rw [← hvc', isActiveWire_gate hwf' S ht] at hact'
        by_cases htj : t < j
        · have hnt : n + t < n + j := by omega
          simp only [hnt, ↓reduceIte]
          have htk : t < C.gates.length := by omega
          have hget : C'.gates[t]'ht = C.gates[t]'htk := by
            have htk_len : t < (C.gates.take j).length := by
              rw [List.length_take_of_le (Nat.le_of_lt hj)]; exact htj
            have h1 := List.getElem_append_left (as := C.gates.take j)
              (bs := (C.gates.drop (j + 1)).map (substWireInGate (n + j) rep)) (i := t)
              htk_len (h' := ht)
            exact h1.trans List.getElem_take
          rw [hget] at hact'
          rw [isActiveWire_gate hwf S htk]
          have hwf_t := hwf.2 ⟨t, htk⟩
          dsimp only at hwf_t
          rcases Bool.or_eq_true_iff.mp hact' with hl | hr
          · rcases Bool.and_eq_true_iff.mp hl with ⟨hd, ha⟩
            have h1 := ih _ (by omega) (by omega) ha
            have hlt1 : (C.gates[t]'htk).lhs < n + j := by omega
            simp only [hlt1, ↓reduceIte] at h1
            simp [hd, h1]
          · rcases Bool.and_eq_true_iff.mp hr with ⟨hd, ha⟩
            have h2 := ih _ (by omega) (by omega) ha
            have hlt2 : (C.gates[t]'htk).rhs < n + j := by omega
            simp only [hlt2, ↓reduceIte] at h2
            simp [hd, h2]
        · have hnot : ¬ (n + t < n + j) := by omega
          simp only [hnot, ↓reduceIte]
          have ht1 : t + 1 < C.gates.length := by omega
          have hadd : n + t + 1 = n + (t + 1) := by omega
          rw [hadd, isActiveWire_gate hwf S ht1]
          have hget : C'.gates[t]'ht =
              substWireInGate (n + j) rep (C.gates[t + 1]'ht1) := by
            let bs := (C.gates.drop (j + 1)).map (substWireInGate (n + j) rep)
            have htk_len : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
            have hge : (C.gates.take j).length ≤ t := by omega
            have h1 := List.getElem_append_right (as := C.gates.take j) (bs := bs) (i := t)
              (h₁ := hge) (h₂ := ht)
            have h2 : bs[t - (C.gates.take j).length]'(by
                dsimp only [bs]; rw [List.length_map, List.length_drop]; omega) =
                substWireInGate (n + j) rep (C.gates[t + 1]'ht1) := by
              dsimp only [bs]
              rw [List.getElem_map, List.getElem_drop]
              congr 2; omega
            exact h1.trans h2
          rw [hget] at hact'
          have hpin_ne : ∀ origW : Nat, origW < n + (t + 1) → origW ≠ n + j →
              isActiveWire C' S (if origW < n + j then origW else origW - 1) = true →
              isActiveWire C S origW = true := by
            intro origW horig hne hact_new
            by_cases hlt : origW < n + j
            · simp only [hlt, ↓reduceIte] at hact_new
              have h1 := ih origW (by omega) (by omega) hact_new
              simp only [hlt, ↓reduceIte] at h1
              exact h1
            · simp only [hlt, ↓reduceIte] at hact_new
              have h1 := ih (origW - 1) (by omega) (by omega) hact_new
              have hnot' : ¬ (origW - 1 < n + j) := by omega
              simp only [hnot', ↓reduceIte] at h1
              have : origW - 1 + 1 = origW := by omega
              rwa [this] at h1
          have hwf_o := hwf.2 ⟨t + 1, ht1⟩
          dsimp only at hwf_o
          set g := C.gates[t + 1]'ht1
          cases hrep : rep with
          | const b =>
              rw [hrep] at hact'
              dsimp only [substWireInGate] at hact'
              by_cases hl : g.lhs = n + j <;> by_cases hr : g.rhs = n + j <;>
                simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at hact'
              · have hconst : (B2Op.constOp (g.op.eval b b)).dependsOnlyRight = true ∧
                    (B2Op.constOp (g.op.eval b b)).dependsOnlyLeft = true := by
                  cases g.op.eval b b <;> decide
                simp [hconst.1, hconst.2] at hact'
              · have hdr : (g.op.fixLeft b).dependsOnlyRight = true := dependsOnlyRight_fixLeft _ _
                simp only [hdr, Bool.not_true, Bool.false_and, Bool.false_or] at hact'
                rcases Bool.and_eq_true_iff.mp hact' with ⟨hdl_f, haR⟩
                simp only [Bool.not_eq_true'] at hdl_f
                have hdl_g := dependsOnlyLeft_false_of_fixLeft hdl_f
                have hactR := hpin_ne g.rhs hwf_o.2 hr haR
                simp [hdl_g, hactR]
              · have hdl : (g.op.fixRight b).dependsOnlyLeft = true := dependsOnlyLeft_fixRight _ _
                simp only [hdl, Bool.not_true, Bool.false_and, Bool.or_false] at hact'
                rcases Bool.and_eq_true_iff.mp hact' with ⟨hdr_f, haL⟩
                simp only [Bool.not_eq_true'] at hdr_f
                have hdr_g := dependsOnlyRight_false_of_fixRight hdr_f
                have hactL := hpin_ne g.lhs hwf_o.1 hl haL
                simp [hdr_g, hactL]
              · rcases Bool.or_eq_true_iff.mp hact' with h1 | h2
                · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
                  have := hpin_ne g.lhs hwf_o.1 hl ha
                  simp [hd, this]
                · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
                  have := hpin_ne g.rhs hwf_o.2 hr ha
                  simp [hd, this]
          | wire rw neg =>
              rw [hrep] at hact' hrep_wf
              dsimp only [substWireInGate] at hact'
              simp only [B2Out.valid, decide_eq_true_eq] at hrep_wf
              have hpin_w : ∀ origW : Nat, origW < n + (t + 1) →
                  isActiveWire C' S
                    (if origW = n + j then rw else if origW < n + j then origW else origW - 1) = true →
                  isActiveWire C S origW = true := by
                intro origW horig ha
                by_cases heq : origW = n + j
                · subst heq
                  simp only [↓reduceIte] at ha
                  have h1 := ih rw (by omega) (by omega) ha
                  simp only [hrep_wf, ↓reduceIte] at h1
                  exact hrep_act rw neg hrep h1
                · simp only [heq, ↓reduceIte] at ha
                  exact hpin_ne origW horig heq ha
              have hfl := dependsOnly_flip g.op
              have hfl2 := dependsOnly_flip g.op.flipLeft
              have hd_op :
                  (let op₁ := if decide (g.lhs = n + j) && neg then g.op.flipLeft else g.op
                   let op₂ := if decide (g.rhs = n + j) && neg then op₁.flipRight else op₁
                   op₂.dependsOnlyRight = g.op.dependsOnlyRight ∧
                   op₂.dependsOnlyLeft = g.op.dependsOnlyLeft) := by
                cases neg <;> by_cases hl : g.lhs = n + j <;> by_cases hr : g.rhs = n + j <;>
                  simp [hl, hr, hfl.1, hfl.2.1, hfl.2.2.1, hfl.2.2.2,
                    hfl2.2.2.1, hfl2.2.2.2]
              dsimp only at hd_op
              rw [hd_op.1, hd_op.2] at hact'
              rcases Bool.or_eq_true_iff.mp hact' with h1 | h2
              · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
                have := hpin_w g.lhs hwf_o.1 ha
                simp [hd, this]
              · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
                have := hpin_w g.rhs hwf_o.2 ha
                simp [hd, this]

/-- Count of active gates in `C` relative to `S` excluding gate indices listed in `E`. -/
def activeGateCountExcept (C : B2Circuit) (S : List Nat) (E : List Nat) : Nat :=
  ((List.range C.gates.length).filter fun t =>
    decide (t ∉ E) && isActiveWire C S (C.varCount + t)).length

/-- With an empty exclusion list, `activeGateCountExcept` equals `activeGateCount`. -/
theorem activeGateCountExcept_nil (C : B2Circuit) (S : List Nat) :
    activeGateCountExcept C S [] = activeGateCount C S := by
  simp [activeGateCountExcept, activeGateCount]

/-- Helper: partitioning a filtered list by a Boolean predicate `q`. -/
theorem filter_length_add_not (xs : List Nat) (p q : Nat → Bool) :
    (xs.filter fun t => q t && p t).length +
    (xs.filter fun t => !q t && p t).length =
    (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases hqx : q x <;> cases hpx : p x <;> simp [hqx, hpx] <;> omega

/-- Initializing `activeGateCountExcept` on a duplicate-free list `E` of in-bounds active gate indices
subtracts exactly `E.length` from `activeGateCount C S`. -/
theorem activeGateCountExcept_init (C : B2Circuit) (S : List Nat) (E : List Nat)
    (hnd : E.Nodup) (hbound : ∀ e ∈ E, e < C.gates.length)
    (hact : ∀ e ∈ E, isActiveWire C S (C.varCount + e) = true) :
    activeGateCountExcept C S E + E.length = activeGateCount C S := by
  have hpart := filter_length_add_not (List.range C.gates.length)
    (fun t => isActiveWire C S (C.varCount + t)) (fun t => decide (t ∉ E))
  have hmem_len : ((List.range C.gates.length).filter fun t =>
      !decide (t ∉ E) && isActiveWire C S (C.varCount + t)).length = E.length := by
    have hperm : ((List.range C.gates.length).filter fun t =>
        !decide (t ∉ E) && isActiveWire C S (C.varCount + t)).Perm E := by
      refine (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range) hnd).mpr fun t => ?_
      simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, Classical.not_not]
      constructor
      · rintro ⟨_, htE, _⟩; exact htE
      · intro htE; exact ⟨hbound t htE, htE, hact t htE⟩
    exact hperm.length_eq
  dsimp only [activeGateCountExcept, activeGateCount]
  omega

/-- Monotonicity of `activeGateCountExcept` when gate counts match and active wires only shrink. -/
theorem activeGateCountExcept_mono_active {C₁ C₂ : B2Circuit} {S₁ S₂ : List Nat} (E : List Nat)
    (hlen : C₁.gates.length = C₂.gates.length)
    (himp : ∀ t < C₁.gates.length,
      isActiveWire C₁ S₁ (C₁.varCount + t) = true →
      isActiveWire C₂ S₂ (C₂.varCount + t) = true) :
    activeGateCountExcept C₁ S₁ E ≤ activeGateCountExcept C₂ S₂ E := by
  dsimp only [activeGateCountExcept]
  rw [hlen]
  have hind : ∀ (xs : List Nat) (p q : Nat → Bool),
      (∀ x ∈ xs, p x = true → q x = true) →
      (xs.filter p).length ≤ (xs.filter q).length := by
    intro xs p q hpq
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons x xs ih =>
        simp only [List.filter_cons]
        have hxs := ih fun y hy => hpq y (List.mem_cons_of_mem x hy)
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · have hqx := hpq x List.mem_cons_self hpx
          simp only [hqx, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ hxs
  refine hind _ _ _ fun t ht h => ?_
  rw [List.mem_range] at ht
  rcases Bool.and_eq_true_iff.mp h with ⟨hnE, ha⟩
  rw [hnE, himp t (by omega) ha]; rfl

/-- Shift an exclusion list `E` downward after removing gate `j`. -/
def shiftExcl (j : Nat) (E : List Nat) : List Nat :=
  (E.filter fun t => t != j).map fun t => if t < j then t else t - 1

/-- Removing gate `j` with an activity-monotone replacement never increases `activeGateCountExcept`
when `E` is updated via `shiftExcl j E`. -/
theorem activeGateCountExcept_removeGate {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    (E : List Nat) {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep_wf : rep.valid (C.varCount + j) = true)
    (hrep_act : ∀ w neg, rep = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true) :
    activeGateCountExcept (C.removeGate j rep) S (shiftExcl j E) ≤
      activeGateCountExcept C S E := by
  set C' := C.removeGate j rep
  have hlen' : C'.gates.length = C.gates.length - 1 := by
    have hsz : C'.gates.length + 1 = C.gates.length := C.removeGate_size hj rep
    omega
  let u : Nat → Nat := fun t' => if t' < j then t' else t' + 1
  have hu_inj : ∀ a b, u a = u b → a = b := by
    intro a b h
    dsimp only [u] at h
    by_cases ha : a < j <;> by_cases hb : b < j <;> simp only [ha, hb, ↓reduceIte] at h <;> omega
  let L₁ := (List.range C'.gates.length).filter fun t' =>
    decide (t' ∉ shiftExcl j E) && isActiveWire C' S (C'.varCount + t')
  let L₂ := (List.range C.gates.length).filter fun t =>
    decide (t ∉ E) && isActiveWire C S (C.varCount + t)
  have hsub : ∀ x ∈ L₁.map u, x ∈ L₂ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t', ht', rfl⟩
    have ht'r : t' < C'.gates.length := List.mem_range.mp (List.mem_filter.mp ht').1
    have ht'p := (List.mem_filter.mp ht').2
    rcases Bool.and_eq_true_iff.mp ht'p with ⟨hnE', ha'⟩
    have hnE'_p : t' ∉ shiftExcl j E := of_decide_eq_true hnE'
    have hact_u : isActiveWire C S (C.varCount + u t') = true := by
      have himp := removeGate_isActiveWire_imp hwf S hj hrep_wf hrep_act
        (C.varCount + t') (by omega) ha'
      have hcond : (if C.varCount + t' < C.varCount + j then C.varCount + t' else C.varCount + t' + 1) =
          C.varCount + u t' := by
        dsimp only [u]
        by_cases hlt : t' < j
        · have h1 : C.varCount + t' < C.varCount + j := by omega
          simp only [hlt, h1, ↓reduceIte]
        · have h1 : ¬ (C.varCount + t' < C.varCount + j) := by omega
          simp only [hlt, h1, ↓reduceIte]; omega
      rwa [hcond] at himp
    have hu_notE : u t' ∉ E := by
      intro hmem
      apply hnE'_p
      dsimp only [shiftExcl]
      refine List.mem_map.mpr ⟨u t', List.mem_filter.mpr ⟨hmem, ?_⟩, ?_⟩
      · dsimp only [u]
        by_cases hlt : t' < j
        · simp only [hlt, ↓reduceIte, bne_iff_ne]; omega
        · simp only [hlt, ↓reduceIte, bne_iff_ne]; omega
      · dsimp only [u]
        by_cases hlt : t' < j
        · simp only [hlt, ↓reduceIte]
        · have hnot : ¬ (t' + 1 < j) := by omega
          simp only [hlt, hnot, ↓reduceIte]; omega
    refine List.mem_filter.mpr ⟨List.mem_range.mpr ?_, ?_⟩
    · dsimp only [u]; by_cases hlt : t' < j <;> simp only [hlt, ↓reduceIte] <;> omega
    · simp [hu_notE, hact_u]
  have hnd1 : (L₁.map u).Nodup :=
    List.Nodup.map hu_inj (List.Nodup.filter _ List.nodup_range)
  have hle : (L₁.map u).length ≤ L₂.length := by
    have hsub_len : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A
      induction A with
      | nil => intro B _ _; exact Nat.zero_le _
      | cons a as ih =>
          intro B hnd hsub'
          have haB : a ∈ B := hsub' a List.mem_cons_self
          have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
          have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
          have hsub_er : ∀ x ∈ as, x ∈ B.erase a := by
            intro x hx
            have hne : x ≠ a := fun h => ha_not (h ▸ hx)
            exact List.mem_erase_of_ne hne |>.mpr (hsub' x (List.mem_cons_of_mem a hx))
          have h1 := ih (B.erase a) hnd_as hsub_er
          have h2 : (B.erase a).length + 1 = B.length := by
            rw [List.length_erase_of_mem haB]
            have : 0 < B.length := List.length_pos_of_mem haB
            omega
          simp only [List.length_cons]; omega
    exact hsub_len _ _ hnd1 hsub
  dsimp only [activeGateCountExcept]
  simpa only [List.length_map] using hle

/-- Removing any gate with an activity-monotone replacement never increases `activeGateCount`. -/
theorem removeGate_activeGateCount_le {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep_wf : rep.valid (C.varCount + j) = true)
    (hrep_act : ∀ w neg, rep = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true) :
    activeGateCount (C.removeGate j rep) S ≤ activeGateCount C S := by
  have h := activeGateCountExcept_removeGate hwf S [] hj hrep_wf hrep_act
  simpa only [shiftExcl, List.filter_nil, List.map_nil, activeGateCountExcept_nil] using h

/-- Removing an ACTIVE gate `j` with an activity-monotone replacement strictly drops
`activeGateCount` by at least `1`. -/
theorem removeGate_activeGateCount_lt {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) (hact : isActiveWire C S (C.varCount + j) = true)
    {rep : B2Out} (hrep_wf : rep.valid (C.varCount + j) = true)
    (hrep_act : ∀ w neg, rep = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true) :
    activeGateCount (C.removeGate j rep) S + 1 ≤ activeGateCount C S := by
  have h1 := activeGateCountExcept_removeGate hwf S [j] hj hrep_wf hrep_act
  have hsh : shiftExcl j [j] = [] := by simp [shiftExcl]
  rw [hsh, activeGateCountExcept_nil] at h1
  have h2 := activeGateCountExcept_init C S [j] (List.nodup_singleton j)
    (fun e he => by rw [List.mem_singleton.mp he]; exact hj)
    (fun e he => by rw [List.mem_singleton.mp he]; exact hact)
  simp only [List.length_singleton] at h2
  omega

/-- Helper: a non-constant operation with `dependsOnlyLeft = true` has `dependsOnlyRight = false`. -/
theorem dependsOnlyRight_false_of_not_const_left {op : B2Op}
    (hc : op.isConst ≠ true) (hdl : op.dependsOnlyLeft = true) :
    op.dependsOnlyRight = false := by
  rcases op with ⟨a, b, c, d⟩
  revert hc hdl
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Helper: if `op.diagOp` is non-constant, `op` cannot ignore both inputs. -/
theorem not_both_dependsOnly_of_diagOp_not_const {op : B2Op}
    (hc : op.diagOp.isConst ≠ true) :
    op.dependsOnlyRight = false ∨ op.dependsOnlyLeft = false := by
  rcases op with ⟨a, b, c, d⟩
  revert hc
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Helper: `g.toOut` on a degenerate gate `g` satisfies the activity-monotonicity precondition. -/
theorem toOut_hrep_act_of_isDegenerate {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) :
    ∀ w neg, (C.gates[j]'hj).toOut = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true := by
  intro w neg hwout hactw
  rw [isActiveWire_gate hwf S hj]
  dsimp only [B2Gate.toOut] at hwout
  by_cases hc : (C.gates[j]'hj).op.isConst = true
  · simp [hc] at hwout
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hwout
    by_cases hdl : (C.gates[j]'hj).op.dependsOnlyLeft = true
    · simp only [hdl, ↓reduceIte] at hwout
      injection hwout with hw _
      subst hw
      have hdr := dependsOnlyRight_false_of_not_const_left hc hdl
      simp [hdr, hactw]
    · simp only [hdl, Bool.false_eq_true, ↓reduceIte] at hwout
      injection hwout with hw _
      subst hw
      have hdl_f : (C.gates[j]'hj).op.dependsOnlyLeft = false := by
        cases h : (C.gates[j]'hj).op.dependsOnlyLeft
        · rfl
        · exact absurd h hdl
      simp [hdl_f, hactw]

/-- Helper: diagonalizing a self-input gate (`g.lhs = g.rhs`) satisfies the activity-monotonicity
precondition. -/
theorem diagOp_toOut_hrep_act {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) (hself : (C.gates[j]'hj).lhs = (C.gates[j]'hj).rhs) :
    ∀ w neg, (B2Gate.mk (C.gates[j]'hj).op.diagOp (C.gates[j]'hj).lhs (C.gates[j]'hj).rhs).toOut =
        .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true := by
  intro w neg hwout hactw
  rw [isActiveWire_gate hwf S hj]
  dsimp only [B2Gate.toOut] at hwout
  by_cases hc : (C.gates[j]'hj).op.diagOp.isConst = true
  · simp [hc] at hwout
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hwout
    have hw_eq : w = (C.gates[j]'hj).lhs := by
      split_ifs at hwout with hdl
      · injection hwout with hw _; exact hw.symm
      · injection hwout with hw _; rw [← hself] at hw; exact hw.symm
    subst hw_eq
    rcases not_both_dependsOnly_of_diagOp_not_const hc with hdr | hdl
    · simp [hdr, hactw]
    · rw [← hself]; simp [hdl, hactw]

/-- `C.simplify` never increases `activeGateCount C S` for any `WellFormed` circuit `C`. -/
theorem simplify_activeGateCount_le {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat) :
    activeGateCount C.simplify S ≤ activeGateCount C S := by
  have hstep : ∀ C₁ C₂ : B2Circuit, C₁.WellFormed → C₁.simplifyStep = some C₂ →
      C₂.WellFormed ∧ activeGateCount C₂ S ≤ activeGateCount C₁ S := by
    intro C₁ C₂ hwf₁ hs
    dsimp only [B2Circuit.simplifyStep] at hs
    cases hfind : (List.range C₁.gates.length).find? _ with
    | none => rw [hfind] at hs; cases hs
    | some j =>
        have hmem := List.mem_of_find?_eq_some hfind
        have hj : j < C₁.gates.length := List.mem_range.mp hmem
        rw [hfind] at hs; dsimp only at hs
        rw [List.getElem?_eq_getElem hj] at hs; dsimp only at hs
        have hwf_j := hwf₁.2 ⟨j, hj⟩
        dsimp only at hwf_j
        split_ifs at hs with hdeg hself <;> injection hs with hEq <;> subst hEq
        · have hrep_wf : (C₁.gates[j]'hj).toOut.valid (C₁.varCount + j) = true := by
            dsimp only [B2Gate.toOut]
            split_ifs <;> simp [B2Out.valid, hwf_j.1, hwf_j.2]
          exact ⟨C₁.removeGate_wellFormed hwf₁ hj hrep_wf,
            removeGate_activeGateCount_le hwf₁ S hj hrep_wf
              (toOut_hrep_act_of_isDegenerate hwf₁ S hj)⟩
        · have hrep_wf : (B2Gate.mk (C₁.gates[j]'hj).op.diagOp
              (C₁.gates[j]'hj).lhs (C₁.gates[j]'hj).rhs).toOut.valid (C₁.varCount + j) = true := by
            dsimp only [B2Gate.toOut]
            split_ifs <;> simp [B2Out.valid, hwf_j.1, hwf_j.2]
          exact ⟨C₁.removeGate_wellFormed hwf₁ hj hrep_wf,
            removeGate_activeGateCount_le hwf₁ S hj hrep_wf
              (diagOp_toOut_hrep_act hwf₁ S hj hself)⟩
        · exact ⟨C₁.removeGate_wellFormed hwf₁ hj rfl,
            removeGate_activeGateCount_le hwf₁ S hj rfl (fun _ _ h => by cases h)⟩
  have hfuel : ∀ fuel C₁, C₁.WellFormed →
      activeGateCount (C₁.simplifyFuel fuel) S ≤ activeGateCount C₁ S := by
    intro fuel
    induction fuel with
    | zero => intro C₁ _; exact Nat.le_refl _
    | succ fuel ih =>
        intro C₁ hwf₁
        dsimp only [B2Circuit.simplifyFuel]
        cases hs : C₁.simplifyStep with
        | none => exact Nat.le_refl _
        | some C₂ =>
            obtain ⟨hwf₂, hle⟩ := hstep C₁ C₂ hwf₁ hs
            exact Nat.le_trans (ih C₂ hwf₂) hle
  exact hfuel C.gates.length C hwf

/-- Restricting variable `i` to constant `b` via `restrictVarKeep` never increases `isActiveWire`
when `S' ⊆ S`. -/
theorem restrictVarKeep_isActiveWire_imp {C : B2Circuit} (hwf : C.WellFormed)
    (hvc : 2 ≤ C.varCount) {S S' : List Nat} (i : Nat) (b : Bool)
    (hsub : ∀ x ∈ S', x ∈ S) :
    ∀ w < C.varCount + C.gates.length,
      isActiveWire (C.restrictVarKeep i b) S' w = true →
      isActiveWire C S w = true := by
  set C' := C.restrictVarKeep i b
  have hwf' : C'.WellFormed := C.restrictVarKeep_wellFormed hwf i b hvc
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_map _
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw hact'
      by_cases hwn : w < C.varCount
      · rw [isActiveWire_input C' S' hwn] at hact'
        rw [isActiveWire_input C S hwn]
        exact decide_eq_true (hsub w (of_decide_eq_true hact'))
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have ht' : t < C'.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq] at hact' ⊢
        rw [← hvc', isActiveWire_gate hwf' S' ht'] at hact'
        rw [isActiveWire_gate hwf S ht]
        set g := C.gates[t]'ht
        have hget : C'.gates[t]'ht' =
            (let dummy := if i = 0 then 1 else 0
             if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), dummy, dummy⟩
             else if g.lhs = i then ⟨g.op.fixLeft b, dummy, g.rhs⟩
             else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, dummy⟩
             else g) := by
          dsimp only [C', B2Circuit.restrictVarKeep, g]
          exact List.getElem_map _
        rw [hget] at hact'
        dsimp only at hact'
        have hwf_t : g.lhs < C.varCount + t ∧ g.rhs < C.varCount + t := hwf.2 ⟨t, ht⟩
        by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i <;>
          simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at hact'
        · have hconst : (B2Op.constOp (g.op.eval b b)).dependsOnlyRight = true ∧
              (B2Op.constOp (g.op.eval b b)).dependsOnlyLeft = true := by
            cases g.op.eval b b <;> decide
          simp [hconst.1, hconst.2] at hact'
        · have hdr : (g.op.fixLeft b).dependsOnlyRight = true := dependsOnlyRight_fixLeft _ _
          simp only [hdr, Bool.not_true, Bool.false_and, Bool.false_or] at hact'
          rcases Bool.and_eq_true_iff.mp hact' with ⟨hdl_f, haR⟩
          simp only [Bool.not_eq_true'] at hdl_f
          have hdl_g := dependsOnlyLeft_false_of_fixLeft hdl_f
          have hR := ih g.rhs (by omega) (by omega) haR
          simp [hdl_g, hR]
        · have hdl : (g.op.fixRight b).dependsOnlyLeft = true := dependsOnlyLeft_fixRight _ _
          simp only [hdl, Bool.not_true, Bool.false_and, Bool.or_false] at hact'
          rcases Bool.and_eq_true_iff.mp hact' with ⟨hdr_f, haL⟩
          simp only [Bool.not_eq_true'] at hdr_f
          have hdr_g := dependsOnlyRight_false_of_fixRight hdr_f
          have hL := ih g.lhs (by omega) (by omega) haL
          simp [hdr_g, hL]
        · rcases Bool.or_eq_true_iff.mp hact' with h1 | h2
          · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
            have hL := ih g.lhs (by omega) (by omega) ha
            simp [hd, hL]
          · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
            have hR := ih g.rhs (by omega) (by omega) ha
            simp [hd, hR]

/-- `restrictVarKeep` never increases `totalAndGateCount`. -/
theorem restrictVarKeep_totalAndGateCount_le (C : B2Circuit) (i : Nat) (b : Bool) :
    totalAndGateCount (C.restrictVarKeep i b) ≤ totalAndGateCount C := by
  dsimp only [totalAndGateCount, B2Circuit.restrictVarKeep]
  induction C.gates with
  | nil => exact Nat.le_refl 0
  | cons g gs ih =>
      simp only [List.map_cons, List.filter_cons]
      have himp : (if g.lhs = i ∧ g.rhs = i then B2Gate.mk (.constOp (g.op.eval b b))
            (if i = 0 then 1 else 0) (if i = 0 then 1 else 0)
          else if g.lhs = i then ⟨g.op.fixLeft b, if i = 0 then 1 else 0, g.rhs⟩
          else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, if i = 0 then 1 else 0⟩
          else g).op.isAndType = true → g.op.isAndType = true := by
        intro h
        by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i <;>
          simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at h
        · cases g.op.eval b b <;> simp [B2Op.constOp, B2Op.isAndType, B2Op.isDegenerate,
            B2Op.dependsOnlyLeft] at h
        · rw [fixLeft_isAndType_false] at h; cases h
        · rw [fixRight_isAndType_false] at h; cases h
        · exact h
      cases h1 : (if g.lhs = i ∧ g.rhs = i then B2Gate.mk (.constOp (g.op.eval b b))
            (if i = 0 then 1 else 0) (if i = 0 then 1 else 0)
          else if g.lhs = i then ⟨g.op.fixLeft b, if i = 0 then 1 else 0, g.rhs⟩
          else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, if i = 0 then 1 else 0⟩
          else g).op.isAndType
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases g.op.isAndType <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have h2 := himp h1
        simp only [h2, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ ih

/-- `partitionDownwardClosed` preserves `activeGateCount` and `activeAndGateCount` for ANY
downward-closed predicate `keep`. -/
theorem partitionDownwardClosed_activeGateCount_eq {C : B2Circuit} (hwf : C.WellFormed)
    (S : List Nat) (keep : Nat → Bool)
    (hdc : ∀ j (hj : j < C.gates.length), keep (C.varCount + j) = true →
      (C.gates[j]'hj).lhs ≥ C.varCount → keep (C.gates[j]'hj).lhs = true)
    (hdcR : ∀ j (hj : j < C.gates.length), keep (C.varCount + j) = true →
      (C.gates[j]'hj).rhs ≥ C.varCount → keep (C.gates[j]'hj).rhs = true) :
    activeGateCount (C.partitionDownwardClosed keep) S = activeGateCount C S ∧
    activeAndGateCount (C.partitionDownwardClosed keep) S = activeAndGateCount C S := by
  have hspec := C.partitionDownwardClosed_spec hwf keep hdc hdcR
  set n := C.varCount
  set trueIdx := (List.range C.gates.length).filter (fun j => keep (n + j))
  set falseIdx := (List.range C.gates.length).filter (fun j => !(keep (n + j)))
  set order := trueIdx ++ falseIdx
  set C' := C.partitionDownwardClosed keep
  have hwf' : C'.WellFormed := hspec.1
  have hgate' := hspec.2.2
  have hvc' : C'.varCount = n := rfl
  have hsz' : C'.gates.length = C.gates.length := C.partitionDownwardClosed_size keep
  have hlen_ord : order.length = C.gates.length := by
    dsimp only [order, trueIdx, falseIdx]
    rw [List.length_append]
    have hfl : ∀ (xs : List Nat) (p : Nat → Bool),
        (xs.filter p).length + (xs.filter fun x => !p x).length = xs.length := by
      intro xs p; induction xs with
      | nil => rfl
      | cons x xs ih =>
          cases hpx : p x <;> simp [hpx] <;> omega
    rw [hfl, List.length_range]
  have hmem_ord : ∀ k, k ∈ order ↔ k < C.gates.length := by
    intro k
    dsimp only [order, trueIdx, falseIdx]
    rw [List.mem_append, List.mem_filter, List.mem_filter, List.mem_range]
    constructor
    · rintro (⟨hk, _⟩ | ⟨hk, _⟩) <;> exact hk
    · intro hk; cases keep (n + k) <;> simp [hk]
  have hnodup_ord : order.Nodup := by
    apply List.Nodup.append (List.Nodup.filter _ List.nodup_range)
      (List.Nodup.filter _ List.nodup_range)
    intro k hk1 hk2
    rw [List.mem_filter] at hk1 hk2
    have h2 := hk2.2; rw [hk1.2] at h2; cases h2
  have hact_eq : ∀ t (ht : t < order.length),
      isActiveWire C' S (n + t) = isActiveWire C S (n + order[t]'ht) := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
        intro ht
        have ht' : t < C'.gates.length := by omega
        have hord_lt : order[t]'ht < C.gates.length := (hmem_ord _).mp (List.getElem_mem ht)
        have hg_t := hgate' t ht
        have hbang : C.gates[order[t]'ht]! = C.gates[order[t]'ht]'hord_lt := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hord_lt]; rfl
        rw [hbang] at hg_t
        rw [← hvc', isActiveWire_gate hwf' S ht', hvc']
        rw [isActiveWire_gate hwf S hord_lt]
        have hlt_t := hwf'.2 ⟨t, ht'⟩
        dsimp only at hlt_t
        have hop_eq : (C'.gates[t]'ht').op = (C.gates[order[t]'ht]'hord_lt).op := by rw [hg_t]
        have hl_ok : isActiveWire C' S (C'.gates[t]'ht').lhs =
            isActiveWire C S (C.gates[order[t]'ht]'hord_lt).lhs := by
          have hl_lt : (C'.gates[t]'ht').lhs < n + t := hlt_t.1
          rw [hg_t] at hl_lt ⊢
          dsimp only at hl_lt ⊢
          by_cases hwn : (C.gates[order[t]'ht]'hord_lt).lhs < C.varCount
          · simp only [hwn, ↓reduceIte]
            rw [isActiveWire_input C' S hwn, isActiveWire_input C S hwn]
          · simp only [hwn, ↓reduceIte] at hl_lt ⊢
            change n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n) < n + t at hl_lt
            have hidx_lt : order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n) < t := by omega
            have hidx_ord : order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n) < order.length :=
              Nat.lt_trans hidx_lt ht
            change isActiveWire C' S (n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n)) = _
            rw [ih _ hidx_lt hidx_ord]
            have hget : order[order.idxOf ((C.gates[order[t]'ht]'hord_lt).lhs - n)]'hidx_ord =
                (C.gates[order[t]'ht]'hord_lt).lhs - n := List.getElem_idxOf hidx_ord
            rw [hget]; congr 1; omega
        have hr_ok : isActiveWire C' S (C'.gates[t]'ht').rhs =
            isActiveWire C S (C.gates[order[t]'ht]'hord_lt).rhs := by
          have hr_lt : (C'.gates[t]'ht').rhs < n + t := hlt_t.2
          rw [hg_t] at hr_lt ⊢
          dsimp only at hr_lt ⊢
          by_cases hwn : (C.gates[order[t]'ht]'hord_lt).rhs < C.varCount
          · simp only [hwn, ↓reduceIte]
            rw [isActiveWire_input C' S hwn, isActiveWire_input C S hwn]
          · simp only [hwn, ↓reduceIte] at hr_lt ⊢
            change n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n) < n + t at hr_lt
            have hidx_lt : order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n) < t := by omega
            have hidx_ord : order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n) < order.length :=
              Nat.lt_trans hidx_lt ht
            change isActiveWire C' S (n + order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n)) = _
            rw [ih _ hidx_lt hidx_ord]
            have hget : order[order.idxOf ((C.gates[order[t]'ht]'hord_lt).rhs - n)]'hidx_ord =
                (C.gates[order[t]'ht]'hord_lt).rhs - n := List.getElem_idxOf hidx_ord
            rw [hget]; congr 1; omega
        rw [hop_eq, hl_ok, hr_ok]
  constructor
  · dsimp only [activeGateCount]
    rw [hsz']
    exact filter_range_length_eq_of_perm _ _ order hnodup_ord hlen_ord hmem_ord hact_eq
  · dsimp only [activeAndGateCount]
    rw [hsz']
    refine filter_range_length_eq_of_perm _ _ order hnodup_ord hlen_ord hmem_ord fun t ht => ?_
    have ht' : t < C'.gates.length := by omega
    have hord_lt : order[t]'ht < C.gates.length := (hmem_ord _).mp (List.getElem_mem ht)
    rw [hvc', hact_eq t ht, List.getElem?_eq_getElem ht', List.getElem?_eq_getElem hord_lt]
    have hg_t := hgate' t ht
    have hbang : C.gates[order[t]'ht]! = C.gates[order[t]'ht]'hord_lt := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hord_lt]; rfl
    rw [hbang] at hg_t
    rw [hg_t]

/-! ## Section 3: Wire Evaluation, Single-Gate Replacement, Wire Substitution & XOR Reassociation -/

/-- Value of wire `w` when evaluating `B2Circuit` `C` on input word `z`. -/
def evalWire (C : B2Circuit) (z : Word) (w : Nat) : Bool :=
  OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) w

/-- For any input wire `i < C.varCount`, `evalWire C z i = OracleCircuit.lookup z i`. -/
theorem evalWire_input (C : B2Circuit) (z : Word) {i : Nat} (hi : i < C.varCount) :
    evalWire C z i = OracleCircuit.lookup z i := by
  dsimp only [evalWire]
  rw [evalB2Gates_prefix C.gates (padInput C.varCount z) (by rw [padInput_length]; exact hi),
    lookup_padInput z hi]

/-- For any gate `j < C.gates.length` of a `WellFormed` circuit, `evalWire` satisfies the
gate evaluation recurrence. -/
theorem evalWire_gate {C : B2Circuit} (hwf : C.WellFormed) (z : Word)
    {j : Nat} (hj : j < C.gates.length) :
    evalWire C z (C.varCount + j) =
      (C.gates[j]'hj).op.eval (evalWire C z (C.gates[j]'hj).lhs)
        (evalWire C z (C.gates[j]'hj).rhs) := by
  have hsp : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    have h2 : C.gates[j]'hj :: C.gates.drop (j + 1) = C.gates.drop j := List.cons_getElem_drop_succ
    rw [← h2] at h1
    exact h1.symm
  set pfx := evalB2Gates (C.gates.take j) (padInput C.varCount z)
  have hpfx_len : pfx.length = C.varCount + j := by
    dsimp only [pfx]
    rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hlt := hwf.2 ⟨j, hj⟩
  dsimp only at hlt
  have hfull : evalB2Gates C.gates (padInput C.varCount z) =
      evalB2Gates (C.gates.drop (j + 1))
        (pfx ++ [(C.gates[j]'hj).op.eval (OracleCircuit.lookup pfx (C.gates[j]'hj).lhs)
          (OracleCircuit.lookup pfx (C.gates[j]'hj).rhs)]) := by
    dsimp only [pfx]
    conv_lhs => rw [hsp, evalB2Gates_append]
    rfl
  have hl_eq : evalWire C z (C.gates[j]'hj).lhs = OracleCircuit.lookup pfx (C.gates[j]'hj).lhs := by
    dsimp only [evalWire]
    rw [hfull, evalB2Gates_prefix _ _ (by
      rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
    exact lookup_append_left_lt (by rw [hpfx_len]; exact hlt.1)
  have hr_eq : evalWire C z (C.gates[j]'hj).rhs = OracleCircuit.lookup pfx (C.gates[j]'hj).rhs := by
    dsimp only [evalWire]
    rw [hfull, evalB2Gates_prefix _ _ (by
      rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
    exact lookup_append_left_lt (by rw [hpfx_len]; exact hlt.2)
  rw [hl_eq, hr_eq]
  dsimp only [evalWire]
  rw [hfull, evalB2Gates_prefix _ _ (by
    rw [List.length_append, List.length_singleton, hpfx_len]; omega)]
  exact lookup_append_singleton_eq hpfx_len

/-- Evaluating `C.out` via `evalWire`. -/
theorem eval_eq_evalOut_wire (C : B2Circuit) (z : Word) :
    C.eval z = match C.out with
      | .const b => b
      | .wire w neg => xor (evalWire C z w) neg := by
  dsimp only [B2Circuit.eval, evalWire]
  cases C.out <;> rfl

/-- Surgical single-gate replacement: replace gate `k` in `C.gates` with `gNew`. -/
def replaceGateAt (C : B2Circuit) (k : Nat) (gNew : B2Gate) : B2Circuit :=
  ⟨C.varCount, C.gates.set k gNew, C.out⟩

/-- `replaceGateAt` preserves `varCount` and `size`. -/
theorem replaceGateAt_size (C : B2Circuit) (k : Nat) (gNew : B2Gate) :
    (replaceGateAt C k gNew).size = C.size :=
  List.length_set

/-- `replaceGateAt` preserves `WellFormed` when `gNew` reads strictly earlier wires (`< C.varCount + k`). -/
theorem replaceGateAt_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.gates.length) {gNew : B2Gate}
    (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k) :
    (replaceGateAt C k gNew).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [replaceGateAt]; rw [List.length_set]; exact hwf.1
  · intro i hi
    dsimp only [replaceGateAt] at hi ⊢
    have hi' : i < C.gates.length := by rw [List.length_set] at hi; exact hi
    by_cases hik : i = k
    · subst hik
      rw [List.getElem_set_self]; exact hg
    · rw [List.getElem_set_ne (Ne.symm hik)]
      exact hwf.2 ⟨i, hi'⟩

/-- If `gNew` evaluates pointwise to the same value as `C.gates[k]` on `z`, then EVERY wire in
`replaceGateAt C k gNew` evaluates identically to `C` on `z`, hence `eval` is preserved. -/
theorem replaceGateAt_evalWire {C : B2Circuit} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.gates.length) {gNew : B2Gate}
    (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k) (z : Word)
    (heq : gNew.op.eval (evalWire C z gNew.lhs) (evalWire C z gNew.rhs) =
      evalWire C z (C.varCount + k)) :
    ∀ w < C.varCount + C.gates.length, evalWire (replaceGateAt C k gNew) z w = evalWire C z w := by
  set C' := replaceGateAt C k gNew
  have hwf' : C'.WellFormed := replaceGateAt_wellFormed hwf hk hg
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_set
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases hwn : w < C.varCount
      · rw [evalWire_input C' z hwn, evalWire_input C z hwn]
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have ht' : t < C'.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq, ← hvc', evalWire_gate hwf' z ht', hvc']
        by_cases htk : t = k
        · subst htk
          have hget : C'.gates[t]'ht' = gNew := List.getElem_set_self (h := ht')
          rw [hget, ih gNew.lhs (by omega) (by omega), ih gNew.rhs (by omega) (by omega), heq]
        · have hget : C'.gates[t]'ht' = C.gates[t]'ht := List.getElem_set_ne (Ne.symm htk) (hj := ht')
          have hwf_t := hwf.2 ⟨t, ht⟩
          dsimp only at hwf_t
          rw [hget, evalWire_gate hwf z ht,
            ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- Pointwise evaluation preservation for `replaceGateAt`. -/
theorem replaceGateAt_eval {C : B2Circuit} (hwf : C.WellFormed)
    {k : Nat} (hk : k < C.gates.length) {gNew : B2Gate}
    (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k)
    (heq : ∀ z, z.length = C.varCount →
      gNew.op.eval (evalWire C z gNew.lhs) (evalWire C z gNew.rhs) =
      evalWire C z (C.varCount + k)) :
    ∀ z, z.length = C.varCount → (replaceGateAt C k gNew).eval z = C.eval z := by
  intro z hz
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire]
  have hout' : (replaceGateAt C k gNew).out = C.out := rfl
  rw [hout']
  have hco := hwf.1
  cases ho : C.out with
  | const b => rfl
  | wire w neg =>
      rw [ho] at hco
      have hw : w < C.varCount + C.gates.length := of_decide_eq_true hco
      dsimp only
      rw [replaceGateAt_evalWire hwf hk hg z (heq z hz) w hw]

/-- `replaceGateAt` never increases `isActiveWire` (and hence `activeGateCount`) when `gNew`
only makes wire `C.varCount + k` active if it was already active in `C`. -/
theorem replaceGateAt_isActiveWire_imp {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {k : Nat} (hk : k < C.gates.length) {gNew : B2Gate}
    (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k)
    (hact : ((!gNew.op.dependsOnlyRight && isActiveWire C S gNew.lhs) ||
             (!gNew.op.dependsOnlyLeft && isActiveWire C S gNew.rhs)) = true →
            isActiveWire C S (C.varCount + k) = true) :
    ∀ w < C.varCount + C.gates.length,
      isActiveWire (replaceGateAt C k gNew) S w = true → isActiveWire C S w = true := by
  set C' := replaceGateAt C k gNew
  have hwf' : C'.WellFormed := replaceGateAt_wellFormed hwf hk hg
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_set
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw ha'
      by_cases hwn : w < C.varCount
      · rw [isActiveWire_input C' S hwn] at ha'
        rw [isActiveWire_input C S hwn]; exact ha'
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have ht' : t < C'.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq] at ha' ⊢
        rw [← hvc', isActiveWire_gate hwf' S ht'] at ha'
        by_cases htk : t = k
        · subst htk
          have hget : C'.gates[t]'ht' = gNew := List.getElem_set_self (h := ht')
          rw [hget] at ha'
          apply hact
          rcases Bool.or_eq_true_iff.mp ha' with h1 | h2
          · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
            simp [hd, ih gNew.lhs (by omega) (by omega) ha]
          · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
            simp [hd, ih gNew.rhs (by omega) (by omega) ha]
        · have hget : C'.gates[t]'ht' = C.gates[t]'ht := List.getElem_set_ne (Ne.symm htk) (hj := ht')
          have hwf_t := hwf.2 ⟨t, ht⟩
          dsimp only at hwf_t
          rw [hget] at ha'
          rw [isActiveWire_gate hwf S ht]
          rcases Bool.or_eq_true_iff.mp ha' with h1 | h2
          · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
            simp [hd, ih _ (by omega) (by omega) ha]
          · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
            simp [hd, ih _ (by omega) (by omega) ha]

/-- Substitute input variable `i` by wire `w` with polarity `sgn` (`xor (evalWire C z w) sgn`),
keeping `varCount = C.varCount` fixed. Valid whenever `w ≠ i` and `w` precedes every gate reading `i`. -/
def substVarByWireKeep (C : B2Circuit) (i w : Nat) (sgn : Bool) : B2Circuit :=
  let subGate : B2Gate → B2Gate := fun g =>
    let op₁ := if decide (g.lhs = i) && sgn then g.op.flipLeft else g.op
    let op₂ := if decide (g.rhs = i) && sgn then op₁.flipRight else op₁
    ⟨op₂, if g.lhs = i then w else g.lhs, if g.rhs = i then w else g.rhs⟩
  let subOut : B2Out → B2Out := fun o =>
    match o with
    | .const c => .const c
    | .wire idx neg => if idx = i then .wire w (xor neg sgn) else .wire idx neg
  ⟨C.varCount, C.gates.map subGate, subOut C.out⟩

/-- `substVarByWireKeep` preserves `size`. -/
theorem substVarByWireKeep_size (C : B2Circuit) (i w : Nat) (sgn : Bool) :
    (substVarByWireKeep C i w sgn).size = C.size :=
  List.length_map _

/-- `substVarByWireKeep` preserves `WellFormed` when `w < C.varCount + C.gates.length` and every
gate reading `i` has index strictly greater than `w - C.varCount`. -/
theorem substVarByWireKeep_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {i w : Nat} (sgn : Bool) (hw_lt : w < C.varCount + C.gates.length)
    (hprec : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i ∨ (C.gates[t]'ht).rhs = i) → w < C.varCount + t) :
    (substVarByWireKeep C i w sgn).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · dsimp only [substVarByWireKeep]
    rw [List.length_map]
    have hco := hwf.1
    cases ho : C.out with
    | const c => rfl
    | wire idx neg =>
        rw [ho] at hco
        by_cases heq : idx = i
        · simp [heq, B2Out.valid, hw_lt]
        · simp [heq, hco]
  · intro t ht
    dsimp only [substVarByWireKeep] at ht ⊢
    have ht' : t < C.gates.length := by rw [List.length_map] at ht; exact ht
    rw [List.getElem_map]
    have hwf_t := hwf.2 ⟨t, ht'⟩
    dsimp only at hwf_t ⊢
    constructor
    · by_cases hl : (C.gates[t]'ht').lhs = i
      · simp only [hl, ↓reduceIte]; exact hprec t ht' (Or.inl hl)
      · simp only [hl, ↓reduceIte]; exact hwf_t.1
    · by_cases hr : (C.gates[t]'ht').rhs = i
      · simp only [hr, ↓reduceIte]; exact hprec t ht' (Or.inr hr)
      · simp only [hr, ↓reduceIte]; exact hwf_t.2

/-- Exact semantics of `substVarByWireKeep`: substituting `x_i := xor (evalWire C z w) sgn`
when `w ≠ i` and no gate with wire index `≤ w` reads `i`. -/
theorem substVarByWireKeep_eval {C : B2Circuit} (hwf : C.WellFormed)
    {i w : Nat} (sgn : Bool) (hi : i < C.varCount) (hne : w ≠ i)
    (hw_lt : w < C.varCount + C.gates.length)
    (hprec : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i ∨ (C.gates[t]'ht).rhs = i) → w < C.varCount + t)
    (z : Word) (hz : z.length = C.varCount) :
    (substVarByWireKeep C i w sgn).eval z =
      C.eval (setBit z i (xor (evalWire C z w) sgn)) := by
  set C' := substVarByWireKeep C i w sgn
  have hwf' : C'.WellFormed := substVarByWireKeep_wellFormed hwf sgn hw_lt hprec
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_map _
  set z' := setBit z i (xor (evalWire C z w) sgn)
  have hz'_len : z'.length = C.varCount := by simp [z', hz]
  -- First show that wires `≤ w` evaluate identically on `z` and `z'` in `C` (they never read `i`).
  have hle_w : ∀ u ≤ w, u ≠ i → evalWire C z' u = evalWire C z u := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
        intro hu hne_u
        by_cases hun : u < C.varCount
        · rw [evalWire_input C z' hun, evalWire_input C z hun]
          dsimp only [z']
          rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne_u)]
        · set t := u - C.varCount
          have ht : t < C.gates.length := by omega
          have hu_eq : u = C.varCount + t := by omega
          rw [hu_eq, evalWire_gate hwf z' ht, evalWire_gate hwf z ht]
          have hwf_t := hwf.2 ⟨t, ht⟩
          dsimp only at hwf_t
          have hl_ne : (C.gates[t]'ht).lhs ≠ i := fun h => by
            have := hprec t ht (Or.inl h); omega
          have hr_ne : (C.gates[t]'ht).rhs ≠ i := fun h => by
            have := hprec t ht (Or.inr h); omega
          rw [ih _ (by omega) (by omega) hl_ne, ih _ (by omega) (by omega) hr_ne]
  -- Now prove every wire `u ≠ i` in `C'` on `z` equals wire `u` in `C` on `z'`.
  have hall : ∀ u < C.varCount + C.gates.length, u ≠ i →
      evalWire C' z u = evalWire C z' u := by
    intro u
    induction u using Nat.strongRecOn with
    | ind u ih =>
        intro hu hne_u
        by_cases hun : u < C.varCount
        · rw [evalWire_input C' z hun, evalWire_input C z' hun]
          dsimp only [z']
          rw [lookup_setBit (by omega), ite_eq_right_iff.mpr (fun h => absurd h hne_u)]
        · set t := u - C.varCount
          have ht : t < C.gates.length := by omega
          have ht' : t < C'.gates.length := by omega
          have hu_eq : u = C.varCount + t := by omega
          rw [hu_eq, ← hvc', evalWire_gate hwf' z ht', hvc', evalWire_gate hwf z' ht]
          have hget : C'.gates[t]'ht' =
              (let g := C.gates[t]'ht
               let op₁ := if decide (g.lhs = i) && sgn then g.op.flipLeft else g.op
               let op₂ := if decide (g.rhs = i) && sgn then op₁.flipRight else op₁
               ⟨op₂, if g.lhs = i then w else g.lhs, if g.rhs = i then w else g.rhs⟩) :=
            List.getElem_map _
          rw [hget]; dsimp only
          set g := C.gates[t]'ht
          have hwf_t : g.lhs < C.varCount + t ∧ g.rhs < C.varCount + t := hwf.2 ⟨t, ht⟩
          have hzi : evalWire C z' i = xor (evalWire C z w) sgn := by
            rw [evalWire_input C z' hi]
            dsimp only [z']
            rw [lookup_setBit (by omega)]; simp
          -- Handle all 4 cases cleanly without needing `hw_val` when neither pin is `i`.
          by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i
          · have hwlt_u : w < u := by have := hprec t ht (Or.inl hl); omega
            have hw_eq : evalWire C' z w = evalWire C z w :=
              (ih w hwlt_u hw_lt hne).trans (hle_w w (Nat.le_refl _) hne)
            rw [hl, hr, hzi]
            cases sgn <;> simp [hw_eq, B2Op.eval_flipLeft, B2Op.eval_flipRight]
          · have hwlt_u : w < u := by have := hprec t ht (Or.inl hl); omega
            have hw_eq : evalWire C' z w = evalWire C z w :=
              (ih w hwlt_u hw_lt hne).trans (hle_w w (Nat.le_refl _) hne)
            have hR := ih g.rhs (by omega) (by omega) hr
            simp only [hl, hr, ↓reduceIte]
            rw [hzi, hR]
            cases sgn <;> simp [hw_eq, B2Op.eval_flipLeft]
          · have hwlt_u : w < u := by have := hprec t ht (Or.inr hr); omega
            have hw_eq : evalWire C' z w = evalWire C z w :=
              (ih w hwlt_u hw_lt hne).trans (hle_w w (Nat.le_refl _) hne)
            have hL := ih g.lhs (by omega) (by omega) hl
            simp only [hl, hr, ↓reduceIte]
            rw [hzi, hL]
            cases sgn <;> simp [hw_eq, B2Op.eval_flipRight]
          · have hL := ih g.lhs (by omega) (by omega) hl
            have hR := ih g.rhs (by omega) (by omega) hr
            simp [hl, hr, hL, hR]
  change C'.eval z = C.eval z'
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire]
  have hout' : C'.out = match C.out with
      | .const c => .const c
      | .wire idx neg => if idx = i then .wire w (xor neg sgn) else .wire idx neg := rfl
  rw [hout']
  have hco := hwf.1
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      rw [ho] at hco
      have hidx : idx < C.varCount + C.gates.length := of_decide_eq_true hco
      by_cases heq : idx = i
      · subst heq
        simp only [↓reduceIte]
        have hw_eq : evalWire C' z w = evalWire C z w :=
          (hall w hw_lt hne).trans (hle_w w (Nat.le_refl _) hne)
        have hzi : evalWire C z' idx = xor (evalWire C z w) sgn := by
          rw [evalWire_input C z' hi]
          dsimp only [z']
          rw [lookup_setBit (by omega)]; simp
        rw [hw_eq, hzi, Bool.xor_assoc, Bool.xor_comm neg sgn, ← Bool.xor_assoc]
      · simp only [heq, ↓reduceIte]
        rw [hall idx hidx heq]

/-- Activity monotonicity for `substVarByWireKeep`: whenever `C` is `Reduced`, `i ∈ S`, and
`S' ⊆ S`, every gate active in `(substVarByWireKeep C i w sgn, S')` was already active in `(C, S)`. -/
theorem substVarByWireKeep_isActiveWire_imp {C : B2Circuit} (hwf : C.WellFormed) (hred : C.Reduced)
    {S S' : List Nat} {i w : Nat} (sgn : Bool) (hi : i < C.varCount) (hiS : i ∈ S)
    (hsub : ∀ x ∈ S', x ∈ S)
    (hw_lt : w < C.varCount + C.gates.length)
    (hprec : ∀ t (ht : t < C.gates.length),
      ((C.gates[t]'ht).lhs = i ∨ (C.gates[t]'ht).rhs = i) → w < C.varCount + t) :
    ∀ u < C.varCount + C.gates.length,
      isActiveWire (substVarByWireKeep C i w sgn) S' u = true →
      isActiveWire C S u = true := by
  set C' := substVarByWireKeep C i w sgn
  have hwf' : C'.WellFormed := substVarByWireKeep_wellFormed hwf sgn hw_lt hprec
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_map _
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
      intro hu ha'
      by_cases hun : u < C.varCount
      · rw [isActiveWire_input C' S' hun] at ha'
        rw [isActiveWire_input C S hun]
        exact decide_eq_true (hsub u (of_decide_eq_true ha'))
      · set t := u - C.varCount
        have ht : t < C.gates.length := by omega
        have ht' : t < C'.gates.length := by omega
        have hu_eq : u = C.varCount + t := by omega
        rw [hu_eq] at ha' ⊢
        set g := C.gates[t]'ht
        have hnd := (hred t ht).1
        by_cases hl : g.lhs = i
        · rw [isActiveWire_gate_nonDegenerate hwf S ht hnd, hl, isActiveWire_input C S hi]
          simp [hiS]
        · by_cases hr : g.rhs = i
          · rw [isActiveWire_gate_nonDegenerate hwf S ht hnd, hr, isActiveWire_input C S hi]
            simp [hiS]
          · rw [← hvc', isActiveWire_gate hwf' S' ht'] at ha'
            have hget : C'.gates[t]'ht' = C.gates[t]'ht := by
              have hmap : C'.gates[t]'ht' =
                  (let g₀ := C.gates[t]'ht
                   let op₁ := if decide (g₀.lhs = i) && sgn then g₀.op.flipLeft else g₀.op
                   let op₂ := if decide (g₀.rhs = i) && sgn then op₁.flipRight else op₁
                   ⟨op₂, if g₀.lhs = i then w else g₀.lhs, if g₀.rhs = i then w else g₀.rhs⟩) :=
                List.getElem_map _
              rw [hmap]; dsimp only
              change B2Gate.mk _ _ _ = g
              simp [g, hl, hr]
            rw [hget] at ha'
            have hwf_t : (C.gates[t]'ht).lhs < C.varCount + t ∧
                (C.gates[t]'ht).rhs < C.varCount + t := hwf.2 ⟨t, ht⟩
            rw [isActiveWire_gate hwf S ht]
            rcases Bool.or_eq_true_iff.mp ha' with h1 | h2
            · rcases Bool.and_eq_true_iff.mp h1 with ⟨hd, ha⟩
              simp [hd, ih _ (by omega) (by omega) ha]
            · rcases Bool.and_eq_true_iff.mp h2 with ⟨hd, ha⟩
              simp [hd, ih _ (by omega) (by omega) ha]

/-- `substVarByWireKeep` preserves `totalAndGateCount` exactly. -/
theorem substVarByWireKeep_totalAndGateCount_eq (C : B2Circuit) (i w : Nat) (sgn : Bool) :
    totalAndGateCount (substVarByWireKeep C i w sgn) = totalAndGateCount C := by
  dsimp only [totalAndGateCount, substVarByWireKeep]
  generalize C.gates = gs
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, List.filter_cons]
      have hop : (if decide (g.rhs = i) && sgn then
            (if decide (g.lhs = i) && sgn then g.op.flipLeft else g.op).flipRight
          else if decide (g.lhs = i) && sgn then g.op.flipLeft else g.op).isAndType =
          g.op.isAndType := by
        cases sgn <;> by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i <;>
          simp [hl, hr, flipLeft_isAndType_eq, flipRight_isAndType_eq]
      rw [hop]
      cases hg : g.op.isAndType
      · simp only [Bool.false_eq_true, ↓reduceIte, ih]
      · simp only [↓reduceIte, List.length_cons, ih]

/-! ## Section 4: Quantitative Multi-Gate Elimination & Contraction Lemmas -/

/-- Exact evaluation of `g.toOut` on any degenerate gate `g`. -/
theorem gate_toOut_eval_of_isDegenerate (g : B2Gate) (hdeg : g.op.isDegenerate = true) (vals : Word) :
    g.toOut.eval vals = g.op.eval (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) := by
  rcases g with ⟨⟨f00, f01, f10, f11⟩, lhs, rhs⟩
  dsimp only [B2Gate.toOut]
  by_cases hc : (B2Op.mk f00 f01 f10 f11).isConst = true
  · simp only [hc, ↓reduceIte, B2Out.eval]
    generalize OracleCircuit.lookup vals lhs = a
    generalize OracleCircuit.lookup vals rhs = b
    revert hc
    cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    by_cases hdl : (B2Op.mk f00 f01 f10 f11).dependsOnlyLeft = true
    · simp only [hdl, ↓reduceIte, B2Out.eval]
      generalize OracleCircuit.lookup vals lhs = a
      generalize OracleCircuit.lookup vals rhs = b
      revert hc hdl
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide
    · simp only [hdl, Bool.false_eq_true, ↓reduceIte, B2Out.eval]
      dsimp only at hdeg
      generalize OracleCircuit.lookup vals lhs = a
      generalize OracleCircuit.lookup vals rhs = b
      revert hdeg hc hdl
      cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- Helper: removing a single degenerate gate `j` preserves `WellFormed`, `eval`, and
`activeGateCountExcept` while updating `E` via `shiftExcl j E`. -/
theorem elimDegenerateStep {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat) (E : List Nat)
    {j : Nat} (hj : j < C.gates.length) (hdeg : (C.gates[j]'hj).op.isDegenerate = true) :
    let C' := C.removeGate j (C.gates[j]'hj).toOut
    C'.varCount = C.varCount ∧
    C'.gates.length + 1 = C.gates.length ∧
    C'.WellFormed ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
    activeGateCountExcept C' S (shiftExcl j E) ≤ activeGateCountExcept C S E := by
  have hwf_j := hwf.2 ⟨j, hj⟩
  dsimp only at hwf_j
  have hrep_wf : (C.gates[j]'hj).toOut.valid (C.varCount + j) = true := by
    dsimp only [B2Gate.toOut]
    split_ifs <;> simp [B2Out.valid, hwf_j.1, hwf_j.2]
  refine ⟨rfl, C.removeGate_size hj _, C.removeGate_wellFormed hwf hj hrep_wf, ?_, ?_⟩
  · intro z hz
    exact C.removeGate_eval hwf hj hrep_wf
      (fun z' _ => gate_toOut_eval_of_isDegenerate (C.gates[j]'hj) hdeg _) z hz
  · exact activeGateCountExcept_removeGate hwf S E hj hrep_wf
      (toOut_hrep_act_of_isDegenerate hwf S hj)

/-- Helper: removing a self-input gate `j` (`g.lhs = g.rhs`) preserves `WellFormed`, `eval`, and
`activeGateCountExcept` while updating `E` via `shiftExcl j E`. -/
theorem elimSelfInputStep {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat) (E : List Nat)
    {j : Nat} (hj : j < C.gates.length) (hself : (C.gates[j]'hj).lhs = (C.gates[j]'hj).rhs) :
    let rep := (B2Gate.mk (C.gates[j]'hj).op.diagOp (C.gates[j]'hj).lhs (C.gates[j]'hj).rhs).toOut
    let C' := C.removeGate j rep
    C'.varCount = C.varCount ∧
    C'.gates.length + 1 = C.gates.length ∧
    C'.WellFormed ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
    activeGateCountExcept C' S (shiftExcl j E) ≤ activeGateCountExcept C S E := by
  have hwf_j := hwf.2 ⟨j, hj⟩
  dsimp only at hwf_j
  let gDiag : B2Gate := ⟨(C.gates[j]'hj).op.diagOp, (C.gates[j]'hj).lhs, (C.gates[j]'hj).rhs⟩
  have hrep_wf : gDiag.toOut.valid (C.varCount + j) = true := by
    dsimp only [B2Gate.toOut, gDiag]
    split_ifs <;> simp [B2Out.valid, hwf_j.1, hwf_j.2]
  have hdeg_diag : gDiag.op.isDegenerate = true := by
    dsimp only [gDiag]; exact (C.gates[j]'hj).op.diagOp_isDegenerate
  refine ⟨rfl, C.removeGate_size hj _, C.removeGate_wellFormed hwf hj hrep_wf, ?_, ?_⟩
  · intro z hz
    refine C.removeGate_eval hwf hj hrep_wf (fun z' _ => ?_) z hz
    dsimp only
    have h1 := gate_toOut_eval_of_isDegenerate gDiag hdeg_diag
      (evalB2Gates (C.gates.take j) (padInput C.varCount z'))
    dsimp only [gDiag] at h1
    rw [h1, B2Op.eval_diagOp, hself]
  · exact activeGateCountExcept_removeGate hwf S E hj hrep_wf
      (diagOp_toOut_hrep_act hwf S hj hself)

/-- Helper: removing an active gate `j` whose output evaluates pointwise to `rep.eval` on all
`C.varCount`-bit inputs strictly drops `activeGateCount C S` by at least `1`. -/
theorem removeActiveEquiv_drop {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) (hact : isActiveWire C S (C.varCount + j) = true)
    {rep : B2Out} (hrep_wf : rep.valid (C.varCount + j) = true)
    (hrep_act : ∀ w neg, rep = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true)
    (heq : ∀ z, z.length = C.varCount →
      rep.eval (evalB2Gates (C.gates.take j) (padInput C.varCount z)) =
      (C.gates[j]'hj).op.eval
        (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).lhs)
        (OracleCircuit.lookup (evalB2Gates (C.gates.take j) (padInput C.varCount z)) (C.gates[j]'hj).rhs)) :
    let C' := C.removeGate j rep
    C'.varCount = C.varCount ∧
    C'.WellFormed ∧
    (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
    activeGateCount C' S + 1 ≤ activeGateCount C S :=
  ⟨rfl, C.removeGate_wellFormed hwf hj hrep_wf,
    C.removeGate_eval hwf hj hrep_wf heq,
    removeGate_activeGateCount_lt hwf S hj hact hrep_wf hrep_act⟩

/-- Helper: eliminating `3` distinct degenerate gates `a < b < c` from a `WellFormed` circuit
drops `activeGateCount` to at most `activeGateCountExcept C S [a, b, c]`. -/
theorem elim3DistinctDegenerate {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {a b c : Nat} (hab : a < b) (hbc : b < c) (hc : c < C.gates.length)
    (ha : (C.gates[a]'(by omega)).op.isDegenerate = true)
    (hb : (C.gates[b]'(by omega)).op.isDegenerate = true)
    (hcd : (C.gates[c]'hc).op.isDegenerate = true) :
    ∃ C' : B2Circuit,
      C'.varCount = C.varCount ∧
      C'.WellFormed ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
      activeGateCount C' S ≤ activeGateCountExcept C S [a, b, c] := by
  -- Remove in decreasing order `c`, then `b`, then `a` so earlier gates are untouched!
  obtain ⟨hvc1, hlen1, hwf1, hev1, hact1⟩ := elimDegenerateStep hwf S [a, b, c] hc hcd
  set C₁ := C.removeGate c (C.gates[c]'hc).toOut
  have hb1 : b < C₁.gates.length := by omega
  have hg_b1 : C₁.gates[b]'hb1 = C.gates[b]'(by omega) := by
    have htk : b < (C.gates.take c).length := by rw [List.length_take_of_le (Nat.le_of_lt hc)]; exact hbc
    exact (List.getElem_append_left htk (h' := hb1)).trans List.getElem_take
  have hsh1 : shiftExcl c [a, b, c] = [a, b] := by
    simp only [shiftExcl, List.filter_cons, List.filter_nil, bne_iff_ne]
    have h1 : a ≠ c := by omega
    have h2 : b ≠ c := by omega
    have h3 : a < c := by omega
    simp [h1, h2, h3, hbc]
  rw [hsh1] at hact1
  obtain ⟨hvc2, hlen2, hwf2, hev2, hact2⟩ := elimDegenerateStep hwf1 S [a, b] hb1 (by rw [hg_b1]; exact hb)
  set C₂ := C₁.removeGate b (C₁.gates[b]'hb1).toOut
  have ha1 : a < C₁.gates.length := by omega
  have ha2 : a < C₂.gates.length := by omega
  have hg_a1 : C₁.gates[a]'ha1 = C.gates[a]'(by omega) := by
    have htk : a < (C.gates.take c).length := by rw [List.length_take_of_le (Nat.le_of_lt hc)]; omega
    exact (List.getElem_append_left htk (h' := ha1)).trans List.getElem_take
  have hg_a2 : C₂.gates[a]'ha2 = C.gates[a]'(by omega) := by
    have htk : a < (C₁.gates.take b).length := by rw [List.length_take_of_le (Nat.le_of_lt hb1)]; exact hab
    exact ((List.getElem_append_left htk (h' := ha2)).trans List.getElem_take).trans hg_a1
  have hsh2 : shiftExcl b [a, b] = [a] := by
    simp only [shiftExcl, List.filter_cons, List.filter_nil, bne_iff_ne]
    have h1 : a ≠ b := by omega
    simp [h1, hab]
  rw [hsh2] at hact2
  obtain ⟨hvc3, _, hwf3, hev3, hact3⟩ := elimDegenerateStep hwf2 S [a] ha2 (by rw [hg_a2]; exact ha)
  have hsh3 : shiftExcl a [a] = [] := by simp [shiftExcl]
  rw [hsh3, activeGateCountExcept_nil] at hact3
  refine ⟨_, by omega, hwf3, fun z hz => (hev3 z (by omega)).trans ((hev2 z (by omega)).trans (hev1 z hz)),
    Nat.le_trans hact3 (Nat.le_trans hact2 hact1)⟩

/-- Helper: substituting a constant wire into any gate reading that wire yields a degenerate gate. -/
theorem substWireInGate_const_isDegenerate (k : Nat) (b : Bool) (g : B2Gate)
    (hreads : g.lhs = k ∨ g.rhs = k) :
    (substWireInGate k (.const b) g).op.isDegenerate = true := by
  dsimp only [substWireInGate]
  by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k <;>
    simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]
  · cases g.op.eval b b <;> decide
  · simp [B2Op.isDegenerate, dependsOnlyRight_fixLeft]
  · simp [B2Op.isDegenerate, dependsOnlyLeft_fixRight]
  · rcases hreads with h | h <;> contradiction

/-- Helper: eliminating a constant gate `j` (`g_j.op.isConst = true`) and two other distinct gates
`h₁, h₂` (where `j < h₁`, `h₁` reads `C.varCount + j`, and `h₂` either also reads `C.varCount + j`
with `j < h₂` OR is already degenerate) drops `activeGateCount` to at most
`activeGateCountExcept C S [j, h₁, h₂]`. -/
theorem elimConstAndTwo {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j h₁ h₂ : Nat} (hj : j < C.gates.length) (hh₁ : h₁ < C.gates.length) (hh₂ : h₂ < C.gates.length)
    (hjh1 : j < h₁) (hne_j2 : h₂ ≠ j) (hne_12 : h₂ ≠ h₁)
    (hcj : (C.gates[j]'hj).op.isConst = true)
    (hreads1 : (C.gates[h₁]'hh₁).lhs = C.varCount + j ∨ (C.gates[h₁]'hh₁).rhs = C.varCount + j)
    (hcond2 : (j < h₂ ∧ ((C.gates[h₂]'hh₂).lhs = C.varCount + j ∨
        (C.gates[h₂]'hh₂).rhs = C.varCount + j)) ∨
        (C.gates[h₂]'hh₂).op.isDegenerate = true) :
    ∃ C' : B2Circuit,
      C'.varCount = C.varCount ∧
      C'.WellFormed ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
      activeGateCount C' S ≤ activeGateCountExcept C S [j, h₁, h₂] := by
  have hdeg_j : (C.gates[j]'hj).op.isDegenerate = true := by
    have : (C.gates[j]'hj).op.dependsOnlyLeft = true := by
      rcases hop : (C.gates[j]'hj).op with ⟨a, b, c, d⟩
      rw [hop] at hcj
      revert hcj; cases a <;> cases b <;> cases c <;> cases d <;> decide
    simp [B2Op.isDegenerate, this]
  have htoOut_j : (C.gates[j]'hj).toOut = .const (C.gates[j]'hj).op.f00 := by
    dsimp only [B2Gate.toOut]; simp [hcj]
  obtain ⟨hvc1, hlen1, hwf1, hev1, hact1⟩ := elimDegenerateStep hwf S [j, h₁, h₂] hj hdeg_j
  set C₁ := C.removeGate j (C.gates[j]'hj).toOut
  let h₁' := h₁ - 1
  let h₂' := if h₂ < j then h₂ else h₂ - 1
  have hh1' : h₁' < C₁.gates.length := by omega
  have hh2' : h₂' < C₁.gates.length := by
    dsimp only [h₂']; by_cases h : h₂ < j <;> simp only [h, ↓reduceIte] <;> omega
  have hne' : h₁' ≠ h₂' := by
    dsimp only [h₁', h₂']; by_cases h : h₂ < j <;> simp only [h, ↓reduceIte] <;> omega
  have hsh1 : shiftExcl j [j, h₁, h₂] = [h₁', h₂'] := by
    dsimp only [shiftExcl, h₁', h₂']
    have h1 : h₁ ≠ j := by omega
    have hnot1 : ¬ (h₁ < j) := by omega
    simp [h1, hne_j2, hnot1]
  rw [hsh1] at hact1
  have hdeg_h1' : (C₁.gates[h₁']'hh1').op.isDegenerate = true := by
    have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
    let bs := (C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut)
    have hget : C₁.gates[h₁']'hh1' =
        substWireInGate (C.varCount + j) (.const (C.gates[j]'hj).op.f00) (C.gates[h₁]'hh₁) := by
      have h1 := List.getElem_append_right (as := C.gates.take j) (bs := bs) (i := h₁')
        (h₁ := by omega) (h₂ := hh1')
      have h2 : bs[h₁' - (C.gates.take j).length]'(by
          dsimp only [bs]; rw [List.length_map, List.length_drop]; omega) =
          substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut (C.gates[h₁]'hh₁) := by
        dsimp only [bs]; rw [List.getElem_map, List.getElem_drop]; congr 2; omega
      rw [← htoOut_j]; exact h1.trans h2
    rw [hget]
    exact substWireInGate_const_isDegenerate _ _ _ hreads1
  have hdeg_h2' : (C₁.gates[h₂']'hh2').op.isDegenerate = true := by
    by_cases hlt : h₂ < j
    · have h2eq : h₂' = h₂ := by simp [h₂', hlt]
      have htk : h₂' < (C.gates.take j).length := by rw [List.length_take_of_le (Nat.le_of_lt hj)]; omega
      have hget : C₁.gates[h₂']'hh2' = C.gates[h₂]'hh₂ := by
        have h1 : C₁.gates[h₂']'hh2' = C.gates[h₂']'(by omega) :=
          (List.getElem_append_left (as := C.gates.take j)
            (bs := (C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut))
            htk (h' := hh2')).trans List.getElem_take
        exact h1.trans (by congr 1)
      rw [hget]
      rcases hcond2 with ⟨hgt, _⟩ | hdeg2
      · omega
      · exact hdeg2
    · have h2eq : h₂' = h₂ - 1 := by simp [h₂', hlt]
      have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
      let bs := (C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut)
      have hget : C₁.gates[h₂']'hh2' =
          substWireInGate (C.varCount + j) (.const (C.gates[j]'hj).op.f00) (C.gates[h₂]'hh₂) := by
        have h1 := List.getElem_append_right (as := C.gates.take j) (bs := bs) (i := h₂')
          (h₁ := by omega) (h₂ := hh2')
        have h2 : bs[h₂' - (C.gates.take j).length]'(by
            dsimp only [bs]; rw [List.length_map, List.length_drop]; omega) =
            substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut (C.gates[h₂]'hh₂) := by
          dsimp only [bs]; rw [List.getElem_map, List.getElem_drop]; congr 2; omega
        rw [← htoOut_j]; exact h1.trans h2
      rw [hget]
      rcases hcond2 with ⟨_, hreads2⟩ | hdeg2
      · exact substWireInGate_const_isDegenerate _ _ _ hreads2
      · dsimp only [substWireInGate]
        by_cases hl : (C.gates[h₂]'hh₂).lhs = C.varCount + j <;>
          by_cases hr : (C.gates[h₂]'hh₂).rhs = C.varCount + j <;>
          simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]
        · cases (C.gates[h₂]'hh₂).op.eval (C.gates[j]'hj).op.f00 (C.gates[j]'hj).op.f00 <;> decide
        · simp [B2Op.isDegenerate, dependsOnlyRight_fixLeft]
        · simp [B2Op.isDegenerate, dependsOnlyLeft_fixRight]
        · exact hdeg2
  -- Now remove `max h₁' h₂'` first, then `min h₁' h₂'`!
  by_cases hord : h₁' < h₂'
  · obtain ⟨hvc2, hlen2, hwf2, hev2, hact2⟩ := elimDegenerateStep hwf1 S [h₁', h₂'] hh2' hdeg_h2'
    set C₂ := C₁.removeGate h₂' (C₁.gates[h₂']'hh2').toOut
    have hh1'' : h₁' < C₂.gates.length := by omega
    have hg1'' : C₂.gates[h₁']'hh1'' = C₁.gates[h₁']'hh1' := by
      have htk : h₁' < (C₁.gates.take h₂').length := by
        rw [List.length_take_of_le (Nat.le_of_lt hh2')]; exact hord
      exact (List.getElem_append_left htk (h' := hh1'')).trans List.getElem_take
    have hsh2 : shiftExcl h₂' [h₁', h₂'] = [h₁'] := by
      simp [shiftExcl, hne', hord]
    rw [hsh2] at hact2
    obtain ⟨hvc3, _, hwf3, hev3, hact3⟩ :=
      elimDegenerateStep hwf2 S [h₁'] hh1'' (by rw [hg1'']; exact hdeg_h1')
    have hsh3 : shiftExcl h₁' [h₁'] = [] := by simp [shiftExcl]
    rw [hsh3, activeGateCountExcept_nil] at hact3
    refine ⟨_, by omega, hwf3, fun z hz => (hev3 z (by omega)).trans ((hev2 z (by omega)).trans (hev1 z hz)),
      Nat.le_trans hact3 (Nat.le_trans hact2 hact1)⟩
  · have hord' : h₂' < h₁' := by omega
    obtain ⟨hvc2, hlen2, hwf2, hev2, hact2⟩ := elimDegenerateStep hwf1 S [h₁', h₂'] hh1' hdeg_h1'
    set C₂ := C₁.removeGate h₁' (C₁.gates[h₁']'hh1').toOut
    have hh2'' : h₂' < C₂.gates.length := by omega
    have hg2'' : C₂.gates[h₂']'hh2'' = C₁.gates[h₂']'hh2' := by
      have htk : h₂' < (C₁.gates.take h₁').length := by
        rw [List.length_take_of_le (Nat.le_of_lt hh1')]; exact hord'
      exact (List.getElem_append_left htk (h' := hh2'')).trans List.getElem_take
    have hsh2 : shiftExcl h₁' [h₁', h₂'] = [h₂'] := by
      simp [shiftExcl, Ne.symm hne', hord']
    rw [hsh2] at hact2
    obtain ⟨hvc3, _, hwf3, hev3, hact3⟩ :=
      elimDegenerateStep hwf2 S [h₂'] hh2'' (by rw [hg2'']; exact hdeg_h2')
    have hsh3 : shiftExcl h₂' [h₂'] = [] := by simp [shiftExcl]
    rw [hsh3, activeGateCountExcept_nil] at hact3
    refine ⟨_, by omega, hwf3, fun z hz => (hev3 z (by omega)).trans ((hev2 z (by omega)).trans (hev1 z hz)),
      Nat.le_trans hact3 (Nat.le_trans hact2 hact1)⟩

/-- Helper: cascading constant elimination through a chain `j < h₁ < h₂` where gate `j` is constant
(`c₁`), removing `j` turns `h₁` constant (`c₂`), and `h₂` reads `C.varCount + h₁`. -/
theorem elimConstChain3 {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j h₁ h₂ : Nat} (hjh1 : j < h₁) (hh12 : h₁ < h₂) (hh₂ : h₂ < C.gates.length)
    (hcj : (C.gates[j]'(by omega)).op.isConst = true)
    (hch1 : (substWireInGate (C.varCount + j) (.const (C.gates[j]'(by omega)).op.f00)
        (C.gates[h₁]'(by omega))).op.isConst = true)
    (hreads2 : (C.gates[h₂]'hh₂).lhs = C.varCount + h₁ ∨ (C.gates[h₂]'hh₂).rhs = C.varCount + h₁) :
    ∃ C' : B2Circuit,
      C'.varCount = C.varCount ∧
      C'.WellFormed ∧
      (∀ z, z.length = C.varCount → C'.eval z = C.eval z) ∧
      activeGateCount C' S ≤ activeGateCountExcept C S [j, h₁, h₂] := by
  have hj : j < C.gates.length := by omega
  have hh₁ : h₁ < C.gates.length := by omega
  have hdeg_j : (C.gates[j]'hj).op.isDegenerate = true := by
    have : (C.gates[j]'hj).op.dependsOnlyLeft = true := by
      rcases hop : (C.gates[j]'hj).op with ⟨a, b, c, d⟩
      rw [hop] at hcj
      revert hcj; cases a <;> cases b <;> cases c <;> cases d <;> decide
    simp [B2Op.isDegenerate, this]
  have htoOut_j : (C.gates[j]'hj).toOut = .const (C.gates[j]'hj).op.f00 := by
    dsimp only [B2Gate.toOut]; simp [hcj]
  obtain ⟨hvc1, hlen1, hwf1, hev1, hact1⟩ := elimDegenerateStep hwf S [j, h₁, h₂] hj hdeg_j
  set C₁ := C.removeGate j (C.gates[j]'hj).toOut
  have hsh1 : shiftExcl j [j, h₁, h₂] = [h₁ - 1, h₂ - 1] := by
    dsimp only [shiftExcl]
    have h1 : h₁ ≠ j := by omega
    have h2 : h₂ ≠ j := by omega
    have hn1 : ¬ (h₁ < j) := by omega
    have hn2 : ¬ (h₂ < j) := by omega
    simp [h1, h2, hn1, hn2]
  rw [hsh1] at hact1
  have hh1' : h₁ - 1 < C₁.gates.length := by omega
  have hh2' : h₂ - 1 < C₁.gates.length := by omega
  have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
  let bs := (C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut)
  have hget1 : C₁.gates[h₁ - 1]'hh1' =
      substWireInGate (C.varCount + j) (.const (C.gates[j]'hj).op.f00) (C.gates[h₁]'hh₁) := by
    have h1 := List.getElem_append_right (as := C.gates.take j) (bs := bs) (i := h₁ - 1)
      (h₁ := by omega) (h₂ := hh1')
    have h2 : bs[h₁ - 1 - (C.gates.take j).length]'(by
        dsimp only [bs]; rw [List.length_map, List.length_drop]; omega) =
        substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut (C.gates[h₁]'hh₁) := by
      dsimp only [bs]; rw [List.getElem_map, List.getElem_drop]; congr 2; omega
    rw [← htoOut_j]; exact h1.trans h2
  have hget2 : C₁.gates[h₂ - 1]'hh2' =
      substWireInGate (C.varCount + j) (.const (C.gates[j]'hj).op.f00) (C.gates[h₂]'hh₂) := by
    have h1 := List.getElem_append_right (as := C.gates.take j) (bs := bs) (i := h₂ - 1)
      (h₁ := by omega) (h₂ := hh2')
    have h2 : bs[h₂ - 1 - (C.gates.take j).length]'(by
        dsimp only [bs]; rw [List.length_map, List.length_drop]; omega) =
        substWireInGate (C.varCount + j) (C.gates[j]'hj).toOut (C.gates[h₂]'hh₂) := by
      dsimp only [bs]; rw [List.getElem_map, List.getElem_drop]; congr 2; omega
    rw [← htoOut_j]; exact h1.trans h2
  have hc1' : (C₁.gates[h₁ - 1]'hh1').op.isConst = true := by rw [hget1]; exact hch1
  have hdeg1' : (C₁.gates[h₁ - 1]'hh1').op.isDegenerate = true := by
    have : (C₁.gates[h₁ - 1]'hh1').op.dependsOnlyLeft = true := by
      rcases hop : (C₁.gates[h₁ - 1]'hh1').op with ⟨a, b, c, d⟩
      rw [hop] at hc1'
      revert hc1'; cases a <;> cases b <;> cases c <;> cases d <;> decide
    simp [B2Op.isDegenerate, this]
  have htoOut1' : (C₁.gates[h₁ - 1]'hh1').toOut = .const (C₁.gates[h₁ - 1]'hh1').op.f00 := by
    dsimp only [B2Gate.toOut]; simp [hc1']
  obtain ⟨hvc2, hlen2, hwf2, hev2, hact2⟩ := elimDegenerateStep hwf1 S [h₁ - 1, h₂ - 1] hh1' hdeg1'
  set C₂ := C₁.removeGate (h₁ - 1) (C₁.gates[h₁ - 1]'hh1').toOut
  have hsh2 : shiftExcl (h₁ - 1) [h₁ - 1, h₂ - 1] = [h₂ - 2] := by
    dsimp only [shiftExcl]
    have hne : h₂ - 1 ≠ h₁ - 1 := by omega
    have hnot : ¬ (h₂ - 1 < h₁ - 1) := by omega
    have hsub : h₂ - 1 - 1 = h₂ - 2 := by omega
    simp [hne, hnot, hsub]
  rw [hsh2] at hact2
  have hh2'' : h₂ - 2 < C₂.gates.length := by omega
  have hdeg2'' : (C₂.gates[h₂ - 2]'hh2'').op.isDegenerate = true := by
    have htk2 : (C₁.gates.take (h₁ - 1)).length = h₁ - 1 := List.length_take_of_le (Nat.le_of_lt hh1')
    let bs2 := (C₁.gates.drop (h₁ - 1 + 1)).map
      (substWireInGate (C₁.varCount + (h₁ - 1)) (C₁.gates[h₁ - 1]'hh1').toOut)
    have hget2'' : C₂.gates[h₂ - 2]'hh2'' =
        substWireInGate (C₁.varCount + (h₁ - 1)) (.const (C₁.gates[h₁ - 1]'hh1').op.f00)
          (C₁.gates[h₂ - 1]'hh2') := by
      have h1 := List.getElem_append_right (as := C₁.gates.take (h₁ - 1)) (bs := bs2) (i := h₂ - 2)
        (h₁ := by omega) (h₂ := hh2'')
      have h2 : bs2[h₂ - 2 - (C₁.gates.take (h₁ - 1)).length]'(by
          dsimp only [bs2]; rw [List.length_map, List.length_drop]; omega) =
          substWireInGate (C₁.varCount + (h₁ - 1)) (C₁.gates[h₁ - 1]'hh1').toOut
            (C₁.gates[h₂ - 1]'hh2') := by
        dsimp only [bs2]; rw [List.getElem_map, List.getElem_drop]; congr 2; omega
      rw [← htoOut1']; exact h1.trans h2
    rw [hget2'']
    -- Either `C₁.gates[h₂ - 1]` is ALREADY degenerate (if `C.gates[h₂]` also read `C.varCount + j`)
    -- OR it still reads `C₁.varCount + (h₁ - 1)`!
    rw [hget2]
    set g₂ := C.gates[h₂]'hh₂
    have hpres : ∀ g' : B2Gate, g'.op.isDegenerate = true →
        (substWireInGate (C₁.varCount + (h₁ - 1))
          (.const (C₁.gates[h₁ - 1]'hh1').op.f00) g').op.isDegenerate = true := by
      intro g' hd'
      dsimp only [substWireInGate]
      by_cases hl : g'.lhs = C₁.varCount + (h₁ - 1) <;>
        by_cases hr : g'.rhs = C₁.varCount + (h₁ - 1) <;>
        simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte]
      · cases g'.op.eval (C₁.gates[h₁ - 1]'hh1').op.f00 (C₁.gates[h₁ - 1]'hh1').op.f00 <;> decide
      · simp [B2Op.isDegenerate, dependsOnlyRight_fixLeft]
      · simp [B2Op.isDegenerate, dependsOnlyLeft_fixRight]
      · exact hd'
    by_cases hlj : g₂.lhs = C.varCount + j
    · exact hpres _ (substWireInGate_const_isDegenerate _ _ g₂ (Or.inl hlj))
    · by_cases hrj : g₂.rhs = C.varCount + j
      · exact hpres _ (substWireInGate_const_isDegenerate _ _ g₂ (Or.inr hrj))
      · apply substWireInGate_const_isDegenerate
        dsimp only [substWireInGate]
        simp only [hlj, hrj, false_and, ↓reduceIte]
        rcases hreads2 with hl | hr
        · left; rw [hl]; have hnot : ¬ (C.varCount + h₁ < C.varCount + j) := by omega
          simp only [hnot, ↓reduceIte]; omega
        · right; rw [hr]; have hnot : ¬ (C.varCount + h₁ < C.varCount + j) := by omega
          simp only [hnot, ↓reduceIte]; omega
  obtain ⟨hvc3, _, hwf3, hev3, hact3⟩ := elimDegenerateStep hwf2 S [h₂ - 2] hh2'' hdeg2''
  have hsh3 : shiftExcl (h₂ - 2) [h₂ - 2] = [] := by simp [shiftExcl]
  rw [hsh3, activeGateCountExcept_nil] at hact3
  refine ⟨_, by omega, hwf3, fun z hz => (hev3 z (by omega)).trans ((hev2 z (by omega)).trans (hev1 z hz)),
    Nat.le_trans hact3 (Nat.le_trans hact2 hact1)⟩

/-! ## Section 5: Gate-Block Insertion, `XOR` Chains & `activeAndGateCount` Monotonicity -/

/-- Helper: pointwise implication on a filter predicate implies filtered-length inequality. -/
theorem filter_length_le_of_imp (xs : List Nat) (p q : Nat → Bool)
    (himp : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.filter_cons]
      have hxs := ih fun y hy => himp y (List.mem_cons_of_mem x hy)
      cases hpx : p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
      · have hqx := himp x List.mem_cons_self hpx
        simp only [hqx, ↓reduceIte, List.length_cons]; omega

/-- Helper: if `p` implies `q` on a duplicate-free list `xs`, and some `k ∈ xs` satisfies
`p k = false` while `q k = true`, then `(xs.filter p).length + 1 ≤ (xs.filter q).length`. -/
theorem filter_length_lt_of_imp_drop (xs : List Nat) (p q : Nat → Bool) {k : Nat}
    (hnd : xs.Nodup) (hk : k ∈ xs) (hpk : p k = false) (hqk : q k = true)
    (himp : ∀ x ∈ xs, p x = true → q x = true) :
    (xs.filter p).length + 1 ≤ (xs.filter q).length := by
  induction xs with
  | nil => cases hk
  | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨_, hnd_xs⟩
      rcases List.mem_cons.mp hk with rfl | hk_xs
      · simp only [List.filter_cons, hpk, hqk, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have hle := filter_length_le_of_imp xs p q fun y hy => himp y (List.mem_cons_of_mem _ hy)
        omega
      · simp only [List.filter_cons]
        have hrec := ih hnd_xs hk_xs fun y hy => himp y (List.mem_cons_of_mem x hy)
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q x <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega
        · have hqx := himp x List.mem_cons_self hpx
          simp only [hqx, ↓reduceIte, List.length_cons]; omega

/-- Parity (iterated `xor`) of a list of Booleans. -/
def xorList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorList bs)

/-- `xorList` distributes over list append. -/
theorem xorList_append (xs ys : List Bool) :
    xorList (xs ++ ys) = xor (xorList xs) (xorList ys) := by
  induction xs with
  | nil => simp [xorList]
  | cons x xs ih => simp only [List.cons_append, xorList, ih, Bool.xor_assoc]

/-- `xorList` is invariant under list permutation. -/
theorem xorList_perm {xs ys : List Bool} (h : xs.Perm ys) : xorList xs = xorList ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [xorList, ih]
  | swap x y l =>
      simp only [xorList]
      rw [← Bool.xor_assoc, Bool.xor_comm y x, Bool.xor_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Shift a wire index upward by `d` if it is `≥ thresh`. -/
def shiftUpWire (thresh d w : Nat) : Nat :=
  if w < thresh then w else w + d

/-- Shift both input wires of a `B2Gate` upward by `d` at threshold `thresh`. -/
def shiftUpGate (thresh d : Nat) (g : B2Gate) : B2Gate :=
  ⟨g.op, shiftUpWire thresh d g.lhs, shiftUpWire thresh d g.rhs⟩

/-- Shift a `B2Out` upward by `d` at threshold `thresh`. -/
def shiftUpOut (thresh d : Nat) : B2Out → B2Out
  | .const b => .const b
  | .wire w neg => .wire (shiftUpWire thresh d w) neg

/-- Insert a block of gates `extra` into `C` at position `p ≤ C.gates.length`, shifting all
wire references `≥ C.varCount + p` upward by `extra.length`. -/
def insertGatesAt (C : B2Circuit) (p : Nat) (extra : List B2Gate) : B2Circuit :=
  let thresh := C.varCount + p
  let d := extra.length
  ⟨C.varCount,
   C.gates.take p ++ extra ++ (C.gates.drop p).map (shiftUpGate thresh d),
   shiftUpOut thresh d C.out⟩

/-- Length of `(insertGatesAt C p extra).gates` when `p ≤ C.gates.length`. -/
theorem insertGatesAt_length {C : B2Circuit} {p : Nat} (hp : p ≤ C.gates.length)
    (extra : List B2Gate) :
    (insertGatesAt C p extra).gates.length = C.gates.length + extra.length := by
  dsimp only [insertGatesAt]
  rw [List.length_append, List.length_append, List.length_take_of_le hp,
    List.length_map, List.length_drop]; omega

/-- Gate lookup in `insertGatesAt C p extra` at index `t < p`. -/
theorem insertGatesAt_getElem_lt {C : B2Circuit} {p : Nat} (hp : p ≤ C.gates.length)
    (extra : List B2Gate) {t : Nat} (ht : t < p)
    (ht' : t < (insertGatesAt C p extra).gates.length) :
    (insertGatesAt C p extra).gates[t]'ht' = C.gates[t]'(by omega) := by
  have htk : (C.gates.take p).length = p := List.length_take_of_le hp
  have ha : t < (C.gates.take p ++ extra).length := by rw [List.length_append, htk]; omega
  have hb : t < (C.gates.take p).length := by omega
  have h1 := List.getElem_append_left (as := C.gates.take p ++ extra)
    (bs := (C.gates.drop p).map (shiftUpGate (C.varCount + p) extra.length)) ha (h' := ht')
  have h2 := List.getElem_append_left (as := C.gates.take p) (bs := extra) hb (h' := ha)
  exact (h1.trans h2).trans List.getElem_take

/-- Gate lookup in `insertGatesAt C p extra` at index `p + i` (`i < extra.length`). -/
theorem insertGatesAt_getElem_mid {C : B2Circuit} {p : Nat} (hp : p ≤ C.gates.length)
    (extra : List B2Gate) {i : Nat} (hi : i < extra.length)
    (ht' : p + i < (insertGatesAt C p extra).gates.length) :
    (insertGatesAt C p extra).gates[p + i]'ht' = extra[i]'hi := by
  have htk : (C.gates.take p).length = p := List.length_take_of_le hp
  have ha : p + i < (C.gates.take p ++ extra).length := by rw [List.length_append, htk]; omega
  have hge : (C.gates.take p).length ≤ p + i := by omega
  have h1 := List.getElem_append_left (as := C.gates.take p ++ extra)
    (bs := (C.gates.drop p).map (shiftUpGate (C.varCount + p) extra.length)) ha (h' := ht')
  have h2 := List.getElem_append_right (as := C.gates.take p) (bs := extra) hge (h₂ := ha)
  exact (h1.trans h2).trans (by congr 1; omega)

/-- Gate lookup in `insertGatesAt C p extra` at index `t + extra.length` (`p ≤ t < C.gates.length`). -/
theorem insertGatesAt_getElem_ge {C : B2Circuit} {p : Nat} (hp : p ≤ C.gates.length)
    (extra : List B2Gate) {t : Nat} (hpt : p ≤ t) (ht : t < C.gates.length)
    (ht' : t + extra.length < (insertGatesAt C p extra).gates.length) :
    (insertGatesAt C p extra).gates[t + extra.length]'ht' =
      shiftUpGate (C.varCount + p) extra.length (C.gates[t]'ht) := by
  have htk : (C.gates.take p).length = p := List.length_take_of_le hp
  have hge : (C.gates.take p ++ extra).length ≤ t + extra.length := by rw [List.length_append, htk]; omega
  let bs := (C.gates.drop p).map (shiftUpGate (C.varCount + p) extra.length)
  have h1 := List.getElem_append_right (as := C.gates.take p ++ extra) (bs := bs)
    (i := t + extra.length) (h₁ := hge) (h₂ := ht')
  have h2 : bs[t + extra.length - (C.gates.take p ++ extra).length]'(by
      dsimp only [bs]; rw [List.length_map, List.length_drop, List.length_append, htk]; omega) =
      shiftUpGate (C.varCount + p) extra.length (C.gates[t]'ht) := by
    dsimp only [bs]; rw [List.getElem_map, List.getElem_drop]
    congr 2; rw [List.length_append, htk]; omega
  exact h1.trans h2

/-- `insertGatesAt` preserves `WellFormed` when `p ≤ C.gates.length` and every gate in `extra`
reads only wires `< C.varCount + p + idx`. -/
theorem insertGatesAt_wellFormed {C : B2Circuit} (hwf : C.WellFormed)
    {p : Nat} (hp : p ≤ C.gates.length) (extra : List B2Gate)
    (hextra : ∀ i (hi : i < extra.length),
      (extra[i]'hi).lhs < C.varCount + p + i ∧ (extra[i]'hi).rhs < C.varCount + p + i) :
    (insertGatesAt C p extra).WellFormed := by
  have hlen := insertGatesAt_length hp extra
  apply B2Circuit.wellFormed_of_forall
  · rw [hlen]
    have hout : (insertGatesAt C p extra).out = shiftUpOut (C.varCount + p) extra.length C.out := rfl
    rw [hout]
    have hco := hwf.1
    cases ho : C.out with
    | const b => rfl
    | wire w neg =>
        rw [ho] at hco
        have hw : w < C.varCount + C.gates.length := of_decide_eq_true hco
        dsimp only [shiftUpOut, shiftUpWire, B2Out.valid]
        change decide ((if w < C.varCount + p then w else w + extra.length) <
          C.varCount + (C.gates.length + extra.length)) = true
        by_cases hlt : w < C.varCount + p <;> simp only [hlt, ↓reduceIte, decide_eq_true_eq] <;> omega
  · intro i hi
    have hi' : i < C.gates.length + extra.length := by omega
    by_cases h1 : i < p
    · rw [insertGatesAt_getElem_lt hp extra h1 hi]
      exact hwf.2 ⟨i, by omega⟩
    · by_cases h2 : i < p + extra.length
      · have hpi : p + (i - p) = i := by omega
        have hi_eq : (insertGatesAt C p extra).gates[i]'hi = extra[i - p]'(by omega) := by
          have h := insertGatesAt_getElem_mid hp extra (i := i - p) (by omega) (by omega)
          convert h using 2; exact hpi.symm
        rw [hi_eq]
        have he := hextra (i - p) (by omega)
        change _ < C.varCount + i ∧ _ < C.varCount + i; omega
      · have hti : (i - extra.length) + extra.length = i := by omega
        have hi_eq : (insertGatesAt C p extra).gates[i]'hi =
            shiftUpGate (C.varCount + p) extra.length (C.gates[i - extra.length]'(by omega)) := by
          have h := insertGatesAt_getElem_ge hp extra (t := i - extra.length) (by omega) (by omega) (by omega)
          convert h using 2; exact hti.symm
        rw [hi_eq]
        have hwf_orig := hwf.2 ⟨i - extra.length, by omega⟩
        dsimp only [shiftUpGate, shiftUpWire] at hwf_orig ⊢
        change _ < C.varCount + i ∧ _ < C.varCount + i
        constructor
        · by_cases hlt : (C.gates[i - extra.length]'(by omega)).lhs < C.varCount + p <;>
            simp only [hlt, ↓reduceIte] <;> omega
        · by_cases hlt : (C.gates[i - extra.length]'(by omega)).rhs < C.varCount + p <;>
            simp only [hlt, ↓reduceIte] <;> omega

/-- `insertGatesAt` preserves `evalWire` on all original wires (shifted by `shiftUpWire`). -/
theorem insertGatesAt_evalWire {C : B2Circuit} (hwf : C.WellFormed)
    {p : Nat} (hp : p ≤ C.gates.length) (extra : List B2Gate)
    (hextra : ∀ i (hi : i < extra.length),
      (extra[i]'hi).lhs < C.varCount + p + i ∧ (extra[i]'hi).rhs < C.varCount + p + i)
    (z : Word) :
    ∀ w < C.varCount + C.gates.length,
      evalWire (insertGatesAt C p extra) z (shiftUpWire (C.varCount + p) extra.length w) =
      evalWire C z w := by
  set C' := insertGatesAt C p extra
  have hwf' : C'.WellFormed := insertGatesAt_wellFormed hwf hp extra hextra
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length + extra.length := insertGatesAt_length hp extra
  intro w; induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases hwn : w < C.varCount
      · have hlt : w < C.varCount + p := by omega
        dsimp only [shiftUpWire]; simp only [hlt, ↓reduceIte]
        rw [evalWire_input C' z hwn, evalWire_input C z hwn]
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq]
        by_cases htp : t < p
        · have hlt : C.varCount + t < C.varCount + p := by omega
          dsimp only [shiftUpWire]; simp only [hlt, ↓reduceIte]
          have ht' : t < C'.gates.length := by omega
          rw [← hvc', evalWire_gate hwf' z ht', hvc', evalWire_gate hwf z ht,
            insertGatesAt_getElem_lt hp extra htp ht']
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          have hL := ih (C.gates[t]'ht).lhs (by omega) (by omega)
          have hR := ih (C.gates[t]'ht).rhs (by omega) (by omega)
          have hLl : (C.gates[t]'ht).lhs < C.varCount + p := by omega
          have hRl : (C.gates[t]'ht).rhs < C.varCount + p := by omega
          dsimp only [shiftUpWire] at hL hR
          simp only [hLl, ↓reduceIte] at hL; simp only [hRl, ↓reduceIte] at hR
          rw [hL, hR]
        · have hnot : ¬ (C.varCount + t < C.varCount + p) := by omega
          dsimp only [shiftUpWire]; simp only [hnot, ↓reduceIte]
          have hadd : C.varCount + t + extra.length = C.varCount + (t + extra.length) := by omega
          have ht' : t + extra.length < C'.gates.length := by omega
          rw [hadd, ← hvc', evalWire_gate hwf' z ht', hvc', evalWire_gate hwf z ht,
            insertGatesAt_getElem_ge hp extra (by omega) ht ht']
          dsimp only [shiftUpGate]
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- `insertGatesAt` preserves circuit evaluation identically on every input word `z`. -/
theorem insertGatesAt_eval {C : B2Circuit} (hwf : C.WellFormed)
    {p : Nat} (hp : p ≤ C.gates.length) (extra : List B2Gate)
    (hextra : ∀ i (hi : i < extra.length),
      (extra[i]'hi).lhs < C.varCount + p + i ∧ (extra[i]'hi).rhs < C.varCount + p + i)
    (z : Word) :
    (insertGatesAt C p extra).eval z = C.eval z := by
  rw [eval_eq_evalOut_wire, eval_eq_evalOut_wire]
  have hout' : (insertGatesAt C p extra).out = shiftUpOut (C.varCount + p) extra.length C.out := rfl
  rw [hout']
  have hco := hwf.1
  cases ho : C.out with
  | const b => rfl
  | wire w neg =>
      rw [ho] at hco
      have hw : w < C.varCount + C.gates.length := of_decide_eq_true hco
      dsimp only [shiftUpOut]
      rw [insertGatesAt_evalWire hwf hp extra hextra z w hw]

/-- `insertGatesAt` preserves `isActiveWire` on every original wire (shifted by `shiftUpWire`). -/
theorem insertGatesAt_isActiveWire_eq {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {p : Nat} (hp : p ≤ C.gates.length) (extra : List B2Gate)
    (hextra : ∀ i (hi : i < extra.length),
      (extra[i]'hi).lhs < C.varCount + p + i ∧ (extra[i]'hi).rhs < C.varCount + p + i) :
    ∀ w < C.varCount + C.gates.length,
      isActiveWire (insertGatesAt C p extra) S (shiftUpWire (C.varCount + p) extra.length w) =
      isActiveWire C S w := by
  set C' := insertGatesAt C p extra
  have hwf' : C'.WellFormed := insertGatesAt_wellFormed hwf hp extra hextra
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length + extra.length := insertGatesAt_length hp extra
  intro w; induction w using Nat.strongRecOn with
  | ind w ih =>
      intro hw
      by_cases hwn : w < C.varCount
      · have hlt : w < C.varCount + p := by omega
        dsimp only [shiftUpWire]; simp only [hlt, ↓reduceIte]
        rw [isActiveWire_input C' S hwn, isActiveWire_input C S hwn]
      · set t := w - C.varCount
        have ht : t < C.gates.length := by omega
        have hw_eq : w = C.varCount + t := by omega
        rw [hw_eq]
        by_cases htp : t < p
        · have hlt : C.varCount + t < C.varCount + p := by omega
          dsimp only [shiftUpWire]; simp only [hlt, ↓reduceIte]
          have ht' : t < C'.gates.length := by omega
          rw [← hvc', isActiveWire_gate hwf' S ht', hvc', isActiveWire_gate hwf S ht,
            insertGatesAt_getElem_lt hp extra htp ht']
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          have hL := ih (C.gates[t]'ht).lhs (by omega) (by omega)
          have hR := ih (C.gates[t]'ht).rhs (by omega) (by omega)
          have hLl : (C.gates[t]'ht).lhs < C.varCount + p := by omega
          have hRl : (C.gates[t]'ht).rhs < C.varCount + p := by omega
          dsimp only [shiftUpWire] at hL hR
          simp only [hLl, ↓reduceIte] at hL; simp only [hRl, ↓reduceIte] at hR
          rw [hL, hR]
        · have hnot : ¬ (C.varCount + t < C.varCount + p) := by omega
          dsimp only [shiftUpWire]; simp only [hnot, ↓reduceIte]
          have hadd : C.varCount + t + extra.length = C.varCount + (t + extra.length) := by omega
          have ht' : t + extra.length < C'.gates.length := by omega
          rw [hadd, ← hvc', isActiveWire_gate hwf' S ht', hvc', isActiveWire_gate hwf S ht,
            insertGatesAt_getElem_ge hp extra (by omega) ht ht']
          dsimp only [shiftUpGate]
          have hwf_t := hwf.2 ⟨t, ht⟩; dsimp only at hwf_t
          rw [ih _ (by omega) (by omega), ih _ (by omega) (by omega)]

/-- `insertGatesAt` with non-`AND` gates (`∀ g ∈ extra, g.op.isAndType = false`) preserves
`activeAndGateCount` exactly. -/
theorem insertGatesAt_activeAndGateCount_eq {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {p : Nat} (hp : p ≤ C.gates.length) (extra : List B2Gate)
    (hextra : ∀ i (hi : i < extra.length),
      (extra[i]'hi).lhs < C.varCount + p + i ∧ (extra[i]'hi).rhs < C.varCount + p + i)
    (hnoAnd : ∀ g ∈ extra, g.op.isAndType = false) :
    activeAndGateCount (insertGatesAt C p extra) S = activeAndGateCount C S := by
  set C' := insertGatesAt C p extra
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length + extra.length := insertGatesAt_length hp extra
  have hact_eq := insertGatesAt_isActiveWire_eq hwf S hp extra hextra
  let fC' : Nat → Bool := fun j =>
    isActiveWire C' S (C'.varCount + j) &&
      match C'.gates[j]? with | some g => g.op.isAndType | none => false
  let fC : Nat → Bool := fun j =>
    isActiveWire C S (C.varCount + j) &&
      match C.gates[j]? with | some g => g.op.isAndType | none => false
  have hrange_split : ∀ a b : Nat, List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
        rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
          List.map_singleton, List.append_assoc]
  have hC_sp : List.range C.gates.length =
      List.range p ++ (List.range (C.gates.length - p)).map (p + ·) := by
    have : C.gates.length = p + (C.gates.length - p) := by omega
    conv_lhs => rw [this]
    exact hrange_split p (C.gates.length - p)
  have hC'_sp : List.range C'.gates.length =
      List.range p ++ (List.range extra.length).map (p + ·) ++
        (List.range (C.gates.length - p)).map (p + extra.length + ·) := by
    have h1 : C'.gates.length = p + extra.length + (C.gates.length - p) := by omega
    rw [h1, hrange_split (p + extra.length) (C.gates.length - p), hrange_split p extra.length]
  dsimp only [activeAndGateCount]
  change ((List.range C'.gates.length).filter fC').length = ((List.range C.gates.length).filter fC).length
  rw [hC'_sp, hC_sp, List.filter_append, List.filter_append, List.filter_append,
    List.length_append, List.length_append, List.length_append]
  have hseg1 : ((List.range p).filter fC').length = ((List.range p).filter fC).length := by
    congr 1
    refine List.filter_congr fun j hj => ?_
    have hjp : j < p := List.mem_range.mp hj
    have hjC : j < C.gates.length := by omega
    have hjC' : j < C'.gates.length := by omega
    dsimp only [fC', fC]
    rw [List.getElem?_eq_getElem hjC', List.getElem?_eq_getElem hjC,
      insertGatesAt_getElem_lt hp extra hjp hjC']
    have hact := hact_eq (C.varCount + j) (by omega)
    dsimp only [shiftUpWire] at hact
    have hlt : C.varCount + j < C.varCount + p := by omega
    simp only [hlt, ↓reduceIte] at hact
    rw [hvc', hact]
  have hseg2 : (((List.range extra.length).map (p + ·)).filter fC').length = 0 := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    have hilt : i < extra.length := List.mem_range.mp hi
    have hpi : p + i < C'.gates.length := by omega
    dsimp only [fC']
    rw [List.getElem?_eq_getElem hpi, insertGatesAt_getElem_mid hp extra hilt hpi]
    dsimp only
    rw [hnoAnd _ (List.getElem_mem hilt)]
    simp
  have hseg3 : (((List.range (C.gates.length - p)).map (p + extra.length + ·)).filter fC').length =
      (((List.range (C.gates.length - p)).map (p + ·)).filter fC).length := by
    rw [List.filter_map, List.filter_map, List.length_map, List.length_map]
    congr 1
    refine List.filter_congr fun i hi => ?_
    have hilt : i < C.gates.length - p := List.mem_range.mp hi
    have hpi : p + i < C.gates.length := by omega
    have hpi' : p + extra.length + i < C'.gates.length := by omega
    have hcomm : p + extra.length + i = (p + i) + extra.length := by omega
    dsimp only [Function.comp_def, fC', fC]
    rw [List.getElem?_eq_getElem hpi', List.getElem?_eq_getElem hpi]
    have hget : C'.gates[p + extra.length + i]'hpi' =
        shiftUpGate (C.varCount + p) extra.length (C.gates[p + i]'hpi) := by
      have h := insertGatesAt_getElem_ge hp extra (t := p + i) (by omega) hpi
        (by rw [insertGatesAt_length hp extra]; omega)
      convert h using 2
    have hact := hact_eq (C.varCount + (p + i)) (by omega)
    dsimp only [shiftUpWire] at hact
    have hnot : ¬ (C.varCount + (p + i) < C.varCount + p) := by omega
    simp only [hnot, ↓reduceIte] at hact
    have hadd : C.varCount + (p + i) + extra.length = C.varCount + (p + extra.length + i) := by omega
    rw [hadd] at hact
    rw [hvc', hact, hget]; rfl
  omega

/-- Build an `XOR`-only gate chain starting at wire index `base` computing the parity
of a non-empty list of wires `w₀ :: ws` (all `< base`). -/
def xorChainGates (base w₀ : Nat) : List Nat → List B2Gate
  | [] => []
  | w :: ws => ⟨.xorOp, w₀, w⟩ :: xorChainGates (base + 1) base ws

/-- `xorChainGates` builds exactly `ws.length` gates. -/
theorem xorChainGates_length (base w₀ : Nat) (ws : List Nat) :
    (xorChainGates base w₀ ws).length = ws.length := by
  induction ws generalizing base w₀ with
  | nil => rfl
  | cons w ws ih => simp [xorChainGates, ih]

/-- Every gate produced by `xorChainGates` is `XOR` (`isAndType = false`). -/
theorem xorChainGates_noAnd (base w₀ : Nat) (ws : List Nat) :
    ∀ g ∈ xorChainGates base w₀ ws, g.op.isAndType = false := by
  induction ws generalizing base w₀ with
  | nil => intro g hg; cases hg
  | cons w ws ih =>
      intro g hg
      rcases List.mem_cons.mp hg with rfl | hm
      · rfl
      · exact ih _ _ g hm

/-- Every gate in `xorChainGates base w₀ ws` reads wires strictly below `base + i`. -/
theorem xorChainGates_wf (base w₀ : Nat) (ws : List Nat)
    (hw₀ : w₀ < base) (hws : ∀ w ∈ ws, w < base) :
    ∀ i (hi : i < (xorChainGates base w₀ ws).length),
      let gs := xorChainGates base w₀ ws
      (gs[i]'hi).lhs < base + i ∧ (gs[i]'hi).rhs < base + i := by
  induction ws generalizing base w₀ with
  | nil => intro i hi; simp [xorChainGates] at hi
  | cons w ws ih =>
      intro i hi
      cases i with
      | zero =>
          simp only [xorChainGates, List.getElem_cons_zero, Nat.add_zero]
          exact ⟨hw₀, hws w List.mem_cons_self⟩
      | succ i =>
          simp only [xorChainGates, List.getElem_cons_succ]
          have hi' : i < (xorChainGates (base + 1) base ws).length := by
            simp only [xorChainGates, List.length_cons] at hi; omega
          have h := ih (base + 1) base (by omega)
            (fun u hu => Nat.lt_succ_of_lt (hws u (List.mem_cons_of_mem w hu))) i hi'
          omega

/-- Evaluating `xorChainGates` starting at `vals.length` produces final output wire equal
to `xor (lookup vals w₀) (xorList (ws.map (lookup vals)))`. -/
theorem evalB2Gates_xorChain (vals : Word) (w₀ : Nat) (ws : List Nat)
    (hw₀ : w₀ < vals.length) (hws : ∀ w ∈ ws, w < vals.length) :
    let out := evalB2Gates (xorChainGates vals.length w₀ ws) vals
    OracleCircuit.lookup out (if ws.isEmpty then w₀ else vals.length + ws.length - 1) =
      xor (OracleCircuit.lookup vals w₀) (xorList (ws.map (OracleCircuit.lookup vals))) := by
  induction ws generalizing vals w₀ with
  | nil => simp [xorChainGates, evalB2Gates, xorList]
  | cons w ws ih =>
      dsimp only [xorChainGates, evalB2Gates, List.isEmpty_cons, List.length_cons, List.map_cons, xorList]
      set v' := vals ++ [B2Op.xorOp.eval (OracleCircuit.lookup vals w₀) (OracleCircuit.lookup vals w)]
      have hv'_len : v'.length = vals.length + 1 := by
        dsimp only [v']; rw [List.length_append, List.length_singleton]
      have hrec := ih v' vals.length (by omega) (fun u hu => by
        have := hws u (List.mem_cons_of_mem w hu); omega)
      have hmap_eq : ws.map (OracleCircuit.lookup v') = ws.map (OracleCircuit.lookup vals) :=
        List.map_congr_left fun u hu => lookup_append_left_lt (hws u (List.mem_cons_of_mem w hu))
      have hv_top : OracleCircuit.lookup v' vals.length =
          xor (OracleCircuit.lookup vals w₀) (OracleCircuit.lookup vals w) := by
        rw [lookup_append_singleton_eq rfl]
        cases OracleCircuit.lookup vals w₀ <;> cases OracleCircuit.lookup vals w <;> rfl
      rw [hmap_eq, hv_top] at hrec
      have hidx : (if ws.isEmpty = true then vals.length else v'.length + ws.length - 1) =
          vals.length + (ws.length + 1) - 1 := by
        cases ws with
        | nil => simp
        | cons _ _ => simp [hv'_len]; omega
      dsimp only at hrec
      rw [hidx] at hrec
      have hgoal : evalB2Gates (xorChainGates (vals.length + 1) vals.length ws) v' =
          evalB2Gates (xorChainGates v'.length vals.length ws) v' := by rw [hv'_len]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hgoal, hrec, Bool.xor_assoc]; rfl

/-- Helper: `removeGate` never increases `activeAndGateCount` under an activity-monotone replacement. -/
theorem removeGate_activeAndGateCount_le {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {j : Nat} (hj : j < C.gates.length) {rep : B2Out}
    (hrep_wf : rep.valid (C.varCount + j) = true)
    (hrep_act : ∀ w neg, rep = .wire w neg →
      isActiveWire C S w = true → isActiveWire C S (C.varCount + j) = true) :
    activeAndGateCount (C.removeGate j rep) S ≤ activeAndGateCount C S := by
  set C' := C.removeGate j rep
  have hlen' : C'.gates.length = C.gates.length - 1 := by
    have hsz : C'.gates.length + 1 = C.gates.length := C.removeGate_size hj rep; omega
  let u : Nat → Nat := fun t' => if t' < j then t' else t' + 1
  have hu_inj : ∀ a b, u a = u b → a = b := by
    intro a b h; dsimp only [u] at h
    by_cases ha : a < j <;> by_cases hb : b < j <;> simp only [ha, hb, ↓reduceIte] at h <;> omega
  let L₁ := (List.range C'.gates.length).filter fun t' =>
    isActiveWire C' S (C'.varCount + t') &&
      match C'.gates[t']? with | some g => g.op.isAndType | none => false
  let L₂ := (List.range C.gates.length).filter fun t =>
    isActiveWire C S (C.varCount + t) &&
      match C.gates[t]? with | some g => g.op.isAndType | none => false
  have hsub : ∀ x ∈ L₁.map u, x ∈ L₂ := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨t', ht', rfl⟩
    have ht'r : t' < C'.gates.length := List.mem_range.mp (List.mem_filter.mp ht').1
    rcases Bool.and_eq_true_iff.mp (List.mem_filter.mp ht').2 with ⟨ha', hand'⟩
    rw [List.getElem?_eq_getElem ht'r] at hand'
    have hact_u : isActiveWire C S (C.varCount + u t') = true := by
      have himp := removeGate_isActiveWire_imp hwf S hj hrep_wf hrep_act
        (C.varCount + t') (by omega) ha'
      have hcond : (if C.varCount + t' < C.varCount + j then C.varCount + t' else C.varCount + t' + 1) =
          C.varCount + u t' := by
        dsimp only [u]; by_cases hlt : t' < j
        · have h1 : C.varCount + t' < C.varCount + j := by omega
          simp only [hlt, h1, ↓reduceIte]
        · have h1 : ¬ (C.varCount + t' < C.varCount + j) := by omega
          simp only [hlt, h1, ↓reduceIte]; omega
      rwa [hcond] at himp
    have hu_lt : u t' < C.gates.length := by
      dsimp only [u]; by_cases hlt : t' < j <;> simp only [hlt, ↓reduceIte] <;> omega
    have hand_u : (C.gates[u t']'hu_lt).op.isAndType = true := by
      by_cases hlt : t' < j
      · have hueq : u t' = t' := by simp [u, hlt]
        have htk : t' < (C.gates.take j).length := by rw [List.length_take_of_le (Nat.le_of_lt hj)]; exact hlt
        have hget : C'.gates[t']'ht'r = C.gates[u t']'hu_lt := by
          have h1 : C'.gates[t']'ht'r = C.gates[t']'(by omega) :=
            (List.getElem_append_left htk (h' := ht'r)).trans List.getElem_take
          exact h1.trans (by congr 1; exact hueq.symm)
        rw [← hget]; exact hand'
      · have hueq : u t' = t' + 1 := by simp [u, hlt]
        have htk : (C.gates.take j).length = j := List.length_take_of_le (Nat.le_of_lt hj)
        let bs := (C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) rep)
        have hget : C'.gates[t']'ht'r = substWireInGate (C.varCount + j) rep (C.gates[u t']'hu_lt) := by
          have h1 := List.getElem_append_right (as := C.gates.take j) (bs := bs) (i := t')
            (h₁ := by omega) (h₂ := ht'r)
          have h2 : bs[t' - (C.gates.take j).length]'(by
              dsimp only [bs]; rw [List.length_map, List.length_drop]; omega) =
              substWireInGate (C.varCount + j) rep (C.gates[u t']'hu_lt) := by
            dsimp only [bs]; rw [List.getElem_map, List.getElem_drop]; congr 2; omega
          exact h1.trans h2
        rw [hget] at hand'
        exact substWireInGate_isAndType_imp _ _ _ hand'
    refine List.mem_filter.mpr ⟨List.mem_range.mpr hu_lt, ?_⟩
    rw [List.getElem?_eq_getElem hu_lt, hact_u]
    dsimp only; rw [hand_u]; rfl
  have hnd1 : (L₁.map u).Nodup := List.Nodup.map hu_inj (List.Nodup.filter _ List.nodup_range)
  have hle : (L₁.map u).length ≤ L₂.length := by
    have hsub_len : ∀ (A B : List Nat), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
      intro A; induction A with
      | nil => intro B _ _; exact Nat.zero_le _
      | cons a as ih =>
          intro B hnd hsub'
          have haB : a ∈ B := hsub' a List.mem_cons_self
          have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
          have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
          have h1 := ih (B.erase a) hnd_as fun x hx =>
            (List.mem_erase_of_ne (fun h => ha_not (by subst h; exact hx))).mpr
              (hsub' x (List.mem_cons_of_mem a hx))
          have h2 : (B.erase a).length + 1 = B.length := by
            rw [List.length_erase_of_mem haB]; have := List.length_pos_of_mem haB; omega
          simp only [List.length_cons]; omega
    exact hsub_len _ _ hnd1 hsub
  change L₁.length ≤ L₂.length
  simpa only [List.length_map] using hle

/-- `C.simplify` never increases `activeAndGateCount C S`. -/
theorem simplify_activeAndGateCount_le {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat) :
    activeAndGateCount C.simplify S ≤ activeAndGateCount C S := by
  have hstep : ∀ C₁ C₂ : B2Circuit, C₁.WellFormed → C₁.simplifyStep = some C₂ →
      C₂.WellFormed ∧ activeAndGateCount C₂ S ≤ activeAndGateCount C₁ S := by
    intro C₁ C₂ hwf₁ hs
    dsimp only [B2Circuit.simplifyStep] at hs
    cases hfind : (List.range C₁.gates.length).find? _ with
    | none => rw [hfind] at hs; cases hs
    | some j =>
        have hj : j < C₁.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        rw [hfind] at hs; dsimp only at hs
        rw [List.getElem?_eq_getElem hj] at hs; dsimp only at hs
        have hwf_j := hwf₁.2 ⟨j, hj⟩; dsimp only at hwf_j
        split_ifs at hs with hdeg hself <;> injection hs with hEq <;> subst hEq
        · have hrep_wf : (C₁.gates[j]'hj).toOut.valid (C₁.varCount + j) = true := by
            dsimp only [B2Gate.toOut]; split_ifs <;> simp [B2Out.valid, hwf_j.1, hwf_j.2]
          exact ⟨C₁.removeGate_wellFormed hwf₁ hj hrep_wf,
            removeGate_activeAndGateCount_le hwf₁ S hj hrep_wf
              (toOut_hrep_act_of_isDegenerate hwf₁ S hj)⟩
        · have hrep_wf : (B2Gate.mk (C₁.gates[j]'hj).op.diagOp
              (C₁.gates[j]'hj).lhs (C₁.gates[j]'hj).rhs).toOut.valid (C₁.varCount + j) = true := by
            dsimp only [B2Gate.toOut]; split_ifs <;> simp [B2Out.valid, hwf_j.1, hwf_j.2]
          exact ⟨C₁.removeGate_wellFormed hwf₁ hj hrep_wf,
            removeGate_activeAndGateCount_le hwf₁ S hj hrep_wf
              (diagOp_toOut_hrep_act hwf₁ S hj hself)⟩
        · exact ⟨C₁.removeGate_wellFormed hwf₁ hj rfl,
            removeGate_activeAndGateCount_le hwf₁ S hj rfl (fun _ _ h => by cases h)⟩
  have hfuel : ∀ fuel C₁, C₁.WellFormed →
      activeAndGateCount (C₁.simplifyFuel fuel) S ≤ activeAndGateCount C₁ S := by
    intro fuel; induction fuel with
    | zero => intro C₁ _; exact Nat.le_refl _
    | succ fuel ih =>
        intro C₁ hwf₁; dsimp only [B2Circuit.simplifyFuel]
        cases hs : C₁.simplifyStep with
        | none => exact Nat.le_refl _
        | some C₂ =>
            obtain ⟨hwf₂, hle⟩ := hstep C₁ C₂ hwf₁ hs
            exact Nat.le_trans (ih C₂ hwf₂) hle
  exact hfuel C.gates.length C hwf

/-- Replacing an active `AND`-type gate `k` by a gate that is either non-`AND` or
inactive strictly drops `activeAndGateCount C S` by at least `1`. -/
theorem replaceGateAt_activeAndGateCount_lt {C : B2Circuit} (hwf : C.WellFormed) (S : List Nat)
    {k : Nat} (hk : k < C.gates.length)
    (hact_k : isActiveWire C S (C.varCount + k) = true)
    (hand_k : (C.gates[k]'hk).op.isAndType = true)
    {gNew : B2Gate} (hg : gNew.lhs < C.varCount + k ∧ gNew.rhs < C.varCount + k)
    (hact_imp : ((!gNew.op.dependsOnlyRight && isActiveWire C S gNew.lhs) ||
                 (!gNew.op.dependsOnlyLeft && isActiveWire C S gNew.rhs)) = true →
                isActiveWire C S (C.varCount + k) = true)
    (hdrop : gNew.op.isAndType = false ∨
      ((!gNew.op.dependsOnlyRight && isActiveWire C S gNew.lhs) ||
       (!gNew.op.dependsOnlyLeft && isActiveWire C S gNew.rhs)) = false) :
    activeAndGateCount (replaceGateAt C k gNew) S + 1 ≤ activeAndGateCount C S := by
  set C' := replaceGateAt C k gNew
  have hwf' : C'.WellFormed := replaceGateAt_wellFormed hwf hk hg
  have hvc' : C'.varCount = C.varCount := rfl
  have hlen' : C'.gates.length = C.gates.length := List.length_set
  have himp := replaceGateAt_isActiveWire_imp hwf S hk hg hact_imp
  let p' : Nat → Bool := fun t =>
    isActiveWire C' S (C'.varCount + t) &&
      match C'.gates[t]? with | some g => g.op.isAndType | none => false
  let p : Nat → Bool := fun t =>
    isActiveWire C S (C.varCount + t) &&
      match C.gates[t]? with | some g => g.op.isAndType | none => false
  have hp'_k : p' k = false := by
    dsimp only [p']
    have hk' : k < C'.gates.length := by omega
    have hget : C'.gates[k]'hk' = gNew := List.getElem_set_self (h := hk')
    rw [List.getElem?_eq_getElem hk', hget]
    dsimp only
    rcases hdrop with hna | hni
    · simp [hna]
    · rw [isActiveWire_gate hwf' S hk', hget]
      have hfa : ((!gNew.op.dependsOnlyRight && isActiveWire C' S gNew.lhs) ||
                  (!gNew.op.dependsOnlyLeft && isActiveWire C' S gNew.rhs)) = false := by
        by_contra hne
        have ht : ((!gNew.op.dependsOnlyRight && isActiveWire C' S gNew.lhs) ||
                   (!gNew.op.dependsOnlyLeft && isActiveWire C' S gNew.rhs)) = true := by
          cases h : ((!gNew.op.dependsOnlyRight && isActiveWire C' S gNew.lhs) ||
                     (!gNew.op.dependsOnlyLeft && isActiveWire C' S gNew.rhs))
          · exact absurd h hne
          · rfl
        have h1 : ((!gNew.op.dependsOnlyRight && isActiveWire C S gNew.lhs) ||
                   (!gNew.op.dependsOnlyLeft && isActiveWire C S gNew.rhs)) = true := by
          rcases Bool.or_eq_true_iff.mp ht with hl | hr
          · rcases Bool.and_eq_true_iff.mp hl with ⟨hd, ha⟩
            simp [hd, himp gNew.lhs (by omega) ha]
          · rcases Bool.and_eq_true_iff.mp hr with ⟨hd, ha⟩
            simp [hd, himp gNew.rhs (by omega) ha]
        rw [hni] at h1; cases h1
      simp [hfa]
  have hp_k : p k = true := by
    dsimp only [p]; rw [List.getElem?_eq_getElem hk, hact_k]
    dsimp only; rw [hand_k]; rfl
  dsimp only [activeAndGateCount]
  rw [hlen']
  refine filter_length_lt_of_imp_drop (List.range C.gates.length) p' p List.nodup_range
    (List.mem_range.mpr hk) hp'_k hp_k fun t ht hpt => ?_
  have htC : t < C.gates.length := List.mem_range.mp ht
  have ht' : t < C'.gates.length := by omega
  by_cases htk : t = k
  · subst htk; rw [hp'_k] at hpt; cases hpt
  · dsimp only [p', p] at hpt ⊢
    rcases Bool.and_eq_true_iff.mp hpt with ⟨ha', hg'⟩
    rw [List.getElem?_eq_getElem ht'] at hg'
    have hget : C'.gates[t]'ht' = C.gates[t]'htC := List.getElem_set_ne (Ne.symm htk) (hj := ht')
    rw [hget] at hg'
    rw [List.getElem?_eq_getElem htC, hg', himp (C.varCount + t) (by omega) ha']; rfl

/-- `restrictVarKeep` never increases `activeAndGateCount` when `S' ⊆ S`. -/
theorem restrictVarKeep_activeAndGateCount_le {C : B2Circuit} (hwf : C.WellFormed)
    (hvc : 2 ≤ C.varCount) {S S' : List Nat} (i : Nat) (b : Bool)
    (hsub : ∀ x ∈ S', x ∈ S) :
    activeAndGateCount (C.restrictVarKeep i b) S' ≤ activeAndGateCount C S := by
  set C' := C.restrictVarKeep i b
  have hlen' : C'.gates.length = C.gates.length := List.length_map _
  have himp := restrictVarKeep_isActiveWire_imp hwf hvc i b hsub
  dsimp only [activeAndGateCount]; rw [hlen']
  refine filter_length_le_of_imp _ _ _ fun t ht h => ?_
  have htC : t < C.gates.length := List.mem_range.mp ht
  have ht' : t < C'.gates.length := by omega
  rcases Bool.and_eq_true_iff.mp h with ⟨ha', hg'⟩
  rw [List.getElem?_eq_getElem ht'] at hg'
  rw [List.getElem?_eq_getElem htC]
  have ha := himp (C.varCount + t) (by omega) ha'
  have hg : (C.gates[t]'htC).op.isAndType = true := by
    have hget : C'.gates[t]'ht' =
        (let dummy := if i = 0 then 1 else 0
         let g := C.gates[t]'htC
         if g.lhs = i ∧ g.rhs = i then ⟨.constOp (g.op.eval b b), dummy, dummy⟩
         else if g.lhs = i then ⟨g.op.fixLeft b, dummy, g.rhs⟩
         else if g.rhs = i then ⟨g.op.fixRight b, g.lhs, dummy⟩
         else g) := List.getElem_map _
    rw [hget] at hg'; dsimp only at hg'
    set g := C.gates[t]'htC
    by_cases hl : g.lhs = i <;> by_cases hr : g.rhs = i <;>
      simp only [hl, hr, and_self, and_false, false_and, ↓reduceIte] at hg'
    · cases g.op.eval b b <;> simp [B2Op.constOp, B2Op.isAndType, B2Op.isDegenerate,
        B2Op.dependsOnlyLeft] at hg'
    · rw [fixLeft_isAndType_false] at hg'; cases hg'
    · rw [fixRight_isAndType_false] at hg'; cases hg'
    · exact hg'
  dsimp only; rw [ha, hg]; rfl

end PNP.Paul77

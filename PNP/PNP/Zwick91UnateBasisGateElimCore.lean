/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Zwick (`1991`) Unate Basis `U_2`, Symmetric Functions & Gate-Elimination Core

First module (`M1`) of the four-module formalization of Uri Zwick, *"A `4n` Lower Bound on the
Combinational Complexity of Certain Symmetric Boolean Functions over the Basis of Unate Dyadic
Boolean Functions"*, *SIAM J. Comput.* 20(3):499–505 / 545–564 (1991), `doi:10.1137/0220032`
(preliminary *FOCS 1990*).

## Main Definitions and Results

1. **Unate Dyadic Basis `U_2 = B_2 \ {⊕, ≡}` (`U2Op`, `U2Circuit`):**
   - Exact characterization of `B2Op.isU2` (`14` operations total: `8` non-degenerate AND/OR-type
     gates with optional input/output negations, `4` unary projections/negations, and `2`
     constants).
   - Constructive equivalence `b2Op_isU2_iff_andOr_neg`: a `B2Op` is in `U_2` if and only if it is
     degenerate or equals `(a ^^ s₁) && (b ^^ s₂)` (optionally output-negated) — equivalently
     `{∧, ∨}` with wire negations.
   - Proof that `XOR` (`⊕`) and `XNOR` (`≡`) lie outside `U_2`, cannot be computed by `0`, `1`, or
     `2` `U_2` gates (`xor_not_computable_in_le_two_u2_gates`), and ARE computed by an explicit
     `3`-gate `U_2` circuit (`xor2U2Circuit`, vs. `1` gate over `B_2`).
   - Exact `U_2` composition closure lemma (`u2_compose_triangle_left`, `u2_compose_triangle_right`):
     for any `op₀, op₁ ∈ U_2`, both `op₁(x, op₀(x, y))` and `op₁(op₀(x, y), x)` lie in `U_2`. This
     drives the top-gate no-triangle normal form in `M2`.

2. **Symmetric Functions, `MOD_3^r`, `Q_{2,3}`, and Zwick's Admissible Spectrum Class:**
   - `symFn s z := s (bitSum z)` and `mod3Fn r z := decide (bitSum z % 3 = r)`.
   - `InQ23 n f`: for every distinct pair of input indices `i ≠ j < n`, the four `2`-variable
     restrictions `f|_{x_i=a, x_j=b}` yield at least `3` pairwise distinct subfunctions on `n - 2`
     inputs.
   - `ZwickSpectrum n s`: spectrum `s` on `[0 .. n]` avoids `000`, `111`, `0101`, and `1010`.
   - Exact closure under single-variable restrictions (`zwickSpectrum_shift_zero`,
     `zwickSpectrum_shift_one`), essentiality of all variables, non-degeneracy under any single
     variable restriction, `InQ23 n (symFn s)` for all `n ≥ 3`, and verification that `mod3Fn r`
     and the second-bit-of-sum (`(k / 2) % 2 = 0`) belong to `ZwickSpectrum` for every `n`.

3. **Gate-Elimination Primitives & Warm-Up `3n - O(1)` Lower Bound over `U_2`:**
   - `U2Circuit n`: bundled well-formed `U_2` circuit on `n` variables, with `restrictVar`,
     `simplify`, `gateRefCount`, `wireSum`, and the Zwick potential `zwickPotential C`.
   - Warm-up `u2_parity_warmup_three_n_bound` (`≥ 3n - 3` for `PARITY_n`) and
     `u2_zwickSym_warmup_three_n_bound` (`≥ 3n - 5` for every `ZwickSpectrum n s` symmetric
     function) as a stepping stone to the `4n - 9` breakthrough in `M2`.
-/

namespace PNP.Zwick91

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: The Unate Dyadic Basis `U_2 = B_2 \ {⊕, ≡}` -/

/-- The `8` non-degenerate unate (`AND`/`OR`-type) binary Boolean gates in `U_2`. -/
def allAndTypeOps : List B2Op :=
  allB2Ops.filter fun op => op.isAndType

/-- The `14` unate binary Boolean gates `U_2 = B_2 \ {⊕, ≡}`. -/
def allU2Ops : List B2Op :=
  allB2Ops.filter fun op => op.isU2

/-- Exactly `14` of the `16` binary Boolean operations belong to `U_2`. -/
theorem allU2Ops_length : allU2Ops.length = 14 := by decide

/-- Exactly `8` of the `16` binary Boolean operations are non-degenerate `U_2` (`AND`/`OR`-type)
gates. -/
theorem allAndTypeOps_length : allAndTypeOps.length = 8 := by decide

/-- `XOR` (`⊕`) does not belong to the unate basis `U_2`. -/
theorem xorOp_not_isU2 : B2Op.xorOp.isU2 = false := by decide

/-- `XNOR` (`≡`) does not belong to the unate basis `U_2`. -/
theorem xnorOp_not_isU2 : B2Op.xnorOp.isU2 = false := by decide

/-- Every non-degenerate `U_2` gate is `AND`-type (`isAndType = true`). -/
theorem b2Op_isAndType_of_isU2_not_deg {op : B2Op}
    (hu : op.isU2 = true) (hnd : op.isDegenerate = false) :
    op.isAndType = true := by
  rcases op with ⟨a, b, c, d⟩
  revert hu hnd
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Conversely, every `AND`-type gate belongs to `U_2` and is non-degenerate. -/
theorem b2Op_isU2_and_not_deg_of_isAndType {op : B2Op} (h : op.isAndType = true) :
    op.isU2 = true ∧ op.isDegenerate = false := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact characterization of non-degenerate `U_2` operations: `op.isAndType = true` if and only if
`op` is an `AND` gate with optional input and output negations `(a ^^ s₁) && (b ^^ s₂) ^^ s₃`. -/
theorem b2Op_isAndType_iff_signed_and (op : B2Op) :
    op.isAndType = true ↔
      ∃ s₁ s₂ s₃ : Bool, ∀ a b : Bool,
        op.eval a b = xor ((xor a s₁) && (xor b s₂)) s₃ := by
  have hdec : op.isAndType = true ↔
      ([false, true].any fun s₁ => [false, true].any fun s₂ => [false, true].any fun s₃ =>
        [false, true].all fun a => [false, true].all fun b =>
          op.eval a b == xor ((xor a s₁) && (xor b s₂)) s₃) = true := by
    rcases op with ⟨f00, f01, f10, f11⟩
    cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> decide
  rw [hdec]
  simp only [List.any_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false,
    beq_iff_eq]
  constructor
  · rintro ⟨s₁, _, s₂, _, s₃, _, h⟩
    exact ⟨s₁, s₂, s₃, fun a b => h a (by cases a <;> simp) b (by cases b <;> simp)⟩
  · rintro ⟨s₁, s₂, s₃, h⟩
    exact ⟨s₁, by cases s₁ <;> simp, s₂, by cases s₂ <;> simp, s₃, by cases s₃ <;> simp,
      fun a _ b _ => h a b⟩

/-- Equivalent characterization via `OR` with wire negations: every `AND`-type `U_2` operation is
also an `OR` gate with optional input/output negations (De Morgan's law). -/
theorem b2Op_isAndType_iff_signed_or (op : B2Op) :
    op.isAndType = true ↔
      ∃ s₁ s₂ s₃ : Bool, ∀ a b : Bool,
        op.eval a b = xor ((xor a s₁) || (xor b s₂)) s₃ := by
  rw [b2Op_isAndType_iff_signed_and]
  constructor
  · rintro ⟨s₁, s₂, s₃, h⟩
    refine ⟨!s₁, !s₂, !s₃, fun a b => ?_⟩
    rw [h a b]
    cases a <;> cases b <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> rfl
  · rintro ⟨s₁, s₂, s₃, h⟩
    refine ⟨!s₁, !s₂, !s₃, fun a b => ?_⟩
    rw [h a b]
    cases a <;> cases b <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> rfl

/-- Exact characterization of `U_2`: an operation lies in `U_2` iff it is either degenerate
(constant or single-variable projection/negation) or a signed `AND`/`OR` gate. -/
theorem b2Op_isU2_iff_deg_or_signed_and (op : B2Op) :
    op.isU2 = true ↔
      op.isDegenerate = true ∨
      ∃ s₁ s₂ s₃ : Bool, ∀ a b : Bool,
        op.eval a b = xor ((xor a s₁) && (xor b s₂)) s₃ := by
  rw [← b2Op_isAndType_iff_signed_and]
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Left-side composition of two `U_2` gates sharing input `x`: `op₁(x, op₀(x, y))` is ALWAYS a
single `U_2` operation on `(x, y)`. -/
def composeTriangleLeft (op₁ op₀ : B2Op) : B2Op :=
  ⟨op₁.eval false (op₀.eval false false),
   op₁.eval false (op₀.eval false true),
   op₁.eval true  (op₀.eval true  false),
   op₁.eval true  (op₀.eval true  true)⟩

/-- Right-side composition of two `U_2` gates sharing input `x`: `op₁(op₀(x, y), x)` is ALWAYS a
single `U_2` operation on `(x, y)`. -/
def composeTriangleRight (op₁ op₀ : B2Op) : B2Op :=
  ⟨op₁.eval (op₀.eval false false) false,
   op₁.eval (op₀.eval false true)  false,
   op₁.eval (op₀.eval true  false) true,
   op₁.eval (op₀.eval true  true)  true⟩

/-- Evaluation law for `composeTriangleLeft`. -/
@[simp] theorem eval_composeTriangleLeft (op₁ op₀ : B2Op) (x y : Bool) :
    (composeTriangleLeft op₁ op₀).eval x y = op₁.eval x (op₀.eval x y) := by
  cases x <;> cases y <;> rfl

/-- Evaluation law for `composeTriangleRight`. -/
@[simp] theorem eval_composeTriangleRight (op₁ op₀ : B2Op) (x y : Bool) :
    (composeTriangleRight op₁ op₀).eval x y = op₁.eval (op₀.eval x y) x := by
  cases x <;> cases y <;> rfl

/-- Closure of `U_2` under left triangle collapse: if `op₀, op₁ ∈ U_2`, then
`composeTriangleLeft op₁ op₀ ∈ U_2`. -/
theorem composeTriangleLeft_isU2 {op₁ op₀ : B2Op}
    (h₁ : op₁.isU2 = true) (h₀ : op₀.isU2 = true) :
    (composeTriangleLeft op₁ op₀).isU2 = true := by
  have hall : ∀ o₁ ∈ allU2Ops, ∀ o₀ ∈ allU2Ops, (composeTriangleLeft o₁ o₀).isU2 = true := by
    decide
  exact hall op₁ (List.mem_filter.mpr ⟨mem_allB2Ops op₁, h₁⟩)
    op₀ (List.mem_filter.mpr ⟨mem_allB2Ops op₀, h₀⟩)

/-- Closure of `U_2` under right triangle collapse: if `op₀, op₁ ∈ U_2`, then
`composeTriangleRight op₁ op₀ ∈ U_2`. -/
theorem composeTriangleRight_isU2 {op₁ op₀ : B2Op}
    (h₁ : op₁.isU2 = true) (h₀ : op₀.isU2 = true) :
    (composeTriangleRight op₁ op₀).isU2 = true := by
  have hall : ∀ o₁ ∈ allU2Ops, ∀ o₀ ∈ allU2Ops, (composeTriangleRight o₁ o₀).isU2 = true := by
    decide
  exact hall op₁ (List.mem_filter.mpr ⟨mem_allB2Ops op₁, h₁⟩)
    op₀ (List.mem_filter.mpr ⟨mem_allB2Ops op₀, h₀⟩)

/-- Swap the two inputs of a `B2Op`. -/
def swapOp (op : B2Op) : B2Op := ⟨op.f00, op.f10, op.f01, op.f11⟩

/-- Evaluation law for `swapOp`. -/
@[simp] theorem eval_swapOp (op : B2Op) (a b : Bool) :
    (swapOp op).eval a b = op.eval b a := by
  cases a <;> cases b <;> rfl

/-- `swapOp` preserves membership in `U_2`. -/
theorem swapOp_isU2 {op : B2Op} (h : op.isU2 = true) : (swapOp op).isU2 = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- For any `AND`-type operation `op`, the blocking output value on the left and right coincide:
`op.eval op.andFixLeftVal false = op.eval false op.andFixRightVal`. -/
theorem andFixLeft_eq_andFixRight_out {op : B2Op} (h : op.isAndType = true) :
    op.eval op.andFixLeftVal false = op.eval false op.andFixRightVal := by
  have h1 := B2Op.andFixLeft_spec h op.andFixRightVal
  have h2 := B2Op.andFixRight_spec h op.andFixLeftVal
  exact h1.symm.trans h2

/-- For an `AND`-type operation `op`, fixing the left input to the NON-blocking value
`!op.andFixLeftVal` yields a non-constant function of the right input. -/
theorem andNonFixLeft_not_const {op : B2Op} (h : op.isAndType = true) :
    op.eval (!op.andFixLeftVal) false ≠ op.eval (!op.andFixLeftVal) true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- For an `AND`-type operation `op`, fixing the right input to the NON-blocking value
`!op.andFixRightVal` yields a non-constant function of the left input. -/
theorem andNonFixRight_not_const {op : B2Op} (h : op.isAndType = true) :
    op.eval false (!op.andFixRightVal) ≠ op.eval true (!op.andFixRightVal) := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fixing the left input of an `AND`-type operation to `andFixLeftVal` produces a constant gate. -/
theorem fixLeft_andFixLeftVal_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixLeft op.andFixLeftVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fixing the right input of an `AND`-type operation to `andFixRightVal` produces a constant gate. -/
theorem fixRight_andFixRightVal_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixRight op.andFixRightVal).isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fixing the left input of an `AND`-type operation to `!andFixLeftVal` produces a non-constant
gate (hence a signed wire projection on the right input). -/
theorem fixLeft_nonFix_not_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixLeft (!op.andFixLeftVal)).isConst = false := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Fixing the right input of an `AND`-type operation to `!andFixRightVal` produces a non-constant
gate (hence a signed wire projection on the left input). -/
theorem fixRight_nonFix_not_isConst {op : B2Op} (h : op.isAndType = true) :
    (op.fixRight (!op.andFixRightVal)).isConst = false := by
  rcases op with ⟨a, b, c, d⟩
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The operation `a && !b` (`AND` with right input negated), in `U_2`. -/
def andNotRightOp : B2Op := ⟨false, false, true, false⟩

/-- The operation `!a && b` (`AND` with left input negated), in `U_2`. -/
def andNotLeftOp : B2Op := ⟨false, true, false, false⟩

/-- The operation `!a && !b` (`NOR`), in `U_2`. -/
def norOp : B2Op := ⟨true, false, false, false⟩

/-- Evaluation law for `andNotRightOp`. -/
@[simp] theorem eval_andNotRightOp (a b : Bool) :
    andNotRightOp.eval a b = (a && !b) := by
  cases a <;> cases b <;> rfl

/-- Evaluation law for `andNotLeftOp`. -/
@[simp] theorem eval_andNotLeftOp (a b : Bool) :
    andNotLeftOp.eval a b = (!a && b) := by
  cases a <;> cases b <;> rfl

/-- Evaluation law for `norOp`. -/
@[simp] theorem eval_norOp (a b : Bool) :
    norOp.eval a b = (!a && !b) := by
  cases a <;> cases b <;> rfl

/-- All standard `U_2` building-block operations belong to `U_2`. -/
theorem standard_u2_ops_isU2 :
    B2Op.andOp.isU2 = true ∧
    B2Op.orOp.isU2 = true ∧
    andNotRightOp.isU2 = true ∧
    andNotLeftOp.isU2 = true ∧
    norOp.isU2 = true := by
  decide

/-! ## Section 2: Bundled `U2Circuit n` Model and Exact `2`-Variable `XOR` Separation -/

/-- A well-formed Boolean DAG circuit over the unate dyadic basis `U_2` on `n` input variables,
bundling the underlying `B2Circuit`, input arity `varCount_eq`, topological `wellFormed`ness,
and `isU2` basis restriction. -/
structure U2Circuit (n : Nat) where
  -- Underlying `B_2` DAG circuit.
  circuit : B2Circuit
  -- Input arity matches `n`.
  varCount_eq : circuit.varCount = n
  -- Topological well-formedness.
  wellFormed : circuit.WellFormed
  -- Every gate uses an operation from `U_2 = B_2 \ {⊕, ≡}`.
  isU2 : circuit.IsU2

/-- Gate count (`|C|`) of a `U2Circuit n`. -/
def U2Circuit.size {n : Nat} (C : U2Circuit n) : Nat := C.circuit.size

/-- Evaluate a `U2Circuit n` on an input bit-string `z`. -/
def U2Circuit.eval {n : Nat} (C : U2Circuit n) (z : Word) : Bool := C.circuit.eval z

/-- A `U2Circuit n` computes Boolean function `f : Word → Bool` on all `n`-bit inputs. -/
def U2Circuit.Computes {n : Nat} (C : U2Circuit n) (f : Word → Bool) : Prop :=
  ∀ z : Word, z.length = n → C.eval z = f z

/-- Explicit `1`-gate `B_2` circuit computing `2`-variable `XOR` (`x₀ ⊕ x₁`). -/
def xor2B2Circuit : B2Circuit :=
  ⟨2, [⟨B2Op.xorOp, 0, 1⟩], .wire 2 false⟩

/-- `xor2B2Circuit` is well-formed, has size `1`, and computes `parity` on `2`-bit inputs. -/
theorem xor2B2Circuit_spec :
    xor2B2Circuit.WellFormed ∧ xor2B2Circuit.size = 1 ∧
    (∀ z : Word, z.length = 2 → xor2B2Circuit.eval z = parity z) := by
  refine ⟨?_, rfl, ?_⟩
  · apply B2Circuit.wellFormed_of_forall
    · decide
    · intro i hi
      have hi0 : i = 0 := by
        dsimp only [xor2B2Circuit] at hi; simp at hi; omega
      subst hi0; simp [xor2B2Circuit]
  · intro z hz
    rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
    all_goals simp at hz
    cases a <;> cases b <;> decide

/-- Explicit `3`-gate `U_2` circuit computing `2`-variable `XOR` (`(x₀ ∨ x₁) ∧ ¬(x₀ ∧ x₁)`). -/
def xor2U2Circuit : U2Circuit 2 where
  circuit := ⟨2, [⟨B2Op.andOp, 0, 1⟩, ⟨B2Op.orOp, 0, 1⟩, ⟨andNotRightOp, 3, 2⟩], .wire 4 false⟩
  varCount_eq := rfl
  wellFormed := by
    apply B2Circuit.wellFormed_of_forall
    · decide
    · intro i hi
      simp at hi
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl <;> simp
  isU2 := by
    intro g hg
    simp at hg
    rcases hg with rfl | rfl | rfl <;> decide

/-- `xor2U2Circuit` has size `3` and computes `parity` on all `2`-bit inputs. -/
theorem xor2U2Circuit_spec :
    xor2U2Circuit.size = 3 ∧ xor2U2Circuit.Computes parity := by
  refine ⟨rfl, ?_⟩
  intro z hz
  rcases z with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  all_goals simp at hz
  cases a <;> cases b <;> decide

/-- Every `U_2` circuit computing `2`-variable `XOR` (`parity` on `2` bits) has size at least `3`
(so `⊕ ∉ U_2` cannot be computed in `1` or `2` `U_2` gates, separating `U_2` from `B_2` at `n = 2`). -/
theorem xor_not_computable_in_le_two_u2_gates (C : U2Circuit 2)
    (hcomp : C.Computes parity) : 3 ≤ C.size := by
  have h := u2_parity_three_n_bound 2 C.circuit C.wellFormed C.isU2 ⟨C.wellFormed, C.varCount_eq, hcomp⟩
  simpa [U2Circuit.size] using h

/-- Exact `2`-variable `XOR` complexity separation: `B_2` needs `1` gate while `U_2` needs `3`. -/
theorem xor2_u2_vs_b2_separation :
    (∃ C : B2Circuit, C.WellFormed ∧ C.varCount = 2 ∧ C.size = 1 ∧
      ∀ z, z.length = 2 → C.eval z = parity z) ∧
    (∃ C : U2Circuit 2, C.size = 3 ∧ C.Computes parity) ∧
    (∀ C : U2Circuit 2, C.Computes parity → 3 ≤ C.size) :=
  ⟨⟨xor2B2Circuit, xor2B2Circuit_spec.1, rfl, xor2B2Circuit_spec.2.1, xor2B2Circuit_spec.2.2⟩,
   ⟨xor2U2Circuit, xor2U2Circuit_spec⟩,
   xor_not_computable_in_le_two_u2_gates⟩

/-! ## Section 3: Symmetric Functions, `MOD_3^r`, `Q_{2,3}`, and Zwick's Spectrum Class -/

/-- A symmetric Boolean function with spectrum `s : Nat → Bool`: depends only on `bitSum z`. -/
def symFn (s : Nat → Bool) (z : Word) : Bool :=
  s (bitSum z)

/-- The `MOD_3^r` symmetric Boolean function (`bitSum z % 3 = r`). -/
def mod3Fn (r : Nat) (z : Word) : Bool :=
  mod3Target r z

/-- `mod3Fn r` is the symmetric function with spectrum `fun k => decide (k % 3 = r)`. -/
theorem mod3Fn_eq_symFn (r : Nat) (z : Word) :
    mod3Fn r z = symFn (fun k => decide (k % 3 = r)) z := rfl

/-- Shift a spectrum `s` by `1` (corresponding to restricting a variable to `true`). -/
def shiftSpectrum (s : Nat → Bool) : Nat → Bool :=
  fun k => s (k + 1)

/-- Single-variable restriction of `symFn s` at `x_i = b`: fixing `x_i = false` preserves `s`,
while fixing `x_i = true` shifts `s` by `1`. -/
theorem symFn_insertBit (s : Nat → Bool) (z' : Word) (i : Nat) (b : Bool)
    (hi : i ≤ z'.length) :
    symFn s (insertBit z' i b) =
      if b then symFn (shiftSpectrum s) z' else symFn s z' := by
  dsimp only [symFn, shiftSpectrum]
  rw [bitSum_insertBit z' i b hi]
  cases b
  · simp
  · simp only [↓reduceIte]; congr 1; omega

/-- Single-variable restriction of `mod3Fn r` at `x_i = b` yields `mod3Fn r'` with
`r' = if b then (r + 2) % 3 else r` (for `r < 3`). -/
theorem mod3Fn_insertBit {r : Nat} (hr : r < 3) (z' : Word) (i : Nat) (b : Bool)
    (hi : i ≤ z'.length) :
    mod3Fn r (insertBit z' i b) = mod3Fn (if b then (r + 2) % 3 else r) z' := by
  dsimp only [mod3Fn, mod3Target]
  rw [bitSum_insertBit z' i b hi]
  cases b
  · simp
  · simp only [↓reduceIte]
    have hiff : (1 + bitSum z') % 3 = r ↔ bitSum z' % 3 = (r + 2) % 3 := by omega
    exact decide_eq_decide.mpr hiff

/-- Construct a `Word` of length `n` with Hamming weight `k` (for `k ≤ n`): `k` `true`s followed
by `n - k` `false`s. -/
def weightWord (n k : Nat) : Word :=
  List.replicate k true ++ List.replicate (n - k) false

/-- Length of `weightWord n k` for `k ≤ n`. -/
theorem weightWord_length {n k : Nat} (hk : k ≤ n) :
    (weightWord n k).length = n := by
  dsimp only [weightWord]
  rw [List.length_append, List.length_replicate, List.length_replicate]
  omega

/-- `bitSum` of `List.replicate k true` equals `k`. -/
theorem bitSum_replicate_true (k : Nat) : bitSum (List.replicate k true) = k := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, bitSum, ih]
      simp; omega

/-- `bitSum` of `List.replicate k false` equals `0`. -/
theorem bitSum_replicate_false (k : Nat) : bitSum (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, bitSum, ih]
      rfl

/-- `bitSum` distributes over list append. -/
theorem bitSum_append (xs ys : Word) : bitSum (xs ++ ys) = bitSum xs + bitSum ys := by
  induction xs with
  | nil => simp [bitSum]
  | cons a rest ih =>
      simp only [List.cons_append, bitSum, ih]
      cases a <;> omega

/-- `bitSum` of `weightWord n k` equals `k` (for `k ≤ n`). -/
theorem bitSum_weightWord {n k : Nat} (hk : k ≤ n) :
    bitSum (weightWord n k) = k := by
  have _ := hk
  dsimp only [weightWord]
  rw [bitSum_append, bitSum_replicate_true, bitSum_replicate_false, Nat.add_zero]

/-- Two-variable restriction of `f` at distinct coordinates `i < j < n` to `(a, b)`. -/
def restrict2 (f : Word → Bool) (i j : Nat) (a b : Bool) (z'' : Word) : Bool :=
  f (insertBit (insertBit z'' i a) j b)

/-- Membership in Schnorr–Blum–Zwick's class `Q_{2,3}^n`: for every pair of distinct input
coordinates `i < j < n`, there exist three settings `(a₁, b₁), (a₂, b₂), (a₃, b₃) ∈ {0,1}²`
whose restricted subfunctions on `n - 2` variables are pairwise distinct. -/
def InQ23 (n : Nat) (f : Word → Bool) : Prop :=
  ∀ i j : Nat, i < j → j < n →
    ∃ p₁ p₂ p₃ : Bool × Bool,
      (∃ z, z.length = n - 2 ∧ restrict2 f i j p₁.1 p₁.2 z ≠ restrict2 f i j p₂.1 p₂.2 z) ∧
      (∃ z, z.length = n - 2 ∧ restrict2 f i j p₁.1 p₁.2 z ≠ restrict2 f i j p₃.1 p₃.2 z) ∧
      (∃ z, z.length = n - 2 ∧ restrict2 f i j p₂.1 p₂.2 z ≠ restrict2 f i j p₃.1 p₃.2 z)

/-- Zwick's (`1991`) admissible spectrum predicate on `[0 .. n]`:
the spectrum `s(0), s(1), ..., s(n)` contains NO length-`3` constant run (`000` or `111`) and NO
length-`4` period-`2` subword (`0101`, `1010`, `0000`, `1111`). -/
def ZwickSpectrum (n : Nat) (s : Nat → Bool) : Prop :=
  (∀ k : Nat, k + 2 ≤ n → ¬ (s k = s (k + 1) ∧ s (k + 1) = s (k + 2))) ∧
  (∀ k : Nat, k + 3 ≤ n → ¬ (s k = s (k + 2) ∧ s (k + 1) = s (k + 3)))

/-- `ZwickSpectrum` is preserved when fixing a variable to `false` (dropping `n` to `n - 1`). -/
theorem zwickSpectrum_restrict_false {n : Nat} {s : Nat → Bool}
    (hz : ZwickSpectrum n s) : ZwickSpectrum (n - 1) s :=
  ⟨fun k hk => hz.1 k (by omega), fun k hk => hz.2 k (by omega)⟩

/-- `ZwickSpectrum` is preserved when fixing a variable to `true` (shifting `s` by `1` and dropping
`n` to `n - 1`). -/
theorem zwickSpectrum_restrict_true {n : Nat} {s : Nat → Bool}
    (hz : ZwickSpectrum n s) : ZwickSpectrum (n - 1) (shiftSpectrum s) :=
  ⟨fun k hk => hz.1 (k + 1) (by omega), fun k hk => hz.2 (k + 1) (by omega)⟩

/-- Every `MOD_3^r` spectrum (`r < 3`) satisfies `ZwickSpectrum n` for ALL `n : Nat`. -/
theorem mod3_zwickSpectrum (n r : Nat) (hr : r < 3) :
    ZwickSpectrum n (fun k => decide (k % 3 = r)) := by
  constructor
  · intro k _ ⟨h1, h2⟩
    have h1' : (k % 3 = r) ↔ ((k + 1) % 3 = r) := decide_eq_decide.mp h1
    have h2' : ((k + 1) % 3 = r) ↔ ((k + 2) % 3 = r) := decide_eq_decide.mp h2
    omega
  · intro k _ ⟨h1, h2⟩
    have h1' : (k % 3 = r) ↔ ((k + 2) % 3 = r) := decide_eq_decide.mp h1
    have h2' : ((k + 1) % 3 = r) ↔ ((k + 3) % 3 = r) := decide_eq_decide.mp h2
    omega

/-- The second-bit-of-Hamming-weight symmetric function (`(bitSum z / 2) % 2 = 0`, spectrum
`11001100...`) satisfies `ZwickSpectrum n` for ALL `n : Nat`. -/
theorem bit1Sum_zwickSpectrum (n : Nat) :
    ZwickSpectrum n (fun k => decide ((k / 2) % 2 = 0)) := by
  constructor
  · intro k _ ⟨h1, h2⟩
    have h1' : ((k / 2) % 2 = 0) ↔ (((k + 1) / 2) % 2 = 0) := decide_eq_decide.mp h1
    have h2' : (((k + 1) / 2) % 2 = 0) ↔ (((k + 2) / 2) % 2 = 0) := decide_eq_decide.mp h2
    omega
  · intro k _ ⟨h1, h2⟩
    have h1' : ((k / 2) % 2 = 0) ↔ (((k + 2) / 2) % 2 = 0) := decide_eq_decide.mp h1
    have h2' : (((k + 1) / 2) % 2 = 0) ↔ (((k + 3) / 2) % 2 = 0) := decide_eq_decide.mp h2
    omega

/-- Any `ZwickSpectrum n s` with `n ≥ 2` is non-constant on `[0 .. n]`, so there exists `k < n`
with `s k ≠ s (k + 1)`. -/
theorem zwickSpectrum_exists_flip {n : Nat} {s : Nat → Bool}
    (hn : 2 ≤ n) (hz : ZwickSpectrum n s) :
    ∃ k : Nat, k < n ∧ s k ≠ s (k + 1) := by
  by_cases h01 : s 0 = s 1
  · refine ⟨1, by omega, fun h12 => hz.1 0 (by omega) ⟨h01, h12⟩⟩
  · exact ⟨0, by omega, h01⟩

/-- Every `ZwickSpectrum n s` symmetric function with `n ≥ 2` depends on EVERY input coordinate
`v < n`. -/
theorem zwickSpectrum_depends_on_var {n : Nat} {s : Nat → Bool}
    (hn : 2 ≤ n) (hz : ZwickSpectrum n s) {v : Nat} (hv : v < n) :
    ∃ z' : Word, z'.length = n - 1 ∧
      symFn s (insertBit z' v false) ≠ symFn s (insertBit z' v true) := by
  obtain ⟨k, hk, hflip⟩ := zwickSpectrum_exists_flip hn hz
  refine ⟨weightWord (n - 1) k, weightWord_length (by omega), ?_⟩
  have hv_le : v ≤ (weightWord (n - 1) k).length := by
    rw [weightWord_length (by omega)]; omega
  rw [symFn_insertBit s _ v false hv_le, symFn_insertBit s _ v true hv_le]
  simp only [Bool.false_eq_true, ↓reduceIte, symFn, shiftSpectrum]
  rw [bitSum_weightWord (by omega)]
  exact hflip

/-- Exact length of `insertBit xs i b` whenever `i ≤ xs.length`. -/
theorem insertBit_length_le {xs : Word} {i : Nat} (b : Bool) (hi : i ≤ xs.length) :
    (insertBit xs i b).length = xs.length + 1 := by
  dsimp only [insertBit]
  simp only [List.length_append, List.length_take, List.length_singleton, List.length_drop]
  omega

/-- Lookup at the inserted coordinate `i` of `insertBit xs i b` returns `b`. -/
theorem lookup_insertBit_self {xs : Word} {i : Nat} (b : Bool) (hi : i ≤ xs.length) :
    OracleCircuit.lookup (insertBit xs i b) i = b := by
  dsimp only [insertBit]
  have htk : (xs.take i).length = i := by rw [List.length_take]; omega
  have htk1 : (xs.take i ++ [b]).length = i + 1 := by
    rw [List.length_append, List.length_singleton, htk]
  have hlen : (xs.take i ++ [b] ++ xs.drop i).length = xs.length + 1 := by
    rw [List.length_append, htk1, List.length_drop]; omega
  rw [lookup_eq_getElem (by omega)]
  rw [List.getElem_append_left (by omega)]
  rw [List.getElem_append_right (by omega)]
  simp [htk]

/-- Lookup at any coordinate `k ≠ i` of `insertBit xs i b` reads `xs` at the shifted index. -/
theorem lookup_insertBit_other {xs : Word} {i k : Nat} (b : Bool)
    (hi : i ≤ xs.length) (hk : k < xs.length + 1) (hne : k ≠ i) :
    OracleCircuit.lookup (insertBit xs i b) k =
      OracleCircuit.lookup xs (if k < i then k else k - 1) := by
  dsimp only [insertBit]
  have htk : (xs.take i).length = i := by rw [List.length_take]; omega
  have htk1 : (xs.take i ++ [b]).length = i + 1 := by
    rw [List.length_append, List.length_singleton, htk]
  have hlen : (xs.take i ++ [b] ++ xs.drop i).length = xs.length + 1 := by
    rw [List.length_append, htk1, List.length_drop]; omega
  rw [lookup_eq_getElem (by omega)]
  by_cases hlt : k < i
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
      List.getElem_take, lookup_eq_getElem (by omega)]
  · simp only [hlt, ↓reduceIte]
    rw [List.getElem_append_right (by omega), List.getElem_drop,
      lookup_eq_getElem (by omega)]
    congr 1; omega

/-- Every `ZwickSpectrum n s` symmetric function with `n ≥ 3` belongs to `Q_{2,3}^n`: for any
distinct coordinates `i < j < n`, the three settings `(false, false)`, `(false, true)`, and
`(true, true)` yield pairwise distinct subfunctions on `n - 2` variables. -/
theorem zwickSpectrum_inQ23 {n : Nat} {s : Nat → Bool}
    (hn : 3 ≤ n) (hz : ZwickSpectrum n s) :
    InQ23 n (symFn s) := by
  intro i j hij hjn
  have hin2 : i ≤ n - 2 := by omega
  refine ⟨(false, false), (false, true), (true, true), ?_, ?_, ?_⟩
  · -- (0,0) vs (0,1): s k ≠ s (k + 1) for some k ≤ n - 2
    obtain ⟨k, hk, hflip⟩ := zwickSpectrum_exists_flip (n := n - 1) (by omega)
      (zwickSpectrum_restrict_false hz)
    refine ⟨weightWord (n - 2) k, weightWord_length (by omega), ?_⟩
    dsimp only [restrict2]
    have hlen : (weightWord (n - 2) k).length = n - 2 := weightWord_length (by omega)
    have hi_le : i ≤ (weightWord (n - 2) k).length := by omega
    have hj_le : j ≤ (insertBit (weightWord (n - 2) k) i false).length := by
      rw [insertBit_length_le false hi_le]; omega
    rw [symFn_insertBit s _ j false hj_le, symFn_insertBit s _ j true hj_le]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [symFn_insertBit s _ i false hi_le, symFn_insertBit (shiftSpectrum s) _ i false hi_le]
    simp only [Bool.false_eq_true, ↓reduceIte, symFn, shiftSpectrum]
    rw [bitSum_weightWord (by omega)]
    exact hflip
  · -- (0,0) vs (1,1): s k ≠ s (k + 2) for some k ≤ n - 2 (since ¬(s 0 = s 2 ∧ s 1 = s 3))
    have hex : ∃ k : Nat, k ≤ n - 2 ∧ s k ≠ s (k + 2) := by
      by_cases h02 : s 0 = s 2
      · exact ⟨1, by omega, fun h13 => hz.2 0 (by omega) ⟨h02, h13⟩⟩
      · exact ⟨0, by omega, h02⟩
    obtain ⟨k, hk, hflip⟩ := hex
    refine ⟨weightWord (n - 2) k, weightWord_length (by omega), ?_⟩
    dsimp only [restrict2]
    have hlen : (weightWord (n - 2) k).length = n - 2 := weightWord_length (by omega)
    have hi_le : i ≤ (weightWord (n - 2) k).length := by omega
    have hj_le0 : j ≤ (insertBit (weightWord (n - 2) k) i false).length := by
      rw [insertBit_length_le false hi_le]; omega
    have hj_le1 : j ≤ (insertBit (weightWord (n - 2) k) i true).length := by
      rw [insertBit_length_le true hi_le]; omega
    rw [symFn_insertBit s _ j false hj_le0, symFn_insertBit s _ j true hj_le1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [symFn_insertBit s _ i false hi_le, symFn_insertBit (shiftSpectrum s) _ i true hi_le]
    simp only [Bool.false_eq_true, ↓reduceIte, symFn, shiftSpectrum]
    rw [bitSum_weightWord (by omega)]
    exact hflip
  · -- (0,1) vs (1,1): s (k + 1) ≠ s (k + 2) for some k ≤ n - 2
    obtain ⟨k, hk, hflip⟩ := zwickSpectrum_exists_flip (n := n - 1) (by omega)
      (zwickSpectrum_restrict_true hz)
    refine ⟨weightWord (n - 2) k, weightWord_length (by omega), ?_⟩
    dsimp only [restrict2]
    have hlen : (weightWord (n - 2) k).length = n - 2 := weightWord_length (by omega)
    have hi_le : i ≤ (weightWord (n - 2) k).length := by omega
    have hj_le0 : j ≤ (insertBit (weightWord (n - 2) k) i false).length := by
      rw [insertBit_length_le false hi_le]; omega
    have hj_le1 : j ≤ (insertBit (weightWord (n - 2) k) i true).length := by
      rw [insertBit_length_le true hi_le]; omega
    rw [symFn_insertBit s _ j true hj_le0, symFn_insertBit s _ j true hj_le1]
    simp only [↓reduceIte]
    rw [symFn_insertBit (shiftSpectrum s) _ i false hi_le,
      symFn_insertBit (shiftSpectrum s) _ i true hi_le]
    simp only [Bool.false_eq_true, ↓reduceIte, symFn, shiftSpectrum]
    rw [bitSum_weightWord (by omega)]
    exact hflip

/-- Corollary: `mod3Fn r` belongs to `Q_{2,3}^n` for every `n ≥ 3` and `r < 3`. -/
theorem mod3Fn_inQ23 {n r : Nat} (hn : 3 ≤ n) (hr : r < 3) :
    InQ23 n (mod3Fn r) :=
  zwickSpectrum_inQ23 hn (mod3_zwickSpectrum n r hr)

/-! ## Section 4: Gate-Elimination Primitives & Zwick Potential -/

/-- Sum of all input wire indices across gates in `C`: tie-breaking measure ensuring top-gate
triangle rewrites strictly decrease the tuple `(zwickPotential C, C.size, wireSum C)`. -/
def wireSum (C : B2Circuit) : Nat :=
  (C.gates.map fun g => g.lhs + g.rhs).sum

/-- Indicator (`0` or `1`) of whether `C` has at least one input variable `v < C.varCount`
with `gateRefCount C v ≤ 1`. -/
def hasOneVar (C : B2Circuit) : Nat :=
  if (List.range C.varCount).any (fun v => decide (gateRefCount C v ≤ 1)) then 1 else 0

/-- `hasOneVar C ≤ 1` always. -/
theorem hasOneVar_le_one (C : B2Circuit) : hasOneVar C ≤ 1 := by
  dsimp only [hasOneVar]
  split_ifs <;> omega

/-- `hasOneVar C = 1` iff there exists an input variable `v < C.varCount` with
`gateRefCount C v ≤ 1`. -/
theorem hasOneVar_eq_one_iff (C : B2Circuit) :
    hasOneVar C = 1 ↔ ∃ v < C.varCount, gateRefCount C v ≤ 1 := by
  dsimp only [hasOneVar]
  constructor
  · intro h
    cases hany : (List.range C.varCount).any (fun v => decide (gateRefCount C v ≤ 1)) with
    | true =>
        obtain ⟨v, hv_mem, hv_p⟩ := List.any_eq_true.mp hany
        exact ⟨v, List.mem_range.mp hv_mem, of_decide_eq_true hv_p⟩
    | false =>
        rw [hany] at h; simp at h
  · rintro ⟨v, hv, hle⟩
    have hany : (List.range C.varCount).any (fun u => decide (gateRefCount C u ≤ 1)) = true :=
      List.any_eq_true.mpr ⟨v, List.mem_range.mpr hv, decide_eq_true hle⟩
    simp [hany]

/-- `hasOneVar C = 0` iff every input variable `v < C.varCount` has `gateRefCount C v ≥ 2`. -/
theorem hasOneVar_eq_zero_iff (C : B2Circuit) :
    hasOneVar C = 0 ↔ ∀ v < C.varCount, 2 ≤ gateRefCount C v := by
  dsimp only [hasOneVar]
  constructor
  · intro h v hv
    cases hany : (List.range C.varCount).any (fun u => decide (gateRefCount C u ≤ 1)) with
    | true =>
        rw [hany] at h; simp at h
    | false =>
        by_contra hlt
        have hle : gateRefCount C v ≤ 1 := by omega
        have htrue : (List.range C.varCount).any (fun u => decide (gateRefCount C u ≤ 1)) = true :=
          List.any_eq_true.mpr ⟨v, List.mem_range.mpr hv, decide_eq_true hle⟩
        rw [hany] at htrue; cases htrue
  · intro hall
    have hnot : (List.range C.varCount).any (fun u => decide (gateRefCount C u ≤ 1)) = false := by
      apply List.any_eq_false.mpr
      intro v hv hdec
      have h2 := hall v (List.mem_range.mp hv)
      have h1 := of_decide_eq_true hdec
      omega
    simp [hnot]

/-- Zwick's amortized gate-elimination potential: `Φ(C) = |C| - hasOneVar(C)`.
Always satisfies `Φ(C) ≤ |C|` and `|C| ≤ Φ(C) + 1`. -/
def zwickPotential (C : B2Circuit) : Nat :=
  C.size - hasOneVar C

/-- `zwickPotential C ≤ C.size` always. -/
theorem zwickPotential_le_size (C : B2Circuit) : zwickPotential C ≤ C.size :=
  Nat.sub_le _ _

/-- `C.size ≤ zwickPotential C + 1` always. -/
theorem size_le_zwickPotential_add_one (C : B2Circuit) : C.size ≤ zwickPotential C + 1 := by
  dsimp only [zwickPotential]
  have h := hasOneVar_le_one C
  omega

/-- Strict size decrease implies `zwickPotential` never increases (since `hasOneVar ∈ {0, 1}`). -/
theorem zwickPotential_le_of_size_lt {C₁ C₂ : B2Circuit} (hlt : C₁.size < C₂.size) :
    zwickPotential C₁ ≤ zwickPotential C₂ := by
  dsimp only [zwickPotential]
  have h1 := hasOneVar_le_one C₁
  have h2 := hasOneVar_le_one C₂
  omega

/-- Single-variable restriction of a `U2Circuit (n + 2)` yields a simplified `U2Circuit (n + 1)`
computing the restricted function. -/
def U2Circuit.restrictAndSimplify {n : Nat} (C : U2Circuit (n + 2))
    (i : Nat) (hi : i < n + 2) (b : Bool) : U2Circuit (n + 1) where
  circuit := (C.circuit.restrictVar i b).simplify
  varCount_eq := by
    rw [B2Circuit.simplify_varCount]
    have h2 : 2 ≤ C.circuit.varCount := by rw [C.varCount_eq]; omega
    have hvc : (C.circuit.restrictVar i b).varCount = C.circuit.varCount - 1 := by
      dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
      have hne : ¬ (C.circuit.varCount ≤ 1) := by omega
      simp [hne]
    rw [hvc, C.varCount_eq]; omega
  wellFormed :=
    B2Circuit.simplify_wellFormed
      (C.circuit.restrictVar_wellFormed C.wellFormed (C.varCount_eq.symm ▸ hi) b)
  isU2 :=
    B2Circuit.simplify_isU2
      (C.circuit.restrictVar_everyNonDeg_isU2
        (C.circuit.isU2_implies_everyNonDeg C.isU2) i b)

/-- Evaluation of `U2Circuit.restrictAndSimplify` agrees with inserting `b` at coordinate `i`. -/
theorem U2Circuit.restrictAndSimplify_eval {n : Nat} (C : U2Circuit (n + 2))
    (i : Nat) (hi : i < n + 2) (b : Bool) (z' : Word) (hz' : z'.length = n + 1) :
    (C.restrictAndSimplify i hi b).eval z' = C.eval (insertBit z' i b) := by
  dsimp only [U2Circuit.eval, U2Circuit.restrictAndSimplify]
  have hwf1 := C.circuit.restrictVar_wellFormed C.wellFormed (C.varCount_eq.symm ▸ hi) b
  have hvc1 : (C.circuit.restrictVar i b).varCount = n + 1 := by
    dsimp only [B2Circuit.restrictVar, B2Circuit.dropVar, B2Circuit.restrictVarKeep]
    simp [C.varCount_eq]
  rw [B2Circuit.simplify_eval hwf1 (by rw [hvc1]; exact hz')]
  exact C.circuit.restrictVar_eval C.wellFormed (C.varCount_eq.symm ▸ hi) b
    (by rw [C.varCount_eq]; exact hz')

/-- Size drop of `restrictAndSimplify`: eliminates at least `gateRefCount C.circuit i` gates. -/
theorem U2Circuit.restrictAndSimplify_size_le {n : Nat} (C : U2Circuit (n + 2))
    (i : Nat) (hi : i < n + 2) (b : Bool) :
    (C.restrictAndSimplify i hi b).size + gateRefCount C.circuit i ≤ C.size := by
  dsimp only [U2Circuit.size, U2Circuit.restrictAndSimplify]
  have h1 := (C.circuit.restrictVar i b).simplify_size_le_nonDegenerate
  have h2 := C.circuit.restrictVar_nonDegenerateCount_le (C.varCount_eq.symm ▸ hi)
    (by rw [C.varCount_eq]; omega) b
  omega

/-! ## Section 5: Warm-Up `U_2` Lower Bounds (`3n - 3` for `PARITY` and `2n - 3` for `ZwickSpectrum`) -/

/-- Warm-up `U_2` `3n - 3` lower bound for `PARITY_n` (re-packaged for `U2Circuit n` from
`NearMaxCircuitAndLinearBounds.u2_parity_three_n_bound`). -/
theorem u2_parity_warmup_three_n_bound (n : Nat) (C : U2Circuit n)
    (hcomp : C.Computes parity) :
    3 * n - 3 ≤ C.size := by
  have h := u2_parity_three_n_bound n C.circuit C.wellFormed C.isU2
    ⟨C.wellFormed, C.varCount_eq, hcomp⟩
  simpa [U2Circuit.size] using h

/-- For any `n ≥ 2` and `ZwickSpectrum n s`, a `U_2` circuit computing `symFn s` has at least one
gate (cannot be a constant or single input wire). -/
theorem zwickSpectrum_u2_size_pos {n : Nat} {s : Nat → Bool}
    (hn : 2 ≤ n) (hz : ZwickSpectrum n s) (C : U2Circuit n)
    (hcomp : C.Computes (symFn s)) :
    1 ≤ C.size := by
  by_contra h0
  have hnil : C.circuit.gates = [] :=
    List.eq_nil_of_length_eq_zero (by dsimp only [U2Circuit.size, B2Circuit.size] at h0; omega)
  have hco := C.wellFormed.1
  rw [hnil, List.length_nil, C.varCount_eq, Nat.add_zero] at hco
  cases ho : C.circuit.out with
  | const b =>
      obtain ⟨k, hk, hflip⟩ := zwickSpectrum_exists_flip hn hz
      have e1 := hcomp (weightWord n k) (weightWord_length (by omega))
      have e2 := hcomp (weightWord n (k + 1)) (weightWord_length (by omega))
      have hev : ∀ w, C.eval w = b := fun w => by
        dsimp only [U2Circuit.eval, B2Circuit.eval]; rw [ho]; rfl
      rw [hev, symFn, bitSum_weightWord (by omega)] at e1
      rw [hev, symFn, bitSum_weightWord (by omega)] at e2
      exact hflip (e1.symm.trans e2)
  | wire w neg =>
      rw [ho] at hco
      have hw : w < n := of_decide_eq_true hco
      -- Pick another coordinate v ≠ w (< n) and flip v while holding w = false
      let v := if w = 0 then 1 else 0
      have hv : v < n := by dsimp only [v]; split_ifs <;> omega
      have hvw : v ≠ w := by dsimp only [v]; split_ifs <;> omega
      obtain ⟨z', hz', hne⟩ := zwickSpectrum_depends_on_var hn hz hv
      have hlookup_eq : ∀ b : Bool,
          OracleCircuit.lookup (insertBit z' v b) w =
            OracleCircuit.lookup (insertBit z' v false) w := by
        intro b
        rw [lookup_insertBit_other b (by omega) (by omega) hvw.symm,
          lookup_insertBit_other false (by omega) (by omega) hvw.symm]
      have hev_eq : C.eval (insertBit z' v false) = C.eval (insertBit z' v true) := by
        have hev_w : ∀ b : Bool,
            C.eval (insertBit z' v b) = xor (OracleCircuit.lookup (insertBit z' v b) w) neg := by
          intro b
          dsimp only [U2Circuit.eval, B2Circuit.eval]
          rw [ho, hnil]; dsimp only [evalB2Gates, B2Out.eval]
          rw [padInput_eq_self (by rw [C.varCount_eq]; exact insertBit_length hz' hv)]
        rw [hev_w false, hev_w true, hlookup_eq true]
      have hf := hcomp (insertBit z' v false) (insertBit_length hz' hv)
      have ht := hcomp (insertBit z' v true) (insertBit_length hz' hv)
      exact hne (hf.symm.trans (hev_eq.trans ht))

/-- Helper: in any `ZwickSpectrum n s` circuit with `n ≥ 3`, if `C.circuit` is reduced and
`0 < C.circuit.gates.length`, then both inputs of gate `0` have `gateRefCount ≥ 2`. -/
theorem topGate_inputs_fanout_ge_two {n : Nat} {s : Nat → Bool}
    (hn : 3 ≤ n) (hz : ZwickSpectrum n s) (C : B2Circuit)
    (hwf : C.WellFormed) (hvc : C.varCount = n) (hred : C.Reduced) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = n → C.eval z = symFn s z)
    (hne : 0 < C.gates.length) :
    2 ≤ gateRefCount C (C.gates[0]'hne).lhs ∧
    2 ≤ gateRefCount C (C.gates[0]'hne).rhs := by
  let g₀ := C.gates[0]'hne
  have hg₀_wf := hwf.2 ⟨0, hne⟩
  have hlN : g₀.lhs < n := hvc ▸ hg₀_wf.1
  have hrN : g₀.rhs < n := hvc ▸ hg₀_wf.2
  have hnd₀ : g₀.op.isDegenerate = false := (hred 0 hne).1
  have hne_lr : g₀.lhs ≠ g₀.rhs := (hred 0 hne).2.1
  have hand₀ := b2Op_isAndType_of_isU2_not_deg (hu g₀ (List.getElem_mem hne)) hnd₀
  -- First show C.out cannot read any input variable v < n
  have hno_out : ∀ v < n, ∀ neg, C.out ≠ .wire v neg := by
    intro v hv neg ho
    -- Fix v := false; remaining n-1 >= 2 variables still have ZwickSpectrum (n-1) s!
    obtain ⟨k, hk, hflip⟩ := zwickSpectrum_exists_flip (n := n - 1) (by omega)
      (zwickSpectrum_restrict_false hz)
    let z₀ := insertBit (weightWord (n - 1) k) v false
    let z₁ := insertBit (weightWord (n - 1) (k + 1)) v false
    have hlen0 : (weightWord (n - 1) k).length = n - 1 := weightWord_length (by omega)
    have hlen1 : (weightWord (n - 1) (k + 1)).length = n - 1 := weightWord_length (by omega)
    have hz0 : z₀.length = n := insertBit_length hlen0 hv
    have hz1 : z₁.length = n := insertBit_length hlen1 hv
    have hlu : ∀ z' (hz' : z'.length = n - 1),
        OracleCircuit.lookup (insertBit z' v false) v = false := fun z' hz' =>
      lookup_insertBit_self false (by omega)
    have hev : ∀ z (hzlen : z.length = n), OracleCircuit.lookup z v = false →
        C.eval z = xor false neg := fun z hzlen hlv => by
      dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
      rw [evalB2Gates_prefix C.gates (padInput C.varCount z) (by rw [padInput_length, hvc]; exact hv),
        padInput_eq_self (hvc ▸ hzlen), hlv]
    have e0 := (hev z₀ hz0 (hlu _ hlen0)).symm.trans (hcomp z₀ hz0)
    have e1 := (hev z₁ hz1 (hlu _ hlen1)).symm.trans (hcomp z₁ hz1)
    dsimp only [z₀, z₁] at e0 e1
    rw [symFn_insertBit s _ v false (by omega)] at e0 e1
    simp only [Bool.false_eq_true, ↓reduceIte, symFn] at e0 e1
    rw [bitSum_weightWord (by omega)] at e0
    rw [bitSum_weightWord (by omega)] at e1
    exact hflip (e0.symm.trans e1)
  -- Show any pin v ∈ {g₀.lhs, g₀.rhs} has gateRefCount ≥ 2
  have hfan2 : ∀ v < n, (v = g₀.lhs ∨ v = g₀.rhs) → 2 ≤ gateRefCount C v := by
    intro v hv hvg
    by_contra hlt2
    have hle1 : gateRefCount C v ≤ 1 := by omega
    have hreads0 : (C.gates[0]'hne).lhs = v ∨ (C.gates[0]'hne).rhs = v := by
      rcases hvg with h | h <;> [exact Or.inl h.symm; exact Or.inr h.symm]
    -- Every gate j > 0 cannot read v
    have huniq : ∀ j (hj : j < C.gates.length), j ≠ 0 →
        (C.gates[j]'hj).lhs ≠ v ∧ (C.gates[j]'hj).rhs ≠ v := by
      intro j hj hj0
      by_contra hread
      have hread' : (C.gates[j]'hj).lhs = v ∨ (C.gates[j]'hj).rhs = v := by
        by_cases hl : (C.gates[j]'hj).lhs = v
        · exact Or.inl hl
        · right; by_contra hr; exact hread ⟨hl, hr⟩
      -- Both 0 and j are distinct indices in C.gates matching the filter -> count ≥ 2
      have hsp : C.gates = C.gates[0]'hne :: C.gates.drop 1 := by
        have h1 := List.drop_eq_getElem_cons hne; simpa using h1
      have hmem_drop : C.gates[j]'hj ∈ C.gates.drop 1 := by
        have hj1 : j - 1 < (C.gates.drop 1).length := by rw [List.length_drop]; omega
        let ds := C.gates.drop 1
        have heq : ds[j - 1]'hj1 = C.gates[j]'hj := by
          dsimp only [ds]
          rw [List.getElem_drop]
          congr 1; omega
        rw [← heq]; exact List.getElem_mem hj1
      have hcnt : 2 ≤ gateRefCount C v := by
        dsimp only [gateRefCount]
        rw [hsp, List.filter_cons]
        simp only [decide_eq_true hreads0, ↓reduceIte, List.length_cons]
        have hpos : 0 < ((C.gates.drop 1).filter fun g => decide (g.lhs = v ∨ g.rhs = v)).length :=
          List.length_pos_iff_exists_mem.mpr
            ⟨C.gates[j]'hj, List.mem_filter.mpr ⟨hmem_drop, decide_eq_true hread'⟩⟩
        omega
      omega
    -- Fix the other pin w to its blocking value bw; then C becomes independent of v!
    let w := if v = g₀.lhs then g₀.rhs else g₀.lhs
    have hwv : w ≠ v := by
      dsimp only [w]; split_ifs with hvl
      · rw [hvl]; exact hne_lr.symm
      · exact fun h => hvl h.symm
    have hwN : w < n := by dsimp only [w]; split_ifs <;> [exact hrN; exact hlN]
    let bw := if v = g₀.lhs then g₀.op.andFixRightVal else g₀.op.andFixLeftVal
    -- Choose z_base on the remaining n - 2 variables so flipping v changes symFn s!
    let s' := if bw then shiftSpectrum s else s
    have hz' : ZwickSpectrum (n - 1) s' := by
      dsimp only [s']; split_ifs
      · exact zwickSpectrum_restrict_true hz
      · exact zwickSpectrum_restrict_false hz
    let v' := if v < w then v else v - 1
    have hv' : v' < n - 1 := by dsimp only [v']; split_ifs <;> omega
    obtain ⟨z'', hz'', hflip⟩ := zwickSpectrum_depends_on_var (n := n - 1) (by omega) hz' hv'
    let z₀ := insertBit (insertBit z'' v' false) w bw
    let z₁ := insertBit (insertBit z'' v' true) w bw
    have hlen_f : (insertBit z'' v' false).length = n - 1 := insertBit_length hz'' hv'
    have hlen_t : (insertBit z'' v' true).length = n - 1 := insertBit_length hz'' hv'
    have hz₀ : z₀.length = n := insertBit_length hlen_f hwN
    have hz₁ : z₁.length = n := insertBit_length hlen_t hwN
    have hagree_other : ∀ k < n, k ≠ v →
        OracleCircuit.lookup z₀ k = OracleCircuit.lookup z₁ k := by
      intro k hk hkv
      by_cases hkw : k = w
      · subst hkw
        rw [lookup_insertBit_self bw (by omega), lookup_insertBit_self bw (by omega)]
      · rw [lookup_insertBit_other bw (by omega) (by omega) hkw,
          lookup_insertBit_other bw (by omega) (by omega) hkw]
        let k' := if k < w then k else k - 1
        have hk'_lt : k' < n - 1 := by dsimp only [k']; split_ifs <;> omega
        have hk'_ne : k' ≠ v' := by dsimp only [k', v']; split_ifs <;> omega
        rw [lookup_insertBit_other false (by omega) (by omega) hk'_ne,
          lookup_insertBit_other true (by omega) (by omega) hk'_ne]
    have hw_lu : ∀ b, OracleCircuit.lookup (insertBit (insertBit z'' v' b) w bw) w = bw :=
      fun b => lookup_insertBit_self bw (by rw [insertBit_length hz'' hv']; omega)
    have hv_lu : ∀ b, OracleCircuit.lookup (insertBit (insertBit z'' v' b) w bw) v = b := by
      intro b
      rw [lookup_insertBit_other bw (by rw [insertBit_length hz'' hv']; omega)
        (by rw [insertBit_length hz'' hv']; omega) hwv.symm]
      exact lookup_insertBit_self b (by omega)
    have hev_eq : C.eval z₀ = C.eval z₁ := by
      apply C.eval_eq_of_gate0_agree hwf hne (hvc ▸ hz₀) (hvc ▸ hz₁)
      · intro k hk hne_lu
        have hkN : k < n := hvc ▸ hk
        by_cases hkv : k = v
        · subst hkv; exact ⟨fun j hj hp => huniq j hj (Nat.ne_of_gt hp), hno_out k hkN⟩
        · exact absurd (hagree_other k hkN hkv) hne_lu
      · change g₀.op.eval (OracleCircuit.lookup z₀ g₀.lhs) (OracleCircuit.lookup z₀ g₀.rhs) =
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
    have hsym_eq := (hcomp z₀ hz₀).symm.trans (hev_eq.trans (hcomp z₁ hz₁))
    dsimp only [z₀, z₁] at hsym_eq
    rw [symFn_insertBit s _ w bw (by omega), symFn_insertBit s _ w bw (by omega)] at hsym_eq
    have hsym_eq' : symFn s' (insertBit z'' v' false) = symFn s' (insertBit z'' v' true) := by
      dsimp only [s']
      cases hbw : bw
      · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hsym_eq ⊢; exact hsym_eq
      · simp only [hbw, ↓reduceIte] at hsym_eq ⊢; exact hsym_eq
    exact hflip hsym_eq'
  exact ⟨hfan2 g₀.lhs hlN (Or.inl rfl), hfan2 g₀.rhs hrN (Or.inr rfl)⟩

/-- Warm-up `2n - 3` lower bound over `U_2` for every `ZwickSpectrum n s` symmetric function
(proved directly by single-variable top-gate restriction before the `4n - 9` engine in `M2`). -/
theorem u2_zwickSym_warmup_two_n_bound :
    ∀ (n : Nat) (s : Nat → Bool) (_hz : ZwickSpectrum n s) (C : U2Circuit n),
      C.Computes (symFn s) → 2 * n - 3 ≤ C.size := by
  intro n
  induction n with
  | zero => intro _ _ _ _; simp
  | succ m ih =>
      cases m with
      | zero => intro _ _ _ _; simp
      | succ k =>
          cases k with
          | zero =>
              intro s hz C hcomp
              have h1 := zwickSpectrum_u2_size_pos (n := 2) (by omega) hz C hcomp
              omega
          | succ r =>
              intro s hz C hcomp
              let N := r + 3
              let Cs := C.circuit.simplify
              have hvc : Cs.varCount = N := C.circuit.simplify_varCount.trans C.varCount_eq
              have hwf : Cs.WellFormed := C.circuit.simplify_wellFormed C.wellFormed
              have hred : Cs.Reduced := C.circuit.simplify_reduced
              have hu : Cs.IsU2 := C.circuit.simplify_isU2 (C.circuit.isU2_implies_everyNonDeg C.isU2)
              have hcomp_s : ∀ z, z.length = N → Cs.eval z = symFn s z := fun z hzlen => by
                rw [C.circuit.simplify_eval C.wellFormed (by rw [C.varCount_eq]; exact hzlen)]
                exact hcomp z hzlen
              have hpos : 1 ≤ Cs.size :=
                zwickSpectrum_u2_size_pos (n := N) (by omega) hz ⟨Cs, hvc, hwf, hu⟩ hcomp_s
              have hne : 0 < Cs.gates.length := hpos
              have hfan := topGate_inputs_fanout_ge_two (n := N) (by omega) hz Cs hwf hvc hred hu
                hcomp_s hne
              let v := (Cs.gates[0]'hne).lhs
              have hv : v < r + 3 := by
                have h := (hwf.2 ⟨0, hne⟩).1
                rw [hvc] at h
                exact h
              let Cwrap : U2Circuit (r + 3) := ⟨Cs, hvc, hwf, hu⟩
              let Cnext := Cwrap.restrictAndSimplify v hv false
              have hcomp_next : Cnext.Computes (symFn s) := by
                intro z' hz'
                rw [U2Circuit.restrictAndSimplify_eval Cwrap v hv false z' hz']
                dsimp only [U2Circuit.eval, Cwrap]
                rw [hcomp_s _ (insertBit_length hz' hv),
                  symFn_insertBit s z' v false (by omega)]
                rfl
              have hih := ih s (zwickSpectrum_restrict_false hz) Cnext hcomp_next
              have hdrop := U2Circuit.restrictAndSimplify_size_le Cwrap v hv false
              have hsz_le : Cs.size ≤ C.size := C.circuit.simplify_size_le
              have hfan_v : 2 ≤ gateRefCount Cs v := hfan.1
              change Cnext.size + gateRefCount Cs v ≤ Cs.size at hdrop
              omega


/-! ## Section 6: Dummy-Safe Fanout Accounting (`ndGateRefCount`, `CleanOneVar`) & List Helpers -/

/-- Number of non-degenerate gates in `C.gates` referencing wire `w`. -/
def ndGateRefCount (C : B2Circuit) (w : Nat) : Nat :=
  (C.gates.filter fun g => !g.op.isDegenerate && decide (g.lhs = w ∨ g.rhs = w)).length

/-- On a `Reduced` circuit, every gate is non-degenerate, so `ndGateRefCount` equals
`gateRefCount`. -/
theorem ndGateRefCount_eq_gateRefCount_of_reduced {C : B2Circuit} (hred : C.Reduced) (w : Nat) :
    ndGateRefCount C w = gateRefCount C w := by
  dsimp only [ndGateRefCount, gateRefCount]
  congr 1
  apply List.filter_congr
  intro g hg
  rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
  rw [(hred j hj).1]
  rfl

/-- `ndGateRefCount C w ≤ gateRefCount C w` always. -/
theorem ndGateRefCount_le_gateRefCount (C : B2Circuit) (w : Nat) :
    ndGateRefCount C w ≤ gateRefCount C w := by
  dsimp only [ndGateRefCount, gateRefCount]
  induction C.gates with
  | nil => simp
  | cons g gs ih =>
      simp only [List.filter_cons]
      cases g.op.isDegenerate <;> cases decide (g.lhs = w ∨ g.rhs = w) <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- An input variable `v < C.varCount` is a clean `1`-variable in `C` if `C.out` does not read `v`,
at most one non-degenerate gate reads `v`, and no degenerate gate in `C` collapses to `.wire v neg`. -/
def CleanOneVar (C : B2Circuit) (v : Nat) : Prop :=
  v < C.varCount ∧
  (∀ neg, C.out ≠ .wire v neg) ∧
  ndGateRefCount C v ≤ 1 ∧
  (∀ g ∈ C.gates, g.op.isDegenerate = true → ∀ neg, g.toOut ≠ .wire v neg)

/-- Shift wire index `w` down by `1` above threshold `k`. -/
def shiftDown (k w : Nat) : Nat :=
  if w < k then w else w - 1

/-- `substWireInGate` preserves degeneracy: any already-degenerate gate remains degenerate. -/
theorem substWireInGate_isDeg_of_isDeg (k : Nat) (rep : B2Out) (g : B2Gate)
    (hd : g.op.isDegenerate = true) :
    (substWireInGate k rep g).op.isDegenerate = true := by
  cases rep with
  | const b =>
      dsimp only [substWireInGate]
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
      · simp only [hl, hr, and_self, ↓reduceIte]; cases g.op.eval b b <;> decide
      · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
      · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
      · simp only [hl, hr, and_self, ↓reduceIte]; exact hd
  | wire w sgn =>
      dsimp only [substWireInGate]
      have hfl : ∀ op : B2Op, op.flipLeft.isDegenerate = op.isDegenerate := fun op => by
        rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      have hfr : ∀ op : B2Op, op.flipRight.isDegenerate = op.isDegenerate := fun op => by
        rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      split_ifs <;> simp only [hfr, hfl, hd]

/-- Helper dichotomy for `B2Op.fixLeft` on a degenerate operation. -/
theorem fixLeft_deg_dichotomy (op : B2Op) (b : Bool) (hd : op.isDegenerate = true) :
    (op.fixLeft b).isConst = true ∨
      ((op.fixLeft b).isConst = false ∧ (op.fixLeft b).dependsOnlyLeft = false ∧
        op.isConst = false ∧ op.dependsOnlyLeft = false) := by
  rcases op with ⟨a0, b0, c0, d0⟩
  revert hd
  cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide

/-- Helper dichotomy for `B2Op.fixRight` on a degenerate operation. -/
theorem fixRight_deg_dichotomy (op : B2Op) (b : Bool) (hd : op.isDegenerate = true) :
    (op.fixRight b).isConst = true ∨
      ((op.fixRight b).isConst = false ∧ (op.fixRight b).dependsOnlyLeft = true ∧
        op.isConst = false ∧ op.dependsOnlyLeft = true) := by
  rcases op with ⟨a0, b0, c0, d0⟩
  revert hd
  cases a0 <;> cases b0 <;> cases c0 <;> cases d0 <;> cases b <;> decide

/-- Substituting wire `k` with `rep` (`rep ≠ .wire v _`) into a degenerate gate whose `toOut` is not
`.wire v _` (`v < k`) yields a degenerate gate whose `toOut` is STILL not `.wire v _`. -/
theorem substWireInGate_toOut_ne_wire {k v : Nat} {rep : B2Out} {g : B2Gate}
    (hvk : v < k) (hd : g.op.isDegenerate = true)
    (hrep : ∀ neg, rep ≠ .wire v neg)
    (hg : ∀ neg, g.toOut ≠ .wire v neg) :
    ∀ neg, (substWireInGate k rep g).toOut ≠ .wire v neg := by
  have hconst_ne : ∀ (op : B2Op) (l r : Nat) (neg : Bool),
      op.isConst = true → (B2Gate.mk op l r).toOut ≠ .wire v neg := by
    intro op l r neg hc h
    dsimp only [B2Gate.toOut] at h
    rw [hc] at h; simp at h
  have hdepL_ne : ∀ (op : B2Op) (l r : Nat) (neg : Bool),
      op.isConst = false → op.dependsOnlyLeft = true → l ≠ v →
      (B2Gate.mk op l r).toOut ≠ .wire v neg := by
    intro op l r neg hnc hdl hlv h
    dsimp only [B2Gate.toOut] at h
    rw [hnc, hdl] at h; simp at h; exact hlv h.1
  have hdepR_ne : ∀ (op : B2Op) (l r : Nat) (neg : Bool),
      op.isConst = false → op.dependsOnlyLeft = false → r ≠ v →
      (B2Gate.mk op l r).toOut ≠ .wire v neg := by
    intro op l r neg hnc hndl hrv h
    dsimp only [B2Gate.toOut] at h
    rw [hnc, hndl] at h; simp at h; exact hrv h.1
  have hsh_ne : ∀ x : Nat, x ≠ k → x ≠ v → (if x < k then x else x - 1) ≠ v := by
    intro x hxk hxv
    split_ifs <;> omega
  have hl_ne_of_depL : g.op.isConst = false → g.op.dependsOnlyLeft = true → g.lhs ≠ v := by
    intro hnc hdl hlv
    have h1 := hg (!g.op.f00 == false)
    dsimp only [B2Gate.toOut] at h1
    rw [hnc, hdl, hlv] at h1; exact h1 rfl
  have hr_ne_of_depR : g.op.isConst = false → g.op.dependsOnlyLeft = false → g.rhs ≠ v := by
    intro hnc hndl hrv
    have h1 := hg (!g.op.f00 == false)
    dsimp only [B2Gate.toOut] at h1
    rw [hnc, hndl, hrv] at h1; exact h1 rfl
  intro neg
  cases rep with
  | const b =>
      dsimp only [substWireInGate]
      by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
      · simp only [hl, hr, and_self, ↓reduceIte]
        exact hconst_ne _ _ _ neg (by cases g.op.eval b b <;> decide)
      · simp only [hl, hr, and_false, ↓reduceIte]
        rcases fixLeft_deg_dichotomy g.op b hd with hc | ⟨hnc', hndl', hnc, hndl⟩
        · exact hconst_ne _ _ _ neg hc
        · exact hdepR_ne _ _ _ neg hnc' hndl' (hsh_ne g.rhs hr (hr_ne_of_depR hnc hndl))
      · simp only [hl, hr, false_and, ↓reduceIte]
        rcases fixRight_deg_dichotomy g.op b hd with hc | ⟨hnc', hdl', hnc, hdl⟩
        · exact hconst_ne _ _ _ neg hc
        · exact hdepL_ne _ _ _ neg hnc' hdl' (hsh_ne g.lhs hl (hl_ne_of_depL hnc hdl))
      · simp only [hl, hr, and_self, ↓reduceIte]
        cases hc : g.op.isConst with
        | true => exact hconst_ne _ _ _ neg hc
        | false =>
            cases hdl : g.op.dependsOnlyLeft with
            | true => exact hdepL_ne _ _ _ neg hc hdl (hsh_ne g.lhs hl (hl_ne_of_depL hc hdl))
            | false => exact hdepR_ne _ _ _ neg hc hdl (hsh_ne g.rhs hr (hr_ne_of_depR hc hdl))
  | wire w sgn =>
      have hwv : w ≠ v := fun h => hrep sgn (by rw [h])
      dsimp only [substWireInGate]
      have hfl_c : ∀ op : B2Op, op.flipLeft.isConst = op.isConst := fun op => by
        rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      have hfr_c : ∀ op : B2Op, op.flipRight.isConst = op.isConst := fun op => by
        rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      have hfl_dl : ∀ op : B2Op, op.flipLeft.dependsOnlyLeft = op.dependsOnlyLeft := fun op => by
        rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      have hfr_dl : ∀ op : B2Op, op.flipRight.dependsOnlyLeft = op.dependsOnlyLeft := fun op => by
        rcases op with ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> rfl
      have hop_c :
          (if (g.rhs = k && sgn) = true then
            (if (g.lhs = k && sgn) = true then g.op.flipLeft else g.op).flipRight
          else if (g.lhs = k && sgn) = true then g.op.flipLeft else g.op).isConst = g.op.isConst := by
        split_ifs <;> simp only [hfr_c, hfl_c]
      have hop_dl :
          (if (g.rhs = k && sgn) = true then
            (if (g.lhs = k && sgn) = true then g.op.flipLeft else g.op).flipRight
          else if (g.lhs = k && sgn) = true then g.op.flipLeft else g.op).dependsOnlyLeft =
            g.op.dependsOnlyLeft := by
        split_ifs <;> simp only [hfr_dl, hfl_dl]
      cases hc : g.op.isConst with
      | true => exact hconst_ne _ _ _ neg (hop_c.trans hc)
      | false =>
          cases hdl : g.op.dependsOnlyLeft with
          | true =>
              apply hdepL_ne _ _ _ neg (hop_c.trans hc) (hop_dl.trans hdl)
              by_cases hlk : g.lhs = k
              · simp only [hlk, ↓reduceIte]; exact hwv
              · simp only [hlk, ↓reduceIte]; exact hsh_ne g.lhs hlk (hl_ne_of_depL hc hdl)
          | false =>
              apply hdepR_ne _ _ _ neg (hop_c.trans hc) (hop_dl.trans hdl)
              by_cases hrk : g.rhs = k
              · simp only [hrk, ↓reduceIte]; exact hwv
              · simp only [hrk, ↓reduceIte]; exact hsh_ne g.rhs hrk (hr_ne_of_depR hc hdl)

/-- `substWireInOut` preserves `≠ .wire v _` whenever `v < k` and `rep ≠ .wire v _`. -/
theorem substWireInOut_ne_wire {k v : Nat} {rep o : B2Out}
    (hvk : v < k) (hrep : ∀ neg, rep ≠ .wire v neg) (ho : ∀ neg, o ≠ .wire v neg) :
    ∀ neg, substWireInOut k rep o ≠ .wire v neg := by
  intro neg h
  cases o with
  | const b => simp [substWireInOut] at h
  | wire idx sgn =>
      dsimp only [substWireInOut] at h
      by_cases hik : idx = k
      · simp only [hik, ↓reduceIte] at h
        cases rep with
        | const c => simp [B2Out.applyNeg] at h
        | wire w s =>
            simp [B2Out.applyNeg] at h
            exact hrep s (by rw [h.1])
      · simp only [hik, ↓reduceIte, B2Out.wire.injEq] at h
        have hidx_ne : idx ≠ v := fun he => ho sgn (by rw [he])
        have hsh : (if idx < k then idx else idx - 1) ≠ v := by split_ifs <;> omega
        exact hsh h.1

/-- Removing gate `j` with replacement `rep` (`rep ≠ .wire v _`, `v < C.varCount`) never increases
`ndGateRefCount C v`. -/
theorem ndGateRefCount_removeGate_le (C : B2Circuit) {j v : Nat} (hj : j < C.gates.length)
    (hv : v < C.varCount) {rep : B2Out} (hrep : ∀ neg, rep ≠ .wire v neg) :
    ndGateRefCount (C.removeGate j rep) v ≤ ndGateRefCount C v := by
  dsimp only [ndGateRefCount, B2Circuit.removeGate]
  have hvk : v < C.varCount + j := by omega
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  rw [List.filter_append, List.length_append]
  conv_rhs => rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
  have hdrop : ((C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) rep) |>.filter
      fun g => !g.op.isDegenerate && decide (g.lhs = v ∨ g.rhs = v)).length ≤
      ((C.gates.drop (j + 1)).filter
      fun g => !g.op.isDegenerate && decide (g.lhs = v ∨ g.rhs = v)).length := by
    induction (C.gates.drop (j + 1)) with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hdx : x.op.isDegenerate = true
        · have hdx' := substWireInGate_isDeg_of_isDeg (C.varCount + j) rep x hdx
          simp only [hdx, hdx', Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · have hxf : x.op.isDegenerate = false := Bool.eq_false_iff.mpr hdx
          by_cases hreads : x.lhs = v ∨ x.rhs = v
          · simp only [hxf, Bool.not_false, Bool.true_and, decide_eq_true hreads, ↓reduceIte,
              List.length_cons]
            split_ifs
            · simp only [List.length_cons]; omega
            · omega
          · have hnl : x.lhs ≠ v := fun h => hreads (Or.inl h)
            have hnr : x.rhs ≠ v := fun h => hreads (Or.inr h)
            have hnot_after :
                (!(substWireInGate (C.varCount + j) rep x).op.isDegenerate &&
                  decide ((substWireInGate (C.varCount + j) rep x).lhs = v ∨
                    (substWireInGate (C.varCount + j) rep x).rhs = v)) = false := by
              cases rep with
              | const b =>
                  dsimp only [substWireInGate]
                  by_cases hl : x.lhs = C.varCount + j <;> by_cases hr : x.rhs = C.varCount + j
                  · simp only [hl, hr, and_self, ↓reduceIte]
                    have hc : (B2Op.constOp (x.op.eval b b)).isDegenerate = true := by
                      cases x.op.eval b b <;> decide
                    simp [hc]
                  · simp only [hl, hr, and_false, ↓reduceIte]
                    simp [B2Op.fixLeft_isDegenerate]
                  · simp only [hl, hr, false_and, ↓reduceIte]
                    simp [B2Op.fixRight_isDegenerate]
                  · simp only [hl, hr, and_self, ↓reduceIte]
                    have hsh1 : (if x.lhs < C.varCount + j then x.lhs else x.lhs - 1) ≠ v := by
                      split_ifs <;> omega
                    have hsh2 : (if x.rhs < C.varCount + j then x.rhs else x.rhs - 1) ≠ v := by
                      split_ifs <;> omega
                    simp [hsh1, hsh2]
              | wire w sgn =>
                  have hwv : w ≠ v := fun h => hrep sgn (by rw [h])
                  dsimp only [substWireInGate]
                  have hl' : (if x.lhs = C.varCount + j then w else
                      if x.lhs < C.varCount + j then x.lhs else x.lhs - 1) ≠ v := by
                    split_ifs <;> omega
                  have hr' : (if x.rhs = C.varCount + j then w else
                      if x.rhs < C.varCount + j then x.rhs else x.rhs - 1) ≠ v := by
                    split_ifs <;> omega
                  simp [hl', hr']
            simp only [hnot_after, hxf, Bool.not_false, Bool.true_and, decide_eq_false hreads,
              Bool.false_eq_true, ↓reduceIte]
            exact ih
  split_ifs
  · simp only [List.length_cons]; omega
  · omega

/-- Three-way classification of how many non-degenerate gates in a gate list `xs` flip to
degenerate under a degeneracy-preserving map `f : B2Gate → B2Gate`. -/
theorem filter_nonDeg_map_trichotomy (f : B2Gate → B2Gate)
    (hf : ∀ g, g.op.isDegenerate = true → (f g).op.isDegenerate = true) :
    ∀ xs : List B2Gate,
      ((∀ g ∈ xs, g.op.isDegenerate = false → (f g).op.isDegenerate = false) ∧
        ((xs.map f).filter fun g => !g.op.isDegenerate).length ≤
          (xs.filter fun g => !g.op.isDegenerate).length) ∨
      ((∃ g₁ ∈ xs, g₁.op.isDegenerate = false ∧ (f g₁).op.isDegenerate = true ∧
        ∀ g ∈ xs, g.op.isDegenerate = false → (f g).op.isDegenerate = true → f g = f g₁) ∧
        ((xs.map f).filter fun g => !g.op.isDegenerate).length + 1 ≤
          (xs.filter fun g => !g.op.isDegenerate).length) ∨
      (((xs.map f).filter fun g => !g.op.isDegenerate).length + 2 ≤
        (xs.filter fun g => !g.op.isDegenerate).length) := by
  intro xs
  induction xs with
  | nil => left; exact ⟨(fun _ h => by cases h), Nat.le_refl 0⟩
  | cons x rest ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hdx : x.op.isDegenerate = true
      · have hdx' := hf x hdx
        simp only [hdx, hdx', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rcases ih with ⟨hall, hle⟩ | ⟨⟨g₁, hg₁, hnd1, hd1, huniq⟩, hle⟩ | hle2
        · left
          refine ⟨fun g hg hnd => ?_, hle⟩
          rcases List.mem_cons.mp hg with rfl | hm
          · rw [hdx] at hnd; cases hnd
          · exact hall g hm hnd
        · right; left
          refine ⟨⟨g₁, List.mem_cons_of_mem x hg₁, hnd1, hd1, fun g hg hnd hd => ?_⟩, hle⟩
          rcases List.mem_cons.mp hg with rfl | hm
          · rw [hdx] at hnd; cases hnd
          · exact huniq g hm hnd hd
        · right; right; exact hle2
      · have hxf : x.op.isDegenerate = false := Bool.eq_false_iff.mpr hdx
        by_cases hdx' : (f x).op.isDegenerate = true
        · simp only [hxf, hdx', Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
            List.length_cons]
          rcases ih with ⟨hall, hle⟩ | ⟨_, hle1⟩ | hle2
          · right; left
            refine ⟨⟨x, List.mem_cons_self, hxf, hdx', fun g hg hnd hd => ?_⟩, by omega⟩
            rcases List.mem_cons.mp hg with rfl | hm
            · rfl
            · have hne := hall g hm hnd; rw [hne] at hd; cases hd
          · right; right; omega
          · right; right; omega
        · have hxf' : (f x).op.isDegenerate = false := Bool.eq_false_iff.mpr hdx'
          simp only [hxf, hxf', Bool.not_false, ↓reduceIte, List.length_cons]
          rcases ih with ⟨hall, hle⟩ | ⟨⟨g₁, hg₁, hnd1, hd1, huniq⟩, hle1⟩ | hle2
          · left
            refine ⟨fun g hg hnd => ?_, by omega⟩
            rcases List.mem_cons.mp hg with rfl | hm
            · exact hxf'
            · exact hall g hm hnd
          · right; left
            refine ⟨⟨g₁, List.mem_cons_of_mem x hg₁, hnd1, hd1, fun g hg hnd hd => ?_⟩, by omega⟩
            rcases List.mem_cons.mp hg with rfl | hm
            · rw [hxf'] at hd; cases hd
            · exact huniq g hm hnd hd
          · right; right; omega

/-- Removing gate `j` with replacement `rep` (`∀ neg, rep ≠ .wire v _`) satisfies the same
three-way degeneracy-flip classification on `C.gates.drop (j + 1)`. -/
theorem removeGate_nonDeg_trichotomy (C : B2Circuit) {j : Nat} (hj : j < C.gates.length)
    (rep : B2Out) :
    let k := C.varCount + j
    let d₀ := if (C.gates[j]'hj).op.isDegenerate then 0 else 1
    let f := substWireInGate k rep
    ((∀ g ∈ C.gates.drop (j + 1), g.op.isDegenerate = false → (f g).op.isDegenerate = false) ∧
      (C.removeGate j rep).nonDegenerateCount + d₀ ≤ C.nonDegenerateCount) ∨
    ((∃ g₁ ∈ C.gates.drop (j + 1), g₁.op.isDegenerate = false ∧ (f g₁).op.isDegenerate = true ∧
      ∀ g ∈ C.gates.drop (j + 1), g.op.isDegenerate = false → (f g).op.isDegenerate = true →
        f g = f g₁) ∧
      (C.removeGate j rep).nonDegenerateCount + d₀ + 1 ≤ C.nonDegenerateCount) ∨
    ((C.removeGate j rep).nonDegenerateCount + d₀ + 2 ≤ C.nonDegenerateCount) := by
  intro k d₀ f
  have htri := filter_nonDeg_map_trichotomy f (substWireInGate_isDeg_of_isDeg k rep)
    (C.gates.drop (j + 1))
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1) := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    exact h1.symm
  have hnd_C : C.nonDegenerateCount =
      ((C.gates.take j).filter fun g => !g.op.isDegenerate).length + d₀ +
      ((C.gates.drop (j + 1)).filter fun g => !g.op.isDegenerate).length := by
    dsimp only [B2Circuit.nonDegenerateCount, d₀]
    conv_lhs => rw [hsplit, List.filter_append, List.length_append, List.filter_cons]
    cases (C.gates[j]'hj).op.isDegenerate <;>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        List.length_cons] <;> omega
  have hnd_R : (C.removeGate j rep).nonDegenerateCount =
      ((C.gates.take j).filter fun g => !g.op.isDegenerate).length +
      (((C.gates.drop (j + 1)).map f).filter fun g => !g.op.isDegenerate).length := by
    dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate, f, k]
    rw [List.filter_append, List.length_append]
  rcases htri with ⟨hall, hle⟩ | ⟨hex, hle1⟩ | hle2
  · left; exact ⟨hall, by omega⟩
  · right; left; exact ⟨hex, by omega⟩
  · right; right; omega

/-- If `C.removeGate j (.const b)` has TWO distinct non-degenerate gates `j₁ < j₂` (`j < j₁ < j₂`)
both reading wire `C.varCount + j`, then `nonDegenerateCount` drops by at least `2` plus the
contribution of gate `j`. -/
theorem nonDegenerateCount_removeGate_const_two_reads (C : B2Circuit) {j j₁ j₂ : Nat}
    (hj : j < C.gates.length) (hj₁ : j < j₁) (hj₁₂ : j₁ < j₂) (hj₂ : j₂ < C.gates.length)
    (b : Bool)
    (hnd₁ : (C.gates[j₁]'(by omega)).op.isDegenerate = false)
    (hnd₂ : (C.gates[j₂]'hj₂).op.isDegenerate = false)
    (hr₁ : (C.gates[j₁]'(by omega)).lhs = C.varCount + j ∨
      (C.gates[j₁]'(by omega)).rhs = C.varCount + j)
    (hr₂ : (C.gates[j₂]'hj₂).lhs = C.varCount + j ∨
      (C.gates[j₂]'hj₂).rhs = C.varCount + j) :
    (C.removeGate j (.const b)).nonDegenerateCount + 2 +
      (if (C.gates[j]'hj).op.isDegenerate then 0 else 1) ≤ C.nonDegenerateCount := by
  let k := C.varCount + j
  let f := substWireInGate k (.const b)
  let tail := C.gates.drop (j + 1)
  let m₁ := j₁ - (j + 1)
  let m₂ := j₂ - (j + 1)
  have hm₁_lt : m₁ < tail.length := by dsimp only [tail, m₁]; rw [List.length_drop]; omega
  have hm₂_lt : m₂ < tail.length := by dsimp only [tail, m₂]; rw [List.length_drop]; omega
  have hm₁₂ : m₁ < m₂ := by omega
  have hread_deg : ∀ g : B2Gate, (g.lhs = k ∨ g.rhs = k) → (f g).op.isDegenerate = true := by
    intro g hg
    dsimp only [f, substWireInGate]
    by_cases hl : g.lhs = k <;> by_cases hr : g.rhs = k
    · simp only [hl, hr, and_self, ↓reduceIte]; cases g.op.eval b b <;> decide
    · simp only [hl, hr, and_false, ↓reduceIte]; exact B2Op.fixLeft_isDegenerate _ _
    · simp only [hl, hr, false_and, ↓reduceIte]; exact B2Op.fixRight_isDegenerate _ _
    · rcases hg with h | h <;> [exact absurd h hl; exact absurd h hr]
  have hle_map : ∀ xs : List B2Gate,
      ((xs.map f).filter fun g => !g.op.isDegenerate).length ≤
      (xs.filter fun g => !g.op.isDegenerate).length := by
    intro xs
    induction xs with
    | nil => simp
    | cons x rest ih =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hx : x.op.isDegenerate = true
        · have hx' : (f x).op.isDegenerate = true := substWireInGate_isDeg_of_isDeg k (.const b) x hx
          simp only [hx, hx', Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih
        · have hxf := Bool.eq_false_iff.mpr hx
          simp only [hxf, Bool.not_false, ↓reduceIte, List.length_cons]
          cases (f x).op.isDegenerate <;>
            simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
  have hgt1 : tail[m₁]'hm₁_lt = C.gates[j₁]'(by omega) := by
    dsimp only [tail, m₁]; rw [List.getElem_drop]; congr 1; omega
  have hgt2 : tail[m₂]'hm₂_lt = C.gates[j₂]'hj₂ := by
    dsimp only [tail, m₂]; rw [List.getElem_drop]; congr 1; omega
  -- Split tail at m₁, then split tail.drop (m₁ + 1) at (m₂ - m₁ - 1)
  have hsp1 : tail = tail.take m₁ ++ tail[m₁]'hm₁_lt :: tail.drop (m₁ + 1) := by
    have h1 := List.take_append_drop m₁ tail
    rw [List.drop_eq_getElem_cons hm₁_lt] at h1; exact h1.symm
  let tail2 := tail.drop (m₁ + 1)
  let d₂ := m₂ - (m₁ + 1)
  have hd₂_lt : d₂ < tail2.length := by dsimp only [tail2, d₂]; rw [List.length_drop]; omega
  have hgt2' : tail2[d₂]'hd₂_lt = C.gates[j₂]'hj₂ := by
    dsimp only [tail2, d₂]; rw [List.getElem_drop]
    have heq : m₁ + 1 + (m₂ - (m₁ + 1)) = m₂ := by omega
    simp only [heq]; exact hgt2
  have hsp2 : tail2 = tail2.take d₂ ++ tail2[d₂]'hd₂_lt :: tail2.drop (d₂ + 1) := by
    have h1 := List.take_append_drop d₂ tail2
    rw [List.drop_eq_getElem_cons hd₂_lt] at h1; exact h1.symm
  have hdrop2 : ((tail2.map f).filter fun g => !g.op.isDegenerate).length + 1 ≤
      (tail2.filter fun g => !g.op.isDegenerate).length := by
    conv_lhs => rw [hsp2, List.map_append, List.map_cons, List.filter_append, List.filter_cons,
      List.length_append]
    conv_rhs => rw [hsp2, List.filter_append, List.filter_cons, List.length_append]
    have h1 := hle_map (tail2.take d₂)
    have h2 := hle_map (tail2.drop (d₂ + 1))
    rw [hgt2']
    have hf2 : (f (C.gates[j₂]'hj₂)).op.isDegenerate = true := hread_deg _ hr₂
    simp only [hf2, hnd₂, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    omega
  have hdrop1 : ((tail.map f).filter fun g => !g.op.isDegenerate).length + 2 ≤
      (tail.filter fun g => !g.op.isDegenerate).length := by
    conv_lhs => rw [hsp1, List.map_append, List.map_cons, List.filter_append, List.filter_cons,
      List.length_append]
    conv_rhs => rw [hsp1, List.filter_append, List.filter_cons, List.length_append]
    have h1 := hle_map (tail.take m₁)
    rw [hgt1]
    have hf1 : (f (C.gates[j₁]'(by omega))).op.isDegenerate = true := hread_deg _ hr₁
    simp only [hf1, hnd₁, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
      List.length_cons]
    dsimp only [tail2] at hdrop2
    omega
  have hsplit : C.gates = C.gates.take j ++ C.gates[j]'hj :: tail := by
    have h1 := List.take_append_drop j C.gates
    rw [List.drop_eq_getElem_cons hj] at h1; exact h1.symm
  have hgt_rhs : ((C.gates.take j ++ C.gates[j]'hj :: C.gates.drop (j + 1)).filter
      fun g => !g.op.isDegenerate).length =
      ((C.gates.take j).filter fun g => !g.op.isDegenerate).length +
      ((C.gates[j]'hj :: C.gates.drop (j + 1)).filter fun g => !g.op.isDegenerate).length := by
    rw [List.filter_append, List.length_append]
  dsimp only [B2Circuit.nonDegenerateCount, B2Circuit.removeGate]
  rw [List.filter_append, List.length_append]
  conv_rhs => rw [hsplit]
  rw [hgt_rhs, List.filter_cons]
  have hdrop1' : (((C.gates.drop (j + 1)).map (substWireInGate (C.varCount + j) (.const b))).filter
      fun g => !g.op.isDegenerate).length + 2 ≤
      ((C.gates.drop (j + 1)).filter fun g => !g.op.isDegenerate).length := hdrop1
  cases hdj : (C.gates[j]'hj).op.isDegenerate with
  | false =>
      simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]
      omega
  | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      omega

/-! ## Section 7: Semantic Dependence, Full Dependency of `1`-Variables, & Two-`1`-Variables Lemma -/

/-- If no gate in `gs` reads wire `u`, and input wire tables `v₁, v₂` of equal length agree on
every wire `w ≠ u`, then `evalB2Gates gs v₁` and `evalB2Gates gs v₂` also agree on every wire
`w ≠ u`. -/
theorem evalB2Gates_agree_except_wire (u : Nat) :
    ∀ (gs : List B2Gate) (v₁ v₂ : Word),
      v₁.length = v₂.length →
      u < v₁.length →
      (∀ g ∈ gs, g.lhs ≠ u ∧ g.rhs ≠ u) →
      (∀ w < v₁.length, w ≠ u → OracleCircuit.lookup v₁ w = OracleCircuit.lookup v₂ w) →
      ∀ w < (evalB2Gates gs v₁).length, w ≠ u →
        OracleCircuit.lookup (evalB2Gates gs v₁) w = OracleCircuit.lookup (evalB2Gates gs v₂) w := by
  intro gs
  induction gs with
  | nil => intro v₁ v₂ _ _ _ hagree w hw hwu; exact hagree w hw hwu
  | cons g rest ih =>
      intro v₁ v₂ hlen hu hno hagree
      obtain ⟨hgl, hgr⟩ := hno g List.mem_cons_self
      let b₁ := g.op.eval (OracleCircuit.lookup v₁ g.lhs) (OracleCircuit.lookup v₁ g.rhs)
      let b₂ := g.op.eval (OracleCircuit.lookup v₂ g.lhs) (OracleCircuit.lookup v₂ g.rhs)
      have hlu_eq : ∀ x : Nat, x ≠ u →
          OracleCircuit.lookup v₁ x = OracleCircuit.lookup v₂ x := by
        intro x hxu
        by_cases hx : x < v₁.length
        · exact hagree x hx hxu
        · have hx2 : ¬ (x < v₂.length) := by omega
          simp only [OracleCircuit.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hx),
            List.getElem?_eq_none (Nat.le_of_not_lt hx2)]
      have hb : b₁ = b₂ := by
        dsimp only [b₁, b₂]; rw [hlu_eq g.lhs hgl, hlu_eq g.rhs hgr]
      apply ih (v₁ ++ [b₁]) (v₂ ++ [b₂])
      · simp [hlen]
      · simp; omega
      · exact fun g' hg' => hno g' (List.mem_cons_of_mem g hg')
      · intro w hw hwu
        rw [List.length_append, List.length_singleton] at hw
        by_cases hlast : w = v₁.length
        · subst hlast
          rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq hlen.symm, hb]
        · have hlt : w < v₁.length := by omega
          rw [lookup_append_left_lt hlt, lookup_append_left_lt (hlen ▸ hlt)]
          exact hagree w hlt hwu

/-- If wire `v < C.varCount` is not read by `C.out` and ONLY gate `j_v` reads `v`, and two inputs
`z₁, z₂` of length `C.varCount` agree on all coordinates `w ≠ v` AND produce the same output bit at
gate `j_v`, then `C.eval z₁ = C.eval z₂`. -/
theorem eval_eq_of_unique_gate_agree {C : B2Circuit} (hwf : C.WellFormed)
    {v j_v : Nat} (hv : v < C.varCount) (hj : j_v < C.gates.length)
    (hno_out : ∀ neg, C.out ≠ .wire v neg)
    (huniq : ∀ j (hj' : j < C.gates.length), j ≠ j_v →
      (C.gates[j]'hj').lhs ≠ v ∧ (C.gates[j]'hj').rhs ≠ v)
    {z₁ z₂ : Word} (hz₁ : z₁.length = C.varCount) (hz₂ : z₂.length = C.varCount)
    (hagree_in : ∀ w < C.varCount, w ≠ v → OracleCircuit.lookup z₁ w = OracleCircuit.lookup z₂ w)
    (hgate_eq :
      let p₁ := evalB2Gates (C.gates.take j_v) (padInput C.varCount z₁)
      let p₂ := evalB2Gates (C.gates.take j_v) (padInput C.varCount z₂)
      let g := C.gates[j_v]'hj
      g.op.eval (OracleCircuit.lookup p₁ g.lhs) (OracleCircuit.lookup p₁ g.rhs) =
      g.op.eval (OracleCircuit.lookup p₂ g.lhs) (OracleCircuit.lookup p₂ g.rhs)) :
    C.eval z₁ = C.eval z₂ := by
  have _ := hwf
  let p₁ := evalB2Gates (C.gates.take j_v) (padInput C.varCount z₁)
  let p₂ := evalB2Gates (C.gates.take j_v) (padInput C.varCount z₂)
  have hp1_len : p₁.length = C.varCount + j_v := by
    dsimp only [p₁]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hp2_len : p₂.length = C.varCount + j_v := by
    dsimp only [p₂]; rw [evalB2Gates_length, padInput_length, List.length_take_of_le (Nat.le_of_lt hj)]
  have hno_pre : ∀ g ∈ C.gates.take j_v, g.lhs ≠ v ∧ g.rhs ≠ v := by
    intro g hg
    rcases List.mem_iff_getElem.mp hg with ⟨i, hi, rfl⟩
    have hi_lt : i < j_v := by rw [List.length_take_of_le (Nat.le_of_lt hj)] at hi; exact hi
    rw [List.getElem_take]
    exact huniq i (by omega) (by omega)
  have hagree_pre : ∀ w < p₁.length, w ≠ v →
      OracleCircuit.lookup p₁ w = OracleCircuit.lookup p₂ w := by
    apply evalB2Gates_agree_except_wire v (C.gates.take j_v)
      (padInput C.varCount z₁) (padInput C.varCount z₂)
    · rw [padInput_length, padInput_length]
    · rw [padInput_length]; exact hv
    · exact hno_pre
    · intro w hw hwu
      rw [padInput_length] at hw
      rw [padInput_eq_self hz₁, padInput_eq_self hz₂]
      exact hagree_in w hw hwu
  let g := C.gates[j_v]'hj
  let b₁ := g.op.eval (OracleCircuit.lookup p₁ g.lhs) (OracleCircuit.lookup p₁ g.rhs)
  let b₂ := g.op.eval (OracleCircuit.lookup p₂ g.lhs) (OracleCircuit.lookup p₂ g.rhs)
  have hagree_mid : ∀ w < (p₁ ++ [b₁]).length, w ≠ v →
      OracleCircuit.lookup (p₁ ++ [b₁]) w = OracleCircuit.lookup (p₂ ++ [b₂]) w := by
    intro w hw hwu
    rw [List.length_append, List.length_singleton] at hw
    by_cases hlast : w = p₁.length
    · subst hlast
      rw [lookup_append_singleton_eq rfl, lookup_append_singleton_eq (hp2_len.trans hp1_len.symm)]
      exact hgate_eq
    · have hlt : w < p₁.length := by omega
      rw [lookup_append_left_lt hlt, lookup_append_left_lt (by omega)]
      exact hagree_pre w hlt hwu
  have hno_post : ∀ g' ∈ C.gates.drop (j_v + 1), g'.lhs ≠ v ∧ g'.rhs ≠ v := by
    intro g' hg'
    rcases List.mem_iff_getElem.mp hg' with ⟨i, hi, rfl⟩
    rw [List.length_drop] at hi
    rw [List.getElem_drop]
    exact huniq (j_v + 1 + i) (by omega) (by omega)
  have hsp : C.gates = (C.gates.take j_v ++ [g]) ++ C.gates.drop (j_v + 1) := by
    have h1 := List.take_append_drop j_v C.gates
    rw [List.drop_eq_getElem_cons hj] at h1
    simpa only [List.append_assoc, List.singleton_append] using h1.symm
  have hall_agree : ∀ w < (evalB2Gates C.gates (padInput C.varCount z₁)).length, w ≠ v →
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₁)) w =
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₂)) w := by
    have hev1 : evalB2Gates C.gates (padInput C.varCount z₁) =
        evalB2Gates (C.gates.drop (j_v + 1)) (p₁ ++ [b₁]) := by
      conv_lhs => rw [hsp]
      rw [evalB2Gates_append, evalB2Gates_append]; rfl
    have hev2 : evalB2Gates C.gates (padInput C.varCount z₂) =
        evalB2Gates (C.gates.drop (j_v + 1)) (p₂ ++ [b₂]) := by
      conv_lhs => rw [hsp]
      rw [evalB2Gates_append, evalB2Gates_append]; rfl
    rw [hev1, hev2]
    apply evalB2Gates_agree_except_wire v (C.gates.drop (j_v + 1)) (p₁ ++ [b₁]) (p₂ ++ [b₂])
    · simp [hp1_len, hp2_len]
    · simp [hp1_len]; omega
    · exact hno_post
    · exact hagree_mid
  dsimp only [B2Circuit.eval]
  cases ho : C.out with
  | const c => rfl
  | wire idx neg =>
      dsimp only [B2Out.eval]
      have hidx_ne : idx ≠ v := fun h => hno_out neg (by rw [ho, h])
      have hidx_lt : idx < (evalB2Gates C.gates (padInput C.varCount z₁)).length := by
        have hco := hwf.1; rw [ho] at hco
        rw [evalB2Gates_length, padInput_length]
        exact of_decide_eq_true hco
      rw [hall_agree idx hidx_lt hidx_ne]

/-- `C.out` cannot directly read any input variable `v < n` when `C` computes `symFn s` for
`ZwickSpectrum n s` (`n ≥ 3`). -/
theorem zwickSpectrum_no_out_input {n : Nat} {s : Nat → Bool}
    (hn : 3 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hvc : C.varCount = n) (hcomp : ∀ z, z.length = n → C.eval z = symFn s z)
    {v : Nat} (hv : v < n) :
    ∀ neg, C.out ≠ .wire v neg := by
  intro neg ho
  obtain ⟨k, hk, hflip⟩ := zwickSpectrum_exists_flip (n := n - 1) (by omega)
    (zwickSpectrum_restrict_false hz)
  let z₀ := insertBit (weightWord (n - 1) k) v false
  let z₁ := insertBit (weightWord (n - 1) (k + 1)) v false
  have hlen0 : (weightWord (n - 1) k).length = n - 1 := weightWord_length (by omega)
  have hlen1 : (weightWord (n - 1) (k + 1)).length = n - 1 := weightWord_length (by omega)
  have hz0 : z₀.length = n := insertBit_length hlen0 hv
  have hz1 : z₁.length = n := insertBit_length hlen1 hv
  have hev : ∀ z (hzlen : z.length = n), OracleCircuit.lookup z v = false →
      C.eval z = xor false neg := fun z hzlen hlv => by
    dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
    rw [evalB2Gates_prefix C.gates (padInput C.varCount z) (by rw [padInput_length, hvc]; exact hv),
      padInput_eq_self (hvc ▸ hzlen), hlv]
  have e0 := (hev z₀ hz0 (lookup_insertBit_self false (by omega))).symm.trans (hcomp z₀ hz0)
  have e1 := (hev z₁ hz1 (lookup_insertBit_self false (by omega))).symm.trans (hcomp z₁ hz1)
  dsimp only [z₀, z₁] at e0 e1
  rw [symFn_insertBit s _ v false (by omega)] at e0 e1
  simp only [Bool.false_eq_true, ↓reduceIte, symFn] at e0 e1
  rw [bitSum_weightWord (by omega)] at e0
  rw [bitSum_weightWord (by omega)] at e1
  exact hflip (e0.symm.trans e1)

/-- `C.out` cannot directly read any gate `j` whose both inputs are input variables `< n` when `C`
computes `symFn s` for `ZwickSpectrum n s` (`n ≥ 3`). -/
theorem zwickSpectrum_no_out_two_var_gate {n : Nat} {s : Nat → Bool}
    (hn : 3 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (_hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ z, z.length = n → C.eval z = symFn s z)
    {j : Nat} (hj : j < C.gates.length)
    (hl : (C.gates[j]'hj).lhs < n) (hr : (C.gates[j]'hj).rhs < n) :
    ∀ neg, C.out ≠ .wire (n + j) neg := by
  intro neg ho
  -- Pick a coordinate u < n distinct from both lhs and rhs (exists since n ≥ 3)
  have hex_u : ∃ u < n, u ≠ (C.gates[j]'hj).lhs ∧ u ≠ (C.gates[j]'hj).rhs := by
    by_cases h0 : (0 : Nat) ≠ (C.gates[j]'hj).lhs ∧ (0 : Nat) ≠ (C.gates[j]'hj).rhs
    · exact ⟨0, by omega, h0⟩
    · by_cases h1 : (1 : Nat) ≠ (C.gates[j]'hj).lhs ∧ (1 : Nat) ≠ (C.gates[j]'hj).rhs
      · exact ⟨1, by omega, h1⟩
      · exact ⟨2, by omega, by omega, by omega⟩
  obtain ⟨u, hu, hul, hur⟩ := hex_u
  obtain ⟨z', hz', hflip⟩ := zwickSpectrum_depends_on_var (by omega) hz hu
  let z₀ := insertBit z' u false
  let z₁ := insertBit z' u true
  have hz₀ : z₀.length = n := insertBit_length hz' hu
  have hz₁ : z₁.length = n := insertBit_length hz' hu
  have hlu_j : ∀ z (hzlen : z.length = n),
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z)) (n + j) =
      (C.gates[j]'hj).op.eval (OracleCircuit.lookup z (C.gates[j]'hj).lhs)
        (OracleCircuit.lookup z (C.gates[j]'hj).rhs) := by
    intro z hzlen
    have hsp : C.gates = (C.gates.take j ++ [C.gates[j]'hj]) ++ C.gates.drop (j + 1) := by
      have h1 := List.take_append_drop j C.gates
      rw [List.drop_eq_getElem_cons hj] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    let p := evalB2Gates (C.gates.take j) (padInput C.varCount z)
    have hp_len : p.length = n + j := by
      dsimp only [p]; rw [evalB2Gates_length, padInput_length, hvc,
        List.length_take_of_le (Nat.le_of_lt hj)]
    have hpref_l : OracleCircuit.lookup p (C.gates[j]'hj).lhs =
        OracleCircuit.lookup z (C.gates[j]'hj).lhs := by
      dsimp only [p]
      rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hl),
        padInput_eq_self (hvc ▸ hzlen)]
    have hpref_r : OracleCircuit.lookup p (C.gates[j]'hj).rhs =
        OracleCircuit.lookup z (C.gates[j]'hj).rhs := by
      dsimp only [p]
      rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hr),
        padInput_eq_self (hvc ▸ hzlen)]
    conv_lhs => rw [hsp, evalB2Gates_append]
    rw [evalB2Gates_prefix _ _ (by
      rw [evalB2Gates_append, evalB2Gates_length, evalB2Gates_length, padInput_length, hvc,
        List.length_take_of_le (Nat.le_of_lt hj), List.length_singleton]; omega)]
    rw [evalB2Gates_append]
    change OracleCircuit.lookup (p ++ [(C.gates[j]'hj).op.eval
      (OracleCircuit.lookup p (C.gates[j]'hj).lhs)
      (OracleCircuit.lookup p (C.gates[j]'hj).rhs)]) (n + j) = _
    rw [lookup_append_singleton_eq hp_len, hpref_l, hpref_r]
  have hagree_l : OracleCircuit.lookup z₀ (C.gates[j]'hj).lhs =
      OracleCircuit.lookup z₁ (C.gates[j]'hj).lhs := by
    rw [lookup_insertBit_other false (by omega) (by omega) hul.symm,
      lookup_insertBit_other true (by omega) (by omega) hul.symm]
  have hagree_r : OracleCircuit.lookup z₀ (C.gates[j]'hj).rhs =
      OracleCircuit.lookup z₁ (C.gates[j]'hj).rhs := by
    rw [lookup_insertBit_other false (by omega) (by omega) hur.symm,
      lookup_insertBit_other true (by omega) (by omega) hur.symm]
  have hev_eq : C.eval z₀ = C.eval z₁ := by
    dsimp only [B2Circuit.eval]; rw [ho]; dsimp only [B2Out.eval]
    rw [hlu_j z₀ hz₀, hlu_j z₁ hz₁, hagree_l, hagree_r]
  exact hflip ((hcomp z₀ hz₀).symm.trans (hev_eq.trans (hcomp z₁ hz₁)))

/-- Every input variable `v < n` has `gateRefCount C v ≥ 1` in any circuit computing `symFn s`
for `ZwickSpectrum n s` (`n ≥ 3`). -/
theorem zwickSpectrum_input_gateRefCount_pos {n : Nat} {s : Nat → Bool}
    (hn : 3 ≤ n) (hz : ZwickSpectrum n s) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hcomp : ∀ z, z.length = n → C.eval z = symFn s z)
    {v : Nat} (hv : v < n) :
    1 ≤ gateRefCount C v := by
  by_contra h0
  have hzero : gateRefCount C v = 0 := by omega
  have hno_gates : ∀ g ∈ C.gates, g.lhs ≠ v ∧ g.rhs ≠ v := by
    intro g hg
    by_contra hread
    have hread' : g.lhs = v ∨ g.rhs = v := by
      by_cases hl : g.lhs = v
      · exact Or.inl hl
      · right; by_contra hr; exact hread ⟨hl, hr⟩
    have hpos : 0 < gateRefCount C v :=
      List.length_pos_iff_exists_mem.mpr ⟨g, List.mem_filter.mpr ⟨hg, decide_eq_true hread'⟩⟩
    omega
  have hno_out := zwickSpectrum_no_out_input hn hz hvc hcomp hv
  obtain ⟨z', hz', hflip⟩ := zwickSpectrum_depends_on_var (by omega) hz hv
  let z₀ := insertBit z' v false
  let z₁ := insertBit z' v true
  have hz₀ : z₀.length = n := insertBit_length hz' hv
  have hz₁ : z₁.length = n := insertBit_length hz' hv
  have hall : ∀ w < (evalB2Gates C.gates (padInput C.varCount z₀)).length, w ≠ v →
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₀)) w =
      OracleCircuit.lookup (evalB2Gates C.gates (padInput C.varCount z₁)) w := by
    apply evalB2Gates_agree_except_wire v C.gates (padInput C.varCount z₀) (padInput C.varCount z₁)
    · rw [padInput_length, padInput_length]
    · rw [padInput_length, hvc]; exact hv
    · exact hno_gates
    · intro w hw hwu
      rw [padInput_length, hvc] at hw
      rw [padInput_eq_self (hvc ▸ hz₀), padInput_eq_self (hvc ▸ hz₁)]
      rw [lookup_insertBit_other false (by omega) (by omega) hwu,
        lookup_insertBit_other true (by omega) (by omega) hwu]
  have hev_eq : C.eval z₀ = C.eval z₁ := by
    dsimp only [B2Circuit.eval]
    cases ho : C.out with
    | const c => rfl
    | wire idx neg =>
        dsimp only [B2Out.eval]
        have hidx_ne : idx ≠ v := fun h => hno_out neg (by rw [ho, h])
        have hidx_lt : idx < (evalB2Gates C.gates (padInput C.varCount z₀)).length := by
          have hco := hwf.1; rw [ho] at hco
          rw [evalB2Gates_length, padInput_length]
          exact of_decide_eq_true hco
        rw [hall idx hidx_lt hidx_ne]
  exact hflip ((hcomp z₀ hz₀).symm.trans (hev_eq.trans (hcomp z₁ hz₁)))

/-- Extract the unique gate index reading wire `w` when `gateRefCount C w = 1`. -/
theorem gateRefCount_eq_one_exists_unique {C : B2Circuit} {w : Nat}
    (h1 : gateRefCount C w = 1) :
    ∃ j_w, ∃ hj : j_w < C.gates.length,
      ((C.gates[j_w]'hj).lhs = w ∨ (C.gates[j_w]'hj).rhs = w) ∧
      (∀ j (hj' : j < C.gates.length), j ≠ j_w →
        (C.gates[j]'hj').lhs ≠ w ∧ (C.gates[j]'hj').rhs ≠ w) := by
  have hpos : 0 < (C.gates.filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length := by
    dsimp only [gateRefCount] at h1; omega
  obtain ⟨g, hg⟩ := List.length_pos_iff_exists_mem.mp hpos
  obtain ⟨hg_mem, hg_p⟩ := List.mem_filter.mp hg
  obtain ⟨j_w, hj, rfl⟩ := List.mem_iff_getElem.mp hg_mem
  refine ⟨j_w, hj, of_decide_eq_true hg_p, ?_⟩
  intro j hj' hne
  by_contra hread
  have hread' : (C.gates[j]'hj').lhs = w ∨ (C.gates[j]'hj').rhs = w := by
    by_cases hl : (C.gates[j]'hj').lhs = w
    · exact Or.inl hl
    · right; by_contra hr; exact hread ⟨hl, hr⟩
  -- Count at least 2 matching indices j_w ≠ j in C.gates
  have hcount_two : ∀ (a b : Nat) (ha : a < C.gates.length) (hb : b < C.gates.length),
      a < b →
      ((C.gates[a]'ha).lhs = w ∨ (C.gates[a]'ha).rhs = w) →
      ((C.gates[b]'hb).lhs = w ∨ (C.gates[b]'hb).rhs = w) →
      2 ≤ gateRefCount C w := by
    intro a b ha hb hab ha_r hb_r
    have hsp : C.gates = C.gates.take a ++ C.gates[a]'ha :: C.gates.drop (a + 1) := by
      have h := List.take_append_drop a C.gates
      rw [List.drop_eq_getElem_cons ha] at h; exact h.symm
    have hmem_b : C.gates[b]'hb ∈ C.gates.drop (a + 1) := by
      have hb' : b - (a + 1) < (C.gates.drop (a + 1)).length := by rw [List.length_drop]; omega
      let ds := C.gates.drop (a + 1)
      have heq : ds[b - (a + 1)]'hb' = C.gates[b]'hb := by
        dsimp only [ds]; rw [List.getElem_drop]; congr 1; omega
      rw [← heq]; exact List.getElem_mem hb'
    dsimp only [gateRefCount]
    rw [hsp, List.filter_append, List.length_append, List.filter_cons]
    simp only [decide_eq_true ha_r, ↓reduceIte, List.length_cons]
    have hpos_b : 0 < ((C.gates.drop (a + 1)).filter fun g => decide (g.lhs = w ∨ g.rhs = w)).length :=
      List.length_pos_iff_exists_mem.mpr
        ⟨C.gates[b]'hb, List.mem_filter.mpr ⟨hmem_b, decide_eq_true hb_r⟩⟩
    omega
  by_cases hlt : j_w < j
  · have := hcount_two j_w j hj hj' hlt (of_decide_eq_true hg_p) hread'; omega
  · have := hcount_two j j_w hj' hj (by omega) hread' (of_decide_eq_true hg_p); omega

/-- Flip a single bit at coordinate `u` of `z` (when `u < z.length`) changes `bitSum` by `± 1`. -/
theorem bitSum_flip_bit {z : Word} {u : Nat} (hu : u < z.length) :
    bitSum (setBit z u (!(OracleCircuit.lookup z u))) =
      if OracleCircuit.lookup z u then bitSum z - 1 else bitSum z + 1 := by
  have hrec : ∀ (xs : Word) (p : Nat), p < xs.length →
      bitSum (setBit xs p (!(OracleCircuit.lookup xs p))) =
        if OracleCircuit.lookup xs p then bitSum xs - 1 else bitSum xs + 1 := by
    intro xs
    induction xs with
    | nil => intro p hp; simp at hp
    | cons a rest ih =>
        intro p hp
        have hsb_cons : ∀ (b : Bool),
            setBit (a :: rest) 0 b = b :: rest := by
          intro b
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2]
            rw [lookup_setBit (by simpa using hk2) b]
            cases k with
            | zero => simp [OracleCircuit.lookup]
            | succ k' => simp [OracleCircuit.lookup]
        have hsb_succ : ∀ (q : Nat) (b : Bool),
            setBit (a :: rest) (q + 1) b = a :: setBit rest q b := by
          intro q b
          apply List.ext_getElem
          · simp
          · intro k hk1 hk2
            rw [← lookup_eq_getElem hk1, ← lookup_eq_getElem hk2]
            rw [lookup_setBit (by simpa using hk2) b]
            cases k with
            | zero => simp [OracleCircuit.lookup]
            | succ k' =>
                simp only [Nat.add_right_cancel_iff]
                have hlt' : k' < rest.length := by simpa using hk2
                change (if k' = q then b else OracleCircuit.lookup rest k') =
                  OracleCircuit.lookup (setBit rest q b) k'
                rw [lookup_setBit hlt' b]
        cases p with
        | zero =>
            have hlu0 : OracleCircuit.lookup (a :: rest) 0 = a := rfl
            rw [hlu0, hsb_cons]
            cases a
            · simp [bitSum]; omega
            · simp [bitSum]
        | succ q =>
            have hluq : OracleCircuit.lookup (a :: rest) (q + 1) = OracleCircuit.lookup rest q := rfl
            have hq : q < rest.length := by simpa using hp
            rw [hluq, hsb_succ, bitSum, bitSum, ih q hq]
            have hge1 : OracleCircuit.lookup rest q = true → 1 ≤ bitSum rest := by
              intro hqt
              have hsp : rest = rest.take q ++ [true] ++ rest.drop (q + 1) := by
                have h1 := List.take_append_drop q rest
                rw [List.drop_eq_getElem_cons hq] at h1
                have hget : rest[q]'hq = true := by rw [← lookup_eq_getElem hq]; exact hqt
                rw [hget] at h1
                simpa only [List.append_assoc, List.singleton_append] using h1.symm
              conv_rhs => rw [hsp]
              rw [bitSum_append, bitSum_append]; simp [bitSum]; omega
            cases hqval : OracleCircuit.lookup rest q with
            | true =>
                have := hge1 hqval
                cases a
                · simp
                · simp; omega
            | false =>
                cases a
                · simp
                · simp; omega
  exact hrec z u hu

/-- **Full-Dependency Lemma for a `1`-Variable:**
Let `C` be a `WellFormed`, `Reduced`, `IsU2` circuit on `m ≥ 3` variables computing `symFn s`
(`ZwickSpectrum m s`). Suppose input variable `v < m` has unique consumer gate `j_v` (`lhs = v`
with partner `w_v = rhs`, or `rhs = v` with partner `w_v = lhs`), and let `c_blk` be the blocking
value of `g_v.op` on the `w_v` side.
If wire `w_v` is independent of SOME other coordinate `u < m` (`u ≠ v`), then wire `w_v` ALWAYS
evaluates to `!c_blk` on every `m`-bit input! -/
theorem oneVar_partner_const_if_indep {m : Nat} {s : Nat → Bool}
    (hm : 3 ≤ m) (hz : ZwickSpectrum m s) {C : B2Circuit}
    (hwf : C.WellFormed) (hvc : C.varCount = m) (hred : C.Reduced) (hu : C.IsU2)
    (hcomp : ∀ z, z.length = m → C.eval z = symFn s z)
    {v j_v u : Nat} (hv : v < m) (hu_lt : u < m) (huv : u ≠ v)
    (hj : j_v < C.gates.length)
    (hreads : (C.gates[j_v]'hj).lhs = v ∨ (C.gates[j_v]'hj).rhs = v)
    (huniq : ∀ j (hj' : j < C.gates.length), j ≠ j_v →
      (C.gates[j]'hj').lhs ≠ v ∧ (C.gates[j]'hj').rhs ≠ v)
    (hindep :
      let g := C.gates[j_v]'hj
      let w_v := if g.lhs = v then g.rhs else g.lhs
      ∀ z : Word, z.length = m →
        OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount z)) w_v =
        OracleCircuit.lookup (evalB2Gates (C.gates.take j_v)
          (padInput C.varCount (setBit z u (!(OracleCircuit.lookup z u))))) w_v) :
    let g := C.gates[j_v]'hj
    let w_v := if g.lhs = v then g.rhs else g.lhs
    let c_blk := if g.lhs = v then g.op.andFixRightVal else g.op.andFixLeftVal
    ∀ z : Word, z.length = m →
      OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount z)) w_v = !c_blk := by
  intro g w_v c_blk z hzlen
  have hand : g.op.isAndType = true :=
    b2Op_isAndType_of_isU2_not_deg (hu g (List.getElem_mem hj)) (hred j_v hj).1
  have hne_lr : g.lhs ≠ g.rhs := (hred j_v hj).2.1
  have hwv_ne_v : w_v ≠ v := by
    dsimp only [w_v]; split_ifs with hl
    · rw [← hl]; exact hne_lr.symm
    · exact fun h => hl h
  have hno_out : ∀ neg, C.out ≠ .wire v neg := zwickSpectrum_no_out_input hm hz hvc hcomp hv
  have hno_pre_v : ∀ g' ∈ C.gates.take j_v, g'.lhs ≠ v ∧ g'.rhs ≠ v := by
    intro g' hg'
    rcases List.mem_iff_getElem.mp hg' with ⟨i, hi, rfl⟩
    have hi_lt : i < j_v := by rw [List.length_take_of_le (Nat.le_of_lt hj)] at hi; exact hi
    rw [List.getElem_take]; exact huniq i (by omega) (by omega)
  have hw_lt_pre : w_v < m + j_v := by
    have hgwf := hwf.2 ⟨j_v, hj⟩; dsimp only [g, w_v]; split_ifs <;> [exact hvc ▸ hgwf.2; exact hvc ▸ hgwf.1]
  -- Helper: if w_v evaluates to c_blk on x, then symFn s (setBit x v false) = symFn s (setBit x v true)
  have hblk_implies_flat : ∀ x : Word, x.length = m →
      OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount x)) w_v = c_blk →
      s (bitSum (dropBit x v)) = s (bitSum (dropBit x v) + 1) := by
    intro x hxlen hw_eq
    let x₀ := setBit x v false
    let x₁ := setBit x v true
    have hx₀ : x₀.length = m := by simp [x₀, hxlen]
    have hx₁ : x₁.length = m := by simp [x₁, hxlen]
    have hw_same : ∀ b : Bool,
        OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount (setBit x v b))) w_v =
          c_blk := by
      intro b
      rw [← hw_eq]
      symm
      apply evalB2Gates_agree_except_wire v (C.gates.take j_v)
        (padInput C.varCount x) (padInput C.varCount (setBit x v b))
      · rw [padInput_length, padInput_length]
      · rw [padInput_length, hvc]; exact hv
      · exact hno_pre_v
      · intro w hw hne
        rw [padInput_length, hvc] at hw
        rw [padInput_eq_self (hvc ▸ hxlen), padInput_eq_self (by rw [hvc]; simp [hxlen])]
        rw [lookup_setBit (hxlen.symm ▸ hw) b]; simp [hne]
      · rw [evalB2Gates_length, padInput_length, hvc, List.length_take_of_le (Nat.le_of_lt hj)]
        exact hw_lt_pre
      · exact hwv_ne_v
    have hev_eq : C.eval x₀ = C.eval x₁ := by
      apply eval_eq_of_unique_gate_agree hwf (hvc ▸ hv) hj hno_out huniq (hvc ▸ hx₀) (hvc ▸ hx₁)
      · intro w hw hne
        rw [hvc] at hw
        rw [lookup_setBit (hxlen.symm ▸ hw) false, lookup_setBit (hxlen.symm ▸ hw) true]
        simp [hne]
      · dsimp only
        have hgl_v : g.lhs = v →
            g.op.eval (OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount x₀)) g.lhs)
              (OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount x₀)) g.rhs) =
            g.op.eval (OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount x₁)) g.lhs)
              (OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount x₁)) g.rhs) := by
          intro hl
          have hr_eq : g.rhs = w_v := by dsimp only [w_v]; simp [hl]
          have hc_eq : c_blk = g.op.andFixRightVal := by dsimp only [c_blk]; simp [hl]
          rw [hr_eq, hw_same false, hw_same true, hc_eq]
          exact (B2Op.andFixRight_spec hand _).trans (B2Op.andFixRight_spec hand _).symm
        by_cases hl : g.lhs = v
        · exact hgl_v hl
        · have hr : g.rhs = v := hreads.resolve_left hl
          have hl_eq : g.lhs = w_v := by dsimp only [w_v]; simp [hl]
          have hc_eq : c_blk = g.op.andFixLeftVal := by dsimp only [c_blk]; simp [hl]
          rw [hl_eq, hw_same false, hw_same true, hc_eq]
          exact (B2Op.andFixLeft_spec hand _).trans (B2Op.andFixLeft_spec hand _).symm
    have hsym := (hcomp x₀ hx₀).symm.trans (hev_eq.trans (hcomp x₁ hx₁))
    have hset_eq : ∀ b : Bool, setBit x v b = insertBit (dropBit x v) v b := by
      intro b
      have hdl : (dropBit x v).length = m - 1 := by rw [dropBit_length (by omega), hxlen]
      apply List.ext_getElem
      · rw [setBit_length, hxlen, insertBit_length hdl hv]
      · intro i hi1 hi2
        rw [← lookup_eq_getElem hi1, ← lookup_eq_getElem hi2]
        rw [setBit_length, hxlen] at hi1
        rw [lookup_setBit (by omega) b]
        by_cases hiv : i = v
        · subst hiv; simp only [↓reduceIte]; exact (lookup_insertBit_self b (by omega)).symm
        · simp only [hiv, ↓reduceIte]
          rw [lookup_insertBit_other b (by omega) (by omega) hiv]
          dsimp only [dropBit]
          have htk : (x.take v).length = v := by rw [List.length_take]; omega
          have hlt_d : (if i < v then i else i - 1) < (x.take v ++ x.drop (v + 1)).length := by
            rw [List.length_append, htk, List.length_drop]; split_ifs <;> omega
          rw [lookup_eq_getElem hlt_d, lookup_eq_getElem (by omega)]
          by_cases hlt : i < v
          · simp only [hlt, ↓reduceIte]
            rw [List.getElem_append_left (by omega), List.getElem_take]
          · simp only [hlt, ↓reduceIte]
            rw [List.getElem_append_right (by omega), List.getElem_drop]
            congr 1; omega
    dsimp only [x₀, x₁] at hsym
    rw [hset_eq false, hset_eq true] at hsym
    have hdl : (dropBit x v).length = m - 1 := by rw [dropBit_length (by omega), hxlen]
    rw [symFn_insertBit s _ v false (by omega), symFn_insertBit s _ v true (by omega)] at hsym
    simpa only [Bool.false_eq_true, ↓reduceIte, symFn, shiftSpectrum] using hsym
  -- Now prove wire w_v cannot equal c_blk on z (else flipping u yields three equal consecutive spectrum bits!)
  by_contra hne
  have hval : OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount z)) w_v = c_blk := by
    cases h : OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount z)) w_v <;>
      cases hc : c_blk <;> simp_all
  let z' := setBit z u (!(OracleCircuit.lookup z u))
  have hz'len : z'.length = m := by simp [z', hzlen]
  have hval' : OracleCircuit.lookup (evalB2Gates (C.gates.take j_v) (padInput C.varCount z')) w_v = c_blk :=
    (hindep z hzlen).symm.trans hval
  have hflat1 := hblk_implies_flat z hzlen hval
  have hflat2 := hblk_implies_flat z' hz'len hval'
  -- Relate dropBit z' v to flipping bit u' in dropBit z v!
  let u' := if u < v then u else u - 1
  have hdl : (dropBit z v).length = m - 1 := by rw [dropBit_length (by omega), hzlen]
  have hu' : u' < (dropBit z v).length := by dsimp only [u']; rw [hdl]; split_ifs <;> omega
  have hlu_u' : OracleCircuit.lookup (dropBit z v) u' = OracleCircuit.lookup z u := by
    dsimp only [dropBit, u']
    have htk : (z.take v).length = v := by rw [List.length_take]; omega
    have hlt_d : (if u < v then u else u - 1) < (z.take v ++ z.drop (v + 1)).length := by
      rw [List.length_append, htk, List.length_drop]; split_ifs <;> omega
    rw [lookup_eq_getElem hlt_d, lookup_eq_getElem (by omega)]
    by_cases hlt : u < v
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    · simp only [hlt, ↓reduceIte]
      rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
  have hdrop_eq : dropBit z' v = setBit (dropBit z v) u' (!(OracleCircuit.lookup (dropBit z v) u')) := by
    apply List.ext_getElem
    · rw [dropBit_length (by omega), hz'len, setBit_length, hdl]
    · intro i hi1 hi2
      rw [← lookup_eq_getElem hi1, ← lookup_eq_getElem hi2]
      rw [dropBit_length (by omega), hz'len] at hi1
      rw [lookup_setBit (by omega), hlu_u']
      -- Lookup in dropBit z' v at i equals lookup in z' at (if i < v then i else i + 1)
      have hdrop_lu : ∀ (xs : Word) (hx : xs.length = m),
          OracleCircuit.lookup (dropBit xs v) i =
            OracleCircuit.lookup xs (if i < v then i else i + 1) := by
        intro xs hx
        dsimp only [dropBit]
        have htk : (xs.take v).length = v := by rw [List.length_take]; omega
        rw [lookup_eq_getElem (by rw [List.length_append, htk, List.length_drop]; omega)]
        rw [lookup_eq_getElem (by split_ifs <;> omega)]
        by_cases hlt : i < v
        · simp only [hlt, ↓reduceIte]
          rw [List.getElem_append_left (by omega), List.getElem_take]
        · simp only [hlt, ↓reduceIte]
          rw [List.getElem_append_right (by omega), List.getElem_drop]; congr 1; omega
      rw [hdrop_lu z' hz'len, hdrop_lu z hzlen]
      dsimp only [z']
      rw [lookup_setBit (by split_ifs <;> omega)]
      have hiff : (if i < v then i else i + 1) = u ↔ i = u' := by
        dsimp only [u']; split_ifs <;> omega
      by_cases hiu : i = u'
      · have hiu2 : (if i < v then i else i + 1) = u := hiff.mpr hiu
        rw [ite_eq_left_iff.mpr (fun h => absurd hiu2 h), ite_eq_left_iff.mpr (fun h => absurd hiu h)]
      · have hiu2 : (if i < v then i else i + 1) ≠ u := mt hiff.mp hiu
        rw [ite_eq_right_iff.mpr (fun h => absurd h hiu2), ite_eq_right_iff.mpr (fun h => absurd h hiu)]
  rw [hdrop_eq, bitSum_flip_bit hu'] at hflat2
  have hbs_le : bitSum (dropBit z v) ≤ m - 1 := by
    have hle : ∀ xs : Word, bitSum xs ≤ xs.length := fun xs => by
      induction xs with
      | nil => simp [bitSum]
      | cons a rest ih => simp only [bitSum, List.length_cons]; cases a <;> simp <;> omega
    exact hdl ▸ hle (dropBit z v)
  have hbs_lt_if_false : OracleCircuit.lookup (dropBit z v) u' = false →
      bitSum (dropBit z v) ≤ m - 2 := by
    intro huf
    let dz := dropBit z v
    have hdz_len : dz.length = m - 1 := hdl
    have hu'_dz : u' < dz.length := hu'
    have hsp : dz = dz.take u' ++ [false] ++ dz.drop (u' + 1) := by
      have h1 := List.take_append_drop u' dz
      rw [List.drop_eq_getElem_cons hu'_dz] at h1
      have hget : dz[u']'hu'_dz = false := by rw [← lookup_eq_getElem hu'_dz]; exact huf
      rw [hget] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    have hle : ∀ xs : Word, bitSum xs ≤ xs.length := fun xs => by
      induction xs with
      | nil => simp [bitSum]
      | cons a rest ih => simp only [bitSum, List.length_cons]; cases a <;> simp <;> omega
    have h1 := hle (dz.take u')
    have h2 := hle (dz.drop (u' + 1))
    rw [List.length_take] at h1; rw [List.length_drop] at h2
    change bitSum dz ≤ m - 2
    conv_lhs => rw [hsp]
    rw [bitSum_append, bitSum_append]; simp [bitSum]; omega
  have hbs_ge_if_true : OracleCircuit.lookup (dropBit z v) u' = true →
      1 ≤ bitSum (dropBit z v) := by
    intro hut
    let dz := dropBit z v
    have hu'_dz : u' < dz.length := hu'
    have hsp : dz = dz.take u' ++ [true] ++ dz.drop (u' + 1) := by
      have h1 := List.take_append_drop u' dz
      rw [List.drop_eq_getElem_cons hu'_dz] at h1
      have hget : dz[u']'hu'_dz = true := by rw [← lookup_eq_getElem hu'_dz]; exact hut
      rw [hget] at h1
      simpa only [List.append_assoc, List.singleton_append] using h1.symm
    change 1 ≤ bitSum dz
    conv_rhs => rw [hsp]
    rw [bitSum_append, bitSum_append]; simp [bitSum]; omega
  cases hu'v : OracleCircuit.lookup (dropBit z v) u' with
  | true =>
      have hge1 := hbs_ge_if_true hu'v
      simp only [hu'v, ↓reduceIte] at hflat2
      have hk : bitSum (dropBit z v) - 1 + 1 = bitSum (dropBit z v) := by omega
      have h1_eq : s (bitSum (dropBit z v) - 1) = s (bitSum (dropBit z v) - 1 + 1) := hflat2
      have h2_eq : s (bitSum (dropBit z v) - 1 + 1) = s (bitSum (dropBit z v) - 1 + 2) := by
        have hk2 : bitSum (dropBit z v) - 1 + 2 = bitSum (dropBit z v) + 1 := by omega
        rw [hk, hk2]; exact hflat1
      exact hz.1 (bitSum (dropBit z v) - 1) (by omega) ⟨h1_eq, h2_eq⟩
  | false =>
      have hle2 := hbs_lt_if_false hu'v
      simp only [hu'v, Bool.false_eq_true, ↓reduceIte] at hflat2
      exact hz.1 (bitSum (dropBit z v)) (by omega) ⟨hflat1, hflat2⟩

/-- **Two-`1`-Variables Elimination Lemma:**
If a `WellFormed`, `Reduced`, `IsU2` circuit `D` on `m ≥ 3` variables computes `symFn s`
(`ZwickSpectrum m s`) and has TWO distinct variables `v₁ ≠ v₂ < m` with `gateRefCount D v₁ ≤ 1`
and `gateRefCount D v₂ ≤ 1`, then there exists a `WellFormed`, `IsU2` circuit `D_out` on `m`
variables computing `symFn s` with `zwickPotential D_out + 2 ≤ D.size`. -/
theorem two_oneVars_eliminates_two_gates {m : Nat} {s : Nat → Bool}
    (hm : 3 ≤ m) (hz : ZwickSpectrum m s) {D : B2Circuit}
    (hwf : D.WellFormed) (hvc : D.varCount = m) (hred : D.Reduced) (hu : D.IsU2)
    (hcomp : ∀ z, z.length = m → D.eval z = symFn s z)
    {v₁ v₂ : Nat} (hv₁ : v₁ < m) (hv₂ : v₂ < m) (hvne : v₁ ≠ v₂)
    (h1 : gateRefCount D v₁ ≤ 1) (h2 : gateRefCount D v₂ ≤ 1) :
    ∃ D_out : B2Circuit,
      D_out.WellFormed ∧ D_out.varCount = m ∧ D_out.IsU2 ∧
      (∀ z, z.length = m → D_out.eval z = symFn s z) ∧
      zwickPotential D_out + 2 ≤ D.size := by
  have hpos1 := zwickSpectrum_input_gateRefCount_pos hm hz hwf hvc hcomp hv₁
  have hpos2 := zwickSpectrum_input_gateRefCount_pos hm hz hwf hvc hcomp hv₂
  obtain ⟨j₁, hj₁, hreads₁, huniq₁⟩ := gateRefCount_eq_one_exists_unique (by omega : gateRefCount D v₁ = 1)
  obtain ⟨j₂, hj₂, hreads₂, huniq₂⟩ := gateRefCount_eq_one_exists_unique (by omega : gateRefCount D v₂ = 1)
  -- First show j₁ ≠ j₂ (a single gate reading both v₁ and v₂ would be a top gate, so fixing v₂ kills v₁!)
  have hjne : j₁ ≠ j₂ := by
    intro heq
    subst heq
    let g := D.gates[j₁]'hj₁
    have hand : g.op.isAndType = true :=
      b2Op_isAndType_of_isU2_not_deg (hu g (List.getElem_mem hj₁)) (hred j₁ hj₁).1
    have hno_out := zwickSpectrum_no_out_input hm hz hvc hcomp hv₁
    have hglr : (g.lhs = v₁ ∧ g.rhs = v₂) ∨ (g.lhs = v₂ ∧ g.rhs = v₁) := by
      rcases hreads₁ with h1l | h1r <;> rcases hreads₂ with h2l | h2r
      · exact absurd (h1l.symm.trans h2l) hvne
      · exact Or.inl ⟨h1l, h2r⟩
      · exact Or.inr ⟨h2l, h1r⟩
      · exact absurd (h1r.symm.trans h2r) hvne
    -- Fix v₂ to its blocking value bw for g -> C becomes independent of v₁!
    let bw := if g.lhs = v₁ then g.op.andFixRightVal else g.op.andFixLeftVal
    let s' := if bw then shiftSpectrum s else s
    have hz' : ZwickSpectrum (m - 1) s' := by
      dsimp only [s']; split_ifs
      · exact zwickSpectrum_restrict_true hz
      · exact zwickSpectrum_restrict_false hz
    let v₁' := if v₁ < v₂ then v₁ else v₁ - 1
    have hv₁' : v₁' < m - 1 := by dsimp only [v₁']; split_ifs <;> omega
    obtain ⟨z'', hz'', hflip⟩ := zwickSpectrum_depends_on_var (n := m - 1) (by omega) hz' hv₁'
    let z₀ := insertBit (insertBit z'' v₁' false) v₂ bw
    let z₁ := insertBit (insertBit z'' v₁' true) v₂ bw
    have hlf : (insertBit z'' v₁' false).length = m - 1 := insertBit_length hz'' hv₁'
    have hlt : (insertBit z'' v₁' true).length = m - 1 := insertBit_length hz'' hv₁'
    have hz₀ : z₀.length = m := insertBit_length hlf hv₂
    have hz₁ : z₁.length = m := insertBit_length hlt hv₂
    have hv₂_lu : ∀ b, OracleCircuit.lookup (insertBit (insertBit z'' v₁' b) v₂ bw) v₂ = bw :=
      fun b => lookup_insertBit_self bw (by rw [insertBit_length hz'' hv₁']; omega)
    have hno_pre_v₁ : ∀ g' ∈ D.gates.take j₁, g'.lhs ≠ v₁ ∧ g'.rhs ≠ v₁ := by
      intro g' hg'
      rcases List.mem_iff_getElem.mp hg' with ⟨i, hi, rfl⟩
      have hi_lt : i < j₁ := by rw [List.length_take_of_le (Nat.le_of_lt hj₁)] at hi; exact hi
      rw [List.getElem_take]; exact huniq₁ i (by omega) (by omega)
    have hev_eq : D.eval z₀ = D.eval z₁ := by
      apply eval_eq_of_unique_gate_agree hwf (hvc ▸ hv₁) hj₁ hno_out huniq₁ (hvc ▸ hz₀) (hvc ▸ hz₁)
      · intro w hw hne
        rw [hvc] at hw
        by_cases hwu : w = v₂
        · subst hwu; rw [hv₂_lu false, hv₂_lu true]
        · rw [lookup_insertBit_other bw (by omega) (by omega) hwu,
            lookup_insertBit_other bw (by omega) (by omega) hwu]
          let w' := if w < v₂ then w else w - 1
          have hw'_lt : w' < m - 1 := by dsimp only [w']; split_ifs <;> omega
          have hw'_ne : w' ≠ v₁' := by dsimp only [w', v₁']; split_ifs <;> omega
          rw [lookup_insertBit_other false (by omega) (by omega) hw'_ne,
            lookup_insertBit_other true (by omega) (by omega) hw'_ne]
      · dsimp only
        have hpref_v₂ : ∀ x : Word, x.length = m →
            OracleCircuit.lookup (evalB2Gates (D.gates.take j₁) (padInput D.varCount x)) v₂ =
              OracleCircuit.lookup x v₂ := fun x hx => by
          rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hv₂),
            padInput_eq_self (hvc ▸ hx)]
        rcases hglr with ⟨hl, hr⟩ | ⟨hl, hr⟩
        · have hbw : bw = g.op.andFixRightVal := by dsimp only [bw]; simp [hl]
          change g.op.eval _ (OracleCircuit.lookup _ g.rhs) = g.op.eval _ (OracleCircuit.lookup _ g.rhs)
          rw [hr, hpref_v₂ z₀ hz₀, hpref_v₂ z₁ hz₁, hv₂_lu false, hv₂_lu true, hbw]
          exact (B2Op.andFixRight_spec hand _).trans (B2Op.andFixRight_spec hand _).symm
        · have hbw : bw = g.op.andFixLeftVal := by
            dsimp only [bw]; simp [show g.lhs ≠ v₁ by rw [hl]; exact hvne.symm]
          change g.op.eval (OracleCircuit.lookup _ g.lhs) _ = g.op.eval (OracleCircuit.lookup _ g.lhs) _
          rw [hl, hpref_v₂ z₀ hz₀, hpref_v₂ z₁ hz₁, hv₂_lu false, hv₂_lu true, hbw]
          exact (B2Op.andFixLeft_spec hand _).trans (B2Op.andFixLeft_spec hand _).symm
    have hsym := (hcomp z₀ hz₀).symm.trans (hev_eq.trans (hcomp z₁ hz₁))
    dsimp only [z₀, z₁] at hsym
    rw [symFn_insertBit s _ v₂ bw (by omega), symFn_insertBit s _ v₂ bw (by omega)] at hsym
    have hsym' : symFn s' (insertBit z'' v₁' false) = symFn s' (insertBit z'' v₁' true) := by
      dsimp only [s']
      cases hbw : bw
      · simp only [hbw, Bool.false_eq_true, ↓reduceIte] at hsym ⊢; exact hsym
      · simp only [hbw, ↓reduceIte] at hsym ⊢; exact hsym
    exact hflip hsym'
  -- Helper given ordered j_a < j_b
  have hordered : ∀ (va vb ja jb : Nat) (hva : va < m) (hvb : vb < m) (_hne : va ≠ vb)
      (hja : ja < D.gates.length) (hjb : jb < D.gates.length) (hjab : ja < jb),
      ((D.gates[ja]'hja).lhs = va ∨ (D.gates[ja]'hja).rhs = va) →
      (∀ j (hj' : j < D.gates.length), j ≠ ja →
        (D.gates[j]'hj').lhs ≠ va ∧ (D.gates[j]'hj').rhs ≠ va) →
      (∀ j (hj' : j < D.gates.length), j ≠ jb →
        (D.gates[j]'hj').lhs ≠ vb ∧ (D.gates[j]'hj').rhs ≠ vb) →
      ∃ D_out : B2Circuit,
        D_out.WellFormed ∧ D_out.varCount = m ∧ D_out.IsU2 ∧
        (∀ z, z.length = m → D_out.eval z = symFn s z) ∧
        zwickPotential D_out + 2 ≤ D.size := by
    intro va vb ja jb hva hvb hne hja hjb hjab hra hunqa hunqb
    let ga := D.gates[ja]'hja
    let wa := if ga.lhs = va then ga.rhs else ga.lhs
    let c_blk := if ga.lhs = va then ga.op.andFixRightVal else ga.op.andFixLeftVal
    have hwa_ne_vb : wa ≠ vb := by
      have hgb := hunqb ja hja (by omega)
      dsimp only [wa, ga]; split_ifs <;> [exact hgb.2; exact hgb.1]
    have hwa_lt : wa < m + ja := by
      have hwf_a := hwf.2 ⟨ja, hja⟩
      dsimp only [wa, ga]; split_ifs <;> [exact hvc ▸ hwf_a.2; exact hvc ▸ hwf_a.1]
    have hindep : ∀ z : Word, z.length = m →
        OracleCircuit.lookup (evalB2Gates (D.gates.take ja) (padInput D.varCount z)) wa =
        OracleCircuit.lookup (evalB2Gates (D.gates.take ja)
          (padInput D.varCount (setBit z vb (!(OracleCircuit.lookup z vb))))) wa := by
      intro z hzlen
      apply evalB2Gates_agree_except_wire vb (D.gates.take ja)
        (padInput D.varCount z) (padInput D.varCount (setBit z vb (!(OracleCircuit.lookup z vb))))
      · rw [padInput_length, padInput_length]
      · rw [padInput_length, hvc]; exact hvb
      · intro g' hg'
        rcases List.mem_iff_getElem.mp hg' with ⟨i, hi, rfl⟩
        have hi_lt : i < ja := by rw [List.length_take_of_le (Nat.le_of_lt hja)] at hi; exact hi
        rw [List.getElem_take]; exact hunqb i (by omega) (by omega)
      · intro w hw hwu
        rw [padInput_length, hvc] at hw
        rw [padInput_eq_self (hvc ▸ hzlen), padInput_eq_self (by rw [hvc]; simp [hzlen])]
        rw [lookup_setBit (hzlen.symm ▸ hw) _]; simp [hwu]
      · rw [evalB2Gates_length, padInput_length, hvc, List.length_take_of_le (Nat.le_of_lt hja)]
        exact hwa_lt
      · exact hwa_ne_vb
    have hconst := oneVar_partner_const_if_indep hm hz hwf hvc hred hu hcomp hva hvb hne.symm
      hja hra hunqa hindep
    -- wa cannot be an input variable (< m), since an input variable takes both false and true!
    have hwa_ge : m ≤ wa := by
      by_contra hlt
      have hwa_m : wa < m := by omega
      let zf := setBit (List.replicate m false) wa c_blk
      have hzf_len : zf.length = m := by simp [zf]
      have h1 := hconst zf hzf_len
      rw [evalB2Gates_prefix _ _ (by rw [padInput_length, hvc]; exact hwa_m),
        padInput_eq_self (hvc ▸ hzf_len)] at h1
      dsimp only [zf] at h1
      rw [lookup_setBit (by simp; exact hwa_m) c_blk] at h1
      have hite : (if wa = wa then c_blk else OracleCircuit.lookup (List.replicate m false) wa) = c_blk := by
        simp
      rw [hite] at h1
      have hne_not : ∀ b : Bool, b ≠ !b := fun b => by cases b <;> decide
      exact hne_not c_blk h1
    let k := wa - m
    have hk_lt_ja : k < ja := by omega
    have hk_lt : k < D.gates.length := by omega
    have hwa_eq : D.varCount + k = wa := by omega
    -- Remove gate k replacing it with .const (!c_blk)
    have hrep_valid : (B2Out.const (!c_blk)).valid (D.varCount + k) = true := rfl
    have hrep_eval : ∀ z : Word, z.length = D.varCount →
        (B2Out.const (!c_blk)).eval (evalB2Gates (D.gates.take k) (padInput D.varCount z)) =
        (D.gates[k]'hk_lt).op.eval
          (OracleCircuit.lookup (evalB2Gates (D.gates.take k) (padInput D.varCount z))
            (D.gates[k]'hk_lt).lhs)
          (OracleCircuit.lookup (evalB2Gates (D.gates.take k) (padInput D.varCount z))
            (D.gates[k]'hk_lt).rhs) := by
      intro z hzlen
      have hz_m : z.length = m := hvc ▸ hzlen
      have h1 := hconst z hz_m
      -- Show lookup in evalB2Gates (D.gates.take ja) at wa = m + k equals gate k's eval!
      have hsp : D.gates.take ja =
          (D.gates.take k ++ [D.gates[k]'hk_lt]) ++ (D.gates.take ja).drop (k + 1) := by
        have h1 := List.take_append_drop k (D.gates.take ja)
        have hk_tk : k < (D.gates.take ja).length := by
          rw [List.length_take_of_le (Nat.le_of_lt hja)]; exact hk_lt_ja
        rw [List.drop_eq_getElem_cons hk_tk, List.take_take, Nat.min_eq_left (Nat.le_of_lt hk_lt_ja),
          List.getElem_take] at h1
        simpa only [List.append_assoc, List.singleton_append] using h1.symm
      have hwa_lt_pfx : wa < (evalB2Gates (D.gates.take k ++ [D.gates[k]'hk_lt])
          (padInput D.varCount z)).length := by
        rw [evalB2Gates_append, evalB2Gates_length, evalB2Gates_length, padInput_length, hvc,
          List.length_take_of_le (Nat.le_of_lt hk_lt), List.length_singleton]
        omega
      rw [hsp, evalB2Gates_append, evalB2Gates_prefix _ _ hwa_lt_pfx,
        evalB2Gates_append] at h1
      let pk := evalB2Gates (D.gates.take k) (padInput D.varCount z)
      have hpk_len : pk.length = wa := by
        dsimp only [pk]; rw [evalB2Gates_length, padInput_length, hvc,
          List.length_take_of_le (Nat.le_of_lt hk_lt)]; omega
      change OracleCircuit.lookup (pk ++ [(D.gates[k]'hk_lt).op.eval
        (OracleCircuit.lookup pk (D.gates[k]'hk_lt).lhs)
        (OracleCircuit.lookup pk (D.gates[k]'hk_lt).rhs)]) wa = !c_blk at h1
      rw [lookup_append_singleton_eq hpk_len] at h1
      exact h1.symm
    let D₁ := D.removeGate k (.const (!c_blk))
    have hwf₁ : D₁.WellFormed := D.removeGate_wellFormed hwf hk_lt hrep_valid
    have hvc₁ : D₁.varCount = m := hvc
    have hu₁ : D₁.EveryNonDegenerateIsU2 :=
      D.removeGate_everyNonDeg_isU2 (D.isU2_implies_everyNonDeg hu) hk_lt (.const (!c_blk))
    have hcomp₁ : ∀ z, z.length = m → D₁.eval z = symFn s z := fun z hzlen => by
      rw [D.removeGate_eval hwf hk_lt hrep_valid hrep_eval z (hvc ▸ hzlen)]
      exact hcomp z hzlen
    have hreads_wa : (D.gates[ja]'hja).lhs = D.varCount + k ∨ (D.gates[ja]'hja).rhs = D.varCount + k := by
      rw [hwa_eq]; dsimp only [wa, ga]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
    have hnd_drop := D.nonDegenerateCount_removeGate_const_reads hk_lt hk_lt_ja hja (!c_blk)
      (hred ja hja).1 hreads_wa
    rw [(hred k hk_lt).1] at hnd_drop
    simp only [Bool.false_eq_true, ↓reduceIte] at hnd_drop
    let D_out := D₁.simplify
    refine ⟨D_out, D₁.simplify_wellFormed hwf₁, D₁.simplify_varCount.trans hvc₁,
      D₁.simplify_isU2 hu₁, fun z hzlen => by
        rw [D₁.simplify_eval hwf₁ (hvc₁ ▸ hzlen)]; exact hcomp₁ z hzlen, ?_⟩
    have h1 := zwickPotential_le_size D_out
    have h2 : D_out.size ≤ D₁.nonDegenerateCount := D₁.simplify_size_le_nonDegenerate
    have h3 := D.nonDegenerateCount_le_size
    change D₁.nonDegenerateCount + 1 + 1 ≤ D.nonDegenerateCount at hnd_drop
    omega
  by_cases hlt : j₁ < j₂
  · exact hordered v₁ v₂ j₁ j₂ hv₁ hv₂ hvne hj₁ hj₂ hlt hreads₁ huniq₁ huniq₂
  · exact hordered v₂ v₁ j₂ j₁ hv₂ hv₁ hvne.symm hj₂ hj₁ (by omega) hreads₂ huniq₂ huniq₁

/-! ## Section 8: `1`-Var and `2`-Var Preservation-or-Drop Lemmas under `simplify` -/

/-- Helper: when `C.simplifyStep = some C'`, expose the gate index `k` and replacement `rep`
producing `C' = C.removeGate k rep`. -/
theorem simplifyStep_eq_some_cases {C C' : B2Circuit} (hstep : C.simplifyStep = some C') :
    ∃ k, ∃ hk : k < C.gates.length,
      ((C.gates[k]'hk).op.isDegenerate = true ∧ C' = C.removeGate k (C.gates[k]'hk).toOut) ∨
      ((C.gates[k]'hk).op.isDegenerate = false ∧ (C.gates[k]'hk).lhs = (C.gates[k]'hk).rhs ∧
        C' = C.removeGate k (B2Gate.mk (C.gates[k]'hk).op.diagOp (C.gates[k]'hk).lhs
          (C.gates[k]'hk).rhs).toOut) ∨
      ((C.gates[k]'hk).op.isDegenerate = false ∧ (C.gates[k]'hk).lhs ≠ (C.gates[k]'hk).rhs ∧
        wireUses C (C.varCount + k) = 0 ∧ C' = C.removeGate k (.const false)) := by
  dsimp only [B2Circuit.simplifyStep] at hstep
  split at hstep
  · cases hstep
  · rename_i k hfind
    have hk : k < C.gates.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hp := List.find?_some hfind
    rw [List.getElem?_eq_getElem hk] at hstep hp
    dsimp only at hstep hp
    have hor := of_decide_eq_true hp
    refine ⟨k, hk, ?_⟩
    by_cases hdeg : (C.gates[k]'hk).op.isDegenerate = true
    · simp only [hdeg, ↓reduceIte, Option.some.injEq] at hstep
      exact Or.inl ⟨hdeg, hstep.symm⟩
    · have hnd : (C.gates[k]'hk).op.isDegenerate = false := Bool.eq_false_iff.mpr hdeg
      by_cases hlr : (C.gates[k]'hk).lhs = (C.gates[k]'hk).rhs
      · simp only [hnd, hlr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        refine Or.inr (Or.inl ⟨hnd, hlr, ?_⟩)
        rw [← hstep]
        congr 1
        dsimp only [B2Gate.toOut]
        rw [hlr]
      · simp only [hnd, hlr, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hstep
        have hun : wireUses C (C.varCount + k) = 0 := by
          rcases hor with h | h | h
          · exact absurd h hdeg
          · exact absurd h hlr
          · exact h
        exact Or.inr (Or.inr ⟨hnd, hlr, hun, by simpa [B2Circuit.dropUnusedGate] using hstep.symm⟩)

/-- When `D.simplifyStep = none`, `D.simplify = D`. -/
theorem simplify_eq_self_of_none {D : B2Circuit} (h : D.simplifyStep = none) :
    D.simplify = D := by
  dsimp only [B2Circuit.simplify]
  cases hlen : D.gates.length with
  | zero => rfl
  | succ k => simp [B2Circuit.simplifyFuel, h]

/-- When `D.simplifyStep = some D'`, `D.simplify = D'.simplify`. -/
theorem simplify_eq_of_step {D D' : B2Circuit} (h : D.simplifyStep = some D') :
    D.simplify = D'.simplify := by
  have hsz := (D.simplifyStep_spec h).2.1
  dsimp only [B2Circuit.simplify, B2Circuit.size] at hsz ⊢
  rw [← hsz]
  simp [B2Circuit.simplifyFuel, h]

/-- Helper: on a `Reduced` circuit `D`, `D.size = D.nonDegenerateCount`. -/
theorem size_eq_nonDegenerateCount_of_reduced {D : B2Circuit} (hred : D.Reduced) :
    D.size = D.nonDegenerateCount := by
  apply Nat.le_antisymm
  · dsimp only [B2Circuit.size, B2Circuit.nonDegenerateCount]
    rw [List.filter_eq_self.mpr]
    intro g hg
    rcases List.mem_iff_getElem.mp hg with ⟨j, hj, rfl⟩
    simp only [(hred j hj).1, Bool.not_false]
  · exact D.nonDegenerateCount_le_size

/-- Helper: preserving `CleanOneVar` across `removeGate k rep` when no non-degenerate gate after `k`
flips to degenerate and `rep ≠ .wire v _`. -/
theorem cleanOneVar_removeGate_of_no_flip {D : B2Circuit} {k v : Nat}
    (hk : k < D.gates.length) (hclean : CleanOneVar D v)
    {rep : B2Out} (hrep : ∀ neg, rep ≠ .wire v neg)
    (hno_flip : ∀ g ∈ D.gates.drop (k + 1), g.op.isDegenerate = false →
      (substWireInGate (D.varCount + k) rep g).op.isDegenerate = false) :
    CleanOneVar (D.removeGate k rep) v := by
  rcases hclean with ⟨hv, hout, hnd, hdeg⟩
  refine ⟨hv, substWireInOut_ne_wire (by omega) hrep hout,
    Nat.le_trans (ndGateRefCount_removeGate_le D hk hv hrep) hnd, ?_⟩
  intro g' hg' hdg'
  dsimp only [B2Circuit.removeGate] at hg'
  rcases List.mem_append.mp hg' with htake | hmap
  · exact hdeg g' (List.mem_of_mem_take htake) hdg'
  · rcases List.mem_map.mp hmap with ⟨g, hg_drop, rfl⟩
    have hdg : g.op.isDegenerate = true := by
      cases h : g.op.isDegenerate with
      | true => rfl
      | false =>
          have hnf := hno_flip g hg_drop h
          rw [hnf] at hdg'; cases hdg'
    exact substWireInGate_toOut_ne_wire (by omega) hdg hrep
      (hdeg g (List.mem_of_mem_drop hg_drop) hdg)

/-- Helper: preserving `CleanOneVar` across `removeGate k rep` when at most one non-degenerate gate
image `g₁'` flips to degenerate and `g₁'.toOut ≠ .wire v _`. -/
theorem cleanOneVar_removeGate_of_one_flip {D : B2Circuit} {k v : Nat}
    (hk : k < D.gates.length) (hclean : CleanOneVar D v)
    {rep : B2Out} (hrep : ∀ neg, rep ≠ .wire v neg)
    {g₁' : B2Gate} (hg₁'_ne : ∀ neg, g₁'.toOut ≠ .wire v neg)
    (huniq_flip : ∀ g ∈ D.gates.drop (k + 1), g.op.isDegenerate = false →
      (substWireInGate (D.varCount + k) rep g).op.isDegenerate = true →
        substWireInGate (D.varCount + k) rep g = g₁') :
    CleanOneVar (D.removeGate k rep) v := by
  rcases hclean with ⟨hv, hout, hnd, hdeg⟩
  refine ⟨hv, substWireInOut_ne_wire (by omega) hrep hout,
    Nat.le_trans (ndGateRefCount_removeGate_le D hk hv hrep) hnd, ?_⟩
  intro g' hg' hdg'
  dsimp only [B2Circuit.removeGate] at hg'
  rcases List.mem_append.mp hg' with htake | hmap
  · exact hdeg g' (List.mem_of_mem_take htake) hdg'
  · rcases List.mem_map.mp hmap with ⟨g, hg_drop, rfl⟩
    cases h : g.op.isDegenerate with
    | true =>
        exact substWireInGate_toOut_ne_wire (by omega) h hrep
          (hdeg g (List.mem_of_mem_drop hg_drop) h)
    | false =>
        rw [huniq_flip g hg_drop h hdg']
        exact hg₁'_ne

/-- **1-Var Preservation-or-Drop Lemma under `simplify`:**
If `D` is well-formed and satisfies `CleanOneVar D v`, then
`zwickPotential D.simplify ≤ D.nonDegenerateCount - 1`. -/
theorem simplify_cleanOneVar_bound :
    ∀ (sz : Nat) (D : B2Circuit), D.gates.length ≤ sz →
      D.WellFormed → ∀ v : Nat, CleanOneVar D v →
      zwickPotential D.simplify ≤ D.nonDegenerateCount - 1 := by
  intro sz
  induction sz with
  | zero =>
      intro D hsz _ v _
      have hnil : D.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hsimp : D.simplify.size = 0 := by
        have h1 := D.simplify_size_le
        dsimp only [B2Circuit.size] at h1 ⊢; rw [hnil, List.length_nil] at h1; omega
      have hzp := zwickPotential_le_size D.simplify
      omega
  | succ m ih =>
      intro D hsz hwf v hclean
      cases hstep : D.simplifyStep with
      | none =>
          rw [simplify_eq_self_of_none hstep]
          have hred := D.simplifyStep_none_reduced hstep
          have hsz_eq := size_eq_nonDegenerateCount_of_reduced hred
          have href : gateRefCount D v ≤ 1 := by
            rw [← ndGateRefCount_eq_gateRefCount_of_reduced hred v]; exact hclean.2.2.1
          have h1v : hasOneVar D = 1 :=
            (hasOneVar_eq_one_iff D).mpr ⟨v, hclean.1, href⟩
          dsimp only [zwickPotential]; rw [h1v, hsz_eq]
      | some D' =>
          rw [simplify_eq_of_step hstep]
          rcases D.simplifyStep_spec hstep with ⟨hvc', hsz', _, hwf_ev, _⟩
          have hwf' : D'.WellFormed := (hwf_ev hwf).1
          have hlen' : D'.gates.length ≤ m := by dsimp only [B2Circuit.size] at hsz'; omega
          rcases simplifyStep_eq_some_cases hstep with ⟨k, hk, hbr1 | hbr2 | hbr3⟩
          · -- Branch 1: gate k is degenerate, D' = D.removeGate k (D.gates[k]).toOut
            rcases hbr1 with ⟨hdeg_k, rfl⟩
            have hrep_ne : ∀ neg, (D.gates[k]'hk).toOut ≠ .wire v neg :=
              hclean.2.2.2 _ (List.getElem_mem hk) hdeg_k
            have htri := removeGate_nonDeg_trichotomy D hk (D.gates[k]'hk).toOut
            simp only [hdeg_k, ↓reduceIte, Nat.add_zero] at htri
            rcases htri with ⟨hno_flip, hnd_le⟩ | ⟨_, hnd_drop1⟩ | hnd_drop2
            · have hclean' := cleanOneVar_removeGate_of_no_flip hk hclean hrep_ne hno_flip
              have hih := ih _ hlen' hwf' v hclean'
              omega
            · have h1 := zwickPotential_le_size (D.removeGate k (D.gates[k]'hk).toOut).simplify
              have h2 := (D.removeGate k (D.gates[k]'hk).toOut).simplify_size_le_nonDegenerate
              omega
            · have h1 := zwickPotential_le_size (D.removeGate k (D.gates[k]'hk).toOut).simplify
              have h2 := (D.removeGate k (D.gates[k]'hk).toOut).simplify_size_le_nonDegenerate
              omega
          · -- Branch 2: gate k is non-degenerate & self-wired -> nonDeg drops by ≥ 1 immediately!
            rcases hbr2 with ⟨hnd_k, _, rfl⟩
            have hdrop := D.nonDegenerateCount_removeGate_le hk
              (B2Gate.mk (D.gates[k]'hk).op.diagOp (D.gates[k]'hk).lhs (D.gates[k]'hk).rhs).toOut
            simp only [hnd_k, Bool.false_eq_true, ↓reduceIte] at hdrop
            have h1 := zwickPotential_le_size
              (D.removeGate k (B2Gate.mk (D.gates[k]'hk).op.diagOp (D.gates[k]'hk).lhs
                (D.gates[k]'hk).rhs).toOut).simplify
            have h2 := (D.removeGate k (B2Gate.mk (D.gates[k]'hk).op.diagOp (D.gates[k]'hk).lhs
              (D.gates[k]'hk).rhs).toOut).simplify_size_le_nonDegenerate
            omega
          · -- Branch 3: gate k is non-degenerate & unused -> nonDeg drops by ≥ 1 immediately!
            rcases hbr3 with ⟨hnd_k, _, _, rfl⟩
            have hdrop := D.nonDegenerateCount_removeGate_le hk (.const false)
            simp only [hnd_k, Bool.false_eq_true, ↓reduceIte] at hdrop
            have h1 := zwickPotential_le_size (D.removeGate k (.const false)).simplify
            have h2 := (D.removeGate k (.const false)).simplify_size_le_nonDegenerate
            omega

/-- **2-Var Preservation-or-Drop Lemma under `simplify`:**
If `D` is well-formed on `m ≥ 3` variables with `EveryNonDegenerateIsU2`, computes `symFn s`
(`ZwickSpectrum m s`), and has TWO distinct variables `v₁ ≠ v₂` satisfying `CleanOneVar D v₁` and
`CleanOneVar D v₂`, then there exists a well-formed `IsU2` circuit `D_out` on `m` variables
computing `symFn s` with `zwickPotential D_out ≤ D.nonDegenerateCount - 2`. -/
theorem simplify_twoCleanOneVars_bound {m : Nat} {s : Nat → Bool}
    (hm : 3 ≤ m) (hz : ZwickSpectrum m s) :
    ∀ (sz : Nat) (D : B2Circuit), D.gates.length ≤ sz →
      D.WellFormed → D.varCount = m → D.EveryNonDegenerateIsU2 →
      (∀ z, z.length = m → D.eval z = symFn s z) →
      ∀ v₁ v₂ : Nat, v₁ ≠ v₂ → CleanOneVar D v₁ → CleanOneVar D v₂ →
      ∃ D_out : B2Circuit,
        D_out.WellFormed ∧ D_out.varCount = m ∧ D_out.IsU2 ∧
        (∀ z, z.length = m → D_out.eval z = symFn s z) ∧
        zwickPotential D_out ≤ D.nonDegenerateCount - 2 := by
  intro sz
  induction sz with
  | zero =>
      intro D hsz hwf hvc hu hcomp _ _ _ _ _
      have hnil : D.gates = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hred : D.Reduced := fun j hj => by rw [hnil] at hj; exact absurd hj (Nat.not_lt_zero j)
      have hpos := zwickSpectrum_u2_size_pos (n := m) (by omega) hz
        ⟨D, hvc, hwf, D.reduced_implies_isU2 hred hu⟩ hcomp
      dsimp only [U2Circuit.size, B2Circuit.size] at hpos; rw [hnil] at hpos; simp at hpos
  | succ fuel ih =>
      intro D hsz hwf hvc hu hcomp v₁ v₂ hvne hc₁ hc₂
      -- Helper to return D'.simplify directly when nonDeg already dropped enough
      have ret_simp : ∀ (D' : B2Circuit),
          D'.WellFormed → D'.varCount = m → D'.EveryNonDegenerateIsU2 →
          (∀ z, z.length = m → D'.eval z = symFn s z) →
          zwickPotential D'.simplify ≤ D.nonDegenerateCount - 2 →
          ∃ D_out : B2Circuit,
            D_out.WellFormed ∧ D_out.varCount = m ∧ D_out.IsU2 ∧
            (∀ z, z.length = m → D_out.eval z = symFn s z) ∧
            zwickPotential D_out ≤ D.nonDegenerateCount - 2 := by
        intro D' hwf' hvc' hu' hcomp' hbound
        exact ⟨D'.simplify, D'.simplify_wellFormed hwf', D'.simplify_varCount.trans hvc',
          D'.simplify_isU2 hu', fun z hzlen => by
            rw [D'.simplify_eval hwf' (hvc' ▸ hzlen)]; exact hcomp' z hzlen, hbound⟩
      cases hstep : D.simplifyStep with
      | none =>
          have hred := D.simplifyStep_none_reduced hstep
          have hu_all : D.IsU2 := D.reduced_implies_isU2 hred hu
          have hsz_eq := size_eq_nonDegenerateCount_of_reduced hred
          have href1 : gateRefCount D v₁ ≤ 1 := by
            rw [← ndGateRefCount_eq_gateRefCount_of_reduced hred v₁]; exact hc₁.2.2.1
          have href2 : gateRefCount D v₂ ≤ 1 := by
            rw [← ndGateRefCount_eq_gateRefCount_of_reduced hred v₂]; exact hc₂.2.2.1
          obtain ⟨D_out, hwf_o, hvc_o, hu_o, hcomp_o, hbound_o⟩ :=
            two_oneVars_eliminates_two_gates hm hz hwf hvc hred hu_all hcomp
              (hvc ▸ hc₁.1) (hvc ▸ hc₂.1) hvne href1 href2
          exact ⟨D_out, hwf_o, hvc_o, hu_o, hcomp_o, by omega⟩
      | some D' =>
          rcases D.simplifyStep_spec hstep with ⟨hvc', hsz', _, hwf_ev, hu'⟩
          rcases hwf_ev hwf with ⟨hwf', hev'⟩
          have hvc'_m : D'.varCount = m := hvc'.trans hvc
          have hu'_nd : D'.EveryNonDegenerateIsU2 := hu' hu
          have hcomp' : ∀ z, z.length = m → D'.eval z = symFn s z := fun z hzlen =>
            (hev' z (hvc ▸ hzlen)).trans (hcomp z hzlen)
          have hlen' : D'.gates.length ≤ fuel := by dsimp only [B2Circuit.size] at hsz'; omega
          -- Helper: for any single B2Out `o`, at least one of v₁ ≠ v₂ is NOT `o`
          have pick_ne : ∀ o : B2Out, (∀ neg, o ≠ .wire v₁ neg) ∨ (∀ neg, o ≠ .wire v₂ neg) := by
            intro o
            cases o with
            | const c => left; intro neg h; cases h
            | wire w sgn =>
                by_cases h1 : w = v₁
                · right; intro neg h; cases h; exact hvne h1.symm
                · left; intro neg h; cases h; exact h1 rfl
          rcases simplifyStep_eq_some_cases hstep with ⟨k, hk, hbr1 | hbr2 | hbr3⟩
          · -- Branch 1: gate k is degenerate
            rcases hbr1 with ⟨hdeg_k, hD'_eq⟩
            subst hD'_eq
            have hrep1 : ∀ neg, (D.gates[k]'hk).toOut ≠ .wire v₁ neg :=
              hc₁.2.2.2 _ (List.getElem_mem hk) hdeg_k
            have hrep2 : ∀ neg, (D.gates[k]'hk).toOut ≠ .wire v₂ neg :=
              hc₂.2.2.2 _ (List.getElem_mem hk) hdeg_k
            have htri := removeGate_nonDeg_trichotomy D hk (D.gates[k]'hk).toOut
            simp only [hdeg_k, ↓reduceIte, Nat.add_zero] at htri
            rcases htri with ⟨hno_flip, hnd_le⟩ | ⟨⟨g₁, _, _, _, huniq_f⟩, hnd_drop1⟩ | hnd_drop2
            · -- 0 flips: both CleanOneVar survive -> recurse!
              have hc₁' := cleanOneVar_removeGate_of_no_flip hk hc₁ hrep1 hno_flip
              have hc₂' := cleanOneVar_removeGate_of_no_flip hk hc₂ hrep2 hno_flip
              obtain ⟨D_out, h1, h2, h3, h4, h5⟩ :=
                ih _ hlen' hwf' hvc'_m hu'_nd hcomp' v₁ v₂ hvne hc₁' hc₂'
              exact ⟨D_out, h1, h2, h3, h4, by omega⟩
            · -- 1 flip (unique image g₁'): at least one of v₁, v₂ avoids g₁'.toOut -> 1-Var Lemma!
              let g₁' := substWireInGate (D.varCount + k) (D.gates[k]'hk).toOut g₁
              rcases pick_ne g₁'.toOut with hne1 | hne2
              · have hc₁' := cleanOneVar_removeGate_of_one_flip hk hc₁ hrep1 hne1 huniq_f
                have h1 := simplify_cleanOneVar_bound _ _ (Nat.le_refl _) hwf' v₁ hc₁'
                exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' (by omega)
              · have hc₂' := cleanOneVar_removeGate_of_one_flip hk hc₂ hrep2 hne2 huniq_f
                have h2 := simplify_cleanOneVar_bound _ _ (Nat.le_refl _) hwf' v₂ hc₂'
                exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' (by omega)
            · -- ≥ 2 flips -> direct win!
              have h1 := zwickPotential_le_size (D.removeGate k (D.gates[k]'hk).toOut).simplify
              have h2 := (D.removeGate k (D.gates[k]'hk).toOut).simplify_size_le_nonDegenerate
              exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' (by omega)
          · -- Branch 2: gate k is non-degenerate & self-wired (d₀ = 1)
            rcases hbr2 with ⟨hnd_k, _, hD'_eq⟩
            subst hD'_eq
            let rep := (B2Gate.mk (D.gates[k]'hk).op.diagOp (D.gates[k]'hk).lhs
              (D.gates[k]'hk).rhs).toOut
            have htri := removeGate_nonDeg_trichotomy D hk rep
            simp only [hnd_k, Bool.false_eq_true, ↓reduceIte] at htri
            rcases htri with ⟨hno_flip, hnd_drop1⟩ | ⟨_, hnd_drop2⟩ | hnd_drop3
            · -- d₀ = 1 and 0 flips: pick whichever of v₁, v₂ avoids rep -> 1-Var Lemma!
              rcases pick_ne rep with hne1 | hne2
              · have hc₁' := cleanOneVar_removeGate_of_no_flip hk hc₁ hne1 hno_flip
                have h1 := simplify_cleanOneVar_bound _ (D.removeGate k rep) (Nat.le_refl _) hwf' v₁ hc₁'
                have hle : zwickPotential (D.removeGate k rep).simplify ≤ D.nonDegenerateCount - 2 := by
                  omega
                exact ret_simp (D.removeGate k rep) hwf' hvc'_m hu'_nd hcomp' hle
              · have hc₂' := cleanOneVar_removeGate_of_no_flip hk hc₂ hne2 hno_flip
                have h2 := simplify_cleanOneVar_bound _ (D.removeGate k rep) (Nat.le_refl _) hwf' v₂ hc₂'
                have hle : zwickPotential (D.removeGate k rep).simplify ≤ D.nonDegenerateCount - 2 := by
                  omega
                exact ret_simp (D.removeGate k rep) hwf' hvc'_m hu'_nd hcomp' hle
            · have h1 := zwickPotential_le_size (D.removeGate k rep).simplify
              have h2 := (D.removeGate k rep).simplify_size_le_nonDegenerate
              have hle : zwickPotential (D.removeGate k rep).simplify ≤ D.nonDegenerateCount - 2 := by
                omega
              exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' hle
            · have h1 := zwickPotential_le_size (D.removeGate k rep).simplify
              have h2 := (D.removeGate k rep).simplify_size_le_nonDegenerate
              have hle : zwickPotential (D.removeGate k rep).simplify ≤ D.nonDegenerateCount - 2 := by
                omega
              exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' hle
          · -- Branch 3: gate k is non-degenerate & unused (d₀ = 1, rep = .const false)
            rcases hbr3 with ⟨hnd_k, _, _, hD'_eq⟩
            subst hD'_eq
            have htri := removeGate_nonDeg_trichotomy D hk (.const false)
            simp only [hnd_k, Bool.false_eq_true, ↓reduceIte] at htri
            rcases htri with ⟨hno_flip, hnd_drop1⟩ | ⟨_, hnd_drop2⟩ | hnd_drop3
            · have hconst_ne : ∀ neg, B2Out.const false ≠ .wire v₁ neg := fun _ h => by cases h
              have hc₁' := cleanOneVar_removeGate_of_no_flip hk hc₁ hconst_ne hno_flip
              have h1 := simplify_cleanOneVar_bound _ _ (Nat.le_refl _) hwf' v₁ hc₁'
              exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' (by omega)
            · have h1 := zwickPotential_le_size (D.removeGate k (.const false)).simplify
              have h2 := (D.removeGate k (.const false)).simplify_size_le_nonDegenerate
              exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' (by omega)
            · have h1 := zwickPotential_le_size (D.removeGate k (.const false)).simplify
              have h2 := (D.removeGate k (.const false)).simplify_size_le_nonDegenerate
              exact ret_simp _ hwf' hvc'_m hu'_nd hcomp' (by omega)

end PNP.Zwick91

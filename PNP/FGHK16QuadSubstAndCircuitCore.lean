/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NearMaxCircuitAndLinearBounds

/-!
# Find–Golovnev–Hirsch–Kulikov (`2016`) Circuit Model, Quadratic Substitutions & Dispersers

First module of the four-module formalization of Magnus Gausdal Find, Alexander Golovnev,
Edward A. Hirsch, and Alexander S. Kulikov, *"A Better-Than-`3n` Lower Bound for the Circuit
Complexity of an Explicit Function"*, *Proceedings of the 57th Annual IEEE Symposium on Foundations
of Computer Science (FOCS 2016)*, pp. 89–98, `doi:10.1109/focs.2016.19`.

## Main Definitions and Results

1. **Full-Basis `B_2` Gate Classification & Algebraic Identities (Section 1):**
   - `B2OpClass` (`const`, `unary`, `xorType`, `andType`) partitions all `16` binary Boolean
     operations (`2 + 4 + 2 + 8 = 16`), with exact blocking-output constant `andBlockedOutVal`,
     canonical signed-`AND` / `XOR` representations, triangle-compression closure
     (`composeTriLeft`, `composeTriRight`), and parallel-gate affine annihilation.
2. **Constructive `GF(2)` Linear Forms & Row-Dependence Elimination (Section 2):**
   - `dotMod2`, `zeroWord`, `unitWord`, `wordXor` algebra, and `gf2_row_dep_of_more_rows`:
     any `m` homogeneous linear functionals on `m - 1` Boolean variables have a non-empty subset
     summing to zero, supporting redundant-equation deletion in cyclic linear layers.
3. **Quadratic Substitutions, Affine Subspaces & FGHK Dispersers (Section 3):**
   - `QuadStep n` (`const`, `affine`, `andPair`) and `QuadProgram` model degree-`≤ 2` triangular
     substitutions `x_i := q(x_{-i})` over `F_2`.
   - `IsQuadSubstDisperser n f d`: non-constancy under every sequence of at most `n - d` degree-`≤ 2`
     substitutions, with exact closure under `const`, `affine`, `andPair`, and unused-variable
     elimination (`d ↦ d - 1`).
   - General affine-substitution closure `isAffineDisperser_substAffine` for
     `NearMaxCircuitAndLinearBounds.IsAffineDisperser`, together with the delayed-affine
     linearization theorem `affineDisperser_survives_quadProgram`: every `(n, d)`-affine disperser
     survives `a` affine/constant steps and `q` quadratic `andPair` steps whenever `a + 2 * q ≤ n - d`.
4. **Linear-Prefix + Acyclic-Nonlinear `B_2` Circuits (`LinEq`, `LPCircuit`, Section 4):**
   - `LPCircuit` couples a possibly cyclic `GF(2)` linear prefix (`linEqs`, width `≤ 3`, unique
     solution for every input) with an acyclic nonlinear suffix (`nlGates`), generalizing ordinary
     acyclic `B2Circuit` with zero size overhead (`B2Circuit.toLPCircuit`).
   - Proves exact affine semantics of the linear prefix (`lpCircuit_lin_affine`,
     `lpCircuit_lin_form`), moving top `XOR` gates into `linEqs`, constant/wire substitution in
     `linEqs`, dead/constant linear-wire deletion, general non-constant linear-wire imposition
     (`imposeLinWireLP`), and read-once quadratic substitution (`substQuadReadOnceLP`).
5. **Troubled Gates & Pure-`Nat` Amortized Potentials (Section 5):**
   - Defines FGHK troubled gates (`IsTroubledGate`, `troubledCount`), proves pairwise input
     disjointness (`two_mul_troubledCount_le_activeInputs`: `2 * troubledCount ≤ activeInputs`),
     and defines the Demenkov–Kulikov (`dkPotential`), weighted (`fghkWeightedPotential`), and
     `86`-scaled FGHK (`fghkPotential86`) integer complexity measures.
-/

namespace PNP.FGHK16

open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Exact 16-Op `B_2` Basis Classification & Algebraic Closure -/

/-- Exact four-way classification of the `16` binary Boolean operations in `B_2`. -/
inductive B2OpClass where
  | const
  | unary
  | xorType
  | andType
  deriving DecidableEq, Repr

/-- Classifies any binary Boolean operation `op : B2Op` into `const`, `unary`, `xorType`, or
`andType`. -/
def classifyB2Op (op : B2Op) : B2OpClass :=
  if op.isConst then .const
  else if op.isDegenerate then .unary
  else if op.isLinearXor then .xorType
  else .andType

/-- Exactly `2` operations in `B_2` are constant (`0`, `1`). -/
theorem b2Ops_const_count : (allB2Ops.filter fun op => classifyB2Op op == .const).length = 2 := by
  decide

/-- Exactly `4` operations in `B_2` are non-constant unary projections/negations. -/
theorem b2Ops_unary_count : (allB2Ops.filter fun op => classifyB2Op op == .unary).length = 4 := by
  decide

/-- Exactly `2` operations in `B_2` are linear `XOR`-type (`⊕`, `≡`). -/
theorem b2Ops_xorType_count :
    (allB2Ops.filter fun op => classifyB2Op op == .xorType).length = 2 := by
  decide

/-- Exactly `8` operations in `B_2` are `AND`-type (`(a ⊕ s₁) ∧ (b ⊕ s₂) ⊕ s₃`). -/
theorem b2Ops_andType_count :
    (allB2Ops.filter fun op => classifyB2Op op == .andType).length = 8 := by
  decide

/-- Exact characterization of `classifyB2Op op = .const`. -/
theorem classifyB2Op_eq_const_iff (op : B2Op) :
    classifyB2Op op = .const ↔ op.isConst = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact characterization of `classifyB2Op op = .xorType`. -/
theorem classifyB2Op_eq_xorType_iff (op : B2Op) :
    classifyB2Op op = .xorType ↔ op.isLinearXor = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Exact characterization of `classifyB2Op op = .andType`. -/
theorem classifyB2Op_eq_andType_iff (op : B2Op) :
    classifyB2Op op = .andType ↔ op.isAndType = true := by
  rcases op with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The constant output value produced by an `AND`-type gate when either input receives its
blocking constant. -/
def andBlockedOutVal (op : B2Op) : Bool :=
  op.eval op.andFixLeftVal false

/-- Setting the left input of an `AND`-type gate to `op.andFixLeftVal` produces the constant
`andBlockedOutVal op` regardless of the right input. -/
theorem b2Op_and_fixLeft_const {op : B2Op} (h : op.isAndType = true) (b : Bool) :
    op.eval op.andFixLeftVal b = andBlockedOutVal op := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases b <;> decide

/-- Setting the right input of an `AND`-type gate to `op.andFixRightVal` produces the same constant
`andBlockedOutVal op` regardless of the left input. -/
theorem b2Op_and_fixRight_const {op : B2Op} (h : op.isAndType = true) (a : Bool) :
    op.eval a op.andFixRightVal = andBlockedOutVal op := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> decide

/-- Canonical signed-`AND` formula for every `AND`-type `B_2` operation:
`op.eval a b = xor ((xor a op.andFixLeftVal) && (xor b op.andFixRightVal)) (andBlockedOutVal op)`. -/
theorem b2Op_and_exact_form {op : B2Op} (h : op.isAndType = true) (a b : Bool) :
    op.eval a b =
      xor ((xor a op.andFixLeftVal) && (xor b op.andFixRightVal)) (andBlockedOutVal op) := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- Canonical affine formula for every `XOR`-type `B_2` operation:
`op.eval a b = xor (xor a b) op.f00`. -/
theorem b2Op_xor_exact_form {op : B2Op} (h : op.isLinearXor = true) (a b : Bool) :
    op.eval a b = xor (xor a b) op.f00 := by
  rcases op with ⟨f00, f01, f10, f11⟩
  revert h
  cases f00 <;> cases f01 <;> cases f10 <;> cases f11 <;> cases a <;> cases b <;> decide

/-- Left triangle composition in full `B_2`: computes `op₁(x, op₀(x, y))` in a single `B_2` gate. -/
def composeTriLeft (op₁ op₀ : B2Op) : B2Op :=
  ⟨op₁.eval false (op₀.eval false false),
   op₁.eval false (op₀.eval false true),
   op₁.eval true  (op₀.eval true  false),
   op₁.eval true  (op₀.eval true  true)⟩

/-- Right triangle composition in full `B_2`: computes `op₁(op₀(x, y), x)` in a single `B_2` gate. -/
def composeTriRight (op₁ op₀ : B2Op) : B2Op :=
  ⟨op₁.eval (op₀.eval false false) false,
   op₁.eval (op₀.eval false true)  false,
   op₁.eval (op₀.eval true  false) true,
   op₁.eval (op₀.eval true  true)  true⟩

/-- Evaluation law for `composeTriLeft`. -/
@[simp] theorem eval_composeTriLeft (op₁ op₀ : B2Op) (x y : Bool) :
    (composeTriLeft op₁ op₀).eval x y = op₁.eval x (op₀.eval x y) := by
  cases x <;> cases y <;> rfl

/-- Evaluation law for `composeTriRight`. -/
@[simp] theorem eval_composeTriRight (op₁ op₀ : B2Op) (x y : Bool) :
    (composeTriRight op₁ op₀).eval x y = op₁.eval (op₀.eval x y) x := by
  cases x <;> cases y <;> rfl

/-- Parallel-gate affine annihilation: for any `AND`-type operation `op₁` and any non-degenerate
operation `op₂` on the same two variables `(x, y)`, there exists a constant or affine substitution
(`x = c`, `y = c`, or `x = y ⊕ s`) that simultaneously forces both `op₁(x, y)` and `op₂(x, y)` to
be constants. -/
theorem b2Op_parallel_annihilate {op₁ op₂ : B2Op}
    (h1 : op₁.isAndType = true) (h2 : op₂.isDegenerate = false) :
    (∃ c v₁ v₂ : Bool, ∀ y, op₁.eval c y = v₁ ∧ op₂.eval c y = v₂) ∨
    (∃ c v₁ v₂ : Bool, ∀ x, op₁.eval x c = v₁ ∧ op₂.eval x c = v₂) ∨
    (∃ s v₁ v₂ : Bool, ∀ y, op₁.eval (xor y s) y = v₁ ∧ op₂.eval (xor y s) y = v₂) := by
  rcases B2Op.partition op₂ with hdeg | hxor | hand2
  · exact absurd hdeg (by rw [h2]; decide)
  · right; right
    refine ⟨xor op₁.andFixLeftVal (!op₁.andFixRightVal),
      andBlockedOutVal op₁, xor (xor op₁.andFixLeftVal (!op₁.andFixRightVal)) op₂.f00, fun y => ?_⟩
    constructor
    · rw [b2Op_and_exact_form h1]
      cases y <;> cases op₁.andFixLeftVal <;> cases op₁.andFixRightVal <;>
        cases andBlockedOutVal op₁ <;> rfl
    · rw [b2Op_xor_exact_form hxor]
      cases y <;> cases op₁.andFixLeftVal <;> cases op₁.andFixRightVal <;> cases op₂.f00 <;> rfl
  · by_cases hl : op₁.andFixLeftVal = op₂.andFixLeftVal
    · left
      refine ⟨op₁.andFixLeftVal, andBlockedOutVal op₁, andBlockedOutVal op₂, fun y => ?_⟩
      exact ⟨b2Op_and_fixLeft_const h1 y, hl ▸ b2Op_and_fixLeft_const hand2 y⟩
    · by_cases hr : op₁.andFixRightVal = op₂.andFixRightVal
      · right; left
        refine ⟨op₁.andFixRightVal, andBlockedOutVal op₁, andBlockedOutVal op₂, fun x => ?_⟩
        exact ⟨b2Op_and_fixRight_const h1 x, hr ▸ b2Op_and_fixRight_const hand2 x⟩
      · right; right
        refine ⟨xor op₁.andFixLeftVal (!op₁.andFixRightVal),
          andBlockedOutVal op₁, andBlockedOutVal op₂, fun y => ?_⟩
        constructor
        · rw [b2Op_and_exact_form h1]
          cases y <;> cases op₁.andFixLeftVal <;> cases op₁.andFixRightVal <;>
            cases andBlockedOutVal op₁ <;> rfl
        · rw [b2Op_and_exact_form hand2]
          cases y <;> cases h1l : op₁.andFixLeftVal <;> cases h2l : op₂.andFixLeftVal <;>
            cases h1r : op₁.andFixRightVal <;> cases h2r : op₂.andFixRightVal <;>
            cases andBlockedOutVal op₂ <;> simp_all

/-! ## Section 2: `GF(2)` Vectors, Dot Products & Row-Dependence Elimination -/

/-- All-`false` Boolean word of length `n`. -/
def zeroWord (n : Nat) : Word :=
  List.replicate n false

/-- Standard basis vector `e_i` of length `n` (`true` at position `i`, `false` elsewhere). -/
def unitWord (n i : Nat) : Word :=
  (List.range n).map fun j => decide (j = i)

/-- Length of `zeroWord n` is `n`. -/
@[simp] theorem zeroWord_length (n : Nat) : (zeroWord n).length = n :=
  List.length_replicate

/-- Length of `unitWord n i` is `n`. -/
@[simp] theorem unitWord_length (n i : Nat) : (unitWord n i).length = n := by
  simp only [unitWord, List.length_map, List.length_range]

/-- Every bit of `zeroWord n` is `false`. -/
@[simp] theorem lookup_zeroWord (n j : Nat) :
    OracleCircuit.lookup (zeroWord n) j = false := by
  by_cases hj : j < n
  · simp only [zeroWord, OracleCircuit.lookup, List.getElem?_replicate, hj, ↓reduceIte,
      Option.getD_some]
  · simp only [zeroWord, OracleCircuit.lookup, List.getElem?_replicate, hj, ↓reduceIte,
      Option.getD_none]

/-- Bit `j` of `unitWord n i` is `decide (j = i)` for `j < n`. -/
theorem lookup_unitWord {n i j : Nat} (hj : j < n) :
    OracleCircuit.lookup (unitWord n i) j = decide (j = i) := by
  simp only [unitWord, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]

/-- Length of `wordXor a b` when `a.length = n` and `b.length = n`. -/
theorem wordXor_len {a b : Word} {n : Nat} (ha : a.length = n) (hb : b.length = n) :
    (wordXor a b).length = n := by
  simp only [wordXor, List.length_zipWith, ha, hb, Nat.min_self]

/-- Bitwise lookup law for `wordXor` on equal-length words. -/
theorem lookup_wordXor {a b : Word} {n j : Nat}
    (ha : a.length = n) (hb : b.length = n) :
    OracleCircuit.lookup (wordXor a b) j =
      xor (OracleCircuit.lookup a j) (OracleCircuit.lookup b j) := by
  by_cases hj : j < n
  · have hja : j < a.length := ha.symm ▸ hj
    have hjb : j < b.length := hb.symm ▸ hj
    have hjl : j < (wordXor a b).length := (wordXor_len ha hb).symm ▸ hj
    rw [lookup_eq_getElem hjl, lookup_eq_getElem hja, lookup_eq_getElem hjb]
    simp only [wordXor, List.getElem_zipWith]
  · have hja : a.length ≤ j := by omega
    have hjb : b.length ≤ j := by omega
    have hjl : (wordXor a b).length ≤ j := by rw [wordXor_len ha hb]; omega
    simp only [OracleCircuit.lookup, List.getElem?_eq_none hjl, List.getElem?_eq_none hja,
      List.getElem?_eq_none hjb, Option.getD_none, Bool.xor_false]

/-- Distributivity of `wordXor` over list concatenation for equal-length prefixes. -/
theorem wordXor_append {a₁ b₁ a₂ b₂ : Word} (h : a₁.length = b₁.length) :
    wordXor (a₁ ++ a₂) (b₁ ++ b₂) = wordXor a₁ b₁ ++ wordXor a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil =>
      cases b₁ with
      | nil => rfl
      | cons _ _ => cases h
  | cons x xs ih =>
      cases b₁ with
      | nil => cases h
      | cons y ys =>
          simp only [List.cons_append, wordXor, List.zipWith_cons_cons]
          congr 1
          exact ih (Nat.succ.inj h)

/-- `wordXor` with `zeroWord n` on the left is the identity on words of length `n`. -/
theorem wordXor_zeroWord_left {a : Word} {n : Nat} (ha : a.length = n) :
    wordXor (zeroWord n) a = a := by
  refine List.ext_getElem (by rw [wordXor_len (zeroWord_length n) ha, ha]) fun j hj1 hj2 => ?_
  have hjn : j < n := ha ▸ hj2
  rw [← lookup_eq_getElem hj1, ← lookup_eq_getElem hj2,
    lookup_wordXor (zeroWord_length n) ha, lookup_zeroWord, Bool.false_xor]

/-- `wordXor` with itself produces `zeroWord n`. -/
theorem wordXor_self {a : Word} {n : Nat} (ha : a.length = n) :
    wordXor a a = zeroWord n := by
  refine List.ext_getElem (by rw [wordXor_len ha ha, zeroWord_length]) fun j hj1 hj2 => ?_
  rw [← lookup_eq_getElem hj1, ← lookup_eq_getElem hj2,
    lookup_wordXor ha ha, lookup_zeroWord, Bool.xor_self]

/-- Associativity of `wordXor`. -/
theorem wordXor_assoc_eq (a b c : Word) :
    wordXor (wordXor a b) c = wordXor a (wordXor b c) := by
  induction a generalizing b c with
  | nil =>
      cases b <;> cases c <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => simp only [wordXor, List.zipWith_nil_right, List.zipWith_nil_left]
      | cons y ys =>
          cases c with
          | nil => simp only [wordXor, List.zipWith_nil_right]
          | cons z zs =>
              simp only [wordXor, List.zipWith_cons_cons, Bool.xor_assoc]
              congr 1
              exact ih ys zs

/-- Commutativity of `wordXor`. -/
theorem wordXor_comm_eq (a b : Word) :
    wordXor a b = wordXor b a := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
          simp only [wordXor, List.zipWith_cons_cons, Bool.xor_comm]
          congr 1
          exact ih ys

/-- Inner product modulo `2` (`∑ mask[i] * x[i] mod 2`) of two Boolean words. -/
def dotMod2 : Word → Word → Bool
  | [], _ => false
  | _, [] => false
  | m :: ms, x :: xs => xor (m && x) (dotMod2 ms xs)

/-- `dotMod2` with `zeroWord` on the right is `false`. -/
theorem dotMod2_zeroWord_right (mask : Word) (n : Nat) :
    dotMod2 mask (zeroWord n) = false := by
  induction mask generalizing n with
  | nil => rfl
  | cons m ms ih =>
      cases n with
      | zero => rfl
      | succ n =>
          simp only [zeroWord, List.replicate_succ, dotMod2, Bool.and_false, Bool.false_xor]
          exact ih n

/-- `dotMod2` with `zeroWord` on the left is `false`. -/
theorem dotMod2_zeroWord_left (n : Nat) (x : Word) :
    dotMod2 (zeroWord n) x = false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      cases x with
      | nil => rfl
      | cons b bs =>
          simp only [zeroWord, List.replicate_succ, dotMod2, Bool.false_and, Bool.false_xor]
          exact ih bs

/-- Linearity of `dotMod2` in its second argument under `wordXor`. -/
theorem dotMod2_wordXor_right (mask a b : Word) (h : a.length = b.length) :
    dotMod2 mask (wordXor a b) = xor (dotMod2 mask a) (dotMod2 mask b) := by
  induction mask generalizing a b with
  | nil => rfl
  | cons m ms ih =>
      cases a with
      | nil =>
          cases b with
          | nil => rfl
          | cons _ _ => cases h
      | cons x xs =>
          cases b with
          | nil => cases h
          | cons y ys =>
              unfold wordXor at ih
              simp only [wordXor, List.zipWith_cons_cons, dotMod2]
              rw [ih xs ys (Nat.succ.inj h)]
              cases m <;> cases x <;> cases y <;> cases dotMod2 ms xs <;>
                cases dotMod2 ms ys <;> rfl

/-- Linearity of `dotMod2` in its first argument under `wordXor`. -/
theorem dotMod2_wordXor_left (m₁ m₂ x : Word) (h : m₁.length = m₂.length) :
    dotMod2 (wordXor m₁ m₂) x = xor (dotMod2 m₁ x) (dotMod2 m₂ x) := by
  induction x generalizing m₁ m₂ with
  | nil =>
      cases m₁ <;> cases m₂ <;> rfl
  | cons b bs ih =>
      cases m₁ with
      | nil =>
          cases m₂ with
          | nil => rfl
          | cons _ _ => cases h
      | cons a₁ as₁ =>
          cases m₂ with
          | nil => cases h
          | cons a₂ as₂ =>
              unfold wordXor at ih
              simp only [wordXor, List.zipWith_cons_cons, dotMod2]
              rw [ih as₁ as₂ (Nat.succ.inj h)]
              cases a₁ <;> cases a₂ <;> cases b <;> cases dotMod2 as₁ bs <;>
                cases dotMod2 as₂ bs <;> rfl

/-- Evaluating `dotMod2 mask (unitWord n i)` extracts `OracleCircuit.lookup mask i` when
`mask.length = n` and `i < n`. -/
theorem dotMod2_unitWord {mask : Word} {n i : Nat} (hm : mask.length = n) (hi : i < n) :
    dotMod2 mask (unitWord n i) = OracleCircuit.lookup mask i := by
  have haux : ∀ (k : Nat) (ms : Word) (j : Nat),
      ms.length = k → j < k →
      dotMod2 ms ((List.range k).map fun t => decide (t = j)) = OracleCircuit.lookup ms j := by
    intro k
    induction k with
    | zero => intro _ j _ hj; exact absurd hj (Nat.not_lt_zero j)
    | succ k ih =>
        intro ms j hms hj
        cases ms with
        | nil => cases hms
        | cons m ms =>
            have hrange : List.range (k + 1) = 0 :: (List.range k).map Nat.succ := by
              rw [List.range_succ_eq_map]
            rw [hrange, List.map_cons, List.map_map, dotMod2]
            cases j with
            | zero =>
                have hzero' :
                    (List.range k).map (fun x => decide (x + 1 = 0)) = zeroWord k := by
                  refine List.ext_getElem (by simp [zeroWord]) fun t ht1 ht2 => ?_
                  simp only [List.getElem_map, List.getElem_range, zeroWord, List.getElem_replicate]
                  simp
                change xor (m && decide (0 = 0))
                  (dotMod2 ms ((List.range k).map fun x => decide (x + 1 = 0))) =
                  OracleCircuit.lookup (m :: ms) 0
                rw [hzero', dotMod2_zeroWord_right]
                simp only [decide_true, Bool.and_true, Bool.xor_false, OracleCircuit.lookup,
                  List.getElem?_cons_zero, Option.getD_some]
            | succ j' =>
                have hmap :
                    (List.range k).map (fun x => decide (x + 1 = j' + 1)) =
                    (List.range k).map (fun x => decide (x = j')) := by
                  refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
                  simp only [List.getElem_map, List.getElem_range]
                  simp
                change xor (m && decide (0 = j' + 1))
                  (dotMod2 ms ((List.range k).map fun x => decide (x + 1 = j' + 1))) =
                  OracleCircuit.lookup (m :: ms) (j' + 1)
                rw [hmap, ih ms j' (Nat.succ.inj hms) (Nat.lt_of_succ_lt_succ hj)]
                simp only [decide_eq_false (Nat.succ_ne_zero j').symm, Bool.and_false,
                  Bool.false_xor, OracleCircuit.lookup, List.getElem?_cons_succ]
  exact haux n mask i hm hi

/-- Any affine function `g : Word → Bool` on `{0,1}^n` satisfying
`g (wordXor a (wordXor b c)) = xor (g a) (xor (g b) (g c))` is represented by an explicit
`(mask, c₀)` pair via `dotMod2 mask x ^^ c₀`. -/
theorem affine_fn_eq_dotMod2 {n : Nat} {g : Word → Bool}
    (haff : ∀ a b c : Word, a.length = n → b.length = n → c.length = n →
      g (wordXor a (wordXor b c)) = xor (g a) (xor (g b) (g c))) :
    ∃ (mask : Word) (c₀ : Bool), mask.length = n ∧
      ∀ x : Word, x.length = n → g x = xor (dotMod2 mask x) c₀ := by
  let c₀ := g (zeroWord n)
  let mask : Word := (List.range n).map fun i => xor (g (unitWord n i)) c₀
  have hmask_len : mask.length = n := by simp only [mask, List.length_map, List.length_range]
  refine ⟨mask, c₀, hmask_len, ?_⟩
  have hlin : ∀ a b : Word, a.length = n → b.length = n →
      xor (g (wordXor a b)) c₀ = xor (xor (g a) c₀) (xor (g b) c₀) := by
    intro a b ha hb
    have h := haff a b (zeroWord n) ha hb (zeroWord_length n)
    have hbz : wordXor b (zeroWord n) = b := by
      rw [wordXor_comm_eq, wordXor_zeroWord_left hb]
    rw [hbz] at h
    rw [h]
    dsimp only [c₀]
    cases g a <;> cases g b <;> cases g (zeroWord n) <;> rfl
  have hprefix : ∀ (k : Nat), k ≤ n → ∀ x : Word, x.length = n →
      (∀ j : Nat, k ≤ j → j < n → OracleCircuit.lookup x j = false) →
      g x = xor (dotMod2 mask x) c₀ := by
    intro k
    induction k with
    | zero =>
        intro _ x hx hzero
        have hx0 : x = zeroWord n := by
          refine List.ext_getElem (by rw [hx, zeroWord_length]) fun j hj1 hj2 => ?_
          rw [← lookup_eq_getElem hj1, ← lookup_eq_getElem hj2, lookup_zeroWord]
          exact hzero j (Nat.zero_le j) (hx ▸ hj1)
        rw [hx0, dotMod2_zeroWord_right, Bool.false_xor]
    | succ k ih =>
        intro hk x hx hzero
        have hkn : k < n := hk
        by_cases hbit : OracleCircuit.lookup x k = false
        · apply ih (Nat.le_of_succ_le hk) x hx
          intro j hjk hjn
          by_cases heq : j = k
          · rw [heq]; exact hbit
          · exact hzero j (by omega) hjn
        · have htrue : OracleCircuit.lookup x k = true := by
            cases hb : OracleCircuit.lookup x k
            · exact absurd hb hbit
            · rfl
          let x' := wordXor x (unitWord n k)
          have hx' : x'.length = n := wordXor_len hx (unitWord_length n k)
          have hzero' : ∀ j : Nat, k ≤ j → j < n → OracleCircuit.lookup x' j = false := by
            intro j hjk hjn
            rw [lookup_wordXor hx (unitWord_length n k), lookup_unitWord hjn]
            by_cases heq : j = k
            · rw [heq, htrue]; simp
            · have hjgt : k + 1 ≤ j := by omega
              rw [hzero j hjgt hjn, decide_eq_false heq]; rfl
          have ihx' := ih (Nat.le_of_succ_le hk) x' hx' hzero'
          have hx_eq : x = wordXor x' (unitWord n k) := by
            dsimp only [x']
            rw [wordXor_assoc_eq, wordXor_self (unitWord_length n k),
              wordXor_comm_eq, wordXor_zeroWord_left hx]
          have hstep := hlin x' (unitWord n k) hx' (unitWord_length n k)
          rw [← hx_eq] at hstep
          have hdot : dotMod2 mask x = xor (dotMod2 mask x') (dotMod2 mask (unitWord n k)) := by
            conv_lhs => rw [hx_eq]
            exact dotMod2_wordXor_right mask x' (unitWord n k) (hx'.trans (unitWord_length n k).symm)
          have hunit_dot : dotMod2 mask (unitWord n k) = xor (g (unitWord n k)) c₀ := by
            rw [dotMod2_unitWord hmask_len hkn]
            simp only [mask, OracleCircuit.lookup, List.getElem?_map, List.getElem?_range hkn,
              Option.map_some, Option.getD_some]
          rw [hdot, hunit_dot]
          rw [ihx'] at hstep
          clear ihx' hlin
          revert hstep
          generalize g x = b1
          generalize g (unitWord n k) = b2
          generalize dotMod2 mask x' = b3
          generalize c₀ = b4
          cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide
  intro x hx
  exact hprefix n (Nat.le_refl n) x hx (fun j hnj hjn => absurd hjn (Nat.not_lt.mpr hnj))

/-- Bitwise `XOR` sum of a subset of rows selected by a Boolean coefficient vector `coeffs`. -/
def xorRows (m : Nat) : List Word → Word → Word
  | [], _ => zeroWord m
  | _, [] => zeroWord m
  | r :: rs, c :: cs => if c then wordXor r (xorRows m rs cs) else xorRows m rs cs

/-- Length of `xorRows m rows coeffs` is `m` whenever every row has length `m`. -/
theorem xorRows_length {m : Nat} {rows : List Word} {coeffs : Word}
    (hrows : ∀ r ∈ rows, r.length = m) :
    (xorRows m rows coeffs).length = m := by
  induction rows generalizing coeffs with
  | nil => exact zeroWord_length m
  | cons r rs ih =>
      cases coeffs with
      | nil => exact zeroWord_length m
      | cons c cs =>
          dsimp only [xorRows]
          have hr : r.length = m := hrows r List.mem_cons_self
          have hrs : ∀ r' ∈ rs, r'.length = m := fun r' h => hrows r' (List.mem_cons_of_mem r h)
          cases c
          · exact ih hrs
          · exact wordXor_len hr (ih hrs)

/-- Dot product distributes across `xorRows`:
`dotMod2 (xorRows m rows coeffs) v = dotMod2 coeffs (rows.map (fun r => dotMod2 r v))`. -/
theorem dotMod2_xorRows {m : Nat} {rows : List Word} {coeffs v : Word}
    (hrows : ∀ r ∈ rows, r.length = m) (hlen : coeffs.length = rows.length) :
    dotMod2 (xorRows m rows coeffs) v =
      dotMod2 coeffs (rows.map fun r => dotMod2 r v) := by
  induction rows generalizing coeffs with
  | nil =>
      cases coeffs with
      | nil => simp only [xorRows, dotMod2_zeroWord_left, dotMod2]
      | cons _ _ => cases hlen
  | cons r rs ih =>
      cases coeffs with
      | nil => cases hlen
      | cons c cs =>
          have hr : r.length = m := hrows r List.mem_cons_self
          have hrs : ∀ r' ∈ rs, r'.length = m := fun r' h => hrows r' (List.mem_cons_of_mem r h)
          have ih' := ih hrs (Nat.succ.inj hlen)
          cases c
          · simp only [xorRows, List.map_cons, dotMod2, Bool.false_eq_true, ↓reduceIte,
              Bool.false_and, Bool.false_xor]
            exact ih'
          · simp only [xorRows, List.map_cons, dotMod2, ↓reduceIte, Bool.true_and]
            rw [dotMod2_wordXor_left r (xorRows m rs cs) v (hr.trans (xorRows_length hrs).symm),
              ih']

/-- Constructive `GF(2)` linear dependence of rows: if `rows` has strictly more rows than columns
(`cols < rows.length`), then there exists a non-zero Boolean coefficient vector `coeffs` of length
`rows.length` such that `xorRows cols rows coeffs = zeroWord cols`. -/
theorem gf2_row_dep_of_more_rows :
    ∀ (cols : Nat) (rows : List Word),
      (∀ r ∈ rows, r.length = cols) →
      cols < rows.length →
      ∃ coeffs : Word, coeffs.length = rows.length ∧
        (∃ i : Nat, i < rows.length ∧ OracleCircuit.lookup coeffs i = true) ∧
        xorRows cols rows coeffs = zeroWord cols := by
  intro cols
  induction cols with
  | zero =>
      intro rows hrows hlt
      cases rows with
      | nil => exact absurd hlt (Nat.not_lt_zero 0)
      | cons r rs =>
          refine ⟨true :: zeroWord rs.length, by simp, ⟨0, Nat.zero_lt_succ _, rfl⟩, ?_⟩
          have hr0 : r = [] := List.eq_nil_of_length_eq_zero (hrows r List.mem_cons_self)
          simp only [xorRows, ↓reduceIte, hr0, zeroWord, List.replicate_zero, wordXor]
          rfl
  | succ cols ih =>
      intro rows hrows hlt
      let heads := rows.map fun r => OracleCircuit.lookup r 0
      by_cases hall : ∀ r ∈ rows, OracleCircuit.lookup r 0 = false
      · let tails := rows.map List.tail
        have htails_len : tails.length = rows.length := by simp only [tails, List.length_map]
        have htails_cols : ∀ t ∈ tails, t.length = cols := by
          intro t ht
          rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
          have hrl := hrows r hr
          cases r with
          | nil => cases hrl
          | cons _ ts => exact Nat.succ.inj hrl
        obtain ⟨coeffs, hclen, ⟨i, hi, hci⟩, hsum⟩ :=
          ih tails htails_cols (by omega)
        refine ⟨coeffs, hclen.trans htails_len, ⟨i, htails_len ▸ hi, hci⟩, ?_⟩
        have hlift : ∀ (rs : List Word) (cs : Word),
            (∀ r ∈ rs, r.length = cols + 1) →
            (∀ r ∈ rs, OracleCircuit.lookup r 0 = false) →
            xorRows (cols + 1) rs cs = false :: xorRows cols (rs.map List.tail) cs := by
          intro rs
          induction rs with
          | nil => intro cs _ _; rfl
          | cons r rs ihs =>
              intro cs hrs h0s
              cases cs with
              | nil => rfl
              | cons c cs =>
                  have hrlen := hrs r List.mem_cons_self
                  have hr0 := h0s r List.mem_cons_self
                  cases r with
                  | nil => cases hrlen
                  | cons b bs =>
                      have hb : b = false := hr0
                      subst hb
                      have ihs' := ihs cs (fun r' h => hrs r' (List.mem_cons_of_mem _ h))
                        (fun r' h => h0s r' (List.mem_cons_of_mem _ h))
                      dsimp only [xorRows, List.map_cons, List.tail_cons]
                      cases c
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ihs'
                      · simp only [↓reduceIte, ihs', wordXor, List.zipWith_cons_cons,
                          Bool.false_xor]
                        rfl
        rw [hlift rows coeffs hrows hall, hsum]
        rfl
      · have hex : ∃ p : Nat, ∃ hp : p < rows.length,
            OracleCircuit.lookup (rows[p]'hp) 0 = true := by
          by_contra hnone
          apply hall
          intro r hr
          rcases List.getElem_of_mem hr with ⟨p, hp, rfl⟩
          cases h0 : OracleCircuit.lookup (rows[p]'hp) 0
          · rfl
          · exact absurd ⟨p, hp, h0⟩ hnone
        obtain ⟨p, hp, hp_true⟩ := hex
        let piv := rows[p]'hp
        have hpiv_len : piv.length = cols + 1 := hrows piv (List.getElem_mem hp)
        let rowsNoP := rows.eraseIdx p
        have hnoP_len : rowsNoP.length = rows.length - 1 := by
          rw [List.length_eraseIdx_of_lt hp]
        let elimRows : List Word :=
          rowsNoP.map fun r =>
            (if OracleCircuit.lookup r 0 then wordXor r piv else r).tail
        have helim_len : elimRows.length = rows.length - 1 := by
          simp only [elimRows, List.length_map, hnoP_len]
        have helim_cols : ∀ t ∈ elimRows, t.length = cols := by
          intro t ht
          rcases List.mem_map.mp ht with ⟨r, hr, rfl⟩
          have hr_in : r ∈ rows := List.mem_of_mem_eraseIdx hr
          have hrl : r.length = cols + 1 := hrows r hr_in
          by_cases hb : OracleCircuit.lookup r 0 = true
          · simp only [hb, ↓reduceIte]
            have hxl : (wordXor r piv).length = cols + 1 := wordXor_len hrl hpiv_len
            cases hxw : wordXor r piv with
            | nil => rw [hxw] at hxl; cases hxl
            | cons _ ts => rw [hxw] at hxl; exact Nat.succ.inj hxl
          · split
            · exact absurd ‹_› hb
            · cases r with
              | nil => cases hrl
              | cons _ ts => exact Nat.succ.inj hrl
        obtain ⟨cs', hcs'_len, ⟨i', hi', hci'⟩, hsum'⟩ :=
          ih elimRows helim_cols (by omega)
        have hcs'_noP : cs'.length = rowsNoP.length := hcs'_len.trans (by rw [helim_len, hnoP_len])
        -- Compute pivot coefficient: parity of how many selected rows in `rowsNoP` have bit 0 = true
        let pivCoeff : Bool :=
          dotMod2 cs' (rowsNoP.map fun r => OracleCircuit.lookup r 0)
        -- Insert `pivCoeff` at index `p` into `cs'`
        let coeffs := insertBit cs' p pivCoeff
        have hcoeffs_len : coeffs.length = rows.length := by
          have hp_le : p < rows.length := hp
          exact insertBit_length (n := rows.length) (by omega) hp_le
        -- Helper relating `xorRows` with `insertBit`
        have hsplit : ∀ (xs : List Word) (idx : Nat) (hidx : idx < xs.length)
            (ys : Word) (hy : ys.length = xs.length - 1) (b : Bool),
            (∀ r ∈ xs, r.length = cols + 1) →
            xorRows (cols + 1) xs (insertBit ys idx b) =
              wordXor (if b then xs[idx]'hidx else zeroWord (cols + 1))
                (xorRows (cols + 1) (xs.eraseIdx idx) ys) := by
          intro xs
          induction xs with
          | nil => intro idx hidx; exact absurd hidx (Nat.not_lt_zero idx)
          | cons r rs ihs =>
              intro idx hidx ys hy b hrs
              have hrlen := hrs r List.mem_cons_self
              have hrslen : ∀ r' ∈ rs, r'.length = cols + 1 :=
                fun r' h => hrs r' (List.mem_cons_of_mem r h)
              cases idx with
              | zero =>
                  simp only [insertBit, List.take_zero, List.drop_zero, List.nil_append,
                    List.singleton_append, List.eraseIdx_zero, List.tail_cons,
                    List.getElem_cons_zero, xorRows]
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte]
                    rw [wordXor_zeroWord_left (xorRows_length hrslen)]
                  · simp only [↓reduceIte]
              | succ idx' =>
                  cases ys with
                  | nil =>
                      simp only [List.length_nil, List.length_cons, Nat.add_sub_cancel] at hy
                      have hlt' : idx' < rs.length := Nat.lt_of_succ_lt_succ hidx
                      omega
                  | cons c cs =>
                      have hidx' : idx' < rs.length := Nat.lt_of_succ_lt_succ hidx
                      have hcs : cs.length = rs.length - 1 := by
                        simp only [List.length_cons, Nat.add_sub_cancel] at hy
                        omega
                      have hstep := ihs idx' hidx' cs hcs b hrslen
                      simp only [insertBit, List.take_succ_cons, List.drop_succ_cons,
                        List.cons_append, List.eraseIdx_cons_succ, List.getElem_cons_succ, xorRows]
                      change (if c then wordXor r (xorRows (cols + 1) rs (insertBit cs idx' b))
                        else xorRows (cols + 1) rs (insertBit cs idx' b)) =
                        wordXor (if b then rs[idx']'hidx' else zeroWord (cols + 1))
                          (if c then wordXor r (xorRows (cols + 1) (rs.eraseIdx idx') cs)
                           else xorRows (cols + 1) (rs.eraseIdx idx') cs)
                      rw [hstep]
                      cases c
                      · simp only [Bool.false_eq_true, ↓reduceIte]
                      · simp only [↓reduceIte]
                        rw [← wordXor_assoc_eq, wordXor_comm_eq r _, wordXor_assoc_eq]
        -- Helper relating `xorRows` on `elimRows` to `xorRows` on `rowsNoP`
        have helim_sum : ∀ (rs : List Word) (ys : Word),
            (∀ r ∈ rs, r.length = cols + 1) → ys.length = rs.length →
            wordXor (if dotMod2 ys (rs.map fun r => OracleCircuit.lookup r 0)
              then piv else zeroWord (cols + 1)) (xorRows (cols + 1) rs ys) =
              false :: xorRows cols
                (rs.map fun r => (if OracleCircuit.lookup r 0 then wordXor r piv else r).tail) ys := by
          intro rs
          induction rs with
          | nil =>
              intro ys _ hy
              cases ys with
              | nil =>
                  simp only [List.map_nil, dotMod2, Bool.false_eq_true, ↓reduceIte, xorRows]
                  rw [wordXor_zeroWord_left (zeroWord_length (cols + 1))]
                  rfl
              | cons _ _ => cases hy
          | cons r rs ihs =>
              intro ys hrs hy
              cases ys with
              | nil => cases hy
              | cons c cs =>
                  have hrl := hrs r List.mem_cons_self
                  have hrsl : ∀ r' ∈ rs, r'.length = cols + 1 :=
                    fun r' h => hrs r' (List.mem_cons_of_mem r h)
                  have ihs' := ihs cs hrsl (Nat.succ.inj hy)
                  have hxor_len_rs : (xorRows (cols + 1) rs cs).length = cols + 1 :=
                    xorRows_length hrsl
                  cases c
                  · simp only [List.map_cons, dotMod2, xorRows, Bool.false_and, Bool.false_xor,
                      Bool.false_eq_true, ↓reduceIte]
                    exact ihs'
                  · simp only [List.map_cons, dotMod2, xorRows, Bool.true_and, ↓reduceIte]
                    set q := dotMod2 cs (rs.map fun r => OracleCircuit.lookup r 0)
                    cases hr0 : OracleCircuit.lookup r 0
                    · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
                      have hcomm :
                          wordXor (if q then piv else zeroWord (cols + 1))
                            (wordXor r (xorRows (cols + 1) rs cs)) =
                          wordXor r (wordXor (if q then piv else zeroWord (cols + 1))
                            (xorRows (cols + 1) rs cs)) := by
                        rw [← wordXor_assoc_eq, wordXor_comm_eq _ r, wordXor_assoc_eq]
                      rw [hcomm, ihs']
                      cases r with
                      | nil => cases hrl
                      | cons b bs =>
                          have hb : b = false := hr0
                          subst hb
                          simp only [List.tail_cons, wordXor, List.zipWith_cons_cons, Bool.false_xor]
                    · simp only [Bool.true_xor, ↓reduceIte]
                      have hif :
                          (if !q then piv else zeroWord (cols + 1)) =
                          wordXor piv (if q then piv else zeroWord (cols + 1)) := by
                        cases q
                        · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
                          rw [wordXor_comm_eq, wordXor_zeroWord_left hpiv_len]
                        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          exact (wordXor_self hpiv_len).symm
                      rw [hif]
                      have hassoc :
                          wordXor (wordXor piv (if q then piv else zeroWord (cols + 1)))
                            (wordXor r (xorRows (cols + 1) rs cs)) =
                          wordXor (wordXor r piv)
                            (wordXor (if q then piv else zeroWord (cols + 1))
                              (xorRows (cols + 1) rs cs)) := by
                        rw [wordXor_assoc_eq, ← wordXor_assoc_eq _ r, wordXor_comm_eq _ r,
                          wordXor_assoc_eq, ← wordXor_assoc_eq piv r, wordXor_comm_eq piv r,
                          wordXor_assoc_eq]
                      rw [hassoc, ihs']
                      have hxr_len : (wordXor r piv).length = cols + 1 := wordXor_len hrl hpiv_len
                      have hxr0 : OracleCircuit.lookup (wordXor r piv) 0 = false := by
                        rw [lookup_wordXor hrl hpiv_len, hr0, hp_true]; rfl
                      cases hxw : wordXor r piv with
                      | nil => rw [hxw] at hxr_len; cases hxr_len
                      | cons b bs =>
                          rw [hxw] at hxr0
                          have hb : b = false := hxr0
                          subst hb
                          simp only [List.tail_cons, wordXor, List.zipWith_cons_cons, Bool.false_xor]
        -- Witness a nonzero coordinate in `coeffs` from `i'` in `cs'`
        have hi'_noP : i' < rowsNoP.length := hcs'_noP ▸ hcs'_len ▸ hi'
        have hnz : ∃ i : Nat, i < rows.length ∧ OracleCircuit.lookup coeffs i = true := by
          by_cases hlt_p : i' < p
          · refine ⟨i', by omega, ?_⟩
            dsimp only [coeffs, insertBit]
            have htake : (cs'.take p).length = p := by rw [List.length_take]; omega
            rw [lookup_append_left_lt (by rw [List.length_append, htake]; omega)]
            rw [lookup_append_left_lt (by rw [htake]; omega)]
            rw [lookup_eq_getElem (by rw [htake]; omega), List.getElem_take]
            rw [← lookup_eq_getElem (by omega)]
            exact hci'
          · refine ⟨i' + 1, by omega, ?_⟩
            dsimp only [coeffs, insertBit]
            have htake : (cs'.take p).length = p := by rw [List.length_take]; omega
            rw [lookup_eq_getElem (by
              rw [List.length_append, List.length_append, htake, List.length_singleton,
                List.length_drop]; omega)]
            rw [List.getElem_append_right (by
              rw [List.length_append, htake, List.length_singleton]; omega)]
            have hsub : i' + 1 - (cs'.take p ++ [pivCoeff]).length = i' - p := by
              rw [List.length_append, htake, List.length_singleton]; omega
            simp only [hsub, List.getElem_drop]
            have hadd : p + (i' - p) = i' := by omega
            simp only [hadd]
            rw [← lookup_eq_getElem (by omega)]
            exact hci'
        refine ⟨coeffs, hcoeffs_len, hnz, ?_⟩
        rw [hsplit rows p hp cs' (hcs'_noP.trans hnoP_len) pivCoeff hrows]
        have hrowsNoP_cols : ∀ r ∈ rowsNoP, r.length = cols + 1 :=
          fun r hr => hrows r (List.mem_of_mem_eraseIdx hr)
        have htot := helim_sum rowsNoP cs' hrowsNoP_cols hcs'_noP
        change wordXor (if pivCoeff then piv else zeroWord (cols + 1))
          (xorRows (cols + 1) rowsNoP cs') = zeroWord (cols + 1)
        rw [htot]
        change false :: xorRows cols elimRows cs' = zeroWord (cols + 1)
        rw [hsum']
        rfl

/-! ## Section 3: Quadratic Substitutions, Affine Subspaces & FGHK Dispersers -/

/-- An elementary degree-`≤ 2` single-variable substitution eliminating variable `i < n` in favor of
a constant, an affine linear form, or a quadratic `AND`-pair `(x_j ⊕ a) ∧ (x_l ⊕ b) ⊕ c` on the
remaining `n - 1` variables. -/
inductive QuadStep (n : Nat) where
  | const (i : Nat) (b : Bool)
  | affine (i : Nat) (mask : Word) (c : Bool)
  | andPair (i j l : Nat) (a b c : Bool)
  deriving DecidableEq, Repr

/-- Well-formedness of a `QuadStep n`: eliminated variable `i < n`, affine mask has length `n - 1`,
and quadratic pair indices satisfy `j < n - 1`, `l < n - 1`, `j ≠ l`. -/
def QuadStep.Valid {n : Nat} : QuadStep n → Prop
  | .const i _ => i < n
  | .affine i mask _ => i < n ∧ mask.length = n - 1
  | .andPair i j l _ _ _ => i < n ∧ j < n - 1 ∧ l < n - 1 ∧ j ≠ l

/-- Evaluates the substituted bit `q(z')` on an `(n - 1)`-bit word `z'`. -/
def QuadStep.rhsVal {n : Nat} : QuadStep n → Word → Bool
  | .const _ b, _ => b
  | .affine _ mask c, z' => xor (dotMod2 mask z') c
  | .andPair _ j l a b c, z' =>
      xor ((xor (OracleCircuit.lookup z' j) a) && (xor (OracleCircuit.lookup z' l) b)) c

/-- Variable index eliminated by a `QuadStep n`. -/
def QuadStep.varIdx {n : Nat} : QuadStep n → Nat
  | .const i _ => i
  | .affine i _ _ => i
  | .andPair i _ _ _ _ _ => i

/-- Lifting map `{0,1}^{n-1} → {0,1}^n` induced by `s : QuadStep n`: inserts `x_i := s.rhsVal z'`
at index `s.varIdx`. -/
def QuadStep.liftWord {n : Nat} (s : QuadStep n) (z' : Word) : Word :=
  insertBit z' s.varIdx (s.rhsVal z')

/-- Lifting an `(n - 1)`-bit word through a valid `QuadStep n` yields an `n`-bit word. -/
theorem QuadStep.liftWord_length {n : Nat} {s : QuadStep n} (hv : s.Valid)
    {z' : Word} (hz : z'.length = n - 1) :
    (s.liftWord z').length = n := by
  cases s with
  | const i b => exact insertBit_length hz hv
  | affine i mask c => exact insertBit_length hz hv.1
  | andPair i j l a b c => exact insertBit_length hz hv.1

/-- Whether a `QuadStep n` is quadratic (`andPair`) rather than constant/affine. -/
def QuadStep.isQuad {n : Nat} : QuadStep n → Bool
  | .andPair _ _ _ _ _ _ => true
  | _ => false

/-- Restricts `f : Word → Bool` along one substitution `s : QuadStep n`. -/
def restrictQuadStep {n : Nat} (s : QuadStep n) (f : Word → Bool) : Word → Bool :=
  fun z' => f (s.liftWord z')

/-- A triangular sequence of `t` degree-`≤ 2` substitutions reducing `n` variables to `k` variables. -/
inductive QuadProgram : Nat → Nat → Type where
  | nil (k : Nat) : QuadProgram k k
  | cons {n k : Nat} (s : QuadStep n) (rest : QuadProgram (n - 1) k) : QuadProgram n k

/-- Well-formedness of every step in a `QuadProgram n k` (plus `1 ≤ n` at each step). -/
def QuadProgram.Valid : {n k : Nat} → QuadProgram n k → Prop
  | _, _, .nil _ => True
  | n, _, .cons s rest => 1 ≤ n ∧ s.Valid ∧ rest.Valid

/-- Number of `andPair` quadratic steps inside a `QuadProgram n k`. -/
def QuadProgram.quadCount : {n k : Nat} → QuadProgram n k → Nat
  | _, _, .nil _ => 0
  | _, _, .cons s rest => (if s.isQuad then 1 else 0) + rest.quadCount

/-- Number of constant/affine steps inside a `QuadProgram n k`. -/
def QuadProgram.affineCount : {n k : Nat} → QuadProgram n k → Nat
  | _, _, .nil _ => 0
  | _, _, .cons s rest => (if s.isQuad then 0 else 1) + rest.affineCount

/-- Total number of substitution steps in a `QuadProgram n k`. -/
def QuadProgram.stepCount : {n k : Nat} → QuadProgram n k → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => 1 + rest.stepCount

/-- Exact split `stepCount = affineCount + quadCount`. -/
theorem QuadProgram.stepCount_eq_add {n k : Nat} (P : QuadProgram n k) :
    P.stepCount = P.affineCount + P.quadCount := by
  induction P with
  | nil _ => rfl
  | cons s rest ih =>
      dsimp only [stepCount, affineCount, quadCount]
      cases s.isQuad <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

/-- Exact variable-count invariant for a valid `QuadProgram n k`: `k + P.stepCount = n`. -/
theorem QuadProgram.varCount_add_steps {n k : Nat} {P : QuadProgram n k} (hv : P.Valid) :
    k + P.stepCount = n := by
  induction P with
  | nil _ => exact Nat.add_zero _
  | cons s rest ih =>
      dsimp only [stepCount]
      have h1 : 1 ≤ _ := hv.1
      have ihr := ih hv.2.2
      omega

/-- Evaluates the embedding `{0,1}^k → {0,1}^n` defined by a `QuadProgram n k`. -/
def QuadProgram.liftWord : {n k : Nat} → QuadProgram n k → Word → Word
  | _, _, .nil _, y => y
  | _, _, .cons s rest, y => s.liftWord (rest.liftWord y)

/-- Length preservation for `QuadProgram.liftWord`. -/
theorem QuadProgram.liftWord_length {n k : Nat} {P : QuadProgram n k} (hv : P.Valid)
    {y : Word} (hy : y.length = k) :
    (P.liftWord y).length = n := by
  induction P with
  | nil _ => exact hy
  | cons s rest ih =>
      exact s.liftWord_length hv.2.1 (ih hv.2.2 hy)

/-- `IsQuadSubstDisperser n f d`: `f` is non-constant on every variety cut out by a valid
`QuadProgram n k` of degree `≤ 2` substitutions leaving `k ≥ d` free variables (and `1 ≤ d`). -/
def IsQuadSubstDisperser (n : Nat) (f : Word → Bool) (d : Nat) : Prop :=
  1 ≤ d ∧ ∀ (k : Nat) (P : QuadProgram n k), d ≤ k → P.Valid →
    ∃ y₁ y₂ : Word, y₁.length = k ∧ y₂.length = k ∧ f (P.liftWord y₁) ≠ f (P.liftWord y₂)

/-- Extensionality for `IsQuadSubstDisperser`. -/
theorem isQuadSubstDisperser_ext {n d : Nat} {f g : Word → Bool}
    (heq : ∀ z : Word, z.length = n → f z = g z)
    (hf : IsQuadSubstDisperser n f d) :
    IsQuadSubstDisperser n g d := by
  refine ⟨hf.1, fun k P hdk hv => ?_⟩
  obtain ⟨y₁, y₂, h1, h2, hne⟩ := hf.2 k P hdk hv
  refine ⟨y₁, y₂, h1, h2, ?_⟩
  rw [← heq _ (P.liftWord_length hv h1), ← heq _ (P.liftWord_length hv h2)]
  exact hne

/-- Closure of `IsQuadSubstDisperser` under any single valid `QuadStep n` (`const`, `affine`, or
`andPair`). -/
theorem isQuadSubstDisperser_step {n d : Nat} {f : Word → Bool}
    (h1 : 1 ≤ n) {s : QuadStep n} (hs : s.Valid)
    (hf : IsQuadSubstDisperser n f d) :
    IsQuadSubstDisperser (n - 1) (restrictQuadStep s f) d := by
  refine ⟨hf.1, fun k P hdk hv => ?_⟩
  exact hf.2 k (.cons s P) hdk ⟨h1, hs, hv⟩

/-- A `QuadSubstDisperser` cannot be constant on `{0,1}^n` whenever `d ≤ n`. -/
theorem quadSubstDisperser_nonconst {n d : Nat} {f : Word → Bool}
    (hdn : d ≤ n) (hf : IsQuadSubstDisperser n f d) :
    ∃ x₁ x₂ : Word, x₁.length = n ∧ x₂.length = n ∧ f x₁ ≠ f x₂ :=
  hf.2 n (.nil n) hdn trivial

/-- A `QuadSubstDisperser` cannot equal any affine linear function `dotMod2 mask x ⊕ c` on
`{0,1}^n` whenever `d < n`. -/
theorem quadSubstDisperser_not_affine {n d : Nat} {f : Word → Bool}
    (hdn : d < n) (hf : IsQuadSubstDisperser n f d)
    (mask : Word) (hm : mask.length = n) (c : Bool) :
    ¬ (∀ z : Word, z.length = n → f z = xor (dotMod2 mask z) c) := by
  intro hall
  by_cases hzero : ∀ i : Nat, i < n → OracleCircuit.lookup mask i = false
  · obtain ⟨x₁, x₂, h1, h2, hne⟩ := quadSubstDisperser_nonconst (Nat.le_of_lt hdn) hf
    have hm0 : mask = zeroWord n := by
      refine List.ext_getElem (by rw [hm, zeroWord_length]) fun j hj1 hj2 => ?_
      rw [← lookup_eq_getElem hj1, ← lookup_eq_getElem hj2, lookup_zeroWord]
      exact hzero j (hm ▸ hj1)
    rw [hall x₁ h1, hall x₂ h2, hm0, dotMod2_zeroWord_left, dotMod2_zeroWord_left] at hne
    exact hne rfl
  · have hex : ∃ i : Nat, i < n ∧ OracleCircuit.lookup mask i = true := by
      by_contra hnone
      apply hzero
      intro i hi
      cases hb : OracleCircuit.lookup mask i
      · rfl
      · exact absurd ⟨i, hi, hb⟩ hnone
    obtain ⟨i, hi, hmi⟩ := hex
    let mask' := dropBit mask i
    have hm' : mask'.length = n - 1 := by
      rw [dropBit_length (hm.symm ▸ hi), hm]
    let s : QuadStep n := .affine i mask' false
    have hs : s.Valid := ⟨hi, hm'⟩
    have hf' := isQuadSubstDisperser_step (by omega) hs hf
    obtain ⟨y₁, y₂, hy1, hy2, hne⟩ := quadSubstDisperser_nonconst (by omega) hf'
    have hdot_eq : ∀ y : Word, y.length = n - 1 →
        dotMod2 mask (insertBit y i (dotMod2 mask' y)) = false := by
      intro y hy
      have haux : ∀ (a b : Word) (idx : Nat) (bit : Bool),
          a.length = b.length + 1 → idx < a.length →
          dotMod2 a (insertBit b idx bit) =
            xor (OracleCircuit.lookup a idx && bit) (dotMod2 (dropBit a idx) b) := by
        intro a
        induction a with
        | nil => intro _ _ _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
        | cons x xs ih =>
            intro b idx bit hlen hlt
            cases idx with
            | zero =>
                simp only [insertBit, List.take_zero, List.drop_zero, List.nil_append,
                  List.singleton_append, dropBit, List.drop_succ_cons, dotMod2,
                  OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some]
            | succ idx' =>
                cases b with
                | nil =>
                    simp only [List.length_cons, List.length_nil] at hlen hlt
                    omega
                | cons y ys =>
                    simp only [insertBit, List.take_succ_cons, List.drop_succ_cons,
                      List.cons_append, dropBit, dotMod2, OracleCircuit.lookup,
                      List.getElem?_cons_succ]
                    change xor (x && y) (dotMod2 xs (insertBit ys idx' bit)) =
                      xor (OracleCircuit.lookup xs idx' && bit)
                        (xor (x && y) (dotMod2 (dropBit xs idx') ys))
                    rw [ih ys idx' bit (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hlt)]
                    cases (x && y) <;> cases (OracleCircuit.lookup xs idx' && bit) <;>
                      cases dotMod2 (dropBit xs idx') ys <;> rfl
      have h1 := haux mask y i (dotMod2 mask' y) (by omega) (hm.symm ▸ hi)
      rw [hmi, Bool.true_and] at h1
      rw [h1]
      exact Bool.xor_self _
    have hv1 : restrictQuadStep s f y₁ = c := by
      dsimp only [restrictQuadStep, QuadStep.liftWord, QuadStep.varIdx, QuadStep.rhsVal, s]
      rw [Bool.xor_false]
      rw [hall _ (insertBit_length hy1 hi), hdot_eq y₁ hy1, Bool.false_xor]
    have hv2 : restrictQuadStep s f y₂ = c := by
      dsimp only [restrictQuadStep, QuadStep.liftWord, QuadStep.varIdx, QuadStep.rhsVal, s]
      rw [Bool.xor_false]
      rw [hall _ (insertBit_length hy2 hi), hdot_eq y₂ hy2, Bool.false_xor]
    rw [hv1, hv2] at hne
    exact hne rfl

/-- Helper shifting a wire index up past an inserted coordinate `i`. -/
def shiftUpIdx (i idx : Nat) : Nat :=
  if idx < i then idx else idx + 1

/-- Lifting a `QuadStep (n - 1)` to `QuadStep n` by skipping an ignored coordinate `i < n`. -/
def liftQuadStepSkip {n : Nat} (i : Nat) : QuadStep (n - 1) → QuadStep n
  | .const p b => .const (shiftUpIdx i p) b
  | .affine p mask c => .affine (shiftUpIdx i p) (insertBit mask (if p < i then i - 1 else i) false) c
  | .andPair p j l a b c =>
      let i' := if p < i then i - 1 else i
      .andPair (shiftUpIdx i p) (shiftUpIdx i' j) (shiftUpIdx i' l) a b c

/-- Exact piecewise lookup formula for `insertBit w k x`. -/
theorem lookup_insertBit_cases {w : Word} {k u : Nat} {x : Bool}
    (hk : k ≤ w.length) (hu : u < w.length + 1) :
    OracleCircuit.lookup (insertBit w k x) u =
      if u < k then OracleCircuit.lookup w u
      else if u = k then x
      else OracleCircuit.lookup w (u - 1) := by
  dsimp only [insertBit]
  have htk : (w.take k).length = k := by rw [List.length_take]; omega
  have hlen1 : (w.take k ++ [x]).length = k + 1 := by
    rw [List.length_append, htk, List.length_singleton]
  have htot : ((w.take k ++ [x]) ++ w.drop k).length = w.length + 1 := by
    rw [List.length_append, hlen1, List.length_drop]; omega
  by_cases h1 : u < k
  · simp only [h1, ↓reduceIte]
    rw [lookup_append_left_lt (by rw [hlen1]; omega),
      lookup_append_left_lt (by rw [htk]; omega),
      lookup_eq_getElem (by rw [htk]; omega), List.getElem_take,
      ← lookup_eq_getElem (by omega)]
  · by_cases h2 : u = k
    · subst h2
      simp only [Nat.lt_irrefl, ↓reduceIte]
      rw [lookup_append_left_lt (by rw [hlen1]; omega),
        lookup_eq_getElem (by rw [hlen1]; omega),
        List.getElem_append_right (by omega)]
      have hsub : u - (w.take u).length = 0 := by omega
      simp only [hsub, List.getElem_cons_zero]
    · simp only [h1, h2, ↓reduceIte]
      rw [lookup_eq_getElem (by rw [htot]; omega),
        List.getElem_append_right (by rw [hlen1]; omega)]
      have hsub : u - (w.take k ++ [x]).length = u - 1 - k := by omega
      simp only [hsub, List.getElem_drop]
      have hadd : k + (u - 1 - k) = u - 1 := by omega
      have hu1 : u - 1 < w.length := by omega
      simp only [hadd]
      rw [← lookup_eq_getElem hu1]

/-- Re-inserting bit `k` after `dropBit u k` recovers the original word `u`. -/
theorem insertBit_dropBit_eq {u : Word} {k : Nat} (hk : k < u.length) :
    insertBit (dropBit u k) k (OracleCircuit.lookup u k) = u := by
  have hdl : (dropBit u k).length = u.length - 1 := dropBit_length hk
  refine List.ext_getElem (by rw [insertBit_length (n := u.length) hdl hk]) fun t ht1 ht2 => ?_
  rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2]
  rw [lookup_insertBit_cases (by omega) (by omega)]
  have htk : (u.take k).length = k := by rw [List.length_take]; omega
  by_cases h1 : t < k
  · simp only [h1, ↓reduceIte, dropBit]
    rw [lookup_append_left_lt (by rw [htk]; omega),
      lookup_eq_getElem (by rw [htk]; omega), List.getElem_take,
      ← lookup_eq_getElem ht2]
  · by_cases h2 : t = k
    · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
    · simp only [h1, h2, ↓reduceIte, dropBit]
      rw [lookup_eq_getElem (by rw [List.length_append, htk, List.length_drop]; omega),
        List.getElem_append_right (by rw [htk]; omega), List.getElem_drop]
      have hidx : k + 1 + (t - 1 - (u.take k).length) = t := by omega
      simp only [hidx, ← lookup_eq_getElem ht2]

/-- `lookup` after `insertBit` at `shiftUpIdx`. -/
theorem lookup_insertBit_shiftUp {z : Word} {i idx : Nat} {b : Bool}
    (hi : i ≤ z.length) (hidx : idx < z.length) :
    OracleCircuit.lookup (insertBit z i b) (shiftUpIdx i idx) = OracleCircuit.lookup z idx := by
  dsimp only [shiftUpIdx]
  by_cases hlt : idx < i
  · simp only [hlt, ↓reduceIte]
    rw [lookup_insertBit_cases hi (by omega)]
    simp only [hlt, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]
    rw [lookup_insertBit_cases hi (by omega)]
    have h1 : ¬ (idx + 1 < i) := by omega
    have h2 : idx + 1 ≠ i := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel]

/-- `insertBit` commutation for distinct indices: inserting `b₁` at `shiftUpIdx i p` after inserting
`b₂` at `i' = (if p < i then i - 1 else i)` equals inserting `b₂` at `i` after inserting `b₁` at
`p`. -/
theorem insertBit_comm_shiftUp {z : Word} {n i p : Nat} {b₁ b₂ : Bool}
    (hz : z.length = n - 2) (hi : i < n) (hp : p < n - 1) :
    let i' := if p < i then i - 1 else i
    insertBit (insertBit z i' b₂) (shiftUpIdx i p) b₁ =
      insertBit (insertBit z p b₁) i b₂ := by
  intro i'
  have hlen_l : (insertBit (insertBit z i' b₂) (shiftUpIdx i p) b₁).length = n := by
    have h1 : (insertBit z i' b₂).length = n - 1 := by
      apply insertBit_length (n := n - 1) (by omega)
      dsimp only [i']; split <;> omega
    apply insertBit_length (n := n) h1
    dsimp only [shiftUpIdx]; split <;> omega
  have hlen_r : (insertBit (insertBit z p b₁) i b₂).length = n := by
    have h1 : (insertBit z p b₁).length = n - 1 := insertBit_length (n := n - 1) (by omega) hp
    exact insertBit_length (n := n) h1 hi
  refine List.ext_getElem (hlen_l.trans hlen_r.symm) fun t ht1 ht2 => ?_
  have htn : t < n := hlen_l ▸ ht1
  have h1_len : (insertBit z i' b₂).length = n - 1 := by
    apply insertBit_length (n := n - 1) (by omega)
    dsimp only [i']; split <;> omega
  have h2_len : (insertBit z p b₁).length = n - 1 :=
    insertBit_length (n := n - 1) (by omega) hp
  rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2]
  rw [lookup_insertBit_cases (by dsimp only [shiftUpIdx]; rw [h1_len]; split <;> omega)
    (by omega)]
  conv_rhs => rw [lookup_insertBit_cases (by rw [h2_len]; omega) (by omega)]
  dsimp only [shiftUpIdx, i']
  split
  · rename_i hpi
    have hlt1 : ∀ u, u < n - 1 →
        OracleCircuit.lookup (insertBit z (i - 1) b₂) u =
          if u < i - 1 then OracleCircuit.lookup z u
          else if u = i - 1 then b₂
          else OracleCircuit.lookup z (u - 1) :=
      fun u hu => lookup_insertBit_cases (by omega) (by omega)
    have hlt2 : ∀ u, u < n - 1 →
        OracleCircuit.lookup (insertBit z p b₁) u =
          if u < p then OracleCircuit.lookup z u
          else if u = p then b₁
          else OracleCircuit.lookup z (u - 1) :=
      fun u hu => lookup_insertBit_cases (by omega) (by omega)
    by_cases htp : t < p
    · have hti : t < i := by omega
      simp only [htp, hti, ↓reduceIte]
      rw [hlt1 t (by omega), hlt2 t (by omega)]
      have hti1 : t < i - 1 := by omega
      simp only [hti1, htp, ↓reduceIte]
    · by_cases hteqp : t = p
      · subst hteqp
        simp only [Nat.lt_irrefl, hpi, ↓reduceIte]
        rw [hlt2 t (by omega)]
        simp only [Nat.lt_irrefl, ↓reduceIte]
      · have hgtp : p < t := by omega
        simp only [htp, hteqp, ↓reduceIte]
        rw [hlt1 (t - 1) (by omega)]
        by_cases hti : t < i
        · simp only [hti, ↓reduceIte]
          rw [hlt2 t (by omega)]
          have h1 : t - 1 < i - 1 := by omega
          simp only [h1, htp, hteqp, ↓reduceIte]
        · by_cases hteqi : t = i
          · subst hteqi
            simp only [Nat.lt_irrefl, ↓reduceIte]
          · simp only [hti, hteqi, ↓reduceIte]
            rw [hlt2 (t - 1) (by omega)]
            have h1 : ¬ (t - 1 < i - 1) := by omega
            have h2 : t - 1 ≠ i - 1 := by omega
            have h3 : ¬ (t - 1 < p) := by omega
            have h4 : t - 1 ≠ p := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte]
  · rename_i hpi
    have hge : i ≤ p := Nat.le_of_not_lt hpi
    have hlt1 : ∀ u, u < n - 1 →
        OracleCircuit.lookup (insertBit z i b₂) u =
          if u < i then OracleCircuit.lookup z u
          else if u = i then b₂
          else OracleCircuit.lookup z (u - 1) :=
      fun u hu => lookup_insertBit_cases (by omega) (by omega)
    have hlt2 : ∀ u, u < n - 1 →
        OracleCircuit.lookup (insertBit z p b₁) u =
          if u < p then OracleCircuit.lookup z u
          else if u = p then b₁
          else OracleCircuit.lookup z (u - 1) :=
      fun u hu => lookup_insertBit_cases (by omega) (by omega)
    by_cases hti : t < i
    · have htp1 : t < p + 1 := by omega
      simp only [hti, htp1, ↓reduceIte]
      rw [hlt1 t (by omega), hlt2 t (by omega)]
      have htp : t < p := by omega
      simp only [hti, htp, ↓reduceIte]
    · by_cases hteqi : t = i
      · subst hteqi
        have htp1 : t < p + 1 := by omega
        simp only [Nat.lt_irrefl, htp1, ↓reduceIte]
        rw [hlt1 t (by omega)]
        simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [hti, hteqi, ↓reduceIte]
        rw [hlt2 (t - 1) (by omega)]
        by_cases htp1 : t < p + 1
        · simp only [htp1, ↓reduceIte]
          rw [hlt1 t (by omega)]
          have htp : t - 1 < p := by omega
          simp only [hti, hteqi, htp, ↓reduceIte]
        · by_cases hteqp1 : t = p + 1
          · subst hteqp1
            simp only [Nat.lt_irrefl, ↓reduceIte]
            have h1 : ¬ (p < p) := Nat.lt_irrefl _
            simp only [Nat.add_sub_cancel, h1, ↓reduceIte]
          · simp only [htp1, hteqp1, ↓reduceIte]
            rw [hlt1 (t - 1) (by omega)]
            have h1 : ¬ (t - 1 < i) := by omega
            have h2 : t - 1 ≠ i := by omega
            have h3 : ¬ (t - 1 < p) := by omega
            have h4 : t - 1 ≠ p := by omega
            simp only [h1, h2, h3, h4, ↓reduceIte]

/-- `dotMod2` ignoring an inserted `false` bit at position `k`. -/
theorem dotMod2_insertBit_false {mask z : Word} {k : Nat} {b : Bool}
    (h : mask.length = z.length) (hk : k ≤ z.length) :
    dotMod2 (insertBit mask k false) (insertBit z k b) = dotMod2 mask z := by
  induction mask generalizing z k with
  | nil =>
      cases z with
      | nil =>
          have hk0 : k = 0 := by simp only [List.length_nil] at hk; omega
          subst hk0
          simp only [insertBit, List.take_zero, List.drop_zero, List.nil_append,
            List.singleton_append, dotMod2, Bool.false_and, Bool.false_xor]
      | cons _ _ => cases h
  | cons m ms ih =>
      cases z with
      | nil => cases h
      | cons x xs =>
          cases k with
          | zero =>
              simp only [insertBit, List.take_zero, List.drop_zero, List.nil_append,
                List.singleton_append, dotMod2, Bool.false_and, Bool.false_xor]
          | succ k' =>
              simp only [insertBit, List.take_succ_cons, List.drop_succ_cons, List.cons_append,
                dotMod2]
              change xor (m && x) (dotMod2 (insertBit ms k' false) (insertBit xs k' b)) =
                xor (m && x) (dotMod2 ms xs)
              rw [ih (Nat.succ.inj h) (Nat.le_of_succ_le_succ hk)]

/-- Unused-variable closure for `IsQuadSubstDisperser`: if `f` ignores input coordinate `i < n`,
then `d ≥ 2` and the restricted function `fun z' => f (insertBit z' i false)` is an
`(n - 1, d - 1)`-quadratic-substitution disperser. -/
theorem isQuadSubstDisperser_unused {n d i : Nat} {f : Word → Bool}
    (h2 : 2 ≤ n) (hi : i < n)
    (hunused : ∀ z' : Word, z'.length = n - 1 →
      f (insertBit z' i false) = f (insertBit z' i true))
    (hf : IsQuadSubstDisperser n f d) :
    2 ≤ d ∧ IsQuadSubstDisperser (n - 1) (fun z' => f (insertBit z' i false)) (d - 1) := by
  -- Helper: lift a `QuadProgram (n - 1) k` to a `QuadProgram n (k + 1)` keeping coordinate `i` free
  have hlift : ∀ (m k : Nat) (P : QuadProgram (m - 1) k),
      2 ≤ m → P.Valid → ∀ (idx : Nat), idx < m →
      ∃ (Q : QuadProgram m (k + 1)) (idx' : Nat),
        Q.Valid ∧ idx' < k + 1 ∧
        ∀ (y : Word) (b : Bool), y.length = k →
          Q.liftWord (insertBit y idx' b) = insertBit (P.liftWord y) idx b := by
    intro m k P
    generalize hm1 : m - 1 = m' at P
    induction P generalizing m with
    | nil k =>
        intro hm _ idx hidx
        have hmk : m = k + 1 := by omega
        subst hmk
        refine ⟨.nil (k + 1), idx, trivial, hidx, fun y b hy => ?_⟩
        rfl
    | @cons m₁ k s rest ih =>
        intro hm hv idx hidx
        have hm1_eq : m₁ = m - 1 := hm1.symm
        subst hm1_eq
        have h2' : 2 ≤ m - 1 ∨ m - 1 = 1 := by
          have : 1 ≤ m - 1 := hv.1
          omega
        -- Lift `s : QuadStep (m - 1)` skipping `idx`
        let idx_next := if s.varIdx < idx then idx - 1 else idx
        have hidx_next : idx_next < m - 1 := by
          dsimp only [idx_next]
          have hsv : s.varIdx < m - 1 := by
            cases s with
            | const _ _ => exact hv.2.1
            | affine _ _ _ => exact hv.2.1.1
            | andPair _ _ _ _ _ _ => exact hv.2.1.1
          split <;> omega
        -- Handle `m - 1 = 1` vs `2 ≤ m - 1`
        rcases h2' with hm_ge3 | hm_eq2
        · obtain ⟨Qrest, idx', hQv, hidx', hQeq⟩ :=
            ih (m - 1) rfl hm_ge3 hv.2.2 idx_next hidx_next
          let s' : QuadStep m := liftQuadStepSkip idx s
          have hs'_val : s'.Valid := by
            cases s with
            | const p b =>
                dsimp only [s', liftQuadStepSkip, QuadStep.Valid, shiftUpIdx]
                have hp : p < m - 1 := hv.2.1
                split <;> omega
            | affine p mask c =>
                dsimp only [s', liftQuadStepSkip, QuadStep.Valid, shiftUpIdx]
                have hp : p < m - 1 := hv.2.1.1
                have hml : mask.length = m - 1 - 1 := hv.2.1.2
                refine ⟨by split <;> omega, ?_⟩
                apply insertBit_length (n := m - 1) (by omega)
                split <;> omega
            | andPair p j l a b c =>
                dsimp only [s', liftQuadStepSkip, QuadStep.Valid, shiftUpIdx]
                rcases hv.2.1 with ⟨hp, hj, hl, hne⟩
                refine ⟨by split <;> omega, ?_, ?_, ?_⟩
                · by_cases h1 : p < idx <;> simp only [h1, ↓reduceIte] <;> split <;> omega
                · by_cases h1 : p < idx <;> simp only [h1, ↓reduceIte] <;> split <;> omega
                · by_cases h1 : p < idx <;> simp only [h1, ↓reduceIte] <;>
                    split <;> split <;> omega
          refine ⟨.cons s' Qrest, idx', ⟨by omega, hs'_val, hQv⟩, hidx', fun y b hy => ?_⟩
          dsimp only [QuadProgram.liftWord]
          rw [hQeq y b hy]
          have hrl : (rest.liftWord y).length = m - 2 := by
            have := rest.liftWord_length hv.2.2 hy
            omega
          have hcomm : s'.liftWord (insertBit (rest.liftWord y) idx_next b) =
              insertBit (s.liftWord (rest.liftWord y)) idx b := by
            cases s with
            | const p b0 =>
                exact insertBit_comm_shiftUp hrl hidx hv.2.1
            | affine p mask c =>
                have hrhs : (liftQuadStepSkip (n := m) idx
                    (QuadStep.affine (n := m - 1) p mask c)).rhsVal
                    (insertBit (rest.liftWord y) idx_next b) =
                    (QuadStep.affine (n := m - 1) p mask c).rhsVal (rest.liftWord y) := by
                  have hidx_eq : idx_next = if p < idx then idx - 1 else idx := rfl
                  have hp : p < m - 1 := hv.2.1.1
                  rw [hidx_eq]
                  dsimp only [liftQuadStepSkip, QuadStep.rhsVal]
                  rw [dotMod2_insertBit_false (by rw [hv.2.1.2]; omega)
                    (by rw [hrl]; split <;> omega)]
                dsimp only [QuadStep.liftWord]
                rw [hrhs]
                exact insertBit_comm_shiftUp hrl hidx hv.2.1.1
            | andPair p j l a b0 c =>
                have hrhs : (liftQuadStepSkip (n := m) idx
                    (QuadStep.andPair (n := m - 1) p j l a b0 c)).rhsVal
                    (insertBit (rest.liftWord y) idx_next b) =
                    (QuadStep.andPair (n := m - 1) p j l a b0 c).rhsVal (rest.liftWord y) := by
                  have hidx_eq : idx_next = if p < idx then idx - 1 else idx := rfl
                  have hp : p < m - 1 := hv.2.1.1
                  rw [hidx_eq]
                  dsimp only [liftQuadStepSkip, QuadStep.rhsVal]
                  have hi_le : (if p < idx then idx - 1 else idx) ≤ (rest.liftWord y).length := by
                    rw [hrl]; split <;> omega
                  rw [lookup_insertBit_shiftUp hi_le (by have := hv.2.1.2.1; omega),
                    lookup_insertBit_shiftUp hi_le (by have := hv.2.1.2.2.1; omega)]
                dsimp only [QuadStep.liftWord]
                rw [hrhs]
                exact insertBit_comm_shiftUp hrl hidx hv.2.1.1
          exact hcomm
        · -- `m - 1 = 1`, so `m = 2`, `rest : QuadProgram 0 k`, hence `k = 0` and `rest = .nil 0`
          have hm2 : m = 2 := by omega
          have hk0 : k = 0 := by
            have hstep := rest.varCount_add_steps hv.2.2
            omega
          subst hm2
          subst hk0
          have hrest_nil : ∀ (y : Word), y.length = 0 → rest.liftWord y = [] := fun y hy =>
            List.eq_nil_of_length_eq_zero (by have := rest.liftWord_length hv.2.2 hy; omega)
          let s' : QuadStep 2 := liftQuadStepSkip idx s
          have hs'_val : s'.Valid := by
            cases s with
            | const p b =>
                dsimp only [s', liftQuadStepSkip, QuadStep.Valid, shiftUpIdx]
                have hp : p < 1 := hv.2.1
                split <;> omega
            | affine p mask c =>
                dsimp only [s', liftQuadStepSkip, QuadStep.Valid, shiftUpIdx]
                have hp : p < 1 := hv.2.1.1
                have hml : mask.length = 0 := hv.2.1.2
                refine ⟨by split <;> omega, ?_⟩
                apply insertBit_length (n := 1) (by omega)
                split <;> omega
            | andPair p j l a b c =>
                rcases hv.2.1 with ⟨_, hj, _, _⟩
                omega
          refine ⟨.cons s' (.nil 1), 0, ⟨by omega, hs'_val, trivial⟩, Nat.zero_lt_one,
            fun y b hy => ?_⟩
          have hy0 : y = [] := List.eq_nil_of_length_eq_zero hy
          subst hy0
          have hrl : (rest.liftWord []).length = 2 - 2 := by
            rw [hrest_nil [] rfl]; rfl
          have hidx0 : idx_next = 0 := by omega
          dsimp only [QuadProgram.liftWord]
          have hins0 : insertBit [] 0 b = insertBit (rest.liftWord []) idx_next b := by
            rw [hrest_nil [] rfl, hidx0]
          have hcomm : s'.liftWord (insertBit (rest.liftWord []) idx_next b) =
              insertBit (s.liftWord (rest.liftWord [])) idx b := by
            cases s with
            | const p b0 => exact insertBit_comm_shiftUp hrl hidx hv.2.1
            | affine p mask c =>
                have hrhs : (liftQuadStepSkip (n := 2) idx
                    (QuadStep.affine (n := 1) p mask c)).rhsVal
                    (insertBit (rest.liftWord []) idx_next b) =
                    (QuadStep.affine (n := 1) p mask c).rhsVal (rest.liftWord []) := by
                  have hidx_eq : idx_next = if p < idx then idx - 1 else idx := rfl
                  have hp : p < 1 := hv.2.1.1
                  rw [hidx_eq]
                  dsimp only [liftQuadStepSkip, QuadStep.rhsVal]
                  rw [dotMod2_insertBit_false (by rw [hv.2.1.2]; omega)
                    (by rw [hrl]; split <;> omega)]
                dsimp only [QuadStep.liftWord]
                rw [hrhs]
                exact insertBit_comm_shiftUp hrl hidx hv.2.1.1
            | andPair p j l a b0 c => rcases hv.2.1 with ⟨_, hj, _, _⟩; omega
          change s'.liftWord (insertBit [] 0 b) = insertBit (s.liftWord (rest.liftWord [])) idx b
          rw [hins0]
          exact hcomm
  -- First show `2 ≤ d`
  have hd2 : 2 ≤ d := by
    by_contra hlt
    have hd1 : d = 1 := by have := hf.1; omega
    subst hd1
    -- Build a `QuadProgram (n - 1) 0` setting all `n - 1` variables to `false`
    have hconstProg : ∀ m : Nat, ∃ P : QuadProgram m 0, P.Valid := by
      intro m
      induction m with
      | zero => exact ⟨.nil 0, trivial⟩
      | succ m ih =>
          obtain ⟨P, hP⟩ := ih
          exact ⟨.cons (.const 0 false) P, ⟨Nat.succ_pos m, Nat.succ_pos m, hP⟩⟩
    obtain ⟨P0, hP0⟩ := hconstProg (n - 1)
    obtain ⟨Q, idx', hQv, hidx', hQeq⟩ := hlift n 0 P0 h2 hP0 i hi
    obtain ⟨y₁, y₂, h1, h2', hne⟩ := hf.2 1 Q (Nat.le_refl 1) hQv
    have hidx0 : idx' = 0 := by omega
    subst hidx0
    cases y₁ with
    | nil => cases h1
    | cons b₁ t₁ =>
        cases t₁ with
        | cons _ _ => cases h1
        | nil =>
            cases y₂ with
            | nil => cases h2'
            | cons b₂ t₂ =>
                cases t₂ with
                | cons _ _ => cases h2'
                | nil =>
                    have heq1 : [b₁] = insertBit [] 0 b₁ := rfl
                    have heq2 : [b₂] = insertBit [] 0 b₂ := rfl
                    rw [heq1, hQeq [] b₁ rfl, heq2, hQeq [] b₂ rfl] at hne
                    have hpl : (P0.liftWord []).length = n - 1 := P0.liftWord_length hP0 rfl
                    cases b₁ <;> cases b₂
                    · exact hne rfl
                    · exact hne (hunused _ hpl)
                    · exact hne (hunused _ hpl).symm
                    · exact hne rfl
  refine ⟨hd2, by omega, fun k P hdk hPv => ?_⟩
  obtain ⟨Q, idx', hQv, hidx', hQeq⟩ := hlift n k P h2 hPv i hi
  obtain ⟨u₁, u₂, hu1, hu2, hne⟩ := hf.2 (k + 1) Q (by omega) hQv
  let y₁ := dropBit u₁ idx'
  let y₂ := dropBit u₂ idx'
  have hy1 : y₁.length = k := by rw [dropBit_length (hu1.symm ▸ hidx'), hu1]; omega
  have hy2 : y₂.length = k := by rw [dropBit_length (hu2.symm ▸ hidx'), hu2]; omega
  have hu_ins : ∀ (u : Word), u.length = k + 1 →
      insertBit (dropBit u idx') idx' (OracleCircuit.lookup u idx') = u :=
    fun u hu => insertBit_dropBit_eq (hu.symm ▸ hidx')
  refine ⟨y₁, y₂, hy1, hy2, ?_⟩
  rw [← hu_ins u₁ hu1, hQeq y₁ (OracleCircuit.lookup u₁ idx') hy1,
    ← hu_ins u₂ hu2, hQeq y₂ (OracleCircuit.lookup u₂ idx') hy2] at hne
  have hpl1 : (P.liftWord y₁).length = n - 1 := P.liftWord_length hPv hy1
  have hpl2 : (P.liftWord y₂).length = n - 1 := P.liftWord_length hPv hy2
  have hf1 : f (insertBit (P.liftWord y₁) i (OracleCircuit.lookup u₁ idx')) =
      f (insertBit (P.liftWord y₁) i false) := by
    cases OracleCircuit.lookup u₁ idx'
    · rfl
    · exact (hunused _ hpl1).symm
  have hf2 : f (insertBit (P.liftWord y₂) i (OracleCircuit.lookup u₂ idx')) =
      f (insertBit (P.liftWord y₂) i false) := by
    cases OracleCircuit.lookup u₂ idx'
    · rfl
    · exact (hunused _ hpl2).symm
  rw [hf1, hf2] at hne
  exact hne

/-- General affine-substitution closure for `NearMaxCircuitAndLinearBounds.IsAffineDisperser`:
substituting `x_i := dotMod2 mask x_{-i} ⊕ c` into an `(n, d)`-affine disperser yields an
`(n - 1, d)`-affine disperser. -/
theorem isAffineDisperser_substAffine {n d i : Nat} {mask : Word} {c : Bool} {f : Word → Bool}
    (hi : i < n) (_hm : mask.length = n - 1)
    (hf : IsAffineDisperser n f d) :
    IsAffineDisperser (n - 1)
      (fun z' => f (insertBit z' i (xor (dotMod2 mask z') c))) d := by
  intro A hAval hAinj
  let liftShift : Word := insertBit A.shift i (xor (dotMod2 mask A.shift) c)
  let liftVecs : List Word := A.vecs.map fun v => insertBit v i (dotMod2 mask v)
  let A' : AffineParamMap n d := ⟨liftShift, liftVecs⟩
  have hA'val : A'.Valid := by
    refine ⟨insertBit_length hAval.1 hi, by simp only [A', liftVecs, List.length_map, hAval.2.1], ?_⟩
    intro v hv
    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
    exact insertBit_length (hAval.2.2 u hu) hi
  have hzero_ins : insertBit (zeroWord (n - 1)) i false = zeroWord n := by
    refine List.ext_getElem (by rw [insertBit_length (zeroWord_length (n - 1)) hi, zeroWord_length])
      fun t ht1 ht2 => ?_
    rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2, lookup_zeroWord]
    rw [lookup_insertBit_cases (by rw [zeroWord_length]; omega)
      (by rw [zeroWord_length]; rw [zeroWord_length] at ht2; omega)]
    by_cases h1 : t < i
    · simp only [h1, ↓reduceIte, lookup_zeroWord]
    · by_cases h2 : t = i
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte, lookup_zeroWord]
  have hwx_ins : ∀ (u w : Word) (a b : Bool),
      u.length = n - 1 → w.length = n - 1 →
      wordXor (insertBit u i a) (insertBit w i b) =
        insertBit (wordXor u w) i (xor a b) := by
    intro u w a b hu hw
    have hu' : (insertBit u i a).length = n := insertBit_length hu hi
    have hw' : (insertBit w i b).length = n := insertBit_length hw hi
    have hwx_len : (wordXor u w).length = n - 1 := wordXor_len hu hw
    refine List.ext_getElem
      (by rw [wordXor_len hu' hw', insertBit_length hwx_len hi]) fun t ht1 ht2 => ?_
    rw [← lookup_eq_getElem ht1, ← lookup_eq_getElem ht2]
    rw [lookup_wordXor hu' hw']
    rw [lookup_insertBit_cases (by omega) (by rw [insertBit_length hwx_len hi] at ht2; omega)]
    rw [lookup_insertBit_cases (by omega) (by rw [insertBit_length hwx_len hi] at ht2; omega)]
    rw [lookup_insertBit_cases (by omega) (by rw [insertBit_length hwx_len hi] at ht2; omega)]
    by_cases h1 : t < i
    · simp only [h1, ↓reduceIte, lookup_wordXor hu hw]
    · by_cases h2 : t = i
      · subst h2; simp only [Nat.lt_irrefl, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte, lookup_wordXor hu hw]
  have hlc_len_aux : ∀ (vs : List Word) (ys : Word), (∀ v ∈ vs, v.length = n - 1) →
      (linCombAux (n - 1) vs ys).length = n - 1 := by
    intro vs; induction vs with
    | nil => intro _ _; exact List.length_replicate
    | cons u us ihu =>
        intro ys hus
        cases ys with
        | nil => exact List.length_replicate
        | cons b bs =>
            dsimp only [linCombAux]
            cases b
            · exact ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw))
            · exact wordXor_len (hus u List.mem_cons_self)
                (ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw)))
  have hlin_lift : ∀ (vs : List Word) (y : Word), (∀ v ∈ vs, v.length = n - 1) →
      linCombAux n (vs.map fun v => insertBit v i (dotMod2 mask v)) y =
        insertBit (linCombAux (n - 1) vs y) i (dotMod2 mask (linCombAux (n - 1) vs y)) := by
    intro vs
    induction vs with
    | nil =>
        intro y _
        change zeroWord n = insertBit (zeroWord (n - 1)) i (dotMod2 mask (zeroWord (n - 1)))
        rw [dotMod2_zeroWord_right, hzero_ins]
    | cons v vs ih =>
        intro y hvs
        have hv : v.length = n - 1 := hvs v List.mem_cons_self
        have hrest : ∀ u ∈ vs, u.length = n - 1 := fun u hu => hvs u (List.mem_cons_of_mem v hu)
        cases y with
        | nil =>
            change zeroWord n = insertBit (zeroWord (n - 1)) i (dotMod2 mask (zeroWord (n - 1)))
            rw [dotMod2_zeroWord_right, hzero_ins]
        | cons b bs =>
            cases b
            · simp only [List.map_cons, linCombAux, Bool.false_eq_true, ↓reduceIte]
              exact ih bs hrest
            · simp only [List.map_cons, linCombAux, ↓reduceIte]
              rw [ih bs hrest]
              have hrest_len : (linCombAux (n - 1) vs bs).length = n - 1 :=
                hlc_len_aux vs bs hrest
              rw [dotMod2_wordXor_right mask v _ (hv.trans hrest_len.symm)]
              exact hwx_ins v (linCombAux (n - 1) vs bs) _ _ hv hrest_len
  have hA'eval : ∀ y : Word,
      A'.eval y = insertBit (A.eval y) i (xor (dotMod2 mask (A.eval y)) c) := by
    intro y
    dsimp only [AffineParamMap.eval, A', liftShift, liftVecs]
    rw [hlin_lift A.vecs y hAval.2.2]
    have hlc_len : (linCombAux (n - 1) A.vecs y).length = n - 1 :=
      hlc_len_aux A.vecs y hAval.2.2
    rw [hwx_ins A.shift (linCombAux (n - 1) A.vecs y) _ _ hAval.1 hlc_len,
      dotMod2_wordXor_right mask A.shift _ (hAval.1.trans hlc_len.symm)]
    have hbit : xor (xor (dotMod2 mask A.shift) c) (dotMod2 mask (linCombAux (n - 1) A.vecs y)) =
        xor (xor (dotMod2 mask A.shift) (dotMod2 mask (linCombAux (n - 1) A.vecs y))) c := by
      cases dotMod2 mask A.shift <;> cases dotMod2 mask (linCombAux (n - 1) A.vecs y) <;>
        cases c <;> rfl
    rw [hbit]
  have hA'inj : A'.Injective := by
    intro y₁ y₂ h1 h2 heq
    rw [hA'eval y₁, hA'eval y₂] at heq
    have hdrop := congrArg (fun w => dropBit w i) heq
    rw [dropBit_insertBit (A.eval_length hAval y₁) hi,
      dropBit_insertBit (A.eval_length hAval y₂) hi] at hdrop
    exact hAinj y₁ y₂ h1 h2 hdrop
  obtain ⟨y₁, y₂, h1, h2, hne⟩ := hf A' hA'val hA'inj
  rw [hA'eval y₁, hA'eval y₂] at hne
  exact ⟨y₁, y₂, h1, h2, hne⟩

/-- **FGHK (2016) Delayed-Affine Linearization Theorem:**
Every `(n, d)`-affine disperser survives any valid `QuadProgram n k` of `a` affine/constant steps
and `q` quadratic `andPair` steps whenever `d + q ≤ k` (equivalently `a + 2 * q ≤ n - d`).
Each `andPair` step `x_i := (x_j ⊕ a) ∧ (x_l ⊕ b) ⊕ c` is linearized on the fly by fixing `x_j := a`,
turning `x_i := c` into a constant substitution at the cost of one additional affine equation. -/
theorem affineDisperser_survives_quadProgram {n k d : Nat} {f : Word → Bool}
    (P : QuadProgram n k) (hv : P.Valid) (hdk : d + P.quadCount ≤ k)
    (hf : IsAffineDisperser n f d) :
    ∃ y₁ y₂ : Word, y₁.length = k ∧ y₂.length = k ∧ f (P.liftWord y₁) ≠ f (P.liftWord y₂) := by
  -- Stronger invariant: `fun y => f (P.liftWord y)` is an `(k, d + P.quadCount)`-affine disperser
  -- No: fixing `x_j = a` collapses `andPair` to `const`, so `f ∘ P.liftWord` contains an affine
  -- subspace of dimension `k - P.quadCount ≥ d` — prove directly by induction on `P`!
  have hcore : ∀ {m r : Nat} (Q : QuadProgram m r), Q.Valid →
      ∀ (g : Word → Bool) (d₀ : Nat), d₀ + Q.quadCount ≤ r → IsAffineDisperser m g d₀ →
      ∃ y₁ y₂ : Word, y₁.length = r ∧ y₂.length = r ∧ g (Q.liftWord y₁) ≠ g (Q.liftWord y₂) := by
    intro m r Q
    induction Q with
    | nil r =>
        intro _ g d₀ hdk hg
        -- `g` is an `(r, d₀)`-affine disperser with `d₀ ≤ r`, so take the standard `d₀`-prefix map
        let A : AffineParamMap r d₀ :=
          ⟨zeroWord r, (List.range d₀).map fun j => unitWord r j⟩
        have hAval : A.Valid := by
          refine ⟨zeroWord_length r, by simp only [A, List.length_map, List.length_range], ?_⟩
          intro v hv
          rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
          exact unitWord_length r j
        have hAeval : ∀ y : Word, y.length = d₀ →
            ∀ t : Nat, t < r →
              OracleCircuit.lookup (A.eval y) t =
                if t < d₀ then OracleCircuit.lookup y t else false := by
          intro y hy t ht
          dsimp only [AffineParamMap.eval, A]
          have hlc_len : (linCombAux r ((List.range d₀).map (unitWord r)) y).length = r := by
            have hvs : ∀ v ∈ (List.range d₀).map (unitWord r), v.length = r := by
              intro v hv; rcases List.mem_map.mp hv with ⟨_, _, rfl⟩; exact unitWord_length r _
            have haux_len : ∀ (vs : List Word) (ys : Word), (∀ v ∈ vs, v.length = r) →
                (linCombAux r vs ys).length = r := by
              intro vs; induction vs with
              | nil => intro _ _; exact List.length_replicate
              | cons v vs ihv =>
                  intro ys hvs'
                  cases ys with
                  | nil => exact List.length_replicate
                  | cons b bs =>
                      dsimp only [linCombAux]
                      cases b
                      · exact ihv bs (fun w hw => hvs' w (List.mem_cons_of_mem v hw))
                      · exact wordXor_len (hvs' v List.mem_cons_self)
                          (ihv bs (fun w hw => hvs' w (List.mem_cons_of_mem v hw)))
            exact haux_len _ y hvs
          rw [wordXor_zeroWord_left hlc_len]
          -- Show `lookup (linCombAux r (map (unitWord r) (range d₀)) y) t = if t < d₀ then lookup y t else false`
          have haux : ∀ (s : Nat) (ys : Word), s ≤ r → ys.length = s →
              OracleCircuit.lookup (linCombAux r ((List.range s).map (unitWord r)) ys) t =
                if t < s then OracleCircuit.lookup ys t else false := by
            intro s
            induction s with
            | zero =>
                intro ys _ _
                simp only [List.range_zero, List.map_nil, linCombAux, Nat.not_lt_zero, ↓reduceIte]
                exact lookup_zeroWord r t
            | succ s ihs =>
                intro ys hsr hys
                have hsplit : (List.range (s + 1)).map (unitWord r) =
                    (List.range s).map (unitWord r) ++ [unitWord r s] := by
                  rw [List.range_succ, List.map_append, List.map_singleton]
                rw [hsplit]
                -- Compute `linCombAux` on `us ++ [e]`
                have hlc_app : ∀ (us : List Word) (e : Word) (zs : Word),
                    (∀ u ∈ us, u.length = r) → e.length = r → zs.length = us.length + 1 →
                    linCombAux r (us ++ [e]) zs =
                      wordXor (linCombAux r us (zs.take us.length))
                        (if OracleCircuit.lookup zs us.length then e else zeroWord r) := by
                  intro us
                  induction us with
                  | nil =>
                      intro e zs _ he hzs
                      cases zs with
                      | nil => cases hzs
                      | cons b bs =>
                          cases bs with
                          | cons _ _ => cases hzs
                          | nil =>
                              simp only [List.nil_append, List.length_nil,
                                linCombAux, OracleCircuit.lookup, List.getElem?_cons_zero,
                                Option.getD_some]
                              cases b
                              · simp only [Bool.false_eq_true, ↓reduceIte]
                                exact (wordXor_zeroWord_left (zeroWord_length r)).symm
                              · simp only [↓reduceIte]
                                exact wordXor_comm_eq e (zeroWord r)
                  | cons u us ihu =>
                      intro e zs hus he hzs
                      cases zs with
                      | nil => cases hzs
                      | cons b bs =>
                          have hbs : bs.length = us.length + 1 := Nat.succ.inj hzs
                          have ihu' := ihu e bs (fun w hw => hus w (List.mem_cons_of_mem u hw)) he hbs
                          simp only [List.cons_append, List.length_cons, List.take_succ_cons,
                            linCombAux, OracleCircuit.lookup, List.getElem?_cons_succ]
                          change (if b then wordXor u (linCombAux r (us ++ [e]) bs)
                            else linCombAux r (us ++ [e]) bs) =
                            wordXor (if b then wordXor u (linCombAux r us (bs.take us.length))
                              else linCombAux r us (bs.take us.length))
                              (if OracleCircuit.lookup bs us.length then e else zeroWord r)
                          rw [ihu']
                          cases b
                          · simp only [Bool.false_eq_true, ↓reduceIte]
                          · simp only [↓reduceIte]; exact (wordXor_assoc_eq u _ _).symm
                have hvs_s : ∀ u ∈ (List.range s).map (unitWord r), u.length = r := by
                  intro u hu; rcases List.mem_map.mp hu with ⟨_, _, rfl⟩; exact unitWord_length r _
                have hlen_us : ((List.range s).map (unitWord r)).length = s := by simp
                rw [hlc_app _ (unitWord r s) ys hvs_s (unitWord_length r s) (by rw [hlen_us, hys])]
                have hl1 : (linCombAux r ((List.range s).map (unitWord r))
                    (ys.take ((List.range s).map (unitWord r)).length)).length = r := by
                  have haux_len : ∀ (us : List Word) (zs : Word), (∀ u ∈ us, u.length = r) →
                      (linCombAux r us zs).length = r := by
                    intro us; induction us with
                    | nil => intro _ _; exact List.length_replicate
                    | cons u us ihu =>
                        intro zs hus
                        cases zs with
                        | nil => exact List.length_replicate
                        | cons b bs =>
                            dsimp only [linCombAux]
                            cases b
                            · exact ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw))
                            · exact wordXor_len (hus u List.mem_cons_self)
                                (ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw)))
                  exact haux_len _ _ hvs_s
                have hl2 : (if OracleCircuit.lookup ys ((List.range s).map (unitWord r)).length
                    then unitWord r s else zeroWord r).length = r := by
                  split
                  · exact unitWord_length r s
                  · exact zeroWord_length r
                rw [lookup_wordXor hl1 hl2, hlen_us]
                rw [ihs (ys.take s) (by omega) (by rw [List.length_take]; omega)]
                by_cases hts : t < s
                · have hts1 : t < s + 1 := by omega
                  simp only [hts, hts1, ↓reduceIte]
                  have hlook_take : OracleCircuit.lookup (ys.take s) t = OracleCircuit.lookup ys t := by
                    rw [lookup_eq_getElem (by rw [List.length_take]; omega), List.getElem_take,
                      ← lookup_eq_getElem (by omega)]
                  rw [hlook_take]
                  split
                  · rw [lookup_unitWord ht, decide_eq_false (by omega), Bool.xor_false]
                  · rw [lookup_zeroWord, Bool.xor_false]
                · by_cases hteq : t = s
                  · subst hteq
                    simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, Bool.false_xor]
                    cases hb : OracleCircuit.lookup ys t
                    · simp only [Bool.false_eq_true, ↓reduceIte, lookup_zeroWord]
                    · simp only [↓reduceIte, lookup_unitWord ht, decide_true]
                  · have hnt1 : ¬ (t < s + 1) := by omega
                    simp only [hts, hnt1, ↓reduceIte, Bool.false_xor]
                    split
                    · rw [lookup_unitWord ht, decide_eq_false hteq]
                    · exact lookup_zeroWord r t
          exact haux d₀ y (by omega) hy
        have hAinj : A.Injective := by
          intro y₁ y₂ h1 h2 heq
          refine List.ext_getElem (h1.trans h2.symm) fun j hj1 hj2 => ?_
          have hjd : j < d₀ := h1 ▸ hj1
          have hjr : j < r := by omega
          have hl := congrArg (fun w => OracleCircuit.lookup w j) heq
          rw [hAeval y₁ h1 j hjr, hAeval y₂ h2 j hjr] at hl
          simp only [hjd, ↓reduceIte] at hl
          rw [← lookup_eq_getElem hj1, ← lookup_eq_getElem hj2]
          exact hl
        obtain ⟨y₁, y₂, h1, h2, hne⟩ := hg A hAval hAinj
        exact ⟨A.eval y₁, A.eval y₂, A.eval_length hAval y₁, A.eval_length hAval y₂, hne⟩
    | @cons m r s rest ih =>
        intro hv g d₀ hdk hg
        cases s with
        | const i b =>
            have hg' : IsAffineDisperser (m - 1) (restrictQuadStep (QuadStep.const (n := m) i b) g) d₀ :=
              isAffineDisperser_restrictVar hv.2.1 b hg
            dsimp only [QuadProgram.quadCount, QuadStep.isQuad] at hdk
            exact ih hv.2.2 _ d₀ (by omega) hg'
        | affine i mask c =>
            have hg' : IsAffineDisperser (m - 1) (restrictQuadStep (QuadStep.affine (n := m) i mask c) g) d₀ :=
              isAffineDisperser_substAffine hv.2.1.1 hv.2.1.2 hg
            dsimp only [QuadProgram.quadCount, QuadStep.isQuad] at hdk
            exact ih hv.2.2 _ d₀ (by omega) hg'
        | andPair i j l a b c =>
            -- On `x_j = a`, `(x_j ⊕ a) ∧ (x_l ⊕ b) ⊕ c = c`!
            -- Wait: `rest` may eliminate `x_j` later, so instead we compose `rest` with setting `x_j = a`?
            -- Even cleaner: restrict `g` along `x_i := c` (`d₀` unchanged) and restrict along `x_j := a`!
            -- Wait: `rest` lifts `y` to an `(m - 1)`-bit word `z'`, and `x_j` is bit `j` of `z'`.
            -- Instead, notice `g (andPair.liftWord z')` agrees with `g (insertBit z' i c)` whenever
            -- `lookup z' j = a`! So we only need `g_const` on `rest`? No, `rest.liftWord y` might
            -- not satisfy `lookup (rest.liftWord y) j = a` unless `rest` fixes or leaves `j` free!
            -- Wait: if we apply `andPair` FIRST (top of stack), `j` is a coordinate of `m - 1`,
            -- so `g' z' := g (andPair.liftWord z')` is NOT necessarily an `(m - 1, d₀ + 1)`-affine
            -- disperser unless we prove that every `(d₀ + 1)`-dim affine subspace of `{0,1}^{m-1}`
            -- contains a `d₀`-dim affine subspace on which `z'_j = a` — wait: what if `z'_j = !a` on
            -- the ENTIRE `(d₀ + 1)`-dim affine subspace `V`?!
            -- THEN on the ENTIRE `(d₀ + 1)`-dim affine subspace `V`, `z'_j = !a` IS CONSTANT,
            -- so `(z'_j ⊕ a) = true`, so `(z'_j ⊕ a) ∧ (z'_l ⊕ b) ⊕ c = z'_l ⊕ (b ⊕ c)` —
            -- WHICH IS AN **AFFINE** SUBSTITUTION `x_i := z'_l ⊕ (b ⊕ c)` ON ALL OF `V`!!
            -- OH!! BOTH CASES (`z'_j` non-const on `V` → half-space `z'_j = a` of dim `d₀`;
            -- `z'_j` const `a` on `V` → `x_i = c`; `z'_j` const `!a` on `V` → `x_i = z'_l ⊕ b ⊕ c`)
            -- ARE 100% AFFINE OF DIMENSION `≥ d₀`!!
            -- THEREFORE `restrictQuadStep (.andPair i j l a b c) g` IS LITERALLY AN
            -- `(m - 1, d₀ + 1)`-AFFINE DISPERSER!!
            have hg' : IsAffineDisperser (m - 1)
                (restrictQuadStep (QuadStep.andPair (n := m) i j l a b c) g) (d₀ + 1) := by
              intro A hAval hAinj
              have hlc_len_m1 : ∀ (vs : List Word) (ys : Word),
                  (∀ v ∈ vs, v.length = m - 1) →
                  (linCombAux (m - 1) vs ys).length = m - 1 := by
                intro vs; induction vs with
                | nil => intro _ _; exact List.length_replicate
                | cons u us ihu =>
                    intro ys hus
                    cases ys with
                    | nil => exact List.length_replicate
                    | cons bit bs =>
                        dsimp only [linCombAux]
                        cases bit
                        · exact ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw))
                        · exact wordXor_len (hus u List.mem_cons_self)
                            (ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw)))
              have hlc_zero_m1 : ∀ (vs : List Word) (ys : Word),
                  (∀ v ∈ vs, v.length = m - 1) →
                  (∀ v ∈ vs, OracleCircuit.lookup v j = false) →
                  OracleCircuit.lookup (linCombAux (m - 1) vs ys) j = false := by
                intro vs; induction vs with
                | nil => intro _ _ _; exact lookup_zeroWord (m - 1) j
                | cons u us ihu =>
                    intro ys hus h0s
                    cases ys with
                    | nil => exact lookup_zeroWord (m - 1) j
                    | cons bit bs =>
                        have hu := hus u List.mem_cons_self
                        have hrest := fun w hw => hus w (List.mem_cons_of_mem u hw)
                        have h0rest := fun w hw => h0s w (List.mem_cons_of_mem u hw)
                        cases bit
                        · simp only [linCombAux, Bool.false_eq_true, ↓reduceIte]
                          exact ihu bs hrest h0rest
                        · simp only [linCombAux, ↓reduceIte]
                          rw [lookup_wordXor hu (hlc_len_m1 us bs hrest),
                            h0s u List.mem_cons_self, ihu bs hrest h0rest, Bool.false_xor]
              -- Check whether coordinate `j` is constant across `A.vecs`
              by_cases hconst : ∀ v ∈ A.vecs, OracleCircuit.lookup v j = false
              · -- Coordinate `j` is constant `s0 := lookup A.shift j` on all of `A`!
                have hcoord : ∀ y : Word, OracleCircuit.lookup (A.eval y) j =
                    OracleCircuit.lookup A.shift j := by
                  intro y
                  dsimp only [AffineParamMap.eval]
                  rw [lookup_wordXor hAval.1 (hlc_len_m1 A.vecs y hAval.2.2),
                    hlc_zero_m1 A.vecs y hAval.2.2 hconst, Bool.xor_false]
                -- Drop the first basis vector of `A` to get a `d₀`-dim submap `Asub`
                cases hvecs : A.vecs with
                | nil =>
                    have hl0 := hAval.2.1
                    rw [hvecs] at hl0
                    cases hl0
                | cons v₀ vs =>
                    let Asub : AffineParamMap (m - 1) d₀ := ⟨A.shift, vs⟩
                    have hAsub_val : Asub.Valid := by
                      have hl0 := hAval.2.1
                      rw [hvecs] at hl0
                      exact ⟨hAval.1, Nat.succ.inj hl0,
                        fun w hw => hAval.2.2 w (hvecs ▸ List.mem_cons_of_mem v₀ hw)⟩
                    have hAsub_eval : ∀ y : Word, Asub.eval y = A.eval (false :: y) := by
                      intro y
                      dsimp only [AffineParamMap.eval, Asub]
                      rw [hvecs]
                      simp only [linCombAux, Bool.false_eq_true, ↓reduceIte]
                    have hAsub_inj : Asub.Injective := by
                      intro y₁ y₂ h1 h2 heq
                      rw [hAsub_eval y₁, hAsub_eval y₂] at heq
                      have := hAinj (false :: y₁) (false :: y₂) (by simp [h1]) (by simp [h2]) heq
                      exact (List.cons.inj this).2
                    by_cases hja : OracleCircuit.lookup A.shift j = a
                    · -- `x_j = a` on all of `Asub`, so `andPair` = `const c`!
                      have hgc := isAffineDisperser_restrictVar hv.2.1.1 c hg
                      obtain ⟨y₁, y₂, h1, h2, hne⟩ := hgc Asub hAsub_val hAsub_inj
                      refine ⟨false :: y₁, false :: y₂, by simp [h1], by simp [h2], ?_⟩
                      dsimp only [restrictQuadStep, QuadStep.liftWord, QuadStep.varIdx, QuadStep.rhsVal]
                      rw [← hAsub_eval y₁, ← hAsub_eval y₂]
                      have hj1 : OracleCircuit.lookup (Asub.eval y₁) j = a := by
                        rw [hAsub_eval, hcoord, hja]
                      have hj2 : OracleCircuit.lookup (Asub.eval y₂) j = a := by
                        rw [hAsub_eval, hcoord, hja]
                      simp only [hj1, hj2, Bool.xor_self, Bool.false_and, Bool.false_xor]
                      exact hne
                    · -- `x_j = !a` on all of `Asub`, so `andPair` = `x_l ⊕ (b ⊕ c)`!
                      have hja' : xor (OracleCircuit.lookup A.shift j) a = true := by
                        cases hb0 : OracleCircuit.lookup A.shift j <;> cases a <;> simp_all
                      have hgl := isAffineDisperser_substAffine (mask := unitWord (m - 1) l)
                        (c := xor b c) hv.2.1.1 (unitWord_length (m - 1) l) hg
                      obtain ⟨y₁, y₂, h1, h2, hne⟩ := hgl Asub hAsub_val hAsub_inj
                      refine ⟨false :: y₁, false :: y₂, by simp [h1], by simp [h2], ?_⟩
                      dsimp only [restrictQuadStep, QuadStep.liftWord, QuadStep.varIdx, QuadStep.rhsVal]
                      rw [← hAsub_eval y₁, ← hAsub_eval y₂]
                      have hj1 : xor (OracleCircuit.lookup (Asub.eval y₁) j) a = true := by
                        rw [hAsub_eval, hcoord]; exact hja'
                      have hj2 : xor (OracleCircuit.lookup (Asub.eval y₂) j) a = true := by
                        rw [hAsub_eval, hcoord]; exact hja'
                      simp only [hj1, hj2, Bool.true_and]
                      have hdl : ∀ z : Word, z.length = m - 1 →
                          dotMod2 (unitWord (m - 1) l) z = OracleCircuit.lookup z l := by
                        intro z hz
                        have hcomm : ∀ (u w : Word), dotMod2 u w = dotMod2 w u := by
                          intro u
                          induction u with
                          | nil => intro w; cases w <;> rfl
                          | cons x xs ihu =>
                              intro w
                              cases w with
                              | nil => rfl
                              | cons y ys => simp only [dotMod2, Bool.and_comm, ihu ys]
                        rw [hcomm, dotMod2_unitWord hz hv.2.1.2.2.1]
                      dsimp only at hne
                      rw [hdl _ (Asub.eval_length hAsub_val y₁),
                        hdl _ (Asub.eval_length hAsub_val y₂)] at hne
                      simp only [Bool.xor_assoc]
                      exact hne
              · -- Some basis vector `v_p ∈ A.vecs` has `lookup v_p j = true`!
                have hex : ∃ p : Nat, ∃ hp : p < A.vecs.length,
                    OracleCircuit.lookup (A.vecs[p]'hp) j = true := by
                  by_contra hnone
                  apply hconst
                  intro v hv_mem
                  rcases List.getElem_of_mem hv_mem with ⟨p, hp, rfl⟩
                  cases hb0 : OracleCircuit.lookup (A.vecs[p]'hp) j
                  · rfl
                  · exact absurd ⟨p, hp, hb0⟩ hnone
                obtain ⟨p, hp, hp_true⟩ := hex
                let vp := A.vecs[p]'hp
                have hvp_len : vp.length = m - 1 := hAval.2.2 vp (List.getElem_mem hp)
                let sBit : Bool := xor (OracleCircuit.lookup A.shift j) a
                let shift' : Word := if sBit then wordXor A.shift vp else A.shift
                let vecsNoP := A.vecs.eraseIdx p
                let vecs' : List Word := vecsNoP.map fun v =>
                  if OracleCircuit.lookup v j then wordXor v vp else v
                let Asub : AffineParamMap (m - 1) d₀ := ⟨shift', vecs'⟩
                have hshift'_len : shift'.length = m - 1 := by
                  dsimp only [shift']; split
                  · exact wordXor_len hAval.1 hvp_len
                  · exact hAval.1
                have hnoP_len : vecsNoP.length = d₀ := by
                  rw [List.length_eraseIdx_of_lt hp, hAval.2.1]; omega
                have hAsub_val : Asub.Valid := by
                  refine ⟨hshift'_len, by simp only [Asub, vecs', List.length_map, hnoP_len], ?_⟩
                  intro v hv_mem
                  rcases List.mem_map.mp hv_mem with ⟨u, hu, rfl⟩
                  have hu_len := hAval.2.2 u (List.mem_of_mem_eraseIdx hu)
                  split
                  · exact wordXor_len hu_len hvp_len
                  · exact hu_len
                let liftY : Word → Word := fun y =>
                  insertBit y p (xor sBit (dotMod2 y (vecsNoP.map fun v => OracleCircuit.lookup v j)))
                have hliftY_len : ∀ y : Word, y.length = d₀ → (liftY y).length = d₀ + 1 := fun y hy =>
                  insertBit_length (n := d₀ + 1) (by omega) (hAval.2.1 ▸ hp)
                have hAsub_eval : ∀ y : Word, y.length = d₀ → Asub.eval y = A.eval (liftY y) := by
                  intro y hy
                  have hsplit_lc : ∀ (vs : List Word) (idx : Nat) (hidx : idx < vs.length)
                      (ys : Word) (hy' : ys.length = vs.length - 1) (bit : Bool),
                      (∀ v ∈ vs, v.length = m - 1) →
                      linCombAux (m - 1) vs (insertBit ys idx bit) =
                        wordXor (if bit then vs[idx]'hidx else zeroWord (m - 1))
                          (linCombAux (m - 1) (vs.eraseIdx idx) ys) := by
                    intro vs
                    induction vs with
                    | nil => intro idx hidx; exact absurd hidx (Nat.not_lt_zero idx)
                    | cons v vs ihv =>
                        intro idx hidx ys hy' bit hvs
                        have hrest_l := fun w hw => hvs w (List.mem_cons_of_mem v hw)
                        cases idx with
                        | zero =>
                            simp only [insertBit, List.take_zero, List.drop_zero, List.nil_append,
                              List.singleton_append, List.eraseIdx_zero, List.tail_cons,
                              List.getElem_cons_zero, linCombAux]
                            cases bit
                            · simp only [Bool.false_eq_true, ↓reduceIte]
                              exact (wordXor_zeroWord_left (hlc_len_m1 vs ys hrest_l)).symm
                            · simp only [↓reduceIte]
                        | succ idx' =>
                            cases ys with
                            | nil =>
                                simp only [List.length_nil, List.length_cons, Nat.add_sub_cancel] at hy'
                                have : idx' < vs.length := Nat.lt_of_succ_lt_succ hidx
                                omega
                            | cons b' bs' =>
                                have hidx' : idx' < vs.length := Nat.lt_of_succ_lt_succ hidx
                                have hbs' : bs'.length = vs.length - 1 := by
                                  simp only [List.length_cons, Nat.add_sub_cancel] at hy'
                                  omega
                                have ihv' := ihv idx' hidx' bs' hbs' bit hrest_l
                                simp only [insertBit, List.take_succ_cons, List.drop_succ_cons,
                                  List.cons_append, List.eraseIdx_cons_succ, List.getElem_cons_succ,
                                  linCombAux]
                                change (if b' then wordXor v (linCombAux (m - 1) vs (insertBit bs' idx' bit))
                                  else linCombAux (m - 1) vs (insertBit bs' idx' bit)) =
                                  wordXor (if bit then vs[idx']'hidx' else zeroWord (m - 1))
                                    (if b' then wordXor v (linCombAux (m - 1) (vs.eraseIdx idx') bs')
                                     else linCombAux (m - 1) (vs.eraseIdx idx') bs')
                                rw [ihv']
                                cases b'
                                · simp only [Bool.false_eq_true, ↓reduceIte]
                                · simp only [↓reduceIte]
                                  rw [← wordXor_assoc_eq, wordXor_comm_eq v _, wordXor_assoc_eq]
                  have hlc_elim : ∀ (vs : List Word) (ys : Word),
                      (∀ v ∈ vs, v.length = m - 1) → ys.length = vs.length →
                      linCombAux (m - 1)
                        (vs.map fun v => if OracleCircuit.lookup v j then wordXor v vp else v) ys =
                        wordXor (if dotMod2 ys (vs.map fun v => OracleCircuit.lookup v j)
                          then vp else zeroWord (m - 1)) (linCombAux (m - 1) vs ys) := by
                    intro vs
                    induction vs with
                    | nil =>
                        intro ys _ hys
                        cases ys with
                        | nil =>
                            simp only [List.map_nil, dotMod2, Bool.false_eq_true, ↓reduceIte, linCombAux]
                            exact (wordXor_zeroWord_left (zeroWord_length (m - 1))).symm
                        | cons _ _ => cases hys
                    | cons v vs ihv =>
                        intro ys hvs hys
                        cases ys with
                        | nil => cases hys
                        | cons b' bs' =>
                            have hrsl := fun w hw => hvs w (List.mem_cons_of_mem v hw)
                            have ihv' := ihv bs' hrsl (Nat.succ.inj hys)
                            cases b'
                            · simp only [List.map_cons, dotMod2, linCombAux, Bool.false_and,
                                Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
                              exact ihv'
                            · simp only [List.map_cons, dotMod2, linCombAux, Bool.true_and, ↓reduceIte]
                              rw [ihv']
                              set q := dotMod2 bs' (vs.map fun w => OracleCircuit.lookup w j)
                              cases hvj : OracleCircuit.lookup v j
                              · simp only [Bool.false_xor, Bool.false_eq_true, ↓reduceIte]
                                rw [← wordXor_assoc_eq, wordXor_comm_eq v _, wordXor_assoc_eq]
                              · simp only [Bool.true_xor, ↓reduceIte]
                                have hif : (if !q then vp else zeroWord (m - 1)) =
                                    wordXor vp (if q then vp else zeroWord (m - 1)) := by
                                  cases q
                                  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
                                    rw [wordXor_comm_eq, wordXor_zeroWord_left hvp_len]
                                  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                                    exact (wordXor_self hvp_len).symm
                                rw [hif]
                                rw [wordXor_comm_eq v vp, wordXor_assoc_eq vp v _,
                                  ← wordXor_assoc_eq v _ _, wordXor_comm_eq v _,
                                  wordXor_assoc_eq _ v _, ← wordXor_assoc_eq vp _ _]
                  dsimp only [AffineParamMap.eval, Asub, liftY, vecs', shift']
                  have hnoP_valid : ∀ v ∈ vecsNoP, v.length = m - 1 :=
                    fun v hv_m => hAval.2.2 v (List.mem_of_mem_eraseIdx hv_m)
                  have hlc_noP : (linCombAux (m - 1) vecsNoP y).length = m - 1 :=
                    hlc_len_m1 vecsNoP y hnoP_valid
                  rw [hlc_elim vecsNoP y hnoP_valid (hy.trans hnoP_len.symm)]
                  rw [hsplit_lc A.vecs p hp y (by rw [hy, hAval.2.1]; omega) _ hAval.2.2]
                  set q := dotMod2 y (vecsNoP.map fun v => OracleCircuit.lookup v j)
                  cases sBit <;> cases q <;>
                    simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte]
                  · rw [wordXor_zeroWord_left hlc_noP]
                  · rfl
                  · rw [wordXor_zeroWord_left hlc_noP, wordXor_assoc_eq]
                  · rw [wordXor_assoc_eq, ← wordXor_assoc_eq vp vp, wordXor_self hvp_len,
                      wordXor_zeroWord_left hlc_noP]
                have hAsub_inj : Asub.Injective := by
                  intro y₁ y₂ h1 h2 heq
                  rw [hAsub_eval y₁ h1, hAsub_eval y₂ h2] at heq
                  have hly := hAinj (liftY y₁) (liftY y₂) (hliftY_len y₁ h1) (hliftY_len y₂ h2) heq
                  have hdrop := congrArg (fun w => dropBit w p) hly
                  dsimp only [liftY] at hdrop
                  rw [dropBit_insertBit (n := d₀ + 1) (by omega) (hAval.2.1 ▸ hp),
                    dropBit_insertBit (n := d₀ + 1) (by omega) (hAval.2.1 ▸ hp)] at hdrop
                  exact hdrop
                have hAsub_j : ∀ y : Word, OracleCircuit.lookup (Asub.eval y) j = a := by
                  intro y
                  dsimp only [AffineParamMap.eval, Asub]
                  have hvecs'_0 : ∀ v ∈ vecs', OracleCircuit.lookup v j = false := by
                    intro v hv_m
                    rcases List.mem_map.mp hv_m with ⟨u, hu, rfl⟩
                    have hul := hAval.2.2 u (List.mem_of_mem_eraseIdx hu)
                    cases huj : OracleCircuit.lookup u j
                    · simp only [Bool.false_eq_true, ↓reduceIte]; exact huj
                    · simp only [↓reduceIte, lookup_wordXor hul hvp_len, huj]
                      dsimp only [vp]; rw [hp_true]; rfl
                  rw [lookup_wordXor hshift'_len (hlc_len_m1 vecs' y hAsub_val.2.2),
                    hlc_zero_m1 vecs' y hAsub_val.2.2 hvecs'_0, Bool.xor_false]
                  dsimp only [shift', sBit]
                  rcases Bool.eq_false_or_eq_true (OracleCircuit.lookup A.shift j) with hsj | hsj <;>
                    cases a <;>
                    simp only [hsj, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
                      Bool.false_eq_true, ↓reduceIte]
                  · rw [lookup_wordXor hAval.1 hvp_len, hsj]; dsimp only [vp]; rw [hp_true]; rfl
                  · rw [lookup_wordXor hAval.1 hvp_len, hsj]; dsimp only [vp]; rw [hp_true]; rfl
                have hgc := isAffineDisperser_restrictVar hv.2.1.1 c hg
                obtain ⟨y₁, y₂, h1, h2, hne⟩ := hgc Asub hAsub_val hAsub_inj
                refine ⟨liftY y₁, liftY y₂, hliftY_len y₁ h1, hliftY_len y₂ h2, ?_⟩
                dsimp only [restrictQuadStep, QuadStep.liftWord, QuadStep.varIdx, QuadStep.rhsVal]
                rw [← hAsub_eval y₁ h1, ← hAsub_eval y₂ h2]
                simp only [hAsub_j y₁, hAsub_j y₂, Bool.xor_self, Bool.false_and, Bool.false_xor]
                exact hne
            have hdk' : (d₀ + 1) + rest.quadCount ≤ r := by
              dsimp only [QuadProgram.quadCount, QuadStep.isQuad] at hdk
              simp only [↓reduceIte] at hdk
              omega
            exact ih hv.2.2 _ (d₀ + 1) hdk' hg'
  exact hcore P hv f d hdk hf

/-- Every `(n, d)`-quadratic-substitution disperser is in particular an `(n, d)`-affine
disperser (via `NearMaxCircuitAndLinearBounds.IsAffineDisperser`). -/
theorem isQuadSubstDisperser_implies_isAffineDisperser {n d : Nat} {f : Word → Bool}
    (hf : IsQuadSubstDisperser n f d) :
    IsAffineDisperser n f d := by
  -- Prove by induction on `n`: any injective `AffineParamMap n d` is realized by `n - d` affine
  -- substitutions!
  have haux : ∀ (m : Nat) (g : Word → Bool), IsQuadSubstDisperser m g d →
      IsAffineDisperser m g d := by
    intro m
    induction m with
    | zero =>
        intro g hg A hAval hAinj
        have hpos := hg.1
        -- `d ≥ 1` and `m = 0`: every `A.eval y = []`, contradicting `A.Injective`!
        have h01 : A.eval (zeroWord d) = A.eval (unitWord d 0) := by
          have h1 := List.eq_nil_of_length_eq_zero (A.eval_length hAval (zeroWord d))
          have h2 := List.eq_nil_of_length_eq_zero (A.eval_length hAval (unitWord d 0))
          exact h1.trans h2.symm
        have heq := hAinj (zeroWord d) (unitWord d 0) (zeroWord_length d) (unitWord_length d 0) h01
        have h0 := congrArg (fun w => OracleCircuit.lookup w 0) heq
        rw [lookup_zeroWord, lookup_unitWord hpos] at h0
        exact absurd h0 Bool.false_ne_true
    | succ m ih =>
        intro g hg A hAval hAinj
        by_cases hdm : d = m + 1
        · subst hdm
          obtain ⟨x₁, x₂, hx1, hx2, hne⟩ := quadSubstDisperser_nonconst (Nat.le_refl _) hg
          -- Helper: all words of length `k`
          let allWords : Nat → List Word := Nat.rec [[]] fun _ acc =>
            acc.map (false :: ·) ++ acc.map (true :: ·)
          have hall_len : ∀ k, (allWords k).length = 2 ^ k := by
            intro k; induction k with
            | zero => rfl
            | succ k ihk =>
                dsimp only [allWords]
                rw [List.length_append, List.length_map, List.length_map, ihk, Nat.pow_succ]
                omega
          have hall_mem : ∀ k (w : Word), w.length = k ↔ w ∈ allWords k := by
            intro k; induction k with
            | zero =>
                intro w; constructor
                · intro h; rw [List.eq_nil_of_length_eq_zero h]; exact List.mem_cons_self
                · intro h
                  rcases List.mem_cons.mp h with rfl | hnil
                  · rfl
                  · cases hnil
            | succ k ihk =>
                intro w; constructor
                · intro h
                  cases w with
                  | nil => cases h
                  | cons b bs =>
                      have hbs := (ihk bs).mp (Nat.succ.inj h)
                      dsimp only [allWords]
                      cases b
                      · exact List.mem_append_left _ (List.mem_map.mpr ⟨bs, hbs, rfl⟩)
                      · exact List.mem_append_right _ (List.mem_map.mpr ⟨bs, hbs, rfl⟩)
                · intro h
                  dsimp only [allWords] at h
                  rcases List.mem_append.mp h with h1 | h2
                  · rcases List.mem_map.mp h1 with ⟨bs, hbs, rfl⟩
                    simp only [List.length_cons, (ihk bs).mpr hbs]
                  · rcases List.mem_map.mp h2 with ⟨bs, hbs, rfl⟩
                    simp only [List.length_cons, (ihk bs).mpr hbs]
          have hall_nodup : ∀ k, (allWords k).Nodup := by
            intro k; induction k with
            | zero => exact List.nodup_singleton []
            | succ k ihk =>
                dsimp only [allWords]
                refine List.nodup_append.mpr ⟨ihk.map (fun _ _ h => (List.cons.inj h).2),
                  ihk.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
                intro a ha b hb heq
                rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
                rcases List.mem_map.mp hb with ⟨_, _, rfl⟩
                exact Bool.false_ne_true (List.cons.inj heq).1
          -- Surjectivity of `A.eval` on `allWords (m + 1)` via `Nodup` + equal length!
          let imgs := (allWords (m + 1)).map A.eval
          have himgs_nodup : imgs.Nodup := by
            refine List.Nodup.map_on ?_ (hall_nodup (m + 1))
            intro u hu v hv heq
            exact hAinj u v ((hall_mem (m + 1) u).mpr hu) ((hall_mem (m + 1) v).mpr hv) heq
          have himgs_sub : ∀ z ∈ imgs, z ∈ allWords (m + 1) := by
            intro z hz
            rcases List.mem_map.mp hz with ⟨y, _, rfl⟩
            exact (hall_mem (m + 1) _).mp (A.eval_length hAval y)
          have hsurj : ∀ z ∈ allWords (m + 1), z ∈ imgs := by
            intro z hz
            by_contra hnot
            have hnodup' : (z :: imgs).Nodup := List.nodup_cons.mpr ⟨hnot, himgs_nodup⟩
            have hsub' : ∀ w ∈ z :: imgs, w ∈ allWords (m + 1) := by
              intro w hw
              rcases List.mem_cons.mp hw with rfl | hwi
              · exact hz
              · exact himgs_sub w hwi
            have hle := List.Nodup.length_le_of_subset hnodup' hsub'
            simp only [List.length_cons, imgs, List.length_map] at hle
            omega
          rcases List.mem_map.mp (hsurj x₁ ((hall_mem _ _).mp hx1)) with ⟨y₁, hy1, hAy1⟩
          rcases List.mem_map.mp (hsurj x₂ ((hall_mem _ _).mp hx2)) with ⟨y₂, hy2, hAy2⟩
          refine ⟨y₁, y₂, (hall_mem _ _).mpr hy1, (hall_mem _ _).mpr hy2, ?_⟩
          rw [hAy1, hAy2]
          exact hne
        · -- `d < m + 1`: `A.vecs` has `d` vectors of length `m + 1`, so its transpose has `m + 1`
          -- rows of length `d` (`d < m + 1`)! By `gf2_row_dep_of_more_rows`, there is a non-zero
          -- linear form `mask` orthogonal to all of `A.vecs`, so coordinate `i` with `mask[i] = true`
          -- is an affine function of the other `m` coordinates on `A`!
          have hlt : d < m + 1 := by
            by_contra hge
            have hgt : m + 1 < d := by omega
            -- Impossible since `A.eval` is injective from `2^d` words to `2^{m+1}` words!
            -- Apply `gf2_row_dep_of_more_rows` directly to `A.vecs` (which has `d > m + 1` rows of length `m + 1`)!
            obtain ⟨coeffs, hclen, ⟨idx, hidx, hci⟩, hsum⟩ :=
              gf2_row_dep_of_more_rows (m + 1) A.vecs hAval.2.2 (by rw [hAval.2.1]; exact hgt)
            have hlc_eq : ∀ (vs : List Word) (cs : Word), (∀ v ∈ vs, v.length = m + 1) →
                linCombAux (m + 1) vs cs = xorRows (m + 1) vs cs := by
              intro vs; induction vs with
              | nil => intro cs _; rfl
              | cons v vs ihv =>
                  intro cs hvs
                  cases cs with
                  | nil => rfl
                  | cons c cs =>
                      dsimp only [linCombAux, xorRows]
                      rw [ihv cs (fun w hw => hvs w (List.mem_cons_of_mem v hw))]
            have heval_eq : A.eval coeffs = A.eval (zeroWord d) := by
              dsimp only [AffineParamMap.eval]
              rw [hlc_eq A.vecs coeffs hAval.2.2, hsum]
              have h0 : linCombAux (m + 1) A.vecs (zeroWord d) = zeroWord (m + 1) := by
                have haux : ∀ (vs : List Word) (k : Nat), linCombAux (m + 1) vs (zeroWord k) = zeroWord (m + 1) := by
                  intro vs; induction vs with
                  | nil => intro _; rfl
                  | cons _ vs ihv =>
                      intro k; cases k with
                      | zero => rfl
                      | succ k =>
                          simp only [zeroWord, List.replicate_succ, linCombAux, Bool.false_eq_true, ↓reduceIte]
                          exact ihv k
                exact haux A.vecs d
              rw [h0]
            have hcz := hAinj coeffs (zeroWord d) (hclen.trans hAval.2.1) (zeroWord_length d) heval_eq
            have hbit := congrArg (fun w => OracleCircuit.lookup w idx) hcz
            rw [hci, lookup_zeroWord] at hbit
            exact Bool.noConfusion hbit
          -- Transpose `A.vecs` (`d` vectors of length `m + 1`) into `m + 1` rows of length `d`
          let transRows : List Word :=
            (List.range (m + 1)).map fun r => A.vecs.map fun v => OracleCircuit.lookup v r
          have htrans_len : transRows.length = m + 1 := by simp [transRows]
          have htrans_cols : ∀ row ∈ transRows, row.length = d := by
            intro row hrow
            rcases List.mem_map.mp hrow with ⟨r, _, rfl⟩
            simp only [List.length_map, hAval.2.1]
          obtain ⟨coeffs, hclen, ⟨i, hi, hci⟩, hsum⟩ :=
            gf2_row_dep_of_more_rows d transRows htrans_cols (htrans_len.symm ▸ hlt)
          have hi_m : i < m + 1 := htrans_len ▸ hi
          have hclen_m : coeffs.length = m + 1 := hclen.trans htrans_len
          -- For every `v ∈ A.vecs`, `dotMod2 coeffs v = false`!
          have horth : ∀ (q : Nat) (hq : q < d),
              dotMod2 coeffs (A.vecs[q]'(hAval.2.1.symm ▸ hq)) = false := by
            intro q hq
            have hbit_sum : OracleCircuit.lookup (xorRows d transRows coeffs) q = false := by
              rw [hsum, lookup_zeroWord]
            -- Relate `lookup (xorRows d transRows coeffs) q` to `dotMod2 coeffs (A.vecs[q])`
            have hcol_xor : ∀ (rs : List Word) (cs : Word),
                (∀ r ∈ rs, r.length = d) → cs.length = rs.length →
                OracleCircuit.lookup (xorRows d rs cs) q =
                  dotMod2 cs (rs.map fun r => OracleCircuit.lookup r q) := by
              intro rs; induction rs with
              | nil =>
                  intro cs _ hcs
                  cases cs with
                  | nil => exact lookup_zeroWord d q
                  | cons _ _ => cases hcs
              | cons r rs ihr =>
                  intro cs hrs hcs
                  cases cs with
                  | nil => cases hcs
                  | cons c cs =>
                      have hrl := hrs r List.mem_cons_self
                      have hrsl := fun w hw => hrs w (List.mem_cons_of_mem r hw)
                      cases c
                      · simp only [xorRows, List.map_cons, dotMod2, Bool.false_eq_true, ↓reduceIte,
                          Bool.false_and, Bool.false_xor]
                        exact ihr cs hrsl (Nat.succ.inj hcs)
                      · simp only [xorRows, List.map_cons, dotMod2, ↓reduceIte, Bool.true_and]
                        rw [lookup_wordXor hrl (xorRows_length hrsl), ihr cs hrsl (Nat.succ.inj hcs)]
            rw [hcol_xor transRows coeffs htrans_cols hclen] at hbit_sum
            have hmap_eq : (transRows.map fun r => OracleCircuit.lookup r q) =
                A.vecs[q]'(hAval.2.1.symm ▸ hq) := by
              have hvl := hAval.2.2 (A.vecs[q]'(hAval.2.1.symm ▸ hq)) (List.getElem_mem _)
              refine List.ext_getElem (by simp only [List.length_map, htrans_len, hvl])
                fun t ht1 ht2 => ?_
              simp only [List.getElem_map, transRows, List.getElem_range, OracleCircuit.lookup,
                List.getElem?_map, List.getElem?_eq_getElem (hAval.2.1.symm ▸ hq),
                Option.map_some, Option.getD_some, List.getElem?_eq_getElem ht2]
            rw [hmap_eq] at hbit_sum
            exact hbit_sum
          -- Helper: length of `linCombAux (m + 1) vs ys`
          have hlc_len_m1 : ∀ (vs : List Word) (ys : Word), (∀ v ∈ vs, v.length = m + 1) →
              (linCombAux (m + 1) vs ys).length = m + 1 := by
            intro vs; induction vs with
            | nil => intro _ _; exact List.length_replicate
            | cons u us ihu =>
                intro ys hus
                cases ys with
                | nil => exact List.length_replicate
                | cons b bs =>
                    dsimp only [linCombAux]
                    cases b
                    · exact ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw))
                    · exact wordXor_len (hus u List.mem_cons_self)
                        (ihu bs (fun w hw => hus w (List.mem_cons_of_mem u hw)))
          -- Hence `dotMod2 coeffs (A.eval y) = dotMod2 coeffs A.shift` for all `y`!
          let c0 := dotMod2 coeffs A.shift
          have hdot_const : ∀ y : Word, dotMod2 coeffs (A.eval y) = c0 := by
            intro y
            dsimp only [AffineParamMap.eval, c0]
            have hlc_len : (linCombAux (m + 1) A.vecs y).length = m + 1 :=
              hlc_len_m1 A.vecs y hAval.2.2
            rw [dotMod2_wordXor_right coeffs A.shift _ (hAval.1.trans hlc_len.symm)]
            have hlc_orth : dotMod2 coeffs (linCombAux (m + 1) A.vecs y) = false := by
              have haux : ∀ (vs : List Word) (ys : Word),
                  (∀ v ∈ vs, v.length = m + 1) →
                  (∀ v ∈ vs, dotMod2 coeffs v = false) →
                  dotMod2 coeffs (linCombAux (m + 1) vs ys) = false := by
                intro vs; induction vs with
                | nil => intro _ _ _; exact dotMod2_zeroWord_right coeffs (m + 1)
                | cons u us ihu =>
                    intro ys hus h0s
                    cases ys with
                    | nil => exact dotMod2_zeroWord_right coeffs (m + 1)
                    | cons b bs =>
                        have hul := hus u List.mem_cons_self
                        have hrest_l := fun w hw => hus w (List.mem_cons_of_mem u hw)
                        have h0rest := fun w hw => h0s w (List.mem_cons_of_mem u hw)
                        cases b
                        · simp only [linCombAux, Bool.false_eq_true, ↓reduceIte]
                          exact ihu bs hrest_l h0rest
                        · simp only [linCombAux, ↓reduceIte]
                          have hrl := hlc_len_m1 us bs hrest_l
                          rw [dotMod2_wordXor_right coeffs u _ (hul.trans hrl.symm),
                            h0s u List.mem_cons_self, ihu bs hrest_l h0rest, Bool.false_xor]
              refine haux A.vecs y hAval.2.2 ?_
              intro v hv_m
              rcases List.getElem_of_mem hv_m with ⟨q, hq, rfl⟩
              exact horth q (hAval.2.1 ▸ hq)
            rw [hlc_orth, Bool.xor_false]
          -- Drop coordinate `i` from `A` to get `A' : AffineParamMap m d`, and lift via `QuadStep.affine`!
          let mask' := dropBit coeffs i
          have hmask'_len : mask'.length = m := by
            rw [dropBit_length (hclen_m.symm ▸ hi_m), hclen_m]; rfl
          let s : QuadStep (m + 1) := .affine i mask' c0
          have hs : s.Valid := ⟨hi_m, hmask'_len⟩
          have hg' : IsQuadSubstDisperser m (restrictQuadStep s g) d :=
            isQuadSubstDisperser_step (Nat.succ_pos m) hs hg
          have hdisp' : IsAffineDisperser m (restrictQuadStep s g) d := ih _ hg'
          let A' : AffineParamMap m d := ⟨dropBit A.shift i, A.vecs.map (dropBit · i)⟩
          have hA'val : A'.Valid := by
            refine ⟨by rw [dropBit_length (hAval.1.symm ▸ hi_m), hAval.1]; rfl,
              by simp only [A', List.length_map, hAval.2.1], ?_⟩
            intro v hv_m
            rcases List.mem_map.mp hv_m with ⟨u, hu, rfl⟩
            rw [dropBit_length ((hAval.2.2 u hu).symm ▸ hi_m), hAval.2.2 u hu]; rfl
          -- Show `s.liftWord (A'.eval y) = A.eval y` for every `y`!
          have hdrop_wx : ∀ (u w : Word), u.length = m + 1 → w.length = m + 1 →
              dropBit (wordXor u w) i = wordXor (dropBit u i) (dropBit w i) := by
            intro u w hu hw
            dsimp only [dropBit]
            have htu : (u.take i).length = i := by rw [List.length_take]; omega
            have htw : (w.take i).length = i := by rw [List.length_take]; omega
            rw [wordXor_append (htu.trans htw.symm)]
            congr 1
            · refine List.ext_getElem
                (by rw [List.length_take, wordXor_len hu hw, wordXor_len htu htw]; omega)
                fun t ht1 ht2 => by simp only [wordXor, List.getElem_take, List.getElem_zipWith]
            · refine List.ext_getElem (by rw [List.length_drop, wordXor_len hu hw,
                wordXor_len (by rw [List.length_drop, hu]) (by rw [List.length_drop, hw])])
                fun t ht1 ht2 => by simp only [wordXor, List.getElem_drop, List.getElem_zipWith]
          have hdrop_zero : dropBit (List.replicate (m + 1) false) i = List.replicate m false := by
            dsimp only [dropBit]
            refine List.ext_getElem
              (by simp only [List.length_append, List.length_take, List.length_drop,
                List.length_replicate]; omega) fun t ht1 ht2 => ?_
            by_cases h1 : t < ((List.replicate (m + 1) false).take i).length
            · simp only [List.getElem_append_left h1, List.getElem_take, List.getElem_replicate]
            · simp only [List.getElem_append_right (Nat.le_of_not_lt h1), List.getElem_drop,
                List.getElem_replicate]
          have hdrop_lc : ∀ (vs : List Word) (ys : Word), (∀ v ∈ vs, v.length = m + 1) →
              dropBit (linCombAux (m + 1) vs ys) i = linCombAux m (vs.map (dropBit · i)) ys := by
            intro vs; induction vs with
            | nil => intro _ _; exact hdrop_zero
            | cons u us ihu =>
                intro ys hus
                cases ys with
                | nil => exact hdrop_zero
                | cons b bs =>
                    have hul := hus u List.mem_cons_self
                    have hrest := fun w hw => hus w (List.mem_cons_of_mem u hw)
                    cases b
                    · simp only [List.map_cons, linCombAux, Bool.false_eq_true, ↓reduceIte]
                      exact ihu bs hrest
                    · simp only [List.map_cons, linCombAux, ↓reduceIte]
                      have hrl := hlc_len_m1 us bs hrest
                      rw [hdrop_wx u _ hul hrl, ihu bs hrest]
          have hA'eval : ∀ y : Word, A'.eval y = dropBit (A.eval y) i := by
            intro y
            dsimp only [AffineParamMap.eval, A']
            have hlc_l : (linCombAux (m + 1) A.vecs y).length = m + 1 :=
              hlc_len_m1 A.vecs y hAval.2.2
            rw [hdrop_wx A.shift _ hAval.1 hlc_l, hdrop_lc A.vecs y hAval.2.2]
          have hdot_split : ∀ (a z : Word) (idx : Nat), a.length = z.length → idx < a.length →
              dotMod2 a z = xor (OracleCircuit.lookup a idx && OracleCircuit.lookup z idx)
                (dotMod2 (dropBit a idx) (dropBit z idx)) := by
            intro a; induction a with
            | nil => intro _ _ _ h; exact absurd h (Nat.not_lt_zero _)
            | cons x xs iha =>
                intro z idx hlen hlt
                cases z with
                | nil => cases hlen
                | cons y ys =>
                    cases idx with
                    | zero =>
                        simp only [dotMod2, dropBit, List.take_zero, List.drop_succ_cons,
                          List.drop_zero, List.nil_append, OracleCircuit.lookup,
                          List.getElem?_cons_zero, Option.getD_some]
                    | succ idx' =>
                        simp only [dotMod2, dropBit, List.take_succ_cons, List.drop_succ_cons,
                          List.cons_append, OracleCircuit.lookup, List.getElem?_cons_succ]
                        change xor (x && y) (dotMod2 xs ys) =
                          xor (OracleCircuit.lookup xs idx' && OracleCircuit.lookup ys idx')
                            (xor (x && y) (dotMod2 (dropBit xs idx') (dropBit ys idx')))
                        rw [iha ys idx' (Nat.succ.inj hlen) (Nat.lt_of_succ_lt_succ hlt)]
                        cases (x && y) <;>
                          cases (OracleCircuit.lookup xs idx' && OracleCircuit.lookup ys idx') <;>
                          cases dotMod2 (dropBit xs idx') (dropBit ys idx') <;> rfl
          have hlift_eq : ∀ y : Word, s.liftWord (A'.eval y) = A.eval y := by
            intro y
            have hAy_len : (A.eval y).length = m + 1 := A.eval_length hAval y
            have hd_y := hdot_split coeffs (A.eval y) i (hclen_m.trans hAy_len.symm)
              (hclen_m.symm ▸ hi_m)
            rw [hdot_const y, hci, Bool.true_and, ← hA'eval y] at hd_y
            have hbit_i : OracleCircuit.lookup (A.eval y) i =
                xor (dotMod2 mask' (A'.eval y)) c0 := by
              dsimp only [mask', c0] at hd_y ⊢
              revert hd_y
              generalize OracleCircuit.lookup (A.eval y) i = b1
              generalize dotMod2 (dropBit coeffs i) (A'.eval y) = b2
              generalize dotMod2 coeffs A.shift = b3
              cases b1 <;> cases b2 <;> cases b3 <;> decide
            dsimp only [QuadStep.liftWord, QuadStep.varIdx, QuadStep.rhsVal, s]
            rw [← hbit_i, hA'eval y]
            exact insertBit_dropBit_eq (hAy_len.symm ▸ hi_m)
          have hA'inj : A'.Injective := by
            intro y₁ y₂ h1 h2 heq
            have hlift := congrArg s.liftWord heq
            rw [hlift_eq y₁, hlift_eq y₂] at hlift
            exact hAinj y₁ y₂ h1 h2 hlift
          obtain ⟨y₁, y₂, h1, h2, hne⟩ := hdisp' A' hA'val hA'inj
          dsimp only [restrictQuadStep] at hne
          rw [hlift_eq y₁, hlift_eq y₂] at hne
          exact ⟨y₁, y₂, h1, h2, hne⟩
  exact haux n f hf

/-! ## Section 4: Linear-Prefix + Acyclic-Nonlinear `B_2` Circuits (`LinEq`, `LPCircuit`) -/

/-- A width-`≤ 3` linear equation `⨁_{w ∈ wires} val[w] = rhs` over `GF(2)` representing a linear
(`XOR`/`XNOR`) gate inside the possibly cyclic linear prefix of an `LPCircuit`. -/
structure LinEq where
  wires : List Nat
  rhs : Bool
  deriving DecidableEq, Repr

/-- Parity of the wire values referenced by `e.wires`. -/
def LinEq.lhsVal (vals : Word) (e : LinEq) : Bool :=
  e.wires.foldl (fun acc w => xor acc (OracleCircuit.lookup vals w)) false

/-- Predicate asserting that wire assignment `vals` satisfies the linear equation `e`. -/
def LinEq.Satisfied (vals : Word) (e : LinEq) : Prop :=
  e.lhsVal vals = e.rhs

/-- Auxiliary fold-xor shift law. -/
theorem foldl_xor_init (ws : List Nat) (vals : Word) (init : Bool) :
    ws.foldl (fun acc w => xor acc (OracleCircuit.lookup vals w)) init =
      xor init (ws.foldl (fun acc w => xor acc (OracleCircuit.lookup vals w)) false) := by
  induction ws generalizing init with
  | nil => simp only [List.foldl_nil, Bool.xor_false]
  | cons w ws ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init (OracleCircuit.lookup vals w)), ih (OracleCircuit.lookup vals w),
        Bool.xor_assoc]

/-- Cons unfolding rule for `LinEq.lhsVal`. -/
@[simp] theorem LinEq.lhsVal_cons (vals : Word) (w : Nat) (ws : List Nat) (r : Bool) :
    (LinEq.mk (w :: ws) r).lhsVal vals =
      xor (OracleCircuit.lookup vals w) ((LinEq.mk ws r).lhsVal vals) := by
  simp only [LinEq.lhsVal, List.foldl_cons, Bool.false_xor]
  exact foldl_xor_init ws vals (OracleCircuit.lookup vals w)

/-- Strict linearity of `LinEq.lhsVal` under `wordXor` on equal-length wire tables. -/
theorem LinEq.lhsVal_wordXor (e : LinEq) {v₁ v₂ : Word} {N : Nat}
    (h1 : v₁.length = N) (h2 : v₂.length = N) :
    e.lhsVal (wordXor v₁ v₂) = xor (e.lhsVal v₁) (e.lhsVal v₂) := by
  rcases e with ⟨ws, r⟩
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [LinEq.lhsVal_cons, lookup_wordXor h1 h2, ih]
      cases OracleCircuit.lookup v₁ w <;> cases OracleCircuit.lookup v₂ w <;>
        cases (LinEq.mk ws r).lhsVal v₁ <;> cases (LinEq.mk ws r).lhsVal v₂ <;> rfl

/-- Three-way affine preservation for `LinEq.Satisfied`: if `v₁, v₂, v₃` all satisfy `e`, then so
does `v₁ ⊕ v₂ ⊕ v₃`. -/
theorem LinEq.satisfied_wordXor3 {e : LinEq} {v₁ v₂ v₃ : Word} {N : Nat}
    (h1 : v₁.length = N) (h2 : v₂.length = N) (h3 : v₃.length = N)
    (hs1 : e.Satisfied v₁) (hs2 : e.Satisfied v₂) (hs3 : e.Satisfied v₃) :
    e.Satisfied (wordXor v₁ (wordXor v₂ v₃)) := by
  dsimp only [LinEq.Satisfied] at hs1 hs2 hs3 ⊢
  rw [e.lhsVal_wordXor h1 (wordXor_len h2 h3), e.lhsVal_wordXor h2 h3, hs1, hs2, hs3]
  cases e.rhs <;> rfl

/-- Cancels duplicate wire occurrences (`w ⊕ w = 0`) in a wire list, producing a `Nodup` list of at
most the original length with identical `lhsVal`. -/
def cancelWireDups : List Nat → List Nat
  | [] => []
  | w :: ws =>
      let rest := cancelWireDups ws
      if w ∈ rest then rest.erase w else w :: rest

/-- `cancelWireDups` always produces a duplicate-free list. -/
theorem cancelWireDups_nodup (ws : List Nat) : (cancelWireDups ws).Nodup := by
  induction ws with
  | nil => exact List.nodup_nil
  | cons w ws ih =>
      dsimp only [cancelWireDups]
      split
      · exact ih.erase w
      · exact List.nodup_cons.mpr ⟨‹_›, ih⟩

/-- `cancelWireDups` never increases list length. -/
theorem cancelWireDups_length_le (ws : List Nat) : (cancelWireDups ws).length ≤ ws.length := by
  induction ws with
  | nil => exact Nat.le_refl 0
  | cons w ws ih =>
      dsimp only [cancelWireDups]
      split
      · rename_i hmem
        have := List.length_erase_of_mem hmem
        have hpos : 1 ≤ (cancelWireDups ws).length := List.length_pos_of_mem hmem
        simp only [List.length_cons]
        omega
      · simp only [List.length_cons]; omega

/-- Every wire in `cancelWireDups ws` belonged to `ws`. -/
theorem cancelWireDups_subset {ws : List Nat} {u : Nat} (hu : u ∈ cancelWireDups ws) : u ∈ ws := by
  induction ws with
  | nil => cases hu
  | cons w ws ih =>
      dsimp only [cancelWireDups] at hu
      split at hu
      · exact List.mem_cons_of_mem w (ih (List.mem_of_mem_erase hu))
      · rcases List.mem_cons.mp hu with rfl | hr
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem w (ih hr)

/-- `lhsVal` of erasing a member `w` from a `Nodup` wire list flips by `lookup vals w`. -/
theorem lhsVal_erase_mem (vals : Word) {ws : List Nat} {w : Nat} {r : Bool} (hw : w ∈ ws) :
    (LinEq.mk (ws.erase w) r).lhsVal vals =
      xor (OracleCircuit.lookup vals w) ((LinEq.mk ws r).lhsVal vals) := by
  induction ws with
  | nil => cases hw
  | cons u us ih =>
      by_cases huw : u = w
      · subst huw
        simp only [List.erase_cons_head, LinEq.lhsVal_cons]
        cases OracleCircuit.lookup vals u <;> cases (LinEq.mk us r).lhsVal vals <;> rfl
      · have hbeq : (u == w) = false := beq_false_of_ne huw
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, LinEq.lhsVal_cons]
        have hmem : w ∈ us := by
          rcases List.mem_cons.mp hw with rfl | hm
          · exact absurd rfl huw
          · exact hm
        rw [ih hmem]
        cases OracleCircuit.lookup vals u <;> cases OracleCircuit.lookup vals w <;>
          cases (LinEq.mk us r).lhsVal vals <;> rfl

/-- `cancelWireDups` preserves `LinEq.lhsVal` identically on every wire assignment. -/
theorem LinEq.lhsVal_cancelWireDups (vals : Word) (ws : List Nat) (r : Bool) :
    (LinEq.mk (cancelWireDups ws) r).lhsVal vals = (LinEq.mk ws r).lhsVal vals := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      dsimp only [cancelWireDups]
      rw [LinEq.lhsVal_cons]
      split
      · rename_i hmem
        rw [lhsVal_erase_mem vals hmem, ih]
      · rw [LinEq.lhsVal_cons, ih]

/-- Substitutes `w := rep` (`const` or signed `wire`) into a `LinEq`, cancelling duplicates. -/
def LinEq.substWire (w : Nat) (rep : B2Out) (e : LinEq) : LinEq :=
  if w ∈ e.wires then
    let rest := e.wires.erase w
    match rep with
    | .const b => ⟨cancelWireDups rest, xor e.rhs b⟩
    | .wire u neg => ⟨cancelWireDups (u :: rest), xor e.rhs neg⟩
  else
    e

/-- Length bound for `LinEq.substWire`: substituting into a width-`≤ 3` equation keeps width `≤ 3`. -/
theorem LinEq.substWire_length_le (w : Nat) (rep : B2Out) (e : LinEq) :
    (e.substWire w rep).wires.length ≤ e.wires.length := by
  dsimp only [LinEq.substWire]
  split
  · rename_i hmem
    have her : (e.wires.erase w).length = e.wires.length - 1 := List.length_erase_of_mem hmem
    have hpos : 1 ≤ e.wires.length := List.length_pos_of_mem hmem
    cases rep with
    | const b => exact Nat.le_trans (cancelWireDups_length_le _) (by omega)
    | wire u neg =>
        exact Nat.le_trans (cancelWireDups_length_le _) (by simp only [List.length_cons]; omega)
  · exact Nat.le_refl _

/-- `LinEq.substWire` preserves `Nodup`. -/
theorem LinEq.substWire_nodup {w : Nat} {rep : B2Out} {e : LinEq} (hnd : e.wires.Nodup) :
    (e.substWire w rep).wires.Nodup := by
  dsimp only [LinEq.substWire]
  split
  · cases rep <;> exact cancelWireDups_nodup _
  · exact hnd

/-- Semantics of `LinEq.substWire`: when `vals[w] = rep.eval vals`, `e.substWire w rep` is
satisfied iff `e` is satisfied (for `Nodup` `e.wires`). -/
theorem LinEq.substWire_satisfied_iff {w : Nat} {rep : B2Out} {e : LinEq} {vals : Word}
    (hval : OracleCircuit.lookup vals w = rep.eval vals) :
    (e.substWire w rep).Satisfied vals ↔ e.Satisfied vals := by
  rcases e with ⟨ws, r⟩
  dsimp only [LinEq.substWire, LinEq.Satisfied]
  split
  · rename_i hmem
    cases rep with
    | const b =>
        dsimp only [B2Out.eval] at hval
        rw [LinEq.lhsVal_cancelWireDups, lhsVal_erase_mem vals hmem, hval]
        change (xor b ((LinEq.mk ws r).lhsVal vals) = xor r b) ↔
          ((LinEq.mk ws r).lhsVal vals = r)
        generalize (LinEq.mk ws r).lhsVal vals = lv
        cases lv <;> cases b <;> cases r <;> decide
    | wire u neg =>
        dsimp only [B2Out.eval] at hval
        rw [LinEq.lhsVal_cancelWireDups, LinEq.lhsVal_cons, lhsVal_erase_mem vals hmem, hval]
        change (xor (OracleCircuit.lookup vals u)
            (xor (xor (OracleCircuit.lookup vals u) neg) ((LinEq.mk ws r).lhsVal vals)) =
            xor r neg) ↔ ((LinEq.mk ws r).lhsVal vals = r)
        generalize OracleCircuit.lookup vals u = vu
        generalize (LinEq.mk ws r).lhsVal vals = lv
        cases vu <;> cases neg <;> cases lv <;> cases r <;> decide
  · exact Iff.rfl

/-- Wire-index remapping in a `LinEq` via an arbitrary wire map `f : Nat → Nat`. -/
def LinEq.mapWires (f : Nat → Nat) (e : LinEq) : LinEq :=
  ⟨cancelWireDups (e.wires.map f), e.rhs⟩

/-- Evaluation of `LinEq.mapWires` when `lookup vals' (f w) = lookup vals w`. -/
theorem LinEq.mapWires_lhsVal {f : Nat → Nat} {e : LinEq} {vals vals' : Word}
    (hf : ∀ w ∈ e.wires, OracleCircuit.lookup vals' (f w) = OracleCircuit.lookup vals w) :
    (e.mapWires f).lhsVal vals' = e.lhsVal vals := by
  dsimp only [LinEq.mapWires]
  rw [LinEq.lhsVal_cancelWireDups]
  rcases e with ⟨ws, r⟩
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.map_cons, LinEq.lhsVal_cons, hf w List.mem_cons_self]
      congr 1
      exact ih (fun u hu => hf u (List.mem_cons_of_mem w hu))

/-- Linear-Prefix + Acyclic-Nonlinear `B_2` Circuit (`LPCircuit`): the exact FGHK (2016) §2.2
hybrid model coupling `linCount` possibly cyclic `GF(2)` linear equations (`linEqs`, width `≤ 3`)
on wires `varCount .. varCount + linCount - 1` with an acyclic suffix `nlGates` of general `B_2`
gates on wires `varCount + linCount .. varCount + linCount + nlGates.length - 1`. -/
structure LPCircuit where
  varCount : Nat
  linCount : Nat
  linEqs : List LinEq
  nlGates : List B2Gate
  out : B2Out
  deriving DecidableEq, Repr

/-- Total gate count of an `LPCircuit`: linear equations plus nonlinear-layer gates. -/
def LPCircuit.size (C : LPCircuit) : Nat :=
  C.linEqs.length + C.nlGates.length

/-- Structural well-formedness of an `LPCircuit`. -/
def LPCircuit.WellFormed (C : LPCircuit) : Prop :=
  C.linEqs.length = C.linCount ∧
  (∀ e ∈ C.linEqs, e.wires.length ≤ 3 ∧ e.wires.Nodup ∧
    ∀ w ∈ e.wires, w < C.varCount + C.linCount) ∧
  (∀ (j : Nat) (hj : j < C.nlGates.length),
    (C.nlGates[j]'hj).lhs < C.varCount + C.linCount + j ∧
    (C.nlGates[j]'hj).rhs < C.varCount + C.linCount + j) ∧
  C.out.valid (C.varCount + C.linCount + C.nlGates.length) = true

/-- Linear-prefix unique-solvability (`LinValid`): for every input `x` of length `C.varCount`,
there exists a unique `w` of length `C.linCount` making `x ++ w` satisfy every `e ∈ C.linEqs`. -/
def LPCircuit.LinValid (C : LPCircuit) : Prop :=
  ∀ x : Word, x.length = C.varCount →
    ∃! w : Word, w.length = C.linCount ∧ ∀ e ∈ C.linEqs, e.Satisfied (x ++ w)

/-- Combined validity of an `LPCircuit`. -/
def LPCircuit.Valid (C : LPCircuit) : Prop :=
  C.WellFormed ∧ C.LinValid

/-- Predicate asserting that `C : LPCircuit` is valid and computes `f` on all inputs of length
`C.varCount`. -/
def LPCircuit.Computes (C : LPCircuit) (f : Word → Bool) : Prop :=
  C.Valid ∧
  ∀ x : Word, x.length = C.varCount →
    ∀ w : Word, w.length = C.linCount →
      (∀ e ∈ C.linEqs, e.Satisfied (x ++ w)) →
      C.out.eval (evalB2Gates C.nlGates (x ++ w)) = f x

/-- Zero-overhead embedding of any ordinary acyclic `B2Circuit` into `LPCircuit` (`linCount = 0`). -/
def b2ToLPCircuit (C : B2Circuit) : LPCircuit :=
  ⟨C.varCount, 0, [], C.gates, C.out⟩

/-- `b2ToLPCircuit` preserves gate count exactly. -/
@[simp] theorem b2ToLPCircuit_size (C : B2Circuit) :
    (b2ToLPCircuit C).size = C.size := by
  simp only [b2ToLPCircuit, LPCircuit.size, List.length_nil, Nat.zero_add, B2Circuit.size]

/-- `b2ToLPCircuit` preserves `WellFormed`, `LinValid`, and exact computed function. -/
theorem b2ToLPCircuit_computes {C : B2Circuit} {f : Word → Bool} {n : Nat}
    (hcomp : ComputesB2Slice C f n) :
    (b2ToLPCircuit C).Computes f ∧ (b2ToLPCircuit C).varCount = n := by
  rcases hcomp with ⟨hwf, hvc, heval⟩
  have hwf' : (b2ToLPCircuit C).WellFormed := by
    refine ⟨rfl, (fun _ h => nomatch h), ?_, ?_⟩
    · intro j hj
      simpa only [b2ToLPCircuit, Nat.add_zero] using hwf.2 ⟨j, hj⟩
    · simpa only [b2ToLPCircuit, Nat.add_zero] using hwf.1
  have hlin' : (b2ToLPCircuit C).LinValid := by
    intro x _
    exact ⟨[], ⟨rfl, fun _ h => nomatch h⟩, fun w ⟨hw, _⟩ => List.eq_nil_of_length_eq_zero hw⟩
  refine ⟨⟨⟨hwf', hlin'⟩, fun x hx w hw _ => ?_⟩, hvc⟩
  have hw0 : w = [] := List.eq_nil_of_length_eq_zero hw
  subst hw0
  simp only [b2ToLPCircuit, List.append_nil]
  have hx' : x.length = C.varCount := hx
  have h1 := heval x (hx'.trans hvc)
  dsimp only [B2Circuit.eval] at h1
  rw [padInput_eq_self hx'] at h1
  exact h1

/-- Affine-semantics theorem for `LPCircuit.LinValid`: every wire `u < C.varCount + C.linCount`
in the linear prefix computes an explicit affine linear function `dotMod2 mask x ⊕ c₀` of the
input `x`. -/
theorem lpCircuit_lin_form {C : LPCircuit} (hv : C.LinValid) (u : Nat) :
    ∃ (mask : Word) (c₀ : Bool), mask.length = C.varCount ∧
      ∀ (x w : Word), x.length = C.varCount → w.length = C.linCount →
        (∀ e ∈ C.linEqs, e.Satisfied (x ++ w)) →
        OracleCircuit.lookup (x ++ w) u = xor (dotMod2 mask x) c₀ := by
  let g : Word → Bool := fun x =>
    if hx : x.length = C.varCount then
      OracleCircuit.lookup (x ++ (hv x hx).choose) u
    else false
  have hg_aff : ∀ a b c : Word, a.length = C.varCount → b.length = C.varCount → c.length = C.varCount →
      g (wordXor a (wordXor b c)) = xor (g a) (xor (g b) (g c)) := by
    intro a b c ha hb hc
    have habc : (wordXor a (wordXor b c)).length = C.varCount := wordXor_len ha (wordXor_len hb hc)
    have hwa := (hv a ha).choose_spec.1
    have hwb := (hv b hb).choose_spec.1
    have hwc := (hv c hc).choose_spec.1
    let w1 := (hv a ha).choose
    let w2 := (hv b hb).choose
    let w3 := (hv c hc).choose
    let w123 := wordXor w1 (wordXor w2 w3)
    have hw123_len : w123.length = C.linCount := wordXor_len hwa.1 (wordXor_len hwb.1 hwc.1)
    have hw123_sat : ∀ e ∈ C.linEqs, e.Satisfied (wordXor a (wordXor b c) ++ w123) := by
      intro e he
      have happ : wordXor a (wordXor b c) ++ w123 =
          wordXor (a ++ w1) (wordXor (b ++ w2) (c ++ w3)) := by
        rw [wordXor_append (hb.trans hc.symm), wordXor_append (ha.trans (wordXor_len hb hc).symm)]
      rw [happ]
      exact LinEq.satisfied_wordXor3 (by rw [List.length_append, ha, hwa.1])
        (by rw [List.length_append, hb, hwb.1])
        (by rw [List.length_append, hc, hwc.1])
        (hwa.2 e he) (hwb.2 e he) (hwc.2 e he)
    have huniq : (hv (wordXor a (wordXor b c)) habc).choose = w123 :=
      ((hv _ habc).choose_spec.2 w123 ⟨hw123_len, hw123_sat⟩).symm
    dsimp only [g]
    simp only [habc, ha, hb, hc, ↓reduceDIte]
    rw [huniq]
    have happ : wordXor a (wordXor b c) ++ w123 =
        wordXor (a ++ w1) (wordXor (b ++ w2) (c ++ w3)) := by
      rw [wordXor_append (hb.trans hc.symm), wordXor_append (ha.trans (wordXor_len hb hc).symm)]
    rw [happ,
      lookup_wordXor (by rw [List.length_append, ha, hwa.1])
        (wordXor_len (by rw [List.length_append, hb, hwb.1]) (by rw [List.length_append, hc, hwc.1])),
      lookup_wordXor (by rw [List.length_append, hb, hwb.1]) (by rw [List.length_append, hc, hwc.1])]
  obtain ⟨mask, c₀, hml, hgeq⟩ := affine_fn_eq_dotMod2 hg_aff
  refine ⟨mask, c₀, hml, fun x w hx hw hsat => ?_⟩
  have huniq : w = (hv x hx).choose := (hv x hx).choose_spec.2 w ⟨hw, hsat⟩
  rw [huniq]
  have h1 := hgeq x hx
  dsimp only [g] at h1
  simp only [hx, ↓reduceDIte] at h1
  exact h1

/-- Moving a top `XOR`-type gate `g₀` from the front of `nlGates` into `linEqs`, preserving `size`,
`Valid`, and `Computes` identically. -/
def LPCircuit.moveTopXorToLin (C : LPCircuit) (g₀ : B2Gate) (rest : List B2Gate) : LPCircuit :=
  let newWire := C.varCount + C.linCount
  let newEq : LinEq := ⟨cancelWireDups [newWire, g₀.lhs, g₀.rhs], g₀.op.f00⟩
  ⟨C.varCount, C.linCount + 1, C.linEqs ++ [newEq], rest, C.out⟩

/-- `moveTopXorToLin` preserves gate count `size`. -/
theorem LPCircuit.moveTopXorToLin_size (C : LPCircuit) (g₀ : B2Gate) (rest : List B2Gate)
    (hnl : C.nlGates = g₀ :: rest) :
    (C.moveTopXorToLin g₀ rest).size = C.size := by
  simp only [LPCircuit.moveTopXorToLin, LPCircuit.size, hnl, List.length_append,
    List.length_cons, List.length_nil]
  omega

/-- `moveTopXorToLin` preserves `Computes f` when `g₀` is `XOR`-type (`g₀.op.isLinearXor = true`). -/
theorem LPCircuit.moveTopXorToLin_computes {C : LPCircuit} {f : Word → Bool}
    {g₀ : B2Gate} {rest : List B2Gate}
    (hcomp : C.Computes f) (hnl : C.nlGates = g₀ :: rest) (hxor : g₀.op.isLinearXor = true) :
    (C.moveTopXorToLin g₀ rest).Computes f := by
  rcases hcomp with ⟨⟨hwf, hlin⟩, heval⟩
  rcases hwf with ⟨hlen, heqs, hnlwf, hout⟩
  have hg₀_wf := hnlwf 0 (by rw [hnl]; exact Nat.zero_lt_succ _)
  simp only [hnl, List.getElem_cons_zero, Nat.add_zero] at hg₀_wf
  let newWire := C.varCount + C.linCount
  let newEq : LinEq := ⟨cancelWireDups [newWire, g₀.lhs, g₀.rhs], g₀.op.f00⟩
  have hwf' : (C.moveTopXorToLin g₀ rest).WellFormed := by
    refine ⟨by simp only [LPCircuit.moveTopXorToLin, List.length_append, List.length_singleton, hlen],
      ?_, ?_, ?_⟩
    · intro e he
      simp only [LPCircuit.moveTopXorToLin, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · rcases heqs e he with ⟨hl3, hnd, hlt⟩
        exact ⟨hl3, hnd, fun w hw => Nat.lt_succ_of_lt (hlt w hw)⟩
      · refine ⟨Nat.le_trans (cancelWireDups_length_le _) (Nat.le_refl 3), cancelWireDups_nodup _, ?_⟩
        intro w hw
        have hw' := cancelWireDups_subset hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
        have hgl := hg₀_wf.1
        have hgr := hg₀_wf.2
        dsimp only [LPCircuit.moveTopXorToLin]
        rcases hw' with rfl | rfl | rfl <;> omega
    · intro j hj
      have hj' : j + 1 < C.nlGates.length := by rw [hnl]; exact Nat.succ_lt_succ hj
      have h := hnlwf (j + 1) hj'
      simp only [hnl, List.getElem_cons_succ] at h
      simpa only [LPCircuit.moveTopXorToLin, Nat.add_assoc, Nat.add_comm 1 j] using h
    · simp only [LPCircuit.moveTopXorToLin]
      have heq_len : C.varCount + (C.linCount + 1) + rest.length =
          C.varCount + C.linCount + C.nlGates.length := by
        rw [hnl, List.length_cons]; omega
      rw [heq_len]; exact hout
  have hlin' : (C.moveTopXorToLin g₀ rest).LinValid := by
    intro x hx
    obtain ⟨w, ⟨hw, hwsat⟩, hwuniq⟩ := hlin x hx
    let v0 := g₀.op.eval (OracleCircuit.lookup (x ++ w) g₀.lhs)
      (OracleCircuit.lookup (x ++ w) g₀.rhs)
    refine ⟨w ++ [v0], ⟨by simp [hw, LPCircuit.moveTopXorToLin], ?_⟩, ?_⟩
    · intro e he
      simp only [LPCircuit.moveTopXorToLin, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · dsimp only [LinEq.Satisfied]
        have hlt := (heqs e he).2.2
        have heq_lhs : e.lhsVal (x ++ (w ++ [v0])) = e.lhsVal (x ++ w) := by
          have haux : ∀ (ws : List Nat) (r : Bool),
              (∀ u ∈ ws, u < C.varCount + C.linCount) →
              (LinEq.mk ws r).lhsVal (x ++ (w ++ [v0])) = (LinEq.mk ws r).lhsVal (x ++ w) := by
            intro ws; induction ws with
            | nil => intro _ _; rfl
            | cons u us ihu =>
                intro r hus
                simp only [LinEq.lhsVal_cons, ← List.append_assoc]
                have hu : u < (x ++ w).length := by
                  simp only [List.length_append, hx, hw, LPCircuit.moveTopXorToLin]
                  exact hus u List.mem_cons_self
                rw [lookup_append_left_lt (xs := x ++ w) (ys := [v0]) hu]
                congr 1
                rw [List.append_assoc]
                exact ihu r (fun z hz => hus z (List.mem_cons_of_mem u hz))
          exact haux e.wires e.rhs hlt
        rw [heq_lhs]
        exact hwsat e he
      · dsimp only [LinEq.Satisfied]
        rw [LinEq.lhsVal_cancelWireDups]
        simp only [LinEq.lhsVal, List.foldl_cons, List.foldl_nil, Bool.false_xor,
          ← List.append_assoc]
        have hl_len : (x ++ w).length = C.varCount + C.linCount := by
          simp only [List.length_append, hx, hw, LPCircuit.moveTopXorToLin]
        rw [lookup_append_singleton_eq hl_len,
          lookup_append_left_lt (xs := x ++ w) (ys := [v0]) (hl_len.symm ▸ hg₀_wf.1),
          lookup_append_left_lt (xs := x ++ w) (ys := [v0]) (hl_len.symm ▸ hg₀_wf.2)]
        dsimp only [v0]
        rw [b2Op_xor_exact_form hxor]
        cases OracleCircuit.lookup (x ++ w) g₀.lhs <;>
          cases OracleCircuit.lookup (x ++ w) g₀.rhs <;> cases g₀.op.f00 <;> rfl
    · intro w' ⟨hw', hsat'⟩
      have hlen_w' : w'.length = C.linCount + 1 := hw'
      let wp := w'.take C.linCount
      let b0 := OracleCircuit.lookup w' C.linCount
      have hwp_len : wp.length = C.linCount := by rw [List.length_take]; omega
      have hw'_eq : w' = wp ++ [b0] := by
        refine List.ext_getElem (by simp [hwp_len, hlen_w']) fun t ht1 ht2 => ?_
        by_cases hlt : t < C.linCount
        · rw [List.getElem_append_left (by omega), List.getElem_take]
        · have ht_eq : t = C.linCount := by omega
          subst ht_eq
          rw [List.getElem_append_right (by omega)]
          simp only [hwp_len, Nat.sub_self, List.getElem_cons_zero, b0, lookup_eq_getElem ht1]
      have hwp_sat : ∀ e ∈ C.linEqs, e.Satisfied (x ++ wp) := by
        intro e he
        have hs := hsat' e (List.mem_append_left _ he)
        rw [hw'_eq] at hs
        have hlt := (heqs e he).2.2
        have haux : ∀ (ws : List Nat) (r : Bool),
            (∀ u ∈ ws, u < C.varCount + C.linCount) →
            (LinEq.mk ws r).lhsVal (x ++ (wp ++ [b0])) = (LinEq.mk ws r).lhsVal (x ++ wp) := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ihu =>
              intro r hus
              simp only [LinEq.lhsVal_cons, ← List.append_assoc]
              have hu : u < (x ++ wp).length := by
                simp only [List.length_append, hx, hwp_len, LPCircuit.moveTopXorToLin]
                exact hus u List.mem_cons_self
              rw [lookup_append_left_lt (xs := x ++ wp) (ys := [b0]) hu]
              congr 1
              rw [List.append_assoc]
              exact ihu r (fun z hz => hus z (List.mem_cons_of_mem u hz))
        dsimp only [LinEq.Satisfied] at hs ⊢
        rw [← haux e.wires e.rhs hlt]
        exact hs
      have hwp_eq : wp = w := hwuniq wp ⟨hwp_len, hwp_sat⟩
      have hnew := hsat' newEq (List.mem_append_right _ List.mem_cons_self)
      rw [hw'_eq, hwp_eq] at hnew
      dsimp only [LinEq.Satisfied, newEq] at hnew
      rw [LinEq.lhsVal_cancelWireDups] at hnew
      simp only [LinEq.lhsVal, List.foldl_cons, List.foldl_nil, Bool.false_xor,
        ← List.append_assoc] at hnew
      dsimp only [newWire] at hnew
      have hl_len : (x ++ w).length = C.varCount + C.linCount := by
        simp only [List.length_append, hx, hw, LPCircuit.moveTopXorToLin]
      rw [lookup_append_singleton_eq hl_len,
        lookup_append_left_lt (xs := x ++ w) (ys := [b0]) (hl_len.symm ▸ hg₀_wf.1),
        lookup_append_left_lt (xs := x ++ w) (ys := [b0]) (hl_len.symm ▸ hg₀_wf.2)] at hnew
      have hb0_eq : b0 = v0 := by
        dsimp only [v0]
        rw [b2Op_xor_exact_form hxor]
        revert hnew
        generalize b0 = vb
        generalize OracleCircuit.lookup (x ++ w) g₀.lhs = vl
        generalize OracleCircuit.lookup (x ++ w) g₀.rhs = vr
        cases vb <;> cases vl <;> cases vr <;> cases g₀.op.f00 <;> decide
      rw [hw'_eq, hwp_eq, hb0_eq]
  refine ⟨⟨hwf', hlin'⟩, fun x hx w' hw' hsat' => ?_⟩
  obtain ⟨w, ⟨hw, hwsat⟩, hwuniq⟩ := hlin x hx
  let v0 := g₀.op.eval (OracleCircuit.lookup (x ++ w) g₀.lhs)
    (OracleCircuit.lookup (x ++ w) g₀.rhs)
  have hw'_eq : w' = w ++ [v0] := by
    have hspec := (hlin' x hx).choose_spec
    have h1 := hspec.2 w' ⟨hw', hsat'⟩
    have h2 : (w ++ [v0]).length = C.linCount + 1 ∧
        ∀ e ∈ (C.moveTopXorToLin g₀ rest).linEqs, e.Satisfied (x ++ (w ++ [v0])) := by
      refine ⟨by simp [hw], fun e he => ?_⟩
      simp only [LPCircuit.moveTopXorToLin, List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · dsimp only [LinEq.Satisfied]
        have hlt := (heqs e he).2.2
        have haux : ∀ (ws : List Nat) (r : Bool),
            (∀ u ∈ ws, u < C.varCount + C.linCount) →
            (LinEq.mk ws r).lhsVal (x ++ (w ++ [v0])) = (LinEq.mk ws r).lhsVal (x ++ w) := by
          intro ws; induction ws with
          | nil => intro _ _; rfl
          | cons u us ihu =>
              intro r hus
              simp only [LinEq.lhsVal_cons, ← List.append_assoc]
              have hu : u < (x ++ w).length := by
                simp only [List.length_append, hx, hw, LPCircuit.moveTopXorToLin]
                exact hus u List.mem_cons_self
              rw [lookup_append_left_lt (xs := x ++ w) (ys := [v0]) hu]
              congr 1
              rw [List.append_assoc]
              exact ihu r (fun z hz => hus z (List.mem_cons_of_mem u hz))
        rw [haux e.wires e.rhs hlt]
        exact hwsat e he
      · dsimp only [LinEq.Satisfied]
        rw [LinEq.lhsVal_cancelWireDups]
        simp only [LinEq.lhsVal, List.foldl_cons, List.foldl_nil, Bool.false_xor,
          ← List.append_assoc]
        have hl_len : (x ++ w).length = C.varCount + C.linCount := by
          simp only [List.length_append, hx, hw, LPCircuit.moveTopXorToLin]
        rw [lookup_append_singleton_eq hl_len,
          lookup_append_left_lt (xs := x ++ w) (ys := [v0]) (hl_len.symm ▸ hg₀_wf.1),
          lookup_append_left_lt (xs := x ++ w) (ys := [v0]) (hl_len.symm ▸ hg₀_wf.2)]
        dsimp only [v0]
        rw [b2Op_xor_exact_form hxor]
        cases OracleCircuit.lookup (x ++ w) g₀.lhs <;>
          cases OracleCircuit.lookup (x ++ w) g₀.rhs <;> cases g₀.op.f00 <;> rfl
    exact h1.trans (hspec.2 (w ++ [v0]) h2).symm
  rw [hw'_eq, ← List.append_assoc]
  have hev := heval x hx w hw hwsat
  rw [hnl] at hev
  exact hev

end PNP.FGHK16

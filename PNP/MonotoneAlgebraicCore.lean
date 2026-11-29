/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

/-!
# Monotone vs. General Algebraic Circuits & Balanced Rectangle Decomposition

This module develops the foundational syntax, semantics, formal polynomial
correspondence, complexity classes (`mVP`, `VP`, `mVNP`, `VNP`), and the
Hyafil (1979) / Jerrum–Snir (1982) balanced product-rectangle decomposition
theorem for monotone algebraic circuits:

1. **Multivariate Monomials & Combinatorial Minkowski Sums (`Monomial N`):**
   - Represents `N`-variable exponent tuples `Monomial N` with a constructive,
     `Classical.choice`-free `DecidableEq` instance, additive monoid structure,
     total degree `Monomial.degree`, semiring evaluation `Monomial.eval`, and
     `Finset` Minkowski sum `minkowskiSum A B = {a + b | a ∈ A, b ∈ B}`.
   - Proves commutativity, associativity, union distributivity, and cardinality
     submultiplicativity (`(minkowskiSum A B).card ≤ A.card * B.card`).

2. **Monotone vs. General Algebraic DAG Circuits (`MonotoneAlgCirc N`, `GenAlgCirc R N`):**
   - Formalizes directed acyclic straight-line circuits `MonotoneAlgCirc N` with
     non-negative `Nat` constants and `{add, mul}` gates (forbidding subtraction
     and negative constants), alongside `GenAlgCirc R N` over a commutative ring
     `R` with `{neg, add, sub, mul}` gates.
   - Defines gate count `size`, acyclicity `WellFormed`, syntactic upper-bound
     degree `syntacticDegree`, semiring/ring evaluations `evalMonotone` and
     `evalGen`, and the size/degree-preserving embedding `MonotoneAlgCirc.toGen`
     (`monotoneToGen_eval_eq`).

3. **Zero-Cancellation Support Semantics & Kronecker Coefficient Uniqueness:**
   - Defines `monomialSupport : MonotoneAlgCirc N → Finset (Monomial N)` and
     `monotoneCoeff : MonotoneAlgCirc N → Monomial N → Nat`.
   - Proves the Jerrum–Snir zero-cancellation law: `m ∈ monomialSupport C ↔
     0 < monotoneCoeff C m`, with `support(P + Q) = support(P) ∪ support(Q)` and
     `support(P · Q) = minkowskiSum (support P) (support Q)`, and formal
     expansion `evalMonotone C x = ∑ m ∈ monomialSupport C, monotoneCoeff C m * m.eval x`.
   - Proves Kronecker substitution uniqueness (`formalPoly_ext_of_eval_nat`,
     `monomialSupport_eq_of_eval_int`): any monotone algebraic circuit agreeing
     pointwise on `Nat^N` (or `Int^N`) with a formal polynomial has the exact
     same formal coefficients and monomial support, with no homogeneity or
     multilinearity restriction on intermediate circuit gates.

4. **Balanced Monotone Rectangle Decomposition (`balanced_monotone_rectangle_decomposition`):**
   - Proves constructively that for every well-formed `MonotoneAlgCirc N` `C` of
     size `S` and every degree `d ≥ 2`, the degree-`d` homogeneous slice of
     `monomialSupport C` is an exact union of `M ≤ 2 * S * d` combinatorial
     product rectangles `minkowskiSum A_k B_k`, where every `(A_k, B_k)` is
     nonempty, `A_k` is homogeneous of degree `d_k` with `⌈d / 3⌉ ≤ d_k ≤ ⌊2d / 3⌋`
     (`(d + 2) / 3 ≤ d_k ≤ (2 * d) / 3`), and `B_k` is homogeneous of degree `d - d_k`.
   - Provides the weighted rectangle-counting lower-bound combinator
     `monotone_size_lower_bound_of_rect_cap`.

5. **Algebraic Complexity Classes (`InMVP`, `InVP`, `InMVNP`, `InVNP`):**
   - Packages formal integer polynomial families `PolyFamily` and Valiant's
     classes `mVP`, `VP`, `mVNP` (hypercube sums over `{0, 1}^{w(n)}` feeding
     witness literals `(b, 1 - b)` into a monotone verifier circuit), and `VNP`.
   - Proves `mvp_subset_vp`, `mvp_subset_mvnp`, and the exponential-to-superpolynomial
     separation bridge `not_inMVP_of_exp_lower_bound`.
-/

namespace PNP.MonotoneAlgebraicCore

open scoped BigOperators

private theorem finset_sum_comm {α β γ : Type*} [DecidableEq α] [AddCommMonoid γ]
    (s : Finset α) (t : Finset β) (f : α → β → γ) :
    (∑ x ∈ s, ∑ y ∈ t, f x y) = ∑ y ∈ t, ∑ x ∈ s, f x y := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ih, ← Finset.sum_add_distrib]

/-! ## Section 1: Multivariate Monomials & Combinatorial Minkowski Sums -/

/-- Multivariate monomial over `N` variables, represented by its exponent tuple
`exp : Fin N → Nat`. -/
@[ext]
structure Monomial (N : Nat) where
  -- Exponent of each variable `i : Fin N`.
  exp : Fin N → Nat

namespace Monomial

-- Constructive equality check on `Fin N → Nat` avoiding `Classical.choice`.
private def decEqExp : ∀ {N : Nat} (f g : Fin N → Nat), Decidable (f = g)
  | 0, _, _ => isTrue (funext fun i => Fin.elim0 i)
  | N + 1, f, g =>
      if h0 : f 0 = g 0 then
        match decEqExp (fun i : Fin N => f i.succ) (fun i : Fin N => g i.succ) with
        | isTrue hs =>
            isTrue (funext (Fin.cases h0 (fun i => congrFun hs i)))
        | isFalse hs =>
            isFalse (fun hfg => hs (funext fun i => congrFun hfg i.succ))
      else
        isFalse (fun hfg => h0 (congrFun hfg 0))

instance instDecidableEq {N : Nat} : DecidableEq (Monomial N) := fun a b =>
  match decEqExp a.exp b.exp with
  | isTrue h => isTrue (Monomial.ext h)
  | isFalse h => isFalse (fun hab => h (congrArg Monomial.exp hab))

/-- The constant-`1` monomial with all exponents equal to `0`. -/
def zero (N : Nat) : Monomial N := ⟨fun _ => 0⟩

/-- Componentwise addition of exponent tuples, corresponding to monomial multiplication. -/
def add {N : Nat} (m₁ m₂ : Monomial N) : Monomial N :=
  ⟨fun i => m₁.exp i + m₂.exp i⟩

instance instZero {N : Nat} : Zero (Monomial N) := ⟨zero N⟩
instance instAdd {N : Nat} : Add (Monomial N) := ⟨add⟩

/-- Simp lemma for `(0 : Monomial N).exp`. -/
@[simp]
theorem zero_exp {N : Nat} (i : Fin N) : (0 : Monomial N).exp i = 0 := rfl

/-- Simp lemma for `(m₁ + m₂).exp`. -/
@[simp]
theorem add_exp {N : Nat} (m₁ m₂ : Monomial N) (i : Fin N) :
    (m₁ + m₂).exp i = m₁.exp i + m₂.exp i := rfl

/-- Scalar multiple `k • m` of a monomial exponent tuple. -/
def nsmulMonomial {N : Nat} (k : Nat) (m : Monomial N) : Monomial N :=
  ⟨fun i => k * m.exp i⟩

instance instAddCommMonoid {N : Nat} : AddCommMonoid (Monomial N) where
  add_assoc a b c := by ext i; exact Nat.add_assoc _ _ _
  zero_add a := by ext i; exact Nat.zero_add _
  add_zero a := by ext i; exact Nat.add_zero _
  nsmul := nsmulMonomial
  nsmul_zero a := by ext i; exact Nat.zero_mul _
  nsmul_succ n a := by
    ext i
    change (n + 1) * a.exp i = n * a.exp i + a.exp i
    exact Nat.succ_mul n (a.exp i)
  add_comm a b := by ext i; exact Nat.add_comm _ _

/-- Single-variable degree-`1` monomial `x_i`. -/
def single {N : Nat} (i : Fin N) : Monomial N :=
  ⟨fun j => if j = i then 1 else 0⟩

/-- Exponent lookup on `Monomial.single`. -/
@[simp]
theorem single_exp {N : Nat} (i j : Fin N) :
    (single i).exp j = if j = i then 1 else 0 := rfl

/-- Total degree `∑ i, m.exp i` of a monomial `m`. -/
def degree {N : Nat} (m : Monomial N) : Nat :=
  ∑ i : Fin N, m.exp i

/-- The zero monomial has total degree `0`. -/
@[simp]
theorem degree_zero {N : Nat} : (0 : Monomial N).degree = 0 := by
  simp [degree]

/-- A single variable `x_i` has total degree `1`. -/
@[simp]
theorem degree_single {N : Nat} (i : Fin N) : (single i).degree = 1 := by
  simp [degree]

/-- Total degree is additive under monomial addition (`multiplication of monomials`). -/
@[simp]
theorem degree_add {N : Nat} (m₁ m₂ : Monomial N) :
    (m₁ + m₂).degree = m₁.degree + m₂.degree := by
  simp [degree, Finset.sum_add_distrib]

/-- Every individual variable's exponent is bounded by the total degree. -/
theorem exp_le_degree {N : Nat} (m : Monomial N) (i : Fin N) :
    m.exp i ≤ m.degree :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- Evaluate a monomial `∏ i, (x i) ^ (m.exp i)` in any commutative semiring `S`. -/
def eval {N : Nat} {S : Type*} [CommSemiring S] (m : Monomial N) (x : Fin N → S) : S :=
  ∏ i : Fin N, (x i) ^ (m.exp i)

/-- Evaluating the zero monomial yields `1`. -/
@[simp]
theorem eval_zero {N : Nat} {S : Type*} [CommSemiring S] (x : Fin N → S) :
    (0 : Monomial N).eval x = 1 := by
  simp [eval]

/-- Evaluating `single i` yields `x i`. -/
@[simp]
theorem eval_single {N : Nat} {S : Type*} [CommSemiring S] (i : Fin N) (x : Fin N → S) :
    (single i).eval x = x i := by
  unfold eval single
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Evaluating `m₁ + m₂` multiplies the evaluations of `m₁` and `m₂`. -/
theorem eval_add {N : Nat} {S : Type*} [CommSemiring S]
    (m₁ m₂ : Monomial N) (x : Fin N → S) :
    (m₁ + m₂).eval x = m₁.eval x * m₂.eval x := by
  unfold eval
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [add_exp, pow_add]

/-- Semiring homomorphisms commute with monomial evaluation. -/
theorem map_eval {N : Nat} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (m : Monomial N) (x : Fin N → R) :
    φ (m.eval x) = m.eval (fun i => φ (x i)) := by
  simp [eval, map_prod, map_pow]

end Monomial

/-- Combinatorial Minkowski sum `{a + b | a ∈ A, b ∈ B}` of two monomial sets,
representing the exact monomial support of a product of non-negative polynomials. -/
def minkowskiSum {N : Nat} (A B : Finset (Monomial N)) : Finset (Monomial N) :=
  A.biUnion (fun a => B.image (fun b => a + b))

/-- Membership characterization for `minkowskiSum`. -/
@[simp]
theorem mem_minkowskiSum {N : Nat} {A B : Finset (Monomial N)} {m : Monomial N} :
    m ∈ minkowskiSum A B ↔ ∃ a ∈ A, ∃ b ∈ B, a + b = m := by
  simp [minkowskiSum]

/-- `minkowskiSum ∅ B = ∅`. -/
@[simp]
theorem minkowskiSum_empty_left {N : Nat} (B : Finset (Monomial N)) :
    minkowskiSum ∅ B = ∅ := rfl

/-- `minkowskiSum A ∅ = ∅`. -/
@[simp]
theorem minkowskiSum_empty_right {N : Nat} (A : Finset (Monomial N)) :
    minkowskiSum A ∅ = ∅ := by
  ext m; simp

/-- `{0}` is the left identity for `minkowskiSum`. -/
@[simp]
theorem minkowskiSum_singleton_zero_left {N : Nat} (B : Finset (Monomial N)) :
    minkowskiSum {0} B = B := by
  ext m; simp

/-- `{0}` is the right identity for `minkowskiSum`. -/
@[simp]
theorem minkowskiSum_singleton_zero_right {N : Nat} (A : Finset (Monomial N)) :
    minkowskiSum A {0} = A := by
  ext m; simp

/-- `minkowskiSum` is commutative. -/
theorem minkowskiSum_comm {N : Nat} (A B : Finset (Monomial N)) :
    minkowskiSum A B = minkowskiSum B A := by
  ext m
  simp only [mem_minkowskiSum]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨b, hb, a, ha, add_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩; exact ⟨a, ha, b, hb, add_comm a b⟩

/-- `minkowskiSum` is associative. -/
theorem minkowskiSum_assoc {N : Nat} (A B C : Finset (Monomial N)) :
    minkowskiSum (minkowskiSum A B) C = minkowskiSum A (minkowskiSum B C) := by
  ext m
  simp only [mem_minkowskiSum]
  constructor
  · rintro ⟨ab, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b + c, ⟨b, hb, c, hc, rfl⟩, (add_assoc a b c).symm⟩
  · rintro ⟨a, ha, bc, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, c, hc, add_assoc a b c⟩

/-- `minkowskiSum` distributes over union on the left. -/
theorem minkowskiSum_union_left {N : Nat} (A₁ A₂ B : Finset (Monomial N)) :
    minkowskiSum (A₁ ∪ A₂) B = minkowskiSum A₁ B ∪ minkowskiSum A₂ B := by
  ext m
  simp only [mem_minkowskiSum, Finset.mem_union]
  constructor
  · rintro ⟨a, ha₁ | ha₂, b, hb, rfl⟩
    · exact Or.inl ⟨a, ha₁, b, hb, rfl⟩
    · exact Or.inr ⟨a, ha₂, b, hb, rfl⟩
  · rintro (⟨a, ha₁, b, hb, rfl⟩ | ⟨a, ha₂, b, hb, rfl⟩)
    · exact ⟨a, Or.inl ha₁, b, hb, rfl⟩
    · exact ⟨a, Or.inr ha₂, b, hb, rfl⟩

/-- `minkowskiSum` distributes over union on the right. -/
theorem minkowskiSum_union_right {N : Nat} (A B₁ B₂ : Finset (Monomial N)) :
    minkowskiSum A (B₁ ∪ B₂) = minkowskiSum A B₁ ∪ minkowskiSum A B₂ := by
  rw [minkowskiSum_comm, minkowskiSum_union_left, minkowskiSum_comm B₁, minkowskiSum_comm B₂]

/-- `minkowskiSum A B` is nonempty if and only if both `A` and `B` are nonempty. -/
theorem minkowskiSum_nonempty_iff {N : Nat} {A B : Finset (Monomial N)} :
    (minkowskiSum A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty := by
  simp only [Finset.Nonempty, mem_minkowskiSum]
  constructor
  · rintro ⟨_, a, ha, b, hb, _⟩; exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨a + b, a, ha, b, hb, rfl⟩

/-- Cardinality of `minkowskiSum A B` is at most `A.card * B.card`. -/
theorem minkowskiSum_card_le {N : Nat} (A B : Finset (Monomial N)) :
    (minkowskiSum A B).card ≤ A.card * B.card := by
  unfold minkowskiSum
  refine Nat.le_trans Finset.card_biUnion_le ?_
  calc
    (∑ a ∈ A, (B.image (fun b => a + b)).card) ≤ ∑ _a ∈ A, B.card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = A.card * B.card := by simp

/-! ## Section 2: Monotone vs. General Algebraic DAG Circuits -/

/-- Wire reference in a `MonotoneAlgCirc N`: a non-negative `Nat` constant, an
input variable `x_i`, or the output of an earlier gate `idx`. -/
inductive MonoAlgWire (N : Nat) where
  | const (c : Nat)
  | var (i : Fin N)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Arithmetic gate in a `MonotoneAlgCirc N`: strictly addition or multiplication
(no negation or subtraction). -/
inductive MonoAlgGate (N : Nat) where
  | add (l r : MonoAlgWire N)
  | mul (l r : MonoAlgWire N)
  deriving DecidableEq, Repr

/-- Monotone algebraic straight-line DAG circuit over `N` variables with
non-negative `Nat` constants and `{add, mul}` gates. -/
structure MonotoneAlgCirc (N : Nat) where
  -- Topologically ordered list of `{add, mul}` gates.
  gates : List (MonoAlgGate N)
  -- Designated output wire of the circuit.
  output : MonoAlgWire N
  deriving DecidableEq, Repr

/-- Gate count `C.gates.length` of a `MonotoneAlgCirc`. -/
def MonotoneAlgCirc.size {N : Nat} (C : MonotoneAlgCirc N) : Nat :=
  C.gates.length

/-- Check that a `MonoAlgWire` references only gate indices `< bound`. -/
def MonoAlgWire.valid {N : Nat} (bound : Nat) : MonoAlgWire N → Bool
  | .const _ => true
  | .var _ => true
  | .gate idx => decide (idx < bound)

/-- Check that both inputs of a `MonoAlgGate` reference only gate indices `< bound`. -/
def MonoAlgGate.valid {N : Nat} (bound : Nat) : MonoAlgGate N → Bool
  | .add l r => l.valid bound && r.valid bound
  | .mul l r => l.valid bound && r.valid bound

/-- Topological well-formedness (acyclicity) of a `MonotoneAlgCirc`: every gate `i`
references only gates `< i`, and `output` references only `< C.gates.length`. -/
def MonotoneAlgCirc.WellFormed {N : Nat} (C : MonotoneAlgCirc N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `MonoAlgWire` in any semiring `S` given input `x` and
previously evaluated gate values `vals`. -/
def MonoAlgWire.eval {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (vals : List S) : MonoAlgWire N → S
  | .const c => (c : S)
  | .var i => x i
  | .gate idx => vals.getD idx 0

/-- Evaluate a `MonoAlgGate` in any semiring `S` given input `x` and `vals`. -/
def MonoAlgGate.eval {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (vals : List S) : MonoAlgGate N → S
  | .add l r => l.eval x vals + r.eval x vals
  | .mul l r => l.eval x vals * r.eval x vals

/-- Sequentially evaluate a list of `MonoAlgGate`s, appending each gate's value. -/
def evalMonoAlgGates {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (gs : List (MonoAlgGate N)) (acc : List S) : List S :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

private theorem evalMonoAlgGates_nil {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (acc : List S) : evalMonoAlgGates x [] acc = acc := rfl

private theorem evalMonoAlgGates_cons {N : Nat} {S : Type*} [Semiring S]
    (x : Fin N → S) (g : MonoAlgGate N) (gs : List (MonoAlgGate N)) (acc : List S) :
    evalMonoAlgGates x (g :: gs) acc = evalMonoAlgGates x gs (acc ++ [g.eval x acc]) := rfl

/-- Evaluate a `MonotoneAlgCirc N` on assignment `x : Fin N → S` in any semiring `S`. -/
def evalMonotone {N : Nat} {S : Type*} [Semiring S]
    (C : MonotoneAlgCirc N) (x : Fin N → S) : S :=
  C.output.eval x (evalMonoAlgGates x C.gates [])

/-- Syntactic formal degree of a `MonoAlgWire` given previously computed gate degrees. -/
def MonoAlgWire.synDeg {N : Nat} (degs : List Nat) : MonoAlgWire N → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate idx => degs.getD idx 0

/-- Syntactic formal degree of a `MonoAlgGate` (`max` at `.add`, `+` at `.mul`). -/
def MonoAlgGate.synDeg {N : Nat} (degs : List Nat) : MonoAlgGate N → Nat
  | .add l r => Nat.max (l.synDeg degs) (r.synDeg degs)
  | .mul l r => l.synDeg degs + r.synDeg degs

/-- Sequentially compute syntactic formal degrees for a list of `MonoAlgGate`s. -/
def synDegMonoAlgGates {N : Nat} (gs : List (MonoAlgGate N)) (acc : List Nat) : List Nat :=
  gs.foldl (fun degs g => degs ++ [g.synDeg degs]) acc

private theorem synDegMonoAlgGates_cons {N : Nat}
    (g : MonoAlgGate N) (gs : List (MonoAlgGate N)) (acc : List Nat) :
    synDegMonoAlgGates (g :: gs) acc = synDegMonoAlgGates gs (acc ++ [g.synDeg acc]) := rfl

/-- Syntactic formal degree of a `MonotoneAlgCirc N`. -/
def MonotoneAlgCirc.syntacticDegree {N : Nat} (C : MonotoneAlgCirc N) : Nat :=
  C.output.synDeg (synDegMonoAlgGates C.gates [])

/-- Wire reference in a general algebraic circuit `GenAlgCirc R N` with constants in `R`. -/
inductive GenAlgWire (R : Type*) (N : Nat) where
  | const (c : R)
  | var (i : Fin N)
  | gate (idx : Nat)
  deriving DecidableEq, Repr

/-- Arithmetic gate in a general algebraic circuit `GenAlgCirc R N`, supporting
unary negation `neg` and binary subtraction `sub` alongside `add` and `mul`. -/
inductive GenAlgGate (R : Type*) (N : Nat) where
  | neg (w : GenAlgWire R N)
  | add (l r : GenAlgWire R N)
  | sub (l r : GenAlgWire R N)
  | mul (l r : GenAlgWire R N)
  deriving DecidableEq, Repr

/-- General algebraic straight-line DAG circuit over `N` variables with constants
in `R` and `{neg, add, sub, mul}` gates (enabling monomial cancellation). -/
structure GenAlgCirc (R : Type*) (N : Nat) where
  -- Topologically ordered list of `{neg, add, sub, mul}` gates.
  gates : List (GenAlgGate R N)
  -- Designated output wire of the circuit.
  output : GenAlgWire R N
  deriving DecidableEq, Repr

/-- Gate count `C.gates.length` of a `GenAlgCirc`. -/
def GenAlgCirc.size {R : Type*} {N : Nat} (C : GenAlgCirc R N) : Nat :=
  C.gates.length

/-- Check that a `GenAlgWire` references only gate indices `< bound`. -/
def GenAlgWire.valid {R : Type*} {N : Nat} (bound : Nat) : GenAlgWire R N → Bool
  | .const _ => true
  | .var _ => true
  | .gate idx => decide (idx < bound)

/-- Check that all inputs of a `GenAlgGate` reference only gate indices `< bound`. -/
def GenAlgGate.valid {R : Type*} {N : Nat} (bound : Nat) : GenAlgGate R N → Bool
  | .neg w => w.valid bound
  | .add l r => l.valid bound && r.valid bound
  | .sub l r => l.valid bound && r.valid bound
  | .mul l r => l.valid bound && r.valid bound

/-- Topological well-formedness (acyclicity) of a `GenAlgCirc`. -/
def GenAlgCirc.WellFormed {R : Type*} {N : Nat} (C : GenAlgCirc R N) : Prop :=
  C.output.valid C.gates.length = true ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].valid i = true

/-- Evaluate a `GenAlgWire` in a ring `R` given input `x` and gate values `vals`. -/
def GenAlgWire.eval {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (vals : List R) : GenAlgWire R N → R
  | .const c => c
  | .var i => x i
  | .gate idx => vals.getD idx 0

/-- Evaluate a `GenAlgGate` in a ring `R` given input `x` and gate values `vals`. -/
def GenAlgGate.eval {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (vals : List R) : GenAlgGate R N → R
  | .neg w => -(w.eval x vals)
  | .add l r => l.eval x vals + r.eval x vals
  | .sub l r => l.eval x vals - r.eval x vals
  | .mul l r => l.eval x vals * r.eval x vals

/-- Sequentially evaluate a list of `GenAlgGate`s, appending each gate's value. -/
def evalGenAlgGates {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (gs : List (GenAlgGate R N)) (acc : List R) : List R :=
  gs.foldl (fun vals g => vals ++ [g.eval x vals]) acc

private theorem evalGenAlgGates_cons {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (g : GenAlgGate R N) (gs : List (GenAlgGate R N)) (acc : List R) :
    evalGenAlgGates x (g :: gs) acc = evalGenAlgGates x gs (acc ++ [g.eval x acc]) := rfl

/-- Evaluate a `GenAlgCirc R N` on assignment `x : Fin N → R` in a ring `R`. -/
def evalGen {R : Type*} [Ring R] {N : Nat}
    (C : GenAlgCirc R N) (x : Fin N → R) : R :=
  C.output.eval x (evalGenAlgGates x C.gates [])

/-- Syntactic formal degree of a `GenAlgWire`. -/
def GenAlgWire.synDeg {R : Type*} {N : Nat} (degs : List Nat) : GenAlgWire R N → Nat
  | .const _ => 0
  | .var _ => 1
  | .gate idx => degs.getD idx 0

/-- Syntactic formal degree of a `GenAlgGate`. -/
def GenAlgGate.synDeg {R : Type*} {N : Nat} (degs : List Nat) : GenAlgGate R N → Nat
  | .neg w => w.synDeg degs
  | .add l r => Nat.max (l.synDeg degs) (r.synDeg degs)
  | .sub l r => Nat.max (l.synDeg degs) (r.synDeg degs)
  | .mul l r => l.synDeg degs + r.synDeg degs

/-- Sequentially compute syntactic formal degrees for a list of `GenAlgGate`s. -/
def synDegGenAlgGates {R : Type*} {N : Nat}
    (gs : List (GenAlgGate R N)) (acc : List Nat) : List Nat :=
  gs.foldl (fun degs g => degs ++ [g.synDeg degs]) acc

private theorem synDegGenAlgGates_cons {R : Type*} {N : Nat}
    (g : GenAlgGate R N) (gs : List (GenAlgGate R N)) (acc : List Nat) :
    synDegGenAlgGates (g :: gs) acc = synDegGenAlgGates gs (acc ++ [g.synDeg acc]) := rfl

/-- Syntactic formal degree of a `GenAlgCirc R N`. -/
def GenAlgCirc.syntacticDegree {R : Type*} {N : Nat} (C : GenAlgCirc R N) : Nat :=
  C.output.synDeg (synDegGenAlgGates C.gates [])

/-- Map constants of a `GenAlgWire` along `f : R → S`. -/
def GenAlgWire.mapConsts {R S : Type*} {N : Nat} (f : R → S) :
    GenAlgWire R N → GenAlgWire S N
  | .const c => .const (f c)
  | .var i => .var i
  | .gate idx => .gate idx

/-- Map constants of a `GenAlgGate` along `f : R → S`. -/
def GenAlgGate.mapConsts {R S : Type*} {N : Nat} (f : R → S) :
    GenAlgGate R N → GenAlgGate S N
  | .neg w => .neg (w.mapConsts f)
  | .add l r => .add (l.mapConsts f) (r.mapConsts f)
  | .sub l r => .sub (l.mapConsts f) (r.mapConsts f)
  | .mul l r => .mul (l.mapConsts f) (r.mapConsts f)

/-- Map constants of a `GenAlgCirc` along `f : R → S`, preserving size and topology. -/
def GenAlgCirc.mapConsts {R S : Type*} {N : Nat} (f : R → S)
    (C : GenAlgCirc R N) : GenAlgCirc S N :=
  { gates := C.gates.map (GenAlgGate.mapConsts f)
    output := C.output.mapConsts f }

/-- Mapping constants preserves `GenAlgCirc.size`. -/
@[simp]
theorem GenAlgCirc.mapConsts_size {R S : Type*} {N : Nat} (f : R → S)
    (C : GenAlgCirc R N) : (C.mapConsts f).size = C.size := by
  simp [GenAlgCirc.mapConsts, GenAlgCirc.size]

/-- Embed a `MonoAlgWire` into `GenAlgWire R N` via `Nat.cast`. -/
def MonoAlgWire.toGen (R : Type*) [NatCast R] {N : Nat} :
    MonoAlgWire N → GenAlgWire R N
  | .const c => .const (c : R)
  | .var i => .var i
  | .gate idx => .gate idx

/-- Embed a `MonoAlgGate` into `GenAlgGate R N`. -/
def MonoAlgGate.toGen (R : Type*) [NatCast R] {N : Nat} :
    MonoAlgGate N → GenAlgGate R N
  | .add l r => .add (l.toGen R) (r.toGen R)
  | .mul l r => .mul (l.toGen R) (r.toGen R)

/-- Embed a `MonotoneAlgCirc N` into `GenAlgCirc R N` with zero size or degree overhead. -/
def MonotoneAlgCirc.toGen (R : Type*) [NatCast R] {N : Nat}
    (C : MonotoneAlgCirc N) : GenAlgCirc R N :=
  { gates := C.gates.map (MonoAlgGate.toGen R)
    output := C.output.toGen R }

/-- Embedding `MonotoneAlgCirc` into `GenAlgCirc` preserves exact gate count. -/
@[simp]
theorem MonotoneAlgCirc.toGen_size (R : Type*) [NatCast R] {N : Nat}
    (C : MonotoneAlgCirc N) : (C.toGen R).size = C.size := by
  simp [MonotoneAlgCirc.toGen, GenAlgCirc.size, MonotoneAlgCirc.size]

private theorem monoToGen_wire_valid (R : Type*) [NatCast R] {N : Nat}
    (bound : Nat) (w : MonoAlgWire N) :
    (w.toGen R).valid bound = w.valid bound := by
  cases w <;> rfl

private theorem monoToGen_gate_valid (R : Type*) [NatCast R] {N : Nat}
    (bound : Nat) (g : MonoAlgGate N) :
    (g.toGen R).valid bound = g.valid bound := by
  cases g <;> simp [MonoAlgGate.toGen, GenAlgGate.valid, MonoAlgGate.valid, monoToGen_wire_valid]

/-- Embedding `MonotoneAlgCirc` into `GenAlgCirc` preserves `WellFormed`. -/
theorem MonotoneAlgCirc.toGen_wellFormed (R : Type*) [NatCast R] {N : Nat}
    {C : MonotoneAlgCirc N} (hWF : C.WellFormed) : (C.toGen R).WellFormed := by
  refine ⟨?_, ?_⟩
  · simpa [MonotoneAlgCirc.toGen, monoToGen_wire_valid] using hWF.1
  · intro i hi
    simp only [MonotoneAlgCirc.toGen, List.length_map] at hi
    simpa [MonotoneAlgCirc.toGen, monoToGen_gate_valid] using hWF.2 i hi

private theorem monoToGen_wire_synDeg (R : Type*) [NatCast R] {N : Nat}
    (degs : List Nat) (w : MonoAlgWire N) :
    (w.toGen R).synDeg degs = w.synDeg degs := by
  cases w <;> rfl

private theorem monoToGen_gates_synDeg (R : Type*) [NatCast R] {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List Nat),
      synDegGenAlgGates (gs.map (MonoAlgGate.toGen R)) acc = synDegMonoAlgGates gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (g.toGen R).synDeg acc = g.synDeg acc := by
        cases g <;>
          simp [MonoAlgGate.toGen, GenAlgGate.synDeg, MonoAlgGate.synDeg, monoToGen_wire_synDeg]
      rw [List.map_cons, synDegGenAlgGates_cons, synDegMonoAlgGates_cons, hg]
      exact monoToGen_gates_synDeg R gs _

/-- Embedding `MonotoneAlgCirc` into `GenAlgCirc` preserves `syntacticDegree`. -/
@[simp]
theorem MonotoneAlgCirc.toGen_syntacticDegree (R : Type*) [NatCast R] {N : Nat}
    (C : MonotoneAlgCirc N) : (C.toGen R).syntacticDegree = C.syntacticDegree := by
  simp [GenAlgCirc.syntacticDegree, MonotoneAlgCirc.syntacticDegree, MonotoneAlgCirc.toGen,
    monoToGen_gates_synDeg, monoToGen_wire_synDeg]

private theorem monoToGen_wire_eval {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) (vals : List R) (w : MonoAlgWire N) :
    (w.toGen R).eval x vals = w.eval x vals := by
  cases w <;> rfl

private theorem monoToGen_gates_eval {R : Type*} [Ring R] {N : Nat}
    (x : Fin N → R) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List R),
      evalGenAlgGates x (gs.map (MonoAlgGate.toGen R)) acc = evalMonoAlgGates x gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (g.toGen R).eval x acc = g.eval x acc := by
        cases g <;>
          simp [MonoAlgGate.toGen, GenAlgGate.eval, MonoAlgGate.eval, monoToGen_wire_eval]
      rw [List.map_cons, evalGenAlgGates_cons, evalMonoAlgGates_cons, hg]
      exact monoToGen_gates_eval x gs _

/-- **Semantic Equivalence of Monotone-to-General Embedding (`monotoneToGen_eval_eq`):**
Evaluating `C.toGen R` in any ring `R` agrees identically with `evalMonotone C`. -/
theorem monotoneToGen_eval_eq {R : Type*} [Ring R] {N : Nat}
    (C : MonotoneAlgCirc N) (x : Fin N → R) :
    evalGen (C.toGen R) x = evalMonotone C x := by
  simp [evalGen, evalMonotone, MonotoneAlgCirc.toGen, monoToGen_gates_eval, monoToGen_wire_eval]

private theorem mapConsts_wire_eval {R S : Type*} [Ring R] [Ring S] {N : Nat}
    (φ : R →+* S) (x : Fin N → R) (vals : List R) (w : GenAlgWire R N) :
    (w.mapConsts φ).eval (fun i => φ (x i)) (vals.map φ) = φ (w.eval x vals) := by
  cases w with
  | const c => rfl
  | var i => rfl
  | gate idx =>
      simp only [GenAlgWire.mapConsts, GenAlgWire.eval]
      induction vals generalizing idx with
      | nil => simp [List.getD]
      | cons v vs ih =>
          cases idx with
          | zero => simp [List.getD]
          | succ k => simpa [List.getD] using ih k

private theorem mapConsts_gates_eval {R S : Type*} [Ring R] [Ring S] {N : Nat}
    (φ : R →+* S) (x : Fin N → R) :
    ∀ (gs : List (GenAlgGate R N)) (acc : List R),
      evalGenAlgGates (fun i => φ (x i)) (gs.map (GenAlgGate.mapConsts φ)) (acc.map φ) =
        (evalGenAlgGates x gs acc).map φ
  | [], _ => rfl
  | g :: gs, acc => by
      have hg : (g.mapConsts φ).eval (fun i => φ (x i)) (acc.map φ) = φ (g.eval x acc) := by
        cases g <;>
          simp [GenAlgGate.mapConsts, GenAlgGate.eval, mapConsts_wire_eval,
            map_neg, map_add, map_sub, map_mul]
      have happ : acc.map φ ++ [φ (g.eval x acc)] = (acc ++ [g.eval x acc]).map φ := by simp
      rw [List.map_cons, evalGenAlgGates_cons, evalGenAlgGates_cons, hg, happ]
      exact mapConsts_gates_eval φ x gs (acc ++ [g.eval x acc])

/-- Ring homomorphisms commute with `GenAlgCirc` evaluation under `mapConsts`. -/
theorem evalGen_mapConsts {R S : Type*} [Ring R] [Ring S] {N : Nat}
    (φ : R →+* S) (C : GenAlgCirc R N) (x : Fin N → R) :
    evalGen (C.mapConsts φ) (fun i => φ (x i)) = φ (evalGen C x) := by
  unfold evalGen GenAlgCirc.mapConsts
  have hgs := mapConsts_gates_eval φ x C.gates []
  simp only [List.map_nil] at hgs
  dsimp only
  rw [hgs, mapConsts_wire_eval]

/-! ## Section 3: Zero-Cancellation Support Semantics & Kronecker Coefficient Uniqueness -/

/-- Formal non-negative polynomial representation `(supp, coeff)` over `N` variables. -/
structure MonoFormalPoly (N : Nat) where
  -- Finite monomial support `{m | coeff m > 0}`.
  supp : Finset (Monomial N)
  -- Non-negative integer coefficient of each monomial.
  coeff : Monomial N → Nat

namespace MonoFormalPoly

/-- Zero-cancellation invariant: `m ∈ supp ↔ 0 < coeff m`. -/
def Valid {N : Nat} (P : MonoFormalPoly N) : Prop :=
  ∀ m : Monomial N, m ∈ P.supp ↔ 0 < P.coeff m

/-- Formal zero polynomial. -/
def zeroPoly (N : Nat) : MonoFormalPoly N :=
  ⟨∅, fun _ => 0⟩

/-- Formal non-negative constant polynomial `c`. -/
def constPoly {N : Nat} (c : Nat) : MonoFormalPoly N :=
  ⟨if c = 0 then ∅ else {0}, fun m => if m = 0 then c else 0⟩

/-- Formal variable polynomial `x_i`. -/
def varPoly {N : Nat} (i : Fin N) : MonoFormalPoly N :=
  ⟨{Monomial.single i}, fun m => if m = Monomial.single i then 1 else 0⟩

/-- Formal sum of two non-negative polynomials (`supp = P.supp ∪ Q.supp`). -/
def addPoly {N : Nat} (P Q : MonoFormalPoly N) : MonoFormalPoly N :=
  ⟨P.supp ∪ Q.supp, fun m => P.coeff m + Q.coeff m⟩

/-- Formal product of two non-negative polynomials (`supp = minkowskiSum P.supp Q.supp`). -/
def mulPoly {N : Nat} (P Q : MonoFormalPoly N) : MonoFormalPoly N :=
  ⟨minkowskiSum P.supp Q.supp,
   fun m => ∑ a ∈ P.supp, ∑ b ∈ Q.supp, if a + b = m then P.coeff a * Q.coeff b else 0⟩

/-- Evaluate a `MonoFormalPoly` in any commutative semiring `S`. -/
def eval {N : Nat} {S : Type*} [CommSemiring S] (P : MonoFormalPoly N) (x : Fin N → S) : S :=
  ∑ m ∈ P.supp, (P.coeff m : S) * m.eval x

/-- `zeroPoly` satisfies `Valid`. -/
theorem valid_zero (N : Nat) : (zeroPoly N).Valid := by
  intro m; simp [zeroPoly]

/-- `constPoly c` satisfies `Valid`. -/
theorem valid_const {N : Nat} (c : Nat) : (constPoly (N := N) c).Valid := by
  intro m
  unfold constPoly
  by_cases hc : c = 0
  · subst hc; simp
  · simp only [hc, ↓reduceIte, Finset.mem_singleton]
    by_cases hm : m = 0
    · subst hm; simp [Nat.pos_of_ne_zero hc]
    · simp [hm]

/-- `varPoly i` satisfies `Valid`. -/
theorem valid_var {N : Nat} (i : Fin N) : (varPoly i).Valid := by
  intro m
  unfold varPoly
  by_cases hm : m = Monomial.single i
  · subst hm; simp
  · simp [hm]

/-- **Zero-Cancellation on Addition:** `addPoly` preserves `Valid`. -/
theorem valid_add {N : Nat} {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid) : (addPoly P Q).Valid := by
  intro m
  simp only [addPoly, Finset.mem_union, hP m, hQ m]
  omega

/-- **Zero-Cancellation on Multiplication:** `mulPoly` preserves `Valid`. -/
theorem valid_mul {N : Nat} {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid) : (mulPoly P Q).Valid := by
  intro m
  simp only [mulPoly, mem_minkowskiSum]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    have ha_pos : 0 < P.coeff a := (hP a).mp ha
    have hb_pos : 0 < Q.coeff b := (hQ b).mp hb
    have hprod : 0 < P.coeff a * Q.coeff b := Nat.mul_pos ha_pos hb_pos
    have hinner : P.coeff a * Q.coeff b ≤
        ∑ b' ∈ Q.supp, if a + b' = a + b then P.coeff a * Q.coeff b' else 0 := by
      have := Finset.single_le_sum
        (f := fun b' => if a + b' = a + b then P.coeff a * Q.coeff b' else 0)
        (fun _ _ => Nat.zero_le _) hb
      simpa using this
    have houter : (∑ b' ∈ Q.supp, if a + b' = a + b then P.coeff a * Q.coeff b' else 0) ≤
        ∑ a' ∈ P.supp, ∑ b' ∈ Q.supp, if a' + b' = a + b then P.coeff a' * Q.coeff b' else 0 :=
      Finset.single_le_sum
        (f := fun a' => ∑ b' ∈ Q.supp, if a' + b' = a + b then P.coeff a' * Q.coeff b' else 0)
        (fun _ _ => Nat.zero_le _) ha
    exact Nat.lt_of_lt_of_le hprod (Nat.le_trans hinner houter)
  · intro hpos
    by_contra hnone
    have hzero : (∑ a ∈ P.supp, ∑ b ∈ Q.supp,
        if a + b = m then P.coeff a * Q.coeff b else 0) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have hne : a + b ≠ m := fun heq => hnone ⟨a, ha, b, hb, heq⟩
      simp [hne]
    omega

/-- Evaluating `constPoly c` yields `(c : S)`. -/
theorem eval_const {N : Nat} {S : Type*} [CommSemiring S] (c : Nat) (x : Fin N → S) :
    (constPoly (N := N) c).eval x = (c : S) := by
  unfold eval constPoly
  by_cases hc : c = 0
  · subst hc; simp
  · simp [hc]

/-- Evaluating `varPoly i` yields `x i`. -/
theorem eval_var {N : Nat} {S : Type*} [CommSemiring S] (i : Fin N) (x : Fin N → S) :
    (varPoly i).eval x = x i := by
  simp [eval, varPoly]

/-- Evaluating `addPoly P Q` equals `P.eval x + Q.eval x` for valid `P, Q`. -/
theorem eval_add {N : Nat} {S : Type*} [CommSemiring S] {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid) (x : Fin N → S) :
    (addPoly P Q).eval x = P.eval x + Q.eval x := by
  unfold eval addPoly
  dsimp only
  simp only [Nat.cast_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine (Finset.sum_subset Finset.subset_union_left fun m _ hmP => ?_).symm
    have h0 : P.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hP m).mpr hmP)
    simp [h0]
  · refine (Finset.sum_subset Finset.subset_union_right fun m _ hmQ => ?_).symm
    have h0 : Q.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hQ m).mpr hmQ)
    simp [h0]

/-- Evaluating `mulPoly P Q` equals `P.eval x * Q.eval x`. -/
theorem eval_mul {N : Nat} {S : Type*} [CommSemiring S] (P Q : MonoFormalPoly N)
    (x : Fin N → S) :
    (mulPoly P Q).eval x = P.eval x * Q.eval x := by
  unfold eval mulPoly
  dsimp only
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hswap :
      (∑ m ∈ minkowskiSum P.supp Q.supp,
        ((∑ a ∈ P.supp, ∑ b ∈ Q.supp,
          if a + b = m then P.coeff a * Q.coeff b else 0 : Nat) : S) * m.eval x) =
      ∑ a ∈ P.supp, ∑ b ∈ Q.supp,
        ∑ m ∈ minkowskiSum P.supp Q.supp,
          (if a + b = m then ((P.coeff a * Q.coeff b : Nat) : S) * m.eval x else 0) := by
    calc
      _ = ∑ m ∈ minkowskiSum P.supp Q.supp,
            ∑ a ∈ P.supp, ∑ b ∈ Q.supp,
              (if a + b = m then ((P.coeff a * Q.coeff b : Nat) : S) * m.eval x else 0) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Nat.cast_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> simp
      _ = ∑ a ∈ P.supp, ∑ m ∈ minkowskiSum P.supp Q.supp,
            ∑ b ∈ Q.supp,
              (if a + b = m then ((P.coeff a * Q.coeff b : Nat) : S) * m.eval x else 0) :=
            finset_sum_comm _ _ _
      _ = _ := Finset.sum_congr rfl fun _ _ => finset_sum_comm _ _ _
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have hmem : a + b ∈ minkowskiSum P.supp Q.supp :=
    mem_minkowskiSum.mpr ⟨a, ha, b, hb, rfl⟩
  rw [Finset.sum_ite_eq]
  simp only [hmem, ↓reduceIte, Nat.cast_mul, Monomial.eval_add]
  ring

end MonoFormalPoly

/-- Formal polynomial computed by a `MonoAlgWire` given previously computed gate polynomials. -/
def MonoAlgWire.formalPoly {N : Nat} (polys : List (MonoFormalPoly N)) :
    MonoAlgWire N → MonoFormalPoly N
  | .const c => MonoFormalPoly.constPoly c
  | .var i => MonoFormalPoly.varPoly i
  | .gate idx => polys.getD idx (MonoFormalPoly.zeroPoly N)

/-- Formal polynomial computed by a `MonoAlgGate` given previously computed gate polynomials. -/
def MonoAlgGate.formalPoly {N : Nat} (polys : List (MonoFormalPoly N)) :
    MonoAlgGate N → MonoFormalPoly N
  | .add l r => MonoFormalPoly.addPoly (l.formalPoly polys) (r.formalPoly polys)
  | .mul l r => MonoFormalPoly.mulPoly (l.formalPoly polys) (r.formalPoly polys)

/-- Sequentially compute formal polynomials for a list of `MonoAlgGate`s. -/
def formalPolyMonoGates {N : Nat} (gs : List (MonoAlgGate N))
    (acc : List (MonoFormalPoly N)) : List (MonoFormalPoly N) :=
  gs.foldl (fun polys g => polys ++ [g.formalPoly polys]) acc

private theorem formalPolyMonoGates_nil {N : Nat} (acc : List (MonoFormalPoly N)) :
    formalPolyMonoGates [] acc = acc := rfl

private theorem formalPolyMonoGates_cons {N : Nat}
    (g : MonoAlgGate N) (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) :
    formalPolyMonoGates (g :: gs) acc = formalPolyMonoGates gs (acc ++ [g.formalPoly acc]) := rfl

/-- Formal non-negative polynomial `(supp, coeff)` computed by `C : MonotoneAlgCirc N`. -/
def MonotoneAlgCirc.formalPoly {N : Nat} (C : MonotoneAlgCirc N) : MonoFormalPoly N :=
  C.output.formalPoly (formalPolyMonoGates C.gates [])

/-- Monomial support `{m | coeff_C(m) > 0}` of a monotone algebraic circuit `C`. -/
def monomialSupport {N : Nat} (C : MonotoneAlgCirc N) : Finset (Monomial N) :=
  C.formalPoly.supp

/-- Formal non-negative integer coefficient of monomial `m` in `C : MonotoneAlgCirc N`. -/
def monotoneCoeff {N : Nat} (C : MonotoneAlgCirc N) (m : Monomial N) : Nat :=
  C.formalPoly.coeff m

private theorem getD_valid_poly {N : Nat} (polys : List (MonoFormalPoly N))
    (hpolys : ∀ p ∈ polys, p.Valid) (idx : Nat) :
    (polys.getD idx (MonoFormalPoly.zeroPoly N)).Valid := by
  induction polys generalizing idx with
  | nil => exact MonoFormalPoly.valid_zero N
  | cons p ps ih =>
      cases idx with
      | zero => exact hpolys p List.mem_cons_self
      | succ k => exact ih (fun q hq => hpolys q (List.mem_cons_of_mem p hq)) k

private theorem wire_formalPoly_valid {N : Nat} (polys : List (MonoFormalPoly N))
    (hpolys : ∀ p ∈ polys, p.Valid) (w : MonoAlgWire N) :
    (w.formalPoly polys).Valid := by
  cases w with
  | const c => exact MonoFormalPoly.valid_const c
  | var i => exact MonoFormalPoly.valid_var i
  | gate idx => exact getD_valid_poly polys hpolys idx

private theorem gates_formalPoly_valid {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)),
      (∀ p ∈ acc, p.Valid) →
      ∀ p ∈ formalPolyMonoGates gs acc, p.Valid
  | [], acc, hacc => hacc
  | g :: gs, acc, hacc => by
      have hg : (g.formalPoly acc).Valid := by
        cases g with
        | add l r =>
            exact MonoFormalPoly.valid_add
              (wire_formalPoly_valid acc hacc l) (wire_formalPoly_valid acc hacc r)
        | mul l r =>
            exact MonoFormalPoly.valid_mul
              (wire_formalPoly_valid acc hacc l) (wire_formalPoly_valid acc hacc r)
      rw [formalPolyMonoGates_cons]
      refine gates_formalPoly_valid gs (acc ++ [g.formalPoly acc]) ?_
      intro p hp
      rcases List.mem_append.mp hp with hp_acc | hp_new
      · exact hacc p hp_acc
      · rw [List.mem_singleton.mp hp_new]; exact hg

/-- **Jerrum–Snir Zero-Cancellation Theorem (`mem_monomialSupport_iff_coeff_pos`):**
In any `MonotoneAlgCirc N`, a monomial lies in `monomialSupport C` if and only if
its formal coefficient `monotoneCoeff C m` is strictly positive. -/
theorem mem_monomialSupport_iff_coeff_pos {N : Nat} (C : MonotoneAlgCirc N) (m : Monomial N) :
    m ∈ monomialSupport C ↔ 0 < monotoneCoeff C m := by
  have hacc : ∀ p ∈ ([] : List (MonoFormalPoly N)), p.Valid :=
    fun _ h => False.elim (List.not_mem_nil h)
  have hlist := gates_formalPoly_valid C.gates [] hacc
  exact wire_formalPoly_valid (formalPolyMonoGates C.gates []) hlist C.output m

private theorem wire_formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) (polys : List (MonoFormalPoly N)) (w : MonoAlgWire N) :
    (w.formalPoly polys).eval x = w.eval x (polys.map (fun P => P.eval x)) := by
  cases w with
  | const c => exact MonoFormalPoly.eval_const c x
  | var i => exact MonoFormalPoly.eval_var i x
  | gate idx =>
      simp only [MonoAlgWire.formalPoly, MonoAlgWire.eval]
      induction polys generalizing idx with
      | nil => simp [List.getD, MonoFormalPoly.zeroPoly, MonoFormalPoly.eval]
      | cons P Ps ih =>
          cases idx with
          | zero => simp [List.getD]
          | succ k => simpa [List.getD] using ih k

private theorem gates_formalPoly_eval {N : Nat} {S : Type*} [CommSemiring S]
    (x : Fin N → S) :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)),
      (∀ P ∈ acc, P.Valid) →
      (formalPolyMonoGates gs acc).map (fun P => P.eval x) =
        evalMonoAlgGates x gs (acc.map (fun P => P.eval x))
  | [], _, _ => rfl
  | g :: gs, acc, hacc => by
      have hg_valid : (g.formalPoly acc).Valid := by
        cases g with
        | add l r =>
            exact MonoFormalPoly.valid_add
              (wire_formalPoly_valid acc hacc l) (wire_formalPoly_valid acc hacc r)
        | mul l r =>
            exact MonoFormalPoly.valid_mul
              (wire_formalPoly_valid acc hacc l) (wire_formalPoly_valid acc hacc r)
      have hg_eval : (g.formalPoly acc).eval x = g.eval x (acc.map (fun P => P.eval x)) := by
        cases g with
        | add l r =>
            simp only [MonoAlgGate.formalPoly, MonoAlgGate.eval]
            rw [MonoFormalPoly.eval_add (wire_formalPoly_valid acc hacc l)
              (wire_formalPoly_valid acc hacc r), wire_formalPoly_eval, wire_formalPoly_eval]
        | mul l r =>
            simp only [MonoAlgGate.formalPoly, MonoAlgGate.eval]
            rw [MonoFormalPoly.eval_mul, wire_formalPoly_eval, wire_formalPoly_eval]
      have hacc' : ∀ P ∈ acc ++ [g.formalPoly acc], P.Valid := by
        intro P hP
        rcases List.mem_append.mp hP with h1 | h2
        · exact hacc P h1
        · rw [List.mem_singleton.mp h2]; exact hg_valid
      rw [formalPolyMonoGates_cons, evalMonoAlgGates_cons,
        gates_formalPoly_eval x gs (acc ++ [g.formalPoly acc]) hacc',
        List.map_append, List.map_singleton, hg_eval]

/-- **Formal Monomial Expansion (`evalMonotone_eq_sum_support`):**
In any commutative semiring `S`, evaluating `C : MonotoneAlgCirc N` on `x` equals
the formal sum over `monomialSupport C` weighted by `monotoneCoeff C m`. -/
theorem evalMonotone_eq_sum_support {N : Nat} {S : Type*} [CommSemiring S]
    (C : MonotoneAlgCirc N) (x : Fin N → S) :
    evalMonotone C x = ∑ m ∈ monomialSupport C, (monotoneCoeff C m : S) * m.eval x := by
  have h0 : ∀ P ∈ ([] : List (MonoFormalPoly N)), P.Valid :=
    fun _ h => False.elim (List.not_mem_nil h)
  have hgs := gates_formalPoly_eval x C.gates [] h0
  simp only [List.map_nil] at hgs
  change evalMonotone C x = C.formalPoly.eval x
  unfold MonotoneAlgCirc.formalPoly evalMonotone
  rw [wire_formalPoly_eval, hgs]

/-! ### Kronecker Substitution: Pointwise Evaluation Determines Formal Monomial Support -/

/-- Base-`K` Kronecker encoding of an exponent tuple `Fin N → Nat` as a single `Nat`. -/
def kroneckerCode (K : Nat) : ∀ {N : Nat}, (Fin N → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + K * kroneckerCode K (fun i => f i.succ)

private theorem kroneckerCode_inj {K : Nat} :
    ∀ {N : Nat} {f g : Fin N → Nat},
      (∀ i, f i < K) → (∀ i, g i < K) →
      kroneckerCode K f = kroneckerCode K g → f = g
  | 0, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | N + 1, f, g, hf, hg, heq => by
      dsimp [kroneckerCode] at heq
      have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) (hf 0)
      have hf0 : (f 0 + K * kroneckerCode K (fun i => f i.succ)) % K = f 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
      have hg0 : (g 0 + K * kroneckerCode K (fun i => g i.succ)) % K = g 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hg 0)]
      have h0 : f 0 = g 0 := by rw [← hf0, heq, hg0]
      have hdiv : kroneckerCode K (fun i => f i.succ) =
          kroneckerCode K (fun i => g i.succ) := by
        have : K * kroneckerCode K (fun i => f i.succ) =
            K * kroneckerCode K (fun i => g i.succ) := by omega
        exact Nat.eq_of_mul_eq_mul_left hK this
      have htail := kroneckerCode_inj (fun i => hf i.succ) (fun i => hg i.succ) hdiv
      exact funext (Fin.cases h0 (fun i => congrFun htail i))

private theorem eval_kroneckerPoint (B K : Nat) :
    ∀ {N : Nat} (m : Monomial N),
      m.eval (fun i : Fin N => B ^ (K ^ i.val)) = B ^ kroneckerCode K m.exp
  | 0, _ => by simp [Monomial.eval, kroneckerCode]
  | N + 1, m => by
      unfold Monomial.eval
      rw [Fin.prod_univ_succ]
      simp only [Fin.val_zero, pow_zero, pow_one, Fin.val_succ, pow_succ']
      let m' : Monomial N := ⟨fun i => m.exp i.succ⟩
      have ihm := eval_kroneckerPoint (B ^ K) K m'
      have htail : (∏ i : Fin N, (B ^ (K * K ^ i.val)) ^ m.exp i.succ) =
          m'.eval (fun i : Fin N => (B ^ K) ^ (K ^ i.val)) := by
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [m']
        rw [← pow_mul, ← pow_mul, mul_assoc, pow_mul]
      rw [htail, ihm]
      dsimp [kroneckerCode, m']
      rw [pow_add, pow_mul]

private theorem base_B_digits_unique {B : Nat} :
    ∀ (M : Nat) (a b : Nat → Nat),
      (∀ k < M, a k < B) → (∀ k < M, b k < B) →
      (∑ k ∈ Finset.range M, a k * B ^ k) = (∑ k ∈ Finset.range M, b k * B ^ k) →
      ∀ k < M, a k = b k
  | 0, _, _, _, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | M + 1, a, b, ha, hb, heq, k, hk => by
      have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (ha 0 (Nat.zero_lt_succ M))
      have hsplit : ∀ f : Nat → Nat,
          (∑ j ∈ Finset.range (M + 1), f j * B ^ j) =
            f 0 + B * (∑ j ∈ Finset.range M, f (j + 1) * B ^ j) := by
        intro f
        rw [Finset.sum_range_succ']
        simp only [pow_zero, mul_one, pow_succ']
        rw [add_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsplit a, hsplit b] at heq
      have ha0 : (a 0 + B * ∑ j ∈ Finset.range M, a (j + 1) * B ^ j) % B = a 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ha 0 (Nat.zero_lt_succ M))]
      have hb0 : (b 0 + B * ∑ j ∈ Finset.range M, b (j + 1) * B ^ j) % B = b 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb 0 (Nat.zero_lt_succ M))]
      have h0 : a 0 = b 0 := by rw [← ha0, heq, hb0]
      have hmul : B * (∑ j ∈ Finset.range M, a (j + 1) * B ^ j) =
          B * (∑ j ∈ Finset.range M, b (j + 1) * B ^ j) := by omega
      have hrest := Nat.eq_of_mul_eq_mul_left hB hmul
      cases k with
      | zero => exact h0
      | succ j =>
          exact base_B_digits_unique M (fun t => a (t + 1)) (fun t => b (t + 1))
            (fun t ht => ha (t + 1) (Nat.succ_lt_succ ht))
            (fun t ht => hb (t + 1) (Nat.succ_lt_succ ht))
            hrest j (Nat.lt_of_succ_lt_succ hk)

/-- **Kronecker Coefficient Uniqueness over `Nat`:**
Two valid `MonoFormalPoly N` polynomials that evaluate identically at every
`x : Fin N → Nat` have identical formal coefficients at every monomial `m`
and identical monomial supports. -/
theorem formalPoly_ext_of_eval_nat {N : Nat} {P Q : MonoFormalPoly N}
    (hP : P.Valid) (hQ : Q.Valid)
    (heval : ∀ x : Fin N → Nat, P.eval x = Q.eval x) :
    (∀ m : Monomial N, P.coeff m = Q.coeff m) ∧ P.supp = Q.supp := by
  let U : Finset (Monomial N) := P.supp ∪ Q.supp
  let K : Nat := U.sup Monomial.degree + 1
  let B : Nat := (∑ m ∈ U, P.coeff m) + (∑ m ∈ U, Q.coeff m) + 1
  let M : Nat := U.sup (fun m => kroneckerCode K m.exp) + 1
  have hK_bound : ∀ m ∈ U, ∀ i : Fin N, m.exp i < K := by
    intro m hm i
    have hdeg : m.degree ≤ U.sup Monomial.degree := Finset.le_sup hm
    exact Nat.lt_succ_of_le (Nat.le_trans (m.exp_le_degree i) hdeg)
  have hM_bound : ∀ m ∈ U, kroneckerCode K m.exp < M := fun m hm =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun m : Monomial N => kroneckerCode K m.exp) hm)
  let dig (c : Monomial N → Nat) (k : Nat) : Nat :=
    ∑ m ∈ U, if kroneckerCode K m.exp = k then c m else 0
  have hdig_lt_P : ∀ k < M, dig P.coeff k < B := by
    intro k _
    have hle : dig P.coeff k ≤ ∑ m ∈ U, P.coeff m :=
      Finset.sum_le_sum fun m _ => by split_ifs <;> omega
    omega
  have hdig_lt_Q : ∀ k < M, dig Q.coeff k < B := by
    intro k _
    have hle : dig Q.coeff k ≤ ∑ m ∈ U, Q.coeff m :=
      Finset.sum_le_sum fun m _ => by split_ifs <;> omega
    omega
  let x₀ : Fin N → Nat := fun i => B ^ (K ^ i.val)
  have hsum_eq : ∀ (R : MonoFormalPoly N), R.Valid → R.supp ⊆ U →
      R.eval x₀ = ∑ k ∈ Finset.range M, dig R.coeff k * B ^ k := by
    intro R hR hsub
    have hexpand : R.eval x₀ = ∑ m ∈ U, R.coeff m * B ^ kroneckerCode K m.exp := by
      unfold MonoFormalPoly.eval
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m _ => ?_
        simp [x₀, eval_kroneckerPoint]
      · intro m _ hmR
        have h0 : R.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hR m).mpr hmR)
        simp [h0]
    rw [hexpand]
    calc
      (∑ m ∈ U, R.coeff m * B ^ kroneckerCode K m.exp) =
          ∑ m ∈ U, ∑ k ∈ Finset.range M,
            (if kroneckerCode K m.exp = k then R.coeff m else 0) * B ^ k := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hkM : kroneckerCode K m.exp ∈ Finset.range M :=
              Finset.mem_range.mpr (hM_bound m hm)
            simp_rw [ite_mul, zero_mul, Finset.sum_ite_eq]
            simp [hkM]
      _ = ∑ k ∈ Finset.range M,
            ∑ m ∈ U, (if kroneckerCode K m.exp = k then R.coeff m else 0) * B ^ k :=
            finset_sum_comm _ _ _
      _ = ∑ k ∈ Finset.range M, dig R.coeff k * B ^ k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
  have hPQ : (∑ k ∈ Finset.range M, dig P.coeff k * B ^ k) =
      (∑ k ∈ Finset.range M, dig Q.coeff k * B ^ k) := by
    rw [← hsum_eq P hP Finset.subset_union_left,
      ← hsum_eq Q hQ Finset.subset_union_right, heval x₀]
  have hdigits := base_B_digits_unique M (dig P.coeff) (dig Q.coeff) hdig_lt_P hdig_lt_Q hPQ
  have hcoeff : ∀ m : Monomial N, P.coeff m = Q.coeff m := by
    intro m
    by_cases hmU : m ∈ U
    · have hkM : kroneckerCode K m.exp < M := hM_bound m hmU
      have hsingle : ∀ c : Monomial N → Nat, dig c (kroneckerCode K m.exp) = c m := by
        intro c
        dsimp [dig]
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' hm' hne
          have hne_code : kroneckerCode K m'.exp ≠ kroneckerCode K m.exp := by
            intro hcode
            have hexp := kroneckerCode_inj (hK_bound m' hm') (hK_bound m hmU) hcode
            exact hne (Monomial.ext hexp)
          simp [hne_code]
        · intro hm_not; exact False.elim (hm_not hmU)
      have := hdigits (kroneckerCode K m.exp) hkM
      rwa [hsingle P.coeff, hsingle Q.coeff] at this
    · have hmP : m ∉ P.supp := fun h => hmU (Finset.mem_union_left _ h)
      have hmQ : m ∉ Q.supp := fun h => hmU (Finset.mem_union_right _ h)
      have h0P : P.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hP m).mpr hmP)
      have h0Q : Q.coeff m = 0 := Nat.eq_zero_of_not_pos (mt (hQ m).mpr hmQ)
      rw [h0P, h0Q]
  refine ⟨hcoeff, ?_⟩
  ext m
  rw [hP m, hQ m, hcoeff m]

/-- **Circuit-to-Target Support Equality from Pointwise `Nat` Evaluation:**
If `C : MonotoneAlgCirc N` agrees on all `Nat` inputs with a valid `MonoFormalPoly N` `P`,
then `monotoneCoeff C = P.coeff` and `monomialSupport C = P.supp`. -/
theorem monomialSupport_eq_of_eval_nat {N : Nat} (C : MonotoneAlgCirc N)
    (P : MonoFormalPoly N) (hP : P.Valid)
    (heval : ∀ x : Fin N → Nat, evalMonotone C x = P.eval x) :
    (∀ m : Monomial N, monotoneCoeff C m = P.coeff m) ∧ monomialSupport C = P.supp := by
  have hC : C.formalPoly.Valid := fun m => mem_monomialSupport_iff_coeff_pos C m
  refine formalPoly_ext_of_eval_nat hC hP fun x => ?_
  calc
    C.formalPoly.eval x = evalMonotone C x := (evalMonotone_eq_sum_support C x).symm
    _ = P.eval x := heval x

/-- **Circuit-to-Target Support Equality from Pointwise `Int` Evaluation:**
If `C : MonotoneAlgCirc N` agrees on all `Int` inputs with a valid `MonoFormalPoly N` `P`,
then `monotoneCoeff C = P.coeff` and `monomialSupport C = P.supp`. -/
theorem monomialSupport_eq_of_eval_int {N : Nat} (C : MonotoneAlgCirc N)
    (P : MonoFormalPoly N) (hP : P.Valid)
    (heval : ∀ x : Fin N → Int, evalMonotone C x = P.eval x) :
    (∀ m : Monomial N, monotoneCoeff C m = P.coeff m) ∧ monomialSupport C = P.supp := by
  refine monomialSupport_eq_of_eval_nat C P hP fun x => ?_
  have hint := heval (fun i => (x i : Int))
  have hcastC : evalMonotone C (fun i => (x i : Int)) = ((evalMonotone C x : Nat) : Int) := by
    rw [evalMonotone_eq_sum_support, evalMonotone_eq_sum_support, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul]
    congr 1
    exact (Monomial.map_eval (Int.ofNatHom) m x).symm
  have hcastP : P.eval (fun i => (x i : Int)) = ((P.eval x : Nat) : Int) := by
    unfold MonoFormalPoly.eval
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Nat.cast_mul]
    congr 1
    exact (Monomial.map_eval (Int.ofNatHom) m x).symm
  rw [hcastC, hcastP] at hint
  exact Int.ofNat.inj hint

/-! ## Section 4: Balanced Monotone Rectangle Decomposition (Hyafil 1979 / Jerrum–Snir 1982) -/

/-- Degree-`q` homogeneous slice `{m ∈ S | m.degree = q}` of a monomial `Finset`. -/
def homogSlice {N : Nat} (S : Finset (Monomial N)) (q : Nat) : Finset (Monomial N) :=
  S.filter (fun m => m.degree = q)

/-- Membership in `homogSlice S q`. -/
@[simp]
theorem mem_homogSlice {N : Nat} {S : Finset (Monomial N)} {q : Nat} {m : Monomial N} :
    m ∈ homogSlice S q ↔ m ∈ S ∧ m.degree = q :=
  Finset.mem_filter

/-- If every monomial in `S` already has degree `d`, then `homogSlice S d = S`. -/
theorem homogSlice_eq_self_of_homog {N : Nat} {S : Finset (Monomial N)} {d : Nat}
    (hdeg : ∀ m ∈ S, m.degree = d) : homogSlice S d = S :=
  Finset.filter_true_of_mem hdeg

private theorem homogSlice_union {N : Nat} (A B : Finset (Monomial N)) (q : Nat) :
    homogSlice (A ∪ B) q = homogSlice A q ∪ homogSlice B q :=
  Finset.filter_union _ _ _

private theorem homogSlice_minkowskiSum {N : Nat} (A B : Finset (Monomial N)) (q : Nat) :
    homogSlice (minkowskiSum A B) q =
      (Finset.range (q + 1)).biUnion (fun a => minkowskiSum (homogSlice A a) (homogSlice B (q - a))) := by
  ext m
  simp only [mem_homogSlice, mem_minkowskiSum, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨⟨m₁, hm₁, m₂, hm₂, rfl⟩, hdeg⟩
    rw [Monomial.degree_add] at hdeg
    exact ⟨m₁.degree, by omega, m₁, ⟨hm₁, rfl⟩, m₂, ⟨hm₂, by omega⟩, rfl⟩
  · rintro ⟨a, ha, m₁, ⟨hm₁, hdeg₁⟩, m₂, ⟨hm₂, hdeg₂⟩, rfl⟩
    exact ⟨⟨m₁, hm₁, m₂, hm₂, rfl⟩, by rw [Monomial.degree_add, hdeg₁, hdeg₂]; omega⟩

/-- Balanced combinatorial product rectangle `(A, B)` of target degree `d`:
both `A` and `B` are nonempty, every `a ∈ A` has degree `k` with
`⌈d / 3⌉ ≤ k ≤ ⌊2d / 3⌋` (`(d + 2) / 3 ≤ k ≤ (2 * d) / 3`), and every `b ∈ B`
has complementary degree `d - k`. -/
def IsBalancedRect {N : Nat} (d : Nat) (R : Finset (Monomial N) × Finset (Monomial N)) : Prop :=
  R.1.Nonempty ∧ R.2.Nonempty ∧
    ∃ k : Nat, (d + 2) / 3 ≤ k ∧ k ≤ (2 * d) / 3 ∧
      (∀ a ∈ R.1, a.degree = k) ∧ (∀ b ∈ R.2, b.degree = d - k)

/-- Union of Minkowski sums across a list of rectangles `(A_i, B_i)`. -/
def rectListCover {N : Nat} (rects : List (Finset (Monomial N) × Finset (Monomial N))) :
    Finset (Monomial N) :=
  rects.foldr (fun R acc => minkowskiSum R.1 R.2 ∪ acc) ∅

private theorem rectListCover_nil {N : Nat} :
    rectListCover ([] : List (Finset (Monomial N) × Finset (Monomial N))) = ∅ := rfl

private theorem rectListCover_cons {N : Nat}
    (R : Finset (Monomial N) × Finset (Monomial N))
    (rs : List (Finset (Monomial N) × Finset (Monomial N))) :
    rectListCover (R :: rs) = minkowskiSum R.1 R.2 ∪ rectListCover rs := rfl

/-- Membership in `rectListCover rects`. -/
theorem mem_rectListCover {N : Nat}
    {rects : List (Finset (Monomial N) × Finset (Monomial N))} {m : Monomial N} :
    m ∈ rectListCover rects ↔ ∃ R ∈ rects, m ∈ minkowskiSum R.1 R.2 := by
  induction rects with
  | nil => simp [rectListCover_nil]
  | cons R rs ih =>
      rw [rectListCover_cons, Finset.mem_union, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (hm | ⟨R', hR', hm⟩)
        · exact ⟨R, Or.inl rfl, hm⟩
        · exact ⟨R', Or.inr hR', hm⟩
      · rintro ⟨R', rfl | hR', hm⟩
        · exact Or.inl hm
        · exact Or.inr ⟨R', hR', hm⟩

/-- Subadditivity of cardinality across `rectListCover`. -/
theorem card_rectListCover_le_sum {N : Nat}
    (rects : List (Finset (Monomial N) × Finset (Monomial N))) :
    (rectListCover rects).card ≤ (rects.map (fun R => (minkowskiSum R.1 R.2).card)).sum := by
  induction rects with
  | nil => simp [rectListCover_nil]
  | cons R rs ih =>
      rw [rectListCover_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left ih _)

private theorem balanced_interval_props {d : Nat} (hd : 2 ≤ d) :
    1 ≤ (d + 2) / 3 ∧ (d + 2) / 3 ≤ (2 * d) / 3 ∧ (2 * d) / 3 < d ∧
      (d + 2) / 3 + (2 * d) / 3 = d := by
  omega

private theorem split_heavy_sum {d q a b : Nat}
    (_hd : 2 ≤ d) (hq_hi : (2 * d) / 3 < q) (hab : a + b = q)
    (_ha_le : a ≤ (2 * d) / 3) (_hb_le : b ≤ (2 * d) / 3) :
    (d + 2) / 3 ≤ a ∨ (d + 2) / 3 ≤ b := by
  omega

-- Fixed index set of candidate left-factors: `(gateIdx, side, deg)` where
-- `gateIdx < S`, `side ∈ {false, true}` selects left/right child of a `.mul` gate,
-- and `deg ∈ [lo, hi]`.
private def leftFactorOf {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (idx : Nat) (side : Bool) (k : Nat) :
    Finset (Monomial N) :=
  match gs[idx]? with
  | some (.mul l r) =>
      let w := if side = false then l else r
      homogSlice (w.formalPoly polys).supp k
  | _ => ∅

private theorem leftFactorOf_deg {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (idx : Nat) (side : Bool) (k : Nat) :
    ∀ m ∈ leftFactorOf gs polys idx side k, m.degree = k := by
  intro m hm
  unfold leftFactorOf at hm
  cases h : gs[idx]? with
  | none => rw [h] at hm; exact False.elim (Finset.notMem_empty m hm)
  | some g =>
      rw [h] at hm
      cases g with
      | add _ _ => exact False.elim (Finset.notMem_empty m hm)
      | mul l r =>
          dsimp only at hm
          exact (mem_homogSlice.mp hm).2

private def anchorList (S lo hi : Nat) : List (Nat × Bool × Nat) :=
  (List.range S).flatMap fun idx =>
    [false, true].flatMap fun side =>
      (List.range (hi + 1 - lo)).map fun off => (idx, side, lo + off)

private theorem anchorList_length (S lo hi : Nat) :
    (anchorList S lo hi).length = 2 * S * (hi + 1 - lo) := by
  unfold anchorList
  have hinner : ∀ idx : Nat,
      ([false, true].flatMap fun side =>
        (List.range (hi + 1 - lo)).map fun off => (idx, side, lo + off)).length =
        2 * (hi + 1 - lo) := by
    intro idx
    simp
    ring
  rw [List.length_flatMap]
  simp only [hinner, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

private theorem mem_anchorList_iff {S lo hi idx : Nat} {side : Bool} {k : Nat} :
    (idx, side, k) ∈ anchorList S lo hi ↔ idx < S ∧ lo ≤ k ∧ k ≤ hi := by
  unfold anchorList
  simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map]
  constructor
  · rintro ⟨idx', hidx', side', _, off, hoff, heq⟩
    injection heq with h1 h23
    injection h23 with _ h3
    subst h1; subst h3
    exact ⟨hidx', by omega, by omega⟩
  · rintro ⟨hidx, hlo, hhi⟩
    refine ⟨idx, hidx, side, ?_, k - lo, by omega, ?_⟩
    · cases side <;> simp
    · simp [Nat.add_sub_of_le hlo]

private def foldAnchor {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (L : List (Nat × Bool × Nat))
    (comp : Nat × Bool × Nat → Finset (Monomial N)) : Finset (Monomial N) :=
  L.foldr (fun t acc => minkowskiSum (leftFactorOf gs polys t.1 t.2.1 t.2.2) (comp t) ∪ acc) ∅

private theorem foldAnchor_nil {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N))
    (comp : Nat × Bool × Nat → Finset (Monomial N)) :
    foldAnchor gs polys [] comp = ∅ := rfl

private theorem foldAnchor_cons {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (t : Nat × Bool × Nat) (ts : List (Nat × Bool × Nat))
    (comp : Nat × Bool × Nat → Finset (Monomial N)) :
    foldAnchor gs polys (t :: ts) comp =
      minkowskiSum (leftFactorOf gs polys t.1 t.2.1 t.2.2) (comp t) ∪
        foldAnchor gs polys ts comp := rfl

-- Statement that `X` admits complementary sets indexed over `anchorList S lo hi`.
private def AdmitsAnchorDecomp {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (S lo hi q : Nat) (X : Finset (Monomial N)) : Prop :=
  ∃ comp : Nat × Bool × Nat → Finset (Monomial N),
    (∀ t ∈ anchorList S lo hi, ∀ b ∈ comp t, b.degree = q - t.2.2) ∧
    X = foldAnchor gs polys (anchorList S lo hi) comp

private theorem foldAnchor_empty {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (L : List (Nat × Bool × Nat)) :
    foldAnchor gs polys L (fun _ => ∅) = ∅ := by
  induction L with
  | nil => rfl
  | cons t ts ih => rw [foldAnchor_cons, ih]; simp

private theorem foldAnchor_union {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (L : List (Nat × Bool × Nat))
    (c₁ c₂ : Nat × Bool × Nat → Finset (Monomial N)) :
    foldAnchor gs polys L (fun t => c₁ t ∪ c₂ t) =
      foldAnchor gs polys L c₁ ∪ foldAnchor gs polys L c₂ := by
  induction L with
  | nil => simp [foldAnchor_nil]
  | cons t ts ih =>
      rw [foldAnchor_cons, foldAnchor_cons, foldAnchor_cons, minkowskiSum_union_right, ih]
      ext m
      simp only [Finset.mem_union]
      constructor
      · rintro ((h1 | h2) | (h3 | h4))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl (Or.inr h3)
        · exact Or.inr (Or.inr h4)
      · rintro ((h1 | h3) | (h2 | h4))
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h3)
        · exact Or.inl (Or.inr h2)
        · exact Or.inr (Or.inr h4)

private theorem foldAnchor_mul_right {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (L : List (Nat × Bool × Nat))
    (c : Nat × Bool × Nat → Finset (Monomial N)) (E : Finset (Monomial N)) :
    foldAnchor gs polys L (fun t => minkowskiSum (c t) E) =
      minkowskiSum (foldAnchor gs polys L c) E := by
  induction L with
  | nil => simp [foldAnchor_nil]
  | cons t ts ih =>
      rw [foldAnchor_cons, foldAnchor_cons, ih, minkowskiSum_union_left, ← minkowskiSum_assoc]

private theorem mem_foldAnchor {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (L : List (Nat × Bool × Nat))
    (c : Nat × Bool × Nat → Finset (Monomial N)) (m : Monomial N) :
    m ∈ foldAnchor gs polys L c ↔
      ∃ t ∈ L, m ∈ minkowskiSum (leftFactorOf gs polys t.1 t.2.1 t.2.2) (c t) := by
  induction L with
  | nil => simp [foldAnchor_nil]
  | cons t ts ih =>
      rw [foldAnchor_cons, Finset.mem_union, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h | ⟨t', ht', h⟩)
        · exact ⟨t, Or.inl rfl, h⟩
        · exact ⟨t', Or.inr ht', h⟩
      · rintro ⟨t', rfl | ht', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨t', ht', h⟩

private theorem admitsAnchor_empty {N : Nat} (gs : List (MonoAlgGate N))
    (polys : List (MonoFormalPoly N)) (S lo hi q : Nat) :
    AdmitsAnchorDecomp gs polys S lo hi q ∅ :=
  ⟨fun _ => ∅, fun _ _ _ hb => False.elim (Finset.notMem_empty _ hb),
    (foldAnchor_empty gs polys _).symm⟩

private theorem admitsAnchor_union {N : Nat} {gs : List (MonoAlgGate N)}
    {polys : List (MonoFormalPoly N)} {S lo hi q : Nat} {X Y : Finset (Monomial N)}
    (hX : AdmitsAnchorDecomp gs polys S lo hi q X)
    (hY : AdmitsAnchorDecomp gs polys S lo hi q Y) :
    AdmitsAnchorDecomp gs polys S lo hi q (X ∪ Y) := by
  obtain ⟨cX, hdegX, heqX⟩ := hX
  obtain ⟨cY, hdegY, heqY⟩ := hY
  refine ⟨fun t => cX t ∪ cY t, ?_, ?_⟩
  · intro t ht b hb
    rcases Finset.mem_union.mp hb with hbX | hbY
    · exact hdegX t ht b hbX
    · exact hdegY t ht b hbY
  · rw [foldAnchor_union, ← heqX, ← heqY]

private theorem admitsAnchor_mul_right {N : Nat} {gs : List (MonoAlgGate N)}
    {polys : List (MonoFormalPoly N)} {S lo hi a b : Nat}
    {X E : Finset (Monomial N)}
    (hhi : hi ≤ a)
    (hX : AdmitsAnchorDecomp gs polys S lo hi a X)
    (hE : ∀ e ∈ E, e.degree = b) :
    AdmitsAnchorDecomp gs polys S lo hi (a + b) (minkowskiSum X E) := by
  obtain ⟨cX, hdegX, heqX⟩ := hX
  refine ⟨fun t => minkowskiSum (cX t) E, ?_, ?_⟩
  · intro t ht m hm
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := mem_minkowskiSum.mp hm
    have ht_le : t.2.2 ≤ hi := (mem_anchorList_iff.mp ht).2.2
    have h₁ := hdegX t ht m₁ hm₁
    have h₂ := hE m₂ hm₂
    rw [Monomial.degree_add, h₁, h₂]
    omega
  · rw [foldAnchor_mul_right, ← heqX]

private theorem admitsAnchor_single {N : Nat} {gs : List (MonoAlgGate N)}
    {polys : List (MonoFormalPoly N)} (S lo hi : Nat) {idx a b : Nat} {side : Bool}
    {E : Finset (Monomial N)}
    (hidx : idx < S) (hlo : lo ≤ a) (hhi : a ≤ hi)
    (hE : ∀ e ∈ E, e.degree = b) :
    AdmitsAnchorDecomp gs polys S lo hi (a + b)
      (minkowskiSum (leftFactorOf gs polys idx side a) E) := by
  let t₀ : Nat × Bool × Nat := (idx, side, a)
  have ht₀ : t₀ ∈ anchorList S lo hi := mem_anchorList_iff.mpr ⟨hidx, hlo, hhi⟩
  refine ⟨fun t => if t = t₀ then E else ∅, ?_, ?_⟩
  · intro t _ m hm
    by_cases ht : t = t₀
    · subst ht
      simp only [↓reduceIte] at hm
      have := hE m hm
      dsimp [t₀]
      omega
    · simp only [ht, ↓reduceIte] at hm
      exact False.elim (Finset.notMem_empty _ hm)
  · ext m
    rw [mem_foldAnchor]
    constructor
    · intro hm
      exact ⟨t₀, ht₀, by simpa [t₀] using hm⟩
    · rintro ⟨t, _, hm⟩
      by_cases ht : t = t₀
      · subst ht; simpa [t₀] using hm
      · simp [ht] at hm

private theorem formalPolyMonoGates_length {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)),
      (formalPolyMonoGates gs acc).length = acc.length + gs.length
  | [], acc => by simp [formalPolyMonoGates_nil]
  | g :: gs, acc => by
      rw [formalPolyMonoGates_cons, formalPolyMonoGates_length gs (acc ++ [g.formalPoly acc])]
      simp; omega

private theorem formalPolyMonoGates_prefix_getD {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) (idx : Nat),
      idx < acc.length →
      (formalPolyMonoGates gs acc).getD idx (MonoFormalPoly.zeroPoly N) =
        acc.getD idx (MonoFormalPoly.zeroPoly N)
  | [], _, _, _ => rfl
  | g :: gs, acc, idx, hidx => by
      have hidx' : idx < (acc ++ [g.formalPoly acc]).length := by simp; omega
      rw [formalPolyMonoGates_cons,
        formalPolyMonoGates_prefix_getD gs (acc ++ [g.formalPoly acc]) idx hidx',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hidx]

private theorem formalPolyMonoGates_step_at {N : Nat} :
    ∀ (gs : List (MonoAlgGate N)) (acc : List (MonoFormalPoly N)) (i : Nat)
      (hi : i < gs.length),
      (formalPolyMonoGates gs acc).getD (acc.length + i) (MonoFormalPoly.zeroPoly N) =
        gs[i].formalPoly (formalPolyMonoGates (gs.take i) acc)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, acc, 0, _ => by
      have hlt : acc.length < (acc ++ [g.formalPoly acc]).length := by simp
      rw [formalPolyMonoGates_cons, Nat.add_zero, List.take_zero, formalPolyMonoGates_nil,
        formalPolyMonoGates_prefix_getD gs (acc ++ [g.formalPoly acc]) acc.length hlt]
      simp [List.getD_eq_getElem?_getD]
  | g :: gs, acc, i + 1, hi => by
      have hlen : acc.length + (i + 1) = (acc ++ [g.formalPoly acc]).length + i := by simp; omega
      rw [formalPolyMonoGates_cons, List.take_succ_cons, formalPolyMonoGates_cons,
        List.getElem_cons_succ, hlen]
      exact formalPolyMonoGates_step_at gs (acc ++ [g.formalPoly acc]) i (Nat.lt_of_succ_lt_succ hi)

private theorem wire_formalPoly_congr_valid {N : Nat}
    {polys₁ polys₂ : List (MonoFormalPoly N)} {bound : Nat} {w : MonoAlgWire N}
    (hw : w.valid bound = true)
    (heq : ∀ idx < bound,
      polys₁.getD idx (MonoFormalPoly.zeroPoly N) = polys₂.getD idx (MonoFormalPoly.zeroPoly N)) :
    w.formalPoly polys₁ = w.formalPoly polys₂ := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      have hlt : idx < bound := of_decide_eq_true hw
      exact heq idx hlt

private theorem wire_admitsAnchor_of_lt {N : Nat} (C : MonotoneAlgCirc N)
    {lo hi d bound : Nat} (hd : 2 ≤ d)
    (_hlo_eq : lo = (d + 2) / 3) (hhi_eq : hi = (2 * d) / 3)
    (hgate_ih : ∀ idx < bound, ∀ q, hi < q → q ≤ d →
      AdmitsAnchorDecomp C.gates (formalPolyMonoGates C.gates []) C.size lo hi q
        (homogSlice ((formalPolyMonoGates C.gates []).getD idx (MonoFormalPoly.zeroPoly N)).supp q))
    {w : MonoAlgWire N} (hw : w.valid bound = true)
    {q : Nat} (hq_hi : hi < q) (hq_le : q ≤ d) :
    AdmitsAnchorDecomp C.gates (formalPolyMonoGates C.gates []) C.size lo hi q
      (homogSlice (w.formalPoly (formalPolyMonoGates C.gates [])).supp q) := by
  have hprops := balanced_interval_props hd
  have hq2 : 2 ≤ q := by omega
  cases w with
  | const c =>
      have hempty : homogSlice (MonoFormalPoly.constPoly (N := N) c).supp q = ∅ := by
        ext m
        constructor
        · intro hm
          obtain ⟨hm_supp, hm_deg⟩ := mem_homogSlice.mp hm
          unfold MonoFormalPoly.constPoly at hm_supp
          dsimp only at hm_supp
          by_cases hc : c = 0
          · simp [hc] at hm_supp
          · simp [hc] at hm_supp
            subst hm_supp
            simp at hm_deg
            omega
        · intro hm; exact False.elim (Finset.notMem_empty m hm)
      rw [MonoAlgWire.formalPoly, hempty]
      exact admitsAnchor_empty _ _ _ _ _ _
  | var i =>
      have hempty : homogSlice (MonoFormalPoly.varPoly i).supp q = ∅ := by
        ext m
        constructor
        · intro hm
          obtain ⟨hm_supp, hm_deg⟩ := mem_homogSlice.mp hm
          simp only [MonoFormalPoly.varPoly, Finset.mem_singleton] at hm_supp
          subst hm_supp
          simp at hm_deg
          omega
        · intro hm; exact False.elim (Finset.notMem_empty m hm)
      rw [MonoAlgWire.formalPoly, hempty]
      exact admitsAnchor_empty _ _ _ _ _ _
  | gate idx =>
      exact hgate_ih idx (of_decide_eq_true hw) q hq_hi hq_le

private theorem circuit_gates_admitAnchor {N : Nat} (C : MonotoneAlgCirc N)
    (hWF : C.WellFormed) {d : Nat} (hd : 2 ≤ d) :
    let lo := (d + 2) / 3
    let hi := (2 * d) / 3
    let polys := formalPolyMonoGates C.gates []
    ∀ idx < C.gates.length, ∀ q, hi < q → q ≤ d →
      AdmitsAnchorDecomp C.gates polys C.size lo hi q
        (homogSlice (polys.getD idx (MonoFormalPoly.zeroPoly N)).supp q) := by
  intro lo hi polys idx
  induction idx using Nat.strongRecOn with
  | ind idx ih =>
      intro hidx q hq_hi hq_le
      have hstep := formalPolyMonoGates_step_at C.gates [] idx hidx
      simp only [List.length_nil, Nat.zero_add] at hstep
      have hvalid_g : C.gates[idx].valid idx = true := hWF.2 idx hidx
      have htake_eq : ∀ j < idx,
          (formalPolyMonoGates (C.gates.take idx) []).getD j (MonoFormalPoly.zeroPoly N) =
            polys.getD j (MonoFormalPoly.zeroPoly N) := by
        intro j hj
        have hlen : (formalPolyMonoGates (C.gates.take idx) []).length = idx := by
          rw [formalPolyMonoGates_length, List.length_nil, Nat.zero_add,
            List.length_take_of_le (Nat.le_of_lt hidx)]
        have hj' : j < (formalPolyMonoGates (C.gates.take idx) []).length := by omega
        have hsplit : C.gates = C.gates.take idx ++ C.gates.drop idx :=
          (List.take_append_drop idx C.gates).symm
        dsimp only [polys]
        conv_rhs => rw [hsplit]
        have hfold : formalPolyMonoGates (C.gates.take idx ++ C.gates.drop idx) [] =
            formalPolyMonoGates (C.gates.drop idx) (formalPolyMonoGates (C.gates.take idx) []) := by
          unfold formalPolyMonoGates
          rw [List.foldl_append]
        rw [hfold]
        exact (formalPolyMonoGates_prefix_getD (C.gates.drop idx)
          (formalPolyMonoGates (C.gates.take idx) []) j hj').symm
      rw [hstep]
      cases hg_eq : C.gates[idx] with
      | add l r =>
          rw [hg_eq] at hvalid_g
          simp only [MonoAlgGate.valid, Bool.and_eq_true] at hvalid_g
          have hl_eq := wire_formalPoly_congr_valid hvalid_g.1 htake_eq
          have hr_eq := wire_formalPoly_congr_valid hvalid_g.2 htake_eq
          simp only [MonoAlgGate.formalPoly, hl_eq, hr_eq, MonoFormalPoly.addPoly, homogSlice_union]
          have ihl := wire_admitsAnchor_of_lt C hd rfl rfl (fun j hj => ih j hj (Nat.lt_trans hj hidx))
            hvalid_g.1 hq_hi hq_le
          have ihr := wire_admitsAnchor_of_lt C hd rfl rfl (fun j hj => ih j hj (Nat.lt_trans hj hidx))
            hvalid_g.2 hq_hi hq_le
          exact admitsAnchor_union ihl ihr
      | mul l r =>
          rw [hg_eq] at hvalid_g
          simp only [MonoAlgGate.valid, Bool.and_eq_true] at hvalid_g
          have hl_eq := wire_formalPoly_congr_valid hvalid_g.1 htake_eq
          have hr_eq := wire_formalPoly_congr_valid hvalid_g.2 htake_eq
          simp only [MonoAlgGate.formalPoly, hl_eq, hr_eq, MonoFormalPoly.mulPoly,
            homogSlice_minkowskiSum]
          have hterm : ∀ a < q + 1,
              AdmitsAnchorDecomp C.gates polys C.size lo hi q
                (minkowskiSum (homogSlice (l.formalPoly polys).supp a)
                  (homogSlice (r.formalPoly polys).supp (q - a))) := by
            intro a ha_lt
            have ha_q : a + (q - a) = q := by omega
            by_cases ha_hi : hi < a
            · have iha := wire_admitsAnchor_of_lt C hd rfl rfl
                (fun j hj => ih j hj (Nat.lt_trans hj hidx))
                hvalid_g.1 ha_hi (by omega)
              have hdeg_b : ∀ e ∈ homogSlice (r.formalPoly polys).supp (q - a),
                  e.degree = q - a := fun _ he => (mem_homogSlice.mp he).2
              have hmul := admitsAnchor_mul_right (Nat.le_of_lt ha_hi) iha hdeg_b
              rwa [ha_q] at hmul
            · by_cases hb_hi : hi < q - a
              · have ihb := wire_admitsAnchor_of_lt C hd rfl rfl
                  (fun j hj => ih j hj (Nat.lt_trans hj hidx))
                  hvalid_g.2 hb_hi (by omega)
                have hdeg_a : ∀ e ∈ homogSlice (l.formalPoly polys).supp a,
                    e.degree = a := fun _ he => (mem_homogSlice.mp he).2
                have hcomm := admitsAnchor_mul_right (Nat.le_of_lt hb_hi) ihb hdeg_a
                have hba_q : (q - a) + a = q := by omega
                rw [hba_q] at hcomm
                rwa [minkowskiSum_comm]
              · have ha_le : a ≤ hi := Nat.le_of_not_gt ha_hi
                have hb_le : q - a ≤ hi := Nat.le_of_not_gt hb_hi
                have hidx_size : idx < C.size := hidx
                rcases split_heavy_sum hd hq_hi ha_q ha_le hb_le with ha_lo | hb_lo
                · have hleft : leftFactorOf C.gates polys idx false a =
                      homogSlice (l.formalPoly polys).supp a := by
                    simp [leftFactorOf, List.getElem?_eq_getElem hidx, hg_eq]
                  have hdeg_b : ∀ e ∈ homogSlice (r.formalPoly polys).supp (q - a),
                      e.degree = q - a := fun _ he => (mem_homogSlice.mp he).2
                  rw [← hleft]
                  have hs := admitsAnchor_single C.size lo hi hidx_size ha_lo ha_le hdeg_b
                    (gs := C.gates) (polys := polys) (side := false)
                  rwa [ha_q] at hs
                · have hright : leftFactorOf C.gates polys idx true (q - a) =
                      homogSlice (r.formalPoly polys).supp (q - a) := by
                    simp [leftFactorOf, List.getElem?_eq_getElem hidx, hg_eq]
                  have hdeg_a : ∀ e ∈ homogSlice (l.formalPoly polys).supp a,
                      e.degree = a := fun _ he => (mem_homogSlice.mp he).2
                  rw [minkowskiSum_comm, ← hright]
                  have hs := admitsAnchor_single C.size lo hi hidx_size hb_lo hb_le hdeg_a
                    (gs := C.gates) (polys := polys) (side := true)
                  have hba_q : (q - a) + a = q := by omega
                  rwa [hba_q] at hs
          suffices ∀ m ≤ q + 1,
              AdmitsAnchorDecomp C.gates polys C.size lo hi q
                ((Finset.range m).biUnion fun a =>
                  minkowskiSum (homogSlice (l.formalPoly polys).supp a)
                    (homogSlice (r.formalPoly polys).supp (q - a))) from
            this (q + 1) (Nat.le_refl _)
          intro m hm
          induction m with
          | zero =>
              simp only [Finset.range_zero, Finset.biUnion_empty]
              exact admitsAnchor_empty _ _ _ _ _ _
          | succ m ihm =>
              rw [Finset.range_add_one, Finset.biUnion_insert]
              exact admitsAnchor_union (hterm m (Nat.lt_of_succ_le hm))
                (ihm (Nat.le_of_succ_le hm))

/-- **Theorem 1 (Hyafil 1979 / Jerrum–Snir 1982 Balanced Monotone Rectangle Decomposition):**
For every well-formed `MonotoneAlgCirc N` `C` of size `S = C.size` and every target
degree `d ≥ 2`, the degree-`d` homogeneous slice of `monomialSupport C` decomposes
as an exact union `rectListCover rects` of at most
`2 * C.size * ((2 * d) / 3 + 1 - (d + 2) / 3) ≤ 2 * C.size * d` nonempty balanced
product rectangles `(A, B)`, each with `A` homogeneous of degree `k ∈ [⌈d/3⌉, ⌊2d/3⌋]`
and `B` homogeneous of degree `d - k`. -/
theorem balanced_monotone_rectangle_decomposition {N : Nat} (C : MonotoneAlgCirc N)
    (hWF : C.WellFormed) {d : Nat} (hd : 2 ≤ d) :
    ∃ rects : List (Finset (Monomial N) × Finset (Monomial N)),
      rects.length ≤ 2 * C.size * d ∧
      (∀ R ∈ rects, IsBalancedRect d R) ∧
      homogSlice (monomialSupport C) d = rectListCover rects := by
  let lo := (d + 2) / 3
  let hi := (2 * d) / 3
  let polys := formalPolyMonoGates C.gates []
  have hprops := balanced_interval_props hd
  have hgates := circuit_gates_admitAnchor C hWF hd
  have hout : AdmitsAnchorDecomp C.gates polys C.size lo hi d
      (homogSlice (monomialSupport C) d) :=
    wire_admitsAnchor_of_lt C hd rfl rfl hgates hWF.1 hprops.2.2.1 (Nat.le_refl d)
  obtain ⟨comp, hcomp_deg, hout_eq⟩ := hout
  let rawRects : List (Finset (Monomial N) × Finset (Monomial N)) :=
    (anchorList C.size lo hi).map fun t => (leftFactorOf C.gates polys t.1 t.2.1 t.2.2, comp t)
  let rects := rawRects.filter fun R => decide (R.1.Nonempty ∧ R.2.Nonempty)
  refine ⟨rects, ?_, ?_, ?_⟩
  · have hlen₁ : rects.length ≤ rawRects.length := List.length_filter_le _ _
    have hlen₂ : rawRects.length = 2 * C.size * (hi + 1 - lo) := by
      simp [rawRects, anchorList_length]
    have hwidth : hi + 1 - lo ≤ d := by omega
    exact Nat.le_trans hlen₁ (hlen₂ ▸ Nat.mul_le_mul_left (2 * C.size) hwidth)
  · intro R hR
    simp only [rects, rawRects, List.mem_filter, List.mem_map, decide_eq_true_eq] at hR
    obtain ⟨⟨t, ht, rfl⟩, hne₁, hne₂⟩ := hR
    obtain ⟨_, hlo, hhi⟩ := mem_anchorList_iff.mp ht
    exact ⟨hne₁, hne₂, t.2.2, hlo, hhi, leftFactorOf_deg _ _ _ _ _, hcomp_deg t ht⟩
  · rw [hout_eq]
    ext m
    rw [mem_foldAnchor, mem_rectListCover]
    constructor
    · rintro ⟨t, ht, hm⟩
      let R := (leftFactorOf C.gates polys t.1 t.2.1 t.2.2, comp t)
      have hne : R.1.Nonempty ∧ R.2.Nonempty :=
        minkowskiSum_nonempty_iff.mp ⟨m, hm⟩
      refine ⟨R, ?_, hm⟩
      simp only [rects, rawRects, List.mem_filter, List.mem_map, decide_eq_true_eq]
      exact ⟨⟨t, ht, rfl⟩, hne⟩
    · rintro ⟨R, hR, hm⟩
      simp only [rects, rawRects, List.mem_filter, List.mem_map] at hR
      obtain ⟨⟨t, ht, rfl⟩, _⟩ := hR
      exact ⟨t, ht, hm⟩

/-- **Weighted Balanced-Rectangle Lower-Bound Combinator:**
If `d ≥ 2`, `homogSlice (monomialSupport C) d = T`, and every balanced rectangle `R`
satisfying `minkowskiSum R.1 R.2 ⊆ T` obeys `w * (minkowskiSum R.1 R.2).card ≤ cap`,
then `w * T.card ≤ (2 * C.size * d) * cap`. -/
theorem monotone_size_lower_bound_of_rect_cap {N : Nat} (C : MonotoneAlgCirc N)
    (hWF : C.WellFormed) {d : Nat} (hd : 2 ≤ d)
    (T : Finset (Monomial N))
    (hT_eq : homogSlice (monomialSupport C) d = T)
    (w cap : Nat)
    (hcap : ∀ R : Finset (Monomial N) × Finset (Monomial N),
      IsBalancedRect d R → minkowskiSum R.1 R.2 ⊆ T →
        w * (minkowskiSum R.1 R.2).card ≤ cap) :
    w * T.card ≤ (2 * C.size * d) * cap := by
  obtain ⟨rects, hlen, hbal, hcover⟩ := balanced_monotone_rectangle_decomposition C hWF hd
  rw [hT_eq] at hcover
  have hsub : ∀ R ∈ rects, minkowskiSum R.1 R.2 ⊆ T := by
    intro R hR m hm
    rw [hcover, mem_rectListCover]
    exact ⟨R, hR, hm⟩
  have hcard : T.card ≤ (rects.map (fun R => (minkowskiSum R.1 R.2).card)).sum := by
    rw [hcover]; exact card_rectListCover_le_sum rects
  have hsum_bound : ∀ L : List (Finset (Monomial N) × Finset (Monomial N)),
      (∀ R ∈ L, w * (minkowskiSum R.1 R.2).card ≤ cap) →
      w * (L.map (fun R => (minkowskiSum R.1 R.2).card)).sum ≤ L.length * cap := by
    intro L
    induction L with
    | nil => simp
    | cons R rs ih =>
        intro hL
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.succ_mul]
        have hhead := hL R List.mem_cons_self
        have htail := ih fun R' hR' => hL R' (List.mem_cons_of_mem R hR')
        omega
  calc
    w * T.card ≤ w * (rects.map (fun R => (minkowskiSum R.1 R.2).card)).sum :=
      Nat.mul_le_mul_left w hcard
    _ ≤ rects.length * cap :=
      hsum_bound rects fun R hR => hcap R (hbal R hR) (hsub R hR)
    _ ≤ (2 * C.size * d) * cap := Nat.mul_le_mul_right cap hlen

/-! ## Section 5: Algebraic Complexity Classes (`mVP`, `VP`, `mVNP`, `VNP`) -/

/-- Polynomial growth bound `∃ c k, ∀ n, f n ≤ c * (n + 1) ^ k`. -/
def IsPolyBounded (f : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, f n ≤ c * (n + 1) ^ k

/-- Formal integer multivariate polynomial family `{F_n}_{n : Nat}` over `numVars n`
variables, represented by its finite nonzero-coefficient support `supp n` and
formal coefficient function `coeff n`. -/
structure PolyFamily where
  -- Number of variables at family index `n`.
  numVars : Nat → Nat
  -- Finite set of monomials with nonzero coefficient at index `n`.
  supp : (n : Nat) → Finset (Monomial (numVars n))
  -- Formal integer coefficient of each monomial at index `n`.
  coeff : (n : Nat) → Monomial (numVars n) → Int
  -- Canonical support invariant `m ∈ supp n ↔ coeff n m ≠ 0`.
  mem_supp_iff : ∀ (n : Nat) (m : Monomial (numVars n)), m ∈ supp n ↔ coeff n m ≠ 0

namespace PolyFamily

/-- Formal degree of `F` at index `n`. -/
def degree (F : PolyFamily) (n : Nat) : Nat :=
  (F.supp n).sup Monomial.degree

/-- Evaluate `F` at index `n` in any commutative ring `R`. -/
def eval (F : PolyFamily) {R : Type*} [CommRing R]
    (n : Nat) (x : Fin (F.numVars n) → R) : R :=
  ∑ m ∈ F.supp n, (F.coeff n m : R) * m.eval x

/-- A polynomial family is *monotone* if all formal coefficients are non-negative. -/
def IsMonotone (F : PolyFamily) : Prop :=
  ∀ (n : Nat) (m : Monomial (F.numVars n)), 0 ≤ F.coeff n m

/-- Convert a monotone `PolyFamily` at index `n` into a valid `MonoFormalPoly`. -/
def toMonoFormalPoly (F : PolyFamily) (n : Nat) : MonoFormalPoly (F.numVars n) :=
  ⟨F.supp n, fun m => (F.coeff n m).toNat⟩

/-- For a monotone `PolyFamily`, `toMonoFormalPoly F n` satisfies `Valid` and agrees on `Int`. -/
theorem toMonoFormalPoly_valid {F : PolyFamily} (hmono : F.IsMonotone) (n : Nat) :
    (F.toMonoFormalPoly n).Valid ∧
      ∀ x : Fin (F.numVars n) → Int, (F.toMonoFormalPoly n).eval x = F.eval n x := by
  refine ⟨?_, ?_⟩
  · intro m
    simp only [toMonoFormalPoly, F.mem_supp_iff n m]
    have hge := hmono n m
    omega
  · intro x
    unfold MonoFormalPoly.eval eval toMonoFormalPoly
    refine Finset.sum_congr rfl fun m _ => ?_
    have hge := hmono n m
    congr 1
    exact Int.toNat_of_nonneg hge ▸ rfl

end PolyFamily

/-- **Valiant's Monotone `VP` (`mVP`):** `p`-bounded variable count and degree,
computable by a `p`-bounded family of well-formed `MonotoneAlgCirc` circuits. -/
def InMVP (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧
    IsPolyBounded F.degree ∧
    ∃ C : (n : Nat) → MonotoneAlgCirc (F.numVars n),
      (∀ n, (C n).WellFormed) ∧
      IsPolyBounded (fun n => (C n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → Int), evalMonotone (C n) x = F.eval n x

/-- **Valiant's General Algebraic `VP`:** `p`-bounded variable count and degree,
computable by a `p`-bounded family of well-formed `GenAlgCirc Int` circuits
(allowing subtraction and cancellation). -/
def InVP (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧
    IsPolyBounded F.degree ∧
    ∃ C : (n : Nat) → GenAlgCirc Int (F.numVars n),
      (∀ n, (C n).WellFormed) ∧
      IsPolyBounded (fun n => (C n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → Int), evalGen (C n) x = F.eval n x

/-- Pack input assignment `x : Fin N → R` and Boolean hypercube witness literals
`(b, 1 - b)` for `b : Fin W → Bool` into `Fin (N + 2 * W) → R`. -/
def packWitnessLiterals {R : Type*} [Ring R] {N W : Nat}
    (x : Fin N → R) (b : Fin W → Bool) (idx : Fin (N + 2 * W)) : R :=
  if h : idx.val < N then
    x ⟨idx.val, h⟩
  else if h₂ : idx.val - N < W then
    if b ⟨idx.val - N, h₂⟩ then 1 else 0
  else
    if b ⟨idx.val - N - W, by omega⟩ then 0 else 1

/-- **Valiant / Bürgisser Monotone `VNP` (`mVNP`):** exponential Boolean hypercube
sum `∑_{b ∈ {0, 1}^{w(n)}} P_n(x, b, 1 - b)` over a polynomial-size monotone
verifier circuit `P_n` taking input variables `x` positively together with
`{0, 1}` witness literals `(b_j, 1 - b_j)` (never negating `x`). -/
def InMVNP (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧
    IsPolyBounded F.degree ∧
    ∃ (w : Nat → Nat) (C : (n : Nat) → MonotoneAlgCirc (F.numVars n + 2 * w n)),
      IsPolyBounded w ∧
      (∀ n, (C n).WellFormed) ∧
      IsPolyBounded (fun n => (C n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → Int),
        (∑ b : Fin (w n) → Bool, evalMonotone (C n) (packWitnessLiterals x b)) = F.eval n x

/-- Pack input assignment `x : Fin N → R` and `{0, 1}` witness bits `b : Fin W → Bool`
into `Fin (N + W) → R`. -/
def packWitnessBits {R : Type*} [Ring R] {N W : Nat}
    (x : Fin N → R) (b : Fin W → Bool) (idx : Fin (N + W)) : R :=
  if h : idx.val < N then
    x ⟨idx.val, h⟩
  else
    if b ⟨idx.val - N, by omega⟩ then 1 else 0

/-- **Valiant's General `VNP`:** exponential Boolean hypercube sum
`∑_{b ∈ {0, 1}^{w(n)}} G_n(x, b)` over a polynomial-size general circuit `G_n`. -/
def InVNP (F : PolyFamily) : Prop :=
  IsPolyBounded F.numVars ∧
    IsPolyBounded F.degree ∧
    ∃ (w : Nat → Nat) (C : (n : Nat) → GenAlgCirc Int (F.numVars n + w n)),
      IsPolyBounded w ∧
      (∀ n, (C n).WellFormed) ∧
      IsPolyBounded (fun n => (C n).size) ∧
      ∀ (n : Nat) (x : Fin (F.numVars n) → Int),
        (∑ b : Fin (w n) → Bool, evalGen (C n) (packWitnessBits x b)) = F.eval n x

/-- **Inclusion `mVP ⊆ VP` (`mvp_subset_vp`):** every monotone algebraic circuit
embeds into a general algebraic circuit of identical size. -/
theorem mvp_subset_vp {F : PolyFamily} (h : InMVP F) : InVP F := by
  obtain ⟨hvars, hdeg, C, hWF, hsize, heval⟩ := h
  refine ⟨hvars, hdeg, fun n => (C n).toGen Int, fun n => (C n).toGen_wellFormed Int (hWF n), ?_, ?_⟩
  · simpa using hsize
  · intro n x; rw [monotoneToGen_eval_eq]; exact heval n x

/-- **Inclusion `mVP ⊆ mVNP` (`mvp_subset_mvnp`):** `mVP` is the zero-witness
(`w(n) = 0`) special case of `mVNP`. -/
theorem mvp_subset_mvnp {F : PolyFamily} (h : InMVP F) : InMVNP F := by
  obtain ⟨hvars, hdeg, C, hWF, hsize, heval⟩ := h
  refine ⟨hvars, hdeg, fun _ => 0, fun n => C n, ⟨0, 0, fun _ => Nat.zero_le _⟩,
    hWF, hsize, ?_⟩
  intro n x
  let b₀ : Fin 0 → Bool := fun i => Fin.elim0 i
  have huniq : (Finset.univ : Finset (Fin 0 → Bool)) = {b₀} := by
    ext b
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact funext fun i => Fin.elim0 i
  rw [huniq, Finset.sum_singleton]
  have hpack : packWitnessLiterals x b₀ = x := by
    funext idx
    have hlt : idx.val < F.numVars n := idx.isLt
    simp [packWitnessLiterals, hlt]
  rw [hpack]
  exact heval n x

private theorem poly_dom_by_two_pow (A D : Nat) :
    ∃ m : Nat, 2 ≤ m ∧ A * (m + 1) ^ D < 2 ^ m := by
  let K := A + D + 1
  let k := 2 * K + 4
  have hpow : ∀ t : Nat, (t + 1) * (2 * t + 5) < 16 * 4 ^ t := by
    intro t
    induction t with
    | zero => omega
    | succ t ih =>
        have h1 : 16 * 4 ^ (t + 1) = 4 * (16 * 4 ^ t) := by ring
        have h2 : t < 4 ^ t := Nat.lt_pow_self (by omega : 1 < 4)
        have h3 : (t + 1 + 1) * (2 * (t + 1) + 5) =
            (t + 1) * (2 * t + 5) + 4 * t + 9 := by ring
        omega
  have hk_pow : 2 ^ k = 16 * 4 ^ K := by
    dsimp [k]
    rw [pow_add, show (2 : Nat) ^ 4 = 16 by decide, mul_comm, pow_mul,
      show (2 : Nat) ^ 2 = 4 by decide]
  have hk_lt : K * (k + 1) < 2 ^ k := by
    have hp := hpow K
    have hle : K * (k + 1) ≤ (K + 1) * (2 * K + 5) := by
      dsimp [k]
      have : (K + 1) * (2 * K + 5) = K * (2 * K + 4 + 1) + 2 * K + 5 := by ring
      omega
    omega
  let m := 2 ^ k - 1
  have hk2 : 2 ≤ k := by omega
  have hm_ge : 2 ≤ m := by
    have : 4 ≤ 2 ^ k := by
      calc 4 = 2 ^ 2 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk2
    omega
  have hm1 : m + 1 = 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega
  refine ⟨m, hm_ge, ?_⟩
  rw [hm1, ← pow_mul]
  have hA : A ≤ 2 ^ k := by
    have hAK : A ≤ K := by omega
    have hK_le : K ≤ K * (k + 1) := Nat.le_mul_of_pos_right K (by omega)
    omega
  calc
    A * 2 ^ (k * D) ≤ 2 ^ k * 2 ^ (k * D) := Nat.mul_le_mul_right _ hA
    _ = 2 ^ (k + k * D) := (pow_add 2 k (k * D)).symm
    _ < 2 ^ m := by
      refine Nat.pow_lt_pow_right (by omega) ?_
      have hexp : k + k * D + 1 ≤ K * (k + 1) := by
        have hDK : D + 1 ≤ K := by omega
        calc
          k + k * D + 1 = (D + 1) * k + 1 := by ring
          _ ≤ K * k + K := Nat.add_le_add (Nat.mul_le_mul_right k hDK) (by omega)
          _ = K * (k + 1) := by ring
      omega

/-- **Exponential Monotone Lower Bound Refutes `mVP` (`not_inMVP_of_exp_lower_bound`):**
If a monotone polynomial family `F` satisfies the property that for every `n ≥ n₀`
and every well-formed `MonotoneAlgCirc` computing `F` at `n`,
`2 ^ (n / step) ≤ a * (n + 1) ^ b * C.size` (`step ≥ 1`), then `F ∉ mVP`. -/
theorem not_inMVP_of_exp_lower_bound {F : PolyFamily}
    {n₀ step a b : Nat} (hstep : 1 ≤ step)
    (hlb : ∀ n : Nat, n₀ ≤ n →
      ∀ C : MonotoneAlgCirc (F.numVars n), C.WellFormed →
        (∀ x : Fin (F.numVars n) → Int, evalMonotone C x = F.eval n x) →
        2 ^ (n / step) ≤ a * (n + 1) ^ b * C.size) :
    ¬ InMVP F := by
  rintro ⟨_, _, C, hWF, ⟨c, k, hsize⟩, heval⟩
  let S₀ := step * (n₀ + 1) + 1
  let A := (a * c + 1) * S₀ ^ (b + k)
  obtain ⟨m, _, hm_lt⟩ := poly_dom_by_two_pow A (b + k)
  let t := m + n₀
  let n := step * t
  have hn_ge : n₀ ≤ n := by
    have : t ≤ step * t := Nat.le_mul_of_pos_left t hstep
    omega
  have hdiv : n / step = t := Nat.mul_div_right t hstep
  have h1 := hlb n hn_ge (C n) (hWF n) (heval n)
  rw [hdiv] at h1
  have h2 := hsize n
  have hn1_le : n + 1 ≤ S₀ * (m + 1) := by
    dsimp [n, t, S₀]
    have hring : (step * (n₀ + 1) + 1) * (m + 1) =
        (step * (m + n₀) + 1) + (step * n₀ * m + step + m) := by ring
    omega
  have hprod : a * (n + 1) ^ b * (C n).size ≤ A * (m + 1) ^ (b + k) := by
    calc
      a * (n + 1) ^ b * (C n).size
        ≤ a * (n + 1) ^ b * (c * (n + 1) ^ k) := Nat.mul_le_mul_left _ h2
      _ = (a * c) * (n + 1) ^ (b + k) := by rw [pow_add]; ring
      _ ≤ (a * c + 1) * (S₀ * (m + 1)) ^ (b + k) :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hn1_le _)
      _ = A * (m + 1) ^ (b + k) := by rw [mul_pow]; dsimp [A]; ring
  have hpow_le : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  omega

end PNP.MonotoneAlgebraicCore

import PNP.FreshBlock
import Mathlib.Tactic.Ring

/-!
# Binary Syntax, Validation, and Denotational Semantics of Oracle Circuits

This module defines a concrete, self-delimiting binary encoding and denotational
evaluator for finite Boolean circuits augmented with oracle gates (`Gate.oracle`):

1. **Prefix-free binary codec:** Natural numbers are encoded in self-delimiting
   unary (`unary n = 1^n 0`), and each of the six gate constructors receives a
   distinct 3-bit tag (`000`..`101`). The validating parser `parse` rejects
   unknown tags, truncated fields, non-topological gate references, out-of-range
   input or output indices, and trailing unparsed bits.
2. **Denotational oracle-circuit SAT (`Sat A`):** A binary string belongs to
   `Sat A` iff it parses as a well-formed circuit `c` that evaluates to `true`
   under some Boolean assignment of length `c.varCount` relative to oracle `A`.
3. **Canonical diagonal test circuit (`testCircuit n`):** Constructs a
   well-formed circuit of exact encoded length `n^2 + 9*n + 15` (and primitive-
   recursive encoding) that is satisfiable relative to `A` iff `FreshBlock.BlockTrue A n`
   holds (i.e., `∃ z` of length `n` with `A (true :: z) = true`).

**Scope boundary.** Evaluation in this module is purely denotational; it does
not claim a physical Turing-machine runtime for constructing or evaluating
oracle circuits or issuing oracle queries (those bounds live in the counted
oracle-machine and verifier modules).
-/
namespace PNP.OracleCircuit

/-! ## Unary Field Codec -/

/-- Binary string over `{false, true}` representing encoded circuits and oracle
queries. -/
abbrev Word := List Bool

/-- Self-delimiting unary encoding of `n`: `n` copies of `true` terminated by a
single `false` bit. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Parse a leading self-delimiting unary natural number, returning the decoded
value together with the unconsumed suffix (or `none` if no terminating `false`
bit is present). -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map (fun p => (p.1 + 1, p.2))

/-- The unary encoding of `n` has exact bit length `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Prefix-free round-trip law for `parseUnary` on `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih => simpa only [unary, List.replicate_succ, List.cons_append,
      parseUnary, Option.map_some] using (congrArg
        (Option.map (fun p : Nat × Word => (p.1 + 1, p.2))) ih)

/-- Soundness of `parseUnary`: whenever `parseUnary xs = some (n, rest)`, the
consumed prefix is literally `unary n`. -/
theorem parseUnary_sound (xs : Word) (n : Nat) (rest : Word)
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          have he : n = 0 ∧ rest = xs := by simpa [parseUnary, eq_comm] using h
          rcases he with ⟨rfl, rfl⟩
          simp [unary]
      | true =>
          cases hp : parseUnary xs with
          | none => simp [parseUnary, hp] at h
          | some p =>
              have he : n = p.1 + 1 ∧ rest = p.2 := by
                simpa [parseUnary, hp, eq_comm] using h
              rcases he with ⟨rfl, rfl⟩
              simpa [unary, List.replicate_succ] using
                congrArg (List.cons true) (ih p.1 p.2 hp)

/-- Encode a list of natural numbers by concatenating their unary encodings. -/
def fields (xs : List Nat) : Word := xs.flatMap unary

/-- Parse exactly `n` consecutive unary-encoded natural numbers from a word. -/
def parseFields : Nat → Word → Option (List Nat × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (v, tail) ← parseUnary xs
      let (vs, rest) ← parseFields n tail
      pure (v :: vs, rest)

/-- Prefix-free round-trip law for `parseFields` when the expected field count
matches `xs.length`. -/
@[simp] theorem parseFields_append (xs : List Nat) (rest : Word) :
    parseFields xs.length (fields xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [fields, List.append_assoc, parseFields] at ih ⊢
      rw [ih]
      rfl

/-! ## Gate and Circuit Syntax, Validation, and Binary Codec -/

/-- A single gate in a topologically ordered oracle circuit. Wire references in
`neg`, `conj`, and `oracle` index earlier gates in the circuit list, whereas
`input` indexes the external Boolean assignment. -/
inductive Gate where
  | falsum
  | verum
  | input (index : Nat)
  | neg (source : Nat)
  | conj (left right : Nat)
  | oracle (sources : List Nat)
  deriving DecidableEq, Repr

/-- Encode a `Gate` using 3-bit tags `000`..`101` followed by its unary-encoded
indices (and, for `oracle`, the unary argument count followed by argument
indices). Tags `110` and `111` are intentionally unused and rejected on parse. -/
def encodeGate : Gate → Word
  | .falsum => [false, false, false]
  | .verum => [false, false, true]
  | .input i => [false, true, false] ++ unary i
  | .neg i => [false, true, true] ++ unary i
  | .conj i j => [true, false, false] ++ unary i ++ unary j
  | .oracle is => [true, false, true] ++ unary is.length ++ fields is

/-- Parse a single leading gate from a binary word, returning `none` on unknown
tags (`110`, `111`) or truncated unary payloads. -/
def parseGate : Word → Option (Gate × Word)
  | false :: false :: false :: xs => some (.falsum, xs)
  | false :: false :: true :: xs => some (.verum, xs)
  | false :: true :: false :: xs => (parseUnary xs).map (fun p => (.input p.1, p.2))
  | false :: true :: true :: xs => (parseUnary xs).map (fun p => (.neg p.1, p.2))
  | true :: false :: false :: xs => do
      let (i, tail) ← parseUnary xs
      let (j, rest) ← parseUnary tail
      pure (.conj i j, rest)
  | true :: false :: true :: xs => do
      let (n, tail) ← parseUnary xs
      let (is, rest) ← parseFields n tail
      pure (.oracle is, rest)
  | _ => none

/-- Prefix-free round-trip law for `parseGate` on `encodeGate g ++ rest`. -/
@[simp] theorem parseGate_append (g : Gate) (rest : Word) :
    parseGate (encodeGate g ++ rest) = some (g, rest) := by
  cases g <;> simp [encodeGate, parseGate, List.append_assoc]

/-- Concatenate the encodings of a list of gates. -/
def encodeGates (gs : List Gate) : Word := gs.flatMap encodeGate

/-- Parse exactly `n` consecutive gates from a binary word. -/
def parseGates : Nat → Word → Option (List Gate × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (g, tail) ← parseGate xs
      let (gs, rest) ← parseGates n tail
      pure (g :: gs, rest)

/-- Prefix-free round-trip law for `parseGates` when the expected gate count
matches `gs.length`. -/
@[simp] theorem parseGates_append (gs : List Gate) (rest : Word) :
    parseGates gs.length (encodeGates gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp [encodeGates, List.append_assoc, parseGates] at ih ⊢
      rw [ih]
      rfl

/-- Syntactic representation of a finite oracle circuit: number of Boolean
input variables, topologically ordered gate list, and index of the designated
output gate. -/
structure Circuit where
  varCount : Nat
  gates : List Gate
  output : Nat
  deriving DecidableEq, Repr

/-- Local well-formedness check for a gate appearing at position `predecessors`
in a circuit with `varCount` input variables: `input` indices must be `< varCount`
and all wire sources must refer strictly to earlier gates (`< predecessors`). -/
def Gate.valid (varCount predecessors : Nat) : Gate → Bool
  | .falsum | .verum => true
  | .input i => decide (i < varCount)
  | .neg i => decide (i < predecessors)
  | .conj i j => decide (i < predecessors ∧ j < predecessors)
  | .oracle is => is.all (fun i => decide (i < predecessors))

/-- Global structural validity of a circuit: the output index is in bounds and
every gate at index `i` satisfies `Gate.valid c.varCount i` (ensuring acyclicity
and valid input references). -/
def Circuit.WellFormed (c : Circuit) : Prop :=
  c.output < c.gates.length ∧ ∀ i : Fin c.gates.length,
    (c.gates[i.val]).valid c.varCount i.val = true

instance (c : Circuit) : Decidable c.WellFormed := inferInstanceAs (Decidable (_ ∧ _))

/-- Encode a `Circuit` as three unary header fields (`varCount`, `gates.length`,
`output`) followed by the concatenated gate encodings. -/
def encode (c : Circuit) : Word :=
  unary c.varCount ++ unary c.gates.length ++ unary c.output ++ encodeGates c.gates

/-- Parse a binary word into a raw `Circuit` without yet checking
`Circuit.WellFormed`, rejecting any input with unconsumed trailing bits. -/
def parseRaw (xs : Word) : Option Circuit := do
  let (varCount, tail) ← parseUnary xs
  let (number, tail) ← parseUnary tail
  let (output, tail) ← parseUnary tail
  let (gates, rest) ← parseGates number tail
  if rest = [] then some ⟨varCount, gates, output⟩ else none

/-- Validating circuit parser: rejects bad tags or fields, non-topological wire
references, out-of-range input or output indices, and trailing unparsed bits. -/
def parse (xs : Word) : Option Circuit :=
  (parseRaw xs).bind fun c => if c.WellFormed then some c else none

/-- `parseRaw` recovers any circuit (well-formed or not) from `encode c`. -/
@[simp] theorem parseRaw_encode (c : Circuit) : parseRaw (encode c) = some c := by
  have hg := parseGates_append c.gates []
  simp only [List.append_nil] at hg
  simp [encode, parseRaw, List.append_assoc, hg]

/-- Appending any suffix `rest` to `encode c` succeeds under `parseRaw` iff
`rest = []`. -/
theorem parseRaw_encode_append (c : Circuit) (rest : Word) :
    parseRaw (encode c ++ rest) = if rest = [] then some c else none := by
  simp [encode, parseRaw, List.append_assoc]

/-- Nonempty trailing bits after an encoded circuit are rejected by `parse`. -/
theorem parse_trailing_rejected (c : Circuit) (rest : Word) (hrest : rest ≠ []) :
    parse (encode c ++ rest) = none := by
  simp [parse, parseRaw_encode_append, hrest]

/-- Encoding an ill-formed circuit is rejected by `parse`. -/
theorem parse_invalid_rejected (c : Circuit) (hc : ¬c.WellFormed) :
    parse (encode c) = none := by simp [parse, hc]

/-- Round-trip law: `parse` recovers every well-formed circuit from `encode c`. -/
theorem parse_encode (c : Circuit) (hc : c.WellFormed) : parse (encode c) = some c := by
  simp [parse, hc]

/-- Every circuit returned by `parse` is guaranteed to satisfy `Circuit.WellFormed`. -/
theorem parse_wellFormed (xs : Word) (c : Circuit) (h : parse xs = some c) :
    c.WellFormed := by
  unfold parse at h
  cases hp : parseRaw xs with
  | none => simp [hp] at h
  | some d =>
      simp only [hp, Option.bind_some] at h
      split at h
      next hd => simpa using (Option.some.inj h ▸ hd)
      next => simp at h

/-! ## Denotational Evaluation and Oracle-Circuit SAT -/

/-- Total Boolean wire lookup, defaulting out-of-range indices to `false` (on
well-formed circuits, all lookups remain in bounds). -/
def lookup (xs : List Bool) (i : Nat) : Bool := xs[i]?.getD false

/-- Evaluate a single gate relative to oracle `A`, input assignment `assignment`,
and the list `previous` of values computed for earlier gates. An `oracle` gate
collects its referenced wire values into a query word and queries `A`. -/
def Gate.eval (A : Word → Bool) (assignment previous : List Bool) : Gate → Bool
  | .falsum => false
  | .verum => true
  | .input i => lookup assignment i
  | .neg i => !lookup previous i
  | .conj i j => lookup previous i && lookup previous j
  | .oracle is => A (is.map (lookup previous))

/-- Sequentially evaluate a list of gates, appending each gate's Boolean output
to the accumulator `values`. -/
def evalGates (A : Word → Bool) (assignment : List Bool) :
    List Gate → List Bool → List Bool
  | [], values => values
  | g :: gs, values => evalGates A assignment gs (values ++ [g.eval A assignment values])

/-- Evaluate circuit `c` on Boolean `assignment` relative to oracle `A` by
evaluating all gates in order and reading the designated `c.output` wire. -/
def evaluate (A : Word → Bool) (c : Circuit) (assignment : List Bool) : Bool :=
  lookup (evalGates A assignment c.gates []) c.output

/-- A circuit `c` is satisfiable relative to `A` iff some Boolean assignment of
exact length `c.varCount` makes `evaluate A c z = true`. -/
def Satisfiable (A : Word → Bool) (c : Circuit) : Prop :=
  ∃ z : Word, z.length = c.varCount ∧ evaluate A c z = true

/-- The binary oracle-circuit satisfiability language relative to `A`: accepts
`xs` iff `xs` parses as a valid well-formed circuit that is satisfiable under `A`.
Malformed strings are always rejected. -/
def Sat (A : Word → Bool) (xs : Word) : Prop :=
  ∃ c : Circuit, parse xs = some c ∧ Satisfiable A c

/-! ## Canonical Fresh-Block Diagonal Test Circuit -/

/-- Canonical test circuit on `n` variables checking whether `A (true :: z) = true`.
Gates `0..n-1` expose the `n` input bits, gate `n` is constant `true` (`verum`),
and output gate `n + 1` queries the oracle on `true :: z`. -/
def testCircuit (n : Nat) : Circuit :=
  ⟨n, ((List.range n).map Gate.input) ++ [.verum, .oracle (n :: List.range n)], n + 1⟩

/-- `testCircuit n` has exactly `n + 2` gates. -/
@[simp] theorem testCircuit_gate_count (n : Nat) : (testCircuit n).gates.length = n + 2 := by
  simp [testCircuit]

/-- `testCircuit n` is well-formed for every `n`. -/
theorem testCircuit_wellFormed (n : Nat) : (testCircuit n).WellFormed := by
  constructor
  · simp [testCircuit]
  · intro i
    by_cases hi : i.val < n
    · simp [testCircuit, Gate.valid, hi]
    · have hin : i.val < n + 2 := by simpa using i.isLt
      have he : i.val = n ∨ i.val = n + 1 := by omega
      rcases he with he | he
      · simp [testCircuit, he, Gate.valid]
      · simp [testCircuit, he, Gate.valid]
        intro j hj
        exact hj.trans (Nat.lt_succ_self n)

/-- Parsing the encoding of `testCircuit n` always succeeds and returns
`testCircuit n`. -/
@[simp] theorem parse_testCircuit (n : Nat) :
    parse (encode (testCircuit n)) = some (testCircuit n) :=
  parse_encode _ (testCircuit_wellFormed n)

/-- Evaluating concatenated gate lists composes sequentially through the wire
value accumulator. -/
theorem evalGates_append (A : Word → Bool) (z : Word) (gs hs : List Gate) (vs : Word) :
    evalGates A z (gs ++ hs) vs = evalGates A z hs (evalGates A z gs vs) := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih => exact ih _

/-- Evaluating the `n` leading `Gate.input` gates reproduces the first `n` wire
lookups into `z`. -/
theorem evalGates_inputs (A : Word → Bool) (z : Word) (n : Nat) :
    evalGates A z ((List.range n).map Gate.input) [] = (List.range n).map (lookup z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, evalGates_append, ih, evalGates, Gate.eval]

/-- Looking up every in-bounds index `0..z.length-1` recovers `z` verbatim. -/
theorem lookup_range (z : Word) : (List.range z.length).map (lookup z) = z := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [lookup, hj]

/-- On any assignment `z` of length `n`, `testCircuit n` evaluates to
`A (true :: z)`. -/
theorem testCircuit_evaluate (A : Word → Bool) (n : Nat) (z : Word) (hz : z.length = n) :
    evaluate A (testCircuit n) z = A (true :: z) := by
  have hi : (List.range n).map (lookup z) = z := by simpa [hz] using lookup_range z
  have hq : (n :: List.range n).map (lookup (z ++ [true])) = true :: z := by
    simp only [List.map_cons]
    have hn : lookup (z ++ [true]) n = true := by simp [lookup, ←hz]
    rw [hn]
    congr 1
    calc
      (List.range n).map (lookup (z ++ [true])) = (List.range n).map (lookup z) := by
        apply List.map_congr_left
        intro j hj
        have hlt : j < z.length := by simpa [hz] using List.mem_range.mp hj
        simp [lookup, List.getElem?_append, hlt]
      _ = z := hi
  simp only [evaluate, testCircuit, evalGates_append, evalGates_inputs, hi,
    evalGates, Gate.eval, hq]
  simp [lookup, ←hz, List.append_assoc]

/-- The encoded test circuit `encode (testCircuit n)` belongs to `Sat A` iff
oracle `A` accepts some word `true :: z` with `|z| = n` (`FreshBlock.BlockTrue A n`). -/
theorem testCircuit_sat (A : Word → Bool) (n : Nat) :
    Sat A (encode (testCircuit n)) ↔ FreshBlock.BlockTrue A n := by
  constructor
  · rintro ⟨c, hc, z, hz, ha⟩
    have he : testCircuit n = c := by simpa using hc
    subst c
    exact ⟨z, hz, by simpa [testCircuit_evaluate A n z hz] using ha⟩
  · rintro ⟨z, hz, ha⟩
    exact ⟨testCircuit n, parse_testCircuit n, z, hz,
      by simpa [testCircuit_evaluate A n z hz] using ha⟩

/-- Combined bit length of the `n` input gates and the `n` argument indices
referenced by the final oracle gate in `testCircuit n`. -/
theorem input_and_argument_length (n : Nat) :
    (encodeGates ((List.range n).map Gate.input)).length +
      (fields (List.range n)).length = n^2 + 4*n := by
  induction n with
  | zero => simp [encodeGates, fields]
  | succ n ih =>
      simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil,
        encodeGates, fields, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, encodeGate, List.length_append, List.length_cons,
        List.length_nil, unary_length] at ih ⊢
      nlinarith

/-- Exact encoded bit length of `testCircuit n`, accounting for all three unary
header fields, all `n + 2` gates, the oracle argument count, and every unary
index. -/
theorem testCircuit_length (n : Nat) :
    (encode (testCircuit n)).length = n^2 + 9*n + 15 := by
  have hi := input_and_argument_length n
  simp only [encodeGates, List.flatMap_map] at hi
  simp [encode, testCircuit, encodeGates, fields, List.flatMap_append,
    List.flatMap_map, encodeGate, List.append_assoc, unary_length] at hi ⊢
  nlinarith

/-- Simple quadratic upper bound on the encoded bit length of `testCircuit n`. -/
theorem testCircuit_size_bound (n : Nat) :
    (encode (testCircuit n)).length ≤ 16 * (n + 1)^2 := by
  rw [testCircuit_length]
  nlinarith

/-- Unary encoding is primitive recursive. -/
theorem unary_primrec : Primrec unary :=
  Primrec.list_append.comp (ClockedDiagonal.replicate_primrec true)
    (Primrec.const [false])

/-- Encoding a list of natural numbers as concatenated unary fields is primitive
recursive. -/
theorem fields_primrec : Primrec fields :=
  Primrec.list_flatMap Primrec.id (unary_primrec.comp Primrec.snd).to₂

/-- Primitive-recursive generation of the encoded test circuit `encode (testCircuit n)`.
This establishes computability of the circuit description only; no machine
evaluation runtime is inferred from this theorem. -/
theorem testCircuit_primrec : Primrec (fun n => encode (testCircuit n)) := by
  have hinput : Primrec (fun n : Nat =>
      (List.range n).flatMap (fun i => [false,true,false] ++ unary i)) :=
    Primrec.list_flatMap Primrec.list_range
      (Primrec.list_append.comp (Primrec.const [false,true,false])
        (unary_primrec.comp Primrec.snd)).to₂
  have hargs : Primrec (fun n : Nat => unary n ++ fields (List.range n)) :=
    Primrec.list_append.comp unary_primrec (fields_primrec.comp Primrec.list_range)
  have htail : Primrec (fun n : Nat =>
      [false,false,true,true,false,true] ++ unary (n+1) ++ (unary n ++ fields (List.range n))) := by
    exact Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const [false,false,true,true,false,true])
        (unary_primrec.comp (Primrec.succ))) hargs
  have hhead : Primrec (fun n : Nat => unary n ++ unary (n+2) ++ unary (n+1)) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp unary_primrec
        (unary_primrec.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2))))
      (unary_primrec.comp Primrec.succ)
  apply (Primrec.list_append.comp hhead (Primrec.list_append.comp hinput htail)).of_eq
  intro n
  simp [encode, testCircuit, encodeGates, fields, encodeGate, List.flatMap_append,
    List.flatMap_map, List.append_assoc]

end PNP.OracleCircuit

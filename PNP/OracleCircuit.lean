import PNP.FreshBlock
import Mathlib.Tactic.Ring

/-! Explicit binary syntax and semantics for finite oracle circuits.
The circuit evaluation in this module is denotational; it does not assert a
machine runtime for building or issuing an oracle query. -/
namespace PNP.OracleCircuit

abbrev Word := List Bool

/-- Self-delimiting unary field: n ones followed by a zero. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map (fun p => (p.1 + 1, p.2))

@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih => simpa only [unary, List.replicate_succ, List.cons_append,
      parseUnary, Option.map_some] using (congrArg
        (Option.map (fun p : Nat × Word => (p.1 + 1, p.2))) ih)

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

def fields (xs : List Nat) : Word := xs.flatMap unary

def parseFields : Nat → Word → Option (List Nat × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (v, tail) ← parseUnary xs
      let (vs, rest) ← parseFields n tail
      pure (v :: vs, rest)

@[simp] theorem parseFields_append (xs : List Nat) (rest : Word) :
    parseFields xs.length (fields xs ++ rest) = some (xs, rest) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [fields, List.append_assoc, parseFields] at ih ⊢
      rw [ih]
      rfl

inductive Gate where
  | falsum
  | verum
  | input (index : Nat)
  | neg (source : Nat)
  | conj (left right : Nat)
  | oracle (sources : List Nat)
  deriving DecidableEq, Repr

/-- Tags 000,001,010,011,100,101; the other two tags are rejected. -/
def encodeGate : Gate → Word
  | .falsum => [false, false, false]
  | .verum => [false, false, true]
  | .input i => [false, true, false] ++ unary i
  | .neg i => [false, true, true] ++ unary i
  | .conj i j => [true, false, false] ++ unary i ++ unary j
  | .oracle is => [true, false, true] ++ unary is.length ++ fields is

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

@[simp] theorem parseGate_append (g : Gate) (rest : Word) :
    parseGate (encodeGate g ++ rest) = some (g, rest) := by
  cases g <;> simp [encodeGate, parseGate, List.append_assoc]

def encodeGates (gs : List Gate) : Word := gs.flatMap encodeGate

def parseGates : Nat → Word → Option (List Gate × Word)
  | 0, xs => some ([], xs)
  | n + 1, xs => do
      let (g, tail) ← parseGate xs
      let (gs, rest) ← parseGates n tail
      pure (g :: gs, rest)

@[simp] theorem parseGates_append (gs : List Gate) (rest : Word) :
    parseGates gs.length (encodeGates gs ++ rest) = some (gs, rest) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      simp [encodeGates, List.append_assoc, parseGates] at ih ⊢
      rw [ih]
      rfl

structure Circuit where
  varCount : Nat
  gates : List Gate
  output : Nat
  deriving DecidableEq, Repr

def Gate.valid (varCount predecessors : Nat) : Gate → Bool
  | .falsum | .verum => true
  | .input i => decide (i < varCount)
  | .neg i => decide (i < predecessors)
  | .conj i j => decide (i < predecessors ∧ j < predecessors)
  | .oracle is => is.all (fun i => decide (i < predecessors))

def Circuit.WellFormed (c : Circuit) : Prop :=
  c.output < c.gates.length ∧ ∀ i : Fin c.gates.length,
    (c.gates[i.val]).valid c.varCount i.val = true

instance (c : Circuit) : Decidable c.WellFormed := inferInstanceAs (Decidable (_ ∧ _))

def encode (c : Circuit) : Word :=
  unary c.varCount ++ unary c.gates.length ++ unary c.output ++ encodeGates c.gates

def parseRaw (xs : Word) : Option Circuit := do
  let (varCount, tail) ← parseUnary xs
  let (number, tail) ← parseUnary tail
  let (output, tail) ← parseUnary tail
  let (gates, rest) ← parseGates number tail
  if rest = [] then some ⟨varCount, gates, output⟩ else none

/-- Reject bad tags/fields, non-topological references, invalid inputs,
out-of-range output, and trailing unparsed bits. -/
def parse (xs : Word) : Option Circuit :=
  (parseRaw xs).bind fun c => if c.WellFormed then some c else none

@[simp] theorem parseRaw_encode (c : Circuit) : parseRaw (encode c) = some c := by
  have hg := parseGates_append c.gates []
  simp only [List.append_nil] at hg
  simp [encode, parseRaw, List.append_assoc, hg]

theorem parseRaw_encode_append (c : Circuit) (rest : Word) :
    parseRaw (encode c ++ rest) = if rest = [] then some c else none := by
  simp [encode, parseRaw, List.append_assoc]

theorem parse_trailing_rejected (c : Circuit) (rest : Word) (hrest : rest ≠ []) :
    parse (encode c ++ rest) = none := by
  simp [parse, parseRaw_encode_append, hrest]

theorem parse_invalid_rejected (c : Circuit) (hc : ¬c.WellFormed) :
    parse (encode c) = none := by simp [parse, hc]

theorem parse_encode (c : Circuit) (hc : c.WellFormed) : parse (encode c) = some c := by
  simp [parse, hc]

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

def lookup (xs : List Bool) (i : Nat) : Bool := xs[i]?.getD false

def Gate.eval (A : Word → Bool) (assignment previous : List Bool) : Gate → Bool
  | .falsum => false
  | .verum => true
  | .input i => lookup assignment i
  | .neg i => !lookup previous i
  | .conj i j => lookup previous i && lookup previous j
  | .oracle is => A (is.map (lookup previous))

def evalGates (A : Word → Bool) (assignment : List Bool) :
    List Gate → List Bool → List Bool
  | [], values => values
  | g :: gs, values => evalGates A assignment gs (values ++ [g.eval A assignment values])

def evaluate (A : Word → Bool) (c : Circuit) (assignment : List Bool) : Bool :=
  lookup (evalGates A assignment c.gates []) c.output

def Satisfiable (A : Word → Bool) (c : Circuit) : Prop :=
  ∃ z : Word, z.length = c.varCount ∧ evaluate A c z = true

/-- SAT on binary strings rejects strings without a valid circuit parse. -/
def Sat (A : Word → Bool) (xs : Word) : Prop :=
  ∃ c : Circuit, parse xs = some c ∧ Satisfiable A c

def testCircuit (n : Nat) : Circuit :=
  ⟨n, ((List.range n).map Gate.input) ++ [.verum, .oracle (n :: List.range n)], n + 1⟩

@[simp] theorem testCircuit_gate_count (n : Nat) : (testCircuit n).gates.length = n + 2 := by
  simp [testCircuit]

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

@[simp] theorem parse_testCircuit (n : Nat) :
    parse (encode (testCircuit n)) = some (testCircuit n) :=
  parse_encode _ (testCircuit_wellFormed n)

theorem evalGates_append (A : Word → Bool) (z : Word) (gs hs : List Gate) (vs : Word) :
    evalGates A z (gs ++ hs) vs = evalGates A z hs (evalGates A z gs vs) := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih => exact ih _

theorem evalGates_inputs (A : Word → Bool) (z : Word) (n : Nat) :
    evalGates A z ((List.range n).map Gate.input) [] = (List.range n).map (lookup z) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, evalGates_append, ih, evalGates, Gate.eval]

theorem lookup_range (z : Word) : (List.range z.length).map (lookup z) = z := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [lookup, hj]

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

/-- Exact size of the selected format, including all three header fields,
the oracle argument count, and every predecessor index. -/
theorem testCircuit_length (n : Nat) :
    (encode (testCircuit n)).length = n^2 + 9*n + 15 := by
  have hi := input_and_argument_length n
  simp only [encodeGates, List.flatMap_map] at hi
  simp [encode, testCircuit, encodeGates, fields, List.flatMap_append,
    List.flatMap_map, encodeGate, List.append_assoc, unary_length] at hi ⊢
  nlinarith

theorem testCircuit_size_bound (n : Nat) :
    (encode (testCircuit n)).length ≤ 16 * (n + 1)^2 := by
  rw [testCircuit_length]
  nlinarith

theorem unary_primrec : Primrec unary :=
  Primrec.list_append.comp (ClockedDiagonal.replicate_primrec true)
    (Primrec.const [false])

theorem fields_primrec : Primrec fields :=
  Primrec.list_flatMap Primrec.id (unary_primrec.comp Primrec.snd).to₂

/-- Primitive-recursive generation of the actual encoded test, not just its
polynomial length. No circuit execution runtime is inferred from this. -/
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

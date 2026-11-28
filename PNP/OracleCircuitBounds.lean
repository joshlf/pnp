import PNP.OracleCircuit

/-!
# Encoding Size Bounds for Oracle Circuits (`PNP.OracleCircuitBounds`)

This module establishes parsing soundness (injectivity of `encode` on parsed inputs)
and general structural size bounds for the concrete oracle-circuit syntax defined
in `PNP.OracleCircuit`.

The first half shows that every component parser (`parseFields`, `parseGate`,
`parseGates`, `parseRaw`, `parse`) recovers the exact bit-word encoding it consumed,
characterizing successful parsing via `parse_eq_some_iff`. The second half derives
encoding-length upper bounds on a circuit's variable count, gate count, output
index, and oracle-gate argument arities (`parsed_size_bounds`), together with the
induced query-length bound (`oracle_query_length_le`).

**Scope boundary:** All bounds here are syntactic encoding bounds comparing
circuit parameters against the bit-length of the encoded circuit word; they do
not bound evaluation time or circuit depth.
-/
namespace PNP.OracleCircuit
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Soundness of `parseFields`: if `parseFields n xs` succeeds with `(ns, rest)`,
then `ns` has length `n` and `xs` equals `fields ns ++ rest`. -/
theorem parseFields_sound (n : Nat) (xs : Word) (ns : List Nat) (rest : Word)
    (h : parseFields n xs = some (ns, rest)) :
    ns.length = n ∧ xs = fields ns ++ rest := by
  induction n generalizing xs ns rest with
  | zero =>
      have he : ns = [] ∧ rest = xs := by simpa [parseFields, eq_comm] using h
      obtain ⟨rfl, rfl⟩ := he
      simp [fields]
  | succ n ih =>
      simp only [parseFields] at h
      obtain ⟨⟨v, tail⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨vs, tail'⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      have he : v :: vs = ns ∧ tail' = rest := by simpa using h
      obtain ⟨he, hr⟩ := he
      subst ns
      subst tail'
      obtain ⟨hlen, ht⟩ := ih tail vs rest hs
      rw [parseUnary_sound xs v tail hv, ht]
      simp [fields, hlen, List.append_assoc]

/-- Soundness of `parseGate`: if `parseGate xs` yields `(g, rest)`, then the
consumed prefix of `xs` is `encodeGate g` and the remaining suffix is `rest`. -/
theorem parseGate_sound (xs : Word) (g : Gate) (rest : Word)
    (h : parseGate xs = some (g, rest)) : xs = encodeGate g ++ rest := by
  unfold parseGate at h
  split at h
  next xs =>
    have he : g = .falsum ∧ rest = xs := by simpa [eq_comm] using h
    obtain ⟨rfl, rfl⟩ := he
    rfl
  next xs =>
    have he : g = .verum ∧ rest = xs := by simpa [eq_comm] using h
    obtain ⟨rfl, rfl⟩ := he
    rfl
  next xs =>
    obtain ⟨⟨i, tail⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
    have he' : Gate.input i = g ∧ tail = rest := by simpa using he
    obtain ⟨he', ht⟩ := he'
    subst g
    subst tail
    rw [parseUnary_sound xs i rest hp]
    rfl
  next xs =>
    obtain ⟨⟨i, tail⟩, hp, he⟩ := Option.map_eq_some_iff.mp h
    have he' : Gate.neg i = g ∧ tail = rest := by simpa using he
    obtain ⟨he', ht⟩ := he'
    subst g
    subst tail
    rw [parseUnary_sound xs i rest hp]
    rfl
  next xs =>
    obtain ⟨⟨i, tail⟩, hi, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨j, end'⟩, hj, h⟩ := Option.bind_eq_some_iff.mp h
    have he : Gate.conj i j = g ∧ end' = rest := by simpa using h
    obtain ⟨he, ht⟩ := he
    subst g
    subst end'
    rw [parseUnary_sound xs i tail hi, parseUnary_sound tail j rest hj]
    simp [encodeGate, List.append_assoc]
  next xs =>
    obtain ⟨⟨n, tail⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨ns, end'⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
    have he : Gate.oracle ns = g ∧ end' = rest := by simpa using h
    obtain ⟨he, ht⟩ := he
    subst g
    subst end'
    obtain ⟨hlen, ht⟩ := parseFields_sound n tail ns rest hs
    rw [parseUnary_sound xs n tail hn, ht, ←hlen]
    simp [encodeGate, List.append_assoc]
  next => simp at h

/-- Soundness of `parseGates`: if `parseGates n xs` returns `(gs, rest)`, then
exactly `n` gates were parsed and `xs = encodeGates gs ++ rest`. -/
theorem parseGates_sound (n : Nat) (xs : Word) (gs : List Gate) (rest : Word)
    (h : parseGates n xs = some (gs, rest)) :
    gs.length = n ∧ xs = encodeGates gs ++ rest := by
  induction n generalizing xs gs rest with
  | zero =>
      have he : gs = [] ∧ rest = xs := by simpa [parseGates, eq_comm] using h
      obtain ⟨rfl, rfl⟩ := he
      simp [encodeGates]
  | succ n ih =>
      simp only [parseGates] at h
      obtain ⟨⟨g, tail⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨gs', end'⟩, hs, h⟩ := Option.bind_eq_some_iff.mp h
      have he : g :: gs' = gs ∧ end' = rest := by simpa using h
      obtain ⟨he, hr⟩ := he
      subst gs
      subst end'
      obtain ⟨hlen, ht⟩ := ih tail gs' rest hs
      rw [parseGate_sound xs g tail hg, ht]
      simp [encodeGates, hlen, List.append_assoc]

/-- Soundness of the raw circuit parser: if `parseRaw xs = some c` (consuming
the entire word without trailing bits), then `xs = encode c`. -/
theorem parseRaw_sound (xs : Word) (c : Circuit) (h : parseRaw xs = some c) :
    xs = encode c := by
  unfold parseRaw at h
  obtain ⟨⟨v, tail⟩, hv, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨n, body⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨o, gates⟩, ho, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨gs, rest⟩, hg, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next hr =>
    subst rest
    have he : c = ⟨v, gs, o⟩ := (Option.some.inj h).symm
    subst c
    obtain ⟨hlen, ht⟩ := parseGates_sound n gates gs [] hg
    rw [parseUnary_sound xs v tail hv, parseUnary_sound tail n body hn,
      parseUnary_sound body o gates ho, ht, ←hlen]
    simp [encode, List.append_assoc]
  next => simp at h

/-- Soundness of the checked circuit parser `parse`: any word that parses as
`c` is canonically equal to `encode c`. -/
theorem parse_sound (xs : Word) (c : Circuit) (h : parse xs = some c) :
    xs = encode c := by
  unfold parse at h
  obtain ⟨d, hd, he⟩ := Option.bind_eq_some_iff.mp h
  split at he
  next =>
    have hdc := Option.some.inj he
    subst d
    exact parseRaw_sound xs c hd
  next => simp at he

/-- Exact characterization of `parse`: a word `xs` parses to `c` if and only if
`xs` is `encode c` and `c` satisfies `Circuit.WellFormed`. -/
theorem parse_eq_some_iff (xs : Word) (c : Circuit) :
    parse xs = some c ↔ xs = encode c ∧ c.WellFormed := by
  exact ⟨fun h => ⟨parse_sound xs c h, parse_wellFormed xs c h⟩,
    fun ⟨he, hc⟩ => he ▸ parse_encode c hc⟩

/-- The number of input variables of `c` cannot exceed the encoded length of `c`,
since `varCount` is stored in unary inside `encode c`. -/
theorem varCount_le_length (c : Circuit) : c.varCount ≤ (encode c).length := by
  simp only [encode, List.length_append, unary_length]
  omega

/-- The number of gates in `c` cannot exceed the encoded length of `c`, since
the gate count is stored in unary inside `encode c`. -/
theorem gateCount_le_length (c : Circuit) : c.gates.length ≤ (encode c).length := by
  simp only [encode, List.length_append, unary_length]
  omega

/-- The output gate index of `c` cannot exceed the encoded length of `c`, since
`output` is stored in unary inside `encode c`. -/
theorem output_le_length (c : Circuit) : c.output ≤ (encode c).length := by
  simp only [encode, List.length_append, unary_length]
  omega

/-- The encoded length of any member gate `g ∈ gs` is bounded by the encoded
length of the gate list `gs`. -/
theorem gate_length_le_encodeGates (g : Gate) (gs : List Gate) (h : g ∈ gs) :
    (encodeGate g).length ≤ (encodeGates gs).length := by
  induction gs with
  | nil => simp at h
  | cons a gs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [encodeGates]
    · have hh := ih h
      simp only [encodeGates, List.flatMap_cons, List.length_append] at hh ⊢
      omega

/-- Every oracle gate in `c` takes at most `(encode c).length` input wires,
because its arity is encoded in unary inside `encodeGate`. -/
theorem oracle_argument_length_le (c : Circuit) (sources : List Nat)
    (h : Gate.oracle sources ∈ c.gates) : sources.length ≤ (encode c).length := by
  have hg := gate_length_le_encodeGates (.oracle sources) c.gates h
  simp only [encodeGate, List.length_append, unary_length] at hg
  simp only [encode, List.length_append, unary_length]
  omega

/-- The actual query word formed by looking up an oracle gate's `sources` in
`values` has length at most `(encode c).length`. -/
theorem oracle_query_length_le (c : Circuit) (sources : List Nat) (values : Word)
    (h : Gate.oracle sources ∈ c.gates) :
    (sources.map (lookup values)).length ≤ (encode c).length := by
  simpa using oracle_argument_length_le c sources h

/-- Combined encoding-size bounds for any successfully parsed circuit: variable
count, gate count, output index, and every oracle gate's argument count are all
bounded by the bit-length of the original input word `xs`. -/
theorem parsed_size_bounds (xs : Word) (c : Circuit) (h : parse xs = some c) :
    c.varCount ≤ xs.length ∧ c.gates.length ≤ xs.length ∧ c.output ≤ xs.length ∧
      ∀ sources : List Nat, Gate.oracle sources ∈ c.gates → sources.length ≤ xs.length := by
  rw [parse_sound xs c h]
  exact ⟨varCount_le_length c, gateCount_le_length c, output_le_length c,
    oracle_argument_length_le c⟩

end PNP.OracleCircuit

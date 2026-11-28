import PNP.OracleCircuit

/-! General size bounds for the concrete circuit syntax, including arbitrary
successfully parsed inputs. These are encoding bounds, not evaluation costs. -/
namespace PNP.OracleCircuit
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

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

theorem parse_eq_some_iff (xs : Word) (c : Circuit) :
    parse xs = some c ↔ xs = encode c ∧ c.WellFormed := by
  exact ⟨fun h => ⟨parse_sound xs c h, parse_wellFormed xs c h⟩,
    fun ⟨he, hc⟩ => he ▸ parse_encode c hc⟩

theorem varCount_le_length (c : Circuit) : c.varCount ≤ (encode c).length := by
  simp only [encode, List.length_append, unary_length]
  omega

theorem gateCount_le_length (c : Circuit) : c.gates.length ≤ (encode c).length := by
  simp only [encode, List.length_append, unary_length]
  omega

theorem output_le_length (c : Circuit) : c.output ≤ (encode c).length := by
  simp only [encode, List.length_append, unary_length]
  omega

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

theorem oracle_argument_length_le (c : Circuit) (sources : List Nat)
    (h : Gate.oracle sources ∈ c.gates) : sources.length ≤ (encode c).length := by
  have hg := gate_length_le_encodeGates (.oracle sources) c.gates h
  simp only [encodeGate, List.length_append, unary_length] at hg
  simp only [encode, List.length_append, unary_length]
  omega

/-- The actual query passed by an arbitrary oracle gate fits in the encoding. -/
theorem oracle_query_length_le (c : Circuit) (sources : List Nat) (values : Word)
    (h : Gate.oracle sources ∈ c.gates) :
    (sources.map (lookup values)).length ≤ (encode c).length := by
  simpa using oracle_argument_length_le c sources h

/-- All requested general format bounds hold on the original parsed string. -/
theorem parsed_size_bounds (xs : Word) (c : Circuit) (h : parse xs = some c) :
    c.varCount ≤ xs.length ∧ c.gates.length ≤ xs.length ∧ c.output ≤ xs.length ∧
      ∀ sources : List Nat, Gate.oracle sources ∈ c.gates → sources.length ≤ xs.length := by
  rw [parse_sound xs c h]
  exact ⟨varCount_le_length c, gateCount_le_length c, output_le_length c,
    oracle_argument_length_le c⟩

end PNP.OracleCircuit

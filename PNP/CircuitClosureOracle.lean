import PNP.HFSWordTable
import PNP.BoundedAcceptance
import PNP.OracleCircuitBounds
import PNP.OracleTapeMachine

/-!
# Primitive-Recursive Circuit-Closure Oracle `B*`

This module constructs the self-referential circuit-closure oracle `bstar` (`B*`)
together with the fuel-monotonicity and short-query congruence lemmas needed to
evaluate it by well-founded recursion on word length.

## Key constructions and theorems

1. **Deterministic fuel persistence (`run_halted`, `run_add`, `evalCode_mono`,
   `evalCode_unique`):** Once an `OracleTapeMachine` halts within fuel `t₁`,
   increasing the fuel budget preserves its output; hence any two halting runs on
   the same input and oracle agree.
2. **Computable circuit-SAT decision procedure (`satBool`, `satBool_iff_sat`,
   `satBool_primrec₂`):** Brute-forces all `2 ^ c.varCount` Boolean assignments
   to decide `OracleCircuit.Sat A` and proves primitive recursiveness whenever
   the underlying oracle family `A` is primitive recursive.
3. **Short-query congruence (`oracle_argument_length_lt`,
   `satBool_congr_short`):** Every oracle gate inside a parsed circuit `xs`
   queries a word strictly shorter than `xs.length`, so `satBool A xs` depends
   only on values of `A` on strictly shorter words.
4. **Course-of-values construction of `B*` (`bstarBits`, `bstar`, `bstar_def_eq`,
   `bstar_packet`):** Because `HFSWordTable.wordRank` is strictly increasing with
   word length, storing previously decided answers in a 1D bitset `bstarBits r`
   yields a primitive-recursive fixed point `bstar` satisfying, on every packet
   `BoundedAcceptance.encode (encodeTableNat S) x 0`,
   `bstar (packet S x) = satBool (finiteOracle bstar S) x`, and `false` on all
   words starting with `true` (reserving the `true :: z` namespace for finite
   extensions `S`).

**Scope boundary.** The evaluator `satBool` is an exponential-time denotational
decision procedure used only to define `bstar` and prove primitive recursiveness;
polynomial-time machine execution for `B*` and its finite extensions is
established in `CircuitClosureCollapse`.
-/
namespace PNP.CircuitClosureOracle
open PNP.OracleCircuit PNP.OracleTapeMachine PNP.HFSWordTable

/-! ## Deterministic Fuel Persistence for `OracleTapeMachine` -/

/-- A configuration already in a halting state remains fixed under any number of
additional transition steps `t`. -/
theorem run_halted (p : Program) (A : Word → Bool) (t : Nat) (s : Config) (b : Option Bool)
    (hm : machine p s = .halt b) : run p A t s = s := by
  cases t with | zero => rfl | succ _ => simp [run, hm]

/-- Running for `t + u` steps decomposes sequentially into `t` steps followed by
`u` steps from the intermediate configuration. -/
theorem run_add (p : Program) (A : Word → Bool) (t u : Nat) (s : Config) :
    run p A (t + u) s = run p A u (run p A t s) := by
  induction t generalizing s with
  | zero => simp [run]
  | succ t ih =>
    cases hm : machine p s with
    | halt b => rw [Nat.succ_add, run_halted p A _ s b hm, run_halted p A _ s b hm, run_halted p A u s b hm]
    | step d => simp only [Nat.succ_add, run, hm]; exact ih d
    | query q next => simp only [Nat.succ_add, run, hm]; exact ih (next (A q))

/-- Fuel monotonicity of `evalCode`: once program `e` halts with Boolean output
`b` within fuel `t₁`, it produces the same output at every larger fuel `t₂ ≥ t₁`. -/
theorem evalCode_mono {e : Nat} {A : Word → Bool} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h₁ : evalCode e A x t₁ = some b) : evalCode e A x t₂ = some b := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hle
  unfold evalCode OracleTapeMachine.evaluate OracleFuel.output at h₁ ⊢; rw [run_add]
  cases hm : machine (decodeProgram e) (run (decodeProgram e) A t₁ (initial x)) with
  | halt ob => rw [hm] at h₁; rwa [run_halted _ A u _ ob hm, hm]
  | step _ | query _ _ => rw [hm] at h₁; contradiction

/-- Output uniqueness of `evalCode`: if two runs of program `e` on the same
oracle `A` and input `x` both halt (possibly at different fuel bounds `t₁`, `t₂`),
they return the same Boolean result. -/
theorem evalCode_unique {e : Nat} {A : Word → Bool} {x : Word} {t₁ t₂ : Nat} {b₁ b₂ : Bool}
    (h₁ : evalCode e A x t₁ = some b₁) (h₂ : evalCode e A x t₂ = some b₂) : b₁ = b₂ := by
  rcases Nat.le_total t₁ t₂ with hle | hle
  · exact Option.some.inj ((evalCode_mono hle h₁).symm.trans h₂)
  · exact Option.some.inj (h₁.symm.trans (evalCode_mono hle h₂))

/-! ## Computable Circuit-SAT and Short-Query Congruence -/

-- Little-endian conversion between a Boolean assignment word and its index in
-- `[0, 2^z.length)`, inverting `FreshBlock.bits`.
private def ofBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

private theorem ofBits_lt_pow (z : Word) : ofBits z < 2 ^ z.length := by
  induction z with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    have h2 : 2 * ofBits bs + 1 < 2 ^ bs.length * 2 := by
      rw [Nat.two_mul, Nat.mul_two, Nat.add_assoc]; exact Nat.add_lt_add_of_lt_of_le ih (Nat.succ_le_of_lt ih)
    rw [List.length_cons, Nat.pow_succ, ofBits]; cases b
    · simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using Nat.lt_trans (Nat.lt_succ_self _) h2
    · simpa only [↓reduceIte, Nat.add_comm 1] using h2

private theorem bits_ofBits (z : Word) : FreshBlock.bits z.length (ofBits z) = z := by
  induction z with
  | nil => rfl
  | cons b bs ih =>
    simp only [FreshBlock.bits, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]; congr 1
    · cases b <;> simp [ofBits]
    · refine (List.map_congr_left fun i _ => ?_).trans ih
      simp only [Function.comp_apply, ofBits, Nat.testBit_succ]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      · rw [Nat.mul_div_right _ Nat.zero_lt_two]
      · rw [Nat.add_mul_div_left _ _ Nat.zero_lt_two, Nat.zero_add]

/-- Computable Boolean decision procedure for `OracleCircuit.Sat A`: parses `xs`
as a well-formed circuit `c` and searches all `2 ^ c.varCount` Boolean
assignments, returning `false` on malformed encodings. -/
def satBool (A : Word → Bool) (xs : Word) : Bool :=
  match OracleCircuit.parse xs with
  | none => false
  | some c => (List.range (2 ^ c.varCount)).any fun j => OracleCircuit.evaluate A c (FreshBlock.bits c.varCount j)

/-- Correctness of `satBool`: `satBool A xs = true` iff `xs` encodes a
satisfiable oracle circuit relative to `A`. -/
theorem satBool_iff_sat (A : Word → Bool) (xs : Word) : satBool A xs = true ↔ OracleCircuit.Sat A xs := by
  unfold satBool OracleCircuit.Sat OracleCircuit.Satisfiable
  cases hp : OracleCircuit.parse xs with
  | none => simp
  | some c =>
    simp only [List.any_eq_true, List.mem_range]
    exact ⟨by rintro ⟨j, _, hev⟩; exact ⟨c, rfl, _, FreshBlock.bits_length _ _, hev⟩,
      by rintro ⟨_, hc, z, hz, hev⟩; cases hc; rw [← hz]; exact ⟨ofBits z, ofBits_lt_pow z, (congrArg (OracleCircuit.evaluate A c) (bits_ofBits z)).trans hev⟩⟩

/-- Strict query-length bound: every oracle gate in a parsed circuit `xs` takes
strictly fewer argument wires than the bit length of `xs`. This ensures that
evaluating `satBool` on `xs` only queries strictly shorter words, making the
self-referential definition of `bstar` well-founded. -/
theorem oracle_argument_length_lt {xs : Word} {c : Circuit} (hp : OracleCircuit.parse xs = some c)
    {sources : List Nat} (h : Gate.oracle sources ∈ c.gates) : sources.length < xs.length := by
  rw [OracleCircuit.parse_sound xs c hp]
  have hg := OracleCircuit.gate_length_le_encodeGates (.oracle sources) c.gates h
  simp only [encodeGate, List.length_append, unary_length] at hg
  simp only [OracleCircuit.encode, List.length_append, unary_length]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self sources.length)
    (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hg (Nat.le_add_left _ _))))

/-- Gate-list evaluation depends only on oracle values at query lengths strictly
below any upper bound `L` on the arities of oracle gates in `gs`. -/
theorem evalGates_congr_short {A B : Word → Bool} (z : Word) (gs : List Gate) (vs : Word) {L : Nat}
    (hgs : ∀ sources, Gate.oracle sources ∈ gs → sources.length < L)
    (hAB : ∀ q : Word, q.length < L → A q = B q) : evalGates A z gs vs = evalGates B z gs vs := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih =>
    have hg : g.eval A z vs = g.eval B z vs := by
      cases g with
      | oracle sources => simpa [Gate.eval] using hAB _ (by simpa using hgs sources List.mem_cons_self)
      | _ => rfl
    simpa only [evalGates, hg] using ih _ fun s hs => hgs s (List.mem_cons_of_mem _ hs)

/-- Short-query congruence for `satBool`: two oracles `A` and `B` that agree on
all words strictly shorter than `xs` yield the same `satBool` value on `xs`. -/
theorem satBool_congr_short {A B : Word → Bool} {xs : Word}
    (hAB : ∀ q : Word, q.length < xs.length → A q = B q) : satBool A xs = satBool B xs := by
  unfold satBool; cases hp : OracleCircuit.parse xs with
  | none => rfl
  | some c =>
    dsimp only; congr 1; funext j
    exact congrArg (fun vs => OracleCircuit.lookup vs c.output)
      (evalGates_congr_short _ c.gates [] (fun _ hs => oracle_argument_length_lt hp hs) hAB)

/-! ## Primitive-Recursive Circuit Parser, Evaluator, and `B*` History -/

-- Tuple encodings of `Gate` and `Circuit` using only `Nat`/`List`/`Prod` so
-- Mathlib's `Primcodable` instances apply directly without a custom `Primcodable`
-- instance on `Gate` or `Circuit`.
private abbrev GateT := Nat × (Nat × (Nat × List Nat))
private abbrev CircuitT := Nat × (List GateT × Nat)

private def ofGate : Gate → GateT
  | .falsum => (0, 0, 0, []) | .verum => (1, 0, 0, []) | .input i => (2, i, 0, [])
  | .neg i => (3, i, 0, []) | .conj i j => (4, i, j, []) | .oracle is => (5, 0, 0, is)

private def ofCircuit (c : Circuit) : CircuitT := (c.varCount, c.gates.map ofGate, c.output)

private def iterParse {α : Type*} (step : Word → Option (α × Word)) (n : Nat) (xs : Word) : Option (List α × Word) :=
  ((fun st : Option (List α × Word) => st.bind fun p => (step p.2).map fun q => (p.1 ++ [q.1], q.2))^[n]) (some ([], xs))

section PrimrecCCO
open Primrec

private theorem iterParse_primrec {α : Type*} [Primcodable α] {step : Word → Option (α × Word)}
    (hs : Primrec step) : Primrec₂ (iterParse step) :=
  nat_iterate fst (option_some.comp ((const ([] : List α)).pair snd))
    ((option_bind Primrec.id (option_map (hs.comp (snd.comp snd))
      ((list_append.comp (fst.comp (snd.comp fst)) (list_cons.comp (fst.comp snd) (const []))).pair (snd.comp snd)).to₂).to₂).comp snd).to₂

private theorem iterParse_spec {α β : Type*} (step : Word → Option (α × Word)) (orig : Word → Option (β × Word))
    (f : β → α) (heq : ∀ xs, step xs = (orig xs).map fun p => (f p.1, p.2))
    (recP : Nat → Word → Option (List β × Word)) (h0 : ∀ xs, recP 0 xs = some ([], xs))
    (hS : ∀ n xs, recP (n + 1) xs = (orig xs).bind fun p => (recP n p.2).map fun q => (p.1 :: q.1, q.2))
    (n : Nat) (xs : Word) : iterParse step n xs = (recP n xs).map fun r => (r.1.map f, r.2) := by
  let F (st : Option (List α × Word)) := st.bind fun p => (step p.2).map fun q => (p.1 ++ [q.1], q.2)
  have hnone : ∀ k, F^[k] none = none := fun k => by
    induction k with | zero => rfl | succ k ih => simp [Function.iterate_succ_apply, F, ih]
  suffices ∀ k acc ys, F^[k] (some (acc, ys)) = (recP k ys).map fun r => (acc ++ r.1.map f, r.2) by
    simpa [iterParse, F] using this n [] xs
  intro k; induction k with
  | zero => intro acc ys; simp [h0]
  | succ k ih =>
    intro acc ys; rw [Function.iterate_succ_apply, hS]; dsimp only [F]; rw [Option.bind_some, heq ys]
    rcases orig ys with _ | ⟨b, tail⟩
    · simpa [F] using hnone k
    · simp only [Option.map_some, Option.bind_some]; rw [ih (acc ++ [f b]) tail]; cases recP k tail <;> simp [List.append_assoc]

private theorem parseFields_primrec : Primrec₂ parseFields :=
  Primrec₂.of_eq (iterParse_primrec BoundedAcceptance.parseUnary_primrec) fun n xs => by
    have h := iterParse_spec parseUnary parseUnary id (fun w => by cases parseUnary w <;> rfl)
      parseFields (fun _ => rfl) (fun m w => by
        simp only [parseFields, Option.bind_eq_bind]; cases parseUnary w <;> simp [Option.map_eq_bind]) n xs
    simpa using h

private def parseGateT (xs : Word) : Option (GateT × Word) :=
  if xs.take 3 = [false, false, false] then some ((0, 0, 0, []), xs.drop 3)
  else if xs.take 3 = [false, false, true] then some ((1, 0, 0, []), xs.drop 3)
  else if xs.take 3 = [false, true, false] then (parseUnary (xs.drop 3)).map fun q => ((2, q.1, 0, []), q.2)
  else if xs.take 3 = [false, true, true] then (parseUnary (xs.drop 3)).map fun q => ((3, q.1, 0, []), q.2)
  else if xs.take 3 = [true, false, false] then
    (parseUnary (xs.drop 3)).bind fun q1 => (parseUnary q1.2).map fun q2 => ((4, q1.1, q2.1, []), q2.2)
  else if xs.take 3 = [true, false, true] then
    (parseUnary (xs.drop 3)).bind fun q1 => (parseFields q1.1 q1.2).map fun q2 => ((5, 0, 0, q2.1), q2.2)
  else none

private theorem parseGateT_eq (xs : Word) : parseGateT xs = (parseGate xs).map fun p => (ofGate p.1, p.2) := by
  rcases xs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, rest⟩⟩⟩
  · rfl
  · cases b0 <;> rfl
  · cases b0 <;> cases b1 <;> rfl
  · delta parseGateT parseGate
    simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
    cases b0 <;> cases b1 <;> cases b2 <;> try rfl
    · (conv_lhs => whnf); (conv_rhs => arg 2; whnf); rcases parseUnary rest with _ | ⟨_, _⟩ <;> rfl
    · (conv_lhs => whnf); (conv_rhs => arg 2; whnf); rcases parseUnary rest with _ | ⟨_, _⟩ <;> rfl
    · (conv_lhs => whnf); (conv_rhs => arg 2; whnf)
      rcases parseUnary rest with _ | ⟨_, r1⟩; · rfl
      dsimp only [Option.bind_some, Bind.bind, Option.bind]; rcases parseUnary r1 with _ | ⟨_, _⟩ <;> rfl
    · (conv_lhs => whnf); (conv_rhs => arg 2; whnf)
      rcases parseUnary rest with _ | ⟨i, r1⟩; · rfl
      dsimp only [Option.bind_some, Bind.bind, Option.bind]; rcases parseFields i r1 with _ | ⟨_, _⟩ <;> rfl

private theorem parseGateT_primrec : Primrec parseGateT := by
  have mkG : Primrec (fun t : (Nat × Nat) × (Nat × List Nat) => (t.1.1, t.1.2, t.2.1, t.2.2)) :=
    (fst.comp fst).pair ((snd.comp fst).pair ((fst.comp snd).pair (snd.comp snd)))
  have htake := list_take.comp (const 3) (Primrec.id (α := Word))
  have hdrop := list_drop.comp (const 3) (Primrec.id (α := Word))
  have hpu := BoundedAcceptance.parseUnary_primrec.comp hdrop
  have hb (k : Nat) := option_map hpu ((mkG.comp (((const k).pair (fst.comp snd)).pair (const (0, ([] : List Nat))))).pair (snd.comp snd)).to₂
  have hb4 := option_bind hpu (option_map (BoundedAcceptance.parseUnary_primrec.comp (snd.comp snd))
    ((mkG.comp (((const 4).pair (fst.comp (snd.comp fst))).pair ((fst.comp snd).pair (const ([] : List Nat))))).pair (snd.comp snd)).to₂).to₂
  have hb5 := option_bind hpu (option_map (parseFields_primrec.comp (fst.comp snd) (snd.comp snd))
    ((mkG.comp ((const (5, 0)).pair ((const 0).pair (fst.comp snd)))).pair (snd.comp snd)).to₂).to₂
  exact Primrec.ite (Primrec.eq.comp htake (const [false, false, false])) (option_some.comp ((const (0, 0, 0, ([] : List Nat))).pair hdrop))
    (Primrec.ite (Primrec.eq.comp htake (const [false, false, true])) (option_some.comp ((const (1, 0, 0, ([] : List Nat))).pair hdrop))
    (Primrec.ite (Primrec.eq.comp htake (const [false, true, false])) (hb 2) (Primrec.ite (Primrec.eq.comp htake (const [false, true, true])) (hb 3)
    (Primrec.ite (Primrec.eq.comp htake (const [true, false, false])) hb4 (Primrec.ite (Primrec.eq.comp htake (const [true, false, true])) hb5 (const none))))))

private def parseGatesT (n : Nat) (xs : Word) : Option (List GateT × Word) := iterParse parseGateT n xs

private theorem parseGatesT_eq (n : Nat) (xs : Word) :
    parseGatesT n xs = (parseGates n xs).map fun r => (r.1.map ofGate, r.2) :=
  iterParse_spec parseGateT parseGate ofGate parseGateT_eq parseGates (fun _ => rfl)
    (fun _ w => by simp only [parseGates, Option.bind_eq_bind]; cases parseGate w <;> simp [Option.map_eq_bind]) n xs

private theorem parseGatesT_primrec : Primrec₂ parseGatesT := iterParse_primrec parseGateT_primrec

private def gateValidT (vc pr : Nat) (g : GateT) : Bool :=
  if g.1 = 0 ∨ g.1 = 1 then true else if g.1 = 2 then decide (g.2.1 < vc)
  else if g.1 = 3 then decide (g.2.1 < pr) else if g.1 = 4 then decide (g.2.1 < pr ∧ g.2.2.1 < pr)
  else decide (∀ k < g.2.2.2.length, g.2.2.2.getD k 0 < pr)

private theorem gateValidT_ofGate (vc pr : Nat) (g : Gate) : gateValidT vc pr (ofGate g) = g.valid vc pr := by
  cases g with
  | falsum | verum => rfl
  | input _ | neg _ | conj _ _ => dsimp [gateValidT, ofGate, Gate.valid]
  | oracle is =>
    dsimp [gateValidT, ofGate, Gate.valid]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, List.all_eq_true]
    exact ⟨fun h x hx => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx; simpa [List.getD_eq_getElem?_getD, hk] using h k hk,
      fun h k hk => by simpa [List.getD_eq_getElem?_getD, hk] using h is[k] (List.getElem_mem hk)⟩

private theorem gateValidT_primrec : Primrec (fun t : Nat × (Nat × GateT) => gateValidT t.1 t.2.1 t.2.2) := by
  have p_g : Primrec (fun t : Nat × (Nat × GateT) => t.2.2) := snd.comp snd
  have p_tag := fst.comp p_g; have p_i := fst.comp (snd.comp p_g)
  have p_j := fst.comp (snd.comp (snd.comp p_g)); have p_is := snd.comp (snd.comp (snd.comp p_g))
  have p_pr : Primrec (fun t : Nat × (Nat × GateT) => t.2.1) := fst.comp snd
  have hall : Primrec (fun p : Nat × List Nat => decide (∀ k < p.2.length, p.2.getD k 0 < p.1)) :=
    (PrimrecPred.forall_lt' (list_length.comp snd) (PrimrecRel.mk (nat_lt.comp ((list_getD 0).comp (snd.comp fst) snd) (fst.comp fst)))).decide
  exact (Primrec.ite ((Primrec.eq.comp p_tag (const 0)).or (Primrec.eq.comp p_tag (const 1))) (const true)
    (Primrec.ite (Primrec.eq.comp p_tag (const 2)) (nat_lt.comp p_i fst).decide
    (Primrec.ite (Primrec.eq.comp p_tag (const 3)) (nat_lt.comp p_i p_pr).decide
    (Primrec.ite (Primrec.eq.comp p_tag (const 4)) ((nat_lt.comp p_i p_pr).and (nat_lt.comp p_j p_pr)).decide
      (hall.comp (p_pr.pair p_is)))))).of_eq fun ⟨_, _, _, _, _, _⟩ => by simp only [gateValidT, Bool.decide_and]

private def wellFormedT (c : CircuitT) : Bool :=
  decide (c.2.2 < c.2.1.length ∧ ∀ i < c.2.1.length, gateValidT c.1 i (c.2.1.getD i (0, 0, 0, [])) = true)

private theorem wellFormedT_ofCircuit (c : Circuit) : wellFormedT (ofCircuit c) = decide c.WellFormed := by
  unfold wellFormedT ofCircuit Circuit.WellFormed; apply decide_eq_decide.mpr; simp only [List.length_map]
  exact ⟨fun ⟨ho, hg⟩ => ⟨ho, fun i => by simpa [List.getD_eq_getElem?_getD, i.isLt, gateValidT_ofGate] using hg i.val i.isLt⟩,
    fun ⟨ho, hg⟩ => ⟨ho, fun i hi => by simpa [List.getD_eq_getElem?_getD, hi, gateValidT_ofGate] using hg ⟨i, hi⟩⟩⟩

private theorem wellFormedT_primrec : Primrec wellFormedT := by
  have p_gs : Primrec (fun c : CircuitT => c.2.1) := fst.comp snd
  have hg := (list_getD (0, 0, 0, ([] : List Nat))).comp (p_gs.comp fst) snd
  exact ((nat_lt.comp (snd.comp snd) (list_length.comp p_gs)).and
    (PrimrecPred.forall_lt' (list_length.comp p_gs)
      (PrimrecRel.mk (Primrec.eq.comp (gateValidT_primrec.comp ((fst.comp fst).pair (snd.pair hg))) (const true))))).decide

private def parseCircuitT (xs : Word) : Option CircuitT :=
  (parseUnary xs).bind fun p1 => (parseUnary p1.2).bind fun p2 => (parseUnary p2.2).bind fun p3 =>
  (parseGatesT p2.1 p3.2).bind fun p4 =>
  if p4.2 = [] ∧ wellFormedT (p1.1, p4.1, p3.1) = true then some (p1.1, p4.1, p3.1) else none

private theorem parseCircuitT_eq (xs : Word) : parseCircuitT xs = (OracleCircuit.parse xs).map ofCircuit := by
  unfold parseCircuitT OracleCircuit.parse parseRaw
  rcases parseUnary xs with _ | ⟨vc, t1⟩; · rfl
  simp only [Option.bind_eq_bind, Option.bind_some]; rcases parseUnary t1 with _ | ⟨ng, t2⟩; · rfl
  simp only [Option.bind_some]; rcases parseUnary t2 with _ | ⟨out, t3⟩; · rfl
  simp only [Option.bind_some, parseGatesT_eq]; rcases parseGates ng t3 with _ | ⟨gs, rest⟩; · rfl
  by_cases hr : rest = []
  · subst hr; have hwf := wellFormedT_ofCircuit ⟨vc, gs, out⟩; simp only [ofCircuit] at hwf; simp [hwf, ofCircuit]
  · simp [hr]

private theorem parseCircuitT_primrec : Primrec parseCircuitT := by
  have h1 := option_bind BoundedAcceptance.parseUnary_primrec
    (option_map (BoundedAcceptance.parseUnary_primrec.comp (snd.comp snd)) ((fst.comp (snd.comp fst)).pair snd).to₂).to₂
  have h2 := option_bind h1 (option_map (BoundedAcceptance.parseUnary_primrec.comp (snd.comp (snd.comp snd)))
    ((((fst.comp (snd.comp fst)).pair ((fst.comp (snd.comp (snd.comp fst))).pair (fst.comp snd)))).pair (snd.comp snd)).to₂).to₂
  have hmk : Primrec (fun r : ((Nat × (Nat × Nat)) × Word) × (List GateT × Word) => (r.1.1.1, r.2.1, r.1.1.2.2)) :=
    (fst.comp (fst.comp fst)).pair ((fst.comp snd).pair (snd.comp (snd.comp (fst.comp fst))))
  exact (option_bind h2 (option_bind (parseGatesT_primrec.comp (fst.comp (snd.comp (fst.comp snd))) (snd.comp snd))
    (Primrec.ite ((Primrec.eq.comp (snd.comp snd) (const [])).and
        (Primrec.eq.comp (wellFormedT_primrec.comp (hmk.comp ((snd.comp fst).pair snd))) (const true)))
      (option_some.comp (hmk.comp ((snd.comp fst).pair snd))) (const none)).to₂).to₂).of_eq fun xs => by
    unfold parseCircuitT; rcases parseUnary xs with _ | p1; · rfl
    simp only [Option.bind_some]; rcases parseUnary p1.2 with _ | p2; · rfl
    simp only [Option.map_some, Option.bind_some]; cases parseUnary p2.2 <;> simp

private def evalGateT (A : Word → Bool) (z vs : Word) (g : GateT) : Bool :=
  if g.1 = 0 then false else if g.1 = 1 then true else if g.1 = 2 then OracleCircuit.lookup z g.2.1
  else if g.1 = 3 then !(OracleCircuit.lookup vs g.2.1)
  else if g.1 = 4 then OracleCircuit.lookup vs g.2.1 && OracleCircuit.lookup vs g.2.2.1
  else A (g.2.2.2.map (OracleCircuit.lookup vs))

private def evaluateT (A : Word → Bool) (c : CircuitT) (z : Word) : Bool :=
  OracleCircuit.lookup (c.2.1.foldl (fun vs g => vs ++ [evalGateT A z vs g]) []) c.2.2

private theorem evaluateT_ofCircuit (A : Word → Bool) (c : Circuit) (z : Word) :
    evaluateT A (ofCircuit c) z = OracleCircuit.evaluate A c z := by
  unfold evaluateT OracleCircuit.evaluate ofCircuit
  suffices ∀ (gs : List Gate) (vs : Word),
      (gs.map ofGate).foldl (fun acc g => acc ++ [evalGateT A z acc g]) vs = evalGates A z gs vs by rw [this]
  intro gs; induction gs with
  | nil => intro _; rfl
  | cons g gs ih =>
    intro vs; have hg : evalGateT A z vs (ofGate g) = g.eval A z vs := by cases g <;> rfl
    simp only [List.map_cons, List.foldl_cons, evalGates, hg]; exact ih _

/-- Parametric primitive recursiveness of `satBool`: if a family of oracles
`A : α → Word → Bool` is primitive recursive in both arguments, then
`(a, xs) ↦ satBool (A a) xs` is primitive recursive. -/
theorem satBool_primrec₂ {α : Type*} [Primcodable α] {A : α → Word → Bool}
    (hA : Primrec₂ A) : Primrec₂ (fun a xs => satBool (A a) xs) := by
  have hlk : Primrec₂ OracleCircuit.lookup := option_getD.comp list_getElem? (const false)
  have hmap := list_map (α := Word × List Nat) snd (hlk.comp (fst.comp fst) snd).to₂
  have hgate : Primrec (fun t : α × (Word × (Word × GateT)) => evalGateT (A t.1) t.2.1 t.2.2.1 t.2.2.2) := by
    have p_vs : Primrec (fun t : α × (Word × (Word × GateT)) => t.2.2.1) := fst.comp (snd.comp snd)
    have p_g : Primrec (fun t : α × (Word × (Word × GateT)) => t.2.2.2) := snd.comp (snd.comp snd)
    have p_tag := fst.comp p_g; have p_i := fst.comp (snd.comp p_g)
    exact Primrec.ite (Primrec.eq.comp p_tag (const 0)) (const false) (Primrec.ite (Primrec.eq.comp p_tag (const 1)) (const true)
      (Primrec.ite (Primrec.eq.comp p_tag (const 2)) (hlk.comp (fst.comp snd) p_i)
      (Primrec.ite (Primrec.eq.comp p_tag (const 3)) (Primrec.not.comp (hlk.comp p_vs p_i))
      (Primrec.ite (Primrec.eq.comp p_tag (const 4)) (Primrec.and.comp (hlk.comp p_vs p_i) (hlk.comp p_vs (fst.comp (snd.comp (snd.comp p_g)))))
        (hA.comp fst (hmap.comp (p_vs.pair (snd.comp (snd.comp (snd.comp p_g))))))))))
  have heval : Primrec (fun t : α × (CircuitT × Word) => evaluateT (A t.1) t.2.1 t.2.2) :=
    hlk.comp (list_foldl (fst.comp (snd.comp (fst.comp snd))) (const ([] : Word))
        (list_append.comp (fst.comp snd) (list_cons.comp (hgate.comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd))) (const []))).to₂)
      (snd.comp (snd.comp (fst.comp snd)))
  have hany : Primrec (fun q : α × CircuitT => decide (∃ j < 2 ^ q.2.1, evaluateT (A q.1) q.2 (FreshBlock.bits q.2.1 j) = true)) :=
    (PrimrecPred.exists_lt' (ClockedDiagonal.pow_primrec.comp (const 2) (fst.comp snd))
      (PrimrecRel.mk (Primrec.eq.comp (heval.comp ((fst.comp fst).pair ((snd.comp fst).pair (FreshBlock.bits_primrec.comp (fst.comp (snd.comp fst)) snd)))) (const true)))).decide
  refine (option_casesOn (parseCircuitT_primrec.comp snd) (const false) (hany.comp ((fst.comp fst).pair snd)).to₂).of_eq fun ⟨a, xs⟩ => ?_
  dsimp only [satBool]; rw [parseCircuitT_eq]
  cases OracleCircuit.parse xs with
  | none => rfl
  | some c =>
    dsimp only [Option.map_some, ofCircuit]; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq, List.any_eq_true, List.mem_range]
    exact exists_congr fun j => and_congr_right fun _ => by rw [← evaluateT_ofCircuit (A a) c]; rfl

/-- Unary specialization of `satBool_primrec₂`: `satBool A` is primitive
recursive whenever the fixed oracle `A` is primitive recursive. -/
theorem satBool_primrec {A : Word → Bool} (hA : Primrec A) : Primrec (satBool A) :=
  (satBool_primrec₂ (α := Unit) (hA.comp snd).to₂).comp (const ()) Primrec.id

/-- Single-step decision rule at dyadic rank `r` given the accumulated bitset
history `prev` for all strictly smaller ranks: evaluates `satBool` relative to
`prev ∪ table(e)` on packets `(e, x, 0)` and returns `false` on all other words. -/
def bstarStep (r prev : Nat) : Bool :=
  match BoundedAcceptance.parse (wordUnrank r) with
  | some (e, x, 0) => satBool (fun q => prev.testBit (wordRank q) || tableMemNat e q) x
  | _ => false

/-- `bstarStep` is primitive recursive in `(r, prev)`. -/
theorem bstarStep_primrec : Primrec₂ bstarStep := by
  have hsat := satBool_primrec₂ (α := Nat × Nat) (A := fun pe q => pe.1.testBit (wordRank q) || tableMemNat pe.2 q)
    (Primrec.or.comp (FreshBlock.testBit_primrec.comp (fst.comp fst) (wordRank_primrec.comp snd)) (tableMemNat_primrec.comp (snd.comp fst) snd))
  have hbody := Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp (snd (α := Nat × Nat) (β := Nat × Word × Nat)))) (const 0))
    (hsat.comp ((snd.comp fst).pair (fst.comp snd)) (fst.comp (snd.comp snd))) (const false)
  exact (option_casesOn (BoundedAcceptance.parse_primrec.comp (wordUnrank_primrec.comp fst)) (const false) hbody.to₂).of_eq fun ⟨r, prev⟩ => by
    unfold bstarStep; rcases BoundedAcceptance.parse (wordUnrank r) with _ | ⟨e, x, _ | s⟩
    · rfl
    · simp only [↓reduceIte]
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]

/-- Computable 1D bitset history `bstarBits r`, whose bit `i < r` records the
answer of `bstar` on `wordUnrank i`. -/
def bstarBits : Nat → Nat
  | 0 => 0
  | r + 1 => let prev := bstarBits r; if bstarStep r prev then hfsInsertNat r prev else prev

/-- The history prefix function `bstarBits` is primitive recursive. -/
theorem bstarBits_primrec : Primrec bstarBits := by
  have p1 : Primrec (fun p : Nat × (Nat × Nat) => p.2.1) := fst.comp snd
  have p2 : Primrec (fun p : Nat × (Nat × Nat) => p.2.2) := snd.comp snd
  have hstep := (cond (bstarStep_primrec.comp p1 p2) (hfsInsertNat_primrec.comp p1 p2) p2).of_eq fun _ => Bool.cond_eq_ite _ _ _
  exact (nat_rec' Primrec.id (const 0) hstep.to₂).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (let prev := Nat.rec 0 (fun m IH => if bstarStep m IH then hfsInsertNat m IH else IH) n
        if bstarStep n prev then hfsInsertNat n prev else prev) = _
      have ih' : Nat.rec 0 (fun m IH => if bstarStep m IH then hfsInsertNat m IH else IH) n = bstarBits n := ih
      rw [ih']; rfl

end PrimrecCCO

/-! ## Fixed-Point Characterization of `B*` -/

/-- Bitwise specification of `hfsInsertNat`: inserting rank `r` into bitset `s`
sets bit `r` to `true` and leaves every other bit unchanged. -/
theorem testBit_hfsInsertNat (r s i : Nat) :
    (hfsInsertNat r s).testBit i = (decide (i = r) || s.testBit i) := by
  apply Bool.eq_iff_iff.mpr
  have hmem (u m : Nat) : m.testBit u = true ↔ (u : Nat) ∈ (m : Nat) := by
    rw [FFL.FirstOrder.Arithmetic.Bootstrapping.nat_mem_iff, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  rw [Bool.or_eq_true, decide_eq_true_eq, hmem, hmem, hfsInsertNat_eq_insert]; simp

/-- `bstarBits r` only sets bits strictly below `r`, so `bstarBits r < 2 ^ r`. -/
theorem bstarBits_lt_pow (r : Nat) : bstarBits r < 2 ^ r := by
  induction r with
  | zero => exact Nat.zero_lt_one
  | succ r ih =>
    have h2 := Nat.mul_two (2 ^ r) ▸ Nat.lt_add_right (2 ^ r) ih
    simp only [bstarBits, Nat.pow_succ]; split
    · rw [hfsInsertNat]; split
      · exact h2
      · exact Nat.mul_two (2 ^ r) ▸ Nat.add_lt_add_right ih (2 ^ r)
    · exact h2

/-- Bit `r` of `bstarBits (r + 1)` equals the step result `bstarStep r (bstarBits r)`. -/
theorem bstarBits_testBit_self (r : Nat) : (bstarBits (r + 1)).testBit r = bstarStep r (bstarBits r) := by
  have hfalse : (bstarBits r).testBit r = false := Nat.testBit_eq_false_of_lt (bstarBits_lt_pow r)
  simp only [bstarBits]; cases hb : bstarStep r (bstarBits r) <;> simp [testBit_hfsInsertNat, hfalse]

/-- Stability of previously decided bits: for every `i < R`, bit `i` of
`bstarBits R` matches its finalized value in `bstarBits (i + 1)`. -/
theorem bstarBits_testBit_lt {i R : Nat} (h : i < R) :
    (bstarBits R).testBit i = (bstarBits (i + 1)).testBit i := by
  induction R with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ R ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
    · have hstep : (bstarBits (R + 1)).testBit i = (bstarBits R).testBit i := by
        simp only [bstarBits]; split <;> simp [testBit_hfsInsertNat, Nat.ne_of_lt hlt]
      exact hstep.trans (ih hlt)
    · rfl

/-- Primitive-recursive circuit-closure oracle `B*`, read directly from bit
`wordRank y` of the history prefix `bstarBits (wordRank y + 1)`. -/
def bstar (y : Word) : Bool := (bstarBits (wordRank y + 1)).testBit (wordRank y)

/-- `bstar` is primitive recursive. -/
theorem bstar_primrec : Primrec bstar :=
  FreshBlock.testBit_primrec.comp (bstarBits_primrec.comp (Primrec.succ.comp wordRank_primrec)) wordRank_primrec

/-- Defining fixed-point equation of `bstar`: on every packet `(e, x, 0)`,
`bstar y` decides `satBool` relative to `bstar ∪ table(e)` on `x`, and returns
`false` on all other words. Well-foundedness follows because `x` is strictly
shorter than `y` and `satBool` only queries words strictly shorter than `x`. -/
theorem bstar_def_eq (y : Word) :
    bstar y = match BoundedAcceptance.parse y with
      | some (e, x, 0) => satBool (fun q => bstar q || tableMemNat e q) x
      | _ => false := by
  rw [bstar, bstarBits_testBit_self, bstarStep, wordUnrank_wordRank]
  rcases hp : BoundedAcceptance.parse y with _ | ⟨e, x, _ | s⟩
  · rfl
  -- Any oracle gate inside `x` queries a word `q` with `|q| < |x| < |y|`, so
  -- `wordRank q < wordRank y` and `bstarBits (wordRank y)` already matches `bstar`.
  · have hxy : x.length < y.length := by
      rw [BoundedAcceptance.parse_sound y e x 0 hp, BoundedAcceptance.encode_length, Nat.add_zero, Nat.two_mul]
      exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)) (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 3))
    exact satBool_congr_short fun q hqx => by
      have hr : wordRank q < wordRank y := wordRank_lt_of_length_lt (Nat.lt_trans hqx hxy)
      rw [bstarBits_testBit_lt hr, bstar]
  · rfl

/-- `bstar` vanishes on the entire `true :: z` query subspace reserved for finite
oracle extensions. -/
@[simp] theorem bstar_prefix_one (z : Word) : bstar (true :: z) = false := by rw [bstar_def_eq]; simp
/-- `bstar` returns `false` on the empty word `[]`. -/
@[simp] theorem bstar_empty : bstar [] = false := by rw [bstar_def_eq]; simp
/-- `bstar` returns `false` on any word that fails to parse as a
`BoundedAcceptance` packet. -/
theorem bstar_malformed {y : Word} (h : BoundedAcceptance.parse y = none) : bstar y = false := by rw [bstar_def_eq, h]

/-- Packet readout identity: querying `bstar` at the packet encoded for finite
table `S` and circuit `x` returns `satBool (finiteOracle bstar S) x`. -/
@[simp] theorem bstar_packet (S : List Word) (x : Word) :
    bstar (BoundedAcceptance.encode (encodeTableNat S) x 0) = satBool (OracleTapeMachine.finiteOracle bstar S) x := by
  rw [bstar_def_eq, BoundedAcceptance.parse_encode]
  exact congrArg (fun A => satBool A x) (funext fun q => by simp [OracleTapeMachine.finiteOracle, tableMemNat_encodeTableNat])

end PNP.CircuitClosureOracle

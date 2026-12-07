import PNP.BinaryMachine
import PNP.OracleFiniteSchedule

/-!
# Reserved-prefix bounded-acceptance language and oracle family

This module defines a concrete baseline language `baseline : Word → Bool` on
the `false`-prefixed half of binary words: valid packets have the form
`0 U(e) U(|x|) x U(s)` (`encode e x s`), and `baseline` accepts iff the coded
binary Turing machine `e` halts with `some true` on input `x` within `2^s`
transitions (`BinaryMachine.evalCode e x (2 ^ s) = some true`). Every empty,
`true`-prefixed, or syntactically malformed word is rejected.

Because `baseline` is identically `false` on `true`-prefixed words and primitive
recursive (`baseline_primrec`), instantiating `PNP.OracleFiniteSchedule` with
`baseline` yields a primitive-recursive finite-support oracle family `family p`
that preserves every `baseline` query (`family_encode`), agrees with `baseline`
on all inputs of length `≤ p` (`family_prefix`), and defeats all clocked
oracle-machine candidates with index `< p` (`family_defeats_program_and_bound`).

Scope note: the codec and membership decision procedure are proved primitive
recursive here; this module makes no claim that `BinaryMachine.evalCode` runs
in polynomial time on a universal simulator.
-/
namespace PNP.BoundedAcceptance
open PNP.OracleCircuit
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

/-- Decoded bounded-acceptance query `(e, x, s)`: numerical program code `e`,
binary input word `x`, and log-clock parameter `s` (for step budget `2^s`). -/
abbrev Packet := Nat × Word × Nat

/-- Encode `(e, x, s)` as `0 U(e) U(|x|) x U(s)` with leading tag `false` so
valid packets are disjoint from the `true`-prefixed finite-insertion domain.
Uses the unchanged numerical program index `e`. -/
def encode (e : Nat) (x : Word) (s : Nat) : Word :=
  false :: (unary e ++ unary x.length ++ x ++ unary s)

/-- Exact suffix parser for `x ++ unary s` given expected payload length `n`:
both truncated inputs (`xs.length < n`) and trailing garbage (`rest ≠ []`) fail. -/
def parseBody (n : Nat) (xs : Word) : Option (Word × Nat) := do
  let (s, rest) ← parseUnary (xs.drop n)
  if n ≤ xs.length ∧ rest = [] then some (xs.take n, s) else none

/-- Parse the body `U(e) U(|x|) x U(s)` after the leading `false` prefix tag
has already been stripped. -/
def parseTail (xs : Word) : Option Packet := do
  let (e, tail) ← parseUnary xs
  let (n, tail) ← parseUnary tail
  let (x, s) ← parseBody n tail
  pure (e, x, s)

/-- Total strict parser for `encode`: returns `some (e, x, s)` iff `xs` begins
with `false` and its tail parses cleanly as `U(e) U(|x|) x U(s)`. -/
def parse (xs : Word) : Option Packet :=
  if xs.head? = some false then parseTail xs.tail else none

/-- `parseBody` inverts `x ++ unary s` when given the exact length `x.length`. -/
@[simp] theorem parseBody_append (x : Word) (s : Nat) :
    parseBody x.length (x ++ unary s) = some (x, s) := by
  have hp := parseUnary_append s []
  simp only [List.append_nil] at hp
  simp [parseBody, hp]

/-- Round-trip inversion: `parse (encode e x s) = some (e, x, s)`. -/
@[simp] theorem parse_encode (e : Nat) (x : Word) (s : Nat) :
    parse (encode e x s) = some (e, x, s) := by
  simp [parse, encode, parseTail, List.append_assoc]

/-- Every `true`-prefixed word fails `parse`, reserving that prefix for finite
oracle insertions. -/
@[simp] theorem parse_prefix_one (xs : Word) : parse (true :: xs) = none := by
  simp [parse]

/-- The empty word fails `parse`. -/
@[simp] theorem parse_empty : parse [] = none := by simp [parse]

/-- Soundness of `parseBody`: a successful parse recovers both the exact length
`x.length = n` and the decomposition `xs = x ++ unary s`. -/
theorem parseBody_sound (n : Nat) (xs x : Word) (s : Nat)
    (h : parseBody n xs = some (x, s)) :
    x.length = n ∧ xs = x ++ unary s := by
  unfold parseBody at h
  obtain ⟨⟨t, rest⟩, hp, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  next hg =>
    obtain ⟨hn, rfl⟩ := hg
    have he : xs.take n = x ∧ t = s := by simpa using h
    obtain ⟨hx, ht⟩ := he
    subst x
    subst t
    have hd := parseUnary_sound (xs.drop n) s [] hp
    simp only [List.append_nil] at hd
    exact ⟨by simp [List.length_take, Nat.min_eq_left hn],
      by rw [←hd, List.take_append_drop]⟩
  next => simp at h

/-- Soundness of `parse`: every word accepted by `parse` equals `encode e x s`
literally, with no alternate encodings or ignored trailing bits. -/
theorem parse_sound (xs : Word) (e : Nat) (x : Word) (s : Nat)
    (h : parse xs = some (e, x, s)) : xs = encode e x s := by
  cases xs with
  | nil => simp at h
  | cons b xs =>
      cases b with
      | true => simp at h
      | false =>
        simp only [parse, List.head?_cons, List.tail_cons, ↓reduceIte] at h
        unfold parseTail at h
        obtain ⟨⟨f, tail⟩, he, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨n, body⟩, hn, h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨⟨y, t⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
        have hf : f = e ∧ y = x ∧ t = s := by simpa using h
        obtain ⟨hf, hy, ht⟩ := hf
        subst f
        subst y
        subst t
        obtain ⟨hlen, hbody⟩ := parseBody_sound n body x s hb
        rw [parseUnary_sound xs e tail he, parseUnary_sound tail n body hn,
          hbody, ←hlen]
        simp [encode, List.append_assoc]

/-- Exact characterization of `parse`: `parse xs = some (e, x, s)` iff
`xs = encode e x s`. -/
theorem parse_eq_some_iff (xs : Word) (e : Nat) (x : Word) (s : Nat) :
    parse xs = some (e, x, s) ↔ xs = encode e x s :=
  ⟨parse_sound xs e x s, fun h => h ▸ parse_encode e x s⟩

/-- Packet encoding is injective across all three fields `(e, x, s)`. -/
theorem encode_injective (e f : Nat) (x y : Word) (s t : Nat)
    (h : encode e x s = encode f y t) : e = f ∧ x = y ∧ s = t := by
  have hh := congrArg parse h
  simpa using hh

/-- Exact encoded word length: `1` tag bit, three unary fields (`e + 1`,
`x.length + 1`, `s + 1`), and `x.length` payload bits give `e + 2*|x| + s + 4`. -/
@[simp] theorem encode_length (e : Nat) (x : Word) (s : Nat) :
    (encode e x s).length = e + 2 * x.length + s + 4 := by
  simp [encode]
  omega

/-- Because `e`, `|x|`, and `s` are encoded in unary, each parsed component is
bounded above by the raw input length `xs.length`. -/
theorem parsed_bounds (xs : Word) (e : Nat) (x : Word) (s : Nat)
    (h : parse xs = some (e, x, s)) :
    e ≤ xs.length ∧ x.length ≤ xs.length ∧ s ≤ xs.length := by
  rw [parse_sound xs e x s h, encode_length]
  omega

/-- Explicit baseline membership: parses `xs` as `(e, x, s)` and tests whether
`BinaryMachine.evalCode e x (2 ^ s) = some true`, returning `false` on every
malformed or `true`-prefixed string. -/
def baseline (xs : Word) : Bool :=
  ((parse xs).map fun p => decide (BinaryMachine.evalCode p.1 p.2.1 (2 ^ p.2.2) =
    some true)).getD false

/-- On a well-formed packet `encode e x s`, `baseline` evaluates directly to
`decide (BinaryMachine.evalCode e x (2 ^ s) = some true)`. -/
@[simp] theorem baseline_encode (e : Nat) (x : Word) (s : Nat) :
    baseline (encode e x s) = decide (BinaryMachine.evalCode e x (2 ^ s) = some true) := by
  simp [baseline]

/-- `baseline` is identically `false` on the reserved `true`-prefixed domain. -/
@[simp] theorem baseline_prefix_one (xs : Word) : baseline (true :: xs) = false := by
  simp [baseline]

/-- Every string rejected by `parse` is rejected by `baseline`. -/
theorem baseline_malformed (xs : Word) (h : parse xs = none) : baseline xs = false := by
  simp [baseline, h]

/-- Full semantic specification of `baseline`: `xs` is accepted iff it is the
unique encoding of a triple `(e, x, s)` whose coded binary machine accepts `x`
within `2^s` transitions. -/
theorem baseline_spec (xs : Word) : baseline xs = true ↔
    ∃ e x s, xs = encode e x s ∧ BinaryMachine.evalCode e x (2 ^ s) = some true := by
  cases hp : parse xs with
  | none =>
      simp only [baseline, hp, Option.map_none, Option.getD_none, Bool.false_eq_true,
        false_iff, not_exists, not_and]
      intro e x s he
      have := he ▸ parse_encode e x s
      rw [hp] at this
      contradiction
  | some p =>
      obtain ⟨e, x, s⟩ := p
      have he := parse_sound xs e x s hp
      subst xs
      simp only [baseline_encode, decide_eq_true_eq]
      constructor
      · intro h; exact ⟨e, x, s, rfl, h⟩
      · rintro ⟨f, y, t, hh, ht⟩
        obtain ⟨rfl, rfl, rfl⟩ := encode_injective e f x y s t hh
        exact ht

/-! Compositional primitive-recursion proofs cover raw malformed inputs too. -/

/-- The unary prefix parser `PNP.OracleCircuit.parseUnary` is primitive recursive. -/
theorem parseUnary_primrec : Primrec parseUnary := by
  let step := fun p : Bool × Word × Option (Nat × Word) =>
    if p.1 then p.2.2.map (fun q => (q.1 + 1, q.2)) else some (0, p.2.1)
  have hm : Primrec (fun p : Bool × Word × Option (Nat × Word) =>
      p.2.2.map (fun q => (q.1 + 1, q.2))) :=
    Primrec.option_map (Primrec.snd.comp Primrec.snd)
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).to₂
  have hs : Primrec step :=
    (Primrec.cond Primrec.fst hm
      (Primrec.option_some.comp ((Primrec.const 0).pair
        (Primrec.fst.comp Primrec.snd)))).of_eq
      (by intro p; simp [step, Bool.cond_eq_ite])
  exact (Primrec.list_rec Primrec.id (Primrec.const none)
    (hs.comp Primrec.snd).to₂).of_eq (by
      intro xs
      induction xs with
      | nil => rfl
      | cons b xs ih =>
        change step (b, xs, List.recOn xs none (fun b l r => step (b, l, r))) = _
        have ih' : List.recOn xs none (fun b l r => step (b, l, r)) = parseUnary xs := ih
        rw [ih']
        cases b <;> rfl)

/-- Local `primrec` tactic helper composing `parseUnary` with a primitive-recursive map. -/
@[local primrec] theorem parseUnary_comp {α : Type*} [Primcodable α]
    {f : α → Word} (h : Primrec f) : Primrec (fun a => parseUnary (f a)) :=
  parseUnary_primrec.comp h

/-- Local `primrec` tactic helper composing `unary` with a primitive-recursive map. -/
@[local primrec] theorem unary_comp {α : Type*} [Primcodable α]
    {f : α → Nat} (h : Primrec f) : Primrec (fun a => unary (f a)) :=
  unary_primrec.comp h

/-- Packet encoding `(e, x, s) ↦ encode e x s` is primitive recursive. -/
theorem encode_primrec : Primrec (fun p : Packet => encode p.1 p.2.1 p.2.2) := by
  unfold encode
  primrec

/-- The suffix parser `parseBody` is jointly primitive recursive in `(n, xs)`. -/
theorem parseBody_primrec : Primrec₂ parseBody := by
  have hp : Primrec (fun a : Nat × Word => parseUnary (a.2.drop a.1)) :=
    parseUnary_primrec.comp (Primrec.list_drop.comp Primrec.fst Primrec.snd)
  have hh : Primrec (fun a : (Nat × Word) × (Nat × Word) =>
      if a.1.1 ≤ a.1.2.length ∧ a.2.2 = [] then some (a.1.2.take a.1.1, a.2.1)
      else none) :=
    Primrec.ite ((Primrec.nat_le.comp (by primrec)
      (Primrec.list_length.comp (by primrec))).and
      (Primrec.eq.comp (by primrec) (Primrec.const [])))
      (Primrec.option_some.comp ((Primrec.list_take.comp (by primrec) (by primrec)).pair
        (by primrec))) (Primrec.const none)
  exact Primrec.option_bind hp hh.to₂

/-- Local `primrec` tactic helper composing `parseBody` with primitive-recursive arguments. -/
@[local primrec] theorem parseBody_comp {α : Type*} [Primcodable α]
    {f : α → Nat} {g : α → Word} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => parseBody (f a) (g a)) := parseBody_primrec.comp hf hg

/-- Tail packet parsing `parseTail` is primitive recursive. -/
theorem parseTail_primrec : Primrec parseTail := by
  have hb : Primrec (fun a : (Word × (Nat × Word)) × (Nat × Word) =>
      (parseBody a.2.1 a.2.2).map (fun p => (a.1.2.1, p))) :=
    Primrec.option_map (by primrec) (by primrec)
  have hn : Primrec (fun a : Word × (Nat × Word) => do
      let (n, tail) ← parseUnary a.2.2
      let (x, s) ← parseBody n tail
      pure (a.2.1, x, s)) :=
    (Primrec.option_bind
      (parseUnary_primrec.comp (Primrec.snd.comp Primrec.snd)) hb.to₂).of_eq (by
      intro a
      cases parseUnary a.2.2 with
      | none => rfl
      | some q =>
        rcases q with ⟨n, tail⟩
        dsimp only [Option.bind_some]
        cases h : parseBody n tail <;> simp [h])
  exact Primrec.option_bind parseUnary_primrec hn.to₂

/-- Total packet parsing `parse` is primitive recursive across all raw binary words. -/
theorem parse_primrec : Primrec parse :=
  Primrec.ite (Primrec.eq.comp Primrec.list_head? (Primrec.const (some false)))
    (parseTail_primrec.comp Primrec.list_tail) (Primrec.const none)

/-- The complete `baseline` decision function is primitive recursive. -/
theorem baseline_primrec : Primrec baseline := by
  have he : Primrec (fun p : Packet => BinaryMachine.evalCode p.1 p.2.1 (2 ^ p.2.2)) :=
    BinaryMachine.evalCode_primrec.comp
      (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (ClockedDiagonal.pow_primrec.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))
  have hb : Primrec (fun p : Packet => decide (BinaryMachine.evalCode p.1 p.2.1
      (2 ^ p.2.2) = some true)) := (Primrec.eq.comp he (Primrec.const (some true))).decide
  exact Primrec.option_getD.comp
    (Primrec.option_map parse_primrec (hb.comp Primrec.snd).to₂) (Primrec.const false)

/-- Any finite oracle extension `S` restricted to `true`-prefixed words leaves
every `encode e x s` query equal to `baseline (encode e x s)`, including queries
longer than any protected prefix. -/
theorem reserved_extension_encode (S : List Word)
    (hS : ∀ q ∈ S, ∃ z, q = true :: z) (e : Nat) (x : Word) (s : Nat) :
    OracleTapeMachine.finiteOracle baseline S (encode e x s) =
      decide (BinaryMachine.evalCode e x (2 ^ s) = some true) := by
  have hn : encode e x s ∉ S := by
    intro h
    obtain ⟨z, hz⟩ := hS _ h
    simp [encode] at hz
  simp [OracleTapeMachine.finiteOracle, hn]

/-- Concrete oracle family obtained by instantiating `PNP.OracleFiniteSchedule.family`
with `baseline`, discharging its baseline hypotheses. -/
def family (p : Nat) : Word → Bool := OracleFiniteSchedule.family baseline p

/-- The oracle family `(p, xs) ↦ family p xs` is jointly primitive recursive. -/
theorem family_primrec : Primrec₂ family :=
  OracleFiniteSchedule.family_primrec baseline baseline_primrec

/-- At parameter `p`, the finite schedule inserts at most `p` words above `baseline`. -/
theorem family_support_bound (p : Nat) :
    (OracleFiniteSchedule.state baseline p p).1.length ≤ p :=
  OracleFiniteSchedule.family_support_bound baseline p

/-- `family p` agrees verbatim with `baseline` on every word of length `≤ p`. -/
theorem family_prefix (p : Nat) (xs : Word) (h : xs.length ≤ p) :
    family p xs = baseline xs := OracleFiniteSchedule.family_prefix baseline p xs h

/-- `family p` preserves every bounded-acceptance packet query `encode e x s`
of any length because all scheduled insertions start with `true`. -/
theorem family_encode (p e : Nat) (x : Word) (s : Nat) :
    family p (encode e x s) = decide (BinaryMachine.evalCode e x (2 ^ s) = some true) := by
  apply reserved_extension_encode
  intro q hq
  exact ((OracleFiniteSchedule.state_structural baseline p p).2.1 q hq).1

/-- For every candidate index `i < p`, `family p` defeats the `i`-th scheduled
clocked oracle candidate. -/
theorem family_defeats_candidate (p i : Nat) (h : i < p) :
    ¬ OracleFiniteSchedule.Correct (family p) i :=
  OracleFiniteSchedule.family_defeats_candidate baseline baseline_prefix_one p i h

/-- Unpacked diagonalization statement: no oracle machine code `e` running in
clock `c * (|xs| + 1)^k` with `CodedClockedFamily.index e c k < p` decides
`Sat (family p)` on all words `xs`. -/
theorem family_defeats_program_and_bound (e c k p : Nat)
    (h : CodedClockedFamily.index e c k < p) :
    ¬ ∀ xs : Word, ∃ b : Bool,
      OracleTapeMachine.evalCode e (family p) xs (c * (xs.length + 1)^k) = some b ∧
        (b = true ↔ Sat (family p) xs) :=
  OracleFiniteSchedule.family_defeats_program_and_bound baseline baseline_prefix_one e c k p h

end PNP.BoundedAcceptance

import PNP.BinaryMachine
import PNP.OracleFiniteSchedule

/-! The concrete reserved-prefix bounded-acceptance language. The codec and
membership algorithm are primitive recursive. This module makes no claim that
the numerical evaluator runs in polynomial time on a universal simulator. -/
namespace PNP.BoundedAcceptance
open PNP.OracleCircuit
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

abbrev Packet := Nat × Word × Nat

/-- `0 U(e) U(|x|) x U(s)`, using the unchanged numerical program index. -/
def encode (e : Nat) (x : Word) (s : Nat) : Word :=
  false :: (unary e ++ unary x.length ++ x ++ unary s)

/-- An exact suffix parser: both a truncated input and a trailing suffix fail. -/
def parseBody (n : Nat) (xs : Word) : Option (Word × Nat) := do
  let (s, rest) ← parseUnary (xs.drop n)
  if n ≤ xs.length ∧ rest = [] then some (xs.take n, s) else none

def parseTail (xs : Word) : Option Packet := do
  let (e, tail) ← parseUnary xs
  let (n, tail) ← parseUnary tail
  let (x, s) ← parseBody n tail
  pure (e, x, s)

def parse (xs : Word) : Option Packet :=
  if xs.head? = some false then parseTail xs.tail else none

@[simp] theorem parseBody_append (x : Word) (s : Nat) :
    parseBody x.length (x ++ unary s) = some (x, s) := by
  have hp := parseUnary_append s []
  simp only [List.append_nil] at hp
  simp [parseBody, hp]

@[simp] theorem parse_encode (e : Nat) (x : Word) (s : Nat) :
    parse (encode e x s) = some (e, x, s) := by
  simp [parse, encode, parseTail, List.append_assoc]

@[simp] theorem parse_prefix_one (xs : Word) : parse (true :: xs) = none := by
  simp [parse]

@[simp] theorem parse_empty : parse [] = none := by simp [parse]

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

theorem parse_eq_some_iff (xs : Word) (e : Nat) (x : Word) (s : Nat) :
    parse xs = some (e, x, s) ↔ xs = encode e x s :=
  ⟨parse_sound xs e x s, fun h => h ▸ parse_encode e x s⟩

theorem encode_injective (e f : Nat) (x y : Word) (s t : Nat)
    (h : encode e x s = encode f y t) : e = f ∧ x = y ∧ s = t := by
  have hh := congrArg parse h
  simpa using hh

@[simp] theorem encode_length (e : Nat) (x : Word) (s : Nat) :
    (encode e x s).length = e + 2 * x.length + s + 4 := by
  simp [encode]
  omega

theorem parsed_bounds (xs : Word) (e : Nat) (x : Word) (s : Nat)
    (h : parse xs = some (e, x, s)) :
    e ≤ xs.length ∧ x.length ≤ xs.length ∧ s ≤ xs.length := by
  rw [parse_sound xs e x s h, encode_length]
  omega

/-- Explicit baseline membership, rejecting every malformed string. -/
def baseline (xs : Word) : Bool :=
  ((parse xs).map fun p => decide (BinaryMachine.evalCode p.1 p.2.1 (2 ^ p.2.2) =
    some true)).getD false

@[simp] theorem baseline_encode (e : Nat) (x : Word) (s : Nat) :
    baseline (encode e x s) = decide (BinaryMachine.evalCode e x (2 ^ s) = some true) := by
  simp [baseline]

@[simp] theorem baseline_prefix_one (xs : Word) : baseline (true :: xs) = false := by
  simp [baseline]

theorem baseline_malformed (xs : Word) (h : parse xs = none) : baseline xs = false := by
  simp [baseline, h]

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

@[local primrec] theorem parseUnary_comp {α : Type*} [Primcodable α]
    {f : α → Word} (h : Primrec f) : Primrec (fun a => parseUnary (f a)) :=
  parseUnary_primrec.comp h

@[local primrec] theorem unary_comp {α : Type*} [Primcodable α]
    {f : α → Nat} (h : Primrec f) : Primrec (fun a => unary (f a)) :=
  unary_primrec.comp h

theorem encode_primrec : Primrec (fun p : Packet => encode p.1 p.2.1 p.2.2) := by
  unfold encode
  primrec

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

@[local primrec] theorem parseBody_comp {α : Type*} [Primcodable α]
    {f : α → Nat} {g : α → Word} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => parseBody (f a) (g a)) := parseBody_primrec.comp hf hg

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

theorem parse_primrec : Primrec parse :=
  Primrec.ite (Primrec.eq.comp Primrec.list_head? (Primrec.const (some false)))
    (parseTail_primrec.comp Primrec.list_tail) (Primrec.const none)

theorem baseline_primrec : Primrec baseline := by
  have he : Primrec (fun p : Packet => BinaryMachine.evalCode p.1 p.2.1 (2 ^ p.2.2)) :=
    BinaryMachine.evalCode_primrec.comp
      (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (ClockedDiagonal.pow_primrec.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))))
  have hb : Primrec (fun p : Packet => decide (BinaryMachine.evalCode p.1 p.2.1
      (2 ^ p.2.2) = some true)) := (Primrec.eq.comp he (Primrec.const (some true))).decide
  exact Primrec.option_getD.comp
    (Primrec.option_map parse_primrec (hb.comp Primrec.snd).to₂) (Primrec.const false)

/-- Prefix-one finite insertions preserve every bounded-acceptance query,
including queries longer than the finite family's protected prefix. -/
theorem reserved_extension_encode (S : List Word)
    (hS : ∀ q ∈ S, ∃ z, q = true :: z) (e : Nat) (x : Word) (s : Nat) :
    OracleTapeMachine.finiteOracle baseline S (encode e x s) =
      decide (BinaryMachine.evalCode e x (2 ^ s) = some true) := by
  have hn : encode e x s ∉ S := by
    intro h
    obtain ⟨z, hz⟩ := hS _ h
    simp [encode] at hz
  simp [OracleTapeMachine.finiteOracle, hn]

/-- The former baseline hypotheses in the external schedule are now discharged. -/
def family (p : Nat) : Word → Bool := OracleFiniteSchedule.family baseline p

theorem family_primrec : Primrec₂ family :=
  OracleFiniteSchedule.family_primrec baseline baseline_primrec

theorem family_support_bound (p : Nat) :
    (OracleFiniteSchedule.state baseline p p).1.length ≤ p :=
  OracleFiniteSchedule.family_support_bound baseline p

theorem family_prefix (p : Nat) (xs : Word) (h : xs.length ≤ p) :
    family p xs = baseline xs := OracleFiniteSchedule.family_prefix baseline p xs h

theorem family_encode (p e : Nat) (x : Word) (s : Nat) :
    family p (encode e x s) = decide (BinaryMachine.evalCode e x (2 ^ s) = some true) := by
  apply reserved_extension_encode
  intro q hq
  exact ((OracleFiniteSchedule.state_structural baseline p p).2.1 q hq).1

theorem family_defeats_candidate (p i : Nat) (h : i < p) :
    ¬ OracleFiniteSchedule.Correct (family p) i :=
  OracleFiniteSchedule.family_defeats_candidate baseline baseline_prefix_one p i h

theorem family_defeats_program_and_bound (e c k p : Nat)
    (h : CodedClockedFamily.index e c k < p) :
    ¬ ∀ xs : Word, ∃ b : Bool,
      OracleTapeMachine.evalCode e (family p) xs (c * (xs.length + 1)^k) = some b ∧
        (b = true ↔ Sat (family p) xs) :=
  OracleFiniteSchedule.family_defeats_program_and_bound baseline baseline_prefix_one e c k p h

end PNP.BoundedAcceptance

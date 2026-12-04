/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Fixed-Polynomial Circuit Classes, Shannon Counting, and Self-Reducibility Core (FSW 2009)

This module establishes the foundational circuit, counting, uniform complexity class, and
fixed-polynomial self-reducibility machinery underlying Fortnow, Santhanam, and Williams,
*Fixed-Polynomial Size Circuit Bounds* (*24th Annual IEEE Conference on Computational Complexity
(CCC 2009)*, pp. 19–26, 2009, `doi:10.1109/ccc.2009.21`):

1. **Concrete Boolean Circuits & Fixed-Polynomial Circuit Classes (`FSWCircuit`, `HasCircuitSizeLe`,
   `InFixedPolySize`, `InIOFixedPolySize`, `InPPoly`):**
   Defines fan-in-2 DAG Boolean circuits over `{const, not, and, or}`, exact gate counts,
   `SIZE(n^k)`, `i.o.-SIZE(n^k)`, `P/poly = ⋃_k SIZE(n^k)`, prefix restriction, first-bit
   hardwiring, and the constructive Shannon-tree upper bound (`shannonTreeCircuit`, `≤ 5 * 2^m`
   gates for any `m`-prefix truth table on `n ≥ m` inputs).
2. **Constructive Finite Circuit Enumeration & Lexicographically-First Hard Truth Table
   (`allCircuits`, `countCircuits`, `lexFirstHardTT`):**
   Enumerates all well-formed `m`-input circuits of size `≤ s`, proves the explicit counting bound
   `countCircuits m s ≤ (4 * (m + s + 1)^2)^(s + 1)`, and constructs `lexFirstHardTT m s`
   without `Classical.choice`, proving non-membership in `SIZE(s)` and exact lexicographic
   minimality whenever `countCircuits m s < 2^(2^m)`.
3. **Uniform Time-Bounded, Alternating, Symmetric, Oblivious, Probabilistic, and Oracle Classes
   (`UniformBase`):**
   Formalizes `P`, `NTIME(n^d)`, `NP`, `coNP`, `Σ_2 TIME(n^d)`, `Π_2 TIME(n^d)`, `Σ_2^P`, `Π_2^P`,
   `PH`, `S_2^P`, `O_2^P`, `MA/1`, `PromiseMA`, `PP`, `P^{NP}`, and `NP / f(n)` over any uniform
   time-bounded predicate base, with unconditional structural inclusions and concrete witness
   instantiations.
4. **Exact Fixed-Polynomial Karp–Lipton & Self-Reducibility Collapses (`SatFormula`,
   `circuitWitnessFinder`):**
   Formalizes downward self-reduction for CNF satisfiability, proving unconditional soundness,
   completeness under `SAT ∈ SIZE(c, k)`, the explicit `O(n^{k+1})` witness-finding circuit gate
   budget, and the quantified-exponent `Π_2 → Σ_2` and `PH → Σ_2^P` collapses.
-/

set_option autoImplicit false

namespace PNP.FSW09

/-! ## Section 1: Binary Words, Lexicographic Order, and Truth Tables -/

/-- Binary bitstrings represented as `List Bool`. -/
abbrev Word := List Bool

/-- Self-delimiting unary length prefix: `n` copies of `true` followed by one `false`. -/
def unaryCode (n : Nat) : Word :=
  List.replicate n true ++ [false]

/-- Length of `unaryCode n` is `n + 1`. -/
@[simp] theorem unaryCode_length (n : Nat) : (unaryCode n).length = n + 1 := by
  simp [unaryCode]

/-- Parse a unary prefix produced by `unaryCode`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match parseUnary rest with
      | none => none
      | some (n, tail) => some (n + 1, tail)

/-- `parseUnary` exactly inverts `unaryCode n ++ rest`. -/
@[simp] theorem parseUnary_unaryCode_append (n : Nat) (rest : Word) :
    parseUnary (unaryCode n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [unaryCode, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate k true ++ [false] ++ rest = unaryCode k ++ rest by rfl]
      rw [ih]

/-- Self-delimiting binary pair encoding `(a, b) ↦ unary(|a|) ++ a ++ b`. -/
def encodePair (a b : Word) : Word :=
  unaryCode a.length ++ a ++ b

/-- Exact inverse of `encodePair`. -/
def decodePair (w : Word) : Option (Word × Word) :=
  match parseUnary w with
  | none => none
  | some (len, rest) =>
      if len ≤ rest.length then some (rest.take len, rest.drop len) else none

/-- Length of `encodePair a b` is `2 * a.length + b.length + 1`. -/
@[simp] theorem encodePair_length (a b : Word) :
    (encodePair a b).length = 2 * a.length + b.length + 1 := by
  simp [encodePair, unaryCode]
  omega

/-- `decodePair` exactly recovers `(a, b)` from `encodePair a b`. -/
@[simp] theorem decodePair_encodePair (a b : Word) :
    decodePair (encodePair a b) = some (a, b) := by
  unfold decodePair encodePair
  rw [List.append_assoc, parseUnary_unaryCode_append]
  simp

/-- Self-delimiting triple encoding `encodePair a (encodePair b c)`. -/
def encodeTriple (a b c : Word) : Word :=
  encodePair a (encodePair b c)

/-- Exact inverse of `encodeTriple`. -/
def decodeTriple (w : Word) : Option (Word × Word × Word) :=
  match decodePair w with
  | none => none
  | some (a, rest) =>
      match decodePair rest with
      | none => none
      | some (b, c) => some (a, b, c)

/-- `decodeTriple` exactly recovers `(a, b, c)` from `encodeTriple a b c`. -/
@[simp] theorem decodeTriple_encodeTriple (a b c : Word) :
    decodeTriple (encodeTriple a b c) = some (a, b, c) := by
  simp [decodeTriple, encodeTriple]

/-- Length of `encodeTriple a b c`. -/
@[simp] theorem encodeTriple_length (a b c : Word) :
    (encodeTriple a b c).length = 2 * a.length + 2 * b.length + c.length + 2 := by
  simp [encodeTriple]
  omega

/-- All binary words of length `n`, ordered lexicographically (`false < true`). -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` has exactly `2 ^ n` elements. -/
@[simp] theorem wordsOfLen_length (n : Nat) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]
      omega

/-- A word belongs to `wordsOfLen n` iff its length equals `n`. -/
theorem mem_wordsOfLen_iff (n : Nat) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ k ih =>
      cases w with
      | nil =>
          simp only [wordsOfLen, List.mem_append, List.mem_map, List.length_nil]
          constructor
          · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> cases h
          · intro h; cases h
      | cons b bs =>
          simp only [wordsOfLen, List.mem_append, List.mem_map, List.length_cons, Nat.succ.injEq]
          cases b with
          | false =>
              constructor
              · rintro (⟨u, hu, heq⟩ | ⟨_, _, heq⟩)
                · cases heq; exact (ih bs).mp hu
                · cases heq
              · intro hlen; exact Or.inl ⟨bs, (ih bs).mpr hlen, rfl⟩
          | true =>
              constructor
              · rintro (⟨_, _, heq⟩ | ⟨u, hu, heq⟩)
                · cases heq
                · cases heq; exact (ih bs).mp hu
              · intro hlen; exact Or.inr ⟨bs, (ih bs).mpr hlen, rfl⟩

/-- `wordsOfLen n` contains no duplicates. -/
theorem wordsOfLen_nodup (n : Nat) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ k ih =>
      simp only [wordsOfLen]
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact List.Pairwise.map (false :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih
      · exact List.Pairwise.map (true :: ·) (fun _ _ hne h => hne (List.cons.inj h).2) ih
      · intro x hx y hy hxy
        simp only [List.mem_map] at hx hy
        rcases hx with ⟨u, _, rfl⟩
        rcases hy with ⟨v, _, rfl⟩
        cases hxy

/-- Big-endian binary index of a word `w` inside `wordsOfLen w.length`. -/
def wordIndex : Word → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + wordIndex bs

/-- `wordIndex w` is strictly below `2 ^ w.length`. -/
theorem wordIndex_lt (w : Word) : wordIndex w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordIndex]
  | cons b bs ih =>
      simp only [wordIndex, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- The element at position `wordIndex w` in `wordsOfLen n` is `w` itself. -/
theorem wordsOfLen_getElem_wordIndex :
    ∀ (n : Nat) (w : Word) (hw : w.length = n),
      (wordsOfLen n)[wordIndex w]'(by rw [wordsOfLen_length, ← hw]; exact wordIndex_lt w) = w
  | 0, [], _ => rfl
  | 0, _ :: _, hw => by cases hw
  | k + 1, [], hw => by cases hw
  | k + 1, false :: bs, hw => by
      have hbs : bs.length = k := Nat.succ.inj hw
      have hlt : wordIndex bs < ((wordsOfLen k).map (false :: ·)).length := by
        simp only [List.length_map, wordsOfLen_length, ← hbs]; exact wordIndex_lt bs
      simp only [wordIndex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, wordsOfLen]
      rw [List.getElem_append_left hlt, List.getElem_map, wordsOfLen_getElem_wordIndex k bs hbs]
  | k + 1, true :: bs, hw => by
      have hbs : bs.length = k := Nat.succ.inj hw
      have hlenL : ((wordsOfLen k).map (false :: ·)).length = 2 ^ k := by simp
      have hge : ((wordsOfLen k).map (false :: ·)).length ≤ 2 ^ bs.length + wordIndex bs := by
        rw [hlenL, hbs]; omega
      simp only [wordIndex, ↓reduceIte, wordsOfLen]
      rw [List.getElem_append_right hge, List.getElem_map]
      have hsub : 2 ^ bs.length + wordIndex bs - ((wordsOfLen k).map (false :: ·)).length =
          wordIndex bs := by rw [hlenL, hbs]; omega
      simp only [hsub, wordsOfLen_getElem_wordIndex k bs hbs]

/-- Every index `i < 2 ^ n` has `wordIndex ((wordsOfLen n)[i]) = i`. -/
theorem wordIndex_wordsOfLen_getElem :
    ∀ (n i : Nat) (hi : i < (wordsOfLen n).length),
      wordIndex ((wordsOfLen n)[i]'hi) = i
  | 0, 0, _ => rfl
  | 0, i + 1, hi => by simp [wordsOfLen] at hi
  | k + 1, i, hi => by
      simp only [wordsOfLen] at hi ⊢
      have hlenL : ((wordsOfLen k).map (false :: ·)).length = 2 ^ k := by simp
      by_cases hlt : i < 2 ^ k
      · have hlt' : i < ((wordsOfLen k).map (false :: ·)).length := by rw [hlenL]; exact hlt
        rw [List.getElem_append_left hlt', List.getElem_map]
        simp only [wordIndex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact wordIndex_wordsOfLen_getElem k i (by rw [wordsOfLen_length]; exact hlt)
      · have hge' : ((wordsOfLen k).map (false :: ·)).length ≤ i := by rw [hlenL]; omega
        rw [List.getElem_append_right hge', List.getElem_map]
        have hsub_lt : i - 2 ^ k < (wordsOfLen k).length := by
          rw [wordsOfLen_length]
          rw [List.length_append, List.length_map, List.length_map, wordsOfLen_length] at hi
          omega
        have hlen_el : ((wordsOfLen k)[i - ((wordsOfLen k).map (false :: ·)).length]'(by
            rw [hlenL]; exact hsub_lt)).length = k :=
          (mem_wordsOfLen_iff k _).mp (List.getElem_mem _)
        simp only [wordIndex, ↓reduceIte, hlen_el]
        have hrec := wordIndex_wordsOfLen_getElem k (i - 2 ^ k) hsub_lt
        simp only [hlenL] at hrec ⊢
        omega

/-- Lexicographic strict order on equal-length words (`false < true`). -/
def wordLexLt : Word → Word → Bool
  | false :: _, true :: _ => true
  | true :: _, false :: _ => false
  | false :: us, false :: vs => wordLexLt us vs
  | true :: us, true :: vs => wordLexLt us vs
  | _, _ => false

/-- On equal-length words, `wordLexLt u v = true` iff `wordIndex u < wordIndex v`. -/
theorem wordLexLt_iff_wordIndex_lt :
    ∀ {u v : Word}, u.length = v.length → (wordLexLt u v = true ↔ wordIndex u < wordIndex v)
  | [], [], _ => by simp [wordLexLt, wordIndex]
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | false :: us, true :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      have hlt : wordIndex us < 2 ^ vs.length := hlen ▸ wordIndex_lt us
      dsimp only [wordLexLt, wordIndex]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, true_iff]
      omega
  | true :: us, false :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      have hlt : wordIndex vs < 2 ^ us.length := hlen.symm ▸ wordIndex_lt vs
      dsimp only [wordLexLt, wordIndex]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, false_iff]
      omega
  | false :: us, false :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      simp only [wordLexLt, wordIndex, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact wordLexLt_iff_wordIndex_lt hlen
  | true :: us, true :: vs, h => by
      have hlen : us.length = vs.length := Nat.succ.inj h
      simp only [wordLexLt, wordIndex, ↓reduceIte, hlen]
      rw [wordLexLt_iff_wordIndex_lt hlen]
      omega

/-- Evaluate a `2 ^ m`-bit truth table `T` on the `m`-bit prefix of `x`. -/
def evalTable (m : Nat) (T : Word) (x : Word) : Bool :=
  T.getD (wordIndex (x.take m)) false

/-- Convert a Boolean function on `Fin m → Bool` to a language `Word → Bool`. -/
def ofFinFn (m : Nat) (f : (Fin m → Bool) → Bool) (x : Word) : Bool :=
  f (fun i => x.getD i.val false)

/-! ## Section 2: Concrete Fan-In-2 Circuits (`FSWCircuit`) & Fixed-Polynomial Classes -/

/-- Primitive gate operations for fan-in-2 Boolean DAG circuits over `{const, not, and, or}`. -/
inductive GateOp where
  | const (b : Bool)
  | not (a : Nat)
  | and (a b : Nat)
  | or (a b : Nat)
  deriving DecidableEq, Repr

/-- A gate is well-formed at wire budget `limit` when all input wire references lie below `limit`. -/
def GateOp.WellFormed (limit : Nat) : GateOp → Prop
  | .const _ => True
  | .not a => a < limit
  | .and a b => a < limit ∧ b < limit
  | .or a b => a < limit ∧ b < limit

/-- Concrete fan-in-2 Boolean circuit with `numInputs` input wires, gate list `gates`, and output wire. -/
structure FSWCircuit where
  -- Number of Boolean input wires.
  numInputs : Nat
  -- Topologically ordered list of gates.
  gates : List GateOp
  -- Designated output wire index (`< numInputs + gates.length`).
  output : Nat
  deriving DecidableEq, Repr

/-- Gate count (circuit size) of an `FSWCircuit`. -/
def FSWCircuit.size (C : FSWCircuit) : Nat := C.gates.length

/-- Acyclic well-formedness of an `FSWCircuit`. -/
def FSWCircuit.WellFormed (C : FSWCircuit) : Prop :=
  C.output < C.numInputs + C.gates.length ∧
    ∀ (i : Nat) (hi : i < C.gates.length), C.gates[i].WellFormed (C.numInputs + i)

/-- Evaluate one `GateOp` against the currently computed wire values `vals`. -/
def evalOp (vals : List Bool) : GateOp → Bool
  | .const b => b
  | .not a => !(vals.getD a false)
  | .and a b => vals.getD a false && vals.getD b false
  | .or a b => vals.getD a false || vals.getD b false

/-- Evaluate a gate list sequentially, appending each gate's output wire to `vals`. -/
def evalTrace (vals : List Bool) : List GateOp → List Bool
  | [] => vals
  | g :: gs => evalTrace (vals ++ [evalOp vals g]) gs

/-- Length of `evalTrace vals gs` equals `vals.length + gs.length`. -/
@[simp] theorem evalTrace_length (vals : List Bool) (gs : List GateOp) :
    (evalTrace vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalTrace]
  | cons g rest ih =>
      simp only [evalTrace, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Sequential composition law for `evalTrace`. -/
theorem evalTrace_append (vals : List Bool) (gs₁ gs₂ : List GateOp) :
    evalTrace vals (gs₁ ++ gs₂) = evalTrace (evalTrace vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g rest ih =>
      simp only [List.cons_append, evalTrace, ih]

/-- Previously computed wire values below `vals.length` are preserved by `evalTrace`. -/
theorem evalTrace_getD_lt (vals : List Bool) (gs : List GateOp) {i : Nat} (hi : i < vals.length) :
    (evalTrace vals gs).getD i false = vals.getD i false := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g rest ih =>
      have hi' : i < (vals ++ [evalOp vals g]).length := by simp; omega
      simp only [evalTrace, ih (vals ++ [evalOp vals g]) hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- The first gate appended to `vals` writes `evalOp vals g` at wire index `vals.length`. -/
theorem evalTrace_getD_head (vals : List Bool) (g : GateOp) (gs : List GateOp) :
    (evalTrace vals (g :: gs)).getD vals.length false = evalOp vals g := by
  have hi : vals.length < (vals ++ [evalOp vals g]).length := by simp
  simp only [evalTrace, evalTrace_getD_lt (vals ++ [evalOp vals g]) gs hi]
  simp [List.getD_eq_getElem?_getD]

/-- Pad or truncate an input word `x` to exact length `n`. -/
def padInput (n : Nat) (x : Word) : Word :=
  x.take n ++ List.replicate (n - x.length) false

/-- `padInput n x` always has length `n`. -/
@[simp] theorem padInput_length (n : Nat) (x : Word) : (padInput n x).length = n := by
  simp [padInput]
  omega

/-- On inputs of exact length `n`, `padInput n x = x`. -/
@[simp] theorem padInput_eq_self {n : Nat} {x : Word} (hx : x.length = n) : padInput n x = x := by
  rw [padInput, ← hx, List.take_length, Nat.sub_self, List.replicate_zero, List.append_nil]

/-- Evaluate `C : FSWCircuit` on binary word `x`. -/
def FSWCircuit.eval (C : FSWCircuit) (x : Word) : Bool :=
  (evalTrace (padInput C.numInputs x) C.gates).getD C.output false

/-- Truth table of `C` on all `2 ^ m` inputs of length `m`. -/
def circuitTable (m : Nat) (C : FSWCircuit) : Word :=
  (wordsOfLen m).map C.eval

/-- Length of `circuitTable m C` is `2 ^ m`. -/
@[simp] theorem circuitTable_length (m : Nat) (C : FSWCircuit) :
    (circuitTable m C).length = 2 ^ m := by
  simp [circuitTable]

/-- Evaluating `circuitTable m C` at any length-`m` word `x` recovers `C.eval x`. -/
theorem evalTable_circuitTable (m : Nat) (C : FSWCircuit) {x : Word} (hx : x.length = m) :
    evalTable m (circuitTable m C) x = C.eval x := by
  unfold evalTable circuitTable
  have htk : x.take m = x := by rw [← hx, List.take_length]
  rw [htk]
  have hlt : wordIndex x < ((wordsOfLen m).map C.eval).length := by
    simp only [List.length_map, wordsOfLen_length, ← hx]; exact wordIndex_lt x
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
    List.getElem_map, wordsOfLen_getElem_wordIndex m x hx]

/-- Circuit `C` computes language `L` on slice length `n`. -/
def ComputesSlice (C : FSWCircuit) (L : Word → Bool) (n : Nat) : Prop :=
  C.WellFormed ∧ C.numInputs = n ∧ ∀ x : Word, x.length = n → C.eval x = L x

/-- Language `L` has a well-formed circuit of gate-size `≤ s` at input length `n`. -/
def HasCircuitSize (L : Word → Bool) (n s : Nat) : Prop :=
  ∃ C : FSWCircuit, C.size ≤ s ∧ ComputesSlice C L n

/-- Fixed-polynomial circuit size bound `SIZE(c * (n + 1)^k)` for all `n`. -/
def HasCircuitSizeLe (L : Word → Bool) (c k : Nat) : Prop :=
  ∀ n : Nat, HasCircuitSize L n (c * (n + 1) ^ k)

/-- Fixed-polynomial circuit class `SIZE(n^k)` (`∃ c, ∀ n, HasCircuitSize L n (c * (n + 1)^k)`). -/
def InFixedPolySize (L : Word → Bool) (k : Nat) : Prop :=
  ∃ c : Nat, HasCircuitSizeLe L c k

/-- Infinitely-often fixed-polynomial circuit class `i.o.-SIZE(n^k)`. -/
def InIOFixedPolySize (L : Word → Bool) (k : Nat) : Prop :=
  ∃ c : Nat, ∀ N₀ : Nat, ∃ n : Nat, N₀ ≤ n ∧ HasCircuitSize L n (c * (n + 1) ^ k)

/-- Non-uniform polynomial-size circuit class `P/poly = ⋃_k SIZE(n^k)`. -/
def InPPoly (L : Word → Bool) : Prop :=
  ∃ k : Nat, InFixedPolySize L k

/-- `P/poly` is identically the union of `SIZE(c * (n + 1)^k)` over `(c, k)`. -/
theorem inPPoly_iff_exists_sizeLe (L : Word → Bool) :
    InPPoly L ↔ ∃ c k : Nat, HasCircuitSizeLe L c k := by
  constructor
  · rintro ⟨k, c, h⟩; exact ⟨c, k, h⟩
  · rintro ⟨c, k, h⟩; exact ⟨k, c, h⟩

/-- Monotonicity of `HasCircuitSize` in the size budget `s`. -/
theorem hasCircuitSize_mono {L : Word → Bool} {n s₁ s₂ : Nat}
    (h : HasCircuitSize L n s₁) (hle : s₁ ≤ s₂) : HasCircuitSize L n s₂ := by
  rcases h with ⟨C, hsz, hcomp⟩
  exact ⟨C, Nat.le_trans hsz hle, hcomp⟩

/-- Monotonicity of `InFixedPolySize` in the degree exponent `k`. -/
theorem inFixedPolySize_mono {L : Word → Bool} {k₁ k₂ : Nat}
    (h : InFixedPolySize L k₁) (hk : k₁ ≤ k₂) : InFixedPolySize L k₂ := by
  rcases h with ⟨c, hc⟩
  refine ⟨c, fun n => hasCircuitSize_mono (hc n) ?_⟩
  exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hk)

/-- Every language in `SIZE(n^k)` lies in `i.o.-SIZE(n^k)`. -/
theorem inFixedPolySize_implies_inIO {L : Word → Bool} {k : Nat}
    (h : InFixedPolySize L k) : InIOFixedPolySize L k := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, fun N₀ => ⟨N₀, Nat.le_refl N₀, hc N₀⟩⟩

/-- Failing `i.o.-SIZE(n^k)` implies failing `SIZE(n^k)`. -/
theorem not_inIO_implies_not_inFixedPolySize {L : Word → Bool} {k : Nat}
    (h : ¬ InIOFixedPolySize L k) : ¬ InFixedPolySize L k :=
  fun hfix => h (inFixedPolySize_implies_inIO hfix)

/-- Every language in `SIZE(n^k)` lies in `P/poly`. -/
theorem inFixedPolySize_implies_inPPoly {L : Word → Bool} {k : Nat}
    (h : InFixedPolySize L k) : InPPoly L :=
  ⟨k, h⟩

/-! ### Prefix Restriction & Constructive Shannon-Tree Upper Bound -/

/-- Remap a wire index from an `n`-input circuit to an `m`-input circuit (`m ≤ n`) with a
`const false` gate placed at wire index `m` and original gates shifted to `m + 1 + (w - n)`. -/
def remapPrefixWire (m n w : Nat) : Nat :=
  if w < m then w
  else if w < n then m
  else w - n + (m + 1)

/-- Remap all wire references inside a `GateOp`. -/
def remapGateOp (f : Nat → Nat) : GateOp → GateOp
  | .const b => .const b
  | .not a => .not (f a)
  | .and a b => .and (f a) (f b)
  | .or a b => .or (f a) (f b)

/-- Restrict an `n`-input circuit `C` (`m ≤ n`) to `m` inputs by fixing inputs `m .. n - 1`
to `false`, adding exactly `1` constant gate. -/
def restrictToPrefix (m : Nat) (C : FSWCircuit) : FSWCircuit :=
  { numInputs := m
    gates := .const false :: C.gates.map (remapGateOp (remapPrefixWire m C.numInputs))
    output := remapPrefixWire m C.numInputs C.output }

/-- `restrictToPrefix m C` increases gate count by exactly `1`. -/
@[simp] theorem restrictToPrefix_size (m : Nat) (C : FSWCircuit) :
    (restrictToPrefix m C).size = C.size + 1 := by
  simp [restrictToPrefix, FSWCircuit.size]

private theorem remapPrefixWire_lt {m n i w : Nat} (hw : w < n + i) :
    remapPrefixWire m n w < m + (i + 1) := by
  unfold remapPrefixWire
  by_cases h1 : w < m
  · simp [h1]; omega
  · by_cases h2 : w < n
    · simp [h1, h2]
    · simp [h1, h2]; omega

private theorem remapPrefixWire_lt_new {m n k w : Nat} (hk : n ≤ k) (hw : w < k) :
    remapPrefixWire m n w < k - n + (m + 1) := by
  unfold remapPrefixWire
  by_cases h1 : w < m
  · simp [h1]; omega
  · by_cases h2 : w < n
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

private theorem remapPrefixWire_ge_new {m n k w : Nat} (hmn : m ≤ n) (hk : n ≤ k) (hw : ¬ w < k) :
    ¬ remapPrefixWire m n w < k - n + (m + 1) := by
  unfold remapPrefixWire
  by_cases h1 : w < m
  · omega
  · by_cases h2 : w < n
    · omega
    · simp [h1, h2]; omega

private theorem remapPrefixWire_eq_new {m n k : Nat} (hmn : m ≤ n) (hk : n ≤ k) :
    remapPrefixWire m n k = k - n + (m + 1) := by
  unfold remapPrefixWire
  have h1 : ¬ k < m := by omega
  have h2 : ¬ k < n := by omega
  simp [h1, h2]

/-- `restrictToPrefix m C` preserves well-formedness whenever `m ≤ C.numInputs`. -/
theorem restrictToPrefix_wellFormed {m : Nat} {C : FSWCircuit}
    (_hmn : m ≤ C.numInputs) (hwf : C.WellFormed) : (restrictToPrefix m C).WellFormed := by
  rcases hwf with ⟨hout, hgates⟩
  refine ⟨?_, ?_⟩
  · simp only [restrictToPrefix, List.length_cons, List.length_map]
    exact remapPrefixWire_lt hout
  · intro i hi
    cases i with
    | zero => trivial
    | succ j =>
        simp only [restrictToPrefix, List.length_cons, List.length_map] at hi
        have hj : j < C.gates.length := Nat.lt_of_succ_lt_succ hi
        have hgj := hgates j hj
        simp only [restrictToPrefix, List.getElem_cons_succ, List.getElem_map]
        cases hg : C.gates[j] with
        | const b => trivial
        | not a =>
            rw [hg] at hgj
            exact remapPrefixWire_lt hgj
        | and a b =>
            rw [hg] at hgj
            exact ⟨remapPrefixWire_lt hgj.1, remapPrefixWire_lt hgj.2⟩
        | or a b =>
            rw [hg] at hgj
            exact ⟨remapPrefixWire_lt hgj.1, remapPrefixWire_lt hgj.2⟩

private theorem evalTrace_remapPrefix (m n : Nat) (hmn : m ≤ n) (x : Word) (hx : x.length = m) :
    ∀ (gs : List GateOp) (valsOrig valsNew : List Bool),
      valsOrig.length ≥ n →
      valsNew.length = valsOrig.length - n + (m + 1) →
      (∀ w < valsOrig.length,
        valsNew.getD (remapPrefixWire m n w) false = valsOrig.getD w false) →
      ∀ w < valsOrig.length + gs.length,
        (evalTrace valsNew (gs.map (remapGateOp (remapPrefixWire m n)))).getD
          (remapPrefixWire m n w) false =
        (evalTrace valsOrig gs).getD w false
  | [], valsOrig, valsNew, _, _, hagree, w, hw => by
      simp only [List.length_nil, Nat.add_zero] at hw
      exact hagree w hw
  | g :: rest, valsOrig, valsNew, hlenOrig, hlenNew, hagree, w, hw => by
      have hwire : ∀ a : Nat,
          valsNew.getD (remapPrefixWire m n a) false = valsOrig.getD a false := by
        intro a
        by_cases ha : a < valsOrig.length
        · exact hagree a ha
        · have ha' : ¬ remapPrefixWire m n a < valsNew.length := by
            rw [hlenNew]; exact remapPrefixWire_ge_new hmn hlenOrig ha
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha'),
            List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt ha)]
      have hop : evalOp valsNew (remapGateOp (remapPrefixWire m n) g) = evalOp valsOrig g := by
        cases g with
        | const b => rfl
        | not a => simp only [remapGateOp, evalOp, hwire]
        | and a b => simp only [remapGateOp, evalOp, hwire]
        | or a b => simp only [remapGateOp, evalOp, hwire]
      simp only [List.map_cons, evalTrace, hop]
      apply evalTrace_remapPrefix m n hmn x hx rest
        (valsOrig ++ [evalOp valsOrig g]) (valsNew ++ [evalOp valsOrig g])
      · simp; omega
      · simp; omega
      · intro u hu
        simp only [List.length_append, List.length_singleton] at hu
        by_cases hult : u < valsOrig.length
        · have hrlt : remapPrefixWire m n u < valsNew.length := by
            rw [hlenNew]; exact remapPrefixWire_lt_new hlenOrig hult
          have hL : (valsNew ++ [evalOp valsOrig g]).getD (remapPrefixWire m n u) false =
              valsNew.getD (remapPrefixWire m n u) false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hrlt]
          have hR : (valsOrig ++ [evalOp valsOrig g]).getD u false = valsOrig.getD u false := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hult]
          rw [hL, hR, hagree u hult]
        · have hueq : u = valsOrig.length := by omega
          subst hueq
          have hreq : remapPrefixWire m n valsOrig.length = valsNew.length := by
            rw [hlenNew]; exact remapPrefixWire_eq_new hmn hlenOrig
          rw [hreq]
          simp [List.getD_eq_getElem?_getD]
      · simp only [List.length_append, List.length_cons] at hw ⊢
        omega

/-- Evaluating `restrictToPrefix m C` on `x` of length `m` equals evaluating `C` on
`x ++ List.replicate (C.numInputs - m) false`. -/
theorem restrictToPrefix_eval {m : Nat} {C : FSWCircuit}
    (hmn : m ≤ C.numInputs) (hwf : C.WellFormed) {x : Word} (hx : x.length = m) :
    (restrictToPrefix m C).eval x = C.eval (x ++ List.replicate (C.numInputs - m) false) := by
  unfold FSWCircuit.eval restrictToPrefix
  have hpad1 : padInput m x = x := padInput_eq_self hx
  have hlen2 : (x ++ List.replicate (C.numInputs - m) false).length = C.numInputs := by
    simp [hx]; omega
  have hpad2 : padInput C.numInputs (x ++ List.replicate (C.numInputs - m) false) =
      x ++ List.replicate (C.numInputs - m) false := padInput_eq_self hlen2
  rw [hpad1, hpad2]
  simp only [evalTrace, evalOp]
  apply evalTrace_remapPrefix m C.numInputs hmn x hx C.gates
    (x ++ List.replicate (C.numInputs - m) false) (x ++ [false])
  · omega
  · simp [hx, hlen2]
  · intro w hw
    rw [hlen2] at hw
    unfold remapPrefixWire
    by_cases hwm : w < m
    · simp only [hwm, ↓reduceIte]
      have hwx : w < x.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hwx]
    · simp only [hwm, ↓reduceIte, hw]
      have hgetL : (x ++ [false]).getD m false = false := by
        rw [← hx, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hgetR : (x ++ List.replicate (C.numInputs - m) false).getD w false = false := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        have hidx : w - x.length < C.numInputs - m := by omega
        simp [hidx]
      rw [hgetL, hgetR]
  · rw [hlen2]; exact hwf.1

/-- Any `n`-input size-`s` circuit for an `m`-prefix language (`m ≤ n`) restricts to an
`m`-input circuit of size `≤ s + 1`. -/
theorem hasCircuitSize_prefix_restrict {m n s : Nat} {T : Word}
    (hmn : m ≤ n) (h : HasCircuitSize (evalTable m T) n s) :
    HasCircuitSize (evalTable m T) m (s + 1) := by
  rcases h with ⟨C, hsz, hwf, hni, hev⟩
  refine ⟨restrictToPrefix m C, ?_, restrictToPrefix_wellFormed (by omega) hwf, rfl, ?_⟩
  · simp only [restrictToPrefix_size]; omega
  · intro x hx
    rw [restrictToPrefix_eval (by omega) hwf hx]
    have hlen : (x ++ List.replicate (C.numInputs - m) false).length = n := by
      simp [hx, hni]; omega
    rw [hev _ hlen]
    unfold evalTable
    have htk : (x ++ List.replicate (C.numInputs - m) false).take m = x.take m := by
      rw [List.take_append_of_le_length (by omega)]
    rw [htk]

/-- Recursive Shannon-expansion gate builder for a `2^d`-bit truth table reading input bits
starting at wire index `varIdx`, appended onto `base` existing wires. -/
def shannonBuild : (base varIdx d : Nat) → Word → List GateOp × Nat
  | base, _, 0, T => ([.const (T.getD 0 false)], base)
  | base, varIdx, d + 1, T =>
      let p0 := shannonBuild base (varIdx + 1) d (T.take (2 ^ d))
      let p1 := shannonBuild (base + p0.1.length) (varIdx + 1) d (T.drop (2 ^ d))
      let w := base + p0.1.length + p1.1.length
      let mux : List GateOp :=
        [.not varIdx, .and w p0.2, .and varIdx p1.2, .or (w + 1) (w + 2)]
      (p0.1 ++ p1.1 ++ mux, w + 3)

/-- Exact gate count of `shannonBuild` is `5 * 2 ^ d - 4`. -/
theorem shannonBuild_length (base varIdx d : Nat) (T : Word) :
    (shannonBuild base varIdx d T).1.length = 5 * 2 ^ d - 4 := by
  induction d generalizing base varIdx T with
  | zero => rfl
  | succ k ih =>
      simp only [shannonBuild, List.length_append, List.length_cons, List.length_nil, ih,
        Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega

/-- Output wire index of `shannonBuild` lies strictly below `base + gates.length`. -/
theorem shannonBuild_out_lt (base varIdx d : Nat) (T : Word) :
    (shannonBuild base varIdx d T).2 < base + (shannonBuild base varIdx d T).1.length := by
  cases d with
  | zero => simp [shannonBuild]
  | succ k =>
      simp only [shannonBuild, List.length_append, List.length_cons, List.length_nil]
      omega

/-- Every gate emitted by `shannonBuild` is well-formed whenever `varIdx + d ≤ base`. -/
theorem shannonBuild_wellFormed :
    ∀ (d base varIdx : Nat) (T : Word),
      varIdx + d ≤ base →
      ∀ (i : Nat) (hi : i < (shannonBuild base varIdx d T).1.length),
        ((shannonBuild base varIdx d T).1[i]'hi).WellFormed (base + i)
  | 0, base, varIdx, T, _, i, hi => by
      simp only [shannonBuild, List.length_singleton] at hi
      obtain rfl : i = 0 := by omega
      trivial
  | k + 1, base, varIdx, T, hle, i, hi => by
      simp only [shannonBuild] at hi ⊢
      let p0 := shannonBuild base (varIdx + 1) k (T.take (2 ^ k))
      let p1 := shannonBuild (base + p0.1.length) (varIdx + 1) k (T.drop (2 ^ k))
      let w := base + p0.1.length + p1.1.length
      let mux : List GateOp := [.not varIdx, .and w p0.2, .and varIdx p1.2, .or (w + 1) (w + 2)]
      change ((p0.1 ++ p1.1 ++ mux)[i]'hi).WellFormed (base + i)
      by_cases h0 : i < p0.1.length
      · have h0' : i < (p0.1 ++ p1.1).length := by simp; omega
        rw [List.getElem_append_left h0', List.getElem_append_left h0]
        exact shannonBuild_wellFormed k base (varIdx + 1) (T.take (2 ^ k)) (by omega) i h0
      · by_cases h1 : i < (p0.1 ++ p1.1).length
        · rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_not_lt h0)]
          have hj : i - p0.1.length < p1.1.length := by simp at h1; omega
          have hwf1 := shannonBuild_wellFormed k (base + p0.1.length) (varIdx + 1)
            (T.drop (2 ^ k)) (by omega) (i - p0.1.length) hj
          rwa [show base + p0.1.length + (i - p0.1.length) = base + i by omega] at hwf1
        · rw [List.getElem_append_right (Nat.le_of_not_lt h1)]
          have hw_eq : (p0.1 ++ p1.1).length = p0.1.length + p1.1.length := List.length_append
          have ho0 : p0.2 < base + p0.1.length := shannonBuild_out_lt base (varIdx + 1) k _
          have ho1 : p1.2 < base + p0.1.length + p1.1.length :=
            shannonBuild_out_lt (base + p0.1.length) (varIdx + 1) k _
          have hsub_lt : i - (p0.1 ++ p1.1).length < 4 := by
            have htot : (p0.1 ++ p1.1 ++ mux).length = (p0.1 ++ p1.1).length + 4 := by
              simp [mux]; omega
            have hi' : i < (p0.1 ++ p1.1 ++ mux).length := hi
            omega
          have hmux_wf : ∀ (r : Nat) (hr : r < mux.length),
              (mux[r]'hr).WellFormed (base + ((p0.1 ++ p1.1).length + r)) := by
            intro r hr
            match r with
            | 0 => simp only [mux, List.getElem_cons_zero, GateOp.WellFormed]; omega
            | 1 => simp only [mux, List.getElem_cons_succ, List.getElem_cons_zero, GateOp.WellFormed]; omega
            | 2 => simp only [mux, List.getElem_cons_succ, List.getElem_cons_zero, GateOp.WellFormed]; omega
            | 3 => simp only [mux, List.getElem_cons_succ, List.getElem_cons_zero, GateOp.WellFormed]; omega
            | _ + 4 => simp only [mux, List.length_cons, List.length_nil] at hr; omega
          have hbi : base + ((p0.1 ++ p1.1).length + (i - (p0.1 ++ p1.1).length)) = base + i := by omega
          rw [← hbi]
          exact hmux_wf (i - (p0.1 ++ p1.1).length) _

/-- Extract the length-`d` slice of `vals` starting at offset `varIdx`. -/
def wireSlice (vals : List Bool) (varIdx : Nat) : Nat → Word
  | 0 => []
  | d + 1 => vals.getD varIdx false :: wireSlice vals (varIdx + 1) d

/-- `wireSlice vals varIdx d` has length `d`. -/
@[simp] theorem wireSlice_length (vals : List Bool) (varIdx d : Nat) :
    (wireSlice vals varIdx d).length = d := by
  induction d generalizing varIdx with
  | zero => rfl
  | succ k ih => simp [wireSlice, ih]

/-- For `x` of length `≥ m`, `wireSlice x 0 m = x.take m`. -/
theorem wireSlice_zero_eq_take (x : Word) :
    ∀ (off d : Nat), off + d ≤ x.length → wireSlice x off d = (x.drop off).take d
  | _, 0, _ => by simp [wireSlice]
  | off, d + 1, hle => by
      have hoff : off < x.length := by omega
      have hdrop : x.drop off = x[off]'hoff :: x.drop (off + 1) := List.drop_eq_getElem_cons hoff
      rw [hdrop, List.take_succ_cons, wireSlice, wireSlice_zero_eq_take x (off + 1) d (by omega)]
      simp [List.getD_eq_getElem?_getD, hoff]

/-- Correctness of `shannonBuild`: evaluating its gates computes `T.getD (wordIndex slice) false`. -/
theorem shannonBuild_eval :
    ∀ (d varIdx : Nat) (vals T : Word),
      varIdx + d ≤ vals.length →
      T.length = 2 ^ d →
      (evalTrace vals (shannonBuild vals.length varIdx d T).1).getD
        (shannonBuild vals.length varIdx d T).2 false =
      T.getD (wordIndex (wireSlice vals varIdx d)) false
  | 0, varIdx, vals, T, _, _ => by
      simp only [shannonBuild, evalTrace_getD_head, evalOp, wireSlice, wordIndex]
  | k + 1, varIdx, vals, T, hle, hT => by
      simp only [shannonBuild]
      let p0 := shannonBuild vals.length (varIdx + 1) k (T.take (2 ^ k))
      let p1 := shannonBuild (vals.length + p0.1.length) (varIdx + 1) k (T.drop (2 ^ k))
      let v0 := evalTrace vals p0.1
      let v1 := evalTrace v0 p1.1
      let w := vals.length + p0.1.length + p1.1.length
      have hv0_len : v0.length = vals.length + p0.1.length := evalTrace_length vals p0.1
      have hv1_len : v1.length = w := by simp [v1, hv0_len, w]
      have hT0 : (T.take (2 ^ k)).length = 2 ^ k := by
        rw [List.length_take, hT, Nat.pow_succ]; omega
      have hT1 : (T.drop (2 ^ k)).length = 2 ^ k := by
        rw [List.length_drop, hT, Nat.pow_succ]; omega
      have ho0 : p0.2 < v0.length := by rw [hv0_len]; exact shannonBuild_out_lt _ _ _ _
      have ho1 : p1.2 < v1.length := by
        rw [hv1_len]; exact shannonBuild_out_lt _ _ _ _
      have hvar_lt : varIdx < vals.length := by omega
      have hvar_v1 : v1.getD varIdx false = vals.getD varIdx false := by
        rw [show v1 = evalTrace vals (p0.1 ++ p1.1) from (evalTrace_append vals p0.1 p1.1).symm]
        exact evalTrace_getD_lt vals (p0.1 ++ p1.1) hvar_lt
      have ho0_v1 : v1.getD p0.2 false = v0.getD p0.2 false :=
        evalTrace_getD_lt v0 p1.1 ho0
      have heval0 : v0.getD p0.2 false = (T.take (2 ^ k)).getD (wordIndex (wireSlice vals (varIdx + 1) k)) false :=
        shannonBuild_eval k (varIdx + 1) vals (T.take (2 ^ k)) (by omega) hT0
      have hslice_v0 : wireSlice v0 (varIdx + 1) k = wireSlice vals (varIdx + 1) k := by
        have haux : ∀ (off len : Nat), off + len ≤ vals.length → wireSlice v0 off len = wireSlice vals off len := by
          intro off len
          induction len generalizing off with
          | zero => intro _; rfl
          | succ r ihr =>
              intro hr
              unfold wireSlice
              rw [evalTrace_getD_lt vals p0.1 (by omega : off < vals.length), ihr (off + 1) (by omega)]
        exact haux (varIdx + 1) k (by omega)
      have heval1 : v1.getD p1.2 false = (T.drop (2 ^ k)).getD (wordIndex (wireSlice vals (varIdx + 1) k)) false := by
        have h1 := shannonBuild_eval k (varIdx + 1) v0 (T.drop (2 ^ k)) (by rw [hv0_len]; omega) hT1
        rw [hv0_len] at h1
        rw [hslice_v0] at h1
        exact h1
      change (evalTrace vals (p0.1 ++ p1.1 ++ [.not varIdx, .and w p0.2, .and varIdx p1.2, .or (w + 1) (w + 2)])).getD
        (w + 3) false = _
      rw [evalTrace_append, evalTrace_append]
      let s1 := v1 ++ [evalOp v1 (.not varIdx)]
      let s2 := s1 ++ [evalOp s1 (.and w p0.2)]
      let s3 := s2 ++ [evalOp s2 (.and varIdx p1.2)]
      have hs1_len : s1.length = w + 1 := by simp [s1, hv1_len]
      have hs2_len : s2.length = w + 2 := by simp [s2, hs1_len]
      have hs3_len : s3.length = w + 3 := by simp [s3, hs2_len]
      have hmux_eval : (evalTrace v1 [.not varIdx, .and w p0.2, .and varIdx p1.2, .or (w + 1) (w + 2)]).getD
          (w + 3) false =
          ((!v1.getD varIdx false && v1.getD p0.2 false) || (v1.getD varIdx false && v1.getD p1.2 false)) := by
        simp only [evalTrace]
        change (s3 ++ [evalOp s3 (.or (w + 1) (w + 2))]).getD (w + 3) false = _
        rw [show w + 3 = s3.length from hs3_len.symm]
        have hstep3 : (s3 ++ [evalOp s3 (.or (w + 1) (w + 2))]).getD s3.length false =
            evalOp s3 (.or (w + 1) (w + 2)) := by
          simp [List.getD_eq_getElem?_getD]
        rw [hstep3]
        simp only [evalOp]
        have h1w : s1.getD w false = !v1.getD varIdx false := by
          rw [← hv1_len]; simp [s1, evalOp, List.getD_eq_getElem?_getD]
        have h1p0 : s1.getD p0.2 false = v1.getD p0.2 false := by
          have hp0lt : p0.2 < v1.length := by rw [hv1_len]; rw [hv0_len] at ho0; omega
          simp [s1, List.getD_eq_getElem?_getD, List.getElem?_append_left hp0lt]
        have h2var : s2.getD varIdx false = v1.getD varIdx false := by
          have hvlt : varIdx < v1.length := by rw [hv1_len]; omega
          have hvlt1 : varIdx < s1.length := by rw [hs1_len]; omega
          rw [show s2.getD varIdx false = s1.getD varIdx false by
            simp [s2, List.getD_eq_getElem?_getD, List.getElem?_append_left hvlt1]]
          simp [s1, List.getD_eq_getElem?_getD, List.getElem?_append_left hvlt]
        have h2p1 : s2.getD p1.2 false = v1.getD p1.2 false := by
          have hp1lt1 : p1.2 < s1.length := by rw [hs1_len, ← hv1_len]; omega
          rw [show s2.getD p1.2 false = s1.getD p1.2 false by
            simp [s2, List.getD_eq_getElem?_getD, List.getElem?_append_left hp1lt1]]
          simp [s1, List.getD_eq_getElem?_getD, List.getElem?_append_left ho1]
        have h3a : s3.getD (w + 1) false = (!v1.getD varIdx false && v1.getD p0.2 false) := by
          have hlt2 : w + 1 < s2.length := by rw [hs2_len]; omega
          rw [show s3.getD (w + 1) false = s2.getD (w + 1) false by
            simp [s3, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt2]]
          rw [show w + 1 = s1.length from hs1_len.symm]
          have hget : (s1 ++ [evalOp s1 (.and w p0.2)]).getD s1.length false = evalOp s1 (.and w p0.2) := by
            simp [List.getD_eq_getElem?_getD]
          change (s1 ++ [evalOp s1 (.and w p0.2)]).getD s1.length false = _
          rw [hget, evalOp, h1w, h1p0]
        have h3b : s3.getD (w + 2) false = (v1.getD varIdx false && v1.getD p1.2 false) := by
          rw [show w + 2 = s2.length from hs2_len.symm]
          have hget : (s2 ++ [evalOp s2 (.and varIdx p1.2)]).getD s2.length false =
              evalOp s2 (.and varIdx p1.2) := by
            simp [List.getD_eq_getElem?_getD]
          change (s2 ++ [evalOp s2 (.and varIdx p1.2)]).getD s2.length false = _
          rw [hget, evalOp, h2var, h2p1]
        rw [h3a, h3b]
      change (evalTrace v1 [.not varIdx, .and w p0.2, .and varIdx p1.2, .or (w + 1) (w + 2)]).getD
        (w + 3) false = _
      rw [hmux_eval, hvar_v1, ho0_v1, heval0, heval1]
      let idx := wordIndex (wireSlice vals (varIdx + 1) k)
      have hidx_lt : idx < 2 ^ k := by
        simpa [wireSlice_length] using wordIndex_lt (wireSlice vals (varIdx + 1) k)
      simp only [wireSlice, wordIndex, wireSlice_length]
      cases hb : vals.getD varIdx false with
      | false =>
          simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false,
            Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_lt,
            ← List.getD_eq_getElem?_getD]
      | true =>
          simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_or, ↓reduceIte]
          rw [List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

/-- Constructive Shannon-tree circuit on `n ≥ m` inputs computing `evalTable m T` in `5 * 2^m - 4` gates. -/
def shannonTreeCircuit (n m : Nat) (T : Word) : FSWCircuit :=
  let built := shannonBuild n 0 m T
  { numInputs := n, gates := built.1, output := built.2 }

/-- Exact gate count of `shannonTreeCircuit n m T` is `5 * 2 ^ m - 4 ≤ 5 * 2 ^ m`. -/
theorem shannonTreeCircuit_size_le (n m : Nat) (T : Word) :
    (shannonTreeCircuit n m T).size ≤ 5 * 2 ^ m := by
  simp only [shannonTreeCircuit, FSWCircuit.size, shannonBuild_length]
  omega

/-- `shannonTreeCircuit n m T` computes `evalTable m T` on length-`n` inputs whenever `m ≤ n` and `|T| = 2^m`. -/
theorem shannonTreeCircuit_computes {n m : Nat} {T : Word}
    (hmn : m ≤ n) (hT : T.length = 2 ^ m) :
    ComputesSlice (shannonTreeCircuit n m T) (evalTable m T) n := by
  refine ⟨⟨shannonBuild_out_lt n 0 m T, shannonBuild_wellFormed m n 0 T (by omega)⟩, rfl, ?_⟩
  intro x hx
  unfold FSWCircuit.eval shannonTreeCircuit
  rw [padInput_eq_self hx]
  have hev := shannonBuild_eval m 0 x T (by omega) hT
  rw [hx] at hev
  rw [hev, wireSlice_zero_eq_take x 0 m (by omega), List.drop_zero]
  rfl

/-- Constant-`false` 1-gate circuit on `n` inputs. -/
def constFalseCircuit (n : Nat) : FSWCircuit :=
  { numInputs := n, gates := [.const false], output := n }

/-- `constFalseCircuit n` computes `fun _ => false` in `1` gate. -/
theorem constFalseCircuit_computes (n : Nat) :
    (constFalseCircuit n).size = 1 ∧ ComputesSlice (constFalseCircuit n) (fun _ => false) n := by
  refine ⟨rfl, ⟨⟨by simp [constFalseCircuit], fun i hi => ?_⟩, rfl, fun x hx => ?_⟩⟩
  · simp only [constFalseCircuit, List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    trivial
  · unfold constFalseCircuit FSWCircuit.eval
    rw [padInput_eq_self hx, ← hx, evalTrace_getD_head]
    rfl

/-! ## Section 3: Finite Circuit Enumeration & Constructive Shannon Counting (`lexFirstHardTT`) -/

/-- All well-formed gate operations referencing wires strictly below `w`. -/
def allGatesAt (w : Nat) : List GateOp :=
  [.const false, .const true] ++
    (List.range w).map GateOp.not ++
    (List.range w).flatMap (fun a => (List.range w).map (fun b => GateOp.and a b)) ++
    (List.range w).flatMap (fun a => (List.range w).map (fun b => GateOp.or a b))

private theorem length_flatMap_le {α β : Type} (f : α → List β) (K : Nat) :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ K) → (xs.flatMap f).length ≤ xs.length * K
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      have h1 := h x (List.mem_cons_self ..)
      have h2 := length_flatMap_le f K xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
      have hmul : (xs.length + 1) * K = xs.length * K + K := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Exact size bound `(allGatesAt w).length ≤ 4 * (w + 1) ^ 2`. -/
theorem allGatesAt_length_le (w : Nat) : (allGatesAt w).length ≤ 4 * (w + 1) ^ 2 := by
  unfold allGatesAt
  have h1 : ((List.range w).flatMap (fun a => (List.range w).map (fun b => GateOp.and a b))).length ≤ w * w := by
    simpa [List.length_range] using
      length_flatMap_le (fun a => (List.range w).map (fun b => GateOp.and a b)) w (List.range w)
        (fun _ _ => by simp)
  have h2 : ((List.range w).flatMap (fun a => (List.range w).map (fun b => GateOp.or a b))).length ≤ w * w := by
    simpa [List.length_range] using
      length_flatMap_le (fun a => (List.range w).map (fun b => GateOp.or a b)) w (List.range w)
        (fun _ _ => by simp)
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_range]
  have hsq : (w + 1) ^ 2 = w * w + 2 * w + 1 := by
    rw [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.add_mul, Nat.mul_one, Nat.one_mul]
    omega
  omega

/-- Completeness of `allGatesAt w`: every well-formed gate below wire `w` appears in `allGatesAt w`. -/
theorem mem_allGatesAt_of_wellFormed {w : Nat} {g : GateOp} (hg : g.WellFormed w) :
    g ∈ allGatesAt w := by
  unfold allGatesAt
  cases g with
  | const b =>
      cases b <;> simp
  | not a =>
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨a, hg, rfl⟩))
  | and a b =>
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inr ⟨a, hg.1, b, hg.2, rfl⟩)
  | or a b =>
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inr ⟨a, hg.1, b, hg.2, rfl⟩

/-- Enumerate all well-formed gate lists of length `g` on `m` inputs. -/
def allGateLists (m : Nat) : Nat → List (List GateOp)
  | 0 => [[]]
  | g + 1 =>
      (allGateLists m g).flatMap (fun gs => (allGatesAt (m + g)).map (fun op => gs ++ [op]))

/-- Length upper bound for `allGateLists m g`. -/
theorem allGateLists_length_le (m g : Nat) :
    (allGateLists m g).length ≤ (4 * (m + g + 1) ^ 2) ^ g := by
  induction g with
  | zero => simp [allGateLists]
  | succ k ih =>
      unfold allGateLists
      have hstep := length_flatMap_le
        (fun gs => (allGatesAt (m + k)).map (fun op => gs ++ [op]))
        (4 * (m + (k + 1) + 1) ^ 2)
        (allGateLists m k)
        (fun _ _ => by
          simp only [List.length_map]
          have h1 := allGatesAt_length_le (m + k)
          have h2 : (m + k + 1) ^ 2 ≤ (m + (k + 1) + 1) ^ 2 :=
            Nat.pow_le_pow_left (by omega) 2
          omega)
      have hbase : (4 * (m + k + 1) ^ 2) ^ k ≤ (4 * (m + (k + 1) + 1) ^ 2) ^ k :=
        Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)) k
      calc
        ((allGateLists m k).flatMap _).length
            ≤ (allGateLists m k).length * (4 * (m + (k + 1) + 1) ^ 2) := hstep
        _ ≤ (4 * (m + k + 1) ^ 2) ^ k * (4 * (m + (k + 1) + 1) ^ 2) :=
            Nat.mul_le_mul_right _ ih
        _ ≤ (4 * (m + (k + 1) + 1) ^ 2) ^ k * (4 * (m + (k + 1) + 1) ^ 2) :=
            Nat.mul_le_mul_right _ hbase
        _ = (4 * (m + (k + 1) + 1) ^ 2) ^ (k + 1) := (Nat.pow_succ _ k).symm

/-- Every well-formed gate list of length `g` on `m` inputs belongs to `allGateLists m g`. -/
theorem mem_allGateLists_of_wellFormed (m : Nat) :
    ∀ (g : Nat) (gs : List GateOp),
      gs.length = g →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].WellFormed (m + i)) →
      gs ∈ allGateLists m g
  | 0, gs, hlen, _ => by
      have hnil : gs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil; simp [allGateLists]
  | k + 1, gs, hlen, hwf => by
      have hsplit : ∃ (init : List GateOp) (last : GateOp), gs = init ++ [last] := by
        have haux : ∀ (l : List GateOp), l ≠ [] → ∃ init last, l = init ++ [last] := by
          intro l
          induction l with
          | nil => intro h; exact False.elim (h rfl)
          | cons a tl ih =>
              intro _
              cases tl with
              | nil => exact ⟨[], a, rfl⟩
              | cons b tl' =>
                  obtain ⟨init, last, htl⟩ := ih (by simp)
                  exact ⟨a :: init, last, by simp [htl]⟩
        exact haux gs (fun h => by rw [h] at hlen; cases hlen)
      rcases hsplit with ⟨init, last, hgs⟩
      have hinit_len : init.length = k := by
        rw [hgs, List.length_append, List.length_singleton] at hlen; omega
      unfold allGateLists
      simp only [List.mem_flatMap, List.mem_map]
      refine ⟨init, mem_allGateLists_of_wellFormed m k init hinit_len (fun i hi => ?_), last, ?_, hgs.symm⟩
      · have hi' : i < gs.length := by omega
        have h := hwf i hi'
        have hget : gs[i]'hi' = init[i]'hi := by
          have : (init ++ [last])[i]'(by rw [← hgs]; exact hi') = init[i]'hi :=
            List.getElem_append_left hi
          simpa [hgs] using this
        rwa [hget] at h
      · have hlast_lt : k < gs.length := by omega
        have hlast := hwf k hlast_lt
        have hget : gs[k]'hlast_lt = last := by
          have hlt' : k < (init ++ [last]).length := by rw [← hgs]; exact hlast_lt
          have h1 : (init ++ [last])[k]'hlt' = last := by
            rw [List.getElem_append_right (by omega)]
            simp [hinit_len]
          exact (List.getElem_of_eq hgs hlast_lt).trans h1
        rw [hget] at hlast
        exact mem_allGatesAt_of_wellFormed hlast

/-- Enumerate all well-formed `FSWCircuit`s on `m` inputs with exact gate count `g`. -/
def allCircuitsOfSize (m g : Nat) : List FSWCircuit :=
  (allGateLists m g).flatMap (fun gs => (List.range (m + g)).map (fun out => ⟨m, gs, out⟩))

/-- Enumerate all well-formed `FSWCircuit`s on `m` inputs with gate count `≤ s`. -/
def allCircuits (m s : Nat) : List FSWCircuit :=
  (List.range (s + 1)).flatMap (fun g => allCircuitsOfSize m g)

/-- Exact count of enumerated well-formed `m`-input circuits of size `≤ s`. -/
def countCircuits (m s : Nat) : Nat := (allCircuits m s).length

/-- Completeness of `allCircuits`: every well-formed `m`-input circuit of size `≤ s` is listed. -/
theorem mem_allCircuits_of_wellFormed {m s : Nat} {C : FSWCircuit}
    (hwf : C.WellFormed) (hni : C.numInputs = m) (hsz : C.size ≤ s) :
    C ∈ allCircuits m s := by
  rcases C with ⟨ni, gs, out⟩
  simp only at hni
  subst hni
  simp only [FSWCircuit.size] at hsz
  unfold allCircuits allCircuitsOfSize
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨gs.length, by omega, gs, mem_allGateLists_of_wellFormed ni gs.length gs rfl hwf.2, out, hwf.1, rfl⟩

/-- Explicit upper bound `countCircuits m s ≤ (4 * (m + s + 1) ^ 2) ^ (s + 1)`. -/
theorem countCircuits_le (m s : Nat) :
    countCircuits m s ≤ (4 * (m + s + 1) ^ 2) ^ (s + 1) := by
  unfold countCircuits allCircuits
  have h1 : ∀ g ∈ List.range (s + 1),
      (allCircuitsOfSize m g).length ≤ (m + s) * (4 * (m + s + 1) ^ 2) ^ s := by
    intro g hg
    have hgle : g ≤ s := Nat.lt_succ_iff.mp (List.mem_range.mp hg)
    unfold allCircuitsOfSize
    have hf := length_flatMap_le
      (fun gs => (List.range (m + g)).map (fun out => FSWCircuit.mk m gs out))
      (m + s) (allGateLists m g) (fun _ _ => by simp; omega)
    have hgl := allGateLists_length_le m g
    have hbase : 1 ≤ 4 * (m + s + 1) ^ 2 := by
      have hp : 1 ≤ (m + s + 1) ^ 2 := Nat.one_le_pow 2 (m + s + 1) (Nat.succ_pos _)
      omega
    have hpow : (4 * (m + g + 1) ^ 2) ^ g ≤ (4 * (m + s + 1) ^ 2) ^ s :=
      Nat.le_trans
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 2)) g)
        (Nat.pow_le_pow_right hbase hgle)
    calc
      ((allGateLists m g).flatMap _).length ≤ (allGateLists m g).length * (m + s) := hf
      _ ≤ (4 * (m + g + 1) ^ 2) ^ g * (m + s) := Nat.mul_le_mul_right _ hgl
      _ ≤ (4 * (m + s + 1) ^ 2) ^ s * (m + s) := Nat.mul_le_mul_right _ hpow
      _ = (m + s) * (4 * (m + s + 1) ^ 2) ^ s := Nat.mul_comm _ _
  have htot := length_flatMap_le (fun g => allCircuitsOfSize m g)
    ((m + s) * (4 * (m + s + 1) ^ 2) ^ s) (List.range (s + 1)) h1
  rw [List.length_range] at htot
  have hprod : (s + 1) * (m + s) ≤ 4 * (m + s + 1) ^ 2 := by
    have h1 : s + 1 ≤ m + s + 1 := by omega
    have h2 : m + s ≤ m + s + 1 := by omega
    have hm := Nat.mul_le_mul h1 h2
    rw [← Nat.pow_two] at hm
    omega
  calc
    ((List.range (s + 1)).flatMap (fun g => allCircuitsOfSize m g)).length
        ≤ (s + 1) * ((m + s) * (4 * (m + s + 1) ^ 2) ^ s) := htot
    _ = ((s + 1) * (m + s)) * (4 * (m + s + 1) ^ 2) ^ s := (Nat.mul_assoc _ _ _).symm
    _ ≤ (4 * (m + s + 1) ^ 2) * (4 * (m + s + 1) ^ 2) ^ s := Nat.mul_le_mul_right _ hprod
    _ = (4 * (m + s + 1) ^ 2) ^ (s + 1) := (Nat.mul_comm _ _).trans (Nat.pow_succ _ s).symm

/-- Elementary inequality `n + 1 ≤ 2 ^ n` for all `n : Nat`. -/
theorem nat_succ_le_two_pow (n : Nat) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
      rw [Nat.pow_succ]
      omega

/-- Explicit numeric counting threshold: whenever `1 ≤ m` and `(2 * m + 4) * (s + 1) < 2 ^ m`,
`countCircuits m s < 2 ^ (2 ^ m)`. -/
theorem countCircuits_lt_two_pow_two_pow {m s : Nat} (hm : 1 ≤ m)
    (hbound : (2 * m + 4) * (s + 1) < 2 ^ m) :
    countCircuits m s < 2 ^ (2 ^ m) := by
  have hs_le : s ≤ 2 ^ m := by
    have h1 : s + 1 ≤ (2 * m + 4) * (s + 1) := Nat.le_mul_of_pos_left (s + 1) (by omega)
    omega
  have hm_le : m + 1 ≤ 2 ^ m := nat_succ_le_two_pow m
  have hw : m + s + 1 ≤ 2 ^ (m + 1) := by
    rw [Nat.pow_succ]
    omega
  have h4w : 4 * (m + s + 1) ^ 2 ≤ 2 ^ (2 * m + 4) := by
    have hsq : (m + s + 1) ^ 2 ≤ (2 ^ (m + 1)) ^ 2 := Nat.pow_le_pow_left hw 2
    rw [← Nat.pow_mul] at hsq
    have hmul := Nat.mul_le_mul_left 4 hsq
    have heq : 4 * 2 ^ ((m + 1) * 2) = 2 ^ (2 * m + 4) := by
      have h4 : 4 = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_add]
      congr 1; omega
    exact heq ▸ hmul
  have hpow : (4 * (m + s + 1) ^ 2) ^ (s + 1) ≤ 2 ^ ((2 * m + 4) * (s + 1)) := by
    have hp := Nat.pow_le_pow_left h4w (s + 1)
    rwa [← Nat.pow_mul] at hp
  have hstrict : 2 ^ ((2 * m + 4) * (s + 1)) < 2 ^ (2 ^ m) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) hbound
  exact Nat.lt_of_le_of_lt (Nat.le_trans (countCircuits_le m s) hpow) hstrict

/-- All `2^m`-bit truth tables computable by some `m`-input circuit of size `≤ s`. -/
def coveredTables (m s : Nat) : List Word :=
  (allCircuits m s).map (circuitTable m)

/-- Length of `coveredTables m s` equals `countCircuits m s`. -/
@[simp] theorem coveredTables_length (m s : Nat) :
    (coveredTables m s).length = countCircuits m s := by
  simp [coveredTables, countCircuits]

/-- Every language slice computed by an `m`-input circuit of size `≤ s` yields a table in `coveredTables m s`. -/
theorem mem_coveredTables_of_hasCircuitSize {m s : Nat} {T : Word}
    (hT : T.length = 2 ^ m) (h : HasCircuitSize (evalTable m T) m s) :
    T ∈ coveredTables m s := by
  rcases h with ⟨C, hsz, hwf, hni, hev⟩
  unfold coveredTables
  refine List.mem_map.mpr ⟨C, mem_allCircuits_of_wellFormed hwf hni hsz, ?_⟩
  refine List.ext_getElem (by simp [hT]) (fun i hi1 hi2 => ?_)
  simp only [circuitTable, List.getElem_map]
  have hi_w : i < (wordsOfLen m).length := by simpa [circuitTable] using hi1
  let w := (wordsOfLen m)[i]'hi_w
  have hxlen : w.length = m := (mem_wordsOfLen_iff m w).mp (List.getElem_mem hi_w)
  rw [hev w hxlen]
  unfold evalTable
  have htk : w.take m = w := by rw [← hxlen, List.take_length]
  rw [htk, wordIndex_wordsOfLen_getElem m i hi_w]
  simp [List.getD_eq_getElem?_getD, hi2]

/-- Conversely, every table `T ∈ coveredTables m s` has an `m`-input circuit of size `≤ s`. -/
theorem hasCircuitSize_of_mem_coveredTables {m s : Nat} {T : Word}
    (hmem : T ∈ coveredTables m s) :
    HasCircuitSize (evalTable m T) m s := by
  unfold coveredTables at hmem
  rcases List.mem_map.mp hmem with ⟨C, hC, rfl⟩
  unfold allCircuits allCircuitsOfSize at hC
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hC
  rcases hC with ⟨g, hg, gs, hgs, out, hout, rfl⟩
  have hwf_gs : ∀ (m' g' : Nat) (l : List GateOp),
      l ∈ allGateLists m' g' → l.length = g' ∧ ∀ i (hi : i < l.length), l[i].WellFormed (m' + i) := by
    intro m' g'
    induction g' with
    | zero =>
        intro l hl
        simp only [allGateLists, List.mem_singleton] at hl
        subst hl
        exact ⟨rfl, fun _ hi => by cases hi⟩
    | succ k ih =>
        intro l hl
        simp only [allGateLists, List.mem_flatMap, List.mem_map] at hl
        rcases hl with ⟨init, hinit, op, hop, rfl⟩
        obtain ⟨hilen, hiwf⟩ := ih init hinit
        have hop_wf : op.WellFormed (m' + k) := by
          unfold allGatesAt at hop
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
            List.mem_map, List.mem_flatMap, List.mem_range] at hop
          rcases hop with (((rfl | rfl) | ⟨a, ha, rfl⟩) | ⟨a, ha, b, hb, rfl⟩) | ⟨a, ha, b, hb, rfl⟩
          · trivial
          · trivial
          · exact ha
          · exact ⟨ha, hb⟩
          · exact ⟨ha, hb⟩
        refine ⟨by simp [hilen], fun i hi => ?_⟩
        by_cases hilt : i < init.length
        · rw [List.getElem_append_left hilt]; exact hiwf i hilt
        · have hieq : i = init.length := by simp at hi; omega
          subst hieq
          rw [List.getElem_append_right (Nat.le_refl _)]
          simp only [Nat.sub_self, List.getElem_singleton, hilen]
          exact hop_wf
  obtain ⟨hgslen, hgswf⟩ := hwf_gs m g gs hgs
  refine ⟨⟨m, gs, out⟩, by simp [FSWCircuit.size, hgslen]; omega,
    ⟨by simpa [hgslen] using hout, hgswf⟩, rfl, ?_⟩
  intro x hx
  exact (evalTable_circuitTable m ⟨m, gs, out⟩ hx).symm

/-- Pigeonhole lemma for finite lists: if `xs` has no duplicates and `ys.length < xs.length`,
then some element of `xs` is absent from `ys`. -/
theorem exists_not_mem_of_nodup_length_lt {α : Type} [DecidableEq α] :
    ∀ {xs ys : List α}, xs.Nodup → ys.length < xs.length → ∃ x ∈ xs, x ∉ ys
  | [], _, _, hlt => by simp at hlt
  | x :: xs, ys, hnd, hlt => by
      by_cases hx : x ∈ ys
      · have hnd' : xs.Nodup := (List.nodup_cons.mp hnd).2
        have hnot : x ∉ xs := (List.nodup_cons.mp hnd).1
        have hlen_er : (ys.erase x).length < xs.length := by
          have h1 := List.length_erase_of_mem hx
          have hpos : 0 < ys.length := List.length_pos_of_mem hx
          simp only [List.length_cons] at hlt
          omega
        obtain ⟨z, hz_xs, hz_not⟩ := exists_not_mem_of_nodup_length_lt hnd' hlen_er
        refine ⟨z, List.mem_cons_of_mem _ hz_xs, fun hz_ys => hz_not ?_⟩
        have hne : z ≠ x := fun heq => hnot (heq ▸ hz_xs)
        exact (List.mem_erase_of_ne hne).mpr hz_ys
      · exact ⟨x, List.mem_cons_self .., hx⟩

/-- Lexicographically-first `2^m`-bit truth table not computed by any `m`-input circuit of size `≤ s`. -/
def lexFirstHardTT (m s : Nat) : Word :=
  ((wordsOfLen (2 ^ m)).find? (fun T => !(coveredTables m s).contains T)).getD
    (List.replicate (2 ^ m) false)

private theorem find?_eq_some_of_exists {α : Type} {xs : List α} {p : α → Bool}
    (h : ∃ x ∈ xs, p x = true) :
    ∃ x : α, xs.find? p = some x := by
  induction xs with
  | nil => rcases h with ⟨_, hmem, _⟩; cases hmem
  | cons a rest ih =>
      simp only [List.find?]
      cases hpa : p a with
      | true => exact ⟨a, rfl⟩
      | false =>
          rcases h with ⟨x, hmem, hpx⟩
          rcases List.mem_cons.mp hmem with rfl | hrest
          · rw [hpa] at hpx; cases hpx
          · exact ih ⟨x, hrest, hpx⟩

private theorem find?_prefix_false {α : Type} :
    ∀ {xs : List α} {p : α → Bool} {i j : Nat} {hi : i < xs.length} {hj : j < xs.length},
      xs.find? p = some (xs[j]'hj) →
      i < j →
      xs.Nodup →
      p (xs[i]'hi) = false
  | [], _, _, _, hi, _, _, _, _ => by cases hi
  | a :: rest, p, i, j, hi, hj, hfind, hij, hnd => by
      simp only [List.find?] at hfind
      cases hpa : p a with
      | true =>
          rw [hpa] at hfind
          simp only [Option.some.injEq] at hfind
          cases j with
          | zero => omega
          | succ j' =>
              have hnot := (List.nodup_cons.mp hnd).1
              have hmem : rest[j']'(Nat.lt_of_succ_lt_succ hj) ∈ rest := List.getElem_mem _
              simp only [List.getElem_cons_succ] at hfind
              exact False.elim (hnot (hfind ▸ hmem))
      | false =>
          rw [hpa] at hfind
          cases i with
          | zero => exact hpa
          | succ i' =>
              cases j with
              | zero => omega
              | succ j' =>
                  have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
                  have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
                  simp only [List.getElem_cons_succ] at hfind ⊢
                  exact find?_prefix_false (hi := hi') (hj := hj') hfind
                    (Nat.lt_of_succ_lt_succ hij) (List.nodup_cons.mp hnd).2

/-- **Constructive Shannon Hard Truth Table Theorem (`lexFirstHardTT_spec`, choice-free):**
Whenever `countCircuits m s < 2 ^ (2 ^ m)`, `lexFirstHardTT m s` has length `2 ^ m`, is not
computed by any `m`-input circuit of size `≤ s`, and is strictly lexicographically minimal with
this property (every strictly smaller truth table IS computed by a circuit of size `≤ s`). -/
theorem lexFirstHardTT_spec {m s : Nat} (hcnt : countCircuits m s < 2 ^ (2 ^ m)) :
    (lexFirstHardTT m s).length = 2 ^ m ∧
    lexFirstHardTT m s ∉ coveredTables m s ∧
    ¬ HasCircuitSize (evalTable m (lexFirstHardTT m s)) m s ∧
    (∀ T' : Word, T'.length = 2 ^ m → wordLexLt T' (lexFirstHardTT m s) = true →
      HasCircuitSize (evalTable m T') m s) := by
  have hlt : (coveredTables m s).length < (wordsOfLen (2 ^ m)).length := by
    simp [hcnt]
  obtain ⟨T₀, hT₀_mem, hT₀_not⟩ :=
    exists_not_mem_of_nodup_length_lt (wordsOfLen_nodup (2 ^ m)) hlt
  have hex : ∃ T ∈ wordsOfLen (2 ^ m), (!(coveredTables m s).contains T) = true := by
    refine ⟨T₀, hT₀_mem, ?_⟩
    cases hc : (coveredTables m s).contains T₀ with
    | false => rfl
    | true => exact False.elim (hT₀_not (List.contains_iff_mem.mp hc))
  obtain ⟨T, hfind⟩ := find?_eq_some_of_exists (p := fun U => !(coveredTables m s).contains U) hex
  have hdef : lexFirstHardTT m s = T := by
    unfold lexFirstHardTT
    rw [hfind]
    rfl
  have hT_mem : T ∈ wordsOfLen (2 ^ m) := List.mem_of_find?_eq_some hfind
  have hT_len : T.length = 2 ^ m := (mem_wordsOfLen_iff (2 ^ m) T).mp hT_mem
  have hT_not : T ∉ coveredTables m s := by
    have hp := List.find?_some hfind
    intro hmem
    have hc : (coveredTables m s).contains T = true := List.contains_iff_mem.mpr hmem
    rw [hc] at hp
    cases hp
  have hnot_sz : ¬ HasCircuitSize (evalTable m T) m s :=
    fun hsz => hT_not (mem_coveredTables_of_hasCircuitSize hT_len hsz)
  refine ⟨hdef ▸ hT_len, hdef ▸ hT_not, hdef ▸ hnot_sz, ?_⟩
  intro T' hT'_len hlex
  rw [hdef] at hlex
  have hidx_lt : wordIndex T' < wordIndex T :=
    (wordLexLt_iff_wordIndex_lt (hT'_len.trans hT_len.symm)).mp hlex
  have hi : wordIndex T' < (wordsOfLen (2 ^ m)).length := by
    rw [wordsOfLen_length, ← hT'_len]; exact wordIndex_lt T'
  have hj : wordIndex T < (wordsOfLen (2 ^ m)).length := by
    rw [wordsOfLen_length, ← hT_len]; exact wordIndex_lt T
  have hfind' : (wordsOfLen (2 ^ m)).find? (fun U => !(coveredTables m s).contains U) =
      some ((wordsOfLen (2 ^ m))[wordIndex T]'hj) := by
    rw [wordsOfLen_getElem_wordIndex (2 ^ m) T hT_len]; exact hfind
  have hpf := find?_prefix_false (hi := hi) (hj := hj) hfind' hidx_lt (wordsOfLen_nodup (2 ^ m))
  rw [wordsOfLen_getElem_wordIndex (2 ^ m) T' hT'_len] at hpf
  have hcov : T' ∈ coveredTables m s := by
    cases hc : (coveredTables m s).contains T' with
    | true => exact List.contains_iff_mem.mp hc
    | false => rw [hc] at hpf; cases hpf
  exact hasCircuitSize_of_mem_coveredTables hcov

/-- Constructive existence of a hard Boolean function `f : (Fin m → Bool) → Bool` outside
`SIZE(s)` whenever `countCircuits m s < 2 ^ (2 ^ m)`. -/
theorem exists_hard_fin_fn {m s : Nat} (hcnt : countCircuits m s < 2 ^ (2 ^ m)) :
    ∃ f : (Fin m → Bool) → Bool, ¬ HasCircuitSize (ofFinFn m f) m s := by
  let T := lexFirstHardTT m s
  let f : (Fin m → Bool) → Bool := fun v => evalTable m T (List.ofFn v)
  refine ⟨f, fun hsz => (lexFirstHardTT_spec hcnt).2.2.1 ?_⟩
  rcases hsz with ⟨C, hCsz, hwf, hni, hev⟩
  refine ⟨C, hCsz, hwf, hni, fun x hx => ?_⟩
  rw [hev x hx]
  unfold ofFinFn f
  have hlist : List.ofFn (fun i : Fin m => x.getD i.val false) = x := by
    refine List.ext_getElem (by simp [hx]) (fun i hi1 hi2 => ?_)
    simp [List.getD_eq_getElem?_getD, hi2]
  rw [hlist]

/-! ## Section 4: Uniform Complexity Classes (`UniformBase`) & Structural Inclusions -/

/-- Uniform time-bounded deterministic computation base `InDTIME t L`, closed under basic
polynomial-time manipulations (monotonicity, constants, complement, projections, Boolean
combinations, and self-delimiting pair/triple wiring). -/
structure UniformBase where
  -- Predicate asserting `L : Word → Bool` is decidable in deterministic time `O(t(n))`.
  InDTIME : (Nat → Nat) → (Word → Bool) → Prop
  -- Time-bound monotonicity.
  mono : ∀ {t₁ t₂ : Nat → Nat} {L : Word → Bool}, (∀ n, t₁ n ≤ t₂ n) → InDTIME t₁ L → InDTIME t₂ L
  -- Constant predicates lie in linear time `O(n + 1)`.
  const_in : ∀ b : Bool, InDTIME (fun n => n + 1) (fun _ => b)
  -- Closure under Boolean negation without asymptotic time blowup.
  compl : ∀ {t : Nat → Nat} {L : Word → Bool}, InDTIME t L → InDTIME t (fun x => !L x)
  -- Closure under dropping an unused right pair component (`encodePair x y ↦ L x`).
  lift_pair_left : ∀ {c d : Nat} {L : Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d) L →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodePair w with | some (x, _) => L x | none => false)
  -- Closure under lifting a binary predicate `V(x, u)` to a ternary predicate ignoring `v`.
  lift_triple_drop3 : ∀ {c d : Nat} {V : Word → Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d)
      (fun w => match decodePair w with | some (x, u) => V x u | none => false) →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodeTriple w with | some (x, u, _) => V x u | none => false)
  -- Closure under lifting a binary predicate `V(x, v)` to a ternary predicate ignoring `u`.
  lift_triple_drop2 : ∀ {c d : Nat} {V : Word → Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d)
      (fun w => match decodePair w with | some (x, v) => V x v | none => false) →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodeTriple w with | some (x, _, v) => V x v | none => false)
  -- Closure under lifting `V(x, w)` to `V(x, tail(w))` gated by the head bit `b` (for `NP ⊆ PP`).
  lift_pp_pad : ∀ {c d : Nat} {V : Word → Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d)
      (fun w => match decodePair w with | some (x, u) => V x u | none => false) →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodePair w with
        | some (_, false :: _) => true
        | some (x, true :: u) => V x u
        | _ => false)
  -- Closure under negating a binary relation on decoded inputs.
  compl_rel2 : ∀ {c d : Nat} {V : Word → Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d)
      (fun w => match decodePair w with | some (x, u) => V x u | none => false) →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodePair w with | some (x, u) => !V x u | none => false)
  -- Closure under negating a ternary relation on decoded inputs.
  compl_rel3 : ∀ {c d : Nat} {R : Word → Word → Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d)
      (fun w => match decodeTriple w with | some (x, u, v) => R x u v | none => false) →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodeTriple w with | some (x, u, v) => !R x u v | none => false)
  -- Closure under swapping the two witness components of a ternary relation.
  swap_rel3 : ∀ {c d : Nat} {R : Word → Word → Word → Bool},
    InDTIME (fun n => c * (n + 1) ^ d)
      (fun w => match decodeTriple w with | some (x, u, v) => R x u v | none => false) →
    ∃ c' d', InDTIME (fun n => c' * (n + 1) ^ d')
      (fun w => match decodeTriple w with | some (x, v, u) => R x u v | none => false)
  -- Closure under evaluating an oracle-transcript verifier `V(x, [b])` at the single bit `b`.
  lift_bit_read : InDTIME (fun n => n + 1)
    (fun w => match decodePair w with | some (_, b :: _) => b | _ => false)

/-- Polynomial-time predicate class `P` relative to `B : UniformBase`. -/
def InP (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ c d : Nat, B.InDTIME (fun n => c * (n + 1) ^ d) L

/-- Uncurried binary predicate over `encodePair`. -/
def uncurry2 (V : Word → Word → Bool) (w : Word) : Bool :=
  match decodePair w with
  | some (x, u) => V x u
  | none => false

/-- Uncurried ternary predicate over `encodeTriple`. -/
def uncurry3 (R : Word → Word → Word → Bool) (w : Word) : Bool :=
  match decodeTriple w with
  | some (x, u, v) => R x u v
  | none => false

/-- Fixed-polynomial nondeterministic time class `NTIME(n^d)` relative to `B`. -/
def InNTIME (B : UniformBase) (d : Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (c : Nat),
    B.InDTIME (fun n => c * (n + 1) ^ d) (uncurry2 V) ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ V x w = true

/-- Uniform nondeterministic polynomial time `NP = ⋃_d NTIME(n^d)`. -/
def InNP (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (c k : Nat),
    InP B (uncurry2 V) ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V x w = true

/-- Uniform co-nondeterministic polynomial time `coNP`. -/
def InCoNP (B : UniformBase) (L : Word → Bool) : Prop :=
  InNP B (fun x => !L x)

/-- Fixed-polynomial alternating time `Σ_2 TIME(n^d)` relative to `B`. -/
def InSigma2Time (B : UniformBase) (d : Nat) (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c : Nat),
    B.InDTIME (fun n => c * (n + 1) ^ d) (uncurry3 R) ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c * (x.length + 1) ^ d ∧
        ∀ v : Word, v.length ≤ c * (x.length + 1) ^ d → R x u v = true

/-- Fixed-polynomial alternating time `Π_2 TIME(n^d)` relative to `B`. -/
def InPi2Time (B : UniformBase) (d : Nat) (L : Word → Bool) : Prop :=
  InSigma2Time B d (fun x => !L x)

/-- Uniform second-level existential alternation `Σ_2^P`. -/
def InSigma2P (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    InP B (uncurry3 R) ∧
    ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → R x u v = true

/-- Uniform second-level universal alternation `Π_2^P`. -/
def InPi2P (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    InP B (uncurry3 R) ∧
    ∀ x : Word, L x = true ↔
      ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧ R x u v = true

/-- Inductive levels `Σ_j^P` of the polynomial hierarchy (`Σ_0^P = P`, `Σ_{j+1}^P = NP^{Σ_j^P}`
expressed by alternating witness quantification over `InP` verifiers). -/
def InPHLevel (B : UniformBase) : Nat → (Word → Bool) → Prop
  | 0, L => InP B L
  | k + 1, L =>
      ∃ (L' : Word → Bool) (c d : Nat),
        InPHLevel B k (fun w => !L' w) ∧
        ∀ x : Word, L x = true ↔
          ∃ w : Word, w.length ≤ c * (x.length + 1) ^ d ∧ L' (encodePair x w) = true

/-- Uniform polynomial hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ k : Nat, InPHLevel B k L

/-- Uniform symmetric alternation `S_2^P` (Canetti 1996 / Russell–Sundaram 1998). -/
def InS2P (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    InP B (uncurry3 R) ∧
    ∀ x : Word,
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → R x u v = true) ∧
      (L x = false →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧
          ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ → R x u v = false)

/-- Uniform oblivious symmetric alternation `O_2^P` (Chakaravarthy–Roy 2006). -/
def InO2P (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (R : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    InP B (uncurry3 R) ∧
    ∀ n : Nat,
      ∃ u v : Word,
        u.length ≤ c₁ * (n + 1) ^ k₁ ∧
        v.length ≤ c₂ * (n + 1) ^ k₂ ∧
        ∀ x : Word, x.length = n →
          (L x = true → ∀ v' : Word, v'.length ≤ c₂ * (n + 1) ^ k₂ → R x u v' = true) ∧
          (L x = false → ∀ u' : Word, u'.length ≤ c₁ * (n + 1) ^ k₁ → R x u' v = false)

/-- Merlin–Arthur with `1` bit of length-indexed advice (`MA/1`). -/
def InMA1 (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (V : Bool → Word → Word → Word → Bool) (a : Nat → Bool) (c₁ k₁ c₂ k₂ : Nat),
    InP B (uncurry3 (V false)) ∧ InP B (uncurry3 (V true)) ∧
    ∀ x : Word,
      let mr := c₂ * (x.length + 1) ^ k₂
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter (fun r => V (a x.length) x u r)).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          3 * ((wordsOfLen mr).filter (fun r => V (a x.length) x u r)).length ≤ 2 ^ mr)

/-- A promise problem consists of disjoint `yes` and `no` instance sets over `Word`. -/
structure PromiseProblem where
  -- Positive (YES) instances.
  yes : Word → Prop
  -- Negative (NO) instances.
  no : Word → Prop
  -- Disjointness of YES and NO sets.
  disjoint : ∀ x : Word, ¬ (yes x ∧ no x)

/-- Promise Merlin–Arthur class `PromiseMA`. -/
def InPromiseMA (B : UniformBase) (P : PromiseProblem) : Prop :=
  ∃ (V : Word → Word → Word → Bool) (c₁ k₁ c₂ k₂ : Nat),
    InP B (uncurry3 V) ∧
    ∀ x : Word,
      let mr := c₂ * (x.length + 1) ^ k₂
      (P.yes x →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter (fun r => V x u r)).length) ∧
      (P.no x →
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          3 * ((wordsOfLen mr).filter (fun r => V x u r)).length ≤ 2 ^ mr)

/-- Probabilistic polynomial time `PP` (strict majority of `2^(m + 1)` witness strings accept). -/
def InPP (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (c k : Nat),
    InP B (uncurry2 V) ∧
    ∀ x : Word,
      let m := c * (x.length + 1) ^ k + 1
      L x = true ↔ 2 ^ m < 2 * ((wordsOfLen m).filter (fun r => V x r)).length

/-- Polynomial time with an `NP` oracle (`P^{NP}`), formalized via a single-query
oracle-answer transcript certified against an `NP` oracle `O` and a `P` decision verifier. -/
def InPNP (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (O : Word → Bool) (V : Word → Word → Bool),
    InNP B O ∧
    InP B (uncurry2 V) ∧
    ∀ x : Word, L x = V x [O x]

/-- Nondeterministic polynomial time with `f(n)` bits of advice (`NP / f(n)`). -/
def InNPAdvice (B : UniformBase) (f : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Word → Bool) (a : Nat → Word) (c k : Nat),
    InP B (uncurry3 V) ∧
    (∀ n, (a n).length ≤ f n) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V x (a x.length) w = true

/-- `P ⊆ NP` unconditionally for every `UniformBase`. -/
theorem inP_subset_inNP (B : UniformBase) {L : Word → Bool} (h : InP B L) : InNP B L := by
  rcases h with ⟨c, d, hdt⟩
  obtain ⟨c', d', hpair⟩ := B.lift_pair_left hdt
  refine ⟨fun x _ => L x, 0, 0, ⟨c', d', hpair⟩, fun x => ?_⟩
  constructor
  · intro hL; exact ⟨[], Nat.zero_le _, hL⟩
  · rintro ⟨_, _, hL⟩; exact hL

/-- `NP ⊆ S_2^P` unconditionally for every `UniformBase`. -/
theorem inNP_subset_inS2P (B : UniformBase) {L : Word → Bool} (h : InNP B L) : InS2P B L := by
  rcases h with ⟨V, c, k, ⟨cP, dP, hdt⟩, hV⟩
  obtain ⟨c', d', h3⟩ := B.lift_triple_drop3 hdt
  refine ⟨fun x u _ => V x u, c, k, 0, 0, ⟨c', d', h3⟩, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    obtain ⟨w, hw, hv⟩ := (hV x).mp hLx
    exact ⟨w, hw, fun _ _ => hv⟩
  · intro hLx
    refine ⟨[], Nat.zero_le _, fun u hu => ?_⟩
    cases hv : V x u with
    | false => exact hv
    | true =>
        have ht := (hV x).mpr ⟨u, hu, hv⟩
        rw [ht] at hLx
        cases hLx

/-- `coNP ⊆ S_2^P` unconditionally for every `UniformBase`. -/
theorem inCoNP_subset_inS2P (B : UniformBase) {L : Word → Bool} (h : InCoNP B L) : InS2P B L := by
  rcases h with ⟨V, c, k, ⟨cP, dP, hdt⟩, hV⟩
  obtain ⟨c1, d1, hneg⟩ := B.compl_rel2 hdt
  obtain ⟨c', d', h3⟩ := B.lift_triple_drop2 hneg
  refine ⟨fun x _ v => !V x v, 0, 0, c, k, ⟨c', d', h3⟩, fun x => ⟨?_, ?_⟩⟩
  · intro hLx
    refine ⟨[], Nat.zero_le _, fun v hv => ?_⟩
    cases hvv : V x v with
    | false => simp [hvv]
    | true =>
        have hnot : (!L x) = true := (hV x).mpr ⟨v, hv, hvv⟩
        rw [hLx] at hnot
        cases hnot
  · intro hLx
    have hnot : (!L x) = true := by simp [hLx]
    obtain ⟨v, hv, hvv⟩ := (hV x).mp hnot
    exact ⟨v, hv, fun _ _ => by simp [hvv]⟩

/-- `S_2^P ⊆ Σ_2^P` unconditionally for every `UniformBase`. -/
theorem inS2P_subset_inSigma2P (B : UniformBase) {L : Word → Bool} (h : InS2P B L) : InSigma2P B L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hP, hR⟩
  refine ⟨R, c₁, k₁, c₂, k₂, hP, fun x => ⟨(hR x).1, ?_⟩⟩
  rintro ⟨u, hu, hall⟩
  cases hLx : L x with
  | true => rfl
  | false =>
      obtain ⟨v, hv, hfalse⟩ := (hR x).2 hLx
      have ht := hall v hv
      have hf := hfalse u hu
      rw [ht] at hf
      cases hf

/-- `S_2^P ⊆ Π_2^P` unconditionally for every `UniformBase`. -/
theorem inS2P_subset_inPi2P (B : UniformBase) {L : Word → Bool} (h : InS2P B L) : InPi2P B L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, ⟨cP, dP, hdt⟩, hR⟩
  obtain ⟨c', d', hsw⟩ := B.swap_rel3 hdt
  refine ⟨fun x v u => R x u v, c₂, k₂, c₁, k₁, ⟨c', d', hsw⟩, fun x => ⟨?_, ?_⟩⟩
  · intro hLx v hv
    obtain ⟨u, hu, hall⟩ := (hR x).1 hLx
    exact ⟨u, hu, hall v hv⟩
  · intro hall
    cases hLx : L x with
    | true => rfl
    | false =>
        obtain ⟨v, hv, hfalse⟩ := (hR x).2 hLx
        obtain ⟨u, hu, htrue⟩ := hall v hv
        have hf := hfalse u hu
        have ht : R x u v = true := htrue
        rw [ht] at hf
        cases hf

/-- `S_2^P ⊆ Σ_2^P ∩ Π_2^P` unconditionally for every `UniformBase`. -/
theorem inS2P_subset_sigma2_cap_pi2 (B : UniformBase) {L : Word → Bool} (h : InS2P B L) :
    InSigma2P B L ∧ InPi2P B L :=
  ⟨inS2P_subset_inSigma2P B h, inS2P_subset_inPi2P B h⟩

/-- `O_2^P ⊆ S_2^P` unconditionally for every `UniformBase`. -/
theorem inO2P_subset_inS2P (B : UniformBase) {L : Word → Bool} (h : InO2P B L) : InS2P B L := by
  rcases h with ⟨R, c₁, k₁, c₂, k₂, hP, hO⟩
  refine ⟨R, c₁, k₁, c₂, k₂, hP, fun x => ?_⟩
  obtain ⟨u, v, hu, hv, hx⟩ := hO x.length
  obtain ⟨ht, hf⟩ := hx x rfl
  exact ⟨fun hLx => ⟨u, hu, ht hLx⟩, fun hLx => ⟨v, hv, hf hLx⟩⟩

/-- `NP ⊆ MA/1` unconditionally for every `UniformBase` (zero random bits `mr = 0`). -/
theorem inNP_subset_inMA1 (B : UniformBase) {L : Word → Bool} (h : InNP B L) : InMA1 B L := by
  rcases h with ⟨V, c, k, ⟨cP, dP, hdt⟩, hV⟩
  obtain ⟨c', d', h3⟩ := B.lift_triple_drop3 hdt
  refine ⟨fun _ x u _ => V x u, fun _ => false, c, k, 0, 0, ⟨c', d', h3⟩, ⟨c', d', h3⟩, fun x => ?_⟩
  simp only [Nat.zero_mul, wordsOfLen, List.filter_cons, List.filter_nil]
  refine ⟨fun hLx => ?_, fun hLx u hu => ?_⟩
  · obtain ⟨w, hw, hv⟩ := (hV x).mp hLx
    refine ⟨w, hw, ?_⟩
    simp only [hv, ↓reduceIte, List.length_singleton, Nat.pow_zero]
    decide
  · have hf : V x u = false := by
      cases hv : V x u with
      | false => rfl
      | true =>
          have ht := (hV x).mpr ⟨u, hu, hv⟩
          rw [ht] at hLx
          cases hLx
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.pow_zero]
    exact Nat.zero_le _

/-- Embedding any language `L` into a total `PromiseProblem`. -/
def langToPromise (L : Word → Bool) : PromiseProblem where
  yes := fun x => L x = true
  no := fun x => L x = false
  disjoint := fun x ⟨ht, hf⟩ => by rw [ht] at hf; cases hf

/-- Every advice-free `MA` language (uniform `MA/1` with constant advice `a`) lies in `PromiseMA`. -/
theorem inMA1_const_advice_in_promiseMA (B : UniformBase) {L : Word → Bool}
    {V : Bool → Word → Word → Word → Bool} {b : Bool} {c₁ k₁ c₂ k₂ : Nat}
    (hP : InP B (uncurry3 (V b)))
    (hMA : ∀ x : Word,
      let mr := c₂ * (x.length + 1) ^ k₂
      (L x = true →
        ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
          2 * 2 ^ mr ≤ 3 * ((wordsOfLen mr).filter (fun r => V b x u r)).length) ∧
      (L x = false →
        ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
          3 * ((wordsOfLen mr).filter (fun r => V b x u r)).length ≤ 2 ^ mr)) :
    InPromiseMA B (langToPromise L) :=
  ⟨V b, c₁, k₁, c₂, k₂, hP, hMA⟩

/-- `NP ⊆ P^{NP}` unconditionally for every `UniformBase`. -/
theorem inNP_subset_inPNP (B : UniformBase) {L : Word → Bool} (h : InNP B L) : InPNP B L := by
  refine ⟨L, fun _ ans => match ans with | b :: _ => b | [] => false, h, ?_, fun x => rfl⟩
  have heq : uncurry2 (fun _ ans => match ans with | b :: _ => b | [] => false) =
      (fun w => match decodePair w with | some (_, b :: _) => b | _ => false) := by
    funext w
    unfold uncurry2
    cases decodePair w with
    | none => rfl
    | some p =>
        rcases p with ⟨x, u⟩
        cases u <;> rfl
  refine ⟨1, 1, ?_⟩
  rw [heq]
  exact B.mono (fun n => by simp) B.lift_bit_read

private theorem filter_wordsOfLen_succ_pp (P : Word → Bool) (m : Nat) :
    ((wordsOfLen (m + 1)).filter
      (fun r => match r with | false :: _ => true | true :: u => P u | [] => false)).length =
    2 ^ m + ((wordsOfLen m).filter P).length := by
  let Q : Word → Bool := fun r => match r with | false :: _ => true | true :: u => P u | [] => false
  have h1 : ((wordsOfLen m).map (false :: ·) ++ (wordsOfLen m).map (true :: ·)).filter Q =
      ((wordsOfLen m).map (false :: ·)).filter Q ++ ((wordsOfLen m).map (true :: ·)).filter Q := by
    simp [List.filter_append]
  have hL : (((wordsOfLen m).map (false :: ·)).filter Q).length = 2 ^ m := by
    rw [List.filter_map, List.length_map]
    have hcomp : Q ∘ (false :: ·) = fun _ => true := rfl
    rw [hcomp]
    have hft : ∀ (xs : List Word), xs.filter (fun _ => true) = xs := by
      intro xs; induction xs with | nil => rfl | cons a tl ih => simp [ih]
    rw [hft, wordsOfLen_length]
  have hR : (((wordsOfLen m).map (true :: ·)).filter Q).length = ((wordsOfLen m).filter P).length := by
    rw [List.filter_map, List.length_map]
    rfl
  change ((wordsOfLen (m + 1)).filter Q).length = 2 ^ m + ((wordsOfLen m).filter P).length
  rw [show wordsOfLen (m + 1) = (wordsOfLen m).map (false :: ·) ++ (wordsOfLen m).map (true :: ·) from rfl]
  rw [h1, List.length_append, hL, hR]

/-- Exact-witness-length `NP` characterization (every witness `w` has exact length `c * (n + 1)^k`). -/
def InNPExact (B : UniformBase) (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (c k : Nat),
    InP B (uncurry2 V) ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = c * (x.length + 1) ^ k ∧ V x w = true

/-- `InNPExact ⊆ PP` unconditionally for every `UniformBase` (using one padding bit to shift any
non-empty witness set strictly above the `2^m` majority threshold). -/
theorem inNPExact_subset_inPP (B : UniformBase) {L : Word → Bool} (h : InNPExact B L) : InPP B L := by
  rcases h with ⟨V, c, k, ⟨cP, dP, hdt⟩, hV⟩
  obtain ⟨c', d', hpad⟩ := B.lift_pp_pad hdt
  let Vpp : Word → Word → Bool := fun x r =>
    match r with
    | false :: _ => true
    | true :: u => V x u
    | [] => false
  have hVpp : uncurry2 Vpp =
      (fun w => match decodePair w with
        | some (_, false :: _) => true
        | some (x, true :: u) => V x u
        | _ => false) := by
    funext w
    unfold uncurry2 Vpp
    cases decodePair w with
    | none => rfl
    | some p =>
        rcases p with ⟨x, r⟩
        cases r with
        | nil => rfl
        | cons b u => cases b <;> rfl
  refine ⟨Vpp, c, k, ⟨c', d', hVpp ▸ hpad⟩, fun x => ?_⟩
  let m := c * (x.length + 1) ^ k
  have hcnt : ((wordsOfLen (m + 1)).filter (fun r => Vpp x r)).length =
      2 ^ m + ((wordsOfLen m).filter (fun u => V x u)).length :=
    filter_wordsOfLen_succ_pp (fun u => V x u) m
  change L x = true ↔ 2 ^ (m + 1) < 2 * ((wordsOfLen (m + 1)).filter (fun r => Vpp x r)).length
  rw [hV x, hcnt, Nat.pow_succ]
  constructor
  · rintro ⟨w, hw, hvw⟩
    have hpos : 0 < ((wordsOfLen m).filter (fun u => V x u)).length := by
      apply List.length_pos_of_mem
      exact List.mem_filter.mpr ⟨(mem_wordsOfLen_iff m w).mpr hw, hvw⟩
    omega
  · intro hmaj
    have hpos : 0 < ((wordsOfLen m).filter (fun u => V x u)).length := by omega
    obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos hpos
    obtain ⟨hmem, hvw⟩ := List.mem_filter.mp hw
    exact ⟨w, (mem_wordsOfLen_iff m w).mp hmem, hvw⟩

/-- Concrete total `UniformBase` witness (matching polynomial-witness complexity classes). -/
def totalUniformBase : UniformBase where
  InDTIME := fun _ _ => True
  mono := fun _ _ => trivial
  const_in := fun _ => trivial
  compl := fun _ => trivial
  lift_pair_left := fun _ => ⟨1, 1, trivial⟩
  lift_triple_drop3 := fun _ => ⟨1, 1, trivial⟩
  lift_triple_drop2 := fun _ => ⟨1, 1, trivial⟩
  lift_pp_pad := fun _ => ⟨1, 1, trivial⟩
  compl_rel2 := fun _ => ⟨1, 1, trivial⟩
  compl_rel3 := fun _ => ⟨1, 1, trivial⟩
  swap_rel3 := fun _ => ⟨1, 1, trivial⟩
  lift_bit_read := trivial

/-! ## Section 5: Concrete CNF `SAT`, Downward Self-Reduction, and Fixed-Poly Karp–Lipton -/

/-- A literal in a CNF formula: variable index `var` and polarity `pos` (`true` = positive). -/
structure SatLit where
  -- Variable index.
  var : Nat
  -- Polarity (`true` for positive literal `x_var`, `false` for negated literal `¬x_var`).
  pos : Bool
  deriving DecidableEq, Repr

/-- A concrete CNF formula with declared variable count `numVars` and clause list `clauses`. -/
structure SatFormula where
  -- Number of Boolean variables (`0 .. numVars - 1`).
  numVars : Nat
  -- Conjunction of disjunctions of literals.
  clauses : List (List SatLit)
  deriving DecidableEq, Repr

/-- Evaluate a single literal under assignment `a : Word`. -/
def SatLit.eval (a : Word) (lit : SatLit) : Bool :=
  if lit.pos then a.getD lit.var false else !(a.getD lit.var false)

/-- Evaluate a CNF clause (disjunction of literals) under assignment `a`. -/
def evalClause (a : Word) (cl : List SatLit) : Bool :=
  cl.any (SatLit.eval a)

/-- Evaluate a CNF formula under assignment `a`. -/
def SatFormula.eval (φ : SatFormula) (a : Word) : Bool :=
  φ.clauses.all (evalClause a)

/-- Decidable satisfiability predicate for `SatFormula` over `{0, 1}^{φ.numVars}`. -/
def isSatBool (φ : SatFormula) : Bool :=
  (wordsOfLen φ.numVars).any φ.eval

/-- `isSatBool φ = true` iff there exists an assignment `a` of length `φ.numVars` satisfying `φ`. -/
theorem isSatBool_eq_true_iff (φ : SatFormula) :
    isSatBool φ = true ↔ ∃ a : Word, a.length = φ.numVars ∧ φ.eval a = true := by
  simp only [isSatBool, List.any_eq_true, mem_wordsOfLen_iff]

/-- Substitute Boolean value `b` for variable `0` in a clause, shifting remaining variables down by `1`. -/
def substClause (b : Bool) (cl : List SatLit) : Option (List SatLit) :=
  if cl.any (fun lit => lit.var == 0 && lit.pos == b) then none
  else some (cl.filterMap (fun lit =>
    if lit.var == 0 then none else some ⟨lit.var - 1, lit.pos⟩))

/-- Substitute Boolean value `b` for variable `0` in a CNF formula `φ`, reducing `numVars` by `1`. -/
def substVar (φ : SatFormula) (b : Bool) : SatFormula :=
  { numVars := φ.numVars - 1
    clauses := φ.clauses.filterMap (substClause b) }

private theorem evalClause_substClause (b : Bool) (rest : Word) (cl : List SatLit) :
    match substClause b cl with
    | none => evalClause (b :: rest) cl = true
    | some cl' => evalClause rest cl' = evalClause (b :: rest) cl := by
  unfold substClause
  by_cases hsat : cl.any (fun lit => lit.var == 0 && lit.pos == b) = true
  · simp only [hsat, ↓reduceIte]
    rw [List.any_eq_true] at hsat
    rcases hsat with ⟨lit, hmem, hcond⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    unfold evalClause
    rw [List.any_eq_true]
    refine ⟨lit, hmem, ?_⟩
    simp only [SatLit.eval, hcond.1, hcond.2]
    cases b <;> rfl
  · simp only [hsat]
    have hnone : ∀ lit ∈ cl, ¬ (lit.var = 0 ∧ lit.pos = b) := by
      intro lit hmem ⟨hv, hp⟩
      apply hsat
      rw [List.any_eq_true]
      exact ⟨lit, hmem, by simp [hv, hp]⟩
    have haux : ∀ (l : List SatLit), (∀ lit ∈ l, ¬ (lit.var = 0 ∧ lit.pos = b)) →
        evalClause rest (l.filterMap (fun lit =>
          if lit.var == 0 then none else some ⟨lit.var - 1, lit.pos⟩)) = evalClause (b :: rest) l := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons lit tl ih =>
          intro hno
          have htl := ih (fun u hu => hno u (List.mem_cons_of_mem _ hu))
          have hlit := hno lit (List.mem_cons_self ..)
          unfold evalClause at htl ⊢
          simp only [List.filterMap_cons, List.any_cons]
          by_cases hv : lit.var = 0
          · simp only [hv, beq_self_eq_true, ↓reduceIte]
            have hpne : lit.pos ≠ b := fun hp => hlit ⟨hv, hp⟩
            have hev_false : lit.eval (b :: rest) = false := by
              simp only [SatLit.eval, hv, List.getD_cons_zero]
              cases hb : b <;> cases hp : lit.pos <;> simp_all
            rw [hev_false, Bool.false_or, htl]
          · have hvbeq : (lit.var == 0) = false := beq_false_of_ne hv
            simp only [hvbeq, Bool.false_eq_true, ↓reduceIte, List.any_cons, htl]
            have hlit_eq : (SatLit.mk (lit.var - 1) lit.pos).eval rest = lit.eval (b :: rest) := by
              cases hvar : lit.var with
              | zero => exact False.elim (hv hvar)
              | succ k =>
                  unfold SatLit.eval
                  rw [hvar]
                  simp only [Nat.add_sub_cancel, List.getD_cons_succ]
            rw [hlit_eq]
    exact haux cl hnone

/-- Exact semantic preservation of `substVar`: `(substVar φ b).eval rest = φ.eval (b :: rest)`. -/
theorem eval_substVar (φ : SatFormula) (b : Bool) (rest : Word) :
    (substVar φ b).eval rest = φ.eval (b :: rest) := by
  unfold SatFormula.eval substVar
  induction φ.clauses with
  | nil => rfl
  | cons cl cls ih =>
      simp only [List.filterMap_cons, List.all_cons]
      have hcl := evalClause_substClause b rest cl
      cases hsub : substClause b cl with
      | none =>
          rw [hsub] at hcl
          simp only [hcl, Bool.true_and, ih]
      | some cl' =>
          rw [hsub] at hcl
          simp only [List.all_cons, hcl, ih]

/-- Substitute a prefix word `u` into the first `u.length` variables of `φ`. -/
def substMany (φ : SatFormula) : Word → SatFormula
  | [] => φ
  | b :: bs => substMany (substVar φ b) bs

/-- Variable count after `substMany`. -/
theorem numVars_substMany (φ : SatFormula) (u : Word) :
    (substMany φ u).numVars = φ.numVars - u.length := by
  induction u generalizing φ with
  | nil => simp [substMany]
  | cons b bs ih =>
      simp only [substMany, ih, substVar, List.length_cons]
      omega

/-- Exact semantic preservation of `substMany`: `(substMany φ u).eval v = φ.eval (u ++ v)`. -/
theorem eval_substMany (φ : SatFormula) (u v : Word) :
    (substMany φ u).eval v = φ.eval (u ++ v) := by
  induction u generalizing φ with
  | nil => rfl
  | cons b bs ih =>
      simp only [substMany, List.cons_append, ih, eval_substVar]

/-- Self-delimiting binary encoding of a `SatLit`. -/
def encodeSatLit (lit : SatLit) : Word :=
  lit.pos :: unaryCode lit.var

/-- Self-delimiting binary encoding of a CNF clause. -/
def encodeClause (cl : List SatLit) : Word :=
  unaryCode cl.length ++ cl.flatMap encodeSatLit

/-- Self-delimiting binary encoding of a `SatFormula`. -/
def encodeSatFormula (φ : SatFormula) : Word :=
  unaryCode φ.numVars ++ unaryCode φ.clauses.length ++ φ.clauses.flatMap encodeClause

private theorem length_encodeSatLit_subst (lit : SatLit) :
    (encodeSatLit ⟨lit.var - 1, lit.pos⟩).length ≤ (encodeSatLit lit).length := by
  simp only [encodeSatLit, List.length_cons, unaryCode_length]
  omega

private theorem length_encodeClause_subst (b : Bool) (cl cl' : List SatLit)
    (h : substClause b cl = some cl') :
    (encodeClause cl').length ≤ (encodeClause cl).length := by
  unfold substClause at h
  by_cases hsat : cl.any (fun lit => lit.var == 0 && lit.pos == b) = true
  · simp [hsat] at h
  · simp only [hsat] at h
    injection h with hcl'
    rw [← hcl']
    have haux : ∀ (l : List SatLit),
        (l.filterMap (fun lit => if lit.var == 0 then none else some (SatLit.mk (lit.var - 1) lit.pos))).length ≤
          l.length ∧
        ((l.filterMap (fun lit => if lit.var == 0 then none else some (SatLit.mk (lit.var - 1) lit.pos))).flatMap
          encodeSatLit).length ≤ (l.flatMap encodeSatLit).length := by
      intro l
      induction l with
      | nil => simp
      | cons lit tl ih =>
          simp only [List.filterMap_cons, List.flatMap_cons, List.length_append, List.length_cons]
          by_cases hv : lit.var = 0
          · simp only [hv, beq_self_eq_true, ↓reduceIte]
            omega
          · have hvbeq : (lit.var == 0) = false := beq_false_of_ne hv
            simp only [hvbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.flatMap_cons, List.length_append]
            have hlit := length_encodeSatLit_subst lit
            omega
    have h1 := haux cl
    simp only [encodeClause, List.length_append, unaryCode_length]
    omega

/-- Substituting a variable never increases the encoded length of a `SatFormula`. -/
theorem encodeSatFormula_substVar_length_le (φ : SatFormula) (b : Bool) :
    (encodeSatFormula (substVar φ b)).length ≤ (encodeSatFormula φ).length := by
  have haux : ∀ (cls : List (List SatLit)),
      (cls.filterMap (substClause b)).length ≤ cls.length ∧
      ((cls.filterMap (substClause b)).flatMap encodeClause).length ≤
        (cls.flatMap encodeClause).length := by
    intro cls
    induction cls with
    | nil => simp
    | cons cl rest ih =>
        simp only [List.filterMap_cons, List.flatMap_cons, List.length_append, List.length_cons]
        cases hsub : substClause b cl with
        | none => simp only; omega
        | some cl' =>
            simp only [List.length_cons, List.flatMap_cons, List.length_append]
            have hcl := length_encodeClause_subst b cl cl' hsub
            omega
  have h1 := haux φ.clauses
  simp only [encodeSatFormula, substVar, List.length_append, unaryCode_length]
  omega

/-- Substituting a prefix word `u` never increases the encoded length of `φ`. -/
theorem encodeSatFormula_substMany_length_le (φ : SatFormula) (u : Word) :
    (encodeSatFormula (substMany φ u)).length ≤ (encodeSatFormula φ).length := by
  induction u generalizing φ with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
      exact Nat.le_trans (ih (substVar φ b)) (encodeSatFormula_substVar_length_le φ b)

/-- Parse a single encoded `SatLit`. -/
def parseSatLit : Word → Option (SatLit × Word)
  | [] => none
  | pos :: rest =>
      match parseUnary rest with
      | none => none
      | some (v, tail) => some (⟨v, pos⟩, tail)

/-- Parse `k` concatenated `SatLit` encodings. -/
def parseSatLits : Nat → Word → Option (List SatLit × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match parseSatLit w with
      | none => none
      | some (lit, rest) =>
          match parseSatLits k rest with
          | none => none
          | some (lits, tail) => some (lit :: lits, tail)

/-- Parse one encoded clause. -/
def parseClause (w : Word) : Option (List SatLit × Word) :=
  match parseUnary w with
  | none => none
  | some (k, rest) => parseSatLits k rest

/-- Parse `k` concatenated clause encodings. -/
def parseClauses : Nat → Word → Option (List (List SatLit) × Word)
  | 0, w => some ([], w)
  | k + 1, w =>
      match parseClause w with
      | none => none
      | some (cl, rest) =>
          match parseClauses k rest with
          | none => none
          | some (cls, tail) => some (cl :: cls, tail)

/-- Exact inverse parser for `encodeSatFormula`. -/
def decodeSatFormula (w : Word) : Option SatFormula :=
  match parseUnary w with
  | none => none
  | some (nv, r1) =>
      match parseUnary r1 with
      | none => none
      | some (nc, r2) =>
          match parseClauses nc r2 with
          | some (cls, []) => some ⟨nv, cls⟩
          | _ => none

private theorem parseSatLits_append (lits : List SatLit) (rest : Word) :
    parseSatLits lits.length (lits.flatMap encodeSatLit ++ rest) = some (lits, rest) := by
  induction lits with
  | nil => rfl
  | cons lit tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseSatLits,
        encodeSatLit, List.cons_append, parseSatLit, parseUnary_unaryCode_append, ih]

private theorem parseClauses_append (cls : List (List SatLit)) (rest : Word) :
    parseClauses cls.length (cls.flatMap encodeClause ++ rest) = some (cls, rest) := by
  induction cls with
  | nil => rfl
  | cons cl tl ih =>
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, parseClauses,
        encodeClause, parseClause, parseUnary_unaryCode_append, parseSatLits_append, ih]

/-- `decodeSatFormula` exactly recovers any `SatFormula` from `encodeSatFormula`. -/
@[simp] theorem decodeSatFormula_encodeSatFormula (φ : SatFormula) :
    decodeSatFormula (encodeSatFormula φ) = some φ := by
  rcases φ with ⟨nv, cls⟩
  unfold decodeSatFormula encodeSatFormula
  simp only [List.append_assoc, parseUnary_unaryCode_append]
  have h := parseClauses_append cls []
  simp only [List.append_nil] at h
  rw [h]

/-- Canonical `SAT` decision language on encoded CNF formulas. -/
def satLang (w : Word) : Bool :=
  match decodeSatFormula w with
  | some φ => isSatBool φ
  | none => false

/-- `satLang (encodeSatFormula φ) = isSatBool φ`. -/
@[simp] theorem satLang_encodeSatFormula (φ : SatFormula) :
    satLang (encodeSatFormula φ) = isSatBool φ := by
  simp [satLang]

/-- Downward self-reduction witness finder: given a family `Cs : Nat → FSWCircuit`, constructs
a candidate satisfying assignment of length `k` by `k` oracle queries to `Cs`. -/
def circuitWitnessFinder (Cs : Nat → FSWCircuit) : Nat → SatFormula → Word
  | 0, _ => []
  | k + 1, φ =>
      let φ1 := substVar φ true
      let w1 := encodeSatFormula φ1
      if (Cs w1.length).eval w1 then
        true :: circuitWitnessFinder Cs k φ1
      else
        false :: circuitWitnessFinder Cs k (substVar φ false)

/-- Length of `circuitWitnessFinder Cs k φ` is always `k`. -/
@[simp] theorem circuitWitnessFinder_length (Cs : Nat → FSWCircuit) (k : Nat) (φ : SatFormula) :
    (circuitWitnessFinder Cs k φ).length = k := by
  induction k generalizing φ with
  | zero => rfl
  | succ r ih =>
      unfold circuitWitnessFinder
      by_cases h : (Cs (encodeSatFormula (substVar φ true)).length).eval (encodeSatFormula (substVar φ true)) = true
      · simp [h, ih]
      · simp [h, ih]

/-- **Unconditional Soundness of Self-Reduction:** For ANY circuit family `Cs` (even adversarial),
if `circuitWitnessFinder Cs φ.numVars φ` satisfies `φ`, then `isSatBool φ = true`. -/
theorem circuitWitnessFinder_sound (Cs : Nat → FSWCircuit) (φ : SatFormula)
    (h : φ.eval (circuitWitnessFinder Cs φ.numVars φ) = true) :
    isSatBool φ = true :=
  (isSatBool_eq_true_iff φ).mpr ⟨circuitWitnessFinder Cs φ.numVars φ,
    circuitWitnessFinder_length Cs φ.numVars φ, h⟩

/-- **Completeness of Self-Reduction:** Whenever `Cs m` computes `satLang` on every length
`m ≤ (encodeSatFormula φ).length`, `isSatBool φ = true` implies `circuitWitnessFinder` finds
a true satisfying assignment. -/
theorem circuitWitnessFinder_complete (Cs : Nat → FSWCircuit) :
    ∀ (k : Nat) (φ : SatFormula),
      φ.numVars = k →
      (∀ m ≤ (encodeSatFormula φ).length, ComputesSlice (Cs m) satLang m) →
      isSatBool φ = true →
      φ.eval (circuitWitnessFinder Cs k φ) = true
  | 0, φ, hnv, _, hsat => by
      obtain ⟨a, ha_len, ha_ev⟩ := (isSatBool_eq_true_iff φ).mp hsat
      have ha_nil : a = [] := List.eq_nil_of_length_eq_zero (ha_len.trans hnv)
      subst ha_nil
      exact ha_ev
  | k + 1, φ, hnv, hCs, hsat => by
      unfold circuitWitnessFinder
      let φ1 := substVar φ true
      let φ0 := substVar φ false
      let w1 := encodeSatFormula φ1
      have hw1_le : w1.length ≤ (encodeSatFormula φ).length :=
        encodeSatFormula_substVar_length_le φ true
      have hev1 : (Cs w1.length).eval w1 = isSatBool φ1 := by
        have hcomp := hCs w1.length hw1_le
        rw [hcomp.2.2 w1 rfl, satLang_encodeSatFormula]
      by_cases hbranch : (Cs w1.length).eval w1 = true
      · simp only [φ1, w1] at hbranch ⊢
        simp only [hbranch, ↓reduceIte]
        rw [← eval_substVar φ true]
        apply circuitWitnessFinder_complete Cs k φ1 (by simp [φ1, substVar, hnv])
          (fun m hm => hCs m (Nat.le_trans hm hw1_le))
        rw [← hev1, hbranch]
      · simp only [φ1, w1] at hbranch ⊢
        have hfalse_br : (Cs (encodeSatFormula (substVar φ true)).length).eval
            (encodeSatFormula (substVar φ true)) = false := by
          cases h : (Cs (encodeSatFormula (substVar φ true)).length).eval
              (encodeSatFormula (substVar φ true)) with
          | false => rfl
          | true => exact False.elim (hbranch h)
        simp only [hfalse_br, Bool.false_eq_true, ↓reduceIte]
        have h1false : isSatBool φ1 = false := by
          rw [← hev1]; exact hfalse_br
        have h0sat : isSatBool φ0 = true := by
          obtain ⟨a, ha_len, ha_ev⟩ := (isSatBool_eq_true_iff φ).mp hsat
          cases a with
          | nil => rw [hnv] at ha_len; cases ha_len
          | cons b rest =>
              have hrest_len : rest.length = k := by simp [hnv] at ha_len; omega
              cases b with
              | true =>
                  have hsat1 : isSatBool φ1 = true :=
                    (isSatBool_eq_true_iff φ1).mpr
                      ⟨rest, by simp [φ1, substVar, hnv, hrest_len],
                        by rw [eval_substVar]; exact ha_ev⟩
                  rw [hsat1] at h1false; cases h1false
              | false =>
                  exact (isSatBool_eq_true_iff φ0).mpr
                    ⟨rest, by simp [φ0, substVar, hnv, hrest_len],
                      by rw [eval_substVar]; exact ha_ev⟩
        rw [← eval_substVar φ false]
        exact circuitWitnessFinder_complete Cs k φ0 (by simp [φ0, substVar, hnv])
          (fun m hm => hCs m (Nat.le_trans hm (encodeSatFormula_substVar_length_le φ false))) h0sat

/-- Executable `Π_2`-QBF evaluation on a CNF formula `φ` with `n₁` universal and `n₂` existential
variables (`φ.numVars = n₁ + n₂`). -/
def evalPi2 (n₁ _n₂ : Nat) (φ : SatFormula) : Bool :=
  (wordsOfLen n₁).all (fun u => isSatBool (substMany φ u))

/-- Exact characterization of `evalPi2 n₁ n₂ φ = true` as `∀ u, ∃ v, φ(u ++ v) = true`. -/
theorem evalPi2_eq_true_iff (n₁ n₂ : Nat) (φ : SatFormula) (hnv : φ.numVars = n₁ + n₂) :
    evalPi2 n₁ n₂ φ = true ↔
      ∀ u : Word, u.length = n₁ → ∃ v : Word, v.length = n₂ ∧ φ.eval (u ++ v) = true := by
  simp only [evalPi2, List.all_eq_true, mem_wordsOfLen_iff, isSatBool_eq_true_iff]
  constructor
  · intro h u hu
    obtain ⟨v, hv, hev⟩ := h u hu
    rw [numVars_substMany, hnv, hu, Nat.add_sub_cancel_left] at hv
    rw [eval_substMany] at hev
    exact ⟨v, hv, hev⟩
  · intro h u hu
    obtain ⟨v, hv, hev⟩ := h u hu
    refine ⟨v, ?_, ?_⟩
    · rw [numVars_substMany, hnv, hu, Nat.add_sub_cancel_left]; exact hv
    · rw [eval_substMany]; exact hev

/-- **Exact Fixed-Polynomial Witness-Finding Circuit Budget (`O(n^{k+1})`):**
If `satLang` has circuits of size `≤ c * (m + 1)^k` at every length `m ≤ M`, then the combined
gate budget across all `M + 1` slice circuits needed for `circuitWitnessFinder` is at most
`c * (M + 1)^(k + 1)`. -/
theorem sat_witness_circuit_size_bound {c k M : Nat}
    (hSat : ∀ m ≤ M, HasCircuitSize satLang m (c * (m + 1) ^ k)) :
    ∃ Cs : Nat → FSWCircuit,
      (∀ m ≤ M, (Cs m).size ≤ c * (m + 1) ^ k ∧ ComputesSlice (Cs m) satLang m) ∧
      ((List.range (M + 1)).map (fun m => (Cs m).size)).sum ≤ c * (M + 1) ^ (k + 1) := by
  have hchoice : ∃ Cs : Nat → FSWCircuit,
      ∀ m ≤ M, (Cs m).size ≤ c * (m + 1) ^ k ∧ ComputesSlice (Cs m) satLang m := by
    let Cs : Nat → FSWCircuit := fun m =>
      if h : m ≤ M then Classical.choose (hSat m h) else constFalseCircuit m
    refine ⟨Cs, fun m hm => ?_⟩
    simp only [Cs, hm, ↓reduceDIte]
    exact Classical.choose_spec (hSat m hm)
  obtain ⟨Cs, hCs⟩ := hchoice
  refine ⟨Cs, hCs, ?_⟩
  have hsum : ∀ (r : Nat), r ≤ M + 1 →
      ((List.range r).map (fun m => (Cs m).size)).sum ≤ r * (c * (M + 1) ^ k) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ t ih =>
        intro ht
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        have hih := ih (by omega)
        have hCt := (hCs t (by omega)).1
        have hmono : c * (t + 1) ^ k ≤ c * (M + 1) ^ k :=
          Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) k)
        have hmul : (t + 1) * (c * (M + 1) ^ k) = t * (c * (M + 1) ^ k) + c * (M + 1) ^ k := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
  have htot := hsum (M + 1) (Nat.le_refl _)
  have hrhs : (M + 1) * (c * (M + 1) ^ k) = c * (M + 1) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (M + 1)]
  omega

/-- **Exact Fixed-Polynomial Karp–Lipton Collapse (`Π_2 ↔ Σ_2` with Explicit `O(M^{k+1})` Gate Budget):**
If `satLang ∈ SIZE(c, k)` on all lengths up to `M = (encodeSatFormula φ).length`, then `evalPi2 n₁ n₂ φ = true`
iff there exists a circuit family `Cs` of total gate count `≤ c * (M + 1)^(k + 1)` certifying every
universal branch `u ∈ {0, 1}^{n₁}` via `circuitWitnessFinder`. -/
theorem fixed_poly_karp_lipton_pi2_to_sigma2 {n₁ n₂ c k : Nat} (φ : SatFormula)
    (hnv : φ.numVars = n₁ + n₂)
    (hSat : ∀ m ≤ (encodeSatFormula φ).length, HasCircuitSize satLang m (c * (m + 1) ^ k)) :
    evalPi2 n₁ n₂ φ = true ↔
      ∃ Cs : Nat → FSWCircuit,
        ((List.range ((encodeSatFormula φ).length + 1)).map (fun m => (Cs m).size)).sum ≤
          c * ((encodeSatFormula φ).length + 1) ^ (k + 1) ∧
        ∀ u : Word, u.length = n₁ →
          (substMany φ u).eval (circuitWitnessFinder Cs n₂ (substMany φ u)) = true := by
  constructor
  · intro hpi2
    obtain ⟨Cs, hCs, hsum⟩ := sat_witness_circuit_size_bound hSat
    refine ⟨Cs, hsum, fun u hu => ?_⟩
    have hsat_u : isSatBool (substMany φ u) = true := by
      have hiff := (evalPi2_eq_true_iff n₁ n₂ φ hnv).mp hpi2 u hu
      obtain ⟨v, hv, hev⟩ := hiff
      refine (isSatBool_eq_true_iff (substMany φ u)).mpr ⟨v, ?_, ?_⟩
      · rw [numVars_substMany, hnv, hu, Nat.add_sub_cancel_left]; exact hv
      · rw [eval_substMany]; exact hev
    exact circuitWitnessFinder_complete Cs n₂ (substMany φ u)
      (by rw [numVars_substMany, hnv, hu, Nat.add_sub_cancel_left])
      (fun m hm => (hCs m (Nat.le_trans hm (encodeSatFormula_substMany_length_le φ u))).2)
      hsat_u
  · rintro ⟨Cs, _, hall⟩
    refine (evalPi2_eq_true_iff n₁ n₂ φ hnv).mpr (fun u hu => ?_)
    refine ⟨circuitWitnessFinder Cs n₂ (substMany φ u), circuitWitnessFinder_length Cs n₂ _, ?_⟩
    rw [← eval_substMany]
    exact hall u hu

/-- **Polynomial Hierarchy Collapse from `Π_2^P ⊆ Σ_2^P`:**
If a uniform base `B` collapses `Π_2^P` into `Σ_2^P` (and `Σ_2^P` absorbs one existential quantifier,
as in standard Karp–Lipton self-reducibility), then every level `Σ_j^P` of `PH` collapses to `Σ_2^P`. -/
theorem ph_collapses_to_sigma2_of_pi2_subset_sigma2 (B : UniformBase)
    (hP_in_S2 : ∀ L, InP B L → InSigma2P B L)
    (hPi2_to_S2 : ∀ L, InPi2P B L → InSigma2P B L)
    (hExists_S2 : ∀ (L L' : Word → Bool) (c d : Nat),
      InSigma2P B L' →
      (∀ x, L x = true ↔ ∃ w, w.length ≤ c * (x.length + 1) ^ d ∧ L' (encodePair x w) = true) →
      InSigma2P B L)
    (hCompl_S2_to_Pi2 : ∀ L, InSigma2P B L → InPi2P B (fun x => !L x)) :
    ∀ L : Word → Bool, InPH B L → InSigma2P B L := by
  have hlevel : ∀ (k : Nat) (L : Word → Bool), InPHLevel B k L → InSigma2P B L := by
    intro k
    induction k with
    | zero => intro L hL; exact hP_in_S2 L hL
    | succ j ih =>
        intro L hL
        rcases hL with ⟨L', c, d, hcompl, hiff⟩
        have hS2_compl : InSigma2P B (fun w => !L' w) := ih _ hcompl
        have hPi2_dbl : InPi2P B (fun w => !(!L' w)) := hCompl_S2_to_Pi2 _ hS2_compl
        have hPi2_L' : InPi2P B L' := by
          have heq : (fun w => !(!L' w)) = L' := funext (fun w => Bool.not_not (L' w))
          rwa [heq] at hPi2_dbl
        have hS2_L' : InSigma2P B L' := hPi2_to_S2 L' hPi2_L'
        exact hExists_S2 L L' c d hS2_L' hiff
  intro L ⟨k, hk⟩
  exact hlevel k L hk

end PNP.FSW09


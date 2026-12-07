import PNP.OptimalProofSystems
import PNP.GrandBarrierSynthesis

/-!
# Binary-Indexed CNF SAT Codec Core (`BinarySATCodecCore`)

Core formalization backing `PNP.BinarySATCodecBridge`, keeping every module well under the
repository size ceiling, `100%` computable (zero `noncomputable` definitions), and free of
`Classical.choice` across all core data types, codecs, and `BinaryMachine` programs:

1. **Self-Delimiting Binary-Indexed CNF Codec (`encodeFormulaBin`, `decodeFormulaBin`):**
   - Variable indices `v : Nat` are encoded in little-endian canonical binary with bit-doubling
     delimiter framing (`natBinPrefix v`, length `≤ 2 * Nat.log2 (v + 2) + 3 = O(log(v + 2))`).
   - An $m$-clause $k$-SAT formula on $n$ variables has bit-length `O(m * k * log(n + 2))`.
   - Proves bijective round-trip soundness (`decodeFormulaBin (encodeFormulaBin F) = some F` and
     `decodeFormulaBin w = some F → w = encodeFormulaBin F`).

2. **Variable Compression, `satWordBin`, Direct Embedding, & Tseitin Translation:**
   - **Variable Compression (`compressedFormula`):** A binary CNF `F` of encoded length `N` names
     at most `N` distinct variables. Renumbering occurring variables in first-appearance order to
     `0, ..., k - 1` (`k ≤ N`) preserves satisfiability (`satisfiable_compressedFormula_iff`) and
     yields quadratic unary size `|encodeFormula (compressedFormula F)| ≤ N^2 + 20 * N + 5`.
   - **Direct CNF Embedding (`cnfToFormula`):** Proves `|encodeFormulaBin F| ≤ |encodeFormula (cnfToFormula F)|`.
   - **Tseitin CNF Translation (`formulaToBinCNF`):** Translates any `Formula n` to an
     equisatisfiable 3-CNF `BinCNF` of size `O(|encodeFormula f| * log(|encodeFormula f| + 2))`.

3. **Reusable `BinaryMachine` Tape-Field Primitives & Packed-Register Gadgets (Section 3A):**
   - Self-delimiting tuple framing (`encField`, `packFields`), 3-way head branching
     (`popHeadBranchBlock`), `natBinPrefix` / `encField` streaming decoders (`firstEncStep`,
     `restNatBinStep`, `firstNatBinStep`), binary variable-index incrementer (`incBinAppendBlock`),
   - 8-state well-formedness DFA block (`isWellFormedBinBlock`), arbitrary-left-stack
     `dropPrefixFields_anyL_exec`, `pushTrans1`, and polynomial-time packed word equality
     (`eqWordsBlock`).

The polynomial-time reductions, `InP` / `InPPoly` equivalences, crossing lower bound, and
eight-way separation transport live in `PNP.BinarySATCodecBridge` importing this module.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BinarySATCodecBridge

open PNP.BinaryMachine PNP.BinarySubroutineComposition PNP.BinaryBlock
open PNP.ClockedSearch PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.SATUniversalSearch
open PNP.FramedCallLayout (blanks)
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton
open PNP.BinaryCrossingLowerBound

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-! ## Section 1: Binary-Indexed CNF Syntax, Semantics, and Self-Delimiting Codec -/

/-- A propositional literal with an unbounded natural-number variable index `var : Nat`
and polarity `pos : Bool` (`true` denotes `x_var`, `false` denotes `¬x_var`). -/
structure BinLiteral where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

/-- A propositional disjunctive clause over binary-indexed literals. -/
abbrev BinClause := List BinLiteral

/-- A propositional conjunctive-normal-form formula as a list of clauses. -/
abbrev BinCNF := List BinClause

/-- Evaluate a single binary-indexed literal under valuation `σ : Nat → Bool`. -/
def evalLiteral (σ : Nat → Bool) (l : BinLiteral) : Bool :=
  if l.pos then σ l.var else !(σ l.var)

/-- Evaluate a disjunctive clause under valuation `σ : Nat → Bool`. -/
def evalClause (σ : Nat → Bool) (c : BinClause) : Bool :=
  c.any (evalLiteral σ)

/-- Evaluate a binary-indexed CNF formula under valuation `σ : Nat → Bool`. -/
def evalFormula (σ : Nat → Bool) (F : BinCNF) : Bool :=
  F.all (evalClause σ)

/-- Extensionality of `evalFormula`: valuations agreeing on all occurring variables
give identical Boolean values on `F`. -/
theorem evalFormula_congr {σ₁ σ₂ : Nat → Bool} {F : BinCNF}
    (h : ∀ c ∈ F, ∀ l ∈ c, σ₁ l.var = σ₂ l.var) :
    evalFormula σ₁ F = evalFormula σ₂ F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [evalFormula, List.all_cons]
      have hc : evalClause σ₁ c = evalClause σ₂ c := by
        have hmem := h c List.mem_cons_self
        clear ih h
        induction c with
        | nil => rfl
        | cons l ls ihl =>
            simp only [evalClause, List.any_cons]
            have hl : evalLiteral σ₁ l = evalLiteral σ₂ l := by
              have hvar := hmem l List.mem_cons_self
              simp only [evalLiteral, hvar]
            have hls : ls.any (evalLiteral σ₁) = ls.any (evalLiteral σ₂) :=
              ihl (fun l' hl' => hmem l' (List.mem_cons_of_mem _ hl'))
            rw [hl, hls]
      rw [hc]
      have hcs : cs.all (evalClause σ₁) = cs.all (evalClause σ₂) :=
        ih (fun c' hc' l hl => h c' (List.mem_cons_of_mem _ hc') l hl)
      rw [hcs]

/-- Canonical little-endian binary bit list of a natural number (`0 ↦ []`; nonzero numbers
always end in `true`, i.e., no trailing `false`). -/
def natToBits (n : Nat) : Word :=
  if _h : n = 0 then [] else (n % 2 == 1) :: natToBits (n / 2)
termination_by n
decreasing_by omega

/-- Decode a little-endian binary bit list back to a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

private def lastBool : Bool → Word → Bool
  | b, [] => b
  | _, b :: bs => lastBool b bs

@[simp] private theorem lastBool_nil (b : Bool) : lastBool b [] = b := rfl
@[simp] private theorem lastBool_cons (a b : Bool) (bs : Word) :
    lastBool a (b :: bs) = lastBool b bs := rfl

/-- Canonicality predicate on little-endian bit lists: either empty (`0`) or ends with `true`. -/
def isCanonicalBits : Word → Bool
  | [] => true
  | b :: bs => lastBool b bs

/-- Bit representation of `0` is empty. -/
@[simp] theorem natToBits_zero : natToBits 0 = [] := by
  rw [natToBits]; rfl

/-- Recursion equation for `natToBits` on positive naturals. -/
theorem natToBits_pos {n : Nat} (hn : n ≠ 0) :
    natToBits n = (n % 2 == 1) :: natToBits (n / 2) := by
  rw [natToBits]; simp only [hn, ↓reduceDIte]

/-- Round-trip: `bitsToNat (natToBits n) = n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [bitsToNat]
      | succ m =>
          rw [natToBits_pos (Nat.succ_ne_zero m), bitsToNat, ih ((m + 1) / 2) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
          · simp only [h0, Nat.zero_ne_add_one, beq_iff_eq, ↓reduceIte]; omega
          · simp only [h1, beq_self_eq_true, ↓reduceIte]; omega

private theorem bitsToNat_pos_of_canonical {bs : Word} (hne : bs ≠ []) (hc : isCanonicalBits bs = true) :
    0 < bitsToNat bs := by
  induction bs with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
      cases bs with
      | nil =>
          obtain rfl : b = true := by simpa [isCanonicalBits] using hc
          decide
      | cons b2 bs2 =>
          have hsub : 0 < bitsToNat (b2 :: bs2) :=
            ih (List.cons_ne_nil _ _) (by simpa [isCanonicalBits] using hc)
          change 0 < (if b then 1 else 0) + 2 * bitsToNat (b2 :: bs2)
          omega

/-- Canonical bit lists survive `natToBits (bitsToNat bs) = bs`. -/
theorem natToBits_bitsToNat {bs : Word} (hc : isCanonicalBits bs = true) :
    natToBits (bitsToNat bs) = bs := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      cases bs with
      | nil =>
          obtain rfl : b = true := by simpa [isCanonicalBits] using hc
          simp only [bitsToNat, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
          rw [natToBits_pos (by decide)]; simp
      | cons b2 bs2 =>
          have hsub : isCanonicalBits (b2 :: bs2) = true := by
            simpa [isCanonicalBits] using hc
          have ih' := ih hsub
          have hpos : 0 < bitsToNat (b2 :: bs2) :=
            bitsToNat_pos_of_canonical (List.cons_ne_nil _ _) hsub
          have hval_pos : bitsToNat (b :: b2 :: bs2) ≠ 0 := by
            change (if b then 1 else 0) + 2 * bitsToNat (b2 :: bs2) ≠ 0; omega
          rw [natToBits_pos hval_pos]
          have hmod : bitsToNat (b :: b2 :: bs2) % 2 = if b then 1 else 0 := by
            cases b
            · simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right]
            · simp only [bitsToNat, ↓reduceIte]
              omega
          have hdiv : bitsToNat (b :: b2 :: bs2) / 2 = bitsToNat (b2 :: bs2) := by
            cases b
            · simp only [bitsToNat, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
              exact Nat.mul_div_right _ (by decide)
            · simp only [bitsToNat, ↓reduceIte]
              omega
          rw [hmod, hdiv, ih']
          cases b <;> rfl

/-- Every `natToBits n` is canonical (no trailing `false`). -/
theorem isCanonicalBits_natToBits (n : Nat) : isCanonicalBits (natToBits n) = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [isCanonicalBits]
      | succ m =>
          rw [natToBits_pos (Nat.succ_ne_zero m)]
          cases hdiv : (m + 1) / 2 with
          | zero =>
              have hm0 : m = 0 := by omega
              subst hm0; simp [isCanonicalBits]
          | succ k =>
              have hne : natToBits (k + 1) ≠ [] := by
                rw [natToBits_pos (Nat.succ_ne_zero k)]
                exact List.cons_ne_nil _ _
              have hsub : isCanonicalBits (natToBits (k + 1)) = true :=
                hdiv ▸ ih ((m + 1) / 2) (by omega)
              rcases List.exists_cons_of_ne_nil hne with ⟨hd, tl, heq⟩
              rw [heq] at hsub ⊢
              simpa [isCanonicalBits] using hsub

/-- Canonical bit-length bound: `(natToBits n).length ≤ Nat.log2 n + 1` (and `= 0` for `n = 0`). -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ Nat.log2 n + 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp
      | succ m =>
          rw [natToBits_pos (Nat.succ_ne_zero m), List.length_cons]
          rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
          · simp
          · have hlog : Nat.log2 (m + 1) = Nat.log2 ((m + 1) / 2) + 1 := by
              rw [Nat.log2_def]; split_ifs with h <;> omega
            have hdiv_lt : (m + 1) / 2 < m + 1 := by omega
            have ih' := ih ((m + 1) / 2) hdiv_lt
            have hdiv_eq : m.succ / 2 = (m + 1) / 2 := rfl
            rw [hdiv_eq]
            omega

/-- Monotonicity of `natToBits` length via `Nat.log2`: `(natToBits n).length ≤ Nat.log2 (n + 2) + 1`. -/
theorem natToBits_length_le_log2_add2 (n : Nat) :
    (natToBits n).length ≤ Nat.log2 (n + 2) + 1 := by
  have h1 := natToBits_length_le n
  have h2 : Nat.log2 n ≤ Nat.log2 (n + 2) := by
    by_cases hn : n = 0
    · subst hn; simp
    · have hlt := lt_pow2_log2_succ (n + 2)
      have hlt' : n < 2 ^ (Nat.log2 (n + 2) + 1) := by omega
      have hlog := log2_lt_of_lt_pow2 (Nat.succ_pos _) hlt'
      omega
  omega

/-- Self-delimiting binary encoding of a natural number `n`: each bit `b` of `natToBits n`
becomes `[true, b]`, terminated by `[false]`. Length is `2 * (natToBits n).length + 1 = O(log(n + 2))`. -/
def natBinPrefix (n : Nat) : Word :=
  (natToBits n).flatMap (fun b => [true, b]) ++ [false]

/-- Exact bit-length of `natBinPrefix n`. -/
@[simp] theorem natBinPrefix_length (n : Nat) :
    (natBinPrefix n).length = 2 * (natToBits n).length + 1 := by
  unfold natBinPrefix
  rw [List.length_append, List.length_singleton]
  congr 1
  induction natToBits n with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
      omega

/-- Logarithmic upper bound on `natBinPrefix n`: `|(natBinPrefix n)| ≤ 2 * Nat.log2 (n + 2) + 3`. -/
theorem natBinPrefix_length_le (n : Nat) :
    (natBinPrefix n).length ≤ 2 * Nat.log2 (n + 2) + 3 := by
  have h := natToBits_length_le_log2_add2 n
  rw [natBinPrefix_length]
  omega

/-- Linear upper bound on `natBinPrefix n` relative to unary `n + 1`: `|(natBinPrefix n)| ≤ n + 3`. -/
theorem natBinPrefix_length_le_linear (n : Nat) :
    (natBinPrefix n).length ≤ n + 3 := by
  have h1 : 2 * (natToBits n).length ≤ n + 2 := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
        rcases n with _ | _ | _ | _ | m
        · simp
        · simp [natToBits]
        · simp [natToBits]
        · simp [natToBits]
        · have hdiv_lt : (m + 4) / 2 < m + 4 := by omega
          have ih' := ih ((m + 4) / 2) hdiv_lt
          have hpos := natToBits_pos (show m + 4 ≠ 0 by omega)
          have hdiv_eq : (m + 4).succ / 2 = (m + 4 + 1) / 2 := rfl
          rw [hpos, List.length_cons]
          omega
  rw [natBinPrefix_length]
  omega

private def parseNatBinAux : Word → Word → Option (Word × Word)
  | acc, false :: rest => some (acc.reverse, rest)
  | acc, true :: b :: rest => parseNatBinAux (b :: acc) rest
  | _, _ => none

/-- Decode a canonical `natBinPrefix` prefix, returning `(n, rest)` iff the prefix is valid
and its little-endian bits have no trailing `false`. -/
def parseNatBin (xs : Word) : Option (Nat × Word) := do
  let (bs, rest) ← parseNatBinAux [] xs
  if isCanonicalBits bs then some (bitsToNat bs, rest) else none

private theorem parseNatBinAux_append (bs acc rest : Word) :
    parseNatBinAux acc (bs.flatMap (fun b => [true, b]) ++ false :: rest) =
      some (acc.reverse ++ bs, rest) := by
  induction bs generalizing acc with
  | nil => simp [parseNatBinAux]
  | cons b bs ih =>
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        parseNatBinAux]
      rw [ih (b :: acc)]
      simp [List.reverse_cons, List.append_assoc]

/-- Round-trip parsing of `natBinPrefix`: `parseNatBin (natBinPrefix n ++ rest) = some (n, rest)`. -/
@[simp] theorem parseNatBin_append (n : Nat) (rest : Word) :
    parseNatBin (natBinPrefix n ++ rest) = some (n, rest) := by
  have haux := parseNatBinAux_append (natToBits n) [] rest
  simp only [List.reverse_nil, List.nil_append] at haux
  simp only [parseNatBin, natBinPrefix, List.append_assoc, List.singleton_append, haux,
    Bind.bind, Option.bind, isCanonicalBits_natToBits, ↓reduceIte, bitsToNat_natToBits]

private theorem parseNatBinAux_sound_len :
    ∀ (k : Nat) (xs acc bs rest : Word), xs.length ≤ k →
      parseNatBinAux acc xs = some (bs, rest) →
      ∃ suf : Word, bs = acc.reverse ++ suf ∧ xs = suf.flatMap (fun b => [true, b]) ++ false :: rest
  | _, [], _, _, _, _, h => by simp [parseNatBinAux] at h
  | _, false :: xs, acc, bs, rest, _, h => by
      simp only [parseNatBinAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨[], by simp, rfl⟩
  | _, [true], _, _, _, _, h => by simp [parseNatBinAux] at h
  | k + 1, true :: b :: xs, acc, bs, rest, hk, h => by
      simp only [parseNatBinAux] at h
      have hk' : xs.length ≤ k := by simp only [List.length_cons] at hk; omega
      obtain ⟨suf, hbs, hxs⟩ := parseNatBinAux_sound_len k xs (b :: acc) bs rest hk' h
      refine ⟨b :: suf, ?_, ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using hbs
      · simp [List.flatMap_cons, hxs, List.append_assoc]

private theorem parseNatBinAux_sound (xs acc bs rest : Word)
    (h : parseNatBinAux acc xs = some (bs, rest)) :
    ∃ suf : Word, bs = acc.reverse ++ suf ∧ xs = suf.flatMap (fun b => [true, b]) ++ false :: rest :=
  parseNatBinAux_sound_len xs.length xs acc bs rest le_rfl h

/-- Soundness of `parseNatBin`: every successful parse reconstructs the exact prefix `natBinPrefix n`. -/
theorem parseNatBin_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseNatBin xs = some (n, rest)) : xs = natBinPrefix n ++ rest := by
  unfold parseNatBin at h
  obtain ⟨⟨bs, rest'⟩, haux, hif⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hif
  split at hif
  next hcan =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hif
    rcases hif with ⟨rfl, rfl⟩
    obtain ⟨suf, hsuf, hxs⟩ := parseNatBinAux_sound xs [] bs rest' haux
    rw [List.reverse_nil, List.nil_append] at hsuf
    subst hsuf
    unfold natBinPrefix
    rw [natToBits_bitsToNat hcan]
    simpa [List.cons_append] using hxs
  next => simp at hif

/-- Self-delimiting encoding of a binary-indexed literal `⟨var, pos⟩`: `[pos] ++ natBinPrefix var`. -/
def encodeLiteralBin (l : BinLiteral) : Word :=
  l.pos :: natBinPrefix l.var

/-- Self-delimiting encoding of a disjunctive clause (`true` per literal, terminated by `false`). -/
def encodeClauseBin : BinClause → Word
  | [] => [false]
  | l :: ls => true :: encodeLiteralBin l ++ encodeClauseBin ls

/-- Self-delimiting encoding of a binary-indexed CNF formula (`true` per clause, terminated by `false`). -/
def encodeFormulaBin : BinCNF → Word
  | [] => [false]
  | c :: cs => true :: encodeClauseBin c ++ encodeFormulaBin cs

/-- Parse a single binary-indexed literal from `xs`. -/
def parseLiteralBin : Word → Option (BinLiteral × Word)
  | [] => none
  | pos :: rest => (parseNatBin rest).map fun p => (⟨p.1, pos⟩, p.2)

/-- Bounded-fuel parser for a binary-indexed clause. -/
def parseClauseBin : Nat → Word → Option (BinClause × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest => do
      let (l, r₁) ← parseLiteralBin rest
      let (ls, r₂) ← parseClauseBin fuel r₁
      pure (l :: ls, r₂)
  | _ + 1, [] => none

/-- Bounded-fuel parser for a binary-indexed CNF formula. -/
def parseFormulaBin : Nat → Word → Option (BinCNF × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest => do
      let (c, r₁) ← parseClauseBin fuel rest
      let (cs, r₂) ← parseFormulaBin fuel r₁
      pure (c :: cs, r₂)
  | _ + 1, [] => none

/-- Total binary-indexed CNF decoder: succeeds iff `xs` is a valid canonical CNF encoding
with zero trailing bits. -/
def decodeFormulaBin (xs : Word) : Option BinCNF := do
  let (F, rest) ← parseFormulaBin (xs.length + 1) xs
  if rest.isEmpty then some F else none

@[simp] private theorem parseLiteralBin_append (l : BinLiteral) (rest : Word) :
    parseLiteralBin (encodeLiteralBin l ++ rest) = some (l, rest) := by
  simp [encodeLiteralBin, parseLiteralBin, parseNatBin_append]

private theorem parseLiteralBin_sound {xs : Word} {l : BinLiteral} {rest : Word}
    (h : parseLiteralBin xs = some (l, rest)) : xs = encodeLiteralBin l ++ rest := by
  cases xs with
  | nil => simp [parseLiteralBin] at h
  | cons pos tail =>
      simp only [parseLiteralBin, Option.map_eq_some_iff] at h
      obtain ⟨⟨v, r'⟩, hp, rfl, rfl⟩ := h
      rw [parseNatBin_sound hp]; rfl

private theorem parseClauseBin_append (c : BinClause) :
    ∀ {fuel : Nat} (rest : Word), (encodeClauseBin c).length ≤ fuel →
      parseClauseBin fuel (encodeClauseBin c ++ rest) = some (c, rest) := by
  induction c with
  | nil =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [encodeClauseBin] at hf
      | succ _ => rfl
  | cons l ls ih =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [encodeClauseBin] at hf
      | succ fuel =>
          have hf' : (encodeClauseBin ls).length ≤ fuel := by
            simp only [encodeClauseBin, encodeLiteralBin, List.length_cons,
              List.length_append, natBinPrefix_length] at hf
            omega
          simp only [encodeClauseBin, List.cons_append, List.append_assoc, parseClauseBin,
            parseLiteralBin_append, Bind.bind, Option.bind]
          rw [ih rest hf']
          rfl

private theorem parseClauseBin_sound :
    ∀ {fuel : Nat} {xs rest : Word} {c : BinClause},
      parseClauseBin fuel xs = some (c, rest) → xs = encodeClauseBin c ++ rest
  | 0, _, _, _, h => by simp [parseClauseBin] at h
  | fuel + 1, xs, rest, c, h => by
      match xs with
      | [] => simp [parseClauseBin] at h
      | false :: r =>
          simp only [parseClauseBin, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | true :: r =>
          simp only [parseClauseBin] at h
          obtain ⟨⟨l, r₁⟩, hl, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨ls, r₂⟩, hls, h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only [pure] at h
          injection h with h; rcases h with ⟨rfl, rfl⟩
          dsimp only at hl hls
          rw [parseLiteralBin_sound hl, parseClauseBin_sound hls]
          simp [encodeClauseBin, List.append_assoc]

private theorem parseFormulaBin_append (F : BinCNF) :
    ∀ {fuel : Nat} (rest : Word), (encodeFormulaBin F).length ≤ fuel →
      parseFormulaBin fuel (encodeFormulaBin F ++ rest) = some (F, rest) := by
  induction F with
  | nil =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [encodeFormulaBin] at hf
      | succ _ => rfl
  | cons c cs ih =>
      intro fuel rest hf
      cases fuel with
      | zero => simp [encodeFormulaBin] at hf
      | succ fuel =>
          have h1 : (encodeClauseBin c).length ≤ fuel := by
            simp only [encodeFormulaBin, List.length_cons, List.length_append] at hf
            omega
          have h2 : (encodeFormulaBin cs).length ≤ fuel := by
            simp only [encodeFormulaBin, List.length_cons, List.length_append] at hf
            omega
          simp only [encodeFormulaBin, List.cons_append, List.append_assoc, parseFormulaBin,
            Bind.bind, Option.bind]
          rw [parseClauseBin_append c (encodeFormulaBin cs ++ rest) h1]
          dsimp only
          rw [ih rest h2]
          rfl

private theorem parseFormulaBin_sound :
    ∀ {fuel : Nat} {xs rest : Word} {F : BinCNF},
      parseFormulaBin fuel xs = some (F, rest) → xs = encodeFormulaBin F ++ rest
  | 0, _, _, _, h => by simp [parseFormulaBin] at h
  | fuel + 1, xs, rest, F, h => by
      match xs with
      | [] => simp [parseFormulaBin] at h
      | false :: r =>
          simp only [parseFormulaBin, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | true :: r =>
          simp only [parseFormulaBin] at h
          obtain ⟨⟨c, r₁⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨⟨cs, r₂⟩, hcs, h⟩ := Option.bind_eq_some_iff.mp h
          dsimp only [pure] at h
          injection h with h; rcases h with ⟨rfl, rfl⟩
          dsimp only at hc hcs
          rw [parseClauseBin_sound hc, parseFormulaBin_sound hcs]
          simp [encodeFormulaBin, List.append_assoc]

/-- Round-trip soundness: `decodeFormulaBin (encodeFormulaBin F) = some F`. -/
@[simp] theorem decodeFormulaBin_encodeFormulaBin (F : BinCNF) :
    decodeFormulaBin (encodeFormulaBin F) = some F := by
  have hp := parseFormulaBin_append F [] (Nat.le_succ _)
  simp only [List.append_nil] at hp
  simp [decodeFormulaBin, hp]

/-- Inverse soundness: `decodeFormulaBin xs = some F` implies `xs = encodeFormulaBin F`. -/
theorem decodeFormulaBin_sound {xs : Word} {F : BinCNF}
    (h : decodeFormulaBin xs = some F) : xs = encodeFormulaBin F := by
  unfold decodeFormulaBin at h
  obtain ⟨⟨F', rest⟩, hp, hif⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hif
  cases hrest : rest with
  | cons _ _ => simp [hrest] at hif
  | nil =>
      simp only [hrest, List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at hif
      subst hif
      simpa [hrest] using parseFormulaBin_sound hp

/-- Bijective characterization of `decodeFormulaBin`. -/
theorem decodeFormulaBin_eq_some_iff (xs : Word) (F : BinCNF) :
    decodeFormulaBin xs = some F ↔ xs = encodeFormulaBin F :=
  ⟨decodeFormulaBin_sound, fun h => h ▸ decodeFormulaBin_encodeFormulaBin F⟩

/-- Injectivity of `encodeFormulaBin`. -/
theorem encodeFormulaBin_injective {F G : BinCNF}
    (h : encodeFormulaBin F = encodeFormulaBin G) : F = G := by
  have hd := congrArg decodeFormulaBin h
  simpa using hd

private theorem encodeClauseBin_length_le (c : BinClause) (n : Nat)
    (hn : ∀ l ∈ c, l.var ≤ n) :
    (encodeClauseBin c).length ≤ 1 + c.length * (2 * Nat.log2 (n + 2) + 5) := by
  induction c with
  | nil => simp [encodeClauseBin]
  | cons l ls ihl =>
      have hvn : l.var ≤ n := hn l List.mem_cons_self
      have hlog : Nat.log2 (l.var + 2) ≤ Nat.log2 (n + 2) := by
        have hlt := lt_pow2_log2_succ (n + 2)
        have hlt' : l.var + 2 < 2 ^ (Nat.log2 (n + 2) + 1) := by omega
        have hlg := log2_lt_of_lt_pow2 (Nat.succ_pos _) hlt'
        omega
      have hl_len : (encodeLiteralBin l).length + 1 ≤ 2 * Nat.log2 (n + 2) + 5 := by
        have hb := natBinPrefix_length_le l.var
        simp only [encodeLiteralBin, List.length_cons]
        omega
      have hls := ihl (fun l' hl' => hn l' (List.mem_cons_of_mem _ hl'))
      simp only [encodeClauseBin, List.length_cons, List.length_append, Nat.succ_mul] at hls ⊢
      omega

/-- Bit-length bound for `m`-clause `k`-SAT formulas on `n` variables (`var ≤ n`):
`(encodeFormulaBin F).length ≤ 1 + F.length * (2 + k * (2 * Nat.log2 (n + 2) + 5))`. -/
theorem encodeFormulaBin_kSAT_length_le (F : BinCNF) (k n : Nat)
    (hk : ∀ c ∈ F, c.length ≤ k) (hn : ∀ c ∈ F, ∀ l ∈ c, l.var ≤ n) :
    (encodeFormulaBin F).length ≤ 1 + F.length * (2 + k * (2 * Nat.log2 (n + 2) + 5)) := by
  induction F with
  | nil => simp [encodeFormulaBin]
  | cons c cs ih =>
      set W := 2 * Nat.log2 (n + 2) + 5
      have hc_len : (encodeClauseBin c).length ≤ 1 + k * W := by
        have h1 := encodeClauseBin_length_le c n (hn c List.mem_cons_self)
        change (encodeClauseBin c).length ≤ 1 + c.length * W at h1
        have hkc := hk c List.mem_cons_self
        have hmul := Nat.mul_le_mul_right W hkc
        omega
      have hcs := ih (fun c' hc' => hk c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' l hl => hn c' (List.mem_cons_of_mem _ hc') l hl)
      have hlen : (encodeFormulaBin (c :: cs)).length =
          1 + (encodeClauseBin c).length + (encodeFormulaBin cs).length := by
        simp only [encodeFormulaBin, List.length_cons, List.length_append]
        omega
      have hmul_step : (c :: cs).length * (2 + k * W) = (2 + k * W) + cs.length * (2 + k * W) := by
        rw [List.length_cons, Nat.succ_mul]; omega
      clear * - hc_len hcs hlen hmul_step
      omega

/-! ## Section 2: Variable Compression, Direct CNF Embedding, and Tseitin Translation -/

/-- Append a variable ID `v` to `acc` only if it is not already present, preserving order
of first appearance. -/
def addUniqueVar (acc : List Nat) (v : Nat) : List Nat :=
  if acc.contains v then acc else acc ++ [v]

/-- Ordered duplicate-free list of distinct variable indices occurring in `F`. -/
def distinctVars (F : BinCNF) : List Nat :=
  F.foldl (fun acc c => c.foldl (fun acc' l => addUniqueVar acc' l.var) acc) []

private theorem addUniqueVar_prefix (acc : List Nat) (v : Nat) :
    ∃ suf : List Nat, addUniqueVar acc v = acc ++ suf ∧ suf.length ≤ 1 := by
  unfold addUniqueVar
  split_ifs
  · exact ⟨[], by simp, by decide⟩
  · exact ⟨[v], rfl, by simp⟩

private theorem mem_addUniqueVar_iff (acc : List Nat) (v x : Nat) :
    x ∈ addUniqueVar acc v ↔ x ∈ acc ∨ x = v := by
  unfold addUniqueVar
  split_ifs with h
  · have hv : v ∈ acc := List.contains_iff_mem.mp h
    exact ⟨fun hx => Or.inl hx, fun hx => hx.elim id (fun he => he ▸ hv)⟩
  · simp [List.mem_append]

private theorem nodup_addUniqueVar {acc : List Nat} (h : acc.Nodup) (v : Nat) :
    (addUniqueVar acc v).Nodup := by
  unfold addUniqueVar
  split_ifs with hmem
  · exact h
  · have hnot : v ∉ acc := fun hm => hmem (List.contains_iff_mem.mpr hm)
    exact List.nodup_append.mpr ⟨h, List.nodup_singleton v, fun x ha y hb => by
      rw [List.mem_singleton] at hb; subst hb; intro heq; subst heq; exact hnot ha⟩

private theorem foldl_addUniqueVar_spec (c : BinClause) (acc : List Nat) (hnd : acc.Nodup) :
    let out := c.foldl (fun a l => addUniqueVar a l.var) acc
    out.Nodup ∧ out.length ≤ acc.length + c.length ∧
      ∀ x : Nat, x ∈ out ↔ x ∈ acc ∨ ∃ l ∈ c, l.var = x := by
  induction c generalizing acc with
  | nil =>
      refine ⟨hnd, Nat.le_refl _, fun x => ⟨Or.inl, fun h => h.elim id (fun ⟨_, hm, _⟩ => by cases hm)⟩⟩
  | cons l ls ih =>
      simp only [List.foldl_cons]
      have hnd1 := nodup_addUniqueVar hnd l.var
      obtain ⟨suf, hsuf, hsuf_le⟩ := addUniqueVar_prefix acc l.var
      have hlen1 : (addUniqueVar acc l.var).length ≤ acc.length + 1 := by
        rw [hsuf, List.length_append]; omega
      obtain ⟨hnd2, hlen2, hmem2⟩ := ih (addUniqueVar acc l.var) hnd1
      refine ⟨hnd2, by simp only [List.length_cons]; omega, fun x => ?_⟩
      rw [hmem2 x, mem_addUniqueVar_iff]
      constructor
      · rintro ((hx | rfl) | ⟨l', hl', rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨l, List.mem_cons_self, rfl⟩
        · exact Or.inr ⟨l', List.mem_cons_of_mem _ hl', rfl⟩
      · rintro (hx | ⟨l', hl', rfl⟩)
        · exact Or.inl (Or.inl hx)
        · rcases List.mem_cons.mp hl' with rfl | hl'
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨l', hl', rfl⟩

private theorem foldl_distinctVars_spec (F : BinCNF) (acc : List Nat) (hnd : acc.Nodup) :
    let out := F.foldl (fun a c => c.foldl (fun a' l => addUniqueVar a' l.var) a) acc
    out.Nodup ∧ out.length ≤ acc.length + (F.map List.length).sum ∧
      ∀ x : Nat, x ∈ out ↔ x ∈ acc ∨ ∃ c ∈ F, ∃ l ∈ c, l.var = x := by
  induction F generalizing acc with
  | nil =>
      refine ⟨hnd, Nat.le_refl _, fun x => ⟨Or.inl, fun h => h.elim id (fun ⟨_, hm, _⟩ => by cases hm)⟩⟩
  | cons c cs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨hnd1, hlen1, hmem1⟩ := foldl_addUniqueVar_spec c acc hnd
      obtain ⟨hnd2, hlen2, hmem2⟩ := ih _ hnd1
      refine ⟨hnd2, by omega, fun x => ?_⟩
      rw [hmem2 x, hmem1 x]
      constructor
      · rintro ((hx | ⟨l, hl, rfl⟩) | ⟨c', hc', l, hl, rfl⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨c, List.mem_cons_self, l, hl, rfl⟩
        · exact Or.inr ⟨c', List.mem_cons_of_mem _ hc', l, hl, rfl⟩
      · rintro (hx | ⟨c', hc', l, hl, rfl⟩)
        · exact Or.inl (Or.inl hx)
        · rcases List.mem_cons.mp hc' with rfl | hc'
          · exact Or.inl (Or.inr ⟨l, hl, rfl⟩)
          · exact Or.inr ⟨c', hc', l, hl, rfl⟩

/-- Duplicate-freeness and exact membership characterization for `distinctVars F`. -/
theorem distinctVars_spec (F : BinCNF) :
    (distinctVars F).Nodup ∧ (distinctVars F).length ≤ (F.map List.length).sum ∧
      ∀ x : Nat, x ∈ distinctVars F ↔ ∃ c ∈ F, ∃ l ∈ c, l.var = x := by
  obtain ⟨h1, h2, h3⟩ := foldl_distinctVars_spec F [] List.nodup_nil
  refine ⟨h1, by simpa [distinctVars] using h2, fun x => ?_⟩
  change x ∈ F.foldl (fun a c => c.foldl (fun a' l => addUniqueVar a' l.var) a) [] ↔ _
  rw [h3 x]
  exact ⟨fun h => h.elim (fun hm => by cases hm) id, Or.inr⟩

private theorem sum_length_le_encodeClauseBin (c : BinClause) :
    c.length ≤ (encodeClauseBin c).length := by
  induction c with
  | nil => simp [encodeClauseBin]
  | cons l ls ih =>
      simp only [encodeClauseBin, List.length_cons, List.length_append, encodeLiteralBin,
        natBinPrefix_length]
      omega

private theorem sum_length_le_encodeFormulaBin (F : BinCNF) :
    F.length + (F.map List.length).sum ≤ (encodeFormulaBin F).length := by
  induction F with
  | nil => simp [encodeFormulaBin]
  | cons c cs ih =>
      have hc := sum_length_le_encodeClauseBin c
      simp only [encodeFormulaBin, List.length_cons, List.length_append, List.map_cons,
        List.sum_cons] at ih ⊢
      omega

/-- Any binary-indexed CNF formula encoded by `w = encodeFormulaBin F` mentions at most `|w|`
distinct variables (even when individual indices reach `2^|w|`). -/
theorem distinctVars_length_le (F : BinCNF) :
    (distinctVars F).length ≤ (encodeFormulaBin F).length :=
  Nat.le_trans (distinctVars_spec F).2.1
    (Nat.le_trans (Nat.le_add_left _ _) (sum_length_le_encodeFormulaBin F))

/-- Compress a single literal `l` using ordered variable table `vs`. -/
def compressLiteral (vs : List Nat) (l : BinLiteral) : Formula vs.length :=
  let idx := vs.idxOf l.var
  if h : idx < vs.length then
    if l.pos then .neg (.var ⟨idx, h⟩) else .var ⟨idx, h⟩
  else .falsum

/-- Compress a clause `c` via De Morgan conjunction of negated literals. -/
def compressClause (vs : List Nat) (c : BinClause) : Formula vs.length :=
  .neg (c.foldr (fun l acc => .conj (compressLiteral vs l) acc) (.neg .falsum))

/-- Compress a binary-indexed CNF formula `F` against variable table `vs`. -/
def compressedBody (vs : List Nat) : BinCNF → Formula vs.length
  | [] => .neg .falsum
  | c :: cs => .conj (compressClause vs c) (compressedBody vs cs)

/-- Compressed unary-indexed `Formula` corresponding to `F : BinCNF`, renumbering
occurring variables to `0, ..., (distinctVars F).length - 1`. -/
def compressedFormula (F : BinCNF) : Formula (distinctVars F).length :=
  compressedBody (distinctVars F) F

private theorem eval_compressLiteral {vs : List Nat} {l : BinLiteral}
    (hl : l.var ∈ vs) (a : Assignment vs.length) (σ : Nat → Bool)
    (hσ : ∀ i : Fin vs.length, σ vs[i.val] = a i) :
    (compressLiteral vs l).eval a = !(evalLiteral σ l) := by
  have hlt : vs.idxOf l.var < vs.length := List.idxOf_lt_length_of_mem hl
  have hget : vs[vs.idxOf l.var]'hlt = l.var := List.getElem_idxOf hlt
  have ha : a ⟨vs.idxOf l.var, hlt⟩ = σ l.var := by
    rw [← hσ ⟨vs.idxOf l.var, hlt⟩, hget]
  simp only [compressLiteral, hlt, ↓reduceDIte]
  cases hp : l.pos with
  | false => simp [Formula.eval, evalLiteral, hp, ha]
  | true => simp [Formula.eval, evalLiteral, hp, ha]

private theorem eval_compressClause {vs : List Nat} {c : BinClause}
    (hc : ∀ l ∈ c, l.var ∈ vs) (a : Assignment vs.length) (σ : Nat → Bool)
    (hσ : ∀ i : Fin vs.length, σ vs[i.val] = a i) :
    (compressClause vs c).eval a = evalClause σ c := by
  unfold compressClause evalClause
  suffices h : (c.foldr (fun l acc => Formula.conj (compressLiteral vs l) acc)
      (Formula.neg Formula.falsum)).eval a = !(c.any (evalLiteral σ)) by
    simp only [Formula.eval, h, Bool.not_not]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.foldr_cons, Formula.eval, List.any_cons]
      have hl := eval_compressLiteral (hc l List.mem_cons_self) a σ hσ
      have hls := ih (fun l' hl' => hc l' (List.mem_cons_of_mem _ hl'))
      rw [hl, hls]
      cases evalLiteral σ l <;> cases ls.any (evalLiteral σ) <;> rfl

private theorem eval_compressedBody {vs : List Nat} {F : BinCNF}
    (hF : ∀ c ∈ F, ∀ l ∈ c, l.var ∈ vs) (a : Assignment vs.length) (σ : Nat → Bool)
    (hσ : ∀ i : Fin vs.length, σ vs[i.val] = a i) :
    (compressedBody vs F).eval a = evalFormula σ F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [compressedBody, Formula.eval, evalFormula, List.all_cons]
      rw [eval_compressClause (hF c List.mem_cons_self) a σ hσ]
      congr 1
      exact ih (fun c' hc' l hl => hF c' (List.mem_cons_of_mem _ hc') l hl)

private theorem idxOf_getElem_of_nodup :
    ∀ (l : List Nat), l.Nodup → ∀ (i : Nat) (hi : i < l.length), l.idxOf l[i] = i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | a :: xs, hnd, 0, _ => by
      simp [List.idxOf_cons_self]
  | a :: xs, hnd, i + 1, hi => by
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have hnd' := List.nodup_cons.mp hnd
      have hne : (a == xs[i]'hi') = false := by
        rw [beq_eq_false_iff_ne]
        intro heq
        apply hnd'.1
        rw [heq]
        exact List.getElem_mem hi'
      simp only [List.getElem_cons_succ, List.idxOf_cons, hne, Bool.false_eq_true, ↓reduceIte]
      rw [idxOf_getElem_of_nodup xs hnd'.2 i hi']

/-- Satisfiability preservation of variable compression: `compressedFormula F` is satisfiable
iff `∃ σ : Nat → Bool, evalFormula σ F = true`. -/
theorem satisfiable_compressedFormula_iff (F : BinCNF) :
    FiniteSearch.Satisfiable (compressedFormula F) ↔ ∃ σ : Nat → Bool, evalFormula σ F = true := by
  let vs := distinctVars F
  have hmem : ∀ c ∈ F, ∀ l ∈ c, l.var ∈ vs := fun c hc l hl =>
    (distinctVars_spec F).2.2 l.var |>.mpr ⟨c, hc, l, hl, rfl⟩
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun v => if hv : vs.idxOf v < vs.length then a ⟨vs.idxOf v, hv⟩ else false, ?_⟩
    have hnd := (distinctVars_spec F).1
    have hσ : ∀ i : Fin vs.length,
        (if hv : vs.idxOf vs[i.val] < vs.length then
          a ⟨vs.idxOf vs[i.val], hv⟩ else false) = a i := by
      intro i
      have hidx : vs.idxOf vs[i.val] = i.val := idxOf_getElem_of_nodup vs hnd i.val i.isLt
      simp only [hidx, i.isLt, ↓reduceDIte]
      rfl
    rw [← eval_compressedBody hmem a _ hσ]
    exact ha
  · rintro ⟨σ, hσ⟩
    refine ⟨fun i => σ vs[i.val], ?_⟩
    unfold compressedFormula
    rw [eval_compressedBody hmem _ σ (fun _ => rfl)]
    exact hσ

/-- Executable Boolean SAT decision procedure for binary-indexed CNF formulas, defined via
variable compression and `FiniteSearch.sat`. -/
def satBinCNF (F : BinCNF) : Bool :=
  FiniteSearch.sat (compressedFormula F)

/-- Executable total Boolean SAT membership on raw binary words for binary-indexed CNF;
malformed words are rejected (`false`). -/
def satWordBin (xs : Word) : Bool :=
  match decodeFormulaBin xs with
  | none => false
  | some F => satBinCNF F

/-- Decidable satisfiability characterization of `satWordBin` on valid encodings `encodeFormulaBin F`. -/
theorem satWordBin_encodeFormulaBin_iff (F : BinCNF) :
    satWordBin (encodeFormulaBin F) = true ↔ ∃ σ : Nat → Bool, evalFormula σ F = true := by
  simp only [satWordBin, decodeFormulaBin_encodeFormulaBin, satBinCNF,
    sat_iff_satisfiable, satisfiable_compressedFormula_iff]

/-- Malformed words are rejected by `satWordBin`. -/
theorem satWordBin_malformed {xs : Word} (h : decodeFormulaBin xs = none) :
    satWordBin xs = false := by
  simp [satWordBin, h]

private theorem encodeBody_compressClause_length_le (vs : List Nat) (c : BinClause) :
    (encodeBody (compressClause vs c)).length ≤ 6 + c.length * (vs.length + 10) := by
  unfold compressClause
  suffices h : (encodeBody (c.foldr (fun l acc => Formula.conj (compressLiteral vs l) acc)
      (Formula.neg Formula.falsum))).length ≤ 4 + c.length * (vs.length + 10) by
    simp only [encodeBody, List.length_append, List.length_cons, List.length_nil]
    omega
  induction c with
  | nil => simp [encodeBody]
  | cons l ls ih =>
      have hl_len : (encodeBody (compressLiteral vs l)).length ≤ vs.length + 8 := by
        by_cases hlt : vs.idxOf l.var < vs.length <;> cases hpos : l.pos <;>
          simp [compressLiteral, hlt, hpos, encodeBody, unary_length] <;> omega
      simp only [List.foldr_cons, encodeBody, List.length_append, List.length_cons,
        List.length_nil, Nat.succ_mul] at ih ⊢
      omega

/-- Polynomial (`O(|w|^2)`) size bound on the unary-indexed compressed formula produced from
any binary-indexed CNF formula `F`. -/
theorem encodeFormula_compressedFormula_length_le (F : BinCNF) :
    (encodeFormula (compressedFormula F)).length ≤
      (encodeFormulaBin F).length ^ 2 + 20 * (encodeFormulaBin F).length + 5 := by
  set N := (encodeFormulaBin F).length
  have hvs : (distinctVars F).length ≤ N := distinctVars_length_le F
  have hsum : F.length + (F.map List.length).sum ≤ N := sum_length_le_encodeFormulaBin F
  have hbody : (encodeBody (compressedBody (distinctVars F) F)).length ≤
      4 + 8 * F.length + (F.map List.length).sum * (N + 10) := by
    have hgen : ∀ cs : BinCNF,
        (encodeBody (compressedBody (distinctVars F) cs)).length ≤
          4 + 8 * cs.length + (cs.map List.length).sum * (N + 10) := by
      intro cs
      induction cs with
      | nil => simp [compressedBody, encodeBody]
      | cons c cs ih =>
          have hc := encodeBody_compressClause_length_le (distinctVars F) c
          have hc_le : (encodeBody (compressClause (distinctVars F) c)).length ≤
              6 + c.length * (N + 10) := by
            have hm := Nat.mul_le_mul_left c.length (show (distinctVars F).length + 10 ≤ N + 10 by omega)
            omega
          simp only [compressedBody, encodeBody, List.length_append, List.length_cons,
            List.length_nil, List.map_cons, List.sum_cons, Nat.add_mul] at ih ⊢
          omega
    exact hgen F
  have hmul : (F.map List.length).sum * (N + 10) ≤ N * (N + 10) :=
    Nat.mul_le_mul_right (N + 10) (by omega)
  have hsq : N * (N + 10) = N ^ 2 + 10 * N := by
    rw [Nat.mul_add, Nat.pow_two, Nat.mul_comm N 10]
  simp only [encodeFormula, compressedFormula, List.length_append, unary_length]
  omega

/-- Direct unary-indexed `Formula` embedding of a `BinCNF` over its maximum variable index + 1. -/
def cnfMaxVarSucc (F : BinCNF) : Nat :=
  F.foldl (fun acc c => c.foldl (fun m l => max m (l.var + 1)) acc) 0

private theorem cnfMaxVarSucc_spec (F : BinCNF) :
    ∀ c ∈ F, ∀ l ∈ c, l.var < cnfMaxVarSucc F := by
  have hgen : ∀ (cs : BinCNF) (acc : Nat),
      (∀ c ∈ cs, ∀ l ∈ c, l.var < cs.foldl (fun a c' => c'.foldl (fun m l' => max m (l'.var + 1)) a) acc) ∧
      acc ≤ cs.foldl (fun a c' => c'.foldl (fun m l' => max m (l'.var + 1)) a) acc := by
    intro cs
    induction cs with
    | nil => intro acc; exact ⟨(fun _ hm => by cases hm), Nat.le_refl _⟩
    | cons c cs ih =>
        intro acc
        have hc : ∀ (ls : BinClause) (a : Nat),
            (∀ l ∈ ls, l.var < ls.foldl (fun m l' => max m (l'.var + 1)) a) ∧
            a ≤ ls.foldl (fun m l' => max m (l'.var + 1)) a := by
          intro ls
          induction ls with
          | nil => intro a; exact ⟨(fun _ hm => by cases hm), Nat.le_refl _⟩
          | cons l ls ihl =>
              intro a
              obtain ⟨h1, h2⟩ := ihl (max a (l.var + 1))
              refine ⟨fun l' hl' => ?_, Nat.le_trans (Nat.le_max_left _ _) h2⟩
              rcases List.mem_cons.mp hl' with rfl | hl'
              · exact Nat.lt_of_lt_of_le
                  (Nat.lt_of_lt_of_le (Nat.lt_succ_self l'.var) (Nat.le_max_right a (l'.var + 1))) h2
              · exact h1 l' hl'
        obtain ⟨hc1, hc2⟩ := hc c acc
        obtain ⟨hs1, hs2⟩ := ih (c.foldl (fun m l' => max m (l'.var + 1)) acc)
        refine ⟨fun c' hc' l hl => ?_, Nat.le_trans hc2 hs2⟩
        rcases List.mem_cons.mp hc' with rfl | hc'
        · exact Nat.lt_of_lt_of_le (hc1 l hl) hs2
        · exact hs1 c' hc' l hl
  exact (hgen F 0).1

/-- Direct `Formula` corresponding to `F : BinCNF` over variables `Fin (cnfMaxVarSucc F)`
(without variable compression). -/
def cnfToFormula (F : BinCNF) : Formula (cnfMaxVarSucc F) :=
  let litF (l : BinLiteral) : Formula (cnfMaxVarSucc F) :=
    if h : l.var < cnfMaxVarSucc F then
      if l.pos then .neg (.var ⟨l.var, h⟩) else .var ⟨l.var, h⟩
    else .falsum
  let clF (c : BinClause) : Formula (cnfMaxVarSucc F) :=
    .neg (c.foldr (fun l acc => .conj (litF l) acc) (.neg .falsum))
  F.foldr (fun c acc => .conj (clF c) acc) (.neg .falsum)

/-- Bit-length of `encodeFormulaBin F` never exceeds `encodeFormula (cnfToFormula F)`. -/
theorem encodeFormulaBin_length_le_encodeFormula (F : BinCNF) :
    (encodeFormulaBin F).length ≤ (encodeFormula (cnfToFormula F)).length := by
  let N := cnfMaxVarSucc F
  have hmax : ∀ c ∈ F, ∀ l ∈ c, l.var < N := cnfMaxVarSucc_spec F
  have hlits : ∀ c : BinClause, (∀ l ∈ c, l.var < N) →
      (encodeClauseBin c).length ≤
        (encodeBody (.neg (c.foldr (fun l acc => Formula.conj
          (if h : l.var < N then
            if l.pos then Formula.neg (Formula.var ⟨l.var, h⟩) else Formula.var ⟨l.var, h⟩
          else Formula.falsum) acc) (Formula.neg Formula.falsum)))).length := by
    intro c hcl
    suffices h : (encodeClauseBin c).length ≤
        (encodeBody (c.foldr (fun l acc => Formula.conj
          (if h : l.var < N then
            if l.pos then Formula.neg (Formula.var ⟨l.var, h⟩) else Formula.var ⟨l.var, h⟩
          else Formula.falsum) acc) (Formula.neg Formula.falsum))).length + 2 by
      simp only [encodeBody, List.length_append, List.length_cons, List.length_nil] at h ⊢
      omega
    induction c with
    | nil => simp [encodeClauseBin, encodeBody]
    | cons l ls ih =>
        have hlt : l.var < N := hcl l List.mem_cons_self
        have hlin := natBinPrefix_length_le_linear l.var
        have ih' := ih (fun l' hl' => hcl l' (List.mem_cons_of_mem _ hl'))
        have hlit_le : (encodeLiteralBin l).length ≤
            (encodeBody (if h : l.var < N then
              if l.pos then Formula.neg (Formula.var ⟨l.var, h⟩) else Formula.var ⟨l.var, h⟩
            else Formula.falsum)).length := by
          rw [dite_eq_left_of_eq_true (eq_true hlt)]
          simp only [encodeLiteralBin, List.length_cons]
          have hlin' : 2 * (natToBits l.var).length + 1 ≤ l.var + 3 := by
            simpa [natBinPrefix_length] using hlin
          cases hp : l.pos <;> simp [hp, encodeBody, unary_length] <;> omega
        simp only [encodeClauseBin, List.foldr_cons, encodeBody, List.length_append,
          List.length_cons, List.length_nil] at ih' ⊢
        omega
  have hbody : ∀ cs : BinCNF, (∀ c ∈ cs, ∀ l ∈ c, l.var < N) →
      (encodeFormulaBin cs).length ≤
        (encodeBody (cs.foldr (fun c acc => Formula.conj (.neg (c.foldr (fun l acc' =>
          Formula.conj (if h : l.var < N then
            if l.pos then Formula.neg (Formula.var ⟨l.var, h⟩) else Formula.var ⟨l.var, h⟩
          else Formula.falsum) acc') (Formula.neg Formula.falsum))) acc)
          (Formula.neg Formula.falsum))).length := by
    intro cs hcs
    induction cs with
    | nil => simp [encodeFormulaBin, encodeBody]
    | cons c cs ih =>
        have h1 := hlits c (fun l hl => hcs c List.mem_cons_self l hl)
        have h2 := ih (fun c' hc' l hl => hcs c' (List.mem_cons_of_mem _ hc') l hl)
        simp only [encodeFormulaBin, List.foldr_cons, encodeBody, List.length_append,
          List.length_cons, List.length_nil] at h1 h2 ⊢
        omega
  have hF : (encodeFormulaBin F).length ≤ (encodeBody (cnfToFormula F)).length := hbody F hmax
  simp only [encodeFormula, List.length_append, unary_length]
  omega

/-- Tseitin CNF translation step on RPN token stream:
processes `(bodyTokens f).reverse` bottom-up with a variable stack and fresh-variable counter,
reserving `2 * i` for original variable `i` and `2 * nextVar + 1` for Tseitin gate variables. -/
def tseitinStep (st : List Nat × Nat × BinCNF) (tok : Nat) : List Nat × Nat × BinCNF :=
  let stk := st.1
  let nv := st.2.1
  let cls := st.2.2
  match tok with
  | 0 =>
      let t := 2 * nv + 1
      (t :: stk, nv + 1, cls ++ [[⟨t, false⟩]])
  | 1 =>
      match stk with
      | a :: tl =>
          let t := 2 * nv + 1
          (t :: tl, nv + 1, cls ++ [[⟨t, true⟩, ⟨a, true⟩], [⟨t, false⟩, ⟨a, false⟩]])
      | [] => ([], nv, cls)
  | 2 =>
      match stk with
      | a :: b :: tl =>
          let t := 2 * nv + 1
          (t :: tl, nv + 1, cls ++
            [ [⟨t, false⟩, ⟨a, true⟩],
              [⟨t, false⟩, ⟨b, true⟩],
              [⟨t, true⟩, ⟨a, false⟩, ⟨b, false⟩] ])
      | _ => ([], nv, cls)
  | i + 3 => ((2 * i) :: stk, nv, cls)

/-- Translate `f : Formula n` to an equisatisfiable 3-CNF `BinCNF`. -/
def formulaToBinCNF {n : Nat} (f : Formula n) : BinCNF :=
  let res := (bodyTokens f).reverse.foldl tseitinStep ([], 0, [])
  match res.1 with
  | r :: _ => res.2.2 ++ [[⟨r, true⟩]]
  | [] => [[⟨0, true⟩], [⟨0, false⟩]]

private theorem evalFormula_append (σ : Nat → Bool) (F₁ F₂ : BinCNF) :
    evalFormula σ (F₁ ++ F₂) = (evalFormula σ F₁ && evalFormula σ F₂) := by
  simp [evalFormula, List.all_append]

private theorem tseitin_body_sound {n : Nat} (f : Formula n) :
    ∀ (stk : List Nat) (nv : Nat) (cls : BinCNF),
      (∀ c ∈ cls, ∀ l ∈ c, l.var % 2 = 1 → (l.var - 1) / 2 < nv) →
      (∀ c ∈ cls, ∀ l ∈ c, l.var % 2 = 0 → l.var / 2 < n) →
      (∀ c ∈ cls, c.length ≤ 3) →
      let res := (bodyTokens f).reverse.foldl tseitinStep (stk, nv, cls)
      ∃ r, res.1 = r :: stk ∧ nv ≤ res.2.1 ∧
        res.2.1 ≤ nv + (bodyTokens f).length ∧
        res.2.2.length ≤ cls.length + 3 * (bodyTokens f).length ∧
        (r % 2 = 1 → (r - 1) / 2 < res.2.1) ∧
        (r % 2 = 0 → r / 2 < n) ∧
        (∀ c ∈ res.2.2, ∀ l ∈ c, l.var % 2 = 1 → (l.var - 1) / 2 < res.2.1) ∧
        (∀ c ∈ res.2.2, ∀ l ∈ c, l.var % 2 = 0 → l.var / 2 < n) ∧
        (∀ c ∈ res.2.2, c.length ≤ 3) ∧
        (∀ (env : Assignment n) (σ : Nat → Bool),
          (∀ i : Fin n, σ (2 * i.val) = env i) →
          evalFormula σ cls = true →
          (∃ σ', (∀ i : Fin n, σ' (2 * i.val) = env i) ∧
            (∀ k, k < nv → σ' (2 * k + 1) = σ (2 * k + 1)) ∧
            evalFormula σ' res.2.2 = true ∧
            σ' r = f.eval env)) ∧
        (∀ (env : Assignment n) (σ : Nat → Bool),
          (∀ i : Fin n, σ (2 * i.val) = env i) →
          evalFormula σ res.2.2 = true →
          evalFormula σ cls = true ∧ σ r = f.eval env) := by
  induction f with
  | falsum =>
      intro stk nv cls hodd_bd heven_bd hcl_len
      simp only [bodyTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil, tseitinStep,
        List.length_singleton, List.length_append]
      refine ⟨2 * nv + 1, rfl, Nat.le_succ nv, le_rfl, by omega,
        fun _ => by omega, fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc l hl hodd
        rcases List.mem_append.mp hc with hc | hc
        · exact Nat.lt_of_lt_of_le (hodd_bd c hc l hl hodd) (Nat.le_succ nv)
        · simp only [List.mem_singleton] at hc
          rw [hc, List.mem_singleton] at hl
          rw [hl] at hodd ⊢; dsimp only at hodd ⊢; omega
      · intro c hc l hl heven
        rcases List.mem_append.mp hc with hc | hc
        · exact heven_bd c hc l hl heven
        · simp only [List.mem_singleton] at hc
          rw [hc, List.mem_singleton] at hl
          rw [hl] at heven ⊢; dsimp only at heven ⊢; omega
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hcl_len c hc
        · simp only [List.mem_singleton] at hc; subst hc; simp [List.length_cons, List.length_nil]
      · intro env σ hσ hcls
        let σ' : Nat → Bool := fun v => if v = 2 * nv + 1 then false else σ v
        refine ⟨σ',
          (fun i => by
            have hne : 2 * i.val ≠ 2 * nv + 1 := by omega
            dsimp only [σ']
            simp only [hne, ↓reduceIte, hσ i]),
          (fun k hk => by
            have hne : 2 * k + 1 ≠ 2 * nv + 1 := by omega
            dsimp only [σ']
            simp only [hne, ↓reduceIte]),
          ?_, ?_⟩
        · rw [evalFormula_append, Bool.and_eq_true]
          refine ⟨?_, by simp [evalFormula, evalClause, evalLiteral, σ']⟩
          rw [← hcls]
          apply evalFormula_congr
          intro c hc l hl
          have hne : l.var ≠ 2 * nv + 1 := by
            intro heq
            have hodd : l.var % 2 = 1 := by omega
            have hlt := hodd_bd c hc l hl hodd
            omega
          simp [σ', hne]
        · simp [σ', Formula.eval]
      · intro env σ _ hres
        rw [evalFormula_append, Bool.and_eq_true] at hres
        refine ⟨hres.1, ?_⟩
        simpa [evalFormula, evalClause, evalLiteral, Formula.eval] using hres.2
  | var i =>
      intro stk nv cls hodd_bd heven_bd hcl_len
      simp only [bodyTokens, List.reverse_singleton, List.foldl_cons, List.foldl_nil, tseitinStep,
        List.length_singleton]
      refine ⟨2 * i.val, rfl, le_rfl, Nat.le_succ nv, by omega,
        fun h => by omega, fun _ => by simp, hodd_bd, heven_bd, hcl_len, ?_, ?_⟩
      · intro env σ hσ hcls
        exact ⟨σ, hσ, fun _ _ => rfl, hcls, hσ i⟩
      · intro env σ hσ hres
        exact ⟨hres, hσ i⟩
  | neg g ih =>
      intro stk nv cls hodd_bd heven_bd hcl_len
      simp only [bodyTokens, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.length_cons]
      obtain ⟨a, ha_stk, hnv1, hnv1_le, hlen1, ha_odd, ha_even, hodd1, heven1, hcl1, hf1, hb1⟩ :=
        ih stk nv cls hodd_bd heven_bd hcl_len
      set res1 := (bodyTokens g).reverse.foldl tseitinStep (stk, nv, cls)
      have hres1_eq : res1 = (a :: stk, res1.2.1, res1.2.2) := by
        rcases res1 with ⟨s1, nv1', cls1'⟩
        simp only at ha_stk
        rw [ha_stk]
      have hstep : tseitinStep res1 1 =
          ((2 * res1.2.1 + 1) :: stk, res1.2.1 + 1,
            res1.2.2 ++
              [[⟨2 * res1.2.1 + 1, true⟩, ⟨a, true⟩],
                [⟨2 * res1.2.1 + 1, false⟩, ⟨a, false⟩]]) := by
        rcases hres : res1 with ⟨s1, nv1', cls1'⟩
        have hs1 : s1 = a :: stk := by rw [← ha_stk, hres]
        subst hs1
        rfl
      rw [hstep]
      dsimp only
      let nv1 := res1.2.1
      let cls1 := res1.2.2
      refine ⟨2 * nv1 + 1, rfl, Nat.le_trans hnv1 (Nat.le_succ nv1), by omega,
        by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        fun _ => by omega, fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc l hl hodd
        rcases List.mem_append.mp hc with hc | hc
        · exact Nat.lt_of_lt_of_le (hodd1 c hc l hl hodd) (Nat.le_succ nv1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl
          · dsimp only at *; omega
          · exact Nat.lt_of_lt_of_le (ha_odd hodd) (Nat.le_succ nv1)
          · dsimp only at *; omega
          · exact Nat.lt_of_lt_of_le (ha_odd hodd) (Nat.le_succ nv1)
      · intro c hc l hl heven
        rcases List.mem_append.mp hc with hc | hc
        · exact heven1 c hc l hl heven
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl
          · dsimp only at *; omega
          · exact ha_even heven
          · dsimp only at *; omega
          · exact ha_even heven
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hcl1 c hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl <;> simp [List.length_cons, List.length_nil]
      · intro env σ hσ hcls
        obtain ⟨σ1, hσ1_i, hσ1_k, hcls1_eval, hσ1_a⟩ := hf1 env σ hσ hcls
        let t := 2 * nv1 + 1
        let σ' : Nat → Bool := fun v => if v = t then !(g.eval env) else σ1 v
        refine ⟨σ',
          (fun i => by
            have hne : 2 * i.val ≠ t := by omega
            simp [σ', hne, hσ1_i i]),
          (fun k hk => by
            have hlt : k < nv1 := Nat.lt_of_lt_of_le hk hnv1
            have hne : 2 * k + 1 ≠ t := by omega
            simp [σ', hne, hσ1_k k hk]),
          ?_, ?_⟩
        · rw [evalFormula_append, Bool.and_eq_true]
          have hne_a : a ≠ t := by
            intro heq
            have hodd_a : a % 2 = 1 := by omega
            have hlt := ha_odd hodd_a
            omega
          have hσ'_a : σ' a = g.eval env := by simp [σ', hne_a, hσ1_a]
          have hσ'_t : σ' (2 * res1.2.1 + 1) = !(g.eval env) := by simp [σ', t, nv1]
          refine ⟨?_, ?_⟩
          · rw [← hcls1_eval]
            apply evalFormula_congr
            intro c hc l hl
            have hne : l.var ≠ t := by
              intro heq
              have hodd_l : l.var % 2 = 1 := by omega
              have hlt := hodd1 c hc l hl hodd_l
              omega
            simp [σ', hne]
          · simp only [evalFormula, evalClause, evalLiteral, List.all_cons, List.all_nil,
              List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
              hσ'_t, hσ'_a]
            cases hg : g.eval env <;> simp [hg]
        · simp [σ', t, Formula.eval]
      · intro env σ hσ hres
        rw [evalFormula_append, Bool.and_eq_true] at hres
        obtain ⟨hres1, htail⟩ := hres
        obtain ⟨hcls_ok, hσ_a⟩ := hb1 env σ hσ hres1
        refine ⟨hcls_ok, ?_⟩
        simp only [evalFormula, evalClause, evalLiteral, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
          hσ_a, Formula.eval] at htail ⊢
        rcases htail with ⟨h1, h2⟩
        dsimp only [nv1] at h1 h2 ⊢
        cases h_t : σ (2 * res1.2.1 + 1) <;> cases hg : g.eval env <;>
          simp [h_t, hg] at h1 h2 ⊢
  | conj g₁ g₂ ih₁ ih₂ =>
      intro stk nv cls hodd_bd heven_bd hcl_len
      simp only [bodyTokens, List.reverse_cons, List.reverse_append, List.foldl_append,
        List.foldl_cons, List.foldl_nil, List.length_cons, List.length_append]
      obtain ⟨r₂, hr2_stk, hnv2, hnv2_le, hlen2, hr2_odd, hr2_even, hodd2, heven2, hcl2, hf2, hb2⟩ :=
        ih₂ stk nv cls hodd_bd heven_bd hcl_len
      set res2 := (bodyTokens g₂).reverse.foldl tseitinStep (stk, nv, cls)
      have hres2_eq : res2 = (r₂ :: stk, res2.2.1, res2.2.2) := by
        rcases res2 with ⟨s2, nv2', cls2'⟩
        simp only at hr2_stk
        rw [hr2_stk]
      obtain ⟨r₁, hr1_stk, hnv1, hnv1_le, hlen1, hr1_odd, hr1_even, hodd1, heven1, hcl1, hf1, hb1⟩ :=
        ih₁ (r₂ :: stk) res2.2.1 res2.2.2 hodd2 heven2 hcl2
      set res1 := (bodyTokens g₁).reverse.foldl tseitinStep (r₂ :: stk, res2.2.1, res2.2.2)
      have hres1_eq : res1 = (r₁ :: r₂ :: stk, res1.2.1, res1.2.2) := by
        rcases res1 with ⟨s1, nv1', cls1'⟩
        simp only at hr1_stk
        rw [hr1_stk]
      change ∃ r, (tseitinStep ((bodyTokens g₁).reverse.foldl tseitinStep res2) 2).1 = r :: stk ∧ _
      have hfold_eq : (bodyTokens g₁).reverse.foldl tseitinStep res2 =
          (r₁ :: r₂ :: stk, res1.2.1, res1.2.2) := by
        conv_lhs => rw [hres2_eq]
        exact hres1_eq
      rw [hfold_eq]
      dsimp only [tseitinStep]
      let nv1 := res1.2.1
      let cls1 := res1.2.2
      refine ⟨2 * nv1 + 1, rfl, Nat.le_trans hnv2 (Nat.le_trans hnv1 (Nat.le_succ nv1)),
        by omega, by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
        fun _ => by omega, fun h => by omega, ?_, ?_, ?_, ?_, ?_⟩
      · intro c hc l hl hodd
        rcases List.mem_append.mp hc with hc | hc
        · exact Nat.lt_of_lt_of_le (hodd1 c hc l hl hodd) (Nat.le_succ nv1)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl
          · dsimp only at *; omega
          · exact Nat.lt_of_lt_of_le (hr1_odd hodd) (Nat.le_succ nv1)
          · dsimp only at *; omega
          · exact Nat.lt_of_lt_of_le (hr2_odd hodd) (Nat.le_trans hnv1 (Nat.le_succ nv1))
          · dsimp only at *; omega
          · exact Nat.lt_of_lt_of_le (hr1_odd hodd) (Nat.le_succ nv1)
          · exact Nat.lt_of_lt_of_le (hr2_odd hodd) (Nat.le_trans hnv1 (Nat.le_succ nv1))
      · intro c hc l hl heven
        rcases List.mem_append.mp hc with hc | hc
        · exact heven1 c hc l hl heven
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;>
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hl <;>
            rcases hl with rfl | rfl | rfl
          · dsimp only at *; omega
          · exact hr1_even heven
          · dsimp only at *; omega
          · exact hr2_even heven
          · dsimp only at *; omega
          · exact hr1_even heven
          · exact hr2_even heven
      · intro c hc
        rcases List.mem_append.mp hc with hc | hc
        · exact hcl1 c hc
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl | rfl <;> simp [List.length_cons, List.length_nil]
      · intro env σ hσ hcls
        obtain ⟨σ2, hσ2_i, hσ2_k, hcls2_eval, hσ2_r2⟩ := hf2 env σ hσ hcls
        obtain ⟨σ1, hσ1_i, hσ1_k, hcls1_eval, hσ1_r1⟩ := hf1 env σ2 hσ2_i hcls2_eval
        let t := 2 * nv1 + 1
        let σ' : Nat → Bool := fun v => if v = t then g₁.eval env && g₂.eval env else σ1 v
        have hσ'_r2 : σ' r₂ = g₂.eval env := by
          have hne2 : r₂ ≠ t := by
            intro heq
            have hodd2' : r₂ % 2 = 1 := by omega
            have hlt := hr2_odd hodd2'
            omega
          by_cases hr2_odd' : r₂ % 2 = 1
          · have hlt := hr2_odd hr2_odd'
            have h_eq : r₂ = 2 * ((r₂ - 1) / 2) + 1 := by omega
            have hkeep := hσ1_k ((r₂ - 1) / 2) hlt
            rw [← h_eq] at hkeep
            simp [σ', hne2, hkeep, hσ2_r2]
          · have hlt := hr2_even (by omega)
            have h_eq : r₂ = 2 * (r₂ / 2) := by omega
            have h_mod : r₂ ≠ t := hne2
            have h_get : σ2 (2 * (r₂ / 2)) = g₂.eval env := by rw [← h_eq]; exact hσ2_r2
            rw [h_eq]
            have hne_even : 2 * (r₂ / 2) ≠ t := by rw [← h_eq]; exact h_mod
            have h_i1 : σ1 (2 * (⟨r₂ / 2, hlt⟩ : Fin n).val) = env ⟨r₂ / 2, hlt⟩ := hσ1_i ⟨r₂ / 2, hlt⟩
            have h_i2 : σ2 (2 * (⟨r₂ / 2, hlt⟩ : Fin n).val) = env ⟨r₂ / 2, hlt⟩ := hσ2_i ⟨r₂ / 2, hlt⟩
            dsimp at h_i1 h_i2
            simp [σ', hne_even, h_i1, ← h_get, h_i2]
        have hne_r1 : r₁ ≠ t := by
          intro heq
          have hodd1' : r₁ % 2 = 1 := by omega
          have hlt := hr1_odd hodd1'
          omega
        have hσ'_r1 : σ' r₁ = g₁.eval env := by simp [σ', hne_r1, hσ1_r1]
        have hσ'_t : σ' (2 * res1.2.1 + 1) = (g₁.eval env && g₂.eval env) := by simp [σ', t, nv1]
        refine ⟨σ',
          (fun i => by
            have hne : 2 * i.val ≠ t := by omega
            simp [σ', hne, hσ1_i i]),
          (fun k hk => by
            have hlt2 : k < res2.2.1 := Nat.lt_of_lt_of_le hk hnv2
            have hlt1 : k < nv1 := Nat.lt_of_lt_of_le hlt2 hnv1
            have hne : 2 * k + 1 ≠ t := by omega
            simp [σ', hne, hσ1_k k hlt2, hσ2_k k hk]),
          ?_, ?_⟩
        · rw [evalFormula_append, Bool.and_eq_true]
          refine ⟨?_, ?_⟩
          · rw [← hcls1_eval]
            apply evalFormula_congr
            intro c hc l hl
            have hne : l.var ≠ t := by
              intro heq
              have hodd_l : l.var % 2 = 1 := by omega
              have hlt := hodd1 c hc l hl hodd_l
              omega
            simp [σ', hne]
          · simp only [evalFormula, evalClause, evalLiteral, List.all_cons, List.all_nil,
              List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
              hσ'_t, hσ'_r1, hσ'_r2]
            cases hg1 : g₁.eval env <;> cases hg2 : g₂.eval env <;> simp [hg1, hg2]
        · simp [σ', t, Formula.eval]
      · intro env σ hσ hres
        rw [evalFormula_append, Bool.and_eq_true] at hres
        obtain ⟨hres1, htail⟩ := hres
        obtain ⟨hres2, hσ_r1⟩ := hb1 env σ hσ hres1
        obtain ⟨hcls_ok, hσ_r2⟩ := hb2 env σ hσ hres2
        refine ⟨hcls_ok, ?_⟩
        simp only [evalFormula, evalClause, evalLiteral, List.all_cons, List.all_nil,
          List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
          hσ_r1, hσ_r2, Formula.eval] at htail ⊢
        rcases htail with ⟨h1, h2, h3⟩
        dsimp only [nv1] at h1 h2 h3 ⊢
        cases h_t : σ (2 * res1.2.1 + 1) <;> cases hg1 : g₁.eval env <;> cases hg2 : g₂.eval env <;>
          simp [h_t, hg1, hg2] at h1 h2 h3 ⊢

/-- Equisatisfiability of the Tseitin translation `formulaToBinCNF`:
`FiniteSearch.Satisfiable f ↔ ∃ σ : Nat → Bool, evalFormula σ (formulaToBinCNF f) = true`. -/
theorem tseitin_equisatisfiable {n : Nat} (f : Formula n) :
    FiniteSearch.Satisfiable f ↔ ∃ σ : Nat → Bool, evalFormula σ (formulaToBinCNF f) = true := by
  obtain ⟨r, hr_stk, _, hnv_le, hlen_le, hodd_r, heven_r, hodd, heven, hcl, hf, hb⟩ :=
    tseitin_body_sound f [] 0 [] (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc => by cases hc)
  have hdef : formulaToBinCNF f = ((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++ [[⟨r, true⟩]] := by
    unfold formulaToBinCNF; dsimp only; rw [hr_stk]
  rw [hdef]
  constructor
  · rintro ⟨env, henv⟩
    let σ₀ : Nat → Bool := fun v =>
      if h : v % 2 = 0 ∧ v / 2 < n then env ⟨v / 2, h.2⟩ else false
    have hσ₀ : ∀ i : Fin n, σ₀ (2 * i.val) = env i := by
      intro i
      have h1 : (2 * i.val) % 2 = 0 := by omega
      have h2 : (2 * i.val) / 2 < n := by omega
      simp only [σ₀, h1, h2, and_self, ↓reduceDIte]
      congr 1; ext; dsimp; omega
    obtain ⟨σ', _, _, hcls_eval, hσ'_r⟩ := hf env σ₀ hσ₀ rfl
    refine ⟨σ', ?_⟩
    rw [evalFormula_append, Bool.and_eq_true]
    exact ⟨hcls_eval, by simp [evalFormula, evalClause, evalLiteral, hσ'_r, henv]⟩
  · rintro ⟨σ, hσ⟩
    rw [evalFormula_append, Bool.and_eq_true] at hσ
    let env : Assignment n := fun i => σ (2 * i.val)
    obtain ⟨_, hσ_r⟩ := hb env σ (fun _ => rfl) hσ.1
    have hr_t : σ r = true := by simpa [evalFormula, evalClause, evalLiteral] using hσ.2
    exact ⟨env, hσ_r.symm.trans hr_t⟩

private theorem bodyTokens_length_le_encodeBody {n : Nat} (f : Formula n) :
    (bodyTokens f).length ≤ (encodeBody f).length := by
  induction f with
  | falsum => simp [bodyTokens, encodeBody]
  | var i => simp [bodyTokens, encodeBody]
  | neg g ih => simp [bodyTokens, encodeBody]; omega
  | conj g₁ g₂ ih₁ ih₂ => simp [bodyTokens, encodeBody]; omega

/-- Polynomial (`O(|xs| log |xs|)`) bit-length bound for the Tseitin encoding `formulaToBinCNF f`. -/
theorem encodeFormulaBin_formulaToBinCNF_length_le {n : Nat} (f : Formula n) :
    (encodeFormulaBin (formulaToBinCNF f)).length ≤
      1 + (3 * (encodeFormula f).length + 1) *
        (2 + 3 * (2 * Nat.log2 (2 * (encodeFormula f).length + 4) + 5)) := by
  obtain ⟨r, hr_stk, _, hnv_le, hlen_le, hodd_r, heven_r, hodd, heven, hcl, _, _⟩ :=
    tseitin_body_sound f [] 0 [] (fun _ hc => by cases hc) (fun _ hc => by cases hc) (fun _ hc => by cases hc)
  have hdef : formulaToBinCNF f = ((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++ [[⟨r, true⟩]] := by
    unfold formulaToBinCNF; dsimp only; rw [hr_stk]
  rw [hdef]
  have htok_le : (bodyTokens f).length ≤ (encodeFormula f).length := by
    have := bodyTokens_length_le_encodeBody f
    simp only [encodeFormula, List.length_append]; omega
  have hn_le : n ≤ (encodeFormula f).length := by
    simp only [encodeFormula, List.length_append, unary_length]; omega
  have hk_bd : ∀ c ∈ ((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++ [[⟨r, true⟩]],
      c.length ≤ 3 := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hcl c hc
    · simp only [List.mem_singleton] at hc; rw [hc]; simp
  have hvar_bd : ∀ c ∈ ((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++ [[⟨r, true⟩]],
      ∀ l ∈ c, l.var ≤ 2 * (encodeFormula f).length + 2 := by
    intro c hc l hl
    rcases List.mem_append.mp hc with hc | hc
    · rcases Nat.mod_two_eq_zero_or_one l.var with h0 | h1
      · have := heven c hc l hl h0; omega
      · have := hodd c hc l hl h1; omega
    · simp only [List.mem_singleton] at hc; rw [hc, List.mem_singleton] at hl; rw [hl]
      dsimp only
      rcases Nat.mod_two_eq_zero_or_one r with h0 | h1
      · have := heven_r h0; omega
      · have := hodd_r h1; omega
  have hksat := encodeFormulaBin_kSAT_length_le
    (((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++ [([⟨r, true⟩] : BinClause)])
    3 (2 * (encodeFormula f).length + 2) hk_bd hvar_bd
  have h4 : (2 * (encodeFormula f).length + 2) + 2 = 2 * (encodeFormula f).length + 4 := by omega
  rw [h4] at hksat
  have hlen_tot : (((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++
      [([⟨r, true⟩] : BinClause)]).length ≤
      3 * (encodeFormula f).length + 1 := by
    simp only [List.length_nil, Nat.zero_add] at hlen_le
    simp only [List.length_append, List.length_singleton]
    omega
  have hmul := Nat.mul_le_mul_right (2 + 3 * (2 * Nat.log2 (2 * (encodeFormula f).length + 4) + 5)) hlen_tot
  clear * - hksat hmul
  have hadd : 1 + (((bodyTokens f).reverse.foldl tseitinStep ([], 0, [])).2.2 ++
      [([⟨r, true⟩] : BinClause)]).length *
      (2 + 3 * (2 * Nat.log2 (2 * (encodeFormula f).length + 4) + 5)) ≤
      1 + (3 * (encodeFormula f).length + 1) *
        (2 + 3 * (2 * Nat.log2 (2 * (encodeFormula f).length + 4) + 5)) :=
    Nat.add_le_add_left hmul 1
  exact Nat.le_trans hksat hadd

/-! ## Section 3: Bidirectional Polynomial-Time Clocked `BinaryMachine` Reductions -/

/-! ### Section 3A: Tape-Field Combinators, Packed State Registers, & Binary-CNF DFA -/

/-- Left-install helper for `Block.seq`. -/
theorem sl {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))

/-- Install-splitting helper for `Block.seq2`. -/
theorem s2p {m : Nat} {B : Block 2} {C₀ C₁ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B.seq2 C₀ C₁) p base exits) :
    Installed B p base (exits2 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits :=
  h.seq2_parts (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

/-- Install-splitting helper for `seq3`. -/
theorem s3p {m : Nat} {B : Block 3} {C₀ C₁ C₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (seq3 B C₀ C₁ C₂) p base exits) :
    Installed B p base
      (exits3 (entry C₀ (base + B.len) exits) (entry C₁ (base + B.len + C₀.len) exits)
        (entry C₂ (base + B.len + C₀.len + C₁.len) exits)) ∧
    Installed C₀ p (base + B.len) exits ∧ Installed C₁ p (base + B.len + C₀.len) exits ∧
    Installed C₂ p (base + B.len + C₀.len + C₁.len) exits :=
  seq3_parts h (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m)) (Or.inl (Nat.succ_pos m))

/-- Additivity of `fieldsCost` over list concatenation. -/
theorem fc_app (a b : List Word) : fieldsCost (a ++ b) = fieldsCost a + fieldsCost b := by
  induction a with
  | nil => simp [fieldsCost]
  | cons _ _ ih => simp [fieldsCost, ih, Nat.add_assoc]

private theorem dropFirstField_len_pos : 0 < dropFirstField.len := by
  simp [dropFirstField, shiftAcrossBlank]

private theorem streamTransduceWord_len_pos {K : Nat} (stepFn : Fin K → Bool → Fin K × Word)
    (k_mid : Nat) : 0 < (streamTransduceWord stepFn k_mid).len := by
  simp [streamTransduceWord]

/-- Binary-doubled self-delimiting field packer (`[true, b]` per bit, `[false]` terminator). -/
def encField (w : Word) : Word :=
  w.flatMap (fun b => [true, b]) ++ [false]

/-- Pack a list of words into one self-delimiting word (`encField` concatenated). -/
def packFields (fs : List Word) : Word :=
  fs.flatMap encField

/-- Exact length of the bit-doubled stream `w.flatMap (fun b => [true, b])`. -/
@[simp] theorem flatMap_pair_length (w : Word) :
    (w.flatMap (fun b => [true, b])).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]; omega

/-- Exact encoded bit-length of a single delimited field `encField w`. -/
@[simp] theorem encField_length (w : Word) : (encField w).length = 2 * w.length + 1 := by
  simp only [encField, List.length_append, flatMap_pair_length, List.length_singleton]

/-- Upper bound on the bit-length of `packFields fs` in terms of `fieldsCost fs`. -/
@[simp] theorem packFields_length (fs : List Word) :
    (packFields fs).length ≤ 2 * fieldsCost fs + 1 := by
  induction fs with
  | nil => simp [packFields, fieldsCost]
  | cons w ws ih =>
      simp only [packFields, List.flatMap_cons, List.length_append, encField_length, fieldsCost] at ih ⊢
      omega

/-- DFA step popping the head bit of a word: exit `0` empty, `1` head `false`, `2` head `true`. -/
private def popHeadStep (s : Fin 3) (b : Bool) : Fin 3 × Word :=
  if s.val = 0 then (if b then 2 else 1, [])
  else (s, [b])

private theorem foldl_popHeadStep_nz (xs acc : Word) (s : Fin 3) (hs : s.val ≠ 0) :
    xs.foldl (streamFoldStep popHeadStep) (s, acc) = (s, acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
      simp only [List.foldl_cons, streamFoldStep, popHeadStep, hs, ↓reduceIte]
      rw [ih (acc ++ [b])]
      simp [List.append_assoc]

private theorem foldl_popHeadStep (src acc : Word) :
    src.foldl (streamFoldStep popHeadStep) (0, acc) =
      match src with
      | [] => (0, acc)
      | false :: tl => (1, acc ++ tl)
      | true :: tl => (2, acc ++ tl) := by
  cases src with
  | nil => rfl
  | cons b tl =>
      cases b
      · simpa [streamFoldStep, popHeadStep] using foldl_popHeadStep_nz tl acc 1 (by decide)
      · simpa [streamFoldStep, popHeadStep] using foldl_popHeadStep_nz tl acc 2 (by decide)

/-- Copy `w.tail` into the trailing accumulator while branching 3 ways on `w.head?`. -/
def popHeadBranchBlock (k_pre k_mid : Nat) : Block 3 :=
  acrossFields3_irred k_pre (streamTransduceWord popHeadStep k_mid)

/-- Strictly positive code length of `popHeadBranchBlock`. -/
theorem popHeadBranchBlock_len_pos (k_pre k_mid : Nat) :
    0 < (popHeadBranchBlock k_pre k_mid).len := by
  simp [popHeadBranchBlock, acrossFields3_irred_len_pos]

/-- Execution specification for `popHeadBranchBlock` with arbitrary left-stack prefix `L`. -/
theorem popHeadBranchBlock_exec {p : Program} (pre mid : List Word) (src acc : Word)
    {base : Nat} {exits : Fin 3 → Nat}
    (h : Installed (popHeadBranchBlock pre.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let S := fieldsCost pre + fieldsCost mid + src.length + acc.length + 10
    let ei : Fin 3 := match src with | [] => 0 | false :: _ => 1 | true :: _ => 2
    ∃ t M', t ≤ 2 * fieldsCost pre + 20 * S ^ 2 ∧
      Executes (step p)
        (base, L, none, encodeFields (pre ++ src :: mid ++ [acc]) ++ blanks M)
        t (exits ei, L, none, encodeFields (pre ++ src :: mid ++ [acc ++ src.tail]) ++ blanks M') := by
  dsimp only
  set S := fieldsCost pre + fieldsCost mid + src.length + acc.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  set ei : Fin 3 := match src with | [] => 0 | false :: _ => 1 | true :: _ => 2
  unfold popHeadBranchBlock at h
  obtain ⟨t, R', ht, ⟨M', rfl⟩, hex⟩ := acrossFields3_irred_exec_P pre h
    (L := L) (R := encodeFields (src :: mid ++ [acc]) ++ blanks M)
    (P := fun R' => ∃ M', R' = encodeFields (src :: mid ++ [acc ++ src.tail]) ++ blanks M')
    (Bnd := 16 * S ^ 2) (ei := ei)
    (fun {bB eB} hi => by
      have hmB : ∀ (s : Fin 3) (b : Bool), (popHeadStep s b).2.length ≤ 1 := by
        intro s b; unfold popHeadStep; split_ifs <;> simp
      obtain ⟨ts, Ms, hts, hexs⟩ :=
        streamTransduceWord_exec (by decide : 0 < 3) popHeadStep mid hmB hi src acc _ M
      have hfold := foldl_popHeadStep src acc
      have hstate : (src.foldl (streamFoldStep popHeadStep) (⟨0, by decide⟩, acc)).1 = ei := by
        change (src.foldl (streamFoldStep popHeadStep) (0, acc)).1 = ei
        rw [hfold]
        cases src with
        | nil => rfl
        | cons b _ => cases b <;> rfl
      have hword : (src.foldl (streamFoldStep popHeadStep) (⟨0, by decide⟩, acc)).2 = acc ++ src.tail := by
        change (src.foldl (streamFoldStep popHeadStep) (0, acc)).2 = _
        rw [hfold]
        cases src with
        | nil => simp
        | cons b _ => cases b <;> rfl
      rw [hstate, hword] at hexs
      have hts_b : ts ≤ 16 * S ^ 2 := by
        change ts ≤ (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
            2 * (acc.length + src.length * 2) + 6 + 16) at hts
        have hmul : (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
            2 * (acc.length + src.length * 2) + 6 + 16) ≤ S * (10 * S) := by
          refine Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul
        omega
      have hexs' : Executes (step p) (bB, leftStack pre L, none, encodeFields (src :: mid ++ [acc]) ++ blanks M)
          ts (eB ei, leftStack pre L, none, encodeFields (src :: mid ++ [acc ++ src.tail]) ++ blanks Ms) := by
        simp only [List.append_assoc, List.cons_append] at hexs ⊢
        exact hexs
      exact ⟨ts, _, hts_b, ⟨Ms, rfl⟩, hexs'⟩)
  refine ⟨t, M', ?_, ?_⟩
  · have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
    omega
  · simpa [encodeFields_append, List.append_assoc] using hex

attribute [irreducible] popHeadBranchBlock

/-- DFA step extracting the first `natBinPrefix v` prefix (`false` ends pair at `s = 0`). -/
def firstNatBinStep (s : Fin 3) (b : Bool) : Fin 3 × Word :=
  if s.val = 0 then (if b then (2, [true]) else (1, [false]))
  else if s.val = 2 then (0, [b])
  else (1, [])

private theorem firstNatBinStep_done (xs acc : Word) :
    xs.foldl (streamFoldStep firstNatBinStep) (1, acc) = (1, acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons b _ ih =>
      have h1 : firstNatBinStep 1 b = (1, []) := rfl
      simp only [List.foldl_cons, streamFoldStep, h1, List.append_nil]
      exact ih acc

/-- Correctness of `firstNatBinStep` on `natBinPrefix v ++ rest`. -/
theorem foldl_firstNatBinStep (v : Nat) (rest acc : Word) :
    (natBinPrefix v ++ rest).foldl (streamFoldStep firstNatBinStep) (0, acc) =
      (1, acc ++ natBinPrefix v) := by
  have hbits : ∀ (bs acc' : Word),
      (bs.flatMap (fun b => [true, b])).foldl (streamFoldStep firstNatBinStep) (0, acc') =
        (0, acc' ++ bs.flatMap (fun b => [true, b])) := by
    intro bs
    induction bs with
    | nil => intro acc'; simp
    | cons b bs ih =>
        intro acc'
        have h0 : firstNatBinStep 0 true = (2, [true]) := rfl
        have h2 : firstNatBinStep 2 b = (0, [b]) := rfl
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          streamFoldStep, h0, h2, List.append_assoc]
        simpa [List.append_assoc] using ih (acc' ++ [true, b])
  have h0f : firstNatBinStep 0 false = (1, [false]) := rfl
  simp only [natBinPrefix, List.append_assoc, List.singleton_append, List.foldl_append,
    List.foldl_cons, hbits, streamFoldStep, h0f]
  simpa [List.append_assoc] using
    firstNatBinStep_done rest (acc ++ (natToBits v).flatMap (fun b => [true, b]) ++ [false])

/-- DFA step extracting the suffix strictly after the first `natBinPrefix v`. -/
def restNatBinStep (s : Fin 3) (b : Bool) : Fin 3 × Word :=
  if s.val = 0 then (if b then (2, []) else (1, []))
  else if s.val = 2 then (0, [])
  else (1, [b])

private theorem restNatBinStep_done (xs acc : Word) :
    xs.foldl (streamFoldStep restNatBinStep) (1, acc) = (1, acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
      have h1 : restNatBinStep 1 b = (1, [b]) := rfl
      simp only [List.foldl_cons, streamFoldStep, h1]
      simpa [List.append_assoc] using ih (acc ++ [b])

/-- Correctness of `restNatBinStep` on `natBinPrefix v ++ rest`. -/
theorem foldl_restNatBinStep (v : Nat) (rest acc : Word) :
    (natBinPrefix v ++ rest).foldl (streamFoldStep restNatBinStep) (0, acc) =
      (1, acc ++ rest) := by
  have hbits : ∀ (bs acc' : Word),
      (bs.flatMap (fun b => [true, b])).foldl (streamFoldStep restNatBinStep) (0, acc') =
        (0, acc') := by
    intro bs
    induction bs with
    | nil => intro acc'; simp
    | cons b bs ih =>
        intro acc'
        have h0 : restNatBinStep 0 true = (2, []) := rfl
        have h2 : restNatBinStep 2 b = (0, []) := rfl
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          streamFoldStep, h0, h2, List.append_nil]
        exact ih acc'
  have h0f : restNatBinStep 0 false = (1, []) := rfl
  simp only [natBinPrefix, List.append_assoc, List.singleton_append, List.foldl_append,
    List.foldl_cons, hbits, streamFoldStep, h0f, List.append_nil]
  exact restNatBinStep_done rest acc

/-- Correctness of `restNatBinStep` on `encField w ++ rest`. -/
theorem foldl_restNatBinStep_word (w rest acc : Word) :
    (encField w ++ rest).foldl (streamFoldStep restNatBinStep) (0, acc) = (1, acc ++ rest) := by
  have hbits : ∀ (bs acc' : Word),
      (bs.flatMap (fun b => [true, b])).foldl (streamFoldStep restNatBinStep) (0, acc') = (0, acc') := by
    intro bs; induction bs with
    | nil => intro acc'; simp
    | cons b bs ih =>
        intro acc'
        have h0 : restNatBinStep 0 true = (2, []) := rfl
        have h2 : restNatBinStep 2 b = (0, []) := rfl
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          streamFoldStep, h0, h2, List.append_nil]; exact ih acc'
  have h0f : restNatBinStep 0 false = (1, []) := rfl
  simp only [encField, List.append_assoc, List.singleton_append, List.foldl_append,
    List.foldl_cons, hbits, streamFoldStep, h0f, List.append_nil]
  exact restNatBinStep_done rest acc

/-- DFA step decoding the first word `w` from `encField w ++ rest`. -/
def firstEncStep (s : Fin 3) (b : Bool) : Fin 3 × Word :=
  if s.val = 0 then (if b then (2, []) else (1, []))
  else if s.val = 2 then (0, [b])
  else (1, [])

/-- Correctness of `firstEncStep` on `encField w ++ rest`. -/
theorem foldl_firstEncStep (w rest acc : Word) :
    (encField w ++ rest).foldl (streamFoldStep firstEncStep) (0, acc) = (1, acc ++ w) := by
  have hdone : ∀ (xs a : Word), xs.foldl (streamFoldStep firstEncStep) (1, a) = (1, a) := by
    intro xs; induction xs with
    | nil => intro a; rfl
    | cons b _ ih =>
        intro a; have h1 : firstEncStep 1 b = (1, []) := rfl
        simp only [List.foldl_cons, streamFoldStep, h1, List.append_nil]; exact ih a
  have hbits : ∀ (bs acc' : Word),
      (bs.flatMap (fun b => [true, b])).foldl (streamFoldStep firstEncStep) (0, acc') = (0, acc' ++ bs) := by
    intro bs; induction bs with
    | nil => intro acc'; simp
    | cons b bs ih =>
        intro acc'
        have h0 : firstEncStep 0 true = (2, []) := rfl
        have h2 : firstEncStep 2 b = (0, [b]) := rfl
        simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
          streamFoldStep, h0, h2, List.append_nil]
        simpa [List.append_assoc] using ih (acc' ++ [b])
  have h0f : firstEncStep 0 false = (1, []) := rfl
  simp only [encField, List.append_assoc, List.singleton_append, List.foldl_append,
    List.foldl_cons, hbits, streamFoldStep, h0f, List.append_nil]
  exact hdone rest (acc ++ w)

/-- DFA step incrementing a little-endian `Word` by `1` (`s = 0` carry `1`, `s = 1` carry `0`). -/
private def binIncStep (s : Fin 2) (b : Bool) : Fin 2 × Word :=
  if s.val = 0 then
    if b then (0, [false]) else (1, [true])
  else (1, [b])

private theorem foldl_binIncStep_carry0 (xs acc : Word) :
    xs.foldl (streamFoldStep binIncStep) (1, acc) = (1, acc ++ xs) := by
  induction xs generalizing acc with
  | nil => simp
  | cons b xs ih =>
      simp only [List.foldl_cons, streamFoldStep, binIncStep]
      simpa [List.append_assoc] using ih (acc ++ [b])

private theorem foldl_binIncStep_eq (n : Nat) :
    ∀ (bs acc : Word), bs = natToBits n →
      let r := bs.foldl (streamFoldStep binIncStep) (0, acc)
      r.2 ++ (if r.1.val = 0 then [true] else []) = acc ++ natToBits (n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro bs acc hbs
      cases n with
      | zero =>
          simp only [natToBits_zero] at hbs
          subst hbs
          simp [natToBits_pos]
      | succ m =>
          have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
          rw [natToBits_pos hne] at hbs
          subst hbs
          by_cases hmod : (m + 1) % 2 = 0
          · have hdec : ((m + 1) % 2 == 1) = false := by simp; omega
            rw [hdec]
            have h0f : binIncStep 0 false = (1, [true]) := rfl
            simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons, streamFoldStep, h0f]
            rw [foldl_binIncStep_carry0]
            have hnext : m + 2 ≠ 0 := by omega
            have hmod2 : ((m + 2) % 2 == 1) = true := by simp; omega
            have hdiv : (m + 2) / 2 = (m + 1) / 2 := by omega
            rw [natToBits_pos hnext, hmod2, hdiv]
            simp [List.append_assoc]
          · have hdec : ((m + 1) % 2 == 1) = true := by simp; omega
            rw [hdec]
            have h0t : binIncStep 0 true = (0, [false]) := rfl
            simp only [↓reduceIte, List.foldl_cons, streamFoldStep, h0t]
            have hdiv_lt : (m + 1) / 2 < m + 1 := by omega
            have hrec := ih ((m + 1) / 2) hdiv_lt (natToBits ((m + 1) / 2)) (acc ++ [false]) rfl
            have hnext : m + 2 ≠ 0 := by omega
            have hmod2 : ((m + 2) % 2 == 1) = false := by simp; omega
            have hdiv : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
            rw [natToBits_pos hnext, hmod2, hdiv]
            dsimp only at hrec ⊢
            rw [hrec]
            simp [List.append_assoc]

/-- Append `natToBits (n + 1)` to the trailing accumulator from `natToBits n`. -/
def incBinAppendBlock (k_pre k_mid : Nat) : Block 1 :=
  (acrossFields2_irred k_pre (streamTransduceWord binIncStep k_mid)).seq2
    (appendConstIrred (k_pre + 1 + k_mid) [true]) (passJump 0)

/-- Strictly positive code length of `incBinAppendBlock`. -/
theorem incBinAppendBlock_len_pos (k_pre k_mid : Nat) :
    0 < (incBinAppendBlock k_pre k_mid).len := by
  simp [incBinAppendBlock, acrossFields2_irred_len_pos]

/-- Execution specification for `incBinAppendBlock` with arbitrary left-stack prefix `L`. -/
theorem incBinAppendBlock_exec {p : Program} (pre mid : List Word) (n : Nat) (acc : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (incBinAppendBlock pre.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let src := natToBits n
    let S := fieldsCost pre + fieldsCost mid + src.length + acc.length + 10
    ∃ t M', t ≤ 2 * fieldsCost pre + 30 * S ^ 2 ∧
      Executes (step p)
        (base, L, none, encodeFields (pre ++ src :: mid ++ [acc]) ++ blanks M)
        t (exits 0, L, none, encodeFields (pre ++ src :: mid ++ [acc ++ natToBits (n + 1)]) ++ blanks M') := by
  dsimp only
  set src := natToBits n
  set S := fieldsCost pre + fieldsCost mid + src.length + acc.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold incBinAppendBlock at h
  obtain ⟨iAc, iC0, iC1⟩ := s2p h
  set r := src.foldl (streamFoldStep binIncStep) (⟨0, by decide⟩, acc)
  have heq := foldl_binIncStep_eq n src acc rfl
  dsimp only at heq
  obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields2_irred_exec pre iAc
    (L := L) (R := encodeFields (src :: mid ++ [acc]) ++ blanks M)
    (P := fun R1 => ∃ M1, R1 = encodeFields (src :: mid ++ [r.2]) ++ blanks M1)
    (Bnd := 16 * S ^ 2) (ei := r.1)
    (fun {bB eB} hi => by
      have hmB : ∀ (s : Fin 2) (b : Bool), (binIncStep s b).2.length ≤ 1 := by
        intro s b; unfold binIncStep; split_ifs <;> simp
      obtain ⟨ts, Ms, hts, hexs⟩ :=
        streamTransduceWord_exec (by decide : 0 < 2) binIncStep mid hmB hi src acc _ M
      have hts_b : ts ≤ 16 * S ^ 2 := by
        change ts ≤ (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
            2 * (acc.length + src.length * 2) + 6 + 16) at hts
        have hmul : (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
            2 * (acc.length + src.length * 2) + 6 + 16) ≤ S * (10 * S) := by
          refine Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul
        omega
      have hexs' : Executes (step p) (bB, leftStack pre L, none, encodeFields (src :: mid ++ [acc]) ++ blanks M)
          ts (eB r.1, leftStack pre L, none, encodeFields (src :: mid ++ [r.2]) ++ blanks Ms) := by
        simp only [List.append_assoc, List.cons_append] at hexs ⊢
        exact hexs
      exact ⟨ts, _, hts_b, ⟨Ms, rfl⟩, hexs'⟩)
  have he1_in : encodeFields pre ++ (encodeFields (src :: mid ++ [acc]) ++ blanks M) =
      encodeFields (pre ++ src :: mid ++ [acc]) ++ blanks M := by
    simp [encodeFields_append, List.append_assoc]
  have he1_out : encodeFields pre ++ (encodeFields (src :: mid ++ [r.2]) ++ blanks M1) =
      encodeFields (pre ++ src :: (mid ++ [r.2])) ++ blanks M1 := by
    simp [encodeFields_append, List.append_assoc]
  rw [he1_in, he1_out] at e1
  have heq_r : r.2 ++ (if r.1.val = 0 then [true] else []) = acc ++ natToBits (n + 1) := heq
  rcases hst : r.1 with ⟨k_st, hlt⟩
  rw [hst] at e1
  rcases k_st with _ | k_st
  · have hz : (⟨0, hlt⟩ : Fin 2) = 0 := rfl
    rw [hz, exits2_zero, entry_of_pos (appendConstIrred_len_pos _ _)] at e1
    have hlen_pm : (pre ++ src :: mid).length = pre.length + 1 + mid.length := by simp; omega
    have iC0' : Installed (appendConstIrred (pre ++ src :: mid).length [true]) p _ _ := hlen_pm ▸ iC0
    obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec (pre ++ src :: mid) r.2 [true] rfl iC0' L M1
    have heq' : r.2 ++ [true] = acc ++ natToBits (n + 1) := by simpa [hst] using heq_r
    have hpm1 : pre ++ src :: mid ++ [r.2] = pre ++ src :: (mid ++ [r.2]) := by
      simp only [List.append_assoc, List.cons_append]
    have hpm2 : pre ++ src :: mid ++ [r.2 ++ [true]] = pre ++ src :: mid ++ [acc ++ natToBits (n + 1)] := by
      simp only [heq']
    rw [hpm1] at e2
    rw [hpm2] at e2
    have hm_pre : fieldsCost (pre ++ src :: mid) = fieldsCost pre + (src.length + 2) + fieldsCost mid := by
      rw [fc_app]; simp [fieldsCost, Nat.add_assoc]
    have hr_len : r.2.length ≤ acc.length + src.length := by
      have hst_len : ∀ (xs : Word) (s : Fin 2) (acc' : Word),
          (xs.foldl (streamFoldStep binIncStep) (s, acc')).2.length ≤ acc'.length + xs.length := by
        intro xs
        induction xs with
        | nil => intro s acc'; simp
        | cons b xs ih =>
            intro s acc'
            simp only [List.foldl_cons, streamFoldStep]
            have hstep : (binIncStep s b).2.length ≤ 1 := by unfold binIncStep; split_ifs <;> simp
            have ih' := ih (binIncStep s b).1 (acc' ++ (binIncStep s b).2)
            simp only [List.length_append, List.length_cons] at ih' ⊢
            omega
      exact hst_len src ⟨0, by decide⟩ acc
    have ht2_b : t2 ≤ 10 * S := by
      rw [hm_pre] at ht2
      simp only [List.length_singleton] at ht2
      dsimp only [S] at ht2 ⊢; omega
    refine ⟨t1 + t2, M2, ?_, execComp e1 e2⟩
    have := Nat.le_trans ht2_b (Nat.mul_le_mul_left 10 hS_sq); omega
  · have hk0 : k_st = 0 := by omega
    subst hk0
    have ho : (⟨1, hlt⟩ : Fin 2) = 1 := rfl
    rw [ho, exits2_one, entry_of_pos (passJump_len_pos 0)] at e1
    have heq' : r.2 = acc ++ natToBits (n + 1) := by simpa [hst] using heq_r
    have h1 : encodeFields (pre ++ src :: (mid ++ [r.2])) ++ blanks M1 =
        encodeFields (pre ++ src :: mid ++ [acc ++ natToBits (n + 1)]) ++ blanks M1 := by
      simp only [heq', List.append_assoc, List.cons_append]
    rw [h1] at e1
    have e2 := passJump_exec iC1
      (L, none, encodeFields (pre ++ src :: mid ++ [acc ++ natToBits (n + 1)]) ++ blanks M1)
    refine ⟨t1 + 1, M1, ?_, execComp e1 e2⟩
    have := Nat.le_trans (show 1 ≤ S by omega) hS_sq; omega

attribute [irreducible] incBinAppendBlock

/-- Regular DFA checking `(decodeFormulaBin xs).isSome` (`0` = formula start, `6` = accept, `7` = dead). -/
private def wfBinDfa (s : Fin 8) (b : Bool) : Fin 8 :=
  match s.val with
  | 0 => if b then 1 else 6
  | 1 => if b then 2 else 0
  | 2 => 3
  | 3 => if b then 4 else 1
  | 4 => if b then 3 else 5
  | 5 => if b then 4 else 7
  | _ => 7

private theorem wfBinDfa_dead (xs : Word) (s : Fin 8) (hs : s.val = 6 ∨ s.val = 7) :
    xs.foldl wfBinDfa s = 7 ∨ (xs = [] ∧ s = 6) := by
  induction xs generalizing s with
  | nil =>
      rcases hs with h6 | h7
      · exact Or.inr ⟨rfl, Fin.ext h6⟩
      · exact Or.inl (Fin.ext h7)
  | cons b xs ih =>
      have h7 : (wfBinDfa s b).val = 7 := by
        rcases hs with h6 | h7
        · have hs6 : s = 6 := Fin.ext h6
          rw [hs6]; rfl
        · have hs7 : s = 7 := Fin.ext h7
          rw [hs7]; rfl
      rcases ih (wfBinDfa s b) (Or.inr h7) with h | ⟨_, h6'⟩
      · exact Or.inl h
      · have hne76 : (7 : Nat) ≠ 6 := by decide
        exact absurd (h7.symm.trans (congrArg Fin.val h6')) hne76

private theorem wfBinDfa_natToBits (bs : Word) (hcan : isCanonicalBits bs = true) :
    (bs.flatMap (fun b => [true, b]) ++ [false]).foldl wfBinDfa 3 = 1 := by
  have haux : ∀ (u : Word) (s : Fin 8),
      (s = 3 ∨ s = 5) → (u = [] → s = 3) → isCanonicalBits u = true →
      (u.flatMap (fun b => [true, b]) ++ [false]).foldl wfBinDfa s = 1 := by
    intro u
    induction u with
    | nil =>
        intro s _ h3 _
        rw [h3 rfl]; rfl
    | cons b u ih =>
        intro s hs _ hcan_u
        have hstep4 : wfBinDfa s true = 4 := by rcases hs with rfl | rfl <;> rfl
        simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
          List.foldl_cons, hstep4]
        cases u with
        | nil =>
            have hb : b = true := by
              cases b with | false => simp [isCanonicalBits] at hcan_u | true => rfl
            subst hb; rfl
        | cons b' u' =>
            have hcan' : isCanonicalBits (b' :: u') = true := by
              simpa [isCanonicalBits] using hcan_u
            cases b
            · exact ih 5 (Or.inr rfl) (fun h => by cases h) hcan'
            · exact ih 3 (Or.inl rfl) (fun h => by cases h) hcan'
  exact haux bs 3 (Or.inl rfl) (fun _ => rfl) hcan

private theorem wfBinDfa_encodeFormulaBin (F : BinCNF) (rest : Word) :
    (encodeFormulaBin F ++ rest).foldl wfBinDfa 0 = rest.foldl wfBinDfa 6 := by
  have hclause : ∀ (c : BinClause) (rest' : Word),
      (encodeClauseBin c ++ rest').foldl wfBinDfa 1 = rest'.foldl wfBinDfa 0 := by
    intro c
    induction c with
    | nil => intro rest'; rfl
    | cons l ls ih =>
        intro rest'
        simp only [encodeClauseBin, encodeLiteralBin, List.cons_append, List.append_assoc,
          List.foldl_cons]
        have h2 : wfBinDfa 1 true = 2 := rfl
        have h3 : wfBinDfa 2 l.pos = 3 := rfl
        rw [h2, h3]
        have hgr : (natToBits l.var).flatMap (fun b => [true, b]) ++ false :: (encodeClauseBin ls ++ rest') =
            ((natToBits l.var).flatMap (fun b => [true, b]) ++ [false]) ++ (encodeClauseBin ls ++ rest') := by
          simp [List.append_assoc]
        simp only [natBinPrefix, List.append_assoc, List.singleton_append]
        rw [hgr, List.foldl_append, wfBinDfa_natToBits (natToBits l.var) (isCanonicalBits_natToBits l.var)]
        exact ih rest'
  induction F generalizing rest with
  | nil => rfl
  | cons c cs ih =>
      simp only [encodeFormulaBin, List.cons_append, List.append_assoc, List.foldl_cons]
      have h1 : wfBinDfa 0 true = 1 := rfl
      rw [h1, hclause c]
      exact ih rest

private theorem isCanonicalBits_cons_true (xs : Word) :
    isCanonicalBits (xs ++ [true]) = true := by
  induction xs with
  | nil => simp [isCanonicalBits]
  | cons b xs ih =>
      cases xs with
      | nil => simp [isCanonicalBits]
      | cons b' xs' => simpa [isCanonicalBits] using ih

private theorem wfBinDfa_natBin_sound (k : Nat) :
    ∀ (xs : Word), xs.length ≤ k →
      ((xs.foldl wfBinDfa 3 = 6 →
          ∃ v rest, xs = natBinPrefix v ++ rest ∧ rest.foldl wfBinDfa 1 = 6) ∧
       (xs.foldl wfBinDfa 5 = 6 →
          ∃ suf rest, suf ≠ [] ∧ isCanonicalBits suf = true ∧
            xs = suf.flatMap (fun b => [true, b]) ++ false :: rest ∧ rest.foldl wfBinDfa 1 = 6)) := by
  induction k with
  | zero =>
      intro xs hlen
      have hx : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hx
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | succ k ihk =>
      intro xs hlen
      match xs with
      | [] => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      | false :: tl =>
          refine ⟨fun h => ⟨0, tl, by simp [natBinPrefix], h⟩, fun h => ?_⟩
          have h7 : wfBinDfa 5 false = 7 := rfl
          rw [List.foldl_cons, h7] at h
          rcases wfBinDfa_dead tl 7 (Or.inr rfl) with h7' | ⟨_, h6⟩
          · rw [h7'] at h; cases h
          · cases h6
      | [true] => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      | true :: b :: tl =>
          have ih := ihk tl (by simp at hlen; omega)
          cases b
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨suf, rest, hne_s, hcan, htl, hr⟩ := ih.2 h
              refine ⟨bitsToNat (false :: suf), rest, ?_, hr⟩
              have hcan' : isCanonicalBits (false :: suf) = true := by
                cases suf with
                | nil => exact absurd rfl hne_s
                | cons _ _ => simpa [isCanonicalBits] using hcan
              rw [natBinPrefix, natToBits_bitsToNat hcan']
              simp [htl, List.append_assoc]
            · obtain ⟨suf, rest, hne_s, hcan, htl, hr⟩ := ih.2 h
              have hcan' : isCanonicalBits (false :: suf) = true := by
                cases suf with
                | nil => exact absurd rfl hne_s
                | cons _ _ => simpa [isCanonicalBits] using hcan
              exact ⟨false :: suf, rest, by simp, hcan', by simp [htl, List.append_assoc], hr⟩
          · refine ⟨fun h => ?_, fun h => ?_⟩
            · obtain ⟨v, rest, htl, hr⟩ := ih.1 h
              refine ⟨bitsToNat (true :: natToBits v), rest, ?_, hr⟩
              have hcan : isCanonicalBits (true :: natToBits v) = true := by
                cases hv : natToBits v with
                | nil => simp [isCanonicalBits]
                | cons b' bs' => simpa [isCanonicalBits, hv] using isCanonicalBits_natToBits v
              rw [natBinPrefix, natToBits_bitsToNat hcan]
              simp [htl, natBinPrefix, List.append_assoc]
            · obtain ⟨v, rest, htl, hr⟩ := ih.1 h
              have hcan : isCanonicalBits (true :: natToBits v) = true := by
                cases hv : natToBits v with
                | nil => simp [isCanonicalBits]
                | cons b' bs' => simpa [isCanonicalBits, hv] using isCanonicalBits_natToBits v
              exact ⟨true :: natToBits v, rest, by simp, hcan, by simp [htl, natBinPrefix, List.append_assoc], hr⟩

private theorem wfBinDfa_sound (k : Nat) :
    ∀ (xs : Word), xs.length ≤ k →
      (xs.foldl wfBinDfa 0 = 6 → ∃ F, xs = encodeFormulaBin F) ∧
      (xs.foldl wfBinDfa 1 = 6 → ∃ c F, xs = encodeClauseBin c ++ encodeFormulaBin F) := by
  induction k with
  | zero =>
      intro xs hlen
      have hx : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hx
      exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  | succ k ihk =>
      intro xs hlen
      match xs with
      | [] => exact ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      | false :: tl =>
          have ih := ihk tl (by simp at hlen; omega)
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have h6 : wfBinDfa 0 false = 6 := rfl
            rw [List.foldl_cons, h6] at h
            rcases wfBinDfa_dead tl 6 (Or.inl rfl) with h7 | ⟨htl, _⟩
            · rw [h7] at h; cases h
            · subst htl; exact ⟨[], rfl⟩
          · obtain ⟨F, hF⟩ := ih.1 h
            exact ⟨[], F, by simp [encodeClauseBin, hF]⟩
      | true :: tl =>
          have ih := ihk tl (by simp at hlen; omega)
          refine ⟨fun h => ?_, fun h => ?_⟩
          · obtain ⟨c, F, htl⟩ := ih.2 h
            exact ⟨c :: F, by simp [encodeFormulaBin, htl]⟩
          · cases tl with
            | nil => cases h
            | cons pos tl' =>
                have hnat := (wfBinDfa_natBin_sound k tl' (by simp at hlen; omega)).1 h
                obtain ⟨v, rest, htl', hrest⟩ := hnat
                have hr_len : rest.length ≤ k := by
                  have : tl'.length = (natBinPrefix v).length + rest.length := by
                    rw [htl', List.length_append]
                  simp at hlen; omega
                obtain ⟨c, F, hc⟩ := (ihk rest hr_len).2 hrest
                refine ⟨⟨v, pos⟩ :: c, F, ?_⟩
                simp [encodeClauseBin, encodeLiteralBin, htl', hc, List.append_assoc]

private theorem wfBinDfa_accept_iff (xs : Word) :
    xs.foldl wfBinDfa 0 = 6 ↔ (decodeFormulaBin xs).isSome = true := by
  constructor
  · intro h
    obtain ⟨F, rfl⟩ := (wfBinDfa_sound xs.length xs le_rfl).1 h
    simp [decodeFormulaBin_encodeFormulaBin]
  · intro h
    obtain ⟨F, hF⟩ := Option.isSome_iff_exists.mp h
    rw [decodeFormulaBin_sound hF]
    simpa using wfBinDfa_encodeFormulaBin F []

/-- DFA step wrapper (`streamTransduceWord` zero-emission) for `isWellFormedBinBlock`. -/
private def wfBinStep (s : Fin 8) (b : Bool) : Fin 8 × Word :=
  (wfBinDfa s b, [])

private theorem foldl_wfBinStep (xs acc : Word) :
    xs.foldl (streamFoldStep wfBinStep) (0, acc) = (xs.foldl wfBinDfa 0, acc) := by
  have hgen : ∀ (ys : Word) (s : Fin 8) (a : Word),
      ys.foldl (streamFoldStep wfBinStep) (s, a) = (ys.foldl wfBinDfa s, a) := by
    intro ys
    induction ys with
    | nil => intro s a; rfl
    | cons b ys ih =>
        intro s a
        simp only [List.foldl_cons, streamFoldStep, wfBinStep, List.append_nil]
        exact ih (wfBinDfa s b) a
  exact hgen xs 0 acc

/-- Check `(decodeFormulaBin xs).isSome` on `encodeFields [xs] ++ blanks M` via an 8-state DFA;
exits `1` iff well-formed and leaves `[xs]` unchanged. -/
def isWellFormedBinBlock : Block 2 :=
  let ret : Fin 8 → Fin 2 := fun s => if s.val = 6 then 1 else 0
  (pushFieldIrred 1).seq
    (((streamTransduceWord wfBinStep 0).retarget ret).seq2
      ((wipeFieldsIrred 1 1).retarget (fun _ => 0))
      ((wipeFieldsIrred 1 1).retarget (fun _ => 1)))

/-- Strictly positive code length of `isWellFormedBinBlock`. -/
theorem isWellFormedBinBlock_len_pos : 0 < isWellFormedBinBlock.len := by
  simp [isWellFormedBinBlock, pushFieldIrred_len_pos]

/-- Execution specification for `isWellFormedBinBlock` with arbitrary left-stack prefix `L`. -/
theorem isWellFormedBinBlock_exec {p : Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : Installed isWellFormedBinBlock p base exits) (xs : Word) (L : List Symbol) (M : Nat) :
    ∃ t M', t ≤ 30 * (xs.length + 10) ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [xs] ++ blanks M)
        t (exits (if (decodeFormulaBin xs).isSome then 1 else 0), L, none,
          encodeFields [xs] ++ blanks M') := by
  set S := xs.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold isWellFormedBinBlock at h
  have i1 := sl h
  obtain ⟨iDfa, iW0, iW1⟩ := s2p h.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [xs] rfl i1 L M
  have hdfa_pos : 0 < ((streamTransduceWord wfBinStep 0).retarget
      (fun s : Fin 8 => if s.val = 6 then (1 : Fin 2) else 0)).len := by
    simp [streamTransduceWord]
  rw [exits1_app, entry_of_pos (Nat.add_pos_left (Nat.add_pos_left hdfa_pos _) _)] at e1
  have hmB : ∀ (s : Fin 8) (b : Bool), (wfBinStep s b).2.length ≤ 0 := fun _ _ => le_rfl
  obtain ⟨t2, M2, ht2, e2⟩ :=
    streamTransduceWord_exec (by decide : 0 < 8) wfBinStep [] hmB iDfa.retarget xs [] L M1
  rw [show (⟨0, by decide⟩ : Fin 8) = 0 from rfl, foldl_wfBinStep] at e2
  have ht1_b : t1 ≤ 2 * S := by simp [fieldsCost] at ht1; dsimp only [S]; omega
  have ht2_b : t2 ≤ 16 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil] at ht2
    have hmul : (xs.length + 1) * (2 * xs.length + 2 * 0 + 2 * (0 + xs.length * (0 + 1)) + 3 * (0 + 1) + 16) ≤
        S * (10 * S) := Nat.mul_le_mul (by dsimp only [S]; omega) (by dsimp only [S]; omega)
    rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul
    omega
  by_cases hok : (decodeFormulaBin xs).isSome = true
  · have hst6 : xs.foldl wfBinDfa 0 = 6 := (wfBinDfa_accept_iff xs).mpr hok
    simp only [hok, ↓reduceIte, hst6, Fin.val_ofNat] at e2 ⊢
    have hw1 : 0 < ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (1 : Fin 2))).len :=
      wipeFieldsIrred_len_pos 1 1
    rw [entry_of_pos hw1] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := wipeFieldsIrred_exec [xs] [[]] rfl rfl iW1.retarget L M2
    have ht3_b : t3 ≤ 10 * S := by simp [fieldsCost] at ht3; dsimp only [S]; omega
    exact ⟨t1 + (t2 + t3), M3,
      by have := Nat.le_trans (show t1 + t3 ≤ 12 * S by omega) (Nat.mul_le_mul_left 12 hS_sq); omega,
      execComp e1 (execComp e2 e3)⟩
  · have hne6 : (xs.foldl wfBinDfa 0).val ≠ 6 := by
      intro heq
      exact hok ((wfBinDfa_accept_iff xs).mp (Fin.ext heq))
    have hokf : (decodeFormulaBin xs).isSome = false := Bool.eq_false_iff.mpr hok
    simp only [hokf, Bool.false_eq_true, ↓reduceIte, hne6] at e2 ⊢
    have hw0 : 0 < ((wipeFieldsIrred 1 1).retarget (fun _ : Fin 1 => (0 : Fin 2))).len :=
      wipeFieldsIrred_len_pos 1 1
    rw [entry_of_pos hw0] at e2
    obtain ⟨t3, M3, ht3, e3⟩ := wipeFieldsIrred_exec [xs] [[]] rfl rfl iW0.retarget L M2
    have ht3_b : t3 ≤ 10 * S := by simp [fieldsCost] at ht3; dsimp only [S]; omega
    exact ⟨t1 + (t2 + t3), M3,
      by have := Nat.le_trans (show t1 + t3 ≤ 12 * S by omega) (Nat.mul_le_mul_left 12 hS_sq); omega,
      execComp e1 (execComp e2 e3)⟩

attribute [irreducible] isWellFormedBinBlock

/-- Arbitrary-left-stack generalization of `dropPrefixFields` leaving `[y]` on tape. -/
theorem dropPrefixFields_anyL_exec {p : Program} :
    ∀ (m : Nat) (ws : List Word) (_hws : ws.length = m) (y : Word)
      {base : Nat} {exits : Fin 1 → Nat}
      (_h : Installed (dropPrefixFields m) p base exits) (L : List Symbol) (M : Nat),
      let S := fieldsCost ws + y.length + 10
      ∃ t M', t ≤ 40 * S ^ 3 ∧
        Executes (step p) (base, L, none, encodeFields (ws ++ [y]) ++ blanks M)
          t (exits 0, L, none, encodeFields [y] ++ blanks M')
  | 0, ws, hws, y, base, exits, h, L, M => by
      cases ws with
      | nil =>
          unfold dropPrefixFields at h
          have e1 := passJump_exec h (L, none, encodeFields [y] ++ blanks M)
          have h1 : 1 ≤ 40 * (fieldsCost [] + y.length + 10) ^ 3 := by
            have := Nat.one_le_pow 3 (fieldsCost [] + y.length + 10) (by simp [fieldsCost])
            omega
          exact ⟨1, M, h1, by simpa using e1⟩
      | cons _ _ => simp at hws
  | m + 1, ws, hws, y, base, exits, h, L, M => by
      have hne : ws ≠ [] := by intro he; subst he; simp at hws
      have hsplit : ws = ws.dropLast ++ [ws.getLast hne] := (List.dropLast_append_getLast hne).symm
      set pre := ws.dropLast
      set u := ws.getLast hne
      have hpre_len : pre.length = m := by simp [pre, hws]
      have hfc_split : fieldsCost ws = fieldsCost pre + (u.length + 2) := by
        conv_lhs => rw [hsplit]
        rw [fc_app]; simp only [fieldsCost, Nat.add_assoc]
      set S := fieldsCost ws + y.length + 10
      have hS10 : 10 ≤ S := by omega
      have hS1 : 1 ≤ S := by omega
      unfold dropPrefixFields at h
      have i1 := sl h
      have i2 := h.seq_right
      have hi1' : Installed (acrossFields1_irred pre.length dropFirstField) p _ _ := hpre_len.symm ▸ i1
      obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields1_irred_exec pre hi1'
        (L := L) (R := encodeFields [u, y] ++ blanks M)
        (P := fun R1 => ∃ M1, R1 = encodeFields [y] ++ blanks M1)
        (Bnd := (u.length + 2) * (8 * u.length + 6 * y.length + 24))
        (fun {bB eB} hiDf => by
          obtain ⟨td, M1, htd, hexd⟩ := dropFirstField_exec hiDf u y _ M
          rw [entry_of_pos dropFirstField_len_pos]
          exact ⟨td, _, htd, ⟨M1, rfl⟩, hexd⟩)
      rw [hpre_len, exits1_app, entry_of_pos (dropPrefixFields_len_pos m)] at e1
      obtain ⟨t2, M2, ht2, e2⟩ := dropPrefixFields_anyL_exec m pre hpre_len y i2 L M1
      have he1_in : encodeFields pre ++ (encodeFields [u, y] ++ blanks M) =
          encodeFields (ws ++ [y]) ++ blanks M := by
        conv_rhs => rw [hsplit]
        simp [encodeFields_append, List.append_assoc]
      have he1_out : encodeFields pre ++ (encodeFields [y] ++ blanks M1) =
          encodeFields (pre ++ [y]) ++ blanks M1 := by
        simp [encodeFields_append]
      rw [he1_in, he1_out] at e1
      set S_pre := fieldsCost pre + y.length + 10
      have hSp_lt : S_pre + 2 ≤ S := by omega
      have ht1_b : t1 ≤ 20 * S ^ 2 := by
        have hu_S : u.length + 2 ≤ S := by dsimp only [S]; omega
        have hy_S : 8 * u.length + 6 * y.length + 24 ≤ 10 * S := by dsimp only [S]; omega
        have hmul := Nat.mul_le_mul hu_S hy_S
        rw [Nat.mul_left_comm, ← Nat.pow_two] at hmul
        have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
        have : 2 * fieldsCost pre + 2 ≤ 2 * S := by dsimp only [S]; omega
        omega
      have hcube : S_pre ^ 3 + S ^ 2 ≤ S ^ 3 := by
        have p1 : S_pre ^ 3 ≤ S_pre * S ^ 2 := by
          calc S_pre ^ 3 = S_pre * S_pre ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
            _ ≤ S_pre * S ^ 2 := Nat.mul_le_mul_left S_pre (Nat.pow_le_pow_left (by omega) 2)
        have p2 : (S_pre + 2) * S ^ 2 ≤ S * S ^ 2 := Nat.mul_le_mul_right (S ^ 2) hSp_lt
        have p3 : (S_pre + 2) * S ^ 2 = S_pre * S ^ 2 + 2 * S ^ 2 := Nat.add_mul S_pre 2 (S ^ 2)
        have p4 : S * S ^ 2 = S ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
        omega
      refine ⟨t1 + t2, M2, ?_, execComp e1 e2⟩
      have hm40 := Nat.mul_le_mul_left 40 hcube
      rw [Nat.mul_add] at hm40
      omega

/-- Identity-element `flatMap` helper for single-bit transducer steps. -/
theorem hflat_id (w : Word) : (w.flatMap fun b => [b]) = w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

/-- Replicate-true helper for constant-`true` `flatMap`. -/
theorem hmap_true (w : Word) : (w.flatMap fun _ => [true]) = List.replicate w.length true := by
  induction w with | nil => rfl | cons _ _ ih => simp [List.flatMap_cons, ih, List.replicate_succ]

/-- Push a new field equal to the deterministic stream-transducer image of `src`. -/
def pushTrans1 {K : Nat} (stepFn : Fin K → Bool → Fin K × Word)
    (nR k_mid : Nat) : Block 1 :=
  (pushFieldIrred (nR + k_mid + 1)).seq
    (acrossFields1_irred nR ((streamTransduceWord stepFn k_mid).retarget (fun (_ : Fin K) => (0 : Fin 1))))

/-- Strictly positive code length of `pushTrans1`. -/
theorem pushTrans1_len_pos {K : Nat} (stepFn : Fin K → Bool → Fin K × Word)
    (nR k_mid : Nat) : 0 < (pushTrans1 stepFn nR k_mid).len := by
  simp [pushTrans1, pushFieldIrred_len_pos]

/-- Execution specification for `pushTrans1` with linear bound in trailing length. -/
theorem pushTrans1_exec {p : Program} {K : Nat} (hK : 0 < K)
    (stepFn : Fin K → Bool → Fin K × Word) {mB : Nat}
    (hmB : ∀ (s : Fin K) (b : Bool), (stepFn s b).2.length ≤ mB)
    (ws mid : List Word) (src : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (pushTrans1 stepFn ws.length mid.length) p base exits)
    (L : List Symbol) (M : Nat) :
    let out := (src.foldl (streamFoldStep stepFn) (⟨0, hK⟩, [])).2
    let S := fieldsCost (ws ++ src :: mid) + (mB + 1) + 10
    ∃ t M', t ≤ 10 * (src.length + 1) * (mB + 1) * S ∧
      Executes (step p) (base, L, none, encodeFields (ws ++ src :: mid) ++ blanks M)
        t (exits 0, L, none, encodeFields (ws ++ src :: mid ++ [out]) ++ blanks M') := by
  dsimp only
  set out := (src.foldl (streamFoldStep stepFn) (⟨0, hK⟩, [])).2
  set S := fieldsCost (ws ++ src :: mid) + (mB + 1) + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold pushTrans1 at h
  have i1 := sl h; have i2 := h.seq_right
  have hlen : (ws ++ src :: mid).length = ws.length + mid.length + 1 := by simp; omega
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec (ws ++ src :: mid) hlen i1 L M
  rw [exits1_app, entry_of_pos (acrossFields1_irred_len_pos ws.length _)] at e1
  have hsrc_mid_le : src.length + fieldsCost mid + 10 ≤ S := by
    have : fieldsCost (ws ++ src :: mid) = fieldsCost ws + (src.length + 2 + fieldsCost mid) := by
      rw [fc_app]; simp [fieldsCost]
    dsimp only [S]; omega
  have hws_le : fieldsCost ws + 10 ≤ S := by
    have : fieldsCost (ws ++ src :: mid) = fieldsCost ws + (src.length + 2 + fieldsCost mid) := by
      rw [fc_app]; simp [fieldsCost]
    dsimp only [S]; omega
  have hm_pos : 1 ≤ mB + 1 := Nat.succ_pos mB
  have hm_src : src.length * (mB + 1) ≤ S * (mB + 1) :=
    Nat.mul_le_mul_right (mB + 1) (by omega : src.length ≤ S)
  have hin : 2 * src.length + 2 * fieldsCost mid +
      2 * (([] : Word).length + src.length * (mB + 1)) + 3 * (mB + 1) + 16 ≤ 5 * (S * (mB + 1)) := by
    simp only [List.length_nil, Nat.zero_add]
    have h3 : 3 * (mB + 1) ≤ S * (mB + 1) := Nat.mul_le_mul_right (mB + 1) (by omega)
    have h2 : 2 * src.length + 2 * fieldsCost mid + 16 ≤ 2 * S := by omega
    have hSm : S ≤ S * (mB + 1) := Nat.le_mul_of_pos_right S hm_pos
    omega
  obtain ⟨t2, R2, ht2, ⟨M2, rfl⟩, e2⟩ := acrossFields1_irred_exec ws i2
    (L := L) (R := encodeFields (src :: mid ++ [[]]) ++ blanks M1)
    (P := fun R' => ∃ M', R' = encodeFields (src :: mid ++ [out]) ++ blanks M')
    (Bnd := (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
      2 * (([] : Word).length + src.length * (mB + 1)) + 3 * (mB + 1) + 16))
    (fun {bW eW} hiW => by
      obtain ⟨tw, Mw, htw, exw⟩ := streamTransduceWord_exec hK stepFn mid hmB hiW.retarget
        src [] (leftStack ws L) M1
      have hpos_r : 0 < ((streamTransduceWord stepFn mid.length).retarget
          (fun (_ : Fin K) => (0 : Fin 1))).len := by
        simpa [Block.retarget_len] using streamTransduceWord_len_pos stepFn mid.length
      rw [entry_of_pos hpos_r]
      refine ⟨tw, _, htw, ⟨Mw, rfl⟩, ?_⟩
      simpa only [Function.comp_apply, List.cons_append] using exw)
  have h1le : 1 ≤ src.length + 1 := Nat.succ_pos _
  set P := (src.length + 1) * (mB + 1) * S
  have hS_prod : S ≤ P := by
    have hmul : 1 ≤ (src.length + 1) * (mB + 1) := Nat.mul_pos h1le hm_pos
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ ((src.length + 1) * (mB + 1)) * S := Nat.mul_le_mul_right S hmul
  have hBnd : (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
      2 * (([] : Word).length + src.length * (mB + 1)) + 3 * (mB + 1) + 16) ≤ 5 * P := by
    calc (src.length + 1) * (2 * src.length + 2 * fieldsCost mid +
          2 * (([] : Word).length + src.length * (mB + 1)) + 3 * (mB + 1) + 16)
        ≤ (src.length + 1) * (5 * (S * (mB + 1))) := Nat.mul_le_mul_left _ hin
      _ = 5 * P := by dsimp only [P]; ring
  have ht1_le : t1 ≤ 2 * S := by
    have : fieldsCost (ws ++ src :: mid) ≤ S := by dsimp only [S]; omega
    omega
  have ht2_le : t2 ≤ 5 * P + 2 * S + 4 := by
    have : 2 * fieldsCost ws + 4 ≤ 2 * S := by omega
    omega
  have h10P : 10 * (src.length + 1) * (mB + 1) * S = 10 * P := by dsimp only [P]; ring
  refine ⟨t1 + t2, M2, by rw [h10P]; omega, ?_⟩
  have he1 : encodeFields ((ws ++ src :: mid) ++ [[]]) ++ blanks M1 =
      encodeFields ws ++ (encodeFields (src :: mid ++ [[]]) ++ blanks M1) := by
    simp only [encodeFields_append, List.append_assoc]
  have he2 : encodeFields ws ++ (encodeFields (src :: mid ++ [out]) ++ blanks M2) =
      encodeFields (ws ++ src :: mid ++ [out]) ++ blanks M2 := by
    simp only [encodeFields_append, List.append_assoc]
  rw [he1] at e1
  rw [he2] at e2
  exact execComp e1 e2

attribute [irreducible] pushTrans1

/-- Unpack `[encField u ++ encField v ++ flag]` into `[src, u, encField v ++ flag, v, flag]`. -/
private def eqUnpackStepBlock : Block 1 :=
  (pushTrans1 firstEncStep 0 0).seq
    ((pushTrans1 restNatBinStep 0 1).seq
      ((pushTrans1 firstEncStep 2 0).seq
        (pushTrans1 restNatBinStep 2 1)))

private theorem eqUnpackStepBlock_len_pos : 0 < eqUnpackStepBlock.len := by
  simp [eqUnpackStepBlock, pushTrans1_len_pos]

private theorem eqUnpackStepBlock_exec {p : Program} (u v flag : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqUnpackStepBlock p base exits) (L : List Symbol) (M : Nat) :
    let rest₁ := encField v ++ flag
    let src := encField u ++ rest₁
    let S := fieldsCost [src] + 10
    ∃ t M', t ≤ 2000 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [src] ++ blanks M)
        t (exits 0, L, none, encodeFields [src, u, rest₁, v, flag] ++ blanks M') := by
  dsimp only
  set rest₁ := encField v ++ flag
  set src := encField u ++ rest₁
  set S := fieldsCost [src] + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hu_le : u.length ≤ S := by
    have : 2 * u.length + 1 ≤ src.length := by simp only [src, List.length_append, encField_length]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hv_le : v.length ≤ S := by
    have : 2 * v.length + 1 ≤ src.length := by simp only [src, rest₁, List.length_append, encField_length]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hfl_le : flag.length ≤ S := by
    have : flag.length ≤ src.length := by simp only [src, rest₁, List.length_append]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hr1_le : rest₁.length ≤ S := by
    have : rest₁.length ≤ src.length := by simp only [src, List.length_append]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hmF : ∀ (s : Fin 3) (b : Bool), (firstEncStep s b).2.length ≤ 1 := by
    intro s b; unfold firstEncStep; split_ifs <;> simp
  have hmR : ∀ (s : Fin 3) (b : Bool), (restNatBinStep s b).2.length ≤ 1 := by
    intro s b; unfold restNatBinStep; split_ifs <;> simp
  unfold eqUnpackStepBlock at h
  have i1 := sl h; have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right; have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushTrans1_exec (by decide : 0 < 3) firstEncStep hmF [] [] src i1 L M
  rw [show ((⟨0, by decide⟩ : Fin 3), ([] : Word)) = (0, []) from rfl,
    show src = encField u ++ rest₁ from rfl, foldl_firstEncStep u rest₁ []] at e1
  rw [exits1_app, entry_seq, entry_of_pos (pushTrans1_len_pos restNatBinStep 0 1)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushTrans1_exec (by decide : 0 < 3) restNatBinStep hmR [] [u] src i2 L M1
  rw [show ((⟨0, by decide⟩ : Fin 3), ([] : Word)) = (0, []) from rfl,
    show src = encField u ++ rest₁ from rfl, foldl_restNatBinStep_word u rest₁ []] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushTrans1_len_pos firstEncStep 2 0)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushTrans1_exec (by decide : 0 < 3) firstEncStep hmF [src, u] [] rest₁ i3 L M2
  rw [show ((⟨0, by decide⟩ : Fin 3), ([] : Word)) = (0, []) from rfl,
    show rest₁ = encField v ++ flag from rfl, foldl_firstEncStep v flag []] at e3
  rw [exits1_app, entry_of_pos (pushTrans1_len_pos restNatBinStep 2 1)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := pushTrans1_exec (by decide : 0 < 3) restNatBinStep hmR [src, u] [v] rest₁ i4 L M3
  rw [show ((⟨0, by decide⟩ : Fin 3), ([] : Word)) = (0, []) from rfl,
    show rest₁ = encField v ++ flag from rfl, foldl_restNatBinStep_word v flag []] at e4
  simp only [List.nil_append, List.cons_append] at e1 e2 e3 e4 ht1 ht2 ht3 ht4
  have hsrc_le : src.length + 2 ≤ S := by dsimp only [S]; simp only [fieldsCost]; omega
  have h1s : src.length + 1 ≤ S := by omega
  have hr1_lt : rest₁.length < src.length := by simp only [src, List.length_append, encField_length]; omega
  have h1r : rest₁.length + 1 ≤ S := by omega
  have h2_u : u.length ≤ src.length := by simp only [src, List.length_append, encField_length]; omega
  have h2_v : v.length ≤ src.length := by simp only [src, rest₁, List.length_append, encField_length]; omega
  have ht1_b : t1 ≤ 40 * S ^ 2 := by
    have h2 : fieldsCost [src] + (1 + 1) + 10 ≤ 2 * S := by
      simp only [fieldsCost]; dsimp only [S]; simp only [fieldsCost]; omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right (1 + 1) (Nat.mul_le_mul_left 10 h1s)) h2
    have hsq : 10 * S * (1 + 1) * (2 * S) = 40 * S ^ 2 := by ring
    exact Nat.le_trans ht1 (hsq ▸ hmul)
  have ht2_b : t2 ≤ 120 * S ^ 2 := by
    have h2 : fieldsCost [src, u] + (1 + 1) + 10 ≤ 2 * S := by
      simp only [fieldsCost]; dsimp only [S]; simp only [fieldsCost]; omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right (1 + 1) (Nat.mul_le_mul_left 10 h1s)) h2
    have hsq : 10 * S * (1 + 1) * (2 * S) = 40 * S ^ 2 := by ring
    exact Nat.le_trans ht2 (Nat.le_trans hmul (by rw [hsq]; omega))
  have ht3_b : t3 ≤ 270 * S ^ 2 := by
    have h2 : fieldsCost [src, u, rest₁] + (1 + 1) + 10 ≤ 3 * S := by
      simp only [fieldsCost]; dsimp only [S]; simp only [fieldsCost]; omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right (1 + 1) (Nat.mul_le_mul_left 10 h1r)) h2
    have hsq : 10 * S * (1 + 1) * (3 * S) = 60 * S ^ 2 := by ring
    exact Nat.le_trans ht3 (Nat.le_trans hmul (by rw [hsq]; omega))
  have ht4_b : t4 ≤ 480 * S ^ 2 := by
    have h2 : fieldsCost [src, u, rest₁, v] + (1 + 1) + 10 ≤ 4 * S := by
      simp only [fieldsCost]; dsimp only [S]; simp only [fieldsCost]; omega
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_right (1 + 1) (Nat.mul_le_mul_left 10 h1r)) h2
    have hsq : 10 * S * (1 + 1) * (4 * S) = 80 * S ^ 2 := by ring
    exact Nat.le_trans ht4 (Nat.le_trans hmul (by rw [hsq]; omega))
  clear hu_le hv_le hfl_le hr1_le ht1 ht2 ht3 ht4
  exact ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 e4))⟩

attribute [irreducible] eqUnpackStepBlock

private def eqCmpArm (c0 : Fin 3) : Block 1 :=
  (pushFieldIrred 6).seq
    (((popHeadBranchBlock 3 2).retarget (fun ev : Fin 3 => if ev = c0 then (1 : Fin 2) else 0)).seq2
      (pushFieldIrred 7) ((pushFieldIrred 7).seq (mapScanIrred 4 2 (fun b => [b]))))

private theorem eqCmpArm_len_pos (c0 : Fin 3) : 0 < (eqCmpArm c0).len := by
  simp [eqCmpArm, pushFieldIrred_len_pos]

private theorem eqCmpArm_step {p : Program} (c0 eu evc : Fin 3) (heu : eu = c0)
    (src u rest₁ v flag : Word) (base : Nat) (exits : Fin 1 → Nat) (L : List Symbol) (Ma : Nat)
    (S : Nat) (hS_sq : S ≤ S ^ 2)
    (hfl_S : flag.length ≤ S) (hvt_S : v.tail.length ≤ S) (hut_S : u.tail.length ≤ S)
    (hpre4 : 2 * fieldsCost [src, u, rest₁, v] ≤ 2 * S)
    (hfc7 : fieldsCost [src, u, rest₁, v, flag, u.tail, v.tail] + 10 ≤ 2 * S)
    (iM0 : Installed (pushFieldIrred 7) p (base + (pushFieldIrred 6).len +
      ((popHeadBranchBlock 3 2).retarget (fun ev : Fin 3 => if ev = c0 then (1 : Fin 2) else 0)).len) exits)
    (iM1 : Installed ((pushFieldIrred 7).seq (mapScanIrred 4 2 (fun b => [b]))) p
      (base + (pushFieldIrred 6).len +
        ((popHeadBranchBlock 3 2).retarget (fun ev : Fin 3 => if ev = c0 then (1 : Fin 2) else 0)).len +
        (pushFieldIrred 7).len) exits)
    (tb : Nat) (Mb : Nat) (htb : tb ≤ 2000 * S ^ 2)
    (eb : Executes (step p) (base + (pushFieldIrred 6).len, L, none,
        encodeFields [src, u, rest₁, v, flag, u.tail, []] ++ blanks Ma)
      tb (exits2 (entry (pushFieldIrred 7) (base + (pushFieldIrred 6).len +
            ((popHeadBranchBlock 3 2).retarget (fun ev : Fin 3 => if ev = c0 then (1 : Fin 2) else 0)).len) exits)
          (entry ((pushFieldIrred 7).seq (mapScanIrred 4 2 (fun b => [b])))
            (base + (pushFieldIrred 6).len +
              ((popHeadBranchBlock 3 2).retarget (fun ev : Fin 3 => if ev = c0 then (1 : Fin 2) else 0)).len +
              (pushFieldIrred 7).len) exits)
          (if evc = c0 then (1 : Fin 2) else 0),
        L, none, encodeFields [src, u, rest₁, v, flag, u.tail, v.tail] ++ blanks Mb)) :
    let flag' : Word := if eu = evc then flag else []
    ∃ t M', t ≤ 4500 * S ^ 2 ∧
      Executes (step p) (base + (pushFieldIrred 6).len, L, none,
          encodeFields [src, u, rest₁, v, flag, u.tail, []] ++ blanks Ma)
        t (exits 0, L, none, encodeFields [src, u, rest₁, v, flag, u.tail, v.tail, flag'] ++ blanks M') := by
  dsimp only
  by_cases hmatch : evc = c0
  · have hfl : (if eu = evc then flag else []) = flag := by simp [heu, hmatch]
    have hpos_m1 : 0 < ((pushFieldIrred 7).seq (mapScanIrred 4 2 (fun b => [b]))).len := by
      simp only [Block.seq_len]; exact Nat.add_pos_left (pushFieldIrred_len_pos 7) _
    simp only [hmatch, ↓reduceIte, exits2_one, entry_of_pos hpos_m1] at eb
    have iP7 := sl iM1; have iMap := iM1.seq_right
    obtain ⟨tc, Mc, htc, ec⟩ := pushFieldIrred_exec [src, u, rest₁, v, flag, u.tail, v.tail] rfl iP7 L Mb
    rw [exits1_app, entry_of_pos (mapScanIrred_len_pos 4 2 _)] at ec
    obtain ⟨td, Md, htd, ed⟩ := mapScanIrred_exec [src, u, rest₁, v] [u.tail, v.tail] (fun b => [b]) flag []
      rfl rfl iMap L Mc
    simp only [List.cons_append, List.nil_append, hflat_id] at ed
    have htc_b : tc ≤ 30 * S := by omega
    have htd_b : td ≤ 2000 * S ^ 2 := by
      simp only [List.length_nil, List.length_singleton, Nat.max_self] at htd
      have hm := Nat.mul_le_mul (show flag.length + 1 ≤ 2 * S by omega)
        (show 2 * flag.length + 2 * fieldsCost [u.tail, v.tail] +
            2 * (0 + flag.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 40 * S by
          simp only [fieldsCost]; omega)
      rw [show 2 * S * (40 * S) = 80 * S ^ 2 by
        rw [Nat.mul_assoc, Nat.mul_left_comm S 40 S, ← Nat.pow_two]; ring] at hm
      omega
    have ebc := execComp eb ec
    have ebcd := execComp ebc ed
    rw [hfl]
    exact ⟨tb + (tc + td), Md, by omega, by simpa only [Nat.add_assoc] using ebcd⟩
  · have hfl : (if eu = evc then flag else []) = [] := by
      rw [heu]; split_ifs with hc
      · exact absurd hc.symm hmatch
      · rfl
    simp only [hmatch, ↓reduceIte, exits2_zero, entry_of_pos (pushFieldIrred_len_pos 7)] at eb
    obtain ⟨tc, Mc, htc, ec⟩ := pushFieldIrred_exec [src, u, rest₁, v, flag, u.tail, v.tail] rfl iM0 L Mb
    have htc_b : tc ≤ 30 * S := by omega
    rw [hfl]
    exact ⟨tb + tc, Mc, by omega, execComp eb ec⟩

private theorem eqCmpArm_exec {p : Program} (c0 eu : Fin 3) (heu : eu = c0)
    (src u rest₁ v flag : Word) {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed (eqCmpArm c0) p base exits) (L : List Symbol) (M : Nat) :
    let ev : Fin 3 := match v with | [] => 0 | false :: _ => 1 | true :: _ => 2
    let flag' : Word := if eu = ev then flag else []
    let S := fieldsCost [src, u, rest₁, v, flag, u.tail] + 10
    ∃ t M', t ≤ 5000 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [src, u, rest₁, v, flag, u.tail] ++ blanks M)
        t (exits 0, L, none, encodeFields [src, u, rest₁, v, flag, u.tail, v.tail, flag'] ++ blanks M') := by
  dsimp only
  set S := fieldsCost [src, u, rest₁, v, flag, u.tail] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  unfold eqCmpArm at h
  have iP6 := sl h; obtain ⟨iPv, iM0, iM1⟩ := s2p h.seq_right
  obtain ⟨ta, Ma, hta, ea⟩ := pushFieldIrred_exec [src, u, rest₁, v, flag, u.tail] rfl iP6 L M
  have hpos2 : 0 < (((popHeadBranchBlock 3 2).retarget (fun ev : Fin 3 => if ev = c0 then (1 : Fin 2) else 0)).seq2
      (pushFieldIrred 7) ((pushFieldIrred 7).seq (mapScanIrred 4 2 (fun b => [b])))).len := by
    simp [Block.seq2_len, Block.retarget_len, popHeadBranchBlock_len_pos]
  rw [exits1_app, entry_of_pos hpos2] at ea
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hta_b : ta ≤ 10 * S := by dsimp only [S] at hta ⊢; simp only [fieldsCost] at hta ⊢; omega
  have hfl_S : flag.length ≤ S := by dsimp only [S]; simp only [fieldsCost]; omega
  have hv_tl : v.tail.length ≤ v.length := by cases v <;> simp
  have hvt_S : v.tail.length ≤ S := by dsimp only [S] at *; simp only [fieldsCost] at *; omega
  have hut_S : u.tail.length ≤ S := by dsimp only [S]; simp only [fieldsCost]; omega
  have hpre4 : 2 * fieldsCost [src, u, rest₁, v] ≤ 2 * S := by dsimp only [S]; simp only [fieldsCost]; omega
  have hfc7 : fieldsCost [src, u, rest₁, v, flag, u.tail, v.tail] + 10 ≤ 2 * S := by
    dsimp only [S]; simp only [fieldsCost]; omega
  have hsub : fieldsCost [src, u, rest₁] + fieldsCost [flag, u.tail] + v.length + ([] : Word).length + 10 ≤ S := by
    dsimp only [S]; simp only [fieldsCost, List.length_nil]; omega
  have hpre3 : 2 * fieldsCost [src, u, rest₁] ≤ 2 * S := by dsimp only [S]; simp only [fieldsCost]; omega
  cases v with
  | nil =>
      obtain ⟨tb, Mb, htb, eb⟩ := popHeadBranchBlock_exec [src, u, rest₁] [flag, u.tail] [] [] iPv.retarget L Ma
      simp only [List.cons_append, List.nil_append] at eb
      have htb_b : tb ≤ 2000 * S ^ 2 := by have hsq := Nat.pow_le_pow_left hsub 2; omega
      obtain ⟨tbc, Mc, htbc, ebc⟩ := eqCmpArm_step c0 eu 0 heu src u rest₁ [] flag base exits L Ma S
        hS_sq hfl_S hvt_S hut_S hpre4 hfc7 iM0 iM1 tb Mb htb_b eb
      exact ⟨ta + tbc, Mc, by omega, execComp ea ebc⟩
  | cons bv vt =>
      cases bv
      · obtain ⟨tb, Mb, htb, eb⟩ := popHeadBranchBlock_exec [src, u, rest₁] [flag, u.tail]
          (false :: vt) [] iPv.retarget L Ma
        simp only [List.cons_append, List.nil_append] at eb
        have htb_b : tb ≤ 2000 * S ^ 2 := by have hsq := Nat.pow_le_pow_left hsub 2; omega
        obtain ⟨tbc, Mc, htbc, ebc⟩ := eqCmpArm_step c0 eu 1 heu src u rest₁ (false :: vt) flag base exits L Ma S
          hS_sq hfl_S hvt_S hut_S hpre4 hfc7 iM0 iM1 tb Mb htb_b eb
        exact ⟨ta + tbc, Mc, by omega, execComp ea ebc⟩
      · obtain ⟨tb, Mb, htb, eb⟩ := popHeadBranchBlock_exec [src, u, rest₁] [flag, u.tail]
          (true :: vt) [] iPv.retarget L Ma
        simp only [List.cons_append, List.nil_append] at eb
        have htb_b : tb ≤ 2000 * S ^ 2 := by have hsq := Nat.pow_le_pow_left hsub 2; omega
        obtain ⟨tbc, Mc, htbc, ebc⟩ := eqCmpArm_step c0 eu 2 heu src u rest₁ (true :: vt) flag base exits L Ma S
          hS_sq hfl_S hvt_S hut_S hpre4 hfc7 iM0 iM1 tb Mb htb_b eb
        exact ⟨ta + tbc, Mc, by omega, execComp ea ebc⟩

attribute [irreducible] eqCmpArm

/-- Repack `[src, u, rest₁, v, flag, u.tail, v.tail, flag']` into
`[encField u.tail ++ encField v.tail ++ flag']`. -/
private def eqRepackBlock : Block 1 :=
  (pushFieldIrred 8).seq
    ((mapScanIrred 5 2 (fun b => [true, b])).seq
      ((appendConstIrred 8 [false]).seq
        ((mapScanIrred 6 1 (fun b => [true, b])).seq
          ((appendConstIrred 8 [false]).seq
            ((mapScanIrred 7 0 (fun b => [b])).seq
              (dropPrefixFields 8))))))

private theorem eqRepackBlock_len_pos : 0 < eqRepackBlock.len := by
  simp [eqRepackBlock, pushFieldIrred_len_pos]

private theorem eqRepackBlock_exec {p : Program} (src u rest₁ v flag ut vt fl : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqRepackBlock p base exits) (L : List Symbol) (M : Nat) :
    let ws8 := [src, u, rest₁, v, flag, ut, vt, fl]
    let out := encField ut ++ encField vt ++ fl
    let S := fieldsCost ws8 + 10
    ∃ t M', t ≤ 3000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields ws8 ++ blanks M)
        t (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  dsimp only
  set ws8 := [src, u, rest₁, v, flag, ut, vt, fl]
  set out := encField ut ++ encField vt ++ fl
  set S := fieldsCost ws8 + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS_cu : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hut_S : ut.length + 10 ≤ S := by dsimp only [S, ws8]; simp only [fieldsCost]; omega
  have hvt_S : vt.length + 10 ≤ S := by dsimp only [S, ws8]; simp only [fieldsCost]; omega
  have hfl_S : fl.length + 10 ≤ S := by dsimp only [S, ws8]; simp only [fieldsCost]; omega
  unfold eqRepackBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := sl h.seq_right.seq_right.seq_right.seq_right
  have i6 := sl h.seq_right.seq_right.seq_right.seq_right.seq_right
  have i7 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec ws8 rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 5 2 _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [src, u, rest₁, v, flag] [vt, fl]
    (fun b => [true, b]) ut [] rfl rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 8 [false])] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec ws8 (ut.flatMap fun b => [true, b]) [false] rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 6 1 _)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [src, u, rest₁, v, flag, ut] [fl]
    (fun b => [true, b]) vt (encField ut) rfl rfl i4 L M3
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 8 [false])] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendConstIrred_exec ws8
    (encField ut ++ vt.flatMap fun b => [true, b]) [false] rfl i5 L M4
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 7 0 _)] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := mapScanIrred_exec [src, u, rest₁, v, flag, ut, vt] []
    (fun b => [b]) fl (encField ut ++ encField vt) rfl rfl i6 L M5
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 8)] at e6
  simp only [List.cons_append, List.nil_append, List.append_assoc, hflat_id] at e2 e3 e4 e5 e6
  change Executes (step p) _ t3 (_, L, none, encodeFields (ws8 ++ [encField ut]) ++ blanks M3) at e3
  change Executes (step p) _ t4 (_, L, none,
    encodeFields (ws8 ++ [encField ut ++ vt.flatMap (fun b => [true, b])]) ++ blanks M4) at e4
  change Executes (step p) _ t5 (_, L, none, encodeFields (ws8 ++ [encField ut ++ encField vt]) ++ blanks M5) at e5
  have hout_assoc : encField ut ++ (encField vt ++ fl) = out := by simp [out, List.append_assoc]
  rw [hout_assoc] at e6
  obtain ⟨t7, M7, ht7, e7⟩ := dropPrefixFields_anyL_exec 8 ws8 rfl out i7 L M6
  have ht1_b : t1 ≤ 3 * S := by dsimp only [S] at ht1 ⊢; omega
  have ht2_b : t2 ≤ 100 * S ^ 2 := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.max_self] at ht2
    have hpre : fieldsCost [src, u, rest₁, v, flag] ≤ S := by dsimp only [S, ws8]; simp only [fieldsCost]; omega
    have hmid : fieldsCost [vt, fl] ≤ S := by dsimp only [S, ws8]; simp only [fieldsCost]; omega
    have hm := Nat.mul_le_mul (show ut.length + 1 ≤ S by omega)
      (show 2 * ut.length + 2 * fieldsCost [vt, fl] + 2 * (ut.length * (1 + 1 + 1)) +
        3 * (1 + 1 + 1) + 16 ≤ 20 * S by omega)
    rw [show S * (20 * S) = 20 * S ^ 2 by rw [Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_two]] at hm
    omega
  have ht3_b : t3 ≤ 15 * S := by
    simp only [flatMap_pair_length, List.length_singleton] at ht3; dsimp only [S] at ht3 ⊢; omega
  have ht4_b : t4 ≤ 150 * S ^ 2 := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.max_self] at ht4
    have hpre : fieldsCost [src, u, rest₁, v, flag, ut] ≤ S := by
      dsimp only [S, ws8]; simp only [fieldsCost]; omega
    have hmid : fieldsCost [fl] ≤ S := by dsimp only [S, ws8]; simp only [fieldsCost]; omega
    have hm := Nat.mul_le_mul (show vt.length + 1 ≤ S by omega)
      (show 2 * vt.length + 2 * fieldsCost [fl] + 2 * ((encField ut).length + vt.length * (1 + 1 + 1)) +
        3 * (1 + 1 + 1) + 16 ≤ 25 * S by
        simp only [encField_length]; omega)
    rw [show S * (25 * S) = 25 * S ^ 2 by rw [Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_two]] at hm
    omega
  have ht5_b : t5 ≤ 20 * S := by
    simp only [List.length_append, encField_length, flatMap_pair_length, List.length_singleton] at ht5
    dsimp only [S] at ht5 ⊢; omega
  have ht6_b : t6 ≤ 150 * S ^ 2 := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.max_self] at ht6
    have hpre : fieldsCost [src, u, rest₁, v, flag, ut, vt] ≤ S := by
      dsimp only [S, ws8]; simp only [fieldsCost]; omega
    have hm := Nat.mul_le_mul (show fl.length + 1 ≤ S by omega)
      (show 2 * fl.length + 2 * fieldsCost [] + 2 * ((encField ut ++ encField vt).length + fl.length * (1 + 1)) +
        3 * (1 + 1) + 16 ≤ 25 * S by
        simp only [fieldsCost, List.length_append, encField_length]; omega)
    rw [show S * (25 * S) = 25 * S ^ 2 by rw [Nat.mul_comm, Nat.mul_assoc, ← Nat.pow_two]] at hm
    omega
  have ht7_b : t7 ≤ 2000 * S ^ 3 := by
    have hsum : ut.length + vt.length + fl.length + 10 ≤ S := by
      dsimp only [S, ws8]; simp only [fieldsCost]; omega
    have hout : out.length ≤ 2 * S := by simp only [out, List.length_append, encField_length]; omega
    have hcu := Nat.pow_le_pow_left (show fieldsCost ws8 + out.length + 10 ≤ 3 * S by dsimp only [S]; omega) 3
    rw [Nat.mul_pow, show (3 : Nat) ^ 3 = 27 from rfl] at hcu
    omega
  clear hut_S hvt_S hfl_S ht1 ht2 ht3 ht4 ht5 ht6 ht7
  refine ⟨t1 + (t2 + (t3 + (t4 + (t5 + (t6 + t7))))), M7, by omega, ?_⟩
  exact execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 (execComp e6 e7)))))

attribute [irreducible] eqRepackBlock

/-- Step comparing heads of packed `[u, v, flag]` and leaving `[encField u.tail ++ encField v.tail ++ flag']`. -/
private def eqWordsStepBlock : Block 1 :=
  eqUnpackStepBlock.seq
    ((pushFieldIrred 5).seq
      ((seq3 (popHeadBranchBlock 1 3) (eqCmpArm 0) (eqCmpArm 1) (eqCmpArm 2)).seq
        eqRepackBlock))

private theorem eqWordsStepBlock_len_pos : 0 < eqWordsStepBlock.len := by
  simp [eqWordsStepBlock, eqUnpackStepBlock_len_pos]

private theorem eqWordsStepBlock_exec {p : Program} (u v flag : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqWordsStepBlock p base exits) (L : List Symbol) (M : Nat) :
    let eu : Fin 3 := match u with | [] => 0 | false :: _ => 1 | true :: _ => 2
    let ev : Fin 3 := match v with | [] => 0 | false :: _ => 1 | true :: _ => 2
    let flag' : Word := if eu = ev then flag else []
    let src := encField u ++ encField v ++ flag
    let out := encField u.tail ++ encField v.tail ++ flag'
    let S := fieldsCost [src] + 10
    ∃ t M', t ≤ 5000000 * S ^ 3 ∧
      Executes (step p) (base, L, none, encodeFields [src] ++ blanks M)
        t (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  dsimp only
  set eu : Fin 3 := match u with | [] => 0 | false :: _ => 1 | true :: _ => 2
  set ev : Fin 3 := match v with | [] => 0 | false :: _ => 1 | true :: _ => 2
  set flag' : Word := if eu = ev then flag else []
  set rest₁ := encField v ++ flag
  set src := encField u ++ rest₁
  set out := encField u.tail ++ encField v.tail ++ flag'
  set S := fieldsCost [src] + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS_cu : S ^ 2 ≤ S ^ 3 := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1
  have hu_le : u.length ≤ S := by
    have : 2 * u.length + 1 ≤ src.length := by simp only [src, List.length_append, encField_length]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hv_le : v.length ≤ S := by
    have : 2 * v.length + 1 ≤ src.length := by simp only [src, rest₁, List.length_append, encField_length]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hfl_le : flag.length ≤ S := by
    have : flag.length ≤ src.length := by simp only [src, rest₁, List.length_append]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hr1_le : rest₁.length ≤ S := by
    have : rest₁.length ≤ src.length := by simp only [src, List.length_append]; omega
    dsimp only [S]; simp only [fieldsCost]; omega
  have hut_le : u.tail.length ≤ u.length := by cases u <;> simp
  have hvt_le : v.tail.length ≤ v.length := by cases v <;> simp
  have hflt_le : flag'.length ≤ flag.length := by dsimp only [flag']; split_ifs <;> simp
  unfold eqWordsStepBlock at h
  have i1 := sl h; have i2 := sl h.seq_right
  have i3 := sl h.seq_right.seq_right; have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := eqUnpackStepBlock_exec u v flag i1 L M
  have he1_src : encField u ++ (encField v ++ flag) = src := by
    simp only [src, rest₁, List.append_assoc]
  rw [he1_src] at ht1 e1
  rw [exits1_app, entry_seq, entry_of_pos (pushFieldIrred_len_pos 5)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := pushFieldIrred_exec [src, u, rest₁, v, flag] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (by simp [seq3, popHeadBranchBlock_len_pos])] at e2
  obtain ⟨iP, iB0, iB1, iB2⟩ := seq3_parts i3
    (Or.inr (eqCmpArm_len_pos 0)) (Or.inr (eqCmpArm_len_pos 1)) (Or.inr (eqCmpArm_len_pos 2))
  obtain ⟨t3, M3, ht3, e3⟩ := popHeadBranchBlock_exec [src] [rest₁, v, flag] u [] iP L M2
  simp only [List.cons_append, List.nil_append] at e3
  have hsrc_S : src.length + 12 ≤ S := by dsimp only [S]; simp only [fieldsCost]; omega
  have hfc5 : fieldsCost [src, u, rest₁, v, flag] ≤ 6 * S := by simp only [fieldsCost]; omega
  have hfc6 : fieldsCost [src, u, rest₁, v, flag, u.tail] + 10 ≤ 8 * S := by simp only [fieldsCost]; omega
  have hsq6 : (fieldsCost [src, u, rest₁, v, flag, u.tail] + 10) ^ 2 ≤ 64 * S ^ 2 := by
    have := Nat.pow_le_pow_left hfc6 2; rw [Nat.mul_pow] at this; exact this
  have ht3_b : t3 ≤ 1000 * S ^ 2 := by
    have hsub : fieldsCost [src] + fieldsCost [rest₁, v, flag] + u.length + ([] : Word).length + 10 ≤ 6 * S := by
      simp only [fieldsCost, List.length_nil]; omega
    have hsq := Nat.pow_le_pow_left hsub 2
    rw [Nat.mul_pow, show (6 : Nat) ^ 2 = 36 from rfl] at hsq
    have hpre : 2 * fieldsCost [src] ≤ 2 * S := by simp only [fieldsCost]; omega
    have hsq' : S ≤ S ^ 2 := hS_sq
    omega
  have h34 : ∃ t34 M4, t34 ≤ 325000 * S ^ 2 ∧
      Executes (step p) (base + eqUnpackStepBlock.len + (pushFieldIrred 5).len,
          L, none, encodeFields [src, u, rest₁, v, flag, []] ++ blanks M2)
        t34 (base + eqUnpackStepBlock.len + (pushFieldIrred 5).len +
          (seq3 (popHeadBranchBlock 1 3) (eqCmpArm 0) (eqCmpArm 1) (eqCmpArm 2)).len,
          L, none, encodeFields [src, u, rest₁, v, flag, u.tail, v.tail, flag'] ++ blanks M4) := by
    rcases hu_c : u with _ | ⟨bu, ut⟩
    · have heu : eu = 0 := by simp [eu, hu_c]
      have hvm : (match u with | [] => (0 : Fin 3) | false :: _ => 1 | true :: _ => 2) = 0 := by
        simp [hu_c]
      rw [hvm, exits3_zero, entry_of_pos (eqCmpArm_len_pos 0)] at e3
      obtain ⟨t4, M4, ht4, e4⟩ := eqCmpArm_exec 0 eu heu src u rest₁ v flag iB0 L M3
      rw [exits1_app, entry_of_pos eqRepackBlock_len_pos] at e4
      have e34 := execComp e3 e4
      rw [hu_c] at e34
      exact ⟨t3 + t4, M4, by omega, e34⟩
    · cases bu
      · have heu : eu = 1 := by simp [eu, hu_c]
        have hvm : (match u with | [] => (0 : Fin 3) | false :: _ => 1 | true :: _ => 2) = 1 := by
          simp [hu_c]
        rw [hvm, exits3_one, entry_of_pos (eqCmpArm_len_pos 1)] at e3
        obtain ⟨t4, M4, ht4, e4⟩ := eqCmpArm_exec 1 eu heu src u rest₁ v flag iB1 L M3
        rw [exits1_app, entry_of_pos eqRepackBlock_len_pos] at e4
        have e34 := execComp e3 e4
        rw [hu_c] at e34
        exact ⟨t3 + t4, M4, by omega, e34⟩
      · have heu : eu = 2 := by simp [eu, hu_c]
        have hvm : (match u with | [] => (0 : Fin 3) | false :: _ => 1 | true :: _ => 2) = 2 := by
          simp [hu_c]
        rw [hvm, exits3_two, entry_of_pos (eqCmpArm_len_pos 2)] at e3
        obtain ⟨t4, M4, ht4, e4⟩ := eqCmpArm_exec 2 eu heu src u rest₁ v flag iB2 L M3
        rw [exits1_app, entry_of_pos eqRepackBlock_len_pos] at e4
        have e34 := execComp e3 e4
        rw [hu_c] at e34
        exact ⟨t3 + t4, M4, by omega, e34⟩
  obtain ⟨t34, M4, ht34, e34⟩ := h34
  obtain ⟨t5, M5, ht5, e5⟩ := eqRepackBlock_exec src u rest₁ v flag u.tail v.tail flag' i4 L M4
  have ht1_b : t1 ≤ 12000 * S ^ 3 := by
    have h1 : 2000 * S ^ 2 ≤ 2000 * S ^ 3 := Nat.mul_le_mul_left 2000 hS_cu
    change t1 ≤ 2000 * S ^ 2 at ht1
    omega
  have ht2_b : t2 ≤ 15 * S := by simp only [fieldsCost] at ht2; omega
  have ht5_b : t5 ≤ 3000000 * S ^ 3 := by
    have h8 : fieldsCost [src, u, rest₁, v, flag, u.tail, v.tail, flag'] + 10 ≤ 10 * S := by
      simp only [fieldsCost]; omega
    have hcu := Nat.pow_le_pow_left h8 3
    rw [Nat.mul_pow, show (10 : Nat) ^ 3 = 1000 from rfl] at hcu
    omega
  have he_S : fieldsCost [encField u ++ encField v ++ flag] + 10 = S := by
    simp only [S, src, rest₁, List.append_assoc]
  clear hu_le hv_le hfl_le hr1_le hut_le hvt_le hflt_le hfc5 hfc6 hsq6 hsrc_S ht1 ht2 ht3 ht5 he1_src
  refine ⟨(t1 + t2 + t34) + t5, M5, by rw [he_S]; omega, ?_⟩
  have e12 := execComp e1 e2
  have e1234 := execComp e12 e34
  have he_src_goal : src = encField u ++ encField v ++ flag := by
    simp only [src, rest₁, List.append_assoc]
  rw [← he_src_goal]
  exact execComp e1234 e5

attribute [irreducible] eqWordsStepBlock

private def eqProg : Nat → Word → Word → Word
  | 0, _, _ => [true]
  | j + 1, a, b =>
      let eu : Fin 3 := match a.drop j with | [] => 0 | false :: _ => 1 | true :: _ => 2
      let ev : Fin 3 := match b.drop j with | [] => 0 | false :: _ => 1 | true :: _ => 2
      if eu = ev then eqProg j a b else []

private theorem eqProg_len (j : Nat) (a b : Word) : (eqProg j a b).length ≤ 1 := by
  induction j with | zero => simp [eqProg] | succ j ih => dsimp only [eqProg]; split_ifs <;> simp [ih]

private theorem eqProg_cases (j : Nat) (a b : Word) : eqProg j a b = [true] ∨ eqProg j a b = [] := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
      dsimp only [eqProg]
      split_ifs
      · exact ih
      · exact Or.inr rfl

private theorem eqProg_eq_true (j : Nat) (a b : Word) : eqProg j a b = [true] ↔ a.take j = b.take j := by
  induction j with
  | zero => simp [eqProg]
  | succ j ih =>
      have hdrop (w : Word) :
          (match w.drop j with | [] => (0 : Fin 3) | false :: _ => 1 | true :: _ => 2) =
            match w[j]? with | none => 0 | some false => 1 | some true => 2 := by
        rcases hget : w[j]? with _ | c
        · have hle : w.length ≤ j := List.getElem?_eq_none_iff.mp hget
          simp [List.drop_eq_nil_of_le hle]
        · have hj : j < w.length := by
            by_contra hle; simp [List.getElem?_eq_none (by omega : w.length ≤ j)] at hget
          have : w.drop j = c :: w.drop (j + 1) := by
            rw [← List.getElem_cons_drop hj]
            simp only [List.getElem?_eq_getElem hj, Option.some.injEq] at hget
            subst hget; rfl
          rw [this]; cases c <;> rfl
      have htk : a.take (j + 1) = b.take (j + 1) ↔ a.take j = b.take j ∧ a[j]? = b[j]? := by
        rw [List.take_add_one, List.take_add_one]
        constructor
        · intro h
          have hl := congrArg List.length h
          simp only [List.length_append, List.length_take, Option.toList] at hl
          have ha_eq : a[j]? = b[j]? := by
            rcases ha : a[j]? with _ | ba <;> rcases hb : b[j]? with _ | bb
            · rfl
            · have hja : a.length ≤ j := List.getElem?_eq_none_iff.mp ha
              have hjb : j < b.length := by
                by_contra hle; rw [List.getElem?_eq_none (by omega)] at hb; cases hb
              rw [ha, hb] at hl
              simp only [Option.toList, List.length_nil, List.length_singleton, Nat.add_zero] at hl
              omega
            · have hjb : b.length ≤ j := List.getElem?_eq_none_iff.mp hb
              have hja : j < a.length := by
                by_contra hle; rw [List.getElem?_eq_none (by omega)] at ha; cases ha
              rw [ha, hb] at hl
              simp only [Option.toList, List.length_nil, List.length_singleton, Nat.add_zero] at hl
              omega
            · have := congrArg List.getLast? h
              rw [ha, hb] at this
              simp only [Option.toList, List.getLast?_append_of_ne_nil _ (by simp : ([ba] : Word) ≠ []),
                List.getLast?_append_of_ne_nil _ (by simp : ([bb] : Word) ≠ []),
                List.getLast?_singleton] at this
              exact this
          rw [ha_eq] at h
          exact ⟨List.append_cancel_right h, ha_eq⟩
        · rintro ⟨ht, heq⟩; rw [ht, heq]
      dsimp only [eqProg]
      rw [hdrop a, hdrop b, htk]
      split_ifs with hev
      · have helem : a[j]? = b[j]? := by
          rcases ha : a[j]? with _ | ba <;> rcases hb : b[j]? with _ | bb <;> simp [ha, hb] at hev ⊢
          all_goals (try cases ba)
          all_goals (try cases bb)
          all_goals (try simp at hev)
          all_goals rfl
        rw [ih]; exact ⟨fun h => ⟨h, helem⟩, fun h => h.1⟩
      · have hne : a[j]? ≠ b[j]? := fun h => by rw [h] at hev; exact hev rfl
        exact ⟨fun h => by simp at h, fun ⟨_, heq⟩ => absurd heq hne⟩

private theorem tail_drop (w : Word) (j : Nat) : (w.drop j).tail = w.drop (j + 1) := by
  cases hdw : w.drop j with
  | nil =>
      have hle : w.length ≤ j := List.drop_eq_nil_iff.mp hdw
      simp [List.drop_eq_nil_of_le (by omega : w.length ≤ j + 1)]
  | cons _ _ =>
      have hj : j < w.length := by
        by_contra hle; rw [List.drop_eq_nil_of_le (Nat.le_of_not_lt hle)] at hdw; cases hdw
      rw [← List.getElem_cons_drop hj] at hdw
      injection hdw with _ htail; exact htail.symm

/-- Push unary counter `[u, v] ↦ [u, v, replicate (u.length + v.length + 1) true]`. -/
private def eqWordsCounterBlock : Block 1 :=
  (pushFieldIrred 2).seq
    ((appendConstIrred 2 [true]).seq
      ((mapScanIrred 0 1 (fun _ => [true])).seq
        (mapScanIrred 1 0 (fun _ => [true]))))

private theorem eqWordsCounterBlock_len_pos : 0 < eqWordsCounterBlock.len := by
  simp [eqWordsCounterBlock, pushFieldIrred_len_pos]

private theorem eqWordsCounterBlock_exec {p : Program} (u v : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqWordsCounterBlock p base exits) (L : List Symbol) (M : Nat) :
    let wU := List.replicate (u.length + v.length + 1) true
    let S := u.length + v.length + 10
    ∃ t M', t ≤ 100 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [u, v] ++ blanks M)
        t (exits 0, L, none, encodeFields [u, v, wU] ++ blanks M') := by
  dsimp only
  set U := u.length + v.length + 1
  set wU := List.replicate U true
  set S := u.length + v.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold eqWordsCounterBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [u, v] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 2 [true])] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := appendConstIrred_exec [u, v] [] [true] rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 1 _)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := mapScanIrred_exec [] [v] (fun _ => [true]) u [true] rfl rfl i3 L M2
  rw [exits1_app, entry_of_pos (mapScanIrred_len_pos 1 0 _)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [u] [] (fun _ => [true]) v
    ([true] ++ u.flatMap fun _ => [true]) rfl rfl i4 L M3
  have hU_word : [true] ++ (u.flatMap fun _ => [true]) ++ (v.flatMap fun _ => [true]) = wU := by
    rw [hmap_true u, hmap_true v, show [true] = List.replicate 1 true from rfl,
      ← List.replicate_add, ← List.replicate_add]
    congr 1; omega
  rw [hU_word] at e4
  have ht1_b : t1 ≤ 10 * S := by simp only [fieldsCost] at ht1; dsimp only [S]; omega
  have ht2_b : t2 ≤ 10 * S := by
    simp only [fieldsCost, List.length_nil, List.length_singleton] at ht2; dsimp only [S]; omega
  have ht3_b : t3 ≤ 20 * S ^ 2 := by
    simp only [fieldsCost, List.length_singleton, Nat.max_self] at ht3
    have ha : u.length + 1 ≤ S := by dsimp only [S]; omega
    have hb : 2 * u.length + 2 * (v.length + 2 + 0) + 2 * (1 + u.length * (1 + 1)) +
        3 * (1 + 1) + 16 ≤ 10 * S := by dsimp only [S]; omega
    have hmul := Nat.mul_le_mul ha hb
    rw [show S * (10 * S) = 10 * S ^ 2 by ring] at hmul; omega
  have ht4_b : t4 ≤ 30 * S ^ 2 := by
    have hflat1 : ([true] ++ (u.flatMap fun _ => [true])).length = 1 + u.length := by
      simp [hmap_true, Nat.add_comm]
    simp only [fieldsCost, List.length_singleton, Nat.max_self] at ht4
    rw [hflat1] at ht4
    have ha : v.length + 1 ≤ S := by dsimp only [S]; omega
    have hb : 2 * v.length + 2 * 0 + 2 * (1 + u.length + v.length * (1 + 1)) +
        3 * (1 + 1) + 16 ≤ 10 * S := by dsimp only [S]; omega
    have hmul := Nat.mul_le_mul ha hb
    rw [show S * (10 * S) = 10 * S ^ 2 by ring] at hmul; omega
  refine ⟨t1 + (t2 + (t3 + t4)), M4, by omega, execComp e1 (execComp e2 (execComp e3 e4))⟩

attribute [irreducible] eqWordsCounterBlock

/-- Pack `[u, v, wU]` into `[u, v, wU, encField u ++ encField v ++ [true]]`. -/
private def eqWordsPackBlock : Block 1 :=
  (pushFieldIrred 3).seq
    ((mapScanIrred 0 2 (fun b => [true, b])).seq
      ((appendConstIrred 3 [false]).seq
        ((mapScanIrred 1 1 (fun b => [true, b])).seq
          (appendConstIrred 3 [false, true]))))

private theorem eqWordsPackBlock_len_pos : 0 < eqWordsPackBlock.len := by
  simp [eqWordsPackBlock, pushFieldIrred_len_pos]

private theorem eqWordsPackBlock_exec {p : Program} (u v wU : Word)
    (hwU : wU.length ≤ u.length + v.length + 1)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqWordsPackBlock p base exits) (L : List Symbol) (M : Nat) :
    let S := u.length + v.length + 10
    ∃ t M', t ≤ 150 * S ^ 2 ∧
      Executes (step p) (base, L, none, encodeFields [u, v, wU] ++ blanks M)
        t (exits 0, L, none, encodeFields [u, v, wU, encField u ++ encField v ++ [true]] ++ blanks M') := by
  dsimp only
  set S := u.length + v.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  unfold eqWordsPackBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := sl h.seq_right.seq_right.seq_right; have i5 := h.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [u, v, wU] rfl i1 L M
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 0 2 _)] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [v, wU] (fun b => [true, b]) u [] rfl rfl i2 L M1
  rw [exits1_app, entry_seq, entry_of_pos (appendConstIrred_len_pos 3 [false])] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec [u, v, wU] (u.flatMap fun b => [true, b]) [false] rfl i3 L M2
  rw [exits1_app, entry_seq, entry_of_pos (mapScanIrred_len_pos 1 1 _)] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [u] [wU] (fun b => [true, b]) v (encField u) rfl rfl i4 L M3
  rw [exits1_app, entry_of_pos (appendConstIrred_len_pos 3 [false, true])] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := appendConstIrred_exec [u, v, wU] (encField u ++ v.flatMap fun b => [true, b])
    [false, true] rfl i5 L M4
  have hst0 : encField u ++ (v.flatMap fun b => [true, b]) ++ [false, true] =
      encField u ++ encField v ++ [true] := by
    simp [encField, List.append_assoc]
  rw [hst0] at e5
  have hmax : max ([true, false] : Word).length ([true, true] : Word).length = 2 := by decide
  have ht1_b : t1 ≤ 20 * S := by simp only [fieldsCost] at ht1; dsimp only [S]; omega
  have ht2_b : t2 ≤ 20 * S ^ 2 := by
    rw [hmax] at ht2; simp only [fieldsCost, List.length_nil] at ht2
    have ha : u.length + 1 ≤ S := by dsimp only [S]; omega
    have hb : 2 * u.length + 2 * (v.length + 2 + (wU.length + 2 + 0)) + 2 * (0 + u.length * (2 + 1)) +
        3 * (2 + 1) + 16 ≤ 10 * S := by dsimp only [S]; omega
    have hmul := Nat.mul_le_mul ha hb
    rw [show S * (10 * S) = 10 * S ^ 2 by ring] at hmul; omega
  have ht3_b : t3 ≤ 20 * S := by
    simp only [fieldsCost, flatMap_pair_length, List.length_singleton] at ht3; dsimp only [S]; omega
  have ht4_b : t4 ≤ 30 * S ^ 2 := by
    rw [hmax] at ht4; simp only [fieldsCost, encField_length] at ht4
    have ha : v.length + 1 ≤ S := by dsimp only [S]; omega
    have hb : 2 * v.length + 2 * (wU.length + 2 + 0) + 2 * (2 * u.length + 1 + v.length * (2 + 1)) +
        3 * (2 + 1) + 16 ≤ 12 * S := by dsimp only [S]; omega
    have hmul := Nat.mul_le_mul ha hb
    rw [show S * (12 * S) = 12 * S ^ 2 by ring] at hmul; omega
  have ht5_b : t5 ≤ 30 * S := by
    simp only [fieldsCost, List.length_append, encField_length, flatMap_pair_length,
      List.length_cons, List.length_nil] at ht5
    dsimp only [S]; omega
  refine ⟨t1 + (t2 + (t3 + (t4 + t5))), M5, by omega, execComp e1 (execComp e2 (execComp e3 (execComp e4 e5)))⟩

attribute [irreducible] eqWordsPackBlock

private theorem eqWordsFin_bound (S U t1 t2 t3 t4 stf_len rest_len eq_len fc_ws5 : Nat)
    (hS1 : 1 ≤ S) (hU : U ≤ S) (hstf : stf_len ≤ 4) (hrest : rest_len ≤ 2) (heq : eq_len ≤ 1)
    (ht1 : t1 ≤ S * (5000000 * (4 * S) ^ 3 + 4 * U + 12) + 2 * (2 * S) + 4)
    (ht2 : t2 ≤ 10 * (stf_len + 1) * (1 + 1) * (4 * S))
    (ht3 : t3 ≤ 10 * (rest_len + 1) * (1 + 1) * (4 * S))
    (ht4 : t4 ≤ 40 * (fc_ws5 + eq_len + 10) ^ 3)
    (hfc : fc_ws5 + eq_len + 10 ≤ 4 * S) :
    t1 + (t2 + (t3 + t4)) ≤ 400000000 * S ^ 4 := by
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS13 : S ≤ S ^ 3 := Nat.le_trans hS_sq (by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ hS1)
  have hS2_4 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS3_4 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS1_4 : S ≤ S ^ 4 := Nat.le_trans hS_sq hS2_4
  have h4cu : (4 * S) ^ 3 = 64 * S ^ 3 := by rw [Nat.mul_pow]
  have h1 : t1 ≤ 330000000 * S ^ 4 := by
    have hst : 5000000 * (4 * S) ^ 3 + 4 * U + 12 ≤ 325000000 * S ^ 3 := by omega
    have hm := Nat.mul_le_mul_left S hst
    rw [show S * (325000000 * S ^ 3) = 325000000 * S ^ 4 by ring] at hm
    omega
  have h2 : t2 ≤ 2000 * S ^ 2 := by
    have ha : 10 * (stf_len + 1) * (1 + 1) ≤ 100 := by omega
    have hm := Nat.mul_le_mul_right (4 * S) ha
    omega
  have h3 : t3 ≤ 2000 * S ^ 2 := by
    have ha : 10 * (rest_len + 1) * (1 + 1) ≤ 60 := by omega
    have hm := Nat.mul_le_mul_right (4 * S) ha
    omega
  have h4 : t4 ≤ 40000 * S ^ 3 := by
    have hcu := Nat.pow_le_pow_left hfc 3
    rw [Nat.mul_pow, show (4 : Nat) ^ 3 = 64 from rfl] at hcu
    omega
  omega

/-- Run comparison wheel and drop prefix fields `[u, v, wU, st] ↦ [if u == v then [true] else []]`. -/
private def eqWordsFinBlock : Block 1 :=
  (acrossFields1_irred 2 (runWheel eqWordsStepBlock)).seq
    ((pushTrans1 restNatBinStep 3 0).seq
      ((pushTrans1 restNatBinStep 4 0).seq
        (dropPrefixFields 5)))

private theorem eqWordsFinBlock_len_pos : 0 < eqWordsFinBlock.len := by
  simp [eqWordsFinBlock, acrossFields1_irred_len_pos]

private theorem eqWordsFinBlock_exec {p : Program} (u v : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqWordsFinBlock p base exits) (L : List Symbol) (M : Nat) :
    let wU := List.replicate (u.length + v.length + 1) true
    let out : Word := if u == v then [true] else []
    ∃ t M', t ≤ 400000000 * (u.length + v.length + 10) ^ 4 ∧
      Executes (step p) (base, L, none, encodeFields [u, v, wU, encField u ++ encField v ++ [true]] ++ blanks M)
        t (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  dsimp only
  set U := u.length + v.length + 1
  set wU := List.replicate U true
  set S := u.length + v.length + 10
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS2_4 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have hS3_4 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  unfold eqWordsFinBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := sl h.seq_right.seq_right
  have i4 := h.seq_right.seq_right.seq_right
  let Rel : Nat → List Symbol → Prop := fun j R =>
    ∃ M_r, R = encodeFields [encField (u.drop j) ++ encField (v.drop j) ++ eqProg j u v] ++ blanks M_r
  have hS_st : ∀ j, fieldsCost [encField (u.drop j) ++ encField (v.drop j) ++ eqProg j u v] + 10 ≤ 4 * S := by
    intro j
    have h1 : (u.drop j).length ≤ u.length := by simp
    have h2 : (v.drop j).length ≤ v.length := by simp
    have h3 := eqProg_len j u v
    simp only [fieldsCost, List.length_append, encField_length]; dsimp only [S]; omega
  obtain ⟨t1, R1, ht1, ⟨M1, rfl⟩, e1⟩ := acrossFields1_irred_exec [u, v] i1
    (L := L) (R := encodeFields [wU] ++ (encodeFields [encField u ++ encField v ++ [true]] ++ blanks M))
    (P := fun R' => ∃ M', R' = encodeFields [wU] ++
      (encodeFields [encField (u.drop U) ++ encField (v.drop U) ++ eqProg U u v] ++ blanks M'))
    (Bnd := S * (5000000 * (4 * S) ^ 3 + 4 * U + 12))
    (fun {bW eW} hiW => by
      obtain ⟨tw, Rf, htw, ⟨Mw, rfl⟩, exw⟩ := runWheel_exec U Rel (5000000 * (4 * S) ^ 3)
        (fun j {bI eI} _ hiI L' R_in ⟨Mr, hRin⟩ => by
          subst hRin
          obtain ⟨ts, Ms, hts, hex⟩ := eqWordsStepBlock_exec (u.drop j) (v.drop j) (eqProg j u v) hiI L' Mr
          have hts_b : ts ≤ 5000000 * (4 * S) ^ 3 :=
            Nat.le_trans hts (Nat.mul_le_mul_left 5000000 (Nat.pow_le_pow_left (hS_st j) 3))
          rw [tail_drop u j, tail_drop v j] at hex
          rw [entry_of_pos eqWordsStepBlock_len_pos]
          have hex' : Executes (step p)
              (bI, L', none,
                encodeFields [encField (u.drop j) ++ encField (v.drop j) ++ eqProg j u v] ++ blanks Mr)
              ts (eI 0, L', none,
                encodeFields [encField (u.drop (j + 1)) ++
                  encField (v.drop (j + 1)) ++ eqProg (j + 1) u v] ++ blanks Ms) :=
            hex
          exact ⟨ts, _, hts_b, ⟨Ms, rfl⟩, hex'⟩)
        hiW (leftStack [u, v] L) (encodeFields [encField u ++ encField v ++ [true]] ++ blanks M) ⟨M, rfl⟩
      have hU1 : U + 1 ≤ S := by dsimp only [U, S]; omega
      have htw' : tw ≤ S * (5000000 * (4 * S) ^ 3 + 4 * U + 12) :=
        Nat.le_trans htw (Nat.mul_le_mul_right _ hU1)
      have hpos : 0 < (runWheel eqWordsStepBlock).len := by simp [runWheel_len]
      rw [entry_of_pos hpos]
      exact ⟨tw, _, htw', ⟨Mw, rfl⟩, exw⟩)
  rw [exits1_app, entry_seq, entry_of_pos (pushTrans1_len_pos restNatBinStep 3 0)] at e1
  have he1_in : encodeFields [u, v] ++ (encodeFields [wU] ++
      (encodeFields [encField u ++ encField v ++ [true]] ++ blanks M)) =
      encodeFields [u, v, wU, encField u ++ encField v ++ [true]] ++ blanks M := by
    rw [show [u, v, wU, encField u ++ encField v ++ [true]] =
      [u, v] ++ [wU] ++ [encField u ++ encField v ++ [true]] from rfl,
      encodeFields_append, encodeFields_append]
    simp only [List.append_assoc]
  have he1_out : encodeFields [u, v] ++ (encodeFields [wU] ++
      (encodeFields [encField (u.drop U) ++ encField (v.drop U) ++ eqProg U u v] ++ blanks M1)) =
      encodeFields [u, v, wU, encField (u.drop U) ++ encField (v.drop U) ++ eqProg U u v] ++ blanks M1 := by
    rw [show [u, v, wU, encField (u.drop U) ++ encField (v.drop U) ++ eqProg U u v] =
      [u, v] ++ [wU] ++ [encField (u.drop U) ++ encField (v.drop U) ++ eqProg U u v] from rfl,
      encodeFields_append, encodeFields_append]
    simp only [List.append_assoc]
  rw [he1_in, he1_out] at e1
  have huU : u.drop U = [] := List.drop_eq_nil_of_le (by dsimp only [U]; omega)
  have hvU : v.drop U = [] := List.drop_eq_nil_of_le (by dsimp only [U]; omega)
  have htakeU : eqProg U u v = if u == v then [true] else [] := by
    have hu_tk : u.take U = u := List.take_of_length_le (by dsimp only [U]; omega)
    have hv_tk : v.take U = v := List.take_of_length_le (by dsimp only [U]; omega)
    have hiff := eqProg_eq_true U u v
    rw [hu_tk, hv_tk] at hiff
    by_cases heq : u = v
    · have hb : (u == v) = true := beq_iff_eq.mpr heq
      simp only [hb, ↓reduceIte]; exact hiff.mpr heq
    · have hb : (u == v) = false := beq_false_of_ne heq
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rcases eqProg_cases U u v with htrue | hnil
      · exact absurd (hiff.mp htrue) heq
      · exact hnil
  set st_f := encField (u.drop U) ++ encField (v.drop U) ++ eqProg U u v
  have hmR : ∀ (s : Fin 3) (b : Bool), (restNatBinStep s b).2.length ≤ 1 := by
    intro s b; unfold restNatBinStep; split_ifs <;> simp
  obtain ⟨t2, M2, ht2, e2⟩ := pushTrans1_exec (by decide : 0 < 3) restNatBinStep hmR [u, v, wU] [] st_f i2 L M1
  have he2_r : (st_f.foldl (streamFoldStep restNatBinStep) (⟨0, by decide⟩, [])).2 =
      encField (v.drop U) ++ eqProg U u v := by
    change (st_f.foldl (streamFoldStep restNatBinStep) (0, [])).2 = _
    dsimp only [st_f]; rw [List.append_assoc, foldl_restNatBinStep_word]; rfl
  rw [he2_r] at e2
  rw [exits1_app, entry_seq, entry_of_pos (pushTrans1_len_pos restNatBinStep 4 0)] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := pushTrans1_exec (by decide : 0 < 3) restNatBinStep hmR
    [u, v, wU, st_f] [] (encField (v.drop U) ++ eqProg U u v) i3 L M2
  have he3_r : ((encField (v.drop U) ++ eqProg U u v).foldl (streamFoldStep restNatBinStep)
      (⟨0, by decide⟩, [])).2 = eqProg U u v := by
    change ((encField (v.drop U) ++ eqProg U u v).foldl (streamFoldStep restNatBinStep) (0, [])).2 = _
    rw [foldl_restNatBinStep_word]; rfl
  rw [he3_r] at e3
  rw [exits1_app, entry_of_pos (dropPrefixFields_len_pos 5)] at e3
  simp only [List.cons_append, List.nil_append] at e2 e3 ht2 ht3
  set ws5 := [u, v, wU, st_f, encField (v.drop U) ++ eqProg U u v]
  obtain ⟨t4, M4, ht4, e4⟩ := dropPrefixFields_anyL_exec 5 ws5 rfl (eqProg U u v) i4 L M3
  have he4_start : encodeFields (ws5 ++ [eqProg U u v]) =
      encodeFields [u, v, wU, st_f, encField (v.drop U) ++ eqProg U u v, eqProg U u v] := rfl
  rw [he4_start] at e4
  have hstf_le : st_f.length ≤ 4 := by
    have := eqProg_len U u v
    simp only [st_f, huU, hvU, encField, List.flatMap_nil, List.nil_append, List.length_append,
      List.length_singleton]; omega
  have hS_stf : (encField (v.drop U) ++ eqProg U u v).length ≤ 2 := by
    have := eqProg_len U u v
    simp only [hvU, encField, List.flatMap_nil, List.nil_append, List.length_append, List.length_singleton]; omega
  have hU_S : U ≤ S := by dsimp only [U, S]; omega
  have ht1_fc : 2 * fieldsCost [u, v] ≤ 4 * S := by simp only [fieldsCost]; dsimp only [S]; omega
  have ht1' : t1 ≤ S * (5000000 * (4 * S) ^ 3 + 4 * U + 12) + 2 * (2 * S) + 4 := by omega
  have ht2' : t2 ≤ 10 * (st_f.length + 1) * (1 + 1) * (4 * S) := by
    have h2 : fieldsCost [u, v, wU, st_f] + (1 + 1) + 10 ≤ 4 * S := by
      simp only [fieldsCost, wU, List.length_replicate]; dsimp only [S]; omega
    exact Nat.le_trans ht2 (Nat.mul_le_mul_left _ h2)
  have ht3' : t3 ≤ 10 * ((encField (v.drop U) ++ eqProg U u v).length + 1) * (1 + 1) * (4 * S) := by
    have h2 : fieldsCost [u, v, wU, st_f, encField (v.drop U) ++ eqProg U u v] + (1 + 1) + 10 ≤ 4 * S := by
      simp only [fieldsCost, wU, List.length_replicate]; dsimp only [S]; omega
    exact Nat.le_trans ht3 (Nat.mul_le_mul_left _ h2)
  have hfc4 : fieldsCost ws5 + (eqProg U u v).length + 10 ≤ 4 * S := by
    have := eqProg_len U u v
    simp only [ws5, fieldsCost, wU, List.length_replicate]; dsimp only [S]; omega
  have hbd := eqWordsFin_bound S U t1 t2 t3 t4 st_f.length (encField (v.drop U) ++ eqProg U u v).length
    (eqProg U u v).length (fieldsCost ws5) hS1 hU_S hstf_le hS_stf (eqProg_len U u v)
    ht1' ht2' ht3' ht4 hfc4
  refine ⟨(t1 + t2 + t3) + t4, M4, by rw [Nat.add_assoc, Nat.add_assoc]; exact hbd, ?_⟩
  rw [← htakeU]
  have e12 := execComp e1 e2
  have e123 := execComp e12 e3
  exact execComp e123 e4

attribute [irreducible] eqWordsFinBlock

/-- Word-equality test `[u, v] ↦ [if u == v then [true] else []]`. -/
def eqWordsBlock : Block 1 :=
  eqWordsCounterBlock.seq (eqWordsPackBlock.seq eqWordsFinBlock)

/-- Strictly positive code length of `eqWordsBlock`. -/
theorem eqWordsBlock_len_pos : 0 < eqWordsBlock.len := by
  simp [eqWordsBlock, eqWordsCounterBlock_len_pos]

/-- Execution specification for `eqWordsBlock` returning `[true]` iff `u == v`. -/
theorem eqWordsBlock_exec {p : Program} (u v : Word)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : Installed eqWordsBlock p base exits) (L : List Symbol) (M : Nat) :
    let out : Word := if u == v then [true] else []
    ∃ t M', t ≤ 600000000 * (u.length + v.length + 10) ^ 4 ∧
      Executes (step p) (base, L, none, encodeFields [u, v] ++ blanks M)
        t (exits 0, L, none, encodeFields [out] ++ blanks M') := by
  dsimp only
  set S := u.length + v.length + 10
  have hS1 : 1 ≤ S := by dsimp only [S]; omega
  have hS_sq : S ≤ S ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) S
  have hS2_4 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  unfold eqWordsBlock at h
  have i1 := sl h; have i2 := sl h.seq_right; have i3 := h.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := eqWordsCounterBlock_exec u v i1 L M
  rw [exits1_app, entry_seq, entry_of_pos eqWordsPackBlock_len_pos] at e1
  obtain ⟨t2, M2, ht2, e2⟩ := eqWordsPackBlock_exec u v (List.replicate (u.length + v.length + 1) true)
    (by simp) i2 L M1
  rw [exits1_app, entry_of_pos eqWordsFinBlock_len_pos] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := eqWordsFinBlock_exec u v i3 L M2
  change t1 ≤ 100 * S ^ 2 at ht1
  change t2 ≤ 150 * S ^ 2 at ht2
  change t3 ≤ 400000000 * S ^ 4 at ht3
  exact ⟨t1 + (t2 + t3), M3, by omega, execComp e1 (execComp e2 e3)⟩

attribute [irreducible] eqWordsBlock

end PNP.BinarySATCodecBridge

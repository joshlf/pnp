/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Encodable.Basic
import Mathlib.Logic.Equiv.List
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Impagliazzo–Tardos (1989): Block-Oracle Query Model and Combinatorial Hiding Core

This module establishes the machine-level, decision-tree, and query-adversary foundations for our
formalization of Russell Impagliazzo and Gábor Tardos, *"Decision versus search problems in
super-polynomial time"*, *30th Annual Symposium on Foundations of Computer Science (FOCS '89)*,
pp. 222–227, 1989 (`doi:10.1109/sfcs.1989.63482`).

## Main Components

1. **Binary Words, Self-Delimiting Pairing, and Time Bounds (Section 1).**
   Binary words (`Word := List Bool`), oracles (`Oracle := Word → Bool`), fixed-length search
   domains (`allWords`, `wordToFin`, `finToWord`), self-delimiting pairing (`pairWord`,
   `unpairWord`, `fstWord`, `sndWord`), unary encoding (`unary`), and explicit resource bounds
   (`PolyBound`, `QuasiPolyBound`, `DominatedBy`).
2. **Concrete Clocked Oracle Machine & Relativized Search/Decision Classes (Section 2).**
   A countable syntactic clocked oracle program language `OracleProg` with elementary string
   operations (`PrimOp`), direct oracle queries, sequential composition, pairing, branching, and
   bounded iteration. Proves exact step/query accounting (`runProg_steps_le_fuel`,
   `runProg_queries_le_steps`, `runProg_queries_le_fuel`), fuel monotonicity (`runProg_fuel_mono`),
   and oracle congruence (`runProg_oracle_congr`), defining concrete relativized complexity classes
   `InDTIMERel`, `InNTIMERel`, `InPRel`, `InNPRel`, `NPRelationRel`, `DecidesRelationDomain`, and
   `SearchProblemRel`.
3. **Adaptive Decision Trees and Leaf / Path-Support Bounds (Section 3).**
   Concrete binary decision trees (`OracleQueryTree`) with depth, leaf count, and support-size
   bounds: every depth-`d` tree has at most `2 ^ d` leaves (`it89_decision_tree_leaves_bound`),
   queries at most `d` coordinates along every path (`it89_decision_tree_support_bound`), and
   depends solely on its queried trace (`it89_decision_tree_eval_congr`).
4. **Block-Oracle Game, Width-`w` `NP`-Decision Queries, and Combinatorial Hiding Lemma
   (Section 4).**
   Models single-needle block instances (`PlantedWitness`, `BlockInstance`, `needleOracle`)
   alongside syntactic width-`w` `DNF` (`DNFQuery N w`) and `CNF` (`CNFQuery N w`) decision
   queries and the unified `BlockDecisionQuery N w` / `BlockDecisionOracle` interface (canonically
   instantiated by all-false-satisfiable width-`w` `DNF` queries, bounded-clause width-`w` `DNF`
   queries, all-false-falsified width-`w` `CNF` queries, small-cut queries, and the promise-total
   needle-existence decision query). Constructs an explicit stateful adversary (`runAdversary`)
   against any adaptive hybrid searcher (`HybridSearchTree N w`, `QueryBudget`) making `T` direct
   queries and `q` width-`w` `NP`-decision queries, proving:
   - `it89_single_needle_hiding_lemma`: at most `T + q * w` coordinates are revealed or ruled out,
     leaving at least `N - (T + q * w)` untouched, indistinguishable needle positions;
   - `it89_block_search_query_lower_bound`: any deterministic searcher solving single-needle search
     requires `T + q * w + 1 ≥ N`, and any certified searcher distinguishing empty from planted
     block instances requires `T + q * w ≥ N`.
-/

set_option autoImplicit false

namespace PNP.IT89

/-! ## Section 1: Binary Words, Pairing, and Fixed-Length Word Bijections -/

/-- A binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle is a total Boolean predicate on binary words. -/
abbrev Oracle := Word → Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- Exhaustive list of all `2 ^ n` binary words of exact length `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- `allWords n` contains exactly `2 ^ n` words. -/
theorem allWords_length (n : Nat) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allWords, List.length_append, List.length_map, ih, Nat.pow_succ, Nat.mul_two]

/-- A word belongs to `allWords n` iff its length equals `n`. -/
theorem mem_allWords_iff (n : Nat) (w : Word) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [allWords, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
      cases w with
      | nil => simp [allWords]
      | cons b bs => cases b <;> simp [allWords, ih]

/-- `allWords n` has no duplicate words. -/
theorem allWords_nodup (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      rw [allWords, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx y hy hxy
      rcases List.mem_map.mp hx with ⟨u, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨v, _, rfl⟩
      exact Bool.noConfusion (List.cons.inj hxy).1

/-- Decode a binary word into a natural number (little-endian). -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Encode a natural number into `n` little-endian bits. -/
def natToBits : Nat → Nat → Word
  | 0, _ => []
  | n + 1, k => decide (k % 2 = 1) :: natToBits n (k / 2)

/-- `natToBits n k` always has length `n`. -/
@[simp] theorem natToBits_length (n k : Nat) : (natToBits n k).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [natToBits, ih]

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      cases b <;> simp only [bitsToNat, List.length_cons, Nat.pow_succ, ↓reduceIte,
        Bool.false_eq_true] <;> omega

/-- `natToBits` is a left inverse of `bitsToNat` at exact length `w.length`. -/
theorem natToBits_bitsToNat (w : Word) : natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b
      · have hmod : (0 + 2 * bitsToNat bs) % 2 = 0 := by omega
        have hdiv : (0 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        simp only [List.length_cons, bitsToNat, natToBits, Bool.false_eq_true, ↓reduceIte,
          hmod, hdiv]
        exact congrArg (false :: ·) ih
      · have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
        have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
        simp only [List.length_cons, bitsToNat, natToBits, ↓reduceIte, hmod, hdiv, decide_true]
        exact congrArg (true :: ·) ih

/-- `bitsToNat` is a left inverse of `natToBits n` for `k < 2 ^ n`. -/
theorem bitsToNat_natToBits (n k : Nat) (hk : k < 2 ^ n) :
    bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero =>
      simp only [Nat.pow_zero] at hk
      have hk0 : k = 0 := by omega
      subst hk0; rfl
  | succ n ih =>
      have hk' : k / 2 < 2 ^ n := by
        rw [Nat.pow_succ] at hk
        omega
      simp only [natToBits, bitsToNat, ih (k / 2) hk']
      by_cases hpar : k % 2 = 1
      · simp [hpar]; omega
      · simp [hpar]; omega

/-- Map a length-`n` word to its canonical index in `Fin (2 ^ n)`. -/
def wordToFin (n : Nat) (w : Word) (hw : w.length = n) : Fin (2 ^ n) :=
  ⟨bitsToNat w, hw ▸ bitsToNat_lt w⟩

/-- Map an index in `Fin (2 ^ n)` to its canonical length-`n` binary word. -/
def finToWord (n : Nat) (i : Fin (2 ^ n)) : Word :=
  natToBits n i.val

/-- `finToWord n i` has length `n`. -/
@[simp] theorem finToWord_length (n : Nat) (i : Fin (2 ^ n)) : (finToWord n i).length = n :=
  natToBits_length n i.val

/-- `wordToFin` is a left inverse to `finToWord`. -/
@[simp] theorem wordToFin_finToWord (n : Nat) (i : Fin (2 ^ n)) :
    wordToFin n (finToWord n i) (finToWord_length n i) = i := by
  apply Fin.ext
  exact bitsToNat_natToBits n i.val i.isLt

/-- `finToWord` is a left inverse to `wordToFin`. -/
@[simp] theorem finToWord_wordToFin (n : Nat) (w : Word) (hw : w.length = n) :
    finToWord n (wordToFin n w hw) = w := by
  subst hw
  exact natToBits_bitsToNat w

/-- `finToWord n` is injective on `Fin (2 ^ n)`. -/
theorem finToWord_injective (n : Nat) : Function.Injective (finToWord n) := by
  intro i j hij
  have := congrArg bitsToNat hij
  rw [finToWord, finToWord, bitsToNat_natToBits n i.val i.isLt,
    bitsToNat_natToBits n j.val j.isLt] at this
  exact Fin.ext this

/-- Double each bit of a word to form a prefix-free self-delimiting encoding. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => b :: b :: doubleBits bs

/-- Self-delimiting pairing of two words: `doubleBits u ++ [false, true] ++ v`. -/
def pairWord (u v : Word) : Word :=
  doubleBits u ++ [false, true] ++ v

/-- Decode the first component of a self-delimiting `pairWord` encoding. -/
def unpairWordAux : Word → Word → Option (Word × Word)
  | acc, false :: false :: rest => unpairWordAux (false :: acc) rest
  | acc, true :: true :: rest => unpairWordAux (true :: acc) rest
  | acc, false :: true :: rest => some (acc.reverse, rest)
  | _, _ => none

/-- Exact inverse decoder for `pairWord`. -/
def unpairWord (w : Word) : Option (Word × Word) :=
  unpairWordAux [] w

private theorem unpairWordAux_doubleBits (acc u v : Word) :
    unpairWordAux acc (doubleBits u ++ [false, true] ++ v) = some (acc.reverse ++ u, v) := by
  induction u generalizing acc with
  | nil => simp [doubleBits, unpairWordAux]
  | cons b bs ih =>
      cases b <;> simp only [doubleBits, List.cons_append, unpairWordAux]
      · simpa [List.reverse_cons, List.append_assoc] using ih (false :: acc)
      · simpa [List.reverse_cons, List.append_assoc] using ih (true :: acc)

/-- `unpairWord` is an exact left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = some (u, v) := by
  simpa [unpairWord, pairWord] using unpairWordAux_doubleBits [] u v

/-- Length of `doubleBits u` is `2 * u.length`. -/
@[simp] theorem doubleBits_length (u : Word) : (doubleBits u).length = 2 * u.length := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]; omega

/-- Length of `pairWord u v` is `2 * u.length + v.length + 2`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + v.length + 2 := by
  simp [pairWord, List.length_append, doubleBits_length]; omega

/-- First projection of a paired word (defaults to `[]` on malformed input). -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (u, _) => u
  | none => []

/-- Second projection of a paired word (defaults to `[]` on malformed input). -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, v) => v
  | none => []

/-- `fstWord (pairWord u v) = u`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  simp [fstWord]

/-- `sndWord (pairWord u v) = v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  simp [sndWord]

/-- Unary string of `n` `true` bits (`1^n`). -/
def unary (n : Nat) : Word := List.replicate n true

/-- Length of `unary n` is `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := List.length_replicate

/-- A word consists entirely of `true` bits iff it equals `unary x.length`. -/
theorem all_id_iff_eq_unary (x : Word) : x.all id = true ↔ x = unary x.length := by
  induction x with
  | nil => simp [unary]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [List.all_cons, id_eq, Bool.false_and, Bool.false_eq_true, false_iff]
          intro h
          have hhead := congrArg List.head? h
          simp [unary, List.replicate_succ] at hhead
      | true =>
          simp only [List.all_cons, id_eq, Bool.true_and, ih, List.length_cons, unary,
            List.replicate_succ, List.cons.injEq, true_and]

/-- A natural-number time bound `T : Nat → Nat` is polynomially bounded. -/
def PolyBound (T : Nat → Nat) : Prop :=
  ∃ c k : Nat, ∀ n : Nat, T n ≤ c * (n + 1) ^ k + c

/-- A natural-number time bound `T : Nat → Nat` is quasi-polynomially bounded (`n^{O(log n)}`). -/
def QuasiPolyBound (T : Nat → Nat) : Prop :=
  ∃ c : Nat, ∀ n : Nat, T n ≤ (n + 2) ^ (c * (Nat.log 2 (n + 2) + 1))

/-- Eventual domination `T n ≤ B n` for all sufficiently large `n`. -/
def DominatedBy (T B : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, T n ≤ B n

/-! ## Section 2: Concrete Clocked Oracle Machine & Relativized Complexity Classes -/

/-- Elementary query-free word transformations available in `OracleProg`. -/
inductive PrimOp where
  | id
  | const (w : Word)
  | consBit (b : Bool)
  | snocBit (b : Bool)
  | tail
  | headBit
  | isEmpty
  | isUnary
  | lengthUnary
  | fst
  | snd
  | flipBit
  | eqWord
  | eqLen
  | andBit
  deriving DecidableEq, Repr, Encodable

/-- Execute a `PrimOp` on a binary word. -/
def evalPrimOp : PrimOp → Word → Word
  | .id, x => x
  | .const w, _ => w
  | .consBit b, x => b :: x
  | .snocBit b, x => x ++ [b]
  | .tail, x => x.tail
  | .headBit, x => [x.headD false]
  | .isEmpty, x => [x.isEmpty]
  | .isUnary, x => [x.all id]
  | .lengthUnary, x => unary x.length
  | .fst, x => fstWord x
  | .snd, x => sndWord x
  | .flipBit, x => [!x.headD false]
  | .eqWord, x => [decide (fstWord x = sndWord x)]
  | .eqLen, x => [decide ((fstWord x).length = (sndWord x).length)]
  | .andBit, x => [(fstWord x).headD false && (sndWord x).headD false]

/-- Countable syntactic language of clocked deterministic oracle programs (`OracleProg`).
Every instruction charges at least `1` step; oracle queries `query` charge `1` step and append
the queried word to the recorded transcript. -/
inductive OracleProg where
  | prim (op : PrimOp)
  | query
  | seq (p q : OracleProg)
  | pair (p q : OracleProg)
  | ite (cond thenP elseP : OracleProg)
  | loop (count : OracleProg) (body : OracleProg)
  deriving DecidableEq, Repr, Encodable

/-- Result of a clocked execution of an `OracleProg` against an oracle `O`.
Fields: `output` (output word), `steps` (steps consumed `≤ fuel`), `queries` (oracle query log),
and `halted` (whether execution finished within fuel). -/
structure RunResult where
  output : Word
  steps : Nat
  queries : List Word
  halted : Bool
  deriving DecidableEq, Repr

/-- Clocked operational semantics for `OracleProg` against an oracle `O`. -/
def runProg (O : Oracle) : Nat → OracleProg → Word → RunResult
  | 0, _, _ => ⟨[], 0, [], false⟩
  | _ + 1, .prim op, x => ⟨evalPrimOp op x, 1, [], true⟩
  | _ + 1, .query, x => ⟨[O x], 1, [x], true⟩
  | fuel + 1, .seq p q, x =>
      let r₁ := runProg O fuel p x
      if !r₁.halted then
        ⟨[], r₁.steps + 1, r₁.queries, false⟩
      else
        let r₂ := runProg O (fuel - r₁.steps) q r₁.output
        ⟨r₂.output, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, r₂.halted⟩
  | fuel + 1, .pair p q, x =>
      let r₁ := runProg O fuel p x
      if !r₁.halted then
        ⟨[], r₁.steps + 1, r₁.queries, false⟩
      else
        let r₂ := runProg O (fuel - r₁.steps) q x
        ⟨pairWord r₁.output r₂.output, r₁.steps + r₂.steps + 1,
          r₁.queries ++ r₂.queries, r₂.halted⟩
  | fuel + 1, .ite c t e, x =>
      let r₁ := runProg O fuel c x
      if !r₁.halted then
        ⟨[], r₁.steps + 1, r₁.queries, false⟩
      else
        let branch := if r₁.output.headD false then t else e
        let r₂ := runProg O (fuel - r₁.steps) branch x
        ⟨r₂.output, r₁.steps + r₂.steps + 1, r₁.queries ++ r₂.queries, r₂.halted⟩
  | fuel + 1, .loop cnt body, x =>
      let r₀ := runProg O fuel cnt x
      if !r₀.halted then
        ⟨[], r₀.steps + 1, r₀.queries, false⟩
      else
        let rec iter (rem : Nat) : Nat → Word → RunResult
          | 0, acc => ⟨acc, 0, [], true⟩
          | k + 1, acc =>
              if rem = 0 then ⟨[], 0, [], false⟩
              else
                let rb := runProg O (rem - 1) body acc
                if !rb.halted then
                  ⟨[], rb.steps + 1, rb.queries, false⟩
                else
                  let rr := iter (rem - 1 - rb.steps) k rb.output
                  ⟨rr.output, rb.steps + rr.steps + 1, rb.queries ++ rr.queries, rr.halted⟩
        let rIter := iter (fuel - r₀.steps) r₀.output.length x
        ⟨rIter.output, r₀.steps + rIter.steps + 1, r₀.queries ++ rIter.queries, rIter.halted⟩

private theorem runProg_iter_bounded (O : Oracle) (fuel : Nat) (body : OracleProg)
    (hbody : ∀ f' ≤ fuel, ∀ y,
      (runProg O f' body y).steps ≤ f' ∧
      (runProg O f' body y).queries.length ≤ (runProg O f' body y).steps)
    (rem : Nat) (hrem : rem ≤ fuel) (k : Nat) (acc : Word) :
    (runProg.iter O body rem k acc).steps ≤ rem ∧
    (runProg.iter O body rem k acc).queries.length ≤ (runProg.iter O body rem k acc).steps := by
  induction k generalizing rem acc with
  | zero => simp [runProg.iter]
  | succ k ih =>
      unfold runProg.iter
      split
      · simp
      · next hnz =>
        have hrem1 : rem - 1 ≤ fuel := by omega
        have hb := hbody (rem - 1) hrem1 acc
        dsimp only
        split
        · simp only
          exact ⟨by omega, by omega⟩
        · have hsub : rem - 1 - (runProg O (rem - 1) body acc).steps ≤ fuel := by omega
          have hr := ih (rem - 1 - (runProg O (rem - 1) body acc).steps) hsub
            (runProg O (rem - 1) body acc).output
          simp only [List.length_append]
          exact ⟨by omega, by omega⟩

/-- Every clocked run of `OracleProg` obeys `steps ≤ fuel` and `queries.length ≤ steps`. -/
theorem runProg_bounded (O : Oracle) (fuel : Nat) (p : OracleProg) (x : Word) :
    (runProg O fuel p x).steps ≤ fuel ∧
    (runProg O fuel p x).queries.length ≤ (runProg O fuel p x).steps := by
  induction fuel using Nat.strongRecOn generalizing p x with
  | ind fuel ih =>
      cases fuel with
      | zero => simp [runProg]
      | succ fuel =>
          cases p with
          | prim op => simp [runProg]
          | query => simp [runProg]
          | seq p q =>
              have h1 := ih fuel (Nat.lt_succ_self _) p x
              simp only [runProg]
              split
              · simp only
                exact ⟨by omega, by omega⟩
              · have h2 := ih (fuel - (runProg O fuel p x).steps) (by omega) q
                  (runProg O fuel p x).output
                simp only [List.length_append]
                exact ⟨by omega, by omega⟩
          | pair p q =>
              have h1 := ih fuel (Nat.lt_succ_self _) p x
              simp only [runProg]
              split
              · simp only
                exact ⟨by omega, by omega⟩
              · have h2 := ih (fuel - (runProg O fuel p x).steps) (by omega) q x
                simp only [List.length_append]
                exact ⟨by omega, by omega⟩
          | ite c t e =>
              have h1 := ih fuel (Nat.lt_succ_self _) c x
              simp only [runProg]
              split
              · simp only
                exact ⟨by omega, by omega⟩
              · have h2 := ih (fuel - (runProg O fuel c x).steps) (by omega)
                  (if (runProg O fuel c x).output.headD false then t else e) x
                simp only [List.length_append]
                exact ⟨by omega, by omega⟩
          | loop cnt body =>
              have h0 := ih fuel (Nat.lt_succ_self _) cnt x
              simp only [runProg]
              split
              · simp only
                exact ⟨by omega, by omega⟩
              · have hiter := runProg_iter_bounded O fuel body
                  (fun f' hf' y => ih f' (by omega) body y)
                  (fuel - (runProg O fuel cnt x).steps) (by omega)
                  (runProg O fuel cnt x).output.length x
                simp only [List.length_append]
                exact ⟨by omega, by omega⟩

/-- The number of steps consumed by `runProg` never exceeds its `fuel`. -/
theorem runProg_steps_le_fuel (O : Oracle) (fuel : Nat) (p : OracleProg) (x : Word) :
    (runProg O fuel p x).steps ≤ fuel :=
  (runProg_bounded O fuel p x).1

/-- The number of oracle queries issued by `runProg` never exceeds `steps`. -/
theorem runProg_queries_le_steps (O : Oracle) (fuel : Nat) (p : OracleProg) (x : Word) :
    (runProg O fuel p x).queries.length ≤ (runProg O fuel p x).steps :=
  (runProg_bounded O fuel p x).2

/-- The number of oracle queries issued by `runProg` never exceeds `fuel`. -/
theorem runProg_queries_le_fuel (O : Oracle) (fuel : Nat) (p : OracleProg) (x : Word) :
    (runProg O fuel p x).queries.length ≤ fuel :=
  Nat.le_trans (runProg_queries_le_steps O fuel p x) (runProg_steps_le_fuel O fuel p x)

private theorem runProg_iter_fuel_mono (O : Oracle) (fuel : Nat) (body : OracleProg)
    (hbody : ∀ f₁ ≤ fuel, ∀ f₂ y, f₁ ≤ f₂ → (runProg O f₁ body y).halted = true →
      runProg O f₂ body y = runProg O f₁ body y)
    (rem₁ rem₂ : Nat) (hrem₁ : rem₁ ≤ fuel) (hle : rem₁ ≤ rem₂) (k : Nat) (acc : Word)
    (hHalt : (runProg.iter O body rem₁ k acc).halted = true) :
    runProg.iter O body rem₂ k acc = runProg.iter O body rem₁ k acc := by
  induction k generalizing rem₁ rem₂ acc with
  | zero => simp [runProg.iter]
  | succ k ih =>
      unfold runProg.iter at hHalt ⊢
      by_cases h0 : rem₁ = 0
      · simp [h0] at hHalt
      · have hnz₂ : rem₂ ≠ 0 := by omega
        simp only [h0, hnz₂, ↓reduceIte] at hHalt ⊢
        have hbHalt : (runProg O (rem₁ - 1) body acc).halted = true := by
          cases hb : (runProg O (rem₁ - 1) body acc).halted
          · simp [hb] at hHalt
          · rfl
        have hbEq : runProg O (rem₂ - 1) body acc = runProg O (rem₁ - 1) body acc :=
          hbody (rem₁ - 1) (by omega) (rem₂ - 1) acc (by omega) hbHalt
        rw [hbEq]
        simp only [hbHalt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHalt ⊢
        have hrEq := ih (rem₁ - 1 - (runProg O (rem₁ - 1) body acc).steps)
          (rem₂ - 1 - (runProg O (rem₁ - 1) body acc).steps)
          (by omega) (by omega) (runProg O (rem₁ - 1) body acc).output hHalt
        rw [hrEq]

/-- **Fuel Monotonicity:** If `runProg O f₁ p x` halts and `f₁ ≤ f₂`, then running with more fuel
`f₂` produces the exact same `RunResult` (same output, steps, queries, and halted flag). -/
theorem runProg_fuel_mono (O : Oracle) {f₁ f₂ : Nat} (p : OracleProg) (x : Word)
    (hle : f₁ ≤ f₂) (hHalt : (runProg O f₁ p x).halted = true) :
    runProg O f₂ p x = runProg O f₁ p x := by
  induction f₁ using Nat.strongRecOn generalizing f₂ p x with
  | ind f₁ ih =>
      cases f₁ with
      | zero => simp [runProg] at hHalt
      | succ f₁ =>
          cases f₂ with
          | zero => omega
          | succ f₂ =>
              have hle' : f₁ ≤ f₂ := by omega
              cases p with
              | prim op => simp [runProg]
              | query => simp [runProg]
              | seq p q =>
                  simp only [runProg] at hHalt ⊢
                  have h1Halt : (runProg O f₁ p x).halted = true := by
                    cases h : (runProg O f₁ p x).halted
                    · simp [h] at hHalt
                    · rfl
                  have h1Eq := ih f₁ (Nat.lt_succ_self _) p x hle' h1Halt
                  rw [h1Eq]
                  simp only [h1Halt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHalt ⊢
                  have h2Eq := ih (f₁ - (runProg O f₁ p x).steps) (by omega)
                    (f₂ := f₂ - (runProg O f₁ p x).steps) q
                    (runProg O f₁ p x).output (by omega) hHalt
                  rw [h2Eq]
              | pair p q =>
                  simp only [runProg] at hHalt ⊢
                  have h1Halt : (runProg O f₁ p x).halted = true := by
                    cases h : (runProg O f₁ p x).halted
                    · simp [h] at hHalt
                    · rfl
                  have h1Eq := ih f₁ (Nat.lt_succ_self _) p x hle' h1Halt
                  rw [h1Eq]
                  simp only [h1Halt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHalt ⊢
                  have h2Eq := ih (f₁ - (runProg O f₁ p x).steps) (by omega)
                    (f₂ := f₂ - (runProg O f₁ p x).steps) q x (by omega) hHalt
                  rw [h2Eq]
              | ite c t e =>
                  simp only [runProg] at hHalt ⊢
                  have h1Halt : (runProg O f₁ c x).halted = true := by
                    cases h : (runProg O f₁ c x).halted
                    · simp [h] at hHalt
                    · rfl
                  have h1Eq := ih f₁ (Nat.lt_succ_self _) c x hle' h1Halt
                  rw [h1Eq]
                  simp only [h1Halt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHalt ⊢
                  have h2Eq := ih (f₁ - (runProg O f₁ c x).steps) (by omega)
                    (f₂ := f₂ - (runProg O f₁ c x).steps)
                    (if (runProg O f₁ c x).output.headD false then t else e) x (by omega) hHalt
                  rw [h2Eq]
              | loop cnt body =>
                  simp only [runProg] at hHalt ⊢
                  have h0Halt : (runProg O f₁ cnt x).halted = true := by
                    cases h : (runProg O f₁ cnt x).halted
                    · simp [h] at hHalt
                    · rfl
                  have h0Eq := ih f₁ (Nat.lt_succ_self _) cnt x hle' h0Halt
                  rw [h0Eq]
                  simp only [h0Halt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hHalt ⊢
                  have hiterEq := runProg_iter_fuel_mono O f₁ body
                    (fun f' hf' f'' y hle'' hh => ih f' (by omega) body y hle'' hh)
                    (f₁ - (runProg O f₁ cnt x).steps) (f₂ - (runProg O f₁ cnt x).steps)
                    (by omega) (by omega) (runProg O f₁ cnt x).output.length x hHalt
                  rw [hiterEq]

private theorem runProg_iter_oracle_congr (O₁ O₂ : Oracle) (fuel : Nat) (body : OracleProg)
    (hbody : ∀ f' ≤ fuel, ∀ y,
      (∀ q ∈ (runProg O₁ f' body y).queries, O₁ q = O₂ q) →
      runProg O₁ f' body y = runProg O₂ f' body y)
    (rem : Nat) (hrem : rem ≤ fuel) (k : Nat) (acc : Word)
    (hEq : ∀ q ∈ (runProg.iter O₁ body rem k acc).queries, O₁ q = O₂ q) :
    runProg.iter O₁ body rem k acc = runProg.iter O₂ body rem k acc := by
  induction k generalizing rem acc with
  | zero => simp [runProg.iter]
  | succ k ih =>
      unfold runProg.iter at hEq ⊢
      by_cases hrem0 : rem = 0
      · simp [hrem0]
      · simp only [hrem0, ↓reduceIte] at hEq ⊢
        have hrem1 : rem - 1 ≤ fuel := by omega
        have hbEq : ∀ q ∈ (runProg O₁ (rem - 1) body acc).queries, O₁ q = O₂ q := by
          intro q hq
          apply hEq q
          split
          · exact hq
          · exact List.mem_append_left _ hq
        have hb := hbody (rem - 1) hrem1 acc hbEq
        rw [hb] at hEq ⊢
        by_cases hhalt : (runProg O₂ (rem - 1) body acc).halted = true
        · simp only [hhalt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
          have hsub : rem - 1 - (runProg O₂ (rem - 1) body acc).steps ≤ fuel := by omega
          have hrEq : ∀ q ∈ (runProg.iter O₁ body
              (rem - 1 - (runProg O₂ (rem - 1) body acc).steps) k
              (runProg O₂ (rem - 1) body acc).output).queries, O₁ q = O₂ q := by
            intro q hq
            exact hEq q (List.mem_append_right _ hq)
          have hr := ih (rem - 1 - (runProg O₂ (rem - 1) body acc).steps) hsub
            (runProg O₂ (rem - 1) body acc).output hrEq
          rw [hr]
        · have hfalse : (runProg O₂ (rem - 1) body acc).halted = false :=
            Bool.eq_false_iff.mpr hhalt
          simp [hfalse]

/-- **Oracle Congruence Lemma:** If two oracles `O₁` and `O₂` agree on every word queried during
`runProg O₁ fuel p x`, then `runProg O₁ fuel p x = runProg O₂ fuel p x`. -/
theorem runProg_oracle_congr (O₁ O₂ : Oracle) (fuel : Nat) (p : OracleProg) (x : Word)
    (hEq : ∀ q ∈ (runProg O₁ fuel p x).queries, O₁ q = O₂ q) :
    runProg O₁ fuel p x = runProg O₂ fuel p x := by
  induction fuel using Nat.strongRecOn generalizing p x with
  | ind fuel ih =>
      cases fuel with
      | zero => simp [runProg]
      | succ fuel =>
          cases p with
          | prim op => simp [runProg]
          | query =>
              simp only [runProg] at hEq ⊢
              rw [hEq x (by simp)]
          | seq p q =>
              simp only [runProg] at hEq ⊢
              have h1Eq : ∀ w ∈ (runProg O₁ fuel p x).queries, O₁ w = O₂ w := by
                intro w hw
                apply hEq w
                split
                · exact hw
                · exact List.mem_append_left _ hw
              have h1 := ih fuel (Nat.lt_succ_self _) p x h1Eq
              rw [h1] at hEq ⊢
              by_cases hhalt : (runProg O₂ fuel p x).halted = true
              · simp only [hhalt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
                have h2Eq : ∀ w ∈ (runProg O₁ (fuel - (runProg O₂ fuel p x).steps) q
                    (runProg O₂ fuel p x).output).queries, O₁ w = O₂ w := by
                  intro w hw
                  exact hEq w (List.mem_append_right _ hw)
                have h2 := ih (fuel - (runProg O₂ fuel p x).steps) (by omega) q
                  (runProg O₂ fuel p x).output h2Eq
                rw [h2]
              · have hfalse : (runProg O₂ fuel p x).halted = false := Bool.eq_false_iff.mpr hhalt
                simp [hfalse]
          | pair p q =>
              simp only [runProg] at hEq ⊢
              have h1Eq : ∀ w ∈ (runProg O₁ fuel p x).queries, O₁ w = O₂ w := by
                intro w hw
                apply hEq w
                split
                · exact hw
                · exact List.mem_append_left _ hw
              have h1 := ih fuel (Nat.lt_succ_self _) p x h1Eq
              rw [h1] at hEq ⊢
              by_cases hhalt : (runProg O₂ fuel p x).halted = true
              · simp only [hhalt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
                have h2Eq : ∀ w ∈ (runProg O₁ (fuel - (runProg O₂ fuel p x).steps) q x).queries,
                    O₁ w = O₂ w := by
                  intro w hw
                  exact hEq w (List.mem_append_right _ hw)
                have h2 := ih (fuel - (runProg O₂ fuel p x).steps) (by omega) q x h2Eq
                rw [h2]
              · have hfalse : (runProg O₂ fuel p x).halted = false := Bool.eq_false_iff.mpr hhalt
                simp [hfalse]
          | ite c t e =>
              simp only [runProg] at hEq ⊢
              have h1Eq : ∀ w ∈ (runProg O₁ fuel c x).queries, O₁ w = O₂ w := by
                intro w hw
                apply hEq w
                split
                · exact hw
                · exact List.mem_append_left _ hw
              have h1 := ih fuel (Nat.lt_succ_self _) c x h1Eq
              rw [h1] at hEq ⊢
              by_cases hhalt : (runProg O₂ fuel c x).halted = true
              · simp only [hhalt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
                have h2Eq : ∀ w ∈ (runProg O₁ (fuel - (runProg O₂ fuel c x).steps)
                    (if (runProg O₂ fuel c x).output.headD false then t else e) x).queries,
                    O₁ w = O₂ w := by
                  intro w hw
                  exact hEq w (List.mem_append_right _ hw)
                have h2 := ih (fuel - (runProg O₂ fuel c x).steps) (by omega)
                  (if (runProg O₂ fuel c x).output.headD false then t else e) x h2Eq
                rw [h2]
              · have hfalse : (runProg O₂ fuel c x).halted = false := Bool.eq_false_iff.mpr hhalt
                simp [hfalse]
          | loop cnt body =>
              simp only [runProg] at hEq ⊢
              have h0Eq : ∀ w ∈ (runProg O₁ fuel cnt x).queries, O₁ w = O₂ w := by
                intro w hw
                apply hEq w
                split
                · exact hw
                · exact List.mem_append_left _ hw
              have h0 := ih fuel (Nat.lt_succ_self _) cnt x h0Eq
              rw [h0] at hEq ⊢
              by_cases hhalt : (runProg O₂ fuel cnt x).halted = true
              · simp only [hhalt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEq ⊢
                have hiterEq : ∀ w ∈ (runProg.iter O₁ body
                    (fuel - (runProg O₂ fuel cnt x).steps)
                    (runProg O₂ fuel cnt x).output.length x).queries, O₁ w = O₂ w := by
                  intro w hw
                  exact hEq w (List.mem_append_right _ hw)
                have hiter := runProg_iter_oracle_congr O₁ O₂ fuel body
                  (fun f' hf' y hy => ih f' (by omega) body y hy)
                  (fuel - (runProg O₂ fuel cnt x).steps) (by omega)
                  (runProg O₂ fuel cnt x).output.length x hiterEq
                rw [hiter]
              · have hfalse : (runProg O₂ fuel cnt x).halted = false := Bool.eq_false_iff.mpr hhalt
                simp [hfalse]

/-- A language `L` belongs to `DTIME^O(T)` if some clocked `OracleProg` decides `L` within
`T x.length` steps on every input `x`. -/
def InDTIMERel (O : Oracle) (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : OracleProg, ∀ x : Word,
    let r := runProg O (T x.length) p x
    r.halted = true ∧ r.output.headD false = L x

/-- Relativized `P^O`: languages decidable in deterministic polynomial time relative to `O`. -/
def InPRel (O : Oracle) (L : Lang) : Prop :=
  ∃ T : Nat → Nat, PolyBound T ∧ InDTIMERel O T L

/-- A language `L` belongs to `NTIME^O(T)` if some `T`-clocked verifier `OracleProg` accepts
`pairWord x w` for some witness `w` of length `≤ T x.length` iff `L x = true`. -/
def InNTIMERel (O : Oracle) (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ v : OracleProg, ∀ x : Word,
    L x = true ↔
      ∃ w : Word, w.length ≤ T x.length ∧
        let r := runProg O (T x.length) v (pairWord x w)
        r.halted = true ∧ r.output.headD false = true

/-- Relativized `NP^O`: languages verifiable in nondeterministic polynomial time relative to `O`. -/
def InNPRel (O : Oracle) (L : Lang) : Prop :=
  ∃ T : Nat → Nat, PolyBound T ∧ InNTIMERel O T L

/-- A binary relation `R : Word → Word → Prop` is a relativized `NP^O` search relation if its
witnesses are polynomially bounded in `|x|` and verified in `P^O`. -/
def NPRelationRel (O : Oracle) (R : Word → Word → Prop) : Prop :=
  ∃ (v : OracleProg) (T : Nat → Nat), PolyBound T ∧
    ∀ x w : Word,
      R x w ↔
        w.length ≤ T x.length ∧
        let r := runProg O (T x.length) v (pairWord x w)
        r.halted = true ∧ r.output.headD false = true

/-- Decision language `L_R` associated with a binary relation `R`: `L_R(x) = true ↔ ∃ w, R x w`. -/
def DecidesRelationDomain (R : Word → Word → Prop) (L : Lang) : Prop :=
  ∀ x : Word, L x = true ↔ ∃ w : Word, R x w

/-- A clocked `OracleProg` solves the search problem for `R` relative to `O` within time bound
`T : Nat → Nat` if on every satisfiable input `x` it halts within `T x.length` steps and outputs
a valid witness `w` with `R x w`. -/
def SearchProblemRel (O : Oracle) (T : Nat → Nat) (R : Word → Word → Prop) : Prop :=
  ∃ p : OracleProg, ∀ x : Word,
    (∃ w : Word, R x w) →
      let r := runProg O (T x.length) p x
      r.halted = true ∧ R x r.output

/-- Monotonicity of `InDTIMERel` under larger time bounds. -/
theorem inDTIMERel_mono {O : Oracle} {T₁ T₂ : Nat → Nat} {L : Lang}
    (hle : ∀ n, T₁ n ≤ T₂ n) (h : InDTIMERel O T₁ L) :
    InDTIMERel O T₂ L := by
  rcases h with ⟨p, hp⟩
  refine ⟨p, fun x => ?_⟩
  have hx := hp x
  have heq := runProg_fuel_mono O p x (hle x.length) hx.1
  rw [heq]
  exact hx

/-- Every `DTIME^O(T)` language lies in `NTIME^O(T + 2)` by ignoring the witness. -/
theorem inDTIMERel_subset_inNTIMERel {O : Oracle} {T : Nat → Nat} {L : Lang}
    (hD : InDTIMERel O T L) :
    InNTIMERel O (fun n => T n + 2) L := by
  rcases hD with ⟨p, hp⟩
  refine ⟨OracleProg.seq (OracleProg.prim .fst) p, fun x => ?_⟩
  have hrun : ∀ w : Word,
      runProg O (T x.length + 2) (OracleProg.seq (OracleProg.prim .fst) p) (pairWord x w) =
        ⟨(runProg O (T x.length) p x).output,
         1 + (runProg O (T x.length) p x).steps + 1,
         (runProg O (T x.length) p x).queries,
         (runProg O (T x.length) p x).halted⟩ := by
    intro w
    simp [runProg, evalPrimOp]
  constructor
  · intro hLx
    refine ⟨[], Nat.zero_le _, ?_⟩
    rw [hrun []]
    have hx := hp x
    exact ⟨hx.1, hx.2.trans hLx⟩
  · rintro ⟨w, _, h⟩
    rw [hrun w] at h
    have hx := hp x
    exact hx.2.symm.trans h.2

/-- Every `P^O` language belongs to `NP^O`. -/
theorem inPRel_subset_inNPRel {O : Oracle} {L : Lang} (hP : InPRel O L) :
    InNPRel O L := by
  rcases hP with ⟨T, ⟨c, k, hT⟩, hD⟩
  refine ⟨fun n => T n + 2, ⟨c + 2, k, fun n => ?_⟩, inDTIMERel_subset_inNTIMERel hD⟩
  have h := hT n
  have hpow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
  nlinarith

/-- The domain decision language of every `NPRelationRel O R` belongs to `NP^O`. -/
theorem npRelationRel_domain_inNPRel {O : Oracle} {R : Word → Word → Prop} {L : Lang}
    (hR : NPRelationRel O R) (hL : DecidesRelationDomain R L) :
    InNPRel O L := by
  rcases hR with ⟨v, T, hPoly, hV⟩
  refine ⟨T, hPoly, v, fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨w, hRw⟩
    exact ⟨w, (hV x w).mp hRw⟩
  · rintro ⟨w, hw⟩
    exact ⟨w, (hV x w).mpr hw⟩

/-! ## Section 3: Adaptive Decision Trees and Leaf / Path-Support Bounds -/

/-- An adaptive deterministic binary decision tree querying coordinates of type `α` and returning
an answer of type `β`. -/
inductive OracleQueryTree (α β : Type) where
  | leaf (ans : β)
  | branch (q : α) (onFalse onTrue : OracleQueryTree α β)
  deriving DecidableEq, Repr

/-- Evaluate an `OracleQueryTree` against a Boolean oracle `O : α → Bool`. -/
def OracleQueryTree.eval {α β : Type} (O : α → Bool) : OracleQueryTree α β → β
  | .leaf ans => ans
  | .branch q lo hi => if O q then hi.eval O else lo.eval O

/-- Maximum root-to-leaf query depth of an `OracleQueryTree`. -/
def OracleQueryTree.depth {α β : Type} : OracleQueryTree α β → Nat
  | .leaf _ => 0
  | .branch _ lo hi => 1 + max lo.depth hi.depth

/-- Total number of leaves in an `OracleQueryTree`. -/
def OracleQueryTree.leaves {α β : Type} : OracleQueryTree α β → Nat
  | .leaf _ => 1
  | .branch _ lo hi => lo.leaves + hi.leaves

/-- Exact sequence of coordinates queried along the execution path on oracle `O`. -/
def OracleQueryTree.trace {α β : Type} (O : α → Bool) : OracleQueryTree α β → List α
  | .leaf _ => []
  | .branch q lo hi => q :: (if O q then hi.trace O else lo.trace O)

/-- Finite set of distinct coordinates queried along the execution path on oracle `O`. -/
def OracleQueryTree.support {α β : Type} [DecidableEq α] (O : α → Bool)
    (t : OracleQueryTree α β) : Finset α :=
  (t.trace O).toFinset

/-- Every depth-`d` adaptive decision tree has at most `2 ^ d` leaves. -/
theorem it89_decision_tree_leaves_bound {α β : Type} (t : OracleQueryTree α β) :
    t.leaves ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => simp [OracleQueryTree.leaves, OracleQueryTree.depth]
  | branch q lo hi ihLo ihHi =>
      simp only [OracleQueryTree.leaves, OracleQueryTree.depth]
      have h1 : 2 ^ lo.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 : 2 ^ hi.depth ≤ 2 ^ max lo.depth hi.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_two]
      omega

/-- Along every execution path, the query trace has length at most `t.depth`. -/
theorem it89_decision_tree_trace_bound {α β : Type} (O : α → Bool) (t : OracleQueryTree α β) :
    (t.trace O).length ≤ t.depth := by
  induction t with
  | leaf _ => simp [OracleQueryTree.trace, OracleQueryTree.depth]
  | branch q lo hi ihLo ihHi =>
      simp only [OracleQueryTree.trace, OracleQueryTree.depth, List.length_cons]
      split
      · have := le_max_right lo.depth hi.depth; omega
      · have := le_max_left lo.depth hi.depth; omega

/-- **Decision-Tree Support Bound (`it89_decision_tree_support_bound`):**
Every adaptive deterministic decision tree of depth `d` has at most `2 ^ d` leaves and queries at
most `d` distinct coordinates along every execution path. -/
theorem it89_decision_tree_support_bound {α β : Type} [DecidableEq α]
    (O : α → Bool) (t : OracleQueryTree α β) :
    t.leaves ≤ 2 ^ t.depth ∧ (t.support O).card ≤ t.depth := by
  refine ⟨it89_decision_tree_leaves_bound t, ?_⟩
  exact Nat.le_trans (List.toFinset_card_le _) (it89_decision_tree_trace_bound O t)

/-- If two oracles agree on every coordinate in `t.trace O₁`, they induce the exact same output
and trace on `t`. -/
theorem it89_decision_tree_eval_congr {α β : Type} (O₁ O₂ : α → Bool)
    (t : OracleQueryTree α β) (hEq : ∀ q ∈ t.trace O₁, O₁ q = O₂ q) :
    t.eval O₁ = t.eval O₂ ∧ t.trace O₁ = t.trace O₂ := by
  induction t with
  | leaf _ => exact ⟨rfl, rfl⟩
  | branch q lo hi ihLo ihHi =>
      have hq : O₁ q = O₂ q := hEq q (by simp [OracleQueryTree.trace])
      simp only [OracleQueryTree.eval, OracleQueryTree.trace, hq]
      cases hO₂ : O₂ q
      · have hsub : ∀ r ∈ lo.trace O₁, O₁ r = O₂ r := by
          intro r hr
          apply hEq r
          simp [OracleQueryTree.trace, hq, hO₂, hr]
        have ⟨he, ht⟩ := ihLo hsub
        exact ⟨he, congrArg (q :: ·) ht⟩
      · have hsub : ∀ r ∈ hi.trace O₁, O₁ r = O₂ r := by
          intro r hr
          apply hEq r
          simp [OracleQueryTree.trace, hq, hO₂, hr]
        have ⟨he, ht⟩ := ihHi hsub
        exact ⟨he, congrArg (q :: ·) ht⟩

/-! ## Section 4: Block-Oracle Game, Width-`w` `NP` Queries & Combinatorial Hiding Lemma -/

/-- A planted witness (single needle `needle : Fin N`) inside a search domain `Fin N`. -/
structure PlantedWitness (N : Nat) where
  needle : Fin N
  deriving DecidableEq, Repr

/-- A block-oracle instance over `Fin N`: either empty (`planted = none`, all-false oracle) or
containing a single planted witness (`planted = some pw`). -/
structure BlockInstance (N : Nat) where
  planted : Option (PlantedWitness N)
  deriving DecidableEq, Repr

/-- Direct oracle predicate `Fin N → Bool` induced by a `BlockInstance N`. -/
def BlockInstance.oracle {N : Nat} (I : BlockInstance N) (i : Fin N) : Bool :=
  match I.planted with
  | none => false
  | some pw => decide (i = pw.needle)

/-- The empty (all-false) block instance on `Fin N`. -/
def emptyBlockInstance (N : Nat) : BlockInstance N := ⟨none⟩

/-- The single-needle block instance with planted witness `wStar : Fin N`. -/
def needleBlockInstance {N : Nat} (wStar : Fin N) : BlockInstance N := ⟨some ⟨wStar⟩⟩

/-- Direct oracle for the empty block instance (`fun _ => false`). -/
def emptyOracle (N : Nat) : Fin N → Bool := (emptyBlockInstance N).oracle

/-- Direct oracle for the single planted needle `wStar : Fin N`: `true` iff `i = wStar`. -/
def needleOracle {N : Nat} (wStar : Fin N) : Fin N → Bool := (needleBlockInstance wStar).oracle

/-- Pointwise evaluation of `emptyOracle N`. -/
@[simp] theorem emptyOracle_apply {N : Nat} (i : Fin N) : emptyOracle N i = false := rfl

/-- Pointwise evaluation of `needleOracle wStar`. -/
@[simp] theorem needleOracle_apply {N : Nat} (wStar i : Fin N) :
    needleOracle wStar i = decide (i = wStar) := rfl

/-- `needleOracle wStar` evaluates to `true` at `wStar`. -/
@[simp] theorem needleOracle_self {N : Nat} (wStar : Fin N) : needleOracle wStar wStar = true := by
  simp

/-- `needleOracle wStar` evaluates to `false` at every `i ≠ wStar`. -/
theorem needleOracle_ne {N : Nat} {wStar i : Fin N} (h : i ≠ wStar) : needleOracle wStar i = false := by
  simp [h]

/-- A coordinate literal `(i, b)` asserting `O i = b`. -/
abbrev CoordLit (N : Nat) := Fin N × Bool

/-- A conjunctive `DNF` term (witness certificate) probing a finite list of coordinates. -/
abbrev DNFClause (N : Nat) := List (CoordLit N)

/-- Evaluate a conjunctive `DNFClause` on an oracle `O : Fin N → Bool`. -/
def DNFClause.eval {N : Nat} (c : DNFClause N) (O : Fin N → Bool) : Bool :=
  c.all fun lit => O lit.1 == lit.2

/-- Coordinates referenced by a `DNFClause`. -/
def DNFClause.coords {N : Nat} (c : DNFClause N) : Finset (Fin N) :=
  (c.map Prod.fst).toFinset

/-- The number of distinct coordinates in a `DNFClause` is at most its length. -/
theorem DNFClause.coords_card_le {N : Nat} (c : DNFClause N) :
    c.coords.card ≤ c.length := by
  simpa [DNFClause.coords, List.length_map] using List.toFinset_card_le (c.map Prod.fst)

/-- If a clause `c` evaluates to `true` on `emptyOracle N`, then it evaluates to `true` on
`needleOracle wStar` for every needle `wStar ∉ c.coords`. -/
theorem DNFClause.eval_needle_of_emptyTrue {N : Nat} (c : DNFClause N)
    (hEmpty : c.eval (emptyOracle N) = true) (wStar : Fin N) (hw : wStar ∉ c.coords) :
    c.eval (needleOracle wStar) = true := by
  rw [DNFClause.eval, List.all_eq_true] at hEmpty ⊢
  intro lit hlit
  have h0 := hEmpty lit hlit
  have hne : lit.1 ≠ wStar := by
    intro heq
    apply hw
    rw [DNFClause.coords, List.mem_toFinset]
    exact List.mem_map.mpr ⟨lit, hlit, heq⟩
  rw [needleOracle_ne hne]
  exact h0

/-- Every clause `c` that evaluates to `false` on `emptyOracle N` contains a positive literal
`(i₀, true)`, and therefore can evaluate to `true` on `needleOracle wStar` for at most ONE needle
`wStar = i₀`. -/
theorem DNFClause.exists_unique_pos_target {N : Nat} (c : DNFClause N)
    (hEmpty : c.eval (emptyOracle N) = false) :
    ∃ i₀ : Fin N, ∀ wStar : Fin N, c.eval (needleOracle wStar) = true → wStar = i₀ := by
  rw [DNFClause.eval, List.all_eq_false] at hEmpty
  rcases hEmpty with ⟨lit, hlit, hbad⟩
  refine ⟨lit.1, fun wStar hsat => ?_⟩
  rw [DNFClause.eval, List.all_eq_true] at hsat
  have h1 := hsat lit hlit
  cases hb : lit.2 with
  | false =>
      simp [emptyOracle_apply, hb] at hbad
  | true =>
      simp only [needleOracle_apply, hb, beq_true, decide_eq_true_eq] at h1
      exact h1.symm

/-- A width-`w` `DNF` (`NP`-decision) query over `{0, 1}^N`: a finite disjunction `clauses` of
conjunctive certificates, each probing at most `w` oracle coordinates (`width_le`). -/
structure DNFQuery (N w : Nat) where
  clauses : List (DNFClause N)
  width_le : ∀ c ∈ clauses, c.length ≤ w
  deriving DecidableEq, Repr

/-- Evaluate a `DNFQuery N w` on an oracle `O : Fin N → Bool`. -/
def DNFQuery.eval {N w : Nat} (Q : DNFQuery N w) (O : Fin N → Bool) : Bool :=
  Q.clauses.any fun c => c.eval O

/-- A disjunctive `CNF` clause probing a finite list of coordinates. -/
abbrev CNFClause (N : Nat) := List (CoordLit N)

/-- Evaluate a disjunctive `CNFClause` on an oracle `O : Fin N → Bool`. -/
def CNFClause.eval {N : Nat} (c : CNFClause N) (O : Fin N → Bool) : Bool :=
  c.any fun lit => O lit.1 == lit.2

/-- Coordinates referenced by a `CNFClause`. -/
def CNFClause.coords {N : Nat} (c : CNFClause N) : Finset (Fin N) :=
  (c.map Prod.fst).toFinset

/-- The number of distinct coordinates in a `CNFClause` is at most its length. -/
theorem CNFClause.coords_card_le {N : Nat} (c : CNFClause N) :
    c.coords.card ≤ c.length := by
  simpa [CNFClause.coords, List.length_map] using List.toFinset_card_le (c.map Prod.fst)

/-- If a `CNFClause` is falsified on `emptyOracle N`, then it remains falsified on
`needleOracle wStar` for every needle `wStar ∉ c.coords`. -/
theorem CNFClause.eval_needle_of_emptyFalse {N : Nat} (c : CNFClause N)
    (hEmpty : c.eval (emptyOracle N) = false) (wStar : Fin N) (hw : wStar ∉ c.coords) :
    c.eval (needleOracle wStar) = false := by
  rw [CNFClause.eval, List.any_eq_false] at hEmpty ⊢
  intro lit hlit
  have h0 := hEmpty lit hlit
  have hne : lit.1 ≠ wStar := by
    intro heq
    apply hw
    rw [CNFClause.coords, List.mem_toFinset]
    exact List.mem_map.mpr ⟨lit, hlit, heq⟩
  rw [needleOracle_ne hne]
  exact h0

/-- A width-`w` `CNF` (`coNP`-decision) query over `{0, 1}^N`: a finite conjunction `clauses` of
disjunctive clauses, each probing at most `w` oracle coordinates (`width_le`). -/
structure CNFQuery (N w : Nat) where
  clauses : List (CNFClause N)
  width_le : ∀ c ∈ clauses, c.length ≤ w
  deriving DecidableEq, Repr

/-- Evaluate a `CNFQuery N w` on an oracle `O : Fin N → Bool`. -/
def CNFQuery.eval {N w : Nat} (Q : CNFQuery N w) (O : Fin N → Bool) : Bool :=
  Q.clauses.all fun c => c.eval O

/-- A width-`w` `NP`-decision query (`BlockDecisionQuery N w`) over the block-oracle game on
`Fin N`: a Boolean predicate `pred : (Fin N → Bool) → Bool` whose adversary answer `defaultAns`
fixes/exposes at most `w` coordinates (`exposed`, `exposed_card_le`) so that every needle
`wStar ∉ exposed` yields the exact same answer `defaultAns` (`hides`). -/
structure BlockDecisionQuery (N w : Nat) where
  pred : (Fin N → Bool) → Bool
  defaultAns : Bool
  exposed : Finset (Fin N)
  exposed_card_le : exposed.card ≤ w
  hides : ∀ wStar : Fin N, wStar ∉ exposed → pred (needleOracle wStar) = defaultAns

/-- Auxiliary `NP^O` block-decision oracle answering any `BlockDecisionQuery N w` truthfully on
a given `BlockInstance N`. -/
def BlockDecisionOracle {N w : Nat} (I : BlockInstance N) (Q : BlockDecisionQuery N w) : Bool :=
  Q.pred I.oracle

/-- **Canonical Constructor 1 (Empty-Satisfiable Width-`w` `DNF`):**
Every syntactic `Q : DNFQuery N w` (with ARBITRARILY MANY clauses!) satisfied on `emptyOracle N`
induces a `BlockDecisionQuery N w` answering `true` while exposing at most `w` coordinates
(namely the coordinates of one satisfied negative witness clause). -/
noncomputable def DNFQuery.toBlockQueryOfEmptyTrue {N w : Nat} (Q : DNFQuery N w)
    (hEmpty : Q.eval (emptyOracle N) = true) : BlockDecisionQuery N w :=
  let hc : ∃ c ∈ Q.clauses, c.eval (emptyOracle N) = true := by
    simpa [DNFQuery.eval, List.any_eq_true] using hEmpty
  let c := Classical.choose hc
  let hcmem : c ∈ Q.clauses := (Classical.choose_spec hc).1
  let hceval : c.eval (emptyOracle N) = true := (Classical.choose_spec hc).2
  { pred := Q.eval
    defaultAns := true
    exposed := c.coords
    exposed_card_le := Nat.le_trans c.coords_card_le (Q.width_le c hcmem)
    hides := fun wStar hw => by
      rw [DNFQuery.eval, List.any_eq_true]
      exact ⟨c, hcmem, c.eval_needle_of_emptyTrue hceval wStar hw⟩ }

/-- **Canonical Constructor 2 (Unstructured `≤ w`-Clause `DNF`):**
Every syntactic `Q : DNFQuery N w` with at most `w` clauses (whether true or false on
`emptyOracle N`) induces a `BlockDecisionQuery N w` exposing at most `w` coordinates!
- If `Q.eval (emptyOracle N) = true`, it answers `true` and exposes `≤ w` coordinates of one
  satisfied clause;
- If `Q.eval (emptyOracle N) = false`, every clause is satisfied by at most `1` single-needle
  oracle, so answering `false` rules out at most `Q.clauses.length ≤ w` needle positions. -/
noncomputable def DNFQuery.toBlockQueryOfSmallClauses {N w : Nat} (Q : DNFQuery N w)
    (hSmall : Q.clauses.length ≤ w) : BlockDecisionQuery N w :=
  if hEmpty : Q.eval (emptyOracle N) = true then
    Q.toBlockQueryOfEmptyTrue hEmpty
  else
    let hFalse : Q.eval (emptyOracle N) = false := Bool.eq_false_iff.mpr hEmpty
    let target (c : DNFClause N) : Option (Fin N) :=
      (c.find? (fun lit => lit.2)).map Prod.fst
    let S : Finset (Fin N) := (Q.clauses.filterMap target).toFinset
    { pred := Q.eval
      defaultAns := false
      exposed := S
      exposed_card_le := by
        have h1 : S.card ≤ (Q.clauses.filterMap target).length := List.toFinset_card_le _
        have h2 : (Q.clauses.filterMap target).length ≤ Q.clauses.length :=
          List.length_filterMap_le target Q.clauses
        exact Nat.le_trans h1 (Nat.le_trans h2 hSmall)
      hides := fun wStar hw => by
        rw [DNFQuery.eval, List.any_eq_false]
        intro c hc
        by_contra hsat
        have hsat' : c.eval (needleOracle wStar) = true := hsat
        have hcEmpty : c.eval (emptyOracle N) = false := by
          rw [DNFQuery.eval, List.any_eq_false] at hFalse
          exact Bool.eq_false_iff.mpr (fun ht => hFalse c hc ht)
        have hpos : ∃ lit ∈ c, lit.2 = true := by
          rw [DNFClause.eval, List.all_eq_false] at hcEmpty
          rcases hcEmpty with ⟨lit, hlit, hbad⟩
          cases hb : lit.2 with
          | false => simp [emptyOracle_apply, hb] at hbad
          | true => exact ⟨lit, hlit, hb⟩
        rcases List.find?_isSome.mpr (by
          rcases hpos with ⟨lit, hlit, hlt⟩
          exact ⟨lit, hlit, hlt⟩) with hsome
        rcases Option.isSome_iff_exists.mp hsome with ⟨lit₀, hfind⟩
        have hlit₀_mem : lit₀ ∈ c := List.mem_of_find?_eq_some hfind
        have hlit₀_true : lit₀.2 = true := List.find?_some hfind
        rw [DNFClause.eval, List.all_eq_true] at hsat'
        have hw_eq : wStar = lit₀.1 := by
          have h1 := hsat' lit₀ hlit₀_mem
          simp only [needleOracle_apply, hlit₀_true, beq_true, decide_eq_true_eq] at h1
          exact h1.symm
        apply hw
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨c, hc, by simp [target, hfind, hw_eq]⟩ }

/-- **Canonical Constructor 3 (Empty-Falsified Width-`w` `CNF`):**
Every syntactic `Q : CNFQuery N w` (with ARBITRARILY MANY clauses!) falsified on `emptyOracle N`
induces a `BlockDecisionQuery N w` answering `false` while exposing at most `w` coordinates. -/
noncomputable def CNFQuery.toBlockQueryOfEmptyFalse {N w : Nat} (Q : CNFQuery N w)
    (hEmpty : Q.eval (emptyOracle N) = false) : BlockDecisionQuery N w :=
  let hc : ∃ c ∈ Q.clauses, c.eval (emptyOracle N) = false := by
    have h := hEmpty
    rw [CNFQuery.eval, List.all_eq_false] at h
    rcases h with ⟨c, hcmem, hne⟩
    exact ⟨c, hcmem, Bool.eq_false_iff.mpr hne⟩
  let c := Classical.choose hc
  let hcmem : c ∈ Q.clauses := (Classical.choose_spec hc).1
  let hceval : c.eval (emptyOracle N) = false := (Classical.choose_spec hc).2
  { pred := Q.eval
    defaultAns := false
    exposed := c.coords
    exposed_card_le := Nat.le_trans c.coords_card_le (Q.width_le c hcmem)
    hides := fun wStar hw => by
      rw [CNFQuery.eval, List.all_eq_false]
      exact ⟨c, hcmem, by simp [c.eval_needle_of_emptyFalse hceval wStar hw]⟩ }

/-- **Canonical Constructor 4 (Promise-Total Needle-Existence Query `L_R(1^n)`):**
The decision query `∃ i : Fin N, O i = true` evaluates to `true` on EVERY single-needle oracle
`needleOracle wStar`, exposing `0 ≤ w` coordinates! -/
def needleExistenceBlockQuery (N w : Nat) : BlockDecisionQuery N w where
  pred := fun O => (List.finRange N).any O
  defaultAns := true
  exposed := ∅
  exposed_card_le := Nat.zero_le w
  hides := fun wStar _ => by
    rw [List.any_eq_true]
    exact ⟨wStar, List.mem_finRange wStar, needleOracle_self wStar⟩

/-- **Canonical Constructor 5 (Small-Cut Query):**
Any predicate `pred : (Fin N → Bool) → Bool` whose single-needle acceptance set `A` satisfies
`min |A| (N - |A|) ≤ w` induces a `BlockDecisionQuery N w` exposing at most `w` coordinates. -/
def BlockDecisionQuery.ofSmallCut {N w : Nat} (pred : (Fin N → Bool) → Bool)
    (hCut : min (Finset.univ.filter (fun wStar : Fin N => pred (needleOracle wStar) = true)).card
                (Finset.univ.filter (fun wStar : Fin N => pred (needleOracle wStar) = false)).card ≤ w) :
    BlockDecisionQuery N w :=
  if h : (Finset.univ.filter (fun wStar : Fin N => pred (needleOracle wStar) = true)).card ≤ w then
    { pred := pred
      defaultAns := false
      exposed := Finset.univ.filter (fun wStar : Fin N => pred (needleOracle wStar) = true)
      exposed_card_le := h
      hides := fun wStar hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Bool.eq_false_iff.mpr hw }
  else
    { pred := pred
      defaultAns := true
      exposed := Finset.univ.filter (fun wStar : Fin N => pred (needleOracle wStar) = false)
      exposed_card_le := by
        rcases min_le_iff.mp hCut with h1 | h2
        · exact absurd h1 h
        · exact h2
      hides := fun wStar hw => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        cases hv : pred (needleOracle wStar)
        · exact absurd hv hw
        · rfl }

/-- Query budget tracking maximum direct oracle queries `directBudget` (`T`) and maximum
`NP`-decision oracle queries `npBudget` (`q`). -/
structure QueryBudget where
  directBudget : Nat
  npBudget : Nat
  deriving DecidableEq, Repr

/-- An adaptive deterministic hybrid searcher over `{0, 1}^N` allowed to issue both direct oracle
queries (`directQuery i`) and width-`w` `NP`-decision queries (`npQuery Q`), terminating with an
output of type `β`. -/
inductive HybridSearchTree (N w : Nat) (β : Type) where
  | leaf (ans : β)
  | directQuery (i : Fin N) (onFalse onTrue : HybridSearchTree N w β)
  | npQuery (Q : BlockDecisionQuery N w) (onFalse onTrue : HybridSearchTree N w β)

/-- Evaluate a `HybridSearchTree` against an oracle `O : Fin N → Bool`. -/
def HybridSearchTree.eval {N w : Nat} {β : Type} (O : Fin N → Bool) :
    HybridSearchTree N w β → β
  | .leaf ans => ans
  | .directQuery i lo hi => if O i then hi.eval O else lo.eval O
  | .npQuery Q lo hi => if Q.pred O then hi.eval O else lo.eval O

/-- Maximum number of direct oracle queries `T` along any path of a `HybridSearchTree`. -/
def HybridSearchTree.directDepth {N w : Nat} {β : Type} : HybridSearchTree N w β → Nat
  | .leaf _ => 0
  | .directQuery _ lo hi => 1 + max lo.directDepth hi.directDepth
  | .npQuery _ lo hi => max lo.directDepth hi.directDepth

/-- Maximum number of `NP`-decision oracle queries `q` along any path of a `HybridSearchTree`. -/
def HybridSearchTree.npDepth {N w : Nat} {β : Type} : HybridSearchTree N w β → Nat
  | .leaf _ => 0
  | .directQuery _ lo hi => max lo.npDepth hi.npDepth
  | .npQuery _ lo hi => 1 + max lo.npDepth hi.npDepth

/-- A `HybridSearchTree` fits within a `QueryBudget` iff `directDepth ≤ T` and `npDepth ≤ q`. -/
def HybridSearchTree.withinBudget {N w : Nat} {β : Type}
    (t : HybridSearchTree N w β) (B : QueryBudget) : Prop :=
  t.directDepth ≤ B.directBudget ∧ t.npDepth ≤ B.npBudget

/-- Predicate stating that every `NP`-decision query inside a `HybridSearchTree` agrees with
`emptyOracle N` on its adversary answer `defaultAns` (satisfied automatically by empty-true `DNF`s,
empty-false `CNF`s, and `≤ w`-clause `DNF`s). -/
def HybridSearchTree.emptyConsistent {N w : Nat} {β : Type} : HybridSearchTree N w β → Prop
  | .leaf _ => True
  | .directQuery _ lo hi => lo.emptyConsistent ∧ hi.emptyConsistent
  | .npQuery Q lo hi => Q.pred (emptyOracle N) = Q.defaultAns ∧
      lo.emptyConsistent ∧ hi.emptyConsistent

/-- Explicit stateful adversary walking a `HybridSearchTree` while accumulating the `Finset` of
revealed/ruled-out needle coordinates (`+1` per direct query, `+≤ w` per `NP`-decision query). -/
def runAdversary {N w : Nat} {β : Type} :
    HybridSearchTree N w β → Finset (Fin N) → β × Finset (Fin N)
  | .leaf ans, elim => (ans, elim)
  | .directQuery i lo _, elim => runAdversary lo (insert i elim)
  | .npQuery Q lo hi, elim =>
      if Q.defaultAns then
        runAdversary hi (elim ∪ Q.exposed)
      else
        runAdversary lo (elim ∪ Q.exposed)

private theorem runAdversary_invariant {N w : Nat} {β : Type}
    (t : HybridSearchTree N w β) (elim : Finset (Fin N)) :
    let res := runAdversary t elim
    elim ⊆ res.2 ∧
    res.2.card ≤ elim.card + t.directDepth + t.npDepth * w ∧
    (∀ wStar : Fin N, wStar ∉ res.2 → t.eval (needleOracle wStar) = res.1) := by
  induction t generalizing elim with
  | leaf ans =>
      refine ⟨Finset.Subset.refl _, ?_, fun _ _ => rfl⟩
      simp [runAdversary, HybridSearchTree.directDepth, HybridSearchTree.npDepth]
  | directQuery i lo hi ihLo _ =>
      dsimp only [runAdversary]
      have hrec := ihLo (insert i elim)
      refine ⟨Finset.Subset.trans (Finset.subset_insert i elim) hrec.1, ?_, fun wStar hw => ?_⟩
      · have hins : (insert i elim).card ≤ elim.card + 1 := Finset.card_insert_le i elim
        have hd : lo.directDepth ≤ max lo.directDepth hi.directDepth := le_max_left _ _
        have hq : lo.npDepth ≤ max lo.npDepth hi.npDepth := le_max_left _ _
        have hqw : lo.npDepth * w ≤ max lo.npDepth hi.npDepth * w := Nat.mul_le_mul_right w hq
        simp only [HybridSearchTree.directDepth, HybridSearchTree.npDepth]
        omega
      · have hi_in : i ∈ (runAdversary lo (insert i elim)).2 :=
          hrec.1 (Finset.mem_insert_self i elim)
        have hne : i ≠ wStar := fun heq => hw (heq ▸ hi_in)
        simp only [HybridSearchTree.eval, needleOracle_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hrec.2.2 wStar hw
  | npQuery Q lo hi ihLo ihHi =>
      dsimp only [runAdversary]
      cases hdef : Q.defaultAns with
      | true =>
          simp only [↓reduceIte]
          have hrec := ihHi (elim ∪ Q.exposed)
          refine ⟨Finset.Subset.trans Finset.subset_union_left hrec.1, ?_, fun wStar hw => ?_⟩
          · have hunion : (elim ∪ Q.exposed).card ≤ elim.card + Q.exposed.card :=
              Finset.card_union_le elim Q.exposed
            have hcard : Q.exposed.card ≤ w := Q.exposed_card_le
            have hd : hi.directDepth ≤ max lo.directDepth hi.directDepth := le_max_right _ _
            have hq : hi.npDepth ≤ max lo.npDepth hi.npDepth := le_max_right _ _
            have hqw : hi.npDepth * w ≤ max lo.npDepth hi.npDepth * w := Nat.mul_le_mul_right w hq
            simp only [HybridSearchTree.directDepth, HybridSearchTree.npDepth, Nat.add_mul,
              Nat.one_mul]
            omega
          · have hw_exp : wStar ∉ Q.exposed := fun hmem =>
              hw (hrec.1 (Finset.mem_union_right elim hmem))
            have hQ : Q.pred (needleOracle wStar) = true := by
              simpa [hdef] using Q.hides wStar hw_exp
            simp only [HybridSearchTree.eval, hQ, ↓reduceIte]
            exact hrec.2.2 wStar hw
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hrec := ihLo (elim ∪ Q.exposed)
          refine ⟨Finset.Subset.trans Finset.subset_union_left hrec.1, ?_, fun wStar hw => ?_⟩
          · have hunion : (elim ∪ Q.exposed).card ≤ elim.card + Q.exposed.card :=
              Finset.card_union_le elim Q.exposed
            have hcard : Q.exposed.card ≤ w := Q.exposed_card_le
            have hd : lo.directDepth ≤ max lo.directDepth hi.directDepth := le_max_left _ _
            have hq : lo.npDepth ≤ max lo.npDepth hi.npDepth := le_max_left _ _
            have hqw : lo.npDepth * w ≤ max lo.npDepth hi.npDepth * w := Nat.mul_le_mul_right w hq
            simp only [HybridSearchTree.directDepth, HybridSearchTree.npDepth, Nat.add_mul,
              Nat.one_mul]
            omega
          · have hw_exp : wStar ∉ Q.exposed := fun hmem =>
              hw (hrec.1 (Finset.mem_union_right elim hmem))
            have hQ : Q.pred (needleOracle wStar) = false := by
              simpa [hdef] using Q.hides wStar hw_exp
            simp only [HybridSearchTree.eval, hQ, Bool.false_eq_true, ↓reduceIte]
            exact hrec.2.2 wStar hw

private theorem runAdversary_empty_eval {N w : Nat} {β : Type}
    (t : HybridSearchTree N w β) (elim : Finset (Fin N))
    (hEC : t.emptyConsistent) :
    t.eval (emptyOracle N) = (runAdversary t elim).1 := by
  induction t generalizing elim with
  | leaf ans => rfl
  | directQuery i lo hi ihLo _ =>
      simp only [HybridSearchTree.eval, emptyOracle_apply, Bool.false_eq_true, ↓reduceIte,
        runAdversary]
      exact ihLo (insert i elim) hEC.1
  | npQuery Q lo hi ihLo ihHi =>
      rcases hEC with ⟨hQ, hlo, hhi⟩
      simp only [HybridSearchTree.eval, hQ, runAdversary]
      cases Q.defaultAns
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ihLo (elim ∪ Q.exposed) hlo
      · simp only [↓reduceIte]
        exact ihHi (elim ∪ Q.exposed) hhi

/-- **Impagliazzo–Tardos Single-Needle Combinatorial Hiding Lemma
(`it89_single_needle_hiding_lemma`):**
Against any adaptive deterministic searcher `t : HybridSearchTree N w β` making at most `T`
direct oracle queries and `q` width-`w` `NP`-decision queries, the explicit adversary
`runAdversary t ∅` fixes a consistent transcript revealing/ruling out a set `elim` of at most
`T + q * w` coordinates, leaving a set `survivors := Finset.univ \ elim` of at least
`N - (T + q * w)` completely untouched, mutually indistinguishable needle positions on which `t`
produces the exact same output `ans`. -/
theorem it89_single_needle_hiding_lemma {N w : Nat} {β : Type}
    (t : HybridSearchTree N w β) :
    let res := runAdversary t ∅
    let survivors : Finset (Fin N) := Finset.univ \ res.2
    res.2.card ≤ t.directDepth + t.npDepth * w ∧
    N - (t.directDepth + t.npDepth * w) ≤ survivors.card ∧
    (∀ wStar ∈ survivors, t.eval (needleOracle wStar) = res.1) := by
  have h := runAdversary_invariant t ∅
  simp only [Finset.card_empty, Nat.zero_add] at h
  have hsurv : (Finset.univ \ (runAdversary t ∅).2).card = N - (runAdversary t ∅).2.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  refine ⟨h.2.1, ?_, fun wStar hw => h.2.2 wStar (Finset.mem_sdiff.mp hw).2⟩
  rw [hsurv]
  exact Nat.sub_le_sub_left h.2.1 N

/-- **Impagliazzo–Tardos Block-Search Query Lower Bound (`it89_block_search_query_lower_bound`):**
1. **Promised single-needle search:** Any adaptive searcher `t : HybridSearchTree N w (Fin N)`
   that recovers every planted needle `wStar ∈ Fin N` satisfies `N ≤ t.directDepth + t.npDepth * w + 1`
   (equivalently, whenever `T + q * w + 1 < N`, there exist two distinct surviving needles on which
   `t` outputs the same guess and therefore fails on at least one!).
2. **Certified block-instance search (distinguishing empty from planted):** Any `emptyConsistent`
   searcher `t : HybridSearchTree N w (Option (Fin N))` that returns `none` on `emptyOracle N` and
   `some wStar` on every `needleOracle wStar` satisfies the exact bound
   **`N ≤ t.directDepth + t.npDepth * w`**. -/
theorem it89_block_search_query_lower_bound {N w : Nat} :
    (∀ t : HybridSearchTree N w (Fin N),
      (∀ wStar : Fin N, t.eval (needleOracle wStar) = wStar) →
      N ≤ t.directDepth + t.npDepth * w + 1) ∧
    (∀ t : HybridSearchTree N w (Option (Fin N)),
      t.emptyConsistent →
      t.eval (emptyOracle N) = none →
      (∀ wStar : Fin N, t.eval (needleOracle wStar) = some wStar) →
      N ≤ t.directDepth + t.npDepth * w) := by
  constructor
  · intro t hSolve
    by_contra hlt
    have hlt' : t.directDepth + t.npDepth * w + 1 < N := by omega
    have hhide := it89_single_needle_hiding_lemma t
    have h1 : N - (t.directDepth + t.npDepth * w) ≤
        (Finset.univ \ (runAdversary t ∅).2).card := hhide.2.1
    have hcard : 1 < (Finset.univ \ (runAdversary t ∅).2).card := by omega
    rcases Finset.one_lt_card.mp hcard with ⟨w₁, hw₁, w₂, hw₂, hne⟩
    have ha : w₁ = (runAdversary t ∅).1 := (hSolve w₁).symm.trans (hhide.2.2 w₁ hw₁)
    have hb : w₂ = (runAdversary t ∅).1 := (hSolve w₂).symm.trans (hhide.2.2 w₂ hw₂)
    exact hne (ha.trans hb.symm)
  · intro t hEC hEmpty hSolve
    by_contra hlt
    have hlt' : t.directDepth + t.npDepth * w < N := by omega
    have hhide := it89_single_needle_hiding_lemma t
    have h1 : N - (t.directDepth + t.npDepth * w) ≤
        (Finset.univ \ (runAdversary t ∅).2).card := hhide.2.1
    have hpos : 0 < (Finset.univ \ (runAdversary t ∅).2).card := by omega
    rcases Finset.card_pos.mp hpos with ⟨wStar, hwStar⟩
    have ha : some wStar = (runAdversary t ∅).1 := (hSolve wStar).symm.trans (hhide.2.2 wStar hwStar)
    have hb : none = (runAdversary t ∅).1 := hEmpty.symm.trans (runAdversary_empty_eval t ∅ hEC)
    have hcontra : (none : Option (Fin N)) = some wStar := hb.trans ha.symm
    exact nomatch hcontra

end PNP.IT89
